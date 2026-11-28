"""Exact checks of the two thresholds, the degree bound and its equality cases."""

import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm

import networkx as nx
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix


def kemeny(order, edges):
    """Compute K from the characteristic polynomial of the full transition matrix."""
    weights = [[Q(0) for _ in range(order)] for _ in range(order)]
    for u, v, w in edges:
        weights[u][v] = weights[v][u] = Q(w)
    degrees = [sum(row) for row in weights]
    transition = [[w / d for w in row] for d, row in zip(degrees, weights)]
    scale = lcm(*(x.denominator for row in transition for x in row))
    rows = [[int(scale * x) for x in row] for row in transition]
    charpoly = DomainMatrix.from_list_sympy(order, order, rows).charpoly()
    # Horner evaluation of p, p', p''/2 at the simple Perron root of scale*P.
    p = derivative = half_second = 0
    for coefficient in charpoly:
        half_second, derivative, p = (
            half_second * scale + derivative,
            derivative * scale + p,
            p * scale + int(coefficient),
        )
    if p != 0 or derivative == 0:
        raise ArithmeticError("Expected a simple Perron root")
    return Q(scale * half_second, derivative)


def augmented(k, host, insertion, weight):
    n = max((max(i, j) for i, j, _ in host), default=0) + 1
    edges = [*host, *((0, n + i, 1) for i in range(k))]
    edges.extend((n + i, n + j, weight) for i, j in insertion)
    return kemeny(n + k, edges)


@lru_cache(None)
def baseline(k, host):
    return augmented(k, host, (), 1)


def star(m):
    return ((0, 1, m),) if m else ()


def host_mass_and_access(host):
    if not host:
        return 0, 0
    g = nx.Graph()
    g.add_weighted_edges_from(host)
    nodes = sorted(g)
    degree = Matrix([g.degree(i, weight="weight") for i in nodes[1:]])
    lap = Matrix([
        [g.degree(i, weight="weight") if i == j else -g.get_edge_data(i, j, {}).get("weight", 0)
         for j in nodes[1:]]
        for i in nodes[1:]
    ])
    hits = lap.inv() * degree
    return sum(w for _, _, w in host), Q((degree.T * hits)[0])


def lower(k, e, degree_sq, m, h, t):
    M = m + k
    T = M + t * e
    return (t * e * (h - m) / (2 * M * T)
            + t * ((t * (4 * m + k) - 3) * e - t * degree_sq) / (2 * T * (1 + t * k)))


def multipartite(g):
    complement = nx.complement(g)
    return all(complement.subgraph(c).number_of_edges() == len(c) * (len(c) - 1) // 2
               for c in nx.connected_components(complement))


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def run(max_k):
    graphs = [g for g in nx.graph_atlas_g() if 2 <= len(g) <= max_k and g.size()]
    counts = Counter()
    signs = Counter()
    by_k = Counter()
    shapes = (
        ((0, 1, 1), (1, 2, 1)),
        ((0, 1, 1), (1, 2, 1), (0, 2, 1)),
        ((0, 1, Q(3, 2)), (0, 2, 2)),
        ((0, 1, 2), (1, 2, Q(1, 2)), (2, 3, 1), (1, 3, 3)),
    )
    hosts = [(host, *host_mass_and_access(host)) for host in shapes]
    for g in graphs:
        k, e = len(g), g.number_of_edges()
        sq = sum(d * d for _, d in g.degree())
        multi = multipartite(g)
        clique = e == k * (k - 1) // 2
        by_k[k] += 1
        for t in (Q(1, 8), Q(1, 2), Q(1), Q(3)):
            critical = (k - 2 + 3 / t) / 4
            sparse = 3 / (4 * t) - (k - e - 1)
            masses = {Q(0), critical / 2, critical, critical + 1}
            if e <= k - 1:
                masses.update(m for m in (sparse / 2, sparse, sparse + 1) if m >= 0)
            for m in sorted(masses):
                host = star(m)
                delta = augmented(k, host, g.edges(), t) - baseline(k, host)
                bound = lower(k, e, sq, m, m, t)
                tag = (k, list(g.edges()), t, m, delta, bound)
                check(delta >= bound and (delta == bound) == multi, tag)
                if m > critical:
                    check(delta > 0, tag)
                if m == critical:
                    check(delta >= 0 and (delta == 0) == clique, tag)
                if m < critical and clique:
                    check(delta < 0, tag)
                if e <= k - 1:
                    one_star = max(d for _, d in g.degree()) == e
                    if m > sparse:
                        check(delta > 0, tag)
                    if m == sparse:
                        check(delta >= 0 and (delta == 0) == one_star, tag)
                    if one_star:
                        check((delta > 0) - (delta < 0) == (m > sparse) - (m < sparse), tag)
                counts["star_cases"] += 1
                signs["increase" if delta > 0 else "decrease" if delta < 0 else "tie"] += 1
            if k <= 5:
                for host, m, h in hosts:
                    delta = augmented(k, host, g.edges(), t) - baseline(k, host)
                    reference = augmented(k, star(m), g.edges(), t) - baseline(k, star(m))
                    correction = t * e * (h - m) / (2 * (m + k) * (m + k + t * e))
                    bound = lower(k, e, sq, m, h, t)
                    tag = (host, k, list(g.edges()), t, delta)
                    check(delta - reference == correction, tag)
                    check(delta >= bound and (delta == bound) == multi, tag)
                    counts["other_rooted_host_cases"] += 1

    # The same critical sign change on ordinary unweighted stars (not a weighted proxy).
    example = {}
    for m in (1, 2, 3):
        host = tuple((0, j, 1) for j in range(1, m + 1))
        clique = nx.complete_graph(7)
        delta = augmented(7, host, clique.edges(), 1) - baseline(7, host)
        example[str(m)] = str(delta)
    check(example == {"1": "-21/116", "2": "0", "3": "21/124"}, example)
    return {
        "method": "full transition characteristic polynomial over the integers; exact rational comparisons",
        "weights": ["1/8", "1/2", "1", "3"],
        "nonempty_unlabelled_insertions_by_order": dict(sorted(by_k.items())),
        "distinct_insertions": len(graphs),
        "cases": dict(counts),
        "star_case_signs": dict(signs),
        "unweighted_k7_clique_example_delta_by_core_edges": example,
        "status": "passed",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-k", type=int, choices=range(2, 8), default=7)
    print(json.dumps(run(parser.parse_args().max_k), indent=2))
