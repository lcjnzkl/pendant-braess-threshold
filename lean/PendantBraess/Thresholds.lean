import PendantBraess.DegreeBound
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Sharp Thresholds and Corollaries (Theorems 1, 2, and Section 5)

This module formalizes Sections 4 and 5 of *Sharp thresholds for Braess sets on pendant twins*:
* Theorem 1 (`theorem_1_iff`, `theorem_1_boundary`, `theorem_1_below`): unrestricted insertions
  strictly increase `K` across all rooted hosts of weight `m` iff `w * (4 * m - k + 2) > 3`.
* Block-diagonal connected-component decomposition `starDelta_eq_sum_components`.
* Theorem 2 (`theorem_2_iff`, `theorem_2_at_most_iff`, `theorem_2_boundary`, `theorem_2_below`):
  insertions of size `ℓ` (or `1 .. ℓ`) with `1 ≤ ℓ ≤ k - 1` strictly increase `K` across all
  rooted hosts of weight `m` iff `4 * w * (m + k - ℓ - 1) > 3`.
* Section 5 corollaries (`bare_star_increase_up_to`, `bare_star_decrease_witness`,
  `nontrivial_host_increase_up_to`, `seven_leaves_formula`, `seven_leaves_examples`).
-/

open Finset Matrix

namespace PendantBraess

section HostWitnesses

/-- A 1-vertex degenerate host of total weight `0`, rooted at `()`. -/
def trivialHost : WeightedGraph Unit where
  wt _ _ := 0
  symm _ _ := rfl
  loopless _ := rfl
  nonneg _ _ := le_rfl

theorem trivialHost_connected : trivialHost.Connected := by
  refine SimpleGraph.Connected.mk fun a b => ?_
  rw [Subsingleton.elim a b]

theorem trivialHost_totalWeight : trivialHost.totalWeight = 0 := by
  simp [WeightedGraph.totalWeight, WeightedGraph.deg, trivialHost]

theorem trivialHost_isCenteredStar : trivialHost.IsCenteredStar () := fun x _ _ =>
  Or.inl (Subsingleton.elim x ())

/-- A 2-vertex host on `Bool` with a single edge of weight `m ≥ 0`, rooted at `false`. -/
def twoVertexHost (m : ℝ) (hm : 0 ≤ m) : WeightedGraph Bool where
  wt a b := if a ≠ b then m else 0
  symm a b := by by_cases h : a = b <;> simp [h, ne_comm]
  loopless a := by simp
  nonneg a b := by split_ifs <;> linarith

theorem twoVertexHost_connected {m : ℝ} (hm : 0 < m) : (twoVertexHost m hm.le).Connected := by
  refine SimpleGraph.Connected.mk fun a b => ?_
  by_cases hab : a = b
  · rw [hab]
  · refine SimpleGraph.Adj.reachable ?_
    simp [WeightedGraph.support, twoVertexHost, hab, hm]

theorem twoVertexHost_totalWeight {m : ℝ} (hm : 0 ≤ m) : (twoVertexHost m hm).totalWeight = m := by
  simp [WeightedGraph.totalWeight, WeightedGraph.deg, twoVertexHost]

theorem twoVertexHost_isCenteredStar {m : ℝ} (hm : 0 ≤ m) :
    (twoVertexHost m hm).IsCenteredStar false := by
  intro x y hxy
  cases x <;> cases y <;> simp [twoVertexHost] at hxy ⊢

/-- For every `m ≥ 0`, there exists a connected rooted host of total weight `m` that is a
centered star. -/
theorem exists_centeredStar_host {m : ℝ} (hm : 0 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : WeightedGraph V) (v : V),
      H.Connected ∧ H.totalWeight = m ∧ H.IsCenteredStar v := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · exact ⟨Unit, inferInstance, inferInstance, trivialHost, (),
      trivialHost_connected, trivialHost_totalWeight, trivialHost_isCenteredStar⟩
  · exact ⟨Bool, inferInstance, inferInstance, twoVertexHost m hm, false,
      twoVertexHost_connected hm_pos, twoVertexHost_totalWeight hm, twoVertexHost_isCenteredStar hm⟩

/-- A unit-weight star host on `m + 1` vertices rooted at `0 : Fin (m + 1)`. -/
def unitStarHost (m : ℕ) : WeightedGraph (Fin (m + 1)) where
  wt i j := if i ≠ j ∧ (i.val = 0 ∨ j.val = 0) then 1 else 0
  symm i j := by simp only [ne_comm, or_comm]
  loopless i := by simp
  nonneg i j := by split_ifs <;> norm_num

theorem unitStarHost_connected (m : ℕ) : (unitStarHost m).Connected := by
  refine SimpleGraph.Connected.mk fun a b => ?_
  have h0 : ∀ x : Fin (m + 1), (unitStarHost m).support.Reachable x 0 := fun x => by
    by_cases hx : x = 0
    · rw [hx]
    · refine SimpleGraph.Adj.reachable ?_
      simp [WeightedGraph.support, unitStarHost, hx]
  exact (h0 a).trans (h0 b).symm

theorem unitStarHost_totalWeight (m : ℕ) : (unitStarHost m).totalWeight = m := by
  have hdeg0 : (unitStarHost m).deg 0 = m := by
    unfold WeightedGraph.deg
    simp only [unitStarHost, Fin.val_zero, true_or, and_true]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    calc ∑ x ∈ Finset.univ.erase (0 : Fin (m + 1)), (if (0 : Fin (m + 1)) ≠ x then (1 : ℝ) else 0)
        = ∑ _ ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 : ℝ) :=
          Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1.symm]
      _ = m := by simp [Finset.card_erase_of_mem]
  have hdegi : ∀ i : Fin (m + 1), i ≠ 0 → (unitStarHost m).deg i = 1 := fun i hi => by
    unfold WeightedGraph.deg
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hterm : ∀ j : Fin (m + 1),
        (unitStarHost m).wt i j = if j = 0 then (1 : ℝ) else 0 := fun j => by
      by_cases hj : j = 0
      · subst hj; simp [unitStarHost, hi]
      · simp [unitStarHost, hi, hj]
    simp [hterm]
  unfold WeightedGraph.totalWeight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
  have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (unitStarHost m).deg i = m := by
    calc ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (unitStarHost m).deg i
        = ∑ _ ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi => hdegi i (Finset.mem_erase.mp hi).1
      _ = m := by simp [Finset.card_erase_of_mem]
  rw [hdeg0, hsum]
  ring

theorem unitStarHost_isCenteredStar (m : ℕ) : (unitStarHost m).IsCenteredStar 0 := by
  intro i j hij
  simp only [unitStarHost] at hij
  split_ifs at hij with h
  · rcases h.2 with h1 | h2
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext h2)
  · linarith

end HostWitnesses

section Theorem1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem degSqSum_le_two_mul_edges_mul_pred [Nonempty ι]
    (F : SimpleGraph ι) [DecidableRel F.Adj] :
    degSqSum F ≤ 2 * (#F.edgeFinset : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
  have hdeg_le : ∀ i : ι, (F.degree i : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := fun i => by
    have h1 : F.degree i ≤ Fintype.card ι - 1 := by
      have := F.degree_lt_card_verts i
      omega
    have hk : 1 ≤ Fintype.card ι := Fintype.card_pos
    calc (F.degree i : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Fintype.card ι : ℝ) - 1 := by rw [Nat.cast_pred hk]
  have hsum_deg : ∑ i : ι, (F.degree i : ℝ) = 2 * (#F.edgeFinset : ℝ) := by
    exact_mod_cast F.sum_degrees_eq_twice_card_edges
  unfold degSqSum
  calc ∑ i : ι, (F.degree i : ℝ) ^ 2
      = ∑ i : ι, (F.degree i : ℝ) * (F.degree i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => sq _
    _ ≤ ∑ i : ι, (F.degree i : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (hdeg_le i) (Nat.cast_nonneg _)
    _ = 2 * (#F.edgeFinset : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
          rw [← Finset.sum_mul, hsum_deg]

theorem degSqSum_eq_two_mul_edges_mul_pred_iff [Nonempty ι]
    (F : SimpleGraph ι) [DecidableRel F.Adj] (hF : 0 < #F.edgeFinset) :
    degSqSum F = 2 * (#F.edgeFinset : ℝ) * ((Fintype.card ι : ℝ) - 1) ↔ F = ⊤ := by
  have hk : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hdeg_le : ∀ i : ι, (F.degree i : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := fun i => by
    have h1 : F.degree i ≤ Fintype.card ι - 1 := by
      have := F.degree_lt_card_verts i
      omega
    calc (F.degree i : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Fintype.card ι : ℝ) - 1 := by rw [Nat.cast_pred hk]
  have hsum_deg : ∑ i : ι, (F.degree i : ℝ) = 2 * (#F.edgeFinset : ℝ) := by
    exact_mod_cast F.sum_degrees_eq_twice_card_edges
  constructor
  · intro heq
    have hdiff0 : ∑ i : ι, (F.degree i : ℝ) * (((Fintype.card ι : ℝ) - 1) - (F.degree i : ℝ)) = 0 := by
      have h1 : ∑ i : ι, (F.degree i : ℝ) * (((Fintype.card ι : ℝ) - 1) - (F.degree i : ℝ)) =
          2 * (#F.edgeFinset : ℝ) * ((Fintype.card ι : ℝ) - 1) - degSqSum F := by
        unfold degSqSum
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_deg, sq]
      linarith
    have hterm0 : ∀ i : ι,
        (F.degree i : ℝ) * (((Fintype.card ι : ℝ) - 1) - (F.degree i : ℝ)) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hdeg_le i))).mp hdiff0 i (Finset.mem_univ i)
    have hpos_deg : ∃ u : ι, 0 < F.degree u := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ i : ι, F.degree i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hnone i)
      rw [F.sum_degrees_eq_twice_card_edges] at h0
      omega
    obtain ⟨u, hu⟩ := hpos_deg
    have hu_full : F.degree u = Fintype.card ι - 1 := by
      have htu := hterm0 u
      rw [mul_eq_zero] at htu
      rcases htu with hdu0 | hdiff
      · have : (F.degree u : ℝ) > 0 := Nat.cast_pos.mpr hu
        linarith
      · have hR : (F.degree u : ℝ) = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_pred hk]; linarith
        exact_mod_cast hR
    have hu_univ : ∀ v : ι, v ≠ u → F.Adj u v := by
      have hnf : F.neighborFinset u = Finset.univ.erase u := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => by
          rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at *
          exact ⟨hx.ne', Finset.mem_univ x⟩) ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree, hu_full,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      intro v hvu
      have hv : v ∈ F.neighborFinset u := by rw [hnf]; exact Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
      exact (SimpleGraph.mem_neighborFinset F u v).mp hv
    have hall_full : ∀ v : ι, F.degree v = Fintype.card ι - 1 := fun v => by
      by_cases hvu : v = u
      · subst hvu; exact hu_full
      · have hv_pos : 0 < F.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset F v u).mpr (hu_univ v hvu).symm⟩
        have htv := hterm0 v
        rw [mul_eq_zero] at htv
        rcases htv with hdv0 | hdiff
        · have : (F.degree v : ℝ) > 0 := Nat.cast_pos.mpr hv_pos
          linarith
        · have hR : (F.degree v : ℝ) = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_pred hk]; linarith
          exact_mod_cast hR
    ext x y
    constructor
    · intro hxy; exact hxy.ne
    · intro hxy
      have hnf : F.neighborFinset x = Finset.univ.erase x := by
        refine Finset.eq_of_subset_of_card_le (fun z hz => by
          rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at *
          exact ⟨hz.ne', Finset.mem_univ z⟩) ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree, hall_full x,
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      have hy : y ∈ F.neighborFinset x := by
        rw [hnf]; exact Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
      exact (SimpleGraph.mem_neighborFinset F x y).mp hy
  · intro htop
    subst htop
    have hdeg_i : ∀ i : ι, ((⊤ : SimpleGraph ι).degree i : ℝ) = (Fintype.card ι : ℝ) - 1 := fun i => by
      have hnat : (⊤ : SimpleGraph ι).degree i = Fintype.card ι - 1 := by
        convert degree_top_eq i
      rw [hnat, Nat.cast_pred hk]
    unfold degSqSum
    simp_rw [hdeg_i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2l : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) =
        2 * (#(⊤ : SimpleGraph ι).edgeFinset : ℝ) := by
      rw [← hsum_deg]
      simp_rw [hdeg_i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ^ 2
        = ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) * ((Fintype.card ι : ℝ) - 1) := by ring
      _ = 2 * (#(⊤ : SimpleGraph ι).edgeFinset : ℝ) * ((Fintype.card ι : ℝ) - 1) := by rw [h2l]

theorem theorem_1_star_lower_bound [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj]
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w) :
    let k := (Fintype.card ι : ℝ)
    let ℓ := (#F.edgeFinset : ℝ)
    let T := m + k + w * ℓ
    starDelta F m w ≥ w * ℓ * (w * (4 * m - k + 2) - 3) / (2 * T * (1 + w * k)) := by
  intro k ℓ T
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  have hwl : 0 ≤ w * ℓ := mul_nonneg hw (Nat.cast_nonneg _)
  have hT : 0 < T := by dsimp [T]; linarith
  have hden : 0 < 2 * T * (1 + w * k) := by positivity
  have hp3 := proposition_3_star F hm hw
  have hS2 := degSqSum_le_two_mul_edges_mul_pred F
  have hnum : w * ℓ * (w * (4 * m - k + 2) - 3) ≤
      w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) := by
    have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
    have hsub : w ^ 2 * degSqSum F ≤ w ^ 2 * (2 * ℓ * (k - 1)) :=
      mul_le_mul_of_nonneg_left hS2 hw2
    linarith
  have hdiv : w * ℓ * (w * (4 * m - k + 2) - 3) / (2 * T * (1 + w * k)) ≤
      w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (2 * T * (1 + w * k)) :=
    div_le_div_of_nonneg_right hnum hden.le
  linarith

theorem theorem_1_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (H : WeightedGraph V) (hH : H.Connected) (v : V)
    [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 ≤ w) :
    let m := H.totalWeight
    let k := (Fintype.card ι : ℝ)
    let ℓ := (#F.edgeFinset : ℝ)
    let T := m + k + w * ℓ
    kemenyDelta H v F w hw ≥ hostPenalty H v F w +
      w * ℓ * (w * (4 * m - k + 2) - 3) / (2 * T * (1 + w * k)) := by
  rw [delta_separation H hH v F w hw]
  exact add_le_add_right (theorem_1_star_lower_bound F H.totalWeight_nonneg hw) _

/-- Theorem 1 (unrestricted insertions): `Δ > 0` holds for all rooted hosts of weight `m ≥ 0`
and all nonempty insertions on `k ≥ 2` leaves iff `w * (4 * m - k + 2) > 3`. -/
theorem theorem_1_iff {k : ℕ} (hk : 2 ≤ k) {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (H : WeightedGraph V) (v : V),
      H.Connected → H.totalWeight = m →
      ∀ (F : SimpleGraph (Fin k)) [DecidableRel F.Adj], 0 < #F.edgeFinset →
      0 < kemenyDelta H v F w hw.le) ↔
      w * (4 * m - (k : ℝ) + 2) > 3 := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro hall
    obtain ⟨V, _, _, H, v, hH_conn, hHm, hH_star⟩ := exists_centeredStar_host hm
    have htop_edges : 0 < #(⊤ : SimpleGraph (Fin k)).edgeFinset := by
      have hs := (⊤ : SimpleGraph (Fin k)).sum_degrees_eq_twice_card_edges
      have h0 : (⊤ : SimpleGraph (Fin k)).degree ⟨0, by omega⟩ = k - 1 := by simp
      have hle : (⊤ : SimpleGraph (Fin k)).degree ⟨0, by omega⟩ ≤
          ∑ i : Fin k, (⊤ : SimpleGraph (Fin k)).degree i :=
        Finset.single_le_sum (f := fun i : Fin k => (⊤ : SimpleGraph (Fin k)).degree i)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    have hpos := hall V H v hH_conn hHm (⊤ : SimpleGraph (Fin k)) htop_edges
    rw [delta_separation H hH_conn v ⊤ w hw.le,
      (hostPenalty_eq_zero_iff H hH_conn v ⊤ htop_edges hw).mpr hH_star, zero_add, hHm,
      starDelta_top hm hw] at hpos
    have hkR : (0 : ℝ) < (Fintype.card (Fin k) : ℝ) := by
      simp only [Fintype.card_fin]; exact Nat.cast_pos.mpr (by omega)
    have hℓR : (0 : ℝ) < (#(⊤ : SimpleGraph (Fin k)).edgeFinset : ℝ) := Nat.cast_pos.mpr htop_edges
    have hT : 0 < m + (Fintype.card (Fin k) : ℝ) + w * (#(⊤ : SimpleGraph (Fin k)).edgeFinset : ℝ) := by
      positivity
    have hden : 0 < 2 * (m + (Fintype.card (Fin k) : ℝ) +
        w * (#(⊤ : SimpleGraph (Fin k)).edgeFinset : ℝ)) * (1 + w * (Fintype.card (Fin k) : ℝ)) := by
      positivity
    rw [lt_div_iff₀ hden, zero_mul] at hpos
    have hnum_pos : 0 < w * (#(⊤ : SimpleGraph (Fin k)).edgeFinset : ℝ) := mul_pos hw hℓR
    have hfac : 0 < w * (4 * m - (Fintype.card (Fin k) : ℝ) + 2) - 3 :=
      (mul_pos_iff_of_pos_left hnum_pos).mp hpos
    simp only [Fintype.card_fin] at hfac
    linarith
  · intro hthresh V _ _ H v hH_conn hHm F _ hF
    have hlow := theorem_1_lower_bound H hH_conn v F hw.le
    rw [hHm] at hlow
    have hpen := hostPenalty_nonneg H hH_conn v F hw.le
    have hkR : (Fintype.card (Fin k) : ℝ) = (k : ℝ) := by simp
    have hℓR : (0 : ℝ) < (#F.edgeFinset : ℝ) := Nat.cast_pos.mpr hF
    have hT : 0 < m + (Fintype.card (Fin k) : ℝ) + w * (#F.edgeFinset : ℝ) := by
      have hk0 : (0 : ℝ) < Fintype.card (Fin k) := by
        simp only [Fintype.card_fin]; exact Nat.cast_pos.mpr (by omega)
      positivity
    have hden : 0 < 2 * (m + (Fintype.card (Fin k) : ℝ) + w * (#F.edgeFinset : ℝ)) *
        (1 + w * (Fintype.card (Fin k) : ℝ)) := by
      have hk0 : (0 : ℝ) < Fintype.card (Fin k) := by
        simp only [Fintype.card_fin]; exact Nat.cast_pos.mpr (by omega)
      positivity
    have hnum : 0 < w * (#F.edgeFinset : ℝ) * (w * (4 * m - (Fintype.card (Fin k) : ℝ) + 2) - 3) := by
      rw [hkR]
      exact mul_pos (mul_pos hw hℓR) (sub_pos.mpr hthresh)
    have hterm : 0 < w * (#F.edgeFinset : ℝ) * (w * (4 * m - (Fintype.card (Fin k) : ℝ) + 2) - 3) /
        (2 * (m + (Fintype.card (Fin k) : ℝ) + w * (#F.edgeFinset : ℝ)) *
          (1 + w * (Fintype.card (Fin k) : ℝ))) :=
      div_pos hnum hden
    linarith

theorem theorem_1_boundary {V : Type*} [Fintype V] [DecidableEq V]
    (H : WeightedGraph V) (hH : H.Connected) (v : V)
    [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj] (hF : 0 < #F.edgeFinset)
    {w : ℝ} (hw : 0 < w)
    (heq : w * (4 * H.totalWeight - (Fintype.card ι : ℝ) + 2) = 3) :
    0 ≤ kemenyDelta H v F w hw.le ∧
      (kemenyDelta H v F w hw.le = 0 ↔ H.IsCenteredStar v ∧ F = ⊤) := by
  have hlow := theorem_1_lower_bound H hH v F hw.le
  have hzero_term : w * (#F.edgeFinset : ℝ) *
      (w * (4 * H.totalWeight - (Fintype.card ι : ℝ) + 2) - 3) /
      (2 * (H.totalWeight + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)) *
        (1 + w * (Fintype.card ι : ℝ))) = 0 := by
    rw [heq, sub_self, mul_zero, zero_div]
  dsimp only at hlow
  rw [hzero_term, add_zero] at hlow
  have hpen := hostPenalty_nonneg H hH v F hw.le
  have hnonneg : 0 ≤ kemenyDelta H v F w hw.le := hpen.trans hlow
  refine ⟨hnonneg, ?_⟩
  constructor
  · intro hdelta0
    have hpen0 : hostPenalty H v F w = 0 := by linarith
    have hstar : H.IsCenteredStar v := (hostPenalty_eq_zero_iff H hH v F hF hw).mp hpen0
    have hstar0 : starDelta F H.totalWeight w = 0 := by
      have hsep := delta_separation H hH v F w hw.le
      linarith
    have hp3 := proposition_3_star F H.totalWeight_nonneg hw.le
    have hS2 := degSqSum_le_two_mul_edges_mul_pred F
    have hk0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hwl : 0 ≤ w * (#F.edgeFinset : ℝ) := mul_nonneg hw.le (Nat.cast_nonneg _)
    have hm := H.totalWeight_nonneg
    have hT : 0 < H.totalWeight + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ) := by linarith
    have hden : 0 < 2 * (H.totalWeight + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)) *
        (1 + w * (Fintype.card ι : ℝ)) := by positivity
    have hdiff : w * ((w * (4 * H.totalWeight + (Fintype.card ι : ℝ)) - 3) * (#F.edgeFinset : ℝ) -
        w * degSqSum F) =
        w ^ 2 * (2 * (#F.edgeFinset : ℝ) * ((Fintype.card ι : ℝ) - 1) - degSqSum F) := by
      have heq' : (3 : ℝ) = w * (4 * H.totalWeight - (Fintype.card ι : ℝ) + 2) := heq.symm
      rw [heq']
      ring
    have hp3_nonneg : 0 ≤ w * ((w * (4 * H.totalWeight + (Fintype.card ι : ℝ)) - 3) *
        (#F.edgeFinset : ℝ) - w * degSqSum F) /
        (2 * (H.totalWeight + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)) *
          (1 + w * (Fintype.card ι : ℝ))) := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hS2)) hden.le
    have hp3_0 : w * ((w * (4 * H.totalWeight + (Fintype.card ι : ℝ)) - 3) *
        (#F.edgeFinset : ℝ) - w * degSqSum F) = 0 := by
      have : w * ((w * (4 * H.totalWeight + (Fintype.card ι : ℝ)) - 3) *
          (#F.edgeFinset : ℝ) - w * degSqSum F) /
          (2 * (H.totalWeight + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)) *
            (1 + w * (Fintype.card ι : ℝ))) = 0 := by linarith
      exact (div_eq_zero_iff.mp this).resolve_right hden.ne'
    rw [hdiff, mul_eq_zero] at hp3_0
    have hS2_eq : degSqSum F = 2 * (#F.edgeFinset : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
      rcases hp3_0 with hw2 | hs
      · exact absurd hw2 (pow_ne_zero 2 hw.ne')
      · linarith
    exact ⟨hstar, (degSqSum_eq_two_mul_edges_mul_pred_iff F hF).mp hS2_eq⟩
  · rintro ⟨hstar, rfl⟩
    have htop : starDelta (⊤ : SimpleGraph ι) H.totalWeight w = 0 := by
      have hst := starDelta_top (ι := ι) H.totalWeight_nonneg hw
      dsimp only at hst
      rw [heq, sub_self, mul_zero, zero_div] at hst
      convert hst
    rw [delta_separation H hH v ⊤ w hw.le,
      (hostPenalty_eq_zero_iff H hH v ⊤ hF hw).mpr hstar, zero_add]
    exact htop

theorem theorem_1_below {V : Type*} [Fintype V] [DecidableEq V]
    (H : WeightedGraph V) (hH : H.Connected) (v : V) (hstar : H.IsCenteredStar v)
    {k : ℕ} (hk : 2 ≤ k) {w : ℝ} (hw : 0 < w)
    (hbelow : w * (4 * H.totalWeight - (k : ℝ) + 2) < 3) :
    kemenyDelta H v (⊤ : SimpleGraph (Fin k)) w hw.le < 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have htop_edges : 0 < #(⊤ : SimpleGraph (Fin k)).edgeFinset := by
    have hs := (⊤ : SimpleGraph (Fin k)).sum_degrees_eq_twice_card_edges
    have h0 : (⊤ : SimpleGraph (Fin k)).degree ⟨0, by omega⟩ = k - 1 := by simp
    have hle : (⊤ : SimpleGraph (Fin k)).degree ⟨0, by omega⟩ ≤
        ∑ i : Fin k, (⊤ : SimpleGraph (Fin k)).degree i :=
      Finset.single_le_sum (f := fun i : Fin k => (⊤ : SimpleGraph (Fin k)).degree i)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  rw [delta_separation H hH v (⊤ : SimpleGraph (Fin k)) w hw.le,
    (hostPenalty_eq_zero_iff H hH v ⊤ htop_edges hw).mpr hstar, zero_add,
    starDelta_top H.totalWeight_nonneg hw]
  have hm := H.totalWeight_nonneg
  have hkR : (0 : ℝ) < (Fintype.card (Fin k) : ℝ) := by
    simp only [Fintype.card_fin]; exact Nat.cast_pos.mpr (by omega)
  have hℓR : (0 : ℝ) < (#(⊤ : SimpleGraph (Fin k)).edgeFinset : ℝ) := Nat.cast_pos.mpr htop_edges
  have hden : 0 < 2 * (H.totalWeight + (Fintype.card (Fin k) : ℝ) +
      w * (#(⊤ : SimpleGraph (Fin k)).edgeFinset : ℝ)) *
      (1 + w * (Fintype.card (Fin k) : ℝ)) := by positivity
  have hkfin : (Fintype.card (Fin k) : ℝ) = (k : ℝ) := by simp
  have hnum : w * (#(⊤ : SimpleGraph (Fin k)).edgeFinset : ℝ) *
      (w * (4 * H.totalWeight - (Fintype.card (Fin k) : ℝ) + 2) - 3) < 0 := by
    rw [hkfin]
    exact mul_neg_of_pos_of_neg (mul_pos hw hℓR) (sub_neg.mpr hbelow)
  exact div_neg_of_neg_of_pos hnum hden

end Theorem1

section ComponentDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Effective host weight `m_C = m + (k - q) + w * (ℓ - r)` for a connected component `c` of `F`. -/
noncomputable def compHostWeight (F : SimpleGraph ι) [DecidableRel F.Adj] (m w : ℝ)
    (c : F.ConnectedComponent) : ℝ :=
  m + ((Fintype.card ι : ℝ) - (Fintype.card c.supp : ℝ)) +
    w * ((#F.edgeFinset : ℝ) - (#(F.induce c.supp).edgeFinset : ℝ))

theorem card_supp_le_card (F : SimpleGraph ι) [DecidableRel F.Adj] (c : F.ConnectedComponent) :
    Fintype.card c.supp ≤ Fintype.card ι :=
  Fintype.card_subtype_le _

theorem sum_card_supp_eq (F : SimpleGraph ι) [DecidableRel F.Adj] :
    (∑ c : F.ConnectedComponent, Fintype.card c.supp) = Fintype.card ι := by
  have hb : (Finset.univ : Finset ι) =
      Finset.biUnion Finset.univ (fun c : F.ConnectedComponent => (Finset.univ : Finset c.supp).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      Subtype.exists, true_and, SimpleGraph.ConnectedComponent.mem_supp_iff, true_iff]
    exact ⟨F.connectedComponentMk x, x, rfl, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset F.ConnectedComponent)
      (fun c : F.ConnectedComponent => (Finset.univ : Finset c.supp).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, Subtype.exists,
      SimpleGraph.ConnectedComponent.mem_supp_iff, true_and] at hx1 hx2
    obtain ⟨a, ha1, rfl⟩ := hx1
    obtain ⟨b, hb2, hab⟩ := hx2
    subst hab
    exact hne (ha1.symm.trans hb2)
  have hcard := congrArg Finset.card hb
  rw [Finset.card_univ, Finset.card_biUnion hdisj] at hcard
  simp only [Finset.card_map, Finset.card_univ] at hcard
  exact hcard.symm

theorem degree_induce_supp_eq (F : SimpleGraph ι) [DecidableRel F.Adj]
    (c : F.ConnectedComponent) (x : c.supp) :
    (F.induce c.supp).degree x = F.degree x.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.1)
    (fun y hy => by
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun b hb => by
      rw [SimpleGraph.mem_neighborFinset] at hb
      have hbc : b ∈ c.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hx : F.connectedComponentMk x.1 = c := x.2
        exact (SimpleGraph.ConnectedComponent.sound hb.symm.reachable).trans hx
      exact ⟨⟨b, hbc⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hb, rfl⟩)

theorem sum_card_edgeFinset_induce_supp (F : SimpleGraph ι) [DecidableRel F.Adj] :
    (∑ c : F.ConnectedComponent, #(F.induce c.supp).edgeFinset) = #F.edgeFinset := by
  have h2 : 2 * ∑ c : F.ConnectedComponent, #(F.induce c.supp).edgeFinset = 2 * #F.edgeFinset := by
    rw [Finset.mul_sum]
    have hcomp : ∀ c : F.ConnectedComponent,
        2 * #(F.induce c.supp).edgeFinset = ∑ x : c.supp, (F.induce c.supp).degree x := fun c =>
      (F.induce c.supp).sum_degrees_eq_twice_card_edges.symm
    simp_rw [hcomp, degree_induce_supp_eq]
    rw [← F.sum_degrees_eq_twice_card_edges]
    have hsig : (∑ p : Σ c : F.ConnectedComponent, c.supp, F.degree p.2.1) =
        ∑ c : F.ConnectedComponent, ∑ x : c.supp, F.degree x.1 :=
      Fintype.sum_sigma (fun p : Σ c : F.ConnectedComponent, c.supp => F.degree p.2.1)
    rw [← hsig]
    refine Finset.sum_bij (fun p _ => p.2.1)
      (fun _ _ => Finset.mem_univ _)
      (fun ⟨c₁, ⟨a, ha⟩⟩ _ ⟨c₂, ⟨b, hb⟩⟩ _ hab => by
        dsimp at hab; subst hab; subst ha; subst hb; rfl)
      (fun x _ => ⟨⟨F.connectedComponentMk x, ⟨x, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  omega

theorem card_edgeFinset_induce_supp_le (F : SimpleGraph ι) [DecidableRel F.Adj]
    (c : F.ConnectedComponent) :
    #(F.induce c.supp).edgeFinset ≤ #F.edgeFinset := by
  rw [← sum_card_edgeFinset_induce_supp F]
  exact Finset.single_le_sum (f := fun c : F.ConnectedComponent => #(F.induce c.supp).edgeFinset)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)

theorem compHostWeight_nonneg (F : SimpleGraph ι) [DecidableRel F.Adj]
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w) (c : F.ConnectedComponent) :
    0 ≤ compHostWeight F m w c := by
  unfold compHostWeight
  have h1 : (Fintype.card c.supp : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast card_supp_le_card F c
  have h2 : (#(F.induce c.supp).edgeFinset : ℝ) ≤ (#F.edgeFinset : ℝ) := by
    exact_mod_cast card_edgeFinset_induce_supp_le F c
  have h3 : 0 ≤ w * ((#F.edgeFinset : ℝ) - (#(F.induce c.supp).edgeFinset : ℝ)) :=
    mul_nonneg hw (sub_nonneg.mpr h2)
  linarith

private theorem leafInv_induce_congr (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ}
    {c₁ c₂ : F.ConnectedComponent} (hc : c₁ = c₂)
    (x₁ : c₁.supp) (x₂ : c₂.supp) (hx : x₁.1 = x₂.1)
    (y₁ : c₁.supp) (y₂ : c₂.supp) (hy : y₁.1 = y₂.1) :
    leafInv (F.induce c₁.supp) w x₁ y₁ = leafInv (F.induce c₂.supp) w x₂ y₂ := by
  subst hc
  cases Subtype.ext hx
  cases Subtype.ext hy
  rfl

theorem leafInv_block_diag (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 ≤ w) :
    leafInv F w = Matrix.of (fun i j =>
      if h : F.Reachable i j then
        leafInv (F.induce (F.connectedComponentMk i).supp) w ⟨i, rfl⟩
          ⟨j, SimpleGraph.ConnectedComponent.sound h.symm⟩
      else 0) := by
  let B_block : Matrix ι ι ℝ := Matrix.of (fun i j =>
    if h : F.Reachable i j then
      leafInv (F.induce (F.connectedComponentMk i).supp) w ⟨i, rfl⟩
        ⟨j, SimpleGraph.ConnectedComponent.sound h.symm⟩
    else 0)
  refine Matrix.inv_eq_right_inv ?_
  ext i k
  simp only [Matrix.mul_apply, Matrix.one_apply]
  let c := F.connectedComponentMk i
  have hterm_zero : ∀ j : ι, j ∉ c.supp →
      (1 + w • F.lapMatrix ℝ) i j * B_block j k = 0 := by
    intro j hj
    have hij : i ≠ j := by
      rintro rfl
      exact hj rfl
    have hnadj : ¬ F.Adj i j := by
      intro hadj
      apply hj
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
    simp [Matrix.add_apply, Matrix.smul_apply, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hij, hnadj]
  have hsum_supp : ∑ j : ι, (1 + w • F.lapMatrix ℝ) i j * B_block j k =
      ∑ j : c.supp, (1 + w • F.lapMatrix ℝ) i j.1 * B_block j.1 k := by
    rw [← Finset.sum_filter_add_sum_filter_not (p := fun j => j ∈ c.supp)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j => j ∉ c.supp),
        (1 + w • F.lapMatrix ℝ) i j * B_block j k = 0 :=
      Finset.sum_eq_zero fun j hj => hterm_zero j (Finset.mem_filter.mp hj).2
    rw [h0, add_zero]
    symm
    refine Finset.sum_bij (fun (j : c.supp) _ => j.1)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_supp]
  by_cases hck : F.connectedComponentMk k = c
  · have hblk_eq : ∀ j : c.supp, B_block j.1 k =
        leafInv (F.induce c.supp) w j ⟨k, hck⟩ := fun j => by
      have hjc : F.connectedComponentMk j.1 = c := j.2
      have hj_reach : F.Reachable j.1 k :=
        SimpleGraph.ConnectedComponent.exact (hjc.trans hck.symm)
      dsimp [B_block]
      rw [dif_pos hj_reach]
      exact leafInv_induce_congr F hjc ⟨j.1, rfl⟩ j rfl
        ⟨k, SimpleGraph.ConnectedComponent.sound hj_reach.symm⟩ ⟨k, hck⟩ rfl
    have hL_eq : ∀ j : c.supp, (1 + w • F.lapMatrix ℝ) i j.1 =
        (1 + w • (F.induce c.supp).lapMatrix ℝ) ⟨i, rfl⟩ j := fun j => by
      by_cases hij : i = j.1
      · have hij' : (⟨i, rfl⟩ : c.supp) = j := Subtype.ext hij
        subst hij'
        simp [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, SimpleGraph.lapMatrix,
          SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, degree_induce_supp_eq]
      · have hne : (⟨i, rfl⟩ : c.supp) ≠ j := fun h => hij (congrArg Subtype.val h)
        simp [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, SimpleGraph.lapMatrix,
          SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hij, hne]
    simp_rw [hL_eq, hblk_eq]
    have hmul : ((1 + w • (F.induce c.supp).lapMatrix ℝ) * leafInv (F.induce c.supp) w)
        ⟨i, rfl⟩ ⟨k, hck⟩ = (1 : Matrix c.supp c.supp ℝ) ⟨i, rfl⟩ ⟨k, hck⟩ := by
      rw [leafInv, Matrix.mul_nonsing_inv _ (leafMatrix_det_isUnit (F.induce c.supp) hw)]
    simpa [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using hmul
  · have hik : i ≠ k := by
      rintro rfl
      exact hck rfl
    rw [if_neg hik]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hjc : F.connectedComponentMk j.1 = c := j.2
    have hj_nreach : ¬ F.Reachable j.1 k := fun hr => by
      apply hck
      exact (SimpleGraph.ConnectedComponent.sound hr).symm.trans hjc
    have hb0 : B_block j.1 k = 0 := by
      dsimp [B_block]
      rw [dif_neg hj_nreach]
    rw [hb0, mul_zero]

theorem starDelta_bot (m w : ℝ) : starDelta (⊥ : SimpleGraph ι) m w = 0 := by
  have hinv : leafInv (⊥ : SimpleGraph ι) w = 1 := by simp [leafInv]
  have htr : leafTraceDiff (⊥ : SimpleGraph ι) w = 0 := by
    unfold leafTraceDiff leafPostDeg
    rw [hinv, Matrix.one_mul]
    simp
  have hd : leafDegVec (⊥ : SimpleGraph ι) = 0 := by
    ext i; simp [leafDegVec]
  unfold starDelta
  rw [htr, hd]
  simp

theorem starDelta_eq_zero_of_card_edges_eq_zero (G : SimpleGraph ι) [DecidableRel G.Adj]
    (h0 : #G.edgeFinset = 0) (m w : ℝ) : starDelta G m w = 0 := by
  have hno_adj : ∀ x y : ι, ¬ G.Adj x y := fun x y hxy => by
    have hm : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hxy
    rw [Finset.card_eq_zero.mp h0] at hm
    simp at hm
  have hdeg0 : ∀ x : ι, G.degree x = 0 := fun x => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    exact hno_adj x y ((SimpleGraph.mem_neighborFinset G x y).mp hy)
  have hlap0 : G.lapMatrix ℝ = 0 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hdeg0]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hxy, hno_adj x y]
  have hinv : leafInv G w = 1 := by simp [leafInv, hlap0]
  have htr : leafTraceDiff G w = 0 := by
    unfold leafTraceDiff leafPostDeg
    rw [hinv, Matrix.one_mul]
    simp [hdeg0]
  have hd : leafDegVec G = 0 := by
    ext i; simp [leafDegVec, hdeg0]
  unfold starDelta
  rw [htr, hd, h0]
  simp

theorem starDelta_eq_sum_components [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj]
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w) :
    starDelta F m w = ∑ c : F.ConnectedComponent,
      starDelta (F.induce c.supp) (compHostWeight F m w c) w := by
  have hk0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hwl : 0 ≤ w * (#F.edgeFinset : ℝ) := mul_nonneg hw (Nat.cast_nonneg _)
  have hT_eq : ∀ c : F.ConnectedComponent,
      compHostWeight F m w c + (Fintype.card c.supp : ℝ) + w * (#(F.induce c.supp).edgeFinset : ℝ) =
        m + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ) := fun c => by
    unfold compHostWeight
    ring
  have hB := leafInv_block_diag F hw
  have hdiag : ∀ (i : ι), leafInv F w i i =
      leafInv (F.induce (F.connectedComponentMk i).supp) w ⟨i, rfl⟩ ⟨i, rfl⟩ := fun i => by
    rw [hB, Matrix.of_apply, dif_pos (SimpleGraph.Reachable.refl i)]
  have htr : leafTraceDiff F w =
      ∑ c : F.ConnectedComponent, leafTraceDiff (F.induce c.supp) w := by
    have htr_sum : ∀ (G : SimpleGraph ι) [DecidableRel G.Adj],
        leafTraceDiff G w = ∑ i : ι, (leafPostDeg G w i * leafInv G w i i - 1) := by
      intro G _
      unfold leafTraceDiff
      have hcard : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
      rw [hcard, Matrix.trace]
      simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
    have htr_comp : ∀ c : F.ConnectedComponent,
        leafTraceDiff (F.induce c.supp) w =
          ∑ i : c.supp, (leafPostDeg (F.induce c.supp) w i * leafInv (F.induce c.supp) w i i - 1) := by
      intro c
      unfold leafTraceDiff
      have hcard : (Fintype.card c.supp : ℝ) = ∑ _i : c.supp, (1 : ℝ) := by simp
      rw [hcard, Matrix.trace]
      simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
    rw [htr_sum F]
    have hsig : (∑ p : Σ c : F.ConnectedComponent, c.supp,
          (leafPostDeg F w p.2.1 * leafInv F w p.2.1 p.2.1 - 1)) =
        ∑ c : F.ConnectedComponent, ∑ i : c.supp,
          (leafPostDeg F w i.1 * leafInv F w i.1 i.1 - 1) :=
      Fintype.sum_sigma _
    have hbij : (∑ p : Σ c : F.ConnectedComponent, c.supp,
          (leafPostDeg F w p.2.1 * leafInv F w p.2.1 p.2.1 - 1)) =
        ∑ i : ι, (leafPostDeg F w i * leafInv F w i i - 1) := by
      refine Finset.sum_bij (fun p _ => p.2.1)
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨c₁, ⟨a, ha⟩⟩ _ ⟨c₂, ⟨b, hb⟩⟩ _ hab => by
          dsimp at hab; subst hab; subst ha; subst hb; rfl)
        (fun i _ => ⟨⟨F.connectedComponentMk i, ⟨i, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [← hbij, hsig]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [htr_comp c]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : F.connectedComponentMk i.1 = c := i.2
    have hdiag_c : leafInv F w i.1 i.1 = leafInv (F.induce c.supp) w i i := by
      rw [hdiag i.1]
      exact leafInv_induce_congr F hi ⟨i.1, rfl⟩ i rfl ⟨i.1, rfl⟩ i rfl
    simp only [leafPostDeg, degree_induce_supp_eq, hdiag_c]
  have hquad : leafDegVec F ⬝ᵥ (leafInv F w *ᵥ leafDegVec F) =
      ∑ c : F.ConnectedComponent,
        leafDegVec (F.induce c.supp) ⬝ᵥ (leafInv (F.induce c.supp) w *ᵥ leafDegVec (F.induce c.supp)) := by
    have hpair_zero : ∀ i j : ι, F.connectedComponentMk i ≠ F.connectedComponentMk j →
        leafDegVec F i * leafInv F w i j * leafDegVec F j = 0 := by
      intro i j hij
      have hnot : ¬ F.Reachable i j := fun hr => hij (SimpleGraph.ConnectedComponent.sound hr)
      rw [hB, Matrix.of_apply, dif_neg hnot]
      ring
    have hexpand : leafDegVec F ⬝ᵥ (leafInv F w *ᵥ leafDegVec F) =
        ∑ i : ι, ∑ j : ι, leafDegVec F i * leafInv F w i j * leafDegVec F j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hexpand_c : ∀ c : F.ConnectedComponent,
        leafDegVec (F.induce c.supp) ⬝ᵥ (leafInv (F.induce c.supp) w *ᵥ leafDegVec (F.induce c.supp)) =
          ∑ i : c.supp, ∑ j : c.supp,
            leafDegVec (F.induce c.supp) i * leafInv (F.induce c.supp) w i j * leafDegVec (F.induce c.supp) j := by
      intro c
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexpand]
    simp_rw [hexpand_c]
    have hsplit : ∑ i : ι, ∑ j : ι, leafDegVec F i * leafInv F w i j * leafDegVec F j =
        ∑ c : F.ConnectedComponent, ∑ i : c.supp, ∑ j : c.supp,
          leafDegVec F i.1 * leafInv F w i.1 j.1 * leafDegVec F j.1 := by
      have hinner : ∀ c : F.ConnectedComponent, ∀ i : c.supp,
          (∑ j : ι, leafDegVec F i.1 * leafInv F w i.1 j * leafDegVec F j) =
            ∑ j : c.supp, leafDegVec F i.1 * leafInv F w i.1 j.1 * leafDegVec F j.1 := by
        intro c i
        rw [← Finset.sum_filter_add_sum_filter_not (p := fun j => j ∈ c.supp)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j => j ∉ c.supp),
            leafDegVec F i.1 * leafInv F w i.1 j * leafDegVec F j = 0 := by
          refine Finset.sum_eq_zero fun j hj => hpair_zero i.1 j ?_
          have hi : F.connectedComponentMk i.1 = c := i.2
          have hj' : F.connectedComponentMk j ≠ c := (Finset.mem_filter.mp hj).2
          rw [hi]; exact hj'.symm
        rw [h0, add_zero]
        symm
        refine Finset.sum_bij (fun (j : c.supp) _ => j.1)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have houter : (∑ i : ι, ∑ j : ι, leafDegVec F i * leafInv F w i j * leafDegVec F j) =
          ∑ p : (Σ c : F.ConnectedComponent, c.supp),
            ∑ j : ι, leafDegVec F p.2.1 * leafInv F w p.2.1 j * leafDegVec F j := by
        symm
        refine Finset.sum_bij (fun p _ => p.2.1) (fun _ _ => Finset.mem_univ _)
          (fun ⟨c₁, ⟨a, ha⟩⟩ _ ⟨c₂, ⟨b, hb⟩⟩ _ hab => by
            dsimp at hab; subst hab; subst ha; subst hb; rfl)
          (fun x _ => ⟨⟨F.connectedComponentMk x, ⟨x, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [houter, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => hinner c i
    rw [hsplit]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    have hij_eq : F.connectedComponentMk i.1 = F.connectedComponentMk j.1 := i.2.trans j.2.symm
    have hij_reach : F.Reachable i.1 j.1 := SimpleGraph.ConnectedComponent.exact hij_eq
    have hB_ij : leafInv F w i.1 j.1 = leafInv (F.induce c.supp) w i j := by
      rw [hB, Matrix.of_apply, dif_pos hij_reach]
      exact leafInv_induce_congr F i.2 ⟨i.1, rfl⟩ i rfl
        ⟨j.1, SimpleGraph.ConnectedComponent.sound hij_reach.symm⟩ j rfl
    simp [leafDegVec, degree_induce_supp_eq, hB_ij]
  have hℓ : (#F.edgeFinset : ℝ) = ∑ c : F.ConnectedComponent, (#(F.induce c.supp).edgeFinset : ℝ) := by
    exact_mod_cast (sum_card_edgeFinset_induce_supp F).symm
  have htr' : (∑ c : F.ConnectedComponent, leafTraceDiff (F.induce c.supp) w) = leafTraceDiff F w := htr.symm
  have hℓ' : (∑ c : F.ConnectedComponent, (#(F.induce c.supp).edgeFinset : ℝ)) = (#F.edgeFinset : ℝ) := hℓ.symm
  have hquad' : (∑ c : F.ConnectedComponent,
      leafDegVec (F.induce c.supp) ⬝ᵥ (leafInv (F.induce c.supp) w *ᵥ leafDegVec (F.induce c.supp))) =
      leafDegVec F ⬝ᵥ (leafInv F w *ᵥ leafDegVec F) := hquad.symm
  unfold starDelta
  simp_rw [hT_eq, div_eq_mul_inv, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [htr']
  congr 1
  congr 1
  rw [Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hℓ', hquad']

end ComponentDecomposition

section TreeAndSparseBound

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem degree_add_degree_le_card_edges_add_one (G : SimpleGraph U) [DecidableRel G.Adj]
    {u v : U} (hadj : G.Adj u v) :
    G.degree u + G.degree v ≤ #G.edgeFinset + 1 := by
  let f₁ : U → Sym2 U := fun x => s(u, x)
  let f₂ : U → Sym2 U := fun y => s(v, y)
  let S₁ := (G.neighborFinset u).image f₁
  let S₂ := ((G.neighborFinset v).erase u).image f₂
  have hinj1 : Set.InjOn f₁ (G.neighborFinset u) := by
    intro x _ y _ hxy
    simp only [f₁, Sym2.eq_iff] at hxy
    rcases hxy with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · rw [← h1, h2]
  have hinj2 : Set.InjOn f₂ ((G.neighborFinset v).erase u) := by
    intro x _ y _ hxy
    simp only [f₂, Sym2.eq_iff] at hxy
    rcases hxy with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · rw [← h1, h2]
  have hS1_card : S₁.card = G.degree u := by
    rw [Finset.card_image_of_injOn hinj1, SimpleGraph.card_neighborFinset_eq_degree]
  have hu_mem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm
  have hS2_card : S₂.card = G.degree v - 1 := by
    rw [Finset.card_image_of_injOn hinj2, Finset.card_erase_of_mem hu_mem,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_image] at he1 he2
    obtain ⟨x, _, rfl⟩ := he1
    obtain ⟨y, hy, hy_eq⟩ := he2
    rw [Finset.mem_erase] at hy
    rw [Sym2.eq_iff] at hy_eq
    rcases hy_eq with ⟨hvu, _⟩ | ⟨_, hyu⟩
    · exact hadj.ne hvu.symm
    · exact hy.1 hyu
  have hsub : S₁ ∪ S₂ ⊆ G.edgeFinset := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with he1 | he2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he1
      exact G.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G u x).mp hx)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he2
      exact G.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v y).mp (Finset.mem_erase.mp hy).2)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card] at hcard
  have hv_pos : 1 ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, hu_mem⟩
  omega

theorem edge_incident_of_degree_add_degree_eq (G : SimpleGraph U) [DecidableRel G.Adj]
    {u v : U} (hadj : G.Adj u v) (heq : G.degree u + G.degree v = #G.edgeFinset + 1) :
    ∀ e ∈ G.edgeFinset, u ∈ e ∨ v ∈ e := by
  let f₁ : U → Sym2 U := fun x => s(u, x)
  let f₂ : U → Sym2 U := fun y => s(v, y)
  let S₁ := (G.neighborFinset u).image f₁
  let S₂ := ((G.neighborFinset v).erase u).image f₂
  have hinj1 : Set.InjOn f₁ (G.neighborFinset u) := by
    intro x _ y _ hxy
    simp only [f₁, Sym2.eq_iff] at hxy
    rcases hxy with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · rw [← h1, h2]
  have hinj2 : Set.InjOn f₂ ((G.neighborFinset v).erase u) := by
    intro x _ y _ hxy
    simp only [f₂, Sym2.eq_iff] at hxy
    rcases hxy with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · rw [← h1, h2]
  have hS1_card : S₁.card = G.degree u := by
    rw [Finset.card_image_of_injOn hinj1, SimpleGraph.card_neighborFinset_eq_degree]
  have hu_mem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm
  have hS2_card : S₂.card = G.degree v - 1 := by
    rw [Finset.card_image_of_injOn hinj2, Finset.card_erase_of_mem hu_mem,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_image] at he1 he2
    obtain ⟨x, _, rfl⟩ := he1
    obtain ⟨y, hy, hy_eq⟩ := he2
    rw [Finset.mem_erase] at hy
    rw [Sym2.eq_iff] at hy_eq
    rcases hy_eq with ⟨hvu, _⟩ | ⟨_, hyu⟩
    · exact hadj.ne hvu.symm
    · exact hy.1 hyu
  have hsub : S₁ ∪ S₂ ⊆ G.edgeFinset := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with he1 | he2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he1
      exact G.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G u x).mp hx)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he2
      exact G.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v y).mp (Finset.mem_erase.mp hy).2)
  have hv_pos : 1 ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, hu_mem⟩
  have hcard_eq : (S₁ ∪ S₂).card = G.edgeFinset.card := by
    rw [Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card]
    omega
  have hunion : S₁ ∪ S₂ = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  intro e he
  rw [← hunion, Finset.mem_union] at he
  rcases he with he1 | he2
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he1
    exact Or.inl (Sym2.mem_mk_left u x)
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he2
    exact Or.inr (Sym2.mem_mk_left v y)

theorem two_mul_degSqSum_eq_sum_adj (G : SimpleGraph U) [DecidableRel G.Adj] :
    2 * degSqSum G = ∑ i : U, ∑ j : U, if G.Adj i j then (G.degree i + G.degree j : ℝ) else 0 := by
  have hs1 : ∑ i : U, ∑ j : U, (if G.Adj i j then (G.degree i : ℝ) else 0) = degSqSum G := by
    unfold degSqSum
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdeg : (G.degree i : ℝ) = ∑ j : U, if G.Adj i j then 1 else 0 :=
      G.degree_eq_sum_if_adj (R := ℝ) i
    calc ∑ j : U, (if G.Adj i j then (G.degree i : ℝ) else 0)
        = (G.degree i : ℝ) * ∑ j : U, (if G.Adj i j then 1 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = (G.degree i : ℝ) ^ 2 := by rw [← hdeg, sq]
  have hs2 : ∑ i : U, ∑ j : U, (if G.Adj i j then (G.degree j : ℝ) else 0) = degSqSum G := by
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, j, 2, i]
      rw [if_congr (SimpleGraph.adj_comm G i j) rfl rfl]
    exact hs1
  have hsplit : ∑ i : U, ∑ j : U, (if G.Adj i j then (G.degree i + G.degree j : ℝ) else 0) =
      (∑ i : U, ∑ j : U, if G.Adj i j then (G.degree i : ℝ) else 0) +
        (∑ i : U, ∑ j : U, if G.Adj i j then (G.degree j : ℝ) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [hsplit, hs1, hs2, two_mul]

theorem degSqSum_le_edges_mul_edges_add_one (G : SimpleGraph U) [DecidableRel G.Adj] :
    degSqSum G ≤ (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) := by
  have h2 : 2 * degSqSum G ≤ 2 * (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) := by
    rw [two_mul_degSqSum_eq_sum_adj]
    have hle : ∑ i : U, ∑ j : U, (if G.Adj i j then (G.degree i + G.degree j : ℝ) else 0) ≤
        ∑ i : U, ∑ j : U, (if G.Adj i j then ((#G.edgeFinset : ℝ) + 1) else 0) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hadj
      · exact_mod_cast degree_add_degree_le_card_edges_add_one G hadj
      · exact le_rfl
    have hsum_adj : ∑ i : U, ∑ j : U, (if G.Adj i j then ((#G.edgeFinset : ℝ) + 1) else 0) =
        2 * (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) := by
      have hcnt : ∑ i : U, ∑ j : U, (if G.Adj i j then (1 : ℝ) else 0) = 2 * (#G.edgeFinset : ℝ) := by
        simp_rw [← G.degree_eq_sum_if_adj (R := ℝ)]
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      calc ∑ i : U, ∑ j : U, (if G.Adj i j then ((#G.edgeFinset : ℝ) + 1) else 0)
          = (∑ i : U, ∑ j : U, (if G.Adj i j then (1 : ℝ) else 0)) * ((#G.edgeFinset : ℝ) + 1) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        _ = 2 * (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) := by rw [hcnt]
    linarith
  linarith

theorem deg_add_eq_of_degSqSum_eq (G : SimpleGraph U) [DecidableRel G.Adj]
    (heq : degSqSum G = (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1))
    {u v : U} (hadj : G.Adj u v) :
    G.degree u + G.degree v = #G.edgeFinset + 1 := by
  have hcnt : ∑ i : U, ∑ j : U, (if G.Adj i j then ((#G.edgeFinset : ℝ) + 1) else 0) =
      2 * (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) := by
    have h1 : ∑ i : U, ∑ j : U, (if G.Adj i j then (1 : ℝ) else 0) = 2 * (#G.edgeFinset : ℝ) := by
      simp_rw [← G.degree_eq_sum_if_adj (R := ℝ)]
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    calc ∑ i : U, ∑ j : U, (if G.Adj i j then ((#G.edgeFinset : ℝ) + 1) else 0)
        = (∑ i : U, ∑ j : U, (if G.Adj i j then (1 : ℝ) else 0)) * ((#G.edgeFinset : ℝ) + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = 2 * (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) := by rw [h1]
  have hdiff0 : ∑ i : U, ∑ j : U,
      (if G.Adj i j then ((#G.edgeFinset : ℝ) + 1) - (G.degree i + G.degree j : ℝ) else 0) = 0 := by
    have hsub : ∑ i : U, ∑ j : U,
        (if G.Adj i j then ((#G.edgeFinset : ℝ) + 1) - (G.degree i + G.degree j : ℝ) else 0) =
        2 * (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) - 2 * degSqSum G := by
      rw [two_mul_degSqSum_eq_sum_adj, ← hcnt, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    linarith
  have hterm : ∑ j : U, (if G.Adj u j then ((#G.edgeFinset : ℝ) + 1) - (G.degree u + G.degree j : ℝ) else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs with h
      · have := degree_add_degree_le_card_edges_add_one G h
        have : (G.degree i + G.degree j : ℝ) ≤ (#G.edgeFinset : ℝ) + 1 := by exact_mod_cast this
        linarith
      · exact le_rfl).mp hdiff0 u (Finset.mem_univ u)
  have huv := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
    split_ifs with h
    · have := degree_add_degree_le_card_edges_add_one G h
      have : (G.degree u + G.degree j : ℝ) ≤ (#G.edgeFinset : ℝ) + 1 := by exact_mod_cast this
      linarith
    · exact le_rfl).mp hterm v (Finset.mem_univ v)
  rw [if_pos hadj] at huv
  have hR : (G.degree u + G.degree v : ℝ) = ((#G.edgeFinset + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hR

theorem exists_starGraph_of_connected_extremal (G : SimpleGraph U) [DecidableRel G.Adj]
    (hconn : G.Connected) (hpos : 0 < #G.edgeFinset)
    (hq : Fintype.card U = #G.edgeFinset + 1)
    (hS2 : degSqSum G = (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1)) :
    ∃ center : U, G = SimpleGraph.starGraph center := by
  have htree : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card, hq]⟩
  have hclique3 : G.CliqueFree 3 := htree.isAcyclic.cliqueFree_three
  have hedges_ne : G.edgeFinset.Nonempty := Finset.card_pos.mp hpos
  obtain ⟨e, he⟩ := hedges_ne
  obtain ⟨u, v⟩ := e
  have hadj : G.Adj u v := G.mem_edgeFinset.mp he
  have hinc : ∀ a b, G.Adj a b → ∀ e' ∈ G.edgeFinset, a ∈ e' ∨ b ∈ e' := fun a b hab =>
    edge_incident_of_degree_add_degree_eq G hab (deg_add_eq_of_degSqSum_eq G hS2 hab)
  have hdeg_one : G.degree u = 1 ∨ G.degree v = 1 := by
    by_contra hnor
    push Not at hnor
    have hu_ge : 2 ≤ G.degree u := by
      have hu1 : 1 ≤ G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr hadj⟩
      omega
    have hv_ge : 2 ≤ G.degree v := by
      have hv1 : 1 ≤ G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm⟩
      omega
    have hx_ex : ((G.neighborFinset u).erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr hadj),
        SimpleGraph.card_neighborFinset_eq_degree]
      omega
    have hy_ex : ((G.neighborFinset v).erase u).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨x, hx⟩ := hx_ex
    obtain ⟨y, hy⟩ := hy_ex
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx hy
    have hxy_ne : x ≠ y := by
      rintro rfl
      refine hclique3 {u, v, x} ?_
      exact SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj, hx.2, hy.2⟩
    have he_vy : s(v, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hy.2
    have hux_inc := hinc u x hx.2 s(v, y) he_vy
    simp only [Sym2.mem_iff] at hux_inc
    rcases hux_inc with (h1 | h2) | (h3 | h4)
    · exact hadj.ne h1
    · exact hy.1 h2.symm
    · exact hx.1 h3
    · exact hxy_ne h4
  have hexists_all_inc : ∃ c : U, ∀ e' ∈ G.edgeFinset, c ∈ e' := by
    rcases hdeg_one with hu1 | hv1
    · refine ⟨v, fun e' he' => ?_⟩
      rcases hinc u v hadj e' he' with hu | hv
      · have hu_nf : G.neighborFinset u = {v} := by
          symm
          refine Finset.eq_of_subset_of_card_le (by simp [SimpleGraph.mem_neighborFinset, hadj]) ?_
          rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hu1]
        obtain ⟨a, b⟩ := e'
        have hab : G.Adj a b := G.mem_edgeFinset.mp he'
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · have hb : b ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u b).mpr hab
          rw [hu_nf, Finset.mem_singleton] at hb
          subst hb; simp
        · have ha : a ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u a).mpr hab.symm
          rw [hu_nf, Finset.mem_singleton] at ha
          subst ha; simp
      · exact hv
    · refine ⟨u, fun e' he' => ?_⟩
      rcases hinc u v hadj e' he' with hu | hv
      · exact hu
      · have hv_nf : G.neighborFinset v = {u} := by
          symm
          refine Finset.eq_of_subset_of_card_le (by simp [SimpleGraph.mem_neighborFinset, hadj.symm]) ?_
          rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hv1]
        obtain ⟨a, b⟩ := e'
        have hab : G.Adj a b := G.mem_edgeFinset.mp he'
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · have hb : b ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v b).mpr hab
          rw [hv_nf, Finset.mem_singleton] at hb
          subst hb; simp
        · have ha : a ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v a).mpr hab.symm
          rw [hv_nf, Finset.mem_singleton] at ha
          subst ha; simp
  obtain ⟨c, hc⟩ := hexists_all_inc
  refine ⟨c, ?_⟩
  ext x y
  rw [SimpleGraph.starGraph_adj]
  constructor
  · intro hxy
    have hm : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hxy
    have hcm := hc s(x, y) hm
    rw [Sym2.mem_iff] at hcm
    exact ⟨hxy.ne, hcm.imp Eq.symm Eq.symm⟩
  · rintro ⟨hne, hxy⟩
    have hadj_c : ∀ z : U, z ≠ c → G.Adj c z := fun z hzc => by
      obtain ⟨p⟩ := hconn z c
      cases p with
      | nil => exact absurd rfl hzc
      | @cons _ w _ hzw _ =>
        have hcw := hc s(z, w) (G.mem_edgeFinset.mpr hzw)
        rw [Sym2.mem_iff] at hcw
        rcases hcw with hcz | hcw
        · exact absurd hcz.symm hzc
        · rw [hcw]; exact hzw.symm
    rcases hxy with rfl | rfl
    · exact hadj_c y hne.symm
    · exact (hadj_c x hne).symm

end TreeAndSparseBound

section Theorem2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Predicate for `F` consisting of one star `K_{1, ℓ}` and `k - ℓ - 1` isolated vertices. -/
def IsStarWithIsolates (F : SimpleGraph ι) [DecidableRel F.Adj] (ℓ : ℕ) : Prop :=
  ∃ center : ι, F.degree center = ℓ ∧ ∀ u v, F.Adj u v → u = center ∨ v = center

/-- Concrete `K_{1, ℓ} ∪ (k - ℓ - 1) K_1` graph on `Fin k` centered at `0`. -/
def starWithIsolatesGraph (k ℓ : ℕ) (_hℓ1 : 1 ≤ ℓ) (_hℓ2 : ℓ ≤ k - 1) : SimpleGraph (Fin k) where
  Adj i j := (i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ ℓ) ∨ (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ ℓ)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;> omega⟩

instance instDecidableRelStarWithIsolatesGraph (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ k - 1) :
    DecidableRel (starWithIsolatesGraph k ℓ hℓ1 hℓ2).Adj :=
  fun i j => inferInstanceAs (Decidable ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ ℓ) ∨
    (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ ℓ)))

theorem starWithIsolatesGraph_isStarWithIsolates (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ k - 1) :
    IsStarWithIsolates (starWithIsolatesGraph k ℓ hℓ1 hℓ2) ℓ := by
  have hk0 : 0 < k := by omega
  let zero : Fin k := ⟨0, hk0⟩
  refine ⟨zero, ?_, fun u v huv => ?_⟩
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : (starWithIsolatesGraph k ℓ hℓ1 hℓ2).neighborFinset zero =
        Finset.univ.filter (fun j : Fin k => 1 ≤ j.val ∧ j.val ≤ ℓ) := by
      ext j
      rw [SimpleGraph.mem_neighborFinset]
      simp [starWithIsolatesGraph, zero]
    rw [hnf]
    exact Finset.card_bij (fun j _ => j.val - 1)
      (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
      (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        ext; omega)
      (fun n hn => by
        have hn' := Finset.mem_range.mp hn
        exact ⟨⟨n + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
          by simp⟩) |>.trans (Finset.card_range ℓ)
  · rcases huv with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext h2)

theorem card_edges_of_isStarWithIsolates (F : SimpleGraph ι) [DecidableRel F.Adj] (ℓ : ℕ)
    (hstar : IsStarWithIsolates F ℓ) : #F.edgeFinset = ℓ := by
  obtain ⟨c, hc_deg, hc_inc⟩ := hstar
  have hsum : ∑ v : ι, F.degree v = 2 * ℓ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hc_deg]
    have hother : ∑ v ∈ Finset.univ.erase c, F.degree v = ℓ := by
      have hdeg_v : ∀ v ∈ Finset.univ.erase c, F.degree v = if F.Adj c v then 1 else 0 := by
        intro v hv
        have hvc : v ≠ c := (Finset.mem_erase.mp hv).1
        split_ifs with hadj
        · rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
          refine ⟨c, hadj.symm, fun w hw => ?_⟩
          rcases hc_inc v w hw with h1 | h2
          · exact absurd h1 hvc
          · exact h2
        · rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hvw : F.Adj v w := (SimpleGraph.mem_neighborFinset F v w).mp hw
          rcases hc_inc v w hvw with h1 | rfl
          · exact hvc h1
          · exact hadj hvw.symm
      rw [Finset.sum_congr rfl hdeg_v]
      have hnf : ∑ v ∈ Finset.univ.erase c, (if F.Adj c v then 1 else 0) = F.degree c := by
        rw [← Finset.sum_filter (p := fun v => F.Adj c v)]
        have heq : (Finset.univ.erase c).filter (fun v => F.Adj c v) = F.neighborFinset c := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
          exact fun h => h.ne.symm
        rw [heq, ← Finset.card_eq_sum_ones, SimpleGraph.card_neighborFinset_eq_degree]
      rw [hnf, hc_deg]
    rw [hother, two_mul]
  have hs := F.sum_degrees_eq_twice_card_edges
  omega

theorem starDelta_of_isStarWithIsolates [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj]
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hstar : IsStarWithIsolates F ℓ)
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) :
    let k := (Fintype.card ι : ℝ)
    let T := m + k + w * (ℓ : ℝ)
    starDelta F m w =
      w * (ℓ : ℝ) * (4 * w * (m + k - (ℓ : ℝ) - 1) - 3) /
        (2 * T * (1 + w * ((ℓ : ℝ) + 1))) := by
  intro k T
  letI : DecidableEq F.ConnectedComponent := Classical.decEq _
  obtain ⟨center, hc_deg, hc_inc⟩ := hstar
  have hedges : #F.edgeFinset = ℓ := card_edges_of_isStarWithIsolates F ℓ ⟨center, hc_deg, hc_inc⟩
  let c₀ : F.ConnectedComponent := F.connectedComponentMk center
  have hc₀_supp : ∀ x : ι, x ∈ c₀.supp ↔ x = center ∨ F.Adj center x := fun x => by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, eq_comm, SimpleGraph.ConnectedComponent.eq]
    constructor
    · rintro ⟨p⟩
      have hwalk : ∀ {a b : ι}, F.Walk a b → (a = center ∨ F.Adj center a) →
          (b = center ∨ F.Adj center b) := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons u v w huv _ ih =>
          intro hu
          have hv : v = center ∨ F.Adj center v := by
            rcases hc_inc u v huv with rfl | rfl
            · exact Or.inr huv
            · exact Or.inl rfl
          exact ih hv
      exact hwalk p (Or.inl rfl)
    · rintro (rfl | hcx)
      · exact SimpleGraph.Reachable.refl _
      · exact hcx.reachable
  have hother_zero : ∀ c : F.ConnectedComponent, c ≠ c₀ →
      #(F.induce c.supp).edgeFinset = 0 := fun c hne => by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ he
    have hadj : F.Adj x.1 y.1 := (F.induce c.supp).mem_edgeFinset.mp he
    have hx₀ : x.1 ∈ c₀.supp := (hc₀_supp x.1).mpr (by
      rcases hc_inc x.1 y.1 hadj with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hadj.symm)
    have hxc : x.1 ∈ c.supp := x.2
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₀ hxc
    exact hne (hxc.symm.trans hx₀)
  have hc₀_edges : #(F.induce c₀.supp).edgeFinset = ℓ := by
    have hsum := sum_card_edgeFinset_induce_supp F
    rw [hedges, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)] at hsum
    have hrest : ∑ c ∈ Finset.univ.erase c₀, #(F.induce c.supp).edgeFinset = 0 :=
      Finset.sum_eq_zero fun c hc => hother_zero c (Finset.mem_erase.mp hc).1
    omega
  have hc₀_card : Fintype.card c₀.supp = ℓ + 1 := by
    have heq : (Finset.univ : Finset c₀.supp).map ⟨Subtype.val, Subtype.val_injective⟩ =
        insert center (F.neighborFinset center) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, Subtype.exists,
        true_and, Finset.mem_insert, SimpleGraph.mem_neighborFinset, hc₀_supp]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro h; exact ⟨x, h, rfl⟩
    have hcard := congrArg Finset.card heq
    rw [Finset.card_map, Finset.card_univ, Finset.card_insert_of_notMem
      (fun h => F.irrefl ((SimpleGraph.mem_neighborFinset F center center).mp h)),
      SimpleGraph.card_neighborFinset_eq_degree, hc_deg] at hcard
    exact hcard
  have hc₀_star : F.induce c₀.supp = SimpleGraph.starGraph ⟨center, rfl⟩ := by
    ext x y
    rw [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj]
    constructor
    · intro hxy
      refine ⟨fun h => hxy.ne (congrArg Subtype.val h), ?_⟩
      rcases hc_inc x.1 y.1 hxy with hx | hy
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext hy)
    · rintro ⟨hne, hxy⟩
      rcases hxy with rfl | rfl
      · have hy := (hc₀_supp y.1).mp y.2
        rcases hy with hyc | hadj
        · exact absurd (Subtype.ext hyc.symm) hne
        · exact hadj
      · have hx := (hc₀_supp x.1).mp x.2
        rcases hx with hxc | hadj
        · exact absurd (Subtype.ext hxc) hne
        · exact hadj.symm
  have hc₀_cm : (F.induce c₀.supp).IsCompleteMultipartite := by
    rw [hc₀_star]
    exact SimpleGraph.IsCompleteMultipartite.starGraph (r := (⟨center, rfl⟩ : c₀.supp))
  have hc₀_S2 : degSqSum (F.induce c₀.supp) = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
    unfold degSqSum
    have hc_deg' : (F.induce c₀.supp).degree ⟨center, rfl⟩ = ℓ := by
      rw [degree_induce_supp_eq, hc_deg]
    have hother_deg : ∀ x ∈ Finset.univ.erase (⟨center, rfl⟩ : c₀.supp),
        (F.induce c₀.supp).degree x = 1 := fun x hx => by
      have hne : x.1 ≠ center := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      have hx_adj : F.Adj center x.1 := ((hc₀_supp x.1).mp x.2).resolve_left hne
      have hnf : F.neighborFinset x.1 = {center} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hxy
          exact (hc_inc x.1 y hxy).resolve_left hne
        · rintro rfl; exact hx_adj.symm
      rw [degree_induce_supp_eq, ← SimpleGraph.card_neighborFinset_eq_degree, hnf,
        Finset.card_singleton]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨center, rfl⟩ : c₀.supp)), hc_deg']
    have hrest : ∑ x ∈ Finset.univ.erase (⟨center, rfl⟩ : c₀.supp),
        ((F.induce c₀.supp).degree x : ℝ) ^ 2 = (ℓ : ℝ) := by
      have hconst : ∑ x ∈ Finset.univ.erase (⟨center, rfl⟩ : c₀.supp),
          ((F.induce c₀.supp).degree x : ℝ) ^ 2 =
          ∑ _ ∈ Finset.univ.erase (⟨center, rfl⟩ : c₀.supp), (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx => by rw [hother_deg x hx]; norm_num
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hc₀_card]
      simp [Nat.add_sub_cancel]
    rw [hrest]
    ring
  rw [starDelta_eq_sum_components F hm hw.le, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
  have hrest0 : ∑ c ∈ Finset.univ.erase c₀,
      starDelta (F.induce c.supp) (compHostWeight F m w c) w = 0 :=
    Finset.sum_eq_zero fun c hc =>
      starDelta_eq_zero_of_card_edges_eq_zero _ (hother_zero c (Finset.mem_erase.mp hc).1) _ _
  rw [hrest0, add_zero]
  haveI : Nonempty c₀.supp := ⟨⟨center, rfl⟩⟩
  have hm₀ : 0 ≤ compHostWeight F m w c₀ := compHostWeight_nonneg F hm hw.le c₀
  have heq₀ := (proposition_3_star_eq_iff (F.induce c₀.supp) hm₀ hw).mpr hc₀_cm
  have hT₀ : compHostWeight F m w c₀ + (Fintype.card c₀.supp : ℝ) +
      w * (#(F.induce c₀.supp).edgeFinset : ℝ) = T := by
    unfold compHostWeight T
    rw [hedges]
    ring
  rw [heq₀, hc₀_S2, hc₀_card, hc₀_edges]
  dsimp only [compHostWeight] at *
  rw [hedges, hc₀_card, hc₀_edges]
  have hT_eq : m + (k - ((ℓ + 1 : ℕ) : ℝ)) + w * ((ℓ : ℝ) - (ℓ : ℝ)) +
      ((ℓ + 1 : ℕ) : ℝ) + w * (ℓ : ℝ) = T := by
    dsimp [T, k]
    push_cast
    ring
  rw [hT_eq]
  push_cast
  congr 1
  ring

theorem starDelta_starWithIsolatesGraph (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ k - 1)
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) :
    let F := starWithIsolatesGraph k ℓ hℓ1 hℓ2
    let T := m + (k : ℝ) + w * (ℓ : ℝ)
    starDelta F m w =
      w * (ℓ : ℝ) * (4 * w * (m + (k : ℝ) - (ℓ : ℝ) - 1) - 3) /
        (2 * T * (1 + w * ((ℓ : ℝ) + 1))) := by
  have hk0 : 0 < k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  simpa [Fintype.card_fin] using
    starDelta_of_isStarWithIsolates (starWithIsolatesGraph k ℓ hℓ1 hℓ2) hℓ1
      (starWithIsolatesGraph_isStarWithIsolates k ℓ hℓ1 hℓ2) hm hw

private theorem comp_bound_algebra (m k ℓ r q : ℝ) (w S2 : ℝ) :
    (w * (4 * (m + (k - q) + w * (ℓ - r)) + q) - 3) * r - w * S2 =
      w * (r * (r + 1) - S2) + 3 * w * r * (r + 1 - q) +
        4 * w * (1 + w) * r * (ℓ - r) + r * (4 * w * (m + k - ℓ - 1) - 3) := by
  ring

theorem theorem_2_star_component_lower_bound [Nonempty ι]
    (F : SimpleGraph ι) [DecidableRel F.Adj]
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w) (c : F.ConnectedComponent) :
    let k := (Fintype.card ι : ℝ)
    let ℓ := (#F.edgeFinset : ℝ)
    let T := m + k + w * ℓ
    let q := (Fintype.card c.supp : ℝ)
    let r := (#(F.induce c.supp).edgeFinset : ℝ)
    starDelta (F.induce c.supp) (compHostWeight F m w c) w ≥
      w * (w * (r * (r + 1) - degSqSum (F.induce c.supp)) +
          3 * w * r * (r + 1 - q) + 4 * w * (1 + w) * r * (ℓ - r) +
          r * (4 * w * (m + k - ℓ - 1) - 3)) / (2 * T * (1 + w * q)) := by
  intro k ℓ T q r
  have : Nonempty c.supp := ⟨⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩⟩
  have hm_c := compHostWeight_nonneg F hm hw c
  have hp3 := proposition_3_star (F.induce c.supp) hm_c hw
  have hT_c : compHostWeight F m w c + q + w * r = T := by
    unfold compHostWeight T
    ring
  rw [ge_iff_le] at hp3 ⊢
  calc w * (w * (r * (r + 1) - degSqSum (F.induce c.supp)) +
          3 * w * r * (r + 1 - q) + 4 * w * (1 + w) * r * (ℓ - r) +
          r * (4 * w * (m + k - ℓ - 1) - 3)) / (2 * T * (1 + w * q))
      = w * ((w * (4 * compHostWeight F m w c + q) - 3) * r - w * degSqSum (F.induce c.supp)) /
          (2 * (compHostWeight F m w c + q + w * r) * (1 + w * q)) := by
          rw [hT_c]
          congr 1
          unfold compHostWeight
          dsimp only [k, ℓ, q, r]
          ring
    _ ≤ starDelta (F.induce c.supp) (compHostWeight F m w c) w := hp3

theorem connected_card_le_edges_add_one (F : SimpleGraph ι) [DecidableRel F.Adj]
    (c : F.ConnectedComponent) :
    Fintype.card c.supp ≤ #(F.induce c.supp).edgeFinset + 1 := by
  have hconn : (F.induce c.supp).Connected :=
    (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp c).prop
  have hle := hconn.card_vert_le_card_edgeSet_add_one
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← (F.induce c.supp).edgeFinset_card] at hle

theorem theorem_2_star_pos_of_threshold [Nonempty ι]
    (F : SimpleGraph ι) [DecidableRel F.Adj]
    (hF_pos : 0 < #F.edgeFinset)
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w)
    (hthresh : 4 * w * (m + (Fintype.card ι : ℝ) - (#F.edgeFinset : ℝ) - 1) > 3) :
    0 < starDelta F m w := by
  have hk0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hℓ0 : (0 : ℝ) < #F.edgeFinset := Nat.cast_pos.mpr hF_pos
  have hT : 0 < m + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ) := by positivity
  rw [starDelta_eq_sum_components F hm hw.le]
  have hex_c : ∃ c₀ : F.ConnectedComponent, 0 < #(F.induce c₀.supp).edgeFinset := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ c : F.ConnectedComponent, #(F.induce c.supp).edgeFinset = 0 :=
      Finset.sum_eq_zero fun c _ => Nat.eq_zero_of_le_zero (hnone c)
    rw [sum_card_edgeFinset_induce_supp] at h0
    omega
  obtain ⟨c₀, hc₀⟩ := hex_c
  refine Finset.sum_pos' (fun c _ => ?_) ⟨c₀, Finset.mem_univ _, ?_⟩
  · by_cases hrc : #(F.induce c.supp).edgeFinset = 0
    · rw [starDelta_eq_zero_of_card_edges_eq_zero _ hrc]
    · have hrc_pos : 0 < (#(F.induce c.supp).edgeFinset : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrc)
      have hlow := theorem_2_star_component_lower_bound F hm hw.le c
      have hS2 := degSqSum_le_edges_mul_edges_add_one (F.induce c.supp)
      have hq : (Fintype.card c.supp : ℝ) ≤ (#(F.induce c.supp).edgeFinset : ℝ) + 1 := by
        exact_mod_cast connected_card_le_edges_add_one F c
      have hr_le : (#(F.induce c.supp).edgeFinset : ℝ) ≤ (#F.edgeFinset : ℝ) := by
        exact_mod_cast card_edgeFinset_induce_supp_le F c
      have hq_pos : (0 : ℝ) < Fintype.card c.supp :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩⟩)
      have hden : 0 < 2 * (m + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)) *
          (1 + w * (Fintype.card c.supp : ℝ)) := by positivity
      have hnum_nn : 0 ≤ w * (w * ((#(F.induce c.supp).edgeFinset : ℝ) *
            ((#(F.induce c.supp).edgeFinset : ℝ) + 1) - degSqSum (F.induce c.supp)) +
          3 * w * (#(F.induce c.supp).edgeFinset : ℝ) *
            ((#(F.induce c.supp).edgeFinset : ℝ) + 1 - (Fintype.card c.supp : ℝ)) +
          4 * w * (1 + w) * (#(F.induce c.supp).edgeFinset : ℝ) *
            ((#F.edgeFinset : ℝ) - (#(F.induce c.supp).edgeFinset : ℝ)) +
          (#(F.induce c.supp).edgeFinset : ℝ) *
            (4 * w * (m + (Fintype.card ι : ℝ) - (#F.edgeFinset : ℝ) - 1) - 3)) := by
        refine mul_nonneg hw.le ?_
        have h1 : 0 ≤ w * ((#(F.induce c.supp).edgeFinset : ℝ) *
            ((#(F.induce c.supp).edgeFinset : ℝ) + 1) - degSqSum (F.induce c.supp)) :=
          mul_nonneg hw.le (sub_nonneg.mpr hS2)
        have h2 : 0 ≤ 3 * w * (#(F.induce c.supp).edgeFinset : ℝ) *
            ((#(F.induce c.supp).edgeFinset : ℝ) + 1 - (Fintype.card c.supp : ℝ)) :=
          mul_nonneg (mul_nonneg (by positivity) hrc_pos.le) (sub_nonneg.mpr hq)
        have h3 : 0 ≤ 4 * w * (1 + w) * (#(F.induce c.supp).edgeFinset : ℝ) *
            ((#F.edgeFinset : ℝ) - (#(F.induce c.supp).edgeFinset : ℝ)) :=
          mul_nonneg (mul_nonneg (by positivity) hrc_pos.le) (sub_nonneg.mpr hr_le)
        have h4 : 0 ≤ (#(F.induce c.supp).edgeFinset : ℝ) *
            (4 * w * (m + (Fintype.card ι : ℝ) - (#F.edgeFinset : ℝ) - 1) - 3) :=
          mul_nonneg hrc_pos.le (sub_pos.mpr hthresh).le
        linarith
      exact (div_nonneg hnum_nn hden.le).trans hlow
  · have hrc_pos : (0 : ℝ) < (#(F.induce c₀.supp).edgeFinset : ℝ) := Nat.cast_pos.mpr hc₀
    have hlow := theorem_2_star_component_lower_bound F hm hw.le c₀
    have hS2 := degSqSum_le_edges_mul_edges_add_one (F.induce c₀.supp)
    have hq : (Fintype.card c₀.supp : ℝ) ≤ (#(F.induce c₀.supp).edgeFinset : ℝ) + 1 := by
      exact_mod_cast connected_card_le_edges_add_one F c₀
    have hr_le : (#(F.induce c₀.supp).edgeFinset : ℝ) ≤ (#F.edgeFinset : ℝ) := by
      exact_mod_cast card_edgeFinset_induce_supp_le F c₀
    have hq_pos : (0 : ℝ) < Fintype.card c₀.supp :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨c₀.nonempty_supp.some, c₀.nonempty_supp.some_mem⟩⟩)
    have hden : 0 < 2 * (m + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)) *
        (1 + w * (Fintype.card c₀.supp : ℝ)) := by positivity
    have hnum_pos : 0 < w * (w * ((#(F.induce c₀.supp).edgeFinset : ℝ) *
          ((#(F.induce c₀.supp).edgeFinset : ℝ) + 1) - degSqSum (F.induce c₀.supp)) +
        3 * w * (#(F.induce c₀.supp).edgeFinset : ℝ) *
          ((#(F.induce c₀.supp).edgeFinset : ℝ) + 1 - (Fintype.card c₀.supp : ℝ)) +
        4 * w * (1 + w) * (#(F.induce c₀.supp).edgeFinset : ℝ) *
          ((#F.edgeFinset : ℝ) - (#(F.induce c₀.supp).edgeFinset : ℝ)) +
        (#(F.induce c₀.supp).edgeFinset : ℝ) *
          (4 * w * (m + (Fintype.card ι : ℝ) - (#F.edgeFinset : ℝ) - 1) - 3)) := by
      refine mul_pos hw ?_
      have h1 : 0 ≤ w * ((#(F.induce c₀.supp).edgeFinset : ℝ) *
          ((#(F.induce c₀.supp).edgeFinset : ℝ) + 1) - degSqSum (F.induce c₀.supp)) :=
        mul_nonneg hw.le (sub_nonneg.mpr hS2)
      have h2 : 0 ≤ 3 * w * (#(F.induce c₀.supp).edgeFinset : ℝ) *
          ((#(F.induce c₀.supp).edgeFinset : ℝ) + 1 - (Fintype.card c₀.supp : ℝ)) :=
        mul_nonneg (mul_nonneg (by positivity) hrc_pos.le) (sub_nonneg.mpr hq)
      have h3 : 0 ≤ 4 * w * (1 + w) * (#(F.induce c₀.supp).edgeFinset : ℝ) *
          ((#F.edgeFinset : ℝ) - (#(F.induce c₀.supp).edgeFinset : ℝ)) :=
        mul_nonneg (mul_nonneg (by positivity) hrc_pos.le) (sub_nonneg.mpr hr_le)
      have h4 : 0 < (#(F.induce c₀.supp).edgeFinset : ℝ) *
          (4 * w * (m + (Fintype.card ι : ℝ) - (#F.edgeFinset : ℝ) - 1) - 3) :=
        mul_pos hrc_pos (sub_pos.mpr hthresh)
      linarith
    exact (div_pos hnum_pos hden).trans_le hlow

/-- Theorem 2 (sparse edge budget `1 ≤ ℓ ≤ k - 1`): `Δ > 0` holds for all rooted hosts of
weight `m ≥ 0` and all insertions with exactly `ℓ` edges iff `4 * w * (m + k - ℓ - 1) > 3`. -/
theorem theorem_2_iff {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ k - 1)
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (H : WeightedGraph V) (v : V),
      H.Connected → H.totalWeight = m →
      ∀ (F : SimpleGraph (Fin k)) [DecidableRel F.Adj], #F.edgeFinset = ℓ →
      0 < kemenyDelta H v F w hw.le) ↔
      4 * w * (m + (k : ℝ) - (ℓ : ℝ) - 1) > 3 := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro hall
    obtain ⟨V, _, _, H, v, hH_conn, hHm, hH_star⟩ := exists_centeredStar_host hm
    let F := starWithIsolatesGraph k ℓ hℓ1 hℓ2
    have hF_edges : #F.edgeFinset = ℓ :=
      card_edges_of_isStarWithIsolates F ℓ (starWithIsolatesGraph_isStarWithIsolates k ℓ hℓ1 hℓ2)
    have hF_pos : 0 < #F.edgeFinset := by omega
    have hpos := hall V H v hH_conn hHm F hF_edges
    rw [delta_separation H hH_conn v F w hw.le,
      (hostPenalty_eq_zero_iff H hH_conn v F hF_pos hw).mpr hH_star, zero_add, hHm,
      starDelta_starWithIsolatesGraph k ℓ hℓ1 hℓ2 hm hw] at hpos
    have hden : 0 < 2 * (m + (k : ℝ) + w * (ℓ : ℝ)) * (1 + w * ((ℓ : ℝ) + 1)) := by
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
      positivity
    rw [lt_div_iff₀ hden, zero_mul] at hpos
    have hℓR : (0 : ℝ) < w * (ℓ : ℝ) := mul_pos hw (Nat.cast_pos.mpr (by omega))
    have hsub : 0 < 4 * w * (m + (k : ℝ) - (ℓ : ℝ) - 1) - 3 :=
      (mul_pos_iff_of_pos_left hℓR).mp hpos
    linarith
  · intro hthresh V _ _ H v hH_conn hHm F _ hF_edges
    rw [delta_separation H hH_conn v F w hw.le, hHm]
    have hpen := hostPenalty_nonneg H hH_conn v F hw.le
    have hthresh' : 4 * w * (m + (Fintype.card (Fin k) : ℝ) - (#F.edgeFinset : ℝ) - 1) > 3 := by
      simpa [Fintype.card_fin, hF_edges] using hthresh
    have hstar_pos := theorem_2_star_pos_of_threshold F (by omega) hm hw hthresh'
    linarith

/-- Budget version of Theorem 2: `Δ > 0` for all nonempty insertions with at most `ℓ` edges
iff `4 * w * (m + k - ℓ - 1) > 3`. -/
theorem theorem_2_at_most_iff {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ k - 1)
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (H : WeightedGraph V) (v : V),
      H.Connected → H.totalWeight = m →
      ∀ (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      1 ≤ #F.edgeFinset → #F.edgeFinset ≤ ℓ →
      0 < kemenyDelta H v F w hw.le) ↔
      4 * w * (m + (k : ℝ) - (ℓ : ℝ) - 1) > 3 := by
  constructor
  · intro hall
    exact (theorem_2_iff hk hℓ1 hℓ2 hm hw).mp fun V _ _ H v hH hHm F _ hF =>
      hall V H v hH hHm F (by omega) (by omega)
  · intro hthresh V _ _ H v hH_conn hHm F _ hF1 hF2
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    rw [delta_separation H hH_conn v F w hw.le, hHm]
    have hpen := hostPenalty_nonneg H hH_conn v F hw.le
    have hF2R : (#F.edgeFinset : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hF2
    have hthresh' : 4 * w * (m + (Fintype.card (Fin k) : ℝ) - (#F.edgeFinset : ℝ) - 1) > 3 := by
      have hkfin : (Fintype.card (Fin k) : ℝ) = (k : ℝ) := by simp
      rw [hkfin]
      nlinarith
    have hstar_pos := theorem_2_star_pos_of_threshold F (by omega) hm hw hthresh'
    linarith

theorem theorem_2_boundary {V : Type*} [Fintype V] [DecidableEq V]
    (H : WeightedGraph V) (hH : H.Connected) (v : V)
    [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj]
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hF : #F.edgeFinset = ℓ)
    {w : ℝ} (hw : 0 < w)
    (heq : 4 * w * (H.totalWeight + (Fintype.card ι : ℝ) - (ℓ : ℝ) - 1) = 3) :
    0 ≤ kemenyDelta H v F w hw.le ∧
      (kemenyDelta H v F w hw.le = 0 ↔ H.IsCenteredStar v ∧ IsStarWithIsolates F ℓ) := by
  letI : DecidableEq F.ConnectedComponent := Classical.decEq _
  have hF_pos : 0 < #F.edgeFinset := by omega
  have hm := H.totalWeight_nonneg
  have hk0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hℓ0 : (0 : ℝ) < #F.edgeFinset := Nat.cast_pos.mpr hF_pos
  have hcomp_nn : ∀ c : F.ConnectedComponent,
      0 ≤ starDelta (F.induce c.supp) (compHostWeight F H.totalWeight w c) w := by
    intro c
    by_cases hrc : #(F.induce c.supp).edgeFinset = 0
    · rw [starDelta_eq_zero_of_card_edges_eq_zero _ hrc]
    · have hrc_pos : 0 < (#(F.induce c.supp).edgeFinset : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrc)
      have hlow := theorem_2_star_component_lower_bound F hm hw.le c
      dsimp only at hlow
      have hS2 := degSqSum_le_edges_mul_edges_add_one (F.induce c.supp)
      have hq : (Fintype.card c.supp : ℝ) ≤ (#(F.induce c.supp).edgeFinset : ℝ) + 1 := by
        exact_mod_cast connected_card_le_edges_add_one F c
      have hr_le : (#(F.induce c.supp).edgeFinset : ℝ) ≤ (#F.edgeFinset : ℝ) := by
        exact_mod_cast card_edgeFinset_induce_supp_le F c
      have hq_pos : (0 : ℝ) < Fintype.card c.supp :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩⟩)
      have hden : 0 < 2 * (H.totalWeight + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)) *
          (1 + w * (Fintype.card c.supp : ℝ)) := by positivity
      have heq' : 4 * w * (H.totalWeight + (Fintype.card ι : ℝ) - (#F.edgeFinset : ℝ) - 1) - 3 = 0 := by
        rw [hF]; linarith
      rw [heq', mul_zero, add_zero] at hlow
      have hnum_nn : 0 ≤ w * (w * ((#(F.induce c.supp).edgeFinset : ℝ) *
            ((#(F.induce c.supp).edgeFinset : ℝ) + 1) - degSqSum (F.induce c.supp)) +
          3 * w * (#(F.induce c.supp).edgeFinset : ℝ) *
            ((#(F.induce c.supp).edgeFinset : ℝ) + 1 - (Fintype.card c.supp : ℝ)) +
          4 * w * (1 + w) * (#(F.induce c.supp).edgeFinset : ℝ) *
            ((#F.edgeFinset : ℝ) - (#(F.induce c.supp).edgeFinset : ℝ))) := by
        refine mul_nonneg hw.le ?_
        have h1 : 0 ≤ w * ((#(F.induce c.supp).edgeFinset : ℝ) *
            ((#(F.induce c.supp).edgeFinset : ℝ) + 1) - degSqSum (F.induce c.supp)) :=
          mul_nonneg hw.le (sub_nonneg.mpr hS2)
        have h2 : 0 ≤ 3 * w * (#(F.induce c.supp).edgeFinset : ℝ) *
            ((#(F.induce c.supp).edgeFinset : ℝ) + 1 - (Fintype.card c.supp : ℝ)) :=
          mul_nonneg (mul_nonneg (by positivity) hrc_pos.le) (sub_nonneg.mpr hq)
        have h3 : 0 ≤ 4 * w * (1 + w) * (#(F.induce c.supp).edgeFinset : ℝ) *
            ((#F.edgeFinset : ℝ) - (#(F.induce c.supp).edgeFinset : ℝ)) :=
          mul_nonneg (mul_nonneg (by positivity) hrc_pos.le) (sub_nonneg.mpr hr_le)
        linarith
      exact (div_nonneg hnum_nn hden.le).trans hlow
  have hstar_nn : 0 ≤ starDelta F H.totalWeight w := by
    rw [starDelta_eq_sum_components F hm hw.le]
    exact Finset.sum_nonneg fun c _ => hcomp_nn c
  have hpen_nn := hostPenalty_nonneg H hH v F hw.le
  rw [delta_separation H hH v F w hw.le]
  refine ⟨add_nonneg hpen_nn hstar_nn, ?_⟩
  constructor
  · intro hdelta0
    have hpen0 : hostPenalty H v F w = 0 := by linarith
    have hH_star : H.IsCenteredStar v := (hostPenalty_eq_zero_iff H hH v F hF_pos hw).mp hpen0
    have hstar0 : starDelta F H.totalWeight w = 0 := by linarith
    rw [starDelta_eq_sum_components F hm hw.le] at hstar0
    have hcomp0 : ∀ c : F.ConnectedComponent,
        starDelta (F.induce c.supp) (compHostWeight F H.totalWeight w c) w = 0 := fun c =>
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hcomp_nn c).mp hstar0 c (Finset.mem_univ c)
    have hex_c : ∃ c : F.ConnectedComponent, 0 < #(F.induce c.supp).edgeFinset := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ c : F.ConnectedComponent, #(F.induce c.supp).edgeFinset = 0 :=
        Finset.sum_eq_zero fun c _ => Nat.eq_zero_of_le_zero (hnone c)
      rw [sum_card_edgeFinset_induce_supp] at h0
      omega
    obtain ⟨c, hrc_pos_nat⟩ := hex_c
    have hrc_pos : (0 : ℝ) < (#(F.induce c.supp).edgeFinset : ℝ) := Nat.cast_pos.mpr hrc_pos_nat
    have hlow := theorem_2_star_component_lower_bound F hm hw.le c
    dsimp only at hlow
    have hS2 := degSqSum_le_edges_mul_edges_add_one (F.induce c.supp)
    have hq : (Fintype.card c.supp : ℝ) ≤ (#(F.induce c.supp).edgeFinset : ℝ) + 1 := by
      exact_mod_cast connected_card_le_edges_add_one F c
    have hr_le : (#(F.induce c.supp).edgeFinset : ℝ) ≤ (#F.edgeFinset : ℝ) := by
      exact_mod_cast card_edgeFinset_induce_supp_le F c
    have hq_pos : (0 : ℝ) < Fintype.card c.supp :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩⟩)
    have hden : 0 < 2 * (H.totalWeight + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)) *
        (1 + w * (Fintype.card c.supp : ℝ)) := by positivity
    have heq' : 4 * w * (H.totalWeight + (Fintype.card ι : ℝ) - (#F.edgeFinset : ℝ) - 1) - 3 = 0 := by
      rw [hF]; linarith
    rw [heq', mul_zero, add_zero, hcomp0 c] at hlow
    have h1 : 0 ≤ w * ((#(F.induce c.supp).edgeFinset : ℝ) *
        ((#(F.induce c.supp).edgeFinset : ℝ) + 1) - degSqSum (F.induce c.supp)) :=
      mul_nonneg hw.le (sub_nonneg.mpr hS2)
    have h2 : 0 ≤ 3 * w * (#(F.induce c.supp).edgeFinset : ℝ) *
        ((#(F.induce c.supp).edgeFinset : ℝ) + 1 - (Fintype.card c.supp : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) hrc_pos.le) (sub_nonneg.mpr hq)
    have h3 : 0 ≤ 4 * w * (1 + w) * (#(F.induce c.supp).edgeFinset : ℝ) *
        ((#F.edgeFinset : ℝ) - (#(F.induce c.supp).edgeFinset : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) hrc_pos.le) (sub_nonneg.mpr hr_le)
    have hnum_le0 : w * (w * ((#(F.induce c.supp).edgeFinset : ℝ) *
          ((#(F.induce c.supp).edgeFinset : ℝ) + 1) - degSqSum (F.induce c.supp)) +
        3 * w * (#(F.induce c.supp).edgeFinset : ℝ) *
          ((#(F.induce c.supp).edgeFinset : ℝ) + 1 - (Fintype.card c.supp : ℝ)) +
        4 * w * (1 + w) * (#(F.induce c.supp).edgeFinset : ℝ) *
          ((#F.edgeFinset : ℝ) - (#(F.induce c.supp).edgeFinset : ℝ))) ≤ 0 := by
      rw [ge_iff_le] at hlow
      simpa using (div_le_iff₀ hden).mp hlow
    have hsum_le0 : w * ((#(F.induce c.supp).edgeFinset : ℝ) *
          ((#(F.induce c.supp).edgeFinset : ℝ) + 1) - degSqSum (F.induce c.supp)) +
        3 * w * (#(F.induce c.supp).edgeFinset : ℝ) *
          ((#(F.induce c.supp).edgeFinset : ℝ) + 1 - (Fintype.card c.supp : ℝ)) +
        4 * w * (1 + w) * (#(F.induce c.supp).edgeFinset : ℝ) *
          ((#F.edgeFinset : ℝ) - (#(F.induce c.supp).edgeFinset : ℝ)) ≤ 0 :=
      nonpos_of_mul_nonpos_right hnum_le0 hw
    have hS2_eq : degSqSum (F.induce c.supp) =
        (#(F.induce c.supp).edgeFinset : ℝ) * ((#(F.induce c.supp).edgeFinset : ℝ) + 1) := by
      have : w * ((#(F.induce c.supp).edgeFinset : ℝ) *
          ((#(F.induce c.supp).edgeFinset : ℝ) + 1) - degSqSum (F.induce c.supp)) = 0 := by linarith
      rcases mul_eq_zero.mp this with hw0 | h0
      · exact absurd hw0 hw.ne'
      · linarith
    have hq_eq : Fintype.card c.supp = #(F.induce c.supp).edgeFinset + 1 := by
      have : 3 * w * (#(F.induce c.supp).edgeFinset : ℝ) *
          ((#(F.induce c.supp).edgeFinset : ℝ) + 1 - (Fintype.card c.supp : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with hpre | h0
      · exfalso
        have : 0 < 3 * w * (#(F.induce c.supp).edgeFinset : ℝ) := by positivity
        linarith
      · have hqR : (Fintype.card c.supp : ℝ) = ((#(F.induce c.supp).edgeFinset + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hqR
    have hr_eq : #(F.induce c.supp).edgeFinset = #F.edgeFinset := by
      have : 4 * w * (1 + w) * (#(F.induce c.supp).edgeFinset : ℝ) *
          ((#F.edgeFinset : ℝ) - (#(F.induce c.supp).edgeFinset : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with hpre | h0
      · exfalso
        have : 0 < 4 * w * (1 + w) * (#(F.induce c.supp).edgeFinset : ℝ) := by positivity
        linarith
      · have hrR : (#(F.induce c.supp).edgeFinset : ℝ) = (#F.edgeFinset : ℝ) := by linarith
        exact_mod_cast hrR
    obtain ⟨center_c, hc_star⟩ :=
      exists_starGraph_of_connected_extremal (F.induce c.supp)
        (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp c).prop
        hrc_pos_nat hq_eq hS2_eq
    have hother_edges : ∀ c' : F.ConnectedComponent, c' ≠ c →
        #(F.induce c'.supp).edgeFinset = 0 := fun c' hc' => by
      have hsum := sum_card_edgeFinset_induce_supp F
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hr_eq] at hsum
      have hrest0 : ∑ d ∈ Finset.univ.erase c, #(F.induce d.supp).edgeFinset = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hrest0) c' (Finset.mem_erase.mpr ⟨hc', Finset.mem_univ _⟩)
    refine ⟨hH_star, ⟨center_c.1, ?_, fun u_1 u_2 hadj => ?_⟩⟩
    · have hdeg_center : (F.induce c.supp).degree center_c = Fintype.card c.supp - 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnf : (F.induce c.supp).neighborFinset center_c = Finset.univ.erase center_c := by
          ext y
          simp [SimpleGraph.mem_neighborFinset, hc_star, ne_comm]
        rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ center_c), Finset.card_univ]
      rw [← degree_induce_supp_eq F c center_c, hdeg_center, hq_eq, hr_eq, hF]
      omega
    · let cu := F.connectedComponentMk u_1
      have hcu_c : cu = c := by
        by_contra hne
        have he0 := hother_edges cu hne
        have hm_mem : s(⟨u_1, rfl⟩, ⟨u_2, (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable)⟩) ∈
            (F.induce cu.supp).edgeFinset :=
          (F.induce cu.supp).mem_edgeFinset.mpr hadj
        rw [Finset.card_eq_zero.mp he0] at hm_mem
        simp at hm_mem
      have hu1 : u_1 ∈ c.supp := by rw [← hcu_c]; exact rfl
      have hu2 : u_2 ∈ c.supp := by
        rw [← hcu_c, SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
      have hadj_c : (F.induce c.supp).Adj ⟨u_1, hu1⟩ ⟨u_2, hu2⟩ := hadj
      rw [hc_star, SimpleGraph.starGraph_adj] at hadj_c
      rcases hadj_c.2 with h1 | h2
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val h2)
  · rintro ⟨hH_star, hF_star⟩
    have hpen0 := (hostPenalty_eq_zero_iff H hH v F hF_pos hw).mpr hH_star
    have hstar0 := starDelta_of_isStarWithIsolates F hℓ1 hF_star hm hw
    dsimp only at hstar0
    rw [heq, sub_self, mul_zero, zero_div] at hstar0
    linarith

theorem theorem_2_below {V : Type*} [Fintype V] [DecidableEq V]
    (H : WeightedGraph V) (hH : H.Connected) (v : V) (hstar : H.IsCenteredStar v)
    {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ k - 1)
    {w : ℝ} (hw : 0 < w)
    (hbelow : 4 * w * (H.totalWeight + (k : ℝ) - (ℓ : ℝ) - 1) < 3) :
    kemenyDelta H v (starWithIsolatesGraph k ℓ hℓ1 hℓ2) w hw.le < 0 := by
  have hk0 : 0 < k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  let F := starWithIsolatesGraph k ℓ hℓ1 hℓ2
  have hF_edges : #F.edgeFinset = ℓ :=
    card_edges_of_isStarWithIsolates F ℓ (starWithIsolatesGraph_isStarWithIsolates k ℓ hℓ1 hℓ2)
  have hF_pos : 0 < #F.edgeFinset := by omega
  rw [delta_separation H hH v F w hw.le,
    (hostPenalty_eq_zero_iff H hH v F hF_pos hw).mpr hstar, zero_add,
    starDelta_starWithIsolatesGraph k ℓ hℓ1 hℓ2 H.totalWeight_nonneg hw]
  have hm := H.totalWeight_nonneg
  have hden : 0 < 2 * (H.totalWeight + (k : ℝ) + w * (ℓ : ℝ)) * (1 + w * ((ℓ : ℝ) + 1)) := by
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
    have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
    positivity
  have hnum : w * (ℓ : ℝ) * (4 * w * (H.totalWeight + (k : ℝ) - (ℓ : ℝ) - 1) - 3) < 0 := by
    have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
    exact mul_neg_of_pos_of_neg (mul_pos hw hℓR) (sub_neg.mpr hbelow)
  exact div_neg_of_neg_of_pos hnum hden

end Theorem2

section Corollaries

/-- Section 5.1 (bare star, `m = 0, w = 1`): every insertion of `1 .. k - 2` edges strictly
increases `K`. -/
theorem bare_star_increase_up_to {k : ℕ} (hk : 2 ≤ k)
    (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (h1 : 1 ≤ #F.edgeFinset) (h2 : #F.edgeFinset ≤ k - 2) :
    0 < starDelta F 0 1 := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hk_fin : (Fintype.card (Fin k) : ℝ) = (k : ℝ) := by simp
  have hthresh : 4 * (1 : ℝ) * (0 + (Fintype.card (Fin k) : ℝ) - (#F.edgeFinset : ℝ) - 1) > 3 := by
    rw [hk_fin]
    have hle : (#F.edgeFinset : ℝ) ≤ (k : ℝ) - 2 := by
      have : (#F.edgeFinset : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast h2
      rwa [Nat.cast_sub hk] at this
    linarith
  exact theorem_2_star_pos_of_threshold F h1 le_rfl one_pos hthresh

/-- Section 5.1 (bare star witness, `m = 0, w = 1`): inserting a star on `k - 1` edges strictly
decreases `K` by `-3(k - 1) / (2(k + 1)(2k - 1))`. -/
theorem bare_star_decrease_witness {k : ℕ} (hk : 2 ≤ k) :
    let F := starWithIsolatesGraph k (k - 1) (by omega) le_rfl
    starDelta F 0 1 = -(3 * ((k : ℝ) - 1)) / (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) - 1)) ∧
      starDelta F 0 1 < 0 := by
  intro F
  have hval := starDelta_starWithIsolatesGraph k (k - 1) (by omega) le_rfl (m := 0) (w := 1)
    le_rfl one_pos
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
  rw [hk_cast] at hval
  have hform : starDelta F 0 1 =
      -(3 * ((k : ℝ) - 1)) / (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) - 1)) := by
    rw [hval]
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : 1 + 1 * ((k : ℝ) - 1 + 1) = (k : ℝ) + 1 := by ring
    have h2 : 0 + (k : ℝ) + 1 * ((k : ℝ) - 1) = 2 * (k : ℝ) - 1 := by ring
    rw [h1, h2]
    ring
  refine ⟨hform, ?_⟩
  rw [hform]
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnum : -(3 * ((k : ℝ) - 1)) < 0 := by linarith
  have h2k : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hden : 0 < 2 * ((k : ℝ) + 1) * (2 * (k : ℝ) - 1) := by positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- Section 5.1 (nontrivial host `m ≥ 1, w = 1`): all insertions of `1 .. k - 1` edges strictly
increase `K` for every connected host of weight `m ≥ 1`. -/
theorem nontrivial_host_increase_up_to {V : Type*} [Fintype V] [DecidableEq V]
    (H : WeightedGraph V) (hH : H.Connected) (v : V) (hm : 1 ≤ H.totalWeight)
    {k : ℕ} (hk : 2 ≤ k) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (h1 : 1 ≤ #F.edgeFinset) (h2 : #F.edgeFinset ≤ k - 1) :
    0 < kemenyDelta H v F 1 zero_le_one := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [delta_separation H hH v F 1 zero_le_one]
  have hpen := hostPenalty_nonneg H hH v F zero_le_one
  have hF2R : (#F.edgeFinset : ℝ) ≤ (k : ℝ) - 1 := by
    have : (#F.edgeFinset : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rwa [Nat.cast_sub (by omega : 1 ≤ k)] at this
  have hthresh : 4 * (1 : ℝ) * (H.totalWeight + (Fintype.card (Fin k) : ℝ) - (#F.edgeFinset : ℝ) - 1) > 3 := by
    have hkfin : (Fintype.card (Fin k) : ℝ) = (k : ℝ) := by simp
    rw [hkfin]
    linarith
  have hstar_pos := theorem_2_star_pos_of_threshold F h1 H.totalWeight_nonneg one_pos hthresh
  linarith

/-- Section 5.2 (seven leaves, `k = 7, w = 1, F = K_7`): exact clique formula
`Δ_*(K_7; 7, m) = 21(4m - 8) / (16(m + 28))`. -/
theorem seven_leaves_formula {m : ℝ} (hm : 0 ≤ m) :
    starDelta (⊤ : SimpleGraph (Fin 7)) m 1 = 21 * (4 * m - 8) / (16 * (m + 28)) := by
  have htop := starDelta_top (ι := Fin 7) hm one_pos
  have hedges : (#(⊤ : SimpleGraph (Fin 7)).edgeFinset : ℝ) = 21 := by
    have hsum : ∑ i : Fin 7, (⊤ : SimpleGraph (Fin 7)).degree i = 42 := by
      simp
    have hs := (⊤ : SimpleGraph (Fin 7)).sum_degrees_eq_twice_card_edges
    have hc : #(⊤ : SimpleGraph (Fin 7)).edgeFinset = 21 := by omega
    exact_mod_cast hc
  have hk : (Fintype.card (Fin 7) : ℝ) = 7 := by simp
  rw [hk, hedges] at htop
  rw [htop]
  have hm28 : m + 28 ≠ 0 := by linarith
  field_simp [hm28]
  ring

/-- Section 5.2 numerical table for `k = 7, w = 1, F = K_7` at `m = 1, 2, 3`. -/
theorem seven_leaves_examples :
    starDelta (⊤ : SimpleGraph (Fin 7)) 1 1 = -21 / 116 ∧
      starDelta (⊤ : SimpleGraph (Fin 7)) 2 1 = 0 ∧
      starDelta (⊤ : SimpleGraph (Fin 7)) 3 1 = 21 / 124 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [seven_leaves_formula (by norm_num)]; norm_num
  · rw [seven_leaves_formula (by norm_num)]; norm_num
  · rw [seven_leaves_formula (by norm_num)]; norm_num

end Corollaries

end PendantBraess

