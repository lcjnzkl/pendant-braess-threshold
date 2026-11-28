import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Grounded Laplacian Identity and Host Reduction

This module formalizes Section 2 of *Sharp thresholds for Braess sets on pendant twins*:
* Finite weighted undirected graphs, their combinatorial Laplacian, and the grounded Laplacian `C`.
* Characterization of mean hitting times via first-step equations and `C`.
* Proof that Kemeny's constant `K` is independent of the starting vertex and satisfies the
  grounded identity `K = tr(C * diag a) - (a ⬝ᵥ (C *ᵥ a)) / (2 * W)`.
* Lower bound `s ≥ m` on the host scalar `s` with equality iff the host is a star centered at `v`.
* Exact block-diagonal separation of `Δ = K(G_F) - K(G_0)` into the nonnegative host penalty `c_H`
  and the centered-star change `starDelta`.
-/

open Finset Matrix

namespace PendantBraess

section WeightedGraphs

/-- A finite weighted undirected graph with nonnegative symmetric edge conductances and zero
self-loops. -/
structure WeightedGraph (V : Type*) where
  wt : V → V → ℝ
  symm : ∀ x y, wt x y = wt y x
  loopless : ∀ x, wt x x = 0
  nonneg : ∀ x y, 0 ≤ wt x y

namespace WeightedGraph

variable {V : Type*} (G : WeightedGraph V)

/-- The unweighted support graph of positive-weight edges. -/
def support : SimpleGraph V where
  Adj x y := 0 < G.wt x y
  symm := ⟨fun _ _ h => by rwa [G.symm]⟩
  loopless := ⟨fun x h => by simp [G.loopless] at h⟩

/-- A weighted graph is connected iff its positive-weight support graph is connected. -/
def Connected : Prop := G.support.Connected

theorem connected_nonempty (hG : G.Connected) : Nonempty V :=
  hG.nonempty

variable [Fintype V]

/-- Weighted vertex degree `d_G(x) = ∑ y, w(x, y)`. -/
def deg (x : V) : ℝ :=
  ∑ y, G.wt x y

/-- Total edge conductance `W = (∑ x, d_G(x)) / 2`. -/
noncomputable def totalWeight : ℝ :=
  (∑ x, G.deg x) / 2

theorem deg_nonneg (x : V) : 0 ≤ G.deg x :=
  Finset.sum_nonneg fun y _ => G.nonneg x y

theorem totalWeight_nonneg : 0 ≤ G.totalWeight := by
  unfold totalWeight
  exact div_nonneg (Finset.sum_nonneg fun x _ => G.deg_nonneg x) (by norm_num)

theorem sum_deg_eq_two_mul_totalWeight : ∑ x, G.deg x = 2 * G.totalWeight := by
  unfold totalWeight
  ring

theorem deg_pos_of_connected [Nontrivial V] (hG : G.Connected) (x : V) : 0 < G.deg x := by
  obtain ⟨y, hxy⟩ := exists_ne x
  obtain ⟨w⟩ := hG.preconnected x y
  cases w with
  | nil => exact absurd rfl hxy
  | @cons _ u _ hadj _ =>
    unfold deg
    exact Finset.sum_pos' (fun z _ => G.nonneg x z) ⟨u, Finset.mem_univ _, hadj⟩

theorem totalWeight_pos_of_connected [Nontrivial V] (hG : G.Connected) : 0 < G.totalWeight := by
  obtain ⟨x⟩ := hG.nonempty
  unfold totalWeight
  have hsum : 0 < ∑ z, G.deg z :=
    Finset.sum_pos' (fun z _ => G.deg_nonneg z) ⟨x, Finset.mem_univ _, G.deg_pos_of_connected hG x⟩
  linarith

theorem totalWeight_eq_zero_iff (hG : G.Connected) : G.totalWeight = 0 ↔ Subsingleton V := by
  constructor
  · intro h0
    by_contra hnt
    rw [not_subsingleton_iff_nontrivial] at hnt
    exact (G.totalWeight_pos_of_connected hG).ne' h0
  · intro _
    have hdeg : ∀ x, G.deg x = 0 := fun x => by
      unfold deg
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Subsingleton.elim y x, G.loopless]
    simp [totalWeight, hdeg]

variable [DecidableEq V]

/-- Combinatorial Laplacian `L = diag(d_G) - W_G`. -/
def laplacian : Matrix V V ℝ :=
  Matrix.diagonal G.deg - Matrix.of G.wt

theorem laplacian_isSymm : G.laplacian.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, laplacian, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.of_apply, G.symm j i]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem laplacian_isHermitian : G.laplacian.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.laplacian_isSymm

theorem laplacian_mulVec_apply (x : V → ℝ) (i : V) :
    (G.laplacian *ᵥ x) i = ∑ j, G.wt i j * (x i - x j) := by
  rw [laplacian, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, deg, Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem laplacian_mulVec_one : G.laplacian *ᵥ (fun _ => 1) = 0 := by
  ext i
  simp [G.laplacian_mulVec_apply]

theorem sum_laplacian_mulVec (x : V → ℝ) : ∑ i, (G.laplacian *ᵥ x) i = 0 := by
  simp only [G.laplacian_mulVec_apply, mul_sub]
  simp_rw [Finset.sum_sub_distrib]
  have hswap : ∑ j : V, ∑ k : V, G.wt j k * x k = ∑ j : V, ∑ k : V, G.wt j k * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [G.symm j k]
  rw [hswap]
  exact sub_self _

theorem laplacian_quadForm (x : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) = (∑ i, ∑ j, G.wt i j * (x i - x j) ^ 2) / 2 := by
  have h1 : x ⬝ᵥ (G.laplacian *ᵥ x) =
      ∑ i, ∑ j, G.wt i j * (x i * x i - x i * x j) := by
    simp only [dotProduct, G.laplacian_mulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i : V, ∑ j : V, G.wt i j * (x i - x j) ^ 2 =
      (∑ i, ∑ j, G.wt i j * (x i * x i - x i * x j)) +
        (∑ i, ∑ j, G.wt i j * (x i * x i - x i * x j)) := by
    have hswap : ∑ i : V, ∑ j : V, G.wt i j * (x i * x i - x i * x j) =
        ∑ i : V, ∑ j : V, G.wt i j * (x j * x j - x j * x i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [G.symm j i]
    conv_rhs => rhs; rw [hswap]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  ring

theorem laplacian_posSemidef : G.laplacian.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨G.laplacian_isHermitian, fun x => ?_⟩
  rw [star_trivial, G.laplacian_quadForm]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (G.nonneg i j) (sq_nonneg _))
    (by norm_num)

theorem laplacian_quadForm_eq_zero_iff_const (hG : G.Connected) {x : V → ℝ} :
    x ⬝ᵥ (G.laplacian *ᵥ x) = 0 ↔ ∀ u v, x u = x v := by
  constructor
  · intro hx u v
    rw [G.laplacian_quadForm, div_eq_zero_iff] at hx
    have hsum : ∑ i : V, ∑ j : V, G.wt i j * (x i - x j) ^ 2 = 0 := by
      rcases hx with h0 | h2
      · exact h0
      · norm_num at h2
    have hterm : ∀ i j, G.wt i j * (x i - x j) ^ 2 = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (sq_nonneg _)).mp hsum
      intro i j
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (G.nonneg i k) (sq_nonneg _)).mp (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hadj : ∀ a b, G.support.Adj a b → x a = x b := by
      intro a b hab
      have h0 := hterm a b
      rw [mul_eq_zero] at h0
      rcases h0 with hw | hsq
      · exact absurd hw (ne_of_gt hab)
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    obtain ⟨w⟩ := hG.preconnected u v
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih => exact (hadj a b hab).trans ih
  · intro hconst
    rw [G.laplacian_quadForm]
    have h0 : ∑ i : V, ∑ j : V, G.wt i j * (x i - x j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [hconst i j, sub_self, zero_pow two_ne_zero, mul_zero]
    rw [h0, zero_div]

theorem laplacian_mulVec_eq_zero_iff_const (hG : G.Connected) {x : V → ℝ} :
    G.laplacian *ᵥ x = 0 ↔ ∀ u v, x u = x v := by
  constructor
  · intro hx
    apply (G.laplacian_quadForm_eq_zero_iff_const hG).mp
    simp [hx]
  · intro hconst
    ext i
    rw [G.laplacian_mulVec_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [hconst i j, sub_self, mul_zero]

end WeightedGraph

/-! ### Grounded Laplacian -/

/-- The vertices other than the root `v`. -/
abbrev OffRoot {V : Type*} (v : V) := {x : V // x ≠ v}

/-- Zero-extend a vector on `OffRoot v` to `V` by setting the `v`-coordinate to `0`. -/
def extendZero {V : Type*} [DecidableEq V] (v : V) (y : OffRoot v → ℝ) : V → ℝ :=
  fun x => if h : x = v then 0 else y ⟨x, h⟩

@[simp]
theorem extendZero_self {V : Type*} [DecidableEq V] (v : V) (y : OffRoot v → ℝ) :
    extendZero v y v = 0 := by
  simp [extendZero]

@[simp]
theorem extendZero_ne {V : Type*} [DecidableEq V] {v : V} (y : OffRoot v → ℝ)
    {x : V} (hx : x ≠ v) :
    extendZero v y x = y ⟨x, hx⟩ := by
  simp [extendZero, hx]

namespace WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)

/-- Grounded combinatorial Laplacian obtained by deleting row and column `v`. -/
def groundedLap (v : V) : Matrix (OffRoot v) (OffRoot v) ℝ :=
  G.laplacian.submatrix Subtype.val Subtype.val

private theorem sum_offRoot_eq_sum_dite {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (f : OffRoot v → ℝ) :
    (∑ j : OffRoot v, f j) = ∑ j : V, if h : j = v then 0 else f ⟨j, h⟩ := by
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  simp only [↓reduceDIte, zero_add]
  symm
  refine Finset.sum_bij (fun (j : OffRoot v) _ => j.1)
    (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun a _ b _ hab => Subtype.ext hab)
    (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ => by simp [j.2])

theorem groundedLap_mulVec (v : V) (y : OffRoot v → ℝ) (i : OffRoot v) :
    (G.groundedLap v *ᵥ y) i = (G.laplacian *ᵥ extendZero v y) i.1 := by
  simp only [groundedLap, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [sum_offRoot_eq_sum_dite v (fun j => G.laplacian i.1 j.1 * y j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = v
  · simp [hj]
  · simp [hj]

theorem groundedLap_quadForm (v : V) (y : OffRoot v → ℝ) :
    y ⬝ᵥ (G.groundedLap v *ᵥ y) = extendZero v y ⬝ᵥ (G.laplacian *ᵥ extendZero v y) := by
  simp only [dotProduct]
  rw [sum_offRoot_eq_sum_dite v (fun j => y j * (G.groundedLap v *ᵥ y) j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = v
  · simp [hj]
  · simp [hj, G.groundedLap_mulVec]

theorem groundedLap_isSymm (v : V) : (G.groundedLap v).IsSymm := by
  ext i j
  exact congrArg (fun M : Matrix V V ℝ => M i.1 j.1) G.laplacian_isSymm

theorem groundedLap_posDef (hG : G.Connected) (v : V) : (G.groundedLap v).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨G.laplacian_isHermitian.submatrix _, fun y hy => ?_⟩
  rw [star_trivial, G.groundedLap_quadForm]
  have hnonneg : 0 ≤ extendZero v y ⬝ᵥ (G.laplacian *ᵥ extendZero v y) := by
    simpa [star_trivial] using G.laplacian_posSemidef.dotProduct_mulVec_nonneg (extendZero v y)
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  have hconst := (G.laplacian_quadForm_eq_zero_iff_const hG).mp heq.symm
  apply hy
  ext i
  calc y i = extendZero v y i.1 := (extendZero_ne y i.2).symm
    _ = extendZero v y v := hconst i.1 v
    _ = 0 := extendZero_self v y

theorem groundedLap_isUnit (hG : G.Connected) (v : V) : IsUnit (G.groundedLap v) :=
  (G.groundedLap_posDef hG v).isUnit

theorem groundedLap_det_isUnit (hG : G.Connected) (v : V) : IsUnit (G.groundedLap v).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (G.groundedLap_isUnit hG v)

theorem groundedLap_inv_posDef (hG : G.Connected) (v : V) : (G.groundedLap v)⁻¹.PosDef :=
  (G.groundedLap_posDef hG v).inv

/-! ### First-step hitting times and grounded identity -/

/-- First-step equations characterizing the vector `h^j` of mean hitting times to `j`. -/
def IsHittingTime (j : V) (h : V → ℝ) : Prop :=
  h j = 0 ∧ ∀ i, i ≠ j → G.deg i * h i = G.deg i + ∑ y, G.wt i y * h y

theorem isHittingTime_iff_laplacian (j : V) (h : V → ℝ) :
    G.IsHittingTime j h ↔
      h j = 0 ∧ G.laplacian *ᵥ h = G.deg - (2 * G.totalWeight) • Pi.single j 1 := by
  constructor
  · rintro ⟨hj, hstep⟩
    refine ⟨hj, ?_⟩
    have hoff : ∀ i, i ≠ j → (G.laplacian *ᵥ h) i = G.deg i := by
      intro i hi
      have heq : (G.laplacian *ᵥ h) i = G.deg i * h i - ∑ y, G.wt i y * h y := by
        simp only [G.laplacian_mulVec_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rfl
      rw [heq, hstep i hi]
      ring
    ext i
    by_cases hij : i = j
    · subst hij
      have hsum : ∑ k, (G.laplacian *ᵥ h) k = 0 := G.sum_laplacian_mulVec h
      have hsplit : (∑ k, (G.laplacian *ᵥ h) k) =
          (G.laplacian *ᵥ h) i + ∑ k ∈ Finset.univ.erase i, (G.laplacian *ᵥ h) k := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdeg_split : ∑ k, G.deg k = G.deg i + ∑ k ∈ Finset.univ.erase i, G.deg k := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have herase : ∑ k ∈ Finset.univ.erase i, (G.laplacian *ᵥ h) k =
          ∑ k ∈ Finset.univ.erase i, G.deg k :=
        Finset.sum_congr rfl fun k hk => hoff k (Finset.mem_erase.mp hk).1
      rw [herase] at hsplit
      have htot := G.sum_deg_eq_two_mul_totalWeight
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one]
      linarith
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hij, ↓reduceIte,
        mul_zero, sub_zero]
      exact hoff i hij
  · rintro ⟨hj, hlap⟩
    refine ⟨hj, fun i hi => ?_⟩
    have hi_eq := congrFun hlap i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hi, ↓reduceIte,
      mul_zero, sub_zero] at hi_eq
    have heq : (G.laplacian *ᵥ h) i = G.deg i * h i - ∑ y, G.wt i y * h y := by
      simp only [G.laplacian_mulVec_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    linarith

/-- Mean hitting time `h_{ij}` from `i` to `j` defined via the grounded Laplacian inverse. -/
noncomputable def hittingTime (i j : V) : ℝ :=
  if hij : i = j then 0
  else ((G.groundedLap j)⁻¹ *ᵥ (fun x : OffRoot j => G.deg x.1)) ⟨i, hij⟩

theorem hittingTime_self (j : V) : G.hittingTime j j = 0 := by
  simp [hittingTime]

theorem hittingTime_eq_grounded_mulVec (j : V) :
    (fun x : OffRoot j => G.hittingTime x.1 j) =
      (G.groundedLap j)⁻¹ *ᵥ (fun x : OffRoot j => G.deg x.1) := by
  ext x
  simp [hittingTime, x.2]

theorem isHittingTime_hittingTime (hG : G.Connected) (j : V) :
    G.IsHittingTime j (fun i => G.hittingTime i j) := by
  rw [G.isHittingTime_iff_laplacian]
  refine ⟨G.hittingTime_self j, ?_⟩
  set h : V → ℝ := fun i => G.hittingTime i j
  have hext : h = extendZero j (fun x : OffRoot j => h x.1) := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp [h, hittingTime]
    · simp [hij]
  have hoff : ∀ i, i ≠ j → (G.laplacian *ᵥ h) i = G.deg i := by
    intro i hi
    have hmul : (G.laplacian *ᵥ h) i = (G.groundedLap j *ᵥ (fun x : OffRoot j => h x.1)) ⟨i, hi⟩ := by
      rw [G.groundedLap_mulVec j _ ⟨i, hi⟩, ← hext]
    rw [hmul]
    have hvec : (fun x : OffRoot j => h x.1) =
        (G.groundedLap j)⁻¹ *ᵥ (fun x : OffRoot j => G.deg x.1) :=
      G.hittingTime_eq_grounded_mulVec j
    rw [hvec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (G.groundedLap_det_isUnit hG j), Matrix.one_mulVec]
  ext i
  by_cases hij : i = j
  · subst hij
    have hsum : ∑ k, (G.laplacian *ᵥ h) k = 0 := G.sum_laplacian_mulVec h
    have hsplit : (∑ k, (G.laplacian *ᵥ h) k) =
        (G.laplacian *ᵥ h) i + ∑ k ∈ Finset.univ.erase i, (G.laplacian *ᵥ h) k := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdeg_split : ∑ k, G.deg k = G.deg i + ∑ k ∈ Finset.univ.erase i, G.deg k := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : ∑ k ∈ Finset.univ.erase i, (G.laplacian *ᵥ h) k =
        ∑ k ∈ Finset.univ.erase i, G.deg k :=
      Finset.sum_congr rfl fun k hk => hoff k (Finset.mem_erase.mp hk).1
    rw [herase] at hsplit
    have htot := G.sum_deg_eq_two_mul_totalWeight
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one]
    linarith
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hij, ↓reduceIte,
      mul_zero, sub_zero]
    exact hoff i hij

theorem eq_hittingTime_of_isHittingTime (hG : G.Connected) {j : V} {h : V → ℝ}
    (hh : G.IsHittingTime j h) : ∀ i, h i = G.hittingTime i j := by
  have h1 := (G.isHittingTime_iff_laplacian j h).mp hh
  have h2 := (G.isHittingTime_iff_laplacian j _).mp (G.isHittingTime_hittingTime hG j)
  have hdiff : G.laplacian *ᵥ (fun i => h i - G.hittingTime i j) = 0 := by
    rw [show (fun i => h i - G.hittingTime i j) = h - (fun i => G.hittingTime i j) from rfl,
      Matrix.mulVec_sub, h1.2, h2.2, sub_self]
  have hconst := (G.laplacian_mulVec_eq_zero_iff_const hG).mp hdiff
  intro i
  have := hconst i j
  rw [h1.1, h2.1, sub_zero] at this
  exact sub_eq_zero.mp this

theorem hittingTime_nonneg [Nontrivial V] (hG : G.Connected) (i j : V) :
    0 ≤ G.hittingTime i j := by
  have hht := G.isHittingTime_hittingTime hG j
  obtain ⟨i₀, _, hi₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset V) (fun x => G.hittingTime x j) ⟨j, Finset.mem_univ j⟩
  have hi₀_nonneg : 0 ≤ G.hittingTime i₀ j := by
    by_cases hij : i₀ = j
    · rw [hij, G.hittingTime_self]
    · have hstep := hht.2 i₀ hij
      have hw : G.deg i₀ * G.hittingTime i₀ j ≤ ∑ y, G.wt i₀ y * G.hittingTime y j := by
        calc G.deg i₀ * G.hittingTime i₀ j
            = ∑ y, G.wt i₀ y * G.hittingTime i₀ j := by simp [deg, Finset.sum_mul]
          _ ≤ ∑ y, G.wt i₀ y * G.hittingTime y j := by
              refine Finset.sum_le_sum fun y _ => ?_
              exact mul_le_mul_of_nonneg_left (hi₀_min y (Finset.mem_univ y)) (G.nonneg i₀ y)
      have hdeg_pos : 0 < G.deg i₀ := G.deg_pos_of_connected hG i₀
      linarith
  exact hi₀_nonneg.trans (hi₀_min i (Finset.mem_univ i))

theorem one_le_hittingTime [Nontrivial V] (hG : G.Connected) {i j : V} (hij : i ≠ j) :
    1 ≤ G.hittingTime i j := by
  have hht := G.isHittingTime_hittingTime hG j
  have hstep := hht.2 i hij
  have hsum : 0 ≤ ∑ y, G.wt i y * G.hittingTime y j :=
    Finset.sum_nonneg fun y _ => mul_nonneg (G.nonneg i y) (G.hittingTime_nonneg hG y j)
  have hdeg_pos : 0 < G.deg i := G.deg_pos_of_connected hG i
  nlinarith

/-- Kemeny's constant computed from a starting vertex `i`. -/
noncomputable def kemenyFrom (i : V) : ℝ :=
  ∑ j, (G.deg j / (2 * G.totalWeight)) * G.hittingTime i j

/-- `kemenyFrom` is independent of the starting vertex on a connected nontrivial graph. -/
theorem kemenyFrom_eq [Nontrivial V] (hG : G.Connected) (i₁ i₂ : V) :
    G.kemenyFrom i₁ = G.kemenyFrom i₂ := by
  let f : V → ℝ := fun x => ∑ j, G.deg j * G.hittingTime x j
  have hlap : G.laplacian *ᵥ f = 0 := by
    ext x
    have hcomb : (G.laplacian *ᵥ f) x =
        ∑ j : V, G.deg j * (G.laplacian *ᵥ (fun y => G.hittingTime y j)) x := by
      simp only [f, G.laplacian_mulVec_apply]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hcomb]
    simp only [Pi.zero_apply]
    have hht : ∀ j : V, (G.laplacian *ᵥ (fun y => G.hittingTime y j)) x =
        G.deg x - (2 * G.totalWeight) * (if x = j then 1 else 0) := by
      intro j
      have h1 := ((G.isHittingTime_iff_laplacian j _).mp (G.isHittingTime_hittingTime hG j)).2
      simpa [Pi.single_apply, eq_comm] using congrFun h1 x
    have hsum1 : (∑ j : V, G.deg j * (G.laplacian *ᵥ (fun y => G.hittingTime y j)) x) =
        (∑ j : V, G.deg j * G.deg x) -
          ∑ j : V, G.deg j * ((2 * G.totalWeight) * (if x = j then 1 else 0)) := by
      simp_rw [hht, mul_sub, Finset.sum_sub_distrib]
    have hsingle : ∑ j : V, G.deg j * ((2 * G.totalWeight) * (if x = j then (1 : ℝ) else 0)) =
        2 * G.totalWeight * G.deg x := by
      have hterm : ∀ j : V, G.deg j * ((2 * G.totalWeight) * (if x = j then (1 : ℝ) else 0)) =
          if j = x then G.deg j * (2 * G.totalWeight) else 0 := fun j => by
        by_cases hj : j = x
        · subst hj; simp
        · simp [hj, ne_comm.mp hj]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_univ]
      ring
    rw [hsum1, ← Finset.sum_mul, hsingle, G.sum_deg_eq_two_mul_totalWeight]
    ring
  have hconst := (G.laplacian_mulVec_eq_zero_iff_const hG).mp hlap i₁ i₂
  have hf_eq : ∀ i, G.kemenyFrom i = f i / (2 * G.totalWeight) := fun i => by
    unfold kemenyFrom
    simp only [f, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hf_eq i₁, hf_eq i₂, hconst]

/-- Kemeny's constant `K(G)`, evaluated using `v` as the reference vertex. -/
noncomputable def kemeny (v : V) : ℝ :=
  G.kemenyFrom v

/-- Grounded identity: for any connected weighted graph of total weight `W > 0` and root `v`,
`K = tr(C * diag a) - (a ⬝ᵥ (C *ᵥ a)) / (2 * W)`. -/
theorem grounded_identity [Nontrivial V] (hG : G.Connected) (v : V) :
    let C := (G.groundedLap v)⁻¹
    let a : OffRoot v → ℝ := fun x => G.deg x.1
    G.kemeny v = Matrix.trace (C * Matrix.diagonal a) - (a ⬝ᵥ (C *ᵥ a)) / (2 * G.totalWeight) := by
  intro C a
  have hW : 0 < G.totalWeight := G.totalWeight_pos_of_connected hG
  have hv_pair : ∀ (i : OffRoot v),
      G.hittingTime i.1 v + G.hittingTime v i.1 = 2 * G.totalWeight * C i i := by
    intro i
    let z : V → ℝ := fun x => G.hittingTime x v - G.hittingTime x i.1 + G.hittingTime v i.1
    have hz_v : z v = 0 := by
      simp [z, G.hittingTime_self v]
    have hlap_v := ((G.isHittingTime_iff_laplacian v _).mp (G.isHittingTime_hittingTime hG v)).2
    have hlap_i := ((G.isHittingTime_iff_laplacian i.1 _).mp (G.isHittingTime_hittingTime hG i.1)).2
    have hlap_z : G.laplacian *ᵥ z = (2 * G.totalWeight) • (Pi.single i.1 1 - Pi.single v 1) := by
      have hz_vec : z = (fun x => G.hittingTime x v) - (fun x => G.hittingTime x i.1) +
          (fun _ => G.hittingTime v i.1) := rfl
      rw [hz_vec, Matrix.mulVec_add, Matrix.mulVec_sub, hlap_v, hlap_i]
      have hc : G.laplacian *ᵥ (fun _ => G.hittingTime v i.1) = 0 := by
        ext k
        simp [G.laplacian_mulVec_apply]
      rw [hc, add_zero]
      ext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hz_ext : z = extendZero v (fun x : OffRoot v => z x.1) := by
      ext k
      by_cases hk : k = v
      · subst hk; simp [hz_v]
      · simp [hk]
    have hgz : G.groundedLap v *ᵥ (fun x : OffRoot v => z x.1) =
        (2 * G.totalWeight) • Pi.single i (1 : ℝ) := by
      ext k
      rw [G.groundedLap_mulVec, ← hz_ext]
      have hzk := congrFun hlap_z k.1
      simpa [k.2, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Subtype.ext_iff] using hzk
    have hsolve := congrArg (C *ᵥ ·) hgz
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (G.groundedLap_det_isUnit hG v),
      Matrix.one_mulVec, Matrix.mulVec_smul] at hsolve
    have hi_eval := congrFun hsolve i
    have hci : (C *ᵥ Pi.single i (1 : ℝ)) i = C i i := by
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ i) h)]
      simp
    rw [Pi.smul_apply, smul_eq_mul, hci] at hi_eval
    have hzi : z i.1 = G.hittingTime i.1 v + G.hittingTime v i.1 := by
      simp [z, G.hittingTime_self i.1]
    linarith
  have htr : Matrix.trace (C * Matrix.diagonal a) =
      ∑ i : OffRoot v, a i * C i i := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
  have haCa : a ⬝ᵥ (C *ᵥ a) = ∑ i : OffRoot v, a i * G.hittingTime i.1 v := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← G.hittingTime_eq_grounded_mulVec v]
  have hk_split : G.kemeny v =
      ∑ i : OffRoot v, (G.deg i.1 / (2 * G.totalWeight)) * G.hittingTime v i.1 := by
    unfold kemeny kemenyFrom
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), G.hittingTime_self v, mul_zero, zero_add]
    symm
    refine Finset.sum_bij (fun (i : OffRoot v) _ => i.1)
      (fun i _ => Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
      (fun x _ y _ hxy => Subtype.ext hxy)
      (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hk_split, htr, haCa]
  have hcomb : ∑ i : OffRoot v, (G.deg i.1 / (2 * G.totalWeight)) * G.hittingTime v i.1 +
      (∑ i : OffRoot v, a i * G.hittingTime i.1 v) / (2 * G.totalWeight) =
      ∑ i : OffRoot v, a i * C i i := by
    simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp := hv_pair i
    dsimp [a]
    calc G.deg i.1 * (2 * G.totalWeight)⁻¹ * G.hittingTime v i.1 +
          G.deg i.1 * G.hittingTime i.1 v * (2 * G.totalWeight)⁻¹
        = G.deg i.1 * (G.hittingTime i.1 v + G.hittingTime v i.1) * (2 * G.totalWeight)⁻¹ := by ring
      _ = G.deg i.1 * (2 * G.totalWeight * C i i) * (2 * G.totalWeight)⁻¹ := by rw [hp]
      _ = G.deg i.1 * C i i := by field_simp [hW.ne']
  linarith

/-! ### Host reduction scalar `s` and centered star characterization -/

/-- The host scalar `s = a_H ⬝ᵥ C_H a_H = ∑_{x ≠ v} d_H(x) h^H_{xv}`. -/
noncomputable def hostScalar (v : V) : ℝ :=
  let a : OffRoot v → ℝ := fun x => G.deg x.1
  a ⬝ᵥ ((G.groundedLap v)⁻¹ *ᵥ a)

/-- `H` is a centered star at `v` (including the 1-vertex degenerate case) iff every positive
edge of `H` is incident to `v`. -/
def IsCenteredStar (v : V) : Prop :=
  ∀ x y, 0 < G.wt x y → x = v ∨ y = v

theorem hostScalar_eq_sum (v : V) :
    G.hostScalar v = ∑ x : OffRoot v, G.deg x.1 * G.hittingTime x.1 v := by
  unfold hostScalar
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← G.hittingTime_eq_grounded_mulVec v]

theorem totalWeight_sub_deg_eq_half_offRoot (v : V) :
    2 * G.totalWeight - 2 * G.deg v = ∑ x : OffRoot v, ∑ y : OffRoot v, G.wt x.1 y.1 := by
  rw [← G.sum_deg_eq_two_mul_totalWeight]
  have hsum_deg : ∑ x : V, G.deg x = G.deg v + ∑ x : OffRoot v, G.deg x.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    congr 1
    symm
    refine Finset.sum_bij (fun x _ => x.1)
      (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hdeg_split : ∀ x : OffRoot v,
      G.deg x.1 = G.wt x.1 v + ∑ y : OffRoot v, G.wt x.1 y.1 := fun x => by
    unfold deg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    congr 1
    symm
    refine Finset.sum_bij (fun y _ => y.1)
      (fun y _ => Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hdegv : G.deg v = ∑ x : OffRoot v, G.wt x.1 v := by
    unfold deg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), G.loopless, zero_add]
    symm
    refine Finset.sum_bij (fun x _ => x.1)
      (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ => by rw [G.symm x.1 v])
  simp_rw [hsum_deg, hdeg_split, Finset.sum_add_distrib, ← hdegv]
  ring

theorem deg_le_totalWeight (v : V) : G.deg v ≤ G.totalWeight := by
  have h0 : 0 ≤ ∑ x : OffRoot v, ∑ y : OffRoot v, G.wt x.1 y.1 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => G.nonneg x.1 y.1
  linarith [G.totalWeight_sub_deg_eq_half_offRoot v]

theorem deg_eq_totalWeight_iff_isCenteredStar (v : V) :
    G.deg v = G.totalWeight ↔ G.IsCenteredStar v := by
  have hdiff := G.totalWeight_sub_deg_eq_half_offRoot v
  constructor
  · intro heq x y hxy
    have hsum0 : ∑ i : OffRoot v, ∑ j : OffRoot v, G.wt i.1 j.1 = 0 := by linarith
    by_contra hnor
    push_neg at hnor
    have hx : x ≠ v := hnor.1
    have hy : y ≠ v := hnor.2
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => G.nonneg i.1 j.1).mp hsum0 ⟨x, hx⟩ (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => G.nonneg x j.1).mp hi
      ⟨y, hy⟩ (Finset.mem_univ _)
    exact hxy.ne' hj
  · intro hstar
    have hsum0 : ∑ x : OffRoot v, ∑ y : OffRoot v, G.wt x.1 y.1 = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_contra hne
      have hpos : 0 < G.wt x.1 y.1 := lt_of_le_of_ne (G.nonneg x.1 y.1) (Ne.symm hne)
      rcases hstar x.1 y.1 hpos with hxv | hyv
      · exact x.2 hxv
      · exact y.2 hyv
    linarith

theorem hostScalar_ge (hG : G.Connected) (v : V) : G.totalWeight ≤ G.hostScalar v := by
  by_cases hsub : Subsingleton V
  · have hm : G.totalWeight = 0 := (G.totalWeight_eq_zero_iff hG).mpr hsub
    have hs : G.hostScalar v = 0 := by
      unfold hostScalar
      haveI : IsEmpty (OffRoot v) := ⟨fun x => x.2 (Subsingleton.elim x.1 v)⟩
      simp
    rw [hm, hs]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    rw [G.hostScalar_eq_sum v]
    have h1 : ∑ x : OffRoot v, G.deg x.1 ≤ ∑ x : OffRoot v, G.deg x.1 * G.hittingTime x.1 v := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact le_mul_of_one_le_right (G.deg_nonneg x.1) (G.one_le_hittingTime hG x.2)
    have hsum_deg : ∑ x : OffRoot v, G.deg x.1 = 2 * G.totalWeight - G.deg v := by
      have htot := G.sum_deg_eq_two_mul_totalWeight
      have hsplit : ∑ x : V, G.deg x = G.deg v + ∑ x : OffRoot v, G.deg x.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        congr 1
        symm
        refine Finset.sum_bij (fun x _ => x.1)
          (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      linarith
    have hle := G.deg_le_totalWeight v
    linarith

theorem hostScalar_eq_iff (hG : G.Connected) (v : V) :
    G.hostScalar v = G.totalWeight ↔ G.IsCenteredStar v := by
  by_cases hsub : Subsingleton V
  · have hm : G.totalWeight = 0 := (G.totalWeight_eq_zero_iff hG).mpr hsub
    have hs : G.hostScalar v = 0 := by
      unfold hostScalar
      haveI : IsEmpty (OffRoot v) := ⟨fun x => x.2 (Subsingleton.elim x.1 v)⟩
      simp
    have hstar : G.IsCenteredStar v := fun x _ _ => Or.inl (Subsingleton.elim x v)
    simp [hm, hs, hstar]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    constructor
    · intro hseq
      rw [← G.deg_eq_totalWeight_iff_isCenteredStar v]
      rw [G.hostScalar_eq_sum v] at hseq
      have h1 : ∑ x : OffRoot v, G.deg x.1 ≤ ∑ x : OffRoot v, G.deg x.1 * G.hittingTime x.1 v :=
        Finset.sum_le_sum fun x _ =>
          le_mul_of_one_le_right (G.deg_nonneg x.1) (G.one_le_hittingTime hG x.2)
      have hsum_deg : ∑ x : OffRoot v, G.deg x.1 = 2 * G.totalWeight - G.deg v := by
        have htot := G.sum_deg_eq_two_mul_totalWeight
        have hsplit : ∑ x : V, G.deg x = G.deg v + ∑ x : OffRoot v, G.deg x.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
          congr 1
          symm
          refine Finset.sum_bij (fun x _ => x.1)
            (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        linarith
      have hle := G.deg_le_totalWeight v
      linarith
    · intro hstar
      have hgl : G.groundedLap v = Matrix.diagonal (fun x : OffRoot v => G.deg x.1) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [groundedLap, laplacian, G.loopless]
        · have hw0 : G.wt i.1 j.1 = 0 := by
            by_contra hne
            have hpos : 0 < G.wt i.1 j.1 := lt_of_le_of_ne (G.nonneg i.1 j.1) (Ne.symm hne)
            rcases hstar i.1 j.1 hpos with hiv | hjv
            · exact i.2 hiv
            · exact j.2 hjv
          have hne_val : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
          simp [groundedLap, laplacian, hij, hne_val, hw0]
      have hmul : (G.groundedLap v) *ᵥ (fun _ : OffRoot v => (1 : ℝ)) = fun x => G.deg x.1 := by
        rw [hgl]
        ext x
        simp [Matrix.mulVec_diagonal]
      have hinv : (G.groundedLap v)⁻¹ *ᵥ (fun x : OffRoot v => G.deg x.1) = fun _ => 1 := by
        rw [← hmul, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (G.groundedLap_det_isUnit hG v), Matrix.one_mulVec]
      unfold hostScalar
      dsimp only
      rw [hinv]
      have hsum_deg : ∑ x : OffRoot v, G.deg x.1 = 2 * G.totalWeight - G.deg v := by
        have htot := G.sum_deg_eq_two_mul_totalWeight
        have hsplit : ∑ x : V, G.deg x = G.deg v + ∑ x : OffRoot v, G.deg x.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
          congr 1
          symm
          refine Finset.sum_bij (fun x _ => x.1)
            (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        linarith
      have hdv := (G.deg_eq_totalWeight_iff_isCenteredStar v).mpr hstar
      simp only [dotProduct, mul_one, hsum_deg, hdv]
      ring

end WeightedGraph

end WeightedGraphs

/-! ### Pendant-twin insertion graph and separation formula -/

section PendantTwin

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- Adjoin `ι` leaves with unit-weight spokes to `v` in `H`, plus edges of `F` with weight `w`. -/
def pendantGraph (H : WeightedGraph V) (v : V) (F : SimpleGraph ι) [DecidableRel F.Adj]
    (w : ℝ) (hw : 0 ≤ w) : WeightedGraph (V ⊕ ι) where
  wt
    | .inl x, .inl y => H.wt x y
    | .inl x, .inr _ => if x = v then 1 else 0
    | .inr _, .inl y => if y = v then 1 else 0
    | .inr i, .inr j => if F.Adj i j then w else 0
  symm x y := by
    rcases x with x | i <;> rcases y with y | j <;> simp [H.symm, SimpleGraph.adj_comm]
  loopless x := by
    rcases x with x | i <;> simp [H.loopless]
  nonneg x y := by
    rcases x with x | i <;> rcases y with y | j <;> simp
    · exact H.nonneg x y
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> linarith

theorem pendantGraph_connected (H : WeightedGraph V) (hH : H.Connected) (v : V)
    (F : SimpleGraph ι) [DecidableRel F.Adj] (w : ℝ) (hw : 0 ≤ w) :
    (pendantGraph H v F w hw).Connected := by
  haveI : Nonempty V := hH.nonempty
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hroot : ∀ z : V ⊕ ι, (pendantGraph H v F w hw).support.Reachable z (.inl v) := by
    intro z
    rcases z with x | i
    · obtain ⟨p⟩ := hH.preconnected x v
      exact ⟨p.map
        { toFun := Sum.inl
          map_rel' := fun h => by simpa [WeightedGraph.support, pendantGraph] using h }⟩
    · refine SimpleGraph.Adj.reachable ?_
      simp [WeightedGraph.support, pendantGraph]
  exact (hroot a).trans (hroot b).symm

theorem pendantGraph_deg_inl (H : WeightedGraph V) (v : V) (F : SimpleGraph ι) [DecidableRel F.Adj]
    (w : ℝ) (hw : 0 ≤ w) (x : V) :
    (pendantGraph H v F w hw).deg (.inl x) =
      H.deg x + if x = v then (Fintype.card ι : ℝ) else 0 := by
  simp only [WeightedGraph.deg, Fintype.sum_sum_type, pendantGraph, WeightedGraph.deg]
  congr 1
  split_ifs <;> simp [Finset.sum_const]

theorem pendantGraph_deg_inr (H : WeightedGraph V) (v : V) (F : SimpleGraph ι) [DecidableRel F.Adj]
    (w : ℝ) (hw : 0 ≤ w) (i : ι) :
    (pendantGraph H v F w hw).deg (.inr i) = 1 + w * (F.degree i : ℝ) := by
  simp only [WeightedGraph.deg, Fintype.sum_sum_type, pendantGraph]
  have h1 : ∑ x : V, (if x = v then (1 : ℝ) else 0) = 1 := by simp
  have h2 : ∑ j : ι, (if F.Adj i j then w else 0) = w * (F.degree i : ℝ) := by
    rw [F.degree_eq_sum_if_adj (R := ℝ) i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [h1, h2]

theorem pendantGraph_totalWeight (H : WeightedGraph V) (v : V) (F : SimpleGraph ι)
    [DecidableRel F.Adj] (w : ℝ) (hw : 0 ≤ w) :
    (pendantGraph H v F w hw).totalWeight =
      H.totalWeight + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ) := by
  unfold WeightedGraph.totalWeight
  rw [Fintype.sum_sum_type]
  simp_rw [pendantGraph_deg_inl, pendantGraph_deg_inr, Finset.sum_add_distrib]
  have h1 : ∑ x : V, (if x = v then (Fintype.card ι : ℝ) else 0) = (Fintype.card ι : ℝ) := by simp
  have h2 : ∑ i : ι, w * (F.degree i : ℝ) = w * (2 * (#F.edgeFinset : ℝ)) := by
    rw [← Finset.mul_sum]
    have hs := F.sum_degrees_eq_twice_card_edges
    have hsR : (∑ i : ι, (F.degree i : ℝ)) = 2 * (#F.edgeFinset : ℝ) := by exact_mod_cast hs
    rw [hsR]
  have htot := H.sum_deg_eq_two_mul_totalWeight
  rw [h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-! ### Leaf-block notation (`B`, `d`, `b`, `R`, `Δ_*`, `c_H`) -/

/-- Inverse grounded leaf block `B = (I + w L_F)⁻¹`. -/
noncomputable def leafInv (F : SimpleGraph ι) [DecidableRel F.Adj] (w : ℝ) : Matrix ι ι ℝ :=
  (1 + w • F.lapMatrix ℝ)⁻¹

/-- Unweighted degree vector `d` of `F`. -/
def leafDegVec (F : SimpleGraph ι) [DecidableRel F.Adj] : ι → ℝ :=
  fun i => (F.degree i : ℝ)

/-- Post-insertion leaf degree vector `b = 1 + w d`. -/
def leafPostDeg (F : SimpleGraph ι) [DecidableRel F.Adj] (w : ℝ) : ι → ℝ :=
  fun i => 1 + w * (F.degree i : ℝ)

/-- Trace difference `R = tr(B diag(b)) - k` on the leaves. -/
noncomputable def leafTraceDiff (F : SimpleGraph ι) [DecidableRel F.Adj] (w : ℝ) : ℝ :=
  Matrix.trace (leafInv F w * Matrix.diagonal (leafPostDeg F w)) - (Fintype.card ι : ℝ)

/-- Centered-star Kemeny change `Δ_*(F; k, m)` for leaf insertion `F`, host weight `m`, and
edge conductance `w`. -/
noncomputable def starDelta (F : SimpleGraph ι) [DecidableRel F.Adj] (m w : ℝ) : ℝ :=
  let T := m + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)
  let d := leafDegVec F
  leafTraceDiff F w -
    (3 * w * (#F.edgeFinset : ℝ) + w ^ 2 * (d ⬝ᵥ (leafInv F w *ᵥ d))) / (2 * T)

/-- Host penalty `c_H = w ℓ (s - m) / (2 M T)`. -/
noncomputable def hostPenalty (H : WeightedGraph V) (v : V) (F : SimpleGraph ι)
    [DecidableRel F.Adj] (w : ℝ) : ℝ :=
  let m := H.totalWeight
  let k := (Fintype.card ι : ℝ)
  let ℓ := (#F.edgeFinset : ℝ)
  let M := m + k
  let T := M + w * ℓ
  w * ℓ * (H.hostScalar v - m) / (2 * M * T)

/-- Kemeny change `Δ = K(G_F) - K(G_0)` caused by simultaneous insertion of `F`. -/
noncomputable def kemenyDelta (H : WeightedGraph V) (v : V) (F : SimpleGraph ι)
    [DecidableRel F.Adj] (w : ℝ) (hw : 0 ≤ w) : ℝ :=
  (pendantGraph H v F w hw).kemeny (.inl v) -
    (pendantGraph H v (⊥ : SimpleGraph ι) w hw).kemeny (.inl v)

theorem leafMatrix_posDef (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 ≤ w) :
    (1 + w • F.lapMatrix ℝ).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((F.posSemidef_lapMatrix ℝ).smul hw)

theorem leafMatrix_isUnit (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 ≤ w) :
    IsUnit (1 + w • F.lapMatrix ℝ) :=
  (leafMatrix_posDef F hw).isUnit

theorem leafMatrix_det_isUnit (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 ≤ w) :
    IsUnit (1 + w • F.lapMatrix ℝ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (leafMatrix_isUnit F hw)

theorem leafInv_posDef (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 ≤ w) :
    (leafInv F w).PosDef :=
  (leafMatrix_posDef F hw).inv

theorem leafInv_isSymm (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 ≤ w) :
    (leafInv F w).IsSymm := by
  have hh := (leafInv_posDef F hw).1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh

theorem leafInv_mulVec_one (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 ≤ w) :
    leafInv F w *ᵥ (fun _ => 1) = fun _ => 1 := by
  have hmul : (1 + w • F.lapMatrix ℝ) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hl : F.lapMatrix ℝ *ᵥ (fun _ => (1 : ℝ)) = 0 := F.lapMatrix_mulVec_one_eq_zero ℝ
    rw [hl, smul_zero, add_zero]
  have hleft : leafInv F w * (1 + w • F.lapMatrix ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ (leafMatrix_det_isUnit F hw)
  have h1 := congrArg (leafInv F w *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] at h1
  exact h1.symm

private theorem one_dotProduct_symm_mulVec {α : Type*} [Fintype α]
    (B : Matrix α α ℝ) (hB : B.IsSymm) (hB1 : B *ᵥ (fun _ => 1) = fun _ => 1)
    (d : α → ℝ) : (fun _ => (1 : ℝ)) ⬝ᵥ (B *ᵥ d) = ∑ i, d i := by
  have hB_entry : ∀ i j, B i j = B j i := fun i j =>
    (congrFun (congrFun hB i) j).symm
  calc (fun _ => (1 : ℝ)) ⬝ᵥ (B *ᵥ d)
      = ∑ i : α, ∑ j : α, B i j * d j := by simp [dotProduct, Matrix.mulVec]
    _ = ∑ j : α, (∑ i : α, B j i) * d j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [hB_entry i j]
    _ = ∑ j : α, 1 * d j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := congrFun hB1 j
          simp only [Matrix.mulVec, dotProduct, mul_one] at hj
          rw [hj]
    _ = ∑ j : α, d j := by simp

theorem leafPostDeg_mulVec_leafInv_leafPostDeg (F : SimpleGraph ι) [DecidableRel F.Adj]
    {w : ℝ} (hw : 0 ≤ w) :
    leafPostDeg F w ⬝ᵥ (leafInv F w *ᵥ leafPostDeg F w) =
      (Fintype.card ι : ℝ) + 4 * w * (#F.edgeFinset : ℝ) +
        w ^ 2 * (leafDegVec F ⬝ᵥ (leafInv F w *ᵥ leafDegVec F)) := by
  have hb : leafPostDeg F w = (fun _ => 1) + w • leafDegVec F := by
    ext i
    simp [leafPostDeg, leafDegVec]
  have hB1 : leafInv F w *ᵥ (fun _ => 1) = fun _ => 1 := leafInv_mulVec_one F hw
  have h1Bd : (fun _ => (1 : ℝ)) ⬝ᵥ (leafInv F w *ᵥ leafDegVec F) = ∑ i, leafDegVec F i :=
    one_dotProduct_symm_mulVec (leafInv F w) (leafInv_isSymm F hw) hB1 (leafDegVec F)
  have hd_sum : ∑ i, leafDegVec F i = 2 * (#F.edgeFinset : ℝ) := by
    unfold leafDegVec
    exact_mod_cast F.sum_degrees_eq_twice_card_edges
  have hd1 : leafDegVec F ⬝ᵥ (fun _ => (1 : ℝ)) = 2 * (#F.edgeFinset : ℝ) := by
    simp [dotProduct, hd_sum]
  rw [hb, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, hB1, h1Bd, hd_sum, hd1]
  have h11 : (fun _ : ι => (1 : ℝ)) ⬝ᵥ (fun _ => 1) = (Fintype.card ι : ℝ) := by
    simp [dotProduct]
  rw [h11]
  ring

/-! ### Block-diagonal split for `G_F` -/

/-- Equivalence between `OffRoot (.inl v)` and `OffRoot v ⊕ ι`. -/
def offRootSumEquiv (v : V) : OffRoot (Sum.inl v : V ⊕ ι) ≃ OffRoot v ⊕ ι where
  toFun
    | ⟨.inl x, hx⟩ => .inl ⟨x, fun h => hx (congrArg Sum.inl h)⟩
    | ⟨.inr i, _⟩ => .inr i
  invFun
    | .inl ⟨x, hx⟩ => ⟨.inl x, fun h => hx (Sum.inl.inj h)⟩
    | .inr i => ⟨.inr i, Sum.inr_ne_inl⟩
  left_inv x := by rcases x with ⟨x | i, hx⟩ <;> rfl
  right_inv x := by rcases x with ⟨x, hx⟩ | i <;> rfl

theorem groundedLap_pendantGraph_submatrix (H : WeightedGraph V) (v : V)
    (F : SimpleGraph ι) [DecidableRel F.Adj] (w : ℝ) (hw : 0 ≤ w) :
    ((pendantGraph H v F w hw).groundedLap (.inl v)).submatrix
        (offRootSumEquiv v).symm (offRootSumEquiv v).symm =
      Matrix.fromBlocks (H.groundedLap v) 0 0 (1 + w • F.lapMatrix ℝ) := by
  ext a b
  rcases a with ⟨x, hx⟩ | i <;> rcases b with ⟨y, hy⟩ | j
  · dsimp only [Matrix.submatrix_apply, offRootSumEquiv, Equiv.coe_fn_symm_mk,
      WeightedGraph.groundedLap, WeightedGraph.laplacian, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
    rw [pendantGraph_deg_inl]
    simp [hx, pendantGraph]
  · simp [offRootSumEquiv, WeightedGraph.groundedLap, WeightedGraph.laplacian,
      pendantGraph, hx]
  · simp [offRootSumEquiv, WeightedGraph.groundedLap, WeightedGraph.laplacian,
      pendantGraph, hy]
  · dsimp only [Matrix.submatrix_apply, offRootSumEquiv, Equiv.coe_fn_symm_mk,
      WeightedGraph.groundedLap, WeightedGraph.laplacian, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      smul_eq_mul]
    rw [pendantGraph_deg_inr]
    simp only [Sum.inr.injEq, pendantGraph]
    by_cases hij : i = j
    · subst hij
      have hni : ¬ F.Adj i i := F.irrefl
      simp only [↓reduceIte, hni, sub_zero]
    · simp only [hij, ↓reduceIte, zero_sub]
      split_ifs <;> ring

private theorem submatrix_inv_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℝ) (hA : IsUnit A.det) :
    (A.submatrix e.symm e.symm)⁻¹ = A⁻¹.submatrix e.symm e.symm := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  have hsum : ∑ k : β, A⁻¹ (e.symm i) (e.symm k) * A (e.symm k) (e.symm j) =
      ∑ k : α, A⁻¹ (e.symm i) k * A k (e.symm j) :=
    e.symm.sum_comp (fun k => A⁻¹ (e.symm i) k * A k (e.symm j))
  rw [hsum]
  have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) (e.symm i)) (e.symm j)
  simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using hmul

private theorem fromBlocks_inv_diag {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℝ) (D : Matrix β β ℝ) (hA : IsUnit A.det) (hD : IsUnit D.det) :
    (Matrix.fromBlocks A (0 : Matrix α β ℝ) (0 : Matrix β α ℝ) D)⁻¹ =
      Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.nonsing_inv_mul A hA, Matrix.nonsing_inv_mul D hD, Matrix.fromBlocks_one]

theorem trace_fromBlocks_mul_diagonal {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (X : Matrix α α ℝ) (Y : Matrix β β ℝ) (a : α → ℝ) (b : β → ℝ) :
    Matrix.trace (Matrix.fromBlocks X 0 0 Y * Matrix.diagonal (Sum.elim a b)) =
      Matrix.trace (X * Matrix.diagonal a) + Matrix.trace (Y * Matrix.diagonal b) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp

theorem delta_separation (H : WeightedGraph V) (hH : H.Connected) (v : V)
    [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj] (w : ℝ) (hw : 0 ≤ w) :
    kemenyDelta H v F w hw = hostPenalty H v F w + starDelta F H.totalWeight w := by
  have hV_ne : Nonempty V := hH.nonempty
  have hsum_nt : Nontrivial (V ⊕ ι) := ⟨⟨.inl v, .inr (Classical.arbitrary ι), Sum.inl_ne_inr⟩⟩
  have hM : 0 < H.totalWeight + (Fintype.card ι : ℝ) := by
    have hm := H.totalWeight_nonneg
    have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have hT : 0 < H.totalWeight + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ) := by
    have hwl : 0 ≤ w * (#F.edgeFinset : ℝ) := mul_nonneg hw (Nat.cast_nonneg _)
    linarith
  have hk_formula : ∀ (G : SimpleGraph ι) [DecidableRel G.Adj],
      (pendantGraph H v G w hw).kemeny (.inl v) =
        Matrix.trace ((H.groundedLap v)⁻¹ * Matrix.diagonal (fun x : OffRoot v => H.deg x.1)) +
          Matrix.trace (leafInv G w * Matrix.diagonal (leafPostDeg G w)) -
          (H.hostScalar v + leafPostDeg G w ⬝ᵥ (leafInv G w *ᵥ leafPostDeg G w)) /
            (2 * (H.totalWeight + (Fintype.card ι : ℝ) + w * (#G.edgeFinset : ℝ))) := by
    intro G _
    let PG := pendantGraph H v G w hw
    have hPG_conn := pendantGraph_connected H hH v G w hw
    have hid := PG.grounded_identity hPG_conn (.inl v)
    rw [hid, pendantGraph_totalWeight]
    set e := (offRootSumEquiv v : OffRoot (Sum.inl v : V ⊕ ι) ≃ OffRoot v ⊕ ι)
    have hlap_eq : (PG.groundedLap (.inl v))⁻¹.submatrix e.symm e.symm =
        Matrix.fromBlocks (H.groundedLap v)⁻¹ 0 0 (leafInv G w) := by
      rw [← submatrix_inv_equiv e _ (PG.groundedLap_det_isUnit hPG_conn (.inl v)),
        groundedLap_pendantGraph_submatrix,
        fromBlocks_inv_diag _ _ (H.groundedLap_det_isUnit hH v) (leafMatrix_det_isUnit G hw)]
      rfl
    let aPG : OffRoot (.inl v : V ⊕ ι) → ℝ := fun z => PG.deg z.1
    let aH : OffRoot v → ℝ := fun x => H.deg x.1
    let bG : ι → ℝ := leafPostDeg G w
    have ha_elim : aPG ∘ e.symm = Sum.elim aH bG := by
      ext z
      rcases z with ⟨x, hx⟩ | i
      · simp [aPG, aH, e, offRootSumEquiv, PG, pendantGraph_deg_inl, hx]
      · simp [aPG, bG, e, offRootSumEquiv, PG, pendantGraph_deg_inr, leafPostDeg]
    have htr_eq : Matrix.trace ((PG.groundedLap (.inl v))⁻¹ * Matrix.diagonal aPG) =
        Matrix.trace ((H.groundedLap v)⁻¹ * Matrix.diagonal aH) +
          Matrix.trace (leafInv G w * Matrix.diagonal bG) := by
      have h1 : Matrix.trace ((PG.groundedLap (.inl v))⁻¹ * Matrix.diagonal aPG) =
          Matrix.trace (((PG.groundedLap (.inl v))⁻¹).submatrix e.symm e.symm *
            Matrix.diagonal (aPG ∘ e.symm)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [e.symm.injective.eq_iff]
      rw [h1, hlap_eq, ha_elim, trace_fromBlocks_mul_diagonal]
    have hquad_eq : aPG ⬝ᵥ ((PG.groundedLap (.inl v))⁻¹ *ᵥ aPG) =
        H.hostScalar v + bG ⬝ᵥ (leafInv G w *ᵥ bG) := by
      have h1 : aPG ⬝ᵥ ((PG.groundedLap (.inl v))⁻¹ *ᵥ aPG) =
          (aPG ∘ e.symm) ⬝ᵥ (((PG.groundedLap (.inl v))⁻¹).submatrix e.symm e.symm *ᵥ (aPG ∘ e.symm)) := by
        simp only [dotProduct, Matrix.mulVec]
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [← e.symm.sum_comp]
        rfl
      rw [h1, hlap_eq, ha_elim]
      simp only [dotProduct, Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add]
      rfl
    rw [htr_eq, hquad_eq]
  unfold kemenyDelta
  rw [hk_formula F, hk_formula ⊥]
  have hbot_inv : leafInv (⊥ : SimpleGraph ι) w = 1 := by
    simp [leafInv]
  have hbot_deg : leafPostDeg (⊥ : SimpleGraph ι) w = fun _ => 1 := by
    ext i
    simp [leafPostDeg]
  have hbot_tr : Matrix.trace (leafInv (⊥ : SimpleGraph ι) w *
      Matrix.diagonal (leafPostDeg (⊥ : SimpleGraph ι) w)) = (Fintype.card ι : ℝ) := by
    rw [hbot_inv, hbot_deg, Matrix.one_mul, Matrix.trace_diagonal]
    simp
  have hbot_quad : leafPostDeg (⊥ : SimpleGraph ι) w ⬝ᵥ
      (leafInv (⊥ : SimpleGraph ι) w *ᵥ leafPostDeg (⊥ : SimpleGraph ι) w) = (Fintype.card ι : ℝ) := by
    rw [hbot_inv, hbot_deg, Matrix.one_mulVec]
    simp [dotProduct]
  have hbot_edges : ∀ [Fintype (⊥ : SimpleGraph ι).edgeSet],
      (#(⊥ : SimpleGraph ι).edgeFinset : ℝ) = 0 := fun {_} => by
    rw [← Nat.cast_zero]
    congr 1
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_bot] at he
    exact he
  rw [hbot_tr, hbot_quad]
  simp_rw [hbot_edges, mul_zero, add_zero]
  rw [leafPostDeg_mulVec_leafInv_leafPostDeg F hw]
  unfold hostPenalty starDelta leafTraceDiff
  set m := H.totalWeight
  set k := (Fintype.card ι : ℝ)
  set ℓ := (#F.edgeFinset : ℝ)
  set s := H.hostScalar v
  set R := Matrix.trace (leafInv F w * Matrix.diagonal (leafPostDeg F w)) - k
  set Q := leafDegVec F ⬝ᵥ (leafInv F w *ᵥ leafDegVec F)
  have hM_ne : m + k ≠ 0 := hM.ne'
  have hT_ne : m + k + w * ℓ ≠ 0 := hT.ne'
  field_simp [hM_ne, hT_ne]
  ring

omit [DecidableEq ι] in
theorem hostPenalty_nonneg (H : WeightedGraph V) (hH : H.Connected) (v : V)
    [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ hostPenalty H v F w := by
  unfold hostPenalty
  have h1 : 0 ≤ w * (#F.edgeFinset : ℝ) * (H.hostScalar v - H.totalWeight) :=
    mul_nonneg (mul_nonneg hw (Nat.cast_nonneg _)) (sub_nonneg.mpr (H.hostScalar_ge hH v))
  have hm := H.totalWeight_nonneg
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hwl : 0 ≤ w * (#F.edgeFinset : ℝ) := mul_nonneg hw (Nat.cast_nonneg _)
  have hden : 0 ≤ 2 * (H.totalWeight + (Fintype.card ι : ℝ)) *
      (H.totalWeight + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)) := by positivity
  exact div_nonneg h1 hden

omit [DecidableEq ι] in
theorem hostPenalty_eq_zero_iff (H : WeightedGraph V) (hH : H.Connected) (v : V)
    [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj] (hF : 0 < #F.edgeFinset)
    {w : ℝ} (hw : 0 < w) :
    hostPenalty H v F w = 0 ↔ H.IsCenteredStar v := by
  unfold hostPenalty
  have hm := H.totalWeight_nonneg
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hℓ : (0 : ℝ) < #F.edgeFinset := Nat.cast_pos.mpr hF
  have hden : 0 < 2 * (H.totalWeight + (Fintype.card ι : ℝ)) *
      (H.totalWeight + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)) := by positivity
  rw [div_eq_zero_iff]
  simp only [mul_eq_zero, hw.ne', hℓ.ne', false_or, hden.ne', or_false, sub_eq_zero]
  exact H.hostScalar_eq_iff hH v

end PendantTwin

end PendantBraess
