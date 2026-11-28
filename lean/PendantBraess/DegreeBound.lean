import PendantBraess.Grounded
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Sharp Degree Bound (Proposition 3 and Complete Multipartite Equality)

This module formalizes Section 3 of *Sharp thresholds for Braess sets on pendant twins*:
* Elementary Loewner order reversal for positive definite matrices `Y - X ⪰ 0 ⇒ X⁻¹ - Y⁻¹ ⪰ 0`
  together with the exact quadratic-form nullity criterion `v ⬝ᵥ ((X⁻¹ - Y⁻¹) *ᵥ v) = 0 ↔ (Y - X) *ᵥ (Y⁻¹ *ᵥ v) = 0`,
  requiring no matrix square roots or spectral decompositions.
* The quadratic trace functional `quadTrace` combining the two `B`-terms against `Q = 2T D⁻¹ - J`,
  and its explicit rank-one PSD expansion showing positivity and exact equality iff `Fᶜ.lapMatrix *ᵥ a_i = 0`.
* Proposition 3 (`proposition_3` and `proposition_3_star`) and complete multipartite equality
  characterization (`proposition_3_eq_iff`).
* Exact closed-form evaluation for complete bipartite insertions `K_{a,b}` and cliques `K_k`.
-/

open Finset Matrix

namespace PendantBraess

section LoewnerInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem dotProduct_mulVec_symm (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (a b : ι → ℝ) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
  have hM_entry : ∀ x y, M x y = M y x := fun x y => (congrFun (congrFun hM x) y).symm
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hM_entry j i]
  ring

/-- Explicit identity for `v ⬝ᵥ ((X⁻¹ - Y⁻¹) *ᵥ v)`: for symmetric invertible `X, Y`, setting
`u = Y⁻¹ *ᵥ v` and `e = (Y - X) *ᵥ u`, we have
`v ⬝ᵥ ((X⁻¹ - Y⁻¹) *ᵥ v) = u ⬝ᵥ ((Y - X) *ᵥ u) + e ⬝ᵥ (X⁻¹ *ᵥ e)`. -/
theorem inv_sub_inv_quadForm_eq {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef) (v : ι → ℝ) :
    let u := Y⁻¹ *ᵥ v
    let e := (Y - X) *ᵥ u
    v ⬝ᵥ ((X⁻¹ - Y⁻¹) *ᵥ v) = u ⬝ᵥ ((Y - X) *ᵥ u) + e ⬝ᵥ (X⁻¹ *ᵥ e) := by
  intro u e
  have hX_det : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have hY_det : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit
  have hX_symm : Xᵀ = X := by
    have hh := hX.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hv : Y *ᵥ u = v := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hY_det, Matrix.one_mulVec]
  have he_def : e = v - X *ᵥ u := by
    dsimp [e]
    rw [Matrix.sub_mulVec, hv]
  have hXinv_e : X⁻¹ *ᵥ e = (X⁻¹ - Y⁻¹) *ᵥ v := by
    rw [he_def, Matrix.mulVec_sub, Matrix.sub_mulVec]
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX_det, Matrix.one_mulVec]
  have hXu_dot : (X *ᵥ u) ⬝ᵥ (X⁻¹ *ᵥ e) = u ⬝ᵥ e := by
    rw [dotProduct_mulVec_symm X hX_symm u (X⁻¹ *ᵥ e), Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hX_det, Matrix.one_mulVec]
  have hv2 : v = X *ᵥ u + e := by rw [he_def]; abel
  calc v ⬝ᵥ ((X⁻¹ - Y⁻¹) *ᵥ v)
      = (X *ᵥ u + e) ⬝ᵥ (X⁻¹ *ᵥ e) := by rw [← hXinv_e, ← hv2]
    _ = (X *ᵥ u) ⬝ᵥ (X⁻¹ *ᵥ e) + e ⬝ᵥ (X⁻¹ *ᵥ e) := add_dotProduct _ _ _
    _ = u ⬝ᵥ ((Y - X) *ᵥ u) + e ⬝ᵥ (X⁻¹ *ᵥ e) := by rw [hXu_dot]

theorem posSemidef_inv_sub_inv {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (hsub : (Y - X).PosSemidef) : (X⁻¹ - Y⁻¹).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hX.inv.1.sub hY.inv.1, fun v => ?_⟩
  rw [star_trivial, inv_sub_inv_quadForm_eq hX hY v]
  have h1 : 0 ≤ (Y⁻¹ *ᵥ v) ⬝ᵥ ((Y - X) *ᵥ (Y⁻¹ *ᵥ v)) := by
    simpa [star_trivial] using hsub.dotProduct_mulVec_nonneg (Y⁻¹ *ᵥ v)
  have h2 : 0 ≤ ((Y - X) *ᵥ (Y⁻¹ *ᵥ v)) ⬝ᵥ (X⁻¹ *ᵥ ((Y - X) *ᵥ (Y⁻¹ *ᵥ v))) := by
    simpa [star_trivial] using hX.inv.posSemidef.dotProduct_mulVec_nonneg ((Y - X) *ᵥ (Y⁻¹ *ᵥ v))
  exact add_nonneg h1 h2

theorem inv_sub_inv_quadForm_eq_zero_iff {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (hsub : (Y - X).PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ ((X⁻¹ - Y⁻¹) *ᵥ v) = 0 ↔ (Y - X) *ᵥ (Y⁻¹ *ᵥ v) = 0 := by
  rw [inv_sub_inv_quadForm_eq hX hY v]
  set u := Y⁻¹ *ᵥ v
  set e := (Y - X) *ᵥ u
  have h1 : 0 ≤ u ⬝ᵥ e := by
    simpa [star_trivial] using hsub.dotProduct_mulVec_nonneg u
  have h2 : 0 ≤ e ⬝ᵥ (X⁻¹ *ᵥ e) := by
    simpa [star_trivial] using hX.inv.posSemidef.dotProduct_mulVec_nonneg e
  constructor
  · intro hsum
    have he2 : e ⬝ᵥ (X⁻¹ *ᵥ e) = 0 := by linarith
    by_contra hne
    have hpos : 0 < e ⬝ᵥ (X⁻¹ *ᵥ e) := by
      simpa [star_trivial] using hX.inv.dotProduct_mulVec_pos hne
    linarith
  · intro he0
    rw [he0, dotProduct_zero, Matrix.mulVec_zero, dotProduct_zero, add_zero]

end LoewnerInverse

section CliqueAndQuadTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Degree of every vertex in the complete graph `⊤` on `V`. -/
theorem degree_top_eq (v : ι) : (⊤ : SimpleGraph ι).degree v = Fintype.card ι - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (⊤ : SimpleGraph ι).neighborFinset v = Finset.univ.erase v := by
    ext x
    simp [SimpleGraph.mem_neighborFinset, ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Sum of squared degrees `S_2 = ∑ i, d_i^2`. -/
def degSqSum (F : SimpleGraph ι) [DecidableRel F.Adj] : ℝ :=
  ∑ i, (F.degree i : ℝ) ^ 2

/-- Column `i` of the adjacency matrix of `F`. -/
def leafAdjCol (F : SimpleGraph ι) [DecidableRel F.Adj] (i : ι) : ι → ℝ :=
  fun j => if F.Adj i j then 1 else 0

omit [DecidableEq ι] in
theorem sum_leafAdjCol (F : SimpleGraph ι) [DecidableRel F.Adj] :
    (∑ i, leafAdjCol F i) = leafDegVec F := by
  ext j
  simp only [Finset.sum_apply, leafAdjCol, leafDegVec]
  rw [F.degree_eq_sum_if_adj (R := ℝ) j]
  refine Finset.sum_congr rfl fun i _ => by simp [SimpleGraph.adj_comm]

theorem top_lapMatrix_sub_eq_compl (F : SimpleGraph ι) [DecidableRel F.Adj] :
    (⊤ : SimpleGraph ι).lapMatrix ℝ - F.lapMatrix ℝ = Fᶜ.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsum : F.degree i + Fᶜ.degree i = Fintype.card ι - 1 := by
      have hdisj : Disjoint (F.neighborFinset i) (Fᶜ.neighborFinset i) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [SimpleGraph.mem_neighborFinset] at hx1 hx2
        exact hx2.2 hx1
      have hunion : F.neighborFinset i ∪ Fᶜ.neighborFinset i = Finset.univ.erase i := by
        ext x
        simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
          Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro (h | ⟨hne, _⟩)
          · exact h.ne.symm
          · exact hne.symm
        · intro hx
          by_cases hadj : F.Adj i x
          · exact Or.inl hadj
          · exact Or.inr ⟨Ne.symm hx, hadj⟩
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hcard
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hcard.symm
    have hc : ((⊤ : SimpleGraph ι).degree i : ℝ) = (F.degree i : ℝ) + (Fᶜ.degree i : ℝ) := by
      rw [degree_top_eq i]
      exact_mod_cast hsum.symm
    simp only [Matrix.sub_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply_eq, SimpleGraph.irrefl,
      ↓reduceIte, sub_zero]
    linarith
  · simp only [Matrix.sub_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply_ne _ hij, zero_sub,
      SimpleGraph.compl_adj, SimpleGraph.top_adj, hij, ne_eq, not_false_eq_true, true_and]
    by_cases hadj : F.Adj i j <;> simp [hadj]

/-- Explicit closed form `B_0 = (I + w J) / (1 + w k)` for `(I + w L_{K_k})⁻¹`. -/
noncomputable def cliqueInv (ι : Type*) [Fintype ι] [DecidableEq ι] (w : ℝ) : Matrix ι ι ℝ :=
  (1 / (1 + w * (Fintype.card ι : ℝ))) •
    ((1 : Matrix ι ι ℝ) + w • Matrix.of (fun _ _ => (1 : ℝ)))

theorem cliqueInv_isSymm (w : ℝ) : (cliqueInv ι w).IsSymm := by
  ext i j
  simp only [cliqueInv, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, eq_comm]

theorem leafInv_top_eq_cliqueInv [Nonempty ι] {w : ℝ} (hw : 0 ≤ w) :
    leafInv (⊤ : SimpleGraph ι) w = cliqueInv ι w := by
  have hk_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : 0 < 1 + w * (Fintype.card ι : ℝ) := by positivity
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  have hL : ∀ x y : ι, (1 + w • (⊤ : SimpleGraph ι).lapMatrix ℝ) x y =
      if x = y then 1 + w * ((Fintype.card ι : ℝ) - 1) else -w := fun x y => by
    by_cases hxy : x = y
    · subst hxy
      have hdeg : ((⊤ : SimpleGraph ι).degree x : ℝ) = (Fintype.card ι : ℝ) - 1 := by
        rw [degree_top_eq x, Nat.cast_pred Fintype.card_pos]
      have hni : ¬ (⊤ : SimpleGraph ι).Adj x x := (⊤ : SimpleGraph ι).irrefl
      simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply,
        SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply_eq, hdeg, SimpleGraph.adjMatrix_apply, hni, sub_zero,
        smul_eq_mul]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hxy]
  have hB : ∀ x y : ι, cliqueInv ι w x y =
      ((if x = y then (1 : ℝ) else 0) + w) / (1 + w * (Fintype.card ι : ℝ)) := fun x y => by
    simp only [cliqueInv, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    ring
  simp only [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ x : ι,
      (1 + w • (⊤ : SimpleGraph ι).lapMatrix ℝ) i x * cliqueInv ι w x j =
        (if i = x then (1 + w * ((Fintype.card ι : ℝ) - 1)) else -w) *
          (((if x = j then (1 : ℝ) else 0) + w) / (1 + w * (Fintype.card ι : ℝ))) := fun x => by
    rw [hL i x, hB x j]
  simp_rw [hterm]
  have hsplit : ∀ x : ι,
      (if i = x then 1 + w * ((Fintype.card ι : ℝ) - 1) else -w) *
        (((if x = j then (1 : ℝ) else 0) + w) / (1 + w * (Fintype.card ι : ℝ))) =
      (if x = i then (1 + w * (Fintype.card ι : ℝ)) *
          (((if x = j then (1 : ℝ) else 0) + w) / (1 + w * (Fintype.card ι : ℝ))) else 0) -
        w * (((if x = j then (1 : ℝ) else 0) + w) / (1 + w * (Fintype.card ι : ℝ))) := fun x => by
    by_cases hxi : x = i
    · subst hxi; simp; ring
    · have hix : i ≠ x := Ne.symm hxi
      simp [hxi, hix]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsum2 : ∑ x : ι, w * (((if x = j then (1 : ℝ) else 0) + w) / (1 + w * (Fintype.card ι : ℝ))) =
      w * (1 + w * (Fintype.card ι : ℝ)) / (1 + w * (Fintype.card ι : ℝ)) := by
    simp_rw [mul_div_assoc', div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum2]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    field_simp [hden_pos.ne']
    ring
  · simp only [hij, ↓reduceIte]
    field_simp [hden_pos.ne']
    ring

theorem leafInv_sub_cliqueInv_posSemidef [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj]
    {w : ℝ} (hw : 0 ≤ w) :
    (leafInv F w - cliqueInv ι w).PosSemidef := by
  rw [← leafInv_top_eq_cliqueInv hw]
  refine posSemidef_inv_sub_inv (leafMatrix_posDef F hw) (leafMatrix_posDef ⊤ hw) ?_
  have hdiff : (1 + w • (⊤ : SimpleGraph ι).lapMatrix ℝ) - (1 + w • F.lapMatrix ℝ) =
      w • Fᶜ.lapMatrix ℝ := by
    rw [← top_lapMatrix_sub_eq_compl F]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdiff]
  exact (Fᶜ.posSemidef_lapMatrix ℝ).smul hw

theorem compl_lapMatrix_mulVec_cliqueInv [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj]
    (w : ℝ) (v : ι → ℝ) :
    Fᶜ.lapMatrix ℝ *ᵥ (cliqueInv ι w *ᵥ v) =
      (1 / (1 + w * (Fintype.card ι : ℝ))) • (Fᶜ.lapMatrix ℝ *ᵥ v) := by
  have hJ : Fᶜ.lapMatrix ℝ *ᵥ (Matrix.of (fun _ _ : ι => (1 : ℝ)) *ᵥ v) = 0 := by
    have hv : Matrix.of (fun _ _ : ι => (1 : ℝ)) *ᵥ v = (∑ j, v j) • (fun _ : ι => (1 : ℝ)) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [hv, Matrix.mulVec_smul]
    have h1 := Fᶜ.lapMatrix_mulVec_one_eq_zero ℝ
    rw [show (1 : ι → ℝ) = fun _ => 1 from rfl] at h1
    rw [h1, smul_zero]
  unfold cliqueInv
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hJ, smul_zero, add_zero]

/-- Combined quadratic trace functional `tr(M A Q A) = 2T ∑ b_i⁻¹ a_iᵀ M a_i - dᵀ M d`. -/
noncomputable def quadTrace (F : SimpleGraph ι) [DecidableRel F.Adj] (m w : ℝ)
    (M : Matrix ι ι ℝ) : ℝ :=
  let T := m + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)
  let a := leafAdjCol F
  let b := leafPostDeg F w
  let d := leafDegVec F
  2 * T * (∑ i, (b i)⁻¹ * (a i ⬝ᵥ (M *ᵥ a i))) - d ⬝ᵥ (M *ᵥ d)

omit [DecidableEq ι] in
theorem quadTrace_sub (F : SimpleGraph ι) [DecidableRel F.Adj] (m w : ℝ)
    (M₁ M₂ : Matrix ι ι ℝ) :
    quadTrace F m w (M₁ - M₂) = quadTrace F m w M₁ - quadTrace F m w M₂ := by
  unfold quadTrace
  simp only [Matrix.sub_mulVec, dotProduct_sub, mul_sub, Finset.sum_sub_distrib]
  ring

omit [DecidableEq ι] in
theorem quadTrace_eq_rankOne_sum (F : SimpleGraph ι) [DecidableRel F.Adj] (m w : ℝ)
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) (hw : 0 ≤ w) :
    quadTrace F m w M =
      (2 * m + (Fintype.card ι : ℝ)) *
          ∑ i, (leafPostDeg F w i)⁻¹ * (leafAdjCol F i ⬝ᵥ (M *ᵥ leafAdjCol F i)) +
        (1 / 2) * ∑ i, ∑ j, leafPostDeg F w i * leafPostDeg F w j *
          (let q := (leafPostDeg F w i)⁻¹ • leafAdjCol F i -
            (leafPostDeg F w j)⁻¹ • leafAdjCol F j
           q ⬝ᵥ (M *ᵥ q)) := by
  set a := leafAdjCol F
  set b := leafPostDeg F w
  set d := leafDegVec F
  have hb_pos : ∀ i, 0 < b i := fun i => by
    dsimp [b, leafPostDeg]
    have hd : 0 ≤ (F.degree i : ℝ) := Nat.cast_nonneg _
    linarith [mul_nonneg hw hd]
  have hsymm : ∀ i j, a i ⬝ᵥ (M *ᵥ a j) = a j ⬝ᵥ (M *ᵥ a i) := fun i j => by
    have hM_entry : ∀ x y, M x y = M y x := fun x y => (congrFun (congrFun hM x) y).symm
    calc a i ⬝ᵥ (M *ᵥ a j)
        = ∑ x : ι, ∑ y : ι, a i x * M x y * a j y := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ = ∑ y : ι, ∑ x : ι, a j y * M y x * a i x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
            rw [hM_entry x y]; ring
      _ = a j ⬝ᵥ (M *ᵥ a i) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hterm : ∀ i j,
      b i * b j * (((b i)⁻¹ • a i - (b j)⁻¹ • a j) ⬝ᵥ
        (M *ᵥ ((b i)⁻¹ • a i - (b j)⁻¹ • a j))) =
      b j * (b i)⁻¹ * (a i ⬝ᵥ (M *ᵥ a i)) +
        b i * (b j)⁻¹ * (a j ⬝ᵥ (M *ᵥ a j)) - 2 * (a i ⬝ᵥ (M *ᵥ a j)) := by
    intro i j
    have hbi := (hb_pos i).ne'
    have hbj := (hb_pos j).ne'
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hsymm j i]
    field_simp [hbi, hbj]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_b : ∑ j : ι, b j = (Fintype.card ι : ℝ) + 2 * w * (#F.edgeFinset : ℝ) := by
    simp only [b, leafPostDeg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hs : ∑ j : ι, (F.degree j : ℝ) = 2 * (#F.edgeFinset : ℝ) := by
      exact_mod_cast F.sum_degrees_eq_twice_card_edges
    rw [hs]
    ring
  have hs1 : ∑ i : ι, ∑ j : ι, b j * (b i)⁻¹ * (a i ⬝ᵥ (M *ᵥ a i)) =
      (∑ j, b j) * ∑ i, (b i)⁻¹ * (a i ⬝ᵥ (M *ᵥ a i)) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hs2 : ∑ i : ι, ∑ j : ι, b i * (b j)⁻¹ * (a j ⬝ᵥ (M *ᵥ a j)) =
      (∑ j, b j) * ∑ i, (b i)⁻¹ * (a i ⬝ᵥ (M *ᵥ a i)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hd_eq : ∑ i, a i = d := sum_leafAdjCol F
  have hs3 : ∑ i : ι, ∑ j : ι, 2 * (a i ⬝ᵥ (M *ᵥ a j)) = 2 * (d ⬝ᵥ (M *ᵥ d)) := by
    calc ∑ i : ι, ∑ j : ι, 2 * (a i ⬝ᵥ (M *ᵥ a j))
        = 2 * ∑ i : ι, ∑ j : ι, a i ⬝ᵥ (M *ᵥ a j) := by
          simp_rw [← Finset.mul_sum]
      _ = 2 * ∑ i : ι, a i ⬝ᵥ (M *ᵥ ∑ j : ι, a j) := by
          congr 1; refine Finset.sum_congr rfl fun i _ => by
            rw [← dotProduct_sum, ← Matrix.mulVec_sum]
      _ = 2 * (d ⬝ᵥ (M *ᵥ d)) := by rw [← sum_dotProduct, hd_eq]
  rw [hs1, hs2, hs3, hsum_b]
  unfold quadTrace
  dsimp [a, b, d]
  ring

omit [DecidableEq ι] in
theorem quadTrace_posSemidef_nonneg (F : SimpleGraph ι) [DecidableRel F.Adj]
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    0 ≤ quadTrace F m w M := by
  have hM_symm : M.IsSymm := by
    have hh := hM.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  rw [quadTrace_eq_rankOne_sum F m w M hM_symm hw]
  have hb_nonneg : ∀ i, 0 ≤ leafPostDeg F w i := fun i => by
    unfold leafPostDeg
    exact add_nonneg zero_le_one (mul_nonneg hw (Nat.cast_nonneg _))
  have h1 : 0 ≤ (2 * m + (Fintype.card ι : ℝ)) *
      ∑ i, (leafPostDeg F w i)⁻¹ * (leafAdjCol F i ⬝ᵥ (M *ᵥ leafAdjCol F i)) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (inv_nonneg.mpr (hb_nonneg i))
      (by simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (leafAdjCol F i))
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, leafPostDeg F w i * leafPostDeg F w j *
      (let q := (leafPostDeg F w i)⁻¹ • leafAdjCol F i -
        (leafPostDeg F w j)⁻¹ • leafAdjCol F j
       q ⬝ᵥ (M *ᵥ q)) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hb_nonneg i) (hb_nonneg j)) ?_)
    have hq := hM.dotProduct_mulVec_nonneg
      ((leafPostDeg F w i)⁻¹ • leafAdjCol F i - (leafPostDeg F w j)⁻¹ • leafAdjCol F j)
    rw [star_trivial] at hq
    exact hq
  exact add_nonneg h1 h2

theorem quadTrace_posSemidef_eq_zero_iff [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj]
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    quadTrace F m w M = 0 ↔ ∀ i, leafAdjCol F i ⬝ᵥ (M *ᵥ leafAdjCol F i) = 0 := by
  have hM_symm : M.IsSymm := by
    have hh := hM.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  constructor
  · intro hq i
    rw [quadTrace_eq_rankOne_sum F m w M hM_symm hw] at hq
    have hb_pos : ∀ j, 0 < leafPostDeg F w j := fun j => by
      unfold leafPostDeg
      have hd : 0 ≤ (F.degree j : ℝ) := Nat.cast_nonneg _
      linarith [mul_nonneg hw hd]
    have hquad_nn : ∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v) := fun v => by
      simpa [star_trivial] using hM.dotProduct_mulVec_nonneg v
    have h1_nn : 0 ≤ (2 * m + (Fintype.card ι : ℝ)) *
        ∑ j, (leafPostDeg F w j)⁻¹ * (leafAdjCol F j ⬝ᵥ (M *ᵥ leafAdjCol F j)) :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ => mul_nonneg (inv_pos.mpr (hb_pos j)).le (hquad_nn _))
    have h2_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, leafPostDeg F w i * leafPostDeg F w j *
        (let q := (leafPostDeg F w i)⁻¹ • leafAdjCol F i -
          (leafPostDeg F w j)⁻¹ • leafAdjCol F j
         q ⬝ᵥ (M *ᵥ q)) := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => ?_)
      dsimp only
      exact mul_nonneg (mul_pos (hb_pos i') (hb_pos j')).le (hquad_nn _)
    have hsum0 : ∑ j, (leafPostDeg F w j)⁻¹ * (leafAdjCol F j ⬝ᵥ (M *ᵥ leafAdjCol F j)) = 0 := by
      have hk : (0 : ℝ) < 2 * m + Fintype.card ι := by
        have hk0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
        linarith
      nlinarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (inv_pos.mpr (hb_pos j)).le (hquad_nn _)).mp hsum0 i (Finset.mem_univ i)
    rw [mul_eq_zero] at hi
    rcases hi with hinv | hdot
    · exact absurd hinv (inv_pos.mpr (hb_pos i)).ne'
    · exact hdot
  · intro hall
    have hzero : ∀ i, M *ᵥ leafAdjCol F i = 0 := fun i => by
      rw [← hM.toLinearMap₂'_zero_iff]
      simpa [Matrix.toLinearMap₂'_apply', star_trivial] using hall i
    have hd : M *ᵥ leafDegVec F = 0 := by
      rw [← sum_leafAdjCol F, Matrix.mulVec_sum]
      simp [hzero]
    unfold quadTrace
    simp [hall, hd]

private theorem mulVec_single_one (M : Matrix ι ι ℝ) (i x : ι) :
    (M *ᵥ Pi.single i (1 : ℝ)) x = M x i := by
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem leafTraceDiff_eq (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 ≤ w) :
    leafTraceDiff F w =
      w ^ 2 * ∑ i, (leafPostDeg F w i)⁻¹ *
        (leafAdjCol F i ⬝ᵥ (leafInv F w *ᵥ leafAdjCol F i)) := by
  let L' := 1 + w • F.lapMatrix ℝ
  let B := leafInv F w
  let b := leafPostDeg F w
  let a := leafAdjCol F
  have hL_det : IsUnit L'.det := leafMatrix_det_isUnit F hw
  have hL_ei : ∀ i : ι, L' *ᵥ Pi.single i (1 : ℝ) = b i • Pi.single i 1 - w • a i := fun i => by
    ext x
    rw [mulVec_single_one L' i x]
    by_cases hxi : x = i
    · subst hxi
      simp [L', b, a, leafPostDeg, leafAdjCol, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        F.irrefl]
    · have hcomm : F.Adj x i ↔ F.Adj i x := SimpleGraph.adj_comm F x i
      simp only [L', b, a, leafPostDeg, leafAdjCol, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, hxi, ↓reduceIte, mul_zero, zero_add, sub_zero, Matrix.sub_apply,
        Matrix.diagonal_apply, hcomm]
      split_ifs <;> ring
  have hwa : ∀ i : ι, w • a i = b i • Pi.single i 1 - L' *ᵥ Pi.single i 1 := fun i => by
    rw [hL_ei i]
    abel
  have hquad_i : ∀ i : ι,
      w ^ 2 * (a i ⬝ᵥ (B *ᵥ a i)) = (b i) ^ 2 * B i i - b i := fun i => by
    have hlhs : w ^ 2 * (a i ⬝ᵥ (B *ᵥ a i)) = (w • a i) ⬝ᵥ (B *ᵥ (w • a i)) := by
      simp [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
      ring
    have hBe : B *ᵥ (L' *ᵥ Pi.single i (1 : ℝ)) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec]
      dsimp [B, leafInv, L']
      rw [Matrix.nonsing_inv_mul _ hL_det, Matrix.one_mulVec]
    have hLB : (L' *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (B *ᵥ Pi.single i 1) = 1 := by
      have hL'_symm : L'ᵀ = L' := by
        dsimp [L']
        rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
          F.isSymm_lapMatrix ℝ]
      have hL'B : L' * B = 1 := by
        dsimp [B, leafInv, L']
        exact Matrix.mul_nonsing_inv _ hL_det
      calc (L' *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (B *ᵥ Pi.single i 1)
          = Pi.single i (1 : ℝ) ⬝ᵥ (L' *ᵥ (B *ᵥ Pi.single i 1)) :=
              dotProduct_mulVec_symm L' hL'_symm (Pi.single i 1) (B *ᵥ Pi.single i 1)
        _ = Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i 1 := by
              rw [Matrix.mulVec_mulVec, hL'B, Matrix.one_mulVec]
        _ = 1 := by
              simp [dotProduct, Pi.single_apply]
    have hLe : (L' *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ Pi.single i 1 = b i := by
      rw [hL_ei i]
      have ha_i : a i i = 0 := by simp [a, leafAdjCol]
      simp [sub_dotProduct, smul_dotProduct, ha_i, Pi.single_apply]
    have heBe : Pi.single i (1 : ℝ) ⬝ᵥ (B *ᵥ Pi.single i 1) = B i i := by
      simp only [dotProduct, mulVec_single_one, Pi.single_apply]
      rw [Finset.sum_eq_single i (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ i) h)]
      simp
    have hLBe : (L' *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (b i • (B *ᵥ Pi.single i 1)) = b i := by
      rw [dotProduct_smul, hLB, smul_eq_mul, mul_one]
    have he1 : Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [hlhs, hwa i, Matrix.mulVec_sub, Matrix.mulVec_smul, hBe, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_dotProduct, heBe, hLBe, hLe, he1]
    ring
  have hb_pos : ∀ i, 0 < b i := fun i => by
    dsimp [b, leafPostDeg]
    have hd : 0 ≤ (F.degree i : ℝ) := Nat.cast_nonneg _
    linarith [mul_nonneg hw hd]
  have htr : leafTraceDiff F w = ∑ i, (b i * B i i - 1) := by
    unfold leafTraceDiff
    have hcard : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
    rw [hcard, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbi := (hb_pos i).ne'
  have hqi := hquad_i i
  calc b i * B i i - 1
      = (b i)⁻¹ * ((b i) ^ 2 * B i i - b i) := by field_simp [hbi]
    _ = (b i)⁻¹ * (w ^ 2 * (a i ⬝ᵥ (B *ᵥ a i))) := by rw [hqi]
    _ = w ^ 2 * ((b i)⁻¹ * (a i ⬝ᵥ (B *ᵥ a i))) := by ring

theorem two_mul_T_mul_starDelta_add [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj]
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w) :
    let T := m + (Fintype.card ι : ℝ) + w * (#F.edgeFinset : ℝ)
    2 * T * starDelta F m w + 3 * w * (#F.edgeFinset : ℝ) =
      w ^ 2 * quadTrace F m w (leafInv F w) := by
  intro T
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hwl : 0 ≤ w * (#F.edgeFinset : ℝ) := mul_nonneg hw (Nat.cast_nonneg _)
  have hT : T ≠ 0 := by dsimp [T]; positivity
  unfold starDelta quadTrace
  rw [leafTraceDiff_eq F hw]
  dsimp only [T]
  field_simp [hT]
  ring

theorem quadTrace_cliqueInv [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj]
    (m : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    let k := (Fintype.card ι : ℝ)
    let ℓ := (#F.edgeFinset : ℝ)
    w ^ 2 * quadTrace F m w (cliqueInv ι w) - 3 * w * ℓ =
      w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (1 + w * k) := by
  intro k ℓ
  set denom := 1 + w * k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  set a := leafAdjCol F
  set b := leafPostDeg F w
  set d := leafDegVec F
  have hb_pos : ∀ i, 0 < b i := fun i => by
    dsimp [b, leafPostDeg]
    have hd : 0 ≤ (F.degree i : ℝ) := Nat.cast_nonneg _
    linarith [mul_nonneg hw hd]
  have haBa : ∀ i, a i ⬝ᵥ (cliqueInv ι w *ᵥ a i) =
      ((F.degree i : ℝ) + w * (F.degree i : ℝ) ^ 2) / denom := by
    intro i
    have hsum_a : ∑ j, a i j = (F.degree i : ℝ) := by
      simp [a, leafAdjCol, F.degree_eq_sum_if_adj (R := ℝ) i]
    have hsq_a : ∑ j, a i j * a i j = (F.degree i : ℝ) := by
      have : ∀ j, a i j * a i j = a i j := fun j => by
        dsimp [a, leafAdjCol]
        split_ifs <;> ring
      simp_rw [this, hsum_a]
    simp only [cliqueInv, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_add, smul_eq_mul]
    have hJa : (Matrix.of (fun _ _ : ι => (1 : ℝ)) *ᵥ a i) = fun _ => (F.degree i : ℝ) := by
      ext x
      simp [Matrix.mulVec, dotProduct, hsum_a]
    rw [hJa]
    have h1 : a i ⬝ᵥ a i = (F.degree i : ℝ) := hsq_a
    have h2 : a i ⬝ᵥ (fun _ => (F.degree i : ℝ)) = (F.degree i : ℝ) ^ 2 := by
      simp [dotProduct, ← Finset.sum_mul, hsum_a, sq]
    rw [h1, h2]
    dsimp only [denom, k]
    ring
  have hdBd : d ⬝ᵥ (cliqueInv ι w *ᵥ d) = (degSqSum F + 4 * w * ℓ ^ 2) / denom := by
    have hsum_d : ∑ j, d j = 2 * (#F.edgeFinset : ℝ) := by
      unfold d leafDegVec
      exact_mod_cast F.sum_degrees_eq_twice_card_edges
    change ∑ j, d j = 2 * ℓ at hsum_d
    have hdd : d ⬝ᵥ d = degSqSum F := by
      simp [dotProduct, d, leafDegVec, degSqSum, sq]
    have hJd : (Matrix.of (fun _ _ : ι => (1 : ℝ)) *ᵥ d) = fun _ => 2 * ℓ := by
      ext x
      simp [Matrix.mulVec, dotProduct, hsum_d]
    simp only [cliqueInv, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_smul, dotProduct_add, smul_eq_mul, hJd, hdd]
    have h2 : d ⬝ᵥ (fun _ => 2 * ℓ) = 4 * ℓ ^ 2 := by
      simp [dotProduct, ← Finset.sum_mul, hsum_d]
      ring
    rw [h2]
    dsimp only [denom, k]
    ring
  have hsum_term : ∑ i : ι, (b i)⁻¹ * (a i ⬝ᵥ (cliqueInv ι w *ᵥ a i)) = 2 * ℓ / denom := by
    simp_rw [haBa]
    have hterm : ∀ i : ι, (b i)⁻¹ * (((F.degree i : ℝ) + w * (F.degree i : ℝ) ^ 2) / denom) =
        (F.degree i : ℝ) / denom := fun i => by
      have hbi := (hb_pos i).ne'
      have hfac : (F.degree i : ℝ) + w * (F.degree i : ℝ) ^ 2 = (F.degree i : ℝ) * b i := by
        dsimp [b, leafPostDeg]; ring
      rw [hfac]
      field_simp [hbi, hdenom_pos.ne']
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
    have hs : ∑ i : ι, (F.degree i : ℝ) = 2 * (#F.edgeFinset : ℝ) := by
      exact_mod_cast F.sum_degrees_eq_twice_card_edges
    rw [hs]
  unfold quadTrace
  change w ^ 2 * (2 * (m + k + w * ℓ) * ∑ i, (b i)⁻¹ * (a i ⬝ᵥ (cliqueInv ι w *ᵥ a i)) -
      d ⬝ᵥ (cliqueInv ι w *ᵥ d)) - 3 * w * ℓ =
    w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / denom
  rw [hsum_term, hdBd]
  field_simp [hdenom_pos.ne']
  ring

theorem proposition_3_star [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj]
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w) :
    let k := (Fintype.card ι : ℝ)
    let ℓ := (#F.edgeFinset : ℝ)
    let T := m + k + w * ℓ
    starDelta F m w ≥ w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (2 * T * (1 + w * k)) := by
  intro k ℓ T
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  have hwl : 0 ≤ w * ℓ := mul_nonneg hw (Nat.cast_nonneg _)
  have hT : 0 < T := by dsimp [T]; linarith
  have hdiff_nn : 0 ≤ quadTrace F m w (leafInv F w - cliqueInv ι w) :=
    quadTrace_posSemidef_nonneg F hm hw (leafInv_sub_cliqueInv_posSemidef F hw)
  have hsub := quadTrace_sub F m w (leafInv F w) (cliqueInv ι w)
  have hstar := two_mul_T_mul_starDelta_add F hm hw
  have hcliq := quadTrace_cliqueInv F m hw
  change 2 * T * starDelta F m w + 3 * w * ℓ = w ^ 2 * quadTrace F m w (leafInv F w) at hstar
  change w ^ 2 * quadTrace F m w (cliqueInv ι w) - 3 * w * ℓ =
    w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (1 + w * k) at hcliq
  have hbound : w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (1 + w * k) ≤
      2 * T * starDelta F m w := by
    have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
    have hq : w ^ 2 * quadTrace F m w (cliqueInv ι w) ≤ w ^ 2 * quadTrace F m w (leafInv F w) := by
      nlinarith
    linarith
  have h1wk : 0 < 1 + w * k := by positivity
  rw [ge_iff_le, div_le_iff₀ (show (0 : ℝ) < 2 * T * (1 + w * k) by positivity)]
  calc w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F)
      = (w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (1 + w * k)) * (1 + w * k) := by
          field_simp [h1wk.ne']
    _ ≤ (2 * T * starDelta F m w) * (1 + w * k) :=
          mul_le_mul_of_nonneg_right hbound h1wk.le
    _ = starDelta F m w * (2 * T * (1 + w * k)) := by ring

theorem proposition_3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : WeightedGraph V) (hH : H.Connected) (v : V)
    [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 ≤ w) :
    let m := H.totalWeight
    let k := (Fintype.card ι : ℝ)
    let ℓ := (#F.edgeFinset : ℝ)
    let T := m + k + w * ℓ
    kemenyDelta H v F w hw ≥ hostPenalty H v F w +
      w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (2 * T * (1 + w * k)) := by
  intro m k ℓ T
  rw [delta_separation H hH v F w hw]
  exact add_le_add_right (proposition_3_star F H.totalWeight_nonneg hw) _

theorem compl_lapMatrix_mulVec_leafAdjCol_eq_zero_iff_isCompleteMultipartite
    (F : SimpleGraph ι) [DecidableRel F.Adj] :
    (∀ i : ι, Fᶜ.lapMatrix ℝ *ᵥ leafAdjCol F i = 0) ↔ F.IsCompleteMultipartite := by
  simp_rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj]
  constructor
  · intro hall
    refine ⟨fun u v z huv hvz hadj => ?_⟩
    have huv_ne : u ≠ v := by
      rintro rfl
      exact hvz hadj
    have hcomp : Fᶜ.Adj u v := ⟨huv_ne, huv⟩
    have heq := hall z u v hcomp
    have hzu : leafAdjCol F z u = 1 := by simp [leafAdjCol, hadj.symm]
    rw [hzu] at heq
    have hzv : F.Adj z v := by
      by_contra hnot
      simp [leafAdjCol, hnot] at heq
    exact hvz hzv.symm
  · intro ⟨htrans⟩ i x y hcomp
    rw [SimpleGraph.compl_adj] at hcomp
    have hiff : F.Adj i x ↔ F.Adj i y := by
      constructor <;> intro h
      · by_contra hny
        exact absurd h (htrans i y x hny (fun h' => hcomp.2 h'.symm))
      · by_contra hnx
        exact absurd h (htrans i x y hnx hcomp.2)
    simp [leafAdjCol, hiff]

theorem proposition_3_star_eq_iff [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj]
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) :
    let k := (Fintype.card ι : ℝ)
    let ℓ := (#F.edgeFinset : ℝ)
    let T := m + k + w * ℓ
    (starDelta F m w = w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (2 * T * (1 + w * k))) ↔
      F.IsCompleteMultipartite := by
  intro k ℓ T
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  have hwl : 0 ≤ w * ℓ := mul_nonneg hw.le (Nat.cast_nonneg _)
  have hT : 0 < T := by dsimp [T]; linarith
  have h1wk : 0 < 1 + w * k := by positivity
  have hsub := quadTrace_sub F m w (leafInv F w) (cliqueInv ι w)
  have hstar := two_mul_T_mul_starDelta_add F hm hw.le
  have hcliq := quadTrace_cliqueInv F m hw.le
  change 2 * T * starDelta F m w + 3 * w * ℓ = w ^ 2 * quadTrace F m w (leafInv F w) at hstar
  change w ^ 2 * quadTrace F m w (cliqueInv ι w) - 3 * w * ℓ =
    w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (1 + w * k) at hcliq
  have heq_quad :
      (starDelta F m w = w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (2 * T * (1 + w * k))) ↔
        quadTrace F m w (leafInv F w - cliqueInv ι w) = 0 := by
    have hdiff_id : w ^ 2 * quadTrace F m w (leafInv F w - cliqueInv ι w) =
        2 * T * starDelta F m w -
          w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (1 + w * k) := by
      rw [hsub]
      linarith
    constructor
    · intro h
      have hmul0 : w ^ 2 * quadTrace F m w (leafInv F w - cliqueInv ι w) = 0 := by
        rw [hdiff_id, h]
        field_simp [hT.ne', h1wk.ne']
        ring
      exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 hw.ne')
    · intro hq0
      rw [hq0, mul_zero] at hdiff_id
      have h2T : 2 * T * starDelta F m w =
          w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (1 + w * k) :=
        sub_eq_zero.mp hdiff_id.symm
      field_simp [hT.ne', h1wk.ne'] at h2T ⊢
      linarith
  rw [heq_quad, quadTrace_posSemidef_eq_zero_iff F hm hw.le (leafInv_sub_cliqueInv_posSemidef F hw.le)]
  have htop_sub : (1 + w • (⊤ : SimpleGraph ι).lapMatrix ℝ) - (1 + w • F.lapMatrix ℝ) =
      w • Fᶜ.lapMatrix ℝ := by
    rw [← top_lapMatrix_sub_eq_compl F]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have htop_sub_psd : ((1 + w • (⊤ : SimpleGraph ι).lapMatrix ℝ) -
      (1 + w • F.lapMatrix ℝ)).PosSemidef := by
    rw [htop_sub]
    exact (Fᶜ.posSemidef_lapMatrix ℝ).smul hw.le
  have hiff_all : (∀ i, leafAdjCol F i ⬝ᵥ ((leafInv F w - cliqueInv ι w) *ᵥ leafAdjCol F i) = 0) ↔
      (∀ i, Fᶜ.lapMatrix ℝ *ᵥ leafAdjCol F i = 0) := by
    refine forall_congr' fun i => ?_
    rw [← leafInv_top_eq_cliqueInv hw.le]
    dsimp only [leafInv]
    rw [inv_sub_inv_quadForm_eq_zero_iff (leafMatrix_posDef F hw.le) (leafMatrix_posDef ⊤ hw.le)
      htop_sub_psd (leafAdjCol F i)]
    rw [htop_sub, Matrix.smul_mulVec, smul_eq_zero, or_iff_right hw.ne']
    change Fᶜ.lapMatrix ℝ *ᵥ (leafInv (⊤ : SimpleGraph ι) w *ᵥ leafAdjCol F i) = 0 ↔ _
    rw [leafInv_top_eq_cliqueInv hw.le, compl_lapMatrix_mulVec_cliqueInv F w, smul_eq_zero,
      or_iff_right (one_div_ne_zero h1wk.ne')]
  rw [hiff_all, compl_lapMatrix_mulVec_leafAdjCol_eq_zero_iff_isCompleteMultipartite]

theorem proposition_3_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : WeightedGraph V) (hH : H.Connected) (v : V)
    [Nonempty ι] (F : SimpleGraph ι) [DecidableRel F.Adj] {w : ℝ} (hw : 0 < w) :
    let m := H.totalWeight
    let k := (Fintype.card ι : ℝ)
    let ℓ := (#F.edgeFinset : ℝ)
    let T := m + k + w * ℓ
    (kemenyDelta H v F w hw.le = hostPenalty H v F w +
      w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (2 * T * (1 + w * k))) ↔
      F.IsCompleteMultipartite := by
  intro m k ℓ T
  rw [delta_separation H hH v F w hw.le]
  constructor
  · intro h
    have hs : starDelta F m w =
        w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum F) / (2 * T * (1 + w * k)) := by
      linarith
    exact (proposition_3_star_eq_iff F H.totalWeight_nonneg hw).mp hs
  · intro hcm
    have hs := (proposition_3_star_eq_iff F H.totalWeight_nonneg hw).mpr hcm
    linarith

theorem starDelta_top [Nonempty ι] {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) :
    let k := (Fintype.card ι : ℝ)
    let ℓ := (#(⊤ : SimpleGraph ι).edgeFinset : ℝ)
    let T := m + k + w * ℓ
    starDelta (⊤ : SimpleGraph ι) m w =
      w * ℓ * (w * (4 * m - k + 2) - 3) / (2 * T * (1 + w * k)) := by
  intro k ℓ T
  have heq := (proposition_3_star_eq_iff (⊤ : SimpleGraph ι) hm hw).mpr
    SimpleGraph.IsCompleteMultipartite.top
  have hk_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hsum_deg : ∑ i : ι, ((⊤ : SimpleGraph ι).degree i : ℝ) = 2 * (#(⊤ : SimpleGraph ι).edgeFinset : ℝ) := by
    exact_mod_cast (⊤ : SimpleGraph ι).sum_degrees_eq_twice_card_edges
  have hdeg_i : ∀ i : ι, ((⊤ : SimpleGraph ι).degree i : ℝ) = k - 1 := fun i => by
    rw [degree_top_eq i, Nat.cast_pred hk_pos]
  have h2l : k * (k - 1) = 2 * ℓ := by
    change ∑ i : ι, ((⊤ : SimpleGraph ι).degree i : ℝ) = 2 * ℓ at hsum_deg
    rw [← hsum_deg]
    simp_rw [hdeg_i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hS2 : degSqSum (⊤ : SimpleGraph ι) = 2 * ℓ * (k - 1) := by
    unfold degSqSum
    simp_rw [hdeg_i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (k * (k - 1) ^ 2) = 2 * ℓ * (k - 1)
    calc k * (k - 1) ^ 2 = (k * (k - 1)) * (k - 1) := by ring
      _ = 2 * ℓ * (k - 1) := by rw [h2l]
  change starDelta (⊤ : SimpleGraph ι) m w =
    w * ((w * (4 * m + k) - 3) * ℓ - w * degSqSum (⊤ : SimpleGraph ι)) / (2 * T * (1 + w * k)) at heq
  rw [heq, hS2]
  congr 1
  ring

theorem starDelta_completeBipartite (a b : ℕ) (hab : 0 < a + b)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj]
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) :
    let G := completeBipartiteGraph (Fin a) (Fin b)
    let k := ((a + b : ℕ) : ℝ)
    let ℓ := ((a * b : ℕ) : ℝ)
    let T := m + k + w * ℓ
    starDelta G m w = w * ℓ * (4 * w * m - 3) / (2 * T * (1 + w * k)) := by
  intro G k ℓ T
  have hne : Nonempty (Fin a ⊕ Fin b) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hb : 0 < b := by omega
      exact ⟨.inr ⟨0, hb⟩⟩
    · exact ⟨.inl ⟨0, ha⟩⟩
  have heq := (proposition_3_star_eq_iff G hm hw).mpr
    (SimpleGraph.IsCompleteMultipartite.completeBipartiteGraph (Fin a) (Fin b))
  have hdeg_inl : ∀ i : Fin a, G.degree (.inl i) = b := fun i => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset (.inl i) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
      rcases x with x | y <;> simp [G, completeBipartiteGraph]
    rw [hnf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_inr : ∀ j : Fin b, G.degree (.inr j) = a := fun j => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset (.inr j) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
      rcases x with x | y <;> simp [G, completeBipartiteGraph]
    rw [hnf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hedges : #G.edgeFinset = a * b := by
    have hs := G.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at hs
    simp_rw [hdeg_inl, hdeg_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.mul_comm b a] at hs
    omega
  have hS2 : degSqSum G = k * ℓ := by
    unfold degSqSum
    rw [Fintype.sum_sum_type]
    simp_rw [hdeg_inl, hdeg_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast [k, ℓ]
    ring
  have hcard : (Fintype.card (Fin a ⊕ Fin b) : ℝ) = k := by
    simp [k, Fintype.card_sum]
  have hedgeR : (#G.edgeFinset : ℝ) = ℓ := by
    dsimp [ℓ]
    exact_mod_cast hedges
  change starDelta G m w =
    w * ((w * (4 * m + (Fintype.card (Fin a ⊕ Fin b) : ℝ)) - 3) * (#G.edgeFinset : ℝ) -
      w * degSqSum G) /
      (2 * (m + (Fintype.card (Fin a ⊕ Fin b) : ℝ) + w * (#G.edgeFinset : ℝ)) *
        (1 + w * (Fintype.card (Fin a ⊕ Fin b) : ℝ))) at heq
  rw [hcard, hedgeR, hS2] at heq
  rw [heq]
  congr 1
  ring

end CliqueAndQuadTrace

end PendantBraess
