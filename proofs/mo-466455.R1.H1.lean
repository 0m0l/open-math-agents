import OMAReductions.R_mo_466455_R1

open OMA.S_mo_466455

namespace OMA.Sol466455

open Set

lemma span_top {n : ℕ} (v : Fin n → Space) (hv : HasVertices v) :
    affineSpan ℝ (Set.range v) = ⊤ :=
  interior_convexHull_nonempty_iff_affineSpan_eq_top.1 hv.2.1

lemma rank_three {n : ℕ} (v : Fin n → Space) (hv : HasVertices v) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range v)) = 3 := by
  rw [← direction_affineSpan, span_top v hv, AffineSubspace.direction_top, finrank_top]
  simp

lemma n_eq {n : ℕ} (v : Fin n → Space) (hv : HasVertices v) (hn : n ≤ 4) : n = 4 := by
  have hrank := rank_three v hv
  rcases n with _ | m
  · exfalso
    obtain ⟨x, hx⟩ := hv.2.1
    rw [Set.range_eq_empty v, convexHull_empty, interior_empty] at hx
    exact hx
  · have := finrank_vectorSpan_range_le ℝ v (n := m) (by simp)
    omega

lemma aff_ind (v : Fin 4 → Space) (hv : HasVertices v) : AffineIndependent ℝ v := by
  rw [affineIndependent_iff_le_finrank_vectorSpan ℝ v (n := 3) (by simp), rank_three v hv]

lemma edge_all (v : Fin 4 → Space) (hv : HasVertices v) (i j : Fin 4) (hij : i ≠ j) :
    Edge v i j := by
  classical
  have key : ∀ i j : Fin 4, ∃ m : Fin 4, m ≠ i ∧ m ≠ j := by decide
  obtain ⟨m, hmi, hmj⟩ := key i j
  let b : AffineBasis (Fin 4) ℝ Space := ⟨v, aff_ind v hv, span_top v hv⟩
  have hb : ∀ k, b k = v k := fun _ => rfl
  let f : Space →ᵃ[ℝ] ℝ := b.coord i + b.coord j
  have hf : ∀ k, f (v k) = if k = i ∨ k = j then 1 else 0 := by
    intro k
    simp only [f, AffineMap.coe_add, Pi.add_apply, ← hb, b.coord_apply]
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> subst_vars <;> simp_all [eq_comm]
  let u : Space :=
    (InnerProductSpace.toDual ℝ Space).symm (LinearMap.toContinuousLinearMap f.linear)
  have hu : ∀ x, inner ℝ u x = f x - f 0 := by
    intro x
    simp only [u, InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']
    have h := f.linearMap_vsub x 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
    exact h
  refine ⟨hij, u, 1 - f 0, ?_, fun k => ?_⟩
  · intro h0
    have h1 := hu (v i)
    have h2 := hu (v m)
    rw [h0, inner_zero_left] at h1 h2
    rw [hf, if_pos (Or.inl rfl)] at h1
    rw [hf, if_neg (by tauto)] at h2
    linarith
  · rw [hu, hf]
    by_cases h : k = i ∨ k = j
    · rw [if_pos h]
      exact ⟨le_rfl, iff_of_true (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact h) rfl⟩
    · rw [if_neg h]
      refine ⟨by linarith, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h'; exact absurd h' h
      · intro h'; linarith

lemma congr4 (v w : Fin 4 → Space) (hv : AffineIndependent ℝ v)
    (hv' : affineSpan ℝ (range v) = ⊤) (hw : AffineIndependent ℝ w)
    (hw' : affineSpan ℝ (range w) = ⊤)
    (hd : ∀ i j, dist (v i) (v j) = dist (w i) (w j)) :
    ∃ A : Space ≃ᵃⁱ[ℝ] Space, ∀ i, A (v i) = w i := by
  let bv : AffineBasis (Fin 4) ℝ Space := ⟨v, hv, hv'⟩
  let bw : AffineBasis (Fin 4) ℝ Space := ⟨w, hw, hw'⟩
  let Bv := bv.basisOf 0
  let Bw := bw.basisOf 0
  have hBv : ∀ k, Bv k = v k - v 0 := fun k => by
    simp only [Bv, bv.basisOf_apply, vsub_eq_sub]; rfl
  have hBw : ∀ k, Bw k = w k - w 0 := fun k => by
    simp only [Bw, bw.basisOf_apply, vsub_eq_sub]; rfl
  let T : Space ≃ₗ[ℝ] Space := Bv.equiv Bw (Equiv.refl _)
  have hT : ∀ k, T (Bv k) = Bw k := fun k => by simp [T]
  have hB : (innerₗ Space).compl₁₂ (T : Space →ₗ[ℝ] Space) (T : Space →ₗ[ℝ] Space)
      = innerₗ Space := by
    refine LinearMap.ext_basis Bv Bv fun a c => ?_
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hT]
    change inner ℝ (Bw a) (Bw c) = inner ℝ (Bv a) (Bv c)
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      hBv, hBv, hBw, hBw]
    have e1 : (v a - v 0) - (v c - v 0) = v a - v c := by abel
    have e2 : (w a - w 0) - (w c - w 0) = w a - w c := by abel
    rw [e1, e2]
    simp only [← dist_eq_norm, hd]
  have hinner : ∀ x y, inner ℝ (T x) (T y) = inner ℝ x y := fun x y => by
    simpa using LinearMap.congr_fun₂ hB x y
  let Ti : Space ≃ₗᵢ[ℝ] Space := T.isometryOfInner hinner
  let A : Space ≃ᵃⁱ[ℝ] Space := (AffineIsometryEquiv.constVAdd ℝ Space (-v 0)).trans
    (Ti.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Space (w 0)))
  refine ⟨A, fun i => ?_⟩
  simp only [A, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_constVAdd, vadd_eq_add,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, Ti, LinearEquiv.coe_isometryOfInner]
  by_cases hi : i = 0
  · subst hi; simp
  · have := hT ⟨i, hi⟩
    rw [hBv, hBw] at this
    rw [neg_add_eq_sub, this]
    abel

end OMA.Sol466455

open OMA.Sol466455 in
theorem OMA.solution : OMA.R_mo_466455_R1.H1 := by
  intro n v w hn hv hw hedge hdist hang
  have h4 := n_eq v hv hn
  subst h4
  have hd : ∀ i j, dist (v i) (v j) = dist (w i) (w j) := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · exact hdist i j (edge_all v hv i j h)
  obtain ⟨A, hA⟩ := congr4 v w (aff_ind v hv) (span_top v hv) (aff_ind w hw) (span_top w hw) hd
  refine ⟨A.toIsometryEquiv, ?_⟩
  have : (A.toIsometryEquiv : Space → Space) = A.toAffineEquiv.toAffineMap := rfl
  rw [this, AffineMap.image_convexHull, ← Set.range_comp]
  congr 2
  funext i
  exact hA i
