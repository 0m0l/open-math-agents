import OMAStatements.S_mo_314403
import Mathlib

namespace OMA.P314403

noncomputable def d (n : ℕ) (c : ℝ) : Fin (n + 1) → ℝ :=
  fun i => if i = Fin.last n then -c ^ 2 else 1

noncomputable def B (n : ℕ) (c : ℝ) : LinearMap.BilinForm ℝ (Fin (n + 1) → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal (d n c))

theorem B_apply (n : ℕ) (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    B n c x y = ∑ i, d n c i * x i * y i := by
  rw [B, Matrix.toBilin'_apply', dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

theorem B_symm (n : ℕ) (c : ℝ) (x y : Fin (n + 1) → ℝ) : B n c x y = B n c y x := by
  rw [B_apply, B_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Q_eq (n : ℕ) (c : ℝ) (v : Fin (n + 1) → ℝ) : OMA.S_mo_314403.Q n c v = B n c v v := by
  rw [B_apply, Fin.sum_univ_castSucc, OMA.S_mo_314403.Q]
  simp only [d, Fin.castSucc_ne_last, if_false, if_true]
  have : ∀ i : Fin n, (1 : ℝ) * v (Fin.castSucc i) * v (Fin.castSucc i) = v (Fin.castSucc i) ^ 2 := by
    intro i; ring
  simp only [this]
  ring

theorem polar (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    2 * B n c u v = OMA.S_mo_314403.Q n c u + OMA.S_mo_314403.Q n c v -
      OMA.S_mo_314403.Q n c (u - v) := by
  rw [Q_eq, Q_eq, Q_eq]
  simp only [map_sub, LinearMap.sub_apply]
  rw [B_symm n c v u]
  ring

theorem d_ne (n : ℕ) (c : ℝ) (hc : 0 < c) (i : Fin (n + 1)) : d n c i ≠ 0 := by
  unfold d
  split_ifs
  · have : 0 < c ^ 2 := by positivity
    linarith
  · exact one_ne_zero

theorem B_single (n : ℕ) (c : ℝ) (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    B n c w (Pi.single i 1) = d n c i * w i := by
  rw [B_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

end OMA.P314403

open OMA.P314403 in
theorem OMA.solution : type_of% @OMA.S_mo_314403.main := by
  intro n c hc φ hφ
  -- step 1: φ preserves Q of differences
  have hQ : ∀ x y, OMA.S_mo_314403.Q n c (φ x - φ y) = OMA.S_mo_314403.Q n c (x - y) := by
    intro x y
    have h := hφ x y
    simp only [OMA.S_mo_314403.I] at h
    have h2 := congrArg (fun z : ℂ => z ^ 2) h
    rw [one_div, Complex.cpow_ofNat_inv_pow, Complex.cpow_ofNat_inv_pow] at h2
    exact_mod_cast h2
  set ψ0 : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => φ x - φ 0 with hψ0
  have hQ0 : ∀ x, OMA.S_mo_314403.Q n c (ψ0 x) = OMA.S_mo_314403.Q n c x := by
    intro x
    have := hQ x 0
    simpa [hψ0] using this
  have hB : ∀ x y, B n c (ψ0 x) (ψ0 y) = B n c x y := by
    intro x y
    have h1 := polar n c (ψ0 x) (ψ0 y)
    have h2 := polar n c x y
    have h3 : ψ0 x - ψ0 y = φ x - φ y := by simp [hψ0]
    rw [h3, hQ x y, hQ0 x, hQ0 y] at h1
    linarith
  -- the images of the standard basis are independent, hence span
  let f : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun k => ψ0 (Pi.single k 1)
  have hind : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h := congrArg (fun w => B n c w (f j)) hg
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero,
      LinearMap.zero_apply, smul_eq_mul] at h
    have h' : ∀ k, B n c (f k) (f j) = if k = j then d n c j else 0 := by
      intro k
      simp only [f]
      rw [hB, B_single]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    simp only [h', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rcases mul_eq_zero.1 h with h0 | h0
    · exact h0
    · exact absurd h0 (d_ne n c hc j)
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ :=
    hind.span_eq_top_of_card_eq_finrank (by simp)
  have hzero : ∀ w : Fin (n + 1) → ℝ, (∀ k, B n c w (f k) = 0) → w = 0 := by
    intro w hw
    have hext : B n c w = 0 := LinearMap.ext_on_range hspan (fun k => by simpa using hw k)
    funext i
    have := congrArg (fun L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ => L (Pi.single i 1)) hext
    simp only [B_single, LinearMap.zero_apply] at this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (d_ne n c hc i)
    · simpa using h0
  have hadd : ∀ x y, ψ0 (x + y) = ψ0 x + ψ0 y := by
    intro x y
    have := hzero (ψ0 (x + y) - ψ0 x - ψ0 y) (fun k => by
      simp only [map_sub, LinearMap.sub_apply, f, hB, map_add, LinearMap.add_apply]
      ring)
    rw [sub_sub, sub_eq_zero] at this
    exact this
  have hsmul : ∀ (r : ℝ) x, ψ0 (r • x) = r • ψ0 x := by
    intro r x
    have := hzero (ψ0 (r • x) - r • ψ0 x) (fun k => by
      simp only [map_sub, LinearMap.sub_apply, f, hB, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    rw [sub_eq_zero] at this
    exact this
  let ψ : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := ψ0, map_add' := hadd, map_smul' := hsmul }
  refine ⟨φ 0, ψ, ?_, ?_, ?_⟩
  · intro x
    show φ x = ψ0 x + φ 0
    simp [hψ0]
  · intro v
    exact hQ0 v
  · intro a' ψ' h'
    have ha : a' = φ 0 := by
      have := h' 0
      rw [map_zero, zero_add] at this
      exact this.symm
    refine ⟨ha, ?_⟩
    apply LinearMap.ext
    intro x
    show ψ' x = ψ0 x
    show ψ' x = φ x - φ 0
    rw [h' x, ← ha, add_sub_cancel_right]
