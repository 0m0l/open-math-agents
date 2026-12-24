import OMAStatements.S_mo_59193
import Mathlib

namespace OMA_H_O
open UpperHalfPlane hiding I
open Complex CongruenceSubgroup OMA.S_mo_59193
open scoped Manifold ModularForm MatrixGroups

lemma mat (N m : ℕ) [NeZero m] (γ : SL(2, ℤ)) (h : γ ∈ Gamma0 (Nat.lcm N (m * m))) (u v : ZMod m)
    (hv : v = u * ((γ 1 1 : ℤ) : ZMod m) ^ 2) :
    ∃ γ' : SL(2, ℤ), γ' ∈ Gamma0 N ∧
      (γ ∈ Gamma0 (Nat.lcm (N * m) (m * m)) → (γ' 1 1 : ZMod N) = (γ 1 1 : ZMod N)) ∧
      shiftGL m u.val * Matrix.SpecialLinearGroup.mapGL ℝ γ =
        Matrix.SpecialLinearGroup.mapGL ℝ γ' * shiftGL m v.val := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have hN : (N : ℤ) ∣ γ 1 0 := (Int.natCast_dvd_natCast.2 (Nat.dvd_lcm_left N (m*m))).trans h
  have hM : ((m * m : ℕ) : ℤ) ∣ γ 1 0 := (Int.natCast_dvd_natCast.2 (Nat.dvd_lcm_right N (m*m))).trans h
  obtain ⟨c', hc⟩ := hM
  push_cast at hc
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  have hV : (m : ℤ) ∣ (v.val : ℤ) - (u.val : ℤ) * (γ 1 1) ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hv, sub_self]
  obtain ⟨t, ht⟩ := hV
  generalize (v.val) = V at *
  generalize (u.val) = U at *
  let q : ℤ := -(U * γ 1 1 * γ 0 1 * m * c') - t * γ 0 0 - U * V * c'
  have hq : (U : ℤ) * γ 1 1 - V * γ 0 0 - U * V * m * c' = q * m := by
    simp only [q]
    rw [hc] at hdet
    linear_combination (-(γ 0 0)) * ht - (U : ℤ) * γ 1 1 * hdet
  obtain ⟨g, g00, g01, g10, g11⟩ : ∃ g : SL(2, ℤ), g 0 0 = γ 0 0 + U * m * c' ∧ g 0 1 = γ 0 1 + q ∧
      g 1 0 = γ 1 0 ∧ g 1 1 = γ 1 1 - V * m * c' := by
    refine ⟨⟨!![γ 0 0 + U * m * c', γ 0 1 + q; γ 1 0, γ 1 1 - V * m * c'], ?_⟩, rfl, rfl, rfl, rfl⟩
    rw [Matrix.det_fin_two_of]
    rw [hc] at hdet ⊢
    linear_combination hdet + m * c' * hq
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, g10]
    exact hN
  · intro h2
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    have h3 : ((N * m : ℕ) : ℤ) ∣ γ 1 0 :=
      (Int.natCast_dvd_natCast.2 (Nat.dvd_lcm_left (N*m) (m*m))).trans h2
    obtain ⟨s, hs⟩ := h3
    have h4 : (m : ℤ) * c' = N * s := by
      apply mul_left_cancel₀ hm
      push_cast at hs
      linear_combination hs - hc
    have h5 : γ 1 1 - V * m * c' = γ 1 1 - N * (V * s) := by linear_combination (-(V:ℤ)) * h4
    rw [g11, h5]; push_cast; simp
  · have hcR : ((γ 1 0 : ℤ) : ℝ) = m * m * c' := by exact_mod_cast hc
    have hqR : (U : ℝ) * (γ 1 1 : ℤ) - V * (γ 0 0 : ℤ) - U * V * m * c' = q * m := by exact_mod_cast hq
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shiftGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.mkOfDetNeZero, hcR, g00, g01, g10, g11]
    · field_simp
    · field_simp
      linear_combination hqR
    · field_simp
      ring

lemma unitd (m : ℕ) (γ : SL(2, ℤ)) (h : ((γ 1 0 : ℤ) : ZMod m) = 0) :
    IsUnit ((γ 1 1 : ℤ) : ZMod m) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  have := congrArg (Int.cast : ℤ → ZMod m) hdet
  push_cast at this
  rw [h, mul_zero, sub_zero] at this
  exact IsUnit.of_mul_eq_one_right _ this

lemma trans (m : ℕ) [NeZero m] (k : ℤ) (χ : DirichletCharacter ℂ m) (f : ℍ → ℂ) (γ : SL(2, ℤ))
    (hd : IsUnit ((γ 1 1 : ℤ) : ZMod m)) (c : ℂ)
    (H : ∀ u : ZMod m, ∃ γ' : SL(2, ℤ), f ∣[k] γ' = c • f ∧
      shiftGL m u.val * Matrix.SpecialLinearGroup.mapGL ℝ γ =
        Matrix.SpecialLinearGroup.mapGL ℝ γ' * shiftGL m (u * ((γ 1 1 : ℤ) : ZMod m) ^ 2).val) :
    twistOp k m χ f ∣[k] γ = (c * (χ ((γ 1 1 : ℤ) : ZMod m)) ^ 2) • twistOp k m χ f := by
  have key : ∀ u : ZMod m, (f ∣[k] shiftGL m u.val) ∣[k] γ =
      c • (f ∣[k] shiftGL m (u * ((γ 1 1 : ℤ) : ZMod m) ^ 2).val) := by
    intro u
    obtain ⟨γ', h1, h2⟩ := H u
    have e : (f ∣[k] shiftGL m u.val) ∣[k] γ =
      (f ∣[k] shiftGL m u.val) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ γ) := rfl
    have e' : f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ γ') = c • f := h1
    rw [e, ← SlashAction.slash_mul, h2, SlashAction.slash_mul, e', ModularForm.smul_slash]
    congr 1
    simp [σ, shiftGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hx : χ⁻¹ ((γ 1 1 : ℤ) : ZMod m) * χ ((γ 1 1 : ℤ) : ZMod m) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hd]
  unfold twistOp
  rw [ModularForm.SL_smul_slash, SlashAction.sum_slash, smul_comm (c * _)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (hd.unit ^ 2).mulRight _ _ fun u => ?_
  have : (hd.unit ^ 2).mulRight u = u * ((γ 1 1 : ℤ) : ZMod m) ^ 2 := by simp
  rw [this, ModularForm.SL_smul_slash, key, smul_smul, smul_smul, map_mul, map_pow]
  congr 1
  linear_combination (-(χ⁻¹ u * c) * (χ⁻¹ ((γ 1 1 : ℤ) : ZMod m) * χ ((γ 1 1 : ℤ) : ZMod m) + 1)) * hx

lemma prim (m : ℕ) (χ : DirichletCharacter ℂ m) (h : χ.IsPrimitive) : (χ⁻¹).IsPrimitive := by
  have : ∀ ψ : DirichletCharacter ℂ m, ∀ d, ψ.FactorsThrough d → (ψ⁻¹).FactorsThrough d := by
    rintro ψ d ⟨h, x, hx⟩
    exact ⟨h, x⁻¹, by rw [map_inv, ← hx]⟩
  have e : (χ⁻¹).conductorSet = χ.conductorSet := by
    ext d
    exact ⟨fun h => by have h' := this _ d h; rwa [inv_inv] at h', fun h => this _ d h⟩
  unfold DirichletCharacter.IsPrimitive DirichletCharacter.conductor at *
  rw [e]; exact h

lemma shift (m : ℕ) (k : ℤ) (f : ℍ → ℂ) (u : ℕ) (τ : ℍ) :
    (f ∣[k] shiftGL m u) τ = f (shiftGL m u • τ) ∧
      ((shiftGL m u • τ : ℍ) : ℂ) = τ + u / m := by
  have hd : (shiftGL m u).det.val = 1 := by
    simp [shiftGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  constructor
  · rw [ModularForm.slash_apply, hd]
    simp [σ, hd, denom, shiftGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  · rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [hd]; exact one_pos)]
    simp [num, denom, shiftGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]

lemma four (m : ℕ) [NeZero m] (k : ℤ) (χ : DirichletCharacter ℂ m)
      (hp : χ.IsPrimitive)
      (hg : gaussSum χ⁻¹ (ZMod.stdAddChar (N := m)) ≠ 0)
      (f : ℍ → ℂ) (a : ℕ → ℂ) (τ : ℍ)
      (H : ∀ z : ℍ, Summable (fun n : ℕ ↦ ‖a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z : ℂ))‖) ∧
        f z = ∑' n : ℕ, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z : ℂ))) :
      twistOp k m χ f τ =
        ∑' n : ℕ, (χ n * a n) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)) := by
  have h1 : ∀ u : ZMod m, HasSum (fun n : ℕ => χ⁻¹ u * (a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)) * ZMod.stdAddChar ((n : ZMod m) * u)))
      (χ⁻¹ u * (f ∣[k] shiftGL m u.val) τ) := by
    intro u
    apply HasSum.mul_left
    obtain ⟨e1, e2⟩ := shift m k f u.val τ
    rw [e1, (H _).2]
    have := (H (shiftGL m u.val • τ)).1.of_norm.hasSum
    refine Eq.mp (congrArg (fun F : ℕ → ℂ => HasSum F (∑' n : ℕ, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((shiftGL m u.val • τ : ℍ) : ℂ)))) (funext fun n => ?_)) this
    symm
    rw [e2, mul_assoc]
    congr 1
    have : (n : ZMod m) * u = ((n * u.val : ℤ) : ZMod m) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have h2 := (hasSum_sum (s := Finset.univ) fun u _ => h1 u).mul_left
    (gaussSum χ⁻¹ (ZMod.stdAddChar (N := m)))⁻¹
  have h3 : twistOp k m χ f τ = (gaussSum χ⁻¹ (ZMod.stdAddChar (N := m)))⁻¹ *
      ∑ u : ZMod m, χ⁻¹ u * (f ∣[k] shiftGL m u.val) τ := by
    simp [twistOp, Finset.sum_apply]
  rw [h3, ← h2.tsum_eq]
  congr 1
  ext n
  have h4 := gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := m)) (prim m χ hp) (n : ZMod m)
  rw [inv_inv] at h4
  have h5 : ∑ u : ZMod m, χ⁻¹ u * (a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)) * ZMod.stdAddChar ((n : ZMod m) * u)) = (a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))) * (χ n * gaussSum χ⁻¹ (ZMod.stdAddChar (N := m))) := by
    rw [← h4, gaussSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [AddChar.mulShift_apply]; ring
  rw [h5]
  field_simp

end OMA_H_O

open UpperHalfPlane hiding I
open Complex CongruenceSubgroup OMA.S_mo_59193 OMA_H_O
open scoped Manifold ModularForm MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_59193.main := by
  have low : ∀ (K m : ℕ) (γ : SL(2, ℤ)), γ ∈ Gamma0 (Nat.lcm K (m * m)) →
      IsUnit ((γ 1 1 : ℤ) : ZMod m) := by
    intro K m γ h
    apply unitd
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (Int.natCast_dvd_natCast.2 ((Dvd.intro _ rfl).trans (Nat.dvd_lcm_right K (m*m)))).trans h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N m _ γ h u v
    exact mat N m γ h u v rfl
  · intro N m _ k ε χ f hf hε
    refine ⟨?_, ?_, ?_⟩
    · unfold twistOp
      apply MDifferentiable.const_smul
      have : ∀ s : Finset (ZMod m), MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
          (∑ u ∈ s, χ⁻¹ u • (f ∣[k] shiftGL m u.val)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          exact mdifferentiable_const (c := (0:ℂ))
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact ((hf.slash k _).const_smul _).add ih
      exact this _
    · intro h1 γ h
      have := trans m k χ f γ (low N m γ h) 1 (fun u => by
        obtain ⟨γ', a, -, c⟩ := mat N m γ h u _ rfl
        refine ⟨γ', ?_, c⟩
        rw [hε γ' a, h1, MulChar.one_apply (unitd N γ' a)])
      rwa [one_mul] at this
    · intro γ h
      have h' : γ ∈ Gamma0 (Nat.lcm N (m * m)) := by
        rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
        exact (Int.natCast_dvd_natCast.2 (Nat.lcm_dvd ((Dvd.intro _ rfl).trans (Nat.dvd_lcm_left (N*m) (m*m))) (Nat.dvd_lcm_right (N*m) (m*m)))).trans h
      exact trans m k χ f γ (low _ m γ h) _ (fun u => by
        obtain ⟨γ', a, b, c⟩ := mat N m γ h' u _ rfl
        refine ⟨γ', ?_, c⟩
        rw [hε γ' a, b h])
  · intro m _ k χ hp hg f a τ H
    exact four m k χ hp hg f a τ H
  · intro m _ χ a n
    split_ifs with h
    · rw [← mul_assoc, ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply h, one_mul]
    · rw [MulChar.map_nonunit _ h, zero_mul]
  · refine ⟨by decide, ?_⟩
    intro _
    refine ⟨fun n hn => legendreSym.sq_one 5 (by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
