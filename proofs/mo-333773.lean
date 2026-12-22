import OMAStatements.S_mo_333773

open OMA.S_mo_333773
open Matrix Polynomial

namespace OMA.P_mo_333773

lemma root_exists [Fact (Nat.Prime 5)] : ∃ z : ℤ_[5], z^2 - 5*z + 1 = 0 := by
  let F : Polynomial ℤ := X^2 - C 5 * X + 1
  have hf : F.aeval (2 : ℤ_[5]) = -5 := by norm_num [F, map_ofNat]
  have hd : F.derivative.aeval (2 : ℤ_[5]) = -1 := by norm_num [F, map_ofNat, derivative_sub, derivative_add, derivative_mul, derivative_pow]
  have h : ‖F.aeval (2 : ℤ_[5])‖ < ‖F.derivative.aeval (2 : ℤ_[5])‖^2 := by
    rw [hf, hd, norm_neg, norm_neg, norm_one, one_pow]
    rw [show (5 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) by norm_num, PadicInt.norm_p]
    norm_num
  obtain ⟨z, hz, _⟩ := hensels_lemma h
  exact ⟨z, by simpa [F, map_ofNat] using hz⟩

def A : Matrix (Fin 2) (Fin 2) ℤ := !![1,1;3,4]

lemma pow_nonneg (k : ℕ) : 1 ≤ (A^k) 0 0 ∧ 0 ≤ (A^k) 1 0 := by
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A] at ih ⊢
    constructor <;> linarith [ih.1, ih.2]

lemma pow_strict : StrictMono (fun k : ℕ => (A^k) 1 0) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := pow_nonneg k
  rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
  simp [A] at h ⊢
  linarith [h.1, h.2]

end OMA.P_mo_333773

open OMA.P_mo_333773

set_option maxHeartbeats 3000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333773.main) := by
  classical
  intro h
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨z, hz⟩ := root_exists
  let w : ℤ_[5] := 5-z
  have hzw : z*w = 1 := by dsimp [w]; linear_combination -hz
  let x : ℚ_[5] := z
  let y : ℚ_[5] := w
  have hc : ((5 : ℤ_[5]) : ℚ_[5]) = 5 := by
    change (((5 : ℕ) : ℤ_[5]) : ℚ_[5]) = 5
    rw [PadicInt.coe_natCast]
    norm_num
  have hy : y = 5-x := by simp [x,y,w,hc]
  have hx : x^2-5*x+1 = 0 := by
    have hh := congrArg (fun t : ℤ_[5] => (t : ℚ_[5])) hz
    simpa [x,hc] using hh
  have hxy : x*y = 1 := by
    have hh := congrArg (fun t : ℤ_[5] => (t : ℚ_[5])) hzw
    simpa [x,y] using hh
  have hne : y-x ≠ 0 := by
    intro hh
    have he : y = x := sub_eq_zero.mp hh
    have ht : 2*x = 5 := by linear_combination hy - he
    have : (21 : ℚ_[5]) = 0 := by linear_combination -4*hx + (2*x-5)*ht
    norm_num at this
  let B : Matrix (Fin 2) (Fin 2) ℚ_[5] := !![1,1;x-1,y-1]
  have hb : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    simpa [B, Matrix.det_fin_two] using hne
  let v := (Pi.basisFun ℚ_[5] (Fin 2)).map (Matrix.toLinearEquiv (Pi.basisFun ℚ_[5] (Fin 2)) B hb)
  have hv (i j : Fin 2) : v i j = B j i := by
    simp [v, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
  let G : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨A, by norm_num [A, Matrix.det_fin_two]⟩
  let g := Matrix.SpecialLinearGroup.map (Int.castRingHom (Localization.Away (5 : ℤ))) G
  let M := Matrix.SpecialLinearGroup.map (awayToPadic 5) g
  have hcast (a : ℤ) : awayToPadic 5 (a : Localization.Away (5 : ℤ)) = (a : ℚ_[5]) := by
    simp
  have hm : M.1 = A.map (Int.castRingHom ℚ_[5]) := by
    ext i j
    change awayToPadic 5 ((A i j : ℤ) : Localization.Away (5 : ℤ)) = (A i j : ℚ_[5])
    exact hcast _
  let d : Fin 2 → ℤ_[5] := ![z,w]
  let e : Fin 2 → ℤ_[5] := ![w,z]
  have hde (i : Fin 2) : d i * e i = 1 := by fin_cases i <;> simp [d,e,hzw,mul_comm]
  have heig (i : Fin 2) : Matrix.toLin' M.1 (v i) = d i • v i := by
    ext j
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Pi.smul_apply, Algebra.smul_def, PadicInt.algebraMap_apply, hv, hm]
    have hyroot : y^2-5*y+1=0 := by linear_combination hx + (y-x)*hy
    fin_cases i <;> fin_cases j <;>
      simp [A,B,d, show (z : ℚ_[5]) = x from rfl, show (w : ℚ_[5]) = y from rfl] <;>
      first | (ring; done) | (linear_combination -hx; done) | linear_combination -hyroot
  have hp (k : ℕ) (i : Fin 2) : Matrix.toLin' (M.1^k) (v i) = (d i)^k • v i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.toLin'_mul, LinearMap.comp_apply, ih, ← LinearMap.restrictScalars_apply ℤ_[5], map_smul, LinearMap.restrictScalars_apply, heig, smul_smul, pow_succ, mul_comm]
  have hall (k : ℕ) : g^k ∈ apartmentStabilizer 5 2 v := by
    intro a
    refine ⟨1, ?_⟩
    simp only [Units.val_one, one_smul]
    have hid : (LinearMap.id : (Fin 2 → ℚ_[5]) →ₗ[ℚ_[5]] (Fin 2 → ℚ_[5])).restrictScalars ℤ_[5] = LinearMap.id := by ext; rfl
    rw [hid, Submodule.map_id]
    rw [map_pow, Matrix.SpecialLinearGroup.coe_pow]
    change (apartmentLattice v a).map ((Matrix.toLin' (M.1^k)).restrictScalars ℤ_[5]) = _
    let L := apartmentLattice v a
    let f := (Matrix.toLin' (M.1^k)).restrictScalars ℤ_[5]
    let u : Fin 2 → (Fin 2 → ℚ_[5]) := fun i => ((5 : ℕ) : ℚ_[5])^(a i) • v i
    have hl : L = Submodule.span ℤ_[5] (Set.range u) := rfl
    have hu (i : Fin 2) : u i ∈ L := by rw [hl]; exact Submodule.subset_span ⟨i,rfl⟩
    have hh (i : Fin 2) : f (u i) = (d i)^k • u i := by
      change Matrix.toLin' (M.1^k) _ = _
      dsimp only [u]
      rw [map_smul, hp, smul_comm]
    change L.map f = L
    apply le_antisymm
    · rw [hl, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hh]
      exact L.smul_mem _ (hu i)
    · rw [hl]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine ⟨(e i)^k • u i, L.smul_mem _ (hu i), ?_⟩
      rw [map_smul, hh, smul_smul, ← mul_pow, mul_comm (e i) (d i), hde, one_pow, one_smul]
  have hinj : Function.Injective (fun k : ℕ => g^k) := by
    intro k l he
    have h' := congrArg (fun t => (Matrix.SpecialLinearGroup.map (awayToPadic 5) t).1) he
    simp only [map_pow, Matrix.SpecialLinearGroup.coe_pow] at h'
    change M.1^k = M.1^l at h'
    rw [hm] at h'
    change ((Int.castRingHom ℚ_[5]).mapMatrix A)^k = ((Int.castRingHom ℚ_[5]).mapMatrix A)^l at h'
    rw [← map_pow, ← map_pow] at h' 
    apply pow_strict.injective
    exact Int.cast_injective (α := ℚ_[5]) (congrArg (fun T : Matrix (Fin 2) (Fin 2) ℚ_[5] => T 1 0) h')
  have hf := h 5 2 (by decide) v
  exact (Set.infinite_range_of_injective hinj) (hf.subset (Set.range_subset_iff.mpr hall))
