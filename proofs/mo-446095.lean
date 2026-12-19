import OMAStatements.S_mo_446095

open OMA.S_mo_446095
open Polynomial

namespace OMA.P_mo_446095

abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

lemma nilF {d : ℕ} (H F : M d) (hf : H * F - F * H = (-2 : ℂ) • F) :
    ∃ n : ℕ, F ^ n = 0 := by
  by_contra! hn
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℂ) (fun n : ℕ => F ^ n)
  apply Module.End.eigenvectors_linearIndependent' (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)
    (fun n : ℕ => (-2 : ℂ) * n)
  · intro a b h
    have : (a : ℂ) = b := by linear_combination (-1/2 : ℂ) * h
    exact_mod_cast this
  · intro n
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hn n⟩
    change H * F ^ n - F ^ n * H = ((-2 : ℂ) * n) • F ^ n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      calc
        H * (F ^ n * F) - F ^ n * F * H =
            (H * F ^ n - F ^ n * H) * F + F ^ n * (H * F - F * H) := by noncomm_ring
        _ = _ := by rw [ih, hf]; simp only [smul_mul_assoc, mul_smul_comm, ← add_smul]; congr 1; ring

lemma commuteEF {d : ℕ} (E F H : M d)
    (hf : H * F - F * H = (-2 : ℂ) • F) (he : E * F - F * E = H) (r : ℕ) :
    E * F ^ (r+1) = F ^ (r+1) * E + (r+1 : ℂ) • (F ^ r * (H - (r : ℂ) • 1)) := by
  have he' : E * F = F * E + H := by rw [← he]; abel
  have hf' : H * F = F * H + (-2 : ℂ) • F := by rw [← hf]; abel
  induction r with
  | zero => simpa using he'
  | succ r ih =>
    rw [pow_succ F (r+1), ← mul_assoc E, ih, add_mul, mul_assoc (F ^ (r+1)), he',
      mul_add]
    simp only [Nat.cast_succ, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [mul_assoc (F ^ r) H F, hf', mul_add, mul_smul_comm]
    simp only [← mul_assoc, ← pow_succ F r, smul_add, smul_sub, smul_smul]
    module

lemma shift {d : ℕ} (E H : M d) (he : H * E - E * H = (2 : ℂ) • E)
    (p : ℂ[X]) : E * aeval H p = aeval (H - (2 : ℂ) • 1) p * E := by
  have hh : E * H = (H - (2 : ℂ) • 1) * E := by
    rw [sub_mul, smul_mul_assoc, one_mul, ← he]; abel
  have hp (n : ℕ) : E * H ^ n = (H - (2 : ℂ) • 1) ^ n * E := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc E, ih, mul_assoc, hh, ← mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, add_mul, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, hp]

set_option maxHeartbeats 1000000 in
lemma impossible {d : ℕ} (E F H : M d) (L : M d →ₗ[ℂ] ℂ)
    (he : H * E - E * H = (2 : ℂ) • E)
    (hf : H * F - F * H = (-2 : ℂ) • F)
    (hef : E * F - F * E = H) (b c : ℕ)
    (hbc : (b = 1 ∧ c = 0) ∨ (b = 0 ∧ c = 1))
    (hL : ∀ r s t : ℕ, L (F ^ r * H ^ s * E ^ t) = if r = b ∧ s = c ∧ t = 0 then 1 else 0) : False := by
  have hp (r t : ℕ) (p : ℂ[X]) :
      L (F ^ r * aeval H p * E ^ t) = if r = b ∧ t = 0 then p.coeff c else 0 := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, mul_add, add_mul, ihp, ihq, coeff_add]
      split <;> simp_all
    | monomial n a =>
      simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc,
        map_smul, hL, coeff_monomial, smul_eq_mul]
      split_ifs <;> simp_all
  have step (n r t : ℕ) (p : ℂ[X]) :
      L (E ^ (n+1) * F ^ (r+1) * aeval H p * E ^ t) =
        L (E ^ n * F ^ (r+1) * aeval H (p.comp (X - C 2)) * E ^ (t+1)) +
        (r+1 : ℂ) * L (E ^ n * F ^ r * aeval H ((X - C (r : ℂ)) * p) * E ^ t) := by
    rw [pow_succ, mul_assoc (E ^ n), commuteEF E F H hf hef]
    simp only [mul_add, add_mul, map_add, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul,
      map_mul, map_sub, aeval_X, aeval_C, ← Algebra.smul_def, aeval_comp]
    rw [mul_assoc (E ^ n), mul_assoc (F ^ (r+1)), shift E H he]
    simp only [mul_assoc, ← pow_succ', Algebra.algebraMap_eq_smul_one]
  have hz (n r t : ℕ) (p : ℂ[X]) (ht : 0 < t) :
      L (E ^ n * F ^ r * aeval H p * E ^ t) = 0 := by
    induction n generalizing r t p with
    | zero => simp [hp, Nat.ne_of_gt ht]
    | succ n ih =>
      cases r with
      | zero =>
        simp only [pow_zero, mul_one, pow_succ E n] 
        rw [mul_assoc (E ^ n), shift E H he]
        have h := ih 0 (t+1) (p.comp (X - C 2)) (by omega)
        simpa [aeval_comp, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, mul_assoc, pow_succ'] using h
      | succ r =>
        rw [step, ih _ _ _ (by omega), ih _ _ _ ht]
        simp
  have hn (n : ℕ) (p : ℂ[X]) (h0 : p.coeff 0 ≠ 0) :
      L (E ^ (n+1) * F ^ (n+b+1) * aeval H p) ≠ 0 := by
    induction n generalizing p with
    | zero =>
      have hs := step 0 b 0 p
      simp only [pow_zero, one_mul, mul_one, zero_add] at hs
      simp only [zero_add]
      rw [hs]
      have hz' := hz 0 (b+1) 1 (p.comp (X - C 2)) (by omega)
      simp only [pow_zero, one_mul] at hz'
      have hp' := hp b 0 ((X - C (b : ℂ)) * p)
      simp only [pow_zero, mul_one, eq_self_iff_true, and_self, if_true] at hp'
      rw [hz', zero_add, hp']
      rcases hbc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [Polynomial.mul_coeff_zero, h0]
      · simp [coeff_X_mul, h0]
    | succ n ih =>
      have hs := step (n+1) (n+b+1) 0 p
      simp only [pow_zero, mul_one, zero_add] at hs
      rw [show n+1+b+1 = n+b+1+1 by omega, hs]
      have hz' := hz (n+1) (n+b+1+1) 1 (p.comp (X - C 2)) (by omega)
      rw [hz', zero_add]
      apply mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero (n+b+1)))
      apply ih
      rw [Polynomial.mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_ne_zero]
      exact mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero (n+b))) h0
  obtain ⟨n, hnF⟩ := nilF H F hf
  have hh := hn n 1 (by simp)
  have hzero : F ^ (n+b+1) = 0 := by rw [show n+b+1 = n+(b+1) by omega, pow_add, hnF, zero_mul]
  simp [hzero] at hh

lemma transfer {r₀ s₀ t₀ : ℕ} (h : InFiniteDual (pbwCoordinate r₀ s₀ t₀)) :
    ∃ (d : ℕ) (E F H : M d) (L : M d →ₗ[ℂ] ℂ),
      H * E - E * H = (2 : ℂ) • E ∧ H * F - F * H = (-2 : ℂ) • F ∧
      E * F - F * E = H ∧
      ∀ r s t : ℕ, L (F ^ r * H ^ s * E ^ t) = if r = r₀ ∧ s = s₀ ∧ t = t₀ then 1 else 0 := by
  obtain ⟨d, ρ, B, hB⟩ := h 1
  let m : Square d Series →+* M d := (PowerSeries.constantCoeff (R := ℂ)).mapMatrix
  let L : M d →ₗ[ℂ] ℂ :=
    ∑ i, ∑ j, (PowerSeries.constantCoeff (B i j)) • Matrix.entryLinearMap ℂ ℂ i j
  refine ⟨d, m ρ.E, m ρ.F, m ρ.H, L, ?_, ?_, ?_, ?_⟩
  · have hh := congrArg m ρ.hE
    simpa only [map_sub, map_mul, two_smul, map_add] using hh
  · have hh := congrArg m ρ.hF
    simpa only [map_sub, map_mul, two_smul, map_add, map_neg, neg_smul] using hh
  · have hh := congrArg m ρ.eF
    rw [map_sub, map_mul, map_mul] at hh
    rw [hh]
    ext i j
    change PowerSeries.constantCoeff (quantumBracket ρ.H i j) = PowerSeries.constantCoeff (ρ.H i j)
    simp [quantumBracket, sinhDenominator, PowerSeries.constantCoeff_inv, PowerSeries.constantCoeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro r s t
    have hh := hB r s t 0 (by omega)
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, coefficient, map_sum, map_mul] at hh
    rw [← map_pow m, ← map_pow m, ← map_pow m, ← map_mul m, ← map_mul m]
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.entryLinearMap_apply, smul_eq_mul]
    change (∑ i, ∑ j, PowerSeries.constantCoeff (B i j) *
      PowerSeries.constantCoeff ((ρ.F ^ r * ρ.H ^ s * ρ.E ^ t) i j)) = _
    simpa only [pbwCoordinate, apply_ite, map_one, map_zero] using hh

end OMA.P_mo_446095

open OMA.P_mo_446095

theorem OMA.solution : type_of% @OMA.S_mo_446095.main := by
  constructor
  · intro h
    obtain ⟨d,E,F,H,L,he,hf,hef,hL⟩ := transfer h
    refine impossible F.transpose E.transpose H.transpose (L.comp (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap) ?_ ?_ ?_ 1 0 (Or.inl ⟨rfl,rfl⟩) ?_
    · have hh := congrArg Matrix.transpose hf
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul] at hh
      rw [← neg_sub, hh, ← neg_smul]
      norm_num
    · have hh := congrArg Matrix.transpose he
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul] at hh
      rw [← neg_sub, hh, ← neg_smul]
    · simpa [Matrix.transpose_sub, Matrix.transpose_mul] using congrArg Matrix.transpose hef
    · intro r s t
      simpa [Matrix.transpose_mul, Matrix.transpose_pow, mul_assoc, and_comm, and_left_comm, and_assoc] using hL t s r
  constructor
  · intro h
    obtain ⟨d,E,F,H,L,he,hf,hef,hL⟩ := transfer h
    exact impossible E F H L he hf hef 1 0 (Or.inl ⟨rfl,rfl⟩) hL
  · intro h
    obtain ⟨d,E,F,H,L,he,hf,hef,hL⟩ := transfer h
    exact impossible E F H L he hf hef 0 1 (Or.inr ⟨rfl,rfl⟩) hL
