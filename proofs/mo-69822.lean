import OMAStatements.S_mo_69822
import Mathlib

namespace OMA.Mo69822Helper

open OMA.S_mo_69822 Polynomial BigOperators ComplexConjugate

private theorem anti_zero (c x : ℂ) (h : x = -(c * conj c) * x) : x = 0 := by
  by_contra hx
  have he : (1 : ℂ) = -(c * conj c) := mul_right_cancel₀ hx (by simpa only [one_mul] using h)
  have hr := congrArg Complex.re he
  rw [Complex.mul_conj] at hr
  simp at hr
  linarith [Complex.normSq_nonneg c]

private theorem matrixPart :
    (∀ z : ℂ, mobius 1 z = z) ∧
    (∀ (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ),
        c ≠ 0 → mobius (c • A) z = mobius A z) ∧
    (∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ),
        B 1 0 * z + B 1 1 ≠ 0 → mobius (A * B) z = mobius A (mobius B z)) ∧
    (∀ (A : Units (Matrix (Fin 2) (Fin 2) ℂ)) (c : ℂ),
        A.1 ≠ c • (A.1.map (starRingEnd ℂ) * antipodalMat)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    simp [mobius]
  · intro c A z hc
    simp only [mobius, Matrix.smul_apply, smul_eq_mul]
    rw [mul_assoc, ← mul_add, mul_assoc, ← mul_add, mul_div_mul_left _ _ hc]
  · intro A B z hz
    simp only [mobius, Matrix.mul_apply, Fin.sum_univ_two]
    let n := B 0 0 * z + B 0 1
    let d := B 1 0 * z + B 1 1
    have H (i : Fin 2) : A i 0 * (n / d) + A i 1 =
        ((A i 0 * B 0 0 + A i 1 * B 1 0) * z +
          (A i 0 * B 0 1 + A i 1 * B 1 1)) / d := by
      have hd : d ≠ 0 := hz
      apply (eq_div_iff hd).2
      calc
        (A i 0 * (n / d) + A i 1) * d = A i 0 * n + A i 1 * d := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd]
        _ = _ := by dsimp [n, d]; ring
    rw [H 0, H 1, div_div_div_cancel_right₀ hz]
  · intro A c h
    have hx (i : Fin 2) : A.1 i 0 = c * conj (A.1 i 1) := by
      simpa [antipodalMat, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i 0) h
    have hy (i : Fin 2) : A.1 i 1 = -(c * conj (A.1 i 0)) := by
      simpa [antipodalMat, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i 1) h
    have h0 (i : Fin 2) : A.1 i 0 = 0 := by
      apply anti_zero c
      calc
        _ = c * conj (A.1 i 1) := hx i
        _ = _ := by rw [hy i]; simp [mul_assoc]
    have hA : A.1 = 0 := by
      ext i j
      fin_cases j <;> simp [h0, hy]
    exact Units.ne_zero A hA

private theorem bar_coeff (P : Polynomial ℂ) (k : ℕ) :
    (conjPoly P).coeff k = conj (P.coeff k) := by
  simp [conjPoly]

private theorem conjPoly_conjPoly (P : Polynomial ℂ) : conjPoly (conjPoly P) = P := by
  ext k
  simp [bar_coeff]

private theorem conj_ne_zero {z : ℂ} (h : z ≠ 0) : conj z ≠ 0 := by
  intro hz
  apply h
  simpa using congrArg (starRingEnd ℂ) hz

private theorem conjPoly_affineConj (a b : ℂ) (P : Polynomial ℂ) :
    conjPoly (affineConj a b P) = affineConj (conj a) (conj b) (conjPoly P) := by
  unfold conjPoly affineConj
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_comp, map_inv₀]

private theorem affineConj_comp (a b c d : ℂ) (ha : a ≠ 0) (P : Polynomial ℂ) :
    affineConj a b (affineConj c d P) = affineConj (a * c) (a * d + b) P := by
  unfold affineConj
  simp only [add_comp, mul_comp, C_comp]
  rw [comp_assoc]
  have h1 : (C c⁻¹ * (X - C d)).comp (C a⁻¹ * (X - C b)) =
      C (a * c)⁻¹ * (X - C (a * d + b)) := by
    simp only [mul_comp, sub_comp, C_comp, X_comp, map_add, map_mul, mul_inv_rev]
    have hinv : C a⁻¹ * C a = (1 : Polynomial ℂ) := by
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    calc
      C c⁻¹ * (C a⁻¹ * (X - C b) - C d)
        = C c⁻¹ * C a⁻¹ * (X - C b) - C c⁻¹ * (C a⁻¹ * C a) * C d := by
            rw [hinv]; ring
      _ = C c⁻¹ * C a⁻¹ * (X - (C a * C d + C b)) := by ring
  rw [h1]
  simp only [map_add, map_mul]
  ring

private theorem affineConj_cancel_right (r s : ℂ) (hr : r ≠ 0) (P : Polynomial ℂ) :
    (affineConj r s P).comp (C r * X + C s) = C r * P + C s := by
  unfold affineConj
  simp only [add_comp, mul_comp, C_comp]
  have h1 : C r⁻¹ * (C r * X + C s - C s) = X := by
    have hinv : C r⁻¹ * C r = (1 : Polynomial ℂ) := by
      rw [← map_mul, inv_mul_cancel₀ hr, map_one]
    rw [add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
  rw [comp_assoc]
  simp only [mul_comp, sub_comp, X_comp, C_comp, h1, comp_X]

private theorem linearPart (P : Polynomial ℂ) (a b : ℂ)
    (hdeg : P.natDegree = 1) (ha : a ≠ 0) (hconj : conjPoly P = affineConj a b P) :
    ∃ (α β : ℂ), α ≠ 0 ∧ ∀ k : ℕ, ((affineConj α β P).coeff k).im = 0 := by
  have hP : P = C (P.coeff 1) * X + C (P.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 2)]
  have haff (α β : ℂ) (hα : α ≠ 0) :
      affineConj α β P = C (P.coeff 1) * X + C (α * P.coeff 0 + β * (1 - P.coeff 1)) := by
    conv_lhs => rw [hP]
    unfold affineConj
    simp only [add_comp, mul_comp, C_comp, X_comp, map_add, map_mul, map_sub, map_one]
    have hinv : C α * C α⁻¹ = (1 : Polynomial ℂ) := by
      rw [← map_mul, mul_inv_cancel₀ hα, map_one]
    calc
      C α * (C (P.coeff 1) * (C α⁻¹ * (X - C β)) + C (P.coeff 0)) + C β
        = (C α * C α⁻¹) * C (P.coeff 1) * X +
            (C α * C (P.coeff 0) + C β - (C α * C α⁻¹) * C (P.coeff 1) * C β) := by ring
      _ = C (P.coeff 1) * X + (C α * C (P.coeff 0) + C β * (1 - C (P.coeff 1))) := by
          rw [hinv]; ring
  have hc1 : conj (P.coeff 1) = P.coeff 1 := by
    have h1 := congrArg (fun S : Polynomial ℂ => S.coeff 1) hconj
    change (conjPoly P).coeff 1 = (affineConj a b P).coeff 1 at h1
    rw [bar_coeff, haff a b ha] at h1
    simpa [coeff_one] using h1
  have hc1_im : (P.coeff 1).im = 0 := Complex.conj_eq_iff_im.mp hc1
  by_cases h1 : P.coeff 1 = 1
  · by_cases h0 : P.coeff 0 = 0
    · refine ⟨1, 0, one_ne_zero, ?_⟩
      intro k
      rw [haff 1 0 one_ne_zero]
      rcases k with _ | _ | k <;> simp [h0, hc1_im]
    · refine ⟨(P.coeff 0)⁻¹, 0, inv_ne_zero h0, ?_⟩
      intro k
      rw [haff (P.coeff 0)⁻¹ 0 (inv_ne_zero h0)]
      rcases k with _ | _ | k
      · simp [inv_mul_cancel₀ h0]
      · simp [hc1_im]
      · simp
  · have h1' : 1 - P.coeff 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    refine ⟨1, -(P.coeff 0) / (1 - P.coeff 1), one_ne_zero, ?_⟩
    intro k
    rw [haff 1 (-(P.coeff 0) / (1 - P.coeff 1)) one_ne_zero]
    have hz : 1 * P.coeff 0 + (-(P.coeff 0) / (1 - P.coeff 1)) * (1 - P.coeff 1) = 0 := by
      rw [div_mul_cancel₀ _ h1', one_mul, add_neg_cancel]
    rw [hz]
    rcases k with _ | _ | k <;> simp [hc1_im]

private theorem polyPart (P : Polynomial ℂ) (a b : ℂ)
    (hdeg : 1 ≤ P.natDegree) (ha : a ≠ 0) (hconj : conjPoly P = affineConj a b P) :
    ∃ (α β : ℂ), α ≠ 0 ∧ ∀ k : ℕ, ((affineConj α β P).coeff k).im = 0 := by
  by_cases hdeg1 : P.natDegree = 1
  · exact linearPart P a b hdeg1 ha hconj
  have hdeg2 : 2 ≤ P.natDegree := by omega
  let r : ℂ := conj a * a
  let s : ℂ := conj a * b + conj b
  have hr_ne : r ≠ 0 := mul_ne_zero (conj_ne_zero ha) ha
  have hP_fixed : P = affineConj r s P := by
    calc
      P = conjPoly (conjPoly P) := (conjPoly_conjPoly P).symm
      _ = conjPoly (affineConj a b P) := congrArg conjPoly hconj
      _ = affineConj (conj a) (conj b) (conjPoly P) := conjPoly_affineConj a b P
      _ = affineConj (conj a) (conj b) (affineConj a b P) := by rw [hconj]
      _ = affineConj r s P := affineConj_comp (conj a) (conj b) a b (conj_ne_zero ha) P
  have hcomp : P.comp (C r * X + C s) = C r * P + C s :=
    (congrArg (fun Q : Polynomial ℂ => Q.comp (C r * X + C s)) hP_fixed).trans
      (affineConj_cancel_right r s hr_ne P)
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg2
    omega
  have hr_one : r = 1 := by
    have hlin_deg : (C r * X + C s).natDegree = 1 :=
      natDegree_eq_of_degree_eq_some (degree_linear hr_ne)
    have hlin_lc : (C r * X + C s).leadingCoeff = r := by
      simp [leadingCoeff, hlin_deg]
    have hLHS : (P.comp (C r * X + C s)).leadingCoeff = P.leadingCoeff * r ^ P.natDegree := by
      rw [leadingCoeff_comp (by omega), hlin_lc]
    have hRHS_deg : (C s).natDegree < (C r * P).natDegree := by
      rw [natDegree_C, natDegree_C_mul hr_ne]
      omega
    have hRHS : (C r * P + C s).leadingCoeff = r * P.leadingCoeff := by
      rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hRHS_deg),
        leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hr_ne)]
    have hlc : P.leadingCoeff * r ^ P.natDegree = r * P.leadingCoeff := by
      rw [← hLHS, ← hRHS, hcomp]
    have hpow : r ^ P.natDegree = r :=
      mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hP_ne) (hlc.trans (mul_comm _ _))
    have hpow1 : r ^ (P.natDegree - 1) = 1 := by
      have hd : P.natDegree = (P.natDegree - 1) + 1 := by omega
      rw [hd, pow_succ] at hpow
      exact mul_right_cancel₀ hr_ne (by simpa only [one_mul] using hpow)
    have hr_norm : r = (Complex.normSq a : ℂ) := by
      simp only [r, mul_comm (conj a) a, Complex.mul_conj]
    rw [hr_norm, ← Complex.ofReal_pow] at hpow1
    have hreal : (Complex.normSq a) ^ (P.natDegree - 1) = 1 := by exact_mod_cast hpow1
    have hpos : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
    have hnorm_one : Complex.normSq a = 1 := by
      rcases lt_trichotomy (Complex.normSq a) 1 with hlt | heq | hgt
      · have hh := pow_lt_one₀ hpos.le hlt (by omega : P.natDegree - 1 ≠ 0)
        rw [hreal] at hh
        exact (lt_irrefl _ hh).elim
      · exact heq
      · have hh := one_lt_pow₀ hgt (by omega : P.natDegree - 1 ≠ 0)
        rw [hreal] at hh
        exact (lt_irrefl _ hh).elim
    rw [hr_norm, hnorm_one, Complex.ofReal_one]
  have hs_zero : s = 0 := by
    by_contra hs_ne
    have hcomp1 : P.comp (X + C s) = P + C s := by simpa [hr_one] using hcomp
    have heval_step (z : ℂ) : P.eval (z + s) = P.eval z + s := by
      simpa [eval_comp] using congrArg (fun Q : Polynomial ℂ => Q.eval z) hcomp1
    have heval_n (n : ℕ) : P.eval ((n : ℂ) * s) = P.eval 0 + (n : ℂ) * s := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, heval_step, ih]
        ring
    have hinj : Function.Injective (fun n : ℕ => (n : ℂ) * s) := by
      intro m n hmn
      exact Nat.cast_injective (mul_right_cancel₀ hs_ne hmn)
    have heq : P = X + C (P.eval 0) := by
      apply eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective hinj).mono
      rintro _ ⟨n, rfl⟩
      change P.eval ((n : ℂ) * s) = (X + C (P.eval 0)).eval ((n : ℂ) * s)
      rw [heval_n n, eval_add, eval_X, eval_C, add_comm]
    have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff P.natDegree) heq
    change P.coeff P.natDegree = (X + C (P.eval 0)).coeff P.natDegree at hc
    have hn0 : P.natDegree ≠ 0 := by omega
    have hn1 : 1 ≠ P.natDegree := by omega
    rw [coeff_add, coeff_X, coeff_C, if_neg hn1, if_neg hn0, zero_add] at hc
    exact (leadingCoeff_ne_zero.mpr hP_ne) hc
  let α : ℂ := if a = -1 then Complex.I else 1 + a
  have hα_ne : α ≠ 0 := by
    by_cases ha1 : a = -1
    · simp [α, ha1, Complex.I_ne_zero]
    · simp only [α, ha1, ↓reduceIte]
      intro h0
      apply ha1
      linear_combination h0
  have hα_eq : conj α * a = α := by
    by_cases ha1 : a = -1
    · simp [α, ha1]
    · simp only [α, ha1, ↓reduceIte, map_add, map_one]
      calc
        (1 + conj a) * a = a + r := by dsimp [r]; ring
        _ = 1 + a := by rw [hr_one, add_comm]
  let β : ℂ := (1 / 2 : ℂ) * (conj α * b)
  have hβ_conj : conj (conj α * b) = -(conj α * b) := by
    have hsb : conj b = -(conj a * b) := by
      change conj a * b + conj b = 0 at hs_zero
      linear_combination hs_zero
    calc
      conj (conj α * b) = α * conj b := by simp
      _ = (conj α * a) * (-(conj a * b)) := by rw [hα_eq, hsb]
      _ = -(conj α * r * b) := by dsimp [r]; ring
      _ = -(conj α * b) := by rw [hr_one, mul_one]
  have hβ_eq : conj α * b + conj β = β := by
    have hhalf : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
    change conj α * b + conj ((1 / 2 : ℂ) * (conj α * b)) = (1 / 2 : ℂ) * (conj α * b)
    rw [map_mul, hhalf, hβ_conj]
    ring
  have hQ : conjPoly (affineConj α β P) = affineConj α β P := by
    calc
      conjPoly (affineConj α β P)
        = affineConj (conj α) (conj β) (conjPoly P) := conjPoly_affineConj α β P
      _ = affineConj (conj α) (conj β) (affineConj a b P) := by rw [hconj]
      _ = affineConj (conj α * a) (conj α * b + conj β) P :=
          affineConj_comp (conj α) (conj β) a b (conj_ne_zero hα_ne) P
      _ = affineConj α β P := by rw [hα_eq, hβ_eq]
  refine ⟨α, β, hα_ne, ?_⟩
  intro k
  rw [← Complex.conj_eq_iff_im, ← bar_coeff, hQ]

private theorem coeff_sum_powers (d k : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.range (d + 1), f m • (X : Polynomial ℂ) ^ m).coeff k =
      if k ≤ d then f k else 0 := by
  by_cases hk : k ≤ d
  · simp only [finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, if_pos hk]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m hm hmk
      simp [Ne.symm hmk]
    · simp [Finset.mem_range, hk]
  · simp only [finsetSum_coeff, coeff_smul, coeff_X_pow, smul_eq_mul, if_neg hk]
    apply Finset.sum_eq_zero
    intro m hm
    have hkm : k ≠ m := by
      have hm' := Finset.mem_range.mp hm
      omega
    simp [hkm]

private theorem rev_coeff (d : ℕ) (P : Polynomial ℂ) (k : ℕ) :
    (revNeg d P).coeff k =
      if k ≤ d then (-1 : ℂ) ^ (d - k) * P.coeff (d - k) else 0 :=
  coeff_sum_powers d k _

private theorem partner_coeff (d : ℕ) (P : Polynomial ℂ) (k : ℕ) :
    (antipodalPartner d P).coeff k =
      if k ≤ d then (-1 : ℂ) ^ (k + 1) * conj (P.coeff (d - k)) else 0 :=
  coeff_sum_powers d k _

private theorem neg_pow_mod (n : ℕ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
  conv_lhs => rw [show n = 2 * (n / 2) + n % 2 by omega, pow_add, pow_mul]
  norm_num

private theorem evenPart (d : ℕ) (P Q : Polynomial ℂ) (c : ℂ) (hd : d % 2 = 0)
    (hQ : conjPoly Q = C c * revNeg d P)
    (hP : conjPoly P = C (-c) * revNeg d Q) : P = 0 ∧ Q = 0 := by
  have hs : (-1 : ℂ) ^ d = 1 := by rw [neg_pow_mod, hd, pow_zero]
  have Hq (k : ℕ) := congrArg (fun S : Polynomial ℂ => S.coeff k) hQ
  have Hp (k : ℕ) := congrArg (fun S : Polynomial ℂ => S.coeff k) hP
  simp only [bar_coeff, coeff_C_mul, rev_coeff] at Hq Hp
  have hq : Q = 0 := by
    ext k
    rw [coeff_zero]
    by_cases hk : k ≤ d
    · have hdk : d - k ≤ d := Nat.sub_le ..
      have hdk' : d - (d - k) = k := by omega
      have hc := congrArg (starRingEnd ℂ) (Hq k)
      simp [hk] at hc
      rw [Hp, if_pos hdk, hdk'] at hc
      apply anti_zero c
      calc
        _ = conj c * ((-1 : ℂ) ^ (d - k) * (-c * ((-1 : ℂ) ^ k * Q.coeff k))) := hc
        _ = -(c * conj c) * (((-1 : ℂ) ^ (d - k) * (-1) ^ k) * Q.coeff k) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk, hs, one_mul]
    · have hh := congrArg (starRingEnd ℂ) (Hq k)
      simpa [hk] using hh
  have hP0 : P = 0 := by
    ext k
    have hh := congrArg (starRingEnd ℂ) (Hp k)
    simpa [hq] using hh
  exact ⟨hP0, hq⟩

private theorem rev_eval (d : ℕ) (P : Polynomial ℂ) (hP : P.natDegree ≤ d)
    (z : ℂ) (hz : z ≠ 0) : (revNeg d P).eval z = z ^ d * P.eval (-z⁻¹) := by
  rw [P.eval_eq_sum_range' (n := d + 1) (by omega), Finset.mul_sum]
  unfold revNeg
  simp only [eval_finsetSum, eval_smul, eval_pow, eval_X, smul_eq_mul]
  rw [← Finset.sum_range_reflect
    (fun m => (-1 : ℂ) ^ (d - m) * P.coeff (d - m) * z ^ m)]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hp : (-z⁻¹) ^ m = (-1 : ℂ) ^ m * (z ^ m)⁻¹ := by
    rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
  rw [show d + 1 - 1 - m = d - m by omega, show d - (d - m) = m by omega, hp]
  have hi : z ^ m * (z ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hz)
  calc
    _ = ((-1 : ℂ) ^ m * P.coeff m * z ^ (d - m)) * (z ^ m * (z ^ m)⁻¹) := by rw [hi, mul_one]
    _ = (z ^ (d - m) * z ^ m) * (P.coeff m * ((-1 : ℂ) ^ m * (z ^ m)⁻¹)) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hm']

private theorem oddPart (d : ℕ) (P : Polynomial ℂ) (hd : d % 2 = 1) (hP : P.natDegree ≤ d) :
    let Q := antipodalPartner d P
    conjPoly Q = revNeg d P ∧ conjPoly P = -revNeg d Q ∧
    ∀ z : ℂ, z ≠ 0 → P.eval (-z⁻¹) ≠ 0 → Q.eval (-z⁻¹) ≠ 0 →
      (conjPoly P).eval z / (conjPoly Q).eval z =
        mobius antipodalMat (P.eval (-z⁻¹) / Q.eval (-z⁻¹)) := by
  let Q := antipodalPartner d P
  change conjPoly Q = revNeg d P ∧ conjPoly P = -revNeg d Q ∧ _
  have hq : conjPoly Q = revNeg d P := by
    ext k
    by_cases hk : k ≤ d
    · simp only [Q, bar_coeff, partner_coeff, rev_coeff, if_pos hk, map_mul, map_pow, map_neg,
        map_one, Complex.conj_conj]
      rw [neg_pow_mod (k + 1), neg_pow_mod (d - k),
        show (k + 1) % 2 = (d - k) % 2 by omega]
    · simp [Q, bar_coeff, partner_coeff, rev_coeff, hk]
  have hp : conjPoly P = -revNeg d Q := by
    ext k
    by_cases hk : k ≤ d
    · simp only [bar_coeff, coeff_neg, rev_coeff, if_pos hk, Q, partner_coeff,
        if_pos (Nat.sub_le d k), show d - (d - k) = k by omega]
      rw [← mul_assoc, ← pow_add, neg_pow_mod, show (d - k + (d - k + 1)) % 2 = 1 by omega]
      simp
    · simp [bar_coeff, rev_coeff, hk, coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt hP (Nat.lt_of_not_ge hk))]
  have hQ : Q.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    dsimp [Q]
    rw [partner_coeff, if_neg (not_le.mpr hk)]
  refine ⟨hq, hp, ?_⟩
  intro z hz hzp _
  rw [hq, hp, eval_neg, rev_eval d P hP z hz, rev_eval d Q hQ z hz]
  simp [mobius, antipodalMat, hzp, pow_ne_zero d hz, div_eq_mul_inv, mul_inv_rev,
    mul_assoc, mul_left_comm, mul_comm]
  rfl

end OMA.Mo69822Helper

theorem OMA.solution : type_of% @OMA.S_mo_69822.main :=
  ⟨OMA.Mo69822Helper.matrixPart, OMA.Mo69822Helper.polyPart,
   OMA.Mo69822Helper.oddPart, OMA.Mo69822Helper.evenPart⟩
