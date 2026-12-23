import OMAStatements.S_mo_507680

/-!
The restricted Pell solutions inject into trace-one pairs of conjugate units in
a real quadratic order with one rational integer inverted. The first hypothesis
is the bound on the number of generators up to taking roots. The second is the
Beukers–Schlickewei bound for a two-term unit equation.
-/

namespace OMA.R_mo_507680_R1

open OMA.S_mo_507680

theorem positiveSolutions_zero {a b : ℕ} (hn : ¬ IsSquare (a * b)) :
    positiveSolutions a b 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y⟩ ⟨_, hy, he⟩
  have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hy)
  have heq : (a : ℚ) * (x : ℚ) ^ 2 = (b : ℚ) * (y : ℚ) ^ 2 := by
    exact_mod_cast sub_eq_zero.mp he
  apply hn
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(a : ℚ) * x / y, ?_⟩
  rw [← sq, div_pow]
  push_cast
  apply (eq_div_iff (pow_ne_zero 2 hyq)).2
  calc
    (a : ℚ) * b * y ^ 2 = (a : ℚ) * ((b : ℚ) * y ^ 2) := by ring
    _ = (a : ℚ) * ((a : ℚ) * x ^ 2) := by rw [heq]
    _ = ((a : ℚ) * x) ^ 2 := by ring

theorem sqrt_mem (D n : ℕ) : Real.sqrt (D : ℝ) ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ) :=
  Subring.subset_closure (by simp)

theorem inv_base_mem (D n : ℕ) : (n : ℝ)⁻¹ ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ) :=
  Subring.subset_closure (by simp)

theorem inv_natCast_mem_of_dvd {D n k : ℕ} (hn : n ≠ 0) (hkn : k ∣ n) :
    (k : ℝ)⁻¹ ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ) := by
  obtain ⟨m, hnm⟩ := hkn
  have hnk : (k : ℝ) ≠ 0 := by
    exact_mod_cast (show k ≠ 0 by rintro rfl; simp_all)
  have hnm' : (n : ℝ) = (k : ℝ) * m := by exact_mod_cast hnm
  have hm : (m : ℝ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 by rintro rfl; simp_all)
  rw [show (k : ℝ)⁻¹ = (m : ℝ) * (n : ℝ)⁻¹ by rw [hnm']; field_simp]
  exact (Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)).mul_mem (natCast_mem (Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)) m) (inv_base_mem D n)

theorem inv_natCast_mem_of_supported {D n k : ℕ} (hn : n ≠ 0) (hk : 0 < k)
    (hkn : SupportedOnPrimeDivisors k n) : (k : ℝ)⁻¹ ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · simp [hk1, (Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)).one_mem]
    let p := k.minFac
    have hpp : p.Prime := Nat.minFac_prime hk1
    have hpk : p ∣ k := Nat.minFac_dvd k
    obtain ⟨m, hkm⟩ := hpk
    have hm : 0 < m := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he, mul_zero] at hkm
      omega
    have hmp : m < k := by
      rw [hkm]
      calc
        m = 1 * m := by simp
        _ < p * m := Nat.mul_lt_mul_of_pos_right hpp.one_lt hm
    have hmn : SupportedOnPrimeDivisors m n := fun q hq hqm =>
      hkn q hq (dvd_trans hqm (hkm ▸ dvd_mul_left m p))
    have hp : (p : ℝ)⁻¹ ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ) :=
      inv_natCast_mem_of_dvd hn (hkn p hpp (Nat.minFac_dvd k))
    have hmr := ih m hmp hm hmn
    rw [hkm, Nat.cast_mul, mul_inv_rev]
    exact (Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)).mul_mem hmr hp

theorem inv_sqrt_mem_of_dvd {D n : ℕ} (hD : 0 < D) (hn : n ≠ 0) (hDn : D ∣ n) :
    (Real.sqrt (D : ℝ))⁻¹ ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hs : Real.sqrt (D : ℝ) ^ 2 = D := Real.sq_sqrt hD'.le
  have hpos := Real.sqrt_pos.2 hD'
  rw [show (Real.sqrt (D : ℝ))⁻¹ = Real.sqrt (D : ℝ) * (D : ℝ)⁻¹ by
    field_simp
    nlinarith]
  exact (Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)).mul_mem (sqrt_mem D n) (inv_natCast_mem_of_dvd hn hDn)

theorem norm_normalized {A B E : ℝ} (hA : A ≠ 0) (hE : A ^ 2 - B ^ 2 = E) :
    ((fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) A B).1 * ((fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) A B).2 * (2 * A) ^ 2 = E := by
  change ((A + B) / (2 * A)) * ((A - B) / (2 * A)) * (2 * A) ^ 2 = E
  field_simp
  linarith

theorem coordinates_of_normalized_eq {A B A' B' E : ℝ}
    (hA : 0 < A) (hA' : 0 < A') (hE : E ≠ 0)
    (hAB : A ^ 2 - B ^ 2 = E) (hAB' : A' ^ 2 - B' ^ 2 = E)
    (heq : (fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) A B = (fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) A' B') : A = A' ∧ B = B' := by
  have hnorm := norm_normalized hA.ne' hAB
  have hnorm' := norm_normalized hA'.ne' hAB'
  rw [← heq] at hnorm'
  have hprod : ((fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) A B).1 * ((fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) A B).2 ≠ 0 :=
    fun hz => hE (by simpa [hz] using hnorm.symm)
  have hsame := mul_left_cancel₀ hprod (hnorm.trans hnorm'.symm)
  have hAeq : A = A' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsame with he | he <;> linarith
  subst A'
  refine ⟨rfl, ?_⟩
  have hp : (A + B) / (2 * A) = (A + B') / (2 * A) := congrArg Prod.fst heq
  have hc := congrArg (fun z : ℝ => z * (2 * A)) hp
  simp only [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hA.ne')] at hc
  linarith

theorem normalized_mem_conjugateUnitPairs {D n : ℕ} {A B E : ℝ} (hA : A ≠ 0)
    (hE : E ≠ 0) (hAB : A ^ 2 - B ^ 2 = E)
    (hAm : A ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)) (hBm : B ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ))
    (hden : (2 * A)⁻¹ ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ))
    (hEinv : E⁻¹ ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ))
    (ht : ∃ t : ℚ, B / (2 * A) = (t : ℝ) * Real.sqrt (D : ℝ)) :
    (fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) A B ∈ (fun D n : ℕ =>
      let R := Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)
      {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ∈ R ∧ p.2 ∈ R ∧ p.1⁻¹ ∈ R ∧ p.2⁻¹ ∈ R ∧
        ∃ t : ℚ, p.1 = 1 / 2 + (t : ℝ) * Real.sqrt (D : ℝ) ∧
          p.2 = 1 / 2 - (t : ℝ) * Real.sqrt (D : ℝ)}) D n := by
  let R := Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)
  let u := ((fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) A B).1
  let v := ((fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) A B).2
  let d := 2 * A
  have hd : d ≠ 0 := mul_ne_zero two_ne_zero hA
  have hdm : d ∈ R := R.mul_mem (by simp [R]) hAm
  have hum : u ∈ R := R.mul_mem (R.add_mem hAm hBm) hden
  have hvm : v ∈ R := R.mul_mem (R.sub_mem hAm hBm) hden
  have hh : u * v * d ^ 2 = E := norm_normalized hA hAB
  have hpu : u ≠ 0 := fun hu => hE (by simpa [hu] using hh.symm)
  have hpv : v ≠ 0 := fun hv => hE (by simpa [hv] using hh.symm)
  have hiu : u⁻¹ = v * d ^ 2 * E⁻¹ := by
    field_simp
    linear_combination -hh
  have hiv : v⁻¹ = u * d ^ 2 * E⁻¹ := by
    field_simp
    linear_combination -hh
  refine ⟨hpu, hpv, hum, hvm, hiu ▸ ?_, hiv ▸ ?_, ?_⟩
  · exact R.mul_mem (R.mul_mem hvm (R.pow_mem hdm 2)) hEinv
  · exact R.mul_mem (R.mul_mem hum (R.pow_mem hdm 2)) hEinv
  · obtain ⟨t, ht⟩ := ht
    refine ⟨t, ?_, ?_⟩
    · change (A + B) / d = 1 / 2 + (t : ℝ) * Real.sqrt (D : ℝ)
      rw [← ht, add_div]
      have ha : A / d = 1 / 2 := by
        dsimp [d]
        field_simp
      rw [ha]
    · change (A - B) / d = 1 / 2 - (t : ℝ) * Real.sqrt (D : ℝ)
      rw [← ht, sub_div]
      have ha : A / d = 1 / 2 := by
        dsimp [d]
        field_simp
      rw [ha]

theorem term_equation {a b : ℕ} {c : ℤ} {p : ℕ × ℕ} (hp : p ∈ positiveSolutions a b c) :
    ((a : ℝ) * p.1) ^ 2 - (Real.sqrt ((a * b : ℕ) : ℝ) * p.2) ^ 2 = (a : ℝ) * c := by
  obtain ⟨_, _, hp⟩ := hp
  have he : (a : ℝ) * (p.1 : ℝ) ^ 2 - (b : ℝ) * (p.2 : ℝ) ^ 2 = c := by
    exact_mod_cast hp
  change ((a : ℝ) * p.1) ^ 2 - (Real.sqrt ((a * b : ℕ) : ℝ) * p.2) ^ 2 = (a : ℝ) * c
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul]
  linear_combination (a : ℝ) * he

theorem firstTerm_pos {a b : ℕ} {c : ℤ} {p : ℕ × ℕ} (ha : 0 < a)
    (hp : p ∈ positiveSolutions a b c) : 0 < ((a : ℝ) * p.1) :=
  mul_pos (by exact_mod_cast ha) (by have hx := hp.1; exact_mod_cast hx)

theorem secondTerm_pos {a b : ℕ} {c : ℤ} {p : ℕ × ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ positiveSolutions a b c) : 0 < (Real.sqrt ((a * b : ℕ) : ℝ) * p.2) :=
  mul_pos (Real.sqrt_pos.2 (by exact_mod_cast Nat.mul_pos ha hb))
    (by have hy := hp.2.1; exact_mod_cast hy)

theorem coordinates_of_terms_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {p q : ℕ × ℕ}
    (hx : ((a : ℝ) * p.1) = ((a : ℝ) * q.1)) (hy : (Real.sqrt ((a * b : ℕ) : ℝ) * p.2) = (Real.sqrt ((a * b : ℕ) : ℝ) * q.2)) :
    p = q := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hD : Real.sqrt ((a * b : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast Nat.mul_pos ha hb)).ne'
  exact Prod.ext (by exact_mod_cast mul_left_cancel₀ ha' hx)
    (by exact_mod_cast mul_left_cancel₀ hD hy)

theorem inv_mul_mem {R : Subring ℝ} {x y : ℝ} (hx : x⁻¹ ∈ R) (hy : y⁻¹ ∈ R) :
    (x * y)⁻¹ ∈ R := by
  rw [mul_inv_rev]
  exact R.mul_mem hy hx

theorem inv_intCast_mem_of_natAbs_dvd {D n : ℕ} (hn : n ≠ 0) {c : ℤ}
    (hc : c.natAbs ∣ n) : (c : ℝ)⁻¹ ∈ Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ) := by
  have hm := inv_natCast_mem_of_dvd (D := D) hn hc
  rw [Nat.cast_natAbs, Int.cast_abs] at hm
  rcases le_total (0 : ℝ) c with hpos | hneg
  · rwa [abs_of_nonneg hpos] at hm
  · rw [abs_of_nonpos hneg, inv_neg] at hm
    simpa using (Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)).neg_mem hm

theorem first_mem {a b : ℕ} {c : ℤ} (ha : 0 < a) (hc : c ≠ 0) {p : ℕ × ℕ}
    (hp : p ∈ firstRestricted a b c) :
    (fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) (((a : ℝ) * p.1)) ((Real.sqrt ((a * b : ℕ) : ℝ) * p.2)) ∈ (fun D n : ℕ =>
      let R := Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)
      {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ∈ R ∧ p.2 ∈ R ∧ p.1⁻¹ ∈ R ∧ p.2⁻¹ ∈ R ∧
        ∃ t : ℚ, p.1 = 1 / 2 + (t : ℝ) * Real.sqrt (D : ℝ) ∧
          p.2 = 1 / 2 - (t : ℝ) * Real.sqrt (D : ℝ)}) (a * b) (2 * a * c.natAbs) := by
  let n := 2 * a * c.natAbs
  let D := a * b
  let R := Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide) ha) (Int.natAbs_pos.mpr hc))
  have hd2 : 2 ∣ n := dvd_trans (dvd_mul_right 2 a) (dvd_mul_right _ _)
  have hda : a ∣ n := dvd_trans (dvd_mul_left a 2) (dvd_mul_right _ _)
  have hdc : c.natAbs ∣ n := dvd_mul_left _ _
  have hdp : SupportedOnPrimeDivisors p.1 n := fun q hq hqp => (hp.2 q hq hqp).trans hda
  have hA : 0 < ((a : ℝ) * p.1) := firstTerm_pos ha hp.1
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hx' : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne'
  apply normalized_mem_conjugateUnitPairs hA.ne' (mul_ne_zero ha' hc') (term_equation hp.1)
    (R.mul_mem (natCast_mem R _) (natCast_mem R _))
    (R.mul_mem (sqrt_mem D n) (natCast_mem R _))
  · exact inv_mul_mem (inv_natCast_mem_of_dvd hn hd2)
      (inv_mul_mem (inv_natCast_mem_of_dvd hn hda) (inv_natCast_mem_of_supported hn hp.1.1 hdp))
  · exact inv_mul_mem (inv_natCast_mem_of_dvd hn hda) (inv_intCast_mem_of_natAbs_dvd hn hdc)
  · refine ⟨(p.2 : ℚ) / (2 * (a : ℚ) * (p.1 : ℚ)), ?_⟩
    change (Real.sqrt (D : ℝ) * p.2) / (2 * ((a : ℝ) * p.1)) =
      (↑((p.2 : ℚ) / (2 * (a : ℚ) * (p.1 : ℚ))) : ℝ) * Real.sqrt (D : ℝ)
    push_cast
    field_simp

theorem second_mem {a b : ℕ} {c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0)
    {p : ℕ × ℕ} (hp : p ∈ secondRestricted a b c) :
    (fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) ((Real.sqrt ((a * b : ℕ) : ℝ) * p.2)) (((a : ℝ) * p.1)) ∈
      (fun D n : ℕ =>
      let R := Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)
      {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ∈ R ∧ p.2 ∈ R ∧ p.1⁻¹ ∈ R ∧ p.2⁻¹ ∈ R ∧
        ∃ t : ℚ, p.1 = 1 / 2 + (t : ℝ) * Real.sqrt (D : ℝ) ∧
          p.2 = 1 / 2 - (t : ℝ) * Real.sqrt (D : ℝ)}) (a * b) (2 * a * b * c.natAbs) := by
  let D := a * b
  let n := 2 * D * c.natAbs
  have hnEq : 2 * a * b * c.natAbs = n := by unfold n D; ring
  rw [hnEq]
  let R := Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)
  have hDn : 0 < D := Nat.mul_pos ha hb
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide) hDn) (Int.natAbs_pos.mpr hc))
  have hd2 : 2 ∣ n := dvd_trans (dvd_mul_right 2 D) (dvd_mul_right _ _)
  have hdD : D ∣ n := dvd_trans (dvd_mul_left D 2) (dvd_mul_right _ _)
  have hda : a ∣ n := (dvd_mul_right a b).trans hdD
  have hdb : b ∣ n := (dvd_mul_left b a).trans hdD
  have hdc : c.natAbs ∣ n := dvd_mul_left _ _
  have hdp : SupportedOnPrimeDivisors p.2 n := fun q hq hqp => (hp.2 q hq hqp).trans hdb
  have hA : 0 < (Real.sqrt ((a * b : ℕ) : ℝ) * p.2) := secondTerm_pos ha hb hp.1
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hy' : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp.1.2.1.ne'
  have hs : (Real.sqrt (D : ℝ)) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have hs0 : Real.sqrt (D : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hDn)).ne'
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hDn.ne'
  have he : (Real.sqrt ((a * b : ℕ) : ℝ) * p.2) ^ 2 - ((a : ℝ) * p.1) ^ 2 = -((a : ℝ) * c) := by
    linarith only [term_equation hp.1]
  apply normalized_mem_conjugateUnitPairs hA.ne' (neg_ne_zero.mpr (mul_ne_zero ha' hc')) he
    (R.mul_mem (sqrt_mem D n) (natCast_mem R _))
    (R.mul_mem (natCast_mem R _) (natCast_mem R _))
  · exact inv_mul_mem (inv_natCast_mem_of_dvd hn hd2)
      (inv_mul_mem (inv_sqrt_mem_of_dvd hDn hn hdD)
        (inv_natCast_mem_of_supported hn hp.1.2.1 hdp))
  · rw [inv_neg]
    exact R.neg_mem (inv_mul_mem
      (inv_natCast_mem_of_dvd hn hda) (inv_intCast_mem_of_natAbs_dvd hn hdc))
  · refine ⟨((a : ℚ) * (p.1 : ℚ)) / (2 * (D : ℚ) * (p.2 : ℚ)), ?_⟩
    change ((a : ℝ) * p.1) / (2 * (Real.sqrt (D : ℝ) * p.2)) =
      (↑(((a : ℚ) * (p.1 : ℚ)) / (2 * (D : ℚ) * (p.2 : ℚ))) : ℝ) * Real.sqrt (D : ℝ)
    push_cast
    field_simp
    simp only [hs]

theorem firstEmbedding {a b : ℕ} {c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0) :
    Nonempty (firstRestricted a b c ↪ (fun D n : ℕ =>
      let R := Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)
      {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ∈ R ∧ p.2 ∈ R ∧ p.1⁻¹ ∈ R ∧ p.2⁻¹ ∈ R ∧
        ∃ t : ℚ, p.1 = 1 / 2 + (t : ℝ) * Real.sqrt (D : ℝ) ∧
          p.2 = 1 / 2 - (t : ℝ) * Real.sqrt (D : ℝ)}) (a * b) (2 * a * c.natAbs)) := by
  have hE : (a : ℝ) * c ≠ 0 :=
    mul_ne_zero (by exact_mod_cast ha.ne') (by exact_mod_cast hc)
  refine ⟨⟨fun p => ⟨(fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) (((a : ℝ) * (p : ℕ × ℕ).1)) ((Real.sqrt ((a * b : ℕ) : ℝ) * (p : ℕ × ℕ).2)), first_mem ha hc p.2⟩, ?_⟩⟩
  intro p q he
  obtain ⟨hx, hy⟩ := coordinates_of_normalized_eq
    (firstTerm_pos ha p.2.1) (firstTerm_pos ha q.2.1) hE
    (term_equation p.2.1) (term_equation q.2.1) (congrArg Subtype.val he)
  exact Subtype.ext (coordinates_of_terms_eq ha hb hx hy)

theorem secondEmbedding {a b : ℕ} {c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0) :
    Nonempty (secondRestricted a b c ↪ (fun D n : ℕ =>
      let R := Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)
      {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ∈ R ∧ p.2 ∈ R ∧ p.1⁻¹ ∈ R ∧ p.2⁻¹ ∈ R ∧
        ∃ t : ℚ, p.1 = 1 / 2 + (t : ℝ) * Real.sqrt (D : ℝ) ∧
          p.2 = 1 / 2 - (t : ℝ) * Real.sqrt (D : ℝ)}) (a * b) (2 * a * b * c.natAbs)) := by
  have hE : -((a : ℝ) * c) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast ha.ne') (by exact_mod_cast hc))
  have heq : ∀ {p : ℕ × ℕ}, p ∈ positiveSolutions a b c →
      (Real.sqrt ((a * b : ℕ) : ℝ) * p.2) ^ 2 - ((a : ℝ) * p.1) ^ 2 = -((a : ℝ) * c) := by
    intro p hp
    linarith only [term_equation hp]
  refine ⟨⟨fun p => ⟨(fun A B : ℝ => ((A + B) / (2 * A), (A - B) / (2 * A))) ((Real.sqrt ((a * b : ℕ) : ℝ) * (p : ℕ × ℕ).2)) (((a : ℝ) * (p : ℕ × ℕ).1)), second_mem ha hb hc p.2⟩, ?_⟩⟩
  intro p q he
  obtain ⟨hy, hx⟩ := coordinates_of_normalized_eq
    (secondTerm_pos ha hb p.2.1) (secondTerm_pos ha hb q.2.1) hE
    (heq p.2.1) (heq q.2.1) (congrArg Subtype.val he)
  exact Subtype.ext (coordinates_of_terms_eq ha hb hx hy)

theorem pell_from_unit_bound
    (h : ∀ D n : ℕ, 0 < D → ¬ IsSquare D → n ≠ 0 → ((fun D n : ℕ =>
      let R := Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)
      {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ∈ R ∧ p.2 ∈ R ∧ p.1⁻¹ ∈ R ∧ p.2⁻¹ ∈ R ∧
        ∃ t : ℚ, p.1 = 1 / 2 + (t : ℝ) * Real.sqrt (D : ℝ) ∧
          p.2 = 1 / 2 - (t : ℝ) * Real.sqrt (D : ℝ)}) D n).Finite ∧ Nat.card ((fun D n : ℕ =>
      let R := Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)
      {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ∈ R ∧ p.2 ∈ R ∧ p.1⁻¹ ∈ R ∧ p.2⁻¹ ∈ R ∧
        ∃ t : ℚ, p.1 = 1 / 2 + (t : ℝ) * Real.sqrt (D : ℝ) ∧
          p.2 = 1 / 2 - (t : ℝ) * Real.sqrt (D : ℝ)}) D n) ≤ unitEquationBound n) :
    ∀ (a b : ℕ) (c : ℤ), 0 < a → 0 < b → a.Coprime b → ¬ IsSquare (a * b) →
      (c = 0 → positiveSolutions a b c = ∅) ∧
      (c ≠ 0 →
        (firstRestricted a b c).Finite ∧ (secondRestricted a b c).Finite ∧
        Nat.card (firstRestricted a b c) ≤ unitEquationBound (2 * a * c.natAbs) ∧
        Nat.card (secondRestricted a b c) ≤ unitEquationBound (2 * a * b * c.natAbs) ∧
        Nat.card (↥(firstRestricted a b c ∪ secondRestricted a b c)) ≤
          unitEquationBound (2 * a * c.natAbs) + unitEquationBound (2 * a * b * c.natAbs)) := by
  intro a b c ha hb _ hn
  constructor
  · rintro rfl
    exact positiveSolutions_zero hn
  · intro hc
    have hab := Nat.mul_pos ha hb
    have hn1 := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) ha) (Int.natAbs_pos.mpr hc)
    have hn2 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) ha) hb)
      (Int.natAbs_pos.mpr hc)
    obtain ⟨hfin1, hbound1⟩ := h (a * b) (2 * a * c.natAbs) hab hn hn1.ne'
    obtain ⟨hfin2, hbound2⟩ := h (a * b) (2 * a * b * c.natAbs) hab hn hn2.ne'
    obtain ⟨e₁⟩ := firstEmbedding ha hb hc
    obtain ⟨e₂⟩ := secondEmbedding ha hb hc
    have := hfin1.to_subtype
    have := hfin2.to_subtype
    have hcard1 := (Nat.card_le_card_of_injective e₁ e₁.injective).trans hbound1
    have hcard2 := (Nat.card_le_card_of_injective e₂ e₂.injective).trans hbound2
    refine ⟨Set.finite_coe_iff.mp (Finite.of_injective e₁ e₁.injective),
      Set.finite_coe_iff.mp (Finite.of_injective e₂ e₂.injective), hcard1, hcard2, ?_⟩
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hcard1 hcard2)

/-- The conjugate-pair subgroup has rank at most one plus the number
of finite places above the prime divisors of the integer inverted. -/
def H1 : Prop :=
  ∀ D n : ℕ, 0 < D → ¬ IsSquare D → n ≠ 0 →
    ∃ g : Fin (1 + 2 * n.primeFactors.card) → ℝˣ × ℝˣ,
      (fun D n : ℕ =>
      let R := Subring.closure ({Real.sqrt (D : ℝ), (n : ℝ)⁻¹} : Set ℝ)
      {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ∈ R ∧ p.2 ∈ R ∧ p.1⁻¹ ∈ R ∧ p.2⁻¹ ∈ R ∧
        ∃ t : ℚ, p.1 = 1 / 2 + (t : ℝ) * Real.sqrt (D : ℝ) ∧
          p.2 = 1 / 2 - (t : ℝ) * Real.sqrt (D : ℝ)}) D n ⊆ {p : ℝ × ℝ | p.1 + p.2 = 1 ∧
        ∃ z : ℝˣ × ℝˣ, ((z.1 : ℝ), (z.2 : ℝ)) = p ∧
          ∃ m : ℕ, 0 < m ∧ z ^ m ∈ Subgroup.closure (Set.range g)}

/-- Beukers and Schlickewei, Acta Arithmetica 78 (1996), Theorem 1.1,
specialized to a subgroup generated up to roots by a finite list over the reals. -/
def H2 : Prop :=
  ∀ (r : ℕ) (g : Fin r → ℝˣ × ℝˣ),
    let S := {p : ℝ × ℝ | p.1 + p.2 = 1 ∧
      ∃ z : ℝˣ × ℝˣ, ((z.1 : ℝ), (z.2 : ℝ)) = p ∧
        ∃ m : ℕ, 0 < m ∧ z ^ m ∈ Subgroup.closure (Set.range g)}
    S.Finite ∧ Nat.card S ≤ 2 ^ (8 * (r + 1))

theorem main : H1 → H2 → type_of% @OMA.S_mo_507680.main := by
  intro hRank hCount
  apply pell_from_unit_bound
  intro D n hD hnonsq hn
  obtain ⟨g, hsub⟩ := hRank D n hD hnonsq hn
  obtain ⟨hfin, hbound⟩ := hCount _ g
  have hcard := (Set.ncard_le_ncard hsub hfin).trans hbound
  have hexp : 1 + 2 * n.primeFactors.card + 1 = 2 + 2 * n.primeFactors.card := by omega
  exact ⟨hfin.subset hsub, by simpa only [unitEquationBound, Nat.card_coe_set_eq, hexp] using hcard⟩

end OMA.R_mo_507680_R1
