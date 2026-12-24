import OMAStatements.S_mo_213033

/-!
Credit: @bigdegenenergy

Use the fixed curve `y² = x³ - 3`. A nonzero point killed by doubling would
have coordinates `(x, 0)` with `x³ = 3`. Such a cube root forces ramification
at 3: at a prime `P` over 3 it belongs to `P`, forcing `3 ∈ P²`.
This removes the entire 2-primary part over the fields of interest. What
remains is the rank-zero assertion (H2) and the odd-torsion assertion (H3).
-/

namespace OMA.R_mo_213033_R1

open WeierstrassCurve Polynomial

/-- No nonzero point is killed by doubling if 3 does not divide the field discriminant. -/
def H1 : Prop := by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K], ¬ (3 : ℤ) ∣ NumberField.discr K →
    ∀ P : (((⟨0, 0, 0, 0, -3⟩ : WeierstrassCurve ℚ).baseChange K).toAffine.Point),
      P + P = 0 → P = 0

/-- Every point on the fixed curve over a qualifying field is torsion. -/
def H2 : Prop := by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K],
    (∃ k : ℕ, (NumberField.discr K).natAbs = 7 ^ k) →
    ∀ P : (((⟨0, 0, 0, 0, -3⟩ : WeierstrassCurve ℚ).baseChange K).toAffine.Point),
      ∃ n : ℕ, 0 < n ∧ n • P = 0

/-- The fixed curve has no nonzero points of odd order over a qualifying field. -/
def H3 : Prop := by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K],
    (∃ k : ℕ, (NumberField.discr K).natAbs = 7 ^ k) →
    ∀ (P : (((⟨0, 0, 0, 0, -3⟩ : WeierstrassCurve ℚ).baseChange K).toAffine.Point))
      (n : ℕ), Odd n → n • P = 0 → P = 0

lemma isElliptic_model : (⟨0, 0, 0, 0, -3⟩ : WeierstrassCurve ℚ).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private lemma cube_ne_three (K : Type) [Field K] [NumberField K]
    (hd : ¬ (3 : ℤ) ∣ NumberField.discr K) (x : K) : x ^ 3 ≠ 3 := by
  classical
  intro hx
  let O := NumberField.RingOfIntegers K
  have hxint : IsIntegral ℤ x := by
    refine ⟨X ^ 3 - C (3 : ℤ), monic_X_pow_sub_C _ (by decide : (3 : ℕ) ≠ 0), ?_⟩
    simp [hx]
  let z : O := ⟨x, hxint⟩
  have hz : z ^ 3 = 3 := by
    apply NumberField.RingOfIntegers.coe_injective (K := K)
    change algebraMap (NumberField.RingOfIntegers K) K (z ^ 3) =
      algebraMap (NumberField.RingOfIntegers K) K 3
    rw [map_pow, map_ofNat]
    exact hx
  have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  let p : Ideal ℤ := Ideal.span {3}
  haveI : p.IsMaximal := (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp
    hp.irreducible
  have hu : Algebra.IsUnramifiedIn O p :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K O hp).mp hd
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := O) p
  haveI : P.IsMaximal := hP
  haveI : P.LiesOver p := hPo
  have hmap : p.map (algebraMap ℤ O) = Ideal.span {(3 : O)} := by
    simp [p, Ideal.map_span]
  have hle : p.map (algebraMap ℤ O) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    change p ≤ P.under ℤ
    rw [← Ideal.over_def P p]
  have h3map : (3 : O) ∈ p.map (algebraMap ℤ O) :=
    hmap ▸ Ideal.mem_span_singleton_self (3 : O)
  have hzP : z ∈ P := hP.isPrime.mem_of_pow_mem 3 (hz.symm ▸ hle h3map)
  have h3sq : (3 : O) ∈ P ^ 2 := by
    rw [← hz, show z ^ 3 = (z * z) * z by ring, pow_two]
    exact (P * P).mul_mem_right _ (Ideal.mul_mem_mul hzP hzP)
  have hram : p.ramificationIdx' P ≠ 1 :=
    (Ideal.ramificationIdx'_ne_one_iff hle).mpr (by rwa [hmap, Ideal.span_singleton_le_iff_mem])
  apply hram
  have hne : p.map (algebraMap ℤ O) ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at h3map
    exact (by norm_num : (3 : O) ≠ 0) h3map
  rw [Ideal.ramificationIdx'_eq_ramificationIdx' p P hne]
  exact hu.ramificationIdx_eq_one hPo

/-- The ramification obstruction proves the 2-primary special case. -/
theorem h1_proved : H1 := by
  classical
  intro K _ _ hd P hP
  cases P with
  | zero => rfl
  | some x y hxy =>
    have hneg : y = ((⟨0, 0, 0, 0, -3⟩ : WeierstrassCurve ℚ).baseChange K).toAffine.negY x y := by
      by_contra h
      rw [Affine.Point.add_self_of_Y_ne h] at hP
      exact Affine.Point.some_ne_zero _ hP
    have hy' : y = -y := by
      simpa [Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map] using hneg
    have hy : y = 0 := by linear_combination hy' / 2
    have he := (Affine.nonsingular_iff x y).mp hxy |>.1
    have hcurve := (Affine.equation_iff x y).mp he
    have hroot : x ^ 3 = 3 := by
      simp [hy, WeierstrassCurve.baseChange, WeierstrassCurve.map] at hcurve
      linear_combination -hcurve
    exact (cube_ne_three K hd x hroot).elim

private lemma three_not_dvd (K : Type) [Field K] [NumberField K]
    (hd : ∃ k : ℕ, (NumberField.discr K).natAbs = 7 ^ k) :
    ¬ (3 : ℤ) ∣ NumberField.discr K := by
  obtain ⟨k, hk⟩ := hd
  intro h
  have ha : (3 : ℕ) ∣ 7 ^ k := by
    simpa [hk] using Int.natAbs_dvd_natAbs.mpr h
  exact (by decide : ¬ (3 : ℕ) ∣ 7) ((by decide : Nat.Prime 3).dvd_of_dvd_pow ha)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_213033.main := by
  classical
  intro h1 h2 h3
  refine ⟨⟨0, 0, 0, 0, -3⟩, isElliptic_model, ?_⟩
  intro K _ _ hd P
  obtain ⟨n, hn, hkill⟩ := h2 K hd P
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
    · have heq : n = 2 * m := by omega
      have hmpos : 0 < m := by omega
      have hmlt : m < n := by omega
      have hdouble : m • P + m • P = 0 := by
        simpa [heq, mul_nsmul, two_nsmul] using hkill
      exact ih m hmlt hmpos (h1 K (three_not_dvd K hd) (m • P) hdouble)
    · exact h3 K hd P n hodd hkill

end OMA.R_mo_213033_R1
