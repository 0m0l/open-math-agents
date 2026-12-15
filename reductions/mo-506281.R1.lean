import OMAStatements.S_mo_506281
import Mathlib

/-!
For a fixed coprime cofactor, the prime and the exponent of a repeated
prime factor in a primitive weird number are uniquely constrained by
the divisor sum. The deletion of that prime is enough to certify that
a minimal weird divisor retains the prime power.
-/

namespace OMA.R_mo_506281_R1

open ArithmeticFunction Finset

theorem pseudoperfect_mul {d k : ℕ} (hd : d.Pseudoperfect) (hk : 0 < k) :
    (d * k).Pseudoperfect := by
  obtain ⟨hd, s, hs, hsum⟩ := hd
  refine ⟨Nat.mul_pos hd hk, s.image (· * k), ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (hs hx)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv k, Nat.mul_lt_mul_of_pos_right hlt hk⟩
  · rw [sum_image]
    · simpa [Finset.sum_mul] using congrArg (· * k) hsum
    · intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_right hk h

theorem not_abundant_proper {n d : ℕ} (hw : n.Weird)
    (hprim : ∀ t ∈ n.properDivisors, ¬ t.Weird) (hd : d ∈ n.properDivisors) :
    ¬ d.Abundant := by
  intro ha
  by_cases hp : d.Pseudoperfect
  · obtain ⟨k, hk, rfl⟩ := (Nat.mem_properDivisors_iff_exists (by
      rintro rfl
      exact Nat.not_weird_zero hw)).mp hd
    exact hw.2 (pseudoperfect_mul hp (by omega))
  · exact hprim d hd ⟨ha, hp⟩

/-- Adjacent powers bracket the abundance threshold. -/
theorem power_threshold {m p k : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hc : m.Coprime p) (hw : (m * p ^ (k + 1)).Weird)
    (hprim : ∀ d ∈ (m * p ^ (k + 1)).properDivisors, ¬ d.Weird) :
    let s : ℤ := sigma 1 m
    let r : ℤ := 2 * m - (2 * m - s) * p
    0 < r ∧ (p : ℤ) ^ k * r ≤ s ∧ s < (p : ℤ) ^ (k + 1) * r := by
  dsimp only
  have parent : m * p ^ k ∈ (m * p ^ (k + 1)).properDivisors := by
    rw [pow_succ, ← mul_assoc, Nat.mem_properDivisors]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (Nat.mul_pos hm (pow_pos hp.pos _)) hp.one_lt⟩
  have h₀ := not_abundant_proper hw hprim parent
  have h₁ := hw.1
  rw [Nat.abundant_iff_sum_divisors, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right _),
    sigma_one_apply_prime_pow hp, not_lt] at h₀
  rw [Nat.abundant_iff_sum_divisors, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right _),
    sigma_one_apply_prime_pow hp] at h₁
  zify at h₀ h₁
  set s : ℤ := (↑(sigma 1 m) : ℤ)
  let r : ℤ := 2 * m - (2 * m - s) * p
  change 0 < r ∧ _ * r ≤ s ∧ s < _ * r
  have hpos : 0 < (p : ℤ) - 1 := by have := hp.one_lt; omega
  have lo := mul_le_mul_of_nonneg_right h₀ hpos.le
  have hi := mul_lt_mul_of_pos_right h₁ hpos
  rw [mul_assoc s, geom_sum_mul] at lo
  rw [mul_assoc s, geom_sum_mul] at hi
  simp only [pow_succ] at lo hi ⊢
  have hlow : (p : ℤ) ^ k * r ≤ s := by dsimp [r]; nlinarith only [lo]
  have hhigh : s < (p : ℤ) ^ k * p * r := by dsimp [r]; nlinarith only [hi]
  refine ⟨?_, hlow, hhigh⟩
  by_contra! hr
  have hs : 0 ≤ s := by positivity
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr)) (lt_of_le_of_lt hs hhigh)

/-- Once the coprime cofactor is fixed, the repeated prime is determined. -/
theorem prime_from_cofactor {m p k : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hc : m.Coprime p) (hw : (m * p ^ (k + 2)).Weird)
    (hprim : ∀ d ∈ (m * p ^ (k + 2)).properDivisors, ¬ d.Weird) :
    (2 * m - 1) / (2 * m - sigma 1 m) = p := by
  have th := power_threshold hm hp hc hw hprim
  dsimp only at th
  obtain ⟨hpos, _, _⟩ := th
  have parent : m * p ∈ (m * p ^ (k + 2)).properDivisors := by
    have eq : m * p ^ (k + 2) = m * p * p ^ (k + 1) := by ring
    rw [eq, Nat.mem_properDivisors]
    refine ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (Nat.mul_pos hm hp.pos) ?_⟩
    exact one_lt_pow₀ hp.one_lt (by omega)
  have hs := not_abundant_proper hw hprim parent
  have sp : sigma 1 p = 1 + p := by
    simpa [Finset.sum_range_succ] using (sigma_one_apply_prime_pow (i := 1) hp)
  rw [Nat.abundant_iff_sum_divisors, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime hc, sp, not_lt] at hs
  zify at hs
  have hr : 0 < (2 : ℤ) * m - sigma 1 m := by
    nlinarith only [hpos, hs]
  have h₁ : sigma 1 m ≤ 2 * m := by omega
  apply Nat.div_eq_of_lt_le
  · zify [h₁, show 1 ≤ 2 * m by omega]
    nlinarith only [hpos]
  · zify [h₁, show 1 ≤ 2 * m by omega]
    nlinarith only [hs]

/-- The cofactor also determines the exponent, by an integer logarithm. -/
theorem exponent_from_cofactor {m p k : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hc : m.Coprime p) (hw : (m * p ^ (k + 2)).Weird)
    (hprim : ∀ d ∈ (m * p ^ (k + 2)).properDivisors, ¬ d.Weird) :
    let s := sigma 1 m
    let r := 2 * m - (2 * m - s) * p
    Nat.log p (s / r) = k + 1 := by
  dsimp only
  have hdiv : m ∈ (m * p ^ (k + 2)).properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hm (one_lt_pow₀ hp.one_lt (by omega))⟩
  have hs := not_abundant_proper hw hprim hdiv
  rw [Nat.abundant_iff_sum_divisors, ← sigma_one_apply, not_lt] at hs
  let r := 2 * m - (2 * m - sigma 1 m) * p
  obtain ⟨hpos, hlo, hhi⟩ := power_threshold hm hp hc hw hprim
  have h₀ : (2 * m - sigma 1 m) * p < 2 * m := by
    zify [hs]
    omega
  have hr : 0 < r := Nat.sub_pos_of_lt h₀
  apply (Nat.log_eq_iff (Or.inl (Nat.succ_ne_zero k))).mpr
  refine ⟨(Nat.le_div_iff_mul_le hr).mpr ?_, (Nat.div_lt_iff_lt_mul hr).mpr ?_⟩
  · zify [r, hs, h₀.le]
    exact hlo
  · zify [r, hs, h₀.le]
    exact hhi


/-- An almost perfect cofactor cannot occur with an odd prime cube in
a primitive weird number. -/
theorem exclude_almost_perfect {m p k : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hc : m.Coprime p) (hs : sigma 1 m + 1 = 2 * m)
    (hw : (m * p ^ (k + 3)).Weird)
    (hprim : ∀ d ∈ (m * p ^ (k + 3)).properDivisors, ¬ d.Weird) : False := by
  have hprime := prime_from_cofactor (k := k + 1) hm hp hc hw hprim
  have hd : 2 * m - sigma 1 m = 1 := by omega
  have he : 2 * m - 1 = sigma 1 m := by omega
  rw [hd, Nat.div_one, he] at hprime
  have ht := power_threshold (k := k + 2) hm hp hc hw hprim
  dsimp only at ht
  have hpp : p ^ 2 ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
  have hbig : p < p ^ 2 := by nlinarith [hp.one_lt]
  zify at hs hprime hpp hbig
  have hr : (2 : ℤ) * m - (2 * m - (sigma 1 m : ℤ)) * p = 1 := by
    rw [show (2 : ℤ) * m - (sigma 1 m : ℤ) = 1 by omega, one_mul]
    omega
  rw [hr, mul_one] at ht
  omega

/-- A weird multiple with a nonabundant parent retains its last prime
factor, to full multiplicity, in some primitive weird divisor. -/
def H1 : Prop := ∀ n p : ℕ, p.Prime → p ^ 3 ∣ n →
    n.Weird → ¬ (n / p).Abundant →
    ∃ d : ℕ, d ∣ n ∧ p ^ 3 ∣ d ∧ d.Weird ∧ ∀ t ∈ d.properDivisors, ¬ t.Weird

/-- Find a cofactor whose candidate has a divisor-sum excess which
cannot be made from its proper divisors. -/
def H2 : Prop := ∃ m : ℕ, 0 < m ∧
    let p := (2 * m - 1) / (2 * m - sigma 1 m)
    let r := 2 * m - (2 * m - sigma 1 m) * p
    let k := Nat.log p (sigma 1 m / r) - 2
    let n := m * p ^ (k + 3)
    p.Prime ∧ Odd p ∧ m.Coprime p ∧ ¬ (m * p ^ (k + 2)).Abundant ∧
      2 * n < sigma 1 n ∧
      ∀ s ⊆ n.properDivisors, ∑ d ∈ s, d ≠ sigma 1 n - 2 * n

theorem descent : H1 := by
  classical
  intro n p hp hcube hw hparent
  have hex : ∃ d : ℕ, d ∣ n ∧ d.Weird := ⟨n, dvd_rfl, hw⟩
  let d := Nat.find hex
  obtain ⟨hdn, hdw⟩ := Nat.find_spec hex
  change d ∣ n at hdn
  change d.Weird at hdw
  refine ⟨d, hdn, ?_, hdw, ?_⟩
  · obtain ⟨u, hu⟩ := hdn
    have hpu : ¬ p ∣ u := by
      rintro ⟨v, rfl⟩
      have hv : v ≠ 0 := by rintro rfl; simp_all [Nat.not_weird_zero]
      have hn : n / p = v * d := by rw [hu, show d * (p*v) = v*d*p by ring,
        Nat.mul_div_cancel _ hp.pos]
      exact hparent (hn ▸ hdw.1.mul_left hv)
    exact ((hp.coprime_iff_not_dvd.mpr hpu).pow_left 3).dvd_of_dvd_mul_right (hu ▸ hcube)
  · intro t ht htw
    obtain ⟨htd, hlt⟩ := Nat.mem_properDivisors.mp ht
    exact (Nat.find_min hex hlt) ⟨htd.trans hdn, htw⟩

/-- Every primitive witness passes the cofactor search. -/
theorem search_of_witness (h : type_of% @OMA.S_mo_506281.main) : H2 := by
  classical
  obtain ⟨p, n, hp, ho, hn, hcube, hw, hprim⟩ := h
  obtain ⟨e, m, hcop, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hc := hp.coprime_iff_not_dvd.mpr hcop
  have hpe : p^3 ∣ p^e := (hc.pow_left 3).dvd_of_dvd_mul_right (heq ▸ hcube)
  have he : 3 ≤ e := (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (Nat.le_of_dvd (pow_pos hp.pos _) hpe)
  obtain ⟨k, hk⟩ : ∃ k, e = k+3 := ⟨e-3, by omega⟩
  subst e
  rw [mul_comm] at heq
  subst n
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    simp [hz] at hn
  have hq := prime_from_cofactor (k := k+1) hm hp hc.symm hw hprim
  have hlog := exponent_from_cofactor (k := k+1) hm hp hc.symm hw hprim
  refine ⟨m, hm, ?_⟩
  dsimp only
  rw [hq, hlog, show k + 1 + 1 - 2 = k by omega]
  have hdiv : m * p ^ (k+2) ∈ (m * p ^ (k+3)).properDivisors := by
    rw [pow_succ p (k+2), ← mul_assoc, Nat.mem_properDivisors]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (Nat.mul_pos hm (pow_pos hp.pos _)) hp.one_lt⟩
  have ha := hw.1
  rw [Nat.abundant_iff_sum_divisors, ← sigma_one_apply] at ha
  refine ⟨hp, ho, hc.symm, not_abundant_proper hw hprim hdiv, ha, ?_⟩
  intro s hs hsum
  let v := m * p ^ (k+3)
  change _ = sigma 1 v - 2*v at hsum
  apply hw.2
  refine ⟨hn, v.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have H := Finset.sum_sdiff hs (f := id)
  have H' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := v)
  rw [← sigma_one_apply] at H'
  change 2*v < sigma 1 v at ha
  change s ⊆ v.properDivisors at hs
  change ∑ d ∈ v.properDivisors \ s, d = v
  change (∑ d ∈ v.properDivisors \ s, d) + (∑ d ∈ s, d) = ∑ d ∈ v.properDivisors, d at H
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_506281.main := by
  classical
  intro h₁ h₂
  obtain ⟨m, hm, hp, ho, hc, hpar, ha, hgap⟩ := h₂
  let p := (2 * m - 1) / (2 * m - sigma 1 m)
  let r := 2 * m - (2 * m - sigma 1 m) * p
  let k := Nat.log p (sigma 1 m / r) - 2
  let n := m * p ^ (k + 3)
  change p.Prime at hp
  change Odd p at ho
  change 2 * n < sigma 1 n at ha
  change ∀ s ⊆ n.properDivisors, ∑ d ∈ s, d ≠ sigma 1 n - 2*n at hgap
  have hn : 0 < n := Nat.mul_pos hm (pow_pos hp.pos _)
  have hpa : ¬ (n/p).Abundant := by
    simpa [n, pow_succ p (k+2), ← mul_assoc, Nat.mul_div_cancel _ hp.pos] using hpar
  have hweird : n.Weird := by
    refine ⟨?_, ?_⟩
    · rwa [Nat.abundant_iff_sum_divisors, ← sigma_one_apply]
    · rintro ⟨_, s, hs, hsum⟩
      apply hgap (n.properDivisors \ s) Finset.sdiff_subset
      have H := Finset.sum_sdiff hs (f := id)
      have H' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
      rw [← sigma_one_apply] at H'
      simp only [id_eq] at H
      omega
  have hcube : p ^ 3 ∣ n := by
    refine ⟨m * p ^ k, ?_⟩
    dsimp [n]
    ring
  obtain ⟨d, _, hcd, hd, hmin⟩ := h₁ n p hp hcube hweird hpa
  exact ⟨p, d, hp, ho, hd.pos, hcd, hd, hmin⟩

theorem search_iff : H2 ↔ (type_of% @OMA.S_mo_506281.main) :=
  ⟨main descent, search_of_witness⟩

end OMA.R_mo_506281_R1
