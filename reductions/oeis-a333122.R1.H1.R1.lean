import OMAReductions.R_oeis_a333122_R1
import Mathlib
import Mathlib

-- Credit: @pRizz

/-!
# Prefix estimates for the dyadic sextuple count

Lower and upper prefix estimates at the Hardy–Littlewood scale yield
enough true prime sextuples in each sufficiently large dyadic block.
The constants are chosen with slack relative to the predicted sextuple
constant in the k parameter.
-/

namespace OMA.R_oeis_a333122_R1_H1_R1

open Filter Finset

/-- Outside the prime wheel, one of the terms must be a power of seven. -/
theorem off_wheel_power {k : ℕ}
    (h : ∀ r ∈ ([7, 11, 13, 17, 19, 23] : List ℕ), IsPrimePow (30 * k + r))
    (hk : k % 7 ≠ 3) :
    ∃ e : ℕ, 0 < e ∧
      ((e % 4 = 1 ∧ 30 * k + 7 = 7 ^ e) ∨
        (e % 4 = 2 ∧ 30 * k + 19 = 7 ^ e) ∨
        (e % 4 = 3 ∧ 30 * k + 13 = 7 ^ e)) := by
  have table : ∀ a : Fin 7, a.val ≠ 3 → ∃ r : Fin 24,
      r.val ∈ ([7, 11, 13, 17, 19, 23] : List ℕ) ∧ 7 ∣ 30 * a.val + r.val := by decide
  obtain ⟨r, hr, hdiv⟩ := table ⟨k % 7, Nat.mod_lt _ (by decide)⟩ hk
  have h7 : 7 ∣ 30 * k + r.val := by
    change 7 ∣ 30 * (k % 7) + r.val at hdiv
    omega
  obtain ⟨p, e, hp, hpow⟩ := (isPrimePow_iff_pow_succ (30 * k + r.val)).mp (h r.val hr)
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have hprime : (7 : ℕ).Prime := by decide
  have hdiv' : 7 ∣ p ^ (e + 1) := hpow.symm ▸ h7
  have hbase : p = 7 :=
    ((Nat.prime_dvd_prime_iff_eq hprime hp').mp (hprime.dvd_of_dvd_pow hdiv')).symm
  subst p
  have hperiod : 7 ^ (e + 1) ≡ 7 ^ ((e + 1) % 4) [MOD 30] := by
    have hm : 7 ^ (4 * ((e + 1) / 4)) ≡ 1 [MOD 30] := by
      rw [pow_mul]
      simpa using (show (7 : ℕ) ^ 4 ≡ 1 [MOD 30] by decide).pow ((e + 1) / 4)
    calc
      7 ^ (e + 1) = 7 ^ ((e + 1) % 4) * 7 ^ (4 * ((e + 1) / 4)) := by
        rw [← pow_add, Nat.mod_add_div]
      _ ≡ 7 ^ ((e + 1) % 4) [MOD 30] := by simpa using hm.mul_left (7 ^ ((e + 1) % 4))
  rw [hpow] at hperiod
  have he : (e + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
  refine ⟨e + 1, by omega, ?_⟩
  have hres : r.val = 7 ^ ((e + 1) % 4) % 30 := by
    change (30 * k + r.val) % 30 = _ at hperiod
    omega
  interval_cases he' : (e + 1) % 4
  · norm_num [he'] at hres
    simp [hres] at hr
  · norm_num [he'] at hres
    exact Or.inl ⟨rfl, by simpa [hres] using hpow.symm⟩
  · norm_num [he'] at hres
    exact Or.inr (Or.inl ⟨rfl, by simpa [hres] using hpow.symm⟩)
  · norm_num [he'] at hres
    exact Or.inr (Or.inr ⟨rfl, by simpa [hres] using hpow.symm⟩)

/-- Logarithmic factors are negligible even when the block is parametrized by t^6. -/
private theorem log_small :
    ∀ᶠ t : ℕ in atTop, (Real.log ((t : ℝ) ^ 6)) ^ 6 < 100 * (t : ℝ) := by
  have ho := isLittleO_log_rpow_rpow_atTop (s := 1) 6 (by norm_num)
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (ho.bound (show 0 < (1 / 46656 : ℝ) by norm_num))
  filter_upwards [hh, eventually_ge_atTop (2 : ℕ)] with t ht ht₂
  have htp : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hlog : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht₁
  have heq : (Real.log (t : ℝ)) ^ (6 : ℝ) = (Real.log (t : ℝ)) ^ (6 : ℕ) :=
    Real.rpow_natCast _ 6
  rw [heq, Real.rpow_one, Real.norm_of_nonneg (pow_nonneg hlog 6),
    Real.norm_of_nonneg htp.le] at ht
  rw [Real.log_pow, Nat.cast_ofNat, mul_pow]
  linarith

/-- The six forbidden residues are distinct modulo every prime at least eleven. -/
theorem six_roots (p : ℕ) [NeZero p] [Fact p.Prime] (hp : 11 ≤ p) :
    ((univ : Finset (ZMod p)).filter fun k =>
      ∃ d ∈ ([97, 101, 103, 107, 109, 113] : List ℕ), (210 : ZMod p) * k + d = 0).card = 6 := by
  classical
  have pprime : p.Prime := Fact.out
  have h210 : (210 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 210 p).mp (by simpa using hz)
    rw [show (210 : ℕ) = 2*3*5*7 by decide] at hd
    simp only [pprime.dvd_mul] at hd
    rcases hd with ((h | h) | h) | h
    · exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h)
    · exact (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide) h)
    · exact (by omega : ¬ p ≤ 5) (Nat.le_of_dvd (by decide) h)
    · exact (by omega : ¬ p ≤ 7) (Nat.le_of_dvd (by decide) h)
  let D : Finset ℕ := {97,101,103,107,109,113}
  let root (d : ℕ) : ZMod p := -(d : ZMod p) / 210
  have hbds (d : ℕ) (hd : d ∈ D) : 97 ≤ d ∧ d ≤ 113 ∧ d % 2 = 1 := by
    simp only [D, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (pprime.eq_two_or_odd'.resolve_left (by omega))
  have cast_eq (a b : ℕ) (ha : a ∈ D) (hb : b ∈ D)
      (hab : a ≤ b) (hc : (a : ZMod p) = (b : ZMod p)) : a = b := by
    have ha' := hbds a ha
    have hb' := hbds b hb
    have hd := (Nat.modEq_iff_dvd' hab).mp ((ZMod.natCast_eq_natCast_iff a b p).mp hc)
    obtain ⟨t, ht⟩ := hd
    have htl : t ≤ 1 := by
      by_contra! hlarge
      have hge := Nat.mul_le_mul_left p (show 2 ≤ t by omega)
      omega
    interval_cases t
    · rw [mul_zero] at ht
      omega
    · rw [mul_one] at ht
      omega
  have hinj : Set.InjOn root D := by
    intro a ha b hb heq
    have hm := congrArg (fun z : ZMod p => z * 210) heq
    have hc : (a : ZMod p) = (b : ZMod p) := by
      simpa only [root, div_mul_cancel₀ _ h210, neg_inj] using hm
    rcases le_total a b with hab | hba
    · exact cast_eq a b ha hb hab hc
    · exact (cast_eq b a hb ha hba hc.symm).symm
  have hform (k : ZMod p) (d : ℕ) : (210 : ZMod p) * k + d = 0 ↔ root d = k := by
    change _ ↔ -(d : ZMod p) / 210 = k
    rw [div_eq_iff h210]
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h
  have hset : (univ.filter fun k : ZMod p =>
      ∃ d ∈ ([97,101,103,107,109,113] : List ℕ), (210 : ZMod p) * k + d = 0) = D.image root := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_image, hform]
    simp [D, List.mem_cons, List.not_mem_nil, or_false]
  rw [hset, card_image_of_injOn hinj]
  decide

open Classical

/-- A prefix lower bound at the upper end of the block. -/
def H1 : Prop :=
  ∀ᶠ t : ℕ in atTop,
    700 * (t : ℝ) ^ 6 / (Real.log ((t : ℝ) ^ 6)) ^ 6 ≤
      (((range (2 * t ^ 6 + 1)).filter fun k =>
        ∀ r ∈ ([7, 11, 13, 17, 19, 23] : List ℕ), Nat.Prime (30 * k + r)).card : ℝ)

/-- A prefix upper bound below the lower end of the block. -/
def H2 : Prop :=
  ∀ᶠ t : ℕ in atTop,
    (((range (t ^ 6)).filter fun k =>
      ∀ r ∈ ([7, 11, 13, 17, 19, 23] : List ℕ), Nat.Prime (30 * k + r)).card : ℝ) ≤
      600 * (t : ℝ) ^ 6 / (Real.log ((t : ℝ) ^ 6)) ^ 6

theorem main : H1 → H2 → OMA.R_oeis_a333122_R1.H1 := by
  intro lower upper B
  have hB := eventually_ge_atTop (max B 2)
  obtain ⟨t, hall⟩ := (((lower.and upper).and log_small).and hB).exists
  rcases hall with ⟨⟨⟨hlo, hhi⟩, hsmall⟩, ht⟩
  have htB : B ≤ t := (le_max_left _ _).trans ht
  have ht₂ : 2 ≤ t := (le_max_right _ _).trans ht
  have ht₁ : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  let P := fun k : ℕ => ∀ r ∈ ([7, 11, 13, 17, 19, 23] : List ℕ), Nat.Prime (30*k+r)
  let A := (range (2 * t ^ 6 + 1)).filter P
  let L := (range (t ^ 6)).filter P
  let C := (Icc (t ^ 6) (2 * t ^ 6)).filter P
  let D : ℝ := (Real.log ((t : ℝ) ^ 6)) ^ 6
  have hD : 0 < D := pow_pos (Real.log_pos (one_lt_pow₀ ht₁ (by decide))) 6
  change 700 * (t : ℝ) ^ 6 / D ≤ (A.card : ℝ) at hlo
  change (L.card : ℝ) ≤ 600 * (t : ℝ) ^ 6 / D at hhi
  have hleft : A.filter (fun k => k < t ^ 6) = L := by
    ext k
    constructor
    · intro hk
      obtain ⟨ha, hkl⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr hkl, (mem_filter.mp ha).2⟩
    · intro hk
      obtain ⟨hkr, hkp⟩ := mem_filter.mp hk
      have hkl := mem_range.mp hkr
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hkp⟩, hkl⟩
  have hright : A.filter (fun k => ¬ k < t ^ 6) = C := by
    ext k
    constructor
    · intro hk
      obtain ⟨ha, hkl⟩ := mem_filter.mp hk
      obtain ⟨hkr, hkp⟩ := mem_filter.mp ha
      exact mem_filter.mpr
        ⟨mem_Icc.mpr ⟨le_of_not_gt hkl, Nat.lt_succ_iff.mp (mem_range.mp hkr)⟩, hkp⟩
    · intro hk
      obtain ⟨hki, hkp⟩ := mem_filter.mp hk
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hki
      exact mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hhi), hkp⟩, not_lt_of_ge hlo⟩
  have hcard : L.card + C.card = A.card := by
    rw [← hleft, ← hright]
    exact card_filter_add_card_filter_not _
  have hcardR : (L.card : ℝ) + C.card = A.card := by exact_mod_cast hcard
  have hlarge : 100 * (t : ℝ) ^ 6 / D ≤ (C.card : ℝ) := by
    calc
      _ = 700 * (t : ℝ) ^ 6 / D - 600 * (t : ℝ) ^ 6 / D := by ring
      _ ≤ _ := by linarith only [hlo, hhi, hcardR]
  have hstrict : (t : ℝ) ^ 5 < 100 * (t : ℝ) ^ 6 / D := by
    apply (lt_div_iff₀ hD).mpr
    calc
      _ < (t : ℝ) ^ 5 * (100 * t) := mul_lt_mul_of_pos_left hsmall (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hC : t ^ 5 < C.card := by exact_mod_cast hstrict.trans_le hlarge
  refine ⟨t, htB, hC.trans_le (card_le_card ?_)⟩
  intro k hk
  obtain ⟨hki, hkp⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hki, fun r hr => (hkp r hr).isPrimePow⟩

end OMA.R_oeis_a333122_R1_H1_R1
