import FormalConjectures.ErdosProblems.«770»
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Elementary restrictions on bad primes in Erdős 770 (iii)

The gcd, largest-prime and product-counting lemmas adapt the merged work
of @senamakel in R1 (PR #1280). We handle all `r ≤ P(n)^2` by
pigeonholing multiples into intervals of length `P(n)`. This expresses every
residue is a signed ratio of two small integers. The remaining primes
are separated into index two and higher-index cases. Chebyshev's
bound gives the original implication outright for fixed exponents above 1/2.
-/

namespace OMA.R_Erdos770_erdos_770_parts_iii_R3

open Filter Finset Erdos770

lemma two_mem_P_set (n : ℕ) : 2 ∈ {m : ℕ | m.Prime ∧ m - 1 ∣ n} :=
  ⟨Nat.prime_two, by simp⟩

lemma P_set_bddAbove {n : ℕ} (hn : 1 ≤ n) : BddAbove {m : ℕ | m.Prime ∧ m - 1 ∣ n} :=
  ⟨n + 1, fun m hm => by have := Nat.le_of_dvd hn hm.2; omega⟩

lemma P_mem {n : ℕ} (hn : 1 ≤ n) :
    (sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}).Prime ∧ sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} - 1 ∣ n :=
  Nat.sSup_mem ⟨2, two_mem_P_set n⟩ (P_set_bddAbove hn)

lemma le_P {n m : ℕ} (hn : 1 ≤ n) (hm : m.Prime) (hd : m - 1 ∣ n) :
    m ≤ sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} :=
  le_csSup (P_set_bddAbove hn) ⟨hm, hd⟩

/-- `r ∣ aⁿ - 1` (natural subtraction) is `aⁿ = 1` in `ZMod r`, for `a ≥ 1`. -/
lemma dvd_pow_sub_one_iff {r a n : ℕ} (ha : 1 ≤ a) :
    r ∣ a ^ n - 1 ↔ (a : ZMod r) ^ n = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ ha)]
  push_cast
  exact sub_eq_zero

lemma dvd_gcdUpTo_iff {d n M : ℕ} :
    d ∣ ((Finset.Icc 2 M).image fun i => (i ^ n - 1)).gcd id ↔
      ∀ i, 2 ≤ i → i ≤ M → d ∣ i ^ n - 1 := by
  constructor
  · intro hd i hi hiM
    exact hd.trans (Finset.gcd_dvd (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hi, hiM⟩)))
  · intro hd
    apply Finset.dvd_gcd
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    rw [Finset.mem_Icc] at hi
    exact hd i hi.1 hi.2

/-- `P n ≤ h n`: every `i` with `2 ≤ i < P n` has `P n ∣ iⁿ - 1`. -/
theorem P_le_h {n : ℕ} (hn : 1 ≤ n) :
    ((sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} : ℕ) : ℕ∞) ≤ h n := by
  unfold h
  refine le_sInf ?_
  rintro m ⟨-, hg⟩
  induction m using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    simp only [ENat.toNat_natCast] at hg
    rw [Nat.cast_le]
    by_contra hlt
    push Not at hlt
    obtain ⟨hp, hd⟩ := P_mem hn
    generalize sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} = p at hp hd hlt ⊢
    have := Fact.mk hp
    have hdiv : p ∣ ((Finset.Icc 2 m).image fun i => (i ^ n - 1)).gcd id := by
      rw [dvd_gcdUpTo_iff]
      intro i hi him
      rw [dvd_pow_sub_one_iff (by omega)]
      have hi0 : (i : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      obtain ⟨t, ht⟩ := hd
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hi0, one_pow]
    rw [hg] at hdiv
    exact hp.one_lt.ne' (Nat.dvd_one.1 hdiv)

/-- If `gcd(2ⁿ - 1, …, Mⁿ - 1) = 1` with `M > 2`, then `h n ≤ M`. -/
theorem h_le_of_gcd {n M : ℕ} (hM : 2 < M)
    (hg : ((Finset.Icc 2 M).image fun i => (i ^ n - 1)).gcd id = 1) : h n ≤ M :=
  sInf_le ⟨by exact_mod_cast hM, by simpa using hg⟩

/- ## The bad prime and the two bounds on it -/

theorem exists_bad_prime {n M : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M)
    (hg : ((Finset.Icc 2 M).image fun i => (i ^ n - 1)).gcd id ≠ 1) :
    ∃ r, r.Prime ∧ M < r ∧ r ≤ 2 ^ n - 1 ∧ ∀ i, 2 ≤ i → i ≤ M → r ∣ i ^ n - 1 := by
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hg
  have hdvd := dvd_gcdUpTo_iff.1 hrd
  refine ⟨r, hr, ?_, ?_, hdvd⟩
  · by_contra hle
    push Not at hle
    have h1 := hdvd r hr.two_le hle
    have h2 : r ∣ r ^ n := dvd_pow_self r (by omega)
    have h3 := Nat.dvd_sub h2 h1
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hr.pos)] at h3
    exact hr.one_lt.ne' (Nat.dvd_one.1 h3)
  · have h1 := hdvd 2 le_rfl hM
    have : 0 < 2 ^ n - 1 := by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega
    exact Nat.le_of_dvd this h1

/-- The counting bound: `(π K).choose j ≤ n` when `K ≤ M` and `K ^ j < r`. -/
theorem choose_le_of_bad {n M r : ℕ} (hn : 1 ≤ n) (hr : r.Prime)
    (hdvd : ∀ i, 2 ≤ i → i ≤ M → r ∣ i ^ n - 1) (K j : ℕ) (hKM : K ≤ M) (hKj : K ^ j < r) :
    (Nat.primeCounting K).choose j ≤ n := by
  classical
  have := Fact.mk hr
  rw [← Nat.primesLE_card_eq_primeCounting, ← Finset.card_powersetCard]
  set A := (Nat.primesLE K).powersetCard j
  let f : Finset ℕ → ZMod r := fun T => ((∏ p ∈ T, p : ℕ) : ZMod r)
  have hprime : ∀ T ∈ A, ∀ p ∈ T, p.Prime ∧ p ≤ K := fun T hT p hp => by
    rw [Finset.mem_powersetCard] at hT
    exact (Nat.mem_primesLE.1 (hT.1 hp)).symm
  have hlt : ∀ T ∈ A, ∏ p ∈ T, p < r := fun T hT => by
    have hc := (Finset.mem_powersetCard.1 hT).2
    calc ∏ p ∈ T, p ≤ K ^ T.card := Finset.prod_le_pow_card T id K fun p hp => (hprime T hT p hp).2
      _ = K ^ j := by rw [hc]
      _ < r := hKj
  have hmaps : ∀ T ∈ A, f T ∈ (Polynomial.nthRoots n (1 : ZMod r)).toFinset := fun T hT => by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]
    simp only [f, Nat.cast_prod]
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro p hp
    obtain ⟨hpp, hpK⟩ := hprime T hT p hp
    exact (dvd_pow_sub_one_iff hpp.one_lt.le).1 (hdvd p hpp.two_le (hpK.trans hKM))
  have hinj : Set.InjOn f A := fun T hT T' hT' hTT' => by
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ r).1 hTT'
    rw [Nat.mod_eq_of_lt (hlt T hT), Nat.mod_eq_of_lt (hlt T' hT')] at h1
    have := congrArg Nat.primeFactors h1
    rwa [Nat.primeFactors_prod fun p hp => (hprime T hT p hp).1,
      Nat.primeFactors_prod fun p hp => (hprime T' hT' p hp).1] at this
  calc A.card ≤ (Polynomial.nthRoots n (1 : ZMod r)).toFinset.card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ Multiset.card (Polynomial.nthRoots n (1 : ZMod r)) := Multiset.toFinset_card_le _
    _ ≤ n := Polynomial.card_nthRoots n 1


private theorem cast_root_of_small {n p r a : ℕ} (ha : 0 < a) (hap : a ≤ p)
    (hdvd : ∀ i, 2 ≤ i → i ≤ p → r ∣ i ^ n - 1) :
    (a : ZMod r) ^ n = 1 := by
  by_cases ha0 : a = 1
  · subst a
    simp
  · exact (dvd_pow_sub_one_iff ha).mp (hdvd a (by omega) hap)

/-- When the modulus is at most the square of the cutoff, each
nonzero residue is a signed ratio of positive integers at most the cutoff. -/
private theorem all_roots_of_small_modulus {n p r : ℕ} (hr : r.Prime) (hp : 0 < p)
    (hpr : p < r) (hrp : r ≤ p * p) (hne : Even n)
    (hdvd : ∀ i, 2 ≤ i → i ≤ p → r ∣ i ^ n - 1) :
    ∀ x : ZMod r, x ≠ 0 → x ^ n = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  intro x hx
  let v (i : Fin (p + 1)) : ℕ := ((i.val : ZMod r) * x).val
  let box (i : Fin (p + 1)) : Fin p :=
    ⟨v i / p, (Nat.div_lt_iff_lt_mul hp).mpr ((ZMod.val_lt _).trans_le hrp)⟩
  obtain ⟨i, j, hij, hbox⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt box (by simp)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i (Ne.symm hij) hbox.symm (by
      have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega)
  have hdiv : v i / p = v j / p := congrArg Fin.val hbox
  have hd₁ := Nat.mod_add_div (v i) p
  have hd₂ := Nat.mod_add_div (v j) p
  rw [hdiv] at hd₁
  have hm₁ := Nat.mod_lt (v i) hp
  have hm₂ := Nat.mod_lt (v j) hp
  have hvi : ((v i : ℕ) : ZMod r) = (i.val : ZMod r) * x :=
    ZMod.natCast_zmod_val _
  have hvj : ((v j : ℕ) : ZMod r) = (j.val : ZMod r) * x :=
    ZMod.natCast_zmod_val _
  have hnum : (j.val - i.val : ℕ) ≤ p := by omega
  have hpos : 0 < j.val - i.val := by omega
  have hab : ((j.val - i.val : ℕ) : ZMod r) * x = (v j : ZMod r) - v i := by
    rw [Nat.cast_sub hlt.le, sub_mul, hvi, hvj]
  have hroot := cast_root_of_small hpos hnum hdvd
  have hpow : ((j.val - i.val : ℕ) : ZMod r) ^ n * x ^ n = x ^ n := by rw [hroot, one_mul]
  have hneq : v i ≠ v j := by
    intro he
    have he' : ((j.val - i.val : ℕ) : ZMod r) * x = 0 := by
      simpa [he] using hab
    have hz := (mul_eq_zero.mp he').resolve_right hx
    have hD := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have := Nat.le_of_dvd hpos hD
    omega
  rcases lt_or_gt_of_ne hneq with huv | huv
  · have hs := cast_root_of_small (show 0 < v j - v i by omega)
      (show v j - v i ≤ p by omega) hdvd
    rw [Nat.cast_sub huv.le, ← hab, mul_pow, hpow] at hs
    exact hs
  · have hs := cast_root_of_small (show 0 < v i - v j by omega)
      (show v i - v j ≤ p by omega) hdvd
    have hneg : (v i : ZMod r) - v j = -(((j.val - i.val : ℕ) : ZMod r) * x) := by
      rw [hab, neg_sub]
    rw [Nat.cast_sub huv.le, hneg, hne.neg_pow, mul_pow, hpow] at hs
    exact hs

theorem bad_prime_gt_square {n p r : ℕ} (hn : 1 ≤ n) (hp : p = (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n} : ℕ))
    (hp3 : 3 ≤ p) (hr : r.Prime) (hpr : p < r)
    (hdvd : ∀ i, 2 ≤ i → i ≤ p → r ∣ i ^ n - 1) :
    p ^ 2 < r := by
  by_contra! hsmall
  have hpar : p.Prime ∧ p - 1 ∣ n := hp ▸ P_mem hn
  have hodd := hpar.1.odd_of_ne_two (by omega)
  have hne : Even n := by
    obtain ⟨a, ha⟩ := hodd
    have h₂ : 2 ∣ p - 1 := ⟨a, by omega⟩
    exact even_iff_two_dvd.mpr (h₂.trans hpar.2)
  have hall := all_roots_of_small_modulus hr (by omega) hpr (by simpa [pow_two] using hsmall)
    hne hdvd
  let : Fact r.Prime := ⟨hr⟩
  have hrdiv : r - 1 ∣ n := by
    have hexp : Monoid.exponent (ZMod r)ˣ ∣ n :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun x => Units.ext (hall x x.ne_zero)
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units] at hexp
    exact hexp
  have hmax := le_P hn hr hrdiv
  exact hpr.not_ge (hp.symm ▸ hmax)

/-- The two-prime products lie in the common root set for exponents n and r−1. -/
theorem choose_two_le_gcd_of_bad {n p r : ℕ} (hn : 1 ≤ n) (hr : r.Prime)
    (hpr : p < r) (hsq : p ^ 2 < r)
    (hdvd : ∀ i, 2 ≤ i → i ≤ p → r ∣ i ^ n - 1) :
    (Nat.primeCounting p).choose 2 ≤ Nat.gcd n (r - 1) := by
  let : Fact r.Prime := ⟨hr⟩
  refine choose_le_of_bad (Nat.gcd_pos_of_pos_left _ (by omega)) hr ?_ p 2 le_rfl hsq
  intro i hi hip
  apply (dvd_pow_sub_one_iff (by omega)).mpr
  have hiz : (i : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact (hip.trans_lt hpr).not_ge (Nat.le_of_dvd (by omega) hd)
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr (cast_root_of_small (by omega) hip hdvd))
    (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hiz)))

theorem h_eq_of_choose_gt {n : ℕ} (hn : 1 ≤ n) (hp : 3 ≤ (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n} : ℕ))
    (hcount : n < (Nat.primeCounting (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n})).choose 2) :
    h n = (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n} : ℕ) := by
  apply le_antisymm _ (P_le_h hn)
  apply h_le_of_gcd (by omega : 2 < (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n} : ℕ))
  by_contra hg
  obtain ⟨r, hr, hpr, _, hdvd⟩ := exists_bad_prime hn (by omega : 2 ≤ (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n} : ℕ)) hg
  have hsq := bad_prime_gt_square hn rfl hp hr hpr hdvd
  exact hcount.not_ge (choose_le_of_bad hn hr hdvd (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n}) 2 le_rfl hsq)

private theorem eventually_choose_two_ge_rpow {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∀ᶠ k : ℕ in atTop,
      (k : ℝ) ^ (2 * α) ≤ ((Nat.primeCounting k).choose 2 : ℝ) := by
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < 1 - α by linarith)).bound
    (show (0 : ℝ) < 1 / 16 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, eventually_ge_atTop 8]
    with k hlog hk
  have hk₈ : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hk₁ : (1 : ℝ) ≤ k := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hk₁), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hk₀.le _)] at hlog
  have hle : (k : ℝ) ^ (1 - α) ≤ k := by
    simpa using Real.rpow_le_rpow_of_exponent_le hk₁ (show 1 - α ≤ 1 by linarith)
  have hlog₂ : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog_add : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) / 4 := by
    have hc := Real.log_le_log (show 0 < (k : ℝ) + 1 by positivity)
      (show (k : ℝ) + 1 ≤ (k : ℝ) * 2 by linarith)
    rw [Real.log_mul hk₀.ne' (by norm_num)] at hc
    linarith
  have hC : (k : ℝ) / 4 ≤ (Nat.primeCounting k : ℝ) * Real.log k := by
    have hc := (Chebyshev.psi_ge k).trans (Chebyshev.psi_le_primeCounting_mul_log k)
    have h₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left h₂ hk₀.le]
  let q : ℝ := Nat.primeCounting k
  have hC' := hC.trans (mul_le_mul_of_nonneg_left hlog (show 0 ≤ q by positivity))
  have hprod : (k : ℝ) ^ α * (k : ℝ) ^ (1 - α) = k := by
    rw [← Real.rpow_add hk₀, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have hq : 4 * (k : ℝ) ^ α ≤ q := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hk₀ (1 - α))).mp
    rw [mul_assoc, hprod]
    change (k : ℝ) / 4 ≤ q * (1 / 16 * (k : ℝ) ^ (1 - α)) at hC'
    linarith
  have hs : (1 : ℝ) ≤ (k : ℝ) ^ α := Real.one_le_rpow hk₁ hα.le
  have hq₂ : (2 : ℝ) ≤ q := by linarith
  have hsq := mul_self_le_mul_self (show 0 ≤ 4 * (k : ℝ) ^ α by positivity) hq
  rw [Nat.cast_choose_two, mul_comm (2 : ℝ) α, Real.rpow_mul hk₀.le]
  norm_num only [Real.rpow_two]
  change ((k : ℝ) ^ α) ^ 2 ≤ q * (q - 1) / 2
  nlinarith [mul_nonneg (show 0 ≤ q by positivity) (show 0 ≤ q - 2 by linarith)]

/-- The original implication holds unconditionally for every fixed ε > 1/2. -/
theorem eventual_h_eq_of_exponent_gt_half {ε : ℝ} (hε : 1 / 2 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ε < (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n} : ℕ) → h n = (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n} : ℕ) := by
  have hε₀ : 0 < ε := by linarith
  let α : ℝ := (2 * ε)⁻¹
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₁ : α < 1 := by
    dsimp [α]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_choose_two_ge_rpow hα hα₁)
  have hbig : ∀ᶠ n : ℕ in atTop, (max M 2 : ℕ) ≤ (n : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε₀).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hbig, eventually_ge_atTop 1] with n hn hn₁ hp
  have hMp : M ≤ (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n} : ℕ) := by
    have h : (M : ℝ) ≤ (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n} : ℕ) :=
      (Nat.cast_le.mpr (le_max_left _ _)).trans (hn.trans hp.le)
    exact_mod_cast h
  have hp₃ : 3 ≤ (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n} : ℕ) := by
    have h : (2 : ℝ) < (sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n} : ℕ) :=
      (Nat.cast_le.mpr (le_max_right _ _)).trans_lt (hn.trans_lt hp)
    exact_mod_cast h
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) _) hp
    (show 0 < 2 * α by positivity)
  rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ)),
    show ε * (2 * α) = 1 by dsimp [α]; field_simp, Real.rpow_one] at hpow
  exact h_eq_of_choose_gt hn₁ hp₃ (by exact_mod_cast hpow.trans_le (hM _ hMp))

/-- At index two the n-th power condition is exactly quadratic residuosity. -/
theorem isSquare_iff_pow_eq_one_of_index_two {n r : ℕ} (hr : r.Prime)
    (h₂ : r - 1 ∣ 2 * n) (h₁ : ¬r - 1 ∣ n) (x : ZMod r) (hx : x ≠ 0) :
    IsSquare x ↔ x ^ n = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hd : 0 < r - 1 := by have := hr.two_le; omega
  have hmod₀ : 0 < n % (r - 1) := by
    by_contra! hn
    exact h₁ (Nat.dvd_of_mod_eq_zero (by omega))
  have hmodlt := Nat.mod_lt n hd
  have hmod₂ : (2 * (n % (r - 1))) % (r - 1) = 0 := by
    simpa using Nat.mod_eq_zero_of_dvd h₂
  have hle := Nat.le_of_dvd (by omega : 0 < 2 * (n % (r - 1)))
    (Nat.dvd_of_mod_eq_zero hmod₂)
  rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)] at hmod₂
  have hhalf : n % (r - 1) = r / 2 := by omega
  have hn := Nat.mod_add_div n (r - 1)
  have hpow : x ^ n = x ^ (n % (r - 1)) := by
    conv_lhs => rw [← hn]
    rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]
  rw [hpow, hhalf]
  exact ZMod.euler_criterion r hx

/-- The index-two case reduces to a small quadratic nonresidue. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
  let p := sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n}
  (n : ℝ) ^ ε < p →
    ∀ r : ℕ, r.Prime → p ^ 2 < r → r ≤ 2 ^ n - 1 →
      (Nat.primeCounting p).choose 2 ≤ Nat.gcd n (r - 1) → r - 1 ∣ 2 * n →
      ∃ i : ℕ, i.Prime ∧ i ≤ p ∧ ¬IsSquare (i : ZMod r)

/-- The remaining subgroups have index at least three. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
  let p := sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n}
  (n : ℝ) ^ ε < p →
    ∀ r : ℕ, r.Prime → p ^ 2 < r → r ≤ 2 ^ n - 1 →
      (Nat.primeCounting p).choose 2 ≤ Nat.gcd n (r - 1) → ¬(r - 1 ∣ 2 * n) →
      ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ ¬r ∣ i ^ n - 1

theorem main : H1 → H2 → type_of% @Erdos770.erdos_770.parts.iii := by
  intro h1 h2 ε hε
  by_cases hhalf : ε ≤ 1 / 2
  · have hlarge : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ ε :=
      ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    filter_upwards [h1 ε hε hhalf, h2 ε hε hhalf, hlarge, eventually_ge_atTop 1]
      with n hn₁ hn₂ hn₃ hn₄ p hp
    change (n : ℝ) ^ ε < p at hp
    change h n = (p : ℕ∞)
    have hp3 : 3 ≤ p := by
      have h : (2 : ℝ) < p := hn₃.trans_lt hp
      exact_mod_cast h
    apply le_antisymm _ (P_le_h hn₄)
    apply h_le_of_gcd (by omega : 2 < p)
    by_contra hg
    obtain ⟨r, hr, hpr, hrmax, hdvd⟩ := exists_bad_prime hn₄
      (by omega : 2 ≤ p) hg
    have hsq := bad_prime_gt_square hn₄ rfl hp3 hr hpr hdvd
    have hcount := choose_two_le_gcd_of_bad hn₄ hr hpr hsq hdvd
    by_cases hdiv : r - 1 ∣ 2 * n
    · obtain ⟨i, hi, hip, hns⟩ := hn₁ hp r hr hsq hrmax hcount hdiv
      have hrn : ¬ r - 1 ∣ n := fun h => hpr.not_ge (le_P hn₄ hr h)
      have hiz : (i : ZMod r) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        exact (hip.trans_lt hpr).not_ge (Nat.le_of_dvd hi.pos hd)
      exact hns ((isSquare_iff_pow_eq_one_of_index_two hr hdiv hrn _ hiz).mpr
        (cast_root_of_small hi.pos hip hdvd))
    · obtain ⟨i, hi₂, hip, hnp⟩ := hn₂ hp r hr hsq hrmax hcount hdiv
      exact hnp (hdvd i hi₂ hip)
  · exact eventual_h_eq_of_exponent_gt_half (lt_of_not_ge hhalf)

end OMA.R_Erdos770_erdos_770_parts_iii_R3
