import OMAStatements.S_oeis_a357390
import Mathlib

open OMA.S_oeis_a357390
open Filter Topology
open scoped BigOperators

namespace OMA.A357390Proof

abbrev exponent (n p : ℕ) : ℕ := n.factorial.factorization p

lemma mem_factorial_primes {n p : ℕ} :
    p ∈ n.factorial.primeFactors ↔ p.Prime ∧ p ≤ n := by
  rw [Nat.mem_primeFactors_of_ne_zero (Nat.factorial_ne_zero n)]
  exact ⟨fun h => ⟨h.1, h.1.dvd_factorial.mp h.2⟩,
    fun h => ⟨h.1, h.1.dvd_factorial.mpr h.2⟩⟩

lemma exponent_sum {n p b : ℕ} (hp : p.Prime) (hb : Nat.log p n < b) :
    exponent n p = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  letI : Fact p.Prime := ⟨hp⟩
  change n.factorial.factorization p = _
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial hb

lemma div_antitone {n a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    n / b ≤ n / a := by
  apply (Nat.le_div_iff_mul_le ha).2
  exact (Nat.mul_le_mul_left (n / b) hab).trans (Nat.div_mul_le_self n b)

lemma div_eq_of_bounds {n a b : ℕ} (ha : 0 < a)
    (hlo : b * a ≤ n) (hhi : n < (b + 1) * a) : n / a = b := by
  have h₁ := (Nat.le_div_iff_mul_le ha).2 hlo
  have h₂ := (Nat.div_lt_iff_lt_mul ha).2 hhi
  omega

lemma div_le_of_bound {n a p b : ℕ} (ha : 0 < a) (hap : a ≤ p)
    (hn : n ≤ b * a) : n / p ≤ b := by
  have hb : n / a ≤ b := by
    by_contra! h
    exact (not_lt_of_ge hn) ((Nat.mul_lt_mul_of_pos_right h ha).trans_le
      (Nat.div_mul_le_self n a))
  exact (div_antitone ha hap).trans hb

lemma div_strict {n p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hn : p * (p + 1) ≤ n) : n / q < n / p := by
  let m := n / (p + 1)
  have hpm : p ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < p + 1)).2 hn
  have hmq : n / q ≤ m := div_antitone (by omega) (by omega)
  have hmp : m + 1 ≤ n / p := by
    apply (Nat.le_div_iff_mul_le hp).2
    calc
      (m + 1) * p = m * p + p := by ring
      _ ≤ m * p + m := Nat.add_le_add_left hpm _
      _ = m * (p + 1) := by ring
      _ ≤ n := Nat.div_mul_le_self n (p + 1)
  omega

lemma exponent_strict {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hn : p * (p + 1) ≤ n) :
    exponent n q < exponent n p := by
  have hlp : Nat.log p n < n + 2 := by
    have := Nat.log_le_self p n
    omega
  have hlq : Nat.log q n < n + 2 := by
    have := Nat.log_le_self q n
    omega
  rw [exponent_sum hp hlp, exponent_sum hq hlq]
  apply Finset.sum_lt_sum
  · intro i _
    exact div_antitone (pow_pos hp.pos i) (pow_le_pow_left' hpq.le i)
  · refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
    simpa only [pow_one] using div_strict hp.pos hpq hn

lemma exponent_eq_div {n p : ℕ} (hp : p.Prime) (hn : n < p ^ 2) :
    exponent n p = n / p := by
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by decide) hn
  have hi : Finset.Ico (1 : ℕ) 2 = {1} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [exponent_sum hp hlog, hi]
  simp

lemma exponent_stable {k p : ℕ} (hp : ¬ p ∣ k + 1) :
    exponent (k + 1) p = exponent k p := by
  change (k + 1).factorial.factorization p = k.factorial.factorization p
  rw [Nat.factorial_succ,
    Nat.factorization_mul (by omega : k + 1 ≠ 0) (Nat.factorial_ne_zero k)]
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp, zero_add]

lemma mem_next_factorial_primes {k p : ℕ} (hp : p ∈ k.factorial.primeFactors) :
    p ∈ (k + 1).factorial.primeFactors := by
  obtain ⟨hprime, hle⟩ := mem_factorial_primes.mp hp
  exact mem_factorial_primes.mpr ⟨hprime, by omega⟩

abbrev HasStableRepresentative (k p : ℕ) : Prop :=
  ∃ q ∈ k.factorial.primeFactors,
    exponent (k + 1) q = exponent k q ∧ exponent k q = exponent k p

abbrev UniqueNextExponent (k p : ℕ) : Prop :=
  ∀ q ∈ (k + 1).factorial.primeFactors, exponent (k + 1) q = exponent (k + 1) p → q = p

lemma no_decrease_of_representatives {k : ℕ}
    (h : ∀ p ∈ k.factorial.primeFactors,
      HasStableRepresentative k p ∨ UniqueNextExponent k p) :
    A071626 k ≤ A071626 (k + 1) := by
  classical
  let old := k.factorial.primeFactors.image (exponent k)
  let next := (k + 1).factorial.primeFactors.image (exponent (k + 1))
  change old.card ≤ next.card
  have hexists : ∀ x ∈ old, ∃ p ∈ k.factorial.primeFactors,
      exponent k p = x ∧ (exponent (k + 1) p = exponent k p ∨ UniqueNextExponent k p) := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
    rcases h p hp with hs | hu
    · obtain ⟨q, hq, hstable, heq⟩ := hs
      exact ⟨q, hq, heq.trans hpx, Or.inl hstable⟩
    · exact ⟨p, hp, hpx, Or.inr hu⟩
  let pick (x : ℕ) : ℕ := if hx : x ∈ old then Classical.choose (hexists x hx) else 0
  have hpick (x : ℕ) (hx : x ∈ old) :
      pick x ∈ k.factorial.primeFactors ∧ exponent k (pick x) = x ∧
        (exponent (k + 1) (pick x) = exponent k (pick x) ∨
          UniqueNextExponent k (pick x)) := by
    simpa only [pick, dif_pos hx] using Classical.choose_spec (hexists x hx)
  refine Finset.card_le_card_of_injOn (fun x => exponent (k + 1) (pick x)) ?_ ?_
  · intro x hx
    exact Finset.mem_image.mpr ⟨pick x, mem_next_factorial_primes (hpick x hx).1, rfl⟩
  · intro x hx y hy hxy
    obtain ⟨hpx, hex, hxcase⟩ := hpick x hx
    obtain ⟨hpy, hey, hycase⟩ := hpick y hy
    have hagree (he : pick x = pick y) : x = y :=
      hex.symm.trans ((congrArg (exponent k) he).trans hey)
    rcases hxcase with hsx | hux
    · rcases hycase with hsy | huy
      · exact hex.symm.trans (hsx.symm.trans (hxy.trans (hsy.trans hey)))
      · exact hagree (huy _ (mem_next_factorial_primes hpx) hxy)
    · exact hagree (hux _ (mem_next_factorial_primes hpy) hxy.symm).symm

abbrev MiddleDivisor (t k p : ℕ) : Prop :=
  p.Prime ∧ 50 * t < p ∧ p ≤ 10000 * t ∧ p ∣ k + 1

abbrev LargeDivisor (t k p : ℕ) : Prop :=
  p.Prime ∧ 10000 * t < p ∧ p ∣ k + 1 ∧ p ≤ k ∧ ¬ HasStableRepresentative k p

lemma decrease_witness {t k : ℕ} (ht : 0 < t) (hk : 10000 * t ^ 2 ≤ k)
    (hd : A071626 (k + 1) < A071626 k) :
    (∃ p, MiddleDivisor t k p) ∨ (∃ p, LargeDivisor t k p) := by
  classical
  by_contra hn
  apply (not_le_of_gt hd)
  apply no_decrease_of_representatives
  intro p hp
  obtain ⟨hpp, hpk⟩ := mem_factorial_primes.mp hp
  by_cases hdiv : p ∣ k + 1
  · by_cases hsmall : p ≤ 50 * t
    · right
      have hmul (r : ℕ) (hr : r ≤ 50 * t) : r * (r + 1) ≤ k + 1 := by
        calc
          r * (r + 1) ≤ (100 * t) * (100 * t) :=
            Nat.mul_le_mul (by omega) (by omega)
          _ = 10000 * t ^ 2 := by ring
          _ ≤ k + 1 := by omega
      intro q hq heq
      have hqq := Nat.prime_of_mem_primeFactors hq
      rcases lt_trichotomy q p with hqp | hqp | hpq
      · exact False.elim ((ne_of_lt (exponent_strict hqq hpp hqp
          (hmul q (hqp.le.trans hsmall)))) heq.symm)
      · exact hqp
      · exact False.elim ((ne_of_lt (exponent_strict hpp hqq hpq
          (hmul p hsmall))) heq)
    · by_cases hlarge : 10000 * t < p
      · left
        by_contra hs
        exact hn (Or.inr ⟨p, hpp, hlarge, hdiv, hpk, hs⟩)
      · exact (hn (Or.inl ⟨p, hpp, by omega, by omega, hdiv⟩)).elim
  · exact Or.inl ⟨p, hp, exponent_stable hdiv, rfl⟩

lemma large_square {t p : ℕ} (ht : 0 < t) (hp : 10000 * t < p) :
    20000 * t ^ 2 < p ^ 2 := by
  calc
    20000 * t ^ 2 < (10000 * t) * (10000 * t) := by
      have hpos : 0 < t * t := Nat.mul_pos ht ht
      nlinarith only [hpos]
    _ ≤ p ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hp.le hp.le

lemma upper_of_same_quotient {a b c : ℕ} (hc : 0 < c) (h : a / c = b / c) :
    b < a + c := by
  have hlow := Nat.div_mul_le_self a c
  have hhigh : b < (b / c + 1) * c :=
    (Nat.div_lt_iff_lt_mul hc).1 (Nat.lt_succ_self _)
  rw [← h, Nat.add_mul, one_mul] at hhigh
  omega

lemma large_divisor_not_lt {t k l p q m : ℕ} (ht : 0 < t)
    (hk : k + 1 ≤ 20000 * t ^ 2) (hp : LargeDivisor t k p) (hq : q.Prime)
    (hkp : k + 1 = m * p) (hlq : l + 1 = m * q)
    (hb : (k + 1) / (10000 * t) = (l + 1) / (10000 * t)) :
    ¬ p < q := by
  intro hpq
  obtain ⟨hpp, hpt, _, hpk, hnostable⟩ := hp
  have hm : 1 < m := by
    by_contra h
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with hzero | hone
    · rw [hzero, zero_mul] at hkp
      omega
    · rw [hone, one_mul] at hkp
      omega
  let r := m - 1
  have hr : r + 1 = m := by dsimp [r]; omega
  have hrpos : 1 ≤ r := by dsimp [r]; omega
  have hnear := upper_of_same_quotient (by omega : 0 < 10000 * t) hb
  have hmq : m * q < k + 1 + q := by omega
  have hsplit : r * q + q = m * q := by
    calc
      r * q + q = (r + 1) * q := by ring
      _ = m * q := by rw [hr]
  have hrq : r * q ≤ k := by omega
  have hrp : r * p ≤ k := (Nat.mul_le_mul_left r hpq.le).trans hrq
  have hqk : q ≤ k := by
    have hqr : q ≤ r * q := by
      simpa only [one_mul] using Nat.mul_le_mul_right q hrpos
    exact hqr.trans hrq
  have hbefore : k + 1 < m * q := by
    rw [hkp]
    exact Nat.mul_lt_mul_of_pos_left hpq (by omega)
  have hkpdiv : k / p = r :=
    div_eq_of_bounds hpp.pos hrp (by rw [hr]; omega)
  have hkqdiv : k / q = r :=
    div_eq_of_bounds hq.pos hrq (by rw [hr]; omega)
  have hnqdiv : (k + 1) / q = r :=
    div_eq_of_bounds hq.pos (by omega) (by rwa [hr])
  have hpsq : k + 1 < p ^ 2 := hk.trans_lt (large_square ht hpt)
  have hqsq : k + 1 < q ^ 2 := hk.trans_lt (large_square ht (hpt.trans hpq))
  have hvalp := exponent_eq_div hpp (show k < p ^ 2 by omega)
  have hvalq := exponent_eq_div hq (show k < q ^ 2 by omega)
  have hvalnext := exponent_eq_div hq hqsq
  apply hnostable
  refine ⟨q, mem_factorial_primes.mpr ⟨hq, hqk⟩, ?_, ?_⟩
  · rw [hvalnext, hvalq, hnqdiv, hkqdiv]
  · rw [hvalq, hvalp, hkqdiv, hkpdiv]

set_option maxHeartbeats 2000000 in
lemma block_card_bound {t : ℕ} (ht : 0 < t) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 10000 * t ^ 2 ≤ k ∧ k < 20000 * t ^ 2 ∧ k ∈ A357390) :
    s.card ≤ (Nat.primeCounting (10000 * t)) * (400 * t + 1) + (2 * t + 1) ^ 2 := by
  classical
  let middle := s.filter (fun k => ∃ p, MiddleDivisor t k p)
  let large := s.filter (fun k => ∃ p, LargeDivisor t k p)
  have hupper (k : ℕ) (hk : k ∈ s) : k + 1 ≤ 20000 * t ^ 2 := by
    have h := (hs k hk).2.1
    omega
  have hcover : s ⊆ middle ∪ large := by
    intro k hk
    have hdec : k ∈ A357390 := (hs k hk).2.2
    change 1 ≤ k ∧ A071626 (k + 1) < A071626 k at hdec
    rcases decrease_witness ht (hs k hk).1 hdec.2 with hm | hl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hk, hm⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hk, hl⟩))
  have hmid : middle.card ≤ Nat.primeCounting (10000 * t) * (400 * t + 1) := by
    let pairs := (Nat.primesLE (10000 * t)).product (Finset.range (400 * t + 1))
    let value (x : ℕ × ℕ) := x.2 * x.1 - 1
    have hsub : middle ⊆ pairs.image value := by
      intro k hk
      obtain ⟨hks, p, hpp, hpt, hpmax, hdiv⟩ := Finset.mem_filter.mp hk
      have hq : (k + 1) / p ≤ 400 * t := by
        apply div_le_of_bound (a := 50 * t) (by omega) hpt.le
        calc
          k + 1 ≤ 20000 * t ^ 2 := hupper k hks
          _ = (400 * t) * (50 * t) := by ring
      apply Finset.mem_image.mpr
      refine ⟨(p, (k + 1) / p), Finset.mem_product.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hpmax, hpp⟩, Finset.mem_range.mpr (by omega)⟩, ?_⟩
      change (k + 1) / p * p - 1 = k
      rw [Nat.div_mul_cancel hdiv]
      omega
    calc
      middle.card ≤ (pairs.image value).card := Finset.card_le_card hsub
      _ ≤ pairs.card := Finset.card_image_le
      _ = _ := by simp [pairs]
  have hlarge : large.card ≤ (2 * t + 1) ^ 2 := by
    let pairs := (Finset.range (2 * t + 1)).product (Finset.range (2 * t + 1))
    have hexists (k : ↥large) : ∃ p, LargeDivisor t k.val p :=
      (Finset.mem_filter.mp k.property).2
    let p (k : ↥large) : ℕ := Classical.choose (hexists k)
    have hp (k : ↥large) : LargeDivisor t k.val (p k) :=
      Classical.choose_spec (hexists k)
    have hbound (k : ↥large) : k.val + 1 ≤ (2 * t) * (10000 * t) := by
      calc
        k.val + 1 ≤ 20000 * t ^ 2 := hupper k.val (Finset.mem_filter.mp k.property).1
        _ = (2 * t) * (10000 * t) := by ring
    have hpos : 0 < 10000 * t := by omega
    let f (k : ↥large) : ↥pairs := by
      refine ⟨((k.val + 1) / p k, (k.val + 1) / (10000 * t)),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩⟩
      · have h := div_le_of_bound hpos (hp k).2.1.le (hbound k)
        omega
      · have h := div_le_of_bound hpos (le_refl (10000 * t)) (hbound k)
        omega
    have hinj : Function.Injective f := by
      intro a b hab
      have hquot : (a.val + 1) / p a = (b.val + 1) / p b :=
        congrArg (fun x : ↥pairs => x.val.1) hab
      have hbucket : (a.val + 1) / (10000 * t) = (b.val + 1) / (10000 * t) :=
        congrArg (fun x : ↥pairs => x.val.2) hab
      let m := (a.val + 1) / p a
      have ha : a.val + 1 = m * p a := (Nat.div_mul_cancel (hp a).2.2.1).symm
      have hb : b.val + 1 = m * p b := by
        dsimp [m]
        rw [hquot, Nat.div_mul_cancel (hp b).2.2.1]
      have hau := hupper a.val (Finset.mem_filter.mp a.property).1
      have hbu := hupper b.val (Finset.mem_filter.mp b.property).1
      have hpa := large_divisor_not_lt ht hau (hp a) (hp b).1 ha hb hbucket
      have hpb := large_divisor_not_lt ht hbu (hp b) (hp a).1 hb ha hbucket.symm
      have he : p a = p b := by omega
      apply Subtype.ext
      rw [he] at ha
      omega
    have hcard := Finset.card_le_card_of_injective (f := f) hinj
    simpa [pairs, pow_two] using hcard
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_union_le middle large).trans (Nat.add_le_add hmid hlarge))

lemma eventually_small_prime_count :
    ∀ᶠ x : ℝ in atTop, ((⌊x⌋₊).primeCounting : ℝ) ≤ x / 100000 := by
  have hlog : ∀ᶠ x : ℝ in atTop,
      100000 * (Real.log 4 + 1) + 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num),
    hlog, eventually_ge_atTop (0 : ℝ)] with x hc hl hx
  have hnonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpos : 0 < Real.log x := by linarith
  refine hc.trans ((div_le_iff₀ hpos).2 ?_)
  calc
    (Real.log 4 + 1) * x ≤ (Real.log x / 100000) * x :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    _ = (x / 100000) * Real.log x := by ring

end OMA.A357390Proof

open OMA.A357390Proof

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357390.main) := by
  classical
  rintro ⟨d, hd, _, hdlo, _⟩
  let count (n : ℕ) : Finset ℕ := (Finset.range n).filter (· ∈ A357390)
  have hd' : Tendsto (fun n : ℕ => ((count n).card : ℝ) / (n : ℝ)) atTop (𝓝 d) := by
    unfold HasNatDensity at hd
    first
    | exact hd
    | apply hd.congr
      intro n
      have he : (Finset.range n).filter (· ∈ A357390) = count n := by
        ext k
        simp only [count, Finset.mem_filter]
      rw [he]
  have hnear : ∀ᶠ n : ℕ in atTop,
      d - 1 / 1000 < ((count n).card : ℝ) / (n : ℝ) ∧
      ((count n).card : ℝ) / (n : ℝ) < d + 1 / 1000 :=
    hd'.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨B, hB⟩ := eventually_atTop.mp hnear
  obtain ⟨X, hX⟩ := eventually_atTop.mp eventually_small_prime_count
  obtain ⟨T, hT⟩ := exists_nat_ge X
  let t : ℕ := max 1 (max T B)
  have ht₁ : 1 ≤ t := le_max_left _ _
  have ht : 0 < t := by omega
  have hTt : T ≤ t := (le_max_left T B).trans (le_max_right 1 (max T B))
  have hBt : B ≤ t := (le_max_right T B).trans (le_max_right 1 (max T B))
  have hTX : X ≤ ((10000 * t : ℕ) : ℝ) := by
    apply hT.trans
    exact_mod_cast (show T ≤ 10000 * t by omega)
  have hpiRaw := hX _ hTX
  rw [Nat.floor_natCast] at hpiRaw
  have hpi : (Nat.primeCounting (10000 * t) : ℝ) ≤ (t : ℝ) / 10 := by
    push_cast at hpiRaw
    linarith only [hpiRaw]
  let N : ℕ := 10000 * t ^ 2
  have ht_sq : t ≤ t ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left t ht₁
  have hdom : B ≤ N := by
    dsimp [N]
    omega
  have hN : 0 < N := by
    dsimp [N]
    omega
  have h₂N : 2 * N = 20000 * t ^ 2 := by
    dsimp [N]
    ring
  have hsub : count N ⊆ count (2 * N) := by
    intro k hk
    have hmem := Finset.mem_filter.mp hk
    have hlt := Finset.mem_range.mp hmem.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem.2⟩
  let s := count (2 * N) \ count N
  have hblock := block_card_bound ht s (by
    intro k hk
    obtain ⟨hup, hnot⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨hup, hmem⟩ := Finset.mem_filter.mp hup
    have hlt := Finset.mem_range.mp hup
    have hlow : N ≤ k := by
      by_contra! hl
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, hmem⟩)
    exact ⟨hlow, h₂N ▸ hlt, hmem⟩)
  have hblockR : (s.card : ℝ) ≤
      (Nat.primeCounting (10000 * t) : ℝ) * (400 * (t : ℝ) + 1) +
        (2 * (t : ℝ) + 1) ^ 2 := by
    exact_mod_cast hblock
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht₁
  have htSqR : (t : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast ht_sq
  have hprod := mul_le_mul_of_nonneg_right hpi
    (show (0 : ℝ) ≤ 400 * (t : ℝ) + 1 by positivity)
  have hbound : (s.card : ℝ) ≤ 100 * (t : ℝ) ^ 2 := by
    nlinarith only [hblockR, hprod, htR, htSqR]
  have hNR : (N : ℝ) = 10000 * (t : ℝ) ^ 2 := by
    simp [N]
  have hboundN : (s.card : ℝ) ≤ (N : ℝ) / 100 := by
    rw [hNR]
    linarith only [hbound]
  have hcard : s.card + (count N).card = (count (2 * N)).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hcardR : (s.card : ℝ) + ((count N).card : ℝ) = ((count (2 * N)).card : ℝ) := by
    exact_mod_cast hcard
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h₂Npos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * N by omega)
  have hupper := (div_lt_iff₀ hNpos).1 (hB N hdom).2
  have hlower := (lt_div_iff₀ h₂Npos).1 (hB (2 * N) (by omega)).1
  push_cast at hlower
  have hdN := mul_le_mul_of_nonneg_right hdlo hNpos.le
  nlinarith only [hboundN, hcardR, hupper, hlower, hdN, hNpos]
