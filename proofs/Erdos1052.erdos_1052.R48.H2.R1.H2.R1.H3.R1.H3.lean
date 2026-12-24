import OMAReductions.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# The Fermat seed layer with 2-exponent eight

The unitary-divisor product has odd part with abundancy 512/257 and a 2-adic budget
of nine. An ordered search chooses its smallest remaining component. The ratio
bounds that component, and each prime of the reduced denominator must occur in the
remaining support. Each node checks a finite list of candidates by kernel reduction.
With one remaining budget unit, coprimality forces consecutive ratio coefficients.

## References

- M. V. Subbarao and L. J. Warren, Unitary perfect numbers,
  https://doi.org/10.4153/CMB-1966-018-4
- M. V. Subbarao, T. J. Cook, R. S. Newberry and J. M. Weber, On unitary perfect numbers,
  https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf
- Ziko Zhou, Zenodo 18385521 (2026), https://zenodo.org/records/18385521
  (unverified lead for the exponent-eight layer, independently proved below).
- Charles R. Wall, New unitary perfect numbers have at least nine odd components,
  https://www.fq.math.ca/Scanned/26-4/wall.pdf
- Tom Maciejewski, Bounded-box reductions in the Subbarao–Warren problem for unitary perfect
  numbers, https://arxiv.org/html/2605.20475v2
- Mathlib, https://github.com/leanprover-community/mathlib4
- Formal Conjectures, https://github.com/google-deepmind/formal-conjectures
- Left to Solve, https://lefttosolve.com/p/Erdos1052.erdos_1052
-/

open Finset

namespace Erdos1052FermatLayer

private theorem component_product_pos {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    0 < ∏ p ∈ s, p ^ n.factorization p :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (hs hp)).pos _

private theorem primeFactors_component_product {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' := hs (mem_insert_self p s)
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hfac : n.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hp'
    have hs' : s ⊆ n.primeFactors := fun _ h => hs (mem_insert_of_mem h)
    rw [prod_insert hp, Nat.primeFactors_mul (pow_ne_zero _ hprime.ne_zero)
      (component_product_pos hs').ne', Nat.primeFactors_pow _ hfac, hprime.primeFactors, ih hs']
    simp

private theorem component_product_mem {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  let a := ∏ p ∈ s, p ^ n.factorization p
  let b := ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p
  have hab : a * b = n := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hs).trans (Nat.prod_primeFactors_pow_factorization hn).symm
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b, hab.symm⟩, hn⟩, ?_⟩
  change a.Coprime (n / a)
  rw [← hab, Nat.mul_div_cancel_left _ (component_product_pos hs)]
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hqn, hqs⟩ := mem_sdiff.mp hq
  have hprime := Nat.prime_of_mem_primeFactors (hs hp)
  have hqprime := Nat.prime_of_mem_primeFactors hqn
  apply Nat.Coprime.pow _ _ (hprime.coprime_iff_not_dvd.mpr ?_)
  intro hdvd
  rcases (Nat.dvd_prime hqprime).mp hdvd with h | rfl
  · exact hprime.ne_one h
  · exact hqs hp

private theorem eq_component_product {n d : ℕ}
    (hd : d ∈ n.divisors.filter (fun e => e.Coprime (n / e))) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp (mem_filter.mp hd).1
  have hcop := (mem_filter.mp hd).2
  have hdpos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
  have hqpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hdpos
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hdpos.ne']
  apply Finset.prod_congr rfl
  intro p hp
  have hnd : ¬ p ∣ n / d := by
    intro hpd
    have hgcd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpd
    rw [hcop.gcd_eq_one] at hgcd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hgcd
  congr 1
  conv_rhs => rw [← hmul]
  rw [Nat.factorization_mul hdpos.ne' hqpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

private theorem perfect_component_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  let s := n.divisors.filter (fun d => d.Coprime (n / d))
  have hs : s = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [s, mem_filter, Nat.mem_divisors, mem_insert, Erdos1052.properUnitaryDivisors, mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      rcases eq_or_ne d n with rfl | hne
      · exact Or.inl rfl
      exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hn.2, (Nat.le_of_dvd hn.2 hd).lt_of_ne hne⟩, hd, hc⟩
    · rintro (rfl | ⟨_, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn.2.ne'⟩, by simp [Nat.div_self hn.2]⟩
      · exact ⟨⟨hd, hn.2.ne'⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum : (∑ d ∈ s, d) = 2 * n := by
    rw [hs, sum_insert hnot, hn.1, two_mul]
  rw [Finset.prod_one_add, ← hsum]
  refine (Finset.sum_nbij' (fun d => d.primeFactors) (fun t => ∏ p ∈ t, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hn.2.ne'))
    (fun t ht => component_product_mem hn.2.ne' (Finset.mem_powerset.mp ht))
    (fun d hd => (eq_component_product hd).symm)
    (fun t ht => primeFactors_component_product (Finset.mem_powerset.mp ht))
    (fun d hd => eq_component_product hd)).symm

private theorem odd_component_contributes {n p : ℕ}
    (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hp2, hp⟩ := mem_erase.mp hp
  have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  have heven : Even (1 + p ^ n.factorization p) := Odd.add_odd odd_one hodd.pow
  have hmem : 2 ∈ (1 + p ^ n.factorization p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, by positivity⟩
  have hsupport : 2 ∈ (1 + p ^ n.factorization p).factorization.support := by
    rwa [Nat.support_factorization]
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hsupport)

private theorem two_adic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 := by
  have h := congrArg (fun m : ℕ => m.factorization 2) (perfect_component_product hn)
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
    (2 * n).factorization 2 at h
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1] at h
  by_cases hmem : 2 ∈ n.primeFactors
  · have hzero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hpos : n.factorization 2 ≠ 0 := by
        apply Finsupp.mem_support_iff.mp
        rwa [Nat.support_factorization]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hk, pow_succ]
      omega
    have he := Finset.sum_erase_add _ (fun p => (1 + p ^ n.factorization p).factorization 2) hmem
    rw [hzero, add_zero, h] at he
    exact he
  · rwa [Finset.erase_eq_of_notMem hmem]

private theorem card_odd_le_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  calc
    (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
      Finset.sum_le_sum fun _ hp => odd_component_contributes hp
    _ = n.factorization 2 + 1 := two_adic_budget hn

/-- Subbarao-Warren Theorem 1: every unitary perfect number is even (`2 ∈ n.primeFactors`). -/
private theorem two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  by_contra hnot
  have hfac0 : n.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩))
  have hcard : n.primeFactors.card ≤ 1 := by
    have h := card_odd_le_budget hn
    rw [Finset.erase_eq_of_notMem hnot, hfac0] at h
    exact h
  have hprod := perfect_component_product hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hn1 : n = 1 := by
      have := Nat.prod_primeFactors_pow_factorization hn.2.ne'
      rw [hemp, Finset.prod_empty] at this
      exact this
    rw [hemp, Finset.prod_empty, hn1] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hself := Nat.prod_primeFactors_pow_factorization hn.2.ne'
    rw [hp, Finset.prod_singleton] at hprod hself
    have hn1 : n = 1 := by omega
    rw [hn1, Nat.primeFactors_one] at hp
    exact Finset.singleton_ne_empty p hp.symm

private structure Layer (n : ℕ) (s : Finset ℕ) (a b t lo used : ℕ) : Prop where
  subset : s ⊆ n.primeFactors.erase 2
  unused : ∀ p ∈ s, ¬ p ∣ used
  lower : ∀ p ∈ s, lo < p ^ n.factorization p
  budget : (∑ p ∈ s, (1 + p ^ n.factorization p).factorization 2) = t
  balance : a * (∏ p ∈ s, p ^ n.factorization p) =
    b * (∏ p ∈ s, (1 + p ^ n.factorization p))

private theorem layer_card {n s a b t lo used} (h : Layer n s a b t lo used) :
    s.card ≤ t := by
  rw [← h.budget]
  calc
    _ = ∑ _p ∈ s, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun p hp => odd_component_contributes (h.subset hp)

private theorem layer_nonempty {n s a b t lo used} (h : Layer n s a b t lo used) (ht : 0 < t) :
    s.Nonempty := by
  by_contra hs
  have hb := h.budget
  rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty] at hb
  omega

private theorem layer_required {n s a b t lo used} (h : Layer n s a b t lo used)
    (hab : a.Coprime b) : b.primeFactors ⊆ s := by
  have hd : b ∣ a * (∏ p ∈ s, p ^ n.factorization p) := h.balance ▸ dvd_mul_right b _
  have hd' := hab.symm.dvd_of_dvd_mul_left hd
  have hs : s ⊆ n.primeFactors := fun _ hp => Finset.mem_of_mem_erase (h.subset hp)
  have hm := Nat.primeFactors_mono hd' (component_product_pos hs).ne'
  rwa [primeFactors_component_product hs] at hm

private theorem layer_required_count {n s a b t lo used} (h : Layer n s a b t lo used)
    (hab : a.Coprime b) (hcount : t < b.primeFactors.card) : False :=
  (not_lt_of_ge ((Finset.card_le_card (layer_required h hab)).trans (layer_card h))) hcount

private theorem layer_required_used {n s a b t lo used p} (h : Layer n s a b t lo used)
    (hab : a.Coprime b) (hp : p ∈ b.primeFactors) (hpu : p ∣ used) : False :=
  h.unused p (layer_required h hab hp) hpu

private def abundance (x : ℕ) : ℚ := (1 + (x : ℚ)) / (x : ℚ)

private theorem abundance_pos {x : ℕ} (hx : 0 < x) : 0 < abundance x := by
  unfold abundance
  positivity

private theorem abundance_one_le {x : ℕ} (hx : 0 < x) : 1 ≤ abundance x := by
  unfold abundance
  exact (le_div_iff₀ (by exact_mod_cast hx)).mpr (by linarith)

private theorem abundance_antitone {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    abundance y ≤ abundance x := by
  unfold abundance
  have hq : (x : ℚ) ≤ y := by exact_mod_cast hxy
  have hxq : 0 < (x : ℚ) := by exact_mod_cast hx
  have hyq : 0 < (y : ℚ) := hxq.trans_le hq
  rw [div_le_div_iff₀ hyq hxq]
  nlinarith

private theorem layer_ratio {n s a b t lo used} (h : Layer n s a b t lo used) (hb : 0 < b) :
    ∏ p ∈ s, abundance (p ^ n.factorization p) = (a : ℚ) / (b : ℚ) := by
  have hs : s ⊆ n.primeFactors := fun _ hp => Finset.mem_of_mem_erase (h.subset hp)
  have hx : 0 < ((∏ p ∈ s, p ^ n.factorization p : ℕ) : ℚ) := by
    exact_mod_cast component_product_pos hs
  have he : (a : ℚ) * ∏ p ∈ s, ((p : ℚ) ^ n.factorization p) =
      (b : ℚ) * ∏ p ∈ s, (1 + (p : ℚ) ^ n.factorization p) := by
    exact_mod_cast h.balance
  simp only [abundance, Nat.cast_pow, Finset.prod_div_distrib]
  push_cast at hx
  exact (div_eq_div_iff (ne_of_gt hx) (by exact_mod_cast hb.ne')).mpr (by nlinarith)

private theorem layer_upper {n s a b t lo used y} (h : Layer n s a b t lo used)
    (hb : 0 < b) (hy : 0 < y) (hyall : ∀ p ∈ s, y ≤ p ^ n.factorization p) :
    (a : ℚ) / b ≤ (abundance y) ^ t := by
  rw [← layer_ratio h hb]
  calc
    _ ≤ ∏ _ ∈ s, abundance y := Finset.prod_le_prod
      (fun p hp => (abundance_pos (hy.trans_le (hyall p hp))).le)
      (fun p hp => abundance_antitone hy (hyall p hp))
    _ = abundance y ^ s.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (abundance_one_le hy) (layer_card h)

private theorem layer_component_lower {n s a b t lo used p} (h : Layer n s a b t lo used)
    (hb : 0 < b) (hp : p ∈ s) :
    abundance (p ^ n.factorization p) ≤ (a : ℚ) / b := by
  rw [← layer_ratio h hb, ← Finset.prod_erase_mul _ _ hp]
  calc
    _ = 1 * abundance (p ^ n.factorization p) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ?_ (abundance_pos (Nat.zero_lt_of_lt (h.lower p hp))).le
  refine Finset.one_le_prod ?_
  intro q hq
  exact abundance_one_le (Nat.zero_lt_of_lt (h.lower q (Finset.mem_of_mem_erase hq)))

private theorem layer_component_data {n s a b t lo used p} (h : Layer n s a b t lo used)
    (hp : p ∈ s) :
    (p ^ n.factorization p).minFac = p ∧
      (p ^ n.factorization p).factorization p = n.factorization p ∧
      (p ^ n.factorization p) % 2 = 1 := by
  obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp (h.subset hp)
  have hprime := Nat.prime_of_mem_primeFactors hpn
  have hpow : n.factorization p ≠ 0 := by
    apply Finsupp.mem_support_iff.mp
    rwa [Nat.support_factorization]
  exact ⟨hprime.pow_minFac hpow, Nat.factorization_pow_self hprime,
    Nat.odd_iff.mp (hprime.odd_of_ne_two hp2).pow⟩

private theorem layer_component_weight {n s a b t lo used p} (h : Layer n s a b t lo used)
    (hab : a.Coprime b) (hp : p ∈ s) :
    (b.primeFactors.erase p).card + (1 + p ^ n.factorization p).factorization 2 ≤ t := by
  have hsub : b.primeFactors.erase p ⊆ s.erase p := fun q hq => by
    obtain ⟨hne, hq'⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, layer_required h hab hq'⟩
  have hcard : (s.erase p).card ≤
      ∑ q ∈ s.erase p, (1 + q ^ n.factorization q).factorization 2 := by
    calc
      _ = ∑ _q ∈ s.erase p, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq => odd_component_contributes
        (h.subset (Finset.mem_of_mem_erase hq))
  rw [← h.budget, ← Finset.sum_erase_add _ _ hp]
  exact Nat.add_le_add_right ((Finset.card_le_card hsub).trans hcard) _

private theorem layer_candidates {n s a b t lo used hi} (h : Layer n s a b t lo used)
    (hab : a.Coprime b) (hb : 0 < b) (ht : 0 < t)
    (hhi : abundance (hi + 1) ^ t < (a : ℚ) / b)
    (candidates : List ℕ)
    (check : ∀ y : Fin (hi + 1),
      lo < y.val → y.val % 2 = 1 →
      y.val = y.val.minFac ^ y.val.factorization y.val.minFac →
      ¬ y.val.minFac ∣ used →
      (b.primeFactors.erase y.val.minFac).card + (1 + y.val).factorization 2 ≤ t →
      abundance y.val ≤ (a : ℚ) / b → y.val ∈ candidates) :
    ∃ p ∈ s, (p ^ n.factorization p) ∈ candidates ∧
      ∀ q ∈ s, p ^ n.factorization p ≤ q ^ n.factorization q := by
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image s (fun p => p ^ n.factorization p)
    (layer_nonempty h ht)
  let x := p ^ n.factorization p
  have hx : x ≤ hi := by
    by_contra hn
    exact (not_lt_of_ge (layer_upper h hb (by omega)
      (fun q hq => (show hi + 1 ≤ x by omega).trans (hmin q hq)))) hhi
  obtain ⟨hm, hf, ho⟩ := layer_component_data h hp
  have hpow : x = x.minFac ^ x.factorization x.minFac := by
    change x = (Nat.minFac (p ^ n.factorization p)) ^ (p ^ n.factorization p).factorization
      ((p ^ n.factorization p).minFac)
    rw [hm, hf]
  have hu := h.unused p hp
  have hw := layer_component_weight h hab hp
  refine ⟨p, hp, check ⟨x, by omega⟩ (h.lower p hp) ho hpow ?_ ?_
    (layer_component_lower h hb hp), hmin⟩
  · change ¬ (p ^ n.factorization p).minFac ∣ used
    rwa [hm]
  · change (b.primeFactors.erase (p ^ n.factorization p).minFac).card +
      (1 + p ^ n.factorization p).factorization 2 ≤ t
    rwa [hm]

private theorem layer_one {n s a b lo used} (h : Layer n s a b 1 lo used)
    (hab : a.Coprime b) (hb : 0 < b) (hne : a ≠ b + 1) : False := by
  have hs : s.card = 1 := by
    have := Finset.card_pos.mpr (layer_nonempty h (by decide))
    have := layer_card h
    omega
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hs
  have he := h.balance
  simp only [Finset.prod_singleton] at he
  obtain ⟨k, hk⟩ := hab.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_right b _)
  rw [hk, show a * (b * k) = b * (a * k) by ring] at he
  have hcancel := Nat.eq_of_mul_eq_mul_left hb he
  have hmul : (a - b) * k = 1 := by
    rw [Nat.sub_mul]
    omega
  have hk1 := (mul_eq_one.mp hmul).1
  exact hne (by omega)

private theorem layer_take {n s a b t lo used p x base a' b' t' used'}
    (h : Layer n s a b t lo used) (hp : p ∈ s) (hx : p ^ n.factorization p = x)
    (hmin : ∀ q ∈ s, p ^ n.factorization p ≤ q ^ n.factorization q) (hb : 0 < b)
    (hbase : x.minFac = base) (hused : used * base = used')
    (ht : t' + (1 + x).factorization 2 = t)
    (hcoeff : a' * (b * (1 + x)) = b' * (a * x)) :
    Layer n (s.erase p) a' b' t' x used' := by
  have hcp := (layer_component_data h hp).1
  have hpb : p = base := by rwa [hx, hbase, eq_comm] at hcp
  refine ⟨fun q hq => h.subset (Finset.mem_of_mem_erase hq), ?_, ?_, ?_, ?_⟩
  · intro q hq hd
    obtain ⟨hqp, hqs⟩ := Finset.mem_erase.mp hq
    have hqprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (h.subset hqs))
    have hpprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (h.subset hp))
    rw [← hused, ← hpb] at hd
    rcases hqprime.dvd_mul.mp hd with hu | he
    · exact h.unused q hqs hu
    · exact hqp ((Nat.dvd_prime hpprime).mp he |>.resolve_left hqprime.ne_one)
  · intro q hq
    obtain ⟨hqp, hqs⟩ := Finset.mem_erase.mp hq
    have hle := hmin q hqs
    rw [hx] at hle
    refine lt_of_le_of_ne hle ?_
    intro he
    have hqval := (layer_component_data h hqs).1
    rw [← he, hbase] at hqval
    exact hqp (hqval.symm.trans hpb.symm)
  · have he := Finset.sum_erase_add s (fun q => (1 + q ^ n.factorization q).factorization 2) hp
    rw [h.budget, hx, ← ht] at he
    exact Nat.add_right_cancel he
  · let X := ∏ q ∈ s.erase p, q ^ n.factorization q
    let Y := ∏ q ∈ s.erase p, (1 + q ^ n.factorization q)
    have he : (a * x) * X = (b * (1 + x)) * Y := by
      have he := h.balance
      rw [← Finset.prod_erase_mul _ _ hp, ← Finset.prod_erase_mul _ _ hp, hx] at he
      change a * (X * x) = b * (Y * (1 + x)) at he
      calc
        _ = a * (X * x) := by ring
        _ = b * (Y * (1 + x)) := he
        _ = _ := by ring
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b * (1 + x) by positivity)
    change (b * (1 + x)) * (a' * X) = (b * (1 + x)) * (b' * Y)
    calc
      _ = (a' * (b * (1 + x))) * X := by ring
      _ = (b' * (a * x)) * X := by rw [hcoeff]
      _ = b' * ((a * x) * X) := by ring
      _ = b' * ((b * (1 + x)) * Y) := by rw [he]
      _ = _ := by ring

private theorem layer8_initial {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h8 : n.factorization 2 = 8) : Layer n (n.primeFactors.erase 2) 512 257 9 1 1 := by
  have h2 := two_mem_primeFactors hn
  refine ⟨Finset.Subset.rfl, ?_, ?_, by simpa [h8] using two_adic_budget hn, ?_⟩
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).not_dvd_one
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have he : n.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      rw [Nat.support_factorization]
      exact Finset.mem_of_mem_erase hp
    exact one_lt_pow' hprime.one_lt he
  · have hfac := Nat.prod_primeFactors_pow_factorization hn.2.ne'
    rw [← Finset.prod_erase_mul _ _ h2, h8] at hfac
    have hsum := perfect_component_product hn
    rw [← Finset.prod_erase_mul _ _ h2, h8] at hsum
    calc
      _ = 2 * ((∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) * 2 ^ 8) := by ring
      _ = 2 * n := congrArg (fun m : ℕ => 2 * m) hfac.symm
      _ = (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) * (1 + 2 ^ 8) :=
        hsum.symm
      _ = _ := by ring

/-- A leaf of the finite search certificate with a forced denominator obstruction. -/
private theorem excluded_3_5_7_13_89 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2314 2313 1 89 121485) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_7_13_97 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 12610 12593 1 97 132405) : False := by
  exact layer_required_used (p := 7) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_7_13_101 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 13130 13107 1 101 137865) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_7_13_109 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2834 2827 1 109 148785) : False := by
  exact layer_required_count h (by decide +kernel) (by decide +kernel)

private theorem excluded_3_5_7_13_113 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 14690 14649 1 113 154245) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_7_13_121 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 15730 15677 1 121 15015) : False := by
  exact layer_required_count h (by decide +kernel) (by decide +kernel)

private theorem excluded_3_5_7_13_137 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 17810 17733 1 137 187005) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_7_13_149 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 3874 3855 1 149 203385) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_7_13_157 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 20410 20303 1 157 214305) : False := by
  exact layer_required_count h (by decide +kernel) (by decide +kernel)

private theorem excluded_3_5_7_13 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 260 257 2 13 1365) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 171) (by norm_num [abundance]) [89, 97, 101, 109, 113, 121, 137, 149, 157]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx | hx | hx | hx | hx | hx | hx | hx
  · exact excluded_3_5_7_13_89 (layer_take (base := 89) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_7_13_97 (layer_take (base := 97) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_7_13_101 (layer_take (base := 101) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_7_13_109 (layer_take (base := 109) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_7_13_113 (layer_take (base := 113) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_7_13_121 (layer_take (base := 11) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_7_13_137 (layer_take (base := 137) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_7_13_149 (layer_take (base := 149) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_7_13_157 (layer_take (base := 157) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_3_5_7_17 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2380 2313 2 17 1785) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_7_19 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 266 257 1 19 1995) : False := by
  exact layer_one h (by decide +kernel) (by decide) (by decide)

private theorem excluded_3_5_7_29 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 812 771 2 29 3045) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_7 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 280 257 3 7 105) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 34) (by norm_num [abundance]) [13, 17, 19, 29]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx | hx | hx
  · exact excluded_3_5_7_13 (layer_take (base := 13) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_7_17 (layer_take (base := 17) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_7_19 (layer_take (base := 19) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_7_29 (layer_take (base := 29) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_3_5_11 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 880 771 4 11 165) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_13_17 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 17680 16191 4 17 3315) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_13_19_29 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 28652 26985 2 29 107445) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_13_19 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 1976 1799 3 19 3705) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 31) (by norm_num [abundance]) [29]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  exact excluded_3_5_13_19_29 (layer_take (base := 29) h hp hvals hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_3_5_13_23 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 5980 5397 2 23 4485) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_13_29 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 6032 5397 4 29 5655) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_13 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2080 1799 5 13 195) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 33) (by norm_num [abundance]) [17, 19, 23, 29]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx | hx | hx
  · exact excluded_3_5_13_17 (layer_take (base := 17) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_13_19 (layer_take (base := 19) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_13_23 (layer_take (base := 23) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_13_29 (layer_take (base := 29) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_3_5_17 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2720 2313 5 17 255) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_19_23 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 874 771 1 23 6555) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5_19 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 304 257 4 19 285) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 23) (by norm_num [abundance]) [23]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  exact excluded_3_5_19_23 (layer_take (base := 23) h hp hvals hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_3_5_23 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 920 771 3 23 345) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_5 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 320 257 6 5 15) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 26) (by norm_num [abundance]) [7, 11, 13, 17, 19, 23]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx | hx | hx | hx | hx
  · exact excluded_3_5_7 (layer_take (base := 7) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_11 (layer_take (base := 11) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_13 (layer_take (base := 13) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_17 (layer_take (base := 17) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_19 (layer_take (base := 19) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_5_23 (layer_take (base := 23) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_3_7_11 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 308 257 2 11 231) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 10) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_3_7_13 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 312 257 3 13 273) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 14) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_3_7 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 336 257 4 7 21) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 14) (by norm_num [abundance]) [11, 13]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx
  · exact excluded_3_7_11 (layer_take (base := 11) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_7_13 (layer_take (base := 13) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_3_11_13 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2288 1799 4 13 429) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 16) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_3_11 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 352 257 5 11 33) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 15) (by norm_num [abundance]) [13]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  exact excluded_3_11_13 (layer_take (base := 13) h hp hvals hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_3_13_17 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 7072 5397 5 17 663) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_3_13 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2496 1799 6 13 39) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 17) (by norm_num [abundance]) [17]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  exact excluded_3_13_17 (layer_take (base := 17) h hp hvals hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_3 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 384 257 7 3 3) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 16) (by norm_num [abundance]) [5, 7, 11, 13]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx | hx | hx
  · exact excluded_3_5 (layer_take (base := 5) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_7 (layer_take (base := 7) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_11 (layer_take (base := 11) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_3_13 (layer_take (base := 13) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_5_7_9_11 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 308 257 2 11 1155) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 10) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_5_7_9_13 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 312 257 3 13 1365) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 14) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_5_7_9 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 336 257 4 9 105) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 14) (by norm_num [abundance]) [11, 13]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx
  · exact excluded_5_7_9_11 (layer_take (base := 11) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_5_7_9_13 (layer_take (base := 13) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_5_7_11 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 3080 2313 3 11 385) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 9) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_5_7 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 1120 771 5 7 35) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 12) (by norm_num [abundance]) [9, 11]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx
  · exact excluded_5_7_9 (layer_take (base := 3) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_5_7_11 (layer_take (base := 11) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_5_9_11_13 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2288 1799 4 13 2145) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 16) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_5_9_11 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 352 257 5 11 165) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 15) (by norm_num [abundance]) [13]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  exact excluded_5_9_11_13 (layer_take (base := 13) h hp hvals hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_5_9_13_17 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 7072 5397 5 17 3315) : False := by
  exact layer_required_used (p := 3) h (by decide +kernel)
    (by decide +kernel) (by decide)

private theorem excluded_5_9_13 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2496 1799 6 13 195) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 17) (by norm_num [abundance]) [17]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  exact excluded_5_9_13_17 (layer_take (base := 17) h hp hvals hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_5_9 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 384 257 7 9 15) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 16) (by norm_num [abundance]) [11, 13]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx
  · exact excluded_5_9_11 (layer_take (base := 11) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_5_9_13 (layer_take (base := 13) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_5_11_13 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 22880 16191 5 13 715) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 13) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_5_11 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 3520 2313 6 11 55) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 13) (by norm_num [abundance]) [13]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  exact excluded_5_11_13 (layer_take (base := 13) h hp hvals hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_5_13 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 8320 5397 7 13 65) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 15) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_5 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 1280 771 8 5 5) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 15) (by norm_num [abundance]) [7, 9, 11, 13]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx | hx | hx
  · exact excluded_5_7 (layer_take (base := 7) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_5_9 (layer_take (base := 3) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_5_11 (layer_take (base := 11) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_5_13 (layer_take (base := 13) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_7_9 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2016 1285 5 9 21) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 10) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_7 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 448 257 6 7 7) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 10) (by norm_num [abundance]) [9]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  exact excluded_7_9 (layer_take (base := 3) h hp hvals hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_9_11 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2112 1285 6 11 33) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 11) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_9_13 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 14976 8995 7 13 39) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 13) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded_9 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 2304 1285 8 9 3) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 13) (by norm_num [abundance]) [11, 13]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx
  · exact excluded_9_11 (layer_take (base := 11) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_9_13 (layer_take (base := 13) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))

private theorem excluded_11 {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 1408 771 7 11 11) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 11) (by norm_num [abundance]) []
    (by decide +kernel)
  exact List.not_mem_nil hvals

private theorem excluded {n : ℕ} {s : Finset ℕ}
    (h : Layer n s 512 257 9 1 1) : False := by
  obtain ⟨p, hp, hvals, hmin⟩ := layer_candidates h (by decide +kernel) (by decide)
    (by decide) (hi := 12) (by norm_num [abundance]) [3, 5, 7, 9, 11]
    (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvals
  rcases hvals with hx | hx | hx | hx | hx
  · exact excluded_3 (layer_take (base := 3) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_5 (layer_take (base := 5) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_7 (layer_take (base := 7) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_9 (layer_take (base := 3) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))
  · exact excluded_11 (layer_take (base := 11) h hp hx hmin (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide))


private theorem layer8_empty {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 2 ≠ 8 :=
  fun h8 => excluded (layer8_initial hn h8)

end Erdos1052FermatLayer

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1_H3_R1.H3 :=
  fun _ => Erdos1052FermatLayer.layer8_empty
