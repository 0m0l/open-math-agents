import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Induction

/-!
The two-linear-prime cut for the ten-prime branch.
The sorted-prefix comparison follows the merged reduction for valuation one.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2

open ArithmeticFunction
open scoped BigOperators

private def smallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private def floorList (q : ℕ) : List ℕ := smallPrimes.filter (· != q)

private theorem smallPrimeCert :
    ∀ p : Fin 54, p.val.Prime → p.val ≠ 2 → p.val ∈ smallPrimes := by decide +kernel

private theorem smallPrimes_sorted : smallPrimes.Pairwise (· < ·) := by decide +kernel

private theorem smallPrimes_lt (p : ℕ) (h : p ∈ smallPrimes) : p < 54 := by
  have t : smallPrimes.all (· < 54) = true := by decide +kernel
  simpa using List.all_eq_true.mp t p h

private theorem smallestPrefix {bs ps : List ℕ}
    (hbs : bs.Pairwise (· < ·)) (hps : ps.Pairwise (· < ·))
    (hcomplete : ∀ p ∈ ps, ∀ b ∈ bs, p < b → p ∈ bs)
    (hlen : ps.length ≤ bs.length) :
    List.Forall₂ (· ≤ ·) (bs.take ps.length) ps := by
  induction ps generalizing bs with
  | nil => simp
  | cons p ps ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      obtain ⟨hb, hbSort⟩ := List.pairwise_cons.mp hbs
      obtain ⟨hp, hpSort⟩ := List.pairwise_cons.mp hps
      have hbp : b ≤ p := by
        by_contra! hlt
        rcases List.mem_cons.mp (hcomplete p (by simp) b (by simp) hlt) with he | hm
        · omega
        · exact (not_lt_of_ge hlt.le) (hb p hm)
      rw [List.length_cons, List.take_succ_cons]
      refine .cons hbp (ih hbSort hpSort ?_ (by simpa using hlen))
      intro p' hp' b' hb' hlt
      have hm := hcomplete p' (List.mem_cons_of_mem _ hp') b'
        (List.mem_cons_of_mem _ hb') hlt
      exact (List.mem_cons.mp hm).resolve_left (ne_of_gt (hbp.trans_lt (hp _ hp')))

private theorem prod_le_of_forall₂ {xs ys : List ℕ}
    (h : List.Forall₂ (· ≤ ·) xs ys) : xs.prod ≤ ys.prod := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => simp only [List.prod_cons]; exact Nat.mul_le_mul h ih

private theorem floor_product {s : Finset ℕ} {q k : ℕ} (hk : s.card = k)
    (hlen : k ≤ (floorList q).length)
    (hf : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ p ≠ q) :
    ((floorList q).take k).prod ≤ ∏ p ∈ s, p := by
  have h := smallestPrefix (smallPrimes_sorted.filter (· != q))
    (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort s))
    (by
      intro p hp b hb hpb
      have hpp := hf p ((Finset.mem_sort (r := (· ≤ ·))).mp hp)
      have hblt := smallPrimes_lt b (List.mem_filter.mp hb).1
      exact List.mem_filter.mpr
        ⟨smallPrimeCert ⟨p, hpb.trans hblt⟩ hpp.1 hpp.2.1, by simp [hpp.2.2]⟩)
    (by simpa [hk, floorList] using hlen)
  rw [Finset.length_sort, hk] at h
  calc
    ((floorList q).take k).prod ≤ (s.sort (· ≤ ·)).prod := prod_le_of_forall₂ h
    _ = ∏ p ∈ s, p := by
      have hh := List.prod_toFinset id (Finset.sort_nodup s (· ≤ ·))
      simpa only [Finset.sort_toFinset, List.map_id, id_eq] using hh.symm

private theorem factor_odd {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) :
    Odd p := by
  by_contra h
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)).trans
      (Nat.dvd_of_mem_primeFactors hp)))) ho

private theorem factor_ne_two {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) : p ≠ 2 := by
  have h := factor_odd ho hp
  rintro rfl
  exact (by decide : ¬ Odd (2 : ℕ)) h

private theorem factor_pos {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
  exact hp

private theorem prod_ge_rad_mul_squares {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p) *
      (∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p) ≤ n := by
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply Finset.prod_le_prod'
      intro p hp
      have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt.le
      split
      · rename_i h
        simpa only [pow_two] using Nat.pow_le_pow_right hp1 h
      · simpa only [mul_one, pow_one] using
          Nat.pow_le_pow_right hp1 (show 1 ≤ n.factorization p from factor_pos hp)
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem rad_ge {n : ℕ} (ho : Odd n) (hc : n.primeFactors.card = 10) :
    100280245065 ≤ ∏ p ∈ n.primeFactors, p := by
  have h := floor_product (q := 0) hc (by decide +kernel)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, factor_ne_two ho hp,
      (Nat.prime_of_mem_primeFactors hp).ne_zero⟩)
  exact h

private def fivePrimes : Finset ℕ := {3, 5, 7, 11, 13}

private theorem small_divisor_not_deficient : ¬ (15015 : ℕ).Deficient := by
  let a : Finset ℕ := {5005, 3003, 2145, 1365, 1155, 1001, 715, 455, 429, 385}
  have hs : a ⊆ (15015 : ℕ).properDivisors := by
    intro p hp
    fin_cases hp <;> apply Nat.mem_properDivisors.mpr <;> decide
  have hh := Finset.sum_le_sum_of_subset (f := id) hs
  have hsval : a.sum id = 15658 := by decide +kernel
  simp only [id_eq] at hh hsval
  unfold Nat.Deficient
  omega

private theorem missing_small {n : ℕ} (ha : n.Abundant) (ho : Odd n)
    (hc : n.primeFactors.card = 10) (hd : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∃ q ∈ fivePrimes, q ∉ n.primeFactors := by
  by_contra! h
  have hprod : (∏ p ∈ fivePrimes, p) ∣ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ id h
  have h15 : 15015 ∣ n := hprod.trans (Nat.prod_primeFactors_dvd n)
  have hn := (rad_ge ho hc).trans (Nat.le_of_dvd ha.pos (Nat.prod_primeFactors_dvd n))
  exact small_divisor_not_deficient (hd _ (Nat.mem_properDivisors.mpr ⟨h15, by omega⟩))

private theorem large_floors (q : ℕ) (hq : q ∈ fivePrimes) :
    10 ≤ (floorList q).length ∧
    10 ^ 21 ≤ ((floorList q).take 10).prod * ((floorList q).take 9).prod := by
  fin_cases hq <;> decide +kernel

private theorem two_linear {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card = 10) (hd : ∀ d ∈ n.properDivisors, d.Deficient) :
    2 ≤ (n.primeFactors.filter (fun p => n.factorization p = 1)).card := by
  classical
  by_contra! hl
  obtain ⟨q, hq, hqnot⟩ := missing_small ha ho hc hd
  let sq := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
  have hnine : 9 ≤ sq.card := by
    have heq : sq = n.primeFactors.filter (fun p => ¬ n.factorization p = 1) := by
      ext p
      simp only [sq, Finset.mem_filter]
      constructor <;> rintro ⟨h, h'⟩ <;>
        exact ⟨h, by have := factor_pos h; omega⟩
    have hb := Finset.card_filter_add_card_filter_not (s := n.primeFactors)
      (p := fun p => n.factorization p = 1)
    rw [← heq, hc] at hb
    omega
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hnine
  have hh := large_floors q hq
  have hF p (hp : p ∈ n.primeFactors) : p.Prime ∧ p ≠ 2 ∧ p ≠ q :=
    ⟨Nat.prime_of_mem_primeFactors hp, factor_ne_two ho hp, fun he => hqnot (he ▸ hp)⟩
  have h1 := floor_product hc hh.1 hF
  have h2 := floor_product htc (by omega : 9 ≤ (floorList q).length)
    (fun p hp => hF p (Finset.mem_of_mem_filter _ (ht hp)))
  have h3 : (∏ p ∈ t, p) ≤ ∏ p ∈ sq, p :=
    Finset.prod_le_prod_of_subset_of_one_le' ht
      (fun p hp _ => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter _ hp)).one_lt.le)
  have he := hh.2.trans ((Nat.mul_le_mul h1 (h2.trans h3)).trans
    (prod_ge_rad_mul_squares ha.pos.ne'))
  omega

private theorem four_dvd_sigma {n : ℕ} (ho : Odd n) (hn0 : n ≠ 0)
    (h : 2 ≤ (n.primeFactors.filter (fun p => n.factorization p = 1)).card) :
    4 ∣ sigma 1 n := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  let f : ℕ → ℕ := fun p => ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i
  have he p (hp : p ∈ n.primeFactors) (hv : n.factorization p = 1) : 2 ∣ f p := by
    have h := factor_odd ho hp
    simp only [f, hv, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
    obtain ⟨k, hk⟩ := h
    omega
  have hs : {p, q} ⊆ n.primeFactors := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hp'.1
    · simpa only [Finset.mem_singleton.mp hr] using hq'.1
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0]
  simp only [mul_one]
  have htwo : 4 ∣ f p * f q := Nat.mul_dvd_mul (he p hp'.1 hp'.2) (he q hq'.1 hq'.2)
  apply htwo.trans
  have hh : (∏ r ∈ {p, q}, f r) ∣ ∏ r ∈ n.primeFactors, f r :=
    Finset.prod_dvd_prod_of_subset _ _ f hs
  simpa [Finset.prod_insert, hpq, f] using hh

private theorem exponent_three_le {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n)
    (hn0 : n ≠ 0) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10) :
    n.factorization 3 ≤ 21 := by
  have hmem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  let s := n.primeFactors.erase 3
  have hs : s.card = 9 := by simp [s, Finset.card_erase_of_mem hmem, hc]
  have hb : 33426748355 ≤ ∏ p ∈ s, p := floor_product hs (by decide +kernel)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp),
      factor_ne_two ho (Finset.mem_of_mem_erase hp), (Finset.mem_erase.mp hp).1⟩)
  have hprod : (∏ p ∈ s, p) ≤ ∏ p ∈ s, p ^ n.factorization p := by
    apply Finset.prod_le_prod'
    intro p hp
    have hp' := Finset.mem_of_mem_erase hp
    simpa only [pow_one] using Nat.pow_le_pow_right
      (Nat.prime_of_mem_primeFactors hp').one_lt.le (show 1 ≤ n.factorization p from factor_pos hp')
  have H := Nat.prod_primeFactors_pow_factorization hn0
  rw [← Finset.prod_erase_mul _ _ hmem] at H
  by_contra! hv
  have h := Nat.mul_le_mul (hb.trans hprod)
    (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show 22 ≤ n.factorization 3 by omega))
  have hbig : 10 ^ 21 ≤ 33426748355 * 3 ^ 22 := by decide +kernel
  exact (not_le_of_gt hn) (hbig.trans (h.trans H.ge))

private def excess (n : ℕ) : ℕ := sigma 1 n - 2 * n

private theorem excess_mod {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card = 10) (hd : ∀ d ∈ n.properDivisors, d.Deficient) :
    excess n % 4 = 2 := by
  have hv := four_dvd_sigma ho ha.pos.ne' (two_linear hn ho ha hc hd)
  have hmod := Nat.mod_eq_zero_of_dvd hv
  have hab := Nat.abundant_iff_sum_divisors.mp ha
  rw [← sigma_one_apply] at hab
  obtain ⟨k, hk⟩ := ho
  unfold excess
  omega


-- The interval lemmas and the 3-adic excess identity are adapted from the
-- merged exponent-one ten-prime reduction, in its ElevenCertificate namespace.

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma excess_lt_sigma_ordCompl3 {n : ℕ} (hn0 : n ≠ 0) (hk : 1 ≤ n.factorization 3)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n) := by
  set k := n.factorization 3
  set u := ordCompl[3] n
  have h3 : Nat.Prime 3 := Nat.prime_three
  have hn_eq : n = 3 ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hsu_pos : 0 < sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.pos_of_ne_zero hu0)) ⟨1, Nat.one_mem_divisors.mpr hu0⟩
  have hcop : Nat.Coprime (3 ^ k) u := (Nat.coprime_ordCompl h3 hn0).pow_left k
  have hcop1 : Nat.Coprime (3 ^ (k - 1)) u := (Nat.coprime_ordCompl h3 hn0).pow_left (k - 1)
  set m := 3 ^ (k - 1) * u
  have hm_mul : 3 * m = n := by
    rw [hn_eq]
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    calc 3 * (3 ^ (k - 1) * u) = (3 * 3 ^ (k - 1)) * u := by ring
      _ = 3 ^ k * u := by rw [hpow]
  have hm_pdiv : m ∈ n.properDivisors := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    exact Nat.mem_properDivisors.mpr ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig3 : sigma 1 (3 ^ k) = 1 + 3 * sigma 1 (3 ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1]
    rw [sigma_prime_pow_succ h3]
    ring
  have hsn : sigma 1 n = sigma 1 (3 ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsm : sigma 1 m = sigma 1 (3 ^ (k - 1)) * sigma 1 u :=
    isMultiplicative_sigma.map_mul_of_coprime hcop1
  have hsplit : sigma 1 n = sigma 1 u + 3 * sigma 1 m := by
    rw [hsn, hsm, hsig3]; ring
  omega


private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1

  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private theorem excess_lt_two_thirds {n : ℕ} (ha : n.Abundant) (h3 : 3 ∣ n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : 3 * excess n < 2 * n := by
  have hv := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' h3
  let u := ordCompl[3] n
  have hmul : 3 ^ n.factorization 3 * u = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hpu : 3 * u ≤ n := by
    rw [← hmul]
    have hl : 3 ^ 1 ≤ 3 ^ n.factorization 3 :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ n.factorization 3 from hv)
    exact Nat.mul_le_mul_right u (by simpa using hl)
  have hud : u ∣ n := ⟨3 ^ n.factorization 3, by rw [mul_comm]; exact hmul.symm⟩
  have hu : u < n := by have := ha.pos; omega
  have hs := sigma_deficient hd hud hu
  have he := excess_lt_sigma_ordCompl3 ha.pos.ne' hv hd
  change excess n < sigma 1 u at he
  omega

private theorem greedyCoverage {as bs : List ℕ}
    (hnd : (as ++ bs).Nodup) (hsa : 160 ≤ as.sum)
    (hcov : Covered as.toFinset 80 (as.sum - 80))
    (hgreedy : checkGreedy 80 as.sum bs = true) :
    Covered (as ++ bs).toFinset 80 ((as ++ bs).sum - 80) := by
  induction bs generalizing as with
  | nil => simpa using hcov
  | cons d ds ih =>
    have heq : as ++ d :: ds = (as ++ [d]) ++ ds := by simp
    have hd : d ∉ as.toFinset := by
      intro hh
      exact (List.nodup_append.mp hnd).2.2 d (List.mem_toFinset.mp hh) d (by simp) rfl
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hgreedy
    have hnext : Covered (as ++ [d]).toFinset 80 ((as ++ [d]).sum - 80) := by
      have hstep : 80 + d ≤ as.sum - 80 + 1 := by omega
      have h := subsetSumIntervalInsert hd hcov hstep
      have ht : (as ++ [d]).toFinset = insert d as.toFinset := by
        ext x
        simp
      rw [ht, List.sum_append, List.sum_singleton]
      have hsum : as.sum + d - 80 = as.sum - 80 + d := by omega
      rw [hsum]
      exact h
    rw [heq]
    apply ih (heq ▸ hnd) (by simp [List.sum_append]; omega) hnext
    simpa [List.sum_append] using hgreedy.2

private def Dense (m : ℕ) : Prop :=
  ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ m) ∧
    160 ≤ (∑ d ∈ D, d) ∧ 2 * m + 240 ≤ 3 * (∑ d ∈ D, d) ∧
    Covered D 80 ((∑ d ∈ D, d) - 80)

private theorem dense_pow {m p : ℕ} (hm : Dense m) (hp : p.Prime)
    (hfree : ¬ p ∣ m) (hstep : (p + 1) * 240 ≤ 2 * m) (k : ℕ) :
    Dense (m * p ^ k) := by
  obtain ⟨D, hD, hDsum, hDmass, hDcov⟩ := hm
  let S := ∑ d ∈ D, d
  change 2 * m + 240 ≤ 3 * S at hDmass
  induction k with
  | zero => simpa using (show Dense m from ⟨D, hD, hDsum, hDmass, hDcov⟩)
  | succ k ih =>
    obtain ⟨A, hA, hAsum, hAmass, hAcov⟩ := ih
    let T := ∑ d ∈ A, d
    change 160 ≤ T at hAsum
    change 2 * (m * p ^ k) + 240 ≤ 3 * T at hAmass
    have hdisj : Disjoint D (A.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd hda
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hda
      exact hfree ((dvd_mul_right p a).trans (hD _ hd))
    have hsum : (∑ d ∈ D ∪ A.image (p * ·), d) = S + p * T := by
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        Finset.mul_sum]
    have hL : (p + 2) * 80 ≤ S + 1 := by omega
    refine ⟨D ∪ A.image (p * ·), ?_, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · exact (hD d hd).trans (dvd_mul_right m _)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
        have h := Nat.mul_dvd_mul_left p (hA a ha)
        rwa [← mul_assoc, mul_comm p m, mul_assoc, ← pow_succ'] at h
    · rw [hsum]; exact hDsum.trans (Nat.le_add_right S _)
    · have hmass := Nat.mul_le_mul_left p hAmass
      have he : p * (2 * (m * p ^ k) + 240) = 2 * (m * p ^ (k + 1)) + 240 * p := by
        rw [pow_succ]
        ring
      have he' : p * (3 * T) = 3 * (p * T) := by ring
      rw [he, he'] at hmass
      have hpT : 240 ≤ 240 * p := by have := hp.two_le; omega
      rw [hsum]
      omega
    · rw [hsum]
      exact covered_mul_add hp.two_le (by decide) hdisj rfl rfl hDcov hAcov hL hAsum

private theorem dense_cofactor (t : ℕ) :
    ∀ {m : ℕ}, t ≠ 0 → 0 < m → Dense m → m.Coprime t →
      (∀ p, p.Prime → p ∣ t → (p + 1) * 240 ≤ 2 * m) → Dense (m * t) := by
  induction t using Nat.recOnPrimePow with
  | zero => intro m h; exact (h rfl).elim
  | one => intro m _ _ hd _ _; simpa using hd
  | prime_pow_mul a p k hp hfree hk ih =>
    intro m hne hm hd hcop hbound
    have hca : m.Coprime a := hcop.coprime_dvd_right (dvd_mul_left a (p ^ k))
    have hcp : m.Coprime p := hcop.coprime_dvd_right
      ((dvd_pow_self p hk.ne').trans (dvd_mul_right (p ^ k) a))
    have hsp := hbound p hp ((dvd_pow_self p hk.ne').trans (dvd_mul_right (p ^ k) a))
    have hmp := dense_pow hd hp ((Nat.Prime.coprime_iff_not_dvd hp).mp hcp.symm) hsp k
    have hnza : a ≠ 0 := by intro h; simp [h] at hne
    have hh : (m * p ^ k).Coprime a := hca.mul_left
      (((Nat.Prime.coprime_iff_not_dvd hp).mpr hfree).pow_left k)
    rw [← mul_assoc]
    refine ih hnza (Nat.mul_pos hm (pow_pos hp.pos _)) hmp hh ?_
    intro q hq hqa
    have hlim := hbound q hq (hqa.trans (dvd_mul_left a (p ^ k)))
    have hge := Nat.le_mul_of_pos_right m (pow_pos hp.pos k)
    omega

private structure Seed where
  base : ℕ
  initial : List ℕ
  tail : List ℕ

private def seedCheck (s : Seed) : Bool :=
  let ds := s.initial ++ s.tail
  strictlyInc ds &&
  ds.all (fun d => decide (d ∣ s.base)) &&
  decide (160 ≤ s.initial.sum) && decide (2 * s.base + 240 ≤ 3 * ds.sum) &&
  checkBitsRange (subsetMask s.initial) 80 (s.initial.sum - 80) &&
  checkGreedy 80 s.initial.sum s.tail

private theorem seedSound {s : Seed} (h : seedCheck s = true) : Dense s.base := by
  simp only [seedCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hi, hd⟩, hs⟩, hm⟩, hb⟩, hg⟩ := h
  have hnd := strictlyInc_nodup hi
  have hsum : (∑ d ∈ (s.initial ++ s.tail).toFinset, d) = (s.initial ++ s.tail).sum := by
    simpa using List.sum_toFinset id hnd
  have ht : s.initial.Nodup := (List.nodup_append.mp hnd).1
  refine ⟨(s.initial ++ s.tail).toFinset, fun d hd' => hd d (List.mem_toFinset.mp hd'),
    by rw [hsum, List.sum_append]; omega, by rwa [hsum], ?_⟩
  rw [hsum]
  exact greedyCoverage hnd hs (fun x hx hy =>
    subsetSum_of_testBit ht (testBit_of_checkBitsRange hb hx hy)) hg

private theorem dense_to_pseudo {n : ℕ} (ha : n.Abundant) (he : 80 ≤ excess n)
    (hlen : 3 * excess n < 2 * n) (hn : Dense n) : n.Pseudoperfect := by
  obtain ⟨D, hD, _, hmass, hcov⟩ := hn
  obtain ⟨t, ht, hs⟩ := hcov (excess n) he (by omega)
  apply pseudoperfect_of_excess_subset ha (t := t) _ hs
  intro d hd
  have hx : d ≤ ∑ d ∈ t, d := Finset.single_le_sum (f := id) (fun b _ => Nat.zero_le b) hd
  exact Nat.mem_properDivisors.mpr ⟨hD d (ht hd), by omega⟩


private def seeds : List Seed := [
  ⟨229215, [1, 3, 5, 7, 15, 21, 35, 37, 59, 105], [111, 177, 185, 259, 295, 413, 555, 777, 885, 1239, 1295, 2065, 2183, 3885, 6195, 6549, 10915, 15281, 32745, 45843, 76405]⟩,
  ⟨31365, [1, 3, 5, 9, 15, 17, 41, 45, 51, 85, 123], [153, 205, 255, 369, 615, 697, 765, 1845, 2091, 3485, 6273, 10455]⟩,
  ⟨208035, [1, 3, 5, 9, 15, 23, 27, 45, 67, 69, 115], [135, 201, 207, 335, 345, 603, 621, 1005, 1035, 1541, 1809, 3015, 3105, 4623, 7705, 9045, 13869, 23115, 41607, 69345]⟩,
  ⟨76167, [1, 3, 7, 9, 13, 21, 27, 31, 39, 63, 91], [93, 117, 189, 217, 273, 279, 351, 403, 651, 819, 837, 1209, 1953, 2457, 2821, 3627, 5859, 8463, 10881, 25389]⟩,
  ⟨144855, [1, 3, 5, 9, 15, 27, 29, 37, 45, 87, 111], [135, 145, 185, 261, 333, 435, 555, 783, 999, 1073, 1305, 1665, 3219, 3915, 4995, 5365, 9657, 16095, 28971, 48285]⟩,
  ⟨94905, [1, 3, 5, 9, 15, 19, 27, 37, 45, 57, 95], [111, 135, 171, 185, 285, 333, 513, 555, 703, 855, 999, 1665, 2109, 2565, 3515, 4995, 6327, 10545, 18981, 31635]⟩,
  ⟨42705, [1, 3, 5, 9, 13, 15, 39, 45, 65, 73, 117], [195, 219, 365, 585, 657, 949, 1095, 2847, 3285, 4745, 8541, 14235]⟩,
  ⟨505035, [1, 3, 5, 9, 15, 27, 29, 43, 45, 81], [87, 129, 135, 145, 215, 261, 387, 405, 435, 645, 783, 1161, 1247, 1305, 1935, 2349, 3483, 3741, 3915, 5805, 6235, 11223, 11745, 17415, 18705, 33669, 56115, 101007, 168345]⟩,
  ⟨52192755, [1, 3, 5, 9, 15, 27, 37, 43, 45, 81, 111], [129, 135, 185, 215, 243, 333, 387, 405, 555, 645, 729, 999, 1161, 1215, 1591, 1665, 1935, 2187, 2997, 3483, 3645, 4773, 4995, 5805, 6561, 7955, 8991, 10449, 10935, 14319, 14985, 17415, 23865, 26973, 31347, 32805, 42957, 44955, 52245, 71595, 80919, 94041, 128871, 134865, 156735, 214785, 242757, 282123, 386613, 404595, 470205, 644355, 1159839, 1213785, 1410615, 1933065, 3479517, 5799195, 10438551, 17397585]⟩,
  ⟨62595, [1, 3, 5, 9, 13, 15, 39, 45, 65, 107], [117, 195, 321, 535, 585, 963, 1391, 1605, 4173, 4815, 6955, 12519, 20865]⟩,
  ⟨614385, [1, 3, 5, 9, 15, 27, 37, 41, 45, 81, 111], [123, 135, 185, 205, 333, 369, 405, 555, 615, 999, 1107, 1517, 1665, 1845, 2997, 3321, 4551, 4995, 5535, 7585, 13653, 14985, 16605, 22755, 40959, 68265, 122877, 204795]⟩,
  ⟨697221, [1, 3, 7, 9, 17, 21, 27, 31, 49, 51, 63], [93, 119, 147, 153, 189, 217, 279, 357, 441, 459, 527, 651, 833, 837, 1071, 1323, 1519, 1581, 1953, 2499, 3213, 3689, 4557, 4743, 5859, 7497, 11067, 13671, 14229, 22491, 25823, 33201, 41013, 77469, 99603, 232407]⟩,
  ⟨67545, [1, 3, 5, 9, 15, 19, 45, 57, 79, 95, 171], [237, 285, 395, 711, 855, 1185, 1501, 3555, 4503, 7505, 13509, 22515]⟩,
  ⟨96135, [1, 3, 5, 13, 15, 17, 29, 39, 51, 65, 85], [87, 145, 195, 221, 255, 377, 435, 493, 663, 1105, 1131, 1479, 1885, 2465, 3315, 5655, 6409, 7395, 19227, 32045]⟩,
  ⟨21071745, [1, 3, 5, 9, 15, 27, 41, 45, 47, 81, 123], [135, 141, 205, 235, 243, 369, 405, 423, 615, 705, 729, 1107, 1215, 1269, 1845, 1927, 2115, 2187, 3321, 3645, 3807, 5535, 5781, 6345, 9635, 9963, 10935, 11421, 16605, 17343, 19035, 28905, 29889, 34263, 49815, 52029, 57105, 86715, 89667, 102789, 149445, 156087, 171315, 260145, 448335, 468261, 513945, 780435, 1404783, 2341305, 4214349, 7023915]⟩,
  ⟨30015, [1, 3, 5, 9, 15, 23, 29, 45, 69, 87], [115, 145, 207, 261, 345, 435, 667, 1035, 1305, 2001, 3335, 6003, 10005]⟩,
  ⟨6690033, [1, 3, 7, 9, 19, 21, 23, 27, 57, 63], [69, 81, 133, 161, 171, 189, 207, 243, 399, 437, 483, 513, 567, 621, 729, 1197, 1311, 1449, 1539, 1701, 1863, 2187, 3059, 3591, 3933, 4347, 4617, 5103, 5589, 9177, 10773, 11799, 13041, 13851, 15309, 16767, 27531, 32319, 35397, 39123, 41553, 50301, 82593, 96957, 106191, 117369, 247779, 290871, 318573, 352107, 743337, 955719, 2230011]⟩,
  ⟨76923, [1, 3, 7, 9, 11, 21, 27, 33, 37, 63, 77], [99, 111, 189, 231, 259, 297, 333, 407, 693, 777, 999, 1221, 2079, 2331, 2849, 3663, 6993, 8547, 10989, 25641]⟩,
  ⟨54315, [1, 3, 5, 9, 15, 17, 45, 51, 71, 85, 153], [213, 255, 355, 639, 765, 1065, 1207, 3195, 3621, 6035, 10863, 18105]⟩,
  ⟨433544319, [1, 3, 9, 13, 17, 23, 27, 39, 51, 69], [81, 117, 153, 169, 207, 221, 243, 299, 351, 391, 459, 507, 621, 663, 729, 897, 1053, 1173, 1377, 1521, 1863, 1989, 2187, 2691, 2873, 3159, 3519, 3887, 4131, 4563, 5083, 5589, 5967, 6561, 8073, 8619, 9477, 10557, 11661, 12393, 13689, 15249, 16767, 17901, 24219, 25857, 28431, 31671, 34983, 37179, 41067, 45747, 50301, 53703, 66079, 72657, 77571, 85293, 95013, 104949, 111537, 123201, 137241, 150903, 161109, 198237, 217971, 232713, 285039, 314847, 369603, 411723, 483327, 594711, 653913, 698139, 855117, 944541, 1108809, 1235169, 1449981, 1784133, 1961739, 2094417, 2565351, 2833623, 3705507, 5352399, 6283251, 8500869, 11116521, 16057197, 18849753, 25502607, 33349563, 48171591, 144514773]⟩,
  ⟨39195, [1, 3, 5, 9, 13, 15, 39, 45, 65, 67, 117], [195, 201, 335, 585, 603, 871, 1005, 2613, 3015, 4355, 7839, 13065]⟩,
  ⟨275415, [1, 3, 5, 7, 15, 21, 35, 43, 61, 105], [129, 183, 215, 301, 305, 427, 645, 903, 915, 1281, 1505, 2135, 2623, 4515, 6405, 7869, 13115, 18361, 39345, 55083, 91805]⟩,
  ⟨72105, [1, 3, 5, 11, 15, 19, 23, 33, 55, 57, 69], [95, 115, 165, 209, 253, 285, 345, 437, 627, 759, 1045, 1265, 1311, 2185, 3135, 3795, 4807, 6555, 14421, 24035]⟩,
  ⟨8721945, [1, 3, 5, 9, 15, 23, 27, 45, 53, 69, 115], [135, 159, 207, 265, 345, 477, 621, 795, 1035, 1219, 1431, 2385, 2809, 3105, 3657, 6095, 7155, 8427, 10971, 14045, 18285, 25281, 32913, 42135, 54855, 64607, 75843, 126405, 164565, 193821, 323035, 379215, 581463, 969105, 1744389, 2907315]⟩,
  ⟨230769, [1, 3, 7, 9, 11, 21, 27, 33, 37, 63, 77], [81, 99, 111, 189, 231, 259, 297, 333, 407, 567, 693, 777, 891, 999, 1221, 2079, 2331, 2849, 2997, 3663, 6237, 6993, 8547, 10989, 20979, 25641, 32967, 76923]⟩,
  ⟨378189, [1, 3, 7, 9, 21, 23, 27, 29, 63, 69], [81, 87, 161, 189, 203, 207, 261, 483, 567, 609, 621, 667, 783, 1449, 1827, 1863, 2001, 2349, 4347, 4669, 5481, 6003, 13041, 14007, 16443, 18009, 42021, 54027, 126063]⟩,
  ⟨690345, [1, 3, 5, 9, 15, 23, 29, 45, 69, 87], [115, 145, 207, 261, 345, 435, 529, 667, 1035, 1305, 1587, 2001, 2645, 3335, 4761, 6003, 7935, 10005, 15341, 23805, 30015, 46023, 76705, 138069, 230115]⟩,
  ⟨15932295, [1, 3, 5, 9, 15, 27, 31, 45, 47, 81], [93, 135, 141, 155, 235, 243, 279, 405, 423, 465, 705, 729, 837, 1215, 1269, 1395, 1457, 2115, 2187, 2511, 3645, 3807, 4185, 4371, 6345, 7285, 7533, 10935, 11421, 12555, 13113, 19035, 21855, 22599, 34263, 37665, 39339, 57105, 65565, 67797, 102789, 112995, 118017, 171315, 196695, 338985, 354051, 513945, 590085, 1062153, 1770255, 3186459, 5310765]⟩,
  ⟨45500535, [1, 3, 5, 9, 15, 19, 27, 45, 57, 73], [81, 95, 135, 171, 219, 243, 285, 365, 405, 513, 657, 729, 855, 1095, 1215, 1387, 1539, 1971, 2187, 2565, 3285, 3645, 4161, 4617, 5913, 6561, 6935, 7695, 9855, 10935, 12483, 13851, 17739, 20805, 23085, 29565, 32805, 37449, 41553, 53217, 62415, 69255, 88695, 112347, 124659, 159651, 187245, 207765, 266085, 337041, 478953, 561735, 623295, 798255, 1011123, 1685205, 2394765, 3033369, 5055615, 9100107, 15166845]⟩,
  ⟨13198545, [1, 3, 5, 9, 15, 17, 27, 45, 51, 71], [81, 85, 135, 153, 213, 243, 255, 355, 405, 459, 639, 729, 765, 1065, 1207, 1215, 1377, 1917, 2187, 2295, 3195, 3621, 3645, 4131, 5751, 6035, 6885, 9585, 10863, 10935, 12393, 17253, 18105, 20655, 28755, 32589, 37179, 51759, 54315, 61965, 86265, 97767, 155277, 162945, 185895, 258795, 293301, 488835, 776385, 879903, 1466505, 2639709, 4399515]⟩,
  ⟨285975, [1, 3, 5, 9, 15, 25, 31, 41, 45, 75, 93], [123, 155, 205, 225, 279, 369, 465, 615, 775, 1025, 1271, 1395, 1845, 2325, 3075, 3813, 6355, 6975, 9225, 11439, 19065, 31775, 57195, 95325]⟩,
  ⟨1449225, [1, 3, 5, 9, 15, 19, 25, 27, 45, 57, 75], [95, 113, 135, 171, 225, 285, 339, 475, 513, 565, 675, 855, 1017, 1425, 1695, 2147, 2565, 2825, 3051, 4275, 5085, 6441, 8475, 10735, 12825, 15255, 19323, 25425, 32205, 53675, 57969, 76275, 96615, 161025, 289845, 483075]⟩,
  ⟨18508581, [1, 3, 7, 9, 13, 21, 27, 31, 39, 63, 81], [91, 93, 117, 189, 217, 243, 273, 279, 351, 403, 567, 651, 729, 819, 837, 1053, 1209, 1701, 1953, 2187, 2457, 2511, 2821, 3159, 3627, 5103, 5859, 6561, 7371, 7533, 8463, 9477, 10881, 15309, 17577, 22113, 22599, 25389, 28431, 32643, 45927, 52731, 66339, 67797, 76167, 85293, 97929, 158193, 199017, 203391, 228501, 293787, 474579, 597051, 685503, 881361, 1423737, 2056509, 2644083, 6169527]⟩,
  ⟨3940245, [1, 3, 5, 9, 15, 23, 27, 45, 47, 69], [81, 115, 135, 141, 207, 235, 243, 345, 405, 423, 621, 705, 729, 1035, 1081, 1215, 1269, 1863, 2115, 3105, 3243, 3645, 3807, 5405, 5589, 6345, 9315, 9729, 11421, 16215, 16767, 19035, 27945, 29187, 34263, 48645, 57105, 83835, 87561, 145935, 171315, 262683, 437805, 788049, 1313415]⟩,
  ⟨58575, [1, 3, 5, 11, 15, 25, 33, 55, 71, 75, 165], [213, 275, 355, 781, 825, 1065, 1775, 2343, 3905, 5325, 11715, 19525]⟩,
  ⟨5771493, [1, 3, 7, 9, 13, 21, 27, 29, 39, 63, 81], [87, 91, 117, 189, 203, 243, 261, 273, 351, 377, 567, 609, 729, 783, 819, 1053, 1131, 1701, 1827, 2187, 2349, 2457, 2639, 3159, 3393, 5103, 5481, 7047, 7371, 7917, 9477, 10179, 15309, 16443, 21141, 22113, 23751, 28431, 30537, 49329, 63423, 66339, 71253, 91611, 147987, 199017, 213759, 274833, 443961, 641277, 824499, 1923831]⟩,
  ⟨255717, [1, 3, 7, 9, 11, 21, 27, 33, 41, 63, 77], [81, 99, 123, 189, 231, 287, 297, 369, 451, 567, 693, 861, 891, 1107, 1353, 2079, 2583, 3157, 3321, 4059, 6237, 7749, 9471, 12177, 23247, 28413, 36531, 85239]⟩,
  ⟨3587409, [1, 3, 7, 9, 19, 21, 27, 37, 57, 63], [81, 111, 133, 171, 189, 243, 259, 333, 399, 513, 567, 703, 729, 777, 999, 1197, 1539, 1701, 2109, 2331, 2997, 3591, 4617, 4921, 5103, 6327, 6993, 8991, 10773, 13851, 14763, 18981, 20979, 26973, 32319, 44289, 56943, 62937, 96957, 132867, 170829, 188811, 398601, 512487, 1195803]⟩,
  ⟨91791, [1, 3, 7, 9, 21, 31, 47, 63, 93, 141], [217, 279, 329, 423, 651, 987, 1457, 1953, 2961, 4371, 10199, 13113, 30597]⟩,
  ⟨1047285, [1, 3, 5, 9, 15, 17, 37, 45, 51, 85, 111], [153, 185, 255, 333, 555, 629, 765, 1369, 1665, 1887, 3145, 4107, 5661, 6845, 9435, 12321, 20535, 23273, 28305, 61605, 69819, 116365, 209457, 349095]⟩,
  ⟨44253945, [1, 3, 5, 9, 15, 19, 27, 45, 57, 71], [81, 95, 135, 171, 213, 243, 285, 355, 405, 513, 639, 729, 855, 1065, 1215, 1349, 1539, 1917, 2187, 2565, 3195, 3645, 4047, 4617, 5751, 6561, 6745, 7695, 9585, 10935, 12141, 13851, 17253, 20235, 23085, 28755, 32805, 36423, 41553, 51759, 60705, 69255, 86265, 109269, 124659, 155277, 182115, 207765, 258795, 327807, 465831, 546345, 623295, 776385, 983421, 1639035, 2329155, 2950263, 4917105, 8850789, 14751315]⟩,
  ⟨39989295, [1, 3, 5, 9, 15, 23, 27, 45, 53, 69], [81, 115, 135, 159, 207, 243, 265, 345, 405, 477, 621, 729, 795, 1035, 1215, 1219, 1431, 1863, 2187, 2385, 3105, 3645, 3657, 4293, 5589, 6095, 6561, 7155, 9315, 10935, 10971, 12879, 16767, 18285, 21465, 27945, 32805, 32913, 38637, 50301, 54855, 64395, 83835, 98739, 115911, 150903, 164565, 193185, 251505, 296217, 347733, 493695, 579555, 754515, 888651, 1481085, 1738665, 2665953, 4443255, 7997859, 13329765]⟩,
  ⟨40887, [1, 3, 7, 9, 11, 21, 33, 59, 63, 77], [99, 177, 231, 413, 531, 649, 693, 1239, 1947, 3717, 4543, 5841, 13629]⟩,
  ⟨2149335, [1, 3, 5, 9, 15, 27, 29, 45, 61, 81], [87, 135, 145, 183, 243, 261, 305, 405, 435, 549, 783, 915, 1215, 1305, 1647, 1769, 2349, 2745, 3915, 4941, 5307, 7047, 8235, 8845, 11745, 14823, 15921, 24705, 26535, 35235, 47763, 74115, 79605, 143289, 238815, 429867, 716445]⟩,
  ⟨4333905, [1, 3, 5, 9, 15, 27, 29, 41, 45, 81], [87, 123, 135, 145, 205, 243, 261, 369, 405, 435, 615, 729, 783, 1107, 1189, 1215, 1305, 1845, 2349, 3321, 3567, 3645, 3915, 5535, 5945, 7047, 9963, 10701, 11745, 16605, 17835, 21141, 29889, 32103, 35235, 49815, 53505, 96309, 105705, 149445, 160515, 288927, 481545, 866781, 1444635]⟩,
  ⟨155805, [1, 3, 5, 13, 15, 17, 39, 47, 51, 65], [85, 141, 195, 221, 235, 255, 611, 663, 705, 799, 1105, 1833, 2397, 3055, 3315, 3995, 9165, 10387, 11985, 31161, 51935]⟩,
  ⟨140679, [1, 3, 7, 9, 11, 21, 29, 33, 49, 63, 77], [87, 99, 147, 203, 231, 261, 319, 441, 539, 609, 693, 957, 1421, 1617, 1827, 2233, 2871, 4263, 4851, 6699, 12789, 15631, 20097, 46893]⟩,
  ⟨93177, [1, 3, 7, 9, 17, 21, 27, 29, 51, 63, 87], [119, 153, 189, 203, 261, 357, 459, 493, 609, 783, 1071, 1479, 1827, 3213, 3451, 4437, 5481, 10353, 13311, 31059]⟩]

-- Each initial interval is checked by a subset-sum bit mask. The remaining
-- listed divisors are checked one at a time by the interval overlap rule.
set_option maxRecDepth 1024 in
set_option maxHeartbeats 1200000 in
private theorem seeds_checked : seeds.all seedCheck = true := by decide +kernel

private def highCores : List ℕ := seeds.map Seed.base

/-- A certified abundant-size interval is propagated over prime powers in the coprime cofactor. -/
private def HasCoverSeed (n : ℕ) : Prop :=
  ∃ b ∈ highCores, b ∣ n ∧ b.Coprime (n / b) ∧
    ∀ p ∈ (n / b).primeFactors, (p + 1) * 240 ≤ 2 * b

private theorem hasCoverSeed_sound {n : ℕ} (ha : n.Abundant) (hc : HasCoverSeed n) :
    Dense n := by
  obtain ⟨b, hb, hd, hcp, hbound⟩ := hc
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
  have hcheck := List.all_eq_true.mp seeds_checked s hs
  have he : s.base * (n / s.base) = n := by rw [mul_comm]; exact Nat.div_mul_cancel hd
  have ht : n / s.base ≠ 0 := by
    intro h
    simp [h] at he
    exact ha.pos.ne' he.symm
  have hpos := Nat.pos_of_dvd_of_pos hd ha.pos
  have hg := dense_cofactor (n / s.base) ht hpos (seedSound hcheck) hcp
    (fun p hp hpd => hbound p (Nat.mem_primeFactors.mpr ⟨hp, hpd, ht⟩))
  exact he ▸ hg

-- In the small-excess branch, a row records a modulus and one list of its
-- distinct divisors. Rows with a modulus divisible by another modulus of the
-- same excess were dropped at generation time.

private def witnesses : ℕ → List (ℕ × List ℕ)
  | 2 => []
  | 6 => [
    (15, [1, 5])]
  | 10 => [
    (9, [1, 9]),
    (21, [3, 7])]
  | 14 => [
    (33, [3, 11]),
    (39, [1, 13]),
    (45, [5, 9])]
  | 18 => [
    (15, [3, 15]),
    (51, [1, 17]),
    (231, [7, 11])]
  | 22 => [
    (21, [1, 21]),
    (57, [3, 19]),
    (117, [9, 13]),
    (195, [1, 3, 5, 13]),
    (255, [5, 17])]
  | 26 => [
    (69, [3, 23]),
    (75, [1, 25]),
    (105, [5, 21]),
    (117, [1, 3, 9, 13]),
    (153, [9, 17]),
    (165, [11, 15]),
    (255, [1, 3, 5, 17]),
    (399, [7, 19])]
  | 30 => [
    (27, [3, 27]),
    (45, [1, 5, 9, 15]),
    (63, [9, 21]),
    (75, [5, 25]),
    (87, [1, 29]),
    (105, [1, 3, 5, 21]),
    (153, [1, 3, 9, 17]),
    (165, [1, 3, 11, 15]),
    (399, [1, 3, 7, 19]),
    (483, [7, 23]),
    (627, [11, 19]),
    (663, [13, 17])]
  | 34 => [
    (33, [1, 33]),
    (63, [1, 3, 9, 21]),
    (75, [1, 3, 5, 25]),
    (93, [3, 31]),
    (105, [1, 5, 7, 21]),
    (195, [1, 5, 13, 15]),
    (273, [13, 21]),
    (285, [15, 19]),
    (435, [5, 29]),
    (483, [1, 3, 7, 23]),
    (663, [1, 3, 13, 17]),
    (765, [3, 5, 9, 17])]
  | 38 => [
    (63, [1, 7, 9, 21]),
    (105, [3, 35]),
    (111, [1, 37]),
    (165, [5, 33]),
    (225, [1, 3, 9, 25]),
    (255, [1, 5, 15, 17]),
    (261, [9, 29]),
    (273, [1, 3, 13, 21]),
    (285, [1, 3, 15, 19]),
    (297, [11, 27]),
    (345, [15, 23]),
    (357, [17, 21]),
    (435, [1, 3, 5, 29]),
    (585, [1, 9, 13, 15]),
    (651, [7, 31]),
    (759, [1, 3, 11, 23]),
    (975, [13, 25]),
    (1683, [1, 9, 11, 17]),
    (4389, [1, 7, 11, 19])]
  | 42 => [
    (39, [3, 39]),
    (99, [9, 33]),
    (105, [7, 35]),
    (123, [1, 41]),
    (135, [15, 27]),
    (165, [1, 3, 5, 33]),
    (225, [3, 5, 9, 25]),
    (231, [3, 7, 11, 21]),
    (261, [1, 3, 9, 29]),
    (285, [3, 5, 15, 19]),
    (345, [1, 3, 15, 23]),
    (357, [1, 3, 17, 21]),
    (555, [5, 37]),
    (651, [1, 3, 7, 31]),
    (765, [1, 9, 15, 17]),
    (1023, [11, 31]),
    (1275, [17, 25]),
    (1311, [19, 23]),
    (1449, [3, 7, 9, 23])]
  | 46 => [
    (45, [1, 45]),
    (75, [1, 5, 15, 25]),
    (99, [1, 3, 9, 33]),
    (105, [1, 3, 7, 35]),
    (129, [3, 43]),
    (189, [3, 7, 9, 27]),
    (273, [7, 39]),
    (333, [9, 37]),
    (345, [3, 5, 15, 23]),
    (357, [1, 7, 17, 21]),
    (429, [13, 33]),
    (465, [15, 31]),
    (513, [19, 27]),
    (555, [1, 3, 5, 37]),
    (615, [5, 41]),
    (1023, [1, 3, 11, 31]),
    (1131, [1, 3, 13, 29]),
    (1311, [1, 3, 19, 23]),
    (1479, [17, 29]),
    (1827, [1, 7, 9, 29]),
    (2691, [1, 9, 13, 23]),
    (2805, [3, 11, 15, 17]),
    (2907, [1, 9, 17, 19]),
    (3135, [1, 11, 15, 19]),
    (3315, [1, 13, 15, 17]),
    (4785, [1, 5, 11, 29])]
  | 50 => [
    (45, [5, 45]),
    (105, [15, 35]),
    (141, [3, 47]),
    (147, [1, 49]),
    (165, [1, 5, 11, 33]),
    (273, [1, 3, 7, 39]),
    (297, [3, 9, 11, 27]),
    (333, [1, 3, 9, 37]),
    (351, [1, 9, 13, 27]),
    (369, [9, 41]),
    (399, [3, 7, 19, 21]),
    (429, [11, 39]),
    (435, [1, 5, 15, 29]),
    (465, [1, 3, 15, 31]),
    (513, [1, 3, 19, 27]),
    (561, [17, 33]),
    (609, [21, 29]),
    (615, [1, 3, 5, 41]),
    (621, [23, 27]),
    (693, [1, 7, 9, 33]),
    (903, [7, 43]),
    (1071, [3, 9, 17, 21]),
    (1275, [3, 5, 17, 25]),
    (1425, [1, 5, 19, 25]),
    (1443, [13, 37]),
    (1479, [1, 3, 17, 29]),
    (1767, [19, 31]),
    (1953, [3, 7, 9, 31]),
    (2871, [1, 9, 11, 29]),
    (3315, [5, 13, 15, 17]),
    (3519, [1, 9, 17, 23]),
    (3705, [3, 13, 15, 19]),
    (6555, [3, 5, 19, 23]),
    (7161, [1, 7, 11, 31]),
    (8211, [3, 7, 17, 23]),
    (12597, [1, 13, 17, 19])]
  | 54 => [
    (45, [9, 45]),
    (51, [3, 51]),
    (99, [1, 9, 11, 33]),
    (105, [1, 3, 15, 35]),
    (159, [1, 53]),
    (165, [1, 5, 15, 33]),
    (195, [15, 39]),
    (231, [21, 33]),
    (369, [1, 3, 9, 41]),
    (429, [1, 3, 11, 39]),
    (465, [3, 5, 15, 31]),
    (483, [3, 7, 21, 23]),
    (609, [1, 3, 21, 29]),
    (621, [1, 3, 23, 27]),
    (819, [1, 3, 7, 9, 13, 21]),
    (903, [1, 3, 7, 43]),
    (987, [7, 47]),
    (1419, [11, 43]),
    (1443, [1, 3, 13, 37]),
    (1599, [13, 41]),
    (1725, [1, 5, 23, 25]),
    (1767, [1, 3, 19, 31]),
    (2139, [23, 31]),
    (2175, [25, 29]),
    (2331, [1, 7, 9, 37]),
    (3393, [3, 9, 13, 29]),
    (3591, [1, 7, 19, 27]),
    (3627, [1, 9, 13, 31]),
    (3933, [3, 9, 19, 23]),
    (5187, [1, 13, 19, 21]),
    (8265, [1, 5, 19, 29]),
    (8463, [3, 7, 13, 31]),
    (14421, [1, 11, 19, 23])]
  | 58 => [
    (45, [1, 3, 9, 45]),
    (57, [1, 57]),
    (105, [1, 7, 15, 35]),
    (165, [3, 55]),
    (189, [1, 9, 21, 27]),
    (195, [1, 3, 15, 39]),
    (231, [1, 3, 21, 33]),
    (357, [7, 51]),
    (429, [1, 11, 13, 33]),
    (441, [9, 49]),
    (555, [1, 5, 15, 37]),
    (609, [1, 7, 21, 29]),
    (645, [15, 43]),
    (777, [21, 37]),
    (795, [5, 53]),
    (819, [3, 7, 9, 39]),
    (837, [27, 31]),
    (987, [1, 3, 7, 47]),
    (1275, [1, 15, 17, 25]),
    (1419, [1, 3, 11, 43]),
    (1551, [11, 47]),
    (1599, [1, 3, 13, 41]),
    (1887, [1, 3, 17, 37]),
    (2091, [17, 41]),
    (2139, [1, 3, 23, 31]),
    (2175, [1, 3, 25, 29]),
    (2583, [1, 7, 9, 41]),
    (3663, [1, 9, 11, 37]),
    (4437, [3, 9, 17, 29]),
    (4743, [1, 9, 17, 31]),
    (5049, [3, 11, 17, 27]),
    (5865, [3, 15, 17, 23]),
    (5967, [1, 13, 17, 27]),
    (6279, [1, 13, 21, 23]),
    (10005, [1, 5, 23, 29]),
    (16269, [1, 11, 17, 29])]
  | 62 => [
    (45, [3, 5, 9, 45]),
    (105, [1, 5, 21, 35]),
    (117, [1, 9, 13, 39]),
    (165, [3, 11, 15, 33]),
    (177, [3, 59]),
    (183, [1, 61]),
    (195, [3, 5, 15, 39]),
    (231, [1, 7, 21, 33]),
    (273, [3, 7, 13, 39]),
    (285, [5, 57]),
    (357, [1, 3, 7, 51]),
    (441, [1, 3, 9, 49]),
    (477, [9, 53]),
    (561, [11, 51]),
    (615, [1, 5, 15, 41]),
    (621, [3, 9, 23, 27]),
    (645, [1, 3, 15, 43]),
    (651, [3, 7, 21, 31]),
    (705, [15, 47]),
    (741, [1, 3, 19, 39]),
    (777, [1, 3, 21, 37]),
    (795, [1, 3, 5, 53]),
    (837, [1, 3, 27, 31]),
    (861, [21, 41]),
    (897, [23, 39]),
    (957, [29, 33]),
    (1275, [5, 15, 17, 25]),
    (1551, [1, 3, 11, 47]),
    (1827, [3, 9, 21, 29]),
    (1881, [1, 9, 19, 33]),
    (2091, [1, 3, 17, 41]),
    (2175, [3, 5, 25, 29]),
    (2325, [1, 5, 25, 31]),
    (2451, [19, 43]),
    (2709, [3, 7, 9, 43]),
    (2775, [25, 37]),
    (3591, [7, 9, 19, 27]),
    (4059, [1, 9, 11, 41]),
    (5301, [3, 9, 19, 31]),
    (6003, [1, 9, 23, 29]),
    (7395, [1, 15, 17, 29]),
    (9435, [3, 5, 17, 37]),
    (10695, [3, 5, 23, 31]),
    (14007, [3, 7, 23, 29]),
    (15873, [1, 11, 13, 37]),
    (19227, [3, 13, 17, 29]),
    (19437, [1, 11, 19, 31]),
    (20553, [1, 13, 17, 31]),
    (22287, [3, 17, 19, 23]),
    (27531, [1, 3, 7, 9, 19, 23])]
  | 66 => [
    (45, [1, 5, 15, 45]),
    (63, [3, 63]),
    (105, [3, 7, 21, 35]),
    (165, [11, 55]),
    (171, [9, 57]),
    (195, [1, 65]),
    (231, [1, 11, 21, 33]),
    (255, [15, 51]),
    (285, [1, 3, 5, 57]),
    (351, [27, 39]),
    (429, [3, 11, 13, 39]),
    (477, [1, 3, 9, 53]),
    (561, [1, 3, 11, 51]),
    (627, [3, 11, 19, 33]),
    (645, [3, 5, 15, 43]),
    (705, [1, 3, 15, 47]),
    (777, [1, 7, 21, 37]),
    (783, [1, 9, 27, 29]),
    (861, [1, 3, 21, 41]),
    (897, [1, 3, 23, 39]),
    (915, [5, 61]),
    (957, [1, 3, 29, 33]),
    (1239, [7, 59]),
    (1725, [3, 15, 23, 25]),
    (1911, [1, 3, 13, 49]),
    (1989, [1, 9, 17, 39]),
    (2067, [13, 53]),
    (2277, [1, 9, 23, 33]),
    (2451, [1, 3, 19, 43]),
    (2499, [17, 49]),
    (2679, [19, 47]),
    (2775, [1, 3, 25, 37]),
    (2967, [23, 43]),
    (3075, [25, 41]),
    (3219, [29, 37]),
    (4257, [3, 9, 11, 43]),
    (4641, [3, 7, 17, 39]),
    (4797, [3, 9, 13, 41]),
    (5031, [1, 9, 13, 43]),
    (5187, [1, 7, 19, 39]),
    (5661, [3, 9, 17, 37]),
    (6417, [3, 9, 23, 31]),
    (7917, [3, 13, 21, 29]),
    (8463, [1, 13, 21, 31]),
    (9177, [3, 19, 21, 23]),
    (11739, [3, 7, 13, 43]),
    (12765, [1, 5, 23, 37]),
    (13485, [1, 5, 29, 31]),
    (22971, [3, 13, 19, 31]),
    (23529, [1, 11, 23, 31]),
    (28101, [1, 17, 19, 29])]
  | 70 => [
    (45, [1, 9, 15, 45]),
    (63, [7, 63]),
    (69, [1, 69]),
    (147, [21, 49]),
    (165, [15, 55]),
    (171, [1, 3, 9, 57]),
    (195, [5, 65]),
    (201, [3, 67]),
    (255, [1, 3, 15, 51]),
    (273, [3, 7, 21, 39]),
    (297, [1, 9, 27, 33]),
    (351, [1, 3, 27, 39]),
    (525, [3, 7, 25, 35]),
    (549, [9, 61]),
    (663, [1, 13, 17, 39]),
    (705, [3, 5, 15, 47]),
    (741, [13, 57]),
    (837, [3, 9, 27, 31]),
    (861, [1, 7, 21, 41]),
    (915, [1, 3, 5, 61]),
    (969, [19, 51]),
    (1161, [27, 43]),
    (1209, [31, 39]),
    (1221, [33, 37]),
    (1239, [1, 3, 7, 59]),
    (1287, [1, 3, 9, 11, 13, 33]),
    (1683, [9, 11, 17, 33]),
    (1947, [11, 59]),
    (1995, [1, 5, 7, 57]),
    (2067, [1, 3, 13, 53]),
    (2175, [1, 15, 25, 29]),
    (2679, [1, 3, 19, 47]),
    (2703, [17, 53]),
    (2775, [3, 5, 25, 37]),
    (3045, [1, 5, 29, 35]),
    (3075, [1, 3, 25, 41]),
    (3219, [1, 3, 29, 37]),
    (3255, [1, 3, 31, 35]),
    (3567, [29, 41]),
    (3885, [5, 7, 21, 37]),
    (3927, [1, 7, 11, 51]),
    (4389, [7, 11, 19, 33]),
    (4515, [1, 5, 21, 43]),
    (4653, [3, 9, 11, 47]),
    (5499, [1, 9, 13, 47]),
    (6273, [3, 9, 17, 41]),
    (6579, [1, 9, 17, 43]),
    (6699, [1, 7, 29, 33]),
    (7161, [7, 11, 21, 31]),
    (8091, [1, 9, 29, 31]),
    (8835, [5, 15, 19, 31]),
    (10353, [3, 17, 21, 29]),
    (11067, [1, 17, 21, 31]),
    (11571, [1, 19, 21, 29]),
    (12255, [3, 5, 19, 43]),
    (15351, [3, 7, 17, 43]),
    (17157, [1, 7, 19, 43]),
    (18447, [3, 11, 13, 43]),
    (18879, [3, 7, 29, 31]),
    (23001, [1, 11, 17, 41])]
  | 74 => [
    (45, [5, 9, 15, 45]),
    (63, [1, 3, 7, 63]),
    (105, [3, 15, 21, 35]),
    (147, [1, 3, 21, 49]),
    (165, [1, 3, 15, 55]),
    (195, [1, 3, 5, 65]),
    (213, [3, 71]),
    (219, [1, 73]),
    (255, [1, 5, 17, 51]),
    (273, [1, 13, 21, 39]),
    (297, [3, 11, 27, 33]),
    (345, [5, 69]),
    (549, [1, 3, 9, 61]),
    (741, [1, 3, 13, 57]),
    (795, [1, 5, 15, 53]),
    (885, [15, 59]),
    (903, [3, 7, 21, 43]),
    (957, [1, 11, 29, 33]),
    (969, [17, 57]),
    (999, [1, 9, 27, 37]),
    (1113, [21, 53]),
    (1161, [1, 3, 27, 43]),
    (1173, [23, 51]),
    (1209, [1, 3, 31, 39]),
    (1221, [1, 3, 33, 37]),
    (1269, [27, 47]),
    (1353, [33, 41]),
    (1407, [7, 67]),
    (1683, [3, 9, 11, 51]),
    (1947, [1, 3, 11, 59]),
    (1989, [1, 9, 13, 51]),
    (2175, [5, 15, 25, 29]),
    (2325, [3, 15, 25, 31]),
    (2379, [13, 61]),
    (2691, [3, 9, 23, 39]),
    (2703, [1, 3, 17, 53]),
    (3069, [1, 9, 31, 33]),
    (3075, [3, 5, 25, 41]),
    (3225, [1, 5, 25, 43]),
    (3243, [1, 3, 23, 47]),
    (3567, [1, 3, 29, 41]),
    (3927, [3, 17, 21, 33]),
    (3999, [31, 43]),
    (4389, [1, 19, 21, 33]),
    (5247, [1, 9, 11, 53]),
    (5313, [7, 11, 23, 33]),
    (7161, [3, 7, 31, 33]),
    (7191, [1, 9, 17, 47]),
    (7293, [11, 13, 17, 33]),
    (7353, [3, 9, 19, 43]),
    (8487, [1, 9, 23, 41]),
    (8835, [1, 3, 5, 15, 19, 31]),
    (9177, [1, 3, 7, 19, 21, 23]),
    (9867, [1, 11, 23, 39]),
    (10353, [7, 17, 21, 29]),
    (10545, [3, 15, 19, 37]),
    (12369, [3, 19, 21, 31]),
    (13311, [1, 17, 27, 29]),
    (13395, [3, 5, 19, 47]),
    (14007, [1, 21, 23, 29]),
    (16095, [3, 5, 29, 37]),
    (16779, [3, 7, 17, 47]),
    (17205, [1, 5, 31, 37]),
    (18753, [1, 7, 19, 47]),
    (19803, [3, 7, 23, 41]),
    (20163, [3, 11, 13, 47]),
    (22533, [1, 7, 29, 37]),
    (24123, [3, 11, 17, 43]),
    (26961, [1, 11, 19, 43]),
    (27183, [3, 13, 17, 41]),
    (28509, [1, 13, 17, 43]),
    (33189, [1, 13, 23, 37]),
    (38019, [3, 19, 23, 29]),
    (40641, [1, 19, 23, 31])]
  | 78 => [
    (45, [1, 3, 5, 9, 15, 45]),
    (75, [3, 75]),
    (105, [7, 15, 21, 35]),
    (147, [1, 7, 21, 49]),
    (153, [1, 9, 17, 51]),
    (165, [3, 5, 15, 55]),
    (195, [13, 65]),
    (207, [9, 69]),
    (231, [1, 77]),
    (285, [1, 5, 15, 57]),
    (345, [1, 3, 5, 69]),
    (351, [3, 9, 27, 39]),
    (357, [3, 7, 17, 51]),
    (399, [21, 57]),
    (885, [1, 3, 15, 59]),
    (897, [3, 13, 23, 39]),
    (969, [1, 3, 17, 57]),
    (987, [3, 7, 21, 47]),
    (1023, [3, 11, 31, 33]),
    (1095, [5, 73]),
    (1107, [1, 9, 27, 41]),
    (1113, [1, 3, 21, 53]),
    (1173, [1, 3, 23, 51]),
    (1269, [1, 3, 27, 47]),
    (1353, [1, 3, 33, 41]),
    (1407, [1, 3, 7, 67]),
    (1491, [7, 71]),
    (1881, [1, 9, 11, 57]),
    (2211, [11, 67]),
    (2331, [1, 3, 7, 9, 21, 37]),
    (2379, [1, 3, 13, 61]),
    (2583, [7, 9, 21, 41]),
    (3111, [17, 61]),
    (3363, [19, 59]),
    (3393, [1, 9, 29, 39]),
    (3717, [3, 7, 9, 59]),
    (3843, [1, 7, 9, 61]),
    (3999, [1, 3, 31, 43]),
    (4371, [31, 47]),
    (4551, [37, 41]),
    (5481, [1, 21, 27, 29]),
    (5859, [1, 3, 7, 9, 27, 31]),
    (6201, [3, 9, 13, 53]),
    (7293, [3, 11, 13, 51]),
    (7917, [3, 7, 29, 39]),
    (8037, [3, 9, 19, 47]),
    (8127, [1, 7, 27, 43]),
    (8463, [1, 7, 31, 39]),
    (9435, [1, 3, 5, 15, 17, 37]),
    (9657, [3, 9, 29, 37]),
    (10101, [7, 13, 21, 37]),
    (10323, [1, 9, 31, 37]),
    (10455, [5, 15, 17, 41]),
    (10965, [3, 15, 17, 43]),
    (10989, [3, 11, 27, 37]),
    (11193, [3, 13, 21, 41]),
    (11739, [1, 13, 21, 43]),
    (12441, [3, 13, 29, 33]),
    (13485, [3, 15, 29, 31]),
    (13515, [3, 5, 17, 53]),
    (14421, [3, 19, 23, 33]),
    (14877, [3, 19, 27, 29]),
    (14973, [3, 21, 23, 31]),
    (15903, [1, 19, 27, 31]),
    (17835, [3, 5, 29, 41]),
    (18705, [1, 5, 29, 43]),
    (19065, [1, 5, 31, 41]),
    (22737, [1, 11, 13, 53]),
    (24087, [3, 7, 31, 37]),
    (24969, [1, 7, 29, 41]),
    (26367, [3, 11, 17, 47]),
    (29469, [1, 11, 19, 47]),
    (31161, [1, 13, 17, 47]),
    (31863, [3, 13, 19, 43]),
    (32637, [1, 11, 23, 43]),
    (35409, [1, 11, 29, 37]),
    (45849, [1, 17, 29, 31]),
    (82251, [9, 13, 19, 37])]
  | _ => []

private def lowCores (e : ℕ) : List ℕ := (witnesses e).map Prod.fst

private def lowCheck (e : ℕ) (row : ℕ × List ℕ) : Bool :=
  decide row.2.Nodup && row.2.all (fun d => decide (d ∣ row.1)) &&
    (row.2.sum == e)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1500000 in
private theorem low_checked (k : Fin 20) :
    (witnesses (4 * k.val + 2)).all (lowCheck (4 * k.val + 2)) = true := by
  fin_cases k <;> decide +kernel

private theorem lowCore_sound {n : ℕ} (ha : n.Abundant) (he : excess n < 80)
    (hm : excess n % 4 = 2) (hn : 3 * excess n < 2 * n)
    (h : ∃ b ∈ lowCores (excess n), b ∣ n) : n.Pseudoperfect := by
  obtain ⟨b, hbm, hbd⟩ := h
  obtain ⟨⟨c, ds⟩, hc, rfl⟩ := List.mem_map.mp hbm
  let k : Fin 20 := ⟨excess n / 4, by omega⟩
  have hk : 4 * k.val + 2 = excess n := by change 4 * (excess n / 4) + 2 = excess n; omega
  have hh := low_checked k
  rw [hk] at hh
  have hv := List.all_eq_true.mp hh _ hc
  simp only [lowCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨hnd, hd⟩, hsum⟩ := hv
  have hs : (∑ d ∈ ds.toFinset, d) = excess n := by
    simpa only [id_eq, List.map_id, hsum] using List.sum_toFinset id hnd
  apply pseudoperfect_of_excess_subset ha (t := ds.toFinset) _ hs
  intro d hd'
  have hle : d ≤ ∑ d ∈ ds.toFinset, d :=
    Finset.single_le_sum (f := id) (fun a _ => Nat.zero_le a) hd'
  exact Nat.mem_properDivisors.mpr ⟨(hd d (List.mem_toFinset.mp hd')).trans hbd, by omega⟩

/-- Remaining large-excess cases, excluding every certified interval seed and its bounded cofactor class. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 ∈ Finset.Icc 1 21 →
    excess n % 4 = 2 → 80 ≤ excess n → excess n < sigma 1 (ordCompl[3] n) →
    ¬ HasCoverSeed n → n.Pseudoperfect

/-- A finite-table divisibility problem: no subset-sum reasoning remains in the small-excess step. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → n.factorization 3 ∈ Finset.Icc 1 21 →
    excess n % 4 = 2 → excess n < 80 → ∃ b ∈ lowCores (excess n), b ∣ n

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H1 := by
  intro high low n hn ho ha hd h3 hcard
  have hval := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' h3
  have hb : n.factorization 3 ∈ Finset.Icc 1 21 :=
    Finset.mem_Icc.mpr ⟨hval, exponent_three_le hn ho ha.pos.ne' h3 hcard⟩
  have hmod := excess_mod hn ho ha hcard hd
  have hE := excess_lt_two_thirds ha h3 hd
  by_cases he : 80 ≤ excess n
  · by_cases hs : HasCoverSeed n
    · exact dense_to_pseudo ha he hE (hasCoverSeed_sound ha hs)
    · exact high n hn ho ha hd h3 hcard hb hmod he
        (excess_lt_sigma_ordCompl3 ha.pos.ne' hval hd) hs
  · exact lowCore_sound ha (not_le.mp he) hmod hE
      (low n hn ho ha hd h3 hcard hb hmod (not_le.mp he))

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R2
