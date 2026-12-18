import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R4.H2.R1.H2.R1.H2.R1.H2

The primes have upper Banach density zero: for any `k`, choose `B = 2 ^ (4 * k)` and let `M` be
the primorial `∏_{p ≤ B, prime} p`. By unique prime factorization on `Finset.Icc 1 B`,
`∑ n ∈ Icc 1 B, 1 / n ≤ ∏ p ≤ B, (p / (p - 1)) = M / M.totient`, while dyadic grouping gives
`∑ n ∈ Icc 1 (2 ^ m), 1 / n ≥ 1 + m / 2`. Hence `2 * k * M.totient ≤ M`. Every prime in
`Finset.Ioc a (a + n)` is either `≤ B` or coprime to `M`, giving at most
`B + M.totient * (n / M + 1)` primes; for `n ≥ 2 * k * (B + M.totient)` this is at most `n / k`.
-/

open Finset

private lemma harmonic_two_pow_ge (m : ℕ) :
    (1 : ℚ) + (m : ℚ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℚ) / (n : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (2 ^ (m + 1)) =
        Finset.Icc 1 (2 ^ m) ∪ Finset.Ioc (2 ^ m) (2 ^ (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ m)) (Finset.Ioc (2 ^ m) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := (Finset.mem_Icc.mp hx1).2
      have := (Finset.mem_Ioc.mp hx2).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 : ℚ) / 2 ≤ ∑ n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℚ) / (n : ℚ) := by
      have hterm : ∀ n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)),
          (1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ) ≤ (1 : ℚ) / (n : ℚ) := by
        intro n hn
        have hn1 : 0 < n := by
          have := (Finset.mem_Ioc.mp hn).1
          have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
          omega
        have hn2 : (n : ℚ) ≤ ((2 ^ (m + 1) : ℕ) : ℚ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
        gcongr
      calc (1 : ℚ) / 2
          = ((Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))).card : ℚ) * ((1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ)) := by
            rw [Nat.card_Ioc]
            have hsub : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [pow_succ]; omega
            rw [hsub]
            push_cast
            rw [pow_succ]
            have hpos : (2 : ℚ) ^ m ≠ 0 := by positivity
            field_simp
        _ = ∑ _n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℚ) / (n : ℚ) :=
            Finset.sum_le_sum hterm
    push_cast
    linarith

private lemma geom_sum_inv_prime_le (p B : ℕ) (hp : p.Prime) :
    ∑ e ∈ Finset.range (B + 1), ((1 : ℚ) / (p : ℚ)) ^ e ≤ (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by positivity
  have hp1_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
    have : 0 < p - 1 := by omega
    exact_mod_cast this
  have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
  have hne : (1 : ℚ) / (p : ℚ) ≠ 1 := by
    intro h1
    have : (1 : ℚ) = (p : ℚ) := (div_eq_one_iff_eq hp_pos.ne').mp h1
    have : 1 = p := by exact_mod_cast this
    omega
  rw [geom_sum_eq hne]
  have h1 : (1 : ℚ) / (p : ℚ) - 1 = -(((p - 1 : ℕ) : ℚ) / (p : ℚ)) := by
    rw [hcast]; field_simp; ring
  have h2 : ((1 : ℚ) / (p : ℚ)) ^ (B + 1) - 1 = -(1 - ((1 : ℚ) / (p : ℚ)) ^ (B + 1)) := by ring
  rw [h1, h2, neg_div_neg_eq]
  have hle1 : 1 - ((1 : ℚ) / (p : ℚ)) ^ (B + 1) ≤ 1 := by
    have : (0 : ℚ) ≤ ((1 : ℚ) / (p : ℚ)) ^ (B + 1) := by positivity
    linarith
  calc (1 - ((1 : ℚ) / (p : ℚ)) ^ (B + 1)) / (((p - 1 : ℕ) : ℚ) / (p : ℚ))
      ≤ 1 / (((p - 1 : ℕ) : ℚ) / (p : ℚ)) := by gcongr
    _ = (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by rw [one_div_div]

private lemma sum_smooth_le_euler_prod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℕ) :
    ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n.primeFactors ⊆ P), (1 : ℚ) / (n : ℚ) ≤
      ∏ p ∈ P, ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) := by
  induction P using Finset.induction with
  | empty =>
    have hsub : (Finset.Icc 1 B).filter (fun n => n.primeFactors ⊆ ∅) ⊆ {1} := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hpf⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hemp : n.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have hfac := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization, hemp, Finset.prod_empty] at hfac
      exact Finset.mem_singleton.mpr hfac.symm
    calc ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n.primeFactors ⊆ ∅), (1 : ℚ) / (n : ℚ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℚ) / (n : ℚ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro _ _ _; positivity
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) := rfl
  | insert q s hqs ih =>
    have hqp : q.Prime := hP q (Finset.mem_insert_self q s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    let S1 := (Finset.Icc 1 B).filter (fun n => n.primeFactors ⊆ insert q s)
    let S0 := (Finset.Icc 1 B).filter (fun n => n.primeFactors ⊆ s)
    let f : ℕ → ℕ × ℕ := fun n => (n.factorization q, n / q ^ n.factorization q)
    have hinj : Set.InjOn f (S1 : Set ℕ) := by
      intro a _ b _ hab
      dsimp only [f] at hab
      have h1 : a.factorization q = b.factorization q := congrArg Prod.fst hab
      have h2 : a / q ^ a.factorization q = b / q ^ b.factorization q := congrArg Prod.snd hab
      have ha_eq : q ^ a.factorization q * (a / q ^ a.factorization q) = a :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd a q)
      have hb_eq : q ^ b.factorization q * (b / q ^ b.factorization q) = b :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd b q)
      rw [← ha_eq, ← hb_eq, h2, h1]
    have hmaps : S1.image f ⊆ Finset.range (B + 1) ×ˢ S0 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.mp hn with ⟨hnI, hpf⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hnB : n ≤ B := (Finset.mem_Icc.mp hnI).2
      have he_lt : n.factorization q < B + 1 := by
        have h1 : q ^ n.factorization q ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n q)
        have h2 : n.factorization q < 2 ^ n.factorization q := Nat.lt_two_pow_self
        have h3 : 2 ^ n.factorization q ≤ q ^ n.factorization q :=
          Nat.pow_le_pow_left hqp.two_le _
        omega
      let m := n / q ^ n.factorization q
      have hmul : q ^ n.factorization q * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hmul; omega
      have hmB : m ≤ B := le_trans (Nat.div_le_self n _) hnB
      have hmpf : m.primeFactors ⊆ s := by
        intro r hr
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hrm : r ∣ m := Nat.dvd_of_mem_primeFactors hr
        have hrn : r ∣ n := hrm.trans ⟨q ^ n.factorization q, by rw [mul_comm]; exact hmul.symm⟩
        have hr_in : r ∈ insert q s := hpf (Nat.mem_primeFactors.mpr ⟨hrp, hrn, by omega⟩)
        rcases Finset.mem_insert.mp hr_in with rfl | hrs
        · exfalso
          have hdvd_next : r ^ (n.factorization r + 1) ∣ n := by
            rw [pow_succ]
            conv_rhs => rw [← hmul]
            exact Nat.mul_dvd_mul_left _ hrm
          have hle := (hrp.pow_dvd_iff_le_factorization (by omega)).mp hdvd_next
          omega
        · exact hrs
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmB⟩, hmpf⟩⟩
    have hterm : ∀ n ∈ S1, (1 : ℚ) / (n : ℚ) = ((1 : ℚ) / (q : ℚ)) ^ (f n).1 * ((1 : ℚ) / ((f n).2 : ℚ)) := by
      intro n _
      dsimp only [f]
      have hmul : q ^ n.factorization q * (n / q ^ n.factorization q) = n :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
      have hcast : (n : ℚ) = (q : ℚ) ^ n.factorization q * ((n / q ^ n.factorization q : ℕ) : ℚ) := by
        exact_mod_cast hmul.symm
      rw [hcast, one_div_pow, one_div_mul_one_div]
    calc ∑ n ∈ S1, (1 : ℚ) / (n : ℚ)
        = ∑ n ∈ S1, ((1 : ℚ) / (q : ℚ)) ^ (f n).1 * ((1 : ℚ) / ((f n).2 : ℚ)) :=
          Finset.sum_congr rfl hterm
      _ = ∑ y ∈ S1.image f, ((1 : ℚ) / (q : ℚ)) ^ y.1 * ((1 : ℚ) / (y.2 : ℚ)) :=
          (Finset.sum_image (f := fun y : ℕ × ℕ => ((1 : ℚ) / (q : ℚ)) ^ y.1 * ((1 : ℚ) / (y.2 : ℚ)))
            (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ y ∈ Finset.range (B + 1) ×ˢ S0, ((1 : ℚ) / (q : ℚ)) ^ y.1 * ((1 : ℚ) / (y.2 : ℚ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hmaps
          intro _ _ _; positivity
      _ = (∑ e ∈ Finset.range (B + 1), ((1 : ℚ) / (q : ℚ)) ^ e) *
            (∑ m ∈ S0, (1 : ℚ) / (m : ℚ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          dsimp only
          rw [← Finset.mul_sum]
      _ ≤ ((q : ℚ) / ((q - 1 : ℕ) : ℚ)) * ∏ p ∈ s, ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) := by
          apply mul_le_mul (geom_sum_inv_prime_le q B hqp) (ih hs)
          · exact Finset.sum_nonneg fun _ _ => by positivity
          · positivity
      _ = ∏ p ∈ insert q s, ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) := by rw [Finset.prod_insert hqs]

private lemma harmonic_le_euler_prod (B : ℕ) :
    let P := (Finset.Icc 1 B).filter Nat.Prime
    ∑ n ∈ Finset.Icc 1 B, (1 : ℚ) / (n : ℚ) ≤
      ∏ p ∈ P, ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) := by
  intro P
  have heq : (Finset.Icc 1 B).filter (fun n => n.primeFactors ⊆ P) = Finset.Icc 1 B := by
    rw [Finset.filter_eq_self]
    intro n hn q hq
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnB : n ≤ B := (Finset.mem_Icc.mp hn).2
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hqle : q ≤ n := Nat.le_of_dvd (by omega) hqd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.pos, by omega⟩, hqp⟩
  rw [← heq]
  exact sum_smooth_le_euler_prod P (fun p hp => (Finset.mem_filter.mp hp).2) B

private lemma totient_primorial (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).totient = ∏ p ∈ P, (p - 1) := by
  induction P using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hap : a.Prime := hP a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [hap.coprime_iff_not_dvd]
      intro hd
      obtain ⟨q, hqs, haq⟩ := (Prime.dvd_finsetProd_iff hap.prime _).mp hd
      have := (Nat.prime_dvd_prime_iff_eq hap (hs q hqs)).mp haq
      exact ha (this ▸ hqs)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
      Nat.totient_prime hap, ih hs]

private lemma card_Ioc_modEq_le (a n M r : ℕ) (_hM : 0 < M) :
    ((Finset.Ioc a (a + n)).filter (fun x => x % M = r)).card ≤ n / M + 1 := by
  let f : ℕ → ℕ := fun x => (x - (a + 1)) / M
  have hinj : Set.InjOn f (((Finset.Ioc a (a + n)).filter (fun x => x % M = r)) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    have hxa : a + 1 ≤ x := by have := (Finset.mem_Ioc.mp hx'.1).1; omega
    have hya : a + 1 ≤ y := by have := (Finset.mem_Ioc.mp hy'.1).1; omega
    have hmod_sub : (x - (a + 1)) % M = (y - (a + 1)) % M := by
      have h1 : x ≡ y [MOD M] := hx'.2.trans hy'.2.symm
      have h2 : (x - (a + 1)) + (a + 1) ≡ (y - (a + 1)) + (a + 1) [MOD M] := by
        simpa [Nat.sub_add_cancel hxa, Nat.sub_add_cancel hya] using h1
      exact Nat.ModEq.add_right_cancel' (a + 1) h2
    dsimp only [f] at hxy
    have heq : x - (a + 1) = y - (a + 1) := by
      rw [← Nat.div_add_mod (x - (a + 1)) M, ← Nat.div_add_mod (y - (a + 1)) M, hxy, hmod_sub]
    omega
  have hmaps : ((Finset.Ioc a (a + n)).filter (fun x => x % M = r)).image f ⊆
      Finset.range (n / M + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
    have hle : (x - (a + 1)) / M ≤ n / M := Nat.div_le_div_right (by omega)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  calc ((Finset.Ioc a (a + n)).filter (fun x => x % M = r)).card
      = (((Finset.Ioc a (a + n)).filter (fun x => x % M = r)).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (n / M + 1)).card := Finset.card_le_card hmaps
    _ = n / M + 1 := Finset.card_range _

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1.H2 := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨0, fun a n _ => ⟨(Finset.Ioc a (a + n)).filter Nat.Prime, by simp,
      fun p hp hpP => Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hp, hpP⟩⟩⟩
  let B : ℕ := 2 ^ (4 * k)
  let P : Finset ℕ := (Finset.Icc 1 B).filter Nat.Prime
  let M : ℕ := ∏ p ∈ P, p
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hP_prime p hp).pos
  have htot_eq : M.totient = ∏ p ∈ P, (p - 1) := totient_primorial P hP_prime
  have htot_ratio : 2 * k * M.totient ≤ M := by
    have h1 : (1 : ℚ) + ((4 * k : ℕ) : ℚ) / 2 ≤ ∑ n ∈ Finset.Icc 1 B, (1 : ℚ) / (n : ℚ) :=
      harmonic_two_pow_ge (4 * k)
    have h2 : ∑ n ∈ Finset.Icc 1 B, (1 : ℚ) / (n : ℚ) ≤ ∏ p ∈ P, ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) :=
      harmonic_le_euler_prod B
    have hprod_eq : ∏ p ∈ P, ((p : ℚ) / ((p - 1 : ℕ) : ℚ)) = (M : ℚ) / (M.totient : ℚ) := by
      rw [Finset.prod_div_distrib, htot_eq]
      dsimp only [M]
      push_cast
      rfl
    have htot_pos : (0 : ℚ) < (M.totient : ℚ) := by
      have : 0 < M.totient := Nat.totient_pos.mpr hM_pos
      exact_mod_cast this
    have h3 : (2 * k : ℚ) ≤ (M : ℚ) / (M.totient : ℚ) := by
      rw [← hprod_eq]
      have : (2 * k : ℚ) ≤ 1 + ((4 * k : ℕ) : ℚ) / 2 := by push_cast; linarith
      linarith
    have h4 : (2 * k : ℚ) * (M.totient : ℚ) ≤ (M : ℚ) := (le_div_iff₀ htot_pos).mp h3
    exact_mod_cast h4
  refine ⟨2 * k * (B + M.totient), fun a n hn => ?_⟩
  let E : Finset ℕ := (Finset.Ioc a (a + n)).filter Nat.Prime
  refine ⟨E, ?_, fun p hp hpP => Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hp, hpP⟩⟩
  let Rcop : Finset ℕ := (Finset.range M).filter (fun r => Nat.Coprime r M)
  have hRcop_card : Rcop.card = M.totient := by
    dsimp only [Rcop]
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext r
    simp only [Finset.mem_filter, Nat.coprime_comm]
  let Esmall : Finset ℕ := Finset.Icc 1 B
  let Elarge : Finset ℕ := Rcop.biUnion fun r => (Finset.Ioc a (a + n)).filter (fun x => x % M = r)
  have hE_sub : E ⊆ Esmall ∪ Elarge := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpp⟩
    by_cases hpB : p ≤ B
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hpp.pos, hpB⟩)
    · apply Finset.mem_union_right
      have hcop : Nat.Coprime p M := by
        rw [hpp.coprime_iff_not_dvd]
        intro hd
        obtain ⟨q, hqP, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hd
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpp (hP_prime q hqP)).mp hpq
        have hqB : q ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqP).1).2
        omega
      have hcop_mod : Nat.Coprime (p % M) M :=
        Nat.coprime_iff_gcd_eq_one.mpr (by rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop.gcd_eq_one)
      refine Finset.mem_biUnion.mpr ⟨p % M,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hM_pos), hcop_mod⟩,
        Finset.mem_filter.mpr ⟨hpI, rfl⟩⟩
  have hE_card : E.card ≤ B + M.totient * (n / M + 1) := by
    calc E.card ≤ (Esmall ∪ Elarge).card := Finset.card_le_card hE_sub
      _ ≤ Esmall.card + Elarge.card := Finset.card_union_le _ _
      _ ≤ B + ∑ r ∈ Rcop, ((Finset.Ioc a (a + n)).filter (fun x => x % M = r)).card := by
          have h1 : Esmall.card = B := by simp [Esmall]
          rw [h1]
          exact Nat.add_le_add_left Finset.card_biUnion_le B
      _ ≤ B + ∑ _r ∈ Rcop, (n / M + 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun r _ => card_Ioc_modEq_le a n M r hM_pos) B
      _ = B + M.totient * (n / M + 1) := by
          rw [Finset.sum_const, hRcop_card, smul_eq_mul]
  have hmul_div : M * (n / M) ≤ n := Nat.mul_div_le n M
  have hstep : 2 * (k * M.totient * (n / M)) ≤ n := by
    calc 2 * (k * M.totient * (n / M)) = (2 * k * M.totient) * (n / M) := by ring
      _ ≤ M * (n / M) := Nat.mul_le_mul_right _ htot_ratio
      _ ≤ n := hmul_div
  have h1 : 2 * (k * E.card) ≤ 2 * k * (B + M.totient) + 2 * (k * M.totient * (n / M)) := by
    have := Nat.mul_le_mul_left (2 * k) hE_card
    nlinarith
  omega
