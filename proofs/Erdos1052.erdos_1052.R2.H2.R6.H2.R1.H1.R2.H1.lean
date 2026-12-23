import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2

private lemma two_mul_le_350 {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private lemma b_step_350 {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private lemma one_add_le_b_350 {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma prime_sq_not_dvd_balance_prod_350 {a c u r : ℕ} {S : Finset ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hp : ∀ p ∈ S, p.Prime)
    (hbal : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    ¬ r ^ 2 ∣ u * (∏ p ∈ S, (1 + p)) := by
  intro hd
  rw [hbal, show 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by
    rw [pow_succ]; ac_rfl] at hd
  have hcop2 : Nat.Coprime (r ^ 2) (2 ^ (a + 1)) :=
    ((hr.coprime_iff_not_dvd.mpr fun h =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)).pow_left 2).pow_right (a + 1)
  have hdiv1 : r ^ 2 ∣ c * ∏ p ∈ S, p := hcop2.dvd_of_dvd_mul_left hd
  have hdiv2 : r ^ 2 ∣ ∏ p ∈ S, p := ((hr.coprime_iff_not_dvd.mpr hrc).pow_left 2).dvd_of_dvd_mul_left hdiv1
  have hS0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hpS => (hp p hpS).ne_zero
  have hval : 2 ≤ (∏ p ∈ S, p).factorization r :=
    (hr.pow_dvd_iff_le_factorization hS0).mp hdiv2
  have hprod : (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hpS => (hp p hpS).ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl fun p hpS => by rw [(hp p hpS).factorization, Finsupp.single_apply]]
    exact Finset.sum_ite_eq' S r _
  rw [hprod] at hval
  split_ifs at hval <;> omega

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2.H1 := by
  classical
  intro a c ha hc powerful hmass S hp E
  by_contra h3nS
  have ha0 : 0 < a := by omega
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  have hprime (q : ℕ) (hq : q ∈ S) := (hp q hq).1
  have hn2 (q : ℕ) (hq : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') _)
  have uniq : ∀ r ∈ S, ∀ p ∈ S, ∀ q ∈ S, r ∣ p + 1 → r ∣ q + 1 → p = q := by
    intro r hr p hq q ht' hd hd'
    by_contra hne
    have hsub : ({p, q} : Finset ℕ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hq
      · rw [Finset.mem_singleton.mp hx]; exact ht'
    have hdiv := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) S (fun x => 1 + x) hsub
    rw [Finset.prod_pair hne] at hdiv
    have hmul : r ^ 2 ∣ (1 + p) * (1 + q) := by
      rw [sq]
      exact mul_dvd_mul (by simpa only [Nat.add_comm 1] using hd)
        (by simpa only [Nat.add_comm 1] using hd')
    have hrc : ¬ r ∣ c := fun h => (hp r hr).2 (dvd_mul_of_dvd_right h _)
    exact prime_sq_not_dvd_balance_prod_350 (hprime r hr) (hn2 r hr) hrc hprime E
      ((hmul.trans hdiv).mul_left u)
  let B := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ S, r ∣ q + 1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ S, r ∣ q + 1) : g q ∈ S ∧ g q ∣ q + 1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ S) : g q ∣ q + 1 := by
    by_cases h : ∃ r ∈ S, r ∣ q + 1
    · exact (spec h).2
    · have hz : 0 ∈ S := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hprime 0 hz)).elim
  have grow {p : ℕ} (h : p ∈ S) (hg : g p ∈ S) : 2 * g p ≤ p + 1 :=
    two_mul_le_350 (hprime _ hg) (hn2 _ hg) (hprime _ h) (hn2 _ h) (edge hg)
  let L := S.filter (fun q => g q ∉ S)
  have hL : L ⊆ S := Finset.filter_subset _ _
  have pos (p) (hp : p ∈ S) : 0 < B p := lt_of_lt_of_le (by positivity) (one_add_le_b_350 (hprime p hp).two_le)
  have hpath : (∏ p ∈ S, (1 + 1 / (p : ℚ))) ≤ ∏ q ∈ L, B q := by
    let A := S.filter (fun p => g p ∈ S)
    have inside : A.image g ⊆ S := by
      rintro _ h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hp).2
    have unique : Set.InjOn g (A : Set ℕ) := fun p hp r hr he =>
      uniq _ (mem_filter.mp hp).2 p (mem_filter.mp hp).1 r (mem_filter.mp hr).1
        (edge (mem_filter.mp hp).2) (by rw [he]; exact edge (mem_filter.mp hr).2)
    have edges : (∏ q ∈ A.image g, (1 + 1 / (q : ℚ))) * (∏ p ∈ A, B p) ≤ ∏ q ∈ A.image g, B q := by
      rw [prod_image unique, prod_image unique, ← prod_mul_distrib]
      exact prod_le_prod (fun p hp => mul_nonneg (by positivity) (pos p (mem_filter.mp hp).1).le)
        (fun p hp => b_step_350 (hprime _ (mem_filter.mp hp).2).two_le (grow (mem_filter.mp hp).1 (mem_filter.mp hp).2))
    have ends : (∏ p ∈ S \ A.image g, (1 + 1 / (p : ℚ))) ≤ ∏ p ∈ S \ A.image g, B p :=
      prod_le_prod (fun _ _ => by positivity) (fun p hp => one_add_le_b_350 (hprime p (mem_sdiff.mp hp).1).two_le)
    have E := mul_le_mul ends edges
      (mul_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun p hp => (pos p (mem_filter.mp hp).1).le))
      (prod_nonneg fun p hp => (pos p (mem_sdiff.mp hp).1).le)
    rw [← mul_assoc, prod_sdiff inside, prod_sdiff inside,
      ← prod_filter_mul_prod_filter_not S (fun p => g p ∈ S) B, mul_comm (∏ p ∈ A, B p)] at E
    exact le_of_mul_le_mul_right E (prod_pos fun p hp => pos p (mem_filter.mp hp).1)
  have terminal : ∀ q ∈ L, ∀ r ∈ S, ¬ r ∣ q + 1 := by
    intro q hq r hr hd
    exact (Finset.mem_filter.mp hq).2 ((spec ⟨r, hr, hd⟩).1)
  let d := fun q : ℕ => ordCompl[2] (q + 1)
  have hall : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q := by
    have hd := Finset.prod_dvd_prod_of_dvd (s := S) d (fun q => 1 + q)
      (fun q _ => by rw [Nat.add_comm 1 q]; exact Nat.ordCompl_dvd (q + 1) 2)
    have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1 + q)) u)
    rw [E, show 2 * (2 ^ a * c) * ∏ q ∈ S, q = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) by
      rw [pow_succ]; ac_rfl] at hm
    have hcop : (∏ q ∈ S, d q).Coprime 2 :=
      Nat.coprime_prod_left_iff.mpr fun q _ =>
        (Nat.prime_two.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_ordCompl Nat.prime_two (by omega : q + 1 ≠ 0))).symm
    exact (hcop.pow_right (a + 1)).dvd_of_dvd_mul_left hm
  have hdiv := (Finset.prod_dvd_prod_of_subset L S d hL).trans hall
  have hcop : (∏ q ∈ L, d q).Coprime (∏ r ∈ S, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hprime r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro hdr
    exact terminal q hq r hr (hdr.trans (Nat.ordCompl_dvd (q + 1) 2))
  have hdc := hcop.dvd_of_dvd_mul_right hdiv
  have hshape : ∀ q ∈ L, ∃ e d0 : ℕ, 1 ≤ e ∧ 0 < d0 ∧ d0 ∣ c ∧ q + 1 = 2 ^ e * d0 := by
    intro q hq
    let e := (q + 1).factorization 2
    have hodd := ((hprime q (hL hq)).eq_two_or_odd).resolve_left (hn2 q (hL hq))
    have htq : 2 ∣ q + 1 := by omega
    exact ⟨e, d q, (Nat.prime_two.dvd_iff_one_le_factorization (by omega : q + 1 ≠ 0)).mp htq,
      Nat.ordCompl_pos 2 (by omega : q + 1 ≠ 0),
      (Finset.dvd_prod_of_mem d hq).trans hdc, (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  let pure := fun q : ℕ => ∃ k : ℕ, q + 1 = 2 ^ k
  let M := L.filter pure
  let C := L.filter (fun q => ¬ pure q)
  have hC {q : ℕ} (hq : q ∈ C) : q ∈ L := (Finset.mem_filter.mp hq).1
  have hpure : (∏ q ∈ M, B q) ≤ 8388608 / 5803245 := by
    apply FixedCorePureMass.pure_leaf_product_exact
    · exact fun _ h => hprime _ (hL (Finset.mem_filter.mp h).1)
    · exact fun q h hq3 => h3nS (hq3 ▸ hL (Finset.mem_filter.mp h).1)
    · exact fun _ h => (Finset.mem_filter.mp h).2
  let D := ∑ x ∈ c.divisors.filter (fun x => 1 < x), 1 / (x : ℚ)
  have hD : D ≤ 1 / 100 := hmass
  have hpos : 0 < 1 - 2 * D := by linarith
  have mixed_shape : ∀ q ∈ C, ∃ e d0 : ℕ, 1 ≤ e ∧ 1 < d0 ∧ d0 ∣ c ∧ q + 1 = 2 ^ e * d0 := by
    intro q hq
    obtain ⟨e, d0, he, hd0, hdc0, hqeq⟩ := hshape q (hC hq)
    refine ⟨e, d0, he, ?_, hdc0, hqeq⟩
    by_contra! h
    have hone : d0 = 1 := by omega
    exact (Finset.mem_filter.mp hq).2 ⟨e, by simpa only [hone, mul_one] using hqeq⟩
  have hmixed : (∏ q ∈ C, B q) ≤ 50 / 49 := by
    apply le_trans (FixedCoreMixedMass.mixed_leaf_product hc.pos.ne' C
      (fun q hq => (hprime q (hL (hC hq))).one_lt) mixed_shape
      (by change 2 * D < 1; linarith))
    change 1 / (1 - 2 * D) ≤ 50 / 49
    apply (div_le_iff₀ hpos).mpr
    linarith
  have hC0 : 0 ≤ ∏ q ∈ C, B q := Finset.prod_nonneg fun q hq => by
    have hq1 : (1 : ℚ) < q := by exact_mod_cast (hprime q (hL (hC hq))).one_lt
    exact div_nonneg (by positivity) (sub_nonneg.mpr hq1.le)
  have hsplit : (∏ q ∈ M, B q) * (∏ q ∈ C, B q) = ∏ q ∈ L, B q :=
    Finset.prod_filter_mul_prod_filter_not L pure B
  have hLbound : (∏ q ∈ L, B q) ≤ (8388608 / 5803245) * (50 / 49) := by
    rw [← hsplit]
    exact mul_le_mul hpure hmixed hC0 (by norm_num)
  have hSbound := hpath.trans hLbound
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hU : (U : ℚ) / c ≤ 200 / 199 :=
    FixedCoreAbundancy.core_mass_bound hc.pos.ne' powerful hmass
  have hb : ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
    simpa only [FixedCoreIsolatedThree.sigma_power_two_times ha0 hc hc.pos.ne'] using E
  have hratio := FixedCoreAbundancy.balance_ratio hc.pos.ne' (fun q h => (hprime q h).pos) hb
  have hpow : (32 : ℚ) ≤ 2 ^ a :=
    (by norm_num : (32 : ℚ) ≤ 2 ^ 5).trans (pow_le_pow_right₀ (by norm_num) ha)
  have hseedq : 1 + 1 / (2 : ℚ) ^ a ≤ 33 / 32 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 32) hpow
    linarith
  have hU0 : 0 ≤ (U : ℚ) / c := by positivity
  have hS0 : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
  have bound := mul_le_mul (mul_le_mul hseedq hU hU0 (by norm_num)) hSbound hS0
    (by norm_num : (0 : ℚ) ≤ (33 / 32) * (200 / 199))
  rw [hratio] at bound
  norm_num at bound
