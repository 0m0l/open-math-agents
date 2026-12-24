import OMAReductions.R_oeis_a066426_R2_H2_R1

-- Step oeis-a066426.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a066426.R2.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ o : ℕ, 2 * o.totient + 3 = o → ¬3 ∣ o →     Squarefree o ∧ o % 6 = 5 ∧     (∀ p ∈ o.primeFactors, p % 6 = 5 ∧ (5 ∣ o → p % 5 ≠ 1)) ∧     ((5 ∣ o ∧ 373 ≤ o.primeFactors.card ∧ 10 ^ 1263 < o) ∨       (¬5 ∣ o ∧ 514 ≤ o.primeFactors.card ∧ 10 ^ 1752 < o))

namespace OMAA066426Aux

open Finset

/-- Trial divisors: the primes from 5 to 89. -/
def sp : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

/-- Class test. `five = true` is the case where 5 divides `o`. -/
def cls (five : Bool) (q : ℕ) : Bool :=
  q % 6 == 5 && (if five then q % 5 != 1 else q % 5 != 0) &&
    sp.all (fun d => q % d != 0 || q == d)

/-- The class members below `n`, in increasing order. -/
def clsList (five : Bool) (n : ℕ) : List ℕ := (List.range n).filter (cls five)

lemma len_false : (clsList false 8082).length = 513 := by decide +kernel

lemma ratio_false :
    (clsList false 8082).prod ≤ 2 * ((clsList false 8082).map (fun q => q - 1)).prod := by
  decide +kernel

lemma len_false2 : (clsList false 8088).length = 514 := by decide +kernel

lemma size_false : 10 ^ 1752 < (clsList false 8088).prod := by decide +kernel

lemma len_true : (clsList true 7758).length = 372 := by decide +kernel

lemma ratio_true :
    (clsList true 7758).prod ≤ 2 * ((clsList true 7758).map (fun q => q - 1)).prod := by
  decide +kernel

lemma len_true2 : (clsList true 7794).length = 373 := by decide +kernel

lemma size_true : 10 ^ 1263 < (clsList true 7794).prod := by decide +kernel

/-- A class member is 5 modulo 6. -/
lemma cls_mod_six (five : Bool) (q : ℕ) (h : cls five q = true) : q % 6 = 5 := by
  unfold cls at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1.1

/-- A prime that is 5 modulo 6 and not 1 modulo 5 passes the test of the case 5 ∣ o. -/
lemma cls_true_of_prime_aux1 (p d : ℕ) (hp : p.Prime) (hd : d ∈ sp) :
    (p % d != 0 || p == d) = true := by
  have h2 : 2 ≤ d := by
    simp only [sp, List.mem_cons, List.mem_nil_iff, or_false] at hd
    omega
  rw [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  by_cases h0 : p % d = 0
  · right
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
    · omega
    · exact h1.symm
  · left
    exact h0

lemma cls_true_of_prime (p : ℕ) (hp : p.Prime) (h6 : p % 6 = 5) (h5 : p % 5 ≠ 1) :
    cls true p = true := by
  unfold cls
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [beq_iff_eq]
    exact h6
  · rw [if_pos rfl, bne_iff_ne]
    exact h5
  · rw [List.all_eq_true]
    intro d hd
    exact cls_true_of_prime_aux1 p d hp hd

/-- A prime that is 5 modulo 6 and not divisible by 5 passes the test of the case 5 ∤ o. -/
lemma cls_false_of_prime (p : ℕ) (hp : p.Prime) (h6 : p % 6 = 5) (h5 : p % 5 ≠ 0) :
    cls false p = true := by
  unfold cls
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [beq_iff_eq]
    exact h6
  · rw [if_neg Bool.false_ne_true, bne_iff_ne]
    exact h5
  · rw [List.all_eq_true]
    intro d hd
    exact cls_true_of_prime_aux1 p d hp hd

/-- Membership in the list of class members below `n`. -/
lemma mem_clsList (five : Bool) (n q : ℕ) : q ∈ clsList five n ↔ q < n ∧ cls five q = true := by
  unfold clsList
  rw [List.mem_filter, List.mem_range]

lemma nodup_clsList (five : Bool) (n : ℕ) : (clsList five n).Nodup := by
  unfold clsList
  exact List.Nodup.filter _ List.nodup_range

/-- Squarefreeness, residues of `o` and of its prime factors. -/
lemma arith_aux1 (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ s, f p % 3 = 1) :
    (∏ p ∈ s, f p) % 3 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have ha := hf p (Finset.mem_insert_self _ _)
    have hb := ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hps, Nat.mul_mod]
    simp [ha, hb]

lemma arith (o : ℕ) (h : 2 * o.totient + 3 = o) (h3 : ¬3 ∣ o) :
    Squarefree o ∧ o % 6 = 5 ∧
      (∀ p ∈ o.primeFactors, p % 6 = 5 ∧ (5 ∣ o → p % 5 ≠ 1)) := by
  have hco : o.Coprime 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  have hsq : Squarefree o :=
    OMA.R_oeis_a066426_R2_H2_R1.squarefree_of_totient_relation hco h
  have htot : o.totient = ∏ p ∈ o.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
      Nat.div_self (Nat.pos_of_ne_zero hsq.ne_zero), one_mul]
  have hdvd : ∀ p ∈ o.primeFactors, (p - 1) ∣ o.totient := by
    intro p hp
    rw [htot]
    exact Finset.dvd_prod_of_mem (fun q => q - 1) hp
  have hmod6 : ∀ p ∈ o.primeFactors, p % 6 = 5 := by
    intro p hp
    have hpo : p ∣ o := Nat.dvd_of_mem_primeFactors hp
    have hn3 : ¬3 ∣ p := fun h33 => h3 (h33.trans hpo)
    have hn2 : ¬2 ∣ p := by
      intro h22
      have h2o : 2 ∣ o := h22.trans hpo
      omega
    have hn1 : p % 3 ≠ 1 := by
      intro h1
      have h31 : 3 ∣ p - 1 := by omega
      obtain ⟨k, hk⟩ := h31.trans (hdvd p hp)
      omega
    omega
  have ht3 : o.totient % 3 = 1 := by
    rw [htot]
    refine arith_aux1 o.primeFactors (fun q => q - 1) ?_
    intro p hp
    have h6 := hmod6 p hp
    change (p - 1) % 3 = 1
    omega
  refine ⟨hsq, by omega, fun p hp => ⟨hmod6 p hp, fun h5 h1 => ?_⟩⟩
  have h51 : 5 ∣ p - 1 := by omega
  obtain ⟨k, hk⟩ := h51.trans (hdvd p hp)
  omega

/-- The Euler product of `o` is below one half. -/
lemma ratio_lt (o : ℕ) (h : 2 * o.totient + 3 = o) :
    ∏ p ∈ o.primeFactors, (1 - (p : ℚ)⁻¹) < 1 / 2 := by
  have he := Nat.totient_eq_mul_prod_factors o
  have hq : (2 * (o.totient : ℚ) + 3) = (o : ℚ) := by exact_mod_cast h
  have h3 : 0 < o := by omega
  have ho : (0 : ℚ) < (o : ℚ) := by exact_mod_cast h3
  by_contra hc
  rw [not_lt] at hc
  have key := mul_le_mul_of_nonneg_left hc ho.le
  linarith

/-- From the natural number inequality to the rational Euler product of a list. -/
lemma list_ratio_aux1 (l : List ℕ) (hl : ∀ q ∈ l, 0 < q) :
    (l.map (fun q : ℕ => 1 - (q : ℚ)⁻¹)).prod * ((l.prod : ℕ) : ℚ) =
      (((l.map (fun q => q - 1)).prod : ℕ) : ℚ) ∧ 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 0 < a := hl a List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem a hq))
    have ha0 : a ≠ 0 := by omega
    have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
    have hstep : (1 - (a : ℚ)⁻¹) * (a : ℚ) = ((a - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_pred ha, sub_mul, one_mul, inv_mul_cancel₀ haq]
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      rw [← ih1, ← hstep]
      ring
    · rw [List.prod_cons]
      exact Nat.mul_pos ha ih2

lemma list_ratio (l : List ℕ) (hl : ∀ q ∈ l, 0 < q)
    (h : l.prod ≤ 2 * (l.map (fun q => q - 1)).prod) :
    (1 / 2 : ℚ) ≤ (l.map (fun q : ℕ => 1 - (q : ℚ)⁻¹)).prod := by
  obtain ⟨h1, h2⟩ := list_ratio_aux1 l hl
  have hq : ((l.prod : ℕ) : ℚ) ≤ 2 * (((l.map (fun q => q - 1)).prod : ℕ) : ℚ) := by
    exact_mod_cast h
  have hpos : (0 : ℚ) < ((l.prod : ℕ) : ℚ) := by exact_mod_cast h2
  by_contra hc
  rw [not_le] at hc
  have key := mul_lt_mul_of_pos_right hc hpos
  linarith

/-- Exchange for Euler products: among sets of class members with at most as many elements
as there are class members below `n`, the class members below `n` give the least product. -/
lemma exch_rat_aux1 (w s : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hsmall : ∀ q ∈ w, 0 < q ∧ q ≤ n) (hlarge : ∀ q ∈ s \ w, n ≤ q)
    (hc : s.card ≤ w.card) :
    ∏ q ∈ w, (1 - (q : ℚ)⁻¹) ≤ ∏ q ∈ s, (1 - (q : ℚ)⁻¹) := by
  let f := fun q : ℕ => 1 - (q : ℚ)⁻¹
  have hmono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : f a ≤ f b := by
    dsimp [f]
    exact sub_le_sub_left (inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast hab)) 1
  have hpos {p : ℕ} (hp : 0 < p) : 0 ≤ f p := by
    have h1 := hmono (a := 1) (b := p) (by decide) hp
    simpa [f] using h1
  have hcut : f n ≤ 1 := by
    dsimp [f]
    exact sub_le_self 1 (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hd : (s \ w).card ≤ (w \ s).card :=
    Finset.card_sdiff_le_card_sdiff_iff.mpr hc
  have hdiff : (∏ q ∈ w \ s, f q) ≤ ∏ q ∈ s \ w, f q := calc
    _ ≤ ∏ _q ∈ w \ s, f n := Finset.prod_le_prod
      (fun _ h => hpos (hsmall _ (Finset.mem_sdiff.mp h).1).1)
      (fun _ h => hmono (hsmall _ (Finset.mem_sdiff.mp h).1).1
        (hsmall _ (Finset.mem_sdiff.mp h).1).2)
    _ = (f n) ^ (w \ s).card := Finset.prod_const (f n)
    _ ≤ (f n) ^ (s \ w).card := pow_le_pow_of_le_one (hpos hn) hcut hd
    _ = ∏ _q ∈ s \ w, f n := (Finset.prod_const (f n)).symm
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => hpos hn)
      (fun _ h => hmono hn (hlarge _ h))
  change ∏ q ∈ w, f q ≤ ∏ q ∈ s, f q
  rw [← Finset.prod_inter_mul_prod_sdiff w s f, ← Finset.prod_inter_mul_prod_sdiff s w f,
    Finset.inter_comm s w]
  exact mul_le_mul_of_nonneg_left hdiff
    (Finset.prod_nonneg fun _ h => hpos (hsmall _ (Finset.mem_inter.mp h).1).1)

lemma exch_rat (five : Bool) (n : ℕ) (hn : 1 ≤ n) (s : Finset ℕ)
    (hs : ∀ q ∈ s, cls five q = true) (hc : s.card ≤ (clsList five n).length) :
    ((clsList five n).map (fun q : ℕ => 1 - (q : ℚ)⁻¹)).prod ≤ ∏ q ∈ s, (1 - (q : ℚ)⁻¹) := by
  have hb := List.prod_toFinset (fun q : ℕ => 1 - (q : ℚ)⁻¹) (nodup_clsList five n)
  rw [← hb]
  refine exch_rat_aux1 (clsList five n).toFinset s n hn ?_ ?_ ?_
  · intro q hq
    have hq2 := (mem_clsList five n q).mp (List.mem_toFinset.mp hq)
    have hlt := hq2.1
    have h6 := cls_mod_six five q hq2.2
    exact ⟨by omega, by omega⟩
  · intro q hq
    obtain ⟨hqs, hnw⟩ := Finset.mem_sdiff.mp hq
    by_contra h
    exact hnw (List.mem_toFinset.mpr ((mem_clsList five n q).mpr ⟨by omega, hs q hqs⟩))
  · rw [List.toFinset_card_of_nodup (nodup_clsList five n)]
    exact hc

/-- Exchange for plain products: a set of class members with at least as many elements as
there are class members below `n` has product at least the product of those. -/
lemma exch_nat (five : Bool) (n : ℕ) (hn : 1 ≤ n) (s : Finset ℕ)
    (hs : ∀ q ∈ s, cls five q = true) (hc : (clsList five n).length ≤ s.card) :
    (clsList five n).prod ≤ ∏ q ∈ s, q := by
  have hnd : (clsList five n).Nodup := nodup_clsList five n
  have hprod : ∏ q ∈ (clsList five n).toFinset, q = (clsList five n).prod := by
    rw [List.prod_toFinset (fun q : ℕ => q) hnd, List.map_id' ]
  have hcard : (clsList five n).toFinset.card = (clsList five n).length :=
    List.toFinset_card_of_nodup hnd
  have hsmall : ∀ q ∈ (clsList five n).toFinset \ s, q ≤ n := by
    intro q hq
    have h1 : q ∈ (clsList five n).toFinset := (Finset.mem_sdiff.mp hq).1
    have h2 : q < n := ((mem_clsList five n q).mp (List.mem_toFinset.mp h1)).1
    exact Nat.le_of_lt h2
  have hlarge : ∀ q ∈ s \ (clsList five n).toFinset, n ≤ q := by
    intro q hq
    obtain ⟨hqs, hnw⟩ := Finset.mem_sdiff.mp hq
    by_contra hlt
    have hqn : q < n := by omega
    exact hnw (List.mem_toFinset.mpr ((mem_clsList five n q).mpr ⟨hqn, hs q hqs⟩))
  have hle : (clsList five n).toFinset.card ≤ s.card := by
    rw [hcard]
    exact hc
  have hd : ((clsList five n).toFinset \ s).card ≤ (s \ (clsList five n).toFinset).card :=
    Finset.card_sdiff_le_card_sdiff_iff.mpr hle
  have hpos : 0 < n := by omega
  have hdiff : ∏ q ∈ (clsList five n).toFinset \ s, q ≤
      ∏ q ∈ s \ (clsList five n).toFinset, q :=
    calc ∏ q ∈ (clsList five n).toFinset \ s, q
        ≤ n ^ ((clsList five n).toFinset \ s).card :=
          Finset.prod_le_pow_card ((clsList five n).toFinset \ s) (fun q : ℕ => q) n hsmall
      _ ≤ n ^ (s \ (clsList five n).toFinset).card := Nat.pow_le_pow_right hpos hd
      _ ≤ ∏ q ∈ s \ (clsList five n).toFinset, q :=
          Finset.pow_card_le_prod (s \ (clsList five n).toFinset) (fun q : ℕ => q) n hlarge
  have e1 := Finset.prod_inter_mul_prod_sdiff (clsList five n).toFinset s (fun q : ℕ => q)
  have e2 := Finset.prod_inter_mul_prod_sdiff s (clsList five n).toFinset (fun q : ℕ => q)
  rw [Finset.inter_comm s (clsList five n).toFinset] at e2
  rw [← hprod, ← e1, ← e2]
  exact Nat.mul_le_mul_left _ hdiff

/-- Lower bound for the number of prime factors. -/
lemma count_bound (five : Bool) (n : ℕ) (hn : 1 ≤ n)
    (hratio : (clsList five n).prod ≤ 2 * ((clsList five n).map (fun q => q - 1)).prod)
    (o : ℕ) (h : 2 * o.totient + 3 = o) (hcls : ∀ p ∈ o.primeFactors, cls five p = true) :
    (clsList five n).length < o.primeFactors.card := by
  by_contra hlt
  have hc : o.primeFactors.card ≤ (clsList five n).length := by omega
  have h1 := exch_rat five n hn o.primeFactors hcls hc
  have h2 := ratio_lt o h
  have h3 := list_ratio (clsList five n) (fun q hq => by
    have h6 := cls_mod_six five q ((mem_clsList five n q).mp hq).2
    omega) hratio
  linarith

/-- Lower bound for the size. -/
lemma size_bound (five : Bool) (n B : ℕ) (hn : 1 ≤ n) (hsize : B < (clsList five n).prod)
    (o : ℕ) (hsq : Squarefree o) (hcls : ∀ p ∈ o.primeFactors, cls five p = true)
    (hcard : (clsList five n).length ≤ o.primeFactors.card) : B < o := by
  have h1 := exch_nat five n hn o.primeFactors hcls hcard
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  omega

end OMAA066426Aux

theorem OMA.solution : OMA.R_oeis_a066426_R2_H2_R1.H1 := by
  intro o h h3
  obtain ⟨hsq, h6, hp⟩ := OMAA066426Aux.arith o h h3
  refine ⟨hsq, h6, hp, ?_⟩
  by_cases h5 : 5 ∣ o
  · left
    have hcls : ∀ p ∈ o.primeFactors, OMAA066426Aux.cls true p = true := fun p hpm =>
      OMAA066426Aux.cls_true_of_prime p (Nat.prime_of_mem_primeFactors hpm) (hp p hpm).1
        ((hp p hpm).2 h5)
    have hcount := OMAA066426Aux.count_bound true 7758 (by omega) OMAA066426Aux.ratio_true o h hcls
    have hlen := OMAA066426Aux.len_true
    have hlen2 := OMAA066426Aux.len_true2
    have hcard : 373 ≤ o.primeFactors.card := by omega
    exact ⟨h5, hcard, OMAA066426Aux.size_bound true 7794 (10 ^ 1263) (by omega)
      OMAA066426Aux.size_true o hsq hcls (by omega)⟩
  · right
    have hcls : ∀ p ∈ o.primeFactors, OMAA066426Aux.cls false p = true := fun p hpm =>
      OMAA066426Aux.cls_false_of_prime p (Nat.prime_of_mem_primeFactors hpm) (hp p hpm).1
        (fun h0 => h5 ((Nat.dvd_of_mod_eq_zero h0).trans (Nat.dvd_of_mem_primeFactors hpm)))
    have hcount := OMAA066426Aux.count_bound false 8082 (by omega) OMAA066426Aux.ratio_false o h hcls
    have hlen := OMAA066426Aux.len_false
    have hlen2 := OMAA066426Aux.len_false2
    have hcard : 514 ≤ o.primeFactors.card := by omega
    exact ⟨h5, hcard, OMAA066426Aux.size_bound false 8088 (10 ^ 1752) (by omega)
      OMAA066426Aux.size_false o hsq hcls (by omega)⟩
