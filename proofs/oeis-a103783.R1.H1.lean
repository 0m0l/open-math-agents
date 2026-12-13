import OMAReductions.R_oeis_a103783_R1

/-! Finite verification of OEIS A103783 for `2 ≤ k ≤ 10`. -/

namespace OMA.P_oeis_a103783_R1_H1

open OMA.S_oeis_a103783

private lemma nth_prime_eq {k p : ℕ} (hp : p.Prime)
    (hcnt : ((Finset.range p).filter Nat.Prime).card = k) :
    Nat.nth Nat.Prime k = p := by
  have h1 : Nat.count Nat.Prime p = k := by
    rwa [Nat.count_eq_card_filter_range]
  rw [← h1]
  exact Nat.nth_count hp

private lemma pr_2 : pr 2 = 3 := nth_prime_eq (by decide) (by decide)
private lemma pr_3 : pr 3 = 5 := nth_prime_eq (by decide) (by decide)
private lemma pr_4 : pr 4 = 7 := nth_prime_eq (by decide) (by decide)
private lemma pr_5 : pr 5 = 11 := nth_prime_eq (by decide) (by decide)
private lemma pr_6 : pr 6 = 13 := nth_prime_eq (by decide) (by decide)
private lemma pr_7 : pr 7 = 17 := nth_prime_eq (by decide) (by decide)
private lemma pr_8 : pr 8 = 19 := nth_prime_eq (by decide) (by decide)
private lemma pr_9 : pr 9 = 23 := nth_prime_eq (by decide) (by decide)
private lemma pr_10 : pr 10 = 29 := nth_prime_eq (by decide) (by decide)

private lemma prim_3 : primorial 3 = 6 := by decide
private lemma prim_5 : primorial 5 = 30 := by decide
private lemma prim_7 : primorial 7 = 210 := by decide
private lemma prim_11 : primorial 11 = 2310 := by decide
private lemma prim_13 : primorial 13 = 30030 := by decide
private lemma prim_17 : primorial 17 = 510510 := by decide
private lemma prim_19 : primorial 19 = 9699690 := by decide
private lemma prim_23 : primorial 23 = 223092870 := by decide
private lemma prim_29 : primorial 29 = 6469693230 := by decide

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma powModFuel_cast (fuel a e m : ℕ) (hlt : e < 2 ^ fuel) :
    ((powModFuel fuel a e m : ℕ) : ZMod m) = ((a : ZMod m) ^ e) := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by omega
    subst he; simp [powModFuel, ZMod.natCast_mod]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with he0 hmod
    · subst he0; simp [ZMod.natCast_mod]
    · have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at hlt; omega
      have heq : e = e / 2 + e / 2 := by omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hdiv]
      rw [← pow_add, ← heq]
    · have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at hlt; omega
      have heq : e = e / 2 + e / 2 + 1 := by omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hdiv]
      rw [← pow_add, ← pow_succ, ← heq]

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, q ∣ l.prod → ∃ r ∈ l, q ∣ r
  | [], h => absurd (Nat.dvd_one.mp h) hq.ne_one
  | a :: l, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact ⟨a, List.mem_cons_self .., h1⟩
    · obtain ⟨r, hr, hqr⟩ := prime_dvd_list_prod hq h2
      exact ⟨r, List.mem_cons_of_mem _ hr, hqr⟩

private lemma lucas_cert {p a : ℕ} {qs : List ℕ}
    (hp1 : 1 < p)
    (hpow : p - 1 < 2 ^ 40)
    (hprod : qs.prod = p - 1)
    (hprimes : ∀ q ∈ qs, Nat.Prime q)
    (heq : powModFuel 40 a (p - 1) p = 1)
    (hne : ∀ q ∈ qs, powModFuel 40 a ((p - 1) / q) p ≠ 1 ∧ powModFuel 40 a ((p - 1) / q) p < p) :
    Nat.Prime p := by
  have h1 : ((a : ZMod p) ^ (p - 1)) = 1 := by
    rw [← powModFuel_cast 40 a (p - 1) p hpow, heq]; simp
  apply lucas_primality p (a : ZMod p) h1
  intro q hq hdvd
  rw [← hprod] at hdvd
  obtain ⟨r, hr_mem, hqr⟩ := prime_dvd_list_prod hq hdvd
  have hrp : r.Prime := hprimes r hr_mem
  have hqr_eq : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
  subst hqr_eq
  have hdiv_lt : (p - 1) / q < 2 ^ 40 := lt_of_le_of_lt (Nat.div_le_self _ _) hpow
  obtain ⟨hneq, hlt⟩ := hne q hr_mem
  rw [← powModFuel_cast 40 a ((p - 1) / q) p hdiv_lt]
  intro hbad
  haveI : NeZero p := ⟨by omega⟩
  have hval := congrArg ZMod.val hbad
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one'' (by omega)] at hval
  exact hneq hval

private lemma prime_19399379 : Nat.Prime 19399379 :=
  lucas_cert (a := 2) (qs := [2, 53, 197, 929])
    (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_41829913 : Nat.Prime 41829913 :=
  lucas_cert (a := 5) (qs := [2, 2, 2, 3, 3, 3, 31, 6247])
    (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_669278609 : Nat.Prime 669278609 :=
  lucas_cert (a := 3) (qs := [2, 2, 2, 2, 41829913])
    (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact prime_41829913)
    (by decide) (by decide)

private lemma prime_8794327 : Nat.Prime 8794327 :=
  lucas_cert (a := 3) (qs := [2, 3, 23, 63727])
    (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_38818159379 : Nat.Prime 38818159379 :=
  lucas_cert (a := 2) (qs := [2, 2207, 8794327])
    (by decide) (by decide) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_8794327)
    (by decide) (by decide)

end OMA.P_oeis_a103783_R1_H1

theorem OMA.solution : OMA.R_oeis_a103783_R1.H1 := by
  intro k hk2 hk10
  interval_cases k
  · refine ⟨1, by decide, by rw [OMA.P_oeis_a103783_R1_H1.pr_2]; decide, ?_⟩
    rw [OMA.P_oeis_a103783_R1_H1.pr_2, OMA.P_oeis_a103783_R1_H1.prim_3]; norm_num
  · refine ⟨1, by decide, by rw [OMA.P_oeis_a103783_R1_H1.pr_3]; decide, ?_⟩
    rw [OMA.P_oeis_a103783_R1_H1.pr_3, OMA.P_oeis_a103783_R1_H1.prim_5]; norm_num
  · refine ⟨2, by decide, by rw [OMA.P_oeis_a103783_R1_H1.pr_4]; decide, ?_⟩
    rw [OMA.P_oeis_a103783_R1_H1.pr_4, OMA.P_oeis_a103783_R1_H1.prim_7]; norm_num
  · refine ⟨1, by decide, by rw [OMA.P_oeis_a103783_R1_H1.pr_5]; decide, ?_⟩
    rw [OMA.P_oeis_a103783_R1_H1.pr_5, OMA.P_oeis_a103783_R1_H1.prim_11]; norm_num
  · refine ⟨1, by decide, by rw [OMA.P_oeis_a103783_R1_H1.pr_6]; decide, ?_⟩
    rw [OMA.P_oeis_a103783_R1_H1.pr_6, OMA.P_oeis_a103783_R1_H1.prim_13]; norm_num
  · refine ⟨2, by decide, by rw [OMA.P_oeis_a103783_R1_H1.pr_7]; decide, ?_⟩
    rw [OMA.P_oeis_a103783_R1_H1.pr_7, OMA.P_oeis_a103783_R1_H1.prim_17]; norm_num
  · refine ⟨2, by decide, by rw [OMA.P_oeis_a103783_R1_H1.pr_8]; decide, ?_⟩
    rw [OMA.P_oeis_a103783_R1_H1.pr_8, OMA.P_oeis_a103783_R1_H1.prim_19]
    exact OMA.P_oeis_a103783_R1_H1.prime_19399379
  · refine ⟨3, by decide, by rw [OMA.P_oeis_a103783_R1_H1.pr_9]; decide, ?_⟩
    rw [OMA.P_oeis_a103783_R1_H1.pr_9, OMA.P_oeis_a103783_R1_H1.prim_23]
    exact OMA.P_oeis_a103783_R1_H1.prime_669278609
  · refine ⟨6, by decide, by rw [OMA.P_oeis_a103783_R1_H1.pr_10]; decide, ?_⟩
    rw [OMA.P_oeis_a103783_R1_H1.pr_10, OMA.P_oeis_a103783_R1_H1.prim_29]
    exact OMA.P_oeis_a103783_R1_H1.prime_38818159379
