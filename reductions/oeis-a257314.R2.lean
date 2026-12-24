import OMAStatements.S_oeis_a257314

-- Reduction oeis-a257314.R2 of A257314: a(1) = 18; a(2) = 19; for n > 2, a(n) is the smallest number of the form prime + 16 not already used which shares a factor with a(
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A257314: surjectivity from one recurrent odd prime divisor

The same route as the merged tree of the sibling sequence A257313 (oeis-a257313.R1 and
oeis-a257313.R1.H2.R1). This file proves, without hypotheses, that the greedy sequence is well
defined (Dirichlet gives an unused prime + 16 divisible by an odd prime factor of the head),
that it is injective, that every term is a prime plus 16 and that it obeys the greedy bound.
Then a single odd prime dividing infinitely many terms spreads, again by Dirichlet, to every
odd prime, and hence every prime + 16 occurs.

H1: the prime 3 divides infinitely many terms.
H2: if 3 divides only finitely many terms, another odd prime divides infinitely many terms.
-/

namespace OMA.R_oeis_a257314_R2

open OMA.S_oeis_a257314

private lemma coprime16 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : Nat.Coprime 16 q := by
  have : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2)
  simpa using Nat.Coprime.pow_left 4 this

/-- Invariant of the state lists. -/
private lemma inv (k : ℕ) : f k ≠ [] ∧ (f k).Nodup ∧ ∀ x ∈ f k, 16 < x ∧ (x - 16).Prime := by
  induction k with
  | zero => refine ⟨by simp [f], by simp [f], ?_⟩; simp [f]; norm_num
  | succ k ih =>
    obtain ⟨hne, hnd, hall⟩ := ih
    set h := (f k).headD 0 with hh
    have hmem : h ∈ f k := by
      cases hf : f k with
      | nil => exact absurd hf hne
      | cons x xs => simp [hh, hf]
    obtain ⟨h16, hhp⟩ := hall h hmem
    -- an odd prime factor of the head
    obtain ⟨q, hq, hq2, hqh⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ h := by
      by_cases h18 : h = 18
      · exact ⟨3, Nat.prime_three, by decide, by rw [h18]; norm_num⟩
      · have hodd : (h - 16) ≠ 2 := by omega
        have ho : Odd (h - 16) := hhp.odd_of_ne_two hodd
        have hoh : Odd h := by
          have : h = (h - 16) + 16 := by omega
          rw [this]; exact ho.add_even (by decide)
        refine ⟨h.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd h⟩
        intro h2
        have := Nat.minFac_dvd h
        rw [h2] at this
        exact (Nat.not_even_iff_odd.2 hoh) (even_iff_two_dvd.2 this)
    have hc : Nat.Coprime (16 * (q - 1)) q := by
      apply Nat.Coprime.mul_left (coprime16 hq hq2)
      have h1 : 1 ≤ q := hq.one_lt.le
      rw [Nat.coprime_comm, Nat.coprime_self_sub_right h1]
      exact Nat.coprime_one_right q
    obtain ⟨p, hpB, hp, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq ((f k).sum) hq.ne_zero hc
    have hdiv : q ∣ p + 16 := by
      have h1 : (p + 16) ≡ 16 * (q - 1) + 16 [MOD q] := Nat.ModEq.add_right 16 hmod
      have h2 : 16 * (q - 1) + 16 = 16 * q := by
        have := hq.one_lt; cases q with
        | zero => omega
        | succ q => simp [Nat.mul_succ]
      rw [h2] at h1
      exact (Nat.modEq_zero_iff_dvd).1 (h1.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left q 16)))
    have hnot : p + 16 ∉ f k := by
      intro hm
      have := List.le_sum_of_mem hm
      omega
    have hS : p + 16 ∈ {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧ 1 < Nat.gcd m ((f k).headD 0)} := by
      refine ⟨by simpa using hp, hnot, ?_⟩
      have hpos : 0 < Nat.gcd (p + 16) h := Nat.gcd_pos_of_pos_left _ (by omega)
      exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos (Nat.dvd_gcd hdiv hqh))
    have hin := Nat.sInf_mem ⟨_, hS⟩
    obtain ⟨hxp, hxn, -⟩ := hin
    refine ⟨by simp [f], ?_, ?_⟩
    · simp only [f]
      exact List.nodup_cons.2 ⟨hxn, hnd⟩
    · intro x hx
      simp only [f, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨by have := hxp.two_le; omega, hxp⟩
      · exact hall x hx

private lemma a_two (n : ℕ) : a (n + 2) = (f n).headD 0 := by
  simp [a]

private lemma head_succ (k : ℕ) : (f (k + 1)).headD 0 =
    sInf {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧ 1 < Nat.gcd m ((f k).headD 0)} := by
  simp [f]

private lemma mem_f (k x : ℕ) : x ∈ f k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ a i = x := by
  induction k with
  | zero =>
    simp only [f, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨2, by norm_num, by norm_num, by simp [a, f]⟩
      · exact ⟨1, by norm_num, by norm_num, by simp [a]⟩
    · rintro ⟨i, h1, h2, rfl⟩
      interval_cases i
      · right; simp [a]
      · left; simp [a, f]
  | succ k ih =>
    have hf : f (k + 1) = (f (k + 1)).headD 0 :: f k := by simp [f]
    rw [hf, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, h1, h2, rfl⟩)
      · exact ⟨k + 3, by omega, by omega, by rw [show k + 3 = (k + 1) + 2 by omega, a_two]⟩
      · exact ⟨i, h1, by omega, rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      rcases Nat.lt_or_ge i (k + 3) with h | h
      · exact Or.inr ⟨i, h1, by omega, rfl⟩
      · left
        rw [show i = (k + 1) + 2 by omega, a_two]

private lemma a_mem (n : ℕ) (hn : 1 ≤ n) : a n ∈ f n := by
  rw [mem_f]; exact ⟨n, hn, by omega, rfl⟩

private lemma a_prime (n : ℕ) (hn : 1 ≤ n) : 16 < a n ∧ (a n - 16).Prime :=
  (inv n).2.2 _ (a_mem n hn)

private lemma a_new (k : ℕ) : a (k + 3) ∉ f k := by
  obtain ⟨hne, hnd, hall⟩ := inv (k + 1)
  rw [show k + 3 = (k + 1) + 2 by omega, a_two]
  have hf : f (k + 1) = (f (k + 1)).headD 0 :: f k := by simp [f]
  rw [hf] at hnd
  exact (List.nodup_cons.1 hnd).1

private lemma a_inj : Set.InjOn a (Set.Ici 1) := by
  have key : ∀ i j, 1 ≤ i → i < j → a i ≠ a j := by
    intro i j hi hij
    rcases Nat.lt_or_ge j 3 with hj | hj
    · have : i = 1 ∧ j = 2 := by omega
      obtain ⟨rfl, rfl⟩ := this
      simp [a, f]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
      intro he
      apply a_new k
      rw [← he, mem_f]
      exact ⟨i, hi, by omega, rfl⟩
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact absurd he (key i j hi h)
  · exact h
  · exact absurd he.symm (key j i hj h)

private lemma greedy (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : (m - 16).Prime)
    (hg : 1 < Nat.gcd m (a n)) (hu : ∀ k ≥ 1, a k ≠ m) : a (n + 1) ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 + 1 = (k + 1) + 2 by omega, a_two, head_succ]
  apply Nat.sInf_le
  refine ⟨hm, ?_, by rwa [← a_two]⟩
  rw [mem_f]
  rintro ⟨i, hi, -, he⟩
  exact hu i hi he

private lemma used {q : ℕ} (hq : q.Prime) (hi : ∀ N, ∃ n ≥ N, q ∣ a n) {p : ℕ} (hp : p.Prime)
    (hd : q ∣ p + 16) : ∃ k ≥ 1, a k = p + 16 := by
  by_contra hc
  push Not at hc
  have hfin : {n | n ∈ Set.Ici 1 ∧ a n ≤ p + 16}.Finite := by
    apply Set.Finite.of_finite_image (f := a)
    · exact (Set.finite_Iic (p + 16)).subset (by rintro _ ⟨n, hn, rfl⟩; exact hn.2)
    · exact a_inj.mono (fun n hn => hn.1)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨n, hn, hqn⟩ := hi (B + 2)
  have hg : 1 < Nat.gcd (p + 16) (a n) :=
    lt_of_lt_of_le hq.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hd hqn))
  have := greedy n (by omega) (p + 16) (by simpa using hp) hg hc
  have h3 : n + 1 ≤ B := hB ⟨by simp, this⟩
  omega

private lemma spread {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2)
    (hi : ∀ N, ∃ n ≥ N, q ∣ a n) : ∀ N, ∃ n ≥ N, r ∣ a n := by
  intro N
  have : NeZero (q * r) := ⟨Nat.mul_ne_zero hq.ne_zero hr.ne_zero⟩
  have hu : IsUnit (-16 : ZMod (q * r)) := by
    have := (ZMod.isUnit_iff_coprime 16 (q * r)).2
      (Nat.Coprime.mul_right (coprime16 hq hq2) (coprime16 hr hr2))
    exact (by exact_mod_cast this : IsUnit (16 : ZMod (q * r))).neg
  have hT := Nat.infinite_setOfPred_prime_and_eq_mod hu
  have hk : ∀ p ∈ {p : ℕ | p.Prime ∧ (p : ZMod (q * r)) = -16},
      ∃ k ≥ 1, a k = p + 16 ∧ r ∣ a k := by
    rintro p ⟨hp, he⟩
    have hd : q * r ∣ p + 16 := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [he]; ring
    obtain ⟨k, hk, hak⟩ := used hq hi hp (dvd_trans (dvd_mul_right q r) hd)
    exact ⟨k, hk, hak, hak ▸ dvd_trans (dvd_mul_left r q) hd⟩
  by_contra hc
  push Not at hc
  apply hT
  refine Set.Finite.subset (((Set.finite_lt_nat N).image (fun k => a k - 16))) ?_
  intro p hp
  obtain ⟨k, -, hak, hrk⟩ := hk p hp
  refine ⟨k, ?_, by simp [hak]⟩
  by_contra hlt
  exact hc k (by simpa using hlt) hrk

/-- The prime 3 divides infinitely many terms. -/
def H1 : Prop := ∀ N : ℕ, ∃ n ≥ N, 3 ∣ a n

/-- If 3 divides only finitely many terms, some other odd prime divides infinitely many. -/
def H2 : Prop :=
  (∃ N : ℕ, ∀ n ≥ N, ¬ 3 ∣ a n) →
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ ∀ N : ℕ, ∃ n ≥ N, q ∣ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257314.main := by
  intro h3 hrest
  obtain ⟨q, hq, hq2, hi⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ∀ N, ∃ n ≥ N, q ∣ a n := by
    by_cases hf : ∃ N : ℕ, ∀ n ≥ N, ¬ 3 ∣ a n
    · obtain ⟨q, hq, hq2, _, hi⟩ := hrest hf
      exact ⟨q, hq, hq2, hi⟩
    · exact ⟨3, Nat.prime_three, by decide, h3⟩
  refine ⟨fun n hn => (a_prime n hn).2, ?_, ?_⟩
  · intro m hm n hn h
    have h1 := (a_prime m hm).1
    have h2 := (a_prime n hn).1
    apply a_inj hm hn
    simp only at h
    omega
  · intro p hp
    rcases eq_or_ne p 2 with rfl | h2
    · exact ⟨1, le_refl 1, by simp [a]⟩
    · have hodd : Odd (p + 16) := (hp.odd_of_ne_two h2).add_even (by decide)
      have hs : (p + 16).minFac.Prime := Nat.minFac_prime (by omega)
      have hs2 : (p + 16).minFac ≠ 2 := by
        intro h
        have := Nat.minFac_dvd (p + 16)
        rw [h] at this
        exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 this)
      exact used hs (spread hq hq2 hs hs2 hi) hp (Nat.minFac_dvd _)

end OMA.R_oeis_a257314_R2
