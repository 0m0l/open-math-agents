import OMAStatements.S_oeis_a307244

-- Reduction oeis-a307244.R1 of A307244: a(0) = 1; a(n) is the smallest integer k > a(n-1) such that 3^(k-1) == 1 (mod a(n-1)*k).
-- Credit: @bardly123jsbn
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `m = a n` and `S = {k | m < k ∧ 3^(k-1) ≡ 1 [MOD m*k]}`, so that `a (n+1) = sInf S`.

* No term is divisible by 3: if `3 ∣ k` with `k ≥ 2`, then `3^(k-1) ≡ 0` modulo 3, so `k ∉ S`.
* Every prime `q > m` with `q ≠ 3` and `orderOf (3 : ZMod m) ∣ q - 1` lies in `S`: Fermat gives
  `3^(q-1) ≡ 1 [MOD q]`, the order condition gives `3^(q-1) ≡ 1 [MOD m]`, and `m`, `q` are coprime.
* Such primes exist (`Nat.exists_prime_gt_modEq_one`, as `3` is a unit modulo `m`), so `S` is nonempty,
  `a (n+1) ∈ S`, and `a (n+1)` is at most every such prime.
* Every `k ∈ S` satisfies `orderOf (3 : ZMod m) ∣ k - 1`.

* If `p^2 ∣ k` for some `k ∈ S` and prime `p`, then `p` is a base-3 Wieferich prime,
  `3^(p-1) ≡ 1 [MOD p^2]`: the order of 3 modulo `p^2` divides `k - 1`, which is prime to `p`, and
  `φ(p^2) = p (p - 1)`, so it divides `p - 1`.

So `a (n+1)` is prime unless a composite member of `S` (a base-3 Fermat pseudoprime with the order
condition) comes before the first prime member. `H1` excludes this for squarefree members, `H2` for
members divisible by the square of a base-3 Wieferich prime (only 11 and 1006003 are known); together
they cover every composite member. Numerically, for the first
22 terms (up to 23385601) every term is the least prime `q > a n`, `q ≠ 3`, with
`orderOf (3 : ZMod (a n)) ∣ q - 1`.
-/

namespace OMA.R_oeis_a307244_R1

open OMA.S_oeis_a307244

/-- A squarefree composite member of the defining set of `a (n+1)` is always preceded by a
prime member. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, a n < k → ¬ k.Prime → Squarefree k →
    3 ^ (k - 1) ≡ 1 [MOD a n * k] →
    ∃ q : ℕ, q.Prime ∧ a n < q ∧ q < k ∧ q ≠ 3 ∧ orderOf (3 : ZMod (a n)) ∣ q - 1

/-- A member of the defining set of `a (n+1)` divisible by `p^2`, for a base-3 Wieferich prime `p`
(`3^(p-1) ≡ 1 [MOD p^2]`, e.g. `11` and `1006003`), is always preceded by a prime member. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k p : ℕ, a n < k → p.Prime → p ^ 2 ∣ k → 3 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    3 ^ (k - 1) ≡ 1 [MOD a n * k] →
    ∃ q : ℕ, q.Prime ∧ a n < q ∧ q < k ∧ q ≠ 3 ∧ orderOf (3 : ZMod (a n)) ∣ q - 1

lemma a_zero : a 0 = 1 := rfl

lemma a_succ (n : ℕ) :
    a (n + 1) = sInf {k : ℕ | a n < k ∧ 3 ^ (k - 1) ≡ 1 [MOD a n * k]} := rfl

/-- No solution `k ≥ 2` is divisible by 3. -/
lemma not_three_dvd_of_sol {m k : ℕ} (hk : 2 ≤ k) (h : 3 ^ (k - 1) ≡ 1 [MOD m * k]) :
    ¬ 3 ∣ k := by
  intro h3
  have h' : 3 ^ (k - 1) ≡ 1 [MOD 3] := Nat.ModEq.of_dvd h3 (Nat.ModEq.of_mul_left m h)
  obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
  rw [hj] at h'
  simp [Nat.ModEq, pow_succ, Nat.mul_mod_left] at h'

/-- Lemma 2: primes with the order condition are solutions. -/
lemma prime_solution {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hmq : m < q) (h3 : q ≠ 3)
    (hord : orderOf (3 : ZMod m) ∣ q - 1) : 3 ^ (q - 1) ≡ 1 [MOD m * q] := by
  have hcop : m.Coprime q :=
    ((Nat.Prime.coprime_iff_not_dvd hq).mpr
      (fun h => absurd (Nat.le_of_dvd hm h) (by omega))).symm
  refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨?_, ?_⟩
  · have h1 : (3 : ZMod m) ^ (q - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact h1
  · have hc : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm h3)
    have := Nat.ModEq.pow_totient hc
    rwa [Nat.totient_prime hq] at this

/-- Lemma 4: every solution satisfies the order condition. -/
lemma order_dvd_of_sol {m k : ℕ} (h : 3 ^ (k - 1) ≡ 1 [MOD m * k]) :
    orderOf (3 : ZMod m) ∣ k - 1 := by
  apply orderOf_dvd_of_pow_eq_one
  have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_mul_right k h)
  push_cast at h'
  exact h'

lemma order_pos {m : ℕ} (hm : 0 < m) (h3 : ¬ 3 ∣ m) : 0 < orderOf (3 : ZMod m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hc : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
  have hu : IsUnit ((3 : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime 3 m).mpr hc
  push_cast at hu
  obtain ⟨u, hu⟩ := hu
  rw [← hu, orderOf_units]
  exact orderOf_pos u

/-- Primes with the order condition exist above any bound. -/
lemma exists_prime_sol {m : ℕ} (hm : 0 < m) (h3 : ¬ 3 ∣ m) :
    ∃ q : ℕ, q.Prime ∧ m < q ∧ q ≠ 3 ∧ orderOf (3 : ZMod m) ∣ q - 1 := by
  obtain ⟨p, hp, hlt, hmod⟩ := Nat.exists_prime_gt_modEq_one (m + 3) (order_pos hm h3).ne'
  exact ⟨p, hp, by omega, by omega, (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm⟩

lemma mem_of_good {n : ℕ} (hpos : 0 < a n) (h3 : ¬ 3 ∣ a n) :
    a (n + 1) ∈ {k : ℕ | a n < k ∧ 3 ^ (k - 1) ≡ 1 [MOD a n * k]} := by
  obtain ⟨q, hq, hlt, hne, hord⟩ := exists_prime_sol hpos h3
  rw [a_succ]
  exact Nat.sInf_mem ⟨q, hlt, prime_solution hpos hq hlt hne hord⟩

lemma inv (n : ℕ) : 0 < a n ∧ ¬ 3 ∣ a n := by
  induction n with
  | zero => rw [a_zero]; omega
  | succ n ih =>
    obtain ⟨h1, h2⟩ := mem_of_good ih.1 ih.2
    exact ⟨by omega, not_three_dvd_of_sol (by omega) h2⟩

/-- Lemma 1: no term is divisible by 3. -/
lemma three_not_dvd (n : ℕ) : ¬ 3 ∣ a n := (inv n).2

/-- Lemma 3: the defining set is nonempty, and `a (n+1)` is at most every prime with the
order condition. -/
lemma succ_le_prime {n q : ℕ} (hq : q.Prime) (hlt : a n < q) (hne : q ≠ 3)
    (hord : orderOf (3 : ZMod (a n)) ∣ q - 1) : a (n + 1) ≤ q := by
  rw [a_succ]
  exact Nat.sInf_le ⟨hlt, prime_solution (inv n).1 hq hlt hne hord⟩

/-- Every term after the first satisfies the order condition of its predecessor. -/
lemma order_dvd_succ (n : ℕ) : orderOf (3 : ZMod (a n)) ∣ a (n + 1) - 1 :=
  order_dvd_of_sol (mem_of_good (inv n).1 (inv n).2).2

lemma a_one : a 1 = 2 := by
  have hmem : a 1 ∈ {k : ℕ | a 0 < k ∧ 3 ^ (k - 1) ≡ 1 [MOD a 0 * k]} :=
    mem_of_good (inv 0).1 (inv 0).2
  have hle : a 1 ≤ 2 := by
    rw [a_succ]
    exact Nat.sInf_le ⟨by rw [a_zero]; norm_num, by rw [a_zero]; decide⟩
  have := hmem.1
  rw [a_zero] at this
  omega

/-- A solution divisible by `p^2` forces `p` to be a base-3 Wieferich prime: the order of 3
modulo `p^2` divides both `k - 1` (prime to `p`) and `φ(p^2) = p (p - 1)`. -/
lemma wieferich_of_sol {p k : ℕ} (hp : p.Prime) (hpk : p ^ 2 ∣ k) (hk : 2 ≤ k)
    (h : 3 ^ (k - 1) ≡ 1 [MOD k]) : 3 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have h2 : 3 ^ (k - 1) ≡ 1 [MOD p ^ 2] := Nat.ModEq.of_dvd hpk h
  have hpk' : p ∣ k := (dvd_pow_self p two_ne_zero).trans hpk
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact not_three_dvd_of_sol (m := 1) hk (by rwa [one_mul]) hpk'
  have hcop3 : Nat.Coprime 3 (p ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3))
  have ho1 : orderOf (3 : ZMod (p ^ 2)) ∣ k - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
    push_cast at e
    exact e
  have ho2 : orderOf (3 : ZMod (p ^ 2)) ∣ (p - 1) * p := by
    apply orderOf_dvd_of_pow_eq_one
    have e := Nat.ModEq.pow_totient hcop3
    rw [Nat.totient_prime_pow hp (by norm_num)] at e
    have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
    push_cast at e'
    rw [mul_comm]
    simpa using e'
  have hcopk : Nat.Coprime p (k - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have h1 : p ∣ k - (k - 1) := Nat.dvd_sub hpk' hd
    rw [show k - (k - 1) = 1 by omega] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hco : Nat.Coprime (orderOf (3 : ZMod (p ^ 2))) p :=
    (Nat.Coprime.coprime_dvd_right ho1 hcopk).symm
  have ho : orderOf (3 : ZMod (p ^ 2)) ∣ p - 1 := Nat.Coprime.dvd_of_dvd_mul_right hco ho2
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact orderOf_dvd_iff_pow_eq_one.mp ho

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307244.main := by
  intro hH1 hH2 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [a_one]
    exact Nat.prime_two
  · have hmem := mem_of_good (inv m).1 (inv m).2
    by_contra hnp
    have hk2 : 2 ≤ a (m + 1) := by have := (inv m).1; have := hmem.1; omega
    have hq : ∃ q : ℕ, q.Prime ∧ a m < q ∧ q < a (m + 1) ∧ q ≠ 3 ∧
        orderOf (3 : ZMod (a m)) ∣ q - 1 := by
      by_cases hsq : Squarefree (a (m + 1))
      · exact hH1 m hm (a (m + 1)) hmem.1 hnp hsq hmem.2
      · obtain ⟨p, hp, hpp⟩ : ∃ p : ℕ, p.Prime ∧ p * p ∣ a (m + 1) := by
          by_contra hc
          exact hsq (Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd => hc ⟨p, hp, hd⟩)
        have hp2 : p ^ 2 ∣ a (m + 1) := by rwa [sq]
        exact hH2 m hm (a (m + 1)) p hmem.1 hp hp2
          (wieferich_of_sol hp hp2 hk2 (Nat.ModEq.of_mul_left (a m) hmem.2)) hmem.2
    obtain ⟨q, hq, hlt, hqk, hne, hord⟩ := hq
    have := succ_le_prime hq hlt hne hord
    omega

end OMA.R_oeis_a307244_R1
