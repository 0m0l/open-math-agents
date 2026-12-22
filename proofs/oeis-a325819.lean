import OMAStatements.S_oeis_a325819
import Mathlib

namespace OMA.OEISA325819

open OMA.S_oeis_a325819

theorem pow_mod4_three (q : ℕ) (hq : q % 4 = 3) :
    ∀ k : ℕ, q ^ k % 4 = if k % 2 = 0 then 1 else 3 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih, hq]
    split_ifs <;> omega

theorem gs2 (q : ℕ) (hq : q % 2 = 1) :
    ∀ e : ℕ, (∑ k ∈ Finset.range (e + 1), q ^ k) % 2 = (e + 1) % 2 := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hp : q ^ (e + 1) % 2 = 1 := by
      rw [Nat.pow_mod, hq]
      simp
    omega

theorem gs4_one (q : ℕ) (hq : q % 4 = 1) :
    ∀ e : ℕ, (∑ k ∈ Finset.range (e + 1), q ^ k) % 4 = (e + 1) % 4 := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hp : q ^ (e + 1) % 4 = 1 := by
      rw [Nat.pow_mod, hq]
      simp
    omega

theorem gs4_three (q : ℕ) (hq : q % 4 = 3) :
    ∀ e : ℕ, (∑ k ∈ Finset.range (e + 1), q ^ k) % 4 = if e % 2 = 0 then 1 else 0 := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hp := pow_mod4_three q hq (e + 1)
    split_ifs at ih hp ⊢ <;> omega

theorem mul_mod4 (a b : ℕ) (h : (a * b) % 4 = 2) :
    (a % 2 = 1 ∧ b % 4 = 2) ∨ (a % 4 = 2 ∧ b % 2 = 1) := by
  have h1 := Nat.mul_mod a b 4
  rw [h] at h1
  have hx : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hy : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have ha2 : a % 2 = (a % 4) % 2 := by omega
  have hb2 : b % 2 = (b % 4) % 2 := by omega
  rw [ha2, hb2]
  generalize a % 4 = x at *
  generalize b % 4 = y at *
  interval_cases x <;> interval_cases y <;> first | omega | simp_all

theorem gs_lt (p e : ℕ) (hp : 2 ≤ p) : (∑ k ∈ Finset.range (e + 1), p ^ k) < 2 * p ^ e := by
  rw [Finset.sum_range_succ]
  have h := Nat.geomSum_lt hp (s := Finset.range e) (n := e) (fun k hk => Finset.mem_range.mp hk)
  omega

theorem decomp (n : ℕ) (hn : 1 < n) (hodd : n % 2 = 1) :
    ∃ q e n' : ℕ, q.Prime ∧ q % 2 = 1 ∧ 0 < e ∧ ¬ q ∣ n' ∧ n = q ^ e * n' ∧ n' < n ∧ n' % 2 = 1 ∧
      ArithmeticFunction.sigma 1 n =
        (∑ k ∈ Finset.range (e + 1), q ^ k) * ArithmeticFunction.sigma 1 n' := by
  obtain ⟨q, hq, hqn⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ n := Nat.exists_prime_and_dvd (by omega)
  obtain ⟨e, n', hnd, hnn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) q hq.ne_one
  have hq2 : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | h2
    · exfalso
      rw [h2] at hqn
      omega
    · exact h2
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · exfalso
      rw [h0, pow_zero, one_mul] at hnn
      rw [hnn] at hqn
      exact hnd hqn
    · exact h0
  have hn'pos : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h0 | h0
    · rw [h0, mul_zero] at hnn
      omega
    · exact h0
  have hqe : 2 ≤ q ^ e :=
    calc 2 ≤ q := hq.two_le
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he
  have hlt : n' < n := by
    rw [hnn]
    nlinarith [hqe, hn'pos]
  have hoddprod : Odd (q ^ e * n') := by
    rw [← hnn]
    exact Nat.odd_iff.mpr hodd
  have hn'odd : n' % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp hoddprod).2
  have hcop : Nat.Coprime (q ^ e) n' :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd)
  refine ⟨q, e, n', hq, hq2, he, hnd, hnn, hlt, hn'odd, ?_⟩
  rw [hnn, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow hq]

theorem sq_of_odd_sigma : ∀ n : ℕ, n % 2 = 1 → ArithmeticFunction.sigma 1 n % 2 = 1 →
    ∃ r : ℕ, n = r ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hodd hs
    by_cases h1 : n = 1
    · exact ⟨1, by rw [h1]; norm_num⟩
    · obtain ⟨q, e, n', hq, hq2, he, hnd, hnn, hlt, hn'odd, hsig⟩ := decomp n (by omega) hodd
      rw [hsig] at hs
      obtain ⟨hSo, hTo⟩ := Nat.odd_mul.mp (Nat.odd_iff.mpr hs)
      have hS1 := Nat.odd_iff.mp hSo
      have hT1 := Nat.odd_iff.mp hTo
      rw [gs2 q hq2 e] at hS1
      obtain ⟨r', hr'⟩ := ih n' hlt hn'odd hT1
      obtain ⟨j, hj⟩ : ∃ j, e = 2 * j := ⟨e / 2, by omega⟩
      refine ⟨q ^ j * r', ?_⟩
      rw [hnn, hr', hj]
      ring

theorem euler : ∀ n : ℕ, n % 2 = 1 → ArithmeticFunction.sigma 1 n % 4 = 2 →
    ∃ p k r : ℕ, p.Prime ∧ p % 4 = 1 ∧ p.Coprime r ∧ n = p ^ (4 * k + 1) * r ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hodd hs
    by_cases h1 : n = 1
    · exfalso
      have h11 : ArithmeticFunction.sigma 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
      rw [h1, h11] at hs
      omega
    · obtain ⟨q, e, n', hq, hq2, he, hnd, hnn, hlt, hn'odd, hsig⟩ := decomp n (by omega) hodd
      rw [hsig] at hs
      rcases mul_mod4 _ _ hs with ⟨hS, hT⟩ | ⟨hS, hT⟩
      · rw [gs2 q hq2 e] at hS
        obtain ⟨j, hj⟩ : ∃ j, e = 2 * j := ⟨e / 2, by omega⟩
        obtain ⟨p, k, r, hp, hp4, hcop, hn'⟩ := ih n' hlt hn'odd hT
        have hpn' : p ∣ n' := by
          rw [hn']
          exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
        have hpq : p ≠ q := by
          intro h
          rw [h] at hpn'
          exact hnd hpn'
        refine ⟨p, k, q ^ j * r, hp, hp4, ?_, ?_⟩
        · exact Nat.Coprime.mul_right
            (Nat.Coprime.pow_right j ((Nat.coprime_primes hp hq).mpr hpq)) hcop
        · rw [hnn, hn', hj]
          ring
      · have hq4 : q % 4 = 1 := by
          by_contra hne
          have h3 : q % 4 = 3 := by omega
          have h4 := gs4_three q h3 e
          split_ifs at h4 <;> omega
        rw [gs4_one q hq4 e] at hS
        obtain ⟨r, hr⟩ := sq_of_odd_sigma n' hn'odd hT
        refine ⟨q, e / 4, r, hq, hq4, ?_, ?_⟩
        · apply (Nat.Prime.coprime_iff_not_dvd hq).mpr
          intro hqr
          apply hnd
          rw [hr]
          exact dvd_pow hqr (by norm_num)
        · have he4 : 4 * (e / 4) + 1 = e := by omega
          rw [he4, hnn, hr]

theorem count (n : ℕ) (hn : 0 < n) (hs : ArithmeticFunction.sigma 1 n = 2 * n) :
    a324213 n = 2 := by
  show ((Finset.range (ArithmeticFunction.sigma 1 n + 1)).filter fun (i : ℕ) =>
    Int.gcd ((n : ℤ) - i) (2 * (n : ℤ) - (ArithmeticFunction.sigma 1 n : ℕ)) = 1).card = 2
  rw [hs]
  have e0 : (2 * (n : ℤ) - ((2 * n : ℕ) : ℤ)) = 0 := by
    push_cast
    ring
  rw [e0]
  have hf : ((Finset.range (2 * n + 1)).filter fun (i : ℕ) => Int.gcd ((n : ℤ) - i) 0 = 1) =
      {n - 1, n + 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      Int.gcd_zero_right]
    constructor
    · rintro ⟨hi, hg⟩
      rcases Int.natAbs_eq_iff.mp hg with h | h <;> omega
    · rintro (h | h)
      · subst h
        exact ⟨by omega, Int.natAbs_eq_iff.mpr (Or.inl (by omega))⟩
      · subst h
        exact ⟨by omega, Int.natAbs_eq_iff.mpr (Or.inr (by omega))⟩
  rw [hf]
  exact Finset.card_pair (by omega)

theorem final (h : ∀ n : ℕ, inA228058 n → 2 < a324213 n) (n : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) : False := by
  have hpos : 0 < n := hperf.2
  have hs : ArithmeticFunction.sigma 1 n = 2 * n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hodd' : n % 2 = 1 := Nat.odd_iff.mp hodd
  obtain ⟨p, k, r, hp, hp4, hcop, hn⟩ := euler n hodd' (by rw [hs]; omega)
  have hr : 1 < r := by
    by_contra hle
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with h0 | h1
    · rw [h0] at hn
      simp at hn
      omega
    · rw [h1, one_pow, mul_one] at hn
      have h3 := gs_lt p (4 * k + 1) hp.two_le
      rw [hn, ArithmeticFunction.sigma_one_apply_prime_pow hp] at hs
      omega
  have hin : inA228058 n := ⟨hodd, p, k, r, hp, hp4, hr, hcop, hn⟩
  have h2 := h n hin
  rw [count n hpos hs] at h2
  omega

end OMA.OEISA325819

theorem OMA.solution : type_of% @OMA.S_oeis_a325819.main := by
  intro h
  rintro ⟨n, hodd, hperf⟩
  exact OMA.OEISA325819.final h n hodd hperf
