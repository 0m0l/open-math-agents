import OMAReductions.R_oeis_a395523_R1_H1_R1
import Mathlib

-- Step oeis-a395523.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a395523.R1.H1.R1
-- Credit: @anuragbhatnagar

open OMA.S_oeis_a395523 OMA.R_oeis_a395523_R1_H1_R1

namespace OMA_a395523

private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

private def fibM (R : Type*) [Zero R] [One R] : Mat R :=
  !![0, 1; 1, 1]

private def IsPeriod (n k : ℕ) : Prop :=
  Nat.fib k % n = 0 ∧ Nat.fib (k + 1) % n = 1 % n

private lemma fibM_pow_nat (k : ℕ) :
    (fibM ℕ) ^ (k + 1) = !![Nat.fib k, Nat.fib (k + 1); Nat.fib (k + 1), Nat.fib (k + 2)] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fibM, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]

private lemma fibM_map_pow (n k : ℕ) :
    ((fibM ℕ) ^ k).map (Nat.cast : ℕ → ZMod n) = (fibM (ZMod n)) ^ k := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fibM, Matrix.mul_apply, Fin.sum_univ_two]

private lemma fibM_pow_zmod_eq_one_iff (n k : ℕ) :
    (fibM (ZMod n)) ^ k = 1 ↔ IsPeriod n k := by
  cases k with
  | zero =>
    simp [IsPeriod]
  | succ k =>
    rw [← fibM_map_pow, fibM_pow_nat]
    constructor
    · intro h
      have h01 : (Nat.fib (k + 1) : ZMod n) = 0 := by
        have := congr_fun (congr_fun h 0) 1
        simpa using this
      have h11 : (Nat.fib (k + 2) : ZMod n) = 1 := by
        have := congr_fun (congr_fun h 1) 1
        simpa using this
      constructor
      · have := (ZMod.natCast_eq_natCast_iff' (Nat.fib (k + 1)) 0 n).mp (by simpa using h01)
        simpa using this
      · exact (ZMod.natCast_eq_natCast_iff' (Nat.fib (k + 2)) 1 n).mp (by simpa using h11)
    · rintro ⟨h0, h1⟩
      have hz0 : (Nat.fib (k + 1) : ZMod n) = 0 := by
        rw [← Nat.cast_zero]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by simpa using h0)
      have hz1 : (Nat.fib (k + 2) : ZMod n) = 1 := by
        rw [← Nat.cast_one]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
      have hz_prev : (Nat.fib k : ZMod n) = 1 := by
        have hadd : (Nat.fib (k + 2) : ZMod n) = (Nat.fib k : ZMod n) + (Nat.fib (k + 1) : ZMod n) := by
          rw [Nat.fib_add_two, Nat.cast_add]
        rw [hz1, hz0, add_zero] at hadd
        exact hadd.symm
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hz0, hz1, hz_prev]

private lemma isPeriod_mul (n k m : ℕ) (h : IsPeriod n k) : IsPeriod n (k * m) := by
  rw [← fibM_pow_zmod_eq_one_iff] at h ⊢
  rw [pow_mul, h, one_pow]

private lemma isPeriod_of_dvd {d n k : ℕ} (hd : d ∣ n) (h : IsPeriod n k) : IsPeriod d k := by
  constructor
  · exact Nat.mod_eq_zero_of_dvd (hd.trans (Nat.dvd_of_mod_eq_zero h.1))
  · exact (Nat.ModEq.of_dvd hd h.2)

private lemma isPeriod_mul_coprime {a b k : ℕ} (hab : a.Coprime b)
    (ha : IsPeriod a k) (hb : IsPeriod b k) : IsPeriod (a * b) k := by
  constructor
  · exact Nat.mod_eq_zero_of_dvd
      (hab.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero ha.1) (Nat.dvd_of_mod_eq_zero hb.1))
  · exact (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨ha.2, hb.2⟩

private lemma fibM_inv_zmod (n : ℕ) :
    fibM (ZMod n) * !![(-1 : ZMod n), 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fibM, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pisano_dvd_of_isPeriod {n k : ℕ} (hn : 0 < n) (hk : IsPeriod n k) :
    pisano n ∣ k := by
  obtain ⟨ht_pos, ht0, ht1⟩ := pisano_mem n hn
  set t := pisano n
  have htP : (fibM (ZMod n)) ^ t = 1 := (fibM_pow_zmod_eq_one_iff n t).mpr ⟨ht0, ht1⟩
  have hkP : (fibM (ZMod n)) ^ k = 1 := (fibM_pow_zmod_eq_one_iff n k).mpr hk
  have hrem : (fibM (ZMod n)) ^ (k % t) = 1 := by
    have hdiv : k = t * (k / t) + k % t := (Nat.div_add_mod k t).symm
    rw [hdiv, pow_add, pow_mul, htP, one_pow, one_mul] at hkP
    exact hkP
  have hremP : IsPeriod n (k % t) := (fibM_pow_zmod_eq_one_iff n (k % t)).mp hrem
  by_contra hndvd
  have hpos : 0 < k % t := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hle : t ≤ k % t := Nat.sInf_le (s := {u : ℕ | 0 < u ∧ Nat.fib u % n = 0 ∧ Nat.fib (u + 1) % n = 1 % n})
    ⟨hpos, hremP.1, hremP.2⟩
  have hlt : k % t < t := Nat.mod_lt k ht_pos
  omega

private lemma isPeriod_two : IsPeriod 2 3 := by unfold IsPeriod; decide
private lemma isPeriod_three : IsPeriod 3 8 := by unfold IsPeriod; decide
private lemma isPeriod_five : IsPeriod 5 20 := by unfold IsPeriod; decide

private lemma lift_mat_pow {p k : ℕ} (hk : 1 ≤ k) {A B : Mat ℤ}
    (hA : A = 1 + ((p ^ k : ℕ) : ℤ) • B) :
    ∃ C : Mat ℤ, A ^ p = 1 + ((p ^ (k + 1) : ℕ) : ℤ) • C := by
  have hrec : ∀ r : ℕ, ∃ D : Mat ℤ,
      A ^ r = 1 + ((r * p ^ k : ℕ) : ℤ) • B + ((p ^ (k + 1) : ℕ) : ℤ) • D := by
    intro r
    induction r with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ r ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨D + ((p ^ k : ℕ) : ℤ) • (D * B) + ((r * p ^ (k - 1) : ℕ) : ℤ) • (B * B), ?_⟩
      rw [pow_succ, hD, hA]
      have hpk1 : (p : ℤ) ^ (k + 1) = (p : ℤ) ^ k * (p : ℤ) := pow_succ (p : ℤ) k
      have hpk : (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      all_goals push_cast; rw [hpk1, hpk]; ring
  obtain ⟨D, hD⟩ := hrec p
  refine ⟨B + D, ?_⟩
  rw [hD]
  have hp : ((p * p ^ k : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) := by
    rw [pow_succ']
  rw [hp, smul_add, add_assoc]

private lemma isPeriod_lift {p k t : ℕ} (hk : 1 ≤ k) (h : IsPeriod (p ^ k) t) :
    IsPeriod (p ^ (k + 1)) (t * p) := by
  have hzm : (fibM (ZMod (p ^ k))) ^ t = 1 := (fibM_pow_zmod_eq_one_iff (p ^ k) t).mpr h
  have hentry : ∀ i j : Fin 2, (((p ^ k : ℕ) : ℤ)) ∣ (((fibM ℤ) ^ t - 1) i j) := by
    intro i j
    have hmap : ((fibM ℤ) ^ t).map (Int.cast : ℤ → ZMod (p ^ k)) = (fibM (ZMod (p ^ k))) ^ t := by
      clear hzm h
      induction t with
      | zero => ext a b; fin_cases a <;> fin_cases b <;> simp
      | succ m ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext a b; fin_cases a <;> fin_cases b <;> simp [fibM, Matrix.mul_apply, Fin.sum_univ_two]
    have h0 : ((((fibM ℤ) ^ t - 1) i j : ℤ) : ZMod (p ^ k)) = 0 := by
      have h1 := congr_fun (congr_fun (hmap.trans hzm) i) j
      simp only [Matrix.map_apply, Matrix.sub_apply, Int.cast_sub] at h1 ⊢
      have h1' : ((1 : Mat ℤ) i j : ZMod (p ^ k)) = (1 : Mat (ZMod (p ^ k))) i j := by
        fin_cases i <;> fin_cases j <;> simp
      rw [h1, h1', sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  choose B hB using hentry
  have hA : (fibM ℤ) ^ t = 1 + ((p ^ k : ℕ) : ℤ) • Matrix.of B := by
    ext i j
    have := hB i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linarith
  obtain ⟨C, hC⟩ := lift_mat_pow hk hA
  rw [← fibM_pow_zmod_eq_one_iff]
  have hmap2 : ((fibM ℤ) ^ (t * p)).map (Int.cast : ℤ → ZMod (p ^ (k + 1))) =
      (fibM (ZMod (p ^ (k + 1)))) ^ (t * p) := by
    clear hC hA hB hzm h
    set M' := p ^ (k + 1)
    induction (t * p) with
    | zero => ext a b; fin_cases a <;> fin_cases b <;> simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]
      ext a b; fin_cases a <;> fin_cases b <;> simp [fibM, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← hmap2, pow_mul, hC]
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  fin_cases i <;> fin_cases j <;> simp

private lemma isPeriod_prime_pow {p t : ℕ} (h : IsPeriod p t) :
    ∀ e : ℕ, 1 ≤ e → IsPeriod (p ^ e) (t * p ^ (e - 1)) := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => simpa using h
  | succ e he ih =>
    have hlift := isPeriod_lift he ih
    have hexp : t * p ^ (e - 1) * p = t * p ^ (e + 1 - 1) := by
      rw [mul_assoc, ← pow_succ]
      congr 2
      omega
    rw [hexp] at hlift
    exact hlift

private lemma isPeriod_prime_gt_five {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    IsPeriod p (2 * (p - 1) * (p + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← fibM_pow_zmod_eq_one_iff]
  set M : Mat (ZMod p) := fibM (ZMod p)
  set D : Mat (ZMod p) := (2 : ZMod p) • M - 1
  have hM2 : M ^ 2 = M + 1 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, fibM, Matrix.mul_apply, Fin.sum_univ_two]
  have hD2 : D ^ 2 = (5 : ZMod p) • (1 : Mat (ZMod p)) := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, M, fibM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hp_odd : p % 2 = 1 := by
    have h2 : p ≠ 2 := by omega
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
    omega
  set m := (p - 1) / 2
  have hm : p = 2 * m + 1 := by omega
  have hDp : D ^ p = ((5 : ZMod p) ^ m) • D := by
    calc D ^ p = D ^ (2 * m + 1) := congr_arg (D ^ ·) hm
      _ = (D ^ 2) ^ m * D := by rw [pow_add, pow_mul, pow_one]
      _ = ((5 : ZMod p) ^ m) • D := by rw [hD2, smul_pow, one_pow, smul_mul_assoc, one_mul]
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
    have hle : p ≤ 5 := Nat.le_of_dvd (by decide) hd
    omega
  have h5sq : ((5 : ZMod p) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, show m * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h5ne
  have h5pm : (5 : ZMod p) ^ m = 1 ∨ (5 : ZMod p) ^ m = -1 := sq_eq_one_iff.mp h5sq
  have h1D : (1 : Mat (ZMod p)) + D = (2 : ZMod p) • M := by
    simp [D]
  have h1Dp : ((1 : Mat (ZMod p)) + D) ^ p = 1 + D ^ p := by
    rw [add_comm (1 : Mat (ZMod p)) D]
    have hcomm : Commute D (1 : Mat (ZMod p)) := Commute.one_right D
    rw [hcomm.add_pow, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, one_pow, Nat.sub_self]
    have hp1 : p = (p - 1) + 1 := by omega
    have hsum : ∑ x ∈ Finset.range p, D ^ x * (1 : Mat (ZMod p)) ^ (p - x) * (p.choose x : ℕ) = 1 := by
      rw [show Finset.range p = Finset.range ((p - 1) + 1) from congr_arg Finset.range hp1,
        Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      have hmid : ∑ j ∈ Finset.range (p - 1),
          D ^ (j + 1) * (p.choose (j + 1) : ℕ) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj1 : 0 < j + 1 := by omega
        have hjp : j + 1 < p := by
          have := Finset.mem_range.mp hj
          omega
        have hdvd : p ∣ p.choose (j + 1) := hp.dvd_choose_self hj1.ne' hjp
        have hzero : ((p.choose (j + 1) : ℕ) : Mat (ZMod p)) = 0 := by
          ext a b
          have hz : ((p.choose (j + 1) : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
          simp [Matrix.natCast_apply, hz]
        rw [hzero, mul_zero]
      rw [hmid, zero_add]
    simpa [one_pow, mul_one] using congr_arg (· + D ^ p) hsum
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have h2p : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
  have h2Mp : (2 : ZMod p) • M ^ p = 1 + D ^ p := by
    rw [← h1Dp, h1D, smul_pow, h2p]
  rcases h5pm with hpos | hneg
  · have hMp : M ^ p = M := by
      have h2eq : (2 : ZMod p) • M ^ p = (2 : ZMod p) • M := by
        rw [h2Mp, hDp, hpos, one_smul, h1D]
      have := congr_arg ((2 : ZMod p)⁻¹ • ·) h2eq
      simpa [smul_smul, inv_mul_cancel₀ h2ne] using this
    have hMp1 : M ^ (p - 1) = 1 := by
      have h1 : M ^ (p - 1) * M = M := by
        rw [← pow_succ, show p - 1 + 1 = p by omega, hMp]
      have h2 := congr_arg (· * !![(-1 : ZMod p), 1; 1, 0]) h1
      simp only [M, mul_assoc, fibM_inv_zmod, mul_one] at h2
      exact h2
    rw [show 2 * (p - 1) * (p + 1) = (p - 1) * (2 * (p + 1)) by ring, pow_mul, hMp1, one_pow]
  · have hMp : M ^ p = 1 - M := by
      have h2eq : (2 : ZMod p) • M ^ p = (2 : ZMod p) • (1 - M) := by
        rw [h2Mp, hDp, hneg, neg_one_smul, smul_sub]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [D, M, fibM] <;> ring
      have := congr_arg ((2 : ZMod p)⁻¹ • ·) h2eq
      simpa [smul_smul, inv_mul_cancel₀ h2ne] using this
    have hMp1 : M ^ (p + 1) = -1 := by
      rw [pow_succ, hMp, sub_mul, one_mul, ← sq, hM2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hMp2 : M ^ (2 * (p + 1)) = 1 := by
      rw [mul_comm, pow_mul, hMp1]
      simp
    rw [show 2 * (p - 1) * (p + 1) = (2 * (p + 1)) * (p - 1) by ring, pow_mul, hMp2, one_pow]

private def B (q : ℕ) : ℕ :=
  if q = 2 then 3
  else if q = 3 then 8
  else if q = 5 then 20
  else 2 * (q - 1) * (q + 1)

private lemma B_pos {q : ℕ} (hq : q.Prime) : 0 < B q := by
  unfold B
  split_ifs
  · decide
  · decide
  · decide
  · have h2 := hq.two_le
    have h1 : 0 < q - 1 := by omega
    positivity

private lemma isPeriod_B {q : ℕ} (hq : q.Prime) : IsPeriod q (B q) := by
  unfold B
  split_ifs with h2 h3 h5
  · subst h2; exact isPeriod_two
  · subst h3; exact isPeriod_three
  · subst h5; exact isPeriod_five
  · have hq5 : 5 < q := by
      have h2' := hq.two_le
      by_contra hle
      push Not at hle
      interval_cases q
      · exact h2 rfl
      · exact h3 rfl
      · exact absurd hq (by decide)
      · exact h5 rfl
    exact isPeriod_prime_gt_five hq hq5

private lemma isPeriod_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    IsPeriod n (∏ q ∈ n.primeFactors, q ^ (n.factorization q - 1) * B q) := by
  have hne : n ≠ 0 := hn.ne'
  set K := ∏ q ∈ n.primeFactors, q ^ (n.factorization q - 1) * B q
  have hfactor : ∀ q ∈ n.primeFactors, IsPeriod (q ^ n.factorization q) K := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqe : 1 ≤ n.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hq))
    have hper : IsPeriod (q ^ n.factorization q) (B q * q ^ (n.factorization q - 1)) :=
      isPeriod_prime_pow (isPeriod_B hq_prime) (n.factorization q) hqe
    have hdvd : B q * q ^ (n.factorization q - 1) ∣ K := by
      rw [mul_comm]
      exact Finset.dvd_prod_of_mem _ hq
    obtain ⟨m, hm⟩ := hdvd
    rw [hm]
    exact isPeriod_mul _ _ _ hper
  have hprod : ∀ s : Finset ℕ, s ⊆ n.primeFactors →
      IsPeriod (∏ q ∈ s, q ^ n.factorization q) K := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact ⟨Nat.mod_one _, Nat.mod_one _⟩
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_mem : a ∈ n.primeFactors := hs (Finset.mem_insert_self a s)
      have hs_sub : s ⊆ n.primeFactors := Finset.Subset.trans (Finset.subset_insert a s) hs
      have hcop : (a ^ n.factorization a).Coprime (∏ q ∈ s, q ^ n.factorization q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
        have hq_p : q.Prime := Nat.prime_of_mem_primeFactors (hs_sub hq)
        have hne_aq : a ≠ q := fun h => ha (h ▸ hq)
        exact ((Nat.coprime_primes ha_p hq_p).mpr hne_aq).pow _ _
      exact isPeriod_mul_coprime hcop (hfactor a ha_mem) (ih hs_sub)
  have hself : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
    Nat.prod_factorization_pow_eq_self hne
  rw [← hself]
  exact hprod n.primeFactors Finset.Subset.rfl

private lemma eventualPeriod_of_dvd {d M t : ℕ} (hd : d ∣ M) (h : eventualPeriod M t) :
    eventualPeriod d t := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun m hm x => ?_⟩
  exact Int.ModEq.of_dvd (by exact_mod_cast hd) (hN m hm x)

private lemma eventualPeriod_of_self_period {M : ℕ} (hM : 0 < M) (hper : IsPeriod M M) :
    ∃ t : ℕ, 0 < t ∧ eventualPeriod M t := by
  have : NeZero M := ⟨hM.ne'⟩
  let g : ZMod M → ZMod M := fun a => (Int.fib (a.val : ℤ) : ZMod M)
  have hg : ∀ x : ℤ, (Int.fib x : ZMod M) = g (x : ZMod M) := by
    intro x
    have hmod : x ≡ ((x : ZMod M).val : ℤ) [ZMOD (M : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have h0 : ((((x : ZMod M).val : ℤ) - x : ℤ) : ZMod M) = 0 := by
        simp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hfib := fib_congr hper.1 hper.2 hmod
    have h0 : ((Int.fib ((x : ZMod M).val : ℤ) - Int.fib x : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hfib.dvd
    simp only [Int.cast_sub, sub_eq_zero] at h0
    exact h0.symm
  have hiter : ∀ m : ℕ, ∀ x : ℤ, ((Int.fib^[m]) x : ZMod M) = (g^[m]) (x : ZMod M) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hg, ih]
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => g^[m])
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (by omega)
  refine ⟨j - i, by omega, i, fun m hm x => ?_⟩
  have heq : g^[m + (j - i)] = g^[m] := by
    have h1 : m = (m - i) + i := by omega
    have h2 : m + (j - i) = (m - i) + j := by omega
    rw [h2, Function.iterate_add, ← hij, ← Function.iterate_add, ← h1]
  have hz : (((Int.fib^[m + (j - i)]) x : ℤ) : ZMod M) = (((Int.fib^[m]) x : ℤ) : ZMod M) := by
    rw [hiter, hiter, heq]
  rw [Int.modEq_iff_dvd]
  have h0 : ((((Int.fib^[m]) x - (Int.fib^[m + (j - i)]) x : ℤ)) : ZMod M) = 0 := by
    simp only [Int.cast_sub, hz, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0

private lemma five_smooth_eventualPeriod {n : ℕ} (hn : 0 < n)
    (hs : ∀ p ∈ n.primeFactors, p ≤ 5) :
    ∃ t : ℕ, 0 < t ∧ eventualPeriod n t := by
  set a := n.factorization 2
  set b := n.factorization 3
  set c := n.factorization 5
  set a' := max a 3
  set b' := max b 1
  set M := 2 ^ a' * 3 ^ b' * 5 ^ c
  have hMpos : 0 < M := by positivity
  have hn_dvd : n ∣ M := by
    have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
      Nat.prod_factorization_pow_eq_self hn.ne'
    have hsub : n.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp5 := hs p hp
      have hp2 := hp_prime.two_le
      interval_cases p
      · decide
      · decide
      · exact absurd hp_prime (by decide)
      · decide
    have hn_eq : n = 2 ^ a * 3 ^ b * 5 ^ c := by
      rw [← hself]
      have hprod : ∏ p ∈ ({2, 3, 5} : Finset ℕ), p ^ n.factorization p = 2 ^ a * 3 ^ b * 5 ^ c := by
        simp [a, b, c, mul_assoc]
      rw [← hprod]
      apply Finset.prod_subset hsub
      intro p _ hp_not
      have hz : n.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hp_not
      rw [hz, pow_zero]
    rw [hn_eq]
    exact Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_left a 3)) (Nat.pow_dvd_pow 3 (le_max_left b 1)))
      dvd_rfl
  have h2per : IsPeriod (2 ^ a') M := by
    have h1 := isPeriod_prime_pow isPeriod_two a' (by omega)
    have hd : 3 * 2 ^ (a' - 1) ∣ M := by
      have h2d : 2 ^ (a' - 1) ∣ 2 ^ a' := Nat.pow_dvd_pow 2 (by omega)
      have h3d : 3 ∣ 3 ^ b' := dvd_pow_self 3 (by omega)
      calc 3 * 2 ^ (a' - 1) = 2 ^ (a' - 1) * 3 := mul_comm _ _
        _ ∣ 2 ^ a' * 3 ^ b' := Nat.mul_dvd_mul h2d h3d
        _ ∣ 2 ^ a' * 3 ^ b' * 5 ^ c := dvd_mul_right _ _
    obtain ⟨m, hm⟩ := hd
    rw [hm]
    exact isPeriod_mul _ _ _ h1
  have h3per : IsPeriod (3 ^ b') M := by
    have h1 := isPeriod_prime_pow isPeriod_three b' (by omega)
    have hd : 8 * 3 ^ (b' - 1) ∣ M := by
      have h2d : 8 ∣ 2 ^ a' := by
        have : 2 ^ 3 ∣ 2 ^ a' := Nat.pow_dvd_pow 2 (le_max_right a 3)
        simpa using this
      have h3d : 3 ^ (b' - 1) ∣ 3 ^ b' := Nat.pow_dvd_pow 3 (by omega)
      calc 8 * 3 ^ (b' - 1) ∣ 2 ^ a' * 3 ^ b' := Nat.mul_dvd_mul h2d h3d
        _ ∣ 2 ^ a' * 3 ^ b' * 5 ^ c := dvd_mul_right _ _
    obtain ⟨m, hm⟩ := hd
    rw [hm]
    exact isPeriod_mul _ _ _ h1
  have h5per : IsPeriod (5 ^ c) M := by
    by_cases hc : c = 0
    · rw [hc, pow_zero]
      exact ⟨Nat.mod_one _, Nat.mod_one _⟩
    · have h1 := isPeriod_prime_pow isPeriod_five c (by omega)
      have hd : 20 * 5 ^ (c - 1) ∣ M := by
        have h2d : 4 ∣ 2 ^ a' := by
          have : 2 ^ 2 ∣ 2 ^ a' := Nat.pow_dvd_pow 2 (by omega)
          simpa using this
        have h20 : 20 * 5 ^ (c - 1) = 4 * 5 ^ c := by
          obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero hc
          rw [hc', Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
          ring
        rw [h20]
        exact Nat.mul_dvd_mul (h2d.trans (dvd_mul_right _ _)) dvd_rfl
      obtain ⟨m, hm⟩ := hd
      rw [hm]
      exact isPeriod_mul _ _ _ h1
  have hMper : IsPeriod M M := by
    have hcop23 : (2 ^ a').Coprime (3 ^ b') := (by decide : Nat.Coprime 2 3).pow _ _
    have hcop235 : (2 ^ a' * 3 ^ b').Coprime (5 ^ c) :=
      ((by decide : Nat.Coprime 2 5).pow _ _).mul_left ((by decide : Nat.Coprime 3 5).pow _ _)
    exact isPeriod_mul_coprime hcop235 (isPeriod_mul_coprime hcop23 h2per h3per) h5per
  obtain ⟨t, ht, hev⟩ := eventualPeriod_of_self_period hMpos hMper
  exact ⟨t, ht, eventualPeriod_of_dvd hn_dvd hev⟩

private lemma prime_dvd_B_lt {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hd : r ∣ B q) :
    r ≤ 5 ∨ r < q := by
  unfold B at hd
  split_ifs at hd with h2 h3 h5
  · left; exact (Nat.le_of_dvd (by decide) hd).trans (by decide)
  · left
    have h2' : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 3 by simpa using hd)
    exact (Nat.le_of_dvd (by decide) h2').trans (by decide)
  · left
    have h20 : r ∣ 2 ^ 2 * 5 := by simpa using hd
    rcases hr.dvd_mul.mp h20 with h2' | h5'
    · exact (Nat.le_of_dvd (by decide) (hr.dvd_of_dvd_pow h2')).trans (by decide)
    · exact Nat.le_of_dvd (by decide) h5'
  · right
    have hq5 : 5 < q := by
      have h2' := hq.two_le
      by_contra hle
      push Not at hle
      interval_cases q
      · exact h2 rfl
      · exact h3 rfl
      · exact absurd hq (by decide)
      · exact h5 rfl
    rcases hr.dvd_mul.mp hd with h2q | hqp
    · rcases hr.dvd_mul.mp h2q with h2' | hqm
      · exact (Nat.le_of_dvd (by decide) h2').trans_lt (by omega)
      · exact (Nat.le_of_dvd (show 0 < q - 1 by omega) hqm).trans_lt (by omega)
    · have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
      obtain ⟨m, hm⟩ := hq_odd
      have hqp2 : q + 1 = 2 * (m + 1) := by omega
      rw [hqp2] at hqp
      rcases hr.dvd_mul.mp hqp with h2' | hm1
      · exact (Nat.le_of_dvd (by decide) h2').trans_lt (by omega)
      · exact (Nat.le_of_dvd (show 0 < m + 1 by omega) hm1).trans_lt (by omega)

private lemma smooth_bound_eventualPeriod (P : ℕ) :
    ∀ n : ℕ, 0 < n → (∀ p ∈ n.primeFactors, p ≤ P) → ∃ t : ℕ, 0 < t ∧ eventualPeriod n t := by
  induction P using Nat.strong_induction_on with
  | h P ihP =>
    by_cases hP5 : P ≤ 5
    · intro n hn hle
      exact five_smooth_eventualPeriod hn (fun p hp => (hle p hp).trans hP5)
    · intro n hn hle
      have hPgt5 : 5 < P := by omega
      -- Inner induction on n.factorization P
      suffices hinner : ∀ e : ℕ, ∀ m : ℕ, 0 < m → (∀ p ∈ m.primeFactors, p ≤ P) →
          m.factorization P ≤ e → ∃ t : ℕ, 0 < t ∧ eventualPeriod m t from
        hinner (n.factorization P) n hn hle le_rfl
      intro e
      induction e with
      | zero =>
        intro m hm hmle hfac0
        have hlt : ∀ p ∈ m.primeFactors, p ≤ P - 1 := by
          intro p hp
          have hleP := hmle p hp
          have hneP : p ≠ P := by
            intro heq
            subst heq
            have hpos : 0 < m.factorization p :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
            omega
          omega
        exact ihP (P - 1) (by omega) m hm hlt
      | succ e ihe =>
        intro m hm hmle hface
        by_cases hP_mem : P ∈ m.primeFactors
        · have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP_mem
          set K := ∏ q ∈ m.primeFactors, q ^ (m.factorization q - 1) * B q
          have hK_pos : 0 < K := by
            apply Finset.prod_pos
            intro q hq
            have hqp := Nat.prime_of_mem_primeFactors hq
            exact Nat.mul_pos (pow_pos hqp.pos _) (B_pos hqp)
          have hKper : IsPeriod m K := isPeriod_prod_primeFactors hm
          have hpi_dvd : pisano m ∣ K := pisano_dvd_of_isPeriod hm hKper
          have hpi_pos : 0 < pisano m := (pisano_mem m hm).1
          have hpi_le : ∀ r ∈ (pisano m).primeFactors, r ≤ P := by
            intro r hr
            have hr_prime := Nat.prime_of_mem_primeFactors hr
            have hr_dvd_K : r ∣ K := (Nat.dvd_of_mem_primeFactors hr).trans hpi_dvd
            obtain ⟨q, hq, hr_dvd_q⟩ := hr_prime.prime.exists_mem_finset_dvd hr_dvd_K
            have hq_prime := Nat.prime_of_mem_primeFactors hq
            have hq_le : q ≤ P := hmle q hq
            rcases hr_prime.dvd_mul.mp hr_dvd_q with hqpow | hBq
            · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr_prime hq_prime).mp
                (hr_prime.dvd_of_dvd_pow hqpow)
              omega
            · rcases prime_dvd_B_lt hq_prime hr_prime hBq with h5 | hlt
              · omega
              · omega
          have hpi_fac : (pisano m).factorization P ≤ e := by
            have hleK : (pisano m).factorization P ≤ K.factorization P :=
              Nat.factorization_le_iff_dvd hpi_pos.ne' hK_pos.ne' |>.mpr hpi_dvd P
            have hK_fac : K.factorization P = m.factorization P - 1 := by
              rw [Nat.factorization_prod (fun q hq => by
                have hqp := Nat.prime_of_mem_primeFactors hq
                exact (Nat.mul_pos (pow_pos hqp.pos _) (B_pos hqp)).ne')]
              simp only [Finsupp.finsetSum_apply]
              rw [Finset.sum_eq_single P]
              · rw [Nat.factorization_mul (pow_pos hP_prime.pos _).ne' (B_pos hP_prime).ne']
                simp only [Finsupp.coe_add, Pi.add_apply]
                rw [Nat.Prime.factorization_pow hP_prime, Finsupp.single_eq_same]
                have hnotP : ¬ P ∣ B P := by
                  intro hd
                  rcases prime_dvd_B_lt hP_prime hP_prime hd with h5 | hlt <;> omega
                have hB0 : (B P).factorization P = 0 :=
                  Nat.factorization_eq_zero_of_not_dvd hnotP
                omega
              · intro q hq hqneP
                have hqp := Nat.prime_of_mem_primeFactors hq
                have hqlt : q < P := lt_of_le_of_ne (hmle q hq) hqneP
                rw [Nat.factorization_mul (pow_pos hqp.pos _).ne' (B_pos hqp).ne']
                simp only [Finsupp.coe_add, Pi.add_apply]
                have h1 : (q ^ (m.factorization q - 1)).factorization P = 0 := by
                  rw [Nat.Prime.factorization_pow hqp, Finsupp.single_eq_of_ne (Ne.symm hqneP)]
                have h2 : (B q).factorization P = 0 := by
                  apply Nat.factorization_eq_zero_of_not_dvd
                  intro hd
                  rcases prime_dvd_B_lt hqp hP_prime hd with h5 | hlt <;> omega
                omega
              · intro hnot
                exact absurd hP_mem hnot
            omega
          obtain ⟨t, ht, hev⟩ := ihe (pisano m) hpi_pos hpi_le hpi_fac
          exact ⟨t, ht, eventualPeriod_of_pisano m t hm hev⟩
        · have hfac0 : m.factorization P = 0 := by
            rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
            exact hP_mem
          exact ihe m hm hmle (by omega)

end OMA_a395523

theorem OMA.solution : OMA.R_oeis_a395523_R1_H1_R1.H1 := by
  intro n hn
  exact OMA_a395523.smooth_bound_eventualPeriod n n hn (fun p hp =>
    Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))
