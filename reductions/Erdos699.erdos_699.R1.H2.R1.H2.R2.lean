import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1

namespace OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R2

open scoped BigOperators

private lemma prime_mod_six {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
  have hm2 : (p % 6) % 2 = p % 2 := by
    first
    | exact Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
    | omega
  have hm3 : (p % 6) % 3 = p % 3 := by
    first
    | exact Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
    | omega
  have hr2 : (p % 6) % 2 ≠ 0 := by rwa [hm2]
  have hr3 : (p % 6) % 3 ≠ 0 := by rwa [hm3]
  have hres : ∀ r : Fin 6, r.val % 2 ≠ 0 → r.val % 3 ≠ 0 →
      r.val = 1 ∨ r.val = 5 := by decide
  exact hres ⟨p % 6, Nat.mod_lt p (by decide)⟩ hr2 hr3

private lemma count_six (m : ℕ) (hm : 4 ≤ m) :
    Nat.primeCounting' (m + 6) ≤ Nat.primeCounting' m + 2 := by
  let w (k : ℕ) : ℕ := if k % 6 = 1 ∨ k % 6 = 5 then 1 else 0
  have hstep (k : ℕ) (hk : 4 ≤ k) :
      Nat.primeCounting' (k + 1) ≤ Nat.primeCounting' k + w k := by
    change Nat.count Nat.Prime (k + 1) ≤ Nat.count Nat.Prime k + w k
    rw [Nat.count_succ]
    by_cases hp : k.Prime
    · have hr := prime_mod_six hp hk
      simp [hp, w, hr, Nat.succ_eq_add_one] <;> omega
    · simp [hp] <;> omega
  have hperiod (x t : ℕ) : w (x + t) = w (x % 6 + t) := by
    have he : (x + t) % 6 = (x % 6 + t) % 6 := by
      rw [Nat.add_mod x t 6, Nat.add_mod (x % 6) t 6, Nat.mod_mod]
    simp only [w, he]
  have hsmall : ∀ r : Fin 6,
      w (r.val + 0) + w (r.val + 1) + w (r.val + 2) +
        w (r.val + 3) + w (r.val + 4) + w (r.val + 5) = 2 := by
    dsimp only [w]
    decide
  have hsum : w (m + 0) + w (m + 1) + w (m + 2) +
      w (m + 3) + w (m + 4) + w (m + 5) = 2 := by
    rw [hperiod m 0, hperiod m 1, hperiod m 2, hperiod m 3, hperiod m 4, hperiod m 5]
    exact hsmall ⟨m % 6, Nat.mod_lt m (by decide)⟩
  have h0 : Nat.primeCounting' (m + 1) ≤ Nat.primeCounting' m + w m :=
    hstep m hm
  have h1 : Nat.primeCounting' (m + 2) ≤ Nat.primeCounting' (m + 1) + w (m + 1) :=
    hstep (m + 1) (by omega)
  have h2 : Nat.primeCounting' (m + 3) ≤ Nat.primeCounting' (m + 2) + w (m + 2) :=
    hstep (m + 2) (by omega)
  have h3 : Nat.primeCounting' (m + 4) ≤ Nat.primeCounting' (m + 3) + w (m + 3) :=
    hstep (m + 3) (by omega)
  have h4 : Nat.primeCounting' (m + 5) ≤ Nat.primeCounting' (m + 4) + w (m + 4) :=
    hstep (m + 4) (by omega)
  have h5 : Nat.primeCounting' (m + 6) ≤ Nat.primeCounting' (m + 5) + w (m + 5) :=
    hstep (m + 5) (by omega)
  rw [Nat.add_zero] at hsum
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma count_ge_33 (i : ℕ) (hi : 33 ≤ i) :
    3 * Nat.primeCounting' i ≤ i := by
  have hbase : ∀ r : Fin 6,
      3 * Nat.primeCounting' (33 + r.val) ≤ 33 + r.val := by decide
  revert hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hlt : i < 39
    · have hb := hbase ⟨i - 33, by omega⟩
      change 3 * Nat.primeCounting' (33 + (i - 33)) ≤ 33 + (i - 33) at hb
      have he : 33 + (i - 33) = i := by omega
      rwa [he] at hb
    · have hp := ih (i - 6) (by omega) (by omega)
      have hs := count_six (i - 6) (by omega)
      have he : i - 6 + 6 = i := by omega
      rw [he] at hs
      omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma index_range {i : ℕ} (hi : 3 ≤ i)
    (hc : i < 3 * Nat.primeCounting' i) :
    (4 ≤ i ∧ i ≤ 26) ∨ i = 32 := by
  have hlt : i < 33 := by
    by_contra h
    exact (not_lt_of_ge (count_ge_33 i (by omega))) hc
  have hsmall : ∀ r : Fin 33, 3 ≤ r.val →
      r.val < 3 * Nat.primeCounting' r.val →
      (4 ≤ r.val ∧ r.val ≤ 26) ∨ r.val = 32 := by decide
  exact hsmall ⟨i, hlt⟩ hi hc

private lemma count_needed {n i j : ℕ} (hi : 0 < i) (hn : 0 < n)
    (hsize : j ^ 3 < n ^ 2)
    (hpow : n ^ (i - Nat.primeCounting' i) ≤ j ^ i) :
    i < 3 * Nat.primeCounting' i := by
  by_contra hc
  have he : 2 * i ≤ 3 * (i - Nat.primeCounting' i) := by omega
  have hcube : (n ^ (i - Nat.primeCounting' i)) ^ 3 ≤ (j ^ i) ^ 3 := by
    simpa only [pow_succ, pow_zero, one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul hpow hpow) hpow
  have hle : (n ^ 2) ^ i ≤ (j ^ 3) ^ i := by
    calc
      (n ^ 2) ^ i = n ^ (2 * i) := (pow_mul n 2 i).symm
      _ ≤ n ^ (3 * (i - Nat.primeCounting' i)) := Nat.pow_le_pow_right hn he
      _ = (n ^ (i - Nat.primeCounting' i)) ^ 3 := by
        rw [Nat.mul_comm 3 (i - Nat.primeCounting' i), pow_mul]
      _ ≤ (j ^ i) ^ 3 := hcube
      _ = j ^ (i * 3) := (pow_mul j i 3).symm
      _ = (j ^ 3) ^ i := by rw [Nat.mul_comm i 3, pow_mul]
  have hstrict (k : ℕ) : (j ^ 3) ^ (k + 1) < (n ^ 2) ^ (k + 1) := by
    induction k with
    | zero => simpa using hsize
    | succ k ih =>
      rw [pow_succ (j ^ 3) (k + 1), pow_succ (n ^ 2) (k + 1)]
      exact (Nat.mul_le_mul_left _ hsize.le).trans_lt
        (mul_lt_mul_of_pos_right ih (pow_pos hn 2))
  have hie : i - 1 + 1 = i := by omega
  have hlt : (j ^ 3) ^ i < (n ^ 2) ^ i := by
    simpa only [hie] using hstrict (i - 1)
  exact (not_lt_of_ge hle) hlt

private lemma split_mod_mul (x q r : ℕ) (hq : 0 < q) (hr : 0 < r) :
    x % (q * r) = x % q + q * ((x / q) % r) := by
  have hdecomp :
      x = (x % q + q * ((x / q) % r)) + (q * r) * ((x / q) / r) := by
    calc
      x = x % q + q * (x / q) := (Nat.mod_add_div x q).symm
      _ = x % q + q * ((x / q) % r + r * ((x / q) / r)) :=
        congrArg (fun t : ℕ => x % q + q * t) (Nat.mod_add_div (x / q) r).symm
      _ = _ := by ring
  have hlt : x % q + q * ((x / q) % r) < q * r := by
    calc
      x % q + q * ((x / q) % r) < q + q * ((x / q) % r) :=
        Nat.add_lt_add_right (Nat.mod_lt x hq) _
      _ = q * ((x / q) % r + 1) := by ring
      _ ≤ q * r := Nat.mul_le_mul_left q (Nat.mod_lt (x / q) hr)
  have hd : q * r ∣ (q * r) * ((x / q) / r) := ⟨_, rfl⟩
  calc
    x % (q * r) = ((x % q + q * ((x / q) % r)) +
        (q * r) * ((x / q) / r)) % (q * r) :=
      congrArg (fun t : ℕ => t % (q * r)) hdecomp
    _ = _ := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt hlt]

private lemma lift_carry {n j q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hc : (n / q) % r < (j / q) % r) :
    n % (q * r) < j % (q * r) := by
  rw [split_mod_mul n q r hq hr, split_mod_mul j q r hq hr]
  calc
    n % q + q * ((n / q) % r) < q + q * ((n / q) % r) :=
      Nat.add_lt_add_right (Nat.mod_lt n hq) _
    _ = q * ((n / q) % r + 1) := by ring
    _ ≤ q * ((j / q) % r) := Nat.mul_le_mul_left q hc
    _ ≤ j % q + q * ((j / q) % r) := by omega

private lemma local_obstruction {n i j : ℕ} (hi : 3 ≤ i) (hin : i ≤ n) (hjn : j ≤ n)
    (hno : ¬ ∃ p a b : ℕ, p.Prime ∧ i ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p ^ a < i % p ^ a ∧ n % p ^ b < j % p ^ b) :
    ∀ u < i, ∀ p ∈ (n - u).primeFactors, i ≤ p →
      let q := p ^ (n - u).factorization p
      i < q →
        j % q + (n - j) % q = u ∧ ¬ p ∣ (n / q).choose (j / q) := by
  intro u hu p hp hip
  let a := (n - u).factorization p
  let q := p ^ a
  change i < q → j % q + (n - j) % q = u ∧ ¬ p ∣ (n / q).choose (j / q)
  intro hq
  have hqpos : 0 < q := by omega
  have huq : u < q := hu.trans hq
  have hprime := Nat.prime_of_mem_primeFactors hp
  have ha : 0 < a := by
    by_contra h
    have hz : a = 0 := by omega
    have he : i < p ^ a := hq
    rw [hz, pow_zero] at he
    omega
  have hd : q ∣ n - u := by
    have hm : n - u ≠ 0 := by omega
    change p ^ (n - u).factorization p ∣ n - u
    calc
      _ ∣ (∏ r ∈ (n - u).primeFactors, r ^ (n - u).factorization r) := by
        first
        | exact Finset.dvd_prod_of_mem _ hp
        | exact Finset.dvd_prod_of_mem hp
        | exact?
      _ = _ := (Nat.prod_primeFactors_pow_factorization hm).symm
  have hrem : n % q = u := by
    have he : n = (n - u) + u := by omega
    calc
      n % q = ((n - u) + u) % q := congrArg (fun t : ℕ => t % q) he
      _ = u := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt huq]
  have hfirst : n % p ^ a < i % p ^ a := by
    change n % q < i % q
    simpa only [hrem, Nat.mod_eq_of_lt hq] using hu
  have hjrem : j % q ≤ u := by
    by_contra h
    apply hno
    refine ⟨p, a, a, hprime, hip, ha, ha, hfirst, ?_⟩
    change n % q < j % q
    rw [hrem]
    omega
  constructor
  · have hs : (j % q + (n - j) % q) % q = u := by
      rw [← Nat.add_mod, Nat.add_sub_of_le hjn, hrem]
    by_cases hlt : j % q + (n - j) % q < q
    · simpa only [Nat.mod_eq_of_lt hlt] using hs
    · have hnlt := Nat.mod_lt (n - j) hqpos
      have hge : q ≤ j % q + (n - j) % q := by omega
      have hsub : j % q + (n - j) % q - q < q := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at hs
      omega
  · intro hdq
    have hjq : j / q ≤ n / q := Nat.div_le_div_right hjn
    obtain ⟨b, hb, hc⟩ :=
      OMA.R_Erdos699_erdos_699_R1_H2_R1.carry_of_dvd hprime hjq hdq
    apply hno
    refine ⟨p, a, a + b, hprime, hip, ha, by omega, hfirst, ?_⟩
    rw [pow_add]
    exact lift_carry hqpos (pow_pos hprime.pos b) hc

def H1 : Prop :=
  ∀ n i j : ℕ, 4 ≤ i → i ≤ 26 → j ≤ n / 2 → n ≤ j ^ 2 →
    j ^ 3 < n ^ 2 → n ^ (i - Nat.primeCounting' i) ≤ j ^ i →
    3 * i < 2 * j →
    (∀ u < i, ∀ p ∈ (n - u).primeFactors, i ≤ p →
      let q := p ^ (n - u).factorization p
      i < q → j % q + (n - j) % q = u ∧ ¬ p ∣ (n / q).choose (j / q)) →
    False

def H2 : Prop :=
  ∀ n j : ℕ, j ≤ n / 2 → n ≤ j ^ 2 → j ^ 3 < n ^ 2 →
    n ^ 21 ≤ j ^ 32 → 96 < 2 * j →
    (∀ u < 32, ∀ p ∈ (n - u).primeFactors, 32 ≤ p →
      let q := p ^ (n - u).factorization p
      32 < q → j % q + (n - j) % q = u ∧ ¬ p ∣ (n / q).choose (j / q)) →
    False

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R1.H2 := by
  intro h1 h2 n i j hi hij hjn hsq hsize hpow hfar
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hc := count_needed (by omega : 0 < i) (by omega : 0 < n) hsize hpow
  have hind := index_range hi hc
  by_contra hno
  have hlocal := local_obstruction hi (by omega : i ≤ n) hjn' hno
  rcases hind with ⟨h4, h26⟩ | rfl
  · exact h1 n i j h4 h26 hjn hsq hsize hpow hfar hlocal
  · have he : 32 - Nat.primeCounting' 32 = 21 := by decide
    have hpow' : n ^ 21 ≤ j ^ 32 := by simpa only [he] using hpow
    exact h2 n j hjn hsq hsize hpow' hfar hlocal

end OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R2
