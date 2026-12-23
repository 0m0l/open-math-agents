import OMAReductions.R_oeis_a364294_R1_H1_R1
import Mathlib

-- Credit: @MBimrose
/-!
# `oeis-a364294.R1.H1.R1.H3.R1` — partition of `H3`

Proved down-tree reduction of `OMA.R_oeis_a364294_R1_H1_R1.H3`.

It reuses, with credit, proved helper lemmas recorded in the project ledger:

* `work/01/w14_a_zero_residual.lean` (ledger L7403–L7406) as `AuxW14`;
* `work/01/w9_general.lean` (ledger L6151, L6169–L6171) as `AuxW9`;
* `work/01/w12_j_one_b2.lean` (ledger L7416–L7417, L7433–L7435) as `AuxW12`.

Only the open theorems (`a_zero_case`, `general_case`, `b2_root_obstruction`)
are omitted; their proved consequences are used as the restricted open
hypotheses `H1`–`H8` below.
-/

namespace OMA.R_oeis_a364294_R1_H1_R1_H3_R1

/-! ## Copied proved helper development (w14) -/

namespace AuxW14


private def X (a i b j : Nat) : Nat :=
  2^j * (2^b * (2^i * (2^a+1) - 1) + 1) - 1

private noncomputable def L (a i b j : Nat) : Nat :=
  Nat.nth Nat.Prime (i+j)^(a+1) * Nat.nth Nat.Prime j^b

private lemma X_zero_add_one (i b j : Nat) :
    X 0 i b j + 1 = 2^j * (2^b * (2^(i+1) - 1) + 1) := by
  have h1 : 2^i * (2^0 + 1) = 2^(i+1) := by
    calc
      2^i * (2^0 + 1) = 2^i * 2 := by norm_num
      _ = 2^(i+1) := (pow_succ 2 i).symm
  unfold X
  rw [h1]
  have hpos : 0 < 2^j * (2^b * (2^(i+1) - 1) + 1) := by positivity
  omega

/-- Explicit binary shape of `X` on the `a = 0` branch. -/
theorem X_zero_form (i b j : Nat) :
    X 0 i b j = 2^(b+i+j+1) - 2^(b+j) + 2^j - 1 := by
  have h := X_zero_add_one i b j
  have h2 : 2^j * (2^b * (2^(i+1) - 1) + 1)
      = 2^(b+i+j+1) - 2^(b+j) + 2^j := by
    have hsub : 2^b * (2^(i+1) - 1) = 2^(b+i+1) - 2^b := by
      rw [Nat.mul_sub_left_distrib, ← pow_add]
      congr 1
      omega
    rw [hsub, Nat.add_comm, Nat.mul_add, mul_one]
    have hA : 2^j * (2^(b+i+1) - 2^b) = 2^(b+i+j+1) - 2^(b+j) := by
      rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add]
      congr 2 <;> omega
    rw [hA, Nat.add_comm]
  rw [h2] at h
  have hle : 2^(b+j) ≤ 2^(b+i+j+1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)
  have hpos : 1 ≤ 2^(b+i+j+1) - 2^(b+j) + 2^j := by
    have h2j : 1 ≤ 2^j := Nat.one_le_two_pow
    omega
  omega

/-- Reduction of `X 0 i b j` in `ZMod r`. -/
theorem X_zero_cast (r i b j : Nat) :
    ((X 0 i b j : Nat) : ZMod r) =
      (2 : ZMod r)^(b+i+j+1) - (2 : ZMod r)^(b+j)
        + (2 : ZMod r)^j - 1 := by
  have h := congrArg (fun n : Nat => (n : ZMod r)) (X_zero_add_one i b j)
  push_cast at h
  have hsub : ((2^(i+1) - 1 : Nat) : ZMod r)
      = (2 : ZMod r)^(i+1) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]
    norm_num
  rw [hsub] at h
  have hpow : (2:ZMod r)^j * ((2:ZMod r)^b * ((2:ZMod r)^(i+1) - 1) + 1)
      = (2 : ZMod r)^(b+i+j+1) - (2 : ZMod r)^(b+j)
          + (2 : ZMod r)^j := by
    have e1 : b+i+j+1 = j + (b + (i+1)) := by omega
    have e2 : b+j = j+b := by omega
    rw [e1, pow_add, pow_add, e2, pow_add]
    ring
  rw [hpow] at h
  linear_combination h

/-- Strict power-of-two window: `2^(b+i+j) < X 0 i b j < 2^(b+i+j+1)`. -/
theorem X_zero_bounds (i b j : Nat) (hi : 0 < i) (hb : 0 < b) (hj : 0 < j) :
    2^(b+i+j) < X 0 i b j ∧ X 0 i b j < 2^(b+i+j+1) := by
  have hX := X_zero_form i b j
  have h2A : 2^(b+i+j+1) = 2 * 2^(b+i+j) := by
    rw [pow_succ]
    ring
  have hBlt : 2^(b+j) < 2^(b+i+j) :=
    Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega)
  have hBleA : 2^(b+j) ≤ 2^(b+i+j+1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)
  constructor
  · have hBleS : 2^(b+j) ≤ 2^(b+i+j) := le_of_lt hBlt
    have hEq : 2^(b+i+j+1) - 2^(b+j)
        = 2^(b+i+j) + (2^(b+i+j) - 2^(b+j)) := by
      rw [h2A]
      have h2 : 2 * 2^(b+i+j) = 2^(b+i+j) + 2^(b+i+j) := by ring
      rw [h2, Nat.add_sub_assoc hBleS]
    have hdiff : 1 ≤ 2^(b+i+j) - 2^(b+j) := by omega
    have hA_sub : 2^(b+i+j) < 2^(b+i+j+1) - 2^(b+j) := by
      rw [hEq]
      omega
    have hpowj : 2 ≤ 2^j := by
      have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
      simpa using h
    omega
  · have hb1 : 2 ≤ 2^b := by
      have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
      simpa using h
    have hposj : 0 < 2^j := Nat.two_pow_pos j
    have hmul : 2 * 2^j ≤ 2^b * 2^j :=
      Nat.mul_le_mul_right (2^j) hb1
    have hC : 2^j - 1 < 2^(b+j) := by
      rw [pow_add]
      omega
    have hBpos : 1 ≤ 2^(b+j) := by
      have := Nat.two_pow_pos (b+j)
      omega
    omega

/-- Parity family 1: `i` even, `b` even, `j` odd gives `3 ∣ X 0 i b j`. -/
theorem three_dvd_X_zero_of_even_even_odd (i b j : Nat)
    (hi : Even i) (hb : Even b) (hj : Odd j) :
    3 ∣ X 0 i b j := by
  rw [← ZMod.natCast_eq_zero_iff]
  rw [X_zero_cast]
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]
  have he1 : Even (b+i+j+1) := by
    rcases hi with ⟨x,hx⟩
    rcases hb with ⟨y,hy⟩
    rcases hj with ⟨z,hz⟩
    exact ⟨x+y+z+1, by omega⟩
  have ho2 : Odd (b+j) := by
    rcases hb with ⟨y,hy⟩
    rcases hj with ⟨z,hz⟩
    exact ⟨y+z, by omega⟩
  rw [Even.neg_one_pow he1, Odd.neg_one_pow ho2, Odd.neg_one_pow hj]
  ring

/-- Parity family 2: `i` odd and `j` even gives `3 ∣ X 0 i b j`, either parity of `b`. -/
theorem three_dvd_X_zero_of_odd_even (i b j : Nat)
    (hi : Odd i) (hj : Even j) :
    3 ∣ X 0 i b j := by
  rw [← ZMod.natCast_eq_zero_iff]
  rw [X_zero_cast]
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]
  rcases hi with ⟨x,hx⟩
  rcases hj with ⟨z,hz⟩
  have hej : Even j := ⟨z,hz⟩
  by_cases hb : Even b
  · rcases hb with ⟨y,hy⟩
    have he1 : Even (b+i+j+1) := ⟨y+x+z+1, by omega⟩
    have he2 : Even (b+j) := ⟨y+z, by omega⟩
    rw [Even.neg_one_pow he1, Even.neg_one_pow he2, Even.neg_one_pow hej]
    ring
  · have hbo : Odd b := Nat.even_or_odd b |>.resolve_left hb
    rcases hbo with ⟨y,hy⟩
    have ho1 : Odd (b+i+j+1) := ⟨y+x+z+1, by omega⟩
    have ho2 : Odd (b+j) := ⟨y+z, by omega⟩
    rw [Odd.neg_one_pow ho1, Odd.neg_one_pow ho2, Even.neg_one_pow hej]
    ring

/-- Prime-divisor obstruction: a prime `r ∣ X` distinct from both `nth Prime`
factors rules out `L = X`. -/
theorem no_eq_of_prime_dvd_X_ne (i b j r : Nat) (hr : Nat.Prime r)
    (hrq : r ≠ Nat.nth Nat.Prime j)
    (hrp : r ≠ Nat.nth Nat.Prime (i+j))
    (hdvd : r ∣ X 0 i b j) :
    L 0 i b j ≠ X 0 i b j := by
  intro heq
  have hL : L 0 i b j = Nat.nth Nat.Prime (i+j) * Nat.nth Nat.Prime j ^ b := by
    unfold L
    rw [pow_one]
  have hdL : r ∣ L 0 i b j := by
    rw [heq]
    exact hdvd
  rw [hL] at hdL
  have hp : Nat.Prime (Nat.nth Nat.Prime (i+j)) := Nat.prime_nth_prime _
  have hq : Nat.Prime (Nat.nth Nat.Prime j) := Nat.prime_nth_prime _
  rcases (Nat.Prime.dvd_mul hr).mp hdL with hdivp | hdivq
  · have heqpr : Nat.nth Nat.Prime (i+j) = r :=
      (Nat.Prime.dvd_iff_eq hp hr.ne_one).mp hdivp
    exact hrp heqpr.symm
  · have hdivq' : r ∣ Nat.nth Nat.Prime j :=
      Nat.Prime.dvd_of_dvd_pow hr hdivq
    have heqpr : Nat.nth Nat.Prime j = r :=
      (Nat.Prime.dvd_iff_eq hq hr.ne_one).mp hdivq'
    exact hrq heqpr.symm

/-- Prime divisor below both `nth Prime` factors rules out equality. -/
theorem no_eq_of_prime_dvd_X_of_lt (i b j r : Nat) (hr : Nat.Prime r)
    (hrq : r < Nat.nth Nat.Prime j)
    (hrp : r < Nat.nth Nat.Prime (i+j))
    (hdvd : r ∣ X 0 i b j) :
    L 0 i b j ≠ X 0 i b j :=
  no_eq_of_prime_dvd_X_ne i b j r hr (Nat.ne_of_lt hrq) (Nat.ne_of_lt hrp) hdvd

/-- Small-prime criterion: any prime `r ≤ j+1` dividing `X` rules out equality. -/
theorem small_prime_no_eq (i b j r : Nat) (hr : Nat.Prime r)
    (hrj : r ≤ j + 1) (hdvd : r ∣ X 0 i b j) :
    L 0 i b j ≠ X 0 i b j := by
  have hq : r < Nat.nth Nat.Prime j := by
    have h := Nat.add_two_le_nth_prime j
    omega
  have hp : r < Nat.nth Nat.Prime (i+j) := by
    have h := Nat.add_two_le_nth_prime (i+j)
    omega
  exact no_eq_of_prime_dvd_X_of_lt i b j r hr hq hp hdvd

/-- Mod-3 exclusion on `(Even i, Even b, Odd j)`. -/
theorem a_zero_mod3_no_eq_even_even_odd (i b j : Nat) (hj : 2 ≤ j)
    (hi : Even i) (hb : Even b) (hoj : Odd j) :
    L 0 i b j ≠ X 0 i b j :=
  small_prime_no_eq i b j 3 (by decide) (by omega)
    (three_dvd_X_zero_of_even_even_odd i b j hi hb hoj)

/-- Mod-3 exclusion on `(Odd i, Even j)`, either parity of `b`. -/
theorem a_zero_mod3_no_eq_odd_even (i b j : Nat) (hj : 2 ≤ j)
    (hi : Odd i) (hej : Even j) :
    L 0 i b j ≠ X 0 i b j :=
  small_prime_no_eq i b j 3 (by decide) (by omega)
    (three_dvd_X_zero_of_odd_even i b j hi hej)

/-- The five parity classes not excluded by mod 3. -/
private def IsResidualParity (i b j : Nat) : Prop :=
  (Even i ∧ Even b ∧ Even j) ∨
  (Even i ∧ Odd b ∧ Even j) ∨
  (Even i ∧ Odd b ∧ Odd j) ∨
  (Odd i ∧ Even b ∧ Odd j) ∨
  (Odd i ∧ Odd b ∧ Odd j)

/-- On the `a = 0` branch, equality forces the parity triple into one of the
five residual classes. -/
theorem a_zero_eq_imp_residual (i b j : Nat) (hj2 : 2 ≤ j)
    (heq : L 0 i b j = X 0 i b j) :
    IsResidualParity i b j := by
  rcases Nat.even_or_odd i with hi | hi <;>
  rcases Nat.even_or_odd b with hb | hb <;>
  rcases Nat.even_or_odd j with hj | hj
  · exact Or.inl ⟨hi, hb, hj⟩
  · exact absurd heq (a_zero_mod3_no_eq_even_even_odd i b j hj2 hi hb hj)
  · exact Or.inr (Or.inl ⟨hi, hb, hj⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hi, hb, hj⟩))
  · exact absurd heq (a_zero_mod3_no_eq_odd_even i b j hj2 hi hj)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hb, hj⟩)))
  · exact absurd heq (a_zero_mod3_no_eq_odd_even i b j hj2 hi hj)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, hb, hj⟩)))

/-- Equality on the `a = 0` branch implies both prime factors divide `X`. -/
theorem a_zero_eq_dvd (i b j : Nat)
    (heq : L 0 i b j = X 0 i b j) :
    Nat.nth Nat.Prime j ^ b ∣ X 0 i b j ∧ Nat.nth Nat.Prime (i+j) ∣ X 0 i b j := by
  have hL : L 0 i b j = Nat.nth Nat.Prime (i+j) * Nat.nth Nat.Prime j ^ b := by
    unfold L
    rw [pow_one]
  constructor
  · rw [← heq, hL]
    exact ⟨Nat.nth Nat.Prime (i+j), by ring⟩
  · rw [← heq, hL]
    exact ⟨Nat.nth Nat.Prime j ^ b, by ring⟩

/-- Equality on the `a = 0` branch implies the H6 upper bound (so H6 is
redundant once equality is assumed). -/
theorem a_zero_eq_implies_h6 (i b j : Nat) (hi : 0 < i) (hb : 0 < b) (hj : 0 < j)
    (heq : L 0 i b j = X 0 i b j) :
    ¬ 2^(b+i+j+1) ≤ (i+j+2) * (j+2)^b := by
  have hPs : i + j + 2 ≤ Nat.nth Nat.Prime (i+j) :=
    Nat.add_two_le_nth_prime (i+j)
  have hPj : j + 2 ≤ Nat.nth Nat.Prime j :=
    Nat.add_two_le_nth_prime j
  have hpow : (j+2)^b ≤ (Nat.nth Nat.Prime j)^b :=
    Nat.pow_le_pow_left hPj b
  have hprod : (i+j+2) * (j+2)^b ≤ L 0 i b j := by
    unfold L
    rw [pow_one]
    exact Nat.mul_le_mul hPs hpow
  have hXlt : X 0 i b j < 2^(b+i+j+1) :=
    (X_zero_bounds i b j hi hb hj).2
  have hlt : (i+j+2) * (j+2)^b < 2^(b+i+j+1) :=
    lt_of_le_of_lt (hprod.trans_eq heq) hXlt
  exact Nat.not_le.mpr hlt

/-! ## Extended prime bounds and divisor criteria (w14) -/

private noncomputable abbrev P (n : Nat) : Nat := Nat.nth Nat.Prime n

private lemma P_primeW (n : Nat) : (P n).Prime := Nat.prime_nth_prime n

private lemma P_strictMonoW : StrictMono P :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma P_zeroW : P 0 = 2 := Nat.nth_prime_zero_eq_two

private lemma P_oneW : P 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  have hp : Nat.Prime 3 := by norm_num
  rw [← hc]
  exact Nat.nth_count hp

private lemma P_next_leW (n : Nat) : P (n+1) ≤ 2 * P n := by
  obtain ⟨q, hqprime, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (P n) (P_primeW n).ne_zero
  have he : P (Nat.count Nat.Prime q) = q := Nat.nth_count hqprime
  have hindex : n < Nat.count Nat.Prime q :=
    P_strictMonoW.lt_iff_lt.mp (by rw [he]; exact hlt)
  exact (P_strictMonoW.monotone hindex).trans (by rw [he]; exact hle)

/-- Linear lower bound for the `n`-th prime: `2n+1 ≤ P n`. -/
theorem P_ge_two (n : Nat) : 2*n + 1 ≤ P n := by
  induction n with
  | zero => simp [P_zeroW]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num [P_zeroW, P_oneW]
    · have hne2 : P k ≠ 2 := by
        intro h2
        have h0 : P k = P 0 := by rw [P_zeroW, h2]
        have : k = 0 := P_strictMonoW.injective h0
        omega
      have hne2' : P (k+1) ≠ 2 := by
        intro h2
        have h0 : P (k+1) = P 0 := by rw [P_zeroW, h2]
        have : k+1 = 0 := P_strictMonoW.injective h0
        omega
      have hodd : Odd (P k) := (P_primeW k).odd_of_ne_two hne2
      have hodd' : Odd (P (k+1)) := (P_primeW (k+1)).odd_of_ne_two hne2'
      have hlt : P k < P (k+1) := P_strictMonoW (Nat.lt_succ_self k)
      obtain ⟨d, hd⟩ := hodd
      obtain ⟨e, he⟩ := hodd'
      have hde : d < e := by omega
      have hstep : P k + 2 ≤ P (k+1) := by omega
      calc 2*(k+1) + 1 = (2*k + 1) + 2 := by ring
        _ ≤ P k + 2 := Nat.add_le_add_right ih 2
        _ ≤ P (k+1) := hstep

/-- Extended small-prime criterion: any prime `r ≤ 2j` dividing `X` rules out
`L = X` in the `a = 0` branch (since `r < P j ≤ P (i+j)`). -/
theorem small_prime_no_eq_double (i b j r : Nat) (hr : Nat.Prime r)
    (hrj : r ≤ 2*j) (hdvd : r ∣ X 0 i b j) :
    L 0 i b j ≠ X 0 i b j := by
  have hq : r < Nat.nth Nat.Prime j := by
    change r < P j
    have h := P_ge_two j
    omega
  have hp : r < Nat.nth Nat.Prime (i+j) := by
    change r < P (i+j)
    have h := P_ge_two (i+j)
    omega
  exact no_eq_of_prime_dvd_X_of_lt i b j r hr hq hp hdvd

/-- Exact 2-adic valuation of `X+1` on the `a = 0` branch: `v₂(X+1) = j`. -/
theorem X_zero_v2_eq (i b j : Nat) (hb : 0 < b) :
    2^j ∣ X 0 i b j + 1 ∧ ¬ 2^(j+1) ∣ X 0 i b j + 1 := by
  have hX : X 0 i b j + 1 = 2^j * (2^b * (2^(i+1) - 1) + 1) :=
    X_zero_add_one i b j
  constructor
  · rw [hX]
    exact dvd_mul_right (2^j) _
  · intro hdvd
    set M := 2^b * (2^(i+1) - 1) + 1 with hMdef
    have hodd : Odd M := by
      obtain ⟨k, hk⟩ : ∃ k, 2^b = 2 * k := by
        refine ⟨2^(b-1), ?_⟩
        rw [show b = 1 + (b - 1) by omega, pow_add]
        norm_num
      refine ⟨k * (2^(i+1) - 1), ?_⟩
      dsimp [M]
      rw [hk]
      ring
    have hdvd' : 2^j * 2 ∣ 2^j * M := by
      rw [pow_succ, hX] at hdvd
      exact hdvd
    have h2M : 2 ∣ M := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos j) hdvd'
    rcases hodd with ⟨k, hk⟩
    rcases h2M with ⟨m, hm⟩
    omega

/-- Equality on the `a = 0` branch forces `3 ∣ X` when `j = 1` (since `P 1 = 3`). -/
theorem a_zero_eq_three_dvd_j_one (i b : Nat) (hb : 0 < b)
    (heq : L 0 i b 1 = X 0 i b 1) : 3 ∣ X 0 i b 1 := by
  have h := (a_zero_eq_dvd i b 1 heq).1
  have hP : Nat.nth Nat.Prime 1 = 3 := by
    have hc : Nat.count Nat.Prime 3 = 1 := by decide
    have hp : Nat.Prime 3 := by norm_num
    rw [← hc]
    exact Nat.nth_count hp
  rw [hP] at h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have h3 : 3 ∣ 3^b := by
    rw [hk, pow_succ]
    exact ⟨3^k, by ring⟩
  exact dvd_trans h3 h

/-- On the `j = 1` branch, the three residual parity classes have `3 ∤ X`,
hence cannot satisfy equality. -/
theorem three_not_dvd_X_zero_j_one_residual (i b : Nat)
    (hres : IsResidualParity i b 1) : ¬ 3 ∣ X 0 i b 1 := by
  intro hdiv
  have h0 : ((X 0 i b 1 : Nat) : ZMod 3) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact hdiv
  rw [X_zero_cast] at h0
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2] at h0
  rcases hres with ⟨hi,hb,hj⟩ | ⟨hi,hb,hj⟩ | ⟨hi,hb,hj⟩ |
    ⟨hi,hb,hj⟩ | ⟨hi,hb,hj⟩
  · exact absurd hj (by decide : ¬ Even 1)
  · exact absurd hj (by decide : ¬ Even 1)
  · rcases hi with ⟨x,hx⟩
    rcases hb with ⟨y,hy⟩
    have ho1 : Odd (b + i + 1 + 1) := ⟨x+y+1, by rw [hx,hy]; ring⟩
    have he2 : Even (b + 1) := ⟨y+1, by rw [hy]; ring⟩
    rw [Odd.neg_one_pow ho1, Even.neg_one_pow he2, Odd.neg_one_pow hj] at h0
    norm_num at h0
    exact absurd h0 (by decide)
  · rcases hi with ⟨x,hx⟩
    rcases hb with ⟨y,hy⟩
    have ho1 : Odd (b + i + 1 + 1) := ⟨x+y+1, by rw [hx,hy]; ring⟩
    have ho2 : Odd (b + 1) := ⟨y, by rw [hy]; ring⟩
    have ho3 : Odd (1 : Nat) := ⟨0, by norm_num⟩
    rw [Odd.neg_one_pow ho1, Odd.neg_one_pow ho2, Odd.neg_one_pow ho3] at h0
    norm_num at h0
    exact absurd h0 (by decide)
  · rcases hi with ⟨x,hx⟩
    rcases hb with ⟨y,hy⟩
    have he1 : Even (b + i + 1 + 1) := ⟨x+y+2, by rw [hx,hy]; ring⟩
    have he2 : Even (b + 1) := ⟨y+1, by rw [hy]; ring⟩
    rw [Even.neg_one_pow he1, Even.neg_one_pow he2, Odd.neg_one_pow hj] at h0
    norm_num at h0
    exact absurd h0 (by decide)

/-- Residual `a = 0` equality at `j = 1` is impossible. -/
theorem a_zero_residual_j_one_no_eq (i b : Nat) (hb : 0 < b)
    (hres : IsResidualParity i b 1) : L 0 i b 1 ≠ X 0 i b 1 := by
  intro heq
  exact three_not_dvd_X_zero_j_one_residual i b hres
    (a_zero_eq_three_dvd_j_one i b hb heq)

/-- Equality on the `a = 0` branch also gives the strengthened size lower bound
`(2(i+j)+1)(2j+1)^b < 2^(b+i+j+1)`, strictly stronger than H6. -/
theorem a_zero_eq_size_lower (i b j : Nat) (hi : 0 < i) (hb : 0 < b)
    (hj : 0 < j) (heq : L 0 i b j = X 0 i b j) :
    (2*(i+j)+1) * (2*j+1)^b < 2^(b+i+j+1) := by
  have hPs : 2*(i+j)+1 ≤ Nat.nth Nat.Prime (i+j) := P_ge_two (i+j)
  have hPj : 2*j+1 ≤ Nat.nth Nat.Prime j := P_ge_two j
  have hpow : (2*j+1)^b ≤ (Nat.nth Nat.Prime j)^b :=
    Nat.pow_le_pow_left hPj b
  have hprod : (2*(i+j)+1) * (2*j+1)^b ≤ L 0 i b j := by
    unfold L
    rw [pow_one]
    exact Nat.mul_le_mul hPs hpow
  have hXlt : X 0 i b j < 2^(b+i+j+1) :=
    (X_zero_bounds i b j hi hb hj).2
  rw [heq] at hprod
  exact lt_of_le_of_lt hprod hXlt

/-- Partial form of `a_zero_case`: all non-residual parity classes are excluded
under the `a = 0` hypotheses. -/
theorem a_zero_case_of_not_residual (a i b j : Nat) (hi : 0 < i) (hb : 0 < b)
    (hj : 0 < j) (hs : 14 ≤ i+j) (hab : 2 ≤ a+b) (h4 : a+b+1 < 2*(i+j))
    (h5 : ¬ a*(i+j-2) + 2*b*j < i+j)
    (h6 : ¬ 2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b)
    (ha : a = 0) (hj2 : 2 ≤ j) (hnot : ¬ IsResidualParity i b j) :
    L a i b j ≠ X a i b j := by
  subst ha
  intro heq
  exact hnot (a_zero_eq_imp_residual i b j hj2 heq)

end AuxW14

/-! ## Copied proved helper development (w9) -/

namespace AuxW9


/-- The candidate odd fixed point `X` in the two-prime shape. -/
private def X (a i b j : Nat) : Nat :=
  2^j * (2^b * (2^i * (2^a+1) - 1) + 1) - 1

/-- The left-hand side prime product `L`. -/
private noncomputable def L (a i b j : Nat) : Nat :=
  Nat.nth Nat.Prime (i+j)^(a+1) * Nat.nth Nat.Prime j^b

private noncomputable abbrev P (n : Nat) : Nat := Nat.nth Nat.Prime n

private lemma P_prime (n : Nat) : (P n).Prime := Nat.prime_nth_prime n

private lemma P_strictMono : StrictMono P :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma P_zero : P 0 = 2 := Nat.nth_prime_zero_eq_two

private lemma P_one : P 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  have hp : Nat.Prime 3 := by norm_num
  rw [← hc]
  exact Nat.nth_count hp

private lemma P_two : P 2 = 5 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  have hp : Nat.Prime 5 := by norm_num
  rw [← hc]
  exact Nat.nth_count hp

private lemma P_odd_of_pos {n : Nat} (hn : 0 < n) : Odd (P n) := by
  have hp := P_prime n
  have hne : P n ≠ 2 := by
    intro h2
    have h0 : P n = P 0 := by rw [P_zero, h2]
    have : n = 0 := P_strictMono.injective h0
    omega
  exact hp.odd_of_ne_two hne

/-! ## 2-adic shape of `X` -/

private lemma X_add_one (a i b j : Nat) :
    X a i b j + 1 = 2^j * (2^b * (2^i * (2^a + 1) - 1) + 1) := by
  unfold X
  refine Nat.sub_add_cancel ?_
  exact Nat.mul_pos (Nat.two_pow_pos j) (Nat.succ_pos _)

private lemma X_factor_odd (a i b j : Nat) (hb : 0 < b) :
    Odd (2^b * (2^i * (2^a + 1) - 1) + 1) := by
  refine ⟨2^(b-1) * (2^i * (2^a + 1) - 1), ?_⟩
  have hb' : 2^b = 2 * 2^(b-1) := by
    calc 2^b = 2^((b-1)+1) := by congr 1; omega
      _ = 2^(b-1) * 2 := pow_succ 2 (b-1)
      _ = 2 * 2^(b-1) := Nat.mul_comm _ _
  rw [hb']
  ring

private lemma X_eq_factor (a i b j : Nat) (hb : 0 < b) :
    ∃ t : Nat, X a i b j = 2^(j+1) * t + (2^j - 1) := by
  obtain ⟨t, ht⟩ := X_factor_odd a i b j hb
  refine ⟨t, ?_⟩
  have hx := X_add_one a i b j
  have hpow : 2^j * (2*t + 1) = 2^(j+1) * t + 2^j := by
    rw [pow_succ]
    ring
  have h1 : X a i b j + 1 = 2^(j+1) * t + 2^j := by
    rw [hx, ht, hpow]
  have hle : 1 ≤ 2^j := Nat.one_le_two_pow
  omega

/-- Exact congruence of `X` modulo `2^(j+1)`. -/
theorem X_mod_two_pow_succ (a i b j : Nat) (hb : 0 < b) :
    X a i b j ≡ 2^j - 1 [MOD 2^(j+1)] := by
  obtain ⟨t, ht⟩ := X_eq_factor a i b j hb
  rw [ht]
  have hzero : 2^(j+1) * t ≡ 0 [MOD 2^(j+1)] := by
    rw [Nat.modEq_zero_iff_dvd]
    exact ⟨t, rfl⟩
  have h := Nat.ModEq.add_left (2^j - 1) hzero
  simpa [Nat.add_comm] using h

/-- For `j ≥ 2`, `X ≡ 3 mod 4` (independent of `b`). -/
theorem X_mod_four_ge_two (a i b j : Nat) (hj : 2 ≤ j) :
    X a i b j ≡ 3 [MOD 4] := by
  have hfac := X_add_one a i b j
  have hdvd : 4 ∣ 2^j := by
    refine ⟨2^(j-2), ?_⟩
    calc 2^j = 2^((j-2)+2) := by congr 1; omega
      _ = 2^(j-2) * 2^2 := pow_add _ _ _
      _ = 4 * 2^(j-2) := by norm_num; ring
  have hdiv : 4 ∣ X a i b j + 1 := by
    rw [hfac]
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q * (2^b * (2^i * (2^a + 1) - 1) + 1), ?_⟩
    rw [hq]
    ring
  have hzero : X a i b j + 1 ≡ 0 [MOD 4] :=
    Nat.modEq_zero_iff_dvd.mpr hdiv
  have h4 : (3 + 1 : Nat) ≡ 0 [MOD 4] := by
    change (4 : Nat) % 4 = 0 % 4
    norm_num
  have h31 : X a i b j + 1 ≡ 3 + 1 [MOD 4] := hzero.trans h4.symm
  exact Nat.ModEq.add_right_cancel' 1 h31

/-- For `j ≥ 2` and `b > 0`, `X ≡ 2^j - 1 mod 8`. -/
theorem X_mod_eight_ge_two (a i b j : Nat) (hb : 0 < b) (hj : 2 ≤ j) :
    X a i b j ≡ 2^j - 1 [MOD 8] := by
  obtain ⟨t, ht⟩ := X_eq_factor a i b j hb
  rw [ht]
  obtain ⟨q, hq⟩ : ∃ q : Nat, 2^(j+1) = 8 * q := by
    refine ⟨2^(j+1-3), ?_⟩
    calc 2^(j+1) = 2^(3 + (j+1-3)) := by congr 1; omega
      _ = 2^3 * 2^(j+1-3) := pow_add _ _ _
      _ = 8 * 2^(j+1-3) := by norm_num
  have hzero : 2^(j+1) * t ≡ 0 [MOD 8] := by
    rw [Nat.modEq_zero_iff_dvd]
    rw [hq]
    exact ⟨q * t, by ring⟩
  have h := Nat.ModEq.add_left (2^j - 1) hzero
  simpa [Nat.add_comm] using h

/-- For `b > 0` and `j = 2`, `X ≡ 3 mod 8`. -/
theorem X_mod_eight_j_two (a i b j : Nat) (hb : 0 < b) (hj : j = 2) :
    X a i b j ≡ 3 [MOD 8] := by
  subst hj
  have h := X_mod_eight_ge_two a i b 2 hb (le_refl 2)
  simpa using h

/-- For `b > 0` and `j ≥ 3`, `X ≡ 7 mod 8`. -/
theorem X_mod_eight_ge_three (a i b j : Nat) (hb : 0 < b) (hj : 3 ≤ j) :
    X a i b j ≡ 7 [MOD 8] := by
  obtain ⟨t, ht⟩ := X_factor_odd a i b j hb
  have hx := X_add_one a i b j
  have hpow : 2^j = 8 * 2^(j-3) := by
    calc 2^j = 2^(3 + (j-3)) := by congr 1; omega
      _ = 2^3 * 2^(j-3) := pow_add _ _ _
      _ = 8 * 2^(j-3) := by norm_num
  have hdvd : 8 ∣ X a i b j + 1 := by
    rw [hx, ht, hpow]
    exact ⟨2^(j-3) * (2*t + 1), by ring⟩
  have hzero : X a i b j + 1 ≡ 0 [MOD 8] :=
    Nat.modEq_zero_iff_dvd.mpr hdvd
  have h8 : (7 + 1 : Nat) ≡ 0 [MOD 8] := by
    change (8 : Nat) % 8 = 0 % 8
    norm_num
  have h71 : X a i b j + 1 ≡ 7 + 1 [MOD 8] := hzero.trans h8.symm
  exact Nat.ModEq.add_right_cancel' 1 h71

/-! ## Modular facts for squares -/

/-- An odd square is `1 mod 8`. -/
theorem odd_square_mod_eight (y : Nat) (hy : Odd y) : y^2 ≡ 1 [MOD 8] := by
  obtain ⟨k, hk⟩ := hy
  subst hk
  rcases Nat.even_or_odd k with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hsq : (2*k + 1)^2 = 8 * (2*u^2 + u) + 1 := by
      rw [hu]; ring
    rw [hsq]
    have hzero : 8 * (2*u^2 + u) ≡ 0 [MOD 8] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact ⟨_, rfl⟩
    have h := Nat.ModEq.add_left 1 hzero
    simpa [Nat.add_comm] using h
  · have hsq : (2*k + 1)^2 = 8 * (2*u^2 + 3*u + 1) + 1 := by
      rw [hu]; ring
    rw [hsq]
    have hzero : 8 * (2*u^2 + 3*u + 1) ≡ 0 [MOD 8] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact ⟨_, rfl⟩
    have h := Nat.ModEq.add_left 1 hzero
    simpa [Nat.add_comm] using h

/-- Every square is `0` or `1 mod 4`. -/
theorem square_mod_four (x : Nat) : x^2 ≡ 0 [MOD 4] ∨ x^2 ≡ 1 [MOD 4] := by
  rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    rw [hk]
    have hsq : (k+k)^2 = 4*k^2 := by ring
    rw [hsq]
    exact Nat.modEq_zero_iff_dvd.mpr ⟨k^2, by ring⟩
  · right
    rw [hk]
    have hsq : (2*k+1)^2 = 4*(k^2+k) + 1 := by ring
    rw [hsq]
    have hzero : 4*(k^2+k) ≡ 0 [MOD 4] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact ⟨k^2+k, rfl⟩
    have h1 := Nat.ModEq.add hzero (Nat.ModEq.refl (n := 4) (1 : Nat))
    simpa using h1

/-! ## Parity decompositions of `L` -/

/-- `a` odd, `b` even: `L` is a perfect square. -/
theorem isSquare_L_of_odd_even (a i b j : Nat) (ha : Odd a) (hb : Even b) :
    IsSquare (L a i b j) := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨(P (i+j))^(r+1) * (P j)^t, ?_⟩
  change (P (i+j))^(a+1) * (P j)^b =
    (P (i+j))^(r+1) * (P j)^t * ((P (i+j))^(r+1) * (P j)^t)
  rw [hr, ht]
  have h1 : 2*r + 1 + 1 = (r+1) + (r+1) := by ring
  rw [h1, pow_add, pow_add, pow_add]
  ring

/-- `a` odd, `b` odd: `L = P j * y^2` with `y` odd. -/
theorem L_odd_odd_decomp (a i b j : Nat) (ha : Odd a) (hb : Odd b) (hj : 0 < j) :
    ∃ y : Nat, L a i b j = P j * y^2 ∧ Odd y := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨(P (i+j))^(r+1) * (P j)^t, ?_, ?_⟩
  · change (P (i+j))^(a+1) * (P j)^b =
      P j * ((P (i+j))^(r+1) * (P j)^t)^2
    rw [hr, ht]
    have hA : (P (i+j))^(2*r + 1 + 1) = ((P (i+j))^(r+1))^2 := by
      rw [show 2*r + 1 + 1 = (r+1)*2 by ring, pow_mul]
    have hB : (P j)^(2*t + 1) = ((P j)^t)^2 * P j := by
      rw [show 2*t + 1 = t*2 + 1 by ring, pow_add, pow_mul]
      ring
    rw [hA, hB]
    ring
  · have hs : 0 < i + j := by omega
    exact Odd.mul ((P_odd_of_pos hs).pow) ((P_odd_of_pos hj).pow)

/-- `a` even, `b` even: `L = P (i+j) * y^2` with `y` odd. -/
theorem L_even_even_decomp (a i b j : Nat) (ha : Even a) (hb : Even b) (hj : 0 < j) :
    ∃ y : Nat, L a i b j = P (i+j) * y^2 ∧ Odd y := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨(P (i+j))^r * (P j)^t, ?_, ?_⟩
  · change (P (i+j))^(a+1) * (P j)^b =
      P (i+j) * ((P (i+j))^r * (P j)^t)^2
    rw [hr, ht]
    have hA : (P (i+j))^(r + r + 1) = P (i+j) * ((P (i+j))^r)^2 := by
      rw [show r + r + 1 = r*2 + 1 by ring, pow_add, pow_mul]
      ring
    have hB : (P j)^(t + t) = ((P j)^t)^2 := by
      rw [show t + t = t*2 by ring, pow_mul]
    rw [hA, hB]
    ring
  · have hs : 0 < i + j := by omega
    exact Odd.mul ((P_odd_of_pos hs).pow) ((P_odd_of_pos hj).pow)

/-- `a` even, `b` odd: `L = P (i+j) * P j * y^2` with `y` odd. -/
theorem L_even_odd_decomp (a i b j : Nat) (ha : Even a) (hb : Odd b) (hj : 0 < j) :
    ∃ y : Nat, L a i b j = P (i+j) * P j * y^2 ∧ Odd y := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨(P (i+j))^r * (P j)^t, ?_, ?_⟩
  · change (P (i+j))^(a+1) * (P j)^b =
      P (i+j) * P j * ((P (i+j))^r * (P j)^t)^2
    rw [hr, ht]
    have hA : (P (i+j))^(r + r + 1) = P (i+j) * ((P (i+j))^r)^2 := by
      rw [show r + r + 1 = r*2 + 1 by ring, pow_add, pow_mul]
      ring
    have hB : (P j)^(2*t + 1) = P j * ((P j)^t)^2 := by
      rw [show 2*t + 1 = t*2 + 1 by ring, pow_add, pow_mul]
      ring
    rw [hA, hB]
    ring
  · have hs : 0 < i + j := by omega
    exact Odd.mul ((P_odd_of_pos hs).pow) ((P_odd_of_pos hj).pow)

/-- `a` odd, `b` odd: `L ≡ P j mod 8`. -/
theorem L_odd_odd_mod_eight (a i b j : Nat) (ha : Odd a) (hb : Odd b) (hj : 0 < j) :
    L a i b j ≡ P j [MOD 8] := by
  obtain ⟨y, hL, hyodd⟩ := L_odd_odd_decomp a i b j ha hb hj
  have hsq := odd_square_mod_eight y hyodd
  rw [hL]
  have h := Nat.ModEq.mul_left (P j) hsq
  simpa using h

/-- `a` even, `b` even: `L ≡ P (i+j) mod 8`. -/
theorem L_even_even_mod_eight (a i b j : Nat) (ha : Even a) (hb : Even b) (hj : 0 < j) :
    L a i b j ≡ P (i+j) [MOD 8] := by
  obtain ⟨y, hL, hyodd⟩ := L_even_even_decomp a i b j ha hb hj
  have hsq := odd_square_mod_eight y hyodd
  rw [hL]
  have h := Nat.ModEq.mul_left (P (i+j)) hsq
  simpa using h

/-- `a` even, `b` odd: `L ≡ P (i+j) * P j mod 8`. -/
theorem L_even_odd_mod_eight (a i b j : Nat) (ha : Even a) (hb : Odd b) (hj : 0 < j) :
    L a i b j ≡ P (i+j) * P j [MOD 8] := by
  obtain ⟨y, hL, hyodd⟩ := L_even_odd_decomp a i b j ha hb hj
  have hsq := odd_square_mod_eight y hyodd
  rw [hL]
  have h := Nat.ModEq.mul_left (P (i+j)) (Nat.ModEq.mul_left (P j) hsq)
  simpa [Nat.mul_assoc] using h

/-! ## Mod-4 / mod-8 exclusions from parity -/

/-- `a` odd, `b` even, `j ≥ 2`: `L` is a square while `X ≡ 3 mod 4`. -/
theorem ne_of_odd_a_even_b_j_ge_two (a i b j : Nat)
    (ha : Odd a) (hb : Even b) (hj : 2 ≤ j) :
    L a i b j ≠ X a i b j := by
  intro heq
  obtain ⟨x, hx⟩ := isSquare_L_of_odd_even a i b j ha hb
  have hXmod : X a i b j ≡ 3 [MOD 4] := X_mod_four_ge_two a i b j hj
  have hx2 : L a i b j = x^2 := by rw [pow_two]; exact hx
  have hx3 : x^2 ≡ 3 [MOD 4] := by
    rw [← hx2, heq]
    exact hXmod
  rcases square_mod_four x with h0 | h1
  · have h03 : (0 : Nat) ≡ 3 [MOD 4] := h0.symm.trans hx3
    change (0 : Nat) % 4 = 3 % 4 at h03
    norm_num at h03
  · have h13 : (1 : Nat) ≡ 3 [MOD 4] := h1.symm.trans hx3
    change (1 : Nat) % 4 = 3 % 4 at h13
    norm_num at h13

/-- `a` odd, `b` odd, `j = 2`: `L ≡ 5 mod 8` while `X ≡ 3 mod 8`. -/
theorem ne_of_odd_odd_j_two (a i b j : Nat) (hb : 0 < b)
    (ha : Odd a) (hbo : Odd b) (hj : j = 2) :
    L a i b j ≠ X a i b j := by
  intro heq
  have hL8 := L_odd_odd_mod_eight a i b j ha hbo (by omega)
  have hX8 := X_mod_eight_j_two a i b j hb hj
  have hPj : P j = 5 := by rw [hj]; exact P_two
  have hmod : (5 : Nat) ≡ 3 [MOD 8] := by
    calc (5 : Nat) = P j := hPj.symm
      _ ≡ L a i b j [MOD 8] := hL8.symm
      _ ≡ X a i b j [MOD 8] := by rw [heq]
      _ ≡ 3 [MOD 8] := hX8
  change (5 : Nat) % 8 = 3 % 8 at hmod
  norm_num at hmod

/-- Equality with `a` odd, `b` odd, `j ≥ 3` forces `P j ≡ 7 mod 8`. -/
theorem odd_odd_eq_imp_Pj_mod_eight (a i b j : Nat) (hb : 0 < b)
    (ha : Odd a) (hbo : Odd b) (hj : 3 ≤ j)
    (heq : L a i b j = X a i b j) : P j ≡ 7 [MOD 8] := by
  have hL8 := L_odd_odd_mod_eight a i b j ha hbo (by omega)
  have hX8 := X_mod_eight_ge_three a i b j hb hj
  calc P j ≡ L a i b j [MOD 8] := hL8.symm
    _ ≡ X a i b j [MOD 8] := by rw [heq]
    _ ≡ 7 [MOD 8] := hX8

/-- Equality with `a` even, `b` even, `j = 2` forces `P (i+j) ≡ 3 mod 8`. -/
theorem even_even_eq_imp_Ps_mod_eight_j_two (a i b j : Nat) (hb : 0 < b)
    (ha : Even a) (hbe : Even b) (hj : j = 2)
    (heq : L a i b j = X a i b j) : P (i+j) ≡ 3 [MOD 8] := by
  have hL8 := L_even_even_mod_eight a i b j ha hbe (by omega)
  have hX8 := X_mod_eight_j_two a i b j hb hj
  calc P (i+j) ≡ L a i b j [MOD 8] := hL8.symm
    _ ≡ X a i b j [MOD 8] := by rw [heq]
    _ ≡ 3 [MOD 8] := hX8

/-- Equality with `a` even, `b` even, `j ≥ 3` forces `P (i+j) ≡ 7 mod 8`. -/
theorem even_even_eq_imp_Ps_mod_eight_ge_three (a i b j : Nat) (hb : 0 < b)
    (ha : Even a) (hbe : Even b) (hj : 3 ≤ j)
    (heq : L a i b j = X a i b j) : P (i+j) ≡ 7 [MOD 8] := by
  have hL8 := L_even_even_mod_eight a i b j ha hbe (by omega)
  have hX8 := X_mod_eight_ge_three a i b j hb hj
  calc P (i+j) ≡ L a i b j [MOD 8] := hL8.symm
    _ ≡ X a i b j [MOD 8] := by rw [heq]
    _ ≡ 7 [MOD 8] := hX8

/-- Equality with `a` even, `b` odd, `j = 2` forces `P (i+j) * P j ≡ 3 mod 8`. -/
theorem even_odd_eq_imp_Ps_mul_Pj_mod_eight_j_two (a i b j : Nat) (hb : 0 < b)
    (ha : Even a) (hbo : Odd b) (hj : j = 2)
    (heq : L a i b j = X a i b j) : P (i+j) * P j ≡ 3 [MOD 8] := by
  have hL8 := L_even_odd_mod_eight a i b j ha hbo (by omega)
  have hX8 := X_mod_eight_j_two a i b j hb hj
  calc P (i+j) * P j ≡ L a i b j [MOD 8] := hL8.symm
    _ ≡ X a i b j [MOD 8] := by rw [heq]
    _ ≡ 3 [MOD 8] := hX8

private lemma eq_seven_of_five_mul_eq_three (x : Nat)
    (h : 5 * x ≡ 3 [MOD 8]) : x ≡ 7 [MOD 8] := by
  have h25 : 25 * x ≡ 15 [MOD 8] := by
    have := Nat.ModEq.mul_left 5 h
    have h25eq : 25 * x = 5 * (5 * x) := by ring
    rw [h25eq]
    simpa using this
  have h1 : (25 : Nat) ≡ 1 [MOD 8] := by decide
  have h2 : (15 : Nat) ≡ 7 [MOD 8] := by decide
  have hx : 25 * x ≡ x [MOD 8] := by
    have := Nat.ModEq.mul h1 (Nat.ModEq.refl (n := 8) x)
    simpa using this
  exact hx.symm.trans (h25.trans h2)

/-- Equality with `a` even, `b` odd, `j = 2` forces `P (i+j) ≡ 7 mod 8`. -/
theorem even_odd_eq_imp_Ps_mod_eight_j_two (a i b j : Nat) (hb : 0 < b)
    (ha : Even a) (hbo : Odd b) (hj : j = 2)
    (heq : L a i b j = X a i b j) : P (i+j) ≡ 7 [MOD 8] := by
  have h := even_odd_eq_imp_Ps_mul_Pj_mod_eight_j_two a i b j hb ha hbo hj heq
  have hPj : P j = 5 := by rw [hj]; exact P_two
  rw [hPj] at h
  have h' : 5 * P (i+j) ≡ 3 [MOD 8] := by
    rw [Nat.mul_comm]; exact h
  exact eq_seven_of_five_mul_eq_three (P (i+j)) h'

/-- Equality with `a` even, `b` odd, `j ≥ 3` forces `P (i+j) * P j ≡ 7 mod 8`. -/
theorem even_odd_eq_imp_Ps_mul_Pj_mod_eight_ge_three (a i b j : Nat) (hb : 0 < b)
    (ha : Even a) (hbo : Odd b) (hj : 3 ≤ j)
    (heq : L a i b j = X a i b j) : P (i+j) * P j ≡ 7 [MOD 8] := by
  have hL8 := L_even_odd_mod_eight a i b j ha hbo (by omega)
  have hX8 := X_mod_eight_ge_three a i b j hb hj
  calc P (i+j) * P j ≡ L a i b j [MOD 8] := hL8.symm
    _ ≡ X a i b j [MOD 8] := by rw [heq]
    _ ≡ 7 [MOD 8] := hX8

/-! ## General prime-divisor criterion -/

/-- Any prime divisor of `X` other than the two primes in `L` rules out equality. -/
theorem ne_of_prime_dvd_X_ne (a i b j r : Nat) (hr : r.Prime)
    (hrj : r ≠ P j) (hrs : r ≠ P (i+j)) (hdvd : r ∣ X a i b j) :
    L a i b j ≠ X a i b j := by
  intro heq
  have hdL : r ∣ L a i b j := by rw [heq]; exact hdvd
  unfold L at hdL
  rcases (hr.dvd_mul).mp hdL with h1 | h2
  · have hdiv : r ∣ Nat.nth Nat.Prime (i+j) := hr.dvd_of_dvd_pow h1
    have hpr : Nat.nth Nat.Prime (i+j) = r :=
      (Nat.Prime.dvd_iff_eq (Nat.prime_nth_prime _) hr.ne_one).mp hdiv
    exact hrs hpr.symm
  · have hdiv : r ∣ Nat.nth Nat.Prime j := hr.dvd_of_dvd_pow h2
    have hpr : Nat.nth Nat.Prime j = r :=
      (Nat.Prime.dvd_iff_eq (Nat.prime_nth_prime _) hr.ne_one).mp hdiv
    exact hrj hpr.symm

/-- Small-prime criterion: if a prime `r ≤ j+1` divides `X`, then `L ≠ X`. -/
theorem small_prime_no_eq_general (a i b j r : Nat) (hi : 0 < i) (hr : r.Prime)
    (hrj : r ≤ j + 1) (hdvd : r ∣ X a i b j) :
    L a i b j ≠ X a i b j := by
  have hq : r < P j := by
    have h : j + 2 ≤ P j := Nat.add_two_le_nth_prime j
    omega
  have hp : r < P (i+j) := by
    have h : i + j + 2 ≤ P (i+j) := Nat.add_two_le_nth_prime (i+j)
    omega
  exact ne_of_prime_dvd_X_ne a i b j r hr (Nat.ne_of_lt hq) (Nat.ne_of_lt hp) hdvd

/-- Equality forces both prime factors of `L` to divide `X` (when `b > 0`). -/
theorem P_dvd_X_of_eq (a i b j : Nat) (hb : 0 < b) (heq : L a i b j = X a i b j) :
    P (i+j) ∣ X a i b j ∧ P j ∣ X a i b j := by
  constructor
  · rw [← heq]
    unfold L
    refine ⟨Nat.nth Nat.Prime (i+j) ^ a * Nat.nth Nat.Prime j ^ b, ?_⟩
    rw [pow_succ]
    ring
  · rw [← heq]
    unfold L
    have hbpow : (Nat.nth Nat.Prime j) ^ b =
        Nat.nth Nat.Prime j * (Nat.nth Nat.Prime j) ^ (b-1) := by
      calc (Nat.nth Nat.Prime j) ^ b = (Nat.nth Nat.Prime j) ^ ((b-1)+1) := by
            congr 1; omega
        _ = (Nat.nth Nat.Prime j) ^ (b-1) * Nat.nth Nat.Prime j := pow_succ _ _
        _ = Nat.nth Nat.Prime j * (Nat.nth Nat.Prime j) ^ (b-1) := Nat.mul_comm _ _
    rw [hbpow]
    refine ⟨Nat.nth Nat.Prime (i+j) ^ (a+1) * (Nat.nth Nat.Prime j) ^ (b-1), ?_⟩
    ring

/-- For `j = 2`, equality forces `5 ∣ X`. -/
theorem five_dvd_X_of_eq_j_two (a i b j : Nat) (hb : 0 < b) (hj : j = 2)
    (heq : L a i b j = X a i b j) : 5 ∣ X a i b j := by
  rw [← heq]
  subst hj
  unfold L
  have hdvd : 5 ∣ (P 2)^b := by
    obtain ⟨k, hk⟩ : ∃ k : Nat, (P 2)^b = 5 * k := by
      rw [P_two]
      refine ⟨5^(b-1), ?_⟩
      calc (5 : Nat)^b = 5^((b-1)+1) := by congr 1; omega
        _ = 5^(b-1) * 5 := pow_succ 5 (b-1)
        _ = 5 * 5^(b-1) := Nat.mul_comm _ _
    exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(P (i+2))^(a+1) * k, ?_⟩
  rw [hk]
  ring

/-- Contrapositive of `five_dvd_X_of_eq_j_two`. -/
theorem ne_of_j_two_not_five_dvd (a i b j : Nat) (hb : 0 < b) (hj : j = 2)
    (h5 : ¬ 5 ∣ X a i b j) : L a i b j ≠ X a i b j := by
  intro heq
  exact h5 (five_dvd_X_of_eq_j_two a i b j hb hj heq)

/-! ## Mod-3 obstructions (parity only) -/

private lemma X_cast_three (a i b j : Nat) :
    ((X a i b j : Nat) : ZMod 3) =
      (2 : ZMod 3)^j * ((2 : ZMod 3)^b *
        ((2 : ZMod 3)^i * ((2 : ZMod 3)^a + 1) - 1) + 1) - 1 := by
  have hle : 1 ≤ 2^i * (2^a + 1) := by
    calc (1 : Nat) ≤ 2^i := Nat.one_le_two_pow
      _ = 2^i * 1 := (Nat.mul_one _).symm
      _ ≤ 2^i * (2^a + 1) := by
          exact Nat.mul_le_mul_left _ (by have := Nat.one_le_two_pow (n := a); omega)
  have hsub : ((2^i * (2^a + 1) - 1 : Nat) : ZMod 3)
      = (2 : ZMod 3)^i * ((2 : ZMod 3)^a + 1) - 1 := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hL : ((X a i b j + 1 : Nat) : ZMod 3) = (X a i b j : ZMod 3) + 1 := by
    push_cast
    ring
  have hR : ((2^j * (2^b * (2^i * (2^a + 1) - 1) + 1) : Nat) : ZMod 3)
      = (2 : ZMod 3)^j * ((2 : ZMod 3)^b *
        ((2 : ZMod 3)^i * ((2 : ZMod 3)^a + 1) - 1) + 1) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [hsub]
  have h := congrArg (fun n : Nat => (n : ZMod 3)) (X_add_one a i b j)
  rw [hL, hR] at h
  calc (X a i b j : ZMod 3) = ((X a i b j : ZMod 3) + 1) - 1 := by ring
    _ = _ := by rw [h]

/-- `a, i, b` even and `j` odd forces `3 | X`. -/
theorem three_dvd_X_of_even_even_even_odd (a i b j : Nat)
    (ha : Even a) (hi : Even i) (hb : Even b) (hj : Odd j) :
    3 ∣ X a i b j := by
  rw [← ZMod.natCast_eq_zero_iff]
  rw [X_cast_three]
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]
  rw [Even.neg_one_pow ha, Even.neg_one_pow hi, Even.neg_one_pow hb, Odd.neg_one_pow hj]
  change (3 : ZMod 3) = 0
  exact ZMod.natCast_self 3

/-- `a` even, `i` odd, `j` even forces `3 | X` (any `b`). -/
theorem three_dvd_X_of_even_odd_even (a i b j : Nat)
    (ha : Even a) (hi : Odd i) (hj : Even j) :
    3 ∣ X a i b j := by
  rw [← ZMod.natCast_eq_zero_iff]
  rw [X_cast_three]
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]
  have hinner : ((-1 : ZMod 3)^i * ((-1 : ZMod 3)^a + 1) - 1) = 0 := by
    rw [Even.neg_one_pow ha, Odd.neg_one_pow hi]
    calc ((-1 : ZMod 3) * (1 + 1) - 1) = -(3 : ZMod 3) := by ring
      _ = 0 := by
          have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
          exact neg_eq_zero.mpr h3
  rw [hinner, Even.neg_one_pow hj]
  change (3 : ZMod 3) = 0
  exact ZMod.natCast_self 3

/-- `a, b, j` odd forces `3 | X` (any `i`). -/
theorem three_dvd_X_of_odd_odd_odd (a i b j : Nat)
    (ha : Odd a) (hb : Odd b) (hj : Odd j) :
    3 ∣ X a i b j := by
  rw [← ZMod.natCast_eq_zero_iff]
  rw [X_cast_three]
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]
  have hinner : ((-1 : ZMod 3)^i * ((-1 : ZMod 3)^a + 1) - 1) = -1 := by
    rw [Odd.neg_one_pow ha]
    norm_num
  rw [hinner, Odd.neg_one_pow hb, Odd.neg_one_pow hj]
  change (3 : ZMod 3) = 0
  exact ZMod.natCast_self 3

/-- Mod-3 exclusion for any `3 | X` when `j ≥ 2` and `i > 0`. -/
theorem mod3_no_eq_general (a i b j : Nat) (hi : 0 < i) (hj : 2 ≤ j)
    (h3 : 3 ∣ X a i b j) : L a i b j ≠ X a i b j :=
  small_prime_no_eq_general a i b j 3 hi (by norm_num) (by omega) h3

theorem ne_of_even_even_even_odd (a i b j : Nat) (hi : 0 < i) (hj : 2 ≤ j)
    (ha : Even a) (hie : Even i) (hb : Even b) (hjo : Odd j) :
    L a i b j ≠ X a i b j :=
  mod3_no_eq_general a i b j hi hj (three_dvd_X_of_even_even_even_odd a i b j ha hie hb hjo)

theorem ne_of_even_odd_even (a i b j : Nat) (hi : 0 < i) (hj : 2 ≤ j)
    (ha : Even a) (hio : Odd i) (hje : Even j) :
    L a i b j ≠ X a i b j :=
  mod3_no_eq_general a i b j hi hj (three_dvd_X_of_even_odd_even a i b j ha hio hje)

theorem ne_of_odd_odd_odd (a i b j : Nat) (hi : 0 < i) (hj : 2 ≤ j)
    (ha : Odd a) (hb : Odd b) (hjo : Odd j) :
    L a i b j ≠ X a i b j :=
  mod3_no_eq_general a i b j hi hj (three_dvd_X_of_odd_odd_odd a i b j ha hb hjo)

/-! ## `j = 2` eliminations -/

/-- `j = 2`, `a` odd, `b` even is impossible (mod 4). -/
theorem ne_of_j_two_odd_a_even_b (a i b j : Nat)
    (ha : Odd a) (hb : Even b) (hj : j = 2) :
    L a i b j ≠ X a i b j :=
  ne_of_odd_a_even_b_j_ge_two a i b j ha hb (by omega)

/-- `j = 2`, `a` odd, `b` odd is impossible (mod 8: `P 2 = 5`). -/
theorem ne_of_j_two_odd_a_odd_b (a i b j : Nat) (hb : 0 < b)
    (ha : Odd a) (hbo : Odd b) (hj : j = 2) :
    L a i b j ≠ X a i b j :=
  ne_of_odd_odd_j_two a i b j hb ha hbo hj

/-- `j = 2`, `a` even, `i` odd is impossible (mod 3). -/
theorem ne_of_j_two_even_a_odd_i (a i b j : Nat) (hi : 0 < i) (hb : 0 < b)
    (ha : Even a) (hio : Odd i) (hj : j = 2) :
    L a i b j ≠ X a i b j := by
  subst hj
  exact ne_of_even_odd_even a i b 2 hi (le_refl 2) ha hio ⟨1, by norm_num⟩

/-! ## Refined residual parity summaries -/

/-- In the `a` odd, `b` odd branch, equality forces `j` even and `≥ 4`,
and `P j ≡ 7 mod 8`. -/
theorem odd_odd_eq_imp (a i b j : Nat) (hi : 0 < i) (hb : 0 < b)
    (ha : Odd a) (hbo : Odd b) (hj : 2 ≤ j)
    (heq : L a i b j = X a i b j) :
    Even j ∧ 4 ≤ j ∧ P j ≡ 7 [MOD 8] := by
  have heven : Even j := by
    rcases Nat.even_or_odd j with h | h
    · exact h
    · exact absurd heq (ne_of_odd_odd_odd a i b j hi hj ha hbo h)
  have hne2 : j ≠ 2 := by
    intro h2
    exact ne_of_odd_odd_j_two a i b j hb ha hbo h2 heq
  have h4 : 4 ≤ j := by
    rcases heven with ⟨r, hr⟩
    omega
  exact ⟨heven, h4, odd_odd_eq_imp_Pj_mod_eight a i b j hb ha hbo (by omega) heq⟩

/-- In the `a` even, `b` even branch, equality forces `i + j` even and a
mod-8 restriction on `P (i+j)`. -/
theorem even_even_eq_imp (a i b j : Nat) (hi : 0 < i) (hb : 0 < b)
    (ha : Even a) (hbe : Even b) (hj : 2 ≤ j)
    (heq : L a i b j = X a i b j) :
    Even (i+j) ∧
      ((j = 2 ∧ P (i+j) ≡ 3 [MOD 8]) ∨
       (3 ≤ j ∧ P (i+j) ≡ 7 [MOD 8])) := by
  have hpar : Even (i+j) := by
    rcases Nat.even_or_odd j with hje | hjo
    · have hie : Even i := by
        rcases Nat.even_or_odd i with h | h
        · exact h
        · exact absurd heq (ne_of_even_odd_even a i b j hi hj ha h hje)
      obtain ⟨r, hr⟩ := hie
      obtain ⟨t, ht⟩ := hje
      refine ⟨r + t, ?_⟩
      omega
    · have hio : Odd i := by
        rcases Nat.even_or_odd i with hie | hio
        · exact absurd heq (ne_of_even_even_even_odd a i b j hi hj ha hie hbe hjo)
        · exact hio
      obtain ⟨r, hr⟩ := hio
      obtain ⟨t, ht⟩ := hjo
      refine ⟨r + t + 1, ?_⟩
      omega
  rcases Nat.eq_or_lt_of_le hj with h2 | h3
  · exact ⟨hpar, Or.inl ⟨h2.symm, even_even_eq_imp_Ps_mod_eight_j_two a i b j hb ha hbe h2.symm heq⟩⟩
  · exact ⟨hpar, Or.inr ⟨by omega,
      even_even_eq_imp_Ps_mod_eight_ge_three a i b j hb ha hbe (by omega) heq⟩⟩

/-- In the `a` even, `b` odd branch, equality forces: when `j` is even, `i`
is even; plus a mod-8 restriction. -/
theorem even_odd_eq_imp (a i b j : Nat) (hi : 0 < i) (hb : 0 < b)
    (ha : Even a) (hbo : Odd b) (hj : 2 ≤ j)
    (heq : L a i b j = X a i b j) :
    (Even j → Even i) ∧
      ((j = 2 ∧ P (i+j) ≡ 7 [MOD 8]) ∨
       (3 ≤ j ∧ P (i+j) * P j ≡ 7 [MOD 8])) := by
  constructor
  · intro hje
    rcases Nat.even_or_odd i with hie | hio
    · exact hie
    · exact absurd heq (ne_of_even_odd_even a i b j hi hj ha hio hje)
  · rcases Nat.eq_or_lt_of_le hj with h2 | h3
    · exact Or.inl ⟨h2.symm, even_odd_eq_imp_Ps_mod_eight_j_two a i b j hb ha hbo h2.symm heq⟩
    · exact Or.inr ⟨by omega,
        even_odd_eq_imp_Ps_mul_Pj_mod_eight_ge_three a i b j hb ha hbo (by omega) heq⟩

/-- Complete residual reduction of the `j = 2` branch. -/
theorem general_case_j_two_reduction (a i b j : Nat) (hi : 0 < i) (hb : 0 < b)
    (hj : j = 2) (heq : L a i b j = X a i b j) :
    Even a ∧ Even i ∧
      ((Even b ∧ P (i+j) ≡ 3 [MOD 8]) ∨
       (Odd b ∧ P (i+j) ≡ 7 [MOD 8])) := by
  have ha : Even a := by
    rcases Nat.even_or_odd a with h | h
    · exact h
    · rcases Nat.even_or_odd b with hbe | hbo
      · exact absurd heq (ne_of_j_two_odd_a_even_b a i b j h hbe hj)
      · exact absurd heq (ne_of_j_two_odd_a_odd_b a i b j hb h hbo hj)
  have hi_e : Even i := by
    rcases Nat.even_or_odd i with h | h
    · exact h
    · exact absurd heq (ne_of_j_two_even_a_odd_i a i b j hi hb ha h hj)
  refine ⟨ha, hi_e, ?_⟩
  rcases Nat.even_or_odd b with hbe | hbo
  · exact Or.inl ⟨hbe, even_even_eq_imp_Ps_mod_eight_j_two a i b j hb ha hbe hj heq⟩
  · exact Or.inr ⟨hbo, even_odd_eq_imp_Ps_mod_eight_j_two a i b j hb ha hbo hj heq⟩

end AuxW9

/-! ## Copied proved helper development (w12, through `B2RootObstruction`) -/

namespace AuxW12


/-- Target left-hand side. -/
private def X (a i b j : Nat) : Nat :=
  2^j * (2^b * (2^i * (2^a + 1) - 1) + 1) - 1

/-- Target right-hand side. -/
private noncomputable def L (a i b j : Nat) : Nat :=
  Nat.nth Nat.Prime (i + j)^(a + 1) * Nat.nth Nat.Prime j^b

private noncomputable abbrev P (n : Nat) : Nat := Nat.nth Nat.Prime n

private lemma P_prime (n : Nat) : (P n).Prime := Nat.prime_nth_prime n

private lemma P_strictMono : StrictMono P :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma P_zero : P 0 = 2 := Nat.nth_prime_zero_eq_two

private lemma P_one : P 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  have hp : Nat.Prime 3 := by norm_num
  rw [← hc]
  exact Nat.nth_count hp

/-- The prime counting lower bound coming from Chebyshev's lcm bound. -/
private lemma count_bound (t : Nat) :
    2^t ≤ t + 1 + t * Nat.primeCounting (2^t) := by
  have hpos : 0 < (2:Nat)^t := by positivity
  have hlcm : Nat.lcmUpto (2^t) ≤ (2^t)^Nat.primeCounting (2^t) := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting,
      ← Finset.prod_const]
    exact Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self p hpos.ne'
  have he : (2:Nat)^(2^t) ≤ 2^(t+1 + t*Nat.primeCounting (2^t)) := by
    rw [pow_add, pow_mul]
    exact (Chebyshev.two_pow_le_mul_lcmUpto _).trans <| Nat.mul_le_mul
      (by rw [pow_succ]; omega) hlcm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:Nat))).mp he

private lemma two_mul_le_two_pow_pred (k : Nat) (hk : 4 ≤ k) :
    2*k ≤ 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2^((k+1)-1) = 2 * 2^(k-1) := by
      calc 2^((k+1)-1) = 2^k := congrArg (fun x => 2^x) (by omega)
        _ = 2^((k-1)+1) := congrArg (fun x => 2^x) (by omega)
        _ = 2^(k-1)*2 := by rw [pow_succ]
        _ = 2*2^(k-1) := by ring
    rw [h2]
    have hpow : 2 ≤ 2^(k-1) := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma key_ineq (k : Nat) (hk : 4 ≤ k) :
    (2^(k+1) - 1) * (2*k) + 1 < 2^(2*k) := by
  set A := 2^(k+1)
  set t := 2*k
  set Pw := 2^(2*k)
  have ht : t ≤ 2^(k-1) := by dsimp [t]; exact two_mul_le_two_pow_pred k hk
  have hP : Pw = A * 2^(k-1) := by
    dsimp [A, Pw]
    rw [← pow_add]
    congr 1
    omega
  have hAt : A * t ≤ Pw := by
    rw [hP]
    exact Nat.mul_le_mul_left A ht
  have ht2 : 2 ≤ t := by dsimp [t]; omega
  have htPw : t ≤ Pw := by
    refine ht.trans ?_
    rw [hP]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have htAt : t ≤ A * t := Nat.le_mul_of_pos_left t (by positivity)
  have hsub : (2^(k+1) - 1) * t = A * t - t := by
    dsimp [A]
    rw [Nat.sub_mul, one_mul]
  rw [hsub]
  rcases lt_or_eq_of_le hAt with hlt | heq
  · have hle : A * t - t + 1 ≤ A * t := by omega
    omega
  · rw [heq]
    omega

/-- Effective quadratic upper bound for the n-th prime, n >= 14:
the n-th prime is at most (n+1)^2. -/
theorem P_sq_bound (n : Nat) (hn : 14 ≤ n) :
    Nat.nth Nat.Prime n ≤ (n+1)^2 := by
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h
    have hpi : 14 < Nat.primeCounting (2^7) := by
      by_contra! hle
      have hc := count_bound 7
      have := Nat.mul_le_mul_left 7 hle
      norm_num at this hc
      omega
    change 14 < Nat.count Nat.Prime (2^7 + 1) at hpi
    have hp1 : P 14 < 2^7 + 1 := Nat.nth_lt_of_lt_count hpi
    have hnot : ¬ Nat.Prime (2^7) := by norm_num
    have hp : P 14 < 2^7 := by
      have hne : P 14 ≠ 2^7 := fun h => hnot (h ▸ P_prime 14)
      omega
    have hp' : P 14 < 128 := by simpa using hp
    have h128 : (128:Nat) ≤ (14+1)^2 := by norm_num
    exact le_of_lt (lt_of_lt_of_le hp' h128)
  · have hn15 : 15 ≤ n := by omega
    let k := Nat.log 2 (n+1)
    have hk4 : 4 ≤ k := by
      have h16 : 2^4 ≤ n+1 := by omega
      have hm : Nat.log 2 (2^4) ≤ Nat.log 2 (n+1) :=
        Nat.log_mono_right (b := 2) h16
      have hlog : Nat.log 2 (2^4) = 4 := Nat.log_pow (by decide : 1 < (2:Nat)) 4
      rw [hlog] at hm
      simpa [k] using hm
    let t := 2*k
    have hkpos : n+1 ≠ 0 := by omega
    have hltpow : n+1 < 2^(k+1) := by
      simpa [k] using Nat.lt_pow_succ_log_self (by decide : 1 < (2:Nat)) (n+1)
    have hlepow : n+1 ≤ 2^(k+1) - 1 := by omega
    have hbound : (n+1)*t + 1 ≤ (2^(k+1) - 1)*t + 1 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_right t hlepow) 1
    have hkey : (2^(k+1) - 1)*t + 1 < 2^t := by
      dsimp [t]
      exact key_ineq k hk4
    have hmain : (n+1)*t + 1 < 2^t := lt_of_le_of_lt hbound hkey
    have hpi : n < Nat.primeCounting (2^t) := by
      by_contra! hle
      have hc := count_bound t
      have hmul : t * Nat.primeCounting (2^t) ≤ t*n :=
        Nat.mul_le_mul_left t hle
      have hle2 : 2^t ≤ (n+1)*t + 1 := by
        calc 2^t ≤ t + 1 + t * Nat.primeCounting (2^t) := hc
          _ = t * Nat.primeCounting (2^t) + t + 1 := by ring
          _ ≤ t*n + t + 1 := by
              exact Nat.add_le_add_right (Nat.add_le_add_right hmul t) 1
          _ = (n+1)*t + 1 := by ring
      omega
    change n < Nat.count Nat.Prime (2^t + 1) at hpi
    have hp1 : P n < 2^t + 1 := Nat.nth_lt_of_lt_count hpi
    have hnot : ¬ Nat.Prime (2^t) := by
      intro hp
      have ht1 : 1 ≤ t := by dsimp [t]; omega
      obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t-1, by omega⟩
      have heven : Even (2^t) := by
        rw [hu, pow_succ]
        exact ⟨2^u, by ring⟩
      rcases hp.eq_two_or_odd with h2 | hmod
      · have hge : 4 ≤ 2^t := by
          calc 4 = 2^2 := by norm_num
            _ ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have hzero : (2^t) % 2 = 0 := Nat.even_iff.mp heven
        omega
    have hp : P n < 2^t := by
      have hne : P n ≠ 2^t := fun h => hnot (h ▸ P_prime n)
      omega
    have hkpow : 2^k ≤ n+1 := Nat.pow_log_le_self 2 hkpos
    have htpow : 2^t = (2^k)^2 := by
      dsimp [t]
      rw [mul_comm, pow_mul]
    have hfin : P n < (n+1)^2 := by
      calc P n < 2^t := hp
        _ = (2^k)^2 := htpow
        _ ≤ (n+1)^2 := Nat.pow_le_pow_left hkpow 2
    exact le_of_lt hfin

/-- Requested concrete bound: for n >= 14, P n <= 4 (n+2)^2. -/
theorem P_quad_bound (n : Nat) (hn : 14 ≤ n) :
    Nat.nth Nat.Prime n ≤ 4 * (n+2)^2 := by
  have h := P_sq_bound n hn
  have h2 : n+1 ≤ 2*(n+2) := by omega
  have hpow : (n+1)^2 ≤ (2*(n+2))^2 := Nat.pow_le_pow_left h2 2
  have heq : (2*(n+2))^2 = 4*(n+2)^2 := by ring
  omega

/-- Linear lower bound: the n-th prime is at least 2n+1. -/
lemma P_ge_two (n : Nat) : 2*n + 1 ≤ Nat.nth Nat.Prime n := by
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num
    · have hk1 : 0 < k := by omega
      have hne2 : P k ≠ 2 := by
        intro h2
        have h0 : P k = P 0 := by rw [P_zero, h2]
        have : k = 0 := P_strictMono.injective h0
        omega
      have hne2' : P (k+1) ≠ 2 := by
        intro h2
        have h0 : P (k+1) = P 0 := by rw [P_zero, h2]
        have : k+1 = 0 := P_strictMono.injective h0
        omega
      have hodd : Odd (P k) := (P_prime k).odd_of_ne_two hne2
      have hodd' : Odd (P (k+1)) := (P_prime (k+1)).odd_of_ne_two hne2'
      have hlt : P k < P (k+1) := P_strictMono (Nat.lt_succ_self k)
      obtain ⟨d, hd⟩ := hodd
      obtain ⟨e, he⟩ := hodd'
      have hde : d < e := by omega
      have hstep : P k + 2 ≤ P (k+1) := by omega
      calc 2*(k+1) + 1 = (2*k + 1) + 2 := by ring
        _ ≤ P k + 2 := Nat.add_le_add_right ih 2
        _ ≤ P (k+1) := hstep

lemma X_j1_eq (a i b : Nat) :
    X a i b 1 = 2^(a + b + i + 1) + 2^(b + 1) * (2^i - 1) + 1 := by
  unfold X
  have hpow : 2^i * (2^a + 1) = 2^(a + i) + 2^i := by
    rw [Nat.mul_add, mul_one, mul_comm (2^i) (2^a), ← pow_add]
  have hsub : 2^i * (2^a + 1) - 1 = 2^(a + i) + (2^i - 1) := by
    rw [hpow]
    exact Nat.add_sub_assoc (Nat.one_le_two_pow) (2^(a + i))
  rw [hsub]
  have hinner : 2^b * (2^(a + i) + (2^i - 1)) + 1
      = 2^(a + b + i) + 2^b * (2^i - 1) + 1 := by
    rw [Nat.mul_add, ← pow_add]
    have hexp : b + (a + i) = a + b + i := by omega
    rw [hexp]
  rw [hinner]
  have h2 : (2:Nat)^1 = 2 := by norm_num
  rw [h2]
  set T := 2^(a + b + i) + 2^b * (2^i - 1)
  have hstep1 : 2 * (T + 1) - 1 = 2 * T + 1 := by omega
  have hstep2 : 2 * T + 1
      = 2 * 2^(a + b + i) + 2 * (2^b * (2^i - 1)) + 1 := by
    rw [show T = 2^(a + b + i) + 2^b * (2^i - 1) from rfl]
    rw [Nat.mul_add]
  have e1 : 2 * 2^(a + b + i) = 2^(a + b + i + 1) := by
    rw [pow_succ]; ring
  have e2 : 2 * (2^b * (2^i - 1)) = 2^(b + 1) * (2^i - 1) := by
    rw [pow_succ]; ring
  rw [hstep1, hstep2, e1, e2]

lemma L_j1_eq (a i b : Nat) :
    L a i b 1 = (Nat.nth Nat.Prime (i + 1))^(a + 1) * 3^b := by
  unfold L
  rw [Nat.nth_prime_one_eq_three]

lemma j_one_add_identity (a i b : Nat) :
    X a i b 1 + 2^(b + 1) = 2^(b + i + 1) * (2^a + 1) + 1 := by
  rw [X_j1_eq]
  have hsub : 2^(b + 1) * (2^i - 1) + 2^(b + 1) = 2^(b + i + 1) := by
    calc
      2^(b + 1) * (2^i - 1) + 2^(b + 1)
          = 2^(b + 1) * (2^i - 1) + 2^(b + 1) * 1 := by rw [mul_one]
      _ = 2^(b + 1) * ((2^i - 1) + 1) := by rw [← Nat.mul_add]
      _ = 2^(b + 1) * 2^i := by rw [Nat.sub_add_cancel (Nat.one_le_two_pow)]
      _ = 2^(b + 1 + i) := by rw [← pow_add]
      _ = 2^(b + i + 1) := by congr 1; omega
  have hterm : 2^(a + b + i + 1) = 2^(b + i + 1) * 2^a := by
    rw [show a + b + i + 1 = (b + i + 1) + a by omega, pow_add]
  rw [hterm]
  have hrhs : 2^(b + i + 1) * (2^a + 1) + 1
      = 2^(b + i + 1) * 2^a + 2^(b + i + 1) + 1 := by
    rw [Nat.mul_add, mul_one]
  rw [hrhs]
  omega

lemma two_pow_zmod3 (n : Nat) :
    (2 : ZMod 3)^n = if n % 2 = 0 then 1 else 2 := by
  rcases Nat.even_or_odd' n with ⟨k, h | h⟩
  · rw [h]
    have he : (2 : ZMod 3)^(2 * k) = ((2:ZMod 3)^2)^k := by rw [pow_mul]
    rw [he]
    have h4 : ((2:ZMod 3)^2) = 1 := by decide
    rw [h4, one_pow]
    have hk : (2 * k) % 2 = 0 := by omega
    rw [hk]; simp
  · rw [h]
    have he : (2 : ZMod 3)^(2 * k + 1) = 2 * ((2:ZMod 3)^2)^k := by
      rw [pow_succ, pow_mul]; ring
    rw [he]
    have h4 : ((2:ZMod 3)^2) = 1 := by decide
    rw [h4, one_pow, mul_one]
    have hk : (2 * k + 1) % 2 = 1 := by omega
    rw [hk]; simp

lemma three_dvd_X_parity (a i b : Nat) (h3 : 3 ∣ X a i b 1) :
    (i % 2 = 0 ∧ (a + b) % 2 = 0) ∨
      (i % 2 = 1 ∧ a % 2 = 1 ∧ b % 2 = 1) := by
  have hx : (X a i b 1 : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff (X a i b 1) 3).mpr h3
  have hsub : ((2^i - 1 : Nat) : ZMod 3) = (2:ZMod 3)^i - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]
    push_cast
    ring
  have hxval : (X a i b 1 : ZMod 3)
      = (2 : ZMod 3)^(a + b + i + 1)
        + (2:ZMod 3)^(b + 1) * ((2:ZMod 3)^i - 1) + 1 := by
    rw [X_j1_eq]
    push_cast
    rw [hsub]
  rw [hxval] at hx
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  have hi := Nat.mod_two_eq_zero_or_one i
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hi with hi | hi
  · left; constructor <;> omega
  · exfalso
    have e1 : (a + b + i + 1) % 2 = 0 := by simp [Nat.add_mod, ha, hb, hi]
    have e2 : (b + 1) % 2 = 1 := by simp [Nat.add_mod, hb]
    rw [two_pow_zmod3, two_pow_zmod3, two_pow_zmod3, e1, e2, hi] at hx
    exact absurd hx (by decide)
  · exfalso
    have e1 : (a + b + i + 1) % 2 = 0 := by simp [Nat.add_mod, ha, hb, hi]
    have e2 : (b + 1) % 2 = 0 := by simp [Nat.add_mod, hb]
    rw [two_pow_zmod3, two_pow_zmod3, two_pow_zmod3, e1, e2, hi] at hx
    exact absurd hx (by decide)
  · exfalso
    have e1 : (a + b + i + 1) % 2 = 1 := by simp [Nat.add_mod, ha, hb, hi]
    have e2 : (b + 1) % 2 = 0 := by simp [Nat.add_mod, hb]
    rw [two_pow_zmod3, two_pow_zmod3, two_pow_zmod3, e1, e2, hi] at hx
    exact absurd hx (by decide)
  · exfalso
    have e1 : (a + b + i + 1) % 2 = 0 := by simp [Nat.add_mod, ha, hb, hi]
    have e2 : (b + 1) % 2 = 1 := by simp [Nat.add_mod, hb]
    rw [two_pow_zmod3, two_pow_zmod3, two_pow_zmod3, e1, e2, hi] at hx
    exact absurd hx (by decide)
  · exfalso
    have e1 : (a + b + i + 1) % 2 = 1 := by simp [Nat.add_mod, ha, hb, hi]
    have e2 : (b + 1) % 2 = 1 := by simp [Nat.add_mod, hb]
    rw [two_pow_zmod3, two_pow_zmod3, two_pow_zmod3, e1, e2, hi] at hx
    exact absurd hx (by decide)
  · left; constructor <;> omega
  · right; omega

lemma pow2_zmod8_zero (n : Nat) (hn : 3 ≤ n) : (2 : ZMod 8)^n = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [hk, pow_add]
  have h3 : (2 : ZMod 8)^3 = 0 := by decide
  rw [h3, mul_zero]

lemma pow3_zmod8 (n : Nat) :
    (3 : ZMod 8)^n = if n % 2 = 0 then 1 else 3 := by
  rcases Nat.even_or_odd' n with ⟨k, h | h⟩
  · rw [h]
    have he : (3 : ZMod 8)^(2 * k) = ((3:ZMod 8)^2)^k := by rw [pow_mul]
    rw [he]
    have h9 : ((3:ZMod 8)^2) = 1 := by decide
    rw [h9, one_pow]
    have hk : (2 * k) % 2 = 0 := by omega
    rw [hk]; simp
  · rw [h]
    have he : (3 : ZMod 8)^(2 * k + 1) = 3 * ((3:ZMod 8)^2)^k := by
      rw [pow_succ, pow_mul]; ring
    rw [he]
    have h9 : ((3:ZMod 8)^2) = 1 := by decide
    rw [h9, one_pow, mul_one]
    have hk : (2 * k + 1) % 2 = 1 := by omega
    rw [hk]; simp

lemma odd_sq_mod_eight (p : Nat) (hp : p % 2 = 1) :
    p^2 ≡ 1 [MOD 8] := by
  have hp' : p = 2 * (p / 2) + 1 := by omega
  rw [hp']
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self (p / 2)
  have hm2 : p / 2 * (p / 2 + 1) = 2 * m := by omega
  set k := p / 2
  have hcalc : (2 * k + 1)^2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [hcalc, hm2]
  have : 4 * (2 * m) + 1 = 8 * m + 1 := by ring
  rw [this]
  show (8 * m + 1) % 8 = 1 % 8
  omega

lemma odd_pow_zmod8 (p n : Nat) (hp : p % 2 = 1) :
    (p : ZMod 8)^n = if n % 2 = 0 then 1 else (p : ZMod 8) := by
  have hsq_mod : p^2 ≡ 1 [MOD 8] := odd_sq_mod_eight p hp
  have hsq : (p : ZMod 8)^2 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff (p^2) 1 8).mpr hsq_mod
    simpa using this
  rcases Nat.even_or_odd' n with ⟨k, h | h⟩
  · rw [h]
    have he : (p : ZMod 8)^(2 * k) = ((p:ZMod 8)^2)^k := by rw [pow_mul]
    rw [he, hsq, one_pow]
    have hk : (2 * k) % 2 = 0 := by omega
    rw [hk]; simp
  · rw [h]
    have he : (p : ZMod 8)^(2 * k + 1) = (p:ZMod 8) * ((p:ZMod 8)^2)^k := by
      rw [pow_succ, pow_mul]; ring
    rw [he, hsq, one_pow, mul_one]
    have hk : (2 * k + 1) % 2 = 1 := by omega
    rw [hk]; simp

lemma X_j1_zmod8_expr (a i b : Nat) :
    (X a i b 1 : ZMod 8)
      = (2 : ZMod 8)^(a + b + i + 1)
        + (2:ZMod 8)^(b + 1) * ((2:ZMod 8)^i - 1) + 1 := by
  have hsub : ((2^i - 1 : Nat) : ZMod 8) = (2:ZMod 8)^i - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]
    push_cast; ring
  rw [X_j1_eq]
  push_cast
  rw [hsub]

lemma X_j1_zmod8_b1 (a i b : Nat) (hi : 3 ≤ i) (hb : b = 1) :
    (X a i b 1 : ZMod 8) = 5 := by
  rw [X_j1_zmod8_expr]
  have hE : 3 ≤ a + b + i + 1 := by omega
  have htwoE := pow2_zmod8_zero (a + b + i + 1) hE
  have htwoi := pow2_zmod8_zero i hi
  rw [hb] at *
  have h2b : (2 : ZMod 8)^(1 + 1) = 4 := by decide
  rw [htwoE, htwoi, h2b]
  decide

lemma X_j1_zmod8_b2 (a i b : Nat) (hi : 3 ≤ i) (hb : 2 ≤ b) :
    (X a i b 1 : ZMod 8) = 1 := by
  rw [X_j1_zmod8_expr]
  have hE : 3 ≤ a + b + i + 1 := by omega
  have hb1 : 3 ≤ b + 1 := by omega
  rw [pow2_zmod8_zero _ hE, pow2_zmod8_zero _ hb1]
  ring

lemma L_j1_zmod8 (a i b : Nat) (hp : (Nat.nth Nat.Prime (i + 1)) % 2 = 1) :
    (L a i b 1 : ZMod 8)
      = (if (a + 1) % 2 = 0 then (1:ZMod 8) else (Nat.nth Nat.Prime (i + 1) : ZMod 8))
        * (if b % 2 = 0 then (1:ZMod 8) else 3) := by
  rw [L_j1_eq]
  push_cast
  rw [odd_pow_zmod8 _ _ hp, pow3_zmod8]

theorem j_one_parity
    (a i b j : Nat) (hb : 0 < b) (hs : 14 ≤ i + j)
    (hj1 : j = 1) (heq : L a i b j = X a i b j) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ i % 2 = 0 ∧
      (Nat.nth Nat.Prime (i + 1)) % 8 = 1 := by
  rw [hj1] at hs heq
  set p := Nat.nth Nat.Prime (i + 1) with hp_def
  have hi13 : 13 ≤ i := by omega
  have hi3 : 3 ≤ i := by omega
  have hp_prime : p.Prime := Nat.prime_nth_prime (i + 1)
  have hp_ge : i + 3 ≤ p := by
    have h := Nat.add_two_le_nth_prime (i + 1)
    omega
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hLX8 : (L a i b 1 : ZMod 8) = (X a i b 1 : ZMod 8) := by rw [heq]
  have hb_even : b % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · exact h0
    · exfalso
      have ha_even_temp : a % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
        · exact ha0
        · exfalso
          have ha1plus : (a + 1) % 2 = 0 := by omega
          have hL3 : (L a i b 1 : ZMod 8) = 3 := by
            rw [L_j1_zmod8 a i b hp_odd]
            simp [ha1plus, h1]
          have hbcase : b = 1 ∨ 2 ≤ b := by omega
          rcases hbcase with hb1 | hb2ge
          · have hX5 : (X a i b 1 : ZMod 8) = 5 :=
              X_j1_zmod8_b1 a i b hi3 hb1
            rw [hL3, hX5] at hLX8
            exact absurd hLX8 (by decide)
          · have hX1 : (X a i b 1 : ZMod 8) = 1 :=
              X_j1_zmod8_b2 a i b hi3 hb2ge
            rw [hL3, hX1] at hLX8
            exact absurd hLX8 (by decide)
      have h3L : 3 ∣ L a i b 1 := by
        rw [L_j1_eq]
        apply dvd_mul_of_dvd_right
        have h3pow : (3:Nat) ∣ 3^b := by
          rw [show (3:Nat) = 3^1 by norm_num]
          exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 3)).mpr (by omega)
        exact h3pow
      have h3X : 3 ∣ X a i b 1 := by rw [← heq]; exact h3L
      rcases three_dvd_X_parity a i b h3X with
        ⟨hi_even, hsum⟩ | ⟨hi_odd, ha_odd, hb_odd⟩
      · have hsum0 : (a % 2 + b % 2) % 2 = 0 := by
          rw [← Nat.add_mod]; exact hsum
        rw [ha_even_temp, h1] at hsum0
        norm_num at hsum0
      · rw [ha_even_temp] at ha_odd
        norm_num at ha_odd
  have h3L : 3 ∣ L a i b 1 := by
    rw [L_j1_eq]
    apply dvd_mul_of_dvd_right
    have h3pow : (3:Nat) ∣ 3^b := by
      rw [show (3:Nat) = 3^1 by norm_num]
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 3)).mpr (by omega)
    exact h3pow
  have h3X : 3 ∣ X a i b 1 := by rw [← heq]; exact h3L
  have hpar := three_dvd_X_parity a i b h3X
  have hi_even : i % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · exact h0
    · exfalso
      rcases hpar with ⟨hi0, _⟩ | ⟨_, ha_odd, hb_odd⟩
      · omega
      · rw [hb_even] at hb_odd
        norm_num at hb_odd
  have ha_even : a % 2 = 0 := by
    rcases hpar with ⟨_, hsum⟩ | ⟨hi_odd, _, _⟩
    · have hsum0 : (a % 2 + b % 2) % 2 = 0 := by
        rw [← Nat.add_mod]; exact hsum
      rw [hb_even, Nat.add_zero] at hsum0
      have hlt : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    · omega
  have hb_ge2 : 2 ≤ b := by omega
  have ha_succ_odd : (a + 1) % 2 = 1 := by omega
  have hX1 : (X a i b 1 : ZMod 8) = 1 :=
    X_j1_zmod8_b2 a i b hi3 hb_ge2
  have hLp : (L a i b 1 : ZMod 8) = (p : ZMod 8) := by
    rw [L_j1_zmod8 a i b hp_odd]
    simp [hp_def, ha_succ_odd, hb_even]
  have hpeq8 : (p : ZMod 8) = 1 := by
    calc
      (p : ZMod 8) = (L a i b 1 : ZMod 8) := hLp.symm
      _ = (X a i b 1 : ZMod 8) := hLX8
      _ = 1 := hX1
  have hmod : p ≡ 1 [MOD 8] := (ZMod.natCast_eq_natCast_iff p 1 8).mp hpeq8
  have hpmod8 : p % 8 = 1 := by
    simpa [Nat.ModEq] using hmod
  refine ⟨ha_even, hb_even, hi_even, ?_⟩
  simpa [hp_def] using hpmod8

/-! ## Exact `b = 2` identity and congruences -/

lemma j_one_b2_identity (a i : Nat) :
    X a i 2 1 + 7 = 2^(i + 3) * (2^a + 1) := by
  have h := j_one_add_identity a i 2
  have e : 2 + i + 1 = i + 3 := by omega
  rw [e] at h
  norm_num at h
  omega

lemma j_one_b2_eq_identity (a i : Nat) (heq : L a i 2 1 = X a i 2 1) :
    9 * (Nat.nth Nat.Prime (i + 1))^(a + 1) + 7 = 2^(i + 3) * (2^a + 1) := by
  have hL := L_j1_eq a i 2
  rw [hL] at heq
  have hX := j_one_b2_identity a i
  have h9 : 3^2 = 9 := by norm_num
  rw [h9] at heq
  rw [Nat.mul_comm] at heq
  omega

lemma two_pow_mod9_period (n : Nat) (hn : n % 6 = 0) : 2^n % 9 = 1 := by
  have h64 : ∀ k : Nat, ((64 : Nat)^k) % 9 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      try norm_num
  have e : n = 6 * (n / 6) := by omega
  rw [e, pow_mul]
  have h2six : (2 : Nat)^6 = 64 := by norm_num
  rw [h2six]
  exact h64 (n / 6)

lemma two_pow_mod9_eq (n : Nat) : 2^n % 9 = 2^(n % 6) % 9 := by
  have hsplit : n = 6 * (n / 6) + n % 6 := by omega
  conv_lhs => rw [hsplit]
  rw [pow_add, pow_mul]
  have h2six : (2 : Nat)^6 = 64 := by norm_num
  rw [h2six]
  have h1 : ((64 : Nat)^(n / 6)) % 9 = 1 := by
    induction n / 6 with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      try norm_num
  rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod]

lemma b2_mod9_congr (a i : Nat) (ha : a % 2 = 0) (hi : i % 2 = 0)
    (h : 2^(i + 3) * (2^a + 1) ≡ 7 [MOD 9]) :
    a % 6 = i % 6 := by
  have h' : (2^(i + 3) * (2^a + 1)) % 9 = 7 % 9 := h
  rw [Nat.mul_mod, Nat.add_mod, two_pow_mod9_eq (i + 3), two_pow_mod9_eq a,
      Nat.add_mod] at h'
  have hi_lt : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have ha_lt : a % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hi_cases : i % 6 = 0 ∨ i % 6 = 2 ∨ i % 6 = 4 := by omega
  have ha_cases : a % 6 = 0 ∨ a % 6 = 2 ∨ a % 6 = 4 := by omega
  rcases hi_cases with h_i | h_i | h_i <;>
    rcases ha_cases with h_a | h_a | h_a <;>
    rw [h_i, h_a] at h' ⊢
  all_goals try (norm_num at h')

lemma j_one_b2_mod9_congr (a i : Nat) (heq : L a i 2 1 = X a i 2 1)
    (ha : a % 2 = 0) (hi : i % 2 = 0) : a % 6 = i % 6 := by
  have h := j_one_b2_eq_identity a i heq
  apply b2_mod9_congr a i ha hi
  rw [← h]
  show (9 * (Nat.nth Nat.Prime (i + 1))^(a + 1) + 7) % 9 = 7 % 9
  rw [Nat.add_mod, Nat.mul_mod]
  norm_num

lemma j_one_b2_prime_bounds (a i : Nat) (hi : 13 ≤ i)
    (_heq : L a i 2 1 = X a i 2 1) :
    2 * i + 3 ≤ Nat.nth Nat.Prime (i + 1) ∧ Nat.nth Nat.Prime (i + 1) ≤ (i + 2)^2 := by
  constructor
  · have h := P_ge_two (i + 1)
    omega
  · have h := P_sq_bound (i + 1) (by omega)
    have e : i + 1 + 1 = i + 2 := by omega
    rwa [e] at h

/-! ## The explicit 2-adic root / size obstruction -/

/-- The size window forced by equality together with the prime bounds. -/
private def B2SizeWindow (a i : Nat) : Prop :=
  9 * (2 * i + 3)^(a + 1) + 7 ≤ 2^(i + 3) * (2^a + 1) ∧
  2^(i + 3) * (2^a + 1) ≤ 9 * (i + 2)^(2 * (a + 1)) + 7

/-- The open 2-adic root/size obstruction in the `b = 2`, `j = 1` branch:
inside the size window, no integer `r` in `[2i+3, (i+2)^2]` satisfies
`9 r^(a+1) ≡ -7 (mod 2^(i+3))`. -/
private def B2RootObstruction : Prop :=
  ∀ (a i r : Nat), 14 ≤ i → a % 2 = 0 → B2SizeWindow a i →
    2 * i + 3 ≤ r → r ≤ (i + 2)^2 →
    (9 * r^(a + 1) + 7) % 2^(i + 3) ≠ 0

lemma j_one_b2_size_window (a i : Nat) (hi : 13 ≤ i)
    (heq : L a i 2 1 = X a i 2 1) : B2SizeWindow a i := by
  obtain ⟨hge, hle⟩ := j_one_b2_prime_bounds a i hi heq
  have hid := j_one_b2_eq_identity a i heq
  constructor
  · calc 9 * (2 * i + 3)^(a + 1) + 7
        ≤ 9 * (Nat.nth Nat.Prime (i + 1))^(a + 1) + 7 := by
          gcongr
      _ = 2^(i + 3) * (2^a + 1) := hid
  · calc 2^(i + 3) * (2^a + 1)
        = 9 * (Nat.nth Nat.Prime (i + 1))^(a + 1) + 7 := hid.symm
      _ ≤ 9 * ((i + 2)^2)^(a + 1) + 7 := by gcongr
      _ = 9 * (i + 2)^(2 * (a + 1)) + 7 := by
          rw [pow_mul]

end AuxW12

/-! ## Exposed definitions and restricted open hypotheses -/

private abbrev X (a i b j : Nat) : Nat := AuxW14.X a i b j

private noncomputable abbrev L (a i b j : Nat) : Nat := AuxW14.L a i b j

private abbrev IsResidualParity (i b j : Nat) : Prop := AuxW14.IsResidualParity i b j

private abbrev B2SizeWindow (a i : Nat) : Prop := AuxW12.B2SizeWindow a i

private abbrev B2RootObstruction : Prop :=
  ∀ (a i r : Nat), 14 ≤ i → a % 2 = 0 → B2SizeWindow a i →
    2 * i + 3 ≤ r → r ≤ (i + 2)^2 →
    (9 * r^(a + 1) + 7) % 2^(i + 3) ≠ 0

def H1 : Prop :=
  (∀ a i b j : Nat, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
    a+b+1 < 2*(i+j) →
    ¬ a*(i+j-2) + 2*b*j < i+j →
    ¬ 2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b →
    a = 0 → j = 1 → b % 2 = 0 → i % 2 = 0 →
    (Nat.nth Nat.Prime (i+1)) % 8 = 1 →
    L a i b j ≠ X a i b j) ∧
  (∀ a i b j : Nat, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
    a+b+1 < 2*(i+j) →
    ¬ a*(i+j-2) + 2*b*j < i+j →
    ¬ 2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b →
    a = 0 → 2 ≤ j → IsResidualParity i b j →
    (2*(i+j)+1) * (2*j+1)^b < 2^(b+i+j+1) →
    L a i b j ≠ X a i b j)

def H2 : Prop :=
  B2RootObstruction ∧
  (∀ a i b j : Nat, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
    a+b+1 < 2*(i+j) →
    ¬ a*(i+j-2) + 2*b*j < i+j →
    ¬ 2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b →
    ¬ a = 0 → j = 1 → 4 ≤ b →
    a % 2 = 0 → b % 2 = 0 → i % 2 = 0 →
    (Nat.nth Nat.Prime (i+1)) % 8 = 1 →
    L a i b j ≠ X a i b j)

def H3 : Prop :=
  ∀ a i b j : Nat, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
    a+b+1 < 2*(i+j) →
    ¬ a*(i+j-2) + 2*b*j < i+j →
    ¬ 2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b →
    j = 2 → Even a → Even i → 5 ∣ X a i b j →
    ((Even b ∧ Nat.nth Nat.Prime (i+j) ≡ 3 [MOD 8]) ∨
     (Odd b ∧ Nat.nth Nat.Prime (i+j) ≡ 7 [MOD 8])) →
    L a i b j ≠ X a i b j

def H4 : Prop :=
  (∀ a i b j : Nat, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
    a+b+1 < 2*(i+j) →
    ¬ a*(i+j-2) + 2*b*j < i+j →
    ¬ 2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b →
    3 ≤ j → Even j → 4 ≤ j → Odd a → Odd b →
    Nat.nth Nat.Prime j ≡ 7 [MOD 8] →
    L a i b j ≠ X a i b j) ∧
  (∀ a i b j : Nat, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
    a+b+1 < 2*(i+j) →
    ¬ a*(i+j-2) + 2*b*j < i+j →
    ¬ 2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b →
    3 ≤ j → Even a → Even b → Even (i+j) →
    Nat.nth Nat.Prime (i+j) ≡ 7 [MOD 8] →
    L a i b j ≠ X a i b j) ∧
  (∀ a i b j : Nat, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
    a+b+1 < 2*(i+j) →
    ¬ a*(i+j-2) + 2*b*j < i+j →
    ¬ 2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b →
    3 ≤ j → Even a → Odd b → (Even j → Even i) →
    Nat.nth Nat.Prime (i+j) * Nat.nth Nat.Prime j ≡ 7 [MOD 8] →
    L a i b j ≠ X a i b j)

/-- Partition of the residual open core into four restricted branches. -/
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_oeis_a364294_R1_H1_R1.H3 := by
  intro h1 h2 h3 hrest
  obtain ⟨hH1, hH2⟩ := h1
  obtain ⟨hH3, hH4⟩ := h2
  have hH5 := h3
  obtain ⟨hH6, hH7, hH8⟩ := hrest
  intro a i b j hi hb hj hs hab h4 h5 h6
  change L a i b j ≠ X a i b j
  intro heq
  by_cases ha0 : a = 0
  · subst a
    by_cases hj1 : j = 1
    · -- H1: a = 0, j = 1
      have hpar := AuxW12.j_one_parity 0 i b j hb hs hj1 heq
      obtain ⟨ha_mod, hb_mod, hi_mod, hp8⟩ := hpar
      exact hH1 0 i b j hi hb hj hs hab h4 h5 h6 rfl hj1 hb_mod hi_mod hp8 heq
    · -- H2 or mod-3 exclusion: a = 0, j ≥ 2
      have hj2 : 2 ≤ j := by omega
      by_cases hres : IsResidualParity i b j
      · have hsize := AuxW14.a_zero_eq_size_lower i b j hi hb hj heq
        exact hH2 0 i b j hi hb hj hs hab h4 h5 h6 rfl hj2 hres hsize heq
      · exact AuxW14.a_zero_case_of_not_residual 0 i b j hi hb hj hs hab h4 h5 h6
          rfl hj2 hres heq
  · by_cases hj1 : j = 1
    · by_cases hb2 : b = 2
      · -- H3: a ≠ 0, j = 1, b = 2
        subst j
        subst b
        have hi13 : 13 ≤ i := by omega
        have hpar := AuxW12.j_one_parity a i 2 1 hb (by simpa using hs) rfl heq
        obtain ⟨ha_mod, _hb_mod, hi_mod, _hp8⟩ := hpar
        have hi14 : 14 ≤ i := by omega
        obtain ⟨hge, hle⟩ := AuxW12.j_one_b2_prime_bounds a i hi13 heq
        have hwin := AuxW12.j_one_b2_size_window a i hi13 heq
        have hid := AuxW12.j_one_b2_eq_identity a i heq
        have hmod0 : (9 * (Nat.nth Nat.Prime (i + 1))^(a + 1) + 7) % 2^(i + 3) = 0 := by
          rw [hid]
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
        exact hH3 a i (Nat.nth Nat.Prime (i + 1)) hi14 ha_mod hwin hge hle hmod0
      · -- H4: a ≠ 0, j = 1, b ≠ 2 (hence b ≥ 4)
        have hpar := AuxW12.j_one_parity a i b j hb hs hj1 heq
        obtain ⟨ha_mod, hb_mod, hi_mod, hp8⟩ := hpar
        have hb4 : 4 ≤ b := by
          have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero hb_mod
          rcases h2b with ⟨k, hk⟩
          have hk0 : k ≠ 0 := by
            intro hk0
            rw [hk0] at hk
            omega
          have hk1 : k ≠ 1 := by
            intro hk1
            apply hb2
            rw [hk1] at hk
            omega
          have hk2 : 2 ≤ k := by omega
          omega
        exact hH4 a i b j hi hb hj hs hab h4 h5 h6 ha0 hj1 hb4
          ha_mod hb_mod hi_mod hp8 heq
    · -- j ≥ 2
      have hj2 : 2 ≤ j := by omega
      by_cases hj_eq2 : j = 2
      · -- H5: j = 2
        have hred := AuxW9.general_case_j_two_reduction a i b j hi hb hj_eq2 heq
        obtain ⟨ha_even, hi_even, hmod8⟩ := hred
        have h5dvd : 5 ∣ X a i b j :=
          AuxW9.five_dvd_X_of_eq_j_two a i b j hb hj_eq2 heq
        exact hH5 a i b j hi hb hj hs hab h4 h5 h6 hj_eq2 ha_even hi_even
          h5dvd hmod8 heq
      · -- j ≥ 3
        have hj3 : 3 ≤ j := by omega
        rcases Nat.even_or_odd a with ha_even | ha_odd
        · rcases Nat.even_or_odd b with hb_even | hb_odd
          · -- H7: a even, b even, j ≥ 3
            have hred := AuxW9.even_even_eq_imp a i b j hi hb ha_even hb_even hj2 heq
            obtain ⟨hij_even, hmod8⟩ := hred
            have hp7 : Nat.nth Nat.Prime (i+j) ≡ 7 [MOD 8] := by
              rcases hmod8 with ⟨hj2', _⟩ | ⟨_, hp⟩
              · omega
              · exact hp
            exact hH7 a i b j hi hb hj hs hab h4 h5 h6 hj3 ha_even hb_even
              hij_even hp7 heq
          · -- H8: a even, b odd, j ≥ 3
            have hred := AuxW9.even_odd_eq_imp a i b j hi hb ha_even hb_odd hj2 heq
            obtain ⟨himp, hmod8⟩ := hred
            have hmul7 : Nat.nth Nat.Prime (i+j) * Nat.nth Nat.Prime j ≡ 7 [MOD 8] := by
              rcases hmod8 with ⟨hj2', _⟩ | ⟨_, hp⟩
              · omega
              · exact hp
            exact hH8 a i b j hi hb hj hs hab h4 h5 h6 hj3 ha_even hb_odd
              himp hmul7 heq
        · rcases Nat.even_or_odd b with hb_even | hb_odd
          · -- excluded by w9: odd a, even b, j ≥ 2
            exact AuxW9.ne_of_odd_a_even_b_j_ge_two a i b j ha_odd hb_even hj2 heq
          · -- H6: a odd, b odd, j ≥ 3
            have hred := AuxW9.odd_odd_eq_imp a i b j hi hb ha_odd hb_odd hj2 heq
            obtain ⟨hj_even, hj4, hp7⟩ := hred
            exact hH6 a i b j hi hb hj hs hab h4 h5 h6 hj3 hj_even hj4
              ha_odd hb_odd hp7 heq

end OMA.R_oeis_a364294_R1_H1_R1_H3_R1

