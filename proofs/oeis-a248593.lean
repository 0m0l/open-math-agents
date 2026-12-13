import OMAStatements.S_oeis_a248593
import Mathlib
/-
For any positive modulus the Fibonacci state returns to `(0, 1)`, since its
transition is a permutation of a finite set. Choose a prime `p` congruent to
one modulo five times such a period for `n`. Both `n` and `p` then divide
`F_{(p-1)n}`, and `(p-1)n + n = pn`.
Source for the problem: https://oeis.org/A248593
-/

namespace OMA.R_oeis_a248593_R1

private theorem exists_fib_multiple (n : ℕ) (hn : 0 < n) :
    ∃ r : ℕ, 0 < r ∧ n ∣ Nat.fib r := by
  let : NeZero n := ⟨hn.ne'⟩
  let e : Equiv.Perm (ZMod n × ZMod n) :=
    { toFun := fun v => (v.2, v.1 + v.2)
      invFun := fun v => (v.2 - v.1, v.1)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have step (i : ℕ) : (e ^ i) (0, 1) = ((Nat.fib i : ZMod n), (Nat.fib (i + 1) : ZMod n)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.fib_add_two, Nat.cast_add]
      rfl
  refine ⟨orderOf e, orderOf_pos e, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  have h := step (orderOf e)
  rw [pow_orderOf_eq_one] at h
  exact (congrArg Prod.fst h).symm

private theorem prime_dvd_fib_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hmod : p % 5 = 1) : p ∣ Nat.fib (p - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hp5) (Nat.le_of_dvd (by decide : 0 < 5) ((ZMod.natCast_eq_zero_iff 5 p).mp h))
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt (by omega : 2 < p))
      (Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hpcast : (p : ZMod 5) = 1 := by
    rw [← ZMod.natCast_mod p 5, hmod, Nat.cast_one]
  have hs : IsSquare (5 : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
      (by decide) (by omega)).mp (by rw [hpcast]; exact ⟨1, by simp⟩)
  obtain ⟨s, hs⟩ := hs
  have hs2 : s ^ 2 = (5 : ZMod p) := by simpa [pow_two] using hs.symm
  have hs0 : s ≠ 0 := by
    intro h
    exact h5 (by simpa [h] using hs2.symm)
  let α : ZMod p := (1 + s) / 2
  let β : ZMod p := (1 - s) / 2
  have ha : α ^ 2 = α + 1 := by
    dsimp [α]
    field_simp [h2]
    linear_combination hs2
  have hb : β ^ 2 = β + 1 := by
    dsimp [β]
    field_simp [h2]
    linear_combination hs2
  have hdiff : α - β = s := by
    dsimp [α, β]
    field_simp [h2]
    ring
  have ha0 : α ≠ 0 := by
    intro h
    simp [h] at ha
  have hb0 : β ≠ 0 := by
    intro h
    simp [h] at hb
  have formula (i : ℕ) : s * (Nat.fib i : ZMod p) = α ^ i - β ^ i := by
    induction i using Nat.twoStepInduction with
    | zero => simp
    | one => simpa using hdiff.symm
    | more i hi hsucc =>
      rw [Nat.fib_add_two, Nat.cast_add, mul_add, hi, hsucc,
        pow_succ α, pow_succ β, pow_add α i 2, pow_add β i 2, ha, hb]
      ring
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  apply (mul_eq_zero.mp ?_).resolve_left hs0
  rw [formula, ZMod.pow_card_sub_one_eq_one ha0, ZMod.pow_card_sub_one_eq_one hb0, sub_self]

/-- For every positive input there are arbitrarily large valid indices. -/
theorem exists_witness_above (n B : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, B < m ∧ m + n ∣ Nat.fib m := by
  obtain ⟨r, hr, hrf⟩ := exists_fib_multiple n hn
  obtain ⟨p, hp, hpgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (max (max n 5) (B + 1))
    (show 5 * r ≠ 0 by positivity)
  have hpn : n < p := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hpgt)
  have hp5 : 5 < p := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hpgt)
  have hpB : B < p - 1 := by
    have h := (le_max_right (max n 5) (B + 1)).trans_lt hpgt
    omega
  have hrem : p % (5 * r) = 1 := calc
    _ = 1 % (5 * r) := hmod
    _ = 1 := Nat.mod_eq_of_lt (by omega)
  have hmul : p - 1 = 5 * r * (p / (5 * r)) := by
    have h := Nat.mod_add_div p (5 * r)
    rw [hrem] at h
    omega
  have hrp : r ∣ p - 1 := by
    refine ⟨5 * (p / (5 * r)), ?_⟩
    rw [hmul]
    ring
  have hpmod : p % 5 = 1 := by
    have h : p = 1 + 5 * (r * (p / (5 * r))) := by
      rw [← mul_assoc, ← hmul]
      omega
    rw [h, Nat.add_mod]
    simp
  let m := (p - 1) * n
  refine ⟨m, hpB.trans_le (Nat.le_mul_of_pos_right _ hn), ?_⟩
  have hm : m + n = p * n := by
    calc
      m + n = (p - 1 + 1) * n := by simp [m, Nat.add_mul]
      _ = p * n := by rw [Nat.sub_add_cancel hp.one_lt.le]
  rw [hm]
  have hpd : p ∣ Nat.fib m := (prime_dvd_fib_sub_one hp hp5 hpmod).trans
    (Nat.fib_dvd _ _ (dvd_mul_right _ _))
  have hnd : n ∣ Nat.fib m := hrf.trans (Nat.fib_dvd _ _ (hrp.trans (dvd_mul_right _ _)))
  exact (hp.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt hpn) (Nat.le_of_dvd hn h))
    |>.mul_dvd_of_dvd_of_dvd hpd hnd

/-- Existence of an index at every positive input. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ Nat.fib m

/-- A witness in the conjectured quadratic range outside the four exceptions. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n ∉ ({1, 2, 3, 9} : Finset ℕ) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) ∧ m + n ∣ Nat.fib m

theorem existence : H1 := fun n hn => exists_witness_above n 0 hn

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248593.main := by
  intro h₁ h₂ n hn
  refine ⟨h₁ n hn, ?_⟩
  intro hne
  obtain ⟨m, hm, hbound, hdvd⟩ := h₂ n hn hne
  exact (Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m + n ∣ Nat.fib m}) ⟨hm, hdvd⟩).trans hbound

end OMA.R_oeis_a248593_R1
namespace Sol_0
/- `H1` is proved inside the reduction file itself, as `existence`. -/

theorem solution : OMA.R_oeis_a248593_R1.H1 :=
  OMA.R_oeis_a248593_R1.existence
end Sol_0
namespace Sol_1
-- Step oeis-a248593.R1.H2: hypothesis H2 of reduction oeis-a248593.R1
-- Credit: @Alewawa

/-
# The quadratic bound for A248593

Zhi-Wei Sun's bound is recorded in OEIS A248593. Bloom's solution of
Fibonacci Quarterly problem B-830 proves existence of an index.
Here Lucas factors lift odd residue classes to indices of the form
`960 * 2 ^ t`. Two extra factors control the size of the divisor.
The smaller ranges are covered by finite certificates.
-/

open scoped goldenRatio

namespace OffsetFib

private def lucas (n : ℕ) : ℕ := 2 * Nat.fib (n + 1) - Nat.fib n

private theorem cast_lucas (n : ℕ) :
    (lucas n : ℝ) = φ ^ n + ψ ^ n := by
  have hle : Nat.fib n ≤ 2 * Nat.fib (n + 1) := by
    have := Nat.fib_le_fib_succ (n := n)
    omega
  unfold lucas
  push_cast [Nat.cast_sub hle]
  linear_combination Real.fib_succ_sub_goldenRatio_mul_fib n +
    Real.fib_succ_sub_goldenConj_mul_fib n +
    (Nat.fib n : ℝ) * Real.goldenRatio_add_goldenConj

private theorem pow_pair (k : ℕ) (hk : Even k) : φ ^ k * ψ ^ k = 1 := by
  rw [← mul_pow, Real.goldenRatio_mul_goldenConj, hk.neg_one_pow]

private theorem fib_double (k : ℕ) : Nat.fib (2 * k) = Nat.fib k * lucas k :=
  Nat.fib_two_mul k

private theorem lucas_double (k : ℕ) (hk : Even k) :
    lucas (2 * k) + 2 = lucas k ^ 2 := by
  have h : ((lucas (2 * k) + 2 : ℕ) : ℝ) = ((lucas k ^ 2 : ℕ) : ℝ) := by
    push_cast
    rw [cast_lucas, cast_lucas, mul_comm 2 k, pow_mul, pow_mul]
    linear_combination -2 * pow_pair k hk
  exact_mod_cast h

private theorem lucas_dvd_triple (k : ℕ) (hk : Even k) :
    lucas k ∣ lucas (3 * k) := by
  have h : lucas (3 * k) + 3 * lucas k = lucas k ^ 3 := by
    suffices hc : ((lucas (3 * k) + 3 * lucas k : ℕ) : ℝ) = ((lucas k ^ 3 : ℕ) : ℝ) by
      exact_mod_cast hc
    push_cast
    rw [cast_lucas, cast_lucas, mul_comm 3 k, pow_mul, pow_mul]
    linear_combination -3 * (φ ^ k + ψ ^ k) * pow_pair k hk
  have hd : lucas k ∣ lucas k ^ 3 := by
    exact dvd_pow_self _ (by decide : 3 ≠ 0)
  rw [← h] at hd
  exact (Nat.dvd_add_left (dvd_mul_left (lucas k) 3)).mp hd

private def factorFive (x : ℕ) : ℕ := 1 + (x ^ 2 - 1) * (x ^ 2 - 4)

private theorem lucas_five (k : ℕ) (hk : Even k) (hx : 2 ≤ lucas k) :
    lucas (5 * k) = lucas k * factorFive (lucas k) := by
  suffices hc : (lucas (5 * k) : ℝ) = ((lucas k * factorFive (lucas k) : ℕ) : ℝ) by
    exact_mod_cast hc
  have h4 : 4 ≤ lucas k ^ 2 := by nlinarith
  have h1 : 1 ≤ lucas k ^ 2 := by omega
  unfold factorFive
  push_cast [Nat.cast_sub h1, Nat.cast_sub h4]
  rw [cast_lucas, cast_lucas, mul_comm 5 k, pow_mul, pow_mul]
  let a := φ ^ k
  let b := ψ ^ k
  change a ^ 5 + b ^ 5 = (a + b) * (1 + ((a + b) ^ 2 - 1) * ((a + b) ^ 2 - 4))
  have h : a * b = 1 := pow_pair k hk
  linear_combination -5 * (a + b) * (a ^ 2 + a * b + b ^ 2 - 1) * h

private def index (t : ℕ) : ℕ := 16 * 2 ^ t

private def x (t : ℕ) : ℕ := lucas (index t)

private def q (t : ℕ) : ℕ := factorFive (x t)

private theorem index_succ (t : ℕ) : index (t + 1) = 2 * index t := by
  simp [index, pow_succ]
  ring

private theorem index_even (t : ℕ) : Even (index t) := ⟨8 * 2 ^ t, by simp [index]; ring⟩

private theorem x_succ (t : ℕ) : x (t + 1) + 2 = x t ^ 2 := by
  unfold x
  rw [index_succ]
  exact lucas_double _ (index_even t)

private theorem x_large (t : ℕ) : 7 ≤ x t := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have h := x_succ t
    nlinarith

private theorem x_odd (t : ℕ) : x t % 2 = 1 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have h := congrArg (· % 2) (x_succ t)
    simp only [Nat.add_mod (x (t + 1)) 2 2, pow_two, Nat.mul_mod (x t) (x t) 2, ih] at h
    omega

private theorem q_lucas (t : ℕ) : q t ∣ lucas (15 * index t) := by
  have he : Even (5 * index t) := (index_even t).mul_left 5
  have hd := lucas_dvd_triple (5 * index t) he
  rw [show 3 * (5 * index t) = 15 * index t by ring] at hd
  rw [lucas_five _ (index_even t) ((by decide : 2 ≤ 7).trans (x_large t))] at hd
  exact (dvd_mul_left (q t) (x t)).trans hd

private def modulus (t : ℕ) : ℕ := 960 * 2 ^ t

private theorem modulus_succ (t : ℕ) : modulus (t + 1) = 2 * modulus t := by
  simp [modulus, pow_succ]
  ring

private theorem x_cast_succ (t : ℕ) : (x (t + 1) : ℤ) = (x t : ℤ) ^ 2 - 2 := by
  have h : (x (t + 1) : ℤ) + 2 = (x t : ℤ) ^ 2 := by exact_mod_cast x_succ t
  linarith

private theorem q_cast (t : ℕ) : (q t : ℤ) = (x t : ℤ) ^ 4 - 5 * (x t : ℤ) ^ 2 + 5 := by
  have h4 : 4 ≤ x t ^ 2 := by nlinarith [x_large t]
  have h1 : 1 ≤ x t ^ 2 := by omega
  unfold q factorFive
  push_cast [Nat.cast_sub h1, Nat.cast_sub h4]
  ring

private theorem q_step (t : ℕ) :
    q (t + 1) = 1 + (q t - 1) * (x t ^ 2 * (x t ^ 2 - 3)) := by
  have h3 : 3 ≤ x t ^ 2 := by nlinarith [x_large t]
  have hq : 1 ≤ q t := by unfold q factorFive; omega
  suffices hc : (q (t + 1) : ℤ) =
      ((1 + (q t - 1) * (x t ^ 2 * (x t ^ 2 - 3)) : ℕ) : ℤ) by exact_mod_cast hc
  push_cast [Nat.cast_sub hq, Nat.cast_sub h3]
  rw [q_cast, q_cast, x_cast_succ]
  ring

private theorem square_mod_four (t : ℕ) : x t ^ 2 % 4 = 1 := by
  have hodd := x_odd t
  have h : x t % 4 = 1 ∨ x t % 4 = 3 := by omega
  rw [pow_two, Nat.mul_mod]
  rcases h with h | h <;> rw [h]

private theorem q_residue (t : ℕ) : ∃ u : ℕ, u % 2 = 1 ∧ q t = 1 + modulus t * u := by
  induction t with
  | zero =>
    refine ⟨(q 0 - 1) / modulus 0, ?_, ?_⟩ <;> decide +kernel
  | succ t ih =>
    obtain ⟨u, hu, hq⟩ := ih
    let y := x t ^ 2 * (x t ^ 2 - 3)
    let v := y / 2
    have hx4 := square_mod_four t
    have hx3 : 3 ≤ x t ^ 2 := by nlinarith [x_large t]
    have hxsub : (x t ^ 2 - 3) % 4 = 2 := by omega
    have hy : y % 4 = 2 := by dsimp [y]; rw [Nat.mul_mod, hx4, hxsub]
    have hv : v % 2 = 1 := by dsimp [v]; omega
    have hyeq : y = 2 * v := by dsimp [v]; omega
    refine ⟨u * v, by rw [Nat.mul_mod, hu, hv], ?_⟩
    rw [q_step, hq, Nat.add_sub_cancel_left]
    change 1 + modulus t * u * y = _
    rw [hyeq, modulus_succ]
    ring

private theorem q_le_growth (t : ℕ) : q (t + 1) ≤ 2 * q t ^ 2 := by
  have hx := x_large t
  have hy := x_large (t + 1)
  have h := x_succ t
  have hpow : x (t + 1) ^ 4 ≤ (x t ^ 2) ^ 4 := by
    exact Nat.pow_le_pow_left (by omega) 4
  have hlow : 4 * x t ^ 4 ≤ 5 * q t := by
    have hnon := mul_nonneg (sq_nonneg (x t : ℤ)) (by nlinarith : 0 ≤ (x t : ℤ)^2 - 25)
    zify at ⊢
    rw [q_cast]
    nlinarith
  have hhigh : q (t + 1) ≤ x (t + 1) ^ 4 := by
    zify at ⊢
    rw [q_cast]
    nlinarith
  have hsq := Nat.pow_le_pow_left hlow 2
  have hlarge : 16 * q (t + 1) ≤ 25 * q t ^ 2 := by
    calc
      16 * q (t + 1) ≤ 16 * (x t ^ 2) ^ 4 :=
        Nat.mul_le_mul_left _ (hhigh.trans hpow)
      _ = (4 * x t ^ 4) ^ 2 := by ring
      _ ≤ (5 * q t) ^ 2 := hsq
      _ = 25 * q t ^ 2 := by ring
  omega

private theorem q_increasing (t : ℕ) : q t < q (t + 1) := by
  have hx := x_large t
  have hp : 1 < x t ^ 2 * (x t ^ 2 - 3) := by
    have ha : 2 ≤ x t ^ 2 := by nlinarith
    have hb : 1 ≤ x t ^ 2 - 3 := by
      have : 4 ≤ x t ^ 2 := by nlinarith
      omega
    calc
      1 < 2 * 1 := by decide
      _ ≤ x t ^ 2 * (x t ^ 2 - 3) := Nat.mul_le_mul ha hb
  have hq : 0 < q t - 1 := by
    have h4 : 4 < x t ^ 2 := by nlinarith
    unfold q factorFive
    have ht : 0 < (x t ^ 2 - 1) * (x t ^ 2 - 4) :=
      Nat.mul_pos (by omega) (by omega)
    omega
  have hm := Nat.mul_lt_mul_of_pos_left hp hq
  rw [q_step]
  rw [mul_one] at hm
  omega

private theorem q_gt (t : ℕ) : t < q t := by
  induction t with
  | zero => decide +kernel
  | succ t ih => have := q_increasing t; omega

private def qprod : ℕ → ℕ
  | 0 => 1
  | t + 1 => qprod t * q t

private theorem product_dvd {c : ℕ} (hc : c ∣ Nat.fib 240) (t : ℕ) :
    c * qprod t ∣ Nat.fib (15 * index t) := by
  induction t with
  | zero => simpa [qprod, index] using hc
  | succ t ih =>
    rw [qprod, ← mul_assoc, index_succ, show ∀ a : ℕ, 15 * (2 * a) = 2 * (15 * a) by
      intro a; ring, fib_double]
    exact Nat.mul_dvd_mul ih (q_lucas t)

private theorem product_spare {c : ℕ} (hc : c ∣ Nat.fib 240) (t : ℕ) :
    (c * qprod t) * q t * q (t + 1) ∣ Nat.fib (modulus t) := by
  rw [show modulus t = 15 * index (t + 2) by simp [modulus, index, pow_add]; ring]
  simpa only [qprod, mul_assoc] using product_dvd hc (t + 2)

private theorem q_mod (t : ℕ) : 1 ≡ q t [MOD modulus t] := by
  obtain ⟨u, _, hu⟩ := q_residue t
  rw [hu]
  exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨u, by omega⟩

private theorem q_mod_next (t : ℕ) : 1 ≡ q (t + 1) [MOD modulus t] :=
  (q_mod (t + 1)).of_dvd (by rw [modulus_succ]; exact dvd_mul_left _ _)

private theorem quotient_even {n b t : ℕ} (hb : b % 2 = 1)
    (hc : n ≡ b [MOD modulus t]) :
    n ≡ b [MOD modulus (t + 1)] ∨ n ≡ b * q t [MOD modulus (t + 1)] := by
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp hc
  have hmod : (modulus (t + 1) : ℤ) = 2 * (modulus t : ℤ) := by
    exact_mod_cast modulus_succ t
  rcases Int.even_or_odd z with he | ho
  · obtain ⟨w, hw⟩ := he
    left
    apply Nat.modEq_iff_dvd.mpr
    use w
    rw [hz, hmod, hw]
    ring
  · obtain ⟨u, hu, hq⟩ := q_residue t
    have hbu : (b * u) % 2 = 1 := by rw [Nat.mul_mod, hb, hu]
    have he : Even (z + (b * u : ℕ) : ℤ) := by
      obtain ⟨w, hw⟩ := ho
      refine ⟨w + ((b * u / 2 : ℕ) : ℤ) + 1, ?_⟩
      omega
    obtain ⟨w, hw⟩ := he
    right
    apply Nat.modEq_iff_dvd.mpr
    use w
    have hcast : (q t : ℤ) = 1 + (modulus t : ℤ) * (u : ℤ) := by exact_mod_cast hq
    push_cast at ⊢
    rw [hmod, hcast]
    calc
      (b : ℤ) * (1 + (modulus t : ℤ) * u) - n =
          ((b : ℤ) - n) + (modulus t : ℤ) * (b * u) := by ring
      _ = (modulus t : ℤ) * (z + (b * u : ℕ)) := by rw [hz]; push_cast; ring
      _ = 2 * (modulus t : ℤ) * w := by rw [hw]; ring

private def cap : ℕ := 10 ^ 25

private def oddGood (n d : ℕ) : Prop :=
  n < d ∧ d ≤ max cap (n * n) ∧ d % 2 = 1 ∧ 3 ∣ d - n ∧ d ∣ Nat.fib (d - n)

private theorem mod_two_dvd (t : ℕ) : 2 ∣ modulus t :=
  (by decide : 2 ∣ 960).trans (dvd_mul_right _ _)

private theorem mod_three_dvd (t : ℕ) : 3 ∣ modulus t :=
  (by decide : 3 ∣ 960).trans (dvd_mul_right _ _)

private theorem good_of_mod {n d t : ℕ} (hn : n % 2 = 1) (hlt : n < d)
    (hbound : d ≤ max cap (n * n))
    (hc : n ≡ d [MOD modulus t]) (hd : d ∣ Nat.fib (modulus t)) : oddGood n d := by
  have hi := (Nat.modEq_iff_dvd' hlt.le).mp hc
  refine ⟨hlt, hbound, ?_, (mod_three_dvd t).trans hi, hd.trans (Nat.fib_dvd _ _ hi)⟩
  have h := hc.of_dvd (mod_two_dvd t)
  exact (show d % 2 = n % 2 from h.symm).trans hn

private theorem start_odd {n c : ℕ} (hn : n % 2 = 1) (hc : c ∣ Nat.fib 240)
    (hc2 : 2 ≤ c) (hcc : c ≤ 10 ^ 11) (hcn : n ≡ c [MOD modulus 0]) :
    ∃ d, oddGood n d := by
  have step (t : ℕ) : (∃ d, oddGood n d) ∨
      ∃ b : ℕ, 2 ≤ b ∧ b * q t ≤ n ∧ b ∣ c * qprod t ∧ n ≡ b [MOD modulus t] := by
    induction t with
    | zero =>
      by_cases hl : c * q 0 ≤ n
      · exact Or.inr ⟨c, hc2, hl, by simp [qprod], hcn⟩
      · left
        refine ⟨c * q 0, good_of_mod (t := 0) hn (by omega) ?_ ?_ ?_⟩
        · apply le_trans _ (le_max_left _ _)
          have hbound := Nat.mul_le_mul hcc (by decide +kernel : q 0 ≤ 10 ^ 14)
          exact hbound
        · simpa using hcn.mul (q_mod 0)
        · have hprod := product_spare hc 0
          exact (dvd_mul_right _ _).trans (by simpa only [qprod, mul_one] using hprod)
    | succ t ih =>
      rcases ih with h | ⟨b, hb, hbr, hbd, hbn⟩
      · exact Or.inl h
      have hds : b * q t * q (t + 1) ∣ Nat.fib (modulus t) :=
        (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hbd _) _).trans (product_spare hc t)
      have hbnS : n ≡ b * q (t + 1) [MOD modulus t] := by
        simpa using hbn.mul (q_mod_next t)
      by_cases hS : n < b * q (t + 1)
      · left
        refine ⟨b * q (t + 1), good_of_mod (t := t) hn hS ?_ hbnS ?_⟩
        · apply le_trans _ (le_max_right _ _)
          calc
            b * q (t + 1) ≤ b * (2 * q t ^ 2) := Nat.mul_le_mul_left _ (q_le_growth t)
            _ ≤ b * (b * q t ^ 2) := by gcongr
            _ = (b * q t) ^ 2 := by ring
            _ ≤ n * n := by simpa [pow_two] using Nat.pow_le_pow_left hbr 2
        · exact (show b * q (t + 1) ∣ b * q t * q (t + 1) from
            ⟨q t, by ring⟩).trans hds
      by_cases hRS : n < b * q t * q (t + 1)
      · left
        refine ⟨b * q t * q (t + 1), good_of_mod (t := t) hn hRS ?_ ?_ hds⟩
        · apply le_trans _ (le_max_right _ _)
          exact Nat.mul_le_mul
            ((Nat.mul_le_mul_left b (q_increasing t).le).trans (by omega))
            ((Nat.le_mul_of_pos_left _ (by omega : 0 < b)).trans (by omega))
        · simpa using (hbn.mul (q_mod t)).mul (q_mod_next t)
      have hbodd : b % 2 = 1 :=
        (show b % 2 = n % 2 from (hbn.of_dvd (mod_two_dvd t)).symm).trans hn
      rcases quotient_even hbodd hbn with h | h
      · right
        exact ⟨b, hb, by omega, hbd.trans (by rw [qprod, ← mul_assoc]; exact dvd_mul_right _ _), h⟩
      · right
        exact ⟨b * q t, hb.trans (Nat.le_mul_of_pos_right _ (by have := q_gt t; omega)),
          by omega, by simpa only [qprod, ← mul_assoc] using Nat.mul_dvd_mul_right hbd (q t), h⟩
  rcases step n with h | ⟨b, hb, hbd, _, _⟩
  · exact h
  · have hle : q n ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < b)).trans hbd
    exact False.elim ((q_gt n).not_ge hle)

private theorem two_pow_fib {m : ℕ} (hm : 3 ∣ m) (a : ℕ) :
    2 ^ a ∣ Nat.fib (2 ^ a * m) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h3 : 3 ∣ 2 ^ a * m := hm.trans (dvd_mul_left _ _)
    have h2 : 2 ∣ Nat.fib (2 ^ a * m) :=
      (by decide : 2 ∣ Nat.fib 3).trans (Nat.fib_dvd _ _ h3)
    have hL : 2 ∣ lucas (2 ^ a * m) := Nat.dvd_sub (dvd_mul_right _ _) h2
    rw [pow_succ', show 2 * 2 ^ a * m = 2 * (2 ^ a * m) by ring, fib_double]
    exact Nat.mul_dvd_mul hL ih |>.trans (by rw [mul_comm])

private theorem split_two (n : ℕ) (hn : 0 < n) : ∃ a u : ℕ, u % 2 = 1 ∧ n = 2 ^ a * u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n % 2 = 1
    · exact ⟨0, n, h, by simp⟩
    · have he : n = 2 * (n / 2) := by omega
      obtain ⟨a, u, hu, hnu⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨a + 1, u, hu, ?_⟩
      calc
        n = 2 * (n / 2) := he
        _ = 2 ^ (a + 1) * u := by rw [hnu, pow_succ']; ring

private theorem scale_odd {u d a : ℕ} (h : oddGood u d) (hc : cap ≤ 2 ^ a * u)
    (hu : 0 < u) :
    ∃ v : ℕ, 2 ^ a * u < v ∧ v ≤ (2 ^ a * u) * (2 ^ a * u) ∧
      v ∣ Nat.fib (v - 2 ^ a * u) := by
  obtain ⟨hlt, hle, hodd, h3, hd⟩ := h
  have ha : 0 < (2 : ℕ) ^ a := by positivity
  refine ⟨2 ^ a * d, Nat.mul_lt_mul_of_pos_left hlt ha, ?_, ?_⟩
  · have hbound : d ≤ 2 ^ a * (u * u) := by
      apply hle.trans
      apply max_le
      · exact hc.trans (by rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hu)
      · exact Nat.le_mul_of_pos_left _ ha
    apply le_trans (Nat.mul_le_mul_left _ hbound)
    ring_nf
    exact le_rfl
  · rw [← Nat.mul_sub_left_distrib]
    have hcop : Nat.Coprime (2 ^ a) d := by
      have h2 : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hh
        have hh' := Nat.mod_eq_zero_of_dvd hh
        omega)
      exact h2.pow_left a
    exact hcop.mul_dvd_of_dvd_of_dvd (two_pow_fib h3 a)
      (hd.trans (Nat.fib_dvd _ _ (dvd_mul_left _ _)))

private theorem from_divisor {d n : ℕ} (hd : n < d) (hb : d ≤ n * n)
    (hf : d ∣ Nat.fib (d - n)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) ∧ m + n ∣ Nat.fib m := by
  refine ⟨d - n, by omega, ?_, ?_⟩
  · rw [Nat.mul_sub_left_distrib, mul_one]
    exact Nat.sub_le_sub_right hb n
  · rwa [Nat.sub_add_cancel hd.le]

/-- The factors give a mixed-radix encoding for divisors of `F_240`. -/
private def factors : List (ℕ × ℕ) :=
  [(2, 6), (3, 2), (5, 1), (7, 1), (11, 1), (23, 1),
    (31, 1), (41, 1), (47, 1), (61, 1), (241, 1), (1103, 1),
    (1601, 1), (2161, 1), (2521, 1), (3041, 1), (20641, 1), (23735900452321, 1)
  ]

private def decode (i : ℕ) : ℕ :=
  (factors.foldl (fun (k, d) (p, e) => (k / (e + 1), d * p ^ (k % (e + 1)))) (i, 1)).2

/-- One odd divisor bigger than one in each odd residue class modulo 960. -/
private def seedCodes : List ℕ :=
  [12096, 7, 21, 42, 14, 84, 11718, 28, 4326, 32508, 49, 168,
    3381, 1393, 90090, 336, 91, 63, 8442, 5726, 672, 86604, 35, 1344,
    2058, 1897, 6300, 105, 1190, 4410, 2688, 56, 21651, 175434, 175, 6384,
    2940, 203, 126, 346458, 1400, 13440, 11109, 16142, 32424, 26964, 343, 6153,
    9492, 98, 347424, 11424, 70, 24234, 4746, 1645, 3612, 189, 7105, 345786,
    1512, 679, 399, 172746, 1526, 3234, 22428, 1414, 8190, 11676, 1351, 10752,
    2919, 2870, 9450, 1218, 1603, 357, 177534, 1862, 210, 588, 112, 172074,
    173418, 172417, 11508, 3423, 4417, 28350, 630, 2695, 10857, 8106, 434, 546,
    18900, 154, 86142, 11256, 9415, 8232, 693, 182, 174090, 6132, 86359, 2751,
    378, 511, 2898, 258216, 10780, 3402, 25578, 133, 344568, 1365, 938, 4830,
    5376, 5593, 5397, 87570, 5390, 11550, 252, 5495, 1050, 345534, 5425, 11634,
    8757, 10927, 11340, 11802, 5467, 3465, 798, 350, 6048, 174888, 5411, 714,
    7434, 7063, 3192, 2877, 1477, 7518, 8064, 3577, 2709, 88746, 5551, 1008,
    11760, 77, 5502, 7770, 2737, 88872, 21525, 10766, 1386, 21588, 5719, 777,
    1890, 1183, 420, 21672, 196, 86478, 10122, 3073, 86520, 21567, 266, 7098,
    22176, 1519, 903, 86058, 686, 1596, 86268, 406, 172410, 174174, 6727, 86184,
    147, 11599, 2478, 86352, 763, 1575, 21630, 931, 5586, 34944, 1421, 87360,
    10920, 5761, 172284, 483, 11683, 22974, 3570, 1358, 819, 2730, 10759, 8148,
    1176, 371, 172830, 173754, 469, 2856, 2835, 9457, 11592, 756, 1225, 1785,
    5754, 1610, 86436, 32256, 364, 462, 12012, 9751, 11970, 735, 86282, 11928,
    344064, 217, 344085, 344106, 224, 344148, 5628, 119, 1680, 6846, 172081, 344232,
    4095, 602, 14280, 2982, 301, 1869, 1428, 5635, 344736, 14112, 245, 345408,
    346122, 1687, 8568, 344169, 11102, 2142, 1092, 637, 8085, 24906, 2702, 4284,
    172536, 1043, 4368, 2394, 8113, 11844, 1701, 1813, 6762, 5670, 553, 3549,
    3486, 308, 3360, 177576, 161, 174762, 32844, 1435, 11088, 1029, 5642, 1722,
    86016, 889, 1533, 22218, 86030, 966, 10836, 700, 177786, 87486, 1561, 22344,
    5523, 1274, 7854, 3444, 1694, 3003, 87444, 86366, 21504, 8904, 2758, 21546,
    22890, 385, 13776, 3255, 518, 11004, 4200, 728, 1449, 1764, 644, 2772,
    6552, 10787, 1638, 9534, 3409, 6636, 1407, 4081, 23562, 8400, 140, 21609,
    344442, 3038, 24192, 6216, 1372, 9408, 176106, 4375, 504, 10773, 10850, 174426,
    11466, 5383, 1911, 5418, 3535, 5460, 344316, 5404, 7056, 1470, 1820, 5544,
    441, 6769, 26250, 5712, 5677, 5439, 3066, 259, 86226, 11172, 4060, 6720,
    33096, 1057, 924, 5481, 173509, 9786, 6468, 3367, 1113, 4242, 8078, 3654,
    177912, 3094, 9744, 14364, 10934, 22092, 231, 854, 345450, 294, 1442, 3045,
    4116, 5474, 8736, 172200, 2723, 1974, 1806, 805, 16464, 5565, 1729, 13692,
    882, 86023, 22197, 1554, 896, 86100, 16212, 1540, 2814, 23646, 721, 16128,
    4389, 87409, 4074, 1848, 3031, 861, 172158, 1022, 26880, 3528, 707, 177450,
    28266, 1484, 21756, 4053, 5894, 173502, 24864, 8071, 3087, 1134, 847, 5922,
    13524, 2716, 22302, 4158, 4039, 1260, 6783, 5558, 87402, 3024, 1015, 8127,
    87906, 86114, 1932, 840, 455, 4032, 13608, 5509, 5880, 567, 16226, 87738
  ]

private def seed (i : Fin 480) : ℕ := decode seedCodes[i.val]!

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The kernel reduces the finite table and checks its arithmetic.
private theorem check_seed : ∀ i : Fin 480,
    2 ≤ seed i ∧ seed i ≤ 10 ^ 11 ∧ seed i % 960 = 2 * i.val + 1 ∧
      seed i ∣ Nat.fastFib 240 := by
  decide +kernel

private theorem odd_seed (n : ℕ) (hn : n % 2 = 1) :
    ∃ d : ℕ, oddGood n d := by
  let r := n % 960
  let i : Fin 480 := ⟨r / 2, by dsimp [r]; omega⟩
  obtain ⟨h2, hb, hr, hf⟩ := check_seed i
  apply start_odd hn (Nat.fastFib_eq 240 ▸ hf) h2 hb
  change n % 960 = seed i % 960
  rw [hr]
  dsimp [i, r]
  omega

/-- The row for each residue encodes divisors whose intervals cover the middle range. -/
private def middleCodes : List (List ℕ) :=
  [[6122, 35278, 726723], [86898, 377874, 974568], [129025, 227347, 1311745],
    [8491, 154574, 870835], [24866, 270356, 1124216], [3339, 227367, 1130703],
    [45753, 369825, 875582], [45024, 399210, 1055922], [4539, 223527, 794013],
    [88879, 78169, 839552], [6280, 101620, 1311766], [13818, 270900, 1162812],
    [7408, 61210, 878110], [12348, 301980, 1140636], [3823, 31543, 1122031],
    [11620, 537838, 831376], [172456, 140286, 990784], [88830, 265776, 1120770],
    [14120, 188798, 1062195], [44478, 393918, 683676], [4769, 451817, 1081691],
    [177457, 131516, 766934], [91477, 199879, 915559], [48552, 483840, 1231272],
    [344410, 351893, 954971], [6321, 57687, 1220457], [344317, 105841, 728029],
    [173425, 31381, 1041110], [45026, 69428, 601904], [11340, 520842, 759822],
    [86423, 435989, 1046627], [48720, 124026, 1219092], [48389, 31505, 869531],
    [172333, 133364, 792680], [4327, 395263, 759907], [86877, 363027, 757785],
    [86242, 438321, 889240], [345492, 117264, 994686], [44479, 140701, 953695],
    [344323, 266623, 1131788], [2418, 361224, 729270], [53802, 438564, 850122],
    [26930, 391532, 1063161], [174888, 398244, 1061928], [11552, 53594, 894770],
    [88774, 349265, 1228780], [11635, 353389, 1067557], [12810, 134148, 1126734],
    [43229, 219211, 959720], [7434, 226632, 664524], [344212, 371764, 1125706],
    [4333, 62342, 910700], [8318, 231506, 794558], [8568, 237468, 1083768],
    [11187, 226227, 512037], [45885, 121191, 825783], [6933, 227265, 911697],
    [86534, 266378, 925862], [9451, 360781, 727021], [4410, 52794, 1034334, 1374744],
    [6918, 186391, 1134373], [24402, 454944, 767634], [7225, 201895, 955837],
    [46375, 523502, 1206835], [6894, 473219, 766464], [14805, 191709, 761775],
    [4544, 189897, 916028], [176064, 51030, 686826], [12224, 39776, 808544],
    [346766, 191576, 1055012], [12454, 363028, 1207900], [86562, 104034, 841638],
    [344165, 121642, 831022], [8316, 41076, 1059576], [86815, 104287, 1050463],
    [44464, 131362, 1084678], [6848, 111932, 1046138], [7476, 201012, 889140],
    [6308, 441225, 1047285], [2394, 19740, 588378, 1371384], [5781, 189699, 890468],
    [7147, 540337, 665210], [12307, 358639, 808627], [18816, 475944, 727062],
    [174771, 260031, 874876], [344295, 262563, 751737], [174889, 41833, 814465],
    [32270, 443695, 709562], [16173, 137511, 1229091], [345450, 219534, 665196],
    [5916, 191087, 1010724], [3906, 264390, 951384], [88874, 73418, 679982],
    [173474, 141260, 1102423], [344779, 152083, 889267], [5985, 527121, 683697],
    [21893, 145165, 664915], [22554, 560784, 765786], [4495, 527689, 1122703],
    [11305, 191149, 765044], [87425, 261935, 666395], [344484, 70518, 1050084],
    [6861, 153350, 822249], [16800, 473928, 1215858], [43851, 400599, 1124763],
    [1967, 311836, 886277], [6301, 199837, 679645], [90048, 439488, 1127616],
    [11188, 119800, 1217841], [4746, 351246, 502446, 1372140], [172810, 359584, 1140028],
    [22309, 101857, 765541], [4456, 99294, 809807], [16464, 62118, 791490],
    [13539, 105344, 746859], [23541, 261891, 1213065], [11594, 436844, 757388],
    [3878, 363139, 876134], [22975, 302527, 1141183], [7098, 96222, 756798],
    [11462, 150811, 760952], [27552, 153636, 1253280], [175393, 143179, 965035],
    [129031, 265202, 1231783], [46034, 73586, 875912], [44541, 478485, 907809],
    [4880, 264993, 792716], [44562, 390894, 840882], [2399, 527062, 682128],
    [16184, 379687, 992306], [13630, 518050, 766942], [91476, 53592, 830970],
    [2529, 52978, 1291684], [22428, 101976, 682584], [172495, 357295, 915727],
    [173446, 186466, 807359], [344193, 361665, 1060839], [45822, 222768, 1066170],
    [96776, 208335, 1100079], [11676, 72030, 762426], [11279, 358577, 823685],
    [88039, 203000, 953372], [3655, 434365, 800605], [91560, 77448, 954828],
    [86203, 205811, 804439], [4893, 100695, 744555], [6553, 559609, 916903],
    [7441, 135002, 751478], [5042, 539030, 761756], [9450, 351918, 916776],
    [43289, 353333, 792443], [7224, 454356, 681702], [13611, 265149, 916863],
    [86317, 121345, 880033], [7477, 69091, 1212667], [182805, 269703, 1057665],
    [8416, 274269, 1130656], [4578, 435120, 1098804], [11257, 133183, 740671, 1374493],
    [88802, 39998, 888272], [8132, 518181, 1292955], [7560, 368886, 920010],
    [1982, 301526, 1251272], [8904, 444192, 1226316], [107522, 117098, 1041560],
    [21917, 192262, 766612], [88873, 527269, 794473], [174048, 473802, 1161930],
    [9418, 367391, 908092], [4494, 560490, 643692], [43534, 69028, 1212562],
    [344449, 267547, 1077769], [182786, 188792, 745880], [13776, 521724, 343224],
    [13616, 103041, 661179], [24549, 106365, 886893], [3281, 78293, 724338],
    [43526, 302533, 1051778], [345451, 186733, 793549], [173502, 69594, 898044],
    [11034, 187063, 954487], [9576, 287616, 1216740], [177493, 141877, 973813],
    [6944, 370447, 973483], [13779, 100677, 686955], [8463, 42357, 960477],
    [44024, 112575, 1080255], [346794, 69426, 1082340], [23522, 439490, 956258],
    [182791, 180026, 1247666], [86794, 99268, 682270], [346836, 364308, 894306],
    [10891, 137274, 1084620], [6552, 40614, 879270], [9493, 53383, 810559],
    [86464, 261359, 880439], [7436, 133520, 766922], [172830, 101850, 1130430],
    [172544, 181329, 970628], [23226, 203070, 1084734], [86250, 134970, 601716],
    [43477, 180061, 912793], [344485, 141541, 955123], [45864, 358386, 1131648],
    [87453, 264910, 1212675], [173565, 264621, 665931], [182785, 390349, 708247],
    [9457, 400687, 808598], [1896, 517907, 907500], [11592, 518154, 579180, 1374156],
    [174756, 228558, 761244], [344820, 116592, 1145172], [6302, 379094, 958526],
    [13573, 227276, 1216460], [90049, 133939, 824965], [14133, 528297, 759297],
    [6233, 362981, 342695], [7728, 192318, 762804], [13609, 133771, 1208299],
    [172802, 262598, 682430], [4307, 105107, 761021], [89376, 473508, 798252],
    [11271, 237350, 830859], [182784, 186102, 807912], [11596, 113951, 813126],
    [24304, 187138, 1044953], [16465, 153469, 965077], [47040, 454314, 717654],
    [21772, 527109, 1211331], [13608, 29358, 907242, 1364874], [22366, 528256, 822298],
    [7483, 74263, 808549], [11595, 189087, 757137], [344568, 362040, 965076],
    [7106, 123747, 1129269], [87045, 266889, 1098279], [7100, 103322, 990656],
    [86282, 36806, 746438], [7099, 200635, 888763], [4830, 354270, 1042398]]

private def row (i : Fin 240) : List ℕ := middleCodes[i.val]!.map decode

private def extend : ℕ → List ℕ → ℕ
  | lo, [] => lo
  | lo, d :: ds =>
    if d ≤ (lo + 1) * (lo + 1) then extend (max lo (d - 1)) ds else extend lo ds

private theorem extend_spec {n : ℕ} (ds : List ℕ) (lo : ℕ)
    (hl : lo < n) (hu : n ≤ extend lo ds) :
    ∃ d ∈ ds, n < d ∧ d ≤ n * n := by
  induction ds generalizing lo with
  | nil => simp only [extend] at hu; omega
  | cons d ds ih =>
    by_cases hd : d ≤ (lo + 1) * (lo + 1)
    · simp only [extend, if_pos hd] at hu
      by_cases hw : n < d
      · exact ⟨d, List.mem_cons_self, hw, hd.trans (Nat.mul_le_mul (by omega) (by omega))⟩
      · obtain ⟨v, hv, hv'⟩ := ih (max lo (d - 1)) (by omega) hu
        exact ⟨v, List.mem_cons_of_mem _ hv, hv'⟩
    · simp only [extend, if_neg hd] at hu
      obtain ⟨v, hv, hv'⟩ := ih lo hl hu
      exact ⟨v, List.mem_cons_of_mem _ hv, hv'⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The kernel reduces the finite table and checks its arithmetic.
private theorem check_middle : ∀ i : Fin 240, cap - 1 ≤ extend 4095 (row i) ∧
    (row i).all (fun d => decide (d % 240 = i.val ∧ d ∣ Nat.fastFib 240)) = true := by
  decide +kernel

private theorem middle (n : ℕ) (hl : 4096 ≤ n) (hu : n < cap) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) ∧ m + n ∣ Nat.fib m := by
  let i : Fin 240 := ⟨n % 240, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hle, ha⟩ := check_middle i
  obtain ⟨d, hm, hnd, hdn⟩ := extend_spec (row i) 4095 (by omega)
    ((show n ≤ cap - 1 by omega).trans hle)
  obtain ⟨hr, hf⟩ := of_decide_eq_true (List.all_eq_true.mp ha _ hm)
  have hc : n ≡ d [MOD 240] := hr.symm
  exact from_divisor hnd hdn
    ((Nat.fastFib_eq 240 ▸ hf).trans (Nat.fib_dvd _ _ ((Nat.modEq_iff_dvd' hnd.le).mp hc)))

/-- Each small input has a witness in this list of indices. -/
private def candidates : List ℕ :=
  [720, 1080, 840, 360, 2160, 1680, 1440, 1800, 1260, 4200, 3360, 2880, 5760,
    1320, 2400, 1890, 504, 1980, 2100, 540, 1512, 630, 2640, 120, 1200, 420,
    1620, 600, 480, 1008, 1050, 2016, 3060, 252, 810, 270, 660, 560, 1400,
    1350, 210, 792, 1170, 1140, 648, 1540, 1920, 1848, 960, 1296, 2730, 1638,
    2772, 168, 280, 864, 1300, 180, 440, 900, 768, 1020, 1728, 48, 264,
    780, 700, 980, 240, 144, 756, 990, 1152, 1560, 1056, 1764, 3990, 1792,
    2040, 2646, 1710, 72, 342, 612, 924, 2080, 1110, 2430, 1408, 1944, 216,
    336, 300, 432, 140, 126, 384, 450, 162, 468, 624, 12, 128, 294,
    936, 690, 728, 760, 816, 621, 1380, 1672, 1824, 1632, 1785, 1254, 2112,
    3256, 848, 2244, 30, 100, 80, 528, 672, 228, 576, 112, 27, 352,
    1176, 28, 44, 570, 102, 147, 750, 444, 16, 64, 392, 704, 340,
    208, 315, 460, 1104, 896, 513, 476, 888, 930, 544, 1188, 1404, 524,
    666, 1044, 1656, 261, 2946, 1287, 1250, 1092, 1640, 2130, 1608, 1494, 2191,
    564, 3712, 2718, 3066, 855, 1600, 580, 459, 776, 1107, 1194, 494, 2790,
    2860, 1614, 1196, 1650, 3744, 1548, 1956, 1554, 915, 1988, 1599, 2496, 1407,
    2528
  ]

private def valid (n m : ℕ) : Bool :=
  decide (0 < m ∧ m ≤ n * (n - 1) ∧ (m + n) ∣ Nat.fastFib m)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The kernel reduces the finite table and checks its arithmetic.
private theorem check_small : ∀ i : Fin 4096, 0 < i.val →
    i.val ∉ ({1, 2, 3, 9} : Finset ℕ) → candidates.any (valid i.val) = true := by
  decide +kernel

private theorem small (n : ℕ) (hn : 0 < n) (hlt : n < 4096)
    (hne : n ∉ ({1, 2, 3, 9} : Finset ℕ)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) ∧ m + n ∣ Nat.fib m := by
  obtain ⟨m, _, h⟩ := List.any_eq_true.mp (check_small ⟨n, hlt⟩ hn hne)
  exact ⟨m, by simpa only [valid, decide_eq_true_eq, Nat.fastFib_eq] using h⟩

end OffsetFib

theorem solution : OMA.R_oeis_a248593_R1.H2 := by
  intro n hn hne
  by_cases hsmall : n < 4096
  · exact OffsetFib.small n hn hsmall hne
  by_cases hmid : n < OffsetFib.cap
  · exact OffsetFib.middle n (by omega) hmid
  obtain ⟨a, u, hu, rfl⟩ := OffsetFib.split_two n hn
  obtain ⟨d, hd⟩ := OffsetFib.odd_seed u hu
  obtain ⟨v, hv, hb, hf⟩ := OffsetFib.scale_odd (a := a) hd (by omega) (by omega)
  exact OffsetFib.from_divisor hv hb hf
end Sol_1
theorem OMA.solution : type_of% @OMA.S_oeis_a248593.main :=
  OMA.R_oeis_a248593_R1.main Sol_0.solution Sol_1.solution
