import FormalConjectures.OEIS.«223086»

-- Reduction OeisA223086.conjecture.R2
-- Credit: @Zihanbubu
-- Uses: #59936 (kyka776, inverse branches), #1930305 (SudoMichel, small cycles and ratio).
/-!
Two different one-sided statistics suffice. We use a forward base-2 cylinder
and a backward base-3 transition (an odd value divisible by 3).
The good prefix lengths need not coincide. On a cycle, however, each bound
passes to the exact period. The two counts then partition all even departures.
Their sum forces expansion by a rational certificate, without any limit theorem.
Neither hypothesis asserts a return bound, or assumes a random orbit.
-/
namespace OMA.R_OeisA223086_conjecture_R2

open OeisA223086 Function Finset

def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    7 * n ≤ 30 * ∑ i ∈ range n, (if (step^[i] 64) % 4 = 0 then 1 else 0)

def H2 : Prop :=
  let back := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    19 * n ≤ 90 * ∑ i ∈ range n, (if (back^[i] 64) % 6 = 3 then 1 else 0)

lemma period_transfer (u : ℕ → ℕ) (p a b : ℕ) (hp : 0 < p)
    (hu : ∀ i, u i ≤ 1) (per : ∀ i, u (p+i) = u i)
    (hits : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ a*n ≤ b * ∑ i ∈ range n, u i) :
    a*p ≤ b * ∑ i ∈ range p, u i := by
  let S := fun n => ∑ i ∈ range n, u i
  have block (q r : ℕ) : S (p*q+r) = q*S p + S r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, show p*q+p+r = p+(p*q+r) by omega]
      have shift (t : ℕ) : S (p+t) = S p + S t := by
        unfold S
        rw [sum_range_add]
        simp only [per]
      rw [shift, ih, Nat.succ_mul]
      omega
  by_contra! bad
  obtain ⟨n,hn,h⟩ := hits (p*(b*p+1))
  let q := n / p
  let r := n % p
  have split : p*q+r = n := Nat.div_add_mod n p
  have hr : r < p := Nat.mod_lt n hp
  have hq : b*p+1 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact hn)
  have small : S r ≤ p := calc
    S r ≤ ∑ _i ∈ range r, (1 : ℕ) := sum_le_sum fun i _ => hu i
    _ ≤ p := by simpa using hr.le
  change a*n ≤ b*S n at h
  rw [← split, block] at h
  change b*S p < a*p at bad
  have aux := Nat.mul_le_mul_left q (Nat.succ_le_of_lt bad)
  nlinarith only [h, aux, hq, Nat.mul_le_mul_left b small, Nat.zero_le (a*r)]

lemma backwards_sum (g : ℕ → ℕ) (left : LeftInverse g step) (v : ℕ → ℕ)
    (n : ℕ) : (∑ i ∈ range n, v (g^[i] (step^[n] 64))) =
      ∑ i ∈ range n, v (step (step^[i] 64)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', sum_range_succ, iterate_succ_apply' step]
    simp only [iterate_succ_apply g, left _, iterate_zero_apply, ih]

lemma floor_bound (inj : Injective step) (i : ℕ) : 8 ≤ step^[i] 64 := by
  by_contra! h
  have small (x : ℕ) (hx : x < 8) : step^[10] x = x := by
    interval_cases x <;> decide
  have e := small _ h
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply] at e
  have no : step^[10] 64 ≠ 64 := by decide
  exact no (inj.iterate i e)

lemma growth (inj : Injective step) (n : ℕ) :
    64 * (8/11 : ℚ)^n * (33/16 : ℚ)^(∑ i ∈ range n,
      (if step^[i] 64 % 2 = 0 then 1 else 0 : ℕ)) ≤ (step^[n] 64 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ, pow_add (33/16 : ℚ), iterate_succ_apply' step]
    let x := step^[n] 64
    have hx : 8 ≤ x := floor_bound inj n
    by_cases he : x % 2 = 0
    · rw [if_pos he, pow_one]
      have eq : 2 * step x = 3*x := by unfold step; rw [if_pos he]; omega
      have er : 2 * (step x : ℚ) = 3 * (x : ℚ) := by exact_mod_cast eq
      unfold x at er
      linarith only [er, ih]
    · rw [if_neg he, pow_zero]
      have le : 8 * x ≤ 11 * step x := by unfold step; split_ifs <;> omega
      have er : 8 * (x : ℚ) ≤ 11 * (step x : ℚ) := by exact_mod_cast le
      unfold x at er
      linarith only [er, ih]

lemma no_high_period (inj : Injective step) (p : ℕ) (hp : 0 < p)
    (ret : step^[p] 64 = 64)
    (high : 4*p ≤ 9 * ∑ i ∈ range p, (if step^[i] 64 % 2 = 0 then 1 else 0 : ℕ)) :
    False := by
  let E := ∑ i ∈ range p, (if step^[i] 64 % 2 = 0 then 1 else 0 : ℕ)
  have h := growth inj p
  rw [ret] at h
  have h1 : (8/11 : ℚ)^p * (33/16 : ℚ)^E ≤ 1 := by
    unfold E
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have h9 := pow_le_pow_left₀ (by positivity) h1 9
  have bad : 1 < ((8/11 : ℚ)^p * (33/16 : ℚ)^E)^9 := calc
    1 < ((8/11 : ℚ)^9 * (33/16 : ℚ)^4)^p := one_lt_pow₀ (by norm_num) hp.ne'
    _ ≤ _ := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 9 p]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (show 4*p ≤ E*9 by rw [Nat.mul_comm E]; exact high)) (by positivity)
  exact (not_lt_of_ge (by simpa using h9)) bad

theorem main : H1 → H2 → type_of% @OeisA223086.conjecture := by
  intro hf hb i j hi hj he
  let g := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  have left : LeftInverse g step := by
    intro x
    unfold g step
    split_ifs <;> omega
  have no (p : ℕ) (hp : 0 < p) (ret : step^[p] 64 = 64) : False := by
    have back : g^[p] 64 = 64 := by
      have t := left.iterate p 64
      rw [ret] at t
      exact t
    let A := fun x : ℕ => if x % 4 = 0 then 1 else 0
    let B := fun x : ℕ => if x % 6 = 3 then 1 else 0
    have ha := period_transfer (fun i => A (step^[i] 64)) p 7 30 hp
      (by intro i; unfold A; split <;> omega)
      (by intro i; rw [Nat.add_comm, iterate_add_apply, ret]) hf
    have hb' := period_transfer (fun i => B (g^[i] 64)) p 19 90 hp
      (by intro i; unfold B; split <;> omega)
      (by intro i; rw [Nat.add_comm, iterate_add_apply, back]) hb
    have rev := backwards_sum g left B p
    rw [ret] at rev
    rw [rev] at hb'
    have parts (x : ℕ) : (if x % 2 = 0 then 1 else 0 : ℕ) = A x + B (step x) := by
      unfold A B step
      split_ifs <;> omega
    apply no_high_period left.injective p hp ret
    simp_rw [parts, sum_add_distrib]
    omega
  change step^[i-1] 64 = step^[j-1] 64 at he
  have ordered (m n : ℕ) (lt : m < n) (e : step^[m] 64 = step^[n] 64) : False := by
    rw [show n = m + (n-m) by omega, iterate_add_apply] at e
    exact no (n-m) (by omega) (left.injective.iterate m e.symm)
  rcases lt_trichotomy (i-1) (j-1) with lt|eq|gt
  · exact (ordered _ _ lt he).elim
  · omega
  · exact (ordered _ _ gt he.symm).elim

end OMA.R_OeisA223086_conjecture_R2
