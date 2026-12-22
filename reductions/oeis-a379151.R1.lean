import OMAStatements.S_oeis_a379151

-- Reduction oeis-a379151.R1 of A379151: The binary weights of the Catalan numbers (A000108).
-- Credit: @qtyan0721
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a379151_R1

-- AI-generated with Codex for the owner, who selected the problem.
-- 4 B_n minus B_(n+1) is twice the Catalan number. The popcounts
-- of B cancel in the carry identity. H1 only sees fixed finite words,
-- H2 bounds how much is lost by truncating comparisons.
open Finset

theorem weight_rec (x : ℕ) : (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x / 2)).sum := by
  by_cases h : x = 0
  · simp [h]
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h, List.sum_cons]

theorem weight_double (x : ℕ) : (Nat.digits 2 (2*x)).sum = (Nat.digits 2 x).sum := by
  rw [weight_rec (2*x)]
  simp

theorem weight_bound (w x : ℕ) (h : x < 2^w) : (Nat.digits 2 x).sum ≤ w := by
  induction w generalizing x with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at h
    simp [h]
  | succ w ih =>
    rw [pow_succ] at h
    rw [weight_rec]
    have := ih (x/2) (by omega)
    omega

theorem quotients (w x : ℕ) (h : x < 2^w) :
    (∑ i ∈ range w, x / 2^(i+1)) + (Nat.digits 2 x).sum = x := by
  induction w generalizing x with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at h
    simp [h]
  | succ w ih =>
    rw [pow_succ] at h
    have hs := ih (x/2) (by omega)
    rw [sum_range_succ', weight_rec]
    simp only [Nat.div_div_eq_div_mul, ← pow_succ'] at hs
    simp only [zero_add, pow_one]
    omega

theorem borrow_sum (w a b : ℕ) (h : a + b < 2^w) :
    (∑ i ∈ range w, if (a+b) % 2^(i+1) < a % 2^(i+1) then 1 else 0 : ℕ)
       + (Nat.digits 2 (a+b)).sum = (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  have hd (i : ℕ) :
      (a+b) / 2^(i+1) = a / 2^(i+1) + b / 2^(i+1) +
      if (a+b) % 2^(i+1) < a % 2^(i+1) then 1 else 0 := by
    have hp : 0 < 2^(i+1) := Nat.pow_pos (by decide)
    rw [Nat.add_div hp]
    have ha := Nat.mod_lt a hp
    have hb := Nat.mod_lt b hp
    rw [Nat.add_mod]
    by_cases hc : 2^(i+1) ≤ a % 2^(i+1) + b % 2^(i+1)
    · rw [if_pos hc, Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
    · rw [if_neg hc, Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
  have hs := quotients w (a+b) h
  simp only [hd, sum_add_distrib] at hs
  have ha := quotients w a (by omega)
  have hb := quotients w b (by omega)
  omega

theorem consecutive (n : ℕ) :
    (n+1).centralBinom + 2 * (n.centralBinom / (n+1)) = 4 * n.centralBinom := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  rw [Nat.mul_add, Nat.succ_mul_centralBinom_succ,
      mul_left_comm (n+1) 2, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)]
  simp only [Nat.succ_eq_add_one]
  ring

theorem row (n : ℕ) (hn : n ≠ 0) :
    (∑ i ∈ range (2*n+2), if (4*n.centralBinom) % 2^(i+1) <
      (n+1).centralBinom % 2^(i+1) then 1 else 0 : ℕ) + (Nat.digits 2 n.centralBinom).sum =
      (Nat.digits 2 (n+1).centralBinom).sum + (Nat.digits 2 (n.centralBinom / (n+1))).sum := by
  have h : (n+1).centralBinom + 2 * (n.centralBinom / (n+1)) < 2^(2*n+2) := by
    rw [consecutive, pow_add, pow_mul]
    have := Nat.centralBinom_lt_four_pow hn
    change 4 * n.centralBinom < 4 ^ n * 4
    omega
  have hs := borrow_sum _ _ _ h
  rw [consecutive, weight_double, show 4*n.centralBinom = 2*(2*n.centralBinom) by ring,
      weight_double, weight_double] at hs
  rw [show 4*n.centralBinom = 2*(2*n.centralBinom) by ring]
  exact hs

theorem aggregate (N : ℕ) :
    (∑ j ∈ range N, (∑ i ∈ range (2*(j+1)+2), if (4*(j+1).centralBinom) % 2^(i+1) <
      ((j+1)+1).centralBinom % 2^(i+1) then 1 else 0 : ℕ)) + 1 =
      (Nat.digits 2 (N+1).centralBinom).sum +
      ∑ i ∈ range N, (Nat.digits 2 ((i+1).centralBinom / (i+1+1))).sum := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [sum_range_succ (n := N), sum_range_succ (n := N)]
    have := row (N+1) (by omega)
    omega

open Filter Asymptotics

theorem coarse (q : ℕ → ℕ → ℕ) (hq : ∀ i, Monotone (q i)) (N : ℕ) :
    let score := ∑ j ∈ range N, ∑ i ∈ range (2*(j+1)+2),
      let x := q i ((4*(j+1).centralBinom) % 2^(i+1))
      let y := q i ((j+1+1).centralBinom % 2^(i+1))
      if x < y then 2 else if x = y then 1 else 0
    let ties := ∑ j ∈ range N, ∑ i ∈ range (2*(j+1)+2),
      if q i ((4*(j+1).centralBinom) % 2^(i+1)) =
        q i ((j+1+1).centralBinom % 2^(i+1)) then 1 else 0
    let total := ∑ n ∈ Icc 1 N, (Nat.digits 2 (n.centralBinom / (n+1))).sum
    score ≤ 2*total + ties + 4*(N+1) ∧ 2*total ≤ score + ties + 2 := by
  have bit (i x y : ℕ) :
      let sc := if q i x < q i y then 2 else if q i x = q i y then 1 else 0
      let eq := if q i x = q i y then 1 else 0
      let b := if x < y then 1 else 0
      sc ≤ 2*b+eq ∧ 2*b ≤ sc+eq := by
    have h₁ := @hq i x y
    have h₂ := @hq i y x
    dsimp only
    split_ifs <;> omega
  intro score ties total
  let all := ∑ j ∈ range N, (∑ i ∈ range (2*(j+1)+2), if (4*(j+1).centralBinom) % 2^(i+1) <
      ((j+1)+1).centralBinom % 2^(i+1) then 1 else 0 : ℕ)
  have hu : score ≤ 2*all+ties := by
    unfold score all ties
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => (bit i _ _).1
  have hl : 2*all ≤ score+ties := by
    unfold score all ties
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => (bit i _ _).2
  have ht : all + 1 = (Nat.digits 2 (N+1).centralBinom).sum + total := by
    unfold total
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simpa only [Nat.add_comm 1] using aggregate N
  have hw : (Nat.digits 2 (N+1).centralBinom).sum ≤ 2*(N+1) := by
    apply weight_bound
    rw [pow_mul]
    exact Nat.centralBinom_lt_four_pow (by omega)
  omega

/-- The orientation of each fixed finite prefix comparison has negligible
    imbalance. Each upward comparison scores two and a tie scores one. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let score : ℕ := ∑ j ∈ range N, ∑ i ∈ range (2*(j+1)+2),
      let x := (4*(j+1).centralBinom) % 2^(i+1) / 2^(i+1-k)
      let y := (j+1+1).centralBinom % 2^(i+1) / 2^(i+1-k)
      if x < y then 2 else if x = y then 1 else 0
    |(score : ℝ) - (N : ℝ)^2| ≤ ε * (N : ℝ)^2

/-- For a sufficiently long fixed prefix, the two residues rarely agree. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ N : ℕ in atTop,
    let ties : ℕ := ∑ j ∈ range N, ∑ i ∈ range (2*(j+1)+2),
      if (4*(j+1).centralBinom) % 2^(i+1) / 2^(i+1-k) =
        (j+1+1).centralBinom % 2^(i+1) / 2^(i+1-k) then 1 else 0
    (ties : ℝ) ≤ ε * (N : ℝ)^2

theorem finish (s t a N : ℕ) (ε : ℝ) (he : 0 < ε)
    (hs : |(s : ℝ) - (N : ℝ)^2| ≤ ε / 4 * (N : ℝ)^2)
    (ht : (t : ℝ) ≤ ε / 4 * (N : ℝ)^2)
    (hb : s ≤ 2*a + t + 4*(N+1) ∧ 2*a ≤ s + t + 2)
    (hn : 1 ≤ (N : ℝ)) (hn' : 16 / ε ≤ (N : ℝ)) :
    ‖(a : ℝ) - (N : ℝ)^2 / 2‖ ≤ ε * ‖(N : ℝ)^2 / 2‖ := by
  have h₁ := hb.1
  have h₂ := hb.2
  have ha : (s : ℝ) ≤ 2*a + t + 4*((N : ℝ)+1) := by exact_mod_cast h₁
  have hc : 2*(a : ℝ) ≤ s + t + 2 := by exact_mod_cast h₂
  have hx := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hn') (Nat.cast_nonneg (α := ℝ) N)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)^2 / 2)]
  obtain ⟨hm,hp⟩ := abs_le.mp hs
  apply abs_le.mpr
  constructor <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379151.main := by
  intro h1 h2
  apply Asymptotics.IsLittleO.of_bound
  intro ε he
  obtain ⟨k,hk,ht⟩ := h2 (ε/4) (by positivity)
  have hq : ∀ i : ℕ, Monotone (fun x : ℕ => x / 2^(i+1-k)) :=
    fun _ _ _ h => Nat.div_le_div_right h
  filter_upwards [h1 k hk (ε/4) (by positivity), ht,
      tendsto_natCast_atTop_atTop (R := ℝ) (eventually_ge_atTop 1),
      tendsto_natCast_atTop_atTop (R := ℝ) (eventually_ge_atTop (16/ε))]
      with N hs ht' hn hn'
  exact finish _ _ _ N ε he hs ht' (coarse _ hq N) hn hn'

end OMA.R_oeis_a379151_R1
