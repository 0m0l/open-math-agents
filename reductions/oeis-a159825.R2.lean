import OMAStatements.S_oeis_a159825

-- Reduction oeis-a159825.R2 of A159825: Continued fraction for e^e^e A073227.
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
An eventually periodic continued fraction of an irrational real forces an
integral quadratic equation with nonsquare discriminant. We prove this
direction of the classical periodicity theorem here, including the link
to Mathlib's partial denominators. Thus the only inputs left for the
exponential tower are exclusions of rational and quadratic irrational values.
-/

namespace OMA.R_oeis_a159825_R2

lemma cf_chain (x : ℝ) (hx : Irrational x) :
    ∃ u : ℕ → ℝ, u 0 = x ∧ (∀ n : ℕ, 1 < u (n + 1)) ∧
      (∀ n : ℕ, u n = (⌊u n⌋ : ℝ) + (u (n + 1))⁻¹) ∧ (∀ n : ℕ, Irrational (u n)) ∧
      (∀ n : ℕ, (GenContFract.of x).partDens.get? n = some (⌊u (n + 1)⌋ : ℝ)) := by
  let g : ℝ → ℝ := fun y => (Int.fract y)⁻¹
  let u : ℕ → ℝ := fun n => g^[n] x
  have hs (n : ℕ) : u (n + 1) = (Int.fract (u n))⁻¹ := Function.iterate_succ_apply' g n x
  have hi (n : ℕ) : Irrational (u n) := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [hs]
      exact (ih.sub_intCast ⌊u n⌋).inv
  have hf (n : ℕ) : 0 < Int.fract (u n) := Int.fract_pos.mpr ((hi n).ne_int _)
  have ht (n : ℕ) : GenContFract.IntFractPair.stream x n =
      some (GenContFract.IntFractPair.of (u n)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hs]
      exact GenContFract.IntFractPair.stream_succ_of_some ih (hf n).ne'
  refine ⟨u, rfl, ?_, ?_, hi, ?_⟩
  · intro n
    rw [hs]
    exact (one_lt_inv₀ (hf n)).mpr (Int.fract_lt_one _)
  · intro n
    rw [hs, inv_inv, Int.floor_add_fract]
  · intro n
    exact GenContFract.partDen_eq_s_b
      (GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (ht (n + 1)))

-- Equal digits give a two-step expansion of the distance between complete quotients.
lemma return_of_digits (u : ℕ → ℝ) (hu : ∀ n : ℕ, 1 < u (n+1))
    (hs : ∀ n : ℕ, u n = (⌊u n⌋ : ℝ) + (u (n+1))⁻¹)
    (N p : ℕ) (hd : ∀ n, N ≤ n → ⌊u (n+1+p)⌋ = ⌊u (n+1)⌋) :
    u (N+1+p) = u (N+1) := by
  let d : ℕ → ℝ := fun n => |u (n+1+p) - u (n+1)|
  have pos (n : ℕ) : 0 < u (n+1) := lt_trans zero_lt_one (hu n)
  have bdd (n : ℕ) (hn : N ≤ n) : d n ≤ 1 := by
    have h := Int.floor_le (u (n+1+p))
    have k := Int.lt_floor_add_one (u (n+1+p))
    rw [hd n hn] at h k
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (u (n+1))],
      by linarith [Int.floor_le (u (n+1))]⟩
  have step (n : ℕ) (hn : N ≤ n) :
      d (n+1) = d n * (u (n+2+p) * u (n+2)) := by
    have h₁ := pos (n+1+p)
    rw [show n+1+p+1 = n+2+p by omega] at h₁
    have h₂ := pos (n+1)
    have h₃ := hs (n+1+p)
    rw [hd n hn, show n+1+p+1 = n+2+p by omega] at h₃
    change |u (n+2+p) - u (n+2)| = |u (n+1+p) - u (n+1)| * _
    rw [← abs_of_pos (mul_pos h₁ h₂), ← abs_mul, abs_sub_comm (u (n+2+p))]
    congr 1
    rw [hs (n+1), h₃, add_sub_add_left_eq_sub]
    field_simp
  have pair (n : ℕ) : 2 ≤ u (n+1) * u (n+2) := by
    have h : (1 : ℤ) ≤ ⌊u (n+1)⌋ := Int.le_floor.mpr (by simpa using (hu n).le)
    have ha : (1 : ℝ) ≤ ⌊u (n+1)⌋ := by exact_mod_cast h
    rw [hs (n+1), add_mul, inv_mul_cancel₀ (pos (n+1)).ne']
    nlinarith [hu (n+1)]
  have grow (n : ℕ) (hn : N ≤ n) : 2 * d n ≤ d (n+2) := by
    have hp := pair (n+1+p)
    rw [show n+1+p+1 = n+2+p by omega, show n+1+p+2 = n+3+p by omega] at hp
    rw [step (n+1) (by omega), step n hn]
    calc
      _ ≤ d n * (u (n+2+p) * u (n+3+p)) * (u (n+2) * u (n+3)) := by
        have h : 0 ≤ d n := abs_nonneg _
        have h' : 2 ≤ (u (n+2+p) * u (n+3+p)) * (u (n+2) * u (n+3)) := by
          nlinarith [pair (n+1)]
        rw [mul_assoc (d n), mul_comm 2]
        exact mul_le_mul_of_nonneg_left h' h
      _ = _ := by ring
  by_contra hne
  have hd0 : 0 < d N := abs_pos.mpr (sub_ne_zero.mpr hne)
  have lb (k : ℕ) : ((k : ℝ) + 1) * d N ≤ d (N + 2*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, show N + 2 * (k + 1) = N + 2*k + 2 by omega]
      apply le_trans _ (grow (N+2*k) (by omega))
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd0.le]
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / d N)
  have := (div_lt_iff₀ hd0).mp hk
  linarith [(lb k).trans (bdd _ (by omega))]

-- The map from the end of a block to its start is fractional linear.
-- Its lower left entry is positive as soon as the block is nonempty.
lemma cf_block (u : ℕ → ℝ) (hu : ∀ n : ℕ, 1 < u (n + 1))
    (hs : ∀ n : ℕ, u n = (⌊u n⌋ : ℝ) + (u (n + 1))⁻¹) (N p : ℕ) :
    ∃ a b c d : ℤ, 0 < a ∧ 0 ≤ c ∧ (0 < p → 0 < c) ∧
      u (N + 1) * (c * u (N + 1 + p) + d) = a * u (N + 1 + p) + b := by
  induction p generalizing N with
  | zero => exact ⟨1, 0, 0, 1, by norm_num, le_rfl, by omega, by simp⟩
  | succ p ih =>
    obtain ⟨a, b, c, d, ha, hc, _, h⟩ := ih (N + 1)
    rw [show N + 1 + 1 + p = N + 1 + p.succ by omega] at h
    let k := ⌊u (N + 1)⌋
    have hk : 0 < k := Int.floor_pos.mpr (hu N).le
    refine ⟨k * a + c, k * b + d, a, b, by positivity, ha.le, fun _ => ha, ?_⟩
    have hstep : u (N + 1) * u (N + 1 + 1) = k * u (N + 1 + 1) + 1 := by
      rw [hs (N + 1), add_mul, inv_mul_cancel₀ (lt_trans zero_lt_one (hu (N + 1))).ne']
    push_cast
    linear_combination (k - u (N + 1)) * h + (c * u (N + 1 + p.succ) + d) * hstep

-- Clearing the denominator in a single step preserves quadraticity.
lemma cf_pullback (u : ℕ → ℝ)
    (hs : ∀ n : ℕ, u n = (⌊u n⌋ : ℝ) + (u (n + 1))⁻¹)
    (hi : ∀ n : ℕ, Irrational (u n)) (n : ℕ)
    (hq : ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * u n ^ 2 + (b : ℝ) * u n + (c : ℝ) = 0) :
    ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * u 0 ^ 2 + (b : ℝ) * u 0 + (c : ℝ) = 0 := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    obtain ⟨a, b, c, ha, h⟩ := hq
    have hn := (hi (n + 1)).ne_zero
    have hc : c ≠ 0 := by
      rintro rfl
      apply mul_ne_zero (((hi (n + 1)).intCast_mul ha).add_intCast b).ne_zero hn
      rw [Int.cast_zero] at h
      linear_combination h
    let k := ⌊u n⌋
    apply ih
    refine ⟨c, b - 2 * c * k, a - b * k + c * k ^ 2, hc, ?_⟩
    have ht : u n - k = (u (n + 1))⁻¹ := sub_eq_iff_eq_add'.mpr (hs n)
    push_cast
    calc
      _ = a + b * (u n - k) + c * (u n - k) ^ 2 := by ring
      _ = 0 := by
        rw [ht]
        field_simp
        linear_combination h

lemma quad_of_return (u : ℕ → ℝ) (hu : ∀ n : ℕ, 1 < u (n + 1))
    (hs : ∀ n : ℕ, u n = (⌊u n⌋ : ℝ) + (u (n + 1))⁻¹)
    (hi : ∀ n : ℕ, Irrational (u n)) (N p : ℕ) (hp : 0 < p)
    (he : u (N + 1 + p) = u (N + 1)) :
    ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * u 0 ^ 2 + (b : ℝ) * u 0 + (c : ℝ) = 0 := by
  obtain ⟨a, b, c, d, _, _, hc, h⟩ := cf_block u hu hs N p
  rw [he] at h
  apply cf_pullback u hs hi (N + 1)
  refine ⟨c, d - a, -b, (hc hp).ne', ?_⟩
  push_cast
  linear_combination h

-- A repeated block gives a genuine quadratic equation for the initial value.
lemma quadratic_of_periodic (x : ℝ) (hx : Irrational x)
    (N p : ℕ) (hp : 0 < p)
    (hd : ∀ n, N ≤ n →
      (GenContFract.of x).partDens.get? (n+p) = (GenContFract.of x).partDens.get? n) :
    ∃ a b c : ℤ, a ≠ 0 ∧ ¬ IsSquare (b^2 - 4*a*c) ∧
      (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0 := by
  obtain ⟨u, h0, hu, hs, hi, ht⟩ := cf_chain x hx
  have he := return_of_digits u hu hs N p (by
    intro n hn
    have h := hd n hn
    rw [ht, ht, show n+p+1 = n+1+p by omega] at h
    exact Int.cast_injective (α := ℝ) (Option.some.inj h))
  obtain ⟨a,b,c,ha,h⟩ := quad_of_return u hu hs hi N p hp he
  rw [h0] at h
  refine ⟨a, b, c, ha, ?_, h⟩
  rintro ⟨z, hz⟩
  have hz' : (b : ℝ)^2 - 4*a*c = (z : ℝ)*z := by exact_mod_cast hz
  have hir := (hx.intCast_mul (mul_ne_zero (show (2 : ℤ) ≠ 0 by decide) ha)).add_intCast b
  have hsq : (((2*a : ℤ) : ℝ) * x + b)^2 = (z : ℝ)^2 := by
    push_cast
    linear_combination 4 * a * h + hz'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hir.ne_int z hpos
  · exact hir.ne_int (-z) (by simpa using hneg)

-- The two disjoint obstructions are rational values and genuine quadratic irrationals.
def H1 : Prop := Irrational (Real.exp (Real.exp (Real.exp 1)))

def H2 : Prop :=
  let x := Real.exp (Real.exp (Real.exp 1))
  ∀ a b c : ℤ, a ≠ 0 → ¬ IsSquare (b^2 - 4*a*c) →
    (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159825.main := by
  intro h1 h2
  let x := Real.exp (Real.exp (Real.exp 1))
  have hx : Irrational x := h1
  constructor
  · change ¬ (GenContFract.of x).Terminates
    rw [GenContFract.terminates_iff_rat]
    rintro ⟨q, hq⟩
    exact hx.ne_rat q hq
  · rintro ⟨N,p,hp,hd⟩
    obtain ⟨a,b,c,ha,hd',h⟩ := quadratic_of_periodic x hx N p hp hd
    exact h2 a b c ha hd' h

end OMA.R_oeis_a159825_R2
