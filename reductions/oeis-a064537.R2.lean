import OMAStatements.S_oeis_a064537

/-!
# Reduction oeis-a064537.R2: Ceiling-iteration scaling limit and Mahler (5/3)^j obstruction

At stage `k`, tracking the label at the left-block position `k + d` preserves the
scalar `3k + 2d` under ordinary swaps `(k, d) ↦ (k + 2, d - 3)` and applies the
3-adic map `f(n) = if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3` at the
boundary `d ∈ {1, 2}`. Conjugating `f` by `X(y) = (3 * y + 5) / 2` identifies
non-multiples of `3` (for `n ≥ 4`) with orbits of the ceiling map
`H(y) = ⌈5y/3⌉ = (5 * y + 2) / 3`, where hitting `0 mod 3` under `f` corresponds
to hitting `0` or `5 mod 6` under `H`.

This reduction completes the entire block-swap and conjugacy transport inside
`main`, splitting the conjecture into two pure number-theoretic/analytic steps:
* `H1`: every positive integer `y₀` has a real scaling limit `α > 0` for `H`
  satisfying `r / 5 < α * (5 / 3)^j - H^[j] y₀ < r / 5 + 3 / 5` (`r = H^[j] y₀ % 3`).
* `H2`: no real `β > 0` has all fractional parts `Int.fract (β * (5 / 3)^j)`
  confined to `(1/5, 3/10) ∪ (2/5, 1/2) ∪ (1/2, 3/5) ∪ (7/10, 4/5)`.
-/
-- Credit: @OreKouNeko

namespace OMA.R_oeis_a064537_R2
open OMA.S_oeis_a064537

/-- Every positive integer `y₀` admits a positive real scaling limit `α` for
the ceiling iteration `H(y) = (5 * y + 2) / 3` whose remainders
`α * (5 / 3)^j - H^[j] y₀` lie strictly in `(r / 5, r / 5 + 3 / 5)` where
`r = H^[j] y₀ % 3`. -/
def H1 : Prop :=
  let H := fun y : ℕ => (5 * y + 2) / 3
  ∀ y₀ : ℕ, 0 < y₀ →
    ∃ α : ℝ, 0 < α ∧ ∀ j : ℕ,
      let y := H^[j] y₀
      let r : ℝ := ((y % 3 : ℕ) : ℝ)
      r / 5 < α * (5 / 3 : ℝ) ^ j - (y : ℝ) ∧
      α * (5 / 3 : ℝ) ^ j - (y : ℝ) < r / 5 + 3 / 5

/-- Mahler-type `(5 / 3)^j` fractional-part obstruction: no positive real `β`
has `Int.fract (β * (5 / 3)^j)` confined for all `j` to the union of four open
subintervals `(1/5, 3/10) ∪ (2/5, 1/2) ∪ (1/2, 3/5) ∪ (7/10, 4/5)`. -/
def H2 : Prop :=
  ∀ β : ℝ, 0 < β → ∃ j : ℕ,
    let x := Int.fract (β * (5 / 3 : ℝ) ^ j)
    ¬ ((1 / 5 < x ∧ x < 3 / 10) ∨ (2 / 5 < x ∧ x < 1 / 2) ∨
       (1 / 2 < x ∧ x < 3 / 5) ∨ (7 / 10 < x ∧ x < 4 / 5))

lemma swap_involutive (k n : ℕ) : P k (P k n) = n := by
  unfold P
  split <;> split_ifs <;> omega

lemma row_injective (k : ℕ) : Function.Injective (B k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro x y h
    have he := ih h
    simpa only [swap_involutive] using congrArg (P (k + 1)) he

lemma row_positive (k n : ℕ) (hn : 0 < n) : 0 < B k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    unfold P
    split_ifs <;> omega

lemma stabilized (k n : ℕ) (h : n ≤ k) : B k n = a n := by
  induction k with
  | zero => simp_all [a]
  | succ k ih =>
    by_cases hn : n ≤ k
    · rw [B, show P (k + 1) n = n by unfold P; split_ifs <;> omega]
      exact ih hn
    · have : n = k + 1 := by omega
      subst n
      rfl

lemma untouched (k n : ℕ) (h : 3 * k < n) : B k n = n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [B, show P (k + 1) n = n by unfold P; split_ifs <;> omega]
    exact ih (by omega)

lemma first_step (k d : ℕ) (hk : 4 ≤ k) (hd : 0 < d) (hu : d ≤ k) :
    B k (2 * k + d) = B (k - 1) (k + d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one, B]
  congr 1
  unfold P
  split_ifs <;> omega

lemma ordinary_step (k d : ℕ) (hk : 4 ≤ k) (hd : 3 ≤ d) (hu : d ≤ k) :
    B (k + 1) ((k + 2) + (d - 3)) = B (k - 1) (k + d) := by
  rw [B, ← first_step k d hk (by omega) hu]
  congr 1
  unfold P
  split_ifs <;> omega

lemma boundary_step (k d : ℕ) (hk : 4 ≤ k) (hd : 0 < d) (hu : d ≤ 2) :
    B (k + 2) ((k + 3) + (k + d - 4)) = B (k - 1) (k + d) := by
  rw [B, B, ← first_step k d hk hd (by omega)]
  congr 1
  unfold P
  split_ifs <;> omega

lemma fixed_step (k : ℕ) : a (k + 2) = B (k + 1) (k + 2) := by
  change B (k + 2) (k + 2) = B (k + 1) (k + 2)
  rw [B, show P (k + 2) (k + 2) = k + 2 by unfold P; split_ifs <;> omega]

lemma reach_from_orbit (j k d : ℕ) (hk : 4 ≤ k) (hd : 0 < d) (hu : d ≤ k)
    (stop : (fun n : ℕ => if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3)^[j]
      (3 * k + 2 * d) % 3 = 0) :
    ∃ i : ℕ, 0 < i ∧ a i = B (k - 1) (k + d) := by
  induction j generalizing k d with
  | zero =>
    change (3 * k + 2 * d) % 3 = 0 at stop
    induction d using Nat.strong_induction_on generalizing k with
    | h d ih =>
      have h3 : 3 ≤ d := by omega
      rw [← ordinary_step k d hk h3 hu]
      by_cases eq : d = 3
      · subst d
        exact ⟨k + 2, by omega, fixed_step k⟩
      · have hsub : k + 2 - 1 = k + 1 := by omega
        rw [← hsub]
        exact ih (d - 3) (by omega) (k + 2) (by omega) (by omega) (by omega) (by omega)
  | succ j prev =>
    induction d using Nat.strong_induction_on generalizing k with
    | h d ih =>
      by_cases h3 : 3 ≤ d
      · rw [← ordinary_step k d hk h3 hu]
        by_cases eq : d = 3
        · subst d
          exact ⟨k + 2, by omega, fixed_step k⟩
        · have hsub : k + 2 - 1 = k + 1 := by omega
          rw [← hsub]
          apply ih (d - 3) (by omega) (k + 2) (by omega) (by omega) (by omega)
          rwa [show 3 * (k + 2) + 2 * (d - 3) = 3 * k + 2 * d by omega]
      · rw [← boundary_step k d hk hd (by omega)]
        have hsub : k + 3 - 1 = k + 2 := by omega
        rw [← hsub]
        apply prev (k + 3) (k + d - 4) (by omega) (by omega) (by omega)
        rw [Function.iterate_succ_apply] at stop
        have he :
            (if (3 * k + 2 * d) % 3 = 1 then 5 * ((3 * k + 2 * d) / 3)
              else 5 * ((3 * k + 2 * d) / 3) + 3) = 3 * (k + 3) + 2 * (k + d - 4) := by
          split_ifs <;> omega
        rwa [← he]

lemma conj_step (y : ℕ) (h0 : y % 6 ≠ 0) (h5 : y % 6 ≠ 5) :
    (if (3 * y + 5) / 2 % 3 = 1 then 5 * ((3 * y + 5) / 2 / 3)
      else 5 * ((3 * y + 5) / 2 / 3) + 3) = (3 * ((5 * y + 2) / 3) + 5) / 2 := by
  have hr : y % 6 = 1 ∨ y % 6 = 2 ∨ y % 6 = 3 ∨ y % 6 = 4 := by omega
  rcases hr with hr | hr | hr | hr
  · have hy : y = 6 * (y / 6) + 1 := by omega
    rw [hy]
    have h1 : (3 * (6 * (y / 6) + 1) + 5) / 2 = 9 * (y / 6) + 4 := by omega
    have h2 : (5 * (6 * (y / 6) + 1) + 2) / 3 = 10 * (y / 6) + 2 := by omega
    rw [h1, h2]; split_ifs <;> omega
  · have hy : y = 6 * (y / 6) + 2 := by omega
    rw [hy]
    have h1 : (3 * (6 * (y / 6) + 2) + 5) / 2 = 9 * (y / 6) + 5 := by omega
    have h2 : (5 * (6 * (y / 6) + 2) + 2) / 3 = 10 * (y / 6) + 4 := by omega
    rw [h1, h2]; split_ifs <;> omega
  · have hy : y = 6 * (y / 6) + 3 := by omega
    rw [hy]
    have h1 : (3 * (6 * (y / 6) + 3) + 5) / 2 = 9 * (y / 6) + 7 := by omega
    have h2 : (5 * (6 * (y / 6) + 3) + 2) / 3 = 10 * (y / 6) + 5 := by omega
    rw [h1, h2]; split_ifs <;> omega
  · have hy : y = 6 * (y / 6) + 4 := by omega
    rw [hy]
    have h1 : (3 * (6 * (y / 6) + 4) + 5) / 2 = 9 * (y / 6) + 8 := by omega
    have h2 : (5 * (6 * (y / 6) + 4) + 2) / 3 = 10 * (y / 6) + 7 := by omega
    rw [h1, h2]; split_ifs <;> omega

lemma conj_stop (y : ℕ) (h : y % 6 = 0 ∨ y % 6 = 5) :
    (fun n : ℕ => if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3) ((3 * y + 5) / 2) % 3 = 0 := by
  dsimp only
  rcases h with h | h
  · have hy : y = 6 * (y / 6) := by omega
    rw [hy]
    have h1 : (3 * (6 * (y / 6)) + 5) / 2 = 9 * (y / 6) + 2 := by omega
    rw [h1]; split_ifs <;> omega
  · have hy : y = 6 * (y / 6) + 5 := by omega
    rw [hy]
    have h1 : (3 * (6 * (y / 6) + 5) + 5) / 2 = 9 * (y / 6) + 10 := by omega
    rw [h1]; split_ifs <;> omega

lemma orbit_hit (j y : ℕ)
    (h : (fun u : ℕ => (5 * u + 2) / 3)^[j] y % 6 = 0 ∨
         (fun u : ℕ => (5 * u + 2) / 3)^[j] y % 6 = 5) :
    ∃ i : ℕ, (fun n : ℕ => if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3)^[i]
      ((3 * y + 5) / 2) % 3 = 0 := by
  induction j generalizing y with
  | zero =>
    exact ⟨1, by simpa only [Function.iterate_one] using conj_stop y h⟩
  | succ j ih =>
    by_cases hstop : y % 6 = 0 ∨ y % 6 = 5
    · exact ⟨1, by simpa only [Function.iterate_one] using conj_stop y hstop⟩
    · push Not at hstop
      rw [Function.iterate_succ_apply] at h
      obtain ⟨i, hi⟩ := ih ((5 * y + 2) / 3) h
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, conj_step y hstop.1 hstop.2]
      exact hi

lemma ceil_hits_zero_or_five (h1 : H1) (h2 : H2) (y₀ : ℕ) (hy₀ : 0 < y₀) :
    ∃ j : ℕ, (fun u : ℕ => (5 * u + 2) / 3)^[j] y₀ % 6 = 0 ∨
             (fun u : ℕ => (5 * u + 2) / 3)^[j] y₀ % 6 = 5 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨α, hα, hδ⟩ := h1 y₀ hy₀
  obtain ⟨j, hj⟩ := h2 (α / 6) (by linarith)
  dsimp only at hj
  let y := (fun u : ℕ => (5 * u + 2) / 3)^[j] y₀
  let δ : ℝ := α * (5 / 3 : ℝ) ^ j - (y : ℝ)
  have hstay : y % 6 ≠ 0 ∧ y % 6 ≠ 5 := hnone j
  have hbound : ((y % 3 : ℕ) : ℝ) / 5 < δ ∧ δ < ((y % 3 : ℕ) : ℝ) / 5 + 3 / 5 := hδ j
  have hdiv : (y : ℝ) = 6 * ((y / 6 : ℕ) : ℝ) + ((y % 6 : ℕ) : ℝ) := by
    have hnat : y = 6 * (y / 6) + y % 6 := (Nat.div_add_mod y 6).symm
    exact_mod_cast hnat
  have hsplit : α / 6 * (5 / 3 : ℝ) ^ j =
      (((y / 6 : ℕ) : ℤ) : ℝ) + (((y % 6 : ℕ) : ℝ) + δ) / 6 := by
    have hmul : α / 6 * (5 / 3 : ℝ) ^ j = (α * (5 / 3 : ℝ) ^ j) / 6 := by ring
    rw [hmul, Int.cast_natCast]
    dsimp only [δ]
    linarith
  have hm : y % 6 = 1 ∨ y % 6 = 2 ∨ y % 6 = 3 ∨ y % 6 = 4 := by omega
  rcases hm with h6 | h6 | h6 | h6
  · have h3 : y % 3 = 1 := by omega
    have ht0 : 0 ≤ (((y % 6 : ℕ) : ℝ) + δ) / 6 := by
      rw [h6]; rw [h3] at hbound; norm_num at hbound ⊢; linarith
    have ht1 : (((y % 6 : ℕ) : ℝ) + δ) / 6 < 1 := by
      rw [h6]; rw [h3] at hbound; norm_num at hbound ⊢; linarith
    have hfr : Int.fract (α / 6 * (5 / 3 : ℝ) ^ j) = (((y % 6 : ℕ) : ℝ) + δ) / 6 := by
      rw [hsplit, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
    apply hj
    left
    rw [hfr, h6]; rw [h3] at hbound; norm_num at hbound ⊢; constructor <;> linarith
  · have h3 : y % 3 = 2 := by omega
    have ht0 : 0 ≤ (((y % 6 : ℕ) : ℝ) + δ) / 6 := by
      rw [h6]; rw [h3] at hbound; norm_num at hbound ⊢; linarith
    have ht1 : (((y % 6 : ℕ) : ℝ) + δ) / 6 < 1 := by
      rw [h6]; rw [h3] at hbound; norm_num at hbound ⊢; linarith
    have hfr : Int.fract (α / 6 * (5 / 3 : ℝ) ^ j) = (((y % 6 : ℕ) : ℝ) + δ) / 6 := by
      rw [hsplit, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
    apply hj
    right; left
    rw [hfr, h6]; rw [h3] at hbound; norm_num at hbound ⊢; constructor <;> linarith
  · have h3 : y % 3 = 0 := by omega
    have ht0 : 0 ≤ (((y % 6 : ℕ) : ℝ) + δ) / 6 := by
      rw [h6]; rw [h3] at hbound; norm_num at hbound ⊢; linarith
    have ht1 : (((y % 6 : ℕ) : ℝ) + δ) / 6 < 1 := by
      rw [h6]; rw [h3] at hbound; norm_num at hbound ⊢; linarith
    have hfr : Int.fract (α / 6 * (5 / 3 : ℝ) ^ j) = (((y % 6 : ℕ) : ℝ) + δ) / 6 := by
      rw [hsplit, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
    apply hj
    right; right; left
    rw [hfr, h6]; rw [h3] at hbound; norm_num at hbound ⊢; constructor <;> linarith
  · have h3 : y % 3 = 1 := by omega
    have ht0 : 0 ≤ (((y % 6 : ℕ) : ℝ) + δ) / 6 := by
      rw [h6]; rw [h3] at hbound; norm_num at hbound ⊢; linarith
    have ht1 : (((y % 6 : ℕ) : ℝ) + δ) / 6 < 1 := by
      rw [h6]; rw [h3] at hbound; norm_num at hbound ⊢; linarith
    have hfr : Int.fract (α / 6 * (5 / 3 : ℝ) ^ j) = (((y % 6 : ℕ) : ℝ) + δ) / 6 := by
      rw [hsplit, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
    apply hj
    right; right; right
    rw [hfr, h6]; rw [h3] at hbound; norm_num at hbound ⊢; constructor <;> linarith

lemma scalar_hits_three (h1 : H1) (h2 : H2) (n₀ : ℕ) (hn₀ : 0 < n₀) :
    ∃ j : ℕ, (fun n : ℕ => if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3)^[j] n₀ % 3 = 0 := by
  by_cases hmod : n₀ % 3 = 0
  · exact ⟨0, by simpa using hmod⟩
  · by_cases hsmall : n₀ ≤ 3
    · interval_cases n₀
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · omega
    · by_cases h13 : n₀ % 3 = 1
      · let y₀ : ℕ := 2 * (n₀ / 3 - 1) + 1
        have hy₀ : 0 < y₀ := by dsimp [y₀]; omega
        have hX : (3 * y₀ + 5) / 2 = n₀ := by dsimp [y₀]; omega
        obtain ⟨j, hj⟩ := ceil_hits_zero_or_five h1 h2 y₀ hy₀
        simpa only [hX] using orbit_hit j y₀ hj
      · let y₀ : ℕ := 2 * (n₀ / 3)
        have hy₀ : 0 < y₀ := by dsimp [y₀]; omega
        have hX : (3 * y₀ + 5) / 2 = n₀ := by dsimp [y₀]; omega
        obtain ⟨j, hj⟩ := ceil_hits_zero_or_five h1 h2 y₀ hy₀
        simpa only [hX] using orbit_hit j y₀ hj

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064537.main := by
  intro h1 h2
  refine ⟨fun n hn => row_positive n n hn, ?_, ?_⟩
  · intro i _ j _ he
    apply row_injective (max i j)
    rwa [stabilized _ _ (le_max_left i j), stabilized _ _ (le_max_right i j)]
  · intro n hn
    change 0 < n at hn
    change ∃ i : ℕ, 0 < i ∧ a i = n
    by_cases small : n ≤ 11
    · interval_cases n <;> first
        | contradiction
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨11, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
        | exact ⟨5, by decide, by decide⟩
        | exact ⟨3, by decide, by decide⟩
        | exact ⟨6, by decide, by decide⟩
        | exact ⟨4, by decide, by decide⟩
        | exact ⟨21, by decide, by decide⟩
        | exact ⟨36, by decide, by decide⟩
        | exact ⟨15, by decide, by decide⟩
        | exact ⟨10, by decide, by decide⟩
    · let s := (n + 2) / 3
      let d := n - 2 * s - 1
      have hs : 4 ≤ s := by dsimp [s]; omega
      have h1' : 3 * (s - 1) < n := by dsimp [s]; omega
      have hd : 0 < d := by dsimp [d, s]; omega
      have hdu : d ≤ s + 1 := by dsimp [d, s]; omega
      let n₀ := 3 * (s + 1) + 2 * d
      obtain ⟨j, hj⟩ := scalar_hits_three h1 h2 n₀ (by dsimp [n₀]; omega)
      obtain ⟨i, hi, eq⟩ := reach_from_orbit j (s + 1) d (by omega) hd hdu hj
      have hsuc : s - 1 + 1 = s := by omega
      have swap : P s (s + 1 + d) = n := by
        unfold P; dsimp [d, s]; split_ifs <;> omega
      have he : B s (s + 1 + d) = n := by
        calc B s (s + 1 + d) = B (s - 1) (P s (s + 1 + d)) := by
                conv_lhs => rw [← hsuc]; unfold B
                simp only [hsuc]
             _ = n := by rw [swap, untouched _ _ h1']
      exact ⟨i, hi, eq.trans (by simpa using he)⟩

end OMA.R_oeis_a064537_R2
