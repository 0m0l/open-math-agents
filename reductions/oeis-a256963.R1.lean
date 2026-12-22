import OMAStatements.S_oeis_a256963

/-!
Repeatedly move the centered recurrence two steps forward. The weights
are computed from finite sign blocks alone. Vanishing of two specific
averages at each depth gives mean square decay by a factor of two.
Binary normality of the sign sequence would suffice for both averages.
-/

namespace OMA.R_oeis_a256963_R1

open OMA.S_oeis_a256963 Filter

/-- Cauchy-Schwarz converts arbitrarily small mean square weights and
a negligible transfer error into the required cancellation. -/
def H1 : Prop :=
  ∀ (g : ℕ → ℝ) (w : ℕ → ℕ → ℝ), (∀ i, |g i| ≤ 20*((i:ℝ)+1)) →
  (∀ k : ℕ,
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (w k i)^2) / (n:ℝ))
      atTop (nhds ((1/2:ℝ)^k)) ∧
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (g i - w k i * g (i+2*k))) / (n:ℝ)^2)
      atTop (nhds 0)) →
  Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g i) / (n:ℝ)^2) atTop (nhds 0)

/-- Transfer through the two inverse branches of the recurrence. -/
def H2 : Prop :=
  ∀ (g s : ℕ → ℝ) (w : ℕ → ℕ → ℝ), (∀ i, |g i| ≤ 20*((i:ℝ)+1)) →
  (∀ i, |s i| = 1) →
  (∀ i, 2*g i = -g (i+1) + s i * g (i+2) + s i * (3*(i:ℝ)+14)) →
  (∀ i, w 0 i = 1) →
  (∀ k i, w (k+1) i = (s (i+2*k) * w k i - w k (i+1))/2) →
  (∀ k : ℕ,
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, s (i+2*k) * w k i * w k (i+1)) / (n:ℝ)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, s (i+2*k) * w k i * (3*((i+2*k:ℕ):ℝ)+14)) / (n:ℝ)^2)
      atTop (nhds 0)) →
  ∀ k : ℕ,
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (w k i)^2) / (n:ℝ))
      atTop (nhds ((1/2:ℝ)^k)) ∧
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (g i - w k i * g (i+2*k))) / (n:ℝ)^2)
      atTop (nhds 0)

/-- Remaining problem on the sequence of signs. Both predictors in
the sums use only the preceding signs, with the current sign held out. -/
def H3 : Prop :=
  let s := fun i : ℕ => if 0 ≤ f (i+1) + 2*f i - ((i:ℤ)+3) then (1:ℝ) else -1
  ∀ w : ℕ → ℕ → ℝ, (∀ i, w 0 i = 1) →
  (∀ k i, w (k+1) i = (s (i+2*k) * w k i - w k (i+1))/2) →
  ∀ k : ℕ,
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, s (i+2*k) * w k i * w k (i+1)) / (n:ℝ)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, s (i+2*k) * w k i * (3*((i+2*k:ℕ):ℝ)+14)) / (n:ℝ)^2)
      atTop (nhds 0)

private theorem triangle (i : ℕ) :
    0 ≤ f i ∧ 0 ≤ f (i+1) ∧ f i + f (i+1) ≤ (i:ℤ)+2 := by
  induction i with
  | zero => norm_num [f]
  | succ i ih =>
    rw [show f (i+1+1) = |f (i+1) + 2*f i - ((i:ℤ)+3)| from f.eq_3 i]
    push_cast
    rw [abs_eq_max_neg]
    omega

private theorem centered (n : ℕ) :
    (∑ i ∈ Finset.range n, (9*(f i:ℝ) - 3*i - 8)) =
      9*(a n:ℝ) - (3/2:ℝ)*n^2 - (13/2:ℝ)*n := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    unfold a at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a256963.main := by
  intro cs transfer signs
  let s := fun i : ℕ => if 0 ≤ f (i+1) + 2*f i - ((i:ℤ)+3) then (1:ℝ) else -1
  let g := fun i : ℕ => 9*(f i:ℝ) - 3*i - 8
  let w : ℕ → ℕ → ℝ := Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 1)
    (fun k v i => (s (i+2*k) * v i - v (i+1))/2)
  have bd (i : ℕ) : |g i| ≤ 20*((i:ℝ)+1) := by
    have low : 0 ≤ (f i:ℝ) := by exact_mod_cast (triangle i).1
    have high : (f i:ℝ) ≤ i+2 := by
      exact_mod_cast (show f i ≤ (i:ℤ)+2 by have := triangle i; omega)
    unfold g
    have := Nat.cast_nonneg (α := ℝ) i
    rw [abs_le]
    constructor <;> linarith
  have pm (i : ℕ) : |s i| = 1 := by unfold s; split <;> simp
  have recu (i : ℕ) :
      2*g i = -g (i+1) + s i * g (i+2) + s i * (3*(i:ℝ)+14) := by
    have a1 : f (i+2) = |f (i+1) + 2*f i - ((i:ℤ)+3)| := f.eq_3 i
    unfold g s
    split
    · rw [abs_of_nonneg (by assumption)] at a1
      rw [a1]
      push_cast
      ring
    · rw [abs_of_neg (by omega)] at a1
      rw [a1]
      push_cast
      ring
  have h := cs g w bd (transfer g s w bd pm recu (fun _ => rfl) (fun _ _ => rfl)
    (signs w (fun _ => rfl) (fun _ _ => rfl)))
  have van : Tendsto (fun n : ℕ => (13:ℝ) / (3*(n:ℝ))) atTop (nhds 0) := by
    have t : Tendsto (fun n : ℕ => ((13:ℝ)/3) / n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [div_div] using t
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · have l := ((h.const_mul (2/3:ℝ)).add van).add_const 1
    norm_num at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have nz : (n:ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply,g,centered]
    field_simp
    <;> ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    dsimp
    positivity

end OMA.R_oeis_a256963_R1
