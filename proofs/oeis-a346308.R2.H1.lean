import OMAReductions.R_oeis_a346308_R2
import Mathlib

-- Credit: @mjkang-estrella
/- Mean absolute discrepancy for the intersection of two Beatty sequences.
We use a finite loss comparison and explicit returns in the biquadratic field. -/

noncomputable section
namespace BeattyEscape
open Real Finset Filter
open scoped Classical Topology

/-- A convex loss with linear growth. -/
def loss (k x : ℝ) : ℝ :=
  if |x| ≤ k then x^2 else 2 * k * |x| - k^2

lemma loss_nonneg {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    0 ≤ loss k x := by
  unfold loss
  split
  · positivity
  · rename_i h
    nlinarith [mul_nonneg hk (sub_nonneg.mpr (le_of_not_ge h))]

lemma loss_le (k x : ℝ) : loss k x ≤ x^2 := by
  unfold loss
  split
  · exact le_rfl
  · nlinarith [sq_nonneg (|x| - k), sq_abs x]

lemma loss_linear {k : ℝ} (x : ℝ) : loss k x ≤ 2 * k * |x| := by
  unfold loss
  split
  · rename_i h
    nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h), sq_abs x]
  · nlinarith [sq_nonneg k]

lemma loss_tangent {k a : ℝ} (ha : |a| ≤ k) (x : ℝ) :
    2 * a * x - a^2 ≤ loss k x := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  unfold loss
  split
  · nlinarith [sq_nonneg (x-a)]
  · rename_i h
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr ha₂) (sub_nonneg.mpr (le_of_not_ge h)),
        sq_nonneg (k-a)]
    · rw [abs_of_nonpos hx] at h ⊢
      nlinarith [mul_nonneg (show 0 ≤ k+a by linarith) (sub_nonneg.mpr (le_of_not_ge h)),
        sq_nonneg (k+a)]

lemma loss_support {k : ℝ} (hk : 0 ≤ k) (z : ℝ) :
    ∃ a : ℝ, |a| ≤ k ∧ loss k z = 2 * a * z - a^2 := by
  unfold loss
  split
  · rename_i h
    exact ⟨z, h, by ring⟩
  · rcases le_total 0 z with h | h
    · exact ⟨k, (abs_of_nonneg hk).le, by rw [abs_of_nonneg h]⟩
    · exact ⟨-k, by rw [abs_neg, abs_of_nonneg hk], by rw [abs_of_nonpos h]; ring⟩

lemma loss_mid {k : ℝ} (hk : 0 ≤ k) (x y : ℝ) :
    2 * loss k ((x+y)/2) ≤ loss k x + loss k y := by
  obtain ⟨a, ha, e⟩ := loss_support hk ((x+y)/2)
  rw [e]
  linarith [loss_tangent ha x, loss_tangent ha y]

def energy (k x y : ℝ) : ℝ :=
  32 * k^2 * (loss k x + loss k y - 2 * loss k ((x+y)/2)) + loss k x + loss k y

lemma energy_le_of_large {k x : ℝ} (hk : 0 ≤ k) (hx : k < |x|) :
    k^2 ≤ loss k x := by
  rw [loss, if_neg (not_le.mpr hx)]
  nlinarith [mul_nonneg hk (sub_nonneg.mpr hx.le)]

lemma energy_nonneg {k : ℝ} (hk : 0 ≤ k) (x y : ℝ) : 0 ≤ energy k x y := by
  unfold energy
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr
    (loss_mid hk x y))) (loss_nonneg hk _)) (loss_nonneg hk _)

/-- Separation forces a midpoint improvement unless one loss is large already. -/
lemma energy_sep {k x y : ℝ} (hk : 0 ≤ k) (h : 1/4 ≤ |x-y|) :
    k^2 ≤ energy k x y := by
  unfold energy
  have hw := mul_nonneg (show 0 ≤ 32 * k^2 by positivity) (sub_nonneg.mpr (loss_mid hk x y))
  by_cases hx : |x| ≤ k
  · by_cases hy : |y| ≤ k
    · have hh : (1/4:ℝ)^2 ≤ (x-y)^2 := by
        rw [← sq_abs (x-y)]
        exact pow_le_pow_left₀ (by norm_num) h 2
      have he : 1/32 ≤ loss k x + loss k y - 2 * loss k ((x+y)/2) := by
        rw [show loss k x = x^2 by simp [loss, hx], show loss k y = y^2 by simp [loss, hy]]
        nlinarith [loss_le k ((x+y)/2)]
      linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 32 * k^2 by positivity),
        loss_nonneg hk x, loss_nonneg hk y]
    · linarith [energy_le_of_large hk (lt_of_not_ge hy), loss_nonneg hk x]
  · linarith [energy_le_of_large hk (lt_of_not_ge hx), loss_nonneg hk y]

def returns (δ : ℝ) (t : ℕ) : Prop :=
  (∃ b : ℤ, |(t:ℝ) * (1 / √2) - b| < δ) ∧
  (∃ c : ℤ, |(t:ℝ) * (1 / √3) - c| < δ)

def mismatch (g : ℕ → ℝ) (t n : ℕ) : ℝ := if g (n+t) = g n then 0 else 1

/-- A small simultaneous return changes the sequence only on a sparse set. -/
def Stable (g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, returns δ t →
    ∃ c : ℝ, ∀ N : ℕ, ∑ n ∈ range N, mismatch g t n ≤ ε * N + c

lemma stable_zero : Stable (fun _ => 0) := by
  intro ε hε
  refine ⟨1, by norm_num, fun t _ => ⟨0, fun N => ?_⟩⟩
  simp [mismatch]
  positivity

lemma Stable.combine {g h : ℕ → ℝ} (hg : Stable g) (hh : Stable h) (f : ℝ → ℝ → ℝ) :
    Stable (fun n => f (g n) (h n)) := by
  intro ε hε
  obtain ⟨d, hd, gd⟩ := hg (ε/2) (by positivity)
  obtain ⟨e, he, ge⟩ := hh (ε/2) (by positivity)
  refine ⟨min d e, lt_min hd he, ?_⟩
  rintro t ⟨⟨b, hb⟩, c, hc⟩
  obtain ⟨u, hu⟩ := gd t ⟨⟨b, (lt_min_iff.mp hb).1⟩, c, (lt_min_iff.mp hc).1⟩
  obtain ⟨v, hv⟩ := ge t ⟨⟨b, (lt_min_iff.mp hb).2⟩, c, (lt_min_iff.mp hc).2⟩
  refine ⟨u+v, fun N => ?_⟩
  calc
    _ ≤ ∑ n ∈ range N, (mismatch g t n + mismatch h t n) := by
      apply sum_le_sum
      intro n _
      by_cases h₁ : g (n+t) = g n <;> by_cases h₂ : h (n+t) = h n <;>
        simp only [mismatch, h₁, h₂, if_true, if_false] <;> (try split) <;> norm_num
    _ ≤ ε * N + (u+v) := by rw [sum_add_distrib]; linarith [hu N, hv N]

lemma Stable.prepend {f g : ℕ → ℝ} (hg : Stable g) (he : ∀ n, f (n+1) = g n) :
    Stable f := by
  intro ε hε
  obtain ⟨d, hd, gd⟩ := hg ε hε
  refine ⟨d, hd, fun t ht => ?_⟩
  obtain ⟨c, hc⟩ := gd t ht
  refine ⟨c+1, fun N => ?_⟩
  cases N with
  | zero =>
    have h := hc 0
    simp only [range_zero, sum_empty, Nat.cast_zero, mul_zero, zero_add] at h ⊢
    linarith
  | succ N =>
    have hw : ∀ i, mismatch f t (i+1) = mismatch g t i := by
      intro i
      simp only [mismatch, show i+1+t = i+t+1 by omega, he]
    have hu : mismatch f t 0 ≤ 1 := by unfold mismatch; split <;> norm_num
    rw [sum_range_succ', Nat.cast_succ]
    simp_rw [hw]
    linarith [hc N]

/-- Transport the prediction one step using the observed increment. -/
def push (D g : ℕ → ℝ) : ℕ → ℝ
  | 0 => D 0
  | n+1 => g n + (D (n+1) - D n)

def lag (D g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g
  | t+1 => push D (lag D g t)

lemma stable_lag {D g : ℕ → ℝ} (hD : Stable (fun n => D (n+1) - D n)) (hg : Stable g)
    (t : ℕ) : Stable (lag D g t) := by
  induction t with
  | zero => exact hg
  | succ t ih =>
    apply (ih.combine hD (· + ·)).prepend
    intro n
    rfl

lemma lag_error (D g : ℕ → ℝ) (n t : ℕ) :
    D (n+t) - lag D g t (n+t) = D n - g n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, lag, push]
    linarith

def cost (k : ℝ) (D g : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, loss k (D n - g n)

lemma cost_nonneg {k : ℝ} (hk : 0 ≤ k) (D g : ℕ → ℝ) (N : ℕ) :
    0 ≤ cost k D g N :=
  sum_nonneg (fun _ _ => loss_nonneg hk _)

lemma cost_push {k : ℝ} (hk : 0 ≤ k) (D g : ℕ → ℝ) (N : ℕ) :
    cost k D (push D g) N ≤ cost k D g N := by
  cases N with
  | zero => simp [cost]
  | succ N =>
    unfold cost
    rw [sum_range_succ', sum_range_succ]
    have h : ∀ n, D (n+1) - push D g (n+1) = D n - g n := by
      intro n
      rw [push]
      ring
    simp_rw [h, push, sub_self, show loss k 0 = 0 by simp [loss, hk]]
    exact add_le_add (le_refl _) (loss_nonneg hk _)

lemma cost_lag {k : ℝ} (hk : 0 ≤ k) (D g : ℕ → ℝ) (t N : ℕ) :
    cost k D (lag D g t) N ≤ cost k D g N := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (cost_push hk D (lag D g t) N).trans ih

lemma sum_energy (k : ℝ) (D g h : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, energy k (D n - g n) (D n - h n) =
      32 * k^2 * (cost k D g N + cost k D h N - 2 * cost k D (fun n => (g n + h n)/2) N)
        + cost k D g N + cost k D h N := by
  have hr : ∀ n, (D n - g n + (D n - h n)) / 2 = D n - (g n + h n) / 2 := by
    intro n
    ring
  simp only [energy, hr, cost, sum_add_distrib, sum_sub_distrib, ← mul_sum]

/-- The lagged predictor cannot agree at the same time as the errors,
since the shift is far from an integral return of the comparison slope. -/
lemma energy_pointwise {k : ℝ} {D g : ℕ → ℝ} {t : ℕ}
    (hk : 0 ≤ k) (hD : ∀ n, 1/4 ≤ |D (n+t) - D n|) (n : ℕ) :
    k^2 ≤ energy k (D (n+t) - g (n+t)) (D (n+t) - lag D g t (n+t)) +
      k^2 * mismatch g t n := by
  rw [lag_error]
  by_cases h : g (n+t) = g n
  · rw [mismatch, if_pos h, mul_zero, add_zero]
    apply energy_sep hk
    rw [h, sub_sub_sub_cancel_right]
    exact hD n
  · rw [mismatch, if_neg h, mul_one]
    exact le_add_of_nonneg_left (energy_nonneg hk _ _)

lemma compare_costs {k c : ℝ} {D g : ℕ → ℝ} {t : ℕ} (hk : 0 ≤ k)
    (hD : ∀ n, 1/4 ≤ |D (n+t) - D n|)
    (hc : ∀ N : ℕ, ∑ n ∈ range N, mismatch g t n ≤ (1/4:ℝ)*N + c)
    (N : ℕ) (ht : t ≤ N) :
    k^2 * (N:ℝ) ≤
      32 * k^2 * (cost k D g N + cost k D (lag D g t) N -
        2 * cost k D (fun n => (g n + lag D g t n)/2) N)
      + cost k D g N + cost k D (lag D g t) N + k^2 * (t + (1/4:ℝ) * N + c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [← sum_energy, sum_range_add]
  have hh := sum_le_sum (s := range m) (fun n _ => energy_pointwise (g := g) hk hD n)
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hh
  have hp : 0 ≤ ∑ n ∈ range t,
      energy k (D n - g n) (D n - lag D g t n) :=
    sum_nonneg (fun _ _ => energy_nonneg hk _ _)
  simp_rw [Nat.add_comm t, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (hc m) (sq_nonneg k),
    mul_nonneg (sq_nonneg k) (Nat.cast_nonneg (α := ℝ) t)]

/-- A rate is attainable when some stable predictor meets it on arbitrarily
long prefixes. We do not need the limiting frequency of any word. -/
def rates (k : ℝ) (D : ℕ → ℝ) : Set ℝ :=
  {b | ∃ g : ℕ → ℝ, Stable g ∧ ∀ M : ℕ, ∃ N ≥ M, cost k D g N ≤ b * N}

lemma rates_bdd {k : ℝ} (hk : 0 ≤ k) (D : ℕ → ℝ) : BddBelow (rates k D) := by
  refine ⟨0, ?_⟩
  rintro b ⟨g, _, hb⟩
  obtain ⟨N, hn, hc⟩ := hb 1
  exact nonneg_of_mul_nonneg_left ((cost_nonneg hk D g N).trans hc)
    (by exact_mod_cast Nat.lt_of_succ_le hn : (0:ℝ) < N)

lemma improve_arith {k b u v w n z : ℝ} (hk : 0 < k) (hn : 0 < n)
    (hb : b ≤ k^2 / 12) (hu : u ≤ b*n) (hv : v ≤ u) (hz : z ≤ n/2)
    (he : k^2*n ≤ 32*k^2*(u+v-2*w)+u+v+k^2*z) :
    w ≤ (b-1/256)*n := by
  by_contra! hw
  have hd : u+v-2*w ≤ n/128 := by linarith
  have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ 32*k^2 by positivity)
  have hu' := mul_le_mul_of_nonneg_right hb hn.le
  have hz' := mul_le_mul_of_nonneg_left hz (sq_nonneg k)
  linarith [show 0 < k^2*n by positivity]

lemma rates_improve {D : ℕ → ℝ} {k b : ℝ} (hk : 0 < k)
    (hs : Stable (fun n => D (n+1) - D n))
    (hr : ∀ δ : ℝ, 0 < δ → ∃ t : ℕ, returns δ t ∧ ∀ n, 1/4 ≤ |D (n+t) - D n|)
    (hb : b ≤ k^2 / 12) (h : b ∈ rates k D) : b - 1/256 ∈ rates k D := by
  obtain ⟨g, hg, hgood⟩ := h
  obtain ⟨δ, hd, hδ⟩ := hg (1/4) (by norm_num)
  obtain ⟨t, ht, hgap⟩ := hr δ hd
  obtain ⟨c, hc⟩ := hδ t ht
  refine ⟨fun n => (g n + lag D g t n)/2, hg.combine (stable_lag hs hg t)
    (fun x y => (x+y)/2), ?_⟩
  intro M
  obtain ⟨L, hL⟩ := exists_nat_gt (4*((t:ℝ)+c))
  obtain ⟨N, hn, hu⟩ := hgood (M+t+L+1)
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl : (L:ℝ) ≤ N := by exact_mod_cast (show L ≤ N by omega)
  refine ⟨N, by omega, ?_⟩
  exact improve_arith hk hN hb hu (cost_lag hk.le D g t N)
    (by linarith : (t:ℝ) + (1/4:ℝ)*N + c ≤ (N:ℝ)/2)
    (compare_costs hk.le hgap hc N (by omega))

/-- An irrational shift in the comparison term prevents a bounded
subsequence of absolute mean errors. -/
lemma escape (D : ℕ → ℝ)
    (hs : Stable (fun n => D (n+1) - D n))
    (hr : ∀ δ : ℝ, 0 < δ → ∃ t : ℕ, returns δ t ∧ ∀ n, 1/4 ≤ |D (n+t) - D n|)
    (A : ℝ) :
    ∃ B : ℕ, ∀ N ≥ B, A * N < ∑ n ∈ range N, |D n| := by
  by_contra! h
  let k := 32 * (|A| + 1)
  have hk : 0 < k := by unfold k; positivity
  have h0 : 2*k*A ∈ rates k D := by
    refine ⟨fun _ => 0, stable_zero, ?_⟩
    intro M
    obtain ⟨N, hn, hl⟩ := h M
    refine ⟨N, hn, ?_⟩
    calc
      _ ≤ ∑ n ∈ range N, 2*k*|D n| := by
        apply sum_le_sum
        intro n _
        rw [sub_zero]
        exact loss_linear _
      _ ≤ _ := by
        rw [← mul_sum, mul_assoc (2*k) A]
        exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hμ := csInf_le (rates_bdd hk.le D) h0
  obtain ⟨b, hb, hclose⟩ := exists_lt_of_csInf_lt (show (rates k D).Nonempty from ⟨_, h0⟩)
    (show sInf (rates k D) < sInf (rates k D) + 1/512 by linarith)
  have hbound : b ≤ k^2/12 := by
    have h₁ : 32 * A + 32 ≤ k := by unfold k; linarith [le_abs_self A]
    have h₂ : 32 ≤ k := by unfold k; linarith [abs_nonneg A]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hk.le]
  have hm := rates_improve hk hs hr hbound hb
  linarith [csInf_le (rates_bdd hk.le D) hm]

/-- An irrational number has positive distance from every integer,
uniformly over the choice of the integer. -/
lemma away {x : ℝ} (hx : Irrational x) : ∃ d : ℝ, 0 < d ∧ ∀ b : ℤ, d ≤ |x-b| := by
  have hl : (⌊x⌋:ℝ) < x := (Int.floor_le _).lt_of_ne (hx.ne_int _).symm
  have hu := Int.lt_floor_add_one x
  refine ⟨min (x-⌊x⌋) (⌊x⌋+1-x), lt_min (by linarith) (by linarith), ?_⟩
  intro b
  rcases le_or_gt b ⌊x⌋ with hb | hb
  · have h : (b:ℝ) ≤ ⌊x⌋ := by exact_mod_cast hb
    exact (min_le_left _ _).trans (by linarith [le_abs_self (x-b)])
  · have h : (⌊x⌋:ℝ) + 1 ≤ b := by exact_mod_cast hb
    exact (min_le_right _ _).trans (by linarith [neg_le_abs (x-b)])

/-- The first finitely many nonzero multiples stay away from the integers. -/
lemma away_mul {r : ℝ} (hr : Irrational r) (L : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ i : ℕ, 0 < i → i ≤ L → ∀ b : ℤ, 2*d ≤ |(i:ℝ)*r-b| := by
  induction L with
  | zero => exact ⟨1, by norm_num, fun _ hi hi' => by omega⟩
  | succ L ih =>
    obtain ⟨d, hd, h⟩ := ih
    obtain ⟨e, he, he'⟩ := away (hr.natCast_mul (Nat.succ_ne_zero L))
    refine ⟨min d (e/2), lt_min hd (by positivity), ?_⟩
    intro i hi hi' b
    rcases Nat.eq_or_lt_of_le hi' with rfl | hlt
    · linarith [he' b, min_le_right d (e/2)]
    · linarith [h i hi (Nat.le_of_lt_succ hlt) b, min_le_left d (e/2)]

def nearInt (r d : ℝ) (i : ℕ) : Prop := ∃ u : ℤ, |(i:ℝ)*r-u| < d

lemma near_separated {r d : ℝ} {L : ℕ}
    (h : ∀ i : ℕ, 0 < i → i ≤ L → ∀ b : ℤ, 2*d ≤ |(i:ℝ)*r-b|)
    {i j : ℕ} (hi : nearInt r d i) (hj : nearInt r d j) (hij : i < j) :
    L < j-i := by
  obtain ⟨u, hu⟩ := hi
  obtain ⟨v, hv⟩ := hj
  by_contra! hle
  have hg := h (j-i) (by omega) hle (v-u)
  rw [Nat.cast_sub hij.le, Int.cast_sub, sub_mul] at hg
  rcases le_abs.mp hg with hh | hh <;>
    linarith [(abs_lt.mp hu).1, (abs_lt.mp hu).2, (abs_lt.mp hv).1, (abs_lt.mp hv).2]

def countNear (r d : ℝ) (i : ℕ) : ℝ := if nearInt r d i then 1 else 0

lemma near_block {r d : ℝ} {L : ℕ}
    (h : ∀ i : ℕ, 0 < i → i ≤ L → ∀ b : ℤ, 2*d ≤ |(i:ℝ)*r-b|)
    (a m : ℕ) (hm : m ≤ L) :
    ∑ j ∈ range m, countNear r d (a+j) ≤ 1 := by
  by_cases he : ∃ i ∈ range m, nearInt r d (a+i)
  · obtain ⟨i, hi, hni⟩ := he
    rw [sum_eq_single_of_mem i hi]
    · simp [countNear, hni]
    · intro j hj hne
      rw [countNear, if_neg]
      intro hnj
      rw [mem_range] at hi hj
      rcases lt_or_gt_of_ne hne with hl | hl
      · have := near_separated h hnj hni (by omega)
        omega
      · have := near_separated h hni hnj (by omega)
        omega
  · push Not at he
    rw [sum_eq_zero]
    · norm_num
    · exact fun i hi => if_neg (he i hi)

lemma near_count {r d ε : ℝ} {L : ℕ}
    (h : ∀ i : ℕ, 0 < i → i ≤ L → ∀ b : ℤ, 2*d ≤ |(i:ℝ)*r-b|)
    (hε : 0 < ε) (hL : 1 ≤ ε * L) (N : ℕ) :
    ∑ i ∈ range N, countNear r d i ≤ ε * N + 1 := by
  have hpos : 0 < L := by
    by_contra! hz
    norm_num [Nat.eq_zero_of_le_zero hz] at hL
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases le_or_gt N L with hn | hn
    · have h₁ := near_block h 0 N hn
      simp only [zero_add] at h₁
      exact h₁.trans (le_add_of_nonneg_left (by positivity))
    · have h₂ := ih (N-L) (by omega)
      have h₃ := near_block h (N-L) L le_rfl
      have he : ∑ i ∈ range (N-L+L), countNear r d i ≤ ε*(N-L:ℕ) + 1 + 1 := by
        rw [sum_range_add]
        exact add_le_add h₂ h₃
      rw [Nat.sub_add_cancel hn.le, Nat.cast_sub hn.le, mul_sub] at he
      linarith

open OMA.S_oeis_a346308

lemma floor_translate {r d : ℝ} {t i : ℕ} {b : ℤ} (ht : |(t:ℝ)*r-b| < d)
    (hi : ¬ nearInt r d i) :
    ⌊((i+t:ℕ):ℝ)*r⌋ = ⌊(i:ℝ)*r⌋ + b := by
  unfold nearInt at hi
  push Not at hi
  let z := ⌊(i:ℝ)*r⌋
  have hl := Int.floor_le ((i:ℝ)*r)
  have hu := Int.lt_floor_add_one ((i:ℝ)*r)
  have h₁ := hi z
  have h₂ := hi (z+1)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at h₁
  rw [Int.cast_add, Int.cast_one, abs_of_nonpos (sub_nonpos.mpr hu.le)] at h₂
  refine Int.floor_eq_iff.mpr ?_
  rw [Int.cast_add, Nat.cast_add, add_mul]
  constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]

def event (x : ℝ) (i : ℕ) : ℝ := if InBeatty x i then 1 else 0

lemma event_diff {x d : ℝ} (hx : 0 < x) (hirr : Irrational x) {t : ℕ}
    {b : ℤ} (ht : |(t:ℝ)*(1/x)-b| < d) (i : ℕ) :
    mismatch (event x) t i ≤ countNear (1/x) d i + countNear (1/x) d (i+1) := by
  have h : mismatch (event x) t i ≤ 1 := by unfold mismatch; split <;> norm_num
  by_cases h₀ : nearInt (1/x) d i
  · rw [countNear, if_pos h₀]
    exact h.trans (le_add_of_nonneg_right (by unfold countNear; split <;> norm_num))
  by_cases h₁ : nearInt (1/x) d (i+1)
  · simp only [countNear, if_neg h₀, if_pos h₁, zero_add]
    exact h
  have e : InBeatty x (i+t) ↔ InBeatty x i := by
    rw [OMA.R_oeis_a346308_R2.event_iff hx hirr, OMA.R_oeis_a346308_R2.event_iff hx hirr]
    have hf := floor_translate ht h₁
    rw [show i+1+t = i+t+1 by omega, Nat.cast_succ (i+t), Nat.cast_succ i] at hf
    rw [floor_translate ht h₀, hf, add_lt_add_iff_right]
  simp only [mismatch, event, e, countNear, if_neg h₀, if_neg h₁, if_true, add_zero, le_refl]

lemma event_stable {x : ℝ} (hx : 0 < x) (hirr : Irrational x)
    (hr : ∀ d t, returns d t → nearInt (1/x) d t) : Stable (event x) := by
  intro ε hε
  obtain ⟨L, hl⟩ := exists_nat_gt (1 / (ε/2))
  have hl' : 1 ≤ ε/2 * L := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < ε/2)).mp hl).le
  obtain ⟨d, hd, sep⟩ := away_mul (show Irrational (1/x) by simpa using hirr.inv) L
  refine ⟨d, hd, fun t ht => ?_⟩
  obtain ⟨b, hb⟩ := hr d t ht
  refine ⟨2+ε/2, fun N => ?_⟩
  have hp : 0 ≤ countNear (1/x) d 0 := by unfold countNear; split <;> norm_num
  have hn := near_count sep (by positivity) hl' N
  have hs := near_count sep (by positivity) hl' (N+1)
  rw [sum_range_succ', Nat.cast_add, Nat.cast_one] at hs
  have hh := sum_le_sum (s := range N) (fun i _ => event_diff hx hirr hb i)
  rw [sum_add_distrib] at hh
  linarith

lemma irrThree : Irrational (√3) := by
  have h : ¬ IsSquare (3 : ℕ) := by decide +kernel
  simpa using (irrational_sqrt_natCast_iff.mpr h)

abbrev common (i : ℕ) : Prop := InBeatty (√2) i ∧ InBeatty (√3) i

def discrepancy (n : ℕ) : ℝ := (Nat.count common n : ℝ) - n * (1/√6)

lemma stable_inc : Stable (fun n => discrepancy (n+1) - discrepancy n) := by
  have ha := event_stable (by positivity) irrational_sqrt_two (fun _ _ h => h.1)
  have hb := event_stable (by positivity) irrThree (fun _ _ h => h.2)
  have heq : (fun n => discrepancy (n+1) - discrepancy n) =
      fun n => event (√2) n * event (√3) n - 1 / √6 := by
    funext n
    unfold discrepancy
    rw [Nat.count_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    by_cases h : InBeatty (√2) n <;> by_cases j : InBeatty (√3) n <;>
      simp [event, common, h, j] <;> ring
  rw [heq]
  exact ha.combine hb (fun a b => a*b-1/√6)

/-- Integer coordinates for the four coefficients, with the last
representing an integer plus a half. -/
def embedding (x y : ℝ) (a b c d : ℕ) : ℝ :=
  a + (b:ℝ) * x + (c:ℝ) * y + ((d:ℝ)+1/2) * (x*y)

def multiplier (x y : ℝ) : ℝ := 59 + 42*x + 34*y + 24*(x*y)

lemma embedding_step (x y : ℝ) (hx : x^2 = 2) (hy : y^2 = 3) (a b c d : ℕ) :
    embedding x y (59*a+84*b+102*c+144*d+72) (42*a+59*b+72*c+102*d+51)
      (34*a+48*b+59*c+84*d+42) (24*a+34*b+42*c+59*d+29)
    = multiplier x y * embedding x y a b c d := by
  unfold embedding multiplier
  push_cast
  linear_combination
    -(42*b+24*b*y+42*(d+1/2:ℝ)*y+24*(d+1/2:ℝ)*y^2)*hx
    - (34*c+24*c*x+34*(d+1/2:ℝ)*x+48*(d+1/2:ℝ))*hy

lemma roots_bounds :
    (1.4142:ℝ) < √2 ∧ √2 < 1.4143 ∧ (1.7320:ℝ) < √3 ∧ √3 < 1.7321 ∧
    (2.4494:ℝ) < √6 ∧ √6 < 2.4495 := by
  have h₂ := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₃ := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₆ := sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have h₂' := sqrt_nonneg (2:ℝ)
  have h₃' := sqrt_nonneg (3:ℝ)
  have h₆' := sqrt_nonneg (6:ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma sqrt_mul_eq : √2 * √3 = (√6 : ℝ) := by
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma multipliers :
    |multiplier (-√2) (√3)| ≤ 3/4 ∧ |multiplier (√2) (-√3)| ≤ 3/4 ∧
      |multiplier (-√2) (-√3)| ≤ 3/4 := by
  obtain ⟨a,b,c,d,e,f⟩ := roots_bounds
  simp only [multiplier, neg_mul, mul_neg, neg_neg, sqrt_mul_eq]
  refine ⟨abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

/-- Start at √6/2 and repeatedly multiply by 59 + 42√2 + 34√3 + 24√6.
All three conjugates other than the main embedding shrink. -/
lemma shrink (n : ℕ) :
    ∃ a b c d : ℕ, |embedding (-√2) (√3) a b c d| ≤ 2*(3/4)^n ∧
      |embedding (√2) (-√3) a b c d| ≤ 2*(3/4)^n ∧
      |embedding (-√2) (-√3) a b c d| ≤ 2*(3/4)^n := by
  induction n with
  | zero =>
    refine ⟨0,0,0,0, ?_⟩
    obtain ⟨_,_,_,_,e,f⟩ := roots_bounds
    simp only [embedding, Nat.cast_zero, zero_mul, zero_add, neg_mul, mul_neg,
      neg_neg, sqrt_mul_eq, pow_zero, mul_one]
    refine ⟨abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith
  | succ n ih =>
    obtain ⟨a,b,c,d,h₁,h₂,h₃⟩ := ih
    have hs : ∀ x y : ℝ, x^2 = 2 → y^2 = 3 → |multiplier x y| ≤ 3/4 →
        |embedding x y a b c d| ≤ 2*(3/4)^n →
        |embedding x y (59*a+84*b+102*c+144*d+72) (42*a+59*b+72*c+102*d+51)
          (34*a+48*b+59*c+84*d+42) (24*a+34*b+42*c+59*d+29)| ≤ 2*(3/4)^(n+1) := by
      intro x y hx hy hm he
      rw [embedding_step _ _ hx hy, abs_mul, pow_succ]
      calc
        _ ≤ 3/4 * (2*(3/4:ℝ)^n) := mul_le_mul hm he (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have h₂' := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have h₃' := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have hn₂ : (-√2:ℝ)^2 = 2 := by rw [neg_sq, h₂']
    have hn₃ : (-√3:ℝ)^2 = 3 := by rw [neg_sq, h₃']
    obtain ⟨hm₁,hm₂,hm₃⟩ := multipliers
    exact ⟨_,_,_,_, hs _ _ hn₂ h₃' hm₁ h₁, hs _ _ h₂' hn₃ hm₂ h₂,
      hs _ _ hn₂ hn₃ hm₃ h₃⟩

lemma divide_error {x a b r : ℝ} (hx : 1 ≤ x) (he : |a-b*x| ≤ r) :
    |a*(1/x)-b| ≤ r := by
  have hp : 0 < x := by linarith
  have hr := (abs_nonneg _).trans he
  have hh : a*(1/x)-b = (a-b*x)/x := by field_simp
  rw [hh, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact he.trans (by nlinarith)

lemma simultaneous (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℕ, returns δ t ∧ ∃ d : ℕ, |(t:ℝ) * (1/√6) - (d+1/2)| < 1/4 := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨n, hn⟩ := (hh.eventually (gt_mem_nhds
    (show (0:ℝ) < min δ (1/4) / 2 by positivity))).exists
  change (3/4:ℝ)^n < min δ (1/4) / 2 at hn
  have hm : 2*(3/4:ℝ)^n < min δ (1/4) := by linarith
  obtain ⟨hsmall,hquarter⟩ := lt_min_iff.mp hm
  obtain ⟨a,b,c,d,h₁,h₂,h₃⟩ := shrink n
  simp only [embedding, neg_mul, mul_neg, neg_neg, sqrt_mul_eq, abs_le] at h₁ h₂ h₃
  have ha : |(a:ℝ)-b*√2| ≤ 2*(3/4)^n := abs_le.mpr (by constructor <;> linarith)
  have hb : |(a:ℝ)-c*√3| ≤ 2*(3/4)^n := abs_le.mpr (by constructor <;> linarith)
  have hc : |(a:ℝ)-(d+1/2)*√6| ≤ 2*(3/4)^n := abs_le.mpr (by constructor <;> linarith)
  obtain ⟨h2,_,h3,_,h6,_⟩ := roots_bounds
  refine ⟨a, ⟨⟨b, ?_⟩, ⟨c, ?_⟩⟩, d, ?_⟩
  · rw [Int.cast_natCast]
    exact lt_of_le_of_lt (divide_error (by linarith) ha) hsmall
  · rw [Int.cast_natCast]
    exact lt_of_le_of_lt (divide_error (by linarith) hb) hsmall
  · exact lt_of_le_of_lt (divide_error (by linarith) hc) hquarter

lemma half_gap {x : ℝ} {d : ℕ} (h : |x-(d+1/2)| < 1/4) (j : ℤ) :
    1/4 ≤ |(j:ℝ)-x| := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  rcases le_or_gt j (d:ℤ) with hj | hj
  · have hj' : (j:ℝ) ≤ d := by exact_mod_cast hj
    linarith [neg_le_abs ((j:ℝ)-x)]
  · have hj' : (d:ℝ)+1 ≤ j := by exact_mod_cast hj
    linarith [le_abs_self ((j:ℝ)-x)]

lemma discrepancy_returns (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℕ, returns δ t ∧ ∀ n, 1/4 ≤ |discrepancy (n+t) - discrepancy n| := by
  obtain ⟨t, ht, d, hd⟩ := simultaneous δ hδ
  refine ⟨t,ht,fun n => ?_⟩
  have hl := half_gap hd ((Nat.count common (n+t):ℤ) - Nat.count common n)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hl
  unfold discrepancy
  rw [Nat.cast_add n t]
  convert hl using 2
  ring

end BeattyEscape
end

theorem OMA.solution : OMA.R_oeis_a346308_R2.H1 := by
  exact BeattyEscape.escape BeattyEscape.discrepancy BeattyEscape.stable_inc
    BeattyEscape.discrepancy_returns

