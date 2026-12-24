import OMAStatements.S_oeis_a093343
import Mathlib

-- Credit: @Zihanbubu
/-!
An inverse-count criterion for Ordowski's conjecture. This does not posit
an asymptotic formula (or even a specific growth scale) for either count.
P2 alone supplies the window estimate. Strict growth also rules out the
finite-set default value of Nat.nth on BOTH sides.
-/
namespace OMA.R_oeis_a093343_R1

open OMA.S_oeis_a093343 Filter Asymptotics
open scoped Classical Topology

/-- Relative cancellation between the two counts at the same cutoff. -/
def H1 : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ x : ℕ in atTop,
    (Nat.count P1 x : ℝ) ≤ (1+d) * Nat.count P2 x ∧
    (Nat.count P2 x : ℝ) ≤ (1+d) * Nat.count P1 x

/-- Each fixed multiplicative window adds a positive fraction to the
second count; the fraction may depend arbitrarily on the window. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℕ in atTop,
    ∃ y : ℕ, (y : ℝ) ≤ (1+e)*x ∧ (1+d) * Nat.count P2 x < (Nat.count P2 y : ℝ)

lemma inf_of_gain (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ᶠ x : ℕ in atTop, ∃ y, Nat.count P x < Nat.count P y) :
    (Set.ofPred P).Infinite := by
  intro hf
  obtain ⟨m, hm⟩ := hf.bddAbove
  obtain ⟨x, ⟨y,hy⟩, hx⟩ := (h.and (eventually_gt_atTop m)).exists
  obtain ⟨z, hz, hp⟩ := Nat.exists_of_count_lt_count hy
  exact (hx.trans_le hz.1).not_ge (hm hp)

lemma inverse_le (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : (Set.ofPred P).Infinite) (c : ℝ)
    (w : ∀ᶠ x : ℕ in atTop, ∃ y : ℕ, (y : ℝ) ≤ c * x ∧ Nat.count P x < Nat.count Q y) :
    ∀ᶠ n : ℕ in atTop, (Nat.nth Q n : ℝ) ≤ c * Nat.nth P n := by
  filter_upwards [(Nat.nth_strictMono h).tendsto_atTop.eventually w] with n hn
  obtain ⟨y, h₁, h₂⟩ := hn
  rw [Nat.count_nth_of_infinite h] at h₂
  exact (Nat.cast_le.mpr (Nat.nth_lt_of_lt_count h₂).le).trans h₁

lemma windows (h : H1) (g : H2) {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℕ in atTop, ∃ y : ℕ, (y : ℝ) ≤ (1+e)*x ∧
      Nat.count P1 x < Nat.count P2 y ∧ Nat.count P2 x < Nat.count P1 y ∧ x < y := by
  obtain ⟨d, hd, w⟩ := g e he
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h d hd)
  filter_upwards [eventually_ge_atTop m, w] with x hx hw
  obtain ⟨y, hy, hy'⟩ := hw
  have c : Nat.count P2 x < Nat.count P2 y := by
    have : (Nat.count P2 x : ℝ) < Nat.count P2 y := by
      nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (Nat.count P2 x))]
    exact_mod_cast this
  have xy := Nat.lt_of_count_lt_count c
  refine ⟨y,hy,?_,?_,xy⟩
  · exact_mod_cast (hm x hx).1.trans_lt hy'
  · have eq := hy'.trans_le (hm y (hx.trans xy.le)).2
    exact_mod_cast (lt_of_mul_lt_mul_left eq (by linarith : (0:ℝ) ≤ 1+d))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a093343.main := by
  intro h g
  have w := windows h g (show (0:ℝ) < 1 by norm_num)
  have hi : (Set.ofPred P1).Infinite ∧ (Set.ofPred P2).Infinite := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 w
    constructor
    · apply inf_of_gain
      filter_upwards [eventually_ge_atTop m] with x hx
      obtain ⟨y,_,hxy,_,xy⟩ := hm x hx
      obtain ⟨z,_,_,hyz,_⟩ := hm y (hx.trans xy.le)
      exact ⟨z, hxy.trans hyz⟩
    · apply inf_of_gain
      filter_upwards [eventually_ge_atTop m] with x hx
      obtain ⟨y,_,_,hxy,xy⟩ := hm x hx
      obtain ⟨z,_,hyz,_,_⟩ := hm y (hx.trans xy.le)
      exact ⟨z, hxy.trans hyz⟩
  apply IsLittleO.of_bound
  intro e he
  have hw := windows h g he
  have ab := inverse_le P1 P2 hi.1 (1+e)
    (hw.mono fun _ ⟨y,hy,hc,_⟩ => ⟨y,hy,hc⟩)
  have ba := inverse_le P2 P1 hi.2 (1+e)
    (hw.mono fun _ ⟨y,hy,_,hc,_⟩ => ⟨y,hy,hc⟩)
  have t : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (m+1)] with n hn using by omega
  filter_upwards [t.eventually ab, t.eventually ba] with n hab hba
  change (b n : ℝ) ≤ (1+e)*a n at hab
  change (a n : ℝ) ≤ (1+e)*b n at hba
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (b n))]
  apply abs_le.mpr
  constructor
  · rcases le_total (a n : ℝ) (b n) with c|c
    · nlinarith [mul_le_mul_of_nonneg_left c he.le]
    · linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (b n))]
  · linarith

end OMA.R_oeis_a093343_R1
