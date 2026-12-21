import OMAStatements.S_mo_347210
import Mathlib

namespace OMA.S_mo_347210

noncomputable section

def fixHead {n : ℕ} (f : Word (n+1) → ℝ) (b : Bool) (x : Word n) :=
  f (Fin.cons b x)

def copyHead {n : ℕ} (f : Word (n+1) → ℝ) (i : Fin n) (x : Word n) :=
  f (Fin.cons (x i) x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-208345.lean#L218-L222 (via LTS Wiki)
theorem sum_word_cons {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Word (n + 1) → M) :
    ∑ w, f w = ∑ w : Word n, (f (Fin.cons true w) + f (Fin.cons false w)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Fintype.sum_bool _

theorem score_step {n : ℕ} {r g : ℝ} {w : Vis} (hr : 0 < r) (hg : 0 < g)
    (hw : Allowed w) (f : Word (n+1) → ℝ) :
    (r + g + ∑ i, w n i) * score r g w f =
      r * score r g w (fixHead f true) + g * score r g w (fixHead f false) +
      ∑ i, w n i * score r g w (copyHead f i) := by
  let D := r + g + ∑ i, w n i
  have hd : D ≠ 0 :=
    (add_pos_of_pos_of_nonneg (add_pos hr hg) (Finset.sum_nonneg fun i _ => (hw n i).1)).ne'
  have hbranch (x : Word n) (b : Bool) :
      D * (mass r g w (n+1) (Fin.cons b x) * f (Fin.cons b x)) =
      base r g b * (mass r g w n x * fixHead f b x) +
        ∑ i : Fin n, if x i = b then w n i * (mass r g w n x * copyHead f i x) else 0 := by
    simp only [mass, Fin.tail_cons, Fin.cons_zero, Fin.cons_succ]
    calc
      _ = (base r g b + ∑ i : Fin n, if x i = b then w n i else 0) *
        (mass r g w n x * f (Fin.cons b x)) := by
          dsimp [D] at hd ⊢
          field_simp
      _ = _ := by
        rw [add_mul, Finset.sum_mul]
        refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
        intro i _
        by_cases hi : x i = b <;> simp [hi, copyHead]
  have hword (x : Word n) :
      D * (mass r g w (n+1) (Fin.cons true x) * f (Fin.cons true x) +
           mass r g w (n+1) (Fin.cons false x) * f (Fin.cons false x)) =
      r * (mass r g w n x * fixHead f true x) +
      g * (mass r g w n x * fixHead f false x) +
      ∑ i, w n i * (mass r g w n x * copyHead f i x) := by
    rw [mul_add, hbranch, hbranch, add_add_add_comm, ← Finset.sum_add_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
    intro i _
    cases h : x i <;> simp
  rw [score, sum_word_cons, Finset.mul_sum]
  dsimp [D] at hword
  simp_rw [hword]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  simp only [score, Finset.mul_sum]

theorem mass_nonneg {r g : ℝ} {w : Vis} (hr : 0 < r) (hg : 0 < g)
    (hw : Allowed w) (n : ℕ) (x : Word n) : 0 ≤ mass r g w n x := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass]
    refine mul_nonneg (ih _) (div_nonneg (add_nonneg ?_ ?_) ?_)
    · unfold base
      split <;> positivity
    · apply Finset.sum_nonneg
      intro i _
      split
      · exact (hw n i).1
      · exact le_rfl
    · exact add_nonneg (add_nonneg hr.le hg.le) (Finset.sum_nonneg fun i _ => (hw n i).1)

theorem mass_sum {r g : ℝ} {w : Vis} (hr : 0 < r) (hg : 0 < g)
    (hw : Allowed w) (n : ℕ) : ∑ x, mass r g w n x = 1 := by
  induction n with
  | zero => simp [Word, mass]
  | succ n ih =>
    have h := score_step (n := n) hr hg hw (fun _ => 1)
    simp only [score, fixHead, copyHead, mul_one, ih] at h
    have hd : (r + g + ∑ i, w n i) ≠ 0 :=
      (add_pos_of_pos_of_nonneg (add_pos hr hg) (Finset.sum_nonneg fun i _ => (hw n i).1)).ne'
    apply mul_left_cancel₀ hd
    simpa only [mul_one] using h

namespace ConstantUrn

private def count {n : ℕ} (x : Word n) (b : Bool) : ℕ :=
  ∑ i, if x i = b then 1 else 0

private def rise (z u : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (z + (i : ℝ) * u)

private theorem rise_succ (z u : ℝ) (j : ℕ) :
    rise z u (j + 1) = rise z u j * (z + (j : ℝ) * u) :=
  Finset.prod_range_succ _ _

private theorem count_succ {n : ℕ} (x : Word (n+1)) (b : Bool) :
    count x b = count (Fin.tail x) b + (if x 0 = b then 1 else 0) := by
  unfold count
  rw [Fin.sum_univ_succ, add_comm]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/oeis-a108393.R1.H2.R1.lean#L154-L157 (via LTS Wiki)
-- Adapt the indicator sum identity to constant real visibility.
private theorem same_weight {n : ℕ} (x : Word (n+1)) (u : ℝ) :
    (∑ i : Fin n, if x i.succ = x 0 then uniform u n i else 0) =
      (count (Fin.tail x) (x 0) : ℝ) * u := by
  unfold count uniform
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, nsmul_eq_mul, mul_one]
  rfl

private theorem formula {n : ℕ} (r g u : ℝ) (x : Word n) :
    mass r g (uniform u) n x =
      (rise r u (count x true) * rise g u (count x false)) / rise (r + g) u n := by
  induction n with
  | zero => simp [mass, count, rise]
  | succ n ih =>
    have htotal : (∑ i : Fin n, uniform u n i) = (n : ℝ) * u := by simp [uniform]
    rw [mass, ih, same_weight, htotal, div_mul_div_comm, rise_succ,
      count_succ x true, count_succ x false]
    cases hx : x 0 <;> simp [base, rise_succ] <;> ring

end ConstantUrn

open ConstantUrn in
theorem exchange {n : ℕ} (r g u : ℝ) (x : Word n) (e : Equiv.Perm (Fin n)) :
    mass r g (uniform u) n (x ∘ e) = mass r g (uniform u) n x := by
  have h (b : Bool) : count (x ∘ e) b = count x b :=
    Equiv.sum_comp e (fun i => if x i = b then 1 else 0)
  rw [formula, formula, h, h]

theorem fix_sm {n : ℕ} {f : Word (n+1) → ℝ} (h : SM f) (b : Bool) :
    SM (fixHead f b) := by
  intro x y
  refine (h (Fin.cons b x) (Fin.cons b y)).trans_eq ?_
  unfold fixHead
  congr 2 <;> funext i <;> cases i using Fin.cases <;> simp

theorem copy_sm {n : ℕ} {f : Word (n+1) → ℝ} (h : SM f) (j : Fin n) :
    SM (copyHead f j) := by
  intro x y
  refine (h (Fin.cons (x j) x) (Fin.cons (y j) y)).trans_eq ?_
  unfold copyHead
  congr 2 <;> funext i <;> cases i using Fin.cases <;> simp

theorem swap_sm {n : ℕ} {f : Word (n+1) → ℝ} (h : SM f) (j : Fin n)
    (x : Word (n+1)) :
    let y := x ∘ Equiv.swap (0 : Fin (n+1)) j.succ
    f x + f y ≤ copyHead f j (Fin.tail x) + copyHead f j (Fin.tail y) := by
  intro y
  have h0 : y 0 = x j.succ := by simp [y]
  have hj : y j.succ = x 0 := by simp [y]
  have he (k : Fin n) (hk : k ≠ j) : y k.succ = x k.succ := by
    exact congrArg x (Equiv.swap_apply_of_ne_of_ne k.succ_ne_zero (Fin.succ_injective _ |>.ne hk))
  refine (h x y).trans_eq ?_
  unfold copyHead
  rcases le_total (x 0) (x j.succ) with hle | hle
  · rw [add_comm (f (x ⊓ y))]
    congr 2 <;> funext i <;> cases i using Fin.cases with
    | zero => simp [Fin.tail, h0, hj, sup_eq_right.mpr hle, inf_eq_left.mpr hle]
    | succ k =>
      by_cases hk : k = j
      · subst k
        simp [Fin.tail, hj, sup_eq_left.mpr hle, inf_eq_right.mpr hle]
      · simp [Fin.tail, he k hk]
  · congr 2 <;> funext i <;> cases i using Fin.cases with
    | zero => simp [Fin.tail, h0, hj, sup_eq_left.mpr hle, inf_eq_right.mpr hle]
    | succ k =>
      by_cases hk : k = j
      · subst k
        simp [Fin.tail, hj, sup_eq_right.mpr hle, inf_eq_left.mpr hle]
      · simp [Fin.tail, he k hk]

/-- Spreading a pair apart while preserving its sum increases its total convex loss. -/
private theorem convex_spread {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {l x y u : ℝ} (hx : l ≤ x) (hy : l ≤ y) (hs : x + y = l + u) :
    φ x + φ y ≤ φ l + φ u := by
  rcases hx.eq_or_lt with he | hx
  · rw [he, show y = u by linarith]
  rcases hy.eq_or_lt with he | hy
  · rw [he, show x = u by linarith, add_comm]
  have hxu : x < u := by linarith
  have hyu : y < u := by linarith
  have h := (hφ.secant_mono_aux2 (Set.mem_univ _) (Set.mem_univ _) hx hxu).trans
    (hφ.secant_mono_aux3 (Set.mem_univ _) (Set.mem_univ _) hy hyu)
  rw [show u - y = x - l by linarith, div_le_div_iff_of_pos_right (sub_pos.mpr hx)] at h
  linarith

theorem weighted_sm {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    SM (fun x : Word n => φ (∑ i : Fin n, if x i then a i else 0)) := by
  intro x y
  apply convex_spread hφ
  · apply Finset.sum_le_sum
    intro i _
    simp only [Pi.inf_apply]
    rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;> simp [hx, hy, ha i]
  · apply Finset.sum_le_sum
    intro i _
    simp only [Pi.inf_apply]
    rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;> simp [hx, hy, ha i]
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.inf_apply, Pi.sup_apply]
    rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;> simp [hx, hy]

namespace Comparison

variable {n : ℕ} {r g : ℝ} {w : Vis}

theorem denom_pos (hr : 0 < r) (hg : 0 < g) (hw : Allowed w) (n : ℕ) :
    0 < r + g + ∑ i, w n i :=
  add_pos_of_pos_of_nonneg (add_pos hr hg) (Finset.sum_nonneg fun i _ => (hw n i).1)

theorem score_tail (hr : 0 < r) (hg : 0 < g) (hw : Allowed w) (f : Word n → ℝ) :
    score r g w (fun x : Word (n+1) => f (Fin.tail x)) = score r g w f := by
  apply mul_left_cancel₀ (denom_pos hr hg hw n).ne'
  rw [score_step hr hg hw]
  have hf (b) : fixHead (fun x : Word (n+1) => f (Fin.tail x)) b = f := by
    funext x
    simp [fixHead]
  have hc (i) : copyHead (fun x : Word (n+1) => f (Fin.tail x)) i = f := by
    funext x
    simp [copyHead]
  simp only [hf, hc, ← Finset.sum_mul, add_mul]

theorem score_exchange (r g u : ℝ) (f : Word n → ℝ) (e : Equiv.Perm (Fin n)) :
    score r g (uniform u) (fun x => f (x ∘ e)) = score r g (uniform u) f := by
  unfold score
  let E : Equiv.Perm (Word n) := e.symm.arrowCongr (Equiv.refl Bool)
  refine Fintype.sum_equiv E _ _ ?_
  intro x
  change _ = mass r g (uniform u) n (x ∘ e) * f (x ∘ e)
  rw [exchange]

/-- Under a constant visibility law, copying any one of the previous colors
in place of the newest color increases the expected supermodular payoff. -/
theorem copy_increases (hr : 0 < r) (hg : 0 < g) {u : ℝ} (hu : Allowed (uniform u))
    {f : Word (n+1) → ℝ} (h : SM f) (j : Fin n) :
    score r g (uniform u) f ≤ score r g (uniform u) (copyHead f j) := by
  let e := Equiv.swap (0 : Fin (n+1)) j.succ
  let F := fun x : Word (n+1) => copyHead f j (Fin.tail x)
  have hsum : score r g (uniform u) f + score r g (uniform u) (fun x => f (x ∘ e)) ≤
      score r g (uniform u) F + score r g (uniform u) (fun x => F (x ∘ e)) := by
    unfold score
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (swap_sm h j x) (mass_nonneg hr hg hu _ _)
  rw [score_exchange r g u f e, score_exchange r g u F e] at hsum
  have he : score r g (uniform u) F = score r g (uniform u) (copyHead f j) :=
    score_tail hr hg hu _
  rw [he] at hsum
  linarith only [hsum]

end Comparison

namespace Comparison

variable {n : ℕ} {r g : ℝ} {w : Vis}

/-- Unnormalized expectation, with old law u and weights v on the new draw. -/
def nextValue (r g : ℝ) (u v : Vis) (f : Word (n+1) → ℝ) :=
  r * score r g u (fixHead f true) + g * score r g u (fixHead f false) +
    ∑ i, v n i * score r g u (copyHead f i)

theorem old_order (hr : 0 < r) (hg : 0 < g) (hw : Allowed w)
    {u v : Vis} (ih : ∀ f : Word n → ℝ, SM f → score r g u f ≤ score r g v f)
    {f : Word (n+1) → ℝ} (hf : SM f) :
    nextValue r g u w f ≤ nextValue r g v w f := by
  refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum ?_)
  · exact mul_le_mul_of_nonneg_left (ih _ (fix_sm hf true)) hr.le
  · exact mul_le_mul_of_nonneg_left (ih _ (fix_sm hf false)) hg.le
  · exact fun i _ => mul_le_mul_of_nonneg_left (ih _ (copy_sm hf i)) (hw n i).1

/-- Relative to a constant benchmark u, the unnormalized excess over its
expected payoff has a nonnegative coefficient for every visible parent. -/
theorem next_order (hr : 0 < r) (hg : 0 < g) {u : ℝ} (hu : Allowed (uniform u))
    {v w : Vis} (hvw : ∀ i, v n i ≤ w n i)
    {f : Word (n+1) → ℝ} (hf : SM f) :
    nextValue r g (uniform u) v f - (r + g + ∑ i, v n i) * score r g (uniform u) f ≤
    nextValue r g (uniform u) w f - (r + g + ∑ i, w n i) * score r g (uniform u) f := by
  have h : (∑ i, v n i * (score r g (uniform u) (copyHead f i) - score r g (uniform u) f)) ≤
      ∑ i, w n i * (score r g (uniform u) (copyHead f i) - score r g (uniform u) f) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hvw i) (sub_nonneg.mpr (copy_increases hr hg hu hf i))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  unfold nextValue
  simp only [add_mul]
  linarith only [h]

theorem compare (hr : 0 < r) (hg : 0 < g) (hw : Allowed w)
    {L U : ℝ} (hl : Allowed (uniform L)) (hu : Allowed (uniform U))
    (bound : ∀ t i, L ≤ w t i ∧ w t i ≤ U) (n : ℕ) (f : Word n → ℝ) (hf : SM f) :
    score r g (uniform L) f ≤ score r g w f ∧ score r g w f ≤ score r g (uniform U) f := by
  induction n with
  | zero => simp [score, mass]
  | succ n ih =>
    have he : nextValue r g w w f = (r + g + ∑ i, w n i) * score r g w f :=
      (score_step hr hg hw f).symm
    have hd := denom_pos hr hg hw n
    constructor
    · have h₁ := old_order hr hg hw (u := uniform L) (v := w)
        (fun t h => (ih t h).1) hf
      have h₂ := next_order hr hg hl (v := uniform L) (w := w)
        (fun i => (bound n i).1) hf
      have h₃ : nextValue r g (uniform L) (uniform L) f =
          (r + g + ∑ i, uniform L n i) * score r g (uniform L) f :=
        (score_step hr hg hl f).symm
      rw [h₃, sub_self] at h₂
      rw [he] at h₁
      exact (mul_le_mul_iff_right₀ hd).mp ((sub_nonneg.mp h₂).trans h₁)
    · have h₁ := old_order hr hg hw (u := w) (v := uniform U)
        (fun t h => (ih t h).2) hf
      have h₂ := next_order hr hg hu (v := w) (w := uniform U)
        (fun i => (bound n i).2) hf
      have h₃ : nextValue r g (uniform U) (uniform U) f =
          (r + g + ∑ i, uniform U n i) * score r g (uniform U) f :=
        (score_step hr hg hu f).symm
      rw [h₃, sub_self] at h₂
      rw [he] at h₁
      exact (mul_le_mul_iff_right₀ hd).mp (h₁.trans (sub_nonpos.mp h₂))

end Comparison

end
end OMA.S_mo_347210

open OMA.S_mo_347210

theorem OMA.solution : type_of% @OMA.S_mo_347210.main := by
  intro r g hr hg w L U hL hLU hU bound n
  have hl : Allowed (uniform L) := fun _ _ => ⟨hL, hLU.trans hU⟩
  have hu : Allowed (uniform U) := fun _ _ => ⟨hL.trans hLU, hU⟩
  have hw : Allowed w := fun t i => ⟨hL.trans (bound t i).1, (bound t i).2.trans hU⟩
  have hs := Comparison.compare hr hg hw hl hu bound n
  refine ⟨⟨mass_nonneg hr hg hw n, mass_sum hr hg hw n⟩, hs, ?_⟩
  exact fun a ha φ hφ => hs _ (weighted_sm a ha φ hφ)
