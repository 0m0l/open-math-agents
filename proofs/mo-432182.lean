import OMAStatements.S_mo_432182
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Source: https://mathoverflow.net/questions/432182
-- Credit: @PianothShaveck
-- Crux. Keep the actual weighted fibers. A composite fiber is a dependent
-- sum. In a group the fibers are torsors, and a shear of the middle
-- extension prevents any natural uniform choice of trivializations.

noncomputable section
namespace FiberLoss
open OMA.S_mo_432182 Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : X → ℝ} {f : X → Y} {g : Y → Z}

def combine (f : X → Y) (g : Y → Z) (z : Z) :
    Fib (g ∘ f) z ≃ (Σ y : Fib g z, Fib f y.val) where
  toFun x := ⟨⟨f x.val,x.property⟩,⟨x.val,rfl⟩⟩
  invFun x := ⟨x.2.val,by rw [Function.comp_apply,x.2.property,x.1.property]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y,hy⟩,⟨x,hx⟩⟩
    change f x = y at hx
    subst y
    rfl

lemma push (p : X → ℝ) (f : X → Y) (g : Y → Z) :
    mass (mass p f) g = mass p (g ∘ f) := by
  funext z
  unfold mass
  rw [← Fintype.sum_sigma (fun u : (Σ y : Fib g z, Fib f y.val) => p u.2.val)]
  exact (Fintype.sum_equiv (combine f g z).symm _ _ fun _ => rfl)

lemma nonneg (hp : ∀ x, 0 ≤ p x) (f : X → Y) (y : Y) : 0 ≤ mass p f y :=
  Finset.sum_nonneg fun x _ => hp x.val

lemma vanish (hp : ∀ x, 0 ≤ p x) {y : Y} (h : mass p f y = 0) (x : Fib f y) :
    p x.val = 0 := by
  exact le_antisymm ((Finset.single_le_sum (f := fun x : Fib f y => p x.val)
    (fun t _ => hp t.val) (Finset.mem_univ x)).trans_eq h) (hp x.val)

lemma chain (hp : ∀ x, 0 ≤ p x) (f : X → Y) (g : Y → Z) (z : Z) (x : Fib (g ∘ f) z) :
    post p (g ∘ f) z x =
      post (mass p f) g z (combine f g z x).1 *
      post p f (combine f g z x).1.val (combine f g z x).2 := by
  unfold post
  rw [push]
  by_cases h : mass p f (combine f g z x).1.val = 0
  · have e := vanish hp h (combine f g z x).2
    change p x.val = 0 at e
    simp [h,e]
  · change p x.val / _ = _ / _ * (p x.val / _)
    rw [div_mul_div_comm, mul_comm _ (p x.val), mul_div_mul_right _ _ h]

lemma weight (hp : ∀ x, 0 ≤ p x) (f : X → Y) (y : Y) (x : Fib f y) :
    mass p f y * (post p f y x * log (post p f y x)) =
      p x.val * log (p x.val) - p x.val * log (mass p f y) := by
  by_cases hx : p x.val = 0
  · simp [post,hx]
  have hm : mass p f y ≠ 0 := fun h => hx (vanish hp h x)
  rw [post, Real.log_div hx hm, ← mul_assoc, mul_div_cancel₀ _ hm]
  ring

lemma together (p : X → ℝ) (f : X → Y) :
    (∑ y, ∑ x : Fib f y, p x.val) = ∑ x, p x := by
  rw [← Fintype.sum_sigma (fun u : (Σ y, Fib f y) => p u.2.val)]
  exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv f) _ _ fun _ => rfl

lemma valuation (hp : ∀ x, 0 ≤ p x) (f : X → Y) :
    pp p = loss p f * pp (mass p f) := by
  unfold pp loss entropy
  rw [← Real.exp_add]
  congr 1
  simp_rw [mul_neg,Finset.mul_sum,weight hp,Finset.sum_sub_distrib,
    ← Finset.sum_mul,Finset.sum_neg_distrib]
  rw [Finset.sum_sub_distrib,together (fun x => p x * log (p x)) f]
  unfold mass
  ring

lemma trans (hp : ∀ x, 0 ≤ p x) (f : X → Y) (g : Y → Z) :
    loss p (g ∘ f) = loss p f * loss (mass p f) g := by
  apply mul_right_cancel₀ (show pp (mass p (g ∘ f)) ≠ 0 from (Real.exp_pos _).ne')
  rw [← valuation hp, mul_assoc, ← push, ← valuation (nonneg hp f), ← valuation hp]

lemma kernel {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] (f : G →* H) :
    loss (fun _ : G => (Fintype.card G : ℝ)⁻¹) f = (Nat.card f.ker : ℝ) := by
  let c : ℝ := (Fintype.card G : ℝ)⁻¹
  have n : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hc : 0 < c := inv_pos.mpr n
  have d : (0 : ℝ) < Nat.card f.ker := by exact_mod_cast Nat.card_pos
  have e (y : H) (x : Fib f y) :
      mass (fun _ => c) f y = (Nat.card f.ker : ℝ) * c := by
    obtain ⟨x,rfl⟩ := x
    have hc' : Fintype.card (Fib f (f x)) = Nat.card f.ker := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr (f.fiberEquivKer x)
    simp [mass,hc']
  have t (y : H) (x : Fib f y) : mass (fun _ => c) f y *
      (post (fun _ => c) f y x * log (post (fun _ => c) f y x)) =
      -(c * log (Nat.card f.ker : ℝ)) := by
    rw [weight (fun _ => hc.le), e y x, Real.log_mul d.ne' hc.ne']
    ring
  change loss (fun _ => c) f = _
  unfold loss entropy
  simp_rw [mul_neg,Finset.mul_sum,t,Finset.sum_neg_distrib]
  rw [neg_neg,together (fun _ => c * log (Nat.card f.ker : ℝ)) f]
  conv_rhs => rw [← Real.exp_log d]
  congr 1
  simp [c,← mul_assoc,n.ne']

lemma obstruction :
    ∃ σ : Four ≃+ Four, (∀ x, (σ x).1 = x.1) ∧ (∀ b, σ (0,b) = (0,b)) ∧
      ¬ ∃ e : Four ≃ Bit × Bit, ∀ x, e (σ x) = e x := by
  let σ : Four ≃+ Four :=
    { toFun := fun x => (x.1,x.2 + x.1)
      invFun := fun x => (x.1,x.2 - x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_add' := fun x y => by simp [add_add_add_comm] }
  refine ⟨σ,fun _ => rfl,fun _ => by simp [σ],?_⟩
  rintro ⟨e,h⟩
  have ht := congrArg Prod.snd (e.injective (h (1,0)))
  exact one_ne_zero (show (1 : Bit) = 0 by simpa [σ] using ht)

end FiberLoss

open FiberLoss in
theorem OMA.solution : type_of% @OMA.S_mo_432182.main := by
  refine ⟨?_,fun _ _ _ _ _ _ f => kernel f,obstruction⟩
  intro X Y Z _ _ _ p hp _ f g
  exact ⟨fun z => ⟨combine f g z,fun x => ⟨rfl,rfl,chain hp f g z x⟩⟩,
    valuation hp f,trans hp f g⟩
