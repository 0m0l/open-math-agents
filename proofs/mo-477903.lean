import OMAStatements.S_mo_477903
import Mathlib

-- Problem: mo-477903
-- Upstream: https://mathoverflow.net/questions/477903
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_477903
namespace OMA.Aux_mo_477903

noncomputable section

abbrev P := ℂ × ℂ × ℂ
def A (r : ℂ) (p : P) := p.1 + r * p.2.1 + r ^ 2 * p.2.2
def B (r : ℂ) (p : P) := p.1 + r ^ 2 * p.2.1 + r * p.2.2
def T (p : P) := p.1 + p.2.1 + p.2.2
def invF (r a b t : ℂ) : P :=
  ((t+a+b)/3, (t+r^2*a+r*b)/3, (t+r*a+r^2*b)/3)

variable {r : ℂ} (h : r^2 + r + 1 = 0)
include h

lemma cube : r^3 = 1 := by
  linear_combination (r-1)*h

lemma back (p : P) : invF r (A r p) (B r p) (T p) = p := by
  rcases p with ⟨x,y,z⟩
  simp only [invF, A, B, T, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (y+z)/3*h
  · linear_combination ((x+2*(r-1)*y+(r^2-r+1)*z)/3)*h
  · linear_combination ((x+2*(r-1)*z+(r^2-r+1)*y)/3)*h

lemma onto (a b t : ℂ) :
    quotientMap r (invF r a b t) = (a^3,b^3,a*b,t) := by
  have ha : A r (invF r a b t) = a := by
    unfold A invF
    dsimp
    linear_combination ((t+2*(r-1)*a+(r^2-r+1)*b)/3)*h
  have hb : B r (invF r a b t) = b := by
    unfold B invF
    dsimp
    linear_combination ((t+2*(r-1)*b+(r^2-r+1)*a)/3)*h
  have ht : T (invF r a b t) = t := by
    unfold T invF
    dsimp
    linear_combination (a+b)/3*h
  let p := invF r a b t
  change (A r p ^ 3, B r p ^ 3, A r p * B r p, T p) = _
  unfold p
  rw [ha,hb,ht]

lemma shiftA (p : P) : A r (cycShift p) = r^2 * A r p := by
  simp only [A, cycShift]
  linear_combination -(p.2.1+r*p.2.2)*(cube h)

lemma shiftB (p : P) : B r (cycShift p) = r * B r p := by
  simp only [B, cycShift]
  linear_combination -p.2.1*(cube h)

lemma invariant (p : P) : quotientMap r (cycShift p) = quotientMap r p := by
  change (A r (cycShift p) ^ 3, B r (cycShift p) ^ 3,
    A r (cycShift p) * B r (cycShift p), T (cycShift p)) =
    (A r p ^ 3, B r p ^ 3, A r p * B r p, T p)
  rw [shiftA h, shiftB h, mul_pow, mul_pow, pow_right_comm r 2 3, cube h]
  simp only [one_pow, one_mul, Prod.mk.injEq, true_and, T, cycShift]
  constructor
  · linear_combination A r p * B r p * (cube h)
  · ring

lemma roots {x y : ℂ} (e : x^3 = y^3) :
    x = y ∨ x = r*y ∨ x = r^2*y := by
  have f : (x-y)*(x-r*y)*(x-r^2*y) = 0 := by
    linear_combination e + (x-y)*(-x*y+(r-1)*y^2)*h
  simp only [mul_eq_zero, sub_eq_zero] at f
  tauto

end
end OMA.Aux_mo_477903

open OMA.Aux_mo_477903

theorem OMA.solution : type_of% @OMA.S_mo_477903.main := by
  intro r h
  refine ⟨invariant h, ?_, ?_⟩
  · intro x y z w
    constructor
    · rintro ⟨p, e⟩
      simp only [quotientMap, Prod.mk.injEq] at e
      rcases e with ⟨rfl,rfl,rfl,rfl⟩
      exact (mul_pow _ _ 3).symm
    · intro e
      by_cases hx : x = 0
      · subst x
        rw [zero_mul] at e
        have hz : z = 0 := by simpa using e.symm
        obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 3 by decide)
        exact ⟨invF r 0 b w, by rw [onto h, hb, hz]; norm_num⟩
      · obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < 3 by decide)
        have hn : a ≠ 0 := by
          intro he
          apply hx
          rw [← ha, he]
          norm_num
        refine ⟨invF r a (z/a) w, ?_⟩
        rw [onto h, div_pow, ha, ← e, mul_div_cancel_left₀ _ hx, mul_div_cancel₀ _ hn]
  · intro p q
    constructor
    · intro e
      have coords (s : P) (hs : quotientMap r s = quotientMap r q) :
          A r q ^ 3 = A r s ^ 3 ∧ B r q ^ 3 = B r s ^ 3 ∧
          A r q * B r q = A r s * B r s ∧ T q = T s := by
        simpa only [quotientMap, Prod.mk.injEq, A, B, T] using hs.symm
      have eqOf (s : P) (hs : quotientMap r s = quotientMap r q)
          (m : (A r q = 0 ∧ B r q = B r s) ∨ (A r q ≠ 0 ∧ A r q = A r s)) :
          q = s := by
        obtain ⟨ha, _, hab, ht⟩ := coords s hs
        have both : A r q = A r s ∧ B r q = B r s := by
          rcases m with ⟨hz,hb⟩ | ⟨hn,he⟩
          · rw [hz] at ha ⊢
            exact ⟨by symm; simpa using ha.symm, hb⟩
          · rw [← he] at hab
            exact ⟨he, mul_left_cancel₀ hn hab⟩
        calc
          q = invF r (A r q) (B r q) (T q) := (back h q).symm
          _ = invF r (A r s) (B r s) (T s) := by rw [both.1,both.2,ht]
          _ = s := back h s
      have e₁ := (invariant h p).trans e
      have e₂ := (invariant h (cycShift p)).trans e₁
      by_cases hz : A r q = 0
      · rcases roots h (coords p e).2.1 with m | m | m
        · exact Or.inl (eqOf p e (.inl ⟨hz,m⟩))
        · exact Or.inr (.inl (eqOf _ e₁ (.inl ⟨hz, by rw [shiftB h, m]⟩)))
        · right; right
          apply eqOf _ e₂
          left
          exact ⟨hz, by rw [shiftB h, shiftB h, m, pow_two, mul_assoc]⟩
      · rcases roots h (coords p e).1 with m | m | m
        · exact Or.inl (eqOf p e (.inr ⟨hz,m⟩))
        · right; right
          apply eqOf _ e₂
          right
          refine ⟨hz, ?_⟩
          rw [shiftA h, shiftA h, m]
          linear_combination -r * A r p * (cube h)
        · exact Or.inr (.inl (eqOf _ e₁ (.inr ⟨hz, by rw [shiftA h, m]⟩)))
    · rintro (rfl | rfl | rfl) <;> simp only [invariant h]
