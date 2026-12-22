import OMAStatements.S_mo_227033
import Mathlib

-- Problem: mo-227033
-- Upstream: https://mathoverflow.net/questions/227033
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_227033

namespace OMA.Aux_mo_227033

theorem restrict {G A H : Type} [Group G] [AddCommGroup A] [Group H]
    (f : GrpHom H G) (a b : Cocycle3 G A) (h : Cohomologous3 a b) :
    Cohomologous3 (pullback3 f a) (pullback3 f b) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun x y => β (f.toFun x) (f.toFun y), fun x y z => ?_⟩
  simp only [pullback3, hβ, coboundary3Fn, f.map_mul]

theorem prism {G A : Type} [Group G] [AddCommGroup A] (a : Cocycle3 G A) (c : G) :
    Cohomologous3 (pullback3 (innerAut c) a) a := by
  let f := innerAut c
  have slide (x : G) : f.toFun x * c = c * x := by
    change c * x * c⁻¹ * c = _
    group
  refine ⟨fun x y => -(a.fn c x y - a.fn (f.toFun x) c y +
    a.fn (f.toFun x) (f.toFun y) c), fun x y z => ?_⟩
  have h₀ := a.cocycle c x y z
  have h₁ := a.cocycle (f.toFun x) c y z
  have h₂ := a.cocycle (f.toFun x) (f.toFun y) c z
  have h₃ := a.cocycle (f.toFun x) (f.toFun y) (f.toFun z) c
  rw [slide] at h₁ h₂ h₃
  change a.fn (f.toFun x) (f.toFun y) (f.toFun z) - a.fn x y z = _
  simp only [coboundary3Fn, f.map_mul]
  linear_combination (norm := abel) h₁ - h₀ - h₂ + h₃

theorem scale (x : Z12) : (1288 : ℕ) • x = (4 : ℕ) • x := by
  have h : (12 : ℕ) • x = 0 := by cases x <;> rfl
  rw [show 1288 = 107 * 12 + 4 by decide, add_smul, mul_smul, h, smul_zero, zero_add]

end OMA.Aux_mo_227033

open OMA.Aux_mo_227033

theorem OMA.solution : type_of% @OMA.S_mo_227033.main := by
  refine ⟨?_, ?_, ?_, by decide, ?_⟩
  · intro G A _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro β
      refine ⟨⟨coboundary3Fn β, ?_⟩, rfl⟩
      intro x y z w
      simp only [coboundary3Fn, mul_assoc]
      abel
    · intro a
      exact ⟨fun _ _ => 0, by simp [coboundary3Fn]⟩
    · rintro a b ⟨β, h⟩
      refine ⟨fun x y => -β x y, fun x y z => ?_⟩
      rw [← neg_sub, h]
      simp only [coboundary3Fn]
      abel
    · rintro a b d ⟨β, h⟩ ⟨γ, k⟩
      refine ⟨fun x y => β x y + γ x y, fun x y z => ?_⟩
      rw [← sub_add_sub_cancel _ (b.fn x y z), h, k]
      simp only [coboundary3Fn]
      abel
    · intro H _ f a b
      exact restrict f a b
    · intros
      rfl
  · intro G A _ _ a c
    refine ⟨prism a c, ?_⟩
    intro H _ j₁ j₂ h
    have e : j₂ = (innerAut c).comp j₁ := by
      have he : j₂.toFun = ((innerAut c).comp j₁).toFun := funext h
      cases j₂
      simp only [GrpHom.comp, innerAut] at he ⊢
      congr 1
    rw [e]
    exact restrict j₁ _ _ (prism a c)
  · intro K _ φ₁ φ₂
    constructor
    · rintro ⟨ψ, i, hi, hψ, h⟩
      refine ⟨fun p => ⟨i.toFun p.fst, p.snd⟩, fun q => ⟨ψ.toFun q.fst, q.snd⟩,
        fun p => ?_, fun q => ?_, ?_⟩
      · simp [hψ]
      · simp [hi]
      · rintro ⟨x, b⟩ ⟨y, d⟩
        cases b <;> simp [semiMul, actZ2, i.map_mul, h, hi]
    · rintro ⟨c, hc, h⟩
      have inv : φ₁.toHom.toFun c = c⁻¹ := by
        exact (inv_eq_of_mul_eq_one_right hc).symm
      refine ⟨fun p => ⟨if p.snd then p.fst * c else p.fst, p.snd⟩,
        fun q => ⟨if q.snd then q.fst * c⁻¹ else q.fst, q.snd⟩,
        ?_, ?_, fun _ => rfl, ?_⟩
      · rintro ⟨x, b⟩
        cases b <;> simp
      · rintro ⟨x, b⟩
        cases b <;> simp
      · rintro ⟨x, b⟩ ⟨y, d⟩
        cases b <;> cases d <;>
          simp [semiMul, actZ2, h, φ₁.toHom.map_mul, inv, mul_assoc]
  · intro B _ res cor _ hc ht
    have transfer (x : Z12) : cor (res x) = (4 : ℕ) • x := (ht x).trans (scale x)
    constructor
    · intro x hx
      have hz := hc 0 0
      rw [zero_add] at hz
      rw [← transfer, hx]
      exact add_left_cancel (show cor 0 + cor 0 = cor 0 + 0 by rw [← hz, add_zero])
    · intro x y hx hy he
      have h := congrArg cor he
      rw [transfer, transfer, show 4 = 3 + 1 by rfl, add_smul, add_smul,
        hx, hy, zero_add, zero_add, one_smul, one_smul] at h
      exact h
