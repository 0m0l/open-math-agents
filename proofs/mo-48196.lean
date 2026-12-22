import OMAStatements.S_mo_48196
import Mathlib

-- Problem: mo-48196
-- Upstream: https://mathoverflow.net/questions/48196
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P_mo_48196
open OMA.S_mo_48196

theorem cancelA {Obj : Type} (G : GroupoidData Obj) {x y z : Obj} (f : G.Hom x y)
    (g : G.Hom x z) : G.comp f (G.comp (G.inv f) g) = g := by
  rw [← G.comp_assoc, G.comp_inv, G.id_comp]

theorem cancelB {Obj : Type} (G : GroupoidData Obj) {x y z : Obj} (f : G.Hom x y)
    (g : G.Hom y z) : G.comp (G.inv f) (G.comp f g) = g := by
  rw [← G.comp_assoc, G.inv_comp, G.id_comp]

theorem cancelR {Obj : Type} (G : GroupoidData Obj) {x y z : Obj} (f : G.Hom x y)
    (g : G.Hom y z) : G.comp (G.comp f g) (G.inv g) = f := by
  rw [G.comp_assoc, G.comp_inv, G.comp_id]

theorem cancelS {Obj : Type} (G : GroupoidData Obj) {x y z : Obj} (f : G.Hom x z)
    (g : G.Hom y z) : G.comp (G.comp f (G.inv g)) g = f := by
  rw [G.comp_assoc, G.inv_comp, G.comp_id]

theorem isoIff {Obj : Type} (G : GroupoidData Obj) (x y : Obj) (t₁ t₂ : DiagTwoFiber G x y) :
    DiagTwoFiberIso G t₁ t₂ ↔ fiberToHom G t₁ = fiberToHom G t₂ := by
  constructor
  · rintro ⟨m⟩
    have h : G.comp t₁.α (fiberToHom G t₂) = t₁.β := by
      unfold fiberToHom
      rw [← m.comm_α, G.comp_assoc, cancelA, m.comm_β]
    rw [← cancelB G t₁.α (fiberToHom G t₂), h]
    rfl
  · intro h
    refine ⟨⟨G.comp t₁.α (G.inv t₂.α), cancelS G _ _, ?_⟩⟩
    unfold fiberToHom at h
    rw [G.comp_assoc, ← h, cancelA]

theorem secEq {Obj : Type} (G : GroupoidData Obj) (x y : Obj) (f : G.Hom x y) :
    fiberToHom G (homToFiber G f) = f := by
  have h := cancelB G (G.id x) f
  rw [G.id_comp] at h
  exact h

theorem monoIff {Obj : Type} (G : GroupoidData Obj) :
    DiagIsMono G ↔ HasTrivialStabilizers G := by
  constructor
  · intro h x f
    have := (isoIff G x x _ _).1 (h x x (homToFiber G f) (homToFiber G (G.id x)))
    rwa [secEq, secEq] at this
  · intro h x y t₁ t₂
    rw [isoIff]
    have := h x (G.comp (fiberToHom G t₁) (G.inv (fiberToHom G t₂)))
    rw [← cancelS G (fiberToHom G t₁) (fiberToHom G t₂), this, G.id_comp]

theorem mu2 (x : QNz) (h : InMu2 x) : InDVRUnit2 x := by
  have h1 : x.num * x.num * 1 = 1 * (x.den * x.den) := h
  have h2 : (x.num - x.den) * (x.num + x.den) = 0 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x.den x.num]
    omega
  rcases Int.mul_eq_zero.1 h2 with h3 | h3
  · exact ⟨1, 1, by decide, by decide, by omega⟩
  · exact ⟨-1, 1, by decide, by decide, by omega⟩

def site : StackSiteData Bool where
  Hom X Y := PLift (Y = true → X = true)
  id _ := ⟨fun h => h⟩
  comp f g := ⟨fun h => f.down (g.down h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  IsScheme X := X = true
  IsEtaleSurj _ := True
  IsSmoothSurj _ := True
  etale_id _ := trivial
  etale_comp _ _ := trivial
  etale_imp_smooth _ := trivial
  smooth_comp _ _ := trivial
  scheme_iso_inv _ g _ _ h := g.down h

end OMA.P_mo_48196

open OMA.S_mo_48196 OMA.P_mo_48196 in
theorem OMA.solution : type_of% @OMA.S_mo_48196.main := by
  refine ⟨?_, ⟨?_, mu2, ?_⟩, ?_, ?_, ?_⟩
  · intro Obj G
    refine ⟨?_, isoIff G, secEq G, ?_, monoIff G⟩
    · intro x y t₁ t₂ m₁ m₂
      rw [← cancelR G m₁.γ t₂.α, ← cancelR G m₂.γ t₂.α, m₁.comm_α, m₂.comm_α]
    · intro x y t
      rw [isoIff, secEq]
  · intro h
    have := (monoIff _).1 h () true
    exact Bool.noConfusion this
  · rintro ⟨a, b, ha, hb, h⟩
    have h' : (2 : Int) * b = a * 1 := h
    omega
  · intro Obj S X
    refine ⟨fun h => ⟨X, h, S.id X, S.etale_id X⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨A, ⟨U, hU, e, he⟩, p, hp⟩
      exact ⟨U, hU, S.comp e p, S.smooth_comp (S.etale_imp_smooth he) hp⟩
    · rintro ⟨U, hU, p, hp⟩
      exact ⟨U, ⟨U, hU, S.id U, S.etale_id U⟩, p, hp⟩
    · rintro ⟨A, ⟨U, hU, e, he⟩, p, hp⟩
      exact ⟨U, hU, S.comp e p, S.etale_comp he hp⟩
    · rintro ⟨U, hU, p, hp⟩
      exact ⟨U, ⟨U, hU, S.id U, S.etale_id U⟩, p, hp⟩
  · intro Obj S X _ hn
    refine ⟨S.etale_id X, S.etale_imp_smooth (S.etale_id X), ?_⟩
    rintro U hU p ⟨g, h1, h2⟩
    exact hn (S.scheme_iso_inv p g h1 h2 hU)
  · exact ⟨Bool, site, false, ⟨true, rfl, ⟨fun _ => rfl⟩, trivial⟩, Bool.noConfusion,
      ⟨true, rfl, ⟨fun _ => rfl⟩, trivial⟩⟩
