import Mathlib
/-! # Local characterization of semistability
https://mathoverflow.net/questions/33793

DVR counterexample: the standard semistable affine curve XY=π². Use
ℤ localized at (2), or any DVR with reduction modulo π³ identified with
ℤ/8 sending π to 2. The chart rings are specified by presentations via
their universal mapping properties. No principal open containing the
closed crossing admits the requested étale map.
-/
namespace OMA.S_mo_33793
def Model (V R : Type) [CommRing V] [CommRing R] [Algebra V R] (c : V) (x y : R) : Prop :=
  x*y = algebraMap V R c ∧ ∀ (T : Type) [CommRing T] [Algebra V T] (a b : T), a*b = algebraMap V T c → ∃! f : R →ₐ[V] T, f x = a ∧ f y = b

theorem main : ∀ (V R A : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing R] [Algebra V R] [CommRing A] [Algebra V A] (π : V) (_ : Irreducible π) (q : V →+* ZMod 8), q π = 2 → ∀ (x y : R) (u v : A), Model V R (π^2) x y → Model V A π u v → ∀ (o : R →+* ZMod 2), o.comp (algebraMap V R) = (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).comp q → o x = 0 → o y = 0 → ∀ s : R, o s ≠ 0 → ¬ ∃ g : A →ₐ[V] Localization.Away s, g.toRingHom.Etale := by sorry
end OMA.S_mo_33793
