import Mathlib

/-!
# fundamental group of varieties with the same closed fiber

Source: https://mathoverflow.net/questions/164616
Credit: @qadmium
Convention: use the unpointed category of finite étale covers. On a connected
geometric generic fibre this determines, and is determined by, the full profinite
fundamental group (Stacks Project, Theorem 58.6.2 and Lemma 58.3.11).
The question specifies no base points or connectedness hypothesis; for a
disconnected fibre this compares its components up to permutation.
-/

namespace OMA.S_mo_164616

open CategoryTheory AlgebraicGeometry

noncomputable section

abbrev Base (p : ℕ) [Fact p.Prime] := Spec (CommRingCat.of ℤ_[p])

def modP (p : ℕ) [Fact p.Prime] : Spec (CommRingCat.of (ZMod p)) ⟶ Base p :=
  Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p)))

def geometricGeneric (p : ℕ) [Fact p.Prime] :
    Spec (CommRingCat.of (AlgebraicClosure ℚ_[p])) ⟶ Base p :=
  Spec.map (CommRingCat.ofHom
    ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])))

abbrev Covers (X : Scheme.{0}) :=
  ObjectProperty.FullSubcategory (fun Y : Over X => IsFinite Y.hom ∧ Etale Y.hom)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (X₁ X₂ : Over (Base p)),
      Smooth X₁.hom → IsProper X₁.hom →
      Smooth X₂.hom → IsProper X₂.hom →
      Nonempty ((Over.pullback (modP p)).obj X₁ ≅ (Over.pullback (modP p)).obj X₂) →
      Nonempty (Covers ((Over.pullback (geometricGeneric p)).obj X₁).left ≌
                Covers ((Over.pullback (geometricGeneric p)).obj X₂).left) := by
  sorry

end

end OMA.S_mo_164616
