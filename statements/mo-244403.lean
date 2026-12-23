import Mathlib

/-!
# What's the connection between Galois objects and Galois closed objects?

Source: https://mathoverflow.net/questions/244403
Credit: @marcusbuffett
-/

namespace OMA.S_mo_244403

open scoped BigOperators

open CategoryTheory CategoryTheory.PreGaloisCategory

/-- In a Galois category a connected object is Galois closed precisely
when every map to it from a Galois object is an isomorphism. In particular
every Galois closed connected object is Galois. The covering maps here
are epimorphisms between connected objects. -/
theorem main : ∀ (C : Type*) [Category C] [GaloisCategory C]
    (X : C) [IsConnected X],
    let closed := ∀ (Y : C) [IsConnected Y] (f : Y ⟶ X) [Epi f],
      ∃ s : X ⟶ Y, s ≫ f = 𝟙 X
    (closed ↔ ∀ (A : C) [IsGalois A] (f : A ⟶ X), IsIso f) ∧
      (closed → IsGalois X) := by
  sorry

end OMA.S_mo_244403
