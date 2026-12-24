import OMAReductions.R_mo_370312_R1

namespace OMA.R_mo_370312_R1_H2_R1

open AlgebraicGeometry CategoryTheory
open OMA.S_mo_370312 (IsProjectiveOver IsUniruled)

/-- Surface base case: `Y` has topological Krull dimension `2`. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (X Y : Scheme.{0})
    (pX : X ⟶ Spec (CommRingCat.of k))
    (pY : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y),
    f ≫ pY = pX →
    ConnectedSpace X → ConnectedSpace Y →
    Smooth pX → Smooth pY →
    IsProjectiveOver (CommRingCat.of k) pX →
    IsProjectiveOver (CommRingCat.of k) pY →
    AlgebraicGeometry.Surjective f →
    topologicalKrullDim Y = 2 →
    (∀ y : Y, ConnectedSpace (f.fiber y)) →
    (∀ y : Y, Smooth (f.fiberToSpecResidueField y)) →
    (∀ y : Y, ¬ IsUniruled (f.fiberToSpecResidueField y)) →
    Flat f

/-- Higher-dimensional base case: `Y` has topological Krull dimension strictly greater than `2`. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (X Y : Scheme.{0})
    (pX : X ⟶ Spec (CommRingCat.of k))
    (pY : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y),
    f ≫ pY = pX →
    ConnectedSpace X → ConnectedSpace Y →
    Smooth pX → Smooth pY →
    IsProjectiveOver (CommRingCat.of k) pX →
    IsProjectiveOver (CommRingCat.of k) pY →
    AlgebraicGeometry.Surjective f →
    (2 : WithBot ℕ∞) < topologicalKrullDim Y →
    (∀ y : Y, ConnectedSpace (f.fiber y)) →
    (∀ y : Y, Smooth (f.fiberToSpecResidueField y)) →
    (∀ y : Y, ¬ IsUniruled (f.fiberToSpecResidueField y)) →
    Flat f

theorem main : H1 → H2 → OMA.R_mo_370312_R1.H2 := by
  intro h1 h2 k _ _ X Y pX pY f hOver hX hY hsX hsY hpX hpY hf hdim hc hs hn
  by_cases h2dim : topologicalKrullDim Y = 2
  · exact h1 k X Y pX pY f hOver hX hY hsX hsY hpX hpY hf h2dim hc hs hn
  · have hgt : (2 : WithBot ℕ∞) < topologicalKrullDim Y := by
      cases hd : topologicalKrullDim Y with
      | bot =>
        rw [hd] at hdim
        exact absurd hdim (not_lt_of_ge bot_le)
      | coe a =>
        cases a with
        | top => exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 2)
        | coe m =>
          rw [hd] at hdim h2dim
          have h1m : 1 < m := by
            exact_mod_cast hdim
          have hm2 : m ≠ 2 := by
            intro h
            apply h2dim
            subst h
            rfl
          have h2m : 2 < m := by omega
          have h2m' : ((2 : ℕ) : ℕ∞) < (m : ℕ∞) := Nat.cast_lt.mpr h2m
          exact WithBot.coe_lt_coe.mpr h2m'
    exact h2 k X Y pX pY f hOver hX hY hsX hsY hpX hpY hf hgt hc hs hn

end OMA.R_mo_370312_R1_H2_R1
