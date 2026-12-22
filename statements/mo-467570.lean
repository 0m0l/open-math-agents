import Mathlib
/-! # Galois action on étale path torsors
https://mathoverflow.net/questions/467570

Groupoid form of the restriction argument. A and B are the geometric and arithmetic
étale fundamental groupoids, i is base change on paths, and q is projection to the
fundamental groupoid of the field (written with its single base object). The rational
points provide the two loop sections. Exactness is needed only at the source point.
-/
namespace OMA.S_mo_467570
open CategoryTheory
universe u
 theorem main : ∀ {A B : Type u} [Groupoid A] [Groupoid B] (i : A ⥤ B)
    {G : Type u} [Group G] (q : ∀ {a b : B}, (a ⟶ b) → G)
    (_hq : ∀ {a b c : B} (p : a ⟶ b) (r : b ⟶ c), q (p ≫ r) = q r * q p)
    (x y : A) (p₀ : x ⟶ y) (_hgeom : ∀ {a b : A} (p : a ⟶ b), q (i.map p) = 1)
    (_hex : ∀ t : i.obj x ⟶ i.obj x, q t = 1 → ∃ s : x ⟶ x, i.map s = t)
    [i.Faithful] (sx : G → (i.obj x ⟶ i.obj x)) (sy : G → (i.obj y ⟶ i.obj y))
    (_hx : ∀ g, q (sx g) = g) (_hy : ∀ g, q (sy g) = g)
    (_mx : ∀ g h, sx (g*h) = sx h ≫ sx g) (_my : ∀ g h, sy (g*h) = sy h ≫ sy g),
    (∀ t : i.obj x ⟶ i.obj y, (∃ p : x ⟶ y, i.map p = t) ↔ q t = 1) ∧
    ∃ act : G → (x ⟶ y) → (x ⟶ y), (∀ p, act 1 p = p) ∧
      (∀ g h p, act (g*h) p = act g (act h p)) ∧
      ∀ g p, i.map (act g p) = inv (sx g) ≫ i.map p ≫ sy g := by sorry
end OMA.S_mo_467570
