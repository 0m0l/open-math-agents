import Mathlib

/-!
# Line bundles with meromorphic transition functions and `H^1(X, M^x)`

Source: https://mathoverflow.net/questions/447197 (question body and comments
discussing the short exact sequence `1 -> O^x -> M^x -> Div -> 0`, the quotient
`Pic(X) / im(Div(X))` for `H^1(X, M^x)`, its triviality when every line bundle
comes from a Cartier divisor versus nontriviality when `Div(X)` misses `Pic(X)`
as on a Hopf manifold, the distinction between `H^1` and `H^2`, and extending a
meromorphic section across poles by twisting by a divisor).

## Formalized claims

Using explicit Cech cochains on an index type `I` for a commutative short exact
sequence `0 -> A -> B -> C -> 0` (written additively, modeling
`1 -> O^x -> M^x -> Div -> 0`):

1. Exactness in degree 1: for any Cech short exact sequence `0 -> A -> B -> C -> 0`,
   the connecting sequence `H^0(C) -> H^1(A) -> H^1(B) -> H^1(C)` is exact at
   `H^1(A)` and `H^1(B)`. In particular, when `H^1(C) = 0`, `H^1(A) -> H^1(B)` is
   surjective (so `H^1(B) ~= H^1(A) / im(delta)` = `Pic(X) / im(Div(X))`), and
   when `delta` is also surjective, `H^1(B) = 0`.
2. Flasque vanishing of divisor cohomology: for any open cover `U : I -> Set P`
   and family of abelian groups `G : P -> Type`, the Cech cohomology `H^1` and
   `H^2` of the divisor-type flasque presheaf `i |-> (x : U i) -> G x` vanish
   identically.
3. Nontriviality contrast: on the standard 3-open cover of `S^1` (pairwise
   connected intersections, empty triple intersection), the constant sheaf `ℤ`
   gives a Cech short exact sequence `0 -> ℤ -> ℤ -> 0 -> 0` with `H^1(C) = 0`,
   `H^0(C) = 0`, and `H^1(B) ~= ℤ` (hence nontrivial).
4. Extending a meromorphic section via a divisor twist: given local transition
   data `s_i - s_j = ord_i - ord_j` and a global divisor `D : P -> ℤ` with
   `D(x) >= -s_i(x)` on each `U_i`, the twisted section `s_i + D` satisfies the
   same cocycle relation and is regular (nonnegative) everywhere.

## What is not formalized

The analytic sheaf of meromorphic functions on a complex manifold, the
Chen-Kerr-Lewis theorem that `H^q(X, M^x) != 0` for some `q >= 2` iff
`dim X >= 2`, and the explicit complex-analytic Hopf manifold are not
formalized.

Credit: @yhay81
-/

namespace OMA.S_mo_447197

structure CechData (I : Type) where
  C0 : I → Type
  C1 : I → I → Type
  C2 : I → I → I → Type
  [g0 : ∀ i, AddCommGroup (C0 i)]
  [g1 : ∀ i j, AddCommGroup (C1 i j)]
  [g2 : ∀ i j k, AddCommGroup (C2 i j k)]
  r10 : ∀ i j, C0 i →+ C1 i j
  r11 : ∀ i j, C0 j →+ C1 i j
  r20 : ∀ i j k, C1 j k →+ C2 i j k
  r21 : ∀ i j k, C1 i k →+ C2 i j k
  r22 : ∀ i j k, C1 i j →+ C2 i j k
  dd0 : ∀ i j k (a : ∀ l, C0 l), r20 i j k (r11 j k (a k) - r10 j k (a j)) -
      r21 i j k (r11 i k (a k) - r10 i k (a i)) +
      r22 i j k (r11 i j (a j) - r10 i j (a i)) = 0

instance {I : Type} (F : CechData I) (i : I) : AddCommGroup (F.C0 i) := F.g0 i
instance {I : Type} (F : CechData I) (i j : I) : AddCommGroup (F.C1 i j) := F.g1 i j
instance {I : Type} (F : CechData I) (i j k : I) : AddCommGroup (F.C2 i j k) := F.g2 i j k

def C0All {I : Type} (F : CechData I) : Type := ∀ i, F.C0 i
def C1All {I : Type} (F : CechData I) : Type := ∀ i j, F.C1 i j
def C2All {I : Type} (F : CechData I) : Type := ∀ i j k, F.C2 i j k

instance {I : Type} (F : CechData I) : AddCommGroup (C0All F) :=
  inferInstanceAs (AddCommGroup (∀ i, F.C0 i))
instance {I : Type} (F : CechData I) : AddCommGroup (C1All F) :=
  inferInstanceAs (AddCommGroup (∀ i j, F.C1 i j))
instance {I : Type} (F : CechData I) : AddCommGroup (C2All F) :=
  inferInstanceAs (AddCommGroup (∀ i j k, F.C2 i j k))

def d0 {I : Type} (F : CechData I) : C0All F →+ C1All F where
  toFun a i j := F.r11 i j (a j) - F.r10 i j (a i)
  map_zero' := by
    funext i j
    change F.r11 i j 0 - F.r10 i j 0 = 0
    rw [map_zero, map_zero, sub_self]
  map_add' a b := by
    funext i j
    change F.r11 i j (a j + b j) - F.r10 i j (a i + b i) =
      (F.r11 i j (a j) - F.r10 i j (a i)) + (F.r11 i j (b j) - F.r10 i j (b i))
    rw [map_add, map_add]; abel

def d1 {I : Type} (F : CechData I) : C1All F →+ C2All F where
  toFun b i j k := F.r20 i j k (b j k) - F.r21 i j k (b i k) + F.r22 i j k (b i j)
  map_zero' := by
    funext i j k
    change F.r20 i j k 0 - F.r21 i j k 0 + F.r22 i j k 0 = 0
    rw [map_zero, map_zero, map_zero, sub_self, add_zero]
  map_add' a b := by
    funext i j k
    change F.r20 i j k (a j k + b j k) - F.r21 i j k (a i k + b i k) + F.r22 i j k (a i j + b i j) =
      (F.r20 i j k (a j k) - F.r21 i j k (a i k) + F.r22 i j k (a i j)) +
      (F.r20 i j k (b j k) - F.r21 i j k (b i k) + F.r22 i j k (b i j))
    rw [map_add, map_add, map_add]; abel

def Z0 {I : Type} (F : CechData I) : AddSubgroup (C0All F) := (d0 F).ker
def Z1 {I : Type} (F : CechData I) : AddSubgroup (C1All F) := (d1 F).ker
def B1 {I : Type} (F : CechData I) : AddSubgroup (Z1 F) where
  carrier := { z | ∃ a : C0All F, d0 F a = z.1 }
  zero_mem' := ⟨0, map_zero (d0 F)⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [map_add, ha, hb]; rfl
  neg_mem' := by
    rintro x ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    rw [map_neg, ha]; rfl

def H1 {I : Type} (F : CechData I) : Type := Z1 F ⧸ B1 F

instance {I : Type} (F : CechData I) : AddCommGroup (H1 F) :=
  inferInstanceAs (AddCommGroup (Z1 F ⧸ B1 F))

structure CechHom {I : Type} (F G : CechData I) where
  m0 : ∀ i, F.C0 i →+ G.C0 i
  m1 : ∀ i j, F.C1 i j →+ G.C1 i j
  m2 : ∀ i j k, F.C2 i j k →+ G.C2 i j k
  comm10 : ∀ i j x, m1 i j (F.r10 i j x) = G.r10 i j (m0 i x)
  comm11 : ∀ i j x, m1 i j (F.r11 i j x) = G.r11 i j (m0 j x)
  comm20 : ∀ i j k x, m2 i j k (F.r20 i j k x) = G.r20 i j k (m1 j k x)
  comm21 : ∀ i j k x, m2 i j k (F.r21 i j k x) = G.r21 i j k (m1 i k x)
  comm22 : ∀ i j k x, m2 i j k (F.r22 i j k x) = G.r22 i j k (m1 i j x)

structure CechSES {I : Type} (A B C : CechData I) where
  ι : CechHom A B
  π : CechHom B C
  ι0_inj : ∀ i, Function.Injective (ι.m0 i)
  ι1_inj : ∀ i j, Function.Injective (ι.m1 i j)
  ι2_inj : ∀ i j k, Function.Injective (ι.m2 i j k)
  π0_surj : ∀ i, Function.Surjective (π.m0 i)
  π1_surj : ∀ i j, Function.Surjective (π.m1 i j)
  ex0 : ∀ i y, π.m0 i y = 0 ↔ ∃ x, ι.m0 i x = y
  ex1 : ∀ i j y, π.m1 i j y = 0 ↔ ∃ x, ι.m1 i j x = y
  ex2 : ∀ i j k y, π.m2 i j k y = 0 ↔ ∃ x, ι.m2 i j k x = y

def mapZ1 {I : Type} {F G : CechData I} (f : CechHom F G) : Z1 F →+ Z1 G where
  toFun z := ⟨fun i j => f.m1 i j (z.1 i j), by
    funext i j k
    have hz : d1 F z.1 i j k = 0 := congrFun (congrFun (congrFun z.2 i) j) k
    change G.r20 i j k (f.m1 j k (z.1 j k)) - G.r21 i j k (f.m1 i k (z.1 i k)) +
      G.r22 i j k (f.m1 i j (z.1 i j)) = 0
    rw [← f.comm20, ← f.comm21, ← f.comm22, ← map_sub, ← map_add]
    change f.m2 i j k (d1 F z.1 i j k) = 0
    rw [hz, map_zero]⟩
  map_zero' := Subtype.ext (funext fun i => funext fun j => map_zero (f.m1 i j))
  map_add' a b := Subtype.ext (funext fun i => funext fun j => map_add (f.m1 i j) (a.1 i j) (b.1 i j))

def mapH1 {I : Type} {F G : CechData I} (f : CechHom F G) : H1 F →+ H1 G :=
  QuotientAddGroup.lift (B1 F) ((QuotientAddGroup.mk' (B1 G)).comp (mapZ1 f)) (by
    intro z hz
    obtain ⟨a, ha⟩ := hz
    change QuotientAddGroup.mk' (B1 G) (mapZ1 f z) = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨fun i => f.m0 i (a i), ?_⟩
    funext i j
    have hij : d0 F a i j = z.1 i j := congrFun (congrFun ha i) j
    change G.r11 i j (f.m0 j (a j)) - G.r10 i j (f.m0 i (a i)) = f.m1 i j (z.1 i j)
    rw [← hij, ← f.comm11, ← f.comm10, ← map_sub]
    rfl)

def flasqueData {I P : Type} (U : I → Set P) (G : P → Type) [∀ x, AddCommGroup (G x)] :
    CechData I where
  C0 i := ∀ x : { y : P // y ∈ U i }, G x.1
  C1 i j := ∀ x : { y : P // y ∈ U i ∧ y ∈ U j }, G x.1
  C2 i j k := ∀ x : { y : P // y ∈ U i ∧ y ∈ U j ∧ y ∈ U k }, G x.1
  g0 _ := Pi.addCommGroup
  g1 _ _ := Pi.addCommGroup
  g2 _ _ _ := Pi.addCommGroup
  r10 _ _ := { toFun := fun a x => a ⟨x.1, x.2.1⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  r11 _ _ := { toFun := fun a x => a ⟨x.1, x.2.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  r20 _ _ _ := { toFun := fun b x => b ⟨x.1, x.2.2.1, x.2.2.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  r21 _ _ _ := { toFun := fun b x => b ⟨x.1, x.2.1, x.2.2.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  r22 _ _ _ := { toFun := fun b x => b ⟨x.1, x.2.1, x.2.2.1⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  dd0 i j k a := by
    funext x
    change (a k ⟨x.1, x.2.2.2⟩ - a j ⟨x.1, x.2.2.1⟩) -
      (a k ⟨x.1, x.2.2.2⟩ - a i ⟨x.1, x.2.1⟩) +
      (a j ⟨x.1, x.2.2.1⟩ - a i ⟨x.1, x.2.1⟩) = 0
    abel

def triC2 (i j k : Fin 3) : Type := PLift (i = j ∨ j = k ∨ i = k) → ℤ

instance instAddCommGroupTriC2 (i j k : Fin 3) : AddCommGroup (triC2 i j k) :=
  Pi.addCommGroup

def triCoverS1 : CechData (Fin 3) where
  C0 _ := ℤ
  C1 _ _ := ℤ
  C2 := triC2
  g2 _ _ _ := instAddCommGroupTriC2 _ _ _
  r10 _ _ := AddMonoidHom.id ℤ
  r11 _ _ := AddMonoidHom.id ℤ
  r20 _ _ _ := { toFun := fun n _ => n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  r21 _ _ _ := { toFun := fun n _ => n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  r22 _ _ _ := { toFun := fun n _ => n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  dd0 i j k a := by
    funext _
    change (a k - a j) - (a k - a i) + (a j - a i) = (0 : ℤ)
    abel

def zeroData (I : Type) : CechData I where
  C0 _ := Unit
  C1 _ _ := Unit
  C2 _ _ _ := Unit
  r10 _ _ := 0
  r11 _ _ := 0
  r20 _ _ _ := 0
  r21 _ _ _ := 0
  r22 _ _ _ := 0
  dd0 _ _ _ _ := rfl

theorem main : (∀ {I : Type} {A B C : CechData I} (S : CechSES A B C), (∀ x : H1 A, mapH1 S.ι x = 0 ↔ ∃ c : Z0 C, ∃ b : C0All B, (∀ i, S.π.m0 i (b i) = c.1 i) ∧ ∃ z : Z1 A, x = QuotientAddGroup.mk' (B1 A) z ∧ ∀ i j, S.ι.m1 i j (z.1 i j) = d0 B b i j) ∧ (∀ y : H1 B, mapH1 S.π y = 0 ↔ ∃ x : H1 A, mapH1 S.ι x = y) ∧ ((∀ z : Z1 C, ∃ a : C0All C, d0 C a = z.1) → ∀ y : H1 B, ∃ x : H1 A, mapH1 S.ι x = y) ∧ ((∀ z : Z1 C, ∃ a : C0All C, d0 C a = z.1) → (∀ z : Z1 A, ∃ c : Z0 C, ∃ b : C0All B, (∀ i, S.π.m0 i (b i) = c.1 i) ∧ ∀ i j, S.ι.m1 i j (z.1 i j) = d0 B b i j) → ∀ y : H1 B, y = 0)) ∧ (∀ {I P : Type} (U : I → Set P) (G : P → Type) [∀ x, AddCommGroup (G x)], (∀ x : P, ∃ i : I, x ∈ U i) → (∀ z : Z1 (flasqueData U G), ∃ a : C0All (flasqueData U G), d0 (flasqueData U G) a = z.1) ∧ (∀ y : H1 (flasqueData U G), y = 0) ∧ (∀ w : ∀ i j k, ∀ x : { y : P // y ∈ U i ∧ y ∈ U j ∧ y ∈ U k }, G x.1, (∀ i j k l (x : P) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l), w j k l ⟨x, hj, hk, hl⟩ - w i k l ⟨x, hi, hk, hl⟩ + w i j l ⟨x, hi, hj, hl⟩ - w i j k ⟨x, hi, hj, hk⟩ = 0) → ∃ b : ∀ i j, ∀ x : { y : P // y ∈ U i ∧ y ∈ U j }, G x.1, ∀ i j k (x : P) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k), b j k ⟨x, hj, hk⟩ - b i k ⟨x, hi, hk⟩ + b i j ⟨x, hi, hj⟩ = w i j k ⟨x, hi, hj, hk⟩)) ∧ (∃ (S : CechSES triCoverS1 triCoverS1 (zeroData (Fin 3))), (∀ y : H1 (zeroData (Fin 3)), y = 0) ∧ (∀ c : Z0 (zeroData (Fin 3)), c = 0) ∧ Nonempty (H1 triCoverS1 ≃+ ℤ) ∧ (∃ y : H1 triCoverS1, y ≠ 0)) ∧ (∀ {I P : Type} (U : I → Set P) (ord : ∀ i, ∀ x : P, x ∈ U i → ℤ) (s : ∀ i, ∀ x : P, x ∈ U i → ℤ) (D : P → ℤ), (∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), s i x hi - s j x hj = ord i x hi - ord j x hj) → (∀ i x (hx : x ∈ U i), 0 ≤ s i x hx + D x) → (∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), (s i x hi + D x) - (s j x hj + D x) = ord i x hi - ord j x hj) ∧ (∀ i x (hx : x ∈ U i), 0 ≤ s i x hx + D x)) := by sorry

end OMA.S_mo_447197
