import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 293725: Spectral Sequence for a Complex with Two Filtrations

A chain complex `(C, d)` (an abelian group with `d² = 0`) equipped with two ascending
filtrations `F` and `G` of `d`-invariant subgroups gives rise to the spectral sequence
`(E^r(C, F), d_r)` of `F`, together with two canonical filtrations induced by `G` on
each page:
* the **direct filtration** `G_q^dir E_p^r`, given by the image of `Z_p^r(C, F) ∩ G_q`,
* the **recurrent filtration** `G_q^rec E_p^{r+1}`, induced on `E_p^{r+1} ≅ H(E_p^r, d_r)`
  by the filtered differential `(E^r, d_r, G^dir)`.

We formalize:
1. The spectral sequence `(E^r(C, F), d_r)` with `d_r ∘ d_r = 0` and the canonical
   bijective homomorphism `E_p^{r+1} ≃ H(E_p^r, d_r)` for all `r ≥ 1` and `p ∈ ℤ`.
2. Universal compatibility of the second filtration: `d_r` preserves `G_q^dir`, and
   `G_q^dir E_p^{r+1} ⊆ G_q^rec E_p^{r+1}` always holds.
3. Deligne's strictness criterion (`IsStrictPair F G`): when `d` is strict with respect
   to `(F, G)`, the direct and recurrent filtrations coincide on every page
   (`G_q^dir E_p^{r+1} ↔ G_q^rec E_p^{r+1}`).
4. Non-degenerate positive witness: an explicit split bifiltered `ℤ³`-complex with
   non-zero differential satisfying `IsStrictPair` and having a non-zero class in
   `G_1^dir E_2^2`.
5. Non-degenerate counterexample witness: an explicit `ℤ³`-complex with two `d`-invariant
   filtrations where strictness fails and `G_1^dir E_2^2 ⊊ G_1^rec E_2^2` strictly.
-/

namespace OMA.S_mo_293725

/-! ## Abelian Groups, Subgroups, and Chain Complexes -/

/-- An abelian group with explicit operations and axioms. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

/-- A subgroup of an abelian group. -/
structure Subgroup (A : AbGroup) where
  mem : A.Carrier → Prop
  zero_mem : mem A.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (A.add x y)
  neg_mem : ∀ {x}, mem x → mem (A.neg x)

/-- A chain complex `(C, d)`: an abelian group `C` with an endomorphism `d` satisfying `d² = 0`. -/
structure ChainComplex where
  obj : AbGroup
  d : AbHom obj obj
  d_sq : ∀ x, d.toFun (d.toFun x) = obj.zero

/-- An ascending filtration `0 = F_0 ⊆ F_1 ⊆ ⋯ ⊆ C` of `d`-invariant subgroups (extended by `0`
for non-positive indices). -/
structure Filtration (C : ChainComplex) where
  level : Int → Subgroup C.obj
  zero_le : ∀ k, k ≤ 0 → ∀ x, (level k).mem x ↔ x = C.obj.zero
  mono : ∀ k x, (level k).mem x → (level (k + 1)).mem x
  d_inv : ∀ k x, (level k).mem x → (level k).mem (C.d.toFun x)

/-! ## Spectral Sequence Associated to a Filtration -/

/-- `r`-cycles at filtration level `p`: `Z_p^r = F_p ∩ d⁻¹(F_{p - r})`. -/
def ZCycle {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int) (x : C.obj.Carrier) : Prop :=
  (F.level p).mem x ∧ (F.level (p - (r : Int))).mem (C.d.toFun x)

/-- `r`-boundaries at filtration level `p`: `B_p^r = F_p ∩ d(F_{p + r - 1})`. -/
def BBdry {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int) (x : C.obj.Carrier) : Prop :=
  (F.level p).mem x ∧ ∃ y, (F.level (p + (r : Int) - 1)).mem y ∧ C.d.toFun y = x

/-- Denominator subgroup `D_p^r = Z_{p - 1}^{r - 1} + B_p^r` for `r ≥ 1`. -/
def DDenom {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int) (x : C.obj.Carrier) : Prop :=
  ∃ u v, ZCycle F (r - 1) (p - 1) u ∧ BBdry F r p v ∧ x = C.obj.add u v

/-- Quotient relation on `Z_p^r`: `x ~ y` iff `x - y ∈ D_p^r`. -/
def PageRel {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    (x y : { x // ZCycle F r p x }) : Prop :=
  DDenom F r p (C.obj.add x.1 (C.obj.neg y.1))

/-- The `(r, p)` term `E_p^r(C, F) = Z_p^r / D_p^r` of the spectral sequence. -/
def PageElem {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int) : Type :=
  Quot (PageRel F r p)

/-- Zero element of `E_p^r(C, F)`. -/
def pageZero {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int) : PageElem F r p :=
  Quot.mk _ ⟨C.obj.zero, (F.level p).zero_mem, by
    rw [C.d.map_zero]
    exact (F.level (p - (r : Int))).zero_mem⟩

/-- Addition on `Z_p^r`. -/
def zCycleAdd {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    (x y : { x // ZCycle F r p x }) : { x // ZCycle F r p x } :=
  ⟨C.obj.add x.1 y.1,
    (F.level p).add_mem x.2.1 y.2.1,
    by rw [C.d.map_add]; exact (F.level (p - (r : Int))).add_mem x.2.2 y.2.2⟩

/-- Negation on `Z_p^r`. -/
def zCycleNeg {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    (x : { x // ZCycle F r p x }) : { x // ZCycle F r p x } :=
  ⟨C.obj.neg x.1,
    (F.level p).neg_mem x.2.1,
    by rw [C.d.map_neg]; exact (F.level (p - (r : Int))).neg_mem x.2.2⟩

/-- Differential `d_r : E_p^r → E_{p - r}^r` on representatives. -/
def pageDiffRep {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    (x : { x // ZCycle F r p x }) : { y // ZCycle F r (p - (r : Int)) y } :=
  ⟨C.d.toFun x.1, x.2.2, by
    rw [C.d_sq]
    exact (F.level (p - (r : Int) - (r : Int))).zero_mem⟩

/-- Predicate expressing that `c : E_p^r` is a `d_r`-cycle, i.e. `d_r(c) = 0`. -/
def IsPageCycle {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    (c : PageElem F r p) : Prop :=
  ∃ x : { x // ZCycle F r p x }, Quot.mk _ x = c ∧
    DDenom F r (p - (r : Int)) (C.d.toFun x.1)

/-- Predicate expressing that `c₁, c₂ : E_p^r` differ by an element of `im(d_r : E_{p+r}^r → E_p^r)`. -/
def PageHomolRel {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    (c₁ c₂ : { c : PageElem F r p // IsPageCycle F r p c }) : Prop :=
  ∃ (x₁ x₂ : { x // ZCycle F r p x }) (a : { a // ZCycle F r (p + (r : Int)) a }),
    Quot.mk _ x₁ = c₁.1 ∧ Quot.mk _ x₂ = c₂.1 ∧
    DDenom F r p (C.obj.add (C.obj.add x₁.1 (C.obj.neg x₂.1)) (C.obj.neg (C.d.toFun a.1)))

/-- Homology `H(E_p^r, d_r)` of the `r`-th page at filtration level `p`. -/
def PageHomology {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int) : Type :=
  Quot (PageHomolRel F r p)

/-- Inclusion of `(r+1)`-cycles into `r`-cycles: `Z_p^{r+1} ⊆ Z_p^r`. -/
def zCycleSuccToCurr {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    (y : { y // ZCycle F (r + 1) p y }) : { x // ZCycle F r p x } :=
  ⟨y.1, y.2.1, by
    have hsub : p - ((r + 1 : Nat) : Int) + 1 = p - (r : Int) := by omega
    rw [← hsub]
    exact F.mono _ _ y.2.2⟩

/-! ## Second Filtration Induced on the Spectral Sequence -/

/-- The **direct filtration** `G_q^dir E_p^r`: classes in `E_p^r(C, F)` represented by
an element of `Z_p^r(C, F) ∩ G_q`. -/
def DirectFilt {C : ChainComplex} (F G : Filtration C) (r : Nat) (p q : Int)
    (c : PageElem F r p) : Prop :=
  ∃ x : { x // ZCycle F r p x }, (G.level q).mem x.1 ∧ Quot.mk _ x = c

/-- The **recurrent filtration** `G_q^rec E_p^{r+1}`: classes in `E_p^{r+1}(C, F)` whose
image in `H(E_p^r, d_r)` is represented by a `d_r`-cycle in `G_q^dir E_p^r`. -/
def RecurrentFilt {C : ChainComplex} (F G : Filtration C) (r : Nat) (p q : Int)
    (c : PageElem F (r + 1) p) : Prop :=
  ∃ (x : { x // ZCycle F r p x }) (y : { y // ZCycle F (r + 1) p y }),
    (G.level q).mem x.1 ∧
    DDenom F r (p - (r : Int)) (C.d.toFun x.1) ∧
    Quot.mk _ y = c ∧
    DDenom F r p (C.obj.add x.1 (C.obj.neg y.1))

/-- **Deligne's strictness condition** for the pair of filtrations `(F, G)`:
for all `p, q ∈ ℤ` and `r ≥ 1`,
`G_q ∩ (F_{p - r - 1} + d(F_{p - 1})) ⊆ (G_q ∩ F_{p - r - 1}) + d(G_q ∩ F_{p - 1})`. -/
def IsStrictPair {C : ChainComplex} (F G : Filtration C) : Prop :=
  ∀ (p q : Int) (r : Nat), 1 ≤ r → ∀ z,
    (G.level q).mem z →
    (∃ u v, (F.level (p - (r : Int) - 1)).mem u ∧ (F.level (p - 1)).mem v ∧
      z = C.obj.add u (C.d.toFun v)) →
    ∃ u' v',
      (G.level q).mem u' ∧ (F.level (p - (r : Int) - 1)).mem u' ∧
      (G.level q).mem v' ∧ (F.level (p - 1)).mem v' ∧
      z = C.obj.add u' (C.d.toFun v')

/-! ## Concrete `ℤ³` Witness Complexes -/

/-- Underlying abelian group `ℤ³`. -/
def int3AbGroup : AbGroup where
  Carrier := Int × Int × Int
  zero := (0, 0, 0)
  add x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  neg x := (-x.1, -x.2.1, -x.2.2)
  add_assoc := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩
    exact Prod.ext (Int.add_assoc a1 a2 a3) (Prod.ext (Int.add_assoc b1 b2 b3) (Int.add_assoc c1 c2 c3))
  zero_add := by
    rintro ⟨a, b, c⟩
    exact Prod.ext (Int.zero_add a) (Prod.ext (Int.zero_add b) (Int.zero_add c))
  add_zero := by
    rintro ⟨a, b, c⟩
    exact Prod.ext (Int.add_zero a) (Prod.ext (Int.add_zero b) (Int.add_zero c))
  add_left_neg := by
    rintro ⟨a, b, c⟩
    exact Prod.ext (Int.add_left_neg a) (Prod.ext (Int.add_left_neg b) (Int.add_left_neg c))
  add_comm := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    exact Prod.ext (Int.add_comm a1 a2) (Prod.ext (Int.add_comm b1 b2) (Int.add_comm c1 c2))

/-- Zero subgroup of an arbitrary abelian group. -/
def zeroSub (A : AbGroup) : Subgroup A where
  mem x := x = A.zero
  zero_mem := rfl
  add_mem := by rintro _ _ rfl rfl; exact A.zero_add A.zero
  neg_mem := by
    rintro _ rfl
    have h := A.add_left_neg A.zero
    rw [A.add_zero] at h
    exact h

/-- Full subgroup of an arbitrary abelian group. -/
def topSub (A : AbGroup) : Subgroup A where
  mem _ := True
  zero_mem := trivial
  add_mem _ _ := trivial
  neg_mem _ := trivial

/-- A two-step filtration `0 = F_0 ⊆ S = F_1 ⊆ C = F_2 = ⋯` from a `d`-invariant subgroup `S`. -/
def twoStepFiltration (C : ChainComplex) (S : Subgroup C.obj)
    (hinv : ∀ x, S.mem x → S.mem (C.d.toFun x)) : Filtration C where
  level k :=
    if k ≤ 0 then zeroSub C.obj
    else if k = 1 then S
    else topSub C.obj
  zero_le k hk x := by
    rw [if_pos hk]
    rfl
  mono k x hx := by
    change (if k ≤ 0 then zeroSub C.obj else if k = 1 then S else topSub C.obj).mem x at hx
    by_cases h1 : k ≤ 0
    · rw [if_pos h1] at hx
      change x = C.obj.zero at hx
      subst hx
      by_cases h2 : k + 1 ≤ 0
      · rw [if_pos h2]; rfl
      · rw [if_neg h2]
        by_cases h3 : k + 1 = 1
        · rw [if_pos h3]; exact S.zero_mem
        · rw [if_neg h3]; trivial
    · have h2 : ¬ k + 1 ≤ 0 := by omega
      have h3 : k + 1 ≠ 1 := by omega
      rw [if_neg h2, if_neg h3]
      trivial
  d_inv k x hx := by
    change (if k ≤ 0 then zeroSub C.obj else if k = 1 then S else topSub C.obj).mem x at hx
    by_cases h1 : k ≤ 0
    · rw [if_pos h1] at hx ⊢
      change x = C.obj.zero at hx
      subst hx
      exact C.d.map_zero
    · rw [if_neg h1] at hx ⊢
      by_cases h2 : k = 1
      · rw [if_pos h2] at hx ⊢
        exact hinv x hx
      · rw [if_neg h2]
        trivial

/-- Positive witness complex: `ℤ³` with differential `d(a, b, c) = (0, 0, a)`. -/
def posComplex : ChainComplex where
  obj := int3AbGroup
  d :=
    { toFun := fun x => (0, 0, x.1)
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_neg := fun _ => rfl }
  d_sq := fun _ => rfl

/-- Subgroup `{(0, 0, c)}` of `posComplex`. -/
def posSubC : Subgroup posComplex.obj where
  mem x := x.1 = 0 ∧ x.2.1 = 0
  zero_mem := ⟨rfl, rfl⟩
  add_mem := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨h1, h2⟩ ⟨h3, h4⟩; dsimp [posComplex, int3AbGroup] at *; exact ⟨by omega, by omega⟩
  neg_mem := by rintro ⟨_, _, _⟩ ⟨h1, h2⟩; dsimp [posComplex, int3AbGroup] at *; exact ⟨by omega, by omega⟩

/-- Subgroup `{(0, b, 0)}` of `posComplex`. -/
def posSubB : Subgroup posComplex.obj where
  mem x := x.1 = 0 ∧ x.2.2 = 0
  zero_mem := ⟨rfl, rfl⟩
  add_mem := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨h1, h2⟩ ⟨h3, h4⟩; dsimp [posComplex, int3AbGroup] at *; exact ⟨by omega, by omega⟩
  neg_mem := by rintro ⟨_, _, _⟩ ⟨h1, h2⟩; dsimp [posComplex, int3AbGroup] at *; exact ⟨by omega, by omega⟩

/-- First filtration on `posComplex`: `F_0 = 0`, `F_1 = {(0,0,c)}`, `F_{\ge 2} = ℤ³`. -/
def posF : Filtration posComplex :=
  twoStepFiltration posComplex posSubC (fun _ _ => ⟨rfl, rfl⟩)

/-- Second filtration on `posComplex`: `G_0 = 0`, `G_1 = {(0,b,0)}`, `G_{\ge 2} = ℤ³`. -/
def posG : Filtration posComplex :=
  twoStepFiltration posComplex posSubB (fun _ hx => ⟨rfl, hx.1⟩)

/-- Counterexample complex: `ℤ³` with differential `d(a, b, c) = (0, 0, a + b)`. -/
def negComplex : ChainComplex where
  obj := int3AbGroup
  d :=
    { toFun := fun x => (0, 0, x.1 + x.2.1)
      map_zero := rfl
      map_add := fun ⟨a1, b1, _⟩ ⟨a2, b2, _⟩ =>
        Prod.ext rfl (Prod.ext rfl (by dsimp [int3AbGroup]; omega))
      map_neg := fun ⟨a, b, _⟩ =>
        Prod.ext rfl (Prod.ext rfl (by dsimp [int3AbGroup]; omega)) }
  d_sq := fun _ => rfl

/-- Subgroup `{(0, b, c)}` of `negComplex`. -/
def negSubBC : Subgroup negComplex.obj where
  mem x := x.1 = 0
  zero_mem := rfl
  add_mem := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h1 h2; dsimp [negComplex, int3AbGroup] at *; omega
  neg_mem := by rintro ⟨_, _, _⟩ h1; dsimp [negComplex, int3AbGroup] at *; omega

/-- Subgroup `{(a, 0, c)}` of `negComplex`. -/
def negSubAC : Subgroup negComplex.obj where
  mem x := x.2.1 = 0
  zero_mem := rfl
  add_mem := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h1 h2; dsimp [negComplex, int3AbGroup] at *; omega
  neg_mem := by rintro ⟨_, _, _⟩ h1; dsimp [negComplex, int3AbGroup] at *; omega

/-- First filtration on `negComplex`: `F_0 = 0`, `F_1 = {(0,b,c)}`, `F_{\ge 2} = ℤ³`. -/
def negF : Filtration negComplex :=
  twoStepFiltration negComplex negSubBC (fun _ _ => rfl)

/-- Second filtration on `negComplex`: `G_0 = 0`, `G_1 = {(a,0,c)}`, `G_{\ge 2} = ℤ³`. -/
def negG : Filtration negComplex :=
  twoStepFiltration negComplex negSubAC (fun _ _ => rfl)

/-! ## Main Theorem -/

/-- **Main Theorem (MathOverflow 293725)**:
1. **Spectral Sequence Page Isomorphism**: For any chain complex `(C, d)` with filtration `F`,
   `r ≥ 1`, and `p ∈ ℤ`, the page differential `d_r : E_p^r → E_{p-r}^r` is well-defined,
   satisfies `d_r ∘ d_r = 0`, and there is a canonical bijective map `E_p^{r+1} → H(E_p^r, d_r)`.
2. **Universal Compatibility of a Second Filtration**: For any second filtration `G` on `C`,
   `d_r` preserves the direct filtration `G_q^dir E_p^r`, and `G_q^dir E_p^{r+1} ⊆ G_q^rec E_p^{r+1}`.
3. **Deligne Strictness Criterion**: If `(F, G)` satisfies `IsStrictPair F G`, then for all
   `r ≥ 1` and `p, q ∈ ℤ`, the direct and recurrent filtrations coincide on `E_p^{r+1}`:
   `DirectFilt F G (r + 1) p q c ↔ RecurrentFilt F G r p q c`.
4. **Non-Degenerate Positive Witness**: `(posComplex, posF, posG)` has non-zero differential,
   satisfies `IsStrictPair posF posG`, and admits a non-zero class in `G_1^dir E_2^2`.
5. **Non-Degenerate Counterexample Witness**: `(negComplex, negF, negG)` admits a non-zero
   class in `G_1^rec E_2^2 \ G_1^dir E_2^2`, proving that strictness is genuinely necessary. -/
theorem main :
    -- (1) Spectral sequence differential d_r, d_r² = 0, and canonical bijection E_p^{r+1} ≃ H(E_p^r, d_r)
    (∀ (C : ChainComplex) (F : Filtration C) (r : Nat), 1 ≤ r →
      (∃ (d_r : ∀ p, PageElem F r p → PageElem F r (p - (r : Int))),
        (∀ p (x : { x // ZCycle F r p x }),
          d_r p (Quot.mk _ x) = Quot.mk _ (pageDiffRep F r p x)) ∧
        (∀ p c, d_r (p - (r : Int)) (d_r p c) = pageZero F r (p - (r : Int) - (r : Int)))) ∧
      (∀ p, ∃ (ι : PageElem F (r + 1) p → PageHomology F r p),
        (∀ (y : { y // ZCycle F (r + 1) p y }) (hy : IsPageCycle F r p (Quot.mk _ (zCycleSuccToCurr F r p y))),
          ι (Quot.mk _ y) = Quot.mk _ ⟨Quot.mk _ (zCycleSuccToCurr F r p y), hy⟩) ∧
        Function.Bijective ι)) ∧
    -- (2) Universal compatibility of the second filtration G
    (∀ (C : ChainComplex) (F G : Filtration C) (r : Nat), 1 ≤ r →
      (∀ p q (x : { x // ZCycle F r p x }),
        (G.level q).mem x.1 → DirectFilt F G r (p - (r : Int)) q (Quot.mk _ (pageDiffRep F r p x))) ∧
      (∀ p q (c : PageElem F (r + 1) p),
        DirectFilt F G (r + 1) p q c → RecurrentFilt F G r p q c)) ∧
    -- (3) Deligne strictness criterion: direct and recurrent filtrations coincide
    (∀ (C : ChainComplex) (F G : Filtration C), IsStrictPair F G →
      ∀ (r : Nat), 1 ≤ r → ∀ (p q : Int) (c : PageElem F (r + 1) p),
        DirectFilt F G (r + 1) p q c ↔ RecurrentFilt F G r p q c) ∧
    -- (4) Non-degenerate positive witness (strict split bifiltered complex)
    ((∃ x : posComplex.obj.Carrier, posComplex.d.toFun x ≠ posComplex.obj.zero) ∧
      IsStrictPair posF posG ∧
      ∃ c : PageElem posF 2 2, c ≠ pageZero posF 2 2 ∧ DirectFilt posF posG 2 2 1 c) ∧
    -- (5) Non-degenerate counterexample witness (strictness fails => G^dir ⊊ G^rec on E^2)
    (∃ c : PageElem negF 2 2,
      c ≠ pageZero negF 2 2 ∧
      RecurrentFilt negF negG 1 2 1 c ∧
      ¬ DirectFilt negF negG 2 2 1 c) := by
  sorry

end OMA.S_mo_293725
