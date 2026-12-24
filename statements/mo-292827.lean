import Mathlib.Logic.Basic

/-!
# Problem mo-292827: Motivic Cohomology Vanishing for 𝔸¹-Contractible Smooth Schemes

Suppose `U` is an `𝔸¹`-contractible smooth scheme over a field `k`, so that `U` is
isomorphic to `Spec(k)` in the `𝔸¹`-homotopy category of smooth `k`-schemes.
By `𝔸¹`-homotopy invariance of motivic cohomology,
`H^i_ℳ(U, ℤ(n)) ≅ H^i_ℳ(Spec(k), ℤ(n)) ≅ CH^n(Spec(k), 2n - i)`.

We formalize:
1. **Chain homotopy invariance of homology vanishing**: any chain homotopy equivalence
   between `ℤ`-graded chain complexes of abelian groups preserves both vanishing and
   non-vanishing of homology in every degree.
2. **Unconditional vanishing region (`n < 0` or `i > n`)**: for any Bloch cycle complex
   `z^n(Spec(k), •)` satisfying the dimension-codimension bound (no codimension-`n`
   cycles on `Δ^q_k` when `n < 0` or `q < n`), every `𝔸¹`-contractible `U` satisfies
   `H^i_ℳ(U, ℤ(n)) = 0` whenever `n < 0` or `i > n`.
3. **Weight `n = 0` exact computation**: constructing the concrete Bloch complex
   `z^0(Spec(k), •)` with alternating face boundary `∂_q = ∑_{j=0}^q (-1)^j`, we prove
   `H^i_ℳ(U, ℤ(0)) = 0` for all `i ≠ 0` and `H^0_ℳ(U, ℤ(0)) ≠ 0` (sharpness at `(0, 0)`).
4. **Weight `n = 1` exact computation**: for `ℤ(1) ≃ 𝔾_m[-1]` with unit group `G = k×`,
   we prove `H^i_ℳ(U, ℤ(1)) = 0` for all `i ≠ 1` and `H^1_ℳ(U, ℤ(1)) ≠ 0` whenever
   `G` is nontrivial (sharpness at `(1, 1)`).
-/

namespace OMA.S_mo_292827

/-- An abelian group with explicit operations and axioms. -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.carrier → B.carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- A `ℤ`-graded homological chain complex `(C_q, d_q : C_{q+1} → C_q)`. -/
structure ChainComplex where
  obj : Int → AbGroup
  d : (q : Int) → AbHom (obj (q + 1)) (obj q)
  d_comp : ∀ (q : Int) (x : (obj (q + 1 + 1)).carrier),
    (d q).toFun ((d (q + 1)).toFun x) = (obj q).zero

/-- A chain map between `ℤ`-graded chain complexes. -/
structure ChainMap (C D : ChainComplex) where
  f : (q : Int) → AbHom (C.obj q) (D.obj q)
  comm : ∀ (q : Int) (x : (C.obj (q + 1)).carrier),
    (D.d q).toFun ((f (q + 1)).toFun x) = (f q).toFun ((C.d q).toFun x)

/-- A chain homotopy `f ≃ g` between parallel chain maps. -/
structure ChainHomotopy {C D : ChainComplex} (f g : ChainMap C D) where
  h : (q : Int) → AbHom (C.obj q) (D.obj (q + 1))
  homotopy : ∀ (q : Int) (x : (C.obj (q + 1)).carrier),
    (D.obj (q + 1)).add ((f.f (q + 1)).toFun x) ((D.obj (q + 1)).neg ((g.f (q + 1)).toFun x)) =
      (D.obj (q + 1)).add ((D.d (q + 1)).toFun ((h (q + 1)).toFun x))
                          ((h q).toFun ((C.d q).toFun x))

/-- Identity chain map on a chain complex. -/
def chainMapId (C : ChainComplex) : ChainMap C C where
  f := fun _ => ⟨fun x => x, fun _ _ => rfl⟩
  comm := fun _ _ => rfl

/-- Composition of chain maps. -/
def chainMapComp {C D E : ChainComplex} (g : ChainMap D E) (f : ChainMap C D) :
    ChainMap C E where
  f := fun q =>
    ⟨fun x => (g.f q).toFun ((f.f q).toFun x),
     fun x y => by rw [(f.f q).map_add, (g.f q).map_add]⟩
  comm := fun q x => by rw [g.comm, f.comm]

/-- A chain homotopy equivalence `C ≃ D` (modeling `𝔸¹`-homotopy equivalence on cycle complexes). -/
structure ChainHomotopyEquiv (C D : ChainComplex) where
  toMap : ChainMap C D
  invMap : ChainMap D C
  left_homotopy : ChainHomotopy (chainMapComp invMap toMap) (chainMapId C)
  right_homotopy : ChainHomotopy (chainMapComp toMap invMap) (chainMapId D)

/-- Vanishing of the `q`-th homology group `H_q(C) = 0`: every `q`-cycle is a `q`-boundary. -/
def HomologyZero (C : ChainComplex) (q : Int) : Prop :=
  ∀ x : (C.obj q).carrier,
    (∀ (r : Int) (hr : q = r + 1), (C.d r).toFun (hr ▸ x) = (C.obj r).zero) →
    ∃ y : (C.obj (q + 1)).carrier, (C.d q).toFun y = x

/-- Restrict an abelian group `G` to a proposition `P`: `G` when `P` holds, `0` otherwise. -/
abbrev supportedAbGroup (G : AbGroup) (P : Prop) : AbGroup where
  carrier := { x : G.carrier // P ∨ x = G.zero }
  zero := ⟨G.zero, Or.inr rfl⟩
  add := fun a b =>
    ⟨G.add a.val b.val, by
      rcases a.property with hP | ha
      · exact Or.inl hP
      · rcases b.property with hP | hb
        · exact Or.inl hP
        · exact Or.inr (by rw [ha, hb, G.zero_add])⟩
  neg := fun a =>
    ⟨G.neg a.val, by
      rcases a.property with hP | ha
      · exact Or.inl hP
      · refine Or.inr ?_
        have hneg0 : G.neg G.zero = G.zero := by
          calc
            G.neg G.zero = G.add (G.neg G.zero) G.zero := (G.add_zero _).symm
            _ = G.zero := G.add_left_neg G.zero
        rw [ha, hneg0]⟩
  add_assoc := fun a b c => Subtype.ext (G.add_assoc a.val b.val c.val)
  zero_add := fun a => Subtype.ext (G.zero_add a.val)
  add_zero := fun a => Subtype.ext (G.add_zero a.val)
  add_left_neg := fun a => Subtype.ext (G.add_left_neg a.val)
  add_comm := fun a b => Subtype.ext (G.add_comm a.val b.val)

/-- The additive group of integers `ℤ`. -/
abbrev intAbGroup : AbGroup where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- Alternating face-map sum `∑_{j=0}^k (-1)^j`. -/
def altSignSum : Nat → Int
  | 0 => 1
  | k + 1 => altSignSum k + (if (k + 1) % 2 = 0 then 1 else -1)

/-- Boundary multiplier for `z^0(Spec(k), •)`: `∑_{j=0}^{q+1} (-1)^j` for `q ≥ 0`, else `0`. -/
def blochCoeff (q : Int) : Int :=
  if q ≥ 0 then altSignSum (q + 1).toNat else 0

/-- Concrete Bloch weight-0 cycle complex `z^0(Spec(k), •)`: `ℤ` in degrees `q ≥ 0`
    and `0` in degrees `q < 0`, with alternating face boundary `∂_q(x) = (∑_{j=0}^q (-1)^j) x`. -/
def blochWeight0 : ChainComplex where
  obj := fun q => supportedAbGroup intAbGroup (q ≥ 0)
  d := fun q =>
    { toFun := fun x =>
        ⟨blochCoeff q * x.val, by
          by_cases hq : q ≥ 0
          · exact Or.inl hq
          · refine Or.inr ?_
            change blochCoeff q * x.val = 0
            dsimp only [blochCoeff]
            rw [if_neg hq, Int.zero_mul]⟩
      map_add := fun x y => Subtype.ext (Int.mul_add (blochCoeff q) x.val y.val) }
  d_comp := fun q x => by
    apply Subtype.ext
    change blochCoeff q * (blochCoeff (q + 1) * x.val) = 0
    rw [← Int.mul_assoc]
    have hprod : blochCoeff q * blochCoeff (q + 1) = 0 := by
      dsimp only [blochCoeff]
      by_cases hq : q ≥ 0
      · have hq1 : q + 1 ≥ 0 := by omega
        rw [if_pos hq, if_pos hq1]
        have hnat : (q + 1 + 1).toNat = (q + 1).toNat + 1 := by omega
        have hval : ∀ t : Nat, altSignSum t = if t % 2 = 0 then 1 else 0 := by
          intro t
          induction t with
          | zero => rfl
          | succ u ihu =>
              dsimp only [altSignSum]
              rw [ihu]
              split <;> split <;> omega
        rw [hnat, hval (q + 1).toNat, hval ((q + 1).toNat + 1)]
        split <;> split <;> omega
      · rw [if_neg hq, Int.zero_mul]
    rw [hprod, Int.zero_mul]

/-- Weight-1 motivic complex `ℤ(1) ≃ 𝔾_m[-1]` for a unit group `G = k×`,
    concentrated in homological degree `q = 1` (cohomological degree `i = 1`). -/
def weight1Complex (G : AbGroup) : ChainComplex where
  obj := fun q => supportedAbGroup G (q = 1)
  d := fun _ =>
    { toFun := fun _ => ⟨G.zero, Or.inr rfl⟩
      map_add := fun _ _ => Subtype.ext (G.zero_add G.zero).symm }
  d_comp := fun _ _ => rfl

/-- Main theorem for `mo-292827`: motivic cohomology vanishing and sharpness for
    any `𝔸¹`-contractible smooth scheme `U` over a field `k`. -/
theorem main :
    -- (1) Chain homotopy invariance of homology vanishing in every degree
    (∀ (C D : ChainComplex) (_ : ChainHomotopyEquiv C D) (q : Int),
      HomologyZero C q ↔ HomologyZero D q) ∧
    -- (2) Unconditional vanishing for n < 0 or i > n from Bloch's dimension-codimension bound
    (∀ (n : Int) (C_U C_pt : ChainComplex),
      ChainHomotopyEquiv C_U C_pt →
      (∀ q : Int, (n < 0 ∨ q < n) → ∀ x : (C_pt.obj q).carrier, x = (C_pt.obj q).zero) →
      ∀ i : Int, (n < 0 ∨ i > n) → HomologyZero C_U (2 * n - i)) ∧
    -- (3) Weight n = 0: H^i_ℳ(U, ℤ(0)) = 0 iff i ≠ 0 (vanishes for all i ≠ 0, nonzero at i = 0)
    (∀ (C_U : ChainComplex),
      ChainHomotopyEquiv C_U blochWeight0 →
      (∀ i : Int, i ≠ 0 → HomologyZero C_U (2 * 0 - i)) ∧
      ¬ HomologyZero C_U (2 * 0 - 0)) ∧
    -- (4) Weight n = 1: H^i_ℳ(U, ℤ(1)) = 0 for all i ≠ 1, and nonzero at i = 1 when k× is nontrivial
    (∀ (G : AbGroup) (C_U : ChainComplex),
      ChainHomotopyEquiv C_U (weight1Complex G) →
      (∀ i : Int, i ≠ 1 → HomologyZero C_U (2 * 1 - i)) ∧
      ((∃ g : G.carrier, g ≠ G.zero) → ¬ HomologyZero C_U (2 * 1 - 1))) := by
  sorry

end OMA.S_mo_292827
