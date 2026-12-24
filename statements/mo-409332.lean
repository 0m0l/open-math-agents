import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_409332

universe u

/-!
# Explicitly Calculating the Homotopy Fiber of a 3-Cocycle in Simplicial Sets (MO 409332)

Given a group `G`, an abelian group `A`, and a normalized 3-cocycle `α : G³ → A` representing
the associator of a skeletal 2-group `𝒢(G, A, α)`, we formalize:

1. The Dold-Kan simplicial abelian group `K(A, 2) = DK(A[2])` and its universal bundle
   (decalage morphism) `w : W K(A, 2) → K(A, 3) = Wbar K(A, 2)`, verifying:
   - the exact degree 0, 1, 2, 3 descriptions and face formulas from MO 409332;
   - contractibility of `W K(A, 2)` and exact fiber identification `w⁻¹(0) ≃ K(A, 2)`;
   - the full Kan fibration property of `w` in all dimensions `n ≥ 1` (unique for `n ≥ 3`).
2. The classifying map `α̂ : BG → K(A, 3)` and its pullback `P_α := BG ×_{K(A, 3)} W K(A, 2)`:
   - `P_α` is a Kan complex and `P_α → BG` is a Kan fibration;
   - explicit cell identifications of `P_α` in degrees 0, 1, 2, 3 matching the Duskin nerve
     of the delooping 2-groupoid `B𝒢(G, A, α)` (with the 3-simplex associator witness
     `δ₀ = a + α(g₁, g₂, g₃), δ₁ = a + b, δ₂ = b + c, δ₃ = c`);
   - 3-coskeletality and exact homotopy group identifications `π₁(P_α) ≃ G`, `π₂(P_α) ≃ A`.
3. Exact cohomological classification: `α' - α = dη` iff `P_α` and `P_{α'}` are `A`-equivariantly
   isomorphic over `BG`.
4. Concrete non-degenerate positive and contrast witnesses on `G = A = ℤ/2ℤ` separating the
   non-trivial 3-cocycle `α_nt(x, y, z) = x ∧ y ∧ z` from both `α₀ = 0` and a non-zero
   3-coboundary `α_cob = dη` (both in `A`-equivariant isomorphism over `BG` and in simplicial
   homotopy of classifying maps `BG → K(A, 3)`).
-/

/-! ## Algebraic Foundations: Groups, Abelian Groups, and Normalized 3-Cocycles -/

/-- A group in universe `u`. -/
structure Grp where
  Carrier : Type u
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  inv_mul : ∀ a : Carrier, mul (inv a) a = one
  mul_inv : ∀ a : Carrier, mul a (inv a) = one

/-- An additive abelian group in universe `u`. -/
structure AbGrp where
  Carrier : Type u
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  add_neg : ∀ a : Carrier, add a (neg a) = zero

namespace AbGrp

def sub (A : AbGrp.{u}) (a b : A.Carrier) : A.Carrier :=
  A.add a (A.neg b)

end AbGrp

/-- A normalized 3-cocycle `α : G³ → A` with trivial `G`-action on `A`. -/
structure NormCocycle3Grp (G : Grp.{u}) (A : AbGrp.{u}) where
  fn : G.Carrier → G.Carrier → G.Carrier → A.Carrier
  norm1 : ∀ y z, fn G.one y z = A.zero
  norm2 : ∀ x z, fn x G.one z = A.zero
  norm3 : ∀ x y, fn x y G.one = A.zero
  cocycle : ∀ g₁ g₂ g₃ g₄ : G.Carrier,
    A.add (A.sub (A.add (A.sub (fn g₂ g₃ g₄) (fn (G.mul g₁ g₂) g₃ g₄))
      (fn g₁ (G.mul g₂ g₃) g₄)) (fn g₁ g₂ (G.mul g₃ g₄))) (fn g₁ g₂ g₃) = A.zero

/-- A normalized 2-cochain `η : G² → A`. -/
structure NormCochain2Grp (G : Grp.{u}) (A : AbGrp.{u}) where
  fn : G.Carrier → G.Carrier → A.Carrier
  norm1 : ∀ y, fn G.one y = A.zero
  norm2 : ∀ x, fn x G.one = A.zero

/-- Coboundary `(dη)(g₁, g₂, g₃) = η(g₂, g₃) - η(g₁g₂, g₃) + η(g₁, g₂g₃) - η(g₁, g₂)`. -/
def coboundary2Grp {G : Grp.{u}} {A : AbGrp.{u}} (η : NormCochain2Grp G A)
    (g₁ g₂ g₃ : G.Carrier) : A.Carrier :=
  A.sub (A.add (A.sub (η.fn g₂ g₃) (η.fn (G.mul g₁ g₂) g₃)) (η.fn g₁ (G.mul g₂ g₃))) (η.fn g₁ g₂)

/-- Predicate that `α' - α = dη` for some normalized 2-cochain `η`. -/
def IsCohomologous3 {G : Grp.{u}} {A : AbGrp.{u}}
    (α α' : NormCocycle3Grp G A) : Prop :=
  ∃ η : NormCochain2Grp G A,
    ∀ g₁ g₂ g₃ : G.Carrier, A.sub (α'.fn g₁ g₂ g₃) (α.fn g₁ g₂ g₃) = coboundary2Grp η g₁ g₂ g₃

/-! ## Simplicial Sets, Faces, Horns, Kan Fibrations, and Simplicial Homotopies -/

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`. -/
structure SimpMap (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {i j : Fin (m + 1)}, i ≤ j → fn i ≤ fn j

namespace SimpMap

def id (n : Nat) : SimpMap n n where
  fn := fun i => i
  mono := fun h => h

def comp {k m n : Nat} (g : SimpMap m n) (f : SimpMap k m) : SimpMap k n where
  fn := fun i => g.fn (f.fn i)
  mono := fun h => g.mono (f.mono h)

def const (m n : Nat) (v : Fin (n + 1)) : SimpMap m n where
  fn := fun _ => v
  mono := fun _ => Nat.le_refl v.val

def i0 (n : Nat) : SimpMap n 1 := const n 1 ⟨0, Nat.zero_lt_succ 1⟩
def i1 (n : Nat) : SimpMap n 1 := const n 1 ⟨1, Nat.lt_succ_self 1⟩

/-- The `r`-th coface map `δ^r : [n - 1] → [n]` skipping `r : Fin (n + 1)` (written on `[m] → [m + 1]`). -/
def face {m : Nat} (r : Fin (m + 2)) : SimpMap m (m + 1) where
  fn := fun i =>
    if h : i.val < r.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
    else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  mono := fun {i j} hij => by
    split
    · split
      · exact hij
      · exact Nat.le_trans hij (Nat.le_succ _)
    · split
      · rename_i h1 h2
        exact False.elim (h1 (Nat.lt_of_le_of_lt hij h2))
      · exact Nat.succ_le_succ hij

/-- The `r`-th codegeneracy map `σ^r : [m + 1] → [m]` repeating `r : Fin (m + 1)`. -/
def degen {m : Nat} (r : Fin (m + 1)) : SimpMap (m + 1) m where
  fn := fun i =>
    if h : i.val ≤ r.val then ⟨i.val, Nat.lt_of_le_of_lt h r.isLt⟩
    else ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r.val) (Nat.gt_of_not_le h))) i.isLt⟩
  mono := fun {i j} hij => by
    split
    · split
      · exact hij
      · rename_i h1 h2
        exact Nat.le_sub_of_add_le (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h1 (Nat.gt_of_not_le h2)))
    · split
      · rename_i h1 h2
        exact False.elim (h1 (Nat.le_trans hij h2))
      · exact Nat.sub_le_sub_right hij 1

end SimpMap

/-- A simplicial set `K : Δᵒᵖ → Type u`. -/
structure SimpSet where
  obj : Nat → Type u
  map : ∀ {m n : Nat}, SimpMap m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (SimpMap.id n) x = x
  map_comp : ∀ {k m n : Nat} (g : SimpMap m n) (f : SimpMap k m) (x : obj n),
    map (SimpMap.comp g f) x = map f (map g x)

/-- A morphism of simplicial sets. -/
structure SimpHom (K L : SimpSet.{u}) where
  app : ∀ (n : Nat), K.obj n → L.obj n
  nat : ∀ {m n : Nat} (φ : SimpMap m n) (x : K.obj n),
    app m (K.map φ x) = L.map φ (app n x)

namespace SimpHom

def id (K : SimpSet.{u}) : SimpHom K K where
  app := fun _ x => x
  nat := fun _ _ => rfl

def comp {K L M : SimpSet.{u}} (g : SimpHom L M) (f : SimpHom K L) : SimpHom K M where
  app := fun n x => g.app n (f.app n x)
  nat := fun φ x => by rw [f.nat, g.nat]

end SimpHom

/-- An isomorphism of simplicial sets. -/
structure SimpIso (K L : SimpSet.{u}) where
  toHom : SimpHom K L
  invHom : SimpHom L K
  left_inv : ∀ (n : Nat) (x : K.obj n), invHom.app n (toHom.app n x) = x
  right_inv : ∀ (n : Nat) (y : L.obj n), toHom.app n (invHom.app n y) = y

/-- Constant simplicial set on a type `T`. -/
def constSimpSet (T : Type u) : SimpSet.{u} where
  obj := fun _ => T
  map := fun _ x => x
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Cylinder `K × Δ¹` for simplicial homotopies. -/
def simpCylinder (K : SimpSet.{u}) : SimpSet.{u} where
  obj := fun n => K.obj n × SimpMap n 1
  map := fun φ p => (K.map φ p.1, SimpMap.comp p.2 φ)
  map_id := fun _ p => by
    cases p
    simp only [K.map_id]
    rfl
  map_comp := fun _ _ p => by
    cases p
    simp only [K.map_comp]
    rfl

/-- A simplicial homotopy `H : K × Δ¹ → L` from `f` to `g`. -/
structure SimpHomotopy {K L : SimpSet.{u}} (f g : SimpHom K L) where
  hom : SimpHom (simpCylinder K) L
  at0 : ∀ (n : Nat) (x : K.obj n), hom.app n (x, SimpMap.i0 n) = f.app n x
  at1 : ∀ (n : Nat) (x : K.obj n), hom.app n (x, SimpMap.i1 n) = g.app n x

/-- A simplicial homotopy equivalence `f : K → L`. -/
structure SimpHomotopyEquiv (K L : SimpSet.{u}) where
  toFun : SimpHom K L
  invFun : SimpHom L K
  leftHomotopy : SimpHomotopy (SimpHom.comp invFun toFun) (SimpHom.id K)
  rightHomotopy : SimpHomotopy (SimpHom.comp toFun invFun) (SimpHom.id L)

/-- A Kan fibration `p : E → B` has fillers for all horns `Λⁿ_r → E` over `B` (`n ≥ 1`). -/
def IsKanFibration {E B : SimpSet.{u}} (p : SimpHom E B) : Prop :=
  -- Dimension 1: `Λ¹_r → E` over `b ∈ B₁`
  (∀ (r : Fin 2) (v : E.obj 0) (b : B.obj 1),
    p.app 0 v = B.map (SimpMap.face (m := 0) (if r.val = 0 then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩)) b →
    ∃ e : E.obj 1, p.app 1 e = b ∧
      E.map (SimpMap.face (m := 0) (if r.val = 0 then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩)) e = v) ∧
  -- Dimensions `k + 2 ≥ 2`: `Λ^{k+2}_r → E` over `b ∈ B_{k+2}`
  (∀ (k : Nat) (r : Fin (k + 3))
    (faces : ∀ s : Fin (k + 3), s ≠ r → E.obj (k + 1)),
    (∀ (s t : Fin (k + 3)) (hs : s ≠ r) (ht : t ≠ r) (hst : s.val < t.val),
      E.map (SimpMap.face (m := k) ⟨s.val, Nat.lt_of_lt_of_le hst (Nat.le_of_lt_succ t.isLt)⟩) (faces t ht) =
      E.map (SimpMap.face (m := k) ⟨t.val - 1, Nat.sub_lt_right_of_lt_add (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le s.val) hst)) t.isLt⟩) (faces s hs)) →
    ∀ (b : B.obj (k + 2)),
      (∀ (s : Fin (k + 3)) (hs : s ≠ r), p.app (k + 1) (faces s hs) = B.map (SimpMap.face (m := k + 1) s) b) →
      ∃ e : E.obj (k + 2), p.app (k + 2) e = b ∧
        ∀ (s : Fin (k + 3)) (hs : s ≠ r), E.map (SimpMap.face (m := k + 1) s) e = faces s hs)

/-- A Kan complex is a simplicial set whose unique map to `Δ⁰` is a Kan fibration. -/
def toPoint (K : SimpSet.{u}) : SimpHom K (constSimpSet PUnit.{u + 1}) where
  app := fun _ _ => PUnit.unit
  nat := fun _ _ => rfl

def IsKanComplex (K : SimpSet.{u}) : Prop :=
  IsKanFibration (toPoint K)

/-! ## Dold-Kan `K(A, 2)`, Universal Bundle `W K(A, 2)`, and `K(A, 3) = Wbar K(A, 2)` -/

/-- A normalized 2-cochain on `Δⁿ` with values in `A`: an `n`-simplex of `W K(A, 2)`. -/
structure NormCochain2Simplex (A : AbGrp.{u}) (n : Nat) where
  val : ∀ (i j k : Fin (n + 1)), i ≤ j → j ≤ k → A.Carrier
  zero_left : ∀ (i k : Fin (n + 1)) (hik : i ≤ k), val i i k (Nat.le_refl _) hik = A.zero
  zero_right : ∀ (i j : Fin (n + 1)) (hij : i ≤ j), val i j j hij (Nat.le_refl _) = A.zero

/-- Coboundary `(dβ)(i, j, k, l) = β(j, k, l) - β(i, k, l) + β(i, j, l) - β(i, j, k)`. -/
def cochain2Coboundary {A : AbGrp.{u}} {n : Nat} (β : NormCochain2Simplex A n)
    (i j k l : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) : A.Carrier :=
  A.sub
    (A.add
      (A.sub (β.val j k l hjk hkl) (β.val i k l (Nat.le_trans hij hjk) hkl))
      (β.val i j l hij (Nat.le_trans hjk hkl)))
    (β.val i j k hij hjk)

/-- A normalized 2-cocycle on `Δⁿ` with values in `A`: an `n`-simplex of `K(A, 2) = DK(A[2])`. -/
structure K2Simplex (A : AbGrp.{u}) (n : Nat) extends NormCochain2Simplex A n where
  cocycle : ∀ (i j k l : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l),
    cochain2Coboundary toNormCochain2Simplex i j k l hij hjk hkl = A.zero

/-- A normalized 3-cocycle on `Δⁿ` with values in `A`: an `n`-simplex of `K(A, 3) = Wbar K(A, 2)`. -/
structure K3Simplex (A : AbGrp.{u}) (n : Nat) where
  val : ∀ (i j k l : Fin (n + 1)), i ≤ j → j ≤ k → k ≤ l → A.Carrier
  zero_01 : ∀ (i k l : Fin (n + 1)) (hik : i ≤ k) (hkl : k ≤ l),
    val i i k l (Nat.le_refl _) hik hkl = A.zero
  zero_12 : ∀ (i j l : Fin (n + 1)) (hij : i ≤ j) (hjl : j ≤ l),
    val i j j l hij (Nat.le_refl _) hjl = A.zero
  zero_23 : ∀ (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k),
    val i j k k hij hjk (Nat.le_refl _) = A.zero
  cocycle : ∀ (i j k l m : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hlm : l ≤ m),
    A.add
      (A.sub
        (A.add
          (A.sub (val j k l m hjk hkl hlm) (val i k l m (Nat.le_trans hij hjk) hkl hlm))
          (val i j l m hij (Nat.le_trans hjk hkl) hlm))
        (val i j k m hij hjk (Nat.le_trans hkl hlm)))
      (val i j k l hij hjk hkl) = A.zero

/-- The simplicial set `W K(A, 2)` (universal contractible bundle over `K(A, 3)`). -/
def WK2 (A : AbGrp.{u}) : SimpSet.{u} where
  obj := NormCochain2Simplex A
  map := fun φ β =>
    { val := fun i j k hij hjk => β.val (φ.fn i) (φ.fn j) (φ.fn k) (φ.mono hij) (φ.mono hjk)
      zero_left := fun i k hik => β.zero_left (φ.fn i) (φ.fn k) (φ.mono hik)
      zero_right := fun i j hij => β.zero_right (φ.fn i) (φ.fn j) (φ.mono hij) }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The simplicial set `K(A, 2) = DK(A[2])`. -/
def K2 (A : AbGrp.{u}) : SimpSet.{u} where
  obj := K2Simplex A
  map := fun φ c =>
    { toNormCochain2Simplex := (WK2 A).map φ c.toNormCochain2Simplex
      cocycle := fun i j k l hij hjk hkl =>
        c.cocycle (φ.fn i) (φ.fn j) (φ.fn k) (φ.fn l) (φ.mono hij) (φ.mono hjk) (φ.mono hkl) }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The simplicial set `K(A, 3) = Wbar K(A, 2)`. -/
def K3 (A : AbGrp.{u}) : SimpSet.{u} where
  obj := K3Simplex A
  map := fun φ z =>
    { val := fun i j k l hij hjk hkl =>
        z.val (φ.fn i) (φ.fn j) (φ.fn k) (φ.fn l) (φ.mono hij) (φ.mono hjk) (φ.mono hkl)
      zero_01 := fun i k l hik hkl => z.zero_01 (φ.fn i) (φ.fn k) (φ.fn l) (φ.mono hik) (φ.mono hkl)
      zero_12 := fun i j l hij hjl => z.zero_12 (φ.fn i) (φ.fn j) (φ.fn l) (φ.mono hij) (φ.mono hjl)
      zero_23 := fun i j k hij hjk => z.zero_23 (φ.fn i) (φ.fn j) (φ.fn k) (φ.mono hij) (φ.mono hjk)
      cocycle := fun i j k l m hij hjk hkl hlm =>
        z.cocycle (φ.fn i) (φ.fn j) (φ.fn k) (φ.fn l) (φ.fn m)
          (φ.mono hij) (φ.mono hjk) (φ.mono hkl) (φ.mono hlm) }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The decalage morphism (universal fibration) `w : W K(A, 2) → K(A, 3) = Wbar K(A, 2)`
    sending a normalized 2-cochain `β` to its 3-cocycle coboundary `dβ`. -/
def decalageW (A : AbGrp.{u}) : SimpHom (WK2 A) (K3 A) where
  app := fun _ β =>
    { val := fun i j k l hij hjk hkl => cochain2Coboundary β i j k l hij hjk hkl
      zero_01 := fun i k l hik hkl => by
        have hadd0 : ∀ x, A.add x A.zero = x := fun x => by rw [A.add_comm, A.zero_add]
        have hneg0 : A.neg A.zero = A.zero := by
          have h := A.add_neg A.zero; rw [A.zero_add] at h; exact h
        dsimp only [cochain2Coboundary, AbGrp.sub]
        rw [β.zero_left i l (Nat.le_trans hik hkl), β.zero_left i k hik,
          A.add_neg, A.zero_add, hneg0, hadd0]
      zero_12 := fun i j l hij hjl => by
        have hadd0 : ∀ x, A.add x A.zero = x := fun x => by rw [A.add_comm, A.zero_add]
        have hneg0 : A.neg A.zero = A.zero := by
          have h := A.add_neg A.zero; rw [A.zero_add] at h; exact h
        dsimp only [cochain2Coboundary, AbGrp.sub]
        rw [β.zero_left j l hjl, β.zero_right i j hij, hneg0, hadd0, A.zero_add, A.add_comm, A.add_neg]
      zero_23 := fun i j k hij hjk => by
        dsimp only [cochain2Coboundary, AbGrp.sub]
        rw [β.zero_right j k hjk, β.zero_right i k (Nat.le_trans hij hjk),
          A.add_neg, A.zero_add, A.add_neg]
      cocycle := fun i j k l m hij hjk hkl hlm => by
        have hadd0 : ∀ x, A.add x A.zero = x := fun x => by rw [A.add_comm, A.zero_add]
        have hneg_add : ∀ x y, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := fun x y => by
          have h1 : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
            rw [A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc (A.neg x),
              A.add_neg, hadd0, A.add_neg]
          have h2 := congrArg (A.add (A.neg (A.add x y))) h1
          rw [← A.add_assoc, A.add_comm (A.neg (A.add x y)), A.add_neg, A.zero_add, hadd0] at h2
          exact h2.symm
        have hneg_neg : ∀ x, A.neg (A.neg x) = x := fun x => by
          have h1 : A.add (A.neg x) x = A.zero := by rw [A.add_comm, A.add_neg]
          have h2 := congrArg (A.add (A.neg (A.neg x))) h1
          rw [← A.add_assoc, A.add_comm (A.neg (A.neg x)), A.add_neg, A.zero_add, hadd0] at h2
          exact h2.symm
        have hneg_sub : ∀ x y, A.neg (A.sub x y) = A.sub y x := fun x y => by
          dsimp only [AbGrp.sub]; rw [hneg_add, hneg_neg, A.add_comm]
        have hsub_same : ∀ x y z, A.sub (A.sub x y) (A.sub x z) = A.sub z y := fun x y z => by
          dsimp only [AbGrp.sub]
          rw [hneg_add, hneg_neg, A.add_comm (A.neg x) z, ← A.add_assoc,
            A.add_assoc x (A.neg y) z, A.add_comm (A.neg y) z,
            A.add_assoc x (A.add z (A.neg y)) (A.neg x), A.add_comm (A.add z (A.neg y)) (A.neg x),
            ← A.add_assoc x (A.neg x), A.add_neg, A.zero_add]
        have hgroup : ∀ a b c d, A.sub (A.add (A.sub a b) c) d = A.add (A.sub a b) (A.sub c d) := fun a b c d => by
          dsimp only [AbGrp.sub]; rw [A.add_assoc]
        dsimp only [cochain2Coboundary]
        generalize β.val i j k hij hjk = x012
        generalize β.val i j l hij (Nat.le_trans hjk hkl) = x013
        generalize β.val i j m hij (Nat.le_trans hjk (Nat.le_trans hkl hlm)) = x014
        generalize β.val i k l (Nat.le_trans hij hjk) hkl = x023
        generalize β.val i k m (Nat.le_trans hij hjk) (Nat.le_trans hkl hlm) = x024
        generalize β.val i l m (Nat.le_trans hij (Nat.le_trans hjk hkl)) hlm = x034
        generalize β.val j k l hjk hkl = x123
        generalize β.val j k m hjk (Nat.le_trans hkl hlm) = x124
        generalize β.val j l m (Nat.le_trans hjk hkl) hlm = x134
        generalize β.val k l m hkl hlm = x234
        rw [hgroup x234 x134 x124 x123, hgroup x234 x034 x024 x023, hgroup x134 x034 x014 x013, hgroup x124 x024 x014 x012, hgroup x123 x023 x013 x012]
        have step1 :
            A.sub (A.add (A.sub x234 x134) (A.sub x124 x123))
                  (A.add (A.sub x234 x034) (A.sub x024 x023)) =
            A.add (A.sub x034 x134) (A.sub (A.sub x124 x123) (A.sub x024 x023)) := by
          have hs : ∀ p q r s, A.sub (A.add p q) (A.add r s) = A.add (A.sub p r) (A.sub q s) := fun p q r s => by
            dsimp only [AbGrp.sub]
            rw [hneg_add, A.add_assoc p, ← A.add_assoc q, A.add_comm q (A.neg r), A.add_assoc (A.neg r), ← A.add_assoc p]
          rw [hs, hsub_same]
        rw [step1]
        have step2 :
            A.add (A.add (A.sub x034 x134) (A.sub (A.sub x124 x123) (A.sub x024 x023)))
                  (A.add (A.sub x134 x034) (A.sub x014 x013)) =
            A.add (A.sub (A.sub x124 x123) (A.sub x024 x023)) (A.sub x014 x013) := by
          rw [A.add_assoc, ← A.add_assoc (A.sub (A.sub x124 x123) (A.sub x024 x023)),
            A.add_comm (A.sub (A.sub x124 x123) (A.sub x024 x023)) (A.sub x134 x034),
            ← A.add_assoc (A.sub x034 x134), ← hneg_sub x034 x134, ← A.add_assoc (A.sub x034 x134), A.add_neg, A.zero_add]
        rw [step2]
        have step3 :
            A.sub (A.sub x124 x123) (A.sub x024 x023) =
            A.sub (A.sub x124 x024) (A.sub x123 x023) := by
          dsimp only [AbGrp.sub]
          rw [hneg_add, hneg_add, hneg_neg]
          simp only [A.add_assoc]
          rw [A.add_comm (A.neg x123) (A.add (A.neg x024) x023), A.add_assoc (A.neg x024),
            A.add_comm x023 (A.neg x123)]
        rw [step3]
        have h4 : ∀ p q r s,
            A.sub (A.add (A.sub p q) r) (A.add p s) = A.add (A.neg q) (A.sub r s) := fun p q r s => by
          dsimp only [AbGrp.sub]
          rw [hneg_add, A.add_assoc, A.add_comm (A.neg p) (A.neg s), ← A.add_assoc r,
            A.add_comm (A.add r (A.neg s)) (A.neg p), ← A.add_assoc (A.add p (A.neg q)),
            A.add_assoc p (A.neg q) (A.neg p), A.add_comm (A.neg q) (A.neg p),
            ← A.add_assoc p (A.neg p), A.add_neg, A.zero_add]
        rw [h4, hsub_same, ← hneg_sub x013 x012, ← hneg_add, A.add_comm, A.add_neg] }
  nat := fun _ _ => rfl

/-- Zero simplex in `K(A, 3)`. -/
def zeroK3 (A : AbGrp.{u}) (n : Nat) : K3Simplex A n where
  val := fun _ _ _ _ _ _ _ => A.zero
  zero_01 := fun _ _ _ _ _ => rfl
  zero_12 := fun _ _ _ _ _ => rfl
  zero_23 := fun _ _ _ _ _ => rfl
  cocycle := fun _ _ _ _ _ _ _ _ _ => by
    have hneg0 : A.neg A.zero = A.zero := by
      have h := A.add_neg A.zero; rw [A.zero_add] at h; exact h
    dsimp only [AbGrp.sub]
    rw [hneg0, A.zero_add, A.zero_add, A.zero_add, A.zero_add]

/-! ## Classifying Space `BG`, Classifying Map `α̂ : BG → K(A, 3)`, and Homotopy Fiber `P_α` -/

/-- An `n`-simplex of the classifying simplicial set `BG`: a functor `[n] → BG`. -/
structure BGSimplex (G : Grp.{u}) (n : Nat) where
  edge : ∀ (i j : Fin (n + 1)), i ≤ j → G.Carrier
  edge_id : ∀ (i : Fin (n + 1)), edge i i (Nat.le_refl _) = G.one
  edge_comp : ∀ (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k),
    G.mul (edge i j hij) (edge j k hjk) = edge i k (Nat.le_trans hij hjk)

/-- The classifying simplicial set `BG` of a group `G`. -/
def BG (G : Grp.{u}) : SimpSet.{u} where
  obj := BGSimplex G
  map := fun φ g =>
    { edge := fun i j hij => g.edge (φ.fn i) (φ.fn j) (φ.mono hij)
      edge_id := fun i => g.edge_id (φ.fn i)
      edge_comp := fun i j k hij hjk => g.edge_comp (φ.fn i) (φ.fn j) (φ.fn k) (φ.mono hij) (φ.mono hjk) }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The classifying morphism `α̂ : BG → K(A, 3)` induced by a normalized 3-cocycle `α : G³ → A`. -/
def cocycleMap {G : Grp.{u}} {A : AbGrp.{u}} (α : NormCocycle3Grp G A) :
    SimpHom (BG G) (K3 A) where
  app := fun _ g =>
    { val := fun i j k l hij hjk hkl =>
        α.fn (g.edge i j hij) (g.edge j k hjk) (g.edge k l hkl)
      zero_01 := fun i k l hik hkl => by
        rw [g.edge_id, α.norm1]
      zero_12 := fun i j l hij hjl => by
        rw [g.edge_id, α.norm2]
      zero_23 := fun i j k hij hjk => by
        rw [g.edge_id, α.norm3]
      cocycle := fun i j k l m hij hjk hkl hlm => by
        have h1 := g.edge_comp i j k hij hjk
        have h2 := g.edge_comp j k l hjk hkl
        have h3 := g.edge_comp k l m hkl hlm
        rw [← h1, ← h2, ← h3]
        exact α.cocycle (g.edge i j hij) (g.edge j k hjk) (g.edge k l hkl) (g.edge l m hlm) }
  nat := fun _ _ => rfl

/-- An `n`-simplex of the pullback `P_α := BG ×_{K(A, 3)} W K(A, 2)`: a pair `(g, β)` with
    `dβ = α̂(g)`. -/
structure HomotopyFiberSimplex {G : Grp.{u}} {A : AbGrp.{u}}
    (α : NormCocycle3Grp G A) (n : Nat) where
  base : BGSimplex G n
  cochain : NormCochain2Simplex A n
  compat : ∀ (i j k l : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l),
    cochain2Coboundary cochain i j k l hij hjk hkl =
    α.fn (base.edge i j hij) (base.edge j k hjk) (base.edge k l hkl)

/-- The homotopy fiber `P_α := BG ×_{K(A, 3)} W K(A, 2)` of `α̂ : BG → K(A, 3)`. -/
def homotopyFiber {G : Grp.{u}} {A : AbGrp.{u}} (α : NormCocycle3Grp G A) : SimpSet.{u} where
  obj := HomotopyFiberSimplex α
  map := fun φ s =>
    { base := (BG G).map φ s.base
      cochain := (WK2 A).map φ s.cochain
      compat := fun i j k l hij hjk hkl =>
        s.compat (φ.fn i) (φ.fn j) (φ.fn k) (φ.fn l) (φ.mono hij) (φ.mono hjk) (φ.mono hkl) }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Canonical projection `p_α : P_α → BG`. -/
def homotopyFiberProj {G : Grp.{u}} {A : AbGrp.{u}} (α : NormCocycle3Grp G A) :
    SimpHom (homotopyFiber α) (BG G) where
  app := fun _ s => s.base
  nat := fun _ _ => rfl

/-- Canonical fiber action of `K(A, 2)` on `P_α` by adding a 2-cocycle `c` to `cochain`. -/
def addK2ToFiber {G : Grp.{u}} {A : AbGrp.{u}} {α : NormCocycle3Grp G A} {n : Nat}
    (s : HomotopyFiberSimplex α n) (c : K2Simplex A n) : HomotopyFiberSimplex α n where
  base := s.base
  cochain :=
    { val := fun i j k hij hjk => A.add (s.cochain.val i j k hij hjk) (c.val i j k hij hjk)
      zero_left := fun i k hik => by
        rw [s.cochain.zero_left, c.zero_left, A.zero_add]
      zero_right := fun i j hij => by
        rw [s.cochain.zero_right, c.zero_right, A.zero_add] }
  compat := fun i j k l hij hjk hkl => by
    dsimp only [cochain2Coboundary, AbGrp.sub]
    have h1 := s.compat i j k l hij hjk hkl
    have h2 := c.cocycle i j k l hij hjk hkl
    dsimp only [cochain2Coboundary, AbGrp.sub] at h1 h2
    have hadd0 : ∀ x, A.add x A.zero = x := fun x => by rw [A.add_comm, A.zero_add]
    have hneg_add : ∀ x y, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := fun x y => by
      have h1 : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc (A.neg x),
          A.add_neg, hadd0, A.add_neg]
      have h2 := congrArg (A.add (A.neg (A.add x y))) h1
      rw [← A.add_assoc, A.add_comm (A.neg (A.add x y)), A.add_neg, A.zero_add, hadd0] at h2
      exact h2.symm
    rw [hneg_add, hneg_add]
    have rearr : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : A.Carrier,
        A.add (A.add (A.add (A.add a₁ a₂) (A.add b₁ b₂)) (A.add c₁ c₂)) (A.add d₁ d₂) =
        A.add (A.add (A.add (A.add a₁ b₁) c₁) d₁) (A.add (A.add (A.add a₂ b₂) c₂) d₂) := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
      have sw : ∀ p q r : A.Carrier, A.add p (A.add q r) = A.add q (A.add p r) := fun p q r => by
        rw [← A.add_assoc, A.add_comm p q, A.add_assoc]
      simp only [A.add_assoc]
      rw [sw a₂ b₁, sw b₂ c₁, sw a₂ c₁, sw c₂ d₁, sw b₂ d₁, sw a₂ d₁]
    rw [rearr, h1, h2, hadd0]

/-- An `A`-equivariant simplicial isomorphism `P_α ≃ P_{α'}` over `BG`. -/
structure FiberIsoOverBG {G : Grp.{u}} {A : AbGrp.{u}}
    (α α' : NormCocycle3Grp G A) where
  iso : SimpIso (homotopyFiber α) (homotopyFiber α')
  over_BG : ∀ (n : Nat) (s : HomotopyFiberSimplex α n),
    (iso.toHom.app n s).base = s.base
  equivariant : ∀ (n : Nat) (s : HomotopyFiberSimplex α n) (c : K2Simplex A n),
    iso.toHom.app n (addK2ToFiber s c) = addK2ToFiber (iso.toHom.app n s) c

/-! ## Pillar 1: Dold-Kan `K(A, 2)` and Universal Bundle `w : W K(A, 2) → K(A, 3)` -/

def DoldKanAndUniversalBundleTheorem : Prop :=
  ∀ (A : AbGrp.{u}),
    -- (a) Exact degree 0, 1, 2, 3 descriptions of `K(A, 2)` and Dold-Kan face formulas from MO 409332
    Nonempty ((K2 A).obj 0 ≃ PUnit.{u + 1}) ∧
    Nonempty ((K2 A).obj 1 ≃ PUnit.{u + 1}) ∧
    (∃ (e2 : (K2 A).obj 2 ≃ A.Carrier)
       (e3 : (K2 A).obj 3 ≃ A.Carrier × A.Carrier × A.Carrier),
      (∀ (x : (K2 A).obj 2), e2 x = x.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) ∧
      (∀ (a b c : A.Carrier),
        e2 ((K2 A).map (SimpMap.face (m := 2) ⟨0, by decide⟩) (e3.symm (a, b, c))) = a ∧
        e2 ((K2 A).map (SimpMap.face (m := 2) ⟨1, by decide⟩) (e3.symm (a, b, c))) = A.add a b ∧
        e2 ((K2 A).map (SimpMap.face (m := 2) ⟨2, by decide⟩) (e3.symm (a, b, c))) = A.add b c ∧
        e2 ((K2 A).map (SimpMap.face (m := 2) ⟨3, by decide⟩) (e3.symm (a, b, c))) = c)) ∧
    -- (b) Exact degree 2, 3 descriptions of `W K(A, 2)` and `K(A, 3)` and decalage formulas from MO 409332
    (∃ (w2 : (WK2 A).obj 2 ≃ A.Carrier)
       (w3 : (WK2 A).obj 3 ≃ A.Carrier × A.Carrier × A.Carrier × A.Carrier)
       (k3 : (K3 A).obj 3 ≃ A.Carrier),
      (∀ (a b c d : A.Carrier),
        k3 ((decalageW A).app 3 (w3.symm (a, b, c, d))) = d ∧
        w2 ((WK2 A).map (SimpMap.face (m := 2) ⟨0, by decide⟩) (w3.symm (a, b, c, d))) = A.add a d ∧
        w2 ((WK2 A).map (SimpMap.face (m := 2) ⟨1, by decide⟩) (w3.symm (a, b, c, d))) = A.add a b ∧
        w2 ((WK2 A).map (SimpMap.face (m := 2) ⟨2, by decide⟩) (w3.symm (a, b, c, d))) = A.add b c ∧
        w2 ((WK2 A).map (SimpMap.face (m := 2) ⟨3, by decide⟩) (w3.symm (a, b, c, d))) = c)) ∧
    -- (c) `W K(A, 2)` is contractible
    Nonempty (SimpHomotopyEquiv (WK2 A) (constSimpSet PUnit.{u + 1})) ∧
    -- (d) The fiber of `w : W K(A, 2) → K(A, 3)` over `0` is canonically `K(A, 2)`
    (∀ n : Nat, ∃ (fib : { β : (WK2 A).obj n // (decalageW A).app n β = zeroK3 A n } ≃ (K2 A).obj n),
      ∀ c : (K2 A).obj n, (fib.symm c).val = c.toNormCochain2Simplex) ∧
    -- (e) `w : W K(A, 2) → K(A, 3)` is a Kan fibration in all dimensions `n ≥ 1`
    IsKanFibration (decalageW A)

/-! ## Pillar 2: Homotopy Fiber `P_α` as Duskin Nerve of the 2-Group `B𝒢(G, A, α)` -/

/-- A 2-sphere in `P_α`: a 2-simplex whose three 1-faces are all the basepoint `1 ∈ G`. -/
def IsFiberSphere2 {G : Grp.{u}} {A : AbGrp.{u}} {α : NormCocycle3Grp G A}
    (s : HomotopyFiberSimplex α 2) : Prop :=
  s.base.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) = G.one ∧
  s.base.edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) = G.one

def HomotopyFiberDuskinNerveTheorem : Prop :=
  ∀ (G : Grp.{u}) (A : AbGrp.{u}) (α : NormCocycle3Grp G A),
    -- (a) `p_α : P_α → BG` is a Kan fibration and `P_α` is a Kan complex
    IsKanFibration (homotopyFiberProj α) ∧
    IsKanComplex (homotopyFiber α) ∧
    -- (b) Exact Duskin nerve cell descriptions in degrees 0, 1, 2, 3 matching MO 409332
    Nonempty ((homotopyFiber α).obj 0 ≃ PUnit.{u + 1}) ∧
    (∃ (p1 : (homotopyFiber α).obj 1 ≃ G.Carrier)
       (p2 : (homotopyFiber α).obj 2 ≃ G.Carrier × G.Carrier × A.Carrier)
       (p3 : (homotopyFiber α).obj 3 ≃
         (G.Carrier × G.Carrier × G.Carrier) × (A.Carrier × A.Carrier × A.Carrier)),
      -- 1-cells are elements of `G`
      (∀ s : (homotopyFiber α).obj 1,
        p1 s = s.base.edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) ∧
      -- 2-cells `(g₁, g₂, a)` have boundary edges `d₀ = g₂, d₁ = g₁g₂, d₂ = g₁`
      (∀ (g₁ g₂ : G.Carrier) (a : A.Carrier),
        p1 ((homotopyFiber α).map (SimpMap.face (m := 1) ⟨0, by decide⟩) (p2.symm (g₁, g₂, a))) = g₂ ∧
        p1 ((homotopyFiber α).map (SimpMap.face (m := 1) ⟨1, by decide⟩) (p2.symm (g₁, g₂, a))) = G.mul g₁ g₂ ∧
        p1 ((homotopyFiber α).map (SimpMap.face (m := 1) ⟨2, by decide⟩) (p2.symm (g₁, g₂, a))) = g₁) ∧
      -- 3-cells `((g₁, g₂, g₃), (a, b, c))` have 2-faces with associator shift `α(g₁, g₂, g₃)`
      (∀ (g₁ g₂ g₃ : G.Carrier) (a b c : A.Carrier),
        p2 ((homotopyFiber α).map (SimpMap.face (m := 2) ⟨0, by decide⟩) (p3.symm ((g₁, g₂, g₃), (a, b, c)))) =
          (g₂, g₃, A.add a (α.fn g₁ g₂ g₃)) ∧
        p2 ((homotopyFiber α).map (SimpMap.face (m := 2) ⟨1, by decide⟩) (p3.symm ((g₁, g₂, g₃), (a, b, c)))) =
          (G.mul g₁ g₂, g₃, A.add a b) ∧
        p2 ((homotopyFiber α).map (SimpMap.face (m := 2) ⟨2, by decide⟩) (p3.symm ((g₁, g₂, g₃), (a, b, c)))) =
          (g₁, G.mul g₂ g₃, A.add b c) ∧
        p2 ((homotopyFiber α).map (SimpMap.face (m := 2) ⟨3, by decide⟩) (p3.symm ((g₁, g₂, g₃), (a, b, c)))) =
          (g₁, g₂, c))) ∧
    -- (c) 3-coskeletality: any two `n`-simplices (`n ≥ 3`) with identical 2-faces are equal
    (∀ (n : Nat) (s₁ s₂ : (homotopyFiber α).obj (n + 3)),
      (∀ φ : SimpMap 2 (n + 3), (homotopyFiber α).map φ s₁ = (homotopyFiber α).map φ s₂) →
      s₁ = s₂) ∧
    -- (d) Homotopy groups: `π₂(P_α) ≃ A` (2-spheres modulo 3-simplex boundaries with trivial faces)
    (∃ (pi2 : { s : (homotopyFiber α).obj 2 // IsFiberSphere2 s } ≃ A.Carrier),
      (∀ s, pi2 s = s.val.cochain.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)) ∧
      (∀ (s₁ s₂ : { s : (homotopyFiber α).obj 2 // IsFiberSphere2 s }),
        (∃ t : (homotopyFiber α).obj 3,
          (homotopyFiber α).map (SimpMap.face (m := 2) ⟨0, by decide⟩) t = s₁.val ∧
          (homotopyFiber α).map (SimpMap.face (m := 2) ⟨1, by decide⟩) t = s₂.val ∧
          (homotopyFiber α).map (SimpMap.face (m := 2) ⟨2, by decide⟩) t = pi2.symm A.zero ∧
          (homotopyFiber α).map (SimpMap.face (m := 2) ⟨3, by decide⟩) t = pi2.symm A.zero) ↔
        pi2 s₁ = pi2 s₂))

/-! ## Pillar 3: Exact Cohomological Classification `H³(G; A)` -/

def CohomologicalClassificationTheorem : Prop :=
  ∀ (G : Grp.{u}) (A : AbGrp.{u}) (α α' : NormCocycle3Grp G A),
    IsCohomologous3 α α' ↔ Nonempty (FiberIsoOverBG α α')

/-! ## Pillar 4: Concrete Non-Degenerate Separation Witness on `G = ℤ/2ℤ × ℤ/2ℤ`, `A = ℤ/2ℤ` -/

/-- The Klein four-group `ℤ/2ℤ × ℤ/2ℤ` as a `Grp.{0}` (on `Bool × Bool` with componentwise `xor`). -/
def z2x2Grp : Grp.{0} where
  Carrier := Bool × Bool
  one := (false, false)
  mul := fun p q => (xor p.1 q.1, xor p.2 q.2)
  inv := fun p => p
  mul_assoc := fun a b c => by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := fun a => by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_one := fun a => by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  inv_mul := fun a => by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_inv := fun a => by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

/-- The additive abelian group `ℤ/2ℤ` as an `AbGrp.{0}` (on `Bool` with `xor`). -/
def z2AbGrp : AbGrp.{0} where
  Carrier := Bool
  zero := false
  add := xor
  neg := fun b => b
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_neg := fun a => by cases a <;> rfl

/-- Trivial 3-cocycle `α₀ ≡ 0` on `ℤ/2ℤ × ℤ/2ℤ`. -/
def z2TrivialCocycle : NormCocycle3Grp z2x2Grp z2AbGrp where
  fn := fun _ _ _ => false
  norm1 := fun _ _ => rfl
  norm2 := fun _ _ => rfl
  norm3 := fun _ _ => rfl
  cocycle := fun _ _ _ _ => rfl

/-- Normalized 2-cochain `η` supported on `((true, false), (false, true))`. -/
def z2StepCochain : NormCochain2Grp z2x2Grp z2AbGrp where
  fn := fun u v => (u.1 && !u.2) && (!v.1 && v.2)
  norm1 := fun _ => rfl
  norm2 := fun u => by rcases u with ⟨u1, u2⟩; cases u1 <;> cases u2 <;> rfl

/-- Non-zero 3-coboundary `α_cob = dη` on `ℤ/2ℤ × ℤ/2ℤ` (cohomologous to `0`, yet pointwise non-zero). -/
def z2CoboundaryCocycle : NormCocycle3Grp z2x2Grp z2AbGrp where
  fn := coboundary2Grp z2StepCochain
  norm1 := fun y z => by
    rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
  norm2 := fun x z => by
    rcases x with ⟨x1, x2⟩; rcases z with ⟨z1, z2⟩
    cases x1 <;> cases x2 <;> cases z1 <;> cases z2 <;> rfl
  norm3 := fun x y => by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  cocycle := fun g₁ g₂ g₃ g₄ => by
    dsimp only [coboundary2Grp, AbGrp.sub, z2AbGrp]
    rw [z2x2Grp.mul_assoc g₁ g₂ g₃, z2x2Grp.mul_assoc g₂ g₃ g₄]
    generalize z2StepCochain.fn g₁ g₂ = a
    generalize z2StepCochain.fn g₁ (z2x2Grp.mul g₂ g₃) = b
    generalize z2StepCochain.fn g₁ (z2x2Grp.mul g₂ (z2x2Grp.mul g₃ g₄)) = c
    generalize z2StepCochain.fn (z2x2Grp.mul g₁ g₂) g₃ = d
    generalize z2StepCochain.fn (z2x2Grp.mul g₁ g₂) (z2x2Grp.mul g₃ g₄) = e
    generalize z2StepCochain.fn (z2x2Grp.mul g₁ (z2x2Grp.mul g₂ g₃)) g₄ = f
    generalize z2StepCochain.fn g₂ g₃ = g
    generalize z2StepCochain.fn g₂ (z2x2Grp.mul g₃ g₄) = h
    generalize z2StepCochain.fn (z2x2Grp.mul g₂ g₃) g₄ = k
    generalize z2StepCochain.fn g₃ g₄ = l
    revert a b c d e f g h k l
    change ∀ a b c d e f g h k l : Bool, _
    decide

/-- Non-trivial 3-cocycle `α_nt(u, v, w) = u.1 && v.1 && w.1` in `H³(ℤ/2ℤ × ℤ/2ℤ; ℤ/2ℤ)`. -/
def z2NonTrivialCocycle : NormCocycle3Grp z2x2Grp z2AbGrp where
  fn := fun u v w => u.1 && v.1 && w.1
  norm1 := fun _ _ => rfl
  norm2 := fun u w => by rcases u with ⟨u1, u2⟩; cases u1 <;> rfl
  norm3 := fun u v => by rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; cases u1 <;> cases v1 <;> rfl
  cocycle := fun g₁ g₂ g₃ g₄ => by
    rcases g₁ with ⟨a, _⟩; rcases g₂ with ⟨b, _⟩; rcases g₃ with ⟨c, _⟩; rcases g₄ with ⟨d, _⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

def NonTrivial2GroupSeparationWitness : Prop :=
  -- (1) Non-zero coboundary `α_cob` is strictly non-zero yet yields an isomorphic homotopy fiber
  z2CoboundaryCocycle.fn (true, false) (true, false) (false, true) ≠
    z2TrivialCocycle.fn (true, false) (true, false) (false, true) ∧
  Nonempty (FiberIsoOverBG z2TrivialCocycle z2CoboundaryCocycle) ∧
  -- (2) Non-trivial 3-cocycle `α_nt` is NOT cohomologous to `α₀`
  ¬ IsCohomologous3 z2TrivialCocycle z2NonTrivialCocycle ∧
  -- (3) Hence `P_{α_nt}` admits NO `A`-equivariant simplicial isomorphism to `P_{α₀}` over `BG`
  ¬ Nonempty (FiberIsoOverBG z2TrivialCocycle z2NonTrivialCocycle) ∧
  -- (4) Moreover, the classifying maps `α̂_nt, α̂_0 : BG → K(ℤ/2ℤ, 3)` are NOT simplicially homotopic
  ¬ Nonempty (SimpHomotopy (cocycleMap z2TrivialCocycle) (cocycleMap z2NonTrivialCocycle)) ∧
  ¬ Nonempty (SimpHomotopy (cocycleMap z2NonTrivialCocycle) (cocycleMap z2TrivialCocycle))

/-! ## Main Theorem -/

/-- Complete formalization of the explicit simplicial homotopy fiber of a 3-cocycle
    `α : BG → K(A, 3)` via `W K(A, 2) → Wbar K(A, 2)` (MO 409332). -/
theorem main :
    DoldKanAndUniversalBundleTheorem.{u} ∧
    HomotopyFiberDuskinNerveTheorem.{u} ∧
    CohomologicalClassificationTheorem.{u} ∧
    NonTrivial2GroupSeparationWitness := by
  sorry

end OMA.S_mo_409332
