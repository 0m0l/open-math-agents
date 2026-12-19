import Mathlib.Logic.Basic

/-!
# MathOverflow 257225: Reidemeister's Theorem for Braids in a Surface

Given a surface `Σ` of genus `g` (punctured `Σ_{g,1}` or closed `Σ_g`) with `n` marked points,
we formalize:
1. General surface braid diagrams (`DiagGen g n`), where any adjacent pair of strands may cross
   (`cross i`) and *any* strand `k ∈ Fin n` may pass through any handle meridian or longitude
   (`handleA k r`, `handleB k r`), modulo explicit local surface Reidemeister moves (`DiagRel`:
   R2/backtracking, R3/Yang-Baxter, far commutativity, crossing-handle slides, local handle
   intersection moves, and—for closed surfaces—the boundary-slide move);
2. Bellingeri's presentation (`BellGen g n`, `BellRel`) of the surface braid group `B_n(Σ_{g,1})`
   and `B_n(Σ_g)`, where only strand `0` carries handle generators;
3. The wreath product `(ℤ^{2g})^n ⋊ S_n` encoding strand permutations and per-strand `H_1(Σ; ℤ)`
   winding vectors;
4. Explicit abelianization models `ℤ`, `ℤ / 2(n-1)ℤ`, and `ℤ^{2g} × ℤ/2ℤ`.

Main theorem (`main`):
1. (Reidemeister-Bellingeri isomorphism) For all `g : Nat`, `n ≥ 1`, and `closed : Bool`, the
   canonical inclusion induces a group isomorphism `B_n(Σ) ≃ DiagQuot(g, n, closed)`.
2. (Topological faithfulness) For all `g : Nat`, `n ≥ 1`, and `closed : Bool`, there is a
   surjective group homomorphism `DiagQuot(g, n, closed) ↠ (ℤ^{2g})^n ⋊ S_n` preserving strand
   permutations and per-strand homology winding vectors.
3. (Exact abelianization classification & R1 obstruction) For all `n ≥ 2`:
   - Disk (`g = 0`, punctured): abelianization is `ℤ`, proving R1 is forbidden (`σ_0^k ≠ 1` for
     `k ≠ 0`).
   - Sphere (`g = 0`, closed): abelianization is `ℤ / 2(n-1)ℤ` (and for `n = 2`, `σ_0^2 = 1`
     while `σ_0 ≠ 1`).
   - Higher genus (`g ≥ 1`, punctured or closed): abelianization is `ℤ^{2g} × ℤ/2ℤ`.
4. (Non-commutativity & R3 witness) For `n = 3` (any `g`, `closed`), `σ_0 σ_1 ≠ σ_1 σ_0` while
   `σ_0 σ_1 σ_0 = σ_1 σ_0 σ_1`.
-/

namespace OMA.S_mo_257225

/-- Self-contained group structure on a carrier type `G`. -/
structure SimpleGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

/-- A group homomorphism between `SimpleGroup`s. -/
structure GroupHom {G H : Type} (sG : SimpleGroup G) (sH : SimpleGroup H) where
  toFun : G → H
  map_mul : ∀ a b : G, toFun (sG.mul a b) = sH.mul (toFun a) (toFun b)

/-- A group isomorphism between `SimpleGroup`s. -/
structure GroupIso {G H : Type} (sG : SimpleGroup G) (sH : SimpleGroup H) where
  toHom : GroupHom sG sH
  invHom : GroupHom sH sG
  left_inv : ∀ a : G, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b : H, toHom.toFun (invHom.toFun b) = b

/-- Commutativity predicate for a `SimpleGroup`. -/
def IsAbelian {G : Type} (sG : SimpleGroup G) : Prop :=
  ∀ a b : G, sG.mul a b = sG.mul b a

/-- Signed generator: `(true, x)` represents `x` and `(false, x)` represents `x⁻¹`. -/
abbrev Signed (α : Type) : Type := Bool × α

/-- Positive singleton word. -/
def pos {α : Type} (x : α) : List (Signed α) := [(true, x)]

/-- Negative singleton word. -/
def neg {α : Type} (x : α) : List (Signed α) := [(false, x)]

/-- Generators of Bellingeri's surface braid group presentation on `n` strands and genus `g`. -/
inductive BellGen (g n : Nat) : Type where
  | sigma (i : Fin (n - 1)) : BellGen g n
  | genA (r : Fin g) : BellGen g n
  | genB (r : Fin g) : BellGen g n
  deriving DecidableEq

/-- Product of handle commutators `∏_{r=0}^{g-1} [a_r, b_r]` in Bellingeri words. -/
def bellCommProd (g n : Nat) : List (Signed (BellGen g n)) :=
  (List.finRange g).flatMap (fun r =>
    pos (BellGen.genA r) ++ pos (BellGen.genB r) ++
    neg (BellGen.genA r) ++ neg (BellGen.genB r))

/-- Full twist word `σ_0 σ_1 ⋯ σ_{n-2} σ_{n-2} ⋯ σ_1 σ_0` in Bellingeri words. -/
def bellFullTwist (g n : Nat) : List (Signed (BellGen g n)) :=
  let up := (List.finRange (n - 1)).map (fun i => (true, BellGen.sigma i))
  up ++ up.reverse

/-- Helper predicate: `x` is a handle generator on handle `r` in `BellGen`. -/
def isBellHandleAt {g n : Nat} (r : Fin g) (x : BellGen g n) : Prop :=
  x = BellGen.genA r ∨ x = BellGen.genB r

/-- Bellingeri's surface braid group relations on words in `BellGen g n`. -/
inductive BellRel (g n : Nat) (closed : Bool) :
    List (Signed (BellGen g n)) → List (Signed (BellGen g n)) → Prop where
  | refl (w) : BellRel g n closed w w
  | symm {u v} : BellRel g n closed u v → BellRel g n closed v u
  | trans {u v w} : BellRel g n closed u v → BellRel g n closed v w → BellRel g n closed u w
  | mul_left (w) {u v} : BellRel g n closed u v → BellRel g n closed (w ++ u) (w ++ v)
  | mul_right {u v} (w) : BellRel g n closed u v → BellRel g n closed (u ++ w) (v ++ w)
  | inv_right (x : BellGen g n) : BellRel g n closed (pos x ++ neg x) []
  | inv_left (x : BellGen g n) : BellRel g n closed (neg x ++ pos x) []
  | br_far (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
      BellRel g n closed (pos (BellGen.sigma i) ++ pos (BellGen.sigma j))
        (pos (BellGen.sigma j) ++ pos (BellGen.sigma i))
  | br_r3 (i : Nat) (h : i + 1 < n - 1) :
      BellRel g n closed
        (pos (BellGen.sigma ⟨i, Nat.lt_of_succ_lt h⟩) ++ pos (BellGen.sigma ⟨i + 1, h⟩) ++
          pos (BellGen.sigma ⟨i, Nat.lt_of_succ_lt h⟩))
        (pos (BellGen.sigma ⟨i + 1, h⟩) ++ pos (BellGen.sigma ⟨i, Nat.lt_of_succ_lt h⟩) ++
          pos (BellGen.sigma ⟨i + 1, h⟩))
  | mr_farA (i : Fin (n - 1)) (hi : 1 ≤ i.val) (r : Fin g) :
      BellRel g n closed (pos (BellGen.sigma i) ++ pos (BellGen.genA r))
        (pos (BellGen.genA r) ++ pos (BellGen.sigma i))
  | mr_farB (i : Fin (n - 1)) (hi : 1 ≤ i.val) (r : Fin g) :
      BellRel g n closed (pos (BellGen.sigma i) ++ pos (BellGen.genB r))
        (pos (BellGen.genB r) ++ pos (BellGen.sigma i))
  | mr_sameA (h0 : 0 < n - 1) (r : Fin g) :
      BellRel g n closed
        (neg (BellGen.sigma ⟨0, h0⟩) ++ pos (BellGen.genA r) ++
          neg (BellGen.sigma ⟨0, h0⟩) ++ pos (BellGen.genA r))
        (pos (BellGen.genA r) ++ neg (BellGen.sigma ⟨0, h0⟩) ++
          pos (BellGen.genA r) ++ neg (BellGen.sigma ⟨0, h0⟩))
  | mr_sameB (h0 : 0 < n - 1) (r : Fin g) :
      BellRel g n closed
        (neg (BellGen.sigma ⟨0, h0⟩) ++ pos (BellGen.genB r) ++
          neg (BellGen.sigma ⟨0, h0⟩) ++ pos (BellGen.genB r))
        (pos (BellGen.genB r) ++ neg (BellGen.sigma ⟨0, h0⟩) ++
          pos (BellGen.genB r) ++ neg (BellGen.sigma ⟨0, h0⟩))
  | mr_diff (h0 : 0 < n - 1) (r s : Fin g) (hrs : r.val < s.val)
      (x y : BellGen g n) (hx : isBellHandleAt r x) (hy : isBellHandleAt s y) :
      BellRel g n closed
        (neg (BellGen.sigma ⟨0, h0⟩) ++ pos x ++ pos (BellGen.sigma ⟨0, h0⟩) ++ pos y)
        (pos y ++ neg (BellGen.sigma ⟨0, h0⟩) ++ pos x ++ pos (BellGen.sigma ⟨0, h0⟩))
  | mr_ab (h0 : 0 < n - 1) (r : Fin g) :
      BellRel g n closed
        (neg (BellGen.sigma ⟨0, h0⟩) ++ pos (BellGen.genA r) ++
          neg (BellGen.sigma ⟨0, h0⟩) ++ pos (BellGen.genB r))
        (pos (BellGen.genB r) ++ neg (BellGen.sigma ⟨0, h0⟩) ++
          pos (BellGen.genA r) ++ pos (BellGen.sigma ⟨0, h0⟩))
  | surface_rel (hc : closed = true) :
      BellRel g n closed (bellCommProd g n) (bellFullTwist g n)

/-- Underlying quotient type of Bellingeri's surface braid group. -/
abbrev BellQuot (g n : Nat) (closed : Bool) : Type :=
  Quot (BellRel g n closed)

/-- General surface braid diagram letters: adjacent crossings and handle passages on *any* strand
`k ∈ Fin n`. -/
inductive DiagGen (g n : Nat) : Type where
  | cross (i : Fin (n - 1)) : DiagGen g n
  | handleA (k : Fin n) (r : Fin g) : DiagGen g n
  | handleB (k : Fin n) (r : Fin g) : DiagGen g n
  deriving DecidableEq

/-- Product of handle commutators on strand `0` in general surface diagrams. -/
def diagCommProd (g n : Nat) (hn : 0 < n) : List (Signed (DiagGen g n)) :=
  (List.finRange g).flatMap (fun r =>
    pos (DiagGen.handleA ⟨0, hn⟩ r) ++ pos (DiagGen.handleB ⟨0, hn⟩ r) ++
    neg (DiagGen.handleA ⟨0, hn⟩ r) ++ neg (DiagGen.handleB ⟨0, hn⟩ r))

/-- Full twist word `σ_0 σ_1 ⋯ σ_{n-2} σ_{n-2} ⋯ σ_1 σ_0` in general surface diagrams. -/
def diagFullTwist (g n : Nat) : List (Signed (DiagGen g n)) :=
  let up := (List.finRange (n - 1)).map (fun i => (true, DiagGen.cross i))
  up ++ up.reverse

/-- Helper predicate: `x` is a handle passage on strand `0` through handle `r` in `DiagGen`. -/
def isDiagHandle0At {g n : Nat} (hn : 0 < n) (r : Fin g) (x : DiagGen g n) : Prop :=
  x = DiagGen.handleA ⟨0, hn⟩ r ∨ x = DiagGen.handleB ⟨0, hn⟩ r

/-- Local surface Reidemeister moves on general surface braid diagrams. -/
inductive DiagRel (g n : Nat) (closed : Bool) :
    List (Signed (DiagGen g n)) → List (Signed (DiagGen g n)) → Prop where
  | refl (w) : DiagRel g n closed w w
  | symm {u v} : DiagRel g n closed u v → DiagRel g n closed v u
  | trans {u v w} : DiagRel g n closed u v → DiagRel g n closed v w → DiagRel g n closed u w
  | mul_left (w) {u v} : DiagRel g n closed u v → DiagRel g n closed (w ++ u) (w ++ v)
  | mul_right {u v} (w) : DiagRel g n closed u v → DiagRel g n closed (u ++ w) (v ++ w)
  | r2_pos (x : DiagGen g n) : DiagRel g n closed (pos x ++ neg x) []
  | r2_neg (x : DiagGen g n) : DiagRel g n closed (neg x ++ pos x) []
  | r3 (i : Nat) (h : i + 1 < n - 1) :
      DiagRel g n closed
        (pos (DiagGen.cross ⟨i, Nat.lt_of_succ_lt h⟩) ++ pos (DiagGen.cross ⟨i + 1, h⟩) ++
          pos (DiagGen.cross ⟨i, Nat.lt_of_succ_lt h⟩))
        (pos (DiagGen.cross ⟨i + 1, h⟩) ++ pos (DiagGen.cross ⟨i, Nat.lt_of_succ_lt h⟩) ++
          pos (DiagGen.cross ⟨i + 1, h⟩))
  | far_cross (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
      DiagRel g n closed (pos (DiagGen.cross i) ++ pos (DiagGen.cross j))
        (pos (DiagGen.cross j) ++ pos (DiagGen.cross i))
  | far_handleA (i : Fin (n - 1)) (k : Fin n) (r : Fin g)
      (h1 : k.val ≠ i.val) (h2 : k.val ≠ i.val + 1) :
      DiagRel g n closed (pos (DiagGen.cross i) ++ pos (DiagGen.handleA k r))
        (pos (DiagGen.handleA k r) ++ pos (DiagGen.cross i))
  | far_handleB (i : Fin (n - 1)) (k : Fin n) (r : Fin g)
      (h1 : k.val ≠ i.val) (h2 : k.val ≠ i.val + 1) :
      DiagRel g n closed (pos (DiagGen.cross i) ++ pos (DiagGen.handleB k r))
        (pos (DiagGen.handleB k r) ++ pos (DiagGen.cross i))
  | slideA (i : Fin (n - 1)) (r : Fin g) :
      DiagRel g n closed (pos (DiagGen.handleA ⟨i.val + 1, by omega⟩ r))
        (neg (DiagGen.cross i) ++ pos (DiagGen.handleA ⟨i.val, by omega⟩ r) ++
          pos (DiagGen.cross i))
  | slideB (i : Fin (n - 1)) (r : Fin g) :
      DiagRel g n closed (pos (DiagGen.handleB ⟨i.val + 1, by omega⟩ r))
        (neg (DiagGen.cross i) ++ pos (DiagGen.handleB ⟨i.val, by omega⟩ r) ++
          pos (DiagGen.cross i))
  | inter_sameA (h0 : 0 < n - 1) (r : Fin g) :
      DiagRel g n closed
        (neg (DiagGen.cross ⟨0, h0⟩) ++ pos (DiagGen.handleA ⟨0, by omega⟩ r) ++
          neg (DiagGen.cross ⟨0, h0⟩) ++ pos (DiagGen.handleA ⟨0, by omega⟩ r))
        (pos (DiagGen.handleA ⟨0, by omega⟩ r) ++ neg (DiagGen.cross ⟨0, h0⟩) ++
          pos (DiagGen.handleA ⟨0, by omega⟩ r) ++ neg (DiagGen.cross ⟨0, h0⟩))
  | inter_sameB (h0 : 0 < n - 1) (r : Fin g) :
      DiagRel g n closed
        (neg (DiagGen.cross ⟨0, h0⟩) ++ pos (DiagGen.handleB ⟨0, by omega⟩ r) ++
          neg (DiagGen.cross ⟨0, h0⟩) ++ pos (DiagGen.handleB ⟨0, by omega⟩ r))
        (pos (DiagGen.handleB ⟨0, by omega⟩ r) ++ neg (DiagGen.cross ⟨0, h0⟩) ++
          pos (DiagGen.handleB ⟨0, by omega⟩ r) ++ neg (DiagGen.cross ⟨0, h0⟩))
  | inter_diff (h0 : 0 < n - 1) (r s : Fin g) (hrs : r.val < s.val)
      (x y : DiagGen g n) (hx : isDiagHandle0At (by omega) r x)
      (hy : isDiagHandle0At (by omega) s y) :
      DiagRel g n closed
        (neg (DiagGen.cross ⟨0, h0⟩) ++ pos x ++ pos (DiagGen.cross ⟨0, h0⟩) ++ pos y)
        (pos y ++ neg (DiagGen.cross ⟨0, h0⟩) ++ pos x ++ pos (DiagGen.cross ⟨0, h0⟩))
  | inter_ab (h0 : 0 < n - 1) (r : Fin g) :
      DiagRel g n closed
        (neg (DiagGen.cross ⟨0, h0⟩) ++ pos (DiagGen.handleA ⟨0, by omega⟩ r) ++
          neg (DiagGen.cross ⟨0, h0⟩) ++ pos (DiagGen.handleB ⟨0, by omega⟩ r))
        (pos (DiagGen.handleB ⟨0, by omega⟩ r) ++ neg (DiagGen.cross ⟨0, h0⟩) ++
          pos (DiagGen.handleA ⟨0, by omega⟩ r) ++ pos (DiagGen.cross ⟨0, h0⟩))
  | boundary_slide (hc : closed = true) (hn : 0 < n) :
      DiagRel g n closed (diagCommProd g n hn) (diagFullTwist g n)

/-- Quotient of general surface braid diagrams by local surface Reidemeister moves. -/
abbrev DiagQuot (g n : Nat) (closed : Bool) : Type :=
  Quot (DiagRel g n closed)

/-- Canonical inclusion of Bellingeri generators into general surface diagram generators. -/
def bellToDiagGen {g n : Nat} (hn : 0 < n) : BellGen g n → DiagGen g n
  | BellGen.sigma i => DiagGen.cross i
  | BellGen.genA r => DiagGen.handleA ⟨0, hn⟩ r
  | BellGen.genB r => DiagGen.handleB ⟨0, hn⟩ r

/-- Canonical word inclusion from Bellingeri words to general surface braid diagrams. -/
def bellToDiagWord {g n : Nat} (hn : 0 < n) (w : List (Signed (BellGen g n))) :
    List (Signed (DiagGen g n)) :=
  w.map (fun l => (l.1, bellToDiagGen hn l.2))

/-- Bijection on `Fin n` (symmetric group `S_n`). -/
structure FinPerm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x : Fin n, invFun (toFun x) = x
  right_inv : ∀ y : Fin n, toFun (invFun y) = y

/-- Composition of permutations on `Fin n`. -/
def FinPerm.comp {n : Nat} (p q : FinPerm n) : FinPerm n where
  toFun := fun x => p.toFun (q.toFun x)
  invFun := fun y => q.invFun (p.invFun y)
  left_inv := fun x => by simp [p.left_inv, q.left_inv]
  right_inv := fun y => by simp [q.right_inv, p.right_inv]

/-- Identity permutation on `Fin n`. -/
def FinPerm.idPerm (n : Nat) : FinPerm n where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Inverse permutation on `Fin n`. -/
def FinPerm.inv {n : Nat} (p : FinPerm n) : FinPerm n where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

/-- Elements of the wreath product `(ℤ^{2g})^n ⋊ S_n`. -/
structure WreathElem (g n : Nat) where
  wind : Fin n → Fin g → Int × Int
  perm : FinPerm n

/-- Wreath product multiplication `(v, π) * (w, τ) = (v + π · w, π ∘ τ)`. -/
def WreathElem.mul {g n : Nat} (x y : WreathElem g n) : WreathElem g n where
  wind := fun k r =>
    let a := x.wind k r
    let b := y.wind (x.perm.invFun k) r
    (a.1 + b.1, a.2 + b.2)
  perm := FinPerm.comp x.perm y.perm

/-- Identity element of `(ℤ^{2g})^n ⋊ S_n`. -/
def WreathElem.one (g n : Nat) : WreathElem g n where
  wind := fun _ _ => (0, 0)
  perm := FinPerm.idPerm n

/-- Inverse element in `(ℤ^{2g})^n ⋊ S_n`. -/
def WreathElem.inv {g n : Nat} (x : WreathElem g n) : WreathElem g n where
  wind := fun k r =>
    let a := x.wind (x.perm.toFun k) r
    (-a.1, -a.2)
  perm := FinPerm.inv x.perm

/-- The wreath product `(ℤ^{2g})^n ⋊ S_n` as a `SimpleGroup`. -/
def wreathGroup (g n : Nat) : SimpleGroup (WreathElem g n) where
  mul := WreathElem.mul
  one := WreathElem.one g n
  inv := WreathElem.inv
  mul_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [WreathElem.mul, FinPerm.comp, Int.add_assoc]
  one_mul := fun a => by
    cases a
    simp only [WreathElem.mul, WreathElem.one, FinPerm.comp, FinPerm.idPerm, Int.zero_add]
  mul_one := fun a => by
    cases a
    simp only [WreathElem.mul, WreathElem.one, FinPerm.comp, FinPerm.idPerm, Int.add_zero]
  inv_mul_cancel := fun a => by
    rcases a with ⟨w, ⟨f, fi, hli, hri⟩⟩
    simp only [WreathElem.mul, WreathElem.inv, WreathElem.one, FinPerm.comp, FinPerm.inv,
      FinPerm.idPerm]
    congr 1
    · funext k r
      simp [Int.add_left_neg]
    · congr 1 <;> funext x <;> simp [hli]
  mul_inv_cancel := fun a => by
    rcases a with ⟨w, ⟨f, fi, hli, hri⟩⟩
    simp only [WreathElem.mul, WreathElem.inv, WreathElem.one, FinPerm.comp, FinPerm.inv,
      FinPerm.idPerm]
    congr 1
    · funext k r
      simp [hri, Int.add_right_neg]
    · congr 1 <;> funext x <;> simp [hri]

/-- The additive group `ℤ` as a `SimpleGroup`. -/
def intGroup : SimpleGroup Int where
  mul := Int.add
  one := 0
  inv := Int.neg
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul_cancel := Int.add_left_neg
  mul_inv_cancel := Int.add_right_neg

/-- The cyclic group `ℤ / mℤ` (for `m > 0`) as a `SimpleGroup`. -/
def zmodGroup (m : Nat) (hm : 0 < m) : SimpleGroup (Fin m) where
  mul := fun a b => ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  one := ⟨0, hm⟩
  inv := fun a => ⟨(m - a.val) % m, Nat.mod_lt _ hm⟩
  mul_assoc := fun a b c => by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul := fun a => by
    apply Fin.ext
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  mul_one := fun a => by
    apply Fin.ext
    dsimp only
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  inv_mul_cancel := fun a => by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  mul_inv_cancel := fun a => by
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self]

/-- The abelian group `ℤ^{2g} × ℤ/2ℤ` as a `SimpleGroup`. -/
def z2gCrossZ2Group (g : Nat) : SimpleGroup ((Fin g → Int × Int) × Bool) where
  mul := fun a b => (fun r => ((a.1 r).1 + (b.1 r).1, (a.1 r).2 + (b.1 r).2), xor a.2 b.2)
  one := (fun _ => (0, 0), false)
  inv := fun a => (fun r => (-(a.1 r).1, -(a.1 r).2), a.2)
  mul_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [Prod.mk.injEq, Bool.xor_assoc, and_true]
    funext r
    simp [Int.add_assoc]
  one_mul := fun a => by
    cases a
    simp only [Prod.mk.injEq, Bool.false_xor, and_true]
    funext r
    simp [Int.zero_add]
  mul_one := fun a => by
    cases a
    simp only [Prod.mk.injEq, Bool.xor_false, and_true]
    funext r
    simp [Int.add_zero]
  inv_mul_cancel := fun a => by
    cases a
    simp only [Prod.mk.injEq, Bool.xor_self, and_true]
    funext r
    simp [Int.add_left_neg]
  mul_inv_cancel := fun a => by
    cases a
    simp only [Prod.mk.injEq, Bool.xor_self, and_true]
    funext r
    simp [Int.add_right_neg]

/-- Universal property stating that `ab : G → A` is the abelianization of `G`. -/
def IsAbelianization {G A : Type} {sG : SimpleGroup G} {sA : SimpleGroup A}
    (ab : GroupHom sG sA) : Prop :=
  IsAbelian sA ∧
  ∀ (B : Type) (sB : SimpleGroup B), IsAbelian sB → ∀ (φ : GroupHom sG sB),
    ∃ (ψ : GroupHom sA sB),
      (∀ x : G, ψ.toFun (ab.toFun x) = φ.toFun x) ∧
      (∀ ψ' : GroupHom sA sB, (∀ x : G, ψ'.toFun (ab.toFun x) = φ.toFun x) → ψ' = ψ)

/-- Predicate that a `SimpleGroup` on `BellQuot g n closed` has concatenation as multiplication. -/
def IsBellGroupStruct (g n : Nat) (closed : Bool)
    (G : SimpleGroup (BellQuot g n closed)) : Prop :=
  (∀ u v : List (Signed (BellGen g n)),
    G.mul (Quot.mk (BellRel g n closed) u) (Quot.mk (BellRel g n closed) v) =
      Quot.mk (BellRel g n closed) (u ++ v)) ∧
  G.one = Quot.mk (BellRel g n closed) []

/-- Predicate that a `SimpleGroup` on `DiagQuot g n closed` has concatenation as multiplication. -/
def IsDiagGroupStruct (g n : Nat) (closed : Bool)
    (G : SimpleGroup (DiagQuot g n closed)) : Prop :=
  (∀ u v : List (Signed (DiagGen g n)),
    G.mul (Quot.mk (DiagRel g n closed) u) (Quot.mk (DiagRel g n closed) v) =
      Quot.mk (DiagRel g n closed) (u ++ v)) ∧
  G.one = Quot.mk (DiagRel g n closed) []

/-- Main theorem answering MathOverflow 257225:
1. For all `g`, `n ≥ 1`, `closed`, both `BellQuot` and `DiagQuot` carry natural group structures
   under diagram stacking, and the canonical inclusion `bellToDiagWord` induces a group isomorphism
   `B_n(Σ) ≃ DiagQuot(g, n, closed)`.
2. For all `g`, `n ≥ 1`, `closed`, `DiagQuot(g, n, closed)` admits a surjective group homomorphism
   onto the wreath product `(ℤ^{2g})^n ⋊ S_n` (topological faithfulness / non-collapse).
3. Exact abelianization across all surface regimes (`n ≥ 2`):
   - Disk (`g = 0`, punctured): `ℤ` (proving R1 is forbidden: `σ_0^k ≠ 1` for all `k ≠ 0`);
   - Sphere (`g = 0`, closed): `ℤ / 2(n-1)ℤ` (and for `n = 2`, `σ_0^2 = 1` yet `σ_0 ≠ 1`);
   - Higher genus (`g ≥ 1`, punctured or closed): `ℤ^{2g} × ℤ/2ℤ`.
4. Non-commutativity and R3 witness for `n = 3`: `σ_0 σ_1 ≠ σ_1 σ_0` while
   `σ_0 σ_1 σ_0 = σ_1 σ_0 σ_1`. -/
theorem main :
    (∀ (g n : Nat) (hn : 0 < n) (closed : Bool),
      ∃ (GB : SimpleGroup (BellQuot g n closed)) (GD : SimpleGroup (DiagQuot g n closed)),
        IsBellGroupStruct g n closed GB ∧
        IsDiagGroupStruct g n closed GD ∧
        (∃ iso : GroupIso GB GD,
          ∀ w : List (Signed (BellGen g n)),
            iso.toHom.toFun (Quot.mk (BellRel g n closed) w) =
              Quot.mk (DiagRel g n closed) (bellToDiagWord hn w)) ∧
        (∃ φ : GroupHom GD (wreathGroup g n),
          ∀ y : WreathElem g n, ∃ x : DiagQuot g n closed, φ.toFun x = y)) ∧
    (∀ (n : Nat) (hn : 2 ≤ n),
      ∃ (GD : SimpleGroup (DiagQuot 0 n false)), IsDiagGroupStruct 0 n false GD ∧
        (∃ ab : GroupHom GD intGroup, IsAbelianization ab) ∧
        (∀ k : Nat, 0 < k →
          Quot.mk (DiagRel 0 n false)
            (List.replicate k (true, DiagGen.cross (g := 0) (n := n) ⟨0, by omega⟩)) ≠
          Quot.mk (DiagRel 0 n false) [])) ∧
    (∀ (n : Nat) (hn : 2 ≤ n),
      ∃ (GD : SimpleGroup (DiagQuot 0 n true)), IsDiagGroupStruct 0 n true GD ∧
        (∃ ab : GroupHom GD (zmodGroup (2 * (n - 1)) (by omega)), IsAbelianization ab)) ∧
    (Quot.mk (DiagRel 0 2 true)
        (pos (DiagGen.cross (g := 0) (n := 2) ⟨0, by decide⟩) ++
          pos (DiagGen.cross (g := 0) (n := 2) ⟨0, by decide⟩)) =
      Quot.mk (DiagRel 0 2 true) [] ∧
     Quot.mk (DiagRel 0 2 true) (pos (DiagGen.cross (g := 0) (n := 2) ⟨0, by decide⟩)) ≠
      Quot.mk (DiagRel 0 2 true) []) ∧
    (∀ (g n : Nat), 1 ≤ g → 2 ≤ n → ∀ (closed : Bool),
      ∃ (GD : SimpleGroup (DiagQuot g n closed)), IsDiagGroupStruct g n closed GD ∧
        (∃ ab : GroupHom GD (z2gCrossZ2Group g), IsAbelianization ab)) ∧
    (∀ (g : Nat) (closed : Bool),
      let s0 : DiagGen g 3 := DiagGen.cross ⟨0, by decide⟩
      let s1 : DiagGen g 3 := DiagGen.cross ⟨1, by decide⟩
      Quot.mk (DiagRel g 3 closed) (pos s0 ++ pos s1) ≠
        Quot.mk (DiagRel g 3 closed) (pos s1 ++ pos s0) ∧
      Quot.mk (DiagRel g 3 closed) (pos s0 ++ pos s1 ++ pos s0) =
        Quot.mk (DiagRel g 3 closed) (pos s1 ++ pos s0 ++ pos s1)) := by
  sorry

end OMA.S_mo_257225
