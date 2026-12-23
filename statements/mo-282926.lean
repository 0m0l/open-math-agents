import Mathlib.Logic.Basic

namespace OMA.S_mo_282926

/-- Abstract group operations and axioms on a carrier type G. -/
structure GroupData (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- Subgroup predicate for H <= G. -/
def IsSubgroup (G : Type) (M : GroupData G) (H : G → Prop) : Prop :=
  H M.one ∧ (∀ a b, H a → H b → H (M.mul a b)) ∧ (∀ a, H a → H (M.inv a))

/-- A nonempty vertex list [v_0, ..., v_n] is a path in the Cayley graph Gamma(G, S)
    when every consecutive step v_i^{-1} v_{i+1} lies in S. -/
def IsPath (G : Type) (M : GroupData G) (S : G → Prop) : List G → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => S (M.mul (M.inv u) v) ∧ IsPath G M S (v :: rest)

/-- Path in Gamma(G, S) starting at x and ending at y. -/
def PathBetween (G : Type) (M : GroupData G) (S : G → Prop) (x y : G) (p : List G) : Prop :=
  IsPath G M S p ∧ p.head? = some x ∧ p.getLast? = some y

/-- Word-metric bound d_S(x, y) <= n in Gamma(G, S). -/
def DistLe (G : Type) (M : GroupData G) (S : G → Prop) (x y : G) (n : Nat) : Prop :=
  ∃ p, PathBetween G M S x y p ∧ p.length - 1 ≤ n

/-- A geodesic in Gamma(G, S) from x to y: a path of minimum length. -/
def IsGeodesic (G : Type) (M : GroupData G) (S : G → Prop) (x y : G) (p : List G) : Prop :=
  PathBetween G M S x y p ∧ ∀ q, PathBetween G M S x y q → p.length ≤ q.length

/-- k-quasiconvexity of a subset H in Gamma(G, S): every geodesic between two points
    of H lies within the k-neighborhood of H. -/
def IsQuasiconvex (G : Type) (M : GroupData G) (S : G → Prop) (H : G → Prop) (k : Nat) : Prop :=
  ∀ x y p, H x → H y → IsGeodesic G M S x y p →
    ∀ v ∈ p, ∃ h, H h ∧ DistLe G M S v h k

/-- Membership of a vertex g in the H-coset union H * Lambda for a finite list Lambda. -/
def InCosetSet (G : Type) (M : GroupData G) (H : G → Prop) (Λ : List G) (g : G) : Prop :=
  ∃ w ∈ Λ, H (M.mul g (M.inv w))

/-- Codimension-1 property e(G, H) >= 2: there exists a finite set of coset
    representatives Lambda such that removing H * Lambda from the coset graph
    H \ Gamma(G, S) leaves at least two distinct infinite connected components
    (witnessed by two infinite sequences of pairwise distinct cosets connected
    outside H * Lambda, with every Gamma(G, S)-path between their cosets hitting H * Lambda). -/
def IsCodimOne (G : Type) (M : GroupData G) (S : G → Prop) (H : G → Prop) : Prop :=
  ∃ (Λ : List G) (f₁ f₂ : Nat → G),
    (∀ i, ¬ InCosetSet G M H Λ (f₁ i)) ∧
    (∀ i, ¬ InCosetSet G M H Λ (f₂ i)) ∧
    (∀ i j, i ≠ j → ¬ H (M.mul (f₁ i) (M.inv (f₁ j)))) ∧
    (∀ i j, i ≠ j → ¬ H (M.mul (f₂ i) (M.inv (f₂ j)))) ∧
    (∀ i, ∃ p, PathBetween G M S (f₁ i) (f₁ (i + 1)) p ∧ ∀ v ∈ p, ¬ InCosetSet G M H Λ v) ∧
    (∀ i, ∃ p, PathBetween G M S (f₂ i) (f₂ (i + 1)) p ∧ ∀ v ∈ p, ¬ InCosetSet G M H Λ v) ∧
    (∀ x y p, H (M.mul x (M.inv (f₁ 0))) → H (M.mul y (M.inv (f₂ 0))) →
      PathBetween G M S x y p → ∃ v ∈ p, InCosetSet G M H Λ v)

/-- Letters of the free group F_2 = <a, b>. -/
inductive Letter where
  | a | aInv | b | bInv
  deriving DecidableEq

/-- Formal inverse of a letter in F_2. -/
def invLetter : Letter → Letter
  | .a => .aInv
  | .aInv => .a
  | .b => .bInv
  | .bInv => .b

/-- Reduced-word predicate for words over {a, a^{-1}, b, b^{-1}}. -/
def isReduced : List Letter → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (x != invLetter y) && isReduced (y :: rest)

/-- Free reduction of prepending one letter to a reduced word. -/
def consRed (x : Letter) : List Letter → List Letter
  | [] => [x]
  | y :: rest => if x == invLetter y then rest else x :: y :: rest

/-- Free-group multiplication on words via iterated reduced cons. -/
def mulWord : List Letter → List Letter → List Letter
  | [], v => v
  | x :: u, v => consRed x (mulWord u v)

/-- Formal inverse of a word in F_2. -/
def invWord : List Letter → List Letter
  | [] => []
  | x :: u => mulWord (invWord u) [invLetter x]

/-- Elements of the free group F_2 = <a, b> as reduced words. -/
abbrev F2 := { w : List Letter // isReduced w = true }

/-- Standard generating set {a, a^{-1}, b, b^{-1}} of F_2. -/
def f2Gen (w : F2) : Prop :=
  w.val = [.a] ∨ w.val = [.aInv] ∨ w.val = [.b] ∨ w.val = [.bInv]

/-- Generating set {a, a^{-1}} of the cyclic subgroup <a> <= F_2. -/
def aGen (w : F2) : Prop :=
  w.val = [.a] ∨ w.val = [.aInv]

/-- The infinite cyclic subgroup <a> <= F_2 of reduced words over {a, a^{-1}}. -/
def aSubgroup (w : F2) : Prop :=
  ∀ c ∈ w.val, c = .a ∨ c = .aInv

/-- Exact word distance in F_2 = <a, b>: length of the reduced product u^{-1} v. -/
def f2Dist (u v : F2) : Nat :=
  (mulWord (invWord u.val) v.val).length

/-- Quasiconvex codimension-1 subgroups of hyperbolic groups (mo-282926):
    1. For any group (G, S) with symmetric generating set S and any k-quasiconvex
       subgroup H <= G, H is generated by T = H cap B_{2k+1}(1) with undistorted
       quasi-isometric embedding d_T(1, h) <= d_S(1, h) <= (2k+1) d_T(1, h), and
       every left coset g H is k-quasiconvex.
    2. The free group F_2 = <a, b> carries a genuine group structure on reduced words
       whose Cayley word metric equals f2Dist and satisfies Gromov 0-hyperbolicity
       (the 4-point inequality).
    3. Inside the 0-hyperbolic group F_2, the cyclic subgroup <a> is 0-quasiconvex
       and codimension-1 (e(F_2, <a>) >= 2), yet is abelian and has >= 2 ends
       (e(<a>, 1) >= 2), demonstrating why quasiconvexity and codimension-1 alone do
       not force a subgroup to be a closed hyperbolic surface subgroup. -/
theorem main :
    (∀ (G : Type) (M : GroupData G) (S H : G → Prop) (k : Nat),
      (∀ s, S s → S (M.inv s)) →
      IsSubgroup G M H →
      IsQuasiconvex G M S H k →
      let T : G → Prop := fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)
      (∀ h p, H h → IsGeodesic G M S M.one h p → DistLe G M T M.one h (p.length - 1)) ∧
      (∀ h m, DistLe G M T M.one h m → DistLe G M S M.one h ((2 * k + 1) * m)) ∧
      (∀ g, IsQuasiconvex G M S (fun x => H (M.mul (M.inv g) x)) k)) ∧
    (∃ M : GroupData F2,
      M.one.val = [] ∧
      (∀ u v : F2, (M.mul u v).val = mulWord u.val v.val) ∧
      (∀ u : F2, (M.inv u).val = invWord u.val) ∧
      (∀ u v : F2, ∀ n : Nat, DistLe F2 M f2Gen u v n ↔ f2Dist u v ≤ n) ∧
      (∀ x y z w : F2,
        f2Dist x y + f2Dist z w ≤ max (f2Dist x z + f2Dist y w) (f2Dist x w + f2Dist y z)) ∧
      IsSubgroup F2 M aSubgroup ∧
      IsQuasiconvex F2 M f2Gen aSubgroup 0 ∧
      IsCodimOne F2 M f2Gen aSubgroup ∧
      (∀ x y : F2, aSubgroup x → aSubgroup y → M.mul x y = M.mul y x) ∧
      IsCodimOne F2 M aGen (fun x => x = M.one)) := by
  sorry

end OMA.S_mo_282926
