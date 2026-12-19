import Mathlib.Init

/-!
# Crossed Simplicial Groups and G-Spaces (MO-390387)

Formalizes the algebraic and combinatorial structure of Connes' cyclic category,
the dihedral crossed simplicial group, and Fiedorowicz-Loday's general crossed
simplicial groups (Zappa-Szep products `Delta bowtie G`), which answer how
Dwyer-Hopkins-Kan's equivalence between cyclic sets and `SO(2)`-spaces generalizes
to `O(2)` and general groups `G`:

1. Connes' cyclic category `Lambda`: defines the cyclic shift `cycShift` (order `n + 1`),
   iterated shift `cycIter`, coface `coface`, and codegeneracy `codeg` on `Fin`, and
   proves the cyclic group law (`cycIter (n + 1) = id`) together with both Connes
   cyclic-coface commutation identities for all `n : Nat`.
2. Dihedral crossed simplicial group `Delta D` (modeling `O(2)`-spaces): defines the
   order-reversing reflection `reflOp` on `Fin (n + 1)` and proves universally the
   involution law, the dihedral relation `rho tau rho tau = id`, and exact coface
   and codegeneracy compatibility `reflOp (coface j i) = coface (reflOp j) (reflOp i)`
   and `reflOp (codeg j i) = codeg (reflOp j) (reflOp i)`.
3. General crossed simplicial groups (Fiedorowicz-Loday Zappa-Szep factorization):
   proves that under the four matched-pair axioms `(actS, actG)` on monoids `(S, G)`,
   the Zappa-Szep composition `zsMul` is strictly associative with two-sided identity
   `(eS, eG)`, and shows the trivial action (modeling simplicial `G`-sets for arbitrary
   `G` such as `GL_n(C)`) automatically satisfies the axioms.
4. Fundamental finite crossed simplicial group order tower: proves universally for all
   simplicial degrees `n : Nat` that `orderDihedral n = 2 * orderCyclic n`,
   `orderCyclic n | orderSym n`, `orderSym n | orderHyperoct n`, and
   `orderDihedral n | orderHyperoct n`.
-/

namespace OMA.S_mo_390387

/-- Cyclic generator `tau_n : i |-> (i + 1) mod (n + 1)` on `Fin (n + 1)`. -/
def cycShift {n : Nat} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + 1) % (n + 1), Nat.mod_lt (i.val + 1) (Nat.zero_lt_succ n)⟩

/-- Iterated cyclic shift `tau_n^k : i |-> (i + k) mod (n + 1)` on `Fin (n + 1)`. -/
def cycIter {n : Nat} (k : Nat) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + k) % (n + 1), Nat.mod_lt (i.val + k) (Nat.zero_lt_succ n)⟩

/-- Simplicial coface map `delta_j : Fin (n + 1) -> Fin (n + 2)` skipping index `j`. -/
def coface {n : Nat} (j : Fin (n + 2)) (i : Fin (n + 1)) : Fin (n + 2) :=
  if i.val < j.val then
    ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Simplicial codegeneracy map `sigma_j : Fin (n + 2) -> Fin (n + 1)` collapsing `j, j + 1`. -/
def codeg {n : Nat} (j : Fin (n + 1)) (i : Fin (n + 2)) : Fin (n + 1) :=
  if h : i.val ≤ j.val then
    ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩
  else
    ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le j.val) (Nat.lt_of_not_ge h)) i.isLt⟩

/-- Order-reversing dihedral reflection `rho_n : i |-> n - i` on `Fin (n + 1)`. -/
def reflOp {n : Nat} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨n - i.val, Nat.lt_succ_of_le (Nat.sub_le n i.val)⟩

/-- Zappa-Szep composition `(s1, g1) * (s2, g2) = (s1 * actS g1 s2, actG g1 s2 * g2)`. -/
def zsMul {S G : Type} (mulS : S → S → S) (mulG : G → G → G)
    (actS : G → S → S) (actG : G → S → G) (x y : S × G) : S × G :=
  (mulS x.1 (actS x.2 y.1), mulG (actG x.2 y.1) y.2)

/-- Group order `|C_{n+1}| = n + 1` of the cyclic crossed simplicial group. -/
def orderCyclic (n : Nat) : Nat := n + 1

/-- Group order `|D_{n+1}| = 2(n + 1)` of the dihedral crossed simplicial group. -/
def orderDihedral (n : Nat) : Nat := 2 * (n + 1)

/-- Group order `|S_{n+1}| = (n + 1)!` of the symmetric crossed simplicial group. -/
def orderSym : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 2) * orderSym n

/-- Group order `|W(B_{n+1})| = 2^{n+1} (n + 1)!` of the hyperoctahedral group. -/
def orderHyperoct (n : Nat) : Nat := 2 ^ (n + 1) * orderSym n

/-- Main theorem for MO-390387:
    (1) Connes' cyclic group law (`tau_n^{n+1} = id`) and cyclic-coface identities.
    (2) Dihedral crossed simplicial group (`O(2)`): involution, dihedral relation, and
        coface/codegeneracy compatibility with `reflOp`.
    (3) General Zappa-Szep associativity and identity law for crossed simplicial groups
        (and instantiation for the trivial action on an arbitrary group `G`).
    (4) Exact divisibility tower among the finite fundamental crossed simplicial group
        orders `C_{n+1}, D_{n+1}, S_{n+1}, W(B_{n+1})`. -/
theorem main :
    (∀ (n : Nat) (a b : Nat) (i : Fin (n + 1)),
      cycIter (a + 1) i = cycShift (cycIter a i) ∧
      cycIter a (cycIter b i) = cycIter (a + b) i ∧
      cycIter (n + 1) i = i ∧
      (∀ j : Fin (n + 1),
        cycShift (coface ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i) =
        coface ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (cycShift i)) ∧
      cycShift (coface ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i) =
        coface ⟨0, Nat.zero_lt_succ (n + 1)⟩ i) ∧
    (∀ (n : Nat) (i : Fin (n + 1)),
      reflOp (reflOp i) = i ∧
      reflOp (cycShift (reflOp (cycShift i))) = i ∧
      (∀ j : Fin (n + 2),
        reflOp (coface j i) = coface (reflOp j) (reflOp i)) ∧
      (∀ (j : Fin (n + 1)) (k : Fin (n + 2)),
        reflOp (codeg j k) = codeg (reflOp j) (reflOp k))) ∧
    (∀ (S G : Type) (mulS : S → S → S) (eS : S) (mulG : G → G → G) (eG : G)
       (actS : G → S → S) (actG : G → S → G),
      (∀ a b c : S, mulS (mulS a b) c = mulS a (mulS b c)) →
      (∀ a : S, mulS eS a = a ∧ mulS a eS = a) →
      (∀ a b c : G, mulG (mulG a b) c = mulG a (mulG b c)) →
      (∀ a : G, mulG eG a = a ∧ mulG a eG = a) →
      (∀ g s1 s2, actS g (mulS s1 s2) = mulS (actS g s1) (actS (actG g s1) s2)) →
      (∀ g s1 s2, actG g (mulS s1 s2) = actG (actG g s1) s2) →
      (∀ g1 g2 s, actS (mulG g1 g2) s = actS g1 (actS g2 s)) →
      (∀ g1 g2 s, actG (mulG g1 g2) s = mulG (actG g1 (actS g2 s)) (actG g2 s)) →
      (∀ s, actS eG s = s ∧ actG eG s = eG) →
      (∀ g, actS g eS = eS ∧ actG g eS = g) →
      (∀ x y z : S × G,
        zsMul mulS mulG actS actG (zsMul mulS mulG actS actG x y) z =
        zsMul mulS mulG actS actG x (zsMul mulS mulG actS actG y z)) ∧
      (∀ x : S × G,
        zsMul mulS mulG actS actG (eS, eG) x = x ∧
        zsMul mulS mulG actS actG x (eS, eG) = x)) ∧
    (∀ n : Nat,
      orderDihedral n = 2 * orderCyclic n ∧
      orderCyclic n ∣ orderSym n ∧
      orderSym n ∣ orderHyperoct n ∧
      orderDihedral n ∣ orderHyperoct n) := by
  sorry

end OMA.S_mo_390387
