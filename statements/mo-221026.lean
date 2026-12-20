import Mathlib.Init

/-!
Superpolynomial growth (the explicit independent question).
A list of positive integers represents a product of projective spaces
of those dimensions. Such products are smooth Fano: the anticanonical
bundle is the external product of the ample O(d+1). cls takes a product
to its deformation class. The geometric input is invariance of total
Betti number in smooth proper families and the Künneth formula:
a P^d factor multiplies the total by d+1. The arithmetic inputs are
distinct odd primes p(i) and the usual prime valuations.

For each k we construct in EVERY dimension n an injective family
indexed by k-tuples in [0, floor(n/C_k)], C_k independent of n.
In particular its cardinality (1+floor(n/C_k))^k exceeds (n/C_k)^k,
so taking k larger than any prescribed polynomial degree suffices.
Recover the multiplicities from valuations, ignoring the P¹ padding.
-/
namespace OMA.S_mo_221026

def copies (d : Nat) : Nat → List Nat → List Nat
  | 0, l => l
  | m+1, l => d :: copies d m l

def budget (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => budget p j + (p j - 1)

def raw (p a : Nat → Nat) : Nat → List Nat
  | 0 => []
  | j+1 => copies (p j-1) (a j) (raw p a j)

theorem main :
    ∀ (T : Type) (cls : List Nat → T) (betti : T → Nat) (p : Nat → Nat)
      (v : Nat → Nat → Nat),
    betti (cls []) = 1 →
    (∀ d l, 0 < d → betti (cls (d :: l)) = (d+1) * betti (cls l)) →
    (∀ i, 2 < p i) →
    (∀ i, v i 1 = 0) →
    (∀ i n, 0 < n → v i (2*n) = v i n) →
    (∀ i j n, 0 < n → v i (p j * n) = v i n + if i = j then 1 else 0) →
    ∀ k : Nat, ∃ C : Nat, 0 < C ∧ ∀ n : Nat,
    ∃ F : (Fin k → Fin (n / C + 1)) → List Nat,
      (∀ x, (F x).sum = n ∧ ∀ d ∈ F x, 0 < d) ∧
      ∀ x y, cls (F x) = cls (F y) → x = y := by
  sorry

end OMA.S_mo_221026
