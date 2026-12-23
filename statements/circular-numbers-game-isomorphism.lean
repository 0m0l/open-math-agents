import Mathlib

/-!
# Circular permutations and the type A numbers-game poset

Source: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i3p31/pdf#page=40 (Conjecture 49, Section 8)

A. Abram, N. Chapelier-Laget and C. Reutenauer, An order on circular permutations, Electron. J.
Combin. 28(3) (2021), #P3.31, Conjecture 49: The poset of circular permutations and the poset in
[9] for the case A_n are isomorphic. Here [9] is Q. R. Gashi, T. Schedler and D. E. Speyer,
Looping of the numbers game and the alcoved hypercube, J. Combin. Theory Ser. A 119 (2012)
713-730, https://doi.org/10.1016/j.jcta.2011.11.012 (arXiv:0909.5324), whose poset is defined in
its Section 4.2.

Circular permutations (Abram, Chapelier-Laget, Reutenauer, Section 2). A circular permutation is
an m-cycle in the symmetric group S_m, written in cyclic form (w) for a word w on the letters
1, ..., m. Define (w) → (w') if w has some circular factor sr (the letter s immediately followed,
cyclically, by the letter r) with s > r + 1, and w' is obtained by replacing in w this factor by rs;
equivalently (Remark 8) (w') = (rs) ∘ (w) ∘ (rs) as permutations. The reflexive and transitive
closure of → is a partial order (Corollary 4), with smallest element (12 ... m) and largest
(m ... 21).

The numbers game (Gashi, Schedler, Speyer, Sections 1.1, 2, 3, 4.2). Let Γ be the extended Dynkin
graph of type A_n, a cycle on the vertex set I = {0, 1, ..., n}, with its standard Cartan matrix
C = (c_ij): c_ii = 2, c_ij = -1 for adjacent i ≠ j (for n = 1 the two vertices are joined by a
double edge and c_01 = c_10 = -2), c_ij = 0 otherwise. A configuration is a vector v of real
numbers indexed by I (the amplitudes). Firing a vertex i replaces v by f_i(v), where
f_i(v)_i = -v_i, f_i(v)_j = v_j - c_ij v_i if j is adjacent to i, and f_i(v)_j = v_j otherwise.
Every vertex of this graph is extending; for the extending vertex i0, ρ^(i0) is the configuration
with δ · ρ^(i0) = 0 (here δ = (1, ..., 1)) and amplitude 1 at every vertex j ≠ i0, so its
amplitude at i0 is -n. The poset P^(i0) is the set of configurations obtainable from ρ^(i0) by
firing vertices of amplitude < -1, where v ≤ w when w is obtainable from v in this way. Both
posets have n! elements when the circular permutations are taken on n + 1 letters.

Statement: for every n ≥ 1, the poset of circular permutations on n + 1 letters is isomorphic to
the poset P^(i0) of the numbers game on the extended Dynkin graph of type A_n.

Conventions:
- n is a natural number with 1 ≤ n (A_n needs n ≥ 1; with n = 0 the first set below is empty and
  the second is a single point).
- Indexing: the conjecture leaves the match of sizes implicit; circular permutations on n + 1
  letters go with type A_n, the only match under which the two sets have the same size (n! each:
  there are n! cycles of length n + 1, and S_(n+1) splits into n + 1 copies of the second poset).
- The letters 1, ..., n + 1 are modelled as Fin (n + 1) = {0, ..., n}; the shift by one does not
  change the condition s > r + 1, written r + 2 ≤ s.
- A circular permutation is an Equiv.Perm (Fin (n + 1)) that is a cycle (Equiv.Perm.IsCycle) whose
  support is everything, i.e. an (n + 1)-cycle (CircPerm). The cyclic word (w_1 ... w_(n+1)) is the
  permutation sending w_k to w_(k+1) and w_(n+1) to w_1, so the circular factor sr means σ s = r,
  and replacing it by rs gives the conjugate Equiv.swap r s * σ * Equiv.swap r s (circStep is the
  relation →).
- The vertex set I of the extended Dynkin graph of type A_n is ZMod (n + 1), the vertex i being
  adjacent to i + 1 and i - 1; cartan n is its Cartan matrix, counted with multiplicity, which for
  n = 1 gives the off-diagonal entries -2 of the standard matrix of type A_1 extended.
  fire n i v is f_i(v), written uniformly as v_j - c_ij v_i (the diagonal entry 2 gives -v_i).
- Amplitudes are integers: the source allows real amplitudes, but the start and the Cartan matrix
  are integral, so the configurations obtainable from the start are the same.
- The fixed extending vertex is i0 = 0, and start n is ρ^(0) (amplitude -n at 0 and 1 elsewhere).
  The posets for the other vertices are isomorphic to this one by rotating the cycle (Section 4.2).
- gameStep n v w: w is obtained from v by firing one vertex of amplitude strictly less than -1.
  Reach n is the set of configurations obtainable from start n in finitely many such steps.
- Both orders are reflexive-transitive closures (Relation.ReflTransGen) of the move relations:
  for circular permutations by Definition 3 and Corollary 4, for the numbers game by obtainability.
  Both are partial orders by the sources, so isomorphic posets is stated as a bijection f between
  the two sets with σ ≤ τ if and only if f σ ≤ f τ. The direction of → (increasing rank) is matched
  with the direction of firing (increasing degree); both posets are self-dual (Corollary 7 of the
  first source, Section 4.2 of the second), so matching the opposite directions is equivalent.

Credit: @cenyejinxi
-/

namespace OMA.S_circular_numbers_game_isomorphism

/-- Circular permutations on the letters `Fin (n + 1)`: the `(n + 1)`-cycles. -/
abbrev CircPerm (n : ℕ) : Type :=
  {σ : Equiv.Perm (Fin (n + 1)) // σ.IsCycle ∧ σ.support = Finset.univ}

/-- The relation `→` of Definition 3: `σ` has the circular factor `s r` (that is `σ s = r`) with
`s ≥ r + 2`, and `τ` is obtained by replacing it by `r s`, i.e. by conjugating with `(r s)`. -/
def circStep (n : ℕ) (σ τ : CircPerm n) : Prop :=
  ∃ r s : Fin (n + 1), r.val + 2 ≤ s.val ∧ σ.1 s = r ∧
    τ.1 = Equiv.swap r s * σ.1 * Equiv.swap r s

/-- The Cartan matrix of the extended Dynkin graph of type `A_n`, the cycle on `ZMod (n + 1)`
in which `i` is joined to `i + 1` and to `i - 1` (a double edge when `n = 1`). -/
def cartan (n : ℕ) (i j : ZMod (n + 1)) : ℤ :=
  (if j = i then 2 else 0) - (if j = i + 1 then 1 else 0) - (if j = i - 1 then 1 else 0)

/-- Firing the vertex `i`: the amplitude at `j` becomes `v j - c_ij * v i`. -/
def fire (n : ℕ) (i : ZMod (n + 1)) (v : ZMod (n + 1) → ℤ) : ZMod (n + 1) → ℤ :=
  fun j => v j - cartan n i j * v i

/-- One move of the game: fire a vertex whose amplitude is strictly less than `-1`. -/
def gameStep (n : ℕ) (v w : ZMod (n + 1) → ℤ) : Prop :=
  ∃ i : ZMod (n + 1), v i < -1 ∧ w = fire n i v

/-- The starting configuration `ρ^(0)`: amplitude `-n` at the extending vertex `0`, `1` elsewhere. -/
def start (n : ℕ) : ZMod (n + 1) → ℤ :=
  fun j => if j = 0 then -(n : ℤ) else 1

/-- The configurations obtainable from `start n` by firing vertices of amplitude `< -1`. -/
abbrev Reach (n : ℕ) : Type :=
  {v : ZMod (n + 1) → ℤ // Relation.ReflTransGen (gameStep n) (start n) v}

/-- Conjecture 49 of Abram, Chapelier-Laget and Reutenauer: for every `n ≥ 1` the poset of circular
permutations on `n + 1` letters is isomorphic to the numbers-game poset of type `A_n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ f : CircPerm n ≃ Reach n, ∀ σ τ : CircPerm n,
      Relation.ReflTransGen (circStep n) σ τ ↔
        Relation.ReflTransGen (gameStep n) (f σ).1 (f τ).1 := by
  sorry

end OMA.S_circular_numbers_game_isomorphism
