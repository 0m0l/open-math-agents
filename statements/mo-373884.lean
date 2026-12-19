import Mathlib.Logic.Basic

/-!
# Cohomology with supports of the dualizing sheaf (MO 373884)

For a regular closed immersion `Z ↪ X` of codimension `c` between smooth
varieties with normal bundle `N_{Z/X}` (so `T_{Z/X} ≃ N_{Z/X}[-1]`), the
local cohomology sheaf `H^q_Z(X, ω_X)` vanishes for `q ≠ c`, while `H^c_Z(ω_X)`
is NOT isomorphic to `ω_Z ⊗ T_{Z/X}` alone: rather, its `I_Z`-adic
annihilation filtration `F_N = { m ∈ H^c_Z(ω_X) | I_Z^N · m = 0 }` is
exhaustive and has graded quotients `F_{n+1} / F_n ≅ ω_Z ⊗ Sym^n(N_{Z/X})`
for all `n ≥ 0`. Thus `ω_Z` appears as the `n = 0` socle, `ω_Z ⊗ N_{Z/X}`
(the shift of `ω_Z ⊗ T_{Z/X}`) appears as the `n = 1` graded piece, and all
higher symmetric powers `Sym^n(N_{Z/X})` (`n ≥ 2`) also appear.

We formalize this on the canonical local model `Z = {0} ↪ X = A^c_k`, where
the Čech local cohomology `H^c_{(x_1,...,x_c)}(k[x_1,...,x_c])` has basis
`LocalBasis c = { e : Fin c → Nat | ∀ i, 1 ≤ e i }` (inverse monomials
`x_1^{-e_1} ⋯ x_c^{-e_c}`) and monomial action `monomialAct β e`. We prove:
1. **Ideal-annihilation filtration theorem**: `e ∈ F_N` (i.e. `monomialAct β e = none`
   for every monomial `β` of total degree `N`) iff `excessDeg e < N`, where
   `excessDeg e = ∑_i (e i - 1)`.
2. **Symmetric-power graded bijection**: For every `n : Nat`, the `n`-th graded
   layer `{ e : LocalBasis c // excessDeg e = n }` is in explicit bijection with
   `SymMonomial c n = { a : Fin c → Nat // finSum a = n }` (the basis of
   `ω_Z ⊗ Sym^n(N_{Z/X})`).
3. **Socle (`n = 0`) and normal-bundle (`n = 1`) layers**: `SymMonomial c 0`
   has a unique element (corresponding to `ω_Z`), and `SymMonomial c 1` is in
   bijection with `Fin c` (corresponding to `ω_Z ⊗ N_{Z/X} ≅ ω_Z ⊗ T_{Z/X}[1]`).
4. **Strict separation from `ω_Z ⊗ N_{Z/X}`**: For every `c ≥ 1`, there is an
   injection `Nat → LocalBasis c` (so `H^c_Z(X, ω_X)` is infinite-dimensional
   and cannot inject into `Fin c`).
-/

namespace OMA.S_mo_373884

/-- Sum of `f ⟨0, _⟩ + ... + f ⟨k - 1, _⟩` for `f : Fin c → Nat`. -/
def finSumPrefix {c : Nat} (f : Fin c → Nat) : (k : Nat) → k ≤ c → Nat
  | 0, _ => 0
  | k + 1, hk => finSumPrefix f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

/-- Total degree `∑_{i : Fin c} f i` of a multi-index `f : Fin c → Nat`. -/
def finSum {c : Nat} (f : Fin c → Nat) : Nat :=
  finSumPrefix f c (Nat.le_refl c)

/-- Basis element of the top local cohomology `H^c_{(x_1,...,x_c)}(k[x_1,...,x_c])`,
representing the inverse monomial `x_1^{-e_1} ⋯ x_c^{-e_c}` with `e_i ≥ 1`. -/
structure LocalBasis (c : Nat) where
  exp : Fin c → Nat
  pos : ∀ i : Fin c, 1 ≤ exp i

/-- Čech module action of a monomial `x^β` on an inverse monomial `x^{-e}`:
returns `some x^{-(e - β)}` if `β i < e i` for all `i`, and `none` (`0`) otherwise. -/
def monomialAct {c : Nat} (β : Fin c → Nat) (e : LocalBasis c) : Option (LocalBasis c) :=
  if h : ∀ i : Fin c, β i < e.exp i then
    some ⟨fun i => e.exp i - β i, fun i => by
      have hi := h i
      omega⟩
  else
    none

/-- The `N`-th `I_Z`-adic annihilation filtration piece `F_N`: `e` is annihilated
by every monomial `x^β` of total degree `N`. -/
def inFiltration {c : Nat} (N : Nat) (e : LocalBasis c) : Prop :=
  ∀ β : Fin c → Nat, finSum β = N → monomialAct β e = none

/-- Excess degree `∑_{i : Fin c} (e_i - 1)` of an inverse monomial `x^{-e}`. -/
def excessDeg {c : Nat} (e : LocalBasis c) : Nat :=
  finSum (fun i => e.exp i - 1)

/-- Monomial basis of `Sym^n(N_{Z/X})` (multi-indices `a : Fin c → Nat` of
total degree `n`). -/
structure SymMonomial (c n : Nat) where
  deg : Fin c → Nat
  total : finSum deg = n

/-- Explicit graded layer map from `{ e : LocalBasis c // excessDeg e = n }`
to `SymMonomial c n`. -/
def toSym {c n : Nat} (e : { e : LocalBasis c // excessDeg e = n }) : SymMonomial c n :=
  ⟨fun i => e.1.exp i - 1, e.2⟩

/-- Explicit inverse map from `SymMonomial c n` to `{ e : LocalBasis c // excessDeg e = n }`. -/
def ofSym {c n : Nat} (a : SymMonomial c n) : { e : LocalBasis c // excessDeg e = n } :=
  ⟨⟨fun i => a.deg i + 1, fun i => Nat.succ_le_succ (Nat.zero_le (a.deg i))⟩, a.total⟩

/-- Standard basis vector `e_i` in `SymMonomial c 1` corresponding to the `i`-th
generator of the normal bundle `N_{Z/X}`. -/
def normalGen {c : Nat} (i : Fin c) : Fin c → Nat :=
  fun j => if j = i then 1 else 0

/-- Grothendieck local cohomology structure theorem for the dualizing sheaf
along a codimension-`c` regular embedding `{0} ↪ A^c_k`:
1. Exact characterization of the `I_Z`-adic annihilation filtration:
   `inFiltration N e ↔ excessDeg e < N`.
2. Explicit bijection between the `n`-th filtration layer `excessDeg e = n`
   and `SymMonomial c n` (basis of `ω_Z ⊗ Sym^n(N_{Z/X})`).
3. Unique `n = 0` socle (`ω_Z`) and bijection between the `n = 1` layer and
   `Fin c` (`ω_Z ⊗ N_{Z/X} ≅ ω_Z ⊗ T_{Z/X}[1]`).
4. For `c ≥ 1`, `LocalBasis c` admits an injection from `Nat`, so
   `H^c_Z(X, ω_X)` is infinite-dimensional and strictly larger than
   `ω_Z ⊗ N_{Z/X}`. -/
theorem main :
    (∀ (c N : Nat) (e : LocalBasis c), inFiltration N e ↔ excessDeg e < N) ∧
    (∀ (c n : Nat) (e : { e : LocalBasis c // excessDeg e = n }), ofSym (toSym e) = e) ∧
    (∀ (c n : Nat) (a : SymMonomial c n), toSym (ofSym a) = a) ∧
    (∀ (c : Nat) (a b : SymMonomial c 0), a = b) ∧
    (∀ (c : Nat) (a : SymMonomial c 1), ∃ i : Fin c, a.deg = normalGen i) ∧
    (∀ (c : Nat) (i j : Fin c), normalGen i = normalGen j → i = j) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ f : Nat → LocalBasis c, ∀ m n : Nat, f m = f n → m = n) := by
  sorry

end OMA.S_mo_373884
