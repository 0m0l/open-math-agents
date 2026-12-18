import Mathlib.Init

/-!
# Witten-Reshetikhin-Turaev invariants and the genus-2 hyperelliptic involution

Source: https://mathoverflow.net/questions/334232

For a modular tensor category with finite set of simple objects indexed by `Fin r`,
duality involution `dual`, and fusion coefficients `N`, the genus-1 state space has
basis indexed by `Fin r` with hyperelliptic involution acting by `a ↦ dual a`, while
the multiplicity-free genus-2 theta-spine state space has basis indexed by admissible
triples `(a, b, c)` with `N a b c = 1` and hyperelliptic involution acting by
`(a, b, c) ↦ (dual a, dual b, dual c)`.

The mapping torus invariant `Z(M_U)` is the trace of the operator `U`. Whenever the
theory has a non-self-dual simple object (`dual a ≠ a`), the invariant strictly
distinguishes `M_I` from `M_{-I}` in both genus 1 and genus 2 (with concrete witness
the pointed `Z/3Z` modular fusion ring, giving `3 ≠ 1` in genus 1 and `9 ≠ 1` in
genus 2). Conversely, when every simple object is self-dual, the hyperelliptic
involution acts trivially on both state spaces and cannot be detected by mapping
torus traces.
-/

namespace OMA.S_mo_334232

/-- Sum of an integer-valued function over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Identity matrix on `Fin m`. -/
def matId (m : Nat) (a b : Fin m) : Int :=
  if a = b then 1 else 0

/-- Matrix product on `Fin m`. -/
def matMul (m : Nat) (A B : Fin m → Fin m → Int) (a c : Fin m) : Int :=
  finSum m (fun b => A a b * B b c)

/-- Trace of a matrix on `Fin m` (genus-1 mapping torus WRT invariant). -/
def wrtTrace (m : Nat) (M : Fin m → Fin m → Int) : Int :=
  finSum m (fun a => M a a)

/-- Genus-1 hyperelliptic involution (charge conjugation `a ↦ dual a`). -/
def hypInv1 (r : Nat) (dual : Fin r → Fin r) (a b : Fin r) : Int :=
  if dual a = b then 1 else 0

/-- Fusion-ring axioms for duality `dual` and fusion coefficients `N` on `Fin r`. -/
def isFusionData (r : Nat) (dual : Fin r → Fin r) (N : Fin r → Fin r → Fin r → Nat) : Prop :=
  (∀ a, dual (dual a) = a) ∧
  (∃ e : Fin r, dual e = e ∧ ∀ a b, N a b e = if dual a = b then 1 else 0) ∧
  (∀ a b c, N (dual a) (dual b) (dual c) = N a b c)

/-- Composition of operators on the genus-2 theta-spine basis space. -/
def spineMul (r : Nat)
    (A B : (Fin r × Fin r × Fin r) → (Fin r × Fin r × Fin r) → Int)
    (x z : Fin r × Fin r × Fin r) : Int :=
  finSum r (fun a => finSum r (fun b => finSum r (fun c => A x (a, b, c) * B (a, b, c) z)))

/-- Trace of an operator on the genus-2 theta-spine basis space. -/
def spineTrace (r : Nat)
    (M : (Fin r × Fin r × Fin r) → (Fin r × Fin r × Fin r) → Int) : Int :=
  finSum r (fun a => finSum r (fun b => finSum r (fun c => M (a, b, c) (a, b, c))))

/-- Identity operator on the genus-2 admissible theta-spine state space. -/
def spineId (r : Nat) (N : Fin r → Fin r → Fin r → Nat)
    (x y : Fin r × Fin r × Fin r) : Int :=
  if x = y ∧ N x.1 x.2.1 x.2.2 = 1 then 1 else 0

/-- Genus-2 hyperelliptic involution `(a, b, c) ↦ (dual a, dual b, dual c)` on the
admissible theta-spine state space. -/
def hypInv2 (r : Nat) (dual : Fin r → Fin r) (N : Fin r → Fin r → Fin r → Nat)
    (x y : Fin r × Fin r × Fin r) : Int :=
  if (dual x.1, dual x.2.1, dual x.2.2) = y ∧ N x.1 x.2.1 x.2.2 = 1 then 1 else 0

/-- Detection dichotomy for the hyperelliptic involution via mapping torus traces in
genus 1 and genus 2, together with the concrete `Z/3Z` witness. -/
theorem main :
    (∀ (r : Nat) (dual : Fin r → Fin r) (N : Fin r → Fin r → Fin r → Nat),
      isFusionData r dual N →
      (∃ a : Fin r, dual a ≠ a) →
      1 ≤ wrtTrace r (matMul r (hypInv1 r dual) (matId r)) ∧
      wrtTrace r (matMul r (hypInv1 r dual) (matId r)) < wrtTrace r (matId r) ∧
      1 ≤ spineTrace r (spineMul r (hypInv2 r dual N) (spineId r N)) ∧
      spineTrace r (spineMul r (hypInv2 r dual N) (spineId r N)) <
        spineTrace r (spineId r N)) ∧
    (∀ (r : Nat) (dual : Fin r → Fin r) (N : Fin r → Fin r → Fin r → Nat),
      isFusionData r dual N →
      (∀ a : Fin r, dual a = a) →
      (∀ U : Fin r → Fin r → Int,
        wrtTrace r (matMul r (hypInv1 r dual) U) = wrtTrace r U) ∧
      (∀ U : (Fin r × Fin r × Fin r) → (Fin r × Fin r × Fin r) → Int,
        spineMul r (spineId r N) U = U →
        spineTrace r (spineMul r (hypInv2 r dual N) U) = spineTrace r U)) ∧
    (∃ (dual : Fin 3 → Fin 3) (N : Fin 3 → Fin 3 → Fin 3 → Nat),
      isFusionData 3 dual N ∧
      wrtTrace 3 (matId 3) = 3 ∧
      wrtTrace 3 (matMul 3 (hypInv1 3 dual) (matId 3)) = 1 ∧
      spineTrace 3 (spineId 3 N) = 9 ∧
      spineTrace 3 (spineMul 3 (hypInv2 3 dual N) (spineId 3 N)) = 1) := by
  sorry

end OMA.S_mo_334232
