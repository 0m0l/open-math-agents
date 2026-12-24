import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Does Kudo's transgression theorem still hold when the coefficient is ℤ/pⁿℤ?

Source: https://mathoverflow.net/questions/415638

Kudo's transgression theorem (McCleary, *A User's Guide to Spectral Sequences*, Theorem 6.16)
states that for an odd prime `p`, in a Serre (in particular, Lyndon-Hochschild-Serre) spectral
sequence with trivial local coefficients over `𝔽_p`, if a class `x ∈ E_2^{0, 2k} ≅ H^{2k}(N; 𝔽_p)`
is transgressive and transgresses to the class represented by
`y ∈ E_2^{2k+1, 0} ≅ H^{2k+1}(Q; 𝔽_p)`,
then `P^k x = x^p` (and `y ⊗ x^{p-1}`) is also transgressive.

The question asks whether Kudo's transgression theorem still holds in the
Lyndon-Hochschild-Serre spectral sequence when the coefficient ring is `ℤ/p^2ℤ` or more generally
`ℤ/p^nℤ` (`n ≥ 2`) for an odd prime `p`; in particular, whether `x^p ∈ H^{2kp}(N; ℤ/p^nℤ)` remains
transgressive whenever `x ∈ H^{2k}(N; ℤ/p^nℤ)` (`k ≥ 1`) is transgressive.
-/

namespace OMA.S_mo_415638

open scoped BigOperators

/-- Inhomogeneous bar `m`-cochains of a group `G` with trivial coefficients in `R`. -/
abbrev Cochain (G R : Type*) (m : ℕ) : Type _ :=
  (Fin m → G) → R

/-- The `i`-th internal face of an `(m + 1)`-tuple in `G`, multiplying entries `i` and `i + 1`. -/
def faceTuple {G : Type*} [Mul G] {m : ℕ} (i : Fin m) (g : Fin (m + 1) → G) : Fin m → G :=
  fun j =>
    if j < i then g j.castSucc
    else if j = i then g i.castSucc * g i.succ
    else g j.succ

/-- Inhomogeneous bar coboundary `C^m(G; R) → C^{m+1}(G; R)` for trivial `G`-action on `R`. -/
def coboundary {G R : Type*} [Mul G] [CommRing R] (m : ℕ)
    (f : Cochain G R m) : Cochain G R (m + 1) :=
  fun g =>
    f (fun j => g j.succ) +
    (∑ i : Fin m, (-1 : R) ^ (i.val + 1) * f (faceTuple i g)) +
    (-1 : R) ^ (m + 1) * f (fun j => g j.castSucc)

/-- An `m`-cochain `f` is a cocycle if its coboundary vanishes. -/
def IsCocycle {G R : Type*} [Mul G] [CommRing R] {m : ℕ} (f : Cochain G R m) : Prop :=
  coboundary m f = 0

/-- An `m`-cochain `f` is a coboundary (`0` in degree `0`, `δ h` in degree `m + 1`). -/
def IsCoboundary {G R : Type*} [Group G] [CommRing R] : {m : ℕ} → Cochain G R m → Prop
  | 0, f => f = 0
  | m + 1, f => ∃ h : Cochain G R m, coboundary m h = f

/-- The type of inhomogeneous bar `m`-cocycles of `G` with trivial coefficients in `R`. -/
def Cocycle (G R : Type*) [Group G] [CommRing R] (m : ℕ) : Type _ :=
  {f : Cochain G R m // IsCocycle f}

/-- Cohomological equivalence of `m`-cocycles modulo coboundaries. -/
def CohomRel (G R : Type*) [Group G] [CommRing R] (m : ℕ)
    (f₁ f₂ : Cocycle G R m) : Prop :=
  IsCoboundary (fun g => f₁.1 g - f₂.1 g)

/-- Group cohomology `H^m(G; R)` with trivial `R`-coefficients. -/
def GroupCohom (G R : Type*) [Group G] [CommRing R] (m : ℕ) : Type _ :=
  Quot (CohomRel G R m)

/-- The cohomology class in `H^m(G; R)` represented by an `m`-cocycle. -/
def cohomMk {G R : Type*} [Group G] [CommRing R] {m : ℕ}
    (f : Cocycle G R m) : GroupCohom G R m :=
  Quot.mk (CohomRel G R m) f

/-- Contravariant pullback of cochains along a group homomorphism `φ : H →* G`. -/
def cochainPull {H G R : Type*} [Group H] [Group G] (φ : H →* G) {m : ℕ}
    (f : Cochain G R m) : Cochain H R m :=
  fun h => f (fun i => φ (h i))

/-- Triviality of the conjugation action of `G` (hence `G ⧸ N`) on `H^*(N; R)`, giving trivial
local coefficients on the `E_2`-page of the Lyndon-Hochschild-Serre spectral sequence. -/
def HasTrivialCohomAction {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (R : Type*) [CommRing R] : Prop :=
  ∀ (m : ℕ) (γ : G) (f : Cocycle N R m)
    (hγ : IsCocycle (cochainPull (MulAut.conjNormal (H := N) γ).toMonoidHom f.1)),
    cohomMk ⟨cochainPull (MulAut.conjNormal (H := N) γ).toMonoidHom f.1, hγ⟩ = cohomMk f

/-- Alexander-Whitney cup product of bar cochains with trivial coefficients in `R`. -/
def cochainCup {G R : Type*} [CommRing R] {a b : ℕ}
    (f : Cochain G R a) (h : Cochain G R b) : Cochain G R (a + b) :=
  fun g => f (fun i => g (Fin.castAdd b i)) * h (fun j => g (Fin.natAdd a j))

/-- Iterated `d`-fold cup power `C^m(G; R) → C^{m * d}(G; R)`. -/
def cochainPow {G R : Type*} [CommRing R] {m : ℕ}
    (f : Cochain G R m) : (d : ℕ) → Cochain G R (m * d)
  | 0 => fun _ => 1
  | d + 1 => cochainCup (cochainPow f d) f

/-- Relation characterizing `xd = x ^ d` in `H^{m * d}(G; R)` under the cup product. -/
def IsCupPower {G R : Type*} [Group G] [CommRing R] {m : ℕ}
    (x : GroupCohom G R m) (d : ℕ) (xd : GroupCohom G R (m * d)) : Prop :=
  ∃ (f : Cocycle G R m) (hpow : IsCocycle (cochainPow f.1 d)),
    cohomMk f = x ∧ cohomMk ⟨cochainPow f.1 d, hpow⟩ = xd

/-- Hochschild-Serre transgression of `x ∈ H^m(N; R)` to the class represented by
`y ∈ H^{m+1}(G ⧸ N; R)` in the Lyndon-Hochschild-Serre spectral sequence of
`1 → N → G → G ⧸ N → 1` with trivial `R`-coefficients. -/
def TransgressesTo {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (R : Type*) [CommRing R] {m : ℕ}
    (x : GroupCohom N R m) (y : GroupCohom (G ⧸ N) R (m + 1)) : Prop :=
  ∃ (c : Cochain G R m) (z : Cocycle (G ⧸ N) R (m + 1))
    (hcN : IsCocycle (cochainPull N.subtype c)),
    cohomMk ⟨cochainPull N.subtype c, hcN⟩ = x ∧
    cohomMk z = y ∧
    coboundary m c = cochainPull (QuotientGroup.mk' N) z.1

/-- A class `x ∈ H^m(N; R)` is transgressive if it transgresses to some class in
`H^{m+1}(G ⧸ N; R)`. -/
def IsTransgressive {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (R : Type*) [CommRing R] {m : ℕ} (x : GroupCohom N R m) : Prop :=
  ∃ y : GroupCohom (G ⧸ N) R (m + 1), TransgressesTo N R x y

theorem main :
    ∀ (p n : ℕ), Nat.Prime p → Odd p → 2 ≤ n →
      ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
        HasTrivialCohomAction N (ZMod (p ^ n)) →
        ∀ (k : ℕ), 0 < k →
          ∀ (x : GroupCohom N (ZMod (p ^ n)) (2 * k))
            (y : GroupCohom (G ⧸ N) (ZMod (p ^ n)) (2 * k + 1)),
            TransgressesTo N (ZMod (p ^ n)) x y →
            ∀ (xp : GroupCohom N (ZMod (p ^ n)) (2 * k * p)),
              IsCupPower x p xp →
              IsTransgressive N (ZMod (p ^ n)) xp := by
  sorry

end OMA.S_mo_415638
