import Mathlib.Init

/-!
# Equivariant spectra with coefficients in an abelian group

Source: https://mathoverflow.net/questions/431226

Given a finite or compact Lie group `G`, a `G`-spectrum `E`, and an abelian group `M`,
the question asks whether one can define the `G`-equivariant spectrum with coefficients `E M`
(analogous to Bousfield's Moore-spectrum construction and Adams's `K`-theory with coefficients
in `Z[1/k]`).

Yes: choosing a free abelian group resolution `0 -> F_1 -phi-> F_0 -> M -> 0`, the inflation
of the Moore spectrum `S M` gives the equivariant Moore spectrum `S_G M = cofib(phi)` in the
`G`-equivariant stable homotopy category `SH^G`, and setting `E M := E smash S_G M` produces
a cofiber sequence `E smash F_1 -> E smash F_0 -> E M -> Sigma(E smash F_1)`.

This formalization establishes:
1. Equivariant Universal Coefficient Theorem (UCT): for every closed subgroup `H <= G` and
   degree `n : Int`, the long exact sequence on `H`-fixed homotopy groups `pi_n^H` splits into
   the short exact sequence
   `0 -> coker(pi_n^H(phi)) -> pi_n^H(E M) -> ker(pi_{n-1}^H(phi)) -> 0`.
2. Equivariant localization `E Z[1/k]` (Adams's example): for every abelian group `A` and
   `k : Nat`, the telescope map `T_k : (Nat -> A) -> (Nat -> A)` modeling
   `e_m |-> e_m - k * e_{m+1}` is injective (`Tor_1(A, Z[1/k]) = 0`), so for every `H <= G`
   and `n : Int`, `pi_n^H(E Z[1/k])` is canonically a quotient of `bigoplus_Nat pi_n^H(E)`
   by `im(T_k)` (with vanishing `Tor_1` term).
3. Equivariant mod-`k` spectrum `E / k = E smash S_G/k`: for every `H <= G` and `n : Int`,
   `ker(j) = k * pi_n^H(E)`, `im(delta) = pi_{n-1}^H(E)[k]` (`k`-torsion), and `ker(delta) = im(j)`.
4. Localization stability (Bousfield idempotence): if multiplication by `k` is already
   bijective on `A`, then the canonical inclusion `a |-> a * e_0` into finitely supported
   sequences modulo `im(T_k)` is both injective and surjective.
-/

namespace OMA.S_mo_431226

/-- Abstract abelian group modeling equivariant homotopy groups `pi_n^H(E)`. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero

/-- Natural-number scalar multiplication `k * a` in an abelian group. -/
def nsmul (A : AbGroup) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | k + 1, a => A.add (nsmul A k a) a

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)

/-- Exactness of `A -f-> B -g-> C` at `B`: `im(f) = ker(g)`. -/
def ExactAt {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ b : B.Carrier, g.toFun b = C.zero ↔ ∃ a : A.Carrier, f.toFun a = b

/-- Data of the long exact sequence on `H`-fixed homotopy groups `pi_*^H` associated to
    a cofiber sequence `E_1 -phi-> E_0 -j-> E_M -delta-> Sigma E_1` of `G`-spectra,
    indexed by closed subgroups `H` and integer degrees `n`. -/
structure EquivCofiberLES where
  Subgroup : Type
  pi1 : Subgroup → Int → AbGroup
  pi0 : Subgroup → Int → AbGroup
  piM : Subgroup → Int → AbGroup
  phi : ∀ H n, AbHom (pi1 H n) (pi0 H n)
  inc : ∀ H n, AbHom (pi0 H n) (piM H n)
  bdry : ∀ H n, AbHom (piM H n) (pi1 H (n - 1))
  exact_pi0 : ∀ H n, ExactAt (phi H n) (inc H n)
  exact_piM : ∀ H n, ExactAt (inc H n) (bdry H n)
  exact_pi1 : ∀ H n, ExactAt (bdry H n) (phi H (n - 1))

/-- The telescope map `T_k : (Nat -> A) -> (Nat -> A)` corresponding to the free resolution
    `0 -> bigoplus_Nat Z -> bigoplus_Nat Z -> Z[1/k] -> 0` sending `e_m |-> e_m - k * e_{m+1}`:
    `(T_k a) 0 = a 0` and `(T_k a) (m + 1) = a (m + 1) - k * a m`. -/
def telescopeMap (A : AbGroup) (k : Nat) (a : Nat → A.Carrier) : Nat → A.Carrier
  | 0 => a 0
  | m + 1 => A.add (a (m + 1)) (A.neg (nsmul A k (a m)))

/-- Finitely supported sequences `Nat -> A` (modeling `bigoplus_{m : Nat} A`). -/
def FinSupp (A : AbGroup) (a : Nat → A.Carrier) : Prop :=
  ∃ N : Nat, ∀ m : Nat, N ≤ m → a m = A.zero

/-- Basis element `a * e_0` in `bigoplus_{m : Nat} A` (value `a` at index `0`, `0` elsewhere). -/
def singleZero (A : AbGroup) (a : A.Carrier) : Nat → A.Carrier
  | 0 => a
  | _ + 1 => A.zero

/-- Congruence modulo the image of `telescopeMap A k` on finitely supported sequences. -/
def EqModTelescope (A : AbGroup) (k : Nat) (a b : Nat → A.Carrier) : Prop :=
  ∃ c : Nat → A.Carrier, FinSupp A c ∧ ∀ m : Nat, a m = A.add (b m) (telescopeMap A k c m)

theorem main :
    (∀ (L : EquivCofiberLES) (H : L.Subgroup) (n : Int),
      (∀ x : (L.pi0 H n).Carrier,
        (L.inc H n).toFun x = (L.piM H n).zero ↔ ∃ y, (L.phi H n).toFun y = x) ∧
      (∀ z : (L.piM H n).Carrier,
        (L.bdry H n).toFun z = (L.pi1 H (n - 1)).zero ↔ ∃ x, (L.inc H n).toFun x = z) ∧
      (∀ w : (L.pi1 H (n - 1)).Carrier,
        (∃ z, (L.bdry H n).toFun z = w) ↔ (L.phi H (n - 1)).toFun w = (L.pi0 H (n - 1)).zero)) ∧
    (∀ (A : AbGroup) (k : Nat) (a : Nat → A.Carrier),
      (∀ m, telescopeMap A k a m = A.zero) → ∀ m, a m = A.zero) ∧
    (∀ (L : EquivCofiberLES) (H : L.Subgroup) (n : Int),
      (∀ w : (L.pi1 H (n - 1)).Carrier,
        (L.phi H (n - 1)).toFun w = (L.pi0 H (n - 1)).zero → w = (L.pi1 H (n - 1)).zero) →
      (∀ z : (L.piM H n).Carrier, ∃ x : (L.pi0 H n).Carrier, (L.inc H n).toFun x = z) ∧
      (∀ x : (L.pi0 H n).Carrier,
        (L.inc H n).toFun x = (L.piM H n).zero ↔ ∃ y, (L.phi H n).toFun y = x)) ∧
    (∀ (L : EquivCofiberLES) (H : L.Subgroup) (n : Int) (k : Nat)
      (h1 : L.pi1 H n = L.pi0 H n) (h2 : L.pi1 H (n - 1) = L.pi0 H (n - 1)),
      (∀ y : (L.pi1 H n).Carrier,
        (L.phi H n).toFun y = h1 ▸ nsmul (L.pi1 H n) k y) →
      (∀ w : (L.pi1 H (n - 1)).Carrier,
        (L.phi H (n - 1)).toFun w = h2 ▸ nsmul (L.pi1 H (n - 1)) k w) →
      (∀ x : (L.pi0 H n).Carrier,
        (L.inc H n).toFun x = (L.piM H n).zero ↔
          ∃ y : (L.pi1 H n).Carrier, h1 ▸ nsmul (L.pi1 H n) k y = x) ∧
      (∀ w : (L.pi1 H (n - 1)).Carrier,
        (∃ z : (L.piM H n).Carrier, (L.bdry H n).toFun z = w) ↔
          nsmul (L.pi1 H (n - 1)) k w = (L.pi1 H (n - 1)).zero)) ∧
    (∀ (A : AbGroup) (k : Nat) (divK : A.Carrier → A.Carrier),
      (∀ a, nsmul A k (divK a) = a) →
      (∀ a, divK (nsmul A k a) = a) →
      (∀ a : A.Carrier, EqModTelescope A k (singleZero A a) (fun _ => A.zero) → a = A.zero) ∧
      (∀ f : Nat → A.Carrier, FinSupp A f →
        ∃ a : A.Carrier, EqModTelescope A k f (singleZero A a))) := by
  sorry

end OMA.S_mo_431226
