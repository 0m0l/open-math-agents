import Mathlib.Logic.Basic

namespace OMA.S_mo_269731

/-!
# Torsion-Free Sheaf Cohomology over Discrete Valuation Rings (MO 269731)

We formalize the cohomological theory of flat and proper schemes over a discrete valuation ring
`(R, pi)` with residue field `k = R / (pi)` and fraction field `K = Frac(R)`, answering
MathOverflow 269731 in full:

1. **Part 1 (General DVR Modules & Flat Cochain Complexes / Cech Cohomology)**:
   - Over any DVR `(R, pi)`, an `R`-module `M` has injective localization map `M -> M tensor_R K`
     if and only if `M` is torsion-free, if and only if `M[pi] = 0`.
   - For any cochain complex `C^bullet` of torsion-free (flat) `R`-modules (such as the Cech
     complex of a flat `R`-scheme `X -> Spec(R)`), `H^0(C)` is always torsion-free, and for every
     `i >= 0` the multiplication-by-`pi` short exact sequence induces the Universal Coefficient /
     Base Change exact sequence
       `H^i(C) --(*pi)--> H^i(C) --(sp_i)--> H^i(C / pi C) --(delta_i)--> H^(i+1)(C) --(*pi)--> H^(i+1)(C)`.
     In particular, `H^(i+1)(C)` is torsion-free (equivalently `H^(i+1)(C) -> H^(i+1)(C) tensor_R K`
     is injective) if and only if the specialization map `sp_i : H^i(C) -> H^i(C / pi C)` is
     surjective.

2. **Part 2 (Smith Normal Form & Cohomology Jump / Semicontinuity for Perfect Complexes)**:
   - Every `m x n` matrix over a DVR `(R, pi)` admits a Smith Normal Form `U * M * V = diag(c_j)`
     with invertible `U in GL_m(R)`, `V in GL_n(R)` and diagonal entries `0` or `pi^(e_j)`.
   - For any bounded finite-rank free cochain complex `P^bullet` over `(R, pi)` (representing
     `RGamma(X, O_X)` of a proper flat `R`-scheme), the generic-fiber cohomology dimensions
     `h_eta(i) = dim_K H^i(P tensor_R K)` and special-fiber cohomology dimensions
     `h_s(i) = dim_k H^i(P tensor_R k)` exist uniquely and satisfy the exact jump formula
       `h_s(i) = h_eta(i) + t(i) + t(i + 1)` (with `t(0) = 0`),
     where `t(i) = 0` iff `H^i(P)` is torsion-free.
   - Consequences: upper semicontinuity `h_s(i) >= h_eta(i)`, invariance of the Euler
     characteristic `chi_s = chi_eta`, exact characterization (`H^i(P)` torsion-free for all `i > 0`
     iff `h_s(i) = h_eta(i)` for all `i`), and sufficient conditions (vanishing `h_s(i) = 0` for
     all `i > 0` implies `H^i(P)` is torsion-free for all `i > 0`; `h_s(0) = h_eta(0)` implies
     `H^1(P)` is torsion-free).

3. **Part 3 (Negative Answer in General & Concrete Counterexamples over Z_(2))**:
   - The `2`-adic localization `Z_(2)` is a concrete DVR with uniformizer `2`.
   - Enriques-lift obstruction: over any DVR `R`, any bounded finite-rank free complex with
     generic fiber cohomology `(1, 0, 0)` and special fiber cohomology `(1, 1, 1)` (as occurs
     when lifting a singular or supersingular Enriques surface from characteristic `2` to mixed
     characteristic) necessarily has `H^1` torsion-free and `H^2` non-torsion-free (so
     `H^2 -> H^2 tensor_R K` is not injective).
   - Explicit concrete realizations over `Z_(2)` of both the Enriques-lift jump `(1,0,0) -> (1,1,1)`
     (non-injective `H^2 -> H^2 tensor Q`) and the multiple-fiber jump `(1,1) -> (2,2)`
     (non-injective `H^1 -> H^1 tensor Q`).
-/

/-- Commutative field axioms on a carrier `L`. -/
structure FieldData (L : Type) where
  zero : L
  one : L
  add : L → L → L
  neg : L → L
  mul : L → L → L
  inv : L → L
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Power of an element in a multiplicative structure. -/
def mulPow {R : Type} (one : R) (mul : R → R → R) (x : R) : Nat → R
  | 0 => one
  | n + 1 => mul (mulPow one mul x n) x

/-- Discrete valuation ring `(R, pi)` with uniformizer `pi`. -/
structure DVRData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  no_zero_div : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  pi : R
  pi_ne_zero : pi ≠ zero
  pi_not_unit : ¬ ∃ u, mul pi u = one
  val_decomp : ∀ x, x ≠ zero →
    ∃ (v : Nat) (u u' : R), mul u u' = one ∧ x = mul u (mulPow one mul pi v)

/-- Powers of the uniformizer `pi^n`. -/
def dvrPiPow {R : Type} (D : DVRData R) (n : Nat) : R :=
  mulPow D.one D.mul D.pi n

/-- Subtraction in a DVR. -/
def dvrSub {R : Type} (D : DVRData R) (a b : R) : R :=
  D.add a (D.neg b)

/-- Divisibility by `pi` in a DVR. -/
def dvrDivPi {R : Type} (D : DVRData R) (x : R) : Prop :=
  ∃ t : R, x = D.mul D.pi t

/-- Equivalence relation for the residue field `k = R / (pi)`. -/
def resRel {R : Type} (D : DVRData R) (a b : R) : Prop :=
  dvrDivPi D (dvrSub D a b)

/-- Residue field carrier `R / (pi)`. -/
def ResCarrier {R : Type} (D : DVRData R) : Type :=
  Quot (resRel D)

/-- Equivalence relation for the fraction field `K = Frac(R) = R[1/pi]` as pairs `(r, n)` representing `r / pi^n`. -/
def fracRel {R : Type} (D : DVRData R) (p q : R × Nat) : Prop :=
  D.mul p.1 (dvrPiPow D q.2) = D.mul q.1 (dvrPiPow D p.2)

/-- Fraction field carrier `Frac(R)`. -/
def FracCarrier {R : Type} (D : DVRData R) : Type :=
  Quot (fracRel D)

/-- An `R`-module over a DVR `D`. -/
structure DVRMod {R : Type} (D : DVRData R) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul D.one x = x
  mul_smul : ∀ r s x, smul (D.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (D.add r s) x = add (smul r x) (smul s x)

/-- An `R`-module is torsion-free if `r * x = 0` with `r != 0` implies `x = 0`. -/
def IsTorsionFree {R M : Type} (D : DVRData R) (modM : DVRMod D M) : Prop :=
  ∀ (r : R) (x : M), r ≠ D.zero → modM.smul r x = modM.zero → x = modM.zero

/-- An `R`-module has no `pi`-torsion if `pi * x = 0` implies `x = 0`. -/
def HasNoPiTorsion {R M : Type} (D : DVRData R) (modM : DVRMod D M) : Prop :=
  ∀ x : M, modM.smul D.pi x = modM.zero → x = modM.zero

/-- Equivalence relation for the localization `M tensor_R K = M[1/pi]`. -/
def locModRel {R M : Type} (D : DVRData R) (modM : DVRMod D M) (p q : M × Nat) : Prop :=
  ∃ k : Nat, modM.smul (dvrPiPow D (k + q.2)) p.1 = modM.smul (dvrPiPow D (k + p.2)) q.1

/-- The localization `M tensor_R K` for `K = Frac(R)`. -/
def LocMod {R M : Type} (D : DVRData R) (modM : DVRMod D M) : Type :=
  Quot (locModRel D modM)

/-- The canonical localization map `M -> M tensor_R K`, `m |-> m / 1`. -/
def locMap {R M : Type} (D : DVRData R) (modM : DVRMod D M) (x : M) : LocMod D modM :=
  Quot.mk (locModRel D modM) (x, 0)

/-- A cochain complex of flat (torsion-free) `R`-modules indexed by `Nat`. -/
structure FlatDVRComplex {R : Type} (D : DVRData R) where
  obj : Nat → Type
  mod : ∀ i, DVRMod D (obj i)
  tf : ∀ i, IsTorsionFree D (mod i)
  d : ∀ i, obj i → obj (i + 1)
  d_add : ∀ i x y, d i ((mod i).add x y) = (mod (i + 1)).add (d i x) (d i y)
  d_smul : ∀ i r x, d i ((mod i).smul r x) = (mod (i + 1)).smul r (d i x)
  d_sq : ∀ i x, d (i + 1) (d i x) = (mod (i + 2)).zero

/-- A cocycle in degree `i` of a flat DVR cochain complex. -/
def IsCocycle {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat) (x : C.obj i) : Prop :=
  C.d i x = (C.mod (i + 1)).zero

/-- A coboundary in degree `i` of a flat DVR cochain complex (`0` in degree `0`). -/
def IsCoboundary {R : Type} {D : DVRData R} (C : FlatDVRComplex D) :
    (i : Nat) → C.obj i → Prop
  | 0, x => x = (C.mod 0).zero
  | i + 1, x => ∃ y : C.obj i, C.d i y = x

/-- Cohomologous relation on cocycles in degree `i`. -/
def cohomRel {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat)
    (x y : { z : C.obj i // IsCocycle C i z }) : Prop :=
  IsCoboundary C i ((C.mod i).add x.1 ((C.mod i).neg y.1))

/-- Degree-`i` cohomology `H^i(C)` as a quotient of cocycles by coboundaries. -/
def ComplexCohom {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat) : Type :=
  Quot (cohomRel C i)

/-- Canonical `R`-module structure on `H^i(C) = ker(d^i) / im(d^(i-1))`. -/
def cohomMod {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat) :
    DVRMod D (ComplexCohom C i) :=
  let mod_add_zero : ∀ {M : Type} (modM : DVRMod D M) (x : M), modM.add x modM.zero = x :=
    fun modM x => by rw [modM.add_comm, modM.zero_add]
  let mod_neg_eq : ∀ {M : Type} (modM : DVRMod D M) {x y : M},
      modM.add x y = modM.zero → y = modM.neg x := fun {M} modM {x y} h => by
    have h1 := congrArg (modM.add (modM.neg x)) h
    rw [← modM.add_assoc, modM.add_comm (modM.neg x) x, modM.add_neg_cancel, modM.zero_add,
        mod_add_zero] at h1
    exact h1
  let mod_neg_add : ∀ {M : Type} (modM : DVRMod D M) (x y : M),
      modM.neg (modM.add x y) = modM.add (modM.neg x) (modM.neg y) := fun {M} modM x y => by
    symm; apply mod_neg_eq
    rw [modM.add_assoc, ← modM.add_assoc y, modM.add_comm y (modM.neg x),
        modM.add_assoc (modM.neg x), modM.add_neg_cancel, mod_add_zero, modM.add_neg_cancel]
  let mod_smul_zero : ∀ {M : Type} (modM : DVRMod D M) (r : R),
      modM.smul r modM.zero = modM.zero := fun {M} modM r => by
    have h1 := modM.smul_add r modM.zero modM.zero
    rw [modM.zero_add] at h1
    have h2 := congrArg (fun t => modM.add t (modM.neg (modM.smul r modM.zero))) h1
    rw [modM.add_neg_cancel, modM.add_assoc, modM.add_neg_cancel, mod_add_zero] at h2
    exact h2.symm
  let mod_smul_neg : ∀ {M : Type} (modM : DVRMod D M) (r : R) (x : M),
      modM.smul r (modM.neg x) = modM.neg (modM.smul r x) := fun {M} modM r x => by
    apply mod_neg_eq; rw [← modM.smul_add, modM.add_neg_cancel, mod_smul_zero]
  let d_zero : ∀ (k : Nat), C.d k (C.mod k).zero = (C.mod (k + 1)).zero := fun k => by
    have h1 := C.d_add k (C.mod k).zero (C.mod k).zero
    rw [(C.mod k).zero_add] at h1
    have h2 := congrArg (fun t => (C.mod (k + 1)).add t ((C.mod (k + 1)).neg (C.d k (C.mod k).zero))) h1
    rw [(C.mod (k + 1)).add_neg_cancel, (C.mod (k + 1)).add_assoc, (C.mod (k + 1)).add_neg_cancel,
        mod_add_zero] at h2
    exact h2.symm
  let d_neg : ∀ (k : Nat) (x : C.obj k), C.d k ((C.mod k).neg x) = (C.mod (k + 1)).neg (C.d k x) :=
    fun k x => by apply mod_neg_eq; rw [← C.d_add, (C.mod k).add_neg_cancel, d_zero]
  let coboundary_zero : ∀ (k : Nat), IsCoboundary C k (C.mod k).zero := fun k => by
    cases k with
    | zero => rfl
    | succ m => exact ⟨(C.mod m).zero, d_zero m⟩
  let coboundary_neg : ∀ {k : Nat} {x : C.obj k}, IsCoboundary C k x → IsCoboundary C k ((C.mod k).neg x) :=
    fun {k x} hx => by
      cases k with
      | zero => rw [hx]; exact (mod_neg_eq (C.mod 0) ((C.mod 0).zero_add (C.mod 0).zero)).symm
      | succ m => rcases hx with ⟨a, rfl⟩; exact ⟨(C.mod m).neg a, d_neg m a⟩
  let coboundary_smul : ∀ {k : Nat} (r : R) {x : C.obj k}, IsCoboundary C k x → IsCoboundary C k ((C.mod k).smul r x) :=
    fun {k} r {x} hx => by
      cases k with
      | zero => rw [hx, mod_smul_zero]; rfl
      | succ m => rcases hx with ⟨a, rfl⟩; exact ⟨(C.mod m).smul r a, C.d_smul m r a⟩
  let zero0 : ComplexCohom C i :=
    Quot.mk (cohomRel C i) ⟨(C.mod i).zero, d_zero i⟩
  let add0 : ComplexCohom C i → ComplexCohom C i → ComplexCohom C i :=
    Quot.lift
      (fun a => Quot.lift
        (fun b => Quot.mk (cohomRel C i) ⟨(C.mod i).add a.1 b.1, by
          unfold IsCocycle; rw [C.d_add, a.2, b.2, (C.mod (i + 1)).zero_add]⟩)
        (fun b1 b2 hb => Quot.sound (by
          unfold cohomRel; dsimp only
          rw [mod_neg_add, (C.mod i).add_assoc, ← (C.mod i).add_assoc b1.1,
              (C.mod i).add_comm b1.1 ((C.mod i).neg a.1), ← (C.mod i).add_assoc a.1,
              ← (C.mod i).add_assoc a.1, (C.mod i).add_neg_cancel, (C.mod i).zero_add]
          exact hb)))
      (fun a1 a2 ha => funext (fun y => by
        induction y using Quot.ind with | _ b =>
        apply Quot.sound; unfold cohomRel; dsimp only
        rw [mod_neg_add, (C.mod i).add_assoc, ← (C.mod i).add_assoc b.1,
            (C.mod i).add_comm b.1 ((C.mod i).neg a2.1), (C.mod i).add_assoc ((C.mod i).neg a2.1),
            (C.mod i).add_neg_cancel, mod_add_zero]
        exact ha))
  let neg0 : ComplexCohom C i → ComplexCohom C i :=
    Quot.lift
      (fun a => Quot.mk (cohomRel C i) ⟨(C.mod i).neg a.1, by
        unfold IsCocycle; rw [d_neg i a.1, a.2]
        exact (mod_neg_eq (C.mod (i + 1)) ((C.mod (i + 1)).zero_add _)).symm⟩)
      (fun a b hab => Quot.sound (by
        unfold cohomRel; dsimp only
        rw [← mod_neg_add]
        exact coboundary_neg hab))
  let smul0 : R → ComplexCohom C i → ComplexCohom C i :=
    fun r => Quot.lift
      (fun a => Quot.mk (cohomRel C i) ⟨(C.mod i).smul r a.1, by
        unfold IsCocycle; rw [C.d_smul, a.2, mod_smul_zero]⟩)
      (fun a b hab => Quot.sound (by
        unfold cohomRel; dsimp only
        rw [← mod_smul_neg, ← (C.mod i).smul_add]
        exact coboundary_smul r hab))
  { zero := zero0
    add := add0
    neg := neg0
    smul := smul0
    add_assoc := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      apply Quot.sound; unfold cohomRel; dsimp only
      rw [(C.mod i).add_assoc a.1 b.1 c.1, (C.mod i).add_neg_cancel]; exact coboundary_zero i
    zero_add := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; unfold cohomRel; dsimp only
      rw [(C.mod i).zero_add, (C.mod i).add_neg_cancel]; exact coboundary_zero i
    add_comm := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      apply Quot.sound; unfold cohomRel; dsimp only
      rw [(C.mod i).add_comm a.1 b.1, (C.mod i).add_neg_cancel]; exact coboundary_zero i
    add_neg_cancel := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; unfold cohomRel; dsimp only
      rw [(C.mod i).add_neg_cancel, (C.mod i).zero_add]
      exact coboundary_neg (coboundary_zero i)
    one_smul := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; unfold cohomRel; dsimp only
      rw [(C.mod i).one_smul, (C.mod i).add_neg_cancel]; exact coboundary_zero i
    mul_smul := fun r s x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; unfold cohomRel; dsimp only
      rw [(C.mod i).mul_smul, (C.mod i).add_neg_cancel]; exact coboundary_zero i
    smul_add := fun r x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      apply Quot.sound; unfold cohomRel; dsimp only
      rw [(C.mod i).smul_add, (C.mod i).add_neg_cancel]; exact coboundary_zero i
    add_smul := fun r s x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; unfold cohomRel; dsimp only
      rw [(C.mod i).add_smul, (C.mod i).add_neg_cancel]; exact coboundary_zero i }

/-- A mod-`pi` cocycle in degree `i`: `d(x) in pi * C^(i+1)`. -/
def IsModPiCocycle {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat) (x : C.obj i) : Prop :=
  ∃ w : C.obj (i + 1), C.d i x = (C.mod (i + 1)).smul D.pi w

/-- A mod-`pi` coboundary in degree `i`: `x = d(y) + pi * z` (or `pi * z` for `i = 0`). -/
def IsModPiCoboundary {R : Type} {D : DVRData R} (C : FlatDVRComplex D) :
    (i : Nat) → C.obj i → Prop
  | 0, x => ∃ z : C.obj 0, x = (C.mod 0).smul D.pi z
  | i + 1, x => ∃ (y : C.obj i) (z : C.obj (i + 1)),
      x = (C.mod (i + 1)).add (C.d i y) ((C.mod (i + 1)).smul D.pi z)

/-- Cohomologous relation on mod-`pi` cocycles in degree `i`. -/
def modPiCohomRel {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat)
    (x y : { z : C.obj i // IsModPiCocycle C i z }) : Prop :=
  IsModPiCoboundary C i ((C.mod i).add x.1 ((C.mod i).neg y.1))

/-- Special-fiber cohomology `H^i(C / pi C)` as a quotient of mod-`pi` cocycles. -/
def ModPiCohom {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat) : Type :=
  Quot (modPiCohomRel C i)

/-- The canonical specialization map `sp_i : H^i(C) -> H^i(C / pi C)`. -/
def specMap {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat) :
    ComplexCohom C i → ModPiCohom C i :=
  let mod_add_zero : ∀ {M : Type} (modM : DVRMod D M) (x : M), modM.add x modM.zero = x :=
    fun modM x => by rw [modM.add_comm, modM.zero_add]
  let mod_smul_zero : ∀ {M : Type} (modM : DVRMod D M) (r : R),
      modM.smul r modM.zero = modM.zero := fun {M} modM r => by
    have h1 := modM.smul_add r modM.zero modM.zero
    rw [modM.zero_add] at h1
    have h2 := congrArg (fun t => modM.add t (modM.neg (modM.smul r modM.zero))) h1
    rw [modM.add_neg_cancel, modM.add_assoc, modM.add_neg_cancel, mod_add_zero] at h2
    exact h2.symm
  Quot.lift
    (fun x => Quot.mk (modPiCohomRel C i) ⟨x.1, ⟨(C.mod (i + 1)).zero, by
      rw [x.2, mod_smul_zero]⟩⟩)
    (by
      intro a b hab
      apply Quot.sound
      cases i with
      | zero => exact ⟨(C.mod 0).zero, by rw [hab, mod_smul_zero]⟩
      | succ k =>
        rcases hab with ⟨y, hy⟩
        exact ⟨y, (C.mod (k + 1)).zero, by rw [← hy, mod_smul_zero, mod_add_zero]⟩)

/-- Finite sum helper over `Fin n` in an additive monoid. -/
def finSumAux {A : Type} (zero : A) (add : A → A → A) :
    (k n : Nat) → k ≤ n → (Fin n → A) → A
  | 0, _, _, _ => zero
  | k + 1, n, h, f => add (finSumAux zero add k n (Nat.le_of_succ_le h) f) (f ⟨k, h⟩)

/-- Finite sum over `Fin n`. -/
def finSum {A : Type} (zero : A) (add : A → A → A) {n : Nat} (f : Fin n → A) : A :=
  finSumAux zero add n n (Nat.le_refl n) f

/-- Matrix-vector multiplication over a DVR. -/
def dvrMatVec {R : Type} (D : DVRData R) {m n : Nat}
    (M : Fin m → Fin n → R) (v : Fin n → R) : Fin m → R :=
  fun i => finSum D.zero D.add (fun j => D.mul (M i j) (v j))

/-- Matrix multiplication over a DVR. -/
def dvrMatMul {R : Type} (D : DVRData R) {m k n : Nat}
    (A : Fin m → Fin k → R) (B : Fin k → Fin n → R) : Fin m → Fin n → R :=
  fun i j => finSum D.zero D.add (fun l => D.mul (A i l) (B l j))

/-- Identity matrix over a DVR. -/
def dvrMatId {R : Type} (D : DVRData R) (n : Nat) : Fin n → Fin n → R :=
  fun i j => if i = j then D.one else D.zero

/-- Invertible matrix over a DVR. -/
def IsDVRInvertible {R : Type} (D : DVRData R) {n : Nat} (U : Fin n → Fin n → R) : Prop :=
  ∃ Uinv : Fin n → Fin n → R,
    dvrMatMul D U Uinv = dvrMatId D n ∧ dvrMatMul D Uinv U = dvrMatId D n

/-- Smith Normal Form (diagonal with powers of `pi` or `0`) for an `m x n` matrix over a DVR. -/
def HasSNF {R : Type} (D : DVRData R) {m n : Nat} (M : Fin m → Fin n → R) : Prop :=
  ∃ (U : Fin m → Fin m → R) (V : Fin n → Fin n → R) (r : Nat) (e : Fin r → Nat),
    IsDVRInvertible D U ∧ IsDVRInvertible D V ∧ r ≤ m ∧ r ≤ n ∧
    ∀ (i : Fin m) (j : Fin n),
      dvrMatMul D (dvrMatMul D U M) V i j =
        if h : i.val = j.val ∧ i.val < r then dvrPiPow D (e ⟨i.val, h.2⟩) else D.zero

/-- Bounded finite-rank free cochain complex over a DVR (representing `RGamma(X, O_X)` of a proper flat `R`-scheme). -/
structure FreeDVRComplex {R : Type} (D : DVRData R) (N : Nat) where
  rank : Nat → Nat
  rank_zero_above : ∀ i, i > N → rank i = 0
  diff : ∀ i, Fin (rank (i + 1)) → Fin (rank i) → R
  diff_sq : ∀ i, dvrMatMul D (diff (i + 1)) (diff i) = fun _ _ => D.zero

/-- The underlying `FlatDVRComplex` of a `FreeDVRComplex`. -/
def freeComplexToFlat {R : Type} (D : DVRData R) {N : Nat} (P : FreeDVRComplex D N) :
    FlatDVRComplex D where
  obj i := Fin (P.rank i) → R
  mod i := {
    zero := fun _ => D.zero
    add := fun x y j => D.add (x j) (y j)
    neg := fun x j => D.neg (x j)
    smul := fun r x j => D.mul r (x j)
    add_assoc := fun x y z => funext (fun j => D.add_assoc (x j) (y j) (z j))
    zero_add := fun x => funext (fun j => D.zero_add (x j))
    add_comm := fun x y => funext (fun j => D.add_comm (x j) (y j))
    add_neg_cancel := fun x => funext (fun j => D.add_neg_cancel (x j))
    one_smul := fun x => funext (fun j => D.one_mul (x j))
    mul_smul := fun r s x => funext (fun j => D.mul_assoc r s (x j))
    smul_add := fun r x y => funext (fun j => D.left_distrib r (x j) (y j))
    add_smul := fun r s x => funext (fun j => by
      rw [D.mul_comm, D.left_distrib, D.mul_comm (x j) r, D.mul_comm (x j) s])
  }
  tf i := fun r x hr hx => funext (fun j => by
    have hj := congrFun hx j
    rcases D.no_zero_div r (x j) hj with h | h
    · exact False.elim (hr h)
    · exact h)
  d i := dvrMatVec D (P.diff i)
  d_add i x y := funext (fun j => by
    dsimp only [dvrMatVec]
    have haux : ∀ (k : Nat) (hk : k ≤ P.rank i),
        finSumAux D.zero D.add k (P.rank i) hk (fun l => D.mul (P.diff i j l) (D.add (x l) (y l))) =
        D.add (finSumAux D.zero D.add k (P.rank i) hk (fun l => D.mul (P.diff i j l) (x l)))
              (finSumAux D.zero D.add k (P.rank i) hk (fun l => D.mul (P.diff i j l) (y l))) := by
      intro k hk
      induction k with
      | zero => exact (D.zero_add D.zero).symm
      | succ k ih =>
        dsimp only [finSumAux]
        rw [ih (Nat.le_of_succ_le hk), D.left_distrib]
        have h4 : ∀ a b c d : R, D.add (D.add a b) (D.add c d) = D.add (D.add a c) (D.add b d) := fun a b c d => by
          rw [D.add_assoc, ← D.add_assoc b c d, D.add_comm b c, D.add_assoc c b d, ← D.add_assoc]
        exact h4 _ _ _ _
    exact haux (P.rank i) (Nat.le_refl _))
  d_smul i r x := funext (fun j => by
    dsimp only [dvrMatVec]
    have haux : ∀ (k : Nat) (hk : k ≤ P.rank i),
        finSumAux D.zero D.add k (P.rank i) hk (fun l => D.mul (P.diff i j l) (D.mul r (x l))) =
        D.mul r (finSumAux D.zero D.add k (P.rank i) hk (fun l => D.mul (P.diff i j l) (x l))) := by
      intro k hk
      induction k with
      | zero =>
        dsimp only [finSumAux]
        have h1 := D.left_distrib r D.zero D.zero
        rw [D.zero_add] at h1
        have h2 := congrArg (fun t => D.add t (D.neg (D.mul r D.zero))) h1
        rw [D.add_neg_cancel, D.add_assoc, D.add_neg_cancel, D.add_comm, D.zero_add] at h2
        exact h2
      | succ k ih =>
        dsimp only [finSumAux]
        rw [ih (Nat.le_of_succ_le hk), D.left_distrib]
        rw [← D.mul_assoc, D.mul_comm (P.diff i j _) r, D.mul_assoc]
    exact haux (P.rank i) (Nat.le_refl _))
  d_sq i x := funext (fun j => by
    dsimp only [dvrMatVec]
    have hmul_zero : ∀ a : R, D.mul a D.zero = D.zero := fun a => by
      have h1 := D.left_distrib a D.zero D.zero
      rw [D.zero_add] at h1
      have h2 := congrArg (fun t => D.add t (D.neg (D.mul a D.zero))) h1
      rw [D.add_neg_cancel, D.add_assoc, D.add_neg_cancel, D.add_comm, D.zero_add] at h2
      exact h2.symm
    have hzero_mul : ∀ a : R, D.mul D.zero a = D.zero := fun a => by
      rw [D.mul_comm]; exact hmul_zero a
    have hdist : ∀ (k : Nat) (hk : k ≤ P.rank i) (c : R) (f : Fin (P.rank i) → R),
        D.mul c (finSumAux D.zero D.add k (P.rank i) hk f) =
        finSumAux D.zero D.add k (P.rank i) hk (fun l => D.mul c (f l)) := by
      intro k hk c f
      induction k with
      | zero => exact hmul_zero c
      | succ k ih => dsimp only [finSumAux]; rw [D.left_distrib, ih]
    have hswap : ∀ (m : Nat) (hm : m ≤ P.rank (i + 1)) (k : Nat) (hk : k ≤ P.rank i)
        (g : Fin (P.rank (i + 1)) → Fin (P.rank i) → R),
        finSumAux D.zero D.add m (P.rank (i + 1)) hm (fun p => finSumAux D.zero D.add k (P.rank i) hk (g p)) =
        finSumAux D.zero D.add k (P.rank i) hk (fun l => finSumAux D.zero D.add m (P.rank (i + 1)) hm (fun p => g p l)) := by
      intro m hm k hk g
      induction m with
      | zero =>
        dsimp only [finSumAux]
        induction k with
        | zero => rfl
        | succ k ihk => dsimp only [finSumAux]; rw [← ihk, D.zero_add]
      | succ m ihm =>
        dsimp only [finSumAux]
        rw [ihm (Nat.le_of_succ_le hm)]
        clear ihm
        induction k with
        | zero => exact D.zero_add D.zero
        | succ k ihk =>
          dsimp only [finSumAux]
          have h4 : ∀ a b c d : R, D.add (D.add a b) (D.add c d) = D.add (D.add a c) (D.add b d) := fun a b c d => by
            rw [D.add_assoc, ← D.add_assoc b c d, D.add_comm b c, D.add_assoc c b d, ← D.add_assoc]
          rw [h4, ihk (Nat.le_of_succ_le hk)]
    have hcongr : ∀ (m : Nat) (hm : m ≤ P.rank (i + 1)) (f1 f2 : Fin (P.rank (i + 1)) → R),
        (∀ p, f1 p = f2 p) → finSumAux D.zero D.add m (P.rank (i + 1)) hm f1 = finSumAux D.zero D.add m (P.rank (i + 1)) hm f2 := by
      intro m hm f1 f2 hf
      induction m with
      | zero => rfl
      | succ m ih => dsimp only [finSumAux]; rw [ih, hf]
    have hcongr2 : ∀ (k : Nat) (hk : k ≤ P.rank i) (f1 f2 : Fin (P.rank i) → R),
        (∀ l, f1 l = f2 l) → finSumAux D.zero D.add k (P.rank i) hk f1 = finSumAux D.zero D.add k (P.rank i) hk f2 := by
      intro k hk f1 f2 hf
      induction k with
      | zero => rfl
      | succ k ih => dsimp only [finSumAux]; rw [ih, hf]
    have hstep1 : finSum D.zero D.add (fun p => D.mul (P.diff (i + 1) j p) (finSum D.zero D.add (fun l => D.mul (P.diff i p l) (x l)))) =
        finSum D.zero D.add (fun l => finSum D.zero D.add (fun p => D.mul (D.mul (P.diff (i + 1) j p) (P.diff i p l)) (x l))) := by
      dsimp only [finSum]
      exact Eq.trans
        (hcongr _ _ _ _ (fun p => by
          rw [hdist _ _ (P.diff (i + 1) j p)]
          exact hcongr2 _ _ _ _ (fun l => (D.mul_assoc _ _ _).symm)))
        (hswap _ _ _ _ _)
    rw [hstep1]
    have hzero_sum : ∀ (k : Nat) (hk : k ≤ P.rank i) (f : Fin (P.rank i) → R),
        (∀ l, f l = D.zero) → finSumAux D.zero D.add k (P.rank i) hk f = D.zero := by
      intro k hk f hf
      induction k with
      | zero => rfl
      | succ k ih => dsimp only [finSumAux]; rw [ih, hf, D.zero_add]
    apply hzero_sum
    intro l
    have hmul_sum : ∀ (m : Nat) (hm : m ≤ P.rank (i + 1)) (f : Fin (P.rank (i + 1)) → R) (c : R),
        finSumAux D.zero D.add m (P.rank (i + 1)) hm (fun p => D.mul (f p) c) =
        D.mul (finSumAux D.zero D.add m (P.rank (i + 1)) hm f) c := by
      intro m hm f c
      induction m with
      | zero => exact (hzero_mul c).symm
      | succ m ih =>
        dsimp only [finSumAux]
        rw [ih, D.mul_comm (D.add _ _) c, D.left_distrib, D.mul_comm c, D.mul_comm c]
    unfold finSum
    rw [hmul_sum]
    have hsq := congrFun (congrFun (P.diff_sq i) j) l
    dsimp only [dvrMatMul, finSum] at hsq
    rw [hsq, hzero_mul]
    )

/-- Matrix-vector multiplication over a field `F`. -/
def fieldMatVec {L : Type} (F : FieldData L) {m n : Nat}
    (M : Fin m → Fin n → L) (v : Fin n → L) : Fin m → L :=
  fun i => finSum F.zero F.add (fun j => F.mul (M i j) (v j))

/-- Vector-space dimension of `ker(B) / im(A)` over a field `F`, defined via a basis of cocycles mod coboundaries. -/
def HasQuotDim {L : Type} (F : FieldData L) {nPrev n nNext : Nat}
    (A : Fin n → Fin nPrev → L) (B : Fin nNext → Fin n → L) (d : Nat) : Prop :=
  ∃ v : Fin d → Fin n → L,
    (∀ j, fieldMatVec F B (v j) = fun _ => F.zero) ∧
    (∀ c : Fin d → L,
      (∃ u : Fin nPrev → L,
        (fun idx => finSum F.zero F.add (fun j => F.mul (c j) (v j idx))) = fieldMatVec F A u) →
      ∀ j, c j = F.zero) ∧
    (∀ x : Fin n → L, fieldMatVec F B x = (fun _ => F.zero) →
      ∃ (c : Fin d → L) (u : Fin nPrev → L),
        x = fun idx => F.add (finSum F.zero F.add (fun j => F.mul (c j) (v j idx))) (fieldMatVec F A u idx))

/-- Base-change of a DVR matrix along a ring map `f : R -> L`. -/
def mapMat {R L : Type} (f : R → L) {m n : Nat} (M : Fin m → Fin n → R) : Fin m → Fin n → L :=
  fun i j => f (M i j)

/-- A field `F` with a ring homomorphism `f : R -> L` realizing `K = Frac(R)`. -/
def IsFracHom {R L : Type} (D : DVRData R) (F : FieldData L) (f : R → L) : Prop :=
  f D.zero = F.zero ∧ f D.one = F.one ∧
  (∀ a b, f (D.add a b) = F.add (f a) (f b)) ∧
  (∀ a b, f (D.mul a b) = F.mul (f a) (f b)) ∧
  (∀ a, f a = F.zero ↔ a = D.zero)

/-- A field `F` with a ring homomorphism `f : R -> L` whose kernel is `(pi)`. -/
def IsResHom {R L : Type} (D : DVRData R) (F : FieldData L) (f : R → L) : Prop :=
  f D.zero = F.zero ∧ f D.one = F.one ∧
  (∀ a b, f (D.add a b) = F.add (f a) (f b)) ∧
  (∀ a b, f (D.mul a b) = F.mul (f a) (f b)) ∧
  (∀ a, f a = F.zero ↔ dvrDivPi D a)

/-- Degree-`i` cohomology dimension of `P tensor_R L` along a map `f : R -> L`. -/
def HasCohomDimAlong {R L : Type} (D : DVRData R) (F : FieldData L) (f : R → L)
    {N : Nat} (P : FreeDVRComplex D N) (i d : Nat) : Prop :=
  match i with
  | 0 => HasQuotDim F (fun (_ : Fin (P.rank 0)) (j : Fin 0) => Fin.elim0 j) (mapMat f (P.diff 0)) d
  | k + 1 => HasQuotDim F (mapMat f (P.diff k)) (mapMat f (P.diff (k + 1))) d

/-- Alternating Euler characteristic sum `sum_{i=0}^N (-1)^i h(i)` in `Int`. -/
def eulerChar (h : Nat → Nat) : Nat → Int
  | 0 => Int.ofNat (h 0)
  | n + 1 =>
    if (n + 1) % 2 = 0 then eulerChar h n + Int.ofNat (h (n + 1))
    else eulerChar h n - Int.ofNat (h (n + 1))

/-- Concrete 2-adic localization `Z_(2)`: pairs `(num, den)` of integers with `den` odd. -/
structure ZLoc2Raw where
  num : Int
  den : Nat
  den_odd : den % 2 = 1

/-- Equivalence relation on `ZLoc2Raw`: `a/b = c/d` iff `a*d = c*b`. -/
def zloc2Rel (p q : ZLoc2Raw) : Prop :=
  p.num * Int.ofNat q.den = q.num * Int.ofNat p.den

/-- The 2-adic discrete valuation ring `Z_(2)`. -/
def ZLoc2 : Type :=
  Quot zloc2Rel

/-- Main Theorem for MO 269731:
    Complete resolution of torsion-freeness of sheaf cohomology over discrete valuation rings. -/
theorem main :
    -- Part 1a: Over any DVR, M -> M tensor_R K is injective iff M is torsion-free iff M[pi] = 0.
    (∀ {R M : Type} (D : DVRData R) (modM : DVRMod D M),
      ((∀ x y : M, locMap D modM x = locMap D modM y → x = y) ↔ IsTorsionFree D modM) ∧
      (IsTorsionFree D modM ↔ HasNoPiTorsion D modM)) ∧
    -- Part 1b: For any flat DVR cochain complex (e.g. Cech complex of a flat R-scheme):
    --   - H^0(C) is always torsion-free;
    --   - For every i >= 0, H^(i+1)(C) is torsion-free (equivalently H^(i+1)(C) -> H^(i+1)(C) tensor_R K
    --     is injective) iff the specialization map sp_i : H^i(C) -> H^i(C / pi C) is surjective.
    (∀ {R : Type} (D : DVRData R) (C : FlatDVRComplex D),
      IsTorsionFree D (cohomMod C 0) ∧
      (∀ i : Nat,
        IsTorsionFree D (cohomMod C (i + 1)) ↔
        ∀ z : ModPiCohom C i, ∃ x : ComplexCohom C i, specMap C i x = z)) ∧
    -- Part 2a: Existence of residue field k = R/(pi) and fraction field K = Frac(R),
    --   and Smith Normal Form for every m x n matrix over any DVR.
    (∀ {R : Type} (D : DVRData R),
      (∃ (Fk : FieldData (ResCarrier D)), IsResHom D Fk (Quot.mk (resRel D))) ∧
      (∃ (FK : FieldData (FracCarrier D)), IsFracHom D FK (fun r => Quot.mk (fracRel D) (r, 0))) ∧
      (∀ (m n : Nat) (M : Fin m → Fin n → R), HasSNF D M)) ∧
    -- Part 2b: Exact Cohomology Jump Formula, Upper Semicontinuity, Euler Characteristic Invariance,
    --   and Necessary & Sufficient / Vanishing Criteria for bounded finite-rank free complexes.
    (∀ {R Lk LK : Type} (D : DVRData R)
        (Fk : FieldData Lk) (fk : R → Lk) (_ : IsResHom D Fk fk)
        (FK : FieldData LK) (fK : R → LK) (_ : IsFracHom D FK fK)
        (N : Nat) (P : FreeDVRComplex D N),
      ∃ (hEta hS t : Nat → Nat),
        (∀ i, HasCohomDimAlong D FK fK P i (hEta i)) ∧
        (∀ i, HasCohomDimAlong D Fk fk P i (hS i)) ∧
        (∀ i d1 d2, HasCohomDimAlong D FK fK P i d1 → HasCohomDimAlong D FK fK P i d2 → d1 = d2) ∧
        (∀ i d1 d2, HasCohomDimAlong D Fk fk P i d1 → HasCohomDimAlong D Fk fk P i d2 → d1 = d2) ∧
        t 0 = 0 ∧
        (∀ i, i > N → t i = 0) ∧
        (∀ i, hS i = hEta i + t i + t (i + 1)) ∧
        (∀ i, hEta i ≤ hS i) ∧
        eulerChar hS N = eulerChar hEta N ∧
        (∀ i, IsTorsionFree D (cohomMod (freeComplexToFlat D P) i) ↔ t i = 0) ∧
        ((∀ i, i > 0 → IsTorsionFree D (cohomMod (freeComplexToFlat D P) i)) ↔ (∀ i, hS i = hEta i)) ∧
        ((∀ i, i > 0 → hS i = 0) → ∀ i, i > 0 → IsTorsionFree D (cohomMod (freeComplexToFlat D P) i)) ∧
        (hS 0 = hEta 0 → IsTorsionFree D (cohomMod (freeComplexToFlat D P) 1))) ∧
    -- Part 3a: Concrete DVR Z_(2) exists.
    (∃ D2 : DVRData ZLoc2,
      D2.pi = Quot.mk zloc2Rel ⟨2, 1, rfl⟩) ∧
    -- Part 3b: Enriques-lift obstruction over ANY DVR: generic (1,0,0) and special (1,1,1)
    --   forces H^1 torsion-free and H^2 -> H^2 tensor_R K NOT injective.
    (∀ {R Lk LK : Type} (D : DVRData R)
        (Fk : FieldData Lk) (fk : R → Lk) (_ : IsResHom D Fk fk)
        (FK : FieldData LK) (fK : R → LK) (_ : IsFracHom D FK fK)
        (P : FreeDVRComplex D 2),
      HasCohomDimAlong D FK fK P 0 1 →
      HasCohomDimAlong D FK fK P 1 0 →
      HasCohomDimAlong D FK fK P 2 0 →
      HasCohomDimAlong D Fk fk P 0 1 →
      HasCohomDimAlong D Fk fk P 1 1 →
      HasCohomDimAlong D Fk fk P 2 1 →
      IsTorsionFree D (cohomMod (freeComplexToFlat D P) 1) ∧
      ¬ (∀ x y, locMap D (cohomMod (freeComplexToFlat D P) 2) x =
                locMap D (cohomMod (freeComplexToFlat D P) 2) y → x = y)) ∧
    -- Part 3c: Concrete counterexamples over Z_(2) realizing both the Enriques-lift jump
    --   (1,0,0) -> (1,1,1) with non-injective H^2 -> H^2 tensor Q and the multiple-fiber jump
    --   (1,1) -> (2,2) with non-injective H^1 -> H^1 tensor Q.
    (∀ (D2 : DVRData ZLoc2)
        {Lk LK : Type}
        (Fk : FieldData Lk) (fk : ZLoc2 → Lk) (_ : IsResHom D2 Fk fk)
        (FK : FieldData LK) (fK : ZLoc2 → LK) (_ : IsFracHom D2 FK fK),
      (∃ P : FreeDVRComplex D2 2,
        HasCohomDimAlong D2 FK fK P 0 1 ∧ HasCohomDimAlong D2 FK fK P 1 0 ∧ HasCohomDimAlong D2 FK fK P 2 0 ∧
        HasCohomDimAlong D2 Fk fk P 0 1 ∧ HasCohomDimAlong D2 Fk fk P 1 1 ∧ HasCohomDimAlong D2 Fk fk P 2 1 ∧
        ¬ (∀ x y, locMap D2 (cohomMod (freeComplexToFlat D2 P) 2) x =
                  locMap D2 (cohomMod (freeComplexToFlat D2 P) 2) y → x = y)) ∧
      (∃ P : FreeDVRComplex D2 1,
        HasCohomDimAlong D2 FK fK P 0 1 ∧ HasCohomDimAlong D2 FK fK P 1 1 ∧
        HasCohomDimAlong D2 Fk fk P 0 2 ∧ HasCohomDimAlong D2 Fk fk P 1 2 ∧
        ¬ (∀ x y, locMap D2 (cohomMod (freeComplexToFlat D2 P) 1) x =
                  locMap D2 (cohomMod (freeComplexToFlat D2 P) 1) y → x = y))) := by
  sorry

end OMA.S_mo_269731
