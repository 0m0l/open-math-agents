import Mathlib

/-!
# K-theory Soergel bimodules: Frobenius extension and Erweiterungssatz algebra (arXiv:2208.01665)

Source: https://arxiv.org/abs/2208.01665
Main references: `Inhalt/flagvariety.tex`, Section "The rank two case" (lines 65-75)
and Theorem `thm:erweiterungssatzconvolutionktheory`, Steps 1 and 2 (lines 129-215).

Conventions mapped to Mathlib:
- `R = AddMonoidAlgebra Λ (Fin r → ℤ)` models the torus representation ring
  `R(T) = Λ[X(T)]` over an arbitrary commutative ring `Λ` (matching the paper's
  `Λ` any ring of coefficients).
- `RBimod R` packages an `(R, R)`-bimodule (an `AddCommGroup` with commuting left and
  right `R`-actions given by `RingHom`s into `AddMonoid.End`), with `RBimodHom` for
  bimodule homomorphisms and `LBimodHom` for `(R_s, R)`-bimodule homomorphisms.
- `regBimod R` is `R` with regular left/right multiplication, and `twistedBimod R w`
  is `R_w` with `r · m = r * m` and `m · r = m * w(r)` for an additive automorphism
  `w : (Fin r → ℤ) ≃+ (Fin r → ℤ)`.
- `FrobeniusData R` packages a subring `R_s : Subring R`, an `R_s`-linear trace map
  `trace : R →+ R_s`, and finite dual bases `a b : Fin m → R` satisfying
  `∑ i, a i * trace (b i * x) = x` and `∑ i, trace (x * a i) * b i = x` for all `x : R`.
- Note on `Δ_s` in the rank-two section (`A_1`, `R = Λ[x, x⁻¹]` with `x = e^{α/2}`,
  `s(x) = x⁻¹`): `Δ_s(x^k) = (x^{k+1} - x^{-k-1}) / (x - x⁻¹)` is defined directly as
  a finite Laurent sum (so it exists over any commutative ring `Λ`, without dividing
  by `x - x⁻¹`). Its Frobenius dual basis over `R^s` is `a = [1, x⁻¹]`, `b = [1, -x⁻¹]`.

What is formalized:
1. Step 2 of `thm:erweiterungssatzconvolutionktheory`:
   (a) For any nonzero commutative ring `Λ`, any `r : ℕ`, and any non-identity
       `w : (Fin r → ℤ) ≃+ (Fin r → ℤ)`, every bimodule map `regBimod R → twistedBimod R w`
       is zero (even when `Λ` has zero divisors).
   (b) For any short exact sequence `0 → N_e → N → Q → 0` of `R`-bimodules where `Q`
       admits a finite filtration of sub-bimodules with successive quotients isomorphic
       to `twistedBimod R w_i` (`w_i ≠ 1`), postcomposition induces a bijection
       `RBimodHom (regBimod R) N_e ≃ RBimodHom (regBimod R) N`.
2. Step 1 of `thm:erweiterungssatzconvolutionktheory`:
   For any commutative ring `R`, any `FrobeniusData R`, and any `R`-bimodules `M, N`,
   there are explicit bijections
   `RBimodHom (indBimod F M) N ≃ LBimodHom F.Rs M N ≃ RBimodHom M (indBimod F N)`,
   where `indBimod F M` is `R ⊗[F.Rs] M` with left `R`-action on the first factor and
   right `R`-action on the second factor.
3. Rank-two (`A_1`) witness: for any commutative ring `Λ`, `R = AddMonoidAlgebra Λ ℤ`
   with involution `s(k) = -k` and Demazure trace `Δ_s` forms a `FrobeniusData R` with
   dual basis `a = [1, x⁻¹]`, `b = [1, -x⁻¹]`, and satisfies
   `RBimodHom (regBimod R) (twistedBimod R (Equiv.neg ℤ)) = 0` when `Nontrivial Λ`.

Not formalized here: equivariant `K`-theory / `G`-theory of Bott-Samelson varieties,
the geometric induction equivalence, or the compatibility of `act` with convolution.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2208_01665

open scoped TensorProduct

/-- An `(R, R)`-bimodule over a commutative ring `R`. -/
structure RBimod (R : Type) [CommRing R] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  lsmul : R →+* AddMonoid.End carrier
  rsmul : R →+* AddMonoid.End carrier
  lr_comm : ∀ a b m, lsmul a (rsmul b m) = rsmul b (lsmul a m)

instance instAddCommGroupRBimod {R : Type} [CommRing R] (M : RBimod R) :
    AddCommGroup M.carrier := M.addCommGroup

/-- A homomorphism of `(R, R)`-bimodules. -/
structure RBimodHom {R : Type} [CommRing R] (M N : RBimod R) extends M.carrier →+ N.carrier where
  map_lsmul' : ∀ r m, toFun (M.lsmul r m) = N.lsmul r (toFun m)
  map_rsmul' : ∀ r m, toFun (M.rsmul r m) = N.rsmul r (toFun m)

/-- A sub-bimodule of an `(R, R)`-bimodule. -/
structure RSubbimod {R : Type} [CommRing R] (M : RBimod R) extends AddSubgroup M.carrier where
  lsmul_mem' : ∀ r m, m ∈ carrier → M.lsmul r m ∈ carrier
  rsmul_mem' : ∀ r m, m ∈ carrier → M.rsmul r m ∈ carrier

/-- The quotient of an `(R, R)`-bimodule by a sub-bimodule. -/
def RSubbimod.quot {R : Type} [CommRing R] {M : RBimod R} (S : RSubbimod M) : RBimod R where
  carrier := M.carrier ⧸ S.toAddSubgroup
  lsmul :=
    { toFun := fun r =>
        QuotientAddGroup.lift S.toAddSubgroup
          ((QuotientAddGroup.mk' S.toAddSubgroup).comp (M.lsmul r))
          (by
            intro m hm
            change QuotientAddGroup.mk (M.lsmul r m) = 0
            rw [QuotientAddGroup.eq_zero_iff]
            exact S.lsmul_mem' r m hm)
      map_one' := by
        apply AddMonoidHom.ext; intro q
        induction q using QuotientAddGroup.induction_on with
        | H m =>
          change QuotientAddGroup.mk (M.lsmul 1 m) = QuotientAddGroup.mk m
          rw [map_one]; rfl
      map_mul' := fun a b => by
        apply AddMonoidHom.ext; intro q
        induction q using QuotientAddGroup.induction_on with
        | H m =>
          change QuotientAddGroup.mk (M.lsmul (a * b) m) =
            QuotientAddGroup.mk (M.lsmul a (M.lsmul b m))
          rw [map_mul]; rfl
      map_zero' := by
        apply AddMonoidHom.ext; intro q
        induction q using QuotientAddGroup.induction_on with
        | H m =>
          change QuotientAddGroup.mk (M.lsmul 0 m) = 0
          rw [map_zero]; rfl
      map_add' := fun a b => by
        apply AddMonoidHom.ext; intro q
        induction q using QuotientAddGroup.induction_on with
        | H m =>
          change QuotientAddGroup.mk (M.lsmul (a + b) m) =
            QuotientAddGroup.mk (M.lsmul a m) + QuotientAddGroup.mk (M.lsmul b m)
          rw [map_add, ← QuotientAddGroup.mk_add]; rfl }
  rsmul :=
    { toFun := fun r =>
        QuotientAddGroup.lift S.toAddSubgroup
          ((QuotientAddGroup.mk' S.toAddSubgroup).comp (M.rsmul r))
          (by
            intro m hm
            change QuotientAddGroup.mk (M.rsmul r m) = 0
            rw [QuotientAddGroup.eq_zero_iff]
            exact S.rsmul_mem' r m hm)
      map_one' := by
        apply AddMonoidHom.ext; intro q
        induction q using QuotientAddGroup.induction_on with
        | H m =>
          change QuotientAddGroup.mk (M.rsmul 1 m) = QuotientAddGroup.mk m
          rw [map_one]; rfl
      map_mul' := fun a b => by
        apply AddMonoidHom.ext; intro q
        induction q using QuotientAddGroup.induction_on with
        | H m =>
          change QuotientAddGroup.mk (M.rsmul (a * b) m) =
            QuotientAddGroup.mk (M.rsmul a (M.rsmul b m))
          rw [map_mul]; rfl
      map_zero' := by
        apply AddMonoidHom.ext; intro q
        induction q using QuotientAddGroup.induction_on with
        | H m =>
          change QuotientAddGroup.mk (M.rsmul 0 m) = 0
          rw [map_zero]; rfl
      map_add' := fun a b => by
        apply AddMonoidHom.ext; intro q
        induction q using QuotientAddGroup.induction_on with
        | H m =>
          change QuotientAddGroup.mk (M.rsmul (a + b) m) =
            QuotientAddGroup.mk (M.rsmul a m) + QuotientAddGroup.mk (M.rsmul b m)
          rw [map_add, ← QuotientAddGroup.mk_add]; rfl }
  lr_comm := fun a b q => by
    induction q using QuotientAddGroup.induction_on with
    | H m =>
      change QuotientAddGroup.mk (M.lsmul a (M.rsmul b m)) =
        QuotientAddGroup.mk (M.rsmul b (M.lsmul a m))
      rw [M.lr_comm]

/-- A subquotient `T / S` (for `S ≤ T`) as an `(R, R)`-bimodule. -/
def subquotBimod {R : Type} [CommRing R] {M : RBimod R} (S T : RSubbimod M) : RBimod R :=
  let subT : RBimod R :=
    { carrier := T.toAddSubgroup
      lsmul :=
        { toFun := fun r =>
            { toFun := fun x => ⟨M.lsmul r x.1, T.lsmul_mem' r x.1 x.2⟩
              map_zero' := Subtype.ext (M.lsmul r).map_zero
              map_add' := fun x y => Subtype.ext ((M.lsmul r).map_add x.1 y.1) }
          map_one' := by apply AddMonoidHom.ext; intro x; apply Subtype.ext; simp; rfl
          map_mul' := fun a b => by apply AddMonoidHom.ext; intro x; apply Subtype.ext; simp; rfl
          map_zero' := by apply AddMonoidHom.ext; intro x; apply Subtype.ext; simp; rfl
          map_add' := fun a b => by apply AddMonoidHom.ext; intro x; apply Subtype.ext; simp; rfl }
      rsmul :=
        { toFun := fun r =>
            { toFun := fun x => ⟨M.rsmul r x.1, T.rsmul_mem' r x.1 x.2⟩
              map_zero' := Subtype.ext (M.rsmul r).map_zero
              map_add' := fun x y => Subtype.ext ((M.rsmul r).map_add x.1 y.1) }
          map_one' := by apply AddMonoidHom.ext; intro x; apply Subtype.ext; simp; rfl
          map_mul' := fun a b => by apply AddMonoidHom.ext; intro x; apply Subtype.ext; simp; rfl
          map_zero' := by apply AddMonoidHom.ext; intro x; apply Subtype.ext; simp; rfl
          map_add' := fun a b => by apply AddMonoidHom.ext; intro x; apply Subtype.ext; simp; rfl }
      lr_comm := fun a b x => Subtype.ext (M.lr_comm a b x.1) }
  let S_in_T : RSubbimod subT :=
    { toAddSubgroup := S.toAddSubgroup.addSubgroupOf T.toAddSubgroup
      lsmul_mem' := fun r (x : T.toAddSubgroup) hx => S.lsmul_mem' r x.1 hx
      rsmul_mem' := fun r (x : T.toAddSubgroup) hx => S.rsmul_mem' r x.1 hx }
  S_in_T.quot

/-- An isomorphism of `(R, R)`-bimodules. -/
structure RBimodIso {R : Type} [CommRing R] (M N : RBimod R) where
  toFun : M.carrier → N.carrier
  invFun : N.carrier → M.carrier
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_lsmul' : ∀ r m, toFun (M.lsmul r m) = N.lsmul r (toFun m)
  map_rsmul' : ∀ r m, toFun (M.rsmul r m) = N.rsmul r (toFun m)

/-- Left multiplication as a ring homomorphism `R →+* AddMonoid.End R`. -/
def mulLeftRingHom (R : Type) [CommRing R] : R →+* AddMonoid.End R where
  toFun a := { toFun := (a * ·), map_zero' := mul_zero a, map_add' := mul_add a }
  map_one' := AddMonoidHom.ext one_mul
  map_mul' a b := AddMonoidHom.ext (mul_assoc a b)
  map_zero' := AddMonoidHom.ext zero_mul
  map_add' a b := AddMonoidHom.ext (add_mul a b)

/-- Right multiplication on a commutative ring as a ring homomorphism `R →+* AddMonoid.End R`. -/
def mulRightRingHom (R : Type) [CommRing R] : R →+* AddMonoid.End R where
  toFun a := { toFun := (· * a), map_zero' := zero_mul a, map_add' := fun x y => add_mul x y a }
  map_one' := AddMonoidHom.ext mul_one
  map_mul' a b := AddMonoidHom.ext fun x => by
    change x * (a * b) = x * b * a; ring
  map_zero' := AddMonoidHom.ext mul_zero
  map_add' a b := AddMonoidHom.ext fun x => mul_add x a b

/-- The regular `(R, R)`-bimodule. -/
def regBimod (R : Type) [CommRing R] : RBimod R where
  carrier := R
  lsmul := mulLeftRingHom R
  rsmul := mulRightRingHom R
  lr_comm a b m := by
    change a * (m * b) = a * m * b
    ring

/-- The twisted `(R, R)`-bimodule `R_w` for a ring endomorphism `w : R →+* R`. -/
def twistedBimod {R : Type} [CommRing R] (w : R →+* R) : RBimod R where
  carrier := R
  lsmul := mulLeftRingHom R
  rsmul := (mulRightRingHom R).comp w
  lr_comm a b m := by
    change a * (m * w b) = a * m * w b
    ring

/-- A homomorphism of `(R_s, R)`-bimodules. -/
structure LBimodHom {R : Type} [CommRing R] (Rs : Subring R) (M N : RBimod R)
    extends M.carrier →+ N.carrier where
  map_lsmul' : ∀ r ∈ Rs, ∀ m, toFun (M.lsmul r m) = N.lsmul r (toFun m)
  map_rsmul' : ∀ r m, toFun (M.rsmul r m) = N.rsmul r (toFun m)

/-- Frobenius extension data for a subring `Rs ⊆ R`. -/
structure FrobeniusData (R : Type) [CommRing R] where
  Rs : Subring R
  trace : R →+ Rs
  trace_smul : ∀ s : Rs, ∀ r : R, trace (s.1 * r) = s * trace r
  m : ℕ
  a : Fin m → R
  b : Fin m → R
  left_dual : ∀ r : R, ∑ i : Fin m, a i * (trace (b i * r)).1 = r
  right_dual : ∀ r : R, ∑ i : Fin m, (trace (r * a i)).1 * b i = r

/-- The left `F.Rs`-module structure on `M.carrier` induced by `M.lsmul`. -/
def lmoduleOfRBimod {R : Type} [CommRing R] (Rs : Subring R) (M : RBimod R) :
    Module Rs M.carrier where
  smul s x := M.lsmul s.1 x
  one_smul x := by change M.lsmul 1 x = x; simp
  mul_smul s t x := by change M.lsmul (s.1 * t.1) x = M.lsmul s.1 (M.lsmul t.1 x); simp
  smul_zero s := (M.lsmul s.1).map_zero
  smul_add s x y := (M.lsmul s.1).map_add x y
  add_smul s t x := by change M.lsmul (s.1 + t.1) x = M.lsmul s.1 x + M.lsmul t.1 x; simp; rfl
  zero_smul x := by change M.lsmul 0 x = 0; simp

/-- The induced bimodule `R ⊗_{F.Rs} M`. -/
def indBimod {R : Type} [CommRing R] (Rs : Subring R) (M : RBimod R) : RBimod R :=
  letI : Module Rs M.carrier := lmoduleOfRBimod Rs M
  { carrier := TensorProduct Rs R M.carrier
    lsmul :=
      { toFun := fun r =>
          (TensorProduct.map
            { toFun := fun x => r * x
              map_add' := mul_add r
              map_smul' := fun s x => by
                change r * (s.1 * x) = s.1 * (r * x); ring }
            LinearMap.id).toAddMonoidHom
        map_one' := by
          apply AddMonoidHom.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => exact map_zero _
          | tmul x y =>
            change (1 * x) ⊗ₜ[Rs] y = x ⊗ₜ[Rs] y
            rw [one_mul]
          | add u v hu hv =>
            rw [map_add, hu, hv]; rfl
        map_mul' := fun r1 r2 => by
          apply AddMonoidHom.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => exact (map_zero _).trans (map_zero _).symm
          | tmul x y =>
            change ((r1 * r2) * x) ⊗ₜ[Rs] y = (r1 * (r2 * x)) ⊗ₜ[Rs] y
            rw [mul_assoc]
          | add u v hu hv =>
            rw [map_add, hu, hv]; exact (map_add _ u v).symm
        map_zero' := by
          apply AddMonoidHom.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => exact map_zero _
          | tmul x y =>
            change (0 * x) ⊗ₜ[Rs] y = 0
            rw [zero_mul, TensorProduct.zero_tmul]
          | add u v hu hv =>
            change (TensorProduct.map _ LinearMap.id) (u + v) = 0
            rw [map_add]
            exact (congrArg₂ (· + ·) hu hv).trans (add_zero 0)
        map_add' := fun r1 r2 => by
          apply AddMonoidHom.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => exact (map_zero _).trans ((map_zero _).symm)
          | tmul x y =>
            change ((r1 + r2) * x) ⊗ₜ[Rs] y = (r1 * x) ⊗ₜ[Rs] y + (r2 * x) ⊗ₜ[Rs] y
            rw [add_mul, TensorProduct.add_tmul]
          | add u v hu hv =>
            rw [map_add, hu, hv]
            exact (map_add _ u v).symm }
    rsmul :=
      { toFun := fun r =>
          (TensorProduct.map LinearMap.id
            { toFun := fun y => M.rsmul r y
              map_add' := (M.rsmul r).map_add
              map_smul' := fun s y => by
                change M.rsmul r (M.lsmul s.1 y) = M.lsmul s.1 (M.rsmul r y)
                exact (M.lr_comm s.1 r y).symm }).toAddMonoidHom
        map_one' := by
          apply AddMonoidHom.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => exact map_zero _
          | tmul x y =>
            change x ⊗ₜ[Rs] (M.rsmul 1 y) = x ⊗ₜ[Rs] y
            rw [map_one]; rfl
          | add u v hu hv =>
            rw [map_add, hu, hv]; rfl
        map_mul' := fun r1 r2 => by
          apply AddMonoidHom.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => exact (map_zero _).trans (map_zero _).symm
          | tmul x y =>
            change x ⊗ₜ[Rs] (M.rsmul (r1 * r2) y) = x ⊗ₜ[Rs] (M.rsmul r1 (M.rsmul r2 y))
            rw [map_mul]; rfl
          | add u v hu hv =>
            rw [map_add, hu, hv]; exact (map_add _ u v).symm
        map_zero' := by
          apply AddMonoidHom.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => exact map_zero _
          | tmul x y =>
            change x ⊗ₜ[Rs] (M.rsmul 0 y) = 0
            rw [map_zero]; exact TensorProduct.tmul_zero _ x
          | add u v hu hv =>
            rw [map_add, hu, hv]
            change (0 : R ⊗[Rs] M.carrier) + 0 = 0
            exact add_zero 0
        map_add' := fun r1 r2 => by
          apply AddMonoidHom.ext; intro t
          induction t using TensorProduct.induction_on with
          | zero => exact (map_zero _).trans (map_zero _).symm
          | tmul x y =>
            change x ⊗ₜ[Rs] (M.rsmul (r1 + r2) y) =
              x ⊗ₜ[Rs] (M.rsmul r1 y) + x ⊗ₜ[Rs] (M.rsmul r2 y)
            rw [map_add]
            exact TensorProduct.tmul_add x (M.rsmul r1 y) (M.rsmul r2 y)
          | add u v hu hv =>
            rw [map_add, hu, hv]; exact (map_add _ u v).symm }
    lr_comm := fun r1 r2 t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => rfl
      | add u v hu hv =>
        simp only [map_add, hu, hv] }

/-- The Demazure operator `Δ_s(x^k) = (x^{k+1} - x^{-k-1}) / (x - x⁻¹)` on `Λ[x, x⁻¹]`,
defined as an explicit finite Laurent sum over any commutative ring `Λ`. -/
noncomputable def demazureBasis (Λ : Type) [CommRing Λ] (k : ℤ) : AddMonoidAlgebra Λ ℤ :=
  if 0 ≤ k then
    ∑ j ∈ Finset.range (k.toNat + 1), AddMonoidAlgebra.single (k - 2 * (j : ℤ)) (1 : Λ)
  else if k = -1 then 0
  else
    -(∑ j ∈ Finset.range ((-k - 1).toNat), AddMonoidAlgebra.single (k + 2 + 2 * (j : ℤ)) (1 : Λ))

/-- The Laurent-polynomial involution `x^k ↦ x^{-k}` on `AddMonoidAlgebra Λ ℤ`. -/
noncomputable def laurentInv (Λ : Type) [CommRing Λ] :
    AddMonoidAlgebra Λ ℤ →+* AddMonoidAlgebra Λ ℤ :=
  AddMonoidAlgebra.mapDomainRingHom Λ (AddEquiv.neg ℤ)

/-- Main statement capturing the algebraic core of arXiv:2208.01665
(`Inhalt/flagvariety.tex`, Steps 1 and 2 of `thm:erweiterungssatzconvolutionktheory`
and the rank-two `A_1` Demazure-Frobenius extension). -/
theorem main :
    (∀ (Λ : Type) [CommRing Λ] [Nontrivial Λ] (r : ℕ) (w : (Fin r → ℤ) ≃+ (Fin r → ℤ)),
      w ≠ AddEquiv.refl _ →
      ∀ φ : RBimodHom (regBimod (AddMonoidAlgebra Λ (Fin r → ℤ)))
              (twistedBimod (AddMonoidAlgebra.mapDomainRingHom Λ w)),
        ∀ x, φ.toFun x = 0) ∧
    (∀ (Λ : Type) [CommRing Λ] [Nontrivial Λ] (r : ℕ)
      (Ne N Q : RBimod (AddMonoidAlgebra Λ (Fin r → ℤ)))
      (i : RBimodHom Ne N) (p : RBimodHom N Q),
      Function.Injective i.toFun →
      Function.Surjective p.toFun →
      (∀ x, p.toFun x = 0 ↔ ∃ y, i.toFun y = x) →
      (∃ (m : ℕ) (filt : Fin (m + 1) → RSubbimod Q),
        (∀ x, x ∈ (filt 0).toAddSubgroup ↔ x = 0) ∧
        (∀ x, x ∈ (filt (Fin.last m)).toAddSubgroup) ∧
        (∀ j : Fin m, (filt j.castSucc).toAddSubgroup ≤ (filt j.succ).toAddSubgroup) ∧
        (∀ j : Fin m, ∃ w : (Fin r → ℤ) ≃+ (Fin r → ℤ), w ≠ AddEquiv.refl _ ∧
          Nonempty (RBimodIso (subquotBimod (filt j.castSucc) (filt j.succ))
            (twistedBimod (AddMonoidAlgebra.mapDomainRingHom Λ w))))) →
      Function.Bijective (fun f : RBimodHom (regBimod (AddMonoidAlgebra Λ (Fin r → ℤ))) Ne =>
        ({ toAddMonoidHom := i.toAddMonoidHom.comp f.toAddMonoidHom
           map_lsmul' := fun r0 m => by
             change i.toFun (f.toFun _) = N.lsmul r0 (i.toFun (f.toFun m))
             rw [f.map_lsmul', i.map_lsmul']
           map_rsmul' := fun r0 m => by
             change i.toFun (f.toFun _) = N.rsmul r0 (i.toFun (f.toFun m))
             rw [f.map_rsmul', i.map_rsmul'] } :
          RBimodHom (regBimod (AddMonoidAlgebra Λ (Fin r → ℤ))) N))) ∧
    (∀ (R : Type) [CommRing R] (F : FrobeniusData R) (M N : RBimod R),
      (∃ e1 : RBimodHom (indBimod F.Rs M) N ≃ LBimodHom F.Rs M N,
        ∀ f m, (e1 f).toFun m = f.toFun (letI := lmoduleOfRBimod F.Rs M; (1 : R) ⊗ₜ[F.Rs] m)) ∧
      (∃ e2 : LBimodHom F.Rs M N ≃ RBimodHom M (indBimod F.Rs N),
        ∀ g m, (e2 g).toFun m =
          letI := lmoduleOfRBimod F.Rs N
          ∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) m))) ∧
    (∀ (Λ : Type) [CommRing Λ],
      ∃ F : FrobeniusData (AddMonoidAlgebra Λ ℤ),
        (∀ f : AddMonoidAlgebra Λ ℤ, f ∈ F.Rs ↔ laurentInv Λ f = f) ∧
        (∀ k : ℤ, (F.trace (AddMonoidAlgebra.single k (1 : Λ))).1 = demazureBasis Λ k) ∧
        F.m = 2 ∧
        (Nontrivial Λ →
          ∀ φ : RBimodHom (regBimod (AddMonoidAlgebra Λ ℤ)) (twistedBimod (laurentInv Λ)),
            ∀ x, φ.toFun x = 0)) := by
  sorry

end OMA.S_arxiv_2208_01665
