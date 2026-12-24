import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Topology.Maps.Proper.Basic

open scoped ContDiff Manifold

/-!
# MathOverflow 87319: Invariant part of local cohomology of the inverse canonical module

Reference: https://mathoverflow.net/questions/87319
Asked by Taro Sano (`tarosano`), February 2, 2012.

Let `q = 0 ∈ V = (f = 0) ⊂ ℂ^{n+1}` be an isolated rational hypersurface singularity of dimension
`n`, and suppose `G := ℤ/mℤ` acts on `V` freely outside the origin, with quotient `U := V/G`.
Let `H'` be the `G`-invariant part of the local cohomology `H^n_q(V, ω_V⁻¹)` (so `H' ≠ 0`), and
let `(R, 𝔪)` be the local ring `O_{V, 0}`. Does `H'` contain an `R`-submodule `N` of
`H^n_q(V, ω_V⁻¹)` such that `N ≃ R/𝔪`?
-/

namespace OMA.S_mo_87319

/-- The affine complex hypersurface `V(f) = {z ∈ ℂ^{n+1} | f(z) = 0}`. -/
def HypersurfaceLocus {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ) : Set (Fin (n + 1) → ℂ) :=
  {z | MvPolynomial.eval z f = 0}

/-- A singular point of `V(f)`: a point `z ∈ V(f)` where all partial derivatives of `f` vanish. -/
def IsSingularPoint {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ) (z : Fin (n + 1) → ℂ) : Prop :=
  z ∈ HypersurfaceLocus f ∧
    ∀ i : Fin (n + 1), MvPolynomial.eval z (MvPolynomial.pderiv i f) = 0

/-- The origin `0 ∈ V(f) ⊂ ℂ^{n+1}` is an isolated hypersurface singularity of dimension `n`:
`f` is irreducible, `0` is a singular point of `V(f)`, and some open neighborhood `W` of `0` in
`ℂ^{n+1}` contains no other singular point of `V(f)`. -/
def IsIsolatedHypersurfaceSing {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  Irreducible f ∧ IsSingularPoint f 0 ∧
    ∃ W : Set (Fin (n + 1) → ℂ), IsOpen W ∧ (0 : Fin (n + 1) → ℂ) ∈ W ∧
      ∀ z ∈ W, IsSingularPoint f z → z = 0

/-- A resolution of singularities `μ : Y → V(f) ∩ W` of the hypersurface germ `(V(f), 0)`: an open
neighborhood `W` of `0` in `ℂ^{n+1}`, a Hausdorff complex manifold `Y` of complex dimension `n`
modeled on `Fin n → ℂ`, and a proper holomorphic map `μ : Y → V(f) ∩ W` with dense regular locus
`{y | μ y ≠ 0}` restricting to a biholomorphism `Y \ μ⁻¹(0) ≃ (V(f) ∩ W) \ {0}`. -/
structure HypersurfaceResolution {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ) where
  nbhd : Set (Fin (n + 1) → ℂ)
  isOpen_nbhd : IsOpen nbhd
  zero_mem_nbhd : (0 : Fin (n + 1) → ℂ) ∈ nbhd
  Carrier : Type
  instTop : TopologicalSpace Carrier
  instT2 : @T2Space Carrier instTop
  instCharted : @ChartedSpace (Fin n → ℂ) _ Carrier instTop
  instManifold :
    letI := instTop
    letI := instCharted
    IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) ∞ Carrier
  toFun : Carrier → Fin (n + 1) → ℂ
  mapsTo : ∀ y : Carrier, toFun y ∈ nbhd ∧ toFun y ∈ HypersurfaceLocus f
  holomorphic :
    letI := instTop
    letI := instCharted
    ContMDiff (modelWithCornersSelf ℂ (Fin n → ℂ))
      (modelWithCornersSelf ℂ (Fin (n + 1) → ℂ)) ∞ toFun
  isProper :
    letI := instTop
    IsProperMap (fun y : Carrier =>
      (⟨toFun y, mapsTo y⟩ : {z : Fin (n + 1) → ℂ // z ∈ nbhd ∧ z ∈ HypersurfaceLocus f}))
  dense_away :
    letI := instTop
    Dense {y : Carrier | toFun y ≠ 0}
  invFun : {z : Fin (n + 1) → ℂ // z ∈ nbhd ∧ z ∈ HypersurfaceLocus f ∧ z ≠ 0} → Carrier
  continuous_invFun :
    letI := instTop
    Continuous invFun
  right_inv : ∀ z, toFun (invFun z) = z.1
  left_inv : ∀ (y : Carrier) (hy : toFun y ≠ 0),
    invFun ⟨toFun y, (mapsTo y).1, (mapsTo y).2, hy⟩ = y
  immersion_away :
    letI := instTop
    letI := instCharted
    ∀ y : Carrier, toFun y ≠ 0 →
      Function.Injective
        (mfderiv (modelWithCornersSelf ℂ (Fin n → ℂ))
          (modelWithCornersSelf ℂ (Fin (n + 1) → ℂ)) toFun y)

/-- By Kempf's criterion (and Grauert-Riemenschneider vanishing), an isolated complex hypersurface
singularity `0 ∈ V(f) ⊂ ℂ^{n+1}` is a rational singularity (`R^i μ_* O_Y = 0` for all `i > 0`) if
and only if there is a resolution of singularities `μ : Y → V(f) ∩ W` on which the pullback of the
Poincaré residue `n`-form `Res(dx₀ ∧ ⋯ ∧ dx_n / f)` on `(V(f) ∩ W) \ {0}` extends to a global
holomorphic `n`-form `η` on `Y` (`μ_* ω_Y = ω_V`). -/
def IsRationalHypersurfaceSing {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  ∃ (res : HypersurfaceResolution f)
    (η : ∀ y : res.Carrier,
      letI := res.instTop
      letI := res.instCharted
      TangentSpace (modelWithCornersSelf ℂ (Fin n → ℂ)) y [⋀^Fin n]→ₗ[ℂ] ℂ),
    (letI := res.instTop
     letI := res.instCharted
     ∀ e ∈ atlas (Fin n → ℂ) res.Carrier,
       ContDiffOn ℂ ∞
         (fun u : Fin n → ℂ =>
           η (e.symm u) (fun b : Fin n =>
             mfderiv (modelWithCornersSelf ℂ (Fin n → ℂ))
               (modelWithCornersSelf ℂ (Fin n → ℂ)) e.symm u (Pi.single b 1)))
         e.target) ∧
    (letI := res.instTop
     letI := res.instCharted
     ∀ y : res.Carrier, res.toFun y ≠ 0 →
       ∀ (i : Fin (n + 1))
         (v : Fin n → TangentSpace (modelWithCornersSelf ℂ (Fin n → ℂ)) y),
         MvPolynomial.eval (res.toFun y) (MvPolynomial.pderiv i f) * η y v =
           (-1 : ℂ) ^ (i : ℕ) *
             Matrix.det (fun a b : Fin n =>
               mfderiv (modelWithCornersSelf ℂ (Fin n → ℂ))
                 (modelWithCornersSelf ℂ (Fin (n + 1) → ℂ)) res.toFun y (v b)
                 (i.succAbove a)))

/-- The principal ideal `(f)` in `ℂ[x₀, …, x_n]`. -/
noncomputable def hypersurfaceIdeal {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ) :
    Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
  Ideal.span ({f} : Set (MvPolynomial (Fin (n + 1)) ℂ))

/-- The affine coordinate ring `ℂ[x₀, …, x_n] / (f)` of `V(f)`. -/
abbrev CoordRing {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ) : Type :=
  MvPolynomial (Fin (n + 1)) ℂ ⧸ hypersurfaceIdeal f

/-- Evaluation at the origin `0 ∈ V(f)` on `CoordRing f`. -/
noncomputable def evalZeroCoord {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) : CoordRing f →+* ℂ :=
  Ideal.Quotient.lift (hypersurfaceIdeal f)
    (MvPolynomial.eval (0 : Fin (n + 1) → ℂ))
    (fun _ ha => Exists.elim (Ideal.mem_span_singleton.mp ha) fun q hq =>
      hq.symm ▸ ((map_mul (MvPolynomial.eval 0) f q).trans
        (mul_eq_zero_of_left hf.2.1.1 _)))

/-- The maximal ideal of the origin `0 ∈ V(f)` in `CoordRing f`. -/
noncomputable def originIdeal {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) : Ideal (CoordRing f) :=
  RingHom.ker (evalZeroCoord f hf)

instance instIsPrimeOriginIdeal {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) : (originIdeal f hf).IsPrime :=
  ⟨fun htop =>
    one_ne_zero ((map_one (evalZeroCoord f hf)).symm.trans ((Ideal.eq_top_iff_one _).mp htop)),
   fun {a b} hab => mul_eq_zero.mp ((map_mul (evalZeroCoord f hf) a b).symm.trans hab)⟩

/-- The local ring `R := O_{V(f), 0}` at the origin. -/
abbrev LocalRingAtOrigin {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) : Type :=
  Localization.AtPrime (originIdeal f hf)

/-- The maximal ideal `𝔪` of `R = O_{V(f), 0}`. -/
noncomputable def localMaxIdeal {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) : Ideal (LocalRingAtOrigin f hf) :=
  IsLocalRing.maximalIdeal (LocalRingAtOrigin f hf)

/-- Whether a subset `H' ⊆ H` of an `R`-module over a local ring `(R, 𝔪)` contains an `R`-submodule
`N` of `H` isomorphic over `R` to the residue field `R / 𝔪`. -/
def ContainsResidueSubmodule (R : Type) [CommRing R] [IsLocalRing R] {H : Type}
    [AddCommGroup H] [Module R H] (H' : Set H) : Prop :=
  ∃ N : Submodule R H, (N : Set H) ⊆ H' ∧ Nonempty (N ≃ₗ[R] (R ⧸ IsLocalRing.maximalIdeal R))

/-- The multiplicative cyclic group `G := ℤ/mℤ`. -/
abbrev CyclicGroup (m : ℕ) : Type := Multiplicative (ZMod m)

/-- Image of the coordinate variables `x_i` under the left action `(g · P)(z) = P(ρ(g)⁻¹ z)`. -/
noncomputable def polyActVec {n m : ℕ}
    (ρ : CyclicGroup m →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ) (g : CyclicGroup m)
    (i : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ j : Fin (n + 1), (ρ g⁻¹).1 i j • MvPolynomial.X j

/-- Induced left `ℂ`-algebra action `(g · P)(z) = P(ρ(g)⁻¹ z)` of `G = ℤ/mℤ` on `ℂ[x₀, …, x_n]`. -/
noncomputable def polyAct {n m : ℕ}
    (ρ : CyclicGroup m →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ) (g : CyclicGroup m) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.aeval (polyActVec ρ g)

/-- A linear action of the cyclic group `G = ℤ/mℤ` on `ℂ^{n+1}` preserving `V(f)` (so `f` is a
`G`-semi-invariant with character `eigenChar`) and acting freely on `V(f) \ {0}`. -/
structure CyclicHypersurfaceAction {n : ℕ} (m : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ) where
  rep : CyclicGroup m →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ
  eigenChar : CyclicGroup m →* ℂˣ
  polyAct_f : ∀ g : CyclicGroup m, polyAct rep g f = (eigenChar g : ℂ) • f
  free_outside_origin :
    ∀ (g : CyclicGroup m) (z : Fin (n + 1) → ℂ),
      z ∈ HypersurfaceLocus f → z ≠ 0 → (rep g).1.mulVec z = z → g = 1

/-- Induced left `ℂ`-algebra automorphism of `CoordRing f`. -/
noncomputable def coordAct {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (act : CyclicHypersurfaceAction m f) (g : CyclicGroup m) : CoordRing f →ₐ[ℂ] CoordRing f :=
  Ideal.Quotient.liftₐ (hypersurfaceIdeal f)
    ((Ideal.Quotient.mkₐ ℂ (hypersurfaceIdeal f)).comp (polyAct act.rep g))
    (fun _ ha => Exists.elim (Ideal.mem_span_singleton.mp ha) fun q hq =>
      hq.symm ▸ ((map_mul ((Ideal.Quotient.mkₐ ℂ (hypersurfaceIdeal f)).comp
        (polyAct act.rep g)) f q).trans
        (mul_eq_zero_of_left
          ((congrArg (Ideal.Quotient.mk (hypersurfaceIdeal f)) (act.polyAct_f g)).trans
            (Ideal.Quotient.eq_zero_iff_mem.mpr
              ((Algebra.smul_def (act.eigenChar g : ℂ) f).symm ▸
                Ideal.mul_mem_left (hypersurfaceIdeal f) _
                  (Ideal.subset_span (Set.mem_singleton f))))) _)))

/-- Induced left `ℂ`-algebra equivalence of `ℂ[x₀, …, x_n]` attached to `g ∈ ℤ/mℤ`. -/
noncomputable def polyActEquiv {n m : ℕ}
    (ρ : CyclicGroup m →* Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ) (g : CyclicGroup m) :
    MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  let hcancel : ∀ (g₁ g₂ : CyclicGroup m), g₁ * g₂ = 1 →
      ∀ P : MvPolynomial (Fin (n + 1)) ℂ, polyAct ρ g₁ (polyAct ρ g₂ P) = P :=
    fun g₁ g₂ h12 P => AlgHom.congr_fun
      (show (polyAct ρ g₁).comp (polyAct ρ g₂) = AlgHom.id ℂ (MvPolynomial (Fin (n + 1)) ℂ) from
        MvPolynomial.algHom_ext fun i =>
          ((congrArg (polyAct ρ g₁) (MvPolynomial.aeval_X (polyActVec ρ g₂) i)).trans
            ((map_sum (polyAct ρ g₁) _ _).trans
              (Finset.sum_congr rfl fun j _ =>
                (map_smul (polyAct ρ g₁) _ _).trans
                  ((congrArg ((ρ g₂⁻¹).1 i j • ·) (MvPolynomial.aeval_X (polyActVec ρ g₁) j)).trans
                    (Finset.smul_sum.trans
                      (Finset.sum_congr rfl fun _ _ => smul_smul _ _ _)))))).trans
            ((Finset.sum_comm.trans
              (Finset.sum_congr rfl fun k _ =>
                Finset.sum_smul.symm.trans
                  (congrArg (· • (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ))
                    ((Matrix.mul_apply.symm : _ = ((ρ g₂⁻¹).1 * (ρ g₁⁻¹).1) i k).trans
                      (congrArg (fun M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℂ => M.1 i k)
                        ((ρ.map_mul g₂⁻¹ g₁⁻¹).symm.trans
                          ((congrArg ρ ((mul_inv_rev g₁ g₂).symm.trans
                            ((congrArg Inv.inv h12).trans inv_one))).trans ρ.map_one))))))).trans
              ((Finset.sum_eq_single i
                (fun k _ hki =>
                  (congrArg (· • (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ))
                    (Matrix.one_apply_ne (α := ℂ) hki.symm)).trans (zero_smul ℂ _))
                (fun hi => False.elim (hi (Finset.mem_univ i)))).trans
                ((congrArg (· • (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ))
                  (Matrix.one_apply_eq (α := ℂ) i)).trans (one_smul ℂ _))))) P
  AlgEquiv.ofAlgHom (polyAct ρ g) (polyAct ρ g⁻¹)
    (AlgHom.ext (hcancel g g⁻¹ (mul_inv_cancel g)))
    (AlgHom.ext (hcancel g⁻¹ g (inv_mul_cancel g)))

/-- Induced left `ℂ`-algebra automorphism of the local ring `R = O_{V(f), 0}`. -/
noncomputable def localActData {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : IsIsolatedHypersurfaceSing f) (act : CyclicHypersurfaceAction m f) (g : CyclicGroup m) :
    {φ : LocalRingAtOrigin f hf →ₐ[ℂ] LocalRingAtOrigin f hf //
      ∀ a : CoordRing f,
        φ (algebraMap (CoordRing f) (LocalRingAtOrigin f hf) a) =
          algebraMap (CoordRing f) (LocalRingAtOrigin f hf) (coordAct act g a)} :=
  have hprime : (originIdeal f hf).primeCompl ≤
      Submonoid.comap (coordAct act g).toRingHom (originIdeal f hf).primeCompl :=
    fun a (ha : evalZeroCoord f hf a ≠ 0) (hmem : evalZeroCoord f hf (coordAct act g a) = 0) =>
      ha ((@Submodule.Quotient.induction_on _ _ _ _ _ (hypersurfaceIdeal f)
        (fun x => evalZeroCoord f hf (coordAct act g x) = evalZeroCoord f hf x) a fun P =>
        AlgHom.congr_fun
          (MvPolynomial.algHom_ext (A := ℂ)
            (f := (MvPolynomial.aeval (0 : Fin (n + 1) → ℂ)).comp (polyAct act.rep g))
            (g := MvPolynomial.aeval (0 : Fin (n + 1) → ℂ)) fun i =>
            ((congrArg (MvPolynomial.aeval (0 : Fin (n + 1) → ℂ))
              (MvPolynomial.aeval_X (polyActVec act.rep g) i)).trans
              ((map_sum (MvPolynomial.aeval (0 : Fin (n + 1) → ℂ)) _ _).trans
                (Finset.sum_eq_zero fun j _ =>
                  (map_smul (MvPolynomial.aeval (0 : Fin (n + 1) → ℂ)) _ _).trans
                    ((congrArg ((act.rep g⁻¹).1 i j • ·)
                      (MvPolynomial.aeval_X (0 : Fin (n + 1) → ℂ) j)).trans
                      (smul_zero _))))).trans
              (MvPolynomial.aeval_X (0 : Fin (n + 1) → ℂ) i).symm) P).symm.trans hmem)
  ⟨{ toRingHom := IsLocalization.map (LocalRingAtOrigin f hf) (coordAct act g).toRingHom hprime
     commutes' := fun c =>
       (congrArg (IsLocalization.map (LocalRingAtOrigin f hf) (coordAct act g).toRingHom hprime)
         (IsScalarTower.algebraMap_apply ℂ (CoordRing f) (LocalRingAtOrigin f hf) c)).trans
         ((IsLocalization.map_eq (S := LocalRingAtOrigin f hf) hprime
           (algebraMap ℂ (CoordRing f) c)).trans
           ((congrArg (algebraMap (CoordRing f) (LocalRingAtOrigin f hf))
             ((coordAct act g).commutes c)).trans
             (IsScalarTower.algebraMap_apply ℂ (CoordRing f)
               (LocalRingAtOrigin f hf) c).symm)) },
   fun a => IsLocalization.map_eq (S := LocalRingAtOrigin f hf) hprime a⟩

/-- Induced left `ℂ`-algebra automorphism of `R = O_{V(f), 0}`. -/
noncomputable abbrev localActAlg {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : IsIsolatedHypersurfaceSing f) (act : CyclicHypersurfaceAction m f) (g : CyclicGroup m) :
    LocalRingAtOrigin f hf →ₐ[ℂ] LocalRingAtOrigin f hf :=
  (localActData hf act g).1

/-- Underlying ring endomorphism of `localActAlg`. -/
noncomputable abbrev localAct {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : IsIsolatedHypersurfaceSing f) (act : CyclicHypersurfaceAction m f) (g : CyclicGroup m) :
    LocalRingAtOrigin f hf →+* LocalRingAtOrigin f hf :=
  (localActAlg hf act g).toRingHom

/-- Induced ring equivalence `R ≃+* R` attached to `g ∈ ℤ/mℤ`. -/
noncomputable def localActEquiv {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : IsIsolatedHypersurfaceSing f) (act : CyclicHypersurfaceAction m f) (g : CyclicGroup m) :
    LocalRingAtOrigin f hf ≃+* LocalRingAtOrigin f hf :=
  let hmap : ∀ (h : CyclicGroup m) (a : CoordRing f),
      localAct hf act h (algebraMap (CoordRing f) (LocalRingAtOrigin f hf) a) =
        algebraMap (CoordRing f) (LocalRingAtOrigin f hf) (coordAct act h a) :=
    fun h a => (localActData hf act h).2 a
  let hcancel : ∀ (g₁ g₂ : CyclicGroup m), g₂ = g₁⁻¹ →
      ∀ r : LocalRingAtOrigin f hf, localAct hf act g₁ (localAct hf act g₂ r) = r :=
    fun g₁ g₂ h2 r => RingHom.congr_fun
      (show (localAct hf act g₁).comp (localAct hf act g₂) =
          RingHom.id (LocalRingAtOrigin f hf) from
        IsLocalization.ringHom_ext (originIdeal f hf).primeCompl
          (RingHom.ext fun a =>
            (congrArg (localAct hf act g₁) (hmap g₂ a)).trans
              ((hmap g₁ (coordAct act g₂ a)).trans
                (@Submodule.Quotient.induction_on _ _ _ _ _ (hypersurfaceIdeal f)
                  (fun x => algebraMap (CoordRing f) (LocalRingAtOrigin f hf)
                    (coordAct act g₁ (coordAct act g₂ x)) =
                    algebraMap (CoordRing f) (LocalRingAtOrigin f hf) x) a fun P =>
                  congrArg (fun Q => algebraMap (CoordRing f) (LocalRingAtOrigin f hf)
                    (Ideal.Quotient.mk (hypersurfaceIdeal f) Q))
                    (h2 ▸ (polyActEquiv act.rep g₁).right_inv P))))) r
  { toFun := localAct hf act g
    invFun := localAct hf act g⁻¹
    left_inv := hcancel g⁻¹ g (inv_inv g).symm
    right_inv := hcancel g g⁻¹ rfl
    map_mul' := map_mul (localAct hf act g)
    map_add' := map_add (localAct hf act g) }

/-- The Poincaré residue character `κ(g) = det(ρ(g))⁻¹ · χ(g)⁻¹` by which `G` transforms the
generator `s_V = Res(dx₀ ∧ ⋯ ∧ dx_n / f)` of the canonical module `ω_{V, 0}`. -/
noncomputable def residueChar {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (act : CyclicHypersurfaceAction m f) : CyclicGroup m →* ℂˣ :=
  (Matrix.GeneralLinearGroup.det.comp act.rep)⁻¹ * act.eigenChar⁻¹

/-- The stalk `ω_{V, 0} = R · Res(dx₀ ∧ ⋯ ∧ dx_n / f)` of the canonical module of `V(f)` at `0`. -/
abbrev CanonicalModule {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) : Type :=
  LocalRingAtOrigin f hf

/-- Semilinear left action `g · (r s_V) = κ(g) (g · r) s_V` of `G` on `ω_{V, 0}`. -/
noncomputable def canonicalAct {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : IsIsolatedHypersurfaceSing f) (act : CyclicHypersurfaceAction m f) (g : CyclicGroup m)
    (w : CanonicalModule f hf) : CanonicalModule f hf :=
  (residueChar act g : ℂ) • localAct hf act g w

/-- The stalk `ω_{V, 0}⁻¹ = Hom_R(ω_{V, 0}, R)` of the inverse canonical module at `0`. -/
abbrev AnticanonicalModule {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) : Type :=
  CanonicalModule f hf →ₗ[LocalRingAtOrigin f hf] LocalRingAtOrigin f hf

/-- Induced semilinear left action of `G` on `ω_{V, 0}⁻¹ = Hom_R(ω_{V, 0}, R)`. -/
noncomputable def anticanonicalAct {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : IsIsolatedHypersurfaceSing f) (act : CyclicHypersurfaceAction m f) (g : CyclicGroup m)
    (φ : AnticanonicalModule f hf) : AnticanonicalModule f hf where
  toFun w := localAct hf act g (φ (canonicalAct hf act g⁻¹ w))
  map_add' w₁ w₂ :=
    (congrArg (fun x => localAct hf act g (φ x))
      ((congrArg ((residueChar act g⁻¹ : ℂ) • ·) (map_add (localAct hf act g⁻¹) w₁ w₂)).trans
        (smul_add _ _ _))).trans
      ((congrArg (localAct hf act g) (φ.map_add _ _)).trans (map_add (localAct hf act g) _ _))
  map_smul' r w :=
    (congrArg (fun x => localAct hf act g (φ x))
      ((congrArg ((residueChar act g⁻¹ : ℂ) • ·) (map_mul (localAct hf act g⁻¹) r w)).trans
        (Algebra.mul_smul_comm (residueChar act g⁻¹ : ℂ)
          (localAct hf act g⁻¹ r) (localAct hf act g⁻¹ w)).symm)).trans
      ((congrArg (localAct hf act g) (φ.map_smul (localAct hf act g⁻¹ r) _)).trans
        ((map_mul (localAct hf act g) (localAct hf act g⁻¹ r) _).trans
          (congrArg (· * localAct hf act g (φ (canonicalAct hf act g⁻¹ w)))
            ((localActEquiv hf act g).apply_symm_apply r))))

/-- The local-duality partner `Hom_R(ω_{V, 0}⁻¹, ω_{V, 0})` of `H^n_0(V, ω_V⁻¹)`. -/
abbrev BicanonicalModule {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) : Type :=
  AnticanonicalModule f hf →ₗ[LocalRingAtOrigin f hf] CanonicalModule f hf

/-- Induced semilinear left action of `G` on `Hom_R(ω_{V, 0}⁻¹, ω_{V, 0})`. -/
noncomputable def bicanonicalAct {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : IsIsolatedHypersurfaceSing f) (act : CyclicHypersurfaceAction m f) (g : CyclicGroup m)
    (ψ : BicanonicalModule f hf) : BicanonicalModule f hf where
  toFun φ := canonicalAct hf act g (ψ (anticanonicalAct hf act g⁻¹ φ))
  map_add' _ _ :=
    (congrArg (fun x => canonicalAct hf act g (ψ x))
      (LinearMap.ext fun _ => map_add (localAct hf act g⁻¹) _ _)).trans
      ((congrArg (canonicalAct hf act g) (ψ.map_add _ _)).trans
        ((congrArg ((residueChar act g : ℂ) • ·) (map_add (localAct hf act g) _ _)).trans
          (smul_add _ _ _)))
  map_smul' r φ :=
    (congrArg (fun x => canonicalAct hf act g (ψ x))
      (LinearMap.ext fun _ => map_mul (localAct hf act g⁻¹) r _)).trans
      ((congrArg (canonicalAct hf act g) (ψ.map_smul (localAct hf act g⁻¹ r) _)).trans
        (((congrArg ((residueChar act g : ℂ) • ·)
          (map_mul (localAct hf act g) (localAct hf act g⁻¹ r) _)).trans
          (Algebra.mul_smul_comm (residueChar act g : ℂ)
            (localAct hf act g (localAct hf act g⁻¹ r)) _).symm).trans
          (congrArg (· * canonicalAct hf act g (ψ (anticanonicalAct hf act g⁻¹ φ)))
            ((localActEquiv hf act g).apply_symm_apply r))))

/-- The injective hull `E_R(k) = {l : R →ₗ[ℂ] ℂ | ∃ d, 𝔪^d ≤ ker l}` of the residue field `k` of
`R = O_{V(f), 0}`, equipped with the `R`-module structure `(r • l)(s) = l(r * s)`. -/
structure InjectiveHullAtOrigin {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) where
  toLinearMap : LocalRingAtOrigin f hf →ₗ[ℂ] ℂ
  vanishes_pow : ∃ d : ℕ, ∀ s ∈ localMaxIdeal f hf ^ d, toLinearMap s = 0

noncomputable instance instAddCommGroupInjectiveHull {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) : AddCommGroup (InjectiveHullAtOrigin f hf) where
  zero := ⟨0, ⟨0, fun _ _ => rfl⟩⟩
  add l₁ l₂ :=
    ⟨l₁.1 + l₂.1,
     Exists.elim l₁.2 fun d₁ h₁ => Exists.elim l₂.2 fun d₂ h₂ =>
       ⟨d₁ + d₂, fun s hs =>
         (congrArg₂ (· + ·)
           (h₁ s (Ideal.pow_le_pow_right (Nat.le_add_right d₁ d₂) hs))
           (h₂ s (Ideal.pow_le_pow_right (Nat.le_add_left d₂ d₁) hs))).trans (add_zero 0)⟩⟩
  neg l :=
    ⟨-l.1, Exists.elim l.2 fun d h =>
      ⟨d, fun s hs => (congrArg Neg.neg (h s hs)).trans neg_zero⟩⟩
  sub l₁ l₂ :=
    ⟨l₁.1 - l₂.1,
     Exists.elim l₁.2 fun d₁ h₁ => Exists.elim l₂.2 fun d₂ h₂ =>
       ⟨d₁ + d₂, fun s hs =>
         (congrArg₂ Sub.sub
           (h₁ s (Ideal.pow_le_pow_right (Nat.le_add_right d₁ d₂) hs))
           (h₂ s (Ideal.pow_le_pow_right (Nat.le_add_left d₂ d₁) hs))).trans (sub_zero 0)⟩⟩
  nsmul k l :=
    ⟨k • l.1, Exists.elim l.2 fun d h =>
      ⟨d, fun s hs => (congrArg (k • ·) (h s hs)).trans (nsmul_zero k)⟩⟩
  zsmul k l :=
    ⟨k • l.1, Exists.elim l.2 fun d h =>
      ⟨d, fun s hs => (congrArg (k • ·) (h s hs)).trans (zsmul_zero k)⟩⟩
  add_assoc a b c := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (add_assoc a.1 b.1 c.1)
  zero_add a := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (zero_add a.1)
  add_zero a := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (add_zero a.1)
  neg_add_cancel a := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (neg_add_cancel a.1)
  sub_eq_add_neg a b := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (sub_eq_add_neg a.1 b.1)
  add_comm a b := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (add_comm a.1 b.1)
  nsmul_zero a := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (zero_smul ℕ a.1)
  nsmul_succ k a := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (succ_nsmul a.1 k)
  zsmul_zero' a := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (zero_smul ℤ a.1)
  zsmul_succ' k a := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (SubNegMonoid.zsmul_succ' k a.1)
  zsmul_neg' k a := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (SubNegMonoid.zsmul_neg' k a.1)

noncomputable instance instModuleInjectiveHull {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) :
    Module (LocalRingAtOrigin f hf) (InjectiveHullAtOrigin f hf) where
  smul r l :=
    ⟨{ toFun := fun s => l.1 (r * s)
       map_add' := fun s₁ s₂ => (congrArg l.1 (mul_add r s₁ s₂)).trans (l.1.map_add _ _)
       map_smul' := fun c s =>
         (congrArg l.1 ((congrArg (r * ·) (Algebra.smul_def c s)).trans
           ((mul_left_comm r (algebraMap ℂ (LocalRingAtOrigin f hf) c) s).trans
             (Algebra.smul_def c (r * s)).symm))).trans (l.1.map_smul c (r * s)) },
     Exists.elim l.2 fun d h => ⟨d, fun s hs => h (r * s) (Ideal.mul_mem_left _ r hs)⟩⟩
  one_smul l := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (LinearMap.ext fun s => congrArg l.1 (one_mul s))
  mul_smul r₁ r₂ l :=
    (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (LinearMap.ext fun s =>
      congrArg l.1 ((congrArg (· * s) (mul_comm r₁ r₂)).trans (mul_assoc r₂ r₁ s)))
  smul_zero _ := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (LinearMap.ext fun _ => rfl)
  smul_add _ _ _ := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (LinearMap.ext fun _ => rfl)
  add_smul r₁ r₂ l := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (LinearMap.ext fun s =>
    (congrArg l.1 (add_mul r₁ r₂ s)).trans (l.1.map_add _ _))
  zero_smul l := (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl; extH _ _)
    (LinearMap.ext fun s =>
    (congrArg l.1 (zero_mul s)).trans l.1.map_zero)

/-- Induced semilinear left action `(g · l)(s) = l(g⁻¹ · s)` of `G` on `E_R(k)`. -/
noncomputable def injectiveHullAct {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : IsIsolatedHypersurfaceSing f) (act : CyclicHypersurfaceAction m f) (g : CyclicGroup m)
    (l : InjectiveHullAtOrigin f hf) : InjectiveHullAtOrigin f hf :=
  ⟨{ toFun := fun s => l.1 (localAct hf act g⁻¹ s)
     map_add' := fun s₁ s₂ =>
       (congrArg l.1 (map_add (localAct hf act g⁻¹) s₁ s₂)).trans (l.1.map_add _ _)
     map_smul' := fun c s =>
       (congrArg l.1 (map_smul (localActAlg hf act g⁻¹) c s)).trans (l.1.map_smul c _) },
   Exists.elim l.2 fun d h =>
     ⟨d, fun _ hs => h _
       (Ideal.pow_right_mono
         (Ideal.map_le_iff_le_comap.mpr fun r (hr : ¬ IsUnit r)
             (hu : IsUnit (localActEquiv hf act g⁻¹ r)) =>
           hr (Eq.mp (congrArg IsUnit ((localActEquiv hf act g⁻¹).symm_apply_apply r))
             (hu.map (localActEquiv hf act g⁻¹).symm))) d
         ((Ideal.map_pow (localAct hf act g⁻¹) (localMaxIdeal f hf) d).le
           (Ideal.mem_map_of_mem (localAct hf act g⁻¹) hs)))⟩⟩

/-- The top local cohomology `H^n_0(V, ω_V⁻¹) ≃ Hom_R(Hom_R(ω_{V, 0}⁻¹, ω_{V, 0}), E_R(k))` of
the inverse canonical module at the isolated Gorenstein singularity `0 ∈ V(f)` (via Grothendieck
local duality), as an `R`-module with its canonical induced semilinear `G`-action. -/
abbrev LocalCohomologyAnticanonical {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : IsIsolatedHypersurfaceSing f) : Type :=
  BicanonicalModule f hf →ₗ[LocalRingAtOrigin f hf] InjectiveHullAtOrigin f hf

/-- Induced semilinear left action of `G = ℤ/mℤ` on `H^n_0(V, ω_V⁻¹)`. -/
noncomputable def localCohomologyAct {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : IsIsolatedHypersurfaceSing f) (act : CyclicHypersurfaceAction m f) (g : CyclicGroup m)
    (η : LocalCohomologyAnticanonical f hf) : LocalCohomologyAnticanonical f hf where
  toFun ψ := injectiveHullAct hf act g (η (bicanonicalAct hf act g⁻¹ ψ))
  map_add' ψ₁ ψ₂ :=
    (congrArg (fun x => injectiveHullAct hf act g (η x))
      (LinearMap.ext fun φ =>
        (congrArg ((residueChar act g⁻¹ : ℂ) • ·)
          (map_add (localAct hf act g⁻¹) (ψ₁ (anticanonicalAct hf act g⁻¹⁻¹ φ))
            (ψ₂ (anticanonicalAct hf act g⁻¹⁻¹ φ)))).trans
          (smul_add _ _ _))).trans
      ((congrArg (injectiveHullAct hf act g)
        (η.map_add (bicanonicalAct hf act g⁻¹ ψ₁) (bicanonicalAct hf act g⁻¹ ψ₂))).trans
        (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
           | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
         extH _ _ (LinearMap.ext fun _ => rfl)))
  map_smul' r ψ :=
    (congrArg (fun x => injectiveHullAct hf act g (η x))
      (LinearMap.ext fun φ =>
        (congrArg ((residueChar act g⁻¹ : ℂ) • ·)
          (map_mul (localAct hf act g⁻¹) r (ψ (anticanonicalAct hf act g⁻¹⁻¹ φ)))).trans
          (Algebra.mul_smul_comm (residueChar act g⁻¹ : ℂ)
            (localAct hf act g⁻¹ r) _).symm)).trans
      ((congrArg (injectiveHullAct hf act g)
        (η.map_smul (localAct hf act g⁻¹ r) (bicanonicalAct hf act g⁻¹ ψ))).trans
        (let extH : ∀ (x y : InjectiveHullAtOrigin f hf), x.1 = y.1 → x = y
           | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
         extH _ _ (LinearMap.ext fun s =>
           congrArg (η (bicanonicalAct hf act g⁻¹ ψ)).1
             (map_mul (localAct hf act g⁻¹) r s).symm)))

/-- The `G`-invariant part `H' := H^n_0(V, ω_V⁻¹)^G`. -/
def anticanonicalInvariants {n m : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : IsIsolatedHypersurfaceSing f) (act : CyclicHypersurfaceAction m f) :
    Set (LocalCohomologyAnticanonical f hf) :=
  {η | ∀ g : CyclicGroup m, localCohomologyAct hf act g η = η}

/-- For every isolated rational hypersurface singularity `0 ∈ V = (f = 0) ⊂ ℂ^{n+1}` of dimension
`n ≥ 1` and every cyclic group `G = ℤ/mℤ` (`m ≥ 1`) acting linearly on `V` freely outside the
origin with nonzero `G`-invariant local cohomology `H' = H^n_0(V, ω_V⁻¹)^G ≠ 0`, does `H'` contain
an `R`-submodule `N` of `H^n_0(V, ω_V⁻¹)` isomorphic over `R = O_{V, 0}` to the residue field
`R / 𝔪`? -/
theorem main :
    ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      ∀ (f : MvPolynomial (Fin (n + 1)) ℂ) (hf : IsIsolatedHypersurfaceSing f),
        IsRationalHypersurfaceSing f →
        ∀ (act : CyclicHypersurfaceAction m f),
          (∃ η ∈ anticanonicalInvariants hf act, η ≠ 0) →
          ContainsResidueSubmodule (LocalRingAtOrigin f hf)
            (anticanonicalInvariants hf act) := by
  sorry

end OMA.S_mo_87319
