import OMAStatements.S_mo_417299
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sheaves.MayerVietoris
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Disproof of MathOverflow 417299

We construct an affine, Noetherian, integral scheme `X = Spec A` of characteristic zero — a
rational curve with two ordinary nodes obtained from `𝔸¹_ℚ = Spec ℚ[t]` by identifying `0` with
`1` and `2` with `3` — flat over the Noetherian integral characteristic-zero base `S = Spec ℚ`,
together with a line bundle (rank-`1` locally free `𝒪_X`-module) `ℰ = M̃` where
`M = { f ∈ ℚ[t] | f(0) = -f(1) ∧ f(2) = -f(3) }` and an explicit `𝒪_S`-linear algebraic
connection `∇ : ℰ → Ω¹_{X/S} ⊗_{𝒪_X} ℰ` restricting to ordinary differentiation `d/dt`.

Because any horizontal section on a connected open is constant in `ℚ` and the anti-periodic
gluing `f(0) = -f(1)` (resp. `f(2) = -f(3)`) kills nonzero constants at each node, covering `X`
by two basic affine opens `U₁ = D(q₁)` and `U₂ = D(q₂)` that separate the two nodes gives
`ℰ^∇(U₁) = 0` and `ℰ^∇(U₂) = 0`, whereas `U₁ ∩ U₂ = D(q₁ q₂)` avoids both nodes and carries a
nonzero horizontal section `s₀` corresponding to the constant `1`. By the Mayer–Vietoris exact
sequence in Zariski sheaf cohomology, the connecting homomorphism
`δ : H⁰(U₁ ∩ U₂, ℰ^∇) → H¹(X, ℰ^∇)` is injective, hence `H¹(X, ℰ^∇)` is nontrivial.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial TopologicalSpace

namespace Mo417299Proof

noncomputable section

/-! ## 1. The two-node coordinate ring `A` and rank-1 module `M` -/

def nodeRing : Subalgebra ℚ ℚ[X] where
  carrier := { f | f.eval 0 = f.eval 1 ∧ f.eval 2 = f.eval 3 }
  mul_mem' {a b} ha hb := by simp [eval_mul, ha.1, ha.2, hb.1, hb.2]
  add_mem' {a b} ha hb := by simp [eval_add, ha.1, ha.2, hb.1, hb.2]
  algebraMap_mem' r := by simp

abbrev A : Type := nodeRing

lemma mem_nodeRing {f : ℚ[X]} (h1 : f.eval 0 = f.eval 1) (h2 : f.eval 2 = f.eval 3) :
    f ∈ nodeRing := ⟨h1, h2⟩

def pPoly : ℚ[X] := X * (X - 1) * (X - 2) * (X - 3)

def pA : A := ⟨pPoly, mem_nodeRing (by norm_num [pPoly]) (by norm_num [pPoly])⟩

lemma pPoly_monic : pPoly.Monic :=
  (((monic_X.mul (monic_X_sub_C 1)).mul (monic_X_sub_C 2)).mul (monic_X_sub_C 3))

lemma pPoly_natDegree : pPoly.natDegree = 4 := by
  have h : pPoly = X ^ 4 - C 6 * X ^ 3 + C 11 * X ^ 2 - C 6 * X := by
    simp only [pPoly, map_ofNat]; ring
  rw [h]
  compute_degree!

instance isNoetherianRing_A : IsNoetherianRing A := by
  let P : Subalgebra ℚ ℚ[X] := Algebra.adjoin ℚ ({pPoly} : Set ℚ[X])
  have hpP : pPoly ∈ P := Algebra.subset_adjoin rfl
  have hPle : P ≤ nodeRing := Algebra.adjoin_le (by rintro _ rfl; exact pA.2)
  have : IsNoetherianRing P :=
    isNoetherianRing_of_surjective ℚ[X] P (Polynomial.aeval (⟨pPoly, hpP⟩ : P)).toRingHom
      fun ⟨f, hf⟩ => Algebra.adjoin_induction
        (fun x hx => ⟨X, Subtype.ext (by
          rcases Set.mem_singleton_iff.mp hx with rfl
          change (aeval (⟨pPoly, hpP⟩ : P) X).1 = pPoly
          rw [aeval_X])⟩)
        (fun r => ⟨C r, Subtype.ext (by
          change (aeval (⟨pPoly, hpP⟩ : P) (C r)).1 = algebraMap ℚ ℚ[X] r
          rw [aeval_C]; rfl)⟩)
        (fun _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ => ⟨p₁ + p₂, by
          change aeval (⟨pPoly, hpP⟩ : P) (p₁ + p₂) = _
          rw [map_add]; exact Subtype.ext (by
            have e1 := congrArg Subtype.val hp₁
            have e2 := congrArg Subtype.val hp₂
            exact congrArg₂ (· + ·) e1 e2)⟩)
        (fun _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ => ⟨p₁ * p₂, by
          change aeval (⟨pPoly, hpP⟩ : P) (p₁ * p₂) = _
          rw [map_mul]; exact Subtype.ext (by
            have e1 := congrArg Subtype.val hp₁
            have e2 := congrArg Subtype.val hp₂
            exact congrArg₂ (· * ·) e1 e2)⟩)
        hf
  let S : Finset ℚ[X] := (Finset.range 4).image fun i : ℕ => (X : ℚ[X]) ^ i
  have hspan : ∀ n : ℕ, ∀ f : ℚ[X], f.natDegree = n → f ∈ Submodule.span P (S : Set ℚ[X]) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hn
      by_cases hlt : f.natDegree < 4
      · have hsum : f = ∑ i ∈ Finset.range 4, C (f.coeff i) * X ^ i := by
          ext k
          simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
          by_cases hk : k < 4
          · rw [Finset.sum_eq_single k (fun b _ hb => if_neg hb.symm)
              (fun h => absurd (Finset.mem_range.mpr hk) h), if_pos rfl]
          · rw [Finset.sum_eq_zero fun b hb =>
              if_neg (by have := Finset.mem_range.mp hb; omega)]
            exact coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hsum]
        refine Submodule.sum_mem _ fun i hi => ?_
        have hsm : C (f.coeff i) * (X : ℚ[X]) ^ i =
            (algebraMap ℚ P (f.coeff i)) • (X : ℚ[X]) ^ i := rfl
        rw [hsm]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
      · have hf0 : f ≠ 0 := by rintro rfl; simp at hlt
        let q : ℚ[X] := C f.leadingCoeff * X ^ (n - 4)
        let r : ℚ[X] := f - pPoly * q
        have hlc0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
        have hqdeg : q.natDegree = n - 4 := natDegree_C_mul_X_pow (n - 4) f.leadingCoeff hlc0
        have hq0 : q ≠ 0 := mul_ne_zero (C_ne_zero.mpr hlc0) (pow_ne_zero _ X_ne_zero)
        have hqp : (pPoly * q).natDegree = n := by
          rw [natDegree_mul pPoly_monic.ne_zero hq0, pPoly_natDegree, hqdeg]; omega
        have hlc : (pPoly * q).leadingCoeff = f.leadingCoeff := by
          rw [leadingCoeff_mul, pPoly_monic.leadingCoeff, one_mul, leadingCoeff_C_mul_X_pow]
        have hr_mem : r ∈ Submodule.span P (S : Set ℚ[X]) := by
          by_cases hr0 : r = 0
          · simp [hr0]
          · have hdeg_eq : f.degree = (pPoly * q).degree := by
              rw [degree_eq_natDegree hf0,
                degree_eq_natDegree (mul_ne_zero pPoly_monic.ne_zero hq0), hqp, hn]
            have hrlt : r.natDegree < f.natDegree :=
              natDegree_lt_natDegree hr0 (degree_sub_lt_left hdeg_eq hf0 hlc.symm)
            exact ih r.natDegree (hn ▸ hrlt) r rfl
        have hq_mem : q ∈ Submodule.span P (S : Set ℚ[X]) :=
          ih q.natDegree (by omega) q rfl
        have hfeq : f = r + (⟨pPoly, hpP⟩ : P) • q := by
          change f = (f - pPoly * q) + pPoly * q; ring
        rw [hfeq]
        exact Submodule.add_mem _ hr_mem (Submodule.smul_mem _ _ hq_mem)
  have : Module.Finite P ℚ[X] := ⟨⟨S, eq_top_iff.mpr fun f _ => hspan f.natDegree f rfl⟩⟩
  have : IsNoetherian P ℚ[X] := inferInstance
  let mapPA : P →+* A := Subalgebra.inclusion hPle
  letI : Module P A := mapPA.toAlgebra.toModule
  let incl : A →ₗ[P] ℚ[X] :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnoeth : IsNoetherian P A := isNoetherian_of_injective incl Subtype.val_injective
  refine ⟨fun I => ?_⟩
  let IP : Submodule P A :=
    { carrier := I
      add_mem' := I.add_mem
      zero_mem' := I.zero_mem
      smul_mem' := fun r {x} hx => Ideal.mul_mem_left I (mapPA r) hx }
  obtain ⟨T, hT⟩ := hnoeth.noetherian IP
  refine ⟨T, le_antisymm (Ideal.span_le.mpr fun x hx => ?_) fun x hx => ?_⟩
  · have : x ∈ IP := hT ▸ Submodule.subset_span hx; exact this
  · have hxP : x ∈ Submodule.span P (T : Set A) := hT.symm ▸ hx
    refine Submodule.span_induction (fun y hy => Ideal.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ => Submodule.add_mem _)
      (fun r y _ hy => Ideal.mul_mem_left _ (mapPA r) hy) hxP

def nodeMod : Submodule A ℚ[X] where
  carrier := { f | f.eval 0 = -f.eval 1 ∧ f.eval 2 = -f.eval 3 }
  add_mem' {a b} ha hb := by simp [eval_add, ha.1, ha.2, hb.1, hb.2]; constructor <;> ring
  zero_mem' := by simp
  smul_mem' r {f} hf := by
    change (r.1 * f).eval 0 = -(r.1 * f).eval 1 ∧ (r.1 * f).eval 2 = -(r.1 * f).eval 3
    simp only [eval_mul, r.2.1, r.2.2, hf.1, hf.2]
    exact ⟨by ring, by ring⟩

lemma mem_nodeMod {f : ℚ[X]} (h1 : f.eval 0 = -f.eval 1) (h2 : f.eval 2 = -f.eval 3) :
    f ∈ nodeMod := ⟨h1, h2⟩

abbrev M : Type := nodeMod

def mulM (f g : M) : A :=
  ⟨f.1 * g.1, mem_nodeRing
    (by simp [eval_mul, f.2.1, g.2.1])
    (by simp [eval_mul, f.2.2, g.2.2])⟩

lemma mulM_smul_left (a : A) (f g : M) : mulM (a • f) g = a * mulM f g :=
  Subtype.ext (mul_assoc a.1 f.1 g.1)

lemma mulM_add_left (f₁ f₂ g : M) : mulM (f₁ + f₂) g = mulM f₁ g + mulM f₂ g :=
  Subtype.ext (add_mul f₁.1 f₂.1 g.1)

lemma mulM_smul_self (f g : M) : mulM f g • g = mulM g g • f :=
  Subtype.ext (by change (f.1 * g.1) * g.1 = (g.1 * g.1) * f.1; ring)

def g₁ : M :=
  ⟨C 1 + C (-20 / 3 : ℚ) * X + C 6 * X ^ 2 + C (-4 / 3 : ℚ) * X ^ 3,
    mem_nodeMod (by norm_num) (by norm_num)⟩

def g₂ : M := ⟨pPoly, mem_nodeMod (by norm_num [pPoly]) (by norm_num [pPoly])⟩

def a₁ : A := mulM g₁ g₁
def a₂ : A := mulM g₂ g₂

lemma a₂_eq_pA_sq : a₂ = pA ^ 2 := Subtype.ext (by change pPoly * pPoly = pPoly ^ 2; ring)

def u₁ : A :=
  ⟨C (1 : ℚ) + C (40 / 3 : ℚ) * X + C (364 / 3 : ℚ) * X ^ 2 + C (-19976 / 27 : ℚ) * X ^ 3 +
    C (128140 / 81 : ℚ) * X ^ 4 + C (-5456 / 3 : ℚ) * X ^ 5 + C (34352 / 27 : ℚ) * X ^ 6 +
    C (-5056 / 9 : ℚ) * X ^ 7 + C (4144 / 27 : ℚ) * X ^ 8 + C (-640 / 27 : ℚ) * X ^ 9 +
    C (128 / 81 : ℚ) * X ^ 10, mem_nodeRing (by norm_num) (by norm_num)⟩

def u₂ : A :=
  ⟨C (11392 / 243 : ℚ) * X + C (-223936 / 729 : ℚ) * X ^ 2 + C (18304 / 27 : ℚ) * X ^ 3 +
    C (-60224 / 81 : ℚ) * X ^ 4 + C (12544 / 27 : ℚ) * X ^ 5 + C (-41216 / 243 : ℚ) * X ^ 6 +
    C (8192 / 243 : ℚ) * X ^ 7 + C (-2048 / 729 : ℚ) * X ^ 8,
    mem_nodeRing (by norm_num) (by norm_num)⟩

lemma bezout_a : u₁ * a₁ + u₂ * a₂ = 1 := by
  apply Subtype.ext
  change u₁.1 * (g₁.1 * g₁.1) + u₂.1 * (pPoly * pPoly) = 1
  apply Polynomial.funext; intro x
  simp only [u₁, u₂, g₁, pPoly, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
    eval_one, eval_ofNat]
  ring

def w₁ : A := u₁ ^ 3 * a₁ + 3 * u₁ ^ 2 * u₂ * a₂
def w₂ : A := 3 * u₁ * u₂ ^ 2 * a₁ + u₂ ^ 3 * a₂

lemma bezout_w : w₁ * a₁ ^ 2 + w₂ * a₂ ^ 2 = 1 := by
  have h : w₁ * a₁ ^ 2 + w₂ * a₂ ^ 2 = (u₁ * a₁ + u₂ * a₂) ^ 3 := by simp only [w₁, w₂]; ring
  rw [h, bezout_a, one_pow]

lemma decomp_M (f : M) : (u₁ * mulM f g₁) • g₁ + (u₂ * mulM f g₂) • g₂ = f := by
  rw [mul_smul, mul_smul, mulM_smul_self, mulM_smul_self, ← mul_smul, ← mul_smul, ← add_smul]
  change (u₁ * a₁ + u₂ * a₂) • f = f
  rw [bezout_a, one_smul]

def splitIn : M →ₗ[A] A × A where
  toFun f := (mulM f g₁, mulM f g₂)
  map_add' f₁ f₂ := Prod.ext (mulM_add_left f₁ f₂ g₁) (mulM_add_left f₁ f₂ g₂)
  map_smul' a f := Prod.ext (mulM_smul_left a f g₁) (mulM_smul_left a f g₂)

def splitOut : A × A →ₗ[A] M where
  toFun xy := (u₁ * xy.1) • g₁ + (u₂ * xy.2) • g₂
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, mul_add, add_smul]; abel
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add, ← mul_smul]
    congr 2 <;> ring

lemma splitOut_splitIn : splitOut.comp splitIn = LinearMap.id :=
  LinearMap.ext decomp_M

def mulGLinear (g : M) : M →ₗ[A] A where
  toFun f := mulM f g
  map_add' f₁ f₂ := mulM_add_left f₁ f₂ g
  map_smul' a f := mulM_smul_left a f g

def smulGLinear (g : M) : A →ₗ[A] M where
  toFun a := a • g
  map_add' x y := add_smul x y g
  map_smul' a x := mul_smul a x g

/-! ## 2. Scheme `X = Spec A`, base `S = Spec ℚ`, and rank-1 locally free sheaf `ℰ` -/

abbrev ACat : CommRingCat.{0} := CommRingCat.of A
abbrev AMod : ModuleCat.{0} ACat := ModuleCat.of ACat A
abbrev MMod : ModuleCat.{0} ACat := ModuleCat.of ACat M
abbrev XSch : Scheme.{0} := Spec ACat
abbrev SSch : Scheme.{0} := Spec (CommRingCat.of ℚ)
abbrev πMor : XSch ⟶ SSch := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
abbrev ℰMod : XSch.Modules := AlgebraicGeometry.tilde MMod

def mulGHom (g : M) : MMod ⟶ AMod := ModuleCat.ofHom (R := ACat) (mulGLinear g)
def smulGHom (g : M) : AMod ⟶ MMod := ModuleCat.ofHom (R := ACat) (smulGLinear g)
def lsmulHom (N : ModuleCat.{0} ACat) (a : A) : N ⟶ N :=
  ModuleCat.ofHom (R := ACat) (LinearMap.lsmul ACat N a)

instance : Flat πMor :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

lemma charZero_X : OMA.S_mo_417299.IsCharZeroScheme XSch := fun n hn => by
  let f : ℚ →+* Γ(XSch, ⊤) := (Scheme.ΓSpecIso ACat).inv.hom.comp (algebraMap ℚ A)
  rw [(map_natCast f n).symm]
  exact (IsUnit.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn)).map f

lemma charZero_S : OMA.S_mo_417299.IsCharZeroScheme SSch := fun n hn => by
  let f : ℚ →+* Γ(SSch, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom
  rw [(map_natCast f n).symm]
  exact (IsUnit.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn)).map f

def basicOpenX (a : A) : XSch.Opens := PrimeSpectrum.basicOpen (R := ACat) a

def toOpenA (U : XSch.Opens) : A →+* Γ(XSch, U) :=
  (XSch.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp (Scheme.ΓSpecIso ACat).inv.hom

lemma toOpenA_res {U U' : XSch.Opens} (h : U' ≤ U) (a : A) :
    (XSch.presheaf.map (homOfLE h).op).hom (toOpenA U a) = toOpenA U' a := by
  simp only [toOpenA, RingHom.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

lemma toOpenA_eq_openAlgebra (U : XSch.Opens) (a : A) :
    toOpenA U a = @algebraMap A Γ(XSch, U) _ _ (StructureSheaf.openAlgebra ACat (op U)) a :=
  rfl

lemma isUnit_on_le_basicOpen {a : A} {U : XSch.Opens} (hU : U ≤ basicOpenX a) :
    IsUnit (toOpenA U a) := by
  rw [← toOpenA_res hU a]
  let B₀ := ((Spec.structureSheaf ACat).obj.obj (op (PrimeSpectrum.basicOpen (a : ACat))) : Type)
  letI : CommRing B₀ := inferInstanceAs
    (CommRing ((Spec.structureSheaf ACat).obj.obj (op (PrimeSpectrum.basicOpen (a : ACat)))))
  letI : Algebra ACat B₀ :=
    StructureSheaf.openAlgebra ACat (op (PrimeSpectrum.basicOpen (a : ACat)))
  have : IsLocalization.Away (a : ACat) B₀ :=
    StructureSheaf.IsLocalization.to_basicOpen ACat (a : ACat)
  have hu : IsUnit (toOpenA (basicOpenX a) a) :=
    IsLocalization.Away.algebraMap_isUnit (S := B₀) (a : ACat)
  exact hu.map (XSch.presheaf.map (homOfLE hU).op).hom

lemma tilde_mul_smul (g : M) :
    AlgebraicGeometry.tilde.map (smulGHom g) ≫ AlgebraicGeometry.tilde.map (mulGHom g) =
      AlgebraicGeometry.tilde.map (lsmulHom AMod (mulM g g)) := by
  rw [← AlgebraicGeometry.tilde.map_comp]; congr 1
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
  change mulM (r • g) g = mulM g g * r
  rw [mulM_smul_left, mul_comm]

lemma tilde_smul_mul (g : M) :
    AlgebraicGeometry.tilde.map (mulGHom g) ≫ AlgebraicGeometry.tilde.map (smulGHom g) =
      AlgebraicGeometry.tilde.map (lsmulHom MMod (mulM g g)) := by
  rw [← AlgebraicGeometry.tilde.map_comp]; congr 1
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
  exact mulM_smul_self f g

lemma tilde_toOpen_loc (N : ModuleCat.{0} ACat) (r : ACat) :
    IsLocalizedModule (Submonoid.powers r)
      (AlgebraicGeometry.tilde.toOpen N (PrimeSpectrum.basicOpen r)).hom :=
  IsLocalizedModule.of_linearEquiv (Submonoid.powers r)
    (StructureSheaf.toOpenₗ ACat N (PrimeSpectrum.basicOpen r))
    ((AlgebraicGeometry.tilde.modulesSpecToSheafIso N).app
      (op (PrimeSpectrum.basicOpen r))).toLinearEquiv.symm

lemma tilde_lsmul_app (N : ModuleCat.{0} ACat) (a : A) (U : XSch.Opens)
    (x : (AlgebraicGeometry.tilde N).val.obj (op U)) :
    letI : Module Γ(XSch, U) ((AlgebraicGeometry.tilde N).val.obj (op U)) :=
      OMA.S_mo_417299.secModule (AlgebraicGeometry.tilde N) U
    ((AlgebraicGeometry.tilde.map (lsmulHom N a)).val.app (op U)).hom x =
      toOpenA U a • x := by
  let ℱ : XSch.Modules := AlgebraicGeometry.tilde N
  letI : Module Γ(XSch, U) (ℱ.val.obj (op U)) := OMA.S_mo_417299.secModule ℱ U
  let η : ℱ ⟶ ℱ := AlgebraicGeometry.tilde.map (lsmulHom N a)
  have hbasic : ∀ (r : ACat) (z : ℱ.val.obj (op (PrimeSpectrum.basicOpen r))),
      letI : Module Γ(XSch, PrimeSpectrum.basicOpen r)
        (ℱ.val.obj (op (PrimeSpectrum.basicOpen r))) :=
        OMA.S_mo_417299.secModule ℱ (PrimeSpectrum.basicOpen r)
      (η.val.app (op (PrimeSpectrum.basicOpen r))).hom z =
        toOpenA (PrimeSpectrum.basicOpen r) a • z := fun r z => by
    let Ur : XSch.Opens := PrimeSpectrum.basicOpen r
    letI : Module Γ(XSch, Ur) (ℱ.val.obj (op Ur)) := OMA.S_mo_417299.secModule ℱ Ur
    let ι := AlgebraicGeometry.tilde.toOpen N Ur
    have hloc : IsLocalizedModule (Submonoid.powers r) ι.hom :=
      IsLocalizedModule.of_linearEquiv (Submonoid.powers r)
        (StructureSheaf.toOpenₗ ACat N (PrimeSpectrum.basicOpen r))
        ((AlgebraicGeometry.tilde.modulesSpecToSheafIso N).app
          (op (PrimeSpectrum.basicOpen r))).toLinearEquiv.symm
    obtain ⟨⟨n, s⟩, hnk⟩ := IsLocalizedModule.mk'_surjective (Submonoid.powers r) ι.hom z
    obtain ⟨k, hsk⟩ := s.2
    have hspec : toOpenA Ur (r ^ k) • z = ι.hom n := by
      have hs : s • IsLocalizedModule.mk' ι.hom n s = ι.hom n :=
        IsLocalizedModule.mk'_cancel' (S := Submonoid.powers r) ι.hom n s
      have hnk' : IsLocalizedModule.mk' ι.hom n s = z := hnk
      rw [hnk'] at hs
      have hs' : toOpenA Ur s.1 • z = ι.hom n := hs
      have hsk' : r ^ k = s.1 := hsk
      rwa [← hsk'] at hs'
    have hur : IsUnit (toOpenA Ur (r ^ k)) := by
      rw [map_pow]
      exact (isUnit_on_le_basicOpen (a := r) (le_rfl : Ur ≤ basicOpenX r)).pow k
    have hinj : ∀ w₁ w₂ : ℱ.val.obj (op Ur),
        toOpenA Ur (r ^ k) • w₁ = toOpenA Ur (r ^ k) • w₂ → w₁ = w₂ :=
      fun w₁ w₂ hw => by
        calc w₁ = (↑hur.unit⁻¹ : Γ(XSch, Ur)) • (toOpenA Ur (r ^ k) • w₁) := by
              rw [← mul_smul, hur.val_inv_mul, one_smul]
          _ = (↑hur.unit⁻¹ : Γ(XSch, Ur)) • (toOpenA Ur (r ^ k) • w₂) := by rw [hw]
          _ = w₂ := by rw [← mul_smul, hur.val_inv_mul, one_smul]
    apply hinj
    have hlhs : toOpenA Ur (r ^ k) • (η.val.app (op Ur)).hom z = ι.hom (a • n) := by
      have hmap : (η.val.app (op Ur)).hom (toOpenA Ur (r ^ k) • z) =
          toOpenA Ur (r ^ k) • (η.val.app (op Ur)).hom z :=
        (η.val.app (op Ur)).hom.map_smul (toOpenA Ur (r ^ k)) z
      rw [← hmap, hspec]
      exact congrArg (fun m => m.hom n)
        (AlgebraicGeometry.tilde.toOpen_map_app (lsmulHom N a) Ur)
    have hrhs : toOpenA Ur (r ^ k) • (toOpenA Ur a • z) = ι.hom (a • n) := by
      let n' : ℱ.val.obj (op Ur) := ι.hom n
      have hsm : toOpenA Ur a • n' = (a : ACat) • ι.hom n := rfl
      rw [← mul_smul, mul_comm, mul_smul, hspec]
      exact hsm.trans (ι.hom.map_smul a n).symm
    exact hlhs.trans hrhs.symm
  refine TopCat.Presheaf.IsSheaf.section_ext ℱ.isSheaf fun p hp => ?_
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hpr, hrU : PrimeSpectrum.basicOpen r ≤ U⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp U.2
  refine ⟨PrimeSpectrum.basicOpen r, hrU, hpr, ?_⟩
  letI : Module Γ(XSch, PrimeSpectrum.basicOpen r)
      (ℱ.val.obj (op (PrimeSpectrum.basicOpen r))) :=
    OMA.S_mo_417299.secModule ℱ (PrimeSpectrum.basicOpen r)
  have hn1 : (ℱ.val.map (homOfLE hrU).op).hom ((η.val.app (op U)).hom x) =
      (η.val.app (op (PrimeSpectrum.basicOpen r))).hom ((ℱ.val.map (homOfLE hrU).op).hom x) :=
    (congrArg (fun m => m.hom x) (η.val.naturality (homOfLE hrU).op)).symm
  let xr : ℱ.val.obj (op (PrimeSpectrum.basicOpen r)) := (ℱ.val.map (homOfLE hrU).op).hom x
  let rr : Γ(XSch, PrimeSpectrum.basicOpen r) :=
    (XSch.presheaf.map (homOfLE hrU).op).hom (toOpenA U a)
  have hmr : (ℱ.val.map (homOfLE hrU).op).hom (toOpenA U a • x) = rr • xr :=
    PresheafOfModules.map_smul ℱ.val (homOfLE hrU).op (toOpenA U a) x
  have hrr : rr = toOpenA (PrimeSpectrum.basicOpen r) a := toOpenA_res hrU a
  have hn2 : (ℱ.val.map (homOfLE hrU).op).hom (toOpenA U a • x) =
      toOpenA (PrimeSpectrum.basicOpen r) a • xr :=
    hmr.trans (congrArg (· • xr) hrr)
  exact hn1.trans ((hbasic r xr).trans hn2.symm)

lemma isIso_over_lsmul (N : ModuleCat.{0} ACat) (a : A) :
    IsIso ((SheafOfModules.overFunctor.{0} XSch.ringCatSheaf (basicOpenX a)).map
      (AlgebraicGeometry.tilde.map (lsmulHom N a))) := by
  let ℱ : XSch.Modules := AlgebraicGeometry.tilde N
  let U₀ := basicOpenX a
  let R₀ := XSch.ringCatSheaf.over U₀
  let ℱ₀ : SheafOfModules.{0} R₀ := ℱ.over U₀
  let η : ℱ₀ ⟶ ℱ₀ :=
    (SheafOfModules.overFunctor.{0} XSch.ringCatSheaf U₀).map
      (AlgebraicGeometry.tilde.map (lsmulHom N a))
  let smulInvFun (W : (Over U₀)ᵒᵖ) (x : ℱ.val.obj (op W.unop.left)) :
      ℱ.val.obj (op W.unop.left) :=
    letI : Module Γ(XSch, W.unop.left) (ℱ.val.obj (op W.unop.left)) :=
      OMA.S_mo_417299.secModule ℱ W.unop.left
    let hu := isUnit_on_le_basicOpen (a := a) (leOfHom W.unop.hom)
    (↑hu.unit⁻¹ : Γ(XSch, W.unop.left)) • x
  let ξapp : ∀ W : (Over U₀)ᵒᵖ, ℱ₀.val.obj W ⟶ ℱ₀.val.obj W := fun W =>
    letI : Module (R₀.obj.obj W) (ℱ₀.val.obj W) := (ℱ₀.val.obj W).isModule
    ModuleCat.ofHom (R := R₀.obj.obj W) (X := ℱ₀.val.obj W) (Y := ℱ₀.val.obj W)
      { toFun := fun x => smulInvFun W x
        map_add' := fun x y => by
          letI : Module Γ(XSch, W.unop.left) (ℱ.val.obj (op W.unop.left)) :=
            OMA.S_mo_417299.secModule ℱ W.unop.left
          let hu := isUnit_on_le_basicOpen (a := a) (leOfHom W.unop.hom)
          let x' : ℱ.val.obj (op W.unop.left) := x
          let y' : ℱ.val.obj (op W.unop.left) := y
          exact smul_add (↑hu.unit⁻¹ : Γ(XSch, W.unop.left)) x' y'
        map_smul' := fun r x => by
          letI : Module (R₀.obj.obj W) (ℱ₀.val.obj W) := (ℱ₀.val.obj W).isModule
          letI : Module Γ(XSch, W.unop.left) (ℱ.val.obj (op W.unop.left)) :=
            OMA.S_mo_417299.secModule ℱ W.unop.left
          let hu := isUnit_on_le_basicOpen (a := a) (leOfHom W.unop.hom)
          let uInv : Γ(XSch, W.unop.left) := ↑hu.unit⁻¹
          let r' : Γ(XSch, W.unop.left) := r
          let x' : ℱ.val.obj (op W.unop.left) := x
          let fx : ℱ₀.val.obj W := smulInvFun W x
          have hl : smulInvFun W (r • x) = uInv • (r' • x') := rfl
          have hr : (RingHom.id (R₀.obj.obj W) r) • fx = r' • (uInv • x') := rfl
          change smulInvFun W (r • x) = (RingHom.id (R₀.obj.obj W) r) • fx
          rw [hl, hr, ← mul_smul, ← mul_smul, mul_comm] }
  let ξ : ℱ₀ ⟶ ℱ₀ :=
    { val :=
        { app := ξapp
          naturality := fun {W₁ W₂} k => by
            letI : Module Γ(XSch, W₁.unop.left) (ℱ.val.obj (op W₁.unop.left)) :=
              OMA.S_mo_417299.secModule ℱ W₁.unop.left
            letI : Module Γ(XSch, W₂.unop.left) (ℱ.val.obj (op W₂.unop.left)) :=
              OMA.S_mo_417299.secModule ℱ W₂.unop.left
            have hu1 := isUnit_on_le_basicOpen (a := a) (leOfHom W₁.unop.hom)
            have hu2 := isUnit_on_le_basicOpen (a := a) (leOfHom W₂.unop.hom)
            have hinv : (XSch.presheaf.map (homOfLE (leOfHom k.unop.left)).op).hom
                (↑hu1.unit⁻¹ : Γ(XSch, W₁.unop.left)) =
                (↑hu2.unit⁻¹ : Γ(XSch, W₂.unop.left)) := by
              apply hu2.mul_left_cancel
              rw [hu2.mul_val_inv, ← toOpenA_res (leOfHom k.unop.left) a, ← map_mul,
                hu1.mul_val_inv, map_one]
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
            let z₁ : ℱ.val.obj (op W₁.unop.left) := z
            let z₂ : ℱ.val.obj (op W₂.unop.left) := (ℱ.val.map k.unop.left.op).hom z₁
            have hl : (((ModuleCat.restrictScalars (R₀.obj.map k).hom).map (ξapp W₂)).hom
                ((ℱ₀.val.map k).hom z)) = (↑hu2.unit⁻¹ : Γ(XSch, W₂.unop.left)) • z₂ := rfl
            have hr : (ℱ₀.val.map k).hom ((ξapp W₁).hom z) =
                (ℱ.val.map k.unop.left.op).hom ((↑hu1.unit⁻¹ : Γ(XSch, W₁.unop.left)) • z₁) := rfl
            have hm : (ℱ.val.map k.unop.left.op).hom
                ((↑hu1.unit⁻¹ : Γ(XSch, W₁.unop.left)) • z₁) =
                (XSch.presheaf.map k.unop.left.op).hom (↑hu1.unit⁻¹ : Γ(XSch, W₁.unop.left)) • z₂ :=
              PresheafOfModules.map_smul ℱ.val k.unop.left.op
                (↑hu1.unit⁻¹ : Γ(XSch, W₁.unop.left)) z₁
            rw [hl, hr, hm]
            exact (congrArg (· • z₂) hinv).symm } }
  refine ⟨ξ, ?_, ?_⟩
  · ext W x
    letI : Module Γ(XSch, W.unop.left) (ℱ.val.obj (op W.unop.left)) :=
      OMA.S_mo_417299.secModule ℱ W.unop.left
    let x' : ℱ.val.obj (op W.unop.left) := x
    have hu := isUnit_on_le_basicOpen (a := a) (leOfHom W.unop.hom)
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply, SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id,
      LinearMap.id_apply]
    have hl : (ξ.val.app W).hom
        ((((SheafOfModules.overFunctor XSch.ringCatSheaf (basicOpenX a)).map
          (AlgebraicGeometry.tilde.map (lsmulHom N a))).val.app W).hom x) =
        (↑hu.unit⁻¹ : Γ(XSch, W.unop.left)) •
          ((AlgebraicGeometry.tilde.map (lsmulHom N a)).val.app (op W.unop.left)).hom x' := rfl
    rw [hl, tilde_lsmul_app, ← mul_smul, hu.val_inv_mul, one_smul]
  · ext W x
    letI : Module Γ(XSch, W.unop.left) (ℱ.val.obj (op W.unop.left)) :=
      OMA.S_mo_417299.secModule ℱ W.unop.left
    let x' : ℱ.val.obj (op W.unop.left) := x
    have hu := isUnit_on_le_basicOpen (a := a) (leOfHom W.unop.hom)
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply, SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id,
      LinearMap.id_apply]
    have hl : (((SheafOfModules.overFunctor XSch.ringCatSheaf (basicOpenX a)).map
          (AlgebraicGeometry.tilde.map (lsmulHom N a))).val.app W).hom ((ξ.val.app W).hom x) =
        ((AlgebraicGeometry.tilde.map (lsmulHom N a)).val.app (op W.unop.left)).hom
          ((↑hu.unit⁻¹ : Γ(XSch, W.unop.left)) • x') := rfl
    rw [hl, tilde_lsmul_app, ← mul_smul, hu.mul_val_inv, one_smul]

def overUnitIso (g : M) :
    SheafOfModules.unit.{0} (XSch.ringCatSheaf.over (basicOpenX (mulM g g))) ≅
      ℰMod.over (basicOpenX (mulM g g)) := by
  let U₀ := basicOpenX (mulM g g)
  let F := SheafOfModules.overFunctor.{0} XSch.ringCatSheaf U₀
  let αo := F.map (AlgebraicGeometry.tilde.map (smulGHom g))
  let βo := F.map (AlgebraicGeometry.tilde.map (mulGHom g))
  have h1 : IsIso (αo ≫ βo) := by
    have h : αo ≫ βo = F.map (AlgebraicGeometry.tilde.map (lsmulHom AMod (mulM g g))) :=
      (F.map_comp _ _).symm.trans (congrArg F.map (tilde_mul_smul g))
    rw [h]; exact isIso_over_lsmul AMod (mulM g g)
  have h2 : IsIso (βo ≫ αo) := by
    have h : βo ≫ αo = F.map (AlgebraicGeometry.tilde.map (lsmulHom MMod (mulM g g))) :=
      (F.map_comp _ _).symm.trans (congrArg F.map (tilde_smul_mul g))
    rw [h]; exact isIso_over_lsmul MMod (mulM g g)
  let e1 := @asIso _ _ _ _ (αo ≫ βo) h1
  let e2 := @asIso _ _ _ _ (βo ≫ αo) h2
  exact
    { hom := αo
      inv := βo ≫ e1.inv
      hom_inv_id := by
        have he1 : (αo ≫ βo) ≫ e1.inv = 𝟙 _ := e1.hom_inv_id
        exact (Category.assoc αo βo e1.inv).symm.trans he1
      inv_hom_id := by
        have he2 : (βo ≫ αo) ≫ e2.inv = 𝟙 _ := e2.hom_inv_id
        have he1' : e1.inv ≫ (αo ≫ βo) = 𝟙 _ := e1.inv_hom_id
        have hba : Mono βo := ⟨fun f₁ f₂ hf => by
          calc f₁ = f₁ ≫ 𝟙 _ := (Category.comp_id f₁).symm
            _ = f₁ ≫ ((βo ≫ αo) ≫ e2.inv) := by rw [he2]
            _ = ((f₁ ≫ βo) ≫ αo) ≫ e2.inv := by simp only [Category.assoc]
            _ = ((f₂ ≫ βo) ≫ αo) ≫ e2.inv := by rw [hf]
            _ = f₂ ≫ ((βo ≫ αo) ≫ e2.inv) := by simp only [Category.assoc]
            _ = f₂ := by rw [he2, Category.comp_id]⟩
        rw [← cancel_mono βo]
        calc ((βo ≫ e1.inv) ≫ αo) ≫ βo
            = βo ≫ (e1.inv ≫ (αo ≫ βo)) := by simp only [Category.assoc]
          _ = βo := by rw [he1', Category.comp_id]
          _ = 𝟙 _ ≫ βo := (Category.id_comp βo).symm }

def freePUnitIsoOver (g : M) :
    let R₀ : Sheaf ((Opens.grothendieckTopology XSch).over (basicOpenX (mulM g g))) RingCat.{0} :=
      Sheaf.over (J := Opens.grothendieckTopology XSch) XSch.ringCatSheaf (basicOpenX (mulM g g))
    SheafOfModules.free (R := R₀) PUnit.{1} ≅ ℰMod.over (basicOpenX (mulM g g)) := by
  let U₀ := basicOpenX (mulM g g)
  let R₀ : Sheaf ((Opens.grothendieckTopology XSch).over U₀) RingCat.{0} :=
    Sheaf.over (J := Opens.grothendieckTopology XSch) XSch.ringCatSheaf U₀
  let ℱ₀ : SheafOfModules.{0} R₀ := ℰMod.over U₀
  let e : SheafOfModules.unit.{0} R₀ ≅ ℱ₀ := overUnitIso g
  let hc := SheafOfModules.isColimitFreeCofan (R := R₀) PUnit.{1}
  let cf := Cofan.mk ℱ₀ fun _ : PUnit.{1} => e.hom
  let d : SheafOfModules.free (R := R₀) PUnit.{1} ⟶ ℱ₀ := hc.desc cf
  let ι : SheafOfModules.unit.{0} R₀ ⟶ SheafOfModules.free (R := R₀) PUnit.{1} :=
    (SheafOfModules.freeCofan (R := R₀) PUnit.{1}).ι.app ⟨PUnit.unit⟩
  have hf : ι ≫ d = e.hom := hc.fac cf ⟨PUnit.unit⟩
  exact
    { hom := d
      inv := e.inv ≫ ι
      hom_inv_id := hc.hom_ext fun ⟨⟨⟩⟩ => by
        change ι ≫ (d ≫ (e.inv ≫ ι)) = ι ≫ 𝟙 _
        rw [← Category.assoc ι d, hf, ← Category.assoc e.hom e.inv, e.hom_inv_id,
          Category.id_comp, Category.comp_id]
      inv_hom_id := by
        rw [Category.assoc, hf, e.inv_hom_id] }

def localGenFor (g : M) : (ℰMod.over (basicOpenX (mulM g g))).GeneratingSections :=
  let U₀ := basicOpenX (mulM g g)
  let J₀ := (Opens.grothendieckTopology XSch).over U₀
  let R₀ : Sheaf J₀ RingCat.{0} :=
    Sheaf.over (J := Opens.grothendieckTopology XSch) XSch.ringCatSheaf U₀
  let e : SheafOfModules.free (R := R₀) PUnit.{1} ≅
      (show SheafOfModules.{0} R₀ from ℰMod.over U₀) := freePUnitIsoOver g
  { I := PUnit.{1}
    s := fun i => SheafOfModules.sectionsMap e.hom (SheafOfModules.freeSection (R := R₀) i)
    epi := by
      have hid : (SheafOfModules.free (R := R₀) PUnit.{1}).freeHomEquiv.symm
          (fun i : PUnit.{1} => SheafOfModules.freeSection (R := R₀) i) = 𝟙 _ :=
        SheafOfModules.free.generatingSections_π (R := R₀) PUnit.{1}
      have heq : (show SheafOfModules.{0} R₀ from ℰMod.over U₀).freeHomEquiv.symm
          (fun i : PUnit.{1} =>
            SheafOfModules.sectionsMap e.hom (SheafOfModules.freeSection (R := R₀) i)) = e.hom := by
        rw [← SheafOfModules.freeHomEquiv_symm_comp
          (fun i : PUnit.{1} => SheafOfModules.freeSection (R := R₀) i) e.hom,
          hid, Category.id_comp]
      rw [heq]; infer_instance }

lemma localGenFor_isIso (g : M) :
    let U₀ := basicOpenX (mulM g g)
    let J₀ := (Opens.grothendieckTopology XSch).over U₀
    let R₀ : Sheaf J₀ RingCat.{0} :=
      Sheaf.over (J := Opens.grothendieckTopology XSch) XSch.ringCatSheaf U₀
    IsIso (@SheafOfModules.GeneratingSections.π _ _ J₀ R₀ _ _ _ (localGenFor g)) := by
  intro U₀ J₀ R₀
  let e : SheafOfModules.free (R := R₀) PUnit.{1} ≅
      (show SheafOfModules.{0} R₀ from ℰMod.over U₀) := freePUnitIsoOver g
  have hid : (SheafOfModules.free (R := R₀) PUnit.{1}).freeHomEquiv.symm
      (fun i : PUnit.{1} => SheafOfModules.freeSection (R := R₀) i) = 𝟙 _ :=
    SheafOfModules.free.generatingSections_π (R := R₀) PUnit.{1}
  have heq : @SheafOfModules.GeneratingSections.π _ _ J₀ R₀ _ _ _ (localGenFor g) = e.hom := by
    change (show SheafOfModules.{0} R₀ from ℰMod.over U₀).freeHomEquiv.symm
      (fun i : PUnit.{1} =>
        SheafOfModules.sectionsMap e.hom (SheafOfModules.freeSection (R := R₀) i)) = e.hom
    rw [← SheafOfModules.freeHomEquiv_symm_comp
      (fun i : PUnit.{1} => SheafOfModules.freeSection (R := R₀) i) e.hom,
      hid, Category.id_comp]
  rw [heq]
  exact Iso.isIso_hom e

def localGenOfBool (b : Bool) :
    (ℰMod.over (if b then basicOpenX a₁ else basicOpenX a₂)).GeneratingSections :=
  match b with
  | true => localGenFor g₁
  | false => localGenFor g₂

lemma localGenOfBool_isIso (b : Bool) :
    let U₀ := if b then basicOpenX a₁ else basicOpenX a₂
    let J₀ := (Opens.grothendieckTopology XSch).over U₀
    let R₀ : Sheaf J₀ RingCat.{0} :=
      Sheaf.over (J := Opens.grothendieckTopology XSch) XSch.ringCatSheaf U₀
    IsIso (@SheafOfModules.GeneratingSections.π _ _ J₀ R₀ _ _ _ (localGenOfBool b)) := by
  cases b
  · exact localGenFor_isIso g₂
  · exact localGenFor_isIso g₁

lemma localGenOfBool_finite (b : Bool) : Finite (localGenOfBool b).I := by
  cases b
  · change Finite PUnit.{1}; infer_instance
  · change Finite PUnit.{1}; infer_instance

lemma isFiniteLocallyFree_ℰ : OMA.S_mo_417299.IsFiniteLocallyFree ℰMod := by
  let cov : Bool → XSch.Opens := fun b => if b then basicOpenX a₁ else basicOpenX a₂
  have htop : basicOpenX a₁ ⊔ basicOpenX a₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hx' : x ∉ basicOpenX a₁ ∧ x ∉ basicOpenX a₂ := not_or.mp hx
    have h1 : a₁ ∈ x.asIdeal := Classical.not_not.mp hx'.1
    have h2 : a₂ ∈ x.asIdeal := Classical.not_not.mp hx'.2
    have hone : (1 : A) ∈ x.asIdeal := by
      rw [← bezout_a]
      exact x.asIdeal.add_mem (x.asIdeal.mul_mem_left u₁ h1) (x.asIdeal.mul_mem_left u₂ h2)
    exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem hone isUnit_one)
  have hcov : (Opens.grothendieckTopology XSch).CoversTop cov := by
    rw [Opens.coversTop_iff]
    change iSup cov = ⊤
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : x ∈ basicOpenX a₁ ⊔ basicOpenX a₂ := by rw [htop]; trivial
    rcases hx with h1 | h2
    · exact Opens.mem_iSup.mpr ⟨true, h1⟩
    · exact Opens.mem_iSup.mpr ⟨false, h2⟩
  let q : SheafOfModules.LocalGeneratorsData.{0} ℰMod :=
    { I := ULift.{0} Bool
      X := fun i => cov i.down
      coversTop := fun W => (Opens.grothendieckTopology XSch).superset_covering
        (fun Y f hf => by
          rcases (Sieve.mem_ofObjects_iff ..).mp hf with ⟨b, ⟨h⟩⟩
          exact (Sieve.mem_ofObjects_iff ..).mpr ⟨⟨b⟩, ⟨h⟩⟩)
        (hcov W)
      generators := fun i => localGenOfBool i.down }
  exact ⟨q, ⟨fun i => localGenOfBool_isIso i.down⟩, fun i => localGenOfBool_finite i.down⟩

/-! ## 3. Section operations on `ℰ = M̃` and explicit algebraic connection `∇` -/

def toOpenM (U : XSch.Opens) (f : M) : ℰMod.val.obj (op U) :=
  (AlgebraicGeometry.tilde.toOpen MMod U).hom f

lemma toOpenM_res {U U' : XSch.Opens} (h : U' ≤ U) (f : M) :
    (ℰMod.val.map (homOfLE h).op).hom (toOpenM U f) = toOpenM U' f :=
  congrArg (fun k => k.hom f) (AlgebraicGeometry.tilde.toOpen_res MMod U U' (homOfLE h))

lemma toOpenM_smul (U : XSch.Opens) (a : A) (f : M) :
    letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
    toOpenM U (a • f) = toOpenA U a • toOpenM U f :=
  ((AlgebraicGeometry.tilde.toOpen MMod U).hom.map_smul a f).trans
    (Scheme.Modules.smul_Spec_def (M := ℰMod) a (toOpenM U f))

lemma toOpen_AMod_apply (U : XSch.Opens) (a : A) :
    (AlgebraicGeometry.tilde.toOpen AMod U).hom a = toOpenA U a := rfl

def mulGSec (g : M) (U : XSch.Opens) :
    letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
    ℰMod.val.obj (op U) →ₗ[Γ(XSch, U)] Γ(XSch, U) :=
  ((AlgebraicGeometry.tilde.map (mulGHom g)).val.app (op U)).hom

lemma mulGSec_toOpenM (g : M) (U : XSch.Opens) (f : M) :
    mulGSec g U (toOpenM U f) = toOpenA U (mulM f g) := by
  have h := congrArg (fun k => k.hom f) (AlgebraicGeometry.tilde.toOpen_map_app (mulGHom g) U)
  exact h

lemma mulGSec_res (g : M) {U U' : XSch.Opens} (h : U' ≤ U) (s : ℰMod.val.obj (op U)) :
    (XSch.presheaf.map (homOfLE h).op).hom (mulGSec g U s) =
      mulGSec g U' ((ℰMod.val.map (homOfLE h).op).hom s) := by
  let η := (AlgebraicGeometry.tilde.map (mulGHom g)).val
  exact congrArg (fun k => k.hom s) (η.naturality (homOfLE h).op)

lemma smulG_app_apply (u : A) (g : M) (U : XSch.Opens) (b : Γ(XSch, U)) :
    letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
    ((AlgebraicGeometry.tilde.map (smulGHom (u • g))).val.app (op U)).hom b =
      (toOpenA U u * b) • toOpenM U g := by
  letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
  let α : Γ(XSch, U) →ₗ[Γ(XSch, U)] ℰMod.val.obj (op U) :=
    ((AlgebraicGeometry.tilde.map (smulGHom (u • g))).val.app (op U)).hom
  have hα1 : α (1 : Γ(XSch, U)) = toOpenM U (u • g) := by
    have h := congrArg (fun k => k.hom (1 : A))
      (AlgebraicGeometry.tilde.toOpen_map_app (smulGHom (u • g)) U)
    have hlhs : (AlgebraicGeometry.tilde.toOpen AMod U ≫
        (AlgebraicGeometry.modulesSpecToSheaf.map
          (AlgebraicGeometry.tilde.map (smulGHom (u • g)))).1.app (op U)).hom (1 : A) =
        α (1 : Γ(XSch, U)) := by
      change α ((AlgebraicGeometry.tilde.toOpen AMod U).hom 1) = α 1
      rw [toOpen_AMod_apply, map_one]
    have hrhs : (smulGHom (u • g) ≫ AlgebraicGeometry.tilde.toOpen MMod U).hom (1 : A) =
        toOpenM U (u • g) := by
      change toOpenM U ((1 : A) • (u • g)) = toOpenM U (u • g)
      rw [one_smul]
    exact hlhs.symm.trans (h.trans hrhs)
  calc α b = α (b • (1 : Γ(XSch, U))) := by rw [smul_eq_mul, mul_one]
    _ = b • α 1 := α.map_smul b 1
    _ = b • (toOpenA U u • toOpenM U g) := by rw [hα1, toOpenM_smul]
    _ = (toOpenA U u * b) • toOpenM U g := by rw [← mul_smul, mul_comm]

lemma sec_decomp (U : XSch.Opens) (s : ℰMod.val.obj (op U)) :
    letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
    (toOpenA U u₁ * mulGSec g₁ U s) • toOpenM U g₁ +
      (toOpenA U u₂ * mulGSec g₂ U s) • toOpenM U g₂ = s := by
  letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
  let h₁ : MMod ⟶ MMod := mulGHom g₁ ≫ smulGHom (u₁ • g₁)
  let h₂ : MMod ⟶ MMod := mulGHom g₂ ≫ smulGHom (u₂ • g₂)
  have hsum : h₁ + h₂ = 𝟙 MMod := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
    change mulM f g₁ • (u₁ • g₁) + mulM f g₂ • (u₂ • g₂) = f
    rw [← mul_smul, ← mul_smul, mul_comm (mulM f g₁), mul_comm (mulM f g₂)]
    exact decomp_M f
  have hid : AlgebraicGeometry.tilde.map h₁ + AlgebraicGeometry.tilde.map h₂ = 𝟙 ℰMod := by
    rw [← AlgebraicGeometry.tilde.map_add, hsum, AlgebraicGeometry.tilde.map_id]
  have happ : ((AlgebraicGeometry.tilde.map h₁).val.app (op U)).hom s +
      ((AlgebraicGeometry.tilde.map h₂).val.app (op U)).hom s = s :=
    congrArg (fun k : ℰMod ⟶ ℰMod => (k.val.app (op U)).hom s) hid
  have h1 : ((AlgebraicGeometry.tilde.map h₁).val.app (op U)).hom s =
      (toOpenA U u₁ * mulGSec g₁ U s) • toOpenM U g₁ := by
    rw [show AlgebraicGeometry.tilde.map h₁ =
      AlgebraicGeometry.tilde.map (mulGHom g₁) ≫ AlgebraicGeometry.tilde.map (smulGHom (u₁ • g₁))
      from AlgebraicGeometry.tilde.map_comp _ _]
    exact smulG_app_apply u₁ g₁ U (mulGSec g₁ U s)
  have h2 : ((AlgebraicGeometry.tilde.map h₂).val.app (op U)).hom s =
      (toOpenA U u₂ * mulGSec g₂ U s) • toOpenM U g₂ := by
    rw [show AlgebraicGeometry.tilde.map h₂ =
      AlgebraicGeometry.tilde.map (mulGHom g₂) ≫ AlgebraicGeometry.tilde.map (smulGHom (u₂ • g₂))
      from AlgebraicGeometry.tilde.map_comp _ _]
    exact smulG_app_apply u₂ g₂ U (mulGSec g₂ U s)
  rwa [h1, h2] at happ

/-- Explicit global connection formula on `(V, U)` with `U ≤ π ⁻¹ᵁ V`. -/
def connFun (V : SSch.Opens) (U : XSch.Opens) (hUV : U ≤ πMor ⁻¹ᵁ V)
    (s : ℰMod.val.obj (op U)) :
    letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
    letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
    TensorProduct Γ(XSch, U) (KaehlerDifferential Γ(SSch, V) Γ(XSch, U))
      (ℰMod.val.obj (op U)) :=
  letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
  letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
  let dB := KaehlerDifferential.D Γ(SSch, V) Γ(XSch, U)
  let φ := toOpenA U
  let half : Γ(XSch, U) := φ (algebraMap ℚ A (1 / 2 : ℚ))
  ((φ (w₁ * a₁)) • dB (mulGSec g₁ U s) -
    (half * φ w₁ * mulGSec g₁ U s) • dB (φ a₁)) ⊗ₜ[Γ(XSch, U)] toOpenM U g₁ +
  ((φ (w₂ * a₂)) • dB (mulGSec g₂ U s) -
    (half * φ w₂ * mulGSec g₂ U s) • dB (φ a₂)) ⊗ₜ[Γ(XSch, U)] toOpenM U g₂

def connOpen (V : SSch.Opens) (U : XSch.Opens) (hUV : U ≤ πMor ⁻¹ᵁ V) :
    letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
    letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
    ℰMod.val.obj (op U) →+
      TensorProduct Γ(XSch, U) (KaehlerDifferential Γ(SSch, V) Γ(XSch, U))
        (ℰMod.val.obj (op U)) :=
  letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
  letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
  { toFun := connFun V U hUV
    map_zero' := by simp [connFun]
    map_add' := fun s₁ s₂ => by
      simp only [connFun, map_add, smul_add, mul_add, add_smul, ← sub_add_sub_comm,
        TensorProduct.add_tmul]
      abel }

def toOpenQ (V : SSch.Opens) : ℚ →+* Γ(SSch, V) :=
  (SSch.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom

lemma toOpenA_algebraMap_rat (V : SSch.Opens) (U : XSch.Opens) (hUV : U ≤ πMor ⁻¹ᵁ V) (q : ℚ) :
    toOpenA U (algebraMap ℚ A q) = (πMor.appLE V U hUV).hom (toOpenQ V q) := by
  let φ₀ : CommRingCat.of ℚ ⟶ ACat := CommRingCat.ofHom (algebraMap ℚ A)
  have htop : (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ πMor.appTop =
      φ₀ ≫ (Scheme.ΓSpecIso ACat).inv :=
    congrArg Quiver.Hom.unop (ΓSpec.adjunction.counit.naturality φ₀.op)
  have hcomp : (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫
      SSch.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ πMor.appLE V U hUV =
      φ₀ ≫ (Scheme.ΓSpecIso ACat).inv ≫
        XSch.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    rw [πMor.map_appLE hUV (homOfLE (le_top : V ≤ ⊤)).op, Scheme.Hom.appLE,
      ← Category.assoc (Scheme.ΓSpecIso _).inv]
    exact (congrArg (· ≫ XSch.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) htop).trans
      (Category.assoc _ _ _)
  exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom hcomp) q).symm

lemma connOpen_leibniz (V : SSch.Opens) (U : XSch.Opens) (hUV : U ≤ πMor ⁻¹ᵁ V)
    (b : Γ(XSch, U)) (s : ℰMod.val.obj (op U)) :
    letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
    letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
    connOpen V U hUV (b • s) =
      (KaehlerDifferential.D Γ(SSch, V) Γ(XSch, U) b) ⊗ₜ[Γ(XSch, U)] s +
        b • connOpen V U hUV s := by
  letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
  letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
  let B := Γ(XSch, U)
  let K := Γ(SSch, V)
  let φ := toOpenA U
  let half : B := φ (algebraMap ℚ A (1 / 2 : ℚ))
  have hpart : ∀ (w a : A) (g : M),
      ((φ (w * a)) • KaehlerDifferential.D K B (mulGSec g U (b • s)) -
        (half * φ w * mulGSec g U (b • s)) • KaehlerDifferential.D K B (φ a)) ⊗ₜ[B]
        toOpenM U g =
      (KaehlerDifferential.D K B b) ⊗ₜ[B] ((φ (w * a) * mulGSec g U s) • toOpenM U g) +
      b • (((φ (w * a)) • KaehlerDifferential.D K B (mulGSec g U s) -
        (half * φ w * mulGSec g U s) • KaehlerDifferential.D K B (φ a)) ⊗ₜ[B]
        toOpenM U g) := fun w a g => by
    have hm : mulGSec g U (b • s) = b * mulGSec g U s := (mulGSec g U).map_smul b s
    have hlin : (φ (w * a)) • (b • KaehlerDifferential.D K B (mulGSec g U s) +
          mulGSec g U s • KaehlerDifferential.D K B b) -
        (half * φ w * (b * mulGSec g U s)) • KaehlerDifferential.D K B (φ a) =
        (φ (w * a) * mulGSec g U s) • KaehlerDifferential.D K B b +
        b • (φ (w * a) • KaehlerDifferential.D K B (mulGSec g U s) -
          (half * φ w * mulGSec g U s) • KaehlerDifferential.D K B (φ a)) := by
      simp only [smul_add, smul_sub, ← mul_smul]
      rw [show φ (w * a) * b = b * φ (w * a) by ring,
        show half * φ w * (b * mulGSec g U s) = b * (half * φ w * mulGSec g U s) by ring]
      abel
    rw [hm, Derivation.leibniz, hlin,
      TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  have hsum : (φ (w₁ * a₁) * mulGSec g₁ U s) • toOpenM U g₁ +
      (φ (w₂ * a₂) * mulGSec g₂ U s) • toOpenM U g₂ = s := by
    have hgi : ∀ (g : M), mulGSec g U s • toOpenM U g =
        φ (mulM g g) • s := fun g => by
      have heq := congrArg (fun k : ℰMod ⟶ ℰMod => (k.val.app (op U)).hom s) (tilde_smul_mul g)
      have hlhs : (((AlgebraicGeometry.tilde.map (mulGHom g) ≫
          AlgebraicGeometry.tilde.map (smulGHom g)).val.app
          (op U)).hom s) = mulGSec g U s • toOpenM U g := by
        have h1 := smulG_app_apply 1 g U (mulGSec g U s)
        have h1g : smulGHom ((1 : A) • g) = smulGHom g := by rw [one_smul]
        rw [h1g, map_one, one_mul] at h1
        exact h1
      exact hlhs.symm.trans (heq.trans (tilde_lsmul_app MMod (mulM g g) U s))
    calc (φ (w₁ * a₁) * mulGSec g₁ U s) • toOpenM U g₁ +
          (φ (w₂ * a₂) * mulGSec g₂ U s) • toOpenM U g₂
        = φ (w₁ * a₁) • (mulGSec g₁ U s • toOpenM U g₁) +
          φ (w₂ * a₂) • (mulGSec g₂ U s • toOpenM U g₂) := by rw [mul_smul, mul_smul]
      _ = (φ (w₁ * a₁) * φ a₁ + φ (w₂ * a₂) * φ a₂) • s := by
          rw [hgi g₁, hgi g₂, ← mul_smul, ← mul_smul, ← add_smul]; rfl
      _ = φ (w₁ * a₁ ^ 2 + w₂ * a₂ ^ 2) • s := by
          congr 1; simp only [map_add, map_mul, map_pow]; ring
      _ = s := by rw [bezout_w, map_one, one_smul]
  change connFun V U hUV (b • s) =
    (KaehlerDifferential.D K B b) ⊗ₜ[B] s + b • connFun V U hUV s
  dsimp only [connFun]
  have hrearr : ∀ x₁ y₁ x₂ y₂ : TensorProduct B (KaehlerDifferential K B) (ℰMod.val.obj (op U)),
      (x₁ + y₁) + (x₂ + y₂) = (x₁ + x₂) + (y₁ + y₂) := fun _ _ _ _ => by abel
  rw [hpart w₁ a₁ g₁, hpart w₂ a₂ g₂, hrearr, ← TensorProduct.tmul_add, hsum, smul_add]

lemma connOpen_map {V V' : SSch.Opens} {U U' : XSch.Opens}
    (hVV : V' ≤ V) (hUU : U' ≤ U) (hUV : U ≤ πMor ⁻¹ᵁ V) (hUV' : U' ≤ πMor ⁻¹ᵁ V')
    (s : ℰMod.val.obj (op U)) :
    OMA.S_mo_417299.connTargetMap πMor ℰMod hVV hUU hUV hUV' (connOpen V U hUV s) =
      connOpen V' U' hUV' (ℰMod.val.map (homOfLE hUU).op s) := by
  let K := Γ(SSch, V)
  let K' := Γ(SSch, V')
  let B := Γ(XSch, U)
  let B' := Γ(XSch, U')
  letI : Algebra K B := (πMor.appLE V U hUV).hom.toAlgebra
  letI : Algebra K' B' := (πMor.appLE V' U' hUV').hom.toAlgebra
  letI : Module B (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
  letI : Module B' (ℰMod.val.obj (op U')) := OMA.S_mo_417299.secModule ℰMod U'
  letI : Algebra K K' := (SSch.presheaf.map (homOfLE hVV).op).hom.toAlgebra
  letI : Algebra B B' := (XSch.presheaf.map (homOfLE hUU).op).hom.toAlgebra
  letI : Algebra K B' :=
    ((πMor.appLE V' U' hUV').hom.comp (SSch.presheaf.map (homOfLE hVV).op).hom).toAlgebra
  letI : IsScalarTower K K' B' := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K B B' :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom
          ((πMor.appLE_map hUV (homOfLE hUU).op).trans
            (πMor.map_appLE hUV' (homOfLE hVV).op).symm))
        a).symm
  let Mmap : KaehlerDifferential K B →ₗ[B] KaehlerDifferential K' B' :=
    KaehlerDifferential.map K K' B B'
  let dB : B → KaehlerDifferential K B := KaehlerDifferential.D K B
  let dB' : B' → KaehlerDifferential K' B' := KaehlerDifferential.D K' B'
  let resB : B →+* B' := (XSch.presheaf.map (homOfLE hUU).op).hom
  let s' : ℰMod.val.obj (op U') := (ℰMod.val.map (homOfLE hUU).op).hom s
  have hsmul : ∀ (x : B) (ω : KaehlerDifferential K B), Mmap (x • ω) = resB x • Mmap ω :=
    fun x ω => Mmap.map_smul x ω
  have hmapD : ∀ x : B, Mmap (dB x) = dB' (resB x) := fun x => KaehlerDifferential.map_D _ _ _ _ x
  have hterm : ∀ (w a : A) (g : M),
      Mmap (toOpenA U (w * a) • dB (mulGSec g U s) -
        (toOpenA U (algebraMap ℚ A (1 / 2 : ℚ)) * toOpenA U w * mulGSec g U s) •
          dB (toOpenA U a)) =
      toOpenA U' (w * a) • dB' (mulGSec g U' s') -
      (toOpenA U' (algebraMap ℚ A (1 / 2 : ℚ)) * toOpenA U' w * mulGSec g U' s') •
        dB' (toOpenA U' a) := fun w a g => by
    rw [map_sub, hsmul, hsmul, hmapD, hmapD]
    have h1 : resB (toOpenA U (w * a)) = toOpenA U' (w * a) := toOpenA_res hUU (w * a)
    have h2 : resB (mulGSec g U s) = mulGSec g U' s' := mulGSec_res g hUU s
    have h3 : resB (toOpenA U a) = toOpenA U' a := toOpenA_res hUU a
    have h4 : resB (toOpenA U (algebraMap ℚ A (1 / 2 : ℚ)) * toOpenA U w * mulGSec g U s) =
        toOpenA U' (algebraMap ℚ A (1 / 2 : ℚ)) * toOpenA U' w * mulGSec g U' s' := by
      rw [map_mul, map_mul, toOpenA_res hUU, toOpenA_res hUU, h2]
    rw [h1, h2, h3, h4]
  let tgtMap := OMA.S_mo_417299.connTargetMap πMor ℰMod hVV hUU hUV hUV'
  have htmul : ∀ (ω : KaehlerDifferential K B) (g : M),
      tgtMap (ω ⊗ₜ[B] toOpenM U g) = Mmap ω ⊗ₜ[B'] toOpenM U' g :=
    fun ω g => by
      let eg : ℰMod.val.obj (op U') := (ℰMod.val.map (homOfLE hUU).op).hom (toOpenM U g)
      have h1 : tgtMap (ω ⊗ₜ[B] toOpenM U g) = Mmap ω ⊗ₜ[B'] eg := rfl
      exact h1.trans (congrArg (Mmap ω ⊗ₜ[B'] ·) (toOpenM_res hUU g))
  change tgtMap (connFun V U hUV s) = connFun V' U' hUV' s'
  dsimp only [connFun]
  rw [map_add, htmul, htmul, hterm w₁ a₁ g₁, hterm w₂ a₂ g₂]

def myConn : OMA.S_mo_417299.AlgebraicConnection πMor ℰMod where
  conn V U _ _ hUV := connOpen V U hUV
  leibniz V U _ _ hUV b s := connOpen_leibniz V U hUV b s
  map_conn _ _ _ _ hVV hUU hUV hUV' s := connOpen_map hVV hUU hUV hUV' s

/-! ## 4. The sheaf property of `horizontalPresheaf myConn` and evaluations on `U₁, U₂, U₁ ∩ U₂` -/

lemma proj_ann_on_basicOpen {V : SSch.Opens} {U : XSch.Opens}
    (hU : IsAffineOpen U) (hUV : U ≤ πMor ⁻¹ᵁ V) (g : M) (f : Γ(XSch, U))
    (z : letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
         letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
         TensorProduct Γ(XSch, U) (KaehlerDifferential Γ(SSch, V) Γ(XSch, U))
           (ℰMod.val.obj (op U)))
    (hz' : OMA.S_mo_417299.connTargetMap πMor ℰMod le_rfl (XSch.basicOpen_le f) hUV
             ((XSch.basicOpen_le f).trans hUV) z = 0) :
    letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
    letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
    ∃ n : ℕ, (f ^ n) •
      ((TensorProduct.rid Γ(XSch, U) (KaehlerDifferential Γ(SSch, V) Γ(XSch, U))).toLinearMap
        (LinearMap.lTensor (KaehlerDifferential Γ(SSch, V) Γ(XSch, U)) (mulGSec g U) z)) = 0 := by
  let K := Γ(SSch, V)
  let B := Γ(XSch, U)
  let U' := XSch.basicOpen f
  have hUU : U' ≤ U := XSch.basicOpen_le f
  have hUV' : U' ≤ πMor ⁻¹ᵁ V := hUU.trans hUV
  let B' := Γ(XSch, U')
  letI : Algebra K B := (πMor.appLE V U hUV).hom.toAlgebra
  letI : Module B (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
  let aSB' : Algebra K B' := (πMor.appLE V U' hUV').hom.toAlgebra
  letI : Algebra K B' := aSB'
  letI : IsScalarTower K K B' := IsScalarTower.left K
  letI : Module B' (ℰMod.val.obj (op U')) := OMA.S_mo_417299.secModule ℰMod U'
  letI : Algebra B B' := (XSch.presheaf.map (homOfLE hUU).op).hom.toAlgebra
  letI : IsScalarTower K B B' :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom (πMor.appLE_map hUV (homOfLE hUU).op)) a).symm
  let proj : TensorProduct B (KaehlerDifferential K B) (ℰMod.val.obj (op U)) →ₗ[B]
      KaehlerDifferential K B :=
    (TensorProduct.rid B (KaehlerDifferential K B)).toLinearMap.comp
      (LinearMap.lTensor (KaehlerDifferential K B) (mulGSec g U))
  let mapStd : KaehlerDifferential K B →ₗ[B] KaehlerDifferential K B' :=
    KaehlerDifferential.map K K B B'
  let aKK : Algebra K K := (SSch.presheaf.map (homOfLE (le_rfl : V ≤ V)).op).hom.toAlgebra
  let aKB' : Algebra K B' :=
    ((πMor.appLE V U' hUV').hom.comp
      (SSch.presheaf.map (homOfLE (le_rfl : V ≤ V)).op).hom).toAlgebra
  let tKKB' : @IsScalarTower K K B' aKK.toSMul aSB'.toSMul aKB'.toSMul :=
    @IsScalarTower.of_algebraMap_eq' K K B' _ _ _ aKK aSB' aKB' rfl
  let tKBB' : @IsScalarTower K B B' _ _ aKB'.toSMul :=
    @IsScalarTower.of_algebraMap_eq K B B' _ _ _ _ _ aKB' fun a =>
      (RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom
          ((πMor.appLE_map hUV (homOfLE hUU).op).trans
            (πMor.map_appLE hUV' (homOfLE (le_rfl : V ≤ V)).op).symm))
        a).symm
  let smc : @SMulCommClass K B B' aSB'.toSMul _ := ⟨fun _ _ _ => mul_left_comm _ _ _⟩
  let mapRefl : KaehlerDifferential K B →ₗ[B] KaehlerDifferential K B' :=
    @KaehlerDifferential.map (K : Type) (K : Type) _ _ aKK (B : Type) (B' : Type)
      _ _ _ _ aSB' aKB' tKBB' tKKB' smc
  have hmap_eq : ∀ ω : KaehlerDifferential K B, mapRefl ω = mapStd ω := fun ω => by
    have hmem : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D K B)) := by
      rw [KaehlerDifferential.span_range_derivation K B]; exact Submodule.mem_top
    exact Submodule.span_induction (p := fun x _ => mapRefl x = mapStd x)
      (fun _ hx => by
        rcases hx with ⟨b, rfl⟩
        let tStd : @IsScalarTower K K B' (Algebra.id K).toSMul aSB'.toSMul aSB'.toSMul :=
          ⟨fun c₁ c₂ y => mul_smul c₁ c₂ y⟩
        exact (@KaehlerDifferential.map_D (K : Type) (K : Type) _ _ aKK (B : Type) (B' : Type)
          _ _ _ _ aSB' aKB' tKBB' tKKB' smc b).trans
          (@KaehlerDifferential.map_D (K : Type) (K : Type) _ _ (Algebra.id K)
            (B : Type) (B' : Type) _ _ _ _ aSB' aSB' _ tStd smc b).symm)
      (mapRefl.map_zero.trans mapStd.map_zero.symm)
      (fun x y _ _ h₁ h₂ =>
        (mapRefl.map_add x y).trans ((congrArg₂ (· + ·) h₁ h₂).trans (mapStd.map_add x y).symm))
      (fun b x _ h₁ =>
        (mapRefl.map_smul b x).trans ((congrArg _ h₁).trans (mapStd.map_smul b x).symm))
      hmem
  have hmap_proj : mapStd (proj z) = 0 := by
    let ct := OMA.S_mo_417299.connTargetMap πMor ℰMod le_rfl hUU hUV hUV'
    let proj' : TensorProduct B' (KaehlerDifferential K B')
        (ℰMod.val.obj (op U')) →ₗ[B'] KaehlerDifferential K B' :=
      (TensorProduct.rid B' (KaehlerDifferential K B')).toLinearMap.comp
        (LinearMap.lTensor (KaehlerDifferential K B') (mulGSec g U'))
    have hcomm : ∀ t, proj' (ct t) = mapStd (proj t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero =>
        exact (congrArg (fun u => proj' u) ct.map_zero).trans
          (proj'.map_zero.trans
            (mapStd.map_zero.symm.trans (congrArg (fun u => mapStd u) proj.map_zero.symm)))
      | add x y hx hy =>
        exact (congrArg (fun u => proj' u) (ct.map_add x y)).trans
          ((proj'.map_add (ct x) (ct y)).trans
            ((congrArg₂ (· + ·) hx hy).trans
              ((mapStd.map_add (proj x) (proj y)).symm.trans
                (congrArg (fun u => mapStd u) (proj.map_add x y).symm))))
      | tmul ω e =>
        let smulB' : B' → KaehlerDifferential K B' → KaehlerDifferential K B' :=
          @SMul.smul B' (KaehlerDifferential K B') inferInstance
        have hl : proj' (ct (ω ⊗ₜ[B] e)) =
            smulB' (mulGSec g U' ((ℰMod.val.map (homOfLE hUU).op).hom e)) (mapRefl ω) := rfl
        have hc' : (mulGSec g U' ((ℰMod.val.map (homOfLE hUU).op).hom e) : B') =
            ((XSch.presheaf.map (homOfLE hUU).op).hom (mulGSec g U e) : B') :=
          (mulGSec_res g hUU e).symm
        have hms : smulB' ((XSch.presheaf.map (homOfLE hUU).op).hom (mulGSec g U e)) (mapStd ω) =
            mapStd (mulGSec g U e • ω) :=
          (mapStd.map_smul (mulGSec g U e) ω).symm
        exact hl.trans
          ((congrArg (smulB' (mulGSec g U' ((ℰMod.val.map (homOfLE hUU).op).hom e)))
              (hmap_eq ω)).trans
            ((congrArg (fun u : B' => smulB' u (mapStd ω)) hc').trans hms))
    have hz0 : ct z = 0 := hz'
    exact (hcomm z).symm.trans ((congrArg proj' hz0).trans proj'.map_zero)
  haveI : IsLocalization.Away f B' := hU.isLocalization_basicOpen f
  haveI : IsLocalizedModule (Submonoid.powers f) mapStd :=
    KaehlerDifferential.isLocalizedModule_map (K : Type) (B : Type) (B' : Type) (Submonoid.powers f)
  have hmk0 : IsLocalizedModule.mk' mapStd (proj z) (1 : Submonoid.powers f) = 0 := by
    rw [IsLocalizedModule.mk'_one, hmap_proj]
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.mk'_eq_zero' (S := Submonoid.powers f) (f := mapStd)
      (1 : Submonoid.powers f)).mp hmk0
  exact ⟨n, hn⟩

lemma isSheaf_horizontalPresheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology XSch)
      (OMA.S_mo_417299.horizontalPresheaf myConn) := by
  let HP : TopCat.Presheaf AddCommGrpCat.{0} XSch := OMA.S_mo_417299.horizontalPresheaf myConn
  change TopCat.Presheaf.IsSheaf HP
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{0}) HP,
    TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
  intro ι W s hs
  let ℰType : TopCat.Presheaf (Type 0) XSch := ℰMod.presheaf ⋙ forget AddCommGrpCat.{0}
  have hℰ : TopCat.Presheaf.IsSheafUniqueGluing ℰType :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types ℰType).mp
      ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{0}) ℰMod.presheaf).mp
        ℰMod.isSheaf)
  obtain ⟨m, hm, huniq⟩ := hℰ W (fun i => (s i).1) (fun i j => congrArg Subtype.val (hs i j))
  have hm_mem : m ∈ OMA.S_mo_417299.horizontalSubgroup myConn (iSup W) := by
    intro V U hV hU hUV hUW
    letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
    letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
    let B := Γ(XSch, U)
    let K := Γ(SSch, V)
    let z := myConn.conn V U hV hU hUV (ℰMod.val.map (homOfLE hUW).op m)
    change z = 0
    have hcov : (U : Set XSch) ⊆ ⋃ (p : Σ i : ι, { f : B // XSch.basicOpen f ≤ U ⊓ W i }),
        (XSch.basicOpen p.2.1 : Set XSch) := by
      intro x hxU
      obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hUW hxU)
      obtain ⟨r, hrle, hxr⟩ := hU.exists_basicOpen_le (⟨x, ⟨hxU, hxi⟩⟩ : (U ⊓ W i : XSch.Opens)) hxU
      exact Set.mem_iUnion.mpr ⟨⟨i, ⟨r, hrle⟩⟩, hxr⟩
    obtain ⟨F, hF⟩ := hU.isCompact.elim_finite_subcover
      (fun p : Σ i : ι, { f : B // XSch.basicOpen f ≤ U ⊓ W i } => (XSch.basicOpen p.2.1 : Set XSch))
      (fun p => (XSch.basicOpen p.2.1).isOpen) hcov
    let sset : Set B := Set.range fun p : F => p.1.2.1
    have hspan : Ideal.span sset = (⊤ : Ideal B) := by
      rw [← hU.self_le_iSup_basicOpen_iff]
      intro x hx
      obtain ⟨p, hpF, hxp⟩ := Set.mem_iUnion₂.mp (hF hx)
      exact Opens.mem_iSup.mpr ⟨⟨p.2.1, ⟨⟨p, hpF⟩, rfl⟩⟩, hxp⟩
    let proj : ∀ (g : M), TensorProduct B (KaehlerDifferential K B) (ℰMod.val.obj (op U)) →ₗ[B]
        KaehlerDifferential K B := fun g =>
      (TensorProduct.rid B (KaehlerDifferential K B)).toLinearMap.comp
        (LinearMap.lTensor (KaehlerDifferential K B) (mulGSec g U))
    have hproj_zero : ∀ (g : M), proj g z = 0 := fun g => by
      have hann : ∀ p : F, ∃ n : ℕ, (p.1.2.1 ^ n) • proj g z = 0 := fun p => by
        let U' := XSch.basicOpen p.1.2.1
        have hUU : U' ≤ U := XSch.basicOpen_le p.1.2.1
        have hU' : IsAffineOpen U' := hU.basicOpen p.1.2.1
        have hUV' : U' ≤ πMor ⁻¹ᵁ V := hUU.trans hUV
        have hUW' : U' ≤ W p.1.1 := p.1.2.2.trans inf_le_right
        have hz' : OMA.S_mo_417299.connTargetMap πMor ℰMod le_rfl hUU hUV hUV' z = 0 := by
          have hmc := myConn.map_conn hV hV hU hU' le_rfl hUU hUV hUV'
            (ℰMod.val.map (homOfLE hUW).op m)
          have hres : ℰMod.val.map (homOfLE hUU).op (ℰMod.val.map (homOfLE hUW).op m) =
              ℰMod.val.map (homOfLE hUW').op (s p.1.1).1 := by
            have hc1 := (PresheafOfModules.map_comp_apply ℰMod.val
              (homOfLE hUW).op (homOfLE hUU).op m).symm
            have hc2 := (PresheafOfModules.map_comp_apply ℰMod.val
              (homOfLE (le_iSup W p.1.1)).op (homOfLE hUW').op m).symm
            have hmeq : (homOfLE hUW).op ≫ (homOfLE hUU).op =
                (homOfLE (le_iSup W p.1.1)).op ≫ (homOfLE hUW').op := by
              rw [← op_comp, ← op_comp, homOfLE_comp, homOfLE_comp]
            have hmp : ℰMod.val.map (homOfLE (le_iSup W p.1.1)).op m = (s p.1.1).1 := hm p.1.1
            exact hc1.trans ((congrArg (fun k => ℰMod.val.map k m) hmeq).trans
              (hc2.symm.trans (congrArg (ℰMod.val.map (homOfLE hUW').op) hmp)))
          refine hmc.trans ?_
          rw [hres]
          exact (s p.1.1).2 V U' hV hU' hUV' hUW'
        exact proj_ann_on_basicOpen hU hUV g p.1.2.1 z hz'
      choose n hn using hann
      have hrad : (1 : B) ∈ Ideal.span (Set.range fun p : F => p.1.2.1 ^ n p) := by
        by_contra h1
        have hne : Ideal.span (Set.range fun p : F => p.1.2.1 ^ n p) ≠ ⊤ :=
          fun htop => h1 (htop ▸ Submodule.mem_top)
        obtain ⟨𝔭, h𝔭max, h𝔭le⟩ := Ideal.exists_le_maximal _ hne
        have hsp : Ideal.span sset ≤ 𝔭 := by
          rw [Ideal.span_le]
          rintro _ ⟨p, rfl⟩
          exact h𝔭max.isPrime.mem_of_pow_mem (n p) (h𝔭le (Ideal.subset_span ⟨p, rfl⟩))
        rw [hspan] at hsp
        exact h𝔭max.ne_top (top_le_iff.mp hsp)
      rw [Ideal.mem_span_range_iff_exists_fun] at hrad
      obtain ⟨c, hc⟩ := hrad
      calc proj g z = (1 : B) • proj g z := (one_smul _ _).symm
        _ = (∑ p : F, c p * p.1.2.1 ^ n p) • proj g z := by rw [hc]
        _ = ∑ p : F, c p • ((p.1.2.1 ^ n p) • proj g z) := by
            rw [Finset.sum_smul]; simp_rw [mul_smul]
        _ = 0 := by simp [hn]
    let recMap (g : M) : KaehlerDifferential K B →ₗ[B]
        TensorProduct B (KaehlerDifferential K B) (ℰMod.val.obj (op U)) :=
      (TensorProduct.mk B (KaehlerDifferential K B) (ℰMod.val.obj (op U))).flip (toOpenM U g)
    have hz_rec : ∀ t : TensorProduct B (KaehlerDifferential K B) (ℰMod.val.obj (op U)),
        t = recMap g₁ (toOpenA U u₁ • proj g₁ t) + recMap g₂ (toOpenA U u₂ • proj g₂ t) :=
      fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero, smul_zero, add_zero]
        | add x y hx hy =>
          simp only [map_add, smul_add]
          calc x + y
              = (recMap g₁ (toOpenA U u₁ • proj g₁ x) + recMap g₂ (toOpenA U u₂ • proj g₂ x)) +
                (recMap g₁ (toOpenA U u₁ • proj g₁ y) + recMap g₂ (toOpenA U u₂ • proj g₂ y)) := by
                rw [← hx, ← hy]
            _ = _ := by abel
        | tmul ω e =>
          have h1 : recMap g₁ (toOpenA U u₁ • proj g₁ (ω ⊗ₜ[B] e)) =
              ω ⊗ₜ[B] ((toOpenA U u₁ * mulGSec g₁ U e) • toOpenM U g₁) := by
            change (toOpenA U u₁ • (mulGSec g₁ U e • ω)) ⊗ₜ[B] toOpenM U g₁ = _
            rw [← mul_smul, TensorProduct.smul_tmul]
          have h2 : recMap g₂ (toOpenA U u₂ • proj g₂ (ω ⊗ₜ[B] e)) =
              ω ⊗ₜ[B] ((toOpenA U u₂ * mulGSec g₂ U e) • toOpenM U g₂) := by
            change (toOpenA U u₂ • (mulGSec g₂ U e • ω)) ⊗ₜ[B] toOpenM U g₂ = _
            rw [← mul_smul, TensorProduct.smul_tmul]
          rw [h1, h2, ← TensorProduct.tmul_add, sec_decomp U e]
    rw [hz_rec z, hproj_zero g₁, hproj_zero g₂]
    simp only [smul_zero, map_zero, add_zero]
  refine ⟨⟨m, hm_mem⟩, fun i => Subtype.ext (hm i), fun y hy =>
    Subtype.ext (huniq y.1 fun i => congrArg Subtype.val (hy i))⟩

/-- The two separating affine basic opens `U₁ = D(q₁)` and `U₂ = D(q₂)`. -/
def q₁ : A := ⟨X * (X - 1) * (C 7 - C 2 * X), mem_nodeRing (by norm_num) (by norm_num)⟩
def q₂ : A := ⟨(X - 2) * (X - 3) * (C 1 + C 2 * X), mem_nodeRing (by norm_num) (by norm_num)⟩

def d₁ : A :=
  ⟨C (1 / 12 : ℚ) + C (7 / 108 : ℚ) * X + C (-1 / 12 : ℚ) * X ^ 2 + C (1 / 54 : ℚ) * X ^ 3,
    mem_nodeRing (by norm_num) (by norm_num)⟩
def d₂ : A :=
  ⟨C (1 / 36 : ℚ) + C (-7 / 108 : ℚ) * X + C (1 / 12 : ℚ) * X ^ 2 + C (-1 / 54 : ℚ) * X ^ 3,
    mem_nodeRing (by norm_num) (by norm_num)⟩

lemma bezout_q : d₁ * q₁ ^ 2 + d₂ * q₂ ^ 2 = 1 := by
  apply Subtype.ext
  change d₁.1 * q₁.1 ^ 2 + d₂.1 * q₂.1 ^ 2 = 1
  apply Polynomial.funext; intro x
  simp only [d₁, d₂, q₁, q₂, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
    eval_one, eval_ofNat]
  ring

def U₁ : XSch.Opens := basicOpenX q₁
def U₂ : XSch.Opens := basicOpenX q₂

lemma U₁_sup_U₂ : U₁ ⊔ U₂ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hx' : x ∉ U₁ ∧ x ∉ U₂ := not_or.mp hx
  have hq1 : q₁ ∈ x.asIdeal := Classical.not_not.mp hx'.1
  have hq2 : q₂ ∈ x.asIdeal := Classical.not_not.mp hx'.2
  have h1 : (1 : A) ∈ x.asIdeal := by
    rw [← bezout_q]
    exact x.asIdeal.add_mem
      (x.asIdeal.mul_mem_left d₁ (by rw [sq]; exact x.asIdeal.mul_mem_left q₁ hq1))
      (x.asIdeal.mul_mem_left d₂ (by rw [sq]; exact x.asIdeal.mul_mem_left q₂ hq2))
  exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem h1 isUnit_one)

lemma U₁_inf_U₂_le_p : U₁ ⊓ U₂ ≤ basicOpenX pA := by
  intro x ⟨hx1, hx2⟩ hp
  let rem : A := ⟨pPoly * (C 7 - C 2 * X) ^ 2 * (C 1 + C 2 * X) ^ 2,
    mem_nodeRing (by norm_num [pPoly]) (by norm_num [pPoly])⟩
  have hfac : (q₁ * q₂) ^ 2 = pA * rem := by
    apply Subtype.ext
    change (q₁.1 * q₂.1) ^ 2 = pPoly * rem.1
    simp only [q₁, q₂, pPoly, rem]; ring
  have hmem : (q₁ * q₂) ^ 2 ∈ x.asIdeal := hfac ▸ x.asIdeal.mul_mem_right rem hp
  rcases x.isPrime.mem_or_mem (x.isPrime.mem_of_pow_mem 2 hmem) with h | h
  · exact hx1 h
  · exact hx2 h

lemma connOpen_g2 (V : SSch.Opens) (U : XSch.Opens) (hUV : U ≤ πMor ⁻¹ᵁ V) :
    letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
    letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
    (toOpenA U pA ^ 2) • connOpen V U hUV (toOpenM U g₂) =
      (toOpenA U pA • KaehlerDifferential.D Γ(SSch, V) Γ(XSch, U) (toOpenA U pA)) ⊗ₜ[Γ(XSch, U)]
        toOpenM U g₂ := by
  let B := Γ(XSch, U)
  let K := Γ(SSch, V)
  letI : Algebra K B := (πMor.appLE V U hUV).hom.toAlgebra
  letI : Module B (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
  let φ := toOpenA U
  let dB := KaehlerDifferential.D K B
  let half : B := φ (algebraMap ℚ A (1 / 2 : ℚ))
  have htwo : (2 : B) * half = 1 := by
    have h2B : (2 : B) = φ (algebraMap ℚ A 2) := (map_ofNat (φ.comp (algebraMap ℚ A)) 2).symm
    rw [h2B, ← map_mul, ← map_mul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, map_one, map_one]
  have hpg1_sq : mulM g₂ g₁ ^ 2 = pA ^ 2 * a₁ := Subtype.ext (by
    change (pPoly * g₁.1) ^ 2 = pPoly ^ 2 * (g₁.1 * g₁.1); ring)
  have hsq : φ (mulM g₂ g₁) ^ 2 = φ pA ^ 2 * φ a₁ := by
    rw [← map_pow, ← map_pow, ← map_mul, hpg1_sq]
  have hswap : (φ pA ^ 2) • toOpenM U g₁ = φ (mulM g₂ g₁) • toOpenM U g₂ := by
    have hsw : pA ^ 2 • g₁ = mulM g₂ g₁ • g₂ := Subtype.ext (by
      change pPoly ^ 2 * g₁.1 = (pPoly * g₁.1) * pPoly; ring)
    simpa only [toOpenM_smul, map_pow] using congrArg (toOpenM U) hsw
  have hsmul_swap : ∀ ω : KaehlerDifferential K B,
      (φ pA ^ 2) • (ω ⊗ₜ[B] toOpenM U g₁) = (φ (mulM g₂ g₁) • ω) ⊗ₜ[B] toOpenM U g₂ :=
    fun ω =>
      (TensorProduct.smul_tmul' (φ pA ^ 2) ω (toOpenM U g₁)).trans
        ((TensorProduct.smul_tmul (φ pA ^ 2) ω (toOpenM U g₁)).trans
          ((congrArg (ω ⊗ₜ[B] ·) hswap).trans
            (TensorProduct.smul_tmul (φ (mulM g₂ g₁)) ω (toOpenM U g₂)).symm))
  have ht1_coeff : φ (mulM g₂ g₁) •
      (φ (w₁ * a₁) • dB (φ (mulM g₂ g₁)) -
        (half * φ w₁ * φ (mulM g₂ g₁)) • dB (φ a₁)) =
      (φ (w₁ * a₁ ^ 2) * φ pA) • dB (φ pA) := by
    have hdiff := congrArg dB hsq
    simp only [sq, Derivation.leibniz] at hdiff
    have hdiff' : (2 * φ (mulM g₂ g₁)) • dB (φ (mulM g₂ g₁)) =
        (2 * φ pA * φ a₁) • dB (φ pA) + (φ pA ^ 2) • dB (φ a₁) := by
      have hl : φ (mulM g₂ g₁) • dB (φ (mulM g₂ g₁)) +
          φ (mulM g₂ g₁) • dB (φ (mulM g₂ g₁)) =
          (2 * φ (mulM g₂ g₁)) • dB (φ (mulM g₂ g₁)) := by rw [two_mul, add_smul]
      have hr : (φ pA * φ pA) • dB (φ a₁) +
          φ a₁ • (φ pA • dB (φ pA) + φ pA • dB (φ pA)) =
          (2 * φ pA * φ a₁) • dB (φ pA) + (φ pA ^ 2) • dB (φ a₁) := by
        rw [smul_add, ← mul_smul, ← add_smul, sq, add_comm]
        apply congrArg₂ (· + ·) (congrArg (· • dB (φ pA)) (by ring)) rfl
      rw [← hl, hdiff, hr]
    have hhalf_d : φ (mulM g₂ g₁) • dB (φ (mulM g₂ g₁)) =
        (φ pA * φ a₁) • dB (φ pA) + (half * φ pA ^ 2) • dB (φ a₁) := by
      calc φ (mulM g₂ g₁) • dB (φ (mulM g₂ g₁))
          = (half * (2 * φ (mulM g₂ g₁))) • dB (φ (mulM g₂ g₁)) :=
            congrArg (· • dB (φ (mulM g₂ g₁)))
              (by linear_combination -φ (mulM g₂ g₁) * htwo)
        _ = half • ((2 * φ (mulM g₂ g₁)) • dB (φ (mulM g₂ g₁))) := mul_smul _ _ _
        _ = (φ pA * φ a₁) • dB (φ pA) + (half * φ pA ^ 2) • dB (φ a₁) := by
            rw [hdiff', smul_add, ← mul_smul, ← mul_smul]
            exact congrArg₂ (· + ·)
              (congrArg (· • dB (φ pA)) (by linear_combination φ pA * φ a₁ * htwo)) rfl
    have hcancel : φ (mulM g₂ g₁) * (half * φ w₁ * φ (mulM g₂ g₁)) =
        φ (w₁ * a₁) * (half * φ pA ^ 2) := by
      simp only [map_mul]; linear_combination half * φ w₁ * hsq
    rw [smul_sub, ← mul_smul, ← mul_smul,
      show φ (mulM g₂ g₁) * φ (w₁ * a₁) = φ (w₁ * a₁) * φ (mulM g₂ g₁) by ring,
      mul_smul, hhalf_d, smul_add, ← mul_smul, ← mul_smul, hcancel, add_sub_cancel_right]
    exact congrArg (· • dB (φ pA)) (by simp only [map_mul, map_pow]; ring)
  have ht2_coeff : (φ pA ^ 2) •
      (φ (w₂ * a₂) • dB (φ a₂) - (half * φ w₂ * φ a₂) • dB (φ a₂)) =
      (φ (w₂ * a₂ ^ 2) * φ pA) • dB (φ pA) := by
    have hda2 : dB (φ a₂) = (2 * φ pA) • dB (φ pA) := by
      rw [a₂_eq_pA_sq, map_pow, sq, Derivation.leibniz, ← add_smul, two_mul]
    rw [hda2, ← sub_smul, ← mul_smul, ← mul_smul]
    refine congrArg (· • dB (φ pA)) ?_
    rw [a₂_eq_pA_sq]; simp only [map_mul, map_pow]
    linear_combination -φ w₂ * φ pA ^ 5 * htwo
  change (φ pA ^ 2) • connFun V U hUV (toOpenM U g₂) = _
  dsimp only [connFun]
  rw [mulGSec_toOpenM, mulGSec_toOpenM, smul_add, hsmul_swap, ht1_coeff,
    TensorProduct.smul_tmul', show mulM g₂ g₂ = a₂ from rfl, ht2_coeff,
    ← TensorProduct.add_tmul, ← add_smul]
  apply congrArg (· ⊗ₜ[B] toOpenM U g₂)
  apply congrArg (· • dB (φ pA))
  calc φ (w₁ * a₁ ^ 2) * φ pA + φ (w₂ * a₂ ^ 2) * φ pA
      = φ (w₁ * a₁ ^ 2 + w₂ * a₂ ^ 2) * φ pA := by simp only [map_add, add_mul]
    _ = φ pA := by rw [bezout_w, map_one, one_mul]

/-- `U₁ ∩ U₂` carries a nonzero horizontal section `pA⁻¹ • g₂` (the constant `1`). -/
lemma nontrivial_horizontal_inter :
    Nontrivial (OMA.S_mo_417299.horizontalSubgroup myConn (U₁ ⊓ U₂)) := by
  let W := U₁ ⊓ U₂
  letI : Module Γ(XSch, W) (ℰMod.val.obj (op W)) := OMA.S_mo_417299.secModule ℰMod W
  have hup : IsUnit (toOpenA W pA) := isUnit_on_le_basicOpen U₁_inf_U₂_le_p
  let pInv : Γ(XSch, W) := ↑hup.unit⁻¹
  let s₀ : ℰMod.val.obj (op W) := pInv • toOpenM W g₂
  have hs₀_ne : s₀ ≠ 0 := by
    let ev4 : A →+* ℚ := (Polynomial.evalRingHom 4).comp nodeRing.val.toRingHom
    have hker : RingHom.ker ev4 |>.IsPrime := RingHom.ker_isPrime ev4
    let pt : XSch := ⟨RingHom.ker ev4, hker⟩
    have hptW : pt ∈ W := ⟨by change ev4 q₁ ≠ 0; change q₁.1.eval 4 ≠ 0; norm_num [q₁],
      by change ev4 q₂ ≠ 0; change q₂.1.eval 4 ≠ 0; norm_num [q₂]⟩
    have : Nonempty W := ⟨⟨pt, hptW⟩⟩
    have : Nontrivial Γ(XSch, W) := Scheme.component_nontrivial XSch W
    intro h0
    have hmul : mulGSec g₂ W s₀ = 0 := by rw [h0, map_zero]
    rw [LinearMap.map_smul, mulGSec_toOpenM, smul_eq_mul,
      show mulM g₂ g₂ = a₂ from rfl, a₂_eq_pA_sq, map_pow, sq,
      ← mul_assoc, hup.val_inv_mul, one_mul] at hmul
    exact hup.ne_zero hmul
  have hs₀_mem : s₀ ∈ OMA.S_mo_417299.horizontalSubgroup myConn W := by
    intro V U hV hU hUV hUW
    letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
    letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
    let B := Γ(XSch, U)
    let K := Γ(SSch, V)
    let φ := toOpenA U
    let dB := KaehlerDifferential.D K B
    have huU : IsUnit (φ pA) := isUnit_on_le_basicOpen (hUW.trans U₁_inf_U₂_le_p)
    let pInvU : B := (XSch.presheaf.map (homOfLE hUW).op).hom pInv
    have hpInvU : pInvU * φ pA = 1 := by
      rw [← toOpenA_res hUW pA, ← map_mul, hup.val_inv_mul, map_one]
    have hres : (ℰMod.val.map (homOfLE hUW).op).hom s₀ = pInvU • toOpenM U g₂ := by
      let e₂ : ℰMod.val.obj (op U) := (ℰMod.val.map (homOfLE hUW).op).hom (toOpenM W g₂)
      have h1 : (ℰMod.val.map (homOfLE hUW).op).hom s₀ = pInvU • e₂ :=
        ℰMod.val.map_smul (homOfLE hUW).op pInv (toOpenM W g₂)
      have h2 : e₂ = toOpenM U g₂ := toOpenM_res hUW g₂
      exact h1.trans (congrArg (pInvU • ·) h2)
    change connOpen V U hUV ((ℰMod.val.map (homOfLE hUW).op).hom s₀) = 0
    rw [hres, connOpen_leibniz]
    have hd_inv : φ pA • dB pInvU = -(pInvU • dB (φ pA)) := by
      have h0 : dB (pInvU * φ pA) = 0 := by rw [hpInvU, Derivation.map_one_eq_zero]
      rw [Derivation.leibniz] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hconn_g2 : (φ pA ^ 2) • connOpen V U hUV (toOpenM U g₂) =
        (φ pA • dB (φ pA)) ⊗ₜ[B] toOpenM U g₂ := connOpen_g2 V U hUV
    have hkill2 : (φ pA ^ 3) •
        (dB pInvU ⊗ₜ[B] toOpenM U g₂ + pInvU • connOpen V U hUV (toOpenM U g₂)) = 0 := by
      have hterm1 : (φ pA ^ 3) • (dB pInvU ⊗ₜ[B] toOpenM U g₂) =
          -((φ pA • dB (φ pA)) ⊗ₜ[B] toOpenM U g₂) := by
        rw [TensorProduct.smul_tmul',
          show φ pA ^ 3 = φ pA ^ 2 * φ pA by ring, mul_smul, hd_inv, smul_neg, ← mul_smul,
          show φ pA ^ 2 * pInvU = φ pA * (pInvU * φ pA) by ring, hpInvU, mul_one,
          TensorProduct.neg_tmul]
      have hterm2 : (φ pA ^ 3) • (pInvU • connOpen V U hUV (toOpenM U g₂)) =
          (φ pA • dB (φ pA)) ⊗ₜ[B] toOpenM U g₂ := by
        rw [← mul_smul, show φ pA ^ 3 * pInvU = φ pA ^ 2 * (pInvU * φ pA) by ring,
          hpInvU, mul_one, hconn_g2]
      rw [smul_add, hterm1, hterm2, neg_add_cancel]
    have hu3 : IsUnit (φ pA ^ 3) := huU.pow 3
    calc dB pInvU ⊗ₜ[B] toOpenM U g₂ + pInvU • connOpen V U hUV (toOpenM U g₂)
        = (↑hu3.unit⁻¹ : B) • ((φ pA ^ 3) •
            (dB pInvU ⊗ₜ[B] toOpenM U g₂ + pInvU • connOpen V U hUV (toOpenM U g₂))) := by
          rw [← mul_smul, hu3.val_inv_mul, one_smul]
      _ = 0 := by rw [hkill2, smul_zero]
  exact ⟨⟨⟨s₀, hs₀_mem⟩, 0, fun h => hs₀_ne (congrArg Subtype.val h)⟩⟩

/-- Every horizontal section on `D(q)` vanishes when `q(r) = q(r + 1) ≠ 0` for `r ∈ {0, 2}`. -/
lemma subsingleton_horizontal_basicOpen (q : A) (hq0 : q.1 ≠ 0)
    (hnode : (q.1.eval 0 ≠ 0) ∨ (q.1.eval 2 ≠ 0)) :
    Subsingleton (OMA.S_mo_417299.horizontalSubgroup myConn (basicOpenX q)) := by
  refine Subsingleton.intro fun s₁ s₂ => ?_
  suffices hzero : ∀ s : OMA.S_mo_417299.horizontalSubgroup myConn (basicOpenX q), s = 0 by
    rw [hzero s₁, hzero s₂]
  intro s
  apply Subtype.ext
  let U : XSch.Opens := basicOpenX q
  let V : SSch.Opens := ⊤
  have hV : IsAffineOpen V := isAffineOpen_top SSch
  have hU : IsAffineOpen U := IsAffineOpen.Spec_basicOpen (R := ACat) q
  have hUV : U ≤ πMor ⁻¹ᵁ V := fun _ _ => trivial
  have hconn0 : connOpen V U hUV s.1 = 0 := by
    have hs2 : connOpen V U hUV ((ℰMod.val.map (homOfLE (le_rfl : U ≤ U)).op).hom s.1) = 0 :=
      s.2 V U hV hU hUV le_rfl
    have hid : ℰMod.val.map (homOfLE (le_rfl : U ≤ U)).op = 𝟙 _ := ℰMod.val.map_id (op U)
    rw [hid] at hs2
    exact hs2
  letI : Algebra Γ(SSch, V) Γ(XSch, U) := (πMor.appLE V U hUV).hom.toAlgebra
  letI : Module Γ(XSch, U) (ℰMod.val.obj (op U)) := OMA.S_mo_417299.secModule ℰMod U
  let B := Γ(XSch, U)
  let K := Γ(SSch, V)
  let B₀ := ((Spec.structureSheaf ACat).obj.obj (op (PrimeSpectrum.basicOpen (q : ACat))) : Type)
  letI : CommRing B₀ := inferInstanceAs
    (CommRing ((Spec.structureSheaf ACat).obj.obj (op (PrimeSpectrum.basicOpen (q : ACat)))))
  letI : Algebra ACat B₀ :=
    StructureSheaf.openAlgebra ACat (op (PrimeSpectrum.basicOpen (q : ACat)))
  have hlocB : IsLocalization.Away (q : ACat) B₀ :=
    StructureSheaf.IsLocalization.to_basicOpen ACat (q : ACat)
  let qC : ACat := q
  let ιM := AlgebraicGeometry.tilde.toOpen MMod (PrimeSpectrum.basicOpen qC)
  haveI : IsLocalizedModule (Submonoid.powers qC) ιM.hom := tilde_toOpen_loc MMod qC
  obtain ⟨⟨f, sqk⟩, hfk⟩ :=
    IsLocalizedModule.mk'_surjective (Submonoid.powers qC) ιM.hom s.1
  obtain ⟨k, hsqk⟩ := sqk.2
  have hqk_s : (toOpenA U q ^ k) • s.1 = toOpenM U f := by
    have hsp := IsLocalizedModule.mk'_cancel' (S := Submonoid.powers qC) ιM.hom f sqk
    have hfk' : IsLocalizedModule.mk' ιM.hom f sqk = s.1 := hfk
    rw [hfk'] at hsp
    have hsp' : toOpenA U sqk.1 • s.1 = toOpenM U f := hsp
    have hsqk' : q ^ k = sqk.1 := hsqk
    rw [← hsqk', map_pow] at hsp'
    exact hsp'
  -- Lift `A →+* RatFunc ℚ` and its derivation `d/dt` to `B = A[q⁻¹]`.
  let ιF : ACat →+* RatFunc ℚ := (algebraMap ℚ[X] (RatFunc ℚ)).comp nodeRing.val.toRingHom
  have hqF : IsUnit (ιF q) :=
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hq0)
  let ψB : B →+* RatFunc ℚ := IsLocalization.Away.lift (S := B₀) (q : ACat) hqF
  have hψB : ∀ a : A, ψB (toOpenA U a) = algebraMap ℚ[X] (RatFunc ℚ) a.1 := fun a =>
    IsLocalization.Away.lift_eq (S := B₀) (q : ACat) hqF a
  have hψq : ψB (toOpenA U q) ≠ 0 := by rw [hψB]; exact hqF.ne_zero
  letI : Module B (RatFunc ℚ) := Module.compHom (RatFunc ℚ) ψB
  letI : Algebra K (RatFunc ℚ) := (ψB.comp (πMor.appLE V U hUV).hom).toAlgebra
  letI : IsScalarTower K B (RatFunc ℚ) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  -- Define the `K`-derivation `δB : B → RatFunc ℚ` extending `Polynomial.derivative`.
  have hmk_surj : ∀ b : B, ∃ (a₀ : A) (m₀ : ℕ), b * toOpenA U (q ^ m₀) = toOpenA U a₀ := fun b => by
    obtain ⟨⟨a₀, s₀⟩, hs₀⟩ :=
      IsLocalization.mk'_surjective (S := B₀) (Submonoid.powers (q : ACat)) (b : B₀)
    obtain ⟨m₀, hm₀⟩ := s₀.2
    refine ⟨a₀, m₀, ?_⟩
    have hsp : IsLocalization.mk' B₀ a₀ s₀ * algebraMap ACat B₀ s₀.1 = algebraMap ACat B₀ a₀ :=
      IsLocalization.mk'_spec B₀ a₀ s₀
    have hs₀' : IsLocalization.mk' B₀ a₀ s₀ = (b : B₀) := hs₀
    rw [hs₀', ← hm₀] at hsp
    exact hsp
  have htoA_eq : ∀ a₁' a₂' : A, toOpenA U a₁' = toOpenA U a₂' →
      ∃ r : ℕ, q ^ r * a₁' = q ^ r * a₂' := fun a₁' a₂' heq => by
    obtain ⟨sr, hsr⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (q : ACat)) B₀).mp heq
    obtain ⟨r, hr⟩ := sr.2
    have hr' : q ^ r = sr.1 := hr
    rw [← hr'] at hsr
    exact ⟨r, hsr⟩
  have hder_loc : ∀ b : B, ∃! y : RatFunc ℚ, ∀ (a : A) (m : ℕ),
      b * toOpenA U (q ^ m) = toOpenA U a →
      y * ψB (toOpenA U (q ^ m)) + ψB b * algebraMap ℚ[X] (RatFunc ℚ) ((q.1 ^ m).derivative) =
        algebraMap ℚ[X] (RatFunc ℚ) a.1.derivative := fun b => by
    obtain ⟨a₀, m₀, hspec⟩ := hmk_surj b
    have hqm0 : ψB (toOpenA U (q ^ m₀)) ≠ 0 := by
      rw [map_pow, map_pow]; exact pow_ne_zero m₀ hψq
    let y₀ : RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ) a₀.1.derivative -
        ψB b * algebraMap ℚ[X] (RatFunc ℚ) ((q.1 ^ m₀).derivative)) /
      ψB (toOpenA U (q ^ m₀))
    refine ⟨y₀, fun a m ham => ?_, fun y hy => ?_⟩
    · have heqB : toOpenA U (a₀ * q ^ m) = toOpenA U (a * q ^ m₀) := by
        simp only [map_mul]
        calc toOpenA U a₀ * toOpenA U (q ^ m)
            = b * toOpenA U (q ^ m₀) * toOpenA U (q ^ m) := by rw [hspec]
          _ = b * toOpenA U (q ^ m) * toOpenA U (q ^ m₀) := by ring
          _ = toOpenA U a * toOpenA U (q ^ m₀) := by rw [ham]
      obtain ⟨r, hr⟩ := htoA_eq _ _ heqB
      have hpoly : a₀.1 * q.1 ^ m = a.1 * q.1 ^ m₀ :=
        mul_left_cancel₀ (pow_ne_zero r hq0) (congrArg Subtype.val hr)
      have hdpoly := congrArg (fun P : ℚ[X] => algebraMap ℚ[X] (RatFunc ℚ) P.derivative) hpoly
      simp only [derivative_mul, map_add, map_mul] at hdpoly
      have hbm : ψB b * ψB (toOpenA U (q ^ m)) = algebraMap ℚ[X] (RatFunc ℚ) a.1 := by
        rw [← map_mul, ham, hψB]
      have hbm0 : ψB b * ψB (toOpenA U (q ^ m₀)) = algebraMap ℚ[X] (RatFunc ℚ) a₀.1 := by
        rw [← map_mul, hspec, hψB]
      have hy0spec : y₀ * ψB (toOpenA U (q ^ m₀)) +
          ψB b * algebraMap ℚ[X] (RatFunc ℚ) ((q.1 ^ m₀).derivative) =
          algebraMap ℚ[X] (RatFunc ℚ) a₀.1.derivative := by
        simp only [y₀, div_mul_cancel₀ _ hqm0]; ring
      apply mul_right_cancel₀ hqm0
      simp only [hψB] at hbm hbm0 hy0spec ⊢
      change (y₀ * algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m) +
          ψB b * algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m).derivative) *
          algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m₀) =
          algebraMap ℚ[X] (RatFunc ℚ) a.1.derivative * algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m₀)
      have hqm_eq : (q ^ m : A).1 = q.1 ^ m := rfl
      have hqm0_eq : (q ^ m₀ : A).1 = q.1 ^ m₀ := rfl
      rw [hqm_eq] at hbm; rw [hqm0_eq] at hbm0 hy0spec
      linear_combination (algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m)) * hy0spec + hdpoly +
        (algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m).derivative) * hbm0 -
        (algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m₀).derivative) * hbm
    · have hsp2 := hy a₀ m₀ hspec
      apply mul_right_cancel₀ hqm0
      simp only [y₀, div_mul_cancel₀ _ hqm0]
      linear_combination hsp2
  let δFun : B → RatFunc ℚ := fun b => (hder_loc b).choose
  have hδ_spec : ∀ (b : B) (a : A) (m : ℕ), b * toOpenA U (q ^ m) = toOpenA U a →
      δFun b * ψB (toOpenA U (q ^ m)) +
        ψB b * algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m).derivative =
        algebraMap ℚ[X] (RatFunc ℚ) a.1.derivative :=
    fun b a m h => (hder_loc b).choose_spec.1 a m h
  have hδA : ∀ a : A, δFun (toOpenA U a) = algebraMap ℚ[X] (RatFunc ℚ) a.1.derivative := fun a => by
    have ha0 := hδ_spec (toOpenA U a) a 0 (by rw [pow_zero, map_one, mul_one])
    simpa only [pow_zero, map_one, mul_one, derivative_one, map_zero, mul_zero, add_zero] using ha0
  have hδ_mul : ∀ x₁ x₂ : B, δFun (x₁ * x₂) = x₁ • δFun x₂ + x₂ • δFun x₁ := fun x₁ x₂ => by
    obtain ⟨a₁', m₁, hs1⟩ := hmk_surj x₁
    obtain ⟨a₂', m₂, hs2⟩ := hmk_surj x₂
    have h1 := hδ_spec x₁ a₁' m₁ hs1
    have h2 := hδ_spec x₂ a₂' m₂ hs2
    have h12 := hδ_spec (x₁ * x₂) (a₁' * a₂') (m₁ + m₂) (by
      rw [pow_add, map_mul, map_mul]
      calc x₁ * x₂ * (toOpenA U (q ^ m₁) * toOpenA U (q ^ m₂))
          = (x₁ * toOpenA U (q ^ m₁)) * (x₂ * toOpenA U (q ^ m₂)) := by ring
        _ = toOpenA U a₁' * toOpenA U a₂' := by rw [hs1, hs2])
    have hnz : ψB (toOpenA U (q ^ (m₁ + m₂))) ≠ 0 := by
      rw [map_pow, map_pow]; exact pow_ne_zero _ hψq
    apply mul_right_cancel₀ hnz
    change δFun (x₁ * x₂) * ψB (toOpenA U (q ^ (m₁ + m₂))) =
      (ψB x₁ * δFun x₂ + ψB x₂ * δFun x₁) * ψB (toOpenA U (q ^ (m₁ + m₂)))
    have hp1 : ψB x₁ * ψB (toOpenA U (q ^ m₁)) = ψB (toOpenA U a₁') := by rw [← map_mul, hs1]
    have hp2 : ψB x₂ * ψB (toOpenA U (q ^ m₂)) = ψB (toOpenA U a₂') := by rw [← map_mul, hs2]
    have hd12 : algebraMap ℚ[X] (RatFunc ℚ) (a₁' * a₂').1.derivative =
        ψB (toOpenA U a₁') * algebraMap ℚ[X] (RatFunc ℚ) a₂'.1.derivative +
        ψB (toOpenA U a₂') * algebraMap ℚ[X] (RatFunc ℚ) a₁'.1.derivative := by
      simp only [hψB]; change algebraMap ℚ[X] (RatFunc ℚ) (a₁'.1 * a₂'.1).derivative = _
      simp only [derivative_mul, map_add, map_mul]; ring
    have hdq : algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ (m₁ + m₂)).derivative =
        ψB (toOpenA U (q ^ m₁)) * algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m₂).derivative +
        ψB (toOpenA U (q ^ m₂)) * algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m₁).derivative := by
      simp only [hψB, pow_add, derivative_mul, map_add, map_mul]
      change _ = algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m₁) * _ +
        algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ m₂) * _; ring
    have hqadd : ψB (toOpenA U (q ^ (m₁ + m₂))) =
        ψB (toOpenA U (q ^ m₁)) * ψB (toOpenA U (q ^ m₂)) := by rw [pow_add, map_mul, map_mul]
    have hψmul : ψB (x₁ * x₂) = ψB x₁ * ψB x₂ := map_mul ψB x₁ x₂
    rw [hψmul, hqadd, hdq, hd12] at h12
    rw [hqadd]
    linear_combination h12 - ψB x₁ * ψB (toOpenA U (q ^ m₁)) * h2 -
      ψB x₂ * ψB (toOpenA U (q ^ m₂)) * h1 -
      algebraMap ℚ[X] (RatFunc ℚ) a₂'.1.derivative * hp1 -
      algebraMap ℚ[X] (RatFunc ℚ) a₁'.1.derivative * hp2
  have hδ_add : ∀ x₁ x₂ : B, δFun (x₁ + x₂) = δFun x₁ + δFun x₂ := fun x₁ x₂ => by
    obtain ⟨a₁', m₁, hs1⟩ := hmk_surj x₁
    obtain ⟨a₂', m₂, hs2⟩ := hmk_surj x₂
    have h1 := hδ_spec x₁ (a₁' * q ^ m₂) (m₁ + m₂) (by
      rw [pow_add, map_mul, map_mul, ← mul_assoc, hs1])
    have h2 := hδ_spec x₂ (a₂' * q ^ m₁) (m₁ + m₂) (by
      rw [pow_add, map_mul, map_mul, mul_comm (toOpenA U (q ^ m₁)), ← mul_assoc, hs2])
    have h12 := hδ_spec (x₁ + x₂) (a₁' * q ^ m₂ + a₂' * q ^ m₁) (m₁ + m₂) (by
      rw [add_mul, map_add, pow_add, map_mul, map_mul, map_mul, ← mul_assoc, hs1,
        show x₂ * (toOpenA U (q ^ m₁) * toOpenA U (q ^ m₂)) =
          (x₂ * toOpenA U (q ^ m₂)) * toOpenA U (q ^ m₁) by ring, hs2])
    have hnz : ψB (toOpenA U (q ^ (m₁ + m₂))) ≠ 0 := by
      rw [map_pow, map_pow]; exact pow_ne_zero _ hψq
    apply mul_right_cancel₀ hnz
    have hψadd : ψB (x₁ + x₂) = ψB x₁ + ψB x₂ := map_add ψB x₁ x₂
    rw [hψadd] at h12
    have hda : algebraMap ℚ[X] (RatFunc ℚ) (a₁' * q ^ m₂ + a₂' * q ^ m₁).1.derivative =
        algebraMap ℚ[X] (RatFunc ℚ) (a₁' * q ^ m₂).1.derivative +
        algebraMap ℚ[X] (RatFunc ℚ) (a₂' * q ^ m₁).1.derivative := by
      change algebraMap ℚ[X] (RatFunc ℚ)
        ((a₁' * q ^ m₂).1 + (a₂' * q ^ m₁).1).derivative = _
      rw [derivative_add, map_add]
    rw [hda] at h12
    linear_combination h12 - h1 - h2
  have hδK : ∀ c : K, δFun (algebraMap K B c) = 0 := fun c => by
    let r : ℚ := (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom.hom c
    have hcr : (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom r = c :=
      RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom_inv_id) c
    rw [← hcr]
    have hrc : toOpenQ V r = (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom r := by
      simp only [toOpenQ, RingHom.comp_apply]
      have hid : SSch.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op = 𝟙 _ :=
        SSch.presheaf.map_id (op ⊤)
      rw [hid]; rfl
    change δFun ((πMor.appLE V U hUV).hom ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom r)) = 0
    rw [← hrc, ← toOpenA_algebraMap_rat V U hUV r, hδA]
    change algebraMap ℚ[X] (RatFunc ℚ) (C r).derivative = 0
    simp
  let δDer : Derivation K B (RatFunc ℚ) :=
    { toFun := δFun
      map_add' := hδ_add
      map_smul' := fun c b => by
        rw [Algebra.smul_def, hδ_mul, hδK c, smul_zero, add_zero]; rfl
      map_one_eq_zero' := by
        change δFun 1 = 0
        rw [← map_one (toOpenA U), hδA]; simp
      leibniz' := fun b₁ b₂ => by
        change δFun (b₁ * b₂) = b₁ • δFun b₂ + b₂ • δFun b₁
        rw [hδ_mul, add_comm] }
  let δL : KaehlerDifferential K B →ₗ[B] RatFunc ℚ := δDer.liftKaehlerDifferential
  have hδL_D : ∀ b : B, δL (KaehlerDifferential.D K B b) = δFun b :=
    δDer.liftKaehlerDifferential_comp_D
  -- Define `evM : ℰ(U) →ₗ[B] RatFunc ℚ` sending `toOpenM U m ↦ m.1`.
  let evM : ℰMod.val.obj (op U) →ₗ[B] RatFunc ℚ :=
    { toFun := fun e =>
        ψB (toOpenA U u₁ * mulGSec g₁ U e) * algebraMap ℚ[X] (RatFunc ℚ) g₁.1 +
        ψB (toOpenA U u₂ * mulGSec g₂ U e) * algebraMap ℚ[X] (RatFunc ℚ) g₂.1
      map_add' := fun e₁ e₂ => by simp only [map_add, mul_add, add_mul]; ring
      map_smul' := fun b e => by
        simp only [LinearMap.map_smul, smul_eq_mul, map_mul]
        change _ = ψB b * _; ring }
  have hevM_toOpen : ∀ m : M, evM (toOpenM U m) = algebraMap ℚ[X] (RatFunc ℚ) m.1 := fun m => by
    simp only [evM, LinearMap.coe_mk, AddHom.coe_mk, mulGSec_toOpenM, hψB, ← map_mul, ← map_add]
    congr 1
    exact congrArg Subtype.val (decomp_M m)
  let pairMap : TensorProduct B (KaehlerDifferential K B) (ℰMod.val.obj (op U)) →+ RatFunc ℚ :=
    TensorProduct.liftAddHom
      { toFun := fun ω =>
          { toFun := fun e => δL ω * evM e
            map_zero' := by simp
            map_add' := fun e₁ e₂ => by simp [map_add, mul_add] }
        map_zero' := by ext; simp
        map_add' := fun ω₁ ω₂ => by ext; simp [map_add, add_mul] }
      fun b ω e => by
        change δL (b • ω) * evM e = δL ω * evM (b • e)
        rw [δL.map_smul, evM.map_smul]
        change (ψB b * δL ω) * evM e = δL ω * (ψB b * evM e); ring
  have hpair_f : pairMap (connOpen V U hUV (toOpenM U f)) =
      algebraMap ℚ[X] (RatFunc ℚ) f.1.derivative := by
    have hpair_tmul : ∀ (ω : KaehlerDifferential K B) (e : ℰMod.val.obj (op U)),
        pairMap (ω ⊗ₜ[B] e) = δL ω * evM e := fun _ _ => rfl
    have hδL_smul : ∀ (b : B) (ω : KaehlerDifferential K B),
        δL (b • ω) = ψB b * δL ω := fun b ω => δL.map_smul b ω
    have hδD_A : ∀ a : A,
        δL (KaehlerDifferential.D Γ(SSch, V) Γ(XSch, U) (toOpenA U a)) =
          algebraMap ℚ[X] (RatFunc ℚ) a.1.derivative :=
      fun a => (hδL_D (toOpenA U a)).trans (hδA a)
    change pairMap (connFun V U hUV (toOpenM U f)) = _
    dsimp only [connFun]
    rw [map_add pairMap, hpair_tmul, hpair_tmul]
    simp only [map_sub, hδL_smul, mulGSec_toOpenM, hδD_A, hevM_toOpen, map_mul, hψB]
    simp only [← map_mul, ← map_sub, ← map_add]
    apply congrArg (algebraMap ℚ[X] (RatFunc ℚ))
    have hcalc : ∀ (w : A) (g : M),
        (w.1 * (g.1 * g.1) * (f.1 * g.1).derivative -
          C (1 / 2 : ℚ) * w.1 * (f.1 * g.1) * (g.1 * g.1).derivative) * g.1 =
        w.1 * (g.1 * g.1) ^ 2 * f.1.derivative := fun w g => by
      simp only [derivative_mul]
      have h2 : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
        rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2, ← C_mul]; norm_num
      linear_combination w.1 * f.1 * g.1 ^ 3 * g.1.derivative * (1 - h2)
    have ht1 : (w₁.1 * a₁.1 * (mulM f g₁).1.derivative -
        (algebraMap ℚ A (1 / 2 : ℚ)).1 * w₁.1 * (mulM f g₁).1 * a₁.1.derivative) * g₁.1 =
        w₁.1 * a₁.1 ^ 2 * f.1.derivative := hcalc w₁ g₁
    have ht2 : (w₂.1 * a₂.1 * (mulM f g₂).1.derivative -
        (algebraMap ℚ A (1 / 2 : ℚ)).1 * w₂.1 * (mulM f g₂).1 * a₂.1.derivative) * g₂.1 =
        w₂.1 * a₂.1 ^ 2 * f.1.derivative := hcalc w₂ g₂
    have hb : w₁.1 * a₁.1 ^ 2 + w₂.1 * a₂.1 ^ 2 = 1 := congrArg Subtype.val bezout_w
    rw [ht1, ht2, ← add_mul, hb, one_mul]
  have hconn_f : connOpen V U hUV (toOpenM U f) =
      (KaehlerDifferential.D K B (toOpenA U (q ^ k))) ⊗ₜ[B] s.1 := by
    rw [← hqk_s, ← map_pow, connOpen_leibniz, hconn0, smul_zero, add_zero]
  have hev_s : evM s.1 * algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ k) =
      algebraMap ℚ[X] (RatFunc ℚ) f.1 := by
    have := congrArg evM hqk_s
    rw [evM.map_smul, hevM_toOpen] at this
    change ψB (toOpenA U q ^ k) * evM s.1 = _ at this
    rw [← map_pow, hψB] at this
    change algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ k) * evM s.1 = _ at this
    rwa [mul_comm]
  have hode : f.1.derivative * q.1 ^ k = f.1 * (q.1 ^ k).derivative := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    have hp := congrArg pairMap hconn_f
    rw [hpair_f] at hp
    simp only [pairMap, TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      hδL_D, hδA] at hp
    change algebraMap ℚ[X] (RatFunc ℚ) f.1.derivative =
      algebraMap ℚ[X] (RatFunc ℚ) (q.1 ^ k).derivative * evM s.1 at hp
    simp only [map_mul]
    rw [hp, mul_assoc, hev_s, mul_comm]
  -- `f' * Q = f * Q'` in `ℚ[X]` with `Q ≠ 0` forces `f = C c * Q`!
  have hconst : ∃ c : ℚ, f.1 = C c * q.1 ^ k := by
    let Q : ℚ[X] := q.1 ^ k
    have hQ0 : Q ≠ 0 := pow_ne_zero k hq0
    have hodeQ : f.1.derivative * Q = f.1 * Q.derivative := hode
    by_cases hf0 : f.1 = 0
    · exact ⟨0, by simp [hf0]⟩
    · have hdeg : f.1.natDegree = Q.natDegree := by
        by_contra hne
        by_cases hQdeg : Q.natDegree = 0
        · have hQeq := eq_C_of_natDegree_eq_zero hQdeg
          have hode' := hodeQ
          rw [hQeq, derivative_C, mul_zero] at hode'
          have hfd0 : f.1.derivative = 0 := (mul_eq_zero.mp hode').resolve_right (hQeq ▸ hQ0)
          rw [natDegree_eq_zero_of_derivative_eq_zero hfd0, hQdeg] at hne
          exact hne rfl
        · by_cases hfdeg : f.1.natDegree = 0
          · have hfeq := eq_C_of_natDegree_eq_zero hfdeg
            have hode' := hodeQ
            rw [hfeq, derivative_C, zero_mul] at hode'
            have hQd0 : Q.derivative = 0 := (mul_eq_zero.mp hode'.symm).resolve_left (hfeq ▸ hf0)
            exact hQdeg (natDegree_eq_zero_of_derivative_eq_zero hQd0)
          · have hlc_eq : (f.1 * Q.derivative).leadingCoeff =
                (f.1.derivative * Q).leadingCoeff := by rw [hodeQ]
            rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_derivative,
              leadingCoeff_derivative,
              show f.1.leadingCoeff * (Q.leadingCoeff * (Q.natDegree : ℚ)) =
                f.1.leadingCoeff * Q.leadingCoeff * (Q.natDegree : ℚ) by ring,
              show f.1.leadingCoeff * (f.1.natDegree : ℚ) * Q.leadingCoeff =
                f.1.leadingCoeff * Q.leadingCoeff * (f.1.natDegree : ℚ) by ring] at hlc_eq
            have hprod0 : f.1.leadingCoeff * Q.leadingCoeff ≠ 0 :=
              mul_ne_zero (leadingCoeff_ne_zero.mpr hf0) (leadingCoeff_ne_zero.mpr hQ0)
            exact hne (Nat.cast_injective (R := ℚ) (mul_left_cancel₀ hprod0 hlc_eq).symm)
      let c : ℚ := f.1.leadingCoeff / Q.leadingCoeff
      have hc0 : c ≠ 0 :=
        div_ne_zero (leadingCoeff_ne_zero.mpr hf0) (leadingCoeff_ne_zero.mpr hQ0)
      refine ⟨c, ?_⟩
      let g : ℚ[X] := f.1 - C c * Q
      suffices hg : g = 0 from sub_eq_zero.mp hg
      by_contra hg0
      have hode_g : g.derivative * Q = g * Q.derivative := by
        simp only [g, derivative_sub, derivative_C_mul, sub_mul, hodeQ, mul_assoc]
        ring
      have hglt : g.natDegree < Q.natDegree := by
        have hcQ0 : C c * Q ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc0) hQ0
        have hcQ_deg : f.1.degree = (C c * Q).degree := by
          rw [degree_eq_natDegree hf0, degree_eq_natDegree hcQ0, natDegree_C_mul hc0, hdeg]
        have hlead : f.1.leadingCoeff = (C c * Q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hQ0)]
        have hdeg_lt : g.degree < Q.degree := by
          rw [degree_eq_natDegree hQ0, ← hdeg, ← degree_eq_natDegree hf0]
          exact degree_sub_lt_left hcQ_deg hf0 hlead
        exact natDegree_lt_natDegree hg0 hdeg_lt
      have hQpos : 0 < Q.natDegree := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hglt; exact Nat.not_lt_zero _ hglt
      by_cases hgdeg : g.natDegree = 0
      · have hgeq := eq_C_of_natDegree_eq_zero hgdeg
        rw [hgeq, derivative_C, zero_mul] at hode_g
        have hQd0 := (mul_eq_zero.mp hode_g.symm).resolve_left (hgeq ▸ hg0)
        exact hQpos.ne' (natDegree_eq_zero_of_derivative_eq_zero hQd0)
      · have hlc := congrArg leadingCoeff hode_g
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_derivative,
          leadingCoeff_derivative] at hlc
        have hprod : g.leadingCoeff * Q.leadingCoeff ≠ 0 :=
          mul_ne_zero (leadingCoeff_ne_zero.mpr hg0) (leadingCoeff_ne_zero.mpr hQ0)
        have hnat : g.natDegree = Q.natDegree := Nat.cast_injective (R := ℚ)
          (mul_left_cancel₀ hprod (by linear_combination hlc))
        exact hglt.ne hnat
  obtain ⟨c, hfc⟩ := hconst
  have hc0 : c = 0 := by
    rcases hnode with h0 | h2
    · have he0 := congrArg (eval 0) hfc
      have he1 := congrArg (eval 1) hfc
      simp only [eval_mul, eval_C, eval_pow, q.2.1] at he0 he1
      have hanti := f.2.1
      rw [he0, he1] at hanti
      have hq10 : q.1.eval 1 ≠ 0 := q.2.1 ▸ h0
      have : (2 : ℚ) * (c * q.1.eval 1 ^ k) = 0 := by linear_combination hanti
      exact ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))).resolve_right
        (pow_ne_zero k hq10))
    · have he2 := congrArg (eval 2) hfc
      have he3 := congrArg (eval 3) hfc
      simp only [eval_mul, eval_C, eval_pow, q.2.2] at he2 he3
      have hanti := f.2.2
      rw [he2, he3] at hanti
      have hq30 : q.1.eval 3 ≠ 0 := q.2.2 ▸ h2
      have : (2 : ℚ) * (c * q.1.eval 3 ^ k) = 0 := by linear_combination hanti
      exact ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))).resolve_right
        (pow_ne_zero k hq30))
  have hf0 : f = 0 := Subtype.ext (by simp [hfc, hc0])
  have huq : IsUnit (toOpenA U q ^ k) := (isUnit_on_le_basicOpen (le_rfl : U ≤ basicOpenX q)).pow k
  calc s.1 = (↑huq.unit⁻¹ : B) • ((toOpenA U q ^ k) • s.1) := by
        rw [← mul_smul, huq.val_inv_mul, one_smul]
    _ = 0 := by rw [hqk_s, hf0, show toOpenM U 0 = 0 from map_zero _, smul_zero]

lemma subsingleton_U₁ :
    Subsingleton (OMA.S_mo_417299.horizontalSubgroup myConn U₁) :=
  subsingleton_horizontal_basicOpen q₁
    (fun h => by have := congrArg (eval 2) h; norm_num [q₁] at this)
    (Or.inr (by norm_num [q₁]))

lemma subsingleton_U₂ :
    Subsingleton (OMA.S_mo_417299.horizontalSubgroup myConn U₂) :=
  subsingleton_horizontal_basicOpen q₂
    (fun h => by have := congrArg (eval 0) h; norm_num [q₂] at this)
    (Or.inl (by norm_num [q₂]))

/-! ## 5. Mayer–Vietoris implies `H¹(X, ℰ^∇)` is nontrivial -/

def H'zeroEquiv (F : Sheaf (Opens.grothendieckTopology XSch) AddCommGrpCat.{0}) (W : XSch.Opens) :
    (F.H' 0 W : Type) ≃+ (F.obj.obj (op W) : Type) := by
  let J := Opens.grothendieckTopology XSch
  let L : XSch.Opensᵒᵖ ⥤ AddCommGrpCat.{0} := yoneda.obj W ⋙ AddCommGrpCat.free
  refine Abelian.Ext.addEquiv₀.trans ?_
  refine ((sheafificationAdjunction J AddCommGrpCat.{0}).homAddEquiv L F).trans ?_
  exact
    { toFun := fun η => (η.app (op W)).hom (FreeAbelianGroup.of (𝟙 W))
      invFun := fun x =>
        { app := fun Y => AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun f : Y.unop ⟶ W =>
            (F.obj.map f.op).hom x)
          naturality := fun {Y₁ Y₂} g => AddCommGrpCat.ext fun z => by
            let lhs : FreeAbelianGroup (Y₁.unop ⟶ W) →+ (F.obj.obj Y₂ : Type) :=
              (L.map g ≫ AddCommGrpCat.ofHom
                (FreeAbelianGroup.lift fun f : Y₂.unop ⟶ W => (F.obj.map f.op).hom x)).hom
            let rhs : FreeAbelianGroup (Y₁.unop ⟶ W) →+ (F.obj.obj Y₂ : Type) :=
              (AddCommGrpCat.ofHom
                (FreeAbelianGroup.lift fun f : Y₁.unop ⟶ W => (F.obj.map f.op).hom x) ≫
                F.obj.map g).hom
            change lhs z = rhs z
            refine FreeAbelianGroup.induction_on z (by rw [map_zero, map_zero])
              (fun f => ?_)
              (fun f ih => by rw [map_neg, map_neg, ih])
              (fun a b ha hb => by rw [map_add, map_add, ha, hb])
            have hl : lhs (FreeAbelianGroup.of f) = (F.obj.map (g.unop ≫ f).op).hom x := by
              change FreeAbelianGroup.lift (fun h : Y₂.unop ⟶ W => (F.obj.map h.op).hom x)
                (FreeAbelianGroup.map (fun h : Y₁.unop ⟶ W => g.unop ≫ h)
                  (FreeAbelianGroup.of f)) = _
              rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of]
            have hr : rhs (FreeAbelianGroup.of f) =
                (F.obj.map g).hom ((F.obj.map f.op).hom x) := by
              change (F.obj.map g).hom
                (FreeAbelianGroup.lift (fun h : Y₁.unop ⟶ W => (F.obj.map h.op).hom x)
                  (FreeAbelianGroup.of f)) = _
              rw [FreeAbelianGroup.lift_apply_of]
            rw [hl, hr, op_comp, F.obj.map_comp]; rfl }
      left_inv := fun η => by
        ext Y z
        let lhs : FreeAbelianGroup (Y.unop ⟶ W) →+ (F.obj.obj Y : Type) :=
          FreeAbelianGroup.lift fun f : Y.unop ⟶ W =>
            (F.obj.map f.op).hom ((η.app (op W)).hom (FreeAbelianGroup.of (𝟙 W)))
        let rhs : FreeAbelianGroup (Y.unop ⟶ W) →+ (F.obj.obj Y : Type) := (η.app Y).hom
        change lhs z = rhs z
        refine FreeAbelianGroup.induction_on z (by rw [map_zero, map_zero]) (fun f => ?_)
          (fun f ih => by rw [map_neg, map_neg, ih])
          (fun a b ha hb => by rw [map_add, map_add, ha, hb])
        have hnat := congrArg (fun k => k.hom (FreeAbelianGroup.of (𝟙 W))) (η.naturality f.op)
        have hl : lhs (FreeAbelianGroup.of f) =
            (F.obj.map f.op).hom ((η.app (op W)).hom (FreeAbelianGroup.of (𝟙 W))) :=
          FreeAbelianGroup.lift_apply_of _ f
        have hr : (L.map f.op ≫ η.app Y).hom (FreeAbelianGroup.of (𝟙 W)) =
            rhs (FreeAbelianGroup.of f) := by
          change rhs (FreeAbelianGroup.map (fun h : W ⟶ W => f ≫ h)
            (FreeAbelianGroup.of (𝟙 W))) = _
          rw [FreeAbelianGroup.map_of_apply, Category.comp_id]
        exact hl.trans (hnat.symm.trans hr)
      right_inv := fun x => by
        change FreeAbelianGroup.lift (fun f : W ⟶ W => (F.obj.map f.op).hom x)
          (FreeAbelianGroup.of (𝟙 W)) = x
        rw [FreeAbelianGroup.lift_apply_of, op_id, F.obj.map_id]; rfl
      map_add' := fun _ _ => rfl }

def H'topIsoH (F : Sheaf (Opens.grothendieckTopology XSch) AddCommGrpCat.{0}) (n : ℕ) :
    (F.H' n ⊤ : Type) ≃ (Sheaf.H F n : Type) := by
  let J := Opens.grothendieckTopology XSch
  let P₁ : XSch.Opensᵒᵖ ⥤ AddCommGrpCat.{0} := yoneda.obj (⊤ : XSch.Opens) ⋙ AddCommGrpCat.free
  let P₂ : XSch.Opensᵒᵖ ⥤ AddCommGrpCat.{0} :=
    (Functor.const _).obj (AddCommGrpCat.of (ULift.{0} ℤ))
  let toZ (Y : XSch.Opensᵒᵖ) : FreeAbelianGroup (Y.unop ⟶ ⊤) →+ ULift.{0} ℤ :=
    FreeAbelianGroup.lift fun _ => ULift.up (1 : ℤ)
  let fromZ (Y : XSch.Opensᵒᵖ) : ULift.{0} ℤ →+ FreeAbelianGroup (Y.unop ⟶ ⊤) :=
    { toFun := fun z => z.down • FreeAbelianGroup.of (homOfLE le_top : Y.unop ⟶ ⊤)
      map_zero' := zero_smul _ _
      map_add' := fun a b => add_smul a.down b.down _ }
  have eP : P₁ ≅ P₂ := NatIso.ofComponents
    (fun Y => AddEquiv.toAddCommGrpIso
      { toFun := toZ Y
        invFun := fromZ Y
        left_inv := fun x => by
          change fromZ Y (toZ Y x) = x
          refine FreeAbelianGroup.induction_on x (by rw [map_zero, map_zero])
            (fun f => by
              have hf : (f : Y.unop ⟶ ⊤) = homOfLE (le_top : Y.unop ≤ ⊤) :=
                @Subsingleton.elim (Y.unop ⟶ ⊤) inferInstance f (homOfLE le_top)
              subst hf
              have h1 : toZ Y (FreeAbelianGroup.of (homOfLE (le_top : Y.unop ≤ ⊤))) =
                  ULift.up 1 := FreeAbelianGroup.lift_apply_of _ _
              change (toZ Y (FreeAbelianGroup.of (homOfLE (le_top : Y.unop ≤ ⊤)))).down •
                FreeAbelianGroup.of (homOfLE (le_top : Y.unop ≤ ⊤)) = _
              rw [h1]
              exact one_zsmul (FreeAbelianGroup.of (homOfLE (le_top : Y.unop ≤ ⊤))))
            (fun f ih => by rw [map_neg, map_neg, ih])
            (fun a b ha hb => by rw [map_add, map_add, ha, hb])
        right_inv := fun ⟨z⟩ => by
          apply ULift.ext
          change (toZ Y (z • FreeAbelianGroup.of (homOfLE le_top))).down = z
          rw [map_zsmul, show toZ Y (FreeAbelianGroup.of (homOfLE le_top)) = ULift.up 1 from
            FreeAbelianGroup.lift_apply_of _ _]
          change z * 1 = z
          exact mul_one z
        map_add' := map_add (toZ Y) })
    (fun {Y₁ Y₂} g => AddCommGrpCat.ext fun x => by
      let lhs : FreeAbelianGroup (Y₁.unop ⟶ ⊤) →+ ULift.{0} ℤ :=
        (toZ Y₂).comp (FreeAbelianGroup.map fun h : Y₁.unop ⟶ ⊤ => g.unop ≫ h)
      change lhs x = toZ Y₁ x
      refine FreeAbelianGroup.induction_on x (by rw [map_zero, map_zero])
        (fun f => by
          change toZ Y₂ (FreeAbelianGroup.map _ (FreeAbelianGroup.of f)) =
            toZ Y₁ (FreeAbelianGroup.of f)
          rw [FreeAbelianGroup.map_of_apply]
          exact (FreeAbelianGroup.lift_apply_of _ _).trans (FreeAbelianGroup.lift_apply_of _ _).symm)
        (fun _ ih => by rw [map_neg, map_neg, ih])
        (fun _ _ ha hb => by rw [map_add, map_add, ha, hb]))
  let eS : (presheafToSheaf J AddCommGrpCat.{0}).obj P₁ ≅
      (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) :=
    (presheafToSheaf J AddCommGrpCat.{0}).mapIso eP
  exact
    { toFun := fun α => (Abelian.Ext.mk₀ eS.inv).comp α (zero_add n)
      invFun := fun β => (Abelian.Ext.mk₀ eS.hom).comp β (zero_add n)
      left_inv := fun α => by
        dsimp only
        rw [← Abelian.Ext.comp_assoc_of_second_deg_zero (Abelian.Ext.mk₀ eS.hom)
            (Abelian.Ext.mk₀ eS.inv) α (zero_add n),
          Abelian.Ext.mk₀_comp_mk₀, eS.hom_inv_id]
        exact Abelian.Ext.mk₀_id_comp α
      right_inv := fun β => by
        dsimp only
        rw [← Abelian.Ext.comp_assoc_of_second_deg_zero (Abelian.Ext.mk₀ eS.inv)
            (Abelian.Ext.mk₀ eS.hom) β (zero_add n),
          Abelian.Ext.mk₀_comp_mk₀, eS.inv_hom_id]
        exact Abelian.Ext.mk₀_id_comp β }

theorem not_subsingleton_H1 :
    ¬ Subsingleton (Sheaf.H (OMA.S_mo_417299.horizontalSheaf myConn) 1) := by
  let J := Opens.grothendieckTopology XSch
  let F := OMA.S_mo_417299.horizontalSheaf myConn
  have : IsIso (toSheafify J (OMA.S_mo_417299.horizontalPresheaf myConn)) :=
    isIso_toSheafify J isSheaf_horizontalPresheaf
  have eF : F.obj ≅ OMA.S_mo_417299.horizontalPresheaf myConn :=
    (asIso (toSheafify J (OMA.S_mo_417299.horizontalPresheaf myConn))).symm
  have hSub1 : Subsingleton (F.H' 0 U₁) :=
    (H'zeroEquiv F U₁).trans (eF.app (op U₁)).addCommGroupIsoToAddEquiv |>.subsingleton_congr.mpr
      subsingleton_U₁
  have hSub2 : Subsingleton (F.H' 0 U₂) :=
    (H'zeroEquiv F U₂).trans (eF.app (op U₂)).addCommGroupIsoToAddEquiv |>.subsingleton_congr.mpr
      subsingleton_U₂
  have hNon : Nontrivial (F.H' 0 (U₁ ⊓ U₂)) :=
    ((H'zeroEquiv F (U₁ ⊓ U₂)).trans
      (eF.app (op (U₁ ⊓ U₂))).addCommGroupIsoToAddEquiv).toEquiv.nontrivial_congr.mpr
      nontrivial_horizontal_inter
  let S := Opens.mayerVietorisSquare U₁ U₂
  have hex : (ShortComplex.mk (S.fromBiprod F 0) (S.δ F 0 1 (zero_add 1))
      (S.fromBiprod_δ F 0 1 (zero_add 1))).Exact :=
    (S.sequence_exact F 0 1 (zero_add 1)).exact 1
  have hf0 : S.fromBiprod F 0 = 0 := by
    apply biprod.hom_ext'
    · ext x; exact congrArg _ (hSub1.elim x 0) |>.trans (map_zero _)
    · ext x; exact congrArg _ (hSub2.elim x 0) |>.trans (map_zero _)
  have : Mono (S.δ F 0 1 (zero_add 1)) := hex.mono_g hf0
  have hinj : Function.Injective (S.δ F 0 1 (zero_add 1)).hom :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  obtain ⟨c, hc⟩ := exists_ne (0 : F.H' 0 (U₁ ⊓ U₂))
  have hδc : (S.δ F 0 1 (zero_add 1)).hom c ≠ 0 := fun h =>
    hc (hinj (h.trans (map_zero _).symm))
  have hNonTop : Nontrivial (F.H' 1 ⊤) := by
    have hX4 : S.X₄ = ⊤ := U₁_sup_U₂
    rw [← hX4]
    exact ⟨⟨(S.δ F 0 1 (zero_add 1)).hom c, 0, hδc⟩⟩
  intro hSub
  have : Nontrivial (Sheaf.H F 1) := (H'topIsoH F 1).symm.nontrivial
  exact not_subsingleton (Sheaf.H F 1) hSub

end

end Mo417299Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417299.main) := fun h =>
  Mo417299Proof.not_subsingleton_H1
    (h Mo417299Proof.XSch Mo417299Proof.SSch Mo417299Proof.charZero_X Mo417299Proof.charZero_S
      Mo417299Proof.πMor Mo417299Proof.ℰMod Mo417299Proof.isFiniteLocallyFree_ℰ
      Mo417299Proof.myConn)
