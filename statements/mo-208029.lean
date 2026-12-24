import Mathlib

open scoped TensorProduct

noncomputable section

namespace OMA.S_mo_208029

/-- The inhomogeneous group-cochain differential on raw functions `(Fin n → G) → M`
for a group `G` acting distributively on an abelian group `M`. -/
def cochainDiffFun (G M : Type*) [Monoid G] [AddCommGroup M] [DistribMulAction G M]
    (n : ℕ) (f : (Fin n → G) → M) (g : Fin (n + 1) → G) : M :=
  g 0 • f (fun i => g i.succ) +
    (Finset.univ.sum fun j : Fin n =>
      ((-1 : ℤ) ^ (j.val + 1)) •
        f (fun i =>
          if i.val < j.val then g i.castSucc
          else if i.val = j.val then g i.castSucc * g i.succ
          else g i.succ)) +
    ((-1 : ℤ) ^ (n + 1)) • f (fun i => g i.castSucc)

/-- The inhomogeneous group-cochain differential as an additive homomorphism on raw cochains. -/
def cochainDiffHom (G M : Type*) [Monoid G] [AddCommGroup M] [DistribMulAction G M]
    (n : ℕ) : ((Fin n → G) → M) →+ ((Fin (n + 1) → G) → M) where
  toFun := cochainDiffFun G M n
  map_zero' :=
    funext fun g =>
      Eq.trans
        (congrArg₂ (· + ·)
          (Eq.trans
            (congrArg₂ (· + ·) (smul_zero (g 0))
              (Eq.trans
                (Finset.sum_congr rfl fun _ _ => zsmul_zero _)
                Finset.sum_const_zero))
            (add_zero 0))
          (zsmul_zero _))
        (add_zero 0)
  map_add' _ _ :=
    funext fun g =>
      Eq.trans
        (congrArg₂ (· + ·)
          (Eq.trans
            (congrArg₂ (· + ·)
              (smul_add (g 0) _ _)
              (Eq.trans
                (Finset.sum_congr rfl fun _ _ => zsmul_add _ _ _)
                Finset.sum_add_distrib))
            (add_add_add_comm _ _ _ _))
          (zsmul_add _ _ _))
        (add_add_add_comm _ _ _ _)

/-- Continuous (locally constant) inhomogeneous `n`-cocycles of a topological group `G`
with values in a discrete `G`-module `M`. -/
def ContCocycles (G M : Type*) [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [DistribMulAction G M] (n : ℕ) :
    AddSubgroup (LocallyConstant (Fin n → G) M) :=
  ((cochainDiffHom G M n).comp LocallyConstant.coeFnAddMonoidHom).ker

/-- Continuous inhomogeneous `n`-coboundaries inside `ContCocycles G M n`. -/
def ContCoboundaries (G M : Type*) [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [DistribMulAction G M] :
    (n : ℕ) → AddSubgroup (ContCocycles G M n)
  | 0 => ⊥
  | k + 1 =>
    (((cochainDiffHom G M k).comp LocallyConstant.coeFnAddMonoidHom).range).comap
      (LocallyConstant.coeFnAddMonoidHom.comp (ContCocycles G M (k + 1)).subtype)

/-- Continuous group cohomology `H^n_cts(G, M)` of a topological group `G`
acting on a discrete abelian group `M`. -/
def ContCohomology (G M : Type*) [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [DistribMulAction G M] (n : ℕ) : Type _ :=
  ContCocycles G M n ⧸ ContCoboundaries G M n

instance instAddCommGroupContCohomology (G M : Type*) {_ : Monoid G} {_ : TopologicalSpace G}
    {_ : AddCommGroup M} {_ : DistribMulAction G M} (n : ℕ) :
    AddCommGroup (ContCohomology G M n) :=
  QuotientAddGroup.Quotient.addCommGroup (ContCoboundaries G M n)

instance instZeroContCohomology (G M : Type*) {_ : Monoid G} {_ : TopologicalSpace G}
    {_ : AddCommGroup M} {_ : DistribMulAction G M} (n : ℕ) :
    Zero (ContCohomology G M n) :=
  (instAddCommGroupContCohomology G M n).toZero

/-- Trivial distributive action of a monoid `G` on an abelian group `A`. -/
abbrev trivialDistribMulAction (G A : Type*) [Monoid G] [AddCommGroup A] :
    DistribMulAction G A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Continuous group cohomology with trivial `G`-action on `A`. -/
abbrev ContCohomologyTriv (G A : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup A] (n : ℕ) : Type _ :=
  @ContCohomology G A _ _ _ (trivialDistribMulAction G A) n

/-- Functorial pullback on continuous cochains along a continuous monoid homomorphism
with trivial coefficients `A`. -/
def contCochainComap {G H A : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [TopologicalSpace H] [AddCommGroup A]
    (φ : G →* H) (hφ : Continuous φ) (n : ℕ) :
    LocallyConstant (Fin n → H) A →+ LocallyConstant (Fin n → G) A :=
  LocallyConstant.comapAddMonoidHom
    ⟨fun g i => φ (g i), continuous_pi fun i => hφ.comp (continuous_apply i)⟩

/-- Pullback homomorphism on continuous cocycles with trivial coefficients. -/
def contCocyclesMap {G H A : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid H] [TopologicalSpace H] [AddCommGroup A]
    (φ : G →* H) (hφ : Continuous φ) (n : ℕ) :
    @ContCocycles H A _ _ _ (trivialDistribMulAction H A) n →+
      @ContCocycles G A _ _ _ (trivialDistribMulAction G A) n :=
  let diffComap (m : ℕ) (f : (Fin m → H) → A) (g : Fin (m + 1) → G) :
      @cochainDiffFun G A _ _ (trivialDistribMulAction G A) m
        (fun x => f (fun i => φ (x i))) g =
        @cochainDiffFun H A _ _ (trivialDistribMulAction H A) m f (fun i => φ (g i)) :=
    congrArg
      (fun s =>
        f (fun i => φ (g i.succ)) + s +
          ((-1 : ℤ) ^ (m + 1)) • f (fun i => φ (g i.castSucc)))
      (Finset.sum_congr rfl fun j _ =>
        congrArg (fun v => ((-1 : ℤ) ^ (j.val + 1)) • f v)
          (funext fun i =>
            dite (i.val < j.val)
              (fun h => Eq.trans (congrArg φ (if_pos h)) (if_pos h).symm)
              (fun h =>
                Eq.trans (congrArg φ (if_neg h))
                  (Eq.trans
                    (dite (i.val = j.val)
                      (fun h' =>
                        Eq.trans (congrArg φ (if_pos h'))
                          (Eq.trans (φ.map_mul _ _) (if_pos h').symm))
                      (fun h' => Eq.trans (congrArg φ (if_neg h')) (if_neg h').symm))
                    (if_neg h).symm))))
  ((contCochainComap φ hφ n).comp
    (@ContCocycles H A _ _ _ (trivialDistribMulAction H A) n).subtype).codRestrict
    (@ContCocycles G A _ _ _ (trivialDistribMulAction G A) n)
    fun f =>
      funext fun g =>
        Eq.trans (diffComap n f.1 g) (congrFun f.2 (fun i => φ (g i)))

/-- Pullback homomorphism on continuous group cohomology with trivial coefficients. -/
def contCohomologyMap {G H A : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [AddCommGroup A]
    (φ : G →* H) (hφ : Continuous φ) :
    (n : ℕ) → ContCohomologyTriv H A n →+ ContCohomologyTriv G A n
  | 0 =>
    QuotientAddGroup.map
      (@ContCoboundaries H A _ _ _ (trivialDistribMulAction H A) 0)
      (@ContCoboundaries G A _ _ _ (trivialDistribMulAction G A) 0)
      (contCocyclesMap φ hφ 0)
      (fun _ hx =>
        AddSubgroup.mem_bot.mpr
          (Eq.trans (congrArg _ (AddSubgroup.mem_bot.mp hx)) (map_zero _)))
  | k + 1 =>
    let diffComap (f : (Fin k → H) → A) (g : Fin (k + 1) → G) :
        @cochainDiffFun G A _ _ (trivialDistribMulAction G A) k
          (fun x => f (fun i => φ (x i))) g =
          @cochainDiffFun H A _ _ (trivialDistribMulAction H A) k f (fun i => φ (g i)) :=
      congrArg
        (fun s =>
          f (fun i => φ (g i.succ)) + s +
            ((-1 : ℤ) ^ (k + 1)) • f (fun i => φ (g i.castSucc)))
        (Finset.sum_congr rfl fun j _ =>
          congrArg (fun v => ((-1 : ℤ) ^ (j.val + 1)) • f v)
            (funext fun i =>
              dite (i.val < j.val)
                (fun h => Eq.trans (congrArg φ (if_pos h)) (if_pos h).symm)
                (fun h =>
                  Eq.trans (congrArg φ (if_neg h))
                    (Eq.trans
                      (dite (i.val = j.val)
                        (fun h' =>
                          Eq.trans (congrArg φ (if_pos h'))
                            (Eq.trans (φ.map_mul _ _) (if_pos h').symm))
                        (fun h' => Eq.trans (congrArg φ (if_neg h')) (if_neg h').symm))
                      (if_neg h).symm))))
    QuotientAddGroup.map
      (@ContCoboundaries H A _ _ _ (trivialDistribMulAction H A) (k + 1))
      (@ContCoboundaries G A _ _ _ (trivialDistribMulAction G A) (k + 1))
      (contCocyclesMap φ hφ (k + 1))
      (fun _ ⟨h, hh⟩ =>
        ⟨contCochainComap φ hφ k h,
          funext fun g =>
            Eq.trans (diffComap h g) (congrFun hh (fun i => φ (g i)))⟩)

/-- Coefficient-change map on continuous group cohomology from a trivial module `A` to a
`G`-module `M` along a homomorphism `ψ : A →+ M` landing in `G`-invariants. -/
def contCohomologyMapCoeff {G A M : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup A] [AddCommGroup M] [DistribMulAction G M]
    (ψ : A →+ M) (hψ : ∀ (g : G) (a : A), g • ψ a = ψ a) :
    (n : ℕ) → ContCohomologyTriv G A n →+ ContCohomology G M n
  | 0 =>
    let diffComm (f : (Fin 0 → G) → A) (g : Fin 1 → G) :
        cochainDiffFun G M 0 (fun x => ψ (f x)) g =
          ψ (@cochainDiffFun G A _ _ (trivialDistribMulAction G A) 0 f g) :=
      Eq.trans
        (congrArg₂ (· + ·)
          (congrArg₂ (· + ·)
            (hψ (g 0) (f fun i => g i.succ))
            (Eq.trans
              (Finset.sum_congr rfl fun _ _ => (map_zsmul ψ _ _).symm)
              (map_sum ψ _ _).symm))
          (map_zsmul ψ _ _).symm)
        (Eq.trans
          (congrArg (· + ψ _) (map_add ψ _ _).symm)
          (map_add ψ _ _).symm)
    let mapZ :
        @ContCocycles G A _ _ _ (trivialDistribMulAction G A) 0 →+ ContCocycles G M 0 :=
      ((LocallyConstant.mapAddMonoidHom ψ).comp
        (@ContCocycles G A _ _ _ (trivialDistribMulAction G A) 0).subtype).codRestrict
        (ContCocycles G M 0)
        fun f =>
          funext fun g =>
            Eq.trans (diffComm f.1 g) (Eq.trans (congrArg ψ (congrFun f.2 g)) (map_zero ψ))
    QuotientAddGroup.map
      (@ContCoboundaries G A _ _ _ (trivialDistribMulAction G A) 0)
      (ContCoboundaries G M 0)
      mapZ
      (fun _ hx =>
        AddSubgroup.mem_bot.mpr
          (Eq.trans (congrArg _ (AddSubgroup.mem_bot.mp hx)) (map_zero _)))
  | k + 1 =>
    let diffComm (m : ℕ) (f : (Fin m → G) → A) (g : Fin (m + 1) → G) :
        cochainDiffFun G M m (fun x => ψ (f x)) g =
          ψ (@cochainDiffFun G A _ _ (trivialDistribMulAction G A) m f g) :=
      Eq.trans
        (congrArg₂ (· + ·)
          (congrArg₂ (· + ·)
            (hψ (g 0) (f fun i => g i.succ))
            (Eq.trans
              (Finset.sum_congr rfl fun _ _ => (map_zsmul ψ _ _).symm)
              (map_sum ψ _ _).symm))
          (map_zsmul ψ _ _).symm)
        (Eq.trans
          (congrArg (· + ψ _) (map_add ψ _ _).symm)
          (map_add ψ _ _).symm)
    let mapZ :
        @ContCocycles G A _ _ _ (trivialDistribMulAction G A) (k + 1) →+
          ContCocycles G M (k + 1) :=
      ((LocallyConstant.mapAddMonoidHom ψ).comp
        (@ContCocycles G A _ _ _ (trivialDistribMulAction G A) (k + 1)).subtype).codRestrict
        (ContCocycles G M (k + 1))
        fun f =>
          funext fun g =>
            Eq.trans (diffComm (k + 1) f.1 g)
              (Eq.trans (congrArg ψ (congrFun f.2 g)) (map_zero ψ))
    QuotientAddGroup.map
      (@ContCoboundaries G A _ _ _ (trivialDistribMulAction G A) (k + 1))
      (ContCoboundaries G M (k + 1))
      mapZ
      (fun _ ⟨h, hh⟩ =>
        ⟨LocallyConstant.mapAddMonoidHom ψ h,
          funext fun g =>
            Eq.trans (diffComm k h g) (congrArg ψ (congrFun hh g))⟩)

/-- Continuous Galois cohomology `H^q(K, A)` of a field `K` with trivial coefficients `A`,
using the Krull topology on `Gal(K^sep / K)`. -/
abbrev GaloisCohomology (K : Type*) [Field K] (A : Type*) [AddCommGroup A] (q : ℕ) : Type _ :=
  ContCohomologyTriv (SeparableClosure K ≃ₐ[K] SeparableClosure K) A q

/-- Normality of the inertia subgroup inside the decomposition subgroup of a valuation subring. -/
instance instNormalInertiaSubgroup (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (Rtilde : ValuationSubring L) : (Rtilde.inertiaSubgroup K).Normal :=
  MonoidHom.normal_ker _

/-- A Galois cohomology class `α ∈ H^q(K, A)` is unramified at a valuation subring `R` of `K`
when for every valuation subring `Rtilde` of `K^sep` extending `R`, the restriction of `α` to
the decomposition subgroup `D_{Rtilde}` lies in the image of inflation from
`D_{Rtilde} / I_{Rtilde}`. -/
def IsUnramifiedAt (K : Type*) [Field K] (A : Type*) [AddCommGroup A] (q : ℕ)
    (R : ValuationSubring K) (α : GaloisCohomology K A q) : Prop :=
  ∀ (Rtilde : ValuationSubring (SeparableClosure K)),
    (∀ x : K, algebraMap K (SeparableClosure K) x ∈ Rtilde ↔ x ∈ R) →
    ∃ β : ContCohomologyTriv
        ((Rtilde.decompositionSubgroup K) ⧸ (Rtilde.inertiaSubgroup K)) A q,
      contCohomologyMap (QuotientGroup.mk' (Rtilde.inertiaSubgroup K))
        continuous_quot_mk q β =
      contCohomologyMap (Rtilde.decompositionSubgroup K).subtype
        continuous_subtype_val q α

/-- The unramified cohomology subgroup `H^q_nr(K/k, A) ≤ H^q(K, A)`, consisting of classes
unramified at every discrete valuation ring of `K` containing `k`. -/
def UnramifiedCohomology (k K : Type*) [Field k] [Field K] [Algebra k K]
    (A : Type*) [AddCommGroup A] (q : ℕ) : AddSubgroup (GaloisCohomology K A q) where
  carrier := { α | ∀ (R : ValuationSubring K), IsDiscreteValuationRing R →
    (∀ c : k, algebraMap k K c ∈ R) → IsUnramifiedAt K A q R α }
  zero_mem' _ _ _ _ _ :=
    ⟨0, match q with | 0 => rfl | _ + 1 => rfl⟩
  add_mem' ha hb R hDVR hk Rtilde hExt :=
    let ⟨βa, hβa⟩ := ha R hDVR hk Rtilde hExt
    let ⟨βb, hβb⟩ := hb R hDVR hk Rtilde hExt
    ⟨βa + βb,
      Eq.trans (map_add _ βa βb)
        (Eq.trans (congrArg₂ (· + ·) hβa hβb) (map_add _ _ _).symm)⟩
  neg_mem' ha R hDVR hk Rtilde hExt :=
    let ⟨βa, hβa⟩ := ha R hDVR hk Rtilde hExt
    ⟨-βa,
      Eq.trans (map_neg _ βa)
        (Eq.trans (congrArg Neg.neg hβa) (map_neg _ _).symm)⟩

/-- Constant continuous `0`-cocycle associated to an element of `A`. -/
def constZeroCocycle (G A : Type*) [Monoid G] [TopologicalSpace G] [AddCommGroup A] (a : A) :
    @ContCocycles G A _ _ _ (trivialDistribMulAction G A) 0 :=
  ⟨LocallyConstant.const _ a,
    funext fun _ =>
      Eq.trans
        (congrArg₂ (· + ·) (add_zero a)
          (Eq.trans (congrArg (· • a) (pow_one (-1 : ℤ))) (neg_one_zsmul a)))
        (add_neg_cancel a)⟩

/-- Canonical embedding of constant coefficients `A` into `H^0_nr(K/k, A)`. -/
def coeffToH0Nr (k K : Type*) [Field k] [Field K] [Algebra k K]
    (A : Type*) [AddCommGroup A] : A →+ UnramifiedCohomology k K A 0 where
  toFun a :=
    ⟨QuotientAddGroup.mk
      (constZeroCocycle (SeparableClosure K ≃ₐ[K] SeparableClosure K) A a),
      fun _ _ _ Rtilde _ =>
        ⟨QuotientAddGroup.mk
          (constZeroCocycle
            ((Rtilde.decompositionSubgroup K) ⧸ (Rtilde.inertiaSubgroup K)) A a),
          rfl⟩⟩
  map_zero' :=
    Subtype.ext
      (congrArg QuotientAddGroup.mk
        (Subtype.ext (LocallyConstant.ext fun _ => rfl)))
  map_add' _ _ :=
    Subtype.ext
      (congrArg QuotientAddGroup.mk
        (Subtype.ext (LocallyConstant.ext fun _ => rfl)))

/-- Specification of the canonical Galois action of `Gal(L/k)` on `H^q_nr(K_L/L, A)`:
each `σ ∈ Gal(K_L/K)` acts via conjugation `g ↦ σtilde⁻¹ ∘ g ∘ σtilde` on `Gal(K_L^sep/K_L)`
for any lift `σtilde : Gal(K_L^sep/K)` of `σ`. -/
def IsCanonicalGaloisAction (k L K K_L : Type*)
    [Field k] [Field L] [Algebra k L]
    [Field K] [Algebra k K]
    [Field K_L] [Algebra k K_L] [Algebra L K_L] [Algebra K K_L]
    [IsScalarTower k L K_L] [IsScalarTower k K K_L]
    (A : Type*) [AddCommGroup A]
    (galEquiv : (K_L ≃ₐ[K] K_L) ≃* (L ≃ₐ[k] L))
    (act : ∀ q : ℕ, DistribMulAction (L ≃ₐ[k] L) (UnramifiedCohomology L K_L A q)) : Prop :=
  ∀ (q : ℕ) (σ : K_L ≃ₐ[K] K_L)
    (σtilde : SeparableClosure K_L ≃ₐ[K] SeparableClosure K_L),
    (∀ x : K_L, σtilde (algebraMap K_L (SeparableClosure K_L) x) =
      algebraMap K_L (SeparableClosure K_L) (σ x)) →
    ∀ (conjHom : (SeparableClosure K_L ≃ₐ[K_L] SeparableClosure K_L) →*
        (SeparableClosure K_L ≃ₐ[K_L] SeparableClosure K_L)),
      (∀ g x, conjHom g x = σtilde.symm (g (σtilde x))) →
      ∀ (hcont : Continuous conjHom) (α : UnramifiedCohomology L K_L A q),
        letI := act q
        ((galEquiv σ • α : UnramifiedCohomology L K_L A q) : GaloisCohomology K_L A q) =
        contCohomologyMap conjHom hcont q (α : GaloisCohomology K_L A q)

/-- A first-quadrant Hochschild-Serre spectral sequence for unramified cohomology
`E_2^{p,q} = H^p(Gal(L/k), H^q_nr(K_L/L, A)) ⇒ H^{p+q}_nr(K/k, A)`, compatible with
the natural Galois inflation edge homomorphism `E_2^{p,0} → H^p_nr(K/k, A)`. -/
structure UnramifiedHochschildSerre (k L K K_L : Type)
    [Field k] [Field L] [Algebra k L]
    [Field K] [Algebra k K]
    [Field K_L] [Algebra k K_L] [Algebra L K_L] [Algebra K K_L]
    [IsScalarTower k L K_L] [IsScalarTower k K K_L]
    (A : Type) [AddCommGroup A]
    (act : ∀ q : ℕ, DistribMulAction (L ≃ₐ[k] L) (UnramifiedCohomology L K_L A q)) where
  /-- The spectral sequence pages `E_r^{p,q}`. -/
  E : ℕ → ℤ → ℤ → Type
  /-- Each page entry is an abelian group. -/
  instAddCommGroup : ∀ r p q, AddCommGroup (E r p q)
  /-- First-quadrant vanishing: `E_r^{p,q} = 0` whenever `p < 0` or `q < 0`. -/
  firstQuadrant : ∀ r p q, (p < 0 ∨ q < 0) → Subsingleton (E r p q)
  /-- Differentials `d_r : E_r^{p,q} → E_r^{p',q'}` of bidegree `(r, 1 - r)`. -/
  d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r → q' = q - r + 1 →
    letI := instAddCommGroup r p q
    letI := instAddCommGroup r p' q'
    E r p q →+ E r p' q'
  /-- Differential square-zero condition `d_r ∘ d_r = 0`. -/
  d_comp_d : ∀ (r : ℕ) (p q p' q' p'' q'' : ℤ)
      (hp1 : p' = p + r) (hq1 : q' = q - r + 1)
      (hp2 : p'' = p' + r) (hq2 : q'' = q' - r + 1),
    letI := instAddCommGroup r p q
    letI := instAddCommGroup r p' q'
    letI := instAddCommGroup r p'' q''
    (d r p' q' p'' q'' hp2 hq2).comp (d r p q p' q' hp1 hq1) = 0
  /-- Page homology isomorphism `E_{r+1}^{p,q} ≃ ker(d_r^{p,q}) / im(d_r^{pIn,qIn})` for `r ≥ 2`. -/
  pageIso : ∀ (r : ℕ) (pIn qIn p q pOut qOut : ℤ),
      2 ≤ r →
      (hpIn : p = pIn + r) → (hqIn : q = qIn - r + 1) →
      (hpOut : pOut = p + r) → (hqOut : qOut = q - r + 1) →
    letI := instAddCommGroup r pIn qIn
    letI := instAddCommGroup r p q
    letI := instAddCommGroup r pOut qOut
    letI := instAddCommGroup (r + 1) p q
    E (r + 1) p q ≃+
      (d r p q pOut qOut hpOut hqOut).ker ⧸
        ((d r pIn qIn p q hpIn hqIn).range.comap
          (d r p q pOut qOut hpOut hqOut).ker.subtype)
  /-- Identification of the `E_2`-page with `H^p(Gal(L/k), H^q_nr(K_L/L, A))`. -/
  e2Iso : ∀ p q : ℕ,
    letI := instAddCommGroup 2 p q
    letI := act q
    E 2 p q ≃+ ContCohomology (L ≃ₐ[k] L) (UnramifiedCohomology L K_L A q) p
  /-- Decreasing convergence filtration `F^p H^n_nr(K/k, A)`. -/
  F : (n : ℕ) → ℕ → AddSubgroup (UnramifiedCohomology k K A n)
  /-- Exhaustive filtration: `F^0 H^n = H^n`. -/
  F_zero : ∀ n, F n 0 = ⊤
  /-- Decreasing filtration: `F^{p+1} H^n ≤ F^p H^n`. -/
  F_anti : ∀ n p, F n (p + 1) ≤ F n p
  /-- Finite filtration: `F^{n+1} H^n = 0`. -/
  F_top : ∀ n, F n (n + 1) = ⊥
  /-- Convergence isomorphism `E_{p+q+2}^{p,q} ≃ F^p H^{p+q} / F^{p+1} H^{p+q}`. -/
  gradedIso : ∀ p q : ℕ,
    letI := instAddCommGroup (p + q + 2) p q
    E (p + q + 2) p q ≃+
      (F (p + q) p) ⧸ ((F (p + q) (p + 1)).comap (F (p + q) p).subtype)
  /-- Compatibility of the bottom edge homomorphism `E_2^{p,0} → H^p_nr(K/k, A)` with
  Galois inflation `H^p(Gal(L/k), A) → H^p(K, A)`. -/
  edge_eq_inflation :
    ∀ (p : ℕ)
      (h0_triv : ∀ (g : L ≃ₐ[k] L) (a : A),
        letI := act 0
        g • coeffToH0Nr L K_L A a = coeffToH0Nr L K_L A a)
      (ι : K_L →ₐ[K] SeparableClosure K)
      (ρ : (SeparableClosure K ≃ₐ[K] SeparableClosure K) →* (L ≃ₐ[k] L))
      (hρ_cont : Continuous ρ),
      (∀ (g : SeparableClosure K ≃ₐ[K] SeparableClosure K) (l : L),
        g (ι (algebraMap L K_L l)) = ι (algebraMap L K_L (ρ g l))) →
      ∀ (c : ContCohomologyTriv (L ≃ₐ[k] L) A p),
        let step (k : ℕ) (x : E (k + 2) p 0) : E (k + 3) p 0 :=
          letI := instAddCommGroup (k + 2) ((p : ℤ) - ((k + 2 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)
          letI := instAddCommGroup (k + 2) p 0
          letI := instAddCommGroup (k + 2) ((p : ℤ) + ((k + 2 : ℕ) : ℤ))
            ((0 : ℤ) - ((k + 2 : ℕ) : ℤ) + 1)
          letI := instAddCommGroup (k + 3) p 0
          let hqIn : (0 : ℤ) = ((k + 1 : ℕ) : ℤ) - ((k + 2 : ℕ) : ℤ) + 1 :=
            Eq.symm
              (Eq.trans
                (congrArg (· + 1)
                  (Eq.trans
                    (congrArg (((k + 1 : ℕ) : ℤ) - ·) (Nat.cast_succ (k + 1)))
                    (Eq.trans (sub_add_eq_sub_sub _ _ _)
                      (Eq.trans (congrArg (· - 1) (sub_self _)) (zero_sub 1)))))
                (neg_add_cancel 1))
          let hqNeg : (0 : ℤ) - ((k + 2 : ℕ) : ℤ) + 1 < 0 :=
            Eq.mp
              (congrArg (· < 0)
                (congrArg (· + 1) (zero_sub ((k + 2 : ℕ) : ℤ))).symm)
              (neg_add_lt_iff_lt_add.mpr
                (Eq.mp (congrArg ((1 : ℤ) < ·) (add_zero ((k + 2 : ℕ) : ℤ)).symm)
                  (Int.ofNat_lt.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ k)))))
          (pageIso (k + 2)
            ((p : ℤ) - ((k + 2 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)
            p 0
            ((p : ℤ) + ((k + 2 : ℕ) : ℤ)) ((0 : ℤ) - ((k + 2 : ℕ) : ℤ) + 1)
            (Nat.le_add_left 2 k) (sub_add_cancel _ _).symm hqIn rfl rfl).symm
            (QuotientAddGroup.mk
              ⟨x, @Subsingleton.elim _
                (firstQuadrant (k + 2)
                  ((p : ℤ) + ((k + 2 : ℕ) : ℤ)) ((0 : ℤ) - ((k + 2 : ℕ) : ℤ) + 1)
                  (Or.inr hqNeg)) _ _⟩)
        let toInfty (x : E 2 p 0) : (k : ℕ) → E (k + 2) p 0 :=
          Nat.rec (motive := fun k => E (k + 2) p 0) x (fun k acc => step k acc)
        let edgeVal (x : E 2 p 0) : UnramifiedCohomology k K A p :=
          QuotientAddGroup.lift
            ((F p (p + 1)).comap (F p p).subtype)
            (F p p).subtype
            (fun _ hy => AddSubgroup.mem_bot.mp (F_top p ▸ hy))
            (gradedIso p 0 (toInfty x p))
        ((edgeVal
          ((e2Iso p 0).symm
            (@contCohomologyMapCoeff (L ≃ₐ[k] L) A (UnramifiedCohomology L K_L A 0)
              _ _ _ _ (act 0) (coeffToH0Nr L K_L A) h0_triv p c)) :
          UnramifiedCohomology k K A p) : GaloisCohomology K A p) =
        contCohomologyMap ρ hρ_cont p c

/-- Main question (MO 208029): Does there exist a Hochschild-Serre spectral sequence
for unramified cohomology for every finite Galois base change `L/k` of a finitely generated
geometrically integral function field `K/k`? -/
theorem main :
    ∀ (k L K K_L : Type)
      [Field k] [CharZero k]
      [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
      [Field K] [Algebra k K]
      [Field K_L] [Algebra k K_L] [Algebra L K_L] [Algebra K K_L]
      [IsScalarTower k L K_L] [IsScalarTower k K K_L]
      [FiniteDimensional K K_L] [IsGalois K K_L]
      (_hFG : ∃ S : Finset K, IntermediateField.adjoin k (S : Set K) = ⊤)
      (_eTensor : (L ⊗[k] K) ≃ₐ[k] K_L)
      (_heTensorL : ∀ l : L, _eTensor (l ⊗ₜ[k] 1) = algebraMap L K_L l)
      (_heTensorK : ∀ x : K, _eTensor (1 ⊗ₜ[k] x) = algebraMap K K_L x)
      (galEquiv : (K_L ≃ₐ[K] K_L) ≃* (L ≃ₐ[k] L))
      (_hgalEquiv : ∀ (σ : K_L ≃ₐ[K] K_L) (l : L),
        σ (algebraMap L K_L l) = algebraMap L K_L (galEquiv σ l))
      (m : ℕ) (_hm : 2 ≤ m)
      (act : ∀ q : ℕ, DistribMulAction (L ≃ₐ[k] L) (UnramifiedCohomology L K_L (ZMod m) q))
      (_hact : IsCanonicalGaloisAction k L K K_L (ZMod m) galEquiv act),
      Nonempty (UnramifiedHochschildSerre k L K K_L (ZMod m) act) := by
  sorry

end OMA.S_mo_208029
