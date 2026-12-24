import OMAStatements.S_mo_391091
import Mathlib
namespace TensorDimension
open OMA.S_mo_391091 MvPolynomial Set Filter
open scoped Topology Matrix
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def action {x y z : ℕ} (A : Mat x) (B : Mat y) (C : Mat z) (v : Tensor x y z) :
    Tensor x y z := fun i => ∑ j : TensorIndex x y z,
      A i.1 j.1 * B i.2.1 j.2.1 * C i.2.2 j.2.2 * v j

private def perturb {n : ℕ} (M : Mat n) (t : ℂ) : Mat n := algebraMap ℂ (Mat n) t + M

private theorem eventually_unit {n : ℕ} (A : Mat n) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsUnit (perturb A t) := by
  have he : ∀ᶠ t in cofinite, t ∉ spectrum ℂ (-A) :=
    (Matrix.finite_spectrum (-A)).compl_mem_cofinite
  filter_upwards [he.filter_mono (nhdsNE_le_cofinite (0 : ℂ))] with t ht
  simpa [perturb] using spectrum.notMem_iff.mp ht

theorem action_mem {x y z : ℕ} (A : Mat x) (B : Mat y) (C : Mat z) (v : Tensor x y z) :
    action A B C v ∈ zeroLocus ℂ (vanishingIdeal ℂ (orbit v)) := by
  intro p hp
  let f (t : ℂ) := action (perturb A t) (perturb B t) (perturb C t) v
  have hc : Continuous f := by
    unfold f action perturb
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro j _
    fun_prop
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), aeval (f t) p = 0 := by
    filter_upwards [eventually_unit A,eventually_unit B,eventually_unit C] with t ha hb hc'
    exact hp _ ⟨ha.unit,hb.unit,hc'.unit,fun _ => rfl⟩
  have hcont : Continuous (fun t => aeval (f t) p) := by
    simpa only [MvPolynomial.aeval_eq_eval,Function.comp_def] using p.continuous_eval.comp hc
  have eq := tendsto_nhds_unique
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[≠] (0:ℂ)) (𝓝 (aeval (f 0) p)))
    (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
  simpa [f,perturb] using eq

def project {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) : Tensor x y z :=
  fun i => if i.1.val < a ∧ i.2.1.val < b ∧ i.2.2.val < c then v i else 0

def rectOrbit {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) : Set (Tensor x y z) :=
  {w | ∃ A B C, w = project a b c (action A B C v)}

private theorem subspace_project {x y z : ℕ} (a b c : ℕ) (w : Tensor x y z) :
    project a b c w ∈ tensorSubspace a b c := by
  intro i hi
  unfold project
  exact if_neg (by omega)

private theorem project_fixed {x y z : ℕ} {a b c : ℕ} {w : Tensor x y z}
    (hw : w ∈ tensorSubspace a b c) : project a b c w = w := by
  funext i
  unfold project
  split_ifs with h
  · rfl
  · exact (hw i (by omega)).symm

private def cut {n : ℕ} (k : ℕ) (A : Mat n) : Mat n :=
  fun i j => if i.val < k then A i j else 0

private theorem project_action {x y z : ℕ} (a b c : ℕ) (A : Mat x) (B : Mat y) (C : Mat z)
    (v : Tensor x y z) :
    project a b c (action A B C v) = action (cut a A) (cut b B) (cut c C) v := by
  funext i
  by_cases ha : i.1.val < a <;> by_cases hb : i.2.1.val < b <;> by_cases hc : i.2.2.val < c <;>
    simp [project,action,cut,ha,hb,hc]

private noncomputable def projectedPoly {x y z : ℕ} (a b c : ℕ)
    (p : MvPolynomial (TensorIndex x y z) ℂ) :=
  bind₁ (fun i : TensorIndex x y z => if i.1.val < a ∧ i.2.1.val < b ∧ i.2.2.val < c then X i else 0) p

private theorem eval_projected {x y z : ℕ} (a b c : ℕ) (p : MvPolynomial (TensorIndex x y z) ℂ)
    (w : Tensor x y z) : aeval w (projectedPoly a b c p) = aeval (project a b c w) p := by
  unfold projectedPoly
  rw [aeval_bind₁]
  congr 2
  funext i
  by_cases h : i.1.val < a ∧ i.2.1.val < b ∧ i.2.2.val < c <;> simp [project,h]

theorem parametrization {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) :
    vanishingIdeal ℂ (zeroLocus ℂ (vanishingIdeal ℂ (orbit v)) ∩ tensorSubspace a b c) =
    vanishingIdeal ℂ (rectOrbit a b c v) := by
  ext p
  constructor
  · intro h w hw
    obtain ⟨A,B,C,rfl⟩ := hw
    apply h
    exact ⟨project_action a b c A B C v ▸ action_mem _ _ _ _,subspace_project _ _ _ _⟩
  · intro h w hw
    have hp : projectedPoly a b c p ∈ vanishingIdeal ℂ (orbit v) := by
      intro u hu
      obtain ⟨A,B,C,eq⟩ := hu
      rw [eval_projected]
      apply h
      exact ⟨A,B,C,congrArg (project a b c) (funext eq)⟩
    have he := hw.1 _ hp
    rwa [eval_projected,project_fixed hw.2] at he

end TensorDimension


namespace AffineImageDimension
open MvPolynomial Set Algebra

theorem integral_dim {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro a b h
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := a.asIdeal) (J := b.asIdeal) h
  · apply iSup_le
    intro l
    let Q := Classical.choice (Ideal.nonempty_primesOver (S := S) l.head.asIdeal)
    obtain ⟨L,hl,-,-⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q.val
    exact le_sSup ⟨L, congrArg (fun k : ℕ => (k : WithBot ℕ∞)) hl⟩

theorem normalized_dim (S : Type) [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] :
    ∃ n : ℕ, ringKrullDim S = n ∧ trdeg ℂ S = n := by
  obtain ⟨n, g, hi, hg⟩ := exists_integral_inj_algHom_of_fg ℂ S
  let P := MvPolynomial (Fin n) ℂ
  algebraize [g.toRingHom]
  let : Algebra.IsIntegral P S := ⟨hg⟩
  let : FaithfulSMul P S := (faithfulSMul_iff_algebraMap_injective P S).mpr hi
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin n) ℂ).algebraMap_comp (A := S)
  refine ⟨n, ?_, ?_⟩
  · rw [integral_dim (R := P), MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp [ringKrullDim_eq_zero_of_field]
  · simpa using hb.cardinalMk_eq_trdeg.symm

theorem image_kernel {σ τ : Type} (f : σ → MvPolynomial τ ℂ) :
    vanishingIdeal ℂ (Set.range fun t : τ → ℂ => fun i => eval t (f i)) =
      RingHom.ker (aeval f).toRingHom := by
  ext p
  change (∀ w ∈ _, aeval w p = 0) ↔ aeval f p = 0
  have spec (t : τ → ℂ) : aeval t (aeval f p) = aeval (fun i => eval t (f i)) p := by
    rw [aeval_eq_bind₁ f, aeval_bind₁]
    rfl
  constructor
  · intro h
    apply MvPolynomial.funext
    intro t
    simpa only [← aeval_eq_eval, map_zero, spec] using h _ ⟨t,rfl⟩
  · rintro h _ ⟨t,rfl⟩
    rw [← spec,h,map_zero]

theorem independent_generators {σ : Type} {S : Type} [CommRing S] [IsDomain S] [Algebra ℂ S]
    (g : σ → S) (gen : adjoin ℂ (range g) = ⊤) {n : ℕ} (hr : trdeg ℂ S = n) (l : ℕ) :
    n ≤ l ↔ ∀ s : Fin (l+1) → σ, ¬ AlgebraicIndependent ℂ (fun i => g (s i)) := by
  classical
  have : Algebra.IsIntegral (adjoin ℂ (range g)) S := Algebra.isIntegral_of_surjective fun x =>
    ⟨⟨x, by rw [gen]; trivial⟩,rfl⟩
  constructor
  · intro h s hI
    have hc := hI.cardinalMk_le_trdeg
    rw [hr, Cardinal.mk_fin] at hc
    exact (Nat.not_succ_le_self l) ((by exact_mod_cast hc : l+1 ≤ n).trans h)
  · intro h
    by_contra! hn
    obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (range g)
    have he : Cardinal.mk (Fin (l+1)) ≤ Cardinal.mk t := by
      rw [hb.cardinalMk_eq_trdeg,hr,Cardinal.mk_fin]
      exact_mod_cast hn
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp he
    choose s hs using (fun i : Fin (l+1) => ht (e i).property)
    apply h s
    simpa only [Function.comp_def,hs] using hb.1.comp e e.injective

theorem affine_image {σ τ : Type} [Fintype σ] (f : σ → MvPolynomial τ ℂ) (l : ℕ) :
    ringKrullDim (MvPolynomial σ ℂ ⧸ vanishingIdeal ℂ (Set.range fun t : τ → ℂ => fun i => eval t (f i))) ≤
      ((l : ℕ∞) : WithBot ℕ∞) ↔ ∀ s : Fin (l+1) → σ, ¬ AlgebraicIndependent ℂ (fun j => f (s j)) := by
  let F : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ := aeval f
  let g := F.rangeRestrict ∘ (X : σ → MvPolynomial σ ℂ)
  have hgen : adjoin ℂ (range g) = ⊤ := by
    rw [adjoin_range_eq_range_aeval, ← aeval_unique F.rangeRestrict, AlgHom.range_eq_top]
    exact F.rangeRestrict_surjective
  have : Algebra.FiniteType ℂ F.range := Algebra.FiniteType.of_surjective _ F.rangeRestrict_surjective
  obtain ⟨n,hd,hr⟩ := normalized_dim F.range
  rw [image_kernel]
  have hd' : ringKrullDim (MvPolynomial σ ℂ ⧸ RingHom.ker F.toRingHom) = (n : WithBot ℕ∞) :=
    (ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange F).toRingEquiv).trans hd
  change ringKrullDim (MvPolynomial σ ℂ ⧸ RingHom.ker F.toRingHom) ≤ _ ↔ _
  rw [hd']
  have he : ((n : WithBot ℕ∞) ≤ ((l : ℕ∞) : WithBot ℕ∞)) ↔ n ≤ l := by norm_cast
  rw [he, independent_generators g hgen hr l]
  apply forall_congr'
  intro s
  apply not_congr
  have hg : (fun j => f (s j)) = F.range.val ∘ (fun j => g (s j)) := by
    funext j
    change f (s j) = aeval f (X (s j) : MvPolynomial σ ℂ)
    rw [aeval_X]
  rw [hg]
  exact (F.range.val.algebraicIndependent_iff Subtype.val_injective).symm

end AffineImageDimension


namespace AffineJacobian
open MvPolynomial Set Algebra

theorem derivation_annihilates_algebraic {A : Type} [CommRing A] [IsDomain A] [CharZero A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (u : Set A) (h : ∀ a ∈ u, D a = 0)
    (x : A) (ha : IsAlgebraic (adjoin ℂ u) x) : D x = 0 := by
  classical
  let S := adjoin ℂ u
  have hS (a : S) : D a.val = 0 :=
    Derivation.eqOn_adjoin (D1 := D) (D2 := 0) (fun a ha => h a ha) a.property
  let d : Derivation S A A :=
    { toFun := D
      map_add' := map_add D
      map_smul' := fun r y => by
        change D (r.val * y) = r.val * D y
        rw [D.leibniz,hS,smul_zero,add_zero,smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  obtain ⟨p,hp,hpx⟩ := ha
  have hex : ∃ n : ℕ, ∃ q : Polynomial S, q.natDegree = n ∧ q ≠ 0 ∧ Polynomial.aeval x q = 0 :=
    ⟨p.natDegree,p,rfl,hp,hpx⟩
  obtain ⟨q,hq,hq0,hqx⟩ := Nat.find_spec hex
  have hqnc : ∀ a, q ≠ Polynomial.C a := by
    rintro a rfl
    simp only [Polynomial.aeval_C] at hqx
    apply hq0
    have ha : a = 0 := Subtype.ext hqx
    simp [ha]
  have hn : q.natDegree ≠ 0 := fun hz => hqnc _ (Polynomial.eq_C_of_natDegree_eq_zero hz)
  have hd : q.derivative ≠ 0 := fun hz => hqnc _ (Polynomial.eq_C_of_derivative_eq_zero hz)
  have he : Polynomial.aeval x q.derivative ≠ 0 := fun he =>
    Nat.find_min hex (hq ▸ Polynomial.natDegree_derivative_lt hn) ⟨_,rfl,hd,he⟩
  have eq := d.map_aeval q x
  rw [hqx,map_zero,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left he

theorem sum_deriv {ι A : Type} [CommRing A] [Algebra ℂ A] (s : Finset ι)
    (d : ι → Derivation ℂ A A) (x : A) : (∑ i ∈ s, d i) x = ∑ i ∈ s, d i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp [h,Derivation.add_apply,ih]

theorem independent_of_minor {τ : Type} (m : ℕ) (f : Fin m → MvPolynomial τ ℂ)
    (c : Fin m → τ) (hn : (Matrix.of fun i j => pderiv (c j) (f i)).det ≠ 0) :
    AlgebraicIndependent ℂ f := by
  classical
  let M := Matrix.of fun i j => pderiv (c j) (f i)
  apply algebraicIndependent_of_finite_type' (FaithfulSMul.algebraMap_injective ..)
  intro t _ _ i hi ha
  let D : Derivation ℂ (MvPolynomial τ ℂ) (MvPolynomial τ ℂ) :=
    ∑ k : Fin m, (M.adjugate k i) • (pderiv (c k))
  have hD (j : Fin m) : D (f j) = (M.det • (1 : Matrix (Fin m) (Fin m) _)) j i := by
    rw [← Matrix.mul_adjugate]
    simp [D,Matrix.mul_apply,M,sum_deriv,mul_comm]
  have hz : D (f i) = 0 := derivation_annihilates_algebraic D (f '' t) (by
    rintro _ ⟨j,hj,rfl⟩
    rw [hD]
    simp [show j ≠ i by rintro rfl; exact hi hj]) _ ha
  exact hn (by simpa [hD] using hz)

theorem exists_minor_of_independent {τ : Type} [Fintype τ] (m : ℕ) (f : Fin m → MvPolynomial τ ℂ)
    (hf : AlgebraicIndependent ℂ f) : ∃ c : Fin m → τ, (Matrix.of fun i j => pderiv (c j) (f i)).det ≠ 0 := by
  classical
  let P := MvPolynomial τ ℂ
  let U := range f ∪ range (X : τ → P)
  have ht : adjoin ℂ U = ⊤ := by
    apply top_unique
    rw [← MvPolynomial.adjoin_range_X]
    exact adjoin_mono Set.subset_union_right
  have : Algebra.IsIntegral (adjoin ℂ U) P := Algebra.isIntegral_of_surjective fun p =>
    ⟨⟨p, by rw [ht]; trivial⟩,rfl⟩
  obtain ⟨b,hfb,hbu,hb⟩ := exists_isTranscendenceBasis_between (R := ℂ)
    (range f) U Set.subset_union_left ((algebraicIndependent_subtype_range hf.injective).mpr hf)
  let s : Set τ := {j | (X j : P) ∈ b ∧ X j ∉ range f}
  have heq : b = range f ∪ (X : τ → P) '' s := by
    ext p
    constructor
    · intro hp
      by_cases h : p ∈ range f
      · exact Or.inl h
      · obtain hr | ⟨i,rfl⟩ := hbu hp
        · contradiction
        · exact Or.inr ⟨i,⟨hp,h⟩,rfl⟩
    · rintro (hf' | ⟨i,hi,rfl⟩)
      · exact hfb hf'
      · exact hi.1
  have hd : Disjoint (range f) ((X : τ → P) '' s) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨i,hi,rfl⟩
    exact hi.2 hx
  have hcard : m + s.ncard = Nat.card τ := by
    have eq := hb.cardinalMk_eq_trdeg.trans (IsTranscendenceBasis.mvPolynomial τ ℂ).cardinalMk_eq_trdeg.symm
    have hn : b.ncard = Nat.card τ := congrArg Cardinal.toNat eq
    rw [heq,Set.ncard_union_eq hd (finite_range f) (s.toFinite.image _),
      Set.ncard_image_of_injective _ MvPolynomial.X_injective] at hn
    have hr : (range f).ncard = m := by
      rw [← Set.image_univ,Set.ncard_image_of_injective _ hf.injective,Set.ncard_univ]
      simp
    rwa [hr] at hn
  have hc : Fintype.card (Fin m) = Fintype.card (↥sᶜ) := by
    have hh := s.ncard_compl_add_ncard
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    omega
  let e := Fintype.equivOfCardEq hc
  let c : Fin m → τ := Subtype.val ∘ e
  have hci : Function.Injective c := Subtype.val_injective.comp e.injective
  refine ⟨c,?_⟩
  intro hz
  let M := Matrix.of fun i j => pderiv (c j) (f i)
  obtain ⟨v,hv,hm⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hz
  let D : Derivation ℂ P P := ∑ k, v k • pderiv (c k)
  have hD (i : Fin m) : D (f i) = 0 := by
    simpa [D,sum_deriv,M,Matrix.mulVec,dotProduct,mul_comm] using congrFun hm i
  have hkill (p : P) (hp : p ∈ b) : D p = 0 := by
    rw [heq] at hp
    obtain ⟨i,rfl⟩ | ⟨j,hj,rfl⟩ := hp
    · exact hD i
    · have hne (k : Fin m) : j ≠ c k := by rintro rfl; exact (e k).property hj
      simp [D,sum_deriv,pderiv_X_of_ne (hne _)]
  have hAlg : Algebra.IsAlgebraic (adjoin ℂ b) P := by
    have hr : range (fun j : b => (j : P)) = b := by ext p; simp
    rw [← hr]
    exact hb.isAlgebraic
  apply hv
  funext k
  have hzero := derivation_annihilates_algebraic D b hkill (X (c k)) (hAlg.1 _)
  have derivX (j : Fin m) : pderiv (c j) (X (c k) : P) = if j = k then 1 else 0 := by
    by_cases h : j = k
    · subst j; simp
    · rw [if_neg h, pderiv_X_of_ne (fun e => h (hci e.symm))]
  change (∑ j, v j • pderiv (c j)) (X (c k) : P) = 0 at hzero
  rw [sum_deriv] at hzero
  simpa [Derivation.smul_apply,smul_eq_mul,derivX,mul_ite] using hzero

theorem jacobian {τ : Type} [Fintype τ] (m : ℕ) (f : Fin m → MvPolynomial τ ℂ) :
    ¬ AlgebraicIndependent ℂ f ↔ ∀ c : Fin m → τ, (Matrix.of fun i j => pderiv (c j) (f i)).det = 0 := by
  classical
  constructor
  · intro h c
    by_contra hn
    exact h (independent_of_minor _ _ c hn)
  · intro h hf
    obtain ⟨c,hc⟩ := exists_minor_of_independent _ _ hf
    exact hc (h c)

end AffineJacobian

namespace TensorOrbitClosure

open OMA.S_mo_391091 MvPolynomial Set
open TensorDimension
noncomputable section

def polyImage {σ τ : Type} (F : σ → MvPolynomial τ ℂ) : Set (σ → ℂ) :=
  Set.range fun t : τ → ℂ => fun i => eval t (F i)

abbrev Par (x y z : ℕ) := ((Fin x × Fin x) ⊕ (Fin y × Fin y) ⊕ (Fin z × Fin z))

private def encode {x y z : ℕ} (A : Mat x) (B : Mat y) (C : Mat z) : Par x y z → ℂ :=
  Sum.elim (Function.uncurry A) (Sum.elim (Function.uncurry B) (Function.uncurry C))

private def polys {x y z : ℕ} (a b c : ℕ) (i : TensorIndex x y z) :
    MvPolynomial (Par x y z) (MvPolynomial (TensorIndex x y z) ℂ) :=
  if i.1.val < a ∧ i.2.1.val < b ∧ i.2.2.val < c then
    ∑ j : TensorIndex x y z, X (.inl (i.1,j.1)) * X (.inr (.inl (i.2.1,j.2.1))) *
      X (.inr (.inr (i.2.2,j.2.2))) * C' j
  else 0
where
  C' (j : TensorIndex x y z) : MvPolynomial (Par x y z) (MvPolynomial (TensorIndex x y z) ℂ) :=
    MvPolynomial.C (X j)

private theorem eval_polys {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z)
    (t : Par x y z → ℂ) (i : TensorIndex x y z) :
    eval t (MvPolynomial.map (eval v) (polys a b c i)) =
    project a b c (action (fun i j => t (.inl (i,j))) (fun i j => t (.inr (.inl (i,j))))
      (fun i j => t (.inr (.inr (i,j)))) v) i := by
  by_cases h : i.1.val < a ∧ i.2.1.val < b ∧ i.2.2.val < c <;>
    simp [polys,polys.C',project,action,h]

set_option maxHeartbeats 1200000 in
private theorem image_polys {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) :
    rectOrbit a b c v = polyImage (fun i => MvPolynomial.map (eval v) (polys a b c i)) := by
  apply Set.ext
  intro w
  constructor
  · rintro ⟨A,B,C,h⟩
    refine ⟨encode A B C, ?_⟩
    rw [h]
    funext i
    exact eval_polys a b c v (encode A B C) i
  · rintro ⟨t,h⟩
    refine ⟨(fun i j => t (.inl (i,j))), (fun i j => t (.inr (.inl (i,j)))),
      (fun i j => t (.inr (.inr (i,j)))), ?_⟩
    rw [← h]
    exact funext (eval_polys a b c v t)

private def minor {σ τ ι : Type} {m : ℕ} (F : σ → MvPolynomial τ (MvPolynomial ι ℂ))
    (s : Fin m → σ) (c : Fin m → τ) : MvPolynomial τ (MvPolynomial ι ℂ) :=
  (Matrix.of fun i j => pderiv (c j) (F (s i))).det

private theorem eval_minor {σ τ ι : Type} {m : ℕ} (F : σ → MvPolynomial τ (MvPolynomial ι ℂ))
    (s : Fin m → σ) (c : Fin m → τ) (v : ι → ℂ) :
    MvPolynomial.map (eval v) (minor F s c) =
      (Matrix.of fun i j => pderiv (c j) (MvPolynomial.map (eval v) (F (s i)))).det := by
  unfold minor
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]

private theorem closed_minors {σ τ ι : Type} (F : σ → MvPolynomial τ (MvPolynomial ι ℂ)) (m : ℕ) :
    ∃ I : Ideal (MvPolynomial ι ℂ), zeroLocus ℂ I = {v : ι → ℂ | ∀ (s : Fin m → σ) (c : Fin m → τ),
      (Matrix.of fun i j => pderiv (c j) (MvPolynomial.map (eval v) (F (s i)))).det = 0} := by
  let U : Set (MvPolynomial ι ℂ) := {p | ∃ (s : Fin m → σ) (c : Fin m → τ) (d : τ →₀ ℕ),
    p = coeff d (minor F s c)}
  refine ⟨Ideal.span U,?_⟩
  rw [zeroLocus_span]
  ext v
  change (∀ p ∈ U, aeval v p = 0) ↔ _
  constructor
  · intro h s c
    rw [← eval_minor]
    ext d
    simpa only [coeff_map,coeff_zero,aeval_eq_eval] using h _ ⟨s,c,d,rfl⟩
  · rintro h _ ⟨s,c,d,rfl⟩
    have eq := h s c
    rw [← eval_minor] at eq
    simpa only [coeff_map,coeff_zero,aeval_eq_eval] using congrArg (coeff d) eq

theorem full : type_of% @OMA.S_mo_391091.main := by
  intro x y z a b c l _ _ _
  obtain ⟨I,hI⟩ := closed_minors (polys (x := x) (y := y) (z := z) a b c) (l+1)
  refine ⟨I,hI.trans ?_⟩
  ext v
  let f := fun i => MvPolynomial.map (eval v) (polys a b c i)
  have he := (parametrization a b c v).trans (congrArg (vanishingIdeal ℂ) (image_polys a b c v))
  have hd := congrArg (fun J : Ideal (MvPolynomial (TensorIndex x y z) ℂ) =>
    ringKrullDim (MvPolynomial (TensorIndex x y z) ℂ ⧸ J)) he
  change (∀ (s : Fin (l+1) → _) (j : Fin (l+1) → _),
    (Matrix.of fun i k => pderiv (j k) (f (s i))).det = 0) ↔ ringKrullDim _ ≤ _
  rw [hd]
  refine Iff.trans ?_ (AffineImageDimension.affine_image f l).symm
  exact forall_congr' fun s => (AffineJacobian.jacobian _ (fun i => f (s i))).symm

end
end TensorOrbitClosure

theorem OMA.solution : type_of% @OMA.S_mo_391091.main := TensorOrbitClosure.full
