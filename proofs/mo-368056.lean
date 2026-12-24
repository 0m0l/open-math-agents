import OMAStatements.S_mo_368056
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Disproof of MathOverflow 368056

Over a countably infinite algebraically closed field `K` (in any universe `u`), choose a
bijection `q : ℕ ≃ K` with `q 0 = 0`, and for each `n : ℕ` construct the curve `Y_n` obtained
from `ℙ¹_K` by pinching `{∞, q 0, ..., q n}` to a single basepoint, together with the finite
birational transition morphisms `Y_n ⟶ Y_{n+1}` pinching `q (n + 1)` to the basepoint. The
sequential filtered colimit `X = colim_n Y_n` in `Psh(Aff)` is an ind-scheme, yet has no
covering by ind-affine open subfunctors: any open subfunctor `U` containing the basepoint
pulls back to all of `ℙ¹_K` (as every `K`-point of `ℙ¹_K` is identified with the basepoint at
some finite stage), and if `U` is ind-affine then `ℙ¹_K ⟶ U` factors through an affine scheme
and is therefore constant, forcing `q (m + 2)` to equal the basepoint in some `Y_m`.
-/

universe u

namespace MO368056

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial OMA.S_mo_368056

/-! ### A countably infinite algebraically closed field in every universe `u` -/

lemma countable_poly_rat : Countable (Polynomial ℚ) := by
  have huniv : (Set.univ : Set (Polynomial ℚ)) =
      ⋃ n : ℕ, Set.range (fun f : Fin n → ℚ => ∑ i : Fin n, C (f i) * X ^ (i : ℕ)) := by
    ext p
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    refine ⟨p.natDegree + 1, fun i => p.coeff i, ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i)]
    exact (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self p.natDegree)).symm
  rw [← Set.countable_univ_iff, huniv]
  have hrat : Countable ℚ := by
    let encZ : ℤ → ℕ := fun z =>
      match z with
      | Int.ofNat m => 2 * m
      | Int.negSucc m => 2 * m + 1
    have hencZ : Function.Injective encZ := fun a b h => by
      cases a <;> cases b <;> dsimp only [encZ] at h <;> congr 1 <;> omega
    refine Function.Injective.countable (f := fun r : ℚ => Nat.pair (encZ r.num) r.den)
      fun a b h => ?_
    exact Rat.ext (hencZ (Nat.pair_eq_pair.mp h).1) (Nat.pair_eq_pair.mp h).2
  have hfin : ∀ n : ℕ, Countable (Fin n → ℚ) := fun n => by
    induction n with
    | zero => exact inferInstance
    | succ k ih =>
      obtain ⟨f1, hf1⟩ := @exists_injective_nat ℚ hrat
      obtain ⟨f2, hf2⟩ := @exists_injective_nat (Fin k → ℚ) ih
      let g : (Fin (k + 1) → ℚ) → ℕ := fun v => Nat.pair (f1 (v 0)) (f2 (Fin.tail v))
      refine Function.Injective.countable (f := g) fun u v huv => ?_
      have h0 : u 0 = v 0 := hf1 (Nat.pair_eq_pair.mp huv).1
      have ht : Fin.tail u = Fin.tail v := hf2 (Nat.pair_eq_pair.mp huv).2
      ext i; exact Fin.cases h0 (fun j => congrFun ht j) i
  exact Set.countable_iUnion fun n => @Set.countable_range _ _ (hfin n) _

lemma countable_algebraicClosure_rat : Countable (AlgebraicClosure ℚ) := by
  have : Countable (Polynomial ℚ) := countable_poly_rat
  have : Countable {p : Polynomial ℚ // p ≠ 0} := Subtype.countable
  have huniv : (Set.univ : Set (AlgebraicClosure ℚ)) =
      ⋃ p : {p : Polynomial ℚ // p ≠ 0},
        {x : AlgebraicClosure ℚ | (p.1.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot x} := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    have hx : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
    refine ⟨⟨minpoly ℚ x, minpoly.ne_zero hx⟩, ?_⟩
    show (Polynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (minpoly ℚ x)).IsRoot x
    rw [IsRoot.def, eval_map, ← aeval_def, minpoly.aeval]
  rw [← Set.countable_univ_iff, huniv]
  refine Set.countable_iUnion fun p => Set.Finite.countable ?_
  classical
  have hne : p.1.map (algebraMap ℚ (AlgebraicClosure ℚ)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mpr p.2
  refine (p.1.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.toFinset.finite_toSet.subset ?_
  intro x hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne]
  exact hx

lemma isAlgClosed_of_ringEquiv_u {F : Type*} [Field F] [IsAlgClosed F]
    {K : Type u} [Field K] (e : K ≃+* F) : IsAlgClosed K :=
  IsAlgClosed.of_exists_root K fun p _ hirr => by
    have hdeg : 0 < (p.map e.toRingHom).degree := by
      rw [degree_map_eq_of_injective e.injective]
      exact hirr.degree_pos
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map e.toRingHom) (ne_of_gt hdeg)
    refine ⟨e.symm r, e.injective ?_⟩
    rw [map_zero]
    change e.toRingHom (p.eval₂ (RingHom.id K) (e.symm r)) = 0
    rw [hom_eval₂ p (RingHom.id K) e.toRingHom (e.symm r), RingHom.comp_id,
      show e.toRingHom (e.symm r) = r from e.apply_symm_apply r]
    rwa [IsRoot.def, eval_map] at hr

lemma exists_countable_algClosed_field :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (q : ℕ ≃ K), q 0 = 0 := by
  classical
  let K : Type u := ULift.{u} (AlgebraicClosure ℚ)
  let _ : Field K := Equiv.ulift.field
  have he : K ≃+* AlgebraicClosure ℚ := Equiv.ulift.ringEquiv
  have : IsAlgClosed K := isAlgClosed_of_ringEquiv_u he
  have : Countable (AlgebraicClosure ℚ) := countable_algebraicClosure_rat
  have : Countable K := Equiv.ulift.injective.countable
  have : Infinite K := Infinite.of_injective Equiv.ulift.symm Equiv.ulift.symm.injective
  obtain ⟨f, hf⟩ := exists_injective_nat K
  obtain ⟨e₀, he₀⟩ := Function.Embedding.schroeder_bernstein (Infinite.natEmbedding K).2 hf
  let e : ℕ ≃ K := Equiv.ofBijective e₀ he₀
  let e' : ℕ ≃ K := (Equiv.swap 0 (e.symm 0)).trans e
  refine ⟨K, inferInstance, inferInstance, e', ?_⟩
  change e (Equiv.swap 0 (e.symm 0) 0) = 0
  rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

/-! ### Gluing morphisms out of `Spec R` on two complementary `Localization.Away` opens -/

section GlueTwoAway

noncomputable def liftAway {R S : Type u} [CommRing R] [CommRing S]
    (x : R) (φ : R →+* S) (hx : IsUnit (φ x)) : Localization.Away x →+* S :=
  letI : Algebra R S := φ.toAlgebra
  IsLocalization.Away.lift (S := Localization.Away x) x hx

@[simp]
lemma liftAway_algebraMap {R S : Type u} [CommRing R] [CommRing S]
    (x : R) (φ : R →+* S) (hx : IsUnit (φ x)) (r : R) :
    liftAway x φ hx (algebraMap R (Localization.Away x) r) = φ r := by
  let _ : Algebra R S := φ.toAlgebra
  exact IsLocalization.Away.lift_eq (S := Localization.Away x) x hx r

lemma isUnit_finset_prod {M ι : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M)
    (hf : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

noncomputable def awayMapLeft {R : Type u} [CommRing R] (f g : R) :
    Localization.Away f →+* Localization.Away (f * g) :=
  IsLocalization.Away.lift (S := Localization.Away f) f
    (isUnit_of_mul_isUnit_left (y := algebraMap R (Localization.Away (f * g)) g) <| by
      rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (f * g))

noncomputable def awayMapRight {R : Type u} [CommRing R] (f g : R) :
    Localization.Away g →+* Localization.Away (f * g) :=
  IsLocalization.Away.lift (S := Localization.Away g) g
    (isUnit_of_mul_isUnit_right (x := algebraMap R (Localization.Away (f * g)) f) <| by
      rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (f * g))

@[simp]
lemma awayMapLeft_algebraMap {R : Type u} [CommRing R] (f g r : R) :
    awayMapLeft f g (algebraMap R (Localization.Away f) r) =
      algebraMap R (Localization.Away (f * g)) r :=
  IsLocalization.Away.lift_eq (S := Localization.Away f) f _ r

@[simp]
lemma awayMapRight_algebraMap {R : Type u} [CommRing R] (f g r : R) :
    awayMapRight f g (algebraMap R (Localization.Away g) r) =
      algebraMap R (Localization.Away (f * g)) r :=
  IsLocalization.Away.lift_eq (S := Localization.Away g) g _ r

lemma awayMap_comp {R : Type u} [CommRing R] (f g : R) :
    (awayMapLeft f g).comp (algebraMap R (Localization.Away f)) =
      (awayMapRight f g).comp (algebraMap R (Localization.Away g)) := by
  ext r; simp

noncomputable def specAwayMap (R : Type u) [CommRing R] (f : R) :
    Spec (.of (Localization.Away f)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))

instance isOpenImmersion_specAwayMap (R : Type u) [CommRing R] (f : R) :
    IsOpenImmersion (specAwayMap R f) :=
  IsOpenImmersion.of_isLocalization (R := CommRingCat.of R) (S := CommRingCat.of (Localization.Away f)) f

lemma range_specAwayMap (R : Type u) [CommRing R] (f : R) :
    Set.range (specAwayMap R f).base = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away f) f

noncomputable def twoAwayCover {R : Type u} [CommRing R] (f g : R)
    (hfg : Ideal.span ({f, g} : Set R) = ⊤) : (Spec (.of R)).OpenCover where
  I₀ := ULift.{u} Bool
  X b := bif b.down then Spec (.of (Localization.Away f)) else Spec (.of (Localization.Away g))
  f b :=
    match b with
    | ⟨true⟩ => specAwayMap R f
    | ⟨false⟩ => specAwayMap R g
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun b => ?_⟩
    · by_cases hf : f ∈ x.asIdeal
      · have hg : g ∉ x.asIdeal := fun hg => x.isPrime.ne_top <| by
          rw [eq_top_iff, ← hfg, Ideal.span_le]
          rintro r (rfl | rfl) <;> assumption
        refine ⟨⟨false⟩, ?_⟩
        change x ∈ Set.range (specAwayMap R g).base
        rw [range_specAwayMap]; exact hg
      · refine ⟨⟨true⟩, ?_⟩
        change x ∈ Set.range (specAwayMap R f).base
        rw [range_specAwayMap]; exact hf
    · rcases b with ⟨true | false⟩ <;> dsimp <;> infer_instance

lemma pullback_twoAway_eq {R : Type u} [CommRing R] {Z : Scheme.{u}} (f g : R)
    (m₁ : Spec (.of (Localization.Away f)) ⟶ Z)
    (m₂ : Spec (.of (Localization.Away g)) ⟶ Z)
    (h₁₂ : Spec.map (CommRingCat.ofHom (awayMapLeft f g)) ≫ m₁ =
      Spec.map (CommRingCat.ofHom (awayMapRight f g)) ≫ m₂) :
    pullback.fst (specAwayMap R f) (specAwayMap R g) ≫ m₁ =
      pullback.snd (specAwayMap R f) (specAwayMap R g) ≫ m₂ := by
  let jl : Spec (.of (Localization.Away (f * g))) ⟶ Spec (.of (Localization.Away f)) :=
    Spec.map (CommRingCat.ofHom (awayMapLeft f g))
  let jr : Spec (.of (Localization.Away (f * g))) ⟶ Spec (.of (Localization.Away g)) :=
    Spec.map (CommRingCat.ofHom (awayMapRight f g))
  have hjl : jl ≫ specAwayMap R f = specAwayMap R (f * g) := by
    simp only [jl, specAwayMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext r; simp
  have hcomm : jl ≫ specAwayMap R f = jr ≫ specAwayMap R g := by
    simp only [jl, jr, specAwayMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, awayMap_comp]
  let l : Spec (.of (Localization.Away (f * g))) ⟶
      pullback (specAwayMap R f) (specAwayMap R g) :=
    pullback.lift jl jr hcomm
  let pf := pullback.fst (specAwayMap R f) (specAwayMap R g) ≫ specAwayMap R f
  have hlf : l ≫ pf = specAwayMap R (f * g) := by
    dsimp [l, pf]; rw [pullback.lift_fst_assoc, hjl]
  have : IsOpenImmersion (l ≫ pf) := by rw [hlf]; infer_instance
  have : IsOpenImmersion l := IsOpenImmersion.of_comp l pf
  have hsurj : Function.Surjective l.base := by
    intro p
    let x : Spec (.of R) := pf.base p
    have hxf : x ∈ Set.range (specAwayMap R f).base :=
      ⟨(pullback.fst (specAwayMap R f) (specAwayMap R g)).base p, rfl⟩
    have hxg : x ∈ Set.range (specAwayMap R g).base :=
      ⟨(pullback.snd (specAwayMap R f) (specAwayMap R g)).base p, by
        exact (congrArg (fun k => k.base p)
          (pullback.condition (f := specAwayMap R f) (g := specAwayMap R g))).symm⟩
    rw [range_specAwayMap] at hxf hxg
    have hxfg : x ∈ Set.range (specAwayMap R (f * g)).base := by
      rw [range_specAwayMap]
      exact fun hmem => (x.isPrime.mul_mem_iff_mem_or_mem.mp hmem).elim hxf hxg
    obtain ⟨q, hq⟩ := hxfg
    refine ⟨q, pf.isOpenEmbedding.injective ?_⟩
    have hq' : (l ≫ pf).base q = x := by rw [hlf]; exact hq
    exact hq'
  have : Epi l.base := (TopCat.epi_iff_surjective l.base).mpr hsurj
  have : IsIso l := IsOpenImmersion.isIso l
  rw [← cancel_epi l, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  exact h₁₂

lemma pullback_twoAway_symm {R : Type u} [CommRing R] {Z : Scheme.{u}} (f g : R)
    (m₁ : Spec (.of (Localization.Away f)) ⟶ Z)
    (m₂ : Spec (.of (Localization.Away g)) ⟶ Z)
    (h₁₂ : Spec.map (CommRingCat.ofHom (awayMapLeft f g)) ≫ m₁ =
      Spec.map (CommRingCat.ofHom (awayMapRight f g)) ≫ m₂) :
    Spec.map (CommRingCat.ofHom (awayMapLeft g f)) ≫ m₂ =
      Spec.map (CommRingCat.ofHom (awayMapRight g f)) ≫ m₁ := by
  let sw : Localization.Away (f * g) →+* Localization.Away (g * f) :=
    IsLocalization.Away.lift (S := Localization.Away (f * g)) (f * g)
      (by rw [mul_comm f g]; exact IsLocalization.Away.algebraMap_isUnit (g * f))
  have hl : awayMapLeft g f = sw.comp (awayMapRight f g) :=
    IsLocalization.ringHom_ext (Submonoid.powers g) <| by
      ext r; simp [sw, IsLocalization.Away.lift_eq (S := Localization.Away (f * g))]
  have hr : awayMapRight g f = sw.comp (awayMapLeft f g) :=
    IsLocalization.ringHom_ext (Submonoid.powers f) <| by
      ext r; simp [sw, IsLocalization.Away.lift_eq (S := Localization.Away (f * g))]
  rw [hl, hr, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc, h₁₂]

noncomputable def glueTwoAway {R : Type u} [CommRing R] {Z : Scheme.{u}} (f g : R)
    (hfg : Ideal.span ({f, g} : Set R) = ⊤)
    (m₁ : Spec (.of (Localization.Away f)) ⟶ Z)
    (m₂ : Spec (.of (Localization.Away g)) ⟶ Z)
    (h₁₂ : Spec.map (CommRingCat.ofHom (awayMapLeft f g)) ≫ m₁ =
      Spec.map (CommRingCat.ofHom (awayMapRight f g)) ≫ m₂) :
    Spec (.of R) ⟶ Z :=
  (twoAwayCover f g hfg).glueMorphisms
    (fun b => match b with | ⟨true⟩ => m₁ | ⟨false⟩ => m₂)
    (by
      rintro ⟨i⟩ ⟨j⟩
      cases i <;> cases j
      · dsimp [twoAwayCover]
        have hfs : pullback.fst (specAwayMap R g) (specAwayMap R g) =
            pullback.snd (specAwayMap R g) (specAwayMap R g) := by
          rw [← cancel_mono (specAwayMap R g), pullback.condition]
        rw [hfs]
      · exact pullback_twoAway_eq g f m₂ m₁ (pullback_twoAway_symm f g m₁ m₂ h₁₂)
      · exact pullback_twoAway_eq f g m₁ m₂ h₁₂
      · dsimp [twoAwayCover]
        have hfs : pullback.fst (specAwayMap R f) (specAwayMap R f) =
            pullback.snd (specAwayMap R f) (specAwayMap R f) := by
          rw [← cancel_mono (specAwayMap R f), pullback.condition]
        rw [hfs])

@[simp]
lemma specAwayMap_left_glueTwoAway {R : Type u} [CommRing R] {Z : Scheme.{u}} (f g : R)
    (hfg : Ideal.span ({f, g} : Set R) = ⊤)
    (m₁ : Spec (.of (Localization.Away f)) ⟶ Z)
    (m₂ : Spec (.of (Localization.Away g)) ⟶ Z) (h₁₂) :
    specAwayMap R f ≫ glueTwoAway f g hfg m₁ m₂ h₁₂ = m₁ :=
  (twoAwayCover f g hfg).ι_glueMorphisms _ _ ⟨true⟩

@[simp]
lemma specAwayMap_right_glueTwoAway {R : Type u} [CommRing R] {Z : Scheme.{u}} (f g : R)
    (hfg : Ideal.span ({f, g} : Set R) = ⊤)
    (m₁ : Spec (.of (Localization.Away f)) ⟶ Z)
    (m₂ : Spec (.of (Localization.Away g)) ⟶ Z) (h₁₂) :
    specAwayMap R g ≫ glueTwoAway f g hfg m₁ m₂ h₁₂ = m₂ :=
  (twoAwayCover f g hfg).ι_glueMorphisms _ _ ⟨false⟩

lemma glueTwoAway_ext {R : Type u} [CommRing R] {Z : Scheme.{u}} (f g : R)
    (hfg : Ideal.span ({f, g} : Set R) = ⊤) {a b : Spec (.of R) ⟶ Z}
    (h₁ : specAwayMap R f ≫ a = specAwayMap R f ≫ b)
    (h₂ : specAwayMap R g ≫ a = specAwayMap R g ≫ b) : a = b :=
  (twoAwayCover f g hfg).hom_ext _ _ fun i => by rcases i with ⟨true | false⟩ <;> assumption

lemma spec_eval_comp_of_away {R K : Type u} [CommRing R] [Field K] {Z : Scheme.{u}}
    (φ : R →+* K) (g : R) (hg : φ g ≠ 0) (m : Spec (.of R) ⟶ Z) :
    Spec.map (CommRingCat.ofHom φ) ≫ m =
      Spec.map (CommRingCat.ofHom (liftAway g φ (IsUnit.mk0 (φ g) hg))) ≫
        (specAwayMap R g ≫ m) := by
  rw [← Category.assoc, specAwayMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; ext r; simp

end GlueTwoAway

/-! ### The sequential ind-scheme of pinched projective lines `Y_n` -/

section PinchedP1

variable {K : Type u} [Field K] (q : ℕ ≃ K)

def ptA (n : ℕ) : K := q (n + 1)

noncomputable def ptC (n i : ℕ) : K := (q i - ptA q n)⁻¹

lemma q_sub_ptA_ne_zero {n i : ℕ} (hi : i ≠ n + 1) : q i - ptA q n ≠ 0 :=
  sub_ne_zero.mpr (q.injective.ne hi)

lemma ptC_ne_zero {n i : ℕ} (hi : i ≠ n + 1) : ptC q n i ≠ 0 :=
  inv_ne_zero (q_sub_ptA_ne_zero q hi)

noncomputable def ringB (n : ℕ) : Subring (Polynomial K) where
  carrier := {P | ∀ i ≤ n, P.eval (ptC q n i) = P.eval 0}
  mul_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  one_mem' _ _ := by simp
  add_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := by simp
  neg_mem' {a} ha i hi := by simp [ha i hi]

noncomputable def uPoly (n : ℕ) : Polynomial K :=
  X * ∏ i ∈ Finset.range (n + 1), (X - C (ptC q n i))

lemma uPoly_eval_zero (n : ℕ) : (uPoly q n).eval 0 = 0 := by simp [uPoly]

lemma uPoly_eval_ptC {n i : ℕ} (hi : i ≤ n) : (uPoly q n).eval (ptC q n i) = 0 := by
  rw [uPoly, eval_mul, eval_X, eval_prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) (by simp))

lemma mul_uPoly_mem_ringB (n : ℕ) (P : Polynomial K) : P * uPoly q n ∈ ringB q n := fun _ hi => by
  simp [uPoly_eval_ptC q hi, uPoly_eval_zero q n]

noncomputable def elemU (n : ℕ) : ringB q n :=
  ⟨uPoly q n, by simpa using mul_uPoly_mem_ringB q n 1⟩

lemma uPoly_eval_ne_zero {n : ℕ} {x : K} (hx0 : x ≠ 0) (hxc : ∀ i ≤ n, x ≠ ptC q n i) :
    (uPoly q n).eval x ≠ 0 := by
  rw [uPoly, eval_mul, eval_X, eval_prod]
  refine mul_ne_zero hx0 (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact hxc i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

noncomputable def pPoly (n : ℕ) : Polynomial K :=
  ∏ i ∈ Finset.range (n + 1), (X - C (q i))

lemma pPoly_succ (n : ℕ) : pPoly q (n + 1) = pPoly q n * (X - C (ptA q n)) := by
  simp [pPoly, Finset.prod_range_succ, ptA]

lemma pPoly_eval_ne_zero {n m : ℕ} (hm : n < m) : (pPoly q n).eval (q m) ≠ 0 := by
  rw [pPoly, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact q.injective.ne (Nat.ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hi) hm))

abbrev RingC (n : ℕ) : Type u := Localization.Away (pPoly q n)

lemma isUnit_factor_in_ringC {n i : ℕ} (hi : i ≤ n) :
    IsUnit (algebraMap (Polynomial K) (RingC q n) (X - C (q i))) := by
  have hdvd : X - C (q i) ∣ pPoly q n :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  rcases hdvd with ⟨r, hr⟩
  have hu : IsUnit (algebraMap (Polynomial K) (RingC q n) (pPoly q n)) :=
    IsLocalization.Away.algebraMap_isUnit (pPoly q n)
  have hu' : IsUnit (algebraMap (Polynomial K) (RingC q n) (X - C (q i)) *
      algebraMap (Polynomial K) (RingC q n) r) := by rwa [← map_mul, ← hr]
  exact isUnit_of_mul_isUnit_left hu'

lemma isUnit_pPoly_le {m n : ℕ} (h : m ≤ n) :
    IsUnit (algebraMap (Polynomial K) (RingC q n) (pPoly q m)) := by
  change IsUnit (algebraMap (Polynomial K) (RingC q n) (∏ i ∈ Finset.range (m + 1), (X - C (q i))))
  rw [map_prod]
  exact isUnit_finset_prod _ _ fun i hi =>
    isUnit_factor_in_ringC q (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) h)

noncomputable def mapCSucc (n : ℕ) : RingC q n →+* RingC q (n + 1) :=
  IsLocalization.Away.lift (S := RingC q n) (pPoly q n) (isUnit_pPoly_le q (Nat.le_succ n))

@[simp]
lemma mapCSucc_algebraMap (n : ℕ) (P : Polynomial K) :
    mapCSucc q n (algebraMap (Polynomial K) (RingC q n) P) =
      algebraMap (Polynomial K) (RingC q (n + 1)) P :=
  IsLocalization.Away.lift_eq (S := RingC q n) (pPoly q n) _ P

noncomputable def elemTSub (n m : ℕ) : RingC q n :=
  algebraMap (Polynomial K) (RingC q n) (X - C (q m))

lemma isUnit_mapCSucc_elemTSub (n : ℕ) :
    IsUnit (mapCSucc q n (elemTSub q n (n + 1))) := by
  rw [elemTSub, mapCSucc_algebraMap]
  exact isUnit_factor_in_ringC q (le_refl (n + 1))

noncomputable def ringCSuccToFun (n : ℕ) :
    Localization.Away (elemTSub q n (n + 1)) →+* RingC q (n + 1) :=
  liftAway (elemTSub q n (n + 1)) (mapCSucc q n) (isUnit_mapCSucc_elemTSub q n)

@[simp]
lemma ringCSuccToFun_algebraMap (n : ℕ) (x : RingC q n) :
    ringCSuccToFun q n (algebraMap (RingC q n) (Localization.Away (elemTSub q n (n + 1))) x) =
      mapCSucc q n x :=
  liftAway_algebraMap _ _ _ x

noncomputable def ringCSuccEquiv (n : ℕ) :
    Localization.Away (elemTSub q n (n + 1)) ≃+* RingC q (n + 1) := by
  let base : Polynomial K →+* Localization.Away (elemTSub q n (n + 1)) :=
    (algebraMap (RingC q n) _).comp (algebraMap (Polynomial K) (RingC q n))
  have hbaseUnit : IsUnit (base (pPoly q (n + 1))) := by
    rw [pPoly_succ, map_mul]
    refine IsUnit.mul ?_ (IsLocalization.Away.algebraMap_isUnit (elemTSub q n (n + 1)))
    exact (algebraMap (RingC q n) (Localization.Away (elemTSub q n (n + 1)))).isUnit_map
      (IsLocalization.Away.algebraMap_isUnit (pPoly q n))
  let invFun : RingC q (n + 1) →+* Localization.Away (elemTSub q n (n + 1)) :=
    liftAway (pPoly q (n + 1)) base hbaseUnit
  have h1 : invFun.comp (ringCSuccToFun q n) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (elemTSub q n (n + 1)))
    apply IsLocalization.ringHom_ext (Submonoid.powers (pPoly q n))
    exact RingHom.ext fun P => by simp [invFun, base]
  have h2 : (ringCSuccToFun q n).comp invFun = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (pPoly q (n + 1)))
    exact RingHom.ext fun P => by simp [invFun, base]
  exact RingEquiv.ofRingHom (ringCSuccToFun q n) invFun h2 h1

noncomputable def invTSub (n : ℕ) : RingC q (n + 1) :=
  ↑(isUnit_factor_in_ringC q (n := n + 1) (le_refl (n + 1))).unit⁻¹

lemma mul_invTSub (n : ℕ) :
    algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (ptA q n)) * invTSub q n = 1 :=
  (isUnit_factor_in_ringC q (n := n + 1) (le_refl (n + 1))).mul_val_inv

lemma invTSub_mul (n : ℕ) :
    invTSub q n * algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (ptA q n)) = 1 :=
  (isUnit_factor_in_ringC q (n := n + 1) (le_refl (n + 1))).val_inv_mul

noncomputable def polyToCSucc (n : ℕ) : Polynomial K →+* RingC q (n + 1) :=
  Polynomial.eval₂RingHom ((algebraMap (Polynomial K) (RingC q (n + 1))).comp C) (invTSub q n)

noncomputable def mapBToCSucc (n : ℕ) : ringB q n →+* RingC q (n + 1) :=
  (polyToCSucc q n).comp (ringB q n).subtype

lemma isUnit_mapBToCSucc_elemU (n : ℕ) : IsUnit (mapBToCSucc q n (elemU q n)) := by
  change IsUnit (polyToCSucc q n (uPoly q n))
  rw [uPoly, map_mul, map_prod]
  have hu0 : IsUnit (invTSub q n) := Units.isUnit _
  have hX : polyToCSucc q n X = invTSub q n := by simp [polyToCSucc]
  rw [hX]
  refine IsUnit.mul hu0 (isUnit_finset_prod _ _ fun i hi => ?_)
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hne : q i - ptA q n ≠ 0 := q_sub_ptA_ne_zero q (Nat.ne_of_lt (Nat.lt_succ_of_le hle))
  have hsub : polyToCSucc q n (X - C (ptC q n i)) =
      invTSub q n - algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptC q n i)) := by
    simp [polyToCSucc]
  rw [hsub]
  have hfac : invTSub q n - algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptC q n i)) =
      -(algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (q i))) * invTSub q n *
        algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptC q n i)) := by
    have h1 : algebraMap (Polynomial K) (RingC q (n + 1)) (C (q i - ptA q n)) *
        algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptC q n i)) = 1 := by
      rw [← map_mul, ← C_mul, ptC, mul_inv_cancel₀ hne, C_1, map_one]
    have h2 : algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (q i)) =
        algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (ptA q n)) -
          algebraMap (Polynomial K) (RingC q (n + 1)) (C (q i - ptA q n)) := by
      rw [← map_sub]; congr 1; simp [map_sub]
    rw [h2]
    calc invTSub q n - algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptC q n i))
        = invTSub q n * (algebraMap _ _ (C (q i - ptA q n)) * algebraMap _ _ (C (ptC q n i))) -
            (algebraMap _ _ (X - C (ptA q n)) * invTSub q n) *
              algebraMap _ _ (C (ptC q n i)) := by
          rw [h1, mul_invTSub q n, mul_one, one_mul]
      _ = _ := by ring
  rw [hfac]
  refine IsUnit.mul (IsUnit.mul ?_ hu0) ?_
  · exact (isUnit_factor_in_ringC q (Nat.le_succ_of_le hle)).neg
  · exact (IsUnit.mk0 (ptC q n i) (inv_ne_zero hne)).map
      ((algebraMap (Polynomial K) (RingC q (n + 1))).comp C)

noncomputable def awayUToCSucc (n : ℕ) :
    Localization.Away (elemU q n) →+* RingC q (n + 1) :=
  liftAway (elemU q n) (mapBToCSucc q n) (isUnit_mapBToCSucc_elemU q n)

@[simp]
lemma awayUToCSucc_algebraMap (n : ℕ) (b : ringB q n) :
    awayUToCSucc q n (algebraMap (ringB q n) (Localization.Away (elemU q n)) b) =
      mapBToCSucc q n b :=
  liftAway_algebraMap _ _ _ b

noncomputable def awayUEquivCSucc (n : ℕ) :
    Localization.Away (elemU q n) ≃+* RingC q (n + 1) := by
  let toFun := awayUToCSucc q n
  let bToLoc : ringB q n →+* Localization.Away (elemU q n) := algebraMap _ _
  have huUnit : IsUnit (bToLoc (elemU q n)) := IsLocalization.Away.algebraMap_isUnit (elemU q n)
  let invU : Localization.Away (elemU q n) := ↑huUnit.unit⁻¹
  let polyToLoc : Polynomial K →+* Localization.Away (elemU q n) :=
    { toFun := fun P => bToLoc ⟨P * uPoly q n, mul_uPoly_mem_ringB q n P⟩ * invU
      map_one' := by
        have : (⟨1 * uPoly q n, mul_uPoly_mem_ringB q n 1⟩ : ringB q n) = elemU q n :=
          Subtype.ext (one_mul _)
        rw [this]; exact huUnit.mul_val_inv
      map_zero' := by
        have : (⟨0 * uPoly q n, mul_uPoly_mem_ringB q n 0⟩ : ringB q n) = 0 :=
          Subtype.ext (zero_mul _)
        rw [this, map_zero, zero_mul]
      map_add' := fun P Q => by
        have : (⟨(P + Q) * uPoly q n, mul_uPoly_mem_ringB q n (P + Q)⟩ : ringB q n) =
            ⟨P * uPoly q n, mul_uPoly_mem_ringB q n P⟩ +
              ⟨Q * uPoly q n, mul_uPoly_mem_ringB q n Q⟩ := Subtype.ext (add_mul _ _ _)
        rw [this, map_add, add_mul]
      map_mul' := fun P Q => by
        have h1 : (⟨P * Q * uPoly q n, mul_uPoly_mem_ringB q n (P * Q)⟩ : ringB q n) *
            elemU q n =
            ⟨P * uPoly q n, mul_uPoly_mem_ringB q n P⟩ *
              ⟨Q * uPoly q n, mul_uPoly_mem_ringB q n Q⟩ :=
          Subtype.ext (show P * Q * uPoly q n * uPoly q n =
            P * uPoly q n * (Q * uPoly q n) by ring)
        have h2 := congrArg bToLoc h1
        rw [map_mul, map_mul] at h2
        calc bToLoc ⟨P * Q * uPoly q n, _⟩ * invU
            = bToLoc ⟨P * Q * uPoly q n, _⟩ * (bToLoc (elemU q n) * invU) * invU := by
              rw [huUnit.mul_val_inv, mul_one]
          _ = (bToLoc ⟨P * Q * uPoly q n, _⟩ * bToLoc (elemU q n)) * invU * invU := by ring
          _ = (bToLoc ⟨P * uPoly q n, _⟩ * invU) * (bToLoc ⟨Q * uPoly q n, _⟩ * invU) := by
              rw [h2]; ring }
  have hpoly_sub : ∀ b : ringB q n, polyToLoc b.1 = bToLoc b := fun b => by
    have : (⟨b.1 * uPoly q n, mul_uPoly_mem_ringB q n b.1⟩ : ringB q n) = b * elemU q n :=
      Subtype.ext rfl
    change bToLoc ⟨b.1 * uPoly q n, _⟩ * invU = bToLoc b
    rw [this, map_mul, mul_assoc, huUnit.mul_val_inv, mul_one]
  have hpoly_u : IsUnit (polyToLoc (uPoly q n)) := by
    rw [show uPoly q n = (elemU q n).1 from rfl, hpoly_sub]; exact huUnit
  have hXUnit : IsUnit (polyToLoc X) := by
    rw [uPoly, map_mul] at hpoly_u; exact isUnit_of_mul_isUnit_left hpoly_u
  let invX : Localization.Away (elemU q n) := ↑hXUnit.unit⁻¹
  have hinvX_unit : IsUnit invX := Units.isUnit _
  let tToLoc : Polynomial K →+* Localization.Away (elemU q n) :=
    Polynomial.eval₂RingHom (polyToLoc.comp C) (polyToLoc (C (ptA q n)) + invX)
  have htUnit : IsUnit (tToLoc (pPoly q (n + 1))) := by
    rw [pPoly_succ, map_mul]
    have hlast : tToLoc (X - C (ptA q n)) = invX := by simp [tToLoc]
    refine IsUnit.mul ?_ (by rw [hlast]; exact hinvX_unit)
    rw [pPoly, map_prod]
    refine isUnit_finset_prod _ _ fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : q i - ptA q n ≠ 0 := q_sub_ptA_ne_zero q (Nat.ne_of_lt (Nat.lt_succ_of_le hle))
    have hci : IsUnit (polyToLoc (X - C (ptC q n i))) := by
      rcases dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => X - C (ptC q n j)) hi) X with ⟨r, hr⟩
      have hu : IsUnit (polyToLoc (X - C (ptC q n i)) * polyToLoc r) := by
        rw [← map_mul, ← hr]; exact hpoly_u
      exact isUnit_of_mul_isUnit_left hu
    have hfac : tToLoc (X - C (q i)) =
        -(polyToLoc (C (q i - ptA q n))) * invX * polyToLoc (X - C (ptC q n i)) := by
      have h1 : polyToLoc (C (q i - ptA q n)) * polyToLoc (C (ptC q n i)) = 1 := by
        rw [← map_mul, ← C_mul, ptC, mul_inv_cancel₀ hne, C_1, map_one]
      have h2 : tToLoc (X - C (q i)) = invX - polyToLoc (C (q i - ptA q n)) := by
        simp only [tToLoc, coe_eval₂RingHom, eval₂_sub, eval₂_X, eval₂_C, RingHom.coe_comp,
          Function.comp_apply]
        have : polyToLoc (C (ptA q n)) - polyToLoc (C (q i)) = -polyToLoc (C (q i - ptA q n)) := by
          rw [← map_sub, ← map_neg]; congr 1; simp [map_sub]
        rw [add_sub_right_comm, this]; ring
      rw [h2]
      calc invX - polyToLoc (C (q i - ptA q n))
          = invX * (polyToLoc (C (q i - ptA q n)) * polyToLoc (C (ptC q n i))) -
              polyToLoc (C (q i - ptA q n)) * (invX * polyToLoc X) := by
            rw [h1, hXUnit.val_inv_mul, mul_one, mul_one]
        _ = -(polyToLoc (C (q i - ptA q n))) * invX *
              (polyToLoc X - polyToLoc (C (ptC q n i))) := by ring
        _ = _ := by rw [← map_sub polyToLoc]
    rw [hfac]
    exact IsUnit.mul (IsUnit.mul (((IsUnit.mk0 _ hne).map (polyToLoc.comp C)).neg) hinvX_unit) hci
  let invFun : RingC q (n + 1) →+* Localization.Away (elemU q n) :=
    liftAway (pPoly q (n + 1)) tToLoc htUnit
  have hto_poly : ∀ P : Polynomial K, toFun (polyToLoc P) = polyToCSucc q n P := fun P => by
    change awayUToCSucc q n (bToLoc ⟨P * uPoly q n, _⟩ * invU) = _
    rw [map_mul, awayUToCSucc_algebraMap]
    have hinv : mapBToCSucc q n (elemU q n) * toFun invU = 1 := by
      rw [← awayUToCSucc_algebraMap q n (elemU q n)]
      change toFun (bToLoc (elemU q n)) * toFun invU = 1
      rw [← map_mul, huUnit.mul_val_inv, map_one]
    change polyToCSucc q n (P * uPoly q n) * toFun invU = polyToCSucc q n P
    rw [map_mul, mul_assoc]
    change polyToCSucc q n P * (mapBToCSucc q n (elemU q n) * toFun invU) = _
    rw [hinv, mul_one]
  have hto_invX : toFun invX =
      algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (ptA q n)) := by
    have h1 : toFun (polyToLoc X) * toFun invX = 1 := by
      rw [← map_mul, hXUnit.mul_val_inv, map_one]
    have hpx : polyToCSucc q n X = invTSub q n := by simp [polyToCSucc]
    rw [hto_poly, hpx] at h1
    calc toFun invX
        = (algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (ptA q n)) * invTSub q n) *
            toFun invX := by rw [mul_invTSub q n, one_mul]
      _ = algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (ptA q n)) *
            (invTSub q n * toFun invX) := by ring
      _ = algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (ptA q n)) := by rw [h1, mul_one]
  have hinv_invT : invFun (invTSub q n) = polyToLoc X := by
    have h1 : invFun (algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (ptA q n))) = invX := by
      simp [invFun, tToLoc]
    have h2 : invX * invFun (invTSub q n) = 1 := by
      rw [← h1, ← map_mul, mul_invTSub q n, map_one]
    calc invFun (invTSub q n)
        = (polyToLoc X * invX) * invFun (invTSub q n) := by rw [hXUnit.mul_val_inv, one_mul]
      _ = polyToLoc X * (invX * invFun (invTSub q n)) := by ring
      _ = polyToLoc X := by rw [h2, mul_one]
  have hcomp1 : invFun.comp toFun = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (elemU q n))
    ext b
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, toFun,
      awayUToCSucc_algebraMap]
    have hpc : invFun.comp (polyToCSucc q n) = polyToLoc :=
      Polynomial.ringHom_ext (fun r => by simp [invFun, polyToCSucc, tToLoc])
        (by simp [polyToCSucc, hinv_invT])
    exact DFunLike.congr_fun hpc b.1 |>.trans (hpoly_sub b)
  have hcomp2 : toFun.comp invFun = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (pPoly q (n + 1)))
    exact Polynomial.ringHom_ext
      (fun r => by simp [invFun, tToLoc, hto_poly, polyToCSucc])
      (by simp [invFun, tToLoc, hto_poly, polyToCSucc, hto_invX, map_sub])
  exact RingEquiv.ofRingHom toFun invFun hcomp2 hcomp1

noncomputable def openJ1 (n : ℕ) :
    Spec (.of (RingC q (n + 1))) ⟶ Spec (.of (ringB q n)) :=
  Spec.map (CommRingCat.ofHom (mapBToCSucc q n))

noncomputable def openJ2 (n : ℕ) :
    Spec (.of (RingC q (n + 1))) ⟶ Spec (.of (RingC q n)) :=
  Spec.map (CommRingCat.ofHom (mapCSucc q n))

lemma openJ1_eq (n : ℕ) :
    openJ1 q n =
      Spec.map (CommRingCat.ofHom (awayUEquivCSucc q n).toRingHom) ≫
        specAwayMap (ringB q n) (elemU q n) := by
  simp only [openJ1, specAwayMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; ext b; exact (awayUToCSucc_algebraMap q n b).symm

lemma openJ2_eq (n : ℕ) :
    openJ2 q n =
      Spec.map (CommRingCat.ofHom (ringCSuccEquiv q n).toRingHom) ≫
        specAwayMap (RingC q n) (elemTSub q n (n + 1)) := by
  simp only [openJ2, specAwayMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; ext x; exact (ringCSuccToFun_algebraMap q n x).symm

instance isOpenImmersion_openJ1 (n : ℕ) : IsOpenImmersion (openJ1 q n) := by
  rw [openJ1_eq]
  have : IsIso (Spec.map (CommRingCat.ofHom (awayUEquivCSucc q n).toRingHom)) :=
    ⟨Spec.map (CommRingCat.ofHom (awayUEquivCSucc q n).symm.toRingHom),
      by simp [← Spec.map_comp, ← CommRingCat.ofHom_comp],
      by simp [← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩
  infer_instance

instance isOpenImmersion_openJ2 (n : ℕ) : IsOpenImmersion (openJ2 q n) := by
  rw [openJ2_eq]
  have : IsIso (Spec.map (CommRingCat.ofHom (ringCSuccEquiv q n).toRingHom)) :=
    ⟨Spec.map (CommRingCat.ofHom (ringCSuccEquiv q n).symm.toRingHom),
      by simp [← Spec.map_comp, ← CommRingCat.ofHom_comp],
      by simp [← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩
  infer_instance

/-- The pinched projective line `Y_n = ℙ¹_K / (∞ ~ q_0 ~ ⋯ ~ q_n)`. -/
noncomputable def schemeY (n : ℕ) : Scheme.{u} :=
  pushout (openJ1 q n) (openJ2 q n)

noncomputable def inlY (n : ℕ) : Spec (.of (ringB q n)) ⟶ schemeY q n :=
  pushout.inl (openJ1 q n) (openJ2 q n)

noncomputable def inrY (n : ℕ) : Spec (.of (RingC q n)) ⟶ schemeY q n :=
  pushout.inr (openJ1 q n) (openJ2 q n)

instance isOpenImmersion_inlY (n : ℕ) : IsOpenImmersion (inlY q n) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span (openJ1 q n) (openJ2 q n)) WalkingSpan.left))

/-! ### Step 3b: Transition morphisms `stepY n : Y_n ⟶ Y_{n+1}` -/

noncomputable def ptD (n : ℕ) : K := (ptA q (n + 1) - ptA q n)⁻¹

lemma ptD_ne_zero (n : ℕ) : ptD q n ≠ 0 :=
  inv_ne_zero (sub_ne_zero.mpr (q.injective.ne (by omega)))

lemma ptD_ne_ptC {n i : ℕ} (hi : i ≤ n) : ptD q n ≠ ptC q n i := by
  simp only [ptD, ptC, ptA, ne_eq, inv_inj, sub_left_inj]
  exact q.injective.ne (by omega)

lemma uPoly_eval_ptD_ne_zero (n : ℕ) : (uPoly q n).eval (ptD q n) ≠ 0 :=
  uPoly_eval_ne_zero q (ptD_ne_zero q n) (fun _ hi => ptD_ne_ptC q hi)

noncomputable def vPoly (n : ℕ) : Polynomial K :=
  uPoly q n - C ((uPoly q n).eval (ptD q n))

lemma vPoly_mem_ringB (n : ℕ) : vPoly q n ∈ ringB q n := fun _ hi => by
  simp [vPoly, uPoly_eval_ptC q hi, uPoly_eval_zero q n]

noncomputable def elemV (n : ℕ) : ringB q n := ⟨vPoly q n, vPoly_mem_ringB q n⟩

lemma span_elemU_elemV (n : ℕ) : Ideal.span ({elemU q n, elemV q n} : Set (ringB q n)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  let c : K := (uPoly q n).eval (ptD q n)
  have hc : c ≠ 0 := uPoly_eval_ptD_ne_zero q n
  let cinv : ringB q n := ⟨C c⁻¹, fun _ _ => by simp⟩
  have h1 : cinv * (elemU q n - elemV q n) = 1 := Subtype.ext <| by
    change C c⁻¹ * (uPoly q n - (uPoly q n - C c)) = 1
    rw [sub_sub_cancel, ← C_mul, inv_mul_cancel₀ hc, C_1]
  rw [← h1]
  exact Ideal.mul_mem_left _ cinv (Ideal.sub_mem _
    (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))

lemma vPoly_dvd (n : ℕ) : X - C (ptD q n) ∣ vPoly q n := by
  rw [dvd_iff_isRoot, IsRoot.def, vPoly, eval_sub, eval_C, sub_self]

lemma isUnit_X_sub_ptD_awayVPoly (n : ℕ) :
    IsUnit (algebraMap (Polynomial K) (Localization.Away (vPoly q n)) (X - C (ptD q n))) := by
  rcases vPoly_dvd q n with ⟨Q, hQ⟩
  have hu : IsUnit (algebraMap (Polynomial K) (Localization.Away (vPoly q n)) (X - C (ptD q n)) *
      algebraMap (Polynomial K) (Localization.Away (vPoly q n)) Q) := by
    rw [← map_mul, ← hQ]; exact IsLocalization.Away.algebraMap_isUnit (vPoly q n)
  exact isUnit_of_mul_isUnit_left hu

noncomputable def embAwayV (n : ℕ) :
    Localization.Away (elemV q n) →+* Localization.Away (vPoly q n) :=
  liftAway (elemV q n) ((algebraMap (Polynomial K) _).comp (ringB q n).subtype)
    (IsLocalization.Away.algebraMap_isUnit (vPoly q n))

@[simp]
lemma embAwayV_algebraMap (n : ℕ) (b : ringB q n) :
    embAwayV q n (algebraMap (ringB q n) (Localization.Away (elemV q n)) b) =
      algebraMap (Polynomial K) (Localization.Away (vPoly q n)) b.1 :=
  liftAway_algebraMap _ _ _ b

lemma embAwayV_injective (n : ℕ) : Function.Injective (embAwayV q n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj (Submonoid.powers (elemV q n)) x
  have h1 : embAwayV q n (x * algebraMap (ringB q n) _ s.1) = 0 := by
    rw [map_mul, hx, zero_mul]
  rw [hxs, embAwayV_algebraMap] at h1
  obtain ⟨⟨m, k, rfl⟩, hma⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (vPoly q n))
    (Localization.Away (vPoly q n)) a.1).mp h1
  have hv0 : vPoly q n ≠ 0 := fun h => uPoly_eval_ptD_ne_zero q n <| by
    have := congrArg (Polynomial.eval 0) h
    simpa [vPoly, uPoly_eval_zero] using this
  have ha0 : a = 0 := Subtype.ext ((mul_eq_zero.mp hma).resolve_left (pow_ne_zero k hv0))
  exact (IsLocalization.map_units (Localization.Away (elemV q n)) s).mul_right_cancel
    (by rw [hxs, ha0, map_zero, zero_mul])

noncomputable def mobiusAwayVPoly (n : ℕ) : Polynomial K →+* Localization.Away (vPoly q n) :=
  Polynomial.eval₂RingHom ((algebraMap (Polynomial K) _).comp C)
    (algebraMap (Polynomial K) _ (-C (ptD q n) * X) *
      ↑(isUnit_X_sub_ptD_awayVPoly q n).unit⁻¹)

lemma exists_mapBSuccToAwayV (n : ℕ) (P : ringB q (n + 1)) :
    ∃ z : Localization.Away (elemV q n), embAwayV q n z = mobiusAwayVPoly q n P.1 := by
  rcases P with ⟨P, hP⟩
  rcases vPoly_dvd q n with ⟨Q, hQ⟩
  let bToV : ringB q n →+* Localization.Away (elemV q n) := algebraMap _ _
  have hvUnit : IsUnit (bToV (elemV q n)) := IsLocalization.Away.algebraMap_isUnit (elemV q n)
  let invV : Localization.Away (elemV q n) := ↑hvUnit.unit⁻¹
  have hsubV : IsUnit (algebraMap (Polynomial K) (Localization.Away (vPoly q n)) (vPoly q n)) :=
    IsLocalization.Away.algebraMap_isUnit (vPoly q n)
  have hlinUnit := isUnit_X_sub_ptD_awayVPoly q n
  let N := P.natDegree + 1
  let A : Polynomial K := -C (ptD q n) * X * Q
  let num : Polynomial K :=
    ∑ k ∈ Finset.range N, C (P.coeff k) * A ^ k * (vPoly q n) ^ (N - k)
  have hnumB : num ∈ ringB q n := fun i hi => by
    have hv0 : (vPoly q n).eval 0 = -(uPoly q n).eval (ptD q n) := by
      simp [vPoly, uPoly_eval_zero]
    have hvi : (vPoly q n).eval (ptC q n i) = (vPoly q n).eval 0 := vPoly_mem_ringB q n i hi
    have hvnz : (vPoly q n).eval 0 ≠ 0 := by
      rw [hv0]; exact neg_ne_zero.mpr (uPoly_eval_ptD_ne_zero q n)
    have hval : ∀ x : K, (vPoly q n).eval x ≠ 0 →
        num.eval x = ((vPoly q n).eval x) ^ N * P.eval (-ptD q n * x / (x - ptD q n)) := by
      intro x hxv
      have hxd : x - ptD q n ≠ 0 := fun h0 => hxv <| by
        have := congrArg (Polynomial.eval x) hQ; simpa [h0] using this
      have hAx : A.eval x = (-ptD q n * x / (x - ptD q n)) * (vPoly q n).eval x := by
        have hQx := congrArg (Polynomial.eval x) hQ
        simp only [eval_mul, eval_sub, eval_X, eval_C] at hQx
        simp only [A, eval_mul, eval_neg, eval_C, eval_X, hQx]
        field_simp
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
      simp only [num, eval_finsetSum, eval_mul, eval_C, eval_pow, hAx, mul_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ N := Nat.le_of_lt (Finset.mem_range.mp hk)
      have hpow : (vPoly q n).eval x ^ k * (vPoly q n).eval x ^ (N - k) =
          (vPoly q n).eval x ^ N := by rw [← pow_add, Nat.add_sub_of_le hle]
      calc P.coeff k * ((-ptD q n * x / (x - ptD q n)) ^ k * (vPoly q n).eval x ^ k) *
            (vPoly q n).eval x ^ (N - k)
          = P.coeff k * (-ptD q n * x / (x - ptD q n)) ^ k *
              ((vPoly q n).eval x ^ k * (vPoly q n).eval x ^ (N - k)) := by ring
        _ = (vPoly q n).eval x ^ N * (P.coeff k * (-ptD q n * x / (x - ptD q n)) ^ k) := by
            rw [hpow]; ring
    have hmob_i : -ptD q n * ptC q n i / (ptC q n i - ptD q n) = ptC q (n + 1) i := by
      have h1 : q i - ptA q n ≠ 0 := q_sub_ptA_ne_zero q (by omega)
      have h2 : ptA q (n + 1) - ptA q n ≠ 0 := sub_ne_zero.mpr (q.injective.ne (by omega))
      have h3 : q i - ptA q (n + 1) ≠ 0 := q_sub_ptA_ne_zero q (by omega)
      have h4 : ptC q n i - ptD q n ≠ 0 := sub_ne_zero.mpr (ptD_ne_ptC q hi).symm
      rw [div_eq_iff h4]
      simp only [ptC, ptD]; field_simp; ring
    have hmob_0 : -ptD q n * 0 / (0 - ptD q n) = 0 := by simp
    rw [hval (ptC q n i) (hvi ▸ hvnz), hval 0 hvnz, hvi, hmob_i, hmob_0,
      hP i (Nat.le_succ_of_le hi)]
  refine ⟨bToV ⟨num, hnumB⟩ * invV ^ N, ?_⟩
  have hembV : embAwayV q n invV = ↑hsubV.unit⁻¹ := by
    apply hsubV.mul_left_cancel
    rw [hsubV.mul_val_inv]
    have hev : algebraMap (Polynomial K) (Localization.Away (vPoly q n)) (vPoly q n) =
        embAwayV q n (bToV (elemV q n)) := (embAwayV_algebraMap q n (elemV q n)).symm
    change algebraMap (Polynomial K) _ (vPoly q n) * embAwayV q n invV = 1
    rw [hev, ← map_mul, hvUnit.mul_val_inv, map_one]
  have hAw : algebraMap (Polynomial K) (Localization.Away (vPoly q n)) A =
      (algebraMap (Polynomial K) _ (-C (ptD q n) * X) * ↑hlinUnit.unit⁻¹) *
        algebraMap (Polynomial K) _ (vPoly q n) := by
    have hQv : algebraMap (Polynomial K) (Localization.Away (vPoly q n)) (vPoly q n) =
        algebraMap _ _ (X - C (ptD q n)) * algebraMap _ _ Q := by
      rw [← map_mul]; exact congrArg (algebraMap (Polynomial K) _) hQ
    rw [hQv]
    let am : Polynomial K →+* Localization.Away (vPoly q n) := algebraMap _ _
    change am (-C (ptD q n) * X * Q) =
      am (-C (ptD q n) * X) * ↑hlinUnit.unit⁻¹ * (am (X - C (ptD q n)) * am Q)
    rw [map_mul]
    calc am (-C (ptD q n) * X) * am Q
        = am (-C (ptD q n) * X) * (↑hlinUnit.unit⁻¹ * am (X - C (ptD q n))) * am Q := by
          rw [hlinUnit.val_inv_mul, mul_one]
      _ = _ := by ring
  rw [map_mul, map_pow, embAwayV_algebraMap, hembV]
  change algebraMap (Polynomial K) _ num * (↑hsubV.unit⁻¹) ^ N = mobiusAwayVPoly q n P
  have hPsum : P = ∑ k ∈ Finset.range N, C (P.coeff k) * X ^ k :=
    P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self P.natDegree)
  conv_rhs => rw [hPsum]
  simp only [num, mobiusAwayVPoly, coe_eval₂RingHom, map_sum, map_mul, map_pow,
    eval₂_C, eval₂_X, RingHom.coe_comp, Function.comp_apply, Finset.sum_mul, hAw, mul_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ N := Nat.le_of_lt (Finset.mem_range.mp hk)
  have hpow : algebraMap (Polynomial K) (Localization.Away (vPoly q n)) (vPoly q n) ^ k *
      algebraMap (Polynomial K) _ (vPoly q n) ^ (N - k) =
      algebraMap (Polynomial K) _ (vPoly q n) ^ N := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hcancel : algebraMap (Polynomial K) (Localization.Away (vPoly q n)) (vPoly q n) ^ N *
      (↑hsubV.unit⁻¹ : Localization.Away (vPoly q n)) ^ N = 1 := by
    rw [← mul_pow, hsubV.mul_val_inv, one_pow]
  let w := algebraMap (Polynomial K) (Localization.Away (vPoly q n)) (-C (ptD q n)) *
    algebraMap (Polynomial K) (Localization.Away (vPoly q n)) X * ↑hlinUnit.unit⁻¹
  have hwpow : algebraMap (Polynomial K) (Localization.Away (vPoly q n)) (-C (ptD q n)) ^ k *
      algebraMap (Polynomial K) (Localization.Away (vPoly q n)) X ^ k *
      (↑hlinUnit.unit⁻¹) ^ k = w ^ k := by simp only [w, mul_pow]
  rw [hwpow]
  calc algebraMap (Polynomial K) _ (C (P.coeff k)) * (w ^ k * algebraMap _ _ (vPoly q n) ^ k) *
        algebraMap (Polynomial K) _ (vPoly q n) ^ (N - k) * (↑hsubV.unit⁻¹) ^ N
      = algebraMap (Polynomial K) _ (C (P.coeff k)) * w ^ k *
          ((algebraMap _ _ (vPoly q n) ^ k * algebraMap _ _ (vPoly q n) ^ (N - k)) *
            (↑hsubV.unit⁻¹) ^ N) := by ring
    _ = algebraMap (Polynomial K) _ (C (P.coeff k)) * w ^ k := by rw [hpow, hcancel, mul_one]

noncomputable def mapBSuccToAwayV (n : ℕ) :
    ringB q (n + 1) →+* Localization.Away (elemV q n) where
  toFun P := (exists_mapBSuccToAwayV q n P).choose
  map_one' := embAwayV_injective q n <| by
    rw [(exists_mapBSuccToAwayV q n 1).choose_spec, map_one]
    exact map_one (mobiusAwayVPoly q n)
  map_zero' := embAwayV_injective q n <| by
    rw [(exists_mapBSuccToAwayV q n 0).choose_spec, map_zero]
    exact map_zero (mobiusAwayVPoly q n)
  map_add' a b := embAwayV_injective q n <| by
    rw [(exists_mapBSuccToAwayV q n (a + b)).choose_spec, map_add,
      (exists_mapBSuccToAwayV q n a).choose_spec, (exists_mapBSuccToAwayV q n b).choose_spec]
    exact map_add (mobiusAwayVPoly q n) a.1 b.1
  map_mul' a b := embAwayV_injective q n <| by
    rw [(exists_mapBSuccToAwayV q n (a * b)).choose_spec, map_mul,
      (exists_mapBSuccToAwayV q n a).choose_spec, (exists_mapBSuccToAwayV q n b).choose_spec]
    exact map_mul (mobiusAwayVPoly q n) a.1 b.1

lemma embAwayV_mapBSuccToAwayV (n : ℕ) (P : ringB q (n + 1)) :
    embAwayV q n (mapBSuccToAwayV q n P) = mobiusAwayVPoly q n P.1 :=
  (exists_mapBSuccToAwayV q n P).choose_spec

lemma stepB_overlap (n : ℕ) :
    Spec.map (CommRingCat.ofHom (awayMapLeft (elemU q n) (elemV q n))) ≫
        (Spec.map (CommRingCat.ofHom (awayUEquivCSucc q n).symm.toRingHom) ≫ inrY q (n + 1)) =
      Spec.map (CommRingCat.ofHom (awayMapRight (elemU q n) (elemV q n))) ≫
        (Spec.map (CommRingCat.ofHom (mapBSuccToAwayV q n)) ≫ inlY q (n + 1)) := by
  let locUV := Localization.Away (elemU q n * elemV q n)
  let c1ToUV : RingC q (n + 1) →+* locUV :=
    (awayMapLeft (elemU q n) (elemV q n)).comp (awayUEquivCSucc q n).symm.toRingHom
  have hc1_sub : ∀ b : ringB q n, c1ToUV (mapBToCSucc q n b) = algebraMap (ringB q n) locUV b := by
    intro b
    simp only [c1ToUV, RingHom.coe_comp, Function.comp_apply]
    rw [← awayUToCSucc_algebraMap]
    change awayMapLeft _ _ ((awayUEquivCSucc q n).symm ((awayUEquivCSucc q n) _)) = _
    rw [RingEquiv.symm_apply_apply, awayMapLeft_algebraMap]
  have hta2_unit : IsUnit (c1ToUV (elemTSub q (n + 1) (n + 2))) := by
    rcases vPoly_dvd q n with ⟨Q, hQ⟩
    have hv_unit : IsUnit (c1ToUV (polyToCSucc q n (vPoly q n))) := by
      change IsUnit (c1ToUV (mapBToCSucc q n (elemV q n)))
      rw [hc1_sub, ← awayMapRight_algebraMap]
      exact (awayMapRight (elemU q n) (elemV q n)).isUnit_map
        (IsLocalization.Away.algebraMap_isUnit (elemV q n))
    have hlin_unit : IsUnit (c1ToUV (polyToCSucc q n (X - C (ptD q n)))) := by
      have : IsUnit (c1ToUV (polyToCSucc q n (X - C (ptD q n))) *
          c1ToUV (polyToCSucc q n Q)) := by
        rwa [← map_mul, ← map_mul, ← hQ]
      exact isUnit_of_mul_isUnit_left this
    have hdne : ptA q (n + 1) - ptA q n ≠ 0 := sub_ne_zero.mpr (q.injective.ne (by omega))
    have hrel : polyToCSucc q n (X - C (ptD q n)) =
        -(elemTSub q (n + 1) (n + 2)) * invTSub q n *
          algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptD q n)) := by
      have h1 : algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptA q (n + 1) - ptA q n)) *
          algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptD q n)) = 1 := by
        rw [← map_mul, ← C_mul, ptD, mul_inv_cancel₀ hdne, C_1, map_one]
      have h2 : elemTSub q (n + 1) (n + 2) =
          algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (ptA q n)) -
            algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptA q (n + 1) - ptA q n)) := by
        simp only [elemTSub, ptA, ← map_sub]; congr 1; simp [map_sub]
      have h3 : polyToCSucc q n (X - C (ptD q n)) =
          invTSub q n - algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptD q n)) := by
        simp [polyToCSucc]
      rw [h3, h2]
      calc invTSub q n - algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptD q n))
          = invTSub q n * (algebraMap _ _ (C (ptA q (n + 1) - ptA q n)) *
              algebraMap _ _ (C (ptD q n))) -
              (algebraMap _ _ (X - C (ptA q n)) * invTSub q n) *
                algebraMap _ _ (C (ptD q n)) := by
            rw [h1, mul_invTSub q n, mul_one, one_mul]
        _ = _ := by ring
    rw [hrel, map_mul, map_mul, map_neg] at hlin_unit
    have hnn := (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hlin_unit)).neg
    rwa [neg_neg] at hnn
  let pToUV : Polynomial K →+* locUV := c1ToUV.comp (algebraMap (Polynomial K) (RingC q (n + 1)))
  have hp2_unit : IsUnit (pToUV (pPoly q (n + 2))) := by
    rw [pPoly_succ, map_mul]
    exact IsUnit.mul
      (c1ToUV.isUnit_map (IsLocalization.Away.algebraMap_isUnit (pPoly q (n + 1)))) hta2_unit
  let c2ToUV : RingC q (n + 2) →+* locUV := liftAway (pPoly q (n + 2)) pToUV hp2_unit
  have hleft : c2ToUV.comp (mapCSucc q (n + 1)) = c1ToUV := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (pPoly q (n + 1)))
    exact RingHom.ext fun P => by simp [c2ToUV, pToUV]
  have hright : c2ToUV.comp (mapBToCSucc q (n + 1)) =
      (awayMapRight (elemU q n) (elemV q n)).comp (mapBSuccToAwayV q n) := by
    have hu_unit : IsUnit (algebraMap (ringB q n) locUV (elemU q n)) := by
      rw [← awayMapLeft_algebraMap]
      exact (awayMapLeft (elemU q n) (elemV q n)).isUnit_map
        (IsLocalization.Away.algebraMap_isUnit (elemU q n))
    let polyToUV : Polynomial K →+* locUV := c1ToUV.comp (polyToCSucc q n)
    have hpolyUV_sub : ∀ b : ringB q n, polyToUV b.1 = algebraMap (ringB q n) locUV b :=
      fun b => hc1_sub b
    have hvP_unit : IsUnit (polyToUV (vPoly q n)) := by
      rw [show vPoly q n = (elemV q n).1 from rfl, hpolyUV_sub, ← awayMapRight_algebraMap]
      exact (awayMapRight (elemU q n) (elemV q n)).isUnit_map
        (IsLocalization.Away.algebraMap_isUnit (elemV q n))
    let vpToUV : Localization.Away (vPoly q n) →+* locUV :=
      liftAway (vPoly q n) polyToUV hvP_unit
    have hvp_emb : vpToUV.comp (embAwayV q n) = awayMapRight (elemU q n) (elemV q n) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (elemV q n))
      refine RingHom.ext fun b => ?_
      simp only [RingHom.coe_comp, Function.comp_apply, embAwayV_algebraMap, vpToUV,
        liftAway_algebraMap, hpolyUV_sub]
      exact (awayMapRight_algebraMap (elemU q n) (elemV q n) b).symm
    ext P
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [← DFunLike.congr_fun hvp_emb (mapBSuccToAwayV q n P)]
    simp only [RingHom.coe_comp, Function.comp_apply, embAwayV_mapBSuccToAwayV]
    change (c2ToUV.comp (polyToCSucc q (n + 1))) P.1 = (vpToUV.comp (mobiusAwayVPoly q n)) P.1
    suffices h : c2ToUV.comp (polyToCSucc q (n + 1)) = vpToUV.comp (mobiusAwayVPoly q n) from
      DFunLike.congr_fun h P.1
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, polyToCSucc, mobiusAwayVPoly,
        coe_eval₂RingHom, eval₂_C, c2ToUV, vpToUV, liftAway_algebraMap, pToUV, polyToUV]
    · simp only [RingHom.coe_comp, Function.comp_apply, polyToCSucc, mobiusAwayVPoly,
        coe_eval₂RingHom, eval₂_X]
      rw [map_mul, show vpToUV (algebraMap (Polynomial K) _ (-C (ptD q n) * X)) =
        polyToUV (-C (ptD q n) * X) from liftAway_algebraMap _ _ _ _]
      apply hta2_unit.mul_left_cancel
      have hlhs : c1ToUV (elemTSub q (n + 1) (n + 2)) * c2ToUV (invTSub q (n + 1)) = 1 := by
        have : c1ToUV (elemTSub q (n + 1) (n + 2)) =
            c2ToUV (algebraMap (Polynomial K) (RingC q (n + 2)) (X - C (ptA q (n + 1)))) := by
          simp [c2ToUV, pToUV, elemTSub, ptA]
        rw [this, ← map_mul, mul_invTSub, map_one]
      rw [hlhs]
      have hlin_eq : polyToUV (X - C (ptD q n)) *
          vpToUV ↑(isUnit_X_sub_ptD_awayVPoly q n).unit⁻¹ = 1 := by
        have : polyToUV (X - C (ptD q n)) =
            vpToUV (algebraMap (Polynomial K) (Localization.Away (vPoly q n)) (X - C (ptD q n))) :=
          (liftAway_algebraMap _ _ _ _).symm
        rw [this, ← map_mul, (isUnit_X_sub_ptD_awayVPoly q n).mul_val_inv, map_one]
      have hdne : ptA q (n + 1) - ptA q n ≠ 0 := sub_ne_zero.mpr (q.injective.ne (by omega))
      have hprod : c1ToUV (elemTSub q (n + 1) (n + 2)) * polyToUV (-C (ptD q n) * X) =
          polyToUV (X - C (ptD q n)) := by
        simp only [polyToUV, RingHom.coe_comp, Function.comp_apply, ← map_mul]
        congr 1
        have h1 : algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptA q (n + 1) - ptA q n)) *
            algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptD q n)) = 1 := by
          rw [← map_mul, ← C_mul, ptD, mul_inv_cancel₀ hdne, C_1, map_one]
        have h2 : elemTSub q (n + 1) (n + 2) =
            algebraMap (Polynomial K) (RingC q (n + 1)) (X - C (ptA q n)) -
              algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptA q (n + 1) - ptA q n)) := by
          simp only [elemTSub, ptA, ← map_sub]; congr 1; simp [map_sub]
        have h3 : polyToCSucc q n (-C (ptD q n) * X) =
            -algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptD q n)) * invTSub q n := by
          simp [polyToCSucc]
        have h4 : polyToCSucc q n (X - C (ptD q n)) =
            invTSub q n - algebraMap (Polynomial K) (RingC q (n + 1)) (C (ptD q n)) := by
          simp [polyToCSucc]
        rw [h2, h3, h4]
        calc (algebraMap _ _ (X - C (ptA q n)) - algebraMap _ _ (C (ptA q (n + 1) - ptA q n))) *
              (-algebraMap _ _ (C (ptD q n)) * invTSub q n)
            = -(algebraMap _ _ (X - C (ptA q n)) * invTSub q n) *
                algebraMap _ _ (C (ptD q n)) +
              (algebraMap _ _ (C (ptA q (n + 1) - ptA q n)) * algebraMap _ _ (C (ptD q n))) *
                invTSub q n := by ring
          _ = invTSub q n - algebraMap _ _ (C (ptD q n)) := by
              rw [mul_invTSub, h1, one_mul]; ring
      rw [← mul_assoc, hprod, hlin_eq]
  have hpush : openJ2 q (n + 1) ≫ inrY q (n + 1) = openJ1 q (n + 1) ≫ inlY q (n + 1) :=
    (pushout.condition (f := openJ1 q (n + 1)) (g := openJ2 q (n + 1))).symm
  calc Spec.map (CommRingCat.ofHom (awayMapLeft (elemU q n) (elemV q n))) ≫
        (Spec.map (CommRingCat.ofHom (awayUEquivCSucc q n).symm.toRingHom) ≫ inrY q (n + 1))
      = Spec.map (CommRingCat.ofHom c1ToUV) ≫ inrY q (n + 1) := by
        simp only [c1ToUV, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    _ = Spec.map (CommRingCat.ofHom c2ToUV) ≫ (openJ2 q (n + 1) ≫ inrY q (n + 1)) := by
        simp only [openJ2, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hleft]
    _ = Spec.map (CommRingCat.ofHom c2ToUV) ≫ (openJ1 q (n + 1) ≫ inlY q (n + 1)) := by
        rw [hpush]
    _ = Spec.map (CommRingCat.ofHom (awayMapRight (elemU q n) (elemV q n))) ≫
        (Spec.map (CommRingCat.ofHom (mapBSuccToAwayV q n)) ≫ inlY q (n + 1)) := by
        simp only [openJ1, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hright]

noncomputable def stepB (n : ℕ) : Spec (.of (ringB q n)) ⟶ schemeY q (n + 1) :=
  glueTwoAway (elemU q n) (elemV q n) (span_elemU_elemV q n)
    (Spec.map (CommRingCat.ofHom (awayUEquivCSucc q n).symm.toRingHom) ≫ inrY q (n + 1))
    (Spec.map (CommRingCat.ofHom (mapBSuccToAwayV q n)) ≫ inlY q (n + 1))
    (stepB_overlap q n)

lemma span_elemTSub (n : ℕ) :
    Ideal.span ({elemTSub q n (n + 1), elemTSub q n (n + 2)} : Set (RingC q n)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hne : q (n + 2) - q (n + 1) ≠ 0 := sub_ne_zero.mpr (q.injective.ne (by omega))
  let cinv : RingC q n := algebraMap (Polynomial K) (RingC q n) (C (q (n + 2) - q (n + 1))⁻¹)
  have h1 : cinv * (elemTSub q n (n + 1) - elemTSub q n (n + 2)) = 1 := by
    simp only [cinv, elemTSub, ← map_sub, ← map_mul]
    rw [show X - C (q (n + 1)) - (X - C (q (n + 2))) = C (q (n + 2) - q (n + 1)) by
      simp [map_sub], ← C_mul, inv_mul_cancel₀ hne, C_1, map_one]
  rw [← h1]
  exact Ideal.mul_mem_left _ cinv (Ideal.sub_mem _
    (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))

noncomputable def mapBSuccToAwayT2 (n : ℕ) :
    ringB q (n + 1) →+* Localization.Away (elemTSub q n (n + 2)) :=
  (Polynomial.eval₂RingHom
    ((algebraMap (RingC q n) (Localization.Away (elemTSub q n (n + 2)))).comp
      ((algebraMap (Polynomial K) (RingC q n)).comp C))
    (IsLocalization.Away.invSelf (elemTSub q n (n + 2)))).comp
    (ringB q (n + 1)).subtype

lemma stepC_overlap (n : ℕ) :
    Spec.map (CommRingCat.ofHom (awayMapLeft (elemTSub q n (n + 1)) (elemTSub q n (n + 2)))) ≫
        (Spec.map (CommRingCat.ofHom (ringCSuccEquiv q n).symm.toRingHom) ≫ inrY q (n + 1)) =
      Spec.map (CommRingCat.ofHom (awayMapRight (elemTSub q n (n + 1)) (elemTSub q n (n + 2)))) ≫
        (Spec.map (CommRingCat.ofHom (mapBSuccToAwayT2 q n)) ≫ inlY q (n + 1)) := by
  let f1 := elemTSub q n (n + 1)
  let f2 := elemTSub q n (n + 2)
  let loc12 := Localization.Away (f1 * f2)
  let base : Polynomial K →+* loc12 :=
    (algebraMap (RingC q n) loc12).comp (algebraMap (Polynomial K) (RingC q n))
  have hf1 : IsUnit (algebraMap (RingC q n) loc12 f1) := by
    rw [← awayMapLeft_algebraMap]
    exact (awayMapLeft f1 f2).isUnit_map (IsLocalization.Away.algebraMap_isUnit f1)
  have hf2 : IsUnit (algebraMap (RingC q n) loc12 f2) := by
    rw [← awayMapRight_algebraMap]
    exact (awayMapRight f1 f2).isUnit_map (IsLocalization.Away.algebraMap_isUnit f2)
  have hp2 : IsUnit (base (pPoly q (n + 2))) := by
    rw [pPoly_succ, pPoly_succ, map_mul, map_mul]
    exact IsUnit.mul (IsUnit.mul
      ((algebraMap (RingC q n) loc12).isUnit_map (IsLocalization.Away.algebraMap_isUnit (pPoly q n)))
      hf1) hf2
  let c2To12 : RingC q (n + 2) →+* loc12 := liftAway (pPoly q (n + 2)) base hp2
  have hleft : c2To12.comp (mapCSucc q (n + 1)) =
      (awayMapLeft f1 f2).comp (ringCSuccEquiv q n).symm.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (pPoly q (n + 1)))
    refine RingHom.ext fun P => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, mapCSucc_algebraMap, c2To12,
      liftAway_algebraMap]
    have hsym : (ringCSuccEquiv q n).symm (algebraMap (Polynomial K) (RingC q (n + 1)) P) =
        algebraMap (RingC q n) _ (algebraMap (Polynomial K) (RingC q n) P) :=
      (ringCSuccEquiv q n).injective <| by
        rw [RingEquiv.apply_symm_apply]
        exact (mapCSucc_algebraMap q n P).symm.trans (ringCSuccToFun_algebraMap q n _).symm
    change base P = awayMapLeft f1 f2 ((ringCSuccEquiv q n).symm (algebraMap _ _ P))
    rw [hsym, awayMapLeft_algebraMap]; rfl
  have hright : c2To12.comp (mapBToCSucc q (n + 1)) =
      (awayMapRight f1 f2).comp (mapBSuccToAwayT2 q n) := by
    ext P
    let gHom : Polynomial K →+* Localization.Away f2 :=
      Polynomial.eval₂RingHom
        ((algebraMap (RingC q n) (Localization.Away f2)).comp
          ((algebraMap (Polynomial K) (RingC q n)).comp C))
        (IsLocalization.Away.invSelf f2)
    suffices h : c2To12.comp (polyToCSucc q (n + 1)) = (awayMapRight f1 f2).comp gHom from
      DFunLike.congr_fun h P.1
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, polyToCSucc, gHom, coe_eval₂RingHom,
        eval₂_C, c2To12, liftAway_algebraMap, base]
      exact (awayMapRight_algebraMap f1 f2 _).symm
    · simp only [RingHom.coe_comp, Function.comp_apply, polyToCSucc, gHom, coe_eval₂RingHom, eval₂_X]
      apply hf2.mul_left_cancel
      have h1 : algebraMap (RingC q n) loc12 f2 * c2To12 (invTSub q (n + 1)) = 1 := by
        have : algebraMap (RingC q n) loc12 f2 =
            c2To12 (algebraMap (Polynomial K) (RingC q (n + 2)) (X - C (ptA q (n + 1)))) :=
          (liftAway_algebraMap (pPoly q (n + 2)) base hp2 (X - C (ptA q (n + 1)))).symm
        rw [this, ← map_mul, mul_invTSub, map_one]
      have h2 : algebraMap (RingC q n) loc12 f2 *
          awayMapRight f1 f2 (IsLocalization.Away.invSelf f2) = 1 := by
        rw [← awayMapRight_algebraMap, ← map_mul,
          IsLocalization.Away.mul_invSelf f2, map_one]
      rw [h1, h2]
  have hpush : openJ2 q (n + 1) ≫ inrY q (n + 1) = openJ1 q (n + 1) ≫ inlY q (n + 1) :=
    (pushout.condition (f := openJ1 q (n + 1)) (g := openJ2 q (n + 1))).symm
  calc Spec.map (CommRingCat.ofHom (awayMapLeft f1 f2)) ≫
        (Spec.map (CommRingCat.ofHom (ringCSuccEquiv q n).symm.toRingHom) ≫ inrY q (n + 1))
      = Spec.map (CommRingCat.ofHom c2To12) ≫ (openJ2 q (n + 1) ≫ inrY q (n + 1)) := by
        simp only [openJ2, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hleft]
    _ = Spec.map (CommRingCat.ofHom c2To12) ≫ (openJ1 q (n + 1) ≫ inlY q (n + 1)) := by
        rw [hpush]
    _ = Spec.map (CommRingCat.ofHom (awayMapRight f1 f2)) ≫
        (Spec.map (CommRingCat.ofHom (mapBSuccToAwayT2 q n)) ≫ inlY q (n + 1)) := by
        simp only [openJ1, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hright]

noncomputable def stepC (n : ℕ) : Spec (.of (RingC q n)) ⟶ schemeY q (n + 1) :=
  glueTwoAway (elemTSub q n (n + 1)) (elemTSub q n (n + 2)) (span_elemTSub q n)
    (Spec.map (CommRingCat.ofHom (ringCSuccEquiv q n).symm.toRingHom) ≫ inrY q (n + 1))
    (Spec.map (CommRingCat.ofHom (mapBSuccToAwayT2 q n)) ≫ inlY q (n + 1))
    (stepC_overlap q n)

lemma openJ1_stepB (n : ℕ) : openJ1 q n ≫ stepB q n = inrY q (n + 1) := by
  rw [openJ1_eq, Category.assoc, stepB, specAwayMap_left_glueTwoAway, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : (awayUEquivCSucc q n).toRingHom.comp (awayUEquivCSucc q n).symm.toRingHom =
      RingHom.id _ := RingHom.ext fun x => (awayUEquivCSucc q n).apply_symm_apply x
  rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

lemma openJ2_stepC (n : ℕ) : openJ2 q n ≫ stepC q n = inrY q (n + 1) := by
  rw [openJ2_eq, Category.assoc, stepC, specAwayMap_left_glueTwoAway, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : (ringCSuccEquiv q n).toRingHom.comp (ringCSuccEquiv q n).symm.toRingHom =
      RingHom.id _ := RingHom.ext fun x => (ringCSuccEquiv q n).apply_symm_apply x
  rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

noncomputable def stepY (n : ℕ) : schemeY q n ⟶ schemeY q (n + 1) :=
  pushout.desc (stepB q n) (stepC q n) (by rw [openJ1_stepB, openJ2_stepC])

@[simp]
lemma inlY_stepY (n : ℕ) : inlY q n ≫ stepY q n = stepB q n :=
  pushout.inl_desc _ _ _

@[simp]
lemma inrY_stepY (n : ℕ) : inrY q n ≫ stepY q n = stepC q n :=
  pushout.inr_desc _ _ _

/-! ### Step 3c: The two charts of `π_n : ℙ¹_K ⟶ Y_n` and basepoint identifications -/

noncomputable def evalB (n : ℕ) (x : K) : ringB q n →+* K :=
  (Polynomial.evalRingHom x).comp (ringB q n).subtype

noncomputable def baseptY (n : ℕ) : Spec (.of K) ⟶ schemeY q n :=
  Spec.map (CommRingCat.ofHom (evalB q n 0)) ≫ inlY q n

lemma baseptY_stepY (n : ℕ) : baseptY q n ≫ stepY q n = baseptY q (n + 1) := by
  rw [baseptY, Category.assoc, inlY_stepY]
  have hv0 : evalB q n 0 (elemV q n) ≠ 0 := by
    change (vPoly q n).eval 0 ≠ 0
    simp [vPoly, uPoly_eval_zero, uPoly_eval_ptD_ne_zero q n]
  rw [spec_eval_comp_of_away (evalB q n 0) (elemV q n) hv0, stepB,
    specAwayMap_right_glueTwoAway, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [baseptY]; congr 3
  let evV : Localization.Away (vPoly q n) →+* K :=
    liftAway (vPoly q n) (Polynomial.evalRingHom 0) (IsUnit.mk0 _ hv0)
  have hev : liftAway (elemV q n) (evalB q n 0) (IsUnit.mk0 _ hv0) =
      evV.comp (embAwayV q n) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (elemV q n))
    ext b; simp [evV, evalB]
  ext P
  change liftAway (elemV q n) (evalB q n 0) (IsUnit.mk0 _ hv0) (mapBSuccToAwayV q n P) =
    evalB q (n + 1) 0 P
  rw [hev, RingHom.comp_apply, embAwayV_mapBSuccToAwayV]
  suffices h : evV.comp (mobiusAwayVPoly q n) = Polynomial.evalRingHom 0 from
    DFunLike.congr_fun h P.1
  exact Polynomial.ringHom_ext (fun r => by simp [evV, mobiusAwayVPoly])
    (by simp [evV, mobiusAwayVPoly])

lemma span_pPoly_X_sub (n : ℕ) :
    Ideal.span ({pPoly q n, X - C (ptA q n)} : Set (Polynomial K)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  let c : K := (pPoly q n).eval (ptA q n)
  have hc : c ≠ 0 := pPoly_eval_ne_zero q (Nat.lt_succ_self n)
  have hdvd : X - C (ptA q n) ∣ pPoly q n - C c := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  rcases hdvd with ⟨Q, hQ⟩
  have h1 : C c⁻¹ * (pPoly q n - (X - C (ptA q n)) * Q) = 1 := by
    rw [← hQ, sub_sub_cancel, ← C_mul, inv_mul_cancel₀ hc, C_1]
  rw [← h1]
  exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _
    (Ideal.subset_span (by simp))
    (Ideal.mul_mem_right Q _ (Ideal.subset_span (by simp))))

noncomputable def mapBToAwayLin (n : ℕ) :
    ringB q n →+* Localization.Away (X - C (ptA q n)) :=
  (Polynomial.eval₂RingHom
    ((algebraMap (Polynomial K) (Localization.Away (X - C (ptA q n)))).comp C)
    (IsLocalization.Away.invSelf (X - C (ptA q n)))).comp (ringB q n).subtype

lemma piPlus_overlap (n : ℕ) :
    Spec.map (CommRingCat.ofHom (awayMapLeft (pPoly q n) (X - C (ptA q n)))) ≫ inrY q n =
      Spec.map (CommRingCat.ofHom (awayMapRight (pPoly q n) (X - C (ptA q n)))) ≫
        (Spec.map (CommRingCat.ofHom (mapBToAwayLin q n)) ≫ inlY q n) := by
  let f1 := pPoly q n
  let f2 : Polynomial K := X - C (ptA q n)
  let loc := Localization.Away (f1 * f2)
  have hp1 : IsUnit (algebraMap (Polynomial K) loc (pPoly q (n + 1))) := by
    rw [pPoly_succ]; exact IsLocalization.Away.algebraMap_isUnit (S := loc) (f1 * f2)
  let c1ToLoc : RingC q (n + 1) →+* loc :=
    liftAway (pPoly q (n + 1)) (algebraMap (Polynomial K) loc) hp1
  have hleft : c1ToLoc.comp (mapCSucc q n) = awayMapLeft f1 f2 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f1)
    refine RingHom.ext fun P => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, mapCSucc_algebraMap, c1ToLoc,
      liftAway_algebraMap]
    exact (awayMapLeft_algebraMap f1 f2 P).symm
  have hright : c1ToLoc.comp (mapBToCSucc q n) =
      (awayMapRight f1 f2).comp (mapBToAwayLin q n) := by
    ext P
    let gHom : Polynomial K →+* Localization.Away f2 :=
      Polynomial.eval₂RingHom ((algebraMap (Polynomial K) (Localization.Away f2)).comp C)
        (IsLocalization.Away.invSelf f2)
    suffices h : c1ToLoc.comp (polyToCSucc q n) = (awayMapRight f1 f2).comp gHom from
      DFunLike.congr_fun h P.1
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, polyToCSucc, gHom, coe_eval₂RingHom,
        eval₂_C, c1ToLoc, liftAway_algebraMap]
      exact (awayMapRight_algebraMap f1 f2 _).symm
    · simp only [RingHom.coe_comp, Function.comp_apply, polyToCSucc, gHom, coe_eval₂RingHom, eval₂_X]
      have hf2 : IsUnit (algebraMap (Polynomial K) loc f2) := by
        rw [← awayMapRight_algebraMap]
        exact (awayMapRight f1 f2).isUnit_map (IsLocalization.Away.algebraMap_isUnit f2)
      apply hf2.mul_left_cancel
      have h1 : algebraMap (Polynomial K) loc f2 * c1ToLoc (invTSub q n) = 1 := by
        have : algebraMap (Polynomial K) loc f2 =
            c1ToLoc (algebraMap (Polynomial K) (RingC q (n + 1)) f2) := by simp [c1ToLoc]
        rw [this, ← map_mul, mul_invTSub, map_one]
      have h2 : algebraMap (Polynomial K) loc f2 *
          awayMapRight f1 f2 (IsLocalization.Away.invSelf f2) = 1 := by
        rw [← awayMapRight_algebraMap, ← map_mul,
          IsLocalization.Away.mul_invSelf f2, map_one]
      rw [h1, h2]
  have hpush : openJ2 q n ≫ inrY q n = openJ1 q n ≫ inlY q n :=
    (pushout.condition (f := openJ1 q n) (g := openJ2 q n)).symm
  calc Spec.map (CommRingCat.ofHom (awayMapLeft f1 f2)) ≫ inrY q n
      = Spec.map (CommRingCat.ofHom c1ToLoc) ≫ (openJ2 q n ≫ inrY q n) := by
        simp only [openJ2, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hleft]
    _ = Spec.map (CommRingCat.ofHom c1ToLoc) ≫ (openJ1 q n ≫ inlY q n) := by rw [hpush]
    _ = Spec.map (CommRingCat.ofHom (awayMapRight f1 f2)) ≫
        (Spec.map (CommRingCat.ofHom (mapBToAwayLin q n)) ≫ inlY q n) := by
        simp only [openJ1, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hright]

noncomputable def piPlus (n : ℕ) : Spec (.of (Polynomial K)) ⟶ schemeY q n :=
  glueTwoAway (pPoly q n) (X - C (ptA q n)) (span_pPoly_X_sub q n)
    (inrY q n)
    (Spec.map (CommRingCat.ofHom (mapBToAwayLin q n)) ≫ inlY q n)
    (piPlus_overlap q n)

lemma piPlus_stepY (n : ℕ) : piPlus q n ≫ stepY q n = piPlus q (n + 1) := by
  apply glueTwoAway_ext (pPoly q (n + 1)) (X - C (ptA q (n + 1))) (span_pPoly_X_sub q (n + 1))
  · conv_rhs => rw [piPlus, specAwayMap_left_glueTwoAway]
    have hfac : specAwayMap (Polynomial K) (pPoly q (n + 1)) =
        openJ2 q n ≫ specAwayMap (Polynomial K) (pPoly q n) := by
      simp only [openJ2, specAwayMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; exact RingHom.ext fun P => (mapCSucc_algebraMap q n P).symm
    calc specAwayMap (Polynomial K) (pPoly q (n + 1)) ≫ (piPlus q n ≫ stepY q n)
        = openJ2 q n ≫ ((specAwayMap (Polynomial K) (pPoly q n) ≫ piPlus q n) ≫ stepY q n) := by
          rw [hfac, Category.assoc, Category.assoc]
      _ = openJ2 q n ≫ (inrY q n ≫ stepY q n) := by rw [piPlus, specAwayMap_left_glueTwoAway]
      _ = inrY q (n + 1) := by rw [inrY_stepY, openJ2_stepC]
  · conv_rhs => rw [piPlus, specAwayMap_right_glueTwoAway]
    let loc2 := Localization.Away (X - C (ptA q (n + 1)))
    let f1 : loc2 := algebraMap (Polynomial K) loc2 (pPoly q n)
    let f2 : loc2 := algebraMap (Polynomial K) loc2 (X - C (ptA q n))
    have hspan : Ideal.span ({f1, f2} : Set loc2) = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have htop := Ideal.eq_top_iff_one _ |>.mp (span_pPoly_X_sub q n)
      rw [Ideal.mem_span_pair] at htop
      rcases htop with ⟨r1, r2, hr⟩
      rw [Ideal.mem_span_pair]
      refine ⟨algebraMap _ loc2 r1, algebraMap _ loc2 r2, ?_⟩
      have := congrArg (algebraMap (Polynomial K) loc2) hr
      simpa only [f1, f2, map_add, map_mul, map_one] using this
    apply glueTwoAway_ext f1 f2 hspan
    · let pToL : Polynomial K →+* Localization.Away f1 :=
        (algebraMap loc2 (Localization.Away f1)).comp (algebraMap (Polynomial K) loc2)
      have hpn : IsUnit (pToL (pPoly q n)) := IsLocalization.Away.algebraMap_isUnit f1
      let cnToL : RingC q n →+* Localization.Away f1 := liftAway (pPoly q n) pToL hpn
      have ht2 : IsUnit (cnToL (elemTSub q n (n + 2))) := by
        change IsUnit (cnToL (algebraMap _ _ (X - C (ptA q (n + 1)))))
        rw [liftAway_algebraMap]
        exact (algebraMap loc2 (Localization.Away f1)).isUnit_map
          (IsLocalization.Away.algebraMap_isUnit (X - C (ptA q (n + 1))))
      let t2ToL : Localization.Away (elemTSub q n (n + 2)) →+* Localization.Away f1 :=
        liftAway (elemTSub q n (n + 2)) cnToL ht2
      have h1 : specAwayMap loc2 f1 ≫ specAwayMap (Polynomial K) (X - C (ptA q (n + 1))) =
          Spec.map (CommRingCat.ofHom t2ToL) ≫
            specAwayMap (RingC q n) (elemTSub q n (n + 2)) ≫
              specAwayMap (Polynomial K) (pPoly q n) := by
        simp only [specAwayMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; refine RingHom.ext fun P => ?_
        simp only [RingHom.coe_comp, Function.comp_apply, t2ToL, cnToL, liftAway_algebraMap, pToL]
        rfl
      rw [← Category.assoc, h1, Category.assoc, Category.assoc,
        ← Category.assoc (specAwayMap (Polynomial K) _), piPlus, specAwayMap_left_glueTwoAway,
        inrY_stepY, stepC, specAwayMap_right_glueTwoAway]
      simp only [specAwayMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3; ext P
      let e1 : Polynomial K →+* Localization.Away (elemTSub q n (n + 2)) :=
        eval₂RingHom
          ((algebraMap (RingC q n) (Localization.Away (elemTSub q n (n + 2)))).comp
            ((algebraMap (Polynomial K) (RingC q n)).comp C))
          (IsLocalization.Away.invSelf (elemTSub q n (n + 2)))
      let e2 : Polynomial K →+* loc2 :=
        eval₂RingHom ((algebraMap (Polynomial K) loc2).comp C)
          (IsLocalization.Away.invSelf (X - C (ptA q (n + 1))))
      suffices h : t2ToL.comp e1 = (algebraMap loc2 (Localization.Away f1)).comp e2 from
        DFunLike.congr_fun h P.1
      apply Polynomial.ringHom_ext
      · intro r
        simp only [RingHom.coe_comp, Function.comp_apply, e1, e2, coe_eval₂RingHom, eval₂_C,
          t2ToL, cnToL, liftAway_algebraMap, pToL]
      · simp only [RingHom.coe_comp, Function.comp_apply, e1, e2, coe_eval₂RingHom, eval₂_X]
        apply ht2.mul_left_cancel
        have ha : cnToL (elemTSub q n (n + 2)) *
            t2ToL (IsLocalization.Away.invSelf (elemTSub q n (n + 2))) = 1 := by
          have : cnToL (elemTSub q n (n + 2)) =
              t2ToL (algebraMap _ _ (elemTSub q n (n + 2))) := (liftAway_algebraMap _ _ _ _).symm
          rw [this, ← map_mul, IsLocalization.Away.mul_invSelf (elemTSub q n (n + 2)), map_one]
        have hb : cnToL (elemTSub q n (n + 2)) *
            (algebraMap loc2 (Localization.Away f1))
              (IsLocalization.Away.invSelf (X - C (ptA q (n + 1)))) = 1 := by
          change cnToL (algebraMap _ _ (X - C (ptA q (n + 1)))) * _ = 1
          rw [liftAway_algebraMap]
          change (algebraMap loc2 (Localization.Away f1))
            (algebraMap (Polynomial K) loc2 (X - C (ptA q (n + 1)))) * _ = 1
          rw [← map_mul, IsLocalization.Away.mul_invSelf (X - C (ptA q (n + 1))), map_one]
        rw [ha, hb]
    · let pToL : Polynomial K →+* Localization.Away f2 :=
        (algebraMap loc2 (Localization.Away f2)).comp (algebraMap (Polynomial K) loc2)
      have hl1 : IsUnit (pToL (X - C (ptA q n))) := IsLocalization.Away.algebraMap_isUnit f2
      have hl2 : IsUnit (pToL (X - C (ptA q (n + 1)))) :=
        (algebraMap loc2 (Localization.Away f2)).isUnit_map
          (IsLocalization.Away.algebraMap_isUnit (X - C (ptA q (n + 1))))
      let l1ToL : Localization.Away (X - C (ptA q n)) →+* Localization.Away f2 :=
        liftAway (X - C (ptA q n)) pToL hl1
      let wToL : Polynomial K →+* Localization.Away f2 :=
        Polynomial.eval₂RingHom (pToL.comp C) (↑hl1.unit⁻¹)
      have hw_lin : wToL (X - C (ptD q n)) =
          -pToL (X - C (ptA q (n + 1))) * ↑hl1.unit⁻¹ * pToL (C (ptD q n)) := by
        have hdne : ptA q (n + 1) - ptA q n ≠ 0 := sub_ne_zero.mpr (q.injective.ne (by omega))
        have h1 : pToL (C (ptA q (n + 1) - ptA q n)) * pToL (C (ptD q n)) = 1 := by
          rw [← map_mul, ← C_mul, ptD, mul_inv_cancel₀ hdne, C_1, map_one]
        have h2 : pToL (X - C (ptA q (n + 1))) =
            pToL (X - C (ptA q n)) - pToL (C (ptA q (n + 1) - ptA q n)) := by
          rw [← map_sub]; congr 1; simp [map_sub]
        have h3 : wToL (X - C (ptD q n)) = ↑hl1.unit⁻¹ - pToL (C (ptD q n)) := by simp [wToL]
        rw [h3, h2]
        calc (↑hl1.unit⁻¹ : Localization.Away f2) - pToL (C (ptD q n))
            = ↑hl1.unit⁻¹ * (pToL (C (ptA q (n + 1) - ptA q n)) * pToL (C (ptD q n))) -
                (pToL (X - C (ptA q n)) * ↑hl1.unit⁻¹) * pToL (C (ptD q n)) := by
              rw [h1, hl1.mul_val_inv, mul_one, one_mul]
          _ = _ := by ring
      let g1 : Localization.Away f2 := algebraMap loc2 (Localization.Away f2) f1
      let g2 : Localization.Away f2 := wToL (vPoly q n)
      have hg_span : Ideal.span ({g1, g2} : Set (Localization.Away f2)) = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        let c : K := (uPoly q n).eval (ptD q n)
        have hc : c ≠ 0 := uPoly_eval_ptD_ne_zero q n
        have hu_g1 : g1 ∣ wToL (uPoly q n) := by
          rw [uPoly, map_mul, map_prod]
          have hg1p : g1 = ∏ i ∈ Finset.range (n + 1), pToL (X - C (q i)) := by
            change pToL (∏ i ∈ Finset.range (n + 1), (X - C (q i))) = _
            rw [map_prod]
          have hprod : ∏ i ∈ Finset.range (n + 1), wToL (X - C (ptC q n i)) =
              g1 * ∏ i ∈ Finset.range (n + 1),
                (-(↑hl1.unit⁻¹ : Localization.Away f2) * pToL (C (ptC q n i))) := by
            rw [hg1p, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hne : q i - ptA q n ≠ 0 := q_sub_ptA_ne_zero q (by omega)
            have h1 : pToL (C (q i - ptA q n)) * pToL (C (ptC q n i)) = 1 := by
              rw [← map_mul, ← C_mul, ptC, mul_inv_cancel₀ hne, C_1, map_one]
            have h2 : pToL (X - C (q i)) =
                pToL (X - C (ptA q n)) - pToL (C (q i - ptA q n)) := by
              rw [← map_sub]; congr 1; simp [map_sub]
            have h3 : wToL (X - C (ptC q n i)) = ↑hl1.unit⁻¹ - pToL (C (ptC q n i)) := by
              simp [wToL]
            rw [h3, h2]
            calc (↑hl1.unit⁻¹ : Localization.Away f2) - pToL (C (ptC q n i))
                = ↑hl1.unit⁻¹ * (pToL (C (q i - ptA q n)) * pToL (C (ptC q n i))) -
                    (pToL (X - C (ptA q n)) * ↑hl1.unit⁻¹) * pToL (C (ptC q n i)) := by
                  rw [h1, hl1.mul_val_inv, mul_one, one_mul]
              _ = _ := by ring
          rw [hprod]
          exact ⟨wToL X * ∏ i ∈ Finset.range (n + 1), (-↑hl1.unit⁻¹ * pToL (C (ptC q n i))),
            by ring⟩
        rcases hu_g1 with ⟨r, hr⟩
        have hdiff : g1 * r - g2 = pToL (C c) := by
          rw [← hr]; simp [g2, vPoly, map_sub, wToL, c]
        have h1 : pToL (C c⁻¹) * (g1 * r - g2) = 1 := by
          rw [hdiff, ← map_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, map_one]
        rw [← h1]
        exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _
          (Ideal.mul_mem_right r _ (Ideal.subset_span (by simp)))
          (Ideal.subset_span (by simp)))
      apply glueTwoAway_ext g1 g2 hg_span
      · let l2ToG1 : loc2 →+* Localization.Away g1 :=
          (algebraMap (Localization.Away f2) (Localization.Away g1)).comp
            (algebraMap loc2 (Localization.Away f2))
        let pToG1 : Polynomial K →+* Localization.Away g1 :=
          l2ToG1.comp (algebraMap (Polynomial K) loc2)
        have hpn : IsUnit (pToG1 (pPoly q n)) := by
          have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g1) g1
          simpa only [pToG1, l2ToG1, g1, f1, RingHom.coe_comp, Function.comp_apply] using hu
        let cnToG1 : RingC q n →+* Localization.Away g1 :=
          liftAway (S := Localization.Away g1) (pPoly q n) pToG1 hpn
        have ht2 : IsUnit (cnToG1 (elemTSub q n (n + 2))) := by
          change IsUnit (cnToG1 (algebraMap _ _ (X - C (ptA q (n + 1)))))
          rw [liftAway_algebraMap]
          exact l2ToG1.isUnit_map
            (IsLocalization.Away.algebraMap_isUnit (X - C (ptA q (n + 1))))
        let t2ToG1 : Localization.Away (elemTSub q n (n + 2)) →+* Localization.Away g1 :=
          liftAway (S := Localization.Away g1) (elemTSub q n (n + 2)) cnToG1 ht2
        have h1 : specAwayMap (Localization.Away f2) g1 ≫ specAwayMap loc2 f2 ≫
            specAwayMap (Polynomial K) (X - C (ptA q (n + 1))) =
            Spec.map (CommRingCat.ofHom
              (R := Localization.Away (elemTSub q n (n + 2))) (S := Localization.Away g1) t2ToG1) ≫
              specAwayMap (RingC q n) (elemTSub q n (n + 2)) ≫
                specAwayMap (Polynomial K) (pPoly q n) := by
          simp only [specAwayMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          congr 2; exact RingHom.ext fun P => by
            simp only [RingHom.coe_comp, Function.comp_apply, t2ToG1, cnToG1,
              liftAway_algebraMap, pToG1, l2ToG1]
            rfl
        rw [← Category.assoc, ← Category.assoc,
          Category.assoc (specAwayMap _ g1) (specAwayMap _ f2),
          h1, Category.assoc, Category.assoc, ← Category.assoc (specAwayMap (Polynomial K) _),
          piPlus, specAwayMap_left_glueTwoAway, inrY_stepY, stepC,
          specAwayMap_right_glueTwoAway]
        simp only [specAwayMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 3; ext P
        let e1 : Polynomial K →+* Localization.Away (elemTSub q n (n + 2)) :=
          eval₂RingHom
            ((algebraMap (RingC q n) (Localization.Away (elemTSub q n (n + 2)))).comp
              ((algebraMap (Polynomial K) (RingC q n)).comp C))
            (IsLocalization.Away.invSelf (elemTSub q n (n + 2)))
        let e2 : Polynomial K →+* loc2 :=
          eval₂RingHom ((algebraMap (Polynomial K) loc2).comp C)
            (IsLocalization.Away.invSelf (X - C (ptA q (n + 1))))
        suffices h : t2ToG1.comp e1 = l2ToG1.comp e2 from DFunLike.congr_fun h P.1
        apply Polynomial.ringHom_ext
        · intro r
          simp only [RingHom.coe_comp, Function.comp_apply, e1, e2, coe_eval₂RingHom, eval₂_C,
            t2ToG1, cnToG1, liftAway_algebraMap, pToG1]
        · simp only [RingHom.coe_comp, Function.comp_apply, e1, e2, coe_eval₂RingHom, eval₂_X]
          apply ht2.mul_left_cancel
          have ha : cnToG1 (elemTSub q n (n + 2)) *
              t2ToG1 (IsLocalization.Away.invSelf (elemTSub q n (n + 2))) = 1 := by
            have : cnToG1 (elemTSub q n (n + 2)) =
                t2ToG1 (algebraMap _ _ (elemTSub q n (n + 2))) :=
              (liftAway_algebraMap _ _ _ _).symm
            rw [this, ← map_mul, IsLocalization.Away.mul_invSelf (elemTSub q n (n + 2)), map_one]
          have hb : cnToG1 (elemTSub q n (n + 2)) *
              l2ToG1 (IsLocalization.Away.invSelf (X - C (ptA q (n + 1)))) = 1 := by
            change cnToG1 (algebraMap _ _ (X - C (ptA q (n + 1)))) * _ = 1
            rw [liftAway_algebraMap]
            change l2ToG1 (algebraMap _ loc2 (X - C (ptA q (n + 1)))) * _ = 1
            rw [← map_mul, IsLocalization.Away.mul_invSelf (X - C (ptA q (n + 1))), map_one]
          rw [ha, hb]
      · let toG2 : Localization.Away f2 →+* Localization.Away g2 := algebraMap _ _
        let wG2 : Polynomial K →+* Localization.Away g2 := toG2.comp wToL
        have hvG2 : IsUnit (wG2 (vPoly q n)) := by
          have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g2) g2
          simpa only [wG2, toG2, g2, RingHom.coe_comp, Function.comp_apply] using hu
        let vpToG2 : Localization.Away (vPoly q n) →+* Localization.Away g2 :=
          liftAway (S := Localization.Away g2) (vPoly q n) wG2 hvG2
        let vToG2 : Localization.Away (elemV q n) →+* Localization.Away g2 :=
          vpToG2.comp (embAwayV q n)
        let l1ToG2 : Localization.Away (X - C (ptA q n)) →+* Localization.Away g2 :=
          toG2.comp l1ToL
        have h1 : specAwayMap (Localization.Away f2) g2 ≫ specAwayMap loc2 f2 ≫
            specAwayMap (Polynomial K) (X - C (ptA q (n + 1))) =
            Spec.map (CommRingCat.ofHom
              (R := Localization.Away (X - C (ptA q n))) (S := Localization.Away g2) l1ToG2) ≫
              specAwayMap (Polynomial K) (X - C (ptA q n)) := by
          simp only [specAwayMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          congr 2; exact RingHom.ext fun P => by
            simp only [RingHom.coe_comp, Function.comp_apply, l1ToG2, l1ToL,
              liftAway_algebraMap, pToL]
            rfl
        have h2 : l1ToG2.comp (mapBToAwayLin q n) =
            vToG2.comp (algebraMap (ringB q n) (Localization.Away (elemV q n))) := by
          ext b
          simp only [RingHom.coe_comp, Function.comp_apply, vToG2, embAwayV_algebraMap,
            vpToG2, liftAway_algebraMap, wG2, l1ToG2]
          congr 1
          let e1 : Polynomial K →+* Localization.Away (X - C (ptA q n)) :=
            eval₂RingHom
              ((algebraMap (Polynomial K) (Localization.Away (X - C (ptA q n)))).comp C)
              (IsLocalization.Away.invSelf (X - C (ptA q n)))
          suffices h : l1ToL.comp e1 = wToL from DFunLike.congr_fun h b.1
          apply Polynomial.ringHom_ext
          · intro r
            simp only [RingHom.coe_comp, Function.comp_apply, e1, wToL, coe_eval₂RingHom, eval₂_C,
              l1ToL, liftAway_algebraMap]
          · simp only [RingHom.coe_comp, Function.comp_apply, e1, wToL, coe_eval₂RingHom, eval₂_X]
            apply hl1.mul_left_cancel
            rw [hl1.mul_val_inv]
            have : pToL (X - C (ptA q n)) =
                l1ToL (algebraMap (Polynomial K) _ (X - C (ptA q n))) :=
              (liftAway_algebraMap _ _ _ _).symm
            rw [this, ← map_mul, IsLocalization.Away.mul_invSelf (X - C (ptA q n)), map_one]
        rw [← Category.assoc, ← Category.assoc,
          Category.assoc (specAwayMap _ g2) (specAwayMap _ f2), h1, Category.assoc,
          ← Category.assoc (specAwayMap (Polynomial K) _), piPlus, specAwayMap_right_glueTwoAway,
          Category.assoc, inlY_stepY]
        have h3 : Spec.map (CommRingCat.ofHom
              (R := Localization.Away (X - C (ptA q n))) (S := Localization.Away g2) l1ToG2) ≫
            Spec.map (CommRingCat.ofHom (mapBToAwayLin q n)) =
            Spec.map (CommRingCat.ofHom
              (R := Localization.Away (elemV q n)) (S := Localization.Away g2) vToG2) ≫ specAwayMap (ringB q n) (elemV q n) := by
          simp only [specAwayMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h2]
        rw [← Category.assoc, h3, Category.assoc, stepB, specAwayMap_right_glueTwoAway]
        simp only [specAwayMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 3; ext P
        simp only [RingHom.coe_comp, Function.comp_apply, vToG2, embAwayV_mapBSuccToAwayV]
        let l2ToG2 : loc2 →+* Localization.Away g2 :=
          toG2.comp (algebraMap loc2 (Localization.Away f2))
        let e2 : Polynomial K →+* loc2 :=
          eval₂RingHom ((algebraMap (Polynomial K) loc2).comp C)
            (IsLocalization.Away.invSelf (X - C (ptA q (n + 1))))
        suffices h : vpToG2.comp (mobiusAwayVPoly q n) = l2ToG2.comp e2 from
          DFunLike.congr_fun h P.1
        apply Polynomial.ringHom_ext
        · intro r
          simp only [RingHom.coe_comp, Function.comp_apply, mobiusAwayVPoly, e2, coe_eval₂RingHom,
            eval₂_C, vpToG2, liftAway_algebraMap, wG2, wToL, pToL, l2ToG2]
        · simp only [RingHom.coe_comp, Function.comp_apply, mobiusAwayVPoly, e2, coe_eval₂RingHom,
            eval₂_X]
          rw [map_mul, show vpToG2 (algebraMap (Polynomial K) _ (-C (ptD q n) * X)) =
            wG2 (-C (ptD q n) * X) from liftAway_algebraMap _ _ _ _]
          have hl2g : IsUnit (toG2 (pToL (X - C (ptA q (n + 1))))) := toG2.isUnit_map hl2
          apply hl2g.mul_left_cancel
          have hrhs : toG2 (pToL (X - C (ptA q (n + 1)))) *
              l2ToG2 (IsLocalization.Away.invSelf (X - C (ptA q (n + 1)))) = 1 := by
            change l2ToG2 (algebraMap _ loc2 (X - C (ptA q (n + 1)))) * _ = 1
            rw [← map_mul, IsLocalization.Away.mul_invSelf (X - C (ptA q (n + 1))), map_one]
          rw [hrhs]
          have hlinG : wG2 (X - C (ptD q n)) *
              vpToG2 ↑(isUnit_X_sub_ptD_awayVPoly q n).unit⁻¹ = 1 := by
            have : wG2 (X - C (ptD q n)) =
                vpToG2 (algebraMap (Polynomial K) _ (X - C (ptD q n))) :=
              (liftAway_algebraMap (S := Localization.Away g2)
                (vPoly q n) wG2 hvG2 (X - C (ptD q n))).symm
            rw [this, ← map_mul, (isUnit_X_sub_ptD_awayVPoly q n).mul_val_inv, map_one]
          have hprod : toG2 (pToL (X - C (ptA q (n + 1)))) * wG2 (-C (ptD q n) * X) =
              wG2 (X - C (ptD q n)) := by
            simp only [wG2, RingHom.coe_comp, Function.comp_apply, ← map_mul]
            congr 1; rw [hw_lin]
            have : wToL (-C (ptD q n) * X) = -pToL (C (ptD q n)) * ↑hl1.unit⁻¹ := by
              simp [wToL]; ring
            rw [this]; ring
          rw [← mul_assoc, hprod, hlinG]

noncomputable def evPoly (x : K) : Spec (.of K) ⟶ Spec (.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x))

lemma evPoly_piPlus (n : ℕ) {x : K} (hx : x ≠ ptA q n) :
    evPoly x ≫ piPlus q n =
      Spec.map (CommRingCat.ofHom (evalB q n ((x - ptA q n)⁻¹))) ≫ inlY q n := by
  have hne : (Polynomial.evalRingHom x) (X - C (ptA q n)) ≠ 0 := by
    simp [sub_ne_zero.mpr hx]
  rw [evPoly, spec_eval_comp_of_away (Polynomial.evalRingHom x) (X - C (ptA q n)) hne, piPlus,
    specAwayMap_right_glueTwoAway, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3; ext P
  let L := liftAway (X - C (ptA q n)) (Polynomial.evalRingHom x) (IsUnit.mk0 _ hne)
  suffices h : L.comp (eval₂RingHom
      ((algebraMap (Polynomial K) (Localization.Away (X - C (ptA q n)))).comp C)
      (IsLocalization.Away.invSelf (X - C (ptA q n)))) =
      Polynomial.evalRingHom ((x - ptA q n)⁻¹) from DFunLike.congr_fun h P.1
  apply Polynomial.ringHom_ext
  · intro r; simp [L]
  · simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_X,
      coe_evalRingHom, eval_X]
    have hxsub : x - ptA q n ≠ 0 := sub_ne_zero.mpr hx
    apply mul_left_cancel₀ hxsub
    rw [mul_inv_cancel₀ hxsub]
    have : x - ptA q n = L (algebraMap (Polynomial K) _ (X - C (ptA q n))) := by simp [L]
    conv_lhs => arg 1; rw [this]
    rw [← map_mul, IsLocalization.Away.mul_invSelf _, map_one]

lemma evPoly_q_piPlus_eq_basept {n i : ℕ} (hi : i ≤ n) :
    evPoly (q i) ≫ piPlus q n = baseptY q n := by
  rw [evPoly_piPlus q n (q.injective.ne (by omega)), baseptY]
  congr 3; ext P
  exact P.2 i hi

lemma evPoly_q_add_two_ne_basept (n : ℕ) :
    evPoly (q (n + 2)) ≫ piPlus q n ≠ baseptY q n := by
  rw [evPoly_piPlus q n (q.injective.ne (by omega)), baseptY]
  intro h
  rw [cancel_mono (inlY q n)] at h
  have hhom : evalB q n ((q (n + 2) - ptA q n)⁻¹) = evalB q n 0 :=
    CommRingCat.hom_ext_iff.mp (Spec.map_injective h)
  have hu := DFunLike.congr_fun hhom (elemU q n)
  change (uPoly q n).eval ((q (n + 2) - ptA q n)⁻¹) = (uPoly q n).eval 0 at hu
  rw [uPoly_eval_zero] at hu
  refine uPoly_eval_ne_zero q (inv_ne_zero (q_sub_ptA_ne_zero q (by omega))) (fun i hi => ?_) hu
  simp only [ptC, ne_eq, inv_inj, sub_left_inj]
  exact q.injective.ne (by omega)

/-! ### Step 3d: Chart at infinity `piMinus : Spec K[S] ⟶ Y_0` (assuming `q 0 = 0`) -/

lemma span_X_one_sub (hq0 : q 0 = 0) :
    Ideal.span ({(X : Polynomial K), 1 - C (ptA q 0) * X} : Set (Polynomial K)) = ⊤ := by
  have _ := hq0
  rw [Ideal.eq_top_iff_one]
  have h1 : C (ptA q 0) * X + (1 - C (ptA q 0) * X) = (1 : Polynomial K) := by ring
  rw [← h1]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.subset_span (by simp))

noncomputable def polyInvMap : Polynomial K →+* Localization.Away (X : Polynomial K) :=
  eval₂RingHom ((algebraMap (Polynomial K) (Localization.Away (X : Polynomial K))).comp C)
    (IsLocalization.Away.invSelf (X : Polynomial K))

lemma pPoly_zero (hq0 : q 0 = 0) : pPoly q 0 = X := by
  simp [pPoly, hq0]

noncomputable def invPolyEquivC0 (hq0 : q 0 = 0) :
    RingC q 0 →+* Localization.Away (X : Polynomial K) :=
  liftAway (pPoly q 0) polyInvMap (by
    rw [pPoly_zero q hq0]
    simp only [polyInvMap, coe_eval₂RingHom, eval₂_X]
    exact IsUnit.of_mul_eq_one (algebraMap (Polynomial K) _ X)
      (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (X : Polynomial K)))

@[simp]
lemma invPolyEquivC0_algebraMap (hq0 : q 0 = 0) (P : Polynomial K) :
    invPolyEquivC0 q hq0 (algebraMap (Polynomial K) (RingC q 0) P) = polyInvMap P :=
  liftAway_algebraMap _ _ _ P

noncomputable def invSelfAwayX :
    Localization.Away (X : Polynomial K) →+* Localization.Away (X : Polynomial K) :=
  liftAway (X : Polynomial K) polyInvMap (by
    simp only [polyInvMap, coe_eval₂RingHom, eval₂_X]
    exact IsUnit.of_mul_eq_one (algebraMap (Polynomial K) _ X)
      (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (X : Polynomial K)))

@[simp]
lemma invSelfAwayX_algebraMap (P : Polynomial K) :
    invSelfAwayX (algebraMap (Polynomial K) (Localization.Away (X : Polynomial K)) P) =
      polyInvMap P :=
  liftAway_algebraMap _ _ _ P

noncomputable def mapB0ToAwayOneSub :
    ringB q 0 →+* Localization.Away (1 - C (ptA q 0) * X) :=
  (eval₂RingHom
    ((algebraMap (Polynomial K) (Localization.Away (1 - C (ptA q 0) * X))).comp C)
    (algebraMap (Polynomial K) (Localization.Away (1 - C (ptA q 0) * X)) X *
      IsLocalization.Away.invSelf (1 - C (ptA q 0) * X))).comp
    (ringB q 0).subtype

lemma piMinus_overlap (hq0 : q 0 = 0) :
    Spec.map (CommRingCat.ofHom (awayMapLeft (X : Polynomial K) (1 - C (ptA q 0) * X))) ≫
        (Spec.map (CommRingCat.ofHom (invPolyEquivC0 q hq0)) ≫ inrY q 0) =
      Spec.map (CommRingCat.ofHom (awayMapRight (X : Polynomial K) (1 - C (ptA q 0) * X))) ≫
        (Spec.map (CommRingCat.ofHom (mapB0ToAwayOneSub q)) ≫ inlY q 0) := by
  let g1 : Polynomial K := X
  let g2 : Polynomial K := 1 - C (ptA q 0) * X
  let loc := Localization.Away (g1 * g2)
  have hg1 : IsUnit (algebraMap (Polynomial K) loc g1) := by
    rw [← awayMapLeft_algebraMap]
    exact (awayMapLeft g1 g2).isUnit_map (IsLocalization.Away.algebraMap_isUnit g1)
  have hg2 : IsUnit (algebraMap (Polynomial K) loc g2) := by
    rw [← awayMapRight_algebraMap]
    exact (awayMapRight g1 g2).isUnit_map (IsLocalization.Away.algebraMap_isUnit g2)
  let f : Polynomial K →+* loc := eval₂RingHom ((algebraMap (Polynomial K) loc).comp C) (↑hg1.unit⁻¹)
  have hflin : f (X - C (ptA q 0)) = ↑hg1.unit⁻¹ * algebraMap (Polynomial K) loc g2 := by
    have hfx : f (X - C (ptA q 0)) = ↑hg1.unit⁻¹ - algebraMap (Polynomial K) loc (C (ptA q 0)) := by
      simp [f]
    rw [hfx]
    have hg2x : algebraMap (Polynomial K) loc g2 =
        1 - algebraMap (Polynomial K) loc (C (ptA q 0)) * algebraMap (Polynomial K) loc g1 := by
      change algebraMap (Polynomial K) loc (1 - C (ptA q 0) * X) = _
      rw [map_sub, map_one, map_mul]
    have hmul : (↑hg1.unit⁻¹ : loc) *
          (1 - algebraMap (Polynomial K) loc (C (ptA q 0)) * algebraMap (Polynomial K) loc g1) =
        ↑hg1.unit⁻¹ - algebraMap (Polynomial K) loc (C (ptA q 0)) := by
      rw [mul_sub, mul_one]
      congr 1
      calc (↑hg1.unit⁻¹ : loc) *
            (algebraMap (Polynomial K) loc (C (ptA q 0)) * algebraMap (Polynomial K) loc g1)
          = (↑hg1.unit⁻¹ * algebraMap (Polynomial K) loc g1) *
              algebraMap (Polynomial K) loc (C (ptA q 0)) := by ring
        _ = algebraMap (Polynomial K) loc (C (ptA q 0)) := by rw [hg1.val_inv_mul, one_mul]
    exact hmul.symm.trans (congrArg ((↑hg1.unit⁻¹ : loc) * ·) hg2x.symm)
  have hp1 : IsUnit (f (pPoly q 1)) := by
    rw [pPoly_succ, map_mul, hflin]
    have hp0 : f (pPoly q 0) = ↑hg1.unit⁻¹ := by rw [pPoly_zero q hq0]; simp [f]
    rw [hp0]
    exact IsUnit.mul (Units.isUnit _) (IsUnit.mul (Units.isUnit _) hg2)
  let c1ToLoc : RingC q 1 →+* loc := liftAway (pPoly q 1) f hp1
  have hleft : c1ToLoc.comp (mapCSucc q 0) = (awayMapLeft g1 g2).comp (invPolyEquivC0 q hq0) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (pPoly q 0))
    apply Polynomial.ringHom_ext
    · intro r
      change c1ToLoc (mapCSucc q 0 (algebraMap (Polynomial K) (RingC q 0) (C r))) =
        awayMapLeft g1 g2 (invPolyEquivC0 q hq0 (algebraMap (Polynomial K) (RingC q 0) (C r)))
      rw [mapCSucc_algebraMap, invPolyEquivC0_algebraMap]
      simp only [c1ToLoc, liftAway_algebraMap, polyInvMap, f, coe_eval₂RingHom, eval₂_C,
        RingHom.coe_comp, Function.comp_apply]
      exact (awayMapLeft_algebraMap g1 g2 (C r)).symm
    · change c1ToLoc (mapCSucc q 0 (algebraMap (Polynomial K) (RingC q 0) X)) =
        awayMapLeft g1 g2 (invPolyEquivC0 q hq0 (algebraMap (Polynomial K) (RingC q 0) X))
      rw [mapCSucc_algebraMap, invPolyEquivC0_algebraMap]
      simp only [c1ToLoc, liftAway_algebraMap, polyInvMap, f, coe_eval₂RingHom, eval₂_X]
      apply hg1.mul_left_cancel
      rw [hg1.mul_val_inv, ← awayMapLeft_algebraMap g1 g2 g1, ← map_mul,
        IsLocalization.Away.mul_invSelf g1, map_one]
  have hright : c1ToLoc.comp (mapBToCSucc q 0) =
      (awayMapRight g1 g2).comp (mapB0ToAwayOneSub q) := by
    ext P
    let gHom : Polynomial K →+* Localization.Away g2 :=
      eval₂RingHom ((algebraMap (Polynomial K) (Localization.Away g2)).comp C)
        (algebraMap (Polynomial K) (Localization.Away g2) X *
          IsLocalization.Away.invSelf g2)
    suffices h : c1ToLoc.comp (polyToCSucc q 0) = (awayMapRight g1 g2).comp gHom from
      DFunLike.congr_fun h P.1
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, polyToCSucc, gHom, coe_eval₂RingHom,
        eval₂_C, c1ToLoc, liftAway_algebraMap, f]
      exact (awayMapRight_algebraMap g1 g2 (C r)).symm
    · simp only [RingHom.coe_comp, Function.comp_apply, polyToCSucc, gHom, coe_eval₂RingHom, eval₂_X,
        map_mul, awayMapRight_algebraMap]
      have hflin_u : IsUnit (f (X - C (ptA q 0))) := by
        rw [hflin]; exact IsUnit.mul (Units.isUnit _) hg2
      apply hflin_u.mul_left_cancel
      have ha : f (X - C (ptA q 0)) * c1ToLoc (invTSub q 0) = 1 := by
        have : f (X - C (ptA q 0)) = c1ToLoc (algebraMap _ (RingC q 1) (X - C (ptA q 0))) := by
          simp [c1ToLoc]
        rw [this, ← map_mul, mul_invTSub, map_one]
      have hb : f (X - C (ptA q 0)) *
          (algebraMap (Polynomial K) loc X *
            awayMapRight g1 g2 (IsLocalization.Away.invSelf g2)) = 1 := by
        rw [hflin]
        have hg2c : algebraMap (Polynomial K) loc g2 *
            awayMapRight g1 g2 (IsLocalization.Away.invSelf g2) = 1 := by
          rw [← awayMapRight_algebraMap, ← map_mul,
            IsLocalization.Away.mul_invSelf g2, map_one]
        calc (↑hg1.unit⁻¹ : loc) * algebraMap (Polynomial K) loc g2 *
              (algebraMap (Polynomial K) loc g1 *
                awayMapRight g1 g2 (IsLocalization.Away.invSelf g2))
            = (↑hg1.unit⁻¹ * algebraMap (Polynomial K) loc g1) *
                (algebraMap (Polynomial K) loc g2 *
                  awayMapRight g1 g2 (IsLocalization.Away.invSelf g2)) := by ring
          _ = 1 := by rw [hg1.val_inv_mul, hg2c, one_mul]
      rw [ha, hb]
  have hpush : openJ2 q 0 ≫ inrY q 0 = openJ1 q 0 ≫ inlY q 0 :=
    (pushout.condition (f := openJ1 q 0) (g := openJ2 q 0)).symm
  calc Spec.map (CommRingCat.ofHom (awayMapLeft g1 g2)) ≫
        (Spec.map (CommRingCat.ofHom (invPolyEquivC0 q hq0)) ≫ inrY q 0)
      = Spec.map (CommRingCat.ofHom c1ToLoc) ≫ (openJ2 q 0 ≫ inrY q 0) := by
        simp only [openJ2, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hleft]
    _ = Spec.map (CommRingCat.ofHom c1ToLoc) ≫ (openJ1 q 0 ≫ inlY q 0) := by rw [hpush]
    _ = Spec.map (CommRingCat.ofHom (awayMapRight g1 g2)) ≫
        (Spec.map (CommRingCat.ofHom (mapB0ToAwayOneSub q)) ≫ inlY q 0) := by
        simp only [openJ1, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hright]

noncomputable def piMinus (hq0 : q 0 = 0) : Spec (.of (Polynomial K)) ⟶ schemeY q 0 :=
  glueTwoAway (X : Polynomial K) (1 - C (ptA q 0) * X) (span_X_one_sub q hq0)
    (Spec.map (CommRingCat.ofHom (invPolyEquivC0 q hq0)) ≫ inrY q 0)
    (Spec.map (CommRingCat.ofHom (mapB0ToAwayOneSub q)) ≫ inlY q 0)
    (piMinus_overlap q hq0)

lemma piMinus_glues_with_piPlus (hq0 : q 0 = 0) :
    Spec.map (CommRingCat.ofHom invSelfAwayX) ≫
        specAwayMap (Polynomial K) X ≫ piMinus q hq0 =
      specAwayMap (Polynomial K) X ≫ piPlus q 0 := by
  rw [piMinus, specAwayMap_left_glueTwoAway]
  let c0ToX : RingC q 0 →+* Localization.Away (X : Polynomial K) :=
    liftAway (pPoly q 0) (algebraMap (Polynomial K) (Localization.Away (X : Polynomial K)))
      (by rw [pPoly_zero q hq0]
          exact IsLocalization.Away.algebraMap_isUnit
            (S := Localization.Away (X : Polynomial K)) (X : Polynomial K))
  have h1 : specAwayMap (Polynomial K) X =
      Spec.map (CommRingCat.ofHom c0ToX) ≫ specAwayMap (Polynomial K) (pPoly q 0) := by
    simp only [specAwayMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact RingHom.ext fun P => by simp [c0ToX]
  rw [h1, Category.assoc, piPlus, specAwayMap_left_glueTwoAway, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  apply IsLocalization.ringHom_ext (Submonoid.powers (pPoly q 0))
  apply Polynomial.ringHom_ext
  · intro r; simp [c0ToX, polyInvMap]
  · simp only [RingHom.coe_comp, Function.comp_apply, c0ToX, liftAway_algebraMap,
      invPolyEquivC0_algebraMap, polyInvMap, coe_eval₂RingHom, eval₂_X]
    have hX : IsUnit (algebraMap (Polynomial K) (Localization.Away (X : Polynomial K)) X) :=
      IsLocalization.Away.algebraMap_isUnit X
    have hinvX : IsUnit (invSelfAwayX (algebraMap (Polynomial K) _ X)) :=
      invSelfAwayX.isUnit_map hX
    apply hinvX.mul_left_cancel
    rw [← map_mul, IsLocalization.Away.mul_invSelf (X : Polynomial K), map_one,
      invSelfAwayX_algebraMap, polyInvMap, coe_eval₂RingHom, eval₂_X, mul_comm,
      IsLocalization.Away.mul_invSelf (X : Polynomial K)]

lemma evPoly_zero_piMinus (hq0 : q 0 = 0) :
    evPoly (0 : K) ≫ piMinus q hq0 = baseptY q 0 := by
  have hne : (Polynomial.evalRingHom (0 : K)) (1 - C (ptA q 0) * X) ≠ 0 := by simp
  rw [evPoly, spec_eval_comp_of_away (Polynomial.evalRingHom (0 : K)) _ hne, piMinus,
    specAwayMap_right_glueTwoAway, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    baseptY]
  congr 3; ext P
  let L := liftAway (1 - C (ptA q 0) * X) (Polynomial.evalRingHom (0 : K)) (IsUnit.mk0 _ hne)
  suffices h : L.comp (eval₂RingHom
      ((algebraMap (Polynomial K) (Localization.Away (1 - C (ptA q 0) * X))).comp C)
      (algebraMap (Polynomial K) (Localization.Away (1 - C (ptA q 0) * X)) X *
        IsLocalization.Away.invSelf
          (1 - C (ptA q 0) * X))) =
      Polynomial.evalRingHom 0 from DFunLike.congr_fun h P.1
  exact Polynomial.ringHom_ext (fun r => by simp [L]) (by simp [L])

lemma evPoly_nonzero_piMinus (hq0 : q 0 = 0) {s : K} (hs : s ≠ 0) :
    evPoly s ≫ piMinus q hq0 = evPoly s⁻¹ ≫ piPlus q 0 := by
  have hne : (Polynomial.evalRingHom s) X ≠ 0 := by simpa using hs
  have hne' : (Polynomial.evalRingHom s⁻¹) X ≠ 0 := by simpa using inv_ne_zero hs
  rw [evPoly, spec_eval_comp_of_away (Polynomial.evalRingHom s) X hne,
    evPoly, spec_eval_comp_of_away (Polynomial.evalRingHom s⁻¹) X hne',
    ← piMinus_glues_with_piPlus q hq0]
  simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun φ : Localization.Away (X : Polynomial K) →+* K =>
    (Spec.map (CommRingCat.ofHom φ) ≫ specAwayMap (Polynomial K) X) ≫ piMinus q hq0) ?_
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : Polynomial K))
  apply Polynomial.ringHom_ext
  · intro r; simp [polyInvMap]
  · simp only [RingHom.coe_comp, Function.comp_apply, invSelfAwayX_algebraMap,
      liftAway_algebraMap, coe_evalRingHom, eval_X, polyInvMap, coe_eval₂RingHom]
    symm
    simp only [eval₂_X]
    let L := liftAway (X : Polynomial K) (Polynomial.evalRingHom s⁻¹) (IsUnit.mk0 _ hne')
    change L (IsLocalization.Away.invSelf (X : Polynomial K)) = s
    apply mul_left_cancel₀ (inv_ne_zero hs)
    rw [inv_mul_cancel₀ hs]
    have hs' : s⁻¹ = L (algebraMap (Polynomial K) (Localization.Away (X : Polynomial K)) X) := by
      simp [L]
    conv_lhs => arg 1; rw [hs']
    rw [← map_mul, IsLocalization.Away.mul_invSelf (X : Polynomial K), map_one]

/-! ### The `ULift ℕ`-indexed functor `diagramY` and constant-map lemma for `ℙ¹_K` -/

noncomputable def homY : ∀ {m n : ℕ}, m ≤ n → (schemeY q m ⟶ schemeY q n)
  | m, 0, h => eqToHom (by congr 1; omega)
  | m, n + 1, h =>
    if h' : m ≤ n then homY h' ≫ stepY q n else eqToHom (by congr 1; omega)

lemma homY_refl (n : ℕ) : homY q (le_refl n) = 𝟙 (schemeY q n) := by
  cases n <;> simp [homY]

lemma homY_succ {m n : ℕ} (h : m ≤ n) :
    homY q (Nat.le_succ_of_le h) = homY q h ≫ stepY q n := by
  simp [homY, h]

lemma homY_comp {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    homY q (le_trans h1 h2) = homY q h1 ≫ homY q h2 := by
  induction c with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [homY_refl]
  | succ k ih =>
    by_cases hbk : b ≤ k
    · rw [homY_succ q hbk, homY_succ q (le_trans h1 hbk), ih hbk, Category.assoc]
    · have hbc : b = k + 1 := by omega
      subst hbc; rw [homY_refl, Category.comp_id]

lemma piPlus_homY (n : ℕ) : piPlus q 0 ≫ homY q (Nat.zero_le n) = piPlus q n := by
  induction n with
  | zero => rw [homY_refl, Category.comp_id]
  | succ k ih => rw [homY_succ q (Nat.zero_le k), ← Category.assoc, ih, piPlus_stepY]

lemma baseptY_homY (n : ℕ) : baseptY q 0 ≫ homY q (Nat.zero_le n) = baseptY q n := by
  induction n with
  | zero => rw [homY_refl, Category.comp_id]
  | succ k ih => rw [homY_succ q (Nat.zero_le k), ← Category.assoc, ih, baseptY_stepY]

abbrev IndexN : Type u := ULift.{u} ℕ

instance : Preorder IndexN := Preorder.lift ULift.down

instance : IsFiltered IndexN :=
  { nonempty := ⟨⟨0⟩⟩
    cocone_objs := fun a b =>
      ⟨⟨max a.down b.down⟩, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), trivial⟩
    cocone_maps := fun {_ _} _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩ }

noncomputable def diagramY : IndexN.{u} ⥤ Scheme.{u} where
  obj n := schemeY q n.down
  map f := homY q f.down.down
  map_id n := homY_refl q n.down
  map_comp f g := homY_comp q f.down.down g.down.down

/-- Global regular functions on `ℙ¹_K` are constant: if `f(T) = g(T⁻¹)` in `K[T, T⁻¹]`, then
`f = C (f.eval 0)`. -/
lemma poly_eq_C_of_invSelf_eq (f g : Polynomial K)
    (h : algebraMap (Polynomial K) (Localization.Away (X : Polynomial K)) f =
      invSelfAwayX (algebraMap (Polynomial K) (Localization.Away (X : Polynomial K)) g)) :
    f = C (f.eval 0) := by
  let N := g.natDegree
  let gRev : Polynomial K := ∑ i ∈ Finset.range (N + 1), C (g.coeff i) * X ^ (N - i)
  let locX := Localization.Away (X : Polynomial K)
  have hgRev : algebraMap (Polynomial K) locX gRev =
      invSelfAwayX (algebraMap (Polynomial K) locX g) *
        algebraMap (Polynomial K) locX (X ^ N) := by
    have hgsum : g = ∑ i ∈ Finset.range (N + 1), C (g.coeff i) * X ^ i :=
      g.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self N)
    conv_rhs => rw [hgsum]
    simp only [gRev, map_sum, map_mul, map_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hC : invSelfAwayX (algebraMap (Polynomial K) locX (C (g.coeff i))) =
        algebraMap (Polynomial K) locX (C (g.coeff i)) := by simp [locX, polyInvMap]
    have hXi : invSelfAwayX (algebraMap (Polynomial K) locX X) =
        IsLocalization.Away.invSelf (X : Polynomial K) := by simp [locX, polyInvMap]
    rw [hC, hXi, mul_assoc]
    congr 1
    have hsp : algebraMap (Polynomial K) locX X ^ N =
        algebraMap (Polynomial K) locX X ^ i * algebraMap (Polynomial K) locX X ^ (N - i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hsp, ← mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
      IsLocalization.Away.mul_invSelf (X : Polynomial K), one_pow, one_mul]
  have heq_loc : algebraMap (Polynomial K) locX (f * X ^ N) = algebraMap (Polynomial K) locX gRev := by
    rw [map_mul, h, hgRev]
  have heq : f * X ^ N = gRev := by
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (X : Polynomial K))
      locX).mp heq_loc
    exact mul_left_cancel₀ (pow_ne_zero k X_ne_zero) hk
  have hdeg_gRev : gRev.natDegree ≤ N :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le (g.coeff i) (N - i)).trans (Nat.sub_le N i)
  have hf0 : f.natDegree = 0 := by
    by_cases hfz : f = 0
    · simp [hfz]
    · have hd : (f * X ^ N).natDegree = f.natDegree + N := by
        rw [natDegree_mul hfz (pow_ne_zero N X_ne_zero), natDegree_X_pow]
      have hle : f.natDegree + N ≤ N := hd ▸ heq ▸ hdeg_gRev
      omega
  rw [eq_C_of_natDegree_eq_zero hf0, eval_C]

lemma p1_to_affine_const {S : AffineScheme.{u}}
    (α : Spec (.of (Polynomial K)) ⟶ S.1)
    (β : Spec (.of (Polynomial K)) ⟶ S.1)
    (hαβ : Spec.map (CommRingCat.ofHom invSelfAwayX) ≫ specAwayMap (Polynomial K) X ≫ β =
      specAwayMap (Polynomial K) X ≫ α) :
    α = Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) ≫
      (evPoly (0 : K) ≫ α) := by
  have : IsAffine S.1 := inferInstance
  let e : S.1 ≅ Spec Γ(S.1, ⊤) := S.1.isoSpec
  rw [← cancel_mono e.hom]
  obtain ⟨φα, hφα⟩ := Scheme.Spec.map_surjective (α ≫ e.hom)
  obtain ⟨φβ, hφβ⟩ := Scheme.Spec.map_surjective (β ≫ e.hom)
  let rα : Γ(S.1, ⊤) ⟶ CommRingCat.of (Polynomial K) := φα.unop
  let rβ : Γ(S.1, ⊤) ⟶ CommRingCat.of (Polynomial K) := φβ.unop
  have hαe : Spec.map rα = α ≫ e.hom := hφα
  have hβe : Spec.map rβ = β ≫ e.hom := hφβ
  have hglue : Spec.map (CommRingCat.ofHom invSelfAwayX) ≫
      specAwayMap (Polynomial K) X ≫ Spec.map rβ =
      specAwayMap (Polynomial K) X ≫ Spec.map rα := by
    rw [hαe, hβe, ← Category.assoc, ← Category.assoc, Category.assoc _ _ β,
      ← Category.assoc _ _ e.hom, hαβ, Category.assoc]
  simp only [specAwayMap, ← Spec.map_comp] at hglue
  have hring := Spec.map_injective hglue
  have hC' : rα = rα ≫ CommRingCat.ofHom (Polynomial.evalRingHom 0) ≫
      CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K) := by
    refine CommRingCat.hom_ext (RingHom.ext fun s => ?_)
    have hval := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hring) s
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, coe_evalRingHom] at hval ⊢
    exact poly_eq_C_of_invSelf_eq (rα.hom s) (rβ.hom s) hval.symm
  simp only [Category.assoc, evPoly, ← hαe]
  conv_lhs => rw [hC']
  simp [Spec.map_comp]

end PinchedP1

/-! ### Open subfunctors, Nullstellensatz on `𝔸¹_K`, and disproof of `main` -/

noncomputable def yonedaFromElem {X : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (T : AffineScheme.{u}) (x : X.obj (op T)) : schemePresheaf.obj T.1 ⟶ X where
  app S := TypeCat.ofHom fun g => X.map (AffineScheme.ofHom (X := S.unop.1) (Y := T.1) g).op x
  naturality S1 S2 f := by
    ext g
    change X.map (AffineScheme.ofHom (X := S2.unop.1) (Y := T.1) (f.unop.1 ≫ g)).op x =
      X.map f (X.map (AffineScheme.ofHom (X := S1.unop.1) (Y := T.1) g).op x)
    exact ConcreteCategory.congr_hom
      (X.map_comp (AffineScheme.ofHom (X := S1.unop.1) (Y := T.1) g).op f) x

lemma pullback_mem_range_iff {U X : AffineScheme.{u}ᵒᵖ ⥤ Type u} {ι : U ⟶ X}
    {T : AffineScheme.{u}} {x : X.obj (op T)} {W : T.1.Opens}
    {fst : schemePresheaf.obj W.toScheme ⟶ U}
    (hpb : IsPullback fst (schemePresheaf.map W.ι) ι (yonedaFromElem T x))
    (S : AffineScheme.{u}) (g : S.1 ⟶ T.1) :
    X.map (AffineScheme.ofHom (X := S.1) (Y := T.1) g).op x ∈ Set.range (ι.app (op S)) ↔
      Set.range g.base ⊆ (W : Set T.1) := by
  have hpt : IsPullback (fst.app (op S)) ((schemePresheaf.map W.ι).app (op S))
      (ι.app (op S)) ((yonedaFromElem T x).app (op S)) :=
    hpb.map ((evaluation _ _).obj (op S))
  rw [Types.isPullback_iff] at hpt
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨g', -, hg'⟩ := hpt.2.2 u g hu
    change g' ≫ W.ι = g at hg'
    rw [← hg']
    rintro _ ⟨p, rfl⟩
    have hmem : (g' ≫ W.ι).base p ∈ Set.range W.ι.base := ⟨g'.base p, rfl⟩
    rwa [Scheme.Opens.range_ι] at hmem
  · intro hsub
    have hsub' : Set.range g.base ⊆ Set.range W.ι.base := by rwa [Scheme.Opens.range_ι]
    let g' : S.1 ⟶ W.toScheme := IsOpenImmersion.lift W.ι g hsub'
    refine ⟨fst.app (op S) g', ?_⟩
    have hw := ConcreteCategory.congr_hom hpt.1 g'
    change ι.app (op S) (fst.app (op S) g') =
      X.map (AffineScheme.ofHom (X := S.1) (Y := T.1) (g' ≫ W.ι)).op x at hw
    rw [hw, IsOpenImmersion.lift_fac]

lemma openSubfunctor_injective {U X : AffineScheme.{u}ᵒᵖ ⥤ Type u} {ι : U ⟶ X}
    (hι : IsOpenSubfunctor ι) (S : AffineScheme.{u}) :
    Function.Injective (ι.app (op S)) := by
  intro u1 u2 hu
  obtain ⟨W, fst, hpb⟩ := hι S (yonedaFromElem S (ι.app (op S) u1))
  have hpt : IsPullback (fst.app (op S)) ((schemePresheaf.map W.ι).app (op S))
      (ι.app (op S)) ((yonedaFromElem S (ι.app (op S) u1)).app (op S)) :=
    hpb.map ((evaluation _ _).obj (op S))
  rw [Types.isPullback_iff] at hpt
  have h1 : ι.app (op S) u1 = (yonedaFromElem S (ι.app (op S) u1)).app (op S) (𝟙 S.1) := by
    have hid : X.map (𝟙 (op S)) (ι.app (op S) u1) = ι.app (op S) u1 := by rw [X.map_id]; rfl
    exact hid.symm
  have h2 : ι.app (op S) u2 = (yonedaFromElem S (ι.app (op S) u1)).app (op S) (𝟙 S.1) :=
    hu.symm.trans h1
  obtain ⟨g1, hg1u, hg1⟩ := hpt.2.2 u1 (𝟙 S.1) h1
  obtain ⟨g2, hg2u, hg2⟩ := hpt.2.2 u2 (𝟙 S.1) h2
  have hgg : (g1 : S.1 ⟶ W.toScheme) = (g2 : S.1 ⟶ W.toScheme) :=
    (cancel_mono W.ι).mp (hg1.trans hg2.symm)
  rw [← hg1u, ← hg2u, hgg]

lemma opens_spec_poly_eq_top {K : Type u} [Field K] [IsAlgClosed K]
    (W : (Spec (.of (Polynomial K))).Opens)
    (hpts : ∀ r : K, Set.range (evPoly r).base ⊆ (W : Set (Spec (.of (Polynomial K))))) :
    W = ⊤ := by
  by_contra hne
  let Wset : Set (PrimeSpectrum (Polynomial K)) := W.1
  have hclosed : IsClosed Wsetᶜ := W.2.isClosed_compl
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hclosed
  have hne_top : s ≠ ⊤ := fun htop => hne <| by
    ext p
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    by_contra hp
    have hmem : (p : PrimeSpectrum (Polynomial K)) ∈
        PrimeSpectrum.zeroLocus (⊤ : Set (Polynomial K)) := by
      have hmem' : (p : PrimeSpectrum (Polynomial K)) ∈
          PrimeSpectrum.zeroLocus ((s : Ideal (Polynomial K)) : Set (Polynomial K)) := by
        rw [← hs]; exact hp
      rwa [htop] at hmem'
    exact p.isPrime.ne_top (eq_top_iff.mpr hmem)
  obtain ⟨m, hm_max, hsm⟩ := Ideal.exists_le_maximal s hne_top
  obtain ⟨P, rfl⟩ := Submodule.IsPrincipal.principal m
  have hirr : Irreducible P :=
    have hP0 : P ≠ 0 := by
      rintro rfl
      have hXtop : Ideal.span ({(X : Polynomial K)} : Set (Polynomial K)) ≠ ⊤ := fun ht => by
        have h1mem : (1 : Polynomial K) ∈ Ideal.span ({(X : Polynomial K)} : Set (Polynomial K)) :=
          ht.symm ▸ Submodule.mem_top
        rcases Ideal.mem_span_singleton.mp h1mem with ⟨Q, hQ⟩
        have he := congrArg (Polynomial.eval (0 : K)) hQ
        simp only [eval_mul, eval_X, zero_mul, eval_one] at he
        exact one_ne_zero he
      have hle : Ideal.span ({(0 : Polynomial K)} : Set (Polynomial K)) ≤
          Ideal.span ({(X : Polynomial K)} : Set (Polynomial K)) :=
        Ideal.span_le.mpr fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ Submodule.zero_mem _
      have heq0X : Ideal.span ({(0 : Polynomial K)} : Set (Polynomial K)) =
          Ideal.span ({(X : Polynomial K)} : Set (Polynomial K)) :=
        hm_max.eq_of_le hXtop hle
      have hXmem : (X : Polynomial K) ∈ Ideal.span ({(0 : Polynomial K)} : Set (Polynomial K)) :=
        heq0X.symm ▸ Ideal.subset_span (Set.mem_singleton X)
      rcases Ideal.mem_span_singleton.mp hXmem with ⟨Q, hQ⟩
      rw [zero_mul] at hQ
      exact X_ne_zero hQ
    ((Ideal.span_singleton_prime hP0).mp hm_max.isPrime).irreducible
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (ne_of_gt hirr.degree_pos)
  have hlin : Ideal.span ({P} : Set (Polynomial K)) =
      Ideal.span ({X - C r} : Set (Polynomial K)) := by
    rcases dvd_iff_isRoot.mpr hr with ⟨Q, hQ⟩
    have hXu : ¬ IsUnit (X - C r) := not_isUnit_of_degree_pos _ (by simp [degree_X_sub_C])
    have hQu : IsUnit Q := (hirr.isUnit_or_isUnit hQ).resolve_left hXu
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨hQu.unit⁻¹, by rw [hQ, mul_assoc, hQu.mul_val_inv, mul_one]⟩
  let pt : Spec (.of K) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  have hinW : (evPoly r).base pt ∈ Wset := hpts r ⟨pt, rfl⟩
  have hker : ((evPoly r).base pt : PrimeSpectrum (Polynomial K)).asIdeal =
      Ideal.span ({X - C r} : Set (Polynomial K)) := by
    ext Q
    change (Polynomial.evalRingHom r) Q = 0 ↔ Q ∈ Ideal.span ({X - C r} : Set (Polynomial K))
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot.def, coe_evalRingHom]
  have hnotW : ((evPoly r).base pt : PrimeSpectrum (Polynomial K)) ∈ Wsetᶜ := by
    rw [hs]
    intro f hf
    exact hker.symm ▸ hlin ▸ hsm hf
  exact hnotW hinW

theorem not_main :
    ¬ (∀ X : AffineScheme.{u}ᵒᵖ ⥤ Type u,
        IsIndScheme X ↔ IsZariskiSheaf X ∧ HasIndAffineOpenCover X) := by
  intro hmain
  obtain ⟨K, hField, hAlg, q, hq0⟩ := exists_countable_algClosed_field.{u}
  let _ : Field K := hField
  have : IsAlgClosed K := hAlg
  let F : IndexN.{u} ⥤ Scheme.{u} := diagramY q
  let G : IndexN.{u} ⥤ AffineScheme.{u}ᵒᵖ ⥤ Type u := F ⋙ schemePresheaf
  let Xf : AffineScheme.{u}ᵒᵖ ⥤ Type u := colimit G
  have hInd : IsIndScheme Xf := ⟨IndexN.{u}, inferInstance, inferInstance, F, ⟨Iso.refl Xf⟩⟩
  obtain ⟨I, U, ι, hOpen, hAff, hCov⟩ := ((hmain Xf).mp hInd).2
  let inj : ∀ (n : IndexN.{u}) (T : AffineScheme.{u}),
      (T.1 ⟶ schemeY q n.down) → Xf.obj (op T) :=
    fun n T g => (colimit.ι G n).app (op T) g
  have hinj_nat : ∀ (n : IndexN.{u}) {S T : AffineScheme.{u}} (f : S.1 ⟶ T.1)
      (g : T.1 ⟶ schemeY q n.down),
      Xf.map (AffineScheme.ofHom (X := S.1) (Y := T.1) f).op (inj n T g) = inj n S (f ≫ g) :=
    fun n {S T} f g =>
      (ConcreteCategory.congr_hom
        ((colimit.ι G n).naturality (AffineScheme.ofHom (X := S.1) (Y := T.1) f).op) g).symm
  have hinj_step : ∀ {m n : ℕ} (h : m ≤ n) (T : AffineScheme.{u})
      (g : T.1 ⟶ schemeY q m),
      inj ⟨m⟩ T g = inj ⟨n⟩ T (g ≫ homY q h) := fun {m n} h T g =>
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (colimit.w G (homOfLE h : (⟨m⟩ : IndexN.{u}) ⟶ ⟨n⟩)) (op T)) g).symm
  let TK : AffineScheme.{u} := AffineScheme.of (Spec (.of K))
  let TP : AffineScheme.{u} := AffineScheme.of (Spec (.of (Polynomial K)))
  let TL : AffineScheme.{u} :=
    AffineScheme.of (Spec (.of (Localization.Away (X : Polynomial K))))
  let oX : Xf.obj (op TK) := inj ⟨0⟩ TK (baseptY q 0)
  let ptK : TK.1 := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  obtain ⟨i, W0, fst0, hpb0, hpt0⟩ := hCov TK (yonedaFromElem TK oX) ptK
  have hoX_mem : oX ∈ Set.range ((ι i).app (op TK)) := by
    have h1 : Xf.map (AffineScheme.ofHom (X := TK.1) (Y := TK.1) (𝟙 TK.1)).op oX = oX := by
      change Xf.map (𝟙 (op TK)) oX = oX; rw [Xf.map_id]; rfl
    rw [← h1]; refine (pullback_mem_range_iff hpb0 TK (𝟙 TK.1)).mpr ?_
    rintro p -
    have hp : (p : PrimeSpectrum K) = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) :=
      PrimeSpectrum.ext <| Ideal.ext fun a =>
        ⟨fun ha => Ideal.mem_bot.mpr <| by_contra fun hne => p.isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem p.asIdeal ha (IsUnit.mk0 a hne)),
          fun ha => (Ideal.mem_bot.mp ha).symm ▸ p.asIdeal.zero_mem⟩
    have hp' : p = ptK := hp
    rw [hp']; exact hpt0
  let xPlus : Xf.obj (op TP) := inj ⟨0⟩ TP (piPlus q 0)
  obtain ⟨WPlus, fstPlus, hpbPlus⟩ := hOpen i TP (yonedaFromElem TP xPlus)
  have hWPlus_top : WPlus = ⊤ := by
    refine opens_spec_poly_eq_top WPlus fun r => ?_
    refine (pullback_mem_range_iff hpbPlus TK (evPoly r)).mp ?_
    obtain ⟨m, rfl⟩ := q.surjective r
    rw [hinj_nat ⟨0⟩ (S := TK) (T := TP) (evPoly (q m)) (piPlus q 0),
      hinj_step (Nat.zero_le m)]
    have heq : (evPoly (q m) ≫ piPlus q 0) ≫ homY q (Nat.zero_le m) =
        baseptY q 0 ≫ homY q (Nat.zero_le m) := by
      rw [Category.assoc, piPlus_homY, evPoly_q_piPlus_eq_basept q (le_refl m), baseptY_homY]
    have hinj_eq : inj ⟨m⟩ TK ((evPoly (q m) ≫ piPlus q 0) ≫ homY q (Nat.zero_le m)) = oX :=
      (congrArg (inj ⟨m⟩ TK) heq).trans (hinj_step (Nat.zero_le m) TK (baseptY q 0)).symm
    exact hinj_eq.symm ▸ hoX_mem
  have hxPlus_mem : xPlus ∈ Set.range ((ι i).app (op TP)) := by
    have h1 : Xf.map (AffineScheme.ofHom (X := TP.1) (Y := TP.1) (𝟙 TP.1)).op xPlus = xPlus := by
      change Xf.map (𝟙 (op TP)) xPlus = xPlus; rw [Xf.map_id]; rfl
    rw [← h1]; refine (pullback_mem_range_iff hpbPlus TP (𝟙 TP.1)).mpr ?_
    rw [hWPlus_top]; exact Set.subset_univ _
  let xMinus : Xf.obj (op TP) := inj ⟨0⟩ TP (piMinus q hq0)
  obtain ⟨WMinus, fstMinus, hpbMinus⟩ := hOpen i TP (yonedaFromElem TP xMinus)
  have hWMinus_top : WMinus = ⊤ := by
    refine opens_spec_poly_eq_top WMinus fun s => ?_
    refine (pullback_mem_range_iff hpbMinus TK (evPoly s)).mp ?_
    rw [hinj_nat ⟨0⟩ (S := TK) (T := TP) (evPoly s) (piMinus q hq0)]
    by_cases hs : s = 0
    · subst hs
      have h0eq : inj ⟨0⟩ TK (evPoly (0 : K) ≫ piMinus q hq0) = oX :=
        congrArg (inj ⟨0⟩ TK) (evPoly_zero_piMinus q hq0)
      exact h0eq.symm ▸ hoX_mem
    · obtain ⟨m, hm⟩ := q.surjective s⁻¹
      have hseq : evPoly s ≫ piMinus q hq0 = evPoly (q m) ≫ piPlus q 0 := by
        rw [evPoly_nonzero_piMinus q hq0 hs, hm]
      have heq : (evPoly (q m) ≫ piPlus q 0) ≫ homY q (Nat.zero_le m) =
          baseptY q 0 ≫ homY q (Nat.zero_le m) := by
        rw [Category.assoc, piPlus_homY, evPoly_q_piPlus_eq_basept q (le_refl m), baseptY_homY]
      have hinj_eq : inj ⟨0⟩ TK (evPoly s ≫ piMinus q hq0) = oX :=
        (congrArg (inj ⟨0⟩ TK) hseq).trans <|
          (hinj_step (Nat.zero_le m) TK (evPoly (q m) ≫ piPlus q 0)).trans <|
            (congrArg (inj ⟨m⟩ TK) heq).trans
              (hinj_step (Nat.zero_le m) TK (baseptY q 0)).symm
      exact hinj_eq.symm ▸ hoX_mem
  have hxMinus_mem : xMinus ∈ Set.range ((ι i).app (op TP)) := by
    have h1 : Xf.map (AffineScheme.ofHom (X := TP.1) (Y := TP.1) (𝟙 TP.1)).op xMinus = xMinus := by
      change Xf.map (𝟙 (op TP)) xMinus = xMinus; rw [Xf.map_id]; rfl
    rw [← h1]; refine (pullback_mem_range_iff hpbMinus TP (𝟙 TP.1)).mpr ?_
    rw [hWMinus_top]; exact Set.subset_univ _
  obtain ⟨uPlus, huPlus⟩ := hxPlus_mem
  obtain ⟨uMinus, huMinus⟩ := hxMinus_mem
  let jOpen : TL.1 ⟶ TP.1 := specAwayMap (Polynomial K) X
  let jSwap : TL.1 ⟶ TP.1 := Spec.map (CommRingCat.ofHom invSelfAwayX) ≫ jOpen
  let jOpenA : TL ⟶ TP := AffineScheme.ofHom jOpen
  let jSwapA : TL ⟶ TP := AffineScheme.ofHom jSwap
  have hu_glue : (U i).map jSwapA.op uMinus = (U i).map jOpenA.op uPlus := by
    apply openSubfunctor_injective (hOpen i) TL
    have hn1 := ConcreteCategory.congr_hom ((ι i).naturality jSwapA.op) uMinus
    have hn2 := ConcreteCategory.congr_hom ((ι i).naturality jOpenA.op) uPlus
    simp only [types_comp_apply] at hn1 hn2
    rw [hn1, hn2, huMinus, huPlus]
    exact (hinj_nat ⟨0⟩ (S := TL) (T := TP) jSwap (piMinus q hq0)).trans <|
      (congrArg (inj ⟨0⟩ TL) (piMinus_glues_with_piPlus q hq0)).trans
        (hinj_nat ⟨0⟩ (S := TL) (T := TP) jOpen (piPlus q 0)).symm
  obtain ⟨J, hJcat, hJfilt, H, ⟨isoU⟩⟩ := hAff i
  let _ : SmallCategory J := hJcat
  have : IsFiltered J := hJfilt
  let HA : J ⥤ AffineScheme.{u}ᵒᵖ ⥤ Type u := H ⋙ AffineScheme.forgetToScheme ⋙ schemePresheaf
  let cPlus : (colimit HA).obj (op TP) := isoU.inv.app (op TP) uPlus
  let cMinus : (colimit HA).obj (op TP) := isoU.inv.app (op TP) uMinus
  obtain ⟨j1, α1, hα1⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op TP)) (colimit.isColimit HA)) cPlus
  obtain ⟨j2, β2, hβ2⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op TP)) (colimit.isColimit HA)) cMinus
  let j3 : J := IsFiltered.max j1 j2
  let α3 : TP.1 ⟶ (H.obj j3).1 := α1 ≫ (H.map (IsFiltered.leftToMax j1 j2)).1
  let β3 : TP.1 ⟶ (H.obj j3).1 := β2 ≫ (H.map (IsFiltered.rightToMax j1 j2)).1
  have hα1' : (colimit.ι HA j1).app (op TP) α1 = cPlus := hα1
  have hβ2' : (colimit.ι HA j2).app (op TP) β2 = cMinus := hβ2
  have hα3 : (colimit.ι HA j3).app (op TP) α3 = cPlus := by
    rw [← hα1']
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (colimit.w HA (IsFiltered.leftToMax j1 j2)) (op TP)) α1
  have hβ3 : (colimit.ι HA j3).app (op TP) β3 = cMinus := by
    rw [← hβ2']
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (colimit.w HA (IsFiltered.rightToMax j1 j2)) (op TP)) β2
  have hc_glue : (colimit.ι HA j3).app (op TL) (jSwap ≫ β3) =
      (colimit.ι HA j3).app (op TL) (jOpen ≫ α3) := by
    have h1 : (colimit.ι HA j3).app (op TL) (jSwap ≫ β3) =
        (colimit HA).map jSwapA.op cMinus := by
      rw [← hβ3]; exact ConcreteCategory.congr_hom ((colimit.ι HA j3).naturality jSwapA.op) β3
    have h2 : (colimit.ι HA j3).app (op TL) (jOpen ≫ α3) =
        (colimit HA).map jOpenA.op cPlus := by
      rw [← hα3]; exact ConcreteCategory.congr_hom ((colimit.ι HA j3).naturality jOpenA.op) α3
    rw [h1, h2]
    have hn1 := ConcreteCategory.congr_hom (isoU.inv.naturality jSwapA.op) uMinus
    have hn2 := ConcreteCategory.congr_hom (isoU.inv.naturality jOpenA.op) uPlus
    simp only [types_comp_apply] at hn1 hn2
    exact hn1.symm.trans ((congrArg (isoU.inv.app (op TL)) hu_glue).trans hn2)
  have hex4 := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves ((evaluation _ _).obj (op TL)) (colimit.isColimit HA))
    (x := jSwap ≫ β3) (y := jOpen ≫ α3)).mp hc_glue
  let j : J := hex4.choose
  let tj : j3 ⟶ j := hex4.choose_spec.choose
  have hfg : (jSwap ≫ β3) ≫ (H.map tj).1 = (jOpen ≫ α3) ≫ (H.map tj).1 :=
    hex4.choose_spec.choose_spec
  let α : TP.1 ⟶ (H.obj j).1 := α3 ≫ (H.map tj).1
  let β : TP.1 ⟶ (H.obj j).1 := β3 ≫ (H.map tj).1
  have hαβ : jSwap ≫ β = jOpen ≫ α := by
    calc jSwap ≫ β = (jSwap ≫ β3) ≫ (H.map tj).1 := (Category.assoc jSwap β3 _).symm
      _ = (jOpen ≫ α3) ≫ (H.map tj).1 := hfg
      _ = jOpen ≫ α := Category.assoc jOpen α3 _
  have hα_const : α = Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) ≫
      (evPoly (0 : K) ≫ α) :=
    p1_to_affine_const (S := H.obj j) α β hαβ
  have hα_rep : (colimit.ι HA j).app (op TP) α = cPlus := by
    rw [← hα3]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w HA tj) (op TP)) α3
  let pConst : TP.1 ⟶ TP.1 :=
    Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) ≫ evPoly (0 : K)
  let pConstA : TP ⟶ TP := AffineScheme.ofHom pConst
  have hcPlus_const : cPlus = (colimit HA).map pConstA.op cPlus := by
    rw [← hα_rep]
    have hn : (colimit.ι HA j).app (op TP) (pConst ≫ α) =
        (colimit HA).map pConstA.op ((colimit.ι HA j).app (op TP) α) :=
      ConcreteCategory.congr_hom ((colimit.ι HA j).naturality pConstA.op) α
    rw [← hn]
    have hα_const' : α = pConst ≫ α :=
      hα_const.trans (Category.assoc
        (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))) (evPoly (0 : K)) α).symm
    exact congrArg ((colimit.ι HA j).app (op TP)) hα_const'
  have hxPlus_const : xPlus = Xf.map pConstA.op xPlus := by
    have huPlus_const : uPlus = (U i).map pConstA.op uPlus := by
      have h1 := congrArg (isoU.hom.app (op TP)) hcPlus_const
      have hn := ConcreteCategory.congr_hom (isoU.hom.naturality pConstA.op) cPlus
      simp only [types_comp_apply] at hn
      rw [hn] at h1
      have hret : isoU.hom.app (op TP) cPlus = uPlus :=
        ConcreteCategory.congr_hom (isoU.inv_hom_id_app (op TP)) uPlus
      simpa [hret] using h1
    rw [← huPlus]
    have hn := ConcreteCategory.congr_hom ((ι i).naturality pConstA.op) uPlus
    simp only [types_comp_apply] at hn
    rw [← hn, ← huPlus_const]
  have hxPlus_eq : inj ⟨0⟩ TP (piPlus q 0) = inj ⟨0⟩ TP (pConst ≫ piPlus q 0) :=
    hxPlus_const.trans (hinj_nat ⟨0⟩ (S := TP) (T := TP) pConst (piPlus q 0))
  have hexm := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves ((evaluation _ _).obj (op TP)) (colimit.isColimit G))
    (x := piPlus q 0) (y := pConst ≫ piPlus q 0)).mp hxPlus_eq
  let m : ℕ := hexm.choose.down
  let fm : (⟨0⟩ : IndexN.{u}) ⟶ ⟨m⟩ := hexm.choose_spec.choose
  have hfm : piPlus q 0 ≫ homY q fm.down.down = (pConst ≫ piPlus q 0) ≫ homY q fm.down.down :=
    hexm.choose_spec.choose_spec
  have hpi_eq : piPlus q m = pConst ≫ piPlus q m := by
    have h1 : piPlus q m = (pConst ≫ piPlus q 0) ≫ homY q (Nat.zero_le m) :=
      (piPlus_homY q m).symm.trans hfm
    have h2 : (pConst ≫ piPlus q 0) ≫ homY q (Nat.zero_le m) =
        pConst ≫ (piPlus q 0 ≫ homY q (Nat.zero_le m)) :=
      Category.assoc pConst (piPlus q 0) (homY q (Nat.zero_le m))
    exact h1.trans (h2.trans (congrArg (pConst ≫ ·) (piPlus_homY q m)))
  have hev := congrArg (fun f => evPoly (q (m + 2)) ≫ f) hpi_eq
  have hcompC : evPoly (q (m + 2)) ≫ pConst = evPoly (q 0) := by
    have hrh : (Polynomial.evalRingHom (q (m + 2))).comp
        ((Polynomial.C : K →+* Polynomial K).comp (Polynomial.evalRingHom (0 : K))) =
        Polynomial.evalRingHom (q 0) :=
      Polynomial.ringHom_ext (fun r => by simp [hq0]) (by simp [hq0])
    let f0 := CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))
    let fC := CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)
    let f2 := CommRingCat.ofHom (Polynomial.evalRingHom (q (m + 2)))
    have hff : (f0 ≫ fC) ≫ f2 = CommRingCat.ofHom (Polynomial.evalRingHom (q 0)) :=
      congrArg CommRingCat.ofHom hrh
    exact (congrArg (Spec.map f2 ≫ ·) (Spec.map_comp f0 fC).symm).trans
      ((Spec.map_comp (f0 ≫ fC) f2).symm.trans (congrArg Spec.map hff))
  have hev' : evPoly (q (m + 2)) ≫ piPlus q m = baseptY q m := by
    calc evPoly (q (m + 2)) ≫ piPlus q m
        = (evPoly (q (m + 2)) ≫ pConst) ≫ piPlus q m := hev.trans (Category.assoc _ _ _).symm
      _ = evPoly (q 0) ≫ piPlus q m := congrArg (· ≫ piPlus q m) hcompC
      _ = baseptY q m := evPoly_q_piPlus_eq_basept q (Nat.zero_le m)
  exact evPoly_q_add_two_ne_basept q m hev'

end MO368056

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368056.main) :=
  MO368056.not_main
