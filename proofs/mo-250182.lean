import OMAStatements.S_mo_250182
import Mathlib

open CategoryTheory AlgebraicGeometry Opposite OMA.S_mo_250182

universe u

namespace OMA_Helpers

variable {K : Type u} [Field K] [IsAlgClosed K]

lemma etaleQF {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (h : f.Etale) : f.QuasiFinite := by
  let _ := f.toAlgebra
  have : Algebra.Etale R S := h
  change Algebra.QuasiFinite R S
  infer_instance

lemma sectionAt {E : Scheme.{u}} (d : E ⟶ Spec (.of K)) [Etale d] (x : E) :
    ∃ s : Spec (.of K) ⟶ E, s ≫ d = 𝟙 _ ∧
      E.fromSpecResidueField x ≫ d ≫ s = E.fromSpecResidueField x := by
  have : LocallyQuasiFinite d := by
    constructor
    intro U hU V hV e
    exact etaleQF _ (d.etale_appLE hU hV e)
  have hd := d.isDiscrete_preimage_singleton default
  have he : d ⁻¹' ({default} : Set (Spec (.of K))) = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [he, isDiscrete_univ_iff] at hd
  let e := residueFieldIsoBase d x isClosed_singleton
  have h : Spec.map e.inv = E.fromSpecResidueField x ≫ d :=
    SpecMap_residueFieldIsoBase_inv _ _ _
  refine ⟨Spec.map e.hom ≫ E.fromSpecResidueField x, ?_, ?_⟩
  · rw [Category.assoc, ← h, ← Spec.map_comp, e.inv_hom_id, Spec.map_id]
  · rw [← Category.assoc, ← h, ← Category.assoc, ← Spec.map_comp, e.hom_inv_id,
        Spec.map_id, Category.id_comp]

lemma extensionEpi {R L : Type u} [Field R] [Field L]
    (f : CommRingCat.of R ⟶ CommRingCat.of L) : Epi (Spec.map f) := by
  have : Flat (Spec.map f) := by
    rw [Flat.SpecMap_iff]
    exact .of_isField (Field.toIsField R) _
  have : Surjective (Spec.map f) := ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

lemma descend {E A Z : Scheme.{u}} (d : E ⟶ Spec (.of K)) [Etale d]
    (c : E ⟶ A) (q : Spec (.of K) ⟶ A) (i : Z ⟶ E) (z : Z)
    (hi : i ≫ c = i ≫ d ≫ q) :
    ∃ s : Spec (.of K) ⟶ E, s ≫ d = 𝟙 _ ∧ s ≫ c = q := by
  obtain ⟨s, hs, hs'⟩ := sectionAt d (i z)
  refine ⟨s, hs, ?_⟩
  let r := Z.fromSpecResidueField z
  have h : r ≫ i ≫ d ≫ s = r ≫ i := by
    unfold r
    rw [← Category.assoc, ← i.SpecMap_residueFieldMap_fromSpecResidueField z,
      Category.assoc, hs', i.SpecMap_residueFieldMap_fromSpecResidueField]
  have : Epi (r ≫ i ≫ d) := by
    rw [← Spec.map_preimage (r ≫ i ≫ d)]
    exact extensionEpi _
  apply (cancel_epi (r ≫ i ≫ d)).mp
  simpa only [Category.assoc, hi] using congrArg (fun t => t ≫ c) h

variable {M : Family.{u}} {A S E : Scheme.{u}}

lemma isoOfPoint {x : Fiber M A} {a : Fiber M S} (p : Point x a E)
    (s : S ⟶ E) (hs : s ≫ p.right = 𝟙 S) (hg : IsGroupoid (Fiber M S)) :
    Nonempty ((pull M (s ≫ p.left)).obj x ≅ a) := by
  have t := (p.restrict s).arrow
  change (pull M (s ≫ p.left)).obj x ⟶ (pull M (s ≫ p.right)).obj a at t
  rw [hs] at t
  have v : (pull M (𝟙 S)).obj a ⟶ a :=
    (M.mapId (.mk (op S))).hom.toNatTrans.app a
  exact ⟨asIso (t ≫ v)⟩

lemma reflects {T : Scheme.{u}} (f : T ⟶ Spec (.of K)) (t : T)
    (M : Family.{u}) (hM : IsDM M) (a b : Fiber M (Spec (.of K)))
    (e : Nonempty ((pull M f).obj a ≅ (pull M f).obj b)) :
    Nonempty (a ≅ b) := by
  obtain ⟨_, hg, A, x, hx⟩ := hM
  -- Lift a to the atlas over the base field.
  obtain ⟨E, p, _, hp, hp'⟩ := hx _ a
  obtain ⟨z, _⟩ := hp'.surj (f t)
  obtain ⟨s, hs, _⟩ := sectionAt p.right z
  obtain ⟨u⟩ := isoOfPoint p s hs (hg _)
  let l := s ≫ p.left
  obtain ⟨v⟩ := e
  let q : Point x b T := {
    left := f ≫ l
    right := f
    arrow := (M.mapComp l.op.toLoc f.op.toLoc).hom.toNatTrans.app x ≫
      (pull M f).map u.hom ≫ v.hom }
  -- Use the chart for b to recover the same atlas map over the base field.
  obtain ⟨C, w, hw, hC, _⟩ := hx _ b
  obtain ⟨D, i, j, _, hj, hij, _⟩ := hw _ q
  obtain ⟨y, _⟩ := hj.surj t
  have hl : i ≫ w.left = j ≫ f ≫ l := congrArg Point.left hij
  have hr : i ≫ w.right = j ≫ f := congrArg Point.right hij
  obtain ⟨r, hr', hr''⟩ := descend w.right w.left l i y (by
    rw [hl, ← Category.assoc i, hr, Category.assoc])
  have hu := isoOfPoint w r hr' (hg _)
  rw [hr''] at hu
  exact ⟨u.symm ≪≫ hu.some⟩

lemma nonsplit (K : Type u) [Field K] :
    ¬ ∃ s : Spec (.of K) ⟶ Spec (.of (RatFunc K)),
      s ≫ Spec.map (CommRingCat.ofHom (algebraMap K (RatFunc K))) = 𝟙 _ := by
  rintro ⟨s, hs⟩
  let r := Spec.preimage s
  rw [← Spec.map_preimage s, ← Spec.map_comp, ← Spec.map_id, Spec.map_inj] at hs
  have he (k : K) : r.hom (algebraMap K (RatFunc K) k) = k :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hs) k
  have h : algebraMap K (RatFunc K) (r.hom RatFunc.X) = RatFunc.X :=
    r.hom.injective (he _)
  apply (RatFunc.transcendental_X (K := K))
  rw [← h]
  exact isAlgebraic_algebraMap _

open Polynomial in
lemma splitExample (K : Type u) [Field K] :
    ∃ (X Y : Scheme.{u}) (g : X ⟶ Y) (s : Y ⟶ X),
      s ≫ g = 𝟙 Y ∧ ¬ IsClopen (Set.range s.base) := by
  let c : CommRingCat.of K ⟶ CommRingCat.of K[X] := CommRingCat.ofHom C
  let r : CommRingCat.of K[X] ⟶ CommRingCat.of K := CommRingCat.ofHom constantCoeff
  refine ⟨_, _, Spec.map c, Spec.map r, ?_, ?_⟩
  · rw [← Spec.map_comp, ← Spec.map_id, Spec.map_inj]
    ext k
    exact coeff_C_zero
  · intro h
    change IsClopen (Set.range (PrimeSpectrum.comap (constantCoeff : K[X] →+* K))) at h
    let p : PrimeSpectrum K[X] := ⟨⊥, Ideal.isPrime_bot⟩
    obtain ⟨q, hq⟩ := Set.eq_univ_iff_forall.mp (h.eq_univ (Set.range_nonempty _)) p
    have hm : X ∈ (PrimeSpectrum.comap (constantCoeff : K[X] →+* K) q).asIdeal := by
      change constantCoeff X ∈ q.asIdeal
      simp
    rw [hq] at hm
    exact X_ne_zero (show (X : K[X]) = 0 from Ideal.mem_bot.mp hm)

lemma firstExample :
    ∃ (T S : Scheme.{u}) (f : T ⟶ S), (¬ ∃ s : S ⟶ T, s ≫ f = 𝟙 S) ∧
      ∀ (M : Family.{u}), IsDM M → ∀ (a b : Fiber M S),
        Nonempty ((pull M f).obj a ≅ (pull M f).obj b) → Nonempty (a ≅ b) := by
  let K := AlgebraicClosure (ULift.{u} ℚ)
  refine ⟨_, _, Spec.map (CommRingCat.ofHom (algebraMap K (RatFunc K))),
    nonsplit K, ?_⟩
  exact reflects _ default

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_250182.main := by
  exact ⟨firstExample, splitExample (ULift ℚ)⟩
