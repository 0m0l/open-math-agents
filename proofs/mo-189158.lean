import OMAStatements.S_mo_189158

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace OMA

def ap {A : Type*} [CommRing A] (a : A) : ℕ → A
  | 0 => a
  | n+1 => ap a n * ap a n - ap a n + 1

lemma ap_map {A K : Type*} [CommRing A] [CommRing K] (f : A →+* K) (a : A) (n : ℕ) :
    f (ap a n) = ap (f a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ap, ih]

lemma ap_eventually {A : Type*} [CommRing A] [IsLocalRing A] (a : A) :
    ∃ N : ℕ, ∀ n ≥ N, IsUnit (ap a n) := by
  classical
  by_cases h : ∃ n, ¬ IsUnit (ap a n)
  · obtain ⟨n, hn⟩ := h
    have H : ∀ k : ℕ, IsLocalRing.residue A (ap a (n+1+k)) = 1 := by
      have hn' : IsLocalRing.residue A (ap a n) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hn
      intro k
      induction k with
      | zero => simp [ap, hn']
      | succ k ih => simp [ap, ih]
    refine ⟨n+1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    apply isUnit_of_map_unit (IsLocalRing.residue A) (ap a (n+1+k))
    rw [H k]
    exact isUnit_one
  · exact ⟨0, fun n _ ↦ not_not.mp (fun hn ↦ h ⟨n, hn⟩)⟩

lemma ap_pole {A K : Type*} [CommRing A] [IsLocalRing A] [Field K]
    (f : A →+* K) (a : K) (b : A) (ha : a ≠ 0) (hb : f b = a⁻¹) (hbu : ¬ IsUnit b) (n : ℕ) :
    ∃ u v : A, f u = (ap a n)⁻¹ ∧ f v = a * (ap a n)⁻¹ ∧ ¬ IsUnit u ∧ ap a n ≠ 0 := by
  induction n with
  | zero => exact ⟨b, 1, hb, by simp [ap, ha], hbu, ha⟩
  | succ n ih =>
    obtain ⟨u,v, hu,hv,hu',hn⟩ := ih
    let c := 1 - u + u*u
    have hres : IsLocalRing.residue A u = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hu'
    have hc : IsUnit c := isUnit_of_map_unit (IsLocalRing.residue A) c (by simp [c,hres])
    let d := (↑(hc.unit⁻¹) : A)
    have hd : f d = (f c)⁻¹ := by
      change f ↑(hc.unit⁻¹) = _
      calc
        _ = (f ↑hc.unit)⁻¹ := by exact (Units.val_inv_eq_inv_val (Units.map f.toMonoidHom hc.unit))
        _ = _ := congrArg (fun t ↦ (f t)⁻¹) hc.unit_spec
    have hfc : f c ≠ 0 := (hc.map f).ne_zero
    have heq : ap a (n+1) = ap a n ^ 2 * f c := by
      simp only [ap, c, map_add, map_sub, map_one, map_mul, hu]
      field_simp
    have hn' : ap a (n+1) ≠ 0 := heq ▸ mul_ne_zero (pow_ne_zero _ hn) hfc
    refine ⟨u*u*d, v*u*d, ?_, ?_, ?_, hn'⟩
    · rw [map_mul, map_mul, hu, hd, heq, mul_inv, ← inv_pow, pow_two]
    · rw [map_mul, map_mul, hu, hv, hd, heq, mul_inv, ← inv_pow, pow_two]
      ring
    · exact fun hh ↦ hu' (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hh))

lemma ap_clear {ι : Type*} [Fintype ι] {K : Type*} [Field K]
    (A : ι → Type*) [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)]
    (f : ∀ i, A i →+* K) (a : K)
    (ha : ∀ i, a ∈ (f i).range ∨ a⁻¹ ∈ (f i).range) :
    ∃ b : K, (∀ i, b ∈ (f i).range ∧ a * b ∈ (f i).range) ∧
      ∀ i, a ∈ (f i).range → ∃ t : A i, IsUnit t ∧ f i t = b := by
  classical
  have hloc (i : ι) : ∃ N : ℕ, ∀ n ≥ N,
      (ap a n)⁻¹ ∈ (f i).range ∧ a * (ap a n)⁻¹ ∈ (f i).range ∧
      (a ∈ (f i).range → ∃ t : A i, IsUnit t ∧ f i t = (ap a n)⁻¹) := by
    by_cases h : a ∈ (f i).range
    · obtain ⟨t, ht⟩ := h
      obtain ⟨N, hN⟩ := ap_eventually t
      refine ⟨N, fun n hn ↦ ?_⟩
      let u := (hN n hn).unit
      have hu : f i ↑u = ap a n := by rw [IsUnit.unit_spec, ap_map, ht]
      have hv : f i ↑u⁻¹ = (ap a n)⁻¹ := by
        rw [← hu]
        exact Units.val_inv_eq_inv_val (Units.map (f i).toMonoidHom u)
      exact ⟨⟨↑u⁻¹, hv⟩, ⟨t * ↑u⁻¹, by rw [map_mul, ht, hv]⟩,
        fun _ ↦ ⟨↑u⁻¹, Units.isUnit _, hv⟩⟩
    · obtain ⟨t, ht⟩ := (ha i).resolve_left h
      have hz : a ≠ 0 := fun e ↦ h (e ▸ (f i).range.zero_mem)
      have ht' : ¬ IsUnit t := by
        intro hu
        apply h
        refine ⟨↑hu.unit⁻¹, ?_⟩
        calc
          f i ↑hu.unit⁻¹ = (f i ↑hu.unit)⁻¹ :=
            Units.val_inv_eq_inv_val (Units.map (f i).toMonoidHom hu.unit)
          _ = a := by rw [hu.unit_spec, ht, inv_inv]
      refine ⟨0, fun n _ ↦ ?_⟩
      obtain ⟨u,v,hu,hv,_,_⟩ := ap_pole (f i) a t hz ht ht' n
      exact ⟨⟨u,hu⟩, ⟨v,hv⟩, fun e ↦ (h e).elim⟩
  choose N hN using hloc
  refine ⟨(ap a (Finset.univ.sup N))⁻¹, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact ⟨(hN i _ (Finset.le_sup (Finset.mem_univ i))).1,
      (hN i _ (Finset.le_sup (Finset.mem_univ i))).2.1⟩
  · exact (hN i _ (Finset.le_sup (Finset.mem_univ i))).2.2

def fractions {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) : Subring B where
  carrier := {x | ∃ s : A, IsUnit (f s) ∧ x * f s ∈ f.range}
  zero_mem' := ⟨1, by simp, by simp⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs, a, ha⟩ ⟨t, ht, b, hb⟩
    refine ⟨s*t, by simpa using hs.mul ht, a*t+b*s, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ha, hb]
    ring
  mul_mem' := by
    rintro x y ⟨s, hs, a, ha⟩ ⟨t, ht, b, hb⟩
    refine ⟨s*t, by simpa using hs.mul ht, a*b, ?_⟩
    rw [map_mul, map_mul, ha, hb]
    ring
  neg_mem' := by
    rintro x ⟨s, hs, a, ha⟩
    exact ⟨s, hs, -a, by rw [map_neg, ha, neg_mul]⟩

lemma fractions_mem_range {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    f a ∈ fractions f :=
  ⟨1, by simp, a, by simp⟩

lemma fractions_cancel {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {b a x : B} (hb : b ∈ fractions f) (ha : a ∈ fractions f) (hu : IsUnit b)
    (hx : x*b = a) : x ∈ fractions f := by
  obtain ⟨s, hs, c, hc⟩ := hb
  obtain ⟨t, ht, d, hd⟩ := ha
  refine ⟨c*t, by simpa [hc] using (hu.mul hs).mul ht, d*s, ?_⟩
  rw [map_mul, map_mul, hc, hd]
  linear_combination -(f s * f t) * hx

lemma fractions_quasiFinite {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (h : ∀ x, x ∈ fractions f) : f.QuasiFinite := by
  letI := f.toAlgebra
  change Algebra.QuasiFinite A B
  apply Algebra.QuasiFinite.of_forall_exists_mul_mem_range (Algebra.ofId A B)
  exact h

lemma fractions_gen {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    (f : B →+* C) (g : A →+* C) (r : R →+* A) (t : R →+* B) (e : g.comp r = f.comp t)
    (s : Finset A) (hs : @Algebra.adjoin R A _ _ r.toAlgebra (↑s : Set A) = ⊤)
    (h : ∀ a ∈ s, g a ∈ fractions f) : ∀ a, g a ∈ fractions f := by
  letI := r.toAlgebra
  let P : Subalgebra R A := {
    (fractions f).comap g with
    algebraMap_mem' := by
      intro a
      change g (r a) ∈ fractions f
      have E := DFunLike.congr_fun e a
      change g (r a) = f (t a) at E
      rw [E]
      exact fractions_mem_range f (t a) }
  have H : Algebra.adjoin R (↑s : Set A) ≤ P := Algebra.adjoin_le (fun a ha ↦ h a ha)
  rw [hs] at H
  exact fun a ↦ H (Algebra.mem_top (R := R) (A := A))

lemma dimOneVal {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (hd : ringKrullDim A ≤ 1) : ValuationRing A := by
  have H : Ring.DimensionLEOne A := by
    constructor
    intro p hp hprime
    rcases (Order.krullDim_le_one_iff_of_boundedOrder.mp hd) (⟨p, hprime⟩ : PrimeSpectrum A) with e | e
    · exact (hp (congrArg PrimeSpectrum.asIdeal e)).elim
    · have e' := congrArg PrimeSpectrum.asIdeal e
      change p = IsLocalRing.maximalIdeal A at e'
      rw [e']
      infer_instance
  have hD : IsDedekindDomain A := (isDedekindDomain_iff A (FractionRing A)).2
    ⟨inferInstance, inferInstance, H, IsIntegrallyClosed.isIntegral_iff.mp⟩
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 1 2).mpr hD

lemma af_res {X : Scheme} {U V : X.Opens} (h : U ≤ V) (x : X) (hx : x ∈ U)
    (a : Γ(X,V)) : (X.presheaf.germ U x hx).hom ((X.presheaf.map (homOfLE h).op).hom a) =
      (X.presheaf.germ V x (h hx)).hom a :=
  ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE h) x hx) a

set_option maxHeartbeats 1200000 in
lemma af_extend {X : Scheme} [AlgebraicGeometry.IsIntegral X] {n : ℕ} (x : Fin n → X)
    (s : Finset ↥X.functionField)
    (hs : ∀ a ∈ s, ∀ i, a ∈ (algebraMap ↥(X.presheaf.stalk (x i)) ↥X.functionField).range) :
    ∃ W : X.Opens, (∀ i, x i ∈ W) ∧ (∀ a ∈ s, ∃ b : Γ(X,W),
      ∀ i (hi : x i ∈ W), algebraMap ↥(X.presheaf.stalk (x i)) ↥X.functionField
        ((X.presheaf.germ W (x i) hi).hom b) = a) := by
  classical
  have hloc (i : Fin n) : ∃ U : X.Opens, x i ∈ U ∧ ∀ a ∈ s, ∃ b : Γ(X,U),
      ∀ hi : x i ∈ U, algebraMap ↥(X.presheaf.stalk (x i)) ↥X.functionField
        ((X.presheaf.germ U (x i) hi).hom b) = a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, trivial, by simp⟩
    | insert a s ha ih =>
      obtain ⟨U, hu, hU⟩ := ih (fun z hz ↦ hs z (Finset.mem_insert_of_mem hz))
      obtain ⟨t, ht⟩ := hs a (Finset.mem_insert_self _ _) i
      obtain ⟨V, hv, b, hb⟩ := X.presheaf.exists_germ_eq t
      refine ⟨U ⊓ V, ⟨hu,hv⟩, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · refine ⟨(X.presheaf.map (homOfLE inf_le_right).op).hom b, fun hi ↦ ?_⟩
        exact (congrArg (algebraMap _ ↥X.functionField) ((af_res inf_le_right (x i) hi b).trans hb)).trans ht
      · obtain ⟨b, hb⟩ := hU z hz
        refine ⟨(X.presheaf.map (homOfLE inf_le_left).op).hom b, fun hi ↦ ?_⟩
        exact (congrArg (algebraMap _ ↥X.functionField) (af_res inf_le_left (x i) hi b)).trans (hb hu)
  choose U hx hU using hloc
  let W := ⨆ i, U i
  have hW (i : Fin n) : x i ∈ W := (le_iSup U i) (hx i)
  refine ⟨W,hW,fun a ha ↦ ?_⟩
  choose b hb using fun i ↦ hU i a ha
  have hcomp : X.presheaf.IsCompatible U b := by
    intro i j
    let p := genericPoint X
    have hm (k : Fin n) : p ∈ U k :=
      ((genericPoint_spec X).mem_open_set_iff (U k).isOpen).2 ⟨x k, Set.mem_univ _, hx k⟩
    have hi (k : Fin n) : (X.presheaf.germ (U k) p (hm k)).hom (b k) = a := by
      exact (@Scheme.algebraMap_germ_eq_germToFunctionField X _ (U k) ⟨⟨x k, hx k⟩⟩ _ (hx k) (b k)).symm.trans (hb k (hx k))
    apply germ_injective_of_isIntegral X (U := U i ⊓ U j) p ⟨hm i,hm j⟩
    exact ((af_res inf_le_left p ⟨hm i,hm j⟩ (b i)).trans (hi i)).trans
      ((af_res inf_le_right p ⟨hm i,hm j⟩ (b j)).trans (hi j)).symm
  obtain ⟨g, hg, _⟩ := X.sheaf.existsUnique_gluing U b hcomp
  refine ⟨g, fun i hi ↦ ?_⟩
  have hgi : (X.presheaf.map (homOfLE (le_iSup U i)).op).hom g = b i := hg i
  have E := (af_res (le_iSup U i) (x i) (hx i) g).symm
  exact (congrArg (algebraMap _ ↥X.functionField) (E.trans
    (congrArg ((X.presheaf.germ (U i) (x i) (hx i)).hom) hgi))).trans (hb i (hx i))

lemma af_base {X : Scheme} {R : CommRingCat} (f : X ⟶ Spec R)
    {V : X.Opens} {z : X} (hz : z ∈ V) (e : V ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ V e ≫ X.presheaf.germ V z hz = f.appLE ⊤ ⊤ (by simp) ≫ X.presheaf.germ ⊤ z trivial := by
  let i : V ⟶ (⊤ : X.Opens) := homOfLE le_top
  have E := f.appLE_map (U := ⊤) (V := ⊤) (show (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ by simp) i.op
  calc
    _ = (f.appLE ⊤ ⊤ (by simp) ≫ X.presheaf.map i.op) ≫ X.presheaf.germ V z hz :=
      congrArg (fun m ↦ m ≫ X.presheaf.germ V z hz) E.symm
    _ = _ := (Category.assoc _ _ _).trans (congrArg (fun m ↦ f.appLE ⊤ ⊤ (by simp) ≫ m)
      (X.presheaf.germ_res i z hz))

lemma af_local {X : Scheme} {V : X.Opens} (hV : IsAffineOpen V) (z : V) (j : X.presheaf.stalk z.val) :
    ∃ a b : Γ(X,V), IsUnit ((X.presheaf.germ V z.val z.property).hom b) ∧
      j * (X.presheaf.germ V z.val z.property).hom b = (X.presheaf.germ V z.val z.property).hom a := by
  letI := hV.isLocalization_stalk z
  let M := (hV.primeIdealOf z).asIdeal.primeCompl
  obtain ⟨⟨a,b⟩, e⟩ := IsLocalization.surj M j
  exact ⟨a,b,IsLocalization.map_units (↥(X.presheaf.stalk z.val)) b,e⟩

lemma af_spec_nbhd {B : CommRingCat} {ι : Type*} [Finite ι] [Nonempty ι]
    (p : ι → Spec B) (W : (Spec B).Opens) (hp : ∀ i, p i ∈ W) :
    ∃ b : B, PrimeSpectrum.basicOpen b ≤ W ∧ ∀ i, p i ∈ PrimeSpectrum.basicOpen b := by
  classical
  let I : Ideal B := PrimeSpectrum.vanishingIdeal (W : Set (Spec B))ᶜ
  have hIW (b : B) : b ∈ I ↔ PrimeSpectrum.basicOpen b ≤ W := by
    rw [PrimeSpectrum.mem_vanishingIdeal]
    exact ⟨fun h x hx ↦ by by_contra H; exact hx (h x H),
      fun h x hx ↦ by by_contra H; exact hx (h H)⟩
  have hi (i : ι) : ¬ I ≤ (p i).asIdeal := by
    obtain ⟨_, ⟨b, rfl⟩, hb, hle⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.1
      (W.isOpen.mem_nhds (hp i))
    exact fun h ↦ hb (h ((hIW b).2 hle))
  have hne : ¬ (I : Set B) ⊆ ⋃ i ∈ (Set.univ : Set ι), (↑(p i).asIdeal : Set B) := by
    intro H
    obtain ⟨i, _, hh⟩ := (Ideal.subset_union_prime_finite Set.finite_univ
      (Classical.arbitrary ι) (Classical.arbitrary ι) (fun i _ _ _ ↦ (p i).isPrime)).1 H
    exact hi i hh
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp hne
  exact ⟨b, (hIW b).1 hb, fun i hh ↦ hb' (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨Set.mem_univ _, hh⟩⟩)⟩

set_option maxHeartbeats 1200000 in
lemma af_qf {X : Scheme} (W : X.Opens) (z : X) (hz : z ∈ W)
    (h : (X.presheaf.germ W z hz).hom.QuasiFinite) :
    W.toSpecΓ.QuasiFiniteAt (⟨z, hz⟩ : (W : Scheme)) := by
  let y : (W : Scheme) := ⟨z,hz⟩
  apply Scheme.Hom.quasiFiniteAt_iff.mpr
  let z' := W.ι y
  have hz' : z' ∈ W := hz
  let t := W.fromSpecStalkOfMem z' hz'
  let b := Spec.map (W.ι.stalkMap y)
  have E : b ≫ t = (W : Scheme).fromSpecStalk y := by
    apply (cancel_mono W.ι).mp
    exact (Category.assoc b t W.ι).trans ((congrArg (fun m ↦ b ≫ m)
      (W.fromSpecStalkOfMem_ι z' hz')).trans (Scheme.SpecMap_stalkMap_fromSpecStalk W.ι))
  have hloc : LocallyQuasiFinite (t ≫ W.toSpecΓ) :=
    (W.fromSpecStalkOfMem_toSpecΓ z' hz').symm ▸ (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mpr h
  have eq := (congrArg (fun m ↦ m ≫ W.toSpecΓ) E.symm).trans (Category.assoc b t W.toSpecΓ)
  exact eq.symm ▸ (inferInstance : LocallyQuasiFinite (b ≫ (t ≫ W.toSpecΓ)))

set_option maxHeartbeats 1500000 in
lemma af_finish {X : Scheme} {R : CommRingCat} [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ Spec R) [LocallyOfFiniteType f] [IsSeparated f] {W : X.Opens}
    {ι : Type*} [Finite ι] [Nonempty ι] (x : ι → X) (hx : ∀ i, x i ∈ W)
    (h : ∀ i, (X.presheaf.germ W (x i) (hx i)).hom.QuasiFinite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U := by
  let S' := Spec Γ(X,W)
  let g : (W : Scheme) ⟶ S' := W.toSpecΓ
  have hW : W ≤ f ⁻¹ᵁ ⊤ := by simp
  let l : S' ⟶ Spec R := Spec.map (f.appLE ⊤ W hW) ≫ Spec.map (Scheme.ΓSpecIso R).inv
  have hg : g ≫ l = W.ι ≫ f := by
    calc
      _ = f.resLE ⊤ W hW ≫ (⊤ : (Spec R).Opens).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso R).inv :=
        Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc f ⊤ W hW _
      _ = _ := by simp
  have hft : LocallyOfFiniteType (g ≫ l) := hg ▸ (inferInstance : LocallyOfFiniteType (W.ι ≫ f))
  letI : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g l
  have Hsep : IsSeparated (g ≫ l) := hg ▸ (inferInstance : IsSeparated (W.ι ≫ f))
  haveI : IsSeparated g := IsSeparated.of_comp g l
  let Q := g.quasiFiniteLocus
  let v (i : ι) : (W : Scheme) := ⟨x i, hx i⟩
  have hQ (i : ι) : v i ∈ Q := Scheme.Hom.mem_quasiFiniteLocus.mpr (af_qf W (x i) (hx i) (h i))
  letI : TopologicalSpace.NoetherianSpace (W : Scheme) := W.ι.isOpenEmbedding.isEmbedding.noetherianSpace
  letI : QuasiCompact g := inferInstance
  let j : (Q : Scheme) ⟶ g.normalization := Q.ι ≫ g.toNormalization
  letI : IsAffine g.normalization := isAffine_of_isAffineHom g.fromNormalization
  let k := j ≫ g.normalization.isoSpec.hom
  let y (i : ι) : (Q : Scheme) := ⟨v i, hQ i⟩
  haveI : IsOpenImmersion j := instIsOpenImmersionCompSchemeιQuasiFiniteLocusToNormalization g
  haveI : IsOpenImmersion k := by dsimp only [k]; infer_instance
  obtain ⟨s, hs, hy⟩ := af_spec_nbhd (fun i ↦ k (y i)) k.opensRange
    (fun i ↦ ⟨y i, rfl⟩)
  let D : (Spec Γ(g.normalization, ⊤)).Opens := PrimeSpectrum.basicOpen s
  letI : IsAffine (D : Scheme) := IsAffineOpen.Spec_basicOpen s
  have hle : Set.range D.ι ⊆ Set.range k := by
    rintro a ⟨b, rfl⟩
    exact hs (show D.ι b ∈ D from b.property)
  let m := IsOpenImmersion.lift k D.ι hle
  haveI : IsOpenImmersion m := IsOpenImmersion.of_comp m k
  let u := m ≫ Q.ι ≫ W.ι
  haveI : IsOpenImmersion u := by dsimp only [u]; infer_instance
  refine ⟨u.opensRange, isAffineOpen_opensRange u, fun i ↦ ?_⟩
  let z : (D : Scheme) := ⟨k (y i), hy i⟩
  have e : m z = y i := k.isOpenEmbedding.injective
    (congrArg (fun a : (D : Scheme) ⟶ Spec Γ(g.normalization, ⊤) ↦ a z)
      (IsOpenImmersion.lift_fac k D.ι hle))
  exact ⟨z, by simp only [u, Scheme.Hom.comp_apply, e]; rfl⟩

end OMA

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_189158.main := by
  intro R _ _ X f _ _ _ _ h n x hd
  classical
  by_cases hn : n = 0
  · subst n
    obtain ⟨U, hU, _, _⟩ := exists_isAffineOpen_mem_and_subset (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
    exact ⟨U, hU, fun i ↦ Fin.elim0 i⟩
  letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  letI : AlgebraicGeometry.IsNoetherian X := (isNoetherian_iff X).2 ⟨inferInstance, inferInstance⟩
  let K := ↥X.functionField
  let F (i : Fin n) := algebraMap ↥(X.presheaf.stalk (x i)) K
  have hF (i : Fin n) := IsFractionRing.injective ↥(X.presheaf.stalk (x i)) K
  have hV (i : Fin n) : ValuationRing ↥(X.presheaf.stalk (x i)) := by
    letI := (h (x i)).2
    exact dimOneVal (le_of_eq (hd i))
  have hloc (i : Fin n) := exists_isAffineOpen_mem_and_subset (show x i ∈ (⊤ : X.Opens) from trivial)
  choose U Ua Ux _ using hloc
  let g (i : Fin n) := (X.presheaf.germ (U i) (x i) (Ux i)).hom
  let r (V : X.Opens) := f.appLE ⊤ V (show V ≤ f ⁻¹ᵁ ⊤ by simp)
  have hgen (i : Fin n) : ∃ s : Finset Γ(X,U i),
      @Algebra.adjoin Γ(Spec (CommRingCat.of R), ⊤) Γ(X,U i) _ _ (r (U i)).hom.toAlgebra (↑s : Set Γ(X,U i)) = ⊤ := by
    letI := (r (U i)).hom.toAlgebra
    have ft : Algebra.FiniteType Γ(Spec (CommRingCat.of R), ⊤) Γ(X,U i) := f.finiteType_appLE (isAffineOpen_top _) (Ua i) _
    exact ft.out
  choose s hs using hgen
  let S : Finset K := Finset.univ.biUnion fun i ↦ (s i).image (fun a ↦ F i (g i a))
  have cl (a : K) := ap_clear (fun i ↦ ↥(X.presheaf.stalk (x i))) F a (fun i ↦ by
    letI := hV i
    exact ValuationRing.isInteger_or_isInteger ↥(X.presheaf.stalk (x i)) a)
  choose b hb hu using cl
  let T := S.image b ∪ S.image (fun a ↦ a * b a)
  have hT : ∀ a ∈ T, ∀ i, a ∈ (F i).range := by
    intro a ha i
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
      exact (hb z i).1
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
      exact (hb z i).2
  obtain ⟨W, Wx, Wsec⟩ := af_extend x T hT
  apply af_finish f x Wx
  intro i
  let w := (X.presheaf.germ W (x i) (Wx i)).hom
  have wgen (a : Γ(X,U i)) (ha : a ∈ s i) : g i a ∈ fractions w := by
    let z := F i (g i a)
    have hz : z ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
    obtain ⟨t, ht, htz⟩ := hu z i ⟨g i a, rfl⟩
    obtain ⟨d, hd⟩ := Wsec _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
    obtain ⟨c, hc⟩ := Wsec _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
    have ed : w d = t := hF i ((hd i (Wx i)).trans htz.symm)
    have ec : w c = (g i a) * (w d) := hF i (by
      change F i (w c) = F i (g i a * w d)
      rw [map_mul]
      exact (hc i (Wx i)).trans (congrArg (fun q ↦ z*q) (hd i (Wx i))).symm)
    exact ⟨d, ed.symm ▸ ht, c, ec⟩
  have E : (g i).comp (r (U i)).hom = w.comp (r W).hom := by
    exact congrArg CommRingCat.Hom.hom ((af_base f (Ux i) _).trans (af_base f (Wx i) _).symm)
  have Hall := fractions_gen w (g i) (r (U i)).hom (r W).hom E (s i) (hs i) wgen
  apply fractions_quasiFinite w
  intro j
  obtain ⟨a, b', hu', eq⟩ := af_local (Ua i) ⟨x i, Ux i⟩ j
  exact fractions_cancel w (Hall b') (Hall a) hu' eq
