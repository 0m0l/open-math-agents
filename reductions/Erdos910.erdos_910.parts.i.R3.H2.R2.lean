import OMAReductions.R_Erdos910_erdos_910_parts_i_R3
import Mathlib

/-!
A nondegenerate connected core C in X can be enlarged by any subset of
(X ∩ closure C) ∖ C without losing connectedness. The resulting family
cannot consist solely of copies of X if it has more than continuum many
members. Earlier team notes by @zzwonder07 identify the dense-core counting
argument and the deletion criterion for intersections of clopen sets.
Here we realize that criterion using a Cantor copy in the image of a puncture.
The same obstruction applies if a puncture has a continuous image
in a totally separated space containing a copy of Cantor space. This leaves two hereditary obstructions below, according as a
widely connected subspace can be found or not.
-/

open Set Cardinal TopologicalSpace Topology
open scoped Cardinal

-- Credit: @teamwong111

namespace OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R2

theorem wide_card_conn {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsConnected D) (hn : D.Nontrivial) : 𝔠 ≤ #D := by
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  have hi := hD.isPreconnected.intermediate_value ha hb
    (f := dist a) (continuous_const.dist continuous_id).continuousOn
  rw [dist_self] at hi
  calc
    𝔠 = #(Icc 0 (dist a b)) := (mk_Icc_real (dist_pos.mpr hab)).symm
    _ ≤ #(dist a '' D) := mk_le_mk_of_subset hi
    _ ≤ #D := mk_image_le

theorem wide_card_maps {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    #(C(X, EuclideanSpace ℝ (Fin n))) ≤ 𝔠 := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨d, hd, hdd⟩ := exists_countable_dense X
  let F : C(X, E) → (d → E) := fun f x => f x.val
  have hinj : Function.Injective F := by
    intro f g h
    apply DFunLike.ext
    intro x
    have hdense : DenseRange ((↑) : d → X) := by simpa [DenseRange] using hdd
    exact congrFun (hdense.equalizer f.continuous g.continuous h) x
  have hE : #E ≤ 𝔠 := by
    calc
      #E = #(Fin n → ℝ) := Cardinal.mk_congr (EuclideanSpace.equiv (Fin n) ℝ).toEquiv
      _ = 𝔠 ^ #(Fin n) := by simp [mk_real]
      _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero mk_le_aleph0
      _ = 𝔠 := continuum_power_aleph0
  calc
    #(C(X, E)) ≤ #(d → E) := Cardinal.mk_le_of_injective hinj
    _ = #E ^ #d := by simp
    _ ≤ 𝔠 ^ #d := power_le_power_right hE
    _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero hd.le_aleph0
    _ = 𝔠 := continuum_power_aleph0

lemma wide_dense_core {n : ℕ} {X C D : Set (EuclideanSpace ℝ (Fin n))}
    (hCX : C ⊆ X) (hDX : D ⊆ X) (hc : IsConnected C) (hn : C.Nontrivial)
    (hd : Disjoint C D) (hcl : D ⊆ closure C) (hcard : 𝔠 < 2 ^ #D)
    (hmaps : #(ContinuousMap X (EuclideanSpace ℝ (Fin n))) ≤ 𝔠) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  let family (s : Set D) : Set (EuclideanSpace ℝ (Fin n)) := C ∪ Subtype.val '' s
  have imageD (s : Set D) : Subtype.val '' s ⊆ D := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hsub (s : Set D) : family s ⊆ X := union_subset hCX ((imageD s).trans hDX)
  have hconn (s : Set D) : IsConnected (family s) :=
    hc.subset_closure subset_union_left (union_subset subset_closure ((imageD s).trans hcl))
  have hnon (s : Set D) : (family s).Nontrivial := hn.mono subset_union_left
  have distinguish (s : Set D) (x : D) : x.val ∈ family s ↔ x ∈ s := by
    constructor
    · rintro (hc' | ⟨y, hy, hxy⟩)
      · exact False.elim (Set.disjoint_left.mp hd hc' x.property)
      · exact Subtype.val_injective hxy ▸ hy
    · intro hx
      exact Or.inr ⟨x, hx, rfl⟩
  by_contra h
  have all_homeo (s : Set D) : Nonempty (family s ≃ₜ X) := by
    by_contra h'
    exact h ⟨family s, hsub s, hconn s, hnon s, h'⟩
  let e (s : Set D) := (all_homeo s).some
  let g (s : Set D) : ContinuousMap X (EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x => ((e s).symm x).val, continuous_subtype_val.comp (e s).symm.continuous⟩
  have hg (s : Set D) : Set.range (g s) = family s := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ((e s).symm y).property
    · intro hx
      refine ⟨e s ⟨x, hx⟩, ?_⟩
      exact congrArg Subtype.val ((e s).symm_apply_apply ⟨x, hx⟩)
  have hinj : Function.Injective g := by
    intro s t heq
    have equal : family s = family t := by rw [← hg s, ← hg t, heq]
    ext x
    rw [← distinguish s, equal, distinguish]
  have hbound := (Cardinal.mk_le_of_injective hinj).trans hmaps
  rw [Cardinal.mk_set] at hbound
  exact hcard.not_ge hbound


open Function


/-- Fix all even coordinates outside the countably many forbidden patterns.
The odd coordinates still parametrize an entire Cantor copy. -/
theorem cantor_avoids_countable {T : Type*} [TopologicalSpace T]
    {f : (ℕ → Bool) → T} (hc : Continuous f) (hi : Injective f)
    {D : Set T} (hd : D.Countable) :
    ∃ g : (ℕ → Bool) → T, Continuous g ∧ Injective g ∧ range g ⊆ range f ∧
      Disjoint (range g) D := by
  classical
  let evenBits : (ℕ → Bool) → (ℕ → Bool) := fun b n => b (2*n)
  let A := evenBits '' (f ⁻¹' D)
  have ha : A.Countable := (hd.preimage hi).image _
  have hproper : ∃ a : ℕ → Bool, a ∉ A := by
    by_contra! hall
    have hne : A.Nonempty := ⟨fun _ => false, hall _⟩
    obtain ⟨seq, hs⟩ := ha.exists_eq_range hne
    let diagonal : ℕ → Bool := fun n => !(seq n n)
    have hdg := hall diagonal
    rw [hs] at hdg
    obtain ⟨n, hn⟩ := hdg
    have heq := congrFun hn n
    change seq n n = !(seq n n) at heq
    cases hv : seq n n <;> simp [hv] at heq
  obtain ⟨a, ha⟩ := hproper
  let zip : (ℕ → Bool) → (ℕ → Bool) := fun b n => if n % 2 = 0 then a (n / 2) else b (n / 2)
  have heven (b : ℕ → Bool) : evenBits (zip b) = a := by
    funext n
    simp [evenBits, zip]
  have hodd (b : ℕ → Bool) (n : ℕ) : zip b (2*n+1) = b n := by
    simp [zip, show (2*n+1)/2 = n by omega]
  have hz : Continuous zip := by
    apply continuous_pi
    intro n
    by_cases hn : n % 2 = 0
    · simpa only [zip, if_pos hn] using (continuous_const : Continuous (fun _ : ℕ → Bool => a (n/2)))
    · simpa only [zip, if_neg hn] using (continuous_apply (n/2) : Continuous (fun b : ℕ → Bool => b (n/2)))
  have hzi : Injective zip := by
    intro b c heq
    funext n
    simpa only [hodd] using congrFun heq (2*n+1)
  refine ⟨f ∘ zip, hc.comp hz, hi.comp hzi, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨zip b, rfl⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨b, rfl⟩ hb
    exact ha ⟨zip b, hb, heven b⟩


theorem large_fiber_avoiding_dense {E T : Type*} [TopologicalSpace E] [SeparableSpace E]
    [TopologicalSpace T] (q : E → T) {f : (ℕ → Bool) → T}
    (hc : Continuous f) (hi : Injective f) (hcover : range f ⊆ range q) :
    ∃ K : Set T, IsCompact K ∧ K ⊆ range q ∧ Dense (q ⁻¹' K)ᶜ ∧
      Nonempty ((ℕ → Bool) ↪ (q ⁻¹' K)) := by
  classical
  obtain ⟨D, hd, hdense⟩ := exists_countable_dense E
  obtain ⟨g, hgc, hgi, hgr, hdis⟩ := cantor_avoids_countable hc hi (hd.image q)
  have hrange := hgr.trans hcover
  refine ⟨range g, isCompact_range hgc, hrange, hdense.mono ?_, ?_⟩
  · intro x hx hx'
    exact Set.disjoint_left.mp hdis hx' ⟨x, hx, rfl⟩
  · have hpre (b : ℕ → Bool) : ∃ x, q x = g b := hrange ⟨b, rfl⟩
    choose lift hlift using hpre
    let toFiber (b : ℕ → Bool) : (q ⁻¹' range g) := ⟨lift b, b, (hlift b).symm⟩
    refine ⟨⟨toFiber, ?_⟩⟩
    intro b c h
    apply hgi
    simpa only [toFiber, hlift] using congrArg (fun x : (q ⁻¹' range g) => q x.val) h


theorem compact_clopen_separator {T : Type*} [TopologicalSpace T] [TotallySeparatedSpace T]
    {K : Set T} (hc : IsCompact K) {y : T} (hy : y ∉ K) :
    ∃ U : Set T, IsClopen U ∧ K ⊆ U ∧ y ∉ U := by
  classical
  have h (x : K) := exists_isClopen_of_totally_separated (show x.val ≠ y from
    fun h => hy (h ▸ x.property))
  choose V hV hxV hyV using h
  have hcov : K ⊆ ⋃ x : K, V x := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, hxV _⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover V (fun x => (hV x).isOpen) hcov
  refine ⟨⋃ i ∈ s, V i, isClopen_biUnion_finset (fun i _ => hV i), hs, ?_⟩
  simp only [mem_iUnion, exists_prop, not_exists, not_and]
  exact fun i _ => hyV i

theorem large_cset_avoiding_dense {E T : Type*} [TopologicalSpace E] [SeparableSpace E]
    [TopologicalSpace T] [TotallySeparatedSpace T] {q : E → T} (hq : Continuous q)
    {f : (ℕ → Bool) → T} (hc : Continuous f) (hi : Injective f) (hcover : range f ⊆ range q) :
    ∃ L : Set E, Dense Lᶜ ∧ Nonempty ((ℕ → Bool) ↪ L) ∧
      ∀ x ∉ L, ∃ U : Set E, IsClopen U ∧ L ⊆ U ∧ x ∉ U := by
  obtain ⟨K, hK, _, hdense, hcard⟩ := large_fiber_avoiding_dense q hc hi hcover
  refine ⟨q ⁻¹' K, hdense, hcard, ?_⟩
  intro x hx
  obtain ⟨V, hV, hKV, hqV⟩ := compact_clopen_separator hK hx
  exact ⟨q ⁻¹' V, hV.preimage hq, preimage_mono hKV, hqV⟩

theorem insert_clopen_puncture {X : Type*} [TopologicalSpace X] [T1Space X] [ConnectedSpace X]
    (p : X) {U : Set {x : X // x ≠ p}} (hU : IsClopen U) :
    IsConnected (insert p (Subtype.val '' U)) := by
  classical
  let A : Set X := Subtype.val '' U
  have hopen : IsOpen A := (isOpen_compl_singleton (x := p)).isOpenMap_subtype_val _ hU.isOpen
  have hp : p ∉ A := by rintro ⟨x, _, h⟩; exact x.property h
  have hfront : ∀ x ∈ frontier A, x = p := by
    intro x hx
    by_contra h
    let z : {x : X // x ≠ p} := ⟨x,h⟩
    have hz : z ∈ closure U := by
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      exact hx.1
    have hzU : z ∈ U := hU.isClosed.closure_eq ▸ hz
    exact hx.2 (hopen.interior_eq.symm ▸ ⟨z, hzU, rfl⟩)
  let r : X → X := A.piecewise id (fun _ => p)
  have hr : Continuous r := continuous_id.piecewise hfront continuous_const
  have hrr : range r = insert p A := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ A <;> simp [r, hx]
    · rintro (rfl | hy)
      · exact ⟨y, by simp [r,hp]⟩
      · exact ⟨y, by simp [r,hy]⟩
  exact hrr ▸ isConnected_range hr

/-- Delete the intersection of clopen neighborhoods from a puncture. The
remaining clopen pieces are connected after adjoining the puncture point. -/
theorem cset_dense_core {X : Type*} [TopologicalSpace X] [T1Space X] [ConnectedSpace X]
    (p : X) {L : Set {x : X // x ≠ p}} (hd : Dense Lᶜ)
    (hsep : ∀ x ∉ L, ∃ U, IsClopen U ∧ L ⊆ U ∧ x ∉ U) :
    IsConnected (Subtype.val '' L : Set X)ᶜ ∧ Dense (Subtype.val '' L : Set X)ᶜ := by
  classical
  let C : Set X := (Subtype.val '' L)ᶜ
  have hp : p ∈ C := by rintro ⟨x, _, h⟩; exact x.property h
  have hsub : Subtype.val '' Lᶜ ⊆ C := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hx ((Subtype.ext hxy : y = x) ▸ hy)
  refine ⟨⟨⟨p,hp⟩, isPreconnected_of_forall p ?_⟩, ?_⟩
  · intro y hy
    by_cases heq : y = p
    · subst y
      exact ⟨{p},singleton_subset_iff.mpr hp, rfl, rfl,isPreconnected_singleton⟩
    let z : {x : X // x ≠ p} := ⟨y,heq⟩
    obtain ⟨U,hU,hLU,hz⟩ := hsep z (fun hz => hy ⟨z,hz,rfl⟩)
    refine ⟨insert p (Subtype.val '' Uᶜ), insert_subset hp ?_, mem_insert ..,
      mem_insert_of_mem _ ⟨z, hz, rfl⟩, (insert_clopen_puncture p hU.compl).isPreconnected⟩
    exact (image_mono (compl_subset_compl.mpr hLU)).trans hsub
  · intro x
    by_cases heq : x = p
    · subst x; exact subset_closure hp
    let z : {x : X // x ≠ p} := ⟨x,heq⟩
    have hz := hd z
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image] at hz
    exact closure_mono hsub hz


theorem puncture_cantor_image_core {X T : Type*} [TopologicalSpace X] [T1Space X]
    [ConnectedSpace X] [Nontrivial X] [SecondCountableTopology X]
    [TopologicalSpace T] [TotallySeparatedSpace T] (p : X)
    {q : {x : X // x ≠ p} → T} (hq : Continuous q) {f : (ℕ → Bool) → T}
    (hc : Continuous f) (hi : Injective f) (hcover : range f ⊆ range q) :
    ∃ C : Set X, IsConnected C ∧ Dense C ∧ C.Nontrivial ∧
      Nonempty ((ℕ → Bool) ↪ ↥(Cᶜ)) := by
  let : SeparableSpace {x : X // x ≠ p} := inferInstanceAs (SeparableSpace ({p}ᶜ : Set X))
  obtain ⟨L, hd, ⟨e⟩, hs⟩ := large_cset_avoiding_dense hq hc hi hcover
  obtain ⟨hconn, hdense⟩ := cset_dense_core p hd hs
  refine ⟨_, hconn, hdense, ?_, ?_⟩
  · by_contra! h
    exact Set.nontrivial_univ.not_subsingleton (hdense.closure_eq ▸ h.closure)
  · let up (b : ℕ → Bool) : ↥((Subtype.val '' L : Set X)ᶜᶜ) :=
      ⟨(e b).val.val, fun hx => hx ⟨(e b).val, (e b).property, rfl⟩⟩
    refine ⟨⟨up, ?_⟩⟩
    intro b c h
    exact e.injective (Subtype.ext (Subtype.ext (congrArg (fun z : ↥((Subtype.val '' L : Set X)ᶜᶜ) => z.val) h)))

theorem puncture_cantor_image_case {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsConnected X) (hn : X.Nontrivial) (p : X)
    {T : Type*} [TopologicalSpace T] [TotallySeparatedSpace T]
    {q : {x : X // x ≠ p} → T} (hq : Continuous q) {f : (ℕ → Bool) → T}
    (hc : Continuous f) (hi : Injective f) (hrange : range f ⊆ range q) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  let : ConnectedSpace X := isConnected_iff_connectedSpace.mp hX
  let : Nontrivial X := hn.coe_sort
  obtain ⟨C, hC, hd, hCn, ⟨e⟩⟩ := puncture_cantor_image_core p hq hc hi hrange
  let D : Set X := Cᶜ
  have himg (A : Set X) : Subtype.val '' A ⊆ X := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  apply wide_dense_core (himg C) (himg D)
    (hC.image _ continuous_subtype_val.continuousOn) (hCn.image Subtype.val_injective)
    _ _ _ (wide_card_maps X)
  · exact (Set.disjoint_image_iff Subtype.val_injective).mpr disjoint_compl_right
  · rintro _ ⟨x,_,rfl⟩
    have hx := hd x
    rwa [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image] at hx
  · let j (b : ℕ → Bool) : ↥(Subtype.val '' D) :=
      ⟨(e b).val.val, (e b).val, (e b).property, rfl⟩
    have hj : Injective j := fun _ _ h =>
      e.injective (Subtype.ext (Subtype.ext (congrArg (fun z : ↥(Subtype.val '' D) => z.val) h)))
    have hcard := mk_le_of_injective hj
    rw [← power_def, mk_bool, mk_nat, two_power_aleph0] at hcard
    exact hcard.trans_lt (Cardinal.cantor _)

/-- The widely connected case left by the counting argument. Every two
nondegenerate connected subsets intersect, and every such subset omits
so few points that their power set has size at most the continuum. -/
def H1 : Prop :=
  ∀ (n : ℕ) (Z : Set (EuclideanSpace ℝ (Fin n))), IsConnected Z → Z.Nontrivial →
    (∀ K ⊆ Z, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ p : Z, ∀ q : {x : Z // x ≠ p} → (ℕ → Bool), Continuous q →
      ∀ f : (ℕ → Bool) → (ℕ → Bool), Continuous f → Injective f → ¬ range f ⊆ range q) →
    (∀ C ⊆ Z, IsConnected C → C.Nontrivial → Z ⊆ closure C) →
    (∀ C ⊆ Z, IsConnected C → C.Nontrivial → 2 ^ #↥(Z \ C) ≤ 𝔠) →
    (∀ C ⊆ Z, IsConnected C → C.Nontrivial →
      ∀ D ⊆ Z, IsConnected D → D.Nontrivial → ¬ Disjoint C D) →
    ∃ Y ⊆ Z, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ Z)

/-- The case with no nondegenerate widely connected subspace. The bound
on the part of each closure outside its core applies throughout X. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ p : X, ∀ q : {x : X // x ≠ p} → (ℕ → Bool), Continuous q →
      ∀ f : (ℕ → Bool) → (ℕ → Bool), Continuous f → Injective f → ¬ range f ⊆ range q) →
    (∀ C ⊆ X, IsConnected C → C.Nontrivial → 2 ^ #↥((X ∩ closure C) \ C) ≤ 𝔠) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial →
      ∃ C ⊆ Z, IsConnected C ∧ C.Nontrivial ∧ ¬ Z ⊆ closure C) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R3.H2 := by
  classical
  intro h1 h2 n X hX hXn hpunct
  by_contra noWitness
  have small {C D : Set (EuclideanSpace ℝ (Fin n))} (hCX : C ⊆ X) (hDX : D ⊆ X)
      (hC : IsConnected C) (hCn : C.Nontrivial) (hd : Disjoint C D)
      (hcl : D ⊆ closure C) : 2 ^ #D ≤ 𝔠 := by
    by_contra! hlarge
    exact noWitness (wide_dense_core hCX hDX hC hCn hd hcl hlarge (wide_card_maps X))
  have noCantor {Z : Set (EuclideanSpace ℝ (Fin n))} (hZX : Z ⊆ X)
      (hZ : IsConnected Z) (hn : Z.Nontrivial) (p : Z)
      (q : {x : Z // x ≠ p} → (ℕ → Bool)) (hq : Continuous q)
      (f : (ℕ → Bool) → (ℕ → Bool)) (hf : Continuous f) (hinj : Injective f)
      (hr : range f ⊆ range q) : False := by
    obtain ⟨Y,hYZ,hY,hYn,hnot⟩ := puncture_cantor_image_case hZ hn p hq hf hinj hr
    by_cases hcopy : Nonempty (Z ≃ₜ X)
    · exact noWitness ⟨Y,hYZ.trans hZX,hY,hYn,fun ⟨e⟩ => hnot ⟨e.trans hcopy.some.symm⟩⟩
    · exact noWitness ⟨Z,hZX,hZ,hn,hcopy⟩
  by_cases wide : ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧
      ∀ C ⊆ Z, IsConnected C → C.Nontrivial → Z ⊆ closure C
  · obtain ⟨Z,hZX,hZ,hZn,hwide⟩ := wide
    have hcopy : Nonempty (Z ≃ₜ X) := by
      by_contra h
      exact noWitness ⟨Z,hZX,hZ,hZn,h⟩
    obtain ⟨Y,hYZ,hY,hYn,hnot⟩ := h1 n Z hZ hZn
      (fun K hK => hpunct K (hK.trans hZX)) (noCantor hZX hZ hZn) hwide
      (fun C hC hc hn => small (hC.trans hZX) (sdiff_subset.trans hZX) hc hn
        (Set.disjoint_left.mpr (fun _ h h' => h'.2 h)) (sdiff_subset.trans (hwide C hC hc hn)))
      (by
        intro C hC hc hn D hD hd hDn hCD
        have hsmall := small (hC.trans hZX) (hD.trans hZX) hc hn hCD (hD.trans (hwide C hC hc hn))
        exact (Cardinal.cantor (#D)).not_ge (hsmall.trans (wide_card_conn hd hDn)))
    exact noWitness ⟨Y,hYZ.trans hZX,hY,hYn,fun ⟨e⟩ => hnot ⟨e.trans hcopy.some.symm⟩⟩
  · apply noWitness
    apply h2 n X hX hXn hpunct (noCantor Subset.rfl hX hXn)
    · intro C hC hc hn
      exact small hC (sdiff_subset.trans inter_subset_left) hc hn
        (Set.disjoint_left.mpr (fun _ h h' => h'.2 h)) (sdiff_subset.trans inter_subset_right)
    · intro Z hZX hZ hZn
      by_contra! hall
      exact wide ⟨Z,hZX,hZ,hZn,hall⟩

end OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R2
