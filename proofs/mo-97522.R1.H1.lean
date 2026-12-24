import OMAReductions.R_mo_97522_R1

-- Step mo-97522.R1.H1: hypothesis H1 of reduction mo-97522.R1
-- Credit: @walterreade

namespace OMA.P_mo_97522_R1_H1

open scoped BigOperators
open Classical
open OMA.S_mo_97522 OMA.R_mo_97522_R1

-- ============================================================================
-- Section 1: 3D Linear Equivalences, Closedness of Cones, and 2D Link Fans
-- ============================================================================

private def swap02 : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v k := if k = 0 then v 2 else if k = 2 then v 0 else v 1
  map_add' u w := by ext k; fin_cases k <;> simp
  map_smul' c u := by ext k; fin_cases k <;> simp
  invFun v k := if k = 0 then v 2 else if k = 2 then v 0 else v 1
  left_inv v := by ext k; fin_cases k <;> simp
  right_inv v := by ext k; fin_cases k <;> simp

private def swap12 : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v k := if k = 1 then v 2 else if k = 2 then v 1 else v 0
  map_add' u w := by ext k; fin_cases k <;> simp
  map_smul' c u := by ext k; fin_cases k <;> simp
  invFun v k := if k = 1 then v 2 else if k = 2 then v 1 else v 0
  left_inv v := by ext k; fin_cases k <;> simp
  right_inv v := by ext k; fin_cases k <;> simp

private def swap01 : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v k := if k = 0 then v 1 else if k = 1 then v 0 else v 2
  map_add' u w := by ext k; fin_cases k <;> simp
  map_smul' c u := by ext k; fin_cases k <;> simp
  invFun v k := if k = 0 then v 1 else if k = 1 then v 0 else v 2
  left_inv v := by ext k; fin_cases k <;> simp
  right_inv v := by ext k; fin_cases k <;> simp

private noncomputable def sendToE2OfNeZero (w : Fin 3 → ℝ) (hw2 : w 2 ≠ 0) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v k :=
    if k = 0 then v 0 - (w 0 / w 2) * v 2
    else if k = 1 then v 1 - (w 1 / w 2) * v 2
    else v 2 / w 2
  map_add' u v := by
    ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by
    ext k; fin_cases k <;> simp <;> ring
  invFun u k :=
    if k = 0 then u 0 + w 0 * u 2
    else if k = 1 then u 1 + w 1 * u 2
    else w 2 * u 2
  left_inv v := by
    ext k; fin_cases k <;> simp <;> field_simp <;> ring
  right_inv u := by
    ext k; fin_cases k <;> simp <;> field_simp <;> ring

private def e0Vec : Fin 3 → ℝ := fun k => if k = 0 then 1 else 0
private def e1Vec : Fin 3 → ℝ := fun k => if k = 1 then 1 else 0
private def e2Vec : Fin 3 → ℝ := fun k => if k = 2 then 1 else 0

lemma exists_linearEquiv_send_e2 (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ), e w = e2Vec := by
  by_cases h2 : w 2 ≠ 0
  · refine ⟨sendToE2OfNeZero w h2, ?_⟩
    ext k; fin_cases k <;> simp [sendToE2OfNeZero, e2Vec, h2]
  · push Not at h2
    by_cases h1 : w 1 ≠ 0
    · let w' := swap12 w
      have hw'2 : w' 2 ≠ 0 := by simpa [w', swap12] using h1
      refine ⟨swap12.trans (sendToE2OfNeZero w' hw'2), ?_⟩
      ext k; fin_cases k <;> simp [w', sendToE2OfNeZero, e2Vec, hw'2]
    · push Not at h1
      have h0 : w 0 ≠ 0 := by
        intro h0
        apply hw
        ext k; fin_cases k <;> assumption
      let w' := swap02 w
      have hw'2 : w' 2 ≠ 0 := by simpa [w', swap02] using h0
      refine ⟨swap02.trans (sendToE2OfNeZero w' hw'2), ?_⟩
      ext k; fin_cases k <;> simp [w', sendToE2OfNeZero, e2Vec, hw'2]

private noncomputable def sendToE1FixE2OfNeZero (u : Fin 3 → ℝ) (hu1 : u 1 ≠ 0) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v k :=
    if k = 0 then v 0 - (u 0 / u 1) * v 1
    else if k = 1 then v 1 / u 1
    else v 2 - (u 2 / u 1) * v 1
  map_add' a b := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c a := by ext k; fin_cases k <;> simp <;> ring
  invFun a k :=
    if k = 0 then a 0 + u 0 * a 1
    else if k = 1 then u 1 * a 1
    else a 2 + u 2 * a 1
  left_inv v := by ext k; fin_cases k <;> simp <;> field_simp <;> ring
  right_inv a := by ext k; fin_cases k <;> simp <;> field_simp <;> ring

private noncomputable def sendToE0FixE1E2OfNeZero (u : Fin 3 → ℝ) (hu0 : u 0 ≠ 0) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v k :=
    if k = 0 then v 0 / u 0
    else if k = 1 then v 1 - (u 1 / u 0) * v 0
    else v 2 - (u 2 / u 0) * v 0
  map_add' a b := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c a := by ext k; fin_cases k <;> simp <;> ring
  invFun a k :=
    if k = 0 then u 0 * a 0
    else if k = 1 then a 1 + u 1 * a 0
    else a 2 + u 2 * a 0
  left_inv v := by ext k; fin_cases k <;> simp <;> field_simp <;> ring
  right_inv a := by ext k; fin_cases k <;> simp <;> field_simp <;> ring

lemma exists_linearEquiv_pair_3d {v1 v2 : Fin 3 → ℝ}
    (hli : LinearIndependent ℝ ![v1, v2]) :
    ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ), e v1 = e2Vec ∧ e v2 = e1Vec := by
  have hv1 : v1 ≠ 0 := hli.ne_zero 0
  obtain ⟨eA, heA⟩ := exists_linearEquiv_send_e2 v1 hv1
  let u := eA v2
  have hli' : LinearIndependent ℝ ![e2Vec, u] := by
    have hcomp := (LinearMap.linearIndependent_iff eA.toLinearMap (LinearEquiv.ker eA)).mpr hli
    have hfun : (![e2Vec, u] : Fin 2 → Fin 3 → ℝ) = (eA : (Fin 3 → ℝ) → (Fin 3 → ℝ)) ∘ ![v1, v2] := by
      funext i; fin_cases i
      · exact heA.symm
      · rfl
    rw [hfun]; exact hcomp
  have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hu_eq : u = u 2 • e2Vec := by
      ext k; fin_cases k <;> simp [e2Vec, h.1, h.2]
    have hzero := (Fintype.linearIndependent_iff.mp hli') (fun i : Fin 2 => if i = 0 then u 2 else -1) (by
      rw [Fin.sum_univ_two]
      change u 2 • e2Vec + (-1 : ℝ) • u = 0
      ext k; fin_cases k <;> simp [e2Vec, h.1, h.2]) 1
    norm_num at hzero
  by_cases hu1 : u 1 ≠ 0
  · refine ⟨eA.trans (sendToE1FixE2OfNeZero u hu1), ?_, ?_⟩
    · simp only [LinearEquiv.trans_apply, heA]
      ext k; fin_cases k <;> simp [sendToE1FixE2OfNeZero, e2Vec]
    · simp only [LinearEquiv.trans_apply]
      change sendToE1FixE2OfNeZero u hu1 u = e1Vec
      ext k; fin_cases k <;> simp [sendToE1FixE2OfNeZero, e1Vec, hu1]
  · push Not at hu1
    have hu0 : u 0 ≠ 0 := hu01.resolve_right (not_not.mpr hu1)
    let u' := swap01 u
    have hu'1 : u' 1 ≠ 0 := by simpa [u', swap01] using hu0
    refine ⟨(eA.trans swap01).trans (sendToE1FixE2OfNeZero u' hu'1), ?_, ?_⟩
    · simp only [LinearEquiv.trans_apply, heA]
      have hs : swap01 e2Vec = e2Vec := by ext k; fin_cases k <;> simp [swap01, e2Vec]
      rw [hs]
      ext k; fin_cases k <;> simp [sendToE1FixE2OfNeZero, e2Vec]
    · simp only [LinearEquiv.trans_apply]
      change sendToE1FixE2OfNeZero u' hu'1 u' = e1Vec
      ext k; fin_cases k <;> simp [sendToE1FixE2OfNeZero, e1Vec, hu'1]

lemma exists_linearEquiv_triple_3d {v0 v1 v2 : Fin 3 → ℝ}
    (hli : LinearIndependent ℝ ![v0, v1, v2]) :
    ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      e v0 = e0Vec ∧ e v1 = e1Vec ∧ e v2 = e2Vec := by
  have hli21 : LinearIndependent ℝ ![v2, v1] := by
    have hinj : Function.Injective (![2, 1] : Fin 2 → Fin 3) := by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all
    have hc := hli.comp ![2, 1] hinj
    convert hc using 1
    ext i; fin_cases i <;> rfl
  obtain ⟨eB, heB2, heB1⟩ := exists_linearEquiv_pair_3d hli21
  let u := eB v0
  have hli' : LinearIndependent ℝ ![u, e1Vec, e2Vec] := by
    have hcomp := (LinearMap.linearIndependent_iff eB.toLinearMap (LinearEquiv.ker eB)).mpr hli
    have hfun : (![u, e1Vec, e2Vec] : Fin 3 → Fin 3 → ℝ) =
        (eB : (Fin 3 → ℝ) → (Fin 3 → ℝ)) ∘ ![v0, v1, v2] := by
      funext i; fin_cases i
      · rfl
      · exact heB1.symm
      · exact heB2.symm
    rw [hfun]; exact hcomp
  have hu0 : u 0 ≠ 0 := by
    intro hu0
    have hu_eq : u = u 1 • e1Vec + u 2 • e2Vec := by
      ext k; fin_cases k <;> simp [e1Vec, e2Vec, hu0]
    have hzero := (Fintype.linearIndependent_iff.mp hli')
      (fun i : Fin 3 => if i = 0 then -1 else if i = 1 then u 1 else u 2) (by
      rw [Fin.sum_univ_three]
      change (-1 : ℝ) • u + u 1 • e1Vec + u 2 • e2Vec = 0
      ext k; fin_cases k <;> simp [e1Vec, e2Vec, hu0]) 0
    norm_num at hzero
  refine ⟨eB.trans (sendToE0FixE1E2OfNeZero u hu0), ?_, ?_, ?_⟩
  · simp only [LinearEquiv.trans_apply]
    change sendToE0FixE1E2OfNeZero u hu0 u = e0Vec
    ext k; fin_cases k <;> simp [sendToE0FixE1E2OfNeZero, e0Vec, hu0]
  · simp only [LinearEquiv.trans_apply, heB1]
    ext k; fin_cases k <;> simp [sendToE0FixE1E2OfNeZero, e1Vec]
  · simp only [LinearEquiv.trans_apply, heB2]
    ext k; fin_cases k <;> simp [sendToE0FixE1E2OfNeZero, e2Vec]

lemma linearEquiv_continuous_3d (e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) :
    Continuous e :=
  e.toLinearMap.continuous_of_finiteDimensional

lemma isClosed_faceCone_3d {r : ℕ} {rays : Fin r → (Fin 3 → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : IsCompleteSimplicialFan rays K)
    {face : Finset (Fin r)} (hface : face ∈ insert ∅ K.faces) :
    IsClosed (faceCone rays face : Set (Fin 3 → ℝ)) := by
  have hle : face.card ≤ 3 := fan_face_card_le hfan hface
  have hcases : face.card = 0 ∨ face.card = 1 ∨ face.card = 2 ∨ face.card = 3 := by omega
  rcases hcases with hc0 | hc1 | hc2 | hc3
  · rw [Finset.card_eq_zero.mp hc0]
    have heq : (faceCone rays ∅ : Set (Fin 3 → ℝ)) = {0} := by
      ext x; exact mem_faceCone_empty rays x
    rw [heq]; exact isClosed_singleton
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨e, he⟩ := exists_linearEquiv_send_e2 (rays i) (fan_ray_ne_zero hfan i)
    have hpre : (faceCone rays {i} : Set (Fin 3 → ℝ)) =
        e ⁻¹' {y : Fin 3 → ℝ | y 0 = 0 ∧ y 1 = 0 ∧ 0 ≤ y 2} := by
      ext x
      change x ∈ faceCone rays {i} ↔ _
      rw [mem_faceCone_singleton, Set.mem_preimage, Set.mem_ofPred]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [map_smul, he]
        simp [e2Vec, ht]
      · rintro ⟨h0, h1, h2⟩
        refine ⟨e x 2, h2, e.injective ?_⟩
        rw [map_smul, he]
        ext k; fin_cases k <;> simp [e2Vec, h0, h1]
    rw [hpre]
    refine IsClosed.preimage (linearEquiv_continuous_3d e) ?_
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_eq (continuous_apply 1) continuous_const).inter
        (isClosed_le continuous_const (continuous_apply 2)))
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc2
    have hli : LinearIndependent ℝ ![rays i, rays j] := by
      have hli0 := hfan.1 {i, j} hface
      let g : Fin 2 → ↥({i, j} : Finset (Fin r)) :=
        fun k => if k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
      have hginj : Function.Injective g := by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp [g] at h ⊢
        · exact absurd h hij
        · exact absurd h.symm hij
      convert hli0.comp g hginj using 1
      ext k; fin_cases k <;> simp [g]
    obtain ⟨e, hei, hej⟩ := exists_linearEquiv_pair_3d hli
    have hpre : (faceCone rays {i, j} : Set (Fin 3 → ℝ)) =
        e ⁻¹' {y : Fin 3 → ℝ | y 0 = 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2} := by
      ext x
      change x ∈ faceCone rays {i, j} ↔ _
      rw [mem_faceCone_pair rays hij, Set.mem_preimage, Set.mem_ofPred]
      constructor
      · rintro ⟨s, t, hs, ht, rfl⟩
        rw [map_add, map_smul, map_smul, hei, hej]
        simp [e1Vec, e2Vec, hs, ht]
      · rintro ⟨h0, h1, h2⟩
        refine ⟨e x 2, e x 1, h2, h1, e.injective ?_⟩
        rw [map_add, map_smul, map_smul, hei, hej]
        ext k; fin_cases k <;> simp [e1Vec, e2Vec, h0]
    rw [hpre]
    refine IsClosed.preimage (linearEquiv_continuous_3d e) ?_
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le continuous_const (continuous_apply 2)))
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc3
    have hli : LinearIndependent ℝ ![rays a, rays b, rays c] := by
      have hli0 := hfan.1 {a, b, c} hface
      let g : Fin 3 → ↥({a, b, c} : Finset (Fin r)) :=
        fun k => if k = 0 then ⟨a, by simp⟩ else if k = 1 then ⟨b, by simp⟩ else ⟨c, by simp⟩
      have hginj : Function.Injective g := by
        intro x y h
        fin_cases x <;> fin_cases y <;> simp [g] at h ⊢
        · exact absurd h hab
        · exact absurd h hac
        · exact absurd h.symm hab
        · exact absurd h hbc
        · exact absurd h.symm hac
        · exact absurd h.symm hbc
      convert hli0.comp g hginj using 1
      ext k; fin_cases k <;> simp [g]
    obtain ⟨e, hea, heb, hec⟩ := exists_linearEquiv_triple_3d hli
    have hpre : (faceCone rays {a, b, c} : Set (Fin 3 → ℝ)) =
        e ⁻¹' {y : Fin 3 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2} := by
      ext x
      change x ∈ faceCone rays {a, b, c} ↔ _
      rw [mem_faceCone_iff, Set.mem_preimage, Set.mem_ofPred]
      constructor
      · rintro ⟨coef, hcoef, rfl⟩
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
        rw [map_add, map_add, map_smul, map_smul, map_smul, hea, heb, hec]
        have ha0 := hcoef a (by simp)
        have hb0 := hcoef b (by simp)
        have hc0 := hcoef c (by simp)
        simp [e0Vec, e1Vec, e2Vec, ha0, hb0, hc0]
      · rintro ⟨h0, h1, h2⟩
        refine ⟨fun i => if i = a then e x 0 else if i = b then e x 1 else e x 2, ?_, ?_⟩
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · simp [h0]
          · simp [hab.symm, h1]
          · simp [hac.symm, hbc.symm, h2]
        · apply e.injective
          rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
          simp only [↓reduceIte, hab.symm, hac.symm, hbc.symm]
          rw [map_add, map_add, map_smul, map_smul, map_smul, hea, heb, hec]
          ext k; fin_cases k <;> simp [e0Vec, e1Vec, e2Vec]
    rw [hpre]
    refine IsClosed.preimage (linearEquiv_continuous_3d e) ?_
    exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le continuous_const (continuous_apply 2)))

-- Constructibility transport along injective vertex maps

private def mapComplex {ι₁ ι₂ : Type*} [DecidableEq ι₂] (f : ι₁ → ι₂)
    (K : PreAbstractSimplicialComplex ι₁) : PreAbstractSimplicialComplex ι₂ where
  faces := (fun s : Finset ι₁ => s.image f) '' K.faces
  isRelLowerSet_faces := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(K.isRelLowerSet_faces hs).1.image f, ?_⟩
    intro t hts htne
    refine ⟨s.filter (fun x => f x ∈ t), ?_, ?_⟩
    · refine (K.isRelLowerSet_faces hs).2 (Finset.filter_subset _ s) ?_
      obtain ⟨y, hy⟩ := htne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hts hy)
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hy⟩⟩
    · ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hts hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩

lemma constructible_map_inj {ι₁ ι₂ : Type*} [DecidableEq ι₂] {f : ι₁ → ι₂} (hf : Function.Injective f)
    {k : ℕ} {K : PreAbstractSimplicialComplex ι₁}
    (hc : Constructible k K) :
    Constructible k (mapComplex f K) := by
  induction hc with
  | simplex s L hL =>
    have hcard : (s.image f).card = s.card := Finset.card_image_of_injective s hf
    rw [← hcard]
    refine Constructible.simplex (s.image f) (mapComplex f L) ?_
    ext t
    simp only [mapComplex, Set.mem_image, hL, Set.mem_ofPred]
    constructor
    · rintro ⟨u, ⟨hune, hus⟩, rfl⟩
      exact ⟨hune.image f, Finset.image_subset_image hus⟩
    · rintro ⟨htne, hts⟩
      refine ⟨s.filter (fun x => f x ∈ t), ?_, ?_⟩
      · refine ⟨?_, Finset.filter_subset _ s⟩
        obtain ⟨y, hy⟩ := htne
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hts hy)
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, hy⟩⟩
      · ext y
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
        · intro hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hts hy)
          exact ⟨x, ⟨hx, hy⟩, rfl⟩
  | @union _ K₁ K₂ hL hR hI ihL ihR ihI =>
    have hsup : mapComplex f (K₁ ⊔ K₂) = mapComplex f K₁ ⊔ mapComplex f K₂ := by
      apply PreAbstractSimplicialComplex.ext
      change (Finset.image f) '' (K₁.faces ∪ K₂.faces) =
        (Finset.image f) '' K₁.faces ∪ (Finset.image f) '' K₂.faces
      exact Set.image_union _ _ _
    have hinf : mapComplex f (K₁ ⊓ K₂) = mapComplex f K₁ ⊓ mapComplex f K₂ := by
      apply PreAbstractSimplicialComplex.ext
      change (Finset.image f) '' (K₁.faces ∩ K₂.faces) =
        (Finset.image f) '' K₁.faces ∩ (Finset.image f) '' K₂.faces
      exact Set.image_inter (Finset.image_injective hf)
    rw [hsup]
    refine Constructible.union ihL ihR ?_
    rwa [← hinf]

-- Cycle extraction for a 2D complete simplicial fan

def IsCycleEdge {ι : Type*} [DecidableEq ι] (L : List ι) (u w : ι) : Prop :=
  ∃ i : Fin L.length,
    ({L[i.1], L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))} : Finset ι) = {u, w}

lemma fan_2d_exists_cycle {m : ℕ} {rays : Fin m → (Fin 2 → ℝ)}
    {L : AbstractSimplicialComplex (Fin m)}
    (hfan : IsCompleteSimplicialFan rays L) :
    ∃ cyc : List (Fin m),
      cyc.Nodup ∧ 3 ≤ cyc.length ∧
      (∀ a : Fin m, a ∈ cyc) ∧
      (∀ a b : Fin m, a ≠ b → (({a, b} : Finset (Fin m)) ∈ L.faces ↔ IsCycleEdge cyc a b)) := by
  let σFun : Fin m → Fin m := fun i => (exists_unique_pos_neighbor_2d hfan i).choose
  have hσ_spec : ∀ i : Fin m,
      ({i, σFun i} : Finset (Fin m)) ∈ L.faces ∧
      0 < rays i 0 * rays (σFun i) 1 - rays i 1 * rays (σFun i) 0 :=
    fun i => (exists_unique_pos_neighbor_2d hfan i).choose_spec.1
  have hσ_uniq : ∀ (i j : Fin m),
      ({i, j} : Finset (Fin m)) ∈ L.faces →
      0 < rays i 0 * rays j 1 - rays i 1 * rays j 0 → j = σFun i :=
    fun i j h1 h2 => (exists_unique_pos_neighbor_2d hfan i).choose_spec.2 j ⟨h1, h2⟩
  let τFun : Fin m → Fin m := fun i => (exists_unique_neg_neighbor_2d hfan i).choose
  have hτ_spec : ∀ i : Fin m,
      ({i, τFun i} : Finset (Fin m)) ∈ L.faces ∧
      rays i 0 * rays (τFun i) 1 - rays i 1 * rays (τFun i) 0 < 0 :=
    fun i => (exists_unique_neg_neighbor_2d hfan i).choose_spec.1
  have hτ_uniq : ∀ (i j : Fin m),
      ({i, j} : Finset (Fin m)) ∈ L.faces →
      rays i 0 * rays j 1 - rays i 1 * rays j 0 < 0 → j = τFun i :=
    fun i j h1 h2 => (exists_unique_neg_neighbor_2d hfan i).choose_spec.2 j ⟨h1, h2⟩
  have hτ_σ : ∀ i : Fin m, τFun (σFun i) = i := by
    intro i; symm
    exact hτ_uniq (σFun i) i (by rw [Finset.pair_comm]; exact (hσ_spec i).1)
      (by have h := (hσ_spec i).2; linarith)
  have hσ_τ : ∀ i : Fin m, σFun (τFun i) = i := by
    intro i; symm
    exact hσ_uniq (τFun i) i (by rw [Finset.pair_comm]; exact (hτ_spec i).1)
      (by have h := (hτ_spec i).2; linarith)
  let σ : Equiv.Perm (Fin m) :=
    { toFun := σFun, invFun := τFun, left_inv := hτ_σ, right_inv := hσ_τ }
  have hpair_iff : ∀ a b : Fin m, a ≠ b →
      (({a, b} : Finset (Fin m)) ∈ L.faces ↔ b = σ a ∨ a = σ b) := by
    intro a b hab
    constructor
    · intro hf
      have hdet := det2_ne_zero_of_linIndep hab (hfan.1 {a, b} (Set.mem_insert_of_mem ∅ hf))
      rcases lt_or_gt_of_ne hdet with hneg | hpos
      · right; exact hσ_uniq b a (by rwa [Finset.pair_comm]) (by linarith)
      · left; exact hσ_uniq a b hf hpos
    · rintro (rfl | rfl)
      · exact (hσ_spec a).1
      · rw [Finset.pair_comm]; exact (hσ_spec b).1
  obtain ⟨f_max, _, hf_max_card⟩ := fan_exists_facet_card_eq hfan
  obtain ⟨u₀, _, _, _⟩ := Finset.card_eq_two.mp hf_max_card
  have hi_ne_σ : ∀ i : Fin m, σ i ≠ i := by
    intro i heq
    have h := (hσ_spec i).2
    change 0 < rays i 0 * rays (σ i) 1 - rays i 1 * rays (σ i) 0 at h
    rw [heq] at h; linarith
  have hi_ne_σ2 : ∀ i : Fin m, σ (σ i) ≠ i := by
    intro i heq
    have h1 := (hσ_spec i).2
    have h2 := (hσ_spec (σ i)).2
    change 0 < rays i 0 * rays (σ i) 1 - rays i 1 * rays (σ i) 0 at h1
    change 0 < rays (σ i) 0 * rays (σ (σ i)) 1 - rays (σ i) 1 * rays (σ (σ i)) 0 at h2
    rw [heq] at h2; linarith
  have hm3 : 3 ≤ m := by
    let T3 : Finset (Fin m) := {u₀, σ u₀, σ (σ u₀)}
    have h1 : u₀ ∉ ({σ u₀, σ (σ u₀)} : Finset (Fin m)) := by
      simp [(hi_ne_σ u₀).symm, (hi_ne_σ2 u₀).symm]
    have h2 : σ u₀ ∉ ({σ (σ u₀)} : Finset (Fin m)) := by
      simp [(hi_ne_σ (σ u₀)).symm]
    have hcard3 : T3.card = 3 := by
      dsimp [T3]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hle : T3.card ≤ m := (Finset.card_le_univ T3).trans (by simp)
    omega
  let Orb : Finset (Fin m) := Finset.univ.filter (fun v => ∃ k : ℕ, (σ^[k]) u₀ = v)
  have hu₀_Orb : u₀ ∈ Orb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
  have hOrb_σ : ∀ v ∈ Orb, σ v ∈ Orb := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    rcases hv.2 with ⟨k, rfl⟩
    exact ⟨Finset.mem_univ _, k + 1, Function.iterate_succ_apply' σ k u₀⟩
  have hOrb_inv : ∀ v : Fin m, σ v ∈ Orb → v ∈ Orb := by
    intro v hσv
    rw [Finset.mem_filter] at hσv ⊢
    rcases hσv.2 with ⟨k, hk⟩
    obtain ⟨a, b, hab_ne, hab_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (m + 1) => (σ^[t.1]) v) (by simp)
    have hper_v : ∃ d : ℕ, 0 < d ∧ (σ^[d]) v = v := by
      by_cases hlt : a.1 < b.1
      · refine ⟨b.1 - a.1, by omega, σ.injective.iterate a.1 ?_⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hab_eq.symm
      · have hlt' : b.1 < a.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hab_ne (Fin.ext h.symm))
        refine ⟨a.1 - b.1, by omega, σ.injective.iterate b.1 ?_⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt')]
        exact hab_eq
    obtain ⟨d, hd_pos, hd_eq⟩ := hper_v
    refine ⟨Finset.mem_univ _, (d - 1) + k, ?_⟩
    rw [Function.iterate_add_apply, hk, ← Function.iterate_succ_apply (σ : Fin m → Fin m) (d - 1) v]
    change ((σ : Fin m → Fin m)^[(d - 1) + 1]) v = v
    rw [Nat.sub_add_cancel hd_pos, hd_eq]
  have hface_split : ∀ f ∈ insert ∅ L.faces, f ⊆ Orb ∨ Disjoint f Orb := by
    intro f hf
    rw [Set.mem_insert_iff] at hf
    rcases hf with rfl | hfL
    · exact Or.inl (Finset.empty_subset Orb)
    · have hpos := Finset.card_pos.mpr (fan_face_nonempty L hfL)
      have hle := fan_face_card_le hfan (Set.mem_insert_of_mem ∅ hfL)
      have h12 : f.card = 1 ∨ f.card = 2 := by omega
      rcases h12 with hc1 | hc2
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
        by_cases hv : v ∈ Orb
        · exact Or.inl (Finset.singleton_subset_iff.mpr hv)
        · exact Or.inr (Finset.disjoint_singleton_left.mpr hv)
      · obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hc2
        have hrel := (hpair_iff u w huw).mp hfL
        rcases hrel with rfl | rfl
        · by_cases hv : u ∈ Orb
          · left; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hv; exact hOrb_σ u hv
          · right; rw [Finset.disjoint_left]; intro z hz hz_O
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hv hz_O; exact hv (hOrb_inv u hz_O)
        · by_cases hv : w ∈ Orb
          · left; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hOrb_σ w hv; exact hv
          · right; rw [Finset.disjoint_left]; intro z hz hz_O
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hv (hOrb_inv w hz_O); exact hv hz_O
  have hOrb_univ : ∀ v : Fin m, v ∈ Orb := by
    intro v₀
    by_contra hv₀_not
    let FacesS := Finset.univ.powerset.filter (fun f => f ∈ insert ∅ L.faces ∧ f ⊆ Orb)
    let FacesC := Finset.univ.powerset.filter (fun f => f ∈ insert ∅ L.faces ∧ Disjoint f Orb)
    let US : Set (Fin 2 → ℝ) := ⋃ f ∈ FacesS, (faceCone rays f : Set (Fin 2 → ℝ))
    let UC : Set (Fin 2 → ℝ) := ⋃ f ∈ FacesC, (faceCone rays f : Set (Fin 2 → ℝ))
    have hUS_closed : IsClosed US :=
      isClosed_biUnion_finset (fun f hf => isClosed_faceCone_2d hfan (Finset.mem_filter.mp hf).2.1)
    have hUC_closed : IsClosed UC :=
      isClosed_biUnion_finset (fun f hf => isClosed_faceCone_2d hfan (Finset.mem_filter.mp hf).2.1)
    have hcov_U : ∀ x : Fin 2 → ℝ, x ∈ US ∨ x ∈ UC := by
      intro x
      obtain ⟨f, hf, hmem⟩ := hfan.2.2 x
      rcases hface_split f hf with hsub | hdisj
      · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ f), hf, hsub⟩) hmem)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ f), hf, hdisj⟩) hmem)
    have hinter_U : ∀ x : Fin 2 → ℝ, x ∈ US → x ∈ UC → x = 0 := by
      intro x hxS hxC
      simp only [US, UC, Set.mem_iUnion, exists_prop] at hxS hxC
      rcases hxS with ⟨f₁, hf₁, hm₁⟩; rcases hxC with ⟨f₂, hf₂, hm₂⟩
      have hf₁' := (Finset.mem_filter.mp hf₁).2
      have hf₂' := (Finset.mem_filter.mp hf₂).2
      have hinf : x ∈ faceCone rays f₁ ⊓ faceCone rays f₂ := ⟨hm₁, hm₂⟩
      rw [hfan.2.1 f₁ hf₁'.1 f₂ hf₂'.1] at hinf
      have hempty : f₁ ∩ f₂ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hf₁'.2 hf₂'.2.symm)
      rw [hempty, mem_faceCone_empty] at hinf; exact hinf
    have hu₀_US : rays u₀ ∈ US :=
      Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Set.mem_insert_of_mem ∅ (L.singleton_mem u₀), Finset.singleton_subset_iff.mpr hu₀_Orb⟩)
        (ray_mem_faceCone rays (Finset.mem_singleton_self u₀))
    have hv₀_UC : rays v₀ ∈ UC :=
      Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Set.mem_insert_of_mem ∅ (L.singleton_mem v₀), Finset.disjoint_singleton_left.mpr hv₀_not⟩)
        (ray_mem_faceCone rays (Finset.mem_singleton_self v₀))
    have hex_pq : ∃ (p q : Fin 2 → ℝ), p ∈ US ∧ q ∈ UC ∧ p 0 * q 1 - p 1 * q 0 ≠ 0 := by
      by_cases hdet_uv : rays u₀ 0 * rays v₀ 1 - rays u₀ 1 * rays v₀ 0 ≠ 0
      · exact ⟨rays u₀, rays v₀, hu₀_US, hv₀_UC, hdet_uv⟩
      · push Not at hdet_uv
        let nU : Fin 2 → ℝ := fun k => if k = 0 then -rays u₀ 1 else rays u₀ 0
        have hnorm_u := normSq_pos_2d (fan_ray_ne_zero hfan u₀)
        have hdet_un : rays u₀ 0 * nU 1 - rays u₀ 1 * nU 0 = rays u₀ 0 ^ 2 + rays u₀ 1 ^ 2 := by
          simp [nU]; ring
        rcases hcov_U nU with hn_US | hn_UC
        · refine ⟨nU, rays v₀, hn_US, hv₀_UC, ?_⟩
          intro hdet_nv
          have hdet_nv' : -rays u₀ 1 * rays v₀ 1 - rays u₀ 0 * rays v₀ 0 = 0 := by
            simpa [nU] using hdet_nv
          have h1 : (rays u₀ 0 ^ 2 + rays u₀ 1 ^ 2) * rays v₀ 0 = 0 := by
            calc _ = -rays u₀ 0 * (-rays u₀ 1 * rays v₀ 1 - rays u₀ 0 * rays v₀ 0) -
                rays u₀ 1 * (rays u₀ 0 * rays v₀ 1 - rays u₀ 1 * rays v₀ 0) := by ring
              _ = 0 := by rw [hdet_nv', hdet_uv]; ring
          have h2 : (rays u₀ 0 ^ 2 + rays u₀ 1 ^ 2) * rays v₀ 1 = 0 := by
            calc _ = rays u₀ 0 * (rays u₀ 0 * rays v₀ 1 - rays u₀ 1 * rays v₀ 0) -
                rays u₀ 1 * (-rays u₀ 1 * rays v₀ 1 - rays u₀ 0 * rays v₀ 0) := by ring
              _ = 0 := by rw [hdet_uv, hdet_nv']; ring
          apply fan_ray_ne_zero hfan v₀
          ext k; fin_cases k
          · exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hnorm_u)
          · exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt hnorm_u)
        · exact ⟨rays u₀, nU, hu₀_US, hn_UC, by rw [hdet_un]; exact ne_of_gt hnorm_u⟩
    obtain ⟨p, q, hp_US, hq_UC, hdet_pq⟩ := hex_pq
    let seg : ℝ → (Fin 2 → ℝ) := fun t => (1 - t) • p + t • q
    have hseg_ne_zero : ∀ t : ℝ, seg t ≠ 0 := by
      intro t h0
      have h00 : (1 - t) * p 0 + t * q 0 = 0 := by simpa [seg] using congr_fun h0 0
      have h01 : (1 - t) * p 1 + t * q 1 = 0 := by simpa [seg] using congr_fun h0 1
      have h1t : (1 - t) * (p 0 * q 1 - p 1 * q 0) = 0 := by
        calc _ = ((1 - t) * p 0 + t * q 0) * q 1 - ((1 - t) * p 1 + t * q 1) * q 0 := by ring
          _ = 0 := by rw [h00, h01]; ring
      have ht : t * (p 0 * q 1 - p 1 * q 0) = 0 := by
        calc _ = p 0 * ((1 - t) * p 1 + t * q 1) - p 1 * ((1 - t) * p 0 + t * q 0) := by ring
          _ = 0 := by rw [h00, h01]; ring
      have := (mul_eq_zero.mp h1t).resolve_right hdet_pq
      have := (mul_eq_zero.mp ht).resolve_right hdet_pq
      linarith
    exact no_closed_partition_Icc (hUS_closed.preimage (by fun_prop))
      (hUC_closed.preimage (by fun_prop)) (by simpa [seg] using hp_US)
      (by simpa [seg] using hq_UC) (fun t _ => hcov_U (seg t))
      (fun t _ ⟨hA, hB⟩ => hseg_ne_zero t (hinter_U (seg t) hA hB))
  let p : ℕ → Fin m := fun k => (σ^[k]) u₀
  have hex_period : ∃ d : ℕ, 0 < d ∧ p d = u₀ := by
    obtain ⟨a, b, hab_ne, hab_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (m + 1) => p k.1) (by simp)
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this b a hab_ne.symm hab_eq.symm (lt_of_le_of_ne (not_lt.mp hlt)
        (fun h => hab_ne (Fin.ext h.symm)))
    refine ⟨b.1 - a.1, by omega, σ.injective.iterate a.1 ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
    exact hab_eq.symm
  let m₀ : ℕ := Nat.find hex_period
  have hm₀_pos : 0 < m₀ := (Nat.find_spec hex_period).1
  have hm₀_per : p m₀ = u₀ := (Nat.find_spec hex_period).2
  have hm₀_min : ∀ k : ℕ, 0 < k → k < m₀ → p k ≠ u₀ :=
    fun k hk1 hk2 hpk => Nat.find_min hex_period hk2 ⟨hk1, hpk⟩
  have hp_inj : ∀ a < m₀, ∀ b < m₀, p a = p b → a = b := by
    intro a ha b hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hper : p (b - a) = u₀ := σ.injective.iterate a (by
      dsimp [p]; rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]; exact hab.symm)
    exact hm₀_min (b - a) (by omega) (by omega) hper
  have hp_mod : ∀ k : ℕ, p k = p (k % m₀) := by
    intro k
    have hdiv : k = m₀ * (k / m₀) + k % m₀ := (Nat.div_add_mod k m₀).symm
    conv_lhs => rw [hdiv, add_comm]
    dsimp [p]; rw [Function.iterate_add_apply]
    have hmult : ∀ q : ℕ, (σ^[m₀ * q]) u₀ = u₀ := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]; exact hm₀_per
    rw [hmult (k / m₀)]
  have hp_surj : ∀ v : Fin m, ∃ i < m₀, p i = v := by
    intro v
    obtain ⟨_, k, rfl⟩ := Finset.mem_filter.mp (hOrb_univ v)
    exact ⟨k % m₀, Nat.mod_lt k hm₀_pos, (hp_mod k).symm⟩
  have hm₀_eq : m₀ = m := by
    have himg : (Finset.range m₀).image p = Finset.univ := by
      ext v; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]; exact hp_surj v
    have hcard := congr_arg Finset.card himg
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hp_inj a (Finset.mem_range.mp ha)
      b (Finset.mem_range.mp hb) h), Finset.card_range, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hm₀_ge3 : 3 ≤ m₀ := by omega
  let cyc : List (Fin m) := (List.range m₀).map p
  have hcyc_len : cyc.length = m₀ := by simp [cyc]
  have hcyc_get : ∀ (i : ℕ) (hi : i < cyc.length), cyc[i] = p i := by
    intro i hi; simp [cyc]
  refine ⟨cyc, ?_, by omega, ?_, ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro i j h
    have hi : i.1 < m₀ := by omega
    have hj : j.1 < m₀ := by omega
    have h' : p i.1 = p j.1 := by simpa [cyc] using h
    exact Fin.ext (hp_inj i.1 hi j.1 hj h')
  · intro a
    obtain ⟨i, hi, rfl⟩ := hp_surj a
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  · intro a b hab
    rw [hpair_iff a b hab]
    constructor
    · rintro (rfl | rfl)
      · obtain ⟨i, hi, rfl⟩ := hp_surj a
        refine ⟨⟨i, by omega⟩, ?_⟩
        simp only [hcyc_get]
        have hstep : p ((i + 1) % cyc.length) = σ (p i) := by
          rw [hcyc_len, ← hp_mod (i + 1)]
          exact Function.iterate_succ_apply' σ i u₀
        rw [hstep]
      · obtain ⟨i, hi, rfl⟩ := hp_surj b
        refine ⟨⟨i, by omega⟩, ?_⟩
        simp only [hcyc_get]
        have hstep : p ((i + 1) % cyc.length) = σ (p i) := by
          rw [hcyc_len, ← hp_mod (i + 1)]
          exact Function.iterate_succ_apply' σ i u₀
        rw [hstep, Finset.pair_comm]
    · rintro ⟨i, hi_eq⟩
      simp only [hcyc_get] at hi_eq
      have hstep : p ((i.1 + 1) % cyc.length) = σ (p i.1) := by
        have hmod : (i.1 + 1) % cyc.length = (i.1 + 1) % m₀ := congr_arg ((i.1 + 1) % ·) hcyc_len
        rw [hmod, ← hp_mod (i.1 + 1)]
        exact Function.iterate_succ_apply' σ i.1 u₀
      rw [hstep] at hi_eq
      have ha : a ∈ ({p i.1, σ (p i.1)} : Finset (Fin m)) := by rw [hi_eq]; simp
      have hb : b ∈ ({p i.1, σ (p i.1)} : Finset (Fin m)) := by rw [hi_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl
      · rcases hb with h | h
        · exact absurd h.symm hab
        · exact Or.inl h
      · rcases hb with h | h
        · exact Or.inr (by rw [h])
        · exact absurd h.symm hab

-- Link complex at a vertex v in a 3D complete simplicial fan

def linkComplex {r : ℕ} (K : AbstractSimplicialComplex (Fin r)) (v : Fin r) :
    PreAbstractSimplicialComplex (Fin r) where
  faces := {f : Finset (Fin r) | f.Nonempty ∧ v ∉ f ∧ insert v f ∈ K.faces}
  isRelLowerSet_faces := by
    rintro f ⟨hne, hnv, hmem⟩
    refine ⟨hne, fun g hgf hgne => ?_⟩
    exact ⟨hgne, fun hv => hnv (hgf hv),
      (K.isRelLowerSet_faces hmem).2 (Finset.insert_subset_insert v hgf) (Finset.insert_nonempty v g)⟩

lemma fan_3d_link_properties {r : ℕ} {rays : Fin r → (Fin 3 → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : IsCompleteSimplicialFan rays K) (v : Fin r) :
    Constructible 2 (linkComplex K v) ∧
    ∃ cyc : List (Fin r),
      cyc.Nodup ∧ 3 ≤ cyc.length ∧ v ∉ cyc ∧
      (∀ u : Fin r, u ∈ cyc ↔ u ≠ v ∧ ({v, u} : Finset (Fin r)) ∈ K.faces) ∧
      (∀ u w : Fin r, u ≠ w → (({v, u, w} : Finset (Fin r)) ∈ K.faces ∧ v ≠ u ∧ v ≠ w ↔
        IsCycleEdge cyc u w)) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_send_e2 (rays v) (fan_ray_ne_zero hfan v)
  let rays' : Fin r → (Fin 3 → ℝ) := fun i => e (rays i)
  have hfan' : IsCompleteSimplicialFan rays' K := isCompleteSimplicialFan_comp_linearEquiv hfan e
  have hv_e2 : rays' v = e2Vec := he
  let nbrs : Finset (Fin r) := Finset.univ.filter (fun u => u ≠ v ∧ ({v, u} : Finset (Fin r)) ∈ K.faces)
  let m : ℕ := nbrs.card
  let eqv' : Fin m ≃ ↥nbrs := (Fintype.equivFinOfCardEq (Fintype.card_coe nbrs)).symm
  let toOrig : Fin m → Fin r := fun a => (eqv' a).1
  have htoOrig_inj : Function.Injective toOrig :=
    Subtype.val_injective.comp eqv'.injective
  have htoOrig_mem : ∀ a : Fin m, toOrig a ≠ v ∧ ({v, toOrig a} : Finset (Fin r)) ∈ K.faces :=
    fun a => (Finset.mem_filter.mp (eqv' a).2).2
  let proj : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x k => x k.castSucc
      map_add' := fun x y => by ext k; rfl
      map_smul' := fun c x => by ext k; rfl }
  have hproj_v : proj (rays' v) = 0 := by
    rw [hv_e2]; ext k; fin_cases k <;> simp [proj, e2Vec]
  let rays2 : Fin m → (Fin 2 → ℝ) := fun a => proj (rays' (toOrig a))
  let L : AbstractSimplicialComplex (Fin m) :=
    { faces := {f : Finset (Fin m) | f.Nonempty ∧ insert v (f.image toOrig) ∈ K.faces}
      isRelLowerSet_faces := by
        rintro f ⟨hne, hmem⟩
        refine ⟨hne, fun g hgf hgne => ?_⟩
        exact ⟨hgne, (K.isRelLowerSet_faces hmem).2
          (Finset.insert_subset_insert v (Finset.image_subset_image hgf))
          (Finset.insert_nonempty v _)⟩
      singleton_mem := fun a => by
        refine ⟨Finset.singleton_nonempty a, ?_⟩
        simpa using (htoOrig_mem a).2 }
  have hv_not_img : ∀ f : Finset (Fin m), v ∉ f.image toOrig := by
    intro f hv
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hv
    exact (htoOrig_mem a).1 ha
  have hface_insert_in : ∀ f ∈ insert ∅ L.faces, insert v (f.image toOrig) ∈ insert ∅ K.faces := by
    intro f hf
    rw [Set.mem_insert_iff] at hf
    rcases hf with rfl | hfL
    · simp only [Finset.image_empty]
      exact Set.mem_insert_of_mem ∅ (K.singleton_mem v)
    · exact Set.mem_insert_of_mem ∅ hfL.2
  have hfan2 : IsCompleteSimplicialFan rays2 L := by
    refine ⟨?_, ?_, ?_⟩
    · -- Linear independence
      intro f hf
      have hli3 := hfan'.1 (insert v (f.image toOrig)) (hface_insert_in f hf)
      rw [Fintype.linearIndependent_iff] at hli3 ⊢
      intro coef hsum a
      let g : ↥(insert v (f.image toOrig)) → ℝ := fun z =>
        if hz : z.1 = v then
          -(∑ b : ↥f, coef b * (rays' (toOrig b.1) 2))
        else
          if hb : ∃ b : ↥f, toOrig b.1 = z.1 then coef hb.choose else 0
      have hg_sum : ∑ z : ↥(insert v (f.image toOrig)), g z • rays' z.1 = 0 := by
        have hsum_ins : ∑ z : ↥(insert v (f.image toOrig)), g z • rays' z.1 =
            (-(∑ b : ↥f, coef b * rays' (toOrig b.1) 2)) • rays' v +
            ∑ b : ↥f, coef b • rays' (toOrig b.1) := by
          have h1 : ∑ z : ↥(insert v (f.image toOrig)), g z • rays' z.1 =
              ∑ z ∈ insert v (f.image toOrig),
                (if hz : z ∈ insert v (f.image toOrig) then g ⟨z, hz⟩ • rays' z else 0) := by
            rw [← Finset.sum_attach (insert v (f.image toOrig))]
            change ∑ z ∈ (insert v (f.image toOrig)).attach, g z • rays' z.1 = _
            refine Finset.sum_congr rfl (fun z _ => by simp [z.2])
          rw [h1, Finset.sum_insert (hv_not_img f)]
          congr 1
          · simp [g]
          · rw [Finset.sum_image (fun x _ y _ hxy => htoOrig_inj hxy)]
            rw [← Finset.sum_attach f]
            change _ = ∑ b ∈ f.attach, coef b • rays' (toOrig b.1)
            refine Finset.sum_congr rfl (fun b _ => ?_)
            have hmem_ins : toOrig b.1 ∈ insert v (f.image toOrig) :=
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem toOrig b.2)
            rw [dif_pos hmem_ins]
            have hne : toOrig b.1 ≠ v := (htoOrig_mem b.1).1
            have hex : ∃ b' : ↥f, toOrig b'.1 = toOrig b.1 := ⟨b, rfl⟩
            have hch : hex.choose = b := Subtype.ext (htoOrig_inj hex.choose_spec)
            dsimp only [g]
            rw [dif_neg hne, dif_pos hex, hch]
        rw [hsum_ins]
        ext k
        fin_cases k
        · have hk0 := congr_fun hsum 0
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            rays2, proj, LinearMap.coe_mk, AddHom.coe_mk, Fin.castSucc_zero] at hk0
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply]
          have h0 : rays' v 0 = 0 := by rw [hv_e2]; rfl
          change (-(∑ b : ↥f, coef b * rays' (toOrig b.1) 2)) * rays' v 0 +
            ∑ b : ↥f, coef b * rays' (toOrig b.1) 0 = 0
          rw [h0, mul_zero, zero_add]
          exact hk0
        · have hk1 := congr_fun hsum 1
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            rays2, proj, LinearMap.coe_mk, AddHom.coe_mk, Fin.castSucc_one] at hk1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply]
          have h1 : rays' v 1 = 0 := by rw [hv_e2]; rfl
          change (-(∑ b : ↥f, coef b * rays' (toOrig b.1) 2)) * rays' v 1 +
            ∑ b : ↥f, coef b * rays' (toOrig b.1) 1 = 0
          rw [h1, mul_zero, zero_add]
          exact hk1
        · simp [hv_e2, e2Vec]
      have hga := hli3 g hg_sum ⟨toOrig a.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem toOrig a.2)⟩
      have hne : toOrig a.1 ≠ v := (htoOrig_mem a.1).1
      have hex : ∃ b : ↥f, toOrig b.1 = toOrig a.1 := ⟨a, rfl⟩
      have hch : hex.choose = a := Subtype.ext (htoOrig_inj hex.choose_spec)
      dsimp only [g] at hga
      rw [dif_neg hne, dif_pos hex, hch] at hga
      exact hga
    · -- Cone intersection
      intro f₁ hf₁ f₂ hf₂
      apply le_antisymm
      · intro y ⟨hy1, hy2⟩
        change y ∈ faceCone rays2 f₁ at hy1
        change y ∈ faceCone rays2 f₂ at hy2
        rw [mem_faceCone_iff] at hy1 hy2
        rcases hy1 with ⟨c₁, hc₁, hsum₁⟩
        rcases hy2 with ⟨c₂, hc₂, hsum₂⟩
        let x₁ : Fin 3 → ℝ := ∑ a ∈ f₁, c₁ a • rays' (toOrig a)
        let x₂ : Fin 3 → ℝ := ∑ a ∈ f₂, c₂ a • rays' (toOrig a)
        have hpx1 : proj x₁ = y := by
          dsimp only [x₁]; rw [map_sum]; simp only [map_smul]; exact hsum₁
        have hpx2 : proj x₂ = y := by
          dsimp only [x₂]; rw [map_sum]; simp only [map_smul]; exact hsum₂
        let t₁ : ℝ := max 0 (x₂ 2 - x₁ 2)
        let t₂ : ℝ := max 0 (x₁ 2 - x₂ 2)
        have ht1 : 0 ≤ t₁ := le_max_left _ _
        have ht2 : 0 ≤ t₂ := le_max_left _ _
        have hz_eq : x₁ + t₁ • rays' v = x₂ + t₂ • rays' v := by
          ext k; fin_cases k
          · have h0 := congr_fun (hpx1.trans hpx2.symm) 0
            simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Fin.castSucc_zero] at h0
            simp [hv_e2, e2Vec, h0]
          · have h1 := congr_fun (hpx1.trans hpx2.symm) 1
            simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Fin.castSucc_one] at h1
            simp [hv_e2, e2Vec, h1]
          · change x₁ 2 + t₁ * (rays' v 2) = x₂ 2 + t₂ * (rays' v 2)
            rw [hv_e2]
            have he22 : e2Vec 2 = 1 := rfl
            rw [he22, mul_one, mul_one]
            dsimp only [t₁, t₂]
            rcases le_total (x₁ 2) (x₂ 2) with h | h
            · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
            · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        let z : Fin 3 → ℝ := x₁ + t₁ • rays' v
        have hz1 : z ∈ faceCone rays' (insert v (f₁.image toOrig)) := by
          rw [mem_faceCone_iff]
          refine ⟨fun i => if i = v then t₁ else if h : ∃ a ∈ f₁, toOrig a = i then c₁ h.choose else 0,
            ?_, ?_⟩
          · intro i hi
            by_cases hiv : i = v
            · simp [hiv, ht1]
            · simp only [hiv, ↓reduceIte]
              split_ifs with h
              · exact hc₁ _ h.choose_spec.1
              · exact le_rfl
          · rw [Finset.sum_insert (hv_not_img f₁)]
            simp only [↓reduceIte]
            rw [add_comm]
            congr 1
            rw [Finset.sum_image (fun a _ b _ h => htoOrig_inj h)]
            refine Finset.sum_congr rfl (fun a ha => ?_)
            have hne : toOrig a ≠ v := (htoOrig_mem a).1
            have hex : ∃ b ∈ f₁, toOrig b = toOrig a := ⟨a, ha, rfl⟩
            have hch : hex.choose = a := htoOrig_inj hex.choose_spec.2
            simp [hne, hex, hch]
        have hz2 : z ∈ faceCone rays' (insert v (f₂.image toOrig)) := by
          rw [show z = x₂ + t₂ • rays' v from hz_eq, mem_faceCone_iff]
          refine ⟨fun i => if i = v then t₂ else if h : ∃ a ∈ f₂, toOrig a = i then c₂ h.choose else 0,
            ?_, ?_⟩
          · intro i hi
            by_cases hiv : i = v
            · simp [hiv, ht2]
            · simp only [hiv, ↓reduceIte]
              split_ifs with h
              · exact hc₂ _ h.choose_spec.1
              · exact le_rfl
          · rw [Finset.sum_insert (hv_not_img f₂)]
            simp only [↓reduceIte]
            rw [add_comm]
            congr 1
            rw [Finset.sum_image (fun a _ b _ h => htoOrig_inj h)]
            refine Finset.sum_congr rfl (fun a ha => ?_)
            have hne : toOrig a ≠ v := (htoOrig_mem a).1
            have hex : ∃ b ∈ f₂, toOrig b = toOrig a := ⟨a, ha, rfl⟩
            have hch : hex.choose = a := htoOrig_inj hex.choose_spec.2
            simp [hne, hex, hch]
        have hz_inter : z ∈ faceCone rays' (insert v (f₁.image toOrig)) ⊓
            faceCone rays' (insert v (f₂.image toOrig)) := ⟨hz1, hz2⟩
        rw [hfan'.2.1 _ (hface_insert_in f₁ hf₁) _ (hface_insert_in f₂ hf₂)] at hz_inter
        have hinter_eq : insert v (f₁.image toOrig) ∩ insert v (f₂.image toOrig) =
            insert v ((f₁ ∩ f₂).image toOrig) := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨hi | ⟨a, ha, rfl⟩, hj | ⟨b, hb, hba⟩⟩
            · exact Or.inl hi
            · exact Or.inl hi
            · exact Or.inl hj
            · right; exact ⟨a, ⟨ha, by rwa [← htoOrig_inj hba]⟩, rfl⟩
          · rintro (hi | ⟨a, ⟨ha1, ha2⟩, rfl⟩)
            · exact ⟨Or.inl hi, Or.inl hi⟩
            · exact ⟨Or.inr ⟨a, ha1, rfl⟩, Or.inr ⟨a, ha2, rfl⟩⟩
        rw [hinter_eq, mem_faceCone_iff] at hz_inter
        rcases hz_inter with ⟨d, hd, hsum_d⟩
        rw [mem_faceCone_iff]
        refine ⟨fun a => d (toOrig a), fun a ha => hd (toOrig a) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem toOrig ha)), ?_⟩
        have hpy : proj z = y := by
          dsimp only [z]
          rw [map_add, map_smul, hproj_v, smul_zero, add_zero, hpx1]
        rw [← hpy, ← hsum_d, Finset.sum_insert (hv_not_img (f₁ ∩ f₂)),
          map_add, map_smul, hproj_v, smul_zero, zero_add,
          Finset.sum_image (fun a _ b _ h => htoOrig_inj h), map_sum]
        simp only [map_smul]; rfl
      · intro y hy
        rw [mem_faceCone_iff] at hy
        rcases hy with ⟨c, hc, rfl⟩
        refine ⟨?_, ?_⟩
        · change (∑ i ∈ f₁ ∩ f₂, c i • rays2 i) ∈ faceCone rays2 f₁
          rw [mem_faceCone_iff]
          refine ⟨fun a => if a ∈ f₁ ∩ f₂ then c a else 0, ?_, ?_⟩
          · intro a _; dsimp only; split_ifs with ha; exact hc a ha; exact le_rfl
          · rw [← Finset.sum_subset Finset.inter_subset_left]
            · exact Finset.sum_congr rfl (fun a ha => by simp [ha])
            · intro a _ ha; simp [ha]
        · change (∑ i ∈ f₁ ∩ f₂, c i • rays2 i) ∈ faceCone rays2 f₂
          rw [mem_faceCone_iff]
          refine ⟨fun a => if a ∈ f₁ ∩ f₂ then c a else 0, ?_, ?_⟩
          · intro a _; dsimp only; split_ifs with ha; exact hc a ha; exact le_rfl
          · rw [← Finset.sum_subset Finset.inter_subset_right]
            · exact Finset.sum_congr rfl (fun a ha => by simp [ha])
            · intro a _ ha; simp [ha]
    · -- Completeness
      intro y
      let BadFaces := Finset.univ.powerset.filter (fun g => g ∈ insert ∅ K.faces ∧ v ∉ g)
      let BadSet : Set (Fin 3 → ℝ) := ⋃ g ∈ BadFaces, (faceCone rays' g : Set (Fin 3 → ℝ))
      have hBad_closed : IsClosed BadSet :=
        isClosed_biUnion_finset (fun g hg => isClosed_faceCone_3d hfan' (Finset.mem_filter.mp hg).2.1)
      have hv_not_Bad : rays' v ∉ BadSet := by
        simp only [BadSet, Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro g hg
        have hg' := (Finset.mem_filter.mp hg).2
        exact fan_ray_notMem_other_cone hfan' v hg'.1 hg'.2
      let yLift : Fin 3 → ℝ := fun k => if k = 0 then y 0 else if k = 1 then y 1 else 0
      let γ : ℝ → (Fin 3 → ℝ) := fun t => rays' v + t • yLift
      have hopen : IsOpen (γ ⁻¹' BadSetᶜ) := hBad_closed.isOpen_compl.preimage (by fun_prop)
      have h0 : (0 : ℝ) ∈ γ ⁻¹' BadSetᶜ := by simpa [γ] using hv_not_Bad
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
      let t₀ : ℝ := δ / 2
      have ht₀ : 0 < t₀ := half_pos hδ
      have ht₀_not_Bad : γ t₀ ∉ BadSet := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀]; dsimp [t₀]; linarith)
      obtain ⟨g, hg_in, hg_mem⟩ := hfan'.2.2 (γ t₀)
      have hv_in_g : v ∈ g := by
        by_contra hnv
        exact ht₀_not_Bad (Set.mem_biUnion (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ g), hg_in, hnv⟩) hg_mem)
      have hg_K : g ∈ K.faces := by
        rw [Set.mem_insert_iff] at hg_in
        rcases hg_in with rfl | hK
        · exact absurd hv_in_g (Finset.notMem_empty v)
        · exact hK
      have hsub_nbrs : ∀ u ∈ g.erase v, u ∈ nbrs := by
        intro u hu
        rw [Finset.mem_erase] at hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.1, ?_⟩
        refine (K.isRelLowerSet_faces hg_K).2 ?_ ⟨v, by simp⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hv_in_g
        · exact hu.2
      let f : Finset (Fin m) := (g.erase v).attach.image (fun z => eqv'.symm ⟨z.1, hsub_nbrs z.1 z.2⟩)
      have hf_img : f.image toOrig = g.erase v := by
        ext u
        simp only [f, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          change (eqv' (eqv'.symm ⟨w, hsub_nbrs w hw⟩)).1 ∈ g.erase v
          simpa using hw
        · intro hu
          refine ⟨eqv'.symm ⟨u, hsub_nbrs u hu⟩, ⟨u, hu, rfl⟩, ?_⟩
          change (eqv' (eqv'.symm ⟨u, hsub_nbrs u hu⟩)).1 = u
          simp
      have hf_in : f ∈ insert ∅ L.faces := by
        by_cases hfne : f.Nonempty
        · refine Set.mem_insert_of_mem ∅ ⟨hfne, ?_⟩
          rw [hf_img, Finset.insert_erase hv_in_g]; exact hg_K
        · rw [Finset.not_nonempty_iff_eq_empty.mp hfne]; exact Set.mem_insert ∅ _
      refine ⟨f, hf_in, ?_⟩
      rw [mem_faceCone_iff] at hg_mem ⊢
      rcases hg_mem with ⟨c, hc, hsum⟩
      refine ⟨fun a => c (toOrig a) / t₀, fun a ha => div_nonneg (hc _ (by
        have : toOrig a ∈ g.erase v := by rw [← hf_img]; exact Finset.mem_image_of_mem toOrig ha
        exact Finset.mem_of_mem_erase this)) ht₀.le, ?_⟩
      have hpg : proj (γ t₀) = t₀ • y := by
        ext k; fin_cases k <;> simp [γ, proj, hv_e2, e2Vec, yLift]
      have hproj_sum : ∑ a ∈ f, c (toOrig a) • rays2 a = t₀ • y := by
        rw [← hpg, ← hsum, ← Finset.insert_erase hv_in_g,
          Finset.sum_insert (Finset.notMem_erase v g), map_add, map_smul, hproj_v, smul_zero, zero_add,
          ← hf_img, Finset.sum_image (fun a _ b _ h => htoOrig_inj h), map_sum]
        simp only [map_smul]; rfl
      have hdiv : t₀⁻¹ • (∑ a ∈ f, c (toOrig a) • rays2 a) = y := by
        rw [hproj_sum, smul_smul, inv_mul_cancel₀ (ne_of_gt ht₀), one_smul]
      rw [← hdiv, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      dsimp only
      rw [smul_smul, div_eq_inv_mul]
  -- Extract Constructible 2 and simple cycle from hfan2
  have hL_const : Constructible 2 L.toPreAbstractSimplicialComplex := case_d_eq_two m rays2 L hfan2
  have hmap_const : Constructible 2 (mapComplex toOrig L.toPreAbstractSimplicialComplex) :=
    constructible_map_inj htoOrig_inj hL_const
  have hlink_eq : (mapComplex toOrig L.toPreAbstractSimplicialComplex).faces = (linkComplex K v).faces := by
    ext s
    simp only [mapComplex, linkComplex, Set.mem_image, Set.mem_ofPred]
    constructor
    · rintro ⟨f, ⟨hfne, hmem⟩, rfl⟩
      exact ⟨hfne.image toOrig, hv_not_img f, hmem⟩
    · rintro ⟨hsne, hnv, hmem⟩
      have hsub : ∀ u ∈ s, u ∈ nbrs := by
        intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun h => hnv (h ▸ hu), ?_⟩
        refine (K.isRelLowerSet_faces hmem).2 ?_ ⟨v, by simp⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzv | hzu
        · rw [hzv]; exact Finset.mem_insert_self v s
        · rw [hzu]; exact Finset.mem_insert_of_mem hu
      let f : Finset (Fin m) := s.attach.image (fun z => eqv'.symm ⟨z.1, hsub z.1 z.2⟩)
      have hf_img : f.image toOrig = s := by
        ext u
        simp only [f, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          change (eqv' (eqv'.symm ⟨w, hsub w hw⟩)).1 ∈ s; simpa using hw
        · intro hu
          refine ⟨eqv'.symm ⟨u, hsub u hu⟩, ⟨u, hu, rfl⟩, ?_⟩
          change (eqv' (eqv'.symm ⟨u, hsub u hu⟩)).1 = u; simp
      refine ⟨f, ⟨?_, by rwa [hf_img]⟩, hf_img⟩
      obtain ⟨u, hu⟩ := hsne
      exact ⟨eqv'.symm ⟨u, hsub u hu⟩, Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩⟩
  refine ⟨constructible_congr rfl hlink_eq hmap_const, ?_⟩
  obtain ⟨cyc2, hcyc2_nd, hcyc2_len, hcyc2_all, hcyc2_edge⟩ := fan_2d_exists_cycle hfan2
  refine ⟨cyc2.map toOrig, hcyc2_nd.map htoOrig_inj, by simpa using hcyc2_len, ?_, ?_, ?_⟩
  · intro hv_mem
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hv_mem
    exact (htoOrig_mem a).1 ha
  · intro u
    constructor
    · intro hu
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
      exact htoOrig_mem a
    · rintro ⟨hne, hmem⟩
      have hun : u ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne, hmem⟩
      exact List.mem_map.mpr ⟨eqv'.symm ⟨u, hun⟩, hcyc2_all _, by
        change (eqv' (eqv'.symm ⟨u, hun⟩)).1 = u; simp⟩
  · intro u w huw
    constructor
    · rintro ⟨hmem, hvu, hvw⟩
      have hu_n : u ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu.symm,
        (K.isRelLowerSet_faces hmem).2 (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto) ⟨v, by simp⟩⟩
      have hw_n : w ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw.symm,
        (K.isRelLowerSet_faces hmem).2 (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto) ⟨v, by simp⟩⟩
      let a := eqv'.symm ⟨u, hu_n⟩
      let b := eqv'.symm ⟨w, hw_n⟩
      have ha_eq : toOrig a = u := by change (eqv' (eqv'.symm ⟨u, hu_n⟩)).1 = u; simp
      have hb_eq : toOrig b = w := by change (eqv' (eqv'.symm ⟨w, hw_n⟩)).1 = w; simp
      have hab : a ≠ b := fun h => huw (by rw [← ha_eq, ← hb_eq, h])
      have hab_L : ({a, b} : Finset (Fin m)) ∈ L.faces := by
        refine ⟨⟨a, by simp⟩, ?_⟩
        have himg : ({a, b} : Finset (Fin m)).image toOrig = {u, w} := by
          ext z; simp [ha_eq, hb_eq]
        rw [himg]; exact hmem
      obtain ⟨i, hi⟩ := (hcyc2_edge a b hab).mp hab_L
      refine ⟨⟨i.1, by simp [i.2]⟩, ?_⟩
      have hlen : (cyc2.map toOrig).length = cyc2.length := List.length_map _
      have h1 : (cyc2.map toOrig)[i.1]'(by simp [i.2]) = toOrig cyc2[i.1] := List.getElem_map _
      have h2 : (cyc2.map toOrig)[(i.1 + 1) % (cyc2.map toOrig).length]'(Nat.mod_lt _ (by omega)) =
          toOrig (cyc2[(i.1 + 1) % cyc2.length]'(Nat.mod_lt _ (by omega))) := by
        simp only [List.getElem_map, hlen]
      rw [h1, h2]
      have himg2 := congr_arg (Finset.image toOrig) hi
      simpa [Finset.image_insert, Finset.image_singleton, ha_eq, hb_eq] using himg2
    · rintro ⟨i, hi⟩
      have hlen : (cyc2.map toOrig).length = cyc2.length := List.length_map _
      have hi' : i.1 < cyc2.length := by omega
      let a := cyc2[i.1]'hi'
      let b := cyc2[(i.1 + 1) % cyc2.length]'(Nat.mod_lt _ (by omega))
      have hpair : ({toOrig a, toOrig b} : Finset (Fin r)) = {u, w} := by
        have h1 : (cyc2.map toOrig)[i.1]'i.2 = toOrig a := List.getElem_map _
        have h2 : (cyc2.map toOrig)[(i.1 + 1) % (cyc2.map toOrig).length]'(Nat.mod_lt _ (by omega)) =
            toOrig b := by simp only [List.getElem_map, hlen, b]
        rwa [← h1, ← h2]
      have hab : a ≠ b := by
        intro heq
        rw [heq, Finset.pair_eq_singleton] at hpair
        have hc := congr_arg Finset.card hpair
        rw [Finset.card_singleton, Finset.card_pair huw] at hc; omega
      have hab_L : ({a, b} : Finset (Fin m)) ∈ L.faces :=
        (hcyc2_edge a b hab).mpr ⟨⟨i.1, hi'⟩, rfl⟩
      have himg : ({a, b} : Finset (Fin m)).image toOrig = {u, w} := by
        simpa [Finset.image_insert, Finset.image_singleton] using hpair
      have hmem : ({v, u, w} : Finset (Fin r)) ∈ K.faces := by
        have := hab_L.2
        rwa [himg] at this
      have hvu : v ≠ u := by
        intro heq
        have hu_in : u ∈ ({toOrig a, toOrig b} : Finset (Fin r)) := by rw [hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with h | h
        · exact (htoOrig_mem a).1 (h.symm.trans heq.symm)
        · exact (htoOrig_mem b).1 (h.symm.trans heq.symm)
      have hvw : v ≠ w := by
        intro heq
        have hw_in : w ∈ ({toOrig a, toOrig b} : Finset (Fin r)) := by rw [hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with h | h
        · exact (htoOrig_mem a).1 (h.symm.trans heq.symm)
        · exact (htoOrig_mem b).1 (h.symm.trans heq.symm)
      exact ⟨hmem, hvu, hvw⟩

-- ============================================================================
-- Section 2: Triangles, Edges, Dual Connectivity, and Euler's Formula in R^3
-- ============================================================================

noncomputable def fanTriangles {r : ℕ} (K : AbstractSimplicialComplex (Fin r)) : Finset (Finset (Fin r)) :=
  Finset.univ.powerset.filter (fun T => T ∈ K.faces ∧ T.card = 3)

noncomputable def fanEdges {r : ℕ} (K : AbstractSimplicialComplex (Fin r)) : Finset (Finset (Fin r)) :=
  Finset.univ.powerset.filter (fun e => e ∈ K.faces ∧ e.card = 2)

lemma fan_3d_euler_2r_eq_F_add_4 {r : ℕ} {rays : Fin r → (Fin 3 → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : IsCompleteSimplicialFan rays K) :
    2 * r = (fanTriangles K).card + 4 := by
  -- Pick a single generic vector x avoiding all 2D subspaces span {rays i, rays j}
  let Pairs : Finset (Fin r × Fin r) := Finset.univ
  let S : Finset (Submodule ℝ (Fin 3 → ℝ)) :=
    Pairs.image (fun p => Submodule.span ℝ ({rays p.1, rays p.2} : Set (Fin 3 → ℝ)))
  have hS_proper : ∀ W ∈ S, W ≠ ⊤ := by
    intro W hW htop
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hW
    have hle : Module.finrank ℝ (Submodule.span ℝ ({rays i, rays j} : Set (Fin 3 → ℝ))) ≤ 2 := by
      have hset : ({rays i, rays j} : Set (Fin 3 → ℝ)) = Set.range ![rays i, rays j] := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        tauto
      rw [hset]
      exact (finrank_range_le_card _).trans (by simp)
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle
    omega
  obtain ⟨x, hx_avoid⟩ := exists_notMem_finset_proper_subspaces S hS_proper
  have hx_not_span : ∀ (y : Fin 3 → ℝ), (y = x ∨ y = -x) →
      ∀ (i j : Fin r), y ∉ Submodule.span ℝ ({rays i, rays j} : Set (Fin 3 → ℝ)) := by
    intro y hy i j hmem
    have hW : Submodule.span ℝ ({rays i, rays j} : Set (Fin 3 → ℝ)) ∈ S :=
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
    rcases hy with rfl | rfl
    · exact hx_avoid _ hW hmem
    · exact hx_avoid _ hW (by simpa using Submodule.neg_mem _ hmem)
  have hx_not_small : ∀ (y : Fin 3 → ℝ), (y = x ∨ y = -x) →
      ∀ f : Finset (Fin r), f.card ≤ 2 → y ∉ faceCone rays f := by
    intro y hy f hcard hmem
    rw [mem_faceCone_iff] at hmem
    rcases hmem with ⟨c, _, hsum⟩
    have hcases : f.card = 0 ∨ f.card = 1 ∨ f.card = 2 := by omega
    rcases hcases with hc0 | hc1 | hc2
    · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hsum
      obtain ⟨T, _, hTcard⟩ := fan_exists_facet_card_eq hfan
      obtain ⟨a, _, _, _, _, _, _⟩ := Finset.card_eq_three.mp hTcard
      exact hx_not_span y hy a a (by rw [← hsum]; exact Submodule.zero_mem _)
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
      apply hx_not_span y hy i i
      rw [← hsum, Finset.sum_singleton]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc2
      apply hx_not_span y hy i j
      rw [← hsum, Finset.sum_pair hij]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  -- Unique 3-face containing y for y in {x, -x}
  have huniq_cone : ∀ (y : Fin 3 → ℝ), (y = x ∨ y = -x) →
      ∃! T ∈ fanTriangles K, y ∈ faceCone rays T := by
    intro y hy
    obtain ⟨f, hf_in, hf_mem⟩ := hfan.2.2 y
    have hcard : f.card = 3 := by
      have hle := fan_face_card_le hfan hf_in
      by_contra hne
      exact hx_not_small y hy f (by omega) hf_mem
    have hf_K : f ∈ K.faces := by
      rw [Set.mem_insert_iff] at hf_in
      rcases hf_in with rfl | hK
      · simp at hcard
      · exact hK
    have hf_T : f ∈ fanTriangles K :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ f), hf_K, hcard⟩
    refine ⟨f, ⟨hf_T, hf_mem⟩, ?_⟩
    rintro T ⟨hT_T, hT_mem⟩
    by_contra hne
    have hT_K := (Finset.mem_filter.mp hT_T).2.1
    have hT_c := (Finset.mem_filter.mp hT_T).2.2
    have hinf : y ∈ faceCone rays T ⊓ faceCone rays f := ⟨hT_mem, hf_mem⟩
    rw [hfan.2.1 T (Set.mem_insert_of_mem ∅ hT_K) f (Set.mem_insert_of_mem ∅ hf_K)] at hinf
    have hlt : (T ∩ f).card ≤ 2 := by
      have hsub : T ∩ f ⊆ T := Finset.inter_subset_left
      have hne_sub : T ∩ f ≠ T := by
        intro heq
        have hTf : T ⊆ f := Finset.inter_eq_left.mp heq
        exact hne (Finset.eq_of_subset_of_card_le hTf (by omega))
      have hss := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_sub⟩)
      omega
    exact hx_not_small y hy (T ∩ f) hlt hinf
  -- Wedge predicate: y + t • rays v ∈ faceCone rays T for some t : ℝ
  let inWedge (v : Fin r) (T : Finset (Fin r)) (y : Fin 3 → ℝ) : Prop :=
    v ∈ T ∧ ∃ t : ℝ, y + t • rays v ∈ faceCone rays T
  -- Unique triangle T containing v whose v-wedge hits y (for y in {x, -x})
  have huniq_wedge : ∀ (v : Fin r) (y : Fin 3 → ℝ), (y = x ∨ y = -x) →
      ∃! T ∈ fanTriangles K, inWedge v T y := by
    intro v y hy
    let BadFaces := Finset.univ.powerset.filter (fun g => g ∈ insert ∅ K.faces ∧ v ∉ g)
    let BadSet : Set (Fin 3 → ℝ) := ⋃ g ∈ BadFaces, (faceCone rays g : Set (Fin 3 → ℝ))
    have hBad_closed : IsClosed BadSet :=
      isClosed_biUnion_finset (fun g hg => isClosed_faceCone_3d hfan (Finset.mem_filter.mp hg).2.1)
    have hv_not_Bad : rays v ∉ BadSet := by
      simp only [BadSet, Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      exact fan_ray_notMem_other_cone hfan v hg'.1 hg'.2
    let γ : ℝ → (Fin 3 → ℝ) := fun t => rays v + t • y
    have hopen : IsOpen (γ ⁻¹' BadSetᶜ) := hBad_closed.isOpen_compl.preimage (by fun_prop)
    have h0 : (0 : ℝ) ∈ γ ⁻¹' BadSetᶜ := by simpa [γ] using hv_not_Bad
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    let ε : ℝ := δ / 2
    have hε : 0 < ε := half_pos hδ
    have hε_not_Bad : γ ε ∉ BadSet := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]; dsimp [ε]; linarith)
    obtain ⟨g, hg_in, hg_mem⟩ := hfan.2.2 (γ ε)
    have hv_in_g : v ∈ g := by
      by_contra hnv
      exact hε_not_Bad (Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ g), hg_in, hnv⟩) hg_mem)
    have hscaled : y + ε⁻¹ • rays v ∈ faceCone rays g := by
      rw [mem_faceCone_iff] at hg_mem ⊢
      rcases hg_mem with ⟨c, hc, hsum⟩
      refine ⟨fun i => ε⁻¹ * c i, fun i hi => mul_nonneg (inv_nonneg.mpr hε.le) (hc i hi), ?_⟩
      have heq : ∑ i ∈ g, (ε⁻¹ * c i) • rays i = ε⁻¹ • (∑ i ∈ g, c i • rays i) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun i _ => mul_smul _ _ _)
      rw [heq, hsum]
      dsimp only [γ]
      rw [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hε), one_smul, add_comm]
    have hg_card : g.card = 3 := by
      have hle := fan_face_card_le hfan hg_in
      by_contra hne
      have hle2 : g.card ≤ 2 := by omega
      rw [mem_faceCone_iff] at hscaled
      rcases hscaled with ⟨c, _, hsum⟩
      have hcases : g.card = 1 ∨ g.card = 2 := by
        have hpos := Finset.card_pos.mpr ⟨v, hv_in_g⟩; omega
      rcases hcases with hc1 | hc2
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
        have hi : i = v := (Finset.mem_singleton.mp hv_in_g).symm
        apply hx_not_span y hy v v
        have hy_eq : y = (c v - ε⁻¹) • rays v := by
          rw [Finset.sum_singleton, hi] at hsum
          rw [sub_smul, hsum]; abel
        rw [hy_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc2
        apply hx_not_span y hy i j
        rw [Finset.sum_pair hij] at hsum
        have hy_eq : y = c i • rays i + c j • rays j - ε⁻¹ • rays v := by
          rw [hsum]; abel
        rw [hy_eq]
        refine Submodule.sub_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by
          rcases Finset.mem_insert.mp hv_in_g with rfl | h
          · simp
          · rw [Finset.mem_singleton.mp h]; simp))
    have hg_K : g ∈ K.faces := by
      rw [Set.mem_insert_iff] at hg_in
      rcases hg_in with rfl | hK; · simp at hg_card
      · exact hK
    have hg_T : g ∈ fanTriangles K :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ g), hg_K, hg_card⟩
    refine ⟨g, ⟨hg_T, hv_in_g, ε⁻¹, hscaled⟩, ?_⟩
    rintro T ⟨hT_T, hv_T, t₁, ht₁⟩
    by_contra hne
    have hT_K := (Finset.mem_filter.mp hT_T).2.1
    have hT_c := (Finset.mem_filter.mp hT_T).2.2
    let M := max t₁ ε⁻¹
    have hM1 : y + M • rays v ∈ faceCone rays T := by
      have hadd : y + M • rays v = (y + t₁ • rays v) + (M - t₁) • rays v := by
        rw [sub_smul]; abel
      rw [hadd]
      exact (faceCone rays T).add_mem ht₁
        ((faceCone rays T).smul_mem (sub_nonneg.mpr (le_max_left _ _))
          (ray_mem_faceCone rays hv_T))
    have hM2 : y + M • rays v ∈ faceCone rays g := by
      have hadd : y + M • rays v = (y + ε⁻¹ • rays v) + (M - ε⁻¹) • rays v := by
        rw [sub_smul]; abel
      rw [hadd]
      exact (faceCone rays g).add_mem hscaled
        ((faceCone rays g).smul_mem (sub_nonneg.mpr (le_max_right _ _))
          (ray_mem_faceCone rays hv_in_g))
    have hinf : y + M • rays v ∈ faceCone rays T ⊓ faceCone rays g := ⟨hM1, hM2⟩
    rw [hfan.2.1 T (Set.mem_insert_of_mem ∅ hT_K) g (Set.mem_insert_of_mem ∅ hg_K)] at hinf
    have hlt : (T ∩ g).card ≤ 2 := by
      have hsub : T ∩ g ⊆ T := Finset.inter_subset_left
      have hne_sub : T ∩ g ≠ T := fun heq =>
        hne (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp heq) (by omega))
      have hss := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_sub⟩)
      omega
    have hv_inter : v ∈ T ∩ g := Finset.mem_inter.mpr ⟨hv_T, hv_in_g⟩
    rw [mem_faceCone_iff] at hinf
    rcases hinf with ⟨c, _, hsum⟩
    have hcases : (T ∩ g).card = 1 ∨ (T ∩ g).card = 2 := by
      have hpos := Finset.card_pos.mpr ⟨v, hv_inter⟩; omega
    rcases hcases with hc1 | hc2
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hc1
      rw [hi_eq] at hv_inter hsum
      have hi : i = v := (Finset.mem_singleton.mp hv_inter).symm
      apply hx_not_span y hy v v
      have hy_eq : y = (c v - M) • rays v := by
        rw [Finset.sum_singleton, hi] at hsum; rw [sub_smul, hsum]; abel
      rw [hy_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp hc2
      rw [hij_eq] at hv_inter hsum
      apply hx_not_span y hy i j
      rw [Finset.sum_pair hij] at hsum
      have hy_eq : y = c i • rays i + c j • rays j - M • rays v := by rw [hsum]; abel
      rw [hy_eq]
      refine Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by
        rcases Finset.mem_insert.mp hv_inter with rfl | h
        · simp
        · rw [Finset.mem_singleton.mp h]; simp))
  -- Pointwise 3-Bool identity for every triangle T ∈ fanTriangles K
  have hpointwise : ∀ T ∈ fanTriangles K,
      (∑ v ∈ T, ((if inWedge v T x then (1 : ℕ) else 0) + (if inWedge v T (-x) then 1 else 0))) =
      1 + 2 * ((if x ∈ faceCone rays T then 1 else 0) + (if -x ∈ faceCone rays T then 1 else 0)) := by
    intro T hT
    have hT_K := (Finset.mem_filter.mp hT).2.1
    have hT_c := (Finset.mem_filter.mp hT).2.2
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT_c
    have hli : LinearIndependent ℝ ![rays a, rays b, rays c] := by
      have hli0 := hfan.1 {a, b, c} (Set.mem_insert_of_mem ∅ hT_K)
      let g : Fin 3 → ↥({a, b, c} : Finset (Fin r)) :=
        fun k => if k = 0 then ⟨a, by simp⟩ else if k = 1 then ⟨b, by simp⟩ else ⟨c, by simp⟩
      have hginj : Function.Injective g := by
        intro u w h; fin_cases u <;> fin_cases w <;> simp [g] at h ⊢
        · exact absurd h hab
        · exact absurd h hac
        · exact absurd h.symm hab
        · exact absurd h hbc
        · exact absurd h.symm hac
        · exact absurd h.symm hbc
      convert hli0.comp g hginj using 1
      ext k; fin_cases k <;> simp [g]
    obtain ⟨e, hea, heb, hec⟩ := exists_linearEquiv_triple_3d hli
    have hmem_iff : ∀ z : Fin 3 → ℝ, z ∈ faceCone rays {a, b, c} ↔
        0 ≤ e z 0 ∧ 0 ≤ e z 1 ∧ 0 ≤ e z 2 := by
      intro z
      rw [mem_faceCone_iff]
      constructor
      · rintro ⟨coef, hcoef, rfl⟩
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
          map_add, map_add, map_smul, map_smul, map_smul, hea, heb, hec]
        exact ⟨by simp [e0Vec, e1Vec, e2Vec, hcoef a (by simp)],
          by simp [e0Vec, e1Vec, e2Vec, hcoef b (by simp)],
          by simp [e0Vec, e1Vec, e2Vec, hcoef c (by simp)]⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨fun i => if i = a then e z 0 else if i = b then e z 1 else e z 2, ?_, ?_⟩
        · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · simp [h0]
          · simp [hab.symm, h1]
          · simp [hac.symm, hbc.symm, h2]
        · apply e.injective
          rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
          simp only [↓reduceIte, hab.symm, hac.symm, hbc.symm]
          rw [map_add, map_add, map_smul, map_smul, map_smul, hea, heb, hec]
          ext k; fin_cases k <;> simp [e0Vec, e1Vec, e2Vec]
    have hx_decomp : x = (e x 0) • rays a + (e x 1) • rays b + (e x 2) • rays c := by
      apply e.injective
      rw [map_add, map_add, map_smul, map_smul, map_smul, hea, heb, hec]
      ext k; fin_cases k <;> simp [e0Vec, e1Vec, e2Vec]
    have hx0 : e x 0 ≠ 0 := by
      intro h0; apply hx_not_span x (Or.inl rfl) b c
      rw [hx_decomp, h0, zero_smul, zero_add]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hx1 : e x 1 ≠ 0 := by
      intro h1; apply hx_not_span x (Or.inl rfl) a c
      rw [hx_decomp, h1, zero_smul, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hx2 : e x 2 ≠ 0 := by
      intro h2; apply hx_not_span x (Or.inl rfl) a b
      rw [hx_decomp, h2, zero_smul, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hwa : ∀ z : Fin 3 → ℝ, inWedge a {a, b, c} z ↔ 0 ≤ e z 1 ∧ 0 ≤ e z 2 := by
      intro z; dsimp only [inWedge]
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, true_and]
      constructor
      · rintro ⟨t, ht⟩
        rw [hmem_iff, map_add, map_smul, hea] at ht
        exact ⟨by simpa [e0Vec] using ht.2.1, by simpa [e0Vec] using ht.2.2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨-e z 0, ?_⟩
        rw [hmem_iff, map_add, map_smul, hea]
        simp [e0Vec, h1, h2]
    have hwb : ∀ z : Fin 3 → ℝ, inWedge b {a, b, c} z ↔ 0 ≤ e z 0 ∧ 0 ≤ e z 2 := by
      intro z; dsimp only [inWedge]
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, true_and]
      constructor
      · rintro ⟨t, ht⟩
        rw [hmem_iff, map_add, map_smul, heb] at ht
        exact ⟨by simpa [e1Vec] using ht.1, by simpa [e1Vec] using ht.2.2⟩
      · rintro ⟨h0, h2⟩
        refine ⟨-e z 1, ?_⟩
        rw [hmem_iff, map_add, map_smul, heb]
        simp [e1Vec, h0, h2]
    have hwc : ∀ z : Fin 3 → ℝ, inWedge c {a, b, c} z ↔ 0 ≤ e z 0 ∧ 0 ≤ e z 1 := by
      intro z; dsimp only [inWedge]
      simp only [Finset.mem_insert, Finset.mem_singleton, or_true, true_and]
      constructor
      · rintro ⟨t, ht⟩
        rw [hmem_iff, map_add, map_smul, hec] at ht
        exact ⟨by simpa [e2Vec] using ht.1, by simpa [e2Vec] using ht.2.1⟩
      · rintro ⟨h0, h1⟩
        refine ⟨-e z 2, ?_⟩
        rw [hmem_iff, map_add, map_smul, hec]
        simp [e2Vec, h0, h1]
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    simp only [hwa, hwb, hwc, hmem_iff, map_neg, Pi.neg_apply, neg_nonneg]
    rcases lt_or_gt_of_ne hx0 with h0 | h0 <;>
    rcases lt_or_gt_of_ne hx1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hx2 with h2 | h2 <;>
    simp [le_of_lt h0, le_of_lt h1, le_of_lt h2, not_le.mpr h0, not_le.mpr h1, not_le.mpr h2]
  -- Sum hpointwise over all T ∈ fanTriangles K
  have hsum_all := Finset.sum_congr (s₁ := fanTriangles K) rfl hpointwise
  -- Evaluate LHS by swapping sums
  have hLHS : ∑ T ∈ fanTriangles K,
      ∑ v ∈ T, ((if inWedge v T x then (1 : ℕ) else 0) + (if inWedge v T (-x) then 1 else 0)) =
      2 * r := by
    have hswap : ∀ y : Fin 3 → ℝ, (y = x ∨ y = -x) →
        ∑ T ∈ fanTriangles K, ∑ v ∈ T, (if inWedge v T y then (1 : ℕ) else 0) = r := by
      intro y hy
      calc ∑ T ∈ fanTriangles K, ∑ v ∈ T, (if inWedge v T y then (1 : ℕ) else 0)
          = ∑ T ∈ fanTriangles K, ∑ v : Fin r, (if v ∈ T ∧ inWedge v T y then (1 : ℕ) else 0) := by
            refine Finset.sum_congr rfl (fun T _ => ?_)
            rw [← Finset.sum_subset (Finset.subset_univ T)]
            · refine Finset.sum_congr rfl (fun v hv => by simp [hv])
            · intro v _ hv; simp [hv]
        _ = ∑ v : Fin r, ∑ T ∈ fanTriangles K, (if v ∈ T ∧ inWedge v T y then (1 : ℕ) else 0) :=
            Finset.sum_comm
        _ = ∑ v : Fin r, 1 := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            obtain ⟨T₀, ⟨hT₀, hw₀⟩, huniq⟩ := huniq_wedge v y hy
            rw [Finset.sum_eq_single T₀]
            · simp [hw₀.1, hw₀]
            · intro T hT hne
              simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
              intro _ hw
              exact hne (huniq T ⟨hT, hw⟩)
            · intro hnot; exact absurd hT₀ hnot
        _ = r := by simp
    have hadd : ∀ T : Finset (Fin r),
        ∑ v ∈ T, ((if inWedge v T x then (1 : ℕ) else 0) + (if inWedge v T (-x) then 1 else 0)) =
        (∑ v ∈ T, if inWedge v T x then (1 : ℕ) else 0) +
        (∑ v ∈ T, if inWedge v T (-x) then (1 : ℕ) else 0) :=
      fun T => Finset.sum_add_distrib
    simp_rw [hadd, Finset.sum_add_distrib, hswap x (Or.inl rfl), hswap (-x) (Or.inr rfl)]
    omega
  -- Evaluate RHS
  have hRHS : ∑ T ∈ fanTriangles K,
      (1 + 2 * ((if x ∈ faceCone rays T then (1 : ℕ) else 0) +
        (if -x ∈ faceCone rays T then 1 else 0))) =
      (fanTriangles K).card + 4 := by
    have hcone_one : ∀ y : Fin 3 → ℝ, (y = x ∨ y = -x) →
        ∑ T ∈ fanTriangles K, (if y ∈ faceCone rays T then (1 : ℕ) else 0) = 1 := by
      intro y hy
      obtain ⟨T₀, ⟨hT₀, hm₀⟩, huniq⟩ := huniq_cone y hy
      rw [Finset.sum_eq_single T₀]
      · simp [hm₀]
      · intro T hT hne
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro hm; exact hne (huniq T ⟨hT, hm⟩)
      · intro hnot; exact absurd hT₀ hnot
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      hcone_one x (Or.inl rfl), hcone_one (-x) (Or.inr rfl), Finset.sum_const, smul_eq_mul, mul_one]
    omega
  omega

-- ============================================================================
-- Section 2b: Pure 2-Complexes, Cone Constructibility, Dual Connectivity
-- ============================================================================

def coneComplex {ι : Type*} [DecidableEq ι] (v : ι) (K : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex ι where
  faces := {f : Finset ι | f.Nonempty ∧
    (f = {v} ∨ (v ∉ f ∧ f ∈ K.faces) ∨ (v ∈ f ∧ f.erase v ∈ K.faces))}
  isRelLowerSet_faces := by
    rintro f ⟨hne, hcase⟩
    refine ⟨hne, fun g hgf hgne => ⟨hgne, ?_⟩⟩
    rcases hcase with rfl | ⟨hnv, hfK⟩ | ⟨hv, hfK⟩
    · left
      obtain ⟨x, hx⟩ := hgne
      have hxv : x = v := Finset.mem_singleton.mp (hgf hx)
      ext y; simp only [Finset.mem_singleton]
      exact ⟨fun hy => Finset.mem_singleton.mp (hgf hy), fun hy => by rwa [hy, ← hxv]⟩
    · right; left
      exact ⟨fun hvg => hnv (hgf hvg), (K.isRelLowerSet_faces hfK).2 hgf hgne⟩
    · by_cases hvg : v ∈ g
      · by_cases hgs : g = {v}
        · exact Or.inl hgs
        · right; right
          refine ⟨hvg, (K.isRelLowerSet_faces hfK).2 (Finset.erase_subset_erase v hgf) ?_⟩
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hgs
          ext y; simp only [Finset.mem_singleton]
          constructor
          · intro hy
            by_contra hyv
            have : y ∈ g.erase v := Finset.mem_erase.mpr ⟨hyv, hy⟩
            rw [hempty] at this; exact Finset.notMem_empty y this
          · rintro rfl; exact hvg
      · right; left
        refine ⟨hvg, (K.isRelLowerSet_faces hfK).2 ?_ hgne⟩
        intro y hy
        exact Finset.mem_erase.mpr ⟨fun hyv => hvg (hyv ▸ hy), hgf hy⟩

lemma constructible_cone {ι : Type*} [DecidableEq ι] (v : ι) {k : ℕ}
    {K : PreAbstractSimplicialComplex ι}
    (hv : ∀ f ∈ K.faces, v ∉ f)
    (hc : Constructible k K) :
    Constructible (k + 1) (coneComplex v K) := by
  induction hc with
  | simplex s L hL =>
    have hvs : v ∉ s := by
      intro hmem
      have hs_in : s ∈ L.faces := by
        rw [hL]; exact ⟨⟨v, hmem⟩, Finset.Subset.refl s⟩
      exact hv s hs_in hmem
    have hcard : (insert v s).card = s.card + 1 := Finset.card_insert_of_notMem hvs
    rw [← hcard]
    refine Constructible.simplex (insert v s) (coneComplex v L) ?_
    ext f
    simp only [coneComplex, Set.mem_ofPred, hL]
    constructor
    · rintro ⟨hfne, rfl | ⟨_, _, hfs⟩ | ⟨hvf, _, hfes⟩⟩
      · exact ⟨hfne, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s)⟩
      · exact ⟨hfne, Finset.Subset.trans hfs (Finset.subset_insert v s)⟩
      · refine ⟨hfne, fun y hy => ?_⟩
        by_cases hyv : y = v
        · rw [hyv]; exact Finset.mem_insert_self v s
        · exact Finset.mem_insert_of_mem (hfes (Finset.mem_erase.mpr ⟨hyv, hy⟩))
    · rintro ⟨hfne, hsub⟩
      refine ⟨hfne, ?_⟩
      by_cases hvf : v ∈ f
      · by_cases hfs : f = {v}
        · exact Or.inl hfs
        · right; right
          refine ⟨hvf, ?_, ?_⟩
          · by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            apply hfs
            ext y; simp only [Finset.mem_singleton]
            refine ⟨fun hy => ?_, fun hy => by rw [hy]; exact hvf⟩
            by_contra hyv
            have : y ∈ f.erase v := Finset.mem_erase.mpr ⟨hyv, hy⟩
            rw [hemp] at this; exact Finset.notMem_empty y this
          · intro y hy
            rw [Finset.mem_erase] at hy
            rcases Finset.mem_insert.mp (hsub hy.2) with h | h
            · exact absurd h hy.1
            · exact h
      · right; left
        refine ⟨hvf, hfne, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp (hsub hy) with h | h
        · exact absurd (h ▸ hy) hvf
        · exact h
  | @union _ K₁ K₂ hL hR hI ihL ihR ihI =>
    have hv1 : ∀ f ∈ K₁.faces, v ∉ f := fun f hf => hv f (Set.mem_union_left _ hf)
    have hv2 : ∀ f ∈ K₂.faces, v ∉ f := fun f hf => hv f (Set.mem_union_right _ hf)
    have hvI : ∀ f ∈ (K₁ ⊓ K₂).faces, v ∉ f := fun f hf => hv f (Set.mem_union_left _ hf.1)
    have hsup : coneComplex v (K₁ ⊔ K₂) = coneComplex v K₁ ⊔ coneComplex v K₂ := by
      apply PreAbstractSimplicialComplex.ext
      ext f
      change (f.Nonempty ∧ (f = {v} ∨ (v ∉ f ∧ (f ∈ K₁.faces ∨ f ∈ K₂.faces)) ∨
        (v ∈ f ∧ (f.erase v ∈ K₁.faces ∨ f.erase v ∈ K₂.faces)))) ↔
        (f.Nonempty ∧ (f = {v} ∨ (v ∉ f ∧ f ∈ K₁.faces) ∨ (v ∈ f ∧ f.erase v ∈ K₁.faces))) ∨
        (f.Nonempty ∧ (f = {v} ∨ (v ∉ f ∧ f ∈ K₂.faces) ∨ (v ∈ f ∧ f.erase v ∈ K₂.faces)))
      tauto
    have hinf : coneComplex v (K₁ ⊓ K₂) = coneComplex v K₁ ⊓ coneComplex v K₂ := by
      apply PreAbstractSimplicialComplex.ext
      ext f
      change (f.Nonempty ∧ (f = {v} ∨ (v ∉ f ∧ (f ∈ K₁.faces ∧ f ∈ K₂.faces)) ∨
        (v ∈ f ∧ (f.erase v ∈ K₁.faces ∧ f.erase v ∈ K₂.faces)))) ↔
        (f.Nonempty ∧ (f = {v} ∨ (v ∉ f ∧ f ∈ K₁.faces) ∨ (v ∈ f ∧ f.erase v ∈ K₁.faces))) ∧
        (f.Nonempty ∧ (f = {v} ∨ (v ∉ f ∧ f ∈ K₂.faces) ∨ (v ∈ f ∧ f.erase v ∈ K₂.faces)))
      constructor
      · rintro ⟨hne, rfl | ⟨hnv, h1, h2⟩ | ⟨hvf, h1, h2⟩⟩
        · exact ⟨⟨hne, Or.inl rfl⟩, ⟨hne, Or.inl rfl⟩⟩
        · exact ⟨⟨hne, Or.inr (Or.inl ⟨hnv, h1⟩)⟩, ⟨hne, Or.inr (Or.inl ⟨hnv, h2⟩)⟩⟩
        · exact ⟨⟨hne, Or.inr (Or.inr ⟨hvf, h1⟩)⟩, ⟨hne, Or.inr (Or.inr ⟨hvf, h2⟩)⟩⟩
      · rintro ⟨⟨hne, h1⟩, ⟨_, h2⟩⟩
        refine ⟨hne, ?_⟩
        rcases h1 with rfl | ⟨hnv, h1K⟩ | ⟨hvf, h1K⟩
        · exact Or.inl rfl
        · rcases h2 with rfl | ⟨_, h2K⟩ | ⟨hvf, _⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hnv, h1K, h2K⟩)
          · exact absurd hvf hnv
        · rcases h2 with rfl | ⟨hnv, _⟩ | ⟨_, h2K⟩
          · exact Or.inl rfl
          · exact absurd hvf hnv
          · exact Or.inr (Or.inr ⟨hvf, h1K, h2K⟩)
    rw [hsup]
    refine Constructible.union (ihL hv1) (ihR hv2) ?_
    rw [← hinf]
    exact ihI hvI

def triComplex {r : ℕ} (F : Finset (Finset (Fin r))) : PreAbstractSimplicialComplex (Fin r) where
  faces := {f : Finset (Fin r) | f.Nonempty ∧ ∃ T ∈ F, f ⊆ T}
  isRelLowerSet_faces := by
    rintro f ⟨hne, T, hT, hfT⟩
    exact ⟨hne, fun g hgf hgne => ⟨hgne, T, hT, Finset.Subset.trans hgf hfT⟩⟩

def triEdges {r : ℕ} (F : Finset (Finset (Fin r))) : Finset (Finset (Fin r)) :=
  Finset.univ.powerset.filter (fun e => e.card = 2 ∧ ∃ T ∈ F, e ⊆ T)

def triVerts {r : ℕ} (F : Finset (Finset (Fin r))) : Finset (Fin r) :=
  Finset.univ.filter (fun v => ∃ T ∈ F, v ∈ T)

def triDeg {r : ℕ} (F : Finset (Finset (Fin r))) (e : Finset (Fin r)) : ℕ :=
  (F.filter (fun T => e ⊆ T)).card

def DualAdj {r : ℕ} (F : Finset (Finset (Fin r))) (A B : Finset (Fin r)) : Prop :=
  A ∈ F ∧ B ∈ F ∧ (A ∩ B).card = 2

def DualConnected {r : ℕ} (F : Finset (Finset (Fin r))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, Relation.ReflTransGen (DualAdj F) A B

-- ============================================================================
-- Section 3: List-Cycle and List-Path Combinatorics
-- ============================================================================

def cycleEdges {ι : Type*} [DecidableEq ι] (L : List ι) : Finset (Finset ι) :=
  (Finset.univ : Finset (Fin L.length)).image (fun i =>
    ({L[i.1], L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))} : Finset ι))

def pathEdges {ι : Type*} [DecidableEq ι] (P : List ι) : Finset (Finset ι) :=
  (Finset.univ : Finset (Fin (P.length - 1))).image (fun i =>
    ({P[i.1]'(by omega), P[i.1 + 1]'(by omega)} : Finset ι))

lemma mem_cycleEdges_iff {ι : Type*} [DecidableEq ι] {L : List ι} {e : Finset ι} :
    e ∈ cycleEdges L ↔
      ∃ i : Fin L.length,
        ({L[i.1], L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))} : Finset ι) = e := by
  simp [cycleEdges]

lemma pair_mem_cycleEdges_iff {ι : Type*} [DecidableEq ι] {L : List ι} {u w : ι} :
    ({u, w} : Finset ι) ∈ cycleEdges L ↔ IsCycleEdge L u w :=
  mem_cycleEdges_iff

lemma mem_pathEdges_iff {ι : Type*} [DecidableEq ι] {P : List ι} {e : Finset ι} :
    e ∈ pathEdges P ↔
      ∃ i : Fin (P.length - 1),
        ({P[i.1]'(by omega), P[i.1 + 1]'(by omega)} : Finset ι) = e := by
  simp [pathEdges]

lemma nodup_getElem_inj {ι : Type*} {L : List ι} (hnd : L.Nodup)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (h : L[i] = L[j]) : i = j :=
  congr_arg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)

lemma list_getElem_congr {ι : Type*} (L : List ι) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

lemma cycleEdges_card_two {ι : Type*} [DecidableEq ι] {L : List ι}
    (hnd : L.Nodup) (hlen : 2 ≤ L.length) {e : Finset ι} (he : e ∈ cycleEdges L) :
    e.card = 2 ∧ ∀ x ∈ e, x ∈ L := by
  rw [mem_cycleEdges_iff] at he
  rcases he with ⟨i, rfl⟩
  have hne : L[i.1] ≠ L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) := by
    intro heq
    have hidx : i.1 = (i.1 + 1) % L.length :=
      nodup_getElem_inj hnd i.2 (Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) heq
    by_cases hlast : i.1 + 1 < L.length
    · rw [Nat.mod_eq_of_lt hlast] at hidx; omega
    · have : i.1 + 1 = L.length := by omega
      rw [this, Nat.mod_self] at hidx; omega
  refine ⟨Finset.card_pair hne, fun x hx => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact List.getElem_mem _

lemma pathEdges_card_two {ι : Type*} [DecidableEq ι] {P : List ι}
    (hnd : P.Nodup) {e : Finset ι} (he : e ∈ pathEdges P) :
    e.card = 2 ∧ ∀ x ∈ e, x ∈ P := by
  rw [mem_pathEdges_iff] at he
  rcases he with ⟨i, rfl⟩
  have hne : P[i.1]'(by omega) ≠ P[i.1 + 1]'(by omega) := by
    intro heq
    have hidx : i.1 = i.1 + 1 := nodup_getElem_inj hnd (by omega) (by omega) heq
    omega
  refine ⟨Finset.card_pair hne, fun x hx => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact List.getElem_mem _

lemma cycleEdges_rotate {ι : Type*} [DecidableEq ι] (L : List ι) (k : ℕ) :
    cycleEdges (L.rotate k) = cycleEdges L := by
  ext e
  rw [mem_cycleEdges_iff, mem_cycleEdges_iff]
  have hlen : (L.rotate k).length = L.length := List.length_rotate L k
  constructor
  · rintro ⟨i, hi⟩
    have hi_lt : i.1 < L.length := hlen ▸ i.2
    have hpos : 0 < L.length := Nat.zero_lt_of_lt hi_lt
    let j : Fin L.length := ⟨(i.1 + k) % L.length, Nat.mod_lt _ hpos⟩
    refine ⟨j, ?_⟩
    have h1 : (L.rotate k)[i.1]'i.2 = L[j.1]'j.2 :=
      List.getElem_rotate (l := L) (n := k) (k := i.1) (h := i.2)
    have h2 : (L.rotate k)[(i.1 + 1) % (L.rotate k).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) =
        L[(j.1 + 1) % L.length]'(Nat.mod_lt _ hpos) := by
      rw [List.getElem_rotate (l := L) (n := k)]
      congr 1
      have hidx_eq : (i.1 + 1) % (L.rotate k).length = (i.1 + 1) % L.length :=
        congr_arg ((i.1 + 1) % ·) hlen
      rw [hidx_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      dsimp only [j]
      rw [Nat.add_mod ((i.1 + k) % L.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rwa [← h1, ← h2]
  · rintro ⟨j, hj⟩
    have hpos : 0 < L.length := Nat.zero_lt_of_lt j.2
    let i0 := (j.1 + L.length - k % L.length) % L.length
    have hi0_lt : i0 < (L.rotate k).length := by rw [hlen]; exact Nat.mod_lt _ hpos
    refine ⟨⟨i0, hi0_lt⟩, ?_⟩
    have hshift : (i0 + k) % L.length = j.1 := by
      dsimp only [i0]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hk_lt : k % L.length < L.length := Nat.mod_lt k hpos
      have hk_le : k % L.length ≤ k := Nat.mod_le k L.length
      have h1 : j.1 + L.length - k % L.length + k = j.1 + L.length + (k - k % L.length) := by omega
      have hdiv : L.length ∣ (k - k % L.length) := by
        refine ⟨k / L.length, ?_⟩
        have := Nat.div_add_mod k L.length; omega
      rcases hdiv with ⟨q, hq⟩
      rw [h1, hq, show j.1 + L.length + L.length * q = j.1 + L.length * (q + 1) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    have h1 : (L.rotate k)[i0]'hi0_lt = L[j.1]'j.2 := by
      rw [List.getElem_rotate (l := L) (n := k)]
      congr 1
    have h2 : (L.rotate k)[(i0 + 1) % (L.rotate k).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi0_lt)) =
        L[(j.1 + 1) % L.length]'(Nat.mod_lt _ hpos) := by
      rw [List.getElem_rotate (l := L) (n := k)]
      congr 1
      have hidx_eq : (i0 + 1) % (L.rotate k).length = (i0 + 1) % L.length :=
        congr_arg ((i0 + 1) % ·) hlen
      rw [hidx_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i0 + 1 + k = (i0 + k) + 1 by omega, Nat.add_mod (i0 + k), hshift]
      symm
      rw [Nat.add_mod j.1 1, Nat.mod_eq_of_lt j.2]
    rw [h1, h2]; exact hj

lemma cycleEdges_reverse {ι : Type*} [DecidableEq ι] (L : List ι) :
    cycleEdges L.reverse = cycleEdges L := by
  ext e
  rw [mem_cycleEdges_iff, mem_cycleEdges_iff]
  have hlen : L.reverse.length = L.length := List.length_reverse
  constructor
  · rintro ⟨i, hi⟩
    have hi_lt : i.1 < L.length := hlen ▸ i.2
    have hpos : 0 < L.length := Nat.zero_lt_of_lt hi_lt
    by_cases hlast : i.1 + 1 < L.length
    · let j : Fin L.length := ⟨L.length - 1 - (i.1 + 1), by omega⟩
      refine ⟨j, ?_⟩
      have h1 : L.reverse[i.1]'i.2 = L[(j.1 + 1) % L.length]'(Nat.mod_lt _ hpos) := by
        rw [List.getElem_reverse]
        congr 1
        have hj1 : j.1 + 1 = L.length - 1 - i.1 := by dsimp [j]; omega
        rw [hj1, Nat.mod_eq_of_lt (by omega)]
      have h2 : L.reverse[(i.1 + 1) % L.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = L[j.1]'j.2 := by
        rw [List.getElem_reverse]
        congr 1
        have hmod : (i.1 + 1) % L.reverse.length = i.1 + 1 := by
          rw [congr_arg ((i.1 + 1) % ·) hlen, Nat.mod_eq_of_lt hlast]
        rw [hmod]
      rw [Finset.pair_comm, ← h1, ← h2]; exact hi
    · have hi_eq : i.1 = L.length - 1 := by omega
      let j : Fin L.length := ⟨L.length - 1, by omega⟩
      refine ⟨j, ?_⟩
      have h1 : L.reverse[i.1]'i.2 = L[(j.1 + 1) % L.length]'(Nat.mod_lt _ hpos) := by
        rw [List.getElem_reverse]
        congr 1
        have hj1 : (j.1 + 1) % L.length = 0 := by dsimp [j]; rw [Nat.sub_add_cancel hpos, Nat.mod_self]
        rw [hj1]; omega
      have h2 : L.reverse[(i.1 + 1) % L.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = L[j.1]'j.2 := by
        rw [List.getElem_reverse]
        congr 1
        have hmod : (i.1 + 1) % L.reverse.length = 0 := by
          rw [congr_arg ((i.1 + 1) % ·) hlen, show i.1 + 1 = L.length by omega, Nat.mod_self]
        rw [hmod]; dsimp [j]
      rw [Finset.pair_comm, ← h1, ← h2]; exact hi
  · rintro ⟨j, hj⟩
    have hpos : 0 < L.length := Nat.zero_lt_of_lt j.2
    by_cases hlast : j.1 + 1 < L.length
    · let i : Fin L.reverse.length := ⟨L.length - 1 - (j.1 + 1), by rw [hlen]; omega⟩
      refine ⟨i, ?_⟩
      have h1 : L.reverse[i.1]'i.2 = L[(j.1 + 1) % L.length]'(Nat.mod_lt _ hpos) := by
        rw [List.getElem_reverse]
        congr 1
        rw [Nat.mod_eq_of_lt hlast]; dsimp [i]; omega
      have h2 : L.reverse[(i.1 + 1) % L.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = L[j.1]'j.2 := by
        rw [List.getElem_reverse]
        congr 1
        have hmod : (i.1 + 1) % L.reverse.length = L.length - 1 - j.1 := by
          rw [congr_arg ((i.1 + 1) % ·) hlen, show i.1 + 1 = L.length - 1 - j.1 by dsimp [i]; omega,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      rw [h1, h2, Finset.pair_comm]; exact hj
    · have hj_eq : j.1 = L.length - 1 := by omega
      let i : Fin L.reverse.length := ⟨L.length - 1, by rw [hlen]; omega⟩
      refine ⟨i, ?_⟩
      have h1 : L.reverse[i.1]'i.2 = L[(j.1 + 1) % L.length]'(Nat.mod_lt _ hpos) := by
        rw [List.getElem_reverse]
        congr 1
        have hj1 : (j.1 + 1) % L.length = 0 := by rw [hj_eq, Nat.sub_add_cancel hpos, Nat.mod_self]
        rw [hj1]; dsimp [i]; omega
      have h2 : L.reverse[(i.1 + 1) % L.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = L[j.1]'j.2 := by
        rw [List.getElem_reverse]
        congr 1
        have hmod : (i.1 + 1) % L.reverse.length = 0 := by
          rw [congr_arg ((i.1 + 1) % ·) hlen, show i.1 + 1 = L.length by dsimp [i]; omega, Nat.mod_self]
        rw [hmod]; omega
      rw [h1, h2, Finset.pair_comm]; exact hj

lemma pathEdges_reverse {ι : Type*} [DecidableEq ι] (P : List ι) :
    pathEdges P.reverse = pathEdges P := by
  ext e
  rw [mem_pathEdges_iff, mem_pathEdges_iff]
  have hlen : P.reverse.length = P.length := List.length_reverse
  constructor
  · rintro ⟨i, hi⟩
    have hi' : i.1 + 1 < P.length := by omega
    refine ⟨⟨P.length - 2 - i.1, by omega⟩, ?_⟩
    have h1 : P.reverse[i.1]'(by omega) = P[P.length - 2 - i.1 + 1]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have h2 : P.reverse[i.1 + 1]'(by omega) = P[P.length - 2 - i.1]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    rw [Finset.pair_comm, ← h1, ← h2]; exact hi
  · rintro ⟨j, hj⟩
    have hj' : j.1 + 1 < P.length := by omega
    refine ⟨⟨P.length - 2 - j.1, by omega⟩, ?_⟩
    have h1 : P.reverse[P.length - 2 - j.1]'(by omega) = P[j.1 + 1]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have h2 : P.reverse[P.length - 2 - j.1 + 1]'(by omega) = P[j.1]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    rw [h1, h2, Finset.pair_comm]; exact hj

lemma cycleEdges_deg_two {ι : Type*} [DecidableEq ι] {L : List ι}
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) {x : ι} (hx : x ∈ L) :
    ((cycleEdges L).filter (fun e => x ∈ e)).card = 2 := by
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
  let kPrev := (k + L.length - 1) % L.length
  let kNext := (k + 1) % L.length
  have hkPrev_lt : kPrev < L.length := Nat.mod_lt _ (by omega)
  have hkNext_lt : kNext < L.length := Nat.mod_lt _ (by omega)
  have hprev_succ : (kPrev + 1) % L.length = k := by
    dsimp only [kPrev]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k + L.length - 1 + 1 = k + L.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hfilter : (cycleEdges L).filter (fun e => x ∈ e) =
      {({L[kPrev]'hkPrev_lt, x} : Finset ι), ({x, L[kNext]'hkNext_lt} : Finset ι)} := by
    ext e
    simp only [Finset.mem_filter, mem_cycleEdges_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, hxe⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with h1 | h2
      · right
        have hik : i.1 = k := nodup_getElem_inj hnd i.2 hk (h1.symm.trans hkx.symm)
        have hL1 : L[i.1]'i.2 = x := by rw [← hkx]; congr 1
        have hL2 : L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = L[kNext]'hkNext_lt := by
          congr 1; dsimp [kNext]; rw [hik]
        rw [hL1, hL2]
      · left
        have hi1k : (i.1 + 1) % L.length = k :=
          nodup_getElem_inj hnd (Nat.mod_lt _ (by omega)) hk (h2.symm.trans hkx.symm)
        have hiprev : i.1 = kPrev := by
          dsimp only [kPrev]
          by_cases hl : i.1 + 1 < L.length
          · rw [Nat.mod_eq_of_lt hl] at hi1k
            have : k + L.length - 1 = i.1 + L.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have hi_eq : i.1 = L.length - 1 := by omega
            rw [show i.1 + 1 = L.length by omega, Nat.mod_self] at hi1k
            rw [← hi1k, zero_add, Nat.mod_eq_of_lt (by omega)]; exact hi_eq
        have hL1 : L[i.1]'i.2 = L[kPrev]'hkPrev_lt := by congr 1
        have hL2 : L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = x := by
          rw [← hkx]; congr 1
        rw [hL1, hL2]
    · rintro (rfl | rfl)
      · refine ⟨⟨⟨kPrev, hkPrev_lt⟩, ?_⟩, by simp⟩
        simp [hprev_succ, hkx]
      · refine ⟨⟨⟨k, hk⟩, ?_⟩, by simp⟩
        simp [hkx, kNext]
  rw [hfilter]
  refine Finset.card_pair ?_
  intro heq
  have hmem : L[kNext]'hkNext_lt ∈ ({L[kPrev]'hkPrev_lt, x} : Finset ι) := by rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2
  · have hidx : kNext = kPrev := nodup_getElem_inj hnd hkNext_lt hkPrev_lt h1
    dsimp only [kNext, kPrev] at hidx
    by_cases hk0 : k = 0
    · subst hk0; rw [Nat.mod_eq_of_lt (by omega), zero_add, Nat.mod_eq_of_lt (by omega)] at hidx; omega
    · by_cases hkl : k + 1 = L.length
      · rw [hkl, Nat.mod_self, show k + L.length - 1 = (k - 1) + L.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx; omega
      · rw [Nat.mod_eq_of_lt (by omega), show k + L.length - 1 = (k - 1) + L.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx; omega
  · have hidx : kNext = k := nodup_getElem_inj hnd hkNext_lt hk (h2.trans hkx.symm)
    dsimp only [kNext] at hidx
    by_cases hkl : k + 1 = L.length
    · rw [hkl, Nat.mod_self] at hidx; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hidx; omega

lemma cycleEdges_deg_even {ι : Type*} [DecidableEq ι] {L : List ι}
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) (x : ι) :
    Even ((cycleEdges L).filter (fun e => x ∈ e)).card := by
  by_cases hx : x ∈ L
  · rw [cycleEdges_deg_two hnd hlen hx]; exact ⟨1, rfl⟩
  · have hemp : (cycleEdges L).filter (fun e => x ∈ e) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro he hxe
      exact hx ((cycleEdges_card_two hnd (by omega) he).2 x hxe)
    rw [hemp, Finset.card_empty]; exact ⟨0, rfl⟩

lemma cycle_rotate_to_head {ι : Type*} [DecidableEq ι] {L : List ι}
    (hnd : L.Nodup) {x : ι} (hx : x ∈ L) :
    ∃ rest : List ι,
      (x :: rest).Nodup ∧ (x :: rest).length = L.length ∧
      (∀ z, z ∈ x :: rest ↔ z ∈ L) ∧ cycleEdges (x :: rest) = cycleEdges L := by
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
  let R := L.rotate k
  have hR_len : R.length = L.length := List.length_rotate L k
  have hR_ne : R ≠ [] := by intro h; rw [h] at hR_len; simp at hR_len; omega
  obtain ⟨a, rest, hR_eq⟩ := List.exists_cons_of_ne_nil hR_ne
  have ha_eq : a = x := by
    have hR0 : 0 < R.length := by omega
    have h0 : R[0]'hR0 = L[(0 + k) % L.length]'(Nat.mod_lt _ (by omega)) :=
      List.getElem_rotate (l := L) (n := k) (k := 0) (h := hR0)
    have hmod : (0 + k) % L.length = k := by rw [zero_add, Nat.mod_eq_of_lt hk]
    rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) hk hmod, hkx] at h0
    have hR0' : R[0]'hR0 = a := by simp [hR_eq]
    exact hR0'.symm.trans h0
  subst ha_eq
  refine ⟨rest, ?_, ?_, ?_, ?_⟩
  · rw [← hR_eq]; exact List.nodup_rotate.mpr hnd
  · rw [← hR_eq]; exact hR_len
  · intro z; rw [← hR_eq]; exact List.mem_rotate
  · rw [← hR_eq]; exact cycleEdges_rotate L k

lemma cycle_rotate_to_edge {ι : Type*} [DecidableEq ι] {L : List ι}
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) {u v : ι} (huv : u ≠ v)
    (he : ({u, v} : Finset ι) ∈ cycleEdges L) :
    ∃ rest : List ι,
      (u :: v :: rest).Nodup ∧ (u :: v :: rest).length = L.length ∧
      (∀ z, z ∈ u :: v :: rest ↔ z ∈ L) ∧ cycleEdges (u :: v :: rest) = cycleEdges L := by
  have huL : u ∈ L := (cycleEdges_card_two hnd (by omega) he).2 u (by simp)
  obtain ⟨r1, hr1_nd, hr1_len, hr1_mem, hr1_ce⟩ := cycle_rotate_to_head hnd huL
  have he' : ({u, v} : Finset ι) ∈ cycleEdges (u :: r1) := by rwa [hr1_ce]
  rw [mem_cycleEdges_iff] at he'
  rcases he' with ⟨i, hi⟩
  have hlen1 : 3 ≤ (u :: r1).length := by omega
  have hu_mem : u ∈ ({(u :: r1)[i.1], (u :: r1)[(i.1 + 1) % (u :: r1).length]'(Nat.mod_lt _ (by omega))} : Finset ι) := by
    rw [hi]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with h1 | h2
  · have hi0 : i.1 = 0 := nodup_getElem_inj hr1_nd i.2 (by omega) (by simpa using h1.symm)
    have hr1_ne : r1 ≠ [] := by intro h; rw [h] at hr1_len; simp at hr1_len; omega
    obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil hr1_ne
    have hb : b = v := by
      have hv_in : v ∈ ({(u :: b :: rest)[i.1], (u :: b :: rest)[(i.1 + 1) % (u :: b :: rest).length]'(Nat.mod_lt _ (by omega))} : Finset ι) := by
        rw [hi]; simp
      have h0 : (u :: b :: rest)[i.1]'i.2 = u := by
        rw [list_getElem_congr _ i.2 (by omega) hi0]; rfl
      have h1' : (u :: b :: rest)[(i.1 + 1) % (u :: b :: rest).length]'(Nat.mod_lt _ (by omega)) = b := by
        have hmod : (i.1 + 1) % (u :: b :: rest).length = 1 := by
          rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [list_getElem_congr _ (Nat.mod_lt _ (by omega)) (by omega) hmod]; rfl
      rw [h0, h1'] at hv_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
      exact (hv_in.resolve_left huv.symm).symm
    subst hb
    exact ⟨rest, hr1_nd, hr1_len, hr1_mem, hr1_ce⟩
  · have hi1 : (i.1 + 1) % (u :: r1).length = 0 :=
      nodup_getElem_inj hr1_nd (Nat.mod_lt _ (by omega)) (by omega) (by simpa using h2.symm)
    have hi_last : i.1 = (u :: r1).length - 1 := by
      by_cases hlt : i.1 + 1 < (u :: r1).length
      · rw [Nat.mod_eq_of_lt hlt] at hi1; omega
      · omega
    have hv_last : (u :: r1)[(u :: r1).length - 1]'(by omega) = v := by
      have hv_in : v ∈ ({(u :: r1)[i.1], (u :: r1)[(i.1 + 1) % (u :: r1).length]'(Nat.mod_lt _ (by omega))} : Finset ι) := by
        rw [hi]; simp
      have h0 : (u :: r1)[(i.1 + 1) % (u :: r1).length]'(Nat.mod_lt _ (by omega)) = u := by
        rw [list_getElem_congr _ (Nat.mod_lt _ (by omega)) (by omega) hi1]; rfl
      rw [h0] at hv_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
      have hveq : v = (u :: r1)[i.1]'i.2 := hv_in.resolve_right huv.symm
      rw [hveq]; exact list_getElem_congr _ (by omega) i.2 hi_last.symm
    -- Reverse (u :: r1) and rotate so u is first; then v is second!
    let rev := (u :: r1).reverse
    have hrev_nd : rev.Nodup := List.nodup_reverse.mpr hr1_nd
    have hrev_len : rev.length = L.length := by rw [List.length_reverse, hr1_len]
    have hrev_ce : cycleEdges rev = cycleEdges L := by rw [← hr1_ce]; exact cycleEdges_reverse _
    let R := rev.rotate (rev.length - 1)
    have hR_len : R.length = L.length := by rw [List.length_rotate, hrev_len]
    have hR_nd : R.Nodup := List.nodup_rotate.mpr hrev_nd
    have hR_ce : cycleEdges R = cycleEdges L := by rw [← hrev_ce]; exact cycleEdges_rotate _ _
    have hR_0 : R[0]'(by omega) = u := by
      rw [List.getElem_rotate (l := rev) (n := rev.length - 1) (k := 0)]
      have hmod : (0 + (rev.length - 1)) % rev.length = rev.length - 1 := by
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [list_getElem_congr rev (Nat.mod_lt _ (by omega)) (by omega) hmod]
      dsimp only [rev]
      rw [List.getElem_reverse]
      have h0 : (u :: r1).length - 1 - ((u :: r1).reverse.length - 1) = 0 := by
        rw [List.length_reverse]; omega
      rw [list_getElem_congr (u :: r1) (by omega) (by omega) h0]; rfl
    have hR_1 : R[1]'(by omega) = v := by
      rw [List.getElem_rotate (l := rev) (n := rev.length - 1) (k := 1)]
      have hmod : (1 + (rev.length - 1)) % rev.length = 0 := by
        rw [show 1 + (rev.length - 1) = rev.length by omega, Nat.mod_self]
      rw [list_getElem_congr rev (Nat.mod_lt _ (by omega)) (by omega) hmod]
      dsimp only [rev]
      rw [List.getElem_reverse]
      simpa using hv_last
    have hR_ne : R ≠ [] := by intro h; rw [h] at hR_len; simp at hR_len; omega
    obtain ⟨a, tl, hR_eq⟩ := List.exists_cons_of_ne_nil hR_ne
    have htl_ne : tl ≠ [] := by intro h; rw [hR_eq, h] at hR_len; simp at hR_len; omega
    obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil htl_ne
    have ha : a = u := by simpa [hR_eq] using hR_0
    have hb : b = v := by simpa [hR_eq] using hR_1
    subst ha; subst hb
    refine ⟨rest, by rwa [← hR_eq], by rwa [← hR_eq], ?_, by rwa [← hR_eq]⟩
    intro z; rw [← hR_eq, List.mem_rotate, List.mem_reverse]; exact hr1_mem z

lemma cycle_erase_vertex_to_path {ι : Type*} [DecidableEq ι] {v : ι} {rest : List ι}
    (hnd : (v :: rest).Nodup) (hlen : 3 ≤ (v :: rest).length) :
    rest.Nodup ∧ 2 ≤ rest.length ∧ v ∉ rest ∧
    ∀ (hne : rest ≠ []),
      ({v, rest.head hne} : Finset ι) ∈ cycleEdges (v :: rest) ∧
      ({v, rest.getLast hne} : Finset ι) ∈ cycleEdges (v :: rest) ∧
      rest.head hne ≠ rest.getLast hne ∧
      ∀ e : Finset ι, e ∈ pathEdges rest ↔ e ∈ cycleEdges (v :: rest) ∧ v ∉ e := by
  have hcons := List.nodup_cons.mp hnd
  refine ⟨hcons.2, by simp at hlen; omega, hcons.1, fun hne => ?_⟩
  have h1_lt : 1 < (v :: rest).length := by omega
  have hhd_eq : rest.head hne = rest[0]'(by simp at hlen; omega) := List.head_eq_getElem hne
  have hlast_eq : rest.getLast hne = rest[rest.length - 1]'(by simp at hlen; omega) := List.getLast_eq_getElem hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_cycleEdges_iff]
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hmod : (0 + 1) % (v :: rest).length = 1 := by rw [zero_add, Nat.mod_eq_of_lt h1_lt]
    rw [list_getElem_congr (v :: rest) (Nat.mod_lt _ (by omega)) h1_lt hmod]
    simp [hhd_eq]
  · rw [mem_cycleEdges_iff]
    refine ⟨⟨rest.length, by simp⟩, ?_⟩
    have hmod : (rest.length + 1) % (v :: rest).length = 0 := by
      simp [Nat.mod_self]
    have hget : (v :: rest)[rest.length]'(by simp) = rest[rest.length - 1]'(by simp at hlen; omega) := by
      have hpos : 0 < rest.length := by simp at hlen; omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      simp [hm]
    rw [list_getElem_congr (v :: rest) (Nat.mod_lt _ (by omega)) (by omega) hmod]
    simp only [List.getElem_cons_zero, hget, hlast_eq, Finset.pair_comm]
  · rw [hhd_eq, hlast_eq]
    intro heq
    have hidx := nodup_getElem_inj hcons.2 (by simp at hlen; omega) (by simp at hlen; omega) heq
    simp at hlen; omega
  · intro e
    rw [mem_pathEdges_iff, mem_cycleEdges_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨⟨i.1 + 1, by simp; omega⟩, ?_⟩, ?_⟩
      · have hmod : (i.1 + 1 + 1) % (v :: rest).length = i.1 + 2 :=
          Nat.mod_eq_of_lt (by simp; omega)
        rw [list_getElem_congr (v :: rest) (Nat.mod_lt _ (by omega)) (by simp; omega) hmod]
        simp
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hcons.1 (h ▸ List.getElem_mem _), fun h => hcons.1 (h ▸ List.getElem_mem _)⟩
    · rintro ⟨⟨j, rfl⟩, hnv⟩
      have hj0 : j.1 ≠ 0 := by
        intro h0; apply hnv
        rw [list_getElem_congr (v :: rest) j.2 (by omega) h0]; simp
      have hjlast : j.1 ≠ rest.length := by
        intro hl; apply hnv
        have hmod : (j.1 + 1) % (v :: rest).length = 0 := by rw [hl]; simp [Nat.mod_self]
        rw [list_getElem_congr (v :: rest) (Nat.mod_lt _ (by omega)) (by omega) hmod]; simp
      have hj_lt : j.1 < rest.length := by have := j.2; simp at this; omega
      refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
      have hmod : (j.1 + 1) % (v :: rest).length = j.1 + 1 := Nat.mod_eq_of_lt (by simp; omega)
      have h1 : (v :: rest)[j.1]'j.2 = rest[j.1 - 1]'(by omega) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        simp [hm]
      have h2 : (v :: rest)[(j.1 + 1) % (v :: rest).length]'(Nat.mod_lt _ (by omega)) =
          rest[j.1 - 1 + 1]'(by omega) := by
        rw [list_getElem_congr (v :: rest) (Nat.mod_lt _ (by omega)) (by simp; omega) hmod]
        simp only [List.getElem_cons_succ]
        exact list_getElem_congr rest (by omega) (by omega) (by omega)
      rw [h1, h2]

lemma cycle_erase_edge_to_path {ι : Type*} [DecidableEq ι] {L : List ι}
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) (hne : L ≠ []) :
    pathEdges L = (cycleEdges L).erase {L.head hne, L.getLast hne} := by
  have hhd : L.head hne = L[0]'(by omega) := List.head_eq_getElem hne
  have hlt : L.getLast hne = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hne
  ext e
  rw [Finset.mem_erase, mem_pathEdges_iff, mem_cycleEdges_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨?_, ⟨⟨i.1, by omega⟩, ?_⟩⟩
    · intro heq
      rw [hhd, hlt] at heq
      have h0_in : L[0]'(by omega) ∈ ({L[i.1]'(by omega), L[i.1 + 1]'(by omega)} : Finset ι) := by
        rw [heq]; simp
      have hl_in : L[L.length - 1]'(by omega) ∈ ({L[i.1]'(by omega), L[i.1 + 1]'(by omega)} : Finset ι) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0_in hl_in
      have hi0 : i.1 = 0 := by
        rcases h0_in with h | h
        · exact (nodup_getElem_inj hnd (by omega) (by omega) h).symm
        · have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
      rcases hl_in with h | h
      · have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
      · have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    · have hmod : (i.1 + 1) % L.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp [hmod]
  · rintro ⟨hne_last, ⟨j, rfl⟩⟩
    by_cases hj : j.1 + 1 < L.length
    · refine ⟨⟨j.1, by omega⟩, ?_⟩
      have hmod : (j.1 + 1) % L.length = j.1 + 1 := Nat.mod_eq_of_lt hj
      simp [hmod]
    · exfalso; apply hne_last
      have hjeq : j.1 = L.length - 1 := by omega
      have hmod : (j.1 + 1) % L.length = 0 := by rw [show j.1 + 1 = L.length by omega, Nat.mod_self]
      rw [hhd, hlt, Finset.pair_comm]
      have h1 : L[j.1]'j.2 = L[L.length - 1]'(by omega) := list_getElem_congr L j.2 (by omega) hjeq
      have h2 : L[(j.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) :=
        list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod
      rw [h1, h2]

lemma path_drop_head {ι : Type*} [DecidableEq ι] {v w : ι} {rest : List ι}
    (hnd : (v :: w :: rest).Nodup) :
    pathEdges (w :: rest) = (pathEdges (v :: w :: rest)).erase {v, w} := by
  ext e
  rw [Finset.mem_erase, mem_pathEdges_iff, mem_pathEdges_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨?_, ⟨⟨i.1 + 1, by have := i.2; simp at this ⊢⟩, by simp⟩⟩
    intro heq
    have hv_in : v ∈ ({(w :: rest)[i.1]'(by omega), (w :: rest)[i.1 + 1]'(by omega)} : Finset ι) := by
      rw [heq]; simp
    have hvn : v ∉ w :: rest := (List.nodup_cons.mp hnd).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
    rcases hv_in with h | h <;> exact hvn (h ▸ List.getElem_mem _)
  · rintro ⟨hne, ⟨j, rfl⟩⟩
    by_cases hj0 : j.1 = 0
    · exfalso; apply hne; simp [hj0]
    · have hj_lt : j.1 < (v :: w :: rest).length - 1 := j.2
      have hj_w : j.1 - 1 < (w :: rest).length - 1 := by simp at hj_lt ⊢; omega
      refine ⟨⟨j.1 - 1, hj_w⟩, ?_⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have h1 : (v :: w :: rest)[j.1]'(by omega) = (w :: rest)[j.1 - 1]'(by omega) := by
        rw [list_getElem_congr (v :: w :: rest) (by omega) (by omega) hm,
          list_getElem_congr (w :: rest) (by omega) (by omega) (by omega : j.1 - 1 = m)]
        rfl
      have h2 : (v :: w :: rest)[j.1 + 1]'(by omega) = (w :: rest)[j.1 - 1 + 1]'(by omega) := by
        rw [list_getElem_congr (v :: w :: rest) (by omega) (by omega) (show j.1 + 1 = m + 2 by omega),
          list_getElem_congr (w :: rest) (by omega) (by omega) (by omega : j.1 - 1 + 1 = m + 1)]
        rfl
      rw [h1, h2]

lemma path_split_at {ι : Type*} [DecidableEq ι] {P : List ι}
    (hnd : P.Nodup) {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < P.length) :
    let P₁ := P.take (k + 1)
    let P₂ := P.drop k
    P₁.Nodup ∧ P₂.Nodup ∧ 2 ≤ P₁.length ∧ 2 ≤ P₂.length ∧
    (∀ (h1 : P₁ ≠ []) (hP : P ≠ []), P₁.head h1 = P.head hP ∧ P₁.getLast h1 = P[k]'(by omega)) ∧
    (∀ (h2 : P₂ ≠ []) (hP : P ≠ []), P₂.head h2 = P[k]'(by omega) ∧ P₂.getLast h2 = P.getLast hP) ∧
    pathEdges P₁ ∪ pathEdges P₂ = pathEdges P ∧
    Disjoint (pathEdges P₁) (pathEdges P₂) := by
  intro P₁ P₂
  have h1_len : P₁.length = k + 1 := List.length_take_of_le (by omega)
  have h2_len : P₂.length = P.length - k := List.length_drop
  have h1_nd : P₁.Nodup := hnd.sublist (List.take_sublist _ _)
  have h2_nd : P₂.Nodup := hnd.sublist (List.drop_sublist _ _)
  refine ⟨h1_nd, h2_nd, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro h1 hP
    rw [List.head_eq_getElem h1, List.head_eq_getElem hP, List.getLast_eq_getElem h1]
    exact ⟨by simp [P₁], by simp [P₁, h1_len]⟩
  · intro h2 hP
    rw [List.head_eq_getElem h2, List.getLast_eq_getElem h2, List.getLast_eq_getElem hP]
    refine ⟨by simp [P₂], ?_⟩
    simp only [P₂, List.getElem_drop]
    have hdrop : (List.drop k P).length = P.length - k := List.length_drop
    exact list_getElem_congr P (by omega) (by omega) (by omega)
  · ext e
    simp only [Finset.mem_union, mem_pathEdges_iff]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨⟨i.1, by omega⟩, ?_⟩
        simp [P₁]
      · refine ⟨⟨k + i.1, by omega⟩, ?_⟩
        simp only [P₂, List.getElem_drop, show k + (i.1 + 1) = k + i.1 + 1 by omega]
    · rintro ⟨j, rfl⟩
      by_cases hjk : j.1 < k
      · left; refine ⟨⟨j.1, by omega⟩, ?_⟩; simp [P₁]
      · right; refine ⟨⟨j.1 - k, by omega⟩, ?_⟩
        simp only [P₂, List.getElem_drop, Nat.add_sub_of_le (not_lt.mp hjk),
          show k + (j.1 - k + 1) = j.1 + 1 by omega]
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_pathEdges_iff] at he1 he2
    rcases he1 with ⟨i, rfl⟩
    rcases he2 with ⟨j, hj⟩
    have hP1 : ({P₁[i.1]'(by omega), P₁[i.1 + 1]'(by omega)} : Finset ι) =
        {P[i.1]'(by omega), P[i.1 + 1]'(by omega)} := by simp [P₁]
    have hP2 : ({P₂[j.1]'(by omega), P₂[j.1 + 1]'(by omega)} : Finset ι) =
        {P[k + j.1]'(by omega), P[k + (j.1 + 1)]'(by omega)} := by simp [P₂]
    rw [hP1, hP2] at hj
    have h1_mem : P[i.1]'(by omega) ∈ ({P[k + j.1]'(by omega), P[k + (j.1 + 1)]'(by omega)} : Finset ι) := by
      rw [hj]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1_mem
    rcases h1_mem with h | h
    · have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    · have := nodup_getElem_inj hnd (by omega) (by omega) h; omega

lemma cycle_split_chord {ι : Type*} [DecidableEq ι] {u : ι} {rest : List ι}
    (hnd : (u :: rest).Nodup) (hlen : 3 ≤ (u :: rest).length)
    {j : ℕ} (hj : j < (u :: rest).length)
    (hchord : ({u, (u :: rest)[j]'hj} : Finset ι) ∉ cycleEdges (u :: rest))
    (hne : u ≠ (u :: rest)[j]'hj) :
    let L := u :: rest
    let w := L[j]'hj
    let C₁ := L.take (j + 1)
    let C₂ := u :: L.drop j
    2 ≤ j ∧ j + 2 ≤ L.length ∧
    C₁.Nodup ∧ 3 ≤ C₁.length ∧ C₂.Nodup ∧ 3 ≤ C₂.length ∧
    ({u, w} : Finset ι) ∈ cycleEdges C₁ ∧ ({u, w} : Finset ι) ∈ cycleEdges C₂ ∧
    (cycleEdges C₁).erase {u, w} ∪ (cycleEdges C₂).erase {u, w} = cycleEdges L ∧
    Disjoint ((cycleEdges C₁).erase {u, w}) ((cycleEdges C₂).erase {u, w}) ∧
    (∀ z, z ∈ C₁ → z ∈ L) ∧ (∀ z, z ∈ C₂ → z ∈ L) ∧
    (∀ z ∈ L, z ∈ C₁ ∨ z ∈ C₂) ∧
    (∀ z, z ∈ C₁ → z ∈ C₂ → z = u ∨ z = w) := by
  intro L w C₁ C₂
  have hLlen : L.length = (u :: rest).length := rfl
  have hlenL : 3 ≤ L.length := hlen
  have hjL : j < L.length := hj
  have hj0 : j ≠ 0 := by intro h0; apply hne; simp [h0]
  have hj1 : j ≠ 1 := by
    intro h1; apply hchord
    rw [mem_cycleEdges_iff]
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hmod : (0 + 1) % L.length = 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [list_getElem_congr (u :: rest) (Nat.mod_lt _ (by omega)) (by omega) hmod]
    simp [h1]
  have hjlast : j ≠ L.length - 1 := by
    intro hl; apply hchord
    rw [mem_cycleEdges_iff]
    refine ⟨⟨L.length - 1, by omega⟩, ?_⟩
    have hmod : (L.length - 1 + 1) % L.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have h0 : L[(L.length - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = u := by
      rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod]; rfl
    have h1 : L[L.length - 1]'(by omega) = L[j]'hj := list_getElem_congr L (by omega) hj hl.symm
    change ({L[L.length - 1]'(by omega), L[(L.length - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Finset ι) = {u, L[j]'hj}
    rw [h0, h1, Finset.pair_comm]
  have hj_ge2 : 2 ≤ j := by omega
  have hj_le : j + 2 ≤ L.length := by omega
  have hC1_len : C₁.length = j + 1 := List.length_take_of_le (by omega)
  have hdrop_len : (L.drop j).length = L.length - j := List.length_drop
  have hC2_len : C₂.length = L.length - j + 1 := by simp [C₂]
  have hC1_nd : C₁.Nodup := hnd.sublist (List.take_sublist _ _)
  have hC2_nd : C₂.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd.sublist (List.drop_sublist _ _)⟩
    intro hu_drop
    obtain ⟨t, ht, htu⟩ := List.getElem_of_mem hu_drop
    rw [List.getElem_drop] at htu
    have h0_eq : L[0]'(by omega) = u := rfl
    have := nodup_getElem_inj hnd (by omega) (by omega) (htu.trans h0_eq.symm)
    omega
  have huw_C1 : ({u, w} : Finset ι) ∈ cycleEdges C₁ := by
    rw [mem_cycleEdges_iff]
    refine ⟨⟨j, by omega⟩, ?_⟩
    have hmod : (j + 1) % C₁.length = 0 := by rw [hC1_len, Nat.mod_self]
    rw [list_getElem_congr C₁ (Nat.mod_lt _ (by omega)) (by omega) hmod]
    simp only [C₁, List.getElem_take, L, List.getElem_cons_zero, Finset.pair_comm]
    rfl
  have huw_C2 : ({u, w} : Finset ι) ∈ cycleEdges C₂ := by
    rw [mem_cycleEdges_iff]
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hmod : (0 + 1) % C₂.length = 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [list_getElem_congr C₂ (Nat.mod_lt _ (by omega)) (by omega) hmod]
    simp [C₂, w]
  -- Characterize (cycleEdges C₁).erase {u, w} and (cycleEdges C₂).erase {u, w}
  have hC1_ne : C₁ ≠ [] := by intro h; rw [h] at hC1_len; simp at hC1_len
  have hC1_hd : C₁.head hC1_ne = u := by rw [List.head_eq_getElem hC1_ne]; simp [C₁, L]
  have hC1_lt : C₁.getLast hC1_ne = w := by rw [List.getLast_eq_getElem hC1_ne]; simp [C₁, hC1_len, w]
  have hC1_er : (cycleEdges C₁).erase {u, w} = pathEdges C₁ := by
    rw [← hC1_hd, ← hC1_lt]
    exact (cycle_erase_edge_to_path hC1_nd (by omega) hC1_ne).symm
  have hC2_er : (cycleEdges C₂).erase {u, w} =
      (Finset.univ : Finset (Fin (L.length - j))).image (fun t =>
        ({L[j + t.1]'(by omega), L[(j + t.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Finset ι)) := by
    ext e
    rw [Finset.mem_erase, mem_cycleEdges_iff, Finset.mem_image]
    constructor
    · rintro ⟨hne_uw, ⟨i, rfl⟩⟩
      have hi0 : i.1 ≠ 0 := by
        intro h0; apply hne_uw
        have hmod : (i.1 + 1) % C₂.length = 1 := by rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [list_getElem_congr C₂ i.2 (by omega) h0,
          list_getElem_congr C₂ (Nat.mod_lt _ (by omega)) (by omega) hmod]
        simp [C₂, w]
      refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have h1 : C₂[i.1]'i.2 = L[j + (i.1 - 1)]'(by omega) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        simp [C₂, hm]
      by_cases hlast : i.1 + 1 < C₂.length
      · have hmod1 : (i.1 + 1) % C₂.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
        have hmod2 : (j + (i.1 - 1) + 1) % L.length = j + i.1 := by
          rw [show j + (i.1 - 1) + 1 = j + i.1 by omega, Nat.mod_eq_of_lt (by omega)]
        have h2 : C₂[(i.1 + 1) % C₂.length]'(Nat.mod_lt _ (by omega)) =
            L[(j + (i.1 - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
          rw [list_getElem_congr C₂ (Nat.mod_lt _ (by omega)) hlast hmod1,
            list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod2]
          simp [C₂]
        rw [h1, h2]
      · have hi_eq : i.1 = L.length - j := by omega
        have hmod1 : (i.1 + 1) % C₂.length = 0 := by
          rw [show i.1 + 1 = C₂.length by omega, Nat.mod_self]
        have hmod2 : (j + (i.1 - 1) + 1) % L.length = 0 := by
          rw [show j + (i.1 - 1) + 1 = L.length by omega, Nat.mod_self]
        have h2 : C₂[(i.1 + 1) % C₂.length]'(Nat.mod_lt _ (by omega)) =
            L[(j + (i.1 - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
          rw [list_getElem_congr C₂ (Nat.mod_lt _ (by omega)) (by omega) hmod1,
            list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod2]
          rfl
        rw [h1, h2]
    · rintro ⟨t, _, rfl⟩
      refine ⟨?_, ⟨⟨t.1 + 1, by omega⟩, ?_⟩⟩
      · intro heq
        have hu_in : u ∈ ({L[j + t.1]'(by omega), L[(j + t.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Finset ι) := by
          rw [heq]; simp
        have hw_in : w ∈ ({L[j + t.1]'(by omega), L[(j + t.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Finset ι) := by
          rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hw_in
        have h0_eq : L[0]'(by omega) = u := rfl
        have hu_idx : (j + t.1 + 1) % L.length = 0 := by
          rcases hu_in with h | h
          · have := nodup_getElem_inj hnd (by omega) (by omega) (h0_eq.trans h); omega
          · exact (nodup_getElem_inj hnd (by omega) (Nat.mod_lt _ (by omega)) (h0_eq.trans h)).symm
        have ht_last : j + t.1 + 1 = L.length := by
          by_cases hlt : j + t.1 + 1 < L.length
          · rw [Nat.mod_eq_of_lt hlt] at hu_idx; omega
          · omega
        rcases hw_in with h | h
        · have := nodup_getElem_inj hnd hjL (by omega) h; omega
        · have := nodup_getElem_inj hnd hjL (Nat.mod_lt _ (by omega)) h; rw [hu_idx] at this; omega
      · have h1 : C₂[t.1 + 1]'(by omega) = L[j + t.1]'(by omega) := by simp [C₂]
        by_cases hlt : j + t.1 + 1 < L.length
        · have hmod1 : (t.1 + 1 + 1) % C₂.length = t.1 + 2 := Nat.mod_eq_of_lt (by omega)
          have hmod2 : (j + t.1 + 1) % L.length = j + t.1 + 1 := Nat.mod_eq_of_lt hlt
          have h2 : C₂[(t.1 + 1 + 1) % C₂.length]'(Nat.mod_lt _ (by omega)) =
              L[(j + t.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
            rw [list_getElem_congr C₂ (Nat.mod_lt _ (by omega)) (by omega) hmod1,
              list_getElem_congr L (Nat.mod_lt _ (by omega)) hlt hmod2]
            simp only [C₂, List.getElem_cons_succ, List.getElem_drop]
            exact list_getElem_congr L (by omega) hlt (by omega)
          rw [h1, h2]
        · have ht_eq : j + t.1 + 1 = L.length := by omega
          have hmod1 : (t.1 + 1 + 1) % C₂.length = 0 := by
            rw [show t.1 + 1 + 1 = C₂.length by omega, Nat.mod_self]
          have hmod2 : (j + t.1 + 1) % L.length = 0 := by rw [ht_eq, Nat.mod_self]
          have h2 : C₂[(t.1 + 1 + 1) % C₂.length]'(Nat.mod_lt _ (by omega)) =
              L[(j + t.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
            rw [list_getElem_congr C₂ (Nat.mod_lt _ (by omega)) (by omega) hmod1,
              list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod2]
            rfl
          rw [h1, h2]
  refine ⟨hj_ge2, hj_le, hC1_nd, by omega, hC2_nd, by omega, huw_C1, huw_C2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext e
    rw [Finset.mem_union, hC1_er, hC2_er, mem_pathEdges_iff, Finset.mem_image, mem_cycleEdges_iff]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨t, _, rfl⟩)
      · refine ⟨⟨i.1, by omega⟩, ?_⟩
        have hmod : (i.1 + 1) % L.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod]
        simp [C₁]
      · exact ⟨⟨j + t.1, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases hij : i.1 < j
      · left; refine ⟨⟨i.1, by omega⟩, ?_⟩
        have hmod : (i.1 + 1) % L.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod]
        simp [C₁]
      · right; refine ⟨⟨i.1 - j, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [Nat.add_sub_of_le (not_lt.mp hij)]
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rw [hC1_er, mem_pathEdges_iff] at he1
    rw [hC2_er, Finset.mem_image] at he2
    rcases he1 with ⟨i, rfl⟩
    rcases he2 with ⟨t, _, ht⟩
    have hi_lt : i.1 < j := by omega
    have h1_eq : ({C₁[i.1]'(by omega), C₁[i.1 + 1]'(by omega)} : Finset ι) =
        {L[i.1]'(by omega), L[i.1 + 1]'(by omega)} := by simp [C₁]
    rw [h1_eq] at ht
    have hmem : L[j + t.1]'(by omega) ∈ ({L[i.1]'(by omega), L[i.1 + 1]'(by omega)} : Finset ι) := by
      rw [← ht]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    · have hijt := nodup_getElem_inj hnd (by omega) (by omega) h
      have hmem2 : L[(j + t.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) ∈
          ({L[i.1]'(by omega), L[i.1 + 1]'(by omega)} : Finset ι) := by
        rw [← ht]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      have ht0 : t.1 = 0 := by omega
      have hmod : (j + t.1 + 1) % L.length = j + 1 := by
        rw [ht0, add_zero, Nat.mod_eq_of_lt (by omega)]
      rcases hmem2 with h2 | h2
      · have hidx := nodup_getElem_inj hnd (Nat.mod_lt _ (by omega)) (by omega) h2
        rw [hmod] at hidx; omega
      · have hidx := nodup_getElem_inj hnd (Nat.mod_lt _ (by omega)) (by omega) h2
        rw [hmod] at hidx; omega
  · intro z hz; exact List.mem_of_mem_take hz
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact List.mem_cons_self
    · exact List.mem_of_mem_drop hz'
  · intro z hz
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hz
    by_cases hmj : m ≤ j
    · left
      have hget : C₁[m]'(by omega) = L[m]'hm := by simp [C₁]
      rw [← hget]; exact List.getElem_mem _
    · right
      refine List.mem_cons_of_mem u ?_
      have hget : (L.drop j)[m - j]'(by omega) = L[m]'hm := by
        simp [List.getElem_drop, Nat.add_sub_of_le (by omega : j ≤ m)]
      rw [← hget]; exact List.getElem_mem _
  · intro z hz1 hz2
    obtain ⟨m1, hm1, hm1z⟩ := List.getElem_of_mem hz1
    rw [List.getElem_take] at hm1z
    rcases List.mem_cons.mp hz2 with rfl | hz2'
    · exact Or.inl rfl
    · obtain ⟨m2, hm2, hm2z⟩ := List.getElem_of_mem hz2'
      rw [List.getElem_drop] at hm2z
      have hidx := nodup_getElem_inj hnd (by omega) (by omega) (hm1z.trans hm2z.symm)
      have hm1_eq : m1 = j := by omega
      right; rw [← hm1z]; exact list_getElem_congr L (by omega) hjL hm1_eq

lemma cycle_subdivide_edge {ι : Type*} [DecidableEq ι] {u v w : ι} {rest : List ι}
    (hnd : (u :: v :: rest).Nodup) (hlen : 3 ≤ (u :: v :: rest).length) (hw : w ∉ u :: v :: rest) :
    (u :: w :: v :: rest).Nodup ∧ 4 ≤ (u :: w :: v :: rest).length ∧
    cycleEdges (u :: w :: v :: rest) =
      insert ({u, w} : Finset ι) (insert ({w, v} : Finset ι) ((cycleEdges (u :: v :: rest)).erase {u, v})) := by
  have hcons1 := List.nodup_cons.mp hnd
  have hnd' : (u :: w :: v :: rest).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_cons.mpr ⟨fun h => hw (List.mem_cons_of_mem u h), hcons1.2⟩⟩
    intro h; rcases List.mem_cons.mp h with rfl | h'
    · exact hw List.mem_cons_self
    · exact hcons1.1 h'
  refine ⟨hnd', by simp at hlen ⊢; omega, ?_⟩
  let A := u :: v :: rest
  let B := u :: w :: v :: rest
  have hlenA : A.length = rest.length + 2 := by simp [A]
  have hlenB : B.length = rest.length + 3 := by simp [B]
  have hA_eq : (u :: v :: rest).length = A.length := rfl
  have hB_eq : (u :: w :: v :: rest).length = B.length := rfl
  have hA3 : 3 ≤ A.length := hlen
  have hB4 : 4 ≤ B.length := by omega
  ext e
  simp only [Finset.mem_insert, Finset.mem_erase, mem_cycleEdges_iff]
  change (∃ i : Fin B.length, _) ↔ _
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi0 : i.1 = 0
    · left
      have hmod : (i.1 + 1) % B.length = 1 := by rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [list_getElem_congr B i.2 (by omega) hi0,
        list_getElem_congr B (Nat.mod_lt _ (by omega)) (by omega) hmod]
      rfl
    · by_cases hi1 : i.1 = 1
      · right; left
        have hmod : (i.1 + 1) % B.length = 2 := by rw [hi1, Nat.mod_eq_of_lt (by omega)]
        rw [list_getElem_congr B i.2 (by omega) hi1,
          list_getElem_congr B (Nat.mod_lt _ (by omega)) (by omega) hmod]
        rfl
      · right; right
        have hi2 : 2 ≤ i.1 := by omega
        refine ⟨?_, ⟨⟨i.1 - 1, by omega⟩, ?_⟩⟩
        · intro heq
          have hu_in : u ∈ ({B[i.1]'i.2, B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by omega))} : Finset ι) := by
            rw [heq]; simp
          have hv_in : v ∈ ({B[i.1]'i.2, B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by omega))} : Finset ι) := by
            rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
          have hB0 : B[0]'(by omega) = u := rfl
          have hB2 : B[2]'(by omega) = v := rfl
          have hu_idx : (i.1 + 1) % B.length = 0 := by
            rcases hu_in with h | h
            · have := nodup_getElem_inj hnd' (by omega) i.2 (hB0.trans h); omega
            · exact (nodup_getElem_inj hnd' (by omega) (Nat.mod_lt _ (by omega)) (hB0.trans h)).symm
          have hv_idx : i.1 = 2 := by
            rcases hv_in with h | h
            · exact (nodup_getElem_inj hnd' (by omega) i.2 (hB2.trans h)).symm
            · have := nodup_getElem_inj hnd' (by omega) (Nat.mod_lt _ (by omega)) (hB2.trans h)
              rw [hu_idx] at this; omega
          have hlast : i.1 + 1 = B.length := by
            by_cases hlt : i.1 + 1 < B.length
            · rw [Nat.mod_eq_of_lt hlt] at hu_idx; omega
            · omega
          omega
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi2
          have h1 : A[i.1 - 1]'(by omega) = B[i.1]'i.2 := by
            rw [list_getElem_congr A (by omega) (by omega) (show i.1 - 1 = m + 1 by omega),
              list_getElem_congr B i.2 (by omega) (show i.1 = m + 2 by omega)]
            rfl
          by_cases hlt : i.1 + 1 < B.length
          · have hmod1 : (i.1 - 1 + 1) % A.length = i.1 := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
            have hmod2 : (i.1 + 1) % B.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
            have h2 : A[(i.1 - 1 + 1) % A.length]'(Nat.mod_lt _ (by omega)) =
                B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) := by
              rw [list_getElem_congr A (Nat.mod_lt _ (by omega)) (by omega) (by rw [hmod1]; omega : (i.1 - 1 + 1) % A.length = m + 2),
                list_getElem_congr B (Nat.mod_lt _ (by omega)) (by omega) (by rw [hmod2]; omega : (i.1 + 1) % B.length = m + 3)]
              rfl
            rw [h1, h2]
          · have hlast : i.1 + 1 = B.length := by omega
            have hmod1 : (i.1 - 1 + 1) % A.length = 0 := by
              rw [Nat.sub_add_cancel (by omega), show i.1 = A.length by omega, Nat.mod_self]
            have hmod2 : (i.1 + 1) % B.length = 0 := by rw [hlast, Nat.mod_self]
            have h2 : A[(i.1 - 1 + 1) % A.length]'(Nat.mod_lt _ (by omega)) =
                B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) := by
              rw [list_getElem_congr A (Nat.mod_lt _ (by omega)) (by omega) hmod1,
                list_getElem_congr B (Nat.mod_lt _ (by omega)) (by omega) hmod2]
              rfl
            rw [h1, h2]
  · rintro (rfl | rfl | ⟨hne, ⟨j, rfl⟩⟩)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      have hmod : (0 + 1) % B.length = 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [list_getElem_congr B (Nat.mod_lt _ (by omega)) (by omega) hmod]; rfl
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have hmod : (1 + 1) % B.length = 2 := Nat.mod_eq_of_lt (by omega)
      rw [list_getElem_congr B (Nat.mod_lt _ (by omega)) (by omega) hmod]; rfl
    · have hj0 : j.1 ≠ 0 := by
        intro h0; apply hne
        have hmod : (j.1 + 1) % A.length = 1 := by rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [list_getElem_congr A j.2 (by omega) h0,
          list_getElem_congr A (Nat.mod_lt _ (by omega)) (by omega) hmod]
        rfl
      refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have h1 : B[j.1 + 1]'(by omega) = A[j.1]'j.2 := by
        rw [list_getElem_congr B (by omega) (by omega) (show j.1 + 1 = m + 2 by omega),
          list_getElem_congr A j.2 (by omega) hm]
        rfl
      by_cases hlt : j.1 + 1 < A.length
      · have hmod1 : (j.1 + 1 + 1) % B.length = m + 3 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hmod2 : (j.1 + 1) % A.length = m + 2 := by rw [Nat.mod_eq_of_lt hlt]; omega
        have h2 : B[(j.1 + 1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) =
            A[(j.1 + 1) % A.length]'(Nat.mod_lt _ (by omega)) := by
          rw [list_getElem_congr B (Nat.mod_lt _ (by omega)) (by omega) hmod1,
            list_getElem_congr A (Nat.mod_lt _ (by omega)) (by omega) hmod2]
          rfl
        rw [h1, h2]
      · have hlast : j.1 + 1 = A.length := by omega
        have hmod1 : (j.1 + 1 + 1) % B.length = 0 := by
          rw [show j.1 + 1 + 1 = B.length by omega, Nat.mod_self]
        have hmod2 : (j.1 + 1) % A.length = 0 := by rw [hlast, Nat.mod_self]
        have h2 : B[(j.1 + 1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) =
            A[(j.1 + 1) % A.length]'(Nat.mod_lt _ (by omega)) := by
          rw [list_getElem_congr B (Nat.mod_lt _ (by omega)) (by omega) hmod1,
            list_getElem_congr A (Nat.mod_lt _ (by omega)) (by omega) hmod2]
          rfl
        rw [h1, h2]

-- ============================================================================
-- Section 4: F2 Chain Complex (Euler <= 1 and H1 = 0 for chi = 1)
-- ============================================================================

lemma dualConnected_verts_connected {r : ℕ} {F : Finset (Finset (Fin r))}
    (hconn : DualConnected F) :
    ∀ u ∈ triVerts F, ∀ v ∈ triVerts F,
      Relation.ReflTransGen (fun a b => ({a, b} : Finset (Fin r)) ∈ triEdges F) u v := by
  intro u hu v hv
  obtain ⟨Tu, hTu, huTu⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨Tv, hTv, hvTv⟩ := (Finset.mem_filter.mp hv).2
  have hpath := hconn Tu hTu Tv hTv
  have htri_conn : ∀ T ∈ F, ∀ a ∈ T, ∀ b ∈ T,
      Relation.ReflTransGen (fun x y => ({x, y} : Finset (Fin r)) ∈ triEdges F) a b := by
    intro T hT a ha b hb
    by_cases hab : a = b
    · subst hab; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.card_pair hab, T, hT, ?_⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  suffices ∀ A B, Relation.ReflTransGen (DualAdj F) A B → A ∈ F → B ∈ F →
      ∀ a ∈ A, ∀ b ∈ B,
        Relation.ReflTransGen (fun x y => ({x, y} : Finset (Fin r)) ∈ triEdges F) a b by
    exact this Tu Tv hpath hTu hTv u huTu v hvTv
  intro A B hAB
  induction hAB with
  | refl =>
    intro hA _ a ha b hb
    exact htri_conn A hA a ha b hb
  | @tail B C _ hBC ih =>
    intro hA hC a ha c hc
    obtain ⟨hB, _, hcard⟩ := hBC
    have hne : (B ∩ C).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hne
    rw [Finset.mem_inter] at hw
    exact (ih hA hB a ha w hw.1).trans (htri_conn C hC w hw.2 c hc)

lemma f2_chain_complex_bounds {r : ℕ} {F : Finset (Finset (Fin r))}
    (hF_ne : F.Nonempty)
    (hF_card : ∀ T ∈ F, T.card = 3)
    (hdeg : ∀ e ∈ triEdges F, triDeg F e = 1 ∨ triDeg F e = 2)
    (hbdry : ∃ e ∈ triEdges F, triDeg F e = 1)
    (hconn : DualConnected F) :
    (triVerts F).card + F.card ≤ (triEdges F).card + 1 ∧
    (∀ S ⊆ F, (∀ e ∈ triEdges F, Even (S.filter (fun T => e ⊆ T)).card) → S = ∅) ∧
    ((triVerts F).card + F.card = (triEdges F).card + 1 →
      ∀ Z ⊆ triEdges F, (∀ v ∈ triVerts F, Even (Z.filter (fun e => v ∈ e)).card) →
        ∃ S ⊆ F, ∀ e ∈ triEdges F, (e ∈ Z ↔ Odd (S.filter (fun T => e ⊆ T)).card)) := by
  let V := triVerts F
  let E := triEdges F
  let d1 : (↥E → ZMod 2) →ₗ[ZMod 2] (↥V → ZMod 2) :=
    { toFun := fun f v => ∑ e : ↥E, if v.1 ∈ e.1 then f e else 0
      map_add' := fun f g => by
        ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun e _ => by split_ifs <;> simp)
      map_smul' := fun c f => by
        ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun e _ => by split_ifs <;> simp) }
  let d2 : (↥F → ZMod 2) →ₗ[ZMod 2] (↥E → ZMod 2) :=
    { toFun := fun g e => ∑ T : ↥F, if e.1 ⊆ T.1 then g T else 0
      map_add' := fun f g => by
        ext e; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun T _ => by split_ifs <;> simp)
      map_smul' := fun c f => by
        ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun T _ => by split_ifs <;> simp) }
  let sumMap : (↥V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f => ∑ v : ↥V, f v
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.mul_sum] }
  -- 1. d1 ∘ d2 = 0 (range d2 ≤ ker d1)
  have hcomp_zero : LinearMap.range d2 ≤ LinearMap.ker d1 := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    ext v
    change ∑ e : ↥E, (if v.1 ∈ e.1 then ∑ T : ↥F, (if e.1 ⊆ T.1 then g T else 0) else 0) = 0
    have h1 : ∀ e : ↥E, (if v.1 ∈ e.1 then ∑ T : ↥F, (if e.1 ⊆ T.1 then g T else 0) else 0) =
        ∑ T : ↥F, if v.1 ∈ e.1 ∧ e.1 ⊆ T.1 then g T else 0 := by
      intro e; split_ifs with hv
      · exact Finset.sum_congr rfl (fun T _ => by simp [hv])
      · simp [hv]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun T _ => ?_)
    by_cases hvT : v.1 ∈ T.1
    · obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp (hF_card T.1 T.2)
      have hv_cases : v.1 = a ∨ v.1 = b ∨ v.1 = c := by
        have := hvT; rw [hTeq] at this; simpa using this
      -- There are exactly 2 edges e ∈ E with v.1 ∈ e ∧ e ⊆ T.1
      have hpair_card : (Finset.univ.filter (fun e : ↥E => v.1 ∈ e.1 ∧ e.1 ⊆ T.1)).card = 2 := by
        have hsub : ∃ x y : Fin r, x ≠ y ∧ v.1 ≠ x ∧ v.1 ≠ y ∧ T.1 = {v.1, x, y} := by
          rcases hv_cases with h | h | h
          · exact ⟨b, c, hbc, h ▸ hab, h ▸ hac, by rw [h, hTeq]⟩
          · exact ⟨a, c, hac, h ▸ hab.symm, h ▸ hbc, by
              rw [h, hTeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
          · exact ⟨a, b, hab, h ▸ hac.symm, h ▸ hbc.symm, by
              rw [h, hTeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
        obtain ⟨x, y, hxy, hvx, hvy, hT'⟩ := hsub
        have he1 : ({v.1, x} : Finset (Fin r)) ∈ E :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            Finset.card_pair hvx, T.1, T.2, by
              rw [hT']; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
        have he2 : ({v.1, y} : Finset (Fin r)) ∈ E :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            Finset.card_pair hvy, T.1, T.2, by
              rw [hT']; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
        have hfilt : Finset.univ.filter (fun e : ↥E => v.1 ∈ e.1 ∧ e.1 ⊆ T.1) =
            {⟨{v.1, x}, he1⟩, ⟨{v.1, y}, he2⟩} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Subtype.ext_iff]
          constructor
          · rintro ⟨hve, heT⟩
            have hec : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
            obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp hec
            rw [heq] at hve heT
            have hv_pq : v.1 = p ∨ v.1 = q := by simpa using hve
            have hsub' : ∀ z ∈ ({p, q} : Finset (Fin r)), z = v.1 ∨ z = x ∨ z = y := by
              intro z hz; have := heT hz; rw [hT'] at this; simpa using this
            rcases hv_pq with rfl | rfl
            · rcases hsub' q (by simp) with h | h | h
              · exact absurd h.symm hpq
              · left; rw [heq, h]
              · right; rw [heq, h]
            · rcases hsub' p (by simp) with h | h | h
              · exact absurd h hpq
              · left; rw [heq, h, Finset.pair_comm]
              · right; rw [heq, h, Finset.pair_comm]
          · rintro (heq | heq)
            · rw [heq]; exact ⟨by simp, by
                rw [hT']; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
            · rw [heq]; exact ⟨by simp, by
                rw [hT']; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
        rw [hfilt]
        refine Finset.card_pair ?_
        intro heq
        have hval : ({v.1, x} : Finset (Fin r)) = {v.1, y} := congr_arg Subtype.val heq
        have hx_in : x ∈ ({v.1, y} : Finset (Fin r)) := by rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with h | h
        · exact hvx h.symm
        · exact hxy h
      rw [← Finset.sum_filter, Finset.sum_const, hpair_card]
      have h20 : (2 : ZMod 2) = 0 := by decide
      change (2 : ℕ) • g T = 0
      rw [nsmul_eq_mul]; change (2 : ZMod 2) * g T = 0; rw [h20, zero_mul]
    · refine Finset.sum_eq_zero (fun e _ => ?_)
      simp only [ite_eq_right_iff]
      rintro ⟨hve, heT⟩
      exact absurd (heT hve) hvT
  -- 2. ker d2 = ⊥
  have hker_d2 : LinearMap.ker d2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    rw [LinearMap.mem_ker] at hg
    have hg_adj : ∀ A B : ↥F, DualAdj F A.1 B.1 → g A = g B := by
      intro A B ⟨_, _, hcard⟩
      have heE : A.1 ∩ B.1 ∈ E :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hcard,
          A.1, A.2, Finset.inter_subset_left⟩
      have hneAB : A ≠ B := by
        intro heq
        have hA3 := hF_card A.1 A.2
        rw [heq] at hA3
        rw [heq, Finset.inter_self] at hcard; omega
      have hsub_pair : F.filter (fun T => A.1 ∩ B.1 ⊆ T) = {A.1, B.1} := by
        have hsub2 : ({A.1, B.1} : Finset (Finset (Fin r))) ⊆ F.filter (fun T => A.1 ∩ B.1 ⊆ T) := by
          intro T hT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hT
          rcases hT with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨A.2, Finset.inter_subset_left⟩
          · exact Finset.mem_filter.mpr ⟨B.2, Finset.inter_subset_right⟩
        have hcard_le : (F.filter (fun T => A.1 ∩ B.1 ⊆ T)).card ≤ 2 := by
          have hd := hdeg _ heE
          dsimp only [triDeg] at hd
          omega
        exact (Finset.eq_of_subset_of_card_le hsub2
          (by rw [Finset.card_pair (fun h => hneAB (Subtype.ext h))]; exact hcard_le)).symm
      have he_zero := congr_fun hg ⟨A.1 ∩ B.1, heE⟩
      change ∑ T : ↥F, (if A.1 ∩ B.1 ⊆ T.1 then g T else 0) = 0 at he_zero
      rw [← Finset.sum_filter] at he_zero
      have hfilt_eq : Finset.univ.filter (fun T : ↥F => A.1 ∩ B.1 ⊆ T.1) = {A, B} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        have hmem : T.1 ∈ F.filter (fun X => A.1 ∩ B.1 ⊆ X) ↔ T.1 ∈ ({A.1, B.1} : Finset _) := by
          rw [hsub_pair]
        simp only [Finset.mem_filter, T.2, true_and, Finset.mem_insert, Finset.mem_singleton] at hmem
        rw [hmem, Subtype.ext_iff, Subtype.ext_iff]
      rw [hfilt_eq, Finset.sum_pair hneAB] at he_zero
      have hchar : g A + g A = 0 := by
        have h20 : (2 : ZMod 2) = 0 := by decide
        have : g A + g A = (2 : ZMod 2) * g A := by ring
        rw [this, h20, zero_mul]
      calc g A = g A + (g A + g B) := by rw [he_zero, add_zero]
        _ = (g A + g A) + g B := by abel
        _ = g B := by rw [hchar, zero_add]
    obtain ⟨e₀, he₀E, he₀1⟩ := hbdry
    obtain ⟨T₀, hT₀⟩ := Finset.card_eq_one.mp he₀1
    have hT₀_mem : T₀ ∈ F.filter (fun T => e₀ ⊆ T) := by rw [hT₀]; simp
    obtain ⟨hT₀F, he₀T₀⟩ := Finset.mem_filter.mp hT₀_mem
    have hgT₀ : g ⟨T₀, hT₀F⟩ = 0 := by
      have he_zero := congr_fun hg ⟨e₀, he₀E⟩
      change ∑ T : ↥F, (if e₀ ⊆ T.1 then g T else 0) = 0 at he_zero
      rw [← Finset.sum_filter] at he_zero
      have hfilt_eq : Finset.univ.filter (fun T : ↥F => e₀ ⊆ T.1) = {⟨T₀, hT₀F⟩} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff]
        have hmem : T.1 ∈ F.filter (fun X => e₀ ⊆ X) ↔ T.1 ∈ ({T₀} : Finset _) := by rw [hT₀]
        simpa [T.2] using hmem
      rw [hfilt_eq, Finset.sum_singleton] at he_zero
      exact he_zero
    ext T
    have hpath := hconn T₀ hT₀F T.1 T.2
    suffices ∀ A B, Relation.ReflTransGen (DualAdj F) A B → ∀ (hA : A ∈ F) (hB : B ∈ F),
        g ⟨A, hA⟩ = g ⟨B, hB⟩ by
      rw [← this T₀ T.1 hpath hT₀F T.2, hgT₀]; rfl
    intro A B hAB
    induction hAB with
    | refl => intro hA hB; rfl
    | @tail B C _ hBC ih =>
      intro hA hC
      exact (ih hA hBC.1).trans (hg_adj ⟨B, hBC.1⟩ ⟨C, hC⟩ hBC)
  -- 3. ker sumMap ≤ range d1
  obtain ⟨T_base, hT_base⟩ := hF_ne
  obtain ⟨v₀_val, hv₀_T⟩ := Finset.card_pos.mp (by rw [hF_card T_base hT_base]; omega)
  have hv₀V : v₀_val ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, T_base, hT_base, hv₀_T⟩
  let v₀ : ↥V := ⟨v₀_val, hv₀V⟩
  have hker_sum_le : LinearMap.ker sumMap ≤ LinearMap.range d1 := by
    -- For every v : V, Pi.single v₀ 1 + Pi.single v 1 ∈ range d1
    let pv : ↥V → (↥V → ZMod 2) := fun u => Pi.single (M := fun _ => ZMod 2) u (1 : ZMod 2)
    have hpair_mem : ∀ v : ↥V, pv v₀ + pv v ∈ LinearMap.range d1 := by
      intro v
      have hpath := dualConnected_verts_connected hconn v₀.1 v₀.2 v.1 v.2
      suffices ∀ a b, Relation.ReflTransGen (fun x y => ({x, y} : Finset (Fin r)) ∈ E) a b →
          ∀ (ha : a ∈ V) (hb : b ∈ V),
            pv ⟨a, ha⟩ + pv ⟨b, hb⟩ ∈ LinearMap.range d1 by
        exact this v₀.1 v.1 hpath v₀.2 v.2
      intro a b hpath
      induction hpath with
      | refl =>
        intro ha hb
        have hzero : pv ⟨a, ha⟩ + pv ⟨a, hb⟩ = 0 := by
          ext z; simp only [pv, Pi.add_apply, Pi.zero_apply]
          by_cases hz : z = ⟨a, ha⟩
          · subst hz; simp; decide
          · simp [hz]
        rw [hzero]; exact Submodule.zero_mem _
      | @tail b c _ hbc ih =>
        intro ha hc
        have hbV : b ∈ V := by
          obtain ⟨_, T, hTF, hsub⟩ := (Finset.mem_filter.mp hbc).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, hTF, hsub (by simp)⟩
        have hstep : pv ⟨b, hbV⟩ + pv ⟨c, hc⟩ ∈ LinearMap.range d1 := by
          refine ⟨Pi.single (M := fun _ => ZMod 2) ⟨{b, c}, hbc⟩ 1, ?_⟩
          have hbc_ne : b ≠ c := by
            intro heq
            have hc2 := (Finset.mem_filter.mp hbc).2.1
            rw [heq, Finset.pair_eq_singleton, Finset.card_singleton] at hc2; omega
          ext z
          change (∑ e : ↥E, if z.1 ∈ e.1 then Pi.single (M := fun _ => ZMod 2) ⟨{b, c}, hbc⟩ 1 e else 0) =
            (pv ⟨b, hbV⟩ + pv ⟨c, hc⟩) z
          rw [Finset.sum_eq_single ⟨{b, c}, hbc⟩]
          · simp only [pv, Pi.single_eq_same, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply]
            by_cases hzb : z = ⟨b, hbV⟩
            · subst hzb
              have hzc : (⟨b, hbV⟩ : ↥V) ≠ ⟨c, hc⟩ := fun h => hbc_ne (congr_arg Subtype.val h)
              simp [hzc]
            · by_cases hzc : z = ⟨c, hc⟩
              · subst hzc; simp [hzb]
              · have h1 : z.1 ≠ b := fun h => hzb (Subtype.ext h)
                have h2 : z.1 ≠ c := fun h => hzc (Subtype.ext h)
                simp [h1, h2, hzb, hzc]
          · intro e _ hne
            simp [Pi.single_eq_of_ne hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hadd := (LinearMap.range d1).add_mem (ih ha hbV) hstep
        convert hadd using 1
        ext z
        simp only [Pi.add_apply]
        have hchar_b : pv ⟨b, hbV⟩ z + pv ⟨b, hbV⟩ z = 0 := by
          have h20 : (2 : ZMod 2) = 0 := by decide
          have : pv ⟨b, hbV⟩ z + pv ⟨b, hbV⟩ z = (2 : ZMod 2) * pv ⟨b, hbV⟩ z := by ring
          rw [this, h20, zero_mul]
        calc pv ⟨a, ha⟩ z + pv ⟨c, hc⟩ z
            = pv ⟨a, ha⟩ z + (pv ⟨b, hbV⟩ z + pv ⟨b, hbV⟩ z) + pv ⟨c, hc⟩ z := by rw [hchar_b, add_zero]
          _ = pv ⟨a, ha⟩ z + pv ⟨b, hbV⟩ z + (pv ⟨b, hbV⟩ z + pv ⟨c, hc⟩ z) := by abel
    intro f hf
    rw [LinearMap.mem_ker] at hf
    have hlin : f = ∑ v : ↥V, f v • (pv v₀ + pv v) := by
      ext z
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib]
      have h1 : ∑ v : ↥V, f v * pv v₀ z = 0 := by
        rw [← Finset.sum_mul]
        change sumMap f * _ = 0
        rw [hf, zero_mul]
      have h2 : ∑ v : ↥V, f v * pv v z = f z := by
        rw [Finset.sum_eq_single z]
        · simp [pv]
        · intro v _ hvz; simp [pv, Pi.single_eq_of_ne (Ne.symm hvz)]
        · intro hnot; exact absurd (Finset.mem_univ z) hnot
      rw [h1, zero_add, h2]
    rw [hlin]
    exact Submodule.sum_mem _ (fun v _ => Submodule.smul_mem _ _ (hpair_mem v))
  -- 4. Dimension counting via rank-nullity over ZMod 2
  have hsum_surj : LinearMap.range sumMap = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨Pi.single (M := fun _ => ZMod 2) v₀ c, ?_⟩
    change ∑ v : ↥V, Pi.single (M := fun _ => ZMod 2) v₀ c v = c
    rw [Finset.sum_eq_single v₀]
    · simp
    · intro v _ hv; simp [Pi.single_eq_of_ne hv]
    · intro hnot; exact absurd (Finset.mem_univ v₀) hnot
  have hrank_sum := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hsum_surj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrank_sum
  have hrank_d2 := LinearMap.finrank_range_add_finrank_ker d2
  rw [hker_d2, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrank_d2
  have hrank_d1 := LinearMap.finrank_range_add_finrank_ker d1
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrank_d1
  have hle1 : Module.finrank (ZMod 2) (LinearMap.ker sumMap) ≤ Module.finrank (ZMod 2) (LinearMap.range d1) :=
    Submodule.finrank_mono hker_sum_le
  have hle2 : Module.finrank (ZMod 2) (LinearMap.range d2) ≤ Module.finrank (ZMod 2) (LinearMap.ker d1) :=
    Submodule.finrank_mono hcomp_zero
  have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨v₀_val, hv₀V⟩
  have h20 : (2 : ZMod 2) = 0 := by decide
  refine ⟨by dsimp only [V, E] at *; omega, ?_, ?_⟩
  · -- ker d2 = 0 in Finset form
    intro S hSF hSeven
    let g : ↥F → ZMod 2 := fun T => if T.1 ∈ S then 1 else 0
    have hg_ker : g ∈ LinearMap.ker d2 := by
      rw [LinearMap.mem_ker]
      ext e
      change ∑ T : ↥F, (if e.1 ⊆ T.1 then (if T.1 ∈ S then (1 : ZMod 2) else 0) else 0) = 0
      have hsum_eq : ∑ T : ↥F, (if e.1 ⊆ T.1 then (if T.1 ∈ S then (1 : ZMod 2) else 0) else 0) =
          ((S.filter (fun T => e.1 ⊆ T)).card : ZMod 2) := by
        rw [Finset.sum_coe_sort F (fun T => if e.1 ⊆ T then (if T ∈ S then (1 : ZMod 2) else 0) else 0)]
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        symm
        rw [← Finset.sum_subset ((Finset.filter_subset (fun T => e.1 ⊆ T) S).trans hSF)]
        · refine Finset.sum_congr rfl (fun T hT => ?_)
          obtain ⟨hTS, heT⟩ := Finset.mem_filter.mp hT
          simp [hTS, heT]
        · intro T _ hnot
          simp only [Finset.mem_filter, not_and] at hnot
          by_cases h1 : e.1 ⊆ T <;> by_cases h2 : T ∈ S <;> simp_all
      rw [hsum_eq]
      obtain ⟨k, hk⟩ := hSeven e.1 e.2
      rw [hk, show k + k = 2 * k by omega, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from h20, zero_mul]
    rw [hker_d2, Submodule.mem_bot] at hg_ker
    ext T
    simp only [Finset.notMem_empty, iff_false]
    intro hTS
    have h0 := congr_fun hg_ker ⟨T, hSF hTS⟩
    simp [g, hTS] at h0
  · -- H1 = 0 when chi = 1
    intro hchi Z hZE hZeven
    have hfr_eq : Module.finrank (ZMod 2) (LinearMap.range d2) =
        Module.finrank (ZMod 2) (LinearMap.ker d1) := by dsimp only [V, E] at *; omega
    have hrange_eq : LinearMap.range d2 = LinearMap.ker d1 :=
      Submodule.eq_of_le_of_finrank_eq hcomp_zero hfr_eq
    let z : ↥E → ZMod 2 := fun e => if e.1 ∈ Z then 1 else 0
    have hz_ker : z ∈ LinearMap.ker d1 := by
      rw [LinearMap.mem_ker]
      ext v
      change ∑ e : ↥E, (if v.1 ∈ e.1 then (if e.1 ∈ Z then (1 : ZMod 2) else 0) else 0) = 0
      have hsum_eq : ∑ e : ↥E, (if v.1 ∈ e.1 then (if e.1 ∈ Z then (1 : ZMod 2) else 0) else 0) =
          ((Z.filter (fun e => v.1 ∈ e)).card : ZMod 2) := by
        rw [Finset.sum_coe_sort E (fun e => if v.1 ∈ e then (if e ∈ Z then (1 : ZMod 2) else 0) else 0)]
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        symm
        rw [← Finset.sum_subset ((Finset.filter_subset (fun e => v.1 ∈ e) Z).trans hZE)]
        · refine Finset.sum_congr rfl (fun e hE => ?_)
          obtain ⟨hEZ, hve⟩ := Finset.mem_filter.mp hE
          simp [hEZ, hve]
        · intro e _ hnot
          simp only [Finset.mem_filter, not_and] at hnot
          by_cases h1 : v.1 ∈ e <;> by_cases h2 : e ∈ Z <;> simp_all
      rw [hsum_eq]
      obtain ⟨k, hk⟩ := hZeven v.1 v.2
      rw [hk, show k + k = 2 * k by omega, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from h20, zero_mul]
    rw [← hrange_eq] at hz_ker
    obtain ⟨g, hg⟩ := hz_ker
    let S : Finset (Finset (Fin r)) := F.filter (fun T => ∃ hT : T ∈ F, g ⟨T, hT⟩ = 1)
    refine ⟨S, Finset.filter_subset _ F, fun e heE => ?_⟩
    have hge := congr_fun hg ⟨e, heE⟩
    change (∑ T : ↥F, if e ⊆ T.1 then g T else 0) = (if e ∈ Z then (1 : ZMod 2) else 0) at hge
    have hcard_mod : ((S.filter (fun T => e ⊆ T)).card : ZMod 2) =
        ∑ T : ↥F, if e ⊆ T.1 then g T else 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      have h1 : ∑ T : ↥F, (if e ⊆ T.1 then g T else 0) =
          ∑ T ∈ F, (if hT : T ∈ F then (if e ⊆ T then g ⟨T, hT⟩ else 0) else 0) := by
        rw [← Finset.sum_attach F]
        change ∑ T ∈ F.attach, _ = _
        refine Finset.sum_congr rfl (fun T _ => by simp [T.2])
      rw [h1]
      rw [← Finset.sum_subset ((Finset.filter_subset (fun T => e ⊆ T) S).trans
        (Finset.filter_subset (fun T => ∃ hT : T ∈ F, g ⟨T, hT⟩ = 1) F))]
      · refine Finset.sum_congr rfl (fun T hT => ?_)
        have hTF : T ∈ F := (Finset.filter_subset _ F) ((Finset.filter_subset _ S) hT)
        obtain ⟨hTS, heT⟩ := Finset.mem_filter.mp hT
        obtain ⟨_, _, hg1⟩ := Finset.mem_filter.mp hTS
        simp [hTF, heT, hg1]
      · intro T hTF hnot
        simp only [Finset.mem_filter, not_and] at hnot
        by_cases heT : e ⊆ T
        · have hng1 : g ⟨T, hTF⟩ ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hTF, hTF, h⟩) heT
          have hg0 : g ⟨T, hTF⟩ = 0 := by
            have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
            exact (hval (g ⟨T, hTF⟩)).resolve_right hng1
          simp [hTF, heT, hg0]
        · simp [hTF, heT]
    rw [← hcard_mod] at hge
    have hmod2 : ∀ n : ℕ, ((n : ZMod 2) = 1 ↔ Odd n) := by
      intro n
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · constructor
        · intro h
          rw [show k + k = 2 * k by omega, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from h20, zero_mul] at h
          exact absurd h zero_ne_one
        · rintro ⟨m, hm⟩; omega
      · constructor
        · intro _; exact ⟨k, rfl⟩
        · intro _
          rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from h20, zero_mul, zero_add, Nat.cast_one]
    by_cases heZ : e ∈ Z
    · simp only [heZ, ↓reduceIte, true_iff] at hge ⊢
      exact (hmod2 _).mp hge
    · simp only [heZ, ↓reduceIte, false_iff] at hge ⊢
      intro hodd
      have h1 := (hmod2 _).mpr hodd
      rw [hge] at h1
      exact zero_ne_one h1

-- ============================================================================
-- Section 5: Combinatorial 2-Disks and Constructibility by Strong Induction
-- ============================================================================

structure IsDisk {r : ℕ} (F : Finset (Finset (Fin r))) (C : List (Fin r)) : Prop where
  hF_ne : F.Nonempty
  hF_card : ∀ T ∈ F, T.card = 3
  hC_nodup : C.Nodup
  hC_len : 3 ≤ C.length
  hC_sub : cycleEdges C ⊆ triEdges F
  hdeg_bdry : ∀ e ∈ cycleEdges C, triDeg F e = 1
  hdeg_int : ∀ e ∈ triEdges F, e ∉ cycleEdges C → triDeg F e = 2
  hlink_int : ∀ v ∈ triVerts F, v ∉ C →
    ∃ L : List (Fin r), L.Nodup ∧ 3 ≤ L.length ∧ v ∉ L ∧
      ∀ u w : Fin r, u ≠ w → (({v, u, w} : Finset (Fin r)) ∈ F ↔ ({u, w} : Finset (Fin r)) ∈ cycleEdges L)
  hlink_bdry : ∀ v ∈ C,
    ∃ P : List (Fin r), P.Nodup ∧ 2 ≤ P.length ∧ v ∉ P ∧
      ∀ (hne : P ≠ []),
        ({v, P.head hne} : Finset (Fin r)) ∈ cycleEdges C ∧
        ({v, P.getLast hne} : Finset (Fin r)) ∈ cycleEdges C ∧
        P.head hne ≠ P.getLast hne ∧
        ∀ u w : Fin r, u ≠ w → (({v, u, w} : Finset (Fin r)) ∈ F ↔ ({u, w} : Finset (Fin r)) ∈ pathEdges P)
  hconn : DualConnected F
  hchi : (triVerts F).card + F.card = (triEdges F).card + 1

lemma constructible_path2 {ι : Type*} [DecidableEq ι] {u w v : ι}
    (huw : u ≠ w) (hwv : w ≠ v) (huv : u ≠ v)
    (K : PreAbstractSimplicialComplex ι)
    (hfaces : K.faces = {f : Finset ι | f = {u} ∨ f = {w} ∨ f = {v} ∨ f = {u, w} ∨ f = {w, v}}) :
    Constructible 2 K := by
  let p : ℕ → ι := fun i => if i = 0 then u else if i = 1 then w else v
  have hinj : ∀ a ≤ 2, ∀ b ≤ 2, p a = p b → a = b := by
    intro a ha b hb h
    interval_cases a <;> interval_cases b <;> simp [p] at h ⊢
    · exact absurd h huw
    · exact absurd h huv
    · exact absurd h.symm huw
    · exact absurd h hwv
    · exact absurd h.symm huv
    · exact absurd h.symm hwv
  obtain ⟨Kp, hKp_f, hKp_c⟩ := exists_constructible_path p 2 (by omega) hinj
  refine constructible_congr rfl ?_ hKp_c
  rw [hKp_f, hfaces]
  ext f
  simp only [Set.mem_ofPred]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · interval_cases i <;> simp [p]
    · interval_cases i <;> simp [p]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨0, by omega, by simp [p]⟩
    · exact Or.inl ⟨1, by omega, by simp [p]⟩
    · exact Or.inl ⟨2, by omega, by simp [p]⟩
    · exact Or.inr ⟨0, by omega, by simp [p]⟩
    · exact Or.inr ⟨1, by omega, by simp [p]⟩

lemma tri_deg_one_unique {r : ℕ} {F : Finset (Finset (Fin r))} {e : Finset (Fin r)}
    (h1 : triDeg F e = 1) :
    ∃! T : Finset (Fin r), T ∈ F ∧ e ⊆ T := by
  obtain ⟨T, hT⟩ := Finset.card_eq_one.mp h1
  have hmem : T ∈ F.filter (fun X => e ⊆ X) := by rw [hT]; simp
  obtain ⟨hTF, heT⟩ := Finset.mem_filter.mp hmem
  refine ⟨T, ⟨hTF, heT⟩, fun X ⟨hXF, heX⟩ => ?_⟩
  have hXmem : X ∈ ({T} : Finset (Finset (Fin r))) := by
    rw [← hT]; exact Finset.mem_filter.mpr ⟨hXF, heX⟩
  exact Finset.mem_singleton.mp hXmem

lemma tri_deg_two_pair {r : ℕ} {F : Finset (Finset (Fin r))} {e T₁ : Finset (Fin r)}
    (h2 : triDeg F e = 2) (hT₁ : T₁ ∈ F) (heT₁ : e ⊆ T₁) :
    ∃ T₂ ∈ F, T₂ ≠ T₁ ∧ e ⊆ T₂ ∧ ∀ T ∈ F, e ⊆ T → T = T₁ ∨ T = T₂ := by
  obtain ⟨A, B, hAB, hfilt⟩ := Finset.card_eq_two.mp h2
  have hT₁_mem : T₁ ∈ ({A, B} : Finset (Finset (Fin r))) := by
    rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hT₁, heT₁⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT₁_mem
  rcases hT₁_mem with h1 | h1
  · have hBm : B ∈ F.filter (fun X => e ⊆ X) := by rw [hfilt]; simp
    obtain ⟨hBF, heB⟩ := Finset.mem_filter.mp hBm
    refine ⟨B, hBF, h1 ▸ hAB.symm, heB, fun T hTF heT => ?_⟩
    have hm : T ∈ ({A, B} : Finset (Finset (Fin r))) := by
      rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hTF, heT⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact Or.inl h1.symm
    · exact Or.inr rfl
  · have hAm : A ∈ F.filter (fun X => e ⊆ X) := by rw [hfilt]; simp
    obtain ⟨hAF, heA⟩ := Finset.mem_filter.mp hAm
    refine ⟨A, hAF, h1 ▸ hAB, heA, fun T hTF heT => ?_⟩
    have hm : T ∈ ({A, B} : Finset (Finset (Fin r))) := by
      rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hTF, heT⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl h1.symm

lemma tri_third_vertex {r : ℕ} {T : Finset (Fin r)} (hT : T.card = 3)
    {u v : Fin r} (huv : u ≠ v) (hu : u ∈ T) (hv : v ∈ T) :
    ∃ w : Fin r, w ≠ u ∧ w ≠ v ∧ T = {u, v, w} := by
  have hsub : ({u, v} : Finset (Fin r)) ⊆ T := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hsdiff : (T \ {u, v}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hT, Finset.card_pair huv]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsdiff
  have hw_mem : w ∈ T \ {u, v} := by rw [hw]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
  refine ⟨w, hw_mem.2.1, hw_mem.2.2, ?_⟩
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_cases hzu : z = u
    · exact Or.inl hzu
    · by_cases hzv : z = v
      · exact Or.inr (Or.inl hzv)
      · right; right
        have : z ∈ ({w} : Finset (Fin r)) := by
          rw [← hw]; exact Finset.mem_sdiff.mpr ⟨hz, by simp [hzu, hzv]⟩
        exact Finset.mem_singleton.mp this
  · rintro (rfl | rfl | rfl)
    · exact hu
    · exact hv
    · exact hw_mem.1

lemma tri_pair_eq_inter_card_two {r : ℕ} {v a b c : Fin r}
    (_hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (_hab : a ≠ b) (_hbc : b ≠ c) (hac : a ≠ c) :
    (({v, a, b} : Finset (Fin r)) ∩ {v, b, c}).card = 2 := by
  have heq : ({v, a, b} : Finset (Fin r)) ∩ {v, b, c} = {v, b} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2 | h2 | h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd (h1.symm.trans h2) hvc
      · exact Or.inl h2
      · exact Or.inr h2
      · exact absurd (h1.symm.trans h2) hac
      · exact Or.inl h2
      · exact Or.inr h1
      · exact Or.inr h1
    · rintro (h | h) <;> [exact ⟨Or.inl h, Or.inl h⟩; exact ⟨Or.inr (Or.inr h), Or.inr (Or.inl h)⟩]
  rw [heq, Finset.card_pair hvb]

lemma cycle_two_nbrs_unique {ι : Type*} [DecidableEq ι] {C : List ι}
    (hnd : C.Nodup) (hlen : 3 ≤ C.length) {v a b x : ι}
    (ha : ({v, a} : Finset ι) ∈ cycleEdges C)
    (hb : ({v, b} : Finset ι) ∈ cycleEdges C)
    (hab : a ≠ b)
    (hx : ({v, x} : Finset ι) ∈ cycleEdges C) :
    x = a ∨ x = b := by
  have hvC : v ∈ C := (cycleEdges_card_two hnd (by omega) ha).2 v (by simp)
  have hva : v ≠ a := by
    have hc := (cycleEdges_card_two hnd (by omega) ha).1
    intro h; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
  have hvb : v ≠ b := by
    have hc := (cycleEdges_card_two hnd (by omega) hb).1
    intro h; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
  have hdeg2 := cycleEdges_deg_two hnd hlen hvC
  have hpair_ne : ({v, a} : Finset ι) ≠ {v, b} := by
    intro heq
    have : a ∈ ({v, b} : Finset ι) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact hva h.symm
    · exact hab h
  have hsub : ({({v, a} : Finset ι), {v, b}} : Finset (Finset ι)) ⊆ (cycleEdges C).filter (fun e => v ∈ e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, by simp⟩
    · exact Finset.mem_filter.mpr ⟨hb, by simp⟩
  have heq_filt := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpair_ne]; omega)
  have hx_mem : ({v, x} : Finset ι) ∈ ({({v, a} : Finset ι), {v, b}} : Finset (Finset ι)) := by
    rw [heq_filt]; exact Finset.mem_filter.mpr ⟨hx, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
  have hvx : v ≠ x := by
    have hc := (cycleEdges_card_two hnd (by omega) hx).1
    intro h; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
  rcases hx_mem with h | h
  · left
    have : x ∈ ({v, a} : Finset ι) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hvx.symm
  · right
    have : x ∈ ({v, b} : Finset ι) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hvx.symm

lemma link_path_dual_connected {r : ℕ} {F : Finset (Finset (Fin r))} {v : Fin r} {P : List (Fin r)}
    (hnd : P.Nodup) (hvn : v ∉ P)
    (hlink : ∀ u w : Fin r, u ≠ w → (({v, u, w} : Finset (Fin r)) ∈ F ↔ ({u, w} : Finset (Fin r)) ∈ pathEdges P)) :
    ∀ (i j : ℕ) (hi : i + 1 < P.length) (hj : j + 1 < P.length),
      Relation.ReflTransGen (DualAdj F)
        ({v, P[i]'(by omega), P[i + 1]'hi} : Finset (Fin r))
        ({v, P[j]'(by omega), P[j + 1]'hj} : Finset (Fin r)) := by
  have hstep : ∀ (k : ℕ) (hk : k + 2 < P.length),
      DualAdj F
        ({v, P[k]'(by omega), P[k + 1]'(by omega)} : Finset (Fin r))
        ({v, P[k + 1]'(by omega), P[k + 2]'hk} : Finset (Fin r)) := by
    intro k hk
    have h01 : P[k]'(by omega) ≠ P[k + 1]'(by omega) := fun h => by
      have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    have h12 : P[k + 1]'(by omega) ≠ P[k + 2]'hk := fun h => by
      have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    have h02 : P[k]'(by omega) ≠ P[k + 2]'hk := fun h => by
      have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    have hv0 : v ≠ P[k]'(by omega) := fun h => hvn (h ▸ List.getElem_mem _)
    have hv1 : v ≠ P[k + 1]'(by omega) := fun h => hvn (h ▸ List.getElem_mem _)
    have hv2 : v ≠ P[k + 2]'hk := fun h => hvn (h ▸ List.getElem_mem _)
    have hT1 : ({v, P[k]'(by omega), P[k + 1]'(by omega)} : Finset (Fin r)) ∈ F :=
      (hlink _ _ h01).mpr (mem_pathEdges_iff.mpr ⟨⟨k, by omega⟩, rfl⟩)
    have hT2 : ({v, P[k + 1]'(by omega), P[k + 2]'hk} : Finset (Fin r)) ∈ F :=
      (hlink _ _ h12).mpr (mem_pathEdges_iff.mpr ⟨⟨k + 1, by omega⟩, rfl⟩)
    exact ⟨hT1, hT2, tri_pair_eq_inter_card_two hv0 hv1 hv2 h01 h12 h02⟩
  have hsymm : ∀ A B, DualAdj F A B → DualAdj F B A := fun A B ⟨hA, hB, hc⟩ =>
    ⟨hB, hA, by rwa [Finset.inter_comm]⟩
  have hle : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b + 1 < P.length),
      Relation.ReflTransGen (DualAdj F)
        ({v, P[a]'(by omega), P[a + 1]'(by omega)} : Finset (Fin r))
        ({v, P[b]'(by omega), P[b + 1]'hb} : Finset (Fin r)) := by
    intro a b hab
    induction b with
    | zero =>
      intro hb; have ha0 : a = 0 := by omega
      subst ha0; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm
      by_cases ham : a ≤ m
      · exact (ih ham (by omega)).tail (hstep m hm)
      · have ham' : a = m + 1 := by omega
        subst ham'; exact Relation.ReflTransGen.refl
  have hge : ∀ (a b : ℕ) (hba : b ≤ a) (ha : a + 1 < P.length),
      Relation.ReflTransGen (DualAdj F)
        ({v, P[a]'(by omega), P[a + 1]'ha} : Finset (Fin r))
        ({v, P[b]'(by omega), P[b + 1]'(by omega)} : Finset (Fin r)) := by
    intro a b hba
    induction a with
    | zero =>
      intro ha; have hb0 : b = 0 := by omega
      subst hb0; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm
      by_cases hbm : b ≤ m
      · exact (Relation.ReflTransGen.single (hsymm _ _ (hstep m hm))).trans (ih hbm (by omega))
      · have hbm' : b = m + 1 := by omega
        subst hbm'; exact Relation.ReflTransGen.refl
  intro i j hi hj
  rcases le_total i j with hij | hji
  · exact hle i j hij hj
  · exact hge i j hji hi

lemma path_constant_membership {r : ℕ} {S : Finset (Finset (Fin r))} {v : Fin r} {P : List (Fin r)}
    (hsame : ∀ (k : ℕ) (hk : k + 2 < P.length),
      ({v, P[k]'(by omega), P[k + 1]'(by omega)} : Finset (Fin r)) ∈ S ↔
      ({v, P[k + 1]'(by omega), P[k + 2]'hk} : Finset (Fin r)) ∈ S) :
    ∀ (i j : ℕ) (hi : i + 1 < P.length) (hj : j + 1 < P.length),
      ({v, P[i]'(by omega), P[i + 1]'hi} : Finset (Fin r)) ∈ S ↔
      ({v, P[j]'(by omega), P[j + 1]'hj} : Finset (Fin r)) ∈ S := by
  have h0 : ∀ (j : ℕ) (hj : j + 1 < P.length),
      ({v, P[0]'(by omega), P[1]'(by omega)} : Finset (Fin r)) ∈ S ↔
      ({v, P[j]'(by omega), P[j + 1]'hj} : Finset (Fin r)) ∈ S := by
    intro j
    induction j with
    | zero => intro _; exact Iff.rfl
    | succ m ih =>
      intro hm
      exact (ih (by omega)).trans (hsame m hm)
  intro i j hi hj
  exact (h0 i hi).symm.trans (h0 j hj)

lemma cycle_constant_membership {r : ℕ} {F S : Finset (Finset (Fin r))} {v : Fin r} {L : List (Fin r)}
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) (hvn : v ∉ L)
    (hlink : ∀ u w : Fin r, u ≠ w → (({v, u, w} : Finset (Fin r)) ∈ F ↔ ({u, w} : Finset (Fin r)) ∈ cycleEdges L))
    (hsame : ∀ (A B : Finset (Fin r)), A ∈ F → B ∈ F → A ≠ B →
      ∀ (x : Fin r), x ∈ L → ({v, x} : Finset (Fin r)) ⊆ A → ({v, x} : Finset (Fin r)) ⊆ B →
      (A ∈ S ↔ B ∈ S)) :
    ∀ (T₁ T₂ : Finset (Fin r)), T₁ ∈ F → T₂ ∈ F → v ∈ T₁ → v ∈ T₂ →
      (∀ T ∈ F, T.card = 3) → (T₁ ∈ S ↔ T₂ ∈ S) := by
  have hstep : ∀ (i : ℕ) (hi : i + 2 < L.length),
      ({v, L[i]'(by omega), L[i + 1]'(by omega)} : Finset (Fin r)) ∈ S ↔
      ({v, L[i + 1]'(by omega), L[i + 2]'hi} : Finset (Fin r)) ∈ S := by
    intro i hi
    have h01 : L[i]'(by omega) ≠ L[i + 1]'(by omega) := fun h => by
      have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    have h12 : L[i + 1]'(by omega) ≠ L[i + 2]'hi := fun h => by
      have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    have h02 : L[i]'(by omega) ≠ L[i + 2]'hi := fun h => by
      have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    have hv0 : v ≠ L[i]'(by omega) := fun h => hvn (h ▸ List.getElem_mem _)
    have hT1 : ({v, L[i]'(by omega), L[i + 1]'(by omega)} : Finset (Fin r)) ∈ F :=
      (hlink _ _ h01).mpr (mem_cycleEdges_iff.mpr ⟨⟨i, by omega⟩, by
        have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod]⟩)
    have hT2 : ({v, L[i + 1]'(by omega), L[i + 2]'hi} : Finset (Fin r)) ∈ F :=
      (hlink _ _ h12).mpr (mem_cycleEdges_iff.mpr ⟨⟨i + 1, by omega⟩, by
        have hmod : (i + 1 + 1) % L.length = i + 2 := Nat.mod_eq_of_lt hi
        rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) hi hmod]⟩)
    have hne : ({v, L[i]'(by omega), L[i + 1]'(by omega)} : Finset (Fin r)) ≠
        {v, L[i + 1]'(by omega), L[i + 2]'hi} := by
      intro heq
      have : L[i]'(by omega) ∈ ({v, L[i + 1]'(by omega), L[i + 2]'hi} : Finset (Fin r)) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact hv0 h.symm
      · exact h01 h
      · exact h02 h
    refine hsame _ _ hT1 hT2 hne (L[i + 1]'(by omega)) (List.getElem_mem _) ?_ ?_
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hwrap : ({v, L[0]'(by omega), L[1]'(by omega)} : Finset (Fin r)) ∈ S ↔
      ({v, L[L.length - 1]'(by omega), L[0]'(by omega)} : Finset (Fin r)) ∈ S := by
    have h01 : L[0]'(by omega) ≠ L[1]'(by omega) := fun h => by
      have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    have hl0 : L[L.length - 1]'(by omega) ≠ L[0]'(by omega) := fun h => by
      have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    have hl1 : L[L.length - 1]'(by omega) ≠ L[1]'(by omega) := fun h => by
      have := nodup_getElem_inj hnd (by omega) (by omega) h; omega
    have hv1 : v ≠ L[1]'(by omega) := fun h => hvn (h ▸ List.getElem_mem _)
    have hT1 : ({v, L[0]'(by omega), L[1]'(by omega)} : Finset (Fin r)) ∈ F :=
      (hlink _ _ h01).mpr (mem_cycleEdges_iff.mpr ⟨⟨0, by omega⟩, by
        have hmod : (0 + 1) % L.length = 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod]⟩)
    have hT2 : ({v, L[L.length - 1]'(by omega), L[0]'(by omega)} : Finset (Fin r)) ∈ F :=
      (hlink _ _ hl0).mpr (mem_cycleEdges_iff.mpr ⟨⟨L.length - 1, by omega⟩, by
        have hmod : (L.length - 1 + 1) % L.length = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod]⟩)
    have hne : ({v, L[0]'(by omega), L[1]'(by omega)} : Finset (Fin r)) ≠
        {v, L[L.length - 1]'(by omega), L[0]'(by omega)} := by
      intro heq
      have : L[1]'(by omega) ∈ ({v, L[L.length - 1]'(by omega), L[0]'(by omega)} : Finset (Fin r)) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact hv1 h.symm
      · exact hl1 h.symm
      · exact h01 h.symm
    refine hsame _ _ hT1 hT2 hne (L[0]'(by omega)) (List.getElem_mem _) ?_ ?_
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have h0_all : ∀ (T : Finset (Fin r)), T ∈ F → v ∈ T → T.card = 3 →
      (({v, L[0]'(by omega), L[1]'(by omega)} : Finset (Fin r)) ∈ S ↔ T ∈ S) := by
    intro T hTF hvT hTc
    have hcard_er : (T.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvT, hTc]
    obtain ⟨a, b, hab, her⟩ := Finset.card_eq_two.mp hcard_er
    have hTeq : T = {v, a, b} := by rw [← Finset.insert_erase hvT, her]
    rw [hTeq] at hTF ⊢
    have hce := (hlink a b hab).mp hTF
    rw [mem_cycleEdges_iff] at hce
    rcases hce with ⟨i, hi⟩
    have hT_eq2 : ({v, a, b} : Finset (Fin r)) =
        {v, L[i.1]'i.2, L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))} :=
      congr_arg (insert v) hi.symm
    rw [hT_eq2]
    by_cases hlt : i.1 + 1 < L.length
    · have hmod : (i.1 + 1) % L.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
      rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) hlt hmod]
      exact path_constant_membership hstep 0 i.1 (by omega) hlt
    · have hi_eq : i.1 = L.length - 1 := by omega
      have hmod : (i.1 + 1) % L.length = 0 := by rw [show i.1 + 1 = L.length by omega, Nat.mod_self]
      rw [list_getElem_congr L i.2 (by omega) hi_eq,
        list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod]
      exact hwrap
  intro T₁ T₂ hT₁ hT₂ hv₁ hv₂ hcard
  exact (h0_all T₁ hT₁ hv₁ (hcard T₁ hT₁)).symm.trans (h0_all T₂ hT₂ hv₂ (hcard T₂ hT₂))

-- Helper for No-Chord step: opening the cycle link of interior vertex w into a path Pw

lemma nochord_open_link_w {r : ℕ} {F : Finset (Finset (Fin r))} {T : Finset (Fin r)}
    {u v w : Fin r} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) (hTeq : T = {u, v, w})
    (hTF : T ∈ F)
    {Lw : List (Fin r)} (hLw_nd : Lw.Nodup) (hLw_len : 3 ≤ Lw.length) (hwnLw : w ∉ Lw)
    (hLw_iff : ∀ a b : Fin r, a ≠ b → (({w, a, b} : Finset (Fin r)) ∈ F ↔ ({a, b} : Finset (Fin r)) ∈ cycleEdges Lw)) :
    ∃ Pw : List (Fin r),
      Pw.Nodup ∧ 3 ≤ Pw.length ∧ w ∉ Pw ∧
      ∀ (hne : Pw ≠ []),
        Pw.head hne = u ∧ Pw.getLast hne = v ∧
        ∀ a b : Fin r, a ≠ b →
          (({w, a, b} : Finset (Fin r)) ∈ F.erase T ↔ ({a, b} : Finset (Fin r)) ∈ pathEdges Pw) := by
  have huv_Lw : ({v, u} : Finset (Fin r)) ∈ cycleEdges Lw := by
    rw [← hLw_iff v u huv.symm]
    have heqT : ({w, v, u} : Finset (Fin r)) = T := by
      rw [hTeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rwa [heqT]
  obtain ⟨rLw, hrLw_nd, hrLw_len, hrLw_mem, hrLw_ce⟩ := cycle_rotate_to_edge hLw_nd hLw_len huv.symm huv_Lw
  let Pw : List (Fin r) := (v :: u :: rLw).rotate 1
  have hPw_len : Pw.length = Lw.length := by rw [List.length_rotate, hrLw_len]
  have hPw_nd : Pw.Nodup := List.nodup_rotate.mpr hrLw_nd
  have hPw_ce : cycleEdges Pw = cycleEdges Lw := by rw [← hrLw_ce]; exact cycleEdges_rotate _ 1
  have hwnPw : w ∉ Pw := fun h => hwnLw ((hrLw_mem w).mp (List.mem_rotate.mp h))
  refine ⟨Pw, hPw_nd, by omega, hwnPw, fun hne => ?_⟩
  have hPw_hd : Pw.head hne = u := by
    rw [List.head_eq_getElem hne]
    rw [List.getElem_rotate (l := v :: u :: rLw) (n := 1) (k := 0)]
    have hmod : (0 + 1) % (v :: u :: rLw).length = 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [list_getElem_congr (v :: u :: rLw) (Nat.mod_lt _ (by omega)) (by omega) hmod]; rfl
  have hPw_lt : Pw.getLast hne = v := by
    rw [List.getLast_eq_getElem hne]
    rw [List.getElem_rotate (l := v :: u :: rLw) (n := 1)]
    have hmod : (Pw.length - 1 + 1) % (v :: u :: rLw).length = 0 := by
      rw [Nat.sub_add_cancel (by omega), show Pw.length = (v :: u :: rLw).length by rw [hPw_len, hrLw_len],
        Nat.mod_self]
    rw [list_getElem_congr (v :: u :: rLw) (Nat.mod_lt _ (by omega)) (by omega) hmod]; rfl
  refine ⟨hPw_hd, hPw_lt, fun a b hab => ?_⟩
  rw [cycle_erase_edge_to_path hPw_nd (by omega) hne, hPw_hd, hPw_lt, hPw_ce,
    Finset.mem_erase, Finset.mem_erase, ← hLw_iff a b hab]
  constructor
  · rintro ⟨hneT, hmemF⟩
    refine ⟨fun heq => hneT ?_, hmemF⟩
    rw [hTeq]; ext z
    have hsub_ab : z ∈ ({a, b} : Finset (Fin r)) ↔ z ∈ ({u, v} : Finset (Fin r)) := by rw [heq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub_ab ⊢
    tauto
  · rintro ⟨hne_uv, hmemF⟩
    refine ⟨fun heq => hne_uv ?_, hmemF⟩
    rw [hTeq] at heq
    have hwa : w ≠ a := fun h => hwnLw (h ▸ (cycleEdges_card_two hLw_nd (by omega) ((hLw_iff a b hab).mp hmemF)).2 a (by simp))
    have hwb : w ≠ b := fun h => hwnLw (h ▸ (cycleEdges_card_two hLw_nd (by omega) ((hLw_iff a b hab).mp hmemF)).2 b (by simp))
    have her := congr_arg (fun s => Finset.erase s w) heq
    have hL : ({w, a, b} : Finset (Fin r)).erase w = {a, b} := by
      ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzw, h | h | h⟩
        · exact absurd h hzw
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨hwa.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hwb.symm, Or.inr (Or.inr rfl)⟩
    have hR : ({u, v, w} : Finset (Fin r)).erase w = {u, v} := by
      ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzw, h | h | h⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hzw
      · rintro (rfl | rfl)
        · exact ⟨hwu.symm, Or.inl rfl⟩
        · exact ⟨hwv.symm, Or.inr (Or.inl rfl)⟩
    rwa [hL, hR] at her

-- Helper for No-Chord step: trimming the boundary link of u or v when T = {a, b, w} is peeled

lemma nochord_trim_link_end {r : ℕ} {F : Finset (Finset (Fin r))} {C C' : List (Fin r)}
    {T : Finset (Fin r)} {a b w : Fin r}
    (hab : a ≠ b) (haw : a ≠ w) (hTeq : T = {a, b, w})
    (hTuniq : ∀ X ∈ F, ({a, b} : Finset (Fin r)) ⊆ X → X = T)
    (hC_nd : C.Nodup) (hC_len : 3 ≤ C.length) (hw_not_C : w ∉ C)
    (hab_ce : ({a, b} : Finset (Fin r)) ∈ cycleEdges C)
    (haw_ce' : ({a, w} : Finset (Fin r)) ∈ cycleEdges C')
    (hC'_keep : ∀ e ∈ cycleEdges C, e ≠ {a, b} → e ∈ cycleEdges C')
    {Pa : List (Fin r)} (hPa_nd : Pa.Nodup) (hPa_len : 2 ≤ Pa.length) (hanPa : a ∉ Pa)
    (hPa_spec : ∀ (hne : Pa ≠ []),
      ({a, Pa.head hne} : Finset (Fin r)) ∈ cycleEdges C ∧
      ({a, Pa.getLast hne} : Finset (Fin r)) ∈ cycleEdges C ∧
      Pa.head hne ≠ Pa.getLast hne ∧
      ∀ x y : Fin r, x ≠ y → (({a, x, y} : Finset (Fin r)) ∈ F ↔ ({x, y} : Finset (Fin r)) ∈ pathEdges Pa)) :
    ∃ P' : List (Fin r), P'.Nodup ∧ 2 ≤ P'.length ∧ a ∉ P' ∧
      ∀ (hne : P' ≠ []),
        ({a, P'.head hne} : Finset (Fin r)) ∈ cycleEdges C' ∧
        ({a, P'.getLast hne} : Finset (Fin r)) ∈ cycleEdges C' ∧
        P'.head hne ≠ P'.getLast hne ∧
        ∀ x y : Fin r, x ≠ y →
          (({a, x, y} : Finset (Fin r)) ∈ F.erase T ↔ ({x, y} : Finset (Fin r)) ∈ pathEdges P') := by
  have hPa_ne : Pa ≠ [] := by intro h; rw [h] at hPa_len; simp at hPa_len
  obtain ⟨hPa_hd_ce, hPa_lt_ce, hPa_hl_ne, hPa_iff⟩ := hPa_spec hPa_ne
  have hb_end : b = Pa.head hPa_ne ∨ b = Pa.getLast hPa_ne :=
    cycle_two_nbrs_unique hC_nd hC_len hPa_hd_ce hPa_lt_ce hPa_hl_ne hab_ce
  -- Orient Pa into P0 with P0.head = b
  have hex_P0 : ∃ P0 : List (Fin r), P0.Nodup ∧ P0.length = Pa.length ∧ a ∉ P0 ∧
      pathEdges P0 = pathEdges Pa ∧
      ∀ (hne : P0 ≠ []),
        P0.head hne = b ∧
        ({a, P0.getLast hne} : Finset (Fin r)) ∈ cycleEdges C ∧
        P0.getLast hne ≠ b := by
    by_cases h : b = Pa.head hPa_ne
    · exact ⟨Pa, hPa_nd, rfl, hanPa, rfl, fun hne => ⟨h.symm, hPa_lt_ce, h ▸ hPa_hl_ne.symm⟩⟩
    · refine ⟨Pa.reverse, List.nodup_reverse.mpr hPa_nd, List.length_reverse,
        by simpa using hanPa, pathEdges_reverse Pa, fun hne => ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [List.head_reverse]; exact (hb_end.resolve_left h).symm
      · rw [List.getLast_reverse]; exact hPa_hd_ce
      · rw [List.getLast_reverse, hb_end.resolve_left h]; exact hPa_hl_ne
  obtain ⟨P0, hP0_nd, hP0_len, hanP0, hP0_pe, hP0_spec⟩ := hex_P0
  have hP0_ne : P0 ≠ [] := by intro h; rw [h] at hP0_len; simp at hP0_len; omega
  obtain ⟨hP0_hd, hP0_lt_ce, hP0_lt_ne_b⟩ := hP0_spec hP0_ne
  obtain ⟨p0, tl, hP0_eq1⟩ := List.exists_cons_of_ne_nil hP0_ne
  have htl_ne : tl ≠ [] := by intro h; rw [hP0_eq1, h] at hP0_len; simp at hP0_len; omega
  obtain ⟨p1, tail, htl_eq⟩ := List.exists_cons_of_ne_nil htl_ne
  have hP0_eq : P0 = p0 :: p1 :: tail := by rw [hP0_eq1, htl_eq]
  have hp0_eq : p0 = b := by simpa [hP0_eq] using hP0_hd
  subst p0
  have hp1_ne_b : b ≠ p1 := fun h => (List.nodup_cons.mp (hP0_eq ▸ hP0_nd)).1 (h ▸ List.mem_cons_self)
  have hT0_in : ({a, b, p1} : Finset (Fin r)) ∈ F := by
    rw [hPa_iff b p1 hp1_ne_b, ← hP0_pe, hP0_eq]
    exact mem_pathEdges_iff.mpr ⟨⟨0, by simp⟩, rfl⟩
  have hT0_eq_T : ({a, b, p1} : Finset (Fin r)) = T :=
    hTuniq _ hT0_in (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
  have hp1_eq : p1 = w := by
    have hp1_in : p1 ∈ ({a, b, w} : Finset (Fin r)) := by rw [← hTeq, ← hT0_eq_T]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_in
    have hap1 : a ≠ p1 := fun h => hanP0 (hP0_eq ▸ List.mem_cons_of_mem b (h ▸ List.mem_cons_self))
    rcases hp1_in with h | h | h
    · exact absurd h.symm hap1
    · exact absurd h.symm hp1_ne_b
    · exact h
  subst p1
  have htail_ne : tail ≠ [] := by
    intro hemp
    have hlt_eq : P0.getLast hP0_ne = w := by simp [hP0_eq, hemp]
    rw [hlt_eq] at hP0_lt_ce
    exact hw_not_C ((cycleEdges_card_two hC_nd (by omega) hP0_lt_ce).2 w (by simp))
  let P' : List (Fin r) := w :: tail
  have hP'_nd : P'.Nodup := (List.nodup_cons.mp (hP0_eq ▸ hP0_nd)).2
  have hP'_len : 2 ≤ P'.length := by
    obtain ⟨q, qq, hq⟩ := List.exists_cons_of_ne_nil htail_ne; simp [P', hq]
  have hanP' : a ∉ P' := fun h => hanP0 (hP0_eq ▸ List.mem_cons_of_mem b h)
  refine ⟨P', hP'_nd, hP'_len, hanP', fun hne' => ?_⟩
  have hP'_hd : P'.head hne' = w := rfl
  have hP'_lt : P'.getLast hne' = P0.getLast hP0_ne := by
    simp [P', hP0_eq, List.getLast_cons (List.cons_ne_nil w tail)]
  refine ⟨by rwa [hP'_hd], ?_, ?_, ?_⟩
  · rw [hP'_lt]
    refine hC'_keep _ hP0_lt_ce ?_
    intro heq
    have hlast_in : P0.getLast hP0_ne ∈ ({a, b} : Finset (Fin r)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlast_in
    rcases hlast_in with h | h
    · exact hanP0 (h ▸ List.getLast_mem hP0_ne)
    · exact hP0_lt_ne_b h
  · rw [hP'_hd, hP'_lt]
    intro h; exact hw_not_C ((cycleEdges_card_two hC_nd (by omega) (h ▸ hP0_lt_ce)).2 w (by simp))
  · intro x y hxy
    have hpe' : pathEdges P' = (pathEdges P0).erase {b, w} := by
      rw [hP0_eq]; exact path_drop_head (hP0_eq ▸ hP0_nd)
    rw [hpe', hP0_pe, Finset.mem_erase, Finset.mem_erase, ← hPa_iff x y hxy]
    constructor
    · rintro ⟨hneT, hmemF⟩
      refine ⟨fun heq => hneT ?_, hmemF⟩
      rw [hTeq]; exact congr_arg (insert a) heq
    · rintro ⟨hne_bw, hmemF⟩
      refine ⟨fun heq => hne_bw ?_, hmemF⟩
      rw [hTeq] at heq
      have hax : a ≠ x := fun h => hanPa (h ▸ (pathEdges_card_two hPa_nd ((hPa_iff x y hxy).mp hmemF)).2 x (by simp))
      have hay : a ≠ y := fun h => hanPa (h ▸ (pathEdges_card_two hPa_nd ((hPa_iff x y hxy).mp hmemF)).2 y (by simp))
      have her := congr_arg (fun s => Finset.erase s a) heq
      have hL : ({a, x, y} : Finset (Fin r)).erase a = {x, y} := by
        ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hza, h | h | h⟩
          · exact absurd h hza
          · exact Or.inl h
          · exact Or.inr h
        · rintro (rfl | rfl)
          · exact ⟨hax.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hay.symm, Or.inr (Or.inr rfl)⟩
      have hR : ({a, b, w} : Finset (Fin r)).erase a = {b, w} := by
        ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hza, h | h | h⟩
          · exact absurd h hza
          · exact Or.inl h
          · exact Or.inr h
        · rintro (rfl | rfl)
          · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨haw.symm, Or.inr (Or.inr rfl)⟩
      rwa [hL, hR] at her

lemma nochord_glue_constructible {r : ℕ} {F : Finset (Finset (Fin r))}
    {T Tu Tv : Finset (Fin r)} {u v w : Fin r}
    (hTF : T ∈ F) (hT_card : T.card = 3)
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hTeq : T = {u, v, w})
    (hTuniq : ∀ X ∈ F, ({u, v} : Finset (Fin r)) ⊆ X → X = T)
    (hTuF' : Tu ∈ F.erase T) (huw_Tu : ({u, w} : Finset (Fin r)) ⊆ Tu)
    (hTvF' : Tv ∈ F.erase T) (hwv_Tv : ({w, v} : Finset (Fin r)) ⊆ Tv)
    (hconst' : Constructible 3 (triComplex (F.erase T))) :
    Constructible 3 (triComplex F) := by
  obtain ⟨ST, hST_f, hST_c⟩ := exists_simplex_complex T
  have hST_c3 : Constructible 3 ST := constructible_congr hT_card rfl hST_c
  have hinf_f : (triComplex (F.erase T) ⊓ ST).faces =
      {f : Finset (Fin r) | f = {u} ∨ f = {w} ∨ f = {v} ∨ f = {u, w} ∨ f = {w, v}} := by
    change (triComplex (F.erase T)).faces ∩ ST.faces = _
    rw [hST_f]
    ext f
    simp only [triComplex, Set.mem_inter_iff, Set.mem_ofPred]
    constructor
    · rintro ⟨⟨hfne, X, hXF', hfX⟩, ⟨_, hfT⟩⟩
      have hX_ne_T : X ≠ T := (Finset.mem_erase.mp hXF').1
      have hX_F : X ∈ F := (Finset.mem_erase.mp hXF').2
      have hnot_uv : ¬ ({u, v} : Finset (Fin r)) ⊆ f := fun huv_f =>
        hX_ne_T (hTuniq X hX_F (Finset.Subset.trans huv_f hfX))
      have hsub3 : f ⊆ {u, v, w} := hTeq ▸ hfT
      have hnot_both : ¬ (u ∈ f ∧ v ∈ f) := fun ⟨hu, hv⟩ => hnot_uv (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      by_cases hu : u ∈ f
      · have hnv : v ∉ f := fun hv => hnot_both ⟨hu, hv⟩
        by_cases hw : w ∈ f
        · right; right; right; left
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hz => ?_, fun hz => by rcases hz with rfl | rfl <;> assumption⟩
          have hz' := hsub3 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl; exact Or.inl rfl; exact absurd hz hnv; exact Or.inr rfl
        · left
          ext z; simp only [Finset.mem_singleton]
          refine ⟨fun hz => ?_, fun hz => by rwa [hz]⟩
          have hz' := hsub3 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl; rfl; exact absurd hz hnv; exact absurd hz hw
      · by_cases hv : v ∈ f
        · by_cases hw : w ∈ f
          · right; right; right; right
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hz => ?_, fun hz => by rcases hz with rfl | rfl <;> assumption⟩
            have hz' := hsub3 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl; exact absurd hz hu; exact Or.inr rfl; exact Or.inl rfl
          · right; right; left
            ext z; simp only [Finset.mem_singleton]
            refine ⟨fun hz => ?_, fun hz => by rwa [hz]⟩
            have hz' := hsub3 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl; exact absurd hz hu; rfl; exact absurd hz hw
        · right; left
          obtain ⟨z₀, hz₀⟩ := hfne
          have hz₀' := hsub3 hz₀; simp only [Finset.mem_insert, Finset.mem_singleton] at hz₀'
          have hw : w ∈ f := by
            rcases hz₀' with rfl | rfl | rfl
            · exact absurd hz₀ hu
            · exact absurd hz₀ hv
            · exact hz₀
          ext z; simp only [Finset.mem_singleton]
          refine ⟨fun hz => ?_, fun hz => by rwa [hz]⟩
          have hz' := hsub3 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl; exact absurd hz hu; exact absurd hz hv; rfl
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨Finset.singleton_nonempty u, Tu, hTuF', Finset.singleton_subset_iff.mpr (huw_Tu (by simp))⟩,
          ⟨Finset.singleton_nonempty u, Finset.singleton_subset_iff.mpr (by rw [hTeq]; simp)⟩⟩
      · exact ⟨⟨Finset.singleton_nonempty w, Tu, hTuF', Finset.singleton_subset_iff.mpr (huw_Tu (by simp))⟩,
          ⟨Finset.singleton_nonempty w, Finset.singleton_subset_iff.mpr (by rw [hTeq]; simp)⟩⟩
      · exact ⟨⟨Finset.singleton_nonempty v, Tv, hTvF', Finset.singleton_subset_iff.mpr (hwv_Tv (by simp))⟩,
          ⟨Finset.singleton_nonempty v, Finset.singleton_subset_iff.mpr (by rw [hTeq]; simp)⟩⟩
      · exact ⟨⟨⟨u, by simp⟩, Tu, hTuF', huw_Tu⟩,
          ⟨⟨u, by simp⟩, by rw [hTeq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩⟩
      · exact ⟨⟨⟨w, by simp⟩, Tv, hTvF', hwv_Tv⟩,
          ⟨⟨w, by simp⟩, by rw [hTeq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)⟩⟩
  have hinf_c : Constructible 2 (triComplex (F.erase T) ⊓ ST) :=
    constructible_path2 hwu.symm hwv huv _ hinf_f
  have hsup_f : (triComplex (F.erase T) ⊔ ST).faces = (triComplex F).faces := by
    change (triComplex (F.erase T)).faces ∪ ST.faces = (triComplex F).faces
    rw [hST_f]
    ext f
    simp only [triComplex, Set.mem_union, Set.mem_ofPred]
    constructor
    · rintro (⟨hfne, X, hXF', hfX⟩ | ⟨hfne, hfT⟩)
      · exact ⟨hfne, X, (Finset.mem_erase.mp hXF').2, hfX⟩
      · exact ⟨hfne, T, hTF, hfT⟩
    · rintro ⟨hfne, X, hXF, hfX⟩
      by_cases hXT : X = T
      · exact Or.inr ⟨hfne, hXT ▸ hfX⟩
      · exact Or.inl ⟨hfne, X, Finset.mem_erase.mpr ⟨hXT, hXF⟩, hfX⟩
  exact constructible_congr rfl hsup_f (Constructible.union hconst' hST_c3 hinf_c)

lemma nochord_apex_not_in_cycle {r : ℕ} {F : Finset (Finset (Fin r))} {C : List (Fin r)}
    {u v w : Fin r} {rest : List (Fin r)} {T : Finset (Fin r)}
    (hd : IsDisk F C) (hF2 : 2 ≤ F.card)
    (hnochord : ¬ ∃ e ∈ triEdges F, e ∉ cycleEdges C ∧ ∀ x ∈ e, x ∈ C)
    (hC_eq : C = u :: v :: rest)
    (huv : u ≠ v) (huv_ce : ({u, v} : Finset (Fin r)) ∈ cycleEdges C)
    (hTF : T ∈ F) (hwu : w ≠ u) (hwv : w ≠ v) (hTeq : T = {u, v, w}) :
    w ∉ C := by
  have hC_len3_le : 3 ≤ C.length := hd.hC_len
  intro hwC
  have huw_E : ({u, w} : Finset (Fin r)) ∈ triEdges F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.card_pair hwu.symm,
      T, hTF, by rw [hTeq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩
  have hwv_E : ({v, w} : Finset (Fin r)) ∈ triEdges F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.card_pair hwv.symm,
      T, hTF, by rw [hTeq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)⟩
  have huw_ce : ({u, w} : Finset (Fin r)) ∈ cycleEdges C := by
    by_contra hnot
    apply hnochord
    refine ⟨{u, w}, huw_E, hnot, fun z hz => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [hC_eq]; exact List.mem_cons_self
    · exact hwC
  have hwv_ce : ({v, w} : Finset (Fin r)) ∈ cycleEdges C := by
    by_contra hnot
    apply hnochord
    refine ⟨{v, w}, hwv_E, hnot, fun z hz => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [hC_eq]; exact List.mem_cons_of_mem u List.mem_cons_self
    · exact hwC
  have hF_bdry_ex : ∃ e ∈ triEdges F, triDeg F e = 1 := ⟨{u, v}, hd.hC_sub huv_ce, hd.hdeg_bdry _ huv_ce⟩
  have hF_deg : ∀ e ∈ triEdges F, triDeg F e = 1 ∨ triDeg F e = 2 := fun e he =>
    if hce : e ∈ cycleEdges C then Or.inl (hd.hdeg_bdry e hce) else Or.inr (hd.hdeg_int e he hce)
  have hker := (f2_chain_complex_bounds hd.hF_ne hd.hF_card hF_deg hF_bdry_ex hd.hconn).2.1
  have hC_len3 : C.length = 3 := by
    have hlast_in : ({u, C[C.length - 1]'(by omega)} : Finset (Fin r)) ∈ cycleEdges C := by
      rw [mem_cycleEdges_iff]
      refine ⟨⟨C.length - 1, by omega⟩, ?_⟩
      have hmod : (C.length - 1 + 1) % C.length = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [list_getElem_congr C (Nat.mod_lt _ (by omega)) (by omega) hmod]
      have h0 : C[0]'(by omega) = u := by simp [hC_eq]
      rw [h0, Finset.pair_comm]
    have h2_in : ({v, C[2]'(by omega)} : Finset (Fin r)) ∈ cycleEdges C := by
      rw [mem_cycleEdges_iff]
      refine ⟨⟨1, by omega⟩, ?_⟩
      have hmod : (1 + 1) % C.length = 2 := Nat.mod_eq_of_lt (by omega)
      rw [list_getElem_congr C (Nat.mod_lt _ (by omega)) (by omega) hmod]
      have h1 : C[1]'(by omega) = v := by simp [hC_eq]
      rw [h1]
    have hv_ne_last : v ≠ C[C.length - 1]'(by omega) := by
      intro h
      have h1 : C[1]'(by omega) = v := by simp [hC_eq]
      have := nodup_getElem_inj hd.hC_nodup (by omega) (by omega) (h1.trans h)
      omega
    have hu_ne_2 : u ≠ C[2]'(by omega) := by
      intro h
      have h0 : C[0]'(by omega) = u := by simp [hC_eq]
      have := nodup_getElem_inj hd.hC_nodup (by omega) (by omega) (h0.trans h)
      omega
    have hw_last : w = C[C.length - 1]'(by omega) :=
      (cycle_two_nbrs_unique hd.hC_nodup hd.hC_len huv_ce hlast_in hv_ne_last huw_ce).resolve_left hwv
    have hw_2 : w = C[2]'(by omega) :=
      (cycle_two_nbrs_unique hd.hC_nodup hd.hC_len (by rwa [Finset.pair_comm]) h2_in hu_ne_2 hwv_ce).resolve_left hwu
    have := nodup_getElem_inj hd.hC_nodup (by omega) (by omega) (hw_last.symm.trans hw_2)
    omega
  have hce_T : ∀ e ∈ triEdges F, e ⊆ T → e ∈ cycleEdges C := by
    intro e he heT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1
    have ha : a ∈ ({u, v, w} : Finset (Fin r)) := hTeq ▸ heT (by simp)
    have hb : b ∈ ({u, v, w} : Finset (Fin r)) := hTeq ▸ heT (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
    · exact absurd (ha.trans hb.symm) hab
    · exact huv_ce
    · exact huw_ce
    · rwa [Finset.pair_comm]
    · exact absurd (ha.trans hb.symm) hab
    · exact hwv_ce
    · rwa [Finset.pair_comm]
    · rwa [Finset.pair_comm]
    · exact absurd (ha.trans hb.symm) hab
  have hS_empty : F.erase T = ∅ := by
    refine hker (F.erase T) (Finset.erase_subset T F) (fun e he => ?_)
    by_cases heT : e ⊆ T
    · have heC := hce_T e he heT
      have hfilt : ((F.erase T).filter (fun X => e ⊆ X)) = ∅ := by
        ext X; simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hXT, hXF⟩ heX
        obtain ⟨T', ⟨_, _⟩, huniq'⟩ := tri_deg_one_unique (hd.hdeg_bdry e heC)
        exact hXT ((huniq' X ⟨hXF, heX⟩).trans (huniq' T ⟨hTF, heT⟩).symm)
      rw [hfilt, Finset.card_empty]; exact ⟨0, rfl⟩
    · have hfilt : (F.erase T).filter (fun X => e ⊆ X) = F.filter (fun X => e ⊆ X) := by
        ext X; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hXF⟩, heX⟩ => ⟨hXF, heX⟩, fun ⟨hXF, heX⟩ => ⟨⟨fun h => heT (h ▸ heX), hXF⟩, heX⟩⟩
      rw [hfilt]
      by_cases heC : e ∈ cycleEdges C
      · exfalso
        have hC_sub3 : cycleEdges C ⊆ {({u, v} : Finset (Fin r)), {u, w}, {v, w}} := by
          intro e' he'
          have hce_card : (cycleEdges C).card ≤ 3 := by
            dsimp only [cycleEdges]
            exact (Finset.card_image_le).trans (by simp [hC_len3])
          have hsub3 : ({({u, v} : Finset (Fin r)), {u, w}, {v, w}} : Finset (Finset (Fin r))) ⊆ cycleEdges C := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact huv_ce
            · exact huw_ce
            · exact hwv_ce
          have hne1 : ({u, v} : Finset (Fin r)) ≠ {u, w} := fun h => by
            have : v ∈ ({u, w} : Finset (Fin r)) := by rw [← h]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h' | h'; exact huv h'.symm; exact hwv h'.symm
          have hne2 : ({u, v} : Finset (Fin r)) ≠ {v, w} := fun h => by
            have : u ∈ ({v, w} : Finset (Fin r)) := by rw [← h]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h' | h'; exact huv h'; exact hwu h'.symm
          have hne3 : ({u, w} : Finset (Fin r)) ≠ {v, w} := fun h => by
            have : u ∈ ({v, w} : Finset (Fin r)) := by rw [← h]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h' | h'; exact huv h'; exact hwu h'.symm
          have hc3 : ({({u, v} : Finset (Fin r)), {u, w}, {v, w}} : Finset (Finset (Fin r))).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
              Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
          rw [← Finset.eq_of_subset_of_card_le hsub3 (by omega)] at he'
          exact he'
        have hm := hC_sub3 heC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        apply heT
        rcases hm with rfl | rfl | rfl <;>
          (rw [hTeq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
      · have h2 := hd.hdeg_int e he heC
        change (F.filter (fun X => e ⊆ X)).card = 2 at h2
        rw [h2]; exact ⟨1, rfl⟩
  have hc_er := Finset.card_erase_of_mem hTF
  rw [hS_empty, Finset.card_empty] at hc_er
  omega

lemma nochord_dual_connected {r : ℕ} {F : Finset (Finset (Fin r))}
    {T Tu Tv : Finset (Fin r)}
    (hconn : DualConnected F) (hTF : T ∈ F)
    (hTuTv_conn : Relation.ReflTransGen (DualAdj (F.erase T)) Tu Tv)
    (hT_nbrs : ∀ X ∈ F, DualAdj F X T → X = Tu ∨ X = Tv) :
    DualConnected (F.erase T) := by
  have hDual'_symm : ∀ A B, Relation.ReflTransGen (DualAdj (F.erase T)) A B →
      Relation.ReflTransGen (DualAdj (F.erase T)) B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail B C _ hBC ih =>
      exact (Relation.ReflTransGen.single ⟨hBC.2.1, hBC.1, by rw [Finset.inter_comm]; exact hBC.2.2⟩).trans ih
  intro A hAF' B hBF'
  obtain ⟨_, hAF⟩ := Finset.mem_erase.mp hAF'
  obtain ⟨_, hBF⟩ := Finset.mem_erase.mp hBF'
  have hpath := hconn A hAF B hBF
  suffices ∀ X Y, Relation.ReflTransGen (DualAdj F) X Y →
      (X ∈ F.erase T → Y ∈ F.erase T → Relation.ReflTransGen (DualAdj (F.erase T)) X Y) ∧
      (X = T → Y ∈ F.erase T → Relation.ReflTransGen (DualAdj (F.erase T)) Tu Y) ∧
      (X ∈ F.erase T → Y = T → Relation.ReflTransGen (DualAdj (F.erase T)) X Tu) by
    exact (this A B hpath).1 hAF' hBF'
  intro X Y hXY
  induction hXY with
  | refl =>
    refine ⟨fun _ _ => Relation.ReflTransGen.refl, fun h1 h2 => absurd h1 (Finset.mem_erase.mp h2).1,
      fun h1 h2 => absurd h2 (Finset.mem_erase.mp h1).1⟩
  | @tail Y Z _ hYZ ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro hXF' hZF'
      by_cases hYT : Y = T
      · have hZ_nb : Z = Tu ∨ Z = Tv :=
          hT_nbrs Z hYZ.2.1 ⟨hYZ.2.1, hTF, by rw [Finset.inter_comm, ← hYT]; exact hYZ.2.2⟩
        have h1 := ih.2.2 hXF' hYT
        rcases hZ_nb with rfl | rfl
        · exact h1
        · exact h1.trans hTuTv_conn
      · have hYF' : Y ∈ F.erase T := Finset.mem_erase.mpr ⟨hYT, hYZ.1⟩
        exact (ih.1 hXF' hYF').tail ⟨hYF', hZF', hYZ.2.2⟩
    · intro hXT hZF'
      by_cases hYT : Y = T
      · have hZ_nb : Z = Tu ∨ Z = Tv :=
          hT_nbrs Z hYZ.2.1 ⟨hYZ.2.1, hTF, by rw [Finset.inter_comm, ← hYT]; exact hYZ.2.2⟩
        rcases hZ_nb with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact hTuTv_conn
      · have hYF' : Y ∈ F.erase T := Finset.mem_erase.mpr ⟨hYT, hYZ.1⟩
        exact (ih.2.1 hXT hYF').tail ⟨hYF', hZF', hYZ.2.2⟩
    · intro hXF' hZT
      by_cases hYT : Y = T
      · exact ih.2.2 hXF' hYT
      · have hYF' : Y ∈ F.erase T := Finset.mem_erase.mpr ⟨hYT, hYZ.1⟩
        have hY_nb : Y = Tu ∨ Y = Tv := hT_nbrs Y hYZ.1 (hZT ▸ hYZ)
        have h1 := ih.1 hXF' hYF'
        rcases hY_nb with rfl | rfl
        · exact h1
        · exact h1.trans (hDual'_symm _ _ hTuTv_conn)

-- Step 5a: No-Chord Reduction Step on a Disk (peels one boundary triangle)

lemma isDisk_nochord_step {r : ℕ} {F : Finset (Finset (Fin r))} {C : List (Fin r)}
    (hd : IsDisk F C) (hF2 : 2 ≤ F.card)
    (hnochord : ¬ ∃ e ∈ triEdges F, e ∉ cycleEdges C ∧ ∀ x ∈ e, x ∈ C) :
    ∃ (F' : Finset (Finset (Fin r))) (C' : List (Fin r)),
      IsDisk F' C' ∧ F'.card < F.card ∧
      (Constructible 3 (triComplex F') → Constructible 3 (triComplex F)) := by
  have hC_ne : C ≠ [] := by intro h; rw [h] at hd; have := hd.hC_len; simp at this
  obtain ⟨u, tl1, hC_eq1⟩ := List.exists_cons_of_ne_nil hC_ne
  have htl1_ne : tl1 ≠ [] := by
    intro h; have := hd.hC_len; rw [hC_eq1, h] at this; simp at this
  obtain ⟨v, rest, htl1_eq⟩ := List.exists_cons_of_ne_nil htl1_ne
  have hC_eq : C = u :: v :: rest := by rw [hC_eq1, htl1_eq]
  have hndC : (u :: v :: rest).Nodup := hC_eq ▸ hd.hC_nodup
  have hlenC : 3 ≤ (u :: v :: rest).length := hC_eq ▸ hd.hC_len
  have hC_len3_le : 3 ≤ C.length := hd.hC_len
  have huv : u ≠ v := fun h => (List.nodup_cons.mp hndC).1 (h ▸ List.mem_cons_self)
  have huv_ce : ({u, v} : Finset (Fin r)) ∈ cycleEdges C := by
    rw [hC_eq, mem_cycleEdges_iff]
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hmod : (0 + 1) % (u :: v :: rest).length = 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [list_getElem_congr (u :: v :: rest) (Nat.mod_lt _ (by omega)) (by omega) hmod]; rfl
  obtain ⟨T, ⟨hTF, huvT⟩, hTuniq⟩ := tri_deg_one_unique (hd.hdeg_bdry _ huv_ce)
  obtain ⟨w, hwu, hwv, hTeq⟩ := tri_third_vertex (hd.hF_card T hTF) huv (huvT (by simp)) (huvT (by simp))
  have hw_not_C : w ∉ C := nochord_apex_not_in_cycle hd hF2 hnochord hC_eq huv huv_ce hTF hwu hwv hTeq
  -- Now set F' = F.erase T and C' = u :: w :: v :: rest
  let F' : Finset (Finset (Fin r)) := F.erase T
  let C' : List (Fin r) := u :: w :: v :: rest
  have hsubdiv := cycle_subdivide_edge hndC hlenC (by rwa [← hC_eq])
  have hC'_nd : C'.Nodup := hsubdiv.1
  have hC'_len_eq : C'.length = (u :: w :: v :: rest).length := rfl
  have hC'_len : 3 ≤ C'.length := by have := hsubdiv.2.1; omega
  have hC'_ce : cycleEdges C' = insert ({u, w} : Finset (Fin r))
      (insert ({w, v} : Finset (Fin r)) ((cycleEdges C).erase {u, v})) := by
    rw [hC_eq]; exact hsubdiv.2.2
  have hF'_card_lt : F'.card < F.card := Finset.card_erase_lt_of_mem hTF
  have hF'_ne : F'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hTF]; omega)
  have huw_E : ({u, w} : Finset (Fin r)) ∈ triEdges F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.card_pair hwu.symm,
      T, hTF, by rw [hTeq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
  have hwv_E : ({w, v} : Finset (Fin r)) ∈ triEdges F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.card_pair hwv,
      T, hTF, by rw [hTeq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
  have huw_not_C : ({u, w} : Finset (Fin r)) ∉ cycleEdges C := fun h =>
    hw_not_C ((cycleEdges_card_two hd.hC_nodup (by omega) h).2 w (by simp))
  have hwv_not_C : ({w, v} : Finset (Fin r)) ∉ cycleEdges C := fun h =>
    hw_not_C ((cycleEdges_card_two hd.hC_nodup (by omega) h).2 w (by simp))
  have huw_deg2 : triDeg F {u, w} = 2 := hd.hdeg_int _ huw_E huw_not_C
  have hwv_deg2 : triDeg F {w, v} = 2 := hd.hdeg_int _ hwv_E hwv_not_C
  obtain ⟨Tu, hTuF, hTu_ne, huw_Tu, hTu_pair⟩ := tri_deg_two_pair huw_deg2 hTF
    (by rw [hTeq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
  obtain ⟨Tv, hTvF, hTv_ne, hwv_Tv, hTv_pair⟩ := tri_deg_two_pair hwv_deg2 hTF
    (by rw [hTeq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
  have hTuF' : Tu ∈ F' := Finset.mem_erase.mpr ⟨hTu_ne, hTuF⟩
  have hTvF' : Tv ∈ F' := Finset.mem_erase.mpr ⟨hTv_ne, hTvF⟩
  have hE'_eq : triEdges F' = (triEdges F).erase {u, v} := by
    ext e
    simp only [triEdges, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hec, X, hXF', heX⟩
      obtain ⟨hXT, hXF⟩ := Finset.mem_erase.mp hXF'
      refine ⟨?_, hec, X, hXF, heX⟩
      intro heq; rw [heq] at heX
      exact hXT (hTuniq X ⟨hXF, heX⟩)
    · rintro ⟨heuv, hec, X, hXF, heX⟩
      refine ⟨hec, ?_⟩
      by_cases hXT : X = T
      · subst hXT
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hec
        have ha : a ∈ ({u, v, w} : Finset (Fin r)) := hTeq ▸ heX (by simp)
        have hb : b ∈ ({u, v, w} : Finset (Fin r)) := hTeq ▸ heX (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
        · exact absurd (ha.trans hb.symm) hab
        · exact absurd (by rw [ha, hb]) heuv
        · exact ⟨Tu, hTuF', huw_Tu⟩
        · exact absurd (by rw [ha, hb, Finset.pair_comm]) heuv
        · exact absurd (ha.trans hb.symm) hab
        · exact ⟨Tv, hTvF', by rwa [Finset.pair_comm]⟩
        · exact ⟨Tu, hTuF', by rwa [Finset.pair_comm]⟩
        · exact ⟨Tv, hTvF', hwv_Tv⟩
        · exact absurd (ha.trans hb.symm) hab
      · exact ⟨X, Finset.mem_erase.mpr ⟨hXT, hXF⟩, heX⟩
  have hV'_eq : triVerts F' = triVerts F := by
    ext x
    simp only [triVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨X, hXF', hxX⟩
      exact ⟨X, (Finset.mem_erase.mp hXF').2, hxX⟩
    · rintro ⟨X, hXF, hxX⟩
      by_cases hXT : X = T
      · subst hXT
        rw [hTeq] at hxX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxX
        rcases hxX with rfl | rfl | rfl
        · exact ⟨Tu, hTuF', huw_Tu (by simp)⟩
        · exact ⟨Tv, hTvF', hwv_Tv (by simp)⟩
        · exact ⟨Tu, hTuF', huw_Tu (by simp)⟩
      · exact ⟨X, Finset.mem_erase.mpr ⟨hXT, hXF⟩, hxX⟩
  have hdeg'_eq : ∀ e : Finset (Fin r),
      triDeg F' e = if e ⊆ T then triDeg F e - 1 else triDeg F e := by
    intro e
    dsimp only [triDeg, F']
    have hfilt : (F.erase T).filter (fun X => e ⊆ X) = (F.filter (fun X => e ⊆ X)).erase T := by
      ext X; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hfilt]
    split_ifs with heT
    · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hTF, heT⟩)
    · rw [Finset.erase_eq_of_notMem (fun h => heT (Finset.mem_filter.mp h).2)]
  have hsub_T_iff : ∀ e ∈ triEdges F, e ⊆ T ↔ e = {u, v} ∨ e = {u, w} ∨ e = {w, v} := by
    intro e he
    constructor
    · intro heT
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1
      have ha : a ∈ ({u, v, w} : Finset (Fin r)) := hTeq ▸ heT (by simp)
      have hb : b ∈ ({u, v, w} : Finset (Fin r)) := hTeq ▸ heT (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
      · exact absurd (ha.trans hb.symm) hab
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Finset.pair_comm v u)
      · exact absurd (ha.trans hb.symm) hab
      · exact Or.inr (Or.inr (Finset.pair_comm v w))
      · exact Or.inr (Or.inl (Finset.pair_comm w u))
      · exact Or.inr (Or.inr rfl)
      · exact absurd (ha.trans hb.symm) hab
    · rintro (rfl | rfl | rfl) <;>
        (rw [hTeq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
  -- Link of w in F' (abstract Pw from nochord_open_link_w — zero rotate unfolding!)
  have hwV : w ∈ triVerts F := Finset.mem_filter.mpr ⟨Finset.mem_univ w, T, hTF, by rw [hTeq]; simp⟩
  obtain ⟨Lw, hLw_nd, hLw_len, hwnLw, hLw_iff⟩ := hd.hlink_int w hwV hw_not_C
  obtain ⟨Pw, hPw_nd, hPw_len, hwnPw, hPw_spec⟩ :=
    nochord_open_link_w huv hwu hwv hTeq hTF hLw_nd hLw_len hwnLw hLw_iff
  have hPw_ne : Pw ≠ [] := by intro h; rw [h] at hPw_len; simp at hPw_len
  obtain ⟨hPw_hd, hPw_lt, hPw_link⟩ := hPw_spec hPw_ne
  -- DualConnected F': Tu and Tv are connected via Pw!
  have hTuTv_conn : Relation.ReflTransGen (DualAdj F') Tu Tv := by
    have hfirst_eq : ({w, Pw[0]'(by omega), Pw[1]'(by omega)} : Finset (Fin r)) = Tu := by
      have h01 : Pw[0]'(by omega) ≠ Pw[1]'(by omega) := fun h => by
        have := nodup_getElem_inj hPw_nd (by omega) (by omega) h; omega
      have hmem : ({w, Pw[0]'(by omega), Pw[1]'(by omega)} : Finset (Fin r)) ∈ F' :=
        (hPw_link _ _ h01).mpr (mem_pathEdges_iff.mpr ⟨⟨0, by omega⟩, rfl⟩)
      have h0u : Pw[0]'(by omega) = u := by rw [← List.head_eq_getElem hPw_ne, hPw_hd]
      have hsub : ({u, w} : Finset (Fin r)) ⊆ {w, Pw[0]'(by omega), Pw[1]'(by omega)} := by
        rw [h0u]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      obtain ⟨hneT, hmemF⟩ := Finset.mem_erase.mp hmem
      exact (hTu_pair _ hmemF hsub).resolve_left hneT
    have hlast_eq : ({w, Pw[Pw.length - 2]'(by omega), Pw[Pw.length - 1]'(by omega)} : Finset (Fin r)) = Tv := by
      have hne12 : Pw[Pw.length - 2]'(by omega) ≠ Pw[Pw.length - 1]'(by omega) := fun h => by
        have := nodup_getElem_inj hPw_nd (by omega) (by omega) h; omega
      have hmem : ({w, Pw[Pw.length - 2]'(by omega), Pw[Pw.length - 1]'(by omega)} : Finset (Fin r)) ∈ F' :=
        (hPw_link _ _ hne12).mpr (mem_pathEdges_iff.mpr ⟨⟨Pw.length - 2, by omega⟩, by
          have : Pw.length - 2 + 1 = Pw.length - 1 := by omega
          rw [list_getElem_congr Pw (by omega) (by omega) this]⟩)
      have hlv : Pw[Pw.length - 1]'(by omega) = v := by rw [← List.getLast_eq_getElem hPw_ne, hPw_lt]
      have hsub : ({w, v} : Finset (Fin r)) ⊆ {w, Pw[Pw.length - 2]'(by omega), Pw[Pw.length - 1]'(by omega)} := by
        rw [hlv]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      obtain ⟨hneT, hmemF⟩ := Finset.mem_erase.mp hmem
      exact (hTv_pair _ hmemF hsub).resolve_left hneT
    have hc := link_path_dual_connected hPw_nd hwnPw hPw_link 0 (Pw.length - 2) (by omega) (by omega)
    have hidx : Pw.length - 2 + 1 = Pw.length - 1 := by omega
    rw [list_getElem_congr Pw (by omega) (by omega) hidx] at hc
    rwa [hfirst_eq, hlast_eq] at hc
  have hT_nbrs : ∀ X ∈ F, DualAdj F X T → X = Tu ∨ X = Tv := by
    intro X hXF ⟨_, _, hcard⟩
    have heE : X ∩ T ∈ triEdges F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hcard, X, hXF, Finset.inter_subset_left⟩
    have hXT : X ≠ T := fun h => by have := hd.hF_card T hTF; rw [h, Finset.inter_self] at hcard; omega
    rcases (hsub_T_iff _ heE).mp Finset.inter_subset_right with h | h | h
    · exfalso
      have huvX : ({u, v} : Finset (Fin r)) ⊆ X := h ▸ Finset.inter_subset_left
      exact hXT (hTuniq X ⟨hXF, huvX⟩)
    · left; exact (hTu_pair X hXF (h ▸ Finset.inter_subset_left)).resolve_left hXT
    · right; exact (hTv_pair X hXF (h ▸ Finset.inter_subset_left)).resolve_left hXT
  have hconn' : DualConnected F' := nochord_dual_connected hd.hconn hTF hTuTv_conn hT_nbrs
  -- Build IsDisk F' C'
  have hd' : IsDisk F' C' :=
    { hF_ne := hF'_ne
      hF_card := fun X hX => hd.hF_card X (Finset.mem_erase.mp hX).2
      hC_nodup := hC'_nd
      hC_len := hC'_len
      hC_sub := by
        intro e he
        rw [hC'_ce] at he
        rw [hE'_eq, Finset.mem_erase]
        simp only [Finset.mem_insert, Finset.mem_erase] at he
        rcases he with rfl | rfl | ⟨hne, hce⟩
        · refine ⟨fun h => hw_not_C ?_, huw_E⟩
          have hw_in : w ∈ ({u, v} : Finset (Fin r)) := by rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
          rcases hw_in with rfl | rfl <;> rw [hC_eq] <;> simp
        · refine ⟨fun h => hw_not_C ?_, hwv_E⟩
          have hw_in : w ∈ ({u, v} : Finset (Fin r)) := by rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
          rcases hw_in with rfl | rfl <;> rw [hC_eq] <;> simp
        · exact ⟨hne, hd.hC_sub hce⟩
      hdeg_bdry := by
        intro e he
        rw [hC'_ce] at he
        simp only [Finset.mem_insert, Finset.mem_erase] at he
        rcases he with rfl | rfl | ⟨hne, hce⟩
        · rw [hdeg'_eq, if_pos ((hsub_T_iff _ huw_E).mpr (Or.inr (Or.inl rfl))), huw_deg2]
        · rw [hdeg'_eq, if_pos ((hsub_T_iff _ hwv_E).mpr (Or.inr (Or.inr rfl))), hwv_deg2]
        · rw [hdeg'_eq]
          have hnotT : ¬ e ⊆ T := by
            intro hsub
            rcases (hsub_T_iff e (hd.hC_sub hce)).mp hsub with rfl | rfl | rfl
            · exact hne rfl
            · exact huw_not_C hce
            · exact hwv_not_C hce
          rw [if_neg hnotT, hd.hdeg_bdry e hce]
      hdeg_int := by
        intro e he' he_not_C'
        rw [hE'_eq, Finset.mem_erase] at he'
        rw [hC'_ce] at he_not_C'
        have hnotT : ¬ e ⊆ T := by
          intro hsub
          rcases (hsub_T_iff e he'.2).mp hsub with rfl | rfl | rfl
          · exact he'.1 rfl
          · exact he_not_C' (Finset.mem_insert_self _ _)
          · exact he_not_C' (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hnotC : e ∉ cycleEdges C := fun hce =>
          he_not_C' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he'.1, hce⟩)))
        rw [hdeg'_eq, if_neg hnotT, hd.hdeg_int e he'.2 hnotC]
      hlink_int := by
        intro x hxV' hx_not_C'
        have hxV : x ∈ triVerts F := hV'_eq ▸ hxV'
        have hx_not_C : x ∉ C := fun h => hx_not_C' (by
          rw [hC_eq] at h; dsimp [C']
          rcases List.mem_cons.mp h with rfl | h1
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem u (List.mem_cons_of_mem w h1))
        have hxw : x ≠ w := fun h => hx_not_C' (by dsimp [C']; rw [h]; exact List.mem_cons_of_mem u List.mem_cons_self)
        have hxu : x ≠ u := fun h => hx_not_C' (by dsimp [C']; rw [h]; exact List.mem_cons_self)
        have hxv : x ≠ v := fun h => hx_not_C' (by dsimp [C']; rw [h]; exact List.mem_cons_of_mem u (List.mem_cons_of_mem w List.mem_cons_self))
        obtain ⟨Lx, hLx_nd, hLx_len, hxnLx, hLx_iff⟩ := hd.hlink_int x hxV hx_not_C
        refine ⟨Lx, hLx_nd, hLx_len, hxnLx, fun a b hab => ?_⟩
        rw [← hLx_iff a b hab]
        simp only [F', Finset.mem_erase, and_iff_right_iff_imp]
        intro _ heq
        have : x ∈ T := by rw [← heq]; simp
        rw [hTeq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> contradiction
      hlink_bdry := by
        intro x hxC'
        by_cases hxw : x = w
        · subst x
          refine ⟨Pw, hPw_nd, by omega, hwnPw, fun hne => ?_⟩
          refine ⟨?_, ?_, ?_, hPw_link⟩
          · rw [hPw_hd, hC'_ce, Finset.pair_comm]; exact Finset.mem_insert_self _ _
          · rw [hPw_lt, hC'_ce]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [hPw_hd, hPw_lt]; exact huv
        · by_cases hxu : x = u
          · subst x
            obtain ⟨Pu, hPu_nd, hPu_len, hunPu, hPu_spec⟩ := hd.hlink_bdry u (by rw [hC_eq]; exact List.mem_cons_self)
            exact nochord_trim_link_end huv hwu.symm hTeq (fun X hX hs => hTuniq X ⟨hX, hs⟩)
              hd.hC_nodup hd.hC_len hw_not_C huv_ce
              (by rw [hC'_ce]; exact Finset.mem_insert_self _ _)
              (fun e he hne => by rw [hC'_ce]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, he⟩)))
              hPu_nd hPu_len hunPu hPu_spec
          · by_cases hxv : x = v
            · subst x
              obtain ⟨Pv, hPv_nd, hPv_len, hvnPv, hPv_spec⟩ := hd.hlink_bdry v (by rw [hC_eq]; exact List.mem_cons_of_mem u List.mem_cons_self)
              have hTeq_vu : T = {v, u, w} := by
                rw [hTeq]; exact Finset.insert_comm u v {w}
              exact nochord_trim_link_end huv.symm hwv.symm hTeq_vu
                (fun X hX hs => hTuniq X ⟨hX, by rwa [Finset.pair_comm]⟩)
                hd.hC_nodup hd.hC_len hw_not_C (by rwa [Finset.pair_comm])
                (by rw [hC'_ce, Finset.pair_comm v w]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                (fun e he hne => by
                  rw [hC'_ce]; refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, he⟩))
                  intro h; exact hne (h.trans (Finset.pair_comm u v)))
                hPv_nd hPv_len hvnPv hPv_spec
            · have hxC : x ∈ C := by
                dsimp only [C'] at hxC'
                rw [hC_eq]
                rcases List.mem_cons.mp hxC' with h | h1
                · exact absurd h hxu
                · rcases List.mem_cons.mp h1 with h | h2
                  · exact absurd h hxw
                  · exact List.mem_cons_of_mem u h2
              obtain ⟨Px, hPx_nd, hPx_len, hxnPx, hPx_spec⟩ := hd.hlink_bdry x hxC
              refine ⟨Px, hPx_nd, hPx_len, hxnPx, fun hne => ?_⟩
              obtain ⟨h1, h2, h3, h4⟩ := hPx_spec hne
              refine ⟨?_, ?_, h3, fun a b hab => ?_⟩
              · rw [hC'_ce]; refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, h1⟩))
                intro heq; have : x ∈ ({u, v} : Finset (Fin r)) := by rw [← heq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> contradiction
              · rw [hC'_ce]; refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, h2⟩))
                intro heq; have : x ∈ ({u, v} : Finset (Fin r)) := by rw [← heq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> contradiction
              · rw [← h4 a b hab]
                simp only [F', Finset.mem_erase, and_iff_right_iff_imp]
                intro _ heq
                have : x ∈ T := by rw [← heq]; simp
                rw [hTeq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl <;> contradiction
      hconn := hconn'
      hchi := by
        rw [hV'_eq, hE'_eq, Finset.card_erase_of_mem (hd.hC_sub huv_ce), Finset.card_erase_of_mem hTF]
        have hEpos : 1 ≤ (triEdges F).card := Finset.card_pos.mpr ⟨{u, v}, hd.hC_sub huv_ce⟩
        have := hd.hchi; omega }
  exact ⟨F', C', hd', hF'_card_lt, fun hconst' =>
    nochord_glue_constructible hTF (hd.hF_card T hTF) huv hwu hwv hTeq
      (fun X hX hs => hTuniq X ⟨hX, hs⟩) hTuF' huw_Tu hTvF' hwv_Tv hconst'⟩

-- ============================================================================
-- Section 5b: Chord Splitting Step and Strong Induction for IsDisk
-- ============================================================================

lemma chord_split_endpoint_link {r : ℕ} {F F₁ : Finset (Finset (Fin r))}
    {C C₁ C₂ : List (Fin r)} {u w : Fin r}
    (hF₁_sub : F₁ ⊆ F)
    (hF_card : ∀ T ∈ F, T.card = 3)
    (hC_nd : C.Nodup) (hC_len : 3 ≤ C.length)
    (hC1_nd : C₁.Nodup) (hC1_len : 3 ≤ C₁.length)
    (hC2_nd : C₂.Nodup) (hC2_len : 3 ≤ C₂.length)
    (huw : u ≠ w)
    (huw_E : ({u, w} : Finset (Fin r)) ∈ triEdges F)
    (huw_not_C : ({u, w} : Finset (Fin r)) ∉ cycleEdges C)
    (huw_C1 : ({u, w} : Finset (Fin r)) ∈ cycleEdges C₁)
    (huw_C2 : ({u, w} : Finset (Fin r)) ∈ cycleEdges C₂)
    (hCE_union : (cycleEdges C₁).erase {u, w} ∪ (cycleEdges C₂).erase {u, w} = cycleEdges C)
    (hCE_disj : Disjoint ((cycleEdges C₁).erase {u, w}) ((cycleEdges C₂).erase {u, w}))
    (hdeg_bdry : ∀ e ∈ cycleEdges C, triDeg F e = 1)
    (hdeg_int : ∀ e ∈ triEdges F, e ∉ cycleEdges C → triDeg F e = 2)
    (hF₁_bdry : ∀ e ∈ triEdges F, (e ∈ cycleEdges C₁ ↔ Odd (F₁.filter (fun T => e ⊆ T)).card))
    {P : List (Fin r)} (hP_nd : P.Nodup) (hP_len : 2 ≤ P.length) (hunP : u ∉ P)
    (hP_spec : ∀ (hne : P ≠ []),
      ({u, P.head hne} : Finset (Fin r)) ∈ cycleEdges C ∧
      ({u, P.getLast hne} : Finset (Fin r)) ∈ cycleEdges C ∧
      P.head hne ≠ P.getLast hne ∧
      ∀ a b : Fin r, a ≠ b → (({u, a, b} : Finset (Fin r)) ∈ F ↔ ({a, b} : Finset (Fin r)) ∈ pathEdges P)) :
    (∃ P₁ : List (Fin r), P₁.Nodup ∧ 2 ≤ P₁.length ∧ u ∉ P₁ ∧
      ∀ (hne : P₁ ≠ []),
        ({u, P₁.head hne} : Finset (Fin r)) ∈ cycleEdges C₁ ∧
        ({u, P₁.getLast hne} : Finset (Fin r)) ∈ cycleEdges C₁ ∧
        P₁.head hne ≠ P₁.getLast hne ∧
        ∀ a b : Fin r, a ≠ b → (({u, a, b} : Finset (Fin r)) ∈ F₁ ↔ ({a, b} : Finset (Fin r)) ∈ pathEdges P₁)) ∧
    (∃ P₂ : List (Fin r), P₂.Nodup ∧ 2 ≤ P₂.length ∧ u ∉ P₂ ∧
      ∀ (hne : P₂ ≠ []),
        ({u, P₂.head hne} : Finset (Fin r)) ∈ cycleEdges C₂ ∧
        ({u, P₂.getLast hne} : Finset (Fin r)) ∈ cycleEdges C₂ ∧
        P₂.head hne ≠ P₂.getLast hne ∧
        ∀ a b : Fin r, a ≠ b → (({u, a, b} : Finset (Fin r)) ∈ F \ F₁ ↔ ({a, b} : Finset (Fin r)) ∈ pathEdges P₂)) := by
  have hP_ne : P ≠ [] := by intro h; rw [h] at hP_len; simp at hP_len
  obtain ⟨hP_hd_ce, hP_lt_ce, hP_hl_ne, hP_iff⟩ := hP_spec hP_ne
  -- Show one of {u, P.head}, {u, P.getLast} is in (cycleEdges C₁).erase {u, w} and the other in C₂
  have hhd_split : ({u, P.head hP_ne} : Finset (Fin r)) ∈ (cycleEdges C₁).erase {u, w} ∨
      ({u, P.head hP_ne} : Finset (Fin r)) ∈ (cycleEdges C₂).erase {u, w} := by
    rw [← Finset.mem_union, hCE_union]; exact hP_hd_ce
  have hlt_split : ({u, P.getLast hP_ne} : Finset (Fin r)) ∈ (cycleEdges C₁).erase {u, w} ∨
      ({u, P.getLast hP_ne} : Finset (Fin r)) ∈ (cycleEdges C₂).erase {u, w} := by
    rw [← Finset.mem_union, hCE_union]; exact hP_lt_ce
  -- u has degree 2 in cycleEdges C₁, one of which is {u, w}, so at most one other edge at u is in C₁!
  have hu_C1 : u ∈ C₁ := (cycleEdges_card_two hC1_nd (by omega) huw_C1).2 u (by simp)
  have hu_C2 : u ∈ C₂ := (cycleEdges_card_two hC2_nd (by omega) huw_C2).2 u (by simp)
  have hnot_both_C1 : ¬ (({u, P.head hP_ne} : Finset (Fin r)) ∈ (cycleEdges C₁).erase {u, w} ∧
      ({u, P.getLast hP_ne} : Finset (Fin r)) ∈ (cycleEdges C₁).erase {u, w}) := by
    rintro ⟨h1, h2⟩
    have h1' := Finset.mem_erase.mp h1
    have h2' := Finset.mem_erase.mp h2
    have hw_ne_hd : w ≠ P.head hP_ne := fun h => h1'.1 (by rw [h])
    have hw_ne_lt : w ≠ P.getLast hP_ne := fun h => h2'.1 (by rw [h])
    have hcases := cycle_two_nbrs_unique hC1_nd hC1_len huw_C1 h1'.2 hw_ne_hd h2'.2
    rcases hcases with h | h
    · exact hw_ne_lt h.symm
    · exact hP_hl_ne h.symm
  have hnot_both_C2 : ¬ (({u, P.head hP_ne} : Finset (Fin r)) ∈ (cycleEdges C₂).erase {u, w} ∧
      ({u, P.getLast hP_ne} : Finset (Fin r)) ∈ (cycleEdges C₂).erase {u, w}) := by
    rintro ⟨h1, h2⟩
    have h1' := Finset.mem_erase.mp h1
    have h2' := Finset.mem_erase.mp h2
    have hw_ne_hd : w ≠ P.head hP_ne := fun h => h1'.1 (by rw [h])
    have hw_ne_lt : w ≠ P.getLast hP_ne := fun h => h2'.1 (by rw [h])
    have hcases := cycle_two_nbrs_unique hC2_nd hC2_len huw_C2 h1'.2 hw_ne_hd h2'.2
    rcases hcases with h | h
    · exact hw_ne_lt h.symm
    · exact hP_hl_ne h.symm
  -- Orient P into P0 so {u, P0.head} ∈ (cycleEdges C₁).erase {u, w} and {u, P0.getLast} ∈ (cycleEdges C₂).erase {u, w}
  have hex_P0 : ∃ P0 : List (Fin r), P0.Nodup ∧ 2 ≤ P0.length ∧ u ∉ P0 ∧
      pathEdges P0 = pathEdges P ∧
      ∀ (hne : P0 ≠ []),
        ({u, P0.head hne} : Finset (Fin r)) ∈ (cycleEdges C₁).erase {u, w} ∧
        ({u, P0.getLast hne} : Finset (Fin r)) ∈ (cycleEdges C₂).erase {u, w} ∧
        P0.head hne ≠ P0.getLast hne := by
    rcases hhd_split with h1 | h2
    · have hlt2 : ({u, P.getLast hP_ne} : Finset (Fin r)) ∈ (cycleEdges C₂).erase {u, w} :=
        hlt_split.resolve_left (fun h => hnot_both_C1 ⟨h1, h⟩)
      exact ⟨P, hP_nd, hP_len, hunP, rfl, fun _ => ⟨h1, hlt2, hP_hl_ne⟩⟩
    · have hlt1 : ({u, P.getLast hP_ne} : Finset (Fin r)) ∈ (cycleEdges C₁).erase {u, w} :=
        hlt_split.resolve_right (fun h => hnot_both_C2 ⟨h2, h⟩)
      refine ⟨P.reverse, List.nodup_reverse.mpr hP_nd, by simpa using hP_len,
        by simpa using hunP, pathEdges_reverse P, fun hne => ?_⟩
      rw [List.head_reverse, List.getLast_reverse]
      exact ⟨hlt1, h2, hP_hl_ne.symm⟩
  obtain ⟨P0, hP0_nd, hP0_len, hunP0, hP0_pe, hP0_spec⟩ := hex_P0
  have hP0_ne : P0 ≠ [] := by intro h; rw [h] at hP0_len; simp at hP0_len
  obtain ⟨hP0_hd_C1, hP0_lt_C2, hP0_hl_ne⟩ := hP0_spec hP0_ne
  have hP0_iff : ∀ a b : Fin r, a ≠ b → (({u, a, b} : Finset (Fin r)) ∈ F ↔ ({a, b} : Finset (Fin r)) ∈ pathEdges P0) :=
    fun a b hab => by rw [hP0_pe]; exact hP_iff a b hab
  -- Find w inside P0 at an interior index k (0 < k < P0.length - 1)
  have hw_in_P0 : w ∈ P0 := by
    obtain ⟨_, T, hTF, huwT⟩ := (Finset.mem_filter.mp huw_E).2
    obtain ⟨x, hxu, hxw, hTeq⟩ := tri_third_vertex (hF_card T hTF) huw (huwT (by simp)) (huwT (by simp))
    have hmem : ({w, x} : Finset (Fin r)) ∈ pathEdges P0 := (hP0_iff w x hxw.symm).mp (by rwa [← hTeq])
    exact (pathEdges_card_two hP0_nd hmem).2 w (by simp)
  obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw_in_P0
  have hk0 : 0 < k := by
    by_contra h; have hk_eq : k = 0 := by omega
    have hw_hd : w = P0.head hP0_ne := by rw [List.head_eq_getElem hP0_ne, ← hkw]; exact list_getElem_congr P0 hk (by omega) hk_eq
    exact (Finset.mem_erase.mp hP0_hd_C1).1 (by rw [hw_hd])
  have hk1 : k + 1 < P0.length := by
    by_contra h; have hk_eq : k = P0.length - 1 := by omega
    have hw_lt : w = P0.getLast hP0_ne := by rw [List.getLast_eq_getElem hP0_ne, ← hkw]; exact list_getElem_congr P0 hk (by omega) hk_eq
    exact (Finset.mem_erase.mp hP0_lt_C2).1 (by rw [hw_lt])
  -- Split P0 at k into P₁ = P0.take (k+1) and P₂ = P0.drop k
  have hsp := path_split_at hP0_nd hk0 hk1
  let P₁ := P0.take (k + 1)
  let P₂ := P0.drop k
  have hP1_nd : P₁.Nodup := hsp.1
  have hP2_nd : P₂.Nodup := hsp.2.1
  have hP1_len : 2 ≤ P₁.length := hsp.2.2.1
  have hP2_len : 2 ≤ P₂.length := hsp.2.2.2.1
  have hP1_ne : P₁ ≠ [] := by intro h; rw [h] at hP1_len; simp at hP1_len
  have hP2_ne : P₂ ≠ [] := by intro h; rw [h] at hP2_len; simp at hP2_len
  obtain ⟨hP1_hd, hP1_lt⟩ := hsp.2.2.2.2.1 hP1_ne hP0_ne
  obtain ⟨hP2_hd, hP2_lt⟩ := hsp.2.2.2.2.2.1 hP2_ne hP0_ne
  have hP12_union : pathEdges P₁ ∪ pathEdges P₂ = pathEdges P0 := hsp.2.2.2.2.2.2.1
  have hP12_disj : Disjoint (pathEdges P₁) (pathEdges P₂) := hsp.2.2.2.2.2.2.2
  have hunP1 : u ∉ P₁ := fun h => hunP0 (List.mem_of_mem_take h)
  have hunP2 : u ∉ P₂ := fun h => hunP0 (List.mem_of_mem_drop h)
  -- Helper: adjacent triangles in P0 sharing {u, P0[i]} with 0 < i < P0.length - 1 and i ≠ k have same F₁ membership
  have hsame_step : ∀ (i : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < P0.length) (hik : i ≠ k),
      ({u, P0[i - 1]'(by omega), P0[i]'(by omega)} : Finset (Fin r)) ∈ F₁ ↔
      ({u, P0[i]'(by omega), P0[i + 1]'hi1} : Finset (Fin r)) ∈ F₁ := by
    intro i hi0 hi1 hik
    set a : Fin r := P0[i - 1]'(by omega) with ha_def
    set b : Fin r := P0[i]'(by omega) with hb_def
    set c : Fin r := P0[i + 1]'hi1 with hc_def
    have h01 : a ≠ b := fun h => by
      have := nodup_getElem_inj hP0_nd (by omega) (by omega) h; omega
    have h12 : b ≠ c := fun h => by
      have := nodup_getElem_inj hP0_nd (by omega) hi1 h; omega
    have h02 : a ≠ c := fun h => by
      have := nodup_getElem_inj hP0_nd (by omega) hi1 h; omega
    have hu0 : u ≠ a := fun h => hunP0 (h ▸ ha_def ▸ List.getElem_mem _)
    have hu1 : u ≠ b := fun h => hunP0 (h ▸ hb_def ▸ List.getElem_mem _)
    have hT1 : ({u, a, b} : Finset (Fin r)) ∈ F :=
      (hP0_iff a b h01).mpr (mem_pathEdges_iff.mpr ⟨⟨i - 1, by omega⟩, by
        rw [ha_def, hb_def, list_getElem_congr P0 (by omega) (by omega) (Nat.sub_add_cancel hi0)]⟩)
    have hT2 : ({u, b, c} : Finset (Fin r)) ∈ F :=
      (hP0_iff b c h12).mpr (mem_pathEdges_iff.mpr ⟨⟨i, by omega⟩, rfl⟩)
    have hTne : ({u, a, b} : Finset (Fin r)) ≠ {u, b, c} := by
      intro heq
      have ha_in : a ∈ ({u, b, c} : Finset (Fin r)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
      rcases ha_in with h | h | h
      · exact hu0 h.symm
      · exact h01 h
      · exact h02 h
    have hei_sub1 : ({u, b} : Finset (Fin r)) ⊆ {u, a, b} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)
    have hei_sub2 : ({u, b} : Finset (Fin r)) ⊆ {u, b, c} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    have hei_E : ({u, b} : Finset (Fin r)) ∈ triEdges F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.card_pair hu1,
        {u, b, c}, hT2, hei_sub2⟩
    have hei_not_C : ({u, b} : Finset (Fin r)) ∉ cycleEdges C := by
      intro hce
      have hhd_ce : ({u, P0.head hP0_ne} : Finset (Fin r)) ∈ cycleEdges C :=
        hCE_union ▸ Finset.mem_union_left _ hP0_hd_C1
      have hlt_ce : ({u, P0.getLast hP0_ne} : Finset (Fin r)) ∈ cycleEdges C :=
        hCE_union ▸ Finset.mem_union_right _ hP0_lt_C2
      rcases cycle_two_nbrs_unique hC_nd hC_len hhd_ce hlt_ce hP0_hl_ne hce with h | h
      · rw [List.head_eq_getElem hP0_ne] at h
        have := nodup_getElem_inj hP0_nd (by omega) (by omega) (hb_def.symm.trans h); omega
      · rw [List.getLast_eq_getElem hP0_ne] at h
        have := nodup_getElem_inj hP0_nd (by omega) (by omega) (hb_def.symm.trans h); omega
    have hei_not_C1 : ({u, b} : Finset (Fin r)) ∉ cycleEdges C₁ := by
      intro hce1
      by_cases heiw : ({u, b} : Finset (Fin r)) = {u, w}
      · have hmem : b ∈ ({u, w} : Finset (Fin r)) := by rw [← heiw]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hu1 h.symm
        · exact hik (nodup_getElem_inj hP0_nd (by omega) hk (hb_def.symm.trans (h.trans hkw.symm)))
      · exact hei_not_C (hCE_union ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨heiw, hce1⟩))
    have hdeg2 : triDeg F {u, b} = 2 := hdeg_int {u, b} hei_E hei_not_C
    obtain ⟨T2', hT2'F, hT2'ne, heiT2', hpair⟩ := tri_deg_two_pair hdeg2 hT1 hei_sub1
    have hT2_eq : ({u, b, c} : Finset (Fin r)) = T2' :=
      (hpair {u, b, c} hT2 hei_sub2).resolve_left hTne.symm
    have hfilt_eq : F.filter (fun T => ({u, b} : Finset (Fin r)) ⊆ T) = {{u, a, b}, {u, b, c}} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hTF, heiT⟩; rw [hT2_eq]; exact hpair T hTF heiT
      · rintro (rfl | rfl)
        · exact ⟨hT1, hei_sub1⟩
        · exact ⟨hT2, hei_sub2⟩
    have hnot_odd : ¬ Odd (F₁.filter (fun T => ({u, b} : Finset (Fin r)) ⊆ T)).card :=
      fun h => hei_not_C1 ((hF₁_bdry {u, b} hei_E).mpr h)
    have hsub_F1 : F₁.filter (fun T => ({u, b} : Finset (Fin r)) ⊆ T) =
        (F.filter (fun T => ({u, b} : Finset (Fin r)) ⊆ T)).filter (fun T => T ∈ F₁) := by
      ext T; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hF₁_sub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    rw [hsub_F1, hfilt_eq] at hnot_odd
    by_cases h1 : ({u, a, b} : Finset (Fin r)) ∈ F₁ <;>
    by_cases h2 : ({u, b, c} : Finset (Fin r)) ∈ F₁
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exfalso; apply hnot_odd
      have hcard1 : (({({u, a, b} : Finset (Fin r)), {u, b, c}} : Finset _).filter (fun T => T ∈ F₁)).card = 1 := by
        simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]
      rw [hcard1]; exact ⟨0, rfl⟩
    · exfalso; apply hnot_odd
      have hcard1 : (({({u, a, b} : Finset (Fin r)), {u, b, c}} : Finset _).filter (fun T => T ∈ F₁)).card = 1 := by
        simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]
      rw [hcard1]; exact ⟨0, rfl⟩
    · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  -- Every triangle of P₁ is in F₁!
  have hP1_all_F1 : ∀ (i : ℕ) (hi : i + 1 < P₁.length),
      ({u, P₁[i]'(by omega), P₁[i + 1]'hi} : Finset (Fin r)) ∈ F₁ := by
    have hP1_len_eq : P₁.length = k + 1 := List.length_take_of_le (by omega)
    have hfirst_F1 : ({u, P₁[0]'(by omega), P₁[1]'(by omega)} : Finset (Fin r)) ∈ F₁ := by
      set p0 : Fin r := P₁[0]'(by omega) with hp0_def
      set p1 : Fin r := P₁[1]'(by omega) with hp1_def
      have h01 : p0 ≠ p1 := fun h => by
        have := nodup_getElem_inj hP1_nd (by omega) (by omega) h; omega
      have hT0 : ({u, p0, p1} : Finset (Fin r)) ∈ F :=
        (hP0_iff p0 p1 h01).mpr (hP12_union ▸ Finset.mem_union_left _ (mem_pathEdges_iff.mpr ⟨⟨0, by omega⟩, rfl⟩))
      have h0eq : p0 = P0.head hP0_ne := by rw [hp0_def, ← List.head_eq_getElem hP1_ne, hP1_hd]
      have he0_C1 : ({u, p0} : Finset (Fin r)) ∈ cycleEdges C₁ := by
        rw [h0eq]; exact (Finset.mem_erase.mp hP0_hd_C1).2
      have he0_C : ({u, p0} : Finset (Fin r)) ∈ cycleEdges C := by
        rw [h0eq]; exact hCE_union ▸ Finset.mem_union_left _ hP0_hd_C1
      have hsub0 : ({u, p0} : Finset (Fin r)) ⊆ {u, p0, p1} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      have he0_E : ({u, p0} : Finset (Fin r)) ∈ triEdges F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.card_pair (fun h => hunP1 (h ▸ hp0_def ▸ List.getElem_mem _)), {u, p0, p1}, hT0, hsub0⟩
      have hodd := (hF₁_bdry {u, p0} he0_E).mp he0_C1
      obtain ⟨T', hT'm⟩ := Finset.card_pos.mp (show 0 < (F₁.filter (fun T => ({u, p0} : Finset (Fin r)) ⊆ T)).card by
        obtain ⟨m, hm⟩ := hodd; omega)
      obtain ⟨hT'F1, he0T'⟩ := Finset.mem_filter.mp hT'm
      obtain ⟨_, _, huniq⟩ := tri_deg_one_unique (hdeg_bdry {u, p0} he0_C)
      have heq : T' = {u, p0, p1} :=
        (huniq T' ⟨hF₁_sub hT'F1, he0T'⟩).trans (huniq {u, p0, p1} ⟨hT0, hsub0⟩).symm
      rwa [← heq]
    have hstep1 : ∀ (m : ℕ) (hm : m + 2 < P₁.length),
        ({u, P₁[m]'(by omega), P₁[m + 1]'(by omega)} : Finset (Fin r)) ∈ F₁ ↔
        ({u, P₁[m + 1]'(by omega), P₁[m + 2]'hm} : Finset (Fin r)) ∈ F₁ := by
      intro m hm
      have hget : ∀ (t : ℕ) (ht : t < P₁.length), P₁[t]'ht = P0[t]'(by omega) := fun t ht => by simp [P₁]
      rw [hget m (by omega), hget (m + 1) (by omega), hget (m + 2) hm]
      simpa [Nat.add_sub_cancel] using hsame_step (m + 1) (by omega) (by omega) (by omega)
    intro i hi
    exact (path_constant_membership hstep1 0 i (by omega) hi).mp hfirst_F1
  -- Every triangle of P₂ is NOT in F₁ (hence in F \ F₁)!
  have hP2_all_F2 : ∀ (i : ℕ) (hi : i + 1 < P₂.length),
      ({u, P₂[i]'(by omega), P₂[i + 1]'hi} : Finset (Fin r)) ∉ F₁ := by
    have hP2_len_eq : P₂.length = P0.length - k := List.length_drop
    have hlast_not_F1 : ({u, P₂[P₂.length - 2]'(by omega), P₂[P₂.length - 1]'(by omega)} : Finset (Fin r)) ∉ F₁ := by
      set q0 : Fin r := P₂[P₂.length - 2]'(by omega) with hq0_def
      set q1 : Fin r := P₂[P₂.length - 1]'(by omega) with hq1_def
      intro hmemF1
      have hl_eq : q1 = P0.getLast hP0_ne := by
        rw [hq1_def, ← List.getLast_eq_getElem hP2_ne, hP2_lt]
      have hel_C2 : ({u, q1} : Finset (Fin r)) ∈ (cycleEdges C₂).erase {u, w} := by
        rwa [hl_eq]
      have hel_not_C1 : ({u, q1} : Finset (Fin r)) ∉ cycleEdges C₁ := by
        intro hce1
        have hne_uw : ({u, q1} : Finset (Fin r)) ≠ {u, w} := (Finset.mem_erase.mp hel_C2).1
        exact Finset.disjoint_left.mp hCE_disj (Finset.mem_erase.mpr ⟨hne_uw, hce1⟩) hel_C2
      have hel_C : ({u, q1} : Finset (Fin r)) ∈ cycleEdges C :=
        hCE_union ▸ Finset.mem_union_right _ hel_C2
      have hsubl : ({u, q1} : Finset (Fin r)) ⊆ {u, q0, q1} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)
      have hel_E : ({u, q1} : Finset (Fin r)) ∈ triEdges F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.card_pair (fun h => hunP2 (h ▸ hq1_def ▸ List.getElem_mem _)), {u, q0, q1}, hF₁_sub hmemF1, hsubl⟩
      have hcard1 : (F₁.filter (fun T => ({u, q1} : Finset (Fin r)) ⊆ T)).card = 1 := by
        have hpos : 1 ≤ (F₁.filter (fun T => ({u, q1} : Finset (Fin r)) ⊆ T)).card :=
          Finset.card_pos.mpr ⟨{u, q0, q1}, Finset.mem_filter.mpr ⟨hmemF1, hsubl⟩⟩
        have hle : (F₁.filter (fun T => ({u, q1} : Finset (Fin r)) ⊆ T)).card ≤ 1 :=
          (Finset.card_le_card (Finset.filter_subset_filter _ hF₁_sub)).trans_eq (hdeg_bdry {u, q1} hel_C)
        omega
      exact hel_not_C1 ((hF₁_bdry {u, q1} hel_E).mpr (by rw [hcard1]; exact ⟨0, rfl⟩))
    have hstep2 : ∀ (m : ℕ) (hm : m + 2 < P₂.length),
        ({u, P₂[m]'(by omega), P₂[m + 1]'(by omega)} : Finset (Fin r)) ∈ F₁ ↔
        ({u, P₂[m + 1]'(by omega), P₂[m + 2]'hm} : Finset (Fin r)) ∈ F₁ := by
      intro m hm
      have hget : ∀ (t : ℕ) (ht : t < P₂.length), P₂[t]'ht = P0[k + t]'(by omega) := fun t ht => by simp [P₂]
      rw [hget m (by omega), hget (m + 1) (by omega), hget (m + 2) hm]
      have hs := hsame_step (k + m + 1) (by omega) (by omega) (by omega)
      have heq1 : k + m + 1 - 1 = k + m := by omega
      have heq2 : k + (m + 1) = k + m + 1 := by omega
      have heq3 : k + (m + 2) = k + m + 1 + 1 := by omega
      rw [list_getElem_congr P0 (by omega) (by omega) heq2,
        list_getElem_congr P0 (by omega) (by omega) heq3]
      simpa only [heq1] using hs
    intro i hi hmem
    have hiff := path_constant_membership hstep2 i (P₂.length - 2) hi (by omega)
    have hlast_eq : P₂.length - 2 + 1 = P₂.length - 1 := by omega
    rw [list_getElem_congr P₂ (by omega) (by omega) hlast_eq] at hiff
    exact hlast_not_F1 (hiff.mp hmem)
  -- Package P₁ and P₂!
  refine ⟨⟨P₁, hP1_nd, hP1_len, hunP1, fun hne => ?_⟩, ⟨P₂, hP2_nd, hP2_len, hunP2, fun hne => ?_⟩⟩
  · refine ⟨?_, ?_, ?_, fun a b hab => ?_⟩
    · rw [hP1_hd]; exact (Finset.mem_erase.mp hP0_hd_C1).2
    · rw [hP1_lt, hkw]; exact huw_C1
    · rw [hP1_hd, hP1_lt, hkw]; intro h; exact (Finset.mem_erase.mp hP0_hd_C1).1 (by rw [h])
    · constructor
      · intro hF1
        have hpe := (hP0_iff a b hab).mp (hF₁_sub hF1)
        rw [← hP12_union, Finset.mem_union] at hpe
        refine hpe.resolve_right (fun hpe2 => ?_)
        rw [mem_pathEdges_iff] at hpe2
        rcases hpe2 with ⟨i, hi⟩
        have hTeq : ({u, a, b} : Finset (Fin r)) = {u, P₂[i.1]'(by omega), P₂[i.1 + 1]'(by omega)} :=
          congr_arg (insert u) hi.symm
        exact hP2_all_F2 i.1 (by omega) (hTeq ▸ hF1)
      · intro hpe1
        rw [mem_pathEdges_iff] at hpe1
        rcases hpe1 with ⟨i, hi⟩
        have hTeq : ({u, a, b} : Finset (Fin r)) = {u, P₁[i.1]'(by omega), P₁[i.1 + 1]'(by omega)} :=
          congr_arg (insert u) hi.symm
        rw [hTeq]; exact hP1_all_F1 i.1 (by omega)
  · refine ⟨?_, ?_, ?_, fun a b hab => ?_⟩
    · rw [hP2_hd, hkw]; exact huw_C2
    · rw [hP2_lt]; exact (Finset.mem_erase.mp hP0_lt_C2).2
    · rw [hP2_hd, hP2_lt, hkw]; intro h; exact (Finset.mem_erase.mp hP0_lt_C2).1 (by rw [← h])
    · constructor
      · intro hF2
        obtain ⟨hF, hnotF1⟩ := Finset.mem_sdiff.mp hF2
        have hpe := (hP0_iff a b hab).mp hF
        rw [← hP12_union, Finset.mem_union] at hpe
        refine hpe.resolve_left (fun hpe1 => hnotF1 ?_)
        rw [mem_pathEdges_iff] at hpe1
        rcases hpe1 with ⟨i, hi⟩
        have hTeq : ({u, a, b} : Finset (Fin r)) = {u, P₁[i.1]'(by omega), P₁[i.1 + 1]'(by omega)} :=
          congr_arg (insert u) hi.symm
        rw [hTeq]; exact hP1_all_F1 i.1 (by omega)
      · intro hpe2
        have hF : ({u, a, b} : Finset (Fin r)) ∈ F :=
          (hP0_iff a b hab).mpr (hP12_union ▸ Finset.mem_union_right _ hpe2)
        refine Finset.mem_sdiff.mpr ⟨hF, ?_⟩
        rw [mem_pathEdges_iff] at hpe2
        rcases hpe2 with ⟨i, hi⟩
        have hTeq : ({u, a, b} : Finset (Fin r)) = {u, P₂[i.1]'(by omega), P₂[i.1 + 1]'(by omega)} :=
          congr_arg (insert u) hi.symm
        rw [hTeq]; exact hP2_all_F2 i.1 (by omega)

-- Generic DualConnected helper for a subcomplex F' bounded by a single cycle C' inside a ker(d2)=0 complex F

lemma subdisk_dual_connected {r : ℕ} {F F' : Finset (Finset (Fin r))} {C' : List (Fin r)}
    (hsub : F' ⊆ F)
    (hF_card : ∀ T ∈ F, T.card = 3)
    (hker : ∀ S ⊆ F', (∀ e ∈ triEdges F, Even (S.filter (fun T => e ⊆ T)).card) → S = ∅)
    (hC'_nd : C'.Nodup) (hC'_len : 3 ≤ C'.length)
    (hdeg_bdry' : ∀ e ∈ cycleEdges C', triDeg F' e = 1)
    (hdeg_int' : ∀ e ∈ triEdges F', e ∉ cycleEdges C' → triDeg F' e = 2)
    (hlink_bdry' : ∀ v ∈ C',
      ∃ P : List (Fin r), P.Nodup ∧ 2 ≤ P.length ∧ v ∉ P ∧
        ∀ (hne : P ≠ []),
          ({v, P.head hne} : Finset (Fin r)) ∈ cycleEdges C' ∧
          ({v, P.getLast hne} : Finset (Fin r)) ∈ cycleEdges C' ∧
          P.head hne ≠ P.getLast hne ∧
          ∀ a b : Fin r, a ≠ b → (({v, a, b} : Finset (Fin r)) ∈ F' ↔ ({a, b} : Finset (Fin r)) ∈ pathEdges P)) :
    DualConnected F' := by
  have hsymm : ∀ A B, Relation.ReflTransGen (DualAdj F') A B → Relation.ReflTransGen (DualAdj F') B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail B C _ hBC ih =>
      exact (Relation.ReflTransGen.single ⟨hBC.2.1, hBC.1, by rw [Finset.inter_comm]; exact hBC.2.2⟩).trans ih
  let edgeAt (i : ℕ) (hi : i < C'.length) : Finset (Fin r) :=
    {C'[i]'hi, C'[(i + 1) % C'.length]'(Nat.mod_lt _ (by omega))}
  have hedge_ce : ∀ (i : ℕ) (hi : i < C'.length), edgeAt i hi ∈ cycleEdges C' :=
    fun i hi => mem_cycleEdges_iff.mpr ⟨⟨i, hi⟩, rfl⟩
  let triAt (i : ℕ) (hi : i < C'.length) : Finset (Fin r) :=
    (tri_deg_one_unique (hdeg_bdry' _ (hedge_ce i hi))).choose
  have htriAt_spec : ∀ (i : ℕ) (hi : i < C'.length),
      triAt i hi ∈ F' ∧ edgeAt i hi ⊆ triAt i hi :=
    fun i hi => (tri_deg_one_unique (hdeg_bdry' _ (hedge_ce i hi))).choose_spec.1
  have htriAt_uniq : ∀ (i : ℕ) (hi : i < C'.length) (X : Finset (Fin r)),
      X ∈ F' → edgeAt i hi ⊆ X → X = triAt i hi :=
    fun i hi X hX hs => (tri_deg_one_unique (hdeg_bdry' _ (hedge_ce i hi))).choose_spec.2 X ⟨hX, hs⟩
  -- Consecutive boundary triangles triAt i and triAt (i+1) are DualAdj F'-connected via link of C'[i+1]!
  have hstep : ∀ (i : ℕ) (hi : i + 1 < C'.length),
      Relation.ReflTransGen (DualAdj F') (triAt i (by omega)) (triAt (i + 1) hi) := by
    intro i hi
    let x := C'[i + 1]'hi
    have hxC' : x ∈ C' := List.getElem_mem hi
    obtain ⟨Px, hPx_nd, hPx_len, hxnPx, hPx_spec⟩ := hlink_bdry' x hxC'
    have hPx_ne : Px ≠ [] := by intro h; rw [h] at hPx_len; simp at hPx_len
    obtain ⟨hPx_hd_ce, hPx_lt_ce, hPx_hl_ne, hPx_iff⟩ := hPx_spec hPx_ne
    have h0_eq : ({x, C'[i]'(by omega)} : Finset (Fin r)) = edgeAt i (by omega) := by
      dsimp only [edgeAt, x]
      have hmod : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt hi
      rw [list_getElem_congr C' (Nat.mod_lt _ (by omega)) hi hmod, Finset.pair_comm]
    have h1_eq : ({x, C'[(i + 1 + 1) % C'.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin r)) = edgeAt (i + 1) hi := rfl
    have h0_end : C'[i]'(by omega) = Px.head hPx_ne ∨ C'[i]'(by omega) = Px.getLast hPx_ne :=
      cycle_two_nbrs_unique hC'_nd hC'_len hPx_hd_ce hPx_lt_ce hPx_hl_ne (h0_eq.symm ▸ hedge_ce i (by omega))
    have h1_end : C'[(i + 1 + 1) % C'.length]'(Nat.mod_lt _ (by omega)) = Px.head hPx_ne ∨
        C'[(i + 1 + 1) % C'.length]'(Nat.mod_lt _ (by omega)) = Px.getLast hPx_ne :=
      cycle_two_nbrs_unique hC'_nd hC'_len hPx_hd_ce hPx_lt_ce hPx_hl_ne (h1_eq.symm ▸ hedge_ce (i + 1) hi)
    have hT_first : ({x, Px[0]'(by omega), Px[1]'(by omega)} : Finset (Fin r)) ∈ F' :=
      (hPx_iff _ _ (fun h => by have := nodup_getElem_inj hPx_nd (by omega) (by omega) h; omega)).mpr
        (mem_pathEdges_iff.mpr ⟨⟨0, by omega⟩, rfl⟩)
    have hT_last : ({x, Px[Px.length - 2]'(by omega), Px[Px.length - 1]'(by omega)} : Finset (Fin r)) ∈ F' :=
      (hPx_iff _ _ (fun h => by have := nodup_getElem_inj hPx_nd (by omega) (by omega) h; omega)).mpr
        (mem_pathEdges_iff.mpr ⟨⟨Px.length - 2, by omega⟩, by
          rw [list_getElem_congr Px (by omega) (by omega) (by omega : Px.length - 2 + 1 = Px.length - 1)]⟩)
    have hconn_ends : Relation.ReflTransGen (DualAdj F')
        ({x, Px[0]'(by omega), Px[1]'(by omega)} : Finset (Fin r))
        ({x, Px[Px.length - 2]'(by omega), Px[Px.length - 1]'(by omega)} : Finset (Fin r)) := by
      have hc := link_path_dual_connected hPx_nd hxnPx hPx_iff 0 (Px.length - 2) (by omega) (by omega)
      rw [list_getElem_congr Px (by omega) (by omega) (by omega : Px.length - 2 + 1 = Px.length - 1)] at hc
      exact hc
    have hne_nbrs : C'[i]'(by omega) ≠ C'[(i + 1 + 1) % C'.length]'(Nat.mod_lt _ (by omega)) := by
      intro h
      have hidx := nodup_getElem_inj hC'_nd (by omega) (Nat.mod_lt _ (by omega)) h
      by_cases hlt : i + 2 < C'.length
      · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
      · have : i + 1 + 1 = C'.length := by omega
        rw [this, Nat.mod_self] at hidx; omega
    have hhd0 : Px[0]'(by omega) = Px.head hPx_ne := (List.head_eq_getElem hPx_ne).symm
    have hlt0 : Px[Px.length - 1]'(by omega) = Px.getLast hPx_ne := (List.getLast_eq_getElem hPx_ne).symm
    rcases h0_end with h0 | h0
    · have h1 : C'[(i + 1 + 1) % C'.length]'(Nat.mod_lt _ (by omega)) = Px.getLast hPx_ne :=
        h1_end.resolve_left (fun h => hne_nbrs (h0.trans h.symm))
      have heqA : ({x, Px[0]'(by omega), Px[1]'(by omega)} : Finset (Fin r)) = triAt i (by omega) :=
        htriAt_uniq i (by omega) _ hT_first (by
          rw [← h0_eq, h0, ← hhd0]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
      have heqB : ({x, Px[Px.length - 2]'(by omega), Px[Px.length - 1]'(by omega)} : Finset (Fin r)) = triAt (i + 1) hi :=
        htriAt_uniq (i + 1) hi _ hT_last (by
          rw [← h1_eq, h1, ← hlt0]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
      rwa [heqA, heqB] at hconn_ends
    · have h1 : C'[(i + 1 + 1) % C'.length]'(Nat.mod_lt _ (by omega)) = Px.head hPx_ne :=
        h1_end.resolve_right (fun h => hne_nbrs (h0.trans h.symm))
      have heqA : ({x, Px[0]'(by omega), Px[1]'(by omega)} : Finset (Fin r)) = triAt (i + 1) hi :=
        htriAt_uniq (i + 1) hi _ hT_first (by
          rw [← h1_eq, h1, ← hhd0]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
      have heqB : ({x, Px[Px.length - 2]'(by omega), Px[Px.length - 1]'(by omega)} : Finset (Fin r)) = triAt i (by omega) :=
        htriAt_uniq i (by omega) _ hT_last (by
          rw [← h0_eq, h0, ← hlt0]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
      rw [heqA, heqB] at hconn_ends
      exact hsymm _ _ hconn_ends
  let T₀ := triAt 0 (by omega)
  have hall_bdry_conn : ∀ (i : ℕ) (hi : i < C'.length), Relation.ReflTransGen (DualAdj F') T₀ (triAt i hi) := by
    intro i
    induction i with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih => intro hm; exact (ih (by omega)).trans (hstep m hm)
  -- Now let M = {T ∈ F' | ¬ ReflTransGen (DualAdj F') T₀ T}; show M = ∅ via hker!
  let M : Finset (Finset (Fin r)) := F'.filter (fun T => ¬ Relation.ReflTransGen (DualAdj F') T₀ T)
  have hM_empty : M = ∅ := by
    refine hker M (Finset.filter_subset _ F') (fun e heF => ?_)
    by_cases heC' : e ∈ cycleEdges C'
    · rw [mem_cycleEdges_iff] at heC'
      rcases heC' with ⟨i, rfl⟩
      have hfilt : M.filter (fun T => edgeAt i.1 i.2 ⊆ T) = ∅ := by
        ext T; simp only [M, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hTF', hnotconn⟩ heT
        exact hnotconn ((htriAt_uniq i.1 i.2 T hTF' heT) ▸ hall_bdry_conn i.1 i.2)
      change Even (M.filter (fun T => edgeAt i.1 i.2 ⊆ T)).card
      rw [hfilt, Finset.card_empty]; exact ⟨0, rfl⟩
    · by_cases heF' : e ∈ triEdges F'
      · have hdeg2 := hdeg_int' e heF' heC'
        obtain ⟨A, B, hAB, hfiltF'⟩ := Finset.card_eq_two.mp hdeg2
        have hAm : A ∈ F'.filter (fun X => e ⊆ X) := by rw [hfiltF']; simp
        have hBm : B ∈ F'.filter (fun X => e ⊆ X) := by rw [hfiltF']; simp
        obtain ⟨hAF', heA⟩ := Finset.mem_filter.mp hAm
        obtain ⟨hBF', heB⟩ := Finset.mem_filter.mp hBm
        have hadj : DualAdj F' A B := by
          refine ⟨hAF', hBF', ?_⟩
          have hec : e.card = 2 := (Finset.mem_filter.mp heF').2.1
          have hge2 : 2 ≤ (A ∩ B).card := hec ▸ Finset.card_le_card (Finset.subset_inter heA heB)
          have hA3 : A.card = 3 := hF_card A (hsub hAF')
          have hB3 : B.card = 3 := hF_card B (hsub hBF')
          have hlt3 : (A ∩ B).card < 3 := by
            have hne_sub : A ∩ B ≠ A := fun heq =>
              hAB (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp heq) (by omega))
            exact hA3 ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne_sub⟩)
          omega
        have hAB_iff : A ∈ M ↔ B ∈ M := by
          simp only [M, Finset.mem_filter, hAF', hBF', true_and]
          exact ⟨fun h hB => h (hB.tail ⟨hBF', hAF', by rw [Finset.inter_comm]; exact hadj.2.2⟩),
            fun h hA => h (hA.tail hadj)⟩
        have hMfilt : M.filter (fun X => e ⊆ X) = (F'.filter (fun X => e ⊆ X)).filter (fun X => X ∈ M) := by
          ext X; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hXM, heX⟩ => ⟨⟨(Finset.mem_filter.mp hXM).1, heX⟩, hXM⟩, fun ⟨⟨_, heX⟩, hXM⟩ => ⟨hXM, heX⟩⟩
        rw [hMfilt, hfiltF']
        by_cases hAM : A ∈ M
        · have hBM : B ∈ M := hAB_iff.mp hAM
          rw [Finset.filter_insert, if_pos hAM, Finset.filter_singleton, if_pos hBM, Finset.card_pair hAB]
          exact ⟨1, rfl⟩
        · have hBM : B ∉ M := fun h => hAM (hAB_iff.mpr h)
          rw [Finset.filter_insert, if_neg hAM, Finset.filter_singleton, if_neg hBM, Finset.card_empty]
          exact ⟨0, rfl⟩
      · have hfilt : M.filter (fun T => e ⊆ T) = ∅ := by
          ext T; simp only [M, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hTF', _⟩ heT
          exact heF' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            (Finset.mem_filter.mp heF).2.1, T, hTF', heT⟩)
        rw [hfilt, Finset.card_empty]; exact ⟨0, rfl⟩
  intro A hAF' B hBF'
  have hAconn : Relation.ReflTransGen (DualAdj F') T₀ A := by
    by_contra hnot
    have : A ∈ M := Finset.mem_filter.mpr ⟨hAF', hnot⟩
    rw [hM_empty] at this; exact Finset.notMem_empty A this
  have hBconn : Relation.ReflTransGen (DualAdj F') T₀ B := by
    by_contra hnot
    have : B ∈ M := Finset.mem_filter.mpr ⟨hBF', hnot⟩
    rw [hM_empty] at this; exact Finset.notMem_empty B this
  exact (hsymm _ _ hAconn).trans hBconn

-- Pureness of non-endpoint vertex membership under chord split

lemma chord_other_vertex_pure {r : ℕ} {F F₁ : Finset (Finset (Fin r))}
    {C C₁ C₂ : List (Fin r)} {u w : Fin r}
    (hF₁_sub : F₁ ⊆ F)
    (hF_card : ∀ T ∈ F, T.card = 3)
    (hC_nd : C.Nodup) (hC_len : 3 ≤ C.length)
    (hCE_union : (cycleEdges C₁).erase {u, w} ∪ (cycleEdges C₂).erase {u, w} = cycleEdges C)
    (_hC1_sub_C : ∀ z, z ∈ C₁ → z ∈ C)
    (hdeg_int : ∀ e ∈ triEdges F, e ∉ cycleEdges C → triDeg F e = 2)
    (hF₁_bdry : ∀ e ∈ triEdges F, (e ∈ cycleEdges C₁ ↔ Odd (F₁.filter (fun T => e ⊆ T)).card))
    (hlink_int : ∀ v ∈ triVerts F, v ∉ C →
      ∃ L : List (Fin r), L.Nodup ∧ 3 ≤ L.length ∧ v ∉ L ∧
        ∀ a b : Fin r, a ≠ b → (({v, a, b} : Finset (Fin r)) ∈ F ↔ ({a, b} : Finset (Fin r)) ∈ cycleEdges L))
    (hlink_bdry : ∀ v ∈ C,
      ∃ P : List (Fin r), P.Nodup ∧ 2 ≤ P.length ∧ v ∉ P ∧
        ∀ (hne : P ≠ []),
          ({v, P.head hne} : Finset (Fin r)) ∈ cycleEdges C ∧
          ({v, P.getLast hne} : Finset (Fin r)) ∈ cycleEdges C ∧
          P.head hne ≠ P.getLast hne ∧
          ∀ a b : Fin r, a ≠ b → (({v, a, b} : Finset (Fin r)) ∈ F ↔ ({a, b} : Finset (Fin r)) ∈ pathEdges P)) :
    ∀ v ∈ triVerts F, v ≠ u → v ≠ w →
      ∀ T₁ ∈ F, ∀ T₂ ∈ F, v ∈ T₁ → v ∈ T₂ → (T₁ ∈ F₁ ↔ T₂ ∈ F₁) := by
  -- Helper: if e ∈ triEdges F \ cycleEdges C and e ∉ cycleEdges C₁, then its 2 triangles agree on F₁
  have hagree : ∀ e ∈ triEdges F, e ∉ cycleEdges C → e ∉ cycleEdges C₁ →
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B → e ⊆ A → e ⊆ B → (A ∈ F₁ ↔ B ∈ F₁) := by
    intro e heE heC heC1 A hAF B hBF hAB heA heB
    have hdeg2 := hdeg_int e heE heC
    obtain ⟨B', hB'F, hB'ne, heB', hpair⟩ := tri_deg_two_pair hdeg2 hAF heA
    have hB_eq : B = B' := (hpair B hBF heB).resolve_left hAB.symm
    have hfilt : F.filter (fun T => e ⊆ T) = {A, B} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hTF, heT⟩ => hB_eq ▸ hpair T hTF heT, fun h => by rcases h with rfl | rfl; exact ⟨hAF, heA⟩; exact ⟨hBF, heB⟩⟩
    have hnot_odd : ¬ Odd (F₁.filter (fun T => e ⊆ T)).card := fun h => heC1 ((hF₁_bdry e heE).mpr h)
    have hsub : F₁.filter (fun T => e ⊆ T) = (F.filter (fun T => e ⊆ T)).filter (fun T => T ∈ F₁) := by
      ext T; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hF₁_sub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    rw [hsub, hfilt] at hnot_odd
    by_cases hA : A ∈ F₁ <;> by_cases hB : B ∈ F₁
    · exact ⟨fun _ => hB, fun _ => hA⟩
    · exfalso; apply hnot_odd
      have hc : (({A, B} : Finset (Finset (Fin r))).filter (fun T => T ∈ F₁)).card = 1 := by
        simp [Finset.filter_insert, Finset.filter_singleton, hA, hB]
      rw [hc]; exact ⟨0, rfl⟩
    · exfalso; apply hnot_odd
      have hc : (({A, B} : Finset (Finset (Fin r))).filter (fun T => T ∈ F₁)).card = 1 := by
        simp [Finset.filter_insert, Finset.filter_singleton, hA, hB]
      rw [hc]; exact ⟨0, rfl⟩
    · exact ⟨fun h => absurd h hA, fun h => absurd h hB⟩
  intro v hvV hvu hvw T₁ hT₁ T₂ hT₂ hv1 hv2
  by_cases hvC : v ∈ C
  · obtain ⟨P, hP_nd, hP_len, hvnP, hP_spec⟩ := hlink_bdry v hvC
    have hP_ne : P ≠ [] := by intro h; rw [h] at hP_len; simp at hP_len
    obtain ⟨hP_hd, hP_lt, hP_hl, hP_iff⟩ := hP_spec hP_ne
    have hstep : ∀ (k : ℕ) (hk : k + 2 < P.length),
        ({v, P[k]'(by omega), P[k + 1]'(by omega)} : Finset (Fin r)) ∈ F₁ ↔
        ({v, P[k + 1]'(by omega), P[k + 2]'hk} : Finset (Fin r)) ∈ F₁ := by
      intro k hk
      have h01 : P[k]'(by omega) ≠ P[k + 1]'(by omega) := fun h => by
        have := nodup_getElem_inj hP_nd (by omega) (by omega) h; omega
      have h12 : P[k + 1]'(by omega) ≠ P[k + 2]'hk := fun h => by
        have := nodup_getElem_inj hP_nd (by omega) hk h; omega
      have h02 : P[k]'(by omega) ≠ P[k + 2]'hk := fun h => by
        have := nodup_getElem_inj hP_nd (by omega) hk h; omega
      have hv0 : v ≠ P[k]'(by omega) := fun h => hvnP (h ▸ List.getElem_mem _)
      have hv1' : v ≠ P[k + 1]'(by omega) := fun h => hvnP (h ▸ List.getElem_mem _)
      have hA : ({v, P[k]'(by omega), P[k + 1]'(by omega)} : Finset (Fin r)) ∈ F :=
        (hP_iff _ _ h01).mpr (mem_pathEdges_iff.mpr ⟨⟨k, by omega⟩, rfl⟩)
      have hB : ({v, P[k + 1]'(by omega), P[k + 2]'hk} : Finset (Fin r)) ∈ F :=
        (hP_iff _ _ h12).mpr (mem_pathEdges_iff.mpr ⟨⟨k + 1, by omega⟩, rfl⟩)
      have hAB : ({v, P[k]'(by omega), P[k + 1]'(by omega)} : Finset (Fin r)) ≠
          {v, P[k + 1]'(by omega), P[k + 2]'hk} := fun heq => by
        have : P[k]'(by omega) ∈ ({v, P[k + 1]'(by omega), P[k + 2]'hk} : Finset (Fin r)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h; exact hv0 h.symm; exact h01 h; exact h02 h
      let e := ({v, P[k + 1]'(by omega)} : Finset (Fin r))
      have heE : e ∈ triEdges F := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.card_pair hv1', _, hA,
          by intro z hz; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
      have heC : e ∉ cycleEdges C := fun hce => by
        rcases cycle_two_nbrs_unique hC_nd hC_len hP_hd hP_lt hP_hl hce with h | h
        · rw [List.head_eq_getElem hP_ne] at h
          have := nodup_getElem_inj hP_nd (by omega) (by omega) h; omega
        · rw [List.getLast_eq_getElem hP_ne] at h
          have := nodup_getElem_inj hP_nd (by omega) (by omega) h; omega
      have heC1 : e ∉ cycleEdges C₁ := fun hce1 => by
        have hne_uw : e ≠ {u, w} := fun h => by
          have : v ∈ ({u, w} : Finset (Fin r)) := by rw [← h]; simp [e]
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
        exact heC (hCE_union ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne_uw, hce1⟩))
      exact hagree e heE heC heC1 _ hA _ hB hAB
        (by intro z hz; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
        (by intro z hz; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
    have h0_all : ∀ T ∈ F, v ∈ T → (({v, P[0]'(by omega), P[1]'(by omega)} : Finset (Fin r)) ∈ F₁ ↔ T ∈ F₁) := by
      intro T hTF hvT
      have hcard_er : (T.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvT, hF_card T hTF]
      obtain ⟨a, b, hab, her⟩ := Finset.card_eq_two.mp hcard_er
      have hTeq : T = {v, a, b} := by rw [← Finset.insert_erase hvT, her]
      rw [hTeq] at hTF ⊢
      obtain ⟨i, hi⟩ := mem_pathEdges_iff.mp ((hP_iff a b hab).mp hTF)
      have hTeq2 : ({v, a, b} : Finset (Fin r)) = {v, P[i.1]'(by omega), P[i.1 + 1]'(by omega)} :=
        congr_arg (insert v) hi.symm
      rw [hTeq2]
      exact path_constant_membership hstep 0 i.1 (by omega) (by omega)
    exact (h0_all T₁ hT₁ hv1).symm.trans (h0_all T₂ hT₂ hv2)
  · obtain ⟨L, hL_nd, hL_len, hvnL, hL_iff⟩ := hlink_int v hvV hvC
    refine cycle_constant_membership hL_nd hL_len hvnL hL_iff (fun A B hAF hBF hAB x hxL hA hB => ?_)
      T₁ T₂ hT₁ hT₂ hv1 hv2 hF_card
    have hvx : v ≠ x := fun h => hvnL (h ▸ hxL)
    have heE : ({v, x} : Finset (Fin r)) ∈ triEdges F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.card_pair hvx, A, hAF, hA⟩
    have heC : ({v, x} : Finset (Fin r)) ∉ cycleEdges C := fun h =>
      hvC ((cycleEdges_card_two hC_nd (by omega) h).2 v (by simp))
    have heC1 : ({v, x} : Finset (Fin r)) ∉ cycleEdges C₁ := fun h => by
      have hne_uw : ({v, x} : Finset (Fin r)) ≠ {u, w} := fun heq => by
        have : v ∈ ({u, w} : Finset (Fin r)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
      exact heC (hCE_union ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne_uw, h⟩))
    exact hagree {v, x} heE heC heC1 A hAF B hBF hAB hA hB

-- Step 5b: Chord Splitting Step on a Disk

lemma isDisk_chord_step {r : ℕ} {F : Finset (Finset (Fin r))} {C : List (Fin r)}
    (hd : IsDisk F C)
    (hchord : ∃ e ∈ triEdges F, e ∉ cycleEdges C ∧ ∀ x ∈ e, x ∈ C) :
    ∃ (F₁ F₂ : Finset (Finset (Fin r))) (C₁ C₂ : List (Fin r)),
      IsDisk F₁ C₁ ∧ IsDisk F₂ C₂ ∧ F₁.card < F.card ∧ F₂.card < F.card ∧
      (Constructible 3 (triComplex F₁) → Constructible 3 (triComplex F₂) → Constructible 3 (triComplex F)) := by
  obtain ⟨e0, he0E, he0_not_C, he0_in_C⟩ := hchord
  obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he0E).2.1
  have huC : u ∈ C := he0_in_C u (by simp)
  have hwC : w ∈ C := he0_in_C w (by simp)
  -- Rotate C so u is at index 0
  obtain ⟨rest, hL_nd, hL_len, hL_mem, hL_ce⟩ := cycle_rotate_to_head hd.hC_nodup huC
  let L := u :: rest
  have hL_len3 : 3 ≤ L.length := by rw [show L.length = C.length from hL_len]; exact hd.hC_len
  have hwL : w ∈ L := (hL_mem w).mpr hwC
  obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hwL
  have hsp := cycle_split_chord hL_nd hL_len3 hj (by rw [hjw, hL_ce]; exact he0_not_C) (by rw [hjw]; exact huw)
  let C₁ : List (Fin r) := L.take (j + 1)
  let C₂ : List (Fin r) := u :: L.drop j
  have hC1_nd : C₁.Nodup := hsp.2.2.1
  have hC1_len : 3 ≤ C₁.length := hsp.2.2.2.1
  have hC2_nd : C₂.Nodup := hsp.2.2.2.2.1
  have hC2_len : 3 ≤ C₂.length := hsp.2.2.2.2.2.1
  have huw_C1 : ({u, w} : Finset (Fin r)) ∈ cycleEdges C₁ := by
    rw [← hjw]; exact hsp.2.2.2.2.2.2.1
  have huw_C2 : ({u, w} : Finset (Fin r)) ∈ cycleEdges C₂ := by
    rw [← hjw]; exact hsp.2.2.2.2.2.2.2.1
  have hCE_union : (cycleEdges C₁).erase {u, w} ∪ (cycleEdges C₂).erase {u, w} = cycleEdges C := by
    rw [← hL_ce, ← hjw]; exact hsp.2.2.2.2.2.2.2.2.1
  have hCE_disj : Disjoint ((cycleEdges C₁).erase {u, w}) ((cycleEdges C₂).erase {u, w}) := by
    rw [← hjw]; exact hsp.2.2.2.2.2.2.2.2.2.1
  have hC1_sub_C : ∀ z, z ∈ C₁ → z ∈ C := fun z hz => (hL_mem z).mp (hsp.2.2.2.2.2.2.2.2.2.2.1 z hz)
  have hC2_sub_C : ∀ z, z ∈ C₂ → z ∈ C := fun z hz => (hL_mem z).mp (hsp.2.2.2.2.2.2.2.2.2.2.2.1 z hz)
  have hC_cov : ∀ z ∈ C, z ∈ C₁ ∨ z ∈ C₂ := fun z hz => hsp.2.2.2.2.2.2.2.2.2.2.2.2.1 z ((hL_mem z).mpr hz)
  have hC12_inter : ∀ z, z ∈ C₁ → z ∈ C₂ → z = u ∨ z = w := fun z h1 h2 => by
    rw [← hjw]; exact hsp.2.2.2.2.2.2.2.2.2.2.2.2.2 z h1 h2
  -- Apply F2 H1 = 0 to Z = cycleEdges C₁
  have hC1_sub_E : cycleEdges C₁ ⊆ triEdges F := by
    intro e he
    by_cases hew : e = {u, w}
    · rw [hew]; exact he0E
    · exact hd.hC_sub (hCE_union ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hew, he⟩))
  have hC2_sub_E : cycleEdges C₂ ⊆ triEdges F := by
    intro e he
    by_cases hew : e = {u, w}
    · rw [hew]; exact he0E
    · exact hd.hC_sub (hCE_union ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hew, he⟩))
  have hF_deg : ∀ e ∈ triEdges F, triDeg F e = 1 ∨ triDeg F e = 2 := fun e he =>
    if hce : e ∈ cycleEdges C then Or.inl (hd.hdeg_bdry e hce) else Or.inr (hd.hdeg_int e he hce)
  have hF_bdry_ex : ∃ e ∈ triEdges F, triDeg F e = 1 := by
    have h0 : ({L[0]'(by omega), L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin r)) ∈ cycleEdges C :=
      hL_ce ▸ mem_cycleEdges_iff.mpr ⟨⟨0, by omega⟩, rfl⟩
    exact ⟨_, hd.hC_sub h0, hd.hdeg_bdry _ h0⟩
  have hf2 := f2_chain_complex_bounds hd.hF_ne hd.hF_card hF_deg hF_bdry_ex hd.hconn
  have hker := hf2.2.1
  obtain ⟨F₁, hF₁_sub, hF₁_bdry⟩ := hf2.2.2 hd.hchi (cycleEdges C₁) hC1_sub_E
    (fun v _ => cycleEdges_deg_even hC1_nd hC1_len v)
  let F₂ : Finset (Finset (Fin r)) := F \ F₁
  have hF₂_sub : F₂ ⊆ F := Finset.sdiff_subset
  have hF12_disj : Disjoint F₁ F₂ := Finset.disjoint_sdiff
  have hF12_union : F₁ ∪ F₂ = F := Finset.union_sdiff_of_subset hF₁_sub
  -- Exact degree sum: triDeg F₁ e + triDeg F₂ e = triDeg F e
  have hdeg_add : ∀ e : Finset (Fin r), triDeg F₁ e + triDeg F₂ e = triDeg F e := by
    intro e
    dsimp only [triDeg]
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hF12_disj), ← Finset.filter_union, hF12_union]
  -- Symmetry: hF₂_bdry
  have hF₂_bdry : ∀ e ∈ triEdges F, (e ∈ cycleEdges C₂ ↔ Odd (F₂.filter (fun T => e ⊆ T)).card) := by
    intro e heE
    have hsum := hdeg_add e
    have hodd1 := hF₁_bdry e heE
    by_cases hew : e = {u, w}
    · subst hew
      have hdeg2 : triDeg F {u, w} = 2 := hd.hdeg_int _ he0E he0_not_C
      have h1odd : Odd (triDeg F₁ {u, w}) := hodd1.mp huw_C1
      have h1eq : triDeg F₁ {u, w} = 1 := by obtain ⟨m, hm⟩ := h1odd; omega
      have h2eq : triDeg F₂ {u, w} = 1 := by omega
      exact ⟨fun _ => by change Odd (triDeg F₂ {u, w}); rw [h2eq]; exact ⟨0, rfl⟩, fun _ => huw_C2⟩
    · by_cases heC : e ∈ cycleEdges C
      · have hdeg1 : triDeg F e = 1 := hd.hdeg_bdry e heC
        rw [← hCE_union, Finset.mem_union] at heC
        rcases heC with he1 | he2
        · have hnot2 : e ∉ cycleEdges C₂ := fun h =>
            Finset.disjoint_left.mp hCE_disj he1 (Finset.mem_erase.mpr ⟨hew, h⟩)
          have h1odd : Odd (triDeg F₁ e) := hodd1.mp (Finset.mem_erase.mp he1).2
          have h1eq : triDeg F₁ e = 1 := by obtain ⟨m, hm⟩ := h1odd; omega
          have h2eq : triDeg F₂ e = 0 := by omega
          exact ⟨fun h => absurd h hnot2, fun h => by change Odd (triDeg F₂ e) at h; rw [h2eq] at h; obtain ⟨m, hm⟩ := h; omega⟩
        · have hnot1 : e ∉ cycleEdges C₁ := fun h =>
            Finset.disjoint_left.mp hCE_disj (Finset.mem_erase.mpr ⟨hew, h⟩) he2
          have h1not : ¬ Odd (triDeg F₁ e) := fun h => hnot1 (hodd1.mpr h)
          have h1eq : triDeg F₁ e = 0 := by
            rcases Nat.even_or_odd (triDeg F₁ e) with ⟨m, hm⟩ | ho; omega; exact absurd ho h1not
          have h2eq : triDeg F₂ e = 1 := by omega
          exact ⟨fun _ => by change Odd (triDeg F₂ e); rw [h2eq]; exact ⟨0, rfl⟩,
            fun _ => (Finset.mem_erase.mp he2).2⟩
      · have hdeg2 : triDeg F e = 2 := hd.hdeg_int e heE heC
        have hnot1 : e ∉ cycleEdges C₁ := fun h => heC (hCE_union ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hew, h⟩))
        have hnot2 : e ∉ cycleEdges C₂ := fun h => heC (hCE_union ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hew, h⟩))
        have h1not : ¬ Odd (triDeg F₁ e) := fun h => hnot1 (hodd1.mpr h)
        have h2not : ¬ Odd (triDeg F₂ e) := by
          intro h2odd
          rcases Nat.even_or_odd (triDeg F₁ e) with ⟨m, hm⟩ | h1odd
          · obtain ⟨k, hk⟩ := h2odd; omega
          · exact h1not h1odd
        exact ⟨fun h => absurd h hnot2, fun h => absurd h h2not⟩
  -- Degree characterization in F₁ and F₂
  have hdeg1_bdry : ∀ e ∈ cycleEdges C₁, triDeg F₁ e = 1 := by
    intro e he
    have hsum := hdeg_add e
    have hodd : Odd (triDeg F₁ e) := (hF₁_bdry e (hC1_sub_E he)).mp he
    have hle2 : triDeg F e ≤ 2 := by rcases hF_deg e (hC1_sub_E he) with h | h <;> omega
    obtain ⟨m, hm⟩ := hodd; omega
  have hdeg2_bdry : ∀ e ∈ cycleEdges C₂, triDeg F₂ e = 1 := by
    intro e he
    have hsum := hdeg_add e
    have hodd : Odd (triDeg F₂ e) := (hF₂_bdry e (hC2_sub_E he)).mp he
    have hle2 : triDeg F e ≤ 2 := by rcases hF_deg e (hC2_sub_E he) with h | h <;> omega
    obtain ⟨m, hm⟩ := hodd; omega
  have hE_mono1 : triEdges F₁ ⊆ triEdges F := fun e he => by
    obtain ⟨hec, T, hT, hs⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hec, T, hF₁_sub hT, hs⟩
  have hE_mono2 : triEdges F₂ ⊆ triEdges F := fun e he => by
    obtain ⟨hec, T, hT, hs⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hec, T, hF₂_sub hT, hs⟩
  have hdeg1_int : ∀ e ∈ triEdges F₁, e ∉ cycleEdges C₁ → triDeg F₁ e = 2 := by
    intro e he1 heC1
    have hpos : 1 ≤ triDeg F₁ e := by
      obtain ⟨_, T, hT, hs⟩ := (Finset.mem_filter.mp he1).2
      exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hs⟩⟩
    have hsum := hdeg_add e
    have hle2 : triDeg F e ≤ 2 := by rcases hF_deg e (hE_mono1 he1) with h | h <;> omega
    have hnot_odd : ¬ Odd (triDeg F₁ e) := fun h => heC1 ((hF₁_bdry e (hE_mono1 he1)).mpr h)
    rcases Nat.even_or_odd (triDeg F₁ e) with ⟨m, hm⟩ | ho; omega; exact absurd ho hnot_odd
  have hdeg2_int : ∀ e ∈ triEdges F₂, e ∉ cycleEdges C₂ → triDeg F₂ e = 2 := by
    intro e he2 heC2
    have hpos : 1 ≤ triDeg F₂ e := by
      obtain ⟨_, T, hT, hs⟩ := (Finset.mem_filter.mp he2).2
      exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hs⟩⟩
    have hsum := hdeg_add e
    have hle2 : triDeg F e ≤ 2 := by rcases hF_deg e (hE_mono2 he2) with h | h <;> omega
    have hnot_odd : ¬ Odd (triDeg F₂ e) := fun h => heC2 ((hF₂_bdry e (hE_mono2 he2)).mpr h)
    rcases Nat.even_or_odd (triDeg F₂ e) with ⟨m, hm⟩ | ho; omega; exact absurd ho hnot_odd
  have hC1_sub_E1 : cycleEdges C₁ ⊆ triEdges F₁ := fun e he => by
    obtain ⟨T, hTm⟩ := Finset.card_pos.mp (show 0 < (F₁.filter (fun T => e ⊆ T)).card by
      change 0 < triDeg F₁ e; rw [hdeg1_bdry e he]; omega)
    obtain ⟨hT1, heT⟩ := Finset.mem_filter.mp hTm
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (cycleEdges_card_two hC1_nd (by omega) he).1, T, hT1, heT⟩
  have hC2_sub_E2 : cycleEdges C₂ ⊆ triEdges F₂ := fun e he => by
    obtain ⟨T, hTm⟩ := Finset.card_pos.mp (show 0 < (F₂.filter (fun T => e ⊆ T)).card by
      change 0 < triDeg F₂ e; rw [hdeg2_bdry e he]; omega)
    obtain ⟨hT2, heT⟩ := Finset.mem_filter.mp hTm
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (cycleEdges_card_two hC2_nd (by omega) he).1, T, hT2, heT⟩
  have hF1_ne : F₁.Nonempty := by
    obtain ⟨_, T, hT, _⟩ := (Finset.mem_filter.mp (hC1_sub_E1 huw_C1)).2; exact ⟨T, hT⟩
  have hF2_ne : F₂.Nonempty := by
    obtain ⟨_, T, hT, _⟩ := (Finset.mem_filter.mp (hC2_sub_E2 huw_C2)).2; exact ⟨T, hT⟩
  have hF_card_sum : F₁.card + F₂.card = F.card := by
    rw [← Finset.card_union_of_disjoint hF12_disj, hF12_union]
  have hF1_lt : F₁.card < F.card := by have := Finset.card_pos.mpr hF2_ne; omega
  have hF2_lt : F₂.card < F.card := by have := Finset.card_pos.mpr hF1_ne; omega
  -- Edges union & intersection
  have hE12_union : triEdges F₁ ∪ triEdges F₂ = triEdges F := by
    ext e; simp only [triEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    constructor
    · rintro (⟨hc, T, hT, hs⟩ | ⟨hc, T, hT, hs⟩)
      · exact ⟨hc, T, hF₁_sub hT, hs⟩
      · exact ⟨hc, T, hF₂_sub hT, hs⟩
    · rintro ⟨hc, T, hT, hs⟩
      by_cases h1 : T ∈ F₁
      · exact Or.inl ⟨hc, T, h1, hs⟩
      · exact Or.inr ⟨hc, T, Finset.mem_sdiff.mpr ⟨hT, h1⟩, hs⟩
  have hE12_inter : triEdges F₁ ∩ triEdges F₂ = {{u, w}} := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨he1, he2⟩
      have hpos1 : 1 ≤ triDeg F₁ e := by
        obtain ⟨_, T, hT, hs⟩ := (Finset.mem_filter.mp he1).2
        exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hs⟩⟩
      have hpos2 : 1 ≤ triDeg F₂ e := by
        obtain ⟨_, T, hT, hs⟩ := (Finset.mem_filter.mp he2).2
        exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hs⟩⟩
      have hsum := hdeg_add e
      have hle2 : triDeg F e ≤ 2 := by rcases hF_deg e (hE_mono1 he1) with h | h <;> omega
      have h1 : triDeg F₁ e = 1 := by omega
      have h2 : triDeg F₂ e = 1 := by omega
      have heC1 : e ∈ cycleEdges C₁ :=
        (hF₁_bdry e (hE_mono1 he1)).mpr (by change Odd (triDeg F₁ e); rw [h1]; exact ⟨0, rfl⟩)
      have heC2 : e ∈ cycleEdges C₂ :=
        (hF₂_bdry e (hE_mono2 he2)).mpr (by change Odd (triDeg F₂ e); rw [h2]; exact ⟨0, rfl⟩)
      by_contra hne
      exact Finset.disjoint_left.mp hCE_disj (Finset.mem_erase.mpr ⟨hne, heC1⟩) (Finset.mem_erase.mpr ⟨hne, heC2⟩)
    · rintro rfl; exact ⟨hC1_sub_E1 huw_C1, hC2_sub_E2 huw_C2⟩
  -- Vertices union & intersection (using chord_other_vertex_pure!)
  have hpure := chord_other_vertex_pure hF₁_sub hd.hF_card hd.hC_nodup hd.hC_len hCE_union
    hC1_sub_C hd.hdeg_int hF₁_bdry hd.hlink_int hd.hlink_bdry
  have hV12_union : triVerts F₁ ∪ triVerts F₂ = triVerts F := by
    ext v; simp only [triVerts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨T, hT, hv⟩ | ⟨T, hT, hv⟩); exact ⟨T, hF₁_sub hT, hv⟩; exact ⟨T, hF₂_sub hT, hv⟩
    · rintro ⟨T, hT, hv⟩
      by_cases h1 : T ∈ F₁; exact Or.inl ⟨T, h1, hv⟩; exact Or.inr ⟨T, Finset.mem_sdiff.mpr ⟨hT, h1⟩, hv⟩
  have hV12_inter : triVerts F₁ ∩ triVerts F₂ = {u, w} := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv1, hv2⟩
      by_contra hne; push Not at hne
      obtain ⟨T₁, hT₁, hvT₁⟩ := (Finset.mem_filter.mp hv1).2
      obtain ⟨T₂, hT₂, hvT₂⟩ := (Finset.mem_filter.mp hv2).2
      have hvV : v ∈ triVerts F := Finset.mem_filter.mpr ⟨Finset.mem_univ v, T₁, hF₁_sub hT₁, hvT₁⟩
      have hiff := hpure v hvV hne.1 hne.2 T₁ (hF₁_sub hT₁) T₂ (hF₂_sub hT₂) hvT₁ hvT₂
      exact (Finset.mem_sdiff.mp hT₂).2 (hiff.mp hT₁)
    · rintro (rfl | rfl)
      · obtain ⟨_, T₁, hT₁, hs1⟩ := (Finset.mem_filter.mp (hC1_sub_E1 huw_C1)).2
        obtain ⟨_, T₂, hT₂, hs2⟩ := (Finset.mem_filter.mp (hC2_sub_E2 huw_C2)).2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, T₁, hT₁, hs1 (by simp)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, T₂, hT₂, hs2 (by simp)⟩⟩
      · obtain ⟨_, T₁, hT₁, hs1⟩ := (Finset.mem_filter.mp (hC1_sub_E1 huw_C1)).2
        obtain ⟨_, T₂, hT₂, hs2⟩ := (Finset.mem_filter.mp (hC2_sub_E2 huw_C2)).2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, T₁, hT₁, hs1 (by simp)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, T₂, hT₂, hs2 (by simp)⟩⟩
  -- Endpoint links at u and w via chord_split_endpoint_link!
  obtain ⟨Pu, hPu_nd, hPu_len, hunPu, hPu_spec⟩ := hd.hlink_bdry u huC
  obtain ⟨hlink_u1, hlink_u2⟩ := chord_split_endpoint_link hF₁_sub hd.hF_card
    hd.hC_nodup hd.hC_len hC1_nd hC1_len hC2_nd hC2_len huw he0E he0_not_C huw_C1 huw_C2
    hCE_union hCE_disj hd.hdeg_bdry hd.hdeg_int hF₁_bdry hPu_nd hPu_len hunPu hPu_spec
  obtain ⟨Pw, hPw_nd, hPw_len, hwnPw, hPw_spec⟩ := hd.hlink_bdry w hwC
  have hwu_C1 : ({w, u} : Finset (Fin r)) ∈ cycleEdges C₁ := by rwa [Finset.pair_comm]
  have hwu_C2 : ({w, u} : Finset (Fin r)) ∈ cycleEdges C₂ := by rwa [Finset.pair_comm]
  have hwu_E : ({w, u} : Finset (Fin r)) ∈ triEdges F := by rwa [Finset.pair_comm]
  have hwu_not_C : ({w, u} : Finset (Fin r)) ∉ cycleEdges C := by rwa [Finset.pair_comm]
  have hCE_union_wu : (cycleEdges C₁).erase {w, u} ∪ (cycleEdges C₂).erase {w, u} = cycleEdges C := by
    rwa [Finset.pair_comm]
  have hCE_disj_wu : Disjoint ((cycleEdges C₁).erase {w, u}) ((cycleEdges C₂).erase {w, u}) := by
    rwa [Finset.pair_comm]
  obtain ⟨hlink_w1, hlink_w2⟩ := chord_split_endpoint_link hF₁_sub hd.hF_card
    hd.hC_nodup hd.hC_len hC1_nd hC1_len hC2_nd hC2_len huw.symm hwu_E hwu_not_C hwu_C1 hwu_C2
    hCE_union_wu hCE_disj_wu hd.hdeg_bdry hd.hdeg_int hF₁_bdry hPw_nd hPw_len hwnPw hPw_spec
  -- Boundary links on C₁ and C₂
  have hlink_bdry1 : ∀ v ∈ C₁,
      ∃ P : List (Fin r), P.Nodup ∧ 2 ≤ P.length ∧ v ∉ P ∧
        ∀ (hne : P ≠ []),
          ({v, P.head hne} : Finset (Fin r)) ∈ cycleEdges C₁ ∧
          ({v, P.getLast hne} : Finset (Fin r)) ∈ cycleEdges C₁ ∧
          P.head hne ≠ P.getLast hne ∧
          ∀ a b : Fin r, a ≠ b → (({v, a, b} : Finset (Fin r)) ∈ F₁ ↔ ({a, b} : Finset (Fin r)) ∈ pathEdges P) := by
    intro v hvC1
    by_cases hvu : v = u
    · subst hvu; exact hlink_u1
    · by_cases hvw : v = w
      · subst hvw; exact hlink_w1
      · -- v ∈ C₁ \ {u, w}: ALL triangles at v are in F₁!
        have hvC : v ∈ C := hC1_sub_C v hvC1
        have hv_not_C2 : v ∉ C₂ := fun h2 => by rcases hC12_inter v hvC1 h2 with rfl | rfl <;> contradiction
        -- Pick an edge of cycleEdges C₁ incident to v -> it's in triEdges F₁, so v ∈ triVerts F₁
        have hvV1 : v ∈ triVerts F₁ := by
          obtain ⟨idx, hidx, hidxv⟩ := List.getElem_of_mem hvC1
          have heC1 : ({C₁[idx]'hidx, C₁[(idx + 1) % C₁.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin r)) ∈ cycleEdges C₁ :=
            mem_cycleEdges_iff.mpr ⟨⟨idx, hidx⟩, rfl⟩
          obtain ⟨_, T, hT1, heT⟩ := (Finset.mem_filter.mp (hC1_sub_E1 heC1)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, T, hT1, heT (by rw [← hidxv]; simp)⟩
        obtain ⟨T0, hT0_F1, hvT0⟩ := (Finset.mem_filter.mp hvV1).2
        have hvV : v ∈ triVerts F := Finset.mem_filter.mpr ⟨Finset.mem_univ v, T0, hF₁_sub hT0_F1, hvT0⟩
        have hall_F1 : ∀ T ∈ F, v ∈ T → T ∈ F₁ := fun T hTF hvT =>
          (hpure v hvV hvu hvw T0 (hF₁_sub hT0_F1) T hTF hvT0 hvT).mp hT0_F1
        obtain ⟨P, hP_nd, hP_len, hvnP, hP_spec⟩ := hd.hlink_bdry v hvC
        refine ⟨P, hP_nd, hP_len, hvnP, fun hne => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hP_spec hne
        have hmemC1 : ∀ x : Fin r, ({v, x} : Finset (Fin r)) ∈ cycleEdges C → ({v, x} : Finset (Fin r)) ∈ cycleEdges C₁ := by
          intro x hce
          rw [← hCE_union, Finset.mem_union] at hce
          rcases hce with h1' | h2'
          · exact (Finset.mem_erase.mp h1').2
          · exfalso
            exact hv_not_C2 ((cycleEdges_card_two hC2_nd (by omega) (Finset.mem_erase.mp h2').2).2 v (by simp))
        refine ⟨hmemC1 _ h1, hmemC1 _ h2, h3, fun a b hab => ?_⟩
        rw [← h4 a b hab]
        exact ⟨fun h => hF₁_sub h, fun h => hall_F1 _ h (by simp)⟩
  have hlink_bdry2 : ∀ v ∈ C₂,
      ∃ P : List (Fin r), P.Nodup ∧ 2 ≤ P.length ∧ v ∉ P ∧
        ∀ (hne : P ≠ []),
          ({v, P.head hne} : Finset (Fin r)) ∈ cycleEdges C₂ ∧
          ({v, P.getLast hne} : Finset (Fin r)) ∈ cycleEdges C₂ ∧
          P.head hne ≠ P.getLast hne ∧
          ∀ a b : Fin r, a ≠ b → (({v, a, b} : Finset (Fin r)) ∈ F₂ ↔ ({a, b} : Finset (Fin r)) ∈ pathEdges P) := by
    intro v hvC2
    by_cases hvu : v = u
    · subst hvu; exact hlink_u2
    · by_cases hvw : v = w
      · subst hvw; exact hlink_w2
      · have hvC : v ∈ C := hC2_sub_C v hvC2
        have hv_not_C1 : v ∉ C₁ := fun h1 => by rcases hC12_inter v h1 hvC2 with rfl | rfl <;> contradiction
        have hvV2 : v ∈ triVerts F₂ := by
          obtain ⟨idx, hidx, hidxv⟩ := List.getElem_of_mem hvC2
          have heC2 : ({C₂[idx]'hidx, C₂[(idx + 1) % C₂.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin r)) ∈ cycleEdges C₂ :=
            mem_cycleEdges_iff.mpr ⟨⟨idx, hidx⟩, rfl⟩
          obtain ⟨_, T, hT2, heT⟩ := (Finset.mem_filter.mp (hC2_sub_E2 heC2)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, T, hT2, heT (by rw [← hidxv]; simp)⟩
        obtain ⟨T0, hT0_F2, hvT0⟩ := (Finset.mem_filter.mp hvV2).2
        have hvV : v ∈ triVerts F := Finset.mem_filter.mpr ⟨Finset.mem_univ v, T0, hF₂_sub hT0_F2, hvT0⟩
        have hall_F2 : ∀ T ∈ F, v ∈ T → T ∈ F₂ := fun T hTF hvT =>
          Finset.mem_sdiff.mpr ⟨hTF, fun hT1 =>
            (Finset.mem_sdiff.mp hT0_F2).2 ((hpure v hvV hvu hvw T0 (hF₂_sub hT0_F2) T hTF hvT0 hvT).mpr hT1)⟩
        obtain ⟨P, hP_nd, hP_len, hvnP, hP_spec⟩ := hd.hlink_bdry v hvC
        refine ⟨P, hP_nd, hP_len, hvnP, fun hne => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hP_spec hne
        have hmemC2 : ∀ x : Fin r, ({v, x} : Finset (Fin r)) ∈ cycleEdges C → ({v, x} : Finset (Fin r)) ∈ cycleEdges C₂ := by
          intro x hce
          rw [← hCE_union, Finset.mem_union] at hce
          rcases hce with h1' | h2'
          · exfalso
            exact hv_not_C1 ((cycleEdges_card_two hC1_nd (by omega) (Finset.mem_erase.mp h1').2).2 v (by simp))
          · exact (Finset.mem_erase.mp h2').2
        refine ⟨hmemC2 _ h1, hmemC2 _ h2, h3, fun a b hab => ?_⟩
        rw [← h4 a b hab]
        exact ⟨fun h => hF₂_sub h, fun h => hall_F2 _ h (by simp)⟩
  -- Interior links in F₁ and F₂
  have hlink_int1 : ∀ v ∈ triVerts F₁, v ∉ C₁ →
      ∃ L : List (Fin r), L.Nodup ∧ 3 ≤ L.length ∧ v ∉ L ∧
        ∀ a b : Fin r, a ≠ b → (({v, a, b} : Finset (Fin r)) ∈ F₁ ↔ ({a, b} : Finset (Fin r)) ∈ cycleEdges L) := by
    intro v hvV1 hv_not_C1
    have hvu : v ≠ u := fun h => hv_not_C1 (h ▸ (cycleEdges_card_two hC1_nd (by omega) huw_C1).2 u (by simp))
    have hvw : v ≠ w := fun h => hv_not_C1 (h ▸ (cycleEdges_card_two hC1_nd (by omega) huw_C1).2 w (by simp))
    have hv_not_C : v ∉ C := by
      intro hvC
      have hvC2 : v ∈ C₂ := (hC_cov v hvC).resolve_left hv_not_C1
      -- v ∈ C₂ \ {u, w} -> v ∈ triVerts F₂ -> contradiction with triVerts F₁ ∩ triVerts F₂ = {u, w}!
      have hvV2 : v ∈ triVerts F₂ := by
        obtain ⟨idx, hidx, hidxv⟩ := List.getElem_of_mem hvC2
        have heC2 : ({C₂[idx]'hidx, C₂[(idx + 1) % C₂.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin r)) ∈ cycleEdges C₂ :=
          mem_cycleEdges_iff.mpr ⟨⟨idx, hidx⟩, rfl⟩
        obtain ⟨_, T, hT2, heT⟩ := (Finset.mem_filter.mp (hC2_sub_E2 heC2)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, T, hT2, heT (by rw [← hidxv]; simp)⟩
      have hv_in : v ∈ ({u, w} : Finset (Fin r)) := hV12_inter ▸ Finset.mem_inter.mpr ⟨hvV1, hvV2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
      rcases hv_in with rfl | rfl <;> contradiction
    obtain ⟨T0, hT0_F1, hvT0⟩ := (Finset.mem_filter.mp hvV1).2
    have hvV : v ∈ triVerts F := Finset.mem_filter.mpr ⟨Finset.mem_univ v, T0, hF₁_sub hT0_F1, hvT0⟩
    obtain ⟨Lv, hLv_nd, hLv_len, hvnLv, hLv_iff⟩ := hd.hlink_int v hvV hv_not_C
    refine ⟨Lv, hLv_nd, hLv_len, hvnLv, fun a b hab => ?_⟩
    rw [← hLv_iff a b hab]
    exact ⟨fun h => hF₁_sub h, fun h => (hpure v hvV hvu hvw T0 (hF₁_sub hT0_F1) _ h hvT0 (by simp)).mp hT0_F1⟩
  have hlink_int2 : ∀ v ∈ triVerts F₂, v ∉ C₂ →
      ∃ L : List (Fin r), L.Nodup ∧ 3 ≤ L.length ∧ v ∉ L ∧
        ∀ a b : Fin r, a ≠ b → (({v, a, b} : Finset (Fin r)) ∈ F₂ ↔ ({a, b} : Finset (Fin r)) ∈ cycleEdges L) := by
    intro v hvV2 hv_not_C2
    have hvu : v ≠ u := fun h => hv_not_C2 (h ▸ (cycleEdges_card_two hC2_nd (by omega) huw_C2).2 u (by simp))
    have hvw : v ≠ w := fun h => hv_not_C2 (h ▸ (cycleEdges_card_two hC2_nd (by omega) huw_C2).2 w (by simp))
    have hv_not_C : v ∉ C := by
      intro hvC
      have hvC1 : v ∈ C₁ := (hC_cov v hvC).resolve_right hv_not_C2
      have hvV1 : v ∈ triVerts F₁ := by
        obtain ⟨idx, hidx, hidxv⟩ := List.getElem_of_mem hvC1
        have heC1 : ({C₁[idx]'hidx, C₁[(idx + 1) % C₁.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin r)) ∈ cycleEdges C₁ :=
          mem_cycleEdges_iff.mpr ⟨⟨idx, hidx⟩, rfl⟩
        obtain ⟨_, T, hT1, heT⟩ := (Finset.mem_filter.mp (hC1_sub_E1 heC1)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, T, hT1, heT (by rw [← hidxv]; simp)⟩
      have hv_in : v ∈ ({u, w} : Finset (Fin r)) := hV12_inter ▸ Finset.mem_inter.mpr ⟨hvV1, hvV2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
      rcases hv_in with rfl | rfl <;> contradiction
    obtain ⟨T0, hT0_F2, hvT0⟩ := (Finset.mem_filter.mp hvV2).2
    have hvV : v ∈ triVerts F := Finset.mem_filter.mpr ⟨Finset.mem_univ v, T0, hF₂_sub hT0_F2, hvT0⟩
    obtain ⟨Lv, hLv_nd, hLv_len, hvnLv, hLv_iff⟩ := hd.hlink_int v hvV hv_not_C
    refine ⟨Lv, hLv_nd, hLv_len, hvnLv, fun a b hab => ?_⟩
    rw [← hLv_iff a b hab]
    exact ⟨fun h => hF₂_sub h, fun h => Finset.mem_sdiff.mpr ⟨h, fun h1 =>
      (Finset.mem_sdiff.mp hT0_F2).2 ((hpure v hvV hvu hvw T0 (hF₂_sub hT0_F2) _ h hvT0 (by simp)).mpr h1)⟩⟩
  -- DualConnected F₁ and F₂
  have hconn1 : DualConnected F₁ :=
    subdisk_dual_connected hF₁_sub hd.hF_card (fun S hS => hker S (hS.trans hF₁_sub))
      hC1_nd hC1_len hdeg1_bdry hdeg1_int hlink_bdry1
  have hconn2 : DualConnected F₂ :=
    subdisk_dual_connected hF₂_sub hd.hF_card (fun S hS => hker S (hS.trans hF₂_sub))
      hC2_nd hC2_len hdeg2_bdry hdeg2_int hlink_bdry2
  -- Euler characteristic chi(F₁) = 1 and chi(F₂) = 1
  have hF1_deg : ∀ e ∈ triEdges F₁, triDeg F₁ e = 1 ∨ triDeg F₁ e = 2 := fun e he =>
    if h : e ∈ cycleEdges C₁ then Or.inl (hdeg1_bdry e h) else Or.inr (hdeg1_int e he h)
  have hF2_deg : ∀ e ∈ triEdges F₂, triDeg F₂ e = 1 ∨ triDeg F₂ e = 2 := fun e he =>
    if h : e ∈ cycleEdges C₂ then Or.inl (hdeg2_bdry e h) else Or.inr (hdeg2_int e he h)
  have hle1 := (f2_chain_complex_bounds hF1_ne (fun T hT => hd.hF_card T (hF₁_sub hT))
    hF1_deg ⟨{u, w}, hC1_sub_E1 huw_C1, hdeg1_bdry _ huw_C1⟩ hconn1).1
  have hle2 := (f2_chain_complex_bounds hF2_ne (fun T hT => hd.hF_card T (hF₂_sub hT))
    hF2_deg ⟨{u, w}, hC2_sub_E2 huw_C2, hdeg2_bdry _ huw_C2⟩ hconn2).1
  have hV_sum : (triVerts F₁).card + (triVerts F₂).card = (triVerts F).card + 2 := by
    have h := Finset.card_union_add_card_inter (triVerts F₁) (triVerts F₂)
    rw [hV12_union, hV12_inter, Finset.card_pair huw] at h; omega
  have hE_sum : (triEdges F₁).card + (triEdges F₂).card = (triEdges F).card + 1 := by
    have h := Finset.card_union_add_card_inter (triEdges F₁) (triEdges F₂)
    rw [hE12_union, hE12_inter, Finset.card_singleton] at h; omega
  have hchi1 : (triVerts F₁).card + F₁.card = (triEdges F₁).card + 1 := by
    have := hd.hchi; omega
  have hchi2 : (triVerts F₂).card + F₂.card = (triEdges F₂).card + 1 := by
    have := hd.hchi; omega
  have hd1 : IsDisk F₁ C₁ :=
    ⟨hF1_ne, fun T hT => hd.hF_card T (hF₁_sub hT), hC1_nd, hC1_len, hC1_sub_E1,
      hdeg1_bdry, hdeg1_int, hlink_int1, hlink_bdry1, hconn1, hchi1⟩
  have hd2 : IsDisk F₂ C₂ :=
    ⟨hF2_ne, fun T hT => hd.hF_card T (hF₂_sub hT), hC2_nd, hC2_len, hC2_sub_E2,
      hdeg2_bdry, hdeg2_int, hlink_int2, hlink_bdry2, hconn2, hchi2⟩
  refine ⟨F₁, F₂, C₁, C₂, hd1, hd2, hF1_lt, hF2_lt, fun hc1 hc2 => ?_⟩
  have hinf_f : (triComplex F₁ ⊓ triComplex F₂).faces =
      {f : Finset (Fin r) | f = {u} ∨ f = {w} ∨ f = {u, w}} := by
    change (triComplex F₁).faces ∩ (triComplex F₂).faces = _
    ext f
    simp only [triComplex, Set.mem_inter_iff, Set.mem_ofPred]
    constructor
    · rintro ⟨⟨hfne, T₁, hT₁, hf1⟩, ⟨_, T₂, hT₂, hf2⟩⟩
      have hsub_uw : f ⊆ {u, w} := fun z hz =>
        hV12_inter ▸ Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, T₁, hT₁, hf1 hz⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ z, T₂, hT₂, hf2 hz⟩⟩
      exact (subset_pair_nonempty_iff f).mp ⟨hfne, hsub_uw⟩
    · intro h
      have ⟨hfne, hsub_uw⟩ := (subset_pair_nonempty_iff f).mpr h
      obtain ⟨_, T₁, hT₁, hs1⟩ := (Finset.mem_filter.mp (hC1_sub_E1 huw_C1)).2
      obtain ⟨_, T₂, hT₂, hs2⟩ := (Finset.mem_filter.mp (hC2_sub_E2 huw_C2)).2
      exact ⟨⟨hfne, T₁, hT₁, Finset.Subset.trans hsub_uw hs1⟩,
        ⟨hfne, T₂, hT₂, Finset.Subset.trans hsub_uw hs2⟩⟩
  have hinf_c : Constructible 2 (triComplex F₁ ⊓ triComplex F₂) :=
    constructible_edge huw _ hinf_f
  have hsup_f : (triComplex F₁ ⊔ triComplex F₂).faces = (triComplex F).faces := by
    change (triComplex F₁).faces ∪ (triComplex F₂).faces = (triComplex F).faces
    ext f; simp only [triComplex, Set.mem_union, Set.mem_ofPred]
    constructor
    · rintro (⟨hfne, T, hT, hf⟩ | ⟨hfne, T, hT, hf⟩)
      · exact ⟨hfne, T, hF₁_sub hT, hf⟩
      · exact ⟨hfne, T, hF₂_sub hT, hf⟩
    · rintro ⟨hfne, T, hT, hf⟩
      by_cases h1 : T ∈ F₁
      · exact Or.inl ⟨hfne, T, h1, hf⟩
      · exact Or.inr ⟨hfne, T, Finset.mem_sdiff.mpr ⟨hT, h1⟩, hf⟩
  exact constructible_congr rfl hsup_f (Constructible.union hc1 hc2 hinf_c)

-- Strong induction: EVERY combinatorial 2-disk is Constructible 3!

lemma isDisk_constructible {r : ℕ} (n : ℕ) :
    ∀ (F : Finset (Finset (Fin r))) (C : List (Fin r)),
      F.card = n → IsDisk F C → Constructible 3 (triComplex F) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F C hFn hd
    have hpos : 1 ≤ F.card := Finset.card_pos.mpr hd.hF_ne
    by_cases h1 : F.card = 1
    · obtain ⟨T, rfl⟩ := Finset.card_eq_one.mp h1
      have hT3 : T.card = 3 := hd.hF_card T (Finset.mem_singleton_self T)
      obtain ⟨ST, hST_f, hST_c⟩ := exists_simplex_complex T
      refine constructible_congr hT3 ?_ hST_c
      rw [hST_f]
      ext f
      simp [triComplex]
    · have hF2 : 2 ≤ F.card := by omega
      by_cases hchord : ∃ e ∈ triEdges F, e ∉ cycleEdges C ∧ ∀ x ∈ e, x ∈ C
      · obtain ⟨F₁, F₂, C₁, C₂, hd1, hd2, hlt1, hlt2, hglue⟩ := isDisk_chord_step hd hchord
        exact hglue (ih F₁.card (by omega) F₁ C₁ rfl hd1) (ih F₂.card (by omega) F₂ C₂ rfl hd2)
      · obtain ⟨F', C', hd', hlt', hglue⟩ := isDisk_nochord_step hd hF2 hchord
        exact hglue (ih F'.card (by omega) F' C' rfl hd')

-- ============================================================================
-- Section 6: 3D Complete Simplicial Fan Assembly (Purity, Dual Connectivity,
--            Star Removal Disk, and Main Theorem)
-- ============================================================================

lemma cycleEdges_card_eq_length {ι : Type*} [DecidableEq ι] {L : List ι}
    (hnd : L.Nodup) (hlen : 3 ≤ L.length) :
    (cycleEdges L).card = L.length := by
  unfold cycleEdges
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    dsimp only at hij
    have hi_in : L[i.1] ∈ ({L[j.1], L[(j.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Finset ι) := by
      rw [← hij]; simp
    have hi1_in : L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) ∈
        ({L[j.1], L[(j.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Finset ι) := by
      rw [← hij]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in hi1_in
    rcases hi_in with h1 | h1
    · exact Fin.ext (nodup_getElem_inj hnd i.2 j.2 h1)
    · have hidx1 := nodup_getElem_inj hnd i.2 (Nat.mod_lt _ (by omega)) h1
      rcases hi1_in with h2 | h2
      · have hidx2 := nodup_getElem_inj hnd (Nat.mod_lt _ (by omega)) j.2 h2
        exfalso
        by_cases hj1 : j.1 + 1 < L.length
        · rw [Nat.mod_eq_of_lt hj1] at hidx1
          by_cases hj2 : j.1 + 2 < L.length
          · have : (i.1 + 1) % L.length = j.1 + 2 := by rw [hidx1, Nat.mod_eq_of_lt (by omega)]
            omega
          · have : i.1 + 1 = L.length := by omega
            rw [this, Nat.mod_self] at hidx2; omega
        · have hj_last : j.1 + 1 = L.length := by omega
          rw [hj_last, Nat.mod_self] at hidx1
          have : (i.1 + 1) % L.length = 1 := by rw [hidx1, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      · have hidx2 := nodup_getElem_inj hnd (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h2
        exfalso
        by_cases hi1 : i.1 + 1 < L.length
        · rw [Nat.mod_eq_of_lt hi1] at hidx2; omega
        · have : i.1 + 1 = L.length := by omega
          rw [this, Nat.mod_self] at hidx2; omega

lemma fan_3d_pure_and_euler {r : ℕ} {rays : Fin r → (Fin 3 → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : IsCompleteSimplicialFan rays K) :
    let F := fanTriangles K
    (∀ T ∈ F, T.card = 3) ∧
    (triComplex F).faces = K.faces ∧
    triVerts F = Finset.univ ∧
    triEdges F = fanEdges K ∧
    (∀ e ∈ triEdges F, triDeg F e = 2) ∧
    r + F.card = (triEdges F).card + 2 ∧
    (∀ v : Fin r, ∃ L : List (Fin r),
      L.Nodup ∧ 3 ≤ L.length ∧ v ∉ L ∧
      (∀ u : Fin r, u ∈ L ↔ u ≠ v ∧ ({v, u} : Finset (Fin r)) ∈ K.faces) ∧
      (∀ a b : Fin r, a ≠ b → (({v, a, b} : Finset (Fin r)) ∈ F ↔ ({a, b} : Finset (Fin r)) ∈ cycleEdges L))) := by
  intro F
  have hF_card : ∀ T ∈ F, T.card = 3 := fun T hT => (Finset.mem_filter.mp hT).2.2
  have hF_K : ∀ T ∈ F, T ∈ K.faces := fun T hT => (Finset.mem_filter.mp hT).2.1
  have hlink_F : ∀ v : Fin r, ∃ L : List (Fin r),
      L.Nodup ∧ 3 ≤ L.length ∧ v ∉ L ∧
      (∀ u : Fin r, u ∈ L ↔ u ≠ v ∧ ({v, u} : Finset (Fin r)) ∈ K.faces) ∧
      (∀ a b : Fin r, a ≠ b → (({v, a, b} : Finset (Fin r)) ∈ F ↔ ({a, b} : Finset (Fin r)) ∈ cycleEdges L)) := by
    intro v
    obtain ⟨_, L, hL_nd, hL_len, hvnL, hL_nbr, hL_edge⟩ := fan_3d_link_properties hfan v
    refine ⟨L, hL_nd, hL_len, hvnL, hL_nbr, fun a b hab => ?_⟩
    rw [pair_mem_cycleEdges_iff, ← hL_edge a b hab]
    simp only [F, fanTriangles, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hK, hcard⟩
      refine ⟨hK, ?_, ?_⟩
      · intro hva; subst hva
        have hsub : ({v, v, b} : Finset (Fin r)) = {v, b} := by ext z; simp
        rw [hsub, Finset.card_pair hab] at hcard; omega
      · intro hvb; subst hvb
        have hsub : ({v, a, v} : Finset (Fin r)) = {v, a} := by ext z; simp [or_comm]
        rw [hsub, Finset.card_pair hab.symm] at hcard; omega
    · rintro ⟨hK, hva, hvb⟩
      refine ⟨hK, ?_⟩
      rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
      simp [hva, hvb]
  have hV_eq : triVerts F = Finset.univ := by
    ext v
    simp only [triVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨L, hL_nd, hL_len, _, _, hL_iff⟩ := hlink_F v
    have h01 : L[0]'(by omega) ≠ L[1]'(by omega) := fun h => by
      have := nodup_getElem_inj hL_nd (by omega) (by omega) h; omega
    have he0 : ({L[0]'(by omega), L[1]'(by omega)} : Finset (Fin r)) ∈ cycleEdges L := by
      rw [mem_cycleEdges_iff]
      refine ⟨⟨0, by omega⟩, ?_⟩
      have hmod : (0 + 1) % L.length = 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod]
    exact ⟨{v, L[0]'(by omega), L[1]'(by omega)}, (hL_iff _ _ h01).mpr he0, by simp⟩
  have hK_eq : (triComplex F).faces = K.faces := by
    ext f
    simp only [triComplex, Set.mem_ofPred]
    constructor
    · rintro ⟨hfne, T, hTF, hfT⟩
      exact (K.isRelLowerSet_faces (hF_K T hTF)).2 hfT hfne
    · intro hfK
      have hfne : f.Nonempty := fan_face_nonempty K hfK
      have hfle : f.card ≤ 3 := fan_face_card_le hfan (Set.mem_insert_of_mem ∅ hfK)
      have hfpos : 1 ≤ f.card := Finset.card_pos.mpr hfne
      refine ⟨hfne, ?_⟩
      have hcases : f.card = 1 ∨ f.card = 2 ∨ f.card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
        have hv : v ∈ triVerts F := by rw [hV_eq]; exact Finset.mem_univ v
        obtain ⟨T, hTF, hvT⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨T, hTF, Finset.singleton_subset_iff.mpr hvT⟩
      · obtain ⟨v, u, hvu, rfl⟩ := Finset.card_eq_two.mp hc2
        obtain ⟨L, hL_nd, hL_len, _, hL_nbr, hL_iff⟩ := hlink_F v
        have huL : u ∈ L := (hL_nbr u).mpr ⟨hvu.symm, hfK⟩
        obtain ⟨k, hk, hku⟩ := List.getElem_of_mem huL
        let w := L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega))
        have huw : u ≠ w := fun h => by
          have hidx := nodup_getElem_inj hL_nd hk (Nat.mod_lt _ (by omega)) (hku.trans h)
          by_cases hlt : k + 1 < L.length
          · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
          · have : k + 1 = L.length := by omega
            rw [this, Nat.mod_self] at hidx; omega
        have he_ce : ({u, w} : Finset (Fin r)) ∈ cycleEdges L :=
          mem_cycleEdges_iff.mpr ⟨⟨k, hk⟩, by simp [hku, w]⟩
        refine ⟨{v, u, w}, (hL_iff u w huw).mpr he_ce, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ f), hfK, hc3⟩,
          Finset.Subset.refl f⟩
  have hE_eq : triEdges F = fanEdges K := by
    ext e
    simp only [triEdges, fanEdges, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hec, T, hTF, heT⟩
      have hene : e.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨(K.isRelLowerSet_faces (hF_K T hTF)).2 heT hene, hec⟩
    · rintro ⟨heK, hec⟩
      have hmem : e ∈ (triComplex F).faces := by rw [hK_eq]; exact heK
      exact ⟨hec, hmem.2⟩
  have hdeg2 : ∀ e ∈ triEdges F, triDeg F e = 2 := by
    intro e heE
    obtain ⟨hec, _⟩ := (Finset.mem_filter.mp heE).2
    obtain ⟨v, u, hvu, rfl⟩ := Finset.card_eq_two.mp hec
    have heK : ({v, u} : Finset (Fin r)) ∈ K.faces := (Finset.mem_filter.mp (hE_eq ▸ heE)).2.1
    obtain ⟨L, hL_nd, hL_len, hvnL, hL_nbr, hL_iff⟩ := hlink_F v
    have huL : u ∈ L := (hL_nbr u).mpr ⟨hvu.symm, heK⟩
    have hcard_L : ((cycleEdges L).filter (fun e' => u ∈ e')).card = 2 :=
      cycleEdges_deg_two hL_nd hL_len huL
    rw [← hcard_L]
    dsimp only [triDeg]
    refine Finset.card_bij (fun T _ => T.erase v) ?_ ?_ ?_
    · intro T hTm
      obtain ⟨hTF, heT⟩ := Finset.mem_filter.mp hTm
      have hvT : v ∈ T := heT (by simp)
      have huT : u ∈ T := heT (by simp)
      obtain ⟨w, hwv, hwu, hTeq⟩ := tri_third_vertex (hF_card T hTF) hvu hvT huT
      have her : T.erase v = {u, w} := by
        rw [hTeq]; ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzv, rfl | rfl | rfl⟩; exact absurd rfl hzv; exact Or.inl rfl; exact Or.inr rfl
        · rintro (rfl | rfl); exact ⟨hvu.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hwv, Or.inr (Or.inr rfl)⟩
      rw [her]
      exact Finset.mem_filter.mpr ⟨(hL_iff u w hwu.symm).mp (hTeq ▸ hTF), by simp⟩
    · intro T₁ h1 T₂ h2 heq
      have hv1 : v ∈ T₁ := (Finset.mem_filter.mp h1).2 (by simp)
      have hv2 : v ∈ T₂ := (Finset.mem_filter.mp h2).2 (by simp)
      rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
    · intro e' he'm
      obtain ⟨he'ce, hu_in⟩ := Finset.mem_filter.mp he'm
      have he'c := cycleEdges_card_two hL_nd (by omega) he'ce
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he'c.1
      have hvn_ab : v ∉ ({a, b} : Finset (Fin r)) := fun hv_in => hvnL (he'c.2 v hv_in)
      have hTF : ({v, a, b} : Finset (Fin r)) ∈ F := (hL_iff a b hab).mpr he'ce
      refine ⟨{v, a, b}, Finset.mem_filter.mpr ⟨hTF, ?_⟩, ?_⟩
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp
        · exact Finset.mem_insert_of_mem hu_in
      · ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzv, rfl | h⟩; exact absurd rfl hzv; exact h
        · intro hz; exact ⟨fun h => hvn_ab (by rw [← h, Finset.mem_insert, Finset.mem_singleton]; exact hz), Or.inr hz⟩
  have hdouble : 3 * F.card = 2 * (triEdges F).card := by
    have hL : ∑ T ∈ F, ((triEdges F).filter (fun e => e ⊆ T)).card = 3 * F.card := by
      have h3 : ∀ T ∈ F, ((triEdges F).filter (fun e => e ⊆ T)).card = 3 := by
        intro T hTF
        have heq : (triEdges F).filter (fun e => e ⊆ T) = T.powersetCard 2 := by
          ext e
          simp only [triEdges, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨hec, _⟩, heT⟩ => ⟨heT, hec⟩, fun ⟨heT, hec⟩ => ⟨⟨hec, T, hTF, heT⟩, heT⟩⟩
        rw [heq, Finset.card_powersetCard, hF_card T hTF]; decide
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
    have hR : ∑ e ∈ triEdges F, (F.filter (fun T => e ⊆ T)).card = 2 * (triEdges F).card := by
      change ∑ e ∈ triEdges F, triDeg F e = 2 * (triEdges F).card
      rw [Finset.sum_congr rfl (fun e he => hdeg2 e he), Finset.sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ T ∈ F, ((triEdges F).filter (fun e => e ⊆ T)).card =
        ∑ e ∈ triEdges F, (F.filter (fun T => e ⊆ T)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    omega
  have heuler2 := fan_3d_euler_2r_eq_F_add_4 hfan
  have heuler : r + F.card = (triEdges F).card + 2 := by
    change 2 * r = F.card + 4 at heuler2
    omega
  exact ⟨hF_card, hK_eq, hV_eq, hE_eq, hdeg2, heuler, hlink_F⟩

lemma fan_3d_dual_connected {r : ℕ} {rays : Fin r → (Fin 3 → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : IsCompleteSimplicialFan rays K) :
    DualConnected (fanTriangles K) := by
  let F := fanTriangles K
  obtain ⟨hF_card, hK_eq, _, _, _, _, _⟩ := fan_3d_pure_and_euler hfan
  intro T₀ hT₀ T₁ hT₁
  by_contra hnot
  let M : Finset (Finset (Fin r)) := F.filter (fun T => Relation.ReflTransGen (DualAdj F) T₀ T)
  let N : Finset (Finset (Fin r)) := F \ M
  have hT₀M : T₀ ∈ M := Finset.mem_filter.mpr ⟨hT₀, Relation.ReflTransGen.refl⟩
  have hT₁N : T₁ ∈ N := Finset.mem_sdiff.mpr ⟨hT₁, fun h => hnot (Finset.mem_filter.mp h).2⟩
  have hM_sub : M ⊆ F := Finset.filter_subset _ F
  have hN_sub : N ⊆ F := Finset.sdiff_subset
  have hMN_disj : Disjoint M N := Finset.disjoint_sdiff
  have hMN_union : M ∪ N = F := Finset.union_sdiff_of_subset hM_sub
  -- Any A ∈ M and B ∈ N intersect in at most 1 vertex
  have hinter_le1 : ∀ A ∈ M, ∀ B ∈ N, (A ∩ B).card ≤ 1 := by
    intro A hAM B hBN
    have hAF : A ∈ F := hM_sub hAM
    have hBF : B ∈ F := hN_sub hBN
    have hAB : A ≠ B := fun h => Finset.disjoint_left.mp hMN_disj hAM (h ▸ hBN)
    have hA3 : A.card = 3 := hF_card A hAF
    have hB3 : B.card = 3 := hF_card B hBF
    have hlt3 : (A ∩ B).card < 3 := by
      have hne_sub : A ∩ B ≠ A := fun heq =>
        hAB (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp heq) (by omega))
      exact hA3 ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne_sub⟩)
    have hne2 : (A ∩ B).card ≠ 2 := fun h2 => by
      have hBM : B ∈ M := Finset.mem_filter.mpr
        ⟨hBF, (Finset.mem_filter.mp hAM).2.tail ⟨hAF, hBF, h2⟩⟩
      exact (Finset.mem_sdiff.mp hBN).2 hBM
    omega
  -- Closed unions U_M and U_N covering R^3
  let UM : Set (Fin 3 → ℝ) := ⋃ T ∈ M, (faceCone rays T : Set (Fin 3 → ℝ))
  let UN : Set (Fin 3 → ℝ) := ⋃ T ∈ N, (faceCone rays T : Set (Fin 3 → ℝ))
  have hUM_closed : IsClosed UM :=
    isClosed_biUnion_finset (fun T hT => isClosed_faceCone_3d hfan (Set.mem_insert_of_mem ∅ (Finset.mem_filter.mp (hM_sub hT)).2.1))
  have hUN_closed : IsClosed UN :=
    isClosed_biUnion_finset (fun T hT => isClosed_faceCone_3d hfan (Set.mem_insert_of_mem ∅ (Finset.mem_filter.mp (hN_sub hT)).2.1))
  have hcover : ∀ y : Fin 3 → ℝ, y ∈ UM ∨ y ∈ UN := by
    intro y
    obtain ⟨f, hf_in, hf_mem⟩ := hfan.2.2 y
    rcases Set.mem_insert_iff.mp hf_in with rfl | hfK
    · left
      rw [mem_faceCone_empty] at hf_mem
      exact Set.mem_biUnion hT₀M (hf_mem ▸ (faceCone rays T₀).zero_mem)
    · have hf_tri : f ∈ (triComplex F).faces := by rw [hK_eq]; exact hfK
      obtain ⟨_, T, hTF, hfT⟩ := hf_tri
      have hyT : y ∈ faceCone rays T := by
        rw [mem_faceCone_iff] at hf_mem ⊢
        rcases hf_mem with ⟨c, hc, rfl⟩
        refine ⟨fun i => if i ∈ f then c i else 0, fun i _ => by dsimp only; split_ifs with hi; exact hc i hi; exact le_rfl, ?_⟩
        rw [← Finset.sum_subset hfT]
        · exact Finset.sum_congr rfl (fun i hi => by simp [hi])
        · intro i _ hi; simp [hi]
      by_cases hTM : T ∈ M
      · exact Or.inl (Set.mem_biUnion hTM hyT)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hTF, hTM⟩) hyT)
  -- Intersection UM ∩ UN is contained in union of 1D ray lines
  have hinter_lines : ∀ y : Fin 3 → ℝ, y ∈ UM → y ∈ UN →
      ∃ i : Fin r, y ∈ Submodule.span ℝ ({rays i} : Set (Fin 3 → ℝ)) := by
    intro y hyM hyN
    simp only [UM, UN, Set.mem_iUnion, exists_prop] at hyM hyN
    obtain ⟨A, hAM, hyA⟩ := hyM
    obtain ⟨B, hBN, hyB⟩ := hyN
    have hy_int : y ∈ faceCone rays A ⊓ faceCone rays B := ⟨hyA, hyB⟩
    rw [hfan.2.1 A (Set.mem_insert_of_mem ∅ (Finset.mem_filter.mp (hM_sub hAM)).2.1)
        B (Set.mem_insert_of_mem ∅ (Finset.mem_filter.mp (hN_sub hBN)).2.1)] at hy_int
    have hle1 := hinter_le1 A hAM B hBN
    have hcases : (A ∩ B).card = 0 ∨ (A ∩ B).card = 1 := by omega
    rcases hcases with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, mem_faceCone_empty] at hy_int
      obtain ⟨i, _⟩ := Finset.card_pos.mp (by rw [hF_card T₀ hT₀]; omega : 0 < T₀.card)
      exact ⟨i, hy_int ▸ Submodule.zero_mem _⟩
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hc1
      rw [hi_eq, mem_faceCone_singleton] at hy_int
      rcases hy_int with ⟨t, _, rfl⟩
      exact ⟨i, Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))⟩
  -- Barycenters p ∈ UM \ UN and q ∈ UN \ UM
  let p : Fin 3 → ℝ := ∑ i ∈ T₀, rays i
  let q : Fin 3 → ℝ := ∑ i ∈ T₁, rays i
  have hbary_not_other : ∀ (A : Finset (Fin r)) (hAF : A ∈ F) (B : Finset (Fin r)) (hBF : B ∈ F),
      A ≠ B → (∑ i ∈ A, rays i) ∉ faceCone rays B := by
    intro A hAF B hBF hAB hmem
    have hpA : (∑ i ∈ A, rays i) ∈ faceCone rays A :=
      (mem_faceCone_iff rays A _).mpr ⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩
    have hp_int : (∑ i ∈ A, rays i) ∈ faceCone rays A ⊓ faceCone rays B := ⟨hpA, hmem⟩
    rw [hfan.2.1 A (Set.mem_insert_of_mem ∅ (Finset.mem_filter.mp hAF).2.1)
        B (Set.mem_insert_of_mem ∅ (Finset.mem_filter.mp hBF).2.1)] at hp_int
    rw [mem_faceCone_iff] at hp_int
    rcases hp_int with ⟨c, _, hsum⟩
    have hdiff_ne : (A \ (A ∩ B)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have hAB_sub : A ⊆ B := hemp.trans Finset.inter_subset_right
      exact hAB (Finset.eq_of_subset_of_card_le hAB_sub (by rw [hF_card A hAF, hF_card B hBF]))
    obtain ⟨i₀, hi₀⟩ := hdiff_ne
    obtain ⟨hi₀A, hi₀not⟩ := Finset.mem_sdiff.mp hi₀
    have hli := Fintype.linearIndependent_iff.mp (hfan.1 A (Set.mem_insert_of_mem ∅ (Finset.mem_filter.mp hAF).2.1))
    let g : ↥A → ℝ := fun u => if u.1 ∈ A ∩ B then c u.1 - 1 else -1
    have hg_sum : ∑ u : ↥A, g u • rays u.1 = 0 := by
      have hsplit : ∑ u : ↥A, g u • rays u.1 =
          (∑ i ∈ A, (if i ∈ A ∩ B then c i else 0) • rays i) - (∑ i ∈ A, rays i) := by
        rw [← Finset.sum_attach A (fun i => (if i ∈ A ∩ B then c i else 0) • rays i),
          ← Finset.sum_attach A (fun i => rays i), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        dsimp only [g]
        split_ifs <;> simp [sub_smul]
      have hsub_sum : ∑ i ∈ A, (if i ∈ A ∩ B then c i else 0) • rays i = ∑ i ∈ A ∩ B, c i • rays i := by
        rw [← Finset.sum_subset Finset.inter_subset_left]
        · exact Finset.sum_congr rfl (fun i hi => by simp [hi])
        · intro i _ hi; simp [hi]
      rw [hsplit, hsub_sum, hsum, sub_self]
    have h0 := hli g hg_sum ⟨i₀, hi₀A⟩
    dsimp only [g] at h0
    rw [if_neg hi₀not] at h0
    norm_num at h0
  have hpM : p ∈ UM := Set.mem_biUnion hT₀M
    ((mem_faceCone_iff rays T₀ p).mpr ⟨fun _ => 1, fun _ _ => zero_le_one, by simp [p]⟩)
  have hpNotN : p ∉ UN := by
    simp only [UN, Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro B hBN
    exact hbary_not_other T₀ hT₀ B (hN_sub hBN) (fun h => Finset.disjoint_left.mp hMN_disj hT₀M (h ▸ hBN))
  have hqN : q ∈ UN := Set.mem_biUnion hT₁N
    ((mem_faceCone_iff rays T₁ q).mpr ⟨fun _ => 1, fun _ _ => zero_le_one, by simp [q]⟩)
  have hqNotM : q ∉ UM := by
    simp only [UM, Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro A hAM
    exact hbary_not_other T₁ hT₁ A (hM_sub hAM) (fun h => Finset.disjoint_left.mp hMN_disj (h ▸ hAM) hT₁N)
  -- Pick z avoiding span {p, rays i} and span {q, rays i} for all i : Fin r
  let S : Finset (Submodule ℝ (Fin 3 → ℝ)) :=
    (Finset.univ : Finset (Fin r)).image (fun i => Submodule.span ℝ ({p, rays i} : Set (Fin 3 → ℝ))) ∪
    (Finset.univ : Finset (Fin r)).image (fun i => Submodule.span ℝ ({q, rays i} : Set (Fin 3 → ℝ)))
  have hspan_proper : ∀ u v : Fin 3 → ℝ, Submodule.span ℝ ({u, v} : Set (Fin 3 → ℝ)) ≠ ⊤ := by
    intro u v htop
    have hle : Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set (Fin 3 → ℝ))) ≤ 2 := by
      have hset : ({u, v} : Set (Fin 3 → ℝ)) = Set.range ![u, v] := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        tauto
      rw [hset]
      exact (finrank_range_le_card _).trans (by simp)
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle; omega
  have hS_proper : ∀ W ∈ S, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_union.mp hW with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; exact hspan_proper p (rays i)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2; exact hspan_proper q (rays i)
  obtain ⟨z, hz_avoid⟩ := exists_notMem_finset_proper_subspaces S hS_proper
  have hz_not_p : ∀ i : Fin r, z ∉ Submodule.span ℝ ({p, rays i} : Set (Fin 3 → ℝ)) := fun i =>
    hz_avoid _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hz_not_q : ∀ i : Fin r, z ∉ Submodule.span ℝ ({q, rays i} : Set (Fin 3 → ℝ)) := fun i =>
    hz_avoid _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  -- Segment γ₁ from p to z avoids UM ∩ UN, so z ∉ UN (hence z ∈ UM)
  let γ₁ : ℝ → (Fin 3 → ℝ) := fun t => (1 - t) • p + t • z
  have hz_not_UN : z ∉ UN := by
    intro hzN
    refine no_closed_partition_Icc (hUM_closed.preimage (by fun_prop : Continuous γ₁))
      (hUN_closed.preimage (by fun_prop : Continuous γ₁))
      (by simpa [γ₁] using hpM) (by simpa [γ₁] using hzN)
      (fun t _ => hcover (γ₁ t)) (fun t ht ⟨hM, hN⟩ => ?_)
    by_cases ht0 : t = 0
    · rw [ht0] at hN; exact hpNotN (by simpa [γ₁] using hN)
    · obtain ⟨i, hi⟩ := hinter_lines (γ₁ t) hM hN
      apply hz_not_p i
      have htz : t • z = γ₁ t - (1 - t) • p := by dsimp [γ₁]; abel
      have htz_in : t • z ∈ Submodule.span ℝ ({p, rays i} : Set (Fin 3 → ℝ)) := by
        rw [htz]
        refine Submodule.sub_mem _
          (Submodule.span_mono (by intro x hx; simp only [Set.mem_singleton_iff] at hx; simp [hx]) hi)
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hz_eq : z = t⁻¹ • (t • z) := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
      rw [hz_eq]; exact Submodule.smul_mem _ _ htz_in
  have hzM : z ∈ UM := (hcover z).resolve_right hz_not_UN
  -- Segment γ₂ from z to q avoids UM ∩ UN, contradicting no_closed_partition_Icc
  let γ₂ : ℝ → (Fin 3 → ℝ) := fun t => (1 - t) • z + t • q
  refine no_closed_partition_Icc (hUM_closed.preimage (by fun_prop : Continuous γ₂))
    (hUN_closed.preimage (by fun_prop : Continuous γ₂))
    (by simpa [γ₂] using hzM) (by simpa [γ₂] using hqN)
    (fun t _ => hcover (γ₂ t)) (fun t ht ⟨hM, hN⟩ => ?_)
  by_cases ht1 : t = 1
  · rw [ht1] at hM; exact hqNotM (by simpa [γ₂] using hM)
  · have h1t : (1 - t) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    obtain ⟨i, hi⟩ := hinter_lines (γ₂ t) hM hN
    apply hz_not_q i
    have htz : (1 - t) • z = γ₂ t - t • q := by dsimp [γ₂]; abel
    have htz_in : (1 - t) • z ∈ Submodule.span ℝ ({q, rays i} : Set (Fin 3 → ℝ)) := by
      rw [htz]
      refine Submodule.sub_mem _
        (Submodule.span_mono (by intro x hx; simp only [Set.mem_singleton_iff] at hx; simp [hx]) hi)
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hz_eq : z = (1 - t)⁻¹ • ((1 - t) • z) := by rw [smul_smul, inv_mul_cancel₀ h1t, one_smul]
    rw [hz_eq]; exact Submodule.smul_mem _ _ htz_in

lemma fan_3d_star_removal_disk {r : ℕ} {rays : Fin r → (Fin 3 → ℝ)}
    {K : AbstractSimplicialComplex (Fin r)}
    (hfan : IsCompleteSimplicialFan rays K) (v₀ : Fin r)
    {C₀ : List (Fin r)} (hC0_nd : C₀.Nodup) (hC0_len : 3 ≤ C₀.length) (hv0nC0 : v₀ ∉ C₀)
    (hC0_nbr : ∀ u : Fin r, u ∈ C₀ ↔ u ≠ v₀ ∧ ({v₀, u} : Finset (Fin r)) ∈ K.faces)
    (hC0_edge : ∀ a b : Fin r, a ≠ b →
      (({v₀, a, b} : Finset (Fin r)) ∈ fanTriangles K ↔ ({a, b} : Finset (Fin r)) ∈ cycleEdges C₀)) :
    IsDisk ((fanTriangles K).filter (fun T => v₀ ∉ T)) C₀ := by
  let F := fanTriangles K
  let F_star := F.filter (fun T => v₀ ∈ T)
  let F₀ := F.filter (fun T => v₀ ∉ T)
  obtain ⟨hF_card, hK_eq, hV_eq, hE_eq, hdeg2, heuler, hlink_F⟩ := fan_3d_pure_and_euler hfan
  have hconn : DualConnected F := fan_3d_dual_connected hfan
  have hF_part : Disjoint F_star F₀ ∧ F_star ∪ F₀ = F := by
    refine ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1), ?_⟩
    ext T; simp only [F_star, F₀, Finset.mem_union, Finset.mem_filter]; tauto
  have hF_sum : F_star.card + F₀.card = F.card := by
    rw [← Finset.card_union_of_disjoint hF_part.1, hF_part.2]
  have hdeg_sum : ∀ e : Finset (Fin r), triDeg F_star e + triDeg F₀ e = triDeg F e := by
    intro e; dsimp only [triDeg]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hF_part.1),
      ← Finset.filter_union, hF_part.2]
  -- F_star.card = C₀.length
  have hFstar_card : F_star.card = C₀.length := by
    rw [← cycleEdges_card_eq_length hC0_nd hC0_len]
    refine Finset.card_bij (fun T _ => T.erase v₀) ?_ ?_ ?_
    · intro T hTm
      obtain ⟨hTF, hv0T⟩ := Finset.mem_filter.mp hTm
      have hcer : (T.erase v₀).card = 2 := by rw [Finset.card_erase_of_mem hv0T, hF_card T hTF]
      obtain ⟨a, b, hab, her⟩ := Finset.card_eq_two.mp hcer
      have hTeq : T = {v₀, a, b} := by rw [← Finset.insert_erase hv0T, her]
      rw [her]
      exact (hC0_edge a b hab).mp (hTeq ▸ hTF)
    · intro T₁ h1 T₂ h2 heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
        ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq]
    · intro e he
      have hec := cycleEdges_card_two hC0_nd (by omega) he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hec.1
      have hv0_not : v₀ ∉ ({a, b} : Finset (Fin r)) := fun h => hv0nC0 (hec.2 v₀ h)
      refine ⟨{v₀, a, b}, Finset.mem_filter.mpr ⟨(hC0_edge a b hab).mpr he, by simp⟩, ?_⟩
      ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, rfl | h⟩; exact absurd rfl hz; exact h
      · intro hz; exact ⟨fun h => hv0_not (by rw [← h, Finset.mem_insert, Finset.mem_singleton]; exact hz), Or.inr hz⟩
  have hC0_le_r : C₀.length + 1 ≤ r := by
    have hsub : C₀.toFinset ⊆ Finset.univ.erase v₀ := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => hv0nC0 (h ▸ List.mem_toFinset.mp hu), Finset.mem_univ u⟩
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hC0_nd, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ, Fintype.card_fin] at hle
    have hpos : 0 < r := by simpa using Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  have heuler2 : 2 * r = F.card + 4 := fan_3d_euler_2r_eq_F_add_4 hfan
  have hF0_ne : F₀.Nonempty := Finset.card_pos.mp (by omega)
  -- triEdges F₀ = (triEdges F).filter (v₀ ∉ ·)
  have hE0_eq : triEdges F₀ = (triEdges F).filter (fun e => v₀ ∉ e) := by
    ext e
    simp only [triEdges, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hec, T, hTF0, heT⟩
      obtain ⟨hTF, hv0T⟩ := Finset.mem_filter.mp hTF0
      exact ⟨⟨hec, T, hTF, heT⟩, fun hv0e => hv0T (heT hv0e)⟩
    · rintro ⟨⟨hec, T0, hT0F, heT0⟩, hv0e⟩
      refine ⟨hec, ?_⟩
      have heF : e ∈ triEdges F := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ e), hec, T0, hT0F, heT0⟩
      obtain ⟨T₁, T₂, hT12, hfilt⟩ := Finset.card_eq_two.mp (hdeg2 e heF)
      have h1 : T₁ ∈ F ∧ e ⊆ T₁ := Finset.mem_filter.mp (hfilt ▸ Finset.mem_insert_self T₁ {T₂})
      have h2 : T₂ ∈ F ∧ e ⊆ T₂ := Finset.mem_filter.mp (hfilt ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self T₂))
      by_cases hv1 : v₀ ∈ T₁
      · refine ⟨T₂, Finset.mem_filter.mpr ⟨h2.1, fun hv2 => hT12 ?_⟩, h2.2⟩
        have hsub1 : insert v₀ e ⊆ T₁ := Finset.insert_subset_iff.mpr ⟨hv1, h1.2⟩
        have hsub2 : insert v₀ e ⊆ T₂ := Finset.insert_subset_iff.mpr ⟨hv2, h2.2⟩
        have hc_ins : (insert v₀ e).card = 3 := by rw [Finset.card_insert_of_notMem hv0e, hec]
        have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [hF_card T₁ h1.1, hc_ins])
        have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [hF_card T₂ h2.1, hc_ins])
        exact heq1.symm.trans heq2
      · exact ⟨T₁, Finset.mem_filter.mpr ⟨h1.1, hv1⟩, h1.2⟩
  have hEstar_card : ((triEdges F).filter (fun e => v₀ ∈ e)).card = C₀.length := by
    rw [← List.toFinset_card_of_nodup hC0_nd]
    symm
    refine Finset.card_bij (fun u _ => ({v₀, u} : Finset (Fin r))) ?_ ?_ ?_
    · intro u hu
      have huC0 : u ∈ C₀ := List.mem_toFinset.mp hu
      obtain ⟨huv0, heK⟩ := (hC0_nbr u).mp huC0
      have heE : ({v₀, u} : Finset (Fin r)) ∈ triEdges F := by
        rw [hE_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), heK, Finset.card_pair huv0.symm⟩
      exact Finset.mem_filter.mpr ⟨heE, by simp⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hne1 : u₁ ≠ v₀ := ((hC0_nbr u₁).mp (List.mem_toFinset.mp hu₁)).1
      have hmem : u₁ ∈ ({v₀, u₂} : Finset (Fin r)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hne1
    · intro e hem
      obtain ⟨heF, hv0e⟩ := Finset.mem_filter.mp hem
      have hec : e.card = 2 := (Finset.mem_filter.mp heF).2.1
      have hcer : (e.erase v₀).card = 1 := by rw [Finset.card_erase_of_mem hv0e, hec]
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcer
      have he_eq : e = {v₀, u} := by rw [← Finset.insert_erase hv0e, hu_eq]
      have huv0 : u ≠ v₀ := by
        intro h; subst h
        have : u ∈ e.erase u := by rw [hu_eq]; simp
        exact (Finset.mem_erase.mp this).1 rfl
      have heK : ({v₀, u} : Finset (Fin r)) ∈ K.faces := by
        have := (Finset.mem_filter.mp (hE_eq ▸ heF)).2.1
        rwa [he_eq] at this
      exact ⟨u, List.mem_toFinset.mpr ((hC0_nbr u).mpr ⟨huv0, heK⟩), he_eq.symm⟩
  have hE0_sum : (triEdges F₀).card + C₀.length = (triEdges F).card := by
    rw [hE0_eq, ← hEstar_card, add_comm]
    have hdisj : Disjoint ((triEdges F).filter (fun e => v₀ ∈ e)) ((triEdges F).filter (fun e => v₀ ∉ e)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : (triEdges F).filter (fun e => v₀ ∈ e) ∪ (triEdges F).filter (fun e => v₀ ∉ e) = triEdges F := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- triVerts F₀ = Finset.univ.erase v₀
  have hV0_eq : triVerts F₀ = Finset.univ.erase v₀ := by
    ext v
    simp only [triVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨T, hTF0, hvT⟩
      intro h; subst h
      exact (Finset.mem_filter.mp hTF0).2 hvT
    · intro hvv0
      obtain ⟨L, hL_nd, hL_len, hvnL, _, hL_iff⟩ := hlink_F v
      have hex_edge : ∃ a b : Fin r, a ≠ b ∧ v₀ ≠ a ∧ v₀ ≠ b ∧ ({a, b} : Finset (Fin r)) ∈ cycleEdges L := by
        by_cases hv0L : v₀ ∈ L
        · obtain ⟨k, hk, hkv0⟩ := List.getElem_of_mem hv0L
          let i1 := (k + 1) % L.length
          let i2 := (k + 2) % L.length
          have hi1 : i1 < L.length := Nat.mod_lt _ (by omega)
          have hi2 : i2 < L.length := Nat.mod_lt _ (by omega)
          have hmod_step : (i1 + 1) % L.length = i2 := by
            dsimp only [i1, i2]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hne_ki1 : k ≠ i1 := by
            intro heq
            by_cases hlt : k + 1 < L.length
            · dsimp only [i1] at heq; rw [Nat.mod_eq_of_lt hlt] at heq; omega
            · dsimp only [i1] at heq; have : k + 1 = L.length := by omega
              rw [this, Nat.mod_self] at heq; omega
          have hne_ki2 : k ≠ i2 := by
            intro heq
            by_cases hlt2 : k + 2 < L.length
            · dsimp only [i2] at heq; rw [Nat.mod_eq_of_lt hlt2] at heq; omega
            · dsimp only [i2] at heq
              have hcases : k + 2 = L.length ∨ k + 2 = L.length + 1 := by omega
              rcases hcases with h1 | h2
              · rw [h1, Nat.mod_self] at heq; omega
              · have : (k + 2) % L.length = 1 := by
                  rw [h2, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
                rw [this] at heq; omega
          have hne_12 : i1 ≠ i2 := by
            intro heq
            by_cases hlt : i1 + 1 < L.length
            · rw [← hmod_step, Nat.mod_eq_of_lt hlt] at heq; omega
            · have : i1 + 1 = L.length := by omega
              rw [← hmod_step, this, Nat.mod_self] at heq; omega
          refine ⟨L[i1]'hi1, L[i2]'hi2,
            fun h => hne_12 (nodup_getElem_inj hL_nd hi1 hi2 h),
            fun h => hne_ki1 (nodup_getElem_inj hL_nd hk hi1 (hkv0.trans h)),
            fun h => hne_ki2 (nodup_getElem_inj hL_nd hk hi2 (hkv0.trans h)), ?_⟩
          refine mem_cycleEdges_iff.mpr ⟨⟨i1, hi1⟩, ?_⟩
          rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) hi2 hmod_step]
        · have h01 : L[0]'(by omega) ≠ L[1]'(by omega) := fun h => by
            have := nodup_getElem_inj hL_nd (by omega) (by omega) h; omega
          refine ⟨L[0]'(by omega), L[1]'(by omega), h01,
            fun h => hv0L (h ▸ List.getElem_mem _),
            fun h => hv0L (h ▸ List.getElem_mem _), ?_⟩
          refine mem_cycleEdges_iff.mpr ⟨⟨0, by omega⟩, ?_⟩
          have hmod : (0 + 1) % L.length = 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [list_getElem_congr L (Nat.mod_lt _ (by omega)) (by omega) hmod]
      obtain ⟨a, b, hab, hv0a, hv0b, he_ce⟩ := hex_edge
      have hTF : ({v, a, b} : Finset (Fin r)) ∈ F := (hL_iff a b hab).mpr he_ce
      refine ⟨{v, a, b}, Finset.mem_filter.mpr ⟨hTF, ?_⟩, by simp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hvv0.symm, hv0a, hv0b⟩
  -- cycleEdges C₀ ⊆ triEdges F₀
  have hC0_sub_E0 : cycleEdges C₀ ⊆ triEdges F₀ := by
    intro e he
    have hec := cycleEdges_card_two hC0_nd (by omega) he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hec.1
    have hTF : ({v₀, a, b} : Finset (Fin r)) ∈ F := (hC0_edge a b hab).mpr he
    have heF : ({a, b} : Finset (Fin r)) ∈ triEdges F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.card_pair hab,
        {v₀, a, b}, hTF, by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)⟩
    rw [hE0_eq]
    exact Finset.mem_filter.mpr ⟨heF, fun h => hv0nC0 (hec.2 v₀ h)⟩
  -- Degree characterization in F₀
  have hdeg0_bdry : ∀ e ∈ cycleEdges C₀, triDeg F₀ e = 1 := by
    intro e he
    have he_in : e ∈ (triEdges F).filter (fun e => v₀ ∉ e) := hE0_eq ▸ hC0_sub_E0 he
    obtain ⟨heF, hv0e⟩ := Finset.mem_filter.mp he_in
    have hec := cycleEdges_card_two hC0_nd (by omega) he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hec.1
    have hTF : ({v₀, a, b} : Finset (Fin r)) ∈ F := (hC0_edge a b hab).mpr he
    have hstar_filt : F_star.filter (fun T => ({a, b} : Finset (Fin r)) ⊆ T) = {{v₀, a, b}} := by
      ext T; simp only [F_star, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hT, hv0T⟩, habT⟩
        have hsub : ({v₀, a, b} : Finset (Fin r)) ⊆ T :=
          Finset.insert_subset_iff.mpr ⟨hv0T, habT⟩
        have hc3 : ({v₀, a, b} : Finset (Fin r)).card = 3 := by
          rw [Finset.card_insert_of_notMem hv0e, Finset.card_pair hab]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hF_card T hT, hc3])).symm
      · rintro rfl
        refine ⟨⟨hTF, by simp⟩, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
    have hstar1 : triDeg F_star {a, b} = 1 := by
      dsimp only [triDeg]; rw [hstar_filt, Finset.card_singleton]
    have hsum := hdeg_sum {a, b}
    have h2 : triDeg F {a, b} = 2 := hdeg2 {a, b} heF
    omega
  have hdeg0_int : ∀ e ∈ triEdges F₀, e ∉ cycleEdges C₀ → triDeg F₀ e = 2 := by
    intro e he0 heC0
    have he_in : e ∈ (triEdges F).filter (fun e => v₀ ∉ e) := hE0_eq ▸ he0
    obtain ⟨heF, hv0e⟩ := Finset.mem_filter.mp he_in
    have hec : e.card = 2 := (Finset.mem_filter.mp heF).2.1
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hec
    have hstar0 : triDeg F_star {a, b} = 0 := by
      dsimp only [triDeg]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T hTstar habT
      obtain ⟨hTF, hv0T⟩ := Finset.mem_filter.mp hTstar
      have hsub : ({v₀, a, b} : Finset (Fin r)) ⊆ T := Finset.insert_subset_iff.mpr ⟨hv0T, habT⟩
      have hc3 : ({v₀, a, b} : Finset (Fin r)).card = 3 := by
        rw [Finset.card_insert_of_notMem hv0e, Finset.card_pair hab]
      have hTeq : ({v₀, a, b} : Finset (Fin r)) = T :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hF_card T hTF, hc3])
      exact heC0 ((hC0_edge a b hab).mp (hTeq.symm ▸ hTF))
    have hsum := hdeg_sum {a, b}
    have h2 : triDeg F {a, b} = 2 := hdeg2 {a, b} heF
    omega
  -- Interior links of F₀
  have hlink_int0 : ∀ v ∈ triVerts F₀, v ∉ C₀ →
      ∃ L : List (Fin r), L.Nodup ∧ 3 ≤ L.length ∧ v ∉ L ∧
        ∀ a b : Fin r, a ≠ b → (({v, a, b} : Finset (Fin r)) ∈ F₀ ↔ ({a, b} : Finset (Fin r)) ∈ cycleEdges L) := by
    intro v hvV0 hvC0
    have hvv0 : v ≠ v₀ := (Finset.mem_erase.mp (hV0_eq ▸ hvV0)).1
    obtain ⟨L, hL_nd, hL_len, hvnL, hL_nbr, hL_iff⟩ := hlink_F v
    have hv0_not_L : v₀ ∉ L := by
      intro hv0L
      have hmemK : ({v, v₀} : Finset (Fin r)) ∈ K.faces := ((hL_nbr v₀).mp hv0L).2
      rw [Finset.pair_comm] at hmemK
      exact hvC0 ((hC0_nbr v).mpr ⟨hvv0, hmemK⟩)
    refine ⟨L, hL_nd, hL_len, hvnL, fun a b hab => ?_⟩
    rw [← hL_iff a b hab]
    change ({v, a, b} : Finset (Fin r)) ∈ F.filter (fun T => v₀ ∉ T) ↔ ({v, a, b} : Finset (Fin r)) ∈ F
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hTF hv0_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv0_in
    have he_ce := (hL_iff a b hab).mp hTF
    rcases hv0_in with h | h | h
    · exact hvv0 h.symm
    · exact hv0_not_L ((cycleEdges_card_two hL_nd (by omega) he_ce).2 v₀ (by rw [h]; simp))
    · exact hv0_not_L ((cycleEdges_card_two hL_nd (by omega) he_ce).2 v₀ (by rw [h]; simp))
  -- Boundary links of F₀
  have hlink_bdry0 : ∀ v ∈ C₀,
      ∃ P : List (Fin r), P.Nodup ∧ 2 ≤ P.length ∧ v ∉ P ∧
        ∀ (hne : P ≠ []),
          ({v, P.head hne} : Finset (Fin r)) ∈ cycleEdges C₀ ∧
          ({v, P.getLast hne} : Finset (Fin r)) ∈ cycleEdges C₀ ∧
          P.head hne ≠ P.getLast hne ∧
          ∀ a b : Fin r, a ≠ b → (({v, a, b} : Finset (Fin r)) ∈ F₀ ↔ ({a, b} : Finset (Fin r)) ∈ pathEdges P) := by
    intro v hvC0
    obtain ⟨hvv0, heK⟩ := (hC0_nbr v).mp hvC0
    obtain ⟨L, hL_nd, hL_len, hvnL, hL_nbr, hL_iff⟩ := hlink_F v
    have hv0L : v₀ ∈ L := (hL_nbr v₀).mpr ⟨hvv0.symm, by rwa [Finset.pair_comm]⟩
    obtain ⟨P, hP_cons_nd, hP_cons_len, hP_cons_mem, hP_cons_ce⟩ := cycle_rotate_to_head hL_nd hv0L
    have hP_len3 : 3 ≤ (v₀ :: P).length := by omega
    obtain ⟨hP_nd, hP_len, hv0nP, hP_spec⟩ := cycle_erase_vertex_to_path hP_cons_nd hP_len3
    have hvnP : v ∉ P := fun hvP => hvnL ((hP_cons_mem v).mp (List.mem_cons_of_mem v₀ hvP))
    refine ⟨P, hP_nd, hP_len, hvnP, fun hne => ?_⟩
    obtain ⟨hhd_ce, hlt_ce, hhl_ne, hpe_iff⟩ := hP_spec hne
    have hhd_ne_v0 : P.head hne ≠ v₀ := fun h => hv0nP (h ▸ List.head_mem hne)
    have hlt_ne_v0 : P.getLast hne ≠ v₀ := fun h => hv0nP (h ▸ List.getLast_mem hne)
    have hhd_ne_v : v ≠ P.head hne := fun h => hvnP (h ▸ List.head_mem hne)
    have hlt_ne_v : v ≠ P.getLast hne := fun h => hvnP (h ▸ List.getLast_mem hne)
    have hhd_C0 : ({v, P.head hne} : Finset (Fin r)) ∈ cycleEdges C₀ := by
      have hTF : ({v, v₀, P.head hne} : Finset (Fin r)) ∈ F :=
        (hL_iff v₀ (P.head hne) hhd_ne_v0.symm).mpr (hP_cons_ce ▸ hhd_ce)
      have hcomm : ({v₀, v, P.head hne} : Finset (Fin r)) = {v, v₀, P.head hne} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact (hC0_edge v (P.head hne) hhd_ne_v).mp (hcomm.symm ▸ hTF)
    have hlt_C0 : ({v, P.getLast hne} : Finset (Fin r)) ∈ cycleEdges C₀ := by
      have hTF : ({v, v₀, P.getLast hne} : Finset (Fin r)) ∈ F :=
        (hL_iff v₀ (P.getLast hne) hlt_ne_v0.symm).mpr (hP_cons_ce ▸ hlt_ce)
      have hcomm : ({v₀, v, P.getLast hne} : Finset (Fin r)) = {v, v₀, P.getLast hne} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact (hC0_edge v (P.getLast hne) hlt_ne_v).mp (hcomm.symm ▸ hTF)
    refine ⟨hhd_C0, hlt_C0, hhl_ne, fun a b hab => ?_⟩
    rw [hpe_iff {a, b}, hP_cons_ce, ← hL_iff a b hab]
    simp only [F₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hTF, _, h2, h3⟩; exact ⟨hTF, h2, h3⟩
    · rintro ⟨hTF, h2, h3⟩; exact ⟨hTF, hvv0.symm, h2, h3⟩
  -- DualConnected F₀ via subdisk_dual_connected (using DualConnected F for proper-subset ker = 0!)
  have hker0 : ∀ S ⊆ F₀, (∀ e ∈ triEdges F, Even (S.filter (fun T => e ⊆ T)).card) → S = ∅ := by
    intro S hSF0 heven
    have hSF : S ⊆ F := hSF0.trans (Finset.filter_subset _ F)
    have hadj_iff : ∀ A B : Finset (Fin r), DualAdj F A B → (A ∈ S ↔ B ∈ S) := by
      intro A B ⟨hAF, hBF, hinter⟩
      have hAB : A ≠ B := fun h => by subst h; rw [Finset.inter_self, hF_card A hAF] at hinter; omega
      have heF : A ∩ B ∈ triEdges F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hinter, A, hAF, Finset.inter_subset_left⟩
      have hev := heven (A ∩ B) heF
      obtain ⟨B', hB'F, hB'ne, hB'sub, hpair⟩ := tri_deg_two_pair (hdeg2 (A ∩ B) heF) hAF Finset.inter_subset_left
      have hBeq : B = B' := (hpair B hBF Finset.inter_subset_right).resolve_left hAB.symm
      have hfilt : F.filter (fun T => A ∩ B ⊆ T) = {A, B} := by
        ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hTF, hs⟩; rw [hBeq]; exact hpair T hTF hs
        · rintro (rfl | rfl); exact ⟨hAF, Finset.inter_subset_left⟩; exact ⟨hBF, Finset.inter_subset_right⟩
      have hSfilt : S.filter (fun T => A ∩ B ⊆ T) = (F.filter (fun T => A ∩ B ⊆ T)).filter (fun T => T ∈ S) := by
        ext T; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hSF h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
      rw [hSfilt, hfilt] at hev
      by_cases hA : A ∈ S <;> by_cases hB : B ∈ S
      · exact ⟨fun _ => hB, fun _ => hA⟩
      · exfalso
        have hc : (({A, B} : Finset (Finset (Fin r))).filter (fun T => T ∈ S)).card = 1 := by
          simp [Finset.filter_insert, Finset.filter_singleton, hA, hB]
        rw [hc] at hev; obtain ⟨m, hm⟩ := hev; omega
      · exfalso
        have hc : (({A, B} : Finset (Finset (Fin r))).filter (fun T => T ∈ S)).card = 1 := by
          simp [Finset.filter_insert, Finset.filter_singleton, hA, hB]
        rw [hc] at hev; obtain ⟨m, hm⟩ := hev; omega
      · exact ⟨fun h => absurd h hA, fun h => absurd h hB⟩
    have hpath_iff : ∀ A B : Finset (Fin r), Relation.ReflTransGen (DualAdj F) A B → (A ∈ S ↔ B ∈ S) := by
      intro A B h
      induction h with
      | refl => exact Iff.rfl
      | @tail B C _ hBC ih => exact ih.trans (hadj_iff B C hBC)
    have hFstar_ne : F_star.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨Ts, hTs_star⟩ := hFstar_ne
    have hTs_F : Ts ∈ F := (Finset.mem_filter.mp hTs_star).1
    have hTs_not_S : Ts ∉ S := fun h => (Finset.mem_filter.mp (hSF0 h)).2 (Finset.mem_filter.mp hTs_star).2
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T hTS
    exact hTs_not_S ((hpath_iff T Ts (hconn T (hSF hTS) Ts hTs_F)).mp hTS)
  have hconn0 : DualConnected F₀ :=
    subdisk_dual_connected (Finset.filter_subset _ F) hF_card hker0 hC0_nd hC0_len hdeg0_bdry hdeg0_int hlink_bdry0
  -- Euler characteristic of F₀
  have hchi0 : (triVerts F₀).card + F₀.card = (triEdges F₀).card + 1 := by
    change r + F.card = (triEdges F).card + 2 at heuler
    rw [hV0_eq, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
    omega
  exact ⟨hF0_ne, fun T hT => hF_card T (Finset.mem_filter.mp hT).1, hC0_nd, hC0_len, hC0_sub_E0,
    hdeg0_bdry, hdeg0_int, hlink_int0, hlink_bdry0, hconn0, hchi0⟩

end OMA.P_mo_97522_R1_H1

theorem OMA.solution : OMA.R_mo_97522_R1.H1 := by
  intro r rays K hfan
  open Classical OMA.S_mo_97522 OMA.R_mo_97522_R1 OMA.P_mo_97522_R1_H1 in
  -- Pick any vertex v₀ from a 3-facet
  obtain ⟨T_ex, _, hT_ex_card⟩ := fan_exists_facet_card_eq hfan
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by omega : 0 < T_ex.card)
  let F := fanTriangles K
  let F_star := F.filter (fun T => v₀ ∈ T)
  let F₀ := F.filter (fun T => v₀ ∉ T)
  obtain ⟨hF_card, hK_eq, hV_eq, _, _, _, hlink_F⟩ := fan_3d_pure_and_euler hfan
  obtain ⟨hlink_c, C₀, hC0_nd, hC0_len, hv0nC0, hC0_nbr, hC0_edge_raw⟩ := fan_3d_link_properties hfan v₀
  have hC0_edge : ∀ a b : Fin r, a ≠ b →
      (({v₀, a, b} : Finset (Fin r)) ∈ F ↔ ({a, b} : Finset (Fin r)) ∈ cycleEdges C₀) := by
    intro a b hab
    rw [pair_mem_cycleEdges_iff, ← hC0_edge_raw a b hab]
    simp only [F, fanTriangles, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hK, hc⟩
      refine ⟨hK, ?_, ?_⟩
      · intro h; subst h
        have hsub : ({v₀, v₀, b} : Finset (Fin r)) = {v₀, b} := by ext z; simp
        rw [hsub, Finset.card_pair hab] at hc; omega
      · intro h; subst h
        have hsub : ({v₀, a, v₀} : Finset (Fin r)) = {v₀, a} := by ext z; simp [or_comm]
        rw [hsub, Finset.card_pair hab.symm] at hc; omega
    · rintro ⟨hK, hva, hvb⟩
      refine ⟨hK, ?_⟩
      rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
      simp [hva, hvb]
  -- 1. Constructible 3 (triComplex F_star) via coneComplex v₀ (linkComplex K v₀)
  have hstar_cone : (coneComplex v₀ (linkComplex K v₀)).faces = (triComplex F_star).faces := by
    ext f
    simp only [coneComplex, linkComplex, triComplex, Set.mem_ofPred]
    constructor
    · rintro ⟨hfne, rfl | ⟨hnv0, _, _, hinsK⟩ | ⟨hv0f, hfer_ne, _, hinsK⟩⟩
      · have hv0V : v₀ ∈ triVerts F := by rw [show triVerts F = Finset.univ from hV_eq]; exact Finset.mem_univ v₀
        obtain ⟨T, hTF, hv0T⟩ := (Finset.mem_filter.mp hv0V).2
        exact ⟨Finset.singleton_nonempty v₀, T, Finset.mem_filter.mpr ⟨hTF, hv0T⟩, Finset.singleton_subset_iff.mpr hv0T⟩
      · have hins_tri : insert v₀ f ∈ (triComplex F).faces := by rw [hK_eq]; exact hinsK
        obtain ⟨_, T, hTF, hsub⟩ := hins_tri
        exact ⟨hfne, T, Finset.mem_filter.mpr ⟨hTF, hsub (Finset.mem_insert_self v₀ f)⟩,
          (Finset.subset_insert v₀ f).trans hsub⟩
      · rw [Finset.insert_erase hv0f] at hinsK
        have hf_tri : f ∈ (triComplex F).faces := by rw [hK_eq]; exact hinsK
        obtain ⟨_, T, hTF, hsub⟩ := hf_tri
        exact ⟨hfne, T, Finset.mem_filter.mpr ⟨hTF, hsub hv0f⟩, hsub⟩
    · rintro ⟨hfne, T, hTFstar, hfT⟩
      obtain ⟨hTF, hv0T⟩ := Finset.mem_filter.mp hTFstar
      have hTK : T ∈ K.faces := (Finset.mem_filter.mp hTF).2.1
      refine ⟨hfne, ?_⟩
      by_cases hv0f : v₀ ∈ f
      · by_cases hfs : f = {v₀}
        · exact Or.inl hfs
        · right; right
          have hfer_ne : (f.erase v₀).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            apply hfs; ext z; simp only [Finset.mem_singleton]
            refine ⟨fun hz => ?_, fun hz => by rwa [hz]⟩
            by_contra hzv0
            have : z ∈ f.erase v₀ := Finset.mem_erase.mpr ⟨hzv0, hz⟩
            rw [hemp] at this; exact Finset.notMem_empty z this
          refine ⟨hv0f, hfer_ne, Finset.notMem_erase v₀ f, ?_⟩
          rw [Finset.insert_erase hv0f]
          exact (K.isRelLowerSet_faces hTK).2 hfT hfne
      · right; left
        refine ⟨hv0f, hfne, hv0f, ?_⟩
        exact (K.isRelLowerSet_faces hTK).2 (Finset.insert_subset_iff.mpr ⟨hv0T, hfT⟩) (Finset.insert_nonempty v₀ f)
  have hstar_c : Constructible 3 (triComplex F_star) :=
    constructible_congr rfl hstar_cone
      (constructible_cone v₀ (fun f hf => hf.2.1) hlink_c)
  -- 2. Constructible 3 (triComplex F₀) via isDisk_constructible!
  have hd0 : IsDisk F₀ C₀ :=
    fan_3d_star_removal_disk hfan v₀ hC0_nd hC0_len hv0nC0 hC0_nbr hC0_edge
  have h0_c : Constructible 3 (triComplex F₀) :=
    isDisk_constructible F₀.card F₀ C₀ rfl hd0
  -- 3. Intersection (triComplex F_star ⊓ triComplex F₀) = linkComplex K v₀ (Constructible 2)
  have hinf_eq : (linkComplex K v₀).faces = (triComplex F_star ⊓ triComplex F₀).faces := by
    change (linkComplex K v₀).faces = (triComplex F_star).faces ∩ (triComplex F₀).faces
    ext f
    simp only [linkComplex, triComplex, Set.mem_inter_iff, Set.mem_ofPred]
    constructor
    · rintro ⟨hfne, hv0f, hinsK⟩
      have hins_tri : insert v₀ f ∈ (triComplex F).faces := by rw [hK_eq]; exact hinsK
      obtain ⟨_, T₁, hT1F, hsub1⟩ := hins_tri
      refine ⟨⟨hfne, T₁, Finset.mem_filter.mpr ⟨hT1F, hsub1 (Finset.mem_insert_self v₀ f)⟩,
        (Finset.subset_insert v₀ f).trans hsub1⟩, ⟨hfne, ?_⟩⟩
      have hcard_le : (insert v₀ f).card ≤ 3 := fan_face_card_le hfan (Set.mem_insert_of_mem ∅ hinsK)
      rw [Finset.card_insert_of_notMem hv0f] at hcard_le
      have hfpos : 1 ≤ f.card := Finset.card_pos.mpr hfne
      have hcases : f.card = 1 ∨ f.card = 2 := by omega
      rcases hcases with hc1 | hc2
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
        have huC0 : u ∈ C₀ := (hC0_nbr u).mpr ⟨fun h => hv0f (by simp [h]), hinsK⟩
        obtain ⟨k, hk, hku⟩ := List.getElem_of_mem huC0
        have he_ce : ({C₀[k]'hk, C₀[(k + 1) % C₀.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin r)) ∈ cycleEdges C₀ :=
          mem_cycleEdges_iff.mpr ⟨⟨k, hk⟩, rfl⟩
        obtain ⟨_, T₂, hT2F0, heT2⟩ := (Finset.mem_filter.mp (hd0.hC_sub he_ce)).2
        exact ⟨T₂, hT2F0, Finset.singleton_subset_iff.mpr (heT2 (by rw [← hku]; simp))⟩
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
        have hTF : ({v₀, a, b} : Finset (Fin r)) ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hinsK, by
            rw [Finset.card_insert_of_notMem hv0f, Finset.card_pair hab]⟩
        have he_ce : ({a, b} : Finset (Fin r)) ∈ cycleEdges C₀ := (hC0_edge a b hab).mp hTF
        obtain ⟨_, T₂, hT2F0, heT2⟩ := (Finset.mem_filter.mp (hd0.hC_sub he_ce)).2
        exact ⟨T₂, hT2F0, heT2⟩
    · rintro ⟨⟨hfne, T₁, hT1star, hf1⟩, ⟨_, T₂, hT2F0, hf2⟩⟩
      obtain ⟨hT1F, hv0T1⟩ := Finset.mem_filter.mp hT1star
      have hv0f : v₀ ∉ f := fun h => (Finset.mem_filter.mp hT2F0).2 (hf2 h)
      have hT1K : T₁ ∈ K.faces := (Finset.mem_filter.mp hT1F).2.1
      exact ⟨hfne, hv0f, (K.isRelLowerSet_faces hT1K).2
        (Finset.insert_subset_iff.mpr ⟨hv0T1, hf1⟩) (Finset.insert_nonempty v₀ f)⟩
  have hinf_c : Constructible 2 (triComplex F_star ⊓ triComplex F₀) :=
    constructible_congr rfl hinf_eq hlink_c
  -- 4. Union (triComplex F_star ⊔ triComplex F₀) = K!
  have hsup_eq : (triComplex F_star ⊔ triComplex F₀).faces = K.toPreAbstractSimplicialComplex.faces := by
    change (triComplex F_star).faces ∪ (triComplex F₀).faces = K.faces
    rw [← hK_eq]
    ext f
    simp only [triComplex, Set.mem_union, Set.mem_ofPred]
    constructor
    · rintro (⟨hfne, T, hT, hfT⟩ | ⟨hfne, T, hT, hfT⟩)
      · exact ⟨hfne, T, (Finset.mem_filter.mp hT).1, hfT⟩
      · exact ⟨hfne, T, (Finset.mem_filter.mp hT).1, hfT⟩
    · rintro ⟨hfne, T, hTF, hfT⟩
      by_cases hv0T : v₀ ∈ T
      · exact Or.inl ⟨hfne, T, Finset.mem_filter.mpr ⟨hTF, hv0T⟩, hfT⟩
      · exact Or.inr ⟨hfne, T, Finset.mem_filter.mpr ⟨hTF, hv0T⟩, hfT⟩
  exact constructible_congr rfl hsup_eq (Constructible.union hstar_c h0_c hinf_c)
