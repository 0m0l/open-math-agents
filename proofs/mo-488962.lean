import OMAStatements.S_mo_488962
import Mathlib

/-!
Solution to MathOverflow 488962 (Bijective voxel surface compression):
We prove `surface` is idempotent (`g ∈ Set.range surface ↔ surface g = g`) and partition
the `4 × 4 × 4` grid into `8` interior core voxels, `24` face-center boundary voxels, and
`32` edge/corner boundary voxels. Every boundary voxel is always visible when solid, the
`32` edge/corner voxels contribute `2^32`, and for each of the `2^8 = 256` core patterns `p`,
fiber-partitioning the `24` face-center bits by their nearest active core voxel along each
ray gives an explicit product formula summing to `15023027536701423616`.
-/

section Proof

open OMA.S_mo_488962

private lemma surface_apply_eq_true (f : Filling) (x : Voxel) :
    surface f x = true ↔ (f x = true ∧ ∃ i high, Clear f x i high) := by
  unfold surface
  simp

private lemma surface_apply_eq_false_of_false {f : Filling} {x : Voxel} (hx : f x = false) :
    surface f x = false := by
  by_contra h
  have ht : surface f x = true := Bool.eq_true_of_not_eq_false h
  rw [surface_apply_eq_true, hx] at ht
  exact Bool.false_ne_true ht.1

private lemma mem_range_surface_iff (g : Filling) :
    g ∈ Set.range surface ↔ surface g = g := by
  constructor
  · rintro ⟨f, rfl⟩
    funext x
    cases hgx : surface f x
    · exact surface_apply_eq_false_of_false hgx
    · obtain ⟨_, i, high, hclear⟩ := (surface_apply_eq_true f x).mp hgx
      exact (surface_apply_eq_true (surface f) x).mpr
        ⟨hgx, i, high, fun a ha => surface_apply_eq_false_of_false (hclear a ha)⟩
  · intro hg
    exact ⟨g, hg⟩

private def bndCount (x : Voxel) : ℕ :=
  (Finset.univ.filter fun i : Fin 3 => x i = 0 ∨ x i = 3).card

-- Explicit compact index types: Core has 8 elements, Face has 24 elements!
private abbrev CoreIdx := Bool × Bool × Bool
private abbrev FaceIdx := Fin 3 × Bool × Bool × Bool
private abbrev Rest := {x : Voxel // 2 ≤ bndCount x}

private def bitToCore (b : Bool) : Fin 4 := if b then 2 else 1
private def bitToBnd (b : Bool) : Fin 4 := if b then 3 else 0

private def coreToVoxel (c : CoreIdx) : Voxel
  | 0 => bitToCore c.1
  | 1 => bitToCore c.2.1
  | 2 => bitToCore c.2.2

private def faceToVoxel (f : FaceIdx) : Voxel :=
  match f.1 with
  | 0 => ![bitToBnd f.2.1, bitToCore f.2.2.1, bitToCore f.2.2.2]
  | 1 => ![bitToCore f.2.2.1, bitToBnd f.2.1, bitToCore f.2.2.2]
  | 2 => ![bitToCore f.2.2.1, bitToCore f.2.2.2, bitToBnd f.2.1]

private def voxelClass (x : Voxel) : CoreIdx ⊕ FaceIdx ⊕ Rest :=
  if h0 : bndCount x = 0 then
    Sum.inl (decide (x 0 = 2), decide (x 1 = 2), decide (x 2 = 2))
  else if h1 : bndCount x = 1 then
    if hx0 : x 0 = 0 ∨ x 0 = 3 then
      Sum.inr (Sum.inl (0, decide (x 0 = 3), decide (x 1 = 2), decide (x 2 = 2)))
    else if hx1 : x 1 = 0 ∨ x 1 = 3 then
      Sum.inr (Sum.inl (1, decide (x 1 = 3), decide (x 0 = 2), decide (x 2 = 2)))
    else
      Sum.inr (Sum.inl (2, decide (x 2 = 3), decide (x 0 = 2), decide (x 1 = 2)))
  else
    Sum.inr (Sum.inr ⟨x, by omega⟩)

private def classToVoxel : CoreIdx ⊕ FaceIdx ⊕ Rest → Voxel
  | Sum.inl c => coreToVoxel c
  | Sum.inr (Sum.inl f) => faceToVoxel f
  | Sum.inr (Sum.inr r) => r.1

private lemma classToVoxel_voxelClass : ∀ x : Voxel, classToVoxel (voxelClass x) = x := by decide
private lemma voxelClass_coreToVoxel : ∀ c : CoreIdx, voxelClass (coreToVoxel c) = Sum.inl c := by
  decide
private lemma voxelClass_faceToVoxel :
    ∀ f : FaceIdx, voxelClass (faceToVoxel f) = Sum.inr (Sum.inl f) := by decide
private lemma voxelClass_rest : ∀ r : Rest, voxelClass r.1 = Sum.inr (Sum.inr r) := by
  intro ⟨x, hx⟩
  have h0 : bndCount x ≠ 0 := by omega
  have h1 : bndCount x ≠ 1 := by omega
  simp [voxelClass, h0, h1]

private def voxelEquiv : (CoreIdx ⊕ FaceIdx ⊕ Rest) ≃ Voxel where
  toFun := classToVoxel
  invFun := voxelClass
  left_inv y := by
    rcases y with c | f | r
    · exact voxelClass_coreToVoxel c
    · exact voxelClass_faceToVoxel f
    · exact voxelClass_rest r
  right_inv := classToVoxel_voxelClass

private def mkFilling (p : CoreIdx → Bool) (b : FaceIdx → Bool) (r : Rest → Bool) : Filling :=
  fun x =>
    match voxelClass x with
    | Sum.inl c => p c
    | Sum.inr (Sum.inl f) => b f
    | Sum.inr (Sum.inr z) => r z

private def fillingEquiv : ((CoreIdx → Bool) × (FaceIdx → Bool) × (Rest → Bool)) ≃ Filling where
  toFun q := mkFilling q.1 q.2.1 q.2.2
  invFun g := (fun c => g (coreToVoxel c), fun f => g (faceToVoxel f), fun r => g r.1)
  left_inv := by
    rintro ⟨p, b, r⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext c; simp [mkFilling, voxelClass_coreToVoxel]
    · funext f; simp [mkFilling, voxelClass_faceToVoxel]
    · funext r'; simp [mkFilling, voxelClass_rest]
  right_inv g := by
    funext x
    have hx := classToVoxel_voxelClass x
    dsimp [mkFilling]
    revert hx
    cases voxelClass x with
    | inl c => intro hx; exact congrArg g hx
    | inr s =>
      cases s with
      | inl f => intro hx; exact congrArg g hx
      | inr z => intro hx; exact congrArg g hx

private lemma boundary_has_clear (g : Filling) (x : Voxel) (hx : bndCount x ≠ 0) :
    ∃ i high, Clear g x i high := by
  have hne : (Finset.univ.filter fun i : Fin 3 => x i = 0 ∨ x i = 3).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero hx)
  obtain ⟨i, hi⟩ := hne
  rcases (Finset.mem_filter.mp hi).2 with h0 | h3
  · refine ⟨i, false, fun a ha => ?_⟩
    rw [if_neg Bool.false_ne_true, h0] at ha
    exact absurd ha (Nat.not_lt_zero a.val)
  · refine ⟨i, true, fun a ha => ?_⟩
    rw [if_pos rfl, h3] at ha
    exact absurd a.isLt (not_lt.mpr ha)

private def nearFace (f : FaceIdx) : CoreIdx :=
  match f.1 with
  | 0 => (f.2.1, f.2.2.1, f.2.2.2)
  | 1 => (f.2.2.1, f.2.1, f.2.2.2)
  | 2 => (f.2.2.1, f.2.2.2, f.2.1)

private def farFace (f : FaceIdx) : CoreIdx :=
  match f.1 with
  | 0 => (!f.2.1, f.2.2.1, f.2.2.2)
  | 1 => (f.2.2.1, !f.2.1, f.2.2.2)
  | 2 => (f.2.2.1, f.2.2.2, !f.2.1)

private def assign (p : CoreIdx → Bool) (f : FaceIdx) : Option CoreIdx :=
  if p (nearFace f) then some (nearFace f)
  else if p (farFace f) then some (farFace f)
  else none

private def rayEnd (c : CoreIdx) (i : Fin 3) (high : Bool) : FaceIdx :=
  match i with
  | 0 => (0, high, c.2.1, c.2.2)
  | 1 => (1, high, c.1, c.2.2)
  | 2 => (2, high, c.1, c.2.1)

private lemma nearFace_ne_farFace : ∀ f : FaceIdx, nearFace f ≠ farFace f := by decide
private lemma face_eq_rayEnd_near : ∀ f : FaceIdx, ∃ i high, rayEnd (nearFace f) i high = f := by
  decide
private lemma face_eq_rayEnd_far : ∀ f : FaceIdx, ∃ i high, rayEnd (farFace f) i high = f := by
  decide
private lemma rayEnd_voxel : ∀ (c : CoreIdx) (i : Fin 3) (high : Bool),
    Function.update (coreToVoxel c) i (if high then 3 else 0) = faceToVoxel (rayEnd c i high) := by
  decide

private lemma ray_cases : ∀ (c : CoreIdx) (i : Fin 3) (high : Bool),
    (nearFace (rayEnd c i high) = c ∧
      ∀ a : Fin 4,
        (if high then coreToVoxel c i < a else a < coreToVoxel c i) ↔
          a = (if high then 3 else 0)) ∨
    (farFace (rayEnd c i high) = c ∧
      Function.update (coreToVoxel c) i (coreToVoxel (nearFace (rayEnd c i high)) i) =
        coreToVoxel (nearFace (rayEnd c i high)) ∧
      ∀ a : Fin 4,
        (if high then coreToVoxel c i < a else a < coreToVoxel c i) ↔
          (Function.update (coreToVoxel c) i a = coreToVoxel (nearFace (rayEnd c i high)) ∨
            a = (if high then 3 else 0))) := by decide

private lemma clear_mkFilling_iff (p : CoreIdx → Bool) (b : FaceIdx → Bool) (r : Rest → Bool)
    (c : CoreIdx) (hc : p c = true) (i : Fin 3) (high : Bool) :
    Clear (mkFilling p b r) (coreToVoxel c) i high ↔
      (assign p (rayEnd c i high) = some c ∧ b (rayEnd c i high) = false) := by
  have hmk_face : ∀ f : FaceIdx, mkFilling p b r (faceToVoxel f) = b f := by
    intro f; simp [mkFilling, voxelClass_faceToVoxel]
  have hmk_core : ∀ c' : CoreIdx, mkFilling p b r (coreToVoxel c') = p c' := by
    intro c'; simp [mkFilling, voxelClass_coreToVoxel]
  rcases ray_cases c i high with ⟨hnear, ha_iff⟩ | ⟨hfar, hmid_eq, ha_iff⟩
  · have hass : assign p (rayEnd c i high) = some c := by simp [assign, hnear, hc]
    constructor
    · intro hcl
      refine ⟨hass, ?_⟩
      have h1 := hcl (if high then 3 else 0) ((ha_iff _).mpr rfl)
      rwa [rayEnd_voxel, hmk_face] at h1
    · rintro ⟨_, hbf⟩ a ha
      rw [(ha_iff a).mp ha, rayEnd_voxel, hmk_face]
      exact hbf
  · constructor
    · intro hcl
      have hnear_false : p (nearFace (rayEnd c i high)) = false := by
        have ha := (ha_iff (coreToVoxel (nearFace (rayEnd c i high)) i)).mpr (Or.inl hmid_eq)
        have h1 := hcl _ ha
        rwa [hmid_eq, hmk_core] at h1
      have hbf : b (rayEnd c i high) = false := by
        have h1 := hcl (if high then 3 else 0) ((ha_iff _).mpr (Or.inr rfl))
        rwa [rayEnd_voxel, hmk_face] at h1
      refine ⟨?_, hbf⟩
      simp [assign, hnear_false, hfar, hc]
    · rintro ⟨hass, hbf⟩ a ha
      have hnear_false : p (nearFace (rayEnd c i high)) = false := by
        by_cases hn : p (nearFace (rayEnd c i high)) = true
        · simp [assign, hn] at hass
          exact absurd (hass.trans hfar.symm) (nearFace_ne_farFace _)
        · exact Bool.eq_false_iff.mpr hn
      rcases (ha_iff a).mp ha with hmid | hend
      · rw [hmid, hmk_core, hnear_false]
      · rw [hend, rayEnd_voxel, hmk_face, hbf]

private def ValidFace (p : CoreIdx → Bool) (b : FaceIdx → Bool) : Prop :=
  ∀ c : CoreIdx, p c = true → ∃ f : FaceIdx, assign p f = some c ∧ b f = false

private lemma bndCount_coreToVoxel : ∀ c : CoreIdx, bndCount (coreToVoxel c) = 0 := by decide

private lemma surface_mkFilling_eq_iff (p : CoreIdx → Bool) (b : FaceIdx → Bool) (r : Rest → Bool) :
    surface (mkFilling p b r) = mkFilling p b r ↔ ValidFace p b := by
  constructor
  · intro hg c hc
    have hgc : mkFilling p b r (coreToVoxel c) = true := by
      simp [mkFilling, voxelClass_coreToVoxel, hc]
    have hsurf : surface (mkFilling p b r) (coreToVoxel c) = true := by rw [hg, hgc]
    obtain ⟨_, i, high, hcl⟩ := (surface_apply_eq_true _ _).mp hsurf
    exact ⟨rayEnd c i high, (clear_mkFilling_iff p b r c hc i high).mp hcl⟩
  · intro hval
    funext x
    by_cases h0 : bndCount x = 0
    · have hclass : ∃ c : CoreIdx, voxelClass x = Sum.inl c ∧ x = coreToVoxel c := by
        refine ⟨(decide (x 0 = 2), decide (x 1 = 2), decide (x 2 = 2)), ?_, ?_⟩
        · simp [voxelClass, h0]
        · have hx := (classToVoxel_voxelClass x).symm
          simpa [voxelClass, h0, classToVoxel] using hx
      obtain ⟨c, _, rfl⟩ := hclass
      have hgc : mkFilling p b r (coreToVoxel c) = p c := by
        simp [mkFilling, voxelClass_coreToVoxel]
      cases hpc : p c
      · exact (surface_apply_eq_false_of_false (hgc.trans hpc)).trans (hgc.trans hpc).symm
      · obtain ⟨f, hass, hbf⟩ := hval c hpc
        have hex : ∃ i high, rayEnd c i high = f := by
          by_cases hn : p (nearFace f) = true
          · simp [assign, hn] at hass
            rw [← hass]
            exact face_eq_rayEnd_near f
          · have hfn : p (nearFace f) = false := Bool.eq_false_iff.mpr hn
            by_cases hf : p (farFace f) = true
            · simp [assign, hfn, hf] at hass
              rw [← hass]
              exact face_eq_rayEnd_far f
            · have hff : p (farFace f) = false := Bool.eq_false_iff.mpr hf
              simp [assign, hfn, hff] at hass
        obtain ⟨i, high, rfl⟩ := hex
        have hcl : Clear (mkFilling p b r) (coreToVoxel c) i high :=
          (clear_mkFilling_iff p b r c hpc i high).mpr ⟨hass, hbf⟩
        have hs : surface (mkFilling p b r) (coreToVoxel c) = true :=
          (surface_apply_eq_true _ _).mpr ⟨hgc.trans hpc, i, high, hcl⟩
        exact hs.trans (hgc.trans hpc).symm
    · cases hgx : mkFilling p b r x
      · exact surface_apply_eq_false_of_false hgx
      · exact (surface_apply_eq_true _ _).mpr ⟨hgx, boundary_has_clear _ x h0⟩

private def piFiberEquiv (p : CoreIdx → Bool) :
    ((o : Option CoreIdx) → ({f : FaceIdx // assign p f = o} → Bool)) ≃ (FaceIdx → Bool) where
  toFun B f := B (assign p f) ⟨f, rfl⟩
  invFun b o f := b f.1
  left_inv B := by
    funext o ⟨f, hf⟩
    subst hf
    rfl
  right_inv _ := rfl

private def FiberPred (p : CoreIdx → Bool) :
    (o : Option CoreIdx) → ({f : FaceIdx // assign p f = o} → Bool) → Prop
  | none, _ => True
  | some c, β => p c = true → β ≠ fun _ => true

private instance (p : CoreIdx → Bool) (o : Option CoreIdx) :
    DecidablePred (FiberPred p o) := by
  intro β
  cases o with
  | none => exact isTrue trivial
  | some c => dsimp [FiberPred]; infer_instance

private instance (p : CoreIdx → Bool) : DecidablePred (ValidFace p) := by
  intro b; unfold ValidFace; infer_instance

private lemma piFiberEquiv_apply_eq (p : CoreIdx → Bool)
    (B : (o : Option CoreIdx) → ({f : FaceIdx // assign p f = o} → Bool))
    (f : FaceIdx) (o : Option CoreIdx) (ho : assign p f = o) :
    piFiberEquiv p B f = B o ⟨f, ho⟩ := by
  subst ho; rfl

private lemma fiberPred_iff (p : CoreIdx → Bool)
    (B : (o : Option CoreIdx) → ({f : FaceIdx // assign p f = o} → Bool)) :
    (∀ o, FiberPred p o (B o)) ↔ ValidFace p (piFiberEquiv p B) := by
  constructor
  · intro hB c hc
    have hne : B (some c) ≠ fun _ => true := hB (some c) hc
    have hex : ∃ f : {f : FaceIdx // assign p f = some c}, B (some c) f = false := by
      by_contra hall
      apply hne
      funext f
      cases hbf : B (some c) f
      · exact False.elim (hall ⟨f, hbf⟩)
      · rfl
    obtain ⟨⟨f, hf⟩, hbf⟩ := hex
    exact ⟨f, hf, (piFiberEquiv_apply_eq p B f (some c) hf).trans hbf⟩
  · intro hval o
    cases o with
    | none => trivial
    | some c =>
      intro hc hconst
      obtain ⟨f, hf, hbf⟩ := hval c hc
      have h1 := (piFiberEquiv_apply_eq p B f (some c) hf).symm.trans hbf
      have ht : B (some c) ⟨f, hf⟩ = true := congrFun hconst ⟨f, hf⟩
      exact Bool.false_ne_true (h1.symm.trans ht)

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    Fintype.card {a : α // a ≠ a₀} = Fintype.card α - 1 := by
  have heq : {a : α // a ≠ a₀} ≃ ↑(Finset.univ.erase a₀) :=
    Equiv.subtypeEquivRight fun a => by simp
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ a₀),
    Finset.card_univ]

private lemma card_validFace (p : CoreIdx → Bool) :
    Fintype.card {b : FaceIdx → Bool // ValidFace p b} =
      (2 ^ (Finset.univ.filter fun f : FaceIdx => assign p f = none).card) *
        ∏ c : CoreIdx,
          if p c = true then
            2 ^ (Finset.univ.filter fun f : FaceIdx => assign p f = some c).card - 1
          else
            2 ^ (Finset.univ.filter fun f : FaceIdx => assign p f = some c).card := by
  have e1 : {b : FaceIdx → Bool // ValidFace p b} ≃
      {B : (o : Option CoreIdx) → ({f : FaceIdx // assign p f = o} → Bool) //
        ∀ o, FiberPred p o (B o)} :=
    Equiv.subtypeEquiv (piFiberEquiv p).symm fun b => by
      rw [fiberPred_iff, (piFiberEquiv p).apply_symm_apply]
  have e2 := e1.trans Equiv.subtypePiEquivPi
  rw [Fintype.card_congr e2, Fintype.card_pi, Fintype.prod_option]
  congr 1
  · have enone : {β : {f : FaceIdx // assign p f = none} → Bool // FiberPred p none β} ≃
        ({f : FaceIdx // assign p f = none} → Bool) :=
      Equiv.subtypeUnivEquiv fun _ => trivial
    rw [Fintype.card_congr enone, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
  · refine Finset.prod_congr rfl fun c _ => ?_
    by_cases hc : p c = true
    · rw [if_pos hc]
      have esome : {β : {f : FaceIdx // assign p f = some c} → Bool // FiberPred p (some c) β} ≃
          {β : {f : FaceIdx // assign p f = some c} → Bool // β ≠ fun _ => true} :=
        Equiv.subtypeEquivRight fun β => by simp [FiberPred, hc]
      rw [Fintype.card_congr esome, card_subtype_ne, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_subtype]
    · rw [if_neg hc]
      have esome : {β : {f : FaceIdx // assign p f = some c} → Bool // FiberPred p (some c) β} ≃
          ({f : FaceIdx // assign p f = some c} → Bool) :=
        Equiv.subtypeUnivEquiv fun β h => absurd h hc
      rw [Fintype.card_congr esome, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]

set_option maxRecDepth 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_488962.main := by
  classical
  have erange : Set.range surface ≃ {g : Filling // surface g = g} :=
    Equiv.subtypeEquivRight mem_range_surface_iff
  have efill : {g : Filling // surface g = g} ≃
      {q : (CoreIdx → Bool) × (FaceIdx → Bool) × (Rest → Bool) // ValidFace q.1 q.2.1} :=
    Equiv.subtypeEquiv fillingEquiv.symm fun g => by
      have h := surface_mkFilling_eq_iff (fillingEquiv.symm g).1
        (fillingEquiv.symm g).2.1 (fillingEquiv.symm g).2.2
      have hmk : mkFilling (fillingEquiv.symm g).1
          (fillingEquiv.symm g).2.1 (fillingEquiv.symm g).2.2 = g :=
        fillingEquiv.apply_symm_apply g
      simpa [hmk] using h
  have esplit : {q : (CoreIdx → Bool) × (FaceIdx → Bool) × (Rest → Bool) // ValidFace q.1 q.2.1} ≃
      ((Σ p : CoreIdx → Bool, {b : FaceIdx → Bool // ValidFace p b}) × (Rest → Bool)) :=
    { toFun := fun ⟨⟨p, b, r⟩, hb⟩ => (⟨p, ⟨b, hb⟩⟩, r)
      invFun := fun ⟨⟨p, ⟨b, hb⟩⟩, r⟩ => ⟨(p, b, r), hb⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (erange.trans (efill.trans esplit)),
    Fintype.card_prod, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool]
  have hrest : Fintype.card Rest = 32 := by decide
  rw [hrest]
  simp_rw [card_validFace]
  decide

end Proof
