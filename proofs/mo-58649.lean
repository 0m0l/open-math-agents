import OMAStatements.S_mo_58649
import Mathlib

open FirstOrder
open OMA.S_mo_58649

open FirstOrder.Language.Structure

section Amalg

variable {L : Language} {M : Type*} [L.Structure M] (A B C : L.Substructure M)

/-- The disjoint amalgam: B together with the elements of C outside A. -/
abbrev Amalg := B ⊕ {c : C // (c : M) ∉ A}

variable {A B C}

open Classical in
noncomputable def gmap (hB : A ≤ B) : C → Amalg A B C := fun c =>
  if h : (c : M) ∈ A then Sum.inl ⟨c, hB h⟩ else Sum.inr ⟨c, h⟩

theorem gmap_injective (hB : A ≤ B) : Function.Injective (gmap (C := C) hB) := by
  intro c c' hcc
  unfold gmap at hcc
  by_cases h : (c : M) ∈ A <;> by_cases h' : (c' : M) ∈ A
  · rw [dif_pos h, dif_pos h'] at hcc
    exact Subtype.ext (congrArg (fun x : B => (x : M)) (Sum.inl_injective hcc))
  · rw [dif_pos h, dif_neg h'] at hcc
    exact absurd hcc Sum.inl_ne_inr
  · rw [dif_neg h, dif_pos h'] at hcc
    exact absurd hcc Sum.inr_ne_inl
  · rw [dif_neg h, dif_neg h'] at hcc
    exact congrArg Subtype.val (Sum.inr_injective hcc)

open Classical in
noncomputable def amalgStructure (hB : A ≤ B) : L.Structure (Amalg A B C) where
  funMap {n} φ xs :=
    if h : ∀ i, ∃ b : B, xs i = Sum.inl b then Sum.inl (funMap φ (fun i => (h i).choose))
    else if h' : ∀ i, ∃ c : C, xs i = gmap hB c then gmap hB (funMap φ (fun i => (h' i).choose))
    else xs (not_forall.1 h).choose
  RelMap {n} r xs :=
    if h : ∀ i, ∃ b : B, xs i = Sum.inl b then RelMap r (fun i => (h i).choose)
    else if h' : ∀ i, ∃ c : C, xs i = gmap hB c then RelMap r (fun i => (h' i).choose)
    else False

end Amalg

theorem OMA.solution : type_of% @OMA.S_mo_58649.main := by
  intro L M _ A B C hB hC
  classical
  letI : L.Structure (Amalg A B C) := amalgStructure hB
  have hfun : ∀ {n} (φ : L.Functions n) (xs : Fin n → Amalg A B C), funMap φ xs =
      (if h : ∀ i, ∃ b : B, xs i = Sum.inl b then Sum.inl (funMap φ (fun i => (h i).choose))
      else if h' : ∀ i, ∃ c : C, xs i = gmap hB c then gmap hB (funMap φ (fun i => (h' i).choose))
      else xs (not_forall.1 h).choose) := fun _ _ => rfl
  have hrel : ∀ {n} (r : L.Relations n) (xs : Fin n → Amalg A B C), RelMap r xs ↔
      (if h : ∀ i, ∃ b : B, xs i = Sum.inl b then RelMap r (fun i => (h i).choose)
      else if h' : ∀ i, ∃ c : C, xs i = gmap hB c then RelMap r (fun i => (h' i).choose)
      else False) := fun _ _ => Iff.rfl
  -- the embedding of B
  have chooseB : ∀ {n} (x : Fin n → B) (h : ∀ i, ∃ b : B, (Sum.inl (x i) : Amalg A B C) = Sum.inl b),
      (fun i => (h i).choose) = x := by
    intro n x h
    funext i
    exact (Sum.inl_injective (h i).choose_spec).symm
  let f : L.Embedding B (Amalg A B C) :=
    { toFun := Sum.inl
      inj' := Sum.inl_injective
      map_fun' := by
        intro n φ x
        rw [hfun]
        have h : ∀ i, ∃ b : B, (Sum.inl ∘ x) i = (Sum.inl b : Amalg A B C) := fun i => ⟨x i, rfl⟩
        rw [dif_pos h, chooseB x h]
      map_rel' := by
        intro n r x
        rw [hrel]
        have h : ∀ i, ∃ b : B, (Sum.inl ∘ x) i = (Sum.inl b : Amalg A B C) := fun i => ⟨x i, rfl⟩
        rw [dif_pos h, chooseB x h] }
  let g : L.Embedding C (Amalg A B C) :=
    { toFun := gmap hB
      inj' := gmap_injective hB
      map_fun' := by
        intro n φ x
        rw [hfun]
        by_cases h : ∀ i, ∃ b : B, (gmap hB ∘ x) i = (Sum.inl b : Amalg A B C)
        · rw [dif_pos h]
          have hA : ∀ i, ((x i : C) : M) ∈ A := by
            intro i
            obtain ⟨b, hb⟩ := h i
            by_contra hn
            simp [gmap, hn] at hb
          have hval : ∀ i, ((h i).choose : M) = (x i : M) := by
            intro i
            have hs := (h i).choose_spec
            change gmap hB (x i) = _ at hs
            have hg : gmap hB (x i) = Sum.inl ⟨(x i : M), hB (hA i)⟩ := by
              unfold gmap; rw [dif_pos (hA i)]
            rw [hg] at hs
            have := Sum.inl_injective hs
            calc (((h i).choose : B) : M) = ((⟨(x i : M), hB (hA i)⟩ : B) : M) := by rw [this]
              _ = (x i : M) := rfl
          have hmem : ((funMap φ x : C) : M) ∈ A := by
            change funMap φ (fun i => ((x i : C) : M)) ∈ A
            exact A.fun_mem φ _ hA
          simp only [gmap, hmem, dite_true, Sum.inl.injEq]
          apply Subtype.ext
          change funMap φ (fun i => ((x i : C) : M)) = funMap φ (fun i => (((h i).choose : B) : M))
          simp only [hval]
        · rw [dif_neg h]
          have h' : ∀ i, ∃ c : C, (gmap hB ∘ x) i = gmap hB c := fun i => ⟨x i, rfl⟩
          rw [dif_pos h']
          congr 2
          funext i
          exact gmap_injective hB (h' i).choose_spec
      map_rel' := by
        intro n r x
        rw [hrel]
        by_cases h : ∀ i, ∃ b : B, (gmap hB ∘ x) i = (Sum.inl b : Amalg A B C)
        · rw [dif_pos h]
          have hA : ∀ i, ((x i : C) : M) ∈ A := by
            intro i
            obtain ⟨b, hb⟩ := h i
            by_contra hn
            simp [gmap, hn] at hb
          have hval : ∀ i, ((h i).choose : M) = (x i : M) := by
            intro i
            have hs := (h i).choose_spec
            change gmap hB (x i) = _ at hs
            have hg : gmap hB (x i) = Sum.inl ⟨(x i : M), hB (hA i)⟩ := by
              unfold gmap; rw [dif_pos (hA i)]
            rw [hg] at hs
            have := Sum.inl_injective hs
            calc (((h i).choose : B) : M) = ((⟨(x i : M), hB (hA i)⟩ : B) : M) := by rw [this]
              _ = (x i : M) := rfl
          change RelMap r (fun i => (((h i).choose : B) : M)) ↔ RelMap r (fun i => ((x i : C) : M))
          simp only [hval]
        · rw [dif_neg h]
          have h' : ∀ i, ∃ c : C, (gmap hB ∘ x) i = gmap hB c := fun i => ⟨x i, rfl⟩
          rw [dif_pos h']
          have : (fun i => (h' i).choose) = x := by
            funext i
            exact (gmap_injective hB (h' i).choose_spec).symm
          rw [this] }
  have hagree : ∀ x : A, f (Language.Substructure.inclusion hB x) = g (Language.Substructure.inclusion hC x) := by
    intro x
    change (Sum.inl _ : Amalg A B C) = gmap hB _
    simp only [gmap]
    rw [dif_pos (by exact x.2)]
    rfl
  refine ⟨Amalg A B C, inferInstance, f, g, hagree, ?_⟩
  ext n
  constructor
  · rintro ⟨⟨b, rfl⟩, ⟨c, hc⟩⟩
    change gmap hB c = Sum.inl b at hc
    by_cases hcA : (c : M) ∈ A
    · refine ⟨⟨c, hcA⟩, ?_⟩
      change Sum.inl _ = Sum.inl b
      simp only [gmap, hcA, dite_true] at hc
      rw [← hc]
      rfl
    · simp [gmap, hcA] at hc
  · rintro ⟨a, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, (hagree a).symm⟩⟩
