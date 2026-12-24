import OMAStatements.S_mo_488374
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_488374

theorem OMA.amb488374_elim_base (φ₀ : ExtForm) (hφ : IsBase φ₀) :
    ∀ ψ : ExtForm, IsBase (elimDef φ₀ ψ) := by
  intro ψ
  induction ψ with
  | atom n => trivial
  | defRel => exact hφ
  | neg α ih => exact ih
  | imp α β ih1 ih2 => exact ⟨ih1, ih2⟩
  | quant α ih => exact ih

theorem OMA.amb488374_elim_id (φ₀ : ExtForm) :
    ∀ ψ : ExtForm, IsBase ψ → elimDef φ₀ ψ = ψ := by
  intro ψ
  induction ψ with
  | atom n => intro _; rfl
  | defRel => intro h; exact h.elim
  | neg α ih => intro h; show ExtForm.neg _ = _; rw [ih h]
  | imp α β ih1 ih2 => intro h; show ExtForm.imp _ _ = _; rw [ih1 h.1, ih2 h.2]
  | quant α ih => intro h; show ExtForm.quant _ = _; rw [ih h]

theorem OMA.amb488374_rank (φ₀ : ExtForm) :
    ∀ ψ : ExtForm, qRank (elimDef φ₀ ψ) ≤ qRank ψ + qRank φ₀ := by
  intro ψ
  induction ψ with
  | atom n => show 0 ≤ _; omega
  | defRel => show qRank φ₀ ≤ 0 + qRank φ₀; omega
  | neg α ih => exact ih
  | imp α β ih1 ih2 =>
    show max _ _ ≤ max _ _ + _
    omega
  | quant α ih =>
    show qRank (elimDef φ₀ α) + 1 ≤ qRank α + 1 + qRank φ₀
    omega

theorem OMA.amb488374_iter_rank (k : Nat) : qRank (iterQuant k (ExtForm.atom 0)) = k := by
  induction k with
  | zero => rfl
  | succ n ih => show qRank (iterQuant n (ExtForm.atom 0)) + 1 = n + 1; rw [ih]

theorem OMA.amb488374_iter_base (k : Nat) : IsBase (iterQuant k (ExtForm.atom 0)) := by
  induction k with
  | zero => trivial
  | succ n ih => exact ih

theorem OMA.amb488374_adm (A : ExtForm → Prop) (φ₀ : ExtForm) (hA : IsAmbivalent A)
    (hφ : IsBase φ₀) : ∀ s, ExtProv A φ₀ s → ∀ ψ, s = MetaSent.comp ψ → A ψ := by
  intro s h
  induction h with
  | ofTaut => intro ψ h; cases h
  | ofComp hAdm => intro ψ h; cases h; exact hAdm
  | ofElim _ ih =>
    intro ψ h
    cases h
    exact hA _ _ hφ (ih _ rfl)

theorem OMA.amb488374_cons (A : ExtForm → Prop) (φ₀ : ExtForm) (hA : IsAmbivalent A)
    (hφ : IsBase φ₀) : IsConservativeExt A φ₀ := by
  intro s hs h
  cases s with
  | comp ψ => exact BaseProv.ofComp hs (OMA.amb488374_adm A φ₀ hA hφ _ h ψ rfl)
  | taut => exact BaseProv.ofTaut
  | bot => cases h

theorem OMA.amb488374_all :
    ((∀ φ₀ ψ : ExtForm, IsBase φ₀ → IsBase (elimDef φ₀ ψ)) ∧
      (∀ φ₀ ψ : ExtForm, IsBase ψ → elimDef φ₀ ψ = ψ) ∧
      (∀ φ₀ ψ : ExtForm, IsBase φ₀ → elimDef φ₀ (elimDef φ₀ ψ) = elimDef φ₀ ψ) ∧
      (∀ φ₀ ψ : ExtForm, qRank (elimDef φ₀ ψ) ≤ qRank ψ + qRank φ₀)) ∧
    (IsAmbivalent FullComp ∧ ∀ k : Nat, ¬ IsAmbivalent (BoundedComp k)) ∧
    (∀ (Admissible : ExtForm → Prop) (φ₀ : ExtForm),
      IsAmbivalent Admissible → IsBase φ₀ → IsConservativeExt Admissible φ₀) ∧
    ((BaseProv FullComp MetaSent.taut ∧ ¬ BaseProv FullComp MetaSent.bot ∧
        ¬ ExtProv FullComp (iterQuant 1 (ExtForm.atom 0)) MetaSent.bot ∧
        IsConservativeExt FullComp (iterQuant 1 (ExtForm.atom 0))) ∧
      (∀ k : Nat,
        BaseProv (BoundedComp k) MetaSent.taut ∧
        ¬ BaseProv (BoundedComp k) MetaSent.bot ∧
        IsBaseSent (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
        ExtProv (BoundedComp k) (iterQuant (k + 1) (ExtForm.atom 0))
          (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
        ¬ BaseProv (BoundedComp k)
          (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
        ¬ IsConservativeExt (BoundedComp k) (iterQuant (k + 1) (ExtForm.atom 0)))) := by
  have hamb : IsAmbivalent FullComp := fun _ _ _ _ => trivial
  have hnotbase : ∀ k, ¬ BaseProv (BoundedComp k)
      (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) := by
    intro k h
    cases h with
    | ofComp _ hAdm =>
      have := OMA.amb488374_iter_rank (k + 1)
      unfold BoundedComp at hAdm
      omega
  have hext : ∀ k, ExtProv (BoundedComp k) (iterQuant (k + 1) (ExtForm.atom 0))
      (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) := by
    intro k
    exact ExtProv.ofElim (ψ := ExtForm.defRel) (ExtProv.ofComp (show 0 ≤ k by omega))
  refine ⟨⟨fun φ₀ ψ h => OMA.amb488374_elim_base φ₀ h ψ,
    fun φ₀ ψ h => OMA.amb488374_elim_id φ₀ ψ h,
    fun φ₀ ψ h => OMA.amb488374_elim_id φ₀ _ (OMA.amb488374_elim_base φ₀ h ψ),
    fun φ₀ ψ => OMA.amb488374_rank φ₀ ψ⟩, ⟨hamb, ?_⟩,
    fun A φ₀ hA hφ => OMA.amb488374_cons A φ₀ hA hφ, ⟨BaseProv.ofTaut, ?_, ?_,
      OMA.amb488374_cons _ _ hamb (OMA.amb488374_iter_base 1)⟩, ?_⟩
  · intro k h
    have h1 := h (iterQuant (k + 1) (ExtForm.atom 0)) ExtForm.defRel
      (OMA.amb488374_iter_base (k + 1)) (show 0 ≤ k by omega)
    have := OMA.amb488374_iter_rank (k + 1)
    change qRank (iterQuant (k + 1) (ExtForm.atom 0)) ≤ k at h1
    omega
  · intro h; cases h
  · intro h; cases h
  · intro k
    refine ⟨BaseProv.ofTaut, (fun h => by cases h), OMA.amb488374_iter_base (k + 1), hext k,
      hnotbase k, fun hc => hnotbase k (hc _ (OMA.amb488374_iter_base (k + 1)) (hext k))⟩

theorem OMA.solution : type_of% @OMA.S_mo_488374.main := OMA.amb488374_all
