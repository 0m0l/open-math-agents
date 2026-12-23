import OMAStatements.S_mo_488374

namespace OMA.S_mo_488374

/-! ### Part 1: Structural Laws of Definitional Elimination -/

private theorem elimDef_isBase (φ₀ : ExtForm) (hφ : IsBase φ₀) :
    ∀ ψ : ExtForm, IsBase (elimDef φ₀ ψ)
  | ExtForm.atom _ => trivial
  | ExtForm.defRel => hφ
  | ExtForm.neg α => elimDef_isBase φ₀ hφ α
  | ExtForm.imp α β => ⟨elimDef_isBase φ₀ hφ α, elimDef_isBase φ₀ hφ β⟩
  | ExtForm.quant α => elimDef_isBase φ₀ hφ α

private theorem elimDef_of_isBase (φ₀ : ExtForm) :
    ∀ ψ : ExtForm, IsBase ψ → elimDef φ₀ ψ = ψ
  | ExtForm.atom _, _ => rfl
  | ExtForm.defRel, h => False.elim h
  | ExtForm.neg α, h => congrArg ExtForm.neg (elimDef_of_isBase φ₀ α h)
  | ExtForm.imp α β, ⟨hα, hβ⟩ =>
      congrArg₂ ExtForm.imp (elimDef_of_isBase φ₀ α hα) (elimDef_of_isBase φ₀ β hβ)
  | ExtForm.quant α, h => congrArg ExtForm.quant (elimDef_of_isBase φ₀ α h)

private theorem elimDef_idem (φ₀ ψ : ExtForm) (hφ : IsBase φ₀) :
    elimDef φ₀ (elimDef φ₀ ψ) = elimDef φ₀ ψ :=
  elimDef_of_isBase φ₀ (elimDef φ₀ ψ) (elimDef_isBase φ₀ hφ ψ)

private theorem qRank_elimDef_le (φ₀ : ExtForm) :
    ∀ ψ : ExtForm, qRank (elimDef φ₀ ψ) ≤ qRank ψ + qRank φ₀
  | ExtForm.atom _ => Nat.zero_le _
  | ExtForm.defRel => by
      change qRank φ₀ ≤ 0 + qRank φ₀
      rw [Nat.zero_add]
      exact Nat.le_refl _
  | ExtForm.neg α => qRank_elimDef_le φ₀ α
  | ExtForm.imp α β => by
      change max (qRank (elimDef φ₀ α)) (qRank (elimDef φ₀ β)) ≤
             max (qRank α) (qRank β) + qRank φ₀
      exact Nat.max_le.mpr
        ⟨Nat.le_trans (qRank_elimDef_le φ₀ α) (Nat.add_le_add_right (Nat.le_max_left _ _) _),
         Nat.le_trans (qRank_elimDef_le φ₀ β) (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩
  | ExtForm.quant α => by
      change qRank (elimDef φ₀ α) + 1 ≤ (qRank α + 1) + qRank φ₀
      rw [Nat.add_right_comm]
      exact Nat.add_le_add_right (qRank_elimDef_le φ₀ α) 1

/-! ### Part 2: Exact Ambivalence Dichotomy -/

private theorem iterQuant_isBase (α : ExtForm) (hα : IsBase α) :
    ∀ n : Nat, IsBase (iterQuant n α)
  | 0 => hα
  | n + 1 => iterQuant_isBase α hα n

private theorem iterQuant_qRank (α : ExtForm) :
    ∀ n : Nat, qRank (iterQuant n α) = qRank α + n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (iterQuant_qRank α n)

private theorem fullComp_ambivalent : IsAmbivalent FullComp :=
  fun _ _ _ _ => trivial

private theorem boundedComp_not_ambivalent (k : Nat) : ¬ IsAmbivalent (BoundedComp k) := by
  intro hAmb
  let φ := iterQuant (k + 1) (ExtForm.atom 0)
  have hBase : IsBase φ := iterQuant_isBase (ExtForm.atom 0) trivial (k + 1)
  have hAdmDef : BoundedComp k ExtForm.defRel := Nat.zero_le k
  have hAdmPhi : BoundedComp k (elimDef φ ExtForm.defRel) := hAmb φ ExtForm.defRel hBase hAdmDef
  have hRank : qRank φ = k + 1 := by
    have h : qRank φ = 0 + (k + 1) := iterQuant_qRank (ExtForm.atom 0) (k + 1)
    rw [Nat.zero_add] at h
    exact h
  have hLe : k + 1 ≤ k := by
    change qRank φ ≤ k at hAdmPhi
    rw [hRank] at hAdmPhi
    exact hAdmPhi
  exact Nat.not_succ_le_self k hLe

/-! ### Part 3: Conservativity Transfer Theorem -/

private def elimSent (φ₀ : ExtForm) : MetaSent → MetaSent
  | MetaSent.comp ψ => MetaSent.comp (elimDef φ₀ ψ)
  | MetaSent.taut => MetaSent.taut
  | MetaSent.bot => MetaSent.bot

private theorem extProv_to_baseProv (Admissible : ExtForm → Prop) (φ₀ : ExtForm)
    (hAmb : IsAmbivalent Admissible) (hφ : IsBase φ₀) :
    ∀ {s : MetaSent}, ExtProv Admissible φ₀ s → BaseProv Admissible (elimSent φ₀ s)
  | _, ExtProv.ofTaut => BaseProv.ofTaut
  | _, ExtProv.ofComp hAdm =>
      BaseProv.ofComp (elimDef_isBase φ₀ hφ _) (hAmb φ₀ _ hφ hAdm)
  | _, ExtProv.ofElim h => by
      have ih := extProv_to_baseProv Admissible φ₀ hAmb hφ h
      change BaseProv Admissible (MetaSent.comp (elimDef φ₀ (elimDef φ₀ _)))
      rw [elimDef_idem φ₀ _ hφ]
      exact ih

private theorem ambivalent_implies_conservative (Admissible : ExtForm → Prop) (φ₀ : ExtForm)
    (hAmb : IsAmbivalent Admissible) (hφ : IsBase φ₀) :
    IsConservativeExt Admissible φ₀ := by
  intro s hs hExt
  have hBase := extProv_to_baseProv Admissible φ₀ hAmb hφ hExt
  cases s with
  | comp ψ =>
      change BaseProv Admissible (MetaSent.comp (elimDef φ₀ ψ)) at hBase
      rw [elimDef_of_isBase φ₀ ψ hs] at hBase
      exact hBase
  | taut => exact hBase
  | bot => exact hBase

/-! ### Part 4: Concrete Non-Degenerate Positive & Negative Witnesses -/

private theorem not_baseProv_bot (Admissible : ExtForm → Prop) :
    ¬ BaseProv Admissible MetaSent.bot := fun h => nomatch h

private theorem not_extProv_bot (Admissible : ExtForm → Prop) (φ₀ : ExtForm) :
    ¬ ExtProv Admissible φ₀ MetaSent.bot := fun h => nomatch h

private theorem positive_witness_part :
    BaseProv FullComp MetaSent.taut ∧ ¬ BaseProv FullComp MetaSent.bot ∧
    ¬ ExtProv FullComp (iterQuant 1 (ExtForm.atom 0)) MetaSent.bot ∧
    IsConservativeExt FullComp (iterQuant 1 (ExtForm.atom 0)) :=
  ⟨BaseProv.ofTaut,
   not_baseProv_bot FullComp,
   not_extProv_bot FullComp _,
   ambivalent_implies_conservative FullComp _ fullComp_ambivalent trivial⟩

private theorem negative_witness_part (k : Nat) :
    BaseProv (BoundedComp k) MetaSent.taut ∧
    ¬ BaseProv (BoundedComp k) MetaSent.bot ∧
    IsBaseSent (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
    ExtProv (BoundedComp k) (iterQuant (k + 1) (ExtForm.atom 0))
      (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
    ¬ BaseProv (BoundedComp k)
      (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
    ¬ IsConservativeExt (BoundedComp k) (iterQuant (k + 1) (ExtForm.atom 0)) := by
  let φ := iterQuant (k + 1) (ExtForm.atom 0)
  have hBaseSent : IsBaseSent (MetaSent.comp φ) :=
    iterQuant_isBase (ExtForm.atom 0) trivial (k + 1)
  have hExt : ExtProv (BoundedComp k) φ (MetaSent.comp φ) :=
    ExtProv.ofElim (ExtProv.ofComp (ψ := ExtForm.defRel) (Nat.zero_le k))
  have hNotBase : ¬ BaseProv (BoundedComp k) (MetaSent.comp φ) := by
    intro hB
    cases hB with
    | ofComp _ hAdm =>
      have hRank : qRank φ = k + 1 := by
        have h : qRank φ = 0 + (k + 1) := iterQuant_qRank (ExtForm.atom 0) (k + 1)
        rw [Nat.zero_add] at h
        exact h
      change qRank φ ≤ k at hAdm
      rw [hRank] at hAdm
      exact Nat.not_succ_le_self k hAdm
  have hNotCons : ¬ IsConservativeExt (BoundedComp k) φ :=
    fun hCons => hNotBase (hCons (MetaSent.comp φ) hBaseSent hExt)
  exact ⟨BaseProv.ofTaut, not_baseProv_bot (BoundedComp k), hBaseSent, hExt, hNotBase, hNotCons⟩

end OMA.S_mo_488374

theorem OMA.solution : type_of% @OMA.S_mo_488374.main :=
  ⟨⟨fun φ₀ ψ hφ => OMA.S_mo_488374.elimDef_isBase φ₀ hφ ψ,
    OMA.S_mo_488374.elimDef_of_isBase,
    OMA.S_mo_488374.elimDef_idem,
    OMA.S_mo_488374.qRank_elimDef_le⟩,
   ⟨OMA.S_mo_488374.fullComp_ambivalent,
    OMA.S_mo_488374.boundedComp_not_ambivalent⟩,
   OMA.S_mo_488374.ambivalent_implies_conservative,
   ⟨OMA.S_mo_488374.positive_witness_part,
    OMA.S_mo_488374.negative_witness_part⟩⟩
