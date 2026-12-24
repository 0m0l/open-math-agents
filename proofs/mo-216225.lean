import OMAStatements.S_mo_216225

namespace OMA.P_mo_216225

open OMA.S_mo_216225

universe u v

private theorem exists_overlap {B : Type v} [CompleteBooleanAlgebra B] {ι : Type*}
    {p x : B} (f : ι → B) (hSup : (⨆ i, f i) = p) (hx : x ≤ p) (hn : x ≠ ⊥) :
    ∃ i, f i ⊓ x ≠ ⊥ := by
  by_contra! h
  apply hn
  calc
    x = p ⊓ x := (inf_eq_right.mpr hx).symm
    _ = ⨆ i, f i ⊓ x := by rw [← hSup, iSup_inf_eq]
    _ = ⊥ := iSup_eq_bot.mpr h

private theorem iso_of_name {B : Type v} [CompleteBooleanAlgebra B] {D : ComputableOrderData}
    {o : Ordinal.{u}} {p : B} {w : D.Domain → o.ToType → B}
    (hp : p ≠ ⊥) (h : IsIsoName D o p w) :
    Nonempty (D.lt ≃r ((· < ·) : o.ToType → o.ToType → Prop)) := by
  classical
  have hle (a : D.Domain) (b : o.ToType) : w a b ≤ p :=
    (le_iSup (w a) b).trans_eq (h.rows a)
  -- If a row could match both b and c with b < c, match b below c and
  -- transport that predecessor below b. This gives a smaller ambiguity.
  have no_two (b : o.ToType) :
      ∀ (c : o.ToType), b < c → ∀ a : D.Domain, w a b ≠ ⊥ → w a c ≠ ⊥ → False := by
    refine (wellFounded_lt : WellFounded ((· < ·) : o.ToType → o.ToType → Prop)).induction
      (C := fun b => ∀ (c : o.ToType), b < c → ∀ a : D.Domain,
        w a b ≠ ⊥ → w a c ≠ ⊥ → False) b ?_
    intro b ih c hbc a hab hac
    obtain ⟨a', h₁⟩ := exists_overlap (fun a' => w a' b) (h.columns b) (hle a c) hac
    have ha' : D.lt a' a := (h.compatible h₁).2.mpr hbc
    obtain ⟨b', h₂⟩ := exists_overlap (w a') (h.rows a') (hle a b) hab
    have hb' : b' < b := (h.compatible h₂).2.mp ha'
    exact ih b' hb' b hb' a' (fun e => h₂ (by simp [e])) (fun e => h₁ (by simp [e]))
  have unique_match {a : D.Domain} {b c : o.ToType}
      (hb : w a b ≠ ⊥) (hc : w a c ≠ ⊥) : b = c := by
    rcases lt_trichotomy b c with hbc | heq | hcb
    · exact (no_two b c hbc a hb hc).elim
    · exact heq
    · exact (no_two c b hcb a hc hb).elim
  have row_nonempty (a : D.Domain) : ∃ b, w a b ≠ ⊥ := by
    obtain ⟨b, hb⟩ := exists_overlap (w a) (h.rows a) le_rfl hp
    exact ⟨b, fun e => hb (by simp [e])⟩
  choose f hf using row_nonempty
  have entry_eq (a : D.Domain) : w a (f a) = p := by
    rw [← h.rows a]
    refine le_antisymm (le_iSup (w a) (f a)) (iSup_le ?_)
    intro b
    by_cases hb : w a b = ⊥
    · exact hb.trans_le bot_le
    · rw [unique_match hb (hf a)]
  have agrees (a a' : D.Domain) : (a = a' ↔ f a = f a') ∧ (D.lt a a' ↔ f a < f a') :=
    h.compatible (by simpa only [entry_eq, inf_idem] using hp)
  have hinj : Function.Injective f := fun _ _ heq => (agrees _ _).1.mpr heq
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := exists_overlap (fun a => w a b) (h.columns b) le_rfl hp
    exact ⟨a, unique_match (hf a) (fun e => ha (by simp [e]))⟩
  exact ⟨{ toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
           map_rel_iff' := (agrees _ _).2.symm }⟩

private noncomputable def churchKleene : Ordinal.{0} :=
  ⨆ D : {D : ComputableOrderData // IsWellOrder D.Domain D.lt},
    @Ordinal.type D.val.Domain D.val.lt D.property

theorem no_forcing_above_churchKleene {B : Type v} [CompleteBooleanAlgebra B]
    {o : Ordinal.{u}} (ho : Ordinal.lift.{u, 0} churchKleene < o) :
    ¬ ForceableRecursive (B := B) o := by
  rintro ⟨D, p, w, hp, h⟩
  obtain ⟨e⟩ := iso_of_name hp h
  let wf : IsWellOrder D.Domain D.lt := e.toRelEmbedding.isWellOrder
  have htype : Ordinal.lift.{u, 0} (Ordinal.type D.lt) = o := by
    simpa only [Ordinal.type_toType, Ordinal.lift_id'] using e.ordinal_lift_type_eq
  have hbound : Ordinal.type D.lt ≤ churchKleene :=
    Ordinal.le_iSup _ (⟨D, wf⟩ : {D : ComputableOrderData // IsWellOrder D.Domain D.lt})
  have hle := Ordinal.lift_le.{u, 0}.mpr hbound
  exact (not_le_of_gt ho) (htype ▸ hle)

end OMA.P_mo_216225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216225.main) := by
  intro hall
  let c := Ordinal.lift OMA.P_mo_216225.churchKleene
  obtain ⟨B, alg, h⟩ := hall (Order.succ c)
  let _ := alg
  exact OMA.P_mo_216225.no_forcing_above_churchKleene (Order.lt_succ c) h
