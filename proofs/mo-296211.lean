import OMAStatements.S_mo_296211
import Mathlib

-- Credit: @pankajarm

namespace OMA.P296211
open OMA.S_mo_296211

theorem bweak {Γ : List LaxForm} {A : LaxForm} (h : BindProv Γ A) :
    ∀ Δ : List LaxForm, (∀ x ∈ Γ, x ∈ Δ) → BindProv Δ A := by
  induction h with
  | ax hm => intro Δ hΔ; exact BindProv.ax (hΔ _ hm)
  | botE _ ih => intro Δ hΔ; exact BindProv.botE (ih Δ hΔ)
  | andI _ _ ih1 ih2 => intro Δ hΔ; exact BindProv.andI (ih1 Δ hΔ) (ih2 Δ hΔ)
  | andEL _ ih => intro Δ hΔ; exact BindProv.andEL (ih Δ hΔ)
  | andER _ ih => intro Δ hΔ; exact BindProv.andER (ih Δ hΔ)
  | orIL _ ih => intro Δ hΔ; exact BindProv.orIL (ih Δ hΔ)
  | orIR _ ih => intro Δ hΔ; exact BindProv.orIR (ih Δ hΔ)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro Δ hΔ
    refine BindProv.orE (ih1 Δ hΔ) (ih2 _ ?_) (ih3 _ ?_)
    · intro x hx; rcases List.mem_cons.1 hx with h | h
      · subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hΔ x h)
    · intro x hx; rcases List.mem_cons.1 hx with h | h
      · subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hΔ x h)
  | impI _ ih =>
    intro Δ hΔ
    refine BindProv.impI (ih _ ?_)
    intro x hx; rcases List.mem_cons.1 hx with h | h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hΔ x h)
  | impE _ _ ih1 ih2 => intro Δ hΔ; exact BindProv.impE (ih1 Δ hΔ) (ih2 Δ hΔ)
  | ret _ ih => intro Δ hΔ; exact BindProv.ret (ih Δ hΔ)
  | bind _ _ ih1 ih2 =>
    intro Δ hΔ
    refine BindProv.bind (ih1 Δ hΔ) (ih2 _ ?_)
    intro x hx; rcases List.mem_cons.1 hx with h | h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hΔ x h)

theorem bwk1 {Γ : List LaxForm} {A B : LaxForm} (h : BindProv Γ A) : BindProv (B :: Γ) A :=
  bweak h _ (fun x hx => List.mem_cons_of_mem _ hx)

theorem lax_to_bind {Γ : List LaxForm} {A : LaxForm} (h : LaxProv Γ A) : BindProv Γ A := by
  induction h with
  | ax hm => exact BindProv.ax hm
  | botE _ ih => exact BindProv.botE ih
  | andI _ _ ih1 ih2 => exact BindProv.andI ih1 ih2
  | andEL _ ih => exact BindProv.andEL ih
  | andER _ ih => exact BindProv.andER ih
  | orIL _ ih => exact BindProv.orIL ih
  | orIR _ ih => exact BindProv.orIR ih
  | orE _ _ _ ih1 ih2 ih3 => exact BindProv.orE ih1 ih2 ih3
  | impI _ ih => exact BindProv.impI ih
  | impE _ _ ih1 ih2 => exact BindProv.impE ih1 ih2
  | laxR _ ih => exact BindProv.ret ih
  | laxM _ ih => exact BindProv.bind ih (BindProv.ax List.mem_cons_self)
  | laxS _ ih =>
    refine BindProv.bind (BindProv.andEL ih) ?_
    refine BindProv.bind (bwk1 (BindProv.andER ih)) ?_
    exact BindProv.ret (BindProv.andI (BindProv.ax (List.mem_cons_of_mem _ List.mem_cons_self))
      (BindProv.ax List.mem_cons_self))
  | laxMono h1 _ ih1 ih2 =>
    refine BindProv.bind ih2 (BindProv.ret ?_)
    exact bweak ih1 _ (fun x hx => by
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact List.mem_cons_self
      · simp at h)

theorem bind_to_lax {Γ : List LaxForm} {A : LaxForm} (h : BindProv Γ A) : LaxProv Γ A := by
  induction h with
  | ax hm => exact LaxProv.ax hm
  | botE _ ih => exact LaxProv.botE ih
  | andI _ _ ih1 ih2 => exact LaxProv.andI ih1 ih2
  | andEL _ ih => exact LaxProv.andEL ih
  | andER _ ih => exact LaxProv.andER ih
  | orIL _ ih => exact LaxProv.orIL ih
  | orIR _ ih => exact LaxProv.orIR ih
  | orE _ _ _ ih1 ih2 ih3 => exact LaxProv.orE ih1 ih2 ih3
  | impI _ ih => exact LaxProv.impI ih
  | impE _ _ ih1 ih2 => exact LaxProv.impE ih1 ih2
  | ret _ ih => exact LaxProv.laxR ih
  | @bind Γ A B _ _ ih1 ih2 =>
    have h1 : LaxProv Γ (LaxForm.lax (LaxForm.imp A (LaxForm.lax B))) :=
      LaxProv.laxR (LaxProv.impI ih2)
    have h2 := LaxProv.laxS (LaxProv.andI ih1 h1)
    have h3 : LaxProv [LaxForm.and A (LaxForm.imp A (LaxForm.lax B))] (LaxForm.lax B) :=
      LaxProv.impE (LaxProv.andER (LaxProv.ax List.mem_cons_self))
        (LaxProv.andEL (LaxProv.ax List.mem_cons_self))
    exact LaxProv.laxM (LaxProv.laxMono h3 h2)

theorem ctx_mem (M : StrongMonad) (ρ : Nat → Type 0) :
    ∀ (Γ : List LaxForm) (A : LaxForm), A ∈ Γ → Nonempty (evalCtx M ρ Γ → evalForm M ρ A)
  | [], _, h => by simp at h
  | B :: Γ, A, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; exact ⟨fun c => c.1⟩
    · obtain ⟨f⟩ := ctx_mem M ρ Γ A h
      exact ⟨fun c => f c.2⟩

theorem monad_sound (M : StrongMonad) (ρ : Nat → Type 0) {Γ : List LaxForm} {A : LaxForm}
    (h : LaxProv Γ A) : Nonempty (evalCtx M ρ Γ → evalForm M ρ A) := by
  induction h with
  | ax hm => exact ctx_mem M ρ _ _ hm
  | botE _ ih => obtain ⟨f⟩ := ih; exact ⟨fun c => Empty.elim (f c)⟩
  | andI _ _ ih1 ih2 => obtain ⟨f⟩ := ih1; obtain ⟨g⟩ := ih2; exact ⟨fun c => (f c, g c)⟩
  | andEL _ ih => obtain ⟨f⟩ := ih; exact ⟨fun c => (f c).1⟩
  | andER _ ih => obtain ⟨f⟩ := ih; exact ⟨fun c => (f c).2⟩
  | orIL _ ih => obtain ⟨f⟩ := ih; exact ⟨fun c => Sum.inl (f c)⟩
  | orIR _ ih => obtain ⟨f⟩ := ih; exact ⟨fun c => Sum.inr (f c)⟩
  | orE _ _ _ ih1 ih2 ih3 =>
    obtain ⟨f⟩ := ih1; obtain ⟨g⟩ := ih2; obtain ⟨k⟩ := ih3
    exact ⟨fun c => match f c with
      | Sum.inl a => g (a, c)
      | Sum.inr b => k (b, c)⟩
  | impI _ ih => obtain ⟨f⟩ := ih; exact ⟨fun c a => f (a, c)⟩
  | impE _ _ ih1 ih2 => obtain ⟨f⟩ := ih1; obtain ⟨g⟩ := ih2; exact ⟨fun c => f c (g c)⟩
  | laxR _ ih => obtain ⟨f⟩ := ih; exact ⟨fun c => M.ret (f c)⟩
  | laxM _ ih => obtain ⟨f⟩ := ih; exact ⟨fun c => M.bind (f c) id⟩
  | laxS _ ih =>
    obtain ⟨f⟩ := ih
    exact ⟨fun c => M.bind (f c).1 (fun a => M.bind (f c).2 (fun b => M.ret (a, b)))⟩
  | laxMono _ _ ih1 ih2 =>
    obtain ⟨f⟩ := ih1; obtain ⟨g⟩ := ih2
    exact ⟨fun c => M.bind (g c) (fun a => M.ret (f (a, PUnit.unit)))⟩

theorem bim_persist (Fr : BimodalFrame) (V : Nat → Fr.W → Prop) :
    ∀ (A : LaxForm) (w u : Fr.W), Fr.ri w u → bimodalEval Fr V A w → bimodalEval Fr V A u
  | LaxForm.bot, w, u, hwu, h => fun w' h' => h w' (Fr.ri_trans _ _ _ hwu h')
  | LaxForm.var _, w, u, hwu, h => fun w' h' => h w' (Fr.ri_trans _ _ _ hwu h')
  | LaxForm.and A B, w, u, hwu, h =>
    ⟨bim_persist Fr V A w u hwu h.1, bim_persist Fr V B w u hwu h.2⟩
  | LaxForm.or A B, w, u, hwu, h => by
    rcases h with h | h
    · exact Or.inl (bim_persist Fr V A w u hwu h)
    · exact Or.inr (bim_persist Fr V B w u hwu h)
  | LaxForm.imp _ _, w, u, hwu, h => fun w' h' => h w' (Fr.ri_trans _ _ _ hwu h')
  | LaxForm.lax _, w, u, hwu, h => fun w' h' => h w' (Fr.ri_trans _ _ _ hwu h')

theorem bim_fall (Fr : BimodalFrame) (V : Nat → Fr.W → Prop) :
    ∀ (A : LaxForm) (w : Fr.W), Fr.fallible w → bimodalEval Fr V A w
  | LaxForm.bot, w, hw => fun w' h' => Fr.fallible_hered _ _ h' hw
  | LaxForm.var _, w, hw => fun w' h' => Or.inr (Fr.fallible_hered _ _ h' hw)
  | LaxForm.and A B, w, hw => ⟨bim_fall Fr V A w hw, bim_fall Fr V B w hw⟩
  | LaxForm.or A _, w, hw => Or.inl (bim_fall Fr V A w hw)
  | LaxForm.imp _ B, w, hw => fun w' h' _ => bim_fall Fr V B w' (Fr.fallible_hered _ _ h' hw)
  | LaxForm.lax A, w, hw => fun w' h' =>
    ⟨w', Fr.rm_refl w', bim_fall Fr V A w' (Fr.fallible_hered _ _ h' hw)⟩

theorem bim_sound (Fr : BimodalFrame) (V : Nat → Fr.W → Prop) {Γ : List LaxForm} {A : LaxForm}
    (h : LaxProv Γ A) :
    ∀ w : Fr.W, (∀ B ∈ Γ, bimodalEval Fr V B w) → bimodalEval Fr V A w := by
  induction h with
  | ax hm => intro w hw; exact hw _ hm
  | botE _ ih =>
    intro w hw
    exact bim_fall Fr V _ w (ih w hw w (Fr.ri_refl w))
  | andI _ _ ih1 ih2 => intro w hw; exact ⟨ih1 w hw, ih2 w hw⟩
  | andEL _ ih => intro w hw; exact (ih w hw).1
  | andER _ ih => intro w hw; exact (ih w hw).2
  | orIL _ ih => intro w hw; exact Or.inl (ih w hw)
  | orIR _ ih => intro w hw; exact Or.inr (ih w hw)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro w hw
    rcases ih1 w hw with h | h
    · refine ih2 w ?_
      intro B hB; rcases List.mem_cons.1 hB with e | e
      · subst e; exact h
      · exact hw B e
    · refine ih3 w ?_
      intro B hB; rcases List.mem_cons.1 hB with e | e
      · subst e; exact h
      · exact hw B e
  | impI _ ih =>
    intro w hw w' hww' ha
    refine ih w' ?_
    intro B hB; rcases List.mem_cons.1 hB with e | e
    · subst e; exact ha
    · exact bim_persist Fr V B w w' hww' (hw B e)
  | impE _ _ ih1 ih2 => intro w hw; exact ih1 w hw w (Fr.ri_refl w) (ih2 w hw)
  | laxR _ ih =>
    intro w hw w' hww'
    exact ⟨w', Fr.rm_refl w', bim_persist Fr V _ w w' hww' (ih w hw)⟩
  | laxM _ ih =>
    intro w hw w' hww'
    obtain ⟨u, hu, hA⟩ := ih w hw w' hww'
    obtain ⟨v, hv, hB⟩ := hA u (Fr.ri_refl u)
    exact ⟨v, Fr.rm_trans _ _ _ hu hv, hB⟩
  | @laxS Γ A B _ ih =>
    intro w hw w' hww'
    obtain ⟨hA, hB⟩ := ih w hw
    obtain ⟨u, hu, hAu⟩ := hA w' hww'
    have hwu : Fr.ri w u := Fr.ri_trans _ _ _ hww' (Fr.rm_sub_ri _ _ hu)
    obtain ⟨v, hv, hBv⟩ := hB u hwu
    exact ⟨v, Fr.rm_trans _ _ _ hu hv,
      bim_persist Fr V A u v (Fr.rm_sub_ri _ _ hv) hAu, hBv⟩
  | laxMono _ _ ih1 ih2 =>
    intro w hw w' hww'
    obtain ⟨u, hu, hAu⟩ := ih2 w hw w' hww'
    refine ⟨u, hu, ih1 u ?_⟩
    intro B hB; rcases List.mem_cons.1 hB with e | e
    · subst e; exact hAu
    · simp at e

section heyting
variable (H : LaxHeyting)

theorem hmc (a b : H.Carrier) : H.le (H.meet a b) (H.meet b a) :=
  H.le_meet _ _ _ (H.meet_le_right a b) (H.meet_le_left a b)

theorem hdist (c a b : H.Carrier) :
    H.le (H.meet c (H.join a b)) (H.join (H.meet c a) (H.meet c b)) := by
  have h1 : H.le (H.join a b) (H.imp c (H.join (H.meet c a) (H.meet c b))) := by
    apply H.join_le
    · exact (H.imp_adj _ _ _).1
        (H.le_trans _ _ _ (hmc H a c) (H.le_join_left _ _))
    · exact (H.imp_adj _ _ _).1
        (H.le_trans _ _ _ (hmc H b c) (H.le_join_right _ _))
  exact H.le_trans _ _ _ (hmc H _ _) ((H.imp_adj _ _ _).2 h1)

def ctxV (ρ : Nat → H.Carrier) : List LaxForm → H.Carrier
  | [] => H.top
  | A :: Γ => H.meet (heytingEval H ρ A) (ctxV ρ Γ)

theorem ctxV_mem (ρ : Nat → H.Carrier) :
    ∀ (Γ : List LaxForm) (A : LaxForm), A ∈ Γ → H.le (ctxV H ρ Γ) (heytingEval H ρ A)
  | [], _, h => by simp at h
  | B :: Γ, A, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; exact H.meet_le_left _ _
    · exact H.le_trans _ _ _ (H.meet_le_right _ _) (ctxV_mem ρ Γ A h)

theorem heyting_sound (ρ : Nat → H.Carrier) {Γ : List LaxForm} {A : LaxForm}
    (h : LaxProv Γ A) : H.le (ctxV H ρ Γ) (heytingEval H ρ A) := by
  induction h with
  | ax hm => exact ctxV_mem H ρ _ _ hm
  | botE _ ih => exact H.le_trans _ _ _ ih (H.bot_le _)
  | andI _ _ ih1 ih2 => exact H.le_meet _ _ _ ih1 ih2
  | andEL _ ih => exact H.le_trans _ _ _ ih (H.meet_le_left _ _)
  | andER _ ih => exact H.le_trans _ _ _ ih (H.meet_le_right _ _)
  | orIL _ ih => exact H.le_trans _ _ _ ih (H.le_join_left _ _)
  | orIR _ ih => exact H.le_trans _ _ _ ih (H.le_join_right _ _)
  | orE _ _ _ ih1 ih2 ih3 =>
    refine H.le_trans _ _ _ (H.le_meet _ _ _ (H.le_refl _) ih1) ?_
    refine H.le_trans _ _ _ (hdist H _ _ _) ?_
    apply H.join_le
    · exact H.le_trans _ _ _ (hmc H _ _) ih2
    · exact H.le_trans _ _ _ (hmc H _ _) ih3
  | impI _ ih => exact (H.imp_adj _ _ _).1 (H.le_trans _ _ _ (hmc H _ _) ih)
  | impE _ _ ih1 ih2 =>
    exact H.le_trans _ _ _ (H.le_meet _ _ _ (H.le_refl _) ih2) ((H.imp_adj _ _ _).2 ih1)
  | laxR _ ih => exact H.le_trans _ _ _ ih (H.nuc_infl _)
  | laxM _ ih => exact H.le_trans _ _ _ ih (H.nuc_idem _)
  | laxS _ ih => exact H.le_trans _ _ _ ih (H.nuc_meet _ _)
  | laxMono _ _ ih1 ih2 =>
    refine H.le_trans _ _ _ ih2 (H.nuc_mono _ _ ?_)
    exact H.le_trans _ _ _ (H.le_meet _ _ _ (H.le_refl _) (H.le_top _)) ih1

theorem collapse (hB : IsBoolean H) (hb : H.le (H.nuc H.bot) H.bot) (a : H.Carrier) :
    H.nuc a = a := by
  apply H.le_antisymm _ _ _ (H.nuc_infl a)
  have hna : H.le (H.meet a (H.imp a H.bot)) H.bot :=
    H.le_trans _ _ _ (hmc H _ _) ((H.imp_adj _ _ _).2 (H.le_refl _))
  have h2 : H.le (H.meet (H.nuc a) (H.imp a H.bot)) H.bot := by
    refine H.le_trans _ _ _ (H.le_meet _ _ _ (H.meet_le_left _ _)
      (H.le_trans _ _ _ (H.meet_le_right _ _) (H.nuc_infl _))) ?_
    refine H.le_trans _ _ _ (H.nuc_meet _ _) ?_
    exact H.le_trans _ _ _ (H.nuc_mono _ _ hna) hb
  refine H.le_trans _ _ _ (H.le_meet _ _ _ (H.le_refl _)
    (H.le_trans _ _ _ (H.le_top _) (hB a))) ?_
  refine H.le_trans _ _ _ (hdist H _ _ _) ?_
  apply H.join_le
  · exact H.meet_le_right _ _
  · exact H.le_trans _ _ _ h2 (H.bot_le _)

end heyting

end OMA.P296211

open OMA.S_mo_296211 OMA.P296211 in
theorem OMA.solution : type_of% @OMA.S_mo_296211.main := by
  refine ⟨fun Γ A => ⟨lax_to_bind, bind_to_lax⟩, fun M ρ Γ A h => monad_sound M ρ h,
    fun Fr V Γ A h => bim_sound Fr V h, ⟨?_, fun H hB hb a => collapse H hB hb a⟩, ⟨?_, ?_⟩,
    ⟨?_, ⟨Three.mid, ?_⟩, ?_⟩⟩
  · intro H ρ A h
    have := heyting_sound H ρ h
    exact H.le_trans _ _ _ (H.le_refl _) this
  · intro h
    have := bim_sound twoWorldFrame (fun _ _ => False) h false (by simp)
    have h1 := this false (Or.inl rfl) (fun w' _ => ⟨true, Or.inr rfl, fun w'' h'' => by
      right
      rcases h'' with h'' | h''
      · cases h''
      · exact h''⟩)
    rcases h1 false (Or.inl rfl) with h | h
    · exact h
    · cases h
  · intro h
    have := bim_sound twoWorldFrame (fun _ _ => False) h false (by simp)
    have h1 := this false (Or.inl rfl) (fun w' _ => ⟨true, Or.inr rfl, fun w'' h'' => by
      rcases h'' with h'' | h''
      · cases h''
      · exact h''⟩)
    have h2 := h1 false (Or.inl rfl)
    cases h2
  · exact trivial
  · intro h; cases h
  · intro h
    have := heyting_sound threeChainHeyting (fun _ => Three.mid) h
    exact this
