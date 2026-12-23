import OMAStatements.S_mo_448005
import Mathlib.Logic.Basic

namespace OMA.S_mo_448005

section D219

/-! ### Structural lemmas for IPC -/

theorem d219_cons_sub {Γ Δ : List Form} (A : Form) (hs : ∀ x ∈ Γ, x ∈ Δ) :
    ∀ x ∈ A :: Γ, x ∈ A :: Δ := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · exact List.mem_cons.mpr (Or.inl h)
  · exact List.mem_cons.mpr (Or.inr (hs x h))

theorem d219_weak {Γ : List Form} {φ : Form} (h : IPCProv Γ φ) :
    ∀ {Δ : List Form}, (∀ x ∈ Γ, x ∈ Δ) → IPCProv Δ φ := by
  induction h with
  | ax hm => intro Δ hs; exact IPCProv.ax (hs _ hm)
  | botE _ ih => intro Δ hs; exact IPCProv.botE (ih hs)
  | andI _ _ ih1 ih2 => intro Δ hs; exact IPCProv.andI (ih1 hs) (ih2 hs)
  | andEL _ ih => intro Δ hs; exact IPCProv.andEL (ih hs)
  | andER _ ih => intro Δ hs; exact IPCProv.andER (ih hs)
  | orIL _ ih => intro Δ hs; exact IPCProv.orIL (ih hs)
  | orIR _ ih => intro Δ hs; exact IPCProv.orIR (ih hs)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro Δ hs
    exact IPCProv.orE (ih1 hs) (ih2 (d219_cons_sub _ hs)) (ih3 (d219_cons_sub _ hs))
  | impI _ ih => intro Δ hs; exact IPCProv.impI (ih (d219_cons_sub _ hs))
  | impE _ _ ih1 ih2 => intro Δ hs; exact IPCProv.impE (ih1 hs) (ih2 hs)

theorem d219_cweak {Γ : List Form} {φ : Form} (h : CPCProv Γ φ) :
    ∀ {Δ : List Form}, (∀ x ∈ Γ, x ∈ Δ) → CPCProv Δ φ := by
  induction h with
  | ax hm => intro Δ hs; exact CPCProv.ax (hs _ hm)
  | dne _ ih => intro Δ hs; exact CPCProv.dne (ih hs)
  | andI _ _ ih1 ih2 => intro Δ hs; exact CPCProv.andI (ih1 hs) (ih2 hs)
  | andEL _ ih => intro Δ hs; exact CPCProv.andEL (ih hs)
  | andER _ ih => intro Δ hs; exact CPCProv.andER (ih hs)
  | orIL _ ih => intro Δ hs; exact CPCProv.orIL (ih hs)
  | orIR _ ih => intro Δ hs; exact CPCProv.orIR (ih hs)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro Δ hs
    exact CPCProv.orE (ih1 hs) (ih2 (d219_cons_sub _ hs)) (ih3 (d219_cons_sub _ hs))
  | impI _ ih => intro Δ hs; exact CPCProv.impI (ih (d219_cons_sub _ hs))
  | impE _ _ ih1 ih2 => intro Δ hs; exact CPCProv.impE (ih1 hs) (ih2 hs)

theorem d219_wk {Γ : List Form} {φ : Form} (A : Form) (h : IPCProv Γ φ) :
    IPCProv (A :: Γ) φ :=
  d219_weak h (fun x hx => List.mem_cons.mpr (Or.inr hx))

theorem d219_wku {Γ : List Form} {φ : Form} (A B : Form) (h : IPCProv (A :: Γ) φ) :
    IPCProv (A :: B :: Γ) φ := by
  refine d219_weak h ?_
  intro x hx
  rcases List.mem_cons.mp hx with h' | h'
  · exact List.mem_cons.mpr (Or.inl h')
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr h')))

theorem d219_a0 (Γ : List Form) (A : Form) : IPCProv (A :: Γ) A :=
  IPCProv.ax (List.mem_cons.mpr (Or.inl rfl))

theorem d219_a1 (Γ : List Form) (A B : Form) : IPCProv (B :: A :: Γ) A :=
  IPCProv.ax (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))

theorem d219_a2 (Γ : List Form) (A B C : Form) : IPCProv (C :: B :: A :: Γ) A :=
  IPCProv.ax (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
    (List.mem_cons.mpr (Or.inl rfl))))))

/-! ### Double-negation combinators -/

theorem d219_L1 {Γ : List Form} {C : Form} (h : IPCProv (C.neg :: Γ) Form.bot) :
    IPCProv Γ C.neg.neg := IPCProv.impI h

theorem d219_L2 {Γ : List Form} {X : Form} (h : IPCProv Γ X.neg.neg)
    (h2 : IPCProv (X :: Γ) Form.bot) : IPCProv Γ Form.bot :=
  IPCProv.impE h (IPCProv.impI h2)

theorem d219_dni {Γ : List Form} {A : Form} (h : IPCProv Γ A) : IPCProv Γ A.neg.neg :=
  d219_L1 (IPCProv.impE (d219_a0 Γ A.neg) (d219_wk _ h))

theorem d219_tne {Γ : List Form} {X : Form} (h : IPCProv Γ X.neg.neg.neg) :
    IPCProv Γ X.neg :=
  IPCProv.impI (d219_L2 (d219_wk X h)
    (IPCProv.impE (d219_a0 _ X.neg) (d219_a1 Γ X X.neg)))

theorem d219_nn_andI {Γ : List Form} {A B : Form} (h1 : IPCProv Γ A.neg.neg)
    (h2 : IPCProv Γ B.neg.neg) : IPCProv Γ (Form.and A B).neg.neg :=
  d219_L1 (d219_L2 (d219_wk _ h1) (d219_L2 (d219_wk _ (d219_wk _ h2))
    (IPCProv.impE (d219_a2 Γ _ A B) (IPCProv.andI (d219_a1 _ A B) (d219_a0 _ B)))))

theorem d219_nn_andEL {Γ : List Form} {A B : Form} (h : IPCProv Γ (Form.and A B).neg.neg) :
    IPCProv Γ A.neg.neg :=
  d219_L1 (d219_L2 (d219_wk _ h)
    (IPCProv.impE (d219_a1 Γ A.neg _) (IPCProv.andEL (d219_a0 _ (Form.and A B)))))

theorem d219_nn_andER {Γ : List Form} {A B : Form} (h : IPCProv Γ (Form.and A B).neg.neg) :
    IPCProv Γ B.neg.neg :=
  d219_L1 (d219_L2 (d219_wk _ h)
    (IPCProv.impE (d219_a1 Γ B.neg _) (IPCProv.andER (d219_a0 _ (Form.and A B)))))

theorem d219_nn_orIL {Γ : List Form} {A B : Form} (h : IPCProv Γ A.neg.neg) :
    IPCProv Γ (Form.or A B).neg.neg :=
  d219_L1 (d219_L2 (d219_wk _ h)
    (IPCProv.impE (d219_a1 Γ (Form.or A B).neg A) (IPCProv.orIL (d219_a0 _ A))))

theorem d219_nn_orIR {Γ : List Form} {A B : Form} (h : IPCProv Γ B.neg.neg) :
    IPCProv Γ (Form.or A B).neg.neg :=
  d219_L1 (d219_L2 (d219_wk _ h)
    (IPCProv.impE (d219_a1 Γ (Form.or A B).neg B) (IPCProv.orIR (d219_a0 _ B))))

theorem d219_nn_orE {Γ : List Form} {A B C : Form} (h1 : IPCProv Γ (Form.or A B).neg.neg)
    (h2 : IPCProv (A :: Γ) C.neg.neg) (h3 : IPCProv (B :: Γ) C.neg.neg) :
    IPCProv Γ C.neg.neg :=
  d219_L1 (d219_L2 (d219_wk _ h1)
    (IPCProv.orE (d219_a0 _ (Form.or A B))
      (IPCProv.impE (d219_wku _ _ (d219_wku _ _ h2)) (d219_a2 Γ C.neg _ A))
      (IPCProv.impE (d219_wku _ _ (d219_wku _ _ h3)) (d219_a2 Γ C.neg _ B))))

theorem d219_nn_impI {Γ : List Form} {A B : Form} (h : IPCProv (A :: Γ) B.neg.neg) :
    IPCProv Γ (Form.imp A B).neg.neg :=
  d219_L1 (IPCProv.impE (d219_a0 Γ (Form.imp A B).neg)
    (IPCProv.impI (IPCProv.botE (d219_L2 (d219_wku _ _ h)
      (IPCProv.impE (d219_a2 Γ (Form.imp A B).neg A B)
        (IPCProv.impI (d219_a1 _ B A)))))))

theorem d219_nn_impE {Γ : List Form} {A B : Form} (h1 : IPCProv Γ (Form.imp A B).neg.neg)
    (h2 : IPCProv Γ A.neg.neg) : IPCProv Γ B.neg.neg :=
  d219_L1 (d219_L2 (d219_wk _ h1) (d219_L2 (d219_wk _ (d219_wk _ h2))
    (IPCProv.impE (d219_a2 Γ B.neg _ A)
      (IPCProv.impE (d219_a1 _ (Form.imp A B) A) (d219_a0 _ A)))))

/-! ### Glivenko and the classical embedding -/

theorem d219_glivenko {Γ : List Form} {φ : Form} (h : CPCProv Γ φ) :
    IPCProv Γ φ.neg.neg := by
  induction h with
  | ax hm => exact d219_dni (IPCProv.ax hm)
  | dne _ ih => exact d219_tne ih
  | andI _ _ ih1 ih2 => exact d219_nn_andI ih1 ih2
  | andEL _ ih => exact d219_nn_andEL ih
  | andER _ ih => exact d219_nn_andER ih
  | orIL _ ih => exact d219_nn_orIL ih
  | orIR _ ih => exact d219_nn_orIR ih
  | orE _ _ _ ih1 ih2 ih3 => exact d219_nn_orE ih1 ih2 ih3
  | impI _ ih => exact d219_nn_impI ih
  | impE _ _ ih1 ih2 => exact d219_nn_impE ih1 ih2

theorem d219_embed {Γ : List Form} {φ : Form} (h : IPCProv Γ φ) : CPCProv Γ φ := by
  induction h with
  | ax hm => exact CPCProv.ax hm
  | botE _ ih =>
    exact CPCProv.dne (CPCProv.impI (d219_cweak ih (fun x hx => List.mem_cons.mpr (Or.inr hx))))
  | andI _ _ ih1 ih2 => exact CPCProv.andI ih1 ih2
  | andEL _ ih => exact CPCProv.andEL ih
  | andER _ ih => exact CPCProv.andER ih
  | orIL _ ih => exact CPCProv.orIL ih
  | orIR _ ih => exact CPCProv.orIR ih
  | orE _ _ _ ih1 ih2 ih3 => exact CPCProv.orE ih1 ih2 ih3
  | impI _ ih => exact CPCProv.impI ih
  | impE _ _ ih1 ih2 => exact CPCProv.impE ih1 ih2

/-! ### Negative translation -/

theorem d219_stable (φ : Form) : ∀ {Γ : List Form},
    IPCProv Γ (negTrans φ).neg.neg → IPCProv Γ (negTrans φ) := by
  induction φ with
  | var p => intro Γ h; exact d219_tne h
  | bot => intro Γ h; exact IPCProv.impE h (IPCProv.impI (d219_a0 Γ _))
  | and A B ihA ihB =>
    intro Γ h
    exact IPCProv.andI (ihA (d219_nn_andEL h)) (ihB (d219_nn_andER h))
  | or A B _ _ => intro Γ h; exact d219_tne h
  | imp A B _ ihB =>
    intro Γ h
    exact IPCProv.impI (ihB (d219_nn_impE (d219_wk _ h) (d219_dni (d219_a0 Γ _))))

theorem d219_negtrans {Γ : List Form} {φ : Form} (h : CPCProv Γ φ) :
    IPCProv (Γ.map negTrans) (negTrans φ) := by
  induction h with
  | ax hm => exact IPCProv.ax (List.mem_map.mpr ⟨_, hm, rfl⟩)
  | dne _ ih => exact d219_stable _ ih
  | andI _ _ ih1 ih2 => exact IPCProv.andI ih1 ih2
  | andEL _ ih => exact IPCProv.andEL ih
  | andER _ ih => exact IPCProv.andER ih
  | @orIL Γ A B _ ih =>
    exact IPCProv.impI (IPCProv.impE (IPCProv.andEL (d219_a0 _ _)) (d219_wk _ ih))
  | @orIR Γ A B _ ih =>
    exact IPCProv.impI (IPCProv.impE (IPCProv.andER (d219_a0 _ _)) (d219_wk _ ih))
  | @orE Γ A B C _ _ _ ih1 ih2 ih3 =>
    refine d219_stable C (d219_L1 (IPCProv.impE (d219_wk _ ih1) (IPCProv.andI ?_ ?_)))
    · exact IPCProv.impI (IPCProv.impE (d219_a1 _ _ _) (d219_wku _ _ ih2))
    · exact IPCProv.impI (IPCProv.impE (d219_a1 _ _ _) (d219_wku _ _ ih3))
  | impI _ ih => exact IPCProv.impI ih
  | impE _ _ ih1 ih2 => exact IPCProv.impE ih1 ih2

/-! ### Friedman A-translation -/

theorem d219_atrans_bot (A φ : Form) : ∀ {Γ : List Form}, A ∈ Γ → IPCProv Γ (aTrans A φ) := by
  induction φ with
  | var p => intro Γ h; exact IPCProv.orIR (IPCProv.ax h)
  | bot => intro Γ h; exact IPCProv.ax h
  | and B C ihB ihC => intro Γ h; exact IPCProv.andI (ihB h) (ihC h)
  | or B C ihB _ => intro Γ h; exact IPCProv.orIL (ihB h)
  | imp B C _ ihC =>
    intro Γ h
    exact IPCProv.impI (ihC (List.mem_cons.mpr (Or.inr h)))

theorem d219_atrans (A : Form) {Γ : List Form} {φ : Form} (h : IPCProv Γ φ) :
    IPCProv (Γ.map (aTrans A)) (aTrans A φ) := by
  induction h with
  | ax hm => exact IPCProv.ax (List.mem_map.mpr ⟨_, hm, rfl⟩)
  | botE _ ih =>
    exact IPCProv.impE (IPCProv.impI (d219_atrans_bot A _ (List.mem_cons.mpr (Or.inl rfl)))) ih
  | andI _ _ ih1 ih2 => exact IPCProv.andI ih1 ih2
  | andEL _ ih => exact IPCProv.andEL ih
  | andER _ ih => exact IPCProv.andER ih
  | orIL _ ih => exact IPCProv.orIL ih
  | orIR _ ih => exact IPCProv.orIR ih
  | orE _ _ _ ih1 ih2 ih3 => exact IPCProv.orE ih1 ih2 ih3
  | impI _ ih => exact IPCProv.impI ih
  | impE _ _ ih1 ih2 => exact IPCProv.impE ih1 ih2

/-! ### Kripke soundness -/

theorem d219_mono {W : Type} (M : KripkeModel W) (φ : Form) :
    ∀ u v : W, M.le u v → Forces M u φ → Forces M v φ := by
  induction φ with
  | var p => intro u v huv h; exact M.val_mono u v huv p h
  | bot => intro u v _ h; exact h
  | and A B ihA ihB =>
    intro u v huv h
    exact ⟨ihA u v huv h.1, ihB u v huv h.2⟩
  | or A B ihA ihB =>
    intro u v huv h
    rcases h with h | h
    · exact Or.inl (ihA u v huv h)
    · exact Or.inr (ihB u v huv h)
  | imp A B _ _ =>
    intro u v huv h w hvw hA
    exact h w (M.le_trans u v w huv hvw) hA

theorem d219_sound {Γ : List Form} {φ : Form} (h : IPCProv Γ φ) :
    ∀ (W : Type) (M : KripkeModel W) (w : W),
      (∀ ψ ∈ Γ, Forces M w ψ) → Forces M w φ := by
  induction h with
  | ax hm => intro W M w hw; exact hw _ hm
  | botE _ ih => intro W M w hw; exact (ih W M w hw).elim
  | andI _ _ ih1 ih2 => intro W M w hw; exact ⟨ih1 W M w hw, ih2 W M w hw⟩
  | andEL _ ih => intro W M w hw; exact (ih W M w hw).1
  | andER _ ih => intro W M w hw; exact (ih W M w hw).2
  | orIL _ ih => intro W M w hw; exact Or.inl (ih W M w hw)
  | orIR _ ih => intro W M w hw; exact Or.inr (ih W M w hw)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro W M w hw
    rcases ih1 W M w hw with h | h
    · refine ih2 W M w ?_
      intro ψ hψ
      rcases List.mem_cons.mp hψ with e | e
      · rw [e]; exact h
      · exact hw ψ e
    · refine ih3 W M w ?_
      intro ψ hψ
      rcases List.mem_cons.mp hψ with e | e
      · rw [e]; exact h
      · exact hw ψ e
  | impI _ ih =>
    intro W M w hw v hwv hA
    refine ih W M v ?_
    intro ψ hψ
    rcases List.mem_cons.mp hψ with e | e
    · rw [e]; exact hA
    · exact d219_mono M ψ w v hwv (hw ψ e)
  | impE _ _ ih1 ih2 =>
    intro W M w hw
    exact ih1 W M w hw w (M.le_refl w) (ih2 W M w hw)

/-! ### Completeness via a finite canonical model -/

def d219_sub : Form → List Form
  | Form.var p => [Form.var p]
  | Form.bot => [Form.bot]
  | Form.and A B => Form.and A B :: (d219_sub A ++ d219_sub B)
  | Form.or A B => Form.or A B :: (d219_sub A ++ d219_sub B)
  | Form.imp A B => Form.imp A B :: (d219_sub A ++ d219_sub B)

theorem d219_sub_self (φ : Form) : φ ∈ d219_sub φ := by
  cases φ <;> simp [d219_sub]

theorem d219_sub_trans (y : Form) : ∀ x ∈ d219_sub y, ∀ z ∈ d219_sub x, z ∈ d219_sub y := by
  induction y with
  | var p =>
    intro x hx z hz
    simp only [d219_sub, List.mem_singleton] at hx
    subst hx; exact hz
  | bot =>
    intro x hx z hz
    simp only [d219_sub, List.mem_singleton] at hx
    subst hx; exact hz
  | and A B ihA ihB =>
    intro x hx z hz
    simp only [d219_sub, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · subst hx
      simp only [d219_sub, List.mem_cons, List.mem_append] at hz
      exact hz
    · exact Or.inr (Or.inl (ihA x hx z hz))
    · exact Or.inr (Or.inr (ihB x hx z hz))
  | or A B ihA ihB =>
    intro x hx z hz
    simp only [d219_sub, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · subst hx
      simp only [d219_sub, List.mem_cons, List.mem_append] at hz
      exact hz
    · exact Or.inr (Or.inl (ihA x hx z hz))
    · exact Or.inr (Or.inr (ihB x hx z hz))
  | imp A B ihA ihB =>
    intro x hx z hz
    simp only [d219_sub, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · subst hx
      simp only [d219_sub, List.mem_cons, List.mem_append] at hz
      exact hz
    · exact Or.inr (Or.inl (ihA x hx z hz))
    · exact Or.inr (Or.inr (ihB x hx z hz))

/-- provability from a (possibly infinite) set of hypotheses -/
def d219_Prov (Δ : Form → Prop) (χ : Form) : Prop :=
  ∃ L : List Form, (∀ x ∈ L, Δ x) ∧ IPCProv L χ

def d219_uni (Δ : Form → Prop) (ψ : Form) : Form → Prop := fun y => Δ y ∨ y = ψ

theorem d219_P_mem {Δ : Form → Prop} {x : Form} (h : Δ x) : d219_Prov Δ x :=
  ⟨[x], fun y hy => by rw [List.mem_singleton.mp hy]; exact h, d219_a0 [] x⟩

theorem d219_P_mono {Δ Δ' : Form → Prop} (hs : ∀ x, Δ x → Δ' x) {χ : Form}
    (h : d219_Prov Δ χ) : d219_Prov Δ' χ := by
  obtain ⟨L, hL, hp⟩ := h
  exact ⟨L, fun x hx => hs x (hL x hx), hp⟩

theorem d219_P1 {Δ : Form → Prop} {A C : Form}
    (rule : ∀ L : List Form, IPCProv L A → IPCProv L C) (h : d219_Prov Δ A) :
    d219_Prov Δ C := by
  obtain ⟨L, hL, hp⟩ := h
  exact ⟨L, hL, rule L hp⟩

theorem d219_P2 {Δ : Form → Prop} {A B C : Form}
    (rule : ∀ L : List Form, IPCProv L A → IPCProv L B → IPCProv L C)
    (h1 : d219_Prov Δ A) (h2 : d219_Prov Δ B) : d219_Prov Δ C := by
  obtain ⟨L1, hL1, hp1⟩ := h1
  obtain ⟨L2, hL2, hp2⟩ := h2
  refine ⟨L1 ++ L2, ?_, rule _ (d219_weak hp1 ?_) (d219_weak hp2 ?_)⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hL1 x h
    · exact hL2 x h
  · intro x hx; exact List.mem_append.mpr (Or.inl hx)
  · intro x hx; exact List.mem_append.mpr (Or.inr hx)

theorem d219_split {Δ : Form → Prop} {ψ : Form} (L : List Form)
    (h : ∀ y ∈ L, Δ y ∨ y = ψ) : ∃ L' : List Form, (∀ y ∈ L', Δ y) ∧ ∀ y ∈ L, y ∈ ψ :: L' := by
  induction L with
  | nil => exact ⟨[], fun y hy => by simp at hy, fun y hy => by simp at hy⟩
  | cons a L ih =>
    obtain ⟨L', hL', hsub⟩ := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    rcases h a (List.mem_cons.mpr (Or.inl rfl)) with ha | ha
    · refine ⟨a :: L', ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with e | e
        · rw [e]; exact ha
        · exact hL' y e
      · intro y hy
        rcases List.mem_cons.mp hy with e | e
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl e)))
        · rcases List.mem_cons.mp (hsub y e) with e' | e'
          · exact List.mem_cons.mpr (Or.inl e')
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr e')))
    · refine ⟨L', hL', ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e | e
      · exact List.mem_cons.mpr (Or.inl (e.trans ha))
      · exact hsub y e

theorem d219_P_ded {Δ : Form → Prop} {ψ χ : Form} (h : d219_Prov (d219_uni Δ ψ) χ) :
    d219_Prov Δ (Form.imp ψ χ) := by
  obtain ⟨L, hL, hp⟩ := h
  obtain ⟨L', hL', hsub⟩ := d219_split L hL
  exact ⟨L', hL', IPCProv.impI (d219_weak hp hsub)⟩

theorem d219_P_cut {Δ : Form → Prop} {ψ χ : Form} (h1 : d219_Prov Δ ψ)
    (h2 : d219_Prov (d219_uni Δ ψ) χ) : d219_Prov Δ χ :=
  d219_P2 (fun _ a b => IPCProv.impE b a) h1 (d219_P_ded h2)

theorem d219_P_orE {Δ : Form → Prop} {A B χ : Form} (h : d219_Prov Δ (Form.or A B))
    (h1 : d219_Prov (d219_uni Δ A) χ) (h2 : d219_Prov (d219_uni Δ B) χ) : d219_Prov Δ χ := by
  have k := d219_P2 (C := Form.and (Form.imp A χ) (Form.imp B χ))
    (fun _ a b => IPCProv.andI a b) (d219_P_ded h1) (d219_P_ded h2)
  refine d219_P2 (fun L a b => ?_) h k
  exact IPCProv.orE a
    (IPCProv.impE (IPCProv.andEL (d219_wk _ b)) (d219_a0 _ _))
    (IPCProv.impE (IPCProv.andER (d219_wk _ b)) (d219_a0 _ _))

open Classical in
noncomputable def d219_ext (χ : Form) : (Form → Prop) → List Form → (Form → Prop)
  | Δ, [] => Δ
  | Δ, ψ :: L =>
    d219_ext χ (if d219_Prov (d219_uni Δ ψ) χ then Δ else d219_uni Δ ψ) L

theorem d219_ext_E1 (χ : Form) (L : List Form) :
    ∀ Δ : Form → Prop, ∀ x, Δ x → d219_ext χ Δ L x := by
  induction L with
  | nil => intro Δ x h; exact h
  | cons ψ L ih =>
    intro Δ x h
    simp only [d219_ext]
    apply ih
    split
    · exact h
    · exact Or.inl h

theorem d219_ext_E2 (χ : Form) (L : List Form) :
    ∀ Δ : Form → Prop, ¬ d219_Prov Δ χ → ¬ d219_Prov (d219_ext χ Δ L) χ := by
  induction L with
  | nil => intro Δ h; exact h
  | cons ψ L ih =>
    intro Δ h
    simp only [d219_ext]
    apply ih
    split
    · exact h
    · assumption

theorem d219_ext_E3 (χ : Form) (L : List Form) :
    ∀ Δ : Form → Prop, ∀ ψ ∈ L, ¬ d219_ext χ Δ L ψ →
      d219_Prov (d219_uni (d219_ext χ Δ L) ψ) χ := by
  induction L with
  | nil => intro Δ ψ hψ; simp at hψ
  | cons a L ih =>
    intro Δ ψ hψ hn
    simp only [d219_ext] at hn ⊢
    rcases List.mem_cons.mp hψ with e | e
    · subst e
      by_cases hp : d219_Prov (d219_uni Δ ψ) χ
      · rw [if_pos hp] at hn ⊢
        refine d219_P_mono ?_ hp
        intro x hx
        rcases hx with hx | hx
        · exact Or.inl (d219_ext_E1 χ L Δ x hx)
        · exact Or.inr hx
      · rw [if_neg hp] at hn
        exact (hn (d219_ext_E1 χ L _ ψ (Or.inr rfl))).elim
    · exact ih _ ψ e hn

theorem d219_ext_E4 (χ : Form) (L : List Form) :
    ∀ Δ : Form → Prop, ∀ x, d219_ext χ Δ L x → Δ x ∨ x ∈ L := by
  induction L with
  | nil => intro Δ x h; exact Or.inl h
  | cons a L ih =>
    intro Δ x h
    simp only [d219_ext] at h
    rcases ih _ x h with h' | h'
    · split at h'
      · exact Or.inl h'
      · rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons.mpr (Or.inl h'))
    · exact Or.inr (List.mem_cons.mpr (Or.inr h'))

def d219_IsW (U : List Form) (Δ : Form → Prop) : Prop :=
  (∀ x, Δ x → x ∈ U) ∧ (∀ x ∈ U, d219_Prov Δ x → Δ x) ∧ ¬ d219_Prov Δ Form.bot ∧
    (∀ A B, Δ (Form.or A B) → Δ A ∨ Δ B)

theorem d219_extend (U : List Form) (hU : ∀ x ∈ U, ∀ z ∈ d219_sub x, z ∈ U)
    (Δ0 : Form → Prop) (h0 : ∀ x, Δ0 x → x ∈ U) (χ : Form) (hχ : ¬ d219_Prov Δ0 χ) :
    ∃ w : Form → Prop, d219_IsW U w ∧ (∀ x, Δ0 x → w x) ∧ ¬ w χ := by
  have E2 := d219_ext_E2 χ U Δ0 hχ
  refine ⟨d219_ext χ Δ0 U, ⟨?_, ?_, ?_, ?_⟩, d219_ext_E1 χ U Δ0, ?_⟩
  · intro x hx
    rcases d219_ext_E4 χ U Δ0 x hx with h | h
    · exact h0 x h
    · exact h
  · intro x hxU hp
    apply Classical.byContradiction
    intro hn
    exact E2 (d219_P_cut hp (d219_ext_E3 χ U Δ0 x hxU hn))
  · intro hp
    exact E2 (d219_P1 (fun _ a => IPCProv.botE a) hp)
  · intro A B hAB
    have hU1 : Form.or A B ∈ U := by
      rcases d219_ext_E4 χ U Δ0 _ hAB with h | h
      · exact h0 _ h
      · exact h
    have hA : A ∈ U := hU _ hU1 A (by simp [d219_sub, d219_sub_self])
    have hB : B ∈ U := hU _ hU1 B (by simp [d219_sub, d219_sub_self])
    apply Classical.byContradiction
    intro hn
    have nA : ¬ d219_ext χ Δ0 U A := fun h => hn (Or.inl h)
    have nB : ¬ d219_ext χ Δ0 U B := fun h => hn (Or.inr h)
    exact E2 (d219_P_orE (d219_P_mem hAB) (d219_ext_E3 χ U Δ0 A hA nA)
      (d219_ext_E3 χ U Δ0 B hB nB))
  · intro h
    exact E2 (d219_P_mem h)

def d219_W (U : List Form) : Type := { Δ : Form → Prop // d219_IsW U Δ }

def d219_M (U : List Form) : KripkeModel (d219_W U) where
  le u v := ∀ x, u.1 x → v.1 x
  le_refl _ _ h := h
  le_trans _ _ _ h1 h2 x hx := h2 x (h1 x hx)
  val w p := w.1 (Form.var p)
  val_mono _ _ h p hp := h _ hp

theorem d219_truth (U : List Form) (hU : ∀ x ∈ U, ∀ z ∈ d219_sub x, z ∈ U) (ψ : Form) :
    ψ ∈ U → ∀ w : d219_W U, (Forces (d219_M U) w ψ ↔ w.1 ψ) := by
  induction ψ with
  | var p => intro _ w; exact Iff.rfl
  | bot =>
    intro _ w
    constructor
    · intro h; exact h.elim
    · intro h; exact w.2.2.2.1 (d219_P_mem h)
  | and A B ihA ihB =>
    intro hψ w
    have hA : A ∈ U := hU _ hψ A (by simp [d219_sub, d219_sub_self])
    have hB : B ∈ U := hU _ hψ B (by simp [d219_sub, d219_sub_self])
    show (Forces (d219_M U) w A ∧ Forces (d219_M U) w B) ↔ _
    rw [ihA hA w, ihB hB w]
    constructor
    · intro h
      exact w.2.2.1 _ hψ (d219_P2 (fun _ a b => IPCProv.andI a b) (d219_P_mem h.1) (d219_P_mem h.2))
    · intro h
      exact ⟨w.2.2.1 _ hA (d219_P1 (fun _ a => IPCProv.andEL a) (d219_P_mem h)),
        w.2.2.1 _ hB (d219_P1 (fun _ a => IPCProv.andER a) (d219_P_mem h))⟩
  | or A B ihA ihB =>
    intro hψ w
    have hA : A ∈ U := hU _ hψ A (by simp [d219_sub, d219_sub_self])
    have hB : B ∈ U := hU _ hψ B (by simp [d219_sub, d219_sub_self])
    show (Forces (d219_M U) w A ∨ Forces (d219_M U) w B) ↔ _
    rw [ihA hA w, ihB hB w]
    constructor
    · intro h
      rcases h with h | h
      · exact w.2.2.1 _ hψ (d219_P1 (fun _ a => IPCProv.orIL a) (d219_P_mem h))
      · exact w.2.2.1 _ hψ (d219_P1 (fun _ a => IPCProv.orIR a) (d219_P_mem h))
    · intro h
      exact w.2.2.2.2 A B h
  | imp A B ihA ihB =>
    intro hψ w
    have hA : A ∈ U := hU _ hψ A (by simp [d219_sub, d219_sub_self])
    have hB : B ∈ U := hU _ hψ B (by simp [d219_sub, d219_sub_self])
    show (∀ v : d219_W U, (d219_M U).le w v → Forces (d219_M U) v A →
      Forces (d219_M U) v B) ↔ _
    constructor
    · intro h
      apply Classical.byContradiction
      intro hn
      have hnp : ¬ d219_Prov (d219_uni w.1 A) B := by
        intro hp
        exact hn (w.2.2.1 _ hψ (d219_P_ded hp))
      have h0 : ∀ x, d219_uni w.1 A x → x ∈ U := by
        intro x hx
        rcases hx with hx | hx
        · exact w.2.1 x hx
        · rw [hx]; exact hA
      obtain ⟨v, hv, hsub, hvB⟩ := d219_extend U hU _ h0 B hnp
      have hle : (d219_M U).le w ⟨v, hv⟩ := fun x hx => hsub x (Or.inl hx)
      have hvA : Forces (d219_M U) ⟨v, hv⟩ A := (ihA hA ⟨v, hv⟩).mpr (hsub A (Or.inr rfl))
      exact hvB ((ihB hB ⟨v, hv⟩).mp (h ⟨v, hv⟩ hle hvA))
    · intro h v hle hvA
      have hvA' : v.1 A := (ihA hA v).mp hvA
      have hvI : v.1 (Form.imp A B) := hle _ h
      refine (ihB hB v).mpr (v.2.2.1 _ hB ?_)
      exact d219_P2 (fun _ a b => IPCProv.impE a b) (d219_P_mem hvI) (d219_P_mem hvA')

theorem d219_complete (Γ : List Form) (φ : Form)
    (H : ∀ (W : Type) (M : KripkeModel W) (w : W),
      (∀ ψ ∈ Γ, Forces M w ψ) → Forces M w φ) : IPCProv Γ φ := by
  apply Classical.byContradiction
  intro hn
  let U : List Form := Γ.flatMap d219_sub ++ d219_sub φ
  have hU : ∀ x ∈ U, ∀ z ∈ d219_sub x, z ∈ U := by
    intro x hx z hz
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp h
      exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨y, hy, d219_sub_trans y x hxy z hz⟩))
    · exact List.mem_append.mpr (Or.inr (d219_sub_trans φ x h z hz))
  have hφU : φ ∈ U := List.mem_append.mpr (Or.inr (d219_sub_self φ))
  have hΓU : ∀ x, x ∈ Γ → x ∈ U := fun x hx =>
    List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨x, hx, d219_sub_self x⟩))
  have hnp : ¬ d219_Prov (fun x => x ∈ Γ) φ := by
    intro hp
    obtain ⟨L, hL, hpr⟩ := hp
    exact hn (d219_weak hpr hL)
  obtain ⟨w, hw, hsub, hwφ⟩ := d219_extend U hU (fun x => x ∈ Γ) hΓU φ hnp
  have hF := H (d219_W U) (d219_M U) ⟨w, hw⟩ (fun ψ hψ =>
    (d219_truth U hU ψ (hΓU ψ hψ) ⟨w, hw⟩).mpr (hsub ψ hψ))
  exact hwφ ((d219_truth U hU φ hφU ⟨w, hw⟩).mp hF)

end D219

end OMA.S_mo_448005

open OMA.S_mo_448005 in
theorem OMA.solution : type_of% @OMA.S_mo_448005.main := by
  refine ⟨?_, ?_⟩
  · intro Γ φ
    exact ⟨fun h => d219_sound h, d219_complete Γ φ⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro Γ φ h
      exact d219_negtrans h
    · intro φ
      constructor
      · intro h; exact d219_glivenko h
      · intro h; exact CPCProv.dne (d219_embed h)
    · intro Γ
      constructor
      · intro h
        exact IPCProv.impE (d219_glivenko h) (IPCProv.impI (d219_a0 Γ _))
      · intro h; exact d219_embed h
    · intro A Γ φ h
      exact d219_atrans A h
