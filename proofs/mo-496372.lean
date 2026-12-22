import OMAStatements.S_mo_496372

namespace OMA.S_mo_496372

section FrameLemmas

variable (L : Frame)

lemma Frame.bot_le (x : L.Carrier) : L.le L.bot x :=
  L.sSup_le fun _ h => False.elim h

lemma Frame.le_sup_left (x y : L.Carrier) : L.le x (L.sup x y) :=
  L.le_sSup (Or.inl rfl)

lemma Frame.le_sup_right (x y : L.Carrier) : L.le y (L.sup x y) :=
  L.le_sSup (Or.inr rfl)

lemma Frame.sup_le {x y z : L.Carrier} (hx : L.le x z) (hy : L.le y z) :
    L.le (L.sup x y) z :=
  L.sSup_le fun _ h => by rcases h with rfl | rfl <;> assumption

lemma Frame.sup_mono {x1 x2 y1 y2 : L.Carrier} (hx : L.le x1 x2) (hy : L.le y1 y2) :
    L.le (L.sup x1 y1) (L.sup x2 y2) :=
  L.sup_le (L.le_trans hx (L.le_sup_left _ _)) (L.le_trans hy (L.le_sup_right _ _))

lemma Frame.inf_mono {x1 x2 y1 y2 : L.Carrier} (hx : L.le x1 x2) (hy : L.le y1 y2) :
    L.le (L.inf x1 y1) (L.inf x2 y2) :=
  L.le_inf (L.le_trans (L.inf_le_left _ _) hx) (L.le_trans (L.inf_le_right _ _) hy)

lemma Frame.inf_comm (x y : L.Carrier) : L.inf x y = L.inf y x :=
  L.le_antisymm
    (L.le_inf (L.inf_le_right _ _) (L.inf_le_left _ _))
    (L.le_inf (L.inf_le_right _ _) (L.inf_le_left _ _))

lemma Frame.inf_assoc (x y z : L.Carrier) : L.inf (L.inf x y) z = L.inf x (L.inf y z) :=
  L.le_antisymm
    (L.le_inf (L.le_trans (L.inf_le_left _ _) (L.inf_le_left _ _))
      (L.le_inf (L.le_trans (L.inf_le_left _ _) (L.inf_le_right _ _)) (L.inf_le_right _ _)))
    (L.le_inf (L.le_inf (L.inf_le_left _ _) (L.le_trans (L.inf_le_right _ _) (L.inf_le_left _ _)))
      (L.le_trans (L.inf_le_right _ _) (L.inf_le_right _ _)))

lemma Frame.sup_comm (x y : L.Carrier) : L.sup x y = L.sup y x :=
  L.le_antisymm
    (L.sup_le (L.le_sup_right _ _) (L.le_sup_left _ _))
    (L.sup_le (L.le_sup_right _ _) (L.le_sup_left _ _))

lemma Frame.sup_assoc (x y z : L.Carrier) : L.sup (L.sup x y) z = L.sup x (L.sup y z) :=
  L.le_antisymm
    (L.sup_le (L.sup_le (L.le_sup_left _ _) (L.le_trans (L.le_sup_left _ _) (L.le_sup_right _ _)))
      (L.le_trans (L.le_sup_right _ _) (L.le_sup_right _ _)))
    (L.sup_le (L.le_trans (L.le_sup_left _ _) (L.le_sup_left _ _))
      (L.sup_le (L.le_trans (L.le_sup_right _ _) (L.le_sup_left _ _)) (L.le_sup_right _ _)))

lemma Frame.sup_bot_left (x : L.Carrier) : L.sup L.bot x = x :=
  L.le_antisymm (L.sup_le (L.bot_le x) (L.le_refl x)) (L.le_sup_right _ _)

lemma Frame.sup_bot_right (x : L.Carrier) : L.sup x L.bot = x :=
  L.le_antisymm (L.sup_le (L.le_refl x) (L.bot_le x)) (L.le_sup_left _ _)

lemma Frame.sup_top_left (x : L.Carrier) : L.sup L.top x = L.top :=
  L.le_antisymm (L.le_top _) (L.le_sup_left _ _)

lemma Frame.sup_top_right (x : L.Carrier) : L.sup x L.top = L.top :=
  L.le_antisymm (L.le_top _) (L.le_sup_right _ _)

lemma Frame.inf_top_left (x : L.Carrier) : L.inf L.top x = x :=
  L.le_antisymm (L.inf_le_right _ _) (L.le_inf (L.le_top x) (L.le_refl x))

lemma Frame.inf_top_right (x : L.Carrier) : L.inf x L.top = x :=
  L.le_antisymm (L.inf_le_left _ _) (L.le_inf (L.le_refl x) (L.le_top x))

lemma Frame.inf_sup_left (x y z : L.Carrier) :
    L.inf x (L.sup y z) = L.sup (L.inf x y) (L.inf x z) := by
  apply L.le_antisymm
  · refine L.le_trans (L.inf_sSup_le x _) (L.sSup_le ?_)
    rintro _ ⟨s, rfl | rfl, rfl⟩
    · exact L.le_sup_left _ _
    · exact L.le_sup_right _ _
  · exact L.sup_le
      (L.inf_mono (L.le_refl x) (L.le_sup_left y z))
      (L.inf_mono (L.le_refl x) (L.le_sup_right y z))

lemma Frame.inf_sup_right (x y z : L.Carrier) :
    L.inf (L.sup x y) z = L.sup (L.inf x z) (L.inf y z) := by
  rw [L.inf_comm, L.inf_sup_left, L.inf_comm z x, L.inf_comm z y]

lemma Frame.sup_inf_right (x y z : L.Carrier) :
    L.sup (L.inf x y) z = L.inf (L.sup x z) (L.sup y z) := by
  apply L.le_antisymm
  · exact L.le_inf
      (L.sup_mono (L.inf_le_left _ _) (L.le_refl z))
      (L.sup_mono (L.inf_le_right _ _) (L.le_refl z))
  · rw [L.inf_sup_right, L.inf_sup_left, L.inf_sup_left]
    refine L.sup_le ?_ ?_
    · exact L.sup_le (L.le_sup_left _ _)
        (L.le_trans (L.inf_le_right _ _) (L.le_sup_right _ _))
    · exact L.sup_le
        (L.le_trans (L.inf_le_left _ _) (L.le_sup_right _ _))
        (L.le_trans (L.inf_le_left _ _) (L.le_sup_right _ _))

lemma Frame.sSup_inf_le (S : L.Carrier → Prop) (x : L.Carrier) :
    L.le (L.inf (L.sSup S) x) (L.sSup (fun y => ∃ s, S s ∧ y = L.inf s x)) := by
  rw [L.inf_comm]
  refine L.le_trans (L.inf_sSup_le x S) (L.sSup_le ?_)
  rintro _ ⟨s, hs, rfl⟩
  rw [L.inf_comm]
  exact L.le_sSup ⟨s, hs, rfl⟩

lemma Frame.le_listSup {x : L.Carrier} {xs : List L.Carrier} (hx : x ∈ xs) :
    L.le x (L.listSup xs) := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact L.le_sup_left _ _
    · exact L.le_trans (ih htl) (L.le_sup_right _ _)

lemma Frame.listSup_le {xs : List L.Carrier} {z : L.Carrier} (h : ∀ x ∈ xs, L.le x z) :
    L.le (L.listSup xs) z := by
  induction xs with
  | nil => exact L.bot_le z
  | cons a tl ih =>
    exact L.sup_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma Frame.listSup_append (xs ys : List L.Carrier) :
    L.listSup (xs ++ ys) = L.sup (L.listSup xs) (L.listSup ys) := by
  induction xs with
  | nil => simp [Frame.listSup, L.sup_bot_left]
  | cons a tl ih =>
    simp only [List.cons_append, Frame.listSup, ih, L.sup_assoc]

lemma Frame.sSup_mono {S T : L.Carrier → Prop} (h : ∀ x, S x → ∃ y, T y ∧ L.le x y) :
    L.le (L.sSup S) (L.sSup T) :=
  L.sSup_le fun x hx =>
    let ⟨y, hy, hxy⟩ := h x hx
    L.le_trans hxy (L.le_sSup hy)

end FrameLemmas

lemma FrameHom.mono {L M : Frame} (h : FrameHom L M) {x y : L.Carrier} (hxy : L.le x y) :
    M.le (h.toFun x) (h.toFun y) := by
  have hinf : L.inf x y = x := L.le_antisymm (L.inf_le_left _ _) (L.le_inf (L.le_refl x) hxy)
  have hm := h.map_inf x y
  rw [hinf] at hm
  rw [hm]
  exact M.inf_le_right _ _

lemma FrameHom.map_bot {L M : Frame} (h : FrameHom L M) : h.toFun L.bot = M.bot := by
  unfold Frame.bot
  rw [h.map_sSup]
  apply M.le_antisymm
  · exact M.sSup_le fun _ ⟨_, hf, _⟩ => False.elim hf
  · exact M.bot_le _

lemma FrameHom.map_sup {L M : Frame} (h : FrameHom L M) (x y : L.Carrier) :
    h.toFun (L.sup x y) = M.sup (h.toFun x) (h.toFun y) := by
  unfold Frame.sup
  rw [h.map_sSup]
  apply M.le_antisymm
  · refine M.sSup_le ?_
    rintro _ ⟨a, rfl | rfl, rfl⟩
    · exact M.le_sup_left _ _
    · exact M.le_sup_right _ _
  · exact M.sup_le
      (M.le_sSup ⟨x, Or.inl rfl, rfl⟩)
      (M.le_sSup ⟨y, Or.inr rfl, rfl⟩)

lemma FrameHom.map_listSup {L M : Frame} (h : FrameHom L M) (xs : List L.Carrier) :
    h.toFun (L.listSup xs) = M.listSup (xs.map h.toFun) := by
  induction xs with
  | nil => exact h.map_bot
  | cons a tl ih =>
    simp only [Frame.listSup, List.map_cons, h.map_sup, ih]

lemma IsCompact.of_iso {L M : Frame} (f : FrameHom L M) (g : FrameHom M L)
    (hfg : ∀ y, f.toFun (g.toFun y) = y)
    (hL : IsCompact L) : IsCompact M := by
  intro S hS
  let T : L.Carrier → Prop := fun x => ∃ y, S y ∧ x = g.toFun y
  have hT : L.le L.top (L.sSup T) := by
    have h1 := g.mono hS
    rw [g.map_top, g.map_sSup] at h1
    exact h1
  obtain ⟨F, hF_mem, hF_cov⟩ := hL T hT
  have h2 := f.mono hF_cov
  rw [f.map_top, f.map_listSup] at h2
  refine ⟨F.map f.toFun, ?_, h2⟩
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨x, hxF, rfl⟩ := hy
  obtain ⟨y0, hy0S, rfl⟩ := hF_mem x hxF
  rw [hfg]
  exact hy0S

lemma IsCompact.dirSup {L : Frame} (hL : IsCompact L) {D : L.Carrier → Prop}
    (hD : L.IsDirected D) (hcov : L.le L.top (L.sSup D)) :
    ∃ d, D d ∧ L.le L.top d := by
  obtain ⟨F, hF_mem, hF_cov⟩ := hL D hcov
  have hbound : ∀ xs : List L.Carrier, (∀ x ∈ xs, D x) → ∃ d, D d ∧ L.le (L.listSup xs) d := by
    intro xs
    induction xs with
    | nil =>
      intro _
      obtain ⟨d0, hd0⟩ := hD.1
      exact ⟨d0, hd0, L.bot_le d0⟩
    | cons a tl ih =>
      intro hmem
      obtain ⟨d1, hd1, hle1⟩ := ih fun x hx => hmem x (by simp [hx])
      obtain ⟨d2, hd2, ha2, hd12⟩ := hD.2 a d1 (hmem a (by simp)) hd1
      exact ⟨d2, hd2, L.sup_le ha2 (L.le_trans hle1 hd12)⟩
  obtain ⟨d, hd, hle⟩ := hbound F hF_mem
  exact ⟨d, hd, L.le_trans hF_cov hle⟩

lemma VietorisRelations.box_mono {L M : Frame} {b d : L.Carrier → M.Carrier}
    (hr : VietorisRelations L M b d) {x y : L.Carrier} (hxy : L.le x y) :
    M.le (b x) (b y) := by
  have hinf : L.inf x y = x := L.le_antisymm (L.inf_le_left _ _) (L.le_inf (L.le_refl x) hxy)
  have hm := hr.box_inf x y
  rw [hinf] at hm
  rw [hm]
  exact M.inf_le_right _ _

lemma VietorisRelations.diam_mono {L M : Frame} {b d : L.Carrier → M.Carrier}
    (hr : VietorisRelations L M b d) {x y : L.Carrier} (hxy : L.le x y) :
    M.le (d x) (d y) := by
  have hsup : L.sup x y = y := L.le_antisymm (L.sup_le hxy (L.le_refl y)) (L.le_sup_right _ _)
  have hm := hr.diam_sSup (fun z => z = x ∨ z = y)
  change d (L.sup x y) = _ at hm
  rw [hsup] at hm
  rw [hm]
  exact M.le_sSup ⟨x, Or.inl rfl, rfl⟩

lemma VietorisRelations.diam_bot {L M : Frame} {b d : L.Carrier → M.Carrier}
    (hr : VietorisRelations L M b d) : d L.bot = M.bot := by
  unfold Frame.bot
  rw [hr.diam_sSup]
  apply M.le_antisymm
  · exact M.sSup_le fun _ ⟨_, hf, _⟩ => False.elim hf
  · exact M.bot_le _

lemma VietorisRelations.diam_sup {L M : Frame} {b d : L.Carrier → M.Carrier}
    (hr : VietorisRelations L M b d) (x y : L.Carrier) :
    d (L.sup x y) = M.sup (d x) (d y) := by
  unfold Frame.sup
  rw [hr.diam_sSup]
  apply M.le_antisymm
  · refine M.sSup_le ?_
    rintro _ ⟨a, rfl | rfl, rfl⟩
    · exact M.le_sup_left _ _
    · exact M.le_sup_right _ _
  · exact M.sup_le
      (M.le_sSup ⟨x, Or.inl rfl, rfl⟩)
      (M.le_sSup ⟨y, Or.inr rfl, rfl⟩)

lemma VietorisRelations.diam_listSup {L M : Frame} {b d : L.Carrier → M.Carrier}
    (hr : VietorisRelations L M b d) (xs : List L.Carrier) :
    d (L.listSup xs) = M.listSup (xs.map d) := by
  induction xs with
  | nil => exact hr.diam_bot
  | cons a tl ih =>
    simp only [Frame.listSup, List.map_cons, hr.diam_sup, ih]

/-! ### Converse Direction: `IsCompact V.frame → IsCompact L` -/

lemma compact_of_vietoris_compact (L : Frame) (V : VietorisFrame L)
    (hV : IsCompact V.frame) : IsCompact L := by
  have hid_rel : VietorisRelations L L id id := {
    box_top := rfl
    box_inf := fun _ _ => rfl
    box_dirSup := fun D _ => by
      apply L.le_antisymm
      · exact L.sSup_le fun d hd => L.le_sSup ⟨d, hd, rfl⟩
      · exact L.sSup_le fun _ ⟨d, hd, hEq⟩ => hEq ▸ L.le_sSup hd
    diam_sSup := fun S => by
      apply L.le_antisymm
      · exact L.sSup_le fun a ha => L.le_sSup ⟨a, ha, rfl⟩
      · exact L.sSup_le fun _ ⟨a, ha, hEq⟩ => hEq ▸ L.le_sSup ha
    box_sup_le := fun _ _ => L.le_refl _
    box_inf_diam_le := fun _ _ => L.le_refl _
  }
  obtain ⟨counit, ⟨hc_box, _⟩, _⟩ := V.univ L id id hid_rel
  intro S hS
  let D : L.Carrier → Prop := fun d => ∃ F : List L.Carrier, (∀ x ∈ F, S x) ∧ d = L.listSup F
  have hD_dir : L.IsDirected D := by
    refine ⟨⟨L.bot, [], ((fun _ h => by cases h)), rfl⟩, ?_⟩
    rintro _ _ ⟨F1, hF1, rfl⟩ ⟨F2, hF2, rfl⟩
    refine ⟨L.listSup (F1 ++ F2), ⟨F1 ++ F2, ?_, rfl⟩, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with h1 | h2
      · exact hF1 x h1
      · exact hF2 x h2
    · rw [L.listSup_append]; exact L.le_sup_left _ _
    · rw [L.listSup_append]; exact L.le_sup_right _ _
  have hD_top : L.sSup D = L.top := by
    apply L.le_antisymm (L.le_top _)
    refine L.le_trans hS (L.sSup_le fun x hx => ?_)
    have hxD : D (L.listSup [x]) := ⟨[x], fun y hy => by simp at hy; exact hy ▸ hx, rfl⟩
    have hle : L.le x (L.listSup [x]) := L.le_listSup (by simp)
    exact L.le_trans hle (L.le_sSup hxD)
  have hV_cov : V.frame.le V.frame.top (V.frame.sSup (fun y => ∃ d, D d ∧ y = V.box d)) := by
    rw [← V.rel.box_dirSup D hD_dir, hD_top, V.rel.box_top]
    exact V.frame.le_refl _
  obtain ⟨G, hG_mem, hG_cov⟩ := hV _ hV_cov
  have hc_cov := counit.mono hG_cov
  rw [counit.map_top, counit.map_listSup] at hc_cov
  have hcollect : ∀ xs : List V.frame.Carrier,
      (∀ y ∈ xs, ∃ d, D d ∧ y = V.box d) →
      ∃ F : List L.Carrier, (∀ x ∈ F, S x) ∧ L.le (L.listSup (xs.map counit.toFun)) (L.listSup F) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨[], ((fun _ h => by cases h)), L.le_refl _⟩
    | cons y tl ih =>
      intro hmem
      obtain ⟨Ftl, hFtl_mem, hFtl_le⟩ := ih fun z hz => hmem z (by simp [hz])
      obtain ⟨d, ⟨Fy, hFy_mem, rfl⟩, rfl⟩ := hmem y (by simp)
      refine ⟨Fy ++ Ftl, ?_, ?_⟩
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hFy_mem x h1
        · exact hFtl_mem x h2
      · simp only [List.map_cons, Frame.listSup, hc_box, id_eq, L.listSup_append]
        exact L.sup_mono (L.le_refl _) hFtl_le
  obtain ⟨F, hF_mem, hF_le⟩ := hcollect G hG_mem
  exact ⟨F, hF_mem, L.le_trans hc_cov hF_le⟩

/-! ### Constructive Preframe Construction of the Vietoris Frame `V0(L)` -/

section ConcreteVietoris

variable (L : Frame)

abbrev Clause := List L.Carrier × L.Carrier
abbrev CNF := List (Clause L)

def clauseJoin (c1 c2 : Clause L) : Clause L :=
  (c1.1 ++ c2.1, L.sup c1.2 c2.2)

def clauseBot : Clause L :=
  ([], L.bot)

def cnfBot : CNF L :=
  [clauseBot L]

def cnfSup (Γ1 Γ2 : CNF L) : CNF L :=
  Γ1.flatMap fun c1 => Γ2.map fun c2 => clauseJoin L c1 c2

def ClauseLe (c1 c2 : Clause L) : Prop :=
  (∀ a1 ∈ c1.1, ∃ a2 ∈ c2.1, L.le a1 a2) ∧ L.le c1.2 c2.2

def CNFLe (Γ1 Γ2 : CNF L) : Prop :=
  ∀ c2 ∈ Γ2, ∃ c1 ∈ Γ1, ClauseLe L c1 c2

lemma clauseLe_refl (c : Clause L) : ClauseLe L c c :=
  ⟨fun a ha => ⟨a, ha, L.le_refl a⟩, L.le_refl c.2⟩

lemma clauseLe_trans {c1 c2 c3 : Clause L}
    (h12 : ClauseLe L c1 c2) (h23 : ClauseLe L c2 c3) : ClauseLe L c1 c3 :=
  ⟨fun a1 ha1 =>
    let ⟨a2, ha2, h1⟩ := h12.1 a1 ha1
    let ⟨a3, ha3, h2⟩ := h23.1 a2 ha2
    ⟨a3, ha3, L.le_trans h1 h2⟩,
   L.le_trans h12.2 h23.2⟩

lemma clauseLe_join {c1 c2 d1 d2 : Clause L}
    (hc : ClauseLe L c1 c2) (hd : ClauseLe L d1 d2) :
    ClauseLe L (clauseJoin L c1 d1) (clauseJoin L c2 d2) := by
  refine ⟨fun a ha => ?_, L.sup_mono hc.2 hd.2⟩
  rw [clauseJoin, List.mem_append] at ha
  rcases ha with h1 | h2
  · obtain ⟨a', ha', hle⟩ := hc.1 a h1
    exact ⟨a', by simp [clauseJoin, ha'], hle⟩
  · obtain ⟨a', ha', hle⟩ := hd.1 a h2
    exact ⟨a', by simp [clauseJoin, ha'], hle⟩

lemma clauseLe_join_comm (c1 c2 : Clause L) :
    ClauseLe L (clauseJoin L c1 c2) (clauseJoin L c2 c1) := by
  refine ⟨fun a ha => ?_, by simp only [clauseJoin]; rw [L.sup_comm]; exact L.le_refl _⟩
  rw [clauseJoin, List.mem_append] at ha
  rcases ha with h1 | h2
  · exact ⟨a, by simp [clauseJoin, h1], L.le_refl a⟩
  · exact ⟨a, by simp [clauseJoin, h2], L.le_refl a⟩

lemma cnfLe_refl (Γ : CNF L) : CNFLe L Γ Γ :=
  fun c hc => ⟨c, hc, clauseLe_refl L c⟩

lemma cnfLe_trans {Γ1 Γ2 Γ3 : CNF L}
    (h12 : CNFLe L Γ1 Γ2) (h23 : CNFLe L Γ2 Γ3) : CNFLe L Γ1 Γ3 :=
  fun c3 hc3 =>
    let ⟨c2, hc2, h2⟩ := h23 c3 hc3
    let ⟨c1, hc1, h1⟩ := h12 c2 hc2
    ⟨c1, hc1, clauseLe_trans L h1 h2⟩

lemma cnfLe_append_left (Γ1 Γ2 : CNF L) : CNFLe L (Γ1 ++ Γ2) Γ1 :=
  fun c hc => ⟨c, List.mem_append_left Γ2 hc, clauseLe_refl L c⟩

lemma cnfLe_append_right (Γ1 Γ2 : CNF L) : CNFLe L (Γ1 ++ Γ2) Γ2 :=
  fun c hc => ⟨c, List.mem_append_right Γ1 hc, clauseLe_refl L c⟩

lemma cnfLe_append {Γ1 Γ2 Δ1 Δ2 : CNF L}
    (h1 : CNFLe L Γ1 Δ1) (h2 : CNFLe L Γ2 Δ2) : CNFLe L (Γ1 ++ Γ2) (Δ1 ++ Δ2) := by
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with h | h
  · obtain ⟨c', hc', hle⟩ := h1 c h
    exact ⟨c', List.mem_append_left _ hc', hle⟩
  · obtain ⟨c', hc', hle⟩ := h2 c h
    exact ⟨c', List.mem_append_right _ hc', hle⟩

lemma cnfLe_dup (Γ : CNF L) : CNFLe L Γ (Γ ++ Γ) := by
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with h | h <;> exact ⟨c, h, clauseLe_refl L c⟩

lemma cnfLe_bot (Γ : CNF L) : CNFLe L (cnfBot L) Γ := by
  intro c _
  exact ⟨clauseBot L, by simp [cnfBot], ⟨((fun _ h => by cases h)), L.bot_le _⟩⟩

lemma cnfLe_sup_left (Γ1 Γ2 : CNF L) : CNFLe L Γ1 (cnfSup L Γ1 Γ2) := by
  intro c hc
  simp only [cnfSup, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨c1, hc1, c2, _, rfl⟩ := hc
  exact ⟨c1, hc1, ⟨fun a ha => ⟨a, by simp [clauseJoin, ha], L.le_refl a⟩, L.le_sup_left _ _⟩⟩

lemma cnfLe_sup_right (Γ1 Γ2 : CNF L) : CNFLe L Γ2 (cnfSup L Γ1 Γ2) := by
  intro c hc
  simp only [cnfSup, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨c1, _, c2, hc2, rfl⟩ := hc
  exact ⟨c2, hc2, ⟨fun a ha => ⟨a, by simp [clauseJoin, ha], L.le_refl a⟩, L.le_sup_right _ _⟩⟩

lemma cnfLe_sup_comm (Γ1 Γ2 : CNF L) : CNFLe L (cnfSup L Γ1 Γ2) (cnfSup L Γ2 Γ1) := by
  intro c hc
  simp only [cnfSup, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨c2, hc2, c1, hc1, rfl⟩ := hc
  exact ⟨clauseJoin L c1 c2, by simp only [cnfSup, List.mem_flatMap, List.mem_map]; exact ⟨c1, hc1, c2, hc2, rfl⟩,
    clauseLe_join_comm L c1 c2⟩

lemma cnfLe_sup_mono {Γ1 Γ2 Δ1 Δ2 : CNF L}
    (h1 : CNFLe L Γ1 Δ1) (h2 : CNFLe L Γ2 Δ2) : CNFLe L (cnfSup L Γ1 Γ2) (cnfSup L Δ1 Δ2) := by
  intro c hc
  simp only [cnfSup, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨d1, hd1, d2, hd2, rfl⟩ := hc
  obtain ⟨g1, hg1, h1'⟩ := h1 d1 hd1
  obtain ⟨g2, hg2, h2'⟩ := h2 d2 hd2
  exact ⟨clauseJoin L g1 g2, by simp only [cnfSup, List.mem_flatMap, List.mem_map]; exact ⟨g1, hg1, g2, hg2, rfl⟩,
    clauseLe_join L h1' h2'⟩

lemma cnfLe_append_sup (Γ Δ1 Δ2 : CNF L) :
    CNFLe L (Γ ++ cnfSup L Δ1 Δ2) (cnfSup L (Γ ++ Δ1) (Γ ++ Δ2)) := by
  intro c hc
  simp only [cnfSup, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨x, hx, y, hy, rfl⟩ := hc
  rw [List.mem_append] at hx hy
  rcases hx with hx | hx
  · exact ⟨x, List.mem_append_left _ hx,
      ⟨fun a ha => ⟨a, by simp [clauseJoin, ha], L.le_refl a⟩, L.le_sup_left _ _⟩⟩
  · rcases hy with hy | hy
    · exact ⟨y, List.mem_append_left _ hy,
        ⟨fun a ha => ⟨a, by simp [clauseJoin, ha], L.le_refl a⟩, L.le_sup_right _ _⟩⟩
    · exact ⟨clauseJoin L x y, List.mem_append_right _ (by simp only [cnfSup, List.mem_flatMap, List.mem_map]; exact ⟨x, hx, y, hy, rfl⟩),
        clauseLe_refl L _⟩

/-- Inductive preframe entailment relation on `CNF L`. -/
inductive Entails : CNF L → (CNF L → Prop) → Prop where
  | mem {Γ U} : U Γ → Entails Γ U
  | cut {Γ V U} : Entails Γ V → (∀ Δ, V Δ → Entails Δ U) → Entails Γ U
  | weaken {Γ Γ' U} : CNFLe L Γ Γ' → Entails Γ' U → Entails Γ U
  | box_top {A y Δ U} : Entails ((L.top :: A, y) :: Δ) U → Entails Δ U
  | box_inf {a1 a2 A y Δ U} :
      Entails ((L.inf a1 a2 :: A, y) :: Δ) U →
      Entails ((a1 :: A, y) :: (a2 :: A, y) :: Δ) U
  | box_sup {a1 a2 A y Δ U} :
      Entails ((a1 :: A, L.sup a2 y) :: Δ) U →
      Entails ((L.sup a1 a2 :: A, y) :: Δ) U
  | box_inf_diam {a b A y Δ U} :
      Entails ((A, L.sup (L.inf a b) y) :: Δ) U →
      Entails ((a :: A, y) :: (A, L.sup b y) :: Δ) U
  | box_dirSup {D A y Δ U} :
      L.IsDirected D →
      (∀ d, D d → Entails ((d :: A, y) :: Δ) U) →
      Entails ((L.sSup D :: A, y) :: Δ) U
  | diam_sSup {S A y Δ U} :
      (∀ F : List L.Carrier, (∀ s ∈ F, S s) →
        Entails ((A, L.sup (L.listSup F) y) :: Δ) U) →
      Entails ((A, L.sup (L.sSup S) y) :: Δ) U

lemma entails_mono {Γ : CNF L} {U V : CNF L → Prop}
    (h : Entails L Γ U) (hUV : ∀ Δ, U Δ → V Δ) : Entails L Γ V :=
  Entails.cut h fun _ hU => Entails.mem (hUV _ hU)

/-- Meet-stability of `Entails`. -/
lemma entails_append {Γ Θ : CNF L} {U : CNF L → Prop} (h : Entails L Γ U) :
    Entails L (Γ ++ Θ) (fun x => ∃ Δ, U Δ ∧ x = Δ ++ Θ) := by
  induction h with
  | mem hU => exact Entails.mem ⟨_, hU, rfl⟩
  | cut _ _ ih1 ih2 =>
    refine Entails.cut ih1 ?_
    rintro _ ⟨Δ, hV, rfl⟩
    exact ih2 Δ hV
  | weaken hle _ ih =>
    exact Entails.weaken (cnfLe_append L hle (cnfLe_refl L Θ)) ih
  | box_top _ ih => exact Entails.box_top ih
  | box_inf _ ih => exact Entails.box_inf ih
  | box_sup _ ih => exact Entails.box_sup ih
  | box_inf_diam _ ih => exact Entails.box_inf_diam ih
  | box_dirSup hD _ ih => exact Entails.box_dirSup hD ih
  | diam_sSup _ ih => exact Entails.diam_sSup ih

lemma cnfLe_cons_swap (c1 c2 : Clause L) (Γ : CNF L) :
    CNFLe L (c1 :: c2 :: Γ) (c2 :: c1 :: Γ) := by
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | h
  · exact ⟨c, by simp, clauseLe_refl L c⟩
  · exact ⟨c, by simp, clauseLe_refl L c⟩
  · exact ⟨c, by simp [h], clauseLe_refl L c⟩

lemma cnfLe_append_comm (Γ1 Γ2 : CNF L) : CNFLe L (Γ1 ++ Γ2) (Γ2 ++ Γ1) := by
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with h | h
  · exact ⟨c, List.mem_append_right _ h, clauseLe_refl L c⟩
  · exact ⟨c, List.mem_append_left _ h, clauseLe_refl L c⟩

/-- Helper: lifting `box_top` across a list of clauses `Δ`. -/
lemma entails_box_top_map (Δ : CNF L) (A : List L.Carrier) (y : L.Carrier) (Θ : CNF L)
    (U : CNF L → Prop)
    (h : Entails L (Δ.map (fun d => clauseJoin L d (L.top :: A, y)) ++ Θ) U) :
    Entails L Θ U := by
  induction Δ generalizing Θ with
  | nil => exact h
  | cons d tl ih =>
    refine ih Θ ?_
    simp only [List.map_cons, List.cons_append] at h
    have hle : CNFLe L ((L.top :: (d.1 ++ A), L.sup d.2 y) :: (tl.map (fun e => clauseJoin L e (L.top :: A, y)) ++ Θ))
        (clauseJoin L d (L.top :: A, y) :: (tl.map (fun e => clauseJoin L e (L.top :: A, y)) ++ Θ)) := by
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | htl
      · refine ⟨(L.top :: (d.1 ++ A), L.sup d.2 y), by simp, ?_, L.le_refl _⟩
        intro a ha
        simp only [List.mem_cons, List.mem_append] at ha
        rcases ha with rfl | hd | hA
        · exact ⟨L.top, by simp [clauseJoin], L.le_refl _⟩
        · exact ⟨a, by simp [clauseJoin, hd], L.le_refl a⟩
        · exact ⟨a, by simp [clauseJoin, hA], L.le_refl a⟩
      · exact ⟨c, by simp [htl], clauseLe_refl L c⟩
    exact Entails.box_top (Entails.weaken hle h)

/-- Helper: lifting `box_inf` across a list of clauses `Δ`. -/
lemma entails_box_inf_map (Δ : CNF L) (a1 a2 : L.Carrier) (A : List L.Carrier) (y : L.Carrier)
    (Θ : CNF L) (U : CNF L → Prop)
    (h : Entails L (Δ.map (fun d => clauseJoin L d (L.inf a1 a2 :: A, y)) ++ Θ) U) :
    Entails L (Δ.map (fun d => clauseJoin L d (a1 :: A, y)) ++
      Δ.map (fun d => clauseJoin L d (a2 :: A, y)) ++ Θ) U := by
  induction Δ generalizing Θ with
  | nil => exact h
  | cons d tl ih =>
    simp only [List.map_cons, List.cons_append] at h ⊢
    have hstep0 : CNFLe L
        (clauseJoin L d (a1 :: A, y) ::
          (tl.map (fun e => clauseJoin L e (a1 :: A, y)) ++
            (clauseJoin L d (a2 :: A, y) :: tl.map (fun e => clauseJoin L e (a2 :: A, y))) ++ Θ))
        ((a1 :: (d.1 ++ A), L.sup d.2 y) :: (a2 :: (d.1 ++ A), L.sup d.2 y) ::
          (tl.map (fun e => clauseJoin L e (a1 :: A, y)) ++
            tl.map (fun e => clauseJoin L e (a2 :: A, y)) ++ Θ)) := by
      intro c hc
      simp only [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | rfl | (htl1 | htl2) | hΘ
      · refine ⟨clauseJoin L d (a1 :: A, y), by simp, ?_, L.le_refl _⟩
        intro a ha
        simp only [clauseJoin, List.mem_append, List.mem_cons] at ha
        rcases ha with hd | rfl | hA
        · exact ⟨a, by simp only [List.mem_cons, List.mem_append, hd, true_or, or_true], L.le_refl a⟩
        · exact ⟨a, by simp only [List.mem_cons, List.mem_append, true_or, or_true], L.le_refl a⟩
        · exact ⟨a, by simp only [List.mem_cons, List.mem_append, hA, true_or, or_true], L.le_refl a⟩
      · refine ⟨clauseJoin L d (a2 :: A, y), by simp, ?_, L.le_refl _⟩
        intro a ha
        simp only [clauseJoin, List.mem_append, List.mem_cons] at ha
        rcases ha with hd | rfl | hA
        · exact ⟨a, by simp only [List.mem_cons, List.mem_append, hd, true_or, or_true], L.le_refl a⟩
        · exact ⟨a, by simp only [List.mem_cons, List.mem_append, true_or, or_true], L.le_refl a⟩
        · exact ⟨a, by simp only [List.mem_cons, List.mem_append, hA, true_or, or_true], L.le_refl a⟩
      · exact ⟨c, by simp [htl1], clauseLe_refl L c⟩
      · exact ⟨c, by simp [htl2], clauseLe_refl L c⟩
      · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩
    refine Entails.weaken hstep0 (Entails.box_inf ?_)
    refine Entails.weaken (cnfLe_append_comm L [(L.inf a1 a2 :: (d.1 ++ A), L.sup d.2 y)] _) ?_
    have hshift : Entails L
        (tl.map (fun e => clauseJoin L e (L.inf a1 a2 :: A, y)) ++
          ((L.inf a1 a2 :: (d.1 ++ A), L.sup d.2 y) :: Θ)) U := by
      refine Entails.weaken ?_ h
      intro c hc
      simp only [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | htl | hΘ
      · refine ⟨(L.inf a1 a2 :: (d.1 ++ A), L.sup d.2 y), by simp, ?_, L.le_refl _⟩
        intro a ha
        simp only [List.mem_cons, List.mem_append] at ha
        rcases ha with rfl | hd | hA
        · exact ⟨L.inf a1 a2, by simp [clauseJoin], L.le_refl _⟩
        · exact ⟨a, by simp [clauseJoin, hd], L.le_refl a⟩
        · exact ⟨a, by simp [clauseJoin, hA], L.le_refl a⟩
      · exact ⟨c, by simp [htl], clauseLe_refl L c⟩
      · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩
    have hrec := ih ((L.inf a1 a2 :: (d.1 ++ A), L.sup d.2 y) :: Θ) hshift
    refine Entails.weaken ?_ hrec
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with (htl1 | htl2) | rfl | hΘ
    · exact ⟨c, by simp [htl1], clauseLe_refl L c⟩
    · exact ⟨c, by simp [htl2], clauseLe_refl L c⟩
    · exact ⟨_, by simp only [List.mem_cons, List.mem_append, true_or, or_true], clauseLe_refl L _⟩
    · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩

/-- Helper: lifting `box_sup` across a list of clauses `Δ`. -/
lemma entails_box_sup_map (Δ : CNF L) (a1 a2 : L.Carrier) (A : List L.Carrier) (y : L.Carrier)
    (Θ : CNF L) (U : CNF L → Prop)
    (h : Entails L (Δ.map (fun d => clauseJoin L d (a1 :: A, L.sup a2 y)) ++ Θ) U) :
    Entails L (Δ.map (fun d => clauseJoin L d (L.sup a1 a2 :: A, y)) ++ Θ) U := by
  induction Δ generalizing Θ with
  | nil => exact h
  | cons d tl ih =>
    simp only [List.map_cons, List.cons_append] at h ⊢
    have hle0 : CNFLe L
        (clauseJoin L d (L.sup a1 a2 :: A, y) :: (tl.map (fun e => clauseJoin L e (L.sup a1 a2 :: A, y)) ++ Θ))
        ((L.sup a1 a2 :: (d.1 ++ A), L.sup d.2 y) :: (tl.map (fun e => clauseJoin L e (L.sup a1 a2 :: A, y)) ++ Θ)) := by
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hrest
      · refine ⟨clauseJoin L d (L.sup a1 a2 :: A, y), by simp, ?_, L.le_refl _⟩
        intro a ha
        simp only [clauseJoin, List.mem_append, List.mem_cons] at ha
        rcases ha with hd | rfl | hA
        · exact ⟨a, by simp [hd], L.le_refl a⟩
        · exact ⟨L.sup a1 a2, by simp, L.le_refl _⟩
        · exact ⟨a, by simp [hA], L.le_refl a⟩
      · exact ⟨c, by simp [hrest], clauseLe_refl L c⟩
    refine Entails.weaken hle0 (Entails.box_sup ?_)
    have hshift : Entails L
        (tl.map (fun e => clauseJoin L e (a1 :: A, L.sup a2 y)) ++
          ((a1 :: (d.1 ++ A), L.sup a2 (L.sup d.2 y)) :: Θ)) U := by
      refine Entails.weaken ?_ h
      intro c hc
      simp only [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | htl | hΘ
      · refine ⟨(a1 :: (d.1 ++ A), L.sup a2 (L.sup d.2 y)), by simp, ?_, ?_⟩
        · intro a ha
          simp only [List.mem_cons, List.mem_append] at ha
          rcases ha with rfl | hd | hA
          · exact ⟨a, by simp only [clauseJoin, List.mem_append, List.mem_cons, true_or, or_true], L.le_refl a⟩
          · exact ⟨a, by simp only [clauseJoin, List.mem_append, List.mem_cons, hd, true_or, or_true], L.le_refl a⟩
          · exact ⟨a, by simp only [clauseJoin, List.mem_append, List.mem_cons, hA, true_or, or_true], L.le_refl a⟩
        · rw [L.sup_comm a2 (L.sup d.2 y), L.sup_assoc, L.sup_comm y a2]
          exact L.le_refl _
      · exact ⟨c, by simp [htl], clauseLe_refl L c⟩
      · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩
    have hrec := ih ((a1 :: (d.1 ++ A), L.sup a2 (L.sup d.2 y)) :: Θ) hshift
    refine Entails.weaken ?_ hrec
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with htl | rfl | hΘ
    · exact ⟨c, by simp [htl], clauseLe_refl L c⟩
    · exact ⟨_, by simp only [List.mem_cons, List.mem_append, true_or, or_true], clauseLe_refl L _⟩
    · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩

/-- Helper: lifting `box_inf_diam` across a list of clauses `Δ`. -/
lemma entails_box_inf_diam_map (Δ : CNF L) (a b : L.Carrier) (A : List L.Carrier) (y : L.Carrier)
    (Θ : CNF L) (U : CNF L → Prop)
    (h : Entails L (Δ.map (fun d => clauseJoin L d (A, L.sup (L.inf a b) y)) ++ Θ) U) :
    Entails L (Δ.map (fun d => clauseJoin L d (a :: A, y)) ++
      Δ.map (fun d => clauseJoin L d (A, L.sup b y)) ++ Θ) U := by
  induction Δ generalizing Θ with
  | nil => exact h
  | cons d tl ih =>
    simp only [List.map_cons, List.cons_append] at h ⊢
    have hstep0 : CNFLe L
        (clauseJoin L d (a :: A, y) ::
          (tl.map (fun e => clauseJoin L e (a :: A, y)) ++
            (clauseJoin L d (A, L.sup b y) :: tl.map (fun e => clauseJoin L e (A, L.sup b y))) ++ Θ))
        ((a :: (d.1 ++ A), L.sup d.2 y) :: (d.1 ++ A, L.sup b (L.sup d.2 y)) ::
          (tl.map (fun e => clauseJoin L e (a :: A, y)) ++
            tl.map (fun e => clauseJoin L e (A, L.sup b y)) ++ Θ)) := by
      intro c hc
      simp only [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | rfl | (htl1 | htl2) | hΘ
      · refine ⟨clauseJoin L d (a :: A, y), by simp, ?_, L.le_refl _⟩
        intro x hx
        simp only [clauseJoin, List.mem_append, List.mem_cons] at hx
        rcases hx with hd | rfl | hA
        · exact ⟨x, by simp only [List.mem_cons, List.mem_append, hd, true_or, or_true], L.le_refl x⟩
        · exact ⟨x, by simp only [List.mem_cons, List.mem_append, true_or, or_true], L.le_refl x⟩
        · exact ⟨x, by simp only [List.mem_cons, List.mem_append, hA, true_or, or_true], L.le_refl x⟩
      · refine ⟨clauseJoin L d (A, L.sup b y), by simp, ?_, ?_⟩
        · intro x hx
          exact ⟨x, hx, L.le_refl x⟩
        · rw [L.sup_comm b (L.sup d.2 y), L.sup_assoc, L.sup_comm y b]
          exact L.le_refl _
      · exact ⟨c, by simp [htl1], clauseLe_refl L c⟩
      · exact ⟨c, by simp [htl2], clauseLe_refl L c⟩
      · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩
    refine Entails.weaken hstep0 (Entails.box_inf_diam ?_)
    have hshift : Entails L
        (tl.map (fun e => clauseJoin L e (A, L.sup (L.inf a b) y)) ++
          ((d.1 ++ A, L.sup (L.inf a b) (L.sup d.2 y)) :: Θ)) U := by
      refine Entails.weaken ?_ h
      intro c hc
      simp only [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | htl | hΘ
      · refine ⟨(d.1 ++ A, L.sup (L.inf a b) (L.sup d.2 y)), by simp, ?_, ?_⟩
        · intro x hx; exact ⟨x, hx, L.le_refl x⟩
        · rw [L.sup_comm (L.inf a b) (L.sup d.2 y), L.sup_assoc, L.sup_comm y (L.inf a b)]
          exact L.le_refl _
      · exact ⟨c, by simp [htl], clauseLe_refl L c⟩
      · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩
    have hrec := ih ((d.1 ++ A, L.sup (L.inf a b) (L.sup d.2 y)) :: Θ) hshift
    refine Entails.weaken ?_ hrec
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with (htl1 | htl2) | rfl | hΘ
    · exact ⟨c, by simp [htl1], clauseLe_refl L c⟩
    · exact ⟨c, by simp [htl2], clauseLe_refl L c⟩
    · exact ⟨_, by simp only [List.mem_cons, List.mem_append, true_or, or_true], clauseLe_refl L _⟩
    · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩

/-- Helper: lifting `box_dirSup` across a nonempty list of clauses `Δ`. -/
lemma entails_box_dirSup_map {D : L.Carrier → Prop} (hD : L.IsDirected D)
    (Δ : CNF L) (A : List L.Carrier) (y : L.Carrier) (Θ : CNF L) (U : CNF L → Prop)
    (h : ∀ d, D d → Entails L (Δ.map (fun e => clauseJoin L e (d :: A, y)) ++ Θ) U) :
    ∀ hne : Δ ≠ [], Entails L (Δ.map (fun e => clauseJoin L e (L.sSup D :: A, y)) ++ Θ) U := by
  induction Δ generalizing Θ with
  | nil => intro hne; exact absurd rfl hne
  | cons e0 tl ih =>
    intro _
    simp only [List.map_cons, List.cons_append]
    have hle0 : CNFLe L
        (clauseJoin L e0 (L.sSup D :: A, y) :: (tl.map (fun e => clauseJoin L e (L.sSup D :: A, y)) ++ Θ))
        ((L.sSup D :: (e0.1 ++ A), L.sup e0.2 y) :: (tl.map (fun e => clauseJoin L e (L.sSup D :: A, y)) ++ Θ)) := by
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hrest
      · refine ⟨clauseJoin L e0 (L.sSup D :: A, y), by simp, ?_, L.le_refl _⟩
        intro a ha
        simp only [clauseJoin, List.mem_append, List.mem_cons] at ha
        rcases ha with he | rfl | hA
        · exact ⟨a, by simp [he], L.le_refl a⟩
        · exact ⟨L.sSup D, by simp, L.le_refl _⟩
        · exact ⟨a, by simp [hA], L.le_refl a⟩
      · exact ⟨c, by simp [hrest], clauseLe_refl L c⟩
    refine Entails.weaken hle0 (Entails.box_dirSup hD fun d0 hd0 => ?_)
    cases tl with
    | nil =>
      refine Entails.weaken ?_ (h d0 hd0)
      intro c hc
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons] at hc
      rcases hc with rfl | hΘ
      · refine ⟨(d0 :: (e0.1 ++ A), L.sup e0.2 y), by simp, ?_, L.le_refl _⟩
        intro a ha
        simp only [List.mem_cons, List.mem_append] at ha
        rcases ha with rfl | he | hA
        · exact ⟨a, by simp only [clauseJoin, List.mem_append, List.mem_cons, true_or, or_true], L.le_refl a⟩
        · exact ⟨a, by simp only [clauseJoin, List.mem_append, List.mem_cons, he, true_or, or_true], L.le_refl a⟩
        · exact ⟨a, by simp only [clauseJoin, List.mem_append, List.mem_cons, hA, true_or, or_true], L.le_refl a⟩
      · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩
    | cons e1 tl' =>
      have hsub : ∀ d1, D d1 →
          Entails L ((e1 :: tl').map (fun e => clauseJoin L e (d1 :: A, y)) ++
            ((d0 :: (e0.1 ++ A), L.sup e0.2 y) :: Θ)) U := by
        intro d1 hd1
        obtain ⟨dz, hdz, hd0z, hd1z⟩ := hD.2 d0 d1 hd0 hd1
        refine Entails.weaken ?_ (h dz hdz)
        intro c hc
        simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hc
        rcases hc with rfl | rfl | htl | hΘ
        · refine ⟨(d0 :: (e0.1 ++ A), L.sup e0.2 y), by simp, ?_, L.le_refl _⟩
          intro a ha
          simp only [List.mem_cons, List.mem_append] at ha
          rcases ha with rfl | he | hA
          · exact ⟨dz, by simp [clauseJoin], hd0z⟩
          · exact ⟨a, by simp [clauseJoin, he], L.le_refl a⟩
          · exact ⟨a, by simp [clauseJoin, hA], L.le_refl a⟩
        · refine ⟨clauseJoin L e1 (d1 :: A, y), by simp, ?_, L.le_refl _⟩
          intro a ha
          simp only [clauseJoin, List.mem_append, List.mem_cons] at ha
          rcases ha with he | rfl | hA
          · exact ⟨a, by simp [clauseJoin, he], L.le_refl a⟩
          · exact ⟨dz, by simp [clauseJoin], hd1z⟩
          · exact ⟨a, by simp [clauseJoin, hA], L.le_refl a⟩
        · rw [List.mem_map] at htl
          obtain ⟨e, he, rfl⟩ := htl
          refine ⟨clauseJoin L e (d1 :: A, y), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)), ?_, L.le_refl _⟩
          intro a ha
          simp only [clauseJoin, List.mem_append, List.mem_cons] at ha
          rcases ha with he' | rfl | hA
          · exact ⟨a, by simp [clauseJoin, he'], L.le_refl a⟩
          · exact ⟨dz, by simp [clauseJoin], hd1z⟩
          · exact ⟨a, by simp [clauseJoin, hA], L.le_refl a⟩
        · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩
      have hrec := ih ((d0 :: (e0.1 ++ A), L.sup e0.2 y) :: Θ) hsub (by simp)
      refine Entails.weaken ?_ hrec
      intro c hc
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | htl | rfl | hΘ
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_self ..)), clauseLe_refl L _⟩
      · exact ⟨c, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _ htl)), clauseLe_refl L c⟩
      · exact ⟨_, List.mem_cons_self .., clauseLe_refl L _⟩
      · exact ⟨c, List.mem_cons_of_mem _ (List.mem_append_right _ hΘ), clauseLe_refl L c⟩

/-- Helper: lifting `diam_sSup` across a nonempty list of clauses `Δ`. -/
lemma entails_diam_sSup_map (S : L.Carrier → Prop)
    (Δ : CNF L) (A : List L.Carrier) (y : L.Carrier) (Θ : CNF L) (U : CNF L → Prop)
    (h : ∀ F : List L.Carrier, (∀ s ∈ F, S s) →
      Entails L (Δ.map (fun e => clauseJoin L e (A, L.sup (L.listSup F) y)) ++ Θ) U) :
    ∀ hne : Δ ≠ [], Entails L (Δ.map (fun e => clauseJoin L e (A, L.sup (L.sSup S) y)) ++ Θ) U := by
  induction Δ generalizing Θ with
  | nil => intro hne; exact absurd rfl hne
  | cons e0 tl ih =>
    intro _
    simp only [List.map_cons, List.cons_append]
    have hle0 : CNFLe L
        (clauseJoin L e0 (A, L.sup (L.sSup S) y) :: (tl.map (fun e => clauseJoin L e (A, L.sup (L.sSup S) y)) ++ Θ))
        ((e0.1 ++ A, L.sup (L.sSup S) (L.sup e0.2 y)) :: (tl.map (fun e => clauseJoin L e (A, L.sup (L.sSup S) y)) ++ Θ)) := by
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hrest
      · refine ⟨clauseJoin L e0 (A, L.sup (L.sSup S) y), by simp, ?_, ?_⟩
        · intro a ha; exact ⟨a, ha, L.le_refl a⟩
        · rw [L.sup_comm (L.sSup S) (L.sup e0.2 y), L.sup_assoc, L.sup_comm y (L.sSup S)]
          exact L.le_refl _
      · exact ⟨c, by simp [hrest], clauseLe_refl L c⟩
    refine Entails.weaken hle0 (Entails.diam_sSup fun F0 hF0 => ?_)
    cases tl with
    | nil =>
      refine Entails.weaken ?_ (h F0 hF0)
      intro c hc
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons] at hc
      rcases hc with rfl | hΘ
      · refine ⟨(e0.1 ++ A, L.sup (L.listSup F0) (L.sup e0.2 y)), by simp, ?_, ?_⟩
        · intro a ha; exact ⟨a, ha, L.le_refl a⟩
        · rw [L.sup_comm (L.listSup F0) (L.sup e0.2 y), L.sup_assoc, L.sup_comm y (L.listSup F0)]
          exact L.le_refl _
      · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩
    | cons e1 tl' =>
      have hsub : ∀ F1 : List L.Carrier, (∀ s ∈ F1, S s) →
          Entails L ((e1 :: tl').map (fun e => clauseJoin L e (A, L.sup (L.listSup F1) y)) ++
            ((e0.1 ++ A, L.sup (L.listSup F0) (L.sup e0.2 y)) :: Θ)) U := by
        intro F1 hF1
        have hF01 : ∀ s ∈ F0 ++ F1, S s := by
          intro s hs
          rw [List.mem_append] at hs
          rcases hs with h0 | h1
          · exact hF0 s h0
          · exact hF1 s h1
        have hle01 : L.le (L.listSup F0) (L.listSup (F0 ++ F1)) := by
          rw [L.listSup_append]; exact L.le_sup_left _ _
        have hle11 : L.le (L.listSup F1) (L.listSup (F0 ++ F1)) := by
          rw [L.listSup_append]; exact L.le_sup_right _ _
        refine Entails.weaken ?_ (h (F0 ++ F1) hF01)
        intro c hc
        simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hc
        rcases hc with rfl | rfl | htl | hΘ
        · refine ⟨(e0.1 ++ A, L.sup (L.listSup F0) (L.sup e0.2 y)), by simp, ?_, ?_⟩
          · intro a ha; exact ⟨a, ha, L.le_refl a⟩
          · rw [L.sup_comm (L.listSup F0) (L.sup e0.2 y), L.sup_assoc, L.sup_comm y (L.listSup F0)]
            exact L.sup_mono (L.le_refl _) (L.sup_mono hle01 (L.le_refl _))
        · refine ⟨clauseJoin L e1 (A, L.sup (L.listSup F1) y), by simp, ?_, ?_⟩
          · intro a ha; exact ⟨a, ha, L.le_refl a⟩
          · exact L.sup_mono (L.le_refl _) (L.sup_mono hle11 (L.le_refl _))
        · rw [List.mem_map] at htl
          obtain ⟨e, he, rfl⟩ := htl
          refine ⟨clauseJoin L e (A, L.sup (L.listSup F1) y), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)), ?_, ?_⟩
          · intro a ha; exact ⟨a, ha, L.le_refl a⟩
          · exact L.sup_mono (L.le_refl _) (L.sup_mono hle11 (L.le_refl _))
        · exact ⟨c, by simp [hΘ], clauseLe_refl L c⟩
      have hrec := ih ((e0.1 ++ A, L.sup (L.listSup F0) (L.sup e0.2 y)) :: Θ) hsub (by simp)
      refine Entails.weaken ?_ hrec
      intro c hc
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | htl | rfl | hΘ
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_self ..)), clauseLe_refl L _⟩
      · exact ⟨c, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _ htl)), clauseLe_refl L c⟩
      · exact ⟨_, List.mem_cons_self .., clauseLe_refl L _⟩
      · exact ⟨c, List.mem_cons_of_mem _ (List.mem_append_right _ hΘ), clauseLe_refl L c⟩

/-- Join-stability of `Entails` with a nonempty CNF `Δ`. -/
lemma entails_cnfSup_nonempty {Δ Γ : CNF L} (hne : Δ ≠ []) {U : CNF L → Prop}
    (h : Entails L Γ U) :
    Entails L (cnfSup L Δ Γ) (fun x => ∃ Θ, U Θ ∧ x = cnfSup L Δ Θ) := by
  have hcons : ∀ (c : Clause L) (rest : CNF L),
      CNFLe L (cnfSup L Δ (c :: rest)) (Δ.map (fun e => clauseJoin L e c) ++ cnfSup L Δ rest) ∧
      CNFLe L (Δ.map (fun e => clauseJoin L e c) ++ cnfSup L Δ rest) (cnfSup L Δ (c :: rest)) := by
    intro c rest
    constructor
    · intro x hx
      simp only [List.mem_append, List.mem_map, cnfSup, List.mem_flatMap] at hx
      rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, r, hr, rfl⟩
      · exact ⟨clauseJoin L e c, by simp only [cnfSup, List.mem_flatMap, List.mem_map]; exact ⟨e, he, c, by simp, rfl⟩, clauseLe_refl L _⟩
      · exact ⟨clauseJoin L e r, by simp only [cnfSup, List.mem_flatMap, List.mem_map]; exact ⟨e, he, r, by simp [hr], rfl⟩, clauseLe_refl L _⟩
    · intro x hx
      simp only [cnfSup, List.mem_flatMap, List.mem_map, List.mem_cons] at hx
      obtain ⟨e, he, r, rfl | hr, rfl⟩ := hx
      · exact ⟨clauseJoin L e r, List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩), clauseLe_refl L _⟩
      · exact ⟨clauseJoin L e r, List.mem_append_right _ (by simp only [cnfSup, List.mem_flatMap, List.mem_map]; exact ⟨e, he, r, hr, rfl⟩), clauseLe_refl L _⟩
  induction h with
  | mem hU => exact Entails.mem ⟨_, hU, rfl⟩
  | cut _ _ ih1 ih2 =>
    refine Entails.cut ih1 ?_
    rintro _ ⟨Θ, hV, rfl⟩
    exact ih2 Θ hV
  | weaken hle _ ih =>
    exact Entails.weaken (cnfLe_sup_mono L (cnfLe_refl L Δ) hle) ih
  | @box_top A y rest U _ ih =>
    exact entails_box_top_map L Δ A y (cnfSup L Δ rest) _ (Entails.weaken (hcons _ _).2 ih)
  | @box_inf a1 a2 A y rest U _ ih =>
    have h1 := entails_box_inf_map L Δ a1 a2 A y (cnfSup L Δ rest) _ (Entails.weaken (hcons _ _).2 ih)
    refine Entails.weaken ?_ h1
    refine cnfLe_trans L (hcons _ _).1 ?_
    intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | hrest
    · exact ⟨clauseJoin L e (a1 :: A, y), List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩), clauseLe_refl L _⟩
    · exact ⟨clauseJoin L e (a2 :: A, y),
        List.mem_append_right _ (by simp only [cnfSup, List.mem_flatMap, List.mem_map]; exact ⟨e, he, (a2 :: A, y), by simp, rfl⟩),
        clauseLe_refl L _⟩
    · exact ⟨x, List.mem_append_right _ (by
        simp only [cnfSup, List.mem_flatMap, List.mem_map] at hrest ⊢
        obtain ⟨e, he, r, hr, rfl⟩ := hrest
        exact ⟨e, he, r, by simp [hr], rfl⟩), clauseLe_refl L x⟩
  | @box_sup a1 a2 A y rest U _ ih =>
    exact Entails.weaken (hcons _ _).1
      (entails_box_sup_map L Δ a1 a2 A y (cnfSup L Δ rest) _ (Entails.weaken (hcons _ _).2 ih))
  | @box_inf_diam a b A y rest U _ ih =>
    have h1 := entails_box_inf_diam_map L Δ a b A y (cnfSup L Δ rest) _ (Entails.weaken (hcons _ _).2 ih)
    refine Entails.weaken ?_ h1
    refine cnfLe_trans L (hcons _ _).1 ?_
    intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | hrest
    · exact ⟨clauseJoin L e (a :: A, y), List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩), clauseLe_refl L _⟩
    · exact ⟨clauseJoin L e (A, L.sup b y),
        List.mem_append_right _ (by simp only [cnfSup, List.mem_flatMap, List.mem_map]; exact ⟨e, he, (A, L.sup b y), by simp, rfl⟩),
        clauseLe_refl L _⟩
    · exact ⟨x, List.mem_append_right _ (by
        simp only [cnfSup, List.mem_flatMap, List.mem_map] at hrest ⊢
        obtain ⟨e, he, r, hr, rfl⟩ := hrest
        exact ⟨e, he, r, by simp [hr], rfl⟩), clauseLe_refl L x⟩
  | @box_dirSup D A y rest U hD _ ih =>
    exact Entails.weaken (hcons _ _).1
      (entails_box_dirSup_map L hD Δ A y (cnfSup L Δ rest) _
        (fun d hd => Entails.weaken (hcons _ _).2 (ih d hd)) hne)
  | @diam_sSup S A y rest U _ ih =>
    exact Entails.weaken (hcons _ _).1
      (entails_diam_sSup_map L S Δ A y (cnfSup L Δ rest) _
        (fun F hF => Entails.weaken (hcons _ _).2 (ih F hF)) hne)

/-- If `U` is closed under `cnfSup`, then so is `{ Γ | Entails L Γ U }`. -/
lemma entails_cnfSup_closed {U : CNF L → Prop}
    (hU : ∀ x y, U x → U y → U (cnfSup L x y))
    {Γ1 Γ2 : CNF L} (h1 : Entails L Γ1 U) (h2 : Entails L Γ2 U) :
    Entails L (cnfSup L Γ1 Γ2) U := by
  cases Γ1 with
  | nil => exact h1
  | cons c1 tl1 =>
    refine Entails.cut (entails_cnfSup_nonempty L (by simp) h2) ?_
    rintro _ ⟨Δ2, hΔ2, rfl⟩
    cases Δ2 with
    | nil =>
      have hnil : cnfSup L (c1 :: tl1) [] = [] := by simp [cnfSup]
      rw [hnil]
      exact Entails.mem hΔ2
    | cons c2 tl2 =>
      refine Entails.weaken (cnfLe_sup_comm L (c1 :: tl1) (c2 :: tl2)) ?_
      refine Entails.cut (entails_cnfSup_nonempty L (by simp) h1) ?_
      rintro _ ⟨Δ1, hΔ1, rfl⟩
      exact Entails.weaken (cnfLe_sup_comm L (c2 :: tl2) Δ1) (Entails.mem (hU Δ1 (c2 :: tl2) hΔ1 hΔ2))

/-- Finite-join closure of a predicate `U : CNF L → Prop`. -/
inductive FinJoin (U : CNF L → Prop) : CNF L → Prop where
  | base {Γ} : U Γ → FinJoin U Γ
  | bot : FinJoin U (cnfBot L)
  | sup {Γ1 Γ2} : FinJoin U Γ1 → FinJoin U Γ2 → FinJoin U (cnfSup L Γ1 Γ2)

/-- Carrier of the concrete Vietoris frame `V0(L)`: `Entails`-closed
`∨`-subsemilattices of `CNF L`. -/
structure VIdeal where
  mem : CNF L → Prop
  closed : ∀ Γ, Entails L Γ mem → mem Γ
  has_bot : mem (cnfBot L)
  has_sup : ∀ Γ1 Γ2, mem Γ1 → mem Γ2 → mem (cnfSup L Γ1 Γ2)

lemma VIdeal.ext {I J : VIdeal L} (h : ∀ Γ, I.mem Γ ↔ J.mem Γ) : I = J := by
  cases I; cases J
  congr
  funext Γ
  exact propext (h Γ)

/-- Generate the least `VIdeal` containing a predicate `U`. -/
def vGen (U : CNF L → Prop) : VIdeal L where
  mem Γ := Entails L Γ (FinJoin L U)
  closed _ h := Entails.cut h fun _ h' => h'
  has_bot := Entails.mem FinJoin.bot
  has_sup _ _ h1 h2 := entails_cnfSup_closed L (fun _ _ => FinJoin.sup) h1 h2

/-- The concrete Vietoris frame `V0(L)`. -/
def V0Frame : Frame where
  Carrier := VIdeal L
  le I J := ∀ Γ, I.mem Γ → J.mem Γ
  le_refl _ _ h := h
  le_trans h1 h2 Γ hΓ := h2 Γ (h1 Γ hΓ)
  le_antisymm h1 h2 := VIdeal.ext L fun Γ => ⟨h1 Γ, h2 Γ⟩
  top := {
    mem := fun _ => True
    closed := fun _ _ => trivial
    has_bot := trivial
    has_sup := fun _ _ _ _ => trivial
  }
  le_top _ _ _ := trivial
  inf I J := {
    mem := fun Γ => I.mem Γ ∧ J.mem Γ
    closed := fun Γ h =>
      ⟨I.closed Γ (entails_mono L h fun _ h' => h'.1),
       J.closed Γ (entails_mono L h fun _ h' => h'.2)⟩
    has_bot := ⟨I.has_bot, J.has_bot⟩
    has_sup := fun Γ1 Γ2 h1 h2 => ⟨I.has_sup _ _ h1.1 h2.1, J.has_sup _ _ h1.2 h2.2⟩
  }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf h1 h2 Γ hΓ := ⟨h1 Γ hΓ, h2 Γ hΓ⟩
  sSup F := vGen L (fun Γ => ∃ I, F I ∧ I.mem Γ)
  le_sSup hF Γ hΓ := Entails.mem (FinJoin.base ⟨_, hF, hΓ⟩)
  sSup_le {F z} hF Γ hΓ := by
    refine z.closed Γ (Entails.cut hΓ ?_)
    intro Δ hΔ
    induction hΔ with
    | base h =>
      obtain ⟨I, hFI, hI⟩ := h
      exact Entails.mem (hF I hFI _ hI)
    | bot => exact Entails.mem z.has_bot
    | sup _ _ ih1 ih2 =>
      exact entails_cnfSup_closed L z.has_sup ih1 ih2
  inf_sSup_le I F Γ hΓ := by
    rcases hΓ with ⟨hI, hF⟩
    refine Entails.weaken (cnfLe_dup L Γ) ?_
    refine Entails.cut (entails_append L (Θ := Γ) hF) ?_
    rintro _ ⟨Δ, hΔ, rfl⟩
    induction hΔ with
    | base h =>
      obtain ⟨J, hFJ, hJ⟩ := h
      refine Entails.mem (FinJoin.base ⟨_, ⟨J, hFJ, rfl⟩, ?_, ?_⟩)
      · exact I.closed _ (Entails.weaken (cnfLe_append_right L _ Γ) (Entails.mem hI))
      · exact J.closed _ (Entails.weaken (cnfLe_append_left L _ Γ) (Entails.mem hJ))
    | bot =>
      exact Entails.weaken (cnfLe_append_left L (cnfBot L) Γ) (Entails.mem FinJoin.bot)
    | sup _ _ ih1 ih2 =>
      refine Entails.weaken (cnfLe_append_comm L _ Γ) ?_
      refine Entails.weaken (cnfLe_append_sup L Γ _ _) ?_
      refine entails_cnfSup_closed L (fun _ _ => FinJoin.sup) ?_ ?_
      · exact Entails.weaken (cnfLe_append_comm L Γ _) ih1
      · exact Entails.weaken (cnfLe_append_comm L Γ _) ih2

lemma cnfLe_nil (Γ : CNF L) : CNFLe L Γ [] := by
  intro c hc; cases hc

lemma vGen_le_iff (U : CNF L → Prop) (I : (V0Frame L).Carrier) :
    (V0Frame L).le (vGen L U) I ↔ ∀ Γ, U Γ → I.mem Γ := by
  constructor
  · intro h Γ hU
    exact h Γ (Entails.mem (FinJoin.base hU))
  · intro h Γ hΓ
    refine I.closed Γ (Entails.cut hΓ ?_)
    intro Δ hΔ
    induction hΔ with
    | base hU => exact Entails.mem (h _ hU)
    | bot => exact Entails.mem I.has_bot
    | sup _ _ ih1 ih2 => exact entails_cnfSup_closed L I.has_sup ih1 ih2

lemma inf_vGen_le (U1 U2 : CNF L → Prop) (K : VIdeal L)
    (h : ∀ Γ1 Γ2, U1 Γ1 → U2 Γ2 → K.mem (Γ1 ++ Γ2)) :
    (V0Frame L).le ((V0Frame L).inf (vGen L U1) (vGen L U2)) K := by
  intro Γ hΓ
  rcases hΓ with ⟨h1, h2⟩
  refine K.closed Γ (Entails.weaken (cnfLe_dup L Γ) ?_)
  refine Entails.cut (entails_append L (Θ := Γ) h1) ?_
  rintro _ ⟨Δ1, hΔ1, rfl⟩
  refine Entails.weaken (cnfLe_append_comm L Δ1 Γ) ?_
  refine Entails.cut (entails_append L (Θ := Δ1) h2) ?_
  rintro _ ⟨Δ2, hΔ2, rfl⟩
  refine Entails.weaken (cnfLe_append_comm L Δ2 Δ1) ?_
  induction hΔ1 generalizing Δ2 with
  | base hU1 =>
    induction hΔ2 with
    | base hU2 => exact Entails.mem (h _ _ hU1 hU2)
    | bot => exact Entails.weaken (cnfLe_append_right L _ (cnfBot L)) (Entails.mem K.has_bot)
    | sup _ _ ih1 ih2 =>
      refine Entails.weaken (cnfLe_append_sup L _ _ _) ?_
      exact entails_cnfSup_closed L K.has_sup ih1 ih2
  | bot => exact Entails.weaken (cnfLe_append_left L (cnfBot L) Δ2) (Entails.mem K.has_bot)
  | sup _ _ ih1 ih2 =>
    refine Entails.weaken (cnfLe_append_comm L _ Δ2) ?_
    refine Entails.weaken (cnfLe_append_sup L Δ2 _ _) ?_
    refine entails_cnfSup_closed L K.has_sup ?_ ?_
    · exact Entails.weaken (cnfLe_append_comm L Δ2 _) (ih1 Δ2 hΔ2)
    · exact Entails.weaken (cnfLe_append_comm L Δ2 _) (ih2 Δ2 hΔ2)

def vCNF (Γ : CNF L) : (V0Frame L).Carrier := vGen L (fun Δ => Δ = Γ)
def vBox (a : L.Carrier) : (V0Frame L).Carrier := vCNF L [([a], L.bot)]
def vDiam (a : L.Carrier) : (V0Frame L).Carrier := vCNF L [([], a)]

lemma vCNF_mem_self (Γ : CNF L) : (vCNF L Γ).mem Γ :=
  Entails.mem (FinJoin.base rfl)

lemma vCNF_le_iff (Γ : CNF L) (I : (V0Frame L).Carrier) :
    (V0Frame L).le (vCNF L Γ) I ↔ I.mem Γ := by
  rw [vCNF, vGen_le_iff]
  exact ⟨fun h => h Γ rfl, fun h Δ hΔ => hΔ ▸ h⟩

lemma vCNF_sup (Γ1 Γ2 : CNF L) :
    (V0Frame L).sup (vCNF L Γ1) (vCNF L Γ2) = vCNF L (cnfSup L Γ1 Γ2) := by
  apply (V0Frame L).le_antisymm
  · apply (V0Frame L).sup_le
    · rw [vCNF_le_iff]
      exact Entails.weaken (cnfLe_sup_left L Γ1 Γ2) (vCNF_mem_self L _)
    · rw [vCNF_le_iff]
      exact Entails.weaken (cnfLe_sup_right L Γ1 Γ2) (vCNF_mem_self L _)
  · exact (vCNF_le_iff L (cnfSup L Γ1 Γ2) _).mpr (((V0Frame L).sup (vCNF L Γ1) (vCNF L Γ2)).has_sup Γ1 Γ2
      ((V0Frame L).le_sup_left _ _ _ (vCNF_mem_self L Γ1))
      ((V0Frame L).le_sup_right _ _ _ (vCNF_mem_self L Γ2)))

lemma vCNF_append (Γ1 Γ2 : CNF L) :
    (V0Frame L).inf (vCNF L Γ1) (vCNF L Γ2) = vCNF L (Γ1 ++ Γ2) := by
  apply (V0Frame L).le_antisymm
  · exact inf_vGen_le L _ _ _ (fun _ _ h1 h2 => by subst h1; subst h2; exact vCNF_mem_self L _)
  · apply (V0Frame L).le_inf
    · rw [vCNF_le_iff]; exact Entails.weaken (cnfLe_append_left L Γ1 Γ2) (vCNF_mem_self L Γ1)
    · rw [vCNF_le_iff]; exact Entails.weaken (cnfLe_append_right L Γ1 Γ2) (vCNF_mem_self L Γ2)

lemma v0_rel : VietorisRelations L (V0Frame L) (vBox L) (vDiam L) where
  box_top := by
    apply (V0Frame L).le_antisymm
    · exact (V0Frame L).le_top _
    · intro Γ _
      refine Entails.weaken (cnfLe_nil L Γ) ?_
      exact Entails.box_top (A := []) (y := L.bot) (Δ := []) (vCNF_mem_self L [([L.top], L.bot)])
  box_inf a b := by
    apply (V0Frame L).le_antisymm
    · apply (V0Frame L).le_inf
      · rw [vBox, vCNF_le_iff]
        refine Entails.weaken ?_ (vCNF_mem_self L [([a], L.bot)])
        intro c hc
        simp only [List.mem_singleton] at hc; subst hc
        exact ⟨([L.inf a b], L.bot), by simp,
          fun x hx => by simp at hx; subst hx; exact ⟨a, by simp, L.inf_le_left a b⟩, L.le_refl _⟩
      · rw [vBox, vCNF_le_iff]
        refine Entails.weaken ?_ (vCNF_mem_self L [([b], L.bot)])
        intro c hc
        simp only [List.mem_singleton] at hc; subst hc
        exact ⟨([L.inf a b], L.bot), by simp,
          fun x hx => by simp at hx; subst hx; exact ⟨b, by simp, L.inf_le_right a b⟩, L.le_refl _⟩
    · refine inf_vGen_le L _ _ _ ?_
      rintro _ _ rfl rfl
      exact Entails.box_inf (A := []) (y := L.bot) (Δ := []) (vCNF_mem_self L [([L.inf a b], L.bot)])
  box_dirSup D hD := by
    apply (V0Frame L).le_antisymm
    · refine (vCNF_le_iff L _ _).mpr ?_
      refine Entails.box_dirSup hD (A := []) (y := L.bot) (Δ := []) fun d hd => ?_
      exact (V0Frame L).le_sSup ⟨d, hd, rfl⟩ _ (vCNF_mem_self L [([d], L.bot)])
    · apply (V0Frame L).sSup_le
      rintro _ ⟨d, hd, rfl⟩
      rw [vBox, vCNF_le_iff]
      refine Entails.weaken ?_ (vCNF_mem_self L [([L.sSup D], L.bot)])
      intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      exact ⟨([d], L.bot), by simp,
        fun x hx => by simp at hx; subst hx; exact ⟨L.sSup D, by simp, L.le_sSup hd⟩, L.le_refl _⟩
  diam_sSup S := by
    apply (V0Frame L).le_antisymm
    · refine (vCNF_le_iff L _ _).mpr ?_
      have h1 : CNFLe L [([], L.sSup S)] [([], L.sup (L.sSup S) L.bot)] := by
        intro c hc; simp at hc; subst hc
        exact ⟨([], L.sSup S), by simp, ((fun _ h => by cases h)), L.le_sup_left _ _⟩
      refine Entails.weaken h1 (Entails.diam_sSup (A := []) (y := L.bot) (Δ := []) fun F hF => ?_)
      have h2 : CNFLe L [([], L.sup (L.listSup F) L.bot)] [([], L.listSup F)] := by
        intro c hc; simp at hc; subst hc
        exact ⟨([], L.sup (L.listSup F) L.bot), by simp, ((fun _ h => by cases h)),
          by rw [L.sup_bot_right]; exact L.le_refl _⟩
      refine Entails.weaken h2 ?_
      clear h2
      induction F with
      | nil => exact ((V0Frame L).sSup (fun y => ∃ a, S a ∧ y = vDiam L a)).has_bot
      | cons s tl ih =>
        have hs : ((V0Frame L).sSup (fun y => ∃ a, S a ∧ y = vDiam L a)).mem [([], s)] :=
          (V0Frame L).le_sSup ⟨s, hF s (by simp), rfl⟩ _ (vCNF_mem_self L [([], s)])
        have htl := ih (fun x hx => hF x (by simp [hx]))
        have hsup := ((V0Frame L).sSup (fun y => ∃ a, S a ∧ y = vDiam L a)).has_sup _ _ hs htl
        exact hsup
    · apply (V0Frame L).sSup_le
      rintro _ ⟨a, ha, rfl⟩
      rw [vDiam, vCNF_le_iff]
      refine Entails.weaken ?_ (vCNF_mem_self L [([], L.sSup S)])
      intro c hc; simp at hc; subst hc
      exact ⟨([], a), by simp, ((fun _ h => by cases h)), L.le_sSup ha⟩
  box_sup_le a b := by
    refine (vCNF_le_iff L _ _).mpr ?_
    refine Entails.box_sup (A := []) (y := L.bot) (Δ := []) ?_
    have h1 : ((V0Frame L).sup (vBox L a) (vDiam L b)).mem [([a], L.bot)] :=
      (V0Frame L).le_sup_left _ _ _ (vCNF_mem_self L [([a], L.bot)])
    have h2 : ((V0Frame L).sup (vBox L a) (vDiam L b)).mem [([], b)] :=
      (V0Frame L).le_sup_right _ _ _ (vCNF_mem_self L [([], b)])
    have h3 := ((V0Frame L).sup (vBox L a) (vDiam L b)).has_sup _ _ h1 h2
    refine Entails.weaken ?_ h3
    intro c hc
    simp only [cnfSup, clauseJoin, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, List.mem_singleton] at hc
    subst hc
    refine ⟨([a], L.sup b L.bot), by simp, (fun x hx => by cases hx with | head => exact ⟨a, List.mem_cons_self .., L.le_refl a⟩ | tail _ h => cases h), ?_⟩
    rw [L.sup_comm]
    exact L.le_refl _
  box_inf_diam_le a b := by
    refine inf_vGen_le L _ _ _ ?_
    rintro _ _ rfl rfl
    have h1 : CNFLe L [([a], L.bot), ([], b)] [([a], L.bot), ([], L.sup b L.bot)] := by
      intro c hc; simp at hc
      rcases hc with rfl | rfl
      · exact ⟨([a], L.bot), by simp, clauseLe_refl L _⟩
      · exact ⟨([], b), by simp, ((fun _ h => by cases h)), L.le_sup_left _ _⟩
    refine Entails.weaken h1 (Entails.box_inf_diam (A := []) (y := L.bot) (Δ := []) ?_)
    refine Entails.weaken ?_ (vCNF_mem_self L [([], L.inf a b)])
    intro c hc; simp at hc; subst hc
    exact ⟨([], L.sup (L.inf a b) L.bot), by simp, ((fun _ h => by cases h)),
      by rw [L.sup_bot_right]; exact L.le_refl _⟩

/-! ### Universal property of `V0Frame L` -/

section Universal

variable (M : Frame) (b d : L.Carrier → M.Carrier)

def evalClause (c : Clause L) : M.Carrier :=
  M.sup (M.listSup (c.1.map b)) (d c.2)

def evalCNF (Γ : CNF L) : M.Carrier :=
  Γ.foldr (fun c acc => M.inf (evalClause L M b d c) acc) M.top

lemma evalCNF_nil : evalCNF L M b d [] = M.top := rfl

lemma evalCNF_cons (c : Clause L) (Γ : CNF L) :
    evalCNF L M b d (c :: Γ) = M.inf (evalClause L M b d c) (evalCNF L M b d Γ) := rfl

lemma evalCNF_append (Γ1 Γ2 : CNF L) :
    evalCNF L M b d (Γ1 ++ Γ2) = M.inf (evalCNF L M b d Γ1) (evalCNF L M b d Γ2) := by
  induction Γ1 with
  | nil => simp [evalCNF, M.inf_top_left]
  | cons c tl ih => simp [evalCNF_cons, ih, M.inf_assoc]

lemma evalCNF_le_of_mem {Γ : CNF L} {c : Clause L} (hc : c ∈ Γ) :
    M.le (evalCNF L M b d Γ) (evalClause L M b d c) := by
  induction Γ with
  | nil => cases hc
  | cons x tl ih =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | htl
    · exact M.inf_le_left _ _
    · exact M.le_trans (M.inf_le_right _ _) (ih htl)

lemma le_evalCNF {x : M.Carrier} {Γ : CNF L}
    (h : ∀ c ∈ Γ, M.le x (evalClause L M b d c)) :
    M.le x (evalCNF L M b d Γ) := by
  induction Γ with
  | nil => exact M.le_top x
  | cons c tl ih =>
    exact M.le_inf (h c (by simp)) (ih fun c' hc' => h c' (by simp [hc']))

lemma evalClause_mono (hrel : VietorisRelations L M b d) {c1 c2 : Clause L}
    (h : ClauseLe L c1 c2) : M.le (evalClause L M b d c1) (evalClause L M b d c2) := by
  apply M.sup_mono
  · apply M.listSup_le
    intro m hm
    rw [List.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    obtain ⟨a', ha', haa'⟩ := h.1 a ha
    exact M.le_trans (hrel.box_mono haa') (M.le_listSup (List.mem_map.mpr ⟨a', ha', rfl⟩))
  · exact hrel.diam_mono h.2

lemma evalCNF_mono (hrel : VietorisRelations L M b d) {Γ1 Γ2 : CNF L}
    (h : CNFLe L Γ1 Γ2) : M.le (evalCNF L M b d Γ1) (evalCNF L M b d Γ2) := by
  apply le_evalCNF
  intro c2 hc2
  obtain ⟨c1, hc1, hle⟩ := h c2 hc2
  exact M.le_trans (evalCNF_le_of_mem L M b d hc1) (evalClause_mono L M b d hrel hle)

lemma evalClause_join (hrel : VietorisRelations L M b d) (c1 c2 : Clause L) :
    evalClause L M b d (clauseJoin L c1 c2) = M.sup (evalClause L M b d c1) (evalClause L M b d c2) := by
  simp only [evalClause, clauseJoin, List.map_append, M.listSup_append, hrel.diam_sup]
  apply M.le_antisymm
  · apply M.sup_le
    · exact M.sup_le (M.le_trans (M.le_sup_left _ _) (M.le_sup_left _ _))
        (M.le_trans (M.le_sup_left _ _) (M.le_sup_right _ _))
    · exact M.sup_le (M.le_trans (M.le_sup_right _ _) (M.le_sup_left _ _))
        (M.le_trans (M.le_sup_right _ _) (M.le_sup_right _ _))
  · apply M.sup_le
    · exact M.sup_le (M.le_trans (M.le_sup_left _ _) (M.le_sup_left _ _))
        (M.le_trans (M.le_sup_left _ _) (M.le_sup_right _ _))
    · exact M.sup_le (M.le_trans (M.le_sup_right _ _) (M.le_sup_left _ _))
        (M.le_trans (M.le_sup_right _ _) (M.le_sup_right _ _))

lemma evalCNF_bot (hrel : VietorisRelations L M b d) :
    evalCNF L M b d (cnfBot L) = M.bot := by
  simp [cnfBot, clauseBot, evalCNF, evalClause, Frame.listSup, hrel.diam_bot, M.sup_bot_left, M.inf_top_right]

lemma evalCNF_sup_single (hrel : VietorisRelations L M b d) (c : Clause L) (Γ : CNF L) :
    evalCNF L M b d (Γ.map (fun e => clauseJoin L c e)) = M.sup (evalClause L M b d c) (evalCNF L M b d Γ) := by
  induction Γ with
  | nil => simp [evalCNF, M.sup_top_right]
  | cons e tl ih =>
    simp only [List.map_cons, evalCNF_cons, evalClause_join L M b d hrel, ih]
    rw [M.sup_comm (evalClause L M b d c) (M.inf _ _), M.sup_inf_right,
      M.sup_comm _ (evalClause L M b d c), M.sup_comm (evalCNF L M b d tl) (evalClause L M b d c)]

lemma evalCNF_sup (hrel : VietorisRelations L M b d) (Γ1 Γ2 : CNF L) :
    evalCNF L M b d (cnfSup L Γ1 Γ2) = M.sup (evalCNF L M b d Γ1) (evalCNF L M b d Γ2) := by
  induction Γ1 with
  | nil => simp [cnfSup, evalCNF, M.sup_top_left]
  | cons c tl ih =>
    simp only [cnfSup, List.flatMap_cons] at ih ⊢
    rw [evalCNF_append, evalCNF_sup_single L M b d hrel, ih, evalCNF_cons, M.sup_inf_right]

lemma sup_sSup_nonempty {S : M.Carrier → Prop} (hne : ∃ s, S s) (z : M.Carrier) :
    M.sup (M.sSup S) z = M.sSup (fun y => ∃ s, S s ∧ y = M.sup s z) := by
  apply M.le_antisymm
  · apply M.sup_le
    · apply M.sSup_le
      intro s hs
      exact M.le_trans (M.le_sup_left s z) (M.le_sSup ⟨s, hs, rfl⟩)
    · obtain ⟨s0, hs0⟩ := hne
      exact M.le_trans (M.le_sup_right s0 z) (M.le_sSup ⟨s0, hs0, rfl⟩)
  · apply M.sSup_le
    rintro _ ⟨s, hs, rfl⟩
    exact M.sup_mono (M.le_sSup hs) (M.le_refl z)

lemma entails_sound (hrel : VietorisRelations L M b d) {Γ : CNF L} {U : CNF L → Prop}
    (h : Entails L Γ U) :
    M.le (evalCNF L M b d Γ) (M.sSup (fun m => ∃ Δ, U Δ ∧ m = evalCNF L M b d Δ)) := by
  induction h with
  | mem hU => exact M.le_sSup ⟨_, hU, rfl⟩
  | cut _ _ ih1 ih2 =>
    refine M.le_trans ih1 (M.sSup_le ?_)
    rintro _ ⟨Δ, hV, rfl⟩
    exact ih2 Δ hV
  | weaken hle _ ih =>
    exact M.le_trans (evalCNF_mono L M b d hrel hle) ih
  | @box_top A y Δ U _ ih =>
    refine M.le_trans ?_ ih
    simp only [evalCNF_cons, evalClause, List.map_cons, Frame.listSup, hrel.box_top,
      M.sup_top_left, M.inf_top_left]
    exact M.le_refl _
  | @box_inf a1 a2 A y Δ U _ ih =>
    refine M.le_trans ?_ ih
    simp only [evalCNF_cons, evalClause, List.map_cons, Frame.listSup, hrel.box_inf]
    rw [← M.inf_assoc]
    apply M.inf_mono _ (M.le_refl _)
    rw [M.sup_assoc (M.inf (b a1) (b a2)), M.sup_inf_right, ← M.sup_assoc, ← M.sup_assoc]
    exact M.le_refl _
  | @box_sup a1 a2 A y Δ U _ ih =>
    refine M.le_trans ?_ ih
    simp only [evalCNF_cons, evalClause, List.map_cons, Frame.listSup, hrel.diam_sup]
    apply M.inf_mono _ (M.le_refl _)
    have h1 := hrel.box_sup_le a1 a2
    have h2 : M.le (M.sup (M.sup (b (L.sup a1 a2)) (M.listSup (A.map b))) (d y))
        (M.sup (M.sup (M.sup (b a1) (d a2)) (M.listSup (A.map b))) (d y)) :=
      M.sup_mono (M.sup_mono h1 (M.le_refl _)) (M.le_refl _)
    refine M.le_trans h2 ?_
    apply M.sup_le
    · apply M.sup_le
      · exact M.sup_le (M.le_trans (M.le_sup_left _ _) (M.le_sup_left _ _))
          (M.le_trans (M.le_sup_left _ _) (M.le_sup_right _ _))
      · exact M.le_trans (M.le_sup_right _ _) (M.le_sup_left _ _)
    · exact M.le_trans (M.le_sup_right _ _) (M.le_sup_right _ _)
  | @box_inf_diam a b0 A y Δ U _ ih =>
    refine M.le_trans ?_ ih
    simp only [evalCNF_cons, evalClause, List.map_cons, Frame.listSup, hrel.diam_sup]
    rw [← M.inf_assoc]
    apply M.inf_mono _ (M.le_refl _)
    let r := M.sup (M.listSup (A.map b)) (d y)
    have hL1 : M.sup (M.sup (b a) (M.listSup (A.map b))) (d y) = M.sup (b a) r := by
      simp only [r, M.sup_assoc]
    have hL2 : M.sup (M.listSup (A.map b)) (M.sup (d b0) (d y)) = M.sup (d b0) r := by
      simp only [r]
      rw [← M.sup_assoc, M.sup_comm (M.listSup (A.map b)) (d b0), M.sup_assoc]
    have hR : M.sup (M.listSup (A.map b)) (M.sup (d (L.inf a b0)) (d y)) = M.sup (d (L.inf a b0)) r := by
      simp only [r]
      rw [← M.sup_assoc, M.sup_comm (M.listSup (A.map b)) (d (L.inf a b0)), M.sup_assoc]
    rw [hL1, hL2, hR, ← M.sup_inf_right]
    exact M.sup_mono (hrel.box_inf_diam_le a b0) (M.le_refl r)
  | @box_dirSup D A y Δ U hD _ ih =>
    simp only [evalCNF_cons, evalClause, List.map_cons, Frame.listSup, hrel.box_dirSup D hD]
    obtain ⟨d0, hd0⟩ := hD.1
    let r := M.sup (M.listSup (A.map b)) (d y)
    rw [M.sup_assoc]
    rw [sup_sSup_nonempty M ⟨b d0, d0, hd0, rfl⟩ r]
    refine M.le_trans (M.sSup_inf_le _ (evalCNF L M b d Δ)) (M.sSup_le ?_)
    rintro _ ⟨_, ⟨_, ⟨d1, hd1, rfl⟩, rfl⟩, rfl⟩
    have hih := ih d1 hd1
    simp only [evalCNF_cons, evalClause, List.map_cons, Frame.listSup] at hih
    rw [M.sup_assoc] at hih
    exact hih
  | @diam_sSup S A y Δ U _ ih =>
    simp only [evalCNF_cons, evalClause, hrel.diam_sup]
    have hds : d (L.sSup S) = M.sSup (fun m => ∃ F : List L.Carrier, (∀ s ∈ F, S s) ∧ m = d (L.listSup F)) := by
      rw [hrel.diam_sSup]
      apply M.le_antisymm
      · apply M.sSup_le
        rintro _ ⟨a, ha, rfl⟩
        refine M.le_trans ?_ (M.le_sSup ⟨[a], fun s hs => by simp at hs; subst hs; exact ha, rfl⟩)
        simp [Frame.listSup, L.sup_bot_right, M.le_refl]
      · apply M.sSup_le
        rintro _ ⟨F, hF, rfl⟩
        rw [hrel.diam_listSup]
        apply M.listSup_le
        intro m hm
        rw [List.mem_map] at hm
        obtain ⟨s, hs, rfl⟩ := hm
        exact M.le_sSup ⟨s, hF s hs, rfl⟩
    rw [hds]
    let r := M.sup (M.listSup (A.map b)) (d y)
    have hre : M.sup (M.listSup (A.map b)) (M.sup (M.sSup (fun m => ∃ F : List L.Carrier, (∀ s ∈ F, S s) ∧ m = d (L.listSup F))) (d y)) =
        M.sup (M.sSup (fun m => ∃ F : List L.Carrier, (∀ s ∈ F, S s) ∧ m = d (L.listSup F))) r := by
      simp only [r]
      rw [← M.sup_assoc, M.sup_comm (M.listSup (A.map b)), M.sup_assoc]
    rw [hre]
    rw [sup_sSup_nonempty M ⟨d (L.listSup []), [], ((fun _ h => by cases h)), rfl⟩ r]
    refine M.le_trans (M.sSup_inf_le _ (evalCNF L M b d Δ)) (M.sSup_le ?_)
    rintro _ ⟨_, ⟨_, ⟨F, hF, rfl⟩, rfl⟩, rfl⟩
    have hih := ih F hF
    simp only [evalCNF_cons, evalClause, hrel.diam_sup] at hih
    have hre2 : M.sup (M.listSup (A.map b)) (M.sup (d (L.listSup F)) (d y)) = M.sup (d (L.listSup F)) r := by
      simp only [r]
      rw [← M.sup_assoc, M.sup_comm (M.listSup (A.map b)), M.sup_assoc]
    rw [hre2] at hih
    exact hih

def v0HomFun (I : VIdeal L) : M.Carrier :=
  M.sSup (fun m => ∃ Γ, I.mem Γ ∧ m = evalCNF L M b d Γ)

def v0Hom (hrel : VietorisRelations L M b d) : FrameHom (V0Frame L) M where
  toFun := v0HomFun L M b d
  map_top := by
    apply M.le_antisymm (M.le_top _)
    exact M.le_sSup ⟨[], trivial, rfl⟩
  map_inf I J := by
    apply M.le_antisymm
    · apply M.sSup_le
      rintro _ ⟨Γ, ⟨hI, hJ⟩, rfl⟩
      exact M.le_inf (M.le_sSup ⟨Γ, hI, rfl⟩) (M.le_sSup ⟨Γ, hJ, rfl⟩)
    · refine M.le_trans (M.sSup_inf_le _ _) (M.sSup_le ?_)
      rintro _ ⟨_, ⟨Γ1, hI, rfl⟩, rfl⟩
      refine M.le_trans (M.inf_sSup_le _ _) (M.sSup_le ?_)
      rintro _ ⟨_, ⟨Γ2, hJ, rfl⟩, rfl⟩
      rw [← evalCNF_append]
      refine M.le_sSup ⟨Γ1 ++ Γ2, ⟨?_, ?_⟩, rfl⟩
      · exact I.closed _ (Entails.weaken (cnfLe_append_left L Γ1 Γ2) (Entails.mem hI))
      · exact J.closed _ (Entails.weaken (cnfLe_append_right L Γ1 Γ2) (Entails.mem hJ))
  map_sSup F := by
    apply M.le_antisymm
    · apply M.sSup_le
      rintro _ ⟨Γ, hΓ, rfl⟩
      refine M.le_trans (entails_sound L M b d hrel hΓ) (M.sSup_le ?_)
      rintro _ ⟨Δ, hΔ, rfl⟩
      induction hΔ with
      | base h =>
        obtain ⟨I, hFI, hI⟩ := h
        exact M.le_trans (M.le_sSup ⟨_, hI, rfl⟩) (M.le_sSup ⟨I, hFI, rfl⟩)
      | bot =>
        rw [evalCNF_bot L M b d hrel]
        exact M.bot_le _
      | sup _ _ ih1 ih2 =>
        rw [evalCNF_sup L M b d hrel]
        exact M.sup_le ih1 ih2
    · apply M.sSup_le
      rintro _ ⟨I, hFI, rfl⟩
      apply M.sSup_le
      rintro _ ⟨Γ, hI, rfl⟩
      exact M.le_sSup ⟨Γ, (V0Frame L).le_sSup hFI _ hI, rfl⟩

lemma v0Hom_box (hrel : VietorisRelations L M b d) (a : L.Carrier) :
    (v0Hom L M b d hrel).toFun (vBox L a) = b a := by
  apply M.le_antisymm
  · apply M.sSup_le
    rintro _ ⟨Γ, hΓ, rfl⟩
    refine M.le_trans (entails_sound L M b d hrel hΓ) (M.sSup_le ?_)
    rintro _ ⟨Δ, hΔ, rfl⟩
    induction hΔ with
    | base h =>
      subst h
      simp [evalCNF, evalClause, Frame.listSup, hrel.diam_bot, M.sup_bot_right, M.inf_top_right, M.le_refl]
    | bot => rw [evalCNF_bot L M b d hrel]; exact M.bot_le _
    | sup _ _ ih1 ih2 => rw [evalCNF_sup L M b d hrel]; exact M.sup_le ih1 ih2
  · refine M.le_trans ?_ (M.le_sSup ⟨[([a], L.bot)], vCNF_mem_self L _, rfl⟩)
    simp [evalCNF, evalClause, Frame.listSup, hrel.diam_bot, M.sup_bot_right, M.inf_top_right, M.le_refl]

lemma v0Hom_diam (hrel : VietorisRelations L M b d) (a : L.Carrier) :
    (v0Hom L M b d hrel).toFun (vDiam L a) = d a := by
  apply M.le_antisymm
  · apply M.sSup_le
    rintro _ ⟨Γ, hΓ, rfl⟩
    refine M.le_trans (entails_sound L M b d hrel hΓ) (M.sSup_le ?_)
    rintro _ ⟨Δ, hΔ, rfl⟩
    induction hΔ with
    | base h =>
      subst h
      simp [evalCNF, evalClause, Frame.listSup, M.sup_bot_left, M.inf_top_right, M.le_refl]
    | bot => rw [evalCNF_bot L M b d hrel]; exact M.bot_le _
    | sup _ _ ih1 ih2 => rw [evalCNF_sup L M b d hrel]; exact M.sup_le ih1 ih2
  · refine M.le_trans ?_ (M.le_sSup ⟨[([], a)], vCNF_mem_self L _, rfl⟩)
    simp [evalCNF, evalClause, Frame.listSup, M.sup_bot_left, M.inf_top_right, M.le_refl]

lemma vCNF_clause_eq (A : List L.Carrier) (y : L.Carrier) :
    vCNF L [(A, y)] = (V0Frame L).sup ((V0Frame L).listSup (A.map (vBox L))) (vDiam L y) := by
  induction A with
  | nil =>
    exact ((V0Frame L).sup_bot_left (vDiam L y)).symm
  | cons a tl ih =>
    have hstep : (V0Frame L).sup ((V0Frame L).listSup ((a :: tl).map (vBox L))) (vDiam L y) =
        (V0Frame L).sup (vBox L a) (vCNF L [(tl, y)]) := by
      rw [ih]
      exact (V0Frame L).sup_assoc (vBox L a) ((V0Frame L).listSup (tl.map (vBox L))) (vDiam L y)
    rw [hstep, vBox, vCNF_sup]
    apply (V0Frame L).le_antisymm
    · rw [vCNF_le_iff]
      refine Entails.weaken ?_ (vCNF_mem_self L _)
      intro c hc
      simp only [cnfSup, clauseJoin, List.flatMap_cons, List.flatMap_nil, List.map_cons,
        List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_singleton] at hc
      subst hc
      exact ⟨(a :: tl, y), by simp, fun x hx => ⟨x, hx, L.le_refl x⟩,
        by rw [L.sup_bot_left]; exact L.le_refl y⟩
    · rw [vCNF_le_iff]
      refine Entails.weaken ?_ (vCNF_mem_self L _)
      intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      refine ⟨(a :: tl, L.sup L.bot y), ?_, fun x hx => ⟨x, hx, L.le_refl x⟩,
        by rw [L.sup_bot_left]; exact L.le_refl y⟩
      simp [cnfSup, clauseJoin]

lemma vCNF_eq_top : vCNF L [] = (V0Frame L).top := by
  apply (V0Frame L).le_antisymm ((V0Frame L).le_top _)
  intro Γ _
  exact Entails.weaken (cnfLe_nil L Γ) (vCNF_mem_self L [])

lemma v0Hom_unique (hrel : VietorisRelations L M b d) (h' : FrameHom (V0Frame L) M)
    (hb : ∀ a, h'.toFun (vBox L a) = b a) (hd : ∀ a, h'.toFun (vDiam L a) = d a) :
    ∀ I : VIdeal L, h'.toFun I = (v0Hom L M b d hrel).toFun I := by
  have hclause : ∀ c : Clause L, h'.toFun (vCNF L [c]) = evalClause L M b d c := by
    rintro ⟨A, y⟩
    have h1 := congrArg h'.toFun (vCNF_clause_eq L A y)
    have h2 := h'.map_sup ((V0Frame L).listSup (A.map (vBox L))) (vDiam L y)
    have h3 := h'.map_listSup (A.map (vBox L))
    rw [h1, h2, h3, hd, evalClause]
    congr 1
    clear h1 h2 h3
    induction A with
    | nil => rfl
    | cons a tl ih =>
      change M.sup (h'.toFun (vBox L a)) (M.listSup ((tl.map (vBox L)).map h'.toFun)) =
        M.sup (b a) (M.listSup (tl.map b))
      rw [hb, ih]
  have hcnf : ∀ Γ : CNF L, h'.toFun (vCNF L Γ) = evalCNF L M b d Γ := by
    intro Γ
    induction Γ with
    | nil => rw [vCNF_eq_top, h'.map_top, evalCNF_nil]
    | cons c tl ih =>
      have h1 : h'.toFun (vCNF L (c :: tl)) = h'.toFun ((V0Frame L).inf (vCNF L [c]) (vCNF L tl)) :=
        congrArg h'.toFun (vCNF_append L [c] tl).symm
      rw [h1, h'.map_inf, hclause, ih, evalCNF_cons]
  intro I
  have hI : I = (V0Frame L).sSup (fun J => ∃ Γ, I.mem Γ ∧ J = vCNF L Γ) := by
    apply (V0Frame L).le_antisymm
    · intro Γ hΓ
      exact (V0Frame L).le_sSup ⟨Γ, hΓ, rfl⟩ Γ (vCNF_mem_self L Γ)
    · apply (V0Frame L).sSup_le
      rintro _ ⟨Γ, hΓ, rfl⟩
      exact (vCNF_le_iff L Γ I).mpr hΓ
  have hI' : h'.toFun I = h'.toFun ((V0Frame L).sSup (fun J => ∃ Γ, I.mem Γ ∧ J = vCNF L Γ)) :=
    congrArg h'.toFun hI
  rw [hI', h'.map_sSup]
  change M.sSup (fun y => ∃ x, (∃ Γ, I.mem Γ ∧ x = vCNF L Γ) ∧ y = h'.toFun x) =
    M.sSup (fun m => ∃ Γ, I.mem Γ ∧ m = evalCNF L M b d Γ)
  congr 1
  funext m
  apply propext
  constructor
  · rintro ⟨_, ⟨Γ, hΓ, rfl⟩, rfl⟩
    exact ⟨Γ, hΓ, hcnf Γ⟩
  · rintro ⟨Γ, hΓ, rfl⟩
    exact ⟨vCNF L Γ, ⟨Γ, hΓ, rfl⟩, (hcnf Γ).symm⟩

end Universal

/-- Concrete Vietoris frame for any frame `L`. -/
def V0Vietoris : VietorisFrame L where
  frame := V0Frame L
  box := vBox L
  diam := vDiam L
  rel := v0_rel L
  univ M b d hrel :=
    ⟨v0Hom L M b d hrel, ⟨v0Hom_box L M b d hrel, v0Hom_diam L M b d hrel⟩,
      v0Hom_unique L M b d hrel⟩

/-! ### Constructive proof that `IsCompact L → IsCompact (V0Frame L)` -/

def PhiClause (c : Clause L) : Prop :=
  ∃ a ∈ c.1, L.le L.top (L.sup a c.2)

def PhiCNF (Γ : CNF L) : Prop :=
  ∀ c ∈ Γ, PhiClause L c

lemma phiCNF_of_cnfLe {Γ Γ' : CNF L} (hle : CNFLe L Γ Γ') (hΦ : PhiCNF L Γ) : PhiCNF L Γ' := by
  intro c' hc'
  obtain ⟨c, hc, hcc'⟩ := hle c' hc'
  obtain ⟨a, ha, htop⟩ := hΦ c hc
  obtain ⟨a', ha', haa'⟩ := hcc'.1 a ha
  exact ⟨a', ha', L.le_trans htop (L.sup_mono haa' hcc'.2)⟩

lemma dirSup_list_bound {D : L.Carrier → Prop} (hD : L.IsDirected D) (y : L.Carrier) :
    ∀ F : List L.Carrier, (∀ z ∈ F, D z ∨ z = y) →
      ∃ d, D d ∧ L.le (L.listSup F) (L.sup d y) := by
  intro F
  induction F with
  | nil =>
    intro _
    obtain ⟨d0, hd0⟩ := hD.1
    exact ⟨d0, hd0, L.bot_le _⟩
  | cons z tl ih =>
    intro hF
    obtain ⟨d1, hd1, htl⟩ := ih (fun x hx => hF x (by simp [hx]))
    rcases hF z (by simp) with hz | rfl
    · obtain ⟨dz, hdz, hzle, hd1le⟩ := hD.2 z d1 hz hd1
      refine ⟨dz, hdz, L.sup_le (L.le_trans hzle (L.le_sup_left dz y)) ?_⟩
      exact L.le_trans htl (L.sup_mono hd1le (L.le_refl y))
    · exact ⟨d1, hd1, L.sup_le (L.le_sup_right d1 z) htl⟩

lemma diam_list_extract {S : L.Carrier → Prop} (a y : L.Carrier) :
    ∀ G : List L.Carrier, (∀ z ∈ G, S z ∨ z = a ∨ z = y) →
      ∃ F : List L.Carrier, (∀ s ∈ F, S s) ∧
        L.le (L.listSup G) (L.sup a (L.sup (L.listSup F) y)) := by
  intro G
  induction G with
  | nil =>
    intro _
    exact ⟨[], ((fun _ h => by cases h)), L.bot_le _⟩
  | cons z tl ih =>
    intro hG
    obtain ⟨F1, hF1, htl⟩ := ih (fun x hx => hG x (by simp [hx]))
    rcases hG z (by simp) with hz | rfl | rfl
    · refine ⟨z :: F1, fun s hs => by simp at hs; rcases hs with rfl | hs; exact hz; exact hF1 s hs, ?_⟩
      apply L.sup_le
      · exact L.le_trans (L.le_sup_left z (L.listSup F1))
          (L.le_trans (L.le_sup_left _ y) (L.le_sup_right a _))
      · refine L.le_trans htl (L.sup_mono (L.le_refl a) (L.sup_mono ?_ (L.le_refl y)))
        exact L.le_sup_right z (L.listSup F1)
    · exact ⟨F1, hF1, L.sup_le (L.le_sup_left z _) htl⟩
    · exact ⟨F1, hF1, L.sup_le (L.le_trans (L.le_sup_right _ z) (L.le_sup_right a _)) htl⟩

lemma entails_phi (hL : IsCompact L) {Γ : CNF L} {U : CNF L → Prop}
    (h : Entails L Γ U) : PhiCNF L Γ → ∃ Δ, U Δ ∧ PhiCNF L Δ := by
  induction h with
  | mem hU => intro hΦ; exact ⟨_, hU, hΦ⟩
  | cut _ _ ih1 ih2 =>
    intro hΦ
    obtain ⟨Δ, hV, hΦΔ⟩ := ih1 hΦ
    exact ih2 Δ hV hΦΔ
  | weaken hle _ ih =>
    intro hΦ
    exact ih (phiCNF_of_cnfLe L hle hΦ)
  | @box_top A y Δ U _ ih =>
    intro hΦ
    refine ih fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hΔ
    · exact ⟨L.top, by simp, L.le_sup_left L.top y⟩
    · exact hΦ c hΔ
  | @box_inf a1 a2 A y Δ U _ ih =>
    intro hΦ
    refine ih fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hΔ
    · obtain ⟨x1, hx1, h1⟩ := hΦ (a1 :: A, y) (by simp)
      obtain ⟨x2, hx2, h2⟩ := hΦ (a2 :: A, y) (by simp)
      simp only [List.mem_cons] at hx1 hx2
      rcases hx1 with rfl | hx1
      · rcases hx2 with rfl | hx2
        · refine ⟨L.inf x1 x2, by simp, ?_⟩
          rw [L.sup_inf_right]
          exact L.le_inf h1 h2
        · exact ⟨x2, by simp [hx2], h2⟩
      · exact ⟨x1, by simp [hx1], h1⟩
    · exact hΦ c (by simp [hΔ])
  | @box_sup a1 a2 A y Δ U _ ih =>
    intro hΦ
    refine ih fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hΔ
    · obtain ⟨x, hx, h1⟩ := hΦ (L.sup a1 a2 :: A, y) (by simp)
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨a1, by simp, ?_⟩
        rw [← L.sup_assoc]
        exact h1
      · exact ⟨x, by simp [hx], L.le_trans h1 (L.sup_mono (L.le_refl x) (L.le_sup_right a2 y))⟩
    · exact hΦ c (by simp [hΔ])
  | @box_inf_diam a b A y Δ U _ ih =>
    intro hΦ
    refine ih fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hΔ
    · obtain ⟨x1, hx1, h1⟩ := hΦ (a :: A, y) (by simp)
      obtain ⟨x2, hx2, h2⟩ := hΦ (A, L.sup b y) (by simp)
      simp only [List.mem_cons] at hx1
      rcases hx1 with rfl | hx1
      · refine ⟨x2, hx2, ?_⟩
        have hinf : L.le L.top (L.inf (L.sup x1 y) (L.sup (L.sup x2 b) y)) := by
          rw [L.sup_assoc]
          exact L.le_inf h1 h2
        rw [← L.sup_inf_right, L.inf_sup_left] at hinf
        refine L.le_trans hinf ?_
        rw [← L.sup_assoc]
        exact L.sup_mono (L.sup_mono (L.inf_le_right x1 x2) (L.le_refl _)) (L.le_refl y)
      · exact ⟨x1, hx1, L.le_trans h1 (L.sup_mono (L.le_refl x1) (L.le_sup_right _ y))⟩
    · exact hΦ c (by simp [hΔ])
  | @box_dirSup D A y Δ U hD _ ih =>
    intro hΦ
    obtain ⟨x, hx, h1⟩ := hΦ (L.sSup D :: A, y) (by simp)
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hcov : L.le L.top (L.sSup (fun z => D z ∨ z = y)) := by
        refine L.le_trans h1 (L.sup_le ?_ (L.le_sSup (Or.inr rfl)))
        exact L.sSup_le fun d hd => L.le_sSup (Or.inl hd)
      obtain ⟨F, hF, hFtop⟩ := hL _ hcov
      obtain ⟨d, hd, hFd⟩ := dirSup_list_bound L hD y F hF
      refine ih d hd fun c hc => ?_
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hΔ
      · exact ⟨d, by simp, L.le_trans hFtop hFd⟩
      · exact hΦ c (by simp [hΔ])
    · obtain ⟨d0, hd0⟩ := hD.1
      refine ih d0 hd0 fun c hc => ?_
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hΔ
      · exact ⟨x, by simp [hx], h1⟩
      · exact hΦ c (by simp [hΔ])
  | @diam_sSup S A y Δ U _ ih =>
    intro hΦ
    obtain ⟨a, ha, h1⟩ := hΦ (A, L.sup (L.sSup S) y) (by simp)
    have hcov : L.le L.top (L.sSup (fun z => S z ∨ z = a ∨ z = y)) := by
      refine L.le_trans h1 (L.sup_le (L.le_sSup (Or.inr (Or.inl rfl))) ?_)
      exact L.sup_le (L.sSup_le fun s hs => L.le_sSup (Or.inl hs)) (L.le_sSup (Or.inr (Or.inr rfl)))
    obtain ⟨G, hG, hGtop⟩ := hL _ hcov
    obtain ⟨F, hF, hGF⟩ := diam_list_extract L a y G hG
    refine ih F hF fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hΔ
    · exact ⟨a, ha, L.le_trans hGtop hGF⟩
    · exact hΦ c (by simp [hΔ])

lemma phi_entails_top (Γ : CNF L) (hΦ : PhiCNF L Γ) :
    Entails L [] (fun x => x = Γ) := by
  induction Γ with
  | nil => exact Entails.mem rfl
  | cons c tl ih =>
    rcases c with ⟨A, y⟩
    have htl := ih (fun c' hc' => hΦ c' (by simp [hc']))
    refine Entails.cut htl ?_
    intro Δ hΔ
    rw [hΔ]
    obtain ⟨a, ha, htop⟩ := hΦ (A, y) (by simp)
    refine Entails.box_top (A := []) (y := L.bot) (Δ := tl) ?_
    have h1 : CNFLe L (([L.top], L.bot) :: tl) (([L.sup a y], L.bot) :: tl) := by
      intro c' hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact ⟨([L.top], L.bot), by simp,
          fun x hx => by simp at hx; subst hx; exact ⟨L.sup a y, by simp, htop⟩, L.le_refl _⟩
      · exact ⟨c', by simp [hc'], clauseLe_refl L c'⟩
    refine Entails.weaken h1 (Entails.box_sup (A := []) (y := L.bot) (Δ := tl) ?_)
    have h2 : CNFLe L (([a], L.sup y L.bot) :: tl) ((A, y) :: tl) := by
      intro c' hc'
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact ⟨([a], L.sup y L.bot), by simp,
          (fun x hx => by cases hx with | head => exact ⟨a, ha, L.le_refl a⟩ | tail _ h => cases h),
          by rw [L.sup_bot_right]; exact L.le_refl y⟩
      · exact ⟨c', by simp [hc'], clauseLe_refl L c'⟩
    exact Entails.weaken h2 (Entails.mem rfl)

lemma v0_compact (hL : IsCompact L) : IsCompact (V0Frame L) := by
  intro S hS
  have hnil : ((V0Frame L).sSup S).mem [] := hS [] trivial
  obtain ⟨Δ, hΔ, hΦΔ⟩ := entails_phi L hL hnil ((fun _ h => by cases h))
  have hfin : ∀ Θ, FinJoin L (fun Γ => ∃ I, S I ∧ I.mem Γ) Θ →
      ∃ F : List (VIdeal L), (∀ I ∈ F, S I) ∧ ((V0Frame L).listSup F).mem Θ := by
    intro Θ hΘ
    induction hΘ with
    | base h =>
      obtain ⟨I, hSI, hI⟩ := h
      refine ⟨[I], (fun J hJ => by cases hJ with | head => exact hSI | tail _ h => cases h), ?_⟩
      exact (V0Frame L).le_listSup (List.mem_cons_self ..) _ hI
    | bot =>
      exact ⟨[], ((fun _ h => by cases h)), ((V0Frame L).listSup []).has_bot⟩
    | sup _ _ ih1 ih2 =>
      obtain ⟨F1, hF1, h1⟩ := ih1
      obtain ⟨F2, hF2, h2⟩ := ih2
      refine ⟨F1 ++ F2, fun J hJ => ?_, ?_⟩
      · rw [List.mem_append] at hJ
        rcases hJ with h | h
        · exact hF1 J h
        · exact hF2 J h
      · have happ := (V0Frame L).listSup_append F1 F2
        have hmem : ((V0Frame L).sup ((V0Frame L).listSup F1) ((V0Frame L).listSup F2)).mem (cnfSup L _ _) :=
          ((V0Frame L).sup ((V0Frame L).listSup F1) ((V0Frame L).listSup F2)).has_sup _ _
            ((V0Frame L).le_sup_left _ _ _ h1) ((V0Frame L).le_sup_right _ _ _ h2)
        exact happ.symm ▸ hmem
  obtain ⟨F, hF, hFΔ⟩ := hfin Δ hΔ
  refine ⟨F, hF, fun Γ _ => ?_⟩
  refine ((V0Frame L).listSup F).closed Γ (Entails.weaken (cnfLe_nil L Γ) ?_)
  exact entails_mono L (phi_entails_top L Δ hΦΔ) (fun _ hx => hx ▸ hFΔ)

end ConcreteVietoris

/-! ### Uniqueness of the Vietoris frame up to isomorphism -/

lemma vietoris_compact_iff (L : Frame) (V : VietorisFrame L) :
    IsCompact L ↔ IsCompact V.frame := by
  constructor
  · intro hL
    let V0 := V0Vietoris L
    obtain ⟨f, ⟨hfbox, hfdiam⟩, _⟩ := V0.univ V.frame V.box V.diam V.rel
    obtain ⟨g, ⟨hgbox, hgdiam⟩, hguniq⟩ := V.univ V0.frame V0.box V0.diam V0.rel
    let fg : FrameHom V.frame V.frame := {
      toFun := fun x => f.toFun (g.toFun x)
      map_top := by rw [g.map_top, f.map_top]
      map_inf := fun x y => by rw [g.map_inf, f.map_inf]
      map_sSup := fun S => by
        rw [g.map_sSup, f.map_sSup]
        congr 1; funext z; apply propext
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨g.toFun x, ⟨x, hx, rfl⟩, rfl⟩
    }
    let idV : FrameHom V.frame V.frame := {
      toFun := fun x => x
      map_top := rfl
      map_inf := fun _ _ => rfl
      map_sSup := fun S => by
        congr 1; funext z; apply propext
        exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
    }
    obtain ⟨u, ⟨_, _⟩, hu⟩ := V.univ V.frame V.box V.diam V.rel
    have hfg_u : ∀ x, fg.toFun x = u.toFun x :=
      hu fg (fun a => by simp [fg, hgbox, hfbox]) (fun a => by simp [fg, hgdiam, hfdiam])
    have hid_u : ∀ x, idV.toFun x = u.toFun x :=
      hu idV (fun _ => rfl) (fun _ => rfl)
    have hfg : ∀ x, f.toFun (g.toFun x) = x := fun x => (hfg_u x).trans (hid_u x).symm
    let gf : FrameHom V0.frame V0.frame := {
      toFun := fun x => g.toFun (f.toFun x)
      map_top := by rw [f.map_top, g.map_top]
      map_inf := fun x y => by rw [f.map_inf, g.map_inf]
      map_sSup := fun S => by
        rw [f.map_sSup, g.map_sSup]
        congr 1; funext z; apply propext
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨f.toFun x, ⟨x, hx, rfl⟩, rfl⟩
    }
    let idV0 : FrameHom V0.frame V0.frame := {
      toFun := fun x => x
      map_top := rfl
      map_inf := fun _ _ => rfl
      map_sSup := fun S => by
        congr 1; funext z; apply propext
        exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
    }
    obtain ⟨u0, ⟨_, _⟩, hu0⟩ := V0.univ V0.frame V0.box V0.diam V0.rel
    have hgf_u0 : ∀ x, gf.toFun x = u0.toFun x :=
      hu0 gf (fun a => by simp [gf, hfbox, hgbox]) (fun a => by simp [gf, hfdiam, hgdiam])
    have hid0_u0 : ∀ x, idV0.toFun x = u0.toFun x :=
      hu0 idV0 (fun _ => rfl) (fun _ => rfl)
    have hgf : ∀ x, g.toFun (f.toFun x) = x := fun x => (hgf_u0 x).trans (hid0_u0 x).symm
    exact IsCompact.of_iso f g hfg (v0_compact L hL)
  · exact compact_of_vietoris_compact L V

/-! ### Non-degeneracy witnesses: `PropFrame` compact, `NatDownFrame` non-compact -/

lemma propFrame_compact : IsCompact PropFrame := by
  intro S hS
  obtain ⟨p, hpS, hp⟩ := hS trivial
  refine ⟨[p], (fun x hx => by change x ∈ ([p] : List Prop) at hx; cases hx with | head => exact hpS | tail _ h => cases h), ?_⟩
  intro _
  exact ⟨p, Or.inl rfl, hp⟩

def natDownSeg (k : Nat) : NatDownFrame.Carrier :=
  ⟨fun n => n ≤ k, fun _ _ hmn hnk => Nat.le_trans hmn hnk⟩

lemma natDownFrame_listSup_bound :
    ∀ F : List NatDownFrame.Carrier,
      (∀ U ∈ F, ∃ k : Nat, U = natDownSeg k) →
      ∃ M : Nat, ∀ n, (NatDownFrame.listSup F).1 n → n ≤ M := by
  intro F
  induction F with
  | nil =>
    intro _
    exact ⟨0, fun _ ⟨_, h, _⟩ => False.elim h⟩
  | cons U tl ih =>
    intro hF
    obtain ⟨k, rfl⟩ := hF U (by simp)
    obtain ⟨M, hM⟩ := ih (fun V hV => hF V (by simp [hV]))
    refine ⟨max k M, fun n hn => ?_⟩
    obtain ⟨W, rfl | rfl, hWn⟩ := hn
    · exact Nat.le_trans hWn (Nat.le_max_left k M)
    · exact Nat.le_trans (hM n hWn) (Nat.le_max_right k M)

lemma natDownFrame_not_compact : ¬ IsCompact NatDownFrame := by
  intro hC
  let S : NatDownFrame.Carrier → Prop := fun U => ∃ k : Nat, U = natDownSeg k
  have hcov : NatDownFrame.le NatDownFrame.top (NatDownFrame.sSup S) := by
    intro n _
    exact ⟨natDownSeg n, ⟨n, rfl⟩, Nat.le_refl n⟩
  obtain ⟨F, hF, hFtop⟩ := hC S hcov
  obtain ⟨M, hM⟩ := natDownFrame_listSup_bound F hF
  have hle := hM (M + 1) (hFtop (M + 1) trivial)
  exact Nat.not_succ_le_self M hle

end OMA.S_mo_496372

theorem OMA.solution : type_of% @OMA.S_mo_496372.main :=
  ⟨fun L => ⟨OMA.S_mo_496372.V0Vietoris L⟩,
   OMA.S_mo_496372.vietoris_compact_iff,
   OMA.S_mo_496372.propFrame_compact,
   OMA.S_mo_496372.natDownFrame_not_compact⟩
