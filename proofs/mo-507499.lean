import OMAStatements.S_mo_507499

open OMA.S_mo_507499

/-! ## Section 1: Constructive Helpers & Determinism (Parts 1a & 1b) -/

private theorem decidable_by_cases {P Q : Prop} [Decidable Q]
    (h1 : P → Q) (h2 : ¬ P → Q) : Q :=
  Decidable.byContradiction fun hnq => hnq (h2 fun hp => hnq (h1 hp))

private theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (Bool.false_ne_true (h.mpr rfl))
  · exact False.elim (Bool.false_ne_true (h.mp rfl))
  · rfl

private theorem cfg_ext {M : ITTM} {c₁ c₂ : Cfg M}
    (hs : c₁.state = c₂.state) (hh : c₁.head = c₂.head)
    (ht : ∀ i, c₁.tape i = c₂.tape i) : c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only [Cfg.mk.injEq]
  exact ⟨hs, hh, funext ht⟩

private theorem validComp_unique (M : ITTM) (y : Nat → Bool) (O : StageOrder)
    (cfg₁ cfg₂ : O.α → Cfg M)
    (h₁ : IsValidComp M y O cfg₁) (h₂ : IsValidComp M y O cfg₂) :
    ∀ t, cfg₁ t = cfg₂ t := by
  intro t
  induction t using O.wf.induction with
  | h t ih =>
    rcases O.zero_le t with rfl | h0t
    · rw [h₁.1, h₂.1]
    · have ht0 : t ≠ O.zero := fun heq => O.irrefl O.zero (heq ▸ h0t)
      have hSuccCase : (∃ s, IsSucc O s t) → cfg₁ t = cfg₂ t := by
        rintro ⟨s, hs⟩
        rw [h₁.2.1 s t hs, h₂.2.1 s t hs, ih s hs.1]
      have hLimCase : (¬ ∃ s, IsSucc O s t) → cfg₁ t = cfg₂ t := by
        intro hno
        have hlim : IsLimit O t := ⟨ht0, fun s hs => hno ⟨s, hs⟩⟩
        have hl₁ := h₁.2.2 t hlim
        have hl₂ := h₂.2.2 t hlim
        apply cfg_ext
        · rw [hl₁.1, hl₂.1]
        · rw [hl₁.2.1, hl₂.2.1]
        · intro i
          apply bool_eq_of_iff
          rw [hl₁.2.2 i, hl₂.2.2 i]
          constructor
          · intro h s hst
            rcases h s hst with ⟨u, hsu, hut, htu⟩
            exact ⟨u, hsu, hut, ih u hut ▸ htu⟩
          · intro h s hst
            rcases h s hst with ⟨u, hsu, hut, htu⟩
            exact ⟨u, hsu, hut, (ih u hut).symm ▸ htu⟩
      apply cfg_ext
      · exact decidable_by_cases (P := ∃ s, IsSucc O s t)
          (fun h => congrArg Cfg.state (hSuccCase h))
          (fun h => congrArg Cfg.state (hLimCase h))
      · exact decidable_by_cases (P := ∃ s, IsSucc O s t)
          (fun h => congrArg Cfg.head (hSuccCase h))
          (fun h => congrArg Cfg.head (hLimCase h))
      · intro i
        exact decidable_by_cases (P := ∃ s, IsSucc O s t)
          (fun h => congrFun (congrArg Cfg.tape (hSuccCase h)) i)
          (fun h => congrFun (congrArg Cfg.tape (hLimCase h)) i)

private theorem initSeg_inj {O₁ O₂ : StageOrder} (e : InitSeg O₁ O₂) {x y : O₁.α}
    (h : e.toFun x = e.toFun y) : x = y := by
  rcases O₁.trichotomy x y with hlt | rfl | hgt
  · have h1 := e.strictMono hlt
    rw [h] at h1
    exact False.elim (O₂.irrefl _ h1)
  · rfl
  · have h1 := e.strictMono hgt
    rw [h] at h1
    exact False.elim (O₂.irrefl _ h1)

private theorem initSeg_lt_iff {O₁ O₂ : StageOrder} (e : InitSeg O₁ O₂) {x y : O₁.α} :
    O₂.lt (e.toFun x) (e.toFun y) ↔ O₁.lt x y := by
  constructor
  · intro h
    rcases O₁.trichotomy x y with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (O₂.irrefl _ h)
    · exact False.elim (O₂.irrefl _ (O₂.trans h (e.strictMono hgt)))
  · exact e.strictMono

private theorem initSeg_le_iff {O₁ O₂ : StageOrder} (e : InitSeg O₁ O₂) {x y : O₁.α} :
    O₂.le (e.toFun x) (e.toFun y) ↔ O₁.le x y := by
  constructor
  · rintro (heq | hlt)
    · exact Or.inl (initSeg_inj e heq)
    · exact Or.inr ((initSeg_lt_iff e).mp hlt)
  · rintro (rfl | hlt)
    · exact Or.inl rfl
    · exact Or.inr (e.strictMono hlt)

private theorem initSeg_zero {O₁ O₂ : StageOrder} (e : InitSeg O₁ O₂) :
    e.toFun O₁.zero = O₂.zero := by
  rcases O₂.zero_le (e.toFun O₁.zero) with h | hlt
  · exact h
  · rcases e.downClosed hlt with ⟨y, hy⟩
    have hy0 : O₁.lt y O₁.zero := (initSeg_lt_iff e).mp (hy.symm ▸ hlt)
    rcases O₁.zero_le y with rfl | h0y
    · exact False.elim (O₁.irrefl _ hy0)
    · exact False.elim (O₁.irrefl _ (O₁.trans hy0 h0y))

private theorem initSeg_isSucc_of {O₁ O₂ : StageOrder} (e : InitSeg O₁ O₂) {s t : O₁.α}
    (hs : IsSucc O₁ s t) : IsSucc O₂ (e.toFun s) (e.toFun t) := by
  refine ⟨e.strictMono hs.1, ?_⟩
  intro u hsu hut
  rcases e.downClosed hut with ⟨v, rfl⟩
  exact hs.2 v ((initSeg_lt_iff e).mp hsu) ((initSeg_lt_iff e).mp hut)

private theorem initSeg_isLimit_of {O₁ O₂ : StageOrder} (e : InitSeg O₁ O₂) {t : O₁.α}
    (hlim : IsLimit O₁ t) : IsLimit O₂ (e.toFun t) := by
  refine ⟨?_, ?_⟩
  · intro h0
    exact hlim.1 (initSeg_inj e (h0.trans (initSeg_zero e).symm))
  · intro z hz
    rcases e.downClosed hz.1 with ⟨s, rfl⟩
    apply hlim.2 s
    refine ⟨(initSeg_lt_iff e).mp hz.1, ?_⟩
    intro u hsu hut
    exact hz.2 (e.toFun u) (e.strictMono hsu) (e.strictMono hut)

private theorem validComp_initSeg_agree (M : ITTM) (y : Nat → Bool)
    (O₁ O₂ : StageOrder) (e : InitSeg O₁ O₂)
    (cfg₁ : O₁.α → Cfg M) (cfg₂ : O₂.α → Cfg M)
    (h₁ : IsValidComp M y O₁ cfg₁) (h₂ : IsValidComp M y O₂ cfg₂) :
    ∀ x, cfg₂ (e.toFun x) = cfg₁ x := by
  intro x
  induction x using O₁.wf.induction with
  | h x ih =>
    rcases O₁.zero_le x with rfl | h0x
    · rw [initSeg_zero e, h₁.1, h₂.1]
    · have hx0 : x ≠ O₁.zero := fun heq => O₁.irrefl O₁.zero (heq ▸ h0x)
      have hSuccCase : (∃ s, IsSucc O₁ s x) → cfg₂ (e.toFun x) = cfg₁ x := by
        rintro ⟨s, hs⟩
        rw [h₂.2.1 (e.toFun s) (e.toFun x) (initSeg_isSucc_of e hs),
            h₁.2.1 s x hs, ih s hs.1]
      have hLimCase : (¬ ∃ s, IsSucc O₁ s x) → cfg₂ (e.toFun x) = cfg₁ x := by
        intro hno
        have hlim₁ : IsLimit O₁ x := ⟨hx0, fun s hs => hno ⟨s, hs⟩⟩
        have hlim₂ : IsLimit O₂ (e.toFun x) := initSeg_isLimit_of e hlim₁
        have hl₁ := h₁.2.2 x hlim₁
        have hl₂ := h₂.2.2 (e.toFun x) hlim₂
        apply cfg_ext
        · rw [hl₂.1, hl₁.1]
        · rw [hl₂.2.1, hl₁.2.1]
        · intro i
          apply bool_eq_of_iff
          rw [hl₂.2.2 i, hl₁.2.2 i]
          constructor
          · intro h s hsx
            rcases h (e.toFun s) (e.strictMono hsx) with ⟨v, hsv, hvx, htv⟩
            rcases e.downClosed hvx with ⟨u, rfl⟩
            have hux : O₁.lt u x := (initSeg_lt_iff e).mp hvx
            exact ⟨u, (initSeg_le_iff e).mp hsv, hux, ih u hux ▸ htv⟩
          · intro h z hzx
            rcases e.downClosed hzx with ⟨s, rfl⟩
            rcases h s ((initSeg_lt_iff e).mp hzx) with ⟨u, hsu, hux, htu⟩
            exact ⟨e.toFun u, (initSeg_le_iff e).mpr hsu, e.strictMono hux,
              (ih u hux).symm ▸ htu⟩
      apply cfg_ext
      · exact decidable_by_cases (P := ∃ s, IsSucc O₁ s x)
          (fun h => congrArg Cfg.state (hSuccCase h))
          (fun h => congrArg Cfg.state (hLimCase h))
      · exact decidable_by_cases (P := ∃ s, IsSucc O₁ s x)
          (fun h => congrArg Cfg.head (hSuccCase h))
          (fun h => congrArg Cfg.head (hLimCase h))
      · intro i
        exact decidable_by_cases (P := ∃ s, IsSucc O₁ s x)
          (fun h => congrFun (congrArg Cfg.tape (hSuccCase h)) i)
          (fun h => congrFun (congrArg Cfg.tape (hLimCase h)) i)

/-! ## Section 2: Strong-Repeat Stability & Non-Halting (Part 2a) -/

private theorem find_block_interval (O : StageOrder) (seq : Nat → O.α)
    (u : O.α) (hge : O.le (seq 0) u) :
    ∀ m, O.lt u (seq m) → ∃ k, O.le (seq k) u ∧ O.lt u (seq (k + 1)) := by
  intro m
  induction m with
  | zero =>
    intro hlt
    rcases hge with rfl | hgt
    · exact False.elim (O.irrefl _ hlt)
    · exact False.elim (O.irrefl _ (O.trans hgt hlt))
  | succ m ih =>
    intro hlt
    rcases O.trichotomy u (seq m) with hlt' | rfl | hgt
    · exact ih hlt'
    · exact ⟨m, Or.inl rfl, hlt⟩
    · exact ⟨m, Or.inr hgt, hlt⟩

private theorem strongRepeat_stable_and_noHalt (M : ITTM) (y : Nat → Bool)
    (O : StageOrder) (cfg : O.α → Cfg M) (seq : Nat → O.α) (lim : O.α)
    (hValid : IsValidComp M y O cfg)
    (hRep : IsStrongRepeat M O cfg (seq 0) (seq 1))
    (hSeq : IsPeriodicBlockSeq O seq lim)
    (hBlk : RepeatsFirstBlock M O cfg seq) :
    cfg lim = cfg (seq 0) ∧
    ((∀ u, O.lt u (seq 1) → (cfg u).state ≠ M.qHalt) →
      ∀ u, O.le u lim → (cfg u).state ≠ M.qHalt) := by
  have hLim : IsLimit O lim := by
    refine ⟨?_, ?_⟩
    · intro h0
      have hlt : O.lt (seq 0) O.zero := h0 ▸ hSeq.2.1 0
      rcases O.zero_le (seq 0) with heq | hgt
      · exact O.irrefl _ (heq ▸ hlt)
      · exact O.irrefl _ (O.trans hlt hgt)
    · intro s hs
      rcases hSeq.2.2 s hs.1 with ⟨k, hsk⟩
      exact hs.2 (seq k) hsk (hSeq.2.1 k)
  have hLimCfg := hValid.2.2 lim hLim
  have hSeq0Cfg := hValid.2.2 (seq 0) hRep.1
  have hEqLim : cfg lim = cfg (seq 0) := by
    apply cfg_ext
    · rw [hLimCfg.1, hSeq0Cfg.1]
    · rw [hLimCfg.2.1, hSeq0Cfg.2.1]
    · intro i
      cases hbi : (cfg (seq 0)).tape i
      · cases hli : (cfg lim).tape i
        · rfl
        · have hcof := (hLimCfg.2.2 i).mp hli (seq 0) (hSeq.2.1 0)
          rcases hcof with ⟨u, hsu, hulim, htu⟩
          rcases hSeq.2.2 u hulim with ⟨m, hum⟩
          rcases find_block_interval O seq u hsu m hum with ⟨k, hku, huk⟩
          rcases (hBlk k).2 u hku huk with ⟨v, h0v, hv1, htv, _⟩
          have hvf : (cfg v).tape i = false := hRep.2.2.2.2 i hbi v h0v hv1
          rw [htv, hvf] at htu
          exact False.elim (Bool.false_ne_true htu)
      · apply (hLimCfg.2.2 i).mpr
        intro s hsl
        rcases hSeq.2.2 s hsl with ⟨k, hsk⟩
        refine ⟨seq k, Or.inr hsk, hSeq.2.1 k, ?_⟩
        rw [(hBlk k).1]
        exact hbi
  refine ⟨hEqLim, ?_⟩
  intro hNo u hule
  rcases hule with rfl | hulim
  · rw [hEqLim]
    exact hNo (seq 0) hRep.2.2.1
  · rcases O.trichotomy u (seq 0) with hlt0 | rfl | hgt0
    · exact hNo u (O.trans hlt0 hRep.2.2.1)
    · exact hNo (seq 0) hRep.2.2.1
    · rcases hSeq.2.2 u hulim with ⟨m, hum⟩
      rcases find_block_interval O seq u (Or.inr hgt0) m hum with ⟨k, hku, huk⟩
      rcases (hBlk k).2 u hku huk with ⟨v, _, hv1, _, hsv⟩
      rw [hsv]
      exact hNo v hv1

/-! ## Section 3: Concrete Naive-Repeat Counterexample `flashMachine` (Part 2b) -/

private def flashComp : Omega2Plus2 → Cfg flashMachine
  | .pair _ 0 => { state := ⟨0, by decide⟩, head := 0, tape := fun _ => false }
  | .pair _ 1 => { state := ⟨1, by decide⟩, head := 0, tape := fun i => decide (i = 0) }
  | .pair _ (_ + 2) => { state := ⟨2, by decide⟩, head := 0, tape := fun _ => false }
  | .top0 => { state := ⟨0, by decide⟩, head := 0, tape := fun i => decide (i = 0) }
  | .top1 => { state := ⟨3, by decide⟩, head := 0, tape := fun i => decide (i = 0) }

private theorem omega2Plus2_isSucc_elim {s t : Omega2Plus2}
    (hs : IsSucc omega2Plus2Order s t) :
    (∃ a b, s = .pair a b ∧ t = .pair a (b + 1)) ∨ (s = .top0 ∧ t = .top1) := by
  cases s with
  | pair a b =>
    cases t with
    | pair a' b' =>
      rcases hs.1 with ha | ⟨rfl, hb⟩
      · exact False.elim (hs.2 (.pair a (b + 1)) (Or.inr ⟨rfl, Nat.lt_succ_self b⟩) (Or.inl ha))
      · cases b' with
        | zero => exact False.elim (Nat.not_lt_zero b hb)
        | succ b'' =>
          have hle : b ≤ b'' := Nat.lt_succ_iff.mp hb
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl ⟨a, b, rfl, rfl⟩
          · exact False.elim (hs.2 (.pair a (b + 1))
              (Or.inr ⟨rfl, Nat.lt_succ_self b⟩)
              (Or.inr ⟨rfl, Nat.succ_lt_succ hlt⟩))
    | top0 =>
      exact False.elim (hs.2 (.pair a (b + 1)) (Or.inr ⟨rfl, Nat.lt_succ_self b⟩) trivial)
    | top1 =>
      exact False.elim (hs.2 .top0 trivial trivial)
  | top0 =>
    cases t with
    | pair _ _ => exact False.elim hs.1
    | top0 => exact False.elim hs.1
    | top1 => exact Or.inr ⟨rfl, rfl⟩
  | top1 => exact False.elim hs.1

private theorem omega2Plus2_isSucc_pair (a b : Nat) :
    IsSucc omega2Plus2Order (.pair a b) (.pair a (b + 1)) := by
  refine ⟨Or.inr ⟨rfl, Nat.lt_succ_self b⟩, ?_⟩
  intro u hsu hut
  cases u with
  | pair a' b' =>
    rcases hsu with ha | ⟨rfl, hb⟩
    · rcases hut with ha' | ⟨rfl, _⟩
      · exact Nat.lt_irrefl a (Nat.lt_trans ha ha')
      · exact Nat.lt_irrefl _ ha
    · rcases hut with ha' | ⟨_, hb'⟩
      · exact Nat.lt_irrefl _ ha'
      · exact Nat.not_lt.mpr (Nat.succ_le_of_lt hb) hb'
  | top0 => exact False.elim hut
  | top1 => exact False.elim hut

private theorem omega2Plus2_isSucc_top :
    IsSucc omega2Plus2Order .top0 .top1 := by
  refine ⟨trivial, ?_⟩
  intro u hsu hut
  cases u with
  | pair _ _ => exact False.elim hsu
  | top0 => exact False.elim hsu
  | top1 => exact False.elim hut

private theorem omega2Plus2_isLimit_pair_zero (a : Nat) :
    IsLimit omega2Plus2Order (.pair (a + 1) 0) := by
  refine ⟨fun h => Omega2Plus2.noConfusion h (fun h1 _ => Nat.succ_ne_zero a h1), ?_⟩
  intro s hs
  rcases omega2Plus2_isSucc_elim hs with ⟨a', b', _, ht⟩ | ⟨_, ht⟩
  · injection ht with _ hb
    exact Nat.succ_ne_zero b' hb.symm
  · exact Omega2Plus2.noConfusion ht

private theorem omega2Plus2_isLimit_elim {t : Omega2Plus2}
    (hlim : IsLimit omega2Plus2Order t) :
    (∃ a, t = .pair (a + 1) 0) ∨ t = .top0 := by
  cases t with
  | pair a b =>
    cases b with
    | zero =>
      cases a with
      | zero => exact False.elim (hlim.1 rfl)
      | succ a' => exact Or.inl ⟨a', rfl⟩
    | succ b' => exact False.elim (hlim.2 (.pair a b') (omega2Plus2_isSucc_pair a b'))
  | top0 => exact Or.inr rfl
  | top1 => exact False.elim (hlim.2 .top0 omega2Plus2_isSucc_top)

private theorem flashMachine_counterexample :
    ∃ cfg : Omega2Plus2 → Cfg flashMachine,
      IsValidComp flashMachine (fun _ => false) omega2Plus2Order cfg ∧
      IsLimit omega2Plus2Order (.pair 1 0) ∧
      IsLimit omega2Plus2Order (.pair 2 0) ∧
      cfg (.pair 1 0) = cfg (.pair 2 0) ∧
      (cfg .top1).state = flashMachine.qHalt := by
  refine ⟨flashComp, ?_, omega2Plus2_isLimit_pair_zero 0,
    omega2Plus2_isLimit_pair_zero 1, rfl, rfl⟩
  refine ⟨rfl, ?_, ?_⟩
  · intro s t hs
    rcases omega2Plus2_isSucc_elim hs with ⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases b with
      | zero =>
        apply cfg_ext
        · rfl
        · rfl
        · intro i; cases i <;> rfl
      | succ b' =>
        cases b' with
        | zero =>
          apply cfg_ext
          · rfl
          · rfl
          · intro i; cases i <;> rfl
        | succ b'' =>
          apply cfg_ext
          · rfl
          · rfl
          · intro i; cases i <;> rfl
    · apply cfg_ext
      · rfl
      · rfl
      · intro i; cases i <;> rfl
  · intro t hlim
    rcases omega2Plus2_isLimit_elim hlim with ⟨a, rfl⟩ | rfl
    · refine ⟨rfl, rfl, ?_⟩
      intro i
      constructor
      · intro h
        exact False.elim (Bool.false_ne_true h)
      · intro hcof
        rcases hcof (.pair a 2) (Or.inl (Nat.lt_succ_self a)) with ⟨u, hsu, hut, htu⟩
        cases u with
        | pair a' b' =>
          have ha' : a' = a := by
            have hge : a ≤ a' := by
              rcases hsu with heq | (hlt | ⟨heq, _⟩)
              · injection heq with h1 _
                exact Nat.le_of_eq h1
              · exact Nat.le_of_lt hlt
              · exact Nat.le_of_eq heq
            have hlt : a' < a + 1 := by
              rcases hut with hlt | ⟨_, hb⟩
              · exact hlt
              · exact False.elim (Nat.not_lt_zero b' hb)
            exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
          subst ha'
          have hb2 : 2 ≤ b' := by
            rcases hsu with heq | (hlt | ⟨_, hb⟩)
            · injection heq with _ h2
              exact Nat.le_of_eq h2
            · exact False.elim (Nat.lt_irrefl _ hlt)
            · exact Nat.le_of_lt hb
          cases b' with
          | zero => exact False.elim (Nat.not_le_of_lt (by decide : 0 < 2) hb2)
          | succ b'' =>
            cases b'' with
            | zero => exact False.elim (Nat.not_le_of_lt (by decide : 1 < 2) hb2)
            | succ _ => exact False.elim (Bool.false_ne_true htu)
        | top0 => exact False.elim hut
        | top1 => exact False.elim hut
    · refine ⟨rfl, rfl, ?_⟩
      intro i
      cases i with
      | zero =>
        constructor
        · intro _ s hs
          cases s with
          | pair a _ =>
            exact ⟨.pair (a + 1) 1, Or.inr (Or.inl (Nat.lt_succ_self a)), trivial, rfl⟩
          | top0 => exact False.elim hs
          | top1 => exact False.elim hs
        · intro _
          rfl
      | succ k =>
        constructor
        · intro h
          exact False.elim (Bool.false_ne_true h)
        · intro hcof
          rcases hcof (.pair 0 0) trivial with ⟨u, _, hut, htu⟩
          cases u with
          | pair _ b =>
            cases b with
            | zero => exact False.elim (Bool.false_ne_true htu)
            | succ b' =>
              cases b' with
              | zero => exact False.elim (Bool.false_ne_true htu)
              | succ _ => exact False.elim (Bool.false_ne_true htu)
          | top0 => exact False.elim hut
          | top1 => exact False.elim hut

/-! ## Section 4: Reverse-Mathematics Complexity Collapses (Parts 3 & 4) -/

private theorem bounded_coding_delta11 (M : ITTM) (y : Nat → Bool)
    (O : StageOrder) (t : O.α) (P : Cfg M → Prop)
    (hEx : ∃ cfg, IsValidComp M y O cfg) :
    (∃ cfg, IsValidComp M y O cfg ∧ P (cfg t)) ↔
    (∀ cfg, IsValidComp M y O cfg → P (cfg t)) := by
  constructor
  · rintro ⟨cfg₁, hv₁, hp₁⟩ cfg₂ hv₂
    rw [validComp_unique M y O cfg₂ cfg₁ hv₂ hv₁ t]
    exact hp₁
  · intro hall
    rcases hEx with ⟨cfg, hv⟩
    exact ⟨cfg, hv, hall cfg hv⟩

private theorem ittm_coding_delta12 (M : ITTM) (y : Nat → Bool) (O : StageOrder)
    (hTerm : HasTerminatingCode M y O) :
    HaltsOnOrder M y O ↔ ∀ cfg, ¬ IsLoopCode M y O cfg := by
  constructor
  · rintro ⟨cfg₁, hv₁, t, ht⟩ cfg₂ ⟨hv₂, seq, lim, hRep, hSeq, hBlk, hNo, hTop⟩
    have hNoLim := (strongRepeat_stable_and_noHalt M y O cfg₂ seq lim hv₂ hRep hSeq hBlk).2 hNo
    have hEq := validComp_unique M y O cfg₂ cfg₁ hv₂ hv₁ t
    exact hNoLim t (hTop t) (hEq ▸ ht)
  · intro hNoLoop
    rcases hTerm with hHalt | ⟨cfg, hLoop⟩
    · exact hHalt
    · exact False.elim (hNoLoop cfg hLoop)

/-! ## Section 5: Constructive `Σ⁰₁` Decidability in `ω` Steps (Part 5) -/

private def searchFinCfg (y : Nat → Bool) : Nat → Cfg searchMachine
  | 0 => initCfg searchMachine y
  | k + 1 => stepCfg searchMachine (searchFinCfg y k)

private theorem searchFinCfg_all_false (y : Nat → Bool) (hAll : ∀ n, y n = false) :
    ∀ k, searchFinCfg y k = { state := ⟨0, by decide⟩, head := k, tape := y } := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [searchFinCfg, ih, stepCfg, searchMachine, hAll k, moveHead]
    rw [if_neg (by decide)]
    apply cfg_ext
    · rfl
    · rfl
    · intro i
      simp only [writeTape]
      by_cases hi : i = k
      · subst hi
        simp [hAll i]
      · simp [hi]

private theorem exists_least_true_aux (y : Nat → Bool) :
    ∀ n, y n = true → ∃ m, m ≤ n ∧ y m = true ∧ ∀ j, j < m → y j = false := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hcheck : ∀ k, k ≤ n →
        (∃ j, j < k ∧ y j = true) ∨ (∀ j, j < k → y j = false) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Or.inr (fun j hj => False.elim (Nat.not_lt_zero j hj))
      | succ k ihk =>
        intro hk
        rcases ihk (Nat.le_of_succ_le hk) with ⟨j, hjk, hj⟩ | hall
        · exact Or.inl ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
        · cases hyk : y k
          · refine Or.inr (fun j hj => ?_)
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hall j hlt
            · exact hyk
          · exact Or.inl ⟨k, Nat.lt_succ_self k, hyk⟩
    rcases hcheck n (Nat.le_refl n) with ⟨j, hjn, hj⟩ | hall
    · rcases ih j hjn hj with ⟨m, hmj, hm, hmin⟩
      exact ⟨m, Nat.le_trans hmj (Nat.le_of_lt hjn), hm, hmin⟩
    · exact ⟨n, Nat.le_refl n, hn, hall⟩

private theorem searchFinCfg_before_least (y : Nat → Bool) (n : Nat)
    (hmin : ∀ j, j < n → y j = false) :
    ∀ k, k ≤ n → searchFinCfg y k = { state := ⟨0, by decide⟩, head := k, tape := y } := by
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hk
    have hkn : k < n := hk
    have ihk := ih (Nat.le_of_lt hkn)
    simp only [searchFinCfg, ihk, stepCfg, searchMachine, hmin k hkn, moveHead]
    rw [if_neg (by decide)]
    apply cfg_ext
    · rfl
    · rfl
    · intro i
      simp only [writeTape]
      by_cases hi : i = k
      · subst hi
        simp [hmin i hkn]
      · simp [hi]

private theorem searchFinCfg_fill_left (y : Nat → Bool) (n : Nat)
    (hn : y n = true) (hmin : ∀ j, j < n → y j = false) :
    ∀ m, (searchFinCfg y (n + 1 + m)).state = ⟨1, by decide⟩ ∧
      (searchFinCfg y (n + 1 + m)).head = (n - 1) - m ∧
      (n ≤ m → (searchFinCfg y (n + 1 + m)).tape 0 = true) := by
  intro m
  induction m with
  | zero =>
    have hAtN := searchFinCfg_before_least y n hmin n (Nat.le_refl n)
    have hStep : searchFinCfg y (n + 1) =
        { state := ⟨1, by decide⟩, head := n - 1, tape := writeTape y n true } := by
      simp only [searchFinCfg, hAtN, stepCfg, searchMachine, hn, moveHead]
      rw [if_neg (by decide)]
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_zero, hStep]
    · rw [Nat.add_zero, hStep, Nat.sub_zero]
    · intro hn0
      have h0 : n = 0 := Nat.eq_zero_of_le_zero hn0
      subst h0
      rw [Nat.add_zero, hStep]
      rfl
  | succ m ih =>
    rcases ih with ⟨hst, hhd, ht0⟩
    have hEq : n + 1 + (m + 1) = (n + 1 + m) + 1 := Nat.add_assoc (n + 1) m 1 |>.symm
    have hNext : searchFinCfg y (n + 1 + (m + 1)) =
        { state := ⟨1, by decide⟩
          head := (n - 1 - m) - 1
          tape := writeTape (searchFinCfg y (n + 1 + m)).tape ((n - 1) - m) true } := by
      rw [hEq]
      change stepCfg searchMachine (searchFinCfg y (n + 1 + m)) = _
      unfold stepCfg
      rw [hst, hhd, if_neg (by decide)]
      cases (searchFinCfg y (n + 1 + m)).tape (n - 1 - m) <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hNext]
    · rw [hNext, Nat.sub_sub]
    · intro hle
      rw [hNext]
      rcases Nat.eq_or_lt_of_le hle with hEqN | hltN
      · have hzero : (n - 1) - m = 0 := by
          have : n - 1 ≤ m := by
            have := congrArg (fun x => x - 1) hEqN
            simpa using Nat.le_of_eq this
          exact Nat.sub_eq_zero_of_le this
        simp [writeTape, hzero]
      · have hnm : n ≤ m := Nat.le_of_lt_succ hltN
        by_cases hz : 0 = (n - 1) - m
        · simp [writeTape, hz]
        · simp [writeTape, hz, ht0 hnm]

private theorem omegaPlus1_isSucc_elim {s t : OmegaPlus1}
    (hs : IsSucc omegaPlus1Order s t) :
    ∃ n, s = .fin n ∧ t = .fin (n + 1) := by
  cases s with
  | fin m =>
    cases t with
    | fin k =>
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero m hs.1)
      | succ k' =>
        have hle : m ≤ k' := Nat.lt_succ_iff.mp hs.1
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · exact ⟨m, rfl, rfl⟩
        · exact False.elim (hs.2 (.fin (m + 1)) (Nat.lt_succ_self m) (Nat.succ_lt_succ hlt))
    | top =>
      exact False.elim (hs.2 (.fin (m + 1)) (Nat.lt_succ_self m) trivial)
  | top => exact False.elim hs.1

private theorem omegaPlus1_isSucc_fin (n : Nat) :
    IsSucc omegaPlus1Order (.fin n) (.fin (n + 1)) := by
  refine ⟨Nat.lt_succ_self n, ?_⟩
  intro u hsu hut
  cases u with
  | fin k => exact Nat.not_lt.mpr (Nat.succ_le_of_lt hsu) hut
  | top => exact False.elim hut

private theorem omegaPlus1_isLimit_elim {t : OmegaPlus1}
    (hlim : IsLimit omegaPlus1Order t) : t = .top := by
  cases t with
  | fin n =>
    cases n with
    | zero => exact False.elim (hlim.1 rfl)
    | succ k => exact False.elim (hlim.2 (.fin k) (omegaPlus1_isSucc_fin k))
  | top => rfl

private theorem searchMachine_decides_sigma01 (y : Nat → Bool) :
    ∃ cfg : OmegaPlus1 → Cfg searchMachine,
      IsValidComp searchMachine y omegaPlus1Order cfg ∧
      (cfg .top).state = searchMachine.qHalt ∧
      ((cfg .top).tape 0 = true ↔ ∃ n : Nat, y n = true) := by
  let topTape : Nat → Bool := fun i =>
    @decide (∀ m : Nat, ∃ k : Nat, m ≤ k ∧ (searchFinCfg y k).tape i = true)
      (Classical.propDecidable _)
  let cfg : OmegaPlus1 → Cfg searchMachine := fun
    | .fin k => searchFinCfg y k
    | .top => { state := searchMachine.qLim, head := 0, tape := topTape }
  have hValid : IsValidComp searchMachine y omegaPlus1Order cfg := by
    refine ⟨rfl, ?_, ?_⟩
    · intro s t hs
      rcases omegaPlus1_isSucc_elim hs with ⟨n, rfl, rfl⟩
      rfl
    · intro t hlim
      rcases omegaPlus1_isLimit_elim hlim with rfl
      refine ⟨rfl, rfl, ?_⟩
      intro i
      change topTape i = true ↔ _
      simp only [topTape, decide_eq_true_eq]
      constructor
      · intro hcof s hs
        cases s with
        | fin m =>
          rcases hcof m with ⟨k, hmk, hk⟩
          rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
          · exact ⟨.fin m, Or.inl rfl, trivial, hk⟩
          · exact ⟨.fin k, Or.inr hlt, trivial, hk⟩
        | top => exact False.elim hs
      · intro hcof m
        rcases hcof (.fin m) trivial with ⟨u, hmu, hut, htu⟩
        cases u with
        | fin k =>
          rcases hmu with heq | hlt
          · injection heq with hmk
            exact ⟨k, Nat.le_of_eq hmk, htu⟩
          · exact ⟨k, Nat.le_of_lt hlt, htu⟩
        | top => exact False.elim hut
  refine ⟨cfg, hValid, rfl, ?_⟩
  change topTape 0 = true ↔ ∃ n : Nat, y n = true
  simp only [topTape, decide_eq_true_eq]
  constructor
  · intro hcof
    apply Classical.byContradiction
    intro hno
    have hAll : ∀ n, y n = false := fun n => by
      cases hyn : y n
      · rfl
      · exact False.elim (hno ⟨n, hyn⟩)
    rcases hcof 0 with ⟨k, _, hk⟩
    rw [searchFinCfg_all_false y hAll k] at hk
    exact Bool.false_ne_true (hAll 0 ▸ hk)
  · intro hex
    rcases hex with ⟨n₀, hn₀⟩
    rcases exists_least_true_aux y n₀ hn₀ with ⟨n, _, hn, hmin⟩
    intro m
    let p := n + m
    refine ⟨n + 1 + p, ?_, ?_⟩
    · exact Nat.le_trans (Nat.le_add_left m (n + 1 + n)) (by omega)
    · exact (searchFinCfg_fill_left y n hn hmin p).2.2 (Nat.le_add_right n m)

/-! ## Final Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_507499.main := by
  exact ⟨validComp_unique, validComp_initSeg_agree, strongRepeat_stable_and_noHalt,
    flashMachine_counterexample, bounded_coding_delta11, ittm_coding_delta12,
    searchMachine_decides_sigma01⟩
