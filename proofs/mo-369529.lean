import OMAStatements.S_mo_369529
-- ID: mo-369529
-- UTC: 2026-12-22T07:35:45Z
-- SHA: 1f852208f3c103e5a97cc0bfb1b815ca1fa1c853
-- Model: GPT-6

open OMA.S_mo_369529 Ordinal

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_369529.main := by
  classical
  let down : Formula := .allElem 1 (.allOrd 1 (.impl (.lt 1 0)
    (.impl (.graphMem 1 1) (.allElem 2 (.impl (.rel 2 1)
      (.not (.allOrd 2 (.impl (.lt 2 1) (.not (.graphMem 2 2))))))))))
  let rank (i : ℕ) : Formula := .not (.allGraph (.not (.conj down
    (.allElem 1 (.impl (.rel 1 i)
      (.not (.allOrd 1 (.impl (.lt 1 0) (.not (.graphMem 1 1))))))))))
  let good (i : ℕ) : Formula := .not (.allOrd 0 (.impl (.lt 0 3) (.not (rank i))))
  let sentence : Formula := .not (.allOrd 3 (.not (.allOrder (.allElem 0
    (.impl (.allElem 4 (.impl (.rel 4 0) (good 4))) (good 0))))))
  refine ⟨sentence, by decide +revert, ?_⟩
  intro levels level
  suffices H : ∀ L : AdmissibleLevel, L.height < level →
      (L.Satisfies level sentence ↔ L.recSup < level) from
    ⟨fun h L hl ht => (H L ht).mp (h L hl ht),
     fun h L hl ht => (H L ht).mpr (h L hl ht)⟩
  intro L ht
  let P (r : ElemRel L.Carrier) (t : Ordinal.{0}) (x : L.Carrier) (b : Ordinal.{0}) :=
    ∃ g ∈ L.graphs t, (∀ y, ∀ d < b, g y d → ∀ z, r z y → ∃ e < d, g z e) ∧
      ∀ y, r y x → ∃ d < b, g y d
  let Q (r : ElemRel L.Carrier) (v : Ordinal.{0}) (x : L.Carrier) :=
    ∃ b < v, P r level x b
  have sem (t : Ordinal.{0}) (r : ElemRel L.Carrier) (xs : ℕ → L.Carrier)
      (os : ℕ → Ordinal.{0}) (g : OrdGraph L.Carrier) (i : ℕ) (hi : i ≠ 1)
      (hb : os 0 < t) :
      holds t L.recOrders (L.graphs t) (rank i) xs os g r ↔ P r t (xs i) (os 0) := by
    simp [rank, down, holds, Function.update_of_ne hi, not_forall, P]
    constructor
    · rintro ⟨f,hf,h,k⟩
      refine ⟨f,hf,?_,?_⟩
      · intro y d hd hg z hz
        obtain ⟨e,_,he,hg'⟩ := h y d (hd.trans hb) hd hg z hz
        exact ⟨e,he,hg'⟩
      · intro y hy
        obtain ⟨d,_,hd,hg⟩ := k y hy
        exact ⟨d,hd,hg⟩
    · rintro ⟨f,hf,h,k⟩
      refine ⟨f,hf,?_,?_⟩
      · intro y d _ hd hg z hz
        obtain ⟨e,he,hg'⟩ := h y d hd hg z hz
        exact ⟨e,he.trans (hd.trans hb),he,hg'⟩
      · intro y hy
        obtain ⟨d,hd,hg⟩ := k y hy
        exact ⟨d,hd.trans hb,hd,hg⟩
  have semQ (r : ElemRel L.Carrier) (xs : ℕ → L.Carrier)
      (os : ℕ → Ordinal.{0}) (g : OrdGraph L.Carrier) (i : ℕ) (hi : i ≠ 1)
      (hv : os 3 < level) :
      holds level L.recOrders (L.graphs level) (good i) xs os g r ↔ Q r (os 3) (xs i) := by
    simp only [good, holds, not_forall, Classical.not_imp, not_not,
      Function.update_self, Function.update_of_ne (show (3:ℕ) ≠ 0 by decide)]
    constructor
    · rintro ⟨b,hb,hv',h⟩
      exact ⟨b,hv',(sem level r xs (Function.update os 0 b) g i hi (by simpa)).mp h⟩
    · rintro ⟨b,hb,h⟩
      exact ⟨b,hb.trans hv,hb,(sem level r xs (Function.update os 0 b) g i hi
        (by simpa using hb.trans hv)).mpr h⟩
  have spec : L.Satisfies level sentence ↔ ∃ v < level, ∀ r ∈ L.recOrders,
      ∀ x, (∀ y, r y x → Q r v y) → Q r v x := by
    simp only [AdmissibleLevel.Satisfies, sentence, holds,
      not_not, Function.update_self, Function.update_of_ne (show (0:ℕ) ≠ 4 by decide)]
    rw [not_forall]
    simp only [Classical.not_imp, not_not]
    apply exists_congr
    intro v
    apply and_congr_right
    intro hv
    simp only [semQ _ _ (Function.update (fun _ => 0) 3 v) _ 4 (by decide)
      (by simpa using hv), semQ _ _ (Function.update (fun _ => 0) 3 v) _ 0 (by decide)
      (by simpa using hv), Function.update_self]
  rw [spec]
  have descend (r : ElemRel L.Carrier) (t : Ordinal.{0}) (x : L.Carrier)
      (b : Ordinal.{0}) (h : P r t x b) (y) (hy : r y x) : ∃ d < b, P r t y d := by
    obtain ⟨g,hg,hd,hc⟩ := h
    obtain ⟨d,hdb,hy'⟩ := hc y hy
    exact ⟨d,hdb,g,hg,fun z e he => hd z e (he.trans hdb),hd y d hdb hy'⟩
  constructor
  · rintro ⟨v,hv,prog⟩
    refine lt_of_le_of_lt ?_ hv
    unfold AdmissibleLevel.recSup
    apply Ordinal.iSup_le
    rintro ⟨r,hr,hw⟩
    change @Ordinal.type _ r hw ≤ v
    have : IsWellOrder L.Carrier r := hw
    have small (b : Ordinal.{0}) : ∀ x, P r level x b → typein r x ≤ b := by
      induction b using WellFoundedLT.induction with
      | _ b ih =>
        intro x hx
        apply le_of_not_gt
        intro h
        obtain ⟨y,hy⟩ := typein_surj r (h.trans (typein_lt_type r x))
        obtain ⟨d,hd,hy'⟩ := descend r level x b hx y
          ((typein_lt_typein r).mp (by rwa [hy]))
        exact (not_lt_of_ge (ih d hd y hy')) (hy.symm ▸ hd)
    apply le_of_not_gt
    intro h
    obtain ⟨x,hx⟩ := typein_surj r h
    have q : Q r v x := hw.wf.induction x (C := Q r v) (prog r hr)
    obtain ⟨b,hb,hp⟩ := q
    exact (not_lt_of_ge (small b x hp)) (by rwa [hx])
  · intro hsup
    refine ⟨L.recSup,hsup,?_⟩
    intro r hr x hyp
    have := L.recOrders_strict r hr
    have ac (b : Ordinal.{0}) : ∀ y, P r level y b → Acc r y := by
      induction b using WellFoundedLT.induction with
      | _ b ih =>
        intro y hy
        refine Acc.intro y fun z hz => ?_
        obtain ⟨d,hd,hz'⟩ := descend r level y b hy z hz
        exact ih d hd z hz'
    have ax : Acc r x := by
      refine Acc.intro x fun y hy => ?_
      obtain ⟨b,_,h⟩ := hyp y hy
      exact ac b y h
    let s := spliceOrder L.baseOrd r x
    have hs : s ∈ L.recOrders := L.recOrders_splice r hr x
    have := L.recOrders_strict s hs
    have eqs (a b) (hb : r b x ∨ b = x) : s a b ↔ r a b := by
      simp [s,spliceOrder,hb]
    have init : ∀ y, Acc r y → (r y x ∨ y = x) → Acc s y := by
      intro y hy
      induction hy with
      | intro y _ ih =>
        intro h
        refine Acc.intro y fun z hz => ?_
        have hzy := (eqs z y h).mp hz
        apply ih z hzy
        exact Or.inl (h.elim (fun h' => IsTrans.trans _ _ _ hzy h') (fun e => e ▸ hzy))
    have first (y) (hy : r y x ∨ y = x) : Acc s y := by
      apply init y _ hy
      rcases hy with h | rfl
      · exact ax.inv h
      · exact ax
    have wf : WellFounded s := by
      constructor
      intro y
      induction y using L.baseOrd_wf.induction with
      | _ y ih =>
        by_cases h : r y x ∨ y = x
        · exact first y h
        refine Acc.intro y fun z hz => ?_
        simp only [s,spliceOrder,if_neg h] at hz
        exact hz.elim (first z) (ih z)
    have : IsWellOrder L.Carrier s := { wf := wf }
    have bound (u : ElemRel L.Carrier) (hu : u ∈ L.recOrders)
        (k : IsWellOrder L.Carrier u) : @Ordinal.type _ u k ≤ L.recSup := by
      unfold AdmissibleLevel.recSup
      exact Ordinal.le_iSup (fun a : {a : ElemRel L.Carrier //
        a ∈ L.recOrders ∧ IsWellOrder L.Carrier a} => @Ordinal.type _ a.val a.property.2)
          ⟨u,hu,k⟩
    obtain ⟨u,hu,k,hk⟩ := L.recOrders_pad s hs inferInstance
    let T := padStage L.height
    have step {a b : Ordinal.{0}} (hab : a < b) : T a + omega0 ≤ T b := by
      unfold T padStage
      rw [add_assoc, ← Ordinal.mul_succ]
      exact add_le_add_right (mul_le_mul_right (Order.succ_le_iff.mpr hab) _) _
    have big (a : Ordinal.{0}) : a ≤ T a :=
      le_add_left (Ordinal.le_mul_right a omega0_pos)
    have build (y : L.Carrier) : (r y x ∨ y = x) →
        ∀ t, T (typein s y) + omega0 ≤ t → P r t y (typein s y) := by
      induction y using wf.induction with
      | _ y ih =>
        intro hy t ht'
        let b := typein s y
        let l := T b
        let f : OrdGraph L.Carrier := fun z d => d < l ∧
          holds l L.recOrders (L.graphs l) (rank 0) (Function.update (fun _ => y) 0 z)
            (fun _ => d) (fun _ _ => False) r
        have hf : f ∈ L.graphs t :=
          L.graphs_mono ht' (L.graphs_def l le_self_add r hr y (rank 0))
        have ff (z : L.Carrier) (d : Ordinal.{0}) (hd : d < b) :
            f z d ↔ P r l z d := by
          have hl : d < l := hd.trans_le (big b)
          unfold f
          rw [and_iff_right hl, sem _ _ _ _ _ 0 (by decide) hl, Function.update_self]
        refine ⟨f,hf,?_,?_⟩
        · intro z d hd hz w hw
          obtain ⟨e,he,hw'⟩ := descend r l z d ((ff z d hd).mp hz) w hw
          exact ⟨e,he,(ff w e (he.trans hd)).mpr hw'⟩
        · intro z hz
          have hzy := (eqs z y hy).mpr hz
          have hz' : typein s z < b := (typein_lt_typein s).mpr hzy
          refine ⟨_,hz',(ff z _ hz').mpr (ih z hzy ?_ l (step hz'))⟩
          exact Or.inl (hy.elim (fun h => IsTrans.trans _ _ _ hz h) (fun e => e ▸ hz))
    exact ⟨typein s x,(typein_lt_type s x).trans_le (bound s hs inferInstance),
      build x (Or.inr rfl) level ((step (typein_lt_type s x)).trans
        (hk.trans ((bound u hu k).trans hsup.le)))⟩

