import OMAStatements.S_mo_58682
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_58682

theorem cha_inf_eq_left {H : CompleteHeytingAlg} {a b : H.carrier} (h : H.le a b) :
    H.inf a b = a :=
  H.le_antisymm (H.inf_le_left a b) (H.le_inf (H.le_refl a) h)

theorem cha_le_bot {H : CompleteHeytingAlg} {a : H.carrier} (h : H.le a H.bot) : a = H.bot :=
  H.le_antisymm h (H.bot_le a)

theorem cha_inf_bot_left {H : CompleteHeytingAlg} (x : H.carrier) : H.inf H.bot x = H.bot :=
  cha_le_bot (H.inf_le_left _ _)

theorem cha_inf_bot_right {H : CompleteHeytingAlg} (x : H.carrier) : H.inf x H.bot = H.bot :=
  cha_le_bot (H.inf_le_right _ _)

theorem cha_inf_top_left {H : CompleteHeytingAlg} (x : H.carrier) : H.inf H.top x = x :=
  H.le_antisymm (H.inf_le_right _ _) (H.le_inf (H.le_top _) (H.le_refl _))

theorem cha_inf_top_right {H : CompleteHeytingAlg} (x : H.carrier) : H.inf x H.top = x :=
  H.le_antisymm (H.inf_le_left _ _) (H.le_inf (H.le_refl _) (H.le_top _))

theorem cha_sup_bot_left {H : CompleteHeytingAlg} (x : H.carrier) : H.sup H.bot x = x :=
  H.le_antisymm (H.sup_le (H.bot_le _) (H.le_refl _)) (H.le_sup_right _ _)

theorem cha_sup_bot_right {H : CompleteHeytingAlg} (x : H.carrier) : H.sup x H.bot = x :=
  H.le_antisymm (H.sup_le (H.le_refl _) (H.bot_le _)) (H.le_sup_left _ _)

theorem cha_sup_top_left {H : CompleteHeytingAlg} (x : H.carrier) : H.sup H.top x = H.top :=
  H.le_antisymm (H.le_top _) (H.le_sup_left _ _)

theorem cha_sup_top_right {H : CompleteHeytingAlg} (x : H.carrier) : H.sup x H.top = H.top :=
  H.le_antisymm (H.le_top _) (H.le_sup_right _ _)

theorem cha_himp_bot_left {H : CompleteHeytingAlg} (x : H.carrier) : H.himp H.bot x = H.top :=
  H.le_antisymm (H.le_top _) ((H.himp_spec _ _ _).1 (by rw [cha_inf_bot_right]; exact H.bot_le _))

theorem cha_himp_top_left {H : CompleteHeytingAlg} (x : H.carrier) : H.himp H.top x = x := by
  apply H.le_antisymm
  · have h := (H.himp_spec (H.himp H.top x) H.top x).2 (H.le_refl _)
    rwa [cha_inf_top_right] at h
  · exact (H.himp_spec _ _ _).1 (by rw [cha_inf_top_right]; exact H.le_refl _)

theorem cha_le_himp {H : CompleteHeytingAlg} (x y : H.carrier) : H.le y (H.himp x y) :=
  (H.himp_spec _ _ _).1 (H.inf_le_left _ _)

theorem cha_inf_himp_bot {H : CompleteHeytingAlg} (x : H.carrier) :
    H.inf (H.himp x H.bot) x = H.bot :=
  cha_le_bot ((H.himp_spec _ _ _).2 (H.le_refl _))

theorem chahom_mono {H K : CompleteHeytingAlg} (g : CHAHom H K) {a b : H.carrier}
    (h : H.le a b) : K.le (g.toFun a) (g.toFun b) := by
  have := congrArg g.toFun (cha_inf_eq_left h)
  rw [g.map_inf] at this
  rw [← this]; exact K.inf_le_right _ _

def pushModel {H K : CompleteHeytingAlg} (g : CHAHom H K) {Sig : Signature}
    (M : HModel H Sig) : HModel K Sig where
  carrier := M.carrier
  funcInterp := M.funcInterp
  relInterp r a := g.toFun (M.relInterp r a)

theorem evalTerm_push {H K : CompleteHeytingAlg} (g : CHAHom H K) {Sig : Signature}
    (M : HModel H Sig) {n : Nat} (ρ : Fin n → M.carrier) (t : Term Sig n) :
    evalTerm (pushModel g M) ρ t = evalTerm M ρ t := by
  induction t with
  | var i => rfl
  | func f args ih =>
    simp only [evalTerm]
    exact congrArg (M.funcInterp f) (funext fun i => ih i)

theorem evalFormula_push {H K : CompleteHeytingAlg} (g : CHAHom H K) {Sig : Signature}
    (M : HModel H Sig) : ∀ {n : Nat} (φ : Formula Sig n) (ρ : Fin n → M.carrier),
    evalFormula (pushModel g M) ρ φ = g.toFun (evalFormula M ρ φ) := by
  intro n φ
  induction φ with
  | bot => intro ρ; exact g.map_bot.symm
  | top => intro ρ; exact g.map_top.symm
  | rel r args =>
    intro ρ
    simp only [evalFormula, evalTerm_push]
    rfl
  | and φ ψ ih1 ih2 => intro ρ; simp only [evalFormula, ih1, ih2, g.map_inf]
  | or φ ψ ih1 ih2 => intro ρ; simp only [evalFormula, ih1, ih2, g.map_sup]
  | imp φ ψ ih1 ih2 => intro ρ; simp only [evalFormula, ih1, ih2, g.map_himp]
  | all φ ih =>
    intro ρ
    simp only [evalFormula, g.map_sInf]
    congr 1
    funext v
    apply propext
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, (ih _).symm⟩
    · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, ih _⟩
  | ex φ ih =>
    intro ρ
    simp only [evalFormula, g.map_sSup]
    congr 1
    funext v
    apply propext
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, (ih _).symm⟩
    · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, ih _⟩

theorem satisfies_push {H K : CompleteHeytingAlg} (g : CHAHom H K) {Sig : Signature}
    (M : HModel H Sig) (φ : Sentence Sig) :
    satisfies (pushModel g M) φ ↔ g.toFun (evalFormula M Fin.elim0 φ) = K.top := by
  unfold satisfies
  exact Iff.of_eq (congrArg (fun z => z = K.top) (evalFormula_push g M φ Fin.elim0))

def pushFunctor {H K : CompleteHeytingAlg} (g : CHAHom H K) (Sig : Signature) :
    ModelFunctor H K Sig where
  obj M := pushModel g M
  map h :=
    { toFun := h.toFun
      map_func := h.map_func
      map_rel := fun r a => chahom_mono g (h.map_rel r a) }
  map_id _ := rfl
  map_comp _ _ := rfl

def mkLSM {H K : CompleteHeytingAlg} {Sig : Signature} (F : ModelFunctor K H Sig)
    (lf : Sentence Sig → Sentence Sig)
    (hs : ∀ (M : HModel K Sig) (φ : Sentence Sig), satisfies M (lf φ) ↔ satisfies (F.obj M) φ) :
    LogSysMorphism H K Sig where
  modF := F
  logF := lf
  logF_mono := fun {φ ψ} h M hM => (hs M ψ).2 (h _ ((hs M φ).1 hM))
  sat_compat := hs

noncomputable def iotaFun (H : CompleteHeytingAlg) (p : Prop) : H.carrier :=
  @ite _ p (Classical.propDecidable p) H.top H.bot

theorem iotaFun_true (H : CompleteHeytingAlg) {p : Prop} (hp : p) : iotaFun H p = H.top := by
  simp [iotaFun, hp]

theorem iotaFun_false (H : CompleteHeytingAlg) {p : Prop} (hp : ¬ p) : iotaFun H p = H.bot := by
  simp [iotaFun, hp]

theorem iota_inf (H : CompleteHeytingAlg) (p q : Prop) :
    iotaFun H (p ∧ q) = H.inf (iotaFun H p) (iotaFun H q) := by
  by_cases hp : p <;> by_cases hq : q <;>
    simp [iotaFun, hp, hq, cha_inf_top_left, cha_inf_bot_left, cha_inf_bot_right]

theorem iota_sup (H : CompleteHeytingAlg) (p q : Prop) :
    iotaFun H (p ∨ q) = H.sup (iotaFun H p) (iotaFun H q) := by
  by_cases hp : p <;> by_cases hq : q <;>
    simp [iotaFun, hp, hq, cha_sup_top_left, cha_sup_bot_left, cha_sup_top_right,
      cha_sup_bot_right]

theorem iota_himp (H : CompleteHeytingAlg) (p q : Prop) :
    iotaFun H (p → q) = H.himp (iotaFun H p) (iotaFun H q) := by
  by_cases hp : p
  · rw [iotaFun_true H hp, cha_himp_top_left]
    by_cases hq : q
    · rw [iotaFun_true H (fun _ => hq), iotaFun_true H hq]
    · rw [iotaFun_false H (fun h => hq (h hp)), iotaFun_false H hq]
  · rw [iotaFun_false H hp, cha_himp_bot_left, iotaFun_true H (fun h => (hp h).elim)]

noncomputable def iotaHom (H : CompleteHeytingAlg) : CHAHom twoCHA H where
  toFun := iotaFun H
  map_bot := iotaFun_false H (fun h => h)
  map_top := iotaFun_true H trivial
  map_inf p q := iota_inf H p q
  map_sup p q := iota_sup H p q
  map_himp p q := iota_himp H p q
  map_sInf S := by
    show iotaFun H (∀ p, S p → p) = H.sInf (fun y => ∃ x, S x ∧ iotaFun H x = y)
    by_cases h : ∀ p, S p → p
    · rw [iotaFun_true H h]
      apply H.le_antisymm (H.le_sInf _) (H.le_top _)
      rintro y ⟨x, hx, rfl⟩
      rw [iotaFun_true H (h x hx)]
      exact H.le_refl _
    · rw [iotaFun_false H h]
      push_neg at h
      obtain ⟨p, hp, hnp⟩ := h
      symm
      apply cha_le_bot
      have := H.sInf_le (S := fun y => ∃ x, S x ∧ iotaFun H x = y) ⟨p, hp, rfl⟩
      rwa [iotaFun_false H hnp] at this
  map_sSup S := by
    show iotaFun H (∃ p, S p ∧ p) = H.sSup (fun y => ∃ x, S x ∧ iotaFun H x = y)
    by_cases h : ∃ p, S p ∧ p
    · rw [iotaFun_true H h]
      obtain ⟨p, hp, hpp⟩ := h
      symm
      apply H.le_antisymm (H.le_top _)
      have := H.le_sSup (S := fun y => ∃ x, S x ∧ iotaFun H x = y) ⟨p, hp, rfl⟩
      rwa [iotaFun_true H hpp] at this
    · rw [iotaFun_false H h]
      symm
      apply cha_le_bot
      apply H.sSup_le
      rintro y ⟨x, hx, rfl⟩
      rw [iotaFun_false H (fun hx' => h ⟨x, hx, hx'⟩)]
      exact H.le_refl _

theorem iota_eq_top_iff (H : CompleteHeytingAlg) (hn : H.Nontrivial) (p : Prop) :
    iotaFun H p = H.top ↔ p = True := by
  by_cases hp : p
  · rw [iotaFun_true H hp]; simp [hp]
  · rw [iotaFun_false H hp]
    constructor
    · intro h; exact (hn h).elim
    · intro h; exact (hp (h ▸ trivial)).elim

noncomputable def lsmL (H : CompleteHeytingAlg) (hn : H.Nontrivial) (Sig : Signature) :
    LogSysMorphism H twoCHA Sig :=
  mkLSM (pushFunctor (iotaHom H) Sig) id (fun M φ => by
    show satisfies M φ ↔ satisfies (pushModel (iotaHom H) M) φ
    rw [satisfies_push]
    exact (iota_eq_top_iff H hn _).symm)

theorem meet_prime2 {H : CompleteHeytingAlg} (hp : H.BotCompletelyMeetPrime) {x y : H.carrier}
    (h : H.inf x y = H.bot) : x = H.bot ∨ y = H.bot := by
  have hS : H.sInf (fun z => z = x ∨ z = y) = H.bot := by
    rw [← h]
    apply H.le_antisymm
    · exact H.le_inf (H.sInf_le (Or.inl rfl)) (H.sInf_le (Or.inr rfl))
    · apply H.le_sInf
      rintro z (rfl | rfl)
      · exact H.inf_le_left _ _
      · exact H.inf_le_right _ _
  rcases hp _ hS with h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr h1.symm

theorem himp_bot_of_ne {H : CompleteHeytingAlg} (hp : H.BotCompletelyMeetPrime)
    {x : H.carrier} (hx : x ≠ H.bot) : H.himp x H.bot = H.bot := by
  rcases meet_prime2 hp (cha_inf_himp_bot x) with h | h
  · exact h
  · exact (hx h).elim

noncomputable def fHom (H : CompleteHeytingAlg) (hn : H.Nontrivial)
    (hp : H.BotCompletelyMeetPrime) : CHAHom H twoCHA where
  toFun x := x ≠ H.bot
  map_bot := by
    show (H.bot ≠ H.bot) = False
    simp
  map_top := by
    show (H.top ≠ H.bot) = True
    simp only [ne_eq, eq_iff_iff, iff_true]
    exact fun h => hn h.symm
  map_inf x y := by
    show (H.inf x y ≠ H.bot) = (x ≠ H.bot ∧ y ≠ H.bot)
    apply propext
    constructor
    · intro h
      refine ⟨fun hx => h ?_, fun hy => h ?_⟩
      · rw [hx, cha_inf_bot_left]
      · rw [hy, cha_inf_bot_right]
    · rintro ⟨hx, hy⟩ h
      rcases meet_prime2 hp h with h' | h'
      · exact hx h'
      · exact hy h'
  map_sup x y := by
    show (H.sup x y ≠ H.bot) = (x ≠ H.bot ∨ y ≠ H.bot)
    apply propext
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      apply h
      rw [hc.1, hc.2, cha_sup_bot_left]
    · rintro (hx | hy) h
      · exact hx (cha_le_bot (h ▸ H.le_sup_left x y))
      · exact hy (cha_le_bot (h ▸ H.le_sup_right x y))
  map_himp x y := by
    show (H.himp x y ≠ H.bot) = (x ≠ H.bot → y ≠ H.bot)
    apply propext
    constructor
    · intro h hx hy
      apply h
      rw [hy]
      exact himp_bot_of_ne hp hx
    · intro h hxy
      by_cases hx : x = H.bot
      · rw [hx, cha_himp_bot_left] at hxy
        exact hn hxy.symm
      · exact h hx (cha_le_bot (hxy ▸ cha_le_himp x y))
  map_sInf S := by
    show (H.sInf S ≠ H.bot) = (∀ p, (∃ x, S x ∧ (x ≠ H.bot) = p) → p)
    apply propext
    constructor
    · rintro h p ⟨x, hx, rfl⟩ hxb
      apply h
      apply cha_le_bot
      have := H.sInf_le hx
      rwa [hxb] at this
    · intro h hS
      exact h _ ⟨H.bot, hp S hS, rfl⟩ rfl
  map_sSup S := by
    show (H.sSup S ≠ H.bot) = (∃ p, (∃ x, S x ∧ (x ≠ H.bot) = p) ∧ p)
    apply propext
    constructor
    · intro h
      by_contra hc
      apply h
      apply cha_le_bot
      apply H.sSup_le
      intro x hx
      by_contra hxb
      have hxb' : x ≠ H.bot := fun e => hxb (e ▸ H.le_refl _)
      exact hc ⟨_, ⟨x, hx, rfl⟩, hxb'⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hxb⟩ h
      exact hxb (cha_le_bot (h ▸ H.le_sSup hx))

theorem dneg_top_iff {H : CompleteHeytingAlg} (hn : H.Nontrivial)
    (hp : H.BotCompletelyMeetPrime) (x : H.carrier) :
    H.himp (H.himp x H.bot) H.bot = H.top ↔ x ≠ H.bot := by
  by_cases hx : x = H.bot
  · rw [hx, cha_himp_bot_left, cha_himp_top_left]
    constructor
    · intro h; exact (hn h).elim
    · intro h; exact (h rfl).elim
  · rw [himp_bot_of_ne hp hx, cha_himp_bot_left]
    exact ⟨fun _ => hx, fun _ => rfl⟩

noncomputable def lsmR (H : CompleteHeytingAlg) (hn : H.Nontrivial)
    (hp : H.BotCompletelyMeetPrime) (Sig : Signature) : LogSysMorphism twoCHA H Sig :=
  mkLSM (pushFunctor (fHom H hn hp) Sig) Formula.dneg (fun M φ => by
    show H.himp (H.himp (evalFormula M Fin.elim0 φ) H.bot) H.bot = H.top ↔
      satisfies (pushModel (fHom H hn hp) M) φ
    rw [satisfies_push, dneg_top_iff hn hp]
    show _ ↔ (evalFormula M Fin.elim0 φ ≠ H.bot) = True
    simp)

theorem le_iota_f (H : CompleteHeytingAlg) (x : H.carrier) :
    H.le x (iotaFun H (x ≠ H.bot)) := by
  by_cases hx : x = H.bot
  · rw [hx]; exact H.bot_le _
  · rw [iotaFun_true H hx]; exact H.le_top _

noncomputable def adjLR (H : CompleteHeytingAlg) (hn : H.Nontrivial)
    (hp : H.BotCompletelyMeetPrime) (Sig : Signature) :
    LogSysAdjunction (lsmL H hn Sig) (lsmR H hn hp Sig) where
  etaMod M :=
    { toFun := fun x => x
      map_func := fun _ _ => rfl
      map_rel := fun r a => le_iota_f H (M.relInterp r a) }
  etaMod_nat _ := rfl
  epsMod N :=
    { toFun := fun x => x
      map_func := fun _ _ => rfl
      map_rel := fun r a => by
        show (iotaFun H (N.relInterp r a) ≠ H.bot) → N.relInterp r a
        intro h
        by_contra hc
        exact h (iotaFun_false H hc) }
  epsMod_nat _ := rfl
  triangle_left_mod _ := rfl
  triangle_right_mod _ := rfl
  etaLog φ M hM := by
    rw [(lsmR H hn hp Sig).sat_compat]
    show satisfies (pushModel (fHom H hn hp) M) φ
    rw [satisfies_push]
    show (evalFormula M Fin.elim0 φ ≠ H.bot) = True
    have hM' : evalFormula M Fin.elim0 φ = H.top := hM
    rw [hM']
    exact eq_true (fun h => hn h.symm)
  epsLog ψ M hM := by
    have hM' : ((evalFormula M Fin.elim0 ψ → False) → False) = True := hM
    show evalFormula M Fin.elim0 ψ = True
    exact eq_true (Classical.not_not.mp (of_eq_true hM'))

def gFun : Three → Three
  | .bot => .bot
  | _ => .top

open Classical in
theorem three_sInf_eq (S : threeCHA.carrier → Prop) :
    threeCHA.sInf S = (if S Three.bot then Three.bot else if S Three.mid then Three.mid else Three.top) := by
  show (if @Decidable.decide (S Three.bot) (Classical.propDecidable _) then _ else _) = _
  by_cases hb : S Three.bot <;> by_cases hm : S Three.mid <;> simp [hb, hm] <;> rfl

open Classical in
theorem three_sSup_eq (S : threeCHA.carrier → Prop) :
    threeCHA.sSup S = (if S Three.top then Three.top else if S Three.mid then Three.mid else Three.bot) := by
  show (if @Decidable.decide (S Three.top) (Classical.propDecidable _) then _ else _) = _
  by_cases hb : S Three.top <;> by_cases hm : S Three.mid <;> simp [hb, hm] <;> rfl

noncomputable def gHom : CHAHom threeCHA threeCHA where
  toFun := gFun
  map_bot := rfl
  map_top := rfl
  map_inf x y := by cases x <;> cases y <;> rfl
  map_sup x y := by cases x <;> cases y <;> rfl
  map_himp x y := by cases x <;> cases y <;> rfl
  map_sInf S := by
    rw [three_sInf_eq, three_sInf_eq]
    have e1 : (∃ x : threeCHA.carrier, S x ∧ gFun x = Three.bot) ↔ S Three.bot := by
      constructor
      · rintro ⟨x, hx, h⟩; cases x <;> first | exact hx | cases h
      · intro h; exact ⟨_, h, rfl⟩
    have e2 : ¬ (∃ x : threeCHA.carrier, S x ∧ gFun x = Three.mid) := by
      rintro ⟨x, hx, h⟩; cases x <;> cases h
    split_ifs <;> first | rfl | (exfalso; rename_i a b c; first | exact b (e1.2 a) | exact a (e1.1 c) | exact b (e1.2 (Or.inr a)) | exact b (e1.2 (Or.inl a)) | exact e2 c | exact e2 b | exact (e1.1 c).elim b a)
  map_sSup S := by
    rw [three_sSup_eq, three_sSup_eq]
    have e1 : (∃ x : threeCHA.carrier, S x ∧ gFun x = Three.top) ↔ S Three.mid ∨ S Three.top := by
      constructor
      · rintro ⟨x, hx, h⟩
        cases x
        · cases h
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (h | h)
        · exact ⟨_, h, rfl⟩
        · exact ⟨_, h, rfl⟩
    have e2 : ¬ (∃ x : threeCHA.carrier, S x ∧ gFun x = Three.mid) := by
      rintro ⟨x, hx, h⟩; cases x <;> cases h
    split_ifs <;> first | rfl | (exfalso; rename_i a b c; first | exact b (e1.2 a) | exact a (e1.1 c) | exact b (e1.2 (Or.inr a)) | exact b (e1.2 (Or.inl a)) | exact e2 c | exact e2 b | exact (e1.1 c).elim b a)

theorem part4b (Sig : Signature) (r : Sig.Rel) (hr : Sig.relArity r = 0) :
    ¬ ∃ R : LogSysMorphism twoCHA threeCHA Sig, R.modF = topModelFunctor Sig := by
  rintro ⟨R, hR⟩
  let args : Fin (Sig.relArity r) → Term Sig 0 :=
    fun i => (Nat.not_lt_zero i.val (hr ▸ i.isLt)).elim
  let φ : Sentence Sig := (Formula.rel r args).neg
  let M : HModel threeCHA Sig :=
    { carrier := Unit, funcInterp := fun _ _ => (), relInterp := fun _ _ => Three.mid }
  have h1 := R.sat_compat M φ
  have h2 := R.sat_compat (pushModel gHom M) φ
  rw [hR] at h1 h2
  have hM : satisfies M (R.logF φ) := by
    rw [h1]
    show ((Three.mid = Three.top) → False) = True
    exact eq_true (fun h => Three.noConfusion h)
  have hM2 : satisfies (pushModel gHom M) (R.logF φ) := by
    rw [satisfies_push]
    have : evalFormula M Fin.elim0 (R.logF φ) = threeCHA.top := hM
    rw [this]; rfl
  rw [h2] at hM2
  have hM3 : ((Three.top = Three.top) → False) = True := hM2
  exact of_eq_true hM3 rfl

theorem fourPart (f : CHAHom fourCHA twoCHA) :
    ¬ ∀ (x : fourCHA.carrier) (p : twoCHA.carrier),
      (f.toFun x → p) ↔ fourCHA.le x (canonEmbed fourCHA p) := by
  intro hf
  have key : ∀ x : fourCHA.carrier, x.1 = true ∨ x.2 = true → f.toFun x := by
    intro x hx
    by_contra hc
    have h := (hf x False).1 hc
    have hce : ∀ c : Bool, (canonEmbed fourCHA False).1 = c ∨ (canonEmbed fourCHA False).2 = c →
        c = false := by
      intro c hcc
      rcases hcc with h' | h'
      · cases c
        · rfl
        · have := @of_decide_eq_true _ (Classical.propDecidable _) h'
          obtain ⟨y, ⟨_, hy⟩, _⟩ := this
          exact (cast hy.symm trivial : False).elim
      · cases c
        · rfl
        · have := @of_decide_eq_true _ (Classical.propDecidable _) h'
          obtain ⟨y, ⟨_, hy⟩, _⟩ := this
          exact (cast hy.symm trivial : False).elim
    rcases hx with hx | hx
    · exact Bool.noConfusion (hce true (Or.inl (h.1 hx)))
    · exact Bool.noConfusion (hce true (Or.inr (h.2 hx)))
  have ha := key (true, false) (Or.inl rfl)
  have hb := key (false, true) (Or.inr rfl)
  have hm := f.map_inf (true, false) (false, true)
  have e : fourCHA.inf (true, false) (false, true) = fourCHA.bot := rfl
  rw [e, f.map_bot] at hm
  exact cast hm.symm ⟨ha, hb⟩

end OMA.S_mo_58682

open OMA.S_mo_58682 in
theorem OMA.solution : type_of% @OMA.S_mo_58682.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H Sig hn
    exact ⟨lsmL H hn Sig, rfl⟩
  · intro H Sig hn hp
    exact ⟨lsmL H hn Sig, lsmR H hn hp Sig, rfl, rfl, ⟨adjLR H hn hp Sig⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact Three.noConfusion h
    · intro h
      have := h Three.mid
      exact Three.noConfusion this
    · intro S hS
      rw [three_sInf_eq] at hS
      change S Three.bot
      by_contra hb
      by_cases hm : S Three.mid
      · simp [hb, hm] at hS
        exact Three.noConfusion hS
      · simp [hb, hm] at hS
        exact Three.noConfusion hS
    · intro Sig r hr atom
      refine ⟨?_, ?_⟩
      · intro M _
        show twoCHA.sup _ (twoCHA.himp _ twoCHA.bot) = twoCHA.top
        exact eq_true (Classical.em _)
      · intro h
        let M : HModel threeCHA Sig :=
          { carrier := Unit, funcInterp := fun _ _ => (), relInterp := fun _ _ => Three.mid }
        have := h M rfl
        exact Three.noConfusion this
  · exact ⟨fourPart, part4b⟩
