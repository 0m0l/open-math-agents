import OMAStatements.S_mo_348999
import Mathlib

open OMA.S_mo_348999

namespace MO348999Proof

universe u

private lemma exists_add_one_of_not_lim {α : Ordinal.{u}}
    (hlim : ¬ Order.IsSuccLimit α) (h0 : α ≠ 0) : ∃ γ : Ordinal.{u}, α = γ + 1 := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨γ, rfl⟩ | hl
  · exact absurd rfl h0
  · exact ⟨γ, Order.succ_eq_add_one γ⟩
  · exact absurd hl hlim

private lemma isEvenOrd_zero : IsEvenOrd.{u} 0 ↔ True := by
  simp [IsEvenOrd, Ordinal.limitRecOn_zero]

private lemma isEvenOrd_add_one (α : Ordinal.{u}) :
    IsEvenOrd (α + 1) ↔ ¬ IsEvenOrd α := by
  simp [IsEvenOrd, Ordinal.limitRecOn_add_one]

private lemma isEvenOrd_limit {α : Ordinal.{u}} (h : Order.IsSuccLimit α) :
    IsEvenOrd α ↔ True := by
  simp [IsEvenOrd, Ordinal.limitRecOn_limit α _ _ _ h]

private lemma isEvenOrd_of_isSuccLimit {α : Ordinal.{u}} (h : Order.IsSuccLimit α) :
    IsEvenOrd α :=
  (isEvenOrd_limit h).mpr trivial

/-- Strictly monotone map sending every ordinal to an odd ordinal. -/
private noncomputable def oddMap (o : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.limitRecOn o (motive := fun _ => Ordinal.{u})
    1
    (fun _ r => r + 2)
    (fun a _ _ => a + 1)

private lemma oddMap_zero : oddMap.{u} 0 = 1 :=
  Ordinal.limitRecOn_zero _ _ _

private lemma oddMap_add_one (α : Ordinal.{u}) : oddMap (α + 1) = oddMap α + 2 :=
  Ordinal.limitRecOn_add_one α _ _ _

private lemma oddMap_limit {α : Ordinal.{u}} (h : Order.IsSuccLimit α) :
    oddMap α = α + 1 :=
  Ordinal.limitRecOn_limit α _ _ _ h

private lemma not_isEvenOrd_oddMap (α : Ordinal.{u}) : ¬ IsEvenOrd (oddMap α) := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · rw [oddMap_zero, show (1 : Ordinal.{u}) = 0 + 1 by simp, isEvenOrd_add_one, isEvenOrd_zero]
    exact not_not.mpr trivial
  · intro β ih
    rw [oddMap_add_one, show oddMap β + 2 = (oddMap β + 1) + 1 by rw [add_assoc]; norm_num,
      isEvenOrd_add_one, isEvenOrd_add_one, not_not]
    exact ih
  · intro o ho _
    rw [oddMap_limit ho, isEvenOrd_add_one]
    exact not_not.mpr (isEvenOrd_of_isSuccLimit ho)

private lemma oddMap_pos (α : Ordinal.{u}) : 0 < oddMap α := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · rw [oddMap_zero]; exact zero_lt_one
  · intro β ih
    rw [oddMap_add_one]
    exact lt_of_lt_of_le ih (le_self_add)
  · intro o ho _
    rw [oddMap_limit ho]
    exact lt_of_le_of_lt zero_le (Order.lt_succ o)

private lemma oddMap_lt_of_lt_limit {α lam : Ordinal.{u}}
    (hlam : Order.IsSuccLimit lam) (hα : α < lam) : oddMap α < lam := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [oddMap_zero]
    simpa [Order.succ_eq_add_one] using hlam.succ_lt hα
  | add_one β ih =>
    have hβ : β < lam := lt_trans (Order.lt_succ β) hα
    have h1 : oddMap β < lam := ih hβ
    have h2 : oddMap β + 1 < lam := hlam.succ_lt h1
    have h3 : oddMap β + 2 < lam := by
      have := hlam.succ_lt h2
      simpa [add_assoc, show (1 : Ordinal.{u}) + 1 = 2 by norm_num] using this
    simpa [Order.succ_eq_add_one, oddMap_add_one] using h3
  | limit o ho _ =>
    rw [oddMap_limit ho]
    exact hlam.succ_lt hα

private lemma oddMap_strictMono : StrictMono oddMap.{u} := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn with
  | zero => exact absurd hαβ (not_lt_of_ge zero_le)
  | add_one γ ih =>
    rw [oddMap_add_one]
    have hαγ : α ≤ γ := Order.le_of_lt_succ (by simpa [Order.succ_eq_add_one] using hαβ)
    rcases eq_or_lt_of_le hαγ with rfl | hlt
    · exact lt_of_lt_of_le (Order.lt_succ (oddMap α)) (by
        rw [Order.succ_eq_add_one]
        exact add_le_add_right (by norm_num : (1 : Ordinal.{u}) ≤ 2) _)
    · exact lt_trans (ih hlt) (lt_of_lt_of_le (Order.lt_succ (oddMap γ)) (by
        rw [Order.succ_eq_add_one]
        exact add_le_add_right (by norm_num : (1 : Ordinal.{u}) ≤ 2) _))
  | limit o ho _ =>
    rw [oddMap_limit ho]
    exact lt_trans (oddMap_lt_of_lt_limit ho hαβ) (Order.lt_succ o)

/-- Part 1: κ-closed implies κ-limit-strategically closed. -/
private lemma limitStrat_of_closed {κ : Cardinal.{u}} {P : Type u} [Preorder P]
    (hclosed : IsKappaClosed P κ) : IsKappaLimitStrategicallyClosed P κ := by
  classical
  obtain ⟨⟨pDefault⟩, hlb⟩ := hclosed
  refine ⟨fun α f =>
    if h : α < κ.ord ∧
        ∀ β γ (hβ : β < γ) (hγ : γ < α), f γ hγ ≤ f β (lt_trans hβ hγ)
    then Classical.choose (hlb α h.1 f h.2)
    else pDefault, ?_⟩
  intro α hα _ f hanti _ β hβ
  have hcond : α < κ.ord ∧
      ∀ β γ (hβ : β < γ) (hγ : γ < α), f γ hγ ≤ f β (lt_trans hβ hγ) := ⟨hα, hanti⟩
  simp only [dif_pos hcond]
  exact Classical.choose_spec (hlb α hcond.1 f hcond.2) β hβ

/-- Part 2: κ-limit-strategically closed implies κ-strategically closed (alternating game). -/
private lemma strat_of_limitStrat {κ : Cardinal.{u}} {P : Type u} [Preorder P]
    (hlim : IsKappaLimitStrategicallyClosed P κ) : IsKappaStrategicallyClosed P κ := by
  classical
  obtain ⟨τ, hτ⟩ := hlim
  let pDefault : P := τ 0 (fun β hβ => absurd hβ (not_lt_of_ge zero_le))
  refine ⟨fun α f =>
    if h : Order.IsSuccLimit α then
      τ α f
    else if h0 : α ≠ 0 then
      f (Classical.choose (exists_add_one_of_not_lim h h0))
        (by
          have heq := Classical.choose_spec (exists_add_one_of_not_lim h h0)
          conv_rhs => rw [heq]
          exact Order.lt_succ _)
    else
      pDefault, ?_⟩
  intro α hα hα0 hαeven f hanti hconf β hβ
  by_cases hαlim : Order.IsSuccLimit α
  · simp only [dif_pos hαlim]
    apply hτ α hα hαlim f hanti
    intro γ hγ hγlim
    have hc := hconf γ hγ (ne_of_gt (hγlim.pos)) (isEvenOrd_of_isSuccLimit hγlim)
    simpa [dif_pos hγlim] using hc
  · simp only [dif_neg hαlim, dif_pos hα0]
    set γ := Classical.choose (exists_add_one_of_not_lim hαlim hα0)
    have hγeq : α = γ + 1 := Classical.choose_spec (exists_add_one_of_not_lim hαlim hα0)
    have hβγ : β ≤ γ := by
      have hlt : β < γ + 1 := hγeq ▸ hβ
      exact Order.le_of_lt_succ (by simpa [Order.succ_eq_add_one] using hlt)
    rcases eq_or_lt_of_le hβγ with rfl | hlt
    · exact le_rfl
    · exact hanti β γ hlt (by rw [hγeq, ← Order.succ_eq_add_one]; exact Order.lt_succ γ)

/-- Part 3: κ-strategically closed preserves κ-c.c. (ground-model decision form). -/
private lemma cc_preserved_decides {κ : Cardinal.{u}} {P : Type u} [Preorder P]
    {Q : Type u} [Preorder Q]
    (hκ : κ.IsRegular)
    (hstrat : IsKappaStrategicallyClosed P κ)
    (hcc : IsKappaCC Q κ)
    (p₀ : P)
    (decides : P → (α : Ordinal.{u}) → α < κ.ord → Q → Prop)
    (hdown : ∀ p' p α hα q, p' ≤ p → decides p α hα q → decides p' α hα q)
    (hdense : ∀ α (hα : α < κ.ord) p, p ≤ p₀ → ∃ p' ≤ p, ∃ q : Q, decides p' α hα q)
    (hincomp : ∀ α (hα : α < κ.ord) β (hβ : β < κ.ord), α ≠ β →
      ∀ p ≤ p₀, ∀ q₁ q₂ : Q, decides p α hα q₁ → decides p β hβ q₂ → Incompatible Q q₁ q₂) :
    False := by
  classical
  have hκlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_le
  obtain ⟨σ, hσ⟩ := hstrat
  -- Define a descending play `play β : P` of length `κ.ord` conforming to `σ`,
  -- such that at `β = oddMap α`, `play β` decides `α`.
  let playAux : (β : Ordinal.{u}) → ((γ : Ordinal.{u}) → γ < β → P) → P :=
    fun β prev =>
      if h0 : β = 0 then
        p₀
      else if heven : IsEvenOrd β then
        σ β prev
      else if hβlim : Order.IsSuccLimit β then
        σ β prev
      else
        let γ := Classical.choose (exists_add_one_of_not_lim hβlim h0)
        have hγlt : γ < β := by
          have := Classical.choose_spec (exists_add_one_of_not_lim hβlim h0)
          conv_rhs => rw [this]
          exact Order.lt_succ γ
        let pprev := prev γ hγlt
        if hmatch : ∃ α : Ordinal.{u}, α < κ.ord ∧ oddMap α = β ∧ pprev ≤ p₀ then
          let α := Classical.choose hmatch
          have hαspec := Classical.choose_spec hmatch
          Classical.choose (hdense α hαspec.1 pprev hαspec.2.2)
        else
          pprev
  let play : Ordinal.{u} → P := WellFounded.fix Ordinal.lt_wf playAux
  have hplay_eq : ∀ β, play β = playAux β (fun γ _ => play γ) :=
    fun β => WellFounded.fix_eq Ordinal.lt_wf playAux β
  have hplay0 : play 0 = p₀ := by
    rw [hplay_eq]; simp [playAux]
  -- Simultaneously prove `play` is descending on `κ.ord` and conforms to `σ`.
  have hplay_conf : ∀ (α : Ordinal.{u}) (_ : α < κ.ord),
      Conforms σ (fun β _ => play β : (β : Ordinal.{u}) → β < α → P) := by
    intro α _ γ _ hγ0 hγeven
    dsimp only
    rw [hplay_eq]
    simp [playAux, hγ0, hγeven]
  have hplay_anti : ∀ β : Ordinal.{u}, β < κ.ord →
      ∀ γ : Ordinal.{u}, γ < β → play β ≤ play γ := by
    intro β
    induction β using Ordinal.lt_wf.induction with
    | h β ih =>
      intro hβ γ hγβ
      by_cases h0 : β = 0
      · subst h0; exact absurd hγβ (not_lt_of_ge zero_le)
      · by_cases heven : IsEvenOrd β
        · rw [hplay_eq]
          simp only [playAux, dif_neg h0, dif_pos heven]
          exact hσ β hβ h0 heven (fun δ _ => play δ)
            (fun δ₁ δ₂ h12 h2 => ih δ₂ h2 (lt_trans h2 hβ) δ₁ h12)
            (hplay_conf β hβ) γ hγβ
        · have hnotlim : ¬ Order.IsSuccLimit β := fun hl => heven (isEvenOrd_of_isSuccLimit hl)
          set δ := Classical.choose (exists_add_one_of_not_lim hnotlim h0)
          have hδeq : β = δ + 1 :=
            Classical.choose_spec (exists_add_one_of_not_lim hnotlim h0)
          have hδlt : δ < β := by rw [hδeq, ← Order.succ_eq_add_one]; exact Order.lt_succ δ
          have hstep : play β ≤ play δ := by
            rw [hplay_eq]
            simp only [playAux, dif_neg h0, dif_neg heven, dif_neg hnotlim]
            split_ifs with hmatch
            · exact (Classical.choose_spec
                (hdense _ (Classical.choose_spec hmatch).1 (play δ)
                  (Classical.choose_spec hmatch).2.2)).1
            · exact le_rfl
          have hγδ : γ ≤ δ := by
            have hlt : γ < δ + 1 := hδeq ▸ hγβ
            exact Order.le_of_lt_succ (by simpa [Order.succ_eq_add_one] using hlt)
          rcases eq_or_lt_of_le hγδ with rfl | hlt
          · exact hstep
          · exact le_trans hstep (ih δ hδlt (lt_trans hδlt hβ) γ hlt)
  have hplay_le_p0 : ∀ β : Ordinal.{u}, β < κ.ord → play β ≤ p₀ := by
    intro β hβ
    by_cases h0 : β = 0
    · subst h0; rw [hplay0]
    · rw [← hplay0]
      exact hplay_anti β hβ 0 (pos_iff_ne_zero.mpr h0)
  have hdec : ∀ (α : Ordinal.{u}) (hα : α < κ.ord),
      ∃ q : Q, decides (play (oddMap α)) α hα q := by
    intro α hα
    set β := oddMap α
    have hβlt : β < κ.ord := oddMap_lt_of_lt_limit hκlim hα
    have hβ0 : β ≠ 0 := ne_of_gt (oddMap_pos α)
    have hβodd : ¬ IsEvenOrd β := not_isEvenOrd_oddMap α
    have hβnotlim : ¬ Order.IsSuccLimit β := fun hl => hβodd (isEvenOrd_of_isSuccLimit hl)
    set δ := Classical.choose (exists_add_one_of_not_lim hβnotlim hβ0)
    have hδeq : β = δ + 1 :=
      Classical.choose_spec (exists_add_one_of_not_lim hβnotlim hβ0)
    have hδlt : δ < β := by rw [hδeq, ← Order.succ_eq_add_one]; exact Order.lt_succ δ
    have hmatch : ∃ α' : Ordinal.{u}, α' < κ.ord ∧ oddMap α' = β ∧ play δ ≤ p₀ :=
      ⟨α, hα, rfl, hplay_le_p0 δ (lt_trans hδlt hβlt)⟩
    have hplay_step : play β =
        if h : ∃ α' : Ordinal.{u}, α' < κ.ord ∧ oddMap α' = β ∧ play δ ≤ p₀ then
          Classical.choose (hdense (Classical.choose h) (Classical.choose_spec h).1
            (play δ) (Classical.choose_spec h).2.2)
        else
          play δ := by
      rw [hplay_eq]
      simp only [playAux, dif_neg hβ0, dif_neg hβodd, dif_neg hβnotlim]
      rfl
    have hplayβ : play β = Classical.choose
        (hdense (Classical.choose hmatch) (Classical.choose_spec hmatch).1
          (play δ) (Classical.choose_spec hmatch).2.2) := by
      rw [hplay_step, dif_pos hmatch]
    have heqα : Classical.choose hmatch = α :=
      oddMap_strictMono.injective (Classical.choose_spec hmatch).2.1
    obtain ⟨_, q, hq⟩ := Classical.choose_spec
      (hdense (Classical.choose hmatch) (Classical.choose_spec hmatch).1
        (play δ) (Classical.choose_spec hmatch).2.2)
    have hcast : ∀ (α' : Ordinal.{u}) (hα' : α' < κ.ord), α' = α →
        decides (play β) α' hα' q → decides (play β) α hα q := by
      intro α' hα' heq h
      subst heq
      exact h
    exact ⟨q, hcast _ _ heqα (by rw [hplayβ]; exact hq)⟩
  -- Extract a κ-sized antichain in Q using a well-ordering of κ.out of type κ.ord.
  let qAt : (α : Ordinal.{u}) → α < κ.ord → Q := fun α hα => Classical.choose (hdec α hα)
  have hqAt_spec : ∀ α (hα : α < κ.ord), decides (play (oddMap α)) α hα (qAt α hα) :=
    fun α hα => Classical.choose_spec (hdec α hα)
  have hqAt_incomp : ∀ α (hα : α < κ.ord) β (hβ : β < κ.ord),
      α ≠ β → Incompatible Q (qAt α hα) (qAt β hβ) := by
    intro α hα β hβ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : play (oddMap β) ≤ play (oddMap α) :=
        hplay_anti (oddMap β) (oddMap_lt_of_lt_limit hκlim hβ) (oddMap α) (oddMap_strictMono hlt)
      exact hincomp α hα β hβ hne (play (oddMap β))
        (hplay_le_p0 (oddMap β) (oddMap_lt_of_lt_limit hκlim hβ))
        (qAt α hα) (qAt β hβ)
        (hdown _ _ α hα _ hle (hqAt_spec α hα))
        (hqAt_spec β hβ)
    · have hle : play (oddMap α) ≤ play (oddMap β) :=
        hplay_anti (oddMap α) (oddMap_lt_of_lt_limit hκlim hα) (oddMap β) (oddMap_strictMono hgt)
      exact hincomp α hα β hβ hne (play (oddMap α))
        (hplay_le_p0 (oddMap α) (oddMap_lt_of_lt_limit hκlim hα))
        (qAt α hα) (qAt β hβ)
        (hqAt_spec α hα)
        (hdown _ _ β hβ _ hle (hqAt_spec β hβ))
  have hqAt_inj : ∀ α (hα : α < κ.ord) β (hβ : β < κ.ord),
      qAt α hα = qAt β hβ → α = β := by
    intro α hα β hβ heq
    by_contra hne
    exact hqAt_incomp α hα β hβ hne ⟨qAt α hα, le_rfl, heq ▸ le_rfl⟩
  obtain ⟨r, hr, htype0⟩ := Cardinal.exists_ord_eq κ.out
  let _ : IsWellOrder κ.out r := hr
  have htype : Ordinal.type r = κ.ord := by
    simpa [Cardinal.mk_out κ] using htype0.symm
  let g : κ.out → Q := fun x =>
    qAt (Ordinal.typein r x) (htype ▸ Ordinal.typein_lt_type r x)
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hord := hqAt_inj _ _ _ _ hxy
    exact Ordinal.typein_injective r hord
  let A : Set Q := Set.range g
  have hA_ac : IsAntichain Q A := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    have hord_ne : Ordinal.typein r x ≠ Ordinal.typein r y := by
      intro heq
      apply hne
      congr 1
      exact Ordinal.typein_injective r heq
    exact hqAt_incomp _ _ _ _ hord_ne
  have hmk : κ ≤ Cardinal.mk A := by
    calc κ = Cardinal.mk κ.out := (Cardinal.mk_out κ).symm
      _ ≤ Cardinal.mk A := Cardinal.mk_le_of_injective (f := fun x => ⟨g x, x, rfl⟩)
          (fun x y h => hg_inj (congrArg Subtype.val h))
  exact not_lt_of_ge hmk (hcc A hA_ac)

/-- Part 4: Boolean-valued forcing corollary deduced from Part 3. -/
private lemma cc_preserved_bool {κ : Cardinal.{u}} {P : Type u} [Preorder P]
    {Q : Type u} [Preorder Q]
    (hκ : κ.IsRegular)
    (hstrat : IsKappaStrategicallyClosed P κ)
    (hcc : IsKappaCC Q κ)
    (B : Type u) [CompleteBooleanAlgebra B]
    (e : P → B)
    (hne : ∀ p, e p ≠ ⊥)
    (hemb : ∀ p₁ p₂, e p₁ ≤ e p₂ ↔ p₁ ≤ p₂)
    (hdenseB : ∀ b : B, b ≠ ⊥ → ∃ p : P, e p ≤ b)
    (p₀ : P)
    (v : (α : Ordinal.{u}) → α < κ.ord → Q → B)
    (htotal : ∀ α (hα : α < κ.ord), e p₀ ≤ ⨆ q : Q, v α hα q)
    (_hfunc : ∀ α (hα : α < κ.ord) q₁ q₂, q₁ ≠ q₂ → v α hα q₁ ⊓ v α hα q₂ = ⊥)
    (hincompB : ∀ α (hα : α < κ.ord) β (hβ : β < κ.ord), α ≠ β →
      ∀ q₁ q₂, ¬ Incompatible Q q₁ q₂ → e p₀ ⊓ v α hα q₁ ⊓ v β hβ q₂ = ⊥) :
    False := by
  refine cc_preserved_decides hκ hstrat hcc p₀
    (fun p α hα q => e p ≤ v α hα q)
    (fun p' p α hα q hpp' hp => le_trans ((hemb p' p).mpr hpp') hp)
    ?_
    ?_
  · intro α hα p hp
    have hle : e p ≤ ⨆ q : Q, v α hα q := le_trans ((hemb p p₀).mpr hp) (htotal α hα)
    have hsup : ⨆ q : Q, (e p ⊓ v α hα q) = e p := by
      rw [← inf_iSup_eq, inf_eq_left.mpr hle]
    have hex : ∃ q : Q, e p ⊓ v α hα q ≠ ⊥ := by
      by_contra h
      push Not at h
      apply hne p
      rw [← hsup]
      simp [h]
    obtain ⟨q, hq⟩ := hex
    obtain ⟨p', hp'⟩ := hdenseB (e p ⊓ v α hα q) hq
    exact ⟨p', (hemb p' p).mp (le_trans hp' inf_le_left), q, le_trans hp' inf_le_right⟩
  · intro α hα β hβ hαβ p hp q₁ q₂ h1 h2 hcompat
    have hle : e p ≤ e p₀ ⊓ v α hα q₁ ⊓ v β hβ q₂ :=
      le_inf (le_inf ((hemb p p₀).mpr hp) h1) h2
    rw [hincompB α hα β hβ hαβ q₁ q₂ (not_not.mpr hcompat), le_bot_iff] at hle
    exact hne p hle

end MO348999Proof

theorem OMA.solution : type_of% @OMA.S_mo_348999.main := by
  intro κ P _ Q _ hκ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact MO348999Proof.limitStrat_of_closed
  · exact MO348999Proof.strat_of_limitStrat
  · exact MO348999Proof.cc_preserved_decides hκ
  · exact MO348999Proof.cc_preserved_bool hκ
