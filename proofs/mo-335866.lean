import OMAStatements.S_mo_335866

/-!
# Proof of MathOverflow 335866

We solve `X ≃ (ℕ → ScottHom X X)` via Scott's `D_∞` inverse-limit construction
starting from `D 0 = Bool` (with `false ≤ true`), then deduce both
`X ≃o ScottHom X X` and `X ≃o (ℕ → X)` in the category of pointed dcpos and
Scott-continuous maps.
-/

namespace OMA.P_mo_335866

open OMA.S_mo_335866

/-! ### Part 1: Scott continuity & dcpo closure properties -/

lemma scottContinuous_monotone {α β : Type*} [PartialOrder α] [PartialOrder β]
    {f : α → β} (hf : ScottContinuous f) : Monotone f := by
  intro x y hxy
  let d : Set α := {x, y}
  have hd : d.Nonempty := ⟨x, by simp [d]⟩
  have hdir : DirectedOn (· ≤ ·) d := by
    intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]; exact ⟨x, by simp [d], le_rfl, le_rfl⟩
    · rw [ha, hb]; exact ⟨y, by simp [d], hxy, le_rfl⟩
    · rw [ha, hb]; exact ⟨y, by simp [d], le_rfl, hxy⟩
    · rw [ha, hb]; exact ⟨y, by simp [d], le_rfl, le_rfl⟩
  have hlub : IsLUB d y := by
    refine ⟨?_, fun b hb => hb (by simp [d])⟩
    rintro a (rfl | rfl)
    · exact hxy
    · exact le_rfl
  exact (hf hd hdir hlub).1 (Set.mem_image_of_mem f (by simp [d]))

lemma scottContinuous_id {α : Type*} [PartialOrder α] : ScottContinuous (id : α → α) := by
  intro d _ _ a hlub
  simpa using hlub

lemma scottContinuous_const {α β : Type*} [PartialOrder α] [PartialOrder β] (b : β) :
    ScottContinuous (fun _ : α => b) := by
  intro d hd _ a _
  have him : (fun _ : α => b) '' d = {b} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; obtain ⟨x, hx⟩ := hd; exact ⟨x, hx, rfl⟩
  rw [him]
  exact isLUB_singleton

lemma scottContinuous_comp {α β γ : Type*} [PartialOrder α] [PartialOrder β] [PartialOrder γ]
    {g : β → γ} {f : α → β} (hg : ScottContinuous g) (hf : ScottContinuous f) :
    ScottContinuous (g ∘ f) := by
  intro d hd hdir a hlub
  have hfd : (f '' d).Nonempty := hd.image f
  have hfdir : DirectedOn (· ≤ ·) (f '' d) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    obtain ⟨x₃, hx₃, h₁, h₂⟩ := hdir x₁ hx₁ x₂ hx₂
    exact ⟨f x₃, ⟨x₃, hx₃, rfl⟩, scottContinuous_monotone hf h₁, scottContinuous_monotone hf h₂⟩
  have hflub : IsLUB (f '' d) (f a) := hf hd hdir hlub
  rw [Set.image_comp]
  exact hg hfd hfdir hflub

lemma scottContinuous_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) : ScottContinuous e := by
  intro d _ _ a hlub
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact e.monotone (hlub.1 hx)
  · intro b hb
    have h1 : a ≤ e.symm b := by
      refine hlub.2 (fun x hx => ?_)
      exact e.le_symm_apply.mpr (hb ⟨x, hx, rfl⟩)
    exact e.le_symm_apply.mp h1

lemma bool_dcpo : DirectedComplete Bool := by
  intro s hs _
  by_cases ht : true ∈ s
  · refine ⟨true, ⟨fun b _ => Bool.le_true b, fun b hb => hb ht⟩⟩
  · refine ⟨false, ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
    · cases b
      · exact le_rfl
      · exact (ht hb).elim
    · obtain ⟨x, hx⟩ := hs
      exact le_trans (Bool.false_le x) (hb hx)

lemma pi_dcpo {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)]
    (hα : ∀ i, DirectedComplete (α i)) : DirectedComplete (∀ i, α i) := by
  intro s hs hdir
  have hcoord : ∀ i, ∃ a : α i, IsLUB ((fun f : ∀ j, α j => f i) '' s) a := by
    intro i
    refine hα i _ (hs.image _) ?_
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
    obtain ⟨f₃, hf₃, h₁, h₂⟩ := hdir f₁ hf₁ f₂ hf₂
    exact ⟨f₃ i, ⟨f₃, hf₃, rfl⟩, h₁ i, h₂ i⟩
  choose g hg using hcoord
  refine ⟨g, ⟨?_, ?_⟩⟩
  · intro f hf i
    exact (hg i).1 ⟨f, hf, rfl⟩
  · intro u hu i
    refine (hg i).2 ?_
    rintro _ ⟨f, hf, rfl⟩
    exact hu hf i

lemma isLUB_pi_of_directed {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)]
    (hα : ∀ i, DirectedComplete (α i)) {s : Set (∀ i, α i)}
    (hs : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) {a : ∀ i, α i}
    (ha : IsLUB s a) (i : ι) :
    IsLUB ((fun f : ∀ j, α j => f i) '' s) (a i) := by
  classical
  have hcoord : ∃ b : α i, IsLUB ((fun f : ∀ j, α j => f i) '' s) b := by
    refine hα i _ (hs.image _) ?_
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
    obtain ⟨f₃, hf₃, h₁, h₂⟩ := hdir f₁ hf₁ f₂ hf₂
    exact ⟨f₃ i, ⟨f₃, hf₃, rfl⟩, h₁ i, h₂ i⟩
  obtain ⟨c, hc⟩ := pi_dcpo hα s hs hdir
  have hca : c = a := hc.unique ha
  subst hca
  obtain ⟨b, hb⟩ := hcoord
  have hbc : b = c i := by
    refine le_antisymm ?_ ?_
    · refine hb.2 ?_
      rintro _ ⟨f, hf, rfl⟩
      exact hc.1 hf i
    · have hle : c ≤ Function.update c i b := by
        refine hc.2 (fun f hf j => ?_)
        by_cases hj : j = i
        · subst hj; simpa using hb.1 ⟨f, hf, rfl⟩
        · simp [hj, hc.1 hf j]
      simpa using hle i
  rwa [← hbc]

lemma scottHom_dcpo_aux {α β : Type*} [PartialOrder α] [PartialOrder β]
    (hβ : DirectedComplete β) {s : Set (ScottHom α β)}
    (hs : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    ∃ g : ScottHom α β, IsLUB s g ∧ ∀ x : α, IsLUB ((fun f : ScottHom α β => f.1 x) '' s) (g.1 x) := by
  have hcoord : ∀ x : α, ∃ y : β, IsLUB ((fun f : ScottHom α β => f.1 x) '' s) y := by
    intro x
    refine hβ _ (hs.image _) ?_
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
    obtain ⟨f₃, hf₃, h₁, h₂⟩ := hdir f₁ hf₁ f₂ hf₂
    exact ⟨f₃.1 x, ⟨f₃, hf₃, rfl⟩, h₁ x, h₂ x⟩
  choose g hg using hcoord
  have hg_sc : ScottContinuous g := by
    intro d hd hd_dir a hlub
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine (hg x).2 ?_
      rintro _ ⟨f, hf, rfl⟩
      exact le_trans (scottContinuous_monotone f.2 (hlub.1 hx)) ((hg a).1 ⟨f, hf, rfl⟩)
    · intro b hb
      refine (hg a).2 ?_
      rintro _ ⟨f, hf, rfl⟩
      have hflub : IsLUB (f.1 '' d) (f.1 a) := f.2 hd hd_dir hlub
      refine hflub.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact le_trans ((hg x).1 ⟨f, hf, rfl⟩) (hb ⟨x, hx, rfl⟩)
  refine ⟨⟨g, hg_sc⟩, ⟨?_, ?_⟩, hg⟩
  · intro f hf x
    exact (hg x).1 ⟨f, hf, rfl⟩
  · intro u hu x
    refine (hg x).2 ?_
    rintro _ ⟨f, hf, rfl⟩
    exact hu hf x

lemma scottHom_dcpo {α β : Type*} [PartialOrder α] [PartialOrder β]
    (hβ : DirectedComplete β) : DirectedComplete (ScottHom α β) :=
  fun _ hs hdir => let ⟨g, hglub, _⟩ := scottHom_dcpo_aux hβ hs hdir; ⟨g, hglub⟩

lemma isLUB_scottHom_eval {α β : Type*} [PartialOrder α] [PartialOrder β]
    (hβ : DirectedComplete β) {s : Set (ScottHom α β)}
    (hs : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) {f : ScottHom α β}
    (hf : IsLUB s f) (x : α) :
    IsLUB ((fun g : ScottHom α β => g.1 x) '' s) (f.1 x) := by
  obtain ⟨g0, hg0lub, hg0coord⟩ := scottHom_dcpo_aux (α := α) hβ hs hdir
  have hgf : g0 = f := hg0lub.unique hf
  subst hgf
  exact hg0coord x

lemma scottContinuous_pi_mk {ι : Type*} {α : Type*} {β : ι → Type*}
    [PartialOrder α] [∀ i, PartialOrder (β i)]
    {F : ∀ i, α → β i} (hF : ∀ i, ScottContinuous (F i)) :
    ScottContinuous (fun x : α => fun i : ι => F i x) := by
  intro d hd hdir a hlub
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ i
    exact scottContinuous_monotone (hF i) (hlub.1 hx)
  · intro u hu i
    refine (hF i hd hdir hlub).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hu ⟨x, hx, rfl⟩ i

lemma scottContinuous_pi_eval {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)]
    (hα : ∀ i, DirectedComplete (α i)) (i : ι) :
    ScottContinuous (fun f : ∀ j, α j => f i) := by
  intro d hd hdir a hlub
  exact isLUB_pi_of_directed hα hd hdir hlub i

lemma scottContinuous_scottHom_eval {α β : Type*} [PartialOrder α] [PartialOrder β]
    (hβ : DirectedComplete β) (x : α) :
    ScottContinuous (fun f : ScottHom α β => f.1 x) := by
  intro d hd hdir a hlub
  exact isLUB_scottHom_eval hβ hd hdir hlub x

lemma scottContinuous_scottHom_comp_left {α β γ : Type*} [PartialOrder α] [PartialOrder β]
    [PartialOrder γ] (hβ : DirectedComplete β) (g : ScottHom β γ) :
    ScottContinuous (fun f : ScottHom α β => (⟨g.1 ∘ f.1, scottContinuous_comp g.2 f.2⟩ : ScottHom α γ)) := by
  intro d hd hdir a hlub
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ x
    exact scottContinuous_monotone g.2 (hlub.1 hf x)
  · intro u hu x
    have hflub := isLUB_scottHom_eval hβ hd hdir hlub x
    have hgdir : DirectedOn (· ≤ ·) ((fun f : ScottHom α β => f.1 x) '' d) := by
      rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
      obtain ⟨f₃, hf₃, h₁, h₂⟩ := hdir f₁ hf₁ f₂ hf₂
      exact ⟨f₃.1 x, ⟨f₃, hf₃, rfl⟩, h₁ x, h₂ x⟩
    refine (g.2 (hd.image _) hgdir hflub).2 ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact hu ⟨f, hf, rfl⟩ x

lemma scottContinuous_scottHom_comp_right {α β γ : Type*} [PartialOrder α] [PartialOrder β]
    [PartialOrder γ] (hγ : DirectedComplete γ) (h : ScottHom α β) :
    ScottContinuous (fun f : ScottHom β γ => (⟨f.1 ∘ h.1, scottContinuous_comp f.2 h.2⟩ : ScottHom α γ)) := by
  intro d hd hdir a hlub
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ x
    exact hlub.1 hf (h.1 x)
  · intro u hu x
    refine (isLUB_scottHom_eval hγ hd hdir hlub (h.1 x)).2 ?_
    rintro _ ⟨f, hf, rfl⟩
    exact hu ⟨f, hf, rfl⟩ x

lemma scottContinuous_scottHom_conj {α β : Type*} [PartialOrder α] [PartialOrder β]
    (hα : DirectedComplete α) (g : ScottHom α β) (h : ScottHom β α) :
    ScottContinuous (fun f : ScottHom α α =>
      (⟨g.1 ∘ f.1 ∘ h.1, scottContinuous_comp g.2 (scottContinuous_comp f.2 h.2)⟩ : ScottHom β β)) := by
  have h1 := scottContinuous_scottHom_comp_right hα h
  have h2 := scottContinuous_scottHom_comp_left (α := β) hα g
  exact scottContinuous_comp h2 h1

/-! ### Part 2: Bundled tower `DLevel n` and embedding-projection pairs `(e n, p n)` -/

structure DomLevel : Type 1 where
  α : Type
  po : PartialOrder α
  bot : OrderBot α
  dcpo : DirectedComplete α

noncomputable def DLevel : ℕ → DomLevel
  | 0 =>
    { α := Bool
      po := inferInstance
      bot := inferInstance
      dcpo := bool_dcpo }
  | n + 1 =>
    let L := DLevel n
    letI : PartialOrder L.α := L.po
    letI : OrderBot L.α := L.bot
    { α := ℕ → ScottHom L.α L.α
      po := Pi.partialOrder
      bot :=
        { bot := fun _ => ⟨fun _ => ⊥, scottContinuous_const ⊥⟩
          bot_le := fun _ _ _ => bot_le }
      dcpo := pi_dcpo (fun _ => scottHom_dcpo L.dcpo) }

abbrev D (n : ℕ) : Type := (DLevel n).α

noncomputable instance instPartialOrderD (n : ℕ) : PartialOrder (D n) := (DLevel n).po
noncomputable instance instOrderBotD (n : ℕ) : OrderBot (D n) := (DLevel n).bot
lemma D_dcpo (n : ℕ) : DirectedComplete (D n) := (DLevel n).dcpo

structure EP (α β : Type*) [PartialOrder α] [PartialOrder β] where
  e : α → β
  p : β → α
  he : ScottContinuous e
  hp : ScottContinuous p
  pe : ∀ x, p (e x) = x
  ep : ∀ y, e (p y) ≤ y

noncomputable def ep0 : EP (D 0) (D 1) where
  e x := fun k => if k = 0 then ⟨fun _ => x, scottContinuous_const x⟩
    else ⟨fun _ => false, scottContinuous_const false⟩
  p F := (F 0).1 false
  he := by
    intro d hd hdir a hlub
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ k y
      by_cases hk : k = 0
      · simp [hk, hlub.1 hx]
      · simp [hk]; exact le_rfl
    · intro u hu k y
      by_cases hk : k = 0
      · subst hk
        refine hlub.2 (fun x hx => ?_)
        simpa using hu ⟨x, hx, rfl⟩ 0 y
      · simp [hk]; exact Bool.false_le _
  hp := by
    intro d hd hdir F hlub
    have h1 := isLUB_pi_of_directed (fun _ => scottHom_dcpo (D_dcpo 0)) hd hdir hlub 0
    have h2 := isLUB_scottHom_eval (D_dcpo 0) (hd.image _)
      (by
        rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
        obtain ⟨f₃, hf₃, ha, hb⟩ := hdir f₁ hf₁ f₂ hf₂
        exact ⟨f₃ 0, ⟨f₃, hf₃, rfl⟩, ha 0, hb 0⟩) h1 false
    refine ⟨?_, ?_⟩
    · rintro _ ⟨G, hG, rfl⟩
      exact h2.1 ⟨G 0, ⟨G, hG, rfl⟩, rfl⟩
    · intro u hu
      refine h2.2 ?_
      rintro _ ⟨_, ⟨G, hG, rfl⟩, rfl⟩
      exact hu ⟨G, hG, rfl⟩
  pe x := rfl
  ep F k y := by
    by_cases hk : k = 0
    · subst hk
      simpa using scottContinuous_monotone (F 0).2 (Bool.false_le y)
    · simp [hk]; exact Bool.false_le _

noncomputable def epStep {α β : Type*} [PartialOrder α] [PartialOrder β]
    (hα : DirectedComplete α) (hβ : DirectedComplete β) (ep : EP α β) :
    EP (ℕ → ScottHom α α) (ℕ → ScottHom β β) where
  e F k := ⟨ep.e ∘ (F k).1 ∘ ep.p, scottContinuous_comp ep.he (scottContinuous_comp (F k).2 ep.hp)⟩
  p G k := ⟨ep.p ∘ (G k).1 ∘ ep.e, scottContinuous_comp ep.hp (scottContinuous_comp (G k).2 ep.he)⟩
  he := by
    refine scottContinuous_pi_mk (β := fun _ : ℕ => ScottHom β β) (fun k => ?_)
    have hconj := scottContinuous_scottHom_conj hα ⟨ep.e, ep.he⟩ ⟨ep.p, ep.hp⟩
    have hev := scottContinuous_pi_eval (α := fun _ : ℕ => ScottHom α α) (fun _ => scottHom_dcpo hα) k
    exact scottContinuous_comp hconj hev
  hp := by
    refine scottContinuous_pi_mk (β := fun _ : ℕ => ScottHom α α) (fun k => ?_)
    have hconj := scottContinuous_scottHom_conj hβ ⟨ep.p, ep.hp⟩ ⟨ep.e, ep.he⟩
    have hev := scottContinuous_pi_eval (α := fun _ : ℕ => ScottHom β β) (fun _ => scottHom_dcpo hβ) k
    exact scottContinuous_comp hconj hev
  pe F := by
    funext k
    apply Subtype.ext
    funext x
    simp [ep.pe]
  ep G k y := by
    calc ep.e (ep.p ((G k).1 (ep.e (ep.p y))))
        ≤ ep.e (ep.p ((G k).1 y)) :=
          scottContinuous_monotone ep.he (scottContinuous_monotone ep.hp
            (scottContinuous_monotone (G k).2 (ep.ep y)))
      _ ≤ (G k).1 y := ep.ep _

noncomputable def ep : ∀ n : ℕ, EP (D n) (D (n + 1))
  | 0 => ep0
  | n + 1 => epStep (D_dcpo n) (D_dcpo (n + 1)) (ep n)

lemma ep_p_bot : ∀ n : ℕ, (ep n).p ⊥ = ⊥
  | 0 => rfl
  | n + 1 => by
    funext k
    apply Subtype.ext
    funext x
    change (ep n).p ⊥ = ⊥
    exact ep_p_bot n

/-! ### Part 3: Cast-free transition maps `upTo` / `trans` and `DInf` -/

noncomputable def castD {a b : ℕ} (h : a = b) : D a ≃o D b := by
  subst h
  exact OrderIso.refl (D a)

@[simp] lemma castD_rfl {a : ℕ} (h : a = a) (x : D a) : castD h x = x := rfl

noncomputable def upTo (m : ℕ) : ∀ n : ℕ, D m → D n
  | 0, x => if h : m = 0 then castD h x else ⊥
  | n + 1, x => if h : m = n + 1 then castD h x else (ep n).e (upTo m n x)

noncomputable def trans : ∀ (m n : ℕ), D m → D n
  | 0, n, x => upTo 0 n x
  | m + 1, n, x => if _h : n ≤ m then trans m n ((ep m).p x) else upTo (m + 1) n x

lemma upTo_self (m : ℕ) (x : D m) : upTo m m x = x := by
  cases m with
  | zero => simp [upTo]
  | succ k => simp [upTo]

lemma upTo_succ {m n : ℕ} (h : m ≤ n) (x : D m) :
    upTo m (n + 1) x = (ep n).e (upTo m n x) := by
  rw [upTo, dif_neg (by omega)]

lemma trans_of_le {m n : ℕ} (h : m ≤ n) (x : D m) : trans m n x = upTo m n x := by
  cases m with
  | zero => rfl
  | succ k => rw [trans, dif_neg (by omega)]

lemma trans_self (m : ℕ) (x : D m) : trans m m x = x := by
  rw [trans_of_le le_rfl, upTo_self]

lemma trans_gt {m n : ℕ} (h : n ≤ m) (x : D (m + 1)) :
    trans (m + 1) n x = trans m n ((ep m).p x) := by
  rw [trans, dif_pos h]

lemma upTo_sc (m : ℕ) : ∀ n : ℕ, ScottContinuous (upTo m n)
  | 0 => by
    by_cases h : m = 0
    · subst h
      have hf : upTo 0 0 = id := funext fun x => by simp [upTo]
      rw [hf]
      exact scottContinuous_id
    · have hf : upTo m 0 = fun _ => (⊥ : D 0) := funext fun x => by simp [upTo, h]
      rw [hf]
      exact scottContinuous_const ⊥
  | n + 1 => by
    by_cases h : m = n + 1
    · subst h
      have hf : upTo (n + 1) (n + 1) = id := funext fun x => by simp [upTo]
      rw [hf]
      exact scottContinuous_id
    · have hf : upTo m (n + 1) = (ep n).e ∘ upTo m n := by
        ext x; rw [upTo, dif_neg h]; rfl
      rw [hf]
      exact scottContinuous_comp (ep n).he (upTo_sc m n)

lemma trans_sc : ∀ m n : ℕ, ScottContinuous (trans m n)
  | 0, n => upTo_sc 0 n
  | m + 1, n => by
    by_cases h : n ≤ m
    · have hf : trans (m + 1) n = trans m n ∘ (ep m).p := by
        ext x; exact trans_gt h x
      rw [hf]
      exact scottContinuous_comp (trans_sc m n) (ep m).hp
    · have hf : trans (m + 1) n = upTo (m + 1) n := by
        ext x; exact trans_of_le (by omega) x
      rw [hf]
      exact upTo_sc (m + 1) n

lemma p_trans_succ (m k : ℕ) (x : D m) : (ep k).p (trans m (k + 1) x) = trans m k x := by
  induction m generalizing k with
  | zero =>
    rw [trans_of_le (Nat.zero_le _), trans_of_le (Nat.zero_le _), upTo_succ (Nat.zero_le _)]
    exact (ep k).pe _
  | succ m ih =>
    by_cases h : m + 1 ≤ k
    · rw [trans_of_le (by omega), trans_of_le h, upTo_succ h]
      exact (ep k).pe _
    · have hkm : k ≤ m := by omega
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · rw [trans_self, trans_gt le_rfl, trans_self]
      · rw [trans_gt (by omega : k + 1 ≤ m), trans_gt hkm]
        exact ih k ((ep m).p x)

lemma upTo_e_left (m k : ℕ) (h : m + 1 ≤ k) (x : D m) :
    upTo (m + 1) k ((ep m).e x) = upTo m k x := by
  induction k with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le h with heq | hlt
    · have hr : r = m := by omega
      subst hr
      rw [upTo_self, upTo_succ le_rfl, upTo_self]
    · rw [upTo_succ (by omega : m + 1 ≤ r), upTo_succ (by omega : m ≤ r), ih (by omega)]

lemma trans_e_left (m k : ℕ) (x : D m) : trans (m + 1) k ((ep m).e x) = trans m k x := by
  by_cases h : m + 1 ≤ k
  · rw [trans_of_le h, trans_of_le (by omega : m ≤ k)]
    exact upTo_e_left m k h x
  · rw [trans_gt (by omega : k ≤ m), (ep m).pe]

lemma upTo_comp {m n k : ℕ} (hm : m ≤ n) (hn : n ≤ k) (x : D m) :
    upTo n k (upTo m n x) = upTo m k x := by
  induction k with
  | zero =>
    have hm0 : m = 0 := by omega
    have hn0 : n = 0 := by omega
    subst hm0 hn0
    simp [upTo_self]
  | succ r ih =>
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [upTo_self]
    · rw [upTo_succ (by omega), upTo_succ (by omega), ih (by omega)]

lemma trans_le_le {m n k : ℕ} (hm : m ≤ n) (hn : n ≤ k) (x : D m) :
    trans n k (trans m n x) = trans m k x := by
  rw [trans_of_le hm, trans_of_le hn, trans_of_le (hm.trans hn)]
  exact upTo_comp hm hn x

lemma trans_ge_ge {m n k : ℕ} (hm : m ≤ n) (hn : n ≤ k) (z : D k) :
    trans n m (trans k n z) = trans k m z := by
  induction k with
  | zero =>
    have hn0 : n = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hn0 hm0
    simp [trans_self]
  | succ r ih =>
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [trans_self]
    · rw [trans_gt (by omega : n ≤ r), trans_gt (by omega : m ≤ r)]
      exact ih (by omega) ((ep r).p z)

lemma trans_succ_up (m n : ℕ) (h : m ≤ n) (G : D (m + 1)) (k : ℕ) :
    ((trans (m + 1) (n + 1) G) k).1 = (trans m n) ∘ (G k).1 ∘ (trans n m) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    funext x
    simp [trans_self]
  | succ r ih =>
    rcases eq_or_lt_of_le h with heq | hlt
    · subst heq
      funext x
      simp [trans_self]
    · have hm : m ≤ r := by omega
      have ih' := ih hm
      rw [trans_of_le (by omega : m + 1 ≤ r + 2), upTo_succ (by omega : m + 1 ≤ r + 1),
        ← trans_of_le (by omega : m + 1 ≤ r + 1)]
      funext x
      change (ep r).e (((trans (m + 1) (r + 1) G) k).1 ((ep r).p x)) =
        trans m (r + 1) ((G k).1 (trans (r + 1) m x))
      rw [ih']
      simp only [Function.comp_apply]
      rw [trans_gt hm, trans_of_le (by omega : m ≤ r + 1), upTo_succ hm, ← trans_of_le hm]

lemma trans_succ_dn (m n : ℕ) (h : m ≤ n) (H : D (n + 1)) (k : ℕ) :
    ((trans (n + 1) (m + 1) H) k).1 = (trans n m) ∘ (H k).1 ∘ (trans m n) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    funext x
    simp [trans_self]
  | succ r ih =>
    rcases eq_or_lt_of_le h with heq | hlt
    · subst heq
      funext x
      simp [trans_self]
    · have hm : m ≤ r := by omega
      rw [trans_gt (by omega : m + 1 ≤ r + 1)]
      have ih' := ih hm ((ep (r + 1)).p H)
      rw [ih']
      funext x
      simp only [Function.comp_apply]
      change trans r m ((ep r).p ((H k).1 ((ep r).e (trans m r x)))) =
        trans (r + 1) m ((H k).1 (trans m (r + 1) x))
      rw [← trans_gt hm, trans_of_le (by omega : m ≤ r + 1), upTo_succ hm, ← trans_of_le hm]

lemma trans_le_ret_id {m n : ℕ} (h : m ≤ n) (x : D m) : trans n m (trans m n x) = x := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp [trans_self]
  | succ r ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [trans_self]
    · rw [trans_of_le (by omega : m ≤ r + 1), upTo_succ (by omega : m ≤ r),
        ← trans_of_le (by omega : m ≤ r), trans_gt (by omega : m ≤ r), (ep r).pe]
      exact ih (by omega)

lemma trans_ret_le_le {m n : ℕ} (h : m ≤ n) (y : D n) : trans m n (trans n m y) ≤ y := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp [trans_self]
  | succ r ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [trans_self]
    · rw [trans_of_le (by omega : m ≤ r + 1), upTo_succ (by omega : m ≤ r),
        ← trans_of_le (by omega : m ≤ r), trans_gt (by omega : m ≤ r)]
      exact le_trans (scottContinuous_monotone (ep r).he (ih (by omega) ((ep r).p y))) ((ep r).ep y)

noncomputable def DInf : Type :=
  { x : ∀ n : ℕ, D n // ∀ n : ℕ, (ep n).p (x (n + 1)) = x n }

noncomputable instance : PartialOrder DInf := Subtype.partialOrder _

lemma DInf.ext {x y : DInf} (h : ∀ n : ℕ, x.1 n = y.1 n) : x = y :=
  Subtype.ext (funext h)

noncomputable instance : OrderBot DInf where
  bot := ⟨fun _ => ⊥, fun n => ep_p_bot n⟩
  bot_le _ _ := bot_le

lemma DInf_dcpo_aux {s : Set DInf} (hs : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    ∃ y : DInf, IsLUB s y ∧ ∀ n : ℕ, IsLUB ((fun x : DInf => x.1 n) '' s) (y.1 n) := by
  have hcoord : ∀ n : ℕ, ∃ a : D n, IsLUB ((fun x : DInf => x.1 n) '' s) a := by
    intro n
    refine D_dcpo n _ (hs.image _) ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    obtain ⟨x₃, hx₃, h₁, h₂⟩ := hdir x₁ hx₁ x₂ hx₂
    exact ⟨x₃.1 n, ⟨x₃, hx₃, rfl⟩, h₁ n, h₂ n⟩
  choose y hy using hcoord
  have hy_coh : ∀ n : ℕ, (ep n).p (y (n + 1)) = y n := by
    intro n
    have hdir_n1 : DirectedOn (· ≤ ·) ((fun x : DInf => x.1 (n + 1)) '' s) := by
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      obtain ⟨x₃, hx₃, h₁, h₂⟩ := hdir x₁ hx₁ x₂ hx₂
      exact ⟨x₃.1 (n + 1), ⟨x₃, hx₃, rfl⟩, h₁ (n + 1), h₂ (n + 1)⟩
    have hlub_p := (ep n).hp (hs.image _) hdir_n1 (hy (n + 1))
    have him : (ep n).p '' ((fun x : DInf => x.1 (n + 1)) '' s) =
        ((fun x : DInf => x.1 n) '' s) := by
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (x.2 n).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1 (n + 1), ⟨x, hx, rfl⟩, x.2 n⟩
    rw [him] at hlub_p
    exact hlub_p.unique (hy n)
  refine ⟨⟨y, hy_coh⟩, ⟨?_, ?_⟩, hy⟩
  · intro x hx n
    exact (hy n).1 ⟨x, hx, rfl⟩
  · intro u hu n
    refine (hy n).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hu hx n

lemma DInf_dcpo : DirectedComplete DInf :=
  fun _ hs hdir => let ⟨y, hylub, _⟩ := DInf_dcpo_aux hs hdir; ⟨y, hylub⟩

lemma isLUB_DInf_eval {s : Set DInf} (hs : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    {y : DInf} (hy : IsLUB s y) (n : ℕ) :
    IsLUB ((fun x : DInf => x.1 n) '' s) (y.1 n) := by
  obtain ⟨y0, hy0lub, hy0coord⟩ := DInf_dcpo_aux hs hdir
  have hyy : y0 = y := hy0lub.unique hy
  subst hyy
  exact hy0coord n

noncomputable def projInf (n : ℕ) (x : DInf) : D n := x.1 n

lemma projInf_sc (n : ℕ) : ScottContinuous (projInf n) := by
  intro d hd hdir a hlub
  exact isLUB_DInf_eval hd hdir hlub n

noncomputable def embInf (n : ℕ) (d : D n) : DInf :=
  ⟨fun k => trans n k d, fun k => p_trans_succ n k d⟩

lemma embInf_sc (n : ℕ) : ScottContinuous (embInf n) := by
  intro d hd hdir a hlub
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ k
    exact scottContinuous_monotone (trans_sc n k) (hlub.1 hx)
  · intro u hu k
    refine (trans_sc n k hd hdir hlub).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hu ⟨x, hx, rfl⟩ k

lemma projInf_embInf (n : ℕ) (d : D n) : projInf n (embInf n d) = d :=
  trans_self n d

lemma embInf_e (n : ℕ) (d : D n) : embInf (n + 1) ((ep n).e d) = embInf n d :=
  DInf.ext (fun k => trans_e_left n k d)

lemma embInf_projInf_le (n : ℕ) (x : DInf) : embInf n (projInf n x) ≤ x := by
  intro k
  change trans n k (x.1 n) ≤ x.1 k
  by_cases h : n ≤ k
  · have hx_coh : ∀ a b : ℕ, a ≤ b → trans b a (x.1 b) = x.1 a := by
      intro a b hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact trans_self 0 (x.1 0)
      | succ r ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact trans_self _ _
        · rw [trans_gt (by omega : a ≤ r), x.2 r]
          exact ih (by omega)
    rw [← hx_coh n k h]
    exact trans_ret_le_le h (x.1 k)
  · have hlt : k ≤ n := by omega
    clear h
    induction n with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      rw [trans_self]
    | succ r ih =>
      rcases eq_or_lt_of_le hlt with rfl | hk
      · rw [trans_self]
      · rw [trans_gt (by omega : k ≤ r), x.2 r]
        exact ih (by omega)

lemma embInf_projInf_mono (n : ℕ) (x : DInf) :
    embInf n (projInf n x) ≤ embInf (n + 1) (projInf (n + 1) x) := by
  rw [← embInf_e n (projInf n x)]
  refine scottContinuous_monotone (embInf_sc (n + 1)) ?_
  change (ep n).e (x.1 n) ≤ x.1 (n + 1)
  rw [← x.2 n]
  exact (ep n).ep (x.1 (n + 1))

lemma embInf_projInf_mono_le {m n : ℕ} (h : m ≤ n) (x : DInf) :
    embInf m (projInf m x) ≤ embInf n (projInf n x) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact le_rfl
  | succ r ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega)) (embInf_projInf_mono r x)

lemma isLUB_embInf_projInf (x : DInf) :
    IsLUB (Set.range (fun n : ℕ => embInf n (projInf n x))) x := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact embInf_projInf_le n x
  · intro y hy k
    have hk : embInf k (projInf k x) ≤ y := hy ⟨k, rfl⟩
    have hproj : projInf k (embInf k (projInf k x)) ≤ projInf k y := hk k
    rw [projInf_embInf] at hproj
    exact hproj

lemma projInf_trans_eq (m n : ℕ) (h : m ≤ n) (x : DInf) :
    trans n m (projInf n x) = projInf m x := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact trans_self 0 _
  | succ r ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact trans_self _ _
    · change trans (r + 1) m (x.1 (r + 1)) = x.1 m
      rw [trans_gt (by omega : m ≤ r), x.2 r]
      exact ih (by omega)

/-! ### Part 4: Isomorphism `DInf ≃o (ℕ → ScottHom DInf DInf)` and final equivalences -/

lemma phiApp_mono_chain (x : DInf) (k : ℕ) (y : DInf) :
    Monotone (fun n : ℕ => embInf n ((x.1 (n + 1) k).1 (y.1 n))) := by
  intro a b hab
  suffices step : ∀ n : ℕ, embInf n ((x.1 (n + 1) k).1 (y.1 n)) ≤
      embInf (n + 1) ((x.1 (n + 2) k).1 (y.1 (n + 1))) by
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      exact le_rfl
    | succ r ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega)) (step r)
  intro n
  have hx : x.1 (n + 1) = (ep (n + 1)).p (x.1 (n + 2)) := (x.2 (n + 1)).symm
  have h1 : (x.1 (n + 1) k).1 (y.1 n) =
      (ep n).p ((x.1 (n + 2) k).1 ((ep n).e (y.1 n))) := by
    rw [hx]; rfl
  rw [h1, ← embInf_e n]
  refine scottContinuous_monotone (embInf_sc (n + 1)) ?_
  calc (ep n).e ((ep n).p ((x.1 (n + 2) k).1 ((ep n).e (y.1 n))))
      ≤ (x.1 (n + 2) k).1 ((ep n).e (y.1 n)) := (ep n).ep _
    _ ≤ (x.1 (n + 2) k).1 (y.1 (n + 1)) := by
        refine scottContinuous_monotone (x.1 (n + 2) k).2 ?_
        rw [← y.2 n]
        exact (ep n).ep (y.1 (n + 1))

lemma phiApp_directed (x : DInf) (k : ℕ) (y : DInf) :
    DirectedOn (· ≤ ·) (Set.range (fun n : ℕ => embInf n ((x.1 (n + 1) k).1 (y.1 n)))) := by
  rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
  exact ⟨_, ⟨max n₁ n₂, rfl⟩,
    phiApp_mono_chain x k y (le_max_left _ _),
    phiApp_mono_chain x k y (le_max_right _ _)⟩

noncomputable def phiApp (x : DInf) (k : ℕ) (y : DInf) : DInf :=
  Classical.choose (DInf_dcpo (Set.range (fun n : ℕ => embInf n ((x.1 (n + 1) k).1 (y.1 n))))
    ⟨_, ⟨0, rfl⟩⟩ (phiApp_directed x k y))

lemma isLUB_phiApp (x : DInf) (k : ℕ) (y : DInf) :
    IsLUB (Set.range (fun n : ℕ => embInf n ((x.1 (n + 1) k).1 (y.1 n)))) (phiApp x k y) :=
  Classical.choose_spec (DInf_dcpo (Set.range (fun n : ℕ => embInf n ((x.1 (n + 1) k).1 (y.1 n))))
    ⟨_, ⟨0, rfl⟩⟩ (phiApp_directed x k y))

lemma phiApp_sc (x : DInf) (k : ℕ) : ScottContinuous (phiApp x k) := by
  intro d hd hdir a hlub
  have hterm_sc : ∀ n : ℕ, ScottContinuous (fun z : DInf => embInf n ((x.1 (n + 1) k).1 (z.1 n))) := by
    intro n
    exact scottContinuous_comp (embInf_sc n) (scottContinuous_comp (x.1 (n + 1) k).2 (projInf_sc n))
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine (isLUB_phiApp x k y).2 ?_
    rintro _ ⟨n, rfl⟩
    have hle : embInf n ((x.1 (n + 1) k).1 (y.1 n)) ≤
        embInf n ((x.1 (n + 1) k).1 (a.1 n)) :=
      scottContinuous_monotone (hterm_sc n) (hlub.1 hy)
    exact le_trans hle ((isLUB_phiApp x k a).1 ⟨n, rfl⟩)
  · intro b hb
    refine (isLUB_phiApp x k a).2 ?_
    rintro _ ⟨n, rfl⟩
    refine (hterm_sc n hd hdir hlub).2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact le_trans ((isLUB_phiApp x k y).1 ⟨n, rfl⟩) (hb ⟨y, hy, rfl⟩)

noncomputable def Phi (x : DInf) : ℕ → ScottHom DInf DInf :=
  fun k => ⟨phiApp x k, phiApp_sc x k⟩

lemma Phi_mono : Monotone Phi := by
  intro x₁ x₂ hx k y
  refine (isLUB_phiApp x₁ k y).2 ?_
  rintro _ ⟨n, rfl⟩
  have hle : embInf n ((x₁.1 (n + 1) k).1 (y.1 n)) ≤ embInf n ((x₂.1 (n + 1) k).1 (y.1 n)) :=
    scottContinuous_monotone (embInf_sc n) (hx (n + 1) k (y.1 n))
  exact le_trans hle ((isLUB_phiApp x₂ k y).1 ⟨n, rfl⟩)

noncomputable def psiCoord (F : ℕ → ScottHom DInf DInf) (n : ℕ) : D (n + 1) :=
  fun k => ⟨projInf n ∘ (F k).1 ∘ embInf n,
    scottContinuous_comp (projInf_sc n) (scottContinuous_comp (F k).2 (embInf_sc n))⟩

lemma psiCoord_p_succ (F : ℕ → ScottHom DInf DInf) (n : ℕ) :
    (ep (n + 1)).p (psiCoord F (n + 1)) = psiCoord F n := by
  funext k
  apply Subtype.ext
  funext d
  change (ep n).p (projInf (n + 1) ((F k).1 (embInf (n + 1) ((ep n).e d)))) =
    projInf n ((F k).1 (embInf n d))
  rw [embInf_e n d]
  exact ((F k).1 (embInf n d)).2 n

noncomputable def Psi (F : ℕ → ScottHom DInf DInf) : DInf :=
  ⟨fun n => (ep n).p (psiCoord F n), fun n => by
    dsimp only
    rw [psiCoord_p_succ F n]⟩

lemma Psi_mono : Monotone Psi := by
  intro F₁ F₂ hF n
  refine scottContinuous_monotone (ep n).hp (fun k d => ?_)
  exact scottContinuous_monotone (projInf_sc n) (hF k (embInf n d))

lemma Psi_succ (F : ℕ → ScottHom DInf DInf) (n : ℕ) :
    (Psi F).1 (n + 1) = psiCoord F n :=
  psiCoord_p_succ F n

lemma Psi_Phi (x : DInf) : Psi (Phi x) = x := by
  have hsucc : ∀ n : ℕ, (Psi (Phi x)).1 (n + 1) = x.1 (n + 1) := by
    intro n
    rw [Psi_succ]
    funext k
    apply Subtype.ext
    funext d
    change projInf n (phiApp x k (embInf n d)) = (x.1 (n + 1) k).1 d
    have hlub := projInf_sc n (Set.range_nonempty _)
      (phiApp_directed x k (embInf n d))
      (isLUB_phiApp x k (embInf n d))
    have hconst : ∀ m : ℕ, n ≤ m →
        projInf n (embInf m ((x.1 (m + 1) k).1 ((embInf n d).1 m))) = (x.1 (n + 1) k).1 d := by
      intro m hm
      change trans m n ((x.1 (m + 1) k).1 (trans n m d)) = (x.1 (n + 1) k).1 d
      have hx_ret : trans (m + 1) (n + 1) (x.1 (m + 1)) = x.1 (n + 1) :=
        projInf_trans_eq (n + 1) (m + 1) (by omega) x
      have hlayer := trans_succ_dn n m hm (x.1 (m + 1)) k
      have hev : (trans (m + 1) (n + 1) (x.1 (m + 1)) k).1 d = (x.1 (n + 1) k).1 d := by
        rw [hx_ret]
      rw [hlayer] at hev
      exact hev
    refine le_antisymm ?_ ?_
    · refine hlub.2 ?_
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      rcases le_or_gt n m with hm | hlt
      · rw [hconst m hm]
      · have hm2 : projInf n (embInf m ((x.1 (m + 1) k).1 ((embInf n d).1 m))) ≤
            projInf n (embInf n ((x.1 (n + 1) k).1 ((embInf n d).1 n))) :=
          scottContinuous_monotone (projInf_sc n)
            (phiApp_mono_chain x k (embInf n d) (le_of_lt hlt))
        rwa [hconst n le_rfl] at hm2
    · rw [← hconst n le_rfl]
      exact hlub.1 ⟨_, ⟨n, rfl⟩, rfl⟩
  apply DInf.ext
  intro n
  cases n with
  | zero =>
    rw [← (Psi (Phi x)).2 0, ← x.2 0, hsucc 0]
  | succ m =>
    exact hsucc m

lemma Phi_Psi (F : ℕ → ScottHom DInf DInf) : Phi (Psi F) = F := by
  funext k
  apply Subtype.ext
  funext y
  change phiApp (Psi F) k y = (F k).1 y
  have hlub := isLUB_phiApp (Psi F) k y
  refine le_antisymm ?_ ?_
  · refine hlub.2 ?_
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Psi_succ F n]
    change embInf n (projInf n ((F k).1 (embInf n (projInf n y)))) ≤ (F k).1 y
    calc embInf n (projInf n ((F k).1 (embInf n (projInf n y))))
        ≤ (F k).1 (embInf n (projInf n y)) := embInf_projInf_le n _
      _ ≤ (F k).1 y := scottContinuous_monotone (F k).2 (embInf_projInf_le n y)
  · have h_outer : IsLUB (Set.range (fun m : ℕ => embInf m (projInf m ((F k).1 y)))) ((F k).1 y) :=
      isLUB_embInf_projInf ((F k).1 y)
    refine h_outer.2 ?_
    rintro _ ⟨m, rfl⟩
    have h_inner : IsLUB (Set.range (fun n : ℕ => embInf n (projInf n y))) y :=
      isLUB_embInf_projInf y
    have h_comp_sc : ScottContinuous (fun z : DInf => embInf m (projInf m ((F k).1 z))) :=
      scottContinuous_comp (embInf_sc m) (scottContinuous_comp (projInf_sc m) (F k).2)
    have hdir_y : DirectedOn (· ≤ ·) (Set.range (fun n : ℕ => embInf n (projInf n y))) := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨_, ⟨max a b, rfl⟩, embInf_projInf_mono_le (le_max_left _ _) y,
        embInf_projInf_mono_le (le_max_right _ _) y⟩
    have h_lub_m := h_comp_sc (Set.range_nonempty _) hdir_y h_inner
    refine h_lub_m.2 ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    let M := max m n
    have h1 : embInf m (projInf m ((F k).1 (embInf n (projInf n y)))) ≤
        embInf m (projInf m ((F k).1 (embInf M (projInf M y)))) := by
      refine scottContinuous_monotone h_comp_sc ?_
      exact embInf_projInf_mono_le (le_max_right m n) y
    have h2 : embInf m (projInf m ((F k).1 (embInf M (projInf M y)))) ≤
        embInf M (projInf M ((F k).1 (embInf M (projInf M y)))) := by
      exact embInf_projInf_mono_le (le_max_left m n) _
    have h3 : embInf M (projInf M ((F k).1 (embInf M (projInf M y)))) =
        embInf M (((Psi F).1 (M + 1) k).1 (y.1 M)) := by
      rw [Psi_succ F M]; rfl
    exact le_trans h1 (le_trans h2 (by rw [h3]; exact hlub.1 ⟨M, rfl⟩))

noncomputable def isoPiExp : DInf ≃o (ℕ → ScottHom DInf DInf) where
  toFun := Phi
  invFun := Psi
  left_inv := Psi_Phi
  right_inv := Phi_Psi
  map_rel_iff' := by
    intro a b
    refine ⟨fun h => ?_, fun h => Phi_mono h⟩
    have := Psi_mono h
    simpa [Psi_Phi] using this

lemma DInf_nontrivial : ∃ x y : DInf, x ≠ y := by
  refine ⟨embInf 0 (false : D 0), embInf 0 (true : D 0), ?_⟩
  intro h
  have hp : projInf 0 (embInf 0 (false : D 0)) = projInf 0 (embInf 0 (true : D 0)) :=
    congrArg (projInf 0) h
  erw [projInf_embInf, projInf_embInf] at hp
  exact Bool.false_ne_true hp

noncomputable def isoPi : DInf ≃o (ℕ → DInf) :=
  let e1 : (ℕ → DInf) ≃o (ℕ → (ℕ → ScottHom DInf DInf)) :=
    { toFun := fun f n => isoPiExp (f n)
      invFun := fun g n => isoPiExp.symm (g n)
      left_inv := fun f => funext fun n => isoPiExp.left_inv (f n)
      right_inv := fun g => funext fun n => isoPiExp.right_inv (g n)
      map_rel_iff' := fun {f₁ f₂} =>
        ⟨fun h n => (isoPiExp.le_iff_le).mp (h n), fun h n => (isoPiExp.le_iff_le).mpr (h n)⟩ }
  let e2 : (ℕ → (ℕ → ScottHom DInf DInf)) ≃o (ℕ × ℕ → ScottHom DInf DInf) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g i j => g (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {f g} => ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩ }
  let e3 : (ℕ × ℕ → ScottHom DInf DInf) ≃o (ℕ → ScottHom DInf DInf) :=
    { toFun := fun f n => f (Nat.unpair n)
      invFun := fun g p => g (Nat.pair p.1 p.2)
      left_inv := fun f => funext fun p => by simp
      right_inv := fun g => funext fun n => by simp
      map_rel_iff' := fun {f g} =>
        ⟨fun h p => by simpa using h (Nat.pair p.1 p.2), fun h n => h (Nat.unpair n)⟩ }
  isoPiExp.trans (e3.symm.trans (e2.symm.trans e1.symm))

noncomputable def isoExp : DInf ≃o ScottHom DInf DInf :=
  let e1 : (ℕ → ScottHom DInf DInf) ≃o ScottHom DInf (ℕ → DInf) :=
    { toFun := fun G =>
        ⟨fun x n => (G n).1 x,
          scottContinuous_pi_mk (fun n => (G n).2)⟩
      invFun := fun f n =>
        ⟨fun x => f.1 x n,
          scottContinuous_comp (scottContinuous_pi_eval (fun _ => DInf_dcpo) n) f.2⟩
      left_inv := fun _ => funext fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := ⟨fun h n x => h x n, fun h x n => h n x⟩ }
  let e2 : ScottHom DInf (ℕ → DInf) ≃o ScottHom DInf DInf :=
    { toFun := fun f =>
        ⟨isoPi.symm ∘ f.1,
          scottContinuous_comp (scottContinuous_of_orderIso isoPi.symm) f.2⟩
      invFun := fun g =>
        ⟨isoPi ∘ g.1,
          scottContinuous_comp (scottContinuous_of_orderIso isoPi) g.2⟩
      left_inv := fun f => Subtype.ext (funext fun x => isoPi.right_inv (f.1 x))
      right_inv := fun g => Subtype.ext (funext fun x => isoPi.left_inv (g.1 x))
      map_rel_iff' :=
        ⟨fun h x => (isoPi.symm.le_iff_le).mp (h x),
          fun h x => (isoPi.symm.le_iff_le).mpr (h x)⟩ }
  isoPiExp.trans (e1.trans e2)

end OMA.P_mo_335866

theorem OMA.solution : type_of% @OMA.S_mo_335866.main := by
  refine ⟨OMA.P_mo_335866.DInf, inferInstance, inferInstance,
    OMA.P_mo_335866.DInf_nontrivial, OMA.P_mo_335866.DInf_dcpo,
    ⟨OMA.P_mo_335866.isoExp,
      OMA.P_mo_335866.scottContinuous_of_orderIso OMA.P_mo_335866.isoExp,
      OMA.P_mo_335866.scottContinuous_of_orderIso OMA.P_mo_335866.isoExp.symm⟩,
    ⟨OMA.P_mo_335866.isoPi,
      OMA.P_mo_335866.scottContinuous_of_orderIso OMA.P_mo_335866.isoPi,
      OMA.P_mo_335866.scottContinuous_of_orderIso OMA.P_mo_335866.isoPi.symm⟩⟩
