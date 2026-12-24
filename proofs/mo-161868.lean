import OMAStatements.S_mo_161868
import Mathlib

open OMA.S_mo_161868

namespace OMA.P_mo_161868

open Classical

section General

variable {K : CardinalOrder}

theorem exists_max (a b : K.Idx) : ∃ m, (K.lt a m ∨ a = m) ∧ (K.lt b m ∨ b = m) := by
  rcases K.lt_trichotomy a b with h | h | h
  · exact ⟨b, Or.inl h, Or.inr rfl⟩
  · exact ⟨b, Or.inr h, Or.inr rfl⟩
  · exact ⟨a, Or.inr rfl, Or.inl h⟩

theorem lt_of_le_lt {a b c : K.Idx} (h1 : K.lt a b ∨ a = b) (h2 : K.lt b c) : K.lt a c := by
  rcases h1 with h1 | rfl
  · exact K.lt_trans h1 h2
  · exact h2

theorem le_trans' {a b c : K.Idx} (h1 : K.lt a b ∨ a = b) (h2 : K.lt b c ∨ b = c) :
    K.lt a c ∨ a = c := by
  rcases h2 with h2 | rfl
  · exact Or.inl (lt_of_le_lt h1 h2)
  · exact h1

theorem le_of_not_lt' {a b : K.Idx} (h : ¬ K.lt b a) : K.lt a b ∨ a = b := by
  rcases K.lt_trichotomy a b with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exact absurd h' h

theorem unb2 {H : K.Idx → Prop} (hH : IsUnbounded K H) (a b : K.Idx) :
    ∃ β, H β ∧ K.lt a β ∧ K.lt b β := by
  obtain ⟨m, hm1, hm2⟩ := exists_max a b
  obtain ⟨β, hβ, hmβ⟩ := hH m
  exact ⟨β, hβ, lt_of_le_lt hm1 hmβ, lt_of_le_lt hm2 hmβ⟩

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem branch_not_small (T : KTree K) (B : T.Node → Prop)
    (hB : ∀ α : K.Idx, ∃ x : T.Node, B x ∧ T.level x = α) : ¬ HasSizeLt K B := by
  rintro ⟨β, f, hf⟩
  choose g hg using hB
  apply K.no_inj_below β
  refine ⟨fun α => f ⟨g α, (hg α).1⟩, ?_⟩
  intro a b hab
  have h1 := hf hab
  have h2 : g a = g b := congrArg Subtype.val h1
  rw [← (hg a).2, ← (hg b).2, h2]

theorem part1 (T : KTree K) (h : IsSouslinTree K T) : IsAronszajnTree K T := by
  refine ⟨h.1, ?_⟩
  rintro ⟨B, hB1, hB2⟩
  exact branch_not_small T B hB2 (h.2.1 B hB1)

theorem part2 (hK : HasTreeProperty K) : NoSouslinTrees K := by
  intro T hT
  exact (part1 T hT).2 (hK T hT.1)

theorem bound_lemma (hR : IsRegular K) {α : Type} {S : α → Prop} (hS : HasSizeLt K S)
    {Q : α → K.Idx → Prop} (hQ : ∀ x, S x → ∃ a, Q x a) :
    ∃ δ, ∀ x, S x → ∃ a, Q x a ∧ K.lt a δ := by
  obtain ⟨β, e, he⟩ := hS
  choose a ha using fun y : {x // S x} => hQ y.1 y.2
  obtain ⟨δ, hδ⟩ := hR β (fun η => if h : ∃ y, e y = η then a (Classical.choose h) else η.1)
  refine ⟨δ, fun x hx => ⟨a ⟨x, hx⟩, ha ⟨x, hx⟩, ?_⟩⟩
  have h1 : K.lt ((fun η : {γ // K.lt γ β} =>
      if h : ∃ y, e y = η then a (Classical.choose h) else η.1) (e ⟨x, hx⟩)) δ :=
    hδ (e ⟨x, hx⟩).1 (e ⟨x, hx⟩).2
  have hex : ∃ y, e y = e ⟨x, hx⟩ := ⟨_, rfl⟩
  have hc : Classical.choose hex = ⟨x, hx⟩ := he (Classical.choose_spec hex)
  simp only [dif_pos hex] at h1
  rw [hc] at h1
  exact h1

/-! ### Trees: predecessors -/

def TLe (T : KTree K) (x y : T.Node) : Prop := x = y ∨ T.tlt x y

theorem tlt_lev_ne (T : KTree K) {a b : T.Node} (h : T.tlt a b) (hl : T.level a = T.level b) :
    False := by
  have := T.level_mono h
  rw [hl] at this
  exact K.lt_irrefl _ this

theorem tle_unique (T : KTree K) {t t' x : T.Node} (h : TLe T t x) (h' : TLe T t' x)
    (hl : T.level t = T.level t') : t = t' := by
  rcases h with rfl | h <;> rcases h' with h' | h'
  · exact h'.symm
  · exact (tlt_lev_ne T h' hl.symm).elim
  · subst h'; exact (tlt_lev_ne T h hl).elim
  · rcases T.pred_linear h h' with h1 | h1 | h1
    · exact h1
    · exact (tlt_lev_ne T h1 hl).elim
    · exact (tlt_lev_ne T h1 hl.symm).elim

theorem tle_trans (T : KTree K) {a b c : T.Node} (h1 : TLe T a b) (h2 : TLe T b c) :
    TLe T a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (T.tlt_trans h1 h2)

theorem tle_lt (T : KTree K) {t p y : T.Node} (ht : TLe T t y) (hp : TLe T p y)
    (hl : K.lt (T.level t) (T.level p)) : T.tlt t p := by
  rcases ht with rfl | ht
  · rcases hp with rfl | hp
    · exact absurd hl (K.lt_irrefl _)
    · exact absurd (K.lt_trans hl (T.level_mono hp)) (K.lt_irrefl _)
  · rcases hp with rfl | hp
    · exact ht
    · rcases T.pred_linear ht hp with h | h | h
      · subst h; exact absurd hl (K.lt_irrefl _)
      · exact h
      · exact absurd (K.lt_trans hl (T.level_mono h)) (K.lt_irrefl _)

noncomputable def tpred (T : KTree K) (x : T.Node) (ξ : K.Idx) : T.Node :=
  if h : ∃ t, TLe T t x ∧ T.level t = ξ then Classical.choose h else x

theorem tpred_spec (T : KTree K) (x : T.Node) (ξ : K.Idx)
    (hξ : K.lt ξ (T.level x) ∨ ξ = T.level x) :
    TLe T (tpred T x ξ) x ∧ T.level (tpred T x ξ) = ξ := by
  have h : ∃ t, TLe T t x ∧ T.level t = ξ := by
    rcases hξ with hξ | rfl
    · obtain ⟨t, ht, hl⟩ := T.pred_level x ξ hξ
      exact ⟨t, Or.inr ht, hl⟩
    · exact ⟨x, Or.inl rfl, rfl⟩
  unfold tpred
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem tpred_tpred (T : KTree K) (x : T.Node) {ξ γ : K.Idx} (hξγ : K.lt ξ γ ∨ ξ = γ)
    (hγ : K.lt γ (T.level x) ∨ γ = T.level x) : tpred T (tpred T x γ) ξ = tpred T x ξ := by
  have h1 := tpred_spec T x γ hγ
  have h2 := tpred_spec T (tpred T x γ) ξ (by rw [h1.2]; exact hξγ)
  have h3 := tpred_spec T x ξ (le_trans' hξγ hγ)
  exact tle_unique T (tle_trans T h2.1 h1.1) h3.1 (h2.2.trans h3.2.symm)

/-! ### Weak compactness implies the tree property -/

def DSet (T : KTree K) (x : K.Idx → T.Node) (α β : K.Idx) : Set K.Idx := fun ξ =>
  (K.lt ξ α ∨ ξ = α) ∧ tpred T (x α) ξ ≠ tpred T (x β) ξ

noncomputable def colWC (T : KTree K) (x : K.Idx → T.Node) (α β : K.Idx) : Bool :=
  if h : (DSet T x α β).Nonempty then
    decide (WellOrderingRel (tpred T (x α) (K.wf.min (DSet T x α β) h))
      (tpred T (x β) (K.wf.min (DSet T x α β) h)))
  else true

theorem colWC_eq (T : KTree K) (x : K.Idx → T.Node) (α β : K.Idx)
    (h : (DSet T x α β).Nonempty) : colWC T x α β =
    decide (WellOrderingRel (tpred T (x α) (K.wf.min (DSet T x α β) h))
      (tpred T (x β) (K.wf.min (DSet T x α β) h))) := by
  unfold colWC
  rw [dif_pos h]

theorem conv_lemma (T : KTree K) (x : K.Idx → T.Node) (hx : ∀ α, T.level (x α) = α)
    (H : K.Idx → Prop) (b : Bool)
    (hHb : ∀ α β : K.Idx, H α → H β → K.lt α β → colWC T x α β = b)
    (α β δ γ : K.Idx) (hα : H α) (hβ : H β) (hδ : H δ) (hαβ : K.lt α β) (hβδ : K.lt β δ)
    (hγα : K.lt γ α ∨ γ = α) (hαδ : tpred T (x α) γ = tpred T (x δ) γ)
    (hne : tpred T (x β) γ ≠ tpred T (x α) γ) : False := by
  have hγβ : K.lt γ β ∨ γ = β := Or.inl (lt_of_le_lt hγα hαβ)
  have hγδ : K.lt γ δ ∨ γ = δ := Or.inl (lt_of_le_lt hγα (K.lt_trans hαβ hβδ))
  have agree : ∀ ξ, (K.lt ξ γ ∨ ξ = γ) → tpred T (x α) ξ = tpred T (x δ) ξ := by
    intro ξ hξ
    rw [← tpred_tpred T (x α) hξ (by rw [hx]; exact hγα),
      ← tpred_tpred T (x δ) hξ (by rw [hx]; exact hγδ), hαδ]
  have g1 : γ ∈ DSet T x α β := ⟨hγα, fun h => hne h.symm⟩
  have g2 : γ ∈ DSet T x β δ := ⟨hγβ, by rw [← hαδ]; exact hne⟩
  have h1 : (DSet T x α β).Nonempty := ⟨γ, g1⟩
  have h2 : (DSet T x β δ).Nonempty := ⟨γ, g2⟩
  obtain ⟨e1, he1⟩ : ∃ e, K.wf.min (DSet T x α β) h1 = e := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e, K.wf.min (DSet T x β δ) h2 = e := ⟨_, rfl⟩
  have m1 : e1 ∈ DSet T x α β := by rw [← he1]; exact K.wf.min_mem _ h1
  have m2 : e2 ∈ DSet T x β δ := by rw [← he2]; exact K.wf.min_mem _ h2
  have e1γ : K.lt e1 γ ∨ e1 = γ := le_of_not_lt' (by rw [← he1]; exact K.wf.not_lt_min _ g1)
  have e2γ : K.lt e2 γ ∨ e2 = γ := le_of_not_lt' (by rw [← he2]; exact K.wf.not_lt_min _ g2)
  have m1' : e1 ∈ DSet T x β δ :=
    ⟨Or.inl (lt_of_le_lt (le_trans' e1γ hγα) hαβ),
      by rw [← agree e1 e1γ]; exact fun h => m1.2 h.symm⟩
  have m2' : e2 ∈ DSet T x α β :=
    ⟨le_trans' e2γ hγα, by rw [agree e2 e2γ]; exact fun h => m2.2 h.symm⟩
  have n1 : ¬ K.lt e1 e2 := by rw [← he2]; exact K.wf.not_lt_min _ m1'
  have n2 : ¬ K.lt e2 e1 := by rw [← he1]; exact K.wf.not_lt_min _ m2'
  have hee : e1 = e2 := by
    rcases K.lt_trichotomy e1 e2 with h | h | h
    · exact absurd h n1
    · exact h
    · exact absurd h n2
  subst hee
  have c1 := hHb α β hα hβ hαβ
  have c2 := hHb β δ hβ hδ hβδ
  rw [colWC_eq T x α β h1, he1] at c1
  rw [colWC_eq T x β δ h2, he2, ← agree e1 e1γ] at c2
  have huv : tpred T (x α) e1 ≠ tpred T (x β) e1 := m1.2
  rw [← c2] at c1
  have tri := @trichotomous _ WellOrderingRel _ (tpred T (x α) e1) (tpred T (x β) e1)
  by_cases hw1 : WellOrderingRel (tpred T (x α) e1) (tpred T (x β) e1)
  · have hw2 : WellOrderingRel (tpred T (x β) e1) (tpred T (x α) e1) := by
      simpa [hw1] using c1
    exact (asymm hw1) hw2
  · have hw2 : ¬ WellOrderingRel (tpred T (x β) e1) (tpred T (x α) e1) := by
      simpa [hw1] using c1
    rcases tri with h | h | h
    · exact hw1 h
    · exact huv h
    · exact hw2 h

theorem tp_of_partition (hR : IsRegular K) (hP : HasPartitionProp K) : HasTreeProperty K := by
  intro T hT
  choose x hx using hT.1
  obtain ⟨H, hHu, b, hHb⟩ := hP (colWC T x)
  have conv := conv_lemma T x hx H b hHb
  have key : ∀ γ, ∃ t, T.level t = γ ∧ ∃ a0, ∀ α, H α → K.lt a0 α → TLe T t (x α) := by
    intro γ
    have cof : ∃ t, T.level t = γ ∧
        ∀ a, ∃ α, H α ∧ K.lt a α ∧ K.lt γ α ∧ tpred T (x α) γ = t := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨δ, hδ⟩ := bound_lemma hR (hT.2 γ)
        (Q := fun t a => ∀ α, H α → K.lt a α → K.lt γ α → tpred T (x α) γ ≠ t) hcon
      obtain ⟨α, hα, hδα, hγα⟩ := unb2 hHu δ γ
      have hs := tpred_spec T (x α) γ (by rw [hx]; exact Or.inl hγα)
      obtain ⟨a, ha, haδ⟩ := hδ _ hs.2
      exact ha α hα (K.lt_trans haδ hδα) hγα rfl
    obtain ⟨t, ht, hcof⟩ := cof
    obtain ⟨α1, hα1, hγα1, -, hg1⟩ := hcof γ
    refine ⟨t, ht, α1, fun α hα hα1α => ?_⟩
    obtain ⟨α2, hα2, hαα2, -, hg2⟩ := hcof α
    have hgα : tpred T (x α) γ = t := by
      by_contra hne
      exact conv α1 α α2 γ hα1 hα hα2 hα1α hαα2 (Or.inl hγα1) (hg1.trans hg2.symm)
        (by rw [hg1]; exact hne)
    have hs := tpred_spec T (x α) γ (by rw [hx]; exact Or.inl (K.lt_trans hγα1 hα1α))
    rw [hgα] at hs
    exact hs.1
  choose t ht a0 ha0 using key
  refine ⟨fun y => ∃ γ, y = t γ, ?_, fun γ => ⟨t γ, ⟨γ, rfl⟩, ht γ⟩⟩
  rintro _ _ ⟨γ1, rfl⟩ ⟨γ2, rfl⟩
  obtain ⟨α, hα, h1, h2⟩ := unb2 hHu (a0 γ1) (a0 γ2)
  have k1 := ha0 γ1 α hα h1
  have k2 := ha0 γ2 α hα h2
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
  · left; rw [k1, k2]
  · right; right; rw [k1]; exact k2
  · right; left; rw [k2]; exact k1
  · exact T.pred_linear k1 k2

/-! ### Tree property implies the partition property (inaccessible case) -/

noncomputable def Rf (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) : K.Idx → K.Idx → Prop :=
  K.wf.fix (C := fun _ => K.Idx → Prop)
    (fun α rec β => K.lt α β ∧ ∀ γ (hγ : K.lt γ α), rec γ hγ α → c γ α = c γ β)

theorem Rf_eq (c : K.Idx → K.Idx → Bool) (α β : K.Idx) :
    Rf K c α β ↔ K.lt α β ∧ ∀ γ, K.lt γ α → Rf K c γ α → c γ α = c γ β := by
  unfold Rf
  rw [WellFounded.fix_eq K.wf _ α]

theorem Rf_lt {c : K.Idx → K.Idx → Bool} {α β : K.Idx} (h : Rf K c α β) : K.lt α β :=
  ((Rf_eq c α β).1 h).1

theorem Rf_col {c : K.Idx → K.Idx → Bool} {γ α β : K.Idx} (h : Rf K c α β) (hγ : Rf K c γ α) :
    c γ α = c γ β :=
  ((Rf_eq c α β).1 h).2 γ (Rf_lt hγ) hγ

theorem Rf_trans (c : K.Idx → K.Idx → Bool) (γ : K.Idx) :
    ∀ α β, Rf K c γ α → Rf K c α β → Rf K c γ β := by
  refine K.wf.induction (C := fun γ => ∀ α β, Rf K c γ α → Rf K c α β → Rf K c γ β) γ ?_
  intro γ ih α β h1 h2
  rw [Rf_eq]
  refine ⟨K.lt_trans (Rf_lt h1) (Rf_lt h2), fun δ hδ hδγ => ?_⟩
  rw [Rf_col h1 hδγ]
  exact Rf_col h2 (ih δ hδ γ α hδγ h1)

theorem Rf_lin (c : K.Idx → K.Idx → Bool) (x : K.Idx) :
    ∀ y z, Rf K c x z → Rf K c y z → K.lt x y → Rf K c x y := by
  refine K.wf.induction
    (C := fun x => ∀ y z, Rf K c x z → Rf K c y z → K.lt x y → Rf K c x y) x ?_
  intro x ih y z hxz hyz hxy
  rw [Rf_eq]
  refine ⟨hxy, fun δ hδ hδx => ?_⟩
  have hδz : Rf K c δ z := Rf_trans c δ x z hδx hxz
  have hδy : Rf K c δ y := ih δ hδ y z hδz hyz (K.lt_trans hδ hxy)
  rw [Rf_col hxz hδx, Rf_col hyz hδy]

noncomputable def Lev (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) : K.Idx → K.Idx :=
  K.wf.fix (C := fun _ => K.Idx) (fun β rec =>
    if h : ∃ ξ, ∀ α (hα : K.lt α β), Rf K c α β → K.lt (rec α hα) ξ then
      K.wf.min {ξ | ∀ α (hα : K.lt α β), Rf K c α β → K.lt (rec α hα) ξ} h
    else β)

theorem Lev_eq (c : K.Idx → K.Idx → Bool) (β : K.Idx) : Lev K c β =
    (if h : ∃ ξ, ∀ α (_ : K.lt α β), Rf K c α β → K.lt (Lev K c α) ξ then
      K.wf.min {ξ | ∀ α (_ : K.lt α β), Rf K c α β → K.lt (Lev K c α) ξ} h
    else β) := by
  unfold Lev
  rw [WellFounded.fix_eq K.wf _ β]

theorem Lev_le (c : K.Idx → K.Idx → Bool) (β : K.Idx) : K.lt (Lev K c β) β ∨ Lev K c β = β := by
  refine K.wf.induction (C := fun β => K.lt (Lev K c β) β ∨ Lev K c β = β) β ?_
  intro β ih
  have hm : β ∈ {ξ | ∀ α (_ : K.lt α β), Rf K c α β → K.lt (Lev K c α) ξ} :=
    fun α hα _ => lt_of_le_lt (ih α hα) hα
  have h : ∃ ξ, ∀ α (_ : K.lt α β), Rf K c α β → K.lt (Lev K c α) ξ := ⟨β, hm⟩
  rw [Lev_eq, dif_pos h]
  exact le_of_not_lt' (K.wf.not_lt_min _ hm)

theorem Lev_spec (c : K.Idx → K.Idx → Bool) (β : K.Idx) :
    ∃ h : (∃ ξ, ∀ α (_ : K.lt α β), Rf K c α β → K.lt (Lev K c α) ξ),
      Lev K c β = K.wf.min {ξ | ∀ α (_ : K.lt α β), Rf K c α β → K.lt (Lev K c α) ξ} h := by
  have h : ∃ ξ, ∀ α (_ : K.lt α β), Rf K c α β → K.lt (Lev K c α) ξ :=
    ⟨β, fun α hα _ => lt_of_le_lt (Lev_le c α) hα⟩
  exact ⟨h, by rw [Lev_eq, dif_pos h]⟩

theorem Lev_mono (c : K.Idx → K.Idx → Bool) {α β : K.Idx} (h : Rf K c α β) :
    K.lt (Lev K c α) (Lev K c β) := by
  obtain ⟨hn, he⟩ := Lev_spec c β
  rw [he]
  have hm : ∀ α (_ : K.lt α β), Rf K c α β → K.lt (Lev K c α) (K.wf.min _ hn) :=
    K.wf.min_mem _ hn
  exact hm α (Rf_lt h) h

theorem Lev_pred (c : K.Idx → K.Idx → Bool) (β : K.Idx) :
    ∀ ξ, K.lt ξ (Lev K c β) → ∃ α, Rf K c α β ∧ Lev K c α = ξ := by
  refine K.wf.induction
    (C := fun β => ∀ ξ, K.lt ξ (Lev K c β) → ∃ α, Rf K c α β ∧ Lev K c α = ξ) β ?_
  intro β ih ξ hξ
  obtain ⟨hn, he⟩ := Lev_spec c β
  rw [he] at hξ
  have hns : ¬ ∀ α (_ : K.lt α β), Rf K c α β → K.lt (Lev K c α) ξ :=
    fun hm => K.wf.not_lt_min {ξ | ∀ α (_ : K.lt α β), Rf K c α β → K.lt (Lev K c α) ξ}
      (x := ξ) hm hξ
  push_neg at hns
  obtain ⟨α, hα, hR, hnl⟩ := hns
  rcases K.lt_trichotomy ξ (Lev K c α) with h | h | h
  · obtain ⟨γ, hγ, hl⟩ := ih α hα ξ h
    exact ⟨γ, Rf_trans c γ α β hγ hR, hl⟩
  · exact ⟨α, hR, h.symm⟩
  · exact absurd h hnl

theorem Rf_uniq (c : K.Idx → K.Idx → Bool) {a a' β : K.Idx} (h : Rf K c a β) (h' : Rf K c a' β)
    (hl : Lev K c a = Lev K c a') : a = a' := by
  rcases K.lt_trichotomy a a' with hh | hh | hh
  · have := Lev_mono c (Rf_lin c a a' β h h' hh)
    rw [hl] at this
    exact absurd this (K.lt_irrefl _)
  · exact hh
  · have := Lev_mono c (Rf_lin c a' a β h' h hh)
    rw [hl] at this
    exact absurd this (K.lt_irrefl _)

noncomputable def RTree (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) : KTree K where
  Node := K.Idx
  tlt := Rf K c
  level := Lev K c
  tlt_irrefl := fun x h => K.lt_irrefl x (Rf_lt h)
  tlt_trans := fun {x y z} h1 h2 => Rf_trans c x y z h1 h2
  level_mono := fun h => Lev_mono c h
  pred_linear := fun {x y z} h1 h2 => by
    rcases K.lt_trichotomy x y with hh | hh | hh
    · exact Or.inr (Or.inl (Rf_lin c x y z h1 h2 hh))
    · exact Or.inl hh
    · exact Or.inr (Or.inr (Rf_lin c y x z h2 h1 hh))
  pred_level := fun y α h => Lev_pred c y α h

noncomputable def RPred (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) (γ η : K.Idx) : K.Idx :=
  if h : ∃ α, Rf K c α γ ∧ Lev K c α = η then Classical.choose h else γ

theorem RPred_spec (c : K.Idx → K.Idx → Bool) {γ η : K.Idx} (h : K.lt η (Lev K c γ)) :
    Rf K c (RPred K c γ η) γ ∧ Lev K c (RPred K c γ η) = η := by
  have hh := Lev_pred c γ η h
  unfold RPred
  rw [dif_pos hh]
  exact Classical.choose_spec hh

theorem RPred_eq (c : K.Idx → K.Idx → Bool) {a γ : K.Idx} (h : Rf K c a γ) :
    RPred K c γ (Lev K c a) = a := by
  have hs := RPred_spec c (Lev_mono c h)
  exact Rf_uniq c hs.1 h hs.2

theorem R_step (c : K.Idx → K.Idx → Bool) {ξ γ γ' : K.Idx} (hγ : Lev K c γ = ξ)
    (hp : ∀ η, K.lt η ξ → RPred K c γ η = RPred K c γ' η)
    (hcol : ∀ η, K.lt η ξ → c (RPred K c γ η) γ = c (RPred K c γ' η) γ')
    (hh : K.lt γ γ') : Rf K c γ γ' := by
  rw [Rf_eq]
  refine ⟨hh, fun q _ hqγ => ?_⟩
  have hl : K.lt (Lev K c q) ξ := by
    have := Lev_mono c hqγ
    rw [hγ] at this
    exact this
  have e1 := RPred_eq c hqγ
  have := hcol _ hl
  rw [← hp _ hl, e1] at this
  exact this

theorem R_inj (c : K.Idx → K.Idx → Bool) (ξ : K.Idx) : ∀ γ γ', Lev K c γ = ξ → Lev K c γ' = ξ →
    (∀ η, K.lt η ξ → c (RPred K c γ η) γ = c (RPred K c γ' η) γ') → γ = γ' := by
  refine K.wf.induction (C := fun ξ => ∀ γ γ', Lev K c γ = ξ → Lev K c γ' = ξ →
    (∀ η, K.lt η ξ → c (RPred K c γ η) γ = c (RPred K c γ' η) γ') → γ = γ') ξ ?_
  intro ξ ih γ γ' hγ hγ' hcol
  have hp : ∀ η, K.lt η ξ → RPred K c γ η = RPred K c γ' η := by
    intro η hη
    have s1 := RPred_spec c (show K.lt η (Lev K c γ) by rw [hγ]; exact hη)
    have s2 := RPred_spec c (show K.lt η (Lev K c γ') by rw [hγ']; exact hη)
    apply ih η hη _ _ s1.2 s2.2
    intro ζ hζ
    have q1 := RPred_spec c (show K.lt ζ (Lev K c (RPred K c γ η)) by rw [s1.2]; exact hζ)
    have q2 := RPred_spec c (show K.lt ζ (Lev K c (RPred K c γ' η)) by rw [s2.2]; exact hζ)
    have r1 : RPred K c (RPred K c γ η) ζ = RPred K c γ ζ := by
      have := RPred_eq c (Rf_trans c _ _ _ q1.1 s1.1)
      rw [q1.2] at this
      exact this.symm
    have r2 : RPred K c (RPred K c γ' η) ζ = RPred K c γ' ζ := by
      have := RPred_eq c (Rf_trans c _ _ _ q2.1 s2.1)
      rw [q2.2] at this
      exact this.symm
    rw [Rf_col s1.1 q1.1, Rf_col s2.1 q2.1, r1, r2]
    exact hcol ζ (K.lt_trans hζ hη)
  rcases K.lt_trichotomy γ γ' with hh | hh | hh
  · have := Lev_mono c (R_step c hγ hp hcol hh)
    rw [hγ, hγ'] at this
    exact absurd this (K.lt_irrefl _)
  · exact hh
  · have := Lev_mono c (R_step c hγ' (fun η hη => (hp η hη).symm)
      (fun η hη => (hcol η hη).symm) hh)
    rw [hγ, hγ'] at this
    exact absurd this (K.lt_irrefl _)

theorem R_level_small (c : K.Idx → K.Idx → Bool) (hS : IsStrongLimit K) (ξ : K.Idx) :
    HasSizeLt K (fun x : (RTree K c).Node => (RTree K c).level x = ξ) := by
  obtain ⟨β, e, he⟩ := hS ξ
  refine ⟨β, fun x => e (fun η => c (RPred K c x.1 η.1) x.1 = true), ?_⟩
  intro x y hxy
  have h := he hxy
  apply Subtype.ext
  apply R_inj c ξ x.1 y.1 x.2 y.2
  intro η hη
  have h3 := congrFun h ⟨η, hη⟩
  apply bool_eq_of_iff
  exact ⟨fun hc => Eq.mp h3 hc, fun hc => Eq.mpr h3 hc⟩

theorem R_level_ne (c : K.Idx → K.Idx → Bool) (hS : IsStrongLimit K) (ξ : K.Idx) :
    ∃ x, Lev K c x = ξ := by
  by_contra hne
  push_neg at hne
  have hall : ∀ x, K.lt (Lev K c x) ξ := by
    intro x
    rcases K.lt_trichotomy (Lev K c x) ξ with h | h | h
    · exact h
    · exact absurd h (hne x)
    · obtain ⟨a, _, ha⟩ := Lev_pred c x ξ h
      exact absurd ha (hne a)
  obtain ⟨β, e, he⟩ := hS ξ
  apply K.no_inj_below β
  refine ⟨fun x => e (fun η => (K.lt η.1 (Lev K c x) ∧ c (RPred K c x η.1) x = true) ∨
    η.1 = Lev K c x), ?_⟩
  intro x y hxy
  have h := he hxy
  have hl : Lev K c x = Lev K c y := by
    have hx' : (K.lt (Lev K c x) (Lev K c y) ∧ c (RPred K c y (Lev K c x)) y = true) ∨
        Lev K c x = Lev K c y := Eq.mp (congrFun h ⟨Lev K c x, hall x⟩) (Or.inr rfl)
    have hy' : (K.lt (Lev K c y) (Lev K c x) ∧ c (RPred K c x (Lev K c y)) x = true) ∨
        Lev K c y = Lev K c x := Eq.mpr (congrFun h ⟨Lev K c y, hall y⟩) (Or.inr rfl)
    rcases hx' with hx' | hx'
    · rcases hy' with hy' | hy'
      · exact absurd (K.lt_trans hx'.1 hy'.1) (K.lt_irrefl _)
      · exact hy'.symm
    · exact hx'
  apply R_inj c (Lev K c x) x y rfl hl.symm
  intro η hη
  have h3 := congrFun h ⟨η, K.lt_trans hη (hall x)⟩
  have h2 : K.lt η (Lev K c y) := by rw [← hl]; exact hη
  have hne2 : η ≠ Lev K c y := by
    intro h4; rw [h4] at h2; exact K.lt_irrefl _ h2
  have hne1 : η ≠ Lev K c x := by
    intro h4; rw [h4] at hη; exact K.lt_irrefl _ hη
  apply bool_eq_of_iff
  constructor
  · intro hc
    have h5 : (K.lt η (Lev K c y) ∧ c (RPred K c y η) y = true) ∨ η = Lev K c y :=
      Eq.mp h3 (Or.inl ⟨hη, hc⟩)
    rcases h5 with h5 | h5
    · exact h5.2
    · exact absurd h5 hne2
  · intro hc
    have h5 : (K.lt η (Lev K c x) ∧ c (RPred K c x η) x = true) ∨ η = Lev K c x :=
      Eq.mpr h3 (Or.inl ⟨h2, hc⟩)
    rcases h5 with h5 | h5
    · exact h5.2
    · exact absurd h5 hne1

def HB (K : CardinalOrder) (c : K.Idx → K.Idx → Bool) (B : K.Idx → Prop) (b : Bool)
    (γ : K.Idx) : Prop :=
  B γ ∧ ∃ γ', B γ' ∧ Rf K c γ γ' ∧ c γ γ' = b

theorem partition_of_tp (hI : IsInaccessible K) (hT : HasTreeProperty K) :
    HasPartitionProp K := by
  intro c
  have hk : IsKappaTree K (RTree K c) := ⟨R_level_ne c hI.2.2, R_level_small c hI.2.2⟩
  obtain ⟨B, hBc, hBl⟩ := hT _ hk
  have hBc' : ∀ x y : K.Idx, B x → B y → x = y ∨ Rf K c x y ∨ Rf K c y x := hBc
  have hBl' : ∀ α : K.Idx, ∃ x : K.Idx, B x ∧ Lev K c x = α := hBl
  have succ : ∀ γ, B γ → ∃ γ', B γ' ∧ Rf K c γ γ' := by
    intro γ hγ
    obtain ⟨ξ, hξ⟩ := hI.1 (Lev K c γ)
    obtain ⟨γ', hγ', hl⟩ := hBl' ξ
    refine ⟨γ', hγ', ?_⟩
    rcases hBc' γ γ' hγ hγ' with h | h | h
    · subst h
      rw [hl] at hξ
      exact absurd hξ (K.lt_irrefl _)
    · exact h
    · have := Lev_mono c h
      rw [hl] at this
      exact absurd (K.lt_trans this hξ) (K.lt_irrefl _)
  have unbB : ∀ a, ∃ γ, B γ ∧ K.lt a γ := by
    intro a
    by_contra hcon
    push_neg at hcon
    obtain ⟨a', ha'⟩ := hI.1 a
    apply branch_not_small (RTree K c) B hBl
    refine ⟨a', fun x => ⟨x.1, lt_of_le_lt (le_of_not_lt' (hcon x.1 x.2)) ha'⟩, ?_⟩
    intro x y hxy
    apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact this
  have homog : ∀ b α β, HB K c B b α → HB K c B b β → K.lt α β → c α β = b := by
    rintro b α β ⟨hα, γ', hγ', hR', hc⟩ ⟨hβ, -⟩ hαβ
    have hRab : Rf K c α β := by
      rcases hBc' α β hα hβ with h | h | h
      · subst h; exact absurd hαβ (K.lt_irrefl _)
      · exact h
      · exact absurd (K.lt_trans hαβ (Rf_lt h)) (K.lt_irrefl _)
    rcases hBc' β γ' hβ hγ' with h | h | h
    · subst h; exact hc
    · rw [Rf_col h hRab]; exact hc
    · rw [← Rf_col h hR']; exact hc
  by_cases h1 : IsUnbounded K (HB K c B true)
  · exact ⟨HB K c B true, h1, true, homog true⟩
  by_cases h0 : IsUnbounded K (HB K c B false)
  · exact ⟨HB K c B false, h0, false, homog false⟩
  exfalso
  simp only [IsUnbounded, not_forall, not_exists, not_and] at h1 h0
  obtain ⟨a1, ha1⟩ := h1
  obtain ⟨a0, ha0⟩ := h0
  obtain ⟨m, hm1, hm0⟩ := exists_max a1 a0
  obtain ⟨γ, hγ, hmγ⟩ := unbB m
  obtain ⟨γ', hγ', hR⟩ := succ γ hγ
  cases hc : c γ γ'
  · exact ha0 γ ⟨hγ, γ', hγ', hR, hc⟩ (lt_of_le_lt hm0 hmγ)
  · exact ha1 γ ⟨hγ, γ', hγ', hR, hc⟩ (lt_of_le_lt hm1 hmγ)

theorem part3 (hI : IsInaccessible K) : IsWeaklyCompact K ↔ HasTreeProperty K :=
  ⟨fun h => tp_of_partition hI.2.1 h.2, fun h => ⟨hI, partition_of_tp hI h⟩⟩

theorem part5 (hI : IsInaccessible K) :
    ((¬ IsWeaklyCompact K ∧ NoSouslinTrees K) ↔
      ((∃ T : KTree K, IsAronszajnTree K T) ∧ NoSouslinTrees K)) := by
  rw [part3 hI]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    unfold HasTreeProperty at h1
    push_neg at h1
    obtain ⟨T, hT, hB⟩ := h1
    exact ⟨T, hT, fun ⟨B, hB'⟩ => hB B hB'⟩
  · rintro ⟨⟨T, hT, hB⟩, h2⟩
    exact ⟨fun h => hB (h T hT), h2⟩

/-! ### Clubs, stationary sets, ineffability -/

theorem club_tail {C : K.Idx → Prop} (hC : IsClub K C) (a : K.Idx) :
    IsClub K (fun β => C β ∧ K.lt a β) := by
  refine ⟨fun α => ?_, fun α hne hcl => ⟨hC.2 α hne (fun γ hγ => ?_), ?_⟩⟩
  · obtain ⟨m, hm1, hm2⟩ := exists_max α a
    obtain ⟨β, hβ, hmβ⟩ := hC.1 m
    exact ⟨β, ⟨hβ, lt_of_le_lt hm2 hmβ⟩, lt_of_le_lt hm1 hmβ⟩
  · obtain ⟨δ, ⟨hδ, -⟩, h1, h2⟩ := hcl γ hγ
    exact ⟨δ, hδ, h1, h2⟩
  · obtain ⟨γ, hγ⟩ := hne
    obtain ⟨δ, ⟨-, hδ⟩, -, h2⟩ := hcl γ hγ
    exact K.lt_trans hδ h2

theorem univ_club (hN : NoMax K) : IsClub K (fun _ => True) :=
  ⟨fun α => by obtain ⟨β, hβ⟩ := hN α; exact ⟨β, trivial, hβ⟩, fun _ _ _ => trivial⟩

theorem stat_unb (hN : NoMax K) {S : K.Idx → Prop} (hS : IsStationary K S) : IsUnbounded K S := by
  intro a
  obtain ⟨β, hβ, -, hC⟩ := hS _ (club_tail (univ_club hN) a)
  exact ⟨β, hβ, hC⟩

theorem partition_of_ineff (hN : NoMax K) (hIn : IsIneffablePair K) : HasPartitionProp K := by
  intro c
  obtain ⟨X, Y, hS⟩ := hIn (fun α γ => c γ.1 α = true) (fun α γ => c γ.1 α = true)
  have hU := stat_unb hN hS
  have key : ∀ α β, (∀ γ (_ : K.lt γ β), X γ ↔ c γ β = true) → K.lt α β →
      (c α β = true ↔ X α) := fun α β h hab => (h α hab).symm
  by_cases h1 : IsUnbounded K (fun α => (∀ γ (_ : K.lt γ α), X γ ↔ c γ α = true) ∧ X α)
  · exact ⟨_, h1, true, fun α β hα hβ hab => (key α β hβ.1 hab).2 hα.2⟩
  by_cases h0 : IsUnbounded K (fun α => (∀ γ (_ : K.lt γ α), X γ ↔ c γ α = true) ∧ ¬ X α)
  · refine ⟨_, h0, false, fun α β hα hβ hab => ?_⟩
    have := key α β hβ.1 hab
    cases hc : c α β
    · rfl
    · exact absurd (this.1 hc) hα.2
  exfalso
  simp only [IsUnbounded, not_forall, not_exists, not_and] at h1 h0
  obtain ⟨a1, ha1⟩ := h1
  obtain ⟨a0, ha0⟩ := h0
  obtain ⟨m, hm1, hm0⟩ := exists_max a1 a0
  obtain ⟨β, ⟨hβ, -⟩, hmβ⟩ := hU m
  by_cases hx : X β
  · exact ha1 β ⟨hβ, hx⟩ (lt_of_le_lt hm1 hmβ)
  · exact ha0 β ⟨hβ, hx⟩ (lt_of_le_lt hm0 hmβ)

def LimPts (K : CardinalOrder) (C : K.Idx → Prop) (α : K.Idx) : Prop :=
  (∃ γ, K.lt γ α) ∧ ∀ γ, K.lt γ α → ∃ δ, C δ ∧ K.lt γ δ ∧ K.lt δ α

theorem limpts_club (hU : IsUncountable K) {C : K.Idx → Prop} (hC : IsClub K C) :
    IsClub K (LimPts K C) := by
  refine ⟨fun a => ?_, fun α hne hcl => ⟨hne, fun γ hγ => ?_⟩⟩
  · choose nx hnx using hC.1
    let s : ℕ → K.Idx := fun n => Nat.rec (motive := fun _ => K.Idx) a (fun _ x => nx x) n
    have hs : ∀ n, K.lt (s n) (s (n+1)) ∧ C (s (n+1)) :=
      fun n => ⟨(hnx (s n)).2, (hnx (s n)).1⟩
    obtain ⟨δ0, hδ0⟩ := hU.2 s
    have hm0 : δ0 ∈ {δ | ∀ n, K.lt (s n) δ} := hδ0
    have hne : ({δ | ∀ n, K.lt (s n) δ} : Set K.Idx).Nonempty := ⟨δ0, hm0⟩
    have hβ : ∀ n, K.lt (s n) (K.wf.min _ hne) := K.wf.min_mem _ hne
    refine ⟨K.wf.min _ hne, ⟨⟨a, hβ 0⟩, fun γ hγ => ?_⟩, hβ 0⟩
    have hnot : ¬ ∀ n, K.lt (s n) γ := fun h => K.wf.not_lt_min {δ | ∀ n, K.lt (s n) δ} (x := γ) h hγ
    push_neg at hnot
    obtain ⟨n, hn⟩ := hnot
    exact ⟨s (n+1), (hs n).2, lt_of_le_lt (le_of_not_lt' hn) (hs n).1, hβ (n+1)⟩
  · obtain ⟨δ, hδ, h1, h2⟩ := hcl γ hγ
    obtain ⟨δ', hδ', h1', h2'⟩ := hδ.2 γ h1
    exact ⟨δ', hδ', h1', K.lt_trans h2' h2⟩

abbrev PairT (K : CardinalOrder) (α : K.Idx) : Type :=
  ({γ // K.lt γ α} → Prop) × ({γ // K.lt γ α} → Prop)

def ClubBelow (K : CardinalOrder) (α : K.Idx) (C : {γ // K.lt γ α} → Prop) : Prop :=
  (∀ γ (_ : K.lt γ α), ∃ δ, ∃ hδ : K.lt δ α, C ⟨δ, hδ⟩ ∧ K.lt γ δ) ∧
  (∀ β (hβ : K.lt β α), (∃ γ, K.lt γ β) →
    (∀ γ, K.lt γ β → ∃ δ, ∃ hδ : K.lt δ α, C ⟨δ, hδ⟩ ∧ K.lt γ δ ∧ K.lt δ β) → C ⟨β, hβ⟩)

def Cand (K : CardinalOrder) (α : K.Idx) (prev : ∀ β, K.lt β α → PairT K β)
    (p : PairT K α) : Prop :=
  ClubBelow K α p.2 ∧ ∀ β (hβ : K.lt β α), p.2 ⟨β, hβ⟩ →
    ∃ γ, ∃ hγ : K.lt γ β, ¬ (p.1 ⟨γ, K.lt_trans hγ hβ⟩ ↔ (prev β hβ).1 ⟨γ, hγ⟩)

noncomputable def DSeq (K : CardinalOrder) : ∀ α, PairT K α :=
  K.wf.fix (C := fun α => PairT K α) (fun α rec =>
    if h : ∃ p, Cand K α rec p then Classical.choose h else (fun _ => False, fun _ => False))

theorem DSeq_eq (α : K.Idx) : DSeq K α =
    (if h : ∃ p, Cand K α (fun β _ => DSeq K β) p then Classical.choose h
    else (fun _ => False, fun _ => False)) := by
  unfold DSeq
  rw [WellFounded.fix_eq K.wf _ α]

theorem DSeq_cand (α : K.Idx) (h : ∃ p, Cand K α (fun β _ => DSeq K β) p) :
    Cand K α (fun β _ => DSeq K β) (DSeq K α) := by
  rw [DSeq_eq α, dif_pos h]
  exact Classical.choose_spec h

theorem diamond_of_ineff (hU : IsUncountable K) (hIn : IsIneffablePair K) : HasDiamond K := by
  refine ⟨fun α => (DSeq K α).1, fun X => ?_⟩
  by_contra hns
  unfold OMA.S_mo_161868.IsStationary at hns
  push_neg at hns
  obtain ⟨C, hC, hCX⟩ := hns
  have hL := limpts_club hU hC
  have hcand : ∀ α, LimPts K C α → Cand K α (fun β _ => DSeq K β) (DSeq K α) := by
    intro α hα
    apply DSeq_cand
    refine ⟨(fun γ => X γ.1, fun γ => C γ.1), ⟨fun γ hγ => ?_, fun β hβ hne hcl => ?_⟩,
      fun β hβ hCβ => ?_⟩
    · obtain ⟨δ, hδ, h1, h2⟩ := hα.2 γ hγ
      exact ⟨δ, h2, hδ, h1⟩
    · exact hC.2 β hne (fun γ hγ => by
        obtain ⟨δ, _, h1, h2, h3⟩ := hcl γ hγ
        exact ⟨δ, h1, h2, h3⟩)
    · by_contra hcon
      push_neg at hcon
      exact hCX β hcon hCβ
  obtain ⟨Y, E, hS⟩ := hIn (fun α => (DSeq K α).1) (fun α => (DSeq K α).2)
  obtain ⟨α, ⟨hYα, hEα⟩, hLα⟩ := hS _ hL
  obtain ⟨β, ⟨hYβ, hEβ⟩, hLβ, hαβ⟩ := hS _ (club_tail hL α)
  have hYα' : ∀ γ (hγ : K.lt γ α), Y γ ↔ (DSeq K α).1 ⟨γ, hγ⟩ := hYα
  have hEα' : ∀ γ (hγ : K.lt γ α), E γ ↔ (DSeq K α).2 ⟨γ, hγ⟩ := hEα
  have hYβ' : ∀ γ (hγ : K.lt γ β), Y γ ↔ (DSeq K β).1 ⟨γ, hγ⟩ := hYβ
  have hEβ' : ∀ γ (hγ : K.lt γ β), E γ ↔ (DSeq K β).2 ⟨γ, hγ⟩ := hEβ
  have cα := hcand α hLα
  have cβ := hcand β hLβ
  have hEα0 : E α := by
    refine (hEβ' α hαβ).2 (cβ.1.2 α hαβ hLα.1 (fun γ hγ => ?_))
    obtain ⟨δ, hδ, hCδ, hγδ⟩ := cα.1.1 γ hγ
    exact ⟨δ, K.lt_trans hδ hαβ, (hEβ' δ (K.lt_trans hδ hαβ)).1 ((hEα' δ hδ).2 hCδ), hγδ, hδ⟩
  obtain ⟨γ, hγ, hne⟩ := cβ.2 α hαβ ((hEβ' α hαβ).1 hEα0)
  exact hne ((hYβ' γ (K.lt_trans hγ hαβ)).symm.trans (hYα' γ hγ))

theorem part6 (hU : IsUncountable K) (hI : IsInaccessible K) (hIn : IsIneffablePair K) :
    IsWeaklyCompact K ∧ HasTreeProperty K ∧ NoSouslinTrees K ∧ HasDiamond K := by
  have hW : IsWeaklyCompact K := ⟨hI, partition_of_ineff hI.1 hIn⟩
  have hT := (part3 hI).1 hW
  exact ⟨hW, hT, part2 hT, diamond_of_ineff hU hIn⟩

end General

/-! ### The concrete cardinal ω -/

theorem nat_noMax : NoMax natCardinal := fun (n : ℕ) => ⟨(n + 1 : ℕ), show n < n + 1 from Nat.lt_succ_self n⟩

theorem nat_regular : IsRegular natCardinal := by
  intro (β : ℕ) (f : {γ : ℕ // γ < β} → ℕ)
  show ∃ δ : ℕ, ∀ γ (hγ : γ < β), f ⟨γ, hγ⟩ < δ
  let g : ℕ → ℕ := fun γ => if h : γ < β then f ⟨γ, h⟩ else 0
  refine ⟨(Finset.range β).sup g + 1, fun γ hγ => ?_⟩
  have h1 := Finset.le_sup (f := g) (Finset.mem_range.2 hγ)
  have h2 : g γ = f ⟨γ, hγ⟩ := dif_pos hγ
  omega

theorem nat_strong : IsStrongLimit natCardinal := by
  intro (α : ℕ)
  show ∃ β : ℕ, ∃ e : ({γ : ℕ // γ < α} → Prop) → {δ : ℕ // δ < β}, Function.Injective e
  have : Finite {γ : ℕ // γ < α} := Finite.of_equiv _ Fin.equivSubtype
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ({γ : ℕ // γ < α} → Prop)
  exact ⟨n, fun s => ⟨(eqv s).val, (eqv s).isLt⟩,
    fun a b h => eqv.injective (Fin.ext (congrArg Subtype.val h))⟩

theorem nat_inacc : IsInaccessible natCardinal := ⟨nat_noMax, nat_regular, nat_strong⟩

def lv (T : KTree natCardinal) (y : T.Node) : ℕ := T.level y

def NGood (T : KTree natCardinal) (t : T.Node) : Prop := ∀ m : ℕ, ∃ y, TLe T t y ∧ m ≤ lv T y

theorem nat_pigeon (T : KTree natCardinal) (hT : IsKappaTree natCardinal T) (k : ℕ)
    (Q : T.Node → Prop) (hQ : ∀ m : ℕ, ∃ y, k ≤ lv T y ∧ m ≤ lv T y ∧ Q (tpred T y k)) :
    ∃ t, lv T t = k ∧ Q t ∧ NGood T t := by
  by_contra hcon
  unfold NGood at hcon
  push_neg at hcon
  obtain ⟨δ, hδ⟩ := bound_lemma nat_regular (hT.2 k)
    (Q := fun t a => Q t → ∀ y, TLe T t y → lv T y < a) (fun t ht => by
      by_cases hq : Q t
      · obtain ⟨m, hm⟩ := hcon t ht hq
        exact ⟨m, fun _ => hm⟩
      · exact ⟨(0 : ℕ), fun h => absurd h hq⟩)
  obtain ⟨y, hky, hmy, hq⟩ := hQ δ
  have hs := tpred_spec T y k (by
    rcases Nat.lt_or_eq_of_le hky with h | h
    · exact Or.inl h
    · exact Or.inr h)
  obtain ⟨a, ha, haδ⟩ := hδ (tpred T y k) hs.2
  have h1 := ha hq y hs.1
  have haδ' : @LT.lt ℕ _ a δ := haδ
  omega

theorem nat_tp : HasTreeProperty natCardinal := by
  intro T hT
  have root := nat_pigeon T hT 0 (fun _ => True) (fun m => by
    obtain ⟨y, hy⟩ := hT.1 m
    have h : lv T y = m := hy
    exact ⟨y, Nat.zero_le _, by omega, trivial⟩)
  have step : ∀ t, NGood T t → ∃ t', lv T t' = lv T t + 1 ∧ T.tlt t t' ∧ NGood T t' := by
    intro t ht
    obtain ⟨t', h1, h2, h3⟩ := nat_pigeon T hT (lv T t + 1) (fun t' => T.tlt t t') (fun m => by
      obtain ⟨y, hty, hy⟩ := ht (max m (lv T t + 1))
      have hy1 : lv T t + 1 ≤ lv T y := le_trans (le_max_right _ _) hy
      refine ⟨y, hy1, le_trans (le_max_left _ _) hy, ?_⟩
      have hs := tpred_spec T y (lv T t + 1) (by
        rcases Nat.lt_or_eq_of_le hy1 with h | h
        · exact Or.inl h
        · exact Or.inr h)
      exact tle_lt T hty hs.1 (by rw [hs.2]; exact Nat.lt_succ_self _))
    exact ⟨t', h1, h2, h3⟩
  obtain ⟨r, hr0, -, hrg⟩ := root
  choose nxt hn1 hn2 hn3 using step
  let F : ℕ → {t // NGood T t} := fun n =>
    Nat.rec (motive := fun _ => {t // NGood T t}) ⟨r, hrg⟩ (fun _ p => ⟨nxt p.1 p.2, hn3 p.1 p.2⟩) n
  have hFl : ∀ n, lv T (F n).1 = n := by
    intro n
    induction n with
    | zero => exact hr0
    | succ n ih =>
      show lv T (nxt (F n).1 (F n).2) = n + 1
      rw [hn1, ih]
  have hFt : ∀ n, T.tlt (F n).1 (F (n+1)).1 := fun n => hn2 (F n).1 (F n).2
  have hFm : ∀ m n, m < n → T.tlt (F m).1 (F n).1 := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hmn with h | h
      · exact T.tlt_trans (ih h) (hFt n)
      · subst h; exact hFt m
  refine ⟨fun y => ∃ n, y = (F n).1, ?_, fun α => ⟨(F α).1, ⟨α, rfl⟩, hFl α⟩⟩
  rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
  rcases Nat.lt_trichotomy m n with h | h | h
  · exact Or.inr (Or.inl (hFm m n h))
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inr (hFm n m h))

theorem nat_part : HasPartitionProp natCardinal := partition_of_tp nat_inacc nat_tp

end OMA.P_mo_161868

theorem OMA.solution : type_of% @OMA.S_mo_161868.main := by
  refine ⟨fun K T h => OMA.P_mo_161868.part1 T h, fun K h => OMA.P_mo_161868.part2 h,
    fun K hI => OMA.P_mo_161868.part3 hI,
    fun K hW => OMA.P_mo_161868.part2 ((OMA.P_mo_161868.part3 hW.1).1 hW),
    fun K hI => OMA.P_mo_161868.part5 hI,
    fun K hU hI hIn => OMA.P_mo_161868.part6 hU hI hIn, ?_⟩
  exact ⟨OMA.P_mo_161868.nat_inacc, OMA.P_mo_161868.nat_tp, OMA.P_mo_161868.nat_part,
    ⟨OMA.P_mo_161868.nat_inacc, OMA.P_mo_161868.nat_part⟩,
    OMA.P_mo_161868.part2 OMA.P_mo_161868.nat_tp⟩
