import OMAStatements.S_mo_485353
import Mathlib

namespace OMA_H_O
open Set Cardinal Order

lemma mn {P : Type} [LinearOrder P] [WellFoundedLT P] (s : Set P) (h : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, m ≤ x := by
  obtain ⟨m, hm, h2⟩ := (wellFounded_lt (α := P)).has_min s h
  exact ⟨m, hm, fun x hx => not_lt.1 (h2 x hx)⟩

structure Reg (P : Type) [LinearOrder P] [WellFoundedLT P] (κ : Cardinal.{0}) : Prop where
  inf : ℵ₀ ≤ κ
  bd : ∀ (ι : Type) (f : ι → P), #ι ≤ κ → ∃ b, ∀ t, f t < b
  sm : ∀ i : P, #(Iio i) ≤ κ

lemma cof_tt (κ : Cardinal.{0}) (h : ℵ₀ ≤ κ) : Order.cof (succ κ).ord.ToType = succ κ := by
  have h1 := (isRegular_succ h).cof_ord
  have h2 := Ordinal.cof_type (succ κ).ord.ToType
  rw [Ordinal.type_toType] at h2
  rw [← h2, h1]

lemma reg_tt (κ : Cardinal.{0}) (h : ℵ₀ ≤ κ) : Reg (succ κ).ord.ToType κ where
  inf := h
  bd := by
    intro ι f hι
    by_contra hc
    push Not at hc
    have h1 : IsCofinal (range f) := by
      intro x
      obtain ⟨t, ht⟩ := hc x
      exact ⟨f t, ⟨t, rfl⟩, ht⟩
    have h2 := Order.cof_le h1
    rw [cof_tt κ h] at h2
    have h3 : succ κ ≤ κ := h2.trans (mk_range_le.trans hι)
    exact absurd h3 (not_le.2 (lt_succ κ))
  sm := fun i => lt_succ_iff.1 (mk_Iio_toType_ord_lt i)

section
variable {P : Type} [LinearOrder P] [WellFoundedLT P] {κ : Cardinal.{0}}

lemma Reg.gt (h : Reg P κ) (x : P) : ∃ y, x < y := by
  obtain ⟨b, hb⟩ := h.bd Unit (fun _ => x) (by simpa using (one_lt_aleph0.le.trans h.inf))
  exact ⟨b, hb ()⟩

lemma Reg.ic (h : Reg P κ) (x : P) : #(Iic x) ≤ κ := by
  obtain ⟨y, hy⟩ := h.gt x
  exact (mk_le_mk_of_subset (fun z hz => lt_of_le_of_lt hz hy)).trans (h.sm y)

lemma clos (h : Reg P κ) (N : Type) [LinearOrder N] [WellFoundedLT N] [Nonempty N]
    (hN : ∀ n : N, ∃ m, n < m) (hc : #N ≤ κ) (G : P → P) (c : P) :
    ∃ i, ∃ b : N → P, StrictMono b ∧ (∀ n, b n < i) ∧ (∀ k < i, ∃ n, k < b n) ∧ c < i ∧
      ∀ k < i, G k < i := by
  have h1 : ∀ k, ∃ g, k < g ∧ ∀ k' ≤ k, G k' < g := by
    intro k
    obtain ⟨g, hg⟩ := h.bd (Iic k) (fun t => max t.1 (G t.1)) (h.ic k)
    exact ⟨g, (le_max_left _ _).trans_lt (hg ⟨k, le_refl k⟩),
      fun k' hk => (le_max_right _ _).trans_lt (hg ⟨k', hk⟩)⟩
  choose g hg1 hg2 using h1
  have h2 : ∀ (n : N) (f : Iio n → P), ∃ b, c < b ∧ ∀ t, g (f t) < b := by
    intro n f
    obtain ⟨b, hb⟩ := h.bd (Iio n) (fun t => g (f t)) ((mk_set_le _).trans hc)
    obtain ⟨b', hb'⟩ := h.gt (max b c)
    exact ⟨b', (le_max_right _ _).trans_lt hb', fun t => (hb t).trans ((le_max_left _ _).trans_lt hb')⟩
  choose B hB1 hB2 using h2
  let b : N → P := (wellFounded_lt (α := N)).fix (fun n ih => B n (fun t => ih t.1 t.2))
  have hb : ∀ n, b n = B n (fun t => b t.1) := fun n => WellFounded.fix_eq _ _ _
  have hb1 : ∀ n, c < b n := fun n => by rw [hb]; exact hB1 _ _
  have hb2 : ∀ m n, m < n → g (b m) < b n := fun m n hm => by
    rw [hb n]; exact hB2 n (fun t => b t.1) ⟨m, hm⟩
  have hne : {v | ∀ n, b n < v}.Nonempty := h.bd N b hc
  obtain ⟨i, hi, hmin⟩ := mn _ hne
  have hi2 : ∀ k < i, ∃ n, k < b n := by
    intro k hk
    have : ¬ ∀ n, b n < k := fun hh => absurd hk (not_lt.2 (hmin k hh))
    push Not at this
    obtain ⟨n, hn⟩ := this
    obtain ⟨m, hm⟩ := hN n
    exact ⟨m, hn.trans_lt ((hg1 _).trans (hb2 n m hm))⟩
  refine ⟨i, b, fun m n hm => (hg1 _).trans (hb2 m n hm), hi, hi2, ?_, ?_⟩
  · exact (hb1 (Classical.arbitrary N)).trans (hi _)
  · intro k hk
    obtain ⟨n, hn⟩ := hi2 k hk
    obtain ⟨m, hm⟩ := hN n
    exact ((hg2 _ k hn.le).trans (hb2 n m hm)).trans (hi m)

lemma clubs (h : Reg P κ) (G : P → P) (c : P) :
    ∃ U : Set P, IsClub U ∧ ∀ j ∈ U, c < j ∧ ∀ k < j, G k < j := by
  refine ⟨{j | c < j ∧ ∀ k < j, G k < j}, ⟨?_, ?_⟩, fun j hj => hj⟩
  · intro d hd hne _ a ha
    obtain ⟨j, hj⟩ := hne
    refine ⟨(hd hj).1.trans_le (ha.1 hj), fun k hk => ?_⟩
    obtain ⟨j', hj', hk'⟩ := (lt_isLUB_iff ha).1 hk
    exact ((hd hj').2 k hk').trans_le (ha.1 hj')
  · intro x
    obtain ⟨i, b, _, _, _, h1, h2⟩ := clos h ℕ (fun n => ⟨n+1, by omega⟩)
      (by simpa using h.inf) G (max c x)
    exact ⟨i, ⟨(le_max_left _ _).trans_lt h1, h2⟩, ((le_max_right _ _).trans_lt h1).le⟩

def Lad (s : ℕ → P) (δ : P) : Prop := (∀ n, s n < δ) ∧ ∀ β < δ, ∃ n, β < s n

lemma closL (h : Reg P κ) (F : List P → P) :
    ∃ δ, (∃ s, Lad s δ) ∧ ∀ l : List P, (∀ b ∈ l, b < δ) → F l < δ := by
  have h1 : ∀ k : P, ∃ g, ∀ l : List P, (∀ b ∈ l, b ≤ k) → F l < g := by
    intro k
    obtain ⟨g, hg⟩ := h.bd (List (Iic k)) (fun l => F (l.map Subtype.val))
      ((mk_list_le_max _).trans (max_le h.inf (h.ic k)))
    refine ⟨g, fun l hl => ?_⟩
    have := hg (l.attach.map (fun b => ⟨b.1, hl b.1 b.2⟩))
    simpa [List.map_map, Function.comp_def] using this
  choose g hg using h1
  obtain ⟨i, b, _, h2, h3, h4, h5⟩ := clos h ℕ (fun n => ⟨n+1, by omega⟩)
      (by simpa using h.inf) g (F [])
  refine ⟨i, ⟨b, h2, h3⟩, fun l hl => ?_⟩
  have : ∃ k < i, ∀ b ∈ l, b ≤ k := by
    clear hg
    induction l with
    | nil => exact ⟨_, h4, by simp⟩
    | cons a l ih =>
      obtain ⟨k, hk, hk'⟩ := ih (fun b hb => hl b (by simp [hb]))
      refine ⟨max a k, max_lt (hl a (by simp)) hk, ?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_max_left _ _
      · exact (hk' b hb).trans (le_max_right _ _)
  obtain ⟨k, hk, hk'⟩ := this
  exact (hg k l hk').trans (h5 k hk)

lemma guess (h : Reg P κ) (M : Type) [Nonempty M] (hM : #M ≤ κ) :
    ∃ E : P → ℕ → M, ∀ (i : M) (F : List P → P), ∃ δ, (∃ s, Lad s δ) ∧
      (∀ l : List P, (∀ b ∈ l, b < δ) → F l < δ) ∧ ∃ n, E δ n = i := by
  classical
  let η : P → ℕ → P := fun δ => if hs : ∃ s, Lad s δ then hs.choose else fun _ => δ
  have hη : ∀ δ, (∃ s, Lad s δ) → Lad (η δ) δ := by
    intro δ hs
    simp only [η, dif_pos hs]
    exact hs.choose_spec
  let V : Set P := {γ | ∀ F : List P → P, ∃ δ, (∃ s, Lad s δ) ∧
      (∀ l : List P, (∀ b ∈ l, b < δ) → F l < δ) ∧ ∃ n, η δ n = γ}
  have hV : ∀ ζ, ∃ γ ∈ V, ζ ≤ γ := by
    intro ζ
    by_contra hc
    push Not at hc
    have h1 : ∀ γ, ∃ F : List P → P, ζ ≤ γ → ∀ δ, (∃ s, Lad s δ) →
      (∀ l : List P, (∀ b ∈ l, b < δ) → F l < δ) → ∀ n, η δ n ≠ γ := by
      intro γ
      by_cases hγ : ζ ≤ γ
      · have : γ ∉ V := fun hv => absurd hγ (not_le.2 (hc γ hv))
        simp only [V, mem_setOf_eq] at this
        push Not at this
        obtain ⟨F, hF⟩ := this
        exact ⟨F, fun _ δ a b => by obtain ⟨s, hs⟩ := a; first | exact hF δ ⟨s, hs⟩ b | exact hF δ s hs b⟩
      · exact ⟨fun _ => γ, fun hh => absurd hh hγ⟩
    choose F hF using h1
    obtain ⟨δ, hδ, hcl⟩ := closL h (fun l => match l with
      | [] => ζ
      | γ :: l => F γ l)
    obtain ⟨n, hn⟩ := (hη δ hδ).2 ζ (hcl [] (by simp))
    refine hF (η δ n) hn.le δ hδ (fun l hl => ?_) n rfl
    refine hcl (η δ n :: l) ?_
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact (hη δ hδ).1 n
    · exact hl b hb
  have hVc : #M ≤ #V := by
    rcases le_total (#V) κ with hh | hh
    · obtain ⟨b, hb⟩ := h.bd V Subtype.val hh
      obtain ⟨γ, hγ, hh⟩ := hV b
      exact absurd (hb ⟨γ, hγ⟩) (not_lt.2 hh)
    · exact hM.trans hh
  obtain ⟨φ⟩ := hVc
  have hinj : Function.Injective (fun i => (φ i).1) := Subtype.val_injective.comp φ.injective
  refine ⟨fun δ n => Function.invFun (fun i => (φ i).1) (η δ n), fun i F => ?_⟩
  obtain ⟨δ, h1, h2, n, hn⟩ := (φ i).2 F
  refine ⟨δ, h1, h2, n, ?_⟩
  show Function.invFun (fun i => (φ i).1) (η δ n) = i
  rw [hn]
  exact Function.leftInverse_invFun hinj i
end

lemma rkl {S A : Type} [Nonempty A] (Q : S → Prop) (R : A → S → S → Prop)
    (h : ¬ ∃ G : Set S, G.Nonempty ∧ ∀ y ∈ G, Q y ∧ ∀ α, ∃ y' ∈ G, R α y y') :
    ∃ (rk : S → Ordinal.{0}) (α : S → A), ∀ y y', Q y → Q y' → R (α y) y y' → rk y' < rk y := by
  classical
  let B : Ordinal.{0} → S → Prop := (wellFounded_lt (α := Ordinal.{0})).fix
    (fun o ih y => ∃ α, ∀ y', Q y' → R α y y' → ∃ o', ∃ ho : o' < o, ih o' ho y')
  have hB : ∀ o y, B o y ↔ ∃ α, ∀ y', Q y' → R α y y' → ∃ o', ∃ _ : o' < o, B o' y' := by
    intro o y
    have : B o = _ := WellFounded.fix_eq _ _ _
    rw [this]
  have hall : ∀ y, Q y → ∃ o, B o y := by
    by_contra hc
    push Not at hc
    obtain ⟨y0, hy0, hy0'⟩ := hc
    refine h ⟨{y | Q y ∧ ∀ o, ¬ B o y}, ⟨y0, hy0, hy0'⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    refine ⟨hy, fun α => ?_⟩
    by_contra hc
    push Not at hc
    have h1 : ∀ y', ∃ o, Q y' → R α y y' → B o y' := by
      intro y'
      by_cases hh : ∃ o, B o y'
      · exact ⟨hh.choose, fun _ _ => hh.choose_spec⟩
      · refine ⟨0, fun hq hr => absurd hr (hc y' ⟨hq, fun o ho => hh ⟨o, ho⟩⟩)⟩
    choose f hf using h1
    refine hy' (⨆ y', succ (f y')) ((hB _ _).2 ⟨α, fun y' hq hr => ⟨f y', ?_, hf y' hq hr⟩⟩)
    exact (lt_succ _).trans_le (le_ciSup (f := fun y' => succ (f y')) (Ordinal.bddAbove_range _) y')
  let rk : S → Ordinal.{0} := fun y => sInf {o | B o y}
  have h2 : ∀ y, ∃ α, Q y → ∀ y', Q y' → R α y y' → rk y' < rk y := by
    intro y
    by_cases hy : Q y
    · have : B (rk y) y := csInf_mem (s := {o | B o y}) (hall y hy)
      obtain ⟨α, hα⟩ := (hB _ _).1 this
      refine ⟨α, fun _ y' hq hr => ?_⟩
      obtain ⟨o', ho, hb⟩ := hα y' hq hr
      exact lt_of_le_of_lt (csInf_le' (s := {o | B o y'}) hb) ho
    · exact ⟨Classical.arbitrary A, fun hh => absurd hh hy⟩
  choose α hα using h2
  exact ⟨rk, α, fun y y' a b c => hα y a y' b c⟩

section
variable {M Λ : Type} [LinearOrder M] [WellFoundedLT M] [LinearOrder Λ] [WellFoundedLT Λ]
  {κ : Cardinal.{0}}

def Cl {X : Type} (op : ℕ → X → X → X) (x : Set X) : Prop :=
  ∀ n, ∀ p ∈ x, ∀ q ∈ x, op n p q ∈ x

def Unc (i : M) : Prop := ∀ s : ℕ → M, (∀ n, s n < i) → ∃ m < i, ∀ n, s n < m

def Tr (x : Set (M ⊕ Λ)) (i : M) : Prop := ∀ m, Sum.inl m ∈ x ↔ m < i

structure Ps (E : Λ → ℕ → M) (e : Λ → Λ → M) (x : Set (M ⊕ Λ)) : Prop where
  p1 : ∀ δ n, Sum.inr δ ∈ x → Sum.inl (E δ n) ∈ x
  p2 : ∀ β γ, Sum.inr β ∈ x → Sum.inr γ ∈ x → Sum.inl (e β γ) ∈ x
  p3 : ∀ β γ, Sum.inr β ∈ x → γ < β → Sum.inl (e β γ) ∈ x → Sum.inr γ ∈ x
  p4 : ∀ β m u, Sum.inr β ∈ x → Sum.inl m ∈ x → (∀ γ < β, e β γ < m → γ < u) →
    (∀ v, (∀ γ < β, e β γ < m → γ < v) → u ≤ v) → Sum.inr u ∈ x

def SS (op : ℕ → (M ⊕ Λ) → (M ⊕ Λ) → (M ⊕ Λ)) (E : Λ → ℕ → M) (x : Set (M ⊕ Λ)) : Prop :=
  Cl op x ∧ ∃ i δ, Tr x i ∧ Unc i ∧ (∃ s, Lad s δ) ∧ (∀ β, Sum.inr β ∈ x → β < δ) ∧
    (∀ β < δ, ∃ γ, Sum.inr γ ∈ x ∧ β < γ) ∧ ∃ n, E δ n = i

lemma ops (E : Λ → ℕ → M) (e : Λ → Λ → M)
    (he : ∀ β γ γ', γ < β → γ' < β → e β γ = e β γ' → γ = γ') :
    ∃ op : ℕ → (M ⊕ Λ) → (M ⊕ Λ) → (M ⊕ Λ), ∀ x, Cl op x → Ps E e x := by
  classical
  have hf : ∀ β m, ∃ g, ∀ γ < β, e β γ = m → γ = g := by
    intro β m
    by_cases hh : ∃ γ < β, e β γ = m
    · obtain ⟨g, hg, hg'⟩ := hh
      exact ⟨g, fun γ h1 h2 => he β γ g h1 hg (h2.trans hg'.symm)⟩
    · exact ⟨β, fun γ h1 h2 => absurd ⟨γ, h1, h2⟩ hh⟩
  choose f hf using hf
  have hu : ∀ β m, ∃ u, ∀ u', (∀ γ < β, e β γ < m → γ < u') →
    (∀ v, (∀ γ < β, e β γ < m → γ < v) → u' ≤ v) → u' = u := by
    intro β m
    by_cases hh : ∃ u', (∀ γ < β, e β γ < m → γ < u') ∧
      (∀ v, (∀ γ < β, e β γ < m → γ < v) → u' ≤ v)
    · obtain ⟨g, hg, hg'⟩ := hh
      exact ⟨g, fun γ h1 h2 => le_antisymm (h2 g hg) (hg' γ h1)⟩
    · exact ⟨β, fun γ h1 h2 => absurd ⟨γ, h1, h2⟩ hh⟩
  choose u hu using hu
  refine ⟨fun n p q => match n, p, q with
    | 0, Sum.inr β, Sum.inr γ => Sum.inl (e β γ)
    | 1, Sum.inr β, Sum.inl m => Sum.inr (f β m)
    | 2, Sum.inr β, Sum.inl m => Sum.inr (u β m)
    | (n+3), Sum.inr δ, _ => Sum.inl (E δ n)
    | _, p, _ => p, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro δ n h; exact hx (n+3) _ h _ h
  · intro β γ h h'; exact hx 0 _ h _ h'
  · intro β γ h h1 h2
    have := hx 1 _ h _ h2
    rw [hf β _ γ h1 rfl]; exact this
  · intro β m v h h1 h2 h3
    have := hx 2 _ h _ h1
    rw [hu β m v h2 h3]; exact this

lemma nonrefl (hM : Reg M κ) (op : ℕ → (M ⊕ Λ) → (M ⊕ Λ) → (M ⊕ Λ)) (E : Λ → ℕ → M)
    (e : Λ → Λ → M) (he : ∀ β γ γ', γ < β → γ' < β → e β γ = e β γ' → γ = γ')
    (hop : ∀ x, Cl op x → Ps E e x) (a : M → Set (M ⊕ Λ)) (ha : StrictMono a)
    (hs : ∀ i, #(a i) ≤ κ)
    (hc : ∀ i, (Iio i).Nonempty → (∀ j < i, ∃ k < i, j < k) → a i = ⋃ j : Iio i, a j.val) :
    ∃ U : Set M, IsClub U ∧ ∀ j ∈ U, ¬ SS op E (a j) := by
  classical
  by_contra H
  push Not at H
  have hinf : ℵ₀ ≤ κ := hM.inf
  haveI : Nonempty M := ⟨(hM.bd Empty Empty.elim (by simp)).choose⟩
  have hJ : ∀ c, ∃ j, c < j ∧ SS op E (a j) := by
    intro c
    obtain ⟨U, hU, hU'⟩ := clubs hM id c
    obtain ⟨j, hj, hj'⟩ := H U hU
    exact ⟨j, (hU' j hj).1, hj'⟩
  have hmo : ∀ {j k : M} {z}, j ≤ k → z ∈ a j → z ∈ a k := fun h hz => ha.monotone h hz
  have absorb : ∀ Z : Set (M ⊕ Λ), #Z ≤ κ → (∀ z ∈ Z, ∃ j, z ∈ a j) → ∃ j, Z ⊆ a j := by
    intro Z hZ hz
    choose! j hj using hz
    obtain ⟨b, hb⟩ := hM.bd Z (fun z => j z.1) hZ
    exact ⟨b, fun z hz => hmo (hb ⟨z, hz⟩).le (hj z hz)⟩
  let Y : Set (M ⊕ Λ) := ⋃ j, a j
  have hY : ∀ {z j}, z ∈ a j → z ∈ Y := fun h => mem_iUnion.2 ⟨_, h⟩
  have hY' : ∀ {z}, z ∈ Y → ∃ j, z ∈ a j := fun h => mem_iUnion.1 h
  have hYc : Cl op Y := by
    intro n p hp q hq
    obtain ⟨j, hj⟩ := hY' hp
    obtain ⟨k, hk⟩ := hY' hq
    obtain ⟨l, hl, hl'⟩ := hJ (max j k)
    exact hY (hl'.1 n p (hmo ((le_max_left _ _).trans hl.le) hj) q
      (hmo ((le_max_right _ _).trans hl.le) hk))
  have hP := hop Y hYc
  by_cases hA : ∃ j0, ∀ j β, Sum.inr β ∈ a j → ∃ γ, Sum.inr γ ∈ a j0 ∧ β ≤ γ
  · obtain ⟨j0, hj0⟩ := hA
    obtain ⟨j, hj, _, i, δ, hTr, hUnc, ⟨s, hs1⟩, hδ1, hδ2, _⟩ := hJ j0
    have hYδ : ∀ β, Sum.inr β ∈ Y → β < δ := by
      intro β hβ
      obtain ⟨k, hk⟩ := hY' hβ
      obtain ⟨γ, h1, h2⟩ := hj0 k β hk
      exact h2.trans_lt (hδ1 γ (hmo hj.le h1))
    have key : ∀ c, ∃ j' > c, ∃ i', Tr (a j') i' ∧ ∃ n, E δ n = i' := by
      intro c
      obtain ⟨j', hj', _, i', δ', hTr', _, _, hδ1', hδ2', hn⟩ := hJ (max j0 c)
      have : δ' = δ := by
        apply le_antisymm
        · by_contra hh
          obtain ⟨γ, h1, h2⟩ := hδ2' δ (not_le.1 hh)
          exact absurd (hYδ γ (hY h1)) (not_lt.2 h2.le)
        · by_contra hh
          obtain ⟨γ, h1, h2⟩ := hδ2 δ' (not_le.1 hh)
          obtain ⟨γ', h3, h4⟩ := hj0 j γ h1
          have := hδ1' γ' (hmo ((le_max_left _ _).trans hj'.le) h3)
          exact absurd (h2.trans_le h4) (not_lt.2 this.le)
      subst this
      exact ⟨j', (le_max_right _ _).trans_lt hj', i', hTr', hn⟩
    obtain ⟨b, hb⟩ := hM.bd ℕ (E δ) (by simpa using hinf)
    have htr : ∀ m, Sum.inl m ∈ Y → m < b := by
      intro m hm
      obtain ⟨k, hk⟩ := hY' hm
      obtain ⟨j', hj', i', h1, n, hn⟩ := key k
      have := (h1 m).1 (hmo (le_of_lt hj') hk)
      rw [← hn] at this
      exact this.trans (hb n)
    have h1 : ∀ n, ∃ γ, Sum.inr γ ∈ a j ∧ s n < γ := fun n => hδ2 _ (hs1.1 n)
    choose g hg1 hg2 using h1
    have h2 : ∀ n, ∃ k, {z | ∃ γ, z = Sum.inr γ ∧ γ < g n ∧ z ∈ Y} ⊆ a k := by
      intro n
      apply absorb
      · refine le_trans ?_ (hM.sm b)
        have h3 : ∀ z : {z : M ⊕ Λ | ∃ γ, z = Sum.inr γ ∧ γ < g n ∧ z ∈ Y},
          ∃ γ, z.1 = Sum.inr γ ∧ γ < g n ∧ z.1 ∈ Y := fun z => z.2
        choose q hq1 hq2 hq3 using h3
        refine mk_le_of_injective (f := fun z => (⟨e (g n) (q z), htr _ (hP.p2 _ _ (hY (hg1 n))
          (by rw [← hq1]; exact hq3 z))⟩ : Iio b)) ?_
        intro z z' hz
        have := he _ _ _ (hq2 z) (hq2 z') (congrArg Subtype.val hz)
        apply Subtype.ext
        rw [hq1 z, hq1 z', this]
      · rintro z ⟨γ, _, _, h⟩; exact hY' h
    choose k hk using h2
    obtain ⟨k1, hk1⟩ := hM.bd ℕ k (by simpa using hinf)
    obtain ⟨k2, hk2⟩ := absorb (Sum.inl '' {m | Sum.inl m ∈ Y})
      (mk_image_le.trans ((mk_le_mk_of_subset htr).trans (hM.sm b)))
      (by rintro z ⟨m, hm, rfl⟩; exact hY' hm)
    obtain ⟨k3, hk3⟩ := hM.gt (max k1 k2)
    refine absurd (ha hk3) (not_lt_of_ge ?_)
    intro z hz
    rcases z with m | β
    · exact hmo (le_max_right _ _) (hk2 ⟨m, hY hz, rfl⟩)
    · obtain ⟨n, hn⟩ := hs1.2 β (hYδ β (hY hz))
      exact hmo ((hk1 n).le.trans (le_max_left _ _)) (hk n ⟨β, rfl, hn.trans (hg2 n), hY hz⟩)
  · push Not at hA
    choose jB βB hB1 hB2 using hA
    choose nx hnx using hM.gt
    have cont : ∀ j c, c < j → (∀ k < j, nx k < j) → ∀ z ∈ a j, ∃ k < j, z ∈ a k := by
      intro j c hcj hj z hz
      rw [hc j ⟨c, hcj⟩ (fun k hk => ⟨nx k, hj k hk, hnx k⟩)] at hz
      obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      exact ⟨k.1, k.2, hk⟩
    have lad : ∀ j c, c < j → (∀ k < j, nx k < j) → (∀ k < j, jB k < j) → ∀ δ s, Lad s δ →
        (∀ β, Sum.inr β ∈ a j → β < δ) → (∀ β < δ, ∃ γ, Sum.inr γ ∈ a j ∧ β < γ) →
        ∃ k : ℕ → M, (∀ n, k n < j) ∧ ∀ k' < j, ∃ n, k' < k n := by
      intro j c hcj hj hjB δ s hs1 hδ1 hδ2
      have h1 : ∀ n, ∃ k < j, ∃ γ, Sum.inr γ ∈ a k ∧ s n < γ := by
        intro n
        obtain ⟨γ, h1, h2⟩ := hδ2 _ (hs1.1 n)
        obtain ⟨k, hk, hk'⟩ := cont j c hcj hj _ h1
        exact ⟨k, hk, γ, hk', h2⟩
      choose k hk g hg1 hg2 using h1
      refine ⟨k, hk, fun k' hk' => ?_⟩
      by_contra hh
      push Not at hh
      have h2 := hδ1 _ (hmo (hjB k' hk').le (hB1 k'))
      obtain ⟨n, hn⟩ := hs1.2 _ h2
      exact absurd (hB2 k' (g n) (hmo (hh n) (hg1 n))) (not_lt.2 (hn.trans (hg2 n)).le)
    by_cases hT : ∀ b, ∃ m, b < m ∧ ∃ j, Sum.inl m ∈ a j
    · have h1 : ∀ k, ∃ m j, Sum.inl m ∈ a j ∧ ∀ m', Sum.inl m' ∈ a k → m' < m := by
        intro k
        obtain ⟨b, hb⟩ := hM.bd {m | (Sum.inl m : M ⊕ Λ) ∈ a k} Subtype.val
          ((mk_le_of_injective (f := fun m => (⟨Sum.inl m.1, m.2⟩ : a k)) (by
            intro m m' h
            exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)))).trans (hs k))
        obtain ⟨m, hm, j, hj⟩ := hT b
        exact ⟨m, j, hj, fun m' h => (hb ⟨m', h⟩).trans hm⟩
      choose mT jT hT1 hT2 using h1
      obtain ⟨c⟩ := (inferInstance : Nonempty M)
      obtain ⟨U, hU, hU'⟩ := clubs hM (fun k => max (max (jB k) (jT k)) (nx k)) c
      obtain ⟨j, hjU, _, i, δ, hTr, hUnc, ⟨s, hs1⟩, hδ1, hδ2, _⟩ := H U hU
      obtain ⟨hcj, hcl⟩ := hU' j hjU
      have c1 : ∀ k < j, nx k < j := fun k hk => (le_max_right _ _).trans_lt (hcl k hk)
      have c2 : ∀ k < j, jB k < j := fun k hk =>
        ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (hcl k hk)
      have c3 : ∀ k < j, jT k < j := fun k hk =>
        ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (hcl k hk)
      obtain ⟨k, hk, hk'⟩ := lad j c hcj c1 c2 δ s hs1 hδ1 hδ2
      obtain ⟨m, hm, hm'⟩ := hUnc (fun n => mT (k n))
        (fun n => (hTr _).1 (hmo (c3 _ (hk n)).le (hT1 (k n))))
      obtain ⟨k1, hk1, hk2⟩ := cont j c hcj c1 _ ((hTr m).2 hm)
      obtain ⟨n, hn⟩ := hk' k1 hk1
      exact absurd (hT2 (k n) m (hmo hn.le hk2)) (not_lt.2 (hm' n).le)
    · push Not at hT
      obtain ⟨b, hb⟩ := hT
      obtain ⟨j1, hj1⟩ := absorb (Sum.inl '' {m | Sum.inl m ∈ Y})
        (mk_image_le.trans ((mk_le_mk_of_subset (fun m hm => by
          obtain ⟨j, hj⟩ := hY' hm
          by_contra hh
          exact hb m (not_le.1 hh) j hj)).trans (hM.ic b)))
        (by rintro z ⟨m, hm, rfl⟩; exact hY' hm)
      obtain ⟨U, hU, hU'⟩ := clubs hM (fun k => max (jB k) (nx k)) j1
      obtain ⟨j, hjU, _, i, δ, hTr, hUnc, ⟨s, hs1⟩, hδ1, hδ2, nn, hnn⟩ := H U hU
      obtain ⟨hcj, hcl⟩ := hU' j hjU
      have tY : ∀ m, Sum.inl m ∈ Y → m < i := fun m hm =>
        (hTr m).1 (hmo hcj.le (hj1 ⟨m, hm, rfl⟩))
      have hne : {β | Sum.inr β ∈ Y ∧ δ ≤ β}.Nonempty := by
        refine ⟨βB j, hY (hB1 j), ?_⟩
        by_contra hh
        obtain ⟨γ, h1, h2⟩ := hδ2 _ (not_le.1 hh)
        exact absurd (hB2 j γ h1) (not_lt.2 h2.le)
      obtain ⟨β, ⟨hβ, hβδ⟩, hmin⟩ : ∃ β, (Sum.inr β ∈ Y ∧ δ ≤ β) ∧
          ∀ γ, Sum.inr γ ∈ Y → γ < β → γ < δ := by
        obtain ⟨β, h3, h4⟩ := mn _ hne
        refine ⟨β, h3, ?_⟩
        intro γ h1 h2
        by_contra hh
        exact absurd h2 (not_lt.2 (h4 γ ⟨h1, not_lt.1 hh⟩))
      rcases hβδ.eq_or_lt with h | h
      · subst h
        have := tY _ (hP.p1 _ nn hβ)
        rw [hnn] at this
        exact lt_irrefl _ this
      · have h1 : ∀ n, ∃ γ, Sum.inr γ ∈ a j ∧ s n < γ := fun n => hδ2 _ (hs1.1 n)
        choose g hg1 hg2 using h1
        obtain ⟨m, hm, hm'⟩ := hUnc (fun n => e β (g n))
          (fun n => tY _ (hP.p2 _ _ hβ (hY (hg1 n))))
        have hdd : δ ∈ {v | ∀ γ < β, e β γ < m → γ < v} := by
          intro γ h2 h3
          exact hmin γ (hP.p3 β γ hβ h2 (hY ((hTr _).2 (h3.trans hm)))) h2
        have hne2 : {v | ∀ γ < β, e β γ < m → γ < v}.Nonempty := ⟨δ, hdd⟩
        obtain ⟨u, hu1, hu2⟩ : ∃ u, (∀ γ < β, e β γ < m → γ < u) ∧
            ∀ v, (∀ γ < β, e β γ < m → γ < v) → u ≤ v :=
          mn _ hne2
        have hu3 : u < β := (hu2 δ hdd).trans_lt h
        have hu4 := hmin u (hP.p4 β m u hβ (hY ((hTr _).2 hm)) hu1 hu2) hu3
        obtain ⟨n, hn⟩ := hs1.2 u hu4
        have := hu1 (g n) ((hδ1 _ (hg1 n)).trans h) (hm' n)
        exact absurd (hn.trans (hg2 n)) (not_lt.2 this.le)

lemma sm_iU {X I : Type} (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ) (f : I → Set X) (hf : ∀ i, #(f i) ≤ κ) :
    #(⋃ i, f i) ≤ κ :=
  (mk_iUnion_le f).trans ((mul_le_mul' hI (ciSup_le' hf)).trans (mul_eq_self hκ).le)

lemma sm_un {X : Type} (hκ : ℵ₀ ≤ κ) {s t : Set X} (hs : #s ≤ κ) (ht : #t ≤ κ) :
    #(s ∪ t : Set X) ≤ κ :=
  (mk_union_le s t).trans ((add_le_add hs ht).trans (add_eq_self hκ).le)

lemma sm_im {X : Type} (hκ : ℵ₀ ≤ κ) (f : X → X → X) {s : Set X} (hs : #s ≤ κ) :
    #(image2 f s s) ≤ κ := by
  have : image2 f s s = range (fun p : s × s => f p.1 p.2) := by
    ext z; constructor
    · rintro ⟨p, hp, q, hq, rfl⟩; exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨_, p.1.2, _, p.2.2, rfl⟩
  rw [this]
  refine mk_range_le.trans ?_
  rw [← mul_def]
  exact (mul_le_mul' hs hs).trans (mul_eq_self hκ).le

structure Nice (op : ℕ → (M ⊕ Λ) → (M ⊕ Λ) → (M ⊕ Λ)) (C : Set (Set (M ⊕ Λ)))
    (w : M → Set (M ⊕ Λ)) : Prop where
  mem : ∀ k, w k ∈ C
  mono : Monotone w
  inl : ∀ k, Sum.inl k ∈ w k
  cl : ∀ k k', k < k' → ∀ n, ∀ p ∈ w k, ∀ q ∈ w k, op n p q ∈ w k'

lemma step (hM : Reg M κ) (op : ℕ → (M ⊕ Λ) → (M ⊕ Λ) → (M ⊕ Λ)) (C : Set (Set (M ⊕ Λ)))
    (hsz : ∀ x ∈ C, #x ≤ κ) (hun : ∀ x : Set (M ⊕ Λ), #x ≤ κ → ∃ y ∈ C, x ⊆ y)
    (w : M → Set (M ⊕ Λ)) (hw : ∀ k, #(w k) ≤ κ) (α : Λ) :
    ∃ w', Nice op C w' ∧ (∀ k, w k ⊆ w' k) ∧ ∀ k, Sum.inr α ∈ w' k := by
  classical
  have hκ := hM.inf
  have h1κ : (1 : Cardinal) ≤ κ := one_lt_aleph0.le.trans hκ
  choose! c hc1 hc2 using hun
  let D : (k : M) → (Iio k → Set (M ⊕ Λ)) → Set (M ⊕ Λ) := fun k ih =>
    ((w k ∪ {Sum.inr α}) ∪ {Sum.inl k}) ∪ ⋃ k' : Iio k, (ih k' ∪ ⋃ n, image2 (op n) (ih k') (ih k'))
  let v : M → Set (M ⊕ Λ) := (wellFounded_lt (α := M)).fix
    (fun k ih => c (D k (fun t => ih t.1 t.2)))
  have hv : ∀ k, v k = c (D k (fun t => v t.1)) := fun k => WellFounded.fix_eq _ _ _
  have hD : ∀ k, (∀ k' < k, v k' ∈ C) → #(D k (fun t => v t.1)) ≤ κ := by
    intro k ih
    refine sm_un hκ (sm_un hκ (sm_un hκ (hw k) (by simpa using h1κ)) (by simpa using h1κ)) ?_
    refine sm_iU hκ (hM.sm k) _ (fun t => ?_)
    have := hsz _ (ih t.1 t.2)
    exact sm_un hκ this (sm_iU hκ (by simpa using hκ) _ (fun n => sm_im hκ _ this))
  have hC : ∀ k, v k ∈ C := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih => rw [hv]; exact hc1 _ (hD k ih)
  have hsub : ∀ k, D k (fun t => v t.1) ⊆ v k := fun k => by
    conv_rhs => rw [hv]
    exact hc2 _ (hD k (fun k' _ => hC k'))
  refine ⟨v, ⟨hC, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k k' h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · intro z hz
      exact hsub k' (Or.inr (mem_iUnion.2 ⟨⟨k, h⟩, Or.inl hz⟩))
  · intro k; exact hsub k (Or.inl (Or.inr rfl))
  · intro k k' h n p hp q hq
    exact hsub k' (Or.inr (mem_iUnion.2 ⟨⟨k, h⟩, Or.inr (mem_iUnion.2 ⟨n, ⟨p, hp, q, hq, rfl⟩⟩)⟩))
  · intro k z hz; exact hsub k (Or.inl (Or.inl (Or.inl hz)))
  · intro k; exact hsub k (Or.inl (Or.inl (Or.inr rfl)))

lemma goodi (hM : Reg M (succ ℵ₀)) {κ' : Cardinal.{0}} (hL : Reg Λ κ') (hML : #M ≤ κ')
    [Nonempty M] [Nonempty Λ]
    (op : ℕ → (M ⊕ Λ) → (M ⊕ Λ) → (M ⊕ Λ)) (C : Set (Set (M ⊕ Λ)))
    (hsz : ∀ x ∈ C, #x ≤ succ ℵ₀) (hun : ∀ x : Set (M ⊕ Λ), #x ≤ succ ℵ₀ → ∃ y ∈ C, x ⊆ y)
    (hcl : ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Nonempty I],
      #I ≤ succ ℵ₀ → ∀ f : I → Set (M ⊕ Λ), Monotone f → (∀ i, f i ∈ C) → (⋃ i, f i) ∈ C) :
    ∃ i : M, Unc i ∧ ∃ G : Set (Set (M ⊕ Λ)), G.Nonempty ∧ ∀ y ∈ G,
      (y ∈ C ∧ Cl op y ∧ Tr y i) ∧ ∀ α : Λ, ∃ y' ∈ G, y ⊆ y' ∧ ∃ γ, α < γ ∧ Sum.inr γ ∈ y' := by
  classical
  by_contra H
  push Not at H
  have h1 : ∀ i : M, ∃ (rk : Set (M ⊕ Λ) → Ordinal.{0}) (α : Set (M ⊕ Λ) → Λ), Unc i →
      ∀ y y', (y ∈ C ∧ Cl op y ∧ Tr y i) → (y' ∈ C ∧ Cl op y' ∧ Tr y' i) →
      (y ⊆ y' ∧ ∃ γ, α y < γ ∧ Sum.inr γ ∈ y') → rk y' < rk y := by
    intro i
    by_cases hi : Unc i
    · obtain ⟨rk, α, h⟩ := rkl (S := Set (M ⊕ Λ)) (A := Λ) (fun y => y ∈ C ∧ Cl op y ∧ Tr y i)
        (fun α y y' => y ⊆ y' ∧ ∃ γ, α < γ ∧ Sum.inr γ ∈ y') (by
          rintro ⟨G, hG, hG'⟩
          obtain ⟨y, hy, h⟩ := H i hi G hG
          obtain ⟨h1, h2⟩ := hG' y hy
          obtain ⟨α, hα⟩ := h h1
          obtain ⟨y', hy', h3, γ, h4, h5⟩ := h2 α
          exact hα y' hy' h3 γ h4 h5)
      exact ⟨rk, α, fun _ => h⟩
    · exact ⟨fun _ => 0, fun _ => Classical.arbitrary _, fun h => absurd h hi⟩
  choose rk α hrk using h1
  have h2 : ∀ w : {w // Nice op C w}, ∃ w' : {w // Nice op C w}, (∀ k, w.1 k ⊆ w'.1 k) ∧
      ∃ γ, (∀ i, α i (⋃ k : Iio i, w.1 k.1) < γ) ∧ ∀ k, Sum.inr γ ∈ w'.1 k := by
    intro w
    obtain ⟨γ, hγ⟩ := hL.bd M (fun i => α i (⋃ k : Iio i, w.1 k.1)) hML
    obtain ⟨w', h1, h2, h3⟩ := step hM op C hsz hun w.1 (fun k => hsz _ (w.2.mem k)) γ
    exact ⟨⟨w', h1⟩, h2, γ, hγ, h3⟩
  choose st hst1 hst2 using h2
  obtain ⟨w0, hw0, _⟩ := step hM op C hsz hun (fun _ => ∅) (by simp) (Classical.arbitrary Λ)
  let W : ℕ → {w // Nice op C w} := fun n => Nat.rec ⟨w0, hw0⟩ (fun _ w => st w) n
  have hW : ∀ n, W (n+1) = st (W n) := fun n => rfl
  have h3 : ∀ k, ∃ g, k < g ∧ ∀ n m, Sum.inl m ∈ (W n).1 k → m < g := by
    intro k
    have : ∀ n, ∃ g, ∀ m, Sum.inl m ∈ (W n).1 k → m < g := by
      intro n
      obtain ⟨b, hb⟩ := hM.bd {m | (Sum.inl m : M ⊕ Λ) ∈ (W n).1 k} Subtype.val
          ((mk_le_of_injective (f := fun m => (⟨Sum.inl m.1, m.2⟩ : (W n).1 k)) (by
            intro m m' h
            exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)))).trans
              (hsz _ ((W n).2.mem k)))
      exact ⟨b, fun m hm => hb ⟨m, hm⟩⟩
    choose g hg using this
    obtain ⟨g', hg'⟩ := hM.bd ℕ g (by simpa using hM.inf)
    obtain ⟨g'', h''⟩ := hM.gt (max k g')
    exact ⟨g'', (le_max_left _ _).trans_lt h'', fun n m hm =>
      ((hg n m hm).trans (hg' n)).trans ((le_max_right _ _).trans_lt h'')⟩
  choose g hg1 hg2 using h3
  have hN := reg_tt ℵ₀ le_rfl
  haveI : Nonempty (succ ℵ₀ : Cardinal.{0}).ord.ToType :=
    ⟨(hN.bd Empty Empty.elim (by simp)).choose⟩
  obtain ⟨i, b, hb1, hb2, hb3, hci, hgi⟩ := clos hM (succ ℵ₀ : Cardinal.{0}).ord.ToType hN.gt
    (by rw [mk_ord_toType]) g (Classical.arbitrary M)
  have hUnc : Unc i := by
    intro s hs
    choose ν hν using fun n => hb3 (s n) (hs n)
    obtain ⟨μ, hμ⟩ := hN.bd ℕ ν (by simp)
    exact ⟨b μ, hb2 μ, fun n => (hν n).trans (hb1 (hμ n))⟩
  haveI : Nonempty (Iio i) := ⟨⟨_, hci⟩⟩
  let yy : ℕ → Set (M ⊕ Λ) := fun n => ⋃ k : Iio i, (W n).1 k.1
  have good : ∀ n, yy n ∈ C ∧ Cl op (yy n) ∧ Tr (yy n) i := by
    intro n
    have hn := (W n).2
    refine ⟨hcl (Iio i) (hM.sm i) (fun k => (W n).1 k.1) (fun k k' h => hn.mono h)
      (fun k => hn.mem _), ?_, ?_⟩
    · intro r p hp q hq
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      obtain ⟨k', hk'⟩ := mem_iUnion.1 hq
      have hm : max k.1 k'.1 < i := max_lt k.2 k'.2
      exact mem_iUnion.2 ⟨⟨g (max k.1 k'.1), hgi _ hm⟩, hn.cl _ _ (hg1 _) r p
        (hn.mono (le_max_left _ _) hk) q (hn.mono (le_max_right _ _) hk')⟩
    · intro m
      constructor
      · intro h
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact (hg2 _ n m hk).trans (hgi _ k.2)
      · intro h; exact mem_iUnion.2 ⟨⟨m, h⟩, hn.inl m⟩
  have dec : ∀ n, rk i (yy (n+1)) < rk i (yy n) := by
    intro n
    refine hrk i hUnc _ _ (good n) (good (n+1)) ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨k, hst1 (W n) k.1 hk⟩
    · obtain ⟨γ, h1, h2⟩ := hst2 (W n)
      exact ⟨γ, h1 i, mem_iUnion.2 ⟨⟨_, hci⟩, h2 _⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, rk i (yy n) = sInf (range fun n => rk i (yy n)) :=
    csInf_mem (range_nonempty (fun n => rk i (yy n)))
  have := csInf_le' (s := range fun n => rk i (yy n)) ⟨n+1, rfl⟩
  exact absurd (dec n) (not_lt.2 (hn ▸ this))

lemma statt (hM : Reg M (succ ℵ₀)) {κ' : Cardinal.{0}} (hL : Reg Λ κ') (hML : #M ≤ κ')
    (hκκ : succ ℵ₀ ≤ κ') [Nonempty M] [Nonempty Λ]
    (op : ℕ → (M ⊕ Λ) → (M ⊕ Λ) → (M ⊕ Λ)) (E : Λ → ℕ → M)
    (hE : ∀ (i : M) (F : List Λ → Λ), ∃ δ, (∃ s, Lad s δ) ∧
      (∀ l : List Λ, (∀ b ∈ l, b < δ) → F l < δ) ∧ ∃ n, E δ n = i)
    (C : Set (Set (M ⊕ Λ)))
    (hsz : ∀ x ∈ C, #x ≤ succ ℵ₀) (hun : ∀ x : Set (M ⊕ Λ), #x ≤ succ ℵ₀ → ∃ y ∈ C, x ⊆ y)
    (hcl : ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Nonempty I],
      #I ≤ succ ℵ₀ → ∀ f : I → Set (M ⊕ Λ), Monotone f → (∀ i, f i ∈ C) → (⋃ i, f i) ∈ C) :
    ∃ x ∈ C, SS op E x := by
  classical
  obtain ⟨i, hUnc, G, ⟨y0, hy0⟩, hG⟩ := goodi hM hL hML op C hsz hun hcl
  have h1 : ∀ (α : Λ) (y : G), ∃ y' : G, y.1 ⊆ y'.1 ∧ ∃ γ, α < γ ∧ Sum.inr γ ∈ y'.1 := by
    intro α y
    obtain ⟨y', h1, h2⟩ := (hG y.1 y.2).2 α
    exact ⟨⟨y', h1⟩, h2⟩
  choose nx hnx1 hnx2 using h1
  let play : List Λ → G := fun l => l.foldr nx ⟨y0, hy0⟩
  have h2 : ∀ l, ∃ b, ∀ γ, Sum.inr γ ∈ (play l).1 → γ < b := by
    intro l
    obtain ⟨b, hb⟩ := hL.bd {m | (Sum.inr m : M ⊕ Λ) ∈ (play l).1} Subtype.val
          ((mk_le_of_injective (f := fun m => (⟨Sum.inr m.1, m.2⟩ : (play l).1)) (by
            intro m m' h
            exact Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)))).trans
              ((hsz _ (hG _ (play l).2).1.1).trans hκκ))
    exact ⟨b, fun m hm => hb ⟨m, hm⟩⟩
  choose F hF using h2
  obtain ⟨δ, ⟨s, hs⟩, hδ, hn⟩ := hE i F
  let L : ℕ → List Λ := fun n => Nat.rec [] (fun n l => s n :: l) n
  have hL' : ∀ n, ∀ b ∈ L n, b < δ := by
    intro n
    induction n with
    | zero => intro b hb; simp [L] at hb
    | succ n ih =>
      intro b hb
      rcases List.mem_cons.1 (show b ∈ s n :: L n from hb) with rfl | hb
      · exact hs.1 n
      · exact ih b hb
  let y : ℕ → Set (M ⊕ Λ) := fun n => (play (L n)).1
  have hy : ∀ n, y n ⊆ y (n+1) := fun n => hnx1 (s n) (play (L n))
  have hy2 : ∀ n, ∃ γ, s n < γ ∧ Sum.inr γ ∈ y (n+1) := fun n => hnx2 (s n) (play (L n))
  have hmono : Monotone y := monotone_nat_of_le_succ hy
  have hgood : ∀ n, y n ∈ C ∧ Cl op (y n) ∧ Tr (y n) i := fun n => (hG _ (play (L n)).2).1
  refine ⟨⋃ n, y n, hcl ℕ (by simpa using hM.inf) y hmono (fun n => (hgood n).1), ?_, i, δ, ?_,
    hUnc, ⟨s, hs⟩, ?_, ?_, hn⟩
  · intro r p hp q hq
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    obtain ⟨k', hk'⟩ := mem_iUnion.1 hq
    exact mem_iUnion.2 ⟨max k k', (hgood _).2.1 r p (hmono (le_max_left _ _) hk) q
      (hmono (le_max_right _ _) hk')⟩
  · intro m
    constructor
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact ((hgood k).2.2 m).1 hk
    · intro h; exact mem_iUnion.2 ⟨0, ((hgood 0).2.2 m).2 h⟩
  · intro β h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact (hF _ β hk).trans (hδ _ (hL' k))
  · intro β h
    obtain ⟨n, hn⟩ := hs.2 β h
    obtain ⟨γ, h1, h2⟩ := hy2 n
    exact ⟨γ, mem_iUnion.2 ⟨n+1, h2⟩, hn.trans h1⟩
end

lemma injE {M Λ : Type} [Nonempty M] [LinearOrder Λ] (h : ∀ β : Λ, #(Iio β) ≤ #M) :
    ∃ e : Λ → Λ → M, ∀ β γ γ', γ < β → γ' < β → e β γ = e β γ' → γ = γ' := by
  classical
  have : ∀ β : Λ, Nonempty (Iio β ↪ M) := fun β => h β
  let φ : ∀ β : Λ, (Iio β ↪ M) := fun β => (this β).some
  refine ⟨fun β γ => if hh : γ < β then φ β ⟨γ, hh⟩ else Classical.arbitrary M, ?_⟩
  intro β γ γ' h1 h2 h3
  simp only [dif_pos h1, dif_pos h2] at h3
  exact congrArg Subtype.val ((φ β).injective h3)

end OMA_H_O

open OMA_H_O Set Cardinal Order in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485353.main) := by
  classical
  intro H
  let κ : Cardinal.{0} := succ ℵ₀
  have hκ : ℵ₀ ≤ κ := le_succ _
  have hκ' : ℵ₀ ≤ succ κ := hκ.trans (le_succ _)
  let M := (succ κ).ord.ToType
  let Λ := (succ (succ κ)).ord.ToType
  have hM : Reg M κ := reg_tt κ hκ
  have hL : Reg Λ (succ κ) := reg_tt (succ κ) hκ'
  have cM : #M = succ κ := mk_ord_toType _
  have cL : #Λ = succ (succ κ) := mk_ord_toType _
  haveI : Nonempty M := ⟨(hM.bd Empty Empty.elim (by simp)).choose⟩
  haveI : Nonempty Λ := ⟨(hL.bd Empty Empty.elim (by simp)).choose⟩
  haveI : IsRegularCardinalOrder M := ⟨by
    rw [cof_tt κ hκ, Ordinal.type_toType]⟩
  obtain ⟨E, hE⟩ := guess hL M cM.le
  obtain ⟨e, he⟩ := injE (M := M) (Λ := Λ) (fun β => (hL.sm β).trans cM.ge)
  obtain ⟨op, hop⟩ := ops E e he
  have cX : succ κ < #(M ⊕ Λ) := by
    have h1 : #Λ ≤ #(M ⊕ Λ) := mk_le_of_injective Sum.inr_injective
    rw [cL] at h1
    exact (lt_succ _).trans_le h1
  obtain ⟨C, hCA, hC⟩ := H κ hκ (M ⊕ Λ) cX M cM {x | #x = κ ∧ ¬ SS op E x} (fun x hx => hx.1) (by
    intro a ha hmono hc
    obtain ⟨U, hU, hU'⟩ := nonrefl hM op E e he hop a hmono (fun i => (ha i).le) hc
    exact ⟨U, hU, fun i hi => ⟨ha i, hU' i hi⟩⟩)
  obtain ⟨Z0, hZ0⟩ := le_mk_iff_exists_set.1 ((le_succ κ).trans cX.le)
  obtain ⟨x, hx, hS⟩ := statt hM hL cM.le (le_succ κ) op E hE C (fun x hx => (hC.size x hx).le)
    (by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hC.unbounded (x ∪ Z0) (le_antisymm (sm_un hκ hx hZ0.le)
        (hZ0.ge.trans (mk_le_mk_of_subset subset_union_right)))
      exact ⟨y, hy, subset_union_left.trans hxy⟩)
    hC.closed
  exact (hCA hx).2 hS
