import OMAStatements.S_mo_302322
import Mathlib
-- Credit: @pankajarm

namespace OMA.P302322
open OMA.S_mo_302322

section basics

theorem perm_to_list {α : Type} {l₁ l₂ : List α} (h : Perm l₁ l₂) : l₁.Perm l₂ := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact ih.cons x
  | swap x y l => exact List.Perm.swap x y l
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem list_to_perm {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) : Perm l₁ l₂ := by
  induction h with
  | nil => exact Perm.nil
  | cons x _ ih => exact Perm.cons x ih
  | swap x y l => exact Perm.swap x y l
  | trans _ _ ih₁ ih₂ => exact Perm.trans ih₁ ih₂

theorem ofList_eq_of_perm {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    MSet.ofList l₁ = MSet.ofList l₂ :=
  Quot.sound (list_to_perm h)

noncomputable def rep {α : Type} (m : MSet α) : List α := Quot.out m

theorem ofList_rep {α : Type} (m : MSet α) : MSet.ofList (rep m) = m := Quot.out_eq m

theorem map_eq_rep {α β : Type} (f : α → β) (m : MSet α) :
    MSet.map f m = MSet.ofList ((rep m).map f) := by
  conv_lhs => rw [← ofList_rep m]
  rfl

theorem sumNat_eq_rep {α : Type} (f : α → Nat) (m : MSet α) :
    MSet.sumNat f m = listSumNat f (rep m) := by
  conv_lhs => rw [← ofList_rep m]
  rfl

theorem lsn_append {α : Type} (f : α → Nat) (l₁ l₂ : List α) :
    listSumNat f (l₁ ++ l₂) = listSumNat f l₁ + listSumNat f l₂ := by
  induction l₁ with
  | nil => simp [listSumNat]
  | cons x xs ih => simp only [List.cons_append, listSumNat, ih]; omega

theorem lsn_map {α β : Type} (f : β → Nat) (g : α → β) (l : List α) :
    listSumNat f (l.map g) = listSumNat (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSumNat, ih]

theorem lsn_flatMap {α β : Type} (f : β → Nat) (g : α → List β) (l : List α) :
    listSumNat f (l.flatMap g) = listSumNat (fun a => listSumNat f (g a)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, lsn_append, listSumNat, ih]

theorem lsn_perm {α : Type} (f : α → Nat) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    listSumNat f l₁ = listSumNat f l₂ :=
  congrArg (MSet.sumNat f) (ofList_eq_of_perm h)

theorem le_lsn {α : Type} (f : α → Nat) {l : List α} {x : α} (hx : x ∈ l) :
    f x ≤ listSumNat f l := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [listSumNat]
    rcases List.mem_cons.1 hx with rfl | h
    · omega
    · have := ih h; omega

theorem concat_map_ofList {α β : Type} (g : α → List β) (l : List α) :
    MSet.concat (l.map (fun a => MSet.ofList (g a))) = MSet.ofList (l.flatMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, MSet.concat, List.flatMap_cons, ih]
    rfl

theorem card_ofList {α : Type} (l : List α) : MSet.card (MSet.ofList l) = l.length := rfl

end basics

section expo
variable {E : Type} (S : ExpSpec E)

theorem lse_append {α : Type} (f : α → E) (l₁ l₂ : List α) :
    listSumExp S f (l₁ ++ l₂) = S.add (listSumExp S f l₁) (listSumExp S f l₂) := by
  induction l₁ with
  | nil => simp [listSumExp, S.zero_add]
  | cons x xs ih => simp only [List.cons_append, listSumExp, ih, S.add_assoc]

theorem lse_map {α β : Type} (f : β → E) (g : α → β) (l : List α) :
    listSumExp S f (l.map g) = listSumExp S (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSumExp, ih]

theorem lse_flatMap {α β : Type} (f : β → E) (g : α → List β) (l : List α) :
    listSumExp S f (l.flatMap g) = listSumExp S (fun a => listSumExp S f (g a)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, lse_append, listSumExp, ih]

theorem scaleNat_add (m n : Nat) (x : E) :
    S.scaleNat (m + n) x = S.add (S.scaleNat m x) (S.scaleNat n x) := by
  induction m with
  | zero => simp [ExpSpec.scaleNat, S.zero_add]
  | succ m ih =>
    rw [Nat.add_right_comm]
    simp only [ExpSpec.scaleNat, ih, S.add_assoc]

theorem scaleNat_lsn {α : Type} (g : α → Nat) (x : E) (l : List α) :
    S.scaleNat (listSumNat g l) x = listSumExp S (fun a => S.scaleNat (g a) x) l := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp only [listSumNat, listSumExp, scaleNat_add, ih]

end expo

end OMA.P302322

namespace OMA.P302322
open OMA.S_mo_302322

section order
variable {E : Type} (S : ExpSpec E)

def Desc (l : List E) : Prop := l.Pairwise (fun a b => S.lt b a)

theorem sd_iff : ∀ l : List E, StrictlyDesc S l ↔ Desc S l
  | [] => by simp [StrictlyDesc, Desc]
  | [a] => by simp [StrictlyDesc, Desc]
  | a :: b :: rest => by
    have ih := sd_iff (b :: rest)
    unfold Desc at ih ⊢
    simp only [StrictlyDesc, ih]
    rw [List.pairwise_cons (l := b :: rest)]
    constructor
    · rintro ⟨hab, hrest⟩
      refine ⟨?_, hrest⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hab
      · exact S.lt_trans _ _ _ ((List.pairwise_cons.1 hrest).1 x hx) hab
    · rintro ⟨ha, hrest⟩
      exact ⟨ha b (List.mem_cons_self), hrest⟩

theorem insert_mem (x : E) (l : List E) (y : E) :
    y ∈ insertDescUnique S x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertDescUnique]
  | cons z zs ih =>
    simp only [insertDescUnique]
    split_ifs with h1 h2
    · subst h1; simp
    · simp
    · simp only [List.mem_cons, ih]; tauto

theorem insert_desc (x : E) (l : List E) (hl : Desc S l) : Desc S (insertDescUnique S x l) := by
  induction l with
  | nil => simp [insertDescUnique, Desc]
  | cons z zs ih =>
    unfold Desc at hl
    simp only [insertDescUnique]
    split_ifs with h1 h2
    · exact hl
    · unfold Desc
      rw [List.pairwise_cons]
      refine ⟨?_, hl⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact h2
      · exact S.lt_trans _ _ _ ((List.pairwise_cons.1 hl).1 w hw) h2
    · have hxz : S.lt x z := by
        rcases S.lt_total x z with h | h | h
        · exact h
        · exact absurd h h1
        · exact absurd h h2
      unfold Desc
      rw [List.pairwise_cons]
      refine ⟨?_, ih (List.pairwise_cons.1 hl).2⟩
      intro w hw
      rcases (insert_mem S x zs w).1 hw with rfl | hw
      · exact hxz
      · exact (List.pairwise_cons.1 hl).1 w hw

theorem distinct_mem {C : Type} (xs : List (Segment C E)) (a : E) :
    a ∈ distinctExpsDesc S xs ↔ ∃ s ∈ xs, s.center = a := by
  induction xs with
  | nil => simp [distinctExpsDesc]
  | cons s ss ih =>
    simp only [distinctExpsDesc, insert_mem, ih, List.mem_cons]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨s, Or.inl rfl, rfl⟩
      · exact ⟨t, Or.inr ht, rfl⟩
    · rintro ⟨t, rfl | ht, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t, ht, rfl⟩

theorem distinct_desc {C : Type} (xs : List (Segment C E)) : Desc S (distinctExpsDesc S xs) := by
  induction xs with
  | nil => simp [distinctExpsDesc, Desc]
  | cons s ss ih => exact insert_desc S _ _ ih

theorem desc_unique : ∀ (l₁ l₂ : List E), Desc S l₁ → Desc S l₂ → (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).2 List.mem_cons_self
  | a :: _, [], _, _, h => by simpa using (h a).1 List.mem_cons_self
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    unfold Desc at h₁ h₂
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with hab | ha
      · exact hab
      rcases List.mem_cons.1 ((h b).2 List.mem_cons_self) with hba | hb
      · exact hba.symm
      exact absurd (S.lt_trans _ _ _ (h₂.1 a ha) (h₁.1 b hb)) (S.lt_irrefl a)
    subst hab
    congr 1
    apply desc_unique t₁ t₂ h₁.2 h₂.2
    intro x
    constructor
    · intro hx
      rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with rfl | hx'
      · exact absurd (h₁.1 x hx) (S.lt_irrefl x)
      · exact hx'
    · intro hx
      rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with rfl | hx'
      · exact absurd (h₂.1 x hx) (S.lt_irrefl x)
      · exact hx'

theorem desc_nodup {l : List E} (h : Desc S l) : l.Nodup :=
  List.Pairwise.imp (fun {a b} hab heq => by subst heq; exact S.lt_irrefl a hab) h

end order

section coarsen
variable {E : Type} (S : ExpSpec E)

theorem coarsen_all : ∀ (xs : List (Nat × E)), (∀ p ∈ xs, 0 < p.1) →
    WeaklyDesc S (xs.map Prod.snd) →
      (∀ p ∈ coarsenByExp S xs, 0 < p.1) ∧
      listSumNat Prod.fst (coarsenByExp S xs) = listSumNat Prod.fst xs ∧
      StrictlyDesc S ((coarsenByExp S xs).map Prod.snd) ∧
      (coarsenByExp S xs).length ≤ xs.length ∧
      ((coarsenByExp S xs).map Prod.snd).head? = (xs.map Prod.snd).head?
  | [], _, _ => by simp [coarsenByExp, listSumNat, StrictlyDesc]
  | (m, a) :: rest, hpos, hwd => by
    have hwd' : WeaklyDesc S (rest.map Prod.snd) := by
      cases rest with
      | nil => simp [WeaklyDesc]
      | cons q rest' => exact hwd.2
    obtain ⟨ip, isum, isd, ilen, ihead⟩ :=
      coarsen_all rest (fun p hp => hpos p (List.mem_cons_of_mem _ hp)) hwd'
    have hm : 0 < m := hpos (m, a) List.mem_cons_self
    simp only [coarsenByExp]
    generalize coarsenByExp S rest = c at ip isum isd ilen ihead
    cases c with
    | nil =>
      have h0 : listSumNat Prod.fst rest = 0 := by rw [← isum]; rfl
      simp [listSumNat, h0, StrictlyDesc, hm]
    | cons q tail =>
      obtain ⟨n, b⟩ := q
      cases rest with
      | nil => simp at ihead
      | cons r rest' =>
        obtain ⟨k, b'⟩ := r
        simp only [List.map_cons, List.head?_cons, Option.some.injEq] at ihead
        subst ihead
        have hba : S.lt b a ∨ b = a := hwd.1
        simp only [listSumNat] at isum
        simp only [List.length_cons] at ilen
        dsimp only
        split_ifs with hab
        · subst hab
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · simp; omega
            · exact ip p (List.mem_cons_of_mem _ hp)
          · simp only [listSumNat]; omega
          · simpa using isd
          · simp; omega
          · simp
        · have hlt : S.lt b a := hba.resolve_right (fun h => hab h.symm)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · exact hm
            · exact ip p hp
          · simp only [listSumNat] at isum ⊢; omega
          · simp only [List.map_cons] at isd ⊢
            exact ⟨hlt, isd⟩
          · simp; omega
          · simp

end coarsen

end OMA.P302322

namespace OMA.P302322
open OMA.S_mo_302322

theorem part1 : ∀ (C E : Type) (S : ExpSpec E) (s : EndpointSeg C E S),
      segmentToEndpoint S (endpointToSegment S s) = s ∧
      S.add (endpointToSegment S s).center (endpointToSegment S s).center =
        S.add s.startExp s.endExp := by
  intro C E S s
  obtain ⟨c, x, y, k, hy⟩ := s
  subst hy
  have h2 : S.half (2 * (k : Int)) = S.add (S.half (k : Int)) (S.half (k : Int)) := by
    rw [← S.half_add]; congr 1; omega
  constructor
  · simp only [segmentToEndpoint, endpointToSegment, EndpointSeg.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · rw [S.add_assoc, S.add_neg, S.add_zero]
    · rw [S.add_assoc, h2]; exact ⟨rfl, trivial⟩
  · simp only [endpointToSegment]
    rw [h2, S.add_assoc, ← S.add_assoc (S.half (k : Int)) x,
      S.add_comm (S.half (k : Int)) x, S.add_assoc]

theorem part2 : ∀ (C E : Type) (S : ExpSpec E) (s : Segment C E),
      endpointToSegment S (segmentToEndpoint S s) = s := by
  intro C E S s
  obtain ⟨⟨c, k⟩, e⟩ := s
  simp only [segmentToEndpoint, endpointToSegment, Segment.mk.injEq, true_and]
  rw [S.add_assoc, S.add_comm (S.neg _), S.add_neg, S.add_zero]

theorem lsn_replicate {α : Type} (f : α → Nat) (n : Nat) (c : α) :
    listSumNat f (List.replicate n c) = n * f c := by
  induction n with
  | zero => simp [listSumNat]
  | succ n ih => simp only [List.replicate_succ, listSumNat, ih]; ring

def blockSt (n : Nat) : LanglandsBlock Unit Int :=
  { blockDeg := n, tempered := MSet.ofList [{ cusp := (), steps := n - 1 }], exp := 0 }

def blockPs (n : Nat) : LanglandsBlock Unit Int :=
  { blockDeg := n, tempered := MSet.ofList (List.replicate n { cusp := (), steps := 0 }), exp := 0 }

theorem validSt (n : Nat) (hn : 2 ≤ n) :
    ValidLanglands unitCuspSpec halfIntExpSpec n [blockSt n] where
  pos_deg := by intro b hb; simp only [List.mem_singleton] at hb; subst hb; simp [blockSt]; omega
  deg_match := by
    intro b hb; simp only [List.mem_singleton] at hb; subst hb
    show 1 * (n - 1 + 1) + 0 = n
    omega
  total_deg := by show n + 0 = n; rfl
  strict_exp := trivial

theorem validPs (n : Nat) (hn : 2 ≤ n) :
    ValidLanglands unitCuspSpec halfIntExpSpec n [blockPs n] where
  pos_deg := by intro b hb; simp only [List.mem_singleton] at hb; subst hb; simp [blockPs]; omega
  deg_match := by
    intro b hb; simp only [List.mem_singleton] at hb; subst hb
    show listSumNat _ (List.replicate n _) = n
    rw [lsn_replicate]
    show n * (1 * (0 + 1)) = n
    ring
  total_deg := by show n + 0 = n; rfl
  strict_exp := trivial

theorem part5 : ∀ (n : Nat), 2 ≤ n →
      ∃ (L_st L_ps : LanglandsDatum unitCuspSpec halfIntExpSpec n),
        langlandsToBZRaw L_st.1 = steinbergBZRaw n ∧
        langlandsToBZRaw L_ps.1 = principalBZRaw n ∧
        langlandsParabolic L_st = [n] ∧
        langlandsParabolic L_ps = [n] ∧
        langlandsExps L_st = [0] ∧
        langlandsExps L_ps = [0] ∧
        MSet.card (langlandsRefinedPartition L_st) = 1 ∧
        MSet.card (langlandsRefinedPartition L_ps) = n ∧
        L_st ≠ L_ps := by
  intro n hn
  have hcs : MSet.card (langlandsRefinedPartition
      (⟨[blockSt n], validSt n hn⟩ : LanglandsDatum unitCuspSpec halfIntExpSpec n)) = 1 := rfl
  have hcp : MSet.card (langlandsRefinedPartition
      (⟨[blockPs n], validPs n hn⟩ : LanglandsDatum unitCuspSpec halfIntExpSpec n)) = n := by
    show (List.map _ (List.replicate n _) ++ []).length = n
    simp
  refine ⟨⟨[blockSt n], validSt n hn⟩, ⟨[blockPs n], validPs n hn⟩, rfl, ?_, rfl, rfl, rfl, rfl,
    hcs, hcp, ?_⟩
  · show MSet.ofList (List.map _ (List.replicate n _) ++ []) = MSet.ofList _
    simp [List.map_replicate, blockPs]
  · intro h
    have := hcs.symm.trans ((congrArg (fun L => MSet.card (langlandsRefinedPartition L)) h).trans hcp)
    omega

end OMA.P302322

namespace OMA.P302322
open OMA.S_mo_302322

section bij
variable {C E : Type} (CS : CuspSpec C) (S : ExpSpec E)

theorem lsn_congr {α : Type} {f g : α → Nat} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    listSumNat f l = listSumNat g l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [listSumNat]
    rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem lse_congr {α : Type} {f g : α → E} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    listSumExp S f l = listSumExp S g l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [listSumExp]
    rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

def fil (a : E) (xs : List (Segment C E)) : List (Segment C E) :=
  letI := S.decEq
  xs.filter (fun s => decide (s.center = a))

theorem mem_fil {a : E} {xs : List (Segment C E)} {s : Segment C E} :
    s ∈ fil S a xs ↔ s ∈ xs ∧ s.center = a := by
  simp [fil]

theorem perm_flat : ∀ (D : List E), D.Nodup → ∀ (xs : List (Segment C E)),
    (∀ s ∈ xs, s.center ∈ D) → (D.flatMap (fun a => fil S a xs)).Perm xs
  | [], _, xs, h => by
    have : xs = [] := List.eq_nil_iff_forall_not_mem.2 (fun s hs => by simpa using h s hs)
    subst this; exact List.Perm.nil
  | a :: D', hnd, xs, h => by
    let _ := S.decEq
    rw [List.nodup_cons] at hnd
    let ys := xs.filter (fun s => !decide (s.center = a))
    have hys : ∀ a' ∈ D', fil S a' xs = fil S a' ys := by
      intro a' ha'
      unfold fil
      simp only [ys, List.filter_filter]
      apply List.filter_congr
      intro s _
      by_cases hs : s.center = a'
      · have : s.center ≠ a := fun h' => hnd.1 (h' ▸ hs ▸ ha')
        subst hs
        simp [this]
      · simp [hs]
    have hcongr : D'.flatMap (fun a' => fil S a' xs) = D'.flatMap (fun a' => fil S a' ys) := by
      apply List.flatMap_congr
      exact hys
    rw [List.flatMap_cons, hcongr]
    have ih := perm_flat D' hnd.2 ys (by
      intro s hs
      simp only [ys, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hs
      rcases List.mem_cons.1 (h s hs.1) with h' | h'
      · exact absurd h' hs.2
      · exact h')
    refine (List.Perm.append_left _ ih).trans ?_
    exact List.filter_append_perm _ xs

noncomputable def segsOf (b : LanglandsBlock C E) : List (Segment C E) :=
  (rep b.tempered).map (fun c => ({ core := c, center := b.exp } : Segment C E))

theorem center_of_mem_segsOf {b : LanglandsBlock C E} {s : Segment C E} (hs : s ∈ segsOf b) :
    s.center = b.exp := by
  simp only [segsOf, List.mem_map] at hs
  obtain ⟨c, _, rfl⟩ := hs
  rfl

theorem raw_eq (blocks : List (LanglandsBlock C E)) :
    langlandsToBZRaw blocks = MSet.ofList (blocks.flatMap segsOf) := by
  unfold langlandsToBZRaw
  have : (blocks.map fun b => MSet.map (fun c => ({ core := c, center := b.exp } : Segment C E))
      b.tempered) = blocks.map (fun b => MSet.ofList (segsOf b)) := by
    congr 1; funext b; exact map_eq_rep _ _
  rw [this]
  exact concat_map_ofList _ _

theorem fil_flat : ∀ (blocks : List (LanglandsBlock C E)),
    blocks.Pairwise (fun b₁ b₂ => b₁.exp ≠ b₂.exp) →
    ∀ b ∈ blocks, fil S b.exp (blocks.flatMap segsOf) = segsOf b
  | [], _, b, hb => by simp at hb
  | b₀ :: rest, hpw, b, hb => by
    rw [List.pairwise_cons] at hpw
    rw [List.flatMap_cons]
    unfold fil
    rw [List.filter_append]
    rcases List.mem_cons.1 hb with rfl | hb'
    · rw [List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
      · intro s hs
        simp only [List.mem_flatMap] at hs
        obtain ⟨b', hb', hs⟩ := hs
        rw [center_of_mem_segsOf hs]
        simpa using (hpw.1 b' hb').symm
      · intro s hs
        rw [center_of_mem_segsOf hs]
        simp
    · rw [List.filter_eq_nil_iff.2, List.nil_append]
      · exact fil_flat rest hpw.2 b hb'
      · intro s hs
        rw [center_of_mem_segsOf hs]
        simpa using hpw.1 b hb'

variable {CS S}

theorem rep_ne_nil {n : Nat} {blocks : List (LanglandsBlock C E)} (hv : ValidLanglands CS S n blocks)
    {b : LanglandsBlock C E} (hb : b ∈ blocks) : rep b.tempered ≠ [] := by
  intro h
  have h1 := hv.deg_match b hb
  have h2 := hv.pos_deg b hb
  unfold temperedDeg at h1
  rw [sumNat_eq_rep, h] at h1
  simp only [listSumNat] at h1
  omega

theorem dist_eq {n : Nat} {blocks : List (LanglandsBlock C E)}
    (hv : ValidLanglands CS S n blocks) :
    distinctExpsDesc S (blocks.flatMap segsOf) = blocks.map LanglandsBlock.exp := by
  apply desc_unique S _ _ (distinct_desc S _) ((sd_iff S _).1 hv.strict_exp)
  intro a
  rw [distinct_mem]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [List.mem_flatMap] at hs
    obtain ⟨b, hb, hs⟩ := hs
    rw [center_of_mem_segsOf hs]
    exact List.mem_map_of_mem hb
  · intro ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (rep_ne_nil hv hb)
    refine ⟨{ core := c, center := b.exp }, ?_, rfl⟩
    simp only [List.mem_flatMap]
    exact ⟨b, hb, List.mem_map_of_mem hc⟩

theorem exps_pairwise {n : Nat} {blocks : List (LanglandsBlock C E)}
    (hv : ValidLanglands CS S n blocks) :
    blocks.Pairwise (fun b₁ b₂ => b₁.exp ≠ b₂.exp) := by
  have h := (sd_iff S _).1 hv.strict_exp
  unfold Desc at h
  rw [List.pairwise_map] at h
  exact h.imp (fun {b₁ b₂} hlt heq => by rw [heq] at hlt; exact S.lt_irrefl _ hlt)

theorem LtoBZtoL {n : Nat} {blocks : List (LanglandsBlock C E)}
    (hv : ValidLanglands CS S n blocks) :
    bzListToLanglandsBlocks CS S (blocks.flatMap segsOf) = blocks := by
  unfold bzListToLanglandsBlocks
  rw [dist_eq hv, List.map_map]
  conv_rhs => rw [← List.map_id blocks]
  apply List.map_congr_left
  intro b hb
  have hl : levelSetTemperedList S b.exp (blocks.flatMap segsOf) = rep b.tempered := by
    show (fil S b.exp (blocks.flatMap segsOf)).map Segment.core = rep b.tempered
    rw [fil_flat S blocks (exps_pairwise hv) b hb]
    unfold segsOf
    rw [List.map_map]
    exact List.map_id _
  have hd := hv.deg_match b hb
  unfold temperedDeg at hd
  rw [sumNat_eq_rep] at hd
  simp only [Function.comp_apply, hl, id]
  obtain ⟨d, τ, e⟩ := b
  simp only [LanglandsBlock.mk.injEq, and_true]
  exact ⟨hd, ofList_rep τ⟩

theorem BZtoLtoBZ (xs : List (Segment C E)) :
    langlandsToBZRaw (bzListToLanglandsBlocks CS S xs) = MSet.ofList xs := by
  unfold langlandsToBZRaw bzListToLanglandsBlocks
  rw [List.map_map]
  have : ∀ a, MSet.map (fun c => ({ core := c, center := a } : Segment C E))
      (MSet.ofList (levelSetTemperedList S a xs)) = MSet.ofList (fil S a xs) := by
    intro a
    show MSet.ofList (((fil S a xs).map Segment.core).map _) = _
    congr 1
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (fil S a xs)]
    apply List.map_congr_left
    intro s hs
    have := ((mem_fil S).1 hs).2
    obtain ⟨c, e⟩ := s
    simp only at this
    subst this
    rfl
  have h2 : ((distinctExpsDesc S xs).map ((fun b : LanglandsBlock C E =>
      MSet.map (fun c => ({ core := c, center := b.exp } : Segment C E)) b.tempered) ∘
      fun a => (let cs := levelSetTemperedList S a xs
        { blockDeg := listSumNat (CenteredSeg.segDeg CS) cs, tempered := MSet.ofList cs,
          exp := a } : LanglandsBlock C E))) =
      (distinctExpsDesc S xs).map (fun a => MSet.ofList (fil S a xs)) := by
    apply List.map_congr_left
    intro a _
    exact this a
  rw [h2, concat_map_ofList]
  apply ofList_eq_of_perm
  apply perm_flat S _ (desc_nodup S (distinct_desc S xs))
  intro s hs
  exact (distinct_mem S xs _).2 ⟨s, hs, rfl⟩

theorem perm_inv {xs ys : List (Segment C E)} (h : xs.Perm ys) :
    bzListToLanglandsBlocks CS S xs = bzListToLanglandsBlocks CS S ys := by
  have hd : distinctExpsDesc S xs = distinctExpsDesc S ys := by
    apply desc_unique S _ _ (distinct_desc S _) (distinct_desc S _)
    intro a
    rw [distinct_mem, distinct_mem]
    constructor
    · rintro ⟨s, hs, hc⟩; exact ⟨s, h.subset hs, hc⟩
    · rintro ⟨s, hs, hc⟩; exact ⟨s, h.symm.subset hs, hc⟩
  unfold bzListToLanglandsBlocks
  rw [hd]
  apply List.map_congr_left
  intro a _
  have hp : (levelSetTemperedList S a xs).Perm (levelSetTemperedList S a ys) := by
    show ((fil S a xs).map Segment.core).Perm ((fil S a ys).map Segment.core)
    unfold fil
    exact (h.filter _).map _
  simp only [LanglandsBlock.mk.injEq, and_true]
  exact ⟨lsn_perm _ hp, ofList_eq_of_perm hp⟩

theorem valid_of_list {n : Nat} (xs : List (Segment C E)) (h : bzDeg CS (MSet.ofList xs) = n) :
    ValidLanglands CS S n (bzListToLanglandsBlocks CS S xs) where
  pos_deg := by
    intro b hb
    unfold bzListToLanglandsBlocks at hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    obtain ⟨s, hs, hc⟩ := (distinct_mem S xs a).1 ha
    have hmem : s.core ∈ levelSetTemperedList S a xs := by
      show s.core ∈ (fil S a xs).map Segment.core
      exact List.mem_map_of_mem ((mem_fil S).2 ⟨hs, hc⟩)
    have h1 := le_lsn (CenteredSeg.segDeg CS) hmem
    have h2 : 0 < CenteredSeg.segDeg CS s.core := by
      unfold CenteredSeg.segDeg
      exact Nat.mul_pos (CS.deg_pos _) (Nat.succ_pos _)
    show 0 < listSumNat (CenteredSeg.segDeg CS) (levelSetTemperedList S a xs)
    omega
  deg_match := by
    intro b hb
    unfold bzListToLanglandsBlocks at hb
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hb
    rfl
  total_deg := by
    unfold bzListToLanglandsBlocks
    rw [lsn_map]
    have hx : listSumNat (Segment.segDeg CS) xs = n := h
    rw [← hx, ← lsn_perm (Segment.segDeg CS)
      (perm_flat S _ (desc_nodup S (distinct_desc S xs)) xs
        (fun s hs => (distinct_mem S xs _).2 ⟨s, hs, rfl⟩)), lsn_flatMap]
    apply lsn_congr
    intro a _
    show listSumNat (CenteredSeg.segDeg CS) ((fil S a xs).map Segment.core) = _
    rw [lsn_map]
    rfl
  strict_exp := by
    unfold bzListToLanglandsBlocks
    rw [List.map_map]
    show StrictlyDesc S ((distinctExpsDesc S xs).map id)
    rw [List.map_id, sd_iff]
    exact distinct_desc S xs

theorem deg_of_valid {n : Nat} {blocks : List (LanglandsBlock C E)}
    (hv : ValidLanglands CS S n blocks) : bzDeg CS (langlandsToBZRaw blocks) = n := by
  rw [raw_eq]
  show listSumNat (Segment.segDeg CS) (blocks.flatMap segsOf) = n
  rw [lsn_flatMap, ← hv.total_deg]
  apply lsn_congr
  intro b hb
  rw [← hv.deg_match b hb]
  unfold segsOf temperedDeg
  rw [lsn_map, sumNat_eq_rep]
  rfl

variable (CS S)

noncomputable def toLraw : MSet (Segment C E) → List (LanglandsBlock C E) :=
  Quot.lift (bzListToLanglandsBlocks CS S) (fun _ _ h => perm_inv (perm_to_list h))

theorem toLraw_valid {n : Nat} (M : BZMultisegment CS E n) : ValidLanglands CS S n (toLraw CS S M.1) := by
  obtain ⟨m, hm⟩ := M
  obtain ⟨xs, rfl⟩ := Quot.exists_rep m
  exact valid_of_list xs hm

noncomputable def toBZ (n : Nat) (L : LanglandsDatum CS S n) : BZMultisegment CS E n :=
  ⟨langlandsToBZRaw L.1, deg_of_valid L.2⟩

noncomputable def toL (n : Nat) (M : BZMultisegment CS E n) : LanglandsDatum CS S n :=
  ⟨toLraw CS S M.1, toLraw_valid CS S M⟩

end bij

theorem part3 : ∀ (C E : Type) (CS : CuspSpec C) (S : ExpSpec E) (n : Nat),
      ∃ (toBZ : LanglandsDatum CS S n → BZMultisegment CS E n)
        (toL : BZMultisegment CS E n → LanglandsDatum CS S n),
        (∀ L, (toBZ L).1 = langlandsToBZRaw L.1) ∧
        (∀ xs (h : bzDeg CS (MSet.ofList xs) = n),
          (toL ⟨MSet.ofList xs, h⟩).1 = bzListToLanglandsBlocks CS S xs) ∧
        (∀ L, toL (toBZ L) = L) ∧
        (∀ M, toBZ (toL M) = M) ∧
        (∀ L, langlandsCentralExp L = bzCentralExp CS S (toBZ L).1) ∧
        (∀ L, langlandsRefinedPartition L = bzSegmentDegrees CS (toBZ L).1) := by
  intro C E CS S n
  refine ⟨toBZ CS S n, toL CS S n, fun L => rfl, fun xs h => rfl, ?_, ?_, ?_, ?_⟩
  · rintro ⟨blocks, hv⟩
    apply Subtype.ext
    show toLraw CS S (langlandsToBZRaw blocks) = blocks
    rw [raw_eq]
    exact LtoBZtoL hv
  · rintro ⟨m, hm⟩
    apply Subtype.ext
    show langlandsToBZRaw (toLraw CS S m) = m
    obtain ⟨xs, rfl⟩ := Quot.exists_rep m
    exact BZtoLtoBZ xs
  · rintro ⟨blocks, hv⟩
    show listSumExp S _ blocks = bzCentralExp CS S (langlandsToBZRaw blocks)
    rw [raw_eq]
    show _ = listSumExp S _ (blocks.flatMap segsOf)
    rw [lse_flatMap]
    apply lse_congr
    intro b hb
    rw [← hv.deg_match b hb]
    unfold segsOf temperedDeg
    rw [lse_map, sumNat_eq_rep, scaleNat_lsn]
    rfl
  · rintro ⟨blocks, hv⟩
    show MSet.concat (blocks.map (fun b => innerPartition CS b.tempered)) =
      bzSegmentDegrees CS (langlandsToBZRaw blocks)
    rw [raw_eq]
    have : (blocks.map (fun b => innerPartition CS b.tempered)) =
        blocks.map (fun b => MSet.ofList ((rep b.tempered).map (CenteredSeg.segDeg CS))) := by
      congr 1; funext b; exact map_eq_rep _ _
    rw [this, concat_map_ofList]
    show _ = MSet.ofList ((blocks.flatMap segsOf).map (Segment.segDeg CS))
    congr 1
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro b _
    simp only [segsOf, List.map_map]
    rfl

end OMA.P302322

theorem OMA.solution : type_of% @OMA.S_mo_302322.main :=
  ⟨OMA.P302322.part1, OMA.P302322.part2, OMA.P302322.part3,
    fun _ S xs hp hw => (OMA.P302322.coarsen_all S xs hp hw).elim fun a b =>
      ⟨a, b.1, b.2.1, b.2.2.1⟩, OMA.P302322.part5⟩
