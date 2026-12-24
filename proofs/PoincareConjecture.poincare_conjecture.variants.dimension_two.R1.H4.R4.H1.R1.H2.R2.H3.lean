import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2

/-!
Proof of `PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R4.H1.R1.H2.R2.H3`: any equivalence relation on surface words closed under the elementary polygon
surgery moves normalizes every valid surface word to the 2-gon or a canonical handle/crosscap/cuff word.
-/

namespace NormDev

inductive PolyEdge : Type
  | pair (lbl : ℕ) (dir : Bool)
  | free (id : ℕ)
  deriving DecidableEq

private def flipEdge : PolyEdge → PolyEdge
  | .pair l d => .pair l (!d)
  | .free id => .free id

private def revWord (W : List PolyEdge) : List PolyEdge := W.reverse.map flipEdge

private def flipLabelEdge (l₀ : ℕ) : PolyEdge → PolyEdge
  | .pair l d => if l = l₀ then .pair l (!d) else .pair l d
  | .free id => .free id

private def flipLabel (l₀ : ℕ) (W : List PolyEdge) : List PolyEdge := W.map (flipLabelEdge l₀)

private def hasLabel (l : ℕ) : PolyEdge → Bool
  | .pair l' _ => l' == l
  | .free _ => false

private def labelCount (l : ℕ) (W : List PolyEdge) : ℕ := W.countP (hasLabel l)

private def ValidWord (W : List PolyEdge) : Prop :=
  2 ≤ W.length ∧ ∀ l : ℕ, labelCount l W = 0 ∨ labelCount l W = 2

private lemma revWord_length (W : List PolyEdge) : (revWord W).length = W.length := by simp [revWord]
private lemma flipEdge_invol (e : PolyEdge) : flipEdge (flipEdge e) = e := by cases e <;> simp [flipEdge]
private lemma revWord_invol (W : List PolyEdge) : revWord (revWord W) = W := by
  simp [revWord, List.map_reverse, List.map_map, Function.comp_def, flipEdge_invol]
private lemma revWord_append (U V : List PolyEdge) : revWord (U ++ V) = revWord V ++ revWord U := by simp [revWord]
private lemma labelCount_append (l : ℕ) (U V : List PolyEdge) : labelCount l (U ++ V) = labelCount l U + labelCount l V :=
  List.countP_append
private lemma labelCount_revWord (l : ℕ) (W : List PolyEdge) : labelCount l (revWord W) = labelCount l W := by
  simp only [labelCount, revWord, List.countP_map, List.countP_reverse]
  congr 1; funext e; cases e <;> simp [flipEdge, hasLabel]
private lemma labelCount_flipLabel (l l₀ : ℕ) (W : List PolyEdge) : labelCount l (flipLabel l₀ W) = labelCount l W := by
  simp only [labelCount, flipLabel, List.countP_map]
  congr 1; funext e; cases e with
  | pair l' d => dsimp [flipLabelEdge, hasLabel]; split_ifs <;> rfl
  | free _ => rfl
private lemma labelCount_eq_zero_iff (l : ℕ) (W : List PolyEdge) :
    labelCount l W = 0 ↔ ∀ (i : Fin W.length) (d : Bool), W[i] ≠ .pair l d := by
  simp only [labelCount, List.countP_eq_zero]
  constructor
  · intro h i d heq; have := h _ (List.getElem_mem i.2); change ¬hasLabel l W[i] = true at this; rw [heq] at this; simp [hasLabel] at this
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    cases he' : W[i] with
    | pair l' d => simp only [hasLabel, beq_iff_eq]; intro hl; subst hl; exact h ⟨i, hi⟩ d he'
    | free _ => simp [hasLabel]
private lemma flipLabel_eq_self {l : ℕ} {W : List PolyEdge} (h : labelCount l W = 0) :
    flipLabel l W = W := by
  apply List.ext_getElem (by simp [flipLabel])
  intro k hk _
  have hkW : k < W.length := by simpa [flipLabel] using hk
  simp only [flipLabel, List.getElem_map]
  cases he : W[k]'hkW with
  | free _ => rfl
  | pair l' d' =>
    dsimp [flipLabelEdge]
    have hne : l' ≠ l := fun hEq => by subst hEq; exact (labelCount_eq_zero_iff l' W).mp h ⟨k, hkW⟩ d' he
    rw [if_neg hne]
private lemma split_at_label {l : ℕ} {W : List PolyEdge} (h : 1 ≤ labelCount l W) :
    ∃ U₁ U₂ d, W = U₁ ++ [.pair l d] ++ U₂ ∧ labelCount l U₁ = 0 := by
  induction W with
  | nil => simp [labelCount] at h
  | cons e rest ih =>
    cases he : e with
    | pair l' d =>
      by_cases hl : l' = l
      · subst hl; exact ⟨[], rest, d, rfl, rfl⟩
      · have hrest : 1 ≤ labelCount l rest := by
          have h0 : labelCount l (PolyEdge.pair l' d :: rest) = labelCount l rest := by simp [labelCount, hasLabel, hl]
          rw [he] at h; omega
        obtain ⟨U₁, U₂, d', hW, hU₁⟩ := ih hrest
        refine ⟨.pair l' d :: U₁, U₂, d', by simp [hW], ?_⟩
        rw [labelCount, List.countP_cons]; simp only [hasLabel, hl, beq_iff_eq, ↓reduceIte, Nat.add_zero]; exact hU₁
    | free id =>
      have hrest : 1 ≤ labelCount l rest := by
        have h0 : labelCount l (PolyEdge.free id :: rest) = labelCount l rest := by simp [labelCount, hasLabel]
        rw [he] at h; omega
      obtain ⟨U₁, U₂, d', hW, hU₁⟩ := ih hrest
      refine ⟨.free id :: U₁, U₂, d', by simp [hW], ?_⟩
      rw [labelCount, List.countP_cons]; simp only [hasLabel, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hU₁


private class PolyMoveEnv where
  rel : List PolyEdge → List PolyEdge → Prop
  refl : ∀ W, rel W W
  symm : ∀ {W₁ W₂}, rel W₁ W₂ → rel W₂ W₁
  trans : ∀ {W₁ W₂ W₃}, rel W₁ W₂ → rel W₂ W₃ → rel W₁ W₃
  rotate : ∀ U V, rel (U ++ V) (V ++ U)
  rev : ∀ W, rel W (revWord W)
  flip : ∀ l W, rel W (flipLabel l W)
  mergeFree : ∀ a b U, 1 ≤ U.length → rel (.free a :: .free b :: U) (.free a :: U)
  cancel : ∀ U c d, 1 ≤ U.length → labelCount c U = 0 → rel (U ++ [.pair c d, .pair c (!d)]) U
  cutPaste_opp : ∀ U₁ U₂ V₁ V₂ l c d,
    labelCount l U₁ = 0 → labelCount l U₂ = 0 → labelCount l V₁ = 0 → labelCount l V₂ = 0 →
    labelCount c U₁ = 0 → labelCount c U₂ = 0 → labelCount c V₁ = 0 → labelCount c V₂ = 0 → c ≠ l →
    rel ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l (!d)] ++ V₂))
      (U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁)
  cutPaste_same : ∀ U₁ U₂ V₁ V₂ l c d,
    labelCount l U₁ = 0 → labelCount l U₂ = 0 → labelCount l V₁ = 0 → labelCount l V₂ = 0 →
    labelCount c U₁ = 0 → labelCount c U₂ = 0 → labelCount c V₁ = 0 → labelCount c V₂ = 0 → c ≠ l →
    rel ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l d] ++ V₂))
      (U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂)
  freeOnly_oneCuff : ∀ W, (∀ e ∈ W, ∃ id, e = .free id) → rel W [.pair 0 true, .free 0, .pair 0 false]
  relabel : ∀ W (f : ℕ → ℕ), (∀ l₁ l₂, 1 ≤ labelCount l₁ W → 1 ≤ labelCount l₂ W → f l₁ = f l₂ → l₁ = l₂) →
    rel W (W.map fun | .pair l d => .pair (f l) d | .free _ => .free 0)


private abbrev PolyEquiv [PolyMoveEnv] (W₁ W₂ : List PolyEdge) : Prop := PolyMoveEnv.rel W₁ W₂
private lemma polyEquiv_refl [PolyMoveEnv] (W : List PolyEdge) : PolyEquiv W W := PolyMoveEnv.refl W
private lemma polyEquiv_symm [PolyMoveEnv] {W₁ W₂ : List PolyEdge} : PolyEquiv W₁ W₂ → PolyEquiv W₂ W₁ := PolyMoveEnv.symm
private lemma polyEquiv_trans [PolyMoveEnv] {W₁ W₂ W₃ : List PolyEdge} : PolyEquiv W₁ W₂ → PolyEquiv W₂ W₃ → PolyEquiv W₁ W₃ := PolyMoveEnv.trans
private lemma polyEquiv_rotate [PolyMoveEnv] (U V : List PolyEdge) : PolyEquiv (U ++ V) (V ++ U) := PolyMoveEnv.rotate U V
private lemma polyEquiv_rev [PolyMoveEnv] (W : List PolyEdge) : PolyEquiv W (revWord W) := PolyMoveEnv.rev W
private lemma polyEquiv_flip [PolyMoveEnv] (l : ℕ) (W : List PolyEdge) : PolyEquiv W (flipLabel l W) := PolyMoveEnv.flip l W
private lemma polyEquiv_mergeFree [PolyMoveEnv] (a b : ℕ) (U : List PolyEdge) (hU : 1 ≤ U.length) :
    PolyEquiv (.free a :: .free b :: U) (.free a :: U) := PolyMoveEnv.mergeFree a b U hU
private lemma polyEquiv_cancel [PolyMoveEnv] (U : List PolyEdge) (c : ℕ) (d : Bool) (hU : 1 ≤ U.length) (hcU : labelCount c U = 0) :
    PolyEquiv (U ++ [.pair c d, .pair c (!d)]) U := PolyMoveEnv.cancel U c d hU hcU
private lemma polyEquiv_cutPaste_opp [PolyMoveEnv] (U₁ U₂ V₁ V₂ : List PolyEdge) (l c : ℕ) (d : Bool)
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0)
    (hc_U₁ : labelCount c U₁ = 0) (hc_U₂ : labelCount c U₂ = 0)
    (hc_V₁ : labelCount c V₁ = 0) (hc_V₂ : labelCount c V₂ = 0) (hcl : c ≠ l) :
    PolyEquiv ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l (!d)] ++ V₂))
      (U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁) :=
  PolyMoveEnv.cutPaste_opp U₁ U₂ V₁ V₂ l c d hl_U₁ hl_U₂ hl_V₁ hl_V₂ hc_U₁ hc_U₂ hc_V₁ hc_V₂ hcl
private lemma polyEquiv_cutPaste_same [PolyMoveEnv] (U₁ U₂ V₁ V₂ : List PolyEdge) (l c : ℕ) (d : Bool)
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0)
    (hc_U₁ : labelCount c U₁ = 0) (hc_U₂ : labelCount c U₂ = 0)
    (hc_V₁ : labelCount c V₁ = 0) (hc_V₂ : labelCount c V₂ = 0) (hcl : c ≠ l) :
    PolyEquiv ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l d] ++ V₂))
      (U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂) :=
  PolyMoveEnv.cutPaste_same U₁ U₂ V₁ V₂ l c d hl_U₁ hl_U₂ hl_V₁ hl_V₂ hc_U₁ hc_U₂ hc_V₁ hc_V₂ hcl
private lemma polyEquiv_freeOnly_oneCuff [PolyMoveEnv] (W : List PolyEdge) (hfree : ∀ e ∈ W, ∃ id, e = .free id) :
    PolyEquiv W [.pair 0 true, .free 0, .pair 0 false] := PolyMoveEnv.freeOnly_oneCuff W hfree
private lemma polyEquiv_relabel [PolyMoveEnv] (W : List PolyEdge) (f : ℕ → ℕ)
    (hinj : ∀ l₁ l₂, 1 ≤ labelCount l₁ W → 1 ≤ labelCount l₂ W → f l₁ = f l₂ → l₁ = l₂) :
    PolyEquiv W (W.map fun | .pair l d => .pair (f l) d | .free _ => .free 0) :=
  PolyMoveEnv.relabel W f hinj

section WordNormalization

private def isFree : PolyEdge → Bool
  | .pair _ _ => false
  | .free _ => true

private def maxLabel : List PolyEdge → ℕ
  | [] => 0
  | .pair l _ :: rest => max l (maxLabel rest)
  | .free _ :: rest => maxLabel rest

private def freshLabel (W : List PolyEdge) : ℕ := maxLabel W + 1

private lemma labelCount_eq_zero_of_gt_maxLabel {W : List PolyEdge} {c : ℕ} (hc : maxLabel W < c) :
    labelCount c W = 0 := by
  induction W with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | pair l d =>
      simp only [maxLabel, max_lt_iff] at hc
      rw [labelCount, List.countP_cons]
      have hne : l ≠ c := by omega
      simp only [hasLabel, hne, beq_iff_eq, ↓reduceIte, Nat.add_zero]
      exact ih hc.2
    | free id =>
      simp only [maxLabel] at hc
      rw [labelCount, List.countP_cons]
      simp only [hasLabel, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hc

private lemma labelCount_freshLabel (W : List PolyEdge) : labelCount (freshLabel W) W = 0 :=
  labelCount_eq_zero_of_gt_maxLabel (Nat.lt_succ_self _)

private lemma maxLabel_append (U V : List PolyEdge) : maxLabel (U ++ V) = max (maxLabel U) (maxLabel V) := by
  induction U with
  | nil => simp [maxLabel]
  | cons e rest ih =>
    cases e <;> simp [maxLabel, ih, max_assoc]

private lemma labelCount_eq_zero_of_append_left {l : ℕ} {U V : List PolyEdge} (h : labelCount l (U ++ V) = 0) :
    labelCount l U = 0 := by rw [labelCount_append] at h; omega

private lemma labelCount_eq_zero_of_append_right {l : ℕ} {U V : List PolyEdge} (h : labelCount l (U ++ V) = 0) :
    labelCount l V = 0 := by rw [labelCount_append] at h; omega

private lemma validWord_rotate {U V : List PolyEdge} (h : ValidWord (U ++ V)) : ValidWord (V ++ U) := by
  refine ⟨by have := h.1; simp at this ⊢; omega, fun l => ?_⟩
  have h1 := h.2 l; rw [labelCount_append] at h1 ⊢; omega

private lemma validWord_rev {W : List PolyEdge} (h : ValidWord W) : ValidWord (revWord W) :=
  ⟨by rw [revWord_length]; exact h.1, fun l => by rw [labelCount_revWord]; exact h.2 l⟩

private lemma validWord_flip {l₀ : ℕ} {W : List PolyEdge} (h : ValidWord W) : ValidWord (flipLabel l₀ W) :=
  ⟨by simp [flipLabel, h.1], fun l => by rw [labelCount_flipLabel]; exact h.2 l⟩

private lemma validWord_mergeFree {a b : ℕ} {U : List PolyEdge}
    (h : ValidWord (.free a :: .free b :: U)) (hU : 1 ≤ U.length) :
    ValidWord (.free a :: U) := by
  refine ⟨by simp; omega, fun l => ?_⟩
  have h1 := h.2 l
  simp only [labelCount, List.countP_cons, hasLabel, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
  exact h1

private lemma validWord_cancel {U : List PolyEdge} {c : ℕ} {d : Bool}
    (h : ValidWord (U ++ [.pair c d, .pair c (!d)])) (hU : 2 ≤ U.length) (hcU : labelCount c U = 0) :
    ValidWord U := by
  refine ⟨hU, fun l => ?_⟩
  by_cases hlc : l = c
  · subst hlc; exact Or.inl hcU
  · have h1 := h.2 l
    rw [labelCount_append] at h1
    have h2 : labelCount l [.pair c d, .pair c (!d)] = 0 := by
      simp [labelCount, hasLabel, Ne.symm hlc]
    rw [h2, Nat.add_zero] at h1; exact h1

private lemma validWord_uncancel {U : List PolyEdge} {c : ℕ} {d : Bool}
    (h : ValidWord U) (hcU : labelCount c U = 0) :
    ValidWord (U ++ [.pair c d, .pair c (!d)]) := by
  refine ⟨by have := h.1; simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun l => ?_⟩
  rw [labelCount_append]
  by_cases hlc : l = c
  · subst hlc; right; rw [hcU, Nat.zero_add]; simp [labelCount, hasLabel]
  · have h2 : labelCount l [.pair c d, .pair c (!d)] = 0 := by simp [labelCount, hasLabel, Ne.symm hlc]
    rw [h2, Nat.add_zero]; exact h.2 l

private lemma validWord_cutPaste_opp {U₁ U₂ V₁ V₂ : List PolyEdge} {l c : ℕ} {d : Bool}
    (h : ValidWord ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l (!d)] ++ V₂)))
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0)
    (hc_U₁ : labelCount c U₁ = 0) (hc_U₂ : labelCount c U₂ = 0)
    (hc_V₁ : labelCount c V₁ = 0) (hc_V₂ : labelCount c V₂ = 0) (hcl : c ≠ l) :
    ValidWord (U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁) := by
  refine ⟨by have := h.1; simp at this ⊢; omega, fun l' => ?_⟩
  by_cases h1 : l' = c
  · subst h1; right
    repeat rw [labelCount_append]
    rw [hc_U₁, hc_U₂, hc_V₁, hc_V₂]; simp [labelCount, hasLabel]
  · by_cases h2 : l' = l
    · subst h2; left
      repeat rw [labelCount_append]
      rw [hl_U₁, hl_U₂, hl_V₁, hl_V₂]; simp [labelCount, hasLabel, hcl]
    · have h0 := h.2 l'
      repeat rw [labelCount_append] at h0 ⊢
      have hs1 : labelCount l' [.pair l d] = 0 := by simp [labelCount, hasLabel, Ne.symm h2]
      have hs2 : labelCount l' [.pair l (!d)] = 0 := by simp [labelCount, hasLabel, Ne.symm h2]
      have hs3 : labelCount l' [.pair c false] = 0 := by simp [labelCount, hasLabel, Ne.symm h1]
      have hs4 : labelCount l' [.pair c true] = 0 := by simp [labelCount, hasLabel, Ne.symm h1]
      rw [hs1, hs2] at h0; rw [hs3, hs4]; omega

private lemma validWord_cutPaste_same {U₁ U₂ V₁ V₂ : List PolyEdge} {l c : ℕ} {d : Bool}
    (h : ValidWord ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l d] ++ V₂)))
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0)
    (hc_U₁ : labelCount c U₁ = 0) (hc_U₂ : labelCount c U₂ = 0)
    (hc_V₁ : labelCount c V₁ = 0) (hc_V₂ : labelCount c V₂ = 0) (hcl : c ≠ l) :
    ValidWord (U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂) := by
  refine ⟨by have := h.1; simp [revWord_length] at this ⊢; omega, fun l' => ?_⟩
  by_cases h1 : l' = c
  · subst h1; right
    repeat rw [labelCount_append]
    rw [labelCount_revWord, labelCount_revWord, hc_U₁, hc_U₂, hc_V₁, hc_V₂]; simp [labelCount, hasLabel]
  · by_cases h2 : l' = l
    · subst h2; left
      repeat rw [labelCount_append]
      rw [labelCount_revWord, labelCount_revWord, hl_U₁, hl_U₂, hl_V₁, hl_V₂]; simp [labelCount, hasLabel, hcl]
    · have h0 := h.2 l'
      repeat rw [labelCount_append] at h0 ⊢
      rw [labelCount_revWord, labelCount_revWord]
      have hs1 : labelCount l' [.pair l d] = 0 := by simp [labelCount, hasLabel, Ne.symm h2]
      have hs3 : labelCount l' [.pair c false] = 0 := by simp [labelCount, hasLabel, Ne.symm h1]
      rw [hs1] at h0; rw [hs3]; omega

/- Canonical polygon words -/

private def handleBlock (i : ℕ) : List PolyEdge :=
  [.pair (2 * i) true, .pair (2 * i + 1) true, .pair (2 * i) false, .pair (2 * i + 1) false]

private def crosscapBlock (i : ℕ) : List PolyEdge :=
  [.pair i true, .pair i true]

private def cuffBlock (c f : ℕ) : List PolyEdge :=
  [.pair c true, .free f, .pair c false]

private def canonWord (o : Bool) (p n : ℕ) : List PolyEdge :=
  (if o then (List.range p).flatMap handleBlock else (List.range p).flatMap crosscapBlock) ++
  (List.range n).flatMap fun j => cuffBlock (2 * p + j) 0

/- Cuff bubbling: move any cuff past any sublist E -/

private lemma polyEquiv_cuff_bubble [PolyMoveEnv] (c f c' : ℕ) (E S : List PolyEdge)
    (hcE : labelCount c E = 0) (hcS : labelCount c S = 0)
    (hc'E : labelCount c' E = 0) (hc'S : labelCount c' S = 0) (hc'c : c' ≠ c) :
    PolyEquiv (cuffBlock c f ++ E ++ S) (E ++ cuffBlock c' f ++ S) := by
  have h1 : cuffBlock c f ++ E ++ S = [.pair c true] ++ ([.free f, .pair c false] ++ E ++ S) := by
    simp [cuffBlock]
  have h2 : ([.free f, .pair c false] ++ E ++ S) ++ [.pair c true] =
      ([.free f] ++ [.pair c false] ++ E) ++ (S ++ [.pair c true] ++ []) := by
    simp [List.append_assoc]
  have hf_lc : ∀ l, labelCount l [.free f] = 0 := fun l => by simp [labelCount, hasLabel]
  have hcp := polyEquiv_cutPaste_opp [.free f] E S [] c c' false
    (hf_lc c) hcE hcS rfl (hf_lc c') hc'E hc'S rfl hc'c
  have h3 : E ++ [.pair c' false] ++ [.free f] ++ [] ++ [.pair c' true] ++ S =
      E ++ [.pair c' false, .free f, .pair c' true] ++ S := by simp [List.append_assoc]
  have hflip : flipLabel c' (E ++ [.pair c' false, .free f, .pair c' true] ++ S) =
      E ++ cuffBlock c' f ++ S := by
    simp only [flipLabel, List.map_append]
    rw [show E.map (flipLabelEdge c') = flipLabel c' E from rfl, flipLabel_eq_self hc'E,
        show S.map (flipLabelEdge c') = flipLabel c' S from rfl, flipLabel_eq_self hc'S]
    simp [flipLabelEdge, cuffBlock]
  rw [h1]
  refine polyEquiv_trans (polyEquiv_rotate [.pair c true] _) ?_
  rw [h2]
  refine polyEquiv_trans hcp ?_
  rw [h3, ← hflip]
  exact polyEquiv_flip c' _

/- Pure paired blocks: Dyck's 5-step theorem & block normalization -/

private lemma polyEquiv_dyck [PolyMoveEnv] (x a b : ℕ) (R : List PolyEdge)
    (hx : labelCount x R = 0) (ha : labelCount a R = 0) (hb : labelCount b R = 0)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    ∃ y z w : ℕ, y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      labelCount y R = 0 ∧ labelCount z R = 0 ∧ labelCount w R = 0 ∧
      PolyEquiv ([.pair x true, .pair x true, .pair a true, .pair b true, .pair a false, .pair b false] ++ R)
        ([.pair y true, .pair y true, .pair z true, .pair z true, .pair w true, .pair w true] ++ R) := by
  let base := maxLabel ([.pair x true, .pair x true, .pair a true, .pair b true, .pair a false, .pair b false] ++ R)
  let c := base + 1; let d := base + 2; let e := base + 3; let f := base + 4; let g := base + 5
  have hgtR : ∀ k, base < k → labelCount k R = 0 := fun k hk =>
    labelCount_eq_zero_of_gt_maxLabel (by
      have hle : maxLabel R ≤ base := by simp only [base, maxLabel_append]; exact le_max_right _ _
      omega)
  have hne_x : ∀ k, base < k → k ≠ x := fun k hk => by
    have hle : x ≤ base := by simp only [base, maxLabel_append, maxLabel]; omega
    omega
  have hne_a : ∀ k, base < k → k ≠ a := fun k hk => by
    have hle : a ≤ base := by simp only [base, maxLabel_append, maxLabel]; omega
    omega
  have hne_b : ∀ k, base < k → k ≠ b := fun k hk => by
    have hle : b ≤ base := by simp only [base, maxLabel_append, maxLabel]; omega
    omega
  have hcR := hgtR c (by omega); have hdR := hgtR d (by omega)
  have heR := hgtR e (by omega); have hfR := hgtR f (by omega); have hgR := hgtR g (by omega)
  have hlc_cons : ∀ (l l' : ℕ) (d' : Bool) (L : List PolyEdge), l' ≠ l → labelCount l (.pair l' d' :: L) = labelCount l L := by
    intro l l' d' L hne; rw [labelCount, List.countP_cons]; simp [labelCount, hasLabel, hne]
  -- Step 1: cutPaste_opp on a -> [c⁻¹, x, x, b⁻¹] ++ R ++ [c, b]
  have hs1 : PolyEquiv
      ([.pair x true, .pair x true, .pair a true, .pair b true, .pair a false, .pair b false] ++ R)
      ([.pair c false, .pair x true, .pair x true, .pair b false] ++ R ++ [.pair c true, .pair b true]) := by
    have heq1 : [.pair x true, .pair x true, .pair a true, .pair b true, .pair a false, .pair b false] ++ R =
        ([.pair x true, .pair x true] ++ [.pair a true] ++ []) ++
        ([.pair b true] ++ [.pair a false] ++ ([.pair b false] ++ R)) := by simp
    have heq2 : [] ++ [.pair c false] ++ [.pair x true, .pair x true] ++ ([.pair b false] ++ R) ++
        [.pair c true] ++ [.pair b true] =
        [.pair c false, .pair x true, .pair x true, .pair b false] ++ R ++ [.pair c true, .pair b true] := by
      simp [List.append_assoc]
    rw [heq1, ← heq2]
    exact polyEquiv_cutPaste_opp [.pair x true, .pair x true] [] [.pair b true] (.pair b false :: R) a c true
      (by simp [labelCount, hasLabel, hxa]) rfl (by simp [labelCount, hasLabel, hab.symm])
      (by rw [hlc_cons _ _ _ _ hab.symm]; exact ha)
      (by simp [labelCount, hasLabel, (hne_x c (by omega)).symm]) rfl
      (by simp [labelCount, hasLabel, (hne_b c (by omega)).symm])
      (by rw [hlc_cons _ _ _ _ (hne_b c (by omega)).symm]; exact hcR)
      (hne_a c (by omega))
  -- Step 2: cutPaste_same on x -> [d⁻¹, c⁻¹, d⁻¹, b⁻¹, c⁻¹] ++ revWord R ++ [b]
  have hs2 : PolyEquiv
      ([.pair c false, .pair x true, .pair x true, .pair b false] ++ R ++ [.pair c true, .pair b true])
      ([.pair d false, .pair c false, .pair d false, .pair b false, .pair c false] ++ revWord R ++ [.pair b true]) := by
    have heq1 : [.pair c false, .pair x true, .pair x true, .pair b false] ++ R ++ [.pair c true, .pair b true] =
        ([.pair c false] ++ [.pair x true] ++ []) ++
        ([] ++ [.pair x true] ++ ([.pair b false] ++ R ++ [.pair c true, .pair b true])) := by simp
    have heq2 : [] ++ [.pair d false] ++ [.pair c false] ++ revWord [] ++ [.pair d false] ++
        revWord ([.pair b false] ++ R ++ [.pair c true, .pair b true]) =
        [.pair d false, .pair c false, .pair d false, .pair b false, .pair c false] ++ revWord R ++ [.pair b true] := by
      simp [revWord, flipEdge]
    rw [heq1, ← heq2]
    exact polyEquiv_cutPaste_same [.pair c false] [] [] ([.pair b false] ++ R ++ [.pair c true, .pair b true]) x d true
      (by simp [labelCount, hasLabel, hne_x c (by omega)]) rfl rfl
      (by rw [labelCount_append, labelCount_append, hx]; simp [labelCount, hasLabel, hxb.symm, hne_x c (by omega)])
      (by simp [labelCount, hasLabel, show c ≠ d by omega]) rfl rfl
      (by rw [labelCount_append, labelCount_append, hdR]; simp [labelCount, hasLabel, (hne_b d (by omega)).symm, show c ≠ d by omega])
      (hne_x d (by omega))
  -- Step 3: cutPaste_same on c⁻¹ -> [d⁻¹, b⁻¹, e⁻¹, e⁻¹, d, b⁻¹] ++ R
  have hs3 : PolyEquiv
      ([.pair d false, .pair c false, .pair d false, .pair b false, .pair c false] ++ revWord R ++ [.pair b true])
      ([.pair d false, .pair b false, .pair e false, .pair e false, .pair d true, .pair b false] ++ R) := by
    have hrot1 : [.pair d false, .pair c false, .pair d false, .pair b false, .pair c false] ++ revWord R ++ [.pair b true] =
        [.pair d false] ++ ([.pair c false, .pair d false, .pair b false, .pair c false] ++ revWord R ++ [.pair b true]) := by simp
    have heq1 : ([.pair c false, .pair d false, .pair b false, .pair c false] ++ revWord R ++ [.pair b true]) ++ [.pair d false] =
        ([] ++ [.pair c false] ++ [.pair d false, .pair b false]) ++
        ([] ++ [.pair c false] ++ (revWord R ++ [.pair b true, .pair d false])) := by simp [List.append_assoc]
    have heq2 : [.pair d false, .pair b false] ++ [.pair e false] ++ [] ++ revWord [] ++ [.pair e false] ++
        revWord (revWord R ++ [.pair b true, .pair d false]) =
        [.pair d false, .pair b false, .pair e false, .pair e false, .pair d true, .pair b false] ++ R := by
      rw [revWord_append, revWord_invol]; simp [revWord, flipEdge]
    rw [hrot1]
    refine polyEquiv_trans (polyEquiv_rotate [.pair d false] _) ?_
    rw [heq1, ← heq2]
    exact polyEquiv_cutPaste_same [] [.pair d false, .pair b false] [] (revWord R ++ [.pair b true, .pair d false]) c e false
      rfl (by simp [labelCount, hasLabel, show d ≠ c by omega, (hne_b c (by omega)).symm]) rfl
      (by rw [labelCount_append, labelCount_revWord, hcR]; simp [labelCount, hasLabel, (hne_b c (by omega)).symm, show d ≠ c by omega])
      rfl (by simp [labelCount, hasLabel, show d ≠ e by omega, (hne_b e (by omega)).symm]) rfl
      (by rw [labelCount_append, labelCount_revWord, heR]; simp [labelCount, hasLabel, (hne_b e (by omega)).symm, show d ≠ e by omega])
      (by omega)
  -- Step 4: cutPaste_same on b⁻¹ -> [e⁻¹, e⁻¹, d, f⁻¹, f⁻¹, d] ++ revWord R
  have hs4 : PolyEquiv
      ([.pair d false, .pair b false, .pair e false, .pair e false, .pair d true, .pair b false] ++ R)
      ([.pair e false, .pair e false, .pair d true, .pair f false, .pair f false, .pair d true] ++ revWord R) := by
    have hrot1 : [.pair d false, .pair b false, .pair e false, .pair e false, .pair d true, .pair b false] ++ R =
        [.pair d false] ++ ([.pair b false, .pair e false, .pair e false, .pair d true, .pair b false] ++ R) := by simp
    have heq1 : ([.pair b false, .pair e false, .pair e false, .pair d true, .pair b false] ++ R) ++ [.pair d false] =
        ([] ++ [.pair b false] ++ [.pair e false, .pair e false, .pair d true]) ++
        ([] ++ [.pair b false] ++ (R ++ [.pair d false])) := by simp
    have heq2 : [.pair e false, .pair e false, .pair d true] ++ [.pair f false] ++ [] ++ revWord [] ++ [.pair f false] ++
        revWord (R ++ [.pair d false]) =
        [.pair e false, .pair e false, .pair d true, .pair f false, .pair f false, .pair d true] ++ revWord R := by
      simp [revWord, flipEdge]
    rw [hrot1]
    refine polyEquiv_trans (polyEquiv_rotate [.pair d false] _) ?_
    rw [heq1, ← heq2]
    exact polyEquiv_cutPaste_same [] [.pair e false, .pair e false, .pair d true] [] (R ++ [.pair d false]) b f false
      rfl (by simp [labelCount, hasLabel, hne_b e (by omega), hne_b d (by omega)]) rfl
      (by rw [labelCount_append, hb]; simp [labelCount, hasLabel, hne_b d (by omega)])
      rfl (by simp [labelCount, hasLabel, show e ≠ f by omega, show d ≠ f by omega]) rfl
      (by rw [labelCount_append, hfR]; simp [labelCount, hasLabel, show d ≠ f by omega])
      (hne_b f (by omega))
  -- Step 5: cutPaste_same on d -> [f⁻¹, f⁻¹, g⁻¹, g⁻¹, e, e] ++ R
  have hs5 : PolyEquiv
      ([.pair e false, .pair e false, .pair d true, .pair f false, .pair f false, .pair d true] ++ revWord R)
      ([.pair f false, .pair f false, .pair g false, .pair g false, .pair e true, .pair e true] ++ R) := by
    have hrot1 : [.pair e false, .pair e false, .pair d true, .pair f false, .pair f false, .pair d true] ++ revWord R =
        [.pair e false, .pair e false] ++ ([.pair d true, .pair f false, .pair f false, .pair d true] ++ revWord R) := by simp
    have heq1 : ([.pair d true, .pair f false, .pair f false, .pair d true] ++ revWord R) ++ [.pair e false, .pair e false] =
        ([] ++ [.pair d true] ++ [.pair f false, .pair f false]) ++
        ([] ++ [.pair d true] ++ (revWord R ++ [.pair e false, .pair e false])) := by simp
    have heq2 : [.pair f false, .pair f false] ++ [.pair g false] ++ [] ++ revWord [] ++ [.pair g false] ++
        revWord (revWord R ++ [.pair e false, .pair e false]) =
        [.pair f false, .pair f false, .pair g false, .pair g false, .pair e true, .pair e true] ++ R := by
      rw [revWord_append, revWord_invol]; simp [revWord, flipEdge]
    rw [hrot1]
    refine polyEquiv_trans (polyEquiv_rotate [.pair e false, .pair e false] _) ?_
    rw [heq1, ← heq2]
    exact polyEquiv_cutPaste_same [] [.pair f false, .pair f false] [] (revWord R ++ [.pair e false, .pair e false]) d g true
      rfl (by simp [labelCount, hasLabel, show f ≠ d by omega]) rfl
      (by rw [labelCount_append, labelCount_revWord, hdR]; simp [labelCount, hasLabel, show e ≠ d by omega])
      rfl (by simp [labelCount, hasLabel, show f ≠ g by omega]) rfl
      (by rw [labelCount_append, labelCount_revWord, hgR]; simp [labelCount, hasLabel, show e ≠ g by omega])
      (by omega)
  -- Flip f and g to true
  have hs6 : PolyEquiv
      ([.pair f false, .pair f false, .pair g false, .pair g false, .pair e true, .pair e true] ++ R)
      ([.pair f true, .pair f true, .pair g true, .pair g true, .pair e true, .pair e true] ++ R) := by
    have hfl1 : flipLabel f ([.pair f false, .pair f false, .pair g false, .pair g false, .pair e true, .pair e true] ++ R) =
        [.pair f true, .pair f true, .pair g false, .pair g false, .pair e true, .pair e true] ++ R := by
      rw [flipLabel, List.map_append, show R.map (flipLabelEdge f) = flipLabel f R from rfl, flipLabel_eq_self hfR]
      simp [flipLabelEdge, show g ≠ f by omega, show e ≠ f by omega]
    have hfl2 : flipLabel g ([.pair f true, .pair f true, .pair g false, .pair g false, .pair e true, .pair e true] ++ R) =
        [.pair f true, .pair f true, .pair g true, .pair g true, .pair e true, .pair e true] ++ R := by
      rw [flipLabel, List.map_append, show R.map (flipLabelEdge g) = flipLabel g R from rfl, flipLabel_eq_self hgR]
      simp [flipLabelEdge, show f ≠ g by omega, show e ≠ g by omega]
    exact polyEquiv_trans (hfl1 ▸ polyEquiv_flip f _) (hfl2 ▸ polyEquiv_flip g _)
  exact ⟨f, g, e, by omega, by omega, by omega, hfR, hgR, heR,
    polyEquiv_trans hs1 (polyEquiv_trans hs2 (polyEquiv_trans hs3 (polyEquiv_trans hs4 (polyEquiv_trans hs5 hs6))))⟩

/- Stage 4A: Corner graph, vertex classes, and cut-paste corner analysis -/

private def cNext {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩
private def cPrev {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL⟩

private lemma cNext_val {L : ℕ} (hL : 0 < L) (i : Fin L) :
    (cNext hL i).1 = if i.1 + 1 < L then i.1 + 1 else 0 := by
  dsimp [cNext]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.1 + 1 = L := by omega
    rw [this, Nat.mod_self]

private lemma cPrev_val {L : ℕ} (hL : 0 < L) (i : Fin L) :
    (cPrev hL i).1 = if 0 < i.1 then i.1 - 1 else L - 1 := by
  dsimp [cPrev]; split_ifs with h
  · have h1 : i.1 + L - 1 = (i.1 - 1) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have h1 : i.1 = 0 := by omega
    rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

private lemma cPrev_cNext {L : ℕ} (hL : 0 < L) (i : Fin L) : cPrev hL (cNext hL i) = i := by
  ext; rw [cPrev_val, cNext_val]; split_ifs <;> omega

private lemma cNext_cPrev {L : ℕ} (hL : 0 < L) (i : Fin L) : cNext hL (cPrev hL i) = i := by
  ext; rw [cNext_val, cPrev_val]; split_ifs <;> omega

private def edgeSrc {W : List PolyEdge} (hL : 0 < W.length) (i : Fin W.length) (d : Bool) : Fin W.length :=
  if d then i else cNext hL i

private def edgeDst {W : List PolyEdge} (hL : 0 < W.length) (i : Fin W.length) (d : Bool) : Fin W.length :=
  if d then cNext hL i else i

private lemma edgeSrc_not {W : List PolyEdge} (hL : 0 < W.length) (i : Fin W.length) (d : Bool) :
    edgeSrc hL i (!d) = edgeDst hL i d := by cases d <;> rfl

private lemma edgeDst_not {W : List PolyEdge} (hL : 0 < W.length) (i : Fin W.length) (d : Bool) :
    edgeDst hL i (!d) = edgeSrc hL i d := by cases d <;> rfl

private def CornerAdj (W : List PolyEdge) (hL : 0 < W.length) (u v : Fin W.length) : Prop :=
  ∃ (i j : Fin W.length) (l : ℕ) (d₁ d₂ : Bool), i ≠ j ∧
    W[i] = .pair l d₁ ∧ W[j] = .pair l d₂ ∧
    ((u = edgeSrc hL i d₁ ∧ v = edgeSrc hL j d₂) ∨
     (u = edgeDst hL i d₁ ∧ v = edgeDst hL j d₂))

private def VertEq (W : List PolyEdge) (hL : 0 < W.length) : Fin W.length → Fin W.length → Prop :=
  Relation.EqvGen (CornerAdj W hL)

private lemma VertEq.symm {W : List PolyEdge} {hL : 0 < W.length} {u v : Fin W.length}
    (h : VertEq W hL u v) : VertEq W hL v u := Relation.EqvGen.symm _ _ h

private lemma VertEq.trans {W : List PolyEdge} {hL : 0 < W.length} {u v w : Fin W.length}
    (h1 : VertEq W hL u v) (h2 : VertEq W hL v w) : VertEq W hL u w := Relation.EqvGen.trans _ _ _ h1 h2

private noncomputable def vertCard (W : List PolyEdge) (hL : 0 < W.length) (u₀ : Fin W.length) : ℕ :=
  @Finset.card _ (Finset.univ.filter (fun v => @decide (VertEq W hL u₀ v) (Classical.propDecidable _)))

private def IsInterior (W : List PolyEdge) (hL : 0 < W.length) (u₀ : Fin W.length) : Prop :=
  ∀ v : Fin W.length, VertEq W hL u₀ v → isFree W[v] = false ∧ isFree W[cPrev hL v] = false

private def OneVert (W : List PolyEdge) (hL : 0 < W.length) : Prop :=
  ∀ u v : Fin W.length, VertEq W hL u v

private lemma vertEq_map {W₁ W₂ : List PolyEdge} {h₁ : 0 < W₁.length} {h₂ : 0 < W₂.length}
    (f : Fin W₁.length → Fin W₂.length)
    (hstep : ∀ u v, CornerAdj W₁ h₁ u v → VertEq W₂ h₂ (f u) (f v))
    {u v : Fin W₁.length} (h : VertEq W₁ h₁ u v) : VertEq W₂ h₂ (f u) (f v) := by
  induction h with
  | rel _ _ hr => exact hstep _ _ hr
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma vertEq_pair_src {W : List PolyEdge} {hL : 0 < W.length} {i j : Fin W.length}
    {l : ℕ} {d₁ d₂ : Bool} (hij : i ≠ j) (hi : W[i] = .pair l d₁) (hj : W[j] = .pair l d₂) :
    VertEq W hL (edgeSrc hL i d₁) (edgeSrc hL j d₂) :=
  Relation.EqvGen.rel _ _ ⟨i, j, l, d₁, d₂, hij, hi, hj, Or.inl ⟨rfl, rfl⟩⟩

private lemma vertEq_pair_dst {W : List PolyEdge} {hL : 0 < W.length} {i j : Fin W.length}
    {l : ℕ} {d₁ d₂ : Bool} (hij : i ≠ j) (hi : W[i] = .pair l d₁) (hj : W[j] = .pair l d₂) :
    VertEq W hL (edgeDst hL i d₁) (edgeDst hL j d₂) :=
  Relation.EqvGen.rel _ _ ⟨i, j, l, d₁, d₂, hij, hi, hj, Or.inr ⟨rfl, rfl⟩⟩

private lemma isFree_flipEdge (e : PolyEdge) : isFree (flipEdge e) = isFree e := by
  cases e <;> rfl

/- Rotation, reversal, and label-flip on VertEq / vertCard / IsInterior / OneVert -/

private def rotEquiv (U V : List PolyEdge) : Fin (U ++ V).length ≃ Fin (V ++ U).length where
  toFun i := ⟨if i.1 < U.length then V.length + i.1 else i.1 - U.length, by
    have hi := i.2; simp at hi ⊢; split_ifs <;> omega⟩
  invFun j := ⟨if j.1 < V.length then U.length + j.1 else j.1 - V.length, by
    have hj := j.2; simp at hj ⊢; split_ifs <;> omega⟩
  left_inv i := by
    ext; dsimp; have hi := i.2; simp at hi
    split_ifs <;> omega
  right_inv j := by
    ext; dsimp; have hj := j.2; simp at hj
    split_ifs <;> omega

private lemma rotEquiv_get (U V : List PolyEdge) (i : Fin (U ++ V).length) :
    (V ++ U)[rotEquiv U V i] = (U ++ V)[i] := by
  have hi := i.2; simp at hi
  change (V ++ U)[(rotEquiv U V i).1] = (U ++ V)[i.1]
  dsimp [rotEquiv]
  by_cases h : i.1 < U.length
  · simp only [h, ↓reduceIte]
    rw [List.getElem_append_right (by omega), List.getElem_append_left h]
    congr 1; omega
  · simp only [h, ↓reduceIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]

private lemma rotEquiv_cNext (U V : List PolyEdge) (h1 : 0 < (U ++ V).length) (h2 : 0 < (V ++ U).length)
    (i : Fin (U ++ V).length) :
    rotEquiv U V (cNext h1 i) = cNext h2 (rotEquiv U V i) := by
  ext; dsimp [rotEquiv]; rw [cNext_val, cNext_val]
  have hi := i.2; simp at hi ⊢
  split_ifs <;> omega

private lemma rotEquiv_cPrev (U V : List PolyEdge) (h1 : 0 < (U ++ V).length) (h2 : 0 < (V ++ U).length)
    (i : Fin (U ++ V).length) :
    rotEquiv U V (cPrev h1 i) = cPrev h2 (rotEquiv U V i) := by
  have h := rotEquiv_cNext U V h1 h2 (cPrev h1 i)
  rw [cNext_cPrev] at h
  have h' := congrArg (cPrev h2) h
  rw [cPrev_cNext] at h'
  exact h'.symm

private lemma vertEq_rotate_iff (U V : List PolyEdge) (h1 : 0 < (U ++ V).length) (h2 : 0 < (V ++ U).length)
    (u v : Fin (U ++ V).length) :
    VertEq (U ++ V) h1 u v ↔ VertEq (V ++ U) h2 (rotEquiv U V u) (rotEquiv U V v) := by
  have hf : ∀ a b, CornerAdj (U ++ V) h1 a b → VertEq (V ++ U) h2 (rotEquiv U V a) (rotEquiv U V b) := by
    rintro a b ⟨i, j, l, d₁, d₂, hij, hi, hj, h⟩
    refine Relation.EqvGen.rel _ _ ⟨rotEquiv U V i, rotEquiv U V j, l, d₁, d₂,
      fun heq => hij ((rotEquiv U V).injective heq),
      by rw [rotEquiv_get]; exact hi, by rw [rotEquiv_get]; exact hj, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · cases d₁ <;> simp [edgeSrc, rotEquiv_cNext U V h1 h2]
      · cases d₂ <;> simp [edgeSrc, rotEquiv_cNext U V h1 h2]
    · right; constructor
      · cases d₁ <;> simp [edgeDst, rotEquiv_cNext U V h1 h2]
      · cases d₂ <;> simp [edgeDst, rotEquiv_cNext U V h1 h2]
  have hb : ∀ a b, CornerAdj (V ++ U) h2 a b → VertEq (U ++ V) h1 ((rotEquiv U V).symm a) ((rotEquiv U V).symm b) := by
    rintro a b ⟨i, j, l, d₁, d₂, hij, hi, hj, h⟩
    have hget : ∀ k : Fin (V ++ U).length, (U ++ V)[(rotEquiv U V).symm k] = (V ++ U)[k] := fun k => by
      have := rotEquiv_get U V ((rotEquiv U V).symm k)
      simpa using this.symm
    have hnext : ∀ k : Fin (V ++ U).length, (rotEquiv U V).symm (cNext h2 k) = cNext h1 ((rotEquiv U V).symm k) := fun k =>
      (rotEquiv U V).injective (by rw [Equiv.apply_symm_apply, rotEquiv_cNext U V h1 h2, Equiv.apply_symm_apply])
    refine Relation.EqvGen.rel _ _ ⟨(rotEquiv U V).symm i, (rotEquiv U V).symm j, l, d₁, d₂,
      fun heq => hij ((rotEquiv U V).symm.injective heq),
      by rw [hget]; exact hi, by rw [hget]; exact hj, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · cases d₁ <;> simp [edgeSrc, hnext]
      · cases d₂ <;> simp [edgeSrc, hnext]
    · right; constructor
      · cases d₁ <;> simp [edgeDst, hnext]
      · cases d₂ <;> simp [edgeDst, hnext]
  constructor
  · exact vertEq_map (rotEquiv U V) hf
  · intro h; simpa using vertEq_map (rotEquiv U V).symm hb h

private lemma vertCard_rotate (U V : List PolyEdge) (h1 : 0 < (U ++ V).length) (h2 : 0 < (V ++ U).length)
    (u₀ : Fin (U ++ V).length) :
    vertCard (V ++ U) h2 (rotEquiv U V u₀) = vertCard (U ++ V) h1 u₀ := by
  classical
  dsimp [vertCard]
  refine Finset.card_bij (fun x _ => (rotEquiv U V).symm x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx ⊢
    exact (vertEq_rotate_iff U V h1 h2 _ _).mpr (by simpa using hx)
  · intro a _ b _ h; exact (rotEquiv U V).symm.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hy
    refine ⟨rotEquiv U V y, ?_, Equiv.symm_apply_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact (vertEq_rotate_iff U V h1 h2 _ _).mp hy

private lemma isInterior_rotate (U V : List PolyEdge) (h1 : 0 < (U ++ V).length) (h2 : 0 < (V ++ U).length)
    {u₀ : Fin (U ++ V).length} (h : IsInterior (U ++ V) h1 u₀) :
    IsInterior (V ++ U) h2 (rotEquiv U V u₀) := by
  intro v hv
  have hv' : VertEq (U ++ V) h1 u₀ ((rotEquiv U V).symm v) :=
    (vertEq_rotate_iff U V h1 h2 _ _).mpr (by simpa using hv)
  have ⟨h1', h2'⟩ := h _ hv'
  have hget1 : (V ++ U)[v] = (U ++ V)[(rotEquiv U V).symm v] := by
    have := rotEquiv_get U V ((rotEquiv U V).symm v); simpa using this
  have hprev : rotEquiv U V (cPrev h1 ((rotEquiv U V).symm v)) = cPrev h2 v := by
    rw [rotEquiv_cPrev U V h1 h2, Equiv.apply_symm_apply]
  have hget2 : (V ++ U)[cPrev h2 v] = (U ++ V)[cPrev h1 ((rotEquiv U V).symm v)] := by
    simpa [hprev] using rotEquiv_get U V (cPrev h1 ((rotEquiv U V).symm v))
  rw [hget1, hget2]; exact ⟨h1', h2'⟩

private def revCornerEquiv (W : List PolyEdge) (hL : 0 < W.length) :
    Fin W.length ≃ Fin (revWord W).length where
  toFun k := ⟨(W.length - k.1) % W.length, by rw [revWord_length]; exact Nat.mod_lt _ hL⟩
  invFun k := ⟨(W.length - k.1) % W.length, Nat.mod_lt _ hL⟩
  left_inv k := by
    ext; dsimp
    by_cases hk : k.1 = 0
    · simp [hk]
    · have hklt : k.1 < W.length := k.2
      have h1 : W.length - k.1 < W.length := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : W.length - (W.length - k.1) = k.1 := by omega
      rw [h2, Nat.mod_eq_of_lt hklt]
  right_inv k := by
    ext; dsimp
    have hlen : (revWord W).length = W.length := revWord_length W
    have hklt : k.1 < W.length := hlen ▸ k.2
    by_cases hk : k.1 = 0
    · simp [hk]
    · have h1 : W.length - k.1 < W.length := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : W.length - (W.length - k.1) = k.1 := by omega
      rw [h2, Nat.mod_eq_of_lt hklt]

private def revSlotEquiv (W : List PolyEdge) : Fin W.length ≃ Fin (revWord W).length where
  toFun i := ⟨W.length - 1 - i.1, by rw [revWord_length]; omega⟩
  invFun j := ⟨W.length - 1 - j.1, by have hj : j.1 < W.length := (revWord_length W) ▸ j.2; omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv j := by ext; dsimp; have hj : j.1 < W.length := (revWord_length W) ▸ j.2; omega

private lemma revSlotEquiv_get (W : List PolyEdge) (i : Fin W.length) :
    (revWord W)[revSlotEquiv W i] = flipEdge W[i] := by
  change (W.reverse.map flipEdge)[W.length - 1 - i.1]'(by simp; omega) = flipEdge W[i.1]
  rw [List.getElem_map, List.getElem_reverse]
  congr 1; congr 1; omega

private lemma revCorner_slot_src (W : List PolyEdge) (h1 : 0 < W.length) (h2 : 0 < (revWord W).length)
    (i : Fin W.length) :
    revCornerEquiv W h1 i = cNext h2 (revSlotEquiv W i) := by
  ext; dsimp [revCornerEquiv, revSlotEquiv]; rw [cNext_val]
  simp only [revWord_length]
  by_cases hi : i.1 = 0
  · have hnot : ¬(W.length - 1 + 1 < W.length) := by omega
    simp [hi, hnot]
  · have hlt : W.length - 1 - i.1 + 1 < W.length := by omega
    rw [if_pos hlt, Nat.mod_eq_of_lt (by omega)]; omega

private lemma revCorner_slot_dst (W : List PolyEdge) (h1 : 0 < W.length)
    (i : Fin W.length) :
    revCornerEquiv W h1 (cNext h1 i) = revSlotEquiv W i := by
  ext; dsimp [revCornerEquiv, revSlotEquiv]; rw [cNext_val]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have : i.1 + 1 = W.length := by omega
    simp [this]

private lemma vertEq_rev_iff (W : List PolyEdge) (h1 : 0 < W.length) (h2 : 0 < (revWord W).length)
    (u v : Fin W.length) :
    VertEq W h1 u v ↔ VertEq (revWord W) h2 (revCornerEquiv W h1 u) (revCornerEquiv W h1 v) := by
  have hstep : ∀ (W' : List PolyEdge) (ha : 0 < W'.length) (hb : 0 < (revWord W').length)
      (a b : Fin W'.length), CornerAdj W' ha a b →
      VertEq (revWord W') hb (revCornerEquiv W' ha a) (revCornerEquiv W' ha b) := by
    rintro W' ha hb a b ⟨i, j, l, d₁, d₂, hij, hi, hj, h⟩
    refine Relation.EqvGen.rel _ _ ⟨revSlotEquiv W' i, revSlotEquiv W' j, l, !d₁, !d₂,
      fun heq => hij ((revSlotEquiv W').injective heq),
      by rw [revSlotEquiv_get, hi]; rfl, by rw [revSlotEquiv_get, hj]; rfl, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · cases d₁
        · exact revCorner_slot_dst W' ha i
        · exact revCorner_slot_src W' ha hb i
      · cases d₂
        · exact revCorner_slot_dst W' ha j
        · exact revCorner_slot_src W' ha hb j
    · right; constructor
      · cases d₁
        · exact revCorner_slot_src W' ha hb i
        · exact revCorner_slot_dst W' ha i
      · cases d₂
        · exact revCorner_slot_src W' ha hb j
        · exact revCorner_slot_dst W' ha j
  constructor
  · exact vertEq_map (revCornerEquiv W h1) (hstep W h1 h2)
  · intro h
    have h' := vertEq_map (revCornerEquiv (revWord W) h2) (hstep (revWord W) h2 (by rw [revWord_invol]; exact h1)) h
    have heq_f : ∀ x : Fin W.length,
        (finCongr (by rw [revWord_invol])) (revCornerEquiv (revWord W) h2 (revCornerEquiv W h1 x)) = x := by
      intro x; ext; dsimp [revCornerEquiv]
      have hlen : (revWord W).length = W.length := revWord_length W
      rw [hlen]
      by_cases hx : x.1 = 0
      · simp [hx]
      · have h1' : W.length - x.1 < W.length := by omega
        rw [Nat.mod_eq_of_lt h1']
        have h2' : W.length - (W.length - x.1) = x.1 := by omega
        rw [h2', Nat.mod_eq_of_lt x.2]
    have htr : ∀ {A B : List PolyEdge} (hab : A = B) (hA : 0 < A.length) (hB : 0 < B.length)
        (x y : Fin A.length), VertEq A hA x y →
        VertEq B hB (finCongr (by rw [hab]) x) (finCongr (by rw [hab]) y) := by
      rintro A _ rfl _ _ x y hxy; exact hxy
    simpa [heq_f] using htr (revWord_invol W) _ h1 _ _ h'

private lemma vertCard_rev (W : List PolyEdge) (h1 : 0 < W.length) (h2 : 0 < (revWord W).length)
    (u₀ : Fin W.length) :
    vertCard (revWord W) h2 (revCornerEquiv W h1 u₀) = vertCard W h1 u₀ := by
  classical
  dsimp [vertCard]
  refine Finset.card_bij (fun x _ => (revCornerEquiv W h1).symm x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx ⊢
    exact (vertEq_rev_iff W h1 h2 _ _).mpr (by simpa using hx)
  · intro a _ b _ h; exact (revCornerEquiv W h1).symm.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hy
    refine ⟨revCornerEquiv W h1 y, ?_, Equiv.symm_apply_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact (vertEq_rev_iff W h1 h2 _ _).mp hy

private lemma isInterior_rev (W : List PolyEdge) (h1 : 0 < W.length) (h2 : 0 < (revWord W).length)
    {u₀ : Fin W.length} (h : IsInterior W h1 u₀) :
    IsInterior (revWord W) h2 (revCornerEquiv W h1 u₀) := by
  intro v hv
  have hv' : VertEq W h1 u₀ ((revCornerEquiv W h1).symm v) :=
    (vertEq_rev_iff W h1 h2 _ _).mpr (by simpa using hv)
  let x := (revCornerEquiv W h1).symm v
  have ⟨hx1, hx2⟩ := h x hv'
  have hv_eq : v = revCornerEquiv W h1 x := (Equiv.apply_symm_apply _ _).symm
  have hs1 : v = revSlotEquiv W (cPrev h1 x) := by
    rw [hv_eq, ← revCorner_slot_dst W h1, cNext_cPrev]
  have hs2 : cPrev h2 v = revSlotEquiv W x := by
    rw [hv_eq, revCorner_slot_src W h1 h2, cPrev_cNext]
  have hg1 : (revWord W)[v] = flipEdge W[cPrev h1 x] := by
    simpa [← hs1] using revSlotEquiv_get W (cPrev h1 x)
  have hg2 : (revWord W)[cPrev h2 v] = flipEdge W[x] := by
    simpa [← hs2] using revSlotEquiv_get W x
  rw [hg1, isFree_flipEdge, hg2, isFree_flipEdge]
  exact ⟨hx2, hx1⟩

/- 6-part list indexing helpers (shared by OppCtx and SameCtx) -/

private lemma getElem_six (A B C D : List PolyEdge) (e₁ e₂ : PolyEdge) (k : ℕ)
    (hk : k < ((A ++ [e₁] ++ B) ++ (C ++ [e₂] ++ D)).length) :
    ((A ++ [e₁] ++ B) ++ (C ++ [e₂] ++ D))[k] =
      if h1 : k < A.length then A[k]
      else if h1e : k = A.length then e₁
      else if h2 : k < A.length + 1 + B.length then B[k - (A.length + 1)]'(by omega)
      else if h3 : k < A.length + 1 + B.length + C.length then C[k - (A.length + 1 + B.length)]'(by omega)
      else if h3e : k = A.length + 1 + B.length + C.length then e₂
      else D[k - (A.length + 1 + B.length + C.length + 1)]'(by simp at hk; omega) := by
  have hk' : k < A.length + 1 + B.length + C.length + 1 + D.length := by simp at hk; omega
  split_ifs with h1 h1e h2 h3 h3e
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp [h1e]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    congr 1; simp
  · rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    congr 1; simp; omega
  · rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp [h3e]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega

private lemma getElem_six_flat (A B C D : List PolyEdge) (e₁ e₂ : PolyEdge) (k : ℕ)
    (hk : k < (A ++ [e₁] ++ B ++ C ++ [e₂] ++ D).length) :
    (A ++ [e₁] ++ B ++ C ++ [e₂] ++ D)[k] =
      if h1 : k < A.length then A[k]
      else if h1e : k = A.length then e₁
      else if h2 : k < A.length + 1 + B.length then B[k - (A.length + 1)]'(by omega)
      else if h3 : k < A.length + 1 + B.length + C.length then C[k - (A.length + 1 + B.length)]'(by omega)
      else if h3e : k = A.length + 1 + B.length + C.length then e₂
      else D[k - (A.length + 1 + B.length + C.length + 1)]'(by simp at hk; omega) := by
  have heq : A ++ [e₁] ++ B ++ C ++ [e₂] ++ D = (A ++ [e₁] ++ B) ++ (C ++ [e₂] ++ D) := by simp
  have h1 := getElem_six A B C D e₁ e₂ k (heq ▸ hk)
  simpa [heq] using h1

private lemma getElem_revWord (L : List PolyEdge) (k : ℕ) (hk : k < (revWord L).length) :
    (revWord L)[k] = flipEdge (L[L.length - 1 - k]'(by rw [revWord_length] at hk; omega)) := by
  change (L.reverse.map flipEdge)[k]'(by simpa [revWord] using hk) = _
  rw [List.getElem_map, List.getElem_reverse]

/- General cutPaste_opp corner map (serves BOTH Stage 4 growth and Stage 5 OneVert!) -/

private structure OppCtx where
  U₁ : List PolyEdge
  U₂ : List PolyEdge
  V₁ : List PolyEdge
  V₂ : List PolyEdge
  l : ℕ
  c : ℕ
  d : Bool
  hl_U₁ : labelCount l U₁ = 0
  hl_U₂ : labelCount l U₂ = 0
  hl_V₁ : labelCount l V₁ = 0
  hl_V₂ : labelCount l V₂ = 0
  hc_U₁ : labelCount c U₁ = 0
  hc_U₂ : labelCount c U₂ = 0
  hc_V₁ : labelCount c V₁ = 0
  hc_V₂ : labelCount c V₂ = 0
  hcl : c ≠ l

private def OppCtx.W (x : OppCtx) : List PolyEdge :=
  (x.U₁ ++ [.pair x.l x.d] ++ x.U₂) ++ (x.V₁ ++ [.pair x.l (!x.d)] ++ x.V₂)

private def OppCtx.W' (x : OppCtx) : List PolyEdge :=
  x.U₂ ++ [.pair x.c false] ++ x.U₁ ++ x.V₂ ++ [.pair x.c true] ++ x.V₁

private lemma OppCtx.W_len (x : OppCtx) :
    x.W.length = x.U₁.length + 1 + x.U₂.length + x.V₁.length + 1 + x.V₂.length := by
  simp [OppCtx.W]; omega

private lemma OppCtx.W'_len (x : OppCtx) :
    x.W'.length = x.U₁.length + 1 + x.U₂.length + x.V₁.length + 1 + x.V₂.length := by
  simp [OppCtx.W']; omega

private lemma OppCtx.hW (x : OppCtx) : 0 < x.W.length := by rw [x.W_len]; omega
private lemma OppCtx.hW' (x : OppCtx) : 0 < x.W'.length := by rw [x.W'_len]; omega

private def OppCtx.iL (x : OppCtx) : Fin x.W.length := ⟨x.U₁.length, by rw [x.W_len]; omega⟩
private def OppCtx.jL (x : OppCtx) : Fin x.W.length := ⟨x.U₁.length + 1 + x.U₂.length + x.V₁.length, by rw [x.W_len]; omega⟩
private def OppCtx.iC (x : OppCtx) : Fin x.W'.length := ⟨x.U₂.length, by rw [x.W'_len]; omega⟩
private def OppCtx.jC (x : OppCtx) : Fin x.W'.length := ⟨x.U₂.length + 1 + x.U₁.length + x.V₂.length, by rw [x.W'_len]; omega⟩
private lemma OppCtx.iL_val (x : OppCtx) : x.iL.1 = x.U₁.length := rfl
private lemma OppCtx.jL_val (x : OppCtx) : x.jL.1 = x.U₁.length + 1 + x.U₂.length + x.V₁.length := rfl
private lemma OppCtx.iC_val (x : OppCtx) : x.iC.1 = x.U₂.length := rfl
private lemma OppCtx.jC_val (x : OppCtx) : x.jC.1 = x.U₂.length + 1 + x.U₁.length + x.V₂.length := rfl

private lemma OppCtx.W_get (x : OppCtx) (i : Fin x.W.length) :
    x.W[i] =
      if h1 : i.1 < x.U₁.length then x.U₁[i.1]
      else if h1e : i.1 = x.U₁.length then .pair x.l x.d
      else if h2 : i.1 < x.U₁.length + 1 + x.U₂.length then x.U₂[i.1 - (x.U₁.length + 1)]'(by omega)
      else if h3 : i.1 < x.jL.1 then x.V₁[i.1 - (x.U₁.length + 1 + x.U₂.length)]'(by have := x.jL_val; omega)
      else if h3e : i.1 = x.jL.1 then .pair x.l (!x.d)
      else x.V₂[i.1 - (x.jL.1 + 1)]'(by have := lt_of_lt_of_eq i.2 x.W_len; have := x.jL_val; omega) :=
  getElem_six x.U₁ x.U₂ x.V₁ x.V₂ (.pair x.l x.d) (.pair x.l (!x.d)) i.1 i.2

private lemma OppCtx.W'_get (x : OppCtx) (i : Fin x.W'.length) :
    x.W'[i] =
      if h1 : i.1 < x.U₂.length then x.U₂[i.1]
      else if h1e : i.1 = x.U₂.length then .pair x.c false
      else if h2 : i.1 < x.U₂.length + 1 + x.U₁.length then x.U₁[i.1 - (x.U₂.length + 1)]'(by omega)
      else if h3 : i.1 < x.jC.1 then x.V₂[i.1 - (x.U₂.length + 1 + x.U₁.length)]'(by have := x.jC_val; omega)
      else if h3e : i.1 = x.jC.1 then .pair x.c true
      else x.V₁[i.1 - (x.jC.1 + 1)]'(by have := lt_of_lt_of_eq i.2 x.W'_len; have := x.jC_val; omega) :=
  getElem_six_flat x.U₂ x.U₁ x.V₂ x.V₁ (.pair x.c false) (.pair x.c true) i.1 i.2

private lemma OppCtx.W_get_iL (x : OppCtx) : x.W[x.iL] = .pair x.l x.d := by
  rw [x.W_get, dif_neg (by rw [x.iL_val]; omega), dif_pos x.iL_val]

private lemma OppCtx.W_get_jL (x : OppCtx) : x.W[x.jL] = .pair x.l (!x.d) := by
  rw [x.W_get, dif_neg (by rw [x.jL_val]; omega), dif_neg (by rw [x.jL_val]; omega),
      dif_neg (by rw [x.jL_val]; omega), dif_neg (by omega), dif_pos rfl]

private lemma OppCtx.W'_get_iC (x : OppCtx) : x.W'[x.iC] = .pair x.c false := by
  rw [x.W'_get, dif_neg (by rw [x.iC_val]; omega), dif_pos x.iC_val]

private lemma OppCtx.W'_get_jC (x : OppCtx) : x.W'[x.jC] = .pair x.c true := by
  rw [x.W'_get, dif_neg (by rw [x.jC_val]; omega), dif_neg (by rw [x.jC_val]; omega),
      dif_neg (by rw [x.jC_val]; omega), dif_neg (by omega), dif_pos rfl]

private lemma OppCtx.W_l_eq (x : OppCtx) (i : Fin x.W.length) (d' : Bool) (hi : x.W[i] = .pair x.l d') :
    i = x.iL ∨ i = x.jL := by
  have hi2 := lt_of_lt_of_eq i.2 x.W_len; have hjL := x.jL_val
  rw [x.W_get] at hi; split_ifs at hi with h1 h2 h3 h4 h5
  · exact ((labelCount_eq_zero_iff x.l x.U₁).mp x.hl_U₁ ⟨i.1, h1⟩ d' hi).elim
  · exact Or.inl (Fin.ext h2)
  · exact ((labelCount_eq_zero_iff x.l x.U₂).mp x.hl_U₂ ⟨_, by omega⟩ d' hi).elim
  · exact ((labelCount_eq_zero_iff x.l x.V₁).mp x.hl_V₁ ⟨_, by omega⟩ d' hi).elim
  · exact Or.inr (Fin.ext h5)
  · exact ((labelCount_eq_zero_iff x.l x.V₂).mp x.hl_V₂ ⟨_, by omega⟩ d' hi).elim

private lemma OppCtx.W'_c_eq (x : OppCtx) (i : Fin x.W'.length) (d' : Bool) (hi : x.W'[i] = .pair x.c d') :
    i = x.iC ∨ i = x.jC := by
  have hi2 := lt_of_lt_of_eq i.2 x.W'_len; have hjC := x.jC_val
  rw [x.W'_get] at hi; split_ifs at hi with h1 h2 h3 h4 h5
  · exact ((labelCount_eq_zero_iff x.c x.U₂).mp x.hc_U₂ ⟨i.1, h1⟩ d' hi).elim
  · exact Or.inl (Fin.ext h2)
  · exact ((labelCount_eq_zero_iff x.c x.U₁).mp x.hc_U₁ ⟨_, by omega⟩ d' hi).elim
  · exact ((labelCount_eq_zero_iff x.c x.V₂).mp x.hc_V₂ ⟨_, by omega⟩ d' hi).elim
  · exact Or.inr (Fin.ext h5)
  · exact ((labelCount_eq_zero_iff x.c x.V₁).mp x.hc_V₁ ⟨_, by omega⟩ d' hi).elim

private def OppCtx.psi (x : OppCtx) (k : Fin x.W'.length) : Fin x.W.length :=
  ⟨if k.1 ≤ x.U₂.length then x.U₁.length + 1 + k.1
   else if k.1 ≤ x.U₂.length + 1 + x.U₁.length then k.1 - (x.U₂.length + 1)
   else if k.1 < x.jC.1 then x.jL.1 + 1 + (k.1 - (x.U₂.length + 1 + x.U₁.length))
   else if k.1 = x.jC.1 then 0
   else x.U₁.length + 1 + x.U₂.length + (k.1 - (x.jC.1 + 1)), by
    have hk := lt_of_lt_of_eq k.2 x.W'_len; have hW := x.W_len; have hjL := x.jL_val; have hjC := x.jC_val; split_ifs <;> omega⟩

private def OppCtx.phi (x : OppCtx) (k : Fin x.W.length) : Fin x.W'.length :=
  ⟨if k.1 ≤ x.U₁.length then x.U₂.length + 1 + k.1
   else if k.1 ≤ x.U₁.length + x.U₂.length then k.1 - (x.U₁.length + 1)
   else if k.1 = x.U₁.length + 1 + x.U₂.length then x.U₂.length
   else if k.1 < x.jL.1 then x.jC.1 + 1 + (k.1 - (x.U₁.length + 1 + x.U₂.length))
   else if k.1 = x.jL.1 then 0
   else x.U₂.length + 1 + x.U₁.length + (k.1 - (x.jL.1 + 1)), by
    have hk := lt_of_lt_of_eq k.2 x.W_len; have hW' := x.W'_len; have hjL := x.jL_val; have hjC := x.jC_val; split_ifs <;> omega⟩

private def OppCtx.sSlot (x : OppCtx) (i : Fin x.W.length) : Fin x.W'.length :=
  ⟨if i.1 < x.U₁.length then x.U₂.length + 1 + i.1
   else if i.1 = x.U₁.length then x.U₂.length
   else if i.1 < x.U₁.length + 1 + x.U₂.length then i.1 - (x.U₁.length + 1)
   else if i.1 < x.jL.1 then x.jC.1 + 1 + (i.1 - (x.U₁.length + 1 + x.U₂.length))
   else if i.1 = x.jL.1 then x.jC.1
   else x.U₂.length + 1 + x.U₁.length + (i.1 - (x.jL.1 + 1)), by
    have hi := lt_of_lt_of_eq i.2 x.W_len; have hW' := x.W'_len; have hjL := x.jL_val; have hjC := x.jC_val; split_ifs <;> omega⟩

private def OppCtx.tSlot (x : OppCtx) (i : Fin x.W'.length) : Fin x.W.length :=
  ⟨if i.1 < x.U₂.length then x.U₁.length + 1 + i.1
   else if i.1 = x.U₂.length then x.U₁.length
   else if i.1 < x.U₂.length + 1 + x.U₁.length then i.1 - (x.U₂.length + 1)
   else if i.1 < x.jC.1 then x.jL.1 + 1 + (i.1 - (x.U₂.length + 1 + x.U₁.length))
   else if i.1 = x.jC.1 then x.jL.1
   else x.U₁.length + 1 + x.U₂.length + (i.1 - (x.jC.1 + 1)), by
    have hi := lt_of_lt_of_eq i.2 x.W'_len; have hW := x.W_len; have hjL := x.jL_val; have hjC := x.jC_val; split_ifs <;> omega⟩

private lemma OppCtx.sSlot_inj (x : OppCtx) : Function.Injective x.sSlot := by
  intro a b h
  have hv := congrArg Fin.val h
  have ha := lt_of_lt_of_eq a.2 x.W_len; have hb := lt_of_lt_of_eq b.2 x.W_len
  have hjL := x.jL_val; have hjC := x.jC_val
  dsimp [OppCtx.sSlot] at hv
  ext; split_ifs at hv <;> omega

private lemma OppCtx.tSlot_inj (x : OppCtx) : Function.Injective x.tSlot := by
  intro a b h
  have hv := congrArg Fin.val h
  have ha := lt_of_lt_of_eq a.2 x.W'_len; have hb := lt_of_lt_of_eq b.2 x.W'_len
  have hjL := x.jL_val; have hjC := x.jC_val
  dsimp [OppCtx.tSlot] at hv
  ext; split_ifs at hv <;> omega

private lemma OppCtx.W'_c_adj_src (x : OppCtx) :
    VertEq x.W' x.hW' ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ x.jC := by
  have hne : x.iC ≠ x.jC := fun h => by have := congrArg Fin.val h; have := x.iC_val; have := x.jC_val; omega
  have h := vertEq_pair_src (hL := x.hW') hne x.W'_get_iC x.W'_get_jC
  have he1 : edgeSrc x.hW' x.iC false = ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ := by
    ext; dsimp [edgeSrc]; rw [cNext_val]; have := x.iC_val; have := x.W'_len; split_ifs <;> omega
  have he2 : edgeSrc x.hW' x.jC true = x.jC := rfl
  rwa [he1, he2] at h

private lemma OppCtx.W'_c_adj_dst (x : OppCtx) :
    VertEq x.W' x.hW' x.iC (cNext x.hW' x.jC) := by
  have hne : x.iC ≠ x.jC := fun h => by have := congrArg Fin.val h; have := x.iC_val; have := x.jC_val; omega
  exact vertEq_pair_dst (hL := x.hW') hne x.W'_get_iC x.W'_get_jC

private lemma OppCtx.W_l_adj_1 (x : OppCtx) :
    VertEq x.W x.hW x.iL (cNext x.hW x.jL) := by
  have hne : x.iL ≠ x.jL := fun h => by have := congrArg Fin.val h; have := x.iL_val; have := x.jL_val; omega
  cases hd : x.d
  · have h := vertEq_pair_dst (hL := x.hW) hne (hd ▸ x.W_get_iL) (hd ▸ x.W_get_jL)
    simpa [edgeDst] using h
  · have h := vertEq_pair_src (hL := x.hW) hne (hd ▸ x.W_get_iL) (hd ▸ x.W_get_jL)
    simpa [edgeSrc] using h

private lemma OppCtx.W_l_adj_2 (x : OppCtx) :
    VertEq x.W x.hW (cNext x.hW x.iL) x.jL := by
  have hne : x.iL ≠ x.jL := fun h => by have := congrArg Fin.val h; have := x.iL_val; have := x.jL_val; omega
  cases hd : x.d
  · have h := vertEq_pair_src (hL := x.hW) hne (hd ▸ x.W_get_iL) (hd ▸ x.W_get_jL)
    simpa [edgeSrc] using h
  · have h := vertEq_pair_dst (hL := x.hW) hne (hd ▸ x.W_get_iL) (hd ▸ x.W_get_jL)
    simpa [edgeDst] using h

private lemma OppCtx.W'_get_sSlot (x : OppCtx) (i : Fin x.W.length) (hi1 : i ≠ x.iL) (hi2 : i ≠ x.jL) :
    x.W'[x.sSlot i] = x.W[i] := by
  have hne1 : i.1 ≠ x.U₁.length := fun h => hi1 (Fin.ext h)
  have hne2 : i.1 ≠ x.jL.1 := fun h => hi2 (Fin.ext h)
  have hi := lt_of_lt_of_eq i.2 x.W_len; have hjL := x.jL_val; have hjC := x.jC_val
  rw [x.W'_get, x.W_get]
  by_cases h1 : i.1 < x.U₁.length
  · have hs : (x.sSlot i).1 = x.U₂.length + 1 + i.1 := by dsimp [OppCtx.sSlot]; rw [if_pos h1]
    rw [dif_pos h1, dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega), dif_pos (by rw [hs]; omega)]
    congr 1; rw [hs]; omega
  · by_cases h2 : i.1 < x.U₁.length + 1 + x.U₂.length
    · have hs : (x.sSlot i).1 = i.1 - (x.U₁.length + 1) := by
        dsimp [OppCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_pos h2]
      rw [dif_neg h1, dif_neg hne1, dif_pos h2, dif_pos (by rw [hs]; omega)]
      congr 1
    · by_cases h3 : i.1 < x.jL.1
      · have hs : (x.sSlot i).1 = x.jC.1 + 1 + (i.1 - (x.U₁.length + 1 + x.U₂.length)) := by
          dsimp [OppCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_pos h3]
        rw [dif_neg h1, dif_neg hne1, dif_neg h2, dif_pos h3,
            dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega),
            dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega)]
        congr 1; rw [hs]; omega
      · have hs : (x.sSlot i).1 = x.U₂.length + 1 + x.U₁.length + (i.1 - (x.jL.1 + 1)) := by
          dsimp [OppCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_neg h3, if_neg hne2]
        rw [dif_neg h1, dif_neg hne1, dif_neg h2, dif_neg h3, dif_neg hne2,
            dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega), dif_pos (by rw [hs]; omega)]
        congr 1; rw [hs]; omega

private lemma OppCtx.W_get_tSlot (x : OppCtx) (i : Fin x.W'.length) (hi1 : i ≠ x.iC) (hi2 : i ≠ x.jC) :
    x.W[x.tSlot i] = x.W'[i] := by
  have hne1 : i.1 ≠ x.U₂.length := fun h => hi1 (Fin.ext h)
  have hne2 : i.1 ≠ x.jC.1 := fun h => hi2 (Fin.ext h)
  have hi := lt_of_lt_of_eq i.2 x.W'_len; have hjL := x.jL_val; have hjC := x.jC_val
  rw [x.W_get, x.W'_get]
  by_cases h1 : i.1 < x.U₂.length
  · have ht : (x.tSlot i).1 = x.U₁.length + 1 + i.1 := by dsimp [OppCtx.tSlot]; rw [if_pos h1]
    rw [dif_pos h1, dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega), dif_pos (by rw [ht]; omega)]
    congr 1; rw [ht]; omega
  · by_cases h2 : i.1 < x.U₂.length + 1 + x.U₁.length
    · have ht : (x.tSlot i).1 = i.1 - (x.U₂.length + 1) := by
        dsimp [OppCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_pos h2]
      rw [dif_neg h1, dif_neg hne1, dif_pos h2, dif_pos (by rw [ht]; omega)]
      congr 1
    · by_cases h3 : i.1 < x.jC.1
      · have ht : (x.tSlot i).1 = x.jL.1 + 1 + (i.1 - (x.U₂.length + 1 + x.U₁.length)) := by
          dsimp [OppCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_pos h3]
        rw [dif_neg h1, dif_neg hne1, dif_neg h2, dif_pos h3,
            dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega),
            dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega)]
        congr 1; rw [ht]; omega
      · have ht : (x.tSlot i).1 = x.U₁.length + 1 + x.U₂.length + (i.1 - (x.jC.1 + 1)) := by
          dsimp [OppCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_neg h3, if_neg hne2]
        rw [dif_neg h1, dif_neg hne1, dif_neg h2, dif_neg h3, dif_neg hne2,
            dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega), dif_pos (by rw [ht]; omega)]
        congr 1; rw [ht]; omega

private lemma OppCtx.phi_sSlot (x : OppCtx) (i : Fin x.W.length) (hi1 : i ≠ x.iL) (hi2 : i ≠ x.jL) :
    VertEq x.W' x.hW' (x.phi i) (x.sSlot i) ∧
    VertEq x.W' x.hW' (x.phi (cNext x.hW i)) (cNext x.hW' (x.sSlot i)) := by
  have hne1 : i.1 ≠ x.U₁.length := fun h => hi1 (Fin.ext h)
  have hne2 : i.1 ≠ x.jL.1 := fun h => hi2 (Fin.ext h)
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  have hi := lt_of_lt_of_eq i.2 x.W_len
  by_cases h1 : i.1 < x.U₁.length
  · have hs : (x.sSlot i).1 = x.U₂.length + 1 + i.1 := by dsimp [OppCtx.sSlot]; rw [if_pos h1]
    have hp : (x.phi i).1 = x.U₂.length + 1 + i.1 := by dsimp [OppCtx.phi]; rw [if_pos (by omega)]
    have hn : (cNext x.hW i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
    have hpn : (x.phi (cNext x.hW i)).1 = x.U₂.length + 1 + (i.1 + 1) := by dsimp [OppCtx.phi]; rw [hn, if_pos (by omega)]
    have hsn : (cNext x.hW' (x.sSlot i)).1 = x.U₂.length + 1 + (i.1 + 1) := by rw [cNext_val, hs, if_pos (by omega)]; omega
    exact ⟨Fin.ext (hp.trans hs.symm) ▸ Relation.EqvGen.refl _, Fin.ext (hpn.trans hsn.symm) ▸ Relation.EqvGen.refl _⟩
  · by_cases h2 : i.1 < x.U₁.length + 1 + x.U₂.length
    · have hs : (x.sSlot i).1 = i.1 - (x.U₁.length + 1) := by dsimp [OppCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_pos h2]
      have hp : (x.phi i).1 = i.1 - (x.U₁.length + 1) := by dsimp [OppCtx.phi]; rw [if_neg (by omega), if_pos (by omega)]
      have hn : (cNext x.hW i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
      have hsn : (cNext x.hW' (x.sSlot i)).1 = i.1 - (x.U₁.length + 1) + 1 := by rw [cNext_val, hs, if_pos (by omega)]
      have hpn : (x.phi (cNext x.hW i)).1 = i.1 - (x.U₁.length + 1) + 1 := by
        dsimp [OppCtx.phi]; rw [hn, if_neg (by omega)]
        by_cases hlt : i.1 + 1 ≤ x.U₁.length + x.U₂.length
        · rw [if_pos hlt]; omega
        · rw [if_neg hlt, if_pos (by omega)]; omega
      exact ⟨Fin.ext (hp.trans hs.symm) ▸ Relation.EqvGen.refl _, Fin.ext (hpn.trans hsn.symm) ▸ Relation.EqvGen.refl _⟩
    · by_cases h3 : i.1 < x.jL.1
      · have hs : (x.sSlot i).1 = x.jC.1 + 1 + (i.1 - (x.U₁.length + 1 + x.U₂.length)) := by
          dsimp [OppCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_pos h3]
        have hn : (cNext x.hW i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
        constructor
        · by_cases hfst : i.1 = x.U₁.length + 1 + x.U₂.length
          · have hp : x.phi i = x.iC := by ext; dsimp [OppCtx.phi]; rw [if_neg (by omega), if_neg (by omega), if_pos hfst, hiC]
            have hsc : x.sSlot i = cNext x.hW' x.jC := by ext; rw [hs, cNext_val, if_pos (by omega)]; omega
            rw [hp, hsc]; exact x.W'_c_adj_dst
          · have hp : (x.phi i).1 = (x.sSlot i).1 := by
              rw [hs]; dsimp [OppCtx.phi]; rw [if_neg (by omega), if_neg (by omega), if_neg hfst, if_pos h3]
            exact Fin.ext hp ▸ Relation.EqvGen.refl _
        · by_cases hlst : i.1 + 1 = x.jL.1
          · have hpn : (x.phi (cNext x.hW i)).1 = 0 := by
              dsimp [OppCtx.phi]; rw [hn, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hlst]
            have hsn : (cNext x.hW' (x.sSlot i)).1 = 0 := by rw [cNext_val, hs, if_neg (by omega)]
            exact Fin.ext (hpn.trans hsn.symm) ▸ Relation.EqvGen.refl _
          · have hpn : (x.phi (cNext x.hW i)).1 = x.jC.1 + 1 + (i.1 + 1 - (x.U₁.length + 1 + x.U₂.length)) := by
              dsimp [OppCtx.phi]; rw [hn, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have hsn : (cNext x.hW' (x.sSlot i)).1 = x.jC.1 + 1 + (i.1 + 1 - (x.U₁.length + 1 + x.U₂.length)) := by
              rw [cNext_val, hs, if_pos (by omega)]; omega
            exact Fin.ext (hpn.trans hsn.symm) ▸ Relation.EqvGen.refl _
      · have hs : (x.sSlot i).1 = x.U₂.length + 1 + x.U₁.length + (i.1 - (x.jL.1 + 1)) := by
          dsimp [OppCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_neg h3, if_neg hne2]
        have hp : (x.phi i).1 = (x.sSlot i).1 := by
          rw [hs]; dsimp [OppCtx.phi]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        constructor
        · exact Fin.ext hp ▸ Relation.EqvGen.refl _
        · by_cases hlst : i.1 + 1 = x.W.length
          · have hn : (cNext x.hW i).1 = 0 := by rw [cNext_val, if_neg (by omega)]
            have hpn : x.phi (cNext x.hW i) = ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ := by
              ext; dsimp [OppCtx.phi]; rw [hn, if_pos (by omega)]
            have hsn : cNext x.hW' (x.sSlot i) = x.jC := by ext; rw [cNext_val, hs, if_pos (by omega)]; omega
            rw [hpn, hsn]; exact x.W'_c_adj_src
          · have hn : (cNext x.hW i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
            have hpn : (x.phi (cNext x.hW i)).1 = x.U₂.length + 1 + x.U₁.length + (i.1 + 1 - (x.jL.1 + 1)) := by
              dsimp [OppCtx.phi]; rw [hn, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            have hsn : (cNext x.hW' (x.sSlot i)).1 = x.U₂.length + 1 + x.U₁.length + (i.1 + 1 - (x.jL.1 + 1)) := by
              rw [cNext_val, hs, if_pos (by omega)]; omega
            exact Fin.ext (hpn.trans hsn.symm) ▸ Relation.EqvGen.refl _

private lemma OppCtx.psi_tSlot (x : OppCtx) (i : Fin x.W'.length) (hi1 : i ≠ x.iC) (hi2 : i ≠ x.jC) :
    VertEq x.W x.hW (x.psi i) (x.tSlot i) ∧
    VertEq x.W x.hW (x.psi (cNext x.hW' i)) (cNext x.hW (x.tSlot i)) := by
  have hne1 : i.1 ≠ x.U₂.length := fun h => hi1 (Fin.ext h)
  have hne2 : i.1 ≠ x.jC.1 := fun h => hi2 (Fin.ext h)
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  have hi := lt_of_lt_of_eq i.2 x.W'_len
  by_cases h1 : i.1 < x.U₂.length
  · have ht : (x.tSlot i).1 = x.U₁.length + 1 + i.1 := by dsimp [OppCtx.tSlot]; rw [if_pos h1]
    have hp : (x.psi i).1 = x.U₁.length + 1 + i.1 := by dsimp [OppCtx.psi]; rw [if_pos (by omega)]
    have hn : (cNext x.hW' i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
    have hpn : (x.psi (cNext x.hW' i)).1 = x.U₁.length + 1 + (i.1 + 1) := by dsimp [OppCtx.psi]; rw [hn, if_pos (by omega)]
    have htn : (cNext x.hW (x.tSlot i)).1 = x.U₁.length + 1 + (i.1 + 1) := by rw [cNext_val, ht, if_pos (by omega)]; omega
    exact ⟨Fin.ext (hp.trans ht.symm) ▸ Relation.EqvGen.refl _, Fin.ext (hpn.trans htn.symm) ▸ Relation.EqvGen.refl _⟩
  · by_cases h2 : i.1 < x.U₂.length + 1 + x.U₁.length
    · have ht : (x.tSlot i).1 = i.1 - (x.U₂.length + 1) := by dsimp [OppCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_pos h2]
      have hp : (x.psi i).1 = i.1 - (x.U₂.length + 1) := by dsimp [OppCtx.psi]; rw [if_neg (by omega), if_pos (by omega)]
      have hn : (cNext x.hW' i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
      have hpn : (x.psi (cNext x.hW' i)).1 = i.1 + 1 - (x.U₂.length + 1) := by dsimp [OppCtx.psi]; rw [hn, if_neg (by omega), if_pos (by omega)]
      have htn : (cNext x.hW (x.tSlot i)).1 = i.1 + 1 - (x.U₂.length + 1) := by rw [cNext_val, ht, if_pos (by omega)]; omega
      exact ⟨Fin.ext (hp.trans ht.symm) ▸ Relation.EqvGen.refl _, Fin.ext (hpn.trans htn.symm) ▸ Relation.EqvGen.refl _⟩
    · by_cases h3 : i.1 < x.jC.1
      · have ht : (x.tSlot i).1 = x.jL.1 + 1 + (i.1 - (x.U₂.length + 1 + x.U₁.length)) := by
          dsimp [OppCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_pos h3]
        have hn : (cNext x.hW' i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
        constructor
        · by_cases hfst : i.1 = x.U₂.length + 1 + x.U₁.length
          · have hp : x.psi i = x.iL := by ext; dsimp [OppCtx.psi]; rw [if_neg (by omega), if_pos (by omega), hiL]; omega
            have htc : x.tSlot i = cNext x.hW x.jL := by ext; rw [ht, cNext_val, if_pos (by omega)]; omega
            rw [hp, htc]; exact x.W_l_adj_1
          · have hp : (x.psi i).1 = (x.tSlot i).1 := by
              rw [ht]; dsimp [OppCtx.psi]; rw [if_neg (by omega), if_neg (by omega), if_pos h3]
            exact Fin.ext hp ▸ Relation.EqvGen.refl _
        · by_cases hlst : i.1 + 1 = x.jC.1
          · have hpn : (x.psi (cNext x.hW' i)).1 = 0 := by
              dsimp [OppCtx.psi]; rw [hn, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hlst]
            have htn : (cNext x.hW (x.tSlot i)).1 = 0 := by rw [cNext_val, ht, if_neg (by omega)]
            exact Fin.ext (hpn.trans htn.symm) ▸ Relation.EqvGen.refl _
          · have hpn : (x.psi (cNext x.hW' i)).1 = x.jL.1 + 1 + (i.1 + 1 - (x.U₂.length + 1 + x.U₁.length)) := by
              dsimp [OppCtx.psi]; rw [hn, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have htn : (cNext x.hW (x.tSlot i)).1 = x.jL.1 + 1 + (i.1 + 1 - (x.U₂.length + 1 + x.U₁.length)) := by
              rw [cNext_val, ht, if_pos (by omega)]; omega
            exact Fin.ext (hpn.trans htn.symm) ▸ Relation.EqvGen.refl _
      · have ht : (x.tSlot i).1 = x.U₁.length + 1 + x.U₂.length + (i.1 - (x.jC.1 + 1)) := by
          dsimp [OppCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_neg h3, if_neg hne2]
        have hp : (x.psi i).1 = (x.tSlot i).1 := by
          rw [ht]; dsimp [OppCtx.psi]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        constructor
        · exact Fin.ext hp ▸ Relation.EqvGen.refl _
        · by_cases hlst : i.1 + 1 = x.W'.length
          · have hn : (cNext x.hW' i).1 = 0 := by rw [cNext_val, if_neg (by omega)]
            have hpn : x.psi (cNext x.hW' i) = cNext x.hW x.iL := by
              ext; dsimp [OppCtx.psi]; rw [hn, if_pos (by omega), cNext_val, if_pos (by omega)]; omega
            have htn : cNext x.hW (x.tSlot i) = x.jL := by ext; rw [cNext_val, ht, if_pos (by omega)]; omega
            rw [hpn, htn]; exact x.W_l_adj_2
          · have hn : (cNext x.hW' i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
            have hpn : (x.psi (cNext x.hW' i)).1 = x.U₁.length + 1 + x.U₂.length + (i.1 + 1 - (x.jC.1 + 1)) := by
              dsimp [OppCtx.psi]; rw [hn, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            have htn : (cNext x.hW (x.tSlot i)).1 = x.U₁.length + 1 + x.U₂.length + (i.1 + 1 - (x.jC.1 + 1)) := by
              rw [cNext_val, ht, if_pos (by omega)]; omega
            exact Fin.ext (hpn.trans htn.symm) ▸ Relation.EqvGen.refl _

private lemma OppCtx.phi_sound (x : OppCtx) {u v : Fin x.W.length} (h : VertEq x.W x.hW u v) :
    VertEq x.W' x.hW' (x.phi u) (x.phi v) := by
  refine vertEq_map x.phi ?_ h
  rintro a b ⟨i, j, l', d₁, d₂, hij, hi, hj, hab⟩
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  by_cases hl' : l' = x.l
  · subst hl'
    have h1 : VertEq x.W' x.hW' (x.phi x.iL) (x.phi (cNext x.hW x.jL)) := by
      have hp1 : (x.phi x.iL).1 = x.U₂.length + 1 + x.U₁.length := by dsimp [OppCtx.phi]; rw [if_pos (by omega), hiL]
      by_cases hv2 : 0 < x.V₂.length
      · have hn : (cNext x.hW x.jL).1 = x.jL.1 + 1 := by rw [cNext_val, if_pos (by omega)]
        have hp2 : (x.phi (cNext x.hW x.jL)).1 = x.U₂.length + 1 + x.U₁.length := by
          dsimp [OppCtx.phi]; rw [hn, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
        exact Fin.ext (hp1.trans hp2.symm) ▸ Relation.EqvGen.refl _
      · have hn : (cNext x.hW x.jL).1 = 0 := by rw [cNext_val, if_neg (by omega)]
        have hq1 : x.phi x.iL = x.jC := Fin.ext (by omega)
        have hq2 : x.phi (cNext x.hW x.jL) = ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ := by
          ext; dsimp [OppCtx.phi]; rw [hn, if_pos (by omega)]
        rw [hq1, hq2]; exact x.W'_c_adj_src.symm
    have h2 : VertEq x.W' x.hW' (x.phi (cNext x.hW x.iL)) (x.phi x.jL) := by
      have hn : (cNext x.hW x.iL).1 = x.U₁.length + 1 := by rw [cNext_val, if_pos (by omega)]; omega
      by_cases hv1 : 0 < x.V₁.length
      · have hp2 : (x.phi x.jL).1 = 0 := by
          dsimp [OppCtx.phi]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        have hp1 : (x.phi (cNext x.hW x.iL)).1 = 0 := by
          dsimp [OppCtx.phi]; rw [hn, if_neg (by omega)]
          by_cases hu2 : 0 < x.U₂.length
          · rw [if_pos (by omega)]; omega
          · rw [if_neg (by omega), if_pos (by omega)]; omega
        exact Fin.ext (hp1.trans hp2.symm) ▸ Relation.EqvGen.refl _
      · have hp2 : x.phi x.jL = x.iC := by
          ext; dsimp [OppCtx.phi]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hiC]
        by_cases hu2 : 0 < x.U₂.length
        · have hp1 : x.phi (cNext x.hW x.iL) = cNext x.hW' x.jC := by
            ext; dsimp [OppCtx.phi]; rw [hn, if_neg (by omega), if_pos (by omega), cNext_val, if_neg (by omega)]; omega
          rw [hp1, hp2]; exact x.W'_c_adj_dst.symm
        · have hp1 : x.phi (cNext x.hW x.iL) = x.iC := by
            ext; dsimp [OppCtx.phi]; rw [hn, if_neg (by omega), if_neg (by omega), if_pos (by omega), hiC]
          rw [hp1, hp2]; exact Relation.EqvGen.refl _
    rcases x.W_l_eq i d₁ hi with rfl | rfl <;> rcases x.W_l_eq j d₂ hj with rfl | rfl
    · exact (hij rfl).elim
    · rw [x.W_get_iL] at hi; injection hi with _ hd1; rw [x.W_get_jL] at hj; injection hj with _ hd2; subst hd1; subst hd2
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases x.d; exact h2; exact h1
      · cases x.d; exact h1; exact h2
    · rw [x.W_get_jL] at hi; injection hi with _ hd1; rw [x.W_get_iL] at hj; injection hj with _ hd2; subst hd1; subst hd2
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases x.d; exact h2.symm; exact h1.symm
      · cases x.d; exact h1.symm; exact h2.symm
    · exact (hij rfl).elim
  · have hi1 : i ≠ x.iL := fun h => by subst h; rw [x.W_get_iL] at hi; injection hi with h; exact hl' h.symm
    have hi2 : i ≠ x.jL := fun h => by subst h; rw [x.W_get_jL] at hi; injection hi with h; exact hl' h.symm
    have hj1 : j ≠ x.iL := fun h => by subst h; rw [x.W_get_iL] at hj; injection hj with h; exact hl' h.symm
    have hj2 : j ≠ x.jL := fun h => by subst h; rw [x.W_get_jL] at hj; injection hj with h; exact hl' h.symm
    have ⟨his, hid⟩ := x.phi_sSlot i hi1 hi2
    have ⟨hjs, hjd⟩ := x.phi_sSlot j hj1 hj2
    have hsi : x.W'[x.sSlot i] = .pair l' d₁ := (x.W'_get_sSlot i hi1 hi2).trans hi
    have hsj : x.W'[x.sSlot j] = .pair l' d₂ := (x.W'_get_sSlot j hj1 hj2).trans hj
    have hsne : x.sSlot i ≠ x.sSlot j := fun h => hij (x.sSlot_inj h)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ha' : VertEq x.W' x.hW' (x.phi (edgeSrc x.hW i d₁)) (edgeSrc x.hW' (x.sSlot i) d₁) := by cases d₁; exact hid; exact his
      have hb' : VertEq x.W' x.hW' (x.phi (edgeSrc x.hW j d₂)) (edgeSrc x.hW' (x.sSlot j) d₂) := by cases d₂; exact hjd; exact hjs
      exact ha'.trans ((vertEq_pair_src (hL := x.hW') hsne hsi hsj).trans hb'.symm)
    · have ha' : VertEq x.W' x.hW' (x.phi (edgeDst x.hW i d₁)) (edgeDst x.hW' (x.sSlot i) d₁) := by cases d₁; exact his; exact hid
      have hb' : VertEq x.W' x.hW' (x.phi (edgeDst x.hW j d₂)) (edgeDst x.hW' (x.sSlot j) d₂) := by cases d₂; exact hjs; exact hjd
      exact ha'.trans ((vertEq_pair_dst (hL := x.hW') hsne hsi hsj).trans hb'.symm)

private lemma OppCtx.psi_sound (x : OppCtx) {u v : Fin x.W'.length} (h : VertEq x.W' x.hW' u v) :
    VertEq x.W x.hW (x.psi u) (x.psi v) := by
  refine vertEq_map x.psi ?_ h
  rintro a b ⟨i, j, l', d₁, d₂, hij, hi, hj, hab⟩
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  by_cases hc' : l' = x.c
  · subst hc'
    have h1 : VertEq x.W x.hW (x.psi (cNext x.hW' x.iC)) (x.psi x.jC) := by
      have hn : (cNext x.hW' x.iC).1 = x.U₂.length + 1 := by rw [cNext_val, if_pos (by omega)]; omega
      have hp1 : (x.psi (cNext x.hW' x.iC)).1 = 0 := by dsimp [OppCtx.psi]; rw [hn, if_neg (by omega), if_pos (by omega)]; omega
      by_cases hv2 : 0 < x.V₂.length
      · have hp2 : (x.psi x.jC).1 = 0 := by
          dsimp [OppCtx.psi]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        exact Fin.ext (hp1.trans hp2.symm) ▸ Relation.EqvGen.refl _
      · have hq1 : x.psi (cNext x.hW' x.iC) = cNext x.hW x.jL := by ext; rw [hp1, cNext_val, if_neg (by omega)]
        have hq2 : x.psi x.jC = x.iL := by
          ext; dsimp [OppCtx.psi]; rw [if_neg (by omega), if_pos (by omega), hiL]; omega
        rw [hq1, hq2]; exact x.W_l_adj_1.symm
    have h2 : VertEq x.W x.hW (x.psi x.iC) (x.psi (cNext x.hW' x.jC)) := by
      have hp1 : (x.psi x.iC).1 = x.U₁.length + 1 + x.U₂.length := by dsimp [OppCtx.psi]; rw [if_pos (by omega), hiC]
      by_cases hv1 : 0 < x.V₁.length
      · have hn : (cNext x.hW' x.jC).1 = x.jC.1 + 1 := by rw [cNext_val, if_pos (by omega)]
        have hp2 : (x.psi (cNext x.hW' x.jC)).1 = x.U₁.length + 1 + x.U₂.length := by
          dsimp [OppCtx.psi]; rw [hn, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
        exact Fin.ext (hp1.trans hp2.symm) ▸ Relation.EqvGen.refl _
      · have hn : (cNext x.hW' x.jC).1 = 0 := by rw [cNext_val, if_neg (by omega)]
        have hq1 : x.psi x.iC = x.jL := Fin.ext (by omega)
        have hq2 : x.psi (cNext x.hW' x.jC) = cNext x.hW x.iL := by
          ext; dsimp [OppCtx.psi]; rw [hn, if_pos (by omega), cNext_val, if_pos (by omega)]; omega
        rw [hq1, hq2]; exact x.W_l_adj_2.symm
    rcases x.W'_c_eq i d₁ hi with rfl | rfl <;> rcases x.W'_c_eq j d₂ hj with rfl | rfl
    · exact (hij rfl).elim
    · rw [x.W'_get_iC] at hi; injection hi with _ hd1; rw [x.W'_get_jC] at hj; injection hj with _ hd2; subst hd1; subst hd2
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1; exact h2
    · rw [x.W'_get_jC] at hi; injection hi with _ hd1; rw [x.W'_get_iC] at hj; injection hj with _ hd2; subst hd1; subst hd2
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1.symm; exact h2.symm
    · exact (hij rfl).elim
  · have hi1 : i ≠ x.iC := fun h => by subst h; rw [x.W'_get_iC] at hi; injection hi with h; exact hc' h.symm
    have hi2 : i ≠ x.jC := fun h => by subst h; rw [x.W'_get_jC] at hi; injection hi with h; exact hc' h.symm
    have hj1 : j ≠ x.iC := fun h => by subst h; rw [x.W'_get_iC] at hj; injection hj with h; exact hc' h.symm
    have hj2 : j ≠ x.jC := fun h => by subst h; rw [x.W'_get_jC] at hj; injection hj with h; exact hc' h.symm
    have ⟨his, hid⟩ := x.psi_tSlot i hi1 hi2
    have ⟨hjs, hjd⟩ := x.psi_tSlot j hj1 hj2
    have hti : x.W[x.tSlot i] = .pair l' d₁ := (x.W_get_tSlot i hi1 hi2).trans hi
    have htj : x.W[x.tSlot j] = .pair l' d₂ := (x.W_get_tSlot j hj1 hj2).trans hj
    have htne : x.tSlot i ≠ x.tSlot j := fun h => hij (x.tSlot_inj h)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ha' : VertEq x.W x.hW (x.psi (edgeSrc x.hW' i d₁)) (edgeSrc x.hW (x.tSlot i) d₁) := by cases d₁; exact hid; exact his
      have hb' : VertEq x.W x.hW (x.psi (edgeSrc x.hW' j d₂)) (edgeSrc x.hW (x.tSlot j) d₂) := by cases d₂; exact hjd; exact hjs
      exact ha'.trans ((vertEq_pair_src (hL := x.hW) htne hti htj).trans hb'.symm)
    · have ha' : VertEq x.W x.hW (x.psi (edgeDst x.hW' i d₁)) (edgeDst x.hW (x.tSlot i) d₁) := by cases d₁; exact his; exact hid
      have hb' : VertEq x.W x.hW (x.psi (edgeDst x.hW' j d₂)) (edgeDst x.hW (x.tSlot j) d₂) := by cases d₂; exact hjs; exact hjd
      exact ha'.trans ((vertEq_pair_dst (hL := x.hW) htne hti htj).trans hb'.symm)

private lemma OppCtx.phi_psi (x : OppCtx) (a : Fin x.W'.length) :
    VertEq x.W' x.hW' (x.phi (x.psi a)) a := by
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  have ha := lt_of_lt_of_eq a.2 x.W'_len
  by_cases h1 : a.1 ≤ x.U₂.length
  · have hp : (x.psi a).1 = x.U₁.length + 1 + a.1 := by dsimp [OppCtx.psi]; rw [if_pos h1]
    suffices x.phi (x.psi a) = a by rw [this]; exact Relation.EqvGen.refl _
    ext; dsimp [OppCtx.phi]; rw [hp, if_neg (by omega)]
    by_cases hlt : a.1 < x.U₂.length
    · rw [if_pos (by omega)]; omega
    · rw [if_neg (by omega), if_pos (by omega)]; omega
  · by_cases h2 : a.1 ≤ x.U₂.length + 1 + x.U₁.length
    · have hp : (x.psi a).1 = a.1 - (x.U₂.length + 1) := by dsimp [OppCtx.psi]; rw [if_neg h1, if_pos h2]
      suffices x.phi (x.psi a) = a by rw [this]; exact Relation.EqvGen.refl _
      ext; dsimp [OppCtx.phi]; rw [hp, if_pos (by omega)]; omega
    · by_cases h3 : a.1 < x.jC.1
      · have hp : (x.psi a).1 = x.jL.1 + 1 + (a.1 - (x.U₂.length + 1 + x.U₁.length)) := by
          dsimp [OppCtx.psi]; rw [if_neg h1, if_neg h2, if_pos h3]
        suffices x.phi (x.psi a) = a by rw [this]; exact Relation.EqvGen.refl _
        ext; dsimp [OppCtx.phi]; rw [hp, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
      · by_cases h4 : a.1 = x.jC.1
        · have hp : (x.psi a).1 = 0 := by dsimp [OppCtx.psi]; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          have hq : x.phi (x.psi a) = ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ := by ext; dsimp [OppCtx.phi]; rw [hp, if_pos (by omega)]
          have hq' : VertEq x.W' x.hW' ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ a :=
            (show a = x.jC from Fin.ext h4).symm ▸ x.W'_c_adj_src
          exact hq.symm ▸ hq'
        · have hp : (x.psi a).1 = x.U₁.length + 1 + x.U₂.length + (a.1 - (x.jC.1 + 1)) := by
            dsimp [OppCtx.psi]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
          by_cases h5 : a.1 = x.jC.1 + 1
          · have hq : x.phi (x.psi a) = x.iC := by
              ext; dsimp [OppCtx.phi]; rw [hp, if_neg (by omega), if_neg (by omega), if_pos (by omega), hiC]
            have haq : a = cNext x.hW' x.jC := by ext; rw [cNext_val, if_pos (by omega)]; omega
            rw [hq, haq]; exact x.W'_c_adj_dst
          · suffices x.phi (x.psi a) = a by rw [this]; exact Relation.EqvGen.refl _
            ext; dsimp [OppCtx.phi]; rw [hp, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega

private lemma OppCtx.vertEq_iff (x : OppCtx) (a b : Fin x.W'.length) :
    VertEq x.W' x.hW' a b ↔ VertEq x.W x.hW (x.psi a) (x.psi b) :=
  ⟨x.psi_sound, fun h => (x.phi_psi a).symm.trans ((x.phi_sound h).trans (x.phi_psi b))⟩

private lemma OppCtx.oneVert (x : OppCtx) (h : OneVert x.W x.hW) : OneVert x.W' x.hW' :=
  fun a b => (x.vertEq_iff a b).mpr (h _ _)

private lemma OppCtx.isInterior (x : OppCtx) {u₀ : Fin x.W.length} (h : IsInterior x.W x.hW u₀)
    {a₀ : Fin x.W'.length} (ha₀ : VertEq x.W x.hW u₀ (x.psi a₀)) :
    IsInterior x.W' x.hW' a₀ := by
  intro v hv
  have hvv : VertEq x.W x.hW u₀ (x.psi v) := ha₀.trans (x.psi_sound hv)
  constructor
  · by_cases hv1 : v = x.iC
    · rw [hv1, x.W'_get_iC]; rfl
    · by_cases hv2 : v = x.jC
      · rw [hv2, x.W'_get_jC]; rfl
      · rw [← x.W_get_tSlot v hv1 hv2]
        exact (h _ (hvv.trans (x.psi_tSlot v hv1 hv2).1)).1
  · set p := cPrev x.hW' v with hp
    change isFree x.W'[p] = false
    by_cases hp1 : p = x.iC
    · simp only [hp1, x.W'_get_iC]; rfl
    · by_cases hp2 : p = x.jC
      · simp only [hp2, x.W'_get_jC]; rfl
      · rw [← x.W_get_tSlot p hp1 hp2]
        have hv_eq : cNext x.hW' p = v := by rw [hp, cNext_cPrev]
        have hrel := (x.psi_tSlot p hp1 hp2).2
        rw [hv_eq] at hrel
        have hnext := h _ (hvv.trans hrel)
        simpa [cPrev_cNext] using hnext.2

private lemma OppCtx.grow_vertCard (x : OppCtx) (hu1 : x.U₁.length = 1) (hu2 : x.U₂.length = 0)
    (hne01 : ¬VertEq x.W x.hW ⟨0, x.hW⟩ ⟨1, by rw [x.W_len]; omega⟩) :
    vertCard x.W x.hW ⟨0, x.hW⟩ < vertCard x.W' x.hW' ⟨1, by rw [x.W'_len]; omega⟩ := by
  classical
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  have hv2 : 0 < x.V₂.length := by
    by_contra hv0
    have h1 := x.W_l_adj_1
    have hq1 : x.iL = ⟨1, by rw [x.W_len]; omega⟩ := Fin.ext (by dsimp; omega)
    have hq2 : cNext x.hW x.jL = ⟨0, x.hW⟩ := by ext; rw [cNext_val, if_neg (by omega)]
    rw [hq1, hq2] at h1; exact hne01 h1.symm
  have hpsi1 : x.psi ⟨1, by rw [x.W'_len]; omega⟩ = ⟨0, x.hW⟩ := by
    ext; dsimp [OppCtx.psi]; rw [if_neg (by omega), if_pos (by omega)]; omega
  let S := Finset.univ.filter (fun u : Fin x.W.length => @decide (VertEq x.W x.hW ⟨0, x.hW⟩ u) (Classical.propDecidable _))
  let T := Finset.univ.filter (fun k : Fin x.W'.length => @decide (VertEq x.W' x.hW' ⟨1, by rw [x.W'_len]; omega⟩ k) (Classical.propDecidable _))
  change S.card < T.card
  let ι : Fin x.W.length → Fin x.W'.length := fun u =>
    ⟨if u.1 = 0 then 1
     else if u.1 = 1 then 0
     else if u.1 = 2 then 0
     else if u.1 < x.jL.1 then x.jC.1 + 1 + (u.1 - 2)
     else if u.1 = x.jL.1 then x.jC.1 + 1
     else 2 + (u.1 - (x.jL.1 + 1)), by
      have hu := lt_of_lt_of_eq u.2 x.W_len; split_ifs <;> omega⟩
  have hbad : ∀ u ∈ S, u.1 ≠ 1 ∧ u.1 ≠ x.jL.1 + 1 := by
    intro u hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu
    refine ⟨fun h => hne01 (by simpa [show u = ⟨1, by rw [x.W_len]; omega⟩ from Fin.ext h] using hu), fun h => ?_⟩
    have h1 := x.W_l_adj_1
    have hq1 : x.iL = ⟨1, by rw [x.W_len]; omega⟩ := Fin.ext (by dsimp; omega)
    have hq2 : cNext x.hW x.jL = u := by ext; rw [cNext_val, if_pos (by omega)]; omega
    rw [hq1, hq2] at h1; exact hne01 (hu.trans h1.symm)
  have hmem : ∀ u ∈ S, ι u ∈ T := by
    intro u hu
    have ⟨hu1', hjl1⟩ := hbad u hu; have hu2' := lt_of_lt_of_eq u.2 x.W_len
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu ⊢
    rw [x.vertEq_iff, hpsi1]
    by_cases h0 : u.1 = 0
    · have hι : (ι u).1 = 1 := by dsimp [ι]; rw [if_pos h0]
      have hp : (x.psi (ι u)).1 = u.1 := by dsimp [OppCtx.psi]; rw [hι, if_neg (by omega), if_pos (by omega)]; omega
      exact (Fin.ext hp).symm ▸ hu
    · by_cases h2 : u.1 = 2
      · have hι : (ι u).1 = 0 := by dsimp [ι]; rw [if_neg h0, if_neg hu1', if_pos h2]
        have hp : (x.psi (ι u)).1 = u.1 := by dsimp [OppCtx.psi]; rw [hι, if_pos (by omega)]; omega
        exact (Fin.ext hp).symm ▸ hu
      · by_cases h3 : u.1 < x.jL.1
        · have hι : (ι u).1 = x.jC.1 + 1 + (u.1 - 2) := by dsimp [ι]; rw [if_neg h0, if_neg hu1', if_neg h2, if_pos h3]
          have hp : (x.psi (ι u)).1 = u.1 := by
            dsimp [OppCtx.psi]; rw [hι, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
          exact (Fin.ext hp).symm ▸ hu
        · by_cases h4 : u.1 = x.jL.1
          · have hι : (ι u).1 = x.jC.1 + 1 := by dsimp [ι]; rw [if_neg h0, if_neg hu1', if_neg h2, if_neg h3, if_pos h4]
            have hp : x.psi (ι u) = cNext x.hW x.iL := by
              ext; dsimp [OppCtx.psi]; rw [hι, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), cNext_val, if_pos (by omega)]; omega
            rw [hp]; have h2' := x.W_l_adj_2; rw [show x.jL = u from Fin.ext h4.symm] at h2'
            exact hu.trans h2'.symm
          · have hι : (ι u).1 = 2 + (u.1 - (x.jL.1 + 1)) := by dsimp [ι]; rw [if_neg h0, if_neg hu1', if_neg h2, if_neg h3, if_neg h4]
            have hp : (x.psi (ι u)).1 = u.1 := by
              dsimp [OppCtx.psi]; rw [hι, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
            exact (Fin.ext hp).symm ▸ hu
  have hinj : ∀ a ∈ S, ∀ b ∈ S, ι a = ι b → a = b := by
    intro a ha b hb hab
    have ⟨ha1, ha_jl1⟩ := hbad a ha; have ⟨hb1, hb_jl1⟩ := hbad b hb
    have ha2 := lt_of_lt_of_eq a.2 x.W_len; have hb2 := lt_of_lt_of_eq b.2 x.W_len
    have hv := congrArg Fin.val hab; dsimp [ι] at hv
    ext; split_ifs at hv <;> omega
  have hsub : S.image ι ⊆ T := by intro k hk; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk; exact hmem u hu
  have hjc_T : x.jC ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [x.vertEq_iff, hpsi1]
    have hpsij : x.psi x.jC = ⟨0, x.hW⟩ := by
      ext; dsimp [OppCtx.psi]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    rw [hpsij]; exact Relation.EqvGen.refl _
  have hjc_not : x.jC ∉ S.image ι := by
    intro h; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h
    have ⟨hu1', hjl1⟩ := hbad u hu; have hu2' := lt_of_lt_of_eq u.2 x.W_len
    have hv := congrArg Fin.val heq; dsimp [ι] at hv; split_ifs at hv <;> omega
  calc S.card = (S.image ι).card := (Finset.card_image_of_injOn hinj).symm
    _ < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hjc_not (heq ▸ hjc_T)⟩)

/- General cutPaste_same corner map (mirror of OppCtx) -/

private structure SameCtx where
  U₁ : List PolyEdge
  U₂ : List PolyEdge
  V₁ : List PolyEdge
  V₂ : List PolyEdge
  l : ℕ
  c : ℕ
  d : Bool
  hl_U₁ : labelCount l U₁ = 0
  hl_U₂ : labelCount l U₂ = 0
  hl_V₁ : labelCount l V₁ = 0
  hl_V₂ : labelCount l V₂ = 0
  hc_U₁ : labelCount c U₁ = 0
  hc_U₂ : labelCount c U₂ = 0
  hc_V₁ : labelCount c V₁ = 0
  hc_V₂ : labelCount c V₂ = 0
  hcl : c ≠ l

private def SameCtx.W (x : SameCtx) : List PolyEdge :=
  (x.U₁ ++ [.pair x.l x.d] ++ x.U₂) ++ (x.V₁ ++ [.pair x.l x.d] ++ x.V₂)

private def SameCtx.W' (x : SameCtx) : List PolyEdge :=
  x.U₂ ++ [.pair x.c false] ++ x.U₁ ++ revWord x.V₁ ++ [.pair x.c false] ++ revWord x.V₂

private lemma SameCtx.W_len (x : SameCtx) :
    x.W.length = x.U₁.length + 1 + x.U₂.length + x.V₁.length + 1 + x.V₂.length := by
  simp [SameCtx.W]; omega

private lemma SameCtx.W'_len (x : SameCtx) :
    x.W'.length = x.U₁.length + 1 + x.U₂.length + x.V₁.length + 1 + x.V₂.length := by
  simp [SameCtx.W', revWord_length]; omega

private lemma SameCtx.hW (x : SameCtx) : 0 < x.W.length := by rw [x.W_len]; omega
private lemma SameCtx.hW' (x : SameCtx) : 0 < x.W'.length := by rw [x.W'_len]; omega

private def SameCtx.iL (x : SameCtx) : Fin x.W.length := ⟨x.U₁.length, by rw [x.W_len]; omega⟩
private def SameCtx.jL (x : SameCtx) : Fin x.W.length := ⟨x.U₁.length + 1 + x.U₂.length + x.V₁.length, by rw [x.W_len]; omega⟩
private def SameCtx.iC (x : SameCtx) : Fin x.W'.length := ⟨x.U₂.length, by rw [x.W'_len]; omega⟩
private def SameCtx.jC (x : SameCtx) : Fin x.W'.length := ⟨x.U₂.length + 1 + x.U₁.length + x.V₁.length, by rw [x.W'_len]; omega⟩
private lemma SameCtx.iL_val (x : SameCtx) : x.iL.1 = x.U₁.length := rfl
private lemma SameCtx.jL_val (x : SameCtx) : x.jL.1 = x.U₁.length + 1 + x.U₂.length + x.V₁.length := rfl
private lemma SameCtx.iC_val (x : SameCtx) : x.iC.1 = x.U₂.length := rfl
private lemma SameCtx.jC_val (x : SameCtx) : x.jC.1 = x.U₂.length + 1 + x.U₁.length + x.V₁.length := rfl

private lemma SameCtx.W_get (x : SameCtx) (i : Fin x.W.length) :
    x.W[i] =
      if h1 : i.1 < x.U₁.length then x.U₁[i.1]
      else if h1e : i.1 = x.U₁.length then .pair x.l x.d
      else if h2 : i.1 < x.U₁.length + 1 + x.U₂.length then x.U₂[i.1 - (x.U₁.length + 1)]'(by omega)
      else if h3 : i.1 < x.jL.1 then x.V₁[i.1 - (x.U₁.length + 1 + x.U₂.length)]'(by have := x.jL_val; omega)
      else if h3e : i.1 = x.jL.1 then .pair x.l x.d
      else x.V₂[i.1 - (x.jL.1 + 1)]'(by have := lt_of_lt_of_eq i.2 x.W_len; have := x.jL_val; omega) :=
  getElem_six x.U₁ x.U₂ x.V₁ x.V₂ (.pair x.l x.d) (.pair x.l x.d) i.1 i.2

private lemma SameCtx.W'_get (x : SameCtx) (i : Fin x.W'.length) :
    x.W'[i] =
      if h1 : i.1 < x.U₂.length then x.U₂[i.1]
      else if h1e : i.1 = x.U₂.length then .pair x.c false
      else if h2 : i.1 < x.U₂.length + 1 + x.U₁.length then x.U₁[i.1 - (x.U₂.length + 1)]'(by omega)
      else if h3 : i.1 < x.jC.1 then
        (revWord x.V₁)[i.1 - (x.U₂.length + 1 + x.U₁.length)]'(by rw [revWord_length]; have := x.jC_val; omega)
      else if h3e : i.1 = x.jC.1 then .pair x.c false
      else
        (revWord x.V₂)[i.1 - (x.jC.1 + 1)]'(by have := lt_of_lt_of_eq i.2 x.W'_len; rw [revWord_length]; have := x.jC_val; omega) := by
  have h := getElem_six_flat x.U₂ x.U₁ (revWord x.V₁) (revWord x.V₂) (.pair x.c false) (.pair x.c false) i.1 i.2
  refine h.trans ?_
  have hjC : x.jC.1 = x.U₂.length + 1 + x.U₁.length + (revWord x.V₁).length := by
    rw [SameCtx.jC_val, revWord_length]
  simp only [hjC]

private lemma SameCtx.W_get_iL (x : SameCtx) : x.W[x.iL] = .pair x.l x.d := by
  rw [x.W_get, dif_neg (by rw [x.iL_val]; omega), dif_pos x.iL_val]

private lemma SameCtx.W_get_jL (x : SameCtx) : x.W[x.jL] = .pair x.l x.d := by
  rw [x.W_get, dif_neg (by rw [x.jL_val]; omega), dif_neg (by rw [x.jL_val]; omega),
      dif_neg (by rw [x.jL_val]; omega), dif_neg (by omega), dif_pos rfl]

private lemma SameCtx.W'_get_iC (x : SameCtx) : x.W'[x.iC] = .pair x.c false := by
  rw [x.W'_get, dif_neg (by rw [x.iC_val]; omega), dif_pos x.iC_val]

private lemma SameCtx.W'_get_jC (x : SameCtx) : x.W'[x.jC] = .pair x.c false := by
  rw [x.W'_get, dif_neg (by rw [x.jC_val]; omega), dif_neg (by rw [x.jC_val]; omega),
      dif_neg (by rw [x.jC_val]; omega), dif_neg (by omega), dif_pos rfl]

private lemma SameCtx.W_l_eq (x : SameCtx) (i : Fin x.W.length) (d' : Bool) (hi : x.W[i] = .pair x.l d') :
    i = x.iL ∨ i = x.jL := by
  have hi2 := lt_of_lt_of_eq i.2 x.W_len; have hjL := x.jL_val
  rw [x.W_get] at hi; split_ifs at hi with h1 h2 h3 h4 h5
  · exact ((labelCount_eq_zero_iff x.l x.U₁).mp x.hl_U₁ ⟨i.1, h1⟩ d' hi).elim
  · exact Or.inl (Fin.ext h2)
  · exact ((labelCount_eq_zero_iff x.l x.U₂).mp x.hl_U₂ ⟨_, by omega⟩ d' hi).elim
  · exact ((labelCount_eq_zero_iff x.l x.V₁).mp x.hl_V₁ ⟨_, by omega⟩ d' hi).elim
  · exact Or.inr (Fin.ext h5)
  · exact ((labelCount_eq_zero_iff x.l x.V₂).mp x.hl_V₂ ⟨_, by omega⟩ d' hi).elim

private lemma SameCtx.W'_c_eq (x : SameCtx) (i : Fin x.W'.length) (d' : Bool) (hi : x.W'[i] = .pair x.c d') :
    i = x.iC ∨ i = x.jC := by
  have hi2 := lt_of_lt_of_eq i.2 x.W'_len; have hjC := x.jC_val
  rw [x.W'_get] at hi; split_ifs at hi with h1 h2 h3 h4 h5
  · exact ((labelCount_eq_zero_iff x.c x.U₂).mp x.hc_U₂ ⟨i.1, h1⟩ d' hi).elim
  · exact Or.inl (Fin.ext h2)
  · exact ((labelCount_eq_zero_iff x.c x.U₁).mp x.hc_U₁ ⟨_, by omega⟩ d' hi).elim
  · exact ((labelCount_eq_zero_iff x.c (revWord x.V₁)).mp (by rw [labelCount_revWord]; exact x.hc_V₁)
      ⟨_, by rw [revWord_length]; omega⟩ d' hi).elim
  · exact Or.inr (Fin.ext h5)
  · exact ((labelCount_eq_zero_iff x.c (revWord x.V₂)).mp (by rw [labelCount_revWord]; exact x.hc_V₂)
      ⟨_, by rw [revWord_length]; omega⟩ d' hi).elim

private def SameCtx.psi (x : SameCtx) (k : Fin x.W'.length) : Fin x.W.length :=
  ⟨if k.1 ≤ x.U₂.length then x.U₁.length + 1 + k.1
   else if k.1 ≤ x.U₂.length + 1 + x.U₁.length then k.1 - (x.U₂.length + 1)
   else if k.1 ≤ x.jC.1 then x.jL.1 - (k.1 - (x.U₂.length + 1 + x.U₁.length))
   else if k.1 = x.jC.1 + 1 then 0
   else x.W.length - (k.1 - (x.jC.1 + 1)), by
    have hk := lt_of_lt_of_eq k.2 x.W'_len; have hW := x.W_len; have hjL := x.jL_val; have hjC := x.jC_val; split_ifs <;> omega⟩

private def SameCtx.phi (x : SameCtx) (k : Fin x.W.length) : Fin x.W'.length :=
  ⟨if k.1 ≤ x.U₁.length then x.U₂.length + 1 + k.1
   else if k.1 ≤ x.U₁.length + x.U₂.length then k.1 - (x.U₁.length + 1)
   else if k.1 = x.U₁.length + 1 + x.U₂.length then x.U₂.length
   else if k.1 < x.jL.1 then x.U₂.length + 1 + x.U₁.length + (x.jL.1 - k.1)
   else if k.1 = x.jL.1 then x.U₂.length + 1 + x.U₁.length
   else if k.1 = x.jL.1 + 1 then 0
   else x.jC.1 + 1 + (x.W.length - k.1), by
    have hk := lt_of_lt_of_eq k.2 x.W_len; have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val; have hjL := x.jL_val; have hjC := x.jC_val; split_ifs <;> omega⟩

private def SameCtx.sSlot (x : SameCtx) (i : Fin x.W.length) : Fin x.W'.length :=
  ⟨if i.1 < x.U₁.length then x.U₂.length + 1 + i.1
   else if i.1 = x.U₁.length then x.U₂.length
   else if i.1 < x.U₁.length + 1 + x.U₂.length then i.1 - (x.U₁.length + 1)
   else if i.1 < x.jL.1 then x.U₂.length + 1 + x.U₁.length + (x.jL.1 - 1 - i.1)
   else if i.1 = x.jL.1 then x.jC.1
   else x.jC.1 + 1 + (x.W.length - 1 - i.1), by
    have hi := lt_of_lt_of_eq i.2 x.W_len; have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val; have hjL := x.jL_val; have hjC := x.jC_val; split_ifs <;> omega⟩

private def SameCtx.tSlot (x : SameCtx) (i : Fin x.W'.length) : Fin x.W.length :=
  ⟨if i.1 < x.U₂.length then x.U₁.length + 1 + i.1
   else if i.1 = x.U₂.length then x.U₁.length
   else if i.1 < x.U₂.length + 1 + x.U₁.length then i.1 - (x.U₂.length + 1)
   else if i.1 < x.jC.1 then x.jL.1 - 1 - (i.1 - (x.U₂.length + 1 + x.U₁.length))
   else if i.1 = x.jC.1 then x.jL.1
   else x.W.length - 1 - (i.1 - (x.jC.1 + 1)), by
    have hi := lt_of_lt_of_eq i.2 x.W'_len; have hW := x.W_len; have hjL := x.jL_val; have hjC := x.jC_val; split_ifs <;> omega⟩

private lemma SameCtx.sSlot_inj (x : SameCtx) : Function.Injective x.sSlot := by
  intro a b h
  have hv := congrArg Fin.val h
  have ha := lt_of_lt_of_eq a.2 x.W_len; have hb := lt_of_lt_of_eq b.2 x.W_len
  have hW := x.W_len; have hjL := x.jL_val; have hjC := x.jC_val
  dsimp [SameCtx.sSlot] at hv
  ext; split_ifs at hv <;> omega

private lemma SameCtx.tSlot_inj (x : SameCtx) : Function.Injective x.tSlot := by
  intro a b h
  have hv := congrArg Fin.val h
  have ha := lt_of_lt_of_eq a.2 x.W'_len; have hb := lt_of_lt_of_eq b.2 x.W'_len
  have hW := x.W_len; have hjL := x.jL_val; have hjC := x.jC_val
  dsimp [SameCtx.tSlot] at hv
  ext; split_ifs at hv <;> omega

private lemma SameCtx.W'_c_adj_src (x : SameCtx) :
    VertEq x.W' x.hW' ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ (cNext x.hW' x.jC) := by
  have hne : x.iC ≠ x.jC := fun h => by have := congrArg Fin.val h; have := x.iC_val; have := x.jC_val; omega
  have h := vertEq_pair_src (hL := x.hW') hne x.W'_get_iC x.W'_get_jC
  have he1 : edgeSrc x.hW' x.iC false = ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ := by
    ext; dsimp [edgeSrc]; rw [cNext_val]; have := x.iC_val; have := x.W'_len; split_ifs <;> omega
  rwa [he1] at h

private lemma SameCtx.W'_c_adj_dst (x : SameCtx) :
    VertEq x.W' x.hW' x.iC x.jC := by
  have hne : x.iC ≠ x.jC := fun h => by have := congrArg Fin.val h; have := x.iC_val; have := x.jC_val; omega
  exact vertEq_pair_dst (hL := x.hW') hne x.W'_get_iC x.W'_get_jC

private lemma SameCtx.W_l_adj_1 (x : SameCtx) :
    VertEq x.W x.hW x.iL x.jL := by
  have hne : x.iL ≠ x.jL := fun h => by have := congrArg Fin.val h; have := x.iL_val; have := x.jL_val; omega
  cases hd : x.d
  · exact vertEq_pair_dst (hL := x.hW) hne (hd ▸ x.W_get_iL) (hd ▸ x.W_get_jL)
  · exact vertEq_pair_src (hL := x.hW) hne (hd ▸ x.W_get_iL) (hd ▸ x.W_get_jL)

private lemma SameCtx.W_l_adj_2 (x : SameCtx) :
    VertEq x.W x.hW (cNext x.hW x.iL) (cNext x.hW x.jL) := by
  have hne : x.iL ≠ x.jL := fun h => by have := congrArg Fin.val h; have := x.iL_val; have := x.jL_val; omega
  cases hd : x.d
  · exact vertEq_pair_src (hL := x.hW) hne (hd ▸ x.W_get_iL) (hd ▸ x.W_get_jL)
  · exact vertEq_pair_dst (hL := x.hW) hne (hd ▸ x.W_get_iL) (hd ▸ x.W_get_jL)

private def SameCtx.isRevW (x : SameCtx) (i : Fin x.W.length) : Bool :=
  decide (x.U₁.length + 1 + x.U₂.length ≤ i.1)

private def SameCtx.isRevW' (x : SameCtx) (i : Fin x.W'.length) : Bool :=
  decide (x.U₂.length + 1 + x.U₁.length ≤ i.1)

private lemma SameCtx.W'_get_sSlot (x : SameCtx) (i : Fin x.W.length) (hi1 : i ≠ x.iL) (hi2 : i ≠ x.jL) :
    x.W'[x.sSlot i] = if x.isRevW i then flipEdge x.W[i] else x.W[i] := by
  have hne1 : i.1 ≠ x.U₁.length := fun h => hi1 (Fin.ext h)
  have hne2 : i.1 ≠ x.jL.1 := fun h => hi2 (Fin.ext h)
  have hi := lt_of_lt_of_eq i.2 x.W_len; have hW := x.W_len; have hjL := x.jL_val; have hjC := x.jC_val
  rw [x.W'_get, x.W_get]
  by_cases h1 : i.1 < x.U₁.length
  · have hr : x.isRevW i = false := by dsimp [SameCtx.isRevW]; simp [show ¬(x.U₁.length + 1 + x.U₂.length ≤ i.1) by omega]
    have hs : (x.sSlot i).1 = x.U₂.length + 1 + i.1 := by dsimp [SameCtx.sSlot]; rw [if_pos h1]
    rw [hr, if_neg Bool.false_ne_true, dif_pos h1, dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega), dif_pos (by rw [hs]; omega)]
    congr 1; rw [hs]; omega
  · by_cases h2 : i.1 < x.U₁.length + 1 + x.U₂.length
    · have hr : x.isRevW i = false := by dsimp [SameCtx.isRevW]; simp [show ¬(x.U₁.length + 1 + x.U₂.length ≤ i.1) by omega]
      have hs : (x.sSlot i).1 = i.1 - (x.U₁.length + 1) := by dsimp [SameCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_pos h2]
      rw [hr, if_neg Bool.false_ne_true, dif_neg h1, dif_neg hne1, dif_pos h2, dif_pos (by rw [hs]; omega)]
      congr 1
    · by_cases h3 : i.1 < x.jL.1
      · have hr : x.isRevW i = true := by dsimp [SameCtx.isRevW]; simp [show x.U₁.length + 1 + x.U₂.length ≤ i.1 by omega]
        have hs : (x.sSlot i).1 = x.U₂.length + 1 + x.U₁.length + (x.jL.1 - 1 - i.1) := by
          dsimp [SameCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_pos h3]
        rw [hr, if_pos rfl, dif_neg h1, dif_neg hne1, dif_neg h2, dif_pos h3,
            dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega), dif_pos (by rw [hs]; omega), getElem_revWord]
        congr 2; rw [hs]; omega
      · have hr : x.isRevW i = true := by dsimp [SameCtx.isRevW]; simp [show x.U₁.length + 1 + x.U₂.length ≤ i.1 by omega]
        have hs : (x.sSlot i).1 = x.jC.1 + 1 + (x.W.length - 1 - i.1) := by
          dsimp [SameCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_neg h3, if_neg hne2]
        rw [hr, if_pos rfl, dif_neg h1, dif_neg hne1, dif_neg h2, dif_neg h3, dif_neg hne2,
            dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega),
            dif_neg (by rw [hs]; omega), dif_neg (by rw [hs]; omega), getElem_revWord]
        congr 2; rw [hs]; omega

private lemma SameCtx.W_get_tSlot (x : SameCtx) (i : Fin x.W'.length) (hi1 : i ≠ x.iC) (hi2 : i ≠ x.jC) :
    x.W[x.tSlot i] = if x.isRevW' i then flipEdge x.W'[i] else x.W'[i] := by
  have hne1 : i.1 ≠ x.U₂.length := fun h => hi1 (Fin.ext h)
  have hne2 : i.1 ≠ x.jC.1 := fun h => hi2 (Fin.ext h)
  have hi := lt_of_lt_of_eq i.2 x.W'_len; have hW := x.W_len; have hjL := x.jL_val; have hjC := x.jC_val
  rw [x.W_get, x.W'_get]
  by_cases h1 : i.1 < x.U₂.length
  · have hr : x.isRevW' i = false := by dsimp [SameCtx.isRevW']; simp [show ¬(x.U₂.length + 1 + x.U₁.length ≤ i.1) by omega]
    have ht : (x.tSlot i).1 = x.U₁.length + 1 + i.1 := by dsimp [SameCtx.tSlot]; rw [if_pos h1]
    rw [hr, if_neg Bool.false_ne_true, dif_pos h1, dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega), dif_pos (by rw [ht]; omega)]
    congr 1; rw [ht]; omega
  · by_cases h2 : i.1 < x.U₂.length + 1 + x.U₁.length
    · have hr : x.isRevW' i = false := by dsimp [SameCtx.isRevW']; simp [show ¬(x.U₂.length + 1 + x.U₁.length ≤ i.1) by omega]
      have ht : (x.tSlot i).1 = i.1 - (x.U₂.length + 1) := by dsimp [SameCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_pos h2]
      rw [hr, if_neg Bool.false_ne_true, dif_neg h1, dif_neg hne1, dif_pos h2, dif_pos (by rw [ht]; omega)]
      congr 1
    · by_cases h3 : i.1 < x.jC.1
      · have hr : x.isRevW' i = true := by dsimp [SameCtx.isRevW']; simp [show x.U₂.length + 1 + x.U₁.length ≤ i.1 by omega]
        have ht : (x.tSlot i).1 = x.jL.1 - 1 - (i.1 - (x.U₂.length + 1 + x.U₁.length)) := by
          dsimp [SameCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_pos h3]
        rw [hr, if_pos rfl, dif_neg h1, dif_neg hne1, dif_neg h2, dif_pos h3,
            dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega), dif_pos (by rw [ht]; omega), getElem_revWord, flipEdge_invol]
        congr 1; rw [ht]; omega
      · have hr : x.isRevW' i = true := by dsimp [SameCtx.isRevW']; simp [show x.U₂.length + 1 + x.U₁.length ≤ i.1 by omega]
        have ht : (x.tSlot i).1 = x.W.length - 1 - (i.1 - (x.jC.1 + 1)) := by
          dsimp [SameCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_neg h3, if_neg hne2]
        rw [hr, if_pos rfl, dif_neg h1, dif_neg hne1, dif_neg h2, dif_neg h3, dif_neg hne2,
            dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega),
            dif_neg (by rw [ht]; omega), dif_neg (by rw [ht]; omega), getElem_revWord, flipEdge_invol]
        congr 1; rw [ht]; omega

private lemma SameCtx.phi_sSlot (x : SameCtx) (i : Fin x.W.length) (hi1 : i ≠ x.iL) (hi2 : i ≠ x.jL) :
    if x.isRevW i then
      VertEq x.W' x.hW' (x.phi i) (cNext x.hW' (x.sSlot i)) ∧ VertEq x.W' x.hW' (x.phi (cNext x.hW i)) (x.sSlot i)
    else
      VertEq x.W' x.hW' (x.phi i) (x.sSlot i) ∧ VertEq x.W' x.hW' (x.phi (cNext x.hW i)) (cNext x.hW' (x.sSlot i)) := by
  have hne1 : i.1 ≠ x.U₁.length := fun h => hi1 (Fin.ext h)
  have hne2 : i.1 ≠ x.jL.1 := fun h => hi2 (Fin.ext h)
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  have hi := lt_of_lt_of_eq i.2 x.W_len
  by_cases h1 : i.1 < x.U₁.length
  · have hr : x.isRevW i = false := by dsimp [SameCtx.isRevW]; simp [show ¬(x.U₁.length + 1 + x.U₂.length ≤ i.1) by omega]
    rw [hr, if_neg Bool.false_ne_true]
    have hs : (x.sSlot i).1 = x.U₂.length + 1 + i.1 := by dsimp [SameCtx.sSlot]; rw [if_pos h1]
    have hp : (x.phi i).1 = x.U₂.length + 1 + i.1 := by dsimp [SameCtx.phi]; rw [if_pos (by omega)]
    have hn : (cNext x.hW i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
    have hpn : (x.phi (cNext x.hW i)).1 = x.U₂.length + 1 + (i.1 + 1) := by dsimp [SameCtx.phi]; rw [hn, if_pos (by omega)]
    have hsn : (cNext x.hW' (x.sSlot i)).1 = x.U₂.length + 1 + (i.1 + 1) := by rw [cNext_val, hs, if_pos (by omega)]; omega
    exact ⟨Fin.ext (hp.trans hs.symm) ▸ Relation.EqvGen.refl _, Fin.ext (hpn.trans hsn.symm) ▸ Relation.EqvGen.refl _⟩
  · by_cases h2 : i.1 < x.U₁.length + 1 + x.U₂.length
    · have hr : x.isRevW i = false := by dsimp [SameCtx.isRevW]; simp [show ¬(x.U₁.length + 1 + x.U₂.length ≤ i.1) by omega]
      rw [hr, if_neg Bool.false_ne_true]
      have hs : (x.sSlot i).1 = i.1 - (x.U₁.length + 1) := by dsimp [SameCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_pos h2]
      have hp : (x.phi i).1 = i.1 - (x.U₁.length + 1) := by dsimp [SameCtx.phi]; rw [if_neg (by omega), if_pos (by omega)]
      have hn : (cNext x.hW i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
      have hsn : (cNext x.hW' (x.sSlot i)).1 = i.1 - (x.U₁.length + 1) + 1 := by rw [cNext_val, hs, if_pos (by omega)]
      have hpn : (x.phi (cNext x.hW i)).1 = i.1 - (x.U₁.length + 1) + 1 := by
        dsimp [SameCtx.phi]; rw [hn, if_neg (by omega)]
        by_cases hlt : i.1 + 1 ≤ x.U₁.length + x.U₂.length
        · rw [if_pos hlt]; omega
        · rw [if_neg hlt, if_pos (by omega)]; omega
      exact ⟨Fin.ext (hp.trans hs.symm) ▸ Relation.EqvGen.refl _, Fin.ext (hpn.trans hsn.symm) ▸ Relation.EqvGen.refl _⟩
    · have hr : x.isRevW i = true := by dsimp [SameCtx.isRevW]; simp [show x.U₁.length + 1 + x.U₂.length ≤ i.1 by omega]
      rw [hr, if_pos rfl]
      by_cases h3 : i.1 < x.jL.1
      · have hs : (x.sSlot i).1 = x.U₂.length + 1 + x.U₁.length + (x.jL.1 - 1 - i.1) := by
          dsimp [SameCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_pos h3]
        have hn : (cNext x.hW i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
        constructor
        · by_cases hfst : i.1 = x.U₁.length + 1 + x.U₂.length
          · have hp : x.phi i = x.iC := by ext; dsimp [SameCtx.phi]; rw [if_neg (by omega), if_neg (by omega), if_pos hfst, hiC]
            have hsn : cNext x.hW' (x.sSlot i) = x.jC := by ext; rw [cNext_val, hs, if_pos (by omega)]; omega
            rw [hp, hsn]; exact x.W'_c_adj_dst
          · have hp : (x.phi i).1 = (cNext x.hW' (x.sSlot i)).1 := by
              rw [cNext_val, hs, if_pos (by omega)]; dsimp [SameCtx.phi]
              rw [if_neg (by omega), if_neg (by omega), if_neg hfst, if_pos h3]; omega
            exact Fin.ext hp ▸ Relation.EqvGen.refl _
        · have hpn : (x.phi (cNext x.hW i)).1 = (x.sSlot i).1 := by
            rw [hs]; dsimp [SameCtx.phi]; rw [hn, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            by_cases hlst : i.1 + 1 < x.jL.1
            · rw [if_pos hlst]; omega
            · rw [if_neg hlst, if_pos (by omega)]; omega
          exact Fin.ext hpn ▸ Relation.EqvGen.refl _
      · have hs : (x.sSlot i).1 = x.jC.1 + 1 + (x.W.length - 1 - i.1) := by
          dsimp [SameCtx.sSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_neg h3, if_neg hne2]
        constructor
        · by_cases hfst : i.1 = x.jL.1 + 1
          · have hp : (x.phi i).1 = 0 := by
              dsimp [SameCtx.phi]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hfst]
            have hsn : (cNext x.hW' (x.sSlot i)).1 = 0 := by rw [cNext_val, hs, if_neg (by omega)]
            exact Fin.ext (hp.trans hsn.symm) ▸ Relation.EqvGen.refl _
          · have hp : (x.phi i).1 = (cNext x.hW' (x.sSlot i)).1 := by
              rw [cNext_val, hs, if_pos (by omega)]; dsimp [SameCtx.phi]
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hfst]; omega
            exact Fin.ext hp ▸ Relation.EqvGen.refl _
        · by_cases hlst : i.1 + 1 = x.W.length
          · have hn : (cNext x.hW i).1 = 0 := by rw [cNext_val, if_neg (by omega)]
            have hpn : x.phi (cNext x.hW i) = ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ := by
              ext; dsimp [SameCtx.phi]; rw [hn, if_pos (by omega)]
            have hsc : x.sSlot i = cNext x.hW' x.jC := by ext; rw [hs, cNext_val, if_pos (by omega)]; omega
            rw [hpn, hsc]; exact x.W'_c_adj_src
          · have hn : (cNext x.hW i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
            have hpn : (x.phi (cNext x.hW i)).1 = (x.sSlot i).1 := by
              rw [hs]; dsimp [SameCtx.phi]
              rw [hn, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
            exact Fin.ext hpn ▸ Relation.EqvGen.refl _

private lemma SameCtx.psi_tSlot (x : SameCtx) (i : Fin x.W'.length) (hi1 : i ≠ x.iC) (hi2 : i ≠ x.jC) :
    if x.isRevW' i then
      VertEq x.W x.hW (x.psi i) (cNext x.hW (x.tSlot i)) ∧ VertEq x.W x.hW (x.psi (cNext x.hW' i)) (x.tSlot i)
    else
      VertEq x.W x.hW (x.psi i) (x.tSlot i) ∧ VertEq x.W x.hW (x.psi (cNext x.hW' i)) (cNext x.hW (x.tSlot i)) := by
  have hne1 : i.1 ≠ x.U₂.length := fun h => hi1 (Fin.ext h)
  have hne2 : i.1 ≠ x.jC.1 := fun h => hi2 (Fin.ext h)
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  have hi := lt_of_lt_of_eq i.2 x.W'_len
  by_cases h1 : i.1 < x.U₂.length
  · have hr : x.isRevW' i = false := by dsimp [SameCtx.isRevW']; simp [show ¬(x.U₂.length + 1 + x.U₁.length ≤ i.1) by omega]
    rw [hr, if_neg Bool.false_ne_true]
    have ht : (x.tSlot i).1 = x.U₁.length + 1 + i.1 := by dsimp [SameCtx.tSlot]; rw [if_pos h1]
    have hp : (x.psi i).1 = x.U₁.length + 1 + i.1 := by dsimp [SameCtx.psi]; rw [if_pos (by omega)]
    have hn : (cNext x.hW' i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
    have hpn : (x.psi (cNext x.hW' i)).1 = x.U₁.length + 1 + (i.1 + 1) := by dsimp [SameCtx.psi]; rw [hn, if_pos (by omega)]
    have htn : (cNext x.hW (x.tSlot i)).1 = x.U₁.length + 1 + (i.1 + 1) := by rw [cNext_val, ht, if_pos (by omega)]; omega
    exact ⟨Fin.ext (hp.trans ht.symm) ▸ Relation.EqvGen.refl _, Fin.ext (hpn.trans htn.symm) ▸ Relation.EqvGen.refl _⟩
  · by_cases h2 : i.1 < x.U₂.length + 1 + x.U₁.length
    · have hr : x.isRevW' i = false := by dsimp [SameCtx.isRevW']; simp [show ¬(x.U₂.length + 1 + x.U₁.length ≤ i.1) by omega]
      rw [hr, if_neg Bool.false_ne_true]
      have ht : (x.tSlot i).1 = i.1 - (x.U₂.length + 1) := by dsimp [SameCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_pos h2]
      have hp : (x.psi i).1 = i.1 - (x.U₂.length + 1) := by dsimp [SameCtx.psi]; rw [if_neg (by omega), if_pos (by omega)]
      have hn : (cNext x.hW' i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
      have hpn : (x.psi (cNext x.hW' i)).1 = i.1 + 1 - (x.U₂.length + 1) := by dsimp [SameCtx.psi]; rw [hn, if_neg (by omega), if_pos (by omega)]
      have htn : (cNext x.hW (x.tSlot i)).1 = i.1 + 1 - (x.U₂.length + 1) := by rw [cNext_val, ht, if_pos (by omega)]; omega
      exact ⟨Fin.ext (hp.trans ht.symm) ▸ Relation.EqvGen.refl _, Fin.ext (hpn.trans htn.symm) ▸ Relation.EqvGen.refl _⟩
    · have hr : x.isRevW' i = true := by dsimp [SameCtx.isRevW']; simp [show x.U₂.length + 1 + x.U₁.length ≤ i.1 by omega]
      rw [hr, if_pos rfl]
      by_cases h3 : i.1 < x.jC.1
      · have ht : (x.tSlot i).1 = x.jL.1 - 1 - (i.1 - (x.U₂.length + 1 + x.U₁.length)) := by
          dsimp [SameCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_pos h3]
        have hn : (cNext x.hW' i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
        constructor
        · by_cases hfst : i.1 = x.U₂.length + 1 + x.U₁.length
          · have hp : x.psi i = x.iL := by ext; dsimp [SameCtx.psi]; rw [if_neg (by omega), if_pos (by omega), hiL]; omega
            have htn : cNext x.hW (x.tSlot i) = x.jL := by ext; rw [cNext_val, ht, if_pos (by omega)]; omega
            rw [hp, htn]; exact x.W_l_adj_1
          · have hp : (x.psi i).1 = (cNext x.hW (x.tSlot i)).1 := by
              rw [cNext_val, ht, if_pos (by omega)]; dsimp [SameCtx.psi]
              rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
            exact Fin.ext hp ▸ Relation.EqvGen.refl _
        · have hpn : (x.psi (cNext x.hW' i)).1 = (x.tSlot i).1 := by
            rw [ht]; dsimp [SameCtx.psi]; rw [hn, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
          exact Fin.ext hpn ▸ Relation.EqvGen.refl _
      · have ht : (x.tSlot i).1 = x.W.length - 1 - (i.1 - (x.jC.1 + 1)) := by
          dsimp [SameCtx.tSlot]; rw [if_neg h1, if_neg hne1, if_neg h2, if_neg h3, if_neg hne2]
        constructor
        · by_cases hfst : i.1 = x.jC.1 + 1
          · have hp : (x.psi i).1 = 0 := by
              dsimp [SameCtx.psi]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hfst]
            have htn : (cNext x.hW (x.tSlot i)).1 = 0 := by rw [cNext_val, ht, if_neg (by omega)]
            exact Fin.ext (hp.trans htn.symm) ▸ Relation.EqvGen.refl _
          · have hp : (x.psi i).1 = (cNext x.hW (x.tSlot i)).1 := by
              rw [cNext_val, ht, if_pos (by omega)]; dsimp [SameCtx.psi]
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hfst]; omega
            exact Fin.ext hp ▸ Relation.EqvGen.refl _
        · by_cases hlst : i.1 + 1 = x.W'.length
          · have hn : (cNext x.hW' i).1 = 0 := by rw [cNext_val, if_neg (by omega)]
            have hpn : x.psi (cNext x.hW' i) = cNext x.hW x.iL := by
              ext; dsimp [SameCtx.psi]; rw [hn, if_pos (by omega), cNext_val, if_pos (by omega)]; omega
            have htc : x.tSlot i = cNext x.hW x.jL := by ext; rw [ht, cNext_val, if_pos (by omega)]; omega
            rw [hpn, htc]; exact x.W_l_adj_2
          · have hn : (cNext x.hW' i).1 = i.1 + 1 := by rw [cNext_val, if_pos (by omega)]
            have hpn : (x.psi (cNext x.hW' i)).1 = (x.tSlot i).1 := by
              rw [ht]; dsimp [SameCtx.psi]; rw [hn, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
            exact Fin.ext hpn ▸ Relation.EqvGen.refl _

private lemma SameCtx.phi_sound (x : SameCtx) {u v : Fin x.W.length} (h : VertEq x.W x.hW u v) :
    VertEq x.W' x.hW' (x.phi u) (x.phi v) := by
  refine vertEq_map x.phi ?_ h
  rintro a b ⟨i, j, l', d₁, d₂, hij, hi, hj, hab⟩
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  by_cases hl' : l' = x.l
  · subst hl'
    have h1 : VertEq x.W' x.hW' (x.phi x.iL) (x.phi x.jL) := by
      have hp1 : (x.phi x.iL).1 = x.U₂.length + 1 + x.U₁.length := by dsimp [SameCtx.phi]; rw [if_pos (by omega), hiL]
      by_cases hv1 : 0 < x.V₁.length
      · have hp2 : (x.phi x.jL).1 = x.U₂.length + 1 + x.U₁.length := by
          dsimp [SameCtx.phi]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        exact Fin.ext (hp1.trans hp2.symm) ▸ Relation.EqvGen.refl _
      · have hq1 : x.phi x.iL = x.jC := Fin.ext (by omega)
        have hq2 : x.phi x.jL = x.iC := by
          ext; dsimp [SameCtx.phi]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hiC]
        rw [hq1, hq2]; exact x.W'_c_adj_dst.symm
    have h2 : VertEq x.W' x.hW' (x.phi (cNext x.hW x.iL)) (x.phi (cNext x.hW x.jL)) := by
      have hni : (cNext x.hW x.iL).1 = x.U₁.length + 1 := by rw [cNext_val, if_pos (by omega)]; omega
      have hp1 : (x.phi (cNext x.hW x.iL)).1 = 0 := by
        dsimp [SameCtx.phi]; rw [hni, if_neg (by omega)]
        by_cases hu2 : 0 < x.U₂.length
        · rw [if_pos (by omega)]; omega
        · rw [if_neg (by omega), if_pos (by omega)]; omega
      by_cases hv2 : 0 < x.V₂.length
      · have hnj : (cNext x.hW x.jL).1 = x.jL.1 + 1 := by rw [cNext_val, if_pos (by omega)]
        have hp2 : (x.phi (cNext x.hW x.jL)).1 = 0 := by
          dsimp [SameCtx.phi]; rw [hnj, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        exact Fin.ext (hp1.trans hp2.symm) ▸ Relation.EqvGen.refl _
      · have hnj : (cNext x.hW x.jL).1 = 0 := by rw [cNext_val, if_neg (by omega)]
        have hq1 : x.phi (cNext x.hW x.iL) = cNext x.hW' x.jC := by ext; rw [hp1, cNext_val, if_neg (by omega)]
        have hq2 : x.phi (cNext x.hW x.jL) = ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ := by
          ext; dsimp [SameCtx.phi]; rw [hnj, if_pos (by omega)]
        rw [hq1, hq2]; exact x.W'_c_adj_src.symm
    rcases x.W_l_eq i d₁ hi with rfl | rfl <;> rcases x.W_l_eq j d₂ hj with rfl | rfl
    · exact (hij rfl).elim
    · rw [x.W_get_iL] at hi; injection hi with _ hd1; rw [x.W_get_jL] at hj; injection hj with _ hd2; subst hd1; subst hd2
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases x.d; exact h2; exact h1
      · cases x.d; exact h1; exact h2
    · rw [x.W_get_jL] at hi; injection hi with _ hd1; rw [x.W_get_iL] at hj; injection hj with _ hd2; subst hd1; subst hd2
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases x.d; exact h2.symm; exact h1.symm
      · cases x.d; exact h1.symm; exact h2.symm
    · exact (hij rfl).elim
  · have hi1 : i ≠ x.iL := fun h => by subst h; rw [x.W_get_iL] at hi; injection hi with h; exact hl' h.symm
    have hi2 : i ≠ x.jL := fun h => by subst h; rw [x.W_get_jL] at hi; injection hi with h; exact hl' h.symm
    have hj1 : j ≠ x.iL := fun h => by subst h; rw [x.W_get_iL] at hj; injection hj with h; exact hl' h.symm
    have hj2 : j ≠ x.jL := fun h => by subst h; rw [x.W_get_jL] at hj; injection hj with h; exact hl' h.symm
    let d₁' := if x.isRevW i then !d₁ else d₁
    let d₂' := if x.isRevW j then !d₂ else d₂
    have hsi : x.W'[x.sSlot i] = .pair l' d₁' := by rw [x.W'_get_sSlot i hi1 hi2, hi]; dsimp [d₁']; cases x.isRevW i <;> rfl
    have hsj : x.W'[x.sSlot j] = .pair l' d₂' := by rw [x.W'_get_sSlot j hj1 hj2, hj]; dsimp [d₂']; cases x.isRevW j <;> rfl
    have hsne : x.sSlot i ≠ x.sSlot j := fun h => hij (x.sSlot_inj h)
    have hsrc : ∀ (k : Fin x.W.length) (dk : Bool) (hk1 : k ≠ x.iL) (hk2 : k ≠ x.jL),
        VertEq x.W' x.hW' (x.phi (edgeSrc x.hW k dk)) (edgeSrc x.hW' (x.sSlot k) (if x.isRevW k then !dk else dk)) ∧
        VertEq x.W' x.hW' (x.phi (edgeDst x.hW k dk)) (edgeDst x.hW' (x.sSlot k) (if x.isRevW k then !dk else dk)) := by
      intro k dk hk1 hk2
      have hpk := x.phi_sSlot k hk1 hk2
      cases hr : x.isRevW k <;> rw [hr] at hpk <;> simp only [↓reduceIte, Bool.false_eq_true] at hpk ⊢
      · constructor
        · cases dk; exact hpk.2; exact hpk.1
        · cases dk; exact hpk.1; exact hpk.2
      · constructor
        · cases dk; exact hpk.2; exact hpk.1
        · cases dk; exact hpk.1; exact hpk.2
    have ⟨his, hid⟩ := hsrc i d₁ hi1 hi2
    have ⟨hjs, hjd⟩ := hsrc j d₂ hj1 hj2
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact his.trans ((vertEq_pair_src (hL := x.hW') hsne hsi hsj).trans hjs.symm)
    · exact hid.trans ((vertEq_pair_dst (hL := x.hW') hsne hsi hsj).trans hjd.symm)

private lemma SameCtx.psi_sound (x : SameCtx) {u v : Fin x.W'.length} (h : VertEq x.W' x.hW' u v) :
    VertEq x.W x.hW (x.psi u) (x.psi v) := by
  refine vertEq_map x.psi ?_ h
  rintro a b ⟨i, j, l', d₁, d₂, hij, hi, hj, hab⟩
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  by_cases hc' : l' = x.c
  · subst hc'
    have h1 : VertEq x.W x.hW (x.psi (cNext x.hW' x.iC)) (x.psi (cNext x.hW' x.jC)) := by
      have hni : (cNext x.hW' x.iC).1 = x.U₂.length + 1 := by rw [cNext_val, if_pos (by omega)]; omega
      have hp1 : (x.psi (cNext x.hW' x.iC)).1 = 0 := by dsimp [SameCtx.psi]; rw [hni, if_neg (by omega), if_pos (by omega)]; omega
      by_cases hv2 : 0 < x.V₂.length
      · have hnj : (cNext x.hW' x.jC).1 = x.jC.1 + 1 := by rw [cNext_val, if_pos (by omega)]
        have hp2 : (x.psi (cNext x.hW' x.jC)).1 = 0 := by
          dsimp [SameCtx.psi]; rw [hnj, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        exact Fin.ext (hp1.trans hp2.symm) ▸ Relation.EqvGen.refl _
      · have hnj : (cNext x.hW' x.jC).1 = 0 := by rw [cNext_val, if_neg (by omega)]
        have hq1 : x.psi (cNext x.hW' x.iC) = cNext x.hW x.jL := by ext; rw [hp1, cNext_val, if_neg (by omega)]
        have hq2 : x.psi (cNext x.hW' x.jC) = cNext x.hW x.iL := by
          ext; dsimp [SameCtx.psi]; rw [hnj, if_pos (by omega), cNext_val, if_pos (by omega)]; omega
        rw [hq1, hq2]; exact x.W_l_adj_2.symm
    have h2 : VertEq x.W x.hW (x.psi x.iC) (x.psi x.jC) := by
      have hp1 : (x.psi x.iC).1 = x.U₁.length + 1 + x.U₂.length := by dsimp [SameCtx.psi]; rw [if_pos (by omega), hiC]
      by_cases hv1 : 0 < x.V₁.length
      · have hp2 : (x.psi x.jC).1 = x.U₁.length + 1 + x.U₂.length := by
          dsimp [SameCtx.psi]; rw [if_neg (by omega), if_neg (by omega), if_pos (le_refl _)]; omega
        exact Fin.ext (hp1.trans hp2.symm) ▸ Relation.EqvGen.refl _
      · have hq1 : x.psi x.iC = x.jL := Fin.ext (by omega)
        have hq2 : x.psi x.jC = x.iL := by
          ext; dsimp [SameCtx.psi]; rw [if_neg (by omega), if_pos (by omega), hiL]; omega
        rw [hq1, hq2]; exact x.W_l_adj_1.symm
    rcases x.W'_c_eq i d₁ hi with rfl | rfl <;> rcases x.W'_c_eq j d₂ hj with rfl | rfl
    · exact (hij rfl).elim
    · rw [x.W'_get_iC] at hi; injection hi with _ hd1; rw [x.W'_get_jC] at hj; injection hj with _ hd2; subst hd1; subst hd2
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1; exact h2
    · rw [x.W'_get_jC] at hi; injection hi with _ hd1; rw [x.W'_get_iC] at hj; injection hj with _ hd2; subst hd1; subst hd2
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1.symm; exact h2.symm
    · exact (hij rfl).elim
  · have hi1 : i ≠ x.iC := fun h => by subst h; rw [x.W'_get_iC] at hi; injection hi with h; exact hc' h.symm
    have hi2 : i ≠ x.jC := fun h => by subst h; rw [x.W'_get_jC] at hi; injection hi with h; exact hc' h.symm
    have hj1 : j ≠ x.iC := fun h => by subst h; rw [x.W'_get_iC] at hj; injection hj with h; exact hc' h.symm
    have hj2 : j ≠ x.jC := fun h => by subst h; rw [x.W'_get_jC] at hj; injection hj with h; exact hc' h.symm
    let d₁' := if x.isRevW' i then !d₁ else d₁
    let d₂' := if x.isRevW' j then !d₂ else d₂
    have hti : x.W[x.tSlot i] = .pair l' d₁' := by rw [x.W_get_tSlot i hi1 hi2, hi]; dsimp [d₁']; cases x.isRevW' i <;> rfl
    have htj : x.W[x.tSlot j] = .pair l' d₂' := by rw [x.W_get_tSlot j hj1 hj2, hj]; dsimp [d₂']; cases x.isRevW' j <;> rfl
    have htne : x.tSlot i ≠ x.tSlot j := fun h => hij (x.tSlot_inj h)
    have hsrc : ∀ (k : Fin x.W'.length) (dk : Bool) (hk1 : k ≠ x.iC) (hk2 : k ≠ x.jC),
        VertEq x.W x.hW (x.psi (edgeSrc x.hW' k dk)) (edgeSrc x.hW (x.tSlot k) (if x.isRevW' k then !dk else dk)) ∧
        VertEq x.W x.hW (x.psi (edgeDst x.hW' k dk)) (edgeDst x.hW (x.tSlot k) (if x.isRevW' k then !dk else dk)) := by
      intro k dk hk1 hk2
      have hpk := x.psi_tSlot k hk1 hk2
      cases hr : x.isRevW' k <;> rw [hr] at hpk <;> simp only [↓reduceIte, Bool.false_eq_true] at hpk ⊢
      · constructor
        · cases dk; exact hpk.2; exact hpk.1
        · cases dk; exact hpk.1; exact hpk.2
      · constructor
        · cases dk; exact hpk.2; exact hpk.1
        · cases dk; exact hpk.1; exact hpk.2
    have ⟨his, hid⟩ := hsrc i d₁ hi1 hi2
    have ⟨hjs, hjd⟩ := hsrc j d₂ hj1 hj2
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact his.trans ((vertEq_pair_src (hL := x.hW) htne hti htj).trans hjs.symm)
    · exact hid.trans ((vertEq_pair_dst (hL := x.hW) htne hti htj).trans hjd.symm)

private lemma SameCtx.phi_psi (x : SameCtx) (a : Fin x.W'.length) :
    VertEq x.W' x.hW' (x.phi (x.psi a)) a := by
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  have ha := lt_of_lt_of_eq a.2 x.W'_len
  by_cases h1 : a.1 ≤ x.U₂.length
  · have hp : (x.psi a).1 = x.U₁.length + 1 + a.1 := by dsimp [SameCtx.psi]; rw [if_pos h1]
    suffices x.phi (x.psi a) = a by rw [this]; exact Relation.EqvGen.refl _
    ext; dsimp [SameCtx.phi]; rw [hp, if_neg (by omega)]
    by_cases hlt : a.1 < x.U₂.length
    · rw [if_pos (by omega)]; omega
    · rw [if_neg (by omega), if_pos (by omega)]; omega
  · by_cases h2 : a.1 ≤ x.U₂.length + 1 + x.U₁.length
    · have hp : (x.psi a).1 = a.1 - (x.U₂.length + 1) := by dsimp [SameCtx.psi]; rw [if_neg h1, if_pos h2]
      suffices x.phi (x.psi a) = a by rw [this]; exact Relation.EqvGen.refl _
      ext; dsimp [SameCtx.phi]; rw [hp, if_pos (by omega)]; omega
    · by_cases h3 : a.1 ≤ x.jC.1
      · have hp : (x.psi a).1 = x.jL.1 - (a.1 - (x.U₂.length + 1 + x.U₁.length)) := by
          dsimp [SameCtx.psi]; rw [if_neg h1, if_neg h2, if_pos h3]
        by_cases h4 : a.1 = x.jC.1
        · have hq : x.phi (x.psi a) = x.iC := by
            ext; dsimp [SameCtx.phi]; rw [hp, if_neg (by omega), if_neg (by omega), if_pos (by omega), hiC]
          rw [hq]; rw [show a = x.jC from Fin.ext h4]; exact x.W'_c_adj_dst
        · suffices x.phi (x.psi a) = a by rw [this]; exact Relation.EqvGen.refl _
          ext; dsimp [SameCtx.phi]; rw [hp, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      · by_cases h4 : a.1 = x.jC.1 + 1
        · have hp : (x.psi a).1 = 0 := by dsimp [SameCtx.psi]; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          have hq : x.phi (x.psi a) = ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ := by ext; dsimp [SameCtx.phi]; rw [hp, if_pos (by omega)]
          have haq : a = cNext x.hW' x.jC := by ext; rw [cNext_val, if_pos (by omega)]; omega
          have hq' : VertEq x.W' x.hW' ⟨x.U₂.length + 1, by rw [x.W'_len]; omega⟩ a := haq.symm ▸ x.W'_c_adj_src
          exact hq.symm ▸ hq'
        · have hp : (x.psi a).1 = x.W.length - (a.1 - (x.jC.1 + 1)) := by
            dsimp [SameCtx.psi]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
          suffices x.phi (x.psi a) = a by rw [this]; exact Relation.EqvGen.refl _
          ext; dsimp [SameCtx.phi]
          rw [hp, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

private lemma SameCtx.vertEq_iff (x : SameCtx) (a b : Fin x.W'.length) :
    VertEq x.W' x.hW' a b ↔ VertEq x.W x.hW (x.psi a) (x.psi b) :=
  ⟨x.psi_sound, fun h => (x.phi_psi a).symm.trans ((x.phi_sound h).trans (x.phi_psi b))⟩

private lemma SameCtx.oneVert (x : SameCtx) (h : OneVert x.W x.hW) : OneVert x.W' x.hW' :=
  fun a b => (x.vertEq_iff a b).mpr (h _ _)

private lemma SameCtx.isInterior (x : SameCtx) {u₀ : Fin x.W.length} (h : IsInterior x.W x.hW u₀)
    {a₀ : Fin x.W'.length} (ha₀ : VertEq x.W x.hW u₀ (x.psi a₀)) :
    IsInterior x.W' x.hW' a₀ := by
  intro v hv
  have hvv : VertEq x.W x.hW u₀ (x.psi v) := ha₀.trans (x.psi_sound hv)
  have hfree_t : ∀ (k : Fin x.W'.length) (hk1 : k ≠ x.iC) (hk2 : k ≠ x.jC),
      isFree x.W'[k] = isFree x.W[x.tSlot k] := by
    intro k hk1 hk2; rw [x.W_get_tSlot k hk1 hk2]; cases x.isRevW' k <;> simp [isFree_flipEdge]
  constructor
  · by_cases hv1 : v = x.iC
    · rw [hv1, x.W'_get_iC]; rfl
    · by_cases hv2 : v = x.jC
      · rw [hv2, x.W'_get_jC]; rfl
      · rw [hfree_t v hv1 hv2]
        have hpt := x.psi_tSlot v hv1 hv2
        cases hr : x.isRevW' v <;> rw [hr] at hpt <;> simp only [↓reduceIte, Bool.false_eq_true] at hpt
        · exact (h _ (hvv.trans hpt.1)).1
        · simpa [cPrev_cNext] using (h _ (hvv.trans hpt.1)).2
  · set p := cPrev x.hW' v with hp
    change isFree x.W'[p] = false
    by_cases hp1 : p = x.iC
    · simp only [hp1, x.W'_get_iC]; rfl
    · by_cases hp2 : p = x.jC
      · simp only [hp2, x.W'_get_jC]; rfl
      · rw [hfree_t p hp1 hp2]
        have hv_eq : cNext x.hW' p = v := by rw [hp, cNext_cPrev]
        have hpt := x.psi_tSlot p hp1 hp2
        cases hr : x.isRevW' p <;> rw [hr] at hpt <;> simp only [↓reduceIte, Bool.false_eq_true] at hpt
        · have h2 := hpt.2; rw [hv_eq] at h2; simpa [cPrev_cNext] using (h _ (hvv.trans h2)).2
        · have h2 := hpt.2; rw [hv_eq] at h2; exact (h _ (hvv.trans h2)).1

private lemma SameCtx.grow_vertCard (x : SameCtx) (hu1 : x.U₁.length = 1) (hu2 : x.U₂.length = 0)
    (hne01 : ¬VertEq x.W x.hW ⟨0, x.hW⟩ ⟨1, by rw [x.W_len]; omega⟩) :
    vertCard x.W x.hW ⟨0, x.hW⟩ < vertCard x.W' x.hW' ⟨1, by rw [x.W'_len]; omega⟩ := by
  classical
  have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
  have hpsi1 : x.psi ⟨1, by rw [x.W'_len]; omega⟩ = ⟨0, x.hW⟩ := by
    ext; dsimp [SameCtx.psi]; rw [if_neg (by omega), if_pos (by omega)]; omega
  let S := Finset.univ.filter (fun u : Fin x.W.length => @decide (VertEq x.W x.hW ⟨0, x.hW⟩ u) (Classical.propDecidable _))
  let T := Finset.univ.filter (fun k : Fin x.W'.length => @decide (VertEq x.W' x.hW' ⟨1, by rw [x.W'_len]; omega⟩ k) (Classical.propDecidable _))
  change S.card < T.card
  let ι : Fin x.W.length → Fin x.W'.length := fun u =>
    ⟨if u.1 = 0 then 1
     else if u.1 = 1 then 0
     else if u.1 = 2 then 0
     else if u.1 < x.jL.1 then 2 + (x.jL.1 - u.1)
     else if u.1 = x.jL.1 then 0
     else if u.1 = x.jL.1 + 1 then x.jC.1
     else x.jC.1 + 1 + (x.W.length - u.1), by
      have hu := lt_of_lt_of_eq u.2 x.W_len; split_ifs <;> omega⟩
  have hnot_jl : ∀ u ∈ S, u.1 ≠ 1 ∧ u.1 ≠ x.jL.1 := by
    intro u hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu
    refine ⟨fun h => hne01 (by simpa [show u = ⟨1, by rw [x.W_len]; omega⟩ from Fin.ext h] using hu), fun h => ?_⟩
    have hadj := x.W_l_adj_1
    have hq1 : x.iL = ⟨1, by rw [x.W_len]; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hq1, show x.jL = u from Fin.ext h.symm] at hadj
    exact hne01 (hu.trans hadj.symm)
  have hmem : ∀ u ∈ S, ι u ∈ T := by
    intro u hu
    have ⟨hu1', hujl⟩ := hnot_jl u hu; have hu2' := lt_of_lt_of_eq u.2 x.W_len
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu ⊢
    rw [x.vertEq_iff, hpsi1]
    by_cases h0 : u.1 = 0
    · have hι : (ι u).1 = 1 := by dsimp [ι]; rw [if_pos h0]
      have hp : (x.psi (ι u)).1 = u.1 := by dsimp [SameCtx.psi]; rw [hι, if_neg (by omega), if_pos (by omega)]; omega
      exact (Fin.ext hp).symm ▸ hu
    · by_cases h2 : u.1 = 2
      · have hι : (ι u).1 = 0 := by dsimp [ι]; rw [if_neg h0, if_neg hu1', if_pos h2]
        have hp : (x.psi (ι u)).1 = u.1 := by dsimp [SameCtx.psi]; rw [hι, if_pos (by omega)]; omega
        exact (Fin.ext hp).symm ▸ hu
      · by_cases h3 : u.1 < x.jL.1
        · have hι : (ι u).1 = 2 + (x.jL.1 - u.1) := by dsimp [ι]; rw [if_neg h0, if_neg hu1', if_neg h2, if_pos h3]
          have hp : (x.psi (ι u)).1 = u.1 := by dsimp [SameCtx.psi]; rw [hι, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
          exact (Fin.ext hp).symm ▸ hu
        · by_cases h4 : u.1 = x.jL.1 + 1
          · have hv1 : 0 < x.V₁.length := by
              by_contra hv0
              have h1 := x.W_l_adj_1; have h2' := x.W_l_adj_2
              have hq1 : x.iL = ⟨1, by rw [x.W_len]; omega⟩ := Fin.ext (by dsimp; omega)
              have hjL2 : x.jL = cNext x.hW x.iL := by ext; rw [cNext_val, if_pos (by omega)]; omega
              have hjLn : cNext x.hW x.jL = u := by ext; rw [cNext_val, if_pos (by omega)]; omega
              rw [hq1] at h1; rw [← hjL2, hjLn] at h2'
              exact hne01 (hu.trans (h2'.symm.trans h1.symm))
            have hι : (ι u).1 = x.jC.1 := by dsimp [ι]; rw [if_neg h0, if_neg hu1', if_neg h2, if_neg h3, if_neg hujl, if_pos h4]
            have hp : x.psi (ι u) = cNext x.hW x.iL := by
              ext; dsimp [SameCtx.psi]; rw [hι, if_neg (by omega), if_neg (by omega), if_pos (le_refl _), cNext_val, if_pos (by omega)]; omega
            rw [hp]; have h2' := x.W_l_adj_2
            have hjLn : cNext x.hW x.jL = u := by ext; rw [cNext_val, if_pos (by omega)]; omega
            rw [hjLn] at h2'; exact hu.trans h2'.symm
          · have hι : (ι u).1 = x.jC.1 + 1 + (x.W.length - u.1) := by dsimp [ι]; rw [if_neg h0, if_neg hu1', if_neg h2, if_neg h3, if_neg hujl, if_neg h4]
            have hp : (x.psi (ι u)).1 = u.1 := by
              dsimp [SameCtx.psi]; rw [hι, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
            exact (Fin.ext hp).symm ▸ hu
  have hinj : ∀ a ∈ S, ∀ b ∈ S, ι a = ι b → a = b := by
    intro a ha b hb hab
    have ⟨ha1, hajl⟩ := hnot_jl a ha; have ⟨hb1, hbjl⟩ := hnot_jl b hb
    have ha2 := lt_of_lt_of_eq a.2 x.W_len; have hb2 := lt_of_lt_of_eq b.2 x.W_len
    have hv := congrArg Fin.val hab; dsimp [ι] at hv
    ext; split_ifs at hv <;> omega
  have hsub : S.image ι ⊆ T := by intro k hk; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk; exact hmem u hu
  by_cases hv2 : 0 < x.V₂.length
  · let extra : Fin x.W'.length := ⟨x.jC.1 + 1, by omega⟩
    have hex_T : extra ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [x.vertEq_iff, hpsi1]
      have hpsie : x.psi extra = ⟨0, x.hW⟩ := by
        ext; dsimp [SameCtx.psi, extra]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      rw [hpsie]; exact Relation.EqvGen.refl _
    have hex_not : extra ∉ S.image ι := by
      intro h; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h
      have ⟨hu1', hujl⟩ := hnot_jl u hu; have hu2' := lt_of_lt_of_eq u.2 x.W_len
      have hv := congrArg Fin.val heq; dsimp [ι, extra] at hv; split_ifs at hv <;> omega
    calc S.card = (S.image ι).card := (Finset.card_image_of_injOn hinj).symm
      _ < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hex_not (heq ▸ hex_T)⟩)
  · have hv1 : 0 < x.V₁.length := by
      by_contra hv0
      have h1 := x.W_l_adj_1; have h2' := x.W_l_adj_2
      have hq1 : x.iL = ⟨1, by rw [x.W_len]; omega⟩ := Fin.ext (by dsimp; omega)
      have hjL2 : x.jL = cNext x.hW x.iL := by ext; rw [cNext_val, if_pos (by omega)]; omega
      have hjLn : cNext x.hW x.jL = ⟨0, x.hW⟩ := by ext; rw [cNext_val, if_neg (by omega)]
      rw [hq1] at h1; rw [← hjL2, hjLn] at h2'
      exact hne01 (h2'.symm.trans h1.symm)
    have hex_T : x.jC ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [x.vertEq_iff, hpsi1]
      have hpsie : x.psi x.jC = cNext x.hW x.iL := by
        ext; dsimp [SameCtx.psi]; rw [if_neg (by omega), if_neg (by omega), if_pos (le_refl _), cNext_val, if_pos (by omega)]; omega
      have h2' := x.W_l_adj_2
      have hjLn : cNext x.hW x.jL = ⟨0, x.hW⟩ := by ext; rw [cNext_val, if_neg (by omega)]
      rw [hpsie]; rw [hjLn] at h2'; exact h2'.symm
    have hex_not : x.jC ∉ S.image ι := by
      intro h; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h
      have ⟨hu1', hujl⟩ := hnot_jl u hu; have hu2' := lt_of_lt_of_eq u.2 x.W_len
      have hv := congrArg Fin.val heq; dsimp [ι] at hv; split_ifs at hv <;> omega
    calc S.card = (S.image ι).card := (Finset.card_image_of_injOn hinj).symm
      _ < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hex_not (heq ▸ hex_T)⟩)

/- Stage 4B: Unified vertex & boundary reduction to Token list -/

private lemma isInterior_eq {W₁ W₂ : List PolyEdge} (heq : W₁ = W₂)
    {h1 : 0 < W₁.length} {h2 : 0 < W₂.length} {u : Fin W₁.length}
    (h : IsInterior W₁ h1 u) : IsInterior W₂ h2 (finCongr (by rw [heq]) u) := by
  subst heq; exact h

private lemma vertEq_eq {W₁ W₂ : List PolyEdge} (heq : W₁ = W₂)
    {h1 : 0 < W₁.length} {h2 : 0 < W₂.length} {u v : Fin W₁.length}
    (h : VertEq W₁ h1 u v) :
    VertEq W₂ h2 (finCongr (by rw [heq]) u) (finCongr (by rw [heq]) v) := by
  subst heq; exact h

private lemma vertCard_eq {W₁ W₂ : List PolyEdge} (heq : W₁ = W₂)
    {h1 : 0 < W₁.length} {h2 : 0 < W₂.length} (u : Fin W₁.length) :
    vertCard W₂ h2 (finCongr (by rw [heq]) u) = vertCard W₁ h1 u := by
  subst heq; rfl

private lemma getElem_eq_of_eq {W₁ W₂ : List PolyEdge} (heq : W₁ = W₂) (u : Fin W₁.length) :
    W₂[finCongr (by rw [heq]) u] = W₁[u] := by
  subst heq; rfl

private lemma getElem_fin_congr {W : List PolyEdge} {i j : Fin W.length} (h : i = j) :
    W[i] = W[j] := congrArg (fun k => W[k]) h

private lemma card_filter_hasLabel (l : ℕ) : ∀ (W : List PolyEdge),
    (Finset.univ.filter fun q : Fin W.length => hasLabel l W[q]).card = labelCount l W
  | [] => rfl
  | e :: W => by
    rw [labelCount, List.countP_cons]
    let S := Finset.univ.filter fun q : Fin (e :: W).length => hasLabel l (e :: W)[q]
    let T := (Finset.univ.filter fun q : Fin W.length => hasLabel l W[q]).image Fin.succ
    have hT : T.card = labelCount l W := by
      rw [Finset.card_image_of_injective _ (Fin.succ_injective W.length), card_filter_hasLabel l W]
    have h0_not : (0 : Fin (e :: W).length) ∉ T := by simp [T]
    by_cases he : hasLabel l e = true
    · have hS : S = insert 0 T := by
        ext q; refine Fin.cases ?_ ?_ q <;> simp [S, T, he]
      change S.card = _; rw [hS, Finset.card_insert_of_notMem h0_not, hT, he]; simp [labelCount, Nat.add_comm]
    · have hS : S = T := by
        ext q; refine Fin.cases ?_ ?_ q <;> simp [S, T, he]
      change S.card = _; rw [hS, hT, Bool.eq_false_iff.mpr he]; simp [labelCount]

private lemma cutPaste_grow_interior [PolyMoveEnv] {W : List PolyEdge} (hV : ValidWord W) (hL : 0 < W.length)
    (hInt : IsInterior W hL ⟨0, hL⟩) (h1 : 1 < W.length)
    (hne01 : ¬VertEq W hL ⟨0, hL⟩ ⟨1, h1⟩)
    {l₀ l₁ : ℕ} {d₀ d₁ : Bool} (hW0 : W[0] = .pair l₀ d₀) (hW1 : W[1] = .pair l₁ d₁) (hl01 : l₁ ≠ l₀) :
    ∃ W' : List PolyEdge, ValidWord W' ∧ W'.length = W.length ∧ PolyEquiv W W' ∧
      ∃ (hL' : 0 < W'.length) (u' : Fin W'.length),
        IsInterior W' hL' u' ∧ vertCard W hL ⟨0, hL⟩ < vertCard W' hL' u' := by
  have hW_eq : W = [.pair l₀ d₀, .pair l₁ d₁] ++ W.drop 2 := by
    have h0 := List.drop_eq_getElem_cons hL
    have h1' := List.drop_eq_getElem_cons h1
    simp only [List.drop_zero] at h0
    rw [h0, h1', hW0, hW1]; rfl
  have hlc1_W : labelCount l₁ W = 2 := by
    have hpos : 1 ≤ labelCount l₁ W := List.countP_pos_iff.mpr ⟨W[1], List.getElem_mem h1, by rw [hW1]; simp [hasLabel]⟩
    rcases hV.2 l₁ with h0 | h2; omega; exact h2
  have hlc1_R : labelCount l₁ (W.drop 2) = 1 := by
    rw [hW_eq, labelCount_append] at hlc1_W
    have hp : labelCount l₁ [.pair l₀ d₀, .pair l₁ d₁] = 1 := by simp [labelCount, hasLabel, hl01.symm]
    omega
  obtain ⟨V₁, V₂, d₂, hR_eq, hlV₁⟩ := split_at_label (by omega : 1 ≤ labelCount l₁ (W.drop 2))
  have hlV₂ : labelCount l₁ V₂ = 0 := by
    rw [hR_eq, labelCount_append, labelCount_append, hlV₁] at hlc1_R
    have hs : labelCount l₁ [.pair l₁ d₂] = 1 := by simp [labelCount, hasLabel]
    omega
  let c := freshLabel W
  have hcW : labelCount c W = 0 := labelCount_freshLabel W
  have hcl : c ≠ l₁ := fun h => by
    have h0 := (labelCount_eq_zero_iff c W).mp hcW ⟨1, h1⟩ d₁
    change W[1] ≠ .pair c d₁ at h0; rw [h, hW1] at h0; exact h0 rfl
  have hW_split : W = ([.pair l₀ d₀] ++ [.pair l₁ d₁] ++ []) ++ (V₁ ++ [.pair l₁ d₂] ++ V₂) := by
    rw [hW_eq, hR_eq]; simp
  have hc_parts : labelCount c [.pair l₀ d₀] = 0 ∧ labelCount c V₁ = 0 ∧ labelCount c V₂ = 0 := by
    rw [hW_split] at hcW; repeat rw [labelCount_append] at hcW
    exact ⟨by omega, by omega, by omega⟩
  have hl_u1 : labelCount l₁ [.pair l₀ d₀] = 0 := by simp [labelCount, hasLabel, hl01.symm]
  by_cases hd : d₂ = d₁
  · rcases hd with rfl
    let x : SameCtx :=
      { U₁ := [.pair l₀ d₀], U₂ := [], V₁ := V₁, V₂ := V₂, l := l₁, c := c, d := d₂,
        hl_U₁ := hl_u1, hl_U₂ := rfl, hl_V₁ := hlV₁, hl_V₂ := hlV₂,
        hc_U₁ := hc_parts.1, hc_U₂ := rfl, hc_V₁ := hc_parts.2.1, hc_V₂ := hc_parts.2.2, hcl := hcl }
    have hxW : x.W = W := hW_split.symm
    have hV' : ValidWord x.W' := validWord_cutPaste_same (hxW.symm ▸ hV) hl_u1 rfl hlV₁ hlV₂ hc_parts.1 rfl hc_parts.2.1 hc_parts.2.2 hcl
    have heq : PolyEquiv W x.W' := hxW ▸ polyEquiv_cutPaste_same [.pair l₀ d₀] [] V₁ V₂ l₁ c d₂
      hl_u1 rfl hlV₁ hlV₂ hc_parts.1 rfl hc_parts.2.1 hc_parts.2.2 hcl
    have h0_eq : finCongr (by rw [hxW.symm]) (⟨0, hL⟩ : Fin W.length) = ⟨0, x.hW⟩ := rfl
    have hInt_x : IsInterior x.W x.hW ⟨0, x.hW⟩ := h0_eq ▸ isInterior_eq hxW.symm hInt
    have hne_x : ¬VertEq x.W x.hW ⟨0, x.hW⟩ ⟨1, by rw [x.W_len]; omega⟩ := fun h =>
      hne01 (vertEq_eq hxW h)
    have hpsi1 : x.psi ⟨1, by rw [x.W'_len]; omega⟩ = ⟨0, x.hW⟩ := by
      ext; simp [SameCtx.psi, x]
    have hInt' : IsInterior x.W' x.hW' ⟨1, by rw [x.W'_len]; omega⟩ :=
      x.isInterior hInt_x (hpsi1.symm ▸ Relation.EqvGen.refl _)
    have hcard : vertCard x.W x.hW ⟨0, x.hW⟩ < vertCard x.W' x.hW' ⟨1, by rw [x.W'_len]; omega⟩ :=
      x.grow_vertCard rfl rfl hne_x
    have hcard' : vertCard W hL ⟨0, hL⟩ < vertCard x.W' x.hW' ⟨1, by rw [x.W'_len]; omega⟩ := by
      rwa [← vertCard_eq hxW.symm ⟨0, hL⟩, h0_eq]
    exact ⟨x.W', hV', by rw [x.W'_len, ← x.W_len, hxW], heq, x.hW', ⟨1, by rw [x.W'_len]; omega⟩, hInt', hcard'⟩
  · have hd2 : d₂ = !d₁ := by cases d₁ <;> cases d₂ <;> simp at hd ⊢
    rcases hd2 with rfl
    let x : OppCtx :=
      { U₁ := [.pair l₀ d₀], U₂ := [], V₁ := V₁, V₂ := V₂, l := l₁, c := c, d := d₁,
        hl_U₁ := hl_u1, hl_U₂ := rfl, hl_V₁ := hlV₁, hl_V₂ := hlV₂,
        hc_U₁ := hc_parts.1, hc_U₂ := rfl, hc_V₁ := hc_parts.2.1, hc_V₂ := hc_parts.2.2, hcl := hcl }
    have hxW : x.W = W := hW_split.symm
    have hV' : ValidWord x.W' := validWord_cutPaste_opp (hxW.symm ▸ hV) hl_u1 rfl hlV₁ hlV₂ hc_parts.1 rfl hc_parts.2.1 hc_parts.2.2 hcl
    have heq : PolyEquiv W x.W' := hxW ▸ polyEquiv_cutPaste_opp [.pair l₀ d₀] [] V₁ V₂ l₁ c d₁
      hl_u1 rfl hlV₁ hlV₂ hc_parts.1 rfl hc_parts.2.1 hc_parts.2.2 hcl
    have h0_eq : finCongr (by rw [hxW.symm]) (⟨0, hL⟩ : Fin W.length) = ⟨0, x.hW⟩ := rfl
    have hInt_x : IsInterior x.W x.hW ⟨0, x.hW⟩ := h0_eq ▸ isInterior_eq hxW.symm hInt
    have hne_x : ¬VertEq x.W x.hW ⟨0, x.hW⟩ ⟨1, by rw [x.W_len]; omega⟩ := fun h =>
      hne01 (vertEq_eq hxW h)
    have hpsi1 : x.psi ⟨1, by rw [x.W'_len]; omega⟩ = ⟨0, x.hW⟩ := by
      ext; simp [OppCtx.psi, x]
    have hInt' : IsInterior x.W' x.hW' ⟨1, by rw [x.W'_len]; omega⟩ :=
      x.isInterior hInt_x (hpsi1.symm ▸ Relation.EqvGen.refl _)
    have hcard : vertCard x.W x.hW ⟨0, x.hW⟩ < vertCard x.W' x.hW' ⟨1, by rw [x.W'_len]; omega⟩ :=
      x.grow_vertCard rfl rfl hne_x
    have hcard' : vertCard W hL ⟨0, hL⟩ < vertCard x.W' x.hW' ⟨1, by rw [x.W'_len]; omega⟩ := by
      rwa [← vertCard_eq hxW.symm ⟨0, hL⟩, h0_eq]
    exact ⟨x.W', hV', by rw [x.W'_len, ← x.W_len, hxW], heq, x.hW', ⟨1, by rw [x.W'_len]; omega⟩, hInt', hcard'⟩

private lemma isInterior_mergeFree {a b : ℕ} {U : List PolyEdge} (_hU : 1 ≤ U.length)
    (h1 : 0 < (.free a :: .free b :: U).length) (h2 : 0 < (.free a :: U).length)
    {u₀ : Fin (.free a :: .free b :: U).length} (hInt : IsInterior (.free a :: .free b :: U) h1 u₀) :
    ∃ u' : Fin (.free a :: U).length, IsInterior (.free a :: U) h2 u' := by
  let W₁ := PolyEdge.free a :: .free b :: U
  let W₂ := PolyEdge.free a :: U
  have hlen1 : W₁.length = U.length + 2 := rfl
  have hlen2 : W₂.length = U.length + 1 := rfl
  have hu_ge : 3 ≤ u₀.1 := by
    have ⟨hf1, hf2⟩ := hInt u₀ (Relation.EqvGen.refl _)
    by_contra hlt
    have hcases : u₀.1 = 0 ∨ u₀.1 = 1 ∨ u₀.1 = 2 := by omega
    rcases hcases with h0 | h1' | h2'
    · have : W₁[u₀] = .free a := by change W₁[u₀.1] = _; simp [W₁, h0]
      rw [this] at hf1; simp [isFree] at hf1
    · have : W₁[u₀] = .free b := by change W₁[u₀.1] = _; simp [W₁, h1']
      rw [this] at hf1; simp [isFree] at hf1
    · have hp : (cPrev h1 u₀).1 = 1 := by rw [cPrev_val, if_pos (by omega)]; omega
      have : W₁[cPrev h1 u₀] = .free b := by change W₁[(cPrev h1 u₀).1] = _; simp [W₁, hp]
      rw [this] at hf2; simp [isFree] at hf2
  let g : Fin W₂.length → Fin W₁.length := fun k =>
    ⟨if k.1 = 0 then 0 else k.1 + 1, by have := k.2; split_ifs <;> omega⟩
  have hg_inj : Function.Injective g := by
    intro x y h; have hv := congrArg Fin.val h; dsimp [g] at hv; ext; split_ifs at hv <;> omega
  have hg_get : ∀ i : Fin W₂.length, 0 < i.1 → W₁[g i] = W₂[i] := by
    intro i hi
    have hgi : (g i).1 = i.1 + 1 := by dsimp [g]; rw [if_neg (by omega)]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.1 ≠ 0)
    change (PolyEdge.free a :: .free b :: U)[(g i).1] = (PolyEdge.free a :: U)[i.1]
    simp only [hgi, hm, List.getElem_cons_succ]
  have hg_next : ∀ i : Fin W₂.length, 0 < i.1 → g (cNext h2 i) = cNext h1 (g i) := by
    intro i hi; have hi2 := i.2
    have hgi : (g i).1 = i.1 + 1 := by dsimp [g]; rw [if_neg (by omega)]
    ext; dsimp [g]; rw [cNext_val, cNext_val, hgi]
    by_cases hlt : i.1 + 1 < W₂.length
    · rw [if_pos hlt, if_neg (by omega), if_pos (by omega)]
    · rw [if_neg hlt, if_pos rfl, if_neg (by omega)]
  have hmap : ∀ x y, VertEq W₂ h2 x y → VertEq W₁ h1 (g x) (g y) := by
    intro x y hxy; refine vertEq_map g ?_ hxy
    rintro p q ⟨i, j, l, d₁, d₂, hij, hi, hj, hpq⟩
    have hi0 : 0 < i.1 := by
      by_contra h; have h0 : i.1 = 0 := by omega
      have hfree : W₂[i] = .free a := by change W₂[i.1] = _; simp [W₂, h0]
      rw [hfree] at hi; cases hi
    have hj0 : 0 < j.1 := by
      by_contra h; have h0 : j.1 = 0 := by omega
      have hfree : W₂[j] = .free a := by change W₂[j.1] = _; simp [W₂, h0]
      rw [hfree] at hj; cases hj
    refine Relation.EqvGen.rel _ _ ⟨g i, g j, l, d₁, d₂, fun h => hij (hg_inj h),
      (hg_get i hi0).trans hi, (hg_get j hj0).trans hj, ?_⟩
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; constructor
      · cases d₁; exact hg_next i hi0; rfl
      · cases d₂; exact hg_next j hj0; rfl
    · right; constructor
      · cases d₁; rfl; exact hg_next i hi0
      · cases d₂; rfl; exact hg_next j hj0
  let u' : Fin W₂.length := ⟨u₀.1 - 1, by have hu2 : u₀.1 < W₁.length := u₀.2; omega⟩
  have hgu' : g u' = u₀ := by ext; dsimp [g, u']; rw [if_neg (by omega)]; omega
  refine ⟨u', fun v hv => ?_⟩
  have hgv : VertEq W₁ h1 u₀ (g v) := hgu' ▸ hmap u' v hv
  have ⟨hf1, hf2⟩ := hInt (g v) hgv
  have hgv_ge : 3 ≤ (g v).1 := by
    by_contra hlt
    have hcases : (g v).1 = 0 ∨ (g v).1 = 1 ∨ (g v).1 = 2 := by omega
    rcases hcases with h0 | h1' | h2'
    · have : W₁[g v] = .free a := by change W₁[(g v).1] = _; simp [W₁, h0]
      rw [this] at hf1; simp [isFree] at hf1
    · have : W₁[g v] = .free b := by change W₁[(g v).1] = _; simp [W₁, h1']
      rw [this] at hf1; simp [isFree] at hf1
    · have hp : (cPrev h1 (g v)).1 = 1 := by rw [cPrev_val, if_pos (by omega)]; omega
      have : W₁[cPrev h1 (g v)] = .free b := by change W₁[(cPrev h1 (g v)).1] = _; simp [W₁, hp]
      rw [this] at hf2; simp [isFree] at hf2
  have hv_ge : 2 ≤ v.1 := by dsimp [g] at hgv_ge; split_ifs at hgv_ge <;> omega
  have hgv_val : (g v).1 = v.1 + 1 := by dsimp [g]; rw [if_neg (by omega)]
  have hp2_val : (cPrev h2 v).1 = v.1 - 1 := by rw [cPrev_val, if_pos (by omega)]
  have hprev_eq : g (cPrev h2 v) = cPrev h1 (g v) := by
    ext; dsimp [g]; rw [hp2_val, if_neg (by omega), cPrev_val, hgv_val, if_pos (by omega)]; omega
  rw [← hg_get v (by omega), ← hg_get (cPrev h2 v) (by omega), hprev_eq]
  exact ⟨hf1, hf2⟩

private lemma isInterior_cancel {U : List PolyEdge} {c : ℕ} {d : Bool}
    (_hU : 2 ≤ U.length) (h1 : 0 < (U ++ [PolyEdge.pair c d, .pair c (!d)]).length) (h2 : 0 < U.length)
    {u₀ : Fin (U ++ [PolyEdge.pair c d, .pair c (!d)]).length}
    (hInt : IsInterior (U ++ [PolyEdge.pair c d, .pair c (!d)]) h1 u₀) (hne : u₀.1 ≠ U.length + 1) :
    ∃ u' : Fin U.length, IsInterior U h2 u' := by
  let W := U ++ [.pair c d, .pair c (!d)]
  have hWlen : W.length = U.length + 2 := by simp [W]
  have h1len : (U ++ [PolyEdge.pair c d, .pair c (!d)]).length = U.length + 2 := hWlen
  let i1 : Fin W.length := ⟨U.length, by omega⟩
  let i2 : Fin W.length := ⟨U.length + 1, by omega⟩
  have hWi1 : W[i1] = .pair c d := by change (U ++ [.pair c d, .pair c (!d)])[U.length] = _; rw [List.getElem_append_right (le_refl _)]; simp
  have hWi2 : W[i2] = .pair c (!d) := by change (U ++ [.pair c d, .pair c (!d)])[U.length + 1] = _; rw [List.getElem_append_right (by omega)]; simp
  have h0m : VertEq W h1 ⟨0, h1⟩ i1 := by
    have hne12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have hnext2 : cNext h1 i2 = ⟨0, h1⟩ := by ext; rw [cNext_val]; dsimp [i2]; rw [if_neg (by omega)]
    cases d
    · simpa [edgeDst, hnext2] using (vertEq_pair_dst (hL := h1) hne12 hWi1 hWi2).symm
    · simpa [edgeSrc, hnext2] using (vertEq_pair_src (hL := h1) hne12 hWi1 hWi2).symm
  let g : Fin U.length → Fin W.length := fun k => ⟨k.1, by have := k.2; omega⟩
  have hg_inj : Function.Injective g := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; exact this)
  have hg_get : ∀ i : Fin U.length, W[g i] = U[i] := fun i => List.getElem_append_left i.2
  have hg_next : ∀ i : Fin U.length, VertEq W h1 (g (cNext h2 i)) (cNext h1 (g i)) := by
    intro i; have hi2 := i.2
    by_cases hlt : i.1 + 1 < U.length
    · suffices g (cNext h2 i) = cNext h1 (g i) by rw [this]; exact Relation.EqvGen.refl _
      ext; rw [cNext_val, cNext_val]; dsimp [g]; rw [if_pos hlt, if_pos (by omega)]
    · have h1' : g (cNext h2 i) = ⟨0, h1⟩ := by ext; dsimp [g]; rw [cNext_val, if_neg hlt]
      have h2' : cNext h1 (g i) = i1 := by ext; rw [cNext_val]; dsimp [g, i1]; rw [if_pos (by omega)]; omega
      rw [h1', h2']; exact h0m
  have hmap : ∀ x y, VertEq U h2 x y → VertEq W h1 (g x) (g y) := by
    intro x y hxy; refine vertEq_map g ?_ hxy
    rintro p q ⟨i, j, l, d₁, d₂, hij, hi, hj, hpq⟩
    have hmid_s := vertEq_pair_src (hL := h1) (fun h => hij (hg_inj h)) ((hg_get i).trans hi) ((hg_get j).trans hj)
    have hmid_d := vertEq_pair_dst (hL := h1) (fun h => hij (hg_inj h)) ((hg_get i).trans hi) ((hg_get j).trans hj)
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ha : VertEq W h1 (g (edgeSrc h2 i d₁)) (edgeSrc h1 (g i) d₁) := by
        cases d₁; exact hg_next i; exact Relation.EqvGen.refl _
      have hb : VertEq W h1 (g (edgeSrc h2 j d₂)) (edgeSrc h1 (g j) d₂) := by
        cases d₂; exact hg_next j; exact Relation.EqvGen.refl _
      exact ha.trans (hmid_s.trans hb.symm)
    · have ha : VertEq W h1 (g (edgeDst h2 i d₁)) (edgeDst h1 (g i) d₁) := by
        cases d₁; exact Relation.EqvGen.refl _; exact hg_next i
      have hb : VertEq W h1 (g (edgeDst h2 j d₂)) (edgeDst h1 (g j) d₂) := by
        cases d₂; exact Relation.EqvGen.refl _; exact hg_next j
      exact ha.trans (hmid_d.trans hb.symm)
  let u' : Fin U.length := ⟨if u₀.1 < U.length then u₀.1 else 0, by split_ifs <;> omega⟩
  have hgu' : VertEq W h1 u₀ (g u') := by
    by_cases hlt : u₀.1 < U.length
    · suffices u₀ = g u' by rw [this]; exact Relation.EqvGen.refl _
      ext; dsimp [g, u']; rw [if_pos hlt]
    · have hu2 : u₀.1 < U.length + 2 := by simpa using u₀.2
      have hu_eq : u₀ = i1 := Fin.ext (by dsimp [i1]; omega)
      have hg0 : g u' = ⟨0, h1⟩ := by ext; dsimp [g, u']; rw [if_neg hlt]
      rw [hu_eq, hg0]; exact h0m.symm
  refine ⟨u', fun v hv => ?_⟩
  have hgv : VertEq W h1 u₀ (g v) := hgu'.trans (hmap u' v hv)
  constructor
  · rw [← hg_get v]; exact (hInt (g v) hgv).1
  · rw [← hg_get (cPrev h2 v)]
    by_cases hv0 : 0 < v.1
    · have hp : g (cPrev h2 v) = cPrev h1 (g v) := by
        ext; dsimp [g]; rw [cPrev_val, cPrev_val, if_pos hv0, if_pos hv0]
      rw [getElem_fin_congr hp]; exact (hInt (g v) hgv).2
    · have hgv0 : g v = ⟨0, h1⟩ := by ext; dsimp [g]; omega
      have hgp : g (cPrev h2 v) = cPrev h1 i1 := by
        ext; dsimp [g, i1]; rw [cPrev_val, cPrev_val, if_neg hv0, if_pos (by omega)]
      rw [getElem_fin_congr hgp]; exact (hInt i1 ((hgv0 ▸ hgv).trans h0m)).2

private lemma isInterior_uncancel {W : List PolyEdge} {c : ℕ} (hc : labelCount c W = 0)
    (h1 : 0 < (W ++ [PolyEdge.pair c true, .pair c false]).length) :
    IsInterior (W ++ [PolyEdge.pair c true, .pair c false]) h1 ⟨W.length + 1, by simp⟩ := by
  let W' := W ++ [.pair c true, .pair c false]
  have hlen : W'.length = W.length + 2 := by simp [W']
  let u₀ : Fin W'.length := ⟨W.length + 1, by simp [W']⟩
  have hstep : ∀ a b : Fin W'.length, CornerAdj W' h1 a b → (a = u₀ ↔ b = u₀) := by
    have hdir : ∀ a b : Fin W'.length, CornerAdj W' h1 a b → a = u₀ → b = u₀ := by
      rintro a b ⟨i, j, l, d₁, d₂, hij, hi, hj, hab⟩ ha
      have hi_c : i.1 = W.length ∨ i.1 = W.length + 1 := by
        rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · cases d₁
          · simp only [edgeSrc, Bool.false_eq_true, ↓reduceIte] at ha
            have h2 := congrArg Fin.val ha; rw [cNext_val] at h2; dsimp [u₀] at h2
            by_cases hlt : i.1 + 1 < W'.length
            · rw [if_pos hlt] at h2; omega
            · rw [if_neg hlt] at h2; omega
          · simp only [edgeSrc, ↓reduceIte] at ha; exact Or.inr (congrArg Fin.val ha)
        · cases d₁
          · simp only [edgeDst, Bool.false_eq_true, ↓reduceIte] at ha; exact Or.inr (congrArg Fin.val ha)
          · simp only [edgeDst, ↓reduceIte] at ha
            have h2 := congrArg Fin.val ha; rw [cNext_val] at h2; dsimp [u₀] at h2
            by_cases hlt : i.1 + 1 < W'.length
            · rw [if_pos hlt] at h2; omega
            · rw [if_neg hlt] at h2; omega
      have hl_eq : l = c ∧ (i.1 = W.length → d₁ = true) ∧ (i.1 = W.length + 1 → d₁ = false) := by
        rcases hi_c with h | h
        · have : W'[i] = .pair c true := by change (W ++ [.pair c true, .pair c false])[i.1] = _; rw [List.getElem_append_right (by omega)]; simp [h]
          rw [this] at hi; injection hi with h1' h2'; exact ⟨h1'.symm, fun _ => h2'.symm, fun h' => by omega⟩
        · have : W'[i] = .pair c false := by change (W ++ [.pair c true, .pair c false])[i.1] = _; rw [List.getElem_append_right (by omega)]; simp [h]
          rw [this] at hi; injection hi with h1' h2'; exact ⟨h1'.symm, fun h' => by omega, fun _ => h2'.symm⟩
      obtain ⟨rfl, hdi1, hdi2⟩ := hl_eq
      have hj_ge : W.length ≤ j.1 := by
        by_contra hlt; have hlt' : j.1 < W.length := by omega
        have : W'[j] = W[j.1] := List.getElem_append_left hlt'
        rw [this] at hj; exact (labelCount_eq_zero_iff l W).mp hc ⟨j.1, hlt'⟩ d₂ hj
      have hj_eq : j.1 = W.length ∨ j.1 = W.length + 1 := by have := j.2; omega
      rcases hi_c with hi1 | hi2 <;> rcases hj_eq with hj1 | hj2
      · exact (hij (Fin.ext (hi1.trans hj1.symm))).elim
      · have hd1 := hdi1 hi1
        have hd2 : d₂ = false := by
          have : W'[j] = .pair l false := by change (W ++ [.pair l true, .pair l false])[j.1] = _; rw [List.getElem_append_right (by omega)]; simp [hj2]
          rw [this] at hj; injection hj with _ h; exact h.symm
        subst hd1; subst hd2
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := congrArg Fin.val ha; dsimp [edgeSrc, u₀] at this; omega
        · ext; dsimp [edgeDst, u₀]; exact hj2
      · have hd1 := hdi2 hi2
        have hd2 : d₂ = true := by
          have : W'[j] = .pair l true := by change (W ++ [.pair l true, .pair l false])[j.1] = _; rw [List.getElem_append_right (by omega)]; simp [hj1]
          rw [this] at hj; injection hj with _ h; exact h.symm
        subst hd1; subst hd2
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h2 := congrArg Fin.val ha; dsimp [edgeSrc, u₀] at h2; rw [cNext_val] at h2
          by_cases hlt : i.1 + 1 < W'.length
          · rw [if_pos hlt] at h2; omega
          · rw [if_neg hlt] at h2; omega
        · ext; dsimp [edgeDst, u₀]; rw [cNext_val, if_pos (by omega)]; omega
      · exact (hij (Fin.ext (hi2.trans hj2.symm))).elim
    intro a b hab
    exact ⟨hdir a b hab, hdir b a (by
      rcases hab with ⟨i, j, l, d₁, d₂, hij, hi, hj, h⟩
      exact ⟨j, i, l, d₂, d₁, hij.symm, hj, hi, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩⟩)⟩
  have hisol : ∀ v, VertEq W' h1 u₀ v → v = u₀ := by
    intro v hv
    have hiff : ∀ a b, VertEq W' h1 a b → (a = u₀ ↔ b = u₀) := by
      intro a b h; induction h with
      | rel _ _ hr => exact hstep _ _ hr
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hiff u₀ v hv).mp rfl
  intro v hv
  rw [hisol v hv]
  have h1' : W'[u₀] = .pair c false := by change (W ++ [.pair c true, .pair c false])[W.length + 1] = _; rw [List.getElem_append_right (by omega)]; simp
  have hp : cPrev h1 u₀ = ⟨W.length, by simp⟩ := by ext; rw [cPrev_val]; dsimp [u₀]
  have h2' : W'[cPrev h1 u₀] = .pair c true :=
    (getElem_fin_congr hp).trans (by change (W ++ [.pair c true, .pair c false])[W.length] = _; rw [List.getElem_append_right (le_refl _)]; simp)
  rw [h1', h2']; exact ⟨rfl, rfl⟩

private inductive Token : Type
  | edge (l : ℕ) (d : Bool)
  | cuff (c f : ℕ) (d : Bool)

private def expandToken : Token → List PolyEdge
  | .edge l d => [.pair l d]
  | .cuff c f d => [.pair c d, .free f, .pair c (!d)]

private def expandTokens (ts : List Token) : List PolyEdge := ts.flatMap expandToken

private lemma expandTokens_append (t1 t2 : List Token) :
    expandTokens (t1 ++ t2) = expandTokens t1 ++ expandTokens t2 := List.flatMap_append

private lemma vertEq_of_mate {W : List PolyEdge} (hV : ValidWord W) (_hL : 0 < W.length)
    (i : Fin W.length) {l : ℕ} {d : Bool} (hi : W[i] = .pair l d) :
    ∃ (j : Fin W.length) (d₂ : Bool), j ≠ i ∧ W[j] = .pair l d₂ := by
  have hpos : 1 ≤ labelCount l W := List.countP_pos_iff.mpr ⟨W[i], List.getElem_mem i.2, by rw [hi]; simp [hasLabel]⟩
  have h2 : labelCount l W = 2 := by rcases hV.2 l with h0 | h2; omega; exact h2
  have hsplit : W = W.take i.1 ++ [W[i]] ++ W.drop (i.1 + 1) := by
    have h1 := List.take_append_drop i.1 W
    have h2' : W.drop i.1 = W[i] :: W.drop (i.1 + 1) := List.drop_eq_getElem_cons i.2
    rw [h2'] at h1; exact h1.symm.trans (by simp)
  have hother : 1 ≤ labelCount l (W.take i.1) + labelCount l (W.drop (i.1 + 1)) := by
    rw [hsplit, labelCount_append, labelCount_append, hi] at h2
    have : labelCount l [.pair l d] = 1 := by simp [labelCount, hasLabel]
    omega
  by_cases hleft : 1 ≤ labelCount l (W.take i.1)
  · obtain ⟨e, he_mem, he_hl⟩ := List.countP_pos_iff.mp hleft
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp he_mem
    have hklt : k < i.1 := by simp at hk; omega
    have hwk : W[k]'(by omega) = e := by rw [← hke, List.getElem_take]
    cases he : e with
    | free _ => rw [he] at he_hl; simp [hasLabel] at he_hl
    | pair l' d₂ =>
      rw [he] at he_hl; simp [hasLabel] at he_hl; subst he_hl
      exact ⟨⟨k, by omega⟩, d₂, fun h => by have := congrArg Fin.val h; dsimp at this; omega, hwk.trans he⟩
  · have hright : 1 ≤ labelCount l (W.drop (i.1 + 1)) := by omega
    obtain ⟨e, he_mem, he_hl⟩ := List.countP_pos_iff.mp hright
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp he_mem
    have hklt : i.1 + 1 + k < W.length := by simp at hk; omega
    have hwk : W[i.1 + 1 + k]'hklt = e := by rw [← hke, List.getElem_drop]
    cases he : e with
    | free _ => rw [he] at he_hl; simp [hasLabel] at he_hl
    | pair l' d₂ =>
      rw [he] at he_hl; simp [hasLabel] at he_hl; subst he_hl
      exact ⟨⟨i.1 + 1 + k, hklt⟩, d₂, fun h => by have := congrArg Fin.val h; dsimp at this; omega, hwk.trans he⟩

private lemma mergeFree_progress [PolyMoveEnv] {W : List PolyEdge} (hV : ValidWord W) (hL : 0 < W.length)
    (hInt : IsInterior W hL ⟨0, hL⟩) (h3 : 3 ≤ W.length)
    {l f₁ f₂ : ℕ} {d d₂ : Bool} (k : ℕ) (hk : k + 2 < W.length)
    (hWk : W[k]'(by omega) = .pair l d) (hWk1 : W[k + 1]'(by omega) = .free f₁)
    (j : Fin W.length) (hjk : j.1 ≠ k) (hWj : W[j] = .pair l d₂)
    (hfree_other : (d = d₂ → W[cNext hL j] = .free f₂) ∧
                   (d ≠ d₂ → W[cPrev hL j] = .free f₂ ∧ (cPrev hL j).1 ≠ k + 1)) :
    ∃ W' : List PolyEdge, ValidWord W' ∧ W'.length < W.length ∧ PolyEquiv W W' ∧
      ∃ (hL' : 0 < W'.length) (u' : Fin W'.length), IsInterior W' hL' u' := by
  -- Rotate k to 0
  let U := W.take k; let V := W.drop k
  have hUV : U ++ V = W := List.take_append_drop k W
  have hUlen : U.length = k := List.length_take_of_le (by omega)
  let W₁ := V ++ U
  have hW₁_len : W₁.length = W.length := by rw [← hUV]; simp [W₁, Nat.add_comm]
  have h1 : 0 < W₁.length := by omega
  have h1lt : 1 < W₁.length := by omega
  have hV₁ : ValidWord W₁ := validWord_rotate (hUV.symm ▸ hV)
  have heq1 : PolyEquiv W W₁ := hUV ▸ polyEquiv_rotate U V
  let r := rotEquiv U V
  have hr_len : (U ++ V).length = W.length := by rw [hUV]
  have hInt1 : IsInterior W₁ h1 (r (finCongr hr_len.symm ⟨0, hL⟩)) :=
    isInterior_rotate U V (hr_len.symm ▸ hL) h1 (isInterior_eq hUV.symm hInt)
  have hrk : r (finCongr hr_len.symm ⟨k, by omega⟩) = ⟨0, h1⟩ := by
    ext; dsimp [r, rotEquiv]; rw [hUlen, if_neg (by omega)]; omega
  have hrk1 : r (finCongr hr_len.symm ⟨k + 1, by omega⟩) = ⟨1, h1lt⟩ := by
    ext; dsimp [r, rotEquiv]; rw [hUlen, if_neg (by omega)]; omega
  have hW₁_0 : W₁[0] = .pair l d :=
    (getElem_fin_congr hrk.symm).trans ((rotEquiv_get U V (finCongr hr_len.symm ⟨k, by omega⟩)).trans
      ((getElem_eq_of_eq hUV.symm ⟨k, by omega⟩).trans hWk))
  have hW₁_1 : W₁[1] = .free f₁ :=
    (getElem_fin_congr hrk1.symm).trans ((rotEquiv_get U V (finCongr hr_len.symm ⟨k + 1, by omega⟩)).trans
      ((getElem_eq_of_eq hUV.symm ⟨k + 1, by omega⟩).trans hWk1))
  let j₁ : Fin W₁.length := r (finCongr hr_len.symm j)
  have hj₁_get : W₁[j₁] = .pair l d₂ :=
    (rotEquiv_get U V (finCongr hr_len.symm j)).trans ((getElem_eq_of_eq hUV.symm j).trans hWj)
  have hj₁_ge2 : 2 ≤ j₁.1 := by
    by_contra hlt
    have h01 : j₁.1 = 0 ∨ j₁.1 = 1 := by omega
    rcases h01 with h0 | h1'
    · have : j₁ = r (finCongr hr_len.symm ⟨k, by omega⟩) := by rw [hrk]; exact Fin.ext h0
      have := congrArg Fin.val ((finCongr hr_len.symm).injective (r.injective this))
      exact hjk this
    · have : W₁[j₁] = .free f₁ := by change W₁[j₁.1] = _; simp [h1', hW₁_1]
      rw [hj₁_get] at this; cases this
  have hlc_l : labelCount l W₁ = 2 := by
    have hpos : 1 ≤ labelCount l W₁ := List.countP_pos_iff.mpr ⟨W₁[0], List.getElem_mem h1, by rw [hW₁_0]; simp [hasLabel]⟩
    rcases hV₁.2 l with h0 | h2; omega; exact h2
  let c := freshLabel W₁
  have hcW₁ : labelCount c W₁ = 0 := labelCount_freshLabel W₁
  have hcl : c ≠ l := fun h => by
    have h0 := (labelCount_eq_zero_iff c W₁).mp hcW₁ ⟨0, h1⟩ d
    change W₁[0] ≠ .pair c d at h0; rw [h, hW₁_0] at h0; exact h0 rfl
  let u₁ := r (finCongr hr_len.symm ⟨0, hL⟩)
  by_cases hd : d = d₂
  · rcases hd with rfl
    have hnext_f : W₁[cNext h1 j₁] = .free f₂ := by
      have h1' := rotEquiv_cNext U V (hr_len.symm ▸ hL) h1 (finCongr hr_len.symm j)
      have h2' := rotEquiv_get U V (cNext (hr_len.symm ▸ hL) (finCongr hr_len.symm j))
      simp only [h1'] at h2'
      have hcn : cNext (hr_len.symm ▸ hL) (finCongr hr_len.symm j) = finCongr hr_len.symm (cNext hL j) := by
        ext; simp [cNext_val, hr_len]
      simp only [hcn] at h2'
      exact h2'.trans ((getElem_eq_of_eq hUV.symm (cNext hL j)).trans (hfree_other.1 rfl))
    have hj₁_lt : j₁.1 + 1 < W₁.length := by
      by_contra hge
      have hcn : cNext h1 j₁ = ⟨0, h1⟩ := by ext; rw [cNext_val, if_neg hge]
      simp only [hcn] at hnext_f; change W₁[0] = .free f₂ at hnext_f; rw [hW₁_0] at hnext_f; cases hnext_f
    let X := (W₁.take j₁.1).drop 2
    let Y' := W₁.drop (j₁.1 + 2)
    have hW₁_eq : W₁ = ([] ++ [.pair l d] ++ (.free f₁ :: X)) ++ ([] ++ [.pair l d] ++ (.free f₂ :: Y')) := by
      have htake_len : (W₁.take j₁.1).length = j₁.1 := List.length_take_of_le (Nat.le_of_lt j₁.2)
      have ht0 := List.drop_eq_getElem_cons (l := W₁.take j₁.1) (i := 0) (by omega)
      have ht1 := List.drop_eq_getElem_cons (l := W₁.take j₁.1) (i := 1) (by omega)
      simp only [List.drop_zero, List.getElem_take] at ht0 ht1
      have hd0 := List.drop_eq_getElem_cons j₁.2
      have hd1 := List.drop_eq_getElem_cons hj₁_lt
      have hcn : (⟨j₁.1 + 1, hj₁_lt⟩ : Fin W₁.length) = cNext h1 j₁ := Fin.ext (by rw [cNext_val, if_pos hj₁_lt])
      have hf2' : W₁[j₁.1 + 1] = .free f₂ := (getElem_fin_congr hcn).trans hnext_f
      have hsp := (List.take_append_drop j₁.1 W₁).symm
      rw [ht0, ht1, hW₁_0, hW₁_1, hd0, hd1, show W₁[j₁.1] = .pair l d from hj₁_get, hf2'] at hsp
      simpa [X, Y'] using hsp
    have hlc_parts : labelCount l (.free f₁ :: X) = 0 ∧ labelCount l (.free f₂ :: Y') = 0 ∧
        labelCount c (.free f₁ :: X) = 0 ∧ labelCount c (.free f₂ :: Y') = 0 := by
      have h1' := hlc_l; have h2' := hcW₁
      rw [hW₁_eq] at h1' h2'; repeat rw [labelCount_append] at h1' h2'
      have hll : labelCount l [.pair l d] = 1 := by simp [labelCount, hasLabel]
      exact ⟨by omega, by omega, by omega, by omega⟩
    let x : SameCtx :=
      { U₁ := [], U₂ := .free f₁ :: X, V₁ := [], V₂ := .free f₂ :: Y', l := l, c := c, d := d,
        hl_U₁ := rfl, hl_U₂ := hlc_parts.1, hl_V₁ := rfl, hl_V₂ := hlc_parts.2.1,
        hc_U₁ := rfl, hc_U₂ := hlc_parts.2.2.1, hc_V₁ := rfl, hc_V₂ := hlc_parts.2.2.2, hcl := hcl }
    have hxW : x.W = W₁ := hW₁_eq.symm
    have heq2 : PolyEquiv W₁ x.W' := hxW ▸ polyEquiv_cutPaste_same [] (.free f₁ :: X) [] (.free f₂ :: Y') l c d
      rfl hlc_parts.1 rfl hlc_parts.2.1 rfl hlc_parts.2.2.1 rfl hlc_parts.2.2.2 hcl
    have hV2 : ValidWord x.W' := validWord_cutPaste_same (hxW.symm ▸ hV₁)
      rfl hlc_parts.1 rfl hlc_parts.2.1 rfl hlc_parts.2.2.1 rfl hlc_parts.2.2.2 hcl
    have hInt_x : IsInterior x.W x.hW (finCongr (congrArg List.length hxW.symm) u₁) :=
      isInterior_eq hxW.symm hInt1
    have hex_a : ∃ a₀ : Fin x.W'.length, VertEq x.W x.hW (finCongr (congrArg List.length hxW.symm) u₁) (x.psi a₀) := by
      let ux := finCongr (congrArg List.length hxW.symm) u₁
      have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
      have hU1 : x.U₁.length = 0 := rfl; have hV1 : x.V₁.length = 0 := rfl
      have hU2 : 1 ≤ x.U₂.length := by simp [x]
      have hux := lt_of_lt_of_eq ux.2 x.W_len
      by_cases h0 : ux.1 = 0
      · refine ⟨⟨x.U₂.length + 1, by omega⟩, ?_⟩
        have : x.psi ⟨x.U₂.length + 1, by omega⟩ = ux := by ext; dsimp [SameCtx.psi]; rw [if_neg (by omega), if_pos (by omega)]; omega
        rw [this]; exact Relation.EqvGen.refl _
      · by_cases h1' : ux.1 ≤ x.U₂.length + 1
        · refine ⟨⟨ux.1 - 1, by omega⟩, ?_⟩
          have : x.psi ⟨ux.1 - 1, by omega⟩ = ux := by ext; dsimp [SameCtx.psi]; rw [if_pos (by omega)]; omega
          rw [this]; exact Relation.EqvGen.refl _
        · by_cases h2' : ux.1 = x.jL.1 + 1
          · refine ⟨⟨0, x.hW'⟩, ?_⟩
            have h0' : x.psi ⟨0, x.hW'⟩ = cNext x.hW x.iL := by
              ext; dsimp [SameCtx.psi]; rw [cNext_val, if_pos (by omega)]; simp [hiL, hU1]
            have hux' : ux = cNext x.hW x.jL := by ext; rw [cNext_val, if_pos (by omega)]; omega
            change VertEq x.W x.hW ux _
            rw [h0', hux']; exact x.W_l_adj_2.symm
          · refine ⟨⟨x.jC.1 + 1 + (x.W.length - ux.1), by omega⟩, ?_⟩
            have : x.psi ⟨x.jC.1 + 1 + (x.W.length - ux.1), by omega⟩ = ux := by
              ext; dsimp [SameCtx.psi]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
            rw [this]; exact Relation.EqvGen.refl _
    obtain ⟨a₀', ha₀'⟩ := hex_a
    have hInt2' : IsInterior x.W' x.hW' a₀' := x.isInterior hInt_x ha₀'
    let tail := X ++ [.pair c false, .pair c false] ++ revWord Y'
    have hxW'_eq : x.W' = (.free f₁ :: tail) ++ [.free f₂] := by
      dsimp [SameCtx.W', x, tail]; simp [revWord, flipEdge]
    let W₃ := [.free f₂] ++ (.free f₁ :: tail)
    have h3pos : 0 < W₃.length := by simp [W₃]
    have hV3 : ValidWord W₃ := validWord_rotate (hxW'_eq ▸ hV2)
    have heq3 : PolyEquiv x.W' W₃ := hxW'_eq ▸ polyEquiv_rotate (.free f₁ :: tail) [.free f₂]
    have hInt3 : IsInterior W₃ h3pos (rotEquiv (.free f₁ :: tail) [.free f₂] (finCongr (by rw [hxW'_eq]) a₀')) :=
      isInterior_rotate (.free f₁ :: tail) [.free f₂] (by rw [← hxW'_eq]; exact x.hW') h3pos
        (isInterior_eq hxW'_eq hInt2')
    have htail_ge : 1 ≤ tail.length := by simp [tail]; omega
    have heq4 : PolyEquiv W₃ (.free f₂ :: tail) := polyEquiv_mergeFree f₂ f₁ tail htail_ge
    have hV4 : ValidWord (.free f₂ :: tail) := validWord_mergeFree hV3 htail_ge
    obtain ⟨u₄, hInt4⟩ := isInterior_mergeFree htail_ge h3pos (by simp) hInt3
    refine ⟨.free f₂ :: tail, hV4, ?_, polyEquiv_trans heq1 (polyEquiv_trans heq2 (polyEquiv_trans heq3 heq4)), by simp, u₄, hInt4⟩
    have hlen_x : x.W'.length = W.length := by rw [x.W'_len, ← x.W_len, hxW, hW₁_len]
    rw [hxW'_eq] at hlen_x; simp at hlen_x ⊢; omega
  · have hd2 : d₂ = !d := by cases d <;> cases d₂ <;> simp at hd ⊢
    rcases hd2 with rfl
    have hprev_f : W₁[cPrev h1 j₁] = .free f₂ := by
      have h1' := rotEquiv_cPrev U V (hr_len.symm ▸ hL) h1 (finCongr hr_len.symm j)
      have h2' := rotEquiv_get U V (cPrev (hr_len.symm ▸ hL) (finCongr hr_len.symm j))
      simp only [h1'] at h2'
      have hcp : cPrev (hr_len.symm ▸ hL) (finCongr hr_len.symm j) = finCongr hr_len.symm (cPrev hL j) := by
        ext; simp [cPrev_val, hr_len]
      simp only [hcp] at h2'
      exact h2'.trans ((getElem_eq_of_eq hUV.symm (cPrev hL j)).trans (hfree_other.2 (by cases d <;> decide)).1)
    have hprev_ne1 : (cPrev h1 j₁).1 ≠ 1 := by
      intro h1'
      have hpr := rotEquiv_cPrev U V (hr_len.symm ▸ hL) h1 (finCongr hr_len.symm j)
      have : cPrev (hr_len.symm ▸ hL) (finCongr hr_len.symm j) = finCongr hr_len.symm ⟨k + 1, by omega⟩ :=
        r.injective (hpr.trans ((Fin.ext h1').trans hrk1.symm))
      have hval := congrArg Fin.val this
      have : (cPrev hL j).1 = k + 1 := by simpa [cPrev_val, hr_len] using hval
      exact (hfree_other.2 (by cases d <;> decide)).2 this
    have hj₁_ge3 : 3 ≤ j₁.1 := by
      have hp : (cPrev h1 j₁).1 = j₁.1 - 1 := by rw [cPrev_val, if_pos (by omega)]
      omega
    let X' := (W₁.take (j₁.1 - 1)).drop 2
    let Y := W₁.drop (j₁.1 + 1)
    have hW₁_eq : W₁ = ([] ++ [.pair l d] ++ (.free f₁ :: X')) ++ ([.free f₂] ++ [.pair l (!d)] ++ Y) := by
      have htake_len : (W₁.take (j₁.1 - 1)).length = j₁.1 - 1 := List.length_take_of_le (by omega)
      have ht0 := List.drop_eq_getElem_cons (l := W₁.take (j₁.1 - 1)) (i := 0) (by omega)
      have ht1 := List.drop_eq_getElem_cons (l := W₁.take (j₁.1 - 1)) (i := 1) (by omega)
      simp only [List.drop_zero, List.getElem_take] at ht0 ht1
      have hd0 := List.drop_eq_getElem_cons (l := W₁) (i := j₁.1 - 1) (by omega)
      have hd1 := List.drop_eq_getElem_cons (l := W₁) (i := j₁.1) j₁.2
      have hjp : j₁.1 - 1 + 1 = j₁.1 := by omega
      rw [hjp] at hd0
      have hcp : (⟨j₁.1 - 1, by omega⟩ : Fin W₁.length) = cPrev h1 j₁ := Fin.ext (by rw [cPrev_val, if_pos (by omega)])
      have hf2' : W₁[j₁.1 - 1]'(by omega) = .free f₂ := (getElem_fin_congr hcp).trans hprev_f
      have hsp := (List.take_append_drop (j₁.1 - 1) W₁).symm
      rw [ht0, ht1, hW₁_0, hW₁_1, hd0, hd1, hf2', show W₁[j₁.1] = .pair l (!d) from hj₁_get] at hsp
      simpa [X', Y] using hsp
    have hlc_parts : labelCount l (.free f₁ :: X') = 0 ∧ labelCount l Y = 0 ∧
        labelCount c (.free f₁ :: X') = 0 ∧ labelCount c Y = 0 := by
      have h1' := hlc_l; have h2' := hcW₁
      rw [hW₁_eq] at h1' h2'; repeat rw [labelCount_append] at h1' h2'
      have hll1 : labelCount l [.pair l d] = 1 := by simp [labelCount, hasLabel]
      have hll2 : labelCount l [.pair l (!d)] = 1 := by simp [labelCount, hasLabel]
      have hlf : ∀ q, labelCount q [.free f₂] = 0 := fun q => by simp [labelCount, hasLabel]
      rw [hlf l] at h1'; rw [hlf c] at h2'
      exact ⟨by omega, by omega, by omega, by omega⟩
    let x : OppCtx :=
      { U₁ := [], U₂ := .free f₁ :: X', V₁ := [.free f₂], V₂ := Y, l := l, c := c, d := d,
        hl_U₁ := rfl, hl_U₂ := hlc_parts.1, hl_V₁ := rfl, hl_V₂ := hlc_parts.2.1,
        hc_U₁ := rfl, hc_U₂ := hlc_parts.2.2.1, hc_V₁ := rfl, hc_V₂ := hlc_parts.2.2.2, hcl := hcl }
    have hxW : x.W = W₁ := hW₁_eq.symm
    have heq2 : PolyEquiv W₁ x.W' := hxW ▸ polyEquiv_cutPaste_opp [] (.free f₁ :: X') [.free f₂] Y l c d
      rfl hlc_parts.1 rfl hlc_parts.2.1 rfl hlc_parts.2.2.1 rfl hlc_parts.2.2.2 hcl
    have hV2 : ValidWord x.W' := validWord_cutPaste_opp (hxW.symm ▸ hV₁)
      rfl hlc_parts.1 rfl hlc_parts.2.1 rfl hlc_parts.2.2.1 rfl hlc_parts.2.2.2 hcl
    have hInt_x : IsInterior x.W x.hW (finCongr (congrArg List.length hxW.symm) u₁) :=
      isInterior_eq hxW.symm hInt1
    have hex_a : ∃ a₀ : Fin x.W'.length, VertEq x.W x.hW (finCongr (congrArg List.length hxW.symm) u₁) (x.psi a₀) := by
      let ux := finCongr (congrArg List.length hxW.symm) u₁
      have hW := x.W_len; have hW' := x.W'_len; have hiL := x.iL_val; have hjL := x.jL_val; have hiC := x.iC_val; have hjC := x.jC_val
      have hU1 : x.U₁.length = 0 := rfl; have hV1 : x.V₁.length = 1 := rfl
      have hU2 : 1 ≤ x.U₂.length := by simp [x]
      have hux := lt_of_lt_of_eq ux.2 x.W_len
      by_cases h0 : ux.1 = 0
      · refine ⟨⟨x.U₂.length + 1, by omega⟩, ?_⟩
        have : x.psi ⟨x.U₂.length + 1, by omega⟩ = ux := by ext; dsimp [OppCtx.psi]; rw [if_neg (by omega), if_pos (by omega)]; omega
        rw [this]; exact Relation.EqvGen.refl _
      · by_cases h1' : ux.1 ≤ x.U₂.length + 1
        · refine ⟨⟨ux.1 - 1, by omega⟩, ?_⟩
          have : x.psi ⟨ux.1 - 1, by omega⟩ = ux := by ext; dsimp [OppCtx.psi]; rw [if_pos (by omega)]; omega
          rw [this]; exact Relation.EqvGen.refl _
        · by_cases h2' : ux.1 = x.jL.1
          · refine ⟨⟨0, x.hW'⟩, ?_⟩
            have h0' : x.psi ⟨0, x.hW'⟩ = cNext x.hW x.iL := by
              ext; dsimp [OppCtx.psi]; rw [cNext_val, if_pos (by omega)]; simp [hiL, hU1]
            have hux_eq : ux = x.jL := Fin.ext h2'
            change VertEq x.W x.hW ux _
            rw [h0', hux_eq]; exact x.W_l_adj_2.symm
          · by_cases h3' : ux.1 = x.jL.1 + 1
            · refine ⟨⟨x.U₂.length + 1, by omega⟩, ?_⟩
              have hp : x.psi ⟨x.U₂.length + 1, by omega⟩ = x.iL := by
                ext; dsimp [OppCtx.psi]; rw [if_neg (by omega), if_pos (by omega)]; omega
              have hux' : ux = cNext x.hW x.jL := by ext; rw [cNext_val, if_pos (by omega)]; omega
              change VertEq x.W x.hW ux _
              rw [hp, hux']; exact x.W_l_adj_1.symm
            · refine ⟨⟨x.U₂.length + 1 + (ux.1 - (x.jL.1 + 1)), by omega⟩, ?_⟩
              have : x.psi ⟨x.U₂.length + 1 + (ux.1 - (x.jL.1 + 1)), by omega⟩ = ux := by
                ext; dsimp [OppCtx.psi]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
              rw [this]; exact Relation.EqvGen.refl _
    obtain ⟨a₀', ha₀'⟩ := hex_a
    have hInt2' : IsInterior x.W' x.hW' a₀' := x.isInterior hInt_x ha₀'
    let tail := X' ++ [.pair c false] ++ Y ++ [.pair c true]
    have hxW'_eq : x.W' = (.free f₁ :: tail) ++ [.free f₂] := by
      dsimp [OppCtx.W', x, tail]; simp
    let W₃ := [.free f₂] ++ (.free f₁ :: tail)
    have h3pos : 0 < W₃.length := by simp [W₃]
    have hV3 : ValidWord W₃ := validWord_rotate (hxW'_eq ▸ hV2)
    have heq3 : PolyEquiv x.W' W₃ := hxW'_eq ▸ polyEquiv_rotate (.free f₁ :: tail) [.free f₂]
    have hInt3 : IsInterior W₃ h3pos (rotEquiv (.free f₁ :: tail) [.free f₂] (finCongr (by rw [hxW'_eq]) a₀')) :=
      isInterior_rotate (.free f₁ :: tail) [.free f₂] (by rw [← hxW'_eq]; exact x.hW') h3pos
        (isInterior_eq hxW'_eq hInt2')
    have htail_ge : 1 ≤ tail.length := by simp [tail]; omega
    have heq4 : PolyEquiv W₃ (.free f₂ :: tail) := polyEquiv_mergeFree f₂ f₁ tail htail_ge
    have hV4 : ValidWord (.free f₂ :: tail) := validWord_mergeFree hV3 htail_ge
    obtain ⟨u₄, hInt4⟩ := isInterior_mergeFree htail_ge h3pos (by simp) hInt3
    refine ⟨.free f₂ :: tail, hV4, ?_, polyEquiv_trans heq1 (polyEquiv_trans heq2 (polyEquiv_trans heq3 heq4)), by simp, u₄, hInt4⟩
    have hlen_x : x.W'.length = W.length := by rw [x.W'_len, ← x.W_len, hxW, hW₁_len]
    rw [hxW'_eq] at hlen_x; simp at hlen_x ⊢; omega

private lemma scan_or_progress [PolyMoveEnv] {W : List PolyEdge} (hV : ValidWord W) (h3 : 3 ≤ W.length)
    (hL : 0 < W.length) (hInt : IsInterior W hL ⟨0, hL⟩) :
    (∃ ts : List Token, W = expandTokens ts ∧
      ∀ (t1 t2 : List Token), ts = t1 ++ t2 →
        VertEq W hL ⟨0, hL⟩ ⟨(expandTokens t1).length % W.length, Nat.mod_lt _ hL⟩) ∨
    PolyEquiv W (canonWord true 0 1) ∨
    (∃ W' : List PolyEdge, ValidWord W' ∧ W'.length < W.length ∧ PolyEquiv W W' ∧
      ∃ (hL' : 0 < W'.length) (u' : Fin W'.length), IsInterior W' hL' u') ∨
    (∃ W' : List PolyEdge, ValidWord W' ∧ W'.length = W.length ∧ PolyEquiv W W' ∧
      ∃ (hL' : 0 < W'.length) (u' : Fin W'.length),
        IsInterior W' hL' u' ∧ vertCard W hL ⟨0, hL⟩ < vertCard W' hL' u') := by
  -- Helper: grow via cutPaste at any corner `a ∈ V₀`, `cNext a ∉ V₀` with `W[a]` and `W[cNext a]` paired
  have hgrow_at : ∀ (a : Fin W.length) (l₀ l₁ : ℕ) (d₀ d₁ : Bool),
      VertEq W hL ⟨0, hL⟩ a → ¬VertEq W hL ⟨0, hL⟩ (cNext hL a) →
      W[a] = .pair l₀ d₀ → W[cNext hL a] = .pair l₁ d₁ →
      PolyEquiv W (canonWord true 0 1) ∨
      (∃ W' : List PolyEdge, ValidWord W' ∧ W'.length < W.length ∧ PolyEquiv W W' ∧
        ∃ (hL' : 0 < W'.length) (u' : Fin W'.length), IsInterior W' hL' u') ∨
      (∃ W' : List PolyEdge, ValidWord W' ∧ W'.length = W.length ∧ PolyEquiv W W' ∧
        ∃ (hL' : 0 < W'.length) (u' : Fin W'.length),
          IsInterior W' hL' u' ∧ vertCard W hL ⟨0, hL⟩ < vertCard W' hL' u') := by
    intro a l₀ l₁ d₀ d₁ ha hna hWa hWna
    let U := W.take a.1; let V := W.drop a.1
    have hUV : U ++ V = W := List.take_append_drop a.1 W
    have hUlen : U.length = a.1 := List.length_take_of_le (Nat.le_of_lt a.2)
    let W₁ := V ++ U
    have hW₁_len : W₁.length = W.length := by rw [← hUV]; simp [W₁, Nat.add_comm]
    have h1 : 0 < W₁.length := by omega
    have h1lt : 1 < W₁.length := by omega
    have hV₁ : ValidWord W₁ := validWord_rotate (hUV.symm ▸ hV)
    have heq1 : PolyEquiv W W₁ := hUV ▸ polyEquiv_rotate U V
    let r := rotEquiv U V
    have hr_len : (U ++ V).length = W.length := by rw [hUV]
    have hra : r (finCongr hr_len.symm a) = ⟨0, h1⟩ := by
      ext; dsimp [r, rotEquiv]; change (if a.1 < U.length then _ else _) = _; rw [hUlen, if_neg (by omega)]; omega
    have hrna : r (finCongr hr_len.symm (cNext hL a)) = ⟨1, h1lt⟩ := by
      have := rotEquiv_cNext U V (hr_len.symm ▸ hL) h1 (finCongr hr_len.symm a)
      have hcn : finCongr hr_len.symm (cNext hL a) = cNext (hr_len.symm ▸ hL) (finCongr hr_len.symm a) := by
        ext; simp [cNext_val, hr_len]
      rw [hcn, this, hra]; ext; rw [cNext_val, if_pos h1lt]
    have hInt1_a : IsInterior W hL a := fun v hv => hInt v (ha.trans hv)
    have hInt1 : IsInterior W₁ h1 ⟨0, h1⟩ :=
      hra ▸ isInterior_rotate U V (hr_len.symm ▸ hL) h1 (isInterior_eq hUV.symm hInt1_a)
    have hcard1 : vertCard W₁ h1 ⟨0, h1⟩ = vertCard W hL ⟨0, hL⟩ := by
      have hvc_a : vertCard W hL a = vertCard W hL ⟨0, hL⟩ := by
        classical
        dsimp [vertCard]; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact ⟨fun h => ha.trans h, fun h => ha.symm.trans h⟩
      rw [← hvc_a, ← hra, vertCard_rotate U V (hr_len.symm ▸ hL) h1 (finCongr hr_len.symm a), vertCard_eq hUV.symm a]
    have hne01 : ¬VertEq W₁ h1 ⟨0, h1⟩ ⟨1, h1lt⟩ := by
      intro h01
      rw [← hra, ← hrna] at h01
      have h01' := (vertEq_rotate_iff U V (hr_len.symm ▸ hL) h1 _ _).mpr h01
      exact hna (ha.trans (by simpa using vertEq_eq hUV h01'))
    have hW₁_0 : W₁[0] = .pair l₀ d₀ :=
      (getElem_fin_congr hra.symm).trans ((rotEquiv_get U V (finCongr hr_len.symm a)).trans
        ((getElem_eq_of_eq hUV.symm a).trans hWa))
    have hW₁_1 : W₁[1] = .pair l₁ d₁ :=
      (getElem_fin_congr hrna.symm).trans ((rotEquiv_get U V (finCongr hr_len.symm (cNext hL a))).trans
        ((getElem_eq_of_eq hUV.symm (cNext hL a)).trans hWna))
    by_cases hl : l₁ = l₀
    · rcases hl with rfl
      have hd_opp : d₁ = !d₀ := by
        by_contra hsame
        have hdd : d₁ = d₀ := by cases d₀ <;> cases d₁ <;> simp at hsame ⊢
        rcases hdd with rfl
        have hne_01 : (⟨0, h1⟩ : Fin W₁.length) ≠ ⟨1, h1lt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        cases d₁
        · exact hne01 (by simpa [edgeDst] using vertEq_pair_dst (hL := h1) hne_01 hW₁_0 hW₁_1)
        · exact hne01 (by simpa [edgeSrc] using vertEq_pair_src (hL := h1) hne_01 hW₁_0 hW₁_1)
      rcases hd_opp with rfl
      let R := W₁.drop 2
      have hW₁_eq : W₁ = [.pair l₁ d₀, .pair l₁ (!d₀)] ++ R := by
        have h0 := List.drop_eq_getElem_cons h1
        have h1' := List.drop_eq_getElem_cons h1lt
        simp only [List.drop_zero] at h0
        rw [h0, h1', hW₁_0, hW₁_1]; rfl
      have hlcR : labelCount l₁ R = 0 := by
        have h2 : labelCount l₁ W₁ = 2 := by
          have hp : 1 ≤ labelCount l₁ W₁ := List.countP_pos_iff.mpr ⟨W₁[0], List.getElem_mem h1, by rw [hW₁_0]; simp [hasLabel]⟩
          rcases hV₁.2 l₁ with h0 | h2; omega; exact h2
        rw [hW₁_eq, labelCount_append] at h2
        have hp : labelCount l₁ [.pair l₁ d₀, .pair l₁ (!d₀)] = 2 := by simp [labelCount, hasLabel]
        omega
      let W₂ := R ++ [.pair l₁ d₀, .pair l₁ (!d₀)]
      have heq2 : PolyEquiv W₁ W₂ := hW₁_eq ▸ polyEquiv_rotate [.pair l₁ d₀, .pair l₁ (!d₀)] R
      have hV2 : ValidWord W₂ := validWord_rotate (hW₁_eq ▸ hV₁)
      have hRlen : W₁.length = 2 + R.length := by rw [hW₁_eq]; simp; omega
      have hRpos : 1 ≤ R.length := by omega
      have heq3 : PolyEquiv W₂ R := polyEquiv_cancel R l₁ d₀ hRpos hlcR
      by_cases hR1 : R.length = 1
      · left
        have hfreeR : ∀ e ∈ R, ∃ id, e = .free id := by
          intro e he
          cases e with
          | free id => exact ⟨id, rfl⟩
          | pair l' d' =>
            exfalso
            have hl' : l' ≠ l₁ := fun h => by
              subst h; have hp : 1 ≤ labelCount l' R := List.countP_pos_iff.mpr ⟨.pair l' d', he, by simp [hasLabel]⟩; omega
            have h1' : labelCount l' W₂ = 1 := by
              have hR_eq : R = [.pair l' d'] := by
                match R, hR1, he with
                | [x], _, hx => simp at hx; subst hx; rfl
              rw [show W₂ = [.pair l' d'] ++ [.pair l₁ d₀, .pair l₁ (!d₀)] by rw [← hR_eq], labelCount_append]
              simp [labelCount, hasLabel, hl'.symm]
            rcases hV2.2 l' with h0 | h2 <;> omega
        have hcanon : canonWord true 0 1 = [.pair 0 true, .free 0, .pair 0 false] := rfl
        rw [hcanon]
        exact polyEquiv_trans heq1 (polyEquiv_trans heq2 (polyEquiv_trans heq3 (polyEquiv_freeOnly_oneCuff R hfreeR)))
      · right; left
        have hR2 : 2 ≤ R.length := by omega
        have hVR : ValidWord R := validWord_cancel hV2 hR2 hlcR
        have hW2pos : 0 < W₂.length := by simp [W₂]
        have hInt2 : IsInterior W₂ hW2pos (rotEquiv [.pair l₁ d₀, .pair l₁ (!d₀)] R (finCongr (by rw [hW₁_eq]) ⟨0, h1⟩)) :=
          isInterior_rotate [.pair l₁ d₀, .pair l₁ (!d₀)] R (by rw [← hW₁_eq]; exact h1) hW2pos
            (isInterior_eq hW₁_eq hInt1)
        have hne_u : (rotEquiv [.pair l₁ d₀, .pair l₁ (!d₀)] R (finCongr (by rw [hW₁_eq]) ⟨0, h1⟩)).1 ≠ R.length + 1 := by
          simp [rotEquiv]
        obtain ⟨uR, hIntR⟩ := isInterior_cancel hR2 hW2pos (by omega) hInt2 hne_u
        exact ⟨R, hVR, by omega, polyEquiv_trans heq1 (polyEquiv_trans heq2 heq3), by omega, uR, hIntR⟩
    · right; right
      obtain ⟨W', hV', hlen', heq', hL', u', hInt', hcard'⟩ :=
        cutPaste_grow_interior hV₁ h1 hInt1 (by omega) hne01 hW₁_0 hW₁_1 hl
      exact ⟨W', hV', hlen'.trans hW₁_len, polyEquiv_trans heq1 heq', hL', u', hInt', hcard1 ▸ hcard'⟩
  -- Left-to-right scan from k = 0 to W.length
  suffices hscan : ∀ (rem k : ℕ) (hk : k ≤ W.length), W.length - k = rem →
      (∀ (hk' : k < W.length), VertEq W hL ⟨0, hL⟩ ⟨k, hk'⟩) →
      (∃ ts : List Token, W.drop k = expandTokens ts ∧
        ∀ (t1 t2 : List Token), ts = t1 ++ t2 →
          VertEq W hL ⟨0, hL⟩ ⟨(k + (expandTokens t1).length) % W.length, Nat.mod_lt _ hL⟩) ∨
      PolyEquiv W (canonWord true 0 1) ∨
      (∃ W' : List PolyEdge, ValidWord W' ∧ W'.length < W.length ∧ PolyEquiv W W' ∧
        ∃ (hL' : 0 < W'.length) (u' : Fin W'.length), IsInterior W' hL' u') ∨
      (∃ W' : List PolyEdge, ValidWord W' ∧ W'.length = W.length ∧ PolyEquiv W W' ∧
        ∃ (hL' : 0 < W'.length) (u' : Fin W'.length),
          IsInterior W' hL' u' ∧ vertCard W hL ⟨0, hL⟩ < vertCard W' hL' u') by
    rcases hscan W.length 0 (Nat.zero_le _) (Nat.sub_zero _) (fun _ => Relation.EqvGen.refl _) with
      ⟨ts, hts, hbd⟩ | h | h | h
    · left; refine ⟨ts, by simpa using hts, fun t1 t2 hEq => ?_⟩
      simpa using hbd t1 t2 hEq
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro k hk hrem hkV
    by_cases hke : k = W.length
    · left; refine ⟨[], by simp [hke, expandTokens], fun t1 t2 hEq => ?_⟩
      have ht1 : t1 = [] := by cases t1 <;> simp at hEq ⊢
      subst ht1; simp [expandTokens, hke]; exact Relation.EqvGen.refl _
    · have hklt : k < W.length := by omega
      have hk_in : VertEq W hL ⟨0, hL⟩ ⟨k, hklt⟩ := hkV hklt
      have hkf : isFree W[k] = false := (hInt ⟨k, hklt⟩ hk_in).1
      cases hWk : W[k] with
      | free _ => rw [hWk] at hkf; simp [isFree] at hkf
      | pair l d =>
        let k1 : Fin W.length := cNext hL ⟨k, hklt⟩
        by_cases hk1V : VertEq W hL ⟨0, hL⟩ k1
        · have hk1_in : ∀ (h' : k + 1 < W.length), VertEq W hL ⟨0, hL⟩ ⟨k + 1, h'⟩ := fun h' => by
            have : k1 = ⟨k + 1, h'⟩ := by ext; dsimp [k1]; rw [cNext_val, if_pos h']
            rwa [← this]
          rcases ih (W.length - (k + 1)) (by omega) (k + 1) (by omega) rfl hk1_in with
            ⟨ts, hts, hbd⟩ | h | h | h
          · left
            refine ⟨Token.edge l d :: ts, ?_, fun t1 t2 hEq => ?_⟩
            · rw [List.drop_eq_getElem_cons hklt, hWk, hts]; rfl
            · cases t1 with
              | nil => simp [expandTokens, Nat.mod_eq_of_lt hklt]; exact hk_in
              | cons t t1' =>
                injection hEq with ht ht'
                subst ht
                have hlen1 : (expandTokens (Token.edge l d :: t1')).length = 1 + (expandTokens t1').length := by
                  simp [expandTokens, expandToken]; omega
                rw [hlen1, show k + (1 + (expandTokens t1').length) = (k + 1) + (expandTokens t1').length by omega]
                exact hbd t1' t2 ht'
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · have hk1lt : k + 1 < W.length := by
            by_contra hge; have : k1 = ⟨0, hL⟩ := by ext; dsimp [k1]; rw [cNext_val, if_neg hge]
            exact hk1V (this ▸ Relation.EqvGen.refl _)
          have hk1_eq : k1 = ⟨k + 1, hk1lt⟩ := by ext; dsimp [k1]; rw [cNext_val, if_pos hk1lt]
          cases hWk1 : W[k + 1] with
          | pair l₁ d₁ =>
            right; exact hgrow_at ⟨k, hklt⟩ l l₁ d d₁ hk_in hk1V hWk ((getElem_fin_congr hk1_eq).trans hWk1)
          | free f₁ =>
            have hk2lt : k + 2 < W.length := by
              by_contra hge
              have hlast : k + 1 = W.length - 1 := by omega
              have hp0 : (cPrev hL ⟨0, hL⟩).1 = k + 1 := by simp [cPrev_val]; omega
              have hf0 := (hInt ⟨0, hL⟩ (Relation.EqvGen.refl _)).2
              have : W[cPrev hL ⟨0, hL⟩] = .free f₁ := by change W[(cPrev hL ⟨0, hL⟩).1] = _; simp [hp0, hWk1]
              rw [this] at hf0; simp [isFree] at hf0
            obtain ⟨j, d₂, hjk_fin, hWj⟩ := vertEq_of_mate hV hL ⟨k, hklt⟩ hWk
            have hjk : j.1 ≠ k := fun h => hjk_fin (Fin.ext h)
            by_cases hcuff : j.1 = k + 2 ∧ d₂ = !d
            · rcases hcuff with ⟨hj2, hd2⟩
              rcases hd2 with rfl
              have hWj2 : W[k + 2] = .pair l (!d) :=
                (getElem_fin_congr (Fin.ext hj2.symm : (⟨k + 2, hk2lt⟩ : Fin W.length) = j)).trans hWj
              have hk3_in : ∀ (h' : k + 3 < W.length), VertEq W hL ⟨0, hL⟩ ⟨k + 3, h'⟩ := fun h' => by
                have hcn : cNext hL j = ⟨k + 3, h'⟩ := by ext; rw [cNext_val, hj2, if_pos h']
                have hadj : VertEq W hL ⟨k, hklt⟩ (cNext hL j) := by
                  cases d
                  · simpa [edgeDst] using vertEq_pair_dst (hL := hL) hjk_fin.symm hWk hWj
                  · simpa [edgeSrc] using vertEq_pair_src (hL := hL) hjk_fin.symm hWk hWj
                exact hk_in.trans (hcn ▸ hadj)
              rcases ih (W.length - (k + 3)) (by omega) (k + 3) (by omega) rfl hk3_in with
                ⟨ts, hts, hbd⟩ | h | h | h
              · left
                refine ⟨Token.cuff l f₁ d :: ts, ?_, fun t1 t2 hEq => ?_⟩
                · rw [List.drop_eq_getElem_cons hklt, List.drop_eq_getElem_cons hk1lt, List.drop_eq_getElem_cons hk2lt,
                      hWk, hWk1, hWj2, hts]; rfl
                · cases t1 with
                  | nil => simp [expandTokens, Nat.mod_eq_of_lt hklt]; exact hk_in
                  | cons t t1' =>
                    injection hEq with ht ht'; subst ht
                    have hlen1 : (expandTokens (Token.cuff l f₁ d :: t1')).length = 3 + (expandTokens t1').length := by
                      simp [expandTokens, expandToken]; omega
                    rw [hlen1, show k + (3 + (expandTokens t1').length) = (k + 3) + (expandTokens t1').length by omega]
                    exact hbd t1' t2 ht'
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr h))
            · by_cases hdd : d = d₂
              · rcases hdd with rfl
                have hj_in : VertEq W hL ⟨0, hL⟩ j := by
                  have hadj : VertEq W hL ⟨k, hklt⟩ j := by
                    cases d
                    · simpa [edgeDst] using vertEq_pair_dst (hL := hL) hjk_fin.symm hWk hWj
                    · simpa [edgeSrc] using vertEq_pair_src (hL := hL) hjk_fin.symm hWk hWj
                  exact hk_in.trans hadj
                have hjn_out : ¬VertEq W hL ⟨0, hL⟩ (cNext hL j) := by
                  have hadj : VertEq W hL k1 (cNext hL j) := by
                    cases d
                    · simpa [edgeSrc, k1] using vertEq_pair_src (hL := hL) hjk_fin.symm hWk hWj
                    · simpa [edgeDst, k1] using vertEq_pair_dst (hL := hL) hjk_fin.symm hWk hWj
                  intro h; exact hk1V (h.trans hadj.symm)
                cases hWjn : W[cNext hL j] with
                | pair l₁ d₁ => right; exact hgrow_at j l l₁ d d₁ hj_in hjn_out hWj hWjn
                | free f₂ =>
                  right; right; left
                  exact mergeFree_progress hV hL hInt h3 k hk2lt hWk hWk1 j hjk hWj
                    ⟨fun _ => hWjn, fun h => (h rfl).elim⟩
              · have hd2 : d₂ = !d := by cases d <;> cases d₂ <;> simp at hdd ⊢
                rcases hd2 with rfl
                have hjn_in : VertEq W hL ⟨0, hL⟩ (cNext hL j) := by
                  have hadj : VertEq W hL ⟨k, hklt⟩ (cNext hL j) := by
                    cases d
                    · simpa [edgeDst] using vertEq_pair_dst (hL := hL) hjk_fin.symm hWk hWj
                    · simpa [edgeSrc] using vertEq_pair_src (hL := hL) hjk_fin.symm hWk hWj
                  exact hk_in.trans hadj
                have hj_out : ¬VertEq W hL ⟨0, hL⟩ j := by
                  have hadj : VertEq W hL k1 j := by
                    cases d
                    · simpa [edgeSrc, k1] using vertEq_pair_src (hL := hL) hjk_fin.symm hWk hWj
                    · simpa [edgeDst, k1] using vertEq_pair_dst (hL := hL) hjk_fin.symm hWk hWj
                  intro h; exact hk1V (h.trans hadj.symm)
                have hprev_ne : (cPrev hL j).1 ≠ k + 1 := by
                  intro hp
                  have hjeq : j.1 = k + 2 := by
                    have h1' := cNext_cPrev hL j
                    have h2' := congrArg Fin.val h1'
                    rw [cNext_val, hp, if_pos hk2lt] at h2'; exact h2'.symm
                  exact hcuff ⟨hjeq, rfl⟩
                cases hWjp : W[cPrev hL j] with
                | free f₂ =>
                  right; right; left
                  exact mergeFree_progress hV hL hInt h3 k hk2lt hWk hWk1 j hjk hWj
                    ⟨fun h => (hdd h).elim, fun _ => ⟨hWjp, hprev_ne⟩⟩
                | pair l₁ d₁ =>
                  -- Reverse W so `W[j]` runs from `V₀` to `∉ V₀` followed by `flipEdge W[cPrev j]` (paired!)
                  right
                  let Wr := revWord W
                  have hLr : 0 < Wr.length := by rw [revWord_length]; exact hL
                  have hVr : ValidWord Wr := validWord_rev hV
                  have hIntr : IsInterior Wr hLr (revCornerEquiv W hL ⟨0, hL⟩) := isInterior_rev W hL hLr hInt
                  let ar : Fin Wr.length := revSlotEquiv W j
                  have har_eq : ar = revCornerEquiv W hL (cNext hL j) := (revCorner_slot_dst W hL j).symm
                  have hnar_eq : cNext hLr ar = revCornerEquiv W hL j := (revCorner_slot_src W hL hLr j).symm
                  have hnar_slot : cNext hLr ar = revSlotEquiv W (cPrev hL j) := by
                    rw [hnar_eq, ← revCorner_slot_dst W hL (cPrev hL j), cNext_cPrev]
                  have har_in : VertEq Wr hLr (revCornerEquiv W hL ⟨0, hL⟩) ar :=
                    har_eq ▸ (vertEq_rev_iff W hL hLr _ _).mp hjn_in
                  have hnar_out : ¬VertEq Wr hLr (revCornerEquiv W hL ⟨0, hL⟩) (cNext hLr ar) := fun h =>
                    hj_out ((vertEq_rev_iff W hL hLr _ _).mpr (hnar_eq ▸ h))
                  have hWr_a : Wr[ar] = .pair l d := by
                    have := revSlotEquiv_get W j; rw [hWj] at this; exact this.trans (by simp [flipEdge])
                  have hWr_na : Wr[cNext hLr ar] = .pair l₁ (!d₁) := by
                    have := revSlotEquiv_get W (cPrev hL j); rw [hWjp] at this
                    simpa [hnar_slot, flipEdge] using this
                  -- Rotate ar to 0 on Wr
                  let U := Wr.take ar.1; let V := Wr.drop ar.1
                  have hUV : U ++ V = Wr := List.take_append_drop ar.1 Wr
                  have hUlen : U.length = ar.1 := List.length_take_of_le (Nat.le_of_lt ar.2)
                  let W₁ := V ++ U
                  have hW₁_len : W₁.length = W.length := by
                    have h0 : W₁.length = Wr.length := by rw [← hUV]; simp [W₁, Nat.add_comm]
                    exact h0.trans (revWord_length W)
                  have h1 : 0 < W₁.length := by omega
                  have h1lt : 1 < W₁.length := by omega
                  have hV₁ : ValidWord W₁ := validWord_rotate (hUV.symm ▸ hVr)
                  have heq1 : PolyEquiv W W₁ :=
                    polyEquiv_trans (polyEquiv_rev W) (show PolyEquiv Wr W₁ from hUV ▸ polyEquiv_rotate U V)
                  let r := rotEquiv U V
                  have hr_len : (U ++ V).length = Wr.length := by rw [hUV]
                  have hra : r (finCongr hr_len.symm ar) = ⟨0, h1⟩ := by
                    ext; dsimp [r, rotEquiv]; change (if ar.1 < U.length then _ else _) = _; rw [hUlen, if_neg (by omega)]; omega
                  have hrna : r (finCongr hr_len.symm (cNext hLr ar)) = ⟨1, h1lt⟩ := by
                    have := rotEquiv_cNext U V (hr_len.symm ▸ hLr) h1 (finCongr hr_len.symm ar)
                    have hcn : finCongr hr_len.symm (cNext hLr ar) = cNext (hr_len.symm ▸ hLr) (finCongr hr_len.symm ar) := by
                      ext; simp [cNext_val, hr_len]
                    rw [hcn, this, hra]; ext; rw [cNext_val, if_pos h1lt]
                  have hIntr_a : IsInterior Wr hLr ar := fun v hv => hIntr v (har_in.trans hv)
                  have hInt1 : IsInterior W₁ h1 ⟨0, h1⟩ :=
                    hra ▸ isInterior_rotate U V (hr_len.symm ▸ hLr) h1 (isInterior_eq hUV.symm hIntr_a)
                  have hcard1 : vertCard W₁ h1 ⟨0, h1⟩ = vertCard W hL ⟨0, hL⟩ := by
                    have hvc_a : vertCard Wr hLr ar = vertCard Wr hLr (revCornerEquiv W hL ⟨0, hL⟩) := by
                      classical
                      dsimp [vertCard]; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
                      exact ⟨fun h => har_in.trans h, fun h => har_in.symm.trans h⟩
                    rw [← vertCard_rev W hL hLr ⟨0, hL⟩, ← hvc_a, ← hra,
                        vertCard_rotate U V (hr_len.symm ▸ hLr) h1 (finCongr hr_len.symm ar), vertCard_eq hUV.symm ar]
                  have hne01 : ¬VertEq W₁ h1 ⟨0, h1⟩ ⟨1, h1lt⟩ := by
                    intro h01; rw [← hra, ← hrna] at h01
                    have h01' := (vertEq_rotate_iff U V (hr_len.symm ▸ hLr) h1 _ _).mpr h01
                    exact hnar_out (har_in.trans (by simpa using vertEq_eq hUV h01'))
                  have hW₁_0 : W₁[0] = .pair l d :=
                    (getElem_fin_congr hra.symm).trans ((rotEquiv_get U V (finCongr hr_len.symm ar)).trans
                      ((getElem_eq_of_eq hUV.symm ar).trans hWr_a))
                  have hW₁_1 : W₁[1] = .pair l₁ (!d₁) :=
                    (getElem_fin_congr hrna.symm).trans ((rotEquiv_get U V (finCongr hr_len.symm (cNext hLr ar))).trans
                      ((getElem_eq_of_eq hUV.symm (cNext hLr ar)).trans hWr_na))
                  have hl_ne : l₁ ≠ l := by
                    intro heq; subst heq
                    have hpos : 1 ≤ labelCount l₁ W := List.countP_pos_iff.mpr ⟨W[k], List.getElem_mem hklt, by rw [hWk]; simp [hasLabel]⟩
                    have h2 : labelCount l₁ W = 2 := by rcases hV.2 l₁ with h0 | h2; omega; exact h2
                    have hcp_ne_j : (cPrev hL j).1 ≠ j.1 := by rw [cPrev_val]; split_ifs <;> omega
                    have hcp_ne_k : (cPrev hL j).1 ≠ k := fun h => by
                      have hjk1 : j = k1 := by
                        have := cNext_cPrev hL j; rw [← this]; ext; rw [cNext_val, h, cNext_val]
                      have h1' : W[j] = W[(⟨k + 1, hk1lt⟩ : Fin W.length)] := getElem_fin_congr (hjk1.trans hk1_eq)
                      rw [hWj, show W[(⟨k + 1, hk1lt⟩ : Fin W.length)] = .free f₁ from hWk1] at h1'; cases h1'
                    let S3 : Finset (Fin W.length) := {⟨k, hklt⟩, j, cPrev hL j}
                    have hS3_card : S3.card = 3 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_pair]
                      · exact fun h => hcp_ne_j (congrArg Fin.val h).symm
                      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                        exact ⟨fun h => hjk (congrArg Fin.val h).symm, fun h => hcp_ne_k (congrArg Fin.val h).symm⟩
                    have hle3 : S3.card ≤ (Finset.univ.filter fun q : Fin W.length => hasLabel l₁ W[q]).card := by
                      refine Finset.card_le_card fun q hq => ?_
                      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hq
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      rcases hq with rfl | rfl | rfl
                      · change hasLabel l₁ W[k] = true; rw [hWk]; simp [hasLabel]
                      · rw [hWj]; simp [hasLabel]
                      · rw [hWjp]; simp [hasLabel]
                    have hcount_eq := card_filter_hasLabel l₁ W
                    omega
                  right; right
                  obtain ⟨W', hV', hlen', heq', hL', u', hInt', hcard'⟩ :=
                    cutPaste_grow_interior hV₁ h1 hInt1 (by omega) hne01 hW₁_0 hW₁_1 hl_ne
                  exact ⟨W', hV', hlen'.trans hW₁_len, polyEquiv_trans heq1 heq', hL', u', hInt', hcard1 ▸ hcard'⟩

private lemma reduce_with_interior [PolyMoveEnv] {W : List PolyEdge} (hV : ValidWord W)
    (hL : 0 < W.length) {u₀ : Fin W.length} (hInt : IsInterior W hL u₀) :
    PolyEquiv W [.pair 0 true, .pair 0 false] ∨
    PolyEquiv W (canonWord false 1 0) ∨
    PolyEquiv W (canonWord true 0 1) ∨
    ∃ ts : List Token, PolyEquiv W (expandTokens ts) ∧ ValidWord (expandTokens ts) ∧
      ∃ hT : 0 < (expandTokens ts).length,
        ∀ (t1 t2 : List Token), ts = t1 ++ t2 →
          VertEq (expandTokens ts) hT ⟨0, hT⟩ ⟨(expandTokens t1).length % (expandTokens ts).length, Nat.mod_lt _ hT⟩ := by
  suffices h : ∀ (L : ℕ) (gap : ℕ) (W : List PolyEdge) (hV : ValidWord W) (hL : 0 < W.length)
      (u₀ : Fin W.length), IsInterior W hL u₀ → W.length = L → W.length - vertCard W hL u₀ = gap →
      PolyEquiv W [.pair 0 true, .pair 0 false] ∨
      PolyEquiv W (canonWord false 1 0) ∨
      PolyEquiv W (canonWord true 0 1) ∨
      ∃ ts : List Token, PolyEquiv W (expandTokens ts) ∧ ValidWord (expandTokens ts) ∧
        ∃ hT : 0 < (expandTokens ts).length,
          ∀ (t1 t2 : List Token), ts = t1 ++ t2 →
            VertEq (expandTokens ts) hT ⟨0, hT⟩ ⟨(expandTokens t1).length % (expandTokens ts).length, Nat.mod_lt _ hT⟩ from
    h W.length (W.length - vertCard W hL u₀) W hV hL u₀ hInt rfl rfl
  intro L
  induction L using Nat.strong_induction_on with
  | h L ihL =>
    intro gap
    induction gap using Nat.strong_induction_on with
    | h gap ihG =>
      intro W hV hL u₀ hInt hLen hGap
      by_cases hlen2 : W.length = 2
      · match W, hlen2, hV with
        | [e₀, e₁], _, hV2 =>
          cases e₀ with
          | free a =>
            cases e₁ with
            | free b =>
              right; right; left
              exact polyEquiv_freeOnly_oneCuff [.free a, .free b] (by intro e he; simp at he; rcases he with rfl | rfl <;> exact ⟨_, rfl⟩)
            | pair l d =>
              exfalso; have : labelCount l [.free a, .pair l d] = 1 := by simp [labelCount, hasLabel]
              rcases hV2.2 l with h0 | h2 <;> omega
          | pair l d =>
            cases e₁ with
            | free b =>
              exfalso; have : labelCount l [.pair l d, .free b] = 1 := by simp [labelCount, hasLabel]
              rcases hV2.2 l with h0 | h2 <;> omega
            | pair l' d' =>
              have hl : l' = l := by
                by_contra hne
                have : labelCount l [.pair l d, .pair l' d'] = 1 := by simp [labelCount, hasLabel, hne]
                rcases hV2.2 l with h0 | h2 <;> omega
              rcases hl.symm with rfl
              have hrel0 : ∀ d₁ d₂ : Bool, PolyEquiv [.pair l d₁, .pair l d₂] [.pair 0 d₁, .pair 0 d₂] := fun d₁ d₂ => by
                have h := polyEquiv_relabel [.pair l d₁, .pair l d₂] (fun _ => 0) (fun a b ha hb _ => by
                  have h1' : a = l := by by_contra hne; have : l ≠ a := Ne.symm hne; simp [labelCount, hasLabel, this] at ha
                  have h2' : b = l := by by_contra hne; have : l ≠ b := Ne.symm hne; simp [labelCount, hasLabel, this] at hb
                  exact h1'.trans h2'.symm)
                simpa using h
              by_cases hdd : d' = d
              · rcases hdd with rfl; right; left
                have hc : canonWord false 1 0 = [.pair 0 true, .pair 0 true] := rfl
                rw [hc]; cases d'
                · refine polyEquiv_trans (hrel0 false false) ?_
                  simpa [flipLabel, flipLabelEdge] using polyEquiv_flip 0 [.pair 0 false, .pair 0 false]
                · exact hrel0 true true
              · have hd' : d' = !d := by cases d <;> cases d' <;> simp at hdd ⊢
                rcases hd' with rfl; left; cases d
                · refine polyEquiv_trans (hrel0 false true) ?_
                  simpa [flipLabel, flipLabelEdge] using polyEquiv_flip 0 [.pair 0 false, .pair 0 true]
                · exact hrel0 true false
      · have h3 : 3 ≤ W.length := by have := hV.1; omega
        -- Rotate u₀ to 0
        let U := W.take u₀.1; let V := W.drop u₀.1
        have hUV : U ++ V = W := List.take_append_drop u₀.1 W
        have hUlen : U.length = u₀.1 := List.length_take_of_le (Nat.le_of_lt u₀.2)
        let W₁ := V ++ U
        have hW₁_len : W₁.length = W.length := by rw [← hUV]; simp [W₁, Nat.add_comm]
        have h1 : 0 < W₁.length := by omega
        have hV₁ : ValidWord W₁ := validWord_rotate (hUV.symm ▸ hV)
        have heq1 : PolyEquiv W W₁ := hUV ▸ polyEquiv_rotate U V
        let r := rotEquiv U V
        have hr_len : (U ++ V).length = W.length := by rw [hUV]
        have hru : r (finCongr hr_len.symm u₀) = ⟨0, h1⟩ := by
          ext; dsimp [r, rotEquiv]; change (if u₀.1 < U.length then _ else _) = _; rw [hUlen, if_neg (by omega)]; omega
        have hInt1 : IsInterior W₁ h1 ⟨0, h1⟩ :=
          hru ▸ isInterior_rotate U V (hr_len.symm ▸ hL) h1 (isInterior_eq hUV.symm hInt)
        have hcard1 : vertCard W₁ h1 ⟨0, h1⟩ = vertCard W hL u₀ := by
          rw [← hru, vertCard_rotate U V (hr_len.symm ▸ hL) h1 (finCongr hr_len.symm u₀), vertCard_eq hUV.symm u₀]
        rcases scan_or_progress hV₁ (by omega) h1 hInt1 with
          ⟨ts, hts, hbd⟩ | hdisk | ⟨W', hV', hlt', heq', hL', u', hInt'⟩ | ⟨W', hV', hlen', heq', hL', u', hInt', hcard'⟩
        · right; right; right
          refine ⟨ts, hts ▸ heq1, hts ▸ hV₁, hts ▸ h1, fun t1 t2 hEq => ?_⟩
          have h0 := vertEq_eq (h2 := hts ▸ h1) hts (hbd t1 t2 hEq)
          convert h0 using 1 <;> ext <;> simp [hts]
        · exact Or.inr (Or.inr (Or.inl (polyEquiv_trans heq1 hdisk)))
        · rcases ihL W'.length (by omega) (W'.length - vertCard W' hL' u') W' hV' hL' u' hInt' rfl rfl with
            h | h | h | ⟨ts, heqT, hVT, hT, hbd⟩
          · exact Or.inl (polyEquiv_trans heq1 (polyEquiv_trans heq' h))
          · exact Or.inr (Or.inl (polyEquiv_trans heq1 (polyEquiv_trans heq' h)))
          · exact Or.inr (Or.inr (Or.inl (polyEquiv_trans heq1 (polyEquiv_trans heq' h))))
          · exact Or.inr (Or.inr (Or.inr ⟨ts, polyEquiv_trans heq1 (polyEquiv_trans heq' heqT), hVT, hT, hbd⟩))
        · have hvc_le : vertCard W' hL' u' ≤ W'.length := by
            classical
            dsimp [vertCard]
            calc _ ≤ (Finset.univ : Finset (Fin W'.length)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = W'.length := Fintype.card_fin W'.length
          have hgap' : W'.length - vertCard W' hL' u' < gap := by omega
          rcases ihG (W'.length - vertCard W' hL' u') hgap' W' hV' hL' u' hInt' (by omega) rfl with
            h | h | h | ⟨ts, heqT, hVT, hT, hbd⟩
          · exact Or.inl (polyEquiv_trans heq1 (polyEquiv_trans heq' h))
          · exact Or.inr (Or.inl (polyEquiv_trans heq1 (polyEquiv_trans heq' h)))
          · exact Or.inr (Or.inr (Or.inl (polyEquiv_trans heq1 (polyEquiv_trans heq' h))))
          · exact Or.inr (Or.inr (Or.inr ⟨ts, polyEquiv_trans heq1 (polyEquiv_trans heq' heqT), hVT, hT, hbd⟩))

private lemma reduce_validWord_to_tokens [PolyMoveEnv] {W : List PolyEdge} (hV : ValidWord W) :
    PolyEquiv W [.pair 0 true, .pair 0 false] ∨
    PolyEquiv W (canonWord false 1 0) ∨
    PolyEquiv W (canonWord true 0 1) ∨
    ∃ ts : List Token, PolyEquiv W (expandTokens ts) ∧ ValidWord (expandTokens ts) ∧
      ∃ hT : 0 < (expandTokens ts).length,
        ∀ (t1 t2 : List Token), ts = t1 ++ t2 →
          VertEq (expandTokens ts) hT ⟨0, hT⟩ ⟨(expandTokens t1).length % (expandTokens ts).length, Nat.mod_lt _ hT⟩ := by
  let c := freshLabel W
  have hcW : labelCount c W = 0 := labelCount_freshLabel W
  let W' := W ++ [.pair c true, .pair c false]
  have hV' : ValidWord W' := validWord_uncancel hV hcW
  have hL' : 0 < W'.length := by simp [W']
  have heq : PolyEquiv W W' := polyEquiv_symm (polyEquiv_cancel W c true (by have := hV.1; omega) hcW)
  have hInt' : IsInterior W' hL' ⟨W.length + 1, by simp [W']⟩ := isInterior_uncancel hcW hL'
  rcases reduce_with_interior hV' hL' hInt' with h | h | h | ⟨ts, heqT, hVT, hT, hbd⟩
  · exact Or.inl (polyEquiv_trans heq h)
  · exact Or.inr (Or.inl (polyEquiv_trans heq h))
  · exact Or.inr (Or.inr (Or.inl (polyEquiv_trans heq h)))
  · exact Or.inr (Or.inr (Or.inr ⟨ts, polyEquiv_trans heq heqT, hVT, hT, hbd⟩))

/- Stage 5: Cuff bubbling, OneVert extraction, handle/crosscap gathering, Dyck & canonical relabel -/

private def PureValid (P : List PolyEdge) : Prop :=
  (∀ e ∈ P, isFree e = false) ∧ ∀ l, labelCount l P = 0 ∨ labelCount l P = 2

private def expandCuffs (cs : List (ℕ × ℕ)) : List PolyEdge :=
  cs.flatMap fun p => cuffBlock p.1 p.2

private def ValidCuffs (P : List PolyEdge) (cs : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ cs, labelCount p.1 P = 0) ∧ (cs.map Prod.fst).Nodup

private def HasCuffs [PolyMoveEnv] (W P : List PolyEdge) (n : ℕ) : Prop :=
  ∃ cs : List (ℕ × ℕ), cs.length = n ∧ ValidCuffs P cs ∧ PolyEquiv W (P ++ expandCuffs cs)

private lemma expandCuffs_append (c1 c2 : List (ℕ × ℕ)) :
    expandCuffs (c1 ++ c2) = expandCuffs c1 ++ expandCuffs c2 := List.flatMap_append

private lemma revWord_cuffBlock (c f : ℕ) : revWord (cuffBlock c f) = cuffBlock c f := rfl

private lemma list_split_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ s t : List α, l = s ++ [a] ++ t := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h; exact ⟨s, t, by simp⟩

private lemma list_mem_of_filter_pos {α : Type*} {p : α → Bool} {l : List α}
    (h : 0 < (l.filter p).length) : ∃ a ∈ l, p a = true := by
  cases hf : l.filter p with
  | nil => simp [hf] at h
  | cons a _ => exact ⟨a, List.mem_filter.mp (hf ▸ List.mem_cons_self)⟩

private lemma idxOf_get : ∀ {l : List ℕ}, l.Nodup → ∀ {i : ℕ} (hi : i < l.length), l.idxOf (l[i]'hi) = i
  | [], _, _, hi => (Nat.not_lt_zero _ hi).elim
  | a :: _, _, 0, _ => by simp
  | a :: rest, h, i + 1, hi => by
    rw [List.nodup_cons] at h
    have hi' : i < rest.length := by simpa using hi
    have hne : rest[i]'hi' ≠ a := fun hEq => h.1 (hEq ▸ List.getElem_mem hi')
    simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr (Ne.symm hne), idxOf_get h.2 hi']

private lemma flipLabel_append (l : ℕ) (A B : List PolyEdge) :
    flipLabel l (A ++ B) = flipLabel l A ++ flipLabel l B := List.map_append

private lemma expandTokens_cons_edge (l : ℕ) (d : Bool) (rest : List Token) :
    expandTokens (.edge l d :: rest) = .pair l d :: expandTokens rest := rfl

private lemma expandTokens_cons_cuff (c f : ℕ) (d : Bool) (rest : List Token) :
    expandTokens (.cuff c f d :: rest) = [.pair c d, .free f, .pair c (!d)] ++ expandTokens rest := rfl

private lemma revWord_expandCuffs : ∀ cs : List (ℕ × ℕ),
    revWord (expandCuffs cs) = expandCuffs cs.reverse
  | [] => rfl
  | (c, f) :: rest => by
    simp only [expandCuffs, List.flatMap_cons, List.reverse_cons, List.flatMap_append,
      revWord_append, revWord_cuffBlock]
    rw [← expandCuffs, revWord_expandCuffs rest]; rfl

private lemma labelCount_expandCuffs_eq_zero {l : ℕ} : ∀ {cs : List (ℕ × ℕ)},
    l ∉ cs.map Prod.fst → labelCount l (expandCuffs cs) = 0
  | [], _ => rfl
  | (c, f) :: rest, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change labelCount l (cuffBlock c f ++ expandCuffs rest) = 0
    rw [labelCount_append, labelCount_expandCuffs_eq_zero h.2]
    have hne : c ≠ l := Ne.symm h.1
    simp [cuffBlock, labelCount, hasLabel, hne]

private lemma labelCount_expandCuffs_pos {l : ℕ} {cs : List (ℕ × ℕ)} (h : l ∈ cs.map Prod.fst) :
    2 ≤ labelCount l (expandCuffs cs) := by
  induction cs with
  | nil => simp at h
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons] at h
    change 2 ≤ labelCount l (cuffBlock p.1 p.2 ++ expandCuffs rest)
    rw [labelCount_append]
    rcases h with rfl | hrest
    · have : labelCount p.1 (cuffBlock p.1 p.2) = 2 := by simp [cuffBlock, labelCount, hasLabel]
      omega
    · have := ih hrest; omega

private lemma validCuffs_perm {P₁ P₂ : List PolyEdge} {cs : List (ℕ × ℕ)}
    (hlc : ∀ l, labelCount l P₁ = labelCount l P₂) (h : ValidCuffs P₁ cs) : ValidCuffs P₂ cs :=
  ⟨fun p hp => by rw [← hlc p.1]; exact h.1 p hp, h.2⟩

private lemma cuffList_bubble [PolyMoveEnv] : ∀ (cs : List (ℕ × ℕ)) (E S : List PolyEdge),
    ValidCuffs (E ++ S) cs →
    ∃ cs' : List (ℕ × ℕ), cs'.length = cs.length ∧ ValidCuffs (E ++ S) cs' ∧
      PolyEquiv (expandCuffs cs ++ E ++ S) (E ++ expandCuffs cs' ++ S)
  | [], E, S, _ => ⟨[], rfl, ⟨by simp, List.nodup_nil⟩, by simpa [expandCuffs] using polyEquiv_refl (E ++ S)⟩
  | (c, f) :: rest, E, S, ⟨hP, hNd⟩ => by
    simp only [List.map_cons, List.nodup_cons] at hNd
    have hcES : labelCount c (E ++ S) = 0 := hP (c, f) (by simp)
    have hVC_rest : ValidCuffs (E ++ (S ++ cuffBlock c f)) rest := by
      refine ⟨fun p hp => ?_, hNd.2⟩
      have hpES : labelCount p.1 (E ++ S) = 0 := hP p (by simp [hp])
      have hne : c ≠ p.1 := fun h => hNd.1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hcb : labelCount p.1 (cuffBlock c f) = 0 := by simp [cuffBlock, labelCount, hasLabel, hne]
      simp only [labelCount_append] at hpES ⊢
      omega
    obtain ⟨rest', hlen', hVC', heq'⟩ := cuffList_bubble rest E (S ++ cuffBlock c f) hVC_rest
    have h1 : expandCuffs ((c, f) :: rest) ++ E ++ S = cuffBlock c f ++ (expandCuffs rest ++ E ++ S) := by
      simp [expandCuffs, List.append_assoc]
    have h2 : (expandCuffs rest ++ E ++ S) ++ cuffBlock c f = expandCuffs rest ++ E ++ (S ++ cuffBlock c f) := by
      simp [List.append_assoc]
    have h3 : E ++ expandCuffs rest' ++ (S ++ cuffBlock c f) = (E ++ expandCuffs rest' ++ S) ++ cuffBlock c f := by
      simp [List.append_assoc]
    have h4 : cuffBlock c f ++ (E ++ expandCuffs rest' ++ S) = cuffBlock c f ++ E ++ (expandCuffs rest' ++ S) := by
      simp [List.append_assoc]
    let c' := freshLabel (cuffBlock c f ++ E ++ expandCuffs rest' ++ S)
    have hc'0 : labelCount c' (cuffBlock c f ++ E ++ expandCuffs rest' ++ S) = 0 := labelCount_freshLabel _
    have hc'E : labelCount c' E = 0 := by simp only [labelCount_append] at hc'0; omega
    have hc'R : labelCount c' (expandCuffs rest') = 0 := by simp only [labelCount_append] at hc'0; omega
    have hc'S : labelCount c' S = 0 := by simp only [labelCount_append] at hc'0; omega
    have hc'c : c' ≠ c := by
      intro h; rw [h] at hc'0; simp only [labelCount_append] at hc'0
      have : labelCount c (cuffBlock c f) = 2 := by simp [cuffBlock, labelCount, hasLabel]
      omega
    have hcR : labelCount c (expandCuffs rest') = 0 := by
      apply labelCount_expandCuffs_eq_zero; intro hm
      obtain ⟨p, hp, hpc⟩ := List.mem_map.mp hm
      have h0 := hVC'.1 p hp; rw [hpc] at h0
      simp only [labelCount_append] at h0
      have : labelCount c (cuffBlock c f) = 2 := by simp [cuffBlock, labelCount, hasLabel]
      omega
    have hcE : labelCount c E = 0 := by rw [labelCount_append] at hcES; omega
    have hcS : labelCount c S = 0 := by rw [labelCount_append] at hcES; omega
    have hbub := polyEquiv_cuff_bubble c f c' E (expandCuffs rest' ++ S)
      hcE (by rw [labelCount_append, hcR, hcS]) hc'E (by rw [labelCount_append, hc'R, hc'S]) hc'c
    have h5 : E ++ cuffBlock c' f ++ (expandCuffs rest' ++ S) = E ++ expandCuffs ((c', f) :: rest') ++ S := by
      simp [expandCuffs, List.append_assoc]
    refine ⟨(c', f) :: rest', by simp [hlen'], ?_, ?_⟩
    · refine ⟨?_, List.nodup_cons.mpr ⟨fun hm => by have := labelCount_expandCuffs_pos hm; dsimp at this; omega, hVC'.2⟩⟩
      intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · rw [labelCount_append, hc'E, hc'S]
      · have h0 := hVC'.1 p hp'; simp only [labelCount_append] at h0 ⊢; omega
    · rw [h1]
      refine polyEquiv_trans (polyEquiv_rotate _ _) ?_
      rw [h2]; refine polyEquiv_trans heq' ?_
      rw [h3]; refine polyEquiv_trans (polyEquiv_rotate _ _) ?_
      rw [h4]; exact h5 ▸ hbub

private lemma polyEquiv_extract_cuffs [PolyMoveEnv] (A B : List PolyEdge) (cs : List (ℕ × ℕ))
    (hVC : ValidCuffs (A ++ B) cs) :
    ∃ cs' : List (ℕ × ℕ), cs'.length = cs.length ∧ ValidCuffs (A ++ B) cs' ∧
      PolyEquiv (A ++ expandCuffs cs ++ B) (A ++ B ++ expandCuffs cs') := by
  have hVC' : ValidCuffs (B ++ A) cs := validCuffs_perm (fun l => by simp [labelCount_append, Nat.add_comm]) hVC
  obtain ⟨cs', hlen', hVC2, hbub⟩ := cuffList_bubble cs B A hVC'
  refine ⟨cs', hlen', validCuffs_perm (fun l => by simp [labelCount_append, Nat.add_comm]) hVC2, ?_⟩
  have h1 : A ++ expandCuffs cs ++ B = A ++ (expandCuffs cs ++ B) := by simp [List.append_assoc]
  have h2 : (expandCuffs cs ++ B) ++ A = expandCuffs cs ++ B ++ A := by simp [List.append_assoc]
  have h3 : B ++ expandCuffs cs' ++ A = (B ++ expandCuffs cs') ++ A := rfl
  have h4 : A ++ (B ++ expandCuffs cs') = A ++ B ++ expandCuffs cs' := by simp [List.append_assoc]
  rw [h1]; refine polyEquiv_trans (polyEquiv_rotate _ _) ?_
  rw [h2]; refine polyEquiv_trans hbub ?_
  rw [h3, ← h4]; exact polyEquiv_rotate _ _

private lemma hasCuffs_rotate [PolyMoveEnv] {W U V : List PolyEdge} {n : ℕ} (h : HasCuffs W (U ++ V) n) :
    HasCuffs W (V ++ U) n := by
  obtain ⟨cs, hlen, hVC, heq⟩ := h
  have h1 : U ++ V ++ expandCuffs cs = U ++ (V ++ expandCuffs cs) := by simp [List.append_assoc]
  have h2 : (V ++ expandCuffs cs) ++ U = V ++ expandCuffs cs ++ U := by simp [List.append_assoc]
  have hVC' : ValidCuffs (V ++ U) cs := validCuffs_perm (fun l => by simp [labelCount_append, Nat.add_comm]) hVC
  obtain ⟨cs', hlen', hVC2, hext⟩ := polyEquiv_extract_cuffs V U cs hVC'
  refine ⟨cs', hlen'.trans hlen, hVC2, polyEquiv_trans heq ?_⟩
  rw [h1]; refine polyEquiv_trans (polyEquiv_rotate _ _) ?_
  rw [h2]; exact hext

private lemma hasCuffs_rev [PolyMoveEnv] {W P : List PolyEdge} {n : ℕ} (h : HasCuffs W P n) :
    HasCuffs W (revWord P) n := by
  obtain ⟨cs, hlen, hVC, heq⟩ := h
  refine ⟨cs.reverse, by simp [hlen], ?_, ?_⟩
  · exact ⟨fun p hp => by rw [labelCount_revWord]; exact hVC.1 p (List.mem_reverse.mp hp),
      by rw [List.map_reverse]; exact List.nodup_reverse.mpr hVC.2⟩
  · refine polyEquiv_trans heq (polyEquiv_trans (polyEquiv_rev _) ?_)
    rw [revWord_append, revWord_expandCuffs]
    exact polyEquiv_rotate _ _

private lemma hasCuffs_flip [PolyMoveEnv] {W P : List PolyEdge} {n : ℕ} (l : ℕ) (h : HasCuffs W P n) :
    HasCuffs W (flipLabel l P) n := by
  by_cases hl : labelCount l P = 0
  · rwa [flipLabel_eq_self hl]
  · obtain ⟨cs, hlen, hVC, heq⟩ := h
    have hlC : labelCount l (expandCuffs cs) = 0 :=
      labelCount_expandCuffs_eq_zero fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hl (hVC.1 p hp)
    have hfl : flipLabel l (P ++ expandCuffs cs) = flipLabel l P ++ expandCuffs cs := by
      rw [flipLabel_append, flipLabel_eq_self hlC]
    refine ⟨cs, hlen, validCuffs_perm (fun q => (labelCount_flipLabel q l P).symm) hVC, ?_⟩
    exact polyEquiv_trans heq (hfl ▸ polyEquiv_flip l _)

private lemma hasCuffs_cutPaste_opp [PolyMoveEnv] {W U₁ U₂ V₁ V₂ : List PolyEdge} {l : ℕ} {d : Bool} {n : ℕ}
    (h : HasCuffs W ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l (!d)] ++ V₂)) n)
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0) :
    ∃ c : ℕ, labelCount c U₁ = 0 ∧ labelCount c U₂ = 0 ∧ labelCount c V₁ = 0 ∧ labelCount c V₂ = 0 ∧
      c ≠ l ∧ HasCuffs W (U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁) n := by
  obtain ⟨cs, hlen, hVC, heq⟩ := h
  let P := (U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l (!d)] ++ V₂)
  let C := expandCuffs cs
  let c := freshLabel (P ++ C)
  have hc0 : labelCount c (P ++ C) = 0 := labelCount_freshLabel _
  have hcP : labelCount c P = 0 := by rw [labelCount_append] at hc0; omega
  have hcC : labelCount c C = 0 := by rw [labelCount_append] at hc0; omega
  have hc_parts : labelCount c U₁ = 0 ∧ labelCount c U₂ = 0 ∧ labelCount c V₁ = 0 ∧ labelCount c V₂ = 0 := by
    have h0 := hcP; dsimp [P] at h0; simp only [labelCount_append] at h0
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hcl : c ≠ l := by
    intro hEq; rw [hEq] at hcP; dsimp [P] at hcP; simp only [labelCount_append] at hcP
    have : labelCount l [.pair l d] = 1 := by simp [labelCount, hasLabel]
    omega
  have hlC : labelCount l C = 0 := labelCount_expandCuffs_eq_zero fun hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have h0 := hVC.1 p hp; simp only [labelCount_append] at h0
    have : labelCount p.1 [.pair p.1 d] = 1 := by simp [labelCount, hasLabel]
    omega
  have hassoc : P ++ C = (U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l (!d)] ++ (V₂ ++ C)) := by
    simp [P, List.append_assoc]
  have hcp := polyEquiv_cutPaste_opp U₁ U₂ V₁ (V₂ ++ C) l c d
    hl_U₁ hl_U₂ hl_V₁ (by rw [labelCount_append, hl_V₂, hlC])
    hc_parts.1 hc_parts.2.1 hc_parts.2.2.1 (by rw [labelCount_append, hc_parts.2.2.2, hcC]) hcl
  let A := U₂ ++ [.pair c false] ++ U₁ ++ V₂
  let B := [.pair c true] ++ V₁
  have hout : U₂ ++ [.pair c false] ++ U₁ ++ (V₂ ++ C) ++ [.pair c true] ++ V₁ = A ++ C ++ B := by
    simp [A, B, List.append_assoc]
  have hVC_AB : ValidCuffs (A ++ B) cs := by
    refine ⟨fun p hp => ?_, hVC.2⟩
    have hpP := hVC.1 p hp; simp only [labelCount_append] at hpP
    have hne : c ≠ p.1 := fun h => by
      have := labelCount_expandCuffs_pos (List.mem_map.mpr ⟨p, hp, h.symm⟩); dsimp [C] at hcC; omega
    dsimp [A, B]; simp only [labelCount_append]
    have h1 : labelCount p.1 [.pair c false] = 0 := by simp [labelCount, hasLabel, hne]
    have h2 : labelCount p.1 (PolyEdge.pair c true :: V₁) = labelCount p.1 V₁ := by simp [labelCount, hasLabel, hne]
    omega
  obtain ⟨cs', hlen', hVC', hext⟩ := polyEquiv_extract_cuffs A B cs hVC_AB
  have hAB : A ++ B = U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁ := by simp [A, B, List.append_assoc]
  refine ⟨c, hc_parts.1, hc_parts.2.1, hc_parts.2.2.1, hc_parts.2.2.2, hcl,
    cs', hlen'.trans hlen, hAB ▸ hVC', ?_⟩
  refine polyEquiv_trans heq ?_
  change PolyEquiv (P ++ C) _
  rw [hassoc]; refine polyEquiv_trans hcp ?_
  rw [hout, ← hAB]; exact hext

private lemma hasCuffs_cutPaste_same [PolyMoveEnv] {W U₁ U₂ V₁ V₂ : List PolyEdge} {l : ℕ} {d : Bool} {n : ℕ}
    (h : HasCuffs W ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l d] ++ V₂)) n)
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0) :
    ∃ c : ℕ, labelCount c U₁ = 0 ∧ labelCount c U₂ = 0 ∧ labelCount c V₁ = 0 ∧ labelCount c V₂ = 0 ∧
      c ≠ l ∧ HasCuffs W (U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂) n := by
  obtain ⟨cs, hlen, hVC, heq⟩ := h
  let P := (U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l d] ++ V₂)
  let C := expandCuffs cs
  let c := freshLabel (P ++ C)
  have hc0 : labelCount c (P ++ C) = 0 := labelCount_freshLabel _
  have hcP : labelCount c P = 0 := by rw [labelCount_append] at hc0; omega
  have hcC : labelCount c C = 0 := by rw [labelCount_append] at hc0; omega
  have hc_parts : labelCount c U₁ = 0 ∧ labelCount c U₂ = 0 ∧ labelCount c V₁ = 0 ∧ labelCount c V₂ = 0 := by
    have h0 := hcP; dsimp [P] at h0; simp only [labelCount_append] at h0
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hcl : c ≠ l := by
    intro hEq; rw [hEq] at hcP; dsimp [P] at hcP; simp only [labelCount_append] at hcP
    have : labelCount l [.pair l d] = 1 := by simp [labelCount, hasLabel]
    omega
  have hlC : labelCount l C = 0 := labelCount_expandCuffs_eq_zero fun hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have h0 := hVC.1 p hp; simp only [labelCount_append] at h0
    have : labelCount p.1 [.pair p.1 d] = 1 := by simp [labelCount, hasLabel]
    omega
  have hassoc : P ++ C = (U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l d] ++ (V₂ ++ C)) := by
    simp [P, List.append_assoc]
  have hcp := polyEquiv_cutPaste_same U₁ U₂ V₁ (V₂ ++ C) l c d
    hl_U₁ hl_U₂ hl_V₁ (by rw [labelCount_append, hl_V₂, hlC])
    hc_parts.1 hc_parts.2.1 hc_parts.2.2.1 (by rw [labelCount_append, hc_parts.2.2.2, hcC]) hcl
  let A := U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false]
  let B := revWord V₂
  have hout : U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord (V₂ ++ C) =
      A ++ expandCuffs cs.reverse ++ B := by
    rw [revWord_append, show revWord C = expandCuffs cs.reverse from revWord_expandCuffs cs]
    simp [A, B, List.append_assoc]
  have hVC_AB : ValidCuffs (A ++ B) cs.reverse := by
    refine ⟨fun p hp => ?_, by rw [List.map_reverse]; exact List.nodup_reverse.mpr hVC.2⟩
    have hp' := List.mem_reverse.mp hp
    have hpP := hVC.1 p hp'; simp only [labelCount_append] at hpP
    have hne : c ≠ p.1 := fun h => by
      have := labelCount_expandCuffs_pos (List.mem_map.mpr ⟨p, hp', h.symm⟩); dsimp [C] at hcC; omega
    dsimp [A, B]; simp only [labelCount_append, labelCount_revWord]
    have h1 : labelCount p.1 [.pair c false] = 0 := by simp [labelCount, hasLabel, hne]
    omega
  obtain ⟨cs', hlen', hVC', hext⟩ := polyEquiv_extract_cuffs A B cs.reverse hVC_AB
  have hAB : A ++ B = U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂ := by
    simp [A, B, List.append_assoc]
  refine ⟨c, hc_parts.1, hc_parts.2.1, hc_parts.2.2.1, hc_parts.2.2.2, hcl,
    cs', by rw [hlen', List.length_reverse, hlen], hAB ▸ hVC', ?_⟩
  refine polyEquiv_trans heq ?_
  change PolyEquiv (P ++ C) _
  rw [hassoc]; refine polyEquiv_trans hcp ?_
  rw [hout, ← hAB]; exact hext

/- Piece 5.3: Extract PureValid + OneVert + HasCuffs from Token list -/

private def tokensEdges : List Token → List PolyEdge
  | [] => []
  | .edge l d :: rest => .pair l d :: tokensEdges rest
  | .cuff _ _ _ :: rest => tokensEdges rest

private lemma tokensEdges_append (t1 t2 : List Token) :
    tokensEdges (t1 ++ t2) = tokensEdges t1 ++ tokensEdges t2 := by
  induction t1 with
  | nil => rfl
  | cons t rest ih => cases t <;> simp [tokensEdges, ih]

private lemma tokens_bubble_aux [PolyMoveEnv] : ∀ (ts : List Token) (S : List PolyEdge),
    ValidWord (expandTokens ts ++ S) →
    ∃ cs : List (ℕ × ℕ),
      cs.length = (ts.filter fun | .cuff _ _ _ => true | _ => false).length ∧
      ValidCuffs (tokensEdges ts ++ S) cs ∧
      PolyEquiv (expandTokens ts ++ S) (tokensEdges ts ++ expandCuffs cs ++ S)
  | [], S, _ => ⟨[], rfl, ⟨by simp, List.nodup_nil⟩, by simpa [expandTokens, tokensEdges, expandCuffs] using polyEquiv_refl S⟩
  | .edge l d :: rest, S, hV => by
    have hrot : expandTokens (.edge l d :: rest) ++ S = [.pair l d] ++ (expandTokens rest ++ S) := rfl
    have hV1 : ValidWord (expandTokens rest ++ (S ++ [.pair l d])) := by
      have := validWord_rotate (hrot ▸ hV)
      simpa [List.append_assoc] using this
    obtain ⟨cs, hlen, hVC, heq⟩ := tokens_bubble_aux rest (S ++ [.pair l d]) hV1
    have hVC' : ValidCuffs (tokensEdges (.edge l d :: rest) ++ S) cs :=
      validCuffs_perm (fun q => by
        simp only [tokensEdges, List.cons_append]; repeat rw [labelCount_append]
        have h1 : labelCount q (PolyEdge.pair l d :: (tokensEdges rest ++ S)) =
            labelCount q [.pair l d] + labelCount q (tokensEdges rest ++ S) := by
          rw [← labelCount_append]; rfl
        rw [h1, labelCount_append]; omega) hVC
    refine ⟨cs, by simpa using hlen, hVC', ?_⟩
    rw [hrot]; refine polyEquiv_trans (polyEquiv_rotate [.pair l d] _) ?_
    have h1 : (expandTokens rest ++ S) ++ [.pair l d] = expandTokens rest ++ (S ++ [.pair l d]) := by simp [List.append_assoc]
    rw [h1]; refine polyEquiv_trans heq ?_
    have h2 : tokensEdges rest ++ expandCuffs cs ++ (S ++ [.pair l d]) =
        (tokensEdges rest ++ expandCuffs cs ++ S) ++ [.pair l d] := by simp [List.append_assoc]
    rw [h2]; refine polyEquiv_trans (polyEquiv_rotate _ [.pair l d]) ?_
    simpa [tokensEdges, List.append_assoc] using polyEquiv_refl _
  | .cuff c f d :: rest, S, hV => by
    have h0 : expandTokens (.cuff c f d :: rest) ++ S = [.pair c d, .free f, .pair c (!d)] ++ (expandTokens rest ++ S) := rfl
    have hc_rest : labelCount c (expandTokens rest ++ S) = 0 := by
      have h2 := hV.2 c; rw [h0, labelCount_append] at h2
      have hcb : labelCount c [.pair c d, .free f, .pair c (!d)] = 2 := by simp [labelCount, hasLabel]
      rcases h2 with h0' | h2' <;> omega
    have hflip_eq : PolyEquiv (expandTokens (.cuff c f d :: rest) ++ S) (cuffBlock c f ++ (expandTokens rest ++ S)) := by
      cases d
      · have hfl : flipLabel c (expandTokens (.cuff c f false :: rest) ++ S) = cuffBlock c f ++ (expandTokens rest ++ S) := by
          rw [h0, flipLabel_append, flipLabel_eq_self hc_rest]
          simp [flipLabel, flipLabelEdge, cuffBlock]
        exact hfl ▸ polyEquiv_flip c _
      · exact polyEquiv_refl _
    have hV_cb : ValidWord (cuffBlock c f ++ (expandTokens rest ++ S)) := by
      cases d
      · have hfl := validWord_flip (l₀ := c) hV
        have hfe : flipLabel c (expandTokens (.cuff c f false :: rest) ++ S) = cuffBlock c f ++ (expandTokens rest ++ S) := by
          rw [h0, flipLabel_append, flipLabel_eq_self hc_rest]
          simp [flipLabel, flipLabelEdge, cuffBlock]
        exact hfe ▸ hfl
      · exact hV
    have hV1 : ValidWord (expandTokens rest ++ (S ++ cuffBlock c f)) := by
      simpa [List.append_assoc] using validWord_rotate hV_cb
    obtain ⟨cs, hlen, hVC, heq⟩ := tokens_bubble_aux rest (S ++ cuffBlock c f) hV1
    let c' := freshLabel (cuffBlock c f ++ tokensEdges rest ++ expandCuffs cs ++ S)
    have hc'0 : labelCount c' (cuffBlock c f ++ tokensEdges rest ++ expandCuffs cs ++ S) = 0 := labelCount_freshLabel _
    have hc'E : labelCount c' (tokensEdges rest) = 0 := by simp only [labelCount_append] at hc'0; omega
    have hc'C : labelCount c' (expandCuffs cs) = 0 := by simp only [labelCount_append] at hc'0; omega
    have hc'S : labelCount c' S = 0 := by simp only [labelCount_append] at hc'0; omega
    have hc'c : c' ≠ c := by
      intro h; rw [h] at hc'0; simp only [labelCount_append] at hc'0
      have : labelCount c (cuffBlock c f) = 2 := by simp [cuffBlock, labelCount, hasLabel]
      omega
    have hcE : labelCount c (tokensEdges rest) = 0 := by
      have h1 : ∀ ts' : List Token, labelCount c (tokensEdges ts') ≤ labelCount c (expandTokens ts') := by
        intro ts'; induction ts' with
        | nil => exact le_refl 0
        | cons t r ih =>
          cases t with
          | edge l' d' =>
            change labelCount c ([.pair l' d'] ++ tokensEdges r) ≤ labelCount c ([.pair l' d'] ++ expandTokens r)
            rw [labelCount_append, labelCount_append]; omega
          | cuff c₁ f₁ d₁ =>
            change labelCount c (tokensEdges r) ≤ labelCount c ([.pair c₁ d₁, .free f₁, .pair c₁ (!d₁)] ++ expandTokens r)
            rw [labelCount_append]; omega
      rw [labelCount_append] at hc_rest
      have := h1 rest; omega
    have hcS : labelCount c S = 0 := by rw [labelCount_append] at hc_rest; omega
    have hcC : labelCount c (expandCuffs cs) = 0 := labelCount_expandCuffs_eq_zero fun hm => by
      obtain ⟨p, hp, hpc⟩ := List.mem_map.mp hm
      have h0' := hVC.1 p hp; rw [hpc] at h0'; simp only [labelCount_append] at h0'
      have : labelCount c (cuffBlock c f) = 2 := by simp [cuffBlock, labelCount, hasLabel]
      omega
    have hbub := polyEquiv_cuff_bubble c f c' (tokensEdges rest) (expandCuffs cs ++ S)
      hcE (by rw [labelCount_append, hcC, hcS]) hc'E (by rw [labelCount_append, hc'C, hc'S]) hc'c
    refine ⟨(c', f) :: cs, by simp [hlen], ?_, ?_⟩
    · refine ⟨?_, List.nodup_cons.mpr ⟨fun hm => by have := labelCount_expandCuffs_pos hm; dsimp at this; omega, hVC.2⟩⟩
      intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · simp only [tokensEdges]; rw [labelCount_append, hc'E, hc'S]
      · have h0' := hVC.1 p hp'; simp only [tokensEdges]; simp only [labelCount_append] at h0' ⊢; omega
    · refine polyEquiv_trans hflip_eq (polyEquiv_trans (polyEquiv_rotate (cuffBlock c f) _) ?_)
      have h1 : (expandTokens rest ++ S) ++ cuffBlock c f = expandTokens rest ++ (S ++ cuffBlock c f) := by simp [List.append_assoc]
      rw [h1]; refine polyEquiv_trans heq ?_
      have h2 : tokensEdges rest ++ expandCuffs cs ++ (S ++ cuffBlock c f) =
          (tokensEdges rest ++ expandCuffs cs ++ S) ++ cuffBlock c f := by simp [List.append_assoc]
      rw [h2]; refine polyEquiv_trans (polyEquiv_rotate _ (cuffBlock c f)) ?_
      have h3 : cuffBlock c f ++ (tokensEdges rest ++ expandCuffs cs ++ S) =
          cuffBlock c f ++ tokensEdges rest ++ (expandCuffs cs ++ S) := by simp [List.append_assoc]
      rw [h3]; refine polyEquiv_trans hbub ?_
      simp [tokensEdges, expandCuffs, List.append_assoc]; exact polyEquiv_refl _

private def tokProj : List Token → ℕ → ℕ
  | [], _ => 0
  | .edge _ _ :: rest, k => if k = 0 then 0 else 1 + tokProj rest (k - 1)
  | .cuff _ _ _ :: rest, k => if k < 3 then 0 else tokProj rest (k - 3)

private lemma tokProj_zero (ts : List Token) : tokProj ts 0 = 0 := by
  cases ts with
  | nil => rfl
  | cons t _ => cases t <;> rfl

private lemma tokProj_ge_len : ∀ (ts : List Token) (k : ℕ),
    (expandTokens ts).length ≤ k → tokProj ts k = (tokensEdges ts).length
  | [], _, _ => rfl
  | .edge l d :: rest, k, hk => by
    rw [expandTokens_cons_edge, List.length_cons] at hk
    dsimp [tokProj, tokensEdges]
    rw [if_neg (by omega), tokProj_ge_len rest (k - 1) (by omega)]; omega
  | .cuff c f d :: rest, k, hk => by
    rw [expandTokens_cons_cuff, List.length_append] at hk; simp only [List.length_cons, List.length_nil] at hk
    dsimp [tokProj, tokensEdges]
    rw [if_neg (by omega), tokProj_ge_len rest (k - 3) (by omega)]

private lemma tokProj_le_len : ∀ (ts : List Token) (k : ℕ), tokProj ts k ≤ (tokensEdges ts).length
  | [], _ => le_refl 0
  | .edge _ _ :: rest, k => by
    dsimp [tokProj, tokensEdges]; split_ifs; omega; have := tokProj_le_len rest (k - 1); omega
  | .cuff _ _ _ :: rest, k => by
    dsimp [tokProj, tokensEdges]; split_ifs; omega; exact tokProj_le_len rest (k - 3)

private lemma tokProj_append_len : ∀ (t1 t2 : List Token),
    tokProj (t1 ++ t2) (expandTokens t1).length = (tokensEdges t1).length
  | [], t2 => by simp [expandTokens, tokensEdges, tokProj_zero]
  | .edge l d :: rest, t2 => by
    rw [List.cons_append, expandTokens_cons_edge, List.length_cons]
    dsimp [tokProj, tokensEdges]
    rw [tokProj_append_len rest t2]; omega
  | .cuff c f d :: rest, t2 => by
    rw [List.cons_append, expandTokens_cons_cuff, List.length_append]
    simp only [List.length_cons, List.length_nil]
    dsimp [tokProj, tokensEdges]
    rw [if_neg (by omega), show 3 + (expandTokens rest).length - 3 = (expandTokens rest).length by omega,
        tokProj_append_len rest t2]

private lemma tokProj_slot : ∀ (ts : List Token) (i : ℕ) (hi : i < (expandTokens ts).length),
    (∃ (r : ℕ) (hr : r < (tokensEdges ts).length),
      tokProj ts i = r ∧ tokProj ts (i + 1) = r + 1 ∧ (tokensEdges ts)[r] = (expandTokens ts)[i]) ∨
    (tokProj ts i = tokProj ts (i + 1) ∧
      ∃ c f d, .cuff c f d ∈ ts ∧
        ((expandTokens ts)[i] = .pair c d ∨ (expandTokens ts)[i] = .free f ∨ (expandTokens ts)[i] = .pair c (!d)))
  | [], _, hi => (Nat.not_lt_zero _ hi).elim
  | .edge l d :: rest, i, hi => by
    by_cases hi0 : i = 0
    · subst hi0; left
      refine ⟨0, by simp [tokensEdges], rfl, ?_, rfl⟩
      simp [tokProj, tokProj_zero]
    · have hi' : i - 1 < (expandTokens rest).length := by
        rw [expandTokens_cons_edge, List.length_cons] at hi; omega
      have hget : (expandTokens (.edge l d :: rest))[i] = (expandTokens rest)[i - 1] := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0; rfl
      rcases tokProj_slot rest (i - 1) hi' with ⟨r, hr, h1, h2, hg⟩ | ⟨h12, c, f, d', hmem, heq⟩
      · left; refine ⟨r + 1, by simp [tokensEdges]; omega, ?_, ?_, ?_⟩
        · dsimp [tokProj]; rw [if_neg hi0, h1]; omega
        · dsimp [tokProj]; rw [show i = i - 1 + 1 by omega, h2]; omega
        · simpa [tokensEdges, hget] using hg
      · right; refine ⟨?_, c, f, d', List.mem_cons_of_mem _ hmem, by rwa [hget]⟩
        dsimp [tokProj]; rw [if_neg hi0, h12]; congr 2; omega
  | .cuff c f d :: rest, i, hi => by
    by_cases hi3 : i < 3
    · right
      have h12 : tokProj (.cuff c f d :: rest) i = tokProj (.cuff c f d :: rest) (i + 1) := by
        dsimp [tokProj]; rw [if_pos hi3]
        by_cases h2 : i + 1 < 3
        · rw [if_pos h2]
        · rw [if_neg h2, show i + 1 - 3 = 0 by omega, tokProj_zero]
      refine ⟨h12, c, f, d, List.mem_cons_self, ?_⟩
      have h012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h012 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · have hi' : i - 3 < (expandTokens rest).length := by
        rw [expandTokens_cons_cuff, List.length_append] at hi; simp only [List.length_cons, List.length_nil] at hi; omega
      have hget : (expandTokens (.cuff c f d :: rest))[i] = (expandTokens rest)[i - 3] := by
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩; rfl
      rcases tokProj_slot rest (i - 3) hi' with ⟨r, hr, h1, h2, hg⟩ | ⟨h12, c', f', d', hmem, heq⟩
      · left; refine ⟨r, hr, ?_, ?_, ?_⟩
        · dsimp [tokProj]; rw [if_neg hi3, h1]
        · dsimp [tokProj]; rw [if_neg (by omega), show i + 1 - 3 = i - 3 + 1 by omega, h2]
        · simpa [tokensEdges, hget] using hg
      · right; refine ⟨?_, c', f', d', List.mem_cons_of_mem _ hmem, by rwa [hget]⟩
        dsimp [tokProj]; rw [if_neg hi3, if_neg (by omega), show i + 1 - 3 = i - 3 + 1 by omega, h12]

private lemma tokProj_mono : ∀ (ts : List Token) {a b : ℕ}, a ≤ b → tokProj ts a ≤ tokProj ts b
  | [], _, _, _ => le_refl 0
  | .edge _ _ :: rest, a, b, hab => by
    dsimp [tokProj]; split_ifs
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · omega
    · have := tokProj_mono rest (by omega : a - 1 ≤ b - 1); omega
  | .cuff _ _ _ :: rest, a, b, hab => by
    dsimp [tokProj]; split_ifs
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · omega
    · exact tokProj_mono rest (by omega : a - 3 ≤ b - 3)

private lemma split_tokens_at_edge : ∀ (ts : List Token) (q : ℕ), q < (tokensEdges ts).length →
    ∃ t1 t2 : List Token, ts = t1 ++ t2 ∧ (tokensEdges t1).length = q ∧ (expandTokens t1).length < (expandTokens ts).length
  | [], _, hq => (Nat.not_lt_zero _ hq).elim
  | .edge l d :: rest, 0, _ => ⟨[], .edge l d :: rest, rfl, rfl, by simp [expandTokens, expandToken]⟩
  | .edge l d :: rest, q + 1, hq => by
    have hq' : q < (tokensEdges rest).length := by simp [tokensEdges] at hq; omega
    obtain ⟨t1, t2, hts, hlen, hlt⟩ := split_tokens_at_edge rest q hq'
    refine ⟨.edge l d :: t1, t2, by simp [hts], by simp [tokensEdges, hlen], ?_⟩
    rw [expandTokens_cons_edge, expandTokens_cons_edge, List.length_cons, List.length_cons]; omega
  | .cuff c f d :: rest, q, hq => by
    obtain ⟨t1, t2, hts, hlen, hlt⟩ := split_tokens_at_edge rest q hq
    refine ⟨.cuff c f d :: t1, t2, by simp [hts], hlen, ?_⟩
    rw [expandTokens_cons_cuff, expandTokens_cons_cuff, List.length_append, List.length_append]; omega

private lemma tokens_pureValid_and_oneVert {ts : List Token}
    (hV : ValidWord (expandTokens ts)) (hT : 0 < (expandTokens ts).length)
    (hbd : ∀ (t1 t2 : List Token), ts = t1 ++ t2 →
      VertEq (expandTokens ts) hT ⟨0, hT⟩ ⟨(expandTokens t1).length % (expandTokens ts).length, Nat.mod_lt _ hT⟩)
    (hP : 0 < (tokensEdges ts).length) :
    PureValid (tokensEdges ts) ∧ OneVert (tokensEdges ts) hP := by
  let W := expandTokens ts
  let P := tokensEdges ts
  have hpure : PureValid P := by
    refine ⟨?_, ?_⟩
    · have hnf : ∀ ts' : List Token, ∀ e ∈ tokensEdges ts', isFree e = false := by
        intro ts'; induction ts' with
        | nil => simp [tokensEdges]
        | cons t r ih =>
          cases t with
          | edge l d => intro e he; simp [tokensEdges] at he; rcases he with rfl | hr; rfl; exact ih e hr
          | cuff _ _ _ => exact ih
      exact hnf ts
    · intro l
      have hdiff : ∀ ts' : List Token, ∃ k : ℕ, labelCount l (expandTokens ts') = labelCount l (tokensEdges ts') + 2 * k := by
        intro ts'; induction ts' with
        | nil => exact ⟨0, rfl⟩
        | cons t r ih =>
          obtain ⟨k, hk⟩ := ih
          cases t with
          | edge l' d' =>
            refine ⟨k, ?_⟩
            change labelCount l ([.pair l' d'] ++ expandTokens r) = labelCount l ([.pair l' d'] ++ tokensEdges r) + 2 * k
            rw [labelCount_append, labelCount_append, hk]; omega
          | cuff c' f' d' =>
            change ∃ k', labelCount l ([.pair c' d', .free f', .pair c' (!d')] ++ expandTokens r) =
              labelCount l (tokensEdges r) + 2 * k'
            rw [labelCount_append, hk]
            by_cases hc : c' = l
            · subst hc; refine ⟨k + 1, ?_⟩
              have : labelCount c' [.pair c' d', .free f', .pair c' (!d')] = 2 := by simp [labelCount, hasLabel]
              omega
            · refine ⟨k, ?_⟩
              have : labelCount l [.pair c' d', .free f', .pair c' (!d')] = 0 := by simp [labelCount, hasLabel, hc]
              omega
      obtain ⟨k, hk⟩ := hdiff ts
      dsimp [P]; rcases hV.2 l with h0 | h2 <;> omega
  -- Corner projection π : Fin W.length → Fin P.length
  let π : Fin W.length → Fin P.length := fun k => ⟨tokProj ts k.1 % P.length, Nat.mod_lt _ hP⟩
  have hcuff_excl : ∀ c f d, Token.cuff c f d ∈ ts → labelCount c P = 0 := by
    intro c f d hmem
    obtain ⟨t1, t2, hts⟩ := list_split_mem hmem
    have h2 := hV.2 c
    have hexp : expandTokens ts = expandTokens t1 ++ [.pair c d, .free f, .pair c (!d)] ++ expandTokens t2 := by
      rw [hts, expandTokens_append, expandTokens_append]; rfl
    rw [hexp, labelCount_append, labelCount_append] at h2
    have hcb : labelCount c [.pair c d, .free f, .pair c (!d)] = 2 := by simp [labelCount, hasLabel]
    have hle : ∀ t' : List Token, labelCount c (tokensEdges t') ≤ labelCount c (expandTokens t') := by
      intro t'; induction t' with
      | nil => exact le_refl 0
      | cons t r ih =>
        cases t with
        | edge l' d' =>
          change labelCount c ([.pair l' d'] ++ tokensEdges r) ≤ labelCount c ([.pair l' d'] ++ expandTokens r)
          rw [labelCount_append, labelCount_append]; omega
        | cuff _ _ _ =>
          change labelCount c (tokensEdges r) ≤ labelCount c (_ ++ expandTokens r)
          rw [labelCount_append]; omega
    have h1 := hle t1; have h3 := hle t2
    have hp_eq : P = tokensEdges t1 ++ tokensEdges t2 := by
      dsimp [P]; rw [hts, tokensEdges_append, tokensEdges_append]; simp [tokensEdges]
    rw [hp_eq, labelCount_append]; rcases h2 with h0 | h2' <;> omega
  have hpi_next : ∀ i : Fin W.length, (π (cNext hT i)).1 = tokProj ts (i.1 + 1) % P.length := by
    intro i; dsimp [π]; rw [cNext_val]
    by_cases hlt : i.1 + 1 < W.length
    · rw [if_pos hlt]
    · have hi2 : (expandTokens ts).length ≤ i.1 + 1 := by change W.length ≤ _; omega
      rw [if_neg hlt, tokProj_zero, tokProj_ge_len ts (i.1 + 1) hi2, Nat.mod_self, Nat.zero_mod]
  have hmap : ∀ u v, VertEq W hT u v → VertEq P hP (π u) (π v) := by
    intro u v huv; refine vertEq_map π ?_ huv
    rintro u v ⟨i, j, l, d₁, d₂, hij, hi, hj, huv⟩
    rcases tokProj_slot ts i.1 i.2 with ⟨ri, hri, hi1, hi2, hgi⟩ | ⟨hii, ci, fi, di, hmi, hei⟩
    · rcases tokProj_slot ts j.1 j.2 with ⟨rj, hrj, hj1, hj2, hgj⟩ | ⟨_, cj, fj, dj, hmj, hej⟩
      · have hne_r : (⟨ri, hri⟩ : Fin P.length) ≠ ⟨rj, hrj⟩ := by
          intro hEq; have hr : ri = rj := congrArg Fin.val hEq
          have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := by
            have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega
          rcases hlt_or with hlt | hlt
          · have := tokProj_mono ts (by omega : i.1 + 1 ≤ j.1); omega
          · have := tokProj_mono ts (by omega : j.1 + 1 ≤ i.1); omega
        have hpi_i : π i = ⟨ri, hri⟩ := by ext; dsimp [π]; rw [hi1, Nat.mod_eq_of_lt hri]
        have hpi_in : π (cNext hT i) = cNext hP ⟨ri, hri⟩ := by
          ext; rw [hpi_next, hi2, cNext_val]; by_cases h : ri + 1 < P.length
          · rw [if_pos h, Nat.mod_eq_of_lt h]
          · rw [if_neg h, show ri + 1 = P.length by dsimp [P] at h ⊢; omega, Nat.mod_self]
        have hpi_j : π j = ⟨rj, hrj⟩ := by ext; dsimp [π]; rw [hj1, Nat.mod_eq_of_lt hrj]
        have hpi_jn : π (cNext hT j) = cNext hP ⟨rj, hrj⟩ := by
          ext; rw [hpi_next, hj2, cNext_val]; by_cases h : rj + 1 < P.length
          · rw [if_pos h, Nat.mod_eq_of_lt h]
          · rw [if_neg h, show rj + 1 = P.length by dsimp [P] at h ⊢; omega, Nat.mod_self]
        have hPi : P[(⟨ri, hri⟩ : Fin P.length)] = .pair l d₁ := hgi.trans hi
        have hPj : P[(⟨rj, hrj⟩ : Fin P.length)] = .pair l d₂ := hgj.trans hj
        refine Relation.EqvGen.rel _ _ ⟨⟨ri, hri⟩, ⟨rj, hrj⟩, l, d₁, d₂, hne_r, hPi, hPj, ?_⟩
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; constructor
          · cases d₁; exact hpi_in; exact hpi_i
          · cases d₂; exact hpi_jn; exact hpi_j
        · right; constructor
          · cases d₁; exact hpi_i; exact hpi_in
          · cases d₂; exact hpi_j; exact hpi_jn
      · exfalso
        have hl_eq : l = cj := by
          change (expandTokens ts)[j.1] = _ at hj
          rw [hj] at hej; rcases hej with h | h | h
          · injection h
          · cases h
          · injection h
        subst hl_eq
        exact (labelCount_eq_zero_iff l P).mp (hcuff_excl l fj dj hmj) ⟨ri, hri⟩ d₁ (hgi.trans hi)
    · -- i is inside a cuff token: both i and j must lie in the SAME cuff token (since labelCount = 2)!
      have hl_eq : l = ci := by
        change (expandTokens ts)[i.1] = _ at hi
        rw [hi] at hei; rcases hei with h | h | h
        · injection h
        · cases h
        · injection h
      subst hl_eq
      rcases tokProj_slot ts j.1 j.2 with ⟨rj, hrj, _, _, hgj⟩ | ⟨hjj, cj, fj, dj, _, hej⟩
      · exfalso
        exact (labelCount_eq_zero_iff l P).mp (hcuff_excl l fi di hmi) ⟨rj, hrj⟩ d₂ (hgj.trans hj)
      · -- Both i and j are in cuff tokens with label l; since labelCount l W = 2, tokProj at i and j are equal!
        -- Prove tokProj ts i.1 = tokProj ts j.1 via unique cuff occurrence
        have hsame : tokProj ts i.1 = tokProj ts j.1 := by
          obtain ⟨t1, t2, hts⟩ := list_split_mem hmi
          have h2 := hV.2 l
          have hexp : expandTokens ts = expandTokens t1 ++ [.pair l di, .free fi, .pair l (!di)] ++ expandTokens t2 := by
            rw [hts, expandTokens_append, expandTokens_append]; rfl
          rw [hexp, labelCount_append, labelCount_append] at h2
          have hcb : labelCount l [.pair l di, .free fi, .pair l (!di)] = 2 := by simp [labelCount, hasLabel]
          have ht1 : labelCount l (expandTokens t1) = 0 := by rcases h2 with h0 | h2' <;> omega
          have ht2 : labelCount l (expandTokens t2) = 0 := by rcases h2 with h0 | h2' <;> omega
          have hgetEq : ∀ {A B : List PolyEdge} (_ : A = B) (m : ℕ) (h1 : m < A.length) (h2 : m < B.length),
              A[m]'h1 = B[m]'h2 := by rintro A _ rfl _ _ _; rfl
          have hin : ∀ k : Fin W.length, ∀ dk, W[k] = .pair l dk →
              (expandTokens t1).length ≤ k.1 ∧ k.1 < (expandTokens t1).length + 3 := by
            intro k dk hk
            have hk_ge : (expandTokens t1).length ≤ k.1 := by
              by_contra hlt; have hlt' : k.1 < (expandTokens t1).length := by omega
              have hg : W[k] = (expandTokens t1)[k.1] := by
                refine (hgetEq hexp k.1 k.2 (by rw [← hexp]; exact k.2)).trans ?_
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt']
              rw [hg] at hk; exact (labelCount_eq_zero_iff l _).mp ht1 ⟨k.1, hlt'⟩ dk hk
            have hk_lt : k.1 < (expandTokens t1).length + 3 := by
              by_contra hge
              have hk2 : k.1 - ((expandTokens t1).length + 3) < (expandTokens t2).length := by
                have hkW : k.1 < (expandTokens ts).length := k.2; rw [hexp] at hkW; simp at hkW; omega
              have hg : W[k] = (expandTokens t2)[k.1 - ((expandTokens t1).length + 3)]'hk2 := by
                refine (hgetEq hexp k.1 k.2 (by rw [← hexp]; exact k.2)).trans ?_
                rw [List.getElem_append_right (by simp; omega)]; congr 1; simp
              rw [hg] at hk; exact (labelCount_eq_zero_iff l _).mp ht2 ⟨_, hk2⟩ dk hk
            exact ⟨hk_ge, hk_lt⟩
          have hi_rng := hin i d₁ hi
          have hj_rng := hin j d₂ hj
          have htp_eq : ∀ k, (expandTokens t1).length ≤ k → k < (expandTokens t1).length + 3 →
              tokProj ts k = (tokensEdges t1).length := by
            intro k hlo hhi
            have hle1 := tokProj_mono ts hlo
            have hle2 : tokProj ts k ≤ tokProj ts ((expandTokens t1).length + 3) := tokProj_mono ts (by omega)
            have hstart : tokProj ts (expandTokens t1).length = (tokensEdges t1).length := by
              rw [hts]; simpa [List.append_assoc] using tokProj_append_len t1 (.cuff l fi di :: t2)
            have hend : tokProj ts ((expandTokens t1).length + 3) = (tokensEdges t1).length := by
              have hts' : ts = (t1 ++ [.cuff l fi di]) ++ t2 := hts
              have hlen' : (expandTokens (t1 ++ [.cuff l fi di])).length = (expandTokens t1).length + 3 := by
                rw [expandTokens_append]; simp [expandTokens, expandToken]
              have hte' : (tokensEdges (t1 ++ [.cuff l fi di])).length = (tokensEdges t1).length := by
                rw [tokensEdges_append]; simp [tokensEdges]
              rw [← hlen', ← hte', hts']; exact tokProj_append_len _ _
            omega
          exact (htp_eq i.1 hi_rng.1 hi_rng.2).trans (htp_eq j.1 hj_rng.1 hj_rng.2).symm
        have hpi_i : π (cNext hT i) = π i := by ext; rw [hpi_next, ← hii]
        have hpi_j : π (cNext hT j) = π j := by ext; rw [hpi_next, ← hjj]
        have hpi_ij : π i = π j := by ext; dsimp [π]; rw [hsame]
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 : π (edgeSrc hT i d₁) = π i := by cases d₁; exact hpi_i; rfl
          have h2 : π (edgeSrc hT j d₂) = π j := by cases d₂; exact hpi_j; rfl
          rw [h1, h2, hpi_ij]; exact Relation.EqvGen.refl _
        · have h1 : π (edgeDst hT i d₁) = π i := by cases d₁; rfl; exact hpi_i
          have h2 : π (edgeDst hT j d₂) = π j := by cases d₂; rfl; exact hpi_j
          rw [h1, h2, hpi_ij]; exact Relation.EqvGen.refl _
  have h0all : ∀ q : Fin P.length, VertEq P hP ⟨0, hP⟩ q := by
    intro q
    obtain ⟨t1, t2, hts, hlen1, hlt1⟩ := split_tokens_at_edge ts q.1 q.2
    have h0q := hmap ⟨0, hT⟩ ⟨(expandTokens t1).length % W.length, Nat.mod_lt _ hT⟩ (hbd t1 t2 hts)
    have hpi0 : π ⟨0, hT⟩ = ⟨0, hP⟩ := by ext; dsimp [π]; rw [tokProj_zero, Nat.zero_mod]
    have hpi1 : π ⟨(expandTokens t1).length % W.length, Nat.mod_lt _ hT⟩ = q := by
      ext; dsimp [π]; rw [Nat.mod_eq_of_lt hlt1, hts, tokProj_append_len, hlen1, Nat.mod_eq_of_lt q.2]
    rw [hpi0, hpi1] at h0q; exact h0q
  exact ⟨hpure, fun u v => (h0all u).symm.trans (h0all v)⟩

/- Piece 5.4: 2-Coloring Linking Lemma -/

private lemma exists_linking_label {a : ℕ} {d : Bool} {X Y : List PolyEdge}
    (hP : 0 < ([PolyEdge.pair a d] ++ X ++ [PolyEdge.pair a (!d)] ++ Y).length)
    (hOV : OneVert ([PolyEdge.pair a d] ++ X ++ [PolyEdge.pair a (!d)] ++ Y) hP)
    (haX : labelCount a X = 0) (haY : labelCount a Y = 0) :
    ∃ l, 1 ≤ labelCount l X ∧ 1 ≤ labelCount l Y := by
  let P := [PolyEdge.pair a d] ++ X ++ [PolyEdge.pair a (!d)] ++ Y
  have hPlen : P.length = 1 + X.length + 1 + Y.length := by simp [P]; omega
  have hPl : ([PolyEdge.pair a d] ++ X ++ [PolyEdge.pair a (!d)] ++ Y).length = 1 + X.length + 1 + Y.length := hPlen
  by_contra hnone
  push Not at hnone
  let col : Fin P.length → Bool := fun k => decide (1 ≤ k.1 ∧ k.1 ≤ X.length + 1)
  have hget : ∀ i : Fin P.length, P[i] =
      if h0 : i.1 = 0 then .pair a d
      else if h1 : i.1 < 1 + X.length then X[i.1 - 1]'(by omega)
      else if h2 : i.1 = 1 + X.length then .pair a (!d)
      else Y[i.1 - (1 + X.length + 1)]'(by have := i.2; omega) := by
    intro i; have hi := i.2
    split_ifs with h0 h1 h2
    · change (PolyEdge.pair a d :: (X ++ [.pair a (!d)] ++ Y))[i.1] = _; simp [h0]
    · change ([.pair a d] ++ X ++ [.pair a (!d)] ++ Y)[i.1] = _
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]; rfl
    · change ([.pair a d] ++ X ++ [.pair a (!d)] ++ Y)[i.1] = _
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp [h2]
    · change ([.pair a d] ++ X ++ [.pair a (!d)] ++ Y)[i.1] = _
      rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
  have hstep : ∀ u v, CornerAdj P hP u v → col u = col v := by
    rintro u v ⟨i, j, l, d₁, d₂, hij, hi, hj, huv⟩
    by_cases hla : l = a
    · subst hla
      have hi_eq : (i.1 = 0 ∧ d₁ = d) ∨ (i.1 = 1 + X.length ∧ d₁ = !d) := by
        rw [hget i] at hi; split_ifs at hi with h0 h1 h2
        · injection hi with _ hd; exact Or.inl ⟨h0, hd.symm⟩
        · exact ((labelCount_eq_zero_iff l X).mp haX ⟨i.1 - 1, by omega⟩ d₁ hi).elim
        · injection hi with _ hd; exact Or.inr ⟨h2, hd.symm⟩
        · exact ((labelCount_eq_zero_iff l Y).mp haY ⟨_, by have := i.2; omega⟩ d₁ hi).elim
      have hj_eq : (j.1 = 0 ∧ d₂ = d) ∨ (j.1 = 1 + X.length ∧ d₂ = !d) := by
        rw [hget j] at hj; split_ifs at hj with h0 h1 h2
        · injection hj with _ hd; exact Or.inl ⟨h0, hd.symm⟩
        · exact ((labelCount_eq_zero_iff l X).mp haX ⟨j.1 - 1, by omega⟩ d₂ hj).elim
        · injection hj with _ hd; exact Or.inr ⟨h2, hd.symm⟩
        · exact ((labelCount_eq_zero_iff l Y).mp haY ⟨_, by have := j.2; omega⟩ d₂ hj).elim
      have hc0 : col ⟨0, hP⟩ = false := by dsimp [col]; simp
      have hc1 : col ⟨1, by omega⟩ = true := by dsimp [col]; simp
      have hcX : col ⟨1 + X.length, by omega⟩ = true := by dsimp [col]; simp; omega
      have hcXn : col (cNext hP ⟨1 + X.length, by omega⟩) = false := by
        dsimp [col]; rw [cNext_val]
        by_cases hlt : 1 + X.length + 1 < P.length
        · rw [if_pos hlt]; simp
        · rw [if_neg hlt]; simp
      have hcol_at : ∀ (k : Fin P.length) (dk : Bool), (k.1 = 0 ∧ dk = d) ∨ (k.1 = 1 + X.length ∧ dk = !d) →
          col (edgeSrc hP k dk) = (!d) ∧ col (edgeDst hP k dk) = d := by
        intro k dk hk
        rcases hk with ⟨hk0, hdk⟩ | ⟨hkX, hdk⟩
        · have hk_eq : k = ⟨0, hP⟩ := Fin.ext hk0
          have hkn : cNext hP k = ⟨1, by omega⟩ := by ext; rw [cNext_val, hk0, if_pos (by omega)]
          rw [hdk]; cases d
          · exact ⟨by simp [edgeSrc, hkn, hc1], by rw [edgeDst, if_neg Bool.false_ne_true, hk_eq]; exact hc0⟩
          · exact ⟨by rw [edgeSrc, if_pos rfl, hk_eq]; exact hc0, by simp [edgeDst, hkn, hc1]⟩
        · have hk_eq : k = ⟨1 + X.length, by omega⟩ := Fin.ext hkX
          rw [hdk]; cases d <;> simp [edgeSrc, edgeDst, hk_eq, hcX, hcXn]
      have hci := hcol_at i d₁ hi_eq
      have hcj := hcol_at j d₂ hj_eq
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hci.1.trans hcj.1.symm
      · exact hci.2.trans hcj.2.symm
    · have hin : ∀ (k : Fin P.length) (dk : Bool), P[k] = .pair l dk →
          (1 ≤ k.1 ∧ k.1 < 1 + X.length ∧ 1 ≤ labelCount l X) ∨
          (1 + X.length + 1 ≤ k.1 ∧ 1 ≤ labelCount l Y) := by
        intro k dk hk
        rw [hget k] at hk; split_ifs at hk with h0 h1 h2
        · injection hk with hl _; exact (hla hl.symm).elim
        · left; exact ⟨by omega, h1, List.countP_pos_iff.mpr ⟨X[k.1 - 1]'(by omega), List.getElem_mem (by omega), by rw [hk]; simp [hasLabel]⟩⟩
        · injection hk with hl _; exact (hla hl.symm).elim
        · right; exact ⟨by omega, List.countP_pos_iff.mpr ⟨Y[k.1 - (1 + X.length + 1)]'(by have := k.2; omega), List.getElem_mem (by have := k.2; omega), by rw [hk]; simp [hasLabel]⟩⟩
      have hX_col : ∀ (k : Fin P.length) (dk : Bool), 1 ≤ k.1 → k.1 < 1 + X.length →
          col (edgeSrc hP k dk) = true ∧ col (edgeDst hP k dk) = true := by
        intro k dk h1 h2
        have hcA : col k = true := by dsimp [col]; simp; omega
        have hcB : col (cNext hP k) = true := by dsimp [col]; rw [cNext_val, if_pos (by omega)]; simp; omega
        cases dk <;> simp [edgeSrc, edgeDst, hcA, hcB]
      have hY_col : ∀ (k : Fin P.length) (dk : Bool), 1 + X.length + 1 ≤ k.1 →
          col (edgeSrc hP k dk) = false ∧ col (edgeDst hP k dk) = false := by
        intro k dk h1
        have hcA : col k = false := by dsimp [col]; simp; omega
        have hcB : col (cNext hP k) = false := by
          dsimp [col]; rw [cNext_val]
          by_cases hlt : k.1 + 1 < P.length
          · rw [if_pos hlt]; simp; omega
          · rw [if_neg hlt]; simp
        cases dk <;> simp [edgeSrc, edgeDst, hcA, hcB]
      rcases hin i d₁ hi with ⟨hi1, hi2, hX⟩ | ⟨hi1, hY⟩ <;>
        rcases hin j d₂ hj with ⟨hj1, hj2, hX'⟩ | ⟨hj1, hY'⟩
      · have hci := hX_col i d₁ hi1 hi2; have hcj := hX_col j d₂ hj1 hj2
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hci.1.trans hcj.1.symm; exact hci.2.trans hcj.2.symm
      · have := hnone l hX; omega
      · have := hnone l hX'; omega
      · have hci := hY_col i d₁ hi1; have hcj := hY_col j d₂ hj1
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hci.1.trans hcj.1.symm; exact hci.2.trans hcj.2.symm
  have hinv : ∀ u v, VertEq P hP u v → col u = col v := by
    intro u v h; induction h with
    | rel _ _ hr => exact hstep _ _ hr
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have h01 := hinv ⟨0, hP⟩ ⟨1, by omega⟩ (hOV ⟨0, hP⟩ ⟨1, by omega⟩)
  dsimp [col] at h01; simp at h01

/- Piece 5.5: Unified Item induction (gather all crosscaps and handles) -/

private inductive Item : Type
  | cc (x : ℕ) (d : Bool)
  | hd (a b : ℕ)
  | raw (l : ℕ) (d : Bool)

private def expandItem : Item → List PolyEdge
  | .cc x d => [.pair x d, .pair x d]
  | .hd a b => [.pair a true, .pair b true, .pair a false, .pair b false]
  | .raw l d => [.pair l d]

private def expandItems (its : List Item) : List PolyEdge := its.flatMap expandItem

private def revItem : Item → Item
  | .cc x d => .cc x (!d)
  | .hd a b => .hd b a
  | .raw l d => .raw l (!d)

private def rawCount (its : List Item) : ℕ :=
  (its.filter fun | .raw _ _ => true | _ => false).length

private lemma expandItems_append (a b : List Item) :
    expandItems (a ++ b) = expandItems a ++ expandItems b := List.flatMap_append

private lemma revWord_expandItems : ∀ its : List Item,
    revWord (expandItems its) = expandItems (its.reverse.map revItem)
  | [] => rfl
  | it :: rest => by
    have h1 : revWord (expandItem it) = expandItem (revItem it) := by
      cases it <;> rfl
    simp only [expandItems, List.flatMap_cons, List.reverse_cons, List.map_append, List.map_singleton,
      List.flatMap_append, revWord_append, h1]
    rw [show rest.flatMap expandItem = expandItems rest from rfl, revWord_expandItems rest]
    simp [expandItems]

private lemma rawCount_append (a b : List Item) : rawCount (a ++ b) = rawCount a + rawCount b := by
  simp [rawCount, List.filter_append]

private lemma rawCount_rev (its : List Item) : rawCount (its.reverse.map revItem) = rawCount its := by
  induction its with
  | nil => rfl
  | cons it rest ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, rawCount_append, ih]
    cases it <;> simp [rawCount, revItem, Nat.add_comm]

private lemma pureValid_rotate {U V : List PolyEdge} (h : PureValid (U ++ V)) : PureValid (V ++ U) :=
  ⟨fun e he => h.1 e (by simp at he ⊢; exact he.symm),
   fun l => by have := h.2 l; rw [labelCount_append] at this ⊢; omega⟩

private lemma oneVert_rotate {U V : List PolyEdge} (h1 : 0 < (U ++ V).length) (h2 : 0 < (V ++ U).length)
    (hOV : OneVert (U ++ V) h1) : OneVert (V ++ U) h2 := by
  intro u v
  have h := (vertEq_rotate_iff U V h1 h2 ((rotEquiv U V).symm u) ((rotEquiv U V).symm v)).mp (hOV _ _)
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

private lemma oneVert_eq {W₁ W₂ : List PolyEdge} (heq : W₁ = W₂)
    {h1 : 0 < W₁.length} {h2 : 0 < W₂.length} (h : OneVert W₁ h1) : OneVert W₂ h2 := by
  subst heq; exact h

private lemma pureValid_cutPaste_opp {U₁ U₂ V₁ V₂ : List PolyEdge} {l c : ℕ} {d : Bool}
    (h : PureValid ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l (!d)] ++ V₂)))
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0)
    (hc_U₁ : labelCount c U₁ = 0) (hc_U₂ : labelCount c U₂ = 0)
    (hc_V₁ : labelCount c V₁ = 0) (hc_V₂ : labelCount c V₂ = 0) (hcl : c ≠ l) :
    PureValid (U₂ ++ [.pair c false] ++ U₁ ++ V₂ ++ [.pair c true] ++ V₁) := by
  refine ⟨fun e he => ?_, fun q => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at he
    rcases he with ((((h1 | rfl) | h1) | h1) | rfl) | h1
    · exact h.1 e (by simp [h1])
    · rfl
    · exact h.1 e (by simp [h1])
    · exact h.1 e (by simp [h1])
    · rfl
    · exact h.1 e (by simp [h1])
  · have hV : ValidWord ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l (!d)] ++ V₂)) := ⟨by simp; omega, h.2⟩
    exact (validWord_cutPaste_opp hV hl_U₁ hl_U₂ hl_V₁ hl_V₂ hc_U₁ hc_U₂ hc_V₁ hc_V₂ hcl).2 q

private lemma pureValid_cutPaste_same {U₁ U₂ V₁ V₂ : List PolyEdge} {l c : ℕ} {d : Bool}
    (h : PureValid ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l d] ++ V₂)))
    (hl_U₁ : labelCount l U₁ = 0) (hl_U₂ : labelCount l U₂ = 0)
    (hl_V₁ : labelCount l V₁ = 0) (hl_V₂ : labelCount l V₂ = 0)
    (hc_U₁ : labelCount c U₁ = 0) (hc_U₂ : labelCount c U₂ = 0)
    (hc_V₁ : labelCount c V₁ = 0) (hc_V₂ : labelCount c V₂ = 0) (hcl : c ≠ l) :
    PureValid (U₂ ++ [.pair c false] ++ U₁ ++ revWord V₁ ++ [.pair c false] ++ revWord V₂) := by
  refine ⟨fun e he => ?_, fun q => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at he
    rcases he with ((((h1 | rfl) | h1) | h1) | rfl) | h1
    · exact h.1 e (by simp [h1])
    · rfl
    · exact h.1 e (by simp [h1])
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h1
      rw [isFree_flipEdge]; exact h.1 e' (by simp [List.mem_reverse.mp he'])
    · rfl
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h1
      rw [isFree_flipEdge]; exact h.1 e' (by simp [List.mem_reverse.mp he'])
  · have hV : ValidWord ((U₁ ++ [.pair l d] ++ U₂) ++ (V₁ ++ [.pair l d] ++ V₂)) := ⟨by simp; omega, h.2⟩
    exact (validWord_cutPaste_same hV hl_U₁ hl_U₂ hl_V₁ hl_V₂ hc_U₁ hc_U₂ hc_V₁ hc_V₂ hcl).2 q

private lemma split_items_at_label_one {l : ℕ} {its : List Item}
    (hhd : ∀ a b, Item.hd a b ∈ its → a ≠ b) (h1 : labelCount l (expandItems its) = 1) :
    ∃ (X Y : List Item) (d : Bool), its = X ++ [.raw l d] ++ Y ∧
      labelCount l (expandItems X) = 0 ∧ labelCount l (expandItems Y) = 0 := by
  induction its with
  | nil => simp [expandItems, labelCount] at h1
  | cons it rest ih =>
    have hcons : labelCount l (expandItem it) + labelCount l (expandItems rest) = 1 := by
      have : expandItems (it :: rest) = expandItem it ++ expandItems rest := rfl
      rw [this, labelCount_append] at h1; exact h1
    cases it with
    | cc x d =>
      have h0 : labelCount l (expandItem (.cc x d)) = 0 := by
        by_cases hx : x = l
        · subst hx
          have : labelCount x (expandItem (.cc x d)) = 2 := by simp [expandItem, labelCount, hasLabel]
          omega
        · simp [expandItem, labelCount, hasLabel, hx]
      obtain ⟨X, Y, d', hr, hX, hY⟩ := ih (fun a b h => hhd a b (List.mem_cons_of_mem _ h)) (by omega)
      refine ⟨.cc x d :: X, Y, d', by simp [hr], ?_, hY⟩
      change labelCount l (expandItem (.cc x d) ++ expandItems X) = 0; rw [labelCount_append, h0, hX]
    | hd a b =>
      have hab : a ≠ b := hhd a b List.mem_cons_self
      have h0 : labelCount l (expandItem (.hd a b)) = 0 := by
        by_cases ha : a = l
        · subst ha
          have : labelCount a (expandItem (.hd a b)) = 2 := by simp [expandItem, labelCount, hasLabel, hab.symm]
          omega
        · by_cases hb : b = l
          · subst hb
            have : labelCount b (expandItem (.hd a b)) = 2 := by simp [expandItem, labelCount, hasLabel, hab]
            omega
          · simp [expandItem, labelCount, hasLabel, ha, hb]
      obtain ⟨X, Y, d', hr, hX, hY⟩ := ih (fun a' b' h => hhd a' b' (List.mem_cons_of_mem _ h)) (by omega)
      refine ⟨.hd a b :: X, Y, d', by simp [hr], ?_, hY⟩
      change labelCount l (expandItem (.hd a b) ++ expandItems X) = 0; rw [labelCount_append, h0, hX]
    | raw l' d =>
      by_cases hl : l' = l
      · subst hl
        have h1' : labelCount l' (expandItem (.raw l' d)) = 1 := by simp [expandItem, labelCount, hasLabel]
        exact ⟨[], rest, d, rfl, rfl, by omega⟩
      · have h0 : labelCount l (expandItem (.raw l' d)) = 0 := by simp [expandItem, labelCount, hasLabel, hl]
        obtain ⟨X, Y, d', hr, hX, hY⟩ := ih (fun a b h => hhd a b (List.mem_cons_of_mem _ h)) (by omega)
        refine ⟨.raw l' d :: X, Y, d', by simp [hr], ?_, hY⟩
        change labelCount l (expandItem (.raw l' d) ++ expandItems X) = 0; rw [labelCount_append, h0, hX]

private lemma items_normalize [PolyMoveEnv] {W : List PolyEdge} {n : ℕ} :
    ∀ (r : ℕ) (its : List Item), rawCount its = r →
      HasCuffs W (expandItems its) n → PureValid (expandItems its) →
      (∃ hP : 0 < (expandItems its).length, OneVert (expandItems its) hP) →
      (∀ a b, Item.hd a b ∈ its → a ≠ b) →
      ∃ its' : List Item, rawCount its' = 0 ∧ its' ≠ [] ∧
        HasCuffs W (expandItems its') n ∧ PureValid (expandItems its') ∧
        (∀ a b, Item.hd a b ∈ its' → a ≠ b) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro its hr hHC hPV ⟨hP, hOV⟩ hhd
    by_cases hr0 : r = 0
    · refine ⟨its, hr.trans hr0, ?_, hHC, hPV, hhd⟩
      intro hnil; subst hnil; simp [expandItems] at hP
    · -- Gather-same helper: given `[.raw l d] ++ X ++ [.raw l d] ++ Y`, reduce rawCount by 2
      have hgather_same : ∀ (l : ℕ) (d : Bool) (X Y : List Item),
          rawCount ([.raw l d] ++ X ++ [.raw l d] ++ Y) = r →
          HasCuffs W (expandItems ([.raw l d] ++ X ++ [.raw l d] ++ Y)) n →
          PureValid (expandItems ([.raw l d] ++ X ++ [.raw l d] ++ Y)) →
          (∃ hQ, OneVert (expandItems ([.raw l d] ++ X ++ [.raw l d] ++ Y)) hQ) →
          (∀ a b, Item.hd a b ∈ ([.raw l d] ++ X ++ [.raw l d] ++ Y) → a ≠ b) →
          labelCount l (expandItems X) = 0 → labelCount l (expandItems Y) = 0 →
          ∃ its' : List Item, rawCount its' = 0 ∧ its' ≠ [] ∧
            HasCuffs W (expandItems its') n ∧ PureValid (expandItems its') ∧
            (∀ a b, Item.hd a b ∈ its' → a ≠ b) := by
        intro l d X Y hr' hHC' hPV' ⟨hQ, hOV'⟩ hhd' hlX hlY
        have hW_eq : expandItems ([.raw l d] ++ X ++ [.raw l d] ++ Y) =
            ([] ++ [.pair l d] ++ expandItems X) ++ ([] ++ [.pair l d] ++ expandItems Y) := by
          simp [expandItems, expandItem]
        obtain ⟨c, _, hcX, _, hcY, hcl, hHC2⟩ :=
          hasCuffs_cutPaste_same (hW_eq ▸ hHC') rfl hlX rfl hlY
        let x : SameCtx :=
          { U₁ := [], U₂ := expandItems X, V₁ := [], V₂ := expandItems Y, l := l, c := c, d := d,
            hl_U₁ := rfl, hl_U₂ := hlX, hl_V₁ := rfl, hl_V₂ := hlY,
            hc_U₁ := rfl, hc_U₂ := hcX, hc_V₁ := rfl, hc_V₂ := hcY, hcl := hcl }
        have hOV2 : OneVert x.W' x.hW' := x.oneVert (oneVert_eq hW_eq hOV')
        have hPV2 : PureValid x.W' :=
          pureValid_cutPaste_same (hW_eq ▸ hPV') rfl hlX rfl hlY rfl hcX rfl hcY hcl
        let its2 := X ++ [.cc c false] ++ Y.reverse.map revItem
        have hW'_eq : x.W' = expandItems its2 := by
          dsimp only [SameCtx.W', x, its2]
          rw [revWord_expandItems, expandItems_append, expandItems_append]
          have hcc : expandItems [.cc c false] = [.pair c false, .pair c false] := rfl
          have hnil : revWord [] = [] := rfl
          rw [hcc, hnil]; simp [List.append_assoc]
        have hrc2 : rawCount its2 = r - 2 := by
          have hr_sum : rawCount ([.raw l d] ++ X ++ [.raw l d] ++ Y) = 2 + rawCount X + rawCount Y := by
            simp only [rawCount_append]
            have h1 : rawCount [.raw l d] = 1 := rfl; omega
          dsimp [its2]; simp only [rawCount_append]
          rw [rawCount_rev]; have hcc : rawCount [.cc c false] = 0 := rfl; omega
        have hhd2 : ∀ a b, Item.hd a b ∈ its2 → a ≠ b := by
          intro a b hm; simp only [its2, List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hm
          rcases hm with (hX | hcc) | ⟨it', hit', hrev⟩
          · exact hhd' a b (by simp [hX])
          · cases hcc
          · cases it' with
            | hd a' b' => simp [revItem] at hrev; rcases hrev with ⟨rfl, rfl⟩; exact (hhd' a' b' (by simp [hit'])).symm
            | cc _ _ => cases hrev
            | raw _ _ => cases hrev
        exact ih (rawCount its2) (by omega) its2 rfl (hW'_eq ▸ hHC2) (hW'_eq ▸ hPV2)
          ⟨hW'_eq ▸ x.hW', oneVert_eq hW'_eq hOV2⟩ hhd2
      -- Find a raw item in `its`
      have hex_raw : ∃ it ∈ its, (match it with | .raw _ _ => true | _ => false) = true :=
        list_mem_of_filter_pos (by rw [← rawCount]; omega)
      obtain ⟨it0, hm0, hraw0⟩ := hex_raw
      cases it0 with
      | cc _ _ => cases hraw0
      | hd _ _ => cases hraw0
      | raw a d =>
        obtain ⟨L₁, L₂, hits⟩ := list_split_mem hm0
        let its₁ := [.raw a d] ++ (L₂ ++ L₁)
        have hrot_eq : expandItems its = expandItems L₁ ++ expandItems ([.raw a d] ++ L₂) := by
          rw [hits]; simp [expandItems_append]
        have hrot_eq' : expandItems its₁ = expandItems ([.raw a d] ++ L₂) ++ expandItems L₁ := by
          change expandItems ([.raw a d] ++ (L₂ ++ L₁)) = expandItems ([.raw a d] ++ L₂) ++ expandItems L₁
          rw [expandItems_append, expandItems_append, expandItems_append, List.append_assoc]
        have hHC₁ : HasCuffs W (expandItems its₁) n := hrot_eq' ▸ hasCuffs_rotate (hrot_eq ▸ hHC)
        have hPV₁ : PureValid (expandItems its₁) := hrot_eq' ▸ pureValid_rotate (hrot_eq ▸ hPV)
        have hP₁ : 0 < (expandItems its₁).length := by
          have : (expandItems its₁).length = (expandItems its).length := by rw [hrot_eq, hrot_eq']; simp; omega
          omega
        have hOV₁ : OneVert (expandItems its₁) hP₁ :=
          oneVert_eq hrot_eq'.symm (oneVert_rotate (hrot_eq ▸ hP) (hrot_eq' ▸ hP₁) (oneVert_eq hrot_eq hOV))
        have hrc₁ : rawCount its₁ = r := by
          have h1 := hr; rw [hits] at h1; simp only [rawCount_append] at h1
          change rawCount ([.raw a d] ++ (L₂ ++ L₁)) = r
          rw [rawCount_append, rawCount_append]; omega
        have hhd₁ : ∀ u v, Item.hd u v ∈ its₁ → u ≠ v := by
          intro u v hm; apply hhd u v; rw [hits]
          simp only [its₁, List.mem_append, List.mem_singleton] at hm ⊢; tauto
        have hla_rest : labelCount a (expandItems (L₂ ++ L₁)) = 1 := by
          have h2 := hPV₁.2 a
          have hex : expandItems its₁ = [.pair a d] ++ expandItems (L₂ ++ L₁) := rfl
          rw [hex, labelCount_append] at h2
          have h1 : labelCount a [.pair a d] = 1 := by simp [labelCount, hasLabel]
          rcases h2 with h0 | h2' <;> omega
        obtain ⟨X, Y, d₂, hrest, haX, haY⟩ := split_items_at_label_one
          (fun u v hm => hhd₁ u v (by simp [its₁, hm])) hla_rest
        have hits₁_eq : its₁ = [.raw a d] ++ X ++ [.raw a d₂] ++ Y := by
          dsimp [its₁]; rw [hrest]
        by_cases hd : d₂ = d
        · rcases hd with rfl
          exact hgather_same a d₂ X Y (hits₁_eq ▸ hrc₁) (hits₁_eq ▸ hHC₁) (hits₁_eq ▸ hPV₁)
            ⟨hits₁_eq ▸ hP₁, oneVert_eq (congrArg expandItems hits₁_eq) hOV₁⟩ (hits₁_eq ▸ hhd₁) haX haY
        · have hd2 : d₂ = !d := by cases d <;> cases d₂ <;> simp at hd ⊢
          rcases hd2 with rfl
          have hex_a : expandItems its₁ = [.pair a d] ++ expandItems X ++ [.pair a (!d)] ++ expandItems Y := by
            have hr1 : ∀ u du, expandItems [.raw u du] = [.pair u du] := fun _ _ => rfl
            rw [hits₁_eq]; simp only [expandItems_append, hr1, List.append_assoc]
          have hPa : 0 < ([PolyEdge.pair a d] ++ expandItems X ++ [PolyEdge.pair a (!d)] ++ expandItems Y).length := hex_a ▸ hP₁
          obtain ⟨b, hbX, hbY⟩ := exists_linking_label hPa (oneVert_eq hex_a hOV₁) haX haY
          have hba : b ≠ a := fun h => by subst h; omega
          have hbXY : labelCount b (expandItems X) = 1 ∧ labelCount b (expandItems Y) = 1 := by
            have h2 := hPV₁.2 b; rw [hex_a] at h2; simp only [labelCount_append] at h2
            have h1 : labelCount b [.pair a d] = 0 := by simp [labelCount, hasLabel, hba.symm]
            have h2' : labelCount b [.pair a (!d)] = 0 := by simp [labelCount, hasLabel, hba.symm]
            rcases h2 with h0 | h2'' <;> omega
          obtain ⟨X₁, X₂, db₁, hX, hbX₁, hbX₂⟩ := split_items_at_label_one
            (fun u v hm => hhd₁ u v (by rw [hits₁_eq]; simp [hm])) hbXY.1
          obtain ⟨Y₁, Y₂, db₂, hY, hbY₁, hbY₂⟩ := split_items_at_label_one
            (fun u v hm => hhd₁ u v (by rw [hits₁_eq]; simp [hm])) hbXY.2
          have hits₁_full : its₁ = ([.raw a d] ++ X₁) ++ ([.raw b db₁] ++ X₂ ++ [.raw a (!d)] ++ Y₁ ++ [.raw b db₂] ++ Y₂) := by
            rw [hits₁_eq, hX, hY]; simp [List.append_assoc]
          by_cases hdb : db₂ = db₁
          · rcases hdb with rfl
            let Xb := X₂ ++ [.raw a (!d)] ++ Y₁
            let Yb := Y₂ ++ [.raw a d] ++ X₁
            let its_b := [.raw b db₂] ++ Xb ++ [.raw b db₂] ++ Yb
            have hlist : its_b =
                ([.raw b db₂] ++ X₂ ++ [.raw a (!d)] ++ Y₁ ++ [.raw b db₂] ++ Y₂) ++ ([.raw a d] ++ X₁) := by
              dsimp [its_b, Xb, Yb]; simp [List.append_assoc]
            have hrot1 : expandItems its₁ = expandItems ([.raw a d] ++ X₁) ++
                expandItems ([.raw b db₂] ++ X₂ ++ [.raw a (!d)] ++ Y₁ ++ [.raw b db₂] ++ Y₂) := by
              rw [hits₁_full, expandItems_append]
            have hrot2 : expandItems its_b =
                expandItems ([.raw b db₂] ++ X₂ ++ [.raw a (!d)] ++ Y₁ ++ [.raw b db₂] ++ Y₂) ++
                expandItems ([.raw a d] ++ X₁) := by
              rw [hlist, expandItems_append]
            have hPb : 0 < (expandItems its_b).length := by
              have : (expandItems its_b).length = (expandItems its₁).length := by rw [hrot1, hrot2]; simp; omega
              omega
            have hrc_b : rawCount its_b = r := by
              have h1 := hrc₁; rw [hits₁_full, rawCount_append] at h1
              rw [hlist, rawCount_append]; omega
            have hhd_b : ∀ u v, Item.hd u v ∈ its_b → u ≠ v := by
              intro u v hm; apply hhd₁ u v; rw [hits₁_full, List.mem_append]
              rw [hlist, List.mem_append] at hm; exact hm.symm
            have hb_a1 : labelCount b [.pair a d] = 0 := by simp [labelCount, hasLabel, hba.symm]
            have hb_a2 : labelCount b [.pair a (!d)] = 0 := by simp [labelCount, hasLabel, hba.symm]
            exact hgather_same b db₂ Xb Yb hrc_b
              (hrot2 ▸ hasCuffs_rotate (hrot1 ▸ hHC₁))
              (hrot2 ▸ pureValid_rotate (hrot1 ▸ hPV₁))
              ⟨hPb, oneVert_eq hrot2.symm (oneVert_rotate (hrot1 ▸ hP₁) (hrot2 ▸ hPb) (oneVert_eq hrot1 hOV₁))⟩
              hhd_b
              (by dsimp only [Xb]; simp only [expandItems_append, labelCount_append]; rw [hbX₂, hbY₁]; change 0 + labelCount b [.pair a (!d)] + 0 = 0; rw [hb_a2])
              (by dsimp only [Yb]; simp only [expandItems_append, labelCount_append]; rw [hbY₂, hbX₁]; change 0 + labelCount b [.pair a d] + 0 = 0; rw [hb_a1])
          · -- 3-cut OppCtx handle extraction!
            have hdb2 : db₂ = !db₁ := by cases db₁ <;> cases db₂ <;> simp at hdb ⊢
            rcases hdb2 with rfl
            -- Step 0: Rotate Y₂ to front
            let eX₁ := expandItems X₁; let eX₂ := expandItems X₂
            let eY₁ := expandItems Y₁; let eY₂ := expandItems Y₂
            have hP0_a : expandItems its₁ =
                ([.pair a d] ++ eX₁ ++ [.pair b db₁] ++ eX₂ ++ [.pair a (!d)] ++ eY₁ ++ [.pair b (!db₁)]) ++ eY₂ := by
              have hr1 : ∀ u du, expandItems [.raw u du] = [.pair u du] := fun _ _ => rfl
              rw [hits₁_full]; simp only [eX₁, eX₂, eY₁, eY₂, expandItems_append, hr1, List.append_assoc]
            let W0 := (eY₂ ++ [.pair a d] ++ (eX₁ ++ [.pair b db₁])) ++ (eX₂ ++ [.pair a (!d)] ++ (eY₁ ++ [.pair b (!db₁)]))
            have hP0_b : W0 = eY₂ ++ ([.pair a d] ++ eX₁ ++ [.pair b db₁] ++ eX₂ ++ [.pair a (!d)] ++ eY₁ ++ [.pair b (!db₁)]) := by
              simp [W0, List.append_assoc]
            have hHC0 : HasCuffs W W0 n := hP0_b ▸ hasCuffs_rotate (hP0_a ▸ hHC₁)
            have hPV0 : PureValid W0 := hP0_b ▸ pureValid_rotate (hP0_a ▸ hPV₁)
            have hP0_pos : 0 < W0.length := by simp [W0]
            have hOV0 : OneVert W0 hP0_pos :=
              oneVert_eq hP0_b.symm (oneVert_rotate (hP0_a ▸ hP₁) (hP0_b ▸ hP0_pos) (oneVert_eq hP0_a hOV₁))
            have ha_parts : labelCount a eX₁ = 0 ∧ labelCount a eX₂ = 0 ∧ labelCount a eY₁ = 0 ∧ labelCount a eY₂ = 0 := by
              rw [hX] at haX; rw [hY] at haY
              simp only [eX₁, eX₂, eY₁, eY₂]
              simp only [expandItems_append, labelCount_append] at haX haY
              exact ⟨by omega, by omega, by omega, by omega⟩
            have ha_b1 : labelCount a [.pair b db₁] = 0 := by simp [labelCount, hasLabel, hba]
            have ha_b2 : labelCount a [.pair b (!db₁)] = 0 := by simp [labelCount, hasLabel, hba]
            -- Cut 1 (OppCtx on a, fresh c)
            obtain ⟨c, hcY₂, hcX₁b, hcX₂, hcY₁b, hca, hHC_c1⟩ := hasCuffs_cutPaste_opp hHC0
              ha_parts.2.2.2 (by rw [labelCount_append, ha_parts.1, ha_b1])
              ha_parts.2.1 (by rw [labelCount_append, ha_parts.2.2.1, ha_b2])
            let ctx1 : OppCtx :=
              { U₁ := eY₂, U₂ := eX₁ ++ [.pair b db₁], V₁ := eX₂, V₂ := eY₁ ++ [.pair b (!db₁)],
                l := a, c := c, d := d,
                hl_U₁ := ha_parts.2.2.2, hl_U₂ := by rw [labelCount_append, ha_parts.1, ha_b1],
                hl_V₁ := ha_parts.2.1, hl_V₂ := by rw [labelCount_append, ha_parts.2.2.1, ha_b2],
                hc_U₁ := hcY₂, hc_U₂ := hcX₁b, hc_V₁ := hcX₂, hc_V₂ := hcY₁b, hcl := hca }
            have hOV_c1 : OneVert ctx1.W' ctx1.hW' := ctx1.oneVert hOV0
            have hPV_c1 : PureValid ctx1.W' := pureValid_cutPaste_opp hPV0
              ctx1.hl_U₁ ctx1.hl_U₂ ctx1.hl_V₁ ctx1.hl_V₂ ctx1.hc_U₁ ctx1.hc_U₂ ctx1.hc_V₁ ctx1.hc_V₂ ctx1.hcl
            have hcb : c ≠ b := by
              intro h; subst h; rw [labelCount_append] at hcX₁b
              have : labelCount c [.pair c db₁] = 1 := by simp [labelCount, hasLabel]
              omega
            have hcX₁ : labelCount c eX₁ = 0 := by rw [labelCount_append] at hcX₁b; omega
            have hcY₁ : labelCount c eY₁ = 0 := by rw [labelCount_append] at hcY₁b; omega
            -- Rotate eX₁ to end of ctx1.W'
            have hW1_a : ctx1.W' = eX₁ ++ ([.pair b db₁, .pair c false] ++ eY₂ ++ eY₁ ++ [.pair b (!db₁), .pair c true] ++ eX₂) := by
              simp [OppCtx.W', ctx1, List.append_assoc]
            let W1 := ([] ++ [.pair b db₁] ++ [.pair c false]) ++ ((eY₂ ++ eY₁) ++ [.pair b (!db₁)] ++ ([.pair c true] ++ eX₂ ++ eX₁))
            have hW1_b : W1 = ([.pair b db₁, .pair c false] ++ eY₂ ++ eY₁ ++ [.pair b (!db₁), .pair c true] ++ eX₂) ++ eX₁ := by
              simp [W1, List.append_assoc]
            have hHC1 : HasCuffs W W1 n := hW1_b ▸ hasCuffs_rotate (hW1_a ▸ hHC_c1)
            have hPV1 : PureValid W1 := hW1_b ▸ pureValid_rotate (hW1_a ▸ hPV_c1)
            have hW1_pos : 0 < W1.length := by simp [W1]
            have hOV1 : OneVert W1 hW1_pos :=
              oneVert_eq hW1_b.symm (oneVert_rotate (hW1_a ▸ ctx1.hW') (hW1_b ▸ hW1_pos) (oneVert_eq hW1_a hOV_c1))
            have hb_c1 : labelCount b [.pair c false] = 0 := by simp [labelCount, hasLabel, hcb]
            have hb_c2 : labelCount b [.pair c true] = 0 := by simp [labelCount, hasLabel, hcb]
            -- Cut 2 (OppCtx on b, fresh e)
            obtain ⟨e, _, hec1, heY, hec2X, heb, hHC_c2⟩ := hasCuffs_cutPaste_opp hHC1
              rfl hb_c1 (by rw [labelCount_append, hbY₂, hbY₁])
              (by simp only [labelCount_append]; rw [hb_c2, hbX₂, hbX₁])
            let ctx2 : OppCtx :=
              { U₁ := [], U₂ := [.pair c false], V₁ := eY₂ ++ eY₁, V₂ := [.pair c true] ++ eX₂ ++ eX₁,
                l := b, c := e, d := db₁,
                hl_U₁ := rfl, hl_U₂ := hb_c1, hl_V₁ := by rw [labelCount_append, hbY₂, hbY₁],
                hl_V₂ := by simp only [labelCount_append]; rw [hb_c2, hbX₂, hbX₁],
                hc_U₁ := rfl, hc_U₂ := hec1, hc_V₁ := heY, hc_V₂ := hec2X, hcl := heb }
            have hOV_c2 : OneVert ctx2.W' ctx2.hW' := ctx2.oneVert hOV1
            have hPV_c2 : PureValid ctx2.W' := pureValid_cutPaste_opp hPV1
              ctx2.hl_U₁ ctx2.hl_U₂ ctx2.hl_V₁ ctx2.hl_V₂ ctx2.hc_U₁ ctx2.hc_U₂ ctx2.hc_V₁ ctx2.hc_V₂ ctx2.hcl
            have hec : e ≠ c := by
              intro h; subst h
              have : labelCount e [.pair e false] = 1 := by simp [labelCount, hasLabel]
              omega
            have heX : labelCount e (eX₂ ++ eX₁) = 0 := by
              simp only [labelCount_append] at hec2X ⊢; omega
            -- Rotate eY₂ ++ eY₁ to front of ctx2.W'
            have hW2_a : ctx2.W' = ([.pair c false, .pair e false, .pair c true] ++ eX₂ ++ eX₁ ++ [.pair e true]) ++ (eY₂ ++ eY₁) := by
              simp [OppCtx.W', ctx2, List.append_assoc]
            let W2 := ((eY₂ ++ eY₁) ++ [.pair c false] ++ [.pair e false]) ++ ([] ++ [.pair c true] ++ (eX₂ ++ eX₁ ++ [.pair e true]))
            have hW2_b : W2 = (eY₂ ++ eY₁) ++ ([.pair c false, .pair e false, .pair c true] ++ eX₂ ++ eX₁ ++ [.pair e true]) := by
              simp [W2, List.append_assoc]
            have hHC2 : HasCuffs W W2 n := hW2_b ▸ hasCuffs_rotate (hW2_a ▸ hHC_c2)
            have hPV2 : PureValid W2 := hW2_b ▸ pureValid_rotate (hW2_a ▸ hPV_c2)
            have hW2_pos : 0 < W2.length := by simp [W2]
            have hOV2 : OneVert W2 hW2_pos :=
              oneVert_eq hW2_b.symm (oneVert_rotate (hW2_a ▸ ctx2.hW') (hW2_b ▸ hW2_pos) (oneVert_eq hW2_a hOV_c2))
            have hc_e1 : labelCount c [.pair e false] = 0 := by simp [labelCount, hasLabel, hec]
            have hc_e2 : labelCount c [.pair e true] = 0 := by simp [labelCount, hasLabel, hec]
            -- Cut 3 (OppCtx on c, fresh f)
            obtain ⟨f, hfY, hfe1, _, hfXe, hfc, hHC_c3⟩ := hasCuffs_cutPaste_opp hHC2
              (by rw [labelCount_append, hcY₂, hcY₁]) hc_e1 rfl
              (by simp only [labelCount_append]; rw [hcX₂, hcX₁, hc_e2])
            let ctx3 : OppCtx :=
              { U₁ := eY₂ ++ eY₁, U₂ := [.pair e false], V₁ := [], V₂ := eX₂ ++ eX₁ ++ [.pair e true],
                l := c, c := f, d := false,
                hl_U₁ := by rw [labelCount_append, hcY₂, hcY₁], hl_U₂ := hc_e1, hl_V₁ := rfl,
                hl_V₂ := by simp only [labelCount_append]; rw [hcX₂, hcX₁, hc_e2],
                hc_U₁ := hfY, hc_U₂ := hfe1, hc_V₁ := rfl, hc_V₂ := hfXe, hcl := hfc }
            have hOV_c3 : OneVert ctx3.W' ctx3.hW' := ctx3.oneVert hOV2
            have hPV_c3 : PureValid ctx3.W' := pureValid_cutPaste_opp hPV2
              ctx3.hl_U₁ ctx3.hl_U₂ ctx3.hl_V₁ ctx3.hl_V₂ ctx3.hc_U₁ ctx3.hc_U₂ ctx3.hc_V₁ ctx3.hc_V₂ ctx3.hcl
            have hef : e ≠ f := by
              intro h; subst h
              have : labelCount e [.pair e false] = 1 := by simp [labelCount, hasLabel]
              omega
            -- Rotate `[.pair e true, .pair f true]` to front → `[.hd e f] ++ Y₂ ++ Y₁ ++ X₂ ++ X₁`!
            let its3 := [.hd e f] ++ Y₂ ++ Y₁ ++ X₂ ++ X₁
            have hW3_a : ctx3.W' = ([.pair e false, .pair f false] ++ eY₂ ++ eY₁ ++ eX₂ ++ eX₁) ++ [.pair e true, .pair f true] := by
              simp [OppCtx.W', ctx3, List.append_assoc]
            have hW3_b : expandItems its3 = [.pair e true, .pair f true] ++ ([.pair e false, .pair f false] ++ eY₂ ++ eY₁ ++ eX₂ ++ eX₁) := by
              have hhd1 : expandItems [.hd e f] = [.pair e true, .pair f true, .pair e false, .pair f false] := rfl
              change expandItems ([.hd e f] ++ Y₂ ++ Y₁ ++ X₂ ++ X₁) = _
              simp only [eX₁, eX₂, eY₁, eY₂, expandItems_append, hhd1, List.append_assoc]; rfl
            have hP3 : 0 < (expandItems its3).length := by simp [its3, expandItems, expandItem]
            have hrc3 : rawCount its3 = r - 4 := by
              have h1 := hrc₁; rw [hits₁_full] at h1
              change rawCount ([.hd e f] ++ Y₂ ++ Y₁ ++ X₂ ++ X₁) = r - 4
              simp only [rawCount_append] at h1 ⊢
              have hr1 : ∀ l' d', rawCount [.raw l' d'] = 1 := fun _ _ => rfl
              have hhd0 : rawCount [.hd e f] = 0 := rfl
              simp only [hr1, hhd0] at h1 ⊢; omega
            have hhd3 : ∀ u v, Item.hd u v ∈ its3 → u ≠ v := by
              intro u v hm; simp only [its3, List.mem_append, List.mem_singleton] at hm
              rcases hm with (((h | h) | h) | h) | h
              · injection h with h1 h2; subst h1; subst h2; exact hef
              · exact hhd₁ u v (by rw [hits₁_full]; simp [h])
              · exact hhd₁ u v (by rw [hits₁_full]; simp [h])
              · exact hhd₁ u v (by rw [hits₁_full]; simp [h])
              · exact hhd₁ u v (by rw [hits₁_full]; simp [h])
            exact ih (rawCount its3) (by omega) its3 rfl
              (hW3_b ▸ hasCuffs_rotate (hW3_a ▸ hHC_c3))
              (hW3_b ▸ pureValid_rotate (hW3_a ▸ hPV_c3))
              ⟨hP3, oneVert_eq hW3_b.symm (oneVert_rotate (hW3_a ▸ ctx3.hW') (hW3_b ▸ hP3) (oneVert_eq hW3_a hOV_c3))⟩
              hhd3

/- Piece 5.6: Flip crosscaps, Dyck loop, and final canonical relabel -/

private def hdCount (its : List Item) : ℕ :=
  (its.filter fun | .hd _ _ => true | _ => false).length

private def ccCount (its : List Item) : ℕ :=
  (its.filter fun | .cc _ _ => true | _ => false).length

private lemma flip_all_cc [PolyMoveEnv] {W : List PolyEdge} {n : ℕ} :
    ∀ (its : List Item), rawCount its = 0 → its ≠ [] →
      HasCuffs W (expandItems its) n → PureValid (expandItems its) →
      (∀ a b, Item.hd a b ∈ its → a ≠ b) →
      ∃ its' : List Item, rawCount its' = 0 ∧ its' ≠ [] ∧
        (∀ x d, Item.cc x d ∈ its' → d = true) ∧
        HasCuffs W (expandItems its') n ∧ PureValid (expandItems its') ∧
        (∀ a b, Item.hd a b ∈ its' → a ≠ b) := by
  suffices h : ∀ (m : ℕ) (its : List Item), (its.filter fun | .cc _ false => true | _ => false).length = m →
      rawCount its = 0 → its ≠ [] →
      HasCuffs W (expandItems its) n → PureValid (expandItems its) →
      (∀ a b, Item.hd a b ∈ its → a ≠ b) →
      ∃ its' : List Item, rawCount its' = 0 ∧ its' ≠ [] ∧
        (∀ x d, Item.cc x d ∈ its' → d = true) ∧
        HasCuffs W (expandItems its') n ∧ PureValid (expandItems its') ∧
        (∀ a b, Item.hd a b ∈ its' → a ≠ b) by
    intro its hrc hne hHC hPV hhd; exact h _ its rfl hrc hne hHC hPV hhd
  intro m; induction m with
  | zero =>
    intro its hm hrc hne hHC hPV hhd
    refine ⟨its, hrc, hne, fun x d hmem => ?_, hHC, hPV, hhd⟩
    cases d
    · exfalso
      have : Item.cc x false ∈ its.filter (fun | .cc _ false => true | _ => false) :=
        List.mem_filter.mpr ⟨hmem, rfl⟩
      rw [List.length_eq_zero_iff.mp hm] at this; simp at this
    · rfl
  | succ m ih =>
    intro its hm hrc hne hHC hPV hhd
    have hpos : 0 < (its.filter fun | .cc _ false => true | _ => false).length := by omega
    obtain ⟨it0, hmem, hpred⟩ := list_mem_of_filter_pos hpos
    cases it0 with
    | hd _ _ => cases hpred
    | raw _ _ => cases hpred
    | cc x d =>
      cases d
      · obtain ⟨L₁, L₂, hits⟩ := list_split_mem hmem
        have hx_out : labelCount x (expandItems L₁) = 0 ∧ labelCount x (expandItems L₂) = 0 := by
          have h2 := hPV.2 x
          rw [hits, expandItems_append, expandItems_append] at h2
          simp only [labelCount_append] at h2
          have hcc : labelCount x (expandItems [.cc x false]) = 2 := by simp [expandItems, expandItem, labelCount, hasLabel]
          rcases h2 with h0 | h2' <;> omega
        let its' := L₁ ++ [.cc x true] ++ L₂
        have hfl : flipLabel x (expandItems its) = expandItems its' := by
          rw [hits]; dsimp [its']
          simp only [expandItems_append, flipLabel_append, flipLabel_eq_self hx_out.1, flipLabel_eq_self hx_out.2]
          simp [expandItems, expandItem, flipLabel, flipLabelEdge]
        have hPV' : PureValid (expandItems its') := by
          rw [← hfl]; refine ⟨fun e he => ?_, fun q => by rw [labelCount_flipLabel]; exact hPV.2 q⟩
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
          cases e' with
          | pair _ _ => dsimp [flipLabelEdge]; split_ifs <;> rfl
          | free id => have := hPV.1 _ he'; simp [isFree] at this
        have hm' : (its'.filter fun | .cc _ false => true | _ => false).length = m := by
          rw [hits] at hm; dsimp [its']
          simp only [List.filter_append, List.length_append] at hm ⊢
          have h1 : ([Item.cc x false].filter fun | .cc _ false => true | _ => false).length = 1 := rfl
          have h2 : ([Item.cc x true].filter fun | .cc _ false => true | _ => false).length = 0 := rfl
          omega
        have hrc' : rawCount its' = 0 := by
          rw [hits] at hrc; dsimp [its']; simp only [rawCount_append] at hrc ⊢
          have h1 : rawCount [.cc x false] = 0 := rfl; have h2 : rawCount [.cc x true] = 0 := rfl; omega
        have hhd' : ∀ a b, Item.hd a b ∈ its' → a ≠ b := by
          intro a b ha; apply hhd a b; rw [hits]
          simp only [its', List.mem_append, List.mem_singleton] at ha ⊢
          rcases ha with (h | h) | h; exact Or.inl (Or.inl h); cases h; exact Or.inr h
        exact ih its' hm' hrc' (by simp [its']) (hfl ▸ hasCuffs_flip x hHC) hPV' hhd'
      · cases hpred

private lemma rotate_cc_before_hd : ∀ (its : List Item),
    rawCount its = 0 → 0 < ccCount its → 0 < hdCount its →
    ∃ A B : List Item, ∃ x d a b, its = A ++ B ∧ B ++ A = .cc x d :: .hd a b :: (B ++ A).drop 2 := by
  intro its hrc hcc hhd
  -- First rotate a `.cc` to the front
  obtain ⟨it0, hm_in, hp_cc⟩ := list_mem_of_filter_pos hcc
  cases it0 with
  | hd _ _ => cases hp_cc
  | raw _ _ => cases hp_cc
  | cc x0 d0 =>
    obtain ⟨L₁, L₂, hits⟩ := list_split_mem hm_in
    -- Now in `R := .cc x0 d0 :: (L₂ ++ L₁)`, we start with `.cc` and contain a `.hd`.
    -- Induct on index of first `.hd` in `L₂ ++ L₁`!
    suffices haux : ∀ (k : ℕ) (x : ℕ) (d : Bool) (rest : List Item) (A0 B0 : List Item),
        its = A0 ++ B0 → B0 ++ A0 = .cc x d :: rest → rawCount (.cc x d :: rest) = 0 →
        (∃ P Q a b, rest = P ++ [.hd a b] ++ Q ∧ P.length = k) →
        ∃ A B : List Item, ∃ x' d' a b, its = A ++ B ∧ B ++ A = .cc x' d' :: .hd a b :: (B ++ A).drop 2 by
      have hhd_in : ∃ it ∈ L₂ ++ L₁, (match it with | .hd _ _ => true | _ => false) = true := by
        obtain ⟨it, hm', hp'⟩ := list_mem_of_filter_pos hhd
        rw [hits] at hm'; simp only [List.mem_append, List.mem_singleton] at hm'
        rcases hm' with (h1 | rfl) | h2
        · exact ⟨it, by simp [h1], hp'⟩
        · cases hp'
        · exact ⟨it, by simp [h2], hp'⟩
      obtain ⟨it_h, hm_h, hp_h⟩ := hhd_in
      cases it_h with
      | cc _ _ => cases hp_h
      | raw _ _ => cases hp_h
      | hd a b =>
        obtain ⟨P, Q, hPQ⟩ := list_split_mem hm_h
        exact haux P.length x0 d0 (L₂ ++ L₁) L₁ (.cc x0 d0 :: L₂) (by rw [hits]; simp)
          (by simp) (by rw [hits] at hrc; simp only [rawCount_append] at hrc; rw [show .cc x0 d0 :: (L₂ ++ L₁) = [.cc x0 d0] ++ L₂ ++ L₁ by simp]; simp only [rawCount_append]; omega)
          ⟨P, Q, a, b, hPQ, rfl⟩
    intro k; induction k with
    | zero =>
      intro x d rest A0 B0 hAB hBA _ ⟨P, Q, a, b, hPQ, hP0⟩
      have hPnil : P = [] := List.length_eq_zero_iff.mp hP0
      subst hPnil; simp at hPQ; subst hPQ
      exact ⟨A0, B0, x, d, a, b, hAB, by simp [hBA]⟩
    | succ k ih =>
      intro x d rest A0 B0 hAB hBA hrc' ⟨P, Q, a, b, hPQ, hPk⟩
      cases P with
      | nil => simp at hPk
      | cons p P' =>
        have hrest : rest = p :: (P' ++ [.hd a b] ++ Q) := by rw [hPQ]; simp
        cases p with
        | raw lr dr =>
          exfalso; rw [hrest] at hrc'
          have : 1 ≤ rawCount (.cc x d :: .raw lr dr :: (P' ++ [.hd a b] ++ Q)) := by simp [rawCount]
          omega
        | hd a' b' =>
          exact ⟨A0, B0, x, d, a', b', hAB, by simp [hBA, hrest]⟩
        | cc x' d' =>
          -- Rotate one step: move `.cc x d` from front of `B0 ++ A0` to back!
          cases B0 with
          | nil =>
            cases A0 with
            | nil => simp at hBA
            | cons z A0' =>
              simp at hBA; rcases hBA with ⟨rfl, rfl⟩
              exact ih x' d' (P' ++ [.hd a b] ++ Q ++ [.cc x d]) [.cc x d] A0' (by rw [hAB]; simp)
                (by rw [hrest]; simp [List.append_assoc])
                (by rw [hrest] at hrc'; have h1 : rawCount [.cc x d] = 0 := rfl; rw [show .cc x' d' :: (P' ++ [.hd a b] ++ Q ++ [.cc x d]) = ([.cc x' d'] ++ P' ++ [.hd a b] ++ Q) ++ [.cc x d] by simp [List.append_assoc], rawCount_append, h1]; simp [rawCount] at hrc' ⊢; simpa [rawCount] using hrc')
                ⟨P', Q ++ [.cc x d], a, b, by simp [List.append_assoc], by simp at hPk; omega⟩
          | cons z B0' =>
            simp at hBA; rcases hBA with ⟨rfl, hBA'⟩
            exact ih x' d' (P' ++ [.hd a b] ++ Q ++ [.cc x d]) (A0 ++ [.cc x d]) B0'
              (by rw [hAB]; simp [List.append_assoc])
              (by rw [← List.append_assoc, hBA', hrest]; simp [List.append_assoc])
              (by rw [hrest] at hrc'; have h1 : rawCount [.cc x d] = 0 := rfl; rw [show .cc x' d' :: (P' ++ [.hd a b] ++ Q ++ [.cc x d]) = ([.cc x' d'] ++ P' ++ [.hd a b] ++ Q) ++ [.cc x d] by simp [List.append_assoc], rawCount_append, h1]; simp [rawCount] at hrc' ⊢; simpa [rawCount] using hrc')
              ⟨P', Q ++ [.cc x d], a, b, by simp [List.append_assoc], by simp at hPk; omega⟩

private lemma dyck_loop [PolyMoveEnv] {W : List PolyEdge} {n : ℕ} :
    ∀ (h : ℕ) (its : List Item), hdCount its = h → rawCount its = 0 → its ≠ [] →
      (∀ x d, Item.cc x d ∈ its → d = true) →
      HasCuffs W (expandItems its) n → PureValid (expandItems its) →
      (∀ a b, Item.hd a b ∈ its → a ≠ b) →
      ∃ its' : List Item, rawCount its' = 0 ∧ its' ≠ [] ∧
        (ccCount its' = 0 ∨ hdCount its' = 0) ∧
        (∀ x d, Item.cc x d ∈ its' → d = true) ∧
        HasCuffs W (expandItems its') n ∧ PureValid (expandItems its') ∧
        (∀ a b, Item.hd a b ∈ its' → a ≠ b) := by
  intro h; induction h with
  | zero =>
    intro its hh hrc hne htr hHC hPV hhd
    exact ⟨its, hrc, hne, Or.inr hh, htr, hHC, hPV, hhd⟩
  | succ h ih =>
    intro its hh hrc hne htr hHC hPV hhd
    by_cases hcc0 : ccCount its = 0
    · exact ⟨its, hrc, hne, Or.inl hcc0, htr, hHC, hPV, hhd⟩
    · obtain ⟨A, B, x, d, a, b, hAB, hBA⟩ := rotate_cc_before_hd its hrc (by omega) (by omega)
      let tail := (B ++ A).drop 2
      have hBA' : B ++ A = .cc x d :: .hd a b :: tail := hBA
      have hd_true : d = true := htr x d (by
        rw [hAB]
        have hmemBA : Item.cc x d ∈ B ++ A := by rw [hBA']; simp
        simp only [List.mem_append] at hmemBA ⊢; exact hmemBA.symm)
      subst hd_true
      have hHC1 : HasCuffs W (expandItems (B ++ A)) n := by
        rw [expandItems_append]; exact hasCuffs_rotate (by rw [← expandItems_append, ← hAB]; exact hHC)
      have hPV1 : PureValid (expandItems (B ++ A)) := by
        rw [expandItems_append]; exact pureValid_rotate (by rw [← expandItems_append, ← hAB]; exact hPV)
      have hhd1 : ∀ u v, Item.hd u v ∈ B ++ A → u ≠ v := by
        intro u v hm; apply hhd u v; rw [hAB]; simp at hm ⊢; exact hm.symm
      have hab : a ≠ b := hhd1 a b (by rw [hBA']; simp)
      obtain ⟨cs, hcs_len, hVC, heq⟩ := hHC1
      let R := expandItems tail ++ expandCuffs cs
      have hexp : expandItems (B ++ A) ++ expandCuffs cs =
          [.pair x true, .pair x true, .pair a true, .pair b true, .pair a false, .pair b false] ++ R := by
        rw [hBA']; simp [R, expandItems, expandItem]
      have hxab_out : labelCount x R = 0 ∧ labelCount a R = 0 ∧ labelCount b R = 0 ∧ x ≠ a ∧ x ≠ b := by
        have h2x := hPV1.2 x; have h2a := hPV1.2 a; have h2b := hPV1.2 b
        have hBAe : expandItems (B ++ A) =
            [.pair x true, .pair x true] ++ [.pair a true, .pair b true, .pair a false, .pair b false] ++ expandItems tail := by
          rw [hBA']; simp [expandItems, expandItem]
        rw [hBAe] at h2x h2a h2b; simp only [labelCount_append] at h2x h2a h2b
        have hxx : labelCount x [.pair x true, .pair x true] = 2 := by simp [labelCount, hasLabel]
        have haa : labelCount a [.pair a true, .pair b true, .pair a false, .pair b false] = 2 := by
          simp [labelCount, hasLabel, hab.symm]
        have hbb : labelCount b [.pair a true, .pair b true, .pair a false, .pair b false] = 2 := by
          simp [labelCount, hasLabel, hab]
        have hxa : x ≠ a := by
          intro hEq; subst hEq
          have : labelCount x [.pair x true, .pair b true, .pair x false, .pair b false] = 2 := by
            simp [labelCount, hasLabel, hab.symm]
          rcases h2x with h0 | h2' <;> omega
        have hxb : x ≠ b := by
          intro hEq; subst hEq
          have : labelCount x [.pair a true, .pair x true, .pair a false, .pair x false] = 2 := by
            simp [labelCount, hasLabel, hab]
          rcases h2x with h0 | h2' <;> omega
        have hxc : labelCount x (expandCuffs cs) = 0 := labelCount_expandCuffs_eq_zero fun hm => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          have h0 := hVC.1 p hp; rw [hBAe] at h0; simp only [labelCount_append] at h0; omega
        have hac : labelCount a (expandCuffs cs) = 0 := labelCount_expandCuffs_eq_zero fun hm => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          have h0 := hVC.1 p hp; rw [hBAe] at h0; simp only [labelCount_append] at h0; omega
        have hbc : labelCount b (expandCuffs cs) = 0 := labelCount_expandCuffs_eq_zero fun hm => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          have h0 := hVC.1 p hp; rw [hBAe] at h0; simp only [labelCount_append] at h0; omega
        dsimp [R]; simp only [labelCount_append]
        have hxt : labelCount x (expandItems tail) = 0 := by rcases h2x with h0 | h2' <;> omega
        have hat : labelCount a (expandItems tail) = 0 := by rcases h2a with h0 | h2' <;> omega
        have hbt : labelCount b (expandItems tail) = 0 := by rcases h2b with h0 | h2' <;> omega
        exact ⟨by omega, by omega, by omega, hxa, hxb⟩
      obtain ⟨c₁, c₂, c₃, h12, h13, h23, hc1R, hc2R, hc3R, hdyck⟩ :=
        polyEquiv_dyck x a b R hxab_out.1 hxab_out.2.1 hxab_out.2.2.1 hxab_out.2.2.2.1 hxab_out.2.2.2.2 hab
      let its' := .cc c₁ true :: .cc c₂ true :: .cc c₃ true :: tail
      have hexp' : expandItems its' ++ expandCuffs cs =
          [.pair c₁ true, .pair c₁ true, .pair c₂ true, .pair c₂ true, .pair c₃ true, .pair c₃ true] ++ R := by
        simp [its', R, expandItems, expandItem]
      have hcR_split : labelCount c₁ (expandItems tail) = 0 ∧ labelCount c₂ (expandItems tail) = 0 ∧
          labelCount c₃ (expandItems tail) = 0 ∧
          labelCount c₁ (expandCuffs cs) = 0 ∧ labelCount c₂ (expandCuffs cs) = 0 ∧ labelCount c₃ (expandCuffs cs) = 0 := by
        dsimp [R] at hc1R hc2R hc3R; rw [labelCount_append] at hc1R hc2R hc3R
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      have hHC' : HasCuffs W (expandItems its') n := by
        refine ⟨cs, hcs_len, ⟨fun p hp => ?_, hVC.2⟩, polyEquiv_trans heq (hexp ▸ (hexp' ▸ hdyck))⟩
        have h0 := hVC.1 p hp
        have hBAe : expandItems (B ++ A) = [.pair x true, .pair x true, .pair a true, .pair b true, .pair a false, .pair b false] ++ expandItems tail := by
          rw [hBA']; simp [expandItems, expandItem]
        rw [hBAe, labelCount_append] at h0
        have hne1 : c₁ ≠ p.1 := fun h => by have := labelCount_expandCuffs_pos (List.mem_map.mpr ⟨p, hp, h.symm⟩); omega
        have hne2 : c₂ ≠ p.1 := fun h => by have := labelCount_expandCuffs_pos (List.mem_map.mpr ⟨p, hp, h.symm⟩); omega
        have hne3 : c₃ ≠ p.1 := fun h => by have := labelCount_expandCuffs_pos (List.mem_map.mpr ⟨p, hp, h.symm⟩); omega
        have h1 : expandItems its' = [.pair c₁ true, .pair c₁ true, .pair c₂ true, .pair c₂ true, .pair c₃ true, .pair c₃ true] ++ expandItems tail := by
          simp [its', expandItems, expandItem]
        rw [h1, labelCount_append]
        have : labelCount p.1 [.pair c₁ true, .pair c₁ true, .pair c₂ true, .pair c₂ true, .pair c₃ true, .pair c₃ true] = 0 := by
          simp [labelCount, hasLabel, hne1, hne2, hne3]
        omega
      have hPV' : PureValid (expandItems its') := by
        have h1 : expandItems its' = [.pair c₁ true, .pair c₁ true, .pair c₂ true, .pair c₂ true, .pair c₃ true, .pair c₃ true] ++ expandItems tail := by
          simp [its', expandItems, expandItem]
        have hBAe : expandItems (B ++ A) = [.pair x true, .pair x true, .pair a true, .pair b true, .pair a false, .pair b false] ++ expandItems tail := by
          rw [hBA']; simp [expandItems, expandItem]
        refine ⟨fun e he => ?_, fun q => ?_⟩
        · rw [h1, List.mem_append] at he; rcases he with h6 | ht
          · simp at h6; rcases h6 with rfl | rfl | rfl <;> rfl
          · exact hPV1.1 e (by rw [hBAe]; simp [ht])
        · rw [h1, labelCount_append]
          by_cases hq1 : q = c₁
          · subst hq1; right; rw [hcR_split.1]; simp [labelCount, hasLabel, h12.symm, h13.symm]
          · by_cases hq2 : q = c₂
            · subst hq2; right; rw [hcR_split.2.1]; simp [labelCount, hasLabel, h12, h23.symm]
            · by_cases hq3 : q = c₃
              · subst hq3; right; rw [hcR_split.2.2.1]; simp [labelCount, hasLabel, h13, h23]
              · have h60 : labelCount q [.pair c₁ true, .pair c₁ true, .pair c₂ true, .pair c₂ true, .pair c₃ true, .pair c₃ true] = 0 := by
                  simp [labelCount, hasLabel, Ne.symm hq1, Ne.symm hq2, Ne.symm hq3]
                rw [h60, Nat.zero_add]
                by_cases hqx : q = x
                · subst hqx; left; have := hxab_out.1; dsimp [R] at this; rw [labelCount_append] at this; omega
                · by_cases hqa : q = a
                  · subst hqa; left; have := hxab_out.2.1; dsimp [R] at this; rw [labelCount_append] at this; omega
                  · by_cases hqb : q = b
                    · subst hqb; left; have := hxab_out.2.2.1; dsimp [R] at this; rw [labelCount_append] at this; omega
                    · have h0 := hPV1.2 q; rw [hBAe, labelCount_append] at h0
                      have h6z : labelCount q [.pair x true, .pair x true, .pair a true, .pair b true, .pair a false, .pair b false] = 0 := by
                        simp [labelCount, hasLabel, Ne.symm hqx, Ne.symm hqa, Ne.symm hqb]
                      rw [h6z, Nat.zero_add] at h0; exact h0
      have hhd_eq : hdCount its' = h := by
        have h0 : hdCount (B ++ A) = h + 1 := by
          rw [← hh, hAB]; simp only [hdCount, List.filter_append, List.length_append]; omega
        rw [hBA'] at h0; dsimp [its']
        simp only [hdCount, List.filter_cons, List.length_cons, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; omega
      have hrc' : rawCount its' = 0 := by
        have h0 : rawCount (B ++ A) = 0 := by
          rw [← hrc, hAB]; simp only [rawCount_append]; omega
        rw [hBA'] at h0; dsimp [its']
        simp only [rawCount, List.filter_cons] at h0 ⊢; exact h0
      have htr' : ∀ u du, Item.cc u du ∈ its' → du = true := by
        intro u du hm; simp only [its', List.mem_cons] at hm
        rcases hm with h | h | h | hm'
        · injection h
        · injection h
        · injection h
        · exact htr u du (by
            rw [hAB]
            have hmemBA : Item.cc u du ∈ B ++ A := by rw [hBA']; simp [hm']
            simp only [List.mem_append] at hmemBA ⊢; exact hmemBA.symm)
      have hhd' : ∀ u v, Item.hd u v ∈ its' → u ≠ v := by
        intro u v hm; simp only [its', List.mem_cons] at hm
        rcases hm with h | h | h | hm'
        · cases h
        · cases h
        · cases h
        · exact hhd1 u v (by rw [hBA']; simp [hm'])
      exact ih its' hhd_eq hrc' (by simp [its']) htr' hHC' hPV' hhd'

private lemma relabel_cuffs_gen (f : ℕ → ℕ) :
    ∀ (k : ℕ) (L : List (ℕ × ℕ)),
      (∀ j (hj : j < L.length), f (L[j]'hj).1 = k + j) →
      L.flatMap (fun p => (cuffBlock p.1 p.2).map fun | .pair l d => .pair (f l) d | .free _ => .free 0) =
      (List.range L.length).flatMap (fun j => cuffBlock (k + j) 0) := by
  intro k L; induction L generalizing k with
  | nil => intro _; rfl
  | cons p rest ih =>
    intro hf
    have hf0 : f p.1 = k := by have h0 := hf 0 (by simp); simp at h0; exact h0
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have htail := ih (k + 1) (fun j hj => by
      have h1 := hf (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h1; omega)
    rw [htail]; congr 1
    · simp [cuffBlock, hf0]
    · congr 1; funext j; dsimp [Function.comp_def]; congr 1; omega

private lemma relabel_cuffs_only [PolyMoveEnv] {cs : List (ℕ × ℕ)} (hNd : (cs.map Prod.fst).Nodup) :
    PolyEquiv (expandCuffs cs) (canonWord true 0 cs.length) := by
  let labs := cs.map Prod.fst
  let f : ℕ → ℕ := fun l => labs.idxOf l
  have hinj : ∀ l₁ l₂, 1 ≤ labelCount l₁ (expandCuffs cs) → 1 ≤ labelCount l₂ (expandCuffs cs) → f l₁ = f l₂ → l₁ = l₂ := by
    intro l₁ l₂ h1 h2 hf
    have hm1 : l₁ ∈ labs := by by_contra hm; have := labelCount_expandCuffs_eq_zero hm; omega
    have hm2 : l₂ ∈ labs := by by_contra hm; have := labelCount_expandCuffs_eq_zero hm; omega
    have hlt1 : labs.idxOf l₁ < labs.length := List.idxOf_lt_length_iff.mpr hm1
    have hlt2 : labs.idxOf l₂ < labs.length := List.idxOf_lt_length_iff.mpr hm2
    have he1 : labs[labs.idxOf l₁]'hlt1 = l₁ := List.getElem_idxOf hlt1
    have he2 : labs[labs.idxOf l₂]'hlt2 = l₂ := List.getElem_idxOf hlt2
    rw [← he1, ← he2]; congr 1
  have hmap : ((expandCuffs cs).map fun | .pair l d => .pair (f l) d | .free _ => .free 0) = canonWord true 0 cs.length := by
    simp only [canonWord, ↓reduceIte, List.range_zero, List.flatMap_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    change (cs.flatMap fun p => cuffBlock p.1 p.2).map _ = _
    rw [List.map_flatMap]
    have h0 := relabel_cuffs_gen f 0 cs (fun j hj => by
      dsimp [f]
      have hj' : j < labs.length := by simp [labs, hj]
      have hget : labs[j]'hj' = (cs[j]'hj).1 := by simp [labs]
      rw [← hget, idxOf_get hNd hj']; omega)
    simpa using h0
  exact hmap ▸ polyEquiv_relabel (expandCuffs cs) f hinj

private lemma relabel_handles_cuffs [PolyMoveEnv] {its : List Item} {cs : List (ℕ × ℕ)}
    (hrc : rawCount its = 0) (hcc : ccCount its = 0)
    (hPV : PureValid (expandItems its)) (hhd : ∀ a b, Item.hd a b ∈ its → a ≠ b)
    (hVC : ValidCuffs (expandItems its) cs) :
    PolyEquiv (expandItems its ++ expandCuffs cs) (canonWord true its.length cs.length) := by
  let hdLabs : List ℕ := its.flatMap fun | .hd a b => [a, b] | _ => []
  let labs : List ℕ := hdLabs ++ cs.map Prod.fst
  have hall_hd : ∀ it ∈ its, ∃ a b, it = .hd a b := by
    intro it hm; cases it with
    | hd a b => exact ⟨a, b, rfl⟩
    | cc x d =>
      exfalso; have : Item.cc x d ∈ its.filter (fun | .cc _ _ => true | _ => false) := List.mem_filter.mpr ⟨hm, rfl⟩
      rw [List.length_eq_zero_iff.mp hcc] at this; simp at this
    | raw l d =>
      exfalso; have : Item.raw l d ∈ its.filter (fun | .raw _ _ => true | _ => false) := List.mem_filter.mpr ⟨hm, rfl⟩
      rw [List.length_eq_zero_iff.mp hrc] at this; simp at this
  have hhd_len_aux : ∀ L : List Item, (∀ it ∈ L, ∃ a b, it = .hd a b) →
      (L.flatMap fun | .hd a b => [a, b] | _ => []).length = 2 * L.length := by
    intro L hL; induction L with
    | nil => rfl
    | cons it r ih =>
      obtain ⟨a, b, rfl⟩ := hL it List.mem_cons_self
      have := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      simp [this]; omega
  have hhd_len : hdLabs.length = 2 * its.length := hhd_len_aux its hall_hd
  have hhd_lc : ∀ l, l ∈ hdLabs → labelCount l (expandItems its) = 2 := by
    intro l hm
    obtain ⟨it, hit, hml⟩ := List.mem_flatMap.mp hm
    obtain ⟨a, b, rfl⟩ := hall_hd it hit
    have hab := hhd a b hit
    obtain ⟨L₁, L₂, hits⟩ := list_split_mem hit
    rcases hPV.2 l with h0 | h2
    · exfalso
      rw [hits, expandItems_append, expandItems_append] at h0; simp only [labelCount_append] at h0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hml
      rcases hml with rfl | rfl
      · have : labelCount l (expandItems [.hd l b]) = 2 := by simp [expandItems, expandItem, labelCount, hasLabel, hab.symm]
        omega
      · have : labelCount l (expandItems [.hd a l]) = 2 := by simp [expandItems, expandItem, labelCount, hasLabel, hab]
        omega
    · exact h2
  have hhd_nd : hdLabs.Nodup := by
    have haux : ∀ L : List Item, (∀ it ∈ L, ∃ a b, it = .hd a b) → (∀ a b, Item.hd a b ∈ L → a ≠ b) →
        PureValid (expandItems L) → (L.flatMap fun | .hd a b => [a, b] | _ => []).Nodup := by
      intro L; induction L with
      | nil => intros; exact List.nodup_nil
      | cons it r ih =>
        intro hL hne hPVL
        obtain ⟨a, b, rfl⟩ := hL it List.mem_cons_self
        have hab := hne a b List.mem_cons_self
        have hPVr : PureValid (expandItems r) := by
          refine ⟨fun e he => hPVL.1 e (by change e ∈ expandItem (.hd a b) ++ expandItems r; simp [he]), fun q => ?_⟩
          have h2 := hPVL.2 q
          change labelCount q (expandItem (.hd a b) ++ expandItems r) = 0 ∨
            labelCount q (expandItem (.hd a b) ++ expandItems r) = 2 at h2
          simp only [labelCount_append] at h2
          by_cases hqa : q = a
          · subst hqa; left
            have : labelCount q (expandItem (.hd q b)) = 2 := by simp [expandItem, labelCount, hasLabel, hab.symm]
            rcases h2 with h0 | h2' <;> omega
          · by_cases hqb : q = b
            · subst hqb; left
              have : labelCount q (expandItem (.hd a q)) = 2 := by simp [expandItem, labelCount, hasLabel, hab]
              rcases h2 with h0 | h2' <;> omega
            · have : labelCount q (expandItem (.hd a b)) = 0 := by simp [expandItem, labelCount, hasLabel, Ne.symm hqa, Ne.symm hqb]
              rcases h2 with h0 | h2'
              · left; omega
              · right; omega
        have hr_nd := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (fun u v h => hne u v (List.mem_cons_of_mem _ h)) hPVr
        have hnot_r : ∀ l, labelCount l (expandItems r) = 0 → l ∉ r.flatMap (fun | .hd u v => [u, v] | _ => []) := by
          intro l hl0 hm; obtain ⟨it', hit', hml'⟩ := List.mem_flatMap.mp hm
          obtain ⟨u, v, rfl⟩ := hL it' (List.mem_cons_of_mem _ hit')
          obtain ⟨r1, r2, hr⟩ := list_split_mem hit'
          rw [hr, expandItems_append, expandItems_append] at hl0; simp only [labelCount_append] at hl0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hml'
          rcases hml' with rfl | rfl
          · have : 1 ≤ labelCount l (expandItems [.hd l v]) := by simp [expandItems, expandItem, labelCount, hasLabel]
            omega
          · have : 1 ≤ labelCount l (expandItems [.hd u l]) := by simp [expandItems, expandItem, labelCount, hasLabel]
            omega
        have ha0 : labelCount a (expandItems r) = 0 := by
          have h2 := hPVL.2 a
          change labelCount a (expandItem (.hd a b) ++ expandItems r) = 0 ∨
            labelCount a (expandItem (.hd a b) ++ expandItems r) = 2 at h2
          simp only [labelCount_append] at h2
          have : labelCount a (expandItem (.hd a b)) = 2 := by simp [expandItem, labelCount, hasLabel, hab.symm]
          rcases h2 with h0 | h2' <;> omega
        have hb0 : labelCount b (expandItems r) = 0 := by
          have h2 := hPVL.2 b
          change labelCount b (expandItem (.hd a b) ++ expandItems r) = 0 ∨
            labelCount b (expandItem (.hd a b) ++ expandItems r) = 2 at h2
          simp only [labelCount_append] at h2
          have : labelCount b (expandItem (.hd a b)) = 2 := by simp [expandItem, labelCount, hasLabel, hab]
          rcases h2 with h0 | h2' <;> omega
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hab, hnot_r a ha0⟩, hnot_r b hb0, hr_nd⟩
    exact haux its hall_hd hhd hPV
  have hNd : labs.Nodup := List.nodup_append.mpr ⟨hhd_nd, hVC.2, fun l hl1 _ hl2 hEq => by
    subst hEq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl2
    have h0 := hVC.1 p hp; have h2 := hhd_lc p.1 hl1; omega⟩
  let f : ℕ → ℕ := fun l => labs.idxOf l
  have hmem_of_lc : ∀ l, 1 ≤ labelCount l (expandItems its ++ expandCuffs cs) → l ∈ labs := by
    intro l hl; rw [labelCount_append] at hl
    by_cases h1 : 1 ≤ labelCount l (expandItems its)
    · apply List.mem_append_left
      obtain ⟨e, he, hle⟩ := List.countP_pos_iff.mp h1
      obtain ⟨it, hit, heit⟩ := List.mem_flatMap.mp he
      obtain ⟨a, b, rfl⟩ := hall_hd it hit
      refine List.mem_flatMap.mpr ⟨.hd a b, hit, ?_⟩
      simp only [expandItem, List.mem_cons, List.not_mem_nil, or_false] at heit
      rcases heit with rfl | rfl | rfl | rfl <;> simp [hasLabel] at hle <;> simp [hle]
    · apply List.mem_append_right
      by_contra hnc; have := labelCount_expandCuffs_eq_zero hnc; omega
  have hinj : ∀ l₁ l₂, 1 ≤ labelCount l₁ (expandItems its ++ expandCuffs cs) →
      1 ≤ labelCount l₂ (expandItems its ++ expandCuffs cs) → f l₁ = f l₂ → l₁ = l₂ := by
    intro l₁ l₂ h1 h2 hf
    have hlt1 := List.idxOf_lt_length_iff.mpr (hmem_of_lc l₁ h1)
    have hlt2 := List.idxOf_lt_length_iff.mpr (hmem_of_lc l₂ h2)
    rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]; congr 1
  have hmap : ((expandItems its ++ expandCuffs cs).map fun | .pair l d => .pair (f l) d | .free _ => .free 0) =
      canonWord true its.length cs.length := by
    let g : PolyEdge → PolyEdge | .pair l d => .pair (f l) d | .free _ => .free 0
    change (expandItems its ++ expandCuffs cs).map g =
      (List.range its.length).flatMap handleBlock ++ (List.range cs.length).flatMap fun j => cuffBlock (2 * its.length + j) 0
    rw [List.map_append]; congr 1
    · -- Handles part
      have hgen : ∀ (k : ℕ) (L : List Item), (∀ it ∈ L, ∃ a b, it = .hd a b) →
          (∀ j (hj : j < L.length) a b, L[j] = .hd a b → f a = 2 * (k + j) ∧ f b = 2 * (k + j) + 1) →
          (expandItems L).map g = (List.range L.length).flatMap fun j => handleBlock (k + j) := by
        intro k L; induction L generalizing k with
        | nil => intros; rfl
        | cons it rest ih =>
          intro hL hf
          obtain ⟨a, b, rfl⟩ := hL it List.mem_cons_self
          have ⟨hfa, hfb⟩ := hf 0 (by simp) a b rfl
          change (expandItem (.hd a b) ++ expandItems rest).map g = _
          rw [List.map_append, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          have htail := ih (k + 1) (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (fun j hj u v huv => by
            have := hf (j + 1) (by simp; omega) u v huv
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
          rw [htail]; congr 1
          · simp [expandItem, handleBlock, g, hfa, hfb]
          · congr 1; funext j; dsimp [Function.comp_def]; congr 1; omega
      have hget_hd : ∀ (L : List Item) (j : ℕ) (hj : j < L.length) a b (hL : ∀ it ∈ L, ∃ u v, it = .hd u v),
          L[j] = .hd a b →
          (L.flatMap fun | .hd u v => [u, v] | _ => [])[2 * j]'(by rw [hhd_len_aux L hL]; omega) = a ∧
          (L.flatMap fun | .hd u v => [u, v] | _ => [])[2 * j + 1]'(by rw [hhd_len_aux L hL]; omega) = b := by
        intro L; induction L with
        | nil => intro j hj; exact (Nat.not_lt_zero _ hj).elim
        | cons it r ih =>
          intro j hj a b hL hLj
          obtain ⟨u, v, rfl⟩ := hL it List.mem_cons_self
          cases j with
          | zero => simp at hLj; rcases hLj with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          | succ j' =>
            have hrec := ih j' (by simp at hj; omega) a b (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hLj
            simpa [Nat.mul_succ, Nat.add_assoc] using hrec
      have h0 := hgen 0 its hall_hd (fun j hj a b hab' => by
        obtain ⟨ha, hb⟩ := hget_hd its j hj a b hall_hd hab'
        have hj1 : 2 * j < labs.length := by simp [labs, hhd_len]; omega
        have hj2 : 2 * j + 1 < labs.length := by simp [labs, hhd_len]; omega
        have h1 : labs[2 * j]'hj1 = a := by rw [List.getElem_append_left (by omega)]; exact ha
        have h2 : labs[2 * j + 1]'hj2 = b := by rw [List.getElem_append_left (by omega)]; exact hb
        exact ⟨by dsimp [f]; rw [← h1, idxOf_get hNd hj1]; omega,
               by dsimp [f]; rw [← h2, idxOf_get hNd hj2]; omega⟩)
      simpa using h0
    · -- Cuffs part
      change (cs.flatMap fun p => cuffBlock p.1 p.2).map g = _
      rw [List.map_flatMap]
      exact relabel_cuffs_gen f (2 * its.length) cs (fun j hj => by
        dsimp [f]
        have hj' : 2 * its.length + j < labs.length := by simp [labs, hhd_len]; omega
        have hget : labs[2 * its.length + j]'hj' = (cs[j]'hj).1 := by
          rw [List.getElem_append_right (by omega)]; simp [hhd_len]
        rw [← hget, idxOf_get hNd hj'])
  exact hmap ▸ polyEquiv_relabel _ f hinj

private lemma relabel_crosscaps_cuffs [PolyMoveEnv] {its : List Item} {cs : List (ℕ × ℕ)}
    (hrc : rawCount its = 0) (hhd0 : hdCount its = 0)
    (htr : ∀ x d, Item.cc x d ∈ its → d = true)
    (hPV : PureValid (expandItems its)) (hVC : ValidCuffs (expandItems its) cs) :
    PolyEquiv (expandItems its ++ expandCuffs cs) (canonWord false its.length cs.length) := by
  let ccLabs : List ℕ := its.map fun | .cc x _ => x | _ => 0
  let labs : List ℕ := ccLabs ++ cs.map Prod.fst
  have hall_cc : ∀ it ∈ its, ∃ x, it = .cc x true := by
    intro it hm; cases it with
    | cc x d => exact ⟨x, by rw [htr x d hm]⟩
    | hd a b =>
      exfalso; have : Item.hd a b ∈ its.filter (fun | .hd _ _ => true | _ => false) := List.mem_filter.mpr ⟨hm, rfl⟩
      rw [List.length_eq_zero_iff.mp hhd0] at this; simp at this
    | raw l d =>
      exfalso; have : Item.raw l d ∈ its.filter (fun | .raw _ _ => true | _ => false) := List.mem_filter.mpr ⟨hm, rfl⟩
      rw [List.length_eq_zero_iff.mp hrc] at this; simp at this
  have hcc_len : ccLabs.length = its.length := List.length_map _
  have hcc_lc : ∀ l, l ∈ ccLabs → labelCount l (expandItems its) = 2 := by
    intro l hm; obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hm
    obtain ⟨x, rfl⟩ := hall_cc it hit
    obtain ⟨L₁, L₂, hits⟩ := list_split_mem hit
    rcases hPV.2 x with h0 | h2
    · exfalso
      rw [hits, expandItems_append, expandItems_append] at h0; simp only [labelCount_append] at h0
      have : labelCount x (expandItems [.cc x true]) = 2 := by simp [expandItems, expandItem, labelCount, hasLabel]
      omega
    · exact h2
  have hcc_nd : ccLabs.Nodup := by
    have haux : ∀ L : List Item, (∀ it ∈ L, ∃ x, it = .cc x true) → PureValid (expandItems L) →
        (L.map fun | .cc x _ => x | _ => 0).Nodup := by
      intro L; induction L with
      | nil => intros; exact List.nodup_nil
      | cons it r ih =>
        intro hL hPVL
        obtain ⟨x, rfl⟩ := hL it List.mem_cons_self
        have hx0 : labelCount x (expandItems r) = 0 := by
          have h2 := hPVL.2 x
          change labelCount x (expandItem (.cc x true) ++ expandItems r) = 0 ∨
            labelCount x (expandItem (.cc x true) ++ expandItems r) = 2 at h2
          simp only [labelCount_append] at h2
          have : labelCount x (expandItem (.cc x true)) = 2 := by simp [expandItem, labelCount, hasLabel]
          rcases h2 with h0 | h2' <;> omega
        have hPVr : PureValid (expandItems r) := by
          refine ⟨fun e he => hPVL.1 e (by change e ∈ expandItem (.cc x true) ++ expandItems r; simp [he]), fun q => ?_⟩
          have h2 := hPVL.2 q
          change labelCount q (expandItem (.cc x true) ++ expandItems r) = 0 ∨
            labelCount q (expandItem (.cc x true) ++ expandItems r) = 2 at h2
          simp only [labelCount_append] at h2
          by_cases hqx : q = x
          · subst hqx; exact Or.inl hx0
          · have : labelCount q (expandItem (.cc x true)) = 0 := by simp [expandItem, labelCount, hasLabel, Ne.symm hqx]
            rcases h2 with h0 | h2'
            · left; omega
            · right; omega
        have hr_nd := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu)) hPVr
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hr_nd⟩
        obtain ⟨it', hit', hEq⟩ := List.mem_map.mp hm
        obtain ⟨x', rfl⟩ := hL it' (List.mem_cons_of_mem _ hit')
        dsimp at hEq; subst hEq
        obtain ⟨r1, r2, hr⟩ := list_split_mem hit'
        rw [hr, expandItems_append, expandItems_append] at hx0; simp only [labelCount_append] at hx0
        have : labelCount x' (expandItems [.cc x' true]) = 2 := by simp [expandItems, expandItem, labelCount, hasLabel]
        omega
    exact haux its hall_cc hPV
  have hNd : labs.Nodup := List.nodup_append.mpr ⟨hcc_nd, hVC.2, fun l hl1 _ hl2 hEq => by
    subst hEq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl2
    have h0 := hVC.1 p hp; have h2 := hcc_lc p.1 hl1; omega⟩
  let f : ℕ → ℕ := fun l => let k := labs.idxOf l; if k < its.length then k else its.length + k
  have hmem_of_lc : ∀ l, 1 ≤ labelCount l (expandItems its ++ expandCuffs cs) → l ∈ labs := by
    intro l hl; rw [labelCount_append] at hl
    by_cases h1 : 1 ≤ labelCount l (expandItems its)
    · apply List.mem_append_left
      obtain ⟨e, he, hle⟩ := List.countP_pos_iff.mp h1
      obtain ⟨it, hit, heit⟩ := List.mem_flatMap.mp he
      obtain ⟨x, rfl⟩ := hall_cc it hit
      refine List.mem_map.mpr ⟨.cc x true, hit, ?_⟩
      simp only [expandItem, List.mem_cons, List.not_mem_nil, or_false] at heit
      rcases heit with rfl | rfl <;> simp [hasLabel] at hle <;> exact hle
    · apply List.mem_append_right
      by_contra hnc; have := labelCount_expandCuffs_eq_zero hnc; omega
  have hinj : ∀ l₁ l₂, 1 ≤ labelCount l₁ (expandItems its ++ expandCuffs cs) →
      1 ≤ labelCount l₂ (expandItems its ++ expandCuffs cs) → f l₁ = f l₂ → l₁ = l₂ := by
    intro l₁ l₂ h1 h2 hf
    have hlt1 := List.idxOf_lt_length_iff.mpr (hmem_of_lc l₁ h1)
    have hlt2 := List.idxOf_lt_length_iff.mpr (hmem_of_lc l₂ h2)
    have hk : labs.idxOf l₁ = labs.idxOf l₂ := by dsimp [f] at hf; split_ifs at hf <;> omega
    rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]; congr 1
  have hmap : ((expandItems its ++ expandCuffs cs).map fun | .pair l d => .pair (f l) d | .free _ => .free 0) =
      canonWord false its.length cs.length := by
    let g : PolyEdge → PolyEdge | .pair l d => .pair (f l) d | .free _ => .free 0
    change (expandItems its ++ expandCuffs cs).map g =
      (List.range its.length).flatMap crosscapBlock ++ (List.range cs.length).flatMap fun j => cuffBlock (2 * its.length + j) 0
    rw [List.map_append]; congr 1
    · have hgen : ∀ (k : ℕ) (L : List Item), (∀ it ∈ L, ∃ x, it = .cc x true) →
          (∀ j (hj : j < L.length) x, L[j] = .cc x true → f x = k + j) →
          (expandItems L).map g = (List.range L.length).flatMap fun j => crosscapBlock (k + j) := by
        intro k L; induction L generalizing k with
        | nil => intros; rfl
        | cons it rest ih =>
          intro hL hf
          obtain ⟨x, rfl⟩ := hL it List.mem_cons_self
          have hfx := hf 0 (by simp) x rfl
          change (expandItem (.cc x true) ++ expandItems rest).map g = _
          rw [List.map_append, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          have htail := ih (k + 1) (fun u hu => hL u (List.mem_cons_of_mem _ hu)) (fun j hj u hu => by
            have := hf (j + 1) (by simp; omega) u hu
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
          rw [htail]; congr 1
          · simp [expandItem, crosscapBlock, g, hfx]
          · congr 1; funext j; dsimp [Function.comp_def]; congr 1; omega
      have h0 := hgen 0 its hall_cc (fun j hj x hx => by
        have hj' : j < labs.length := by simp [labs, hcc_len]; omega
        have hget : labs[j]'hj' = x := by
          rw [List.getElem_append_left (by omega)]; simp [ccLabs, hx]
        dsimp [f]; rw [← hget, idxOf_get hNd hj', if_pos hj]; omega)
      simpa using h0
    · change (cs.flatMap fun p => cuffBlock p.1 p.2).map g = _
      rw [List.map_flatMap]
      exact relabel_cuffs_gen f (2 * its.length) cs (fun j hj => by
        dsimp [f]
        have hj' : its.length + j < labs.length := by simp [labs, hcc_len]; omega
        have hget : labs[its.length + j]'hj' = (cs[j]'hj).1 := by
          rw [List.getElem_append_right (by omega)]; simp [hcc_len]
        rw [← hget, idxOf_get hNd hj', if_neg (by omega)]; omega)
  exact hmap ▸ polyEquiv_relabel _ f hinj

private lemma normalize_validWord [PolyMoveEnv] {W : List PolyEdge} (hV : ValidWord W) :
    PolyEquiv W [.pair 0 true, .pair 0 false] ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ (o = true ∧ 1 ≤ n)) ∧ PolyEquiv W (canonWord o p n) := by
  rcases reduce_validWord_to_tokens hV with hS2 | hRP2 | hDisk | ⟨ts, heqT, hVT, hT, hbd⟩
  · exact Or.inl hS2
  · exact Or.inr ⟨false, 1, 0, Or.inl (le_refl 1), hRP2⟩
  · exact Or.inr ⟨true, 0, 1, Or.inr ⟨rfl, le_refl 1⟩, hDisk⟩
  · right
    obtain ⟨cs, hcs_len, hVC, hbub⟩ := tokens_bubble_aux ts [] (by simpa using hVT)
    simp only [List.append_nil] at hVC hbub
    by_cases hP0 : (tokensEdges ts).length = 0
    · have hPnil : tokensEdges ts = [] := List.length_eq_zero_iff.mp hP0
      have hcs_pos : 1 ≤ cs.length := by
        by_contra h0; have hcs0 : cs.length = 0 := by omega
        have hfl0 : (ts.filter fun | .cuff _ _ _ => true | _ => false).length = 0 := by omega
        have hts0 : ts = [] := by
          cases ts with
          | nil => rfl
          | cons t r => cases t <;> simp [tokensEdges] at hP0 hfl0
        subst hts0; simp [expandTokens] at hT
      refine ⟨true, 0, cs.length, Or.inr ⟨rfl, hcs_pos⟩, ?_⟩
      rw [hPnil, List.nil_append] at hbub
      exact polyEquiv_trans heqT (polyEquiv_trans hbub (relabel_cuffs_only hVC.2))
    · have hPpos : 0 < (tokensEdges ts).length := by omega
      obtain ⟨hPV, hOV⟩ := tokens_pureValid_and_oneVert hVT hT hbd hPpos
      let its0 : List Item := (tokensEdges ts).map fun | .pair l d => .raw l d | .free _ => .raw 0 true
      have hexp0 : expandItems its0 = tokensEdges ts := by
        have haux : ∀ P : List PolyEdge, (∀ e ∈ P, isFree e = false) →
            expandItems (P.map fun | .pair l d => .raw l d | .free _ => .raw 0 true) = P := by
          intro P hnf; induction P with
          | nil => rfl
          | cons e r ih =>
            cases e with
            | pair l d =>
              change [.pair l d] ++ expandItems _ = _
              rw [ih (fun x hx => hnf x (List.mem_cons_of_mem _ hx))]; rfl
            | free id => have := hnf _ List.mem_cons_self; simp [isFree] at this
        exact haux (tokensEdges ts) hPV.1
      have hHC0 : HasCuffs W (expandItems its0) cs.length :=
        ⟨cs, rfl, hexp0.symm ▸ hVC, polyEquiv_trans heqT (hexp0.symm ▸ hbub)⟩
      have hhd0 : ∀ a b, Item.hd a b ∈ its0 → a ≠ b := by
        intro a b hm; obtain ⟨e, _, he⟩ := List.mem_map.mp hm; cases e <;> cases he
      obtain ⟨its1, hrc1, hne1, hHC1, hPV1, hhd1⟩ :=
        items_normalize (rawCount its0) its0 rfl hHC0 (hexp0.symm ▸ hPV)
          ⟨hexp0.symm ▸ hPpos, oneVert_eq hexp0.symm hOV⟩ hhd0
      obtain ⟨its2, hrc2, hne2, htr2, hHC2, hPV2, hhd2⟩ := flip_all_cc its1 hrc1 hne1 hHC1 hPV1 hhd1
      obtain ⟨its3, hrc3, hne3, hor3, htr3, hHC3, hPV3, hhd3⟩ :=
        dyck_loop (hdCount its2) its2 rfl hrc2 hne2 htr2 hHC2 hPV2 hhd2
      obtain ⟨cs3, _, hVC3, heq3⟩ := hHC3
      have hpos3 : 1 ≤ its3.length := by cases its3; exact (hne3 rfl).elim; simp
      rcases hor3 with hcc0 | hhd0'
      · exact ⟨true, its3.length, cs3.length, Or.inl hpos3,
          polyEquiv_trans heq3 (relabel_handles_cuffs hrc3 hcc0 hPV3 hhd3 hVC3)⟩
      · exact ⟨false, its3.length, cs3.length, Or.inl hpos3,
          polyEquiv_trans heq3 (relabel_crosscaps_cuffs hrc3 hhd0' htr3 hPV3 hVC3)⟩

end WordNormalization



private def peToSum : PolyEdge → ℕ × Bool ⊕ ℕ
  | .pair l d => .inl (l, d)
  | .free k => .inr k

private def sumToPe : ℕ × Bool ⊕ ℕ → PolyEdge
  | .inl (l, d) => .pair l d
  | .inr k => .free k

private lemma peToSum_sumToPe (e : ℕ × Bool ⊕ ℕ) : peToSum (sumToPe e) = e := by rcases e with ⟨l, d⟩ | k <;> rfl

private lemma map_peToSum_sumToPe (S : List (ℕ × Bool ⊕ ℕ)) : (S.map sumToPe).map peToSum = S := by
  rw [List.map_map]; simp [Function.comp_def, peToSum_sumToPe]

private lemma countP_peToSum (l : ℕ) (W : List PolyEdge) :
    (W.map peToSum).countP (fun | .inl (k, _) => k == l | .inr _ => false) = labelCount l W := by
  dsimp [labelCount]; rw [List.countP_map]; congr 1; funext e; cases e <;> rfl

private lemma countP_sumToPe (l : ℕ) (S : List (ℕ × Bool ⊕ ℕ)) :
    labelCount l (S.map sumToPe) = S.countP (fun | .inl (k, _) => k == l | .inr _ => false) := by
  dsimp [labelCount]; rw [List.countP_map]; congr 1; funext e; rcases e with ⟨k, d⟩ | k <;> rfl

private lemma map_peToSum_revWord (W : List PolyEdge) :
    (revWord W).map peToSum = (W.map peToSum).reverse.map (fun | .inl (l, d) => .inl (l, !d) | .inr k => .inr k) := by
  dsimp [revWord]; rw [List.map_reverse, List.map_reverse, List.map_reverse, List.map_map, List.map_map]
  congr 1; congr 1; funext e; cases e <;> rfl

private lemma map_peToSum_flipLabel (l : ℕ) (W : List PolyEdge) :
    (flipLabel l W).map peToSum = (W.map peToSum).map (fun | .inl (k, d) => .inl (k, if k = l then !d else d) | .inr k => .inr k) := by
  dsimp [flipLabel]; rw [List.map_map, List.map_map]
  congr 1; funext e; cases e with
  | pair k d => dsimp [Function.comp_def, flipLabelEdge, peToSum]; split_ifs <;> rfl
  | free _ => rfl

private lemma map_peToSum_canonWord (o : Bool) (p n : ℕ) :
    (canonWord o p n).map peToSum =
      (if o then (List.range p).flatMap fun k =>
          [.inl (2 * k, true), .inl (2 * k + 1, true), .inl (2 * k, false), .inl (2 * k + 1, false)]
        else (List.range p).flatMap fun k => [.inl (k, true), .inl (k, true)]) ++
      (List.range n).flatMap fun j => [.inl (2 * p + j, true), .inr 0, .inl (2 * p + j, false)] := by
  cases o <;> simp [canonWord, handleBlock, crosscapBlock, cuffBlock, List.map_flatMap, peToSum]

private lemma h3_main : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2.H3 := by
  dsimp only [OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2.H3]
  intro E hE S hlen hcnt
  obtain ⟨hRefl, hSymm, hTrans, hRot, hRev, hFlip, hMerge, hCancel, hOpp, hSame, hFree, hRelab⟩ := hE
  let inst : PolyMoveEnv :=
    { rel := fun A B => E (A.map peToSum) (B.map peToSum)
      refl := fun W => hRefl (W.map peToSum)
      symm := fun h => hSymm _ _ h
      trans := fun h1 h2 => hTrans _ _ _ h1 h2
      rotate := fun U V => by simpa [List.map_append] using hRot (U.map peToSum) (V.map peToSum)
      rev := fun W => by rw [map_peToSum_revWord]; exact hRev (W.map peToSum)
      flip := fun l W => by rw [map_peToSum_flipLabel]; exact hFlip l (W.map peToSum)
      mergeFree := fun a b U hU => hMerge a b (U.map peToSum) (by simpa using hU)
      cancel := fun U c d hU hcU => by
        have hc' : (U.map peToSum).countP (fun | .inl (k, _) => k == c | .inr _ => false) = 0 := by
          rw [countP_peToSum]; exact hcU
        have hL : (U ++ [PolyEdge.pair c d, PolyEdge.pair c (!d)]).map peToSum =
            U.map peToSum ++ [Sum.inl (c, d), Sum.inl (c, !d)] := by
          simp only [List.map_append, List.map_cons, List.map_nil, peToSum]
        rw [hL]
        exact hCancel (U.map peToSum) c d (by simpa using hU) hc'
      cutPaste_opp := fun U₁ U₂ V₁ V₂ l c d hl1 hl2 hl3 hl4 hc1 hc2 hc3 hc4 hcl => by
        have hl : (U₁.map peToSum ++ U₂.map peToSum ++ V₁.map peToSum ++ V₂.map peToSum).countP
            (fun | .inl (k, _) => k == l | .inr _ => false) = 0 := by
          simp only [List.countP_append, countP_peToSum, hl1, hl2, hl3, hl4]
        have hc : (U₁.map peToSum ++ U₂.map peToSum ++ V₁.map peToSum ++ V₂.map peToSum).countP
            (fun | .inl (k, _) => k == c | .inr _ => false) = 0 := by
          simp only [List.countP_append, countP_peToSum, hc1, hc2, hc3, hc4]
        simpa [List.map_append, peToSum] using hOpp (U₁.map peToSum) (U₂.map peToSum) (V₁.map peToSum) (V₂.map peToSum) l c d hl hc hcl
      cutPaste_same := fun U₁ U₂ V₁ V₂ l c d hl1 hl2 hl3 hl4 hc1 hc2 hc3 hc4 hcl => by
        have hl : (U₁.map peToSum ++ U₂.map peToSum ++ V₁.map peToSum ++ V₂.map peToSum).countP
            (fun | .inl (k, _) => k == l | .inr _ => false) = 0 := by
          simp only [List.countP_append, countP_peToSum, hl1, hl2, hl3, hl4]
        have hc : (U₁.map peToSum ++ U₂.map peToSum ++ V₁.map peToSum ++ V₂.map peToSum).countP
            (fun | .inl (k, _) => k == c | .inr _ => false) = 0 := by
          simp only [List.countP_append, countP_peToSum, hc1, hc2, hc3, hc4]
        have hL : ((U₁ ++ [PolyEdge.pair l d] ++ U₂) ++ (V₁ ++ [PolyEdge.pair l d] ++ V₂)).map peToSum =
            (U₁.map peToSum ++ [Sum.inl (l, d)] ++ U₂.map peToSum) ++
              (V₁.map peToSum ++ [Sum.inl (l, d)] ++ V₂.map peToSum) := by
          simp only [List.map_append, List.map_cons, List.map_nil, peToSum]
        have hR : (U₂ ++ [PolyEdge.pair c false] ++ U₁ ++ revWord V₁ ++ [PolyEdge.pair c false] ++ revWord V₂).map peToSum =
            U₂.map peToSum ++ [Sum.inl (c, false)] ++ U₁.map peToSum ++
              ((V₁.map peToSum).reverse.map (fun | .inl (l, d) => Sum.inl (l, !d) | .inr k => Sum.inr k : ℕ × Bool ⊕ ℕ → ℕ × Bool ⊕ ℕ)) ++
              [Sum.inl (c, false)] ++
              ((V₂.map peToSum).reverse.map (fun | .inl (l, d) => Sum.inl (l, !d) | .inr k => Sum.inr k : ℕ × Bool ⊕ ℕ → ℕ × Bool ⊕ ℕ)) := by
          simp only [List.map_append, List.map_cons, List.map_nil, map_peToSum_revWord, peToSum]
        rw [hL, hR]
        exact hSame (U₁.map peToSum) (U₂.map peToSum) (V₁.map peToSum) (V₂.map peToSum) l c d hl hc hcl
      freeOnly_oneCuff := fun W hfree => by
        have hfree' : ∀ e ∈ W.map peToSum, ∃ k, e = .inr k := by
          intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
          obtain ⟨k, rfl⟩ := hfree x hx; exact ⟨k, rfl⟩
        simpa [peToSum] using hFree (W.map peToSum) hfree'
      relabel := fun W f hinj => by
        have hinj' : ∀ a b, 1 ≤ (W.map peToSum).countP (fun | .inl (k, _) => k == a | .inr _ => false) →
            1 ≤ (W.map peToSum).countP (fun | .inl (k, _) => k == b | .inr _ => false) → f a = f b → a = b := by
          intro a b h1 h2; rw [countP_peToSum] at h1 h2; exact hinj a b h1 h2
        have hmap : (W.map fun | .pair l d => .pair (f l) d | .free _ => .free 0).map peToSum =
            (W.map peToSum).map fun | .inl (l, d) => .inl (f l, d) | .inr _ => .inr 0 := by
          rw [List.map_map, List.map_map]; congr 1; funext e; cases e <;> rfl
        rw [hmap]; exact hRelab (W.map peToSum) f hinj' }
  have hV : ValidWord (S.map sumToPe) := ⟨by simpa using hlen, fun l => by rw [countP_sumToPe]; exact hcnt l⟩
  rcases @normalize_validWord inst _ hV with hS2 | ⟨o, p, n, hcond, hC⟩
  · left; change E ((S.map sumToPe).map peToSum) ([PolyEdge.pair 0 true, .pair 0 false].map peToSum) at hS2
    rw [map_peToSum_sumToPe] at hS2; exact hS2
  · right; refine ⟨o, p, n, hcond, ?_⟩
    change E ((S.map sumToPe).map peToSum) ((canonWord o p n).map peToSum) at hC
    rw [map_peToSum_sumToPe, map_peToSum_canonWord] at hC; exact hC

end NormDev

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R2.H3 := NormDev.h3_main
