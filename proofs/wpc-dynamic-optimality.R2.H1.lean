import OMAReductions.R_wpc_dynamic_optimality_R2
import Mathlib

/-!
# Linear-Cost Reset on the Splay / Offline Product State Space

Proves `OMA.R_wpc_dynamic_optimality_R2.H1`: for every `n ≥ 4` and any four binary search trees
`s, o, s', o'` on `Fin n`, there is a valid alternating sequence of offline rotations and
splay accesses moving `(s, o)` to `(s', o')` with total offline cost at most `78 * n`.

## Proof outline
1. Define the 4 restricted top-of-tree rotations (`RestrRot`):
   - `rootRight` / `rootLeft`: single rotation at the root (1 splay of depth 1),
   - `rightChildRight`: right rotation at the root's right child (2 splays `[y, x]` of depths 2 and 0),
   - `rightChildLeft`: left rotation at the root's right child (3 or 4 splays in a 4-node top hull,
     splitting into the 4 nonempty-subtree cases guaranteed by `n ≥ 4`, all of depth `≤ 3`).
2. Prove every BST `t` on `Fin n` flattens to the unique left spine in at most `3 * n`
   restricted rotations (first clearing `t.left` via `rootRight`, then reducing
   `2 * r.size - rightSpineLen r` via `rootLeft` and `rightChildRight`).
3. By symmetry of `RestrRot`, any two BSTs on `Fin n` are joined by at most `6 * n` restricted
   rotations.
4. Combine: rotate `o → s` (`≤ 6n`), simulate each restricted rotation on `(S, O)` along `s → s'`
   with offline cost `≤ 11` per step (`≤ 66n`), and rotate `s' → o'` (`≤ 6n`), totaling `≤ 78n`.
-/

namespace WpcDynamicOptH1

open OMA.S_wpc_dynamic_optimality

private abbrev BST := OMA.S_wpc_dynamic_optimality.Tree

-- Basic tree metrics
private def treeSize {α : Type} : BST α → ℕ
  | .empty => 0
  | .node l _ r => treeSize l + 1 + treeSize r

private def rightSpineLen {α : Type} : BST α → ℕ
  | .empty => 0
  | .node _ _ r => 1 + rightSpineLen r

private def IsLeftSpine {α : Type} : BST α → Prop
  | .empty => True
  | .node l _ r => r = .empty ∧ IsLeftSpine l

private lemma length_inorder {α : Type} (t : BST α) : t.inorder.length = treeSize t := by
  induction t with
  | empty => rfl
  | node l x r ihl ihr =>
    simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, treeSize, ihl, ihr]
    omega

private lemma isBST_size {n : ℕ} {t : BST (Fin n)} (ht : IsBST t) : treeSize t = n := by
  rw [← length_inorder, ht, List.length_finRange]

private lemma rightSpineLen_le_size {α : Type} (t : BST α) : rightSpineLen t ≤ treeSize t := by
  induction t with
  | empty => exact le_rfl
  | node l _ r _ ihr =>
    simp only [rightSpineLen, treeSize]
    omega

private lemma eq_of_isLeftSpine_of_inorder_eq {α : Type} :
    ∀ {t₁ t₂ : BST α}, IsLeftSpine t₁ → IsLeftSpine t₂ → t₁.inorder = t₂.inorder → t₁ = t₂
  | .empty, .empty, _, _, _ => rfl
  | .empty, .node l₂ x₂ r₂, _, _, h => by
    simp [OMA.S_wpc_dynamic_optimality.Tree.inorder] at h
  | .node l₁ x₁ r₁, .empty, _, _, h => by
    simp [OMA.S_wpc_dynamic_optimality.Tree.inorder] at h
  | .node l₁ x₁ r₁, .node l₂ x₂ r₂, h1, h2, h => by
    rcases h1 with ⟨rfl, hl1⟩
    rcases h2 with ⟨rfl, hl2⟩
    simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder] at h
    have hlast := List.append_inj_right' h rfl
    have hinit := List.append_inj_left' h rfl
    have hx : x₁ = x₂ := List.cons.inj hlast |>.1
    subst hx
    rw [eq_of_isLeftSpine_of_inorder_eq hl1 hl2 hinit]

-- Rotation preserves inorder and IsBST
private lemma rotation_inorder {α : Type} {t t' : BST α} (h : Rotation t t') :
    t'.inorder = t.inorder := by
  induction h with
  | right a x b y c => simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
  | left a x b y c => simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
  | inLeft key b _ ih => simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, ih]
  | inRight a key _ ih => simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, ih]

private lemma rotation_isBST {n : ℕ} {t t' : BST (Fin n)} (ht : IsBST t) (h : Rotation t t') :
    IsBST t' := by
  rw [IsBST, rotation_inorder h]
  exact ht

-- Ordering extracted from IsBST
private lemma isBST_pairwise {n : ℕ} {t : BST (Fin n)} (ht : IsBST t) :
    t.inorder.Pairwise (· < ·) := by
  rw [ht, List.pairwise_iff_getElem]
  intro i j hi hj h
  rw [List.getElem_finRange, List.getElem_finRange]
  exact h

private lemma lt_of_pairwise_append {α : Type} [LT α] {xs ys : List α} {a b : α}
    (hp : (xs ++ ys).Pairwise (· < ·)) (ha : a ∈ xs) (hb : b ∈ ys) : a < b :=
  (List.pairwise_append.mp hp).2.2 a ha b hb

private lemma lt_of_inorder_mem {n : ℕ} {l r : BST (Fin n)} {x : Fin n}
    (hp : (OMA.S_wpc_dynamic_optimality.Tree.node l x r).inorder.Pairwise (· < ·)) :
    (∀ a ∈ l.inorder, a < x) ∧ (∀ b ∈ r.inorder, x < b) := by
  simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.pairwise_append, List.pairwise_cons] at hp
  exact ⟨fun a ha => hp.2.2 a ha x (by simp), fun b hb => hp.2.1.1 b hb⟩

private lemma pairwise_right {n : ℕ} {l r : BST (Fin n)} {x : Fin n}
    (hp : (OMA.S_wpc_dynamic_optimality.Tree.node l x r).inorder.Pairwise (· < ·)) :
    r.inorder.Pairwise (· < ·) :=
  (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).2

private lemma search_eq_here {n : ℕ} (l r : BST (Fin n)) (x : Fin n) (anc : List (Frame (Fin n))) :
    search x (.node l x r) anc = some ⟨l, x, r, anc⟩ := by
  simp [search]

private lemma search_go_left {n : ℕ} {k x : Fin n} (h : k < x) (l r : BST (Fin n))
    (anc : List (Frame (Fin n))) :
    search k (.node l x r) anc = search k l (.fromLeft x r :: anc) := by
  simp [search, compare_lt_iff_lt.mpr h]

private lemma search_go_right {n : ℕ} {k x : Fin n} (h : x < k) (l r : BST (Fin n))
    (anc : List (Frame (Fin n))) :
    search k (.node l x r) anc = search k r (.fromRight l x :: anc) := by
  simp [search, compare_gt_iff_gt.mpr h]

-- Valid single step and trace composition for H1
private def Step {n : ℕ} (s o s' o' : BST (Fin n)) (c : ℕ) : Prop :=
  (s' = s ∧ Rotation o o' ∧ c = 1) ∨
  (∃ (k : Fin n) (hs ho : SearchHit (Fin n)),
    search k s [] = some hs ∧ search k o [] = some ho ∧
    s' = splayUp hs.key hs.left hs.right hs.ancestors ∧
    o' = o ∧ c = 1 + ho.ancestors.length)

private inductive Trace {n : ℕ} :
    BST (Fin n) → BST (Fin n) → BST (Fin n) → BST (Fin n) → ℕ → Prop
  | refl (s o : BST (Fin n)) : IsBST s → IsBST o → Trace s o s o 0
  | cons {s o s₁ o₁ s₂ o₂ : BST (Fin n)} {c₁ c₂ : ℕ} :
      IsBST s → IsBST o → Step s o s₁ o₁ c₁ → Trace s₁ o₁ s₂ o₂ c₂ →
      Trace s o s₂ o₂ (c₁ + c₂)

private lemma Trace.single {n : ℕ} {s o s' o' : BST (Fin n)} {c : ℕ}
    (hs : IsBST s) (ho : IsBST o) (hs' : IsBST s') (ho' : IsBST o')
    (hstep : Step s o s' o' c) :
    Trace s o s' o' c := by
  simpa using Trace.cons hs ho hstep (Trace.refl s' o' hs' ho')

private lemma Trace.trans {n : ℕ} {s o s₁ o₁ s₂ o₂ : BST (Fin n)} {c₁ c₂ : ℕ}
    (h1 : Trace s o s₁ o₁ c₁) (h2 : Trace s₁ o₁ s₂ o₂ c₂) :
    Trace s o s₂ o₂ (c₁ + c₂) := by
  induction h1 with
  | refl s o _ _ => simpa using h2
  | cons hs ho hstep _ ih =>
    rw [Nat.add_assoc]
    exact Trace.cons hs ho hstep (ih h2)

private lemma Trace.to_seq {n : ℕ} {s o s' o' : BST (Fin n)} {c : ℕ}
    (h : Trace s o s' o' c) :
    ∃ (m : ℕ) (S O : ℕ → BST (Fin n)) (b : ℕ → ℕ),
      S 0 = s ∧ O 0 = o ∧ S m = s' ∧ O m = o' ∧
      (∀ i ≤ m, IsBST (S i) ∧ IsBST (O i)) ∧
      (∀ i < m, Step (S i) (O i) (S (i + 1)) (O (i + 1)) (b i)) ∧
      (∑ i ∈ Finset.range m, b i) = c := by
  induction h with
  | refl s o hs ho =>
    refine ⟨0, fun _ => s, fun _ => o, fun _ => 0, rfl, rfl, rfl, rfl,
      fun _ _ => ⟨hs, ho⟩, fun _ hi => (Nat.not_lt_zero _ hi).elim, by simp⟩
  | @cons s o s₁ o₁ s₂ o₂ c₁ c₂ hs ho hstep _ ih =>
    obtain ⟨m, S, O, b, hS0, hO0, hSm, hOm, hbst, hsteps, hsum⟩ := ih
    let S' : ℕ → BST (Fin n) := fun i => match i with | 0 => s | i + 1 => S i
    let O' : ℕ → BST (Fin n) := fun i => match i with | 0 => o | i + 1 => O i
    let b' : ℕ → ℕ := fun i => match i with | 0 => c₁ | i + 1 => b i
    refine ⟨m + 1, S', O', b', rfl, rfl, hSm, hOm, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨hs, ho⟩
      | succ i => exact hbst i (by omega)
    · intro i hi
      cases i with
      | zero => simpa [S', O', b', hS0, hO0] using hstep
      | succ i => exact hsteps i (by omega)
    · rw [Finset.sum_range_succ']
      dsimp only [b']
      rw [hsum, Nat.add_comm]

-- Helper to construct a single splay step in Trace
private lemma trace_splay {n : ℕ} {s o s' : BST (Fin n)} (hs : IsBST s) (ho : IsBST o) (hs' : IsBST s')
    (k : Fin n) (hsHit hoHit : SearchHit (Fin n))
    (hS : search k s [] = some hsHit) (hO : search k o [] = some hoHit)
    (hup : s' = splayUp hsHit.key hsHit.left hsHit.right hsHit.ancestors) :
    Trace s o s' o (1 + hoHit.ancestors.length) :=
  Trace.single hs ho hs' ho (Or.inr ⟨k, hsHit, hoHit, hS, hO, hup, rfl, rfl⟩)

-- Helper to construct a single offline rotation step in Trace
private lemma trace_rot {n : ℕ} {s o o' : BST (Fin n)} (hs : IsBST s) (ho : IsBST o)
    (hrot : Rotation o o') :
    Trace s o s o' 1 :=
  Trace.single hs ho hs (rotation_isBST ho hrot) (Or.inl ⟨rfl, hrot, rfl⟩)

-- Restricted top-of-tree rotations (4 moves, symmetric in pairs)
private inductive RestrRot {α : Type} : BST α → BST α → Prop
  | rootRight (a : BST α) (x : α) (b : BST α) (y : α) (c : BST α) :
      RestrRot (.node (.node a x b) y c) (.node a x (.node b y c))
  | rootLeft (a : BST α) (x : α) (b : BST α) (y : α) (c : BST α) :
      RestrRot (.node a x (.node b y c)) (.node (.node a x b) y c)
  | rightChildRight (a : BST α) (x : α) (b : BST α) (y : α) (c : BST α) (z : α) (d : BST α) :
      RestrRot (.node a x (.node (.node b y c) z d)) (.node a x (.node b y (.node c z d)))
  | rightChildLeft (a : BST α) (x : α) (b : BST α) (y : α) (c : BST α) (z : α) (d : BST α) :
      RestrRot (.node a x (.node b y (.node c z d))) (.node a x (.node (.node b y c) z d))

private lemma RestrRot.symm {α : Type} {t t' : BST α} (h : RestrRot t t') : RestrRot t' t := by
  cases h with
  | rootRight a x b y c => exact RestrRot.rootLeft a x b y c
  | rootLeft a x b y c => exact RestrRot.rootRight a x b y c
  | rightChildRight a x b y c z d => exact RestrRot.rightChildLeft a x b y c z d
  | rightChildLeft a x b y c z d => exact RestrRot.rightChildRight a x b y c z d

private lemma RestrRot.toRotation {α : Type} {t t' : BST α} (h : RestrRot t t') : Rotation t t' := by
  cases h with
  | rootRight a x b y c => exact Rotation.right a x b y c
  | rootLeft a x b y c => exact Rotation.left a x b y c
  | rightChildRight a x b y c z d => exact Rotation.inRight a x (Rotation.right b y c z d)
  | rightChildLeft a x b y c z d => exact Rotation.inRight a x (Rotation.left b y c z d)

private inductive RestrChain {α : Type} : BST α → BST α → ℕ → Prop
  | refl (t : BST α) : RestrChain t t 0
  | cons {t t₁ t₂ : BST α} {k : ℕ} : RestrRot t t₁ → RestrChain t₁ t₂ k → RestrChain t t₂ (k + 1)

private lemma RestrChain.trans {α : Type} {t t₁ t₂ : BST α} {k₁ k₂ : ℕ}
    (h1 : RestrChain t t₁ k₁) (h2 : RestrChain t₁ t₂ k₂) :
    RestrChain t t₂ (k₁ + k₂) := by
  induction h1 with
  | refl _ => simpa using h2
  | cons hr _ ih =>
    rw [Nat.add_right_comm]
    exact RestrChain.cons hr (ih h2)

private lemma RestrChain.symm {α : Type} {t t' : BST α} {k : ℕ}
    (h : RestrChain t t' k) : RestrChain t' t k := by
  induction h with
  | refl t => exact RestrChain.refl t
  | cons hr _ ih =>
    exact ih.trans (RestrChain.cons hr.symm (RestrChain.refl _))

private lemma RestrChain.inorder {α : Type} {t t' : BST α} {k : ℕ}
    (h : RestrChain t t' k) : t'.inorder = t.inorder := by
  induction h with
  | refl _ => rfl
  | cons hr _ ih => rw [ih, rotation_inorder hr.toRotation]

private def leftSize {α : Type} : BST α → ℕ
  | .empty => 0
  | .node l _ _ => treeSize l

-- Phase 1 of flattening: clear the root's left subtree using only rootRight
private lemma clear_left_aux {α : Type} :
    ∀ (m : ℕ) (t : BST α), leftSize t ≤ m →
      ∃ t' k, k ≤ m ∧ RestrChain t t' k ∧
        (match t' with | .empty => True | .node l _ _ => l = .empty) := by
  intro m
  induction m with
  | zero =>
    intro t hm
    cases t with
    | empty => exact ⟨.empty, 0, le_rfl, RestrChain.refl _, trivial⟩
    | node l x r =>
      cases l with
      | empty => exact ⟨.node .empty x r, 0, le_rfl, RestrChain.refl _, rfl⟩
      | node a w b => simp [leftSize, treeSize] at hm
  | succ m ih =>
    intro t hm
    cases t with
    | empty => exact ⟨.empty, 0, Nat.zero_le _, RestrChain.refl _, trivial⟩
    | node l x r =>
      cases l with
      | empty => exact ⟨.node .empty x r, 0, Nat.zero_le _, RestrChain.refl _, rfl⟩
      | node a w b =>
        have ha : leftSize (.node a w (.node b x r)) ≤ m := by simp [leftSize, treeSize] at hm ⊢; omega
        obtain ⟨t', k, hk, hch, hem⟩ := ih (.node a w (.node b x r)) ha
        exact ⟨t', k + 1, by omega, RestrChain.cons (RestrRot.rootRight a w b x r) hch, hem⟩

-- Phase 2 of flattening: given node l x r with IsLeftSpine l, reach a left spine in ≤ 2 * r.size - rightSpineLen r steps
private lemma flatten_right_aux {α : Type} :
    ∀ (m : ℕ) (l : BST α) (x : α) (r : BST α),
      IsLeftSpine l → 2 * treeSize r - rightSpineLen r ≤ m →
      ∃ t' k, k ≤ m ∧ RestrChain (.node l x r) t' k ∧ IsLeftSpine t' := by
  intro m
  induction m with
  | zero =>
    intro l x r hl hm
    cases r with
    | empty => exact ⟨.node l x .empty, 0, le_rfl, RestrChain.refl _, ⟨rfl, hl⟩⟩
    | node b y c =>
      have hle := rightSpineLen_le_size c
      simp only [treeSize, rightSpineLen] at hm
      omega
  | succ m ih =>
    intro l x r hl hm
    cases r with
    | empty => exact ⟨.node l x .empty, 0, Nat.zero_le _, RestrChain.refl _, ⟨rfl, hl⟩⟩
    | node b z d =>
      cases b with
      | empty =>
        have hle := rightSpineLen_le_size d
        have hd : 2 * treeSize d - rightSpineLen d ≤ m := by
          simp only [treeSize, rightSpineLen] at hm
          omega
        obtain ⟨t', k, hk, hch, hsp⟩ := ih (.node l x .empty) z d ⟨rfl, hl⟩ hd
        exact ⟨t', k + 1, by omega, RestrChain.cons (RestrRot.rootLeft l x .empty z d) hch, hsp⟩
      | node b₁ y b₂ =>
        have hle := rightSpineLen_le_size d
        have hpot : 2 * treeSize (.node b₁ y (.node b₂ z d)) - rightSpineLen (.node b₁ y (.node b₂ z d)) ≤ m := by
          simp only [treeSize, rightSpineLen] at hm ⊢
          omega
        obtain ⟨t', k, hk, hch, hsp⟩ := ih l x (.node b₁ y (.node b₂ z d)) hl hpot
        exact ⟨t', k + 1, by omega, RestrChain.cons (RestrRot.rightChildRight l x b₁ y b₂ z d) hch, hsp⟩

private lemma flatten_to_leftSpine {n : ℕ} (t : BST (Fin n)) (ht : IsBST t) :
    ∃ t_sp k, k ≤ 3 * n ∧ RestrChain t t_sp k ∧ IsLeftSpine t_sp := by
  have hsz : treeSize t = n := isBST_size ht
  have hl_le : leftSize t ≤ n := by
    have hlt : leftSize t ≤ treeSize t := by
      cases t with
      | empty => exact Nat.zero_le _
      | node l _ r => simp only [leftSize, treeSize]; omega
    omega
  obtain ⟨t₁, k₁, hk₁, hch₁, hem⟩ := clear_left_aux n t hl_le
  have hsz₁ : treeSize t₁ = n := by
    rw [← length_inorder, hch₁.inorder, ht, List.length_finRange]
  cases t₁ with
  | empty => exact ⟨.empty, k₁, by omega, hch₁, trivial⟩
  | node l₁ x₁ r₁ =>
    dsimp only at hem
    subst hem
    have hr_le : 2 * treeSize r₁ - rightSpineLen r₁ ≤ 2 * n := by
      simp only [treeSize] at hsz₁; omega
    obtain ⟨t_sp, k₂, hk₂, hch₂, hsp⟩ := flatten_right_aux (2 * n) .empty x₁ r₁ trivial hr_le
    exact ⟨t_sp, k₁ + k₂, by omega, hch₁.trans hch₂, hsp⟩

private lemma restrChain_between {n : ℕ} (t₁ t₂ : BST (Fin n)) (h1 : IsBST t₁) (h2 : IsBST t₂) :
    ∃ k, k ≤ 6 * n ∧ RestrChain t₁ t₂ k := by
  obtain ⟨sp₁, k₁, hk₁, hc₁, hsp₁⟩ := flatten_to_leftSpine t₁ h1
  obtain ⟨sp₂, k₂, hk₂, hc₂, hsp₂⟩ := flatten_to_leftSpine t₂ h2
  have heq : sp₁ = sp₂ := eq_of_isLeftSpine_of_inorder_eq hsp₁ hsp₂ (by rw [hc₁.inorder, hc₂.inorder, h1, h2])
  subst heq
  exact ⟨k₁ + k₂, by omega, hc₁.trans hc₂.symm⟩

-- Rotate offline tree O from o to o' along a RestrChain, keeping S fixed
private lemma trace_offline_chain {n : ℕ} (s : BST (Fin n)) (hs : IsBST s)
    {o o' : BST (Fin n)} (ho : IsBST o) {k : ℕ} (hch : RestrChain o o' k) :
    Trace s o s o' k := by
  induction hch with
  | refl t => exact Trace.refl s t hs ho
  | @cons t t₁ t₂ k hr _ ih =>
    have h1 := trace_rot hs ho hr.toRotation
    have h2 := ih (rotation_isBST ho hr.toRotation)
    have htr := h1.trans h2
    rwa [Nat.add_comm] at htr

-- Core 4-node splay simulation of each single RestrRot on (t, t) → (t', t') with cost ≤ 11!
private lemma restrRot_trace {n : ℕ} (hn : 4 ≤ n) {t t' : BST (Fin n)}
    (ht : IsBST t) (hr : RestrRot t t') :
    ∃ c ≤ 11, Trace t t t' t' c := by
  have hpw := isBST_pairwise ht
  cases hr with
  | rootRight a x b y c =>
    -- t = node (node a x b) y c -> t' = node a x (node b y c); splay x (depth 1), then rotRight
    have hxy : x < y := (lt_of_inorder_mem hpw).1 x (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
    have ht' : IsBST (.node a x (.node b y c)) := rotation_isBST ht (Rotation.right a x b y c)
    have hsx : search x (.node (.node a x b) y c) [] = some ⟨a, x, b, [.fromLeft y c]⟩ := by
      rw [search_go_left hxy, search_eq_here]
    have h1 := trace_splay ht ht ht' x _ _ hsx hsx rfl
    have h2 := trace_rot ht' ht (Rotation.right a x b y c)
    exact ⟨(1 + 1) + 1, by omega, h1.trans h2⟩
  | rootLeft a x b y c =>
    -- t = node a x (node b y c) -> t' = node (node a x b) y c; splay y (depth 1), then rotLeft
    have hxy : x < y := (lt_of_inorder_mem hpw).2 y (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
    have ht' : IsBST (.node (.node a x b) y c) := rotation_isBST ht (Rotation.left a x b y c)
    have hsy : search y (.node a x (.node b y c)) [] = some ⟨b, y, c, [.fromRight a x]⟩ := by
      rw [search_go_right hxy, search_eq_here]
    have h1 := trace_splay ht ht ht' y _ _ hsy hsy rfl
    have h2 := trace_rot ht' ht (Rotation.left a x b y c)
    exact ⟨(1 + 1) + 1, by omega, h1.trans h2⟩
  | rightChildRight a x b y c z d =>
    -- t = node a x (node (node b y c) z d) -> t' = node a x (node b y (node c z d))
    -- Splay y (depth 2 in t), then splay x (depth 1 in t1, depth 0 in t), then 1 rotation on O!
    have hxy : x < y := (lt_of_inorder_mem hpw).2 y (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
    have hxz : x < z := (lt_of_inorder_mem hpw).2 z (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
    have hyz : y < z := (lt_of_inorder_mem (pairwise_right hpw)).1 y (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
    let t0 : BST (Fin n) := .node a x (.node (.node b y c) z d)
    let t1 : BST (Fin n) := .node (.node a x b) y (.node c z d)
    let t2 : BST (Fin n) := .node a x (.node b y (.node c z d))
    have ht1 : IsBST t1 := by
      rw [IsBST] at ht ⊢; simp only [t1, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc] at ht ⊢; exact ht
    have ht2 : IsBST t2 := rotation_isBST ht (Rotation.inRight a x (Rotation.right b y c z d))
    have hO_y : search y t0 [] = some ⟨b, y, c, [.fromLeft z d, .fromRight a x]⟩ := by
      dsimp only [t0]; rw [search_go_right hxy, search_go_left hyz, search_eq_here]
    have hO_x : search x t0 [] = some ⟨a, x, .node (.node b y c) z d, []⟩ := by
      dsimp only [t0]; rw [search_eq_here]
    have hS1_x : search x t1 [] = some ⟨a, x, b, [.fromLeft y (.node c z d)]⟩ := by
      dsimp only [t1]; rw [search_go_left hxy, search_eq_here]
    have hs1 := trace_splay ht ht ht1 y _ _ hO_y hO_y rfl
    have hs2 := trace_splay ht1 ht ht2 x _ _ hS1_x hO_x rfl
    have hrot := trace_rot ht2 ht (Rotation.inRight a x (Rotation.right b y c z d))
    exact ⟨((1 + 2) + (1 + 0)) + 1, by omega, (hs1.trans hs2).trans hrot⟩
  | rightChildLeft a x b y c z d =>
    -- t = node a x (node b y (node c z d)) -> t' = node a x (node (node b y c) z d)
    have hxy : x < y := (lt_of_inorder_mem hpw).2 y (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
    have hxz : x < z := (lt_of_inorder_mem hpw).2 z (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
    have hyz : y < z := (lt_of_inorder_mem (pairwise_right hpw)).2 z (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
    have hsz : treeSize a + treeSize b + treeSize c + treeSize d + 3 = n := by
      have := isBST_size ht
      simp only [treeSize] at this
      omega
    have ht_dst : IsBST (.node a x (.node (.node b y c) z d)) :=
      rotation_isBST ht (Rotation.inRight a x (Rotation.left b y c z d))
    have hrot_final : Rotation (.node a x (.node b y (.node c z d))) (.node a x (.node (.node b y c) z d)) :=
      Rotation.inRight a x (Rotation.left b y c z d)
    -- At least one of a, b, c, d is nonempty since treeSize a + b + c + d ≥ 1!
    cases a with
    | node e w f =>
      -- Case A: w < x < y < z; sequence [w, z, x]
      have hwx : w < x := (lt_of_inorder_mem hpw).1 w (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
      have hwy : w < y := lt_trans hwx hxy
      have hwz : w < z := lt_trans hwx hxz
      let t0 : BST (Fin n) := .node (.node e w f) x (.node b y (.node c z d))
      let t1 : BST (Fin n) := .node e w (.node f x (.node b y (.node c z d)))
      let t2 : BST (Fin n) := .node (.node e w (.node (.node f x b) y c)) z d
      let t3 : BST (Fin n) := .node (.node e w f) x (.node (.node b y c) z d)
      have ht1 : IsBST t1 := by rw [IsBST] at ht ⊢; simp only [t1, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append] at ht ⊢; exact ht
      have ht2 : IsBST t2 := by rw [IsBST] at ht ⊢; simp only [t2, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append] at ht ⊢; exact ht
      have hO_w : search w t0 [] = some ⟨e, w, f, [.fromLeft x (.node b y (.node c z d))]⟩ := by
        dsimp only [t0]; rw [search_go_left hwx, search_eq_here]
      have hO_z : search z t0 [] = some ⟨c, z, d, [.fromRight b y, .fromRight (.node e w f) x]⟩ := by
        dsimp only [t0]; rw [search_go_right hxz, search_go_right hyz, search_eq_here]
      have hO_x : search x t0 [] = some ⟨.node e w f, x, .node b y (.node c z d), []⟩ := by
        dsimp only [t0]; rw [search_eq_here]
      have hS1_z : search z t1 [] = some ⟨c, z, d, [.fromRight b y, .fromRight f x, .fromRight e w]⟩ := by
        dsimp only [t1]; rw [search_go_right hwz, search_go_right hxz, search_go_right hyz, search_eq_here]
      have hS2_x : search x t2 [] = some ⟨f, x, b, [.fromLeft y c, .fromRight e w, .fromLeft z d]⟩ := by
        dsimp only [t2]; rw [search_go_left hxz, search_go_right hwx, search_go_left hxy, search_eq_here]
      have hs1 := trace_splay ht ht ht1 w _ _ hO_w hO_w rfl
      have hs2 := trace_splay ht1 ht ht2 z _ _ hS1_z hO_z rfl
      have hs3 := trace_splay ht2 ht ht_dst x _ _ hS2_x hO_x rfl
      have hr0 := trace_rot ht_dst ht hrot_final
      exact ⟨(((1 + 1) + (1 + 2)) + (1 + 0)) + 1, by omega, ((hs1.trans hs2).trans hs3).trans hr0⟩
    | empty =>
      cases b with
      | node e w f =>
        -- Case B: x < w < y < z; sequence [w, x, z, x]
        have hxw : x < w := (lt_of_inorder_mem hpw).2 w (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
        have hwy : w < y := (lt_of_inorder_mem (pairwise_right hpw)).1 w (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
        have hwz : w < z := lt_trans hwy hyz
        let t0 : BST (Fin n) := .node .empty x (.node (.node e w f) y (.node c z d))
        let t1 : BST (Fin n) := .node (.node .empty x e) w (.node f y (.node c z d))
        let t2 : BST (Fin n) := .node .empty x (.node e w (.node f y (.node c z d)))
        let t3 : BST (Fin n) := .node (.node .empty x (.node (.node e w f) y c)) z d
        let t4 : BST (Fin n) := .node .empty x (.node (.node (.node e w f) y c) z d)
        have ht1 : IsBST t1 := by rw [IsBST] at ht ⊢; simp only [t1, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append] at ht ⊢; exact ht
        have ht2 : IsBST t2 := by rw [IsBST] at ht ⊢; simp only [t2, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append] at ht ⊢; exact ht
        have ht3 : IsBST t3 := by rw [IsBST] at ht ⊢; simp only [t3, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append] at ht ⊢; exact ht
        have hO_w : search w t0 [] = some ⟨e, w, f, [.fromLeft y (.node c z d), .fromRight .empty x]⟩ := by
          dsimp only [t0]; rw [search_go_right hxw, search_go_left hwy, search_eq_here]
        have hO_x : search x t0 [] = some ⟨.empty, x, .node (.node e w f) y (.node c z d), []⟩ := by
          dsimp only [t0]; rw [search_eq_here]
        have hO_z : search z t0 [] = some ⟨c, z, d, [.fromRight (.node e w f) y, .fromRight .empty x]⟩ := by
          dsimp only [t0]; rw [search_go_right hxz, search_go_right hyz, search_eq_here]
        have hS1_x : search x t1 [] = some ⟨.empty, x, e, [.fromLeft w (.node f y (.node c z d))]⟩ := by
          dsimp only [t1]; rw [search_go_left hxw, search_eq_here]
        have hS2_z : search z t2 [] = some ⟨c, z, d, [.fromRight f y, .fromRight e w, .fromRight .empty x]⟩ := by
          dsimp only [t2]; rw [search_go_right hxz, search_go_right hwz, search_go_right hyz, search_eq_here]
        have hS3_x : search x t3 [] = some ⟨.empty, x, .node (.node e w f) y c, [.fromLeft z d]⟩ := by
          dsimp only [t3]; rw [search_go_left hxz, search_eq_here]
        have hs1 := trace_splay ht ht ht1 w _ _ hO_w hO_w rfl
        have hs2 := trace_splay ht1 ht ht2 x _ _ hS1_x hO_x rfl
        have hs3 := trace_splay ht2 ht ht3 z _ _ hS2_z hO_z rfl
        have hs4 := trace_splay ht3 ht ht_dst x _ _ hS3_x hO_x rfl
        have hr0 := trace_rot ht_dst ht hrot_final
        exact ⟨((((1 + 2) + (1 + 0)) + (1 + 2)) + (1 + 0)) + 1, by omega,
          (((hs1.trans hs2).trans hs3).trans hs4).trans hr0⟩
      | empty =>
        cases c with
        | node e w f =>
          -- Case C: x < y < w < z; sequence [y, w, z, x]
          have hxw : x < w := (lt_of_inorder_mem hpw).2 w (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
          have hp_r := pairwise_right hpw
          have hyw : y < w := (lt_of_inorder_mem hp_r).2 w (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
          have hwz : w < z := (lt_of_inorder_mem (pairwise_right hp_r)).1 w (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
          let t0 : BST (Fin n) := .node .empty x (.node .empty y (.node (.node e w f) z d))
          let t1 : BST (Fin n) := .node (.node .empty x .empty) y (.node (.node e w f) z d)
          let t2 : BST (Fin n) := .node (.node (.node .empty x .empty) y e) w (.node f z d)
          let t3 : BST (Fin n) := .node (.node (.node (.node .empty x .empty) y e) w f) z d
          let t4 : BST (Fin n) := .node .empty x (.node (.node .empty y (.node e w f)) z d)
          have ht1 : IsBST t1 := by rw [IsBST] at ht ⊢; simp only [t1, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append] at ht ⊢; exact ht
          have ht2 : IsBST t2 := by rw [IsBST] at ht ⊢; simp only [t2, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append] at ht ⊢; exact ht
          have ht3 : IsBST t3 := by rw [IsBST] at ht ⊢; simp only [t3, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append] at ht ⊢; exact ht
          have hO_y : search y t0 [] = some ⟨.empty, y, .node (.node e w f) z d, [.fromRight .empty x]⟩ := by
            dsimp only [t0]; rw [search_go_right hxy, search_eq_here]
          have hO_w : search w t0 [] = some ⟨e, w, f, [.fromLeft z d, .fromRight .empty y, .fromRight .empty x]⟩ := by
            dsimp only [t0]; rw [search_go_right hxw, search_go_right hyw, search_go_left hwz, search_eq_here]
          have hO_z : search z t0 [] = some ⟨.node e w f, z, d, [.fromRight .empty y, .fromRight .empty x]⟩ := by
            dsimp only [t0]; rw [search_go_right hxz, search_go_right hyz, search_eq_here]
          have hO_x : search x t0 [] = some ⟨.empty, x, .node .empty y (.node (.node e w f) z d), []⟩ := by
            dsimp only [t0]; rw [search_eq_here]
          have hS1_w : search w t1 [] = some ⟨e, w, f, [.fromLeft z d, .fromRight (.node .empty x .empty) y]⟩ := by
            dsimp only [t1]; rw [search_go_right hyw, search_go_left hwz, search_eq_here]
          have hS2_z : search z t2 [] = some ⟨f, z, d, [.fromRight (.node (.node .empty x .empty) y e) w]⟩ := by
            dsimp only [t2]; rw [search_go_right hwz, search_eq_here]
          have hS3_x : search x t3 [] = some ⟨.empty, x, .empty,
              [.fromLeft y e, .fromLeft w f, .fromLeft z d]⟩ := by
            dsimp only [t3]; rw [search_go_left hxz, search_go_left hxw, search_go_left hxy, search_eq_here]
          have hs1 := trace_splay ht ht ht1 y _ _ hO_y hO_y rfl
          have hs2 := trace_splay ht1 ht ht2 w _ _ hS1_w hO_w rfl
          have hs3 := trace_splay ht2 ht ht3 z _ _ hS2_z hO_z rfl
          have hs4 := trace_splay ht3 ht ht_dst x _ _ hS3_x hO_x rfl
          have hr0 := trace_rot ht_dst ht hrot_final
          exact ⟨((((1 + 1) + (1 + 3)) + (1 + 2)) + (1 + 0)) + 1, by omega,
            (((hs1.trans hs2).trans hs3).trans hs4).trans hr0⟩
        | empty =>
          cases d with
          | empty =>
            simp only [treeSize] at hsz; omega
          | node e w f =>
            -- Case D: x < y < z < w; sequence [w, z, x]
            have hxw : x < w := (lt_of_inorder_mem hpw).2 w (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
            have hp_r := pairwise_right hpw
            have hyw : y < w := (lt_of_inorder_mem hp_r).2 w (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
            have hzw : z < w := (lt_of_inorder_mem (pairwise_right hp_r)).2 w (by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder])
            let t0 : BST (Fin n) := .node .empty x (.node .empty y (.node .empty z (.node e w f)))
            let t1 : BST (Fin n) := .node (.node .empty x (.node (.node .empty y .empty) z e)) w f
            let t2 : BST (Fin n) := .node (.node .empty x (.node .empty y .empty)) z (.node e w f)
            let t3 : BST (Fin n) := .node .empty x (.node (.node .empty y .empty) z (.node e w f))
            have ht1 : IsBST t1 := by rw [IsBST] at ht ⊢; simp only [t1, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append] at ht ⊢; exact ht
            have ht2 : IsBST t2 := by rw [IsBST] at ht ⊢; simp only [t2, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append] at ht ⊢; exact ht
            have hO_w : search w t0 [] = some ⟨e, w, f,
                [.fromRight .empty z, .fromRight .empty y, .fromRight .empty x]⟩ := by
              dsimp only [t0]; rw [search_go_right hxw, search_go_right hyw, search_go_right hzw, search_eq_here]
            have hO_z : search z t0 [] = some ⟨.empty, z, .node e w f,
                [.fromRight .empty y, .fromRight .empty x]⟩ := by
              dsimp only [t0]; rw [search_go_right hxz, search_go_right hyz, search_eq_here]
            have hO_x : search x t0 [] = some ⟨.empty, x, .node .empty y (.node .empty z (.node e w f)), []⟩ := by
              dsimp only [t0]; rw [search_eq_here]
            have hS1_z : search z t1 [] = some ⟨.node .empty y .empty, z, e,
                [.fromRight .empty x, .fromLeft w f]⟩ := by
              dsimp only [t1]; rw [search_go_left hzw, search_go_right hxz, search_eq_here]
            have hS2_x : search x t2 [] = some ⟨.empty, x, .node .empty y .empty,
                [.fromLeft z (.node e w f)]⟩ := by
              dsimp only [t2]; rw [search_go_left hxz, search_eq_here]
            have hs1 := trace_splay ht ht ht1 w _ _ hO_w hO_w rfl
            have hs2 := trace_splay ht1 ht ht2 z _ _ hS1_z hO_z rfl
            have hs3 := trace_splay ht2 ht ht_dst x _ _ hS2_x hO_x rfl
            have hr0 := trace_rot ht_dst ht hrot_final
            exact ⟨(((1 + 3) + (1 + 2)) + (1 + 0)) + 1, by omega, ((hs1.trans hs2).trans hs3).trans hr0⟩

-- Simulate a full RestrChain from (t, t) to (t', t') with cost ≤ 11 * k
private lemma trace_sync_chain {n : ℕ} (hn : 4 ≤ n) {t t' : BST (Fin n)} (ht : IsBST t)
    {k : ℕ} (hch : RestrChain t t' k) :
    ∃ c ≤ 11 * k, Trace t t t' t' c := by
  induction hch with
  | refl t => exact ⟨0, by omega, Trace.refl t t ht ht⟩
  | @cons t t₁ t₂ k hr _ ih =>
    obtain ⟨c₁, hc₁, htr₁⟩ := restrRot_trace hn ht hr
    obtain ⟨c₂, hc₂, htr₂⟩ := ih (rotation_isBST ht hr.toRotation)
    exact ⟨c₁ + c₂, by omega, htr₁.trans htr₂⟩

end WpcDynamicOptH1

/-- Linear-cost reset property on the product of splay and offline BST state spaces for `n ≥ 4`. -/
theorem OMA.solution : OMA.R_wpc_dynamic_optimality_R2.H1 := by
  refine ⟨78, fun n hn s o s' o' hs ho hs' ho' => ?_⟩
  obtain ⟨k₁, hk₁, hch₁⟩ := WpcDynamicOptH1.restrChain_between o s ho hs
  obtain ⟨k₂, hk₂, hch₂⟩ := WpcDynamicOptH1.restrChain_between s s' hs hs'
  obtain ⟨k₃, hk₃, hch₃⟩ := WpcDynamicOptH1.restrChain_between s' o' hs' ho'
  have htr₁ := WpcDynamicOptH1.trace_offline_chain s hs ho hch₁
  obtain ⟨c₂, hc₂, htr₂⟩ := WpcDynamicOptH1.trace_sync_chain hn hs hch₂
  have htr₃ := WpcDynamicOptH1.trace_offline_chain s' hs' hs' hch₃
  obtain ⟨m, S, O, b, hS0, hO0, hSm, hOm, hbst, hsteps, hsum⟩ := (htr₁.trans (htr₂.trans htr₃)).to_seq
  refine ⟨m, S, O, b, hS0, hO0, hSm, hOm, hbst, hsteps, ?_⟩
  rw [hsum]
  omega
