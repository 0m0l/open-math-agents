import OMAStatements.S_oeis_a080968

namespace OMA.X_oeis_a080968

open OMA.S_oeis_a080968

abbrev N (l r : BT) : BT := .node () l r
abbrev z : BT := .nil
abbrev e : BT := N z z
abbrev T := binaryReflect
abbrev P := planeReflect
abbrev app := forestAppend
abbrev stem (x : BT) := N x z

def size : BT → ℕ
  | .nil => 0
  | .node _ l r => size l + size r + 1

def left : BT → BT
  | .nil => z
  | .node _ l _ => l

def right : BT → BT
  | .nil => z
  | .node _ _ r => r

theorem size_eq_zero (s : BT) : size s = 0 ↔ s = z := by
  cases s <;> simp [size, z]

@[simp] theorem size_nil : size z = 0 := rfl
@[simp] theorem size_node (l r : BT) : size (N l r) = size l + size r + 1 := rfl
@[simp] theorem left_node (l r : BT) : left (N l r) = l := rfl
@[simp] theorem right_node (l r : BT) : right (N l r) = r := rfl
@[simp] theorem t_nil : T z = z := rfl
@[simp] theorem t_node (l r : BT) : T (N l r) = N (T r) (T l) := rfl
@[simp] theorem p_nil : P z = z := rfl
@[simp] theorem p_node (l r : BT) : P (N l r) = app (P r) (stem (P l)) := rfl
@[simp] theorem nil_app (s : BT) : app z s = s := rfl
@[simp] theorem node_app (l r s : BT) : app (N l r) s = N l (app r s) := rfl

@[simp] theorem app_nil (s : BT) : app s z = s := by
  induction s with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [ihr]

theorem app_assoc (u v w : BT) : app (app u v) w = app u (app v w) := by
  induction u with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [ihr]

@[simp] theorem size_app (u v : BT) : size (app u v) = size u + size v := by
  induction u with
  | nil => simp
  | node a l r ihl ihr => cases a; simp; omega

@[simp] theorem size_t (s : BT) : size (T s) = size s := by
  induction s with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [ihl, ihr]; omega

@[simp] theorem size_p (s : BT) : size (P s) = size s := by
  induction s with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [ihl, ihr]; omega

theorem p_app (u v : BT) : P (app u v) = app (P v) (P u) := by
  induction u with
  | nil => simp
  | node a l r ihl ihr => cases a; simp [ihr, app_assoc]

@[simp] theorem tt (s : BT) : T (T s) = s := by
  induction s with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [ihl, ihr]

@[simp] theorem pp (s : BT) : P (P s) = s := by
  induction s with
  | nil => rfl
  | node a l r ihl ihr => cases a; simp [p_app, ihl, ihr]

theorem size_left_lt {s : BT} (hs : s ≠ z) : size (left s) < size s := by
  cases s with
  | nil => contradiction
  | node a l r => cases a; simp

theorem p_left_lt_right (l r : BT) (hr : r ≠ z) :
    size (left (P (N l r))) < size r := by
  have hl : left (app (P r) (stem (P l))) = left (P r) := by
    have h : P r ≠ z := by
      intro he
      exact hr (by simpa using congrArg P he)
    cases hp : P r with
    | nil => exact (h hp).elim
    | node a l' r' => cases a; rfl
  rw [p_node, hl]
  have h : P r ≠ z := by
    intro he
    exact hr (by simpa using congrArg P he)
  simpa using size_left_lt h

theorem split_last {s : BT} (hs : s ≠ z) : ∃ u c : BT, s = app u (stem c) := by
  induction s with
  | nil => contradiction
  | node a l r ihl ihr =>
    cases a
    by_cases hr : r = z
    · subst r
      exact ⟨z, l, rfl⟩
    · obtain ⟨u, c, hu⟩ := ihr hr
      exact ⟨N l u, c, congrArg (N l) hu⟩

def leftApp : BT → BT → BT
  | .nil, v => v
  | .node _ l r, v => N (leftApp l v) r

@[simp] theorem leftApp_nil (v : BT) : leftApp z v = v := rfl
@[simp] theorem leftApp_node (l r v : BT) : leftApp (N l r) v = N (leftApp l v) r := rfl

@[simp] theorem size_leftApp (u v : BT) : size (leftApp u v) = size u + size v := by
  induction u with
  | nil => simp
  | node a l r ihl ihr => cases a; simp [ihl]; omega

theorem t_app (u v : BT) : T (app u v) = leftApp (T u) (T v) := by
  induction u with
  | nil => simp
  | node a l r ihl ihr => cases a; simp [ihr]

def Q (s : BT) : BT := T (P (T s))

@[simp] theorem q_nil : Q z = z := rfl

@[simp] theorem size_q (s : BT) : size (Q s) = size s := by
  simp [Q]

theorem q_node (l r : BT) : Q (N l r) = leftApp (Q l) (N z (Q r)) := by
  simp [Q, t_app]

theorem t_ne_nil {s : BT} (h : s ≠ z) : T s ≠ z := by
  intro he
  exact h (by simpa using congrArg T he)

theorem p_ne_nil {s : BT} (h : s ≠ z) : P s ≠ z := by
  intro he
  exact h (by simpa using congrArg P he)

theorem q_ne_nil {s : BT} (h : s ≠ z) : Q s ≠ z :=
  t_ne_nil (p_ne_nil (t_ne_nil h))

theorem q_left_bound {l r : BT} (hl : l ≠ z) :
    size r ≤ size (left (Q (N l r))) := by
  rw [q_node]
  have hq := q_ne_nil hl
  cases he : Q l with
  | nil => exact (hq he).elim
  | node a x y => cases a; simp; omega

theorem rttr {s : BT} (h : mapM (mapM s) = s) : P s = Q s := by
  simpa [mapM, Q] using (congrArg P h).symm

theorem commute_class {s : BT} (h : P s = Q s) : P (T s) = T (P s) := by
  simpa [Q] using (congrArg T h).symm

theorem commute_mirror {s : BT} (h : P s = Q s) : P (T s) = Q (T s) := by
  simpa [Q] using commute_class h

-- Reflecting plane trees reads the last sibling first. Both reflections
-- cannot agree when the root has two nonempty branches.
theorem root_unary {l r : BT} (h : P (N l r) = Q (N l r)) : l = z ∨ r = z := by
  by_contra! hz
  have hP := p_left_lt_right l r hz.2
  have hQ := q_left_bound (r := r) hz.1
  rw [h] at hP
  omega

theorem branch_node {l r : BT} {d : Option Direction}
    (h : branchReducedFrom d (N l r) = true) :
    branchReducedFrom (some .left) l = true ∧ branchReducedFrom (some .right) r = true := by
  unfold branchReducedFrom at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

theorem branch_left {l r : BT} (h : branchReducedFrom (some .left) (N l r) = true) :
    l = z ∨ r ≠ z := by
  unfold branchReducedFrom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem branch_right {l r : BT} (h : branchReducedFrom (some .right) (N l r) = true) :
    r = z ∨ l ≠ z := by
  unfold branchReducedFrom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem branch_t (s : BT) :
    branchReducedFrom none (T s) = branchReducedFrom none s ∧
    branchReducedFrom (some .left) (T s) = branchReducedFrom (some .right) s ∧
    branchReducedFrom (some .right) (T s) = branchReducedFrom (some .left) s := by
  induction s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | node a l r ihl ihr =>
    cases a
    have h (x : BT) : T x = z ↔ x = z := by
      constructor
      · intro h
        simpa using congrArg T h
      · intro h
        simp [h]
    simp only [t_node, branchReducedFrom, ihr.2.1, ihl.2.2, h, ne_eq]
    constructor
    · exact Bool.and_comm _ _
    · constructor <;> rw [Bool.and_assoc, Bool.and_assoc, Bool.and_comm
        (branchReducedFrom (some .right) r) (branchReducedFrom (some .left) l)]

theorem left_app_of_ne_nil {u : BT} (v : BT) (h : u ≠ z) :
    left (app u v) = left u := by
  cases u with
  | nil => contradiction
  | node a l r => cases a; rfl

theorem rightOnly_shape {r : BT}
    (h : P (N z r) = Q (N z r))
    (hbr : branchReducedFrom (some .right) r = true)
    (hr : r ≠ z) :
    r = e ∨ ∃ a : BT, a ≠ z ∧ r = N a e := by
  obtain ⟨u, c, hu⟩ := split_last hr
  have he : N (P c) (app (P u) e) = N z (Q r) := by
    calc
      _ = app (P r) e := by simp [hu, p_app]
      _ = P (N z r) := by simp
      _ = Q (N z r) := h
      _ = _ := by simp [q_node]
  have hc : P c = z := congrArg left he
  have hc' : c = z := by simpa using congrArg P hc
  subst c
  have hRest : app (P u) e = Q r := congrArg right he
  cases u with
  | nil => exact Or.inl hu
  | node a l s =>
    cases a
    have hrr : r = N l (app s e) := hu
    have hne : app s e ≠ z := by
      intro hzero
      have hs := congrArg size hzero
      simp at hs
    have hl : l ≠ z := (branch_right (hrr ▸ hbr)).resolve_left hne
    have hs : s = z := by
      by_contra hs
      have ha : size (left (app (P (N l s)) e)) < size s := by
        rw [left_app_of_ne_nil e (p_ne_nil (by simp))]
        exact p_left_lt_right l s hs
      have hb : size (app s e) ≤ size (left (Q r)) := by
        rw [hrr]
        exact q_left_bound hl
      rw [hRest] at ha
      simp at hb
      omega
    subst s
    exact Or.inr ⟨l, hl, hrr⟩

abbrev pad (n : ℕ) := symmetryTree (n + 1)

theorem pad_ne_nil (n : ℕ) : pad n ≠ z := by
  simp [symmetryTree, z]

theorem pad_next (n : ℕ) : T (stem (P (pad n))) = pad (n + 1) := rfl

def Twisted (n : ℕ) (a : BT) : Prop :=
  P (N (pad n) (T a)) = N (pad n) (T (P a))

theorem rightOnly_twisted {a : BT} (h : P (N z (N a e)) = Q (N z (N a e))) :
    Twisted 0 a := by
  have ht := commute_class h
  change P (T (N z (N a e))) = T (P (N z (N a e))) at ht
  have he : T e = e := rfl
  have he' : P e = e := rfl
  have ht' : stem (P (N e (T a))) = stem (N e (T (P a))) := by
    simpa [he, he'] using ht
  exact congrArg left ht'

-- Strip the two outer trees from the reflected forest. The size comparison
-- leaves at most one middle tree, which gives the next descent step.
theorem twisted_descent (n : ℕ) (a : BT) (ha : a ≠ z)
    (hb : branchReducedFrom (some .left) a = true) (h : Twisted n a) :
    (a = pad (n + 1) ∧ P (pad (n + 1)) = pad (n + 1)) ∨
      ∃ b : BT, b ≠ z ∧ branchReducedFrom (some .left) b = true ∧
        Twisted (n + 1) b ∧ a = N (pad (n + 1)) (T b) := by
  obtain ⟨u, c, hsplit⟩ := split_last (t_ne_nil ha)
  have hshape : N (P c) (app (P u) (stem (P (pad n)))) = N (pad n) (T (P a)) := by
    simpa [Twisted, hsplit, p_app] using h
  have hc : P c = pad n := congrArg left hshape
  have hc' : c = P (pad n) := by simpa using congrArg P hc
  subst c
  have htail : app (P u) (stem (P (pad n))) = T (P a) := congrArg right hshape
  have hA : a = leftApp (T u) (pad (n + 1)) := by
    simpa only [t_app, pad_next, tt] using congrArg T hsplit
  have hPA : P a = leftApp (T (P u)) (pad (n + 1)) := by
    simpa only [t_app, pad_next, tt] using (congrArg T htail).symm
  cases u with
  | nil =>
    have he : a = pad (n+1) := by simpa using hA
    have hf : P a = pad (n+1) := by simpa using hPA
    exact Or.inl ⟨he, he ▸ hf⟩
  | node lab b rest =>
    cases lab
    have hA' : a = N (leftApp (T rest) (pad (n + 1))) (T b) := by simpa using hA
    have hleft : leftApp (T rest) (pad (n + 1)) ≠ z := by
      intro hzero
      have hh := congrArg size hzero
      have hn : size (pad (n + 1)) ≠ 0 := mt (size_eq_zero _).mp (pad_ne_nil _)
      simp at hh
      omega
    have hchecked : branchReducedFrom (some .left)
        (N (leftApp (T rest) (pad (n + 1))) (T b)) = true := hA' ▸ hb
    have hTb : T b ≠ z := (branch_left hchecked).resolve_left hleft
    have hbne : b ≠ z := by
      rintro rfl
      exact hTb rfl
    have hr : rest = z := by
      by_contra hr
      have hs := p_left_lt_right (leftApp (T rest) (pad (n + 1))) (T b) hTb
      rw [← hA', size_t] at hs
      have hright : P rest ≠ z := p_ne_nil hr
      cases he : P rest with
      | nil => exact (hright he).elim
      | node lab x y =>
        cases lab
        simp [he] at hPA
        rw [hPA] at hs
        simp at hs
        omega
    subst rest
    have hA'' : a = N (pad (n+1)) (T b) := by simpa using hA'
    have hPA' : P a = N (pad (n+1)) (T (P b)) := by simpa using hPA
    have hb' : branchReducedFrom (some .left) b = true := by
      rw [← (branch_t b).2.2]
      exact (branch_node hchecked).2
    exact Or.inr ⟨b, hbne, hb', (by rw [Twisted, ← hA'', hPA']), hA''⟩

def NoReturn : Prop :=
  ∀ n : ℕ, P (symmetryTree n) = symmetryTree n → n ∈ ({0, 1, 2, 4} : Finset ℕ)

theorem symmetry_bound (nr : NoReturn) {n : ℕ}
    (h : P (pad (n + 1)) = pad (n + 1)) : n = 0 ∨ n = 2 := by
  have hn := nr (n+2) h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  omega

theorem no_large_twisted (nr : NoReturn) {n : ℕ} (hn : 3 ≤ n) {a : BT}
    (ha : a ≠ z) (hb : branchReducedFrom (some .left) a = true) (ht : Twisted n a) :
    False := by
  induction hs : size a using Nat.strong_induction_on generalizing a n with
  | h k ih =>
    rcases twisted_descent n a ha hb ht with he | ⟨b, hbn, hbr, htw, hA⟩
    · have h := symmetry_bound nr he.2
      omega
    · have hlt : size b < k := by rw [← hs, hA, size_node, size_t]; omega
      exact ih (size b) hlt (by omega) hbn hbr htw rfl

abbrev coreAtOne : BT := N (pad 2) (T (pad 3))

theorem twisted_at_two (nr : NoReturn) {a : BT}
    (ha : a ≠ z) (hb : branchReducedFrom (some .left) a = true) (ht : Twisted 2 a) :
    a = pad 3 := by
  rcases twisted_descent 2 a ha hb ht with he | ⟨b, hbn, hbr, htw, hA⟩
  · exact he.1
  · exact (no_large_twisted nr (by decide) hbn hbr htw).elim

theorem twisted_at_one (nr : NoReturn) {a : BT}
    (ha : a ≠ z) (hb : branchReducedFrom (some .left) a = true) (ht : Twisted 1 a) :
    a = coreAtOne := by
  rcases twisted_descent 1 a ha hb ht with he | ⟨b, hbn, hbr, htw, hA⟩
  · have h := symmetry_bound nr he.2
    omega
  · rwa [twisted_at_two nr hbn hbr htw] at hA

theorem twisted_at_zero (nr : NoReturn) {a : BT}
    (ha : a ≠ z) (hb : branchReducedFrom (some .left) a = true) (ht : Twisted 0 a) :
    a = pad 1 ∨ a = N (pad 1) (T coreAtOne) := by
  rcases twisted_descent 0 a ha hb ht with he | ⟨b, hbn, hbr, htw, hA⟩
  · exact Or.inl he.1
  · exact Or.inr (hA.trans (congrArg (fun x => N (pad 1) (T x))
      (twisted_at_one nr hbn hbr htw)))

abbrev treeTwo : BT := N z e
abbrev treeFive : BT := N z (N (pad 1) e)
abbrev treeFourteen : BT := N z (N (N (pad 1) (T coreAtOne)) e)

def witnesses : Finset BT :=
  {treeTwo, T treeTwo, treeFive, T treeFive, treeFourteen, T treeFourteen}

theorem rightOnly_cases (nr : NoReturn) {s : BT} (hn : s ≠ z)
    (hb : branchReducedFrom none (N z s) = true) (h : P (N z s) = Q (N z s)) :
    N z s = treeTwo ∨ N z s = treeFive ∨ N z s = treeFourteen := by
  rcases rightOnly_shape h (branch_node hb).2 hn with rfl | ⟨a, hne, rfl⟩
  · exact Or.inl rfl
  · have hab := (branch_node (branch_node hb).2).1
    rcases twisted_at_zero nr hne hab (rightOnly_twisted h) with ha | ha
    · exact Or.inr (Or.inl (by rw [ha]))
    · exact Or.inr (Or.inr (by rw [ha]))

theorem contributes_mem (nr : NoReturn) (s : BT) (hs : contributesTwo s) :
    s ∈ witnesses := by
  obtain ⟨hb, hne, h₂⟩ := hs
  have h := rttr h₂
  cases s with
  | nil => exact (hne rfl).elim
  | node a l r =>
    cases a
    rcases root_unary h with rfl | rfl
    · have hr : r ≠ z := by rintro rfl; exact hne rfl
      rcases rightOnly_cases nr hr hb h with he | he | he
      all_goals change N z r ∈ witnesses; rw [he]; simp [witnesses]
    · have hl : l ≠ z := by rintro rfl; exact hne rfl
      have ht : P (N z (T l)) = Q (N z (T l)) := by simpa using commute_mirror h
      have hbt : branchReducedFrom none (N z (T l)) = true := by
        simpa only [t_node, t_nil] using (branch_t (stem l)).1.trans hb
      rcases rightOnly_cases nr (t_ne_nil hl) hbt ht with he | he | he
      all_goals
        have hs := congrArg T he
        simp only [t_node, tt, t_nil] at hs
        change N l z ∈ witnesses
        rw [hs]
        simp [witnesses]

theorem witnesses_contribute (s : BT) (hs : s ∈ witnesses) : contributesTwo s := by
  simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold contributesTwo; decide

theorem witnesses_card : witnesses.card = 6 := by decide

theorem count (nr : NoReturn) : Set.ncard {t : BT | contributesTwo t} = 6 := by
  have h : {t : BT | contributesTwo t} = (witnesses : Set BT) := by
    ext s
    exact ⟨contributes_mem nr s, witnesses_contribute s⟩
  rw [h, Set.ncard_coe_finset, witnesses_card]

end OMA.X_oeis_a080968

theorem OMA.solution : type_of% @OMA.S_oeis_a080968.main := by
  exact OMA.X_oeis_a080968.count
