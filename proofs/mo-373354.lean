import OMAStatements.S_mo_373354
import Mathlib

namespace OMA.MO373354

open OMA.S_mo_373354

def unpaint : PaintedTree → BinTree
  | PaintedTree.unpainted t => t
  | PaintedTree.painted l r => BinTree.node (unpaint l) (unpaint r)

def psi : PaintedTree → BinTree
  | PaintedTree.unpainted t => BinTree.node BinTree.leaf t
  | PaintedTree.painted l r => BinTree.node (psi l) (unpaint r)

def paint (m : Nat) : LTree → PaintedTree
  | LTree.leaf => PaintedTree.unpainted BinTree.leaf
  | LTree.node k l r =>
      if m < k then PaintedTree.painted (paint m l) (paint m r)
      else PaintedTree.unpainted (BinTree.node l.forget r.forget)

def isLeaf : LTree → Bool
  | LTree.leaf => true
  | LTree.node _ _ _ => false

def leftLevel : LTree → Nat
  | LTree.leaf => 0
  | LTree.node k l _ => if isLeaf l then k else leftLevel l

def theta0 (m : Nat) : LTree → PaintedTree
  | LTree.leaf => PaintedTree.unpainted BinTree.leaf
  | LTree.node _ l r =>
      if isLeaf l then PaintedTree.unpainted r.forget
      else PaintedTree.painted (theta0 m l) (paint m r)

def theta (t : LTree) : PaintedTree := theta0 (leftLevel t) t

def inner : BinTree → Nat
  | BinTree.leaf => 0
  | BinTree.node l r => inner l + inner r + 1

def pcount : PaintedTree → Nat
  | PaintedTree.unpainted _ => 0
  | PaintedTree.painted l r => pcount l + pcount r + 1

def ucount : PaintedTree → Nat
  | PaintedTree.unpainted t => inner t
  | PaintedTree.painted l r => ucount l + ucount r

def lab : BinTree → Nat → LTree
  | BinTree.leaf, _ => LTree.leaf
  | BinTree.node l r, c => LTree.node (c + inner l + inner r) (lab l c) (lab r (c + inner l))

def labP : PaintedTree → Nat → Nat → LTree
  | PaintedTree.unpainted t, c, _ => lab t c
  | PaintedTree.painted l r, c, d =>
      LTree.node (d + pcount l + pcount r) (labP l c d) (labP r (c + ucount l) (d + pcount l))

def sec : PaintedTree → Nat → Nat → Nat → LTree
  | PaintedTree.unpainted t, c, _, kv => LTree.node kv LTree.leaf (lab t c)
  | PaintedTree.painted l r, c, d, kv =>
      LTree.node (d + pcount l + pcount r) (sec l c d kv) (labP r (c + ucount l) (d + pcount l))

theorem leavesL_pos (t : LTree) : 0 < t.leaves := by
  induction t with
  | leaf => simp [LTree.leaves]
  | node k l r ihl ihr => simp only [LTree.leaves]; omega

theorem leavesB_pos (t : BinTree) : 0 < t.leaves := by
  induction t with
  | leaf => simp [BinTree.leaves]
  | node l r ihl ihr => simp only [BinTree.leaves]; omega

theorem forget_leaves (t : LTree) : t.forget.leaves = t.leaves := by
  induction t with
  | leaf => rfl
  | node k l r ihl ihr => simp only [LTree.forget, BinTree.leaves, LTree.leaves, ihl, ihr]

theorem unpaint_leaves (p : PaintedTree) : (unpaint p).leaves = p.leaves := by
  induction p with
  | unpainted t => rfl
  | painted l r ihl ihr => simp only [unpaint, BinTree.leaves, PaintedTree.leaves, ihl, ihr]

theorem psi_leaves (p : PaintedTree) : (psi p).leaves = p.leaves + 1 := by
  induction p with
  | unpainted t => simp only [psi, BinTree.leaves, PaintedTree.leaves]; omega
  | painted l r ihl ihr => simp only [psi, BinTree.leaves, PaintedTree.leaves, ihl, unpaint_leaves]; omega

theorem paint_leaves (m : Nat) (t : LTree) : (paint m t).leaves = t.leaves := by
  induction t with
  | leaf => rfl
  | node k l r ihl ihr =>
      simp only [paint]
      split
      · simp only [PaintedTree.leaves, LTree.leaves, ihl, ihr]
      · simp only [PaintedTree.leaves, BinTree.leaves, LTree.leaves, forget_leaves]

theorem unpaint_paint (m : Nat) (t : LTree) : unpaint (paint m t) = t.forget := by
  induction t with
  | leaf => rfl
  | node k l r ihl ihr =>
      simp only [paint]
      split
      · simp only [unpaint, LTree.forget, ihl, ihr]
      · simp only [unpaint, LTree.forget]

theorem theta0_leafL (m k : Nat) (r : LTree) :
    theta0 m (LTree.node k LTree.leaf r) = PaintedTree.unpainted r.forget := rfl

theorem theta0_node (m k : Nat) (l r : LTree) (h : isLeaf l = false) :
    theta0 m (LTree.node k l r) = PaintedTree.painted (theta0 m l) (paint m r) := by
  simp [theta0, h]

theorem leftLevel_node (k : Nat) (l r : LTree) (h : isLeaf l = false) :
    leftLevel (LTree.node k l r) = leftLevel l := by
  simp [leftLevel, h]

theorem theta0_leaves (m : Nat) (t : LTree) (h : 2 ≤ t.leaves) :
    (theta0 m t).leaves + 1 = t.leaves := by
  induction t with
  | leaf => simp [LTree.leaves] at h
  | node k l r ihl ihr =>
      cases l with
      | leaf =>
          rw [theta0_leafL]
          simp only [PaintedTree.leaves, LTree.leaves, forget_leaves]
          omega
      | node k' l' r' =>
          have h2 : 2 ≤ (LTree.node k' l' r').leaves := by
            have := leavesL_pos l'
            have := leavesL_pos r'
            simp only [LTree.leaves]; omega
          have ih := ihl h2
          rw [theta0_node _ _ _ _ rfl]
          simp only [PaintedTree.leaves, paint_leaves]
          simp only [LTree.leaves] at ih ⊢
          omega

theorem psi_theta0 (m : Nat) (t : LTree) (h : 2 ≤ t.leaves) : psi (theta0 m t) = t.forget := by
  induction t with
  | leaf => simp [LTree.leaves] at h
  | node k l r ihl ihr =>
      cases l with
      | leaf => rw [theta0_leafL]; rfl
      | node k' l' r' =>
          have h2 : 2 ≤ (LTree.node k' l' r').leaves := by
            have := leavesL_pos l'
            have := leavesL_pos r'
            simp only [LTree.leaves]; omega
          rw [theta0_node _ _ _ _ rfl]
          show BinTree.node (psi (theta0 m (LTree.node k' l' r'))) (unpaint (paint m r)) = _
          rw [ihl h2, unpaint_paint]
          rfl

theorem psi_surj (b : BinTree) (h : 2 ≤ b.leaves) : ∃ p, psi p = b := by
  induction b with
  | leaf => simp [BinTree.leaves] at h
  | node l r ihl ihr =>
      cases l with
      | leaf => exact ⟨PaintedTree.unpainted r, rfl⟩
      | node l' r' =>
          have h2 : 2 ≤ (BinTree.node l' r').leaves := by
            have := leavesB_pos l'
            have := leavesB_pos r'
            simp only [BinTree.leaves]; omega
          obtain ⟨p, hp⟩ := ihl h2
          refine ⟨PaintedTree.painted p (PaintedTree.unpainted r), ?_⟩
          show BinTree.node (psi p) r = _
          rw [hp]

theorem inner_leaves (t : BinTree) : inner t + 1 = t.leaves := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => simp only [inner, BinTree.leaves]; omega

theorem count_leaves (p : PaintedTree) : ucount p + pcount p + 1 = p.leaves := by
  induction p with
  | unpainted t =>
      have := inner_leaves t
      simp only [ucount, pcount, PaintedTree.leaves]; omega
  | painted l r ihl ihr => simp only [ucount, pcount, PaintedTree.leaves]; omega

theorem lab_forget (t : BinTree) (c : Nat) : (lab t c).forget = t := by
  induction t generalizing c with
  | leaf => rfl
  | node l r ihl ihr => simp only [lab, LTree.forget, ihl, ihr]

theorem lab_leaves (t : BinTree) (c : Nat) : (lab t c).leaves = t.leaves := by
  rw [← forget_leaves, lab_forget]

theorem lab_labels (t : BinTree) (c x : Nat) :
    x ∈ (lab t c).labels ↔ c ≤ x ∧ x < c + inner t := by
  induction t generalizing c with
  | leaf =>
      constructor
      · intro h; exact absurd h (by simp [lab, LTree.labels])
      · intro h; simp only [inner] at h; omega
  | node l r ihl ihr =>
      simp only [lab, LTree.labels, inner, List.mem_append, List.mem_cons, ihl, ihr]
      omega

theorem lab_nodup (t : BinTree) (c : Nat) : (lab t c).labels.Nodup := by
  induction t generalizing c with
  | leaf => simp [lab, LTree.labels]
  | node l r ihl ihr =>
      simp only [lab, LTree.labels]
      rw [List.nodup_append]
      refine ⟨ihl c, List.nodup_cons.mpr ⟨?_, ihr _⟩, ?_⟩
      · rw [lab_labels]; omega
      · intro a ha b hb
        rw [lab_labels] at ha
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · rw [lab_labels] at hb; omega

theorem lab_dec (t : BinTree) (c : Nat) : (lab t c).IsDecreasing := by
  induction t generalizing c with
  | leaf => simp [lab, LTree.IsDecreasing]
  | node l r ihl ihr =>
      simp only [lab, LTree.IsDecreasing]
      refine ⟨?_, ?_, ihl c, ihr _⟩
      · intro x hx; rw [lab_labels] at hx; omega
      · intro x hx; rw [lab_labels] at hx; omega

theorem paint_lab (t : BinTree) (c m : Nat) (h : c + inner t ≤ m) :
    paint m (lab t c) = PaintedTree.unpainted t := by
  cases t with
  | leaf => rfl
  | node l r =>
      simp only [inner] at h
      simp only [lab, paint]
      rw [if_neg (by omega)]
      simp only [lab_forget]

theorem labP_leaves (p : PaintedTree) (c d : Nat) : (labP p c d).leaves = p.leaves := by
  induction p generalizing c d with
  | unpainted t => exact lab_leaves t c
  | painted l r ihl ihr => simp only [labP, LTree.leaves, PaintedTree.leaves, ihl, ihr]

theorem labP_labels (p : PaintedTree) (c d x : Nat) :
    x ∈ (labP p c d).labels ↔ (c ≤ x ∧ x < c + ucount p) ∨ (d ≤ x ∧ x < d + pcount p) := by
  induction p generalizing c d with
  | unpainted t => simp only [labP, lab_labels, ucount, pcount]; omega
  | painted l r ihl ihr =>
      simp only [labP, LTree.labels, List.mem_append, List.mem_cons, ihl, ihr, ucount, pcount]
      omega

theorem labP_nodup (p : PaintedTree) (c d : Nat) (h : c + ucount p ≤ d) :
    (labP p c d).labels.Nodup := by
  induction p generalizing c d with
  | unpainted t => exact lab_nodup t c
  | painted l r ihl ihr =>
      simp only [ucount] at h
      simp only [labP, LTree.labels]
      rw [List.nodup_append]
      refine ⟨ihl c d (by omega), List.nodup_cons.mpr ⟨?_, ihr _ _ (by omega)⟩, ?_⟩
      · rw [labP_labels]; omega
      · intro a ha b hb
        rw [labP_labels] at ha
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · rw [labP_labels] at hb; omega

theorem labP_dec (p : PaintedTree) (c d : Nat) (h : c + ucount p ≤ d) :
    (labP p c d).IsDecreasing := by
  induction p generalizing c d with
  | unpainted t => exact lab_dec t c
  | painted l r ihl ihr =>
      simp only [ucount] at h
      simp only [labP, LTree.IsDecreasing]
      refine ⟨?_, ?_, ihl c d (by omega), ihr _ _ (by omega)⟩
      · intro x hx; rw [labP_labels] at hx; omega
      · intro x hx; rw [labP_labels] at hx; omega

theorem paint_labP (p : PaintedTree) (c d m : Nat) (h1 : c + ucount p ≤ m) (h2 : m < d) :
    paint m (labP p c d) = p := by
  induction p generalizing c d with
  | unpainted t => exact paint_lab t c m h1
  | painted l r ihl ihr =>
      simp only [ucount] at h1
      simp only [labP, paint]
      rw [if_pos (by omega), ihl c d (by omega) h2, ihr _ _ (by omega) (by omega)]

theorem sec_not_leaf (p : PaintedTree) (c d kv : Nat) : isLeaf (sec p c d kv) = false := by
  cases p <;> rfl

theorem sec_leaves (p : PaintedTree) (c d kv : Nat) : (sec p c d kv).leaves = p.leaves + 1 := by
  induction p generalizing c d with
  | unpainted t => simp only [sec, LTree.leaves, lab_leaves, PaintedTree.leaves]; omega
  | painted l r ihl ihr => simp only [sec, LTree.leaves, PaintedTree.leaves, ihl, labP_leaves]; omega

theorem sec_labels (p : PaintedTree) (c d kv x : Nat) :
    x ∈ (sec p c d kv).labels ↔
      (c ≤ x ∧ x < c + ucount p) ∨ x = kv ∨ (d ≤ x ∧ x < d + pcount p) := by
  induction p generalizing c d with
  | unpainted t =>
      simp only [sec, LTree.labels, List.nil_append, List.mem_cons, lab_labels, ucount, pcount]
      omega
  | painted l r ihl ihr =>
      simp only [sec, LTree.labels, List.mem_append, List.mem_cons, ihl, labP_labels, ucount, pcount]
      omega

theorem sec_nodup (p : PaintedTree) (c d kv : Nat) (h1 : c + ucount p ≤ kv) (h2 : kv < d) :
    (sec p c d kv).labels.Nodup := by
  induction p generalizing c d with
  | unpainted t =>
      simp only [ucount] at h1
      simp only [sec, LTree.labels, List.nil_append]
      refine List.nodup_cons.mpr ⟨?_, lab_nodup t c⟩
      rw [lab_labels]; omega
  | painted l r ihl ihr =>
      simp only [ucount] at h1
      simp only [sec, LTree.labels]
      rw [List.nodup_append]
      refine ⟨ihl c d (by omega) h2, List.nodup_cons.mpr ⟨?_, labP_nodup _ _ _ (by omega)⟩, ?_⟩
      · rw [labP_labels]; omega
      · intro a ha b hb
        rw [sec_labels] at ha
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · rw [labP_labels] at hb; omega

theorem sec_dec (p : PaintedTree) (c d kv : Nat) (h1 : c + ucount p ≤ kv) (h2 : kv < d) :
    (sec p c d kv).IsDecreasing := by
  induction p generalizing c d with
  | unpainted t =>
      simp only [ucount] at h1
      simp only [sec, LTree.IsDecreasing]
      refine ⟨?_, ?_, ?_, lab_dec t c⟩
      · intro x hx; simp [LTree.labels] at hx
      · intro x hx; rw [lab_labels] at hx; omega
      · trivial
  | painted l r ihl ihr =>
      simp only [ucount] at h1
      simp only [sec, LTree.IsDecreasing]
      refine ⟨?_, ?_, ihl c d (by omega) h2, labP_dec _ _ _ (by omega)⟩
      · intro x hx; rw [sec_labels] at hx; omega
      · intro x hx; rw [labP_labels] at hx; omega

theorem leftLevel_sec (p : PaintedTree) (c d kv : Nat) : leftLevel (sec p c d kv) = kv := by
  induction p generalizing c d with
  | unpainted t => rfl
  | painted l r ihl ihr =>
      show leftLevel (LTree.node _ (sec l c d kv) _) = kv
      rw [leftLevel_node _ _ _ (sec_not_leaf l c d kv)]
      exact ihl c d

theorem theta0_sec (p : PaintedTree) (c d kv : Nat) (h1 : c + ucount p ≤ kv) (h2 : kv < d) :
    theta0 kv (sec p c d kv) = p := by
  induction p generalizing c d with
  | unpainted t =>
      show PaintedTree.unpainted (lab t c).forget = PaintedTree.unpainted t
      rw [lab_forget]
  | painted l r ihl ihr =>
      simp only [ucount] at h1
      show theta0 kv (LTree.node _ (sec l c d kv) (labP r (c + ucount l) (d + pcount l))) =
        PaintedTree.painted l r
      rw [theta0_node _ _ _ _ (sec_not_leaf l c d kv), ihl c d (by omega) h2,
        paint_labP r _ _ kv (by omega) (by omega)]

theorem theta_sec (p : PaintedTree) : theta (sec p 0 (ucount p + 1) (ucount p)) = p := by
  unfold theta
  rw [leftLevel_sec]
  exact theta0_sec p 0 _ _ (by omega) (by omega)

theorem sec_valid (p : PaintedTree) : (sec p 0 (ucount p + 1) (ucount p)).IsValid p.leaves := by
  unfold LTree.IsValid
  refine ⟨sec_leaves p _ _ _, sec_dec p _ _ _ (by omega) (by omega),
    sec_nodup p _ _ _ (by omega) (by omega), ?_⟩
  intro x
  rw [sec_labels]
  have := count_leaves p
  omega

theorem leavesL_eq_one (t : LTree) (h : t.leaves = 1) : t = LTree.leaf := by
  cases t with
  | leaf => rfl
  | node k l r =>
      have := leavesL_pos l
      have := leavesL_pos r
      simp only [LTree.leaves] at h; omega

theorem leavesL_eq_two (t : LTree) (h : t.leaves = 2) : ∃ a, t = LTree.node a LTree.leaf LTree.leaf := by
  cases t with
  | leaf => simp [LTree.leaves] at h
  | node k l r =>
      have hl := leavesL_pos l
      have hr := leavesL_pos r
      simp only [LTree.leaves] at h
      obtain rfl := leavesL_eq_one l (by omega)
      obtain rfl := leavesL_eq_one r (by omega)
      exact ⟨k, rfl⟩

theorem leavesL_eq_three (t : LTree) (h : t.leaves = 3) :
    ∃ a b, t = LTree.node a (LTree.node b LTree.leaf LTree.leaf) LTree.leaf ∨
      t = LTree.node a LTree.leaf (LTree.node b LTree.leaf LTree.leaf) := by
  cases t with
  | leaf => simp [LTree.leaves] at h
  | node k l r =>
      have hl := leavesL_pos l
      have hr := leavesL_pos r
      simp only [LTree.leaves] at h
      rcases (by omega : (l.leaves = 1 ∧ r.leaves = 2) ∨ (l.leaves = 2 ∧ r.leaves = 1)) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl := leavesL_eq_one l h1
        obtain ⟨b, rfl⟩ := leavesL_eq_two r h2
        exact ⟨k, b, Or.inr rfl⟩
      · obtain ⟨b, rfl⟩ := leavesL_eq_two l h1
        obtain rfl := leavesL_eq_one r h2
        exact ⟨k, b, Or.inl rfl⟩

theorem valid3 (t : LTree) (h : t.IsValid 3) :
    t = LTree.node 2 (LTree.node 1 (LTree.node 0 LTree.leaf LTree.leaf) LTree.leaf) LTree.leaf ∨
    t = LTree.node 2 (LTree.node 1 LTree.leaf (LTree.node 0 LTree.leaf LTree.leaf)) LTree.leaf ∨
    t = LTree.node 2 (LTree.node 0 LTree.leaf LTree.leaf) (LTree.node 1 LTree.leaf LTree.leaf) ∨
    t = LTree.node 2 (LTree.node 1 LTree.leaf LTree.leaf) (LTree.node 0 LTree.leaf LTree.leaf) ∨
    t = LTree.node 2 LTree.leaf (LTree.node 1 (LTree.node 0 LTree.leaf LTree.leaf) LTree.leaf) ∨
    t = LTree.node 2 LTree.leaf (LTree.node 1 LTree.leaf (LTree.node 0 LTree.leaf LTree.leaf)) := by
  obtain ⟨h4, hdec, hnd, hlab⟩ := h
  cases t with
  | leaf => simp [LTree.leaves] at h4
  | node k l r =>
    have hl := leavesL_pos l
    have hr := leavesL_pos r
    simp only [LTree.leaves] at h4
    have hk : k < 3 := (hlab k).mp (by simp [LTree.labels])
    rcases (by omega : (l.leaves = 1 ∧ r.leaves = 3) ∨ (l.leaves = 2 ∧ r.leaves = 2) ∨
        (l.leaves = 3 ∧ r.leaves = 1)) with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
    · obtain rfl := leavesL_eq_one l h1
      obtain ⟨a, b, rfl | rfl⟩ := leavesL_eq_three r h3
      · have ha : a < 3 := (hlab a).mp (by simp [LTree.labels])
        have hb : b < 3 := (hlab b).mp (by simp [LTree.labels])
        simp [LTree.IsDecreasing, LTree.labels] at hdec
        obtain rfl : k = 2 := by omega
        obtain rfl : a = 1 := by omega
        obtain rfl : b = 0 := by omega
        decide
      · have ha : a < 3 := (hlab a).mp (by simp [LTree.labels])
        have hb : b < 3 := (hlab b).mp (by simp [LTree.labels])
        simp [LTree.IsDecreasing, LTree.labels] at hdec
        obtain rfl : k = 2 := by omega
        obtain rfl : a = 1 := by omega
        obtain rfl : b = 0 := by omega
        decide
    · obtain ⟨a, rfl⟩ := leavesL_eq_two l h1
      obtain ⟨b, rfl⟩ := leavesL_eq_two r h3
      have ha : a < 3 := (hlab a).mp (by simp [LTree.labels])
      have hb : b < 3 := (hlab b).mp (by simp [LTree.labels])
      simp [LTree.IsDecreasing, LTree.labels] at hdec hnd
      obtain rfl : k = 2 := by omega
      rcases (by omega : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · obtain rfl := leavesL_eq_one r h3
      obtain ⟨a, b, rfl | rfl⟩ := leavesL_eq_three l h1
      · have ha : a < 3 := (hlab a).mp (by simp [LTree.labels])
        have hb : b < 3 := (hlab b).mp (by simp [LTree.labels])
        simp [LTree.IsDecreasing, LTree.labels] at hdec
        obtain rfl : k = 2 := by omega
        obtain rfl : a = 1 := by omega
        obtain rfl : b = 0 := by omega
        decide
      · have ha : a < 3 := (hlab a).mp (by simp [LTree.labels])
        have hb : b < 3 := (hlab b).mp (by simp [LTree.labels])
        simp [LTree.IsDecreasing, LTree.labels] at hdec
        obtain rfl : k = 2 := by omega
        obtain rfl : a = 1 := by omega
        obtain rfl : b = 0 := by omega
        decide

theorem valid_t1 : (LTree.node 3 (LTree.node 1 (LTree.node 0 LTree.leaf LTree.leaf) LTree.leaf)
    (LTree.node 2 LTree.leaf LTree.leaf)).IsValid 4 := by
  unfold LTree.IsValid
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [LTree.IsDecreasing, LTree.labels]
  · simp [LTree.labels]
  · intro x
    simp only [LTree.labels, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem valid_t2 : (LTree.node 3 (LTree.node 2 (LTree.node 0 LTree.leaf LTree.leaf) LTree.leaf)
    (LTree.node 1 LTree.leaf LTree.leaf)).IsValid 4 := by
  unfold LTree.IsValid
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [LTree.IsDecreasing, LTree.labels]
  · simp [LTree.labels]
  · intro x
    simp only [LTree.labels, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false]
    omega

end OMA.MO373354

open OMA.S_mo_373354 OMA.MO373354 in
theorem OMA.solution : type_of% @OMA.S_mo_373354.main := by
  have hθ : ∀ (n : Nat), 1 ≤ n → ∀ t : PermVertex n, (theta t.1).leaves = n := by
    intro n hn t
    obtain ⟨t, ht⟩ := t
    have h1 : t.leaves = n + 1 := by
      obtain ⟨h1, -⟩ := ht
      exact h1
    have h2 := theta0_leaves (leftLevel t) t (by omega)
    show (theta0 (leftLevel t) t).leaves = n
    omega
  have hψ : ∀ (n : Nat), ∀ p : MultVertex n, (psi p.1).leaves = n + 1 := by
    intro n p
    rw [psi_leaves, p.2]
  let θ : ∀ n : Nat, 1 ≤ n → PermVertex n → MultVertex n := fun n hn t => ⟨theta t.1, hθ n hn t⟩
  let ψ : ∀ n : Nat, 1 ≤ n → MultVertex n → AssocVertex n := fun n _ p => ⟨psi p.1, hψ n p⟩
  have hsurj : ∀ (n : Nat) (hn : 1 ≤ n), Function.Surjective (θ n hn) := by
    intro n hn p
    obtain ⟨p, hp⟩ := p
    subst hp
    exact ⟨⟨sec p 0 (ucount p + 1) (ucount p), sec_valid p⟩, Subtype.ext (theta_sec p)⟩
  refine ⟨θ, ψ, ?_, hsurj, ?_, ⟨?_, hsurj 3 (by decide)⟩, ?_, ?_⟩
  · intro n hn t
    obtain ⟨t, ht⟩ := t
    have h1 : t.leaves = n + 1 := by
      obtain ⟨h1, -⟩ := ht
      exact h1
    exact psi_theta0 (leftLevel t) t (by omega)
  · intro n hn b
    obtain ⟨b, hb⟩ := b
    obtain ⟨p, hp⟩ := psi_surj b (by omega)
    have h1 := psi_leaves p
    rw [hp] at h1
    exact ⟨⟨p, by omega⟩, Subtype.ext hp⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h' : theta a = theta b := congrArg Subtype.val h
    apply Subtype.ext
    show a = b
    rcases valid3 a ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases valid3 b hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd h' (by decide)
  · intro h
    have h2 := @h
      ⟨PaintedTree.painted (PaintedTree.unpainted BinTree.leaf)
        (PaintedTree.unpainted (BinTree.node BinTree.leaf BinTree.leaf)), rfl⟩
      ⟨PaintedTree.painted (PaintedTree.unpainted BinTree.leaf)
        (PaintedTree.painted (PaintedTree.unpainted BinTree.leaf) (PaintedTree.unpainted BinTree.leaf)), rfl⟩
      (Subtype.ext rfl)
    have h3 : PaintedTree.painted (PaintedTree.unpainted BinTree.leaf)
        (PaintedTree.unpainted (BinTree.node BinTree.leaf BinTree.leaf)) =
      PaintedTree.painted (PaintedTree.unpainted BinTree.leaf)
        (PaintedTree.painted (PaintedTree.unpainted BinTree.leaf) (PaintedTree.unpainted BinTree.leaf)) :=
      congrArg Subtype.val h2
    exact absurd h3 (by decide)
  · intro h
    have h2 := @h ⟨_, valid_t1⟩ ⟨_, valid_t2⟩ (Subtype.ext rfl)
    have h3 : LTree.node 3 (LTree.node 1 (LTree.node 0 LTree.leaf LTree.leaf) LTree.leaf)
        (LTree.node 2 LTree.leaf LTree.leaf) =
      LTree.node 3 (LTree.node 2 (LTree.node 0 LTree.leaf LTree.leaf) LTree.leaf)
        (LTree.node 1 LTree.leaf LTree.leaf) := congrArg Subtype.val h2
    exact absurd h3 (by decide)
