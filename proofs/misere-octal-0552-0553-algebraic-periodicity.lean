import OMAStatements.S_misere_octal_0552_0553_algebraic_periodicity

open OMA.S_misere_octal_0552_0553_algebraic_periodicity

namespace D275Mis

inductive Q
  | e | a | b | ab | bb | abb | c | ac
  deriving DecidableEq

def qm : Q → Q → Q
  | .e, .e => .e
  | .e, .a => .a
  | .e, .b => .b
  | .e, .ab => .ab
  | .e, .bb => .bb
  | .e, .abb => .abb
  | .e, .c => .c
  | .e, .ac => .ac
  | .a, .e => .a
  | .a, .a => .e
  | .a, .b => .ab
  | .a, .ab => .b
  | .a, .bb => .abb
  | .a, .abb => .bb
  | .a, .c => .ac
  | .a, .ac => .c
  | .b, .e => .b
  | .b, .a => .ab
  | .b, .b => .bb
  | .b, .ab => .abb
  | .b, .bb => .b
  | .b, .abb => .ab
  | .b, .c => .ab
  | .b, .ac => .b
  | .ab, .e => .ab
  | .ab, .a => .b
  | .ab, .b => .abb
  | .ab, .ab => .bb
  | .ab, .bb => .ab
  | .ab, .abb => .b
  | .ab, .c => .b
  | .ab, .ac => .ab
  | .bb, .e => .bb
  | .bb, .a => .abb
  | .bb, .b => .b
  | .bb, .ab => .ab
  | .bb, .bb => .bb
  | .bb, .abb => .abb
  | .bb, .c => .abb
  | .bb, .ac => .bb
  | .abb, .e => .abb
  | .abb, .a => .bb
  | .abb, .b => .ab
  | .abb, .ab => .b
  | .abb, .bb => .abb
  | .abb, .abb => .bb
  | .abb, .c => .bb
  | .abb, .ac => .abb
  | .c, .e => .c
  | .c, .a => .ac
  | .c, .b => .ab
  | .c, .ab => .b
  | .c, .bb => .abb
  | .c, .abb => .bb
  | .c, .c => .bb
  | .c, .ac => .abb
  | .ac, .e => .ac
  | .ac, .a => .c
  | .ac, .b => .b
  | .ac, .ab => .ab
  | .ac, .bb => .bb
  | .ac, .abb => .abb
  | .ac, .c => .abb
  | .ac, .ac => .bb

theorem qm_comm (x y : Q) : qm x y = qm y x := by
  cases x <;> cases y <;> rfl

theorem qm_assoc (x y z : Q) : qm (qm x y) z = qm x (qm y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem qm_e (x : Q) : qm x .e = x := by cases x <;> rfl

def isP : Q → Bool
  | .a => true
  | .bb => true
  | _ => false

def cls : Nat → Q
  | 0 => .e | 1 => .a | 2 => .a | 3 => .a | 4 => .b | 5 => .b | 6 => .b
  | 7 => .a | 8 => .a | 9 => .c | 10 => .b | 11 => .b | 12 => .b | 13 => .c
  | 14 => .abb | 15 => .c | 16 => .b | 17 => .b | 18 => .b | 19 => .abb
  | n + 20 => if n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 then .b else .abb

theorem cls_per (n : Nat) : cls (n + 26) = cls (n + 20) := by
  have h : n + 26 = (n + 6) + 20 := by omega
  rw [h]
  simp only [cls]
  have h6 : (n + 6) % 6 = n % 6 := by omega
  rw [h6]

theorem cls_per' (m k : Nat) (hm : 20 ≤ m) (hk : k = m + 6) : cls k = cls m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 20 := ⟨m - 20, by omega⟩
  subst hk
  have : n + 20 + 6 = n + 26 := by omega
  rw [this, cls_per]

def phi : List Nat → Q
  | [] => .e
  | h :: t => qm (cls h) (phi t)

def tot : List Nat → Nat
  | [] => 0
  | h :: t => h + tot t

theorem tot_append (l m : List Nat) : tot (l ++ m) = tot l + tot m := by
  induction l with
  | nil => simp [tot]
  | cons h t ih => simp only [List.cons_append, tot, ih]; omega

theorem phi_append (l m : List Nat) : phi (l ++ m) = qm (phi l) (phi m) := by
  induction l with
  | nil => simp only [List.nil_append, phi]; cases phi m <;> rfl
  | cons h t ih => simp only [List.cons_append, phi, ih, qm_assoc]

theorem phi_mid (pre post new : List Nat) :
    phi (pre ++ new ++ post) = qm (phi (pre ++ post)) (phi new) := by
  rw [phi_append, phi_append, phi_append, qm_assoc, qm_comm (phi new) (phi post), ← qm_assoc]

theorem phi_one (pre post : List Nat) (h : Nat) :
    phi (pre ++ h :: post) = qm (phi (pre ++ post)) (cls h) := by
  have : pre ++ h :: post = pre ++ [h] ++ post := by simp
  rw [this, phi_mid]
  simp only [phi, qm_e]

def allQ : List Q := [.e, .a, .b, .ab, .bb, .abb, .c, .ac]

theorem mem_allQ (y : Q) : y ∈ allQ := by cases y <;> simp [allQ]

/-- `t` is a safe option class for a heap of class `x`. -/
def okP (x t : Q) : Bool := allQ.all (fun y => !(isP (qm y x)) || !(isP (qm y t)))

theorem okP_spec {x t : Q} (h : okP x t = true) (y : Q) (hy : isP (qm y x) = true) :
    isP (qm y t) = false := by
  unfold okP at h
  rw [List.all_eq_true] at h
  have := h y (mem_allQ y)
  rw [hy] at this
  simpa using this

theorem okSplit_base : ∀ a, a < 26 → ∀ b, b < 26 → 1 ≤ a → 1 ≤ b →
    okP (cls (a + b + 1)) (qm (cls a) (cls b)) = true ∧
    okP (cls (a + b + 2)) (qm (cls a) (cls b)) = true := by
  decide

theorem okSplit : ∀ n a b, a + b ≤ n → 1 ≤ a → 1 ≤ b →
    okP (cls (a + b + 1)) (qm (cls a) (cls b)) = true ∧
    okP (cls (a + b + 2)) (qm (cls a) (cls b)) = true := by
  intro n
  induction n with
  | zero => intro a b h ha hb; omega
  | succ n ih =>
    intro a b h ha hb
    by_cases hA : 26 ≤ a
    · have h1 := ih (a - 6) b (by omega) (by omega) hb
      rw [cls_per' (a - 6) a (by omega) (by omega),
        cls_per' (a - 6 + b + 1) (a + b + 1) (by omega) (by omega),
        cls_per' (a - 6 + b + 2) (a + b + 2) (by omega) (by omega)]
      exact h1
    · by_cases hB : 26 ≤ b
      · have h1 := ih a (b - 6) (by omega) ha (by omega)
        rw [cls_per' (b - 6) b (by omega) (by omega),
          cls_per' (a + (b - 6) + 1) (a + b + 1) (by omega) (by omega),
          cls_per' (a + (b - 6) + 2) (a + b + 2) (by omega) (by omega)]
        exact h1
      · exact okSplit_base a (by omega) b (by omega) ha hb

theorem okKeep_base : ∀ a, a < 26 → 1 ≤ a → okP (cls (a + 3)) (cls a) = true := by
  decide

theorem okKeep : ∀ a, 1 ≤ a → okP (cls (a + 3)) (cls a) = true := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro ha
    by_cases hA : 26 ≤ a
    · have h1 := ih (a - 6) (by omega) (by omega)
      rw [cls_per' (a - 6) a (by omega) (by omega),
        cls_per' (a - 6 + 3) (a + 3) (by omega) (by omega)]
      exact h1
    · exact okKeep_base a (by omega) ha

theorem heapMove_ok {g : Bool} {h : Nat} {new : List Nat} (hm : HeapMove g h new) :
    okP (cls h) (phi new) = true := by
  cases hm with
  | takeOne => decide
  | takeTwo => decide
  | takeThree => decide
  | splitOne _ a b ha hb =>
    simp only [phi, qm_e]
    exact (okSplit (a + b) a b (Nat.le_refl _) ha hb).1
  | splitTwo _ a b ha hb =>
    simp only [phi, qm_e]
    exact (okSplit (a + b) a b (Nat.le_refl _) ha hb).2
  | keepAfterThree _ a ha =>
    simp only [phi, qm_e]
    exact okKeep a ha

theorem heapMove_tot {g : Bool} {h : Nat} {new : List Nat} (hm : HeapMove g h new) :
    tot new < h := by
  cases hm <;> simp [tot] <;> omega

theorem move_tot {g : Bool} {u v : List Nat} (hm : Move g u v) : tot v < tot u := by
  obtain ⟨pre, post, new, h, rfl, rfl, hh⟩ := hm
  have := heapMove_tot hh
  simp only [tot_append, tot]
  omega

/-- L1: from a P-position every move leads to an N-position. -/
theorem move_PN {g : Bool} {u v : List Nat} (hm : Move g u v) (hu : isP (phi u) = true) :
    isP (phi v) = false := by
  obtain ⟨pre, post, new, h, rfl, rfl, hh⟩ := hm
  rw [phi_one] at hu
  rw [phi_mid]
  exact okP_spec (heapMove_ok hh) _ hu

/-! Menu of explicit moves for the existence part. -/

inductive Opt
  | take | keep | sp1 (s : Nat) | sp2 (s : Nat)

def optNew (h : Nat) : Opt → List Nat
  | .take => []
  | .keep => [h - 3]
  | .sp1 s => [s, h - 1 - s]
  | .sp2 s => [s, h - 2 - s]

def optValid (g : Bool) (h : Nat) : Opt → Bool
  | .take => h == 1 || h == 2 || (g && h == 3)
  | .keep => decide (4 ≤ h)
  | .sp1 s => decide (1 ≤ s) && decide (s + 2 ≤ h)
  | .sp2 s => decide (1 ≤ s) && decide (s + 3 ≤ h)

theorem optValid_move {g : Bool} {h : Nat} {o : Opt} (hv : optValid g h o = true) :
    HeapMove g h (optNew h o) := by
  cases o with
  | take =>
    simp only [optValid, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hv
    rcases hv with (rfl | rfl) | ⟨rfl, rfl⟩
    · exact HeapMove.takeOne g
    · exact HeapMove.takeTwo g
    · exact HeapMove.takeThree
  | keep =>
    simp only [optValid, decide_eq_true_eq] at hv
    have h' : h = (h - 3) + 3 := by omega
    simp only [optNew]
    rw [h']
    have : h - 3 + 3 - 3 = h - 3 := by omega
    rw [this]
    exact HeapMove.keepAfterThree g (h - 3) (by omega)
  | sp1 s =>
    simp only [optValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [optNew]
    have h' : h = s + (h - 1 - s) + 1 := by omega
    have hm := HeapMove.splitOne g s (h - 1 - s) (by omega) (by omega)
    rw [← h'] at hm
    exact hm
  | sp2 s =>
    simp only [optValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [optNew]
    have h' : h = s + (h - 2 - s) + 2 := by omega
    have hm := HeapMove.splitTwo g s (h - 2 - s) (by omega) (by omega)
    rw [← h'] at hm
    exact hm

def menu : List Opt :=
  [.take, .keep] ++ (List.range 13).map Opt.sp1 ++ (List.range 13).map Opt.sp2

def goodHY (g : Bool) (h : Nat) (y : Q) : Bool :=
  isP (qm y (cls h)) || menu.any (fun o => optValid g h o && isP (qm y (phi (optNew h o))))

theorem goodHY_spec {g : Bool} {h : Nat} {y : Q} (hg : goodHY g h y = true)
    (hy : isP (qm y (cls h)) = false) :
    ∃ new, HeapMove g h new ∧ isP (qm y (phi new)) = true := by
  unfold goodHY at hg
  rw [hy, Bool.false_or, List.any_eq_true] at hg
  obtain ⟨o, _, ho⟩ := hg
  rw [Bool.and_eq_true] at ho
  exact ⟨optNew h o, optValid_move ho.1, ho.2⟩

def goodAll (g : Bool) (h : Nat) : Bool := allQ.all (fun y => goodHY g h y)

theorem goodAll_base (g : Bool) : ∀ h, h < 48 → 12 ≤ h → goodAll g h = true := by
  cases g <;> decide

theorem goodAll_nine (g : Bool) : goodAll g 9 = true := by
  cases g <;> decide

theorem menu_mem {o : Opt} (ho : o ∈ menu) :
    o = .take ∨ o = .keep ∨ (∃ s, s < 13 ∧ o = .sp1 s) ∨ (∃ s, s < 13 ∧ o = .sp2 s) := by
  simp only [menu, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at ho
  rcases ho with ((h | h) | ⟨s, hs, h⟩) | ⟨s, hs, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨s, hs, h.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s, hs, h.symm⟩))

theorem any_congr' {α : Type} (l : List α) (f f' : α → Bool) (h : ∀ x ∈ l, f x = f' x) :
    l.any f = l.any f' := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.any_cons]
    rw [h x (List.mem_cons_self ..), ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem goodHY_per (g : Bool) (h : Nat) (hh : 42 ≤ h) (y : Q) :
    goodHY g (h + 6) y = goodHY g h y := by
  unfold goodHY
  rw [cls_per' h (h + 6) (by omega) rfl]
  congr 1
  apply any_congr'
  intro o ho
  rcases menu_mem ho with rfl | rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · simp only [optValid, optNew]
    have h1 : (h + 6 == 1) = false := by simp <;> omega
    have h2 : (h + 6 == 2) = false := by simp <;> omega
    have h3 : (h + 6 == 3) = false := by simp <;> omega
    have h1' : (h == 1) = false := by simp <;> omega
    have h2' : (h == 2) = false := by simp <;> omega
    have h3' : (h == 3) = false := by simp <;> omega
    rw [h1, h2, h3, h1', h2', h3']
  · simp only [optValid, optNew, phi]
    rw [cls_per' (h - 3) (h + 6 - 3) (by omega) (by omega)]
    have e1 : decide (4 ≤ h + 6) = true := by simp <;> omega
    have e2 : decide (4 ≤ h) = true := by simp <;> omega
    rw [e1, e2]
  · simp only [optValid, optNew, phi]
    rw [cls_per' (h - 1 - s) (h + 6 - 1 - s) (by omega) (by omega)]
    have e1 : decide (s + 2 ≤ h + 6) = true := by simp <;> omega
    have e2 : decide (s + 2 ≤ h) = true := by simp <;> omega
    rw [e1, e2]
  · simp only [optValid, optNew, phi]
    rw [cls_per' (h - 2 - s) (h + 6 - 2 - s) (by omega) (by omega)]
    have e1 : decide (s + 3 ≤ h + 6) = true := by simp <;> omega
    have e2 : decide (s + 3 ≤ h) = true := by simp <;> omega
    rw [e1, e2]

theorem goodAll_ge (g : Bool) : ∀ h, 12 ≤ h → goodAll g h = true := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro hh
    by_cases hb : h < 48
    · exact goodAll_base g h hb hh
    · have h1 := ih (h - 6) (by omega) (by omega)
      unfold goodAll at h1 ⊢
      rw [List.all_eq_true] at h1 ⊢
      intro y hy
      have := goodHY_per g (h - 6) (by omega) y
      have e : h - 6 + 6 = h := by omega
      rw [e] at this
      rw [this]
      exact h1 y hy

theorem goodAll_spec {g : Bool} {h : Nat} (hg : goodAll g h = true) (y : Q) :
    goodHY g h y = true := by
  unfold goodAll at hg
  rw [List.all_eq_true] at hg
  exact hg y (mem_allQ y)

def isN : Q → Bool
  | .c => false
  | .ac => false
  | _ => true

theorem phi_closed (S : Nat → Prop) (C : Q → Bool)
    (hS : ∀ h, S h → ∀ y, C y = true → C (qm (cls h) y) = true) (he : C .e = true) :
    ∀ l : List Nat, (∀ h ∈ l, S h) → C (phi l) = true := by
  intro l
  induction l with
  | nil => intro _; exact he
  | cons x t ih =>
    intro hl
    exact hS x (hl x (List.mem_cons_self ..)) _ (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))

theorem sub_mem {u pre post : List Nat} {h : Nat} (hu : u = pre ++ h :: post) :
    ∀ z ∈ pre ++ post, z ∈ u := by
  intro z hz
  subst hu
  simp only [List.mem_append, List.mem_cons] at hz ⊢
  rcases hz with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inr h1)

theorem use_heap {g : Bool} {u : List Nat} {h : Nat} (hmem : h ∈ u)
    (hgood : ∀ pre post, u = pre ++ h :: post → goodHY g h (phi (pre ++ post)) = true)
    (hu : isP (phi u) = false) : ∃ v, Move g u v ∧ isP (phi v) = true := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  have hg := hgood pre post hsplit
  have hy : isP (qm (phi (pre ++ post)) (cls h)) = false := by
    rw [← phi_one, ← hsplit]; exact hu
  obtain ⟨new, hm, hp⟩ := goodHY_spec hg hy
  refine ⟨pre ++ new ++ post, ⟨pre, post, new, h, hsplit, rfl, hm⟩, ?_⟩
  rw [phi_mid]; exact hp

theorem chkN (g : Bool) : ∀ h, h < 12 → (h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 10 ∨ h = 11) →
    allQ.all (fun y => !isN y || goodHY g h y) = true := by
  cases g <;> decide

theorem chk45 (g : Bool) : ∀ h, h < 6 → (h = 4 ∨ h = 5) →
    allQ.all (fun y => !isN y || y == .ab || goodHY g h y) = true := by
  cases g <;> decide

theorem chk123 (g : Bool) : ∀ h, h < 4 → 1 ≤ h →
    goodHY g h .e = true ∧ goodHY g h .a = true ∧ goodHY g h .bb = true := by
  cases g <;> decide

theorem allQ_spec {p : Q → Bool} (h : allQ.all p = true) (y : Q) : p y = true := by
  rw [List.all_eq_true] at h; exact h y (mem_allQ y)

theorem clsN : ∀ z, z < 12 → z ≠ 9 → (cls z = .e ∨ cls z = .a ∨ cls z = .b) := by decide

theorem clsA : ∀ z, z < 4 → (cls z = .e ∨ cls z = .a) := by decide

theorem exists_good {g : Bool} (u : List Nat) (hnz : ∃ h ∈ u, h ≠ 0)
    (hu : isP (phi u) = false) : ∃ v, Move g u v ∧ isP (phi v) = true := by
  by_cases hA : ∃ h ∈ u, h = 9 ∨ 12 ≤ h
  · obtain ⟨h, hm, h9⟩ := hA
    refine use_heap hm (fun pre post _ => ?_) hu
    rcases h9 with rfl | h12
    · exact goodAll_spec (goodAll_nine g) _
    · exact goodAll_spec (goodAll_ge g h h12) _
  have hsmall : ∀ h ∈ u, h < 12 ∧ h ≠ 9 := by
    intro h hm
    refine ⟨?_, ?_⟩
    · refine Classical.byContradiction fun hc => ?_; exact hA ⟨h, hm, Or.inr (by omega)⟩
    · intro hc; exact hA ⟨h, hm, Or.inl hc⟩
  have closN : ∀ l : List Nat, (∀ z ∈ l, z ∈ u) → isN (phi l) = true := by
    intro l hl
    refine phi_closed (fun z => z < 12 ∧ z ≠ 9) isN ?_ rfl l (fun z hz => hsmall z (hl z hz))
    intro z hz y hy
    rcases clsN z hz.1 hz.2 with h | h | h <;> rw [h] <;> revert hy <;> cases y <;> decide
  by_cases hB : ∃ h ∈ u, h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 10 ∨ h = 11
  · obtain ⟨h, hm, h6⟩ := hB
    refine use_heap hm (fun pre post hs => ?_) hu
    have hN := closN (pre ++ post) (sub_mem hs)
    have := allQ_spec (chkN g h (hsmall h hm).1 h6) (phi (pre ++ post))
    rw [hN] at this
    simpa using this
  have hsm5 : ∀ h ∈ u, h < 6 := by
    intro h hm
    have := hsmall h hm
    refine Classical.byContradiction fun hc => ?_
    exact hB ⟨h, hm, by omega⟩
  by_cases hC : ∃ h ∈ u, h = 4 ∨ h = 5
  · obtain ⟨h, hm, h45⟩ := hC
    obtain ⟨pre, post, hs⟩ := List.append_of_mem hm
    by_cases hab : phi (pre ++ post) = .ab
    · -- then some heap in {1,2,3}
      have hcl : cls h = .b := by rcases h45 with rfl | rfl <;> rfl
      have hphi : phi u = .abb := by rw [hs, phi_one, hab, hcl]; rfl
      have h123 : ∃ h1 ∈ u, 1 ≤ h1 ∧ h1 ≤ 3 := by
        refine Classical.byContradiction fun hc => ?_
        have hall : ∀ z ∈ u, z = 0 ∨ z = 4 ∨ z = 5 := by
          intro z hz
          have := hsm5 z hz
          refine Classical.byContradiction fun hzn => ?_
          exact hc ⟨z, hz, by omega, by omega⟩
        have := phi_closed (fun z => z = 0 ∨ z = 4 ∨ z = 5)
          (fun x => x == .e || x == .b || x == .bb) (by
            intro z hz y hy
            rcases hz with rfl | rfl | rfl <;> revert hy <;> cases y <;> decide) rfl u hall
        rw [hphi] at this
        exact absurd this (by decide)
      obtain ⟨h1, hm1, h1a, h1b⟩ := h123
      refine use_heap hm1 (fun pre1 post1 hs1 => ?_) hu
      have hc1 : cls h1 = .a := by
        have : h1 = 1 ∨ h1 = 2 ∨ h1 = 3 := by omega
        rcases this with rfl | rfl | rfl <;> rfl
      have hq : qm (phi (pre1 ++ post1)) .a = .abb := by
        rw [← hc1, ← phi_one, ← hs1, hphi]
      have hy : phi (pre1 ++ post1) = .bb := by
        revert hq; cases phi (pre1 ++ post1) <;> decide
      rw [hy]
      exact (chk123 g h1 (by omega) h1a).2.2
    · refine use_heap hm (fun pre' post' hs' => ?_) hu
      have hN := closN (pre' ++ post') (sub_mem hs')
      -- the decomposition may differ; recompute the condition for this decomposition
      have hu' : qm (phi (pre' ++ post')) (cls h) = qm (phi (pre ++ post)) (cls h) := by
        rw [← phi_one, ← phi_one, ← hs, ← hs']
      have hcl : cls h = .b := by rcases h45 with rfl | rfl <;> rfl
      rw [hcl] at hu'
      have hab' : phi (pre' ++ post') ≠ .ab := by
        intro hc
        rw [hc] at hu'
        apply hab
        revert hu'
        cases phi (pre ++ post) <;> decide
      have := allQ_spec (chk45 g h (by omega) h45) (phi (pre' ++ post'))
      rw [hN] at this
      have hne : (phi (pre' ++ post') == .ab) = false := by
        revert hab'; cases phi (pre' ++ post') <;> decide
      rw [hne] at this
      simpa using this
  · have hsm3 : ∀ h ∈ u, h < 4 := by
      intro h hm
      have := hsm5 h hm
      refine Classical.byContradiction fun hc => ?_
      exact hC ⟨h, hm, by omega⟩
    obtain ⟨h, hm, h0⟩ := hnz
    refine use_heap hm (fun pre post hs => ?_) hu
    have hea := phi_closed (fun z => z < 4) (fun x => x == .e || x == .a) (by
      intro z hz y hy
      rcases clsA z hz with h | h <;> rw [h] <;> revert hy <;> cases y <;> decide) rfl (pre ++ post) (fun z hz => hsm3 z (sub_mem hs z hz))
    have h4 := hsm3 h hm
    have hc := chk123 g h h4 (by omega)
    revert hea
    cases phi (pre ++ post) <;> intro hea <;> simp at hea
    · exact hc.1
    · exact hc.2.1

theorem heapMove_pos {g : Bool} {h : Nat} {new : List Nat} (hm : HeapMove g h new) : h ≠ 0 := by
  cases hm <;> omega

theorem exists_move (g : Bool) (h : Nat) (hh : h ≠ 0) : ∃ new, HeapMove g h new := by
  rcases (by omega : h = 1 ∨ h = 2 ∨ 3 ≤ h) with rfl | rfl | h3
  · exact ⟨[], HeapMove.takeOne g⟩
  · exact ⟨[], HeapMove.takeTwo g⟩
  · have e : h = 1 + (h - 2) + 1 := by omega
    have hm := HeapMove.splitOne g 1 (h - 2) (by omega) (by omega)
    rw [← e] at hm
    exact ⟨[1, h - 2], hm⟩

theorem phi_zero (u : List Nat) (hz : ¬ ∃ h ∈ u, h ≠ 0) : phi u = .e := by
  have := phi_closed (fun z => z = 0) (fun x => x == .e) (by
    intro z hz y hy; subst hz; revert hy; cases y <;> decide) rfl u (by
      intro z hzu; refine Classical.byContradiction fun hc => ?_; exact hz ⟨z, hzu, hc⟩)
  revert this; cases phi u <;> decide

theorem has_move {g : Bool} {u : List Nat} (hnz : ∃ h ∈ u, h ≠ 0) : ∃ v, Move g u v := by
  obtain ⟨h, hm, h0⟩ := hnz
  obtain ⟨pre, post, hs⟩ := List.append_of_mem hm
  obtain ⟨new, hn⟩ := exists_move g h h0
  exact ⟨pre ++ new ++ post, pre, post, new, h, hs, rfl, hn⟩

theorem move_nz {g : Bool} {u v : List Nat} (hm : Move g u v) : ∃ h ∈ u, h ≠ 0 := by
  obtain ⟨pre, post, new, h, rfl, rfl, hh⟩ := hm
  exact ⟨h, by simp, heapMove_pos hh⟩

theorem char (g : Bool) : ∀ n (u : List Nat), tot u < n →
    ((Losing g u ↔ isP (phi u) = true) ∧ (Winning g u ↔ isP (phi u) = false)) := by
  intro n
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    intro u hu
    have IH : ∀ v, Move g u v →
        ((Losing g v ↔ isP (phi v) = true) ∧ (Winning g v ↔ isP (phi v) = false)) :=
      fun v hm => ih v (by have := move_tot hm; omega)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hL
      cases hL with
      | ofAll _ hm hw =>
        cases hp : isP (phi u) with
        | true => rfl
        | false =>
          obtain ⟨v0, hv0⟩ := hm
          obtain ⟨v, hv, hpv⟩ := exists_good (g := g) u (move_nz hv0) hp
          have := (IH v hv).2.1 (hw v hv)
          rw [this] at hpv
          exact absurd hpv (by decide)
    · intro hp
      have hnz : ∃ h ∈ u, h ≠ 0 := by
        refine Classical.byContradiction fun hc => ?_
        rw [phi_zero u hc] at hp
        exact absurd hp (by decide)
      exact Losing.ofAll u (has_move hnz) (fun v hv => (IH v hv).2.2 (move_PN hv hp))
    · intro hW
      cases hW with
      | terminal _ hno =>
        by_cases hnz : ∃ h ∈ u, h ≠ 0
        · obtain ⟨v, hv⟩ := has_move (g := g) hnz
          exact absurd hv (hno v)
        · rw [phi_zero u hnz]; rfl
      | ofMove _ v hv hl =>
        have hpv := (IH v hv).1.1 hl
        cases hp : isP (phi u) with
        | false => rfl
        | true =>
          have := move_PN hv hp
          rw [this] at hpv
          exact absurd hpv (by decide)
    · intro hp
      by_cases hnz : ∃ h ∈ u, h ≠ 0
      · obtain ⟨v, hv, hpv⟩ := exists_good (g := g) u hnz hp
        exact Winning.ofMove u v hv ((IH v hv).1.2 hpv)
      · exact Winning.terminal u (fun v hv => hnz (move_nz hv))

theorem cls_sub6 (a : Nat) (ha : 22 ≤ a) : cls (a - 6) = cls a := by
  by_cases h : 26 ≤ a
  · exact (cls_per' (a - 6) a (by omega) (by omega)).symm
  · have : a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl

theorem pair_base : ∀ a, a < 29 → ∀ b, b < 29 → 22 ≤ a → 4 ≤ b →
    qm (cls a) (cls b) = qm (cls (a - 3)) (cls (b - 3)) := by
  decide

theorem pair : ∀ n a b, a + b ≤ n → 22 ≤ a → 4 ≤ b →
    qm (cls a) (cls b) = qm (cls (a - 3)) (cls (b - 3)) := by
  intro n
  induction n with
  | zero => intro a b h ha hb; omega
  | succ n ih =>
    intro a b h ha hb
    by_cases hA : 29 ≤ a
    · have h1 := ih (a - 6) b (by omega) (by omega) hb
      rw [cls_per' (a - 6) a (by omega) (by omega),
        cls_per' (a - 3 - 6) (a - 3) (by omega) (by omega)]
      have e : a - 6 - 3 = a - 3 - 6 := by omega
      rw [← e]; exact h1
    · by_cases hB : 29 ≤ b
      · have h1 := ih a (b - 6) (by omega) ha (by omega)
        rw [cls_per' (b - 6) b (by omega) (by omega),
          cls_per' (b - 3 - 6) (b - 3) (by omega) (by omega)]
        have e : b - 6 - 3 = b - 3 - 6 := by omega
        rw [← e]; exact h1
      · exact pair_base a (by omega) b (by omega) ha hb

theorem phi_reduce (a : Nat) (tail : List Nat) (ha : 22 ≤ a) :
    phi (reduce (a :: tail)) = phi (a :: tail) := by
  cases tail with
  | nil => simp only [reduce, phi]; rw [cls_sub6 a ha]
  | cons b rest =>
    simp only [reduce]
    by_cases hb : b < 4
    · rw [if_pos hb]; simp only [phi]; rw [cls_sub6 a ha]
    · rw [if_neg hb]; simp only [phi]
      rw [← qm_assoc, ← qm_assoc, pair (a + b) a b (Nat.le_refl _) ha (by omega)]

end D275Mis

open D275Mis in
theorem OMA.solution : type_of% @OMA.S_misere_octal_0552_0553_algebraic_periodicity.main := by
  intro g a tail ha _ _
  have key : ∀ l, Losing g l ↔ isP (phi l) = true :=
    fun l => (char g (tot l + 1) l (by omega)).1
  rw [key, key, phi_reduce a tail ha]
