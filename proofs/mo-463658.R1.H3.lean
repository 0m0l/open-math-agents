import OMAReductions.R_mo_463658_R1

namespace MO463658H3
open OMA.S_mo_463658 OMA.R_mo_463658_R1

-- ============================================================
-- Section A: Symmetry Reduction (arm → armTrue)
-- ============================================================

private def armTrue {w r : ℕ} (a : CellColouring w r) : Prop :=
  ∃ x y : ℕ, accessible a true (x, r + 1) (y, 2 * r + 1)

private def armFalse {w r : ℕ} (a : CellColouring w r) : Prop :=
  ∃ x y : ℕ, accessible a false (x, r) (y, 0)

private def flipCol {w r : ℕ} (a : CellColouring w r) : CellColouring w r :=
  fun x y => !(a x ⟨2 * r + 1 - y.1, by omega⟩)

private lemma flipCol_involutive {w r : ℕ} (a : CellColouring w r) :
    flipCol (flipCol a) = a := by
  funext x y
  simp only [flipCol, Bool.not_not]
  congr 1
  ext
  simp
  omega

private lemma colour_flipCol {w r : ℕ} (a : CellColouring w r) {p : Vertex}
    (h1 : 1 ≤ p.1) (h2 : p.1 ≤ w) (h3 : p.2 < 2 * r + 2) :
    colour (flipCol a) p.1 (2 * r + 1 - p.2) = !(colour a p.1 p.2) := by
  have hx : 0 < p.1 ∧ p.1 ≤ w := ⟨by omega, h2⟩
  have hy1 : 2 * r + 1 - p.2 < 2 * r + 2 := by omega
  have hy2 : p.2 < 2 * r + 2 := h3
  unfold colour
  rw [dif_pos hx, dif_pos hy1, dif_pos hx, dif_pos hy2]
  simp only [flipCol]
  congr 1
  apply congrArg (a ⟨p.1 - 1, _⟩)
  ext
  simp
  omega

private lemma adjacent_reflect (r : ℕ) {p q : Vertex} (hp : p.2 < 2 * r + 2) (hq : q.2 < 2 * r + 2) :
    adjacent p q → adjacent (p.1, 2 * r + 1 - p.2) (q.1, 2 * r + 1 - q.2) := by
  rintro (h | h | h | h) <;>
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩ <;> simp only [adjacent]
  · left; ext <;> omega
  · right; right; right; ext <;> omega
  · right; right; left; ext <;> omega
  · right; left; ext <;> omega

private lemma accessible_false_to_true {w r : ℕ} {a : CellColouring w r} {x y : ℕ}
    (h : accessible a false (x, r) (y, 0)) :
    accessible (flipCol a) true (x, r + 1) (y, 2 * r + 1) := by
  rcases h with ⟨hu, hv, hpath⟩
  have ref_in : ∀ {p : Vertex},
      (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = false) →
      (1 ≤ p.1 ∧ p.1 ≤ w ∧ 2 * r + 1 - p.2 < 2 * r + 2 ∧ colour (flipCol a) p.1 (2 * r + 1 - p.2) = true) := by
    intro p ⟨h1, h2, h3, hc⟩
    refine ⟨h1, h2, by omega, ?_⟩
    rw [colour_flipCol a h1 h2 h3, hc]
    rfl
  have hwalk : ∀ {v : Vertex},
      Relation.ReflTransGen (fun p q => (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = false) ∧
        (1 ≤ q.1 ∧ q.1 ≤ w ∧ q.2 < 2 * r + 2 ∧ colour a q.1 q.2 = false) ∧ adjacent p q) (x, r) v →
      Relation.ReflTransGen (fun p q => (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour (flipCol a) p.1 p.2 = true) ∧
        (1 ≤ q.1 ∧ q.1 ≤ w ∧ q.2 < 2 * r + 2 ∧ colour (flipCol a) q.1 q.2 = true) ∧ adjacent p q)
        (x, 2 * r + 1 - r) (v.1, 2 * r + 1 - v.2) := by
    intro v hv
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨hp, hq, hadj⟩
      apply Relation.ReflTransGen.tail ih
      exact ⟨ref_in hp, ref_in hq, adjacent_reflect r hp.2.2.1 hq.2.2.1 hadj⟩
  have hu' := ref_in hu
  have hv' := ref_in hv
  have hr1 : 2 * r + 1 - r = r + 1 := by omega
  have h01 : 2 * r + 1 - 0 = 2 * r + 1 := by omega
  rw [hr1] at hu'
  rw [h01] at hv'
  refine ⟨hu', hv', ?_⟩
  have hw := hwalk hpath
  rw [hr1, h01] at hw
  exact hw

private lemma accessible_true_to_false {w r : ℕ} {a : CellColouring w r} {x y : ℕ}
    (h : accessible (flipCol a) true (x, r + 1) (y, 2 * r + 1)) :
    accessible a false (x, r) (y, 0) := by
  rcases h with ⟨hu, hv, hpath⟩
  have ref_in : ∀ {p : Vertex},
      (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour (flipCol a) p.1 p.2 = true) →
      (1 ≤ p.1 ∧ p.1 ≤ w ∧ 2 * r + 1 - p.2 < 2 * r + 2 ∧ colour a p.1 (2 * r + 1 - p.2) = false) := by
    intro p ⟨h1, h2, h3, hc⟩
    refine ⟨h1, h2, by omega, ?_⟩
    have hcf := colour_flipCol (flipCol a) h1 h2 h3
    rw [flipCol_involutive, hc] at hcf
    simpa using hcf.symm
  have hwalk : ∀ {v : Vertex},
      Relation.ReflTransGen (fun p q => (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour (flipCol a) p.1 p.2 = true) ∧
        (1 ≤ q.1 ∧ q.1 ≤ w ∧ q.2 < 2 * r + 2 ∧ colour (flipCol a) q.1 q.2 = true) ∧ adjacent p q) (x, r + 1) v →
      Relation.ReflTransGen (fun p q => (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = false) ∧
        (1 ≤ q.1 ∧ q.1 ≤ w ∧ q.2 < 2 * r + 2 ∧ colour a q.1 q.2 = false) ∧ adjacent p q)
        (x, 2 * r + 1 - (r + 1)) (v.1, 2 * r + 1 - v.2) := by
    intro v hv
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨hp, hq, hadj⟩
      apply Relation.ReflTransGen.tail ih
      exact ⟨ref_in hp, ref_in hq, adjacent_reflect r hp.2.2.1 hq.2.2.1 hadj⟩
  have hu' := ref_in hu
  have hv' := ref_in hv
  have hr1 : 2 * r + 1 - (r + 1) = r := by omega
  have h01 : 2 * r + 1 - (2 * r + 1) = 0 := by omega
  rw [hr1] at hu'
  rw [h01] at hv'
  refine ⟨hu', hv', ?_⟩
  have hw := hwalk hpath
  rw [hr1, h01] at hw
  exact hw

private lemma armFalse_iff_armTrue_flipCol {w r : ℕ} (a : CellColouring w r) :
    armFalse a ↔ armTrue (flipCol a) := by
  constructor
  · rintro ⟨x, y, h⟩; exact ⟨x, y, accessible_false_to_true h⟩
  · rintro ⟨x, y, h⟩; exact ⟨x, y, accessible_true_to_false h⟩

private lemma count_arm_le_two_armTrue (w r : ℕ) :
    countEvent (@arm w r) ≤ 2 * countEvent (@armTrue w r) := by
  classical
  have hfalse : countEvent (@armFalse w r) = countEvent (@armTrue w r) := by
    unfold countEvent
    refine Finset.card_bij (fun a _ => flipCol a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact (armFalse_iff_armTrue_flipCol a).mp ha
    · intro a1 _ a2 _ h
      have h' := congrArg flipCol h
      simpa [flipCol_involutive] using h'
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨flipCol b, ?_, flipCol_involutive b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (armFalse_iff_armTrue_flipCol (flipCol b)).mpr (by simpa [flipCol_involutive] using hb)
  have hunion : countEvent (@arm w r) ≤ countEvent (@armTrue w r) + countEvent (@armFalse w r) := by
    unfold countEvent
    calc (Finset.univ.filter (@arm w r)).card
        ≤ ((Finset.univ.filter (@armTrue w r)) ∪ (Finset.univ.filter (@armFalse w r))).card := by
          apply Finset.card_le_card
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
          rcases ha with ⟨x, y, h | h⟩
          · left; exact ⟨x, y, h⟩
          · right; exact ⟨x, y, h⟩
      _ ≤ (Finset.univ.filter (@armTrue w r)).card + (Finset.univ.filter (@armFalse w r)).card :=
          Finset.card_union_le _ _
  omega

-- ============================================================
-- Section B: Lex-Min Shortest Arm Path
-- ============================================================

private def validV (w r : ℕ) (p : Vertex) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2

private def openV {w r : ℕ} (a : CellColouring w r) (p : Vertex) : Prop :=
  validV w r p ∧ colour a p.1 p.2 = true

private def isAdjList : List Vertex → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => adjacent u v ∧ isAdjList (v :: rest)

private lemma head?_append_left {α : Type*} {l1 : List α} (l2 : List α) (h : l1 ≠ []) :
    (l1 ++ l2).head? = l1.head? := by
  cases l1 with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private lemma getLast?_append_right {α : Type*} (l1 : List α) {l2 : List α} (h : l2 ≠ []) :
    (l1 ++ l2).getLast? = l2.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast h]
  rfl

private lemma getLast_append_right {α : Type*} (l1 : List α) {l2 : List α} (h : l2 ≠ []) :
    (l1 ++ l2).getLast (by simp [h]) = l2.getLast h := by
  cases l2 with
  | nil => exact absurd rfl h
  | cons y ys => simp

private lemma isAdjList_append_sing {l : List Vertex} {q : Vertex}
    (hne : l ≠ []) (hl : isAdjList l) (hadj : adjacent (l.getLast hne) q) :
    isAdjList (l ++ [q]) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hadj
      exact ⟨hadj, trivial⟩
    | cons b bs =>
      simp only [List.cons_append, isAdjList]
      refine ⟨hl.1, ih (List.cons_ne_nil b bs) hl.2 ?_⟩
      simpa using hadj

private lemma isAdjList_append {l1 l2 : List Vertex} (h1 : l1 ≠ []) (h2 : l2 ≠ [])
    (ha1 : isAdjList l1) (ha2 : isAdjList l2)
    (hadj : adjacent (l1.getLast h1) (l2.head h2)) :
    isAdjList (l1 ++ l2) := by
  induction l1 with
  | nil => exact absurd rfl h1
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => exact absurd rfl h2
      | cons c cs =>
        simp only [List.getLast_singleton, List.head_cons] at hadj
        exact ⟨hadj, ha2⟩
    | cons b bs =>
      simp only [List.cons_append, isAdjList]
      exact ⟨ha1.1, ih (List.cons_ne_nil b bs) ha1.2 (by simpa using hadj)⟩

private lemma isAdjList_iff_getElem (l : List Vertex) :
    isAdjList l ↔ ∀ i (hi : i + 1 < l.length), adjacent l[i] l[i + 1] := by
  induction l with
  | nil => simp [isAdjList]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isAdjList]
    | cons b bs =>
      simp only [isAdjList, ih]
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => exact hab
        | succ k => exact hrest k (by simpa using hi)
      · intro h
        refine ⟨h 0 (by simp), ?_⟩
        intro k hk
        exact h (k + 1) (by simpa using hk)

private lemma isAdjList_subseg {l : List Vertex} (hl : isAdjList l) (a m : ℕ) :
    isAdjList ((l.drop a).take m) := by
  rw [isAdjList_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  have hi1 : a + i + 1 < l.length := by omega
  have h1 : ((l.drop a).take m)[i]'(by simp; omega) = l[a + i]'(by omega) := by simp
  have h2 : ((l.drop a).take m)[i + 1]'(by simp; omega) = l[a + i + 1]'(by omega) := by
    simp [Nat.add_assoc]
  rw [h1, h2]
  exact hl (a + i) hi1

private lemma isAdjList_drop {l : List Vertex} (hl : isAdjList l) (a : ℕ) :
    isAdjList (l.drop a) := by
  have h := isAdjList_subseg hl a l.length
  rwa [List.take_of_length_le (by simp)] at h

private lemma isAdjList_take {l : List Vertex} (hl : isAdjList l) (m : ℕ) :
    isAdjList (l.take m) := by
  have h := isAdjList_subseg hl 0 m
  simpa using h

private def isArmPath {w r : ℕ} (a : CellColouring w r) (γ : List Vertex) : Prop :=
  γ ≠ [] ∧ (∀ p ∈ γ, openV a p) ∧ isAdjList γ ∧
  (∀ p ∈ γ.head?, p.2 = r + 1) ∧ (∀ p ∈ γ.getLast?, p.2 = 2 * r + 1)

private lemma exists_isArmPath {w r : ℕ} {a : CellColouring w r} (h : armTrue a) :
    ∃ γ, isArmPath a γ := by
  rcases h with ⟨x, y, hacc⟩
  unfold accessible at hacc
  rcases hacc with ⟨hu, _, hpath⟩
  let inside := fun p : Vertex => 1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = true
  have hinside_open : ∀ {p : Vertex}, inside p → openV a p := fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩
  have hwalk : ∀ {v : Vertex},
      Relation.ReflTransGen (fun p q => inside p ∧ inside q ∧ adjacent p q) (x, r + 1) v →
      ∃ γ : List Vertex, γ ≠ [] ∧ (∀ p ∈ γ, openV a p) ∧ isAdjList γ ∧
        γ.head? = some (x, r + 1) ∧ γ.getLast? = some v := by
    intro v hrt
    induction hrt with
    | refl =>
      refine ⟨[(x, r + 1)], by simp, ?_, trivial, rfl, rfl⟩
      intro p hp
      simp only [List.mem_singleton] at hp
      rw [hp]; exact hinside_open hu
    | @tail b c _ hbc ih =>
      rcases ih with ⟨γ, hne, hopen, hadj, hhead, hlast⟩
      refine ⟨γ ++ [c], by simp, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hopen p hp
        · simp only [List.mem_singleton] at hp
          rw [hp]; exact hinside_open hbc.2.1
      · apply isAdjList_append_sing hne hadj
        have hb : γ.getLast hne = b := by
          rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne]
          exact hlast
        rw [hb]; exact hbc.2.2
      · cases γ with
        | nil => exact absurd rfl hne
        | cons u us => simpa using hhead
      · simp
  rcases hwalk hpath with ⟨γ, hne, hopen, hadj, hhead, hlast⟩
  refine ⟨γ, hne, hopen, hadj, ?_, ?_⟩
  · intro p hp; rw [hhead] at hp; cases hp; rfl
  · intro p hp; rw [hlast] at hp; cases hp; rfl

private def vLtN (u v : Vertex) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)

private def listLtN : List Vertex → List Vertex → Prop
  | [], _ => False
  | _, [] => False
  | u :: us, v :: vs => (u = v ∧ listLtN us vs) ∨ vLtN u v

private lemma listLtN_append_right {u v suf1 suf2 : List Vertex}
    (h : listLtN u v) :
    listLtN (u ++ suf1) (v ++ suf2) := by
  induction u generalizing v with
  | nil => cases h
  | cons a as ih =>
    cases v with
    | nil => cases h
    | cons b bs =>
      rcases h with ⟨hab, hlt⟩ | hlt
      · left; exact ⟨hab, ih hlt⟩
      · right; exact hlt

private lemma listLtN_append_left {p u v : List Vertex} (h : listLtN u v) :
    listLtN (p ++ u) (p ++ v) := by
  induction p with
  | nil => exact h
  | cons a as ih => left; exact ⟨rfl, ih⟩

private def vKey (r : ℕ) (p : Vertex) : ℕ :=
  p.1 * (2 * r + 2) + p.2

private def listKey (w r : ℕ) (γ : List Vertex) : ℕ :=
  γ.foldl (fun acc p => acc * ((w + 1) * (2 * r + 2)) + vKey r p) 0

private lemma listKey_fold_mono {w r : ℕ} :
    ∀ {l1 l2 : List Vertex} {acc1 acc2 : ℕ},
      l1.length = l2.length →
      (∀ p ∈ l1, validV w r p) →
      acc1 < acc2 →
      l1.foldl (fun acc p => acc * ((w + 1) * (2 * r + 2)) + vKey r p) acc1 <
      l2.foldl (fun acc p => acc * ((w + 1) * (2 * r + 2)) + vKey r p) acc2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 acc1 acc2 hl _ hacc
    cases l2 <;> simp_all
  | cons p1 rest1 ih =>
    intro l2 acc1 acc2 hl hv hacc
    cases l2 with
    | nil => simp at hl
    | cons p2 rest2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.foldl_cons]
      apply ih hl (fun q hq => hv q (List.mem_cons_of_mem _ hq))
      have hp1 := hv p1 List.mem_cons_self
      have hk1 : vKey r p1 < (w + 1) * (2 * r + 2) := by
        rcases hp1 with ⟨_, hpw, hpr⟩
        unfold vKey
        nlinarith
      nlinarith

private lemma listKey_strictMono_aux {w r : ℕ} :
    ∀ (l1 l2 : List Vertex) (acc : ℕ),
      l1.length = l2.length →
      (∀ p ∈ l1, validV w r p) →
      (∀ p ∈ l2, validV w r p) →
      listLtN l1 l2 →
      l1.foldl (fun a p => a * ((w + 1) * (2 * r + 2)) + vKey r p) acc <
      l2.foldl (fun a p => a * ((w + 1) * (2 * r + 2)) + vKey r p) acc := by
  intro l1
  induction l1 with
  | nil => intro l2 _ _ _ _ hlt; cases hlt
  | cons p1 rest1 ih =>
    intro l2 acc hl hv1 hv2 hlt
    cases l2 with
    | nil => cases hlt
    | cons p2 rest2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.foldl_cons]
      rcases hlt with ⟨heq, hrest⟩ | hltv
      · subst heq
        exact ih rest2 _ hl (fun q hq => hv1 q (List.mem_cons_of_mem _ hq))
          (fun q hq => hv2 q (List.mem_cons_of_mem _ hq)) hrest
      · apply listKey_fold_mono hl (fun q hq => hv1 q (List.mem_cons_of_mem _ hq))
        have hp1 := hv1 p1 List.mem_cons_self
        have hp2 := hv2 p2 List.mem_cons_self
        have hvlt : vKey r p1 < vKey r p2 := by
          rcases hp1 with ⟨_, _, h1y⟩
          rcases hp2 with ⟨_, _, h2y⟩
          unfold vKey
          rcases hltv with h1x | ⟨hx, h12y⟩
          · nlinarith
          · rw [hx]; omega
        omega

private lemma listKey_strictMono {w r : ℕ} {l1 l2 : List Vertex}
    (hl : l1.length = l2.length) (hv1 : ∀ p ∈ l1, validV w r p)
    (hv2 : ∀ p ∈ l2, validV w r p) (hlt : listLtN l1 l2) :
    listKey w r l1 < listKey w r l2 :=
  listKey_strictMono_aux l1 l2 0 hl hv1 hv2 hlt

private lemma adjacent_y_diff {u v : Vertex} (h : adjacent u v) :
    v.2 ≤ u.2 + 1 ∧ u.2 ≤ v.2 + 1 := by
  rcases h with h | h | h | h <;> rcases Prod.ext_iff.mp h with ⟨_, h2⟩ <;> omega

private lemma isAdjList_y_bound : ∀ {γ : List Vertex},
    isAdjList γ →
    ∀ hne : γ ≠ [], (γ.getLast hne).2 ≤ (γ.head hne).2 + (γ.length - 1) := by
  intro γ
  induction γ with
  | nil => intro _ h; exact absurd rfl h
  | cons a rest ih =>
    intro hadj hne
    cases rest with
    | nil => simp
    | cons b bs =>
      have hsub := ih hadj.2 (List.cons_ne_nil b bs)
      have hy := adjacent_y_diff hadj.1
      simp only [List.getLast_cons (List.cons_ne_nil b bs), List.head_cons, List.length_cons] at hsub ⊢
      omega

private lemma exists_lexMin_armPath {w r : ℕ} {a : CellColouring w r} (h : armTrue a) :
    ∃ γ : List Vertex, isArmPath a γ ∧
      (∀ γ', isArmPath a γ' → γ.length ≤ γ'.length) ∧
      (∀ γ', isArmPath a γ' → γ'.length = γ.length → ¬ listLtN γ' γ) := by
  classical
  have hex : ∃ n, ∃ γ, isArmPath a γ ∧ γ.length = n := by
    rcases exists_isArmPath h with ⟨γ, hγ⟩
    exact ⟨γ.length, γ, hγ, rfl⟩
  let minLen := Nat.find hex
  have hminLen : ∃ γ, isArmPath a γ ∧ γ.length = minLen := Nat.find_spec hex
  have hexKey : ∃ k, ∃ γ, isArmPath a γ ∧ γ.length = minLen ∧ listKey w r γ = k := by
    rcases hminLen with ⟨γ, hγ, hl⟩
    exact ⟨listKey w r γ, γ, hγ, hl, rfl⟩
  let minKey := Nat.find hexKey
  rcases Nat.find_spec hexKey with ⟨γ, hγ, hlen, hkey⟩
  refine ⟨γ, hγ, ?_, ?_⟩
  · intro γ' hγ'
    rw [hlen]
    exact Nat.find_min' hex ⟨γ', hγ', rfl⟩
  · intro γ' hγ' hlen' hlt
    have hltKey : listKey w r γ' < listKey w r γ :=
      listKey_strictMono hlen' (fun p hp => (hγ'.2.1 p hp).1) (fun p hp => (hγ.2.1 p hp).1) hlt
    have hkmin : minKey ≤ listKey w r γ' :=
      Nat.find_min' hexKey ⟨γ', hγ', hlen'.trans hlen, rfl⟩
    omega

private def l1DistN (u v : Vertex) : ℕ :=
  (if u.1 ≥ v.1 then u.1 - v.1 else v.1 - u.1) +
  (if u.2 ≥ v.2 then u.2 - v.2 else v.2 - u.2)

private lemma l1DistN_le_one_eq_or_adj {u v : Vertex} (h : l1DistN u v ≤ 1) :
    u = v ∨ adjacent u v := by
  unfold l1DistN at h
  by_cases h0 : u = v
  · left; exact h0
  · right
    simp only [adjacent]
    by_cases h1 : u.1 ≥ v.1 <;> by_cases h2 : u.2 ≥ v.2 <;> simp only [h1, h2, ↓reduceIte] at h
    · have : (u.1 = v.1 + 1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 = v.2 + 1) := by
        by_contra hcon
        have : u = v := by ext <;> omega
        exact h0 this
      rcases this with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · right; right; left; ext <;> omega
      · right; right; right; ext <;> omega
    · have : u.1 = v.1 ∧ v.2 = u.2 + 1 := by omega
      right; left; ext <;> omega
    · have : v.1 = u.1 + 1 ∧ u.2 = v.2 := by omega
      left; ext <;> omega
    · have : (v.1 = u.1 + 1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ v.2 = u.2 + 1) := by omega
      rcases this with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left; ext <;> omega
      · right; left; ext <;> omega

private lemma min_armPath_len_ge {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) : r + 1 ≤ γ.length := by
  rcases hγ with ⟨hne, _, hadj, hhead, hlast⟩
  have h1 : (γ.head hne).2 = r + 1 := hhead _ (by simp [List.head?_eq_some_head hne])
  have h2 : (γ.getLast hne).2 = 2 * r + 1 := hlast _ (by simp [List.getLast?_eq_some_getLast hne])
  have hb := isAdjList_y_bound hadj hne
  have hpos : 1 ≤ γ.length := List.length_pos_of_ne_nil hne
  omega

private lemma isArmPath_splice_dup {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) {i j : ℕ} (hi : i < j) (hj : j < γ.length)
    (heq : γ[i] = γ[j]) :
    ∃ γ', isArmPath a γ' ∧ γ'.length < γ.length := by
  let pre := γ.take (i + 1)
  let suf := γ.drop (j + 1)
  let γ' := pre ++ suf
  have hpre_len : pre.length = i + 1 := by simp [pre]; omega
  have hpre_ne : pre ≠ [] := by rw [← List.length_pos_iff_ne_nil, hpre_len]; omega
  have hpre_last : pre.getLast hpre_ne = γ[i] := by
    rw [List.getLast_eq_getElem]
    simp only [pre, hpre_len, Nat.add_sub_cancel, List.getElem_take]
  have hpre_head : pre.head? = γ.head? := by
    cases γ with
    | nil => exact absurd rfl hγ.1
    | cons x xs => simp [pre]
  refine ⟨γ', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [γ', hpre_ne]
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hγ.2.1 p (List.mem_of_mem_take hp)
    · exact hγ.2.1 p (List.mem_of_mem_drop hp)
  · dsimp only [γ']
    cases hsuf : suf with
    | nil =>
      simp only [List.append_nil]
      exact isAdjList_take hγ.2.2.1 (i + 1)
    | cons y ys =>
      have hsuf_ne : suf ≠ [] := by rw [hsuf]; simp
      have hsuf_adj : isAdjList suf := isAdjList_drop hγ.2.2.1 (j + 1)
      have hpre_adj : isAdjList pre := isAdjList_take hγ.2.2.1 (i + 1)
      have hj1 : j + 1 < γ.length := by
        have := congrArg List.length hsuf
        simp only [suf, List.length_drop, List.length_cons] at this
        omega
      have hsuf_head : suf.head hsuf_ne = γ[j + 1] := by
        rw [List.head_eq_getElem_zero]
        simp [suf]
      have hadj_j : adjacent γ[j] γ[j + 1] :=
        (isAdjList_iff_getElem γ).mp hγ.2.2.1 j hj1
      rw [← hsuf]
      apply isAdjList_append hpre_ne hsuf_ne hpre_adj hsuf_adj
      rw [hpre_last, heq, hsuf_head]
      exact hadj_j
  · dsimp only [γ']
    rw [head?_append_left suf hpre_ne, hpre_head]
    exact hγ.2.2.2.1
  · dsimp only [γ']
    cases hsuf : suf with
    | nil =>
      have hjend : j = γ.length - 1 := by
        have := congrArg List.length hsuf
        simp only [suf, List.length_drop, List.length_nil] at this
        omega
      have hlast_eq : γ.getLast hγ.1 = γ[i] := by
        rw [List.getLast_eq_getElem]
        calc γ[γ.length - 1] = γ[j] := by congr 1; exact hjend.symm
          _ = γ[i] := heq.symm
      have hlast_p : pre.getLast hpre_ne = γ.getLast hγ.1 := by rw [hpre_last, hlast_eq]
      simp only [List.append_nil, List.getLast?_eq_some_getLast hpre_ne, hlast_p]
      intro p hp; cases hp
      exact hγ.2.2.2.2 _ (by simp [List.getLast?_eq_some_getLast hγ.1])
    | cons y ys =>
      have hsuf_ne : suf ≠ [] := by rw [hsuf]; simp
      have hlast_eq : (pre ++ y :: ys).getLast? = suf.getLast? := by
        rw [← hsuf]; exact getLast?_append_right pre hsuf_ne
      have hsuf_last : suf.getLast? = γ.getLast? := by
        have hne_γ : γ ≠ [] := hγ.1
        rw [List.getLast?_eq_some_getLast hsuf_ne, List.getLast?_eq_some_getLast hne_γ]
        congr 1
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        have hj1 : j + 1 < γ.length := by
          have := congrArg List.length hsuf
          simp only [suf, List.length_drop, List.length_cons] at this
          omega
        simp only [suf, List.getElem_drop, List.length_drop]
        congr 1; omega
      rw [hlast_eq, hsuf_last]
      exact hγ.2.2.2.2
  · simp only [γ', pre, suf, List.length_append, List.length_take, List.length_drop]
    omega

private lemma isArmPath_splice_adj {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < γ.length)
    (hadj : adjacent (γ[i]'(by omega)) (γ[j]'hj)) :
    ∃ γ', isArmPath a γ' ∧ γ'.length < γ.length := by
  let pre := γ.take (i + 1)
  let suf := γ.drop j
  let γ' := pre ++ suf
  have hpre_len : pre.length = i + 1 := by simp [pre]; omega
  have hpre_ne : pre ≠ [] := by rw [← List.length_pos_iff_ne_nil, hpre_len]; omega
  have hsuf_ne : suf ≠ [] := by rw [← List.length_pos_iff_ne_nil]; simp [suf]; omega
  have hpre_last : pre.getLast hpre_ne = γ[i]'(by omega) := by
    rw [List.getLast_eq_getElem]
    simp only [pre, hpre_len, Nat.add_sub_cancel, List.getElem_take]
  have hsuf_head : suf.head hsuf_ne = γ[j] := by
    rw [List.head_eq_getElem_zero]
    simp [suf]
  refine ⟨γ', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [γ', hpre_ne]
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hγ.2.1 p (List.mem_of_mem_take hp)
    · exact hγ.2.1 p (List.mem_of_mem_drop hp)
  · apply isAdjList_append hpre_ne hsuf_ne (isAdjList_take hγ.2.2.1 (i + 1)) (isAdjList_drop hγ.2.2.1 j)
    rw [hpre_last, hsuf_head]
    exact hadj
  · have hpre_head : pre.head? = γ.head? := by
      cases γ with
      | nil => exact absurd rfl hγ.1
      | cons _ _ => simp [pre]
    dsimp only [γ']
    rw [head?_append_left suf hpre_ne, hpre_head]
    exact hγ.2.2.2.1
  · have hlast_eq : γ'.getLast? = suf.getLast? := getLast?_append_right pre hsuf_ne
    have hsuf_last : suf.getLast? = γ.getLast? := by
      rw [List.getLast?_eq_some_getLast hsuf_ne, List.getLast?_eq_some_getLast hγ.1]
      congr 1
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      simp only [suf, List.getElem_drop, List.length_drop]
      congr 1; omega
    rw [hlast_eq, hsuf_last]
    exact hγ.2.2.2.2
  · simp only [γ', pre, suf, List.length_append, List.length_take, List.length_drop]
    omega

private lemma min_armPath_chordless {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) (hmin : ∀ γ', isArmPath a γ' → γ.length ≤ γ'.length) :
    ∀ (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < γ.length), 2 ≤ l1DistN (γ[i]'(by omega)) (γ[j]'hj) := by
  intro i j hij hj
  by_contra hlt
  have hle : l1DistN (γ[i]'(by omega)) (γ[j]'hj) ≤ 1 := by omega
  rcases l1DistN_le_one_eq_or_adj hle with heq | hadj
  · rcases isArmPath_splice_dup hγ (by omega) hj heq with ⟨γ', hγ', hlen'⟩
    have := hmin γ' hγ'; omega
  · rcases isArmPath_splice_adj hγ hij hj hadj with ⟨γ', hγ', hlen'⟩
    have := hmin γ' hγ'; omega

private lemma min_armPath_nodup {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) (hmin : ∀ γ', isArmPath a γ' → γ.length ≤ γ'.length) :
    γ.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  by_contra hne
  have hij : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  rcases hij with hlt | hlt
  · rcases isArmPath_splice_dup hγ hlt j.2 (by simpa using heq) with ⟨γ', hγ', hlen'⟩
    have := hmin γ' hγ'; omega
  · rcases isArmPath_splice_dup hγ hlt i.2 (by simpa using heq.symm) with ⟨γ', hγ', hlen'⟩
    have := hmin γ' hγ'; omega

private lemma min_armPath_len_le {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ) (hnodup : γ.Nodup) : γ.length ≤ w * (2 * r + 2) := by
  let f : Fin γ.length → Fin w × Fin (2 * r + 2) := fun i =>
    have hv := (hγ.2.1 _ (List.getElem_mem i.2)).1
    (⟨γ[i.1].1 - 1, by rcases hv with ⟨h1, h2, _⟩; omega⟩, ⟨γ[i.1].2, hv.2.2⟩)
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : γ[i.1].1 - 1 = γ[j.1].1 - 1 := congrArg (fun p => p.1.1) hij
    have h2 : γ[i.1].2 = γ[j.1].2 := congrArg (fun p => p.2.1) hij
    have hvi := (hγ.2.1 _ (List.getElem_mem i.2)).1
    have hvj := (hγ.2.1 _ (List.getElem_mem j.2)).1
    have heq : γ[i.1] = γ[j.1] := by
      rcases hvi with ⟨hi1, _, _⟩
      rcases hvj with ⟨hj1, _, _⟩
      ext <;> omega
    exact (List.nodup_iff_injective_getElem.mp hnodup) heq
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_prod] using hcard

private lemma min_detour_blocked {w r : ℕ} {a : CellColouring w r} {γ : List Vertex}
    (hγ : isArmPath a γ)
    (hminLen : ∀ γ', isArmPath a γ' → γ.length ≤ γ'.length)
    (hminKey : ∀ γ', isArmPath a γ' → γ'.length = γ.length → ¬ listLtN γ' γ)
    {ai bi : ℕ} (hab : ai < bi) (hbi : bi < γ.length)
    {δ : List Vertex} (hd_len : 2 ≤ δ.length)
    (hd_head : δ.head? = some γ[ai])
    (hd_last : δ.getLast? = some γ[bi])
    (hd_adj : isAdjList δ)
    (hd_val : ∀ u ∈ δ, validV w r u)
    (hd_better : δ.length < bi - ai + 1 ∨
      (δ.length = bi - ai + 1 ∧ listLtN δ ((γ.drop ai).take (bi - ai + 1)))) :
    ¬ (∀ u ∈ δ.tail.dropLast, colour a u.1 u.2 = true) := by
  intro hall
  have hall_δ : ∀ u ∈ δ, openV a u := by
    intro u hu
    refine ⟨hd_val u hu, ?_⟩
    have hne : δ ≠ [] := by intro h; rw [h] at hd_len; simp at hd_len
    have hfirst : δ[0]'(by omega) = γ[ai] := by
      have := hd_head
      rw [List.head?_eq_some_head hne, Option.some_inj, List.head_eq_getElem_zero] at this
      exact this
    have hlast : δ[δ.length - 1]'(by omega) = γ[bi] := by
      have := hd_last
      rw [List.getLast?_eq_some_getLast hne, Option.some_inj, List.getLast_eq_getElem] at this
      exact this
    rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0; rw [hfirst]; exact (hγ.2.1 _ (List.getElem_mem _)).2
    · by_cases hkend : k = δ.length - 1
      · subst hkend; rw [hlast]; exact (hγ.2.1 _ (List.getElem_mem _)).2
      · apply hall
        have hkpos : 1 ≤ k := by omega
        have hklt : k - 1 < δ.tail.dropLast.length := by
          simp only [List.length_dropLast, List.length_tail]
          omega
        have hmem := List.getElem_mem hklt
        have heq : (δ.tail.dropLast)[k - 1] = δ[k] := by
          rw [List.getElem_dropLast, List.getElem_tail]
          congr 1; omega
        rwa [← heq]
  let pre := γ.take ai
  let suf := γ.drop (bi + 1)
  let γ' := pre ++ δ ++ suf
  have hd_ne : δ ≠ [] := by intro h; rw [h] at hd_len; simp at hd_len
  have hpre_len : pre.length = ai := by simp [pre]; omega
  have hsuf_len : suf.length = γ.length - (bi + 1) := by simp [suf]
  have hd_head_val : δ.head hd_ne = γ[ai] := by
    rw [← Option.some_inj, ← List.head?_eq_some_head hd_ne]
    exact hd_head
  have hd_last_val : δ.getLast hd_ne = γ[bi] := by
    rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hd_ne]
    exact hd_last
  have hmid_adj : isAdjList (pre ++ δ) := by
    cases hpre : pre with
    | nil => simp [hd_adj]
    | cons x xs =>
      have hpre_ne : pre ≠ [] := by rw [hpre]; simp
      have haipos : 0 < ai := by
        have := congrArg List.length hpre
        rw [hpre_len] at this
        simp at this
        omega
      have hpre_last : pre.getLast hpre_ne = γ[ai - 1] := by
        rw [List.getLast_eq_getElem]
        simp only [pre, hpre_len, List.getElem_take]
      rw [← hpre]
      apply isAdjList_append hpre_ne hd_ne (isAdjList_take hγ.2.2.1 ai) hd_adj
      rw [hpre_last, hd_head_val]
      have := (isAdjList_iff_getElem γ).mp hγ.2.2.1 (ai - 1) (by omega)
      simpa [Nat.sub_add_cancel haipos] using this
  have hfull_adj : isAdjList γ' := by
    dsimp only [γ']
    cases hsuf : suf with
    | nil => simp [hmid_adj]
    | cons y ys =>
      have hsuf_ne : suf ≠ [] := by rw [hsuf]; simp
      have hmid_ne : pre ++ δ ≠ [] := by simp [hd_ne]
      have hmid_last : (pre ++ δ).getLast hmid_ne = δ.getLast hd_ne :=
        getLast_append_right pre hd_ne
      have hbi1 : bi + 1 < γ.length := by
        have := congrArg List.length hsuf
        simp only [suf, List.length_drop, List.length_cons] at this
        omega
      have hsuf_head : suf.head hsuf_ne = γ[bi + 1] := by
        rw [List.head_eq_getElem_zero]
        simp [suf]
      rw [← hsuf]
      apply isAdjList_append hmid_ne hsuf_ne hmid_adj (isAdjList_drop hγ.2.2.1 (bi + 1))
      rw [hmid_last, hd_last_val, hsuf_head]
      exact (isAdjList_iff_getElem γ).mp hγ.2.2.1 bi hbi1
  have harm' : isArmPath a γ' := by
    refine ⟨by simp [γ', hd_ne], ?_, hfull_adj, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact hγ.2.1 p (List.mem_of_mem_take hp)
        · exact hall_δ p hp
      · exact hγ.2.1 p (List.mem_of_mem_drop hp)
    · dsimp only [γ']
      rw [head?_append_left suf (by simp [hd_ne])]
      by_cases hai0 : ai = 0
      · subst hai0
        have hpre_nil : pre = [] := by simp [pre]
        rw [hpre_nil, List.nil_append, hd_head]
        have hhead0 : γ.head? = some γ[0] := by
          rw [List.head?_eq_some_head hγ.1, List.head_eq_getElem_zero]
        rw [← hhead0]
        exact hγ.2.2.2.1
      · have hpre_ne : pre ≠ [] := by rw [← List.length_pos_iff_ne_nil, hpre_len]; omega
        rw [head?_append_left δ hpre_ne]
        have hpre_head : pre.head? = γ.head? := by
          cases γ with
          | nil => exact absurd rfl hγ.1
          | cons g gs =>
            have htake : (g :: gs).take ai = g :: gs.take (ai - 1) := by
              obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hai0
              simp
            simp [pre, htake]
        rw [hpre_head]
        exact hγ.2.2.2.1
    · dsimp only [γ']
      cases hsuf : suf with
      | nil =>
        have hbiend : bi = γ.length - 1 := by
          have := congrArg List.length hsuf
          simp only [suf, List.length_drop, List.length_nil] at this
          omega
        have hmid_last : (pre ++ δ).getLast? = δ.getLast? := getLast?_append_right pre hd_ne
        simp only [List.append_nil, hmid_last, hd_last]
        have hlast_eq : γ.getLast? = some γ[bi] := by
          rw [List.getLast?_eq_some_getLast hγ.1, List.getLast_eq_getElem]
          congr 2; exact hbiend.symm
        rw [← hlast_eq]
        exact hγ.2.2.2.2
      | cons y ys =>
        have hsuf_ne : suf ≠ [] := by rw [hsuf]; simp
        have hlast_γ' : (pre ++ δ ++ y :: ys).getLast? = suf.getLast? := by
          rw [← hsuf]; exact getLast?_append_right (pre ++ δ) hsuf_ne
        have hsuf_last : suf.getLast? = γ.getLast? := by
          rw [List.getLast?_eq_some_getLast hsuf_ne, List.getLast?_eq_some_getLast hγ.1]
          congr 1; rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          have hbi1 : bi + 1 < γ.length := by
            have := congrArg List.length hsuf
            simp only [suf, List.length_drop, List.length_cons] at this
            omega
          simp only [suf, List.getElem_drop, List.length_drop]
          congr 1; omega
        rw [hlast_γ', hsuf_last]
        exact hγ.2.2.2.2
  have hlen_γ' : γ'.length = ai + δ.length + (γ.length - (bi + 1)) := by
    simp only [γ', List.length_append, hpre_len, hsuf_len]
  rcases hd_better with hshorter | ⟨heqlen, hlex⟩
  · have hlt : γ'.length < γ.length := by omega
    have := hminLen γ' harm'
    omega
  · have heqγ : γ'.length = γ.length := by omega
    have hsplit_γ : γ = pre ++ (γ.drop ai).take (bi - ai + 1) ++ suf := by
      have h1 : γ.take ai ++ γ.drop ai = γ := List.take_append_drop ai γ
      have h2 : (γ.drop ai).take (bi - ai + 1) ++ (γ.drop ai).drop (bi - ai + 1) = γ.drop ai :=
        List.take_append_drop _ _
      rw [List.drop_drop, show ai + (bi - ai + 1) = bi + 1 by omega] at h2
      rw [List.append_assoc, h2, h1]
    have hlt : listLtN γ' γ := by
      conv_rhs => rw [hsplit_γ]
      change listLtN (pre ++ δ ++ suf) (pre ++ (γ.drop ai).take (bi - ai + 1) ++ suf)
      rw [List.append_assoc pre δ suf, List.append_assoc pre ((γ.drop ai).take (bi - ai + 1)) suf]
      exact listLtN_append_left (listLtN_append_right hlex)
    exact hminKey γ' harm' heqγ hlt


private inductive Dir
  | E | W | N | S
  deriving DecidableEq

private def Dir.toNat : Dir → ℕ
  | .E => 0
  | .W => 1
  | .N => 2
  | .S => 3

private def Dir.flip : Dir → Dir
  | .E => .E
  | .W => .W
  | .N => .S
  | .S => .N

private def Dir.all : List Dir := [.E, .W, .N, .S]

private def stepZ (p : ℤ × ℤ) : Dir → ℤ × ℤ
  | .E => (p.1 + 1, p.2)
  | .W => (p.1 - 1, p.2)
  | .N => (p.1, p.2 + 1)
  | .S => (p.1, p.2 - 1)

private def walkZ (p : ℤ × ℤ) : List Dir → List (ℤ × ℤ)
  | [] => [p]
  | d :: ds => p :: walkZ (stepZ p d) ds

private def l1DistZ (u v : ℤ × ℤ) : ℕ :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

private def noChordFrom (p : ℤ × ℤ) : List (ℤ × ℤ) → Bool
  | [] => true
  | q :: rest => decide (l1DistZ p q ≥ 2) && noChordFrom p rest

private def isChordlessPts : List (ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => noChordFrom p rest && isChordlessPts (q :: rest)

private def isChordless (ds : List Dir) : Bool :=
  isChordlessPts (walkZ (0, 0) ds)

private def zLt (u v : ℤ × ℤ) : Bool :=
  decide (u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2))

private def lexLtZ : List (ℤ × ℤ) → List (ℤ × ℤ) → Bool
  | [], _ => false
  | _, [] => false
  | u :: us, v :: vs => if u == v then lexLtZ us vs else zLt u v

private def dirCode (ds : List Dir) : ℕ :=
  ds.foldl (fun acc d => acc * 4 + d.toNat) 0

private def inBBox (pts : List (ℤ × ℤ)) (u : ℤ × ℤ) : Bool :=
  pts.any (fun p => decide (p.1 ≤ u.1)) &&
  pts.any (fun p => decide (u.1 ≤ p.1)) &&
  pts.any (fun p => decide (p.2 ≤ u.2)) &&
  pts.any (fun p => decide (u.2 ≤ p.2))

private def chainAdjZ : List (ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => decide (l1DistZ u v = 1) && chainAdjZ (v :: rest)

private structure PatCode where
  shift : ℕ
  modMask : ℕ
  patCode : ℕ
  blkLen : ℕ
  forbids : List (ℕ × ℕ × ℕ)
  deriving DecidableEq

private structure Pat where
  steps : List Dir
  ep : ℕ
  blk : List (ℤ × ℤ)
  detour : List (ℤ × ℤ)
  forbids : List (ℕ × List Dir)
  pc : PatCode
  deriving DecidableEq


private def patList : List Pat := [
  ⟨[.E, .N], 10, [(0, 1)], [(0, 0), (0, 1), (1, 1)], [], ⟨1, 16, 2, 1, []⟩⟩,
  ⟨[.E, .S], 10, [(0, -1)], [(0, 0), (0, -1), (1, -1)], [], ⟨1, 16, 3, 1, []⟩⟩,
  ⟨[.N, .W], 10, [(-1, 0)], [(0, 0), (-1, 0), (-1, 1)], [(6, [.E, .N, .N, .W])], ⟨1, 16, 9, 1, [(1, 256, 41)]⟩⟩,
  ⟨[.S, .W], 10, [(-1, 0)], [(0, 0), (-1, 0), (-1, -1)], [(6, [.E, .S, .S, .W])], ⟨1, 16, 13, 1, [(1, 256, 61)]⟩⟩,
  ⟨[.W, .N, .N, .E], 6, [(0, 1)], [(0, 0), (0, 1), (0, 2)], [(0, [.S, .W, .W, .N, .N, .E]), (2, [.W, .N, .N, .E, .E, .E, .S, .S]), (2, [.W, .N, .N, .E, .E, .S]), (2, [.W, .N, .N, .E, .N, .E, .E, .S])], ⟨256, 256, 104, 1, [(256, 4096, 3432), (1, 65536, 26639), (16, 4096, 1667), (1, 65536, 26755)]⟩⟩,
  ⟨[.W, .S, .S, .E], 6, [(0, -1)], [(0, 0), (0, -1), (0, -2)], [(0, [.N, .W, .W, .S, .S, .E]), (2, [.W, .S, .S, .E, .E, .E, .N, .N]), (2, [.W, .S, .S, .E, .E, .N]), (2, [.W, .S, .S, .E, .S, .E, .E, .N])], ⟨256, 256, 124, 1, [(256, 4096, 2428), (1, 65536, 31754), (16, 4096, 1986), (1, 65536, 31938)]⟩⟩,
  ⟨[.E, .E, .N, .N], 5, [(0, 1), (0, 2), (1, 2)], [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)], [(0, [.S, .E, .E, .N, .N]), (1, [.E, .E, .N, .N, .E, .N, .N, .W, .W]), (1, [.E, .E, .N, .N, .N, .N, .W, .W]), (1, [.E, .E, .N, .N, .N, .N, .W, .W, .S]), (1, [.E, .E, .N, .N, .N, .W]), (1, [.E, .E, .N, .N, .N, .W, .W]), (1, [.E, .E, .N, .N, .W]), (1, [.E, .E, .N, .N, .W, .N, .N, .W, .W]), (1, [.E, .E, .N, .N, .W, .N, .W]), (1, [.E, .E, .N, .N, .W, .W])], ⟨1024, 256, 10, 3, [(1024, 1024, 778), (1, 262144, 10405), (4, 65536, 2725), (1, 262144, 10903), (64, 4096, 169), (16, 16384, 677), (256, 1024, 41), (1, 262144, 10661), (16, 16384, 665), (64, 4096, 165)]⟩⟩,
  ⟨[.E, .E, .S, .S], 5, [(0, -2), (0, -1), (1, -2)], [(0, 0), (0, -1), (0, -2), (1, -2), (2, -2)], [(0, [.N, .E, .E, .S, .S]), (1, [.E, .E, .S, .S, .E, .S, .S, .W, .W]), (1, [.E, .E, .S, .S, .S, .S, .W, .W]), (1, [.E, .E, .S, .S, .S, .S, .W, .W, .N]), (1, [.E, .E, .S, .S, .S, .W]), (1, [.E, .E, .S, .S, .S, .W, .W]), (1, [.E, .E, .S, .S, .W]), (1, [.E, .E, .S, .S, .W, .S, .S, .W, .W]), (1, [.E, .E, .S, .S, .W, .S, .W]), (1, [.E, .E, .S, .S, .W, .W])], ⟨1024, 256, 15, 3, [(1024, 1024, 527), (1, 262144, 15605), (4, 65536, 4085), (1, 262144, 16342), (64, 4096, 253), (16, 16384, 1013), (256, 1024, 61), (1, 262144, 15861), (16, 16384, 989), (64, 4096, 245)]⟩⟩,
  ⟨[.N, .N, .W, .W], 6, [(-2, 0), (-2, 1), (-1, 0)], [(0, 0), (-1, 0), (-2, 0), (-2, 1), (-2, 2)], [(0, [.E, .E, .N, .N, .W, .W]), (0, [.E, .N, .N, .N, .W, .W]), (0, [.N, .E, .N, .N, .W, .W]), (1, [.E, .N, .N, .W, .W]), (2, [.N, .N, .W, .W, .S, .S]), (2, [.N, .N, .W, .W, .S, .S, .S, .E]), (2, [.N, .N, .W, .W, .S, .W, .S, .S]), (2, [.N, .N, .W, .W, .S, .W, .W, .S]), (2, [.N, .N, .W, .W, .W, .S, .S, .E]), (2, [.N, .N, .W, .W, .W, .S, .S, .S]), (2, [.N, .N, .W, .W, .W, .W, .S, .S])], ⟨256, 256, 165, 3, [(256, 4096, 165), (256, 4096, 677), (256, 4096, 2213), (256, 1024, 165), (16, 4096, 2655), (1, 65536, 42492), (1, 65536, 42463), (1, 65536, 42455), (1, 65536, 42364), (1, 65536, 42367), (1, 65536, 42335)]⟩⟩,
  ⟨[.S, .S, .W, .W], 6, [(-2, -1), (-2, 0), (-1, 0)], [(0, 0), (-1, 0), (-2, 0), (-2, -1), (-2, -2)], [(0, [.E, .E, .S, .S, .W, .W]), (0, [.E, .S, .S, .S, .W, .W]), (0, [.S, .E, .S, .S, .W, .W]), (1, [.E, .S, .S, .W, .W]), (2, [.S, .S, .W, .W, .N, .N]), (2, [.S, .S, .W, .W, .N, .N, .N, .E]), (2, [.S, .S, .W, .W, .N, .W, .N, .N]), (2, [.S, .S, .W, .W, .N, .W, .W, .N]), (2, [.S, .S, .W, .W, .W, .N, .N, .E]), (2, [.S, .S, .W, .W, .W, .N, .N, .N]), (2, [.S, .S, .W, .W, .W, .W, .N, .N])], ⟨256, 256, 245, 3, [(256, 4096, 245), (256, 4096, 1013), (256, 4096, 3317), (256, 1024, 245), (16, 4096, 3930), (1, 65536, 62888), (1, 65536, 62874), (1, 65536, 62870), (1, 65536, 62824), (1, 65536, 62826), (1, 65536, 62810)]⟩⟩,
  ⟨[.E, .E, .N, .N, .W], 5, [(0, 1), (0, 2)], [(0, 0), (0, 1), (0, 2), (1, 2)], [(0, [.E, .E, .N, .N, .W, .N, .N, .W, .W]), (0, [.E, .E, .N, .N, .W, .N, .N, .W, .W, .S]), (0, [.E, .E, .N, .N, .W, .N, .W]), (0, [.E, .E, .N, .N, .W, .W])], ⟨1024, 1024, 41, 2, [(4, 262144, 10661), (1, 1048576, 42647), (64, 16384, 665), (256, 4096, 165)]⟩⟩,
  ⟨[.E, .E, .S, .S, .W], 5, [(0, -2), (0, -1)], [(0, 0), (0, -1), (0, -2), (1, -2)], [(0, [.E, .E, .S, .S, .W, .S, .S, .W, .W]), (0, [.E, .E, .S, .S, .W, .S, .S, .W, .W, .N]), (0, [.E, .E, .S, .S, .W, .S, .W]), (0, [.E, .E, .S, .S, .W, .W])], ⟨1024, 1024, 61, 2, [(4, 262144, 15861), (1, 1048576, 63446), (64, 16384, 989), (256, 4096, 245)]⟩⟩,
  ⟨[.E, .N, .N, .W, .W], 7, [(-1, 0), (-1, 1)], [(0, 0), (-1, 0), (-1, 1), (-1, 2)], [(0, [.E, .N, .E, .N, .N, .W, .W]), (1, [.E, .E, .N, .N, .W, .W]), (2, [.E, .N, .N, .W, .W, .S, .W, .S]), (2, [.E, .N, .N, .W, .W, .S, .W, .W]), (2, [.E, .N, .N, .W, .W, .W, .S, .S])], ⟨64, 1024, 165, 2, [(64, 16384, 2213), (64, 4096, 165), (1, 65536, 10615), (1, 65536, 10613), (1, 65536, 10591)]⟩⟩,
  ⟨[.E, .S, .S, .W, .W], 7, [(-1, -1), (-1, 0)], [(0, 0), (-1, 0), (-1, -1), (-1, -2)], [(0, [.E, .S, .E, .S, .S, .W, .W]), (1, [.E, .E, .S, .S, .W, .W]), (2, [.E, .S, .S, .W, .W, .N, .W, .N]), (2, [.E, .S, .S, .W, .W, .N, .W, .W]), (2, [.E, .S, .S, .W, .W, .W, .N, .N])], ⟨64, 1024, 245, 2, [(64, 16384, 3317), (64, 4096, 245), (1, 65536, 15718), (1, 65536, 15717), (1, 65536, 15706)]⟩⟩,
  ⟨[.N, .E, .E, .S, .S], 6, [(0, -1), (1, -1)], [(0, 0), (0, -1), (1, -1), (2, -1)], [(0, [.N, .N, .E, .E, .S, .S]), (1, [.N, .E, .E, .S, .S, .E, .S, .S, .W]), (1, [.N, .E, .E, .S, .S, .S, .S, .W, .W]), (1, [.N, .E, .E, .S, .S, .S, .W]), (1, [.N, .E, .E, .S, .S, .S, .W, .W]), (1, [.N, .E, .E, .S, .S, .W]), (1, [.N, .E, .E, .S, .S, .W, .S, .S, .W]), (1, [.N, .E, .E, .S, .S, .W, .S, .W])], ⟨256, 1024, 527, 2, [(256, 4096, 2575), (1, 262144, 134973), (1, 262144, 135157), (16, 16384, 8445), (4, 65536, 33781), (64, 4096, 2109), (1, 262144, 135037), (4, 65536, 33757)]⟩⟩,
  ⟨[.S, .E, .E, .N, .N], 6, [(0, 1), (1, 1)], [(0, 0), (0, 1), (1, 1), (2, 1)], [(0, [.S, .S, .E, .E, .N, .N]), (1, [.S, .E, .E, .N, .N, .E, .N, .N, .W]), (1, [.S, .E, .E, .N, .N, .N, .N, .W, .W]), (1, [.S, .E, .E, .N, .N, .N, .W]), (1, [.S, .E, .E, .N, .N, .N, .W, .W]), (1, [.S, .E, .E, .N, .N, .W]), (1, [.S, .E, .E, .N, .N, .W, .N, .N, .W]), (1, [.S, .E, .E, .N, .N, .W, .N, .W])], ⟨256, 1024, 778, 2, [(256, 4096, 3850), (1, 262144, 199209), (1, 262144, 199333), (16, 16384, 12457), (4, 65536, 49829), (64, 4096, 3113), (1, 262144, 199273), (4, 65536, 49817)]⟩⟩,
  ⟨[.W, .N, .N, .N, .E], 7, [(0, 1), (0, 2)], [(0, 0), (0, 1), (0, 2), (0, 3)], [(0, [.S, .W, .W, .N, .N, .N, .E]), (2, [.W, .N, .N, .N, .E, .E, .E, .S]), (2, [.W, .N, .N, .N, .E, .E, .S]), (2, [.W, .N, .N, .N, .E, .E, .S, .S]), (2, [.W, .N, .N, .N, .E, .N, .E, .E])], ⟨64, 1024, 424, 2, [(64, 16384, 13736), (1, 65536, 27139), (4, 16384, 6787), (1, 65536, 27151), (1, 65536, 27168)]⟩⟩,
  ⟨[.W, .S, .S, .S, .E], 7, [(0, -2), (0, -1)], [(0, 0), (0, -1), (0, -2), (0, -3)], [(0, [.N, .W, .W, .S, .S, .S, .E]), (2, [.W, .S, .S, .S, .E, .E, .E, .N]), (2, [.W, .S, .S, .S, .E, .E, .N]), (2, [.W, .S, .S, .S, .E, .E, .N, .N]), (2, [.W, .S, .S, .S, .E, .S, .E, .E])], ⟨64, 1024, 508, 2, [(64, 16384, 9724), (1, 65536, 32514), (4, 16384, 8130), (1, 65536, 32522), (1, 65536, 32560)]⟩⟩,
  ⟨[.E, .E, .N, .N, .W, .W], 8, [(0, 1)], [(0, 0), (0, 1), (0, 2)], [], ⟨16, 4096, 165, 1, []⟩⟩,
  ⟨[.E, .E, .S, .S, .W, .W], 8, [(0, -1)], [(0, 0), (0, -1), (0, -2)], [], ⟨16, 4096, 245, 1, []⟩⟩,
  ⟨[.N, .N, .E, .E, .S, .S], 6, [(1, 0)], [(0, 0), (1, 0), (2, 0)], [(0, [.N, .N, .E, .E, .S, .S, .E, .S, .S, .W]), (0, [.N, .N, .E, .E, .S, .S, .S, .S, .W, .W]), (0, [.N, .N, .E, .E, .S, .S, .S, .W])], ⟨256, 4096, 2575, 1, [(1, 1048576, 659261), (1, 1048576, 659445), (16, 65536, 41213)]⟩⟩,
  ⟨[.S, .S, .E, .E, .N, .N], 6, [(1, 0)], [(0, 0), (1, 0), (2, 0)], [(0, [.S, .S, .E, .E, .N, .N, .E, .N, .N, .W]), (0, [.S, .S, .E, .E, .N, .N, .N, .N, .W, .W]), (0, [.S, .S, .E, .E, .N, .N, .N, .W])], ⟨256, 4096, 3850, 1, [(1, 1048576, 985641), (1, 1048576, 985765), (16, 65536, 61609)]⟩⟩,
  ⟨[.N, .N, .W, .W, .S, .S], 8, [(-1, 0)], [(0, 0), (-1, 0), (-2, 0)], [(0, [.E, .N, .N, .N, .W, .W, .S, .S]), (2, [.N, .N, .W, .W, .S, .S, .S, .E])], ⟨16, 4096, 2655, 1, [(16, 65536, 10847), (1, 65536, 42492)]⟩⟩,
  ⟨[.S, .S, .W, .W, .N, .N], 8, [(-1, 0)], [(0, 0), (-1, 0), (-2, 0)], [(0, [.E, .S, .S, .S, .W, .W, .N, .N]), (2, [.S, .S, .W, .W, .N, .N, .N, .E])], ⟨16, 4096, 3930, 1, [(16, 65536, 16218), (1, 65536, 62888)]⟩⟩,
  ⟨[.W, .W, .N, .N, .E, .E], 8, [(0, 1)], [(0, 0), (0, 1), (0, 2)], [(0, [.S, .W, .W, .W, .N, .N, .E, .E]), (2, [.W, .W, .N, .N, .E, .E, .E, .E]), (2, [.W, .W, .N, .N, .E, .E, .E, .S]), (2, [.W, .W, .N, .N, .E, .E, .N, .E])], ⟨16, 4096, 1440, 1, [(16, 65536, 54688), (1, 65536, 23040), (1, 65536, 23043), (1, 65536, 23048)]⟩⟩,
  ⟨[.W, .W, .S, .S, .E, .E], 8, [(0, -1)], [(0, 0), (0, -1), (0, -2)], [(0, [.N, .W, .W, .W, .S, .S, .E, .E]), (2, [.W, .W, .S, .S, .E, .E, .E, .E]), (2, [.W, .W, .S, .S, .E, .E, .E, .N]), (2, [.W, .W, .S, .S, .E, .E, .S, .E])], ⟨16, 4096, 1520, 1, [(16, 65536, 38384), (1, 65536, 24320), (1, 65536, 24322), (1, 65536, 24332)]⟩⟩,
  ⟨[.E, .E, .N, .N, .N, .W, .W], 7, [(0, 1), (0, 2)], [(0, 0), (0, 1), (0, 2), (0, 3)], [], ⟨64, 16384, 677, 2, []⟩⟩,
  ⟨[.E, .E, .S, .S, .S, .W, .W], 7, [(0, -2), (0, -1)], [(0, 0), (0, -1), (0, -2), (0, -3)], [], ⟨64, 16384, 1013, 2, []⟩⟩,
  ⟨[.E, .E, .E, .N, .N, .W, .W, .W], 9, [(0, 1)], [(0, 0), (0, 1), (0, 2)], [], ⟨4, 65536, 661, 1, []⟩⟩,
  ⟨[.E, .E, .E, .S, .S, .W, .W, .W], 9, [(0, -1)], [(0, 0), (0, -1), (0, -2)], [], ⟨4, 65536, 981, 1, []⟩⟩
]


private def hiToBucket : ℕ := 6246684602238356170824516844820269756492317056655083813615188123278596159762223628721307397560476197684940874653372295031830105172129872174470658566346010226289944123757323828774608666558817729240267757049299569012155707524993746475994538126697376797459600027069611008437036841293120039059676489144109205777263418619413057987456034211586693590423161105958920360210788206678438844811116188695561065442251057046482887296366342280823628783512640856792620434898528136676499500599779430777101932556613206697929418434418935093982021443493182911833612095977721704848268015385521012297334603871039554766951250835088281242382666142255543912384730848249679279566775845601970288523703213922365198295495309115192141245333871913158312851070531781688194632434065497814230404027725609236169926616494759399858370151539341897534149666098278944351095006965253755134540903662348568956325590670099742083262574016232487077691860843879598775889318348302194374139482306869536456477571723987755406798075644626135302665363680569921694496750921485613949027599078059914025479980397608010171566905938290537779111730131825722490428340102388762707457386063704961215129305261065417802279289056025813134355623983957033395466237627528039232408263969394047272075789491879804219291657011161094489078757320650562612912509111208916904302810101546388754307361021661403146885378067950459595471054606246674485921833466100984612184136073155055720276928101034361194711361868601893139905492014852701134666768181116813951222286880535929200813108056608682430967714685069875067048320394296579127197518757221355834472912600229892762090497921422592142917850137663547394559180169522891948449372089478874409363372273224698898149684035807059316647474171301756621254460270935833615108856328229128348052391272831927347633927717057693843562268330012851314783045911457501427049806615119220775897112930124592112047457120440668511458616053123507221192191525987713100977877507355350088158605134930086905788209905042313254886550451983708582191367425894735714955126531168431128351371282087944466241000869825851322813004716976312487760478365646830462030122519703436763612461734002419392526369244806867229256562139982955713093505152439453869377344556276396114434429578563237465358881616891399600244124745573835610272751089939256727226909747057789869418953859998191912993642581063535997701230290990291739056815666771726221930684744157921750355480768343621690269672530664422608912412525811258230048322430164733292966792831734506110052304000642805141125167852097751748529354415003443436611218766983170926775587050905363417268617512150162947702610975994789256314848350118700905307348132560240533094980949907251103288937818499341853591193204036273113757621996579830631333581902385398975368865041414908444267452041454208849453431818215984486665511885006182045381054832603518141466594206981664789601592985553721104983502935940658820393145170307080081841315904977781370429139461494622924761308722756081326294805314501454923161325092525580908224565246876644782201614760943709586792897090064974146856798458332082388167518235142903181724214035464357279593330608675574414812791204191980038146041115058847755176780463310071509187649954983436847800405396634022568126735987039203907156117613015260271749528532417920149895185058006952427674193200548515294540085605832995866058668646053787266844351721946175675764624486438659427977474774091351974240395358932575755796181273540296226230534765532980602016773916384060924173600746030027778027443674154142551104332643842352683864844179865756101039247162955130534755743326268181040579368997495471584126797775234514905547459671712978870148294607988912935046359898998967249846103994790041028856759609512357455686361167425179586379827935995156657229942867433765766487121987244689143316317262232489267952070737647307763814282817647585245608277984735699969635110789764994409004596582656614699153960774358600483001360448927744632442541027140541394813180259719191407681288586509556582176904625927307633173468915733236166072097321299255596284653644477732689017852972901110852475451013328604954271495954327151110099328400045712915642194451340323475876430515206026667765416778279687123371335966508982577773612414376096913161027381574213722699238208765938197140021116407911636960515294001898060999939964624018994777953267968583435230270444954926569380554957876487026237502474360825558267382068051890220791599900367136213247130045519012106702551417212775890019582570935040956959057561990837597499176855530228001196316037566361978308102903983800347709164379264938833827665722293493381636907878248714212681771144782521389188243145155663066632810962340032833245994125060070043632079881730666354096785399674305869004130780117868160837468878819681127670561017365302874729037499468158024046990667166810474651101076004739512877247574001019458357920393378718542334825645593101448702293349370151699661109941286787955865384443542624253707668962242115882673961267465463647123909641352628169894541605439154787849321882516612918786124660066357215340215174698674894088030596260893060187559008465051573044325607271078960934873590270166550891927934510460464254225758696895601159153678860747806976953729781994161614394608884350946689617592975249084150273775375253681976316639685268043948424319829783065255465143398197452226158496139252143382966382735728622140344560491725271125196023217997867022999629123450365771088767851379946345801101111183162537558763478810758499719138766038369783946678934339912197747821470280691382033370121986841534764239328832050228161956080107215989599685935833930773248109382304183941427677753502980043423782189974723489954300131174593690585467200533873496058327220440947853679747422443317021279681296645998916147917348542481729688145777151562034127288245748124387580277146548370834781388769230708699568827951995425361712555647428059396753039118377855185537531328887380158557970141248449702571903209603973705619462971828344966066341125463219741209838833071797142468571831476058862631544610391338191639925100729755645344806356598183434349098990773843174119177406834694286391901458006801779075876787113257959891696716067977168953897700821052267350558243482176788955961157306077556513103782050512256540799016648474580920012750420239444162621181593657050655878558919091967053335135019756076028114289074637899047270736055723359742865923745951959713727257303794458024031131778993101662884343406640476620492216152497491652372359246148077480083140201837760114770450840474159681549496065581567982783686448410172884268532327846671220106962633456936826239757612987729719791165961019781309349402370612869916023079958722248705
private def vTable : ℕ := 101929338596940018942560046920720243634573639073724682922875898612003761983997491094117967955741276894196605966519690946013035505090084165718828156244606047072732635152003269379027586984975188679892781396272099141919004290635893667841076452626633855501377951614410491976537597955205611013543737656988840983165606537676284356889414556993100950664146809310911214053741667314993957113235294649205264471714893648261008000725347756831656603054819615210532106636320559558289637499333234189027555736503532976933580155113216375112376602494440332081693421760107801997202993943248133553037972578065146979103821504309201956151806239363363707083104308453677710893895826952897945433710356877092419573637185600878587619026152003845608126295557066197481359691920038151895144395749894452577358554556213295794634957466897080766568639773450786465710009300312465610907339391344656301500722540298761408804900629876630188194682249403761908768363878419194201826718684214132524131563381880522887601316185967014322932591276084529856893125767697723612984149968814178319860074371280277953789129761085188099662903890076362539046652046681462849313346117380028394734064233006512118083771477500511237086690909117685224740827885657462606350714375478446084527913754489550354173489072422432897977533526800471094248197896367641412613117860025348465500018968768623567781617002073264488195979515233459642549734054161056585218593326969141222233625324222970244716305231350724505350683462448459533701752469589058007473911086903066828379450598033928337093704554812020600278654356225469492412053700583889768335309977477320610548434447360066227460490556358300631704098439026289320760589996537954448973454466056055754757792542011849614231010712491174284979979321044788928998854896236394000176959974829481627659022799147275491187594997243119430957419982099203093103649706388164797505674628671496283588007618395788041068171694485110065691790760938410617451059310062586535828386549059006614924907719478402691411018911730959459020897688483494010554820028963528340739567043201714311087795065467679967386304741264665970733380148904130614791032552116506807480001935258113476632791732116509784425847389341301267166901091310752726951180493690693199381863992389517869558407465630560911608565227397581181207616089447689710935735252243613859900665807082660082876024293991183704104147000435354763312925378869557618789573840751687201542453885251303711977980776447993900850588382895005424067957574948073515444494524426356511942842316702029181855159849546866809455573435641552599643753123605582858531688799991254645935221216479432715544869793209438432864354121840756582097137160344537471449021144736318552646509191478812826698929754736674358815129976788778175084870908069112720293223137959905138886686136177542411467323621036643856033389659567845727125747036713092676974094206914990142500340234939142304961214982252702895037113023381186602628630998546405047971856519293415376791180248179871824679766900507432809640171010185640314264912527471456674126217917467836352505560615219571201761822438833092295945499446491326886642989678626639817724563421568001390267144991452129810901831944925658196865727519997835881813063120710745840955467206024346606796168745703441602188503527670326246470933713180526626411759588798413507634066044776632889384902254017432808372151124410583916463442953124141897341042128530393277455981600932360850482989493141131833615891741386323934603417597323755985620357291635877764527449132263803774338719187677334657092710008560439726642420963457636748364506324577089575117038603016841603034318461314317474430430720336459020386773196513092892048932133133992124830367679313080825869759921463296732141200240372505113036185782433602435053033828651256000202033444959542084416702491985391777104841867874336913379690536522971308044681908947969089286688836756842038232682224894018397358518040477974469080627608216278971704897379235329503615976128966497562239079176116295545044347958412040727435768307791252445181876547130154200074907624466055700068156650355986953992998625664747163704561908368601742207313211166455710722726429002770644835089914471990917961556942120791857510151037199140439111277422436408023635200250523929836848467221667882496722575074927819370434592663399733467723458572011512439421220546054012713894271319821297500660089637529779321608780034416831346810349283410392259488184402169276811691986706595565241800169775121516336567205886709871791235732551058636870340515570623700417620442589724182549766628170166189432408923010478885415963999313345289700277464009103909985339756390057948065785705020588050350326206132992639578982185990320257110576437990784007431939632986161924777710996143204322735334421282357541623267026383174411674551190452999454586657793792680827266112923548014191929216692051747615114232942735230771269003616351557977104778721152412645196004757005348394710888551491072174055324019276334463685024957027904442913209298883891290092246613428929657452487543176110026904464046274048517852957328547650957603730777697277561577475016318927654250808635928806454608413033142362437590040364808573407833315762821429016140218665724550610012209901579285600002754731519131074197902755418136525038098353080533836613889060892241539291742458425205306747889337689362751888595598345098569784456786091370366931195898664722227757310133734003899323147391877367475942479450828126878789454154231834174087513881564396793790437201981584774238937855893815368878172478922415218779900933543046495328290807486323663034981821595407748572595302065707801159303029528948726997266709590940723423726278769268343213533796381925234953030136277097252510659378669700394370118918444609584136431004948390648089743412649203979528342348308303197966258235661747718916004449954437032686177956412715472160686822574317539799343249232795048824463184745662975818312891207094093733881722088498872271968944248259486901542331366061454401295937384759688677980116600219997357286487069922983544988073550189584407693697086103675723822189564543044664241336633008501354900782304213425529364719777447757140501072240708784299669491992051674833545621964887318743727951220326367807912265500267601792187842176767191646380596201124887634925276135942509012215736762027800858386850961687772167424629568256617278523342557416128464648913345511359184367521402913669772445269199766066098638090696595916340613961160242938789815125657509583455127234831882934056902971716719444945019883604754893319366943172914921455307799057646932025475211330893463829049698591787286206322434694303851797675920918258748359635594046141253054127983336110699464866522767430321226382398023206783582029564223404338987872526443963547203548835093231473000654954992798557747682457849643760271116625763681348822111798636801994237561348873272320349079725427783336720040801838552072097015975522614789853250142154179475051814996760205061349067132338045640275642275361213219975532704271752242506550640170859714704810580530117676772053556707017158279242944387021975923044224666113537650563559352710319713312663290579220347626253114416317704679981292756002846217055877150020692321011573731152271936867358666285035925061965894917811187446205859226169894772775913028579088224078834505826435160358549142821886647186899030456103691029191764729902743624522547752888729446328787092566737696897851763066706789006435402915792169747971135168889763673798072646304967433198156463193264022440369431917269100026634180437307655603246168786138394543526503177568974206559380044333859877133798947172236795862250652579993162834551211945624507927987868977076978057959204255844961238084493752933859919862484543219717614973644778955193130990012969106717884959393472043521790811350628848290848284912054223391496153226051075631555651332555475663666305385811056630613976906316990102639365068044897880937604315367886184940442170850148472350348542508621109221825915736467868399733891990572561756536019255636221990655044307798698057811268157452332235856850035087644274368245817138998082682232367334687117783015127267363770673317282141712294798195084026420418669960936568170678750089028307045196201524519375340780775878637486582280879284345500792960552761924042046518867038123556622436473884511869861624272043810293904306237927279403344847394694811154291927868204866457852268349763470485213366454813513543955544243075735628355388763063779023236223129772774220524696249019971476474566354780724282321115640657840046631589476347877039414496609439555809571377281399882318744543567836192022284172658676304531124392754015475236426362754806117675610163879055456468742622482757131997856472758121104955363562194117297620450911720005064372697755788070377054534579702423832794431609499087360123299447690564600880798523572200792860561085340802282929596383898417140390203737038718698667682839278084025274252926660561988939358696947246726432611622538469656784313799862765857325833623958587058744577634969521219337859891778002298397406978283267282017971514223793901239175399116208370297463134971838927951005606197110782273726097677418524850544255656529162226272178391348641420350609531305559506546803695896817461977914298069863249940137875879488346775865583051967492506863800860598512458432609408722108024663586791440063146490131016688615194788827503633753728339076450961351693560684358969070183122103275782731741163845920501812774869400543861737655695787512600105422166003892730363927782941627403769924633136425717092188704695900647129486822658985557251967470506496710986325214602750570060722352188159003547564755854567740955253806562943603843394910193016896332278135591111557499657075083049416257858931372772612981534875451018496524527600838727241656772856516451030041494505728720431561126678178569891660900661619325740630638080075722525409015980249715422989939687700159282705667094688583145807906159109696925551069163125707662586278890836294264887533879587600540145732831039973945434362890015671348293189079859341413390634603579716636988598739255607086852109226904428956290486578605097607281974252840585673500816962709920837975932424621141994899153120222570485737473351675512341859880837298650143747800543093805152815731391406314565258405310767084452108139206929341412157750827750289163572272084419915074445837429698427340934781123582768653912505941155860591750082404467805250778968673692870970845807487054903130315584015238863061262114471357383478736060180926166368613592076078839608547750681856269014836119424301100660676625003241220976419595540951001102918606782291715130879444240881645833293018090531120084506817788640224838942443370008329286767709045289083167748394394789235337183227338729237524368903090873403812906154872755887767358007559570125023933613094323832984211791880320020797673357333178754847437579574528186817657379948996426612795270164732823050334947308003357481944971091269835110155328673144597765307980641881429696435468071276798542452292417392789614329753865809976657567366825555711239066219687710612574236420494321039155430201006224327358264684300052852105528511878409055232559572448786205868560129047023663714065395074644601719952946628802449110623289853387808913642158817947769579432773951696066305175213146805903534182528272055653654937058015737169722023504161248115377942815104692406145055606099814342042227859617932675478561796042713504806137432089231062339025426614981227048385570870395200912250136344134380405155890522774296411064031791009870790154203010948069381240580527327840386737583628249782491104461321147308409301153484009957873958899398627654499958182912384085039126739061769605351049561719400715128631725395343977102073160954475345770966163715210373406187543089937873651368799037112240396772047229554734655494505516502406291167777647734036227342243760079082855139469017884232173340169860810016380921377303519910146465087181435460541351888961656785710890387708156876030485084802404539370037459421728455909260897701651097698324960566420319173532219195983462312570477973046505095466634118229251097079778878775761750203316798475186054671595264389195477431934979737941779079748896567120697791407707019731124379096590145818134375774885260124219016411502878538191109344746575293303213648195467891510191659904235775381001550925595194628821566413780277139376190630643980790815311255059439340962097931845314892686416007346686454300218955874728826199373077313168221228972819188512951224166541946399479874763449612681161774878165589158922105228141017216119215537843420665103317856902665832571854499246947979067537075604702556830742151727579926152568411412156268161473002449781319926651411733893299104587519093958538893201466971453970697283509996677488072956623674544970598082160228547999305177741580972919658799575753436981592761060116390668186095969419539840903729291553624439497870009208043299179382317533507053532267619537605843379845102900580333795204369705654054726254629084183760563058183951369380907159754730960679754749199778867049460853197610230241386156938882273427998883515015412746997593878959024447909573045856048149610047057920383927731536711611399299892469418408906805208511997967286014263703343820638684556300355591045019992173935044736400113543371507155262650978228579151532891593098480534571470943898140513323091901367222223909107969896093670647356220064566044995262113009051311785980877214576409759736930912359983494950904573441927744369407646988756232850469828315057401662918791148882240710960702581686851185245573737532069636423675716413944744940727788417171803072660007276795099393520194098072901758818701155963047534997238033996058482339300776713133872485776953951689807254908992056268869135496064291020219552525245129633052848116572751956706171186968720035021873053902758421804686179420978252341122612556578449873267262342364296592383386659367684613171707025927047387547637414990482854017780228594718009733838552023423377570361279556535892256741150885347808096480186659347642386433015146644812590756691022292580062695004525790588391817283047823845012078359829966806245323759580789334679957238560379093958472575579408879618044125341100283001279814419040796703490466228653805018715389682381471923844722652004321247875724481203395379808370926794542020151416936525732080339401751326506979132631453472992646353224367481635187933726201086066165335681991396939096943737181695566826165033136328926159711003362025221599199184342231150767385329845581421874690906201555174790044581393712733300844913048320050269087753688849039741362979642869500289399520148127353294369592912155177560956265994232712418468980398689277131003121195975004479379701598742226214077555567610728717044129785026368721587245796575465228859021061022518432772151998938973388101021759153931679662813368438381766484990854690698559053618368249151438741188484084903417965694722503200458648444651983601575789791328669292894398516031589007398027140442529415266557708475037347433261694478884661026031543638441036869233582164855002732285909611783011165147456102934962033867930417065622570112076064319768868601163705942034473123447408061969360415164030276726537501085995434425948842501031403119937357304606002682647300092729167678712672220999162875245177085534670671841978481670215993945995823193529478354529457167499508535720262983541551627968034947246436970012113353344709055976850241938542893387910811834014340693477589307637737329535735370625938374263624029540527514438863945163874026616431959442598158086891862899024949503232354867064870497893669503895656664804340748997891785909444441288925916497620418692682086100824185660280969585802553432219606686630026162830940463874465799763519998173801507475489339391647595669707886293892486088787055483645459193715806223316259120694018940288443062728142876218237017651097509200830166843961296062616989319792550353381211761046417539284067055259090165857313759537868684262922999423635233422963892414873110254656739307125579263234646569135630729651607075553942478781235770197940949967491222129891103900706928534789278870491099079839862872216359895508424126054009526042241966013330629006584986156083414720185614647854492177379071033734147202169659326812374757061552483222336695447786362608241196619297555076834848106210805975885986314892545960832564464693481522324709119071074158872990700676851798347673542179835431217700309528905038486307531323885785026463887912496700807336293642884636883178300417988413696679889335109596942049655552758569140863940606645041981312871860545926261399188471449563888073813753073077330068417584697330060372369646787486645452676923984905748018105952118861527566108786345163869130939241311802684112694619377337790912810326651811818688360832626670105361469048915479872625660880322231178071316323624775146320386249081674293271597394763148476933717518609986535758354316803157781581409903396719368507424848804032640466143093972601802082128227789356030923761895110136669603121292247272596857426861434382887518316234980776556565674082610782198106660433580460723569307612620031508683973555461638266822975251123416191990058558074674921550689723224768288536890659936857357014213495531115217066288304258580234876272480562195452052598005901422916115904833020215148470399826081627150319246016114812006264939291592707415774366300222284814018918688889804497823229000820400602752598366023844120203452608489127139208331933197364924014883806997238109929643138081389956650733691727713070569824544841902182185397049527271872138279019315561810830965198236879882746518770152145280046112334496934467075277639619716031019192465600014991139710541523327229741043630606253684249780406794142392773944238732034757135153188188737074879117362633806091890348667617584103351793204170683950329602564751728203247786792511854016002377018987172867209797380330983160613751268037819524170254645088716216168614639454887742152384504079767278165757710607075647662630080469670987680740774260823647435199551404659682871824036527525336911577384305607582303550936755613023722370843856619339777100025306507521242620041343665938422800627619795742194555197553222053945690883433334118837714446566366264909904090647749548633860561054316843649431062989440098015793474811737262373038838365274712172699851123639232648232463243800786494485739417356546919992414841096333242883730022801134781808911625142751583203009763411089501240309217692705957636891196831125734502838939580621571268293257040571798261347267970954653808250623774028526695118376894446463466480755693142869359999016955616598681550354221001369036822106777283157201575607631509129906563064517048215845335353634486315515862392577862413822883436727615299657810562641278361651347508065894567064921381018635972421797205990091554075880449365537455136967753470683048248471362323128317414732644147741008929398841266591321201633794949271382857395080999866945710543750893349647810041750219803979879507632675197387805560323971279334117843849658693789092602882267965782060976339206516160836865231550767378347197652110313629015480469023648263820205965238522518514013114381463047291449742658681932418343702442416755685555644389041920175965483129552938246934849862522101321070649172180604258104989305297363471579244132686992585621479596114858568376060747531020229798649935209944443701545369325828660111154563576810882482263707782881358936101976903052034460786116414398127118587839224788939724313570384308934882273094110646013588578246979969074251013856993917038468381798999471563026617613444145439449514264585735686369061295810224420110163450857544619716891632278438354631137795858870610218278021053391128705140424969730691060145179015545794611269978382691711275284568849025969484890479045837719161678923448351695504767931781516516234388381310429464039280436587075053259133204209290767693769047641660883599040360081721615592883546021035713898757613122324187028514303971119430114344610776447918402191235563376651769076826655325829935998272526681835575602608640277882032231207962257280947717400772036426396539929047074578243744724973313512968199507948626109067296763719894340486773458450414549181903432448063082844106290710895207157846686100966706739780177867353061825308147560744919926770931032639190358766532244922368633167460858720370645633874086021622971231787881897191513943316671949922017486166299538031532200994178035950979839944510030037422111759726618183525251860175791600119096695869801842374747126932889938516426178460917798508341961350874541070234940031149514948693665091526690275694466313417829230081995431186256618873996026609643318086505135385606186690288808173244607563311434226392741394382332641221262579382282167307077351208034792733306922717352751230723954227348027568874606264879047480609887684821684554686290726923521970032396058217932491239620277612466089466367855184011364759913432203156063451455906203369410600485244214664973916392655373702809784147777026757659095283190693451406181051858895075435431292425918560188231447767015004409204993784643931297290034488998987401496929576636535347152279209798195450474573211785184910762912566177437769694287337163305430450597342959674888296273113957960411542471538862830838142656593633031155680150866202391784316380971688483798686020655920722961822172254982264040536188098929015107953527589661899803447937796496031187636889476106040991735294146339946860798930914447752502678910118339025056477539129409826769977720591782469298005458303546235424498168533069951569540980469746843481277069465862208750637184313393116317645175654810371445514149461066251774350583559486393935159586745695318942145695328211642828602052357175315377886147452365172435097459523322101626009895488585615837356762614975829350508021898231528583737487948718588856574222366200750348423380062416244970906505178581481228008395119516917394460353687407783541977147571227144636132325010363880916927355091274297944637024875226054811618600021914238770743711673649462886621346149956004935599708621413757213460903632631154463575243840080328435228408018544091883613384318295618199157092322049642180554585335823871376296616212712080371538817470534927239455328671011896273195308110400477082465096161272122666739256746363226735980095964559670002374609293547174318847534797421869715741063893376077688289973424871889762299750512275748695120163412600377448291338275650711353473642282978579044223935722157221966797649375389177254639708125988594875734237957689729785316759838472207878440615778630738738099292710541250496462081329532760399519554984218438446704389207590684622459811637116365734527666189979315124614788197388625210795362315641882272131129469470932397633307588257642729849731472314007126993475641663328022594938015690452860909167508206819387908118647545749604146157536408361297699615361361319736151394037463267714111493404560818727127086947440256985051332248103484222949505453578989699071855901769403371239705890472865183480607872104210659104658753736031897404911101535166936027363720582548777316099220940625426768378753075783319232292963452412055406151931231335103477701616742880092448279431234986919810116770544229978160989916852469943392702090121430028908391475181927917038865148336143971108488251952979361480868905428687663423413151418420122377886165609141592185585197578839970529949129401962472844854581846328961712505012455098993877335487159283665879354028020418707464648285340900012400473219925354309842044115931903710033633801570589298022177821704980078340584449312182150972404290028627574180461880320378666547797002593537228008776871269000090926592341137504642573469465243451915533007631576994211086315562233382518308986152968739509383899959554715456040229542241025733386560653212273772601063413264010296387262472096686219446595508975587702386610799656546771012771766853929151922731059322159730907906664208613054416872198048925222608670727443537442002539139691398461360561270409836907181565786295478259300995949542295759493485844156823459951348343351170257736196933542144226237338909795358471146343851354699390442109621266159868367431828013725198995384982759527878820212040352724388868989637341552706609143321530115785021190383206182477481746516292337103782720448120529982528582976145004642306158687716262372822656419289967686218441399772049935394564269774409272727028131868609253857487768275914497385969197965630592491129057580476916142990002235206570643006849058998388140946082953603454378182597171812933392349042854228334740586142704575707437669541256059159174817042080812362652410314769414491599502139538582637953185133262940166256292666498311661841873327090554871121545061325499413718305530606305644578130838922161940243248946184464908602666087483957691905039261762756124980263914649492207032576045269757667534224675585168324160902857719464328695928448606029306720372256918002875049165424490131822432501054968717262858336359784538613706471237494498430244372152181986649822185101710287608058810948761967259850620978522463820411114971904210518434910452912219967189735574251839727041943638492712341254653547529884811127270923972444681231082943583984828486914299228153576454296926740904816920955441905711289954036328270645113805125815653366859214704074849676802437111993337606477469076844451128222112062089337187512112849165510113983324244654476952871213543230637537243477635352521839614869585300800711407599175432984822176433765759108050003631516045790477355954407618549176454440980053013072423319150363876807856562979641198655113792533281993394536650597605743410145565389693834201585666011418020700518513513683679332714818188950596960113438533467656562573115651135136687154118583578663831251919528889284831142648284414117897669648909800659458726980948951375354440022817683041195786425073621203207746554643648698908391639965485995561273740479038831617517273602304005623284960605202266704658133012501714625518683769540477105910499485134860233633269039064599044484422787829241607463827313874022121465276131958304394789062469320847584555109588029732772822973321109988705953050620296364245162872031637502642786266461162388850342968270091324539679738315493849915026407121129483877503829951529917643205387662410125822923832357836995953633455465875212256899822865340919819778411714470165193628473288343638993178193968470834494255465925336310025737353981706866154290379247714504001115158482142775035678230161827164493636265803939186413831094865025342497831412455111488293164457844423273496736791967518230940722978176962620802076606703224507951488392600558821208014991057906599633614233194296049677101122728163946289076948696025116116303802797561199542894286838767693645584192104786961151282417476845540248584125527256440942261614924247495405271328254294993726229083864993504245317753005784134062125005469755811773300241483391528447196695064285788552742021409906811269061253097960935370551100725423289986201679788269363368843005076959034976260258903949786928151241342868571415223041948962711635223895662887144061977008958866689993295560192212724627791973979383444664177810129739431612198818045482082265610386717131126517709042466099620201234532818985007210572648725437000201928019108755689406385542209999272646038779341411431269612004200839895957220767548065867336256045483282073053456717516057592938905383825454603121674591416897231986390240055883188538185315713616229959956981010583342914289604184684700147471856009160853748599556870473386872433410384687055258118470878863909248630832499380862515936300949101053415630689161597797555815085174954768470101066138171945960591328020471336999692600407041231926363787267055146547557728651144009568157172536801688679738032018603629912930645977486531439148231200553210154345438167908726125684687803988606499613345114287906193666556480057773426738049761841054233089452842699619438944631300842310686242052196130272471850708531665780554984479077421021971260869976832904276924234537635248324391592797750847456658021389260070690808128047503615383767803291688018985415405560241978358928980906122360234777677289688406906085195722786751512295394751840647494694061784836520603790322343543433531720105872396972466889823627229189882008379077233799995140529410276644127061278721238438483175328006803589458033172679959709482629352807708477630187485394467081222138971707482544459445076734233727769630539874214318843534012498076477875691446063710590974909325777886413022780311866371122797374707641242265931920886714065331817029009903545679009782121307513936946548741724442810152488087020686954854780512574821799438548729086000215777774267500911055957384042060691405897939426307667049915667879504237150735968101536349728384808666060211679872561619968991422302899937201425540289197704991894199900988250081013122154062619878058915993869722337709839261103479766434988270314518222302481449868021194057500519695816792646442314620564950752322413848232374922048032892440023179663196964149130364709829011828786094861703955685649619210508092781968763864423924459452275903218042015418233624639486942119113371365048125785716011995647842123722878281208851962026423774888306228900027606045480017447585901592158723629781360308803792530617198459004239168827724815640893319869709603239580153241626748048176358549143526289868056559234556065887803956494102497131798148689611254623774829515810262697034235135843399672781388643751153502115856820885592735027149752424946181717138885149026204366536469206544615324785381449549900660894699631043644108249265031920348511645447593121302949308620288380226600463878478970456046843847884624594777520393477433065087615397459384795575606224983348638041643720381414438935780045943982483141357144449897276959684427736462217389162996430503988271312582945937421414118572635459365128642307897009851830046080627060292797526740877496460578826759866856651621376503842431643338547925070851152813575269892520695609697621391543858875958094237970023791341400304377550306043206847237359706617431313305604815054618634502733171937108811717651655395700785305712998518336675013538232819214214205230201060151570131673760976704854957530004430543946973766765103620128811280662081366583941163865383630528079351971131287434921279864072227359880348651456866401344109370323570299082964863485730909590129759474973596399677646220026220528229637253750337986166550164719015380204525911630645295556392192742027011903172537045398143939782518781664892183192704456172264051734646380234338900278505725944408716282128100744299886085999296786794578703466191508788121852632956942619928760045716523991390035976454994266704246616852841641031823053807010168624152635940156663209390228937748927884125381907080673126955062418496835820822492722278883110083702145182224286006958702141968030894101487668831407135333916225517730304052450246964643360884731988590242971015276199532563187848108133945078222712711140513129101548236645182708333058453312416830775821098956080828296563761125107972362678165049515517858514594145835242509867567792748977836781724842936680044021412890107342149535612607095369124403128814716200641023824623010115518973858219919133662936996334698981556982324735764227840429780485107427518358933730910991906978843892074481595627324656024510377986877688224356623766164036002504075457992644013163097159519588010463577045804378520052634816180428365453822052830354832418188345322218229535364468997160379904950591019107004290582334342653860671839418700094238572573445331090067626499919024906103593340683172981552551829050516727781697600881636395224961570828753628143793059881324080113513211406028694487615995894412359159412997700558011878090607508331232875365720692216283924483479048696226319420668940733284753905613366438383122590774119526040966974551602328364127522898741924624072898205691433387709117123009665878272488930589401929614348167726305255216887833477991324625865613691224938881580929990220716316458695162080148443564053532577348825452938307266830585297679878090991701211638628460937685788076674088592675509021310808818038066420527005486865841383069354850559444596844688478239015565223179336017172500968476839362526055612062660600913360857258667512064216796380988430815060593164654786337081316859025148463338026748420628627847976758983677969424972533597623568056155921609939587450659938747445781735735306603102332047198910682801062931015509308534797531621101504160986668775004194414975312061831557015029604598480669579901640730705032406035373257234530566704056438774112526849946026625731168671957390756256522416619787308612853592239086359006572755183978294052874769060623445710673467110040149473971830327856247775272678664567448102903202236802649711204158956885619028252860230187324479983656777961424508379299505833500051917071101915079611185499532618903830745302568323312961408929128897496180272815450380919296643212411682130574543920488232492212039348344478033055980299741403910339224819898519234548824528870080619570740484764169483425620285522556784408812782756167834177821781745691138236417053393542067948102898251486438460715542125511068893086318360992230304178911995301322446951981079597294111934790626377083616475579600118938341334210239244084517689949583704179057202069200633683791326176234758659633966910951013151233790839583034798386522934851794530654456332019643189051393165485833654867067037766453205615457905333198488057068080285181390203504393218255675365629762923267696455648474431731347010361536107216967142032871592357343722386249041794751279407879804961032736132378006670057415138138020611478652515790461117649756605141492732359750511913331072970209570654052493757719589339290535149264006838467300865453331788686196199802978059724911456348980328875483055320627493461674010033279007175955046502112598627623817637036678715162640945124289057435873793380934214916690356588135548559335402241226501192804099810672227132347812765475634271431525955126806351334800477915095025190046273029138597507530825929146493570225962309753749452815254519626323338613794809928081694633580593361012396417659103845106839274954622941388903966772127314952394611895505211377769612942813596320321941956007588885768008716838532915748750415919828553130514896599672276252815180446590106051005384076510360644330312277515548729778120951226239726329924720240083437638410424059121216240468738013694076462763266431464747251621430784348581759505801281177029625566734076619739749529401814634509181180795441954360872147341016328340817960849240087678152818732452251491346894751791482395531884388587610851767134287687382723455459592388398223795182542406993942572582585409715847556407696706000303256001531147011669748417831141472441582395986244099905500271064770586979608174702008349218940049441681552567915581951915650118533594526378095437559592726719197957113485932307911396730785553641852557007384808727961836241364675374339484419814513715333964981374468031982656705629475796509209416602737901178651210230144231526135559799591364419594034952121445625953301054837766191153880634388523557883756380631869562341171214184410557720848850647663596904879984268046433038222349609430525704362211621830828944484369181448262178261596442804732776135312657799346201954126515018047088113559104222404318209327752104244409034259798957475778893249448408196934828693752931093897349052029636313109442858877870029037815441916609232660657228847117534421184761506700713009252804507864384355254841205785144513708748702080656439559094550502199672990284777211902713826922610071380291446133165041269936640882494117204277004145303049158272876901279476965146963885524811923719555464415219038306493767756200264638237551349830028744121341655266857956184947217768698734992284266728649762536640188922844019191556631752824095880193177957407083655262544349579189512054040897986609090900118770041782020223635986553368774227517439928858754535857041560208001463264235864319655595943430535047745335297910014588337139035384745322093288779347585273382770239022137967268757786591107597730682380013881458319051606084816253178510062785295535288603805574271812594214741841957934201863334232048655003303439700927947588596829157800241733805448491734997535010267375480372502797529574318301163671008153200767416563285373510469619350782538927949572190394764676436205968149185079326260056458673766563603626526222776089167984186760215656902594665299811646001389364283269093756482304003256627644545672316383160328450189972136499179466441610147984749859698602592313806253195435462895925131494338819008170048180507274517485648822301089019500736267881455809779051561196372381608246579758667704173885440037987188442655561590946545714987464908776305846772054889227536784652633384560203946054227893086219187817347700026997385990409543708920447797890834824235423125731886217139094829641607701474557123566556017013122348836338340306063113707672456755413714291579998259143123826600234701319980974804374599960597226262659991719526800843681217660894930338408223665395058715520918833931985580416148971008062639360666641679511150398333570098869450022555367377030338245403804960693126950594059847032337064831076441411726184608170366350263885681208775971667263825830702547175768472158985541804126673893511456745817087872229316330594976884387019199141063812278383150615563307128747163341100601840380908899856040615974030565002897594933601867563378981376175582146505865011934440387718377937797057263833550814746497199379676652987800974707061509556191383830386684855440740478274854345688877644691469871578346103388692904293825625171901821055812649106505054152653596314878676853192814007880565025716685233521162426852325824456599321511246988840256300078801917738674615671784909629987409189250022739642585521872851124341079094998815086487514066641801184300012780240338745799003097243834737481176539901859687983440816428920369158226537122053663766474067274094002876625804436095839553726123769778619295470521249289042922141499277456434961496850376617318919710493038626091142773471970561768521947334522564792529496078952505704435854023526760859375432632445949331755714313736879068025482149132517664490043389070879375957077157025014731217370539184708921553583333127375772085727924140142819768666372380994428024777634925425485918064518471456023434517203071685225452646774312905579203800820842986421059136689137822963497088290501858308526573039884947542372323391259003691890038117550290755293326630189842282298744548884886904690692311970038454677265951426397704372502906188790982563672362550532736973333108573406677579079406913725958227056991082281923918737165649701916909933068814240641496650738276268782120118124725651504425738812831895122903210773956716044100846979647351784863307151923884425427226361700922199222248397235694430943859881802933336851162136024172860952495897412902546759388934137875240728621050914115135606910131388432510356341983226778633747355463910199275912024495939049291582050101226603632138329637964723338886800965910493305269888545443021387060692826370306428601207144579209071983040574806158381261730831509747512845352345505840224450120870691957751616165793301425779999874491006712771054728941805739556363449725124511705876941876993074479224379396814612828465110246869276584654216767542222851309277740257968180970515058602721364726038196101448928137582172411570868458331945509985543957848324463398969747380419171922209971224071534360846345794757304552538433382207095437780795395617491321261331728475806437573760700778000072360168648711501119830945448876519822830199876807254003484196602816774581126054925246106190929413461499705144163608757748041289468719097227745521420105329332544333781192795126734576190192524969619691617069582319244204850963719907552060209194403312270932331308824305535729122137204418215652340423523284770634503328587679740767576213927804678104019696182933949005671104225544143791038377938396073092086918263171654669994859951308552527364909673868411879043936158393523155164666375401363827871327985457691135062447713343953174821259538834049532922602911422784779104363342389080004056149926477763273247453822277135714778022803795272358597395735271549072657562484704491142386352351973802182045939375856858745876653747020434291734755258113705634302221520368225452820929438715707138843382477634010601243180821594230770772749471218792498426410324361662935262961036988290757726703326843767687470245188051098311498602623741366261902919121272429159547713597568282231944309928502964853311420196510060164948594451010995391843877918520130863885155884481695881561539601872074005285910695152480799441591027275497192913225104108151881226340160717534649089467248326891651400974632009259708002691546150166952322436928569313147166265412423983708758605088076274265656474670111904065730379846239191824945943233792959933173399091506203036323500595338931168308439854298794685955598984976338817182190646443649386013749106459928804661668687875191750158994095356035440288241320978174671170414268239447102804237424689407308233460034232225272830978004747024722301140201631207496658044114442332630621815951195944408657540162560419682428341589931946865776830851635568786921144976444159290723570824482749093201953788779007686694203194779417007983642793910711458910408782207304795522433044212322161061549343992234167443033844794251884450463541403546756708958588646594488753230373028421639979422475720474252966021836480483274884667986806296549728032356203050804435344361608095875152140981609767907619311102666784189913998104773467658982554799963201395485512732058075502537172835488996478210068726676523830977612010470493258991105917826450571722329314576221570265131956462141641437167684965724826642361644361228211197131377319209508858279858446316450240158318983522831859456359157843349724022303822749291961898908155131310083246685173393622480528828184109806530632444814233674907669213990597339864027874267647864251504525440229951750733406002398750763683832641999386802781853318080153338426619123670573792599542272037252201516521642092706856192580690394676893006947495788168256839031402964081397188775223417136308035785143281429729474321712864902186507651785709243549499492577777400078287117931371711552000951532319689427823494160875805648385488160673087213283396885842388464149797913319858108989080001692651208681163103269399745907145275027756962058187099697903322199651310130274143572599224938281849644187206324635996434156939303758285407972306604829049970720607674783866727413290329217743829499279981224759263323061172130629583066797118256454874687068001430891875872113563880374667908448263552194814644554010561778894569995639206802117430032628865841113712043779587267395466093804813584476825982224862980413067354096569738073496659132794823547153811454768218548577371031411333967406706077184308093879449639107869990849594250840525053482873339277151803842453525803239291946638813238436267072155902830020282222543596676330851723109789135789289741480219934230700524968047214424054886192603972199219352062810831965816846417328994798462630213647431417276668040323012204395623012044456325859532930450068175765451856758974015820388795180103597452016829842882459521394888926084726162126998503689133233737353850703569136856753134233217004663128213130880053842100016463854025992869081455119224331376243371156896874188757827720740734315987117380150353174977094148168707487809657712127147194534677260491793574816480739296247421281119153970687668419553041254643924499394565315251385101424590704423895455221710338650475275820009969000724712315930405838426898023201890977231538269082594569703673616463136651677046534312411152458864815095509984013850718211565325531906571277599218076003196686263462010881558616054593217458151645397437931699983105292806840560790051845799843546740807261944214635808126599664517438833605709033331366058649957781533760836240358212328630078178887227744374763735518390662849510426921658473215696092645983762000370261592026110434635114909473734861198135515754231656580648968003314739303367397681681303219034960369530282355966516085572342984614040897101518828738087557902946709690639454993552587606616831231132848307070406184069722794068892397275285736882744041518139180027171726365433737012371783752413499596089434120673112837052762110691187290206217075863903664800421116998713596052129707263145276228636627220913333318012591469618368288804464696493723403726748034080518192701813595687819326717534559902141601423671238545938204870958570925857889675409566808152815084790850425503321977093566608649131002580508084918594876344062862509974766839346288238554598483004358229438324595782122436452394625445817500473767358936544338418744173221991571135291420241039185558280927519117922895524481003839722473390520040785637328897608611855063958194608861534372985485366006443202921316434444226956503041123678074341729070732061188227272949450951716883948550614262132049531474210584611781162611840044915219151329653373326693972571781109896547230303788469530404806070157949179759096783025018009180817468577525298348626773072975974609830038149836353498702651586504346661063054414684131668233853831692490447740909907709195251331516445605351723911972180135871746847742885435063730146083703864588671048678205631949805098578272302411962785226734231216669905398802604012576343048942181521479677092112261731734016789350734043760855667769177713280757872030170925170266393079804798349190298197817409074206590309730985383921805975213999429830536736044953450120061348720126163959776862175656986942575753713326003682413606825185145661371847514670368310475702364681024736138474288084430175734902342944851370824713952147699544377096575104982651133207874489359622481701587479523279702417635780464506316849385375512821055955255027778137256316409174632486283909881377725489402713414631535960447530192184684447304440408156301119977583274660177986384296464863707703063905509180963507722338471667752720598684443730872087068435149190625768149711408822619478984632380545137764911601975300739251535365327900322843674897842692357751872594773461484955771116125535929922030177445495758934916441852505149900433353438892711807392184101940930147567838843900821734770472747031857949621845451098207621637038080402904709806357702001257138706953060508197325331518659359793184230890644055931743808876764840858387871118257170557824637986205957540328204506912134724972080744989399379518281906731457755633534839233061898235721029634362861088852947552704767000116202937259121600161925236363803134694622383348557643190961254883046598038971826932389752055214503108860929777989681816107734619049576731123044546894049072216610387039892462034998845791491582203539032185709282491246236387182372564616115499766926283549039582050712869528399754272432723008640134280612352283737065104519527762268965525213356822703063894190133024391669535393374144506299725769137748479588748134290240558681300503130228195510919463178841488691095169606875287378171267988376685300750853210781098740309927029325808407351344314086667779633215131712465282213052469917843055929123751905096607893317849391429228487202056257785929782436515843582367412107904100536946834227421416961849627028149002173506988630537443476838585073386323413022159133587805743346838187912279811314151113305636280679850591943730529660387684042780780748073405522958653519042255480029736977740367165992381363822981679402309724169967984716038072047238488276419006248521439973097357512399102113787094586331387122476899346178354678949536442339687724248524895529411342147175282819266641042374999352277006940986475681397639532811443739164115115837336343943978456749657167798521776919612177377716833825908028611428424934852242286274975528862409787799820632336171407397660068520402597133014267919884569813755888864781767890084827338351969948941513564997923760216573263607779227169798361684901467615041134115144014967494883977247029314099147357450045742486206218617779380178676227075055809715478507355805687073075894107596811838203752455219234771896855459355056217864261129204327727304240304105921683218934168977754204016723512545838169447133429843293333687716782083869667282969770220139608330602151235116470460827965578935383564960434240278112198672752186399772549840734922092376167570038384251896622742076861130023842885612218186390670447204884302526875458625443703492449035723078916036772782355123917665467157497412633034062710608231105783492097163075509228587215947798367799185016343163675618706777279134376605118409554372342498662652124604334103537294395293285036884699210310500824148627262681333806581225621526900590803050194125345936291296617125124637943825763437926122763647047869493455556589074204816209507111717619527636132362074303666243476110642656405914398422487377969737147182414241546921132602583032167009283066956318395413989831025124626522718987374446233272610000798951416313455716191548981800029351045971405580444545319096308088520248010399553049039280228531386785511407214977482320720844648677846697410478162626951993082197183471920020600991100211522267480532246413069384892668115297024453786170604598491793072926402531747834122893688810440037577595146270603972850039720955981150092387336077790713733884477411546634564846786202520798404225237326181899621304511893304539380415795603926279806246414065573466459917141279598910677309170486120374141920759259347123898363354243321439651543962683076996794890084677437780836731242604309767983374646990018088100230977803419947071276184206438032151880533715026139057082475154309623341184362910430432343246253827021982841454848674520468581973016238361783531802876965469824306521185876098140034473984516826851193032568493117398525738494647009923262519023153527189458180617050545663395287962174383083830434286151665289109347675727242170092922430359035516366866622131218281958664577052281397159090646596032071163376539773580079576147654744395914518945081388369154937993397089780637716047710456428295080010332688777311575342115540124196547570653896633806400990860254012183896890427555533766698210528418129919696728514684415759590859152084960791592641520883039252470034529639457075194382780416658920981994378679829306416397209799811025709774500821886165513053307890646549801046040948481686590805198739500142238415077624702255303678243204367019471967749712596286721740270702093060948412957270873339474593987702841009424978927479921152432013985110747227232438514071126201845093519902372920737757788255678376455042853064109518432906504582502925049699258736139659850652131877559872789952574848142037247112340515828414708746784907025325503895295807800620286097027729532316069616715492579176563874276972559434019747103016386661952059632917388186228284302040696918384671653159676205480129264067660587919385962052023829780155193324626495673597762390141143363448102260983151038126776505291368376041472

private def vFast (c9 : ℕ) : ℕ :=
  let bIdx := (hiToBucket / (2 ^ (8 * (c9 / 64)))) % 256
  let slot := bIdx * 64 + (c9 % 64)
  (vTable / (2 ^ (13 * slot))) % 8192

private def ewK_2 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 1024) 778 && !(Nat.beq ((c / 256) % 4096) 3850) && !(Nat.beq ((c / 1) % 262144) 199209) && !(Nat.beq ((c / 1) % 262144) 199333) && !(Nat.beq ((c / 16) % 16384) 12457) && !(Nat.beq ((c / 4) % 65536) 49829) && !(Nat.beq ((c / 64) % 4096) 3113) && !(Nat.beq ((c / 1) % 262144) 199273) && !(Nat.beq ((c / 4) % 65536) 49817)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 16) % 4096) 165) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 256) % 4096) 3850 && !(Nat.beq ((c / 1) % 1048576) 985641) && !(Nat.beq ((c / 1) % 1048576) 985765) && !(Nat.beq ((c / 16) % 65536) 61609)) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 4) % 65536) 661) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_3 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 1024) 527 && !(Nat.beq ((c / 256) % 4096) 2575) && !(Nat.beq ((c / 1) % 262144) 134973) && !(Nat.beq ((c / 1) % 262144) 135157) && !(Nat.beq ((c / 16) % 16384) 8445) && !(Nat.beq ((c / 4) % 65536) 33781) && !(Nat.beq ((c / 64) % 4096) 2109) && !(Nat.beq ((c / 1) % 262144) 135037) && !(Nat.beq ((c / 4) % 65536) 33757)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 16) % 4096) 245) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 256) % 4096) 2575 && !(Nat.beq ((c / 1) % 1048576) 659261) && !(Nat.beq ((c / 1) % 1048576) 659445) && !(Nat.beq ((c / 16) % 65536) 41213)) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 4) % 65536) 981) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_6 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 16) % 4096) 1440 && !(Nat.beq ((c / 16) % 65536) 54688) && !(Nat.beq ((c / 1) % 65536) 23040) && !(Nat.beq ((c / 1) % 65536) 23043) && !(Nat.beq ((c / 1) % 65536) 23048)) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_7 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 16) % 4096) 1520 && !(Nat.beq ((c / 16) % 65536) 38384) && !(Nat.beq ((c / 1) % 65536) 24320) && !(Nat.beq ((c / 1) % 65536) 24322) && !(Nat.beq ((c / 1) % 65536) 24332)) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_9 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 256) 165 && !(Nat.beq ((c / 256) % 4096) 165) && !(Nat.beq ((c / 256) % 4096) 677) && !(Nat.beq ((c / 256) % 4096) 2213) && !(Nat.beq ((c / 256) % 1024) 165) && !(Nat.beq ((c / 16) % 4096) 2655) && !(Nat.beq ((c / 1) % 65536) 42492) && !(Nat.beq ((c / 1) % 65536) 42463) && !(Nat.beq ((c / 1) % 65536) 42455) && !(Nat.beq ((c / 1) % 65536) 42364) && !(Nat.beq ((c / 1) % 65536) 42367) && !(Nat.beq ((c / 1) % 65536) 42335)) (acc.1 * 7, acc.2 * 8) acc
  let acc := cond (Nat.beq ((c / 1024) % 1024) 41 && !(Nat.beq ((c / 4) % 262144) 10661) && !(Nat.beq ((c / 1) % 1048576) 42647) && !(Nat.beq ((c / 64) % 16384) 665) && !(Nat.beq ((c / 256) % 4096) 165)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 16) % 4096) 2655 && !(Nat.beq ((c / 16) % 65536) 10847) && !(Nat.beq ((c / 1) % 65536) 42492)) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_10 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 256) 104 && !(Nat.beq ((c / 256) % 4096) 3432) && !(Nat.beq ((c / 1) % 65536) 26639) && !(Nat.beq ((c / 16) % 4096) 1667) && !(Nat.beq ((c / 1) % 65536) 26755)) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 1024) % 256) 10 && !(Nat.beq ((c / 1024) % 1024) 778) && !(Nat.beq ((c / 1) % 262144) 10405) && !(Nat.beq ((c / 4) % 65536) 2725) && !(Nat.beq ((c / 1) % 262144) 10903) && !(Nat.beq ((c / 64) % 4096) 169) && !(Nat.beq ((c / 16) % 16384) 677) && !(Nat.beq ((c / 256) % 1024) 41) && !(Nat.beq ((c / 1) % 262144) 10661) && !(Nat.beq ((c / 16) % 16384) 665) && !(Nat.beq ((c / 64) % 4096) 165)) (acc.1 * 7, acc.2 * 8) acc
  let acc := cond (Nat.beq ((c / 64) % 1024) 165 && !(Nat.beq ((c / 64) % 16384) 2213) && !(Nat.beq ((c / 64) % 4096) 165) && !(Nat.beq ((c / 1) % 65536) 10615) && !(Nat.beq ((c / 1) % 65536) 10613) && !(Nat.beq ((c / 1) % 65536) 10591)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 64) % 1024) 424 && !(Nat.beq ((c / 64) % 16384) 13736) && !(Nat.beq ((c / 1) % 65536) 27139) && !(Nat.beq ((c / 4) % 16384) 6787) && !(Nat.beq ((c / 1) % 65536) 27151) && !(Nat.beq ((c / 1) % 65536) 27168)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 64) % 16384) 677) (acc.1 * 3, acc.2 * 4) acc
  acc
private def ewK_13 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 256) 245 && !(Nat.beq ((c / 256) % 4096) 245) && !(Nat.beq ((c / 256) % 4096) 1013) && !(Nat.beq ((c / 256) % 4096) 3317) && !(Nat.beq ((c / 256) % 1024) 245) && !(Nat.beq ((c / 16) % 4096) 3930) && !(Nat.beq ((c / 1) % 65536) 62888) && !(Nat.beq ((c / 1) % 65536) 62874) && !(Nat.beq ((c / 1) % 65536) 62870) && !(Nat.beq ((c / 1) % 65536) 62824) && !(Nat.beq ((c / 1) % 65536) 62826) && !(Nat.beq ((c / 1) % 65536) 62810)) (acc.1 * 7, acc.2 * 8) acc
  let acc := cond (Nat.beq ((c / 1024) % 1024) 61 && !(Nat.beq ((c / 4) % 262144) 15861) && !(Nat.beq ((c / 1) % 1048576) 63446) && !(Nat.beq ((c / 64) % 16384) 989) && !(Nat.beq ((c / 256) % 4096) 245)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 16) % 4096) 3930 && !(Nat.beq ((c / 16) % 65536) 16218) && !(Nat.beq ((c / 1) % 65536) 62888)) (acc.1 * 1, acc.2 * 2) acc
  acc
private def ewK_15 (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let acc := cond (Nat.beq ((c / 256) % 256) 124 && !(Nat.beq ((c / 256) % 4096) 2428) && !(Nat.beq ((c / 1) % 65536) 31754) && !(Nat.beq ((c / 16) % 4096) 1986) && !(Nat.beq ((c / 1) % 65536) 31938)) (acc.1 * 1, acc.2 * 2) acc
  let acc := cond (Nat.beq ((c / 1024) % 256) 15 && !(Nat.beq ((c / 1024) % 1024) 527) && !(Nat.beq ((c / 1) % 262144) 15605) && !(Nat.beq ((c / 4) % 65536) 4085) && !(Nat.beq ((c / 1) % 262144) 16342) && !(Nat.beq ((c / 64) % 4096) 253) && !(Nat.beq ((c / 16) % 16384) 1013) && !(Nat.beq ((c / 256) % 1024) 61) && !(Nat.beq ((c / 1) % 262144) 15861) && !(Nat.beq ((c / 16) % 16384) 989) && !(Nat.beq ((c / 64) % 4096) 245)) (acc.1 * 7, acc.2 * 8) acc
  let acc := cond (Nat.beq ((c / 64) % 1024) 245 && !(Nat.beq ((c / 64) % 16384) 3317) && !(Nat.beq ((c / 64) % 4096) 245) && !(Nat.beq ((c / 1) % 65536) 15718) && !(Nat.beq ((c / 1) % 65536) 15717) && !(Nat.beq ((c / 1) % 65536) 15706)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 64) % 1024) 508 && !(Nat.beq ((c / 64) % 16384) 9724) && !(Nat.beq ((c / 1) % 65536) 32514) && !(Nat.beq ((c / 4) % 16384) 8130) && !(Nat.beq ((c / 1) % 65536) 32522) && !(Nat.beq ((c / 1) % 65536) 32560)) (acc.1 * 3, acc.2 * 4) acc
  let acc := cond (Nat.beq ((c / 64) % 16384) 1013) (acc.1 * 3, acc.2 * 4) acc
  acc

private def ewNonW (c : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  match (c / 1024) % 16 with
  | 2 => ewK_2 c acc
  | 3 => ewK_3 c acc
  | 6 => ewK_6 c acc
  | 7 => ewK_7 c acc
  | 9 => ewK_9 c acc
  | 10 => ewK_10 c acc
  | 13 => ewK_13 c acc
  | 15 => ewK_15 c acc
  | _ => acc

private def ewW_2 (c : ℕ) : ℕ × ℕ := cond (Nat.beq ((c / 1) % 16) 2) ((1, 2).1 * 1, (1, 2).2 * 2) (1, 2)
private def ewW_3 (c : ℕ) : ℕ × ℕ := cond (Nat.beq ((c / 1) % 16) 3) ((1, 2).1 * 1, (1, 2).2 * 2) (1, 2)
private def ewW_9 (c : ℕ) : ℕ × ℕ := cond (Nat.beq ((c / 1) % 16) 9 && !(Nat.beq ((c / 1) % 256) 41)) ((1, 2).1 * 1, (1, 2).2 * 2) (1, 2)
private def ewW_13 (c : ℕ) : ℕ × ℕ := cond (Nat.beq ((c / 1) % 16) 13 && !(Nat.beq ((c / 1) % 256) 61)) ((1, 2).1 * 1, (1, 2).2 * 2) (1, 2)

private def ewW (c : ℕ) : ℕ × ℕ :=
  match c % 16 with
  | 2 => ewW_2 c
  | 3 => ewW_3 c
  | 9 => ewW_9 c
  | 13 => ewW_13 c
  | _ => (1, 2)

private def ewFastPair (c : ℕ) : ℕ × ℕ := ewNonW c (ewW c)

-- 15 canonical chordless 3-step prefixes for sequential perron_all check:
-- p3[0] EEE: seen=false code=0 cur=(13,10) rev=[(13, 10), (12, 10), (11, 10), (10, 10)]
-- p3[1] EEN: seen=true code=2 cur=(12,11) rev=[(12, 11), (12, 10), (11, 10), (10, 10)]
-- p3[2] ENE: seen=true code=8 cur=(12,11) rev=[(12, 11), (11, 11), (11, 10), (10, 10)]
-- p3[3] ENN: seen=true code=10 cur=(11,12) rev=[(11, 12), (11, 11), (11, 10), (10, 10)]
-- p3[4] WWW: seen=false code=21 cur=(7,10) rev=[(7, 10), (8, 10), (9, 10), (10, 10)]
-- p3[5] WWN: seen=true code=22 cur=(8,11) rev=[(8, 11), (8, 10), (9, 10), (10, 10)]
-- p3[6] WNW: seen=true code=25 cur=(8,11) rev=[(8, 11), (9, 11), (9, 10), (10, 10)]
-- p3[7] WNN: seen=true code=26 cur=(9,12) rev=[(9, 12), (9, 11), (9, 10), (10, 10)]
-- p3[8] NEE: seen=true code=32 cur=(12,11) rev=[(12, 11), (11, 11), (10, 11), (10, 10)]
-- p3[9] NEN: seen=true code=34 cur=(11,12) rev=[(11, 12), (11, 11), (10, 11), (10, 10)]
-- p3[10] NWW: seen=true code=37 cur=(8,11) rev=[(8, 11), (9, 11), (10, 11), (10, 10)]
-- p3[11] NWN: seen=true code=38 cur=(9,12) rev=[(9, 12), (9, 11), (10, 11), (10, 10)]
-- p3[12] NNE: seen=true code=40 cur=(11,12) rev=[(11, 12), (10, 12), (10, 11), (10, 10)]
-- p3[13] NNW: seen=true code=41 cur=(9,12) rev=[(9, 12), (10, 12), (10, 11), (10, 10)]
-- p3[14] NNN: seen=true code=42 cur=(10,13) rev=[(10, 13), (10, 12), (10, 11), (10, 10)]

private def patArr (p : Fin 30) : Pat :=
  patList.get ⟨p.1, Nat.lt_of_lt_of_eq p.2 (by decide)⟩

private def checkPatValid (pat : Pat) : Bool :=
  let pts := walkZ (0, 0) pat.steps
  let det := pat.detour
  decide (pat.steps.length ≥ 2) &&
  decide (pat.steps.length ≤ pat.ep) &&
  decide (pat.ep ≤ 10) &&
  isChordless pat.steps &&
  decide pat.blk.Nodup &&
  decide (1 ≤ pat.blk.length) &&
  decide (pat.blk.length ≤ 3) &&
  pat.blk.all (inBBox pts) &&
  decide (det.length ≥ 2) &&
  decide (det.head? = some (0, 0)) &&
  decide (det.getLast? = pts.getLast?) &&
  chainAdjZ det &&
  det.all (inBBox pts) &&
  det.tail.dropLast.all (fun u => pat.blk.contains u) &&
  (decide (det.length < pts.length) || (decide (det.length = pts.length) && lexLtZ det pts)) &&
  pat.forbids.all (fun fb => decide (fb.1 + fb.2.length ≤ 10)) &&
  decide (pat.pc = {
    shift := 4 ^ (10 - pat.ep),
    modMask := 4 ^ pat.steps.length,
    patCode := dirCode pat.steps,
    blkLen := pat.blk.length,
    forbids := pat.forbids.map (fun fb => (4 ^ (10 - (fb.1 + fb.2.length)), 4 ^ fb.2.length, dirCode fb.2))
  })

private def shiftPts (dxdy : ℤ × ℤ) (pts : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  pts.map (fun p => (p.1 + dxdy.1, p.2 + dxdy.2))

private def checkNoDistant (p1 p2 : Pat) : Bool :=
  let pts1 := walkZ (0, 0) p1.steps
  let pts2 := walkZ (0, 0) p2.steps
  p1.blk.all fun b1 =>
    p2.blk.all fun b2 =>
      let dx := b1.1 - b2.1
      let dy := b1.2 - b2.2
      pts1.any fun u1 =>
        pts2.any fun u2 =>
          decide (l1DistZ u1 (u2.1 + dx, u2.2 + dy) ≤ 1)

private def matchesForbid (pat : Pat) (a_p : ℕ) (comb : List Dir) : Bool :=
  let L := pat.steps.length
  let ep := pat.ep
  pat.forbids.any fun (e_lo, sub) =>
    decide (e_lo + L + a_p ≥ ep) &&
    let c_lo := e_lo + L + a_p - ep
    decide (c_lo + sub.length ≤ comb.length) &&
    decide ((comb.drop c_lo).take sub.length = sub)

private def checkTouchingPair (p1 p2 : Fin 30) : Bool :=
  let pat1 := patArr p1
  let pat2 := patArr p2
  let s1 := pat1.steps
  let s2 := pat2.steps
  let L1 := s1.length
  let L2 := s2.length
  let okOverlap := (List.range (L1 + 1)).all fun off =>
    if off = 0 ∧ p2.1 ≤ p1.1 then true
    else
      let ov := min L1 (off + L2) - off
      if (s1.drop off).take ov ≠ s2.take ov then true
      else
        let comb := if off + L2 > L1 then s1 ++ s2.drop ov else s1
        let cpts := walkZ (0, 0) comb
        if !isChordlessPts cpts then true
        else
          let x0 := cpts.headD (0, 0)
          let xoff := cpts.getD off (0, 0)
          let bx1 := shiftPts x0 pat1.blk
          let bx2 := shiftPts xoff pat2.blk
          if !(bx1.any fun u => bx2.contains u) then true
          else matchesForbid pat1 0 comb || matchesForbid pat2 off comb
  let okGap := Dir.all.all fun d =>
    let comb := s1 ++ d :: s2
    let cpts := walkZ (0, 0) comb
    if !isChordlessPts cpts then true
    else
      let x0 := cpts.headD (0, 0)
      let xoff := cpts.getD (L1 + 1) (0, 0)
      let bx1 := shiftPts x0 pat1.blk
      let bx2 := shiftPts xoff pat2.blk
      if !(bx1.any fun u => bx2.contains u) then true
      else matchesForbid pat1 0 comb || matchesForbid pat2 (L1 + 1) comb
  okOverlap && okGap


private def stepN (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (p.1 + 1, p.2)
  | 1 => (p.1 - 1, p.2)
  | 2 => (p.1, p.2 + 1)
  | _ => (p.1, p.2 - 1)

private def absDiff (a b : ℕ) : ℕ := (a - b) + (b - a)

private def noChordN (p : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | q :: rest => Nat.ble 2 (absDiff p.1 q.1 + absDiff p.2 q.2) && noChordN p rest

private def hasSFirst9 (c : ℕ) : Bool :=
  go c 9
where
  go (c : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    let d := (c / (4 ^ k)) % 4
    cond (Nat.beq d 2) false (cond (Nat.beq d 3) true (go c k))

private def flipCode9 (c : ℕ) : ℕ :=
  go 9 c
where
  go : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, c =>
    let d := c % 4
    let fd := cond (Nat.beq d 2) 3 (cond (Nat.beq d 3) 2 d)
    go k (c / 4) * 4 + fd

private def canonCode9 (c : ℕ) : ℕ :=
  cond (hasSFirst9 c) (flipCode9 c) c

private def checkLeaf (code9 : ℕ) (cur : ℕ × ℕ) (tailPts : List (ℕ × ℕ)) : Bool :=
  let vs := vFast code9
  Nat.ble 500 vs && Nat.ble vs 7000 &&
  let stepD := fun (d : ℕ) (st : Bool × ℕ) =>
    let nxt := stepN cur d
    cond (noChordN nxt tailPts)
      (let extCode := code9 * 4 + d
       let p := ewFastPair extCode
       let w32 := (32 / p.2) * p.1
       let vn := vFast (canonCode9 (extCode % 262144))
       (st.1 && Nat.beq (32 % p.2) 0, st.2 + w32 * vn))
      st
  let res := stepD 3 (stepD 2 (stepD 1 (stepD 0 (true, 0))))
  res.1 && Nat.ble (1000 * res.2) (999 * 32 * vs)

private def checkStep (nextCheck : Bool → ℕ → ℕ × ℕ → List (ℕ × ℕ) → Bool)
    (seenNS : Bool) (code : ℕ) (cur : ℕ × ℕ) (revPts : List (ℕ × ℕ)) : Bool :=
  let tl := revPts.tail
  let goD := fun (d : ℕ) =>
    let nxt := stepN cur d
    cond (noChordN nxt tl)
      (nextCheck (seenNS || Nat.beq d 2) (code * 4 + d) nxt (nxt :: revPts))
      true
  goD 0 && goD 1 && goD 2 && cond seenNS (goD 3) true

private def checkCanon : ℕ → Bool → ℕ → ℕ × ℕ → List (ℕ × ℕ) → Bool
  | 0, _, code, cur, revPts => checkLeaf code cur revPts.tail
  | k + 1, seenNS, code, cur, revPts => checkStep (checkCanon k) seenNS code cur revPts


private def p3List : List (Bool × ℕ × (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (false, 0, (13, 10), [(13, 10), (12, 10), (11, 10), (10, 10)]),
  (true, 2, (12, 11), [(12, 11), (12, 10), (11, 10), (10, 10)]),
  (true, 8, (12, 11), [(12, 11), (11, 11), (11, 10), (10, 10)]),
  (true, 10, (11, 12), [(11, 12), (11, 11), (11, 10), (10, 10)]),
  (false, 21, (7, 10), [(7, 10), (8, 10), (9, 10), (10, 10)]),
  (true, 22, (8, 11), [(8, 11), (8, 10), (9, 10), (10, 10)]),
  (true, 25, (8, 11), [(8, 11), (9, 11), (9, 10), (10, 10)]),
  (true, 26, (9, 12), [(9, 12), (9, 11), (9, 10), (10, 10)]),
  (true, 32, (12, 11), [(12, 11), (11, 11), (10, 11), (10, 10)]),
  (true, 34, (11, 12), [(11, 12), (11, 11), (10, 11), (10, 10)]),
  (true, 37, (8, 11), [(8, 11), (9, 11), (10, 11), (10, 10)]),
  (true, 38, (9, 12), [(9, 12), (9, 11), (10, 11), (10, 10)]),
  (true, 40, (11, 12), [(11, 12), (10, 12), (10, 11), (10, 10)]),
  (true, 41, (9, 12), [(9, 12), (10, 12), (10, 11), (10, 10)]),
  (true, 42, (10, 13), [(10, 13), (10, 12), (10, 11), (10, 10)])
]


private def hasSFirstList : List Dir → Bool
  | [] => false
  | .N :: _ => false
  | .S :: _ => true
  | _ :: ds => hasSFirstList ds

private def stepNP (p : ℕ × ℕ) : Dir → ℕ × ℕ
  | .E => (p.1 + 1, p.2)
  | .W => (p.1 - 1, p.2)
  | .N => (p.1, p.2 + 1)
  | .S => (p.1, p.2 - 1)

private def revWalkN (cur : ℕ × ℕ) (revAcc : List (ℕ × ℕ)) : List Dir → ℕ × ℕ × List (ℕ × ℕ)
  | [] => (cur.1, cur.2, revAcc)
  | d :: ds =>
    let nxt := stepNP cur d
    revWalkN nxt (nxt :: revAcc) ds


private def patCodeList : List PatCode := patList.map Pat.pc

-- 1. dirCode lemmas
private lemma dirCode_cons_fold (acc : ℕ) (ds : List Dir) :
    ds.foldl (fun a d => a * 4 + d.toNat) acc = acc * 4 ^ ds.length + dirCode ds := by
  induction ds generalizing acc with
  | nil => simp [dirCode]
  | cons d ds ih =>
    simp only [dirCode, List.foldl_cons, List.length_cons]
    rw [ih (acc * 4 + d.toNat), ih (0 * 4 + d.toNat)]
    simp [pow_succ]
    ring

private lemma dirCode_append (l1 l2 : List Dir) :
    dirCode (l1 ++ l2) = dirCode l1 * 4 ^ l2.length + dirCode l2 := by
  simp only [dirCode, List.foldl_append]
  exact dirCode_cons_fold _ l2

private lemma dirCode_cons (d : Dir) (ds : List Dir) :
    dirCode (d :: ds) = d.toNat * 4 ^ ds.length + dirCode ds := by
  rw [show d :: ds = [d] ++ ds by rfl, dirCode_append]
  have h1 : dirCode [d] = d.toNat := by cases d <;> rfl
  rw [h1]

private lemma dirCode_lt (ds : List Dir) : dirCode ds < 4 ^ ds.length := by
  induction ds with
  | nil => simp [dirCode]
  | cons d ds ih =>
    rw [dirCode_cons, List.length_cons, pow_succ']
    have hd : d.toNat < 4 := by cases d <;> decide
    nlinarith

private lemma dirCode_slice (l : List Dir) (a len : ℕ) (h : a + len ≤ l.length) :
    (dirCode l / 4 ^ (l.length - (a + len))) % 4 ^ len = dirCode ((l.drop a).take len) := by
  have hsplit : l = l.take a ++ (l.drop a).take len ++ l.drop (a + len) := by
    have h1 : l.take a ++ l.drop a = l := List.take_append_drop a l
    have h2 : (l.drop a).take len ++ (l.drop a).drop len = l.drop a := List.take_append_drop len (l.drop a)
    rw [List.drop_drop] at h2
    rw [List.append_assoc, h2, h1]
  have hlen_mid : ((l.drop a).take len).length = len := by simp; omega
  have hlen_suf : (l.drop (a + len)).length = l.length - (a + len) := by simp
  conv_lhs => rw [hsplit, dirCode_append, dirCode_append, hlen_suf, hlen_mid]
  set p := dirCode (l.take a)
  set m := dirCode ((l.drop a).take len)
  set q := dirCode (l.drop (a + len))
  have hB : 0 < 4 ^ (l.length - (a + len)) := by positivity
  have hq : q < 4 ^ (l.length - (a + len)) := by rw [← hlen_suf]; exact dirCode_lt _
  have hm : m < 4 ^ len := by rw [← hlen_mid]; exact dirCode_lt _
  have hdiv : ((p * 4 ^ len + m) * 4 ^ (l.length - (a + len)) + q) / 4 ^ (l.length - (a + len)) = p * 4 ^ len + m := by
    rw [mul_comm (p * 4 ^ len + m) _, Nat.mul_add_div hB, Nat.div_eq_of_lt hq, add_zero]
  have hlen_sum : (l.take a ++ (l.drop a).take len ++ l.drop (a + len)).length = l.length := by rw [← hsplit]
  rw [hlen_sum, hdiv, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

private lemma dirCode_inj : ∀ {l1 l2 : List Dir},
    l1.length = l2.length → dirCode l1 = dirCode l2 → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hl _
    cases l2 <;> simp_all
  | cons d1 ds1 ih =>
    intro l2 hl hc
    cases l2 with
    | nil => simp at hl
    | cons d2 ds2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [dirCode_cons, dirCode_cons, hl] at hc
      have hlt1 := dirCode_lt ds1
      have hlt2 := dirCode_lt ds2
      rw [hl] at hlt1
      have hd1 : d1.toNat = d2.toNat := by
        have hq1 : (d1.toNat * 4 ^ ds2.length + dirCode ds1) / 4 ^ ds2.length = d1.toNat := by
          rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt1, zero_add]
        have hq2 : (d2.toNat * 4 ^ ds2.length + dirCode ds2) / 4 ^ ds2.length = d2.toNat := by
          rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt2, zero_add]
        rw [← hq1, ← hq2, hc]
      have hd : d1 = d2 := by cases d1 <;> cases d2 <;> simp_all [Dir.toNat]
      subst hd
      have hds : dirCode ds1 = dirCode ds2 := Nat.add_left_cancel hc
      rw [ih hl hds]

-- 2. Bridge ewFastPair = ewSlow
private def firesCode (pc : PatCode) (c10 : ℕ) : Bool :=
  Nat.beq ((c10 / pc.shift) % pc.modMask) pc.patCode &&
  !(pc.forbids.any fun fb => Nat.beq ((c10 / fb.1) % fb.2.1) fb.2.2)

private def stepPatCode (c : ℕ) (acc : ℕ × ℕ) (pc : PatCode) : ℕ × ℕ :=
  if firesCode pc c then (acc.1 * (2 ^ pc.blkLen - 1), acc.2 * 2 ^ pc.blkLen) else acc

private def ewSlow (c : ℕ) : ℕ × ℕ :=
  patCodeList.foldl (stepPatCode c) (1, 2)

private lemma nat_div_mod_slice (c s t m r : ℕ) (ht : 0 < t) (hm : 0 < m) (hr : 0 < r) :
    ((c / s) % (t * m * r)) / t % m = (c / (s * t)) % m := by
  have ht0 : 0 < t * (m * r) := Nat.mul_pos ht (Nat.mul_pos hm hr)
  have h1 : (c / s) % (t * (m * r)) / t = ((c / s) / t) % (m * r) := by
    set x := c / s
    have hx : x = x % (t * (m * r)) + t * (m * r) * (x / (t * (m * r))) :=
      (Nat.mod_add_div x (t * (m * r))).symm
    have hdiv : x / t = (x % (t * (m * r))) / t + (m * r) * (x / (t * (m * r))) := by
      conv_lhs => rw [hx, mul_assoc, Nat.add_mul_div_left _ _ ht]
    have hmodlt : (x % (t * (m * r))) / t < m * r :=
      (Nat.div_lt_iff_lt_mul ht).mpr (by rw [mul_comm (m * r) t]; exact Nat.mod_lt x ht0)
    rw [hdiv, mul_comm (m * r) _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmodlt]
  rw [show t * m * r = t * (m * r) by ring, h1, Nat.div_div_eq_div_mul]
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right m r)

private def k34Of (pc : PatCode) : ℕ :=
  let t := 1024 / pc.shift
  (pc.patCode / t) % 16

private def nonWMetaOk (pc : PatCode) : Bool :=
  let t := 1024 / pc.shift
  let r := pc.modMask / (t * 16)
  decide (0 < pc.shift) && decide (0 < t) && decide (0 < r) &&
  decide (pc.shift * t = 1024) && decide (pc.modMask = t * 16 * r)

private theorem nonW_all_metaOk : (patCodeList.drop 4).all nonWMetaOk = true := by
  decide

private lemma firesCode_false_of_k34 {c : ℕ} {pc : PatCode} (hmeta : nonWMetaOk pc = true)
    (hne : k34Of pc ≠ (c / 1024) % 16) : firesCode pc c = false := by
  simp only [nonWMetaOk, Bool.and_eq_true, decide_eq_true_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨_, ht⟩, hr⟩, hmul⟩, hmask⟩
  rw [firesCode]
  suffices h : Nat.beq ((c / pc.shift) % pc.modMask) pc.patCode = false by simp [h]
  apply Bool.eq_false_iff.mpr
  intro hbeq
  rw [Nat.beq_eq] at hbeq
  apply hne
  rw [k34Of]
  have hslice := nat_div_mod_slice c pc.shift (1024 / pc.shift) 16 (pc.modMask / (1024 / pc.shift * 16)) ht (by decide) hr
  rw [hmul, ← hmask, hbeq] at hslice
  exact hslice

private lemma foldl_stepPatCode_filter (c k : ℕ) (hk : (c / 1024) % 16 = k)
    (l : List PatCode) (hl : l.all nonWMetaOk = true) (acc : ℕ × ℕ) :
    l.foldl (stepPatCode c) acc = (l.filter (fun pc => Nat.beq (k34Of pc) k)).foldl (stepPatCode c) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons pc rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hkpc : Nat.beq (k34Of pc) k = true
    · simp only [hkpc, ↓reduceIte, List.foldl_cons]
      exact ih hl.2 _
    · have hne : k34Of pc ≠ (c / 1024) % 16 := by
        rw [hk]
        intro heq
        apply hkpc
        simp [heq]
      have hff := firesCode_false_of_k34 hl.1 hne
      have hstep : stepPatCode c acc pc = acc := by simp [stepPatCode, hff]
      simp only [hkpc, Bool.false_eq_true, ↓reduceIte, hstep]
      exact ih hl.2 acc

private lemma ewW_eq (c : ℕ) : ewW c = (patCodeList.take 4).foldl (stepPatCode c) (1, 2) := by
  by_cases h2 : c % 16 = 2
  · simp [ewW, h2, ewW_2, patCodeList, patList, stepPatCode, firesCode, Bool.cond_eq_ite]
  by_cases h3 : c % 16 = 3
  · simp [ewW, h3, ewW_3, patCodeList, patList, stepPatCode, firesCode, Bool.cond_eq_ite]
  by_cases h9 : c % 16 = 9
  · simp [ewW, h9, ewW_9, patCodeList, patList, stepPatCode, firesCode, Bool.cond_eq_ite]
  by_cases h13 : c % 16 = 13
  · simp [ewW, h13, ewW_13, patCodeList, patList, stepPatCode, firesCode, Bool.cond_eq_ite]
  have hlt : c % 16 < 16 := Nat.mod_lt c (by decide)
  interval_cases h : c % 16
  all_goals first
    | contradiction
    | simp [ewW, h, patCodeList, patList, stepPatCode, firesCode]

private lemma ewNonW_eq (c : ℕ) (acc : ℕ × ℕ) :
    ewNonW c acc = (patCodeList.drop 4).foldl (stepPatCode c) acc := by
  rw [foldl_stepPatCode_filter c ((c / 1024) % 16) rfl (patCodeList.drop 4) nonW_all_metaOk acc]
  have hlt : (c / 1024) % 16 < 16 := Nat.mod_lt _ (by decide)
  interval_cases h : (c / 1024) % 16
  all_goals
    first
    | (simp [ewNonW, h, patCodeList, patList, k34Of]; done)
    | simp [ewNonW, h, ewK_2, ewK_3, ewK_6, ewK_7, ewK_9, ewK_10, ewK_13, ewK_15,
        patCodeList, patList, k34Of, stepPatCode, firesCode, Bool.cond_eq_ite,
        Bool.not_or, Bool.and_assoc]

theorem ewFastPair_eq_ewSlow (c : ℕ) : ewFastPair c = ewSlow c := by
  rw [ewFastPair, ewW_eq, ewNonW_eq, ewSlow]
  have hp : patCodeList = patCodeList.take 4 ++ patCodeList.drop 4 := (List.take_append_drop 4 patCodeList).symm
  conv_rhs => rw [hp, List.foldl_append]

private def checkPairsFlip : List Pat → Bool
  | [] => true
  | [_] => false
  | p1 :: p2 :: rest =>
    decide (p2.steps = p1.steps.map Dir.flip) &&
    decide (p2.ep = p1.ep) &&
    decide (p2.blk.length = p1.blk.length) &&
    decide (p2.forbids = p1.forbids.map (fun fb => (fb.1, fb.2.map Dir.flip))) &&
    checkPairsFlip rest

theorem t_pairs_flip : checkPairsFlip patList = true := by
  decide



-- ============================================================
-- Checks Bundle (passed in test; proved by decide +kernel in final)
-- ============================================================

private structure PerronChecks : Prop where
  pats_valid : ∀ p : Fin 30, checkPatValid (patArr p) = true
  no_distant : ∀ p1 p2 : Fin 30, checkNoDistant (patArr p1) (patArr p2) = true
  touching : ∀ p1 p2 : Fin 30, checkTouchingPair p1 p2 = true
  perron_p3List : p3List.all (fun t => checkCanon 6 t.1 t.2.1 t.2.2.1 t.2.2.2) = true

-- ============================================================
-- Section B2: Path <-> Directions & Chordless Subsegments
-- ============================================================

private lemma Dir.mem_all (d : Dir) : d ∈ Dir.all := by
  cases d <;> simp [Dir.all]

private lemma Dir.flip_flip (d : Dir) : d.flip.flip = d := by
  cases d <;> rfl

private lemma Dir.all_nodup : Dir.all.Nodup := by
  decide

private def vToZ (u : Vertex) : ℤ × ℤ :=
  ((u.1 : ℤ), (u.2 : ℤ))

private lemma vToZ_inj : Function.Injective vToZ := by
  intro u v h
  simp only [vToZ, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

private lemma int_natAbs_sub (a b : ℕ) :
    ((a : ℤ) - (b : ℤ)).natAbs = if a ≥ b then a - b else b - a := by
  by_cases h : a ≥ b
  · simp only [h, ↓reduceIte]
    rw [← Nat.cast_sub h]
    simp
  · have hlt : a ≤ b := by omega
    simp only [h, ↓reduceIte]
    rw [show (a : ℤ) - (b : ℤ) = -((b : ℤ) - (a : ℤ)) by ring, Int.natAbs_neg, ← Nat.cast_sub hlt]
    simp

private lemma l1DistZ_vToZ (u v : Vertex) : l1DistZ (vToZ u) (vToZ v) = l1DistN u v := by
  simp only [l1DistZ, l1DistN, vToZ, int_natAbs_sub]

private lemma l1DistZ_comm (u v : ℤ × ℤ) : l1DistZ u v = l1DistZ v u := by
  simp only [l1DistZ]
  rw [show u.1 - v.1 = -(v.1 - u.1) by ring, show u.2 - v.2 = -(v.2 - u.2) by ring,
    Int.natAbs_neg, Int.natAbs_neg]

private lemma zLt_vToZ (u v : Vertex) : zLt (vToZ u) (vToZ v) = true ↔ vLtN u v := by
  simp [zLt, vLtN, vToZ]

private lemma lexLtZ_vToZ : ∀ (u v : List Vertex),
    lexLtZ (u.map vToZ) (v.map vToZ) = true ↔ listLtN u v
  | [], _ => by simp [lexLtZ, listLtN]
  | _ :: _, [] => by simp [lexLtZ, listLtN]
  | a :: as, b :: bs => by
    simp only [List.map_cons, lexLtZ, listLtN]
    by_cases heq : a = b
    · subst heq
      have hna : ¬ vLtN a a := by simp [vLtN]
      simp [lexLtZ_vToZ as bs, hna]
    · have hne : (vToZ a == vToZ b) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        exact heq (vToZ_inj h)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, zLt_vToZ]
      constructor
      · intro h; right; exact h
      · intro h
        rcases h with ⟨h1, _⟩ | h2
        · exact absurd h1 heq
        · exact h2

private def dirOfStep (u v : Vertex) : Dir :=
  if v = (u.1 + 1, u.2) then .E
  else if v = (u.1, u.2 + 1) then .N
  else if u = (v.1 + 1, v.2) then .W
  else .S

private def stepsOf : List Vertex → List Dir
  | [] => []
  | [_] => []
  | u :: v :: rest => dirOfStep u v :: stepsOf (v :: rest)

private lemma stepsOf_length (γ : List Vertex) (hne : γ ≠ []) :
    (stepsOf γ).length + 1 = γ.length := by
  induction γ with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [stepsOf]
    | cons b bs =>
      simp only [stepsOf, List.length_cons]
      have h := ih (List.cons_ne_nil b bs)
      simp only [List.length_cons] at h
      omega

private lemma adjacent_stepZ {u v : Vertex} (h : adjacent u v) :
    vToZ v = stepZ (vToZ u) (dirOfStep u v) := by
  rw [dirOfStep]
  split_ifs with h1 h2 h3
  · rw [h1]; simp [vToZ, stepZ]
  · rw [h2]; simp [vToZ, stepZ]
  · rw [h3]; simp [vToZ, stepZ]
  · have h4 : u = (v.1, v.2 + 1) := by
      rcases h with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
      · exact h
    rw [h4]; simp [vToZ, stepZ]

private lemma walkZ_stepsOf : ∀ {γ : List Vertex} (hne : γ ≠ []) (_hadj : isAdjList γ),
    walkZ (vToZ (γ.head hne)) (stepsOf γ) = γ.map vToZ
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp [stepsOf, walkZ, vToZ]
  | u :: v :: rest, _, hadj => by
    simp only [stepsOf, List.head_cons, walkZ, List.map_cons]
    congr 1
    rw [← adjacent_stepZ hadj.1]
    exact walkZ_stepsOf (List.cons_ne_nil v rest) hadj.2

private lemma walkZ_length (p : ℤ × ℤ) (ds : List Dir) :
    (walkZ p ds).length = ds.length + 1 := by
  induction ds generalizing p with
  | nil => simp [walkZ]
  | cons d ds ih => simp [walkZ, ih]

private lemma walkZ_ne_nil (p : ℤ × ℤ) (ds : List Dir) : walkZ p ds ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, walkZ_length]
  omega

private lemma walkZ_shift (dxdy p : ℤ × ℤ) (ds : List Dir) :
    walkZ (p.1 + dxdy.1, p.2 + dxdy.2) ds = shiftPts dxdy (walkZ p ds) := by
  induction ds generalizing p with
  | nil => simp [walkZ, shiftPts]
  | cons d ds ih =>
    simp only [walkZ, shiftPts, List.map_cons]
    congr 1
    have hstep : stepZ (p.1 + dxdy.1, p.2 + dxdy.2) d =
        ((stepZ p d).1 + dxdy.1, (stepZ p d).2 + dxdy.2) := by
      cases d <;> simp [stepZ] <;> ring
    rw [hstep]
    exact ih (stepZ p d)

private lemma walkZ_take (q : ℤ × ℤ) (l : List Dir) (len : ℕ) :
    (walkZ q l).take (len + 1) = walkZ q (l.take len) := by
  induction l generalizing q len with
  | nil => simp [walkZ]
  | cons d ds ih =>
    cases len with
    | zero => simp [walkZ]
    | succ m =>
      simp only [walkZ, List.take_succ_cons]
      congr 1
      exact ih (stepZ q d) m

private lemma walkZ_drop (p : ℤ × ℤ) (ds : List Dir) (a : ℕ) (ha : a ≤ ds.length) :
    (walkZ p ds).drop a =
      walkZ ((walkZ p ds)[a]'(by rw [walkZ_length]; omega)) (ds.drop a) := by
  induction a generalizing p ds with
  | zero => cases ds <;> simp [walkZ]
  | succ k ih =>
    cases ds with
    | nil => simp at ha
    | cons d rest =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at ha
      simp only [walkZ, List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (stepZ p d) rest ha

private lemma walkZ_subseg (p : ℤ × ℤ) (ds : List Dir) (a len : ℕ) (ha : a ≤ ds.length) :
    ((walkZ p ds).drop a).take (len + 1) =
      shiftPts ((walkZ p ds)[a]'(by rw [walkZ_length]; omega)) (walkZ (0, 0) ((ds.drop a).take len)) := by
  rw [walkZ_drop p ds a ha, walkZ_take]
  have hshift := walkZ_shift ((walkZ p ds)[a]'(by rw [walkZ_length]; omega)) (0, 0) ((ds.drop a).take len)
  simp only [zero_add] at hshift
  rw [← hshift]

private lemma walkZ_subseg_vToZ {p : ℤ × ℤ} {ds : List Dir} {γ : List Vertex}
    (hw : walkZ p ds = γ.map vToZ) (hγ_len : γ.length = ds.length + 1)
    {a len : ℕ} (ha : a ≤ ds.length) :
    shiftPts (vToZ (γ[a]'(by omega))) (walkZ (0, 0) ((ds.drop a).take len)) =
      ((γ.drop a).take (len + 1)).map vToZ := by
  have hsub := walkZ_subseg p ds a len ha
  have hpt : (walkZ p ds)[a]'(by rw [walkZ_length]; omega) = vToZ (γ[a]'(by omega)) := by
    have h1 := congrArg (fun l : List (ℤ × ℤ) => l[a]?) hw
    have ha_w : a < (walkZ p ds).length := by rw [walkZ_length]; omega
    have ha_m : a < (γ.map vToZ).length := by simp [hγ_len]; omega
    rw [List.getElem?_eq_getElem ha_w, List.getElem?_eq_getElem ha_m, Option.some_inj] at h1
    simpa using h1
  rw [hpt] at hsub
  rw [← hsub, hw, ← List.map_drop, ← List.map_take]

private lemma l1DistZ_shift (dxy u v : ℤ × ℤ) :
    l1DistZ (u.1 + dxy.1, u.2 + dxy.2) (v.1 + dxy.1, v.2 + dxy.2) = l1DistZ u v := by
  simp only [l1DistZ]
  congr 2 <;> ring_nf

private lemma noChordFrom_iff (p : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    noChordFrom p l = true ↔ ∀ q ∈ l, 2 ≤ l1DistZ p q := by
  induction l with
  | nil => simp [noChordFrom]
  | cons q rest ih =>
    simp only [noChordFrom, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro ⟨hpq, hrest⟩ r (rfl | hr)
      · exact hpq
      · exact hrest r hr
    · intro h
      exact ⟨h q (Or.inl rfl), fun r hr => h r (Or.inr hr)⟩

private lemma isChordlessPts_iff : ∀ (pts : List (ℤ × ℤ)),
    isChordlessPts pts = true ↔
      ∀ (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < pts.length),
        2 ≤ l1DistZ (pts[i]'(Nat.lt_of_lt_of_le (by omega) hj)) (pts[j]'hj)
  | [] => by simp [isChordlessPts]
  | [p] => by
    simp only [isChordlessPts, List.length_singleton, true_iff]
    intro i j hij hj
    omega
  | p :: q :: rest => by
    simp only [isChordlessPts, Bool.and_eq_true, noChordFrom_iff, isChordlessPts_iff (q :: rest)]
    constructor
    · rintro ⟨hhead, htail⟩ i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j1 =>
          cases j1 with
          | zero => omega
          | succ j2 =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            apply hhead
            exact List.getElem_mem (by simp only [List.length_cons] at hj; omega)
      | succ i1 =>
        cases j with
        | zero => omega
        | succ j1 =>
          simp only [List.getElem_cons_succ]
          exact htail i1 j1 (by omega) (by simp only [List.length_cons] at hj ⊢; omega)
    · intro h
      refine ⟨?_, ?_⟩
      · intro r hr
        rcases List.mem_iff_getElem.mp hr with ⟨k, hk, rfl⟩
        have hj : k + 2 < (p :: q :: rest).length := by simp; omega
        simpa using h 0 (k + 2) (by omega) hj
      · intro i j hij hj
        have h1 := h (i + 1) (j + 1) (by omega) (by simp only [List.length_cons] at hj ⊢; omega)
        simpa only [List.getElem_cons_succ] using h1

private lemma isChordlessPts_shift (dxy : ℤ × ℤ) (pts : List (ℤ × ℤ)) :
    isChordlessPts (shiftPts dxy pts) = isChordlessPts pts := by
  apply Bool.eq_iff_iff.mpr
  rw [isChordlessPts_iff, isChordlessPts_iff]
  constructor
  · intro h i j hij hj
    have hj' : j < (shiftPts dxy pts).length := by simpa [shiftPts] using hj
    have := h i j hij hj'
    simpa [shiftPts, l1DistZ_shift] using this
  · intro h i j hij hj
    have hj' : j < pts.length := by simpa [shiftPts] using hj
    have := h i j hij hj'
    simpa [shiftPts, l1DistZ_shift] using this

private lemma isChordless_subseg_of_chordless {γ : List Vertex} (hγ_adj : isAdjList γ) (hne : γ ≠ [])
    (hchord : ∀ (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < γ.length),
      2 ≤ l1DistN (γ[i]'(Nat.lt_of_lt_of_le (by omega) hj)) (γ[j]'hj))
    (a len : ℕ) (ha : a ≤ (stepsOf γ).length) :
    isChordless (((stepsOf γ).drop a).take len) = true := by
  rw [isChordless]
  have hw := walkZ_stepsOf hne hγ_adj
  have hsteps := stepsOf_length γ hne
  have hsub := walkZ_subseg_vToZ hw (by omega) (a := a) (len := len) ha
  rw [← isChordlessPts_shift (vToZ (γ[a]'(by omega))), hsub, isChordlessPts_iff]
  intro i j hij hj
  simp only [List.length_map, List.length_take, List.length_drop] at hj
  have hga : a + j < γ.length := by omega
  have heq_i : (((γ.drop a).take (len + 1)).map vToZ)[i]'(by simp; omega) =
      vToZ (γ[a + i]'(by omega)) := by simp
  have heq_j : (((γ.drop a).take (len + 1)).map vToZ)[j]'(by simp; omega) =
      vToZ (γ[a + j]'hga) := by simp
  rw [heq_i, heq_j, l1DistZ_vToZ]
  exact hchord (a + i) (a + j) (by omega) hga

private lemma inBBox_shift (dxy : ℤ × ℤ) (pts : List (ℤ × ℤ)) (z : ℤ × ℤ) :
    inBBox (shiftPts dxy pts) (z.1 + dxy.1, z.2 + dxy.2) = inBBox pts z := by
  simp only [inBBox, shiftPts, List.any_map]
  congr 1
  · congr 1
    · congr 1
      · apply Bool.eq_iff_iff.mpr; simp [Function.comp_def]
      · apply Bool.eq_iff_iff.mpr; simp [Function.comp_def]
    · apply Bool.eq_iff_iff.mpr; simp [Function.comp_def]
  · apply Bool.eq_iff_iff.mpr; simp [Function.comp_def]

private lemma validV_of_inBBox {w r : ℕ} {pts : List (ℤ × ℤ)}
    (hpts_val : ∀ p ∈ pts, ∃ u : Vertex, validV w r u ∧ vToZ u = p)
    {z : ℤ × ℤ} (hz : inBBox pts z = true) :
    1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ) := by
  simp only [inBBox, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hz
  rcases hz with ⟨⟨⟨⟨p1, hp1, h1⟩, ⟨p2, hp2, h2⟩⟩, ⟨p3, hp3, h3⟩⟩, ⟨p4, hp4, h4⟩⟩
  rcases hpts_val p1 hp1 with ⟨u1, hu1, rfl⟩
  rcases hpts_val p2 hp2 with ⟨u2, hu2, rfl⟩
  rcases hpts_val p3 hp3 with ⟨u3, hu3, rfl⟩
  rcases hpts_val p4 hp4 with ⟨u4, hu4, rfl⟩
  simp only [vToZ] at h1 h2 h3 h4
  rcases hu1 with ⟨hu11, _, _⟩
  rcases hu2 with ⟨_, hu22, _⟩
  rcases hu3 with ⟨_, _, hu33⟩
  rcases hu4 with ⟨_, _, hu44⟩
  omega

private lemma validV_toNat_eq {w r : ℕ} {z : ℤ × ℤ}
    (hz : 1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ)) :
    validV w r (z.1.toNat, z.2.toNat) ∧ vToZ (z.1.toNat, z.2.toNat) = z := by
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  ext <;> simp [vToZ] <;> omega

private noncomputable def lexMinArmPath {w r : ℕ} (a : CellColouring w r) : Option (List Vertex) := by
  classical
  exact if h : armTrue a then some (Classical.choose (exists_lexMin_armPath h)) else none

private noncomputable def armPathCoords {w r : ℕ} (a : CellColouring w r) : Option (Fin w × List Dir) := by
  classical
  exact match lexMinArmPath a with
  | none => none
  | some γ =>
    if h : isArmPath a γ then
      let hne := h.1
      let u0 := γ.head hne
      let hv := (h.2.1 u0 (List.head_mem hne)).1
      some (⟨u0.1 - 1, by rcases hv with ⟨h1, h2, _⟩; omega⟩, stepsOf γ)
    else none

private lemma armPathCoords_some_of_armTrue {w r : ℕ} {a : CellColouring w r} (h : armTrue a) :
    ∃ x0 ds, armPathCoords a = some (x0, ds) := by
  let γ := Classical.choose (exists_lexMin_armPath h)
  have hlex : lexMinArmPath a = some γ := by
    simp [lexMinArmPath, h, γ]
  have hspec := Classical.choose_spec (exists_lexMin_armPath h)
  have harm : isArmPath a γ := hspec.1
  have hv := (harm.2.1 (γ.head harm.1) (List.head_mem harm.1)).1
  let x0 : Fin w := ⟨(γ.head harm.1).1 - 1, by rcases hv with ⟨h1, h2, _⟩; omega⟩
  refine ⟨x0, stepsOf γ, ?_⟩
  simp [armPathCoords, hlex, harm, x0]

private lemma armPathCoords_spec {w r : ℕ} {a : CellColouring w r} {x0 : Fin w} {ds : List Dir}
    (h : armPathCoords a = some (x0, ds)) :
    ∃ γ : List Vertex,
      isArmPath a γ ∧
      (∀ γ', isArmPath a γ' → γ.length ≤ γ'.length) ∧
      (∀ γ', isArmPath a γ' → γ'.length = γ.length → ¬ listLtN γ' γ) ∧
      γ.Nodup ∧
      stepsOf γ = ds ∧
      γ.length = ds.length + 1 ∧
      r ≤ ds.length ∧
      ds.length < w * (2 * r + 2) ∧
      walkZ ((x0.1 + 1 : ℕ), r + 1) ds = γ.map vToZ ∧
      (∀ (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < γ.length),
        2 ≤ l1DistN (γ[i]'(Nat.lt_of_lt_of_le (by omega) hj)) (γ[j]'hj)) := by
  rw [armPathCoords] at h
  by_cases ha : armTrue a
  · let γ := Classical.choose (exists_lexMin_armPath ha)
    have hlex : lexMinArmPath a = some γ := by
      simp [lexMinArmPath, ha, γ]
    rw [hlex] at h
    dsimp only at h
    have hspec := Classical.choose_spec (exists_lexMin_armPath ha)
    have harm : isArmPath a γ := hspec.1
    rw [dif_pos harm, Option.some_inj, Prod.mk.injEq] at h
    rcases h with ⟨hx0, hds⟩
    have hne := harm.1
    have hnodup := min_armPath_nodup harm hspec.2.1
    have hlen_ge := min_armPath_len_ge harm
    have hlen_le := min_armPath_len_le harm hnodup
    have hsteps_len := stepsOf_length γ hne
    have hhead_v := (harm.2.1 _ (List.head_mem hne)).1
    have hhead_y : (γ.head hne).2 = r + 1 := harm.2.2.2.1 _ (by simp [List.head?_eq_some_head hne])
    have hx0_eq : x0.1 + 1 = (γ.head hne).1 := by
      have : x0.1 = (γ.head hne).1 - 1 := congrArg Fin.val hx0 |>.symm
      rcases hhead_v with ⟨h1, _, _⟩
      omega
    have hhead_z : (((x0.1 + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ)) = vToZ (γ.head hne) := by
      simp [vToZ, hx0_eq, hhead_y]
    have hwalk : walkZ ((x0.1 + 1 : ℕ), r + 1) ds = γ.map vToZ := by
      have htmp := walkZ_stepsOf hne harm.2.2.1
      rw [← hhead_z, hds] at htmp
      simpa using htmp
    have hlen_ds : γ.length = ds.length + 1 := by rw [← hds, hsteps_len]
    exact ⟨γ, harm, hspec.2.1, hspec.2.2, hnodup, hds, hlen_ds, by omega, by omega,
      hwalk, min_armPath_chordless harm hspec.2.1⟩
  · have hlex : lexMinArmPath a = none := by simp [lexMinArmPath, ha]
    rw [hlex] at h
    simp at h

-- ============================================================
-- Section C2: Perron Check Soundness & Flip Invariance
-- ============================================================

private lemma list_any_eq_of_forall {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private lemma mem_p3List_check :
    Dir.all.all (fun d0 =>
      Dir.all.all (fun d1 =>
        Dir.all.all (fun d2 =>
          cond (!hasSFirstList [d0, d1, d2] && isChordless [d0, d1, d2])
            (let rw := revWalkN (10, 10) [(10, 10)] [d0, d1, d2]
             p3List.contains (decide (Dir.N ∈ [d0, d1, d2]), dirCode [d0, d1, d2], (rw.1, rw.2.1), rw.2.2))
            true))) = true := by
  decide

private lemma mem_p3List_of_valid : ∀ d0 d1 d2 : Dir,
    hasSFirstList [d0, d1, d2] = false → isChordless [d0, d1, d2] = true →
    (let rw := revWalkN (10, 10) [(10, 10)] [d0, d1, d2]
     (decide (Dir.N ∈ [d0, d1, d2]), dirCode [d0, d1, d2], (rw.1, rw.2.1), rw.2.2) ∈ p3List) := by
  intro d0 d1 d2 hsf hch
  have h := List.all_eq_true.mp mem_p3List_check d0 (Dir.mem_all d0)
  have h1 := List.all_eq_true.mp h d1 (Dir.mem_all d1)
  have h2 := List.all_eq_true.mp h1 d2 (Dir.mem_all d2)
  simp only [hsf, hch, Bool.not_false, Bool.and_self, cond_true, List.contains_eq_mem,
    decide_eq_true_eq] at h2
  exact h2

private lemma patList_eq_map_finRange :
    patList = (List.finRange 30).map patArr := by
  decide

private def firesList (pat : Pat) (ext : List Dir) : Bool :=
  let L := pat.steps.length
  let a := pat.ep - L
  decide (pat.ep ≤ 10) &&
  decide (L ≤ pat.ep) &&
  decide ((ext.drop a).take L = pat.steps) &&
  !(pat.forbids.any fun fb =>
    decide (fb.1 + fb.2.length ≤ 10) &&
    decide ((ext.drop fb.1).take fb.2.length = fb.2))

private def stepPatList (ext : List Dir) (acc : ℕ × ℕ) (pat : Pat) : ℕ × ℕ :=
  if firesList pat ext then (acc.1 * (2 ^ pat.blk.length - 1), acc.2 * 2 ^ pat.blk.length) else acc

private def edgeNumDenList (ext : List Dir) : ℕ × ℕ :=
  patList.foldl (stepPatList ext) (1, 2)

private lemma firesList_eq_firesCode {pat : Pat} (hpat : checkPatValid pat = true)
    {ext : List Dir} (hext : ext.length = 10) :
    firesList pat ext = firesCode pat.pc (dirCode ext) := by
  simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hpat
  rcases hpat with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hLep⟩, hep10⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hfb⟩, hpc⟩
  rw [firesList, firesCode, hpc]
  dsimp only
  simp only [hep10, decide_true, Bool.true_and, hLep]
  have hmain : decide ((ext.drop (pat.ep - pat.steps.length)).take pat.steps.length = pat.steps) =
      Nat.beq ((dirCode ext / 4 ^ (10 - pat.ep)) % 4 ^ pat.steps.length) (dirCode pat.steps) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Nat.beq_eq]
    have hslice := dirCode_slice ext (pat.ep - pat.steps.length) pat.steps.length (by omega)
    rw [hext, show (pat.ep - pat.steps.length) + pat.steps.length = pat.ep by omega] at hslice
    rw [hslice]
    constructor
    · intro h; rw [h]
    · intro hc
      apply dirCode_inj
      · simp; omega
      · exact hc
  rw [hmain]
  congr 2
  rw [List.any_map]
  apply list_any_eq_of_forall
  intro fb hf
  have hfb10 : fb.1 + fb.2.length ≤ 10 := by
    have := List.all_eq_true.mp hfb fb hf
    simpa using this
  simp only [hfb10, decide_true, Bool.true_and, Function.comp_apply]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Nat.beq_eq]
  have hslice := dirCode_slice ext fb.1 fb.2.length (by omega)
  rw [hext] at hslice
  rw [hslice]
  constructor
  · intro h; rw [h]
  · intro hc
    apply dirCode_inj
    · simp; omega
    · exact hc

private lemma edgeNumDenList_eq_ewSlow (hc : ∀ p : Fin 30, checkPatValid (patArr p) = true)
    {ext : List Dir} (hext : ext.length = 10) :
    edgeNumDenList ext = ewSlow (dirCode ext) := by
  rw [edgeNumDenList, ewSlow, patCodeList, List.foldl_map]
  suffices h : ∀ (l : List Pat) (_hl : ∀ pat ∈ l, checkPatValid pat = true) (acc : ℕ × ℕ),
      l.foldl (stepPatList ext) acc =
        l.foldl (fun acc pat => stepPatCode (dirCode ext) acc pat.pc) acc by
    apply h
    intro pat hpat
    rw [patList_eq_map_finRange, List.mem_map] at hpat
    rcases hpat with ⟨p, _, rfl⟩
    exact hc p
  intro l hl acc
  induction l generalizing acc with
  | nil => simp
  | cons pat rest ih =>
    simp only [List.foldl_cons, stepPatList, stepPatCode]
    have hpat : checkPatValid pat = true := hl pat (by simp)
    have hvalid_pc := hpat
    simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid_pc
    have hblk : pat.pc.blkLen = pat.blk.length := by rw [hvalid_pc.2]
    rw [firesList_eq_firesCode hpat hext, hblk]
    exact ih (fun q hq => hl q (by simp [hq])) _

private lemma dir_list_flip_involutive (l : List Dir) :
    (l.map Dir.flip).map Dir.flip = l := by
  induction l with
  | nil => rfl
  | cons d ds ih => simp [Dir.flip_flip, ih]

private lemma list_slice_flip (ext : List Dir) (a len : ℕ) :
    ((ext.map Dir.flip).drop a).take len = ((ext.drop a).take len).map Dir.flip := by
  rw [← List.map_drop, ← List.map_take]

private lemma list_map_flip_eq_iff (l1 l2 : List Dir) :
    l1.map Dir.flip = l2.map Dir.flip ↔ l1 = l2 := by
  constructor
  · intro h
    have h1 := congrArg (List.map Dir.flip) h
    rw [dir_list_flip_involutive, dir_list_flip_involutive] at h1
    exact h1
  · intro h; rw [h]

private lemma firesList_flip (p1 p2 : Pat)
    (hsteps : p2.steps = p1.steps.map Dir.flip)
    (hep : p2.ep = p1.ep)
    (hfb : p2.forbids = p1.forbids.map (fun fb => (fb.1, fb.2.map Dir.flip)))
    (ext : List Dir) :
    firesList p2 (ext.map Dir.flip) = firesList p1 ext := by
  rw [firesList, firesList]
  have hL : p2.steps.length = p1.steps.length := by rw [hsteps, List.length_map]
  rw [hL, hep, hsteps, list_slice_flip]
  simp only [list_map_flip_eq_iff]
  congr 2
  rw [hfb, List.any_map]
  apply list_any_eq_of_forall
  intro fb _
  simp only [Function.comp_apply, List.length_map, list_slice_flip, list_map_flip_eq_iff]

private lemma stepPatList_swap (ext : List Dir) (p1 p2 : Pat)
    (h12 : firesList p2 (ext.map Dir.flip) = firesList p1 ext)
    (h21 : firesList p1 (ext.map Dir.flip) = firesList p2 ext)
    (hblk : p2.blk.length = p1.blk.length)
    (acc : ℕ × ℕ) :
    (stepPatList (ext.map Dir.flip) (stepPatList (ext.map Dir.flip) acc p1) p2) =
      (stepPatList ext (stepPatList ext acc p1) p2) := by
  simp only [stepPatList, h12, h21, hblk]
  by_cases c1 : firesList p1 ext = true <;> by_cases c2 : firesList p2 ext = true
  · simp only [c1, c2, ↓reduceIte]
  · simp [c1, c2]
  · simp [c1, c2]
  · simp [c1, c2]

private lemma foldl_pairs_flip (ext : List Dir) : ∀ (l : List Pat)
    (_hp : checkPairsFlip l = true) (acc : ℕ × ℕ),
    l.foldl (stepPatList (ext.map Dir.flip)) acc = l.foldl (stepPatList ext) acc
  | [], _, acc => by simp
  | [_], hp, _ => by simp [checkPairsFlip] at hp
  | p1 :: p2 :: rest, hp, acc => by
    simp only [checkPairsFlip, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with ⟨⟨⟨⟨hsteps, hep⟩, hblk⟩, hfb⟩, hrest⟩
    have hsteps' : p1.steps = p2.steps.map Dir.flip := by
      rw [hsteps, dir_list_flip_involutive]
    have hfb' : p1.forbids = p2.forbids.map (fun fb => (fb.1, fb.2.map Dir.flip)) := by
      rw [hfb]
      symm
      induction p1.forbids with
      | nil => rfl
      | cons fb fbs ihf =>
        simp only [List.map_cons, ihf]
        congr 1
        exact Prod.ext rfl (dir_list_flip_involutive fb.2)
    have h12 := firesList_flip p1 p2 hsteps hep hfb ext
    have h21 := firesList_flip p2 p1 hsteps' hep.symm hfb' ext
    simp only [List.foldl_cons]
    rw [stepPatList_swap ext p1 p2 h12 h21 hblk acc]
    exact foldl_pairs_flip ext rest hrest _

private lemma edgeNumDenList_flip (ext : List Dir) :
    edgeNumDenList (ext.map Dir.flip) = edgeNumDenList ext :=
  foldl_pairs_flip ext patList t_pairs_flip (1, 2)

private lemma hasSFirst9_go_shift : ∀ (k m c hi : ℕ), k ≤ m →
    hasSFirst9.go (hi * 4 ^ m + c) k = hasSFirst9.go c k
  | 0, _, _, _, _ => by simp [hasSFirst9.go]
  | k + 1, m, c, hi, hk => by
    have ih := hasSFirst9_go_shift k m c hi (by omega)
    simp only [hasSFirst9.go]
    have hm : 4 ^ m = 4 * 4 ^ (m - k - 1) * 4 ^ k := by
      rw [mul_assoc, ← pow_add, ← pow_succ']
      congr 1; omega
    have hdiv : (hi * 4 ^ m + c) / 4 ^ k = (hi * 4 ^ (m - k - 1)) * 4 + c / 4 ^ k := by
      rw [hm]
      have hpos : 0 < 4 ^ k := by positivity
      calc (hi * (4 * 4 ^ (m - k - 1) * 4 ^ k) + c) / 4 ^ k
          = (c + (hi * 4 * 4 ^ (m - k - 1)) * 4 ^ k) / 4 ^ k := by ring_nf
        _ = c / 4 ^ k + hi * 4 * 4 ^ (m - k - 1) := Nat.add_mul_div_right _ _ hpos
        _ = (hi * 4 ^ (m - k - 1)) * 4 + c / 4 ^ k := by ring
    have hmod : ((hi * 4 ^ m + c) / 4 ^ k) % 4 = (c / 4 ^ k) % 4 := by
      rw [hdiv, add_comm, Nat.add_mul_mod_self_right]
    rw [hmod, ih]

private lemma hasSFirst9_go_dirCode : ∀ (ds : List Dir),
    hasSFirst9.go (dirCode ds) ds.length = hasSFirstList ds
  | [] => by simp [hasSFirst9.go, hasSFirstList]
  | d :: ds => by
    rw [List.length_cons, dirCode_cons]
    simp only [hasSFirst9.go]
    have hlt := dirCode_lt ds
    have hpos : 0 < 4 ^ ds.length := by positivity
    have hdlt : d.toNat < 4 := by cases d <;> decide
    have hq : (d.toNat * 4 ^ ds.length + dirCode ds) / 4 ^ ds.length = d.toNat := by
      rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
    have hmod : ((d.toNat * 4 ^ ds.length + dirCode ds) / 4 ^ ds.length) % 4 = d.toNat := by
      rw [hq, Nat.mod_eq_of_lt hdlt]
    rw [hmod]
    have hshift : hasSFirst9.go (d.toNat * 4 ^ ds.length + dirCode ds) ds.length =
        hasSFirst9.go (dirCode ds) ds.length :=
      hasSFirst9_go_shift ds.length ds.length (dirCode ds) d.toNat le_rfl
    rw [hshift, hasSFirst9_go_dirCode ds]
    cases d <;> simp [Dir.toNat, hasSFirstList,
      show Nat.beq 0 2 = false from rfl, show Nat.beq 0 3 = false from rfl,
      show Nat.beq 1 2 = false from rfl, show Nat.beq 1 3 = false from rfl,
      show Nat.beq 3 2 = false from rfl]

private lemma hasSFirst9_dirCode {s : List Dir} (hs : s.length = 9) :
    hasSFirst9 (dirCode s) = hasSFirstList s := by
  rw [hasSFirst9, ← hs, hasSFirst9_go_dirCode]

private lemma flipCode9_go_dirCode (ds : List Dir) :
    flipCode9.go ds.length (dirCode ds) = dirCode (ds.map Dir.flip) := by
  induction ds using List.reverseRecOn with
  | nil => simp [flipCode9.go, dirCode]
  | append_singleton pref d ih =>
    rw [List.length_append, List.length_singleton, List.map_append, List.map_singleton]
    rw [dirCode_append, dirCode_append]
    have h1 : dirCode [d] = d.toNat := by cases d <;> rfl
    have h2 : dirCode [d.flip] = d.flip.toNat := by cases d <;> rfl
    rw [List.length_singleton, pow_one, h1, h2]
    simp only [flipCode9.go]
    have hdlt : d.toNat < 4 := by cases d <;> decide
    have hmod : (dirCode pref * 4 + d.toNat) % 4 = d.toNat := by
      rw [add_comm, mul_comm (dirCode pref) 4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdlt]
    have hdiv : (dirCode pref * 4 + d.toNat) / 4 = dirCode pref := by
      rw [add_comm, mul_comm (dirCode pref) 4, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hdlt, zero_add]
    have hfd : cond (Nat.beq d.toNat 2) 3 (cond (Nat.beq d.toNat 3) 2 d.toNat) = d.flip.toNat := by
      cases d <;> decide
    rw [hmod, hdiv, hfd, ih, List.length_singleton, pow_one]

private lemma flipCode9_dirCode {s : List Dir} (hs : s.length = 9) :
    flipCode9 (dirCode s) = dirCode (s.map Dir.flip) := by
  rw [flipCode9, ← hs, flipCode9_go_dirCode]

private def vVal (s : List Dir) : ℕ :=
  vFast (canonCode9 (dirCode s))

private lemma hasSFirstList_flip_false : ∀ {s : List Dir},
    hasSFirstList s = true → hasSFirstList (s.map Dir.flip) = false
  | [], h => by simp [hasSFirstList] at h
  | .N :: _, h => by simp [hasSFirstList] at h
  | .S :: _, _ => by simp [Dir.flip, hasSFirstList]
  | .E :: ds, h => by simp only [List.map_cons, Dir.flip, hasSFirstList]; exact hasSFirstList_flip_false h
  | .W :: ds, h => by simp only [List.map_cons, Dir.flip, hasSFirstList]; exact hasSFirstList_flip_false h

private lemma flip_eq_self_of_both_false : ∀ {s : List Dir},
    hasSFirstList s = false → hasSFirstList (s.map Dir.flip) = false → s.map Dir.flip = s
  | [], _, _ => rfl
  | .N :: _, _, hf => by simp [Dir.flip, hasSFirstList] at hf
  | .S :: _, h, _ => by simp [hasSFirstList] at h
  | .E :: ds, h, hf => by
    simp only [List.map_cons, Dir.flip] at hf ⊢
    congr 1
    exact flip_eq_self_of_both_false h hf
  | .W :: ds, h, hf => by
    simp only [List.map_cons, Dir.flip] at hf ⊢
    congr 1
    exact flip_eq_self_of_both_false h hf

private lemma vVal_flip {s : List Dir} (hs : s.length = 9) :
    vVal (s.map Dir.flip) = vVal s := by
  simp only [vVal, canonCode9]
  have hs' : (s.map Dir.flip).length = 9 := by simpa using hs
  rw [hasSFirst9_dirCode hs, hasSFirst9_dirCode hs', flipCode9_dirCode hs, flipCode9_dirCode hs',
    dir_list_flip_involutive]
  by_cases h1 : hasSFirstList s = true
  · have h2 := hasSFirstList_flip_false h1
    simp [h1, h2]
  · simp only [Bool.not_eq_true] at h1
    by_cases h2 : hasSFirstList (s.map Dir.flip) = true
    · simp [h1, h2]
    · simp only [Bool.not_eq_true] at h2
      have heq := flip_eq_self_of_both_false h1 h2
      simp [h1, heq]

private lemma walkZ_flip (p : ℤ × ℤ) (ds : List Dir) :
    walkZ (p.1, -p.2) (ds.map Dir.flip) = (walkZ p ds).map (fun q => (q.1, -q.2)) := by
  induction ds generalizing p with
  | nil => simp [walkZ]
  | cons d rest ih =>
    simp only [List.map_cons, walkZ]
    congr 1
    have hstep : stepZ (p.1, -p.2) d.flip = ((stepZ p d).1, -(stepZ p d).2) := by
      cases d <;> simp [Dir.flip, stepZ] <;> ring
    rw [hstep]
    exact ih (stepZ p d)

private lemma isChordless_flip (ds : List Dir) :
    isChordless (ds.map Dir.flip) = isChordless ds := by
  simp only [isChordless]
  have hw := walkZ_flip (0, 0) ds
  simp only [neg_zero] at hw
  rw [hw]
  apply Bool.eq_iff_iff.mpr
  rw [isChordlessPts_iff, isChordlessPts_iff]
  have hdist : ∀ u v : ℤ × ℤ, l1DistZ (u.1, -u.2) (v.1, -v.2) = l1DistZ u v := by
    intro u v
    simp only [l1DistZ]
    congr 1
    rw [show -u.2 - -v.2 = -(u.2 - v.2) by ring, Int.natAbs_neg]
  constructor
  · intro h i j hij hj
    have := h i j hij (by simpa using hj)
    simpa [hdist] using this
  · intro h i j hij hj
    have hj' : j < (walkZ (0, 0) ds).length := by simpa using hj
    have := h i j hij hj'
    simpa [hdist] using this

private lemma dir_not_N_S_hasSFirst_append {pref : List Dir}
    (hsf : hasSFirstList pref = false) (hn : Dir.N ∉ pref) (d : Dir) :
    hasSFirstList (pref ++ [d]) = decide (d = .S) := by
  induction pref with
  | nil => cases d <;> simp [hasSFirstList]
  | cons x xs ih =>
    cases x with
    | N => simp at hn
    | S => simp [hasSFirstList] at hsf
    | E =>
      simp only [List.cons_append, hasSFirstList]
      exact ih hsf (fun h => hn (by simp [h]))
    | W =>
      simp only [List.cons_append, hasSFirstList]
      exact ih hsf (fun h => hn (by simp [h]))

private lemma hasSFirst_append_of_N_mem {pref : List Dir}
    (hsf : hasSFirstList pref = false) (hn : Dir.N ∈ pref) (d : Dir) :
    hasSFirstList (pref ++ [d]) = false := by
  induction pref with
  | nil => simp at hn
  | cons x xs ih =>
    cases x with
    | N => simp [hasSFirstList]
    | S => simp [hasSFirstList] at hsf
    | E =>
      simp only [List.cons_append, hasSFirstList]
      exact ih hsf (by simpa using hn)
    | W =>
      simp only [List.cons_append, hasSFirstList]
      exact ih hsf (by simpa using hn)

private lemma hasSFirstList_append_true : ∀ (l1 l2 : List Dir),
    hasSFirstList l1 = true → hasSFirstList (l1 ++ l2) = true
  | [], _, h => by simp [hasSFirstList] at h
  | .N :: _, _, h => by simp [hasSFirstList] at h
  | .S :: _, _, _ => by simp [hasSFirstList]
  | .E :: ds, l2, h => by simp only [List.cons_append, hasSFirstList]; exact hasSFirstList_append_true ds l2 h
  | .W :: ds, l2, h => by simp only [List.cons_append, hasSFirstList]; exact hasSFirstList_append_true ds l2 h

private lemma isChordless_take {ds : List Dir} (h : isChordless ds = true) (m : ℕ) :
    isChordless (ds.take m) = true := by
  simp only [isChordless] at h ⊢
  rw [← walkZ_take, isChordlessPts_iff]
  rw [isChordlessPts_iff] at h
  intro i j hij hj
  simp only [List.length_take] at hj
  have hj' : j < (walkZ (0, 0) ds).length := by omega
  have := h i j hij hj'
  simpa [List.getElem_take] using this

private lemma walkZ_pos_of_len_le {ds : List Dir} (h : ds.length ≤ 9) :
    ∀ p ∈ walkZ ((10 : ℤ), (10 : ℤ)) ds, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  suffices gen : ∀ (x y : ℤ) (l : List Dir), (l.length : ℤ) < x → (l.length : ℤ) < y →
      ∀ p ∈ walkZ (x, y) l, 1 ≤ p.1 ∧ 1 ≤ p.2 by
    exact gen 10 10 ds (by omega) (by omega)
  intro x y l
  induction l generalizing x y with
  | nil =>
    intro hx hy p hp
    simp only [walkZ, List.mem_singleton] at hp
    subst hp
    omega
  | cons d rest ih =>
    intro hx hy p hp
    simp only [walkZ, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [List.length_cons] at hx hy; omega
    · apply ih (stepZ (x, y) d).1 (stepZ (x, y) d).2 _ _ _ hp <;>
      · cases d <;> simp only [stepZ, List.length_cons] at * <;> omega

private lemma stepZ_to_stepN {u : ℕ × ℕ} (hu : 1 ≤ u.1 ∧ 1 ≤ u.2) (d : Dir) :
    vToZ (stepN u d.toNat) = stepZ (vToZ u) d := by
  cases d <;> simp [Dir.toNat, stepN, stepZ, vToZ] <;> omega

private lemma stepNP_eq_stepN (u : ℕ × ℕ) (d : Dir) : stepNP u d = stepN u d.toNat := by
  cases d <;> rfl

private lemma revWalkN_append_sing (cur : ℕ × ℕ) (revAcc : List (ℕ × ℕ)) (l : List Dir) (d : Dir) :
    revWalkN cur revAcc (l ++ [d]) =
      (let r := revWalkN cur revAcc l
       let nxt := stepN (r.1, r.2.1) d.toNat
       (nxt.1, nxt.2, nxt :: r.2.2)) := by
  induction l generalizing cur revAcc with
  | nil => simp [revWalkN, stepNP_eq_stepN]
  | cons y ys ih => exact ih _ _

private lemma walkZ_append_sing (p : ℤ × ℤ) (l : List Dir) (d : Dir) :
    walkZ p (l ++ [d]) =
      walkZ p l ++ [stepZ ((walkZ p l).getLast (walkZ_ne_nil p l)) d] := by
  induction l generalizing p with
  | nil => simp [walkZ]
  | cons y ys ih =>
    simp only [List.cons_append, walkZ, ih (stepZ p y)]
    have hgl : (p :: walkZ (stepZ p y) ys).getLast (walkZ_ne_nil p (y :: ys)) =
        (walkZ (stepZ p y) ys).getLast (walkZ_ne_nil (stepZ p y) ys) :=
      getLast_append_right [p] (walkZ_ne_nil (stepZ p y) ys)
    rw [hgl]

private lemma revWalkN_inv (pref : List Dir) (h : pref.length ≤ 9) :
    let rw := revWalkN (10, 10) [(10, 10)] pref
    (1 ≤ rw.1 ∧ 1 ≤ rw.2.1) ∧
    rw.2.2 ≠ [] ∧
    rw.2.2.head? = some (rw.1, rw.2.1) ∧
    rw.2.2.map vToZ = (walkZ ((10 : ℤ), (10 : ℤ)) pref).reverse := by
  induction pref using List.reverseRecOn with
  | nil => simp [revWalkN, walkZ, vToZ]
  | append_singleton xs d ih =>
    have hxs : xs.length ≤ 9 := by simp at h; omega
    rcases ih hxs with ⟨hcur, hne, hhead, hmap⟩
    have hlast_z : (walkZ ((10 : ℤ), (10 : ℤ)) xs).getLast (walkZ_ne_nil (10, 10) xs) =
        vToZ ((revWalkN (10, 10) [(10, 10)] xs).1, (revWalkN (10, 10) [(10, 10)] xs).2.1) := by
      have hwne := walkZ_ne_nil ((10 : ℤ), (10 : ℤ)) xs
      have h1 : (walkZ ((10 : ℤ), (10 : ℤ)) xs).reverse.head? =
          some ((walkZ ((10 : ℤ), (10 : ℤ)) xs).getLast hwne) := by
        rw [List.head?_reverse, List.getLast?_eq_some_getLast hwne]
      rw [← hmap, List.head?_map, hhead] at h1
      simpa using h1.symm
    have hwalk_app : walkZ ((10 : ℤ), (10 : ℤ)) (xs ++ [d]) =
        walkZ ((10 : ℤ), (10 : ℤ)) xs ++
          [stepZ (vToZ ((revWalkN (10, 10) [(10, 10)] xs).1, (revWalkN (10, 10) [(10, 10)] xs).2.1)) d] := by
      rw [walkZ_append_sing, hlast_z]
    have hpos_nxt : 1 ≤ (stepZ (vToZ ((revWalkN (10, 10) [(10, 10)] xs).1, (revWalkN (10, 10) [(10, 10)] xs).2.1)) d).1 ∧
        1 ≤ (stepZ (vToZ ((revWalkN (10, 10) [(10, 10)] xs).1, (revWalkN (10, 10) [(10, 10)] xs).2.1)) d).2 := by
      apply walkZ_pos_of_len_le h
      rw [hwalk_app]
      simp
    rw [revWalkN_append_sing]
    dsimp only
    have hz_eq := stepZ_to_stepN
      (u := ((revWalkN (10, 10) [(10, 10)] xs).1, (revWalkN (10, 10) [(10, 10)] xs).2.1)) hcur d
    rw [← hz_eq] at hpos_nxt
    simp only [vToZ] at hpos_nxt
    refine ⟨⟨by omega, by omega⟩, by simp, rfl, ?_⟩
    · rw [List.map_cons, hz_eq, hwalk_app, List.reverse_append, List.reverse_singleton,
        List.singleton_append, hmap]

private lemma noChordN_eq (nxt : ℕ × ℕ) (ptsN : List (ℕ × ℕ)) :
    noChordN nxt ptsN = noChordFrom (vToZ nxt) (ptsN.map vToZ) := by
  induction ptsN with
  | nil => simp [noChordN, noChordFrom]
  | cons q rest ih =>
    simp only [noChordN, List.map_cons, noChordFrom, ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.ble_eq, decide_eq_true_eq, l1DistZ, absDiff, vToZ, int_natAbs_sub]
    split_ifs <;> omega

private lemma isChordless_append_sing {ds : List Dir} (hchord : isChordless ds = true)
    (hle : ds.length ≤ 9) (d : Dir) :
    let rw := revWalkN (10, 10) [(10, 10)] ds
    noChordN (stepN (rw.1, rw.2.1) d.toNat) rw.2.2.tail = isChordless (ds ++ [d]) := by
  intro rw
  have hinv := revWalkN_inv ds hle
  rcases hinv with ⟨hcur, _, hhead, hmap⟩
  rw [noChordN_eq, stepZ_to_stepN hcur d]
  have htail_map : rw.2.2.tail.map vToZ = (walkZ ((10 : ℤ), (10 : ℤ)) ds).dropLast.reverse := by
    have hw_rev : ∀ l : List (ℤ × ℤ), l.reverse.tail = l.dropLast.reverse := by
      intro l
      cases l using List.reverseRecOn with
      | nil => simp
      | append_singleton ys y => simp
    rw [List.map_tail, hmap, hw_rev]
  rw [htail_map]
  have hlast_z : (walkZ ((10 : ℤ), (10 : ℤ)) ds).getLast (walkZ_ne_nil (10, 10) ds) = vToZ (rw.1, rw.2.1) := by
    have hwne := walkZ_ne_nil ((10 : ℤ), (10 : ℤ)) ds
    have h1 : (walkZ ((10 : ℤ), (10 : ℤ)) ds).reverse.head? =
        some ((walkZ ((10 : ℤ), (10 : ℤ)) ds).getLast hwne) := by
      rw [List.head?_reverse, List.getLast?_eq_some_getLast hwne]
    rw [← hmap, List.head?_map, hhead] at h1
    simpa using h1.symm
  have hstep_app : walkZ ((10 : ℤ), (10 : ℤ)) (ds ++ [d]) =
      walkZ ((10 : ℤ), (10 : ℤ)) ds ++ [stepZ (vToZ (rw.1, rw.2.1)) d] := by
    rw [walkZ_append_sing, hlast_z]
  have hshift_pts : walkZ ((10 : ℤ), (10 : ℤ)) ds = shiftPts (10, 10) (walkZ (0, 0) ds) := by
    simpa [add_comm] using walkZ_shift (10, 10) (0, 0) ds
  have hshift_app : walkZ ((10 : ℤ), (10 : ℤ)) (ds ++ [d]) =
      shiftPts (10, 10) (walkZ (0, 0) (ds ++ [d])) := by
    simpa [add_comm] using walkZ_shift (10, 10) (0, 0) (ds ++ [d])
  apply Bool.eq_iff_iff.mpr
  rw [noChordFrom_iff, isChordless, ← isChordlessPts_shift (10, 10), ← hshift_app, isChordlessPts_iff]
  have hchord_10 : isChordlessPts (walkZ ((10 : ℤ), (10 : ℤ)) ds) = true := by
    rw [hshift_pts, isChordlessPts_shift]
    exact hchord
  rw [isChordlessPts_iff] at hchord_10
  rw [hstep_app]
  set pts := walkZ ((10 : ℤ), (10 : ℤ)) ds
  have hpts_len : 1 ≤ pts.length := by simp [pts, walkZ_length]
  constructor
  · intro h i j hij hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < pts.length
    · have hi' : i < pts.length := by omega
      simpa [List.getElem_append_left hi', List.getElem_append_left hlt] using hchord_10 i j hij hlt
    · have hj_eq : j = pts.length := by omega
      subst hj_eq
      have hi' : i < pts.length - 1 := by omega
      have hmem : pts[i]'(by omega) ∈ pts.dropLast.reverse := by
        rw [List.mem_reverse, List.mem_iff_getElem]
        refine ⟨i, by simp [List.length_dropLast]; omega, by simp [List.getElem_dropLast]⟩
      have hd := h (pts[i]'(by omega)) hmem
      have hi1 : i < pts.length := by omega
      rw [List.getElem_append_left hi1, List.getElem_append_right (le_refl _)]
      simpa [l1DistZ_comm] using hd
  · intro h q hq
    rw [List.mem_reverse] at hq
    rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
    simp only [List.length_dropLast] at hi
    rw [List.getElem_dropLast]
    have hd := h i pts.length (by omega) (by simp)
    have hi1 : i < pts.length := by omega
    rw [List.getElem_append_left hi1, List.getElem_append_right (le_refl _)] at hd
    simpa [l1DistZ_comm] using hd

private lemma checkCanon_sound : ∀ (k : ℕ) (pref : List Dir)
    (_hlen : pref.length + k = 9)
    (_hsf : hasSFirstList pref = false)
    (_hchord : isChordless pref = true),
    let rw := revWalkN (10, 10) [(10, 10)] pref
    checkCanon k (decide (Dir.N ∈ pref)) (dirCode pref) (rw.1, rw.2.1) rw.2.2 = true →
    ∀ (s : List Dir), s.length = 9 → s.take pref.length = pref →
      hasSFirstList s = false → isChordless s = true →
      checkLeaf (dirCode s)
        ((revWalkN (10, 10) [(10, 10)] s).1, (revWalkN (10, 10) [(10, 10)] s).2.1)
        (revWalkN (10, 10) [(10, 10)] s).2.2.tail = true
  | 0, pref, hlen, _, _, hchk, s, hs9, htake, _, _ => by
    have hp9 : pref.length = 9 := by omega
    have hsp : s = pref := by
      have : s.take 9 = s := List.take_of_length_le (by omega)
      rw [← hp9, htake] at this
      exact this.symm
    subst hsp
    simpa [checkCanon] using hchk
  | k + 1, pref, hlen, hsf, hchord, hchk, s, hs9, htake, hsf_s, hchord_s => by
    simp only [checkCanon, checkStep, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    have hlt : pref.length < s.length := by omega
    let d := s[pref.length]'hlt
    have htake1 : s.take (pref.length + 1) = pref ++ [d] := by
      rw [List.take_succ_eq_append_getElem hlt, htake]
    have hchord_p1 : isChordless (pref ++ [d]) = true := by
      rw [← htake1]
      exact isChordless_take hchord_s (pref.length + 1)
    have hnoChord : noChordN
        (stepN ((revWalkN (10, 10) [(10, 10)] pref).1, (revWalkN (10, 10) [(10, 10)] pref).2.1) d.toNat)
        (revWalkN (10, 10) [(10, 10)] pref).2.2.tail = true := by
      rw [isChordless_append_sing hchord (by omega) d]
      exact hchord_p1
    have hchk_next :
        let rw1 := revWalkN (10, 10) [(10, 10)] (pref ++ [d])
        checkCanon k (decide (Dir.N ∈ pref ++ [d])) (dirCode (pref ++ [d])) (rw1.1, rw1.2.1) rw1.2.2 = true := by
      have hstep_rev : revWalkN (10, 10) [(10, 10)] (pref ++ [d]) =
          (let r := revWalkN (10, 10) [(10, 10)] pref
           let nxt := stepN (r.1, r.2.1) d.toNat
           (nxt.1, nxt.2, nxt :: r.2.2)) :=
        revWalkN_append_sing (10, 10) [(10, 10)] pref d
      have hcode_app : dirCode (pref ++ [d]) = dirCode pref * 4 + d.toNat := by
        rw [dirCode_append, List.length_singleton, pow_one]
        have hd : dirCode [d] = d.toNat := by cases d <;> rfl
        rw [hd]
      have hseen : decide (Dir.N ∈ pref ++ [d]) = (decide (Dir.N ∈ pref) || Nat.beq d.toNat 2) := by
        cases d <;> simp [Dir.toNat]
      rw [hstep_rev, hcode_app, hseen]
      cases hd : d with
      | E =>
        have hnc0 : noChordN (stepN ((revWalkN (10, 10) [(10, 10)] pref).1, (revWalkN (10, 10) [(10, 10)] pref).2.1) 0)
            (revWalkN (10, 10) [(10, 10)] pref).2.2.tail = true := by
          simpa [hd, Dir.toNat] using hnoChord
        simpa [Dir.toNat, hnc0] using h0
      | W =>
        have hnc1 : noChordN (stepN ((revWalkN (10, 10) [(10, 10)] pref).1, (revWalkN (10, 10) [(10, 10)] pref).2.1) 1)
            (revWalkN (10, 10) [(10, 10)] pref).2.2.tail = true := by
          simpa [hd, Dir.toNat] using hnoChord
        simpa [Dir.toNat, hnc1] using h1
      | N =>
        have hnc2 : noChordN (stepN ((revWalkN (10, 10) [(10, 10)] pref).1, (revWalkN (10, 10) [(10, 10)] pref).2.1) 2)
            (revWalkN (10, 10) [(10, 10)] pref).2.2.tail = true := by
          simpa [hd, Dir.toNat] using hnoChord
        simpa [Dir.toNat, hnc2] using h2
      | S =>
        have hN : Dir.N ∈ pref := by
          by_contra hnot
          have hsf1 : hasSFirstList (pref ++ [.S]) = true := by
            rw [dir_not_N_S_hasSFirst_append hsf hnot .S]; rfl
          have hsf_s' := hasSFirstList_append_true (pref ++ [.S]) (s.drop (pref.length + 1)) hsf1
          rw [← hd, ← htake1, List.take_append_drop] at hsf_s'
          rw [hsf_s'] at hsf_s
          simp at hsf_s
        have hnc3 : noChordN (stepN ((revWalkN (10, 10) [(10, 10)] pref).1, (revWalkN (10, 10) [(10, 10)] pref).2.1) 3)
            (revWalkN (10, 10) [(10, 10)] pref).2.2.tail = true := by
          simpa [hd, Dir.toNat] using hnoChord
        simpa [Dir.toNat, hN, hnc3] using h3
    have hsf_p1 : hasSFirstList (pref ++ [d]) = false := by
      by_cases hN : Dir.N ∈ pref
      · exact hasSFirst_append_of_N_mem hsf hN d
      · by_cases hdS : d = .S
        · exfalso
          have hsf1 : hasSFirstList (pref ++ [.S]) = true := by
            rw [dir_not_N_S_hasSFirst_append hsf hN .S]; rfl
          have hsf_s' := hasSFirstList_append_true (pref ++ [.S]) (s.drop (pref.length + 1)) hsf1
          rw [← hdS, ← htake1, List.take_append_drop] at hsf_s'
          rw [hsf_s'] at hsf_s
          simp at hsf_s
        · rw [dir_not_N_S_hasSFirst_append hsf hN d]
          simp [hdS]
    exact checkCanon_sound k (pref ++ [d]) (by simp; omega) hsf_p1 hchord_p1 hchk_next
      s hs9 (by simpa using htake1) hsf_s hchord_s

private def perronStepDir (s : List Dir) (d : Dir) (st : Bool × ℕ) : Bool × ℕ :=
  if isChordless (s ++ [d]) then
    let p := edgeNumDenList (s ++ [d])
    (st.1 && Nat.beq (32 % p.2) 0, st.2 + ((32 / p.2) * p.1) * vVal ((s ++ [d]).tail))
  else st

private lemma perron_canon_bound (hc : PerronChecks) {s : List Dir}
    (hs9 : s.length = 9) (hsf : hasSFirstList s = false) (hchord : isChordless s = true) :
    500 ≤ vVal s ∧ vVal s ≤ 7000 ∧
    (∀ d : Dir, isChordless (s ++ [d]) = true →
      (edgeNumDenList (s ++ [d])).2 ∣ 32 ∧ 0 < (edgeNumDenList (s ++ [d])).2) ∧
    1000 * (Dir.all.map fun d =>
      if isChordless (s ++ [d]) then
        let p := edgeNumDenList (s ++ [d])
        ((32 / p.2) * p.1) * vVal ((s ++ [d]).tail)
      else 0).sum ≤ 999 * 32 * vVal s := by
  have hs3 : 3 ≤ s.length := by omega
  let pref := s.take 3
  have hpref_len : pref.length = 3 := by simp [pref]; omega
  have hpref_eq : pref = [s[0]'(by omega), s[1]'(by omega), s[2]'(by omega)] := by
    have : s = s[0]'(by omega) :: s[1]'(by omega) :: s[2]'(by omega) :: s.drop 3 := by
      cases s with
      | nil => simp at hs9
      | cons a s1 => cases s1 with
        | nil => simp at hs9
        | cons b s2 => cases s2 with
          | nil => simp at hs9
          | cons c s3 => rfl
    dsimp only [pref]
    conv_lhs => rw [this]
    rfl
  have hpref_sf : hasSFirstList pref = false := by
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    have hsf_s := hasSFirstList_append_true pref (s.drop 3) htr
    simp only [pref, List.take_append_drop] at hsf_s
    rw [hsf_s] at hsf; simp at hsf
  have hpref_ch : isChordless pref = true := isChordless_take hchord 3
  have hmem := mem_p3List_of_valid (s[0]'(by omega)) (s[1]'(by omega)) (s[2]'(by omega))
    (by rwa [← hpref_eq]) (by rwa [← hpref_eq])
  rw [← hpref_eq] at hmem
  have hchk_pref := List.all_eq_true.mp hc.perron_p3List _ hmem
  dsimp only at hchk_pref
  have hleaf := checkCanon_sound 6 pref (by omega) hpref_sf hpref_ch hchk_pref
    s hs9 (by simp [pref]) hsf hchord
  simp only [checkLeaf, Bool.and_eq_true, Nat.ble_eq] at hleaf
  rcases hleaf with ⟨⟨hvs_lo, hvs_hi⟩, hres⟩
  have hv_canon : vVal s = vFast (dirCode s) := by
    simp only [vVal, canonCode9, hasSFirst9_dirCode hs9, hsf, cond_false]
  rw [← hv_canon] at hvs_lo hvs_hi hres
  have hstep_eq : ∀ (d : Dir) (st : Bool × ℕ),
      (bif noChordN (stepN ((revWalkN (10, 10) [(10, 10)] s).1, (revWalkN (10, 10) [(10, 10)] s).2.1) d.toNat)
          (revWalkN (10, 10) [(10, 10)] s).2.2.tail then
        (st.1 && (32 % (ewFastPair (dirCode s * 4 + d.toNat)).2).beq 0,
         st.2 + 32 / (ewFastPair (dirCode s * 4 + d.toNat)).2 * (ewFastPair (dirCode s * 4 + d.toNat)).1 *
           vFast (canonCode9 ((dirCode s * 4 + d.toNat) % 262144)))
       else st) = perronStepDir s d st := by
    intro d st
    dsimp only [perronStepDir]
    rw [isChordless_append_sing hchord (by omega) d]
    by_cases hch : isChordless (s ++ [d]) = true
    · simp only [hch, cond_true, ↓reduceIte]
      have hcode : dirCode s * 4 + d.toNat = dirCode (s ++ [d]) := by
        rw [dirCode_append, List.length_singleton, pow_one]
        have hd : dirCode [d] = d.toNat := by cases d <;> rfl
        rw [hd]
      have hew : ewFastPair (dirCode (s ++ [d])) = edgeNumDenList (s ++ [d]) := by
        rw [ewFastPair_eq_ewSlow, edgeNumDenList_eq_ewSlow hc.pats_valid (by simp [hs9])]
      have htail : (dirCode (s ++ [d])) % 262144 = dirCode ((s ++ [d]).tail) := by
        have hslice := dirCode_slice (s ++ [d]) 1 9 (by simp [hs9])
        have hlen10 : (s ++ [d]).length = 10 := by simp [hs9]
        rw [hlen10] at hslice
        have htake9 : (s ++ [d]).tail.take 9 = (s ++ [d]).tail :=
          List.take_of_length_le (by simp [hs9])
        simpa [List.drop_one, htake9] using hslice
      rw [hcode, hew, htail]
      rfl
    · simp only [hch, cond_false, Bool.false_eq_true, ↓reduceIte]
  have e0 : (bif noChordN (stepN ((revWalkN (10, 10) [(10, 10)] s).1, (revWalkN (10, 10) [(10, 10)] s).2.1) 0)
          (revWalkN (10, 10) [(10, 10)] s).2.2.tail then
        (true && (32 % (ewFastPair (dirCode s * 4 + 0)).2).beq 0,
         0 + 32 / (ewFastPair (dirCode s * 4 + 0)).2 * (ewFastPair (dirCode s * 4 + 0)).1 *
           vFast (canonCode9 ((dirCode s * 4 + 0) % 262144)))
       else (true, 0)) = perronStepDir s .E (true, 0) := by
    simpa [Dir.toNat] using hstep_eq .E (true, 0)
  have e1 := fun st => hstep_eq .W st
  have e2 := fun st => hstep_eq .N st
  have e3 := fun st => hstep_eq .S st
  simp only [Dir.toNat] at e1 e2 e3
  rw [e0, e1, e2, e3] at hres
  have hstep_b : ∀ (st : Bool × ℕ) (d : Dir),
      (perronStepDir s d st).1 =
        (st.1 && if isChordless (s ++ [d]) then Nat.beq (32 % (edgeNumDenList (s ++ [d])).2) 0 else true) := by
    intro st d; simp only [perronStepDir]; split_ifs <;> simp
  have hstep_n : ∀ (st : Bool × ℕ) (d : Dir),
      (perronStepDir s d st).2 =
        st.2 + (if isChordless (s ++ [d]) then
          ((32 / (edgeNumDenList (s ++ [d])).2) * (edgeNumDenList (s ++ [d])).1) * vVal ((s ++ [d]).tail) else 0) := by
    intro st d; simp only [perronStepDir]; split_ifs <;> simp
  rcases hres with ⟨hb_all, hn_le⟩
  rw [hstep_b, hstep_b, hstep_b, hstep_b] at hb_all
  simp only [Bool.and_eq_true] at hb_all
  rw [hstep_n, hstep_n, hstep_n, hstep_n] at hn_le
  refine ⟨hvs_lo, hvs_hi, ?_, ?_⟩
  · intro d hch
    have hmod : Nat.beq (32 % (edgeNumDenList (s ++ [d])).2) 0 = true := by
      cases d
      · simpa [hch] using hb_all.1.1.1.2
      · simpa [hch] using hb_all.1.1.2
      · simpa [hch] using hb_all.1.2
      · simpa [hch] using hb_all.2
    rw [Nat.beq_eq] at hmod
    have hpos : 0 < (edgeNumDenList (s ++ [d])).2 := by
      by_contra h0
      have hz : (edgeNumDenList (s ++ [d])).2 = 0 := by omega
      rw [hz] at hmod; simp at hmod
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, hpos⟩
  · simp only [Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega

private lemma perron_any_bound (hc : PerronChecks) {s : List Dir}
    (hs9 : s.length = 9) (hchord : isChordless s = true) :
    500 ≤ vVal s ∧ vVal s ≤ 7000 ∧
    (∀ d : Dir, isChordless (s ++ [d]) = true →
      (edgeNumDenList (s ++ [d])).2 ∣ 32 ∧ 0 < (edgeNumDenList (s ++ [d])).2) ∧
    1000 * (Dir.all.map fun d =>
      if isChordless (s ++ [d]) then
        let p := edgeNumDenList (s ++ [d])
        ((32 / p.2) * p.1) * vVal ((s ++ [d]).tail)
      else 0).sum ≤ 999 * 32 * vVal s := by
  by_cases hsf : hasSFirstList s = false
  · exact perron_canon_bound hc hs9 hsf hchord
  · simp only [Bool.not_eq_false] at hsf
    let s' := s.map Dir.flip
    have hs'9 : s'.length = 9 := by simp [s', hs9]
    have hsf' : hasSFirstList s' = false := hasSFirstList_flip_false hsf
    have hch' : isChordless s' = true := by rw [← isChordless_flip] at hchord; exact hchord
    have hpb := perron_canon_bound hc hs'9 hsf' hch'
    have hv : vVal s' = vVal s := vVal_flip hs9
    have hext_eq : ∀ d : Dir, s' ++ [d.flip] = (s ++ [d]).map Dir.flip := by
      intro d; simp [s']
    have hch_d : ∀ d : Dir, isChordless (s' ++ [d.flip]) = isChordless (s ++ [d]) := by
      intro d; rw [hext_eq, isChordless_flip]
    have hed_d : ∀ d : Dir, edgeNumDenList (s' ++ [d.flip]) = edgeNumDenList (s ++ [d]) := by
      intro d; rw [hext_eq, edgeNumDenList_flip]
    have htl_v : ∀ d : Dir, vVal ((s' ++ [d.flip]).tail) = vVal ((s ++ [d]).tail) := by
      intro d
      rw [hext_eq, ← List.map_tail]
      exact vVal_flip (by simp [hs9])
    rcases hpb with ⟨hlo, hhi, hdvd, hsum⟩
    rw [hv] at hlo hhi hsum
    refine ⟨hlo, hhi, ?_, ?_⟩
    · intro d hchd
      rw [← hch_d] at hchd
      simpa [hed_d] using hdvd d.flip hchd
    · simp only [Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum ⊢
      have fE := hch_d .E; have fW := hch_d .W; have fN := hch_d .N; have fS := hch_d .S
      have eE := hed_d .E; have eW := hed_d .W; have eN := hed_d .N; have eS := hed_d .S
      have vE := htl_v .E; have vW := htl_v .W; have vN := htl_v .N; have vS := htl_v .S
      simp only [Dir.flip] at fE fW fN fS eE eW eN eS vE vW vN vS
      rw [fE, fW, fN, fS, eE, eW, eN, eS, vE, vW, vN, vS] at hsum
      omega

-- ============================================================
-- Section D: Global Disjointness, Validity, and Block Blocking
-- ============================================================

private def toU? (w r : ℕ) (z : ℤ × ℤ) : Option (Fin w × Fin (2 * r + 2)) :=
  if h : 1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ) then
    some (⟨z.1.toNat - 1, by omega⟩, ⟨z.2.toNat, by omega⟩)
  else none

private lemma toU?_inj {w r : ℕ} {z1 z2 : ℤ × ℤ} {u : Fin w × Fin (2 * r + 2)}
    (h1 : toU? w r z1 = some u) (h2 : toU? w r z2 = some u) : z1 = z2 := by
  simp only [toU?] at h1 h2
  split_ifs at h1 h2 with hb1 hb2
  rw [Option.some_inj] at h1 h2
  have eq1 : u = (⟨z1.1.toNat - 1, by omega⟩, ⟨z1.2.toNat, by omega⟩) := h1.symm
  have eq2 : u = (⟨z2.1.toNat - 1, by omega⟩, ⟨z2.2.toNat, by omega⟩) := h2.symm
  rw [eq1, Prod.mk.injEq] at eq2
  have hx : z1.1.toNat - 1 = z2.1.toNat - 1 := congrArg Fin.val eq2.1
  have hy : z1.2.toNat = z2.2.toNat := congrArg Fin.val eq2.2
  ext <;> omega

private lemma toU?_vToZ {w r : ℕ} {u : Vertex} (hu : validV w r u) :
    toU? w r (vToZ u) = some (⟨u.1 - 1, by rcases hu with ⟨_, h2, _⟩; omega⟩, ⟨u.2, hu.2.2⟩) := by
  have hb : 1 ≤ (vToZ u).1 ∧ (vToZ u).1 ≤ (w : ℤ) ∧ 0 ≤ (vToZ u).2 ∧ (vToZ u).2 < (2 * r + 2 : ℤ) := by
    rcases hu with ⟨h1, h2, h3⟩; simp [vToZ]; omega
  rw [toU?, dif_pos hb]
  simp [vToZ]

private def zListToFinset (w r : ℕ) (zs : List (ℤ × ℤ)) : Finset (Fin w × Fin (2 * r + 2)) :=
  (zs.filterMap (toU? w r)).toFinset

private lemma zListToFinset_disjoint {w r : ℕ} {zs1 zs2 : List (ℤ × ℤ)}
    (h : ∀ z ∈ zs1, z ∉ zs2) :
    Disjoint (zListToFinset w r zs1) (zListToFinset w r zs2) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  simp only [zListToFinset, List.mem_toFinset, List.mem_filterMap] at hu1 hu2
  rcases hu1 with ⟨z1, hz1, h1⟩
  rcases hu2 with ⟨z2, hz2, h2⟩
  have heq := toU?_inj h1 h2
  subst heq
  exact h z1 hz1 hz2

private lemma filterMap_toU?_length_of_valid {w r : ℕ} : ∀ (zs : List (ℤ × ℤ)),
    (∀ z ∈ zs, ∃ u : Vertex, validV w r u ∧ vToZ u = z) →
    (zs.filterMap (toU? w r)).length = zs.length
  | [], _ => rfl
  | z :: rest, hval => by
    rcases hval z (by simp) with ⟨u, hu, rfl⟩
    simp only [List.filterMap_cons, toU?_vToZ hu, List.length_cons]
    congr 1
    exact filterMap_toU?_length_of_valid rest (fun y hy => hval y (by simp [hy]))

private lemma zListToFinset_card_of_valid {w r : ℕ} {zs : List (ℤ × ℤ)}
    (hnodup : zs.Nodup)
    (hval : ∀ z ∈ zs, ∃ u : Vertex, validV w r u ∧ vToZ u = z) :
    (zListToFinset w r zs).card = zs.length := by
  have hnd : (zs.filterMap (toU? w r)).Nodup := by
    clear hval
    induction zs with
    | nil => simp
    | cons z rest ih =>
      simp only [List.nodup_cons] at hnodup
      cases htu : toU? w r z with
      | none =>
        simp only [List.filterMap_cons, htu]
        exact ih hnodup.2
      | some u =>
        simp only [List.filterMap_cons, htu, List.nodup_cons, List.mem_filterMap]
        refine ⟨?_, ih hnodup.2⟩
        rintro ⟨z', hz', htu'⟩
        have := toU?_inj htu htu'
        subst this
        exact hnodup.1 hz'
  rw [zListToFinset, List.toFinset_card_of_nodup hnd]
  exact filterMap_toU?_length_of_valid zs hval

private def pathZ (w r : ℕ) (x0 : Fin w) (ds : List Dir) : List (ℤ × ℤ) :=
  walkZ ((x0.1 + 1 : ℕ), r + 1) ds

private def pathFinset (w r : ℕ) (x0 : Fin w) (ds : List Dir) : Finset (Fin w × Fin (2 * r + 2)) :=
  zListToFinset w r (pathZ w r x0 ds)

private def blockZ (w r : ℕ) (x0 : Fin w) (ds : List Dir) (t : ℕ) (p : Fin 30) : List (ℤ × ℤ) :=
  let pat := patArr p
  let a := t + pat.ep - pat.steps.length
  let pts := pathZ w r x0 ds
  shiftPts (pts.getD a (0, 0)) pat.blk

private def blockAt (w r : ℕ) (x0 : Fin w) (ds : List Dir) (t : ℕ) (p : Fin 30) :
    Finset (Fin w × Fin (2 * r + 2)) :=
  zListToFinset w r (blockZ w r x0 ds t p)

private lemma pathZ_getD_eq {w r : ℕ} {x0 : Fin w} {ds : List Dir} {γ : List Vertex}
    (hwalk : pathZ w r x0 ds = γ.map vToZ) {k : ℕ} (hk : k < γ.length) :
    (pathZ w r x0 ds).getD k (0, 0) = vToZ (γ[k]'hk) := by
  have h1 := congrArg (fun l : List (ℤ × ℤ) => l[k]?) hwalk
  have hkm : k < (γ.map vToZ).length := by simp [hk]
  have hkp : k < (pathZ w r x0 ds).length := by rw [hwalk]; exact hkm
  rw [List.getElem?_eq_getElem hkm, List.getElem_map] at h1
  rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]

private lemma matchesForbid_not_firesList {pat : Pat} (hp : checkPatValid pat = true)
    {ds : List Dir} {t a0 a_p m : ℕ}
    (ht : t + 10 ≤ ds.length)
    (ha : t + pat.ep - pat.steps.length = a0 + a_p)
    (hmatch : matchesForbid pat a_p ((ds.drop a0).take m) = true) :
    firesList pat ((ds.drop t).take 10) = false := by
  simp only [matchesForbid, List.any_eq_true] at hmatch
  rcases hmatch with ⟨fb, hfb_mem, hrest⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
  rcases hrest with ⟨hge, hc_len, hsub⟩
  simp only [List.length_take, List.length_drop] at hc_len
  have hfb10 : fb.1 + fb.2.length ≤ 10 := by
    simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hp.1.2 fb hfb_mem)
  have hLep : pat.steps.length ≤ pat.ep := by
    simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hid : a0 + (fb.1 + pat.steps.length + a_p - pat.ep) = t + fb.1 := by omega
  have hsub_len : a0 + (fb.1 + pat.steps.length + a_p - pat.ep) + fb.2.length ≤ ds.length ∧
      (fb.1 + pat.steps.length + a_p - pat.ep) + fb.2.length ≤ m := by omega
  have hdrop : (ds.drop (t + fb.1)).take fb.2.length = fb.2 := by
    rw [← hid]
    have h1 := hsub
    rw [List.drop_take, List.drop_drop, List.take_take] at h1
    have hmin : min fb.2.length (m - (fb.1 + pat.steps.length + a_p - pat.ep)) = fb.2.length := by
      omega
    rwa [hmin] at h1
  have hslice10 : (((ds.drop t).take 10).drop fb.1).take fb.2.length = fb.2 := by
    rw [List.drop_take, List.drop_drop, List.take_take]
    have hmin : min fb.2.length (10 - fb.1) = fb.2.length := by omega
    rw [hmin]
    exact hdrop
  rw [firesList]
  have hany : (pat.forbids.any fun fb =>
      decide (fb.1 + fb.2.length ≤ 10) &&
      decide ((((ds.drop t).take 10).drop fb.1).take fb.2.length = fb.2)) = true := by
    rw [List.any_eq_true]
    refine ⟨fb, hfb_mem, ?_⟩
    simp [hfb10, hslice10]
  simp [hany]

private lemma firesList_pat_slice {pat : Pat} (hp : checkPatValid pat = true)
    {ds : List Dir} {t : ℕ} (ht : t + 10 ≤ ds.length)
    (hfire : firesList pat ((ds.drop t).take 10) = true) :
    2 ≤ pat.steps.length ∧
    pat.steps.length ≤ pat.ep ∧
    pat.ep ≤ 10 ∧
    (t + pat.ep - pat.steps.length) + pat.steps.length ≤ ds.length ∧
    (ds.drop (t + pat.ep - pat.steps.length)).take pat.steps.length = pat.steps := by
  simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hL2 : 2 ≤ pat.steps.length := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hLep : pat.steps.length ≤ pat.ep := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hep10 : pat.ep ≤ 10 := hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [firesList, Bool.and_eq_true, decide_eq_true_eq] at hfire
  have hslice := hfire.1.2
  rw [List.drop_take, List.drop_drop, List.take_take] at hslice
  have hmin : min pat.steps.length (10 - (pat.ep - pat.steps.length)) = pat.steps.length := by omega
  have hadd : t + (pat.ep - pat.steps.length) = t + pat.ep - pat.steps.length := by omega
  rw [hmin, hadd] at hslice
  exact ⟨hL2, hLep, hep10, by omega, hslice⟩

private lemma blockAt_disjoint_ordered (hc : PerronChecks) {w r : ℕ} {a : CellColouring w r}
    {x0 : Fin w} {ds : List Dir} (hcoords : armPathCoords a = some (x0, ds))
    {t1 t2 : ℕ} {p1 p2 : Fin 30}
    (ht1 : t1 + 10 ≤ ds.length) (ht2 : t2 + 10 ≤ ds.length)
    (hf1 : firesList (patArr p1) ((ds.drop t1).take 10) = true)
    (hf2 : firesList (patArr p2) ((ds.drop t2).take 10) = true)
    (hord : (t1 + (patArr p1).ep - (patArr p1).steps.length < t2 + (patArr p2).ep - (patArr p2).steps.length) ∨
      (t1 + (patArr p1).ep - (patArr p1).steps.length = t2 + (patArr p2).ep - (patArr p2).steps.length ∧ p1.1 < p2.1)) :
    Disjoint (blockAt w r x0 ds t1 p1) (blockAt w r x0 ds t2 p2) := by
  rcases armPathCoords_spec hcoords with
    ⟨γ, harm, _, _, _, hds_eq, hγ_len, _, _, hwalk, hchord⟩
  apply zListToFinset_disjoint
  intro z hz1 hz2
  simp only [blockZ, shiftPts, List.mem_map] at hz1 hz2
  rcases hz1 with ⟨b1, hb1, rfl⟩
  rcases hz2 with ⟨b2, hb2, heq_z⟩
  have hs1 := firesList_pat_slice (hc.pats_valid p1) ht1 hf1
  have hs2 := firesList_pat_slice (hc.pats_valid p2) ht2 hf2
  rcases hs1 with ⟨hL1_2, hL1_ep, hep1_10, ha1_len, hslice1⟩
  rcases hs2 with ⟨hL2_2, hL2_ep, hep2_10, ha2_len, hslice2⟩
  have ha1_ds : t1 + (patArr p1).ep - (patArr p1).steps.length ≤ ds.length := by omega
  have ha2_ds : t2 + (patArr p2).ep - (patArr p2).steps.length ≤ ds.length := by omega
  have ha1_γ : t1 + (patArr p1).ep - (patArr p1).steps.length < γ.length := by omega
  have ha2_γ : t2 + (patArr p2).ep - (patArr p2).steps.length < γ.length := by omega
  have hpts_getD1 := pathZ_getD_eq (w := w) (r := r) (x0 := x0) (ds := ds) hwalk ha1_γ
  have hpts_getD2 := pathZ_getD_eq (w := w) (r := r) (x0 := x0) (ds := ds) hwalk ha2_γ
  rw [hpts_getD1, hpts_getD2] at heq_z
  set pat1 := patArr p1
  set pat2 := patArr p2
  set L1 := pat1.steps.length
  set L2 := pat2.steps.length
  set a1 := t1 + pat1.ep - L1
  set a2 := t2 + pat2.ep - L2
  change t1 + pat1.ep - L1 ≤ ds.length at ha1_ds
  change t2 + pat2.ep - L2 ≤ ds.length at ha2_ds
  change t1 + pat1.ep - L1 + L1 ≤ ds.length at ha1_len
  change t2 + pat2.ep - L2 + L2 ≤ ds.length at ha2_len
  change t1 + pat1.ep - L1 < γ.length at ha1_γ
  change t2 + pat2.ep - L2 < γ.length at ha2_γ
  have heq_z' : (b1.1 + (vToZ (γ[a1]'ha1_γ)).1, b1.2 + (vToZ (γ[a1]'ha1_γ)).2) =
      (b2.1 + (vToZ (γ[a2]'ha2_γ)).1, b2.2 + (vToZ (γ[a2]'ha2_γ)).2) := heq_z.symm
  by_cases hfar : a1 + L1 + 1 < a2
  · have hnd := hc.no_distant p1 p2
    simp only [checkNoDistant, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hnd
    rcases hnd b1 hb1 b2 hb2 with ⟨u1, hu1, u2, hu2, hdist⟩
    rcases List.mem_iff_getElem.mp hu1 with ⟨k1, hk1, rfl⟩
    rcases List.mem_iff_getElem.mp hu2 with ⟨k2, hk2, rfl⟩
    rw [walkZ_length] at hk1 hk2
    have hk1_le : k1 ≤ L1 := by change k1 < pat1.steps.length + 1 at hk1; omega
    have hk2_le : k2 ≤ L2 := by change k2 < pat2.steps.length + 1 at hk2; omega
    have hak1_lt : a1 + k1 < γ.length := by omega
    have hak2_lt : a2 + k2 < γ.length := by omega
    have hsub1 := walkZ_subseg_vToZ hwalk hγ_len (a := a1) (len := L1) ha1_ds
    have hsub2 := walkZ_subseg_vToZ hwalk hγ_len (a := a2) (len := L2) ha2_ds
    rw [hslice1] at hsub1
    rw [hslice2] at hsub2
    have hv1 : vToZ (γ[a1 + k1]'hak1_lt) =
        ((walkZ (0, 0) (patArr p1).steps)[k1].1 + (vToZ (γ[a1]'ha1_γ)).1,
         (walkZ (0, 0) (patArr p1).steps)[k1].2 + (vToZ (γ[a1]'ha1_γ)).2) := by
      have htmp := congrArg (fun l : List (ℤ × ℤ) => l[k1]?) hsub1
      have hk1' : k1 < (shiftPts (vToZ (γ[a1]'ha1_γ)) (walkZ (0, 0) pat1.steps)).length := by
        simp [shiftPts, walkZ_length]; omega
      have hL_len : k1 < (((γ.drop a1).take (L1 + 1)).map vToZ).length := by simp; omega
      rw [List.getElem?_eq_getElem hk1', List.getElem?_eq_getElem hL_len, Option.some_inj] at htmp
      simpa [shiftPts, Nat.add_assoc, pat1] using htmp.symm
    have hv2 : vToZ (γ[a2 + k2]'hak2_lt) =
        ((walkZ (0, 0) (patArr p2).steps)[k2].1 + (vToZ (γ[a2]'ha2_γ)).1,
         (walkZ (0, 0) (patArr p2).steps)[k2].2 + (vToZ (γ[a2]'ha2_γ)).2) := by
      have htmp := congrArg (fun l : List (ℤ × ℤ) => l[k2]?) hsub2
      have hk2' : k2 < (shiftPts (vToZ (γ[a2]'ha2_γ)) (walkZ (0, 0) pat2.steps)).length := by
        simp [shiftPts, walkZ_length]; omega
      have hL_len : k2 < (((γ.drop a2).take (L2 + 1)).map vToZ).length := by simp; omega
      rw [List.getElem?_eq_getElem hk2', List.getElem?_eq_getElem hL_len, Option.some_inj] at htmp
      simpa [shiftPts, Nat.add_assoc, pat2] using htmp.symm
    have hdiff1 : (vToZ (γ[a2]'ha2_γ)).1 - (vToZ (γ[a1]'ha1_γ)).1 = b1.1 - b2.1 := by
      have := congrArg Prod.fst heq_z'; dsimp at this; omega
    have hdiff2 : (vToZ (γ[a2]'ha2_γ)).2 - (vToZ (γ[a1]'ha1_γ)).2 = b1.2 - b2.2 := by
      have := congrArg Prod.snd heq_z'; dsimp at this; omega
    have hsub_eq1 :
        ((walkZ (0, 0) (patArr p1).steps)[k1].1 + (vToZ (γ[a1]'ha1_γ)).1) -
          ((walkZ (0, 0) (patArr p2).steps)[k2].1 + (vToZ (γ[a2]'ha2_γ)).1) =
        (walkZ (0, 0) (patArr p1).steps)[k1].1 -
          ((walkZ (0, 0) (patArr p2).steps)[k2].1 + (b1.1 - b2.1)) := by omega
    have hsub_eq2 :
        ((walkZ (0, 0) (patArr p1).steps)[k1].2 + (vToZ (γ[a1]'ha1_γ)).2) -
          ((walkZ (0, 0) (patArr p2).steps)[k2].2 + (vToZ (γ[a2]'ha2_γ)).2) =
        (walkZ (0, 0) (patArr p1).steps)[k1].2 -
          ((walkZ (0, 0) (patArr p2).steps)[k2].2 + (b1.2 - b2.2)) := by omega
    have hdist_γ : l1DistN (γ[a1 + k1]'hak1_lt) (γ[a2 + k2]'hak2_lt) ≤ 1 := by
      rw [← l1DistZ_vToZ, hv1, hv2, l1DistZ, hsub_eq1, hsub_eq2]
      exact hdist
    have hch_γ := hchord (a1 + k1) (a2 + k2) (by omega) hak2_lt
    omega
  · have hle_gap : a2 ≤ a1 + L1 + 1 := by omega
    have ha1_le_a2 : a1 ≤ a2 := by rcases hord with h | ⟨h, _⟩ <;> omega
    set off := a2 - a1
    have htouch := hc.touching p1 p2
    simp only [checkTouchingPair, Bool.and_eq_true] at htouch
    rcases htouch with ⟨hokOv, hokGap⟩
    by_cases hoff_le : off ≤ L1
    · have hmem_off : off ∈ List.range (L1 + 1) := List.mem_range.mpr (by omega)
      have hrow := List.all_eq_true.mp hokOv off hmem_off
      have hnot_eq0 : ¬ (off = 0 ∧ p2.1 ≤ p1.1) := by
        rintro ⟨hoff0, hp21⟩
        rcases hord with hlt | ⟨_, h12⟩
        · change a1 < a2 at hlt; omega
        · omega
      simp only [hnot_eq0, ↓reduceIte] at hrow
      set ov := min L1 (off + L2) - off
      have hcomb_slice : ∀ (m : ℕ), m = max L1 (off + L2) →
          (ds.drop a1).take m = if off + L2 > L1 then pat1.steps ++ pat2.steps.drop ov else pat1.steps := by
        intro m hm
        split_ifs with hgt
        · have hm' : m = off + L2 := by omega
          rw [hm', show off + L2 = L1 + (off + L2 - L1) by omega,
            ← List.take_append_drop L1 ((ds.drop a1).take (L1 + (off + L2 - L1))),
            List.take_take, min_eq_left (by omega), hslice1]
          congr 1
          rw [List.drop_take, List.drop_drop]
          have : L2 - ov = off + L2 - L1 := by simp [ov]; omega
          have hadd : a1 + L1 = a2 + ov := by simp [ov, off]; omega
          rw [hadd, show off + L2 - L1 = L2 - ov by omega, ← hslice2, List.drop_take, List.drop_drop, show L1 + (L2 - ov) - L1 = L2 - ov by omega]
        · have hm' : m = L1 := by omega
          rw [hm', hslice1]
      have hov_eq : (pat1.steps.drop off).take ov = pat2.steps.take ov := by
        rw [← hslice1, ← hslice2, List.drop_take, List.drop_drop, List.take_take, List.take_take]
        have hmin1 : min ov (L1 - off) = ov := by simp [ov]; omega
        have hmin2 : min ov L2 = ov := by simp [ov]; omega
        rw [hmin1, hmin2, show a1 + off = a2 by omega]
      have hov_eq' : List.take ov (List.drop off (patArr p1).steps) = List.take ov (patArr p2).steps := hov_eq
      rw [if_neg (by simp [hov_eq'])] at hrow
      let comb := if off + L2 > L1 then pat1.steps ++ pat2.steps.drop ov else pat1.steps
      have hcomb_eq : comb = (ds.drop a1).take (max L1 (off + L2)) := (hcomb_slice _ rfl).symm
      have hch_comb : isChordlessPts (walkZ (0, 0) comb) = true := by
        have := isChordless_subseg_of_chordless harm.2.2.1 harm.1 hchord a1 (max L1 (off + L2))
          (by rw [hds_eq]; exact ha1_ds)
        rwa [isChordless, hds_eq, ← hcomb_eq] at this
      have hch_comb' : (!isChordlessPts (walkZ (0, 0) (if off + (patArr p2).steps.length > (patArr p1).steps.length then (patArr p1).steps ++ List.drop ov (patArr p2).steps else (patArr p1).steps))) = false := by
        change (!isChordlessPts (walkZ (0, 0) comb)) = false
        simp [hch_comb]
      rw [hch_comb', if_neg (by decide)] at hrow
      have hsub_c := walkZ_subseg_vToZ hwalk hγ_len (a := a1) (len := max L1 (off + L2)) ha1_ds
      rw [← hcomb_eq] at hsub_c
      have hx0_eq : (walkZ (0, 0) comb).headD (0, 0) = (0, 0) := by
        cases comb <;> simp [walkZ]
      have hxoff_eq : (walkZ (0, 0) comb).getD off (0, 0) =
          ((vToZ (γ[a2]'ha2_γ)).1 - (vToZ (γ[a1]'ha1_γ)).1,
           (vToZ (γ[a2]'ha2_γ)).2 - (vToZ (γ[a1]'ha1_γ)).2) := by
        have hlen_c : off < (walkZ (0, 0) comb).length := by
          rw [walkZ_length, hcomb_eq, List.length_take, List.length_drop]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_c, Option.getD_some]
        have htmp := congrArg (fun l : List (ℤ × ℤ) => l[off]?) hsub_c
        have hoff_len : off < (((γ.drop a1).take (max L1 (off + L2) + 1)).map vToZ).length := by
          simp; omega
        have hoff_len' : off < (shiftPts (vToZ (γ[a1]'ha1_γ)) (walkZ (0, 0) comb)).length := by
          simpa [shiftPts] using hlen_c
        rw [List.getElem?_eq_getElem hoff_len', List.getElem?_eq_getElem hoff_len, Option.some_inj] at htmp
        simp only [shiftPts, List.getElem_map, List.getElem_take, List.getElem_drop,
          show a1 + off = a2 by omega] at htmp
        ext
        · have := congrArg Prod.fst htmp; omega
        · have := congrArg Prod.snd htmp; omega
      have hbx_any : ((shiftPts ((walkZ (0, 0) comb).headD (0, 0)) pat1.blk).any
          (fun u => (shiftPts ((walkZ (0, 0) comb).getD off (0, 0)) pat2.blk).contains u)) = true := by
        rw [List.any_eq_true]
        refine ⟨b1, by rw [hx0_eq, shiftPts, List.mem_map]; exact ⟨b1, hb1, by ext <;> simp⟩, ?_⟩
        rw [List.contains_eq_mem, decide_eq_true_eq, hxoff_eq, shiftPts, List.mem_map]
        refine ⟨b2, hb2, ?_⟩
        ext
        · have := congrArg Prod.fst heq_z'; dsimp at this ⊢; omega
        · have := congrArg Prod.snd heq_z'; dsimp at this ⊢; omega
      have hbx_any' : (!(shiftPts ((walkZ (0, 0) comb).headD (0, 0)) (patArr p1).blk).any
          (fun u => (shiftPts ((walkZ (0, 0) comb).getD off (0, 0)) (patArr p2).blk).contains u)) = false := by
        simpa using hbx_any
      change (if (!_) = true then true else matchesForbid (patArr p1) 0 comb || matchesForbid (patArr p2) off comb) = true at hrow
      rw [hbx_any', if_neg (by decide), Bool.or_eq_true] at hrow
      rcases hrow with hm1 | hm2
      · have hff := matchesForbid_not_firesList (hc.pats_valid p1) ht1 (a0 := a1) (a_p := 0)
          rfl (by rwa [← hcomb_eq])
        rw [hff] at hf1; simp at hf1
      · have hff := matchesForbid_not_firesList (hc.pats_valid p2) ht2 (a0 := a1) (a_p := off)
          (by change a2 = a1 + off; omega) (by rwa [← hcomb_eq])
        rw [hff] at hf2; simp at hf2
    · have hoff_eq : a2 = a1 + L1 + 1 := by omega
      have ha1_L1_lt : a1 + L1 < ds.length := by omega
      let d := ds[a1 + L1]'ha1_L1_lt
      have hrow := List.all_eq_true.mp hokGap d (Dir.mem_all d)
      let comb := pat1.steps ++ d :: pat2.steps
      have hcomb_eq : comb = (ds.drop a1).take (L1 + 1 + L2) := by
        dsimp only [comb]
        rw [show L1 + 1 + L2 = L1 + (1 + L2) by omega,
          ← List.take_append_drop L1 ((ds.drop a1).take (L1 + (1 + L2))),
          List.take_take, min_eq_left (by omega), hslice1]
        congr 1
        rw [List.drop_take, List.drop_drop]
        have hadd : (ds.drop (a1 + L1)).take (1 + L2) =
            ds[a1 + L1]'ha1_L1_lt :: (ds.drop (a1 + L1 + 1)).take L2 := by
          rw [List.drop_eq_getElem_cons ha1_L1_lt, show 1 + L2 = L2 + 1 by omega, List.take_succ_cons]
        rw [show (L1 + (1 + L2)) - L1 = 1 + L2 by omega, hadd, ← hoff_eq, hslice2]
      have hch_comb : isChordlessPts (walkZ (0, 0) comb) = true := by
        have := isChordless_subseg_of_chordless harm.2.2.1 harm.1 hchord a1 (L1 + 1 + L2)
          (by rw [hds_eq]; exact ha1_ds)
        rwa [isChordless, hds_eq, ← hcomb_eq] at this
      have hch_comb' : (!isChordlessPts (walkZ (0, 0) ((patArr p1).steps ++ d :: (patArr p2).steps))) = false := by
        change (!isChordlessPts (walkZ (0, 0) comb)) = false
        simp [hch_comb]
      rw [hch_comb', if_neg (by decide)] at hrow
      have hsub_c := walkZ_subseg_vToZ hwalk hγ_len (a := a1) (len := L1 + 1 + L2) ha1_ds
      rw [← hcomb_eq] at hsub_c
      have hx0_eq : (walkZ (0, 0) comb).headD (0, 0) = (0, 0) := by
        cases comb <;> simp [walkZ]
      have hxoff_eq : (walkZ (0, 0) comb).getD (L1 + 1) (0, 0) =
          ((vToZ (γ[a2]'ha2_γ)).1 - (vToZ (γ[a1]'ha1_γ)).1,
           (vToZ (γ[a2]'ha2_γ)).2 - (vToZ (γ[a1]'ha1_γ)).2) := by
        have hlen_c : L1 + 1 < (walkZ (0, 0) comb).length := by
          rw [walkZ_length, hcomb_eq, List.length_take, List.length_drop]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_c, Option.getD_some]
        have htmp := congrArg (fun l : List (ℤ × ℤ) => l[L1 + 1]?) hsub_c
        have hoff_len : L1 + 1 < (((γ.drop a1).take (L1 + 1 + L2 + 1)).map vToZ).length := by
          simp; omega
        have hoff_len' : L1 + 1 < (shiftPts (vToZ (γ[a1]'ha1_γ)) (walkZ (0, 0) comb)).length := by
          simpa [shiftPts] using hlen_c
        rw [List.getElem?_eq_getElem hoff_len', List.getElem?_eq_getElem hoff_len, Option.some_inj] at htmp
        simp only [shiftPts, List.getElem_map, List.getElem_take, List.getElem_drop] at htmp
        have hidx_eq : a1 + (L1 + 1) = a2 := by omega
        simp only [hidx_eq] at htmp
        ext
        · have := congrArg Prod.fst htmp; omega
        · have := congrArg Prod.snd htmp; omega
      have hbx_any : ((shiftPts ((walkZ (0, 0) comb).headD (0, 0)) (patArr p1).blk).any
          (fun u => (shiftPts ((walkZ (0, 0) comb).getD ((patArr p1).steps.length + 1) (0, 0)) (patArr p2).blk).contains u)) = true := by
        rw [List.any_eq_true]
        refine ⟨b1, by rw [hx0_eq, shiftPts, List.mem_map]; exact ⟨b1, hb1, by ext <;> simp⟩, ?_⟩
        rw [List.contains_eq_mem, decide_eq_true_eq]
        change b1 ∈ shiftPts ((walkZ (0, 0) comb).getD (L1 + 1) (0, 0)) pat2.blk
        rw [hxoff_eq, shiftPts, List.mem_map]
        refine ⟨b2, hb2, ?_⟩
        ext
        · have := congrArg Prod.fst heq_z'; dsimp at this ⊢; omega
        · have := congrArg Prod.snd heq_z'; dsimp at this ⊢; omega
      have hbx_any' : (!(shiftPts ((walkZ (0, 0) ((patArr p1).steps ++ d :: (patArr p2).steps)).headD (0, 0)) (patArr p1).blk).any
          (fun u => (shiftPts ((walkZ (0, 0) ((patArr p1).steps ++ d :: (patArr p2).steps)).getD ((patArr p1).steps.length + 1) (0, 0)) (patArr p2).blk).contains u)) = false := by
        change (!(shiftPts ((walkZ (0, 0) comb).headD (0, 0)) (patArr p1).blk).any
          (fun u => (shiftPts ((walkZ (0, 0) comb).getD ((patArr p1).steps.length + 1) (0, 0)) (patArr p2).blk).contains u)) = false
        simp only [hbx_any, Bool.not_true]
      rw [hbx_any', if_neg (by decide), Bool.or_eq_true] at hrow
      rcases hrow with hm1 | hm2
      · have hff := matchesForbid_not_firesList (hc.pats_valid p1) ht1 (a0 := a1) (a_p := 0)
          rfl (by rwa [← hcomb_eq])
        rw [hff] at hf1; simp at hf1
      · have hff := matchesForbid_not_firesList (hc.pats_valid p2) ht2 (a0 := a1) (a_p := L1 + 1)
          (by change a2 = a1 + (L1 + 1); omega) (by rwa [← hcomb_eq])
        rw [hff] at hf2; simp at hf2

private lemma blockAt_disjoint (hc : PerronChecks) {w r : ℕ} {a : CellColouring w r}
    {x0 : Fin w} {ds : List Dir} (hcoords : armPathCoords a = some (x0, ds))
    {t1 t2 : ℕ} {p1 p2 : Fin 30}
    (ht1 : t1 + 10 ≤ ds.length) (ht2 : t2 + 10 ≤ ds.length)
    (hf1 : firesList (patArr p1) ((ds.drop t1).take 10) = true)
    (hf2 : firesList (patArr p2) ((ds.drop t2).take 10) = true)
    (hne : (t1, p1) ≠ (t2, p2)) :
    Disjoint (blockAt w r x0 ds t1 p1) (blockAt w r x0 ds t2 p2) := by
  set a1 := t1 + (patArr p1).ep - (patArr p1).steps.length
  set a2 := t2 + (patArr p2).ep - (patArr p2).steps.length
  have h1 := firesList_pat_slice (hc.pats_valid p1) ht1 hf1
  have h2 := firesList_pat_slice (hc.pats_valid p2) ht2 hf2
  by_cases hlt : a1 < a2
  · exact blockAt_disjoint_ordered hc hcoords ht1 ht2 hf1 hf2 (Or.inl hlt)
  · by_cases hgt : a2 < a1
    · exact (blockAt_disjoint_ordered hc hcoords ht2 ht1 hf2 hf1 (Or.inl hgt)).symm
    · have ha_eq : a1 = a2 := by omega
      have hp_ne : p1 ≠ p2 := by
        intro hp
        apply hne
        ext
        · have he1 : (patArr p1).ep = (patArr p2).ep := by rw [hp]
          have hl1 : (patArr p1).steps.length = (patArr p2).steps.length := by rw [hp]
          have ha1' : t1 + (patArr p1).ep - (patArr p1).steps.length =
              t2 + (patArr p2).ep - (patArr p2).steps.length := ha_eq
          rw [he1, hl1] at ha1'
          have : (patArr p2).steps.length ≤ (patArr p2).ep := h2.2.1
          omega
        · exact congrArg Fin.val hp
      have hp_val_ne : p1.1 ≠ p2.1 := fun h => hp_ne (Fin.ext h)
      rcases lt_or_gt_of_ne hp_val_ne with h12 | h21
      · exact blockAt_disjoint_ordered hc hcoords ht1 ht2 hf1 hf2 (Or.inr ⟨ha_eq, h12⟩)
      · exact (blockAt_disjoint_ordered hc hcoords ht2 ht1 hf2 hf1 (Or.inr ⟨ha_eq.symm, h21⟩)).symm

private lemma l1DistN_eq_one_adjacent {u v : Vertex} (h : l1DistN u v = 1) : adjacent u v := by
  have hle : l1DistN u v ≤ 1 := by omega
  rcases l1DistN_le_one_eq_or_adj hle with heq | hadj
  · subst heq; simp [l1DistN] at h
  · exact hadj

private lemma chainAdjZ_to_isAdjList {w r : ℕ} {zs : List (ℤ × ℤ)}
    (hch : chainAdjZ zs = true)
    (hval : ∀ z ∈ zs, 1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ)) :
    isAdjList (zs.map (fun z => (z.1.toNat, z.2.toNat))) := by
  induction zs with
  | nil => simp [isAdjList]
  | cons z rest ih =>
    cases rest with
    | nil => simp [isAdjList]
    | cons z2 rest2 =>
      simp only [chainAdjZ, Bool.and_eq_true, decide_eq_true_eq] at hch
      simp only [List.map_cons, isAdjList]
      refine ⟨?_, ih hch.2 (fun y hy => hval y (by simp [hy]))⟩
      apply l1DistN_eq_one_adjacent
      have hv1 := validV_toNat_eq (hval z (by simp))
      have hv2 := validV_toNat_eq (hval z2 (by simp))
      rw [← l1DistZ_vToZ, hv1.2, hv2.2]
      exact hch.1

private lemma zLt_shift (dxy u v : ℤ × ℤ) :
    zLt (u.1 + dxy.1, u.2 + dxy.2) (v.1 + dxy.1, v.2 + dxy.2) = zLt u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [zLt, decide_eq_true_eq]
  omega

private lemma lexLtZ_shift (dxy : ℤ × ℤ) : ∀ (us vs : List (ℤ × ℤ)),
    lexLtZ (shiftPts dxy us) (shiftPts dxy vs) = lexLtZ us vs
  | [], _ => by simp [shiftPts, lexLtZ]
  | _ :: _, [] => by simp [shiftPts, lexLtZ]
  | u :: us, v :: vs => by
    simp only [shiftPts, List.map_cons, lexLtZ]
    have heq : ((u.1 + dxy.1, u.2 + dxy.2) == (v.1 + dxy.1, v.2 + dxy.2)) = (u == v) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Prod.ext_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
    rw [heq]
    by_cases huv : (u == v) = true
    · simp only [huv, ↓reduceIte]
      exact lexLtZ_shift dxy us vs
    · simp only [huv, Bool.false_eq_true, ↓reduceIte]
      exact zLt_shift dxy u v

private lemma map_toNat_vToZ {w r : ℕ} : ∀ (zs : List (ℤ × ℤ)),
    (∀ z ∈ zs, 1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ)) →
    (zs.map (fun z => (z.1.toNat, z.2.toNat))).map vToZ = zs
  | [], _ => rfl
  | z :: rest, hz => by
    simp only [List.map_cons]
    congr 1
    · exact (validV_toNat_eq (hz z (by simp))).2
    · exact map_toNat_vToZ rest (fun y hy => hz y (by simp [hy]))

private lemma chainAdjZ_shift (dxy : ℤ × ℤ) : ∀ (zs : List (ℤ × ℤ)),
    chainAdjZ (shiftPts dxy zs) = chainAdjZ zs
  | [] => rfl
  | [_] => rfl
  | z1 :: z2 :: rest => by
    simp only [shiftPts, List.map_cons, chainAdjZ]
    have h1 := chainAdjZ_shift dxy (z2 :: rest)
    simp only [shiftPts, List.map_cons] at h1
    rw [h1]
    simp only [l1DistZ_shift]

private lemma blockAt_valid_and_blocked (hc : PerronChecks) {w r : ℕ} {a : CellColouring w r}
    {x0 : Fin w} {ds : List Dir} (hcoords : armPathCoords a = some (x0, ds))
    {t : ℕ} {p : Fin 30}
    (ht : t + 10 ≤ ds.length) (hf : firesList (patArr p) ((ds.drop t).take 10) = true) :
    (blockAt w r x0 ds t p).card = (patArr p).blk.length ∧
    ∃ u ∈ blockAt w r x0 ds t p, a u.1 u.2 = false := by
  rcases armPathCoords_spec hcoords with
    ⟨γ, harm, hminLen, hminKey, _, hds_eq, hγ_len, _, _, hwalk, _⟩
  have hpv := hc.pats_valid p
  simp only [checkPatValid, Bool.and_eq_true, decide_eq_true_eq] at hpv
  rcases hpv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL2, hLep⟩, hep10⟩, _⟩, hblk_nd⟩, _⟩, _⟩, hblk_box⟩,
    hdet_len⟩, hdet_head⟩, hdet_last⟩, hdet_adj⟩, hdet_box⟩, hdet_blk⟩, hdet_bet⟩, _⟩, _⟩
  rcases firesList_pat_slice (hc.pats_valid p) ht hf with ⟨_, _, _, ha_len, hslice⟩
  have ha_ds : t + (patArr p).ep - (patArr p).steps.length ≤ ds.length := by omega
  have ha_γ : t + (patArr p).ep - (patArr p).steps.length < γ.length := by omega
  have hpts_getD := pathZ_getD_eq (w := w) (r := r) (x0 := x0) (ds := ds) hwalk ha_γ
  set pat := patArr p
  set L := pat.steps.length
  set a_idx := t + pat.ep - L
  change t + pat.ep - L ≤ ds.length at ha_ds
  change t + pat.ep - L + L ≤ ds.length at ha_len
  change t + pat.ep - L < γ.length at ha_γ
  have hsub_seg := walkZ_subseg_vToZ hwalk hγ_len (a := a_idx) (len := L) ha_ds
  rw [hslice] at hsub_seg
  have hseg_val : ∀ z ∈ walkZ (0, 0) pat.steps,
      ∃ u : Vertex, validV w r u ∧
        vToZ u = (z.1 + (vToZ (γ[a_idx]'ha_γ)).1, z.2 + (vToZ (γ[a_idx]'ha_γ)).2) := by
    intro z hz
    have hz' : (z.1 + (vToZ (γ[a_idx]'ha_γ)).1, z.2 + (vToZ (γ[a_idx]'ha_γ)).2) ∈
        ((γ.drop a_idx).take (L + 1)).map vToZ := by
      rw [← hsub_seg, shiftPts, List.mem_map]
      exact ⟨z, hz, rfl⟩
    rw [List.mem_map] at hz'
    rcases hz' with ⟨u, hu, hu_eq⟩
    refine ⟨u, (harm.2.1 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))).1, hu_eq⟩
  have hinj_shift : Function.Injective (fun z : ℤ × ℤ =>
      (z.1 + (vToZ (γ[a_idx]'ha_γ)).1, z.2 + (vToZ (γ[a_idx]'ha_γ)).2)) := by
    intro u v h
    ext
    · have := congrArg Prod.fst h; dsimp at this; omega
    · have := congrArg Prod.snd h; dsimp at this; omega
  have hblk_val : ∀ z ∈ blockZ w r x0 ds t p, ∃ u : Vertex, validV w r u ∧ vToZ u = z := by
    intro z hz
    simp only [blockZ, hpts_getD, shiftPts, List.mem_map] at hz
    rcases hz with ⟨b, hb, rfl⟩
    have hbox := List.all_eq_true.mp hblk_box b hb
    have hbox' : inBBox (shiftPts (vToZ (γ[a_idx]'ha_γ)) (walkZ (0, 0) pat.steps))
        (b.1 + (vToZ (γ[a_idx]'ha_γ)).1, b.2 + (vToZ (γ[a_idx]'ha_γ)).2) = true := by
      rwa [inBBox_shift]
    have hbounds := validV_of_inBBox (pts := shiftPts (vToZ (γ[a_idx]'ha_γ)) (walkZ (0, 0) pat.steps))
      (fun q hq => by
        rw [shiftPts, List.mem_map] at hq
        rcases hq with ⟨w0, hw0, rfl⟩
        exact hseg_val w0 hw0)
      hbox'
    exact ⟨_, validV_toNat_eq hbounds⟩
  have hblkZ_nd : (blockZ w r x0 ds t p).Nodup := by
    simp only [blockZ, hpts_getD, shiftPts]
    exact List.nodup_map_iff hinj_shift |>.mpr hblk_nd
  have hcard : (blockAt w r x0 ds t p).card = (patArr p).blk.length := by
    rw [blockAt, zListToFinset_card_of_valid hblkZ_nd hblk_val]
    simp [blockZ, shiftPts]
  refine ⟨hcard, ?_⟩
  let δZ := shiftPts (vToZ (γ[a_idx]'ha_γ)) pat.detour
  have hdet_bounds : ∀ z ∈ δZ, 1 ≤ z.1 ∧ z.1 ≤ (w : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (2 * r + 2 : ℤ) := by
    intro z hz
    simp only [δZ, shiftPts, List.mem_map] at hz
    rcases hz with ⟨d0, hd0, rfl⟩
    have hbox := List.all_eq_true.mp hdet_box d0 hd0
    have hbox' : inBBox (shiftPts (vToZ (γ[a_idx]'ha_γ)) (walkZ (0, 0) pat.steps))
        (d0.1 + (vToZ (γ[a_idx]'ha_γ)).1, d0.2 + (vToZ (γ[a_idx]'ha_γ)).2) = true := by
      rwa [inBBox_shift]
    exact validV_of_inBBox (pts := shiftPts (vToZ (γ[a_idx]'ha_γ)) (walkZ (0, 0) pat.steps))
      (fun q hq => by
        rw [shiftPts, List.mem_map] at hq
        rcases hq with ⟨w0, hw0, rfl⟩
        exact hseg_val w0 hw0)
      hbox'
  let δ : List Vertex := δZ.map (fun z => (z.1.toNat, z.2.toNat))
  have hδ_map : δ.map vToZ = δZ := map_toNat_vToZ δZ hdet_bounds
  have hδ_val : ∀ u ∈ δ, validV w r u := by
    intro u hu
    simp only [δ, List.mem_map] at hu
    rcases hu with ⟨z, hz, rfl⟩
    exact (validV_toNat_eq (hdet_bounds z hz)).1
  have hδ_adj : isAdjList δ := by
    have hch_s : chainAdjZ δZ = true := by
      dsimp only [δZ]
      rw [chainAdjZ_shift]
      exact hdet_adj
    exact chainAdjZ_to_isAdjList hch_s hdet_bounds
  have hδ_head : δ.head? = some (γ[a_idx]'ha_γ) := by
    have hhm : δ.head?.map vToZ = δZ.head? := by rw [← List.head?_map, hδ_map]
    rw [show δZ.head? = some (vToZ (γ[a_idx]'ha_γ)) by
      simp [δZ, shiftPts, List.head?_map, hdet_head]] at hhm
    cases hh : δ.head? with
    | none => simp [hh] at hhm
    | some u => simp only [hh, Option.map_some, Option.some_inj] at hhm; rw [vToZ_inj hhm]
  have hbi_γ : a_idx + L < γ.length := by change t + pat.ep - L + L < γ.length; omega
  have hδ_last : δ.getLast? = some (γ[a_idx + L]'hbi_γ) := by
    have hhm : δ.getLast?.map vToZ = δZ.getLast? := by rw [← List.getLast?_map, hδ_map]
    have hpts_last : (walkZ (0, 0) pat.steps).getLast? =
        some ((walkZ (0, 0) pat.steps)[L]'(by rw [walkZ_length]; omega)) := by
      have hwne := walkZ_ne_nil (0, 0) pat.steps
      rw [List.getLast?_eq_some_getLast hwne, List.getLast_eq_getElem]
      congr 2; rw [walkZ_length]; simp [L]
    have hshift_last :
        (((walkZ (0, 0) pat.steps)[L]'(by rw [walkZ_length]; omega)).1 + (vToZ (γ[a_idx]'ha_γ)).1,
         ((walkZ (0, 0) pat.steps)[L]'(by rw [walkZ_length]; omega)).2 + (vToZ (γ[a_idx]'ha_γ)).2) =
        vToZ (γ[a_idx + L]'hbi_γ) := by
      have htmp := congrArg (fun l : List (ℤ × ℤ) => l[L]?) hsub_seg
      have hlen_l : L < (shiftPts (vToZ (γ[a_idx]'ha_γ)) (walkZ (0, 0) pat.steps)).length := by
        simp [shiftPts, walkZ_length, L]
      have hlen_r : L < (((γ.drop a_idx).take (L + 1)).map vToZ).length := by simp; omega
      rw [List.getElem?_eq_getElem hlen_l, List.getElem?_eq_getElem hlen_r, Option.some_inj] at htmp
      simpa [shiftPts, Nat.add_assoc] using htmp
    rw [show δZ.getLast? = some (vToZ (γ[a_idx + L]'hbi_γ)) by
      simp only [δZ, shiftPts, List.getLast?_map, hdet_last, hpts_last, Option.map_some]
      exact congrArg some hshift_last] at hhm
    cases hl : δ.getLast? with
    | none => simp [hl] at hhm
    | some u => simp only [hl, Option.map_some, Option.some_inj] at hhm; rw [vToZ_inj hhm]
  have hδ_better : δ.length < (a_idx + L) - a_idx + 1 ∨
      (δ.length = (a_idx + L) - a_idx + 1 ∧ listLtN δ ((γ.drop a_idx).take ((a_idx + L) - a_idx + 1))) := by
    have hlen_eq : (a_idx + L) - a_idx + 1 = L + 1 := by omega
    rw [hlen_eq]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdet_bet
    have hδlen : δ.length = pat.detour.length := by simp [δ, δZ, shiftPts]
    have hptslen : (walkZ (0, 0) pat.steps).length = L + 1 := walkZ_length _ _
    rcases hdet_bet with hlt | ⟨heq_len, hlex⟩
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      rw [← lexLtZ_vToZ, hδ_map, ← hsub_seg]
      dsimp only [δZ]
      rwa [lexLtZ_shift]
  have hai_lt : a_idx < a_idx + L := by change t + pat.ep - L < t + pat.ep - L + L; omega
  have hδ_len2 : 2 ≤ δ.length := by simp [δ, δZ, shiftPts]; omega
  have hnot_open := min_detour_blocked harm hminLen hminKey hai_lt hbi_γ
    hδ_len2 hδ_head hδ_last hδ_adj hδ_val hδ_better
  simp only [not_forall, Bool.not_eq_true] at hnot_open
  rcases hnot_open with ⟨u, hu_mem, hu_col⟩
  have hu_val : validV w r u := hδ_val u (List.mem_of_mem_tail (List.mem_of_mem_dropLast hu_mem))
  have huv : vToZ u ∈ δZ.tail.dropLast := by
    rw [← hδ_map]
    have hmap_td : (δ.map vToZ).tail.dropLast = (δ.tail.dropLast).map vToZ := by
      cases δ with
      | nil => simp
      | cons _ xs => simp [List.map_dropLast]
    rw [hmap_td]
    exact List.mem_map_of_mem hu_mem
  have huv' : vToZ u ∈ blockZ w r x0 ds t p := by
    have htd : δZ.tail.dropLast = shiftPts (vToZ (γ[a_idx]'ha_γ)) (pat.detour.tail.dropLast) := by
      simp [δZ, shiftPts, List.map_dropLast, List.map_tail]
    rw [htd, shiftPts, List.mem_map] at huv
    rcases huv with ⟨d0, hd0, hd0_eq⟩
    have hb_mem := List.all_eq_true.mp hdet_blk d0 hd0
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hb_mem
    simp only [blockZ, hpts_getD, shiftPts, List.mem_map]
    exact ⟨d0, hb_mem, hd0_eq⟩
  let uFin : Fin w × Fin (2 * r + 2) :=
    (⟨u.1 - 1, by rcases hu_val with ⟨_, h2, _⟩; omega⟩, ⟨u.2, hu_val.2.2⟩)
  refine ⟨uFin, ?_, ?_⟩
  · simp only [blockAt, zListToFinset, List.mem_toFinset, List.mem_filterMap]
    exact ⟨vToZ u, huv', toU?_vToZ hu_val⟩
  · have hcol_eq : colour a u.1 u.2 = a uFin.1 uFin.2 := by
      rcases hu_val with ⟨h1, h2, h3⟩
      have h0 : 0 < u.1 := by omega
      simp [colour, h0, h2, h3, uFin]
    rwa [← hcol_eq]



-- ============================================================
-- Section E: Coordinate Factorization & Per-Trajectory Fiber Bound
-- ============================================================

private noncomputable def bitCard {U : Type*} [Fintype U] [DecidableEq U] (P : (U → Bool) → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

private lemma bitCard_eq_card {U : Type*} [Fintype U] [DecidableEq U] (P : (U → Bool) → Prop)
    [DecidablePred P] : bitCard P = (Finset.univ.filter P).card := by
  simp only [bitCard]
  congr 1; ext f; simp

private lemma bitCard_mono {U : Type*} [Fintype U] [DecidableEq U] {P Q : (U → Bool) → Prop}
    (h : ∀ a, P a → Q a) : bitCard P ≤ bitCard Q := by
  classical
  simp only [bitCard]
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact h a ha

private lemma bitCard_split_coord {U : Type*} [Fintype U] [DecidableEq U]
    (u : U) (P : (U → Bool) → Prop)
    (hP : ∀ f : U → Bool, P (Function.update f u true) ↔ P f)
    (hP' : ∀ f : U → Bool, P (Function.update f u false) ↔ P f) :
    2 * bitCard (fun f => P f ∧ f u = true) = bitCard P := by
  classical
  let sT := Finset.univ.filter (fun f : U → Bool => P f ∧ f u = true)
  let sF := Finset.univ.filter (fun f : U → Bool => P f ∧ f u = false)
  have hdisj : Disjoint sT sF := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    simp only [sT, sF, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2
    simp at h2
  have hunion : sT ∪ sF = Finset.univ.filter P := by
    ext f
    simp only [sT, sF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfu : f u <;> simp
  have hbij : sT.card = sF.card := by
    apply Finset.card_bij (fun f _ => Function.update f u false)
    · intro f hf
      simp only [sT, sF, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact ⟨(hP' f).mpr hf.1, by simp⟩
    · intro f1 hf1 f2 hf2 heq
      simp only [sT, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      ext v
      by_cases hv : v = u
      · subst hv; rw [hf1.2, hf2.2]
      · have := congrFun heq v
        simpa [Function.update, hv] using this
    · intro g hg
      simp only [sT, sF, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      refine ⟨Function.update g u true, ⟨(hP g).mpr hg.1, by simp⟩, ?_⟩
      ext v
      by_cases hv : v = u
      · subst hv; simp [hg.2]
      · simp [Function.update, hv]
  rw [bitCard_eq_card, bitCard_eq_card]
  have hcard_union := Finset.card_union_of_disjoint hdisj
  rw [hunion, ← hbij] at hcard_union
  change (Finset.univ.filter P).card = sT.card + sT.card at hcard_union
  change 2 * sT.card = (Finset.univ.filter P).card
  omega

private lemma bitCard_all_true_of_outside {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (P : (U → Bool) → Prop)
    (hP : ∀ u ∈ S, ∀ (f : U → Bool) (b : Bool), P (Function.update f u b) ↔ P f) :
    2 ^ S.card * bitCard (fun f => P f ∧ ∀ u ∈ S, f u = true) = bitCard P := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul]
    congr 1; ext f; simp
  | @insert u S hu ih =>
    have hsplit : bitCard (fun f => P f ∧ ∀ v ∈ insert u S, f v = true) =
        bitCard (fun f => (P f ∧ ∀ v ∈ S, f v = true) ∧ f u = true) := by
      congr 1; ext f; simp only [Finset.mem_insert, forall_eq_or_imp]; tauto
    have hQ : ∀ (f : U → Bool) (b : Bool),
        (P (Function.update f u b) ∧ ∀ v ∈ S, (Function.update f u b) v = true) ↔
          (P f ∧ ∀ v ∈ S, f v = true) := by
      intro f b
      refine and_congr (hP u (Finset.mem_insert_self u S) f b) ?_
      constructor
      · intro h v hv
        have hne : v ≠ u := fun he => hu (he ▸ hv)
        simpa [Function.update, hne] using h v hv
      · intro h v hv
        have hne : v ≠ u := fun he => hu (he ▸ hv)
        simpa [Function.update, hne] using h v hv
    have hstep := bitCard_split_coord u (fun f => P f ∧ ∀ v ∈ S, f v = true)
      (fun f => hQ f true) (fun f => hQ f false)
    have ih' := ih P (fun v hv => hP v (Finset.mem_insert_of_mem hv))
    rw [Finset.card_insert_of_notMem hu, pow_succ, hsplit]
    rw [mul_assoc, hstep, ih']

private lemma bitCard_ex_false_prod {U : Type*} [Fintype U] [DecidableEq U] :
    ∀ (bs : List (Finset U)) (_hpw : bs.Pairwise Disjoint),
      (bs.map fun B => 2 ^ B.card).prod *
        bitCard (fun f => ∀ B ∈ bs, ∃ u ∈ B, f u = false) =
      (bs.map fun B => 2 ^ B.card - 1).prod * Fintype.card (U → Bool)
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, one_mul, List.not_mem_nil, false_implies,
      forall_const, bitCard]
    simp
  | B :: rest, hpw => by
    simp only [List.pairwise_cons] at hpw
    rcases hpw with ⟨hdisj, hpw_rest⟩
    let Q : (U → Bool) → Prop := fun f => ∀ R ∈ rest, ∃ u ∈ R, f u = false
    have hQ_inv : ∀ u ∈ B, ∀ (f : U → Bool) (b : Bool), Q (Function.update f u b) ↔ Q f := by
      intro u huB f b
      simp only [Q]
      constructor
      · intro h R hR
        rcases h R hR with ⟨v, hvR, hv_eq⟩
        have hne : v ≠ u := by
          intro heq
          subst heq
          exact Finset.disjoint_left.mp (hdisj R hR) huB hvR
        exact ⟨v, hvR, by simpa [Function.update, hne] using hv_eq⟩
      · intro h R hR
        rcases h R hR with ⟨v, hvR, hv_eq⟩
        have hne : v ≠ u := by
          intro heq
          subst heq
          exact Finset.disjoint_left.mp (hdisj R hR) huB hvR
        exact ⟨v, hvR, by simpa [Function.update, hne] using hv_eq⟩
    have hT := bitCard_all_true_of_outside B Q hQ_inv
    have hsum : bitCard (fun f => (∃ u ∈ B, f u = false) ∧ Q f) +
        bitCard (fun f => Q f ∧ ∀ u ∈ B, f u = true) = bitCard Q := by
      classical
      rw [bitCard_eq_card, bitCard_eq_card, bitCard_eq_card]
      let s1 := Finset.univ.filter (fun f : U → Bool => (∃ u ∈ B, f u = false) ∧ Q f)
      let s2 := Finset.univ.filter (fun f : U → Bool => Q f ∧ ∀ u ∈ B, f u = true)
      have hds : Disjoint s1 s2 := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
        rcases hf1.1 with ⟨u, huB, hfu⟩
        rw [hf2.2 u huB] at hfu
        simp at hfu
      have hun : s1 ∪ s2 = Finset.univ.filter Q := by
        ext f
        simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hall : ∀ u ∈ B, f u = true
          · exact Or.inr ⟨h, hall⟩
          · push Not at hall
            rcases hall with ⟨u, huB, hfu⟩
            exact Or.inl ⟨⟨u, huB, Bool.eq_false_iff.mpr hfu⟩, h⟩
      exact (Finset.card_union_of_disjoint hds).symm.trans (congrArg Finset.card hun)
    have hmul_step : 2 ^ B.card * bitCard (fun f => (∃ u ∈ B, f u = false) ∧ Q f) =
        (2 ^ B.card - 1) * bitCard Q := by
      have h1pos : 1 ≤ 2 ^ B.card := Nat.one_le_two_pow
      zify [h1pos] at hT hsum ⊢
      nlinarith
    have ih := bitCard_ex_false_prod rest hpw_rest
    have hmem_eq : bitCard (fun f => ∀ B1 ∈ B :: rest, ∃ u ∈ B1, f u = false) =
        bitCard (fun f => (∃ u ∈ B, f u = false) ∧ Q f) := by
      congr 1; ext f; simp [Q]
    simp only [List.map_cons, List.prod_cons, hmem_eq]
    calc (2 ^ B.card * (rest.map fun x => 2 ^ x.card).prod) *
          bitCard (fun f => (∃ u ∈ B, f u = false) ∧ Q f)
        = (rest.map fun x => 2 ^ x.card).prod *
            (2 ^ B.card * bitCard (fun f => (∃ u ∈ B, f u = false) ∧ Q f)) := by ring
      _ = (rest.map fun x => 2 ^ x.card).prod * ((2 ^ B.card - 1) * bitCard Q) := by rw [hmul_step]
      _ = (2 ^ B.card - 1) * ((rest.map fun x => 2 ^ x.card).prod * bitCard Q) := by ring
      _ = (2 ^ B.card - 1) * ((rest.map fun x => 2 ^ x.card - 1).prod * Fintype.card (U → Bool)) := by
          rw [ih]
      _ = ((2 ^ B.card - 1) * (rest.map fun x => 2 ^ x.card - 1).prod) * Fintype.card (U → Bool) := by
          ring

private lemma bitCard_OB_bound {U : Type*} [Fintype U] [DecidableEq U]
    (O : Finset U) (bs : List (Finset U)) (hpw : bs.Pairwise Disjoint) :
    (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B ∈ bs, ∃ u ∈ B, f u = false)) : ℝ) ≤
      (Fintype.card (U → Bool) : ℝ) * (1 / 2 : ℝ) ^ O.card *
        (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := by
  let bs' := bs.map (fun B => B \ O)
  have hpw' : bs'.Pairwise Disjoint := by
    simp only [bs', List.pairwise_map]
    refine hpw.imp (fun {A B} h => ?_)
    exact h.mono Finset.sdiff_subset Finset.sdiff_subset
  have hle_bits : bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B ∈ bs, ∃ u ∈ B, f u = false)) ≤
      bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) := by
    apply bitCard_mono
    rintro f ⟨hO, hB⟩
    refine ⟨hO, ?_⟩
    intro B' hB'
    simp only [bs', List.mem_map] at hB'
    rcases hB' with ⟨B, hBm, rfl⟩
    rcases hB B hBm with ⟨u, huB, hfu⟩
    refine ⟨u, Finset.mem_sdiff.mpr ⟨huB, ?_⟩, hfu⟩
    intro huO
    rw [hO u huO] at hfu
    simp at hfu
  have hQ_inv : ∀ u ∈ O, ∀ (f : U → Bool) (b : Bool),
      (∀ B' ∈ bs', ∃ v ∈ B', (Function.update f u b) v = false) ↔
        (∀ B' ∈ bs', ∃ v ∈ B', f v = false) := by
    intro u huO f b
    constructor <;> intro h B' hB'
    · rcases h B' hB' with ⟨v, hvB', hv_eq⟩
      have hvnotO : v ∉ O := by
        simp only [bs', List.mem_map] at hB'
        rcases hB' with ⟨B, _, rfl⟩
        exact (Finset.mem_sdiff.mp hvB').2
      have hne : v ≠ u := fun heq => hvnotO (heq ▸ huO)
      exact ⟨v, hvB', by simpa [Function.update, hne] using hv_eq⟩
    · rcases h B' hB' with ⟨v, hvB', hv_eq⟩
      have hvnotO : v ∉ O := by
        simp only [bs', List.mem_map] at hB'
        rcases hB' with ⟨B, _, rfl⟩
        exact (Finset.mem_sdiff.mp hvB').2
      have hne : v ≠ u := fun heq => hvnotO (heq ▸ huO)
      exact ⟨v, hvB', by simpa [Function.update, hne] using hv_eq⟩
  have hO_eq := bitCard_all_true_of_outside O (fun f => ∀ B' ∈ bs', ∃ u ∈ B', f u = false) hQ_inv
  have hO_comm : bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) =
      bitCard (fun f : U → Bool => (∀ B' ∈ bs', ∃ u ∈ B', f u = false) ∧ (∀ u ∈ O, f u = true)) := by
    congr 1; ext f; rw [and_comm]
  rw [← hO_comm] at hO_eq
  have hbs_eq := bitCard_ex_false_prod bs' hpw'
  have hnat_eq : 2 ^ O.card * (bs'.map fun B => 2 ^ B.card).prod *
      bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) =
      (bs'.map fun B => 2 ^ B.card - 1).prod * Fintype.card (U → Bool) := by
    calc 2 ^ O.card * (bs'.map fun B => 2 ^ B.card).prod *
          bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false))
        = (bs'.map fun B => 2 ^ B.card).prod *
            (2 ^ O.card * bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false))) := by ring
      _ = (bs'.map fun B => 2 ^ B.card).prod * bitCard (fun f => ∀ B' ∈ bs', ∃ u ∈ B', f u = false) := by rw [hO_eq]
      _ = (bs'.map fun B => 2 ^ B.card - 1).prod * Fintype.card (U → Bool) := hbs_eq
  have h_one_mono : ∀ {a b : ℕ}, a ≤ b →
      ((2 ^ a - 1 : ℕ) : ℝ) / (2 ^ a : ℝ) ≤ ((2 ^ b - 1 : ℕ) : ℝ) / (2 ^ b : ℝ) := by
    intro a b hab
    have ha : (1 : ℕ) ≤ 2 ^ a := Nat.one_le_two_pow
    have hb : (1 : ℕ) ≤ 2 ^ b := Nat.one_le_two_pow
    rw [Nat.cast_sub ha, Nat.cast_sub hb]
    push_cast
    have h2ab : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) hab
    have hpa : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    have hpb : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    rw [sub_div, div_self hpa.ne', sub_div, div_self hpb.ne']
    linarith [one_div_le_one_div_of_le hpa h2ab]
  have hprod_le : (bs'.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod ≤
      (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := by
    clear hO_eq hO_comm hbs_eq hnat_eq hle_bits hQ_inv hpw hpw'
    induction bs with
    | nil => simp [bs']
    | cons B rest ih =>
      simp only [bs', List.map_cons, List.prod_cons] at ih ⊢
      apply mul_le_mul (h_one_mono (Finset.card_le_card Finset.sdiff_subset)) ih
      · apply List.prod_nonneg
        intro x hx
        simp only [List.mem_map] at hx
        rcases hx with ⟨_, _, rfl⟩
        positivity
      · positivity
  have hden_pos : ∀ l : List (Finset U), 0 < (((l.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ) := by
    intro l
    have hN : 0 < (l.map fun B => (2 ^ B.card : ℕ)).prod := by
      induction l with
      | nil => simp
      | cons B rest ih => simp only [List.map_cons, List.prod_cons]; positivity
    exact_mod_cast hN
  have hratio : (((bs'.map fun B => (2 ^ B.card - 1 : ℕ)).prod : ℕ) : ℝ) /
      (((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ) =
      (bs'.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := by
    clear hO_eq hO_comm hbs_eq hnat_eq hle_bits hQ_inv hpw hpw' hprod_le
    induction bs' with
    | nil => simp
    | cons B rest ih =>
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      rw [← ih, div_mul_div_comm]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hle_real : (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B ∈ bs, ∃ u ∈ B, f u = false)) : ℝ) ≤
      (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) := by
    exact_mod_cast hle_bits
  have hnat_real : (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) =
      (Fintype.card (U → Bool) : ℝ) * (1 / 2 : ℝ) ^ O.card *
        ((((bs'.map fun B => (2 ^ B.card - 1 : ℕ)).prod : ℕ) : ℝ) /
          (((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ)) := by
    have hcast : (2 : ℝ) ^ O.card * (((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ) *
        (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) =
        (((bs'.map fun B => (2 ^ B.card - 1 : ℕ)).prod : ℕ) : ℝ) * (Fintype.card (U → Bool) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (Nat.cast (R := ℝ)) hnat_eq
    have hp1 : (0 : ℝ) < (2 : ℝ) ^ O.card := by positivity
    have hp2 := hden_pos bs'
    have hscaled := congrArg (fun x : ℝ =>
      x * ((2 : ℝ) ^ O.card)⁻¹ * ((((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ))⁻¹) hcast
    have hL : ((2 : ℝ) ^ O.card * (((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ) *
        (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ)) *
        ((2 : ℝ) ^ O.card)⁻¹ * ((((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ))⁻¹ =
        (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) := by
      calc _ = ((2 : ℝ) ^ O.card * ((2 : ℝ) ^ O.card)⁻¹) *
            ((((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ) *
              ((((bs'.map fun B => (2 ^ B.card : ℕ)).prod : ℕ) : ℝ))⁻¹) *
            (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) := by ring
        _ = 1 * 1 * _ := by rw [mul_inv_cancel₀ hp1.ne', mul_inv_cancel₀ hp2.ne']
        _ = _ := by ring
    rw [hL] at hscaled
    rw [hscaled, one_div, inv_pow, div_eq_mul_inv]
    ring
  rw [hratio] at hnat_real
  calc (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B ∈ bs, ∃ u ∈ B, f u = false)) : ℝ)
      ≤ (bitCard (fun f : U → Bool => (∀ u ∈ O, f u = true) ∧ (∀ B' ∈ bs', ∃ u ∈ B', f u = false)) : ℝ) := hle_real
    _ = (Fintype.card (U → Bool) : ℝ) * (1 / 2 : ℝ) ^ O.card *
          (bs'.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := hnat_real
    _ ≤ (Fintype.card (U → Bool) : ℝ) * (1 / 2 : ℝ) ^ O.card *
          (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := by
        apply mul_le_mul_of_nonneg_left hprod_le
        positivity

private noncomputable def patFactor (pat : Pat) : ℝ :=
  ((2 ^ pat.blk.length - 1 : ℕ) : ℝ) / (2 ^ pat.blk.length : ℝ)

private noncomputable def edgeFactor (ext : List Dir) : ℝ :=
  let p := edgeNumDenList ext
  (p.1 : ℝ) / (p.2 : ℝ)

private lemma edgeFactor_nonneg (ext : List Dir) : 0 ≤ edgeFactor ext := by
  simp only [edgeFactor]
  positivity

private lemma foldl_stepPatList_prod (ext : List Dir) :
    ∀ (l : List Pat) (acc : ℕ × ℕ), 0 < acc.2 →
      0 < (l.foldl (stepPatList ext) acc).2 ∧
      ((l.foldl (stepPatList ext) acc).1 : ℝ) / ((l.foldl (stepPatList ext) acc).2 : ℝ) =
        ((acc.1 : ℝ) / (acc.2 : ℝ)) *
          ((l.filter (fun pat => firesList pat ext)).map patFactor).prod
  | [], acc, hacc => by simp [hacc]
  | pat :: rest, acc, hacc => by
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hfire : firesList pat ext = true
    · have hstep : stepPatList ext acc pat =
          (acc.1 * (2 ^ pat.blk.length - 1), acc.2 * 2 ^ pat.blk.length) := by
        simp [stepPatList, hfire]
      rw [hstep]
      have hpos2 : 0 < acc.2 * 2 ^ pat.blk.length := by positivity
      have ih := foldl_stepPatList_prod ext rest (acc.1 * (2 ^ pat.blk.length - 1), acc.2 * 2 ^ pat.blk.length) hpos2
      refine ⟨ih.1, ?_⟩
      simp only [hfire, ↓reduceIte, List.map_cons, List.prod_cons]
      rw [ih.2, patFactor]
      push_cast
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ pat.blk.length := by positivity
      have ha2pos : (0 : ℝ) < (acc.2 : ℝ) := by exact_mod_cast hacc
      field_simp [h2pos.ne', ha2pos.ne']
    · have hstep : stepPatList ext acc pat = acc := by simp [stepPatList, hfire]
      rw [hstep]
      have ih := foldl_stepPatList_prod ext rest acc hacc
      simpa [hfire] using ih

private lemma edgeFactor_eq_prod (ext : List Dir) :
    edgeFactor ext =
      (1 / 2 : ℝ) * (((List.finRange 30).filter (fun p => firesList (patArr p) ext)).map
        (fun p => patFactor (patArr p))).prod := by
  have h := foldl_stepPatList_prod ext patList (1, 2) (by omega)
  have heq : edgeFactor ext = ((patList.foldl (stepPatList ext) (1, 2)).1 : ℝ) /
      ((patList.foldl (stepPatList ext) (1, 2)).2 : ℝ) := rfl
  rw [heq, h.2]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  congr 2
  rw [patList_eq_map_finRange, List.filter_map, List.map_map]
  rfl

private def firingPairs (ds : List Dir) : List (ℕ × Fin 30) :=
  (List.range (ds.length - 9)).flatMap
    (fun t => ((List.finRange 30).filter (fun p => firesList (patArr p) ((ds.drop t).take 10))).map
      (fun p => (t, p)))

private lemma list_nodup_flatMap_pair {α β : Type*} (l : List α) (g : α → List β)
    (hl : l.Nodup) (hg : ∀ a, (g a).Nodup) :
    (l.flatMap (fun a => (g a).map (fun b => (a, b)))).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hl.2, ?_⟩
    · exact (hg a).map (fun b1 b2 h => by simpa using congrArg Prod.snd h)
    · intro x hx y hy hxy
      simp only [List.mem_map, List.mem_flatMap] at hx hy
      rcases hx with ⟨b1, _, rfl⟩
      rcases hy with ⟨a2, ha2, b2, _, rfl⟩
      have := congrArg Prod.fst hxy
      dsimp at this
      rw [← this] at ha2
      exact hl.1 ha2

private lemma firingPairs_nodup (ds : List Dir) : (firingPairs ds).Nodup := by
  apply list_nodup_flatMap_pair
  · exact List.nodup_range
  · intro t; exact List.Nodup.filter _ (List.nodup_finRange 30)

private lemma list_prod_flatMap_map {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).prod = (l.map fun a => ((g a).map f).prod).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]

private lemma finset_prod_range_eq_list_map (n : ℕ) (f : ℕ → ℝ) :
    (Finset.range n).prod f = ((List.range n).map f).prod := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ih]

private lemma half_pow_mul_list_prod (l : List ℕ) (g : ℕ → ℝ) :
    (1 / 2 : ℝ) ^ l.length * (l.map g).prod = (l.map fun t => (1 / 2 : ℝ) * g t).prod := by
  induction l with
  | nil => simp
  | cons t rest ih =>
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ rest.length * (g t * (rest.map g).prod)
        = ((1 / 2 : ℝ) * g t) * ((1 / 2 : ℝ) ^ rest.length * (rest.map g).prod) := by ring
      _ = ((1 / 2 : ℝ) * g t) * (rest.map fun x => (1 / 2 : ℝ) * g x).prod := by rw [ih]

private lemma fiber_card_bound (hc : PerronChecks) (w r : ℕ) (x0 : Fin w) (ds : List Dir)
    (hds9 : 9 ≤ ds.length) :
    ((Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).card : ℝ) ≤
      (Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 *
        (Finset.range (ds.length - 9)).prod (fun t => edgeFactor ((ds.drop t).take 10)) := by
  by_cases hne : (Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).Nonempty
  · rcases hne with ⟨a0, ha0⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha0
    rcases armPathCoords_spec ha0 with ⟨γ0, harm0, _, _, hnd0, _, hlen0, _, _, hwalk0, _⟩
    let O := pathFinset w r x0 ds
    let bs := (firingPairs ds).map (fun tp => blockAt w r x0 ds tp.1 tp.2)
    have hpath_nd : (pathZ w r x0 ds).Nodup := by
      rw [pathZ, hwalk0]
      exact hnd0.map vToZ_inj
    have hpath_val : ∀ z ∈ pathZ w r x0 ds, ∃ u : Vertex, validV w r u ∧ vToZ u = z := by
      intro z hz
      rw [pathZ, hwalk0, List.mem_map] at hz
      rcases hz with ⟨u, hu, rfl⟩
      exact ⟨u, (harm0.2.1 u hu).1, rfl⟩
    have hO_card : O.card = ds.length + 1 := by
      dsimp only [O]
      rw [pathFinset, zListToFinset_card_of_valid hpath_nd hpath_val, pathZ, walkZ_length]
    have hpw : bs.Pairwise Disjoint := by
      dsimp only [bs]
      rw [List.pairwise_map]
      have himp : ∀ {l : List (ℕ × Fin 30)}, l.Nodup → (∀ x ∈ l, x.1 + 9 < ds.length ∧
          firesList (patArr x.2) ((ds.drop x.1).take 10) = true) →
          l.Pairwise (fun tp1 tp2 => Disjoint (blockAt w r x0 ds tp1.1 tp1.2) (blockAt w r x0 ds tp2.1 tp2.2)) := by
        intro l hnd hok
        induction l with
        | nil => simp
        | cons a rest ih =>
          simp only [List.nodup_cons, List.pairwise_cons] at hnd ⊢
          refine ⟨fun b hb => ?_, ih hnd.2 (fun x hx => hok x (List.mem_cons_of_mem _ hx))⟩
          have ha := hok a (List.mem_cons_self ..)
          have hbm := hok b (List.mem_cons_of_mem _ hb)
          have hne : a ≠ b := fun he => hnd.1 (he ▸ hb)
          exact blockAt_disjoint hc ha0 ha.1 hbm.1 ha.2 hbm.2 hne
      refine himp (firingPairs_nodup ds) (fun x hx => ?_)
      simp only [firingPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hx
      rcases hx with ⟨t, ht, p, ⟨_, hf⟩, rfl⟩
      exact ⟨by omega, hf⟩
    let equivU : CellColouring w r ≃ (Fin w × Fin (2 * r + 2) → Bool) :=
      { toFun := fun a u => a u.1 u.2
        invFun := fun f x y => f (x, y)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_fintype : Fintype.card (CellColouring w r) =
        Fintype.card (Fin w × Fin (2 * r + 2) → Bool) := Fintype.card_congr equivU
    let P_U : (Fin w × Fin (2 * r + 2) → Bool) → Prop :=
      fun f => (∀ u ∈ O, f u = true) ∧ (∀ B ∈ bs, ∃ u ∈ B, f u = false)
    have hsub : Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds)) ⊆
        Finset.univ.filter (fun a : CellColouring w r => P_U (equivU a)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rcases armPathCoords_spec ha with ⟨γ, harm, _, _, _, _, _, _, _, hwalk, _⟩
      refine ⟨?_, ?_⟩
      · intro u hu
        simp only [O, pathFinset, zListToFinset, List.mem_toFinset, List.mem_filterMap] at hu
        rcases hu with ⟨z, hz, htu⟩
        rw [pathZ, hwalk, List.mem_map] at hz
        rcases hz with ⟨v, hv, rfl⟩
        have hv_open := harm.2.1 v hv
        have heqv := toU?_vToZ hv_open.1
        rw [heqv, Option.some_inj] at htu
        subst htu
        rcases hv_open.1 with ⟨h1, h2, h3⟩
        have hcol := hv_open.2
        have h0 : 0 < v.1 := by omega
        simpa [equivU, colour, h0, h2, h3] using hcol
      · intro B hB
        simp only [bs, List.mem_map, firingPairs, List.mem_flatMap, List.mem_range,
          List.mem_filter] at hB
        rcases hB with ⟨tp, ⟨t, htr, p, ⟨_, hfp⟩, rfl⟩, rfl⟩
        rcases (blockAt_valid_and_blocked hc ha (by omega) hfp).2 with ⟨u, huB, hua⟩
        exact ⟨u, huB, hua⟩
    have hcard_le : (Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).card ≤
        bitCard P_U := by
      calc (Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).card
          ≤ (Finset.univ.filter (fun a : CellColouring w r => P_U (equivU a))).card := Finset.card_le_card hsub
        _ = bitCard P_U := by
            classical
            apply Finset.card_bij (fun a _ => equivU a)
            · intro a ha; simpa using ha
            · intro a1 _ a2 _ h; exact equivU.injective h
            · intro f hf
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
              exact ⟨equivU.symm f, by simpa using hf, by simp⟩
    have hOB := bitCard_OB_bound O bs hpw
    have hbs_prod : (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod =
        ((List.range (ds.length - 9)).map fun t =>
          (((List.finRange 30).filter (fun p => firesList (patArr p) ((ds.drop t).take 10))).map
            (fun p => patFactor (patArr p))).prod).prod := by
      simp only [bs, firingPairs, List.map_map]
      rw [list_prod_flatMap_map]
      congr 1
      apply List.map_congr_left
      intro t htr
      rw [List.mem_range] at htr
      rw [List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro p hp
      rw [List.mem_filter] at hp
      simp only [Function.comp_apply, patFactor]
      have hbc := (blockAt_valid_and_blocked hc ha0 (by omega) hp.2).1
      rw [hbc]
    have hpow_split : (1 / 2 : ℝ) ^ O.card = (1 / 2 : ℝ) ^ 10 * (1 / 2 : ℝ) ^ (ds.length - 9) := by
      rw [hO_card, show ds.length + 1 = 10 + (ds.length - 9) by omega, pow_add]
    have hcomb_prod : (1 / 2 : ℝ) ^ (ds.length - 9) *
        (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod =
        (Finset.range (ds.length - 9)).prod (fun t => edgeFactor ((ds.drop t).take 10)) := by
      rw [hbs_prod, finset_prod_range_eq_list_map]
      have hhl := half_pow_mul_list_prod (List.range (ds.length - 9)) (fun t =>
        (((List.finRange 30).filter (fun p => firesList (patArr p) ((ds.drop t).take 10))).map
          (fun p => patFactor (patArr p))).prod)
      rw [List.length_range] at hhl
      rw [hhl]
      congr 1
      apply List.map_congr_left
      intro t _
      exact (edgeFactor_eq_prod _).symm
    have hcard_le_real : ((Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).card : ℝ) ≤
        (bitCard P_U : ℝ) := by exact_mod_cast hcard_le
    calc ((Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, ds))).card : ℝ)
        ≤ (bitCard P_U : ℝ) := hcard_le_real
      _ ≤ (Fintype.card (Fin w × Fin (2 * r + 2) → Bool) : ℝ) * (1 / 2 : ℝ) ^ O.card *
            (bs.map fun B => ((2 ^ B.card - 1 : ℕ) : ℝ) / (2 ^ B.card : ℝ)).prod := hOB
      _ = (Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 *
            (Finset.range (ds.length - 9)).prod (fun t => edgeFactor ((ds.drop t).take 10)) := by
          rw [hcard_fintype, hpow_split, ← hcomb_prod]
          ring
  · simp only [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    have hp : (0 : ℝ) ≤ (Finset.range (ds.length - 9)).prod (fun t => edgeFactor ((ds.drop t).take 10)) := by
      apply Finset.prod_nonneg
      intro t _
      exact edgeFactor_nonneg _
    positivity

-- ============================================================
-- Section F: Perron Induction & Global H3 Exponential Bound
-- ============================================================

private def toDir : Fin 4 → Dir
  | ⟨0, _⟩ => .E
  | ⟨1, _⟩ => .W
  | ⟨2, _⟩ => .N
  | _ => .S

private def ofDir : Dir → Fin 4
  | .E => 0
  | .W => 1
  | .N => 2
  | .S => 3

private lemma toDir_ofDir (d : Dir) : toDir (ofDir d) = d := by
  cases d <;> rfl

private lemma sum_fin4_eq_dir_all (F : Dir → ℝ) :
    (∑ i : Fin 4, F (toDir i)) = (Dir.all.map F).sum := by
  rw [Fin.sum_univ_four, show toDir 0 = .E from rfl, show toDir 1 = .W from rfl,
    show toDir 2 = .N from rfl, show toDir 3 = .S from rfl]
  simp only [Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private lemma isChordlessPts_cons_tl {p : ℤ × ℤ} {pts : List (ℤ × ℤ)}
    (h : isChordlessPts (p :: pts) = true) : isChordlessPts pts = true := by
  cases pts with
  | nil => rfl
  | cons q tl =>
    simp only [isChordlessPts, Bool.and_eq_true] at h
    exact h.2

private lemma isChordless_tail {ds : List Dir} (h : isChordless ds = true) :
    isChordless ds.tail = true := by
  cases ds with
  | nil => rfl
  | cons d rest =>
    simp only [isChordless, List.tail_cons] at h ⊢
    rw [walkZ] at h
    have hshift := walkZ_shift (stepZ (0, 0) d) (0, 0) rest
    simp only [zero_add] at hshift
    rw [hshift] at h
    have h1 := isChordlessPts_cons_tl h
    rwa [isChordlessPts_shift] at h1

private lemma perron_real_step (hc : PerronChecks) {s : List Dir}
    (hs9 : s.length = 9) (hchord : isChordless s = true) :
    (500 : ℝ) ≤ (vVal s : ℝ) ∧ (vVal s : ℝ) ≤ 7000 ∧
    (Dir.all.map fun d =>
      if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (vVal ((s ++ [d]).tail) : ℝ)
      else 0).sum ≤ (999 / 1000 : ℝ) * (vVal s : ℝ) := by
  rcases perron_any_bound hc hs9 hchord with ⟨hlo, hhi, hdvd, hnat⟩
  refine ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, ?_⟩
  have hcast : (1000 : ℝ) * ((Dir.all.map fun d =>
      if isChordless (s ++ [d]) then
        ((edgeNumDenList (s ++ [d])).2 |> fun q => ((32 / q) * (edgeNumDenList (s ++ [d])).1)) *
          vVal ((s ++ [d]).tail)
      else 0).sum : ℕ) ≤ 999 * 32 * (vVal s : ℝ) := by
    exact_mod_cast hnat
  have hterm : ∀ d : Dir,
      (((if isChordless (s ++ [d]) then
        ((edgeNumDenList (s ++ [d])).2 |> fun q => ((32 / q) * (edgeNumDenList (s ++ [d])).1)) *
          vVal ((s ++ [d]).tail)
      else 0) : ℕ) : ℝ) =
      32 * (if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (vVal ((s ++ [d]).tail) : ℝ) else 0) := by
    intro d
    by_cases hch : isChordless (s ++ [d]) = true
    · simp only [hch, ↓reduceIte]
      rcases hdvd d hch with ⟨hqdvd, hqpos⟩
      have hmul32 : ((32 / (edgeNumDenList (s ++ [d])).2 : ℕ) : ℝ) * ((edgeNumDenList (s ++ [d])).2 : ℝ) = 32 := by
        exact_mod_cast Nat.div_mul_cancel hqdvd
      have hqposR : (0 : ℝ) < ((edgeNumDenList (s ++ [d])).2 : ℝ) := by exact_mod_cast hqpos
      simp only [edgeFactor]
      push_cast
      calc ((32 / (edgeNumDenList (s ++ [d])).2 : ℕ) : ℝ) * ((edgeNumDenList (s ++ [d])).1 : ℝ) *
            (vVal (s ++ [d]).tail : ℝ)
          = ((32 / (edgeNumDenList (s ++ [d])).2 : ℕ) : ℝ) * ((edgeNumDenList (s ++ [d])).2 : ℝ) *
              (((edgeNumDenList (s ++ [d])).1 : ℝ) / ((edgeNumDenList (s ++ [d])).2 : ℝ)) *
              (vVal (s ++ [d]).tail : ℝ) := by field_simp [hqposR.ne']
        _ = 32 * (((edgeNumDenList (s ++ [d])).1 : ℝ) / ((edgeNumDenList (s ++ [d])).2 : ℝ) *
              (vVal (s ++ [d]).tail : ℝ)) := by rw [hmul32]; ring
    · simp [hch]
  have hsum_cast : ((Dir.all.map fun d =>
      if isChordless (s ++ [d]) then
        ((edgeNumDenList (s ++ [d])).2 |> fun q => ((32 / q) * (edgeNumDenList (s ++ [d])).1)) *
          vVal ((s ++ [d]).tail)
      else 0).sum : ℝ) =
      32 * (Dir.all.map fun d =>
        if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (vVal ((s ++ [d]).tail) : ℝ) else 0).sum := by
    simp only [Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add]
    rw [hterm .E, hterm .W, hterm .N, hterm .S]
    ring
  rw [hsum_cast] at hcast
  linarith

private noncomputable def W_tail : List Dir → ℕ → ℝ
  | _, 0 => 1
  | s, m + 1 =>
    (Dir.all.map fun d =>
      if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * W_tail (s ++ [d]).tail m else 0).sum

private lemma W_tail_bound (hc : PerronChecks) :
    ∀ (m : ℕ) (s : List Dir), s.length = 9 → isChordless s = true →
      500 * W_tail s m ≤ (999 / 1000 : ℝ) ^ m * (vVal s : ℝ)
  | 0, s, hs9, hchord => by
    have hp := perron_real_step hc hs9 hchord
    simp only [W_tail, pow_zero, one_mul, mul_one]
    exact hp.1
  | m + 1, s, hs9, hchord => by
    have hp := perron_real_step hc hs9 hchord
    have hstep_le : ∀ d : Dir,
        (if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (500 * W_tail (s ++ [d]).tail m) else 0) ≤
        (999 / 1000 : ℝ) ^ m *
          (if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (vVal (s ++ [d]).tail : ℝ) else 0) := by
      intro d
      by_cases hch : isChordless (s ++ [d]) = true
      · simp only [hch, ↓reduceIte]
        have htl9 : (s ++ [d]).tail.length = 9 := by simp [hs9]
        have htlch : isChordless (s ++ [d]).tail = true := isChordless_tail hch
        have ih := W_tail_bound hc m (s ++ [d]).tail htl9 htlch
        have hef := edgeFactor_nonneg (s ++ [d])
        nlinarith [mul_le_mul_of_nonneg_left ih hef]
      · simp [hch]
    have hsum : 500 * W_tail s (m + 1) ≤
        (999 / 1000 : ℝ) ^ m * (Dir.all.map fun d =>
          if isChordless (s ++ [d]) then edgeFactor (s ++ [d]) * (vVal (s ++ [d]).tail : ℝ) else 0).sum := by
      simp only [W_tail, Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have eE := hstep_le .E
      have eW := hstep_le .W
      have eN := hstep_le .N
      have eS := hstep_le .S
      simp only [Dir.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at *
      have hfactor : ∀ b : Bool, ∀ a c : ℝ,
          500 * (if b = true then a * c else 0) = if b = true then a * (500 * c) else 0 := by
        intro b a c; cases b <;> simp; ring
      have hlhs : 500 * ((if isChordless (s ++ [Dir.E]) = true then edgeFactor (s ++ [Dir.E]) * W_tail (s ++ [Dir.E]).tail m else 0) +
          ((if isChordless (s ++ [Dir.W]) = true then edgeFactor (s ++ [Dir.W]) * W_tail (s ++ [Dir.W]).tail m else 0) +
          ((if isChordless (s ++ [Dir.N]) = true then edgeFactor (s ++ [Dir.N]) * W_tail (s ++ [Dir.N]).tail m else 0) +
          (if isChordless (s ++ [Dir.S]) = true then edgeFactor (s ++ [Dir.S]) * W_tail (s ++ [Dir.S]).tail m else 0)))) =
          (if isChordless (s ++ [Dir.E]) = true then edgeFactor (s ++ [Dir.E]) * (500 * W_tail (s ++ [Dir.E]).tail m) else 0) +
          ((if isChordless (s ++ [Dir.W]) = true then edgeFactor (s ++ [Dir.W]) * (500 * W_tail (s ++ [Dir.W]).tail m) else 0) +
          ((if isChordless (s ++ [Dir.N]) = true then edgeFactor (s ++ [Dir.N]) * (500 * W_tail (s ++ [Dir.N]).tail m) else 0) +
          (if isChordless (s ++ [Dir.S]) = true then edgeFactor (s ++ [Dir.S]) * (500 * W_tail (s ++ [Dir.S]).tail m) else 0))) := by
        rw [mul_add, mul_add, mul_add, hfactor, hfactor, hfactor, hfactor]
      rw [hlhs]
      linarith [eE, eW, eN, eS]
    have hp_mul := mul_le_mul_of_nonneg_left hp.2.2 (by positivity : (0 : ℝ) ≤ (999 / 1000 : ℝ) ^ m)
    rw [pow_succ']
    linarith

private lemma W_tail_le_14 (hc : PerronChecks) (m : ℕ) (s : List Dir)
    (hs9 : s.length = 9) (hchord : isChordless s = true) :
    W_tail s m ≤ 14 * (999 / 1000 : ℝ) ^ m := by
  have hb := W_tail_bound hc m s hs9 hchord
  have hhi := (perron_real_step hc hs9 hchord).2.1
  have hnonneg : (0 : ℝ) ≤ (999 / 1000 : ℝ) ^ m := by positivity
  nlinarith

private def finSuccEquiv4 (m : ℕ) : (Fin (m + 1) → Fin 4) ≃ Fin 4 × (Fin m → Fin 4) where
  toFun f := (f 0, fun i => f i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv f := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  right_inv x := Prod.ext rfl (by ext i; simp)

private lemma prod_range_succ_zero (m : ℕ) (g : ℕ → ℝ) :
    (Finset.range (m + 1)).prod g = g 0 * (Finset.range m).prod (fun k => g (k + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_range_succ (fun j => g (j + 1)) k]
    ring

private lemma sum_chordless_tail :
    ∀ (m : ℕ) (s : List Dir), s.length = 9 →
      ∑ f : Fin m → Fin 4,
        (if isChordless (s ++ List.ofFn (fun i => toDir (f i))) then
          (Finset.range m).prod (fun t => edgeFactor (((s ++ List.ofFn (fun i => toDir (f i))).drop t).take 10))
         else 0) ≤ W_tail s m
  | 0, s, _ => by
    simp only [W_tail, Fintype.sum_unique, List.ofFn_zero, List.append_nil]
    split_ifs <;> norm_num
  | m + 1, s, hs9 => by
    rw [Fintype.sum_equiv (finSuccEquiv4 m) _
      (fun x =>
        let ds := s ++ toDir x.1 :: List.ofFn (fun i => toDir (x.2 i))
        if isChordless ds then
          (Finset.range (m + 1)).prod (fun t => edgeFactor ((ds.drop t).take 10))
        else 0)
      (fun f => by
        simp only [finSuccEquiv4, Equiv.coe_fn_mk]
        have hof : List.ofFn (fun i => toDir (f i)) = toDir (f 0) :: List.ofFn (fun i => toDir (f i.succ)) :=
          List.ofFn_succ
        rw [hof]; rfl)]
    rw [Fintype.sum_prod_type]
    have hsplit_inner : ∀ (d0 : Fin 4),
        (∑ g : Fin m → Fin 4,
          if isChordless (s ++ toDir d0 :: List.ofFn (fun i => toDir (g i))) = true then
            (Finset.range (m + 1)).prod (fun t =>
              edgeFactor (((s ++ toDir d0 :: List.ofFn (fun i => toDir (g i))).drop t).take 10))
          else 0) ≤
        if isChordless (s ++ [toDir d0]) then
          edgeFactor (s ++ [toDir d0]) * W_tail (s ++ [toDir d0]).tail m
        else 0 := by
      intro d0
      set d := toDir d0
      have hterm_le : ∀ (g : Fin m → Fin 4),
          (if isChordless (s ++ d :: List.ofFn (fun i => toDir (g i))) = true then
            (Finset.range (m + 1)).prod (fun t =>
              edgeFactor (((s ++ d :: List.ofFn (fun i => toDir (g i))).drop t).take 10))
           else 0) ≤
          if isChordless (s ++ [d]) then
            edgeFactor (s ++ [d]) *
              (if isChordless ((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))) = true then
                (Finset.range m).prod (fun k =>
                  edgeFactor ((((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))).drop k).take 10))
               else 0)
          else 0 := by
        intro g
        by_cases hfull : isChordless (s ++ d :: List.ofFn (fun i => toDir (g i))) = true
        · have hpre : isChordless (s ++ [d]) = true := by
            have h1 := isChordless_take hfull 10
            have htake10 : (s ++ d :: List.ofFn (fun i => toDir (g i))).take 10 = s ++ [d] := by
              rw [show s ++ d :: List.ofFn (fun i => toDir (g i)) = (s ++ [d]) ++ List.ofFn (fun i => toDir (g i)) by simp,
                List.take_left' (by simp [hs9])]
            rwa [htake10] at h1
          have htl_eq : (s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i)) =
              (s ++ d :: List.ofFn (fun i => toDir (g i))).tail := by
            cases s with
            | nil => simp at hs9
            | cons x xs => simp
          have htl : isChordless ((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))) = true := by
            rw [htl_eq]
            exact isChordless_tail hfull
          simp only [hfull, hpre, htl, ↓reduceIte]
          rw [prod_range_succ_zero]
          have h0 : ((s ++ d :: List.ofFn (fun i => toDir (g i))).drop 0).take 10 = s ++ [d] := by
            simp only [List.drop_zero]
            rw [show s ++ d :: List.ofFn (fun i => toDir (g i)) = (s ++ [d]) ++ List.ofFn (fun i => toDir (g i)) by simp,
              List.take_left' (by simp [hs9])]
          have hrest : ∀ k, ((s ++ d :: List.ofFn (fun i => toDir (g i))).drop (k + 1)).take 10 =
              (((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))).drop k).take 10 := by
            intro k
            rw [htl_eq, ← List.drop_one, List.drop_drop, Nat.add_comm 1 k]
          rw [h0]
          apply le_of_eq
          congr 1
          apply Finset.prod_congr rfl
          intro k _
          rw [hrest k]
        · simp only [hfull, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · apply mul_nonneg (edgeFactor_nonneg _)
            apply Finset.prod_nonneg
            intro k _
            exact edgeFactor_nonneg _
          · simp
          · exact le_rfl
      calc (∑ g : Fin m → Fin 4,
            if isChordless (s ++ d :: List.ofFn (fun i => toDir (g i))) = true then
              (Finset.range (m + 1)).prod (fun t =>
                edgeFactor (((s ++ d :: List.ofFn (fun i => toDir (g i))).drop t).take 10))
            else 0)
          ≤ ∑ g : Fin m → Fin 4,
              if isChordless (s ++ [d]) then
                edgeFactor (s ++ [d]) *
                  (if isChordless ((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))) = true then
                    (Finset.range m).prod (fun k =>
                      edgeFactor ((((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))).drop k).take 10))
                   else 0)
              else 0 := Finset.sum_le_sum (fun g _ => hterm_le g)
        _ = if isChordless (s ++ [d]) then
              edgeFactor (s ++ [d]) * (∑ g : Fin m → Fin 4,
                if isChordless ((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))) = true then
                  (Finset.range m).prod (fun k =>
                    edgeFactor ((((s ++ [d]).tail ++ List.ofFn (fun i => toDir (g i))).drop k).take 10))
                else 0)
            else 0 := by
              by_cases hch : isChordless (s ++ [d]) = true
              · simp [hch, Finset.mul_sum]
              · simp [hch]
        _ ≤ if isChordless (s ++ [d]) then
              edgeFactor (s ++ [d]) * W_tail (s ++ [d]).tail m
            else 0 := by
              by_cases hch : isChordless (s ++ [d]) = true
              · simp only [hch, ↓reduceIte]
                apply mul_le_mul_of_nonneg_left _ (edgeFactor_nonneg _)
                exact sum_chordless_tail m (s ++ [d]).tail (by simp [hs9])
              · simp [hch]
    have hsum4 : (∑ d0 : Fin 4, ∑ g : Fin m → Fin 4,
        if isChordless (s ++ toDir d0 :: List.ofFn (fun i => toDir (g i))) = true then
          (Finset.range (m + 1)).prod (fun t =>
            edgeFactor (((s ++ toDir d0 :: List.ofFn (fun i => toDir (g i))).drop t).take 10))
        else 0) ≤
        ∑ d0 : Fin 4,
          if isChordless (s ++ [toDir d0]) then
            edgeFactor (s ++ [toDir d0]) * W_tail (s ++ [toDir d0]).tail m
          else 0 := Finset.sum_le_sum (fun d0 _ => hsplit_inner d0)
    rw [W_tail, ← sum_fin4_eq_dir_all]
    exact hsum4

private def appendFinEquiv (a b : ℕ) : (Fin a → Fin 4) × (Fin b → Fin 4) ≃ (Fin (a + b) → Fin 4) where
  toFun x i :=
    if h : i.1 < a then x.1 ⟨i.1, h⟩
    else x.2 ⟨i.1 - a, by omega⟩
  invFun f := (fun i => f ⟨i.1, by omega⟩, fun j => f ⟨a + j.1, by omega⟩)
  left_inv x := by
    ext i
    · simp
    · simp
  right_inv f := by
    funext i
    dsimp
    split_ifs with h
    · rfl
    · apply congrArg f; apply Fin.ext; dsimp; omega

private lemma ofFn_appendFinEquiv (a b : ℕ) (f1 : Fin a → Fin 4) (f2 : Fin b → Fin 4) :
    List.ofFn (fun i => toDir (appendFinEquiv a b (f1, f2) i)) =
      List.ofFn (fun i => toDir (f1 i)) ++ List.ofFn (fun i => toDir (f2 i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, appendFinEquiv, Equiv.coe_fn_mk]
    split_ifs with h
    · rw [List.getElem_append_left (by simp [h])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp

private lemma armTrue_card_fixed_len (hc : PerronChecks) (w r : ℕ) (x0 : Fin w) (L : ℕ) (hL9 : 9 ≤ L) :
    ∑ f : Fin L → Fin 4,
      (if isChordless (List.ofFn (fun i => toDir (f i))) then
        ((Finset.univ.filter (fun a : CellColouring w r =>
          armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card : ℝ)
       else 0) ≤
      (Fintype.card (CellColouring w r) : ℝ) * 3584 * (999 / 1000 : ℝ) ^ (L - 9) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = 9 + m := ⟨L - 9, by omega⟩
  simp only [Nat.add_sub_cancel_left]
  rw [Fintype.sum_equiv (appendFinEquiv 9 m).symm _
    (fun x : (Fin 9 → Fin 4) × (Fin m → Fin 4) =>
      let s := List.ofFn (fun i => toDir (x.1 i))
      let tail := List.ofFn (fun i => toDir (x.2 i))
      if isChordless (s ++ tail) then
        ((Finset.univ.filter (fun a : CellColouring w r => armPathCoords a = some (x0, s ++ tail))).card : ℝ)
      else 0)
    (fun f => by
      dsimp only
      simp only [appendFinEquiv, Equiv.coe_fn_symm_mk]
      have heq_f : List.ofFn (fun i => toDir (f i)) =
          List.ofFn (fun i : Fin 9 => toDir (f ⟨i.1, by have := i.isLt; omega⟩)) ++
          List.ofFn (fun j : Fin m => toDir (f ⟨9 + j.1, by have := j.isLt; omega⟩)) := by
        rw [← ofFn_appendFinEquiv]
        congr 1; funext i
        dsimp [appendFinEquiv]
        split_ifs with h
        · rfl
        · exact congrArg (fun k => toDir (f k)) (Fin.ext (by dsimp; omega))
      rw [heq_f]; rfl)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ f9 : Fin 9 → Fin 4,
      (∑ fm : Fin m → Fin 4,
        if isChordless (List.ofFn (fun i => toDir (f9 i)) ++ List.ofFn (fun i => toDir (fm i))) then
          ((Finset.univ.filter (fun a : CellColouring w r =>
            armPathCoords a = some (x0, List.ofFn (fun i => toDir (f9 i)) ++
              List.ofFn (fun i => toDir (fm i))))).card : ℝ)
        else 0) ≤
      (Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 * (14 * (999 / 1000 : ℝ) ^ m) := by
    intro f9
    set s := List.ofFn (fun i => toDir (f9 i))
    have hs9 : s.length = 9 := by simp [s]
    by_cases hch_s : isChordless s = true
    · have hterm : ∀ fm : Fin m → Fin 4,
          (if isChordless (s ++ List.ofFn (fun i => toDir (fm i))) then
            ((Finset.univ.filter (fun a : CellColouring w r =>
              armPathCoords a = some (x0, s ++ List.ofFn (fun i => toDir (fm i))))).card : ℝ)
           else 0) ≤
          ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10) *
            (if isChordless (s ++ List.ofFn (fun i => toDir (fm i))) then
              (Finset.range m).prod (fun t =>
                edgeFactor (((s ++ List.ofFn (fun i => toDir (fm i))).drop t).take 10))
             else 0) := by
        intro fm
        by_cases hch : isChordless (s ++ List.ofFn (fun i => toDir (fm i))) = true
        · simp only [hch, ↓reduceIte]
          have hfib := fiber_card_bound hc w r x0 (s ++ List.ofFn (fun i => toDir (fm i))) (by simp [s])
          simpa [s, hs9, mul_assoc] using hfib
        · simp [hch]
      calc (∑ fm : Fin m → Fin 4,
            if isChordless (s ++ List.ofFn (fun i => toDir (fm i))) then
              ((Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, s ++ List.ofFn (fun i => toDir (fm i))))).card : ℝ)
            else 0)
          ≤ ∑ fm : Fin m → Fin 4,
              ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10) *
                (if isChordless (s ++ List.ofFn (fun i => toDir (fm i))) then
                  (Finset.range m).prod (fun t =>
                    edgeFactor (((s ++ List.ofFn (fun i => toDir (fm i))).drop t).take 10))
                 else 0) := Finset.sum_le_sum (fun fm _ => hterm fm)
        _ = ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10) *
              (∑ fm : Fin m → Fin 4,
                if isChordless (s ++ List.ofFn (fun i => toDir (fm i))) then
                  (Finset.range m).prod (fun t =>
                    edgeFactor (((s ++ List.ofFn (fun i => toDir (fm i))).drop t).take 10))
                 else 0) := by rw [← Finset.mul_sum]
        _ ≤ ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10) * W_tail s m := by
            apply mul_le_mul_of_nonneg_left (sum_chordless_tail m s hs9) (by positivity)
        _ ≤ ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10) * (14 * (999 / 1000 : ℝ) ^ m) := by
            apply mul_le_mul_of_nonneg_left (W_tail_le_14 hc m s hs9 hch_s) (by positivity)
        _ = (Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 * (14 * (999 / 1000 : ℝ) ^ m) := by
            ring
    · have hzero : ∀ fm : Fin m → Fin 4,
          isChordless (s ++ List.ofFn (fun i => toDir (fm i))) = false := by
        intro fm
        apply Bool.eq_false_iff.mpr
        intro htr
        have h1 := isChordless_take htr 9
        rw [List.take_left' hs9] at h1
        exact hch_s h1
      simp only [hzero, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
      positivity
  have houter : (∑ x : Fin 9 → Fin 4, ∑ y : Fin m → Fin 4,
        if isChordless (List.ofFn (fun i => toDir (x i)) ++ List.ofFn (fun i => toDir (y i))) = true then
          ((Finset.univ.filter (fun a : CellColouring w r =>
            armPathCoords a = some (x0, List.ofFn (fun i => toDir (x i)) ++
              List.ofFn (fun i => toDir (y i))))).card : ℝ)
        else 0) ≤
      (4 : ℝ) ^ 9 * ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 *
        (14 * (999 / 1000 : ℝ) ^ m)) := by
    calc _ ≤ ∑ _f9 : Fin 9 → Fin 4,
          ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 * (14 * (999 / 1000 : ℝ) ^ m)) :=
            Finset.sum_le_sum (fun f9 _ => hinner f9)
      _ = ((Fintype.card (Fin 9 → Fin 4) : ℕ) : ℝ) *
          ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 * (14 * (999 / 1000 : ℝ) ^ m)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (4 : ℝ) ^ 9 * ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 *
          (14 * (999 / 1000 : ℝ) ^ m)) := by
            congr 1
            simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  calc (∑ x : Fin 9 → Fin 4, ∑ y : Fin m → Fin 4,
        if isChordless (List.ofFn (fun i => toDir (x i)) ++ List.ofFn (fun i => toDir (y i))) = true then
          ((Finset.univ.filter (fun a : CellColouring w r =>
            armPathCoords a = some (x0, List.ofFn (fun i => toDir (x i)) ++
              List.ofFn (fun i => toDir (y i))))).card : ℝ)
        else 0)
      ≤ (4 : ℝ) ^ 9 * ((Fintype.card (CellColouring w r) : ℝ) * (1 / 2 : ℝ) ^ 10 *
          (14 * (999 / 1000 : ℝ) ^ m)) := houter
    _ = (Fintype.card (CellColouring w r) : ℝ) * 3584 * (999 / 1000 : ℝ) ^ m := by ring

private lemma geom_999_bound (n : ℕ) :
    ∑ k ∈ Finset.range n, (999 / 1000 : ℝ) ^ k ≤ 1000 := by
  have heq : ∀ k : ℕ, ∑ j ∈ Finset.range k, (999 / 1000 : ℝ) ^ j = 1000 * (1 - (999 / 1000 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq n]
  have hnonneg : (0 : ℝ) ≤ (999 / 1000 : ℝ) ^ n := by positivity
  linarith

private lemma armTrue_card_bound (hc : PerronChecks) (w r : ℕ) (_hw : 1 ≤ w) (hr : 9 ≤ r) :
    (countEvent (@armTrue w r) : ℝ) ≤
      (Fintype.card (CellColouring w r) : ℝ) * (7168000 * (w : ℝ) * (999 / 1000 : ℝ) ^ r) := by
  classical
  have hcover : Finset.univ.filter (@armTrue w r) ⊆
      Finset.univ.biUnion fun x0 : Fin w =>
        (Finset.Ico r (w * (2 * r + 2))).biUnion fun L =>
          Finset.univ.biUnion fun f : Fin L → Fin 4 =>
            Finset.univ.filter (fun a : CellColouring w r =>
              armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i)))) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases armPathCoords_some_of_armTrue ha with ⟨x0, ds, hcoords⟩
    rcases armPathCoords_spec hcoords with ⟨_, _, _, _, _, _, _, hr_le, h_lt, _, _⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_Ico, Finset.mem_filter, true_and]
    refine ⟨x0, ds.length, ⟨hr_le, h_lt⟩, fun i => ofDir ds[i.1], ?_⟩
    have hof : List.ofFn (fun i : Fin ds.length => toDir (ofDir ds[i.1])) = ds := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [toDir_ofDir]
    rwa [hof]
  have hcard_all : (Finset.univ.filter (@armTrue w r)).card ≤
      ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
        ∑ f : Fin L → Fin 4,
          (if isChordless (List.ofFn (fun i => toDir (f i))) then
            (Finset.univ.filter (fun a : CellColouring w r =>
              armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card
           else 0) := by
    calc (Finset.univ.filter (@armTrue w r)).card
        ≤ _ := Finset.card_le_card hcover
      _ ≤ ∑ x0 : Fin w, ((Finset.Ico r (w * (2 * r + 2))).biUnion fun L =>
            Finset.univ.biUnion fun f : Fin L → Fin 4 =>
              Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card := Finset.card_biUnion_le
      _ ≤ ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
            (Finset.univ.biUnion fun f : Fin L → Fin 4 =>
              Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
            ∑ f : Fin L → Fin 4,
              (Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card :=
          Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
      _ = ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
            ∑ f : Fin L → Fin 4,
              if isChordless (List.ofFn (fun i => toDir (f i))) then
                (Finset.univ.filter (fun a : CellColouring w r =>
                  armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card
              else 0 := by
          congr 1; funext x0
          congr 1; funext L
          congr 1; funext f
          by_cases hch : isChordless (List.ofFn (fun i => toDir (f i))) = true
          · simp [hch]
          · simp only [hch, Bool.false_eq_true, ↓reduceIte]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a _ hcoords
            rcases armPathCoords_spec hcoords with ⟨γ, harm, _, _, _, hds_eq, _, _, _, _, hchord⟩
            have hch' := isChordless_subseg_of_chordless harm.2.2.1 harm.1 hchord 0 (stepsOf γ).length (Nat.zero_le _)
            simp only [List.drop_zero, List.take_length, hds_eq] at hch'
            rw [hch'] at hch
            simp at hch
  have hcast_all : (countEvent (@armTrue w r) : ℝ) ≤
      ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
        ∑ f : Fin L → Fin 4,
          (if isChordless (List.ofFn (fun i => toDir (f i))) then
            ((Finset.univ.filter (fun a : CellColouring w r =>
              armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card : ℝ)
           else 0) := by
    have h1 : (countEvent (@armTrue w r) : ℝ) = ((Finset.univ.filter (@armTrue w r)).card : ℝ) := by
      simp [countEvent]
    rw [h1]
    have hcR : ((Finset.univ.filter (@armTrue w r)).card : ℝ) ≤
        ((∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
          ∑ f : Fin L → Fin 4,
            (if isChordless (List.ofFn (fun i => toDir (f i))) then
              (Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card
             else 0) : ℕ) : ℝ) := by
      exact_mod_cast hcard_all
    simpa [Nat.cast_sum, apply_ite (Nat.cast (R := ℝ)), Nat.cast_zero] using hcR
  have hlen_sum : ∀ x0 : Fin w,
      (∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
        ∑ f : Fin L → Fin 4,
          if isChordless (List.ofFn (fun i => toDir (f i))) then
            ((Finset.univ.filter (fun a : CellColouring w r =>
              armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card : ℝ)
          else 0) ≤
      (Fintype.card (CellColouring w r) : ℝ) * (7168000 * (999 / 1000 : ℝ) ^ r) := by
    intro x0
    calc (∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
          ∑ f : Fin L → Fin 4,
            if isChordless (List.ofFn (fun i => toDir (f i))) then
              ((Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card : ℝ)
            else 0)
        ≤ ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
            ((Fintype.card (CellColouring w r) : ℝ) * 3584 * (999 / 1000 : ℝ) ^ (L - 9)) := by
            apply Finset.sum_le_sum
            intro L hL
            rw [Finset.mem_Ico] at hL
            exact armTrue_card_fixed_len hc w r x0 L (by omega)
      _ = ((Fintype.card (CellColouring w r) : ℝ) * 3584) *
            ∑ L ∈ Finset.Ico r (w * (2 * r + 2)), (999 / 1000 : ℝ) ^ (L - 9) := by
            simp only [mul_assoc, ← Finset.mul_sum]
      _ = ((Fintype.card (CellColouring w r) : ℝ) * 3584) *
            ∑ k ∈ Finset.range (w * (2 * r + 2) - r), (999 / 1000 : ℝ) ^ ((r + k) - 9) := by
            congr 1
            rw [Finset.sum_Ico_eq_sum_range]
      _ = ((Fintype.card (CellColouring w r) : ℝ) * 3584 * (999 / 1000 : ℝ) ^ (r - 9)) *
            ∑ k ∈ Finset.range (w * (2 * r + 2) - r), (999 / 1000 : ℝ) ^ k := by
            have hpow_k : ∀ k : ℕ, (999 / 1000 : ℝ) ^ ((r + k) - 9) =
                (999 / 1000 : ℝ) ^ (r - 9) * (999 / 1000 : ℝ) ^ k := by
              intro k
              rw [show (r + k) - 9 = (r - 9) + k by omega, pow_add]
            simp only [hpow_k, ← Finset.mul_sum]
            ring
      _ ≤ ((Fintype.card (CellColouring w r) : ℝ) * 3584 * (2 * (999 / 1000 : ℝ) ^ r)) * 1000 := by
            apply mul_le_mul _ (geom_999_bound _) (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h2pow9 : (1 : ℝ) ≤ 2 * (999 / 1000 : ℝ) ^ 9 := by norm_num
            calc (999 / 1000 : ℝ) ^ (r - 9)
                = (999 / 1000 : ℝ) ^ (r - 9) * 1 := (mul_one _).symm
              _ ≤ (999 / 1000 : ℝ) ^ (r - 9) * (2 * (999 / 1000 : ℝ) ^ 9) :=
                  mul_le_mul_of_nonneg_left h2pow9 (by positivity)
              _ = 2 * ((999 / 1000 : ℝ) ^ (r - 9) * (999 / 1000 : ℝ) ^ 9) := by ring
              _ = 2 * (999 / 1000 : ℝ) ^ r := by rw [← pow_add, show r - 9 + 9 = r by omega]
      _ = (Fintype.card (CellColouring w r) : ℝ) * (7168000 * (999 / 1000 : ℝ) ^ r) := by ring
  have houter := Finset.sum_le_sum (fun x0 (_ : x0 ∈ Finset.univ) => hlen_sum x0)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at houter
  calc (countEvent (@armTrue w r) : ℝ)
      ≤ ∑ x0 : Fin w, ∑ L ∈ Finset.Ico r (w * (2 * r + 2)),
          ∑ f : Fin L → Fin 4,
            if isChordless (List.ofFn (fun i => toDir (f i))) then
              ((Finset.univ.filter (fun a : CellColouring w r =>
                armPathCoords a = some (x0, List.ofFn (fun i => toDir (f i))))).card : ℝ)
            else 0 := hcast_all
    _ ≤ (w : ℝ) * ((Fintype.card (CellColouring w r) : ℝ) * (7168000 * (999 / 1000 : ℝ) ^ r)) := houter
    _ = (Fintype.card (CellColouring w r) : ℝ) * (7168000 * (w : ℝ) * (999 / 1000 : ℝ) ^ r) := by ring

private lemma arm_false_of_w_zero {r : ℕ} (a : CellColouring 0 r) : ¬ arm a := by
  rintro ⟨x, y, (⟨⟨_, hx, _⟩, _, _⟩ | ⟨⟨_, hx, _⟩, _, _⟩)⟩ <;> omega

private theorem solution_of_checks (hc : PerronChecks) :
    ∃ C : ℝ, 0 < C ∧ ∀ w r : ℕ,
      (countEvent (@arm w r) : ℝ) ≤
        (Fintype.card (CellColouring w r) : ℝ) * (C * (w : ℝ) * Real.exp (-(r : ℝ) / C)) := by
  refine ⟨20000000, by norm_num, fun w r => ?_⟩
  by_cases hw : w = 0
  · subst hw
    have hc0 : countEvent (@arm 0 r) = 0 := by
      classical
      rw [countEvent, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _
      exact arm_false_of_w_zero a
    simp [hc0]
  · have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hw
    have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
    by_cases hr : r < 9
    · have hc_le : (countEvent (@arm w r) : ℝ) ≤ (Fintype.card (CellColouring w r) : ℝ) := by
        classical
        exact_mod_cast Finset.card_filter_le (Finset.univ : Finset (CellColouring w r)) (@arm w r)
      have hrR : (r : ℝ) ≤ 8 := by exact_mod_cast (show r ≤ 8 by omega)
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(r : ℝ) / 20000000) := by
        have h1 : (1 / 2 : ℝ) ≤ (-1 / 2 : ℝ) + 1 := by norm_num
        have h2 : (-1 / 2 : ℝ) + 1 ≤ Real.exp (-1 / 2 : ℝ) := Real.add_one_le_exp (-1 / 2)
        have h3 : Real.exp (-1 / 2 : ℝ) ≤ Real.exp (-(r : ℝ) / 20000000) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hC_ge : (1 : ℝ) ≤ 20000000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000) := by
        calc (1 : ℝ) ≤ 10000000 * (w : ℝ) := by linarith
          _ = 20000000 * (w : ℝ) * (1 / 2 : ℝ) := by ring
          _ ≤ 20000000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000) := by
              apply mul_le_mul_of_nonneg_left hexp (by positivity)
      calc (countEvent (@arm w r) : ℝ)
          ≤ (Fintype.card (CellColouring w r) : ℝ) * 1 := by simpa using hc_le
        _ ≤ (Fintype.card (CellColouring w r) : ℝ) * (20000000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000)) :=
            mul_le_mul_of_nonneg_left hC_ge (by positivity)
    · have hr9 : 9 ≤ r := by omega
      have h2 := count_arm_le_two_armTrue w r
      have h2R : (countEvent (@arm w r) : ℝ) ≤ 2 * (countEvent (@armTrue w r) : ℝ) := by
        exact_mod_cast h2
      have hb := armTrue_card_bound hc w r hw1 hr9
      have hexp_step : (999 / 1000 : ℝ) ≤ Real.exp (-1 / 1000 : ℝ) := by
        have := Real.add_one_le_exp (-1 / 1000 : ℝ)
        linarith
      have hexp_r : (999 / 1000 : ℝ) ^ r ≤ Real.exp (-(r : ℝ) / 20000000) := by
        calc (999 / 1000 : ℝ) ^ r
            ≤ (Real.exp (-1 / 1000 : ℝ)) ^ r := pow_le_pow_left₀ (by norm_num) hexp_step r
          _ = Real.exp ((r : ℝ) * (-1 / 1000 : ℝ)) := (Real.exp_nat_mul (-1 / 1000 : ℝ) r).symm
          _ ≤ Real.exp (-(r : ℝ) / 20000000) :=
              Real.exp_le_exp.mpr (by
                have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
                linarith)
      calc (countEvent (@arm w r) : ℝ)
          ≤ 2 * (countEvent (@armTrue w r) : ℝ) := h2R
        _ ≤ 2 * ((Fintype.card (CellColouring w r) : ℝ) * (7168000 * (w : ℝ) * (999 / 1000 : ℝ) ^ r)) := by
            linarith
        _ = (Fintype.card (CellColouring w r) : ℝ) * (14336000 * (w : ℝ) * (999 / 1000 : ℝ) ^ r) := by ring
        _ ≤ (Fintype.card (CellColouring w r) : ℝ) * (20000000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc 14336000 * (w : ℝ) * (999 / 1000 : ℝ) ^ r
                ≤ 14336000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000) := by
                    apply mul_le_mul_of_nonneg_left hexp_r (by positivity)
              _ ≤ 20000000 * (w : ℝ) * Real.exp (-(r : ℝ) / 20000000) := by
                    have hwe : 0 ≤ (w : ℝ) * Real.exp (-(r : ℝ) / 20000000) := by positivity
                    linarith

private theorem t_pats_valid : ∀ p : Fin 30, checkPatValid (patArr p) = true := by
  decide +kernel

private theorem t_no_distant : ∀ p1 p2 : Fin 30, checkNoDistant (patArr p1) (patArr p2) = true := by
  decide +kernel

private theorem t_touching : ∀ p1 p2 : Fin 30, checkTouchingPair p1 p2 = true := by
  decide +kernel

private theorem perron_p3_0 : checkCanon 6 false 0 (13, 10) [(13, 10), (12, 10), (11, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_1 : checkCanon 6 true 2 (12, 11) [(12, 11), (12, 10), (11, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_2 : checkCanon 6 true 8 (12, 11) [(12, 11), (11, 11), (11, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_3 : checkCanon 6 true 10 (11, 12) [(11, 12), (11, 11), (11, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_4 : checkCanon 6 false 21 (7, 10) [(7, 10), (8, 10), (9, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_5 : checkCanon 6 true 22 (8, 11) [(8, 11), (8, 10), (9, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_6 : checkCanon 6 true 25 (8, 11) [(8, 11), (9, 11), (9, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_7 : checkCanon 6 true 26 (9, 12) [(9, 12), (9, 11), (9, 10), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_8 : checkCanon 6 true 32 (12, 11) [(12, 11), (11, 11), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_9 : checkCanon 6 true 34 (11, 12) [(11, 12), (11, 11), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_10 : checkCanon 6 true 37 (8, 11) [(8, 11), (9, 11), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_11 : checkCanon 6 true 38 (9, 12) [(9, 12), (9, 11), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_12 : checkCanon 6 true 40 (11, 12) [(11, 12), (10, 12), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_13 : checkCanon 6 true 41 (9, 12) [(9, 12), (10, 12), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3_14 : checkCanon 6 true 42 (10, 13) [(10, 13), (10, 12), (10, 11), (10, 10)] = true := by
  decide +kernel

private theorem perron_p3List :
    p3List.all (fun t => checkCanon 6 t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  simp only [p3List, List.all_cons, List.all_nil, Bool.and_true, perron_p3_0, perron_p3_1, perron_p3_2, perron_p3_3, perron_p3_4, perron_p3_5, perron_p3_6, perron_p3_7, perron_p3_8, perron_p3_9, perron_p3_10, perron_p3_11, perron_p3_12, perron_p3_13, perron_p3_14]

theorem solution : OMA.R_mo_463658_R1.H3 :=
  solution_of_checks ⟨t_pats_valid, t_no_distant, t_touching, perron_p3List⟩

end MO463658H3

theorem OMA.solution : OMA.R_mo_463658_R1.H3 := MO463658H3.solution
