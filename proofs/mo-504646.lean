import OMAStatements.S_mo_504646

-- Problem: Chromatic number of Davenport-Schinzel graphs
-- Upstream: formal-conjectures statements/mo-504646.lean:0 (declaration OMA.S_mo_504646.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo504646
open List BigOperators

-- The forbidden pattern is a sublist at five strictly increasing positions.
def q0 {α : Type*} (w : List α) : Prop :=
  ∀ a b, a ≠ b → ¬ [a,b,a,b,a] <+ w

theorem q0.sublist {α : Type*} {v w : List α} (h : q0 w) (hs : v <+ w) : q0 v :=
  fun a b hn hab => h a b hn (hab.trans hs)

-- An alternating sublist takes at most one entry from each constant run.
inductive Runs {α : Type*} : List α → List α → Prop
  | nil : Runs [] []
  | cons {x : α} {s l r : List α} (hs : ∀ y ∈ s, y = x) (hr : Runs l r) :
      Runs (s ++ l) (x :: r)

theorem Runs.append {α : Type*} {s t u v : List α} (h : Runs s t) (g : Runs u v) :
    Runs (s ++ u) (t ++ v) := by
  induction h with
  | nil => exact g
  | cons hs _ ih => simpa only [List.cons_append, List.append_assoc] using cons hs ih

theorem Runs.one {α : Type*} {x : α} {s : List α} (h : ∀ y ∈ s, y = x) :
    Runs s [x] := by simpa using cons h nil

theorem Runs.unrun {α : Type*} {w r p : List α} (h : Runs w r)
    (hc : p.IsChain (· ≠ ·)) (hp : p <+ w) : p <+ r := by
  induction h generalizing p with
  | nil => exact hp
  | @cons x s l r hs hr ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := List.sublist_append_iff.mp hp
    have hg := ih hc.right_of_append hb
    cases a with
    | nil => exact hg.cons _
    | cons z a =>
      have hz : z = x := hs z (ha.subset (by simp))
      subst z
      cases a with
      | nil => exact hg.cons_cons _
      | cons z a =>
        have hz : z = x := hs z (ha.subset (by simp))
        have hne : x ≠ z := (List.isChain_cons_cons.mp hc.left_of_append).1
        exact (hne hz.symm).elim

theorem Runs.free {α : Type*} {w r : List α} (h : Runs w r) (hf : q0 r) :
    q0 w := by
  intro a b hn hp
  apply hf a b hn
  exact h.unrun (by simp [hn, Ne.symm hn]) hp

theorem q1 {α : Type*} {w : List α} (h : w.length ≤ 4) : q0 w := by
  intro a b hn hab
  have := hab.length_le
  simp at this
  omega

def q2 {α : Type*} [DecidableEq α] (a b : α) (w : List α) :=
  w.filter fun x => decide (x = a ∨ x = b)

theorem q3 {α : Type*} [DecidableEq α] (w : List α) :
    q0 w ↔ ∀ a b, a ≠ b → q0 (q2 a b w) := by
  constructor
  · intro h a b hn
    exact h.sublist List.filter_sublist
  · intro h a b hn hs
    apply h a b hn a b hn
    have hh := hs.filter (fun x => decide (x = a ∨ x = b))
    simpa [q2] using hh

theorem q4 {α : Type*} [DecidableEq α] (a b : α) (v w : List α) :
    q2 a b (v ++ w) = q2 a b v ++ q2 a b w := by
  simp [q2]

theorem q5 {α : Type*} [DecidableEq α] {a b : α} {w : List α}
    (h : b ∉ w) : ∀ x ∈ q2 a b w, x = a := by
  intro x hx
  simp only [q2, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.2.resolve_right (fun he => h (he ▸ hx.1))

theorem q6 {α : Type*} [DecidableEq α] {a b : α} {w : List α}
    (h : a ∉ w) : ∀ x ∈ q2 a b w, x = b := by
  intro x hx
  simp only [q2, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.2.resolve_left (fun he => h (he ▸ hx.1))

theorem q0.map_on {α β : Type*} (f : α → β) {w : List α}
    (hf : Set.InjOn f {a | a ∈ w}) (h : q0 w) : q0 (w.map f) := by
  intro a b hn hs
  obtain ⟨xs, hxs, he⟩ := List.sublist_map_iff.mp hs
  have hl : xs.length = 5 := by
    have h := congrArg List.length he
    simpa [eq_comm] using h
  obtain ⟨x, xs₁, rfl, hl₁⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨y, xs₂, rfl, hl₂⟩ := List.length_eq_succ_iff.mp hl₁
  obtain ⟨z, xs₃, rfl, hl₃⟩ := List.length_eq_succ_iff.mp hl₂
  obtain ⟨u, xs₄, rfl, hl₄⟩ := List.length_eq_succ_iff.mp hl₃
  obtain ⟨v, xs₅, rfl, hl₅⟩ := List.length_eq_succ_iff.mp hl₄
  have hnul : xs₅ = [] := List.length_eq_zero_iff.mp hl₅
  subst xs₅
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
  obtain ⟨hx,hy,hz,hu,hv⟩ := he
  have ez : x = z := hf (hxs.subset (by simp)) (hxs.subset (by simp))
    (by exact hx.symm.trans hz)
  have ev : x = v := hf (hxs.subset (by simp)) (hxs.subset (by simp))
    (by exact hx.symm.trans hv)
  have eu : y = u := hf (hxs.subset (by simp)) (hxs.subset (by simp))
    (by exact hy.symm.trans hu)
  subst z
  subst v
  subst u
  exact h x y (fun e => hn (hx.trans (e ▸ hy.symm))) hxs

theorem q0.map {α β : Type*} (f : α → β) (hf : Function.Injective f) {w : List α}
    (h : q0 w) : q0 (w.map f) :=
  h.map_on f hf.injOn

theorem q7 {α : Type*} [DecidableEq α] (a b : α) (w : List α) :
    q2 a b w = w.filterMap (fun x => if x = a ∨ x = b then some x else none) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases he : x = a ∨ x = b <;> simp [q2, he, ← ih]

def q8 {α : Type*} {C : ℕ} (f : α → Fin C) (w : List α) : Prop :=
  ∀ p a b q, w = p ++ a :: b :: q → a ≠ b → f a ≠ f b

theorem q8.left {α : Type*} {C : ℕ} {f : α → Fin C} {v w : List α}
    (h : q8 f (v ++ w)) : q8 f v := by
  intro p a b q he hn
  exact h p a b (q ++ w) (by simp [he, List.append_assoc]) hn

theorem q8.right {α : Type*} {C : ℕ} {f : α → Fin C} {v w : List α}
    (h : q8 f (v ++ w)) : q8 f w := by
  intro p a b q he hn
  exact h (v ++ p) a b q (by simp [he, List.append_assoc]) hn

theorem q9 {α : Type*} (w : List α) (i j : Fin w.length) (h : i < j) :
    [w.get i, w.get j] <+ w := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let f : Fin 2 → Fin w.length := fun k => if k = 0 then i else j
  have hf : StrictMono f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [f]
  refine ⟨OrderEmbedding.ofStrictMono f hf, ?_⟩
  intro k
  fin_cases k <;> rfl

def q10 (C : ℕ) := (C + 1) * (C + 1)

-- A chunk with more symbols than colors rules out a fraction of the surviving colorings.
theorem q11 {α : Type*} {C : ℕ} [Fintype α] (b : List α)
    (hb : C < b.length) (hn : b.Nodup) (A : Finset (α → Fin C)) :
    ∃ w : List α, w <+ b ∧ ∃ B : Finset (α → Fin C), B ⊆ A ∧
      (∀ f ∈ A, q8 f w → f ∈ B) ∧ (q10 C + 1) * B.card ≤ q10 C * A.card := by
  classical
  let T := Fin (C+1) × Fin (C+1)
  let liftIdx : Fin (C+1) → Fin b.length := fun i => ⟨i, by have := i.isLt; omega⟩
  let symbol : Fin (C+1) → α := fun i => b.get (liftIdx i)
  have hinj : Function.Injective symbol := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin b.length => k.val) ((List.nodup_iff_injective_get.mp hn) h))
  have hc : ∀ f : α → Fin C, ∃ t : T, t.1 < t.2 ∧ f (symbol t.1) = f (symbol t.2) := by
    intro f
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (f ∘ symbol) (by simp)
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨(i,j), h, he⟩
    · exact ⟨(j,i), h, he.symm⟩
  choose pick hp he using hc
  let fiber : T → Finset (α → Fin C) := fun t => A.filter (fun f => pick f = t)
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image (Finset.univ : Finset T) (fun t => (fiber t).card)
    Finset.univ_nonempty
  have hsum : A.card ≤ q10 C * (fiber t).card := by
    calc
      A.card = ∑ u : T, (fiber u).card := by
        symm
        simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter A Finset.univ pick
      _ ≤ ∑ _u : T, (fiber t).card := Finset.sum_le_sum ht
      _ = _ := by simp [T, q10]
  by_cases ht' : t.1 < t.2
  · let w := [symbol t.1, symbol t.2]
    let B := A.filter (fun f => ¬ pick f = t)
    have hAB : (fiber t).card + B.card = A.card :=
      Finset.card_filter_add_card_filter_not _
    have hBA : B.card ≤ A.card := by omega
    refine ⟨w, q9 b _ _ ht', B, Finset.filter_subset _ _, ?_, ?_⟩
    · intro f hf h
      refine Finset.mem_filter.mpr ⟨hf, ?_⟩
      intro eq
      exact h [] _ _ [] rfl (fun heq => ht'.ne (hinj heq)) (eq ▸ he f)
    · have hm := Nat.mul_le_mul_left (q10 C) (le_of_eq hAB)
      rw [Nat.mul_add] at hm
      rw [Nat.add_mul, one_mul]
      omega
  · have hfiber : (fiber t).card = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      exact ht' ((Finset.mem_filter.mp hf).2 ▸ hp f)
    rw [hfiber, Nat.mul_zero] at hsum
    have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst A
    exact ⟨[], List.nil_sublist _, ∅, Finset.Subset.rfl, by simp, by simp⟩

theorem q12 {α : Type*} {C : ℕ} [Fintype α] (bs : List (List α))
    (hb : ∀ b ∈ bs, C < b.length ∧ b.Nodup) (A : Finset (α → Fin C)) :
    ∃ w : List α, w <+ bs.flatten ∧ ∃ B : Finset (α → Fin C), B ⊆ A ∧
      (∀ f ∈ A, q8 f w → f ∈ B) ∧
      (q10 C + bs.length) * B.card ≤ q10 C * A.card := by
  induction bs generalizing A with
  | nil => exact ⟨[], List.Sublist.refl _, A, Finset.Subset.rfl, by intro f hf _; exact hf, by simp⟩
  | cons b bs ih =>
    obtain ⟨w, hw, B, hBA, hB, hbc⟩ := q11 b (hb b (by simp)).1 (hb b (by simp)).2 A
    obtain ⟨v, hv, D, hDB, hD, hdc⟩ := ih (fun b' h => hb b' (List.mem_cons_of_mem _ h)) B
    refine ⟨w ++ v, hw.append hv, D, fun _ h => hBA (hDB h), ?_, ?_⟩
    · intro f hf hp
      exact hD f (hB f hf hp.left) hp.right
    · have hcard := Finset.card_le_card hDB
      rw [Nat.add_mul, one_mul] at hbc
      simp only [List.length_cons]
      rw [← Nat.add_assoc, Nat.add_mul, one_mul]
      omega

-- A batch of q10 chunks reduces the survivor count by at least half.
theorem q13 {α : Type*} {C : ℕ} [Fintype α] (bs : List (List (List α)))
    (hb : ∀ batch ∈ bs, batch.length = q10 C ∧
      ∀ b ∈ batch, C < b.length ∧ b.Nodup) (A : Finset (α → Fin C)) :
    ∃ w : List α, w <+ bs.flatten.flatten ∧ ∃ B : Finset (α → Fin C),
      (∀ f ∈ A, q8 f w → f ∈ B) ∧ 2 ^ bs.length * B.card ≤ A.card := by
  induction bs generalizing A with
  | nil => exact ⟨[], List.Sublist.refl _, A, by intro f hf _; exact hf, by simp⟩
  | cons b bs ih =>
    obtain ⟨hl, hn⟩ := hb b (by simp)
    obtain ⟨w, hw, B, _, hB, hbc⟩ := q12 b hn A
    obtain ⟨v, hv, D, hD, hdc⟩ := ih (fun b' h => hb b' (List.mem_cons_of_mem _ h)) B
    refine ⟨w ++ v, by simpa [List.flatten_append] using hw.append hv, D, ?_, ?_⟩
    · intro f hf hp
      exact hD f (hB f hf hp.left) hp.right
    · rw [hl, ← Nat.mul_two, Nat.mul_assoc] at hbc
      have hp : 0 < q10 C := by unfold q10; positivity
      have half := Nat.le_of_mul_le_mul_left hbc hp
      simp only [List.length_cons, pow_succ]
      simpa only [Nat.mul_right_comm] using
        (Nat.mul_le_mul_right 2 hdc).trans (by simpa [Nat.mul_comm] using half)

-- A marked block records first occurrences and is paired with its following regular block.
inductive Cell (α : Type)
  | plain (tail : List α)
  | marked (head tail : List α)

def Cell.words {α : Type} : Cell α → List (List α)
  | .plain ys => [ys]
  | .marked xs ys => [xs,ys]

def Cell.marks {α : Type} : Cell α → List α
  | .plain _ => []
  | .marked xs _ => xs

def Cell.markedCount {α : Type} : Cell α → ℕ
  | .plain _ => 0
  | .marked _ _ => 1

def Cell.tagged {α : Type} : Cell α → List (α × Bool)
  | .plain ys => ys.map fun y => (y,false)
  | .marked xs ys => (xs.map fun x => (x,true)) ++ ys.map fun y => (y,false)

def q14 {α : Type} (cs : List (Cell α)) := cs.flatMap Cell.words
def q15 {α : Type} (cs : List (Cell α)) := (q14 cs).flatten
def q16 {α : Type} (cs : List (Cell α)) := cs.flatMap Cell.marks
def q17 {α : Type} (cs : List (Cell α)) := (cs.map Cell.markedCount).sum

def q18 {α ζ : Type} (f : α × Bool → Option ζ) (cs : List (Cell α)) : List ζ :=
  (cs.flatMap Cell.tagged).filterMap f

def q19 {α : Type} [DecidableEq α] (x : α) (cs : List (Cell α)) : List Bool :=
  q18 (fun z => if z.1 = x then some z.2 else none) cs

theorem q20 {α : Type} (cs : List (Cell α)) :
    q15 cs = q18 (some ∘ Prod.fst) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [q15, q14, q18, Cell.tagged, Cell.words,
      List.map_flatMap, Function.comp_def] at ih ⊢ <;> rw [ih]

theorem q21 {α ζ : Type} (f : α → Option ζ) (cs : List (Cell α)) :
    (q15 cs).filterMap f = q18 (f ∘ Prod.fst) cs := by
  rw [q20]
  simp [q18]

theorem q22 {α ζ : Type} (f : α × Bool → Option ζ) (cs ds : List (Cell α)) :
    q18 f (cs ++ ds) = q18 f cs ++ q18 f ds := by
  simp [q18]

theorem q23 {α : Type} [DecidableEq α] (x : α) (cs ds : List (Cell α)) :
    q19 x (cs ++ ds) = q19 x cs ++ q19 x ds :=
  q22 _ _ _

def q24 {α β : Type} (k : ℕ) (y : β) : α ⊕ (ℕ × β) := Sum.inr (k,y)

-- Give a fresh copy one outer symbol per marked block. Its duplicate straddles the block boundary.
def q25 {α β : Type} (k : ℕ) : List α → List (Cell β) → List (Cell (α ⊕ (ℕ × β)))
  | _, [] => []
  | xs, .plain ys :: cs => .plain (ys.map (q24 k)) :: q25 k xs cs
  | [], .marked ys zs :: cs =>
      .marked (ys.map (q24 k)) (zs.map (q24 k)) :: q25 k [] cs
  | x :: xs, .marked ys zs :: cs =>
      .marked (ys.map (q24 k) ++ [Sum.inl x]) (Sum.inl x :: zs.map (q24 k)) ::
        q25 k xs cs

-- Replace each outer marked block by one fresh copy and retain its regular tail.
def q26 {α β : Type} (inner : List (Cell β)) :
    ℕ → List (Cell α) → List (Cell (α ⊕ (ℕ × β)))
  | _, [] => []
  | k, .plain ys :: cs => .plain (ys.map Sum.inl) :: q26 inner (k+1) cs
  | k, .marked xs ys :: cs =>
    q25 k xs inner ++ [.plain (ys.map Sum.inl)] ++ q26 inner (k+1) cs

theorem q27 {α β ζ : Type} (k : ℕ) (xs : List α) (cs : List (Cell β))
    (f : (α ⊕ (ℕ × β)) × Bool → Option ζ) (g : β × Bool → Option ζ)
    (hl : ∀ b t, f (q24 k b,t) = g (b,t))
    (hg : ∀ a t, f (Sum.inl a,t) = none) :
    q18 f (q25 k xs cs) = q18 g cs := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [q18] at ih
    cases c with
    | plain ys =>
      simp [q25, q18, Cell.tagged, List.filterMap_map, Function.comp_def, hl,
        ih]
    | marked ys zs =>
      cases xs <;> simp [q25, q18, Cell.tagged, List.filterMap_map, Function.comp_def,
        hl, hg, ih]

theorem q28 {α β ζ : Type} (k : ℕ) (xs : List α) (cs : List (Cell β))
    (f : (α ⊕ (ℕ × β)) × Bool → Option ζ) (hl : ∀ b t, f (q24 k b,t) = none)
    (hlen : xs.length = q17 cs) :
    q18 f (q25 k xs cs) = xs.flatMap
      (fun a => (f (Sum.inl a,true)).toList ++ (f (Sum.inl a,false)).toList) := by
  induction cs generalizing xs with
  | nil =>
    simp [q17] at hlen
    subst xs
    rfl
  | cons c cs ih =>
    simp only [q18] at ih
    cases c with
    | plain ys =>
      have hs : xs.length = q17 cs := by simpa [q17, Cell.markedCount] using hlen
      simp [q25, q18, Cell.tagged, List.filterMap_map, Function.comp_def, hl,
        ih xs hs]
    | marked ys zs =>
      cases xs with
      | nil => simp [q17, Cell.markedCount] at hlen; omega
      | cons x xs =>
        have hs : xs.length = q17 cs := by
          simp [q17, Cell.markedCount] at hlen ⊢
          omega
        cases hf : f (Sum.inl x,true) <;> cases hg : f (Sum.inl x,false) <;>
          simp [q25, q18, Cell.tagged, List.filterMap_map, Function.comp_def, hl,
            ih xs hs, List.append_assoc, hf, hg]

theorem q29 {α β : Type} {k : ℕ} {xs : List α} {cs : List (Cell β)}
    {x : α ⊕ (ℕ × β)} (h : x ∈ q15 (q25 k xs cs)) :
    (∃ a ∈ xs, x = Sum.inl a) ∨ ∃ b ∈ q15 cs, x = q24 k b := by
  induction cs generalizing xs with
  | nil => simp [q25, q15, q14] at h
  | cons c cs ih =>
    cases c with
    | plain ys =>
      simp only [q25, q15, q14, List.flatMap_cons, Cell.words, List.singleton_append,
        List.flatten_cons, List.mem_append, List.mem_map] at h ⊢
      obtain h|h := h
      · obtain ⟨b,hb,rfl⟩ := h
        exact Or.inr ⟨b, Or.inl hb, rfl⟩
      · exact (ih h).imp id (fun ⟨b,hb,he⟩ => ⟨b,Or.inr hb,he⟩)
    | marked ys zs =>
      cases xs with
      | nil =>
        simp only [q25, q15, q14, List.flatMap_cons, Cell.words, List.cons_append,
          List.nil_append, List.flatten_cons, List.mem_append, List.mem_map] at h ⊢
        obtain h|h|h := h
        · obtain ⟨b,hb,rfl⟩ := h
          exact Or.inr ⟨b,Or.inl hb,rfl⟩
        · obtain ⟨b,hb,rfl⟩ := h
          exact Or.inr ⟨b,Or.inr (Or.inl hb),rfl⟩
        · exact (ih h).imp id (fun ⟨b,hb,he⟩ => ⟨b,Or.inr (Or.inr hb),he⟩)
      | cons a xs =>
        simp only [q25, q15, q14, List.flatMap_cons, Cell.words, List.cons_append,
          List.nil_append, List.flatten_cons, List.mem_append, List.mem_map,
          List.mem_cons, List.mem_nil_iff, or_false] at h ⊢
        obtain (h|h)|h|h|h := h
        · obtain ⟨b,hb,rfl⟩ := h
          exact Or.inr ⟨b,Or.inl hb,rfl⟩
        · exact Or.inl ⟨a,Or.inl rfl,h⟩
        · exact Or.inl ⟨a,Or.inl rfl,h⟩
        · obtain ⟨b,hb,rfl⟩ := h
          exact Or.inr ⟨b,Or.inr (Or.inl hb),rfl⟩
        · exact (ih h).imp (fun ⟨a,ha,he⟩ => ⟨a,Or.inr ha,he⟩)
            (fun ⟨b,hb,he⟩ => ⟨b,Or.inr (Or.inr hb),he⟩)

theorem q30 {α β : Type} {k : ℕ} {xs : List α} {cs : List (Cell β)}
    (hd : xs.Nodup) (hs : xs.length = q17 cs)
    {x : α} (hx : x ∈ xs) :
    ∃ v w : List (α ⊕ (ℕ × β)),
      q15 (q25 k xs cs) = v ++ [Sum.inl x,Sum.inl x] ++ w ∧
      Sum.inl x ∉ v ∧ Sum.inl x ∉ w := by
  induction cs generalizing xs with
  | nil => simp [q17] at hs; simp_all
  | cons c cs ih =>
    cases c with
    | plain ys =>
      have hs' : xs.length = q17 cs := by simpa [q17, Cell.markedCount] using hs
      obtain ⟨v,w,hvw,hv,hw⟩ := ih hd hs' hx
      exact ⟨ys.map (q24 k) ++ v, w, by
        simp [q15, q14, q25, Cell.words] at hvw ⊢
        rw [hvw], by simp [q24, hv], hw⟩
    | marked ys zs =>
      cases xs with
      | nil => simp at hx
      | cons a xs =>
        have hs' : xs.length = q17 cs := by
          simp [q17, Cell.markedCount] at hs ⊢
          omega
        obtain ⟨ha,hd⟩ := List.nodup_cons.mp hd
        rcases List.mem_cons.mp hx with hxa|hxa
        · subst a
          refine ⟨ys.map (q24 k), zs.map (q24 k) ++ q15 (q25 k xs cs), ?_,
            by simp [q24], ?_⟩
          · simp [q15, q14, q25, Cell.words, List.append_assoc]
          · simp only [List.mem_append, not_or]
            exact ⟨by simp [q24], fun h => by
              rcases q29 h with ⟨y,hy,he⟩|⟨y,hy,he⟩
              · exact ha ((Sum.inl.inj he).symm ▸ hy)
              · simp [q24] at he⟩
        · obtain ⟨v,w,hvw,hv,hw⟩ := ih hd hs' hxa
          have hn : x ≠ a := fun he => ha (he ▸ hxa)
          refine ⟨ys.map (q24 k) ++ [Sum.inl a, Sum.inl a] ++ zs.map (q24 k) ++ v,
            w, ?_, by simp [q24, hn, hv], hw⟩
          simp [q15, q14, q25, Cell.words] at hvw ⊢
          rw [hvw]

theorem q31 {α : Type} (xs ys : List (Cell α)) :
    q15 (xs ++ ys) = q15 xs ++ q15 ys := by
  simp [q15, q14, List.flatten_append]

theorem q32 {α β : Type} (inner : List (Cell β)) (k : ℕ)
    (cs ds : List (Cell α)) :
    q26 inner k (cs ++ ds) = q26 inner k cs ++ q26 inner (k + cs.length) ds := by
  induction cs generalizing k with
  | nil => simp [q26]
  | cons c cs ih =>
    have hk : k + 1 + cs.length = k + (cs.length + 1) := by omega
    cases c <;> simp [q26, ih, hk, List.append_assoc]

theorem q33 {α β : Type} {inner : List (Cell β)} {k : ℕ}
    {cs : List (Cell α)} {i : ℕ} {b : β}
    (h : (q24 (α := α) i b) ∈ q15 (q26 inner k cs)) :
    k ≤ i ∧ i < k + cs.length := by
  induction cs generalizing k with
  | nil => simp [q26, q15, q14] at h
  | cons c cs ih =>
    cases c with
    | plain ys =>
      simp only [q26, q15, q14, List.flatMap_cons, Cell.words, List.singleton_append,
        List.flatten_cons, List.mem_append, List.mem_map] at h
      rcases h with ⟨a,ha,he⟩|h
      · simp [q24] at he
      · have := ih h
        simp only [List.length_cons]
        omega
    | marked xs ys =>
      simp only [q26, q31, List.mem_append] at h
      rcases h with (h|h)|h
      · rcases q29 h with ⟨a,ha,he⟩|⟨b',hb',he⟩
        · simp [q24] at he
        · have : i = k := (Prod.mk.inj (Sum.inr.inj he)).1
          simp [this]
      · simp [q15, q14, Cell.words, q24] at h
      · have := ih h
        simp only [List.length_cons]
        omega

theorem q34 {α : Type} {cs : List (Cell α)} {z : α × Bool}
    (h : z ∈ cs.flatMap Cell.tagged) : z.1 ∈ q15 cs := by
  rw [q20]
  exact List.mem_filterMap.mpr ⟨z,h,rfl⟩

theorem q35 {α β ζ : Type} {inner : List (Cell β)} {cs : List (Cell α)}
    {i k : ℕ} (ho : i < k ∨ k + cs.length ≤ i)
    (f : β × Bool → Option ζ) :
    q18 (fun p : (α ⊕ (ℕ × β)) × Bool => match p with
      | (.inr (j,b),t) => if j = i then f (b,t) else none
      | (.inl _,_) => none) (q26 inner k cs) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨a,t⟩ ha
  cases a with
  | inl _ => rfl
  | inr a =>
    obtain ⟨j,b⟩ := a
    dsimp
    split
    · rename_i he
      subst j
      have := q33 (q34 ha)
      omega
    · rfl

def q36 {α β ζ : Type} (f : α × Bool → Option ζ) :
    (α ⊕ (ℕ × β)) × Bool → Option ζ
  | (.inl a,t) => f (a,t)
  | (.inr _,_) => none

def q37 {α ζ : Type} (f : α × Bool → Option ζ) (p : α × Bool) : List ζ :=
  (f p).toList ++ if p.2 then (f (p.1,false)).toList else []

theorem q38 {α β ζ : Type} {inner : List (Cell β)} (k : ℕ)
    (cs : List (Cell α)) (f : α × Bool → Option ζ)
    (hs : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.length = q17 inner) :
    q18 (q36 f) (q26 inner k cs) =
      (cs.flatMap Cell.tagged).flatMap (q37 f) := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have hr := ih (k+1) (fun xs ys h => hs xs ys (List.mem_cons_of_mem _ h))
    have hplain (ys : List α) :
        q18 (q36 (β := β) f) [Cell.plain (ys.map Sum.inl)] =
          (ys.map fun y => (y,false)).flatMap (q37 f) := by
      simp [q18, Cell.tagged, List.filterMap_eq_flatMap_toList, q36,
        q37, List.flatMap_map, Function.comp_def]
    cases c with
    | plain ys =>
      have hsplit := q22 (q36 (β := β) f)
        [Cell.plain (ys.map Sum.inl)] (q26 inner (k+1) cs)
      rw [hplain, hr] at hsplit
      simpa [q26, Cell.tagged] using hsplit
    | marked xs ys =>
      simp only [q26, q22, hplain, hr, List.flatMap_cons, Cell.tagged,
        List.flatMap_append]
      rw [q28 k xs inner (q36 f) (by intros; rfl) (hs xs ys (by simp))]
      simp [q36, q37, List.flatMap_map, List.append_assoc]

theorem q39 {α β : Type} [DecidableEq α] [DecidableEq β]
    {inner : List (Cell β)} (k : ℕ) (cs : List (Cell α)) (x : α)
    (hs : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.length = q17 inner) :
    q19 (Sum.inl x) (q26 inner k cs) =
      (q19 x cs).flatMap (fun t => if t then [true,false] else [false]) := by
  let f : α × Bool → Option Bool := fun p => if p.1 = x then some p.2 else none
  have hscan : (fun p : (α ⊕ (ℕ × β)) × Bool =>
    if p.1 = Sum.inl x then some p.2 else none) = q36 f := by
    funext p
    rcases p with ⟨a,t⟩
    cases a <;> simp [f, q36]
  rw [q19, hscan, q38 k cs f hs, q19, q18]
  generalize cs.flatMap Cell.tagged = ts
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    rcases p with ⟨a,t⟩
    by_cases h : a = x <;> cases t <;>
      simp [q37, f, h, ← ih]

theorem q40 {α β : Type} {inner : List (Cell β)} {k i : ℕ}
    {cs : List (Cell α)} {b : β}
    (h : q24 (α := α) i b ∈ q15 (q26 inner k cs)) :
    ∃ pre xs ys suf, cs = pre ++ Cell.marked xs ys :: suf ∧ i = k + pre.length := by
  induction cs generalizing k with
  | nil => simp [q26, q15, q14] at h
  | cons c cs ih =>
    cases c with
    | plain ys =>
      simp only [q26, q15, q14, List.flatMap_cons, Cell.words, List.singleton_append,
        List.flatten_cons, List.mem_append, List.mem_map] at h
      rcases h with ⟨a,ha,he⟩|h
      · simp [q24] at he
      · obtain ⟨pre,xs,ys',suf,he,hi⟩ := ih h
        exact ⟨.plain ys :: pre,xs,ys',suf,by simp [he],by simp only [List.length_cons]; omega⟩
    | marked xs ys =>
      simp only [q26, q31, List.mem_append] at h
      rcases h with (h|h)|h
      · rcases q29 h with ⟨a,ha,he⟩|⟨b',hb',he⟩
        · simp [q24] at he
        · have hi : i = k := (Prod.mk.inj (Sum.inr.inj he)).1
          exact ⟨[],xs,ys,cs,rfl,by simpa using hi⟩
      · simp [q15, q14, Cell.words, q24] at h
      · obtain ⟨pre,xs',ys',suf,he,hi⟩ := ih h
        exact ⟨.marked xs ys :: pre,xs',ys',suf,by simp [he],
          by simp only [List.length_cons]; omega⟩

theorem q41 {α β : Type} [DecidableEq α] [DecidableEq β]
    {inner : List (Cell β)} (k i : ℕ) (cs : List (Cell α)) (b : β) :
    q19 (q24 (α := α) i b) (q26 inner k cs) = [] ∨
    q19 (q24 (α := α) i b) (q26 inner k cs) = q19 b inner := by
  let f : (α ⊕ (ℕ × β)) × Bool → Option Bool :=
    fun p => if p.1 = q24 i b then some p.2 else none
  let g : β × Bool → Option Bool :=
    fun p => if p.1 = b then some p.2 else none
  have hf : f = fun p => match p with
    | (.inr (j,y),t) => if j = i then g (y,t) else none
    | (.inl _,_) => none := by
    funext p
    obtain ⟨a,t⟩ := p
    rcases a with a|⟨j,y⟩
    · simp [f, q24]
    · by_cases h : j = i <;> simp [f, g, q24, h]
  change q18 f (q26 inner k cs) = [] ∨
    q18 f (q26 inner k cs) = q19 b inner
  by_cases hm : q24 (α := α) i b ∈ q15 (q26 inner k cs)
  · right
    obtain ⟨pre,xs,ys,suf,rfl,hi⟩ := q40 hm
    rw [q32, ← hi, q26]
    have hp : q18 f (q26 inner k pre) = [] := by
      rw [hf]
      exact q35 (Or.inr hi.ge) g
    have hq : q18 f (q26 inner (i+1) suf) = [] := by
      rw [hf]
      exact q35 (Or.inl (by omega)) g
    have ht : q18 f [Cell.plain (ys.map Sum.inl)] = [] := by
      simp [q18, Cell.tagged, List.filterMap_map, Function.comp_def, f, q24]
    have hfill : q18 f (q25 i xs inner) = q19 b inner :=
      q27 i xs inner f g (by intros; simp [f,g,q24]) (by intros; simp [f,q24])
    simp only [q22, hp, hq, ht, hfill, List.nil_append, List.append_nil]
  · left
    apply List.filterMap_eq_nil_iff.mpr
    intro p hp
    have hn : p.1 ≠ q24 i b := by
      intro h
      exact hm (h ▸ q34 hp)
    simp [f, hn]

theorem q42 {α : Type} [DecidableEq α] (a b : α) (w : List α) :
    q2 a b w = q2 b a w := by
  simp [q2, or_comm]

theorem q43 {α : Type} [DecidableEq α]
    (pre : List (Cell α)) (xs ys : List α) (suf : List (Cell α)) (a : α) (ha : a ∈ xs)
    (hp : ∀ a, q19 a (pre ++ Cell.marked xs ys :: suf) = [] ∨
      ∃ d, q19 a (pre ++ Cell.marked xs ys :: suf) = true :: List.replicate d false) :
    a ∉ q15 pre := by
  have hmark : true ∈ q19 a [Cell.marked xs ys] := by
    apply List.mem_filterMap.mpr
    refine ⟨(a,true), ?_, by simp⟩
    simp [Cell.tagged, ha]
  have hp' := hp a
  have hpre : q19 a (pre ++ Cell.marked xs ys :: suf) =
      q19 a pre ++ q19 a [Cell.marked xs ys] ++ q19 a suf := by
    change q19 a (pre ++ ([Cell.marked xs ys] ++ suf)) = _
    rw [q23, q23, List.append_assoc]
  rw [hpre] at hp'
  have hn : q19 a pre = [] := by
    rcases hp' with he|⟨d,he⟩
    · have hh : true ∈ q19 a pre ++ q19 a [Cell.marked xs ys] ++ q19 a suf := by
        simp [hmark]
      rw [he] at hh
      exact (List.not_mem_nil hh).elim
    · cases hk : q19 a pre with
      | nil => rfl
      | cons z zs =>
        rw [hk] at he
        have htail : zs ++ q19 a [Cell.marked xs ys] ++ q19 a suf =
            List.replicate d false := by simpa using (List.cons.inj he).2
        have hh : true ∈ zs ++ q19 a [Cell.marked xs ys] ++ q19 a suf := by simp [hmark]
        simp [htail] at hh
  intro hm
  rw [q20] at hm
  obtain ⟨⟨x,t⟩,ht,he⟩ := List.mem_filterMap.mp hm
  have hxa : x = a := Option.some.inj he
  subst x
  have ht' : t ∈ q19 a pre := List.mem_filterMap.mpr ⟨(a,t),ht,by simp⟩
  simp [hn] at ht'

theorem q44 {α β : Type} [DecidableEq α] [DecidableEq β]
    {inner : List (Cell β)} (cs : List (Cell α)) (k : ℕ) (a : α)
    (hs : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.length = q17 inner)
    (ha : a ∉ q15 cs) :
    Sum.inl a ∉ q15 (q26 inner k cs) := by
  have hnil : q19 a cs = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro p hp
    have hne : p.1 ≠ a := fun e => ha (e ▸ q34 hp)
    simp [hne]
  have hnil' := q39 k cs a hs
  rw [hnil] at hnil'
  intro hm
  rw [q20] at hm
  obtain ⟨⟨p,t⟩,ht,he⟩ := List.mem_filterMap.mp hm
  have hpa : p = Sum.inl a := Option.some.inj he
  subst p
  have ht' : t ∈ q19 (Sum.inl a) (q26 inner k cs) :=
    List.mem_filterMap.mpr ⟨(Sum.inl a,t),ht,by simp⟩
  simp [hnil'] at ht'

theorem q45 {α ζ : Type} (f : α → Option ζ) (ts : List (α × Bool)) :
    Runs (ts.flatMap (q37 (f ∘ Prod.fst))) (ts.filterMap (f ∘ Prod.fst)) := by
  induction ts with
  | nil => exact Runs.nil
  | cons p ts ih =>
    obtain ⟨x,t⟩ := p
    cases hx : f x with
    | none => cases t <;> simpa [q37, Function.comp_def, hx, List.filterMap_cons] using ih
    | some y =>
      cases t
      · simpa [q37, Function.comp_def, hx, List.filterMap_cons] using
          (Runs.one (x := y) (s := [y]) (by simp)).append ih
      · simpa [q37, Function.comp_def, hx, List.filterMap_cons] using
          (Runs.one (x := y) (s := [y,y]) (by simp)).append ih

theorem q46 {α β : Type} [DecidableEq α] [DecidableEq β]
    (inner : List (Cell β)) (cs : List (Cell α)) (k : ℕ) (a b : α)
    (hs : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.length = q17 inner)
    (hab : a ≠ b) (hfree : q0 (q15 cs)) :
    q0 (q2 (Sum.inl a) (Sum.inl b) (q15 (q26 inner k cs))) := by
  let f : α → Option (α ⊕ ℕ × β) :=
    fun x => if x = a ∨ x = b then some (.inl x) else none
  have he : (fun x : (α ⊕ ℕ × β) × Bool =>
    if x.1 = Sum.inl a ∨ x.1 = Sum.inl b then some x.1 else none) =
      q36 (f ∘ Prod.fst) := by
    funext p
    obtain ⟨x,t⟩ := p
    cases x <;> simp [q36, f]
  rw [q7, q21]
  change q0 (q18 (fun x => if x.1 = Sum.inl a ∨ x.1 = Sum.inl b then some x.1 else none)
    (q26 inner k cs))
  rw [he, q38 k cs _ hs]
  apply (q45 f (cs.flatMap Cell.tagged)).free
  change q0 (q18 (f ∘ Prod.fst) cs)
  rw [← q21]
  have he' : (q15 cs).filterMap f = (q2 a b (q15 cs)).map Sum.inl := by
    simp [q7, List.map_filterMap, f, apply_ite]
  rw [he']
  exact ((q3 _).mp hfree a b hab).map _ Sum.inl_injective

-- Check avoidance on each pair of symbols through its projection.
theorem q47 {α β : Type} [DecidableEq α] [DecidableEq β]
    (inner : List (Cell β)) (cs : List (Cell α)) (k : ℕ)
    (hs : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.length = q17 inner)
    (hd : ∀ xs ys, Cell.marked xs ys ∈ cs → xs.Nodup)
    (hp : ∀ a, q19 a cs = [] ∨ ∃ d, q19 a cs = true :: List.replicate d false)
    (ho : q0 (q15 cs)) (hi : q0 (q15 inner)) :
    q0 (q15 (q26 inner k cs)) := by
  apply (q3 _).mpr
  have localCase (i : ℕ) (x : β) (z : α ⊕ (ℕ × β)) (hne : q24 i x ≠ z) :
      q0 (q2 (q24 i x) z (q15 (q26 inner k cs))) := by
    by_cases hm : q24 (α := α) i x ∈ q15 (q26 inner k cs)
    · obtain ⟨pre,xs,ys,suf,he,hix⟩ := q40 hm
      subst cs
      rw [q32, ← hix, q26]
      let P := q15 (q26 inner k pre)
      let M := q15 (q25 i xs inner)
      let S := q15 ([Cell.plain (ys.map Sum.inl)] ++ q26 inner (i+1) suf)
      have hform : q15 (q26 inner k pre ++ (q25 i xs inner ++
          [Cell.plain (ys.map Sum.inl)] ++ q26 inner (i+1) suf)) = P ++ M ++ S := by
        simp only [q31, List.append_assoc, P, M, S]
      rw [hform]
      have hxP (y : β) : q24 (α := α) i y ∉ P := by
        intro h
        have := q33 h
        omega
      have hxS (y : β) : q24 (α := α) i y ∉ S := by
        intro h
        simp only [S, q31, List.mem_append] at h
        rcases h with h|h
        · simp [q15, q14, Cell.words, q24] at h
        · have := q33 h
          omega
      by_cases same : ∃ y, z = q24 i y
      · obtain ⟨y,rfl⟩ := same
        have hP : q2 (q24 i x) (q24 i y) P = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a h
          have hx : a ≠ q24 i x := fun e => hxP x (e ▸ h)
          have hy : a ≠ q24 i y := fun e => hxP y (e ▸ h)
          simp [hx,hy]
        have hS : q2 (q24 i x) (q24 i y) S = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a h
          have hx : a ≠ q24 i x := fun e => hxS x (e ▸ h)
          have hy : a ≠ q24 i y := fun e => hxS y (e ▸ h)
          simp [hx,hy]
        have hM : q2 (q24 i x) (q24 i y) M =
            (q2 x y (q15 inner)).map (q24 i) := by
          dsimp only [M]
          rw [q7, q21, q7, List.map_filterMap, q21]
          apply q27
          · intros b t
            by_cases h₁ : b = x <;> by_cases h₂ : b = y <;> simp [q24, apply_ite, h₁, h₂]
          · intros a t
            simp [q24]
        simp only [q4, hP, hS, hM, List.nil_append, List.append_nil]
        apply (hi.sublist List.filter_sublist).map
        intro a b h
        exact (Prod.mk.inj (Sum.inr.inj h)).2
      · have hPP := Runs.one (q6 (b := z) (hxP x))
        have hSS := Runs.one (q6 (b := z) (hxS x))
        have hsmall (hz : z ∉ M) : q0 (q2 (q24 i x) z (P ++ M ++ S)) := by
          rw [q4, q4]
          exact ((hPP.append (Runs.one (q5 (a := q24 i x) hz))).append
            hSS).free (q1 (by simp))
        cases z with
        | inr z =>
          apply hsmall
          intro h
          rcases q29 h with ⟨a,ha,he⟩|⟨b,hb,he⟩
          · cases he
          · exact same ⟨b,he⟩
        | inl a =>
          by_cases ha : a ∈ xs
          · have hmem : Cell.marked xs ys ∈ pre ++ Cell.marked xs ys :: suf := by simp
            obtain ⟨v,w,he,hv,hw⟩ :=
              q30 (hd xs ys hmem) (hs xs ys hmem) ha
            have hnot : a ∉ q15 pre := q43 pre xs ys suf a ha hp
            have hnotP : Sum.inl a ∉ P := q44 pre k a
              (fun us vs h => hs us vs (List.mem_append_left _ h)) hnot
            have hnil : q2 (q24 i x) (Sum.inl a) P = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro b hb
              have hn1 : b ≠ q24 i x := fun e => hxP x (e ▸ hb)
              have hn2 : b ≠ Sum.inl a := fun e => hnotP (e ▸ hb)
              simp [hn1,hn2]
            simp only [q4, hnil, List.nil_append]
            rw [show M = v ++ [Sum.inl a, Sum.inl a] ++ w from he, q4, q4]
            have h1 := Runs.one (q5 (a := q24 i x) hv)
            have h2 : Runs (q2 (q24 i x) (Sum.inl a) [Sum.inl a, Sum.inl a]) [Sum.inl a] := by
              apply Runs.one
              simp [q2]
            have h3 := Runs.one (q5 (a := q24 i x) hw)
            exact (((h1.append h2).append h3).append hSS).free (q1 (by simp))
          · apply hsmall
            intro h
            rcases q29 h with ⟨a',ha',he⟩|⟨b,hb,he⟩
            · exact ha ((Sum.inl.inj he).symm ▸ ha')
            · simp [q24] at he
    · exact (Runs.one (q6 (b := z) hm)).free (q1 (by simp))
  intro a b hn
  rcases a with a|⟨i,x⟩
  · rcases b with b|⟨j,y⟩
    · exact q46 inner cs k a b hs (fun e => hn (congrArg Sum.inl e)) ho
    · rw [q42]
      exact localCase j y (Sum.inl a) hn.symm
  · exact localCase i x b hn

def Cell.OK {α : Type} (m : ℕ) : Cell α → Prop
  | .plain ys => ys.Nodup
  | .marked xs ys => xs.length = m ∧ xs.Nodup ∧ ys.Nodup

def q48 {α : Type} (m : ℕ) (cs : List (Cell α)) := ∀ c ∈ cs, c.OK m

def q49 {α : Type} (cs : List (Cell α)) := (q14 cs).length

-- Record a uniform marked width, a uniform multiplicity, and a bound on the number of q14.
structure Dense {α : Type} [DecidableEq α] (d m : ℕ) (cs : List (Cell α)) : Prop where
  free : q0 (q15 cs)
  ok : q48 m cs
  counts : ∀ a, q19 a cs = [] ∨ q19 a cs = true :: List.replicate d false
  many : 2 ≤ q17 cs
  budget : q49 cs + (2*d + 4) ≤ (2*d + 4) * q17 cs

theorem q50 {α : Type} (cs ds : List (Cell α)) :
    q49 (cs ++ ds) = q49 cs + q49 ds := by simp [q49, q14]

theorem q51 {α : Type} (cs ds : List (Cell α)) :
    q17 (cs ++ ds) = q17 cs + q17 ds := by simp [q17]

theorem q52 {α β : Type} (k : ℕ) : Function.Injective (q24 (α := α) (β := β) k) :=
  fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2

theorem q53 {α β : Type} (inner : List (Cell β)) (k : ℕ) (xs : List α) :
    q17 (q25 k xs inner) = q17 inner ∧ q49 (q25 k xs inner) = q49 inner := by
  induction inner generalizing xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases c with
    | plain ys =>
      obtain ⟨h₁,h₂⟩ := ih xs
      simp [q25, q17, q49, q14, Cell.markedCount, Cell.words] at h₁ h₂ ⊢
      exact ⟨h₁,h₂⟩
    | marked ys zs =>
      cases xs with
      | nil =>
        obtain ⟨h₁,h₂⟩ := ih []
        simp [q25, q17, q49, q14, Cell.markedCount, Cell.words] at h₁ h₂ ⊢
        exact ⟨h₁,h₂⟩
      | cons x xs =>
        obtain ⟨h₁,h₂⟩ := ih xs
        simp [q25, q17, q49, q14, Cell.markedCount, Cell.words] at h₁ h₂ ⊢
        exact ⟨h₁,h₂⟩

theorem q54 {α β : Type} (inner : List (Cell β)) (k : ℕ) (xs : List α) (m : ℕ)
    (hi : q48 m inner) (hlen : xs.length = q17 inner) :
    q48 (m+1) (q25 k xs inner) := by
  induction inner generalizing xs with
  | nil => simp [q25, q48]
  | cons c cs ih =>
    have ht : q48 m cs := fun c' hc' => hi c' (List.mem_cons_of_mem _ hc')
    have hh := hi c (by simp)
    cases c with
    | plain ys =>
      have he : xs.length = q17 cs := by simpa [q17, Cell.markedCount] using hlen
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h
      · exact hh.map (q52 k)
      · exact ih xs ht he b h
    | marked ys zs =>
      cases xs with
      | nil => simp [q17, Cell.markedCount] at hlen; omega
      | cons x xs =>
        have he : xs.length = q17 cs := by
          simp [q17, Cell.markedCount] at hlen ⊢
          omega
        intro b hb
        rcases List.mem_cons.mp hb with rfl|h
        · change (ys.map (q24 k) ++ [Sum.inl x]).length = m+1 ∧
            (ys.map (q24 k) ++ [Sum.inl x]).Nodup ∧
            (Sum.inl x :: zs.map (q24 k)).Nodup
          obtain ⟨hh₁,hh₂,hh₃⟩ := hh
          refine ⟨by simp [hh₁], ?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hh₂.map (q52 k), by simp, by simp [q24]⟩
          · exact List.nodup_cons.mpr ⟨by simp [q24], hh₃.map (q52 k)⟩
        · exact ih xs ht he b h

theorem q55 {α β : Type} {outer : List (Cell α)} {inner : List (Cell β)}
    (k m : ℕ) (ho : q48 (q17 inner) outer) (hi : q48 m inner) :
    q48 (m+1) (q26 inner k outer) := by
  induction outer generalizing k with
  | nil => simp [q26, q48]
  | cons c cs ih =>
    have ht : q48 (q17 inner) cs := fun c' hc' => ho c' (List.mem_cons_of_mem _ hc')
    have hh := ho c (by simp)
    cases c with
    | plain ys =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h
      · exact hh.map Sum.inl_injective
      · exact ih (k+1) ht b h
    | marked xs ys =>
      intro b hb
      simp only [q26, List.mem_append, List.mem_singleton] at hb
      rcases hb with (h|rfl)|h
      · exact q54 inner k xs m hi hh.1 b h
      · exact hh.2.2.map Sum.inl_injective
      · exact ih (k+1) ht b h

theorem q56 {α β : Type} (outer : List (Cell α)) (inner : List (Cell β)) (k : ℕ) :
    q17 (q26 inner k outer) = q17 inner * q17 outer ∧
    q49 (q26 inner k outer) + q17 outer =
      q49 inner * q17 outer + q49 outer := by
  induction outer generalizing k with
  | nil => simp [q26, q17, q49, q14]
  | cons c cs ih =>
    obtain ⟨h₁,h₂⟩ := ih (k+1)
    cases c with
    | plain ys =>
      change q17 ([Cell.plain (ys.map Sum.inl)] ++ q26 inner (k+1) cs) =
          q17 inner * q17 (Cell.plain ys :: cs) ∧ _
      simp only [q26, q51]
      simp [q17, Cell.markedCount, q49, q14, Cell.words] at h₁ h₂ ⊢
      exact ⟨h₁,by omega⟩
    | marked xs ys =>
      obtain ⟨h₃,h₄⟩ := q53 inner k xs
      simp only [q26, q51, q50, h₃, h₄, h₁]
      simp [q17, Cell.markedCount, q49, q14, Cell.words, Nat.mul_add] at h₂ ⊢
      omega

theorem q57 (d : ℕ) :
    (List.replicate d false).flatMap (fun t => if t then [true,false] else [false]) =
      List.replicate d false := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ, ih]

theorem q58 {α β : Type} [DecidableEq α] [DecidableEq β]
    {outer : List (Cell α)} {inner : List (Cell β)} {d m : ℕ}
    (ho : Dense d (q17 inner) outer) (hi : Dense (d+1) m inner) :
    Dense (d+1) (m+1) (q26 inner 0 outer) := by
  have hs (xs ys) (hz : Cell.marked xs ys ∈ outer) := (ho.ok _ hz).1
  have hnd (xs ys) (hz : Cell.marked xs ys ∈ outer) := (ho.ok _ hz).2.1
  have hcounts := q56 outer inner 0
  refine ⟨q47 inner outer 0 hs hnd ?_ ho.free hi.free, q55 0 m ho.ok hi.ok,
    ?_, ?_, ?_⟩
  · intro a
    rcases ho.counts a with h|h
    · exact Or.inl h
    · exact Or.inr ⟨d,h⟩
  · intro a
    rcases a with a|⟨i,b⟩
    · rw [q39 0 outer a hs]
      rcases ho.counts a with h|h
      · simp [h]
      · right
        rw [h]
        simp [q57, List.replicate_succ]
    · change q19 (q24 i b) (q26 inner 0 outer) = [] ∨
        q19 (q24 i b) (q26 inner 0 outer) = true :: List.replicate (d+1) false
      obtain h|h := q41 (α := α) 0 i outer b
      · exact Or.inl h
      · rw [h]
        exact hi.counts b
  · rw [hcounts.1]
    exact le_trans hi.many (Nat.le_mul_of_pos_right _ (by have := ho.many; omega))
  · rw [hcounts.1]
    let D := 2 * (d+1) + 4
    change q49 (q26 inner 0 outer) + D ≤ D * (q17 inner * q17 outer)
    have hinner : q49 inner + D ≤ D * q17 inner := hi.budget
    have hout : q49 outer + D ≤ D * q17 outer := by
      have h₁ := ho.budget
      have h₂ := ho.many
      have he : D = (2*d+4)+2 := by dsimp [D]; omega
      rw [he, Nat.add_mul]
      omega
    have hmul := Nat.mul_le_mul_right (q17 outer) hinner
    rw [Nat.add_mul, Nat.mul_assoc D] at hmul
    omega

theorem q59 {α : Type} {w : List α} (h : w.Nodup) : q0 w := by
  intro a b hab hn
  have he := h.sublist hn
  simp at he

theorem q60 {α : Type} {n : ℕ} (f : Fin n → α) (hf : Function.Injective f) :
    (List.ofFn f).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j hij
  apply Fin.ext
  simpa using congrArg Fin.val (hf (by simpa using hij))

theorem q61 {α : Type} (cs : List (Cell α)) :
    q16 cs = q18 (fun z => if z.2 then some z.1 else none) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [q16, q18, Cell.tagged, Cell.marks, List.filterMap_map] at ih ⊢ <;> rw [ih]

theorem q62 {α : Type} [DecidableEq α] (cs : List (Cell α)) (a : α) :
    (q15 cs).count a = (q19 a cs).length ∧
    (q16 cs).count a = (q19 a cs).count true := by
  rw [q20, q61]
  unfold q19 q18
  generalize (cs.flatMap Cell.tagged) = ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨b,t⟩ := p
    obtain ⟨h₁,h₂⟩ := ih
    simp at h₁
    by_cases h : b = a <;> cases t <;>
      simp [h, h₁, h₂]

theorem q63 {α : Type} [DecidableEq α] {cs : List (Cell α)}
    (h : (q15 cs).Nodup) (a : α) : (q19 a cs).length ≤ 1 :=
  (q62 cs a).1 ▸ (List.nodup_iff_count_le_one.mp h a)

theorem q64 (m : ℕ) :
    ∃ (α : Type) (_ : DecidableEq α) (cs : List (Cell α)), Dense 0 m cs := by
  let l : Bool → List (Bool × Fin m) := fun b => List.ofFn (fun i => (b,i))
  have hnd (b) : (l b).Nodup := q60 _ (fun _ _ he => (Prod.mk.inj he).2)
  have hdis : List.Disjoint (l false) (l true) := by
    apply List.disjoint_left.mpr
    rintro ⟨z,i⟩ h1 h2
    simp [l, List.mem_ofFn] at h1 h2
    cases z <;> simp_all
  let cs := [Cell.marked (l false) [], Cell.marked (l true) []]
  have hletters : q15 cs = l false ++ l true := by simp [cs, q15, q14, Cell.words]
  have hn : (q15 cs).Nodup := by
    rw [hletters, List.nodup_append]
    exact ⟨hnd _,hnd _,fun a ha b hb h => hdis ha (h ▸ hb)⟩
  refine ⟨Bool × Fin m, inferInstance, cs, q59 hn, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [cs, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl|rfl <;> exact ⟨by simp [l],hnd _,by simp⟩
  · intro a
    have hc := q63 hn a
    rcases he : q19 a cs with _|⟨t,ts⟩
    · exact Or.inl rfl
    · right
      have hts : ts = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [he, List.length_cons] at hc
        omega
      have hm : t ∈ q19 a cs := by simp [he]
      obtain ⟨⟨x,tag⟩,hz,he'⟩ := List.mem_filterMap.mp hm
      have htago : (x,tag) ∈ cs.flatMap Cell.tagged := hz
      have htag : tag = true := by
        simp only [cs, List.flatMap_cons, Cell.tagged, List.map_nil, List.append_nil,
          List.flatMap_nil, List.mem_append, List.mem_map] at htago
        rcases htago with ⟨z,_,h⟩|⟨z,_,h⟩
        · exact (Prod.mk.inj h).2.symm
        · exact (Prod.mk.inj h).2.symm
      by_cases hx : x = a
      · have ht : t = true := by simpa [hx,htag] using he'.symm
        simp [ht,hts]
      · simp [hx] at he'
  · change 2 ≤ 2
    omega
  · change 4+4 ≤ 4*2
    omega

def q65 (d : ℕ) : List (Cell Bool) :=
  [Cell.marked [false] []] ++ List.replicate d (Cell.plain [false]) ++
  [Cell.marked [true] []] ++ List.replicate d (Cell.plain [true])

theorem q66 {α : Type} (a : α) (d : ℕ) :
    Runs (List.replicate d a) [a] := by
  apply Runs.one
  intro z hz
  exact (List.mem_replicate.mp hz).2

theorem q67 (d : ℕ) : Dense d 1 (q65 d) := by
  have htag (b : Bool) :
      (List.replicate d (Cell.plain [b])).flatMap Cell.tagged = List.replicate d (b,false) := by
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ, Cell.tagged, ih]
  have hword : q15 (q65 d) =
      List.replicate (d+1) false ++ List.replicate (d+1) true := by
    rw [q20]
    simp [q18, q65, Cell.tagged, htag, List.replicate_succ]
  have hstart (b : Bool) : q17 (List.replicate d (Cell.plain [b])) = 0 := by
    simp [q17, Cell.markedCount]
  have hcost (b : Bool) : q49 (List.replicate d (Cell.plain [b])) = d := by
    clear htag hword hstart
    induction d with
    | zero => rfl
    | succ d ih =>
      change q49 ([Cell.plain [b]] ++ List.replicate d (Cell.plain [b])) = d+1
      rw [q50, ih]
      change 1 + d = d+1
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hword]
    exact ((q66 false (d+1)).append (q66 true (d+1))).free (q1 (by decide))
  · intro c hc
    simp only [q65, List.mem_append, List.mem_singleton] at hc
    rcases hc with ((rfl|h)|rfl)|h
    · simp [Cell.OK]
    · rw [(List.mem_replicate.mp h).2]
      simp [Cell.OK]
    · simp [Cell.OK]
    · rw [(List.mem_replicate.mp h).2]
      simp [Cell.OK]
  · intro a
    right
    cases a <;> simp [q19, q18, q65, Cell.tagged, htag,
      List.filterMap_replicate_of_none]
  · rw [q65, q51, q51, q51, hstart, hstart]
    decide
  · rw [q65, q51, q51, q51,
      q50, q50, q50, hstart, hstart, hcost, hcost]
    change (2+d+2+d)+(2*d+4) ≤ (2*d+4)*(1+0+1+0)
    omega

-- Induct on the multiplicity and then the marked width to obtain arbitrarily dense words.
theorem q68 (d m : ℕ) (hm : 0 < m) :
    ∃ (α : Type) (_ : DecidableEq α) (cs : List (Cell α)), Dense d m cs := by
  induction d generalizing m with
  | zero => exact q64 m
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m =>
      clear hm
      induction m with
      | zero => exact ⟨Bool,inferInstance,q65 (d+1),q67 (d+1)⟩
      | succ m ih' =>
        obtain ⟨β, instβ, inner, hi⟩ := ih'
        obtain ⟨α, instα, outer, ho⟩ := ih (q17 inner) (by have := hi.many; omega)
        exact ⟨α ⊕ ℕ × β, inferInstance, q26 inner 0 outer, q58 ho hi⟩

theorem q69 {α : Type} {m : ℕ} {cs : List (Cell α)} (h : q48 m cs) :
    (q16 cs).length = m * q17 cs := by
  induction cs with
  | nil => simp [q16,q17]
  | cons c cs ih =>
    have hh := h c (by simp)
    have ht := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    cases c with
    | plain ys => simpa [q16,q17,Cell.marks,Cell.markedCount] using ht
    | marked xs ys =>
      have hxs : xs.length = m := hh.1
      simp [q16,q17,Cell.marks,Cell.markedCount,Nat.mul_add,hxs] at ht ⊢
      omega

theorem q70 {α : Type} [DecidableEq α] (s : Finset α) (w : List α)
    (h : ∀ a ∈ w, a ∈ s) : ∑ a ∈ s, w.count a = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := h a (by simp)
    have hw := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have he (b : α) : (a :: w).count b = w.count b + if b = a then 1 else 0 := by
      by_cases hab : b = a
      · simp [hab]
      · simp [hab, Ne.symm hab]
    rw [Finset.sum_congr rfl (fun b _ => he b), Finset.sum_add_distrib, hw]
    simp [Finset.sum_ite_eq', ha]

theorem q71 {α : Type} [DecidableEq α] {d m : ℕ} {cs : List (Cell α)}
    (h : Dense d m cs) :
    (q15 cs).toFinset.card = m * q17 cs ∧
      (q15 cs).length = (d+1) * (q15 cs).toFinset.card := by
  let s := (q15 cs).toFinset
  have hc (a : α) : (q15 cs).count a = 0 ∧ (q16 cs).count a = 0 ∨
      (q15 cs).count a = d+1 ∧ (q16 cs).count a = 1 := by
    obtain ⟨h₁,h₂⟩ := q62 cs a
    rcases h.counts a with h|h
    · simp [h,h₁,h₂]
    · right
      simp [h,h₁,h₂,List.count_replicate]
  have hnd : (q16 cs).Nodup := List.nodup_iff_count_le_one.mpr (fun a => by
    rcases hc a with h|h <;> simp [h.2])
  have hmark : (q16 cs).toFinset = s := by
    ext a
    change a ∈ (q16 cs).toFinset ↔ a ∈ (q15 cs).toFinset
    simp only [List.mem_toFinset, ← List.count_pos_iff]
    rcases hc a with h|h <;> simp [h.1,h.2]
  refine ⟨?_,?_⟩
  · change s.card = m * q17 cs
    rw [← hmark, List.toFinset_card_of_nodup hnd, q69 h.ok]
  · change (q15 cs).length = (d+1) * s.card
    rw [← q70 s (q15 cs) (by simp [s])]
    have hx (a : α) (ha : a ∈ s) : (q15 cs).count a = d+1 := by
      rcases hc a with h|h
      · have hh : 0 < (q15 cs).count a := List.count_pos_iff.mpr (List.mem_toFinset.mp ha)
        omega
      · exact h.1
    simp [Finset.sum_congr rfl hx, Nat.mul_comm]

theorem q72 {α : Type} (k : ℕ) (hk : 0 < k) (l : List α) :
    ∃ bs : List (List α), bs.flatten <+ l ∧
      (∀ b ∈ bs, b.length = k ∧ b <+ l) ∧ l.length < k * (bs.length+1) := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases hnk : k ≤ l.length
    · have hdrop : (l.drop k).length < n := by simp [List.length_drop, ← h]; omega
      obtain ⟨bs, hbs, hb, hc⟩ := ih (l.drop k).length hdrop _ rfl
      refine ⟨l.take k :: bs, ?_, ?_, ?_⟩
      · change l.take k ++ bs.flatten <+ l
        simpa using (List.Sublist.refl (l.take k)).append hbs
      · intro b hmem
        rcases List.mem_cons.mp hmem with rfl|hmem
        · exact ⟨by simp [List.length_take, min_eq_left hnk], List.take_sublist _ _⟩
        · exact ⟨(hb b hmem).1, (hb b hmem).2.trans (List.drop_sublist _ _)⟩
      · simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hc ⊢
        simp only [List.length_drop] at hc
        omega
    · exact ⟨[], List.nil_sublist _, by simp, by simp; omega⟩

-- Discard the short remainder of each block, preserving the order of the full chunks.
theorem q73 {α : Type} (k : ℕ) (hk : 0 < k) (ls : List (List α))
    (hn : ∀ l ∈ ls, l.Nodup) :
    ∃ bs : List (List α), bs.flatten <+ ls.flatten ∧
      (∀ b ∈ bs, b.length = k ∧ b.Nodup) ∧ ls.flatten.length ≤ k * (bs.length + ls.length) := by
  induction ls with
  | nil => exact ⟨[], List.Sublist.refl _, by simp, by simp⟩
  | cons l ls ih =>
    obtain ⟨bs,hbs,hbs',hb⟩ := q72 k hk l
    obtain ⟨cs,hcs,hcs',hc⟩ := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    refine ⟨bs ++ cs, by simpa [List.flatten_append] using hbs.append hcs, ?_, ?_⟩
    · intro b h
      rcases List.mem_append.mp h with h|h
      · exact ⟨(hbs' b h).1, (hn l (by simp)).sublist (hbs' b h).2⟩
      · exact hcs' b h
    · simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_add,
        Nat.mul_one] at hb hc ⊢
      omega

theorem q74 {n : ℕ} {w : List (Fin n)} (h : q0 w) :
    ¬ OMA.S_mo_504646.HasAlternation w.get := by
  rintro ⟨a,b,c,d,e,hab,hbc,hcd,hde,hac,hce,hbd,hn⟩
  dsimp at hac hce hbd hn
  apply h (w.get a) (w.get b) hn
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let r : Fin 5 → Fin w.length := ![a,b,c,d,e]
  have hr : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> first | exact hab | exact hbc | exact hcd | exact hde
  refine ⟨OrderEmbedding.ofStrictMono r hr, ?_⟩
  intro i
  fin_cases i <;> simp [r, hac, hce, hbd]

theorem q75 {n C : ℕ} (w : List (Fin n)) (f : Fin n → Fin C)
    (h : ∀ i j : Fin w.length, i.val + 1 = j.val →
      w.get i ≠ w.get j → f (w.get i) ≠ f (w.get j)) : q8 f w := by
  intro p a b q he hn
  subst w
  let i : Fin (p ++ a :: b :: q).length := ⟨p.length, by simp⟩
  let j : Fin (p ++ a :: b :: q).length := ⟨p.length+1, by simp⟩
  have hi : (p ++ a :: b :: q).get i = a := by
    simp [i, List.getElem_append_right]
  have hj : (p ++ a :: b :: q).get j = b := by
    simp [j, List.getElem_append_right]
  have hh := h i j rfl (by simpa only [hi,hj] using hn)
  simpa only [hi,hj] using hh

theorem q76 {n C : ℕ} {ls : List (List (Fin n))}
    (hfree : q0 ls.flatten) (ha : ∀ b ∈ ls, C < b.length ∧ b.Nodup)
    (hc : q10 C * (C*n+1) ≤ ls.length) :
    ∃ w : List (Fin n), q0 w ∧ ∀ f : Fin n → Fin C, ¬ q8 f w := by
  classical
  have hq : 0 < q10 C := by unfold q10; positivity
  obtain ⟨bs,hbs,hb,hlen⟩ := q72 (q10 C) hq ls
  have hv : ∀ b ∈ bs, b.length = q10 C ∧ ∀ l ∈ b, C < l.length ∧ l.Nodup := by
    intro b h
    exact ⟨(hb b h).1, fun l hl => ha l ((hb b h).2.subset hl)⟩
  have hB : C*n+1 ≤ bs.length := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left (q10 C) (show bs.length+1 ≤ C*n+1 by omega)
    omega
  obtain ⟨w, hw, B, hmem, hcard⟩ :=
    q13 bs hv (Finset.univ : Finset (Fin n → Fin C))
  have powBound (x : ℕ) : x ≤ 2^x := by
    induction x with
    | zero => simp
    | succ x ih =>
      have hp : 0 < (2 : ℕ)^x := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
  have hmax : C^n < 2 ^ bs.length := by
    calc
      C^n ≤ (2^C)^n := Nat.pow_le_pow_left (powBound C) _
      _ = 2^(C*n) := (Nat.pow_mul 2 C n).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  have hBnil : B = ∅ := by
    apply Finset.card_eq_zero.mp
    by_contra! hne
    have hm := Nat.mul_le_mul_left (2^bs.length) (show 1 ≤ B.card by omega)
    simp only [Nat.mul_one] at hm
    have hi : 2^bs.length ≤ C^n := hm.trans (by simpa using hcard)
    omega
  refine ⟨w, hfree.sublist (hw.trans hbs.flatten), ?_⟩
  intro f hf
  have he := hmem f (Finset.mem_univ _) hf
  simp [hBnil] at he

theorem q77 {α : Type} {m : ℕ} {cs : List (Cell α)} (h : q48 m cs) :
    ∀ b ∈ q14 cs, b.Nodup := by
  intro b hb
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hb
  have hh := h c hc
  cases c with
  | plain ys =>
    simp [Cell.words] at hm
    subst b
    exact hh
  | marked xs ys =>
    simp [Cell.words] at hm
    rcases hm with rfl|rfl
    · exact hh.2.1
    · exact hh.2.2

theorem q78 {α β : Type} (f : α → β) (bs : List (List α)) :
    (bs.map (List.map f)).flatten = bs.flatten.map f := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

-- Choose the width and multiplicity to obtain enough full chunks for every color assignment.
theorem q79 (C : ℕ) :
    ∃ n, ∃ w : List (Fin n), q0 w ∧ ∀ f : Fin n → Fin C, ¬ q8 f w := by
  let k := C+1
  let q := q10 C
  let t := k*q*(C+1)
  let d := 2*t+2
  have hk : 0 < k := by omega
  obtain ⟨α, inst, cs, hd⟩ := q68 d (4*k) (by omega)
  let s := (q15 cs).toFinset
  let n := s.card
  have hsize := q71 hd
  have hn : n = 4*k*q17 cs := hsize.1
  have hpos : 0 < n := by
    have hs : 0 < q17 cs := by have := hd.many; omega
    rw [hn]
    positivity
  have hcost : k * q49 cs ≤ (t+2)*n := by
    calc
      k * q49 cs ≤ k * ((2*d+4)*q17 cs) :=
        Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) hd.budget)
      _ = (t+2)*n := by rw [hn]; dsimp only [d]; ring
  have hreq : k * (q*(C*n+1)) ≤ t*n := by
    calc
      k * (q*(C*n+1)) ≤ k * (q*((C+1)*n)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul, one_mul]
        omega
      _ = t*n := by dsimp only [t]; ring
  obtain ⟨bs,hsub,hbs,hpack⟩ := q73 k hk (q14 cs) (q77 hd.ok)
  have hpack' : (q15 cs).length ≤ k*(bs.length+q49 cs) := hpack
  have hbound : k*(q*(C*n+1)+q49 cs) ≤ (q15 cs).length := by
    rw [hsize.2]
    change k * (q * (C * n + 1) + q49 cs) ≤ (d+1)*n
    calc
      k * (q * (C*n+1) + q49 cs) = k * (q*(C*n+1)) + k * q49 cs := Nat.mul_add ..
      _ ≤ t*n + (t+2)*n := Nat.add_le_add hreq hcost
      _ = d*n := by dsimp only [d]; ring
      _ ≤ (d+1)*n := Nat.mul_le_mul_right _ (by omega)
  have hp : q*(C*n+1) ≤ bs.length := by
    have h := Nat.le_of_mul_le_mul_left (hbound.trans hpack') hk
    omega
  let f : α → Fin n := fun a => if h : a ∈ s then s.equivFin ⟨a,h⟩ else ⟨0,hpos⟩
  have hf : Set.InjOn f {a | a ∈ q15 cs} := by
    intro a ha b hb he
    have ha' : a ∈ s := List.mem_toFinset.mpr ha
    have hb' : b ∈ s := List.mem_toFinset.mpr hb
    simp only [f, dif_pos ha', dif_pos hb'] at he
    exact congrArg Subtype.val (s.equivFin.injective he)
  let bs' := bs.map (List.map f)
  have hf' : q0 bs'.flatten := by
    change q0 (bs.map (List.map f)).flatten
    rw [q78]
    exact (hd.free.map_on f hf).sublist (hsub.map f)
  have hw (b : List (Fin n)) (hb : b ∈ bs') : C < b.length ∧ b.Nodup := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hlen,hnd⟩ := hbs a ha
    refine ⟨by simp [hlen,k], (List.nodup_map_iff_inj_on hnd).mpr ?_⟩
    intro x hx y hy he
    exact hf
      (hsub.subset (List.mem_flatten.mpr ⟨a,ha,hx⟩))
      (hsub.subset (List.mem_flatten.mpr ⟨a,ha,hy⟩)) he
  obtain ⟨w, hw', hnc⟩ := q76 hf' hw (by simpa [bs'] using hp)
  exact ⟨n,w,hw',hnc⟩

end OMA.Mo504646

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504646.main) := by
  intro h
  obtain ⟨C, _, hall⟩ := h
  obtain ⟨n, w, hfree, hn⟩ := OMA.Mo504646.q79 C
  obtain ⟨f, hf⟩ := hall w.length n w.get (OMA.Mo504646.q74 hfree)
  exact hn f (OMA.Mo504646.q75 w f hf)
