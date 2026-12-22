import OMAStatements.S_arxiv_2509_24252
import Mathlib
open OMA.S_arxiv_2509_24252

private def win (a b : List ℕ) := ∃ k, a.count k < b.count k ∧ ∀ j > k, a.count j = b.count j

private lemma sc (a : List ℕ) (k : ℕ) : (sortDesc a).count k = a.count k := (List.perm_insertionSort _ _).count_eq k

private lemma countWinAux {a b : List ℕ} (ha : a.Pairwise (· ≥ ·)) (hb : b.Pairwise (· ≥ ·)) (h : a < b) : win a b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact (lt_irrefl _ h).elim
    | cons y ys => refine ⟨y, by simp, ?_⟩; intro j hj; simp [List.count_eq_zero.mpr (show j ∉ y::ys by intro hm; rcases List.mem_cons.mp hm with e|e; omega; exact (not_le_of_gt hj) ((List.pairwise_cons.mp hb).1 j e))] 
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      rcases List.cons_lt_cons_iff.mp h with hxy|⟨rfl,h'⟩
      · have zero : ∀ j > x, (x::xs).count j = 0 := by
          intro j hj; apply List.count_eq_zero.mpr; intro hm; rcases List.mem_cons.mp hm with e|e; omega; exact (not_le_of_gt hj) ((List.pairwise_cons.mp ha).1 j e)
        refine ⟨y, by simp [zero y hxy], ?_⟩
        intro j hj; rw [zero j (lt_trans hxy hj), List.count_eq_zero.mpr]; intro hm; rcases List.mem_cons.mp hm with e|e; omega; exact (not_le_of_gt hj) ((List.pairwise_cons.mp hb).1 j e)
      · obtain ⟨k,hk,H⟩ := ih (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2 h'
        exact ⟨k, by simpa [List.count_cons] using hk, fun j hj => by simp [List.count_cons,H j hj]⟩

private lemma forward {a b : List ℕ} (h : sortDesc a < sortDesc b) : win a b := by
  have t : win (sortDesc a) (sortDesc b) := countWinAux (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _) h
  simpa only [win, sc] using t

private lemma backward {a b : List ℕ} (h : win a b) : sortDesc a < sortDesc b := by
  obtain ⟨k,hk,H⟩ := h
  rcases lt_trichotomy (sortDesc a) (sortDesc b) with t|t|t
  · exact t
  · have := congrArg (List.count k) t; simp only [sc] at this; omega
  · obtain ⟨j,hj,J⟩ := forward t
    rcases lt_trichotomy j k with q|rfl|q
    · specialize J k q; omega
    · omega
    · specialize H j q; omega

private lemma weave {ι : Type} (p : ι → Bool) (a b : ι → ℕ) (l : List ι)
    (h : (l.filter p).map a ≤ (l.filter p).map b) (g : (l.filter (fun i => !(p i))).map a ≤ (l.filter (fun i => !(p i))).map b) : l.map a ≤ l.map b := by
  have CL (x y : ℕ) (l m : List ℕ) : x::l ≤ y::m ↔ x < y ∨ x = y ∧ l ≤ m := by
    rw [le_iff_lt_or_eq, List.cons_lt_cons_iff, List.cons.injEq, le_iff_lt_or_eq]; tauto
  induction l with
  | nil => simp
  | cons i l ih =>
    cases e : p i <;> simp [e] at h g ⊢ <;> apply (CL _ _ _ _).mpr
    · rcases (CL _ _ _ _).mp g with t|⟨t,u⟩
      · exact Or.inl t
      · exact Or.inr ⟨t,ih h u⟩
    · rcases (CL _ _ _ _).mp h with t|⟨t,u⟩
      · exact Or.inl t
      · exact Or.inr ⟨t,ih u g⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24252.main := by
  intro n A a b h g
  have splitC (f : Fin n → ℕ) (k : ℕ) : (List.ofFn f).count k = (restr f A).count k + (restr f Aᶜ).count k := by
    rw [List.ofFn_eq_map]; unfold restr
    induction List.finRange n with
    | nil => simp
    | cons i l ih => by_cases e : i ∈ A <;> simp [e,List.count_cons,ih] <;> omega
  have info {x y : List ℕ} (d : desLE x y) : win x y ∨ ((∀ k, x.count k = y.count k) ∧ x ≤ y) := by
    rcases d with d|⟨d,r⟩; exact Or.inl (forward d); exact Or.inr ⟨fun k => by simpa only [sc] using congrArg (List.count k) d,le_of_lt_or_eq r⟩
  rcases info h with ⟨k,hk,H⟩|⟨H,r⟩ <;> rcases info g with ⟨j,hj,J⟩|⟨J,s⟩
  · left; apply backward; refine ⟨max k j, ?_, ?_⟩
    · rcases lt_trichotomy k j with q|rfl|q <;> simp only [splitC] <;> grind
    · intro i hi; simp only [splitC]; grind
  · left; apply backward; refine ⟨k,by simp only [splitC]; grind,fun i hi => by simp only [splitC]; grind⟩
  · left; apply backward; refine ⟨j,by simp only [splitC]; grind,fun i hi => by simp only [splitC]; grind⟩
  · right; constructor
    · apply le_antisymm <;> apply le_of_not_gt <;> intro contra <;> obtain ⟨k,hk,_⟩ := forward contra <;> simp only [splitC] at hk <;> grind
    · apply lt_or_eq_of_le; simp only [List.ofFn_eq_map]; apply weave (fun i => decide (i ∈ A)); exact r; simpa [restr] using s
