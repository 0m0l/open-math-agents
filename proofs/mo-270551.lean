import OMAStatements.S_mo_270551
import Mathlib
open OMA.S_mo_270551
private lemma bound {A : Type*} (l : List A) (f : A → ℕ) {a : A} (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons h t ih =>
    simp only [List.mem_cons] at ha
    simp only [List.map_cons, List.sum_cons]
    rcases ha with rfl | ht
    · omega
    · specialize ih ht; omega
private lemma both {A : Type*} (l : List A) (f : A → ℕ) {a b : A} (hab : b ≠ a) (ha : a ∈ l) (hb : b ∈ l) : f a + f b ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons h t ih =>
    simp only [List.mem_cons] at ha hb
    simp only [List.map_cons, List.sum_cons]
    rcases ha with rfl | ha
    · rcases hb with e | hb
      · contradiction
      · have := bound t f hb; omega
    · rcases hb with rfl | hb
      · have := bound t f ha; omega
      · specialize ih ha hb; omega
theorem OMA.solution : type_of% @OMA.S_mo_270551.main := by
  intro V x y c l hx hy diag dom add i hi pos
  constructor
  · intro h
    by_contra hn
    have hz : ∀ a ∈ l, (c a).coeff i = 0 := by
      intro a ha
      have hle := bound l (fun t => (c t).coeff a) ha
      have hd := diag a (dom a ha)
      apply h a (dom a ha) _ (fun e => hn (e ▸ ha))
      rw [add]; omega
    have he : (l.map (fun a => (c a).coeff i)).sum = 0 := by
      apply List.sum_eq_zero
      simpa using hz
    rw [add, he] at pos
    omega
  · intro j hj ne hli pj eq hlj
    have h := both l (fun t => (c t).coeff j) ne hli hlj
    have hd := diag j hj
    rw [← add] at h
    omega
