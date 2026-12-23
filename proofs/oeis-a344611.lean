import OMAStatements.S_oeis_a344611
import Mathlib

open OMA.S_oeis_a344611

lemma ras2 (a b : ℕ) (t : List ℕ) :
    revAltSum (a :: b :: t) = (-1 : ℤ) ^ t.length * ((b : ℤ) - a) + revAltSum t := by
  unfold revAltSum
  show ∑ i : Fin (t.length + 1 + 1), (-1 : ℤ) ^ (t.length + 1 + 1 - 1 - (i : ℕ)) * ((a :: b :: t).get i : ℤ) = _
  simp only [Fin.sum_univ_succ, List.length_cons, List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
    List.getElem_cons_zero, List.getElem_cons_succ]
  simp only [show ∀ i : ℕ, t.length + 1 + 1 - 1 - (i + 1 + 1) = t.length - 1 - i by omega,
    show t.length + 1 + 1 - 1 - 0 = t.length + 1 by omega, show t.length + 1 + 1 - 1 - (0 + 1) = t.length by omega, pow_succ]
  ring

def P (L : List ℕ) : Prop := L.Pairwise (· ≥ ·) ∧ (∀ x ∈ L, 0 < x) ∧ 0 ≤ revAltSum L

lemma ras_even : ∀ t : List ℕ, t.Pairwise (· ≥ ·) → Even t.length → revAltSum t ≤ 0
  | [], _, _ => by simp [revAltSum]
  | [_], _, h => by simp at h
  | a :: b :: t, hd, he => by
    have he : Even t.length := by simpa [Nat.even_add_one] using he
    have := ras_even t hd.of_cons.of_cons he
    have := List.rel_of_pairwise_cons hd (by simp : b ∈ b :: t)
    rw [ras2, he.neg_one_pow]
    omega

lemma key {a t} (g : P (a :: t)) (h : ¬Even t.length) : ∃ s, t = a :: s := by
  rcases t with _ | ⟨b, s⟩
  · simp at h
  have he : Even s.length := by simpa [Nat.even_add_one] using h
  have := ras_even s g.1.of_cons.of_cons he
  have := List.rel_of_pairwise_cons g.1 (by simp : b ∈ b :: s)
  have := g.2.2
  rw [ras2, he.neg_one_pow] at this
  exact ⟨s, by congr 1; omega⟩

def img : List ℕ → List ℕ
  | [] => [1]
  | a :: t => if Even t.length then (a + 1) :: t else a :: (t ++ [1])

lemma img_P {L} (g : P L) : (img L).Pairwise (· ≥ ·) ∧ (∀ x ∈ img L, 0 < x) := by
  obtain ⟨hd, hp, -⟩ := g
  rcases L with _ | ⟨a, t⟩ <;> simp only [img] <;> [simp; split_ifs] <;>
    simp_all [List.pairwise_append, or_imp, forall_and]
  exacts [fun x hx => (hd.1 x hx).trans a.le_succ, hp]

lemma img_inj {L L'} (g : P L) (g' : P L') (h : img L = img L') : L = L' := by
  rcases L with _ | ⟨a, t⟩ <;> rcases L' with _ | ⟨a', t'⟩ <;> simp only [img] at h
  · rfl
  · split_ifs at h with h1
    · simp at h; have := g'.2.1 a' (by simp); omega
    · obtain ⟨s, rfl⟩ := key g' h1; simp at h
  · split_ifs at h with h1
    · simp at h; have := g.2.1 a (by simp); omega
    · obtain ⟨s, rfl⟩ := key g h1; simp at h
  · split_ifs at h with h1 h2 h2
    · simp_all
    · obtain ⟨s, rfl⟩ := key g' h2
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := List.rel_of_pairwise_cons g.1 List.mem_cons_self
      omega
    · obtain ⟨s, rfl⟩ := key g h1
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := List.rel_of_pairwise_cons g'.1 List.mem_cons_self
      omega
    · simp_all

lemma img_sum (L : List ℕ) : (img L).sum = L.sum + 1 := by
  rcases L with _ | ⟨a, t⟩ <;> simp only [img] <;> [simp; split_ifs] <;> simp <;> ring

lemma img_odd (L : List ℕ) : Odd (img L).length := by
  rcases L with _ | ⟨a, t⟩ <;> simp only [img] <;> [simp; split_ifs] <;> simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a344611.main := by
  intro n
  have g (x : {p : Nat.Partition (2 * n) // 0 ≤ revAltSum (p.parts.sort (· ≥ ·))}) : P (x.1.parts.sort (· ≥ ·)) :=
    ⟨Multiset.pairwise_sort _ _, fun _ h => x.1.parts_pos ((Multiset.mem_sort _).1 h), x.2⟩
  refine Nat.card_le_card_of_injective (fun x => ⟨⟨img (x.1.parts.sort (· ≥ ·)),
    fun h => (img_P (g x)).2 _ (Multiset.mem_coe.1 h), ?_⟩, by simp [img_odd]⟩) fun x y h => ?_
  · rw [Multiset.sum_coe, img_sum, ← Multiset.sum_coe, Multiset.sort_eq, x.1.parts_sum]
  simp only [Subtype.mk.injEq, Nat.Partition.mk.injEq, Multiset.coe_eq_coe] at h
  have := img_inj (g x) (g y) (h.eq_of_pairwise' (img_P (g x)).1 (img_P (g y)).1)
  exact Subtype.ext (Nat.Partition.ext (by rw [← Multiset.sort_eq x.1.parts (· ≥ ·), this, Multiset.sort_eq]))
