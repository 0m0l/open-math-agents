import OMAReductions.R_mo_456293_R1

-- Step mo-456293.R1.H1: d is symmetric. Reversing the sign of every step is a bijection between walks
-- of length k ending at v and walks ending at -v, so walks n k (-v) = walks n k v term by term,
-- hence G n (-v) = G n v (no summability needed), and x - y = -(y - x).

namespace OMA.MO456293

open OMA.S_mo_456293

def flip {n : ℕ} (s : Fin n × Bool) : Fin n × Bool := (s.1, !s.2)

lemma step_flip {n : ℕ} (s : Fin n × Bool) : step (flip s) = -step s := by
  rcases s with ⟨i, b⟩
  cases b <;> simp [step, flip, Pi.single_neg]

lemma flip_flip {n : ℕ} (s : Fin n × Bool) : flip (flip s) = s := by
  rcases s with ⟨i, b⟩
  simp [flip]

lemma walks_neg (n k : ℕ) (x : Fin n → ℤ) : walks n k (-x) = walks n k x := by
  unfold walks
  have hsum : ∀ w : Fin k → Fin n × Bool, ∑ j, step (flip (w j)) = -∑ j, step (w j) := by
    intro w
    simp [step_flip, Finset.sum_neg_distrib]
  refine Finset.card_nbij' (fun w => flip ∘ w) (fun w => flip ∘ w) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hw ⊢
    simp only [Function.comp_apply, hsum, hw, neg_neg]
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hw ⊢
    simp only [Function.comp_apply, hsum, hw]
  · intro w _
    funext j
    simp [flip_flip]
  · intro w _
    funext j
    simp [flip_flip]

lemma G_neg (n : ℕ) (v : Fin n → ℤ) : G n (-v) = G n v := by
  unfold G
  congr 1
  funext k
  rw [walks_neg]

end OMA.MO456293

theorem OMA.solution : OMA.R_mo_456293_R1.H1 := by
  unfold OMA.R_mo_456293_R1.H1
  intro n _ x y
  unfold OMA.S_mo_456293.d
  by_cases h : x = y
  · subst h
    simp
  · rw [if_neg h, if_neg (Ne.symm h), ← neg_sub y x, OMA.MO456293.G_neg]
