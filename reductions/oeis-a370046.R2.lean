import OMAStatements.S_oeis_a370046

/-!
# A growth criterion for OEIS A370046

Write S(k) for the sum of the first k+2 terms. A missing integer forbids a
binary block in every selected term. Counting the remaining binary strings
then gives a fixed power gap above quadratic growth for S(k) (H1). It
therefore suffices to find a subsequence below each such power bound (H2).
The binary counting argument builds on @thehalvo's research notes.
-/

namespace OMA.R_oeis_a370046_R2

open OMA.S_oeis_a370046
open OMA.S_oeis_a370046 renaming next → pick

/-- A missing integer forces the running sums above a fixed power of the index. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → (∀ k, m ∉ terms k) →
    ∃ d > 0, ∃ C > 0, ∀ k : ℕ, (k+2)^(2*d+1) ≤ C * (terms k).sum^d

/-- Each power strictly above quadratic eventually overestimates some running sum,
with any prescribed positive constant factor. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → ∀ C : ℕ, 0 < C →
    ∃ k : ℕ, C * (terms k).sum^d < (k+2)^(2*d+1)

theorem pick_spec {l : List ℕ} (h : ∃ m, (0 < m ∧ m ∉ l ∧ (bin m).IsInfix (bin l.sum))) :
    (0 < pick l ∧ pick l ∉ l ∧ (bin (pick l)).IsInfix (bin l.sum)) ∧ ∀ {y}, (0 < y ∧ y ∉ l ∧ (bin y).IsInfix (bin l.sum)) → pick l ≤ y := by
  exact ⟨Nat.sInf_mem h, fun hy => Nat.sInf_le hy⟩

theorem history (k : ℕ) : 0 < (terms k).sum ∧ ∀ x ∈ terms k, 0 < x ∧ x < (terms k).sum := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have hsum : (0 < (terms k).sum ∧ (terms k).sum ∉ terms k ∧ (bin (terms k).sum).IsInfix (bin (terms k).sum)) :=
      ⟨ih.1, fun hm => (lt_irrefl _ (ih.2 _ hm).2), by simp⟩
    have hp := (pick_spec ⟨_, hsum⟩).1.1
    change 0 < pick (terms k) + (terms k).sum ∧ _
    refine ⟨by omega, ?_⟩
    intro x hx
    change 0 < x ∧ x < pick (terms k) + (terms k).sum
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨hp, Nat.lt_add_of_pos_right ih.1⟩
    · have := ih.2 x hm; omega

theorem least_at (k : ℕ) : (0 < pick (terms k) ∧ pick (terms k) ∉ terms k ∧
      (bin (pick (terms k))).IsInfix (bin (terms k).sum)) ∧
    ∀ {m}, (0 < m ∧ m ∉ terms k ∧ (bin m).IsInfix (bin (terms k).sum)) → pick (terms k) ≤ m := by
  have h := history k
  exact pick_spec ⟨(terms k).sum, h.1, fun hm => (lt_irrefl _ (h.2 _ hm).2), by simp⟩

theorem a_after (k : ℕ) : a (k+3) = pick (terms k) := by simp [a, terms]

theorem mem_at {i k : ℕ} (hi : 0 < i) (hle : i ≤ k+2) : a i ∈ terms k := by
  induction k with
  | zero => interval_cases i <;> norm_num [a,terms]
  | succ k ih =>
    by_cases h : i = k+3
    · subst i; rw [a_after]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem appears_of_member {m k : ℕ} (h : m ∈ terms k) : ∃ n, 1 ≤ n ∧ a n = m := by
  induction k with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨2, by decide, by norm_num [a, terms]⟩
    · exact ⟨1, by decide, by norm_num [a]⟩
  | succ k ih =>
    rcases List.mem_cons.mp h with heq | hold
    · exact ⟨k+3, by omega, (a_after k).trans heq.symm⟩
    · exact ih hold

theorem a_positive {n : ℕ} (hn : 1 ≤ n) : 0 < a n :=
  ((history n).2 _ (mem_at hn (by omega : n ≤ n+2))).1

theorem a_injective : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  have aux {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
    by_cases hj : 3 ≤ j
    · let k := j-3
      have h : j = k+3 := by dsimp [k]; omega
      have he := mem_at hi (by omega : i ≤ k+2)
      rw [h, a_after]
      exact fun heq => (least_at k).1.2.1 (heq ▸ he)
    · have hi' : i = 1 := by omega
      have hj' : j = 2 := by omega
      norm_num [hi', hj', a, terms]
  intro i hi j hj heq
  rcases lt_trichotomy i j with h | h | h
  · exact (aux hi h heq).elim
  · exact h
  · exact (aux hj h heq.symm).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370046.main := by
  intro hgap hgrowth
  refine ⟨fun _ hn => a_positive hn, a_injective, ?_⟩
  intro m hm
  by_contra hno
  have hmiss : ∀ k, m ∉ terms k := fun k hk => hno (appears_of_member hk)
  obtain ⟨d, hd, C, hC, hbound⟩ := hgap m hm hmiss
  obtain ⟨k, hk⟩ := hgrowth d hd C hC
  exact (not_lt_of_ge (hbound k)) hk

end OMA.R_oeis_a370046_R2
