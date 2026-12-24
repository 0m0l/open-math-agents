import OMAStatements.S_oeis_a383586

-- Reduction oeis-a383586.R1 of A383586: a(n) is the minimum sum of a nonnegative integer 4-tuple that takes n moves to reach a 0 component, where a move picks two compone
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Diameters 0, 1 and 2 proved; diameters 3 to 10 left as two steps

Proved here, for every pair with d <= 2:
* d = 0: four entries summing to 3 contain a zero; for S > 3 the state (1,1,1,S-3) has none.
* d = 1: one move zeroes entry j iff a_j = a_i for some i /= j, so a state is emptied within one
  move iff it has a zero or a repeated entry. Four distinct positive entries sum to at least 10,
  so every state of sum 9 is; for S >= 10 the state (1,2,3,S-6) is not.
* d = 2: emptiability is invariant under relabeling the vessels (`perm_ce`), so a state of sum
  19 may be sorted; the sorted states are enumerated and each one gets an explicit two-move
  certificate (a move after which two entries coincide). For S >= 20 the state (1,4,6,S-11)
  cannot be emptied within two moves (all 2-move sequences checked symbolically), except at
  S = 21, 23, 29, where (1,4,7,9), (2,3,7,11), (1,4,7,17) are used.

Left open:
* `H1`: the listed sums 39, 86, ..., 17496 have exact diameters 3, ..., 10 (a finite check per
  pair; the larger ones are far beyond a kernel enumeration).
* `H2`: no larger sum has exact diameter d, for d = 3, ..., 10 (needs, for every larger sum, a
  state needing more than d moves).
-/

namespace OMA.R_oeis_a383586_R1
open OMA.S_oeis_a383586

lemma total_eq (a : State) : total a = a 0 + a 1 + a 2 + a 3 := by
  simp [total, Fin.sum_univ_four]

lemma d0_at : diameterAtMost 3 0 := by
  intro a ha
  rw [total_eq] at ha
  show hasZero a
  by_contra h
  simp only [hasZero, not_exists] at h
  have := h 0; have := h 1; have := h 2; have := h 3
  omega

lemma not_d0 (S : ℕ) (hS : 3 < S) : ¬ diameterAtMost S 0 := by
  intro h
  have h' := h ![1, 1, 1, S - 3] (by rw [total_eq]; simp; omega)
  change hasZero _ at h'
  obtain ⟨i, hi⟩ := h'
  fin_cases i <;> simp at hi <;> omega

lemma d1_at : diameterAtMost 9 1 := by
  intro a ha
  rw [total_eq] at ha
  simp only [canEmptyWithin]
  by_cases hz : hasZero a
  · exact Or.inl hz
  right
  simp only [hasZero, not_exists] at hz
  have key : ∃ i j : Fin 4, i ≠ j ∧ a i = a j := by
    by_contra hne
    push Not at hne
    have := hne 0 1 (by decide); have := hne 0 2 (by decide); have := hne 0 3 (by decide)
    have := hne 1 2 (by decide); have := hne 1 3 (by decide); have := hne 2 3 (by decide)
    have := hz 0; have := hz 1; have := hz 2; have := hz 3
    omega
  obtain ⟨i, j, hij, he⟩ := key
  refine ⟨_, ⟨i, j, hij, he.le, rfl⟩, j, ?_⟩
  simp [he]

lemma not_d1 (S : ℕ) (hS : 9 < S) : ¬ diameterAtMost S 1 := by
  intro h
  have h' := h ![1, 2, 3, S - 6] (by rw [total_eq]; simp; omega)
  simp only [canEmptyWithin, hasZero, pour] at h'
  rcases h' with ⟨k, hk⟩ | ⟨b, ⟨i, j, hij, hle, rfl⟩, k, hk⟩
  · fin_cases k <;> simp at hk <;> omega
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Function.update_apply] at hk hle hij <;> omega

set_option maxHeartbeats 8000000 in
lemma not_ce2 (w y z x : ℕ)
    (hgood : (w = 1 ∧ y = 4 ∧ z = 6 ∧ 9 ≤ x ∧ x ≠ 10 ∧ x ≠ 12 ∧ x ≠ 18) ∨
      (w = 1 ∧ y = 4 ∧ z = 7 ∧ (x = 9 ∨ x = 17)) ∨ (w = 2 ∧ y = 3 ∧ z = 7 ∧ x = 11)) :
    ¬ canEmptyWithin 2 ![w, y, z, x] := by
  simp only [canEmptyWithin, hasZero, pour]
  rintro (⟨k, hk⟩ | ⟨b, ⟨i, j, hij, hle, rfl⟩, ⟨k, hk⟩ | ⟨c, ⟨i', j', hij', hle', rfl⟩, k, hk⟩⟩)
  · fin_cases k <;> simp at hk <;> omega
  · fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases k <;> simp at hk hle <;> omega
  · fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases i' <;> fin_cases j' <;>
      simp at hij' <;> fin_cases k <;>
      simp [Function.update_apply] at hk hle hle' <;> omega

lemma not_d2 (S : ℕ) (hS : 19 < S) : ¬ diameterAtMost S 2 := by
  intro h
  by_cases h21 : S = 21
  · subst h21; exact not_ce2 1 4 7 9 (by omega) (h _ (by rw [total_eq]; simp))
  by_cases h23 : S = 23
  · subst h23; exact not_ce2 2 3 7 11 (by omega) (h _ (by rw [total_eq]; simp))
  by_cases h29 : S = 29
  · subst h29; exact not_ce2 1 4 7 17 (by omega) (h _ (by rw [total_eq]; simp))
  exact not_ce2 1 4 6 (S - 11) (by omega) (h _ (by rw [total_eq]; simp; omega))

lemma perm_ce (d : ℕ) : ∀ (c : State) (σ : Equiv.Perm (Fin 4)),
    canEmptyWithin d c → canEmptyWithin d (c ∘ σ) := by
  induction d with
  | zero =>
    rintro c σ ⟨i, hi⟩
    exact ⟨σ.symm i, by simp [hi]⟩
  | succ d ih =>
    intro c σ h
    rw [canEmptyWithin] at h ⊢
    rcases h with ⟨i, hi⟩ | ⟨b, ⟨i, j, hij, hle, rfl⟩, hb⟩
    · exact Or.inl ⟨σ.symm i, by simp [hi]⟩
    · refine Or.inr ⟨_, ⟨σ.symm i, σ.symm j, by simpa using hij, by simpa using hle, ?_⟩,
        ih _ σ hb⟩
      rw [Function.update_comp_equiv, Function.update_comp_equiv]
      simp

lemma crit (c : State)
    (h : (∃ k : Fin 4, c k = 0) ∨ (∃ k l : Fin 4, k ≠ l ∧ c k = c l) ∨
      ∃ i j : Fin 4, i ≠ j ∧ c i ≤ c j ∧ ∃ k l : Fin 4, k ≠ l ∧
        Function.update (Function.update c i (2 * c i)) j (c j - c i) k =
        Function.update (Function.update c i (2 * c i)) j (c j - c i) l) :
    canEmptyWithin 2 c := by
  rw [canEmptyWithin]
  rcases h with hz | ⟨k, l, hkl, he⟩ | ⟨i, j, hij, hle, k, l, hkl, he⟩
  · exact Or.inl hz
  · refine Or.inr ⟨_, ⟨k, l, hkl, he.le, rfl⟩, ?_⟩
    rw [canEmptyWithin]
    exact Or.inl ⟨l, by simp [he]⟩
  · refine Or.inr ⟨_, ⟨i, j, hij, hle, rfl⟩, ?_⟩
    rw [canEmptyWithin]
    refine Or.inr ⟨_, ⟨k, l, hkl, he.le, rfl⟩, ?_⟩
    exact ⟨l, by rw [Function.update_self, he, Nat.sub_self]⟩

set_option maxHeartbeats 8000000 in
lemma d2_at : diameterAtMost 19 2 := by
  intro a ha
  have hm : Monotone (a ∘ Tuple.sort a) := Tuple.monotone_sort a
  have ht : total (a ∘ Tuple.sort a) = 19 := by
    rw [← ha]; exact Equiv.sum_comp (Tuple.sort a) a
  have key : canEmptyWithin 2 (a ∘ Tuple.sort a) := by
    generalize a ∘ Tuple.sort a = c at hm ht
    rw [total_eq] at ht
    have h01 := hm (show (0 : Fin 4) ≤ 1 by decide)
    have h12 := hm (show (1 : Fin 4) ≤ 2 by decide)
    have h23 := hm (show (2 : Fin 4) ≤ 3 by decide)
    have ec : c = ![c 0, c 1, c 2, c 3] := by
      ext i; fin_cases i <;> rfl
    rw [ec]
    apply crit
    have h3 : c 3 = 19 - c 0 - c 1 - c 2 := by omega
    rw [h3]
    generalize c 0 = x0 at *
    generalize c 1 = x1 at *
    generalize c 2 = x2 at *
    have b0 : x0 ≤ 4 := by omega
    have b1 : x1 ≤ 9 := by omega
    have b2 : x2 ≤ 9 := by omega
    interval_cases x0 <;> interval_cases x1 <;> interval_cases x2 <;> first | omega | decide
  have := perm_ce 2 _ (Tuple.sort a)⁻¹ key
  simpa [Function.comp_assoc] using this

lemma part0 : hasDiameter 3 0 ∧ ∀ S : ℕ, 3 < S → ¬ hasDiameter S 0 :=
  ⟨⟨d0_at, fun e he => absurd he (Nat.not_lt_zero _)⟩, fun S hS h => not_d0 S hS h.1⟩

lemma part1 : hasDiameter 9 1 ∧ ∀ S : ℕ, 9 < S → ¬ hasDiameter S 1 := by
  refine ⟨⟨d1_at, fun e he => ?_⟩, fun S hS h => not_d1 S hS h.1⟩
  rcases e with _ | e
  · exact not_d0 9 (by norm_num)
  · omega

lemma part2 : hasDiameter 19 2 ∧ ∀ S : ℕ, 19 < S → ¬ hasDiameter S 2 := by
  refine ⟨⟨d2_at, fun e he => ?_⟩, fun S hS h => not_d2 S hS h.1⟩
  rcases e with _ | _ | e
  · exact not_d0 19 (by norm_num)
  · exact not_d1 19 (by norm_num)
  · omega

/-- The listed sums for diameters 3 to 10 have exactly that diameter. -/
def H1 : Prop :=
  hasDiameter 39 3 ∧ hasDiameter 86 4 ∧ hasDiameter 204 5 ∧ hasDiameter 472 6 ∧
    hasDiameter 1180 7 ∧ hasDiameter 2876 8 ∧ hasDiameter 6880 9 ∧ hasDiameter 17496 10

/-- No sum beyond the listed one has diameter d, for d = 3 to 10. -/
def H2 : Prop :=
  ∀ S : ℕ, (39 < S → ¬ hasDiameter S 3) ∧ (86 < S → ¬ hasDiameter S 4) ∧
    (204 < S → ¬ hasDiameter S 5) ∧ (472 < S → ¬ hasDiameter S 6) ∧
    (1180 < S → ¬ hasDiameter S 7) ∧ (2876 < S → ¬ hasDiameter S 8) ∧
    (6880 < S → ¬ hasDiameter S 9) ∧ (17496 < S → ¬ hasDiameter S 10)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383586.main := by
  intro h1 h2 p hp
  obtain ⟨g3, g4, g5, g6, g7, g8, g9, g10⟩ := h1
  simp only [conjecturedLastSums, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0
  · exact part1
  · exact part2
  · exact ⟨g3, fun S hS => (h2 S).1 hS⟩
  · exact ⟨g4, fun S hS => (h2 S).2.1 hS⟩
  · exact ⟨g5, fun S hS => (h2 S).2.2.1 hS⟩
  · exact ⟨g6, fun S hS => (h2 S).2.2.2.1 hS⟩
  · exact ⟨g7, fun S hS => (h2 S).2.2.2.2.1 hS⟩
  · exact ⟨g8, fun S hS => (h2 S).2.2.2.2.2.1 hS⟩
  · exact ⟨g9, fun S hS => (h2 S).2.2.2.2.2.2.1 hS⟩
  · exact ⟨g10, fun S hS => (h2 S).2.2.2.2.2.2.2 hS⟩

end OMA.R_oeis_a383586_R1
