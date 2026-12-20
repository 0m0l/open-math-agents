import OMAStatements.S_mo_455015
import Mathlib

-- Problem: mo-455015
-- Upstream: https://mathoverflow.net/questions/455015
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_455015
open OMA.S_mo_455015

lemma fzero (m k : ℕ) (h : m < k) : fall m k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [fall]
    by_cases e : m = k
    · simp [e]
    · rw [ih (by omega), zero_mul]

lemma fpos (m k : ℕ) (h : k ≤ m) : 0 < fall m k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall]
    exact mul_pos (ih (by omega)) (sub_pos.mpr (by exact_mod_cast h))

variable {n : ℕ} {p q : Fin n → ℕ}

lemma entry (i j : Fin n) (h : q i + (n - 1 - i.val) < p j + (n - 1 - j.val)) :
    altMat n p (partEval q) i j = 0 := by
  simpa [altMat, partEval] using fzero _ _ h

lemma vanish (hp : IsPartition n p) (hq : IsPartition n q) (h : ¬ PartLe p q) :
    shiftedSchur n p (partEval q) = 0 := by
  unfold PartLe at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  unfold shiftedSchur
  rw [Matrix.det_apply, Finset.sum_eq_zero, zero_div]
  intro σ _
  have hex : ∃ j, j ≤ i ∧ i ≤ σ j := by
    by_contra! hn
    let f : Fin n → ℕ := fun j => if j ≤ i then 1 else 0
    have hl : ∑ j, f j < ∑ j, f (σ j) := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j ≤ i
        · simp [f, hj, (hn j hj).le]
        · simp [f, hj]
      · have ht : ¬ σ.symm i ≤ i := fun e => (lt_irrefl i) (by simpa using hn _ e)
        exact ⟨σ.symm i, Finset.mem_univ _, by simp [f, ht]⟩
    rw [Equiv.sum_comp] at hl
    exact (lt_irrefl _) hl
  obtain ⟨j, hj, hk⟩ := hex
  have a := hp j i hj
  have b := hq i _ hk
  rw [Finset.prod_eq_zero (f := fun t => altMat n p (partEval q) (σ t) t) (Finset.mem_univ j) (entry (p := p) (q := q) (σ j) j (by omega)),
    smul_zero]

lemma diag (hp : IsPartition n p) : 0 < shiftedSchur n p (partEval p) := by
  have ht : (altMat n p (partEval p)).IsUpperTriangular := by
    intro i j h
    change j < i at h
    have := hp j i h.le
    apply entry
    omega
  unfold shiftedSchur
  rw [Matrix.det_of_isUpperTriangular ht]
  apply div_pos
  · apply Finset.prod_pos
    intro i _
    simpa [altMat, partEval] using fpos _ _ (le_refl (p i + (n - 1 - i.val)))
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    split
    · rename_i h
      have := hp i j h.le
      apply sub_pos.mpr
      unfold partEval
      exact_mod_cast (show p j + (n - 1 - j.val) < p i + (n - 1 - i.val) by omega)
    · exact one_pos

lemma isolate (S : Finset (Fin n → ℕ)) (hs : ∀ r ∈ S, IsPartition n r)
    (c : (Fin n → ℕ) → ℚ) (q : Fin n → ℕ)
    (hz : ∀ t ∈ S, PartLe t q → ∑ r ∈ S, c r * shiftedSchur n r (partEval t) = 0)
    (hq : q ∈ S) : c q = 0 := by
  classical
  by_contra hn
  let T := S.filter fun t => PartLe t q ∧ c t ≠ 0
  have ht : T.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, fun _ => le_rfl, hn⟩⟩
  obtain ⟨t, hmem, hmin⟩ := Finset.exists_min_image T partSize ht
  obtain ⟨hts, htq, hct⟩ := Finset.mem_filter.mp hmem
  have e := hz t hts htq
  rw [Finset.sum_eq_single_of_mem t hts] at e
  · exact (mul_ne_zero hct (diag (hs t hts)).ne') e
  intro r hr hne
  by_cases h : PartLe r t
  · by_cases hc : c r = 0
    · rw [hc, zero_mul]
    have hm := hmin r (Finset.mem_filter.mpr ⟨hr, fun i => (h i).trans (htq i), hc⟩)
    have hex : ∃ i, r i < t i := by
      by_contra! h'
      exact hne (funext fun i => le_antisymm (h i) (h' i))
    obtain ⟨i, hi⟩ := hex
    exact False.elim (hm.not_gt (Finset.sum_lt_sum (fun j _ => h j)
      ⟨i, Finset.mem_univ _, hi⟩))
  · rw [vanish (hs r hr) (hs t hts) h, mul_zero]

lemma two (a b : ℕ) (x : Fin 2 → ℚ) :
    shiftedSchur 2 (pairPart a b) x =
    (fall (x 0 + 1) (a + 1) * fall (x 1) b -
     fall (x 0 + 1) b * fall (x 1) (a + 1)) / (x 0 + 1 - x 1) := by
  norm_num [shiftedSchur, Matrix.det_fin_two, altMat, vandProd, Fin.prod_univ_two, pairPart]

lemma first (x : Fin 2 → ℚ) (h : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 1 0) x = x 0 + x 1 := by
  rw [two, div_eq_iff (sub_ne_zero.mpr h)]
  norm_num [fall]
  ring

lemma pieri (a b : ℕ) (hab : b ≤ a) (x : Fin 2 → ℚ) (h : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 1 0) x * shiftedSchur 2 (pairPart a b) x =
      ((a + b : ℕ) : ℚ) * shiftedSchur 2 (pairPart a b) x +
      shiftedSchur 2 (pairPart (a + 1) b) x +
      (if b < a then shiftedSchur 2 (pairPart a (b + 1)) x else 0) := by
  have e : (if b < a then shiftedSchur 2 (pairPart a (b + 1)) x else 0) =
      shiftedSchur 2 (pairPart a (b + 1)) x := by
    split
    · rfl
    · obtain rfl : b = a := by omega
      simp [two]
  rw [first x h, e]
  simp only [two, fall, Nat.cast_add, Nat.cast_one]
  ring

lemma expansion0 : ∀ x : Fin 2 → ℚ, x 0 + 1 ≠ x 1 →
        shiftedSchur 2 (pairPart 1 1) x * shiftedSchur 2 (pairPart 1 1) x =
          2 * shiftedSchur 2 (pairPart 1 1) x +
          shiftedSchur 2 (pairPart 2 1) x +
          shiftedSchur 2 (pairPart 2 2) x := by
  intro x h
  have hd := sub_ne_zero.mpr h
  norm_num [two, fall]
  field_simp
  ring

lemma expansion1 : ∀ x : Fin 2 → ℚ, x 0 + 1 ≠ x 1 →
        shiftedSchur 2 (pairPart 2 0) x * shiftedSchur 2 (pairPart 1 1) x =
          3 * shiftedSchur 2 (pairPart 2 1) x +
          shiftedSchur 2 (pairPart 3 1) x := by
  intro x h
  have hd := sub_ne_zero.mpr h
  norm_num [two, fall]
  field_simp
  ring

lemma expansion2 : ∀ x : Fin 2 → ℚ, x 0 + 1 ≠ x 1 →
        shiftedSchur 2 (pairPart 2 0) x * shiftedSchur 2 (pairPart 2 0) x =
          2 * shiftedSchur 2 (pairPart 2 0) x +
          shiftedSchur 2 (pairPart 2 1) x +
          4 * shiftedSchur 2 (pairPart 3 0) x +
          shiftedSchur 2 (pairPart 2 2) x +
          shiftedSchur 2 (pairPart 3 1) x +
          shiftedSchur 2 (pairPart 4 0) x := by
  intro x h
  have hd := sub_ne_zero.mpr h
  norm_num [two, fall]
  field_simp
  ring

end OMA.Aux_mo_455015

open OMA.S_mo_455015 OMA.Aux_mo_455015

theorem OMA.solution : type_of% @OMA.S_mo_455015.main := by
  refine ⟨fun _ _ _ hp hq => ⟨vanish hp hq, diag hp⟩, ?_, ⟨first, ?_⟩,
    expansion0, ?_, expansion1, ?_, expansion2, ?_⟩
  · intro n p q S c hp hq hs he
    constructor
    · intro r hr hn
      have hh : PartLe p r ∧ PartLe q r := by
        by_contra hb
        apply hn
        apply isolate S hs c r _ hr
        intro t ht htr
        rw [← he t (hs t ht)]
        by_cases h : PartLe p t
        · have h' : ¬ PartLe q t := fun k =>
            hb ⟨fun i => (h i).trans (htr i), fun i => (k i).trans (htr i)⟩
          rw [vanish hq (hs t ht) h', mul_zero]
        · rw [vanish hp (hs t ht) h, zero_mul]
      exact ⟨hh.1, hh.2, max_le (Finset.sum_le_sum fun i _ => hh.1 i)
        (Finset.sum_le_sum fun i _ => hh.2 i)⟩
    · intro d hd r hr
      apply sub_eq_zero.mp
      apply isolate S hs (fun t => d t - c t) r _ hr
      intro t ht _
      simp only [sub_mul, Finset.sum_sub_distrib, ← hd t (hs t ht), ← he t (hs t ht), sub_self]
  · intro a b hab
    refine ⟨pieri a b hab, ?_⟩
    simp only [IsKlyachkoShifted2]
    omega
  all_goals
    intro i j hij
    simp only [IsKlyachkoShifted2, Prod.mk.injEq]
    omega
