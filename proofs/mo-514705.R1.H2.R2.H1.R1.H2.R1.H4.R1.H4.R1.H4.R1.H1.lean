import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Karpas's theorem by Fourier analysis on the cube. Let `f` be the indicator of the complement of
`F`. A nonmember has at most one element whose removal gives a member, which bounds the downward
edge boundary by the number of nonmembers. Parseval bounds the total boundary from below.
-/

namespace OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1

open Finset

variable {n : ℕ}

/-- The sign of the coordinate `i` at the set `A`. -/
def sg (i : Fin n) (A : Finset (Fin n)) : ℤ := if i ∈ A then -1 else 1

/-- Flip the coordinate `k`. -/
def fl (k : Fin n) (A : Finset (Fin n)) : Finset (Fin n) := if k ∈ A then A.erase k else insert k A

lemma mem_fl (k i : Fin n) (A : Finset (Fin n)) :
    i ∈ fl k A ↔ (if i = k then i ∉ A else i ∈ A) := by
  unfold fl
  by_cases hk : k ∈ A <;> by_cases hi : i = k
  · subst hi; simp [hk]
  · simp [hk, hi]
  · subst hi; simp [hk]
  · simp [hk, hi]

lemma fl_fl (k : Fin n) (A : Finset (Fin n)) : fl k (fl k A) = A := by
  ext i
  rw [mem_fl, mem_fl]
  by_cases hi : i = k <;> simp [hi]

lemma sum_fl (k : Fin n) (g : Finset (Fin n) → ℤ) : ∑ A, g (fl k A) = ∑ A, g A :=
  Function.Bijective.sum_comp (Function.Involutive.bijective (fl_fl k)) g

lemma sg_fl (k i : Fin n) (A : Finset (Fin n)) :
    sg i (fl k A) = if i = k then - sg i A else sg i A := by
  unfold sg
  simp only [mem_fl]
  by_cases hi : i = k <;> by_cases hA : i ∈ A <;> simp [hi, hA]
  all_goals (subst hi; simp [hA])

/-- The Walsh character of `S`. -/
def ch (S A : Finset (Fin n)) : ℤ := ∏ i ∈ S, sg i A

lemma ch_fl (k : Fin n) (S A : Finset (Fin n)) :
    ch S (fl k A) = if k ∈ S then - ch S A else ch S A := by
  unfold ch
  by_cases hk : k ∈ S
  · rw [if_pos hk, ← mul_prod_erase S _ hk, ← mul_prod_erase S (fun i => sg i A) hk, sg_fl,
      if_pos rfl, neg_mul]
    congr 2
    refine prod_congr rfl fun i hi => ?_
    rw [sg_fl, if_neg (ne_of_mem_erase hi)]
  · rw [if_neg hk]
    refine prod_congr rfl fun i hi => ?_
    have hik : i ≠ k := by
      rintro rfl
      exact hk hi
    rw [sg_fl, if_neg hik]

/-- The unnormalized Fourier coefficient. -/
def ft (f : Finset (Fin n) → ℤ) (S : Finset (Fin n)) : ℤ := ∑ A, f A * ch S A

lemma orth (A B : Finset (Fin n)) :
    ∑ S, ch S A * ch S B = if A = B then (2 : ℤ) ^ n else 0 := by
  have h : ∑ S, ch S A * ch S B = ∏ i : Fin n, (1 + sg i A * sg i B) := by
    rw [Finset.prod_one_add, powerset_univ]
    exact sum_congr rfl fun S _ => prod_mul_distrib.symm
  rw [h]
  split_ifs with hAB
  · subst hAB
    have : ∀ i : Fin n, 1 + sg i A * sg i A = 2 := by
      intro i; unfold sg; split_ifs <;> norm_num
    simp [this]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ A ↔ i ∈ B) := by
      by_contra! hc
      exact hAB (Finset.ext hc)
    refine prod_eq_zero (mem_univ i) ?_
    unfold sg
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp_all

lemma parseval (f : Finset (Fin n) → ℤ) : ∑ S, ft f S ^ 2 = 2 ^ n * ∑ A, f A ^ 2 := by
  have h : ∀ S, ft f S ^ 2 = ∑ A, ∑ B, f A * f B * (ch S A * ch S B) := by
    intro S
    rw [ft, sq, sum_mul_sum]
    exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by ring
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, orth]
  simp
  ring

lemma ft_deriv (f : Finset (Fin n) → ℤ) (k : Fin n) (S : Finset (Fin n)) :
    ft (fun A => f A - f (fl k A)) S = if k ∈ S then 2 * ft f S else 0 := by
  have h : ∑ A, f (fl k A) * ch S A = ∑ A, f A * ch S (fl k A) := by
    rw [← sum_fl k]
    simp only [fl_fl]
  unfold ft
  simp only [sub_mul, sum_sub_distrib]
  rw [h]
  simp only [ch_fl]
  split_ifs
  · simp only [mul_neg, sum_neg_distrib]; ring
  · ring

lemma energy (f : Finset (Fin n) → ℤ) :
    2 ^ n * ∑ k, ∑ A, (f A - f (fl k A)) ^ 2 = ∑ S, 4 * (S.card : ℤ) * ft f S ^ 2 := by
  rw [mul_sum]
  simp_rw [← parseval (fun A => f A - f (fl _ A)), ft_deriv]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have : ∀ k : Fin n, (if k ∈ S then 2 * ft f S else 0) ^ 2 =
      if k ∈ S then 4 * ft f S ^ 2 else 0 := by
    intro k; split_ifs <;> ring
  simp_rw [this]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  ring

/-- The degree two spectral estimate. -/
lemma spectral (f : Finset (Fin n) → ℤ) :
    8 * (2 ^ n * ∑ A, f A ^ 2) ≤
      2 ^ n * ∑ k, ∑ A, (f A - f (fl k A)) ^ 2 + 8 * ft f ∅ ^ 2 + 4 * ∑ k, ft f {k} ^ 2 := by
  have e0 : ft f ∅ ^ 2 = ∑ S, if S = ∅ then ft f S ^ 2 else 0 := by simp
  have e1 : ∑ k, ft f {k} ^ 2 = ∑ S, ∑ k : Fin n, if S = {k} then ft f S ^ 2 else 0 := by
    rw [sum_comm]; simp
  rw [energy, ← parseval, e0, e1, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have hsq := sq_nonneg (ft f S)
  have hs0 : 0 ≤ ∑ k : Fin n, if S = {k} then ft f S ^ 2 else 0 :=
    sum_nonneg fun k _ => by split_ifs <;> simp [hsq]
  rcases Nat.lt_or_ge S.card 2 with hc | hc
  · have hc' : S.card = 0 ∨ S.card = 1 := by omega
    rcases hc' with hc' | hc'
    · have := card_eq_zero.mp hc'
      rw [if_pos this, hc']
      push_cast
      linarith
    · obtain ⟨j, rfl⟩ := card_eq_one.mp hc'
      have hj : (∑ k : Fin n, if ({j} : Finset (Fin n)) = {k} then ft f {j} ^ 2 else 0) =
          ft f {j} ^ 2 := by
        simp [singleton_inj]
      rw [hj, if_neg (singleton_ne_empty j), hc']
      push_cast
      linarith
  · have hc2 : (2 : ℤ) ≤ S.card := by exact_mod_cast hc
    have := mul_le_mul_of_nonneg_right hc2 hsq
    have h3 : (0 : ℤ) ≤ if S = ∅ then ft f S ^ 2 else 0 := by split_ifs <;> simp [hsq]
    linarith

/-- A flip-invariant sum is twice its half over the sets that contain `k`. -/
lemma half (k : Fin n) (g : Finset (Fin n) → ℤ) (hg : ∀ A, g (fl k A) = g A) :
    ∑ A, g A = 2 * ∑ A, if k ∈ A then g A else 0 := by
  have h1 : ∑ A, (if k ∈ A then 0 else g A) = ∑ A, if k ∈ A then g A else 0 := by
    rw [← sum_fl k]
    refine sum_congr rfl fun A _ => ?_
    have hm : k ∈ fl k A ↔ k ∉ A := by rw [mem_fl]; simp
    by_cases hA : k ∈ A
    · rw [if_neg (by rw [hm]; exact not_not.mpr hA), if_pos hA, hg]
    · rw [if_pos (hm.mpr hA), if_neg hA]
  have h2 : ∑ A, g A = ∑ A, (if k ∈ A then g A else 0) + ∑ A, (if k ∈ A then 0 else g A) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun A _ => by split_ifs <;> simp
  rw [h2, h1]; ring

theorem karpas (F : Finset (Finset (Fin n))) (hn : 0 < n) (hU : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hF : 2 ^ n ≤ 2 * F.card) :
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  by_contra! hno
  let f : Finset (Fin n) → ℤ := fun A => if A ∈ F then 0 else 1
  have f0 : ∀ A, 0 ≤ f A := fun A => by simp only [f]; split_ifs <;> simp
  have fsq : ∀ A, f A ^ 2 = f A := fun A => by simp only [f]; split_ifs <;> simp
  set g : ℤ := ∑ A, f A with hg
  let a : Fin n → ℤ := fun k => ∑ A, f A * (- sg k A)
  -- the number of nonmembers
  have hgF : g = 2 ^ n - F.card := by
    have h1 : g = ∑ A : Finset (Fin n), ((1 : ℤ) - if A ∈ F then 1 else 0) := by
      refine sum_congr rfl fun A _ => ?_
      simp only [f]; split_ifs <;> simp
    rw [h1, sum_sub_distrib]
    simp
  have hg2 : 2 * g ≤ 2 ^ n := by
    have : (2 : ℤ) ^ n ≤ 2 * F.card := by exact_mod_cast hF
    linarith
  have hg0 : 0 ≤ g := sum_nonneg fun A _ => f0 A
  -- every coordinate has positive bias
  have apos : ∀ k, 0 < a k := by
    intro k
    have hz : ∑ A, sg k A = 0 := by
      have h := sum_fl k (fun A => sg k A)
      simp only [sg_fl, if_true, sum_neg_distrib] at h
      linarith
    have h1 : a k = ∑ A, (if A ∈ F then sg k A else 0) - ∑ A, sg k A := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun A _ => ?_
      simp only [f]; split_ifs <;> simp
    have h2 : ∑ A, (if A ∈ F then sg k A else 0) = F.card - 2 * (F.filter (k ∈ ·)).card := by
      rw [sum_ite_mem, univ_inter]
      have : ∀ A, sg k A = 1 - 2 * (if k ∈ A then 1 else 0) := by
        intro A; unfold sg; split_ifs <;> norm_num
      simp_rw [this]
      rw [sum_sub_distrib, ← mul_sum, sum_boole]
      simp
    have h3 : (2 : ℤ) * (F.filter (k ∈ ·)).card < F.card := by exact_mod_cast hno k
    rw [h1, h2, hz]
    linarith
  have ale : ∀ k, a k ≤ g := by
    intro k
    refine sum_le_sum fun A _ => ?_
    have := f0 A
    unfold sg; split_ifs <;> linarith
  -- the downward boundary
  let D : Fin n → ℤ := fun k => ∑ A, if k ∈ A then f A * (1 - f (fl k A)) else 0
  have hT : ∀ k, ∑ A, (f A - f (fl k A)) ^ 2 = 4 * D k - 2 * a k := by
    intro k
    have e1 : ∑ A, (f A - f (fl k A)) ^ 2 =
        ∑ A, f A + ∑ A, f (fl k A) - 2 * ∑ A, f A * f (fl k A) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun A _ => ?_
      have h1 := fsq A
      have h2 := fsq (fl k A)
      linear_combination h1 + h2
    have e2 := half k (fun A => f A * f (fl k A)) (fun A => by simp only [fl_fl]; ring)
    have e3 : D k = ∑ A, (if k ∈ A then f A else 0) -
        ∑ A, if k ∈ A then f A * f (fl k A) else 0 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun A _ => by split_ifs <;> ring
    have e4 : a k = 2 * ∑ A, (if k ∈ A then f A else 0) - ∑ A, f A := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun A _ => ?_
      unfold sg; split_ifs <;> ring
    rw [e1, sum_fl k f, e2, e3, e4]
    ring
  have hD : ∑ k, D k ≤ g := by
    simp only [D]
    rw [sum_comm]
    refine sum_le_sum fun A _ => ?_
    by_cases hA : A ∈ F
    · simp [f, hA]
    have fA : f A = 1 := by simp [f, hA]
    rw [fA]
    have e : ∀ k, (if k ∈ A then 1 * (1 - f (fl k A)) else 0) =
        if k ∈ A ∧ A.erase k ∈ F then (1 : ℤ) else 0 := by
      intro k
      by_cases hk : k ∈ A
      · by_cases hk' : A.erase k ∈ F <;> simp [f, fl, hk, hk']
      · simp [hk]
    simp_rw [e]
    rw [sum_boole]
    have hc : (univ.filter fun k => k ∈ A ∧ A.erase k ∈ F).card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      by_contra hij
      obtain ⟨hiA, hi⟩ := (mem_filter.mp hi).2
      obtain ⟨hjA, hj⟩ := (mem_filter.mp hj).2
      apply hA
      have hu : A.erase i ∪ A.erase j = A := by
        ext x
        simp only [mem_union, mem_erase]
        constructor
        · rintro (h | h) <;> exact h.2
        · intro hx
          by_cases hxi : x = i
          · exact Or.inr ⟨fun h => hij (hxi.symm.trans h), hx⟩
          · exact Or.inl ⟨hxi, hx⟩
      rw [← hu]
      exact huc _ hi _ hj
    exact_mod_cast hc
  -- combine
  have hsp := spectral f
  have c0 : ft f ∅ = g := by simp [ft, ch, hg]
  have c1 : ∀ k, ft f {k} ^ 2 = a k ^ 2 := by
    intro k
    have : a k = - ft f {k} := by simp [ft, ch, a]
    rw [this]; ring
  simp_rw [fsq, hT, c1] at hsp
  rw [c0, ← hg, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsp
  have hN : (0 : ℤ) < 2 ^ n := by positivity
  have h1 : (2 : ℤ) ^ n * ∑ k, D k ≤ 2 ^ n * g := mul_le_mul_of_nonneg_left hD hN.le
  have h2 : 0 ≤ g * (2 ^ n - 2 * g) := mul_nonneg hg0 (by linarith)
  have h3 : ∑ k, a k * (2 ^ n - 2 * a k) = 2 ^ n * ∑ k, a k - 2 * ∑ k, a k ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have h4 : ∀ k ∈ univ, 0 ≤ a k * (2 ^ n - 2 * a k) := fun k _ =>
    mul_nonneg (apos k).le (by have := ale k; linarith)
  have h5 : ∑ k, a k * (2 ^ n - 2 * a k) = 0 := by
    refine le_antisymm ?_ (sum_nonneg h4)
    rw [h3]
    nlinarith
  have h6 : ∀ k, a k = g := by
    intro k
    have h := (sum_eq_zero_iff_of_nonneg h4).mp h5 k (mem_univ k)
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (apos k).ne'
    · have := ale k; linarith
  have h7 : ∀ A, f A = 0 := by
    intro A
    by_cases hA : A = univ
    · simp [f, hA, hU]
    obtain ⟨k, hk⟩ : ∃ k, k ∉ A := by
      by_contra! hc
      exact hA (eq_univ_iff_forall.mpr hc)
    have hz : ∑ B, f B * (1 + sg k B) = 0 := by
      have : ∑ B, f B * (1 + sg k B) = g - a k := by
        rw [hg, ← sum_sub_distrib]
        exact sum_congr rfl fun B _ => by ring
      rw [this, h6 k, sub_self]
    have h := (sum_eq_zero_iff_of_nonneg (fun B _ => mul_nonneg (f0 B) (by
      unfold sg; split_ifs <;> norm_num))).mp hz A (mem_univ A)
    simpa [sg, hk] using h
  have h8 := apos ⟨0, hn⟩
  simp [a, h7] at h8

end OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 :=
  fun _ F hn hU huc hF =>
    OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1.karpas F hn hU huc hF
