import OMAStatements.S_mo_289958
import Mathlib

open OMA.S_mo_289958
open scoped ENNReal SimpleGraph

private instance (i j : Fin 5) : Decidable (cycle.Adj i j) :=
  inferInstanceAs (Decidable ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val))

private theorem cycle_clique (s : Finset (Fin 5))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cycle.Adj i j) : s.card ≤ 2 := by
  exact (by decide : ∀ s : Finset (Fin 5),
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → cycle.Adj i j) → s.card ≤ 2) s hs

private theorem cycle_indep (s : Finset (Fin 5))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬cycle.Adj i j) : s.card ≤ 2 := by
  exact (by decide : ∀ s : Finset (Fin 5),
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬cycle.Adj i j) → s.card ≤ 2) s hs

private theorem clique_bound (k : ℕ) : (family k).cliqueNum ≤ 2 := by
  classical
  obtain ⟨s, hs⟩ := (family k).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  have hL := cycle_clique s.toLeft (fun i hi j hj hij =>
    hs.isClique (Finset.mem_toLeft.mp hi) (Finset.mem_toLeft.mp hj)
      (Sum.inl_injective.ne hij))
  have hR : s.toRight.card ≤ 2 := by
    have hinj : Set.InjOn (fun p : Fin k × Bool × Bool => p.2.2) s.toRight := by
      intro x hx y hy h
      by_contra hne
      have he := hs.isClique (Finset.mem_toRight.mp hx) (Finset.mem_toRight.mp hy)
        (Sum.inr_injective.ne hne)
      exact he.2 h
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_univ _).trans_eq (by decide)
  have hcard := s.card_toLeft_add_card_toRight
  by_cases he : s.toLeft.Nonempty
  · obtain ⟨i, hi⟩ := he
    have hempty : s.toRight = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      simpa [family] using hs.isClique (Finset.mem_toLeft.mp hi) (Finset.mem_toRight.mp hj) Sum.inl_ne_inr
    simp [hempty] at hcard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, zero_add] at hcard
    omega

private theorem indep_bound (k : ℕ) : (family k).indepNum ≤ 2 + 2 * k := by
  classical
  obtain ⟨s, hs⟩ := (family k).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  have hL := cycle_indep s.toLeft (fun i hi j hj hij =>
    hs.isIndepSet (Finset.mem_toLeft.mp hi) (Finset.mem_toLeft.mp hj)
      (Sum.inl_injective.ne hij))
  have hR : s.toRight.card ≤ k * 2 := by
    have hinj : Set.InjOn (fun p : Fin k × Bool × Bool => (p.1, p.2.1)) s.toRight := by
      rintro ⟨i, b, c⟩ hx ⟨j, d, e⟩ hy he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      by_contra hne
      have hce : c ≠ e := fun h => hne (by rw [h])
      exact hs.isIndepSet (Finset.mem_toRight.mp hx) (Finset.mem_toRight.mp hy)
        (Sum.inr_injective.ne hne) ⟨rfl, hce⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_univ _).trans_eq (by simp)
  have hcard := s.card_toLeft_add_card_toRight
  omega

private def rows (d : ℕ) (i j : Fin 5) : ℝ :=
  match (d * i.val + j.val) % 5 with
  | 0 => -132
  | 1 => 11
  | 2 => -66
  | 3 => -66
  | _ => 11

private theorem row_sq (i : Fin 5) (d : ℕ) (hd : d = 1 ∨ d = 2) :
    ∑ j : Fin 5, rows d i j ^ 2 = 26378 := by
  rcases hd with rfl | rfl <;> fin_cases i <;>
    norm_num [rows, Fin.sum_univ_succ]

private theorem col_sum (j : Fin 5) (d : ℕ) (hd : d = 1 ∨ d = 2) :
    ∑ i : Fin 5, rows d i j = -242 := by
  rcases hd with rfl | rfl <;> fin_cases j <;>
    norm_num [rows, Fin.sum_univ_succ]

private theorem ortho_one (i j : Fin 5) (h : cycle.Adj i j) :
    ∑ a : Fin 5, rows 1 i a * rows 1 j a = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [cycle, rows, Fin.sum_univ_succ] at *

private theorem ortho_two (i j : Fin 5) (hne : i ≠ j) (h : ¬cycle.Adj i j) :
    ∑ a : Fin 5, rows 2 i a * rows 2 j a = 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [cycle, rows, Fin.sum_univ_succ, Fin.ext_iff] at *

private theorem theta_lower (k : ℕ) :
    ENNReal.ofReal (242 / 109 + 2 * (k : ℝ)) ≤ theta (family k) := by
  let u : V k → Fin 5 → ℝ
    | .inl j, i => rows 1 j i
    | .inr p, _ => if p.2.2 then -109 else 0
  have hd : (∑ x, ∑ i, u x i ^ 2) = 5 * 26378 + (k : ℝ) * 2 * (5 * 109 ^ 2) := by
    have hrow (i : Fin 5) := row_sq i 1 (Or.inl rfl)
    simp [u, Fintype.sum_sum_type, Fintype.sum_prod_type, hrow]
    ring
  have hn : (∑ i, (∑ x, u x i) ^ 2) = 5 * (-242 - (k : ℝ) * 2 * 109) ^ 2 := by
    have hcol (i : Fin 5) := col_sum i 1 (Or.inl rfl)
    simp [u, Fintype.sum_sum_type, Fintype.sum_prod_type, hcol]
    ring
  apply le_sSup
  refine ⟨5, u, ?_, by rw [hd]; positivity, ?_⟩
  · rintro (i | x) (j | y) h
    · exact ortho_one i j h
    · exact False.elim (by simpa [family] using h)
    · exact False.elim (by simpa [family] using h)
    · have hb := h.2
      cases hx : x.2.2 <;> cases hy : y.2.2 <;> simp [u, hx, hy] at *
  · rw [hd, hn]
    congr 1
    have hpos : 0 ≤ (k : ℝ) := by positivity
    field_simp
    ring

private theorem theta_compl_lower (k : ℕ) :
    ENNReal.ofReal (242 / 109) ≤ theta (family k)ᶜ := by
  let u : V k → Fin 5 → ℝ
    | .inl j, i => rows 2 j i
    | .inr _, _ => 0
  have hd : (∑ x, ∑ i, u x i ^ 2) = 5 * 26378 := by
    have hrow (i : Fin 5) := row_sq i 2 (Or.inr rfl)
    norm_num [u, Fintype.sum_sum_type, hrow]
  have hn : (∑ i, (∑ x, u x i) ^ 2) = 5 * (-242) ^ 2 := by
    have hcol (i : Fin 5) := col_sum i 2 (Or.inr rfl)
    norm_num [u, Fintype.sum_sum_type, hcol]
  apply le_sSup
  refine ⟨5, u, ?_, by rw [hd]; norm_num, ?_⟩
  · rintro (i | x) (j | y) h
    · exact ortho_two i j (fun he => h.1 (congrArg Sum.inl he)) (fun he => h.2 he)
    · simp [u]
    · simp [u]
    · simp [u]
  · rw [hd, hn]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_289958.main := by
  intro k hk
  have hcard : Fintype.card (V k) = 5 + 4 * k := by simp [V]; omega
  constructor
  · rw [hcard]
    have h := Nat.mul_le_mul (indep_bound k) (clique_bound k)
    omega
  · rw [hcard]
    refine lt_of_lt_of_le ?_ (mul_le_mul' (theta_lower k) (theta_compl_lower k))
    rw [← ENNReal.ofReal_mul (by positivity)]
    have he : ((5 + 4 * k : ℕ) : ℝ≥0∞) = ENNReal.ofReal (5 + 4 * (k : ℝ)) := by
      push_cast
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      simp
    rw [he]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
