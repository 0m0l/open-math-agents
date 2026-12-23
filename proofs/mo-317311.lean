import OMAStatements.S_mo_317311
import Mathlib

namespace OMA.MO317311

open OMA.S_mo_317311
open Matrix

noncomputable def A (p N : ℕ) (k l : Fin (p * N)) : ℝ :=
  if k.val / N + 1 < p ∧ l.val = (k.val / N + 1) * N
    then (((k.val % N : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) else 0

noncomputable def B (p N : ℕ) (k l : Fin (p * N)) : ℝ :=
  if 0 < k.val / N ∧ l.val = (k.val / N) * N - 1
    then ((N : ℝ) - ((k.val % N : ℕ) : ℝ)) / ((N : ℝ) + 1) else 0

theorem H_eq (p N : ℕ) (k l : Fin (p * N)) :
    H p N k l = ((A p N k l + B p N k l : ℝ) : ℂ) := by
  simp only [H, A, B]
  split_ifs <;> push_cast <;> ring

theorem A_nonneg (p N : ℕ) (k l : Fin (p * N)) : 0 ≤ A p N k l := by
  unfold A
  split_ifs
  · positivity
  · exact le_rfl

theorem B_nonneg (p N : ℕ) (hN : 1 ≤ N) (k l : Fin (p * N)) : 0 ≤ B p N k l := by
  unfold B
  split_ifs
  · have h : ((k.val % N : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.mod_lt k.val hN).le
    exact div_nonneg (by linarith) (by positivity)
  · exact le_rfl

theorem sum_ite_val_le (n j : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ l : Fin n, (if l.val = j then c else 0) ≤ c := by
  by_cases hj : j < n
  · have h : ∀ l : Fin n, (if l.val = j then c else 0) = if l = ⟨j, hj⟩ then c else 0 := by
      intro l
      by_cases hl : l.val = j
      · rw [if_pos hl, if_pos (Fin.ext hl)]
      · rw [if_neg hl, if_neg (fun h => hl (by rw [h]))]
    rw [Finset.sum_congr rfl (fun l _ => h l)]
    simp
  · have h : ∀ l : Fin n, (if l.val = j then c else 0) = 0 := by
      intro l
      rw [if_neg]
      have := l.isLt
      omega
    rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_const_zero]
    exact hc

theorem A_le (p N : ℕ) (k l : Fin (p * N)) :
    A p N k l ≤ if l.val = (k.val / N + 1) * N
      then (((k.val % N : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) else 0 := by
  by_cases h2 : l.val = (k.val / N + 1) * N
  · rw [if_pos h2]
    unfold A
    split_ifs
    · exact le_rfl
    · positivity
  · rw [if_neg h2]
    unfold A
    rw [if_neg (fun h => h2 h.2)]

theorem B_le (p N : ℕ) (hN : 1 ≤ N) (k l : Fin (p * N)) :
    B p N k l ≤ if l.val = (k.val / N) * N - 1
      then ((N : ℝ) - ((k.val % N : ℕ) : ℝ)) / ((N : ℝ) + 1) else 0 := by
  have hr : ((k.val % N : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.mod_lt k.val hN).le
  by_cases h2 : l.val = (k.val / N) * N - 1
  · rw [if_pos h2]
    unfold B
    split_ifs
    · exact le_rfl
    · exact div_nonneg (by linarith) (by positivity)
  · rw [if_neg h2]
    unfold B
    rw [if_neg (fun h => h2 h.2)]

theorem A_sum (p N : ℕ) (k : Fin (p * N)) :
    ∑ l, A p N k l ≤ (((k.val % N : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) :=
  le_trans (Finset.sum_le_sum (fun l _ => A_le p N k l))
    (sum_ite_val_le _ _ _ (by positivity))

theorem B_sum (p N : ℕ) (hN : 1 ≤ N) (k : Fin (p * N)) :
    ∑ l, B p N k l ≤ ((N : ℝ) - ((k.val % N : ℕ) : ℝ)) / ((N : ℝ) + 1) := by
  have hr : ((k.val % N : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.mod_lt k.val hN).le
  exact le_trans (Finset.sum_le_sum (fun l _ => B_le p N hN k l))
    (sum_ite_val_le _ _ _ (div_nonneg (by linarith) (by positivity)))

theorem A_zero (p N : ℕ) (k l : Fin (p * N)) (h : ¬ (k.val / N + 1 < p)) : A p N k l = 0 := by
  unfold A
  rw [if_neg (fun hh => h hh.1)]

theorem A_entry (p N : ℕ) (k l : Fin (p * N)) (h : k.val / N + 1 < p)
    (hl : l.val = (k.val / N + 1) * N) :
    A p N k l = (((k.val % N : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) := by
  unfold A
  rw [if_pos ⟨h, hl⟩]

theorem eig_lt (p N : ℕ) (hN : 1 ≤ N) (μ : ℂ) (x : Fin (p * N) → ℂ) (hx : x ≠ 0)
    (hμ : (H p N) *ᵥ x = μ • x) : ‖μ‖ < 1 := by
  by_contra hge
  rw [not_lt] at hge
  obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hx
  have hk0' : x k0 ≠ 0 := hk0
  obtain ⟨km, -, hkm⟩ := Finset.exists_max_image Finset.univ (fun k => ‖x k‖)
    ⟨k0, Finset.mem_univ _⟩
  have hMpos : 0 < ‖x km‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hk0') (hkm k0 (Finset.mem_univ _))
  obtain ⟨ks, hks_mem, hks_max⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun k => ‖x k‖ = ‖x km‖)) (fun k => k.val) ⟨km, by simp⟩
  have hksM : ‖x ks‖ = ‖x km‖ := (Finset.mem_filter.mp hks_mem).2
  have hle : ∀ l, ‖x l‖ ≤ ‖x km‖ := fun l => hkm l (Finset.mem_univ _)
  have hsum : ‖x km‖ ≤ ∑ l, (A p N ks l + B p N ks l) * ‖x l‖ := by
    have h1 := congrFun hμ ks
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ‖μ * x ks‖ ≤ ∑ l, (A p N ks l + B p N ks l) * ‖x l‖ := by
      rw [← h1]
      refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl (fun l _ => ?_)))
      rw [norm_mul, H_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (A_nonneg p N ks l) (B_nonneg p N hN ks l))]
    rw [norm_mul, hksM] at h2
    exact le_trans (le_mul_of_one_le_left hMpos.le hge) h2
  have hsplit : ∑ l, (A p N ks l + B p N ks l) * ‖x l‖ =
      (∑ l, (A p N ks l + B p N ks l)) * ‖x km‖ -
        ∑ l, (A p N ks l + B p N ks l) * (‖x km‖ - ‖x l‖) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hrest : ∀ l, 0 ≤ (A p N ks l + B p N ks l) * (‖x km‖ - ‖x l‖) := fun l =>
    mul_nonneg (add_nonneg (A_nonneg p N ks l) (B_nonneg p N hN ks l)) (sub_nonneg.mpr (hle l))
  have hAB : ∑ l, (A p N ks l + B p N ks l) = ∑ l, A p N ks l + ∑ l, B p N ks l :=
    Finset.sum_add_distrib
  have hB := B_sum p N hN ks
  have hA := A_sum p N ks
  have hr : ((ks.val % N : ℕ) : ℝ) < N := by exact_mod_cast Nat.mod_lt ks.val hN
  have hr0 : (0 : ℝ) ≤ ((ks.val % N : ℕ) : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  by_cases hC : ks.val / N + 1 < p
  · have hlt : (ks.val / N + 1) * N < p * N := by nlinarith
    obtain ⟨l1, hl1v⟩ : ∃ l1 : Fin (p * N), l1.val = (ks.val / N + 1) * N := ⟨⟨_, hlt⟩, rfl⟩
    have hc1 : A p N ks l1 = (((ks.val % N : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) :=
      A_entry p N ks l1 hC hl1v
    have hc1pos : 0 < A p N ks l1 := by
      rw [hc1]
      positivity
    have hP1 : ∑ l, (A p N ks l + B p N ks l) ≤ 1 := by
      rw [hAB]
      have h1 : (((ks.val % N : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) +
          ((N : ℝ) - ((ks.val % N : ℕ) : ℝ)) / ((N : ℝ) + 1) = 1 := by
        field_simp
        ring
      linarith
    have hsingle : (A p N ks l1 + B p N ks l1) * (‖x km‖ - ‖x l1‖) ≤
        ∑ l, (A p N ks l + B p N ks l) * (‖x km‖ - ‖x l‖) :=
      Finset.single_le_sum (fun l _ => hrest l) (Finset.mem_univ l1)
    have hl1M : ‖x l1‖ = ‖x km‖ := by
      apply le_antisymm (hle l1)
      by_contra hlt'
      rw [not_le] at hlt'
      have hpos : 0 < (A p N ks l1 + B p N ks l1) * (‖x km‖ - ‖x l1‖) :=
        mul_pos (add_pos_of_pos_of_nonneg hc1pos (B_nonneg p N hN ks l1)) (sub_pos.mpr hlt')
      have h5 : (∑ l, (A p N ks l + B p N ks l)) * ‖x km‖ ≤ 1 * ‖x km‖ :=
        mul_le_mul_of_nonneg_right hP1 hMpos.le
      linarith
    have hmem : l1 ∈ Finset.univ.filter (fun k => ‖x k‖ = ‖x km‖) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl1M⟩
    have h3 : l1.val ≤ ks.val := hks_max l1 hmem
    have h4 : ks.val < (ks.val / N + 1) * N := by
      have e1 := Nat.div_add_mod ks.val N
      have e2 := Nat.mod_lt ks.val (show 0 < N from hN)
      nlinarith
    rw [hl1v] at h3
    exact absurd h3 (not_le.mpr h4)
  · have hA0 : ∑ l, A p N ks l = 0 := Finset.sum_eq_zero (fun l _ => A_zero p N ks l hC)
    have hc2 : ((N : ℝ) - ((ks.val % N : ℕ) : ℝ)) / ((N : ℝ) + 1) < 1 := by
      rw [div_lt_one hNpos]
      linarith
    have hP : ∑ l, (A p N ks l + B p N ks l) < 1 := by
      rw [hAB, hA0, zero_add]
      exact lt_of_le_of_lt hB hc2
    have hnn : 0 ≤ ∑ l, (A p N ks l + B p N ks l) * (‖x km‖ - ‖x l‖) :=
      Finset.sum_nonneg (fun l _ => hrest l)
    have h5 : (∑ l, (A p N ks l + B p N ks l)) * ‖x km‖ < 1 * ‖x km‖ :=
      mul_lt_mul_of_pos_right hP hMpos
    linarith

theorem main' : ∀ (p N : ℕ), 1 ≤ p → 1 ≤ N → spectralRadius ℂ (H p N) < 1 := by
  intro p N _ hN
  have hspec : spectrum ℂ (Matrix.toLinAlgEquiv' (H p N)) = spectrum ℂ (H p N) :=
    AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (p * N))) (H p N)
  have hfin : (spectrum ℂ (H p N)).Finite := by
    rw [← hspec]
    exact Module.End.finite_spectrum _
  have hlt : ∀ μ ∈ spectrum ℂ (H p N), ‖μ‖ < 1 := by
    intro μ hμ
    rw [← hspec] at hμ
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
    have h1 := hv.apply_eq_smul
    rw [Matrix.toLinAlgEquiv'_apply] at h1
    exact eig_lt p N hN μ v hv.2 h1
  have hle : (⨆ k ∈ spectrum ℂ (H p N), (‖k‖₊ : ENNReal)) ≤
      hfin.toFinset.sup (fun k : ℂ => (‖k‖₊ : ENNReal)) :=
    iSup₂_le (fun k hk =>
      Finset.le_sup (f := fun k : ℂ => (‖k‖₊ : ENNReal)) (hfin.mem_toFinset.mpr hk))
  refine lt_of_le_of_lt hle ?_
  rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le zero_lt_one)]
  intro k hk
  have h2 := hlt k (hfin.mem_toFinset.mp hk)
  exact ENNReal.coe_lt_one_iff.mpr (by exact_mod_cast h2)

end OMA.MO317311

theorem OMA.solution : type_of% @OMA.S_mo_317311.main := by
  exact OMA.MO317311.main'
