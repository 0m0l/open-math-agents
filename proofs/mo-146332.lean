import OMAStatements.S_mo_146332
import Mathlib

open OMA.S_mo_146332

private lemma ric_symm {d : ℕ} {R : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hp : ∀ a b c e, R c e a b = R a b c e) (i k : Fin d) :
    ricOf R k i = ricOf R i k := by
  simp only [ricOf]; exact Finset.sum_congr rfl fun j _ => hp i j k j

private lemma sum_kdelta_eq {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    ∑ j : Fin d, f j * kdelta j i = f i := by
  rw [Finset.sum_eq_single i]
  · simp [kdelta]
  · intro j _ hj; simp [kdelta, hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sum_kdelta_eq' {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    ∑ j : Fin d, f j * kdelta i j = f i := by
  rw [Finset.sum_eq_single i]
  · simp [kdelta]
  · intro j _ hj; simp [kdelta, Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sum_kdelta_self {d : ℕ} : ∑ j : Fin d, kdelta j j = (d : ℝ) := by
  simp [kdelta]

private lemma kNom_ric {d : ℕ} (A : Fin d → Fin d → ℝ) (hA : ∀ i k, A k i = A i k) (i k : Fin d) :
    ricOf (kNom A kdelta) i k = ((d : ℝ) - 2) * A i k + (∑ j : Fin d, A j j) * kdelta i k := by
  simp only [ricOf, kNom]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin d, A i k * kdelta j j = (d : ℝ) * A i k := by
    rw [← Finset.mul_sum, sum_kdelta_self]; ring
  have h2 : ∑ j : Fin d, A i j * kdelta j k = A i k := sum_kdelta_eq (fun j => A i j) k
  have h3 : ∑ j : Fin d, A j k * kdelta i j = A i k := sum_kdelta_eq' (fun j => A j k) i
  have h4 : ∑ j : Fin d, A j j * kdelta i k = (∑ j : Fin d, A j j) * kdelta i k := by
    rw [← Finset.sum_mul]
  rw [h1, h2, h3, h4]; ring

private lemma schouten_trace {d : ℕ} (hd : 3 ≤ d) (R : Fin d → Fin d → Fin d → Fin d → ℝ) :
    ∑ j : Fin d, schoutenOf R j j = scalOf R / (2 * ((d : ℝ) - 1)) := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have h : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd2 : (d : ℝ) - 2 ≠ 0 := by
    have h : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  simp only [schoutenOf, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_kdelta_self]
  change (scalOf R - scalOf R / (2 * ((d : ℝ) - 1)) * (d : ℝ)) / ((d : ℝ) - 2) = _
  field_simp [hd1, hd2]; ring

private lemma kNom_schouten_ric {d : ℕ} (hd : 3 ≤ d) {R : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hp : ∀ a b c e, R c e a b = R a b c e) (i k : Fin d) :
    ricOf (kNom (schoutenOf R) kdelta) i k = ricOf R i k := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have h : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd2 : (d : ℝ) - 2 ≠ 0 := by
    have h : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hAs : ∀ a b, schoutenOf R b a = schoutenOf R a b := fun a b => by
    simp only [schoutenOf, ric_symm hp a b, kdelta, eq_comm]
  rw [kNom_ric (schoutenOf R) hAs i k, schouten_trace hd R, schoutenOf]
  field_simp [hd1, hd2]; ring

theorem OMA.solution : type_of% @OMA.S_mo_146332.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Weyl tensor symmetries and tracelessness in d >= 3
    intro d R i j k l hd h1 h2 hp
    have hAs : ∀ a b, schoutenOf R b a = schoutenOf R a b := fun a b => by
      simp only [schoutenOf, ric_symm hp a b, kdelta, eq_comm]
    have hds : ∀ a b : Fin d, kdelta b a = kdelta a b := fun a b => by simp [kdelta, eq_comm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [weylOf, h1 i j k l, kNom]; ring
    · simp only [weylOf, h2 i j k l, kNom]; ring
    · simp only [weylOf, hp i j k l, kNom, hAs i k, hAs i l, hAs j k, hAs j l,
        hds i k, hds i l, hds j k, hds j l]; ring
    · simp only [ricOf, weylOf, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (kNom_schouten_ric hd hp i k).symm
  · -- (2) Dimension d = 2 collapse to scalar curvature
    intro R i j k l r h1 h2 hp
    have h00 : ∀ c e, R 0 0 c e = 0 := fun c e => by have := h1 0 0 c e; linarith
    have h11 : ∀ c e, R 1 1 c e = 0 := fun c e => by have := h1 1 1 c e; linarith
    have h_00 : ∀ a b, R a b 0 0 = 0 := fun a b => by have := h2 a b 0 0; linarith
    have h_11 : ∀ a b, R a b 1 1 = 0 := fun a b => by have := h2 a b 1 1; linarith
    have hscal : scalOf R = 2 * R 0 1 0 1 := by
      simp only [scalOf, ricOf, Fin.sum_univ_two, h00, h11, h_00, h_11]
      have : R 1 0 1 0 = R 0 1 0 1 := by rw [h1 0 1 1 0, h2 0 1 0 1]; ring
      linarith
    refine ⟨?_, hscal, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp only [Fin.zero_eta, Fin.mk_one, spaceForm, kdelta, ↓reduceIte,
          (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0),
          h00, h11, h_00, h_11, h1 0 1 0 1, h2 0 1 0 1, h1 0 1 1 0] <;> ring
    · fin_cases i <;> fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, ricOf, Fin.sum_univ_two, kdelta, ↓reduceIte,
          (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0),
          h00, h11, h_00, h_11, h1 0 1 1 0, h2 0 1 0 1, hscal] <;> ring
    · intro hr; have hpi := Real.pi_pos; field_simp [hr.ne', hpi.ne']
  · -- (3) Dimension d = 3 Weyl tensor vanishes identically
    intro R i j k l h1 h2 hp
    have hdiag0 : ∀ a c e, R a a c e = 0 := fun a c e => by have := h1 a a c e; linarith
    have hdiag0' : ∀ a b c, R a b c c = 0 := fun a b c => by have := h2 a b c c; linarith
    have hw1 : ∀ a b c e : Fin 3, weylOf R b a c e = -weylOf R a b c e := fun a b c e => by
      simp only [weylOf, h1 a b c e, kNom]; ring
    have hw2 : ∀ a b c e : Fin 3, weylOf R a b e c = -weylOf R a b c e := fun a b c e => by
      simp only [weylOf, h2 a b c e, kNom]; ring
    have hbase : ∀ (a b c e : Fin 3), a < b → c < e → weylOf R a b c e = 0 := by
      intro a b c e hab hce
      have hscal : scalOf R = 2 * (R 0 1 0 1 + R 0 2 0 2 + R 1 2 1 2) := by
        simp only [scalOf, ricOf, Fin.sum_univ_three, hdiag0, hdiag0',
          h1 0 1 1 0, h2 0 1 0 1, h1 0 2 2 0, h2 0 2 0 2, h1 1 2 2 1, h2 1 2 1 2]
        ring
      have hne01 : (0 : Fin 3) ≠ 1 := by decide
      have hne02 : (0 : Fin 3) ≠ 2 := by decide
      have hne10 : (1 : Fin 3) ≠ 0 := by decide
      have hne12 : (1 : Fin 3) ≠ 2 := by decide
      have hne20 : (2 : Fin 3) ≠ 0 := by decide
      have hne21 : (2 : Fin 3) ≠ 1 := by decide
      have hric00 : ricOf R 0 0 = R 0 1 0 1 + R 0 2 0 2 := by
        simp only [ricOf, Fin.sum_univ_three, hdiag0, hdiag0']; ring
      have hric11 : ricOf R 1 1 = R 0 1 0 1 + R 1 2 1 2 := by
        simp only [ricOf, Fin.sum_univ_three, hdiag0, hdiag0',
          h1 0 1 1 0, h2 0 1 0 1]; ring
      have hric22 : ricOf R 2 2 = R 0 2 0 2 + R 1 2 1 2 := by
        simp only [ricOf, Fin.sum_univ_three, hdiag0, hdiag0',
          h1 0 2 2 0, h2 0 2 0 2, h1 1 2 2 1, h2 1 2 1 2]; ring
      have hric01 : ricOf R 0 1 = R 0 2 1 2 := by
        simp only [ricOf, Fin.sum_univ_three, hdiag0, hdiag0']; ring
      have hric02 : ricOf R 0 2 = -R 0 1 1 2 := by
        simp only [ricOf, Fin.sum_univ_three, hdiag0, hdiag0', h2 0 1 1 2]; ring
      have hric12 : ricOf R 1 2 = R 0 1 0 2 := by
        simp only [ricOf, Fin.sum_univ_three, hdiag0, hdiag0', h1 0 1 2 0, h2 0 1 0 2]; ring
      have hric10 : ricOf R 1 0 = R 0 2 1 2 := by rw [ric_symm hp 0 1, hric01]
      have hric20 : ricOf R 2 0 = -R 0 1 1 2 := by rw [ric_symm hp 0 2, hric02]
      have hric21 : ricOf R 2 1 = R 0 1 0 2 := by rw [ric_symm hp 1 2, hric12]
      have hp01 : R 0 2 0 1 = R 0 1 0 2 := hp 0 1 0 2
      have hp02 : R 1 2 0 1 = R 0 1 1 2 := hp 0 1 1 2
      have hp12 : R 1 2 0 2 = R 0 2 1 2 := hp 0 2 1 2
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e
      all_goals try exact absurd hab (by decide)
      all_goals try exact absurd hce (by decide)
      all_goals
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, weylOf, kNom, schoutenOf,
          kdelta, ↓reduceIte, hne01, hne02, hne10, hne12, hne20, hne21, Nat.cast_ofNat,
          hscal, hric00, hric11, hric22, hric01, hric02, hric12, hric10, hric20, hric21,
          hp01, hp02, hp12]
        ring
    have hfin : ∀ a b c e : Fin 3, weylOf R a b c e = 0 := by
      intro a b c e
      rcases lt_trichotomy a b with hab | hab | hab
      · rcases lt_trichotomy c e with hce | hce | hce
        · exact hbase a b c e hab hce
        · subst hce; have := hw2 a b c c; linarith
        · rw [hw2 a b e c, hbase a b e c hab hce, neg_zero]
      · subst hab; have := hw1 a a c e; linarith
      · rw [hw1 b a c e]
        rcases lt_trichotomy c e with hce | hce | hce
        · rw [hbase b a c e hab hce, neg_zero]
        · subst hce; have := hw2 b a c c; linarith
        · rw [hw2 b a e c, hbase b a e c hab hce, neg_zero, neg_zero]
    exact hfin i j k l
  · -- (4) Space forms and conformal weight -d scaling invariance
    intro d K lam Wnorm i j k l
    refine ⟨?_, ?_⟩
    · intro hd
      have hd1 : (d : ℝ) - 1 ≠ 0 := by
        have h : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hd2 : (d : ℝ) - 2 ≠ 0 := by
        have h : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hric : ∀ a b : Fin d, ricOf (spaceForm K) a b = ((d : ℝ) - 1) * K * kdelta a b := by
        intro a b; simp only [ricOf, spaceForm, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have h1 : kdelta a b * ∑ j : Fin d, kdelta j j = (d : ℝ) * kdelta a b := by
          rw [sum_kdelta_self]; ring
        have h2 : ∑ j : Fin d, kdelta a j * kdelta j b = kdelta a b := sum_kdelta_eq (fun j => kdelta a j) b
        rw [h1, h2]; ring
      have hscal : scalOf (spaceForm (d := d) K) = (d : ℝ) * ((d : ℝ) - 1) * K := by
        simp only [scalOf, hric, ← Finset.mul_sum, sum_kdelta_self]; ring
      refine ⟨hric i k, hscal, ?_⟩
      have hsch : ∀ a b : Fin d, schoutenOf (spaceForm K) a b = (K / 2) * kdelta a b := fun a b => by
        rw [schoutenOf, hric a b, hscal]; field_simp [hd1, hd2]; ring
      simp only [weylOf, spaceForm, kNom, hsch]; ring
    · intro hlam
      refine ⟨?_, ?_⟩
      · rw [← Real.rpow_natCast lam 4]
        calc (lam ^ (-4 : ℝ) * Wnorm ^ 2) * lam ^ ((4 : ℕ) : ℝ)
            = (lam ^ (-4 : ℝ) * lam ^ (4 : ℝ)) * Wnorm ^ 2 := by push_cast; ring
          _ = lam ^ ((-4 : ℝ) + 4) * Wnorm ^ 2 := by rw [← Real.rpow_add hlam]
          _ = Wnorm ^ 2 := by norm_num
      · intro _
        by_cases hw : 0 ≤ Wnorm
        · left
          rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) hw,
            ← Real.rpow_mul hlam.le]
          calc lam ^ ((-2 : ℝ) * ((d : ℝ) / 2)) * Wnorm ^ ((d : ℝ) / 2) * lam ^ (d : ℝ)
              = (lam ^ ((-2 : ℝ) * ((d : ℝ) / 2)) * lam ^ (d : ℝ)) * Wnorm ^ ((d : ℝ) / 2) := by ring
            _ = lam ^ ((-2 : ℝ) * ((d : ℝ) / 2) + (d : ℝ)) * Wnorm ^ ((d : ℝ) / 2) := by
                rw [← Real.rpow_add hlam]
            _ = Wnorm ^ ((d : ℝ) / 2) := by
                rw [show (-2 : ℝ) * ((d : ℝ) / 2) + (d : ℝ) = 0 by ring, Real.rpow_zero, one_mul]
        · right; linarith
  · -- (5) 4D Gauss-Bonnet-Chern Einstein simplification and S^4 check
    intro W2 Ric2 R
    refine ⟨?_, ?_⟩
    · intro hE; rw [gb4, hE]
      refine ⟨by ring, fun hW => by nlinarith [sq_nonneg R]⟩
    · rw [gb4]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring
