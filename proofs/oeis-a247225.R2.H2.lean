import OMAReductions.R_oeis_a247225_R2

/-!
# Proof of Step H2 of `oeis-a247225.R2`

Evaluates `terms 0` through `terms 21` of OEIS A247225 and verifies that for
each `r < 8`, every unused odd integer sharing a nontrivial factor with
`(terms (3 * r)).getD 2 0` and coprime to the product of the two most recent
terms exceeds an explicit unused positive even integer coprime to that product.
-/

namespace OMA.ProofOeisA247225R2H2

open OMA.S_oeis_a247225

private def admB (L : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 2 0) ∧ Nat.gcd m (L.getD 0 0 * L.getD 1 0) = 1)

private lemma next_eq_of_cert (L : List ℕ) (v : ℕ)
    (hv : admB L v = true)
    (hmin : (List.range v).all (fun m => !admB L m) = true) :
    next L = v := by
  have hv' : v ∈ {m | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 2 0) ∧
      Nat.gcd m (L.getD 0 0 * L.getD 1 0) = 1} := by
    simpa [admB] using hv
  have hle : next L ≤ v := Nat.sInf_le hv'
  have hmem : next L ∈ {m | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 2 0) ∧
      Nat.gcd m (L.getD 0 0 * L.getD 1 0) = 1} := Nat.sInf_mem ⟨v, hv'⟩
  have hadm : admB L (next L) = true := by
    simpa [admB] using hmem
  by_contra hne
  have hlt : next L < v := lt_of_le_of_ne hle hne
  have hnot := List.all_eq_true.mp hmin (next L) (List.mem_range.mpr hlt)
  simp [hadm] at hnot

private lemma odd_cand_gt_even (L : List ℕ) (e : ℕ)
    (he_pos : 0 < e) (he_even : Even e) (he_notin : e ∉ L)
    (he_cop : Nat.Coprime e (L.getD 0 0 * L.getD 1 0))
    (hnone : (List.range (e + 1)).all (fun o =>
      !(decide (o % 2 = 1 ∧ o ∉ L ∧ 1 < Nat.gcd o (L.getD 2 0) ∧
        Nat.Coprime o (L.getD 0 0 * L.getD 1 0)))) = true) :
    ∀ o : ℕ, Odd o → o ∉ L → 1 < Nat.gcd o (L.getD 2 0) →
      Nat.Coprime o (L.getD 0 0 * L.getD 1 0) →
      ∃ e' : ℕ, 0 < e' ∧ Even e' ∧ e' < o ∧ e' ∉ L ∧
        Nat.Coprime e' (L.getD 0 0 * L.getD 1 0) := by
  intro o ho hon hg hcop
  refine ⟨e, he_pos, he_even, ?_, he_notin, he_cop⟩
  by_contra hle
  have hlt : o < e + 1 := by omega
  have h1 : o % 2 = 1 := Nat.odd_iff.mp ho
  have hnot := List.all_eq_true.mp hnone o (List.mem_range.mpr hlt)
  have hd : decide (o % 2 = 1 ∧ o ∉ L ∧ 1 < Nat.gcd o (L.getD 2 0) ∧
      Nat.Coprime o (L.getD 0 0 * L.getD 1 0)) = true :=
    decide_eq_true ⟨h1, hon, hg, hcop⟩
  rw [hd] at hnot
  contradiction

private lemma step_terms {k : ℕ} {L : List ℕ} (v : ℕ)
    (hL : terms k = L)
    (hv : admB L v = true)
    (hmin : (List.range v).all (fun m => !admB L m) = true) :
    terms (k + 1) = v :: L := by
  rw [terms, hL, next_eq_of_cert L v hv hmin]

theorem prove_h2 : OMA.R_oeis_a247225_R2.H2 := by
  have t0 : terms 0 = [5, 3, 2, 1] := rfl
  have t1 := step_terms 4 t0 (by decide) (by decide)
  have t2 := step_terms 9 t1 (by decide) (by decide)
  have t3 := step_terms 25 t2 (by decide) (by decide)
  have t4 := step_terms 8 t3 (by decide) (by decide)
  have t5 := step_terms 21 t4 (by decide) (by decide)
  have t6 := step_terms 55 t5 (by decide) (by decide)
  have t7 := step_terms 16 t6 (by decide) (by decide)
  have t8 := step_terms 7 t7 (by decide) (by decide)
  have t9 := step_terms 11 t8 (by decide) (by decide)
  have t10 := step_terms 6 t9 (by decide) (by decide)
  have t11 := step_terms 35 t10 (by decide) (by decide)
  have t12 := step_terms 121 t11 (by decide) (by decide)
  have t13 := step_terms 12 t12 (by decide) (by decide)
  have t14 := step_terms 49 t13 (by decide) (by decide)
  have t15 := step_terms 143 t14 (by decide) (by decide)
  have t16 := step_terms 10 t15 (by decide) (by decide)
  have t17 := step_terms 63 t16 (by decide) (by decide)
  have t18 := step_terms 13 t17 (by decide) (by decide)
  have t19 := step_terms 20 t18 (by decide) (by decide)
  have t20 := step_terms 27 t19 (by decide) (by decide)
  have t21 := step_terms 91 t20 (by decide) (by decide)
  intro r hr
  interval_cases r
  · dsimp only
    rw [t0]
    exact fun _ => odd_cand_gt_even _ 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only
    rw [t3]
    exact fun _ => odd_cand_gt_even _ 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only
    rw [t6]
    exact fun _ => odd_cand_gt_even _ 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only
    rw [t9]
    exact fun _ => odd_cand_gt_even _ 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only
    rw [t12]
    exact fun _ => odd_cand_gt_even _ 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only
    rw [t15]
    exact fun _ => odd_cand_gt_even _ 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only
    rw [t18]
    exact fun _ => odd_cand_gt_even _ 20 (by decide) (by decide) (by decide) (by decide) (by decide)
  · dsimp only
    rw [t21]
    exact fun _ => odd_cand_gt_even _ 22 (by decide) (by decide) (by decide) (by decide) (by decide)

end OMA.ProofOeisA247225R2H2

theorem OMA.solution : OMA.R_oeis_a247225_R2.H2 :=
  OMA.ProofOeisA247225R2H2.prove_h2
