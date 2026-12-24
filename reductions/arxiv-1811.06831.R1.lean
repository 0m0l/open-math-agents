import OMAStatements.S_arxiv_1811_06831

namespace OMA.R_arxiv_1811_06831_R1

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ, 21 ≤ Q ∧
    ∀ q : ℕ, q.Prime → Q ≤ q →
      ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ Real.log (q : ℝ) →
        ∀ a : Fin 2 → ZMod q, (∑ i, a i ^ 2) = 1 →
          ∃ k : ℕ, OMA.S_arxiv_1811_06831.HasLift a p k ∧
            2 * (k : ℝ) * Real.log (p : ℝ) ≤
              2 * (Real.log (q : ℝ) +
                Real.log (sInf {L | ∃ B : Fin 2 → Fin 2 → ℤ,
                  OMA.S_arxiv_1811_06831.IsLatticeBasis a B ∧
                    L = OMA.S_arxiv_1811_06831.basisLength B})) +
                C * Real.log (Real.log (q : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ, 21 ≤ Q ∧
    ∀ q : ℕ, q.Prime → Q ≤ q →
      ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ Real.log (q : ℝ) →
        ∀ a : Fin n → ZMod q, (∑ i, a i ^ 2) = 1 →
          ∃ k : ℕ, OMA.S_arxiv_1811_06831.HasLift a p k ∧
            (n : ℝ) * (k : ℝ) * Real.log (p : ℝ) ≤
              (n : ℝ) * (Real.log (q : ℝ) +
                Real.log (sInf {L | ∃ B : Fin n → Fin n → ℤ,
                  OMA.S_arxiv_1811_06831.IsLatticeBasis a B ∧
                    L = OMA.S_arxiv_1811_06831.basisLength B})) +
                C * Real.log (Real.log (q : ℝ))

section Helpers

open OMA.S_arxiv_1811_06831

private lemma twentyone_le_of_three_le_log {q : ℕ} (hq : (3 : ℝ) ≤ Real.log (q : ℝ)) : 21 ≤ q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    by_contra h0
    push Not at h0
    have : q = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg q)
    subst this
    norm_num at hq
  have hexp : Real.exp 3 ≤ (q : ℝ) := by
    rw [← Real.exp_log hq_pos]
    exact Real.exp_le_exp.mpr hq
  have he3 : (20 : ℝ) < Real.exp 3 := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hmul : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [hmul]
    nlinarith
  have h20 : (20 : ℝ) < (q : ℝ) := lt_of_lt_of_le he3 hexp
  have h20n : 20 < q := by exact_mod_cast h20
  omega

private lemma transfer_bound {n q p k : ℕ} {C : ℝ} {a : Fin n → ZMod q}
    (hq : 21 ≤ q)
    (h : (n : ℝ) * (k : ℝ) * Real.log (p : ℝ) ≤
      (n : ℝ) * (Real.log (q : ℝ) +
        Real.log (sInf {L | ∃ B : Fin n → Fin n → ℤ, IsLatticeBasis a B ∧ L = basisLength B})) +
        C * Real.log (Real.log (q : ℝ))) :
    (n : ℝ) / ((n : ℝ) + 1) * ((k : ℝ) * Real.log (p : ℝ) / Real.log (q : ℝ)) ≤
      (n : ℝ) / ((n : ℝ) + 1) * (1 + latticeHeight a) +
        (C / ((n : ℝ) + 1)) * (Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) := by
  have hlog_pos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) * Real.log (q : ℝ) := by positivity
  unfold latticeHeight
  have hdiv := div_le_div_of_nonneg_right h hden_pos.le
  have hlhs : (n : ℝ) * (k : ℝ) * Real.log (p : ℝ) / (((n : ℝ) + 1) * Real.log (q : ℝ)) =
      (n : ℝ) / ((n : ℝ) + 1) * ((k : ℝ) * Real.log (p : ℝ) / Real.log (q : ℝ)) := by
    field_simp [hn1_pos.ne', hlog_pos.ne']
  have hrhs : ((n : ℝ) * (Real.log (q : ℝ) +
        Real.log (sInf {L | ∃ B : Fin n → Fin n → ℤ, IsLatticeBasis a B ∧ L = basisLength B})) +
        C * Real.log (Real.log (q : ℝ))) / (((n : ℝ) + 1) * Real.log (q : ℝ)) =
      (n : ℝ) / ((n : ℝ) + 1) *
        (1 + Real.log (sInf {L | ∃ B : Fin n → Fin n → ℤ, IsLatticeBasis a B ∧ L = basisLength B}) /
          Real.log (q : ℝ)) +
        C / ((n : ℝ) + 1) * (Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) := by
    field_simp [hn1_pos.ne', hlog_pos.ne']
  rwa [hlhs, hrhs] at hdiv

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1811_06831.main := by
  intro h1 h2 n hn
  have _ := @twentyone_le_of_three_le_log
  by_cases hn2 : n = 2
  · subst hn2
    obtain ⟨C, hC, Q, hQ21, hB⟩ := h1
    refine ⟨C / ((2 : ℝ) + 1), by positivity, Q, fun q hq hqQ p hp hp2 hpq a ha => ?_⟩
    obtain ⟨k, hlift, hbound⟩ := hB q hq hqQ p hp hp2 hpq a ha
    refine ⟨k, hlift, ?_⟩
    have hbound' : ((2 : ℕ) : ℝ) * (k : ℝ) * Real.log (p : ℝ) ≤
        ((2 : ℕ) : ℝ) * (Real.log (q : ℝ) +
          Real.log (sInf {L | ∃ B : Fin 2 → Fin 2 → ℤ,
            OMA.S_arxiv_1811_06831.IsLatticeBasis a B ∧
              L = OMA.S_arxiv_1811_06831.basisLength B})) +
          C * Real.log (Real.log (q : ℝ)) := by
      simpa using hbound
    exact transfer_bound (le_trans hQ21 hqQ) hbound'
  · obtain ⟨C, hC, Q, hQ21, hB⟩ := h2 n (by omega)
    refine ⟨C / ((n : ℝ) + 1), by positivity, Q, fun q hq hqQ p hp hp2 hpq a ha => ?_⟩
    obtain ⟨k, hlift, hbound⟩ := hB q hq hqQ p hp hp2 hpq a ha
    exact ⟨k, hlift, transfer_bound (le_trans hQ21 hqQ) hbound⟩

end OMA.R_arxiv_1811_06831_R1
