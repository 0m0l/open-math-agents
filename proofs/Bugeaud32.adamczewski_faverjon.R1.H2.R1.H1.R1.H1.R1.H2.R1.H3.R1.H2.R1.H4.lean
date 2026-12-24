import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4

open Polynomial

private lemma trim {q : ℕ} {F : ℝ → ℝ} (s m : ℕ) (P : Fin (m + 1) → Polynomial ℚ)
    (hne : ∃ j, P j ≠ 0)
    (hP : ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (P j) * F (z ^ (q ^ (s + j.val))) = 0) :
    ∃ (t n : ℕ) (Q : Fin (n + 1) → Polynomial ℚ), Q 0 ≠ 0 ∧ Q (Fin.last n) ≠ 0 ∧
      ∀ z : ℝ, |z| < 1 → ∑ j, aeval z (Q j) * F (z ^ (q ^ (t + j.val))) = 0 := by
  induction m generalizing s with
  | zero =>
    obtain ⟨j, hj⟩ := hne
    have h0 : j = 0 := Fin.ext (by have := j.isLt; omega)
    have hlast : j = Fin.last 0 := Fin.ext (by have := j.isLt; simp)
    exact ⟨s, 0, P, h0 ▸ hj, hlast ▸ hj, hP⟩
  | succ m ih =>
    by_cases hlast : P (Fin.last (m + 1)) = 0
    · apply ih s (fun j => P j.castSucc)
      · obtain ⟨j, hj⟩ := hne
        refine Fin.lastCases (motive := fun t => P t ≠ 0 → ∃ k : Fin (m + 1),
          P k.castSucc ≠ 0) (fun hn => (hn hlast).elim) (fun k hk => ⟨k, hk⟩) j hj
      · intro z hz
        simpa [Fin.sum_univ_castSucc, hlast] using hP z hz
    · by_cases hfirst : P 0 = 0
      · apply ih (s + 1) (fun j => P j.succ)
        · obtain ⟨j, hj⟩ := hne
          refine Fin.cases (motive := fun t => P t ≠ 0 → ∃ k : Fin (m + 1),
            P k.succ ≠ 0) (fun hn => (hn hfirst).elim) (fun k hk => ⟨k, hk⟩) j hj
        · intro z hz
          have hz' := hP z hz
          rw [Fin.sum_univ_succ] at hz'
          simpa [hfirst, Nat.add_left_comm s 1, Nat.add_comm _ 1, Nat.add_assoc] using hz'
      · exact ⟨s, m + 1, P, hfirst, hlast, hP⟩

theorem trim_equation :
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
  rintro q F ⟨m, P, hne, hP⟩
  exact trim 0 m P hne (by simpa using hP)

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 :=
  OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4.trim_equation
