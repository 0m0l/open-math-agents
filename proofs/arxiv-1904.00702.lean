import OMAStatements.S_arxiv_1904_00702
import Mathlib

namespace OMA.P_arxiv_1904_00702

open Polynomial

lemma coeff_euler (F : ℂ[X]) (n : ℕ) :
    (X * derivative F - C ((F.natTrailingDegree : ℕ) : ℂ) * F).coeff n
      = ((n : ℂ) - (F.natTrailingDegree : ℂ)) * F.coeff n := by
  rw [coeff_sub, coeff_C_mul]
  rcases n with _ | m
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma support_euler (F : ℂ[X]) :
    (X * derivative F - C ((F.natTrailingDegree : ℕ) : ℂ) * F).support
      ⊆ F.support.erase F.natTrailingDegree := by
  intro n hn
  rw [mem_support_iff, coeff_euler] at hn
  rw [Finset.mem_erase, mem_support_iff]
  refine ⟨?_, fun h => hn (by rw [h, mul_zero])⟩
  intro h
  apply hn
  rw [h, sub_self, zero_mul]

lemma key (k : ℕ) : ∀ F : ℂ[X], F.support.card ≤ k → F ≠ 0 → ∀ z : ℂ, z ≠ 0 →
    F.rootMultiplicity z ≤ F.support.card - 1 := by
  induction k with
  | zero =>
    intro F hk hF
    exact absurd (Finset.card_eq_zero.mp (Nat.le_zero.mp hk)) (by simpa using hF)
  | succ k ih =>
    intro F hk hF z hz
    by_cases hr : F.IsRoot z
    · set e := F.natTrailingDegree with he
      set G := X * derivative F - C ((e : ℕ) : ℂ) * F with hG
      have hsub : G.support ⊆ F.support.erase e := support_euler F
      have hemem : e ∈ F.support := natTrailingDegree_mem_support_of_nonzero hF
      have hcardG : G.support.card ≤ F.support.card - 1 := by
        rw [← Finset.card_erase_of_mem hemem]
        exact Finset.card_le_card hsub
      have hdvd : (X - C z) ^ (F.rootMultiplicity z - 1) ∣ G := by
        have h1 : (X - C z) ^ (F.rootMultiplicity z - 1) ∣ derivative F := by
          rw [← derivative_rootMultiplicity_of_root hr]
          exact pow_rootMultiplicity_dvd _ _
        have h2 : (X - C z) ^ (F.rootMultiplicity z - 1) ∣ F := by
          exact (pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd _ _)
        exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      by_cases hG0 : G = 0
      · exfalso
        have hc : F.support.card ≤ 1 := by
          have : G.support.card = 0 := by rw [hG0]; simp
          have hle : ∀ n ∈ F.support, n = e := by
            intro n hn
            by_contra hne
            have hn' : n ∈ F.support.erase e := Finset.mem_erase.mpr ⟨hne, hn⟩
            have hcoeff : G.coeff n = 0 := by rw [hG0]; simp
            rw [hG, coeff_euler] at hcoeff
            rw [mem_support_iff] at hn
            rcases mul_eq_zero.mp hcoeff with h | h
            · exact hne (by exact_mod_cast sub_eq_zero.mp h)
            · exact hn h
          calc F.support.card ≤ ({e} : Finset ℕ).card :=
                Finset.card_le_card (fun n hn => Finset.mem_singleton.mpr (hle n hn))
            _ = 1 := Finset.card_singleton e
        obtain ⟨n, a, rfl⟩ := card_support_le_one_iff_monomial.mp hc
        have ha : a ≠ 0 := by
          intro h; apply hF; rw [h, monomial_zero_right]
        rw [IsRoot.def, eval_monomial] at hr
        exact mul_ne_zero ha (pow_ne_zero _ hz) hr
      · have hGk : G.support.card ≤ k := by omega
        have hIH := ih G hGk hG0 z hz
        have hle : F.rootMultiplicity z - 1 ≤ G.rootMultiplicity z :=
          (le_rootMultiplicity_iff hG0).mpr hdvd
        have hpos : 0 < G.support.card := Finset.card_pos.mpr (support_nonempty.mpr hG0)
        omega
    · rw [rootMultiplicity_eq_zero hr]
      exact Nat.zero_le _

theorem solution_main : type_of% @OMA.S_arxiv_1904_00702.main := by
  intro F z hF hz _
  exact key _ F le_rfl hF z hz

end OMA.P_arxiv_1904_00702

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main :=
  OMA.P_arxiv_1904_00702.solution_main
