import OMAStatements.S_arxiv_2512_03250
import Mathlib

open OMA.S_arxiv_2512_03250

private lemma negChi_ge_neg_bdry (k : ℕ) (g b : Fin k → ℕ)
    (hnosphere : ∀ i : Fin k, b i = 0 → 1 ≤ g i) :
    -(∑ i : Fin k, (b i : ℤ)) ≤ ∑ i : Fin k, negChiComponent (g i) (b i) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold negChiComponent
  by_cases hb : b i = 0
  · have hg := hnosphere i hb
    omega
  · omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_03250.main := by
  refine ⟨?_, ?_, ?_, ?_, negChi_ge_neg_bdry, ?_, ?_, ?_⟩
  · intro c1W c1TSig c1Nu chiSig selfInt c1PS selflink hw ht hn hs
    exact ⟨by linarith, by linarith⟩
  · intro c1SigmaS selfInt selflink c1PSdiff
    ring
  · intro tb rot tbR rotR tauXi tauXiBar numComp selflink hsl htb hrot htau hben
    exact ⟨by linarith, by linarith⟩
  · intro negChiSig negChiSig' c1SigmaS selfInt selflinkPJ selflinkXi tauXiBar numComp
      hgen heq hben hadj
    linarith
  · intro k g b c1Sigma sigmaSq selflink tauXiBar hnosphere hgen hben
    have hlow := negChi_ge_neg_bdry k g b hnosphere
    linarith
  · exact ⟨0, 0, by unfold negChiComponent; norm_num⟩
  · refine ⟨by unfold negChiComponent; norm_num, by unfold negChiComponent; norm_num, ?_⟩
    intro k g b tauXiBar hsharp negChi' hbound
    linarith
