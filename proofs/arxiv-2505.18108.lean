import OMAStatements.S_arxiv_2505_18108
import Mathlib

open OMA.S_arxiv_2505_18108

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_18108.main := by
  intro R _ l N u x y d w c refined specialized
  have hle : refined ≤ specialized := by
    apply iInf_mono
    intro m
    apply sup_le_sup_left
    rw [Ideal.span_singleton_le_span_singleton]
    have hdvd : Polynomial.cyclotomic (2 * m.val) ℤ ∣ Polynomial.X ^ (2 * m.val) - 1 :=
      Polynomial.cyclotomic.dvd_X_pow_sub_one (2 * m.val) ℤ
    have := (Polynomial.eval₂RingHom (Int.castRingHom R) (d : R)).map_dvd hdvd
    simpa using this
  refine ⟨hle, ?_⟩
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨Ideal.Quotient.mk _ r, rfl⟩
