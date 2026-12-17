import OMAStatements.S_arxiv_1910_11723
import Mathlib
open MvPolynomial OMA.S_arxiv_1910_11723

private lemma du {m} (a : Fin m) (S : Finset (Fin m)) : pderiv a (uSum S) = C (delta a S) := by
  classical
  simp [uSum, delta, pderiv_X, apply_ite]

private lemma de {m} (a : Fin m) (k : ℝ) (f : MvPolynomial (Fin m) ℝ) : pderiv a (Eop k f) = Eop k (pderiv a f) + pderiv a f := by
  classical
  have hc (i : Fin m) : pderiv a (pderiv i f) = pderiv i (pderiv a f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_X, Pi.single_apply, hp]
      split_ifs <;> simp <;> ring
  simp [Eop, Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, mul_ite, Finset.sum_add_distrib, hc]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723.main := by
  intro n k A B a f
  simp only [Derivation.leibniz, smul_eq_mul, du, de]
  constructor <;> ring
