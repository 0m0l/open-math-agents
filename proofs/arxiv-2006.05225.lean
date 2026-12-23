import OMAStatements.S_arxiv_2006_05225
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_05225.main := by
  intro f
  set S := Algebra.adjoin ℂ ({X 0 ^ 2, X 1 ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) ℂ))
    with hS
  set N := aeval (R := ℂ) (fun i : Fin 2 => -(X i : MvPolynomial (Fin 2) ℂ)) with hN
  have XX : ∀ i j : Fin 2, (X i * X j : MvPolynomial (Fin 2) ℂ) ∈ S := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, ← pow_two]
      exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)
    · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta]
      rw [mul_comm]
      exact Algebra.subset_adjoin (by simp)
    · simp only [Fin.isValue, Fin.mk_one, ← pow_two]
      exact Algebra.subset_adjoin (by simp)
  let P : MvPolynomial (Fin 2) ℂ → Prop := fun x => ∃ g ∈ S, ∃ h ∈ S, x = X 0 * g + X 1 * h
  have Padd : ∀ a b, P a → P b → P (a + b) := by
    rintro a b ⟨g, hg, h, hh, rfl⟩ ⟨g', hg', h', hh', rfl⟩
    exact ⟨g + g', S.add_mem hg hg', h + h', S.add_mem hh hh', by ring⟩
  have Xmul : ∀ i, ∀ s ∈ S, P (X i * s) := by
    intro i s hs
    fin_cases i
    · exact ⟨s, hs, 0, S.zero_mem, by simp⟩
    · exact ⟨0, S.zero_mem, s, hs, by simp⟩
  have key : ∀ p, P (p - N p) ∧ p + N p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨⟨0, S.zero_mem, 0, S.zero_mem, by simp [N]⟩, ?_⟩
      have : N (C a) = C a := by simp [N]
      rw [this, ← map_add]
      exact S.algebraMap_mem (a + a)
    | add p q hp hq =>
      refine ⟨?_, ?_⟩
      · have e : p + q - N (p + q) = (p - N p) + (q - N q) := by rw [map_add]; ring
        rw [e]; exact Padd _ _ hp.1 hq.1
      · have e : p + q + N (p + q) = (p + N p) + (q + N q) := by rw [map_add]; ring
        rw [e]; exact S.add_mem hp.2 hq.2
    | mul_X p i hp =>
      have hNX : N (p * X i) = N p * -X i := by simp [N]
      refine ⟨?_, ?_⟩
      · have e : p * X i - N (p * X i) = X i * (p + N p) := by rw [hNX]; ring
        rw [e]; exact Xmul i _ hp.2
      · obtain ⟨g, hg, h, hh, e0⟩ := hp.1
        have e : p * X i + N (p * X i) = (X i * X 0) * g + (X i * X 1) * h := by
          rw [hNX]; linear_combination (X i) * e0
        rw [e]
        exact S.add_mem (S.mul_mem (XX _ _) hg) (S.mul_mem (XX _ _) hh)
  constructor
  · intro hf
    have hf' : N f = -f := neg_eq_iff_eq_neg.mp hf
    obtain ⟨g, hg, h, hh, e⟩ := (key f).1
    refine ⟨(1/2 : ℂ) • g, S.smul_mem hg _, (1/2 : ℂ) • h, S.smul_mem hh _, ?_⟩
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← e, hf', sub_neg_eq_add, ← two_smul ℂ f,
      smul_smul]
    norm_num
  · rintro ⟨g, hg, h, hh, rfl⟩
    have fix : ∀ s ∈ S, N s = s := by
      intro s hs
      induction hs using Algebra.adjoin_induction with
      | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> simp [N]
      | algebraMap r => simp [N]
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    have : N (X 0 * g + X 1 * h) = -(X 0 * g + X 1 * h) := by
      rw [map_add, map_mul, map_mul, fix g hg, fix h hh]
      simp [N]; ring
    rw [this, neg_neg]
