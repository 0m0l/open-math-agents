import OMAStatements.S_mo_333323
import Mathlib

namespace OMA.P333323

open MvPolynomial

def Q (m : Fin 2 →₀ ℕ) : Prop := m = 0 ∨ (4 ≤ m 0 + m 1 ∧ ¬ (m 0 = 2 ∧ m 1 = 2))

lemma Q_add {a b : Fin 2 →₀ ℕ} (ha : Q a) (hb : Q b) : Q (a + b) := by
  rcases ha with rfl | ⟨ha1, ha2⟩
  · simpa using hb
  rcases hb with rfl | ⟨hb1, hb2⟩
  · rw [add_zero]; exact Or.inr ⟨ha1, ha2⟩
  right
  simp only [Finsupp.add_apply]
  omega

def PP (f : MvPolynomial (Fin 2) ℂ) : Prop := ∀ m ∈ f.support, Q m

lemma PP_monomial (s : Fin 2 →₀ ℕ) (hs : Q s) (c : ℂ) : PP (monomial s c) := by
  intro m hm
  rw [support_monomial] at hm
  split_ifs at hm
  · simp at hm
  · simp at hm; subst hm; exact hs

lemma mem_R_PP {f : MvPolynomial (Fin 2) ℂ} (hf : f ∈ OMA.S_mo_333323.R) : PP f := by
  unfold OMA.S_mo_333323.R at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [X_pow_eq_monomial]
      exact PP_monomial _ (Or.inr (by simp)) _
    · rw [X_pow_eq_monomial, X, monomial_mul]
      exact PP_monomial _ (Or.inr (by simp)) _
    · rw [X_pow_eq_monomial, X, monomial_mul]
      exact PP_monomial _ (Or.inr (by simp)) _
    · rw [X_pow_eq_monomial]
      exact PP_monomial _ (Or.inr (by simp)) _
  | algebraMap r =>
    rw [MvPolynomial.algebraMap_eq, C_apply]
    exact PP_monomial 0 (Or.inl rfl) r
  | add x y _ _ hx hy =>
    intro m hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact hx m h
    · exact hy m h
  | mul x y _ _ hx hy =>
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul x y hm)
    exact Q_add (hx a ha) (hy b hb)

end OMA.P333323

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by
  have hgen : ∀ p ∈ ({X 0 ^ 4, X 0 ^ 3 * X 1, X 0 * X 1 ^ 3, X 1 ^ 4} :
      Set (MvPolynomial (Fin 2) ℂ)), p ∈ OMA.S_mo_333323.R := fun p hp =>
    Algebra.subset_adjoin hp
  refine ⟨(X 0 ^ 3 * X 1) ^ 2, ?_, ?_, (X 0 * X 1 ^ 3) ^ 2, ?_, by ring⟩
  · exact Subalgebra.pow_mem _ (hgen _ (by simp)) 2
  · rintro ⟨h, hh, he⟩
    have h2 : h = X 0 ^ 2 * X 1 ^ 2 := by
      have hx : (X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) ≠ 0 := pow_ne_zero _ (X_ne_zero _)
      apply mul_left_cancel₀ hx
      rw [← he]; ring
    subst h2
    have := OMA.P333323.mem_R_PP hh
    have e : (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
        monomial (Finsupp.single 0 2 + Finsupp.single 1 2) 1 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
    rw [e] at this
    have hm := this (Finsupp.single 0 2 + Finsupp.single 1 2)
      (by rw [support_monomial, if_neg one_ne_zero]; simp)
    rcases hm with h0 | ⟨_, h1⟩
    · have := congrArg (fun f => f 0) h0
      simp at this
    · exact h1 (by simp)
  · exact Subalgebra.pow_mem _ (hgen _ (by simp)) 2

