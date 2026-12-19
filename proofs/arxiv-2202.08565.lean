import OMAStatements.S_arxiv_2202_08565
import Mathlib

open MvPolynomial OMA.S_arxiv_2202_08565

private lemma liftMono {K : Type*} [Field K] (n d t : ℕ) (a : Fin (n+1) →₀ ℕ) (ha : a.degree = t*d) (c : K) : ∃ p : MvPolynomial (VeroneseVariables n d) K, p.IsHomogeneous t ∧ substitution K n d p = monomial a c := by
  induction t generalizing a with
  | zero =>
    have hz : a = 0 := (Finsupp.degree_eq_zero_iff a).mp (by simpa using ha)
    subst a
    exact ⟨C c, isHomogeneous_C _ _, by simp [substitution, monomial_zero']⟩
  | succ t ih =>
    rw [Nat.succ_mul] at ha
    obtain ⟨b, hb, hdeg⟩ := Finsupp.exists_le_degree_eq a d (by omega)
    have hsum := tsub_add_cancel_of_le hb
    have hdeg' := congrArg (fun x : Fin (n+1) →₀ ℕ => x.degree) hsum
    simp only [map_add, hdeg, ha] at hdeg'
    obtain ⟨p,hp,he⟩ := ih (a-b) (by omega)
    let v : VeroneseVariables n d := ⟨b,hdeg⟩
    refine ⟨p * X v, hp.mul (isHomogeneous_X _ _), ?_⟩
    rw [map_mul, he]
    simp [substitution, v, monomial_mul, hsum]

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565.main := by
  intro K _ _ _ n d _ _ t
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    change p.IsHomogeneous t at hp
    rw [mem_homogeneousSubmodule]
    change (aeval (fun a : VeroneseVariables n d => monomial a.val 1) p).IsHomogeneous (t*d)
    rw [Nat.mul_comm]
    exact hp.aeval _ (fun a => isHomogeneous_monomial 1 a.property)
  · intro p hp
    change p.IsHomogeneous (t*d) at hp
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro a ha
    apply Submodule.mem_map.mpr
    apply liftMono
    rw [Finsupp.degree_eq_weight_one]
    convert hp (mem_support_iff.mp ha) using 1 <;> simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum]
