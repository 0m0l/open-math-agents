import OMAStatements.S_mo_408003

namespace SignMatrices

open Matrix

variable {K : Type} [Field K]

def bit (k : Fin 8) (i : Fin 4) : Bool :=
  if i = 3 then false else k.val.testBit i.val

lemma separate : ∀ k l : Fin 8, (∀ i : Fin 4, bit k i = bit l i) → k = l := by
  decide

def sign (b : Bool) : K := if b then -1 else 1

lemma selfMul (b : Bool) : (sign b : K) * sign b = 1 := by
  cases b <;> simp [sign]

lemma unitDiag (b : Fin 4 → Bool) :
    IsUnit (diagonal fun i => (sign (b i) : K)) := by
  let D := diagonal fun i => (sign (b i) : K)
  have h : D * D = 1 := by
    unfold D
    rw [diagonal_mul_diagonal]
    simp only [selfMul, diagonal_one]
  exact ⟨⟨D, D, h, h⟩, rfl⟩

end SignMatrices

open Matrix SignMatrices

theorem OMA.solution : type_of% @OMA.S_mo_408003.main := by
  intro K _ htwo
  have hn : (-1 : K) ≠ 1 := by
    intro h
    apply htwo
    rw [← one_add_one_eq_two]
    exact (congrArg (fun t : K => t + 1) h.symm).trans (neg_add_cancel _)
  constructor
  · let b : Fin 4 → Bool := fun i => decide (i = 3)
    refine ⟨diagonal fun i => sign (b i), unitDiag b, ?_, ?_⟩
    · intro c e
      have h0 := congrArg (fun A : Matrix (Fin 4) (Fin 4) K => A 0 0) e
      have h3 := congrArg (fun A : Matrix (Fin 4) (Fin 4) K => A 3 3) e
      simp [b, sign] at h0 h3
      exact hn (h3.trans h0.symm)
    · intro x hx
      funext i
      rw [mulVec_diagonal]
      by_cases hi : i = 3
      · simp [hi, hx]
      · simp [b, sign, hi]
  · intro a
    refine ⟨fun k => diagonal fun i => sign (bit k i), fun k => unitDiag (bit k), ?_, ?_⟩
    · rintro k l ⟨c, _, e⟩
      have he (i : Fin 4) := congrArg (fun A : Matrix (Fin 4) (Fin 4) K => A i i) e
      have hc := he 3
      simp [bit, sign] at hc
      subst c
      apply separate k l
      intro i
      have hi := he i
      simp only [one_smul, diagonal_apply_eq] at hi
      cases hk : bit k i <;> cases hl : bit l i <;> simp [hk, hl, sign, hn, Ne.symm hn] at hi ⊢
    · intro k x
      have hs (i : Fin 4) : ((sign (bit k i) : K) * x i) ^ 2 = x i ^ 2 := by
        rw [mul_pow, pow_two (sign _), selfMul, one_mul]
      simp only [mulVec_diagonal, hs, and_self]
