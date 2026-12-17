import OMAStatements.S_mo_24723

namespace LeGenAI24723

open OMA.S_mo_24723

theorem main_proof : ∀ (N M : Type) [Monoid N] [Monoid M] (act : N → M → M),
    (∀ m m' (n : M), act (m * m') n = act m (act m' n)) →
    (∀ n : M, act 1 n = n) →
    (∀ m (n n' : M), act m (n * n') = act m n * act m n') →
    ((∀ p q r : N × M, smul' act (smul' act p q) r = smul' act p (smul' act q r)) ∧
    (∀ p : N × M, smul' act (1, 1) p = p) ∧
    ((∀ p : N × M, smul' act p (1, 1) = p) ↔ ∀ m, act m 1 = 1) ∧
    ((∀ m, act m 1 = 1) ↔ ∃ φ : N →* Monoid.End M, ∀ m n, φ m n = act m n)) := by
  intro N M _ _ act hcomp hone hhom
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q r
    refine Prod.ext ?_ ?_
    · show p.1 * q.1 * r.1 = p.1 * (q.1 * r.1)
      exact mul_assoc _ _ _
    · show p.2 * act p.1 q.2 * act (p.1 * q.1) r.2 = p.2 * act p.1 (q.2 * act q.1 r.2)
      rw [hhom, hcomp, mul_assoc]
  · intro p
    refine Prod.ext ?_ ?_
    · show 1 * p.1 = p.1
      exact one_mul _
    · show 1 * act 1 p.2 = p.2
      rw [hone, one_mul]
  · constructor
    · intro h m
      have h' : (smul' act (m, 1) (1, 1)).2 = ((m, 1) : N × M).2 := congrArg Prod.snd (h (m, 1))
      have h'' : 1 * act m 1 = 1 := h'
      rwa [one_mul] at h''
    · intro h p
      refine Prod.ext ?_ ?_
      · show p.1 * 1 = p.1
        exact mul_one _
      · show p.2 * act p.1 1 = p.2
        rw [h, mul_one]
  · constructor
    · intro h
      let ψ : N → Monoid.End M := fun m =>
        ({ toFun := act m, map_one' := h m, map_mul' := hhom m } : M →* M)
      refine ⟨{ toFun := ψ, map_one' := ?_, map_mul' := ?_ }, fun m n => rfl⟩
      · exact Monoid.End.ext M fun n => hone n
      · intro m m'
        exact Monoid.End.ext M fun n => hcomp m m' n
    · rintro ⟨φ, hφ⟩ m
      rw [← hφ]
      exact map_one (φ m)

end LeGenAI24723

theorem OMA.solution : type_of% @OMA.S_mo_24723.main := LeGenAI24723.main_proof
