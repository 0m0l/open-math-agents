import OMAStatements.S_mo_286864

open OMA.S_mo_286864

namespace OMA.P_mo_286864

theorem mul_zero (A : F2Alg) (x : A.carrier) : A.mul x A.zero = A.zero := by
  calc
    A.mul x A.zero = A.mul x (A.add A.zero A.zero) :=
      congrArg (A.mul x) (A.add_self A.zero).symm
    _ = A.add (A.mul x A.zero) (A.mul x A.zero) := A.left_distrib _ _ _
    _ = A.zero := A.add_self _

def translate (x : D dualF2Alg) : D dualF2Alg :=
  (⟨x.1.c0, xor x.1.c1 x.2.c0⟩, x.2)

def translation : Auto dualF2Alg where
  f := translate
  inv := translate
  left := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    cases b <;> cases c <;> rfl
  right := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    cases b <;> cases c <;> rfl
  scalar := by
    rintro ⟨a, b⟩
    cases b <;> rfl
  add := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩
    cases b <;> cases c <;> cases f <;> cases g <;> rfl
  mul := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      cases e <;> cases f <;> cases g <;> cases h <;> rfl

end OMA.P_mo_286864

theorem OMA.solution : type_of% @OMA.S_mo_286864.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A g
    have hgen : times A (gen A) (gen A) = (A.zero, A.zero) := by
      simp [times, gen, OMA.P_mo_286864.mul_zero, A.mul_comm A.zero A.one, A.add_self]
    have h := g.mul (gen A) (gen A)
    rw [hgen, g.scalar] at h
    exact (congrArg Prod.fst h).symm
  · intro A B u g h hu
    have he := hu (gen A)
    rw [show (u.f (gen A).1, u.f (gen A).2) = gen B from by
      simp only [gen, u.zero, u.one]] at he
    exact (congrArg Prod.fst he).symm
  · refine ⟨OMA.P_mo_286864.translation, ?_⟩
    intro h
    cases congrArg DualF2.c1 h
