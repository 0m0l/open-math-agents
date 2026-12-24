import OMAStatements.S_mo_500770

open OMA.S_mo_500770

namespace OMA.P_mo_500770

def kronecker : Arrows 2 :=
  fun i j => if i = 0 ∧ j = 1 then 2 else 0

local instance : Quiver (Fin 2) := toQuiver kronecker

lemma kronecker_acyclic : Acyclic kronecker := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

lemma kronecker_affine : IsAffineRoot kronecker (fun _ => 1) := by
  refine ⟨fun _ => Nat.zero_lt_succ 0, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · have h : Relation.EqvGen (fun i j => 0 < kronecker i j + kronecker j i) 0 1 :=
      Relation.EqvGen.rel _ _ (by decide)
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.EqvGen.refl _
    · exact h
    · exact Relation.EqvGen.symm _ _ h
    · exact Relation.EqvGen.refl _

lemma path_to_source (p : Quiver.Path (0 : Fin 2) 0) : p = .nil := by
  cases p with
  | nil => rfl
  | @cons b _ p a =>
    fin_cases b <;> exact Fin.elim0 a

noncomputable def paths_to_sink : Fin 2 ≃ Quiver.Path (0 : Fin 2) 1 :=
  Equiv.ofBijective (fun a => Quiver.Path.nil.cons a) (by
    constructor
    · intro a b h
      injection h
    · intro p
      cases p with
      | @cons b _ p a =>
        fin_cases b
        · exact ⟨a, congrArg (fun q => Quiver.Path.cons q a) (path_to_source p).symm⟩
        · exact Fin.elim0 a)

lemma projective_dim :
    dim (projective ℂ kronecker 0) 1 = 2 := by
  let : Fintype (Quiver.Path (0 : Fin 2) 1) :=
    Fintype.ofEquiv (Fin 2) paths_to_sink
  change Module.finrank ℂ (Quiver.Path (0 : Fin 2) 1 →₀ ℂ) = 2
  rw [Module.finrank_finsupp_self, ← Fintype.card_congr paths_to_sink]
  simp

end OMA.P_mo_500770

open OMA.P_mo_500770

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500770.main) := by
  intro h
  obtain ⟨I, hI, _, _⟩ :=
    h ℂ 2 kronecker (fun _ => 1) 0 kronecker_acyclic kronecker_affine rfl
  have hdim := hI.2.2.2 (1 : Fin 2)
  rw [projective_dim] at hdim
  change 2 + dim I 1 = 1 at hdim
  omega
