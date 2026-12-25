import OMAStatements.S_resolution_weak_automatability
-- Upstream: lefttosolve statements/resolution-weak-automatability.lean (declaration OMA.S_resolution_weak_automatability.main)
-- Credit: @TataSatyaPratheek
-- Idea: `IsResolvent` deletes every literal on the pivot, even when a premise is tautological, so the satisfiable
-- CNF [x ∨ ¬x] has the "refutation" [x ∨ ¬x, x ∨ ¬x, □]; the promise sides overlap and no `f` can exist.

namespace OMA.ResWeakAutDisproof

open OMA.S_resolution_weak_automatability

def c : Clause 1 := [((0 : Fin 1), true), ((0 : Fin 1), false)]

def F : CNF 1 := [c]

def π : List (Clause 1) := [c, c, []]

theorem sat : Sat F (fun _ => true) := by
  unfold Sat F c
  decide

theorem res : IsResolvent c c [] 0 := by
  unfold IsResolvent c
  decide

theorem refut : IsRefutation F π := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_ | _ | _ | n, hi⟩
  · left; simp [π, F]
  · left; simp [π, F]
  · right
    refine ⟨0, 1, 0, by norm_num, by norm_num, by simp [π], by simp [π], ?_⟩
    exact res
  · simp only [π, List.length_cons, List.length_nil] at hi
    omega

end OMA.ResWeakAutDisproof

open OMA.S_resolution_weak_automatability OMA.ResWeakAutDisproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_resolution_weak_automatability.main) := by
  intro h
  obtain ⟨f, -, hf⟩ := h 1
  have h1 : f (F, 3) = true := (hf F 3).1 ⟨fun _ => true, sat⟩
  have h2 : f (F, 3) = false := (hf F 3).2 ⟨π, refut, by simp [π]⟩
  rw [h1] at h2
  exact Bool.noConfusion h2
