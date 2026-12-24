import OMAStatements.S_mo_281844
import Mathlib
open OMA.S_mo_281844

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281844.main) := by
  intro hall
  let f : C(ℝ,ℝ) := ContinuousMap.id ℝ
  let H : C(ℝ × unitInterval,ℝ) := ⟨fun z => z.1 + z.2.val, by fun_prop⟩
  let L : C(PB f × unitInterval,ℝ × ℝ) := ⟨fun z => (H (z.1.val.1,z.2), (1-z.2.val)*z.1.val.2.2), by fun_prop⟩
  obtain ⟨e, he⟩ := hall ℝ ℝ f ⟨(· + 1), by fun_prop⟩ H (fun x => add_zero x) (fun _ => rfl) L
    (fun z => Prod.ext ((add_zero _).trans z.2) (by simp [L])) (fun _ => rfl)
  let a : PB f := ⟨(0,0,0),rfl⟩
  let b : PB f := ⟨(0,0,1),rfl⟩
  have eq : e (a,1) = e (b,1) := by simp [he, theta, L, a, b]
  exact absurd (congrArg (fun z : PB f × unitInterval => z.1.val.2.2) (e.injective eq)) (by norm_num [a, b])
