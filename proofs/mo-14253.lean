import OMAStatements.S_mo_14253
import Mathlib

open OMA.S_mo_14253

private def generatorAction (i : Fin 2) : Function.End (Bool × ℕ) :=
  if i = 0 then fun (b, n) => (!b, n)
  else fun (b, n) => (false, if b then n + 1 else n)

private def wordAction : M →* Function.End (Bool × ℕ) :=
  PresentedMonoid.lift generatorAction (by
    intro a b hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      funext x <;> rcases x with ⟨flag, n⟩ <;> cases flag <;> rfl)

private theorem alternatingAction (n : ℕ) :
    wordAction ((g1 * g2) ^ n) (true, 0) = (true, n) := by
  induction n with
  | zero => simp [Function.End.one_def]
  | succ n ih =>
    rw [pow_succ', map_mul]
    change wordAction (g1 * g2) (wordAction ((g1 * g2) ^ n) (true, 0)) = (true, n + 1)
    rw [ih, map_mul]
    rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  classical
  rintro ⟨g3, span⟩
  have hinj : Function.Injective (fun n : ℕ => (g1 * g2) ^ n) := by
    intro i j h
    have hpair := congrArg (fun x : M => wordAction x (true, 0)) h
    rw [alternatingAction, alternatingAction] at hpair
    exact congrArg Prod.snd hpair
  have : Infinite M := Infinite.of_injective _ hinj
  let unit : MonoidAlgebra ℝ M := 1
  let first := MonoidAlgebra.of ℝ M g1
  let second := MonoidAlgebra.of ℝ M g2
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset
    (unit.coeff.support ∪ first.coeff.support ∪ second.coeff.support ∪ g3.coeff.support)
  simp only [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hm
  obtain ⟨⟨⟨hunit, hfirst⟩, hsecond⟩, hthird⟩ := hm
  obtain ⟨a, b, c, d, h⟩ := span (MonoidAlgebra.single m 1)
  change MonoidAlgebra.single m 1 = a • unit + b • first + c • second + d • g3 at h
  have hc := congrArg (fun x : MonoidAlgebra ℝ M => x.coeff m) h
  simp [MonoidAlgebra.coeff_add,
    hunit, hfirst, hsecond, hthird] at hc
