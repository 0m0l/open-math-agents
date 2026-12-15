import OMAStatements.S_mo_132792

/-
Eliminating sorts in first-order logic (mo-132792).
Source question by Mozibur Ullah, https://mathoverflow.net/questions/132792
Scope here is the formal translation theorem. See issue #187855 about the broader question.

Left to Solve, https://github.com/lefttosolve2/open-math-agents
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
Statement and first proof by @AndrewG179 (#170822).
Based on the shorter proof by @jacksundaynature (#189486), also filed by
@gabriellignelli (#240093). Modified by @science-prince to extend predicates
and functions uniformly and eliminate sorted witnesses via the range of a map.
-/

open OMA.S_mo_132792
open Function (Injective extend)

theorem OMA.solution : type_of% @OMA.S_mo_132792.main := by
  intro L M
  classical
  -- The extra point handles ill-sorted inputs even when some sorts are empty.
  let j (s) (x : M.D s) : Option (Sigma M.D) := some ⟨s, x⟩
  have h (s) : Injective (j s) := fun _ _ e => by simpa [j] using e
  let E {n} (c : Fin n → L.S) := Pi.map (fun i => j (c i))
  have I {n} (c : Fin n → L.S) : Injective (E c) := .piMap fun _ => h _
  let N : Flat L := ⟨_,
    fun f => extend (E (L.inp f)) (fun b => j _ (M.fn f b)) fun _ => none,
    fun r => extend (E (L.arg r)) (M.rel r) fun _ => False,
    fun s => Set.range (j s)⟩
  have tm {n c s} (t : @T L n c s) (e) : eval N (fun i => j _ (e i)) (erase t) = j _ (val M e t) := by
    induction t with
    | var => rfl
    | app f a ih =>
      simp only [erase, eval, val, ih]
      exact (I _).extend_apply (fun b => j _ (M.fn f b)) (fun _ => none) _
  refine ⟨N, j, fun p => ?_⟩
  induction p <;> intro e <;> simp only [tr, holds, sat, eval, Fin.cases_zero, *]
  case eq => exact (h _).eq_iff
  case rel r _ => exact iff_of_eq ((I _).extend_apply (M.rel r) (fun _ => False) _)
  case ex s p ih =>
    refine (Set.exists_range_iff (f := j s)).trans (exists_congr fun y => ?_)
    convert ih (Fin.cases y e) using 2
    funext i
    exact i.cases rfl fun _ => rfl
