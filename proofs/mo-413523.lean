import OMAStatements.S_mo_413523
import Mathlib
-- ID: mo-413523
-- UTC: 2026-12-22T16:17:16Z
-- SHA: 7a179bc4300ccea104c82a70d3ec5cf5543f2da1
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_413523.main := by
  intro n i j hij
  let D := Fin (j.val - i.val - 1)
  let p : D → Fin (n + 1) := fun t => ⟨i.val + 1 + t.val, by unfold D at t; omega⟩
  have hp (t : D) : i < p t ∧ p t < j := by
    unfold D at t
    simp only [Fin.lt_def, p]
    constructor <;> omega
  have inj : Function.Injective p := by
    intro a b h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)
  let P := OMA.S_mo_413523.P n i j
  let f : P → D → Bool := fun s t => decide (p t ∈ s.val)
  have ord (s r : P) : f s ≤ f r ↔ s ≤ r := by
    constructor
    · intro h k hk
      obtain ⟨hl, hu⟩ := s.property.2.2 k hk
      by_cases a : k = i
      · exact a.symm ▸ r.property.1
      by_cases b : k = j
      · exact b.symm ▸ r.property.2.1
      let t : D := ⟨k.val - i.val - 1, by omega⟩
      have e : p t = k := by apply Fin.ext; dsimp [p, t]; omega
      have ht := h t
      by_contra hn
      simp [f, e, hk, hn] at ht
      exact (by decide : ¬ (true ≤ false)) ht
    · intro h t
      by_cases ht : p t ∈ s.val
      · have hr : p t ∈ r.val := h ht
        simp [f, ht, hr]
      · simp [f, ht]
  let g : (D → Bool) → P := fun u =>
    ⟨insert i (insert j ((Finset.univ.filter (fun t => u t = true)).image p)), by
      refine ⟨by simp, by simp, ?_⟩
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_image] at hk
      rcases hk with rfl | rfl | ⟨t, _, rfl⟩
      · exact ⟨le_rfl, hij⟩
      · exact ⟨hij, le_rfl⟩
      · exact ⟨(hp t).1.le, (hp t).2.le⟩⟩
  have right (u : D → Bool) : f (g u) = u := by
    funext t
    simp [f, g, (hp t).1.ne', (hp t).2.ne, inj.eq_iff]
  refine ⟨{ toFun := f, invFun := g, right_inv := right, left_inv := ?_,
            map_rel_iff' := fun {s r} => ord s r }⟩
  intro s
  exact le_antisymm ((ord _ _).mp (right (f s)).le) ((ord _ _).mp (right (f s)).ge)
