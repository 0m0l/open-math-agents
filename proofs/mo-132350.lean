import OMAStatements.S_mo_132350
import Mathlib

open OMA.S_mo_132350 in
theorem OMA.solution : type_of% @OMA.S_mo_132350.main := by
  refine ⟨?_, ?_⟩
  · intro n a s hs hd
    have key : Function.Injective (fun i => (decide (a.x ≤ (s i).x), decide (a.y ≤ (s i).y))) := by
      intro i j hij
      by_contra hne
      apply hd i j hne
      obtain ⟨hri, hxi, hyi⟩ := hs i
      obtain ⟨hrj, hxj, hyj⟩ := hs j
      simp only [Prod.mk.injEq, decide_eq_decide] at hij
      obtain ⟨hx, hy⟩ := hij
      rw [abs_lt] at hxi hyi hxj hyj
      unfold hit; rw [abs_lt, abs_lt]
      rcases le_or_gt a.x (s i).x with h1 | h1 <;> rcases le_or_gt a.x (s j).x with h3 | h3 <;>
      rcases le_or_gt a.y (s i).y with h2 | h2 <;> rcases le_or_gt a.y (s j).y with h4 | h4 <;>
      first
      | (exfalso; have := hx.mp h1; linarith)
      | (exfalso; have := hx.mpr h3; linarith)
      | (exfalso; have := hy.mp h2; linarith)
      | (exfalso; have := hy.mpr h4; linarith)
      | (refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith)
    have := Fintype.card_le_of_injective _ key
    simpa using this
  · intro hB
    let a : Sq := ⟨0, 0, 1, one_pos⟩
    let s : Fin 5 → Sq := ![⟨-2, -2, 1, one_pos⟩, ⟨0, -2, 1, one_pos⟩, ⟨2, -2, 1, one_pos⟩,
      ⟨-2, 0, 1, one_pos⟩, ⟨2, 0, 1, one_pos⟩]
    have h := hB 5 a s ?_ ?_
    · norm_num at h
    · intro i
      fin_cases i <;> simp [touch, s, a, abs_le] <;> norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [hit, s, abs_lt] <;> norm_num
