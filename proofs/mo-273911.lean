import OMAStatements.S_mo_273911
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273911.main := by
  -- The routine algebraic goals are all closed by the final `simp`; the lets stay in the goal.
  refine ⟨fun J _ e h ↦ ⟨?_, ?_, ?_, ?_, Function.bijective_iff_has_inverse.2
      ⟨fun x ↦ (⟨_, x, rfl⟩, ⟨_, x, rfl⟩), by rintro ⟨⟨_, a, rfl⟩, _, b, rfl⟩; simp [h], fun x ↦ ?_⟩⟩,
    fun J _ σ n h ↦ ⟨?_, ?_, ?_, ?_, by rintro _ ⟨⟨y, rfl⟩, z, hz⟩; rw [← h, ← hz]; simp [h],
      fun x ↦ ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, ?_⟩⟩,
    ⟨fun ⟨x, y⟩ ↦ ?_, ?_, fun H ⟨h1, h2⟩ ↦ by
      -- 1 = k • 2 + b with b ∈ H forces b + b = 2, so 2 ∈ 2(ZMod 4) ⊓ H = ⊥
      obtain ⟨_, ⟨k, rfl⟩, b, hb, h⟩ := AddSubgroup.mem_sup.1 (h2.ge (AddSubgroup.mem_top 1))
      exact absurd (h1.le ⟨⟨1, one_zsmul _⟩,
        (by decide : ∀ c b : ZMod 4, c * 2 + b = 1 → b + b = 2) k b (by simpa using h) ▸
          H.add_mem hb hb⟩) (by simp; decide)⟩,
    fun V _ _ σ n _ h ↦ by simp [h, show n ≠ 0 by omega]⟩
  all_goals simp [*] <;> intros <;> omega
