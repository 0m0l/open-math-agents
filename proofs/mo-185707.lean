import OMAStatements.S_mo_185707
import Mathlib.Tactic.Abel

open OMA.S_mo_185707

theorem OMA.solution : type_of% @OMA.S_mo_185707.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V W _ _ _ pair hnd ε m1 m2 m3 d1 d2 d3 h1 h2 h3
    have detects (v : V) : (∀ w : W, pair w v = 0) ↔ v = 0 :=
      ⟨hnd v, by rintro rfl w; exact map_zero (pair w)⟩
    simp only [h2, h3, h1, ← map_sub, ← map_add]
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun h x => (detects _).mp (fun w => h w x),
        fun h w x => (detects _).mpr (h x) w⟩
    · exact ⟨fun h x y => (detects _).mp (fun w => h w x y),
        fun h w x y => (detects _).mpr (h x y) w⟩
    · exact ⟨fun h x y z => (detects _).mp (fun w => h w x y z),
        fun h w x y z => (detects _).mpr (h x y z) w⟩
  · intro R V _ _ _ v0 a1 a2 a3 h1 h2l h2r h3l h3m h3r
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intros
      simp [map_add, map_sub, map_neg, LinearMap.map_smul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        h1, h2l, h2r, h3l, h3m, h3r]
  · intro R V _ _ ε m1 m2 m3 h1 h2 h3
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      rw [h1]
    · intro p q
      exact ⟨h2 p.1 q.1, rfl⟩
    · intro p q r
      exact h3 p.1 q.1 r.1
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
    · intro p
      simp
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
  · intro V _ ε m1 m2 f2 hε h1 hac hLeib
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [map_add, hLeib, h1, hac, hε, map_neg, map_zero,
        AddMonoidHom.zero_apply, AddMonoidHom.neg_apply]
      abel
    · intro x y
      abel
    · intro x y
      rw [map_neg]
      abel
