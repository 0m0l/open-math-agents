import OMAStatements.S_mo_247865

open OMA.S_mo_247865
open AlgebraicGeometry CategoryTheory

universe u

namespace OMA.P_mo_247865

def D (n : ℕ) : ULift.{u} ℤ →+ ULift.{u} ℤ :=
  if n % 2 = 0 then 0 else AddMonoidHom.id _

end OMA.P_mo_247865

open OMA.P_mo_247865

theorem OMA.solution : type_of% @OMA.S_mo_247865.main := by
  intro k _ X _ π _ _ _ r s hrs
  intro U z x hx
  obtain ⟨W, hxW, a, ha⟩ := z.E.locally_onto x hx 1
  let V := W.val
  have h : V ≤ U := W.property.1
  let T₀ : Affines V := ⟨V, le_rfl, W.property.2⟩
  let F : Resolution V :=
    { group := fun _ _ => AddCommGrpCat.of (ULift ℤ)
      res := fun _ {_ _} _ => AddMonoidHom.id _
      res_id := by intros; rfl
      res_comp := by intros; rfl
      diff := fun n _ => D n
      natural_diff := by intros; rfl
      square := by
        intro n T b
        change D n (D (n + 1) b) = 0
        by_cases hn : n % 2 = 0
        · simp [D, hn]
        · have hn' : (n + 1) % 2 = 0 := by omega
          simp [D, hn']
      aug := fun _ => { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl }
      natural_aug := by intros; rfl
      aug_diff := by intros; rfl
      locally_onto := fun y hy m => ⟨T₀, hy, ULift.up m, rfl⟩
      exact_aug := by
        intro T b hb y hy
        refine ⟨T, le_rfl, hy, 0, ?_⟩
        change b.down = 0 at hb
        change 0 = b
        cases b
        cases hb
        rfl
      exact_diff := by
        intro n T b hb y hy
        change D n b = 0 at hb
        by_cases hn : n % 2 = 0
        · have hn' : (n + 1) % 2 ≠ 0 := by omega
          refine ⟨T, le_rfl, hy, b, ?_⟩
          change D (n + 1) b = b
          simp [D, hn']
        · have hb' : b = 0 := by simpa [D, hn] using hb
          exact ⟨T, le_rfl, hy, 0, by simp [D, hb']⟩ }
  have hW (T : Affines V) : inside h T ≤ W := T.property.1
  let g : Refinement h F z.E :=
    { app := fun n T =>
        if hn : n = 0 then
          { toFun := fun b => b.down • z.E.res n (hW T) (by simpa [show n = 0 from hn] using a)
            map_zero' := by change (0 : ℤ) • _ = _; simp
            map_add' := by intro b c; change (b.down + c.down) • _ = _; apply add_zsmul }
        else 0
      natural := by
        intro n W' T l b
        by_cases hn : n = 0
        · subst n
          simp [F, map_zsmul, z.E.res_comp]
        · simp [F, hn]
      chain := by
        intro n T b
        cases n with
        | zero => simp [F, D]
        | succ n => simp
      augmented := by
        intro T b
        change z.E.aug (inside h T) (b.down • z.E.res 0 (hW T) a) = b.down
        rw [map_zsmul, z.E.natural_aug, ha]
        simp }
  let H : GradedMap F r s 1 :=
    { app := fun _ _ => 0
      natural := by
        intro n W' T l b p
        simp [restriction] }
  refine ⟨V, h, hxW, F, g, H, ?_, ?_⟩
  · intro T b p
    have hp := p.nonneg
    simp at hp
    omega
  · intro n T b p
    simp [g, H, boundary] <;> rfl
