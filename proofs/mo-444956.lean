import OMAStatements.S_mo_444956
open OMA.S_mo_444956
private theorem normalForm {G : Type*} [Group G] (F : MarkedMap G) (i j : Bool) (n : ℤ) : F.mon i j n = (cond i (F.mon false true 0) 1)⁻¹ * F.mon false false 1 ^ n * cond j (F.mon false true 0) 1 := by
  have hp : F.mon false false n = F.mon false false 1 ^ n := by
    simpa using (MonoidHom.mk' (fun x : Multiplicative ℤ => F.mon false false x.toAdd) fun x y => F.comp_mon _ _ _ x.toAdd y.toAdd).map_zpow (.ofAdd 1) n
  have h t : F.mon false t 0 = cond t (F.mon false true 0) 1 := by cases t <;> simp [F.id_mon]
  rw [mul_assoc, ← hp, ← h i, ← h j, ← F.comp_mon, add_zero, eq_inv_mul_iff_mul_eq, ← F.comp_mon, zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_444956.main := by
  intro G _ _
  refine ⟨⟨fun F H e => ?_, fun ⟨a, b⟩ => ⟨⟨fun i j n => (cond i b 1)⁻¹ * a ^ n * cond j b 1, by simp, by intros; simp [zpow_add, mul_assoc]⟩, by simp⟩⟩, fun F => by simpa using normalForm F true true 1⟩
  have : F.mon = H.mon := by
    funext i j n
    simp only [Prod.mk.injEq] at e
    rw [normalForm F, normalForm H, e.1, e.2]
  cases F; cases H; congr
