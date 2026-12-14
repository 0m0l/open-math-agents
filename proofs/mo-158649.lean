import OMAStatements.S_mo_158649
import Mathlib
open CategoryTheory Abelian OMA.S_mo_158649
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
private theorem aux {T X Y : C} {q : ℕ} {b : Ext X Y q} (hb : Admissible T b) (p k : ℕ) (hk : q+p=k) : Function.Surjective (fun a : Ext Y T p => b.comp a hk) ∧ (0 < p → Function.Injective (fun a : Ext Y T p => b.comp a hk)) := by
  induction hb generalizing k with
  | start X =>
    have he : k = p := by omega
    cases he
    have hid (x : Ext X T p) : (Ext.mk₀ (𝟙 X)).comp x hk = x := by simp
    simpa only [hid] using (show Function.Surjective (fun x : Ext X T p => x) ∧ (0 < p → Function.Injective (fun x : Ext X T p => x)) from ⟨Function.surjective_id, fun _ => Function.injective_id⟩)
  | @step S h van Y q a ha ih =>
    let d := fun z : Ext S.X₁ T (q+p) => h.extClass.comp z (show 1+(q+p)=k by omega)
    have fac (z : Ext Y T p) : (h.extClass.comp a rfl).comp z hk = d (a.comp z rfl) := by
      apply Ext.comp_assoc <;> omega
    constructor
    · intro z
      have hv : Subsingleton (Ext S.X₂ T k) := (show (q+p)+1=k by omega) ▸ van (q+p)
      obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₃ h T z (hv.elim _ _) (show 1+(q+p)=k by omega)
      obtain ⟨x,rfl⟩ := (ih (q+p) rfl).1 y
      exact ⟨x,(fac x).trans hy⟩
    · intro hp x y hxy
      apply (ih (q+p) rfl).2 hp
      have hz : d ((a.comp x rfl) - (a.comp y rfl)) = 0 := by
        have e := (fac x).symm.trans (hxy.trans (fac y))
        apply add_right_cancel (b := d (a.comp y rfl))
        rw [zero_add]
        apply Eq.trans _ e
        
        change h.extClass.comp _ _ + h.extClass.comp _ _ = h.extClass.comp _ _
        rw [← Ext.comp_add, sub_add_cancel]
      obtain ⟨t,ht⟩ := Ext.contravariant_sequence_exact₁ h T _ _ hz
      obtain ⟨l,hl⟩ : ∃ l, q+p=l+1 := ⟨q+p-1, by omega⟩
      have inst : Subsingleton (Ext S.X₂ T (q+p)) := hl ▸ van l
      have ht0 : t = 0 := inst.elim _ _
      rw [ht0] at ht
      simpa using (sub_eq_zero.mp (by simpa using ht.symm) : a.comp x rfl = a.comp y rfl)

theorem OMA.solution : type_of% @OMA.S_mo_158649.main := by
  intro C _ _ _ _ X q _ b hb p
  exact aux hb p (p+q) (by omega)
