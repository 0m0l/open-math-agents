import OMAStatements.S_mo_499669
import Mathlib
-- Credit: @pankajarm
open CategoryTheory Abelian

namespace OMA.X274w3B

universe u v w

theorem ext1_subsingleton {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (X : C) {S : ShortComplex C} (hS : S.ShortExact)
    (hsurj : Function.Surjective ((Ext.mk₀ S.g).postcomp X (add_zero 0)))
    (h1 : Subsingleton (Ext X S.X₂ 1)) : Subsingleton (Ext X S.X₁ 1) := by
  refine subsingleton_of_forall_eq 0 (fun x₁ => ?_)
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ X hS x₁
    (Subsingleton.elim _ _) (n₀ := 0) rfl
  obtain ⟨x₂, hx₂⟩ := hsurj x₃
  rw [← hx₃, ← hx₂]
  change (x₂.comp (Ext.mk₀ S.g) (add_zero 0)).comp hS.extClass _ = 0
  rw [Ext.comp_assoc x₂ (Ext.mk₀ S.g) hS.extClass (add_zero 0) (zero_add 1) (by omega),
    hS.comp_extClass, Ext.comp_zero]

theorem conn_bijective {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (X : C) {S : ShortComplex C} (hS : S.ShortExact)
    (h1 : Subsingleton (Ext X S.X₂ 1)) (h2 : Subsingleton (Ext X S.X₂ 2)) :
    Function.Bijective (hS.extClass.postcomp X (show 1 + 1 = 2 by rfl)) := by
  constructor
  · rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ X hS x (n₁ := 2) rfl hx
    rw [← hx₂, Subsingleton.elim x₂ 0, Ext.zero_comp]
  · intro x₁
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ X hS x₁
      (Subsingleton.elim _ _) (n₀ := 1) rfl
    exact ⟨x₃, hx₃⟩

theorem finrank_conn {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (X : C) {S : ShortComplex C} (hS : S.ShortExact)
    (h1 : Subsingleton (Ext X S.X₂ 1)) (h2 : Subsingleton (Ext X S.X₂ 2)) :
    Module.finrank ℤ (Ext X S.X₃ 1) = Module.finrank ℤ (Ext X S.X₁ 2) :=
  LinearEquiv.finrank_eq
    (AddEquiv.ofBijective _ (conn_bijective X hS h1 h2)).toIntLinearEquiv

theorem picard_gen (s : Set (Option ℂ)) (r : ℕ)
    (hr : OMA.S_mo_499669.coverEuler s = 2 + (r : ℤ)) :
    OMA.S_mo_499669.PicardRank s r := by
  intro C _ J _ _ O units i exp z hS hsurj hO1 hO2 b hb0 hb4 hb3 heu
  let S := ShortComplex.mk i exp z
  have hsub : Subsingleton (Sheaf.H (OMA.S_mo_499669.Zsheaf J) 1) :=
    ext1_subsingleton (S := S) _ hS hsurj hO1
  have hb1 : b 1 = 0 := by
    simp only [b]
    rw [Module.finrank_zero_of_subsingleton]; rfl
  have hfin := finrank_conn (S := S) _ hS hO1 hO2
  have hb2 : b 2 = (Module.finrank ℤ (Sheaf.H units 1) : ℤ) := by
    simp only [b]
    exact_mod_cast hfin.symm
  have : (Module.finrank ℤ (Sheaf.H units 1) : ℤ) = r := by
    rw [← hb2]; linarith
  exact_mod_cast this

theorem inter_secant : OMA.S_mo_499669.intersections OMA.S_mo_499669.secant =
    {some (0 : ℂ), some 1, some (-1)} := by
  ext p
  rcases p with _ | t
  · simp [OMA.S_mo_499669.intersections, OMA.S_mo_499669.secant, OMA.S_mo_499669.cubic,
      OMA.S_mo_499669.linePoint]
  · simp only [OMA.S_mo_499669.intersections, OMA.S_mo_499669.secant, OMA.S_mo_499669.cubic,
      OMA.S_mo_499669.linePoint, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Option.some.injEq]
    constructor
    · intro h
      have : t * (t - 1) * (t + 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · left; exact h''
        · right; left; linear_combination h''
      · right; right; linear_combination h'
    · rintro (rfl | rfl | rfl) <;> ring

theorem inter_flex : OMA.S_mo_499669.intersections OMA.S_mo_499669.flex = {some (0 : ℂ)} := by
  ext p
  rcases p with _ | t
  · simp [OMA.S_mo_499669.intersections, OMA.S_mo_499669.flex, OMA.S_mo_499669.cubic,
      OMA.S_mo_499669.linePoint]
  · simp only [OMA.S_mo_499669.intersections, OMA.S_mo_499669.flex, OMA.S_mo_499669.cubic,
      OMA.S_mo_499669.linePoint, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Option.some.injEq]
    constructor
    · intro h
      have : t ^ 3 = 0 := by linear_combination -h
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    · rintro rfl; ring

theorem ncard3 : ({some (0 : ℂ), some 1, some (-1)} : Set (Option ℂ)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · norm_num
  · norm_num

theorem allParts :
    (∀ x y z : ℂ, OMA.S_mo_499669.cubic x y z = 0 →
      -3*x^2 + z^2 = 0 → 2*y*z = 0 → y^2 + 2*x*z = 0 →
      x = 0 ∧ y = 0 ∧ z = 0) ∧
    OMA.S_mo_499669.intersections OMA.S_mo_499669.secant = {some (0 : ℂ), some 1, some (-1)} ∧
    OMA.S_mo_499669.intersections OMA.S_mo_499669.flex = {some (0 : ℂ)} ∧
    OMA.S_mo_499669.PicardRank (OMA.S_mo_499669.intersections OMA.S_mo_499669.secant) 5 ∧
    OMA.S_mo_499669.PicardRank (OMA.S_mo_499669.intersections OMA.S_mo_499669.flex) 3 := by
  refine ⟨?_, inter_secant, inter_flex, ?_, ?_⟩
  · intro x y z _ h1 h2 h3
    have hyz : y * z = 0 := by linear_combination h2 / 2
    rcases mul_eq_zero.mp hyz with hy | hz
    · subst hy
      have hxz : x * z = 0 := by linear_combination h3 / 2
      rcases mul_eq_zero.mp hxz with hx | hz
      · subst hx
        have : z ^ 2 = 0 := by linear_combination h1
        exact ⟨rfl, rfl, pow_eq_zero_iff (by norm_num) |>.mp this⟩
      · subst hz
        have : x ^ 2 = 0 := by linear_combination -h1 / 3
        exact ⟨pow_eq_zero_iff (by norm_num) |>.mp this, rfl, rfl⟩
    · subst hz
      have hx : x ^ 2 = 0 := by linear_combination -h1 / 3
      have hx' := pow_eq_zero_iff (by norm_num) |>.mp hx
      subst hx'
      have : y ^ 2 = 0 := by linear_combination h3
      exact ⟨rfl, pow_eq_zero_iff (by norm_num) |>.mp this, rfl⟩
  · apply picard_gen
    rw [inter_secant]
    simp only [OMA.S_mo_499669.coverEuler, ncard3]
    norm_num
  · apply picard_gen
    rw [inter_flex]
    simp only [OMA.S_mo_499669.coverEuler, Set.ncard_singleton]
    norm_num

end OMA.X274w3B

theorem OMA.solution : type_of% @OMA.S_mo_499669.main := OMA.X274w3B.allParts
