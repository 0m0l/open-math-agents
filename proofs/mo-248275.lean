import OMAStatements.S_mo_248275
import Mathlib

namespace OMA.S_mo_248275

private structure Tri (K : Type) where
  a : K
  b : K
  c : K

private lemma tri_eq {K : Type} {x y : Tri K}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at ha hb hc; subst ha hb hc; rfl

private instance (K : Type) [Field K] : Ring (Tri K) := by
  letI : Add (Tri K) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
  letI : Mul (Tri K) := ⟨fun x y => ⟨x.a * y.a, x.b * y.a + x.c * y.b, x.c * y.c⟩⟩
  letI : Neg (Tri K) := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
  letI : Zero (Tri K) := ⟨⟨0, 0, 0⟩⟩
  letI : One (Tri K) := ⟨⟨1, 0, 1⟩⟩
  have ha (x y : Tri K) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl
  have hm (x y : Tri K) : x * y = ⟨x.a * y.a, x.b * y.a + x.c * y.b, x.c * y.c⟩ := rfl
  have hn (x : Tri K) : -x = ⟨-x.a, -x.b, -x.c⟩ := rfl
  have h0 : (0 : Tri K) = ⟨0, 0, 0⟩ := rfl
  have h1 : (1 : Tri K) = ⟨1, 0, 1⟩ := rfl
  apply Ring.ofMinimalAxioms
  all_goals
    intros
    apply tri_eq <;> simp only [ha, hm, hn, h0, h1] <;> ring

private instance (K : Type) [Field K] : SMul K (Tri K) where
  smul k x := ⟨k * x.a, k * x.b, k * x.c⟩

private instance (K : Type) [Field K] : Algebra K (Tri K) where
  algebraMap :=
    { toFun := fun k => ⟨k, 0, k⟩
      map_one' := rfl
      map_mul' := fun k l => tri_eq rfl (by change 0 = 0 * l + k * 0; ring) rfl
      map_zero' := rfl
      map_add' := fun k l => tri_eq rfl (by change 0 = 0 + 0; ring) rfl }
  commutes' k x := tri_eq (by change k * x.a = x.a * k; ring)
    (by change 0 * x.a + k * x.b = x.b * k + x.c * 0; ring)
    (by change k * x.c = x.c * k; ring)
  smul_def' k x := tri_eq (by change k * x.a = k * x.a; rfl)
    (by change k * x.b = 0 * x.a + k * x.b; ring)
    (by change k * x.c = k * x.c; rfl)

end OMA.S_mo_248275

open OMA.S_mo_248275

theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  let I : Submodule K (Tri K) :=
    { carrier := {x | x.c = 0}
      add_mem' := fun {x y} hx hy => by change x.c + y.c = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun k {x} hx => by change k * x.c = 0; rw [hx, mul_zero] }
  let J : Submodule K (Tri K) :=
    { carrier := {x | x.a = 0}
      add_mem' := fun {x y} hx hy => by change x.a + y.a = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun k {x} hx => by change k * x.a = 0; rw [hx, mul_zero] }
  have zero : I * J = ⊥ := by
    rw [eq_bot_iff, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_bot]
    exact tri_eq (by change x.a * y.a = 0; rw [hy, mul_zero])
      (by change x.b * y.a + x.c * y.b = 0; rw [hy, hx]; ring)
      (by change x.c * y.c = 0; rw [hx, zero_mul])
  refine ⟨Tri K, inferInstance, inferInstance, I, J, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x hx
    exact ⟨by change a.c * x.c = 0; rw [hx, mul_zero], by change x.c * a.c = 0; rw [hx, zero_mul]⟩
  · intro a x hx
    exact ⟨by change a.a * x.a = 0; rw [hx, mul_zero], by change x.a * a.a = 0; rw [hx, zero_mul]⟩
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      change x.c * y.c = 0
      rw [hx, zero_mul]
    · intro x hx
      have h1 : (⟨1, 0, 0⟩ : Tri K) ∈ I := rfl
      have hmul : x * (⟨1, 0, 0⟩ : Tri K) = x :=
        tri_eq (mul_one _) (by change x.b * 1 + x.c * 0 = x.b; ring)
          (by change x.c * 0 = x.c; rw [hx, zero_mul])
      rw [← hmul]
      exact Submodule.mul_mem_mul hx h1
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      change x.a * y.a = 0
      rw [hx, zero_mul]
    · intro x hx
      have h1 : (⟨0, 0, 1⟩ : Tri K) ∈ J := rfl
      have hmul : (⟨0, 0, 1⟩ : Tri K) * x = x :=
        tri_eq (by change 0 * x.a = x.a; rw [hx, zero_mul])
          (by change 0 * x.a + 1 * x.b = x.b; ring) (one_mul _)
      rw [← hmul]
      exact Submodule.mul_mem_mul h1 hx
  · exact zero
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      exact ⟨by change x.c * y.c = 0; rw [hy, mul_zero],
        by change x.a * y.a = 0; rw [hx, zero_mul]⟩
    · rintro x ⟨hI, hJ⟩
      have h1 : (⟨0, 0, 1⟩ : Tri K) ∈ J := rfl
      have hmul : (⟨0, 0, 1⟩ : Tri K) * x = x :=
        tri_eq (by change 0 * x.a = x.a; rw [hJ, zero_mul])
          (by change 0 * x.a + 1 * x.b = x.b; ring) (one_mul _)
      rw [← hmul]
      exact Submodule.mul_mem_mul h1 hI
  · intro hbot
    have hmem : (⟨0, 1, 0⟩ : Tri K) ∈ I ⊓ J := ⟨rfl, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h10 : (1 : K) = 0 := congrArg Tri.b hmem
    exact one_ne_zero h10
  · apply eq_bot_iff.mpr
    rw [← zero]
    rw [Submodule.mul_le]
    exact fun _ hx _ hy => Submodule.mul_mem_mul hx.1 hy.2
