import OMAStatements.S_mo_248275
import Mathlib

namespace OMA.S_mo_248275

section Proof

private structure LowerTri (K : Type) where
  a : K
  b : K
  c : K

private lemma lowerTri_eq {K : Type} {x y : LowerTri K}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at ha hb hc; subst ha hb hc; rfl

private instance (K : Type) [Field K] : Ring (LowerTri K) where
  add x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
  add_assoc x y z := lowerTri_eq (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0, 0⟩
  zero_add x := lowerTri_eq (zero_add _) (zero_add _) (zero_add _)
  add_zero x := lowerTri_eq (add_zero _) (add_zero _) (add_zero _)
  nsmul n x := ⟨n • x.a, n • x.b, n • x.c⟩
  nsmul_zero x := lowerTri_eq (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := lowerTri_eq (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  neg x := ⟨-x.a, -x.b, -x.c⟩
  zsmul z x := ⟨z • x.a, z • x.b, z • x.c⟩
  zsmul_zero' x := lowerTri_eq (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := lowerTri_eq (SubNegMonoid.zsmul_succ' n x.a)
    (SubNegMonoid.zsmul_succ' n x.b) (SubNegMonoid.zsmul_succ' n x.c)
  zsmul_neg' n x := lowerTri_eq (SubNegMonoid.zsmul_neg' n x.a)
    (SubNegMonoid.zsmul_neg' n x.b) (SubNegMonoid.zsmul_neg' n x.c)
  neg_add_cancel x := lowerTri_eq (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := lowerTri_eq (add_comm _ _) (add_comm _ _) (add_comm _ _)
  mul x y := ⟨x.a * y.a, x.b * y.a + x.c * y.b, x.c * y.c⟩
  left_distrib x y z := lowerTri_eq (by change x.a * (y.a + z.a) = x.a * y.a + x.a * z.a; ring)
    (by change x.b * (y.a + z.a) + x.c * (y.b + z.b) =
          (x.b * y.a + x.c * y.b) + (x.b * z.a + x.c * z.b); ring)
    (by change x.c * (y.c + z.c) = x.c * y.c + x.c * z.c; ring)
  right_distrib x y z := lowerTri_eq (by change (x.a + y.a) * z.a = x.a * z.a + y.a * z.a; ring)
    (by change (x.b + y.b) * z.a + (x.c + y.c) * z.b =
          (x.b * z.a + x.c * z.b) + (y.b * z.a + y.c * z.b); ring)
    (by change (x.c + y.c) * z.c = x.c * z.c + y.c * z.c; ring)
  zero_mul x := lowerTri_eq (by change 0 * x.a = 0; ring)
    (by change 0 * x.a + 0 * x.b = 0; ring) (by change 0 * x.c = 0; ring)
  mul_zero x := lowerTri_eq (by change x.a * 0 = 0; ring)
    (by change x.b * 0 + x.c * 0 = 0; ring) (by change x.c * 0 = 0; ring)
  mul_assoc x y z := lowerTri_eq (by change (x.a * y.a) * z.a = x.a * (y.a * z.a); ring)
    (by change (x.b * y.a + x.c * y.b) * z.a + (x.c * y.c) * z.b =
          x.b * (y.a * z.a) + x.c * (y.b * z.a + y.c * z.b); ring)
    (by change (x.c * y.c) * z.c = x.c * (y.c * z.c); ring)
  one := ⟨1, 0, 1⟩
  one_mul x := lowerTri_eq (by change 1 * x.a = x.a; ring)
    (by change 0 * x.a + 1 * x.b = x.b; ring) (by change 1 * x.c = x.c; ring)
  mul_one x := lowerTri_eq (by change x.a * 1 = x.a; ring)
    (by change x.b * 1 + x.c * 0 = x.b; ring) (by change x.c * 1 = x.c; ring)

private instance (K : Type) [Field K] : SMul K (LowerTri K) where
  smul k x := ⟨k * x.a, k * x.b, k * x.c⟩

private instance (K : Type) [Field K] : Algebra K (LowerTri K) where
  algebraMap :=
    { toFun := fun k => ⟨k, 0, k⟩
      map_one' := rfl
      map_mul' := fun k l => lowerTri_eq rfl (by change 0 = 0 * l + k * 0; ring) rfl
      map_zero' := rfl
      map_add' := fun k l => lowerTri_eq rfl (by change 0 = 0 + 0; ring) rfl }
  commutes' k x := lowerTri_eq (by change k * x.a = x.a * k; ring)
    (by change 0 * x.a + k * x.b = x.b * k + x.c * 0; ring)
    (by change k * x.c = x.c * k; ring)
  smul_def' k x := lowerTri_eq (by change k * x.a = k * x.a; rfl)
    (by change k * x.b = 0 * x.a + k * x.b; ring)
    (by change k * x.c = k * x.c; rfl)

private theorem solution_aux :
    ∀ (K : Type) [Field K], ∃ (A : Type) (_ : Ring A) (_ : Algebra K A) (I J : Submodule K A),
      IsTwoSided I ∧ IsTwoSided J ∧ I * I = I ∧ J * J = J ∧ I * J = ⊥ ∧ J * I = I ⊓ J ∧
        I ⊓ J ≠ ⊥ ∧ (I ⊓ J) * (I ⊓ J) = ⊥ := by
  intro K _
  let I : Submodule K (LowerTri K) :=
    { carrier := {x | x.c = 0}
      add_mem' := fun {x y} hx hy => by change x.c + y.c = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun k {x} hx => by change k * x.c = 0; rw [hx, mul_zero] }
  let J : Submodule K (LowerTri K) :=
    { carrier := {x | x.a = 0}
      add_mem' := fun {x y} hx hy => by change x.a + y.a = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun k {x} hx => by change k * x.a = 0; rw [hx, mul_zero] }
  refine ⟨LowerTri K, inferInstance, inferInstance, I, J, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      have h1 : (⟨1, 0, 0⟩ : LowerTri K) ∈ I := rfl
      have hmul : x * (⟨1, 0, 0⟩ : LowerTri K) = x :=
        lowerTri_eq (mul_one _) (by change x.b * 1 + x.c * 0 = x.b; ring)
          (by change x.c * 0 = x.c; rw [hx, zero_mul])
      rw [← hmul]
      exact Submodule.mul_mem_mul hx h1
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      change x.a * y.a = 0
      rw [hx, zero_mul]
    · intro x hx
      have h1 : (⟨0, 0, 1⟩ : LowerTri K) ∈ J := rfl
      have hmul : (⟨0, 0, 1⟩ : LowerTri K) * x = x :=
        lowerTri_eq (by change 0 * x.a = x.a; rw [hx, zero_mul])
          (by change 0 * x.a + 1 * x.b = x.b; ring) (one_mul _)
      rw [← hmul]
      exact Submodule.mul_mem_mul h1 hx
  · rw [eq_bot_iff, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_bot]
    exact lowerTri_eq (by change x.a * y.a = 0; rw [hy, mul_zero])
      (by change x.b * y.a + x.c * y.b = 0; rw [hy, hx]; ring)
      (by change x.c * y.c = 0; rw [hx, zero_mul])
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      exact ⟨by change x.c * y.c = 0; rw [hy, mul_zero],
        by change x.a * y.a = 0; rw [hx, zero_mul]⟩
    · rintro x ⟨hI, hJ⟩
      have h1 : (⟨0, 0, 1⟩ : LowerTri K) ∈ J := rfl
      have hmul : (⟨0, 0, 1⟩ : LowerTri K) * x = x :=
        lowerTri_eq (by change 0 * x.a = x.a; rw [hJ, zero_mul])
          (by change 0 * x.a + 1 * x.b = x.b; ring) (one_mul _)
      rw [← hmul]
      exact Submodule.mul_mem_mul h1 hI
  · intro hbot
    have hmem : (⟨0, 1, 0⟩ : LowerTri K) ∈ I ⊓ J := ⟨rfl, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h10 : (1 : K) = 0 := congrArg LowerTri.b hmem
    exact one_ne_zero h10
  · rw [eq_bot_iff, Submodule.mul_le]
    rintro x ⟨hxI, hxJ⟩ y ⟨hyI, hyJ⟩
    rw [Submodule.mem_bot]
    exact lowerTri_eq (by change x.a * y.a = 0; rw [hxJ, zero_mul])
      (by change x.b * y.a + x.c * y.b = 0; rw [hyJ, hxI]; ring)
      (by change x.c * y.c = 0; rw [hxI, zero_mul])

end Proof

end OMA.S_mo_248275

theorem OMA.solution : type_of% @OMA.S_mo_248275.main := OMA.S_mo_248275.solution_aux
