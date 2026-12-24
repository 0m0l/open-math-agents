import OMAStatements.S_mo_372863

namespace MO372863Helper

structure UpperTri2 where
  a : ℚ
  b : ℚ
  d : ℚ

lemma UpperTri2.mk_eq {x y : UpperTri2} (ha : x.a = y.a) (hb : x.b = y.b) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; simp_all

instance : Zero UpperTri2 := ⟨⟨0, 0, 0⟩⟩
instance : One UpperTri2 := ⟨⟨1, 0, 1⟩⟩
instance : Add UpperTri2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.d + y.d⟩⟩
instance : Neg UpperTri2 := ⟨fun x => ⟨-x.a, -x.b, -x.d⟩⟩
instance : Sub UpperTri2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.d - y.d⟩⟩
instance : Mul UpperTri2 := ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.d, x.d * y.d⟩⟩

instance : Ring UpperTri2 where
  add_assoc x y z := UpperTri2.mk_eq (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := UpperTri2.mk_eq (zero_add _) (zero_add _) (zero_add _)
  add_zero x := UpperTri2.mk_eq (add_zero _) (add_zero _) (add_zero _)
  add_comm x y := UpperTri2.mk_eq (add_comm _ _) (add_comm _ _) (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := UpperTri2.mk_eq (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := UpperTri2.mk_eq (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc x y z := UpperTri2.mk_eq
    (by show x.a * y.a * z.a = x.a * (y.a * z.a); ring)
    (by show x.a * y.a * z.b + (x.a * y.b + x.b * y.d) * z.d =
          x.a * (y.a * z.b + y.b * z.d) + x.b * (y.d * z.d); ring)
    (by show x.d * y.d * z.d = x.d * (y.d * z.d); ring)
  one_mul x := UpperTri2.mk_eq
    (by show 1 * x.a = x.a; ring)
    (by show 1 * x.b + 0 * x.d = x.b; ring)
    (by show 1 * x.d = x.d; ring)
  mul_one x := UpperTri2.mk_eq
    (by show x.a * 1 = x.a; ring)
    (by show x.a * 0 + x.b * 1 = x.b; ring)
    (by show x.d * 1 = x.d; ring)
  left_distrib x y z := UpperTri2.mk_eq
    (by show x.a * (y.a + z.a) = x.a * y.a + x.a * z.a; ring)
    (by show x.a * (y.b + z.b) + x.b * (y.d + z.d) =
          (x.a * y.b + x.b * y.d) + (x.a * z.b + x.b * z.d); ring)
    (by show x.d * (y.d + z.d) = x.d * y.d + x.d * z.d; ring)
  right_distrib x y z := UpperTri2.mk_eq
    (by show (x.a + y.a) * z.a = x.a * z.a + y.a * z.a; ring)
    (by show (x.a + y.a) * z.b + (x.b + y.b) * z.d =
          (x.a * z.b + x.b * z.d) + (y.a * z.b + y.b * z.d); ring)
    (by show (x.d + y.d) * z.d = x.d * z.d + y.d * z.d; ring)
  zero_mul x := UpperTri2.mk_eq
    (by show 0 * x.a = 0; ring)
    (by show 0 * x.b + 0 * x.d = 0; ring)
    (by show 0 * x.d = 0; ring)
  mul_zero x := UpperTri2.mk_eq
    (by show x.a * 0 = 0; ring)
    (by show x.a * 0 + x.b * 0 = 0; ring)
    (by show x.d * 0 = 0; ring)

instance : SMul UpperTri2 (ℚ × ℚ) := ⟨fun r v => (r.a * v.1 + r.b * v.2, r.d * v.2)⟩

instance : Module UpperTri2 (ℚ × ℚ) where
  one_smul v := Prod.ext (by show 1 * v.1 + 0 * v.2 = v.1; ring) (by show 1 * v.2 = v.2; ring)
  mul_smul r s v := Prod.ext
    (by show (r.a * s.a) * v.1 + (r.a * s.b + r.b * s.d) * v.2 =
          r.a * (s.a * v.1 + s.b * v.2) + r.b * (s.d * v.2); ring)
    (by show (r.d * s.d) * v.2 = r.d * (s.d * v.2); ring)
  smul_zero r := Prod.ext (by show r.a * 0 + r.b * 0 = 0; ring) (by show r.d * 0 = 0; ring)
  smul_add r v w := Prod.ext
    (by show r.a * (v.1 + w.1) + r.b * (v.2 + w.2) =
          (r.a * v.1 + r.b * v.2) + (r.a * w.1 + r.b * w.2); ring)
    (by show r.d * (v.2 + w.2) = r.d * v.2 + r.d * w.2; ring)
  add_smul r s v := Prod.ext
    (by show (r.a + s.a) * v.1 + (r.b + s.b) * v.2 =
          (r.a * v.1 + r.b * v.2) + (s.a * v.1 + s.b * v.2); ring)
    (by show (r.d + s.d) * v.2 = r.d * v.2 + s.d * v.2; ring)
  zero_smul v := Prod.ext (by show 0 * v.1 + 0 * v.2 = 0; ring) (by show 0 * v.2 = 0; ring)

instance : SMul UpperTri2 ℚ := ⟨fun r y => r.d * y⟩

instance : Module UpperTri2 ℚ where
  one_smul y := by show (1 : ℚ) * y = y; ring
  mul_smul r s y := by show (r.d * s.d) * y = r.d * (s.d * y); ring
  smul_zero r := by show r.d * (0 : ℚ) = 0; ring
  smul_add r y z := by show r.d * (y + z) = r.d * y + r.d * z; ring
  add_smul r s y := by show (r.d + s.d) * y = r.d * y + s.d * y; ring
  zero_smul y := by show (0 : ℚ) * y = 0; ring

lemma isSimple_Q : IsSimpleModule UpperTri2 ℚ := by
  have : Nontrivial (Submodule UpperTri2 ℚ) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have h1 : (1 : ℚ) ∈ (⊤ : Submodule UpperTri2 ℚ) := trivial
    rw [← h] at h1
    have h0 : (1 : ℚ) = 0 := h1
    norm_num at h0
  have : IsSimpleOrder (Submodule UpperTri2 ℚ) :=
    { eq_bot_or_eq_top := fun p => by
        by_cases hp : p = ⊥
        · exact Or.inl hp
        · right
          ext z
          simp only [Submodule.mem_top, iff_true]
          have hne : ∃ y : ℚ, y ∈ p ∧ y ≠ 0 := by
            by_contra hall
            push_neg at hall
            apply hp
            ext y
            simp only [Submodule.mem_bot]
            exact ⟨fun hy => hall y hy, fun hy => hy ▸ p.zero_mem⟩
          rcases hne with ⟨y, hy, hy0⟩
          have hsmul : (⟨0, 0, z * y⁻¹⟩ : UpperTri2) • y ∈ p := p.smul_mem _ hy
          have heq : (⟨0, 0, z * y⁻¹⟩ : UpperTri2) • y = z := by
            show z * y⁻¹ * y = z
            field_simp [hy0]
          rwa [heq] at hsmul }
  exact ⟨⟩

def projMap : (ℚ × ℚ) →ₗ[UpperTri2] ℚ where
  toFun v := v.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma projMap_surjective : Function.Surjective projMap :=
  fun y => ⟨(0, y), rfl⟩

lemma all_hom_zero (g : ℚ →ₗ[UpperTri2] (ℚ × ℚ)) : g = 0 := by
  have hg1 : g 1 = (0, 0) := by
    have h1 : (⟨1, 0, 0⟩ : UpperTri2) • (1 : ℚ) = 0 := by
      show (0 : ℚ) * 1 = 0; ring
    have h2 : (⟨0, 1, 0⟩ : UpperTri2) • (1 : ℚ) = 0 := by
      show (0 : ℚ) * 1 = 0; ring
    have hg_a : (⟨1, 0, 0⟩ : UpperTri2) • g 1 = (0, 0) := by
      rw [← g.map_smul, h1, g.map_zero]; rfl
    have hg_b : (⟨0, 1, 0⟩ : UpperTri2) • g 1 = (0, 0) := by
      rw [← g.map_smul, h2, g.map_zero]; rfl
    have hx : (g 1).1 = 0 := by
      have := congrArg Prod.fst hg_a
      change 1 * (g 1).1 + 0 * (g 1).2 = 0 at this
      linarith
    have hy : (g 1).2 = 0 := by
      have := congrArg Prod.fst hg_b
      change 0 * (g 1).1 + 1 * (g 1).2 = 0 at this
      linarith
    exact Prod.ext hx hy
  ext z
  · have hz : z = (⟨0, 0, z⟩ : UpperTri2) • (1 : ℚ) := by
      show z = z * 1; ring
    rw [hz, g.map_smul, hg1]
    show (0 : ℚ) * 0 + 0 * 0 = 0; ring
  · have hz : z = (⟨0, 0, z⟩ : UpperTri2) • (1 : ℚ) := by
      show z = z * 1; ring
    rw [hz, g.map_smul, hg1]
    show z * 0 = 0; ring

end MO372863Helper

theorem OMA.solution : type_of% @OMA.S_mo_372863.main :=
  ⟨MO372863Helper.UpperTri2, inferInstance,
   ℚ × ℚ, inferInstance, inferInstance,
   ℚ, inferInstance, inferInstance,
   MO372863Helper.isSimple_Q,
   ⟨MO372863Helper.projMap, MO372863Helper.projMap_surjective⟩,
   MO372863Helper.all_hom_zero⟩
