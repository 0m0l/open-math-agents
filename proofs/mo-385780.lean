import OMAStatements.S_mo_385780

private structure R5 where
  a : ZMod 3
  x : ZMod 3
  y : ZMod 3
  z1 : ZMod 3
  z2 : ZMod 3
  deriving DecidableEq

private lemma r5_ext {r s : R5} (ha : r.a = s.a) (hx : r.x = s.x) (hy : r.y = s.y)
    (hz1 : r.z1 = s.z1) (hz2 : r.z2 = s.z2) : r = s := by
  cases r; cases s; simp_all

private local instance : Zero R5 := ⟨⟨0, 0, 0, 0, 0⟩⟩
private local instance : One R5 := ⟨⟨1, 0, 0, 0, 0⟩⟩
private local instance : Add R5 :=
  ⟨fun r s => ⟨r.a + s.a, r.x + s.x, r.y + s.y, r.z1 + s.z1, r.z2 + s.z2⟩⟩
private local instance : Neg R5 :=
  ⟨fun r => ⟨-r.a, -r.x, -r.y, -r.z1, -r.z2⟩⟩
private local instance : Mul R5 :=
  ⟨fun r s =>
    ⟨r.a * s.a,
     r.a * s.x + r.x * s.a,
     r.a * s.y + r.y * s.a,
     r.a * s.z1 + r.z1 * s.a + r.y * s.x,
     r.a * s.z2 + r.z2 * s.a + r.x * s.x + r.x * s.y - r.y * s.y⟩⟩

@[simp] private lemma r5_zero_a : (0 : R5).a = 0 := rfl
@[simp] private lemma r5_zero_x : (0 : R5).x = 0 := rfl
@[simp] private lemma r5_zero_y : (0 : R5).y = 0 := rfl
@[simp] private lemma r5_zero_z1 : (0 : R5).z1 = 0 := rfl
@[simp] private lemma r5_zero_z2 : (0 : R5).z2 = 0 := rfl

@[simp] private lemma r5_one_a : (1 : R5).a = 1 := rfl
@[simp] private lemma r5_one_x : (1 : R5).x = 0 := rfl
@[simp] private lemma r5_one_y : (1 : R5).y = 0 := rfl
@[simp] private lemma r5_one_z1 : (1 : R5).z1 = 0 := rfl
@[simp] private lemma r5_one_z2 : (1 : R5).z2 = 0 := rfl

@[simp] private lemma r5_add_a (r s : R5) : (r + s).a = r.a + s.a := rfl
@[simp] private lemma r5_add_x (r s : R5) : (r + s).x = r.x + s.x := rfl
@[simp] private lemma r5_add_y (r s : R5) : (r + s).y = r.y + s.y := rfl
@[simp] private lemma r5_add_z1 (r s : R5) : (r + s).z1 = r.z1 + s.z1 := rfl
@[simp] private lemma r5_add_z2 (r s : R5) : (r + s).z2 = r.z2 + s.z2 := rfl

@[simp] private lemma r5_neg_a (r : R5) : (-r).a = -r.a := rfl
@[simp] private lemma r5_neg_x (r : R5) : (-r).x = -r.x := rfl
@[simp] private lemma r5_neg_y (r : R5) : (-r).y = -r.y := rfl
@[simp] private lemma r5_neg_z1 (r : R5) : (-r).z1 = -r.z1 := rfl
@[simp] private lemma r5_neg_z2 (r : R5) : (-r).z2 = -r.z2 := rfl

@[simp] private lemma r5_mul_a (r s : R5) : (r * s).a = r.a * s.a := rfl
@[simp] private lemma r5_mul_x (r s : R5) : (r * s).x = r.a * s.x + r.x * s.a := rfl
@[simp] private lemma r5_mul_y (r s : R5) : (r * s).y = r.a * s.y + r.y * s.a := rfl
@[simp] private lemma r5_mul_z1 (r s : R5) :
    (r * s).z1 = r.a * s.z1 + r.z1 * s.a + r.y * s.x := rfl
@[simp] private lemma r5_mul_z2 (r s : R5) :
    (r * s).z2 = r.a * s.z2 + r.z2 * s.a + r.x * s.x + r.x * s.y - r.y * s.y := rfl

private local instance r5Ring : Ring R5 where
  add_assoc r s t := by apply r5_ext <;> simp <;> ring
  zero_add r := by apply r5_ext <;> simp
  add_zero r := by apply r5_ext <;> simp
  add_comm r s := by apply r5_ext <;> simp <;> ring
  neg_add_cancel r := by apply r5_ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc r s t := by apply r5_ext <;> simp <;> ring
  one_mul r := by apply r5_ext <;> simp
  mul_one r := by apply r5_ext <;> simp
  left_distrib r s t := by apply r5_ext <;> simp <;> ring
  right_distrib r s t := by apply r5_ext <;> simp <;> ring
  zero_mul r := by apply r5_ext <;> simp
  mul_zero r := by apply r5_ext <;> simp

private lemma no_inv_f3 :
    ∀ a b c d : ZMod 3,
      let b00 := c * b
      let b10 := a * b + a * d - c * d
      let b01 := c * a
      let b11 := a * a + a * c - c * c
      a * a + c * b = 1 →
      a * c + c * d = 0 →
      b * a + d * b = 0 →
      b * c + d * d = 1 →
      d * a = b01 →
      b * a + b * c - d * c = b11 →
      d * b = -b01 →
      b * b + b * d - d * d = -b11 →
      b00 * b00 + b10 * b01 = 1 →
      b00 * b10 + b10 * b11 = 0 →
      b01 * b00 + b11 * b01 = 0 →
      b01 * b10 + b11 * b11 = 1 →
      False := by
  intro a b c d
  dsimp only
  have hz3 : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases hz3 a with rfl | rfl | rfl <;>
    rcases hz3 b with rfl | rfl | rfl <;>
    rcases hz3 c with rfl | rfl | rfl <;>
    rcases hz3 d with rfl | rfl | rfl <;>
    decide

private lemma zmod3_cube (t : ZMod 3) : t ^ 3 = t := by
  revert t
  decide

theorem OMA.solution : type_of% @OMA.S_mo_385780.main := by
  refine ⟨R5, r5Ring, ?_, ?_⟩
  · refine ⟨{
      toFun := fun r => MulOpposite.op ⟨r.a, r.y, -r.x, -r.z1, -r.z2⟩
      invFun := fun r => ⟨r.unop.a, -r.unop.y, r.unop.x, -r.unop.z1, -r.unop.z2⟩
      left_inv := fun r => by apply r5_ext <;> simp
      right_inv := fun r => by
        apply MulOpposite.unop_injective
        apply r5_ext <;> simp
      map_add' := fun r s => by
        apply MulOpposite.unop_injective
        apply r5_ext <;> simp <;> ring
      map_mul' := fun r s => by
        apply MulOpposite.unop_injective
        apply r5_ext <;> simp <;> ring
    }⟩
  · rintro ⟨f, hinv⟩
    let g : R5 → R5 := fun r => MulOpposite.unop (f r)
    have hg_add : ∀ r s : R5, g (r + s) = g r + g s := fun r s => by
      dsimp only [g]; rw [map_add]; rfl
    have hg_zero : g 0 = 0 := by dsimp only [g]; rw [map_zero]; rfl
    have hg_neg : ∀ r : R5, g (-r) = -g r := fun r => by
      dsimp only [g]; rw [map_neg]; rfl
    have hg_mul : ∀ r s : R5, g (r * s) = g s * g r := fun r s => by
      dsimp only [g]; rw [map_mul]; rfl
    have hg_inv : ∀ r : R5, g (g r) = r := hinv
    have hg_zsmul : ∀ (c : ZMod 3) (r : R5),
        g ⟨c * r.a, c * r.x, c * r.y, c * r.z1, c * r.z2⟩ =
        ⟨c * (g r).a, c * (g r).x, c * (g r).y, c * (g r).z1, c * (g r).z2⟩ := by
      intro c r
      have hc : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
      rcases hc with rfl | rfl | rfl
      · have h0 : (⟨0 * r.a, 0 * r.x, 0 * r.y, 0 * r.z1, 0 * r.z2⟩ : R5) = 0 := by apply r5_ext <;> simp
        rw [h0, hg_zero]
        apply r5_ext <;> simp
      · have h1 : (⟨1 * r.a, 1 * r.x, 1 * r.y, 1 * r.z1, 1 * r.z2⟩ : R5) = r := by apply r5_ext <;> simp
        rw [h1]
        apply r5_ext <;> simp
      · have h2 : (⟨2 * r.a, 2 * r.x, 2 * r.y, 2 * r.z1, 2 * r.z2⟩ : R5) = r + r := by
          apply r5_ext <;> simp <;> ring
        rw [h2, hg_add]
        apply r5_ext <;> simp <;> ring
    have hcube_a : ∀ r : R5, (r * r * r).a = r.a := fun r => by
      simp only [r5_mul_a]
      have := zmod3_cube r.a
      linear_combination this
    have hcube_zero : ∀ r : R5, r.a = 0 → r * r * r = 0 := fun r hr => by
      apply r5_ext <;> simp [hr]
    have hg_nil : ∀ r : R5, r.a = 0 → (g r).a = 0 := fun r hr => by
      have h1 : g (r * r * r) = 0 := by rw [hcube_zero r hr, hg_zero]
      have h2 : g (r * r * r) = g r * g r * g r := by rw [hg_mul, hg_mul, mul_assoc]
      rw [h2] at h1
      have h3 := congr_arg R5.a h1
      rw [hcube_a] at h3
      exact h3
    let X : R5 := ⟨0, 1, 0, 0, 0⟩
    let Y : R5 := ⟨0, 0, 1, 0, 0⟩
    let Z1 : R5 := ⟨0, 0, 0, 1, 0⟩
    let Z2 : R5 := ⟨0, 0, 0, 0, 1⟩
    have hYX : Y * X = Z1 := by apply r5_ext <;> simp [X, Y, Z1]
    have hXX : X * X = Z2 := by apply r5_ext <;> simp [X, Z2]
    have hXY : X * Y = Z2 := by apply r5_ext <;> simp [X, Y, Z2]
    have hYY : Y * Y = -Z2 := by apply r5_ext <;> simp [Y, Z2]
    have hgX_a : (g X).a = 0 := hg_nil X rfl
    have hgY_a : (g Y).a = 0 := hg_nil Y rfl
    have hgZ1_eq : g Z1 = g X * g Y := by rw [← hYX, hg_mul]
    have hgZ2_eq : g Z2 = g X * g X := by rw [← hXX, hg_mul]
    have hgZ1_a : (g Z1).a = 0 := by rw [hgZ1_eq]; simp [hgX_a]
    have hgZ1_x : (g Z1).x = 0 := by rw [hgZ1_eq]; simp [hgX_a, hgY_a]
    have hgZ1_y : (g Z1).y = 0 := by rw [hgZ1_eq]; simp [hgX_a, hgY_a]
    have hgZ2_a : (g Z2).a = 0 := by rw [hgZ2_eq]; simp [hgX_a]
    have hgZ2_x : (g Z2).x = 0 := by rw [hgZ2_eq]; simp [hgX_a]
    have hgZ2_y : (g Z2).y = 0 := by rw [hgZ2_eq]; simp [hgX_a]
    have hg_decomp : ∀ r : R5, r.a = 0 →
        g r = ⟨r.x * (g X).a, r.x * (g X).x, r.x * (g X).y, r.x * (g X).z1, r.x * (g X).z2⟩ +
              ⟨r.y * (g Y).a, r.y * (g Y).x, r.y * (g Y).y, r.y * (g Y).z1, r.y * (g Y).z2⟩ +
              ⟨r.z1 * (g Z1).a, r.z1 * (g Z1).x, r.z1 * (g Z1).y, r.z1 * (g Z1).z1, r.z1 * (g Z1).z2⟩ +
              ⟨r.z2 * (g Z2).a, r.z2 * (g Z2).x, r.z2 * (g Z2).y, r.z2 * (g Z2).z1, r.z2 * (g Z2).z2⟩ := by
      intro r hr
      have hlin : r =
          ⟨r.x * X.a, r.x * X.x, r.x * X.y, r.x * X.z1, r.x * X.z2⟩ +
          ⟨r.y * Y.a, r.y * Y.x, r.y * Y.y, r.y * Y.z1, r.y * Y.z2⟩ +
          ⟨r.z1 * Z1.a, r.z1 * Z1.x, r.z1 * Z1.y, r.z1 * Z1.z1, r.z1 * Z1.z2⟩ +
          ⟨r.z2 * Z2.a, r.z2 * Z2.x, r.z2 * Z2.y, r.z2 * Z2.z1, r.z2 * Z2.z2⟩ := by
        apply r5_ext <;> simp [X, Y, Z1, Z2, hr]
      conv_lhs => rw [hlin]
      rw [hg_add, hg_add, hg_add, hg_zsmul, hg_zsmul, hg_zsmul, hg_zsmul]
    set a := (g X).x
    set c := (g X).y
    set b := (g Y).x
    set d := (g Y).y
    have hb00 : (g Z1).z1 = c * b := by rw [hgZ1_eq]; simp [hgX_a, hgY_a, c, b]
    have hb10 : (g Z1).z2 = a * b + a * d - c * d := by
      rw [hgZ1_eq]; simp [hgX_a, hgY_a, a, b, c, d]
    have hb01 : (g Z2).z1 = c * a := by rw [hgZ2_eq]; simp [hgX_a, a, c]
    have hb11 : (g Z2).z2 = a * a + a * c - c * c := by
      rw [hgZ2_eq]; simp [hgX_a, a, c]
    have hXY_eq : g Y * g X = g Z2 := by rw [← hg_mul, hXY]
    have hYY_eq : g Y * g Y = -g Z2 := by rw [← hg_mul, hYY, hg_neg]
    have h1 : a * a + c * b = 1 := by
      have h := congr_arg R5.x ((hg_decomp (g X) hgX_a).symm.trans (hg_inv X))
      simpa [hgZ1_x, hgZ2_x, X, a, b, c] using h
    have h2 : a * c + c * d = 0 := by
      have h := congr_arg R5.y ((hg_decomp (g X) hgX_a).symm.trans (hg_inv X))
      simpa [hgZ1_y, hgZ2_y, X, a, c, d] using h
    have h3 : b * a + d * b = 0 := by
      have h := congr_arg R5.x ((hg_decomp (g Y) hgY_a).symm.trans (hg_inv Y))
      simpa [hgZ1_x, hgZ2_x, Y, a, b, d] using h
    have h4 : b * c + d * d = 1 := by
      have h := congr_arg R5.y ((hg_decomp (g Y) hgY_a).symm.trans (hg_inv Y))
      simpa [hgZ1_y, hgZ2_y, Y, b, c, d] using h
    have h5 : d * a = c * a := by
      have h := congr_arg R5.z1 hXY_eq
      simpa [hgX_a, hgY_a, hb01, a, d] using h
    have h6 : b * a + b * c - d * c = a * a + a * c - c * c := by
      have h := congr_arg R5.z2 hXY_eq
      simpa [hgX_a, hgY_a, hb11, a, b, c, d] using h
    have h7 : d * b = -(c * a) := by
      have h := congr_arg R5.z1 hYY_eq
      simpa [hgY_a, hb01, b, d] using h
    have h8 : b * b + b * d - d * d = -(a * a + a * c - c * c) := by
      have h := congr_arg R5.z2 hYY_eq
      simpa [hgY_a, hb11, b, d] using h
    have h9 : (c * b) * (c * b) + (a * b + a * d - c * d) * (c * a) = 1 := by
      have h := congr_arg R5.z1 ((hg_decomp (g Z1) hgZ1_a).symm.trans (hg_inv Z1))
      simpa [hgZ1_x, hgZ1_y, hb00, hb10, hb01, Z1] using h
    have h10 : (c * b) * (a * b + a * d - c * d) +
        (a * b + a * d - c * d) * (a * a + a * c - c * c) = 0 := by
      have h := congr_arg R5.z2 ((hg_decomp (g Z1) hgZ1_a).symm.trans (hg_inv Z1))
      simpa [hgZ1_x, hgZ1_y, hb00, hb10, hb11, Z1] using h
    have h11 : (c * a) * (c * b) + (a * a + a * c - c * c) * (c * a) = 0 := by
      have h := congr_arg R5.z1 ((hg_decomp (g Z2) hgZ2_a).symm.trans (hg_inv Z2))
      simpa [hgZ2_x, hgZ2_y, hb00, hb01, hb11, Z2] using h
    have h12 : (c * a) * (a * b + a * d - c * d) +
        (a * a + a * c - c * c) * (a * a + a * c - c * c) = 1 := by
      have h := congr_arg R5.z2 ((hg_decomp (g Z2) hgZ2_a).symm.trans (hg_inv Z2))
      simpa [hgZ2_x, hgZ2_y, hb10, hb01, hb11, Z2] using h
    exact no_inv_f3 a b c d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
