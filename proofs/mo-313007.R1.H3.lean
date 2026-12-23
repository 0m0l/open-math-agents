import OMAReductions.R_mo_313007_R1

-- Credit: @longvvy

namespace Mo313007H3

open CategoryTheory OMA.S_mo_313007

/-! ### 1. The 8-dimensional radical-square-zero algebra over `ℚ`

Quiver `Q`: vertices `0, 1, 2, 3`, arrows `a : 0 → 1`, `b : 1 → 2`, `c : 2 → 3`, `d : 0 → 3`.
Relations: all paths of length 2 vanish (`b * a = 0`, `c * b = 0`).
Multiplication uses right-to-left path composition:
`e₁ * a = a * e₀ = a`, `e₂ * b = b * e₁ = b`, `e₃ * c = c * e₂ = c`, `e₃ * d = d * e₀ = d`.
-/

structure Alg where
  e0 : ℚ
  e1 : ℚ
  e2 : ℚ
  e3 : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

lemma Alg.ext {x y : Alg} (h0 : x.e0 = y.e0) (h1 : x.e1 = y.e1) (h2 : x.e2 = y.e2)
    (h3 : x.e3 = y.e3) (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; congr

instance : Zero Alg := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One Alg := ⟨⟨1, 1, 1, 1, 0, 0, 0, 0⟩⟩
instance : Add Alg :=
  ⟨fun x y => ⟨x.e0 + y.e0, x.e1 + y.e1, x.e2 + y.e2, x.e3 + y.e3,
              x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg Alg :=
  ⟨fun x => ⟨-x.e0, -x.e1, -x.e2, -x.e3, -x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub Alg :=
  ⟨fun x y => ⟨x.e0 - y.e0, x.e1 - y.e1, x.e2 - y.e2, x.e3 - y.e3,
              x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
instance : Mul Alg :=
  ⟨fun x y => ⟨x.e0 * y.e0, x.e1 * y.e1, x.e2 * y.e2, x.e3 * y.e3,
              x.e1 * y.a + x.a * y.e0,
              x.e2 * y.b + x.b * y.e1,
              x.e3 * y.c + x.c * y.e2,
              x.e3 * y.d + x.d * y.e0⟩⟩
instance : SMul ℕ Alg :=
  ⟨fun n x => ⟨n • x.e0, n • x.e1, n • x.e2, n • x.e3,
              n • x.a, n • x.b, n • x.c, n • x.d⟩⟩
instance : SMul ℤ Alg :=
  ⟨fun n x => ⟨n • x.e0, n • x.e1, n • x.e2, n • x.e3,
              n • x.a, n • x.b, n • x.c, n • x.d⟩⟩
instance : SMul ℚ Alg :=
  ⟨fun q x => ⟨q * x.e0, q * x.e1, q * x.e2, q * x.e3,
              q * x.a, q * x.b, q * x.c, q * x.d⟩⟩
instance : NatCast Alg := ⟨fun n => ⟨n, n, n, n, 0, 0, 0, 0⟩⟩
instance : IntCast Alg := ⟨fun n => ⟨n, n, n, n, 0, 0, 0, 0⟩⟩

@[simp] lemma Alg.natCast_e0 (n : ℕ) : (n : Alg).e0 = n := rfl
@[simp] lemma Alg.natCast_e1 (n : ℕ) : (n : Alg).e1 = n := rfl
@[simp] lemma Alg.natCast_e2 (n : ℕ) : (n : Alg).e2 = n := rfl
@[simp] lemma Alg.natCast_e3 (n : ℕ) : (n : Alg).e3 = n := rfl
@[simp] lemma Alg.natCast_a (n : ℕ) : (n : Alg).a = 0 := rfl
@[simp] lemma Alg.natCast_b (n : ℕ) : (n : Alg).b = 0 := rfl
@[simp] lemma Alg.natCast_c (n : ℕ) : (n : Alg).c = 0 := rfl
@[simp] lemma Alg.natCast_d (n : ℕ) : (n : Alg).d = 0 := rfl

@[simp] lemma Alg.zero_e0 : (0 : Alg).e0 = 0 := rfl
@[simp] lemma Alg.zero_e1 : (0 : Alg).e1 = 0 := rfl
@[simp] lemma Alg.zero_e2 : (0 : Alg).e2 = 0 := rfl
@[simp] lemma Alg.zero_e3 : (0 : Alg).e3 = 0 := rfl
@[simp] lemma Alg.zero_a : (0 : Alg).a = 0 := rfl
@[simp] lemma Alg.zero_b : (0 : Alg).b = 0 := rfl
@[simp] lemma Alg.zero_c : (0 : Alg).c = 0 := rfl
@[simp] lemma Alg.zero_d : (0 : Alg).d = 0 := rfl

@[simp] lemma Alg.one_e0 : (1 : Alg).e0 = 1 := rfl
@[simp] lemma Alg.one_e1 : (1 : Alg).e1 = 1 := rfl
@[simp] lemma Alg.one_e2 : (1 : Alg).e2 = 1 := rfl
@[simp] lemma Alg.one_e3 : (1 : Alg).e3 = 1 := rfl
@[simp] lemma Alg.one_a : (1 : Alg).a = 0 := rfl
@[simp] lemma Alg.one_b : (1 : Alg).b = 0 := rfl
@[simp] lemma Alg.one_c : (1 : Alg).c = 0 := rfl
@[simp] lemma Alg.one_d : (1 : Alg).d = 0 := rfl

@[simp] lemma Alg.add_e0 (x y : Alg) : (x + y).e0 = x.e0 + y.e0 := rfl
@[simp] lemma Alg.add_e1 (x y : Alg) : (x + y).e1 = x.e1 + y.e1 := rfl
@[simp] lemma Alg.add_e2 (x y : Alg) : (x + y).e2 = x.e2 + y.e2 := rfl
@[simp] lemma Alg.add_e3 (x y : Alg) : (x + y).e3 = x.e3 + y.e3 := rfl
@[simp] lemma Alg.add_a (x y : Alg) : (x + y).a = x.a + y.a := rfl
@[simp] lemma Alg.add_b (x y : Alg) : (x + y).b = x.b + y.b := rfl
@[simp] lemma Alg.add_c (x y : Alg) : (x + y).c = x.c + y.c := rfl
@[simp] lemma Alg.add_d (x y : Alg) : (x + y).d = x.d + y.d := rfl

@[simp] lemma Alg.neg_e0 (x : Alg) : (-x).e0 = -x.e0 := rfl
@[simp] lemma Alg.neg_e1 (x : Alg) : (-x).e1 = -x.e1 := rfl
@[simp] lemma Alg.neg_e2 (x : Alg) : (-x).e2 = -x.e2 := rfl
@[simp] lemma Alg.neg_e3 (x : Alg) : (-x).e3 = -x.e3 := rfl
@[simp] lemma Alg.neg_a (x : Alg) : (-x).a = -x.a := rfl
@[simp] lemma Alg.neg_b (x : Alg) : (-x).b = -x.b := rfl
@[simp] lemma Alg.neg_c (x : Alg) : (-x).c = -x.c := rfl
@[simp] lemma Alg.neg_d (x : Alg) : (-x).d = -x.d := rfl

@[simp] lemma Alg.sub_e0 (x y : Alg) : (x - y).e0 = x.e0 - y.e0 := rfl
@[simp] lemma Alg.sub_e1 (x y : Alg) : (x - y).e1 = x.e1 - y.e1 := rfl
@[simp] lemma Alg.sub_e2 (x y : Alg) : (x - y).e2 = x.e2 - y.e2 := rfl
@[simp] lemma Alg.sub_e3 (x y : Alg) : (x - y).e3 = x.e3 - y.e3 := rfl
@[simp] lemma Alg.sub_a (x y : Alg) : (x - y).a = x.a - y.a := rfl
@[simp] lemma Alg.sub_b (x y : Alg) : (x - y).b = x.b - y.b := rfl
@[simp] lemma Alg.sub_c (x y : Alg) : (x - y).c = x.c - y.c := rfl
@[simp] lemma Alg.sub_d (x y : Alg) : (x - y).d = x.d - y.d := rfl

@[simp] lemma Alg.mul_e0 (x y : Alg) : (x * y).e0 = x.e0 * y.e0 := rfl
@[simp] lemma Alg.mul_e1 (x y : Alg) : (x * y).e1 = x.e1 * y.e1 := rfl
@[simp] lemma Alg.mul_e2 (x y : Alg) : (x * y).e2 = x.e2 * y.e2 := rfl
@[simp] lemma Alg.mul_e3 (x y : Alg) : (x * y).e3 = x.e3 * y.e3 := rfl
@[simp] lemma Alg.mul_a (x y : Alg) : (x * y).a = x.e1 * y.a + x.a * y.e0 := rfl
@[simp] lemma Alg.mul_b (x y : Alg) : (x * y).b = x.e2 * y.b + x.b * y.e1 := rfl
@[simp] lemma Alg.mul_c (x y : Alg) : (x * y).c = x.e3 * y.c + x.c * y.e2 := rfl
@[simp] lemma Alg.mul_d (x y : Alg) : (x * y).d = x.e3 * y.d + x.d * y.e0 := rfl

@[simp] lemma Alg.smul_e0 (q : ℚ) (x : Alg) : (q • x).e0 = q * x.e0 := rfl
@[simp] lemma Alg.smul_e1 (q : ℚ) (x : Alg) : (q • x).e1 = q * x.e1 := rfl
@[simp] lemma Alg.smul_e2 (q : ℚ) (x : Alg) : (q • x).e2 = q * x.e2 := rfl
@[simp] lemma Alg.smul_e3 (q : ℚ) (x : Alg) : (q • x).e3 = q * x.e3 := rfl
@[simp] lemma Alg.smul_a (q : ℚ) (x : Alg) : (q • x).a = q * x.a := rfl
@[simp] lemma Alg.smul_b (q : ℚ) (x : Alg) : (q • x).b = q * x.b := rfl
@[simp] lemma Alg.smul_c (q : ℚ) (x : Alg) : (q • x).c = q * x.c := rfl
@[simp] lemma Alg.smul_d (q : ℚ) (x : Alg) : (q • x).d = q * x.d := rfl

instance : Ring Alg where
  add_assoc _ _ _ := by apply Alg.ext <;> simp <;> ring
  zero_add _ := by apply Alg.ext <;> simp
  add_zero _ := by apply Alg.ext <;> simp
  nsmul := (· • ·)
  nsmul_zero _ := by apply Alg.ext <;> exact zero_nsmul _
  nsmul_succ n _ := by apply Alg.ext <;> exact succ_nsmul _ n
  zsmul := (· • ·)
  zsmul_zero' _ := by apply Alg.ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by apply Alg.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply Alg.ext <;> exact SubNegMonoid.zsmul_neg' n _
  sub_eq_add_neg _ _ := by apply Alg.ext <;> simp [sub_eq_add_neg]
  neg_add_cancel _ := by apply Alg.ext <;> simp
  add_comm _ _ := by apply Alg.ext <;> simp <;> ring
  left_distrib _ _ _ := by apply Alg.ext <;> simp <;> ring
  right_distrib _ _ _ := by apply Alg.ext <;> simp <;> ring
  zero_mul _ := by apply Alg.ext <;> simp
  mul_zero _ := by apply Alg.ext <;> simp
  mul_assoc _ _ _ := by apply Alg.ext <;> simp <;> ring
  one_mul _ := by apply Alg.ext <;> simp
  mul_one _ := by apply Alg.ext <;> simp
  natCast n := ⟨n, n, n, n, 0, 0, 0, 0⟩
  natCast_zero := by apply Alg.ext <;> simp
  natCast_succ n := by apply Alg.ext <;> simp
  intCast n := ⟨n, n, n, n, 0, 0, 0, 0⟩
  intCast_ofNat n := by apply Alg.ext <;> simp
  intCast_negSucc n := by apply Alg.ext <;> simp

instance : Algebra ℚ Alg where
  algebraMap :=
    { toFun := fun q => ⟨q, q, q, q, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun _ _ => by apply Alg.ext <;> simp
      map_zero' := rfl
      map_add' := fun _ _ => by apply Alg.ext <;> simp }
  commutes' _ _ := by apply Alg.ext <;> simp [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> ring
  smul_def' _ _ := by apply Alg.ext <;> simp [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]

lemma algebraMap_e0 (q : ℚ) : (algebraMap ℚ Alg q).e0 = q := rfl
lemma algebraMap_e1 (q : ℚ) : (algebraMap ℚ Alg q).e1 = q := rfl
lemma algebraMap_e2 (q : ℚ) : (algebraMap ℚ Alg q).e2 = q := rfl
lemma algebraMap_e3 (q : ℚ) : (algebraMap ℚ Alg q).e3 = q := rfl
lemma algebraMap_a (q : ℚ) : (algebraMap ℚ Alg q).a = 0 := rfl
lemma algebraMap_b (q : ℚ) : (algebraMap ℚ Alg q).b = 0 := rfl
lemma algebraMap_c (q : ℚ) : (algebraMap ℚ Alg q).c = 0 := rfl
lemma algebraMap_d (q : ℚ) : (algebraMap ℚ Alg q).d = 0 := rfl

def algEquivFin8 : Alg ≃ₗ[ℚ] (Fin 8 → ℚ) where
  toFun x := ![x.e0, x.e1, x.e2, x.e3, x.a, x.b, x.c, x.d]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' q x := by funext i; fin_cases i <;> simp
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
  left_inv x := by apply Alg.ext <;> rfl
  right_inv f := by funext i; fin_cases i <;> rfl

theorem finiteDimensional_alg : FiniteDimensional ℚ Alg :=
  algEquivFin8.symm.finiteDimensional

/-! ### Idempotents, arrows, and vertex coordinates -/

def idemp : Fin 4 → Alg
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0⟩

def arrowA : Alg := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
def arrowB : Alg := ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
def arrowC : Alg := ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
def arrowD : Alg := ⟨0, 0, 0, 0, 0, 0, 0, 1⟩

def cumIdemp : Fin 5 → Alg
  | 0 => ⟨1, 1, 1, 1, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 1, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 1, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def coord (k : Fin 4) (x : Alg) : ℚ :=
  match k with
  | 0 => x.e0
  | 1 => x.e1
  | 2 => x.e2
  | 3 => x.e3

lemma idemp_mul_self (k : Fin 4) : idemp k * idemp k = idemp k := by
  fin_cases k <;> apply Alg.ext <;> simp [idemp]

lemma idemp_mul_ne {j k : Fin 4} (h : j ≠ k) : idemp j * idemp k = 0 := by
  fin_cases j <;> fin_cases k <;> first | contradiction | (apply Alg.ext <;> simp [idemp])

lemma cumIdemp_zero : cumIdemp 0 = 1 := rfl
lemma cumIdemp_four : cumIdemp 4 = 0 := rfl

lemma cumIdemp_mul_self (k : Fin 5) : cumIdemp k * cumIdemp k = cumIdemp k := by
  fin_cases k <;> apply Alg.ext <;> simp [cumIdemp]

lemma cumIdemp_mul_mul_cumIdemp (k : Fin 5) (r : Alg) :
    cumIdemp k * (r * cumIdemp k) = r * cumIdemp k := by
  fin_cases k <;> apply Alg.ext <;> simp [cumIdemp]

lemma idemp_eq_sub (k : Fin 4) : idemp k = cumIdemp k.castSucc - cumIdemp k.succ := by
  fin_cases k <;> apply Alg.ext <;> simp [idemp, cumIdemp]

lemma cumIdemp_succ_mul_castSucc (k : Fin 4) :
    cumIdemp k.succ * cumIdemp k.castSucc = cumIdemp k.succ := by
  fin_cases k <;> apply Alg.ext <;> simp [cumIdemp]

lemma idemp_mul_cumIdemp_succ (k : Fin 4) : idemp k * cumIdemp k.succ = 0 := by
  fin_cases k <;> apply Alg.ext <;> simp [idemp, cumIdemp]

lemma idemp_mul_mul_idemp (k : Fin 4) (r : Alg) :
    idemp k * (r * idemp k) = algebraMap ℚ Alg (coord k r) * idemp k := by
  fin_cases k <;> apply Alg.ext <;>
    simp [idemp, coord, algebraMap_e0, algebraMap_e1, algebraMap_e2, algebraMap_e3,
          algebraMap_a, algebraMap_b, algebraMap_c, algebraMap_d]

lemma coord_mul_of_mem (k : Fin 4) (r p : Alg) (hp : p * idemp k = p) :
    coord k (r * p) = coord k r * coord k p := by
  fin_cases k <;> simp [coord]

lemma coord_add (k : Fin 4) (x y : Alg) : coord k (x + y) = coord k x + coord k y := by
  fin_cases k <;> simp [coord]

lemma coord_smul (k : Fin 4) (q : ℚ) (x : Alg) : coord k (q • x) = q * coord k x := by
  fin_cases k <;> simp [coord]

lemma cumIdemp_succ_mul_of_coord_zero (k : Fin 4) (p : Alg)
    (hp : p * idemp k = p) (hc : coord k p = 0) :
    cumIdemp k.succ * p = p := by
  have h := congrArg (fun x => x) hp
  fin_cases k
  · have he0 : p.e0 = 0 := hc
    have he1 : p.e1 = 0 := by simpa [idemp] using congrArg Alg.e1 h.symm
    have he2 : p.e2 = 0 := by simpa [idemp] using congrArg Alg.e2 h.symm
    have he3 : p.e3 = 0 := by simpa [idemp] using congrArg Alg.e3 h.symm
    have hb : p.b = 0 := by simpa [idemp] using congrArg Alg.b h.symm
    have hc' : p.c = 0 := by simpa [idemp] using congrArg Alg.c h.symm
    apply Alg.ext <;> simp [cumIdemp, he0, he1, he2, he3, hb, hc']
  · have he0 : p.e0 = 0 := by simpa [idemp] using congrArg Alg.e0 h.symm
    have he1 : p.e1 = 0 := hc
    have he2 : p.e2 = 0 := by simpa [idemp] using congrArg Alg.e2 h.symm
    have he3 : p.e3 = 0 := by simpa [idemp] using congrArg Alg.e3 h.symm
    have ha : p.a = 0 := by simpa [idemp] using congrArg Alg.a h.symm
    have hc' : p.c = 0 := by simpa [idemp] using congrArg Alg.c h.symm
    have hd : p.d = 0 := by simpa [idemp] using congrArg Alg.d h.symm
    apply Alg.ext <;> simp [cumIdemp, he0, he1, he2, he3, ha, hc', hd]
  · have he0 : p.e0 = 0 := by simpa [idemp] using congrArg Alg.e0 h.symm
    have he1 : p.e1 = 0 := by simpa [idemp] using congrArg Alg.e1 h.symm
    have he2 : p.e2 = 0 := hc
    have he3 : p.e3 = 0 := by simpa [idemp] using congrArg Alg.e3 h.symm
    have ha : p.a = 0 := by simpa [idemp] using congrArg Alg.a h.symm
    have hb : p.b = 0 := by simpa [idemp] using congrArg Alg.b h.symm
    have hd : p.d = 0 := by simpa [idemp] using congrArg Alg.d h.symm
    apply Alg.ext <;> simp [cumIdemp, he0, he1, he2, he3, ha, hb, hd]
  · have he0 : p.e0 = 0 := by simpa [idemp] using congrArg Alg.e0 h.symm
    have he1 : p.e1 = 0 := by simpa [idemp] using congrArg Alg.e1 h.symm
    have he2 : p.e2 = 0 := by simpa [idemp] using congrArg Alg.e2 h.symm
    have he3 : p.e3 = 0 := hc
    have ha : p.a = 0 := by simpa [idemp] using congrArg Alg.a h.symm
    have hb : p.b = 0 := by simpa [idemp] using congrArg Alg.b h.symm
    have hc' : p.c = 0 := by simpa [idemp] using congrArg Alg.c h.symm
    have hd : p.d = 0 := by simpa [idemp] using congrArg Alg.d h.symm
    apply Alg.ext <;> simp [cumIdemp, he0, he1, he2, he3, ha, hb, hc', hd]

/-! ### 2. `FiniteGlobalDim Alg` (global dimension ≤ 3) -/

def PSub (k : Fin 4) : Submodule Alg Alg where
  carrier := { x : Alg | x * idemp k = x }
  add_mem' ha hb := by
    change (_ + _) * idemp k = _ + _
    rw [add_mul, ha, hb]
  zero_mem' := by change 0 * idemp k = 0; simp
  smul_mem' r x hx := by
    change (r * x) * idemp k = r * x
    rw [mul_assoc, hx]

def pSubRetr (k : Fin 4) : Alg →ₗ[Alg] PSub k where
  toFun x := ⟨x * idemp k, by change (x * idemp k) * idemp k = _; rw [mul_assoc, idemp_mul_self]⟩
  map_add' x y := Subtype.ext (add_mul x y (idemp k))
  map_smul' r x := Subtype.ext (mul_assoc r x (idemp k))

lemma pSub_projective (k : Fin 4) : Module.Projective Alg (PSub k) :=
  Module.Projective.of_split (PSub k).subtype (pSubRetr k) (by
    ext x
    exact x.2)

lemma finsupp_pSub_projective (ι : Type) (k : Fin 4) :
    Module.Projective Alg (ι →₀ PSub k) := by
  let s : (ι →₀ PSub k) →ₗ[Alg] (ι →₀ Alg) :=
    Finsupp.mapRange.linearMap (PSub k).subtype
  let r : (ι →₀ Alg) →ₗ[Alg] (ι →₀ PSub k) :=
    Finsupp.mapRange.linearMap (pSubRetr k)
  refine Module.Projective.of_split s r ?_
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, s, r,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  congr 1
  exact Subtype.ext p.2

theorem shortExactOfSurj {M N : ModuleCat.{0} Alg} (f : M →ₗ[Alg] N) (hf : Function.Surjective f) :
    (ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker f).subtype) (ModuleCat.ofHom f)
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact x.2)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ Subtype.val_injective hf
  intro x
  change f x = 0 ↔ x ∈ Set.range (LinearMap.ker f).subtype
  constructor
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩; exact y.2

theorem shortExactOfSub {M : ModuleCat.{0} Alg} (S : Submodule Alg M) :
    (ShortComplex.mk (ModuleCat.ofHom S.subtype) (ModuleCat.ofHom S.mkQ)
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact S.mkQ_apply x.1 |>.trans ((Submodule.Quotient.mk_eq_zero S).mpr x.2))).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ Subtype.val_injective S.mkQ_surjective
  intro x
  change S.mkQ x = 0 ↔ x ∈ Set.range S.subtype
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

lemma hasPD_of_vertex (k : Fin 4) (N : ModuleCat.{0} Alg)
    (hk : ∀ n : N, idemp k • n = n)
    (ih : ∀ (M : ModuleCat.{0} Alg), (∀ m : M, cumIdemp k.succ • m = m) →
      HasProjectiveDimensionLT M (3 - k.val)) :
    HasProjectiveDimensionLT N (4 - k.val) := by
  let : Module ℚ N := Module.compHom N (algebraMap ℚ Alg)
  have hcomm (r : Alg) (q : ℚ) (n : N) : r • (q • n) = q • (r • n) := by
    change r • (algebraMap ℚ Alg q • n) = algebraMap ℚ Alg q • (r • n)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]
  have hact (r : Alg) (n : N) : r • n = (coord k r) • n := by
    calc r • n = r • (idemp k • n) := by rw [hk n]
      _ = (r * idemp k) • n := (mul_smul r (idemp k) n).symm
      _ = idemp k • ((r * idemp k) • n) := (hk ((r * idemp k) • n)).symm
      _ = (idemp k * (r * idemp k)) • n := (mul_smul _ _ _).symm
      _ = (algebraMap ℚ Alg (coord k r) * idemp k) • n := by rw [idemp_mul_mul_idemp]
      _ = algebraMap ℚ Alg (coord k r) • (idemp k • n) := mul_smul _ _ _
      _ = algebraMap ℚ Alg (coord k r) • n := by rw [hk n]
      _ = (coord k r) • n := rfl
  let b := Module.Basis.ofVectorSpace ℚ N
  let ι : Type := Module.Basis.ofVectorSpaceIndex ℚ N
  have hcoord_zero (i : ι) : coord k (0 : Alg) • b i = 0 := by
    have h0 : coord k 0 = 0 := by fin_cases k <;> rfl
    rw [h0, zero_smul]
  have hsmul_elem (r : Alg) (i : ι) (p : PSub k) :
      coord k (r * p.val) • b i = r • (coord k p.val • b i) := by
    rw [coord_mul_of_mem k r p.val p.2, mul_smul, ← hact r]
  let π : (ι →₀ PSub k) →ₗ[Alg] N :=
    { toFun := fun g => g.sum fun i p => (coord k p.val) • b i
      map_add' := fun g1 g2 =>
        Finsupp.sum_add_index' (fun i => hcoord_zero i)
          (fun i p q => by
            show coord k (p.val + q.val) • b i = _
            rw [coord_add, add_smul])
      map_smul' := fun r g => by
        change (r • g).sum (fun i p => coord k p.val • b i) =
          r • (g.sum fun i p => coord k p.val • b i)
        rw [Finsupp.smul_sum]
        have hrg : r • g = g.mapRange (fun p => r • p) (smul_zero r) := by
          ext i; rfl
        rw [hrg, Finsupp.sum_mapRange_index (fun i => hcoord_zero i)]
        refine Finsupp.sum_congr fun i _ => ?_
        exact hsmul_elem r i (g i) }
  have hπ_apply (g : ι →₀ PSub k) : π g = g.sum fun i p => (coord k p.val) • b i := rfl
  have hπ_surj : Function.Surjective π := by
    intro n
    let g : ι →₀ PSub k :=
      (b.repr n).mapRange
        (fun q => ⟨algebraMap ℚ Alg q * idemp k, by
          change (algebraMap ℚ Alg q * idemp k) * idemp k = _
          rw [mul_assoc, idemp_mul_self]⟩)
        (by apply Subtype.ext; simp)
    refine ⟨g, ?_⟩
    rw [hπ_apply]
    have hsum : (g.sum fun i p => coord k p.val • b i) =
        ((b.repr n).sum fun i q => q • b i) := by
      rw [Finsupp.sum_mapRange_index (fun i => hcoord_zero i)]
      refine Finsupp.sum_congr fun i _ => ?_
      have hc : coord k (algebraMap ℚ Alg (b.repr n i) * idemp k) = b.repr n i := by
        fin_cases k <;> simp [coord, idemp, algebraMap_e0, algebraMap_e1, algebraMap_e2, algebraMap_e3]
      rw [hc]
    rw [hsum]
    simpa [Finsupp.linearCombination_apply] using b.linearCombination_repr n
  have hker_mem (g : LinearMap.ker π) : cumIdemp k.succ • g = g := by
    apply Subtype.ext
    change cumIdemp k.succ • g.val = g.val
    ext i
    change cumIdemp k.succ * (g.val i).val = (g.val i).val
    have hzero : (g.val.sum fun j p => coord k p.val • b j) = 0 := by
      rw [← hπ_apply]; exact g.2
    let f : ι →₀ ℚ := g.val.mapRange (fun p => coord k p.val) (by fin_cases k <;> rfl)
    have hf_sum : Finsupp.linearCombination ℚ b f = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro j; simp)]
      exact hzero
    have hf_zero : f = 0 := b.linearIndependent (by rw [map_zero]; exact hf_sum)
    have hci : coord k (g.val i).val = 0 := by
      have := congrArg (fun h => h i) hf_zero
      simpa [f] using this
    exact cumIdemp_succ_mul_of_coord_zero k (g.val i).val (g.val i).2 hci
  let E : ModuleCat.{0} Alg := ModuleCat.of Alg (ι →₀ PSub k)
  let K : ModuleCat.{0} Alg := ModuleCat.of Alg (LinearMap.ker π)
  have hS : (ShortComplex.mk
      (ModuleCat.ofHom (X := ModuleCat.of Alg (LinearMap.ker π)) (Y := E) (LinearMap.ker π).subtype)
      (ModuleCat.ofHom (X := E) (Y := N) π)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact x.2)).ShortExact := by
    refine ModuleCat.shortComplex_shortExact _ ?_ Subtype.val_injective hπ_surj
    intro x
    change π x = 0 ↔ x ∈ Set.range (LinearMap.ker π).subtype
    constructor
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩; exact y.2
  have hproj : Projective E :=
    (IsProjective.iff_projective (R := Alg) (ι →₀ PSub k)).mp (finsupp_pSub_projective ι k)
  have hK : HasProjectiveDimensionLT K (3 - k.val) := ih K hker_mem
  have hE : HasProjectiveDimensionLT E ((3 - k.val) + 1) :=
    hasProjectiveDimensionLT_of_ge E 1 _ (by omega)
  have hN : HasProjectiveDimensionLT N ((3 - k.val) + 1) :=
    hS.hasProjectiveDimensionLT_X₃ (3 - k.val) hK hE
  have heq : (3 - k.val) + 1 = 4 - k.val := by omega
  rwa [heq] at hN

def filtSub (M : ModuleCat.{0} Alg) (k : Fin 5) : Submodule Alg M where
  carrier := { m : M | cumIdemp k • m = m }
  add_mem' ha hb := by
    change cumIdemp k • (_ + _) = _ + _
    rw [smul_add, ha, hb]
  zero_mem' := by change cumIdemp k • (0 : M) = 0; simp
  smul_mem' r m hm := by
    change cumIdemp k • (r • m) = r • m
    calc cumIdemp k • (r • m) = cumIdemp k • (r • (cumIdemp k • m)) := by rw [hm]
      _ = (cumIdemp k * (r * cumIdemp k)) • m := by rw [mul_smul, mul_smul]
      _ = (r * cumIdemp k) • m := by rw [cumIdemp_mul_mul_cumIdemp]
      _ = r • (cumIdemp k • m) := mul_smul _ _ _
      _ = r • m := by rw [hm]

lemma hasPD_of_cumIdemp_step (k : Fin 4)
    (ih : ∀ (M : ModuleCat.{0} Alg), (∀ m : M, cumIdemp k.succ • m = m) →
      HasProjectiveDimensionLT M (3 - k.val))
    (M : ModuleCat.{0} Alg) (hM : ∀ m : M, cumIdemp k.castSucc • m = m) :
    HasProjectiveDimensionLT M (4 - k.val) := by
  let S := filtSub M k.succ
  let Q : ModuleCat.{0} Alg := ModuleCat.of Alg (M ⧸ S)
  let SubM : ModuleCat.{0} Alg := ModuleCat.of Alg S
  have hSub_mem (m : SubM) : cumIdemp k.succ • m = m := Subtype.ext m.2
  have hSub : HasProjectiveDimensionLT SubM (4 - k.val) := by
    have := ih SubM hSub_mem
    exact hasProjectiveDimensionLT_of_ge SubM (3 - k.val) (4 - k.val) (by omega)
  have hQ_vert (q : Q) : idemp k • q = q := by
    obtain ⟨m, rfl⟩ := S.mkQ_surjective q
    change S.mkQ (idemp k • m) = S.mkQ m
    rw [idemp_eq_sub k, sub_smul, hM m, map_sub]
    have hmem : cumIdemp k.succ • m ∈ S := by
      change cumIdemp k.succ • (cumIdemp k.succ • m) = cumIdemp k.succ • m
      rw [← mul_smul, cumIdemp_mul_self]
    have hzero : S.mkQ (cumIdemp k.succ • m) = 0 :=
      (S.mkQ_apply _).trans ((Submodule.Quotient.mk_eq_zero S).mpr hmem)
    rw [hzero, sub_zero]
  have hQ : HasProjectiveDimensionLT Q (4 - k.val) := hasPD_of_vertex k Q hQ_vert ih
  exact (shortExactOfSub S).hasProjectiveDimensionLT_X₂ (4 - k.val) hSub hQ

theorem finiteGlobalDim_alg : FiniteGlobalDim Alg := by
  have h4 : ∀ (M : ModuleCat.{0} Alg), (∀ m : M, cumIdemp 4 • m = m) →
      HasProjectiveDimensionLT M 0 := by
    intro M hM
    have hsub : Subsingleton M := ⟨fun x y => by
      have hx : x = 0 := by simpa [cumIdemp_four] using (hM x).symm
      have hy : y = 0 := by simpa [cumIdemp_four] using (hM y).symm
      exact hx.trans hy.symm⟩
    exact (ModuleCat.isZero_of_subsingleton M).hasProjectiveDimensionLT_zero
  have h3 := hasPD_of_cumIdemp_step 3 h4
  have h2 := hasPD_of_cumIdemp_step 2 h3
  have h1 := hasPD_of_cumIdemp_step 1 h2
  have h0 := hasPD_of_cumIdemp_step 0 h1
  refine ⟨3, fun X Y => ?_⟩
  have : HasProjectiveDimensionLT X 4 := h0 X (fun m => one_smul Alg m)
  exact HasProjectiveDimensionLT.subsingleton X 4 4 le_rfl Y

/-! ### 3. Coinduced injective modules `Coind k = Hom_ℚ(eₖ A, ℚ)` -/

def RightIdeal (k : Fin 4) : Submodule ℚ Alg where
  carrier := { x : Alg | idemp k * x = x }
  add_mem' ha hb := by
    change idemp k * (_ + _) = _ + _
    rw [mul_add, ha, hb]
  zero_mem' := by change idemp k * 0 = 0; simp
  smul_mem' q x hx := by
    change idemp k * (q • x) = q • x
    rw [mul_smul_comm, hx]

structure Coind (k : Fin 4) where
  toFun : RightIdeal k →ₗ[ℚ] ℚ

lemma Coind.ext {k : Fin 4} {f g : Coind k} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; ext x; exact h x

instance (k : Fin 4) : Zero (Coind k) := ⟨⟨0⟩⟩
instance (k : Fin 4) : Add (Coind k) := ⟨fun f g => ⟨f.toFun + g.toFun⟩⟩
instance (k : Fin 4) : Neg (Coind k) := ⟨fun f => ⟨-f.toFun⟩⟩
instance (k : Fin 4) : Sub (Coind k) := ⟨fun f g => ⟨f.toFun - g.toFun⟩⟩
instance (k : Fin 4) : SMul ℕ (Coind k) := ⟨fun n f => ⟨n • f.toFun⟩⟩
instance (k : Fin 4) : SMul ℤ (Coind k) := ⟨fun n f => ⟨n • f.toFun⟩⟩

def rightMulElem (k : Fin 4) (r : Alg) (x : RightIdeal k) : RightIdeal k :=
  ⟨x.val * r, by
    change idemp k * (x.val * r) = x.val * r
    rw [← mul_assoc, x.2]⟩

instance (k : Fin 4) : AddCommGroup (Coind k) where
  add_assoc _ _ _ := Coind.ext fun _ => add_assoc _ _ _
  zero_add _ := Coind.ext fun _ => zero_add _
  add_zero _ := Coind.ext fun _ => add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := Coind.ext fun _ => by change ((0 : ℕ) • _ : RightIdeal k →ₗ[ℚ] ℚ) _ = 0; simp
  nsmul_succ n f := Coind.ext fun x => by
    change ((n + 1 : ℕ) • f.toFun) x = (n • f.toFun) x + f.toFun x
    rw [succ_nsmul]; rfl
  zsmul := (· • ·)
  zsmul_zero' _ := Coind.ext fun _ => by change ((0 : ℤ) • _ : RightIdeal k →ₗ[ℚ] ℚ) _ = 0; simp
  zsmul_succ' n f := Coind.ext fun x => by
    change (((n.succ : ℕ) : ℤ) • f.toFun) x = ((n : ℤ) • f.toFun) x + f.toFun x
    rw [SubNegMonoid.zsmul_succ']; rfl
  zsmul_neg' n f := Coind.ext fun x => by
    change (Int.negSucc n • f.toFun) x = -(((n.succ : ℕ) : ℤ) • f.toFun) x
    rw [SubNegMonoid.zsmul_neg']; rfl
  sub_eq_add_neg _ _ := Coind.ext fun _ => sub_eq_add_neg _ _
  neg_add_cancel _ := Coind.ext fun _ => neg_add_cancel _
  add_comm _ _ := Coind.ext fun _ => add_comm _ _

instance (k : Fin 4) : Module Alg (Coind k) where
  smul r f :=
    ⟨{ toFun := fun x => f.toFun (rightMulElem k r x)
       map_add' := fun x y => by
         have h : rightMulElem k r (x + y) = rightMulElem k r x + rightMulElem k r y :=
           Subtype.ext (add_mul x.val y.val r)
         rw [h, map_add]
       map_smul' := fun q x => by
         have h : rightMulElem k r (q • x) = q • rightMulElem k r x :=
           Subtype.ext (smul_mul_assoc q x.val r)
         rw [h, map_smul]; rfl }⟩
  one_smul f := Coind.ext fun x => by
    have h : rightMulElem k 1 x = x := Subtype.ext (mul_one x.val)
    change f.toFun (rightMulElem k 1 x) = f.toFun x
    rw [h]
  mul_smul r s f := Coind.ext fun x => by
    have h : rightMulElem k (r * s) x = rightMulElem k s (rightMulElem k r x) :=
      Subtype.ext (mul_assoc x.val r s).symm
    change f.toFun (rightMulElem k (r * s) x) = f.toFun (rightMulElem k s (rightMulElem k r x))
    rw [h]
  smul_zero _ := Coind.ext fun _ => rfl
  smul_add _ _ _ := Coind.ext fun _ => rfl
  add_smul r s f := Coind.ext fun x => by
    have h : rightMulElem k (r + s) x = rightMulElem k r x + rightMulElem k s x :=
      Subtype.ext (mul_add x.val r s)
    change f.toFun (rightMulElem k (r + s) x) =
      f.toFun (rightMulElem k r x) + f.toFun (rightMulElem k s x)
    rw [h, map_add]
  zero_smul f := Coind.ext fun x => by
    have h : rightMulElem k 0 x = 0 := Subtype.ext (mul_zero x.val)
    change f.toFun (rightMulElem k 0 x) = 0
    rw [h, map_zero]

theorem coind_injective (k : Fin 4) : Module.Injective Alg (Coind k) := by
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  let : Module ℚ X := Module.compHom X (algebraMap ℚ Alg)
  let : Module ℚ Y := Module.compHom Y (algebraMap ℚ Alg)
  let gQ : X →ₗ[ℚ] Y :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun q x => g.map_smul (algebraMap ℚ Alg q) x }
  let ek : RightIdeal k := ⟨idemp k, idemp_mul_self k⟩
  let f0 : X →ₗ[ℚ] ℚ :=
    { toFun := fun x => (f x).toFun ek
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun q x => by
        change (f (algebraMap ℚ Alg q • x)).toFun ek = q * (f x).toFun ek
        rw [map_smul]
        change (f x).toFun (rightMulElem k (algebraMap ℚ Alg q) ek) = q * (f x).toFun ek
        have h : rightMulElem k (algebraMap ℚ Alg q) ek = q • ek := by
          apply Subtype.ext
          change idemp k * algebraMap ℚ Alg q = q • idemp k
          rw [← Algebra.commutes, ← Algebra.smul_def]
        rw [h, map_smul]; rfl }
  let R := LinearMap.range gQ
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl R
  let eR : R ≃ₗ[ℚ] X := (LinearEquiv.ofInjective gQ hg).symm
  let fR : R →ₗ[ℚ] ℚ := f0.comp eR.toLinearMap
  let h0 : Y →ₗ[ℚ] ℚ := fR.comp (R.projectionOnto C hC)
  have hh0 (x : X) : h0 (g x) = f0 x := by
    have hmem : gQ x ∈ R := ⟨x, rfl⟩
    change f0 (eR (R.projectionOnto C hC (gQ x))) = f0 x
    have hproj : R.projectionOnto C hC (gQ x) = ⟨gQ x, hmem⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨gQ x, hmem⟩
    rw [hproj]
    have heR : eR ⟨gQ x, hmem⟩ = x :=
      (LinearEquiv.ofInjective gQ hg).symm_apply_apply x
    rw [heR]
  let h : Y →ₗ[Alg] Coind k :=
    { toFun := fun y =>
        ⟨{ toFun := fun x => h0 (x.val • y)
           map_add' := fun x1 x2 => by
             change h0 ((x1.val + x2.val) • y) = h0 (x1.val • y) + h0 (x2.val • y)
             rw [add_smul, map_add]
           map_smul' := fun q x => by
             change h0 ((q • x.val) • y) = q * h0 (x.val • y)
             rw [Algebra.smul_def, mul_smul]
             exact h0.map_smul q (x.val • y) }⟩
      map_add' := fun y1 y2 => Coind.ext fun x => by
        change h0 (x.val • (y1 + y2)) = h0 (x.val • y1) + h0 (x.val • y2)
        rw [smul_add, map_add]
      map_smul' := fun r y => Coind.ext fun x => by
        change h0 (x.val • (r • y)) = h0 ((x.val * r) • y)
        rw [mul_smul] }
  refine ⟨h, fun x => Coind.ext fun t => ?_⟩
  change h0 (t.val • g x) = (f x).toFun t
  rw [← map_smul g t.val x, hh0 (t.val • x)]
  change (f (t.val • x)).toFun ek = (f x).toFun t
  rw [map_smul]
  change (f x).toFun (rightMulElem k t.val ek) = (f x).toFun t
  have ht : rightMulElem k t.val ek = t := Subtype.ext t.2
  rw [ht]

lemma injective_of_linearEquiv {M N : Type} [AddCommGroup M] [Module Alg M]
    [AddCommGroup N] [Module Alg N] (e : M ≃ₗ[Alg] N) (hN : Module.Injective Alg N) :
    Module.Injective Alg M := by
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  obtain ⟨h, hh⟩ := hN.out g hg (e.toLinearMap.comp f)
  refine ⟨e.symm.toLinearMap.comp h, fun x => ?_⟩
  change e.symm (h (g x)) = f x
  rw [hh x]
  exact e.symm_apply_apply (f x)

/-! ### 4. Explicit indecomposable projectives `P0..P3` and injectives `I0..I3` -/

-- Indecomposable projectives
structure P0 where
  x : ℚ
  y : ℚ
  z : ℚ

structure P1 where
  x : ℚ
  y : ℚ

structure P2 where
  y : ℚ
  z : ℚ

structure P3 where
  z : ℚ

lemma P0.ext {u v : P0} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; congr
lemma P1.ext {u v : P1} (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u; cases v; congr
lemma P2.ext {u v : P2} (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; congr
lemma P3.ext {u v : P3} (hz : u.z = v.z) : u = v := by
  cases u; cases v; congr

instance : AddCommGroup P0 where
  zero := ⟨0, 0, 0⟩
  add u v := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
  neg u := ⟨-u.x, -u.y, -u.z⟩
  sub u v := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
  nsmul n u := ⟨n • u.x, n • u.y, n • u.z⟩
  zsmul n u := ⟨n • u.x, n • u.y, n • u.z⟩
  add_assoc _ _ _ := P0.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := P0.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := P0.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero _ := P0.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n _ := P0.ext (succ_nsmul _ n) (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := P0.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := P0.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := P0.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := P0.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := P0.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := P0.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)

instance : Module Alg P0 where
  smul r u := ⟨r.e0 * u.x, r.e1 * u.y + r.a * u.x, r.e3 * u.z + r.d * u.x⟩
  one_smul _ := P0.ext (one_mul _) (by change 1 * _ + 0 * _ = _; ring) (by change 1 * _ + 0 * _ = _; ring)
  mul_smul r s u := P0.ext
    (show (r.e0 * s.e0) * u.x = r.e0 * (s.e0 * u.x) by ring)
    (show (r.e1 * s.e1) * u.y + (r.e1 * s.a + r.a * s.e0) * u.x =
          r.e1 * (s.e1 * u.y + s.a * u.x) + r.a * (s.e0 * u.x) by ring)
    (show (r.e3 * s.e3) * u.z + (r.e3 * s.d + r.d * s.e0) * u.x =
          r.e3 * (s.e3 * u.z + s.d * u.x) + r.d * (s.e0 * u.x) by ring)
  smul_zero _ := P0.ext (mul_zero _) (by change _ * 0 + _ * 0 = 0; ring) (by change _ * 0 + _ * 0 = 0; ring)
  smul_add r u v := P0.ext
    (show r.e0 * (u.x + v.x) = r.e0 * u.x + r.e0 * v.x by ring)
    (show r.e1 * (u.y + v.y) + r.a * (u.x + v.x) = (r.e1 * u.y + r.a * u.x) + (r.e1 * v.y + r.a * v.x) by ring)
    (show r.e3 * (u.z + v.z) + r.d * (u.x + v.x) = (r.e3 * u.z + r.d * u.x) + (r.e3 * v.z + r.d * v.x) by ring)
  add_smul r s u := P0.ext
    (show (r.e0 + s.e0) * u.x = r.e0 * u.x + s.e0 * u.x by ring)
    (show (r.e1 + s.e1) * u.y + (r.a + s.a) * u.x = (r.e1 * u.y + r.a * u.x) + (s.e1 * u.y + s.a * u.x) by ring)
    (show (r.e3 + s.e3) * u.z + (r.d + s.d) * u.x = (r.e3 * u.z + r.d * u.x) + (s.e3 * u.z + s.d * u.x) by ring)
  zero_smul _ := P0.ext (zero_mul _) (by change 0 * _ + 0 * _ = 0; ring) (by change 0 * _ + 0 * _ = 0; ring)

@[simp] lemma P0.zero_x : (0 : P0).x = 0 := rfl
@[simp] lemma P0.zero_y : (0 : P0).y = 0 := rfl
@[simp] lemma P0.zero_z : (0 : P0).z = 0 := rfl
@[simp] lemma P0.add_x (u v : P0) : (u + v).x = u.x + v.x := rfl
@[simp] lemma P0.add_y (u v : P0) : (u + v).y = u.y + v.y := rfl
@[simp] lemma P0.add_z (u v : P0) : (u + v).z = u.z + v.z := rfl
@[simp] lemma P0.smul_x (r : Alg) (u : P0) : (r • u).x = r.e0 * u.x := rfl
@[simp] lemma P0.smul_y (r : Alg) (u : P0) : (r • u).y = r.e1 * u.y + r.a * u.x := rfl
@[simp] lemma P0.smul_z (r : Alg) (u : P0) : (r • u).z = r.e3 * u.z + r.d * u.x := rfl

instance : AddCommGroup P1 where
  zero := ⟨0, 0⟩
  add u v := ⟨u.x + v.x, u.y + v.y⟩
  neg u := ⟨-u.x, -u.y⟩
  sub u v := ⟨u.x - v.x, u.y - v.y⟩
  nsmul n u := ⟨n • u.x, n • u.y⟩
  zsmul n u := ⟨n • u.x, n • u.y⟩
  add_assoc _ _ _ := P1.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := P1.ext (zero_add _) (zero_add _)
  add_zero _ := P1.ext (add_zero _) (add_zero _)
  nsmul_zero _ := P1.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n _ := P1.ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := P1.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := P1.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := P1.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := P1.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := P1.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := P1.ext (add_comm _ _) (add_comm _ _)

instance : Module Alg P1 where
  smul r u := ⟨r.e1 * u.x, r.e2 * u.y + r.b * u.x⟩
  one_smul _ := P1.ext (one_mul _) (by change 1 * _ + 0 * _ = _; ring)
  mul_smul r s u := P1.ext
    (show (r.e1 * s.e1) * u.x = r.e1 * (s.e1 * u.x) by ring)
    (show (r.e2 * s.e2) * u.y + (r.e2 * s.b + r.b * s.e1) * u.x =
          r.e2 * (s.e2 * u.y + s.b * u.x) + r.b * (s.e1 * u.x) by ring)
  smul_zero _ := P1.ext (mul_zero _) (by change _ * 0 + _ * 0 = 0; ring)
  smul_add r u v := P1.ext
    (show r.e1 * (u.x + v.x) = r.e1 * u.x + r.e1 * v.x by ring)
    (show r.e2 * (u.y + v.y) + r.b * (u.x + v.x) = (r.e2 * u.y + r.b * u.x) + (r.e2 * v.y + r.b * v.x) by ring)
  add_smul r s u := P1.ext
    (show (r.e1 + s.e1) * u.x = r.e1 * u.x + s.e1 * u.x by ring)
    (show (r.e2 + s.e2) * u.y + (r.b + s.b) * u.x = (r.e2 * u.y + r.b * u.x) + (s.e2 * u.y + s.b * u.x) by ring)
  zero_smul _ := P1.ext (zero_mul _) (by change 0 * _ + 0 * _ = 0; ring)

@[simp] lemma P1.zero_x : (0 : P1).x = 0 := rfl
@[simp] lemma P1.zero_y : (0 : P1).y = 0 := rfl
@[simp] lemma P1.add_x (u v : P1) : (u + v).x = u.x + v.x := rfl
@[simp] lemma P1.add_y (u v : P1) : (u + v).y = u.y + v.y := rfl
@[simp] lemma P1.smul_x (r : Alg) (u : P1) : (r • u).x = r.e1 * u.x := rfl
@[simp] lemma P1.smul_y (r : Alg) (u : P1) : (r • u).y = r.e2 * u.y + r.b * u.x := rfl

instance : AddCommGroup P2 where
  zero := ⟨0, 0⟩
  add u v := ⟨u.y + v.y, u.z + v.z⟩
  neg u := ⟨-u.y, -u.z⟩
  sub u v := ⟨u.y - v.y, u.z - v.z⟩
  nsmul n u := ⟨n • u.y, n • u.z⟩
  zsmul n u := ⟨n • u.y, n • u.z⟩
  add_assoc _ _ _ := P2.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := P2.ext (zero_add _) (zero_add _)
  add_zero _ := P2.ext (add_zero _) (add_zero _)
  nsmul_zero _ := P2.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n _ := P2.ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := P2.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := P2.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := P2.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := P2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := P2.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := P2.ext (add_comm _ _) (add_comm _ _)

instance : Module Alg P2 where
  smul r u := ⟨r.e2 * u.y, r.e3 * u.z + r.c * u.y⟩
  one_smul _ := P2.ext (one_mul _) (by change 1 * _ + 0 * _ = _; ring)
  mul_smul r s u := P2.ext
    (show (r.e2 * s.e2) * u.y = r.e2 * (s.e2 * u.y) by ring)
    (show (r.e3 * s.e3) * u.z + (r.e3 * s.c + r.c * s.e2) * u.y =
          r.e3 * (s.e3 * u.z + s.c * u.y) + r.c * (s.e2 * u.y) by ring)
  smul_zero _ := P2.ext (mul_zero _) (by change _ * 0 + _ * 0 = 0; ring)
  smul_add r u v := P2.ext
    (show r.e2 * (u.y + v.y) = r.e2 * u.y + r.e2 * v.y by ring)
    (show r.e3 * (u.z + v.z) + r.c * (u.y + v.y) = (r.e3 * u.z + r.c * u.y) + (r.e3 * v.z + r.c * v.y) by ring)
  add_smul r s u := P2.ext
    (show (r.e2 + s.e2) * u.y = r.e2 * u.y + s.e2 * u.y by ring)
    (show (r.e3 + s.e3) * u.z + (r.c + s.c) * u.y = (r.e3 * u.z + r.c * u.y) + (s.e3 * u.z + s.c * u.y) by ring)
  zero_smul _ := P2.ext (zero_mul _) (by change 0 * _ + 0 * _ = 0; ring)

@[simp] lemma P2.zero_y : (0 : P2).y = 0 := rfl
@[simp] lemma P2.zero_z : (0 : P2).z = 0 := rfl
@[simp] lemma P2.add_y (u v : P2) : (u + v).y = u.y + v.y := rfl
@[simp] lemma P2.add_z (u v : P2) : (u + v).z = u.z + v.z := rfl
@[simp] lemma P2.smul_y (r : Alg) (u : P2) : (r • u).y = r.e2 * u.y := rfl
@[simp] lemma P2.smul_z (r : Alg) (u : P2) : (r • u).z = r.e3 * u.z + r.c * u.y := rfl

instance : AddCommGroup P3 where
  zero := ⟨0⟩
  add u v := ⟨u.z + v.z⟩
  neg u := ⟨-u.z⟩
  sub u v := ⟨u.z - v.z⟩
  nsmul n u := ⟨n • u.z⟩
  zsmul n u := ⟨n • u.z⟩
  add_assoc _ _ _ := P3.ext (add_assoc _ _ _)
  zero_add _ := P3.ext (zero_add _)
  add_zero _ := P3.ext (add_zero _)
  nsmul_zero _ := P3.ext (zero_nsmul _)
  nsmul_succ n _ := P3.ext (succ_nsmul _ n)
  zsmul_zero' _ := P3.ext (zero_zsmul _)
  zsmul_succ' n _ := P3.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := P3.ext (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := P3.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := P3.ext (neg_add_cancel _)
  add_comm _ _ := P3.ext (add_comm _ _)

instance : Module Alg P3 where
  smul r u := ⟨r.e3 * u.z⟩
  one_smul _ := P3.ext (one_mul _)
  mul_smul r s u := P3.ext (show (r.e3 * s.e3) * u.z = r.e3 * (s.e3 * u.z) by ring)
  smul_zero _ := P3.ext (mul_zero _)
  smul_add r u v := P3.ext (show r.e3 * (u.z + v.z) = r.e3 * u.z + r.e3 * v.z by ring)
  add_smul r s u := P3.ext (show (r.e3 + s.e3) * u.z = r.e3 * u.z + s.e3 * u.z by ring)
  zero_smul _ := P3.ext (zero_mul _)

@[simp] lemma P3.zero_z : (0 : P3).z = 0 := rfl
@[simp] lemma P3.add_z (u v : P3) : (u + v).z = u.z + v.z := rfl
@[simp] lemma P3.smul_z (r : Alg) (u : P3) : (r • u).z = r.e3 * u.z := rfl

def algEquivProjs : Alg ≃ₗ[Alg] ((P3 × P2) × (P1 × P0)) where
  toFun r := ((⟨r.e3⟩, ⟨r.e2, r.c⟩), (⟨r.e1, r.b⟩, ⟨r.e0, r.a, r.d⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := ⟨t.2.2.x, t.2.1.x, t.1.2.y, t.1.1.z, t.2.2.y, t.2.1.y, t.1.2.z, t.2.2.z⟩
  left_inv r := by apply Alg.ext <;> rfl
  right_inv _ := rfl

lemma p0_projective : Module.Projective Alg P0 := by
  let s : P0 →ₗ[Alg] Alg :=
    { toFun := fun u => ⟨u.x, 0, 0, 0, u.y, 0, 0, u.z⟩
      map_add' := fun _ _ => by apply Alg.ext <;> simp
      map_smul' := fun _ _ => by apply Alg.ext <;> simp }
  let r : Alg →ₗ[Alg] P0 :=
    { toFun := fun t => ⟨t.e0, t.a, t.d⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_split s r (by ext u; rfl)

lemma p3_projective : Module.Projective Alg P3 := by
  let s : P3 →ₗ[Alg] Alg :=
    { toFun := fun u => ⟨0, 0, 0, u.z, 0, 0, 0, 0⟩
      map_add' := fun _ _ => by apply Alg.ext <;> simp
      map_smul' := fun _ _ => by apply Alg.ext <;> simp }
  let r : Alg →ₗ[Alg] P3 :=
    { toFun := fun t => ⟨t.e3⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_split s r (by ext u; rfl)

-- Indecomposable injectives
structure I0 where
  x0 : ℚ

structure I1 where
  x1 : ℚ
  xa : ℚ

structure I2 where
  x2 : ℚ
  xb : ℚ

structure I3 where
  x3 : ℚ
  xc : ℚ
  xd : ℚ

lemma I0.ext {u v : I0} (h : u.x0 = v.x0) : u = v := by cases u; cases v; congr
lemma I1.ext {u v : I1} (h1 : u.x1 = v.x1) (ha : u.xa = v.xa) : u = v := by cases u; cases v; congr
lemma I2.ext {u v : I2} (h2 : u.x2 = v.x2) (hb : u.xb = v.xb) : u = v := by cases u; cases v; congr
lemma I3.ext {u v : I3} (h3 : u.x3 = v.x3) (hc : u.xc = v.xc) (hd : u.xd = v.xd) : u = v := by
  cases u; cases v; congr

instance : AddCommGroup I0 where
  zero := ⟨0⟩
  add u v := ⟨u.x0 + v.x0⟩
  neg u := ⟨-u.x0⟩
  sub u v := ⟨u.x0 - v.x0⟩
  nsmul n u := ⟨n • u.x0⟩
  zsmul n u := ⟨n • u.x0⟩
  add_assoc _ _ _ := I0.ext (add_assoc _ _ _)
  zero_add _ := I0.ext (zero_add _)
  add_zero _ := I0.ext (add_zero _)
  nsmul_zero _ := I0.ext (zero_nsmul _)
  nsmul_succ n _ := I0.ext (succ_nsmul _ n)
  zsmul_zero' _ := I0.ext (zero_zsmul _)
  zsmul_succ' n _ := I0.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := I0.ext (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := I0.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := I0.ext (neg_add_cancel _)
  add_comm _ _ := I0.ext (add_comm _ _)

instance : Module Alg I0 where
  smul r u := ⟨r.e0 * u.x0⟩
  one_smul _ := I0.ext (one_mul _)
  mul_smul r s u := I0.ext (show (r.e0 * s.e0) * u.x0 = r.e0 * (s.e0 * u.x0) by ring)
  smul_zero _ := I0.ext (mul_zero _)
  smul_add r u v := I0.ext (show r.e0 * (u.x0 + v.x0) = r.e0 * u.x0 + r.e0 * v.x0 by ring)
  add_smul r s u := I0.ext (show (r.e0 + s.e0) * u.x0 = r.e0 * u.x0 + s.e0 * u.x0 by ring)
  zero_smul _ := I0.ext (zero_mul _)

@[simp] lemma I0.zero_x0 : (0 : I0).x0 = 0 := rfl
@[simp] lemma I0.add_x0 (u v : I0) : (u + v).x0 = u.x0 + v.x0 := rfl
@[simp] lemma I0.smul_x0 (r : Alg) (u : I0) : (r • u).x0 = r.e0 * u.x0 := rfl

instance : AddCommGroup I1 where
  zero := ⟨0, 0⟩
  add u v := ⟨u.x1 + v.x1, u.xa + v.xa⟩
  neg u := ⟨-u.x1, -u.xa⟩
  sub u v := ⟨u.x1 - v.x1, u.xa - v.xa⟩
  nsmul n u := ⟨n • u.x1, n • u.xa⟩
  zsmul n u := ⟨n • u.x1, n • u.xa⟩
  add_assoc _ _ _ := I1.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := I1.ext (zero_add _) (zero_add _)
  add_zero _ := I1.ext (add_zero _) (add_zero _)
  nsmul_zero _ := I1.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n _ := I1.ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := I1.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := I1.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := I1.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := I1.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := I1.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := I1.ext (add_comm _ _) (add_comm _ _)

instance : Module Alg I1 where
  smul r u := ⟨r.e1 * u.x1 + r.a * u.xa, r.e0 * u.xa⟩
  one_smul _ := I1.ext (by change 1 * _ + 0 * _ = _; ring) (one_mul _)
  mul_smul r s u := I1.ext
    (show (r.e1 * s.e1) * u.x1 + (r.e1 * s.a + r.a * s.e0) * u.xa =
          r.e1 * (s.e1 * u.x1 + s.a * u.xa) + r.a * (s.e0 * u.xa) by ring)
    (show (r.e0 * s.e0) * u.xa = r.e0 * (s.e0 * u.xa) by ring)
  smul_zero _ := I1.ext (by change _ * 0 + _ * 0 = 0; ring) (mul_zero _)
  smul_add r u v := I1.ext
    (show r.e1 * (u.x1 + v.x1) + r.a * (u.xa + v.xa) = (r.e1 * u.x1 + r.a * u.xa) + (r.e1 * v.x1 + r.a * v.xa) by ring)
    (show r.e0 * (u.xa + v.xa) = r.e0 * u.xa + r.e0 * v.xa by ring)
  add_smul r s u := I1.ext
    (show (r.e1 + s.e1) * u.x1 + (r.a + s.a) * u.xa = (r.e1 * u.x1 + r.a * u.xa) + (s.e1 * u.x1 + s.a * u.xa) by ring)
    (show (r.e0 + s.e0) * u.xa = r.e0 * u.xa + s.e0 * u.xa by ring)
  zero_smul _ := I1.ext (by change 0 * _ + 0 * _ = 0; ring) (zero_mul _)

@[simp] lemma I1.zero_x1 : (0 : I1).x1 = 0 := rfl
@[simp] lemma I1.zero_xa : (0 : I1).xa = 0 := rfl
@[simp] lemma I1.add_x1 (u v : I1) : (u + v).x1 = u.x1 + v.x1 := rfl
@[simp] lemma I1.add_xa (u v : I1) : (u + v).xa = u.xa + v.xa := rfl
@[simp] lemma I1.smul_x1 (r : Alg) (u : I1) : (r • u).x1 = r.e1 * u.x1 + r.a * u.xa := rfl
@[simp] lemma I1.smul_xa (r : Alg) (u : I1) : (r • u).xa = r.e0 * u.xa := rfl

instance : AddCommGroup I2 where
  zero := ⟨0, 0⟩
  add u v := ⟨u.x2 + v.x2, u.xb + v.xb⟩
  neg u := ⟨-u.x2, -u.xb⟩
  sub u v := ⟨u.x2 - v.x2, u.xb - v.xb⟩
  nsmul n u := ⟨n • u.x2, n • u.xb⟩
  zsmul n u := ⟨n • u.x2, n • u.xb⟩
  add_assoc _ _ _ := I2.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := I2.ext (zero_add _) (zero_add _)
  add_zero _ := I2.ext (add_zero _) (add_zero _)
  nsmul_zero _ := I2.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n _ := I2.ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := I2.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := I2.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := I2.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := I2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := I2.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := I2.ext (add_comm _ _) (add_comm _ _)

instance : Module Alg I2 where
  smul r u := ⟨r.e2 * u.x2 + r.b * u.xb, r.e1 * u.xb⟩
  one_smul _ := I2.ext (by change 1 * _ + 0 * _ = _; ring) (one_mul _)
  mul_smul r s u := I2.ext
    (show (r.e2 * s.e2) * u.x2 + (r.e2 * s.b + r.b * s.e1) * u.xb =
          r.e2 * (s.e2 * u.x2 + s.b * u.xb) + r.b * (s.e1 * u.xb) by ring)
    (show (r.e1 * s.e1) * u.xb = r.e1 * (s.e1 * u.xb) by ring)
  smul_zero _ := I2.ext (by change _ * 0 + _ * 0 = 0; ring) (mul_zero _)
  smul_add r u v := I2.ext
    (show r.e2 * (u.x2 + v.x2) + r.b * (u.xb + v.xb) = (r.e2 * u.x2 + r.b * u.xb) + (r.e2 * v.x2 + r.b * v.xb) by ring)
    (show r.e1 * (u.xb + v.xb) = r.e1 * u.xb + r.e1 * v.xb by ring)
  add_smul r s u := I2.ext
    (show (r.e2 + s.e2) * u.x2 + (r.b + s.b) * u.xb = (r.e2 * u.x2 + r.b * u.xb) + (s.e2 * u.x2 + s.b * u.xb) by ring)
    (show (r.e1 + s.e1) * u.xb = r.e1 * u.xb + s.e1 * u.xb by ring)
  zero_smul _ := I2.ext (by change 0 * _ + 0 * _ = 0; ring) (zero_mul _)

@[simp] lemma I2.zero_x2 : (0 : I2).x2 = 0 := rfl
@[simp] lemma I2.zero_xb : (0 : I2).xb = 0 := rfl
@[simp] lemma I2.add_x2 (u v : I2) : (u + v).x2 = u.x2 + v.x2 := rfl
@[simp] lemma I2.add_xb (u v : I2) : (u + v).xb = u.xb + v.xb := rfl
@[simp] lemma I2.smul_x2 (r : Alg) (u : I2) : (r • u).x2 = r.e2 * u.x2 + r.b * u.xb := rfl
@[simp] lemma I2.smul_xb (r : Alg) (u : I2) : (r • u).xb = r.e1 * u.xb := rfl

instance : AddCommGroup I3 where
  zero := ⟨0, 0, 0⟩
  add u v := ⟨u.x3 + v.x3, u.xc + v.xc, u.xd + v.xd⟩
  neg u := ⟨-u.x3, -u.xc, -u.xd⟩
  sub u v := ⟨u.x3 - v.x3, u.xc - v.xc, u.xd - v.xd⟩
  nsmul n u := ⟨n • u.x3, n • u.xc, n • u.xd⟩
  zsmul n u := ⟨n • u.x3, n • u.xc, n • u.xd⟩
  add_assoc _ _ _ := I3.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := I3.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := I3.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero _ := I3.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n _ := I3.ext (succ_nsmul _ n) (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := I3.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := I3.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := I3.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := I3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := I3.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := I3.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)

instance : Module Alg I3 where
  smul r u := ⟨r.e3 * u.x3 + r.c * u.xc + r.d * u.xd, r.e2 * u.xc, r.e0 * u.xd⟩
  one_smul _ := I3.ext (by change 1 * _ + 0 * _ + 0 * _ = _; ring) (one_mul _) (one_mul _)
  mul_smul r s u := I3.ext
    (show (r.e3 * s.e3) * u.x3 + (r.e3 * s.c + r.c * s.e2) * u.xc + (r.e3 * s.d + r.d * s.e0) * u.xd =
          r.e3 * (s.e3 * u.x3 + s.c * u.xc + s.d * u.xd) + r.c * (s.e2 * u.xc) + r.d * (s.e0 * u.xd) by ring)
    (show (r.e2 * s.e2) * u.xc = r.e2 * (s.e2 * u.xc) by ring)
    (show (r.e0 * s.e0) * u.xd = r.e0 * (s.e0 * u.xd) by ring)
  smul_zero _ := I3.ext (by change _ * 0 + _ * 0 + _ * 0 = 0; ring) (mul_zero _) (mul_zero _)
  smul_add r u v := I3.ext
    (show r.e3 * (u.x3 + v.x3) + r.c * (u.xc + v.xc) + r.d * (u.xd + v.xd) =
          (r.e3 * u.x3 + r.c * u.xc + r.d * u.xd) + (r.e3 * v.x3 + r.c * v.xc + r.d * v.xd) by ring)
    (show r.e2 * (u.xc + v.xc) = r.e2 * u.xc + r.e2 * v.xc by ring)
    (show r.e0 * (u.xd + v.xd) = r.e0 * u.xd + r.e0 * v.xd by ring)
  add_smul r s u := I3.ext
    (show (r.e3 + s.e3) * u.x3 + (r.c + s.c) * u.xc + (r.d + s.d) * u.xd =
          (r.e3 * u.x3 + r.c * u.xc + r.d * u.xd) + (s.e3 * u.x3 + s.c * u.xc + s.d * u.xd) by ring)
    (show (r.e2 + s.e2) * u.xc = r.e2 * u.xc + s.e2 * u.xc by ring)
    (show (r.e0 + s.e0) * u.xd = r.e0 * u.xd + s.e0 * u.xd by ring)
  zero_smul _ := I3.ext (by change 0 * _ + 0 * _ + 0 * _ = 0; ring) (zero_mul _) (zero_mul _)

@[simp] lemma I3.zero_x3 : (0 : I3).x3 = 0 := rfl
@[simp] lemma I3.zero_xc : (0 : I3).xc = 0 := rfl
@[simp] lemma I3.zero_xd : (0 : I3).xd = 0 := rfl
@[simp] lemma I3.add_x3 (u v : I3) : (u + v).x3 = u.x3 + v.x3 := rfl
@[simp] lemma I3.add_xc (u v : I3) : (u + v).xc = u.xc + v.xc := rfl
@[simp] lemma I3.add_xd (u v : I3) : (u + v).xd = u.xd + v.xd := rfl
@[simp] lemma I3.smul_x3 (r : Alg) (u : I3) : (r • u).x3 = r.e3 * u.x3 + r.c * u.xc + r.d * u.xd := rfl
@[simp] lemma I3.smul_xc (r : Alg) (u : I3) : (r • u).xc = r.e2 * u.xc := rfl
@[simp] lemma I3.smul_xd (r : Alg) (u : I3) : (r • u).xd = r.e0 * u.xd := rfl

-- Equivalences `I_k ≃ₗ[Alg] Coind k` proving injectivity
def i0EquivCoind : I0 ≃ₗ[Alg] Coind 0 where
  toFun u :=
    ⟨{ toFun := fun x => u.x0 * x.val.e0
       map_add' := fun _ _ => by simp; ring
       map_smul' := fun _ _ => by simp; ring }⟩
  map_add' u v := Coind.ext fun x => show (u.x0 + v.x0) * x.val.e0 = u.x0 * x.val.e0 + v.x0 * x.val.e0 by ring
  map_smul' r u := Coind.ext fun x => by
    change (r.e0 * u.x0) * x.val.e0 = u.x0 * (x.val.e0 * r.e0)
    ring
  invFun f := ⟨f.toFun ⟨idemp 0, idemp_mul_self 0⟩⟩
  left_inv u := I0.ext (by simp [idemp])
  right_inv f := Coind.ext fun x => by
    change f.toFun ⟨idemp 0, idemp_mul_self 0⟩ * x.val.e0 = f.toFun x
    have hx : x = x.val.e0 • ⟨idemp 0, idemp_mul_self 0⟩ := by
      have h := x.2
      apply Subtype.ext
      apply Alg.ext <;> simp [idemp]
      · simpa [idemp] using congrArg Alg.e1 h.symm
      · simpa [idemp] using congrArg Alg.e2 h.symm
      · simpa [idemp] using congrArg Alg.e3 h.symm
      · simpa [idemp] using congrArg Alg.a h.symm
      · simpa [idemp] using congrArg Alg.b h.symm
      · simpa [idemp] using congrArg Alg.c h.symm
      · simpa [idemp] using congrArg Alg.d h.symm
    conv_rhs => rw [hx, map_smul]
    simp [mul_comm]

def i1EquivCoind : I1 ≃ₗ[Alg] Coind 1 where
  toFun u :=
    ⟨{ toFun := fun x => u.x1 * x.val.e1 + u.xa * x.val.a
       map_add' := fun _ _ => by simp; ring
       map_smul' := fun _ _ => by simp; ring }⟩
  map_add' u v := Coind.ext fun x =>
    show (u.x1 + v.x1) * x.val.e1 + (u.xa + v.xa) * x.val.a =
         (u.x1 * x.val.e1 + u.xa * x.val.a) + (v.x1 * x.val.e1 + v.xa * x.val.a) by ring
  map_smul' r u := Coind.ext fun x => by
    change (r.e1 * u.x1 + r.a * u.xa) * x.val.e1 + (r.e0 * u.xa) * x.val.a =
      u.x1 * (x.val.e1 * r.e1) + u.xa * (x.val.e1 * r.a + x.val.a * r.e0)
    ring
  invFun f := ⟨f.toFun ⟨idemp 1, idemp_mul_self 1⟩, f.toFun ⟨arrowA, by apply Alg.ext <;> simp [idemp, arrowA]⟩⟩
  left_inv u := I1.ext (by simp [idemp]) (by simp [arrowA])
  right_inv f := Coind.ext fun x => by
    let b1 : RightIdeal 1 := ⟨idemp 1, idemp_mul_self 1⟩
    let ba : RightIdeal 1 := ⟨arrowA, by apply Alg.ext <;> simp [idemp, arrowA]⟩
    have hx : x = x.val.e1 • b1 + x.val.a • ba := by
      have h := x.2
      apply Subtype.ext
      apply Alg.ext <;> simp [b1, ba, idemp, arrowA]
      · simpa [idemp] using congrArg Alg.e0 h.symm
      · simpa [idemp] using congrArg Alg.e2 h.symm
      · simpa [idemp] using congrArg Alg.e3 h.symm
      · simpa [idemp] using congrArg Alg.b h.symm
      · simpa [idemp] using congrArg Alg.c h.symm
      · simpa [idemp] using congrArg Alg.d h.symm
    conv_rhs => rw [hx, map_add, map_smul, map_smul]
    simp [b1, ba, mul_comm]

def i2EquivCoind : I2 ≃ₗ[Alg] Coind 2 where
  toFun u :=
    ⟨{ toFun := fun x => u.x2 * x.val.e2 + u.xb * x.val.b
       map_add' := fun _ _ => by simp; ring
       map_smul' := fun _ _ => by simp; ring }⟩
  map_add' u v := Coind.ext fun x =>
    show (u.x2 + v.x2) * x.val.e2 + (u.xb + v.xb) * x.val.b =
         (u.x2 * x.val.e2 + u.xb * x.val.b) + (v.x2 * x.val.e2 + v.xb * x.val.b) by ring
  map_smul' r u := Coind.ext fun x => by
    change (r.e2 * u.x2 + r.b * u.xb) * x.val.e2 + (r.e1 * u.xb) * x.val.b =
      u.x2 * (x.val.e2 * r.e2) + u.xb * (x.val.e2 * r.b + x.val.b * r.e1)
    ring
  invFun f := ⟨f.toFun ⟨idemp 2, idemp_mul_self 2⟩, f.toFun ⟨arrowB, by apply Alg.ext <;> simp [idemp, arrowB]⟩⟩
  left_inv u := I2.ext (by simp [idemp]) (by simp [arrowB])
  right_inv f := Coind.ext fun x => by
    let b2 : RightIdeal 2 := ⟨idemp 2, idemp_mul_self 2⟩
    let bb : RightIdeal 2 := ⟨arrowB, by apply Alg.ext <;> simp [idemp, arrowB]⟩
    have hx : x = x.val.e2 • b2 + x.val.b • bb := by
      have h := x.2
      apply Subtype.ext
      apply Alg.ext <;> simp [b2, bb, idemp, arrowB]
      · simpa [idemp] using congrArg Alg.e0 h.symm
      · simpa [idemp] using congrArg Alg.e1 h.symm
      · simpa [idemp] using congrArg Alg.e3 h.symm
      · simpa [idemp] using congrArg Alg.a h.symm
      · simpa [idemp] using congrArg Alg.c h.symm
      · simpa [idemp] using congrArg Alg.d h.symm
    conv_rhs => rw [hx, map_add, map_smul, map_smul]
    simp [b2, bb, mul_comm]

def i3EquivCoind : I3 ≃ₗ[Alg] Coind 3 where
  toFun u :=
    ⟨{ toFun := fun x => u.x3 * x.val.e3 + u.xc * x.val.c + u.xd * x.val.d
       map_add' := fun _ _ => by simp; ring
       map_smul' := fun _ _ => by simp; ring }⟩
  map_add' u v := Coind.ext fun x =>
    show (u.x3 + v.x3) * x.val.e3 + (u.xc + v.xc) * x.val.c + (u.xd + v.xd) * x.val.d =
         (u.x3 * x.val.e3 + u.xc * x.val.c + u.xd * x.val.d) +
         (v.x3 * x.val.e3 + v.xc * x.val.c + v.xd * x.val.d) by ring
  map_smul' r u := Coind.ext fun x => by
    change (r.e3 * u.x3 + r.c * u.xc + r.d * u.xd) * x.val.e3 + (r.e2 * u.xc) * x.val.c + (r.e0 * u.xd) * x.val.d =
      u.x3 * (x.val.e3 * r.e3) + u.xc * (x.val.e3 * r.c + x.val.c * r.e2) + u.xd * (x.val.e3 * r.d + x.val.d * r.e0)
    ring
  invFun f :=
    ⟨f.toFun ⟨idemp 3, idemp_mul_self 3⟩,
     f.toFun ⟨arrowC, by apply Alg.ext <;> simp [idemp, arrowC]⟩,
     f.toFun ⟨arrowD, by apply Alg.ext <;> simp [idemp, arrowD]⟩⟩
  left_inv u := I3.ext (by simp [idemp]) (by simp [arrowC]) (by simp [arrowD])
  right_inv f := Coind.ext fun x => by
    let b3 : RightIdeal 3 := ⟨idemp 3, idemp_mul_self 3⟩
    let bc : RightIdeal 3 := ⟨arrowC, by apply Alg.ext <;> simp [idemp, arrowC]⟩
    let bd : RightIdeal 3 := ⟨arrowD, by apply Alg.ext <;> simp [idemp, arrowD]⟩
    have hx : x = x.val.e3 • b3 + x.val.c • bc + x.val.d • bd := by
      have h := x.2
      apply Subtype.ext
      apply Alg.ext <;> simp [b3, bc, bd, idemp, arrowC, arrowD]
      · simpa [idemp] using congrArg Alg.e0 h.symm
      · simpa [idemp] using congrArg Alg.e1 h.symm
      · simpa [idemp] using congrArg Alg.e2 h.symm
      · simpa [idemp] using congrArg Alg.a h.symm
      · simpa [idemp] using congrArg Alg.b h.symm
    conv_rhs => rw [hx, map_add, map_add, map_smul, map_smul, map_smul]
    simp [b3, bc, bd, mul_comm]

lemma i0_injective : Module.Injective Alg I0 :=
  injective_of_linearEquiv i0EquivCoind (coind_injective 0)
lemma i1_injective : Module.Injective Alg I1 :=
  injective_of_linearEquiv i1EquivCoind (coind_injective 1)
lemma i2_injective : Module.Injective Alg I2 :=
  injective_of_linearEquiv i2EquivCoind (coind_injective 2)
lemma i3_injective : Module.Injective Alg I3 :=
  injective_of_linearEquiv i3EquivCoind (coind_injective 3)

lemma injective_prod {E1 E2 : Type} [AddCommGroup E1] [Module Alg E1]
    [AddCommGroup E2] [Module Alg E2]
    (h1 : Module.Injective Alg E1) (h2 : Module.Injective Alg E2) :
    Module.Injective Alg (E1 × E2) := by
  refine ⟨fun {X Y} _ _ _ _ g hg f => ?_⟩
  obtain ⟨h1', hh1⟩ := h1.out g hg ((LinearMap.fst Alg E1 E2).comp f)
  obtain ⟨h2', hh2⟩ := h2.out g hg ((LinearMap.snd Alg E1 E2).comp f)
  refine ⟨h1'.prod h2', fun x => Prod.ext (hh1 x) (hh2 x)⟩

lemma injective_punit : Module.Injective Alg PUnit :=
  ⟨fun {_ _} _ _ _ _ _ _ _ => ⟨0, fun _ => rfl⟩⟩

/-! ### 5. Essentiality and minimal injective coresolutions -/

lemma isEssential_of_soc {E : Type} [AddCommGroup E] [Module Alg E] (S : Submodule Alg E)
    (h : ∀ x : E, x ≠ 0 → ∃ r : Alg, r • x ≠ 0 ∧ r • x ∈ S) : IsEssential S := by
  intro N hN
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨r, hr0, hrS⟩ := h x hx0
  intro hbot
  exact hr0 ((Submodule.eq_bot_iff _).mp hbot (r • x) ⟨N.smul_mem r hxN, hrS⟩)

lemma isEssential_top {E : Type} [AddCommGroup E] [Module Alg E] :
    IsEssential (⊤ : Submodule Alg E) := by
  intro N hN
  rwa [inf_top_eq]

lemma isEssential_punit (S : Submodule Alg PUnit) : IsEssential S := by
  intro N hN
  exact absurd (Subsingleton.elim N ⊥) hN

lemma isEssential_i0_range {M : Type} [AddCommGroup M] [Module Alg M] (f : M →ₗ[Alg] I0)
    (hsurj : Function.Surjective f) : IsEssential (LinearMap.range f) := by
  rw [LinearMap.range_eq_top.mpr hsurj]
  exact isEssential_top

lemma isEssential_i1_soc (S : Submodule Alg I1) (hS : ∀ t : ℚ, (⟨t, 0⟩ : I1) ∈ S) :
    IsEssential S := by
  refine isEssential_of_soc S fun u hu => ?_
  by_cases ha : u.xa = 0
  · refine ⟨1, by rwa [one_smul], ?_⟩
    have heq : (1 : Alg) • u = ⟨u.x1, 0⟩ := I1.ext (by simp) (by simp [ha])
    rw [heq]; exact hS u.x1
  · refine ⟨arrowA, ?_, ?_⟩
    · intro hz
      exact ha (by simpa [arrowA] using congrArg I1.x1 hz)
    · have heq : arrowA • u = ⟨u.xa, 0⟩ := I1.ext (by simp [arrowA]) (by simp [arrowA])
      rw [heq]; exact hS u.xa

lemma isEssential_i2_soc (S : Submodule Alg I2) (hS : ∀ t : ℚ, (⟨t, 0⟩ : I2) ∈ S) :
    IsEssential S := by
  refine isEssential_of_soc S fun u hu => ?_
  by_cases hb : u.xb = 0
  · refine ⟨1, by rwa [one_smul], ?_⟩
    have heq : (1 : Alg) • u = ⟨u.x2, 0⟩ := I2.ext (by simp) (by simp [hb])
    rw [heq]; exact hS u.x2
  · refine ⟨arrowB, ?_, ?_⟩
    · intro hz
      exact hb (by simpa [arrowB] using congrArg I2.x2 hz)
    · have heq : arrowB • u = ⟨u.xb, 0⟩ := I2.ext (by simp [arrowB]) (by simp [arrowB])
      rw [heq]; exact hS u.xb

lemma isEssential_i3_soc (S : Submodule Alg I3) (hS : ∀ t : ℚ, (⟨t, 0, 0⟩ : I3) ∈ S) :
    IsEssential S := by
  refine isEssential_of_soc S fun u hu => ?_
  by_cases hc : u.xc ≠ 0
  · refine ⟨arrowC, ?_, ?_⟩
    · intro hz; exact hc (by simpa [arrowC] using congrArg I3.x3 hz)
    · have heq : arrowC • u = ⟨u.xc, 0, 0⟩ := I3.ext (by simp [arrowC]) (by simp [arrowC]) (by simp [arrowC])
      rw [heq]; exact hS u.xc
  · by_cases hd : u.xd ≠ 0
    · refine ⟨arrowD, ?_, ?_⟩
      · intro hz; exact hd (by simpa [arrowD] using congrArg I3.x3 hz)
      · have heq : arrowD • u = ⟨u.xd, 0, 0⟩ := I3.ext (by simp [arrowD]) (by simp [arrowD]) (by simp [arrowD])
        rw [heq]; exact hS u.xd
    · push Not at hc hd
      refine ⟨1, by rwa [one_smul], ?_⟩
      have heq : (1 : Alg) • u = ⟨u.x3, 0, 0⟩ := I3.ext (by simp) (by simp [hc]) (by simp [hd])
      rw [heq]; exact hS u.x3

lemma isEssential_i2_i0_soc (S : Submodule Alg (I2 × I0))
    (hS : ∀ t1 t0 : ℚ, ((⟨t1, 0⟩ : I2), (⟨t0⟩ : I0)) ∈ S) : IsEssential S := by
  refine isEssential_of_soc S fun u hu => ?_
  by_cases hb : u.1.xb ≠ 0
  · refine ⟨arrowB, ?_, ?_⟩
    · intro hz; exact hb (by simpa [arrowB] using congrArg (fun p : I2 × I0 => p.1.x2) hz)
    · have heq : arrowB • u = (⟨u.1.xb, 0⟩, ⟨0⟩) :=
        Prod.ext (I2.ext (by simp [arrowB]) (by simp [arrowB])) (I0.ext (by simp [arrowB]))
      rw [heq]; exact hS u.1.xb 0
  · push Not at hb
    refine ⟨1, by rwa [one_smul], ?_⟩
    have heq : (1 : Alg) • u = (⟨u.1.x2, 0⟩, ⟨u.2.x0⟩) :=
      Prod.ext (I2.ext (by simp) (by simp [hb])) (I0.ext (by simp))
    rw [heq]; exact hS u.1.x2 u.2.x0

lemma isEssential_i1_i3_soc (S : Submodule Alg (I1 × I3))
    (hS : ∀ t1 t3 : ℚ, ((⟨t1, 0⟩ : I1), (⟨t3, 0, 0⟩ : I3)) ∈ S) : IsEssential S := by
  refine isEssential_of_soc S fun u hu => ?_
  by_cases ha : u.1.xa ≠ 0
  · refine ⟨arrowA, ?_, ?_⟩
    · intro hz; exact ha (by simpa [arrowA] using congrArg (fun p : I1 × I3 => p.1.x1) hz)
    · have heq : arrowA • u = (⟨u.1.xa, 0⟩, ⟨0, 0, 0⟩) :=
        Prod.ext (I1.ext (by simp [arrowA]) (by simp [arrowA]))
          (I3.ext (by simp [arrowA]) (by simp [arrowA]) (by simp [arrowA]))
      rw [heq]; exact hS u.1.xa 0
  · by_cases hc : u.2.xc ≠ 0
    · refine ⟨arrowC, ?_, ?_⟩
      · intro hz; exact hc (by simpa [arrowC] using congrArg (fun p : I1 × I3 => p.2.x3) hz)
      · have heq : arrowC • u = (⟨0, 0⟩, ⟨u.2.xc, 0, 0⟩) :=
          Prod.ext (I1.ext (by simp [arrowC]) (by simp [arrowC]))
            (I3.ext (by simp [arrowC]) (by simp [arrowC]) (by simp [arrowC]))
        rw [heq]; exact hS 0 u.2.xc
    · by_cases hd : u.2.xd ≠ 0
      · refine ⟨arrowD, ?_, ?_⟩
        · intro hz; exact hd (by simpa [arrowD] using congrArg (fun p : I1 × I3 => p.2.x3) hz)
        · have heq : arrowD • u = (⟨0, 0⟩, ⟨u.2.xd, 0, 0⟩) :=
            Prod.ext (I1.ext (by simp [arrowD]) (by simp [arrowD]))
              (I3.ext (by simp [arrowD]) (by simp [arrowD]) (by simp [arrowD]))
          rw [heq]; exact hS 0 u.2.xd
      · push Not at ha hc hd
        refine ⟨1, by rwa [one_smul], ?_⟩
        have heq : (1 : Alg) • u = (⟨u.1.x1, 0⟩, ⟨u.2.x3, 0, 0⟩) :=
          Prod.ext (I1.ext (by simp) (by simp [ha]))
            (I3.ext (by simp) (by simp [hc]) (by simp [hd]))
        rw [heq]; exact hS u.1.x1 u.2.x3

/-- Minimal injective coresolution predicate for an arbitrary left `Alg`-module `M`. -/
def IsMinInjCoresolutionMod (M : ModuleCat.{0} Alg) (I : ℕ → ModuleCat.{0} Alg)
    (ι : M →ₗ[Alg] I 0) (d : ∀ j : ℕ, I j →ₗ[Alg] I (j + 1)) : Prop :=
  Function.Injective ι ∧ Function.Exact ι (d 0) ∧ (∀ j : ℕ, Function.Exact (d j) (d (j + 1))) ∧
    (∀ j : ℕ, Module.Injective Alg (I j)) ∧ IsEssential (LinearMap.range ι) ∧
      ∀ j : ℕ, IsEssential (LinearMap.range (d j))

lemma isEssential_prod {E1 E2 : Type} [AddCommGroup E1] [Module Alg E1]
    [AddCommGroup E2] [Module Alg E2]
    {S1 : Submodule Alg E1} {S2 : Submodule Alg E2}
    (h1 : IsEssential S1) (h2 : IsEssential S2) : IsEssential (S1.prod S2) := by
  have hleft : IsEssential (S1.prod (⊤ : Submodule Alg E2)) := by
    intro N hN
    obtain ⟨⟨e1, e2⟩, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    by_cases he1 : e1 = 0
    · intro hbot
      exact hne ((Submodule.eq_bot_iff _).mp hbot (e1, e2) ⟨hmem, ⟨he1 ▸ S1.zero_mem, trivial⟩⟩)
    · have hspan : Submodule.span Alg {e1} ≠ ⊥ := fun hbot =>
        he1 ((Submodule.eq_bot_iff _).mp hbot e1 (Submodule.subset_span rfl))
      obtain ⟨s, ⟨hs_span, hs_S1⟩, hs_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h1 _ hspan)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hs_span
      intro hbot
      exact hs_ne (congrArg Prod.fst ((Submodule.eq_bot_iff _).mp hbot (r • (e1, e2)) ⟨N.smul_mem r hmem, ⟨hs_S1, trivial⟩⟩))
  have hright : IsEssential ((⊤ : Submodule Alg E1).prod S2) := by
    intro N hN
    obtain ⟨⟨e1, e2⟩, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    by_cases he2 : e2 = 0
    · intro hbot
      exact hne ((Submodule.eq_bot_iff _).mp hbot (e1, e2) ⟨hmem, ⟨trivial, he2 ▸ S2.zero_mem⟩⟩)
    · have hspan : Submodule.span Alg {e2} ≠ ⊥ := fun hbot =>
        he2 ((Submodule.eq_bot_iff _).mp hbot e2 (Submodule.subset_span rfl))
      obtain ⟨s, ⟨hs_span, hs_S2⟩, hs_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h2 _ hspan)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hs_span
      intro hbot
      exact hs_ne (congrArg Prod.snd ((Submodule.eq_bot_iff _).mp hbot (r • (e1, e2)) ⟨N.smul_mem r hmem, ⟨trivial, hs_S2⟩⟩))
  intro N hN
  have h1' : N ⊓ S1.prod ⊤ ≠ ⊥ := hleft N hN
  have h2' : (N ⊓ S1.prod ⊤) ⊓ (⊤ : Submodule Alg E1).prod S2 ≠ ⊥ := hright _ h1'
  have heq : (N ⊓ S1.prod ⊤) ⊓ (⊤ : Submodule Alg E1).prod S2 = N ⊓ S1.prod S2 := by
    ext ⟨e1, e2⟩
    simp [and_assoc]
  rwa [heq] at h2'

lemma prod_range_eq {M1 M2 N1 N2 : Type} [AddCommGroup M1] [Module Alg M1]
    [AddCommGroup M2] [Module Alg M2] [AddCommGroup N1] [Module Alg N1]
    [AddCommGroup N2] [Module Alg N2] (f1 : M1 →ₗ[Alg] N1) (f2 : M2 →ₗ[Alg] N2) :
    LinearMap.range (f1.prodMap f2) = (LinearMap.range f1).prod (LinearMap.range f2) := by
  ext ⟨y1, y2⟩
  constructor
  · rintro ⟨⟨x1, x2⟩, h⟩
    exact ⟨⟨x1, congrArg Prod.fst h⟩, ⟨x2, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x1, h1⟩, ⟨x2, h2⟩⟩
    exact ⟨(x1, x2), Prod.ext h1 h2⟩

lemma prod_exact {M1 M2 N1 N2 K1 K2 : Type} [AddCommGroup M1] [Module Alg M1]
    [AddCommGroup M2] [Module Alg M2] [AddCommGroup N1] [Module Alg N1]
    [AddCommGroup N2] [Module Alg N2] [AddCommGroup K1] [Module Alg K1]
    [AddCommGroup K2] [Module Alg K2]
    {f1 : M1 →ₗ[Alg] N1} {g1 : N1 →ₗ[Alg] K1}
    {f2 : M2 →ₗ[Alg] N2} {g2 : N2 →ₗ[Alg] K2}
    (h1 : Function.Exact f1 g1) (h2 : Function.Exact f2 g2) :
    Function.Exact (f1.prodMap f2) (g1.prodMap g2) := by
  rintro ⟨y1, y2⟩
  change (g1 y1, g2 y2) = (0, 0) ↔ ∃ x : M1 × M2, (f1 x.1, f2 x.2) = (y1, y2)
  constructor
  · intro h
    obtain ⟨x1, hx1⟩ := (h1 y1).mp (congrArg Prod.fst h)
    obtain ⟨x2, hx2⟩ := (h2 y2).mp (congrArg Prod.snd h)
    exact ⟨(x1, x2), Prod.ext hx1 hx2⟩
  · rintro ⟨⟨x1, x2⟩, h⟩
    exact Prod.ext ((h1 y1).mpr ⟨x1, congrArg Prod.fst h⟩) ((h2 y2).mpr ⟨x2, congrArg Prod.snd h⟩)

lemma isMinInjCoresolutionMod_prod {M1 M2 : ModuleCat.{0} Alg}
    {I1 I2 : ℕ → ModuleCat.{0} Alg}
    {ι1 : M1 →ₗ[Alg] I1 0} {d1 : ∀ j, I1 j →ₗ[Alg] I1 (j + 1)}
    {ι2 : M2 →ₗ[Alg] I2 0} {d2 : ∀ j, I2 j →ₗ[Alg] I2 (j + 1)}
    (h1 : IsMinInjCoresolutionMod M1 I1 ι1 d1)
    (h2 : IsMinInjCoresolutionMod M2 I2 ι2 d2) :
    IsMinInjCoresolutionMod (ModuleCat.of Alg (M1 × M2))
      (fun j => ModuleCat.of Alg (I1 j × I2 j))
      (ι1.prodMap ι2) (fun j => (d1 j).prodMap (d2 j)) :=
  ⟨fun ⟨a1, a2⟩ ⟨b1, b2⟩ h => Prod.ext (h1.1 (congrArg Prod.fst h)) (h2.1 (congrArg Prod.snd h)),
   prod_exact h1.2.1 h2.2.1,
   fun j => prod_exact (h1.2.2.1 j) (h2.2.2.1 j),
   fun j => injective_prod (h1.2.2.2.1 j) (h2.2.2.2.1 j),
   by rw [prod_range_eq]; exact isEssential_prod h1.2.2.2.2.1 h2.2.2.2.2.1,
   fun j => by rw [prod_range_eq]; exact isEssential_prod (h1.2.2.2.2.2 j) (h2.2.2.2.2.2 j)⟩

-- Shared tail: I2 × I0 → I1 → I0 → 0
def mapI2I0toI1 : (I2 × I0) →ₗ[Alg] I1 where
  toFun p := ⟨p.1.xb, 0⟩
  map_add' _ _ := I1.ext rfl (by simp)
  map_smul' _ _ := I1.ext (by simp) (by simp)

def mapI1toI0 : I1 →ₗ[Alg] I0 where
  toFun u := ⟨u.xa⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma exact_mapI2I0toI1_mapI1toI0 : Function.Exact mapI2I0toI1 mapI1toI0 := by
  intro u
  constructor
  · intro h
    have ha : u.xa = 0 := congrArg I0.x0 h
    exact ⟨(⟨0, u.x1⟩, ⟨0⟩), I1.ext rfl ha.symm⟩
  · rintro ⟨_, rfl⟩; rfl

lemma ess_mapI2I0toI1 : IsEssential (LinearMap.range mapI2I0toI1) :=
  isEssential_i1_soc _ fun t => ⟨(⟨0, t⟩, ⟨0⟩), rfl⟩

lemma ess_mapI1toI0 : IsEssential (LinearMap.range mapI1toI0) :=
  isEssential_i0_range _ fun u => ⟨⟨0, u.x0⟩, rfl⟩

-- Minimal injective coresolution of P3: 0 → P3 → I3 → I2×I0 → I1 → I0 → 0
def seqP3 : ℕ → ModuleCat.{0} Alg
  | 0 => ModuleCat.of Alg I3
  | 1 => ModuleCat.of Alg (I2 × I0)
  | 2 => ModuleCat.of Alg I1
  | 3 => ModuleCat.of Alg I0
  | _ + 4 => ModuleCat.of Alg PUnit

def ιP3 : P3 →ₗ[Alg] seqP3 0 where
  toFun u := ⟨u.z, 0, 0⟩
  map_add' _ _ := I3.ext rfl (by change 0 = 0 + 0; ring) (by change 0 = 0 + 0; ring)
  map_smul' r u := I3.ext (by change r.e3 * u.z = r.e3 * u.z + r.c * 0 + r.d * 0; ring)
    (by change 0 = r.e2 * 0; ring) (by change 0 = r.e0 * 0; ring)

def dP3 : ∀ j : ℕ, seqP3 j →ₗ[Alg] seqP3 (j + 1)
  | 0 =>
    { toFun := fun u => (⟨u.xc, 0⟩, ⟨u.xd⟩)
      map_add' := fun _ _ => Prod.ext (I2.ext rfl (by change 0 = 0 + 0; ring)) rfl
      map_smul' := fun r u => Prod.ext
        (I2.ext (by change r.e2 * u.xc = r.e2 * u.xc + r.b * 0; ring) (by change 0 = r.e1 * 0; ring))
        rfl }
  | 1 => mapI2I0toI1
  | 2 => mapI1toI0
  | _ + 3 => 0

lemma coresP3 : IsMinInjCoresolutionMod (ModuleCat.of Alg P3) seqP3 ιP3 dP3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; exact P3.ext (congrArg I3.x3 h)
  · intro u
    change ((⟨u.xc, 0⟩ : I2), (⟨u.xd⟩ : I0)) = (0, 0) ↔ ∃ v : P3, (⟨v.z, 0, 0⟩ : I3) = u
    constructor
    · intro h
      have hc : u.xc = 0 := congrArg (fun p : I2 × I0 => p.1.x2) h
      have hd : u.xd = 0 := congrArg (fun p : I2 × I0 => p.2.x0) h
      exact ⟨⟨u.x3⟩, I3.ext rfl hc.symm hd.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  · intro j
    match j with
    | 0 =>
      intro p
      change (⟨p.1.xb, 0⟩ : I1) = 0 ↔ ∃ u : I3, ((⟨u.xc, 0⟩ : I2), (⟨u.xd⟩ : I0)) = p
      constructor
      · intro h
        have hb : p.1.xb = 0 := congrArg I1.x1 h
        exact ⟨⟨0, p.1.x2, p.2.x0⟩, Prod.ext (I2.ext rfl hb.symm) rfl⟩
      · rintro ⟨_, rfl⟩; exact I1.ext rfl rfl
    | 1 => exact exact_mapI2I0toI1_mapI1toI0
    | 2 =>
      intro u
      change (0 : PUnit) = 0 ↔ ∃ v : I1, (⟨v.xa⟩ : I0) = u
      exact ⟨fun _ => ⟨⟨0, u.x0⟩, rfl⟩, fun _ => rfl⟩
    | _ + 3 =>
      intro x
      exact ⟨fun _ => ⟨0, by cases x; rfl⟩, fun _ => by rfl⟩
  · intro j
    match j with
    | 0 => exact i3_injective
    | 1 => exact injective_prod i2_injective i0_injective
    | 2 => exact i1_injective
    | 3 => exact i0_injective
    | _ + 4 => exact injective_punit
  · exact isEssential_i3_soc _ fun t => ⟨⟨t⟩, rfl⟩
  · intro j
    match j with
    | 0 => exact isEssential_i2_i0_soc _ fun t1 t0 => ⟨⟨0, t1, t0⟩, rfl⟩
    | 1 => exact ess_mapI2I0toI1
    | 2 => exact ess_mapI1toI0
    | _ + 3 => exact isEssential_punit _

-- Minimal injective coresolution of P2: 0 → P2 → I3 → I0 → 0
def seqP2 : ℕ → ModuleCat.{0} Alg
  | 0 => ModuleCat.of Alg I3
  | 1 => ModuleCat.of Alg I0
  | _ + 2 => ModuleCat.of Alg PUnit

def ιP2 : P2 →ₗ[Alg] seqP2 0 where
  toFun u := ⟨u.z, u.y, 0⟩
  map_add' _ _ := I3.ext rfl rfl (by change 0 = 0 + 0; ring)
  map_smul' r u := I3.ext
    (by change r.e3 * u.z + r.c * u.y = r.e3 * u.z + r.c * u.y + r.d * 0; ring)
    (by change r.e2 * u.y = r.e2 * u.y; ring)
    (by change 0 = r.e0 * 0; ring)

def dP2 : ∀ j : ℕ, seqP2 j →ₗ[Alg] seqP2 (j + 1)
  | 0 =>
    { toFun := fun u => ⟨u.xd⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | _ + 1 => 0

lemma coresP2 : IsMinInjCoresolutionMod (ModuleCat.of Alg P2) seqP2 ιP2 dP2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; exact P2.ext (congrArg I3.xc h) (congrArg I3.x3 h)
  · intro u
    change (⟨u.xd⟩ : I0) = 0 ↔ ∃ v : P2, (⟨v.z, v.y, 0⟩ : I3) = u
    constructor
    · intro h
      have hd : u.xd = 0 := congrArg I0.x0 h
      exact ⟨⟨u.xc, u.x3⟩, I3.ext rfl rfl hd.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  · intro j
    match j with
    | 0 =>
      intro u
      change (0 : PUnit) = 0 ↔ ∃ v : I3, (⟨v.xd⟩ : I0) = u
      exact ⟨fun _ => ⟨⟨0, 0, u.x0⟩, rfl⟩, fun _ => rfl⟩
    | _ + 1 =>
      intro x
      exact ⟨fun _ => ⟨0, by cases x; rfl⟩, fun _ => by rfl⟩
  · intro j
    match j with
    | 0 => exact i3_injective
    | 1 => exact i0_injective
    | _ + 2 => exact injective_punit
  · exact isEssential_i3_soc _ fun t => ⟨⟨0, t⟩, rfl⟩
  · intro j
    match j with
    | 0 => exact isEssential_i0_range _ fun u => ⟨⟨0, 0, u.x0⟩, rfl⟩
    | _ + 1 => exact isEssential_punit _

-- Minimal injective coresolution of P1: 0 → P1 → I2 → 0
def seqP1 : ℕ → ModuleCat.{0} Alg
  | 0 => ModuleCat.of Alg I2
  | _ + 1 => ModuleCat.of Alg PUnit

def ιP1 : P1 →ₗ[Alg] seqP1 0 where
  toFun u := ⟨u.y, u.x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def dP1 : ∀ j : ℕ, seqP1 j →ₗ[Alg] seqP1 (j + 1) := fun _ => 0

lemma coresP1 : IsMinInjCoresolutionMod (ModuleCat.of Alg P1) seqP1 ιP1 dP1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; exact P1.ext (congrArg I2.xb h) (congrArg I2.x2 h)
  · intro u
    change (0 : PUnit) = 0 ↔ ∃ v : P1, (⟨v.y, v.x⟩ : I2) = u
    exact ⟨fun _ => ⟨⟨u.xb, u.x2⟩, rfl⟩, fun _ => rfl⟩
  · intro j x
    match j with
    | 0 => exact ⟨fun _ => ⟨0, by cases x; rfl⟩, fun _ => by rfl⟩
    | _ + 1 => exact ⟨fun _ => ⟨0, by cases x; rfl⟩, fun _ => by rfl⟩
  · intro j
    match j with
    | 0 => exact i2_injective
    | _ + 1 => exact injective_punit
  · exact isEssential_i2_soc _ fun t => ⟨⟨0, t⟩, rfl⟩
  · intro j; exact isEssential_punit _

-- Minimal injective coresolution of P0: 0 → P0 → I1×I3 → I2×I0 → I1 → I0 → 0
def seqP0 : ℕ → ModuleCat.{0} Alg
  | 0 => ModuleCat.of Alg (I1 × I3)
  | 1 => ModuleCat.of Alg (I2 × I0)
  | 2 => ModuleCat.of Alg I1
  | 3 => ModuleCat.of Alg I0
  | _ + 4 => ModuleCat.of Alg PUnit

def ιP0 : P0 →ₗ[Alg] seqP0 0 where
  toFun u := (⟨u.y, u.x⟩, ⟨u.z, 0, u.x⟩)
  map_add' _ _ := Prod.ext rfl (I3.ext rfl (by change 0 = 0 + 0; ring) rfl)
  map_smul' r u := Prod.ext rfl (I3.ext
    (by change r.e3 * u.z + r.d * u.x = r.e3 * u.z + r.c * 0 + r.d * u.x; ring)
    (by change 0 = r.e2 * 0; ring) rfl)

def dP0 : ∀ j : ℕ, seqP0 j →ₗ[Alg] seqP0 (j + 1)
  | 0 =>
    { toFun := fun p => (⟨p.2.xc, 0⟩, ⟨p.1.xa - p.2.xd⟩)
      map_add' := fun p q => Prod.ext
        (I2.ext rfl (by change 0 = 0 + 0; ring))
        (I0.ext (by change (p.1.xa + q.1.xa) - (p.2.xd + q.2.xd) = (p.1.xa - p.2.xd) + (q.1.xa - q.2.xd); ring))
      map_smul' := fun r p => Prod.ext
        (I2.ext (by change r.e2 * p.2.xc = r.e2 * p.2.xc + r.b * 0; ring) (by change 0 = r.e1 * 0; ring))
        (I0.ext (by change r.e0 * p.1.xa - r.e0 * p.2.xd = r.e0 * (p.1.xa - p.2.xd); ring)) }
  | 1 => mapI2I0toI1
  | 2 => mapI1toI0
  | _ + 3 => 0

lemma coresP0 : IsMinInjCoresolutionMod (ModuleCat.of Alg P0) seqP0 ιP0 dP0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    exact P0.ext (congrArg (fun p : I1 × I3 => p.1.xa) h)
      (congrArg (fun p : I1 × I3 => p.1.x1) h)
      (congrArg (fun p : I1 × I3 => p.2.x3) h)
  · intro p
    change ((⟨p.2.xc, 0⟩ : I2), (⟨p.1.xa - p.2.xd⟩ : I0)) = (0, 0) ↔
      ∃ v : P0, ((⟨v.y, v.x⟩ : I1), (⟨v.z, 0, v.x⟩ : I3)) = p
    constructor
    · intro h
      have hc : p.2.xc = 0 := congrArg (fun q : I2 × I0 => q.1.x2) h
      have hsub : p.1.xa - p.2.xd = 0 := congrArg (fun q : I2 × I0 => q.2.x0) h
      have had : p.1.xa = p.2.xd := sub_eq_zero.mp hsub
      exact ⟨⟨p.1.xa, p.1.x1, p.2.x3⟩, Prod.ext rfl (I3.ext rfl hc.symm had)⟩
    · rintro ⟨v, rfl⟩
      exact Prod.ext (I2.ext rfl rfl) (I0.ext (sub_self v.x))
  · intro j
    match j with
    | 0 =>
      intro q
      change (⟨q.1.xb, 0⟩ : I1) = 0 ↔
        ∃ p : I1 × I3, ((⟨p.2.xc, 0⟩ : I2), (⟨p.1.xa - p.2.xd⟩ : I0)) = q
      constructor
      · intro h
        have hb : q.1.xb = 0 := congrArg I1.x1 h
        exact ⟨(⟨0, q.2.x0⟩, ⟨0, q.1.x2, 0⟩), Prod.ext (I2.ext rfl hb.symm) (I0.ext (sub_zero q.2.x0))⟩
      · rintro ⟨_, rfl⟩; exact I1.ext rfl rfl
    | 1 => exact exact_mapI2I0toI1_mapI1toI0
    | 2 =>
      intro u
      change (0 : PUnit) = 0 ↔ ∃ v : I1, (⟨v.xa⟩ : I0) = u
      exact ⟨fun _ => ⟨⟨0, u.x0⟩, rfl⟩, fun _ => rfl⟩
    | _ + 3 =>
      intro x
      exact ⟨fun _ => ⟨0, by cases x; rfl⟩, fun _ => by rfl⟩
  · intro j
    match j with
    | 0 => exact injective_prod i1_injective i3_injective
    | 1 => exact injective_prod i2_injective i0_injective
    | 2 => exact i1_injective
    | 3 => exact i0_injective
    | _ + 4 => exact injective_punit
  · exact isEssential_i1_i3_soc _ fun t1 t3 => ⟨⟨0, t1, t3⟩, rfl⟩
  · intro j
    match j with
    | 0 => exact isEssential_i2_i0_soc _ fun t1 t0 => ⟨(⟨0, t0⟩, ⟨0, t1, 0⟩), Prod.ext rfl (I0.ext (sub_zero t0))⟩
    | 1 => exact ess_mapI2I0toI1
    | 2 => exact ess_mapI1toI0
    | _ + 3 => exact isEssential_punit _

-- Combine all 4 minimal injective coresolutions into one for `Alg`
def fullI (j : ℕ) : ModuleCat.{0} Alg :=
  ModuleCat.of Alg ((seqP3 j × seqP2 j) × (seqP1 j × seqP0 j))

def fullι : Alg →ₗ[Alg] fullI 0 :=
  ((ιP3.prodMap ιP2).prodMap (ιP1.prodMap ιP0)).comp algEquivProjs.toLinearMap

def fullD (j : ℕ) : fullI j →ₗ[Alg] fullI (j + 1) :=
  ((dP3 j).prodMap (dP2 j)).prodMap ((dP1 j).prodMap (dP0 j))

theorem full_isMinInjCoresolution : IsMinInjCoresolution Alg fullI fullι fullD := by
  have h32 := isMinInjCoresolutionMod_prod coresP3 coresP2
  have h10 := isMinInjCoresolutionMod_prod coresP1 coresP0
  have hall := isMinInjCoresolutionMod_prod h32 h10
  have hrange : LinearMap.range fullι = LinearMap.range ((ιP3.prodMap ιP2).prodMap (ιP1.prodMap ιP0)) :=
    LinearMap.range_comp_of_range_eq_top _ algEquivProjs.range
  refine ⟨hall.1.comp algEquivProjs.injective, ?_, hall.2.2.1, hall.2.2.2.1, ?_, hall.2.2.2.2.2⟩
  · intro x
    have heq : (fullD 0 x = 0 ↔ x ∈ Set.range ((ιP3.prodMap ιP2).prodMap (ιP1.prodMap ιP0))) :=
      hall.2.1 x
    rw [heq]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨algEquivProjs.symm y, ?_⟩
      change ((ιP3.prodMap ιP2).prodMap (ιP1.prodMap ιP0)) (algEquivProjs (algEquivProjs.symm y)) = x
      rw [LinearEquiv.apply_symm_apply]
      exact hy
    · rintro ⟨z, hz⟩
      exact ⟨algEquivProjs z, hz⟩
  · rw [hrange]; exact hall.2.2.2.2.1

/-! ### 6. `PdEqOne Alg (fullI 2)` -/

-- Short exact sequence `0 → P3 → P0 → I1 → 0`
def sesα : P3 →ₗ[Alg] P0 where
  toFun u := ⟨0, 0, u.z⟩
  map_add' _ _ := P0.ext (by simp) (by simp) rfl
  map_smul' _ _ := P0.ext (by simp) (by simp) (by simp)

def sesβ : P0 →ₗ[Alg] I1 where
  toFun u := ⟨u.y, u.x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ses_exact : Function.Exact sesα sesβ := by
  intro u
  change (⟨u.y, u.x⟩ : I1) = 0 ↔ ∃ v : P3, (⟨0, 0, v.z⟩ : P0) = u
  constructor
  · intro h
    have hy : u.y = 0 := congrArg I1.x1 h
    have hx : u.x = 0 := congrArg I1.xa h
    exact ⟨⟨u.z⟩, P0.ext hx.symm hy.symm rfl⟩
  · rintro ⟨_, rfl⟩; rfl

lemma sesβ_surj : Function.Surjective sesβ := fun u => ⟨⟨u.xa, u.x1, 0⟩, rfl⟩

lemma i1_hasPD_lt_2 : HasProjectiveDimensionLT (ModuleCat.of Alg I1) 2 := by
  have hcomp : ModuleCat.ofHom sesα ≫ ModuleCat.ofHom sesβ = 0 := by
    apply ModuleCat.hom_ext
    exact ses_exact.linearMap_comp_eq_zero
  let S : ShortComplex (ModuleCat.{0} Alg) :=
    ShortComplex.mk (ModuleCat.ofHom sesα) (ModuleCat.ofHom sesβ) hcomp
  have hS : S.ShortExact :=
    ModuleCat.shortComplex_shortExact S ses_exact (fun _ _ h => P3.ext (congrArg P0.z h)) sesβ_surj
  have : Projective (ModuleCat.of Alg P3) :=
    (IsProjective.iff_projective (R := Alg) P3).mp p3_projective
  have : Projective (ModuleCat.of Alg P0) :=
    (IsProjective.iff_projective (R := Alg) P0).mp p0_projective
  exact hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance

lemma i1_not_projective : ¬ Module.Projective Alg I1 := by
  intro hproj
  obtain ⟨s, hs⟩ := Module.projective_lifting_property sesβ LinearMap.id sesβ_surj
  have hval : sesβ (s ⟨0, 1⟩) = ⟨0, 1⟩ := LinearMap.congr_fun hs ⟨0, 1⟩
  have hy : (s ⟨0, 1⟩).y = 0 := congrArg I1.x1 hval
  have hx : (s ⟨0, 1⟩).x = 1 := congrArg I1.xa hval
  have hzero : arrowD • (⟨0, 1⟩ : I1) = 0 := I1.ext (by simp [arrowD]) (by simp [arrowD])
  have hleft : s (arrowD • (⟨0, 1⟩ : I1)) = 0 := by rw [hzero, map_zero]
  rw [map_smul] at hleft
  have hz : (arrowD • s ⟨0, 1⟩).z = 0 := congrArg P0.z hleft
  have hcalc : (arrowD • s ⟨0, 1⟩).z = 1 := by simp [arrowD, hx]
  linarith

def fullI2Equiv : fullI 2 ≃ₗ[Alg] (I1 × I1) where
  toFun t := (t.1.1, t.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ((p.1, PUnit.unit), (PUnit.unit, p.2))
  left_inv t := by
    rcases t with ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩
    cases t2; cases t3; rfl
  right_inv _ := rfl

lemma i1_prod_i1_hasPD_lt_2 (h1 : HasProjectiveDimensionLT (ModuleCat.of Alg I1) 2) :
    HasProjectiveDimensionLT (ModuleCat.of Alg (I1 × I1)) 2 := by
  let inl : I1 →ₗ[Alg] (I1 × I1) := LinearMap.inl Alg I1 I1
  let snd : (I1 × I1) →ₗ[Alg] I1 := LinearMap.snd Alg I1 I1
  have hcomp : ModuleCat.ofHom inl ≫ ModuleCat.ofHom snd = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x; rfl
  let S : ShortComplex (ModuleCat.{0} Alg) :=
    ShortComplex.mk (ModuleCat.ofHom inl) (ModuleCat.ofHom snd) hcomp
  have hex : Function.Exact inl snd := by
    rintro ⟨a, b⟩
    change b = 0 ↔ ∃ x : I1, (x, (0 : I1)) = (a, b)
    exact ⟨fun hb => ⟨a, Prod.ext rfl hb.symm⟩, fun ⟨_, hx⟩ => (congrArg Prod.snd hx).symm⟩
  have hS : S.ShortExact :=
    ModuleCat.shortComplex_shortExact S hex (fun _ _ h => congrArg Prod.fst h) (fun b => ⟨(0, b), rfl⟩)
  exact hS.hasProjectiveDimensionLT_X₂ 2 h1 h1

theorem pdEqOne_I2 : PdEqOne Alg (fullI 2) := by
  have h1 : HasProjectiveDimensionLT (ModuleCat.of Alg I1) 2 := i1_hasPD_lt_2
  have hprod : HasProjectiveDimensionLT (ModuleCat.of Alg (I1 × I1)) 2 := i1_prod_i1_hasPD_lt_2 h1
  constructor
  · have : HasProjectiveDimensionLT (fullI 2) 2 :=
      hasProjectiveDimensionLT_of_iso (LinearEquiv.toModuleIso fullI2Equiv).symm 2
    intro Y
    exact HasProjectiveDimensionLT.subsingleton (fullI 2) 2 2 le_rfl Y
  · intro hpd0
    have hprojObj : Projective (fullI 2) :=
      projective_iff_subsingleton_ext_one.mpr (fun {Y} => hpd0 Y)
    have : Module.Projective Alg (fullI 2) :=
      (IsProjective.iff_projective (R := Alg) (fullI 2)).mpr hprojObj
    have : Module.Projective Alg (I1 × I1) :=
      Module.Projective.of_equiv fullI2Equiv
    have hprojI1 : Module.Projective Alg I1 :=
      Module.Projective.of_split (LinearMap.inl Alg I1 I1) (LinearMap.fst Alg I1 I1) (by ext; rfl)
    exact i1_not_projective hprojI1

end Mo313007H3

theorem OMA.solution : OMA.R_mo_313007_R1.H3 :=
  ⟨ℚ, Mo313007H3.Alg, inferInstance, inferInstance, inferInstance,
    Mo313007H3.finiteDimensional_alg, Mo313007H3.finiteGlobalDim_alg,
    Mo313007H3.fullI, Mo313007H3.fullι, Mo313007H3.fullD,
    Mo313007H3.full_isMinInjCoresolution, 2, by omega, Mo313007H3.pdEqOne_I2⟩
