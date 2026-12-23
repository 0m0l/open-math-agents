import OMAStatements.S_mo_211598

open OMA.S_mo_211598
open scoped commutatorElement

namespace OMA.P_mo_211598

/-! ## Part 1: Helper arithmetic on `ZMod 3` and `ZMod 9` -/

/-- Canonical ring homomorphism `ZMod 9 →+* ZMod 3`. -/
def mod3 : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)

/-- Embedding `ZMod 3 → ZMod 9` sending `k ↦ 3 * k`. -/
def lift3 (k : ZMod 3) : ZMod 9 :=
  3 * (k.val : ZMod 9)

lemma lift3_zero : lift3 0 = 0 := by decide

lemma lift3_add (x y : ZMod 3) : lift3 (x + y) = lift3 x + lift3 y := by
  revert x y; decide

lemma lift3_neg (x : ZMod 3) : lift3 (-x) = -lift3 x := by
  revert x; decide

lemma lift3_sub (x y : ZMod 3) : lift3 (x - y) = lift3 x - lift3 y := by
  revert x y; decide

lemma lift3_mod3 (a : ZMod 9) : lift3 (mod3 a) = 3 * a := by
  revert a; decide

lemma lift3_mul_mod3 (a b : ZMod 9) : lift3 (mod3 a * mod3 b) = 3 * a * b := by
  revert a b; decide

lemma mod3_lift3 (k : ZMod 3) : mod3 (lift3 k) = 0 := by
  revert k; decide

lemma mod3_three : mod3 (3 : ZMod 9) = 0 := by decide

lemma mod3_six : mod3 (6 : ZMod 9) = 0 := by decide

lemma lift3_inj : Function.Injective lift3 := by
  intro x y; revert x y; decide

lemma eq_lift3_of_mod3_eq_zero (a : ZMod 9) (h : mod3 a = 0) : ∃ r : ZMod 3, a = lift3 r := by
  revert a h; decide

lemma three_mul_of_mod3_eq {x y : ZMod 9} (h : mod3 x = mod3 y) : (3 : ZMod 9) * x = 3 * y := by
  revert x y h; decide

lemma six_mul_of_mod3_eq {x y : ZMod 9} (h : mod3 x = mod3 y) : (6 : ZMod 9) * x = 6 * y := by
  revert x y h; decide

lemma lift3_mul_of_mod3_eq (k : ZMod 3) {x y : ZMod 9} (h : mod3 x = mod3 y) :
    lift3 k * x = lift3 k * y := by
  revert k x y h; decide

lemma three_mul_sq_of_mod3_eq {x y : ZMod 9} (h : mod3 x = mod3 y) :
    (3 : ZMod 9) * x * (x + 1) = 3 * y * (y + 1) := by
  revert x y h; decide

lemma six_mul_sq_of_mod3_eq {x y : ZMod 9} (h : mod3 x = mod3 y) :
    (6 : ZMod 9) * x * (x + 1) = 6 * y * (y + 1) := by
  revert x y h; decide

lemma lift3_mul_three_eq_zero (k : ZMod 3) : lift3 k * (3 : ZMod 9) = 0 := by
  revert k; decide

lemma three_mul_lift3 (k : ZMod 3) : (3 : ZMod 9) * lift3 k = 0 := by
  revert k; decide

lemma six_mul_lift3 (k : ZMod 3) : (6 : ZMod 9) * lift3 k = 0 := by
  revert k; decide

lemma mod3_val_natCast (r : ZMod 3) : mod3 (r.val : ZMod 9) = r := by
  revert r; decide

lemma div3_lift3 (r : ZMod 3) : (((lift3 r).val / 3 : ℕ) : ZMod 3) = r := by
  revert r; decide

lemma lift3_div3_of_mod3_eq_zero (a : ZMod 9) (h : mod3 a = 0) :
    lift3 (((a.val / 3 : ℕ) : ZMod 3)) = a := by
  revert a h; decide

lemma lift3_val (r : ZMod 3) : (lift3 r).val = 3 * r.val := by
  revert r; decide

lemma mod3_val (a : ZMod 9) : (mod3 a).val = a.val % 3 := by
  revert a; decide

lemma val_one_zmod3 : (1 : ZMod 3).val = 1 := by decide

lemma val_two_zmod3 : (2 : ZMod 3).val = 2 := by decide

lemma two_mul_val_zmod3 (s : ZMod 3) : (2 * s).val = (2 * s.val) % 3 := by
  revert s; decide

lemma eq_zero_of_two_mul_zmod3 {s : ZMod 3} (h : (2 : ZMod 3) * s = 0) : s = 0 := by
  revert s h; decide

/-! ## Part 2: Canonical model group `M` of order 243 -/

/-- Explicit coordinates `(a, b, k) ∈ ZMod 9 × ZMod 9 × ZMod 3` representing `x^a y^b c^k`. -/
structure M where
  a : ZMod 9
  b : ZMod 9
  k : ZMod 3
  deriving DecidableEq

lemma M.ext {x y : M} (ha : x.a = y.a) (hb : x.b = y.b) (hk : x.k = y.k) : x = y := by
  cases x; cases y
  simp only at ha hb hk
  subst ha; subst hb; subst hk; rfl

def M.equivProd : M ≃ ZMod 9 × ZMod 9 × ZMod 3 where
  toFun x := (x.a, x.b, x.k)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨a, b, k⟩; rfl

instance : Fintype M := Fintype.ofEquiv _ M.equivProd.symm

lemma card_M : Nat.card M = 243 := by
  rw [Nat.card_congr M.equivProd]
  simp [Nat.card_eq_fintype_card]

def M.one : M := ⟨0, 0, 0⟩

def M.mul (x y : M) : M :=
  ⟨x.a + y.a + lift3 x.k * y.b + 3 * y.a * x.b * (x.b + 1) + 6 * y.a * x.b * y.b,
   x.b + y.b + 2 * lift3 x.k * y.a + 6 * y.a * (y.a + 1) * x.b,
   x.k + y.k - mod3 y.a * mod3 x.b⟩

def M.inv (x : M) : M :=
  ⟨-x.a + lift3 x.k * x.b + 3 * x.a * x.b * (1 - x.b),
   -x.b + 2 * lift3 x.k * x.a + 6 * x.a * (1 - x.a) * x.b,
   -x.k - mod3 x.a * mod3 x.b⟩

private lemma M.mod3_mul_a (x y : M) : mod3 (M.mul x y).a = mod3 x.a + mod3 y.a := by
  simp [M.mul, mod3_lift3, mod3_three, mod3_six]

private lemma M.mod3_mul_b (x y : M) : mod3 (M.mul x y).b = mod3 x.b + mod3 y.b := by
  simp [M.mul, mod3_lift3, mod3_six]

private lemma M.mod3_inv_a (x : M) : mod3 (M.inv x).a = -mod3 x.a := by
  simp [M.inv, mod3_lift3, mod3_three]

private lemma M.mod3_inv_b (x : M) : mod3 (M.inv x).b = -mod3 x.b := by
  simp [M.inv, mod3_lift3, mod3_six]

private lemma M.mul_assoc_aux (x y z : M) : M.mul (M.mul x y) z = M.mul x (M.mul y z) := by
  have hxy_b : mod3 (M.mul x y).b = mod3 (x.b + y.b) := by
    rw [M.mod3_mul_b, map_add]
  have hyz_a : mod3 (M.mul y z).a = mod3 (y.a + z.a) := by
    rw [M.mod3_mul_a, map_add]
  have hyz_b : mod3 (M.mul y z).b = mod3 (y.b + z.b) := by
    rw [M.mod3_mul_b, map_add]
  have h9 : (9 : ZMod 9) = 0 := rfl
  apply M.ext
  · change (M.mul x y).a + z.a + lift3 (M.mul x y).k * z.b +
        3 * z.a * (M.mul x y).b * ((M.mul x y).b + 1) + 6 * z.a * (M.mul x y).b * z.b =
      x.a + (M.mul y z).a + lift3 x.k * (M.mul y z).b +
        3 * (M.mul y z).a * x.b * (x.b + 1) + 6 * (M.mul y z).a * x.b * (M.mul y z).b
    have h1 : 3 * z.a * (M.mul x y).b * ((M.mul x y).b + 1) =
        3 * z.a * (x.b + y.b) * (x.b + y.b + 1) := by
      have := three_mul_sq_of_mod3_eq hxy_b
      linear_combination z.a * this
    have h2 : 6 * z.a * (M.mul x y).b * z.b = 6 * z.a * (x.b + y.b) * z.b := by
      have := six_mul_of_mod3_eq hxy_b
      linear_combination z.a * z.b * this
    have h3 : lift3 x.k * (M.mul y z).b = lift3 x.k * (y.b + z.b) :=
      lift3_mul_of_mod3_eq x.k hyz_b
    have h4 : 3 * (M.mul y z).a * x.b * (x.b + 1) = 3 * (y.a + z.a) * x.b * (x.b + 1) := by
      have := three_mul_of_mod3_eq hyz_a
      linear_combination x.b * (x.b + 1) * this
    have h5 : 6 * (M.mul y z).a * x.b * (M.mul y z).b = 6 * (y.a + z.a) * x.b * (y.b + z.b) := by
      have ha := six_mul_of_mod3_eq hyz_a
      have hb := six_mul_of_mod3_eq hyz_b
      calc
        6 * (M.mul y z).a * x.b * (M.mul y z).b = (6 * (M.mul y z).a) * (x.b * (M.mul y z).b) := by ring
        _ = (6 * (y.a + z.a)) * (x.b * (M.mul y z).b) := by rw [ha]
        _ = (y.a + z.a) * x.b * (6 * (M.mul y z).b) := by ring
        _ = (y.a + z.a) * x.b * (6 * (y.b + z.b)) := by rw [hb]
        _ = 6 * (y.a + z.a) * x.b * (y.b + z.b) := by ring
    rw [h1, h2, h3, h4, h5]
    dsimp only [M.mul]
    rw [lift3_sub, lift3_add, lift3_mul_mod3]
    linear_combination -y.a * x.b * z.b * h9
  · change (M.mul x y).b + z.b + 2 * lift3 (M.mul x y).k * z.a +
        6 * z.a * (z.a + 1) * (M.mul x y).b =
      x.b + (M.mul y z).b + 2 * lift3 x.k * (M.mul y z).a +
        6 * (M.mul y z).a * ((M.mul y z).a + 1) * x.b
    have h1 : 6 * z.a * (z.a + 1) * (M.mul x y).b = 6 * z.a * (z.a + 1) * (x.b + y.b) := by
      have := six_mul_of_mod3_eq hxy_b
      linear_combination z.a * (z.a + 1) * this
    have h2 : 2 * lift3 x.k * (M.mul y z).a = 2 * lift3 x.k * (y.a + z.a) := by
      have := lift3_mul_of_mod3_eq x.k hyz_a
      linear_combination 2 * this
    have h3 : 6 * (M.mul y z).a * ((M.mul y z).a + 1) * x.b =
        6 * (y.a + z.a) * (y.a + z.a + 1) * x.b := by
      have := six_mul_sq_of_mod3_eq hyz_a
      linear_combination x.b * this
    rw [h1, h2, h3]
    dsimp only [M.mul]
    rw [lift3_sub, lift3_add, lift3_mul_mod3]
    linear_combination -2 * y.a * z.a * x.b * h9
  · change (M.mul x y).k + z.k - mod3 z.a * mod3 (M.mul x y).b =
      x.k + (M.mul y z).k - mod3 (M.mul y z).a * mod3 x.b
    rw [M.mod3_mul_b, M.mod3_mul_a]
    dsimp only [M.mul]
    ring

private lemma M.one_mul_aux (x : M) : M.mul M.one x = x := by
  apply M.ext <;> simp [M.mul, M.one, lift3_zero]

private lemma M.mul_one_aux (x : M) : M.mul x M.one = x := by
  apply M.ext <;> simp [M.mul, M.one]

private lemma M.inv_mul_cancel_aux (x : M) : M.mul (M.inv x) x = M.one := by
  have hib : mod3 (M.inv x).b = mod3 (-x.b) := by rw [M.mod3_inv_b, map_neg]
  have h9 : (9 : ZMod 9) = 0 := rfl
  apply M.ext
  · change (M.inv x).a + x.a + lift3 (M.inv x).k * x.b +
        3 * x.a * (M.inv x).b * ((M.inv x).b + 1) + 6 * x.a * (M.inv x).b * x.b = 0
    have h1 : 3 * x.a * (M.inv x).b * ((M.inv x).b + 1) = 3 * x.a * (-x.b) * (-x.b + 1) := by
      have := three_mul_sq_of_mod3_eq hib
      linear_combination x.a * this
    have h2 : 6 * x.a * (M.inv x).b * x.b = 6 * x.a * (-x.b) * x.b := by
      have := six_mul_of_mod3_eq hib
      linear_combination x.a * x.b * this
    rw [h1, h2]
    dsimp only [M.inv]
    rw [lift3_sub, lift3_neg, lift3_mul_mod3]
    linear_combination -x.a * x.b ^ 2 * h9
  · change (M.inv x).b + x.b + 2 * lift3 (M.inv x).k * x.a +
        6 * x.a * (x.a + 1) * (M.inv x).b = 0
    have h1 : 6 * x.a * (x.a + 1) * (M.inv x).b = 6 * x.a * (x.a + 1) * (-x.b) := by
      have := six_mul_of_mod3_eq hib
      linear_combination x.a * (x.a + 1) * this
    rw [h1]
    dsimp only [M.inv]
    rw [lift3_sub, lift3_neg, lift3_mul_mod3]
    linear_combination -2 * x.a ^ 2 * x.b * h9
  · change (M.inv x).k + x.k - mod3 x.a * mod3 (M.inv x).b = 0
    rw [M.mod3_inv_b]
    dsimp only [M.inv]
    ring

instance : Group M where
  mul := M.mul
  one := M.one
  inv := M.inv
  mul_assoc := M.mul_assoc_aux
  one_mul := M.one_mul_aux
  mul_one := M.mul_one_aux
  inv_mul_cancel := M.inv_mul_cancel_aux

private lemma M.mul_def (x y : M) : x * y = M.mul x y := rfl
private lemma M.one_def : (1 : M) = M.one := rfl
private lemma M.inv_def (x : M) : x⁻¹ = M.inv x := rfl

/-! ## Part 3: Proof that `M` satisfies `SatisfiesCondition M` -/

/-- Projection `M →* Multiplicative (ZMod 3 × ZMod 3)` sending `(a, b, k) ↦ (mod3 a, mod3 b)`. -/
def M.proj : M →* Multiplicative (ZMod 3 × ZMod 3) where
  toFun x := Multiplicative.ofAdd (mod3 x.a, mod3 x.b)
  map_one' := rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (mod3 (M.mul x y).a, mod3 (M.mul x y).b) =
      Multiplicative.ofAdd (mod3 x.a, mod3 x.b) * Multiplicative.ofAdd (mod3 y.a, mod3 y.b)
    rw [M.mod3_mul_a, M.mod3_mul_b]
    rfl

lemma M.proj_surjective : Function.Surjective M.proj := by
  intro p
  obtain ⟨⟨r, s⟩, rfl⟩ : ∃ q : ZMod 3 × ZMod 3, p = Multiplicative.ofAdd q :=
    ⟨Multiplicative.toAdd p, rfl⟩
  refine ⟨⟨(r.val : ZMod 9), (s.val : ZMod 9), 0⟩, ?_⟩
  change Multiplicative.ofAdd (mod3 (r.val : ZMod 9), mod3 (s.val : ZMod 9)) =
    Multiplicative.ofAdd (r, s)
  congr 1
  exact Prod.ext (mod3_val_natCast r) (mod3_val_natCast s)

/-- Subgroup `K₃ = {(3r, 3s, 0)}` of `M`. -/
def M.K₃ : Subgroup M where
  carrier := {x : M | mod3 x.a = 0 ∧ mod3 x.b = 0 ∧ x.k = 0}
  mul_mem' {x y} hx hy := by
    refine ⟨?_, ?_, ?_⟩
    · change mod3 (M.mul x y).a = 0
      rw [M.mod3_mul_a, hx.1, hy.1, add_zero]
    · change mod3 (M.mul x y).b = 0
      rw [M.mod3_mul_b, hx.2.1, hy.2.1, add_zero]
    · change x.k + y.k - mod3 y.a * mod3 x.b = 0
      rw [hx.2.2, hy.2.2, hy.1, hx.2.1]; simp
  one_mem' := ⟨by decide, by decide, rfl⟩
  inv_mem' {x} hx := by
    refine ⟨?_, ?_, ?_⟩
    · change mod3 (M.inv x).a = 0
      rw [M.mod3_inv_a, hx.1, neg_zero]
    · change mod3 (M.inv x).b = 0
      rw [M.mod3_inv_b, hx.2.1, neg_zero]
    · change -x.k - mod3 x.a * mod3 x.b = 0
      rw [hx.2.2, hx.1, hx.2.1]; simp

lemma M.K₃_central {z : M} (hz : z ∈ M.K₃) (y : M) : z * y = y * z := by
  obtain ⟨ha, hb, hk⟩ := hz
  obtain ⟨r, hr⟩ := eq_lift3_of_mod3_eq_zero z.a ha
  obtain ⟨s, hs⟩ := eq_lift3_of_mod3_eq_zero z.b hb
  have hz3a : (3 : ZMod 9) * z.a = 0 := by rw [hr]; exact three_mul_lift3 r
  have hz6a : (6 : ZMod 9) * z.a = 0 := by rw [hr]; exact six_mul_lift3 r
  have hz3b : (3 : ZMod 9) * z.b = 0 := by rw [hs]; exact three_mul_lift3 s
  have hz6b : (6 : ZMod 9) * z.b = 0 := by rw [hs]; exact six_mul_lift3 s
  have hly : lift3 y.k * z.b = 0 := by
    rw [lift3_mul_of_mod3_eq y.k (show mod3 z.b = mod3 0 by rw [hb, map_zero]), mul_zero]
  have hly2 : lift3 y.k * z.a = 0 := by
    rw [lift3_mul_of_mod3_eq y.k (show mod3 z.a = mod3 0 by rw [ha, map_zero]), mul_zero]
  apply M.ext
  · change z.a + y.a + lift3 z.k * y.b + 3 * y.a * z.b * (z.b + 1) + 6 * y.a * z.b * y.b =
      y.a + z.a + lift3 y.k * z.b + 3 * z.a * y.b * (y.b + 1) + 6 * z.a * y.b * z.b
    rw [hk, lift3_zero, hly]
    linear_combination y.a * (z.b + 1) * hz3b + y.a * y.b * hz6b -
      y.b * (y.b + 1) * hz3a - y.b * z.b * hz6a
  · change z.b + y.b + 2 * lift3 z.k * y.a + 6 * y.a * (y.a + 1) * z.b =
      y.b + z.b + 2 * lift3 y.k * z.a + 6 * z.a * (z.a + 1) * y.b
    rw [hk, lift3_zero]
    linear_combination y.a * (y.a + 1) * hz6b - (z.a + 1) * y.b * hz6a - 2 * hly2
  · change z.k + y.k - mod3 y.a * mod3 z.b = y.k + z.k - mod3 z.a * mod3 y.b
    rw [ha, hb]; ring

lemma M.comm_ker_mem_K₃ {x : M} (hx : x ∈ M.proj.ker) (y : M) : ⁅x, y⁆ ∈ M.K₃ := by
  have hxab : mod3 x.a = 0 ∧ mod3 x.b = 0 := by
    have h : (mod3 x.a, mod3 x.b) = (0, 0) := hx
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hproj : M.proj ⁅x, y⁆ = 1 := by
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp
  have hab : mod3 ⁅x, y⁆.a = 0 ∧ mod3 ⁅x, y⁆.b = 0 := by
    have h : (mod3 ⁅x, y⁆.a, mod3 ⁅x, y⁆.b) = (0, 0) := hproj
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨hab.1, hab.2, ?_⟩
  rw [commutatorElement_def]
  change (M.mul (M.mul (M.mul x y) (M.inv x)) (M.inv y)).k = 0
  simp only [M.mul, M.inv, M.mod3_mul_a, M.mod3_mul_b, M.mod3_inv_a, M.mod3_inv_b,
    map_add, map_neg, map_sub, map_mul, mod3_lift3, mod3_three, mod3_six, hxab.1, hxab.2]
  ring

private def M.X : M := ⟨1, 0, 0⟩
private def M.Y : M := ⟨0, 1, 0⟩
private def M.C : M := ⟨0, 0, 1⟩
private def M.U : M := ⟨0, 6, 0⟩
private def M.V : M := ⟨3, 0, 0⟩

lemma M.comm_X_Y : ⁅M.X, M.Y⁆ = M.C := by decide
lemma M.comm_C_X : ⁅M.C, M.X⁆ = M.U := by decide
lemma M.comm_C_Y : ⁅M.C, M.Y⁆ = M.V := by decide

lemma M.pow_V (r : ℕ) : M.V ^ r = ⟨3 * (r : ZMod 9), 0, 0⟩ := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, M.mul_def]
    apply M.ext <;> simp [M.mul, M.V, lift3_zero] <;> ring

lemma M.pow_U_inv (s : ℕ) : M.U⁻¹ ^ s = ⟨0, 3 * (s : ZMod 9), 0⟩ := by
  have hUinv : M.U⁻¹ = ⟨0, 3, 0⟩ := by decide
  rw [hUinv]
  induction s with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, M.mul_def]
    apply M.ext <;> simp [M.mul, lift3_zero] <;> ring

lemma M.pow_C (t : ℕ) : M.C ^ t = ⟨0, 0, (t : ZMod 3)⟩ := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, M.mul_def]
    apply M.ext <;> simp [M.mul, M.C]

lemma M.lowerCentralSeries_one :
    Subgroup.lowerCentralSeries (⊤ : Subgroup M) 1 = M.proj.ker := by
  apply le_antisymm
  · rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
    intro x _ y _
    show M.proj ⁅x, y⁆ = 1
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp [mul_comm, mul_left_comm]
  · intro x hx
    have hxab : mod3 x.a = 0 ∧ mod3 x.b = 0 := by
      have h : (mod3 x.a, mod3 x.b) = (0, 0) := hx
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    obtain ⟨r, hr⟩ := eq_lift3_of_mod3_eq_zero x.a hxab.1
    obtain ⟨s, hs⟩ := eq_lift3_of_mod3_eq_zero x.b hxab.2
    have hC : M.C ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup M) 1 := by
      rw [← M.comm_X_Y]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hV : M.V ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup M) 1 := by
      have hV2 : M.V ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup M) 2 := by
        rw [← M.comm_C_Y]
        exact Subgroup.commutator_mem_commutator hC (Subgroup.mem_top _)
      exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup M) (by decide : 1 ≤ 2) hV2
    have hU : M.U ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup M) 1 := by
      have hU2 : M.U ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup M) 2 := by
        rw [← M.comm_C_X]
        exact Subgroup.commutator_mem_commutator hC (Subgroup.mem_top _)
      exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup M) (by decide : 1 ≤ 2) hU2
    have hdecomp : x = M.V ^ r.val * M.U⁻¹ ^ s.val * M.C ^ x.k.val := by
      rw [M.pow_V, M.pow_U_inv, M.pow_C, M.mul_def, M.mul_def]
      apply M.ext
      · change x.a = _
        simp [M.mul, lift3_zero, hr, lift3]
      · change x.b = _
        simp [M.mul, lift3_zero, hs, lift3]
      · change x.k = _
        simp [M.mul, mod3_three]
    rw [hdecomp]
    exact mul_mem (mul_mem (pow_mem hV _) (pow_mem (inv_mem hU) _)) (pow_mem hC _)

lemma M.lowerCentralSeries_two :
    Subgroup.lowerCentralSeries (⊤ : Subgroup M) 2 = M.K₃ := by
  apply le_antisymm
  · rw [Subgroup.lowerCentralSeries_succ, M.lowerCentralSeries_one, Subgroup.commutator_le]
    intro x hx y _
    exact M.comm_ker_mem_K₃ hx y
  · intro x hx
    obtain ⟨r, hr⟩ := eq_lift3_of_mod3_eq_zero x.a hx.1
    obtain ⟨s, hs⟩ := eq_lift3_of_mod3_eq_zero x.b hx.2.1
    have hC : M.C ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup M) 1 := by
      rw [← M.comm_X_Y]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hV : M.V ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup M) 2 := by
      rw [← M.comm_C_Y]
      exact Subgroup.commutator_mem_commutator hC (Subgroup.mem_top _)
    have hU : M.U ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup M) 2 := by
      rw [← M.comm_C_X]
      exact Subgroup.commutator_mem_commutator hC (Subgroup.mem_top _)
    have hdecomp : x = M.V ^ r.val * M.U⁻¹ ^ s.val := by
      rw [M.pow_V, M.pow_U_inv, M.mul_def]
      apply M.ext
      · change x.a = _
        simp [M.mul, lift3_zero, hr, lift3]
      · change x.b = _
        simp [M.mul, lift3_zero, hs, lift3]
      · change x.k = _
        rw [hx.2.2]
        simp [M.mul, mod3_three]
    rw [hdecomp]
    exact mul_mem (pow_mem hV _) (pow_mem (inv_mem hU) _)

lemma M.lowerCentralSeries_three :
    Subgroup.lowerCentralSeries (⊤ : Subgroup M) 3 = ⊥ := by
  rw [eq_bot_iff, Subgroup.lowerCentralSeries_succ, M.lowerCentralSeries_two, Subgroup.commutator_le]
  intro z hz y _
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact M.K₃_central hz y

lemma M.nilpotencyClass_eq_three : Group.nilpotencyClass M = 3 := by
  haveI hnilp : Group.IsNilpotent M :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨3, M.lowerCentralSeries_three⟩
  have hle : Group.nilpotencyClass M ≤ 3 :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp M.lowerCentralSeries_three
  have hgt : ¬ Group.nilpotencyClass M ≤ 2 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, M.lowerCentralSeries_two]
    intro hbot
    have hV : M.V ∈ M.K₃ := ⟨by decide, by decide, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hV
    exact (by decide : M.V ≠ M.one) hV
  omega

def M.K₃_equiv : (ZMod 3 × ZMod 3) ≃ M.K₃ where
  toFun p := ⟨⟨lift3 p.1, lift3 p.2, 0⟩, ⟨mod3_lift3 p.1, mod3_lift3 p.2, rfl⟩⟩
  invFun z := ((((z.1.a.val / 3 : ℕ) : ZMod 3)), (((z.1.b.val / 3 : ℕ) : ZMod 3)))
  left_inv p := by
    rcases p with ⟨r, s⟩
    exact Prod.ext (div3_lift3 r) (div3_lift3 s)
  right_inv z := by
    apply Subtype.ext
    rcases z with ⟨⟨a, b, k⟩, ha, hb, hk⟩
    apply M.ext
    · exact lift3_div3_of_mod3_eq_zero a ha
    · exact lift3_div3_of_mod3_eq_zero b hb
    · exact hk.symm

lemma M.card_K₃ : Nat.card M.K₃ = 9 := by
  rw [← Nat.card_congr M.K₃_equiv]
  simp [Nat.card_eq_fintype_card]

lemma M.cube_eq (x : M) :
    x ^ 3 = ⟨3 * x.a * (x.b ^ 2 + 1), 3 * x.b * (x.a ^ 2 + 1), 0⟩ := by
  rw [pow_succ, pow_succ, pow_one]
  have h2b : mod3 (M.mul x x).b = mod3 (x.b + x.b) := by rw [M.mod3_mul_b, map_add]
  have h9 : (9 : ZMod 9) = 0 := rfl
  apply M.ext
  · change (M.mul x x).a + x.a + lift3 (M.mul x x).k * x.b +
        3 * x.a * (M.mul x x).b * ((M.mul x x).b + 1) + 6 * x.a * (M.mul x x).b * x.b =
      3 * x.a * (x.b ^ 2 + 1)
    have h1 : 3 * x.a * (M.mul x x).b * ((M.mul x x).b + 1) =
        3 * x.a * (x.b + x.b) * (x.b + x.b + 1) := by
      have := three_mul_sq_of_mod3_eq h2b
      linear_combination x.a * this
    have h2 : 6 * x.a * (M.mul x x).b * x.b = 6 * x.a * (x.b + x.b) * x.b := by
      have := six_mul_of_mod3_eq h2b
      linear_combination x.a * x.b * this
    rw [h1, h2]
    dsimp only [M.mul]
    rw [lift3_sub, lift3_add, lift3_mul_mod3]
    have h3k : 3 * lift3 x.k = 0 := three_mul_lift3 x.k
    linear_combination x.b * h3k + (x.a * x.b + 3 * x.a * x.b ^ 2) * h9
  · change (M.mul x x).b + x.b + 2 * lift3 (M.mul x x).k * x.a +
        6 * x.a * (x.a + 1) * (M.mul x x).b =
      3 * x.b * (x.a ^ 2 + 1)
    have h1 : 6 * x.a * (x.a + 1) * (M.mul x x).b = 6 * x.a * (x.a + 1) * (x.b + x.b) := by
      have := six_mul_of_mod3_eq h2b
      linear_combination x.a * (x.a + 1) * this
    rw [h1]
    dsimp only [M.mul]
    rw [lift3_sub, lift3_add, lift3_mul_mod3]
    have h6k : 6 * lift3 x.k = 0 := six_mul_lift3 x.k
    linear_combination x.a * h6k + (2 * x.a * x.b + x.a ^ 2 * x.b) * h9
  · change (M.mul x x).k + x.k - mod3 x.a * mod3 (M.mul x x).b = 0
    rw [M.mod3_mul_b]
    dsimp only [M.mul]
    have h3 : (3 : ZMod 3) = 0 := rfl
    linear_combination (x.k - mod3 x.a * mod3 x.b) * h3

lemma M_satisfies : SatisfiesCondition M := by
  refine ⟨card_M, M.nilpotencyClass_eq_three, ?_, ?_, ?_⟩
  · rw [M.lowerCentralSeries_one, Subgroup.index_eq_card]
    have e := QuotientGroup.quotientKerEquivOfSurjective M.proj M.proj_surjective
    rw [Nat.card_congr e.toEquiv]
    simp [Nat.card_eq_fintype_card]
  · rw [M.lowerCentralSeries_two]
    exact M.card_K₃
  · let G₂ := Subgroup.lowerCentralSeries (⊤ : Subgroup M) 1
    let G₃ := Subgroup.lowerCentralSeries (⊤ : Subgroup M) 2
    have hG₂ : G₂ = M.proj.ker := M.lowerCentralSeries_one
    have hG₃ : G₃ = M.K₃ := M.lowerCentralSeries_two
    have hcube_mem : ∀ x : M, x ^ 3 ∈ G₃ := by
      intro x
      rw [hG₃, M.cube_eq]
      exact ⟨by simp [mod3_three], by simp [mod3_three], rfl⟩
    have hcube_wd : ∀ x y : M, (QuotientGroup.mk x : M ⧸ G₂) = QuotientGroup.mk y → x ^ 3 = y ^ 3 := by
      intro x y hxy
      rw [QuotientGroup.eq] at hxy
      rw [hG₂] at hxy
      have hpxy : M.proj x = M.proj y := by
        have h : M.proj (x⁻¹ * y) = 1 := hxy
        rw [map_mul, map_inv, inv_mul_eq_one] at h
        exact h
      have hab : mod3 x.a = mod3 y.a ∧ mod3 x.b = mod3 y.b := by
        have h : (mod3 x.a, mod3 x.b) = (mod3 y.a, mod3 y.b) := hpxy
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      rw [M.cube_eq, M.cube_eq]
      apply M.ext
      · change 3 * x.a * (x.b ^ 2 + 1) = 3 * y.a * (y.b ^ 2 + 1)
        have h1 : mod3 (x.a * (x.b ^ 2 + 1)) = mod3 (y.a * (y.b ^ 2 + 1)) := by
          simp [hab.1, hab.2]
        have := three_mul_of_mod3_eq h1
        linear_combination this
      · change 3 * x.b * (x.a ^ 2 + 1) = 3 * y.b * (y.a ^ 2 + 1)
        have h1 : mod3 (x.b * (x.a ^ 2 + 1)) = mod3 (y.b * (y.a ^ 2 + 1)) := by
          simp [hab.1, hab.2]
        have := three_mul_of_mod3_eq h1
        linear_combination this
      · rfl
    let f : (M ⧸ G₂) → G₃ :=
      Quotient.lift (fun x : M => (⟨x ^ 3, hcube_mem x⟩ : G₃)) fun x y hrel => by
        apply Subtype.ext
        exact hcube_wd x y (Quotient.sound hrel)
    refine ⟨f, ?_, fun g => rfl⟩
    have hcard_dom : Nat.card (M ⧸ G₂) = 9 := by
      rw [← Subgroup.index_eq_card, hG₂, Subgroup.index_eq_card]
      have e := QuotientGroup.quotientKerEquivOfSurjective M.proj M.proj_surjective
      rw [Nat.card_congr e.toEquiv]
      simp [Nat.card_eq_fintype_card]
    have hcard_cod : Nat.card G₃ = 9 := by rw [hG₃]; exact M.card_K₃
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [hcard_dom, hcard_cod]⟩
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy => ?_) hq
    have h3 : x ^ 3 = y ^ 3 := congrArg Subtype.val hxy
    rw [M.cube_eq, M.cube_eq] at h3
    have ha3 : (3 : ZMod 9) * x.a * (x.b ^ 2 + 1) = 3 * y.a * (y.b ^ 2 + 1) := congrArg M.a h3
    have hb3 : (3 : ZMod 9) * x.b * (x.a ^ 2 + 1) = 3 * y.b * (y.a ^ 2 + 1) := congrArg M.b h3
    have hinv_z3 : ∀ a1 b1 a2 b2 : ZMod 3,
        a1 * (b1 ^ 2 + 1) = a2 * (b2 ^ 2 + 1) →
        b1 * (a1 ^ 2 + 1) = b2 * (a2 ^ 2 + 1) →
        a1 = a2 ∧ b1 = b2 := by decide
    have hlift_a : lift3 (mod3 x.a * (mod3 x.b ^ 2 + 1)) = lift3 (mod3 y.a * (mod3 y.b ^ 2 + 1)) := by
      have h1 : mod3 x.a * (mod3 x.b ^ 2 + 1) = mod3 (x.a * (x.b ^ 2 + 1)) := by simp
      have h2 : mod3 y.a * (mod3 y.b ^ 2 + 1) = mod3 (y.a * (y.b ^ 2 + 1)) := by simp
      rw [h1, h2, lift3_mod3, lift3_mod3]
      linear_combination ha3
    have hlift_b : lift3 (mod3 x.b * (mod3 x.a ^ 2 + 1)) = lift3 (mod3 y.b * (mod3 y.a ^ 2 + 1)) := by
      have h1 : mod3 x.b * (mod3 x.a ^ 2 + 1) = mod3 (x.b * (x.a ^ 2 + 1)) := by simp
      have h2 : mod3 y.b * (mod3 y.a ^ 2 + 1) = mod3 (y.b * (y.a ^ 2 + 1)) := by simp
      rw [h1, h2, lift3_mod3, lift3_mod3]
      linear_combination hb3
    have hab := hinv_z3 (mod3 x.a) (mod3 x.b) (mod3 y.a) (mod3 y.b)
      (lift3_inj hlift_a) (lift3_inj hlift_b)
    show (QuotientGroup.mk x : M ⧸ G₂) = QuotientGroup.mk y
    rw [QuotientGroup.eq, hG₂]
    show M.proj (x⁻¹ * y) = 1
    rw [map_mul, map_inv, inv_mul_eq_one]
    change Multiplicative.ofAdd (mod3 x.a, mod3 x.b) = Multiplicative.ofAdd (mod3 y.a, mod3 y.b)
    rw [hab.1, hab.2]

/-! ## Part 4: Uniqueness up to isomorphism -/

/-- Out of all 81 matrices over `ZMod 3`, only 3 yield a bijective cubing map. -/
lemma good_matrix_cases (a₁ a₂ b₁ b₂ : ZMod 3)
    (h : Function.Bijective (fun p : ZMod 3 × ZMod 3 =>
      (a₁ * p.1 + b₁ * p.2 - p.1 ^ 2 * p.2, a₂ * p.1 + b₂ * p.2 + p.1 * p.2 ^ 2))) :
    (a₁ = 0 ∧ a₂ = 1 ∧ b₁ = 2 ∧ b₂ = 0) ∨
    (a₁ = 1 ∧ a₂ = 1 ∧ b₁ = 2 ∧ b₂ = 1) ∨
    (a₁ = 2 ∧ a₂ = 1 ∧ b₁ = 2 ∧ b₂ = 2) := by
  have hinj : Function.Injective (fun p : ZMod 3 × ZMod 3 =>
      (a₁ * p.1 + b₁ * p.2 - p.1 ^ 2 * p.2, a₂ * p.1 + b₂ * p.2 + p.1 * p.2 ^ 2)) := h.1
  revert a₁ a₂ b₁ b₂ hinj
  decide

section HomFromPresentation

variable {G : Type*} [Group G] (x y c : G)
  (hx9 : x ^ 9 = 1) (hy9 : y ^ 9 = 1) (hc3 : c ^ 3 = 1)
  (hx3c : ∀ g : G, x ^ 3 * g = g * x ^ 3)
  (hy3c : ∀ g : G, y ^ 3 * g = g * y ^ 3)
  (hcx : c * x = x * y ^ 6 * c)
  (hcy : c * y = x ^ 3 * y * c)
  (hyx : y * x = x ^ 7 * y ^ 4 * c ^ 2)

private lemma pow_mod9_x (hx9 : x ^ 9 = 1) (n : ℕ) : x ^ n = x ^ (n % 9) := by
  conv_lhs => rw [← Nat.div_add_mod n 9]
  rw [pow_add, pow_mul, hx9, one_pow, one_mul]

private lemma pow_mod9_y (hy9 : y ^ 9 = 1) (n : ℕ) : y ^ n = y ^ (n % 9) := by
  conv_lhs => rw [← Nat.div_add_mod n 9]
  rw [pow_add, pow_mul, hy9, one_pow, one_mul]

private lemma pow_mod3_c (hc3 : c ^ 3 = 1) (n : ℕ) : c ^ n = c ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, hc3, one_pow, one_mul]

private lemma pow_x3_comm (hx3c : ∀ g : G, x ^ 3 * g = g * x ^ 3) (m : ℕ) (g : G) :
    x ^ (3 * m) * g = g * x ^ (3 * m) := by
  rw [pow_mul]
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, hx3c, ← mul_assoc, ih, mul_assoc]

private lemma pow_y3_comm (hy3c : ∀ g : G, y ^ 3 * g = g * y ^ 3) (m : ℕ) (g : G) :
    y ^ (3 * m) * g = g * y ^ (3 * m) := by
  rw [pow_mul]
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, hy3c, ← mul_assoc, ih, mul_assoc]

private lemma c_mul_x_pow (hy3c : ∀ g : G, y ^ 3 * g = g * y ^ 3)
    (hcx : c * x = x * y ^ 6 * c) (a : ℕ) : c * x ^ a = x ^ a * y ^ (6 * a) * c := by
  induction a with
  | zero => simp
  | succ n ih =>
    calc
      c * x ^ (n + 1) = (c * x ^ n) * x := by rw [pow_succ, mul_assoc]
      _ = x ^ n * y ^ (6 * n) * (c * x) := by rw [ih]; group
      _ = x ^ n * y ^ (6 * n) * (x * y ^ 6 * c) := by rw [hcx]
      _ = x ^ n * (y ^ (3 * (2 * n)) * x) * y ^ 6 * c := by
            have : 6 * n = 3 * (2 * n) := by omega
            rw [this]; group
      _ = x ^ n * (x * y ^ (3 * (2 * n))) * y ^ 6 * c := by rw [pow_y3_comm y hy3c]
      _ = x ^ (n + 1) * y ^ (6 * (n + 1)) * c := by
            rw [pow_succ, show 6 * (n + 1) = 3 * (2 * n) + 6 by omega, pow_add]; group

private lemma c_pow_mul_x_pow (hy3c : ∀ g : G, y ^ 3 * g = g * y ^ 3)
    (hcx : c * x = x * y ^ 6 * c) (k a : ℕ) : c ^ k * x ^ a = x ^ a * y ^ (6 * k * a) * c ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    calc
      c ^ (n + 1) * x ^ a = c ^ n * (c * x ^ a) := by rw [pow_succ, mul_assoc]
      _ = c ^ n * (x ^ a * y ^ (6 * a) * c) := by rw [c_mul_x_pow x y c hy3c hcx]
      _ = (c ^ n * x ^ a) * y ^ (6 * a) * c := by group
      _ = x ^ a * y ^ (6 * n * a) * c ^ n * y ^ (6 * a) * c := by rw [ih]
      _ = x ^ a * y ^ (6 * n * a) * (c ^ n * y ^ (3 * (2 * a))) * c := by
            rw [show 6 * a = 3 * (2 * a) by omega]; group
      _ = x ^ a * y ^ (6 * n * a) * (y ^ (3 * (2 * a)) * c ^ n) * c := by
            rw [← pow_y3_comm y hy3c]
      _ = x ^ a * y ^ (6 * (n + 1) * a) * c ^ (n + 1) := by
            rw [pow_succ, show 6 * (n + 1) * a = 6 * n * a + 3 * (2 * a) by ring, pow_add]; group

private lemma c_mul_y_pow (hx3c : ∀ g : G, x ^ 3 * g = g * x ^ 3)
    (hcy : c * y = x ^ 3 * y * c) (b : ℕ) : c * y ^ b = x ^ (3 * b) * y ^ b * c := by
  induction b with
  | zero => simp
  | succ n ih =>
    calc
      c * y ^ (n + 1) = (c * y ^ n) * y := by rw [pow_succ, mul_assoc]
      _ = x ^ (3 * n) * y ^ n * (c * y) := by rw [ih]; group
      _ = x ^ (3 * n) * y ^ n * (x ^ 3 * y * c) := by rw [hcy]
      _ = x ^ (3 * n) * (y ^ n * x ^ 3) * y * c := by group
      _ = x ^ (3 * n) * (x ^ 3 * y ^ n) * y * c := by rw [← hx3c]
      _ = x ^ (3 * (n + 1)) * y ^ (n + 1) * c := by
            rw [pow_succ, show 3 * (n + 1) = 3 * n + 3 by omega, pow_add]; group

private lemma c_pow_mul_y_pow (hx3c : ∀ g : G, x ^ 3 * g = g * x ^ 3)
    (hcy : c * y = x ^ 3 * y * c) (k b : ℕ) : c ^ k * y ^ b = x ^ (3 * k * b) * y ^ b * c ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    calc
      c ^ (n + 1) * y ^ b = c ^ n * (c * y ^ b) := by rw [pow_succ, mul_assoc]
      _ = c ^ n * (x ^ (3 * b) * y ^ b * c) := by rw [c_mul_y_pow x y c hx3c hcy]
      _ = (c ^ n * x ^ (3 * b)) * y ^ b * c := by group
      _ = (x ^ (3 * b) * c ^ n) * y ^ b * c := by rw [← pow_x3_comm x hx3c]
      _ = x ^ (3 * b) * (c ^ n * y ^ b) * c := by group
      _ = x ^ (3 * b) * (x ^ (3 * n * b) * y ^ b * c ^ n) * c := by rw [ih]
      _ = x ^ (3 * (n + 1) * b) * y ^ b * c ^ (n + 1) := by
            rw [pow_succ, show 3 * (n + 1) * b = 3 * b + 3 * n * b by ring, pow_add]; group

private lemma y_mul_x_pow (hy9 : y ^ 9 = 1) (hy3c : ∀ g : G, y ^ 3 * g = g * y ^ 3)
    (hcx : c * x = x * y ^ 6 * c) (hyx : y * x = x ^ 7 * y ^ 4 * c ^ 2) (a : ℕ) :
    y * x ^ a = x ^ (a + 6 * a) * y ^ (1 + 6 * a * (a + 1)) * c ^ (2 * a) := by
  induction a with
  | zero => simp
  | succ n ih =>
    calc
      y * x ^ (n + 1) = (y * x ^ n) * x := by rw [pow_succ, mul_assoc]
      _ = x ^ (n + 6 * n) * y ^ (1 + 6 * n * (n + 1)) * (c ^ (2 * n) * x ^ 1) := by
            rw [ih, pow_one]; group
      _ = x ^ (n + 6 * n) * y ^ (1 + 6 * n * (n + 1)) * (x * y ^ (6 * (2 * n) * 1) * c ^ (2 * n)) := by
            rw [c_pow_mul_x_pow x y c hy3c hcx, pow_one]
      _ = x ^ (n + 6 * n) * (y * (y ^ (3 * (2 * n * (n + 1))) * x)) * y ^ (12 * n) * c ^ (2 * n) := by
            rw [show 1 + 6 * n * (n + 1) = 1 + 3 * (2 * n * (n + 1)) by ring, pow_add y 1, pow_one, mul_one,
                show 6 * (2 * n) = 12 * n by omega]; group
      _ = x ^ (n + 6 * n) * (y * (x * y ^ (3 * (2 * n * (n + 1))))) * y ^ (12 * n) * c ^ (2 * n) := by
            rw [pow_y3_comm y hy3c]
      _ = x ^ (n + 6 * n) * ((y * x) * y ^ (3 * (2 * n * (n + 1)) + 12 * n)) * c ^ (2 * n) := by
            rw [pow_add]; group
      _ = x ^ (n + 6 * n) * ((x ^ 7 * y ^ 4 * c ^ 2) * y ^ (3 * (2 * n * (n + 1) + 4 * n))) * c ^ (2 * n) := by
            rw [hyx, show 3 * (2 * n * (n + 1)) + 12 * n = 3 * (2 * n * (n + 1) + 4 * n) by ring]
      _ = x ^ (n + 6 * n) * x ^ 7 * y ^ 4 * (c ^ 2 * y ^ (3 * (2 * n * (n + 1) + 4 * n))) * c ^ (2 * n) := by
            group
      _ = x ^ (n + 6 * n) * x ^ 7 * y ^ 4 * (y ^ (3 * (2 * n * (n + 1) + 4 * n)) * c ^ 2) * c ^ (2 * n) := by
            rw [← pow_y3_comm y hy3c]
      _ = x ^ ((n + 1) + 6 * (n + 1)) * y ^ (4 + 3 * (2 * n * (n + 1) + 4 * n)) * c ^ (2 * (n + 1)) := by
            rw [show (n + 1) + 6 * (n + 1) = (n + 6 * n) + 7 by omega,
                show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, pow_add, pow_add]; group
      _ = x ^ ((n + 1) + 6 * (n + 1)) * y ^ (1 + 6 * (n + 1) * (n + 1 + 1)) * c ^ (2 * (n + 1)) := by
            congr 1; congr 1
            rw [pow_mod9_y y hy9, pow_mod9_y y hy9 (1 + 6 * (n + 1) * (n + 1 + 1))]
            congr 1
            have hmod : 4 + 3 * (2 * n * (n + 1) + 4 * n) + 9 = 1 + 6 * (n + 1) * (n + 1 + 1) := by ring
            omega

private lemma y_pow_mul_x_pow (hx9 : x ^ 9 = 1) (hy9 : y ^ 9 = 1)
    (hx3c : ∀ g : G, x ^ 3 * g = g * x ^ 3) (hy3c : ∀ g : G, y ^ 3 * g = g * y ^ 3)
    (hcx : c * x = x * y ^ 6 * c) (hcy : c * y = x ^ 3 * y * c)
    (hyx : y * x = x ^ 7 * y ^ 4 * c ^ 2) (b a : ℕ) :
    y ^ b * x ^ a = x ^ (a + 3 * a * b * (b + 1)) * y ^ (b + 6 * a * (a + 1) * b) * c ^ (2 * a * b) := by
  induction b with
  | zero => simp
  | succ n ih =>
    calc
      y ^ (n + 1) * x ^ a = y * (y ^ n * x ^ a) := by rw [pow_succ', mul_assoc]
      _ = y * (x ^ (a + 3 * a * n * (n + 1)) * y ^ (n + 6 * a * (a + 1) * n) * c ^ (2 * a * n)) := by rw [ih]
      _ = (y * x ^ a) * x ^ (3 * (a * n * (n + 1))) * y ^ (n + 6 * a * (a + 1) * n) * c ^ (2 * a * n) := by
            rw [show a + 3 * a * n * (n + 1) = a + 3 * (a * n * (n + 1)) by ring, pow_add]; group
      _ = x ^ (a + 6 * a) * y ^ (1 + 6 * a * (a + 1)) * c ^ (2 * a) * x ^ (3 * (a * n * (n + 1))) *
            y ^ (n + 6 * a * (a + 1) * n) * c ^ (2 * a * n) := by
            rw [y_mul_x_pow x y c hy9 hy3c hcx hyx]
      _ = x ^ (a + 6 * a) * x ^ (3 * (a * n * (n + 1))) * y ^ (1 + 6 * a * (a + 1)) *
            (c ^ (2 * a) * y ^ (n + 6 * a * (a + 1) * n)) * c ^ (2 * a * n) := by
            rw [mul_assoc (x ^ (a + 6 * a)) (y ^ (1 + 6 * a * (a + 1))) (c ^ (2 * a)),
                mul_assoc (x ^ (a + 6 * a)),
                ← pow_x3_comm x hx3c (a * n * (n + 1)) (y ^ (1 + 6 * a * (a + 1)) * c ^ (2 * a))]; group
      _ = x ^ (a + 6 * a) * x ^ (3 * (a * n * (n + 1))) * y ^ (1 + 6 * a * (a + 1)) *
            (x ^ (3 * (2 * a) * (n + 6 * a * (a + 1) * n)) * y ^ (n + 6 * a * (a + 1) * n) * c ^ (2 * a)) *
            c ^ (2 * a * n) := by
            rw [c_pow_mul_y_pow x y c hx3c hcy]
      _ = x ^ (a + 6 * a) * x ^ (3 * (a * n * (n + 1))) *
            (y ^ (1 + 6 * a * (a + 1)) * x ^ (3 * (2 * a * (n + 6 * a * (a + 1) * n)))) *
            y ^ (n + 6 * a * (a + 1) * n) * (c ^ (2 * a) * c ^ (2 * a * n)) := by
            rw [show 3 * (2 * a) * (n + 6 * a * (a + 1) * n) =
                3 * (2 * a * (n + 6 * a * (a + 1) * n)) by ring]; group
      _ = x ^ (a + 6 * a) * x ^ (3 * (a * n * (n + 1))) *
            (x ^ (3 * (2 * a * (n + 6 * a * (a + 1) * n))) * y ^ (1 + 6 * a * (a + 1))) *
            y ^ (n + 6 * a * (a + 1) * n) * (c ^ (2 * a) * c ^ (2 * a * n)) := by
            rw [← pow_x3_comm x hx3c (2 * a * (n + 6 * a * (a + 1) * n)) (y ^ (1 + 6 * a * (a + 1)))]
      _ = x ^ ((a + 6 * a) + 3 * (a * n * (n + 1)) + 3 * (2 * a * (n + 6 * a * (a + 1) * n))) *
            y ^ ((n + 1) + 6 * a * (a + 1) * (n + 1)) * c ^ (2 * a * (n + 1)) := by
            rw [show (n + 1) + 6 * a * (a + 1) * (n + 1) =
                  (1 + 6 * a * (a + 1)) + (n + 6 * a * (a + 1) * n) by ring,
                show 2 * a * (n + 1) = 2 * a + 2 * a * n by ring,
                pow_add, pow_add, pow_add, pow_add]; group
      _ = x ^ (a + 3 * a * (n + 1) * (n + 1 + 1)) *
            y ^ ((n + 1) + 6 * a * (a + 1) * (n + 1)) * c ^ (2 * a * (n + 1)) := by
            congr 2
            rw [pow_mod9_x x hx9, pow_mod9_x x hx9 (a + 3 * a * (n + 1) * (n + 1 + 1))]
            congr 1
            have hmod : (a + 6 * a) + 3 * (a * n * (n + 1)) + 3 * (2 * a * (n + 6 * a * (a + 1) * n)) =
                (a + 3 * a * (n + 1) * (n + 1 + 1)) + 9 * (4 * a ^ 2 * (a + 1) * n) := by ring
            rw [hmod, Nat.add_mul_mod_self_left]

private lemma zmod9_val_cast_eq (n : ℕ) : ((n : ZMod 9).val) = n % 9 :=
  ZMod.val_natCast (n := 9) n

private lemma zmod3_val_cast_eq (n : ℕ) : ((n : ZMod 3).val) = n % 3 :=
  ZMod.val_natCast (n := 3) n

/-- Homomorphism `M →* G` induced by a canonical generating triple `(x, y, c)`. -/
def homOfTriple (hx9 : x ^ 9 = 1) (hy9 : y ^ 9 = 1) (hc3 : c ^ 3 = 1)
    (hx3c : ∀ g : G, x ^ 3 * g = g * x ^ 3)
    (hy3c : ∀ g : G, y ^ 3 * g = g * y ^ 3)
    (hcx : c * x = x * y ^ 6 * c)
    (hcy : c * y = x ^ 3 * y * c)
    (hyx : y * x = x ^ 7 * y ^ 4 * c ^ 2) : M →* G where
  toFun m := x ^ m.a.val * y ^ m.b.val * c ^ m.k.val
  map_one' := by simp [M.one_def, M.one]
  map_mul' m₁ m₂ := by
    change x ^ (M.mul m₁ m₂).a.val * y ^ (M.mul m₁ m₂).b.val * c ^ (M.mul m₁ m₂).k.val =
      (x ^ m₁.a.val * y ^ m₁.b.val * c ^ m₁.k.val) * (x ^ m₂.a.val * y ^ m₂.b.val * c ^ m₂.k.val)
    have hrhs :
        (x ^ m₁.a.val * y ^ m₁.b.val * c ^ m₁.k.val) * (x ^ m₂.a.val * y ^ m₂.b.val * c ^ m₂.k.val) =
        x ^ (m₁.a.val + m₂.a.val + 3 * m₁.k.val * m₂.b.val + 3 * m₂.a.val * m₁.b.val * (m₁.b.val + 1) +
              6 * m₂.a.val * m₁.b.val * m₂.b.val) *
        y ^ (m₁.b.val + m₂.b.val + 6 * m₁.k.val * m₂.a.val + 6 * m₂.a.val * (m₂.a.val + 1) * m₁.b.val) *
        c ^ (m₁.k.val + m₂.k.val + 2 * m₂.a.val * m₁.b.val) := by
      set a1 := m₁.a.val
      set b1 := m₁.b.val
      set k1 := m₁.k.val
      set a2 := m₂.a.val
      set b2 := m₂.b.val
      set k2 := m₂.k.val
      calc
        (x ^ a1 * y ^ b1 * c ^ k1) * (x ^ a2 * y ^ b2 * c ^ k2)
            = x ^ a1 * y ^ b1 * (c ^ k1 * x ^ a2) * y ^ b2 * c ^ k2 := by group
        _ = x ^ a1 * y ^ b1 * (x ^ a2 * y ^ (6 * k1 * a2) * c ^ k1) * y ^ b2 * c ^ k2 := by
              rw [c_pow_mul_x_pow x y c hy3c hcx]
        _ = x ^ a1 * (y ^ b1 * x ^ a2) * y ^ (3 * (2 * k1 * a2)) * (c ^ k1 * y ^ b2) * c ^ k2 := by
              rw [show 6 * k1 * a2 = 3 * (2 * k1 * a2) by ring]; group
        _ = x ^ a1 * (x ^ (a2 + 3 * a2 * b1 * (b1 + 1)) * y ^ (b1 + 6 * a2 * (a2 + 1) * b1) *
              c ^ (2 * a2 * b1)) * y ^ (3 * (2 * k1 * a2)) *
              (x ^ (3 * k1 * b2) * y ^ b2 * c ^ k1) * c ^ k2 := by
              rw [y_pow_mul_x_pow x y c hx9 hy9 hx3c hy3c hcx hcy hyx,
                  c_pow_mul_y_pow x y c hx3c hcy]
        _ = x ^ a1 * x ^ (a2 + 3 * a2 * b1 * (b1 + 1)) * y ^ (b1 + 6 * a2 * (a2 + 1) * b1) *
              (c ^ (2 * a2 * b1) * y ^ (3 * (2 * k1 * a2))) *
              x ^ (3 * (k1 * b2)) * y ^ b2 * c ^ k1 * c ^ k2 := by
              rw [show 3 * k1 * b2 = 3 * (k1 * b2) by ring]; group
        _ = x ^ a1 * x ^ (a2 + 3 * a2 * b1 * (b1 + 1)) * y ^ (b1 + 6 * a2 * (a2 + 1) * b1) *
              (y ^ (3 * (2 * k1 * a2)) * c ^ (2 * a2 * b1)) *
              x ^ (3 * (k1 * b2)) * y ^ b2 * c ^ k1 * c ^ k2 := by
              rw [← pow_y3_comm y hy3c]
        _ = x ^ a1 * x ^ (a2 + 3 * a2 * b1 * (b1 + 1)) * y ^ (b1 + 6 * a2 * (a2 + 1) * b1) *
              y ^ (3 * (2 * k1 * a2)) * (c ^ (2 * a2 * b1) * x ^ (3 * (k1 * b2))) *
              y ^ b2 * c ^ k1 * c ^ k2 := by group
        _ = x ^ a1 * x ^ (a2 + 3 * a2 * b1 * (b1 + 1)) * y ^ (b1 + 6 * a2 * (a2 + 1) * b1) *
              y ^ (3 * (2 * k1 * a2)) * (x ^ (3 * (k1 * b2)) * c ^ (2 * a2 * b1)) *
              y ^ b2 * c ^ k1 * c ^ k2 := by
              rw [← pow_x3_comm x hx3c]
        _ = x ^ a1 * x ^ (a2 + 3 * a2 * b1 * (b1 + 1)) *
              ((y ^ (b1 + 6 * a2 * (a2 + 1) * b1) * y ^ (3 * (2 * k1 * a2))) * x ^ (3 * (k1 * b2))) *
              (c ^ (2 * a2 * b1) * y ^ b2) * c ^ k1 * c ^ k2 := by group
        _ = x ^ a1 * x ^ (a2 + 3 * a2 * b1 * (b1 + 1)) *
              (x ^ (3 * (k1 * b2)) * (y ^ (b1 + 6 * a2 * (a2 + 1) * b1) * y ^ (3 * (2 * k1 * a2)))) *
              (x ^ (3 * (2 * a2 * b1) * b2) * y ^ b2 * c ^ (2 * a2 * b1)) * c ^ k1 * c ^ k2 := by
              rw [← pow_x3_comm x hx3c, c_pow_mul_y_pow x y c hx3c hcy]
        _ = x ^ a1 * x ^ (a2 + 3 * a2 * b1 * (b1 + 1)) * x ^ (3 * (k1 * b2)) *
              ((y ^ (b1 + 6 * a2 * (a2 + 1) * b1) * y ^ (3 * (2 * k1 * a2))) *
                x ^ (3 * (2 * a2 * b1 * b2))) *
              y ^ b2 * c ^ (2 * a2 * b1) * c ^ k1 * c ^ k2 := by
              rw [show 3 * (2 * a2 * b1) * b2 = 3 * (2 * a2 * b1 * b2) by ring]; group
        _ = x ^ a1 * x ^ (a2 + 3 * a2 * b1 * (b1 + 1)) * x ^ (3 * (k1 * b2)) *
              (x ^ (3 * (2 * a2 * b1 * b2)) *
                (y ^ (b1 + 6 * a2 * (a2 + 1) * b1) * y ^ (3 * (2 * k1 * a2)))) *
              y ^ b2 * c ^ (2 * a2 * b1) * c ^ k1 * c ^ k2 := by
              rw [← pow_x3_comm x hx3c (2 * a2 * b1 * b2)
                (y ^ (b1 + 6 * a2 * (a2 + 1) * b1) * y ^ (3 * (2 * k1 * a2)))]
        _ = x ^ (a1 + a2 + 3 * k1 * b2 + 3 * a2 * b1 * (b1 + 1) + 6 * a2 * b1 * b2) *
              y ^ (b1 + b2 + 6 * k1 * a2 + 6 * a2 * (a2 + 1) * b1) *
              c ^ (k1 + k2 + 2 * a2 * b1) := by
              rw [show a1 + a2 + 3 * k1 * b2 + 3 * a2 * b1 * (b1 + 1) + 6 * a2 * b1 * b2 =
                    a1 + (a2 + 3 * a2 * b1 * (b1 + 1)) + 3 * (k1 * b2) + 3 * (2 * a2 * b1 * b2) by ring,
                  show b1 + b2 + 6 * k1 * a2 + 6 * a2 * (a2 + 1) * b1 =
                    (b1 + 6 * a2 * (a2 + 1) * b1) + 3 * (2 * k1 * a2) + b2 by ring,
                  show k1 + k2 + 2 * a2 * b1 = 2 * a2 * b1 + k1 + k2 by ring]
              simp only [pow_add]; group
    rw [hrhs]
    have hexp_a :
        (M.mul m₁ m₂).a.val =
        (m₁.a.val + m₂.a.val + 3 * m₁.k.val * m₂.b.val + 3 * m₂.a.val * m₁.b.val * (m₁.b.val + 1) +
          6 * m₂.a.val * m₁.b.val * m₂.b.val) % 9 := by
      rw [← zmod9_val_cast_eq]
      congr 1
      dsimp only [M.mul, lift3]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    have hexp_b :
        (M.mul m₁ m₂).b.val =
        (m₁.b.val + m₂.b.val + 6 * m₁.k.val * m₂.a.val + 6 * m₂.a.val * (m₂.a.val + 1) * m₁.b.val) % 9 := by
      rw [← zmod9_val_cast_eq]
      congr 1
      dsimp only [M.mul, lift3]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    have hexp_k :
        (M.mul m₁ m₂).k.val = (m₁.k.val + m₂.k.val + 2 * m₂.a.val * m₁.b.val) % 3 := by
      rw [← zmod3_val_cast_eq]
      congr 1
      dsimp only [M.mul]
      push_cast
      have hm : ∀ z : ZMod 9, mod3 z = (z.val : ZMod 3) := by intro z; revert z; decide
      rw [hm m₂.a, hm m₁.b, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have h3 : (3 : ZMod 3) = 0 := rfl
      linear_combination -(m₂.a.val : ZMod 3) * (m₁.b.val : ZMod 3) * h3
    rw [hexp_a, hexp_b, hexp_k, ← pow_mod9_x x hx9, ← pow_mod9_y y hy9, ← pow_mod3_c c hc3]

end HomFromPresentation

/-! ### General cubing formula `(a * b) ^ 3 = a ^ 3 * b ^ 3 * ⁅⁅a, b⁆, a⁆ ^ 2 * ⁅⁅a, b⁆, b⁆` -/

private lemma inv_eq_sq_of_cube {G : Type*} [Group G] {g : G} (hg : g ^ 3 = 1) : g⁻¹ = g ^ 2 := by
  calc
    g⁻¹ = g⁻¹ * g ^ 3 := by rw [hg, mul_one]
    _ = g ^ 2 := by rw [pow_succ', pow_two]; group

private lemma mul_cube_class3 {G : Type*} [Group G] (a b : G)
    (hc3 : ⁅a, b⁆ ^ 3 = 1) (hu3 : ⁅⁅a, b⁆, a⁆ ^ 3 = 1) (hv3 : ⁅⁅a, b⁆, b⁆ ^ 3 = 1)
    (huc : ∀ g : G, ⁅⁅a, b⁆, a⁆ * g = g * ⁅⁅a, b⁆, a⁆)
    (hvc : ∀ g : G, ⁅⁅a, b⁆, b⁆ * g = g * ⁅⁅a, b⁆, b⁆) :
    (a * b) ^ 3 = a ^ 3 * b ^ 3 * ⁅⁅a, b⁆, a⁆ ^ 2 * ⁅⁅a, b⁆, b⁆ := by
  set c := ⁅a, b⁆
  set u := ⁅c, a⁆
  set v := ⁅c, b⁆
  have hca : c * a = a * c * u := by
    calc
      c * a = (c * a * c⁻¹ * a⁻¹) * (a * c) := by group
      _ = u * (a * c) := rfl
      _ = a * c * u := huc (a * c)
  have hcb : c * b = b * c * v := by
    calc
      c * b = (c * b * c⁻¹ * b⁻¹) * (b * c) := by group
      _ = v * (b * c) := rfl
      _ = b * c * v := hvc (b * c)
  have hu_pow : ∀ k g, u ^ k * g = g * u ^ k := fun k g => by
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, huc, ← mul_assoc, ih, mul_assoc]
  have hv_pow : ∀ k g, v ^ k * g = g * v ^ k := fun k g => by
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, hvc, ← mul_assoc, ih, mul_assoc]
  have hc2a : c ^ 2 * a = a * c ^ 2 * u ^ 2 := by
    calc
      c ^ 2 * a = c * (c * a) := by rw [pow_two, mul_assoc]
      _ = c * (a * c * u) := by rw [hca]
      _ = (c * a) * c * u := by group
      _ = (a * c * u) * c * u := by rw [hca]
      _ = a * c * (u * c) * u := by group
      _ = a * c * (c * u) * u := by rw [huc]
      _ = a * c ^ 2 * u ^ 2 := by rw [pow_two, pow_two]; group
  have hc2b : c ^ 2 * b = b * c ^ 2 * v ^ 2 := by
    calc
      c ^ 2 * b = c * (c * b) := by rw [pow_two, mul_assoc]
      _ = c * (b * c * v) := by rw [hcb]
      _ = (c * b) * c * v := by group
      _ = (b * c * v) * c * v := by rw [hcb]
      _ = b * c * (v * c) * v := by group
      _ = b * c * (c * v) * v := by rw [hvc]
      _ = b * c ^ 2 * v ^ 2 := by rw [pow_two, pow_two]; group
  have hab : b * a = a * b * c ^ 2 * u ^ 2 * v ^ 2 := by
    have h1 : b * a = c⁻¹ * a * b := by
      simp only [c, commutatorElement_def]; group
    rw [h1, inv_eq_sq_of_cube hc3]
    calc
      c ^ 2 * a * b = (a * c ^ 2 * u ^ 2) * b := by rw [hc2a]
      _ = a * c ^ 2 * (u ^ 2 * b) := by group
      _ = a * c ^ 2 * (b * u ^ 2) := by rw [hu_pow 2 b]
      _ = a * (c ^ 2 * b) * u ^ 2 := by group
      _ = a * (b * c ^ 2 * v ^ 2) * u ^ 2 := by rw [hc2b]
      _ = a * b * c ^ 2 * (v ^ 2 * u ^ 2) := by group
      _ = a * b * c ^ 2 * (u ^ 2 * v ^ 2) := by rw [hv_pow 2 (u ^ 2)]
      _ = a * b * c ^ 2 * u ^ 2 * v ^ 2 := by group
  have hb2a : b ^ 2 * a = a * b ^ 2 * c * u ^ 4 * v ^ 6 := by
    calc
      b ^ 2 * a = b * (b * a) := by rw [pow_two, mul_assoc]
      _ = b * (a * b * c ^ 2 * u ^ 2 * v ^ 2) := by rw [hab]
      _ = (b * a) * b * c ^ 2 * u ^ 2 * v ^ 2 := by group
      _ = (a * b * c ^ 2 * u ^ 2 * v ^ 2) * b * c ^ 2 * u ^ 2 * v ^ 2 := by rw [hab]
      _ = a * b * c ^ 2 * (u ^ 2 * (v ^ 2 * b)) * c ^ 2 * u ^ 2 * v ^ 2 := by group
      _ = a * b * (c ^ 2 * b) * (u ^ 2 * v ^ 2 * c ^ 2 * u ^ 2 * v ^ 2) := by
            rw [hv_pow 2 b, ← mul_assoc (u ^ 2), hu_pow 2 b]; group
      _ = a * b * (b * c ^ 2 * v ^ 2) * (u ^ 2 * v ^ 2 * c ^ 2 * u ^ 2 * v ^ 2) := by rw [hc2b]
      _ = a * b ^ 2 * (c ^ 2 * c ^ 2) * u ^ 4 * v ^ 6 := by
            calc
              a * b * (b * c ^ 2 * v ^ 2) * (u ^ 2 * v ^ 2 * c ^ 2 * u ^ 2 * v ^ 2)
                  = a * (b * b) * c ^ 2 * (v ^ 2 * (u ^ 2 * v ^ 2 * c ^ 2 * u ^ 2 * v ^ 2)) := by group
              _ = a * (b * b) * c ^ 2 * ((u ^ 2 * v ^ 2 * c ^ 2 * u ^ 2 * v ^ 2) * v ^ 2) := by
                    rw [hv_pow 2]
              _ = a * (b * b) * c ^ 2 * (u ^ 2 * (v ^ 2 * (c ^ 2 * u ^ 2))) * (v ^ 2 * v ^ 2) := by group
              _ = a * (b * b) * c ^ 2 * (u ^ 2 * ((c ^ 2 * u ^ 2) * v ^ 2)) * (v ^ 2 * v ^ 2) := by
                    rw [hv_pow 2]
              _ = a * (b * b) * c ^ 2 * ((u ^ 2 * c ^ 2) * u ^ 2) * (v ^ 2 * v ^ 2 * v ^ 2) := by group
              _ = a * (b * b) * c ^ 2 * ((c ^ 2 * u ^ 2) * u ^ 2) * (v ^ 2 * v ^ 2 * v ^ 2) := by
                    rw [hu_pow 2]
              _ = a * b ^ 2 * (c ^ 2 * c ^ 2) * u ^ 4 * v ^ 6 := by
                    rw [pow_two b, show (4 : ℕ) = 2 + 2 by rfl, show (6 : ℕ) = 2 + 2 + 2 by rfl,
                        pow_add, pow_add, pow_add]; group
      _ = a * b ^ 2 * c * u ^ 4 * v ^ 6 := by
            have hc4 : c ^ 2 * c ^ 2 = c := by
              rw [← pow_add, show (2 + 2 : ℕ) = 3 + 1 by rfl, pow_add, hc3, one_mul, pow_one]
            rw [hc4]
  calc
    (a * b) ^ 3 = a * (b * a) * b * a * b := by rw [pow_succ, pow_succ, pow_one]; group
    _ = a * (a * b * c ^ 2 * u ^ 2 * v ^ 2) * b * a * b := by rw [hab]
    _ = a ^ 2 * b * (c ^ 2 * (u ^ 2 * (v ^ 2 * b))) * a * b := by rw [pow_two a]; group
    _ = a ^ 2 * b * (c ^ 2 * b) * (u ^ 2 * v ^ 2 * a * b) := by
          rw [hv_pow 2 b, ← mul_assoc (u ^ 2), hu_pow 2 b]; group
    _ = a ^ 2 * b * (b * c ^ 2 * v ^ 2) * (u ^ 2 * v ^ 2 * a * b) := by rw [hc2b]
    _ = a ^ 2 * b ^ 2 * (c ^ 2 * a) * b * u ^ 2 * v ^ 4 := by
          calc
            a ^ 2 * b * (b * c ^ 2 * v ^ 2) * (u ^ 2 * v ^ 2 * a * b)
                = a ^ 2 * (b * b) * c ^ 2 * (v ^ 2 * (u ^ 2 * v ^ 2 * a * b)) := by group
            _ = a ^ 2 * (b * b) * c ^ 2 * ((u ^ 2 * v ^ 2 * a * b) * v ^ 2) := by rw [hv_pow 2]
            _ = a ^ 2 * (b * b) * c ^ 2 * (u ^ 2 * (v ^ 2 * (a * b))) * v ^ 2 := by group
            _ = a ^ 2 * (b * b) * c ^ 2 * (u ^ 2 * ((a * b) * v ^ 2)) * v ^ 2 := by rw [hv_pow 2]
            _ = a ^ 2 * (b * b) * c ^ 2 * (u ^ 2 * (a * b)) * (v ^ 2 * v ^ 2) := by group
            _ = a ^ 2 * (b * b) * c ^ 2 * ((a * b) * u ^ 2) * (v ^ 2 * v ^ 2) := by rw [hu_pow 2]
            _ = a ^ 2 * b ^ 2 * (c ^ 2 * a) * b * u ^ 2 * v ^ 4 := by
                  rw [pow_two b, show (4 : ℕ) = 2 + 2 by rfl, pow_add]; group
    _ = a ^ 2 * b ^ 2 * (a * c ^ 2 * u ^ 2) * b * u ^ 2 * v ^ 4 := by rw [hc2a]
    _ = a ^ 2 * (b ^ 2 * a) * (c ^ 2 * b) * u ^ 4 * v ^ 4 := by
          calc
            a ^ 2 * b ^ 2 * (a * c ^ 2 * u ^ 2) * b * u ^ 2 * v ^ 4
                = a ^ 2 * (b ^ 2 * a) * c ^ 2 * (u ^ 2 * b) * u ^ 2 * v ^ 4 := by group
            _ = a ^ 2 * (b ^ 2 * a) * c ^ 2 * (b * u ^ 2) * u ^ 2 * v ^ 4 := by rw [hu_pow 2]
            _ = a ^ 2 * (b ^ 2 * a) * (c ^ 2 * b) * u ^ 4 * v ^ 4 := by
                  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; group
    _ = a ^ 2 * (a * b ^ 2 * c * u ^ 4 * v ^ 6) * (b * c ^ 2 * v ^ 2) * u ^ 4 * v ^ 4 := by
          rw [hb2a, hc2b]
    _ = a ^ 3 * b ^ 2 * (c * b) * c ^ 2 * u ^ 8 * v ^ 12 := by
          have ha3 : a ^ 2 * a = a ^ 3 := by rw [← pow_succ]
          have hmove1 : u ^ 4 * v ^ 6 * (b * c ^ 2 * v ^ 2) = (b * c ^ 2) * u ^ 4 * v ^ 8 := by
            calc
              u ^ 4 * v ^ 6 * (b * c ^ 2 * v ^ 2)
                  = u ^ 4 * (v ^ 6 * (b * c ^ 2 * v ^ 2)) := by group
              _ = u ^ 4 * ((b * c ^ 2 * v ^ 2) * v ^ 6) := by rw [hv_pow 6]
              _ = (u ^ 4 * (b * c ^ 2)) * (v ^ 2 * v ^ 6) := by group
              _ = ((b * c ^ 2) * u ^ 4) * (v ^ 2 * v ^ 6) := by rw [hu_pow 4]
              _ = (b * c ^ 2) * u ^ 4 * v ^ 8 := by
                    rw [show (8 : ℕ) = 2 + 6 by rfl, pow_add]
          calc
            a ^ 2 * (a * b ^ 2 * c * u ^ 4 * v ^ 6) * (b * c ^ 2 * v ^ 2) * u ^ 4 * v ^ 4
                = (a ^ 2 * a) * b ^ 2 * c * (u ^ 4 * v ^ 6 * (b * c ^ 2 * v ^ 2)) * u ^ 4 * v ^ 4 := by group
            _ = a ^ 3 * b ^ 2 * c * ((b * c ^ 2) * u ^ 4 * v ^ 8) * u ^ 4 * v ^ 4 := by rw [ha3, hmove1]
            _ = a ^ 3 * b ^ 2 * (c * b) * c ^ 2 * (u ^ 4 * (v ^ 8 * u ^ 4)) * v ^ 4 := by group
            _ = a ^ 3 * b ^ 2 * (c * b) * c ^ 2 * (u ^ 4 * (u ^ 4 * v ^ 8)) * v ^ 4 := by
                  rw [hv_pow 8 (u ^ 4)]
            _ = a ^ 3 * b ^ 2 * (c * b) * c ^ 2 * u ^ 8 * v ^ 12 := by
                  rw [show (8 : ℕ) = 4 + 4 by rfl, show (12 : ℕ) = 8 + 4 by rfl, pow_add, pow_add]; group
    _ = a ^ 3 * b ^ 2 * (b * c * v) * c ^ 2 * u ^ 8 * v ^ 12 := by rw [hcb]
    _ = a ^ 3 * b ^ 3 * c ^ 3 * u ^ 8 * v ^ 13 := by
          have hb3 : b ^ 2 * b = b ^ 3 := by rw [← pow_succ]
          have hc3' : c * c ^ 2 = c ^ 3 := by rw [← pow_succ']
          have hv13' : v * v ^ 12 = v ^ 13 := by rw [← pow_succ']
          calc
            a ^ 3 * b ^ 2 * (b * c * v) * c ^ 2 * u ^ 8 * v ^ 12
                = a ^ 3 * (b ^ 2 * b) * c * (v * (c ^ 2 * u ^ 8)) * v ^ 12 := by group
            _ = a ^ 3 * (b ^ 2 * b) * c * ((c ^ 2 * u ^ 8) * v) * v ^ 12 := by rw [hvc]
            _ = a ^ 3 * (b ^ 2 * b) * (c * c ^ 2) * u ^ 8 * (v * v ^ 12) := by group
            _ = a ^ 3 * b ^ 3 * c ^ 3 * u ^ 8 * v ^ 13 := by rw [hb3, hc3', hv13']
    _ = a ^ 3 * b ^ 3 * u ^ 2 * v := by
          have hu8 : u ^ 8 = u ^ 2 := by
            rw [show (8 : ℕ) = 3 * 2 + 2 by rfl, pow_add, pow_mul, hu3, one_pow, one_mul]
          have hv13 : v ^ 13 = v := by
            rw [show (13 : ℕ) = 3 * 4 + 1 by rfl, pow_add, pow_mul, hv3, one_pow, one_mul, pow_one]
          rw [hc3, mul_one, hu8, hv13]

/-! ### Main uniqueness theorem: any `G` satisfying `SatisfiesCondition G` is isomorphic to `M` -/

theorem exists_mulEquiv_of_satisfies {G : Type*} [Group G] (hG : SatisfiesCondition G) :
    Nonempty (M ≃* G) := by
  classical
  rcases hG with ⟨hcardG, hclass, hidx2, hcard3, f, hf_bij, hf_eq⟩
  let G₂ : Subgroup G := Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1
  let G₃ : Subgroup G := Subgroup.lowerCentralSeries (⊤ : Subgroup G) 2
  let G₄ : Subgroup G := Subgroup.lowerCentralSeries (⊤ : Subgroup G) 3
  haveI : Finite G := Nat.finite_of_card_ne_zero (by omega)
  haveI hnilp : Group.IsNilpotent G := by
    by_contra hn
    rw [Group.nilpotencyClass_of_not_nilpotent hn] at hclass
    omega
  have hG4 : G₄ = ⊥ := by
    change Subgroup.lowerCentralSeries (⊤ : Subgroup G) 3 = ⊥
    rw [← hclass]
    exact Subgroup.lowerCentralSeries_nilpotencyClass
  have hG3_cent : ∀ z ∈ G₃, ∀ g : G, z * g = g * z := by
    intro z hz g
    have hmem : ⁅z, g⁆ ∈ G₄ :=
      Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
    rw [hG4, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact hmem
  have hG3_le_G2 : G₃ ≤ G₂ :=
    Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (by decide : 1 ≤ 2)
  have hcard2 : Nat.card G₂ = 27 := by
    have hmul := Subgroup.card_mul_index G₂
    change Nat.card G₂ * G₂.index = Nat.card G at hmul
    rw [hidx2, hcardG] at hmul
    omega
  have hcube_mem : ∀ g : G, g ^ 3 ∈ G₃ := by
    intro g
    rw [← hf_eq g]
    exact (f (QuotientGroup.mk g)).2
  have hcube_cent : ∀ g h : G, g ^ 3 * h = h * g ^ 3 :=
    fun g h => hG3_cent _ (hcube_mem g) h
  have hcube_eq_iff : ∀ g₁ g₂ : G,
      g₁ ^ 3 = g₂ ^ 3 ↔ (QuotientGroup.mk g₁ : G ⧸ G₂) = QuotientGroup.mk g₂ := by
    intro g₁ g₂
    constructor
    · intro h
      exact hf_bij.1 (Subtype.ext (by rw [hf_eq, hf_eq, h]))
    · intro h
      rw [← hf_eq, ← hf_eq, h]
  have hG2_pow3 : ∀ h ∈ G₂, h ^ 3 = 1 := by
    intro h hh
    have hq : (QuotientGroup.mk h : G ⧸ G₂) = QuotientGroup.mk 1 := by
      rw [QuotientGroup.eq, mul_one]
      exact inv_mem hh
    simpa using (hcube_eq_iff h 1).mpr hq
  have hG3_pow3 : ∀ z ∈ G₃, z ^ 3 = 1 := fun z hz => hG2_pow3 z (hG3_le_G2 hz)
  have hpow9 : ∀ g : G, g ^ 9 = 1 := fun g => by
    rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul]
    exact hG3_pow3 _ (hcube_mem g)
  -- `G₂` is abelian because `G₃ ≤ Z(G)` and `|G₂ : G₃| = 3` is prime
  have hG2_comm : ∀ h₁ ∈ G₂, ∀ h₂ ∈ G₂, h₁ * h₂ = h₂ * h₁ := by
    let K : Subgroup G₂ := G₃.subgroupOf G₂
    have hcardK : Nat.card K = 9 := by
      have e : K ≃ G₃ := (Subgroup.subgroupOfEquivOfLe hG3_le_G2).toEquiv
      rw [Nat.card_congr e]
      exact hcard3
    have hK_idx : K.index = 3 := by
      have hmul := Subgroup.card_mul_index K
      rw [hcardK, hcard2] at hmul
      omega
    haveI : K.Normal := inferInstance
    have hcardQ : Nat.card (G₂ ⧸ K) = 3 := by rw [← Subgroup.index_eq_card]; exact hK_idx
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hcyc : IsCyclic (G₂ ⧸ K) := isCyclic_of_prime_card hcardQ
    obtain ⟨q, hq⟩ := hcyc.exists_generator
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
    intro h₁ hh₁ h₂ hh₂
    obtain ⟨n₁, hn₁⟩ := hq (QuotientGroup.mk ⟨h₁, hh₁⟩)
    obtain ⟨n₂, hn₂⟩ := hq (QuotientGroup.mk ⟨h₂, hh₂⟩)
    have hdecomp : ∀ (h : G₂) (n : ℤ), (QuotientGroup.mk d : G₂ ⧸ K) ^ n = QuotientGroup.mk h →
        ∃ z ∈ G₃, h.1 = d.1 ^ n * z := by
      intro h n hn
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
      refine ⟨((d ^ n)⁻¹ * h).1, hn, ?_⟩
      change h.1 = d.1 ^ n * ((d.1 ^ n)⁻¹ * h.1)
      group
    obtain ⟨z₁, hz₁, heq₁⟩ := hdecomp ⟨h₁, hh₁⟩ n₁ hn₁
    obtain ⟨z₂, hz₂, heq₂⟩ := hdecomp ⟨h₂, hh₂⟩ n₂ hn₂
    dsimp only at heq₁ heq₂
    rw [heq₁, heq₂]
    calc
      d.1 ^ n₁ * z₁ * (d.1 ^ n₂ * z₂) = d.1 ^ n₁ * (z₁ * d.1 ^ n₂) * z₂ := by group
      _ = d.1 ^ n₁ * (d.1 ^ n₂ * z₁) * z₂ := by rw [hG3_cent z₁ hz₁]
      _ = (d.1 ^ n₁ * d.1 ^ n₂) * (z₁ * z₂) := by group
      _ = (d.1 ^ n₂ * d.1 ^ n₁) * (z₂ * z₁) := by
            rw [← zpow_add, add_comm n₁ n₂, zpow_add, hG3_cent z₁ hz₁ z₂]
      _ = d.1 ^ n₂ * (d.1 ^ n₁ * z₂) * z₁ := by group
      _ = d.1 ^ n₂ * (z₂ * d.1 ^ n₁) * z₁ := by rw [← hG3_cent z₂ hz₂]
      _ = d.1 ^ n₂ * z₂ * (d.1 ^ n₁ * z₁) := by group
  -- Commutator bilinearity on `G₂ × G → G₃`
  have hcomm_mem_G3 : ∀ h ∈ G₂, ∀ g : G, ⁅h, g⁆ ∈ G₃ :=
    fun h hh g => Subgroup.commutator_mem_commutator hh (Subgroup.mem_top g)
  have hcomm_swap : ∀ h ∈ G₂, ∀ g : G, h * g = g * h * ⁅h, g⁆ := by
    intro h hh g
    have hc := hG3_cent ⁅h, g⁆ (hcomm_mem_G3 h hh g) (g * h)
    calc
      h * g = (h * g * h⁻¹ * g⁻¹) * (g * h) := by group
      _ = ⁅h, g⁆ * (g * h) := rfl
      _ = g * h * ⁅h, g⁆ := hc
  have hcomm_mul_left : ∀ h₁ ∈ G₂, ∀ h₂ ∈ G₂, ∀ g : G, ⁅h₁ * h₂, g⁆ = ⁅h₁, g⁆ * ⁅h₂, g⁆ := by
    intro h₁ hh₁ h₂ hh₂ g
    have h1 := hcomm_swap h₁ hh₁ g
    have h2 := hcomm_swap h₂ hh₂ g
    have h12 := hcomm_swap (h₁ * h₂) (mul_mem hh₁ hh₂) g
    have hcent1 := hG3_cent ⁅h₁, g⁆ (hcomm_mem_G3 h₁ hh₁ g)
    have hcent2 := hG3_cent ⁅h₂, g⁆ (hcomm_mem_G3 h₂ hh₂ g)
    have heq : g * (h₁ * h₂) * ⁅h₁ * h₂, g⁆ = g * (h₁ * h₂) * (⁅h₁, g⁆ * ⁅h₂, g⁆) := by
      calc
        g * (h₁ * h₂) * ⁅h₁ * h₂, g⁆ = (h₁ * h₂) * g := h12.symm
        _ = h₁ * (h₂ * g) := by group
        _ = h₁ * (g * h₂ * ⁅h₂, g⁆) := by rw [h2]
        _ = (h₁ * g) * h₂ * ⁅h₂, g⁆ := by group
        _ = (g * h₁ * ⁅h₁, g⁆) * h₂ * ⁅h₂, g⁆ := by rw [h1]
        _ = g * h₁ * (⁅h₁, g⁆ * h₂) * ⁅h₂, g⁆ := by group
        _ = g * h₁ * (h₂ * ⁅h₁, g⁆) * ⁅h₂, g⁆ := by rw [hcent1 h₂]
        _ = g * (h₁ * h₂) * (⁅h₁, g⁆ * ⁅h₂, g⁆) := by group
    exact mul_left_cancel heq
  have hcomm_mul_right : ∀ h ∈ G₂, ∀ g₁ g₂ : G, ⁅h, g₁ * g₂⁆ = ⁅h, g₁⁆ * ⁅h, g₂⁆ := by
    intro h hh g₁ g₂
    have h1 := hcomm_swap h hh g₁
    have h2 := hcomm_swap h hh g₂
    have h12 := hcomm_swap h hh (g₁ * g₂)
    have hcent1 := hG3_cent ⁅h, g₁⁆ (hcomm_mem_G3 h hh g₁)
    have hcent2 := hG3_cent ⁅h, g₂⁆ (hcomm_mem_G3 h hh g₂)
    have heq : (g₁ * g₂) * h * ⁅h, g₁ * g₂⁆ = (g₁ * g₂) * h * (⁅h, g₁⁆ * ⁅h, g₂⁆) := by
      calc
        (g₁ * g₂) * h * ⁅h, g₁ * g₂⁆ = h * (g₁ * g₂) := h12.symm
        _ = (h * g₁) * g₂ := by group
        _ = (g₁ * h * ⁅h, g₁⁆) * g₂ := by rw [h1]
        _ = g₁ * h * (⁅h, g₁⁆ * g₂) := by group
        _ = g₁ * h * (g₂ * ⁅h, g₁⁆) := by rw [hcent1 g₂]
        _ = g₁ * (h * g₂) * ⁅h, g₁⁆ := by group
        _ = g₁ * (g₂ * h * ⁅h, g₂⁆) * ⁅h, g₁⁆ := by rw [h2]
        _ = (g₁ * g₂) * h * (⁅h, g₂⁆ * ⁅h, g₁⁆) := by group
        _ = (g₁ * g₂) * h * (⁅h, g₁⁆ * ⁅h, g₂⁆) := by rw [hcent2 ⁅h, g₁⁆]
    exact mul_left_cancel heq
  have hcomm_pow_right : ∀ h ∈ G₂, ∀ (g : G) (n : ℕ), ⁅h, g ^ n⁆ = ⁅h, g⁆ ^ n := by
    intro h hh g n
    induction n with
    | zero => simp [commutatorElement_one_right]
    | succ m ih => rw [pow_succ, hcomm_mul_right h hh, ih, pow_succ]
  have hcomm_G3_left : ∀ z ∈ G₃, ∀ g : G, ⁅z, g⁆ = 1 :=
    fun z hz g => commutatorElement_eq_one_iff_mul_comm.mpr (hG3_cent z hz g)
  have hcomm_G2_G2 : ∀ h₁ ∈ G₂, ∀ h₂ ∈ G₂, ⁅h₁, h₂⁆ = 1 :=
    fun h₁ hh₁ h₂ hh₂ => commutatorElement_eq_one_iff_mul_comm.mpr (hG2_comm h₁ hh₁ h₂ hh₂)
  -- Trilinearity of `⁅⁅a, b⁆, w⁆`
  have hcomm_mem_G2 : ∀ a b : G, ⁅a, b⁆ ∈ G₂ :=
    fun a b => Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have htriple_mul_left : ∀ a₁ a₂ b w : G, ⁅⁅a₁ * a₂, b⁆, w⁆ = ⁅⁅a₁, b⁆, w⁆ * ⁅⁅a₂, b⁆, w⁆ := by
    intro a₁ a₂ b w
    have hsplit : ⁅a₁ * a₂, b⁆ = ⁅a₁, ⁅a₂, b⁆⁆ * ⁅a₂, b⁆ * ⁅a₁, b⁆ := by
      simp only [commutatorElement_def]; group
    have hmem1 : ⁅a₁, ⁅a₂, b⁆⁆ ∈ G₃ := by
      rw [← inv_inv ⁅a₁, ⁅a₂, b⁆⁆, commutatorElement_inv]
      exact inv_mem (hcomm_mem_G3 ⁅a₂, b⁆ (hcomm_mem_G2 a₂ b) a₁)
    rw [hsplit, hcomm_mul_left _ (mul_mem (hG3_le_G2 hmem1) (hcomm_mem_G2 a₂ b)) _ (hcomm_mem_G2 a₁ b),
        hcomm_mul_left _ (hG3_le_G2 hmem1) _ (hcomm_mem_G2 a₂ b),
        hcomm_G3_left _ hmem1, one_mul,
        hG3_cent _ (hcomm_mem_G3 _ (hcomm_mem_G2 a₂ b) w)]
  have htriple_inv_left : ∀ a b w : G, ⁅⁅a, b⁆⁻¹, w⁆ = ⁅⁅a, b⁆, w⁆⁻¹ := by
    intro a b w
    have h := hcomm_mul_left ⁅a, b⁆ (hcomm_mem_G2 a b) ⁅a, b⁆⁻¹ (inv_mem (hcomm_mem_G2 a b)) w
    rw [mul_inv_cancel, commutatorElement_one_left] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have htriple_mul_right : ∀ a b₁ b₂ w : G, ⁅⁅a, b₁ * b₂⁆, w⁆ = ⁅⁅a, b₁⁆, w⁆ * ⁅⁅a, b₂⁆, w⁆ := by
    intro a b₁ b₂ w
    rw [← inv_inv ⁅a, b₁ * b₂⁆, commutatorElement_inv, htriple_inv_left,
        htriple_mul_left, mul_inv_rev,
        ← htriple_inv_left, ← htriple_inv_left,
        commutatorElement_inv, commutatorElement_inv,
        hG3_cent _ (hcomm_mem_G3 _ (hcomm_mem_G2 a b₂) w)]
  have htriple_pow_left : ∀ (a b w : G) (n : ℕ), ⁅⁅a ^ n, b⁆, w⁆ = ⁅⁅a, b⁆, w⁆ ^ n := by
    intro a b w n
    induction n with
    | zero => simp [commutatorElement_one_left]
    | succ m ih => rw [pow_succ, htriple_mul_left, ih, pow_succ]
  have htriple_pow_right : ∀ (a b w : G) (n : ℕ), ⁅⁅a, b ^ n⁆, w⁆ = ⁅⁅a, b⁆, w⁆ ^ n := by
    intro a b w n
    induction n with
    | zero => simp [commutatorElement_one_right, commutatorElement_one_left]
    | succ m ih => rw [pow_succ, htriple_mul_right, ih, pow_succ]
  -- Pick generators `x, y` of `G / G₂ ≅ C₃ × C₃`
  have hcardQ2 : Nat.card (G ⧸ G₂) = 9 := by rw [← Subgroup.index_eq_card]; exact hidx2
  have hQ2_pow3 : ∀ q : G ⧸ G₂, q ^ 3 = 1 := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hG3_le_G2 (hcube_mem g)
  have hQ2_comm : ∀ q₁ q₂ : G ⧸ G₂, q₁ * q₂ = q₂ * q₁ := by
    intro q₁ q₂
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hmem : g₂⁻¹ * g₁⁻¹ * g₂ * g₁ ∈ G₂ := by
      have := hcomm_mem_G2 g₂⁻¹ g₁⁻¹
      simpa [commutatorElement_def] using this
    have : (g₁ * g₂)⁻¹ * (g₂ * g₁) = g₂⁻¹ * g₁⁻¹ * g₂ * g₁ := by group
    rw [this]; exact hmem
  have hQ2_nontriv : ∃ q : G ⧸ G₂, q ≠ 1 := by
    by_contra hall
    push_neg at hall
    have : Unique (G ⧸ G₂) := ⟨⟨1⟩, hall⟩
    have h1 : Nat.card (G ⧸ G₂) = 1 := Nat.card_unique
    omega
  obtain ⟨qx, hqx_ne⟩ := hQ2_nontriv
  obtain ⟨x, hx_mk⟩ := QuotientGroup.mk_surjective qx
  subst hx_mk
  have hcard_zpx : Nat.card (Subgroup.zpowers (QuotientGroup.mk x : G ⧸ G₂)) = 3 := by
    rw [Nat.card_zpowers]
    have hdvd : orderOf (QuotientGroup.mk x : G ⧸ G₂) ∣ 3 :=
      orderOf_dvd_of_pow_eq_one (hQ2_pow3 _)
    have hne1 : orderOf (QuotientGroup.mk x : G ⧸ G₂) ≠ 1 := by
      intro h1; exact hqx_ne (orderOf_eq_one_iff.mp h1)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  have hy_exists : ∃ qy : G ⧸ G₂, qy ∉ Subgroup.zpowers (QuotientGroup.mk x : G ⧸ G₂) := by
    by_contra hall
    push_neg at hall
    have htop : Subgroup.zpowers (QuotientGroup.mk x : G ⧸ G₂) = ⊤ :=
      eq_top_iff.mpr fun q _ => hall q
    have h9 : Nat.card (Subgroup.zpowers (QuotientGroup.mk x : G ⧸ G₂)) = 9 := by
      rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hcardQ2]
    omega
  obtain ⟨qy, hqy_not⟩ := hy_exists
  obtain ⟨y, hy_mk⟩ := QuotientGroup.mk_surjective qy
  subst hy_mk
  -- `(i, j) ↦ mk (x^i * y^j)` is a bijection `ZMod 3 × ZMod 3 → G ⧸ G₂`
  let qBasis : (ZMod 3 × ZMod 3) → G ⧸ G₂ :=
    fun p => QuotientGroup.mk (x ^ p.1.val * y ^ p.2.val)
  have hqBasis_bij : Function.Bijective qBasis := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Nat.card_eq_fintype_card, hcardQ2]⟩
    intro p₁ p₂ hp
    have hqeq : (QuotientGroup.mk x : G ⧸ G₂) ^ p₁.1.val * (QuotientGroup.mk y : G ⧸ G₂) ^ p₁.2.val =
        (QuotientGroup.mk x : G ⧸ G₂) ^ p₂.1.val * (QuotientGroup.mk y : G ⧸ G₂) ^ p₂.2.val := by
      simpa [qBasis, QuotientGroup.mk_mul, QuotientGroup.mk_pow] using hp
    -- First show `p₁.2 = p₂.2`
    have hpow_y : (QuotientGroup.mk y : G ⧸ G₂) ^ ((p₁.2.val : ℤ) - p₂.2.val) =
        (QuotientGroup.mk x : G ⧸ G₂) ^ ((p₂.1.val : ℤ) - p₁.1.val) := by
      rw [zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
      have hcomm1 := hQ2_comm ((QuotientGroup.mk x : G ⧸ G₂) ^ p₁.1.val)
        ((QuotientGroup.mk y : G ⧸ G₂) ^ p₁.2.val)
      have hcomm2 := hQ2_comm ((QuotientGroup.mk x : G ⧸ G₂) ^ p₂.1.val)
        ((QuotientGroup.mk y : G ⧸ G₂) ^ p₂.2.val)
      calc
        (QuotientGroup.mk y : G ⧸ G₂) ^ p₁.2.val * ((QuotientGroup.mk y : G ⧸ G₂) ^ p₂.2.val)⁻¹
            = ((QuotientGroup.mk x : G ⧸ G₂) ^ p₁.1.val)⁻¹ *
              ((QuotientGroup.mk x : G ⧸ G₂) ^ p₁.1.val * (QuotientGroup.mk y : G ⧸ G₂) ^ p₁.2.val) *
              ((QuotientGroup.mk y : G ⧸ G₂) ^ p₂.2.val)⁻¹ := by group
        _ = ((QuotientGroup.mk x : G ⧸ G₂) ^ p₁.1.val)⁻¹ *
              ((QuotientGroup.mk x : G ⧸ G₂) ^ p₂.1.val * (QuotientGroup.mk y : G ⧸ G₂) ^ p₂.2.val) *
              ((QuotientGroup.mk y : G ⧸ G₂) ^ p₂.2.val)⁻¹ := by rw [hqeq]
        _ = ((QuotientGroup.mk x : G ⧸ G₂) ^ p₁.1.val)⁻¹ * (QuotientGroup.mk x : G ⧸ G₂) ^ p₂.1.val := by
              group
        _ = (QuotientGroup.mk x : G ⧸ G₂) ^ p₂.1.val * ((QuotientGroup.mk x : G ⧸ G₂) ^ p₁.1.val)⁻¹ :=
              hQ2_comm _ _
    have h2 : p₁.2 = p₂.2 := by
      by_contra hne
      have hsub_ne : (p₁.2 - p₂.2 : ZMod 3) ≠ 0 := sub_ne_zero.mpr hne
      have hmem_zpx : (QuotientGroup.mk y : G ⧸ G₂) ^ ((p₁.2.val : ℤ) - p₂.2.val) ∈
          Subgroup.zpowers (QuotientGroup.mk x : G ⧸ G₂) := by
        rw [hpow_y]; exact ⟨(p₂.1.val : ℤ) - p₁.1.val, rfl⟩
      -- Since p₁.2 ≠ p₂.2 in ZMod 3, their difference is ±1 mod 3
      have hcases : (p₁.2.val : ℤ) - p₂.2.val = 1 ∨ (p₁.2.val : ℤ) - p₂.2.val = -1 ∨
          (p₁.2.val : ℤ) - p₂.2.val = 2 ∨ (p₁.2.val : ℤ) - p₂.2.val = -2 := by
        have hlt1 := p₁.2.val_lt
        have hlt2 := p₂.2.val_lt
        have hne_v : p₁.2.val ≠ p₂.2.val := fun hv => hne (ZMod.val_injective 3 hv)
        omega
      rcases hcases with hd | hd | hd | hd
      · rw [hd, zpow_one] at hmem_zpx; exact hqy_not hmem_zpx
      · rw [hd, zpow_neg_one] at hmem_zpx
        have h' := inv_mem hmem_zpx
        rw [inv_inv] at h'
        exact hqy_not h'
      · rw [hd, show (2 : ℤ) = 3 - 1 by rfl, zpow_sub, zpow_ofNat, hQ2_pow3, one_mul, zpow_one] at hmem_zpx
        have h' := inv_mem hmem_zpx
        rw [inv_inv] at h'
        exact hqy_not h'
      · rw [hd, show (-2 : ℤ) = 1 - 3 by rfl, zpow_sub, zpow_one, zpow_ofNat, hQ2_pow3, inv_one, mul_one] at hmem_zpx
        exact hqy_not hmem_zpx
    have h1 : p₁.1 = p₂.1 := by
      rw [h2, sub_self, zpow_zero] at hpow_y
      by_contra hne
      have hcases : (p₂.1.val : ℤ) - p₁.1.val = 1 ∨ (p₂.1.val : ℤ) - p₁.1.val = -1 ∨
          (p₂.1.val : ℤ) - p₁.1.val = 2 ∨ (p₂.1.val : ℤ) - p₁.1.val = -2 := by
        have hlt1 := p₁.1.val_lt
        have hlt2 := p₂.1.val_lt
        have hne_v : p₁.1.val ≠ p₂.1.val := fun hv => hne (ZMod.val_injective 3 hv)
        omega
      rcases hcases with hd | hd | hd | hd
      · rw [hd, zpow_one] at hpow_y; exact hqx_ne hpow_y.symm
      · rw [hd, zpow_neg_one] at hpow_y; exact hqx_ne (inv_eq_one.mp hpow_y.symm)
      · rw [hd, show (2 : ℤ) = 3 - 1 by rfl, zpow_sub, zpow_ofNat, hQ2_pow3, one_mul, zpow_one] at hpow_y
        exact hqx_ne (inv_eq_one.mp hpow_y.symm)
      · rw [hd, show (-2 : ℤ) = 1 - 3 by rfl, zpow_sub, zpow_one, zpow_ofNat, hQ2_pow3, inv_one, mul_one] at hpow_y
        exact hqx_ne hpow_y.symm
    exact Prod.ext h1 h2
  -- Show `c = ⁅x, y⁆ ∉ G₃`, `G₂ = ⟨c⟩ ⊔ G₃`, and `u = ⁅c, x⁆, v = ⁅c, y⁆` form a basis of `G₃`
  set c : G := ⁅x, y⁆
  set u : G := ⁅c, x⁆
  set v : G := ⁅c, y⁆
  have hc_mem : c ∈ G₂ := hcomm_mem_G2 x y
  have hu_mem : u ∈ G₃ := hcomm_mem_G3 c hc_mem x
  have hv_mem : v ∈ G₃ := hcomm_mem_G3 c hc_mem y
  have hH_eq_G2 : Subgroup.zpowers c ⊔ G₃ = G₂ := by
    let H : Subgroup G := Subgroup.zpowers c ⊔ G₃
    have hH_le : H ≤ G₂ := sup_le (Subgroup.zpowers_le.mpr hc_mem) hG3_le_G2
    have hG3_le_H : G₃ ≤ H := le_sup_right
    have hc_H : c ∈ H := Subgroup.mem_sup_left (Subgroup.mem_zpowers c)
    haveI hH_norm : H.Normal := by
      constructor
      intro n hn g
      have hn2 : n ∈ G₂ := hH_le hn
      have heq : g * n * g⁻¹ = ⁅n, g⁆⁻¹ * n := by
        have := hcomm_swap n hn2 g
        calc
          g * n * g⁻¹ = (g * n * ⁅n, g⁆) * ⁅n, g⁆⁻¹ * g⁻¹ := by group
          _ = (n * g) * ⁅n, g⁆⁻¹ * g⁻¹ := by rw [← this]
          _ = n * (g * ⁅n, g⁆⁻¹) * g⁻¹ := by group
          _ = n * (⁅n, g⁆⁻¹ * g) * g⁻¹ := by
                have hc := hG3_cent ⁅n, g⁆ (hcomm_mem_G3 n hn2 g) g
                have hcinv : g * ⁅n, g⁆⁻¹ = ⁅n, g⁆⁻¹ * g := by
                  calc
                    g * ⁅n, g⁆⁻¹ = ⁅n, g⁆⁻¹ * (⁅n, g⁆ * g) * ⁅n, g⁆⁻¹ := by group
                    _ = ⁅n, g⁆⁻¹ * (g * ⁅n, g⁆) * ⁅n, g⁆⁻¹ := by rw [hc]
                    _ = ⁅n, g⁆⁻¹ * g := by group
                rw [hcinv]
          _ = n * ⁅n, g⁆⁻¹ := by group
          _ = ⁅n, g⁆⁻¹ * n := by
                have hc := hG3_cent ⁅n, g⁆ (hcomm_mem_G3 n hn2 g) n
                calc
                  n * ⁅n, g⁆⁻¹ = ⁅n, g⁆⁻¹ * (⁅n, g⁆ * n) * ⁅n, g⁆⁻¹ := by group
                  _ = ⁅n, g⁆⁻¹ * (n * ⁅n, g⁆) * ⁅n, g⁆⁻¹ := by rw [hc]
                  _ = ⁅n, g⁆⁻¹ * n := by group
      rw [heq]
      exact mul_mem (inv_mem (hG3_le_H (hcomm_mem_G3 n hn2 g))) hn
    -- Show `G ⧸ H` is commutative
    have hGH_comm : ∀ g₁ g₂ : G, (QuotientGroup.mk g₁ : G ⧸ H) * QuotientGroup.mk g₂ =
        QuotientGroup.mk g₂ * QuotientGroup.mk g₁ := by
      have hmk_xy : (QuotientGroup.mk x : G ⧸ H) * QuotientGroup.mk y =
          QuotientGroup.mk y * QuotientGroup.mk x := by
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have : (x * y)⁻¹ * (y * x) = (x * y)⁻¹ * c⁻¹ * (x * y) := by
          simp only [c, commutatorElement_def]; group
        rw [this]
        have h1 : (x * y)⁻¹ * c⁻¹ * ((x * y)⁻¹)⁻¹ ∈ H := hH_norm.conj_mem c⁻¹ (inv_mem hc_H) (x * y)⁻¹
        simpa using h1
      have hmk_G2 : ∀ h ∈ G₂, ∀ g : G,
          (QuotientGroup.mk h : G ⧸ H) * QuotientGroup.mk g =
          QuotientGroup.mk g * QuotientGroup.mk h := by
        intro h hh g
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have heq : (h * g)⁻¹ * (g * h) = ⁅h, g⁆⁻¹ := by
          have := hcomm_swap h hh g
          calc
            (h * g)⁻¹ * (g * h) = (g * h * ⁅h, g⁆)⁻¹ * (g * h) := by rw [← this]
            _ = ⁅h, g⁆⁻¹ := by group
        rw [heq]
        exact inv_mem (hG3_le_H (hcomm_mem_G3 h hh g))
      have hdecompG : ∀ g : G, ∃ (i j : ℕ) (h : G), h ∈ G₂ ∧ g = x ^ i * y ^ j * h := by
        intro g
        obtain ⟨⟨i, j⟩, hij⟩ := hqBasis_bij.2 (QuotientGroup.mk g)
        have hq : (QuotientGroup.mk (x ^ i.val * y ^ j.val) : G ⧸ G₂) = QuotientGroup.mk g := hij
        rw [QuotientGroup.eq] at hq
        refine ⟨i.val, j.val, (x ^ i.val * y ^ j.val)⁻¹ * g, hq, by group⟩
      intro g₁ g₂
      obtain ⟨i₁, j₁, h₁, hh₁, rfl⟩ := hdecompG g₁
      obtain ⟨i₂, j₂, h₂, hh₂, rfl⟩ := hdecompG g₂
      have hpow_xy : ∀ m n : ℕ,
          (QuotientGroup.mk x : G ⧸ H) ^ m * (QuotientGroup.mk y : G ⧸ H) ^ n =
          (QuotientGroup.mk y : G ⧸ H) ^ n * (QuotientGroup.mk x : G ⧸ H) ^ m := fun m n =>
        (Commute.pow_right (Commute.pow_left hmk_xy m) n)
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow]
      set Xq : G ⧸ H := QuotientGroup.mk x
      set Yq : G ⧸ H := QuotientGroup.mk y
      set H₁ : G ⧸ H := QuotientGroup.mk h₁
      set H₂ : G ⧸ H := QuotientGroup.mk h₂
      have hH1_c : ∀ q : G ⧸ H, H₁ * q = q * H₁ := fun q => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact hmk_G2 h₁ hh₁ g
      have hH2_c : ∀ q : G ⧸ H, H₂ * q = q * H₂ := fun q => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact hmk_G2 h₂ hh₂ g
      calc
        Xq ^ i₁ * Yq ^ j₁ * H₁ * (Xq ^ i₂ * Yq ^ j₂ * H₂)
            = Xq ^ i₁ * Yq ^ j₁ * (H₁ * (Xq ^ i₂ * Yq ^ j₂)) * H₂ := by group
        _ = Xq ^ i₁ * Yq ^ j₁ * ((Xq ^ i₂ * Yq ^ j₂) * H₁) * H₂ := by rw [hH1_c]
        _ = Xq ^ i₁ * (Yq ^ j₁ * Xq ^ i₂) * Yq ^ j₂ * (H₁ * H₂) := by group
        _ = Xq ^ i₁ * (Xq ^ i₂ * Yq ^ j₁) * Yq ^ j₂ * (H₂ * H₁) := by
              rw [← hpow_xy i₂ j₁, hH1_c H₂]
        _ = (Xq ^ i₁ * Xq ^ i₂) * (Yq ^ j₁ * Yq ^ j₂) * H₂ * H₁ := by group
        _ = (Xq ^ i₂ * Xq ^ i₁) * (Yq ^ j₂ * Yq ^ j₁) * H₂ * H₁ := by
              rw [← pow_add Xq i₁ i₂, add_comm i₁ i₂, pow_add Xq i₂ i₁,
                  ← pow_add Yq j₁ j₂, add_comm j₁ j₂, pow_add Yq j₂ j₁]
        _ = Xq ^ i₂ * (Xq ^ i₁ * Yq ^ j₂) * Yq ^ j₁ * H₂ * H₁ := by group
        _ = Xq ^ i₂ * (Yq ^ j₂ * Xq ^ i₁) * Yq ^ j₁ * H₂ * H₁ := by rw [hpow_xy i₁ j₂]
        _ = Xq ^ i₂ * Yq ^ j₂ * ((Xq ^ i₁ * Yq ^ j₁) * H₂) * H₁ := by group
        _ = Xq ^ i₂ * Yq ^ j₂ * (H₂ * (Xq ^ i₁ * Yq ^ j₁)) * H₁ := by rw [← hH2_c]
        _ = Xq ^ i₂ * Yq ^ j₂ * H₂ * (Xq ^ i₁ * Yq ^ j₁ * H₁) := by group
    apply le_antisymm hH_le
    change Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1 ≤ H
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) : G ⧸ H) = 1
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hGH_comm g₁ g₂]
    group
  have hc_not_G3 : c ∉ G₃ := by
    intro hc3
    have hle : Subgroup.zpowers c ≤ G₃ := Subgroup.zpowers_le.mpr hc3
    have heq : G₃ = G₂ := by
      rw [← hH_eq_G2]
      exact (sup_eq_right.mpr hle).symm
    have h27 : Nat.card G₃ = 27 := by rw [heq]; exact hcard2
    have h9 : Nat.card G₃ = 9 := hcard3
    omega
  -- Show `G₃ = ⟨u⟩ ⊔ ⟨v⟩` and `(r, s) ↦ u^r * v^s` is a bijection `ZMod 3 × ZMod 3 → G₃`
  let g3Basis : (ZMod 3 × ZMod 3) → G₃ :=
    fun p => ⟨u ^ p.1.val * v ^ p.2.val, mul_mem (pow_mem hu_mem _) (pow_mem hv_mem _)⟩
  have hg3Basis_bij : Function.Bijective g3Basis := by
    rw [Nat.bijective_iff_surjective_and_card]
    refine ⟨?_, by rw [show Nat.card G₃ = 9 from hcard3]; simp [Nat.card_eq_fintype_card]⟩
    -- Show `G₃ ≤ {u^r * v^s}`
    let K : Subgroup G := Subgroup.zpowers u ⊔ Subgroup.zpowers v
    have hK_le : K ≤ G₃ := sup_le (Subgroup.zpowers_le.mpr hu_mem) (Subgroup.zpowers_le.mpr hv_mem)
    have hG3_le_K : G₃ ≤ K := by
      change Subgroup.lowerCentralSeries (⊤ : Subgroup G) 2 ≤ K
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro h hh g _
      -- Since `h ∈ G₂ = zpowers c ⊔ G₃`, and `h' ↦ ⁅h', g⁆` is a hom on `G₂`
      let φg : G₂ →* G :=
        { toFun := fun a => ⁅a.1, g⁆
          map_one' := commutatorElement_one_left g
          map_mul' := fun a b => hcomm_mul_left a.1 a.2 b.1 b.2 g }
      have hmemK : ∀ a : G₂, a.1 ∈ Subgroup.zpowers c ⊔ G₃ → φg a ∈ K := by
        intro a ha
        -- Check on generators of `zpowers c ⊔ G₃`
        have hsub : Subgroup.zpowers c ⊔ G₃ ≤ (K.comap φg).map G₂.subtype := by
          refine sup_le ?_ ?_
          · rw [Subgroup.zpowers_le]
            refine ⟨⟨c, hc_mem⟩, ?_, rfl⟩
            change ⁅c, g⁆ ∈ K
            obtain ⟨⟨i, j⟩, hij⟩ := hqBasis_bij.2 (QuotientGroup.mk g)
            have hq : (QuotientGroup.mk (x ^ i.val * y ^ j.val) : G ⧸ G₂) = QuotientGroup.mk g := hij
            rw [QuotientGroup.eq] at hq
            have hg_eq : g = x ^ i.val * y ^ j.val * ((x ^ i.val * y ^ j.val)⁻¹ * g) := by group
            rw [hg_eq, hcomm_mul_right c hc_mem, hcomm_mul_right c hc_mem,
                hcomm_pow_right c hc_mem x, hcomm_pow_right c hc_mem y,
                hcomm_G2_G2 c hc_mem _ hq, mul_one]
            exact mul_mem (pow_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers u)) _)
              (pow_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers v)) _)
          · intro z hz
            refine ⟨⟨z, hG3_le_G2 hz⟩, ?_, rfl⟩
            change ⁅z, g⁆ ∈ K
            rw [hcomm_G3_left z hz g]
            exact one_mem K
        obtain ⟨b, hb, hba⟩ := hsub ha
        have : a = b := Subtype.ext hba.symm
        rw [this]
        exact hb
      exact hmemK ⟨h, hh⟩ (by rwa [hH_eq_G2])
    intro ⟨z, hz⟩
    have hzK : z ∈ K := hG3_le_K hz
    -- `Set.range (fun p => u^p.1.val * v^p.2.val)` is a subgroup containing `u` and `v`
    let R : Subgroup G :=
      { carrier := Set.range (fun p : ZMod 3 × ZMod 3 => u ^ p.1.val * v ^ p.2.val)
        one_mem' := ⟨(0, 0), by simp⟩
        mul_mem' := by
          rintro _ _ ⟨⟨r₁, s₁⟩, rfl⟩ ⟨⟨r₂, s₂⟩, rfl⟩
          refine ⟨(r₁ + r₂, s₁ + s₂), ?_⟩
          have hu_mod : ∀ n : ℕ, u ^ n = u ^ (n % 3) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 3]
            rw [pow_add, pow_mul, hG3_pow3 u hu_mem, one_pow, one_mul]
          have hv_mod : ∀ n : ℕ, v ^ n = v ^ (n % 3) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 3]
            rw [pow_add, pow_mul, hG3_pow3 v hv_mem, one_pow, one_mul]
          have hvr : v ^ s₁.val * u ^ r₂.val = u ^ r₂.val * v ^ s₁.val := by
            induction s₁.val with
            | zero => simp
            | succ m ih => rw [pow_succ, mul_assoc, hG3_cent v hv_mem, ← mul_assoc, ih, mul_assoc]
          calc
            u ^ (r₁ + r₂).val * v ^ (s₁ + s₂).val
                = u ^ ((r₁.val + r₂.val) % 3) * v ^ ((s₁.val + s₂.val) % 3) := by
                  rw [ZMod.val_add, ZMod.val_add]
            _ = u ^ (r₁.val + r₂.val) * v ^ (s₁.val + s₂.val) := by
                  rw [← hu_mod, ← hv_mod]
            _ = u ^ r₁.val * (u ^ r₂.val * v ^ s₁.val) * v ^ s₂.val := by
                  rw [pow_add, pow_add]; group
            _ = u ^ r₁.val * (v ^ s₁.val * u ^ r₂.val) * v ^ s₂.val := by rw [← hvr]
            _ = (u ^ r₁.val * v ^ s₁.val) * (u ^ r₂.val * v ^ s₂.val) := by group
        inv_mem' := by
          rintro _ ⟨⟨r, s⟩, rfl⟩
          refine ⟨(-r, -s), ?_⟩
          have hu_mod : ∀ n : ℕ, u ^ n = u ^ (n % 3) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 3]
            rw [pow_add, pow_mul, hG3_pow3 u hu_mem, one_pow, one_mul]
          have hv_mod : ∀ n : ℕ, v ^ n = v ^ (n % 3) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 3]
            rw [pow_add, pow_mul, hG3_pow3 v hv_mem, one_pow, one_mul]
          have hvr : v ^ (-s).val * u ^ r.val = u ^ r.val * v ^ (-s).val := by
            induction (-s).val with
            | zero => simp
            | succ m ih => rw [pow_succ, mul_assoc, hG3_cent v hv_mem, ← mul_assoc, ih, mul_assoc]
          apply eq_inv_of_mul_eq_one_left
          calc
            u ^ (-r).val * v ^ (-s).val * (u ^ r.val * v ^ s.val)
                = u ^ (-r).val * (v ^ (-s).val * u ^ r.val) * v ^ s.val := by group
            _ = u ^ (-r).val * (u ^ r.val * v ^ (-s).val) * v ^ s.val := by rw [hvr]
            _ = u ^ ((-r).val + r.val) * v ^ ((-s).val + s.val) := by rw [pow_add, pow_add]; group
            _ = u ^ (((-r).val + r.val) % 3) * v ^ (((-s).val + s.val) % 3) := by
                  rw [hu_mod, hv_mod]
            _ = u ^ (-r + r).val * v ^ (-s + s).val := by rw [ZMod.val_add, ZMod.val_add]
            _ = 1 := by simp }
    have hK_le_R : K ≤ R := by
      refine sup_le ?_ ?_
      · rw [Subgroup.zpowers_le]; exact ⟨(1, 0), by simp [val_one_zmod3]⟩
      · rw [Subgroup.zpowers_le]; exact ⟨(0, 1), by simp [val_one_zmod3]⟩
    obtain ⟨p, hp⟩ := hK_le_R hzK
    exact ⟨p, Subtype.ext hp⟩
  -- Express `x^3` and `y^3` in the `(u, v)` basis of `G₃`
  obtain ⟨⟨a₁, a₂⟩, ha_eq⟩ := hg3Basis_bij.2 ⟨x ^ 3, hcube_mem x⟩
  obtain ⟨⟨b₁, b₂⟩, hb_eq⟩ := hg3Basis_bij.2 ⟨y ^ 3, hcube_mem y⟩
  have hx3_eq : x ^ 3 = u ^ a₁.val * v ^ a₂.val := (congrArg Subtype.val ha_eq).symm
  have hy3_eq : y ^ 3 = u ^ b₁.val * v ^ b₂.val := (congrArg Subtype.val hb_eq).symm
  -- Compute `(x^i * y^j)^3` in the `(u, v)` basis
  have hxy_cube_coord : ∀ p : ZMod 3 × ZMod 3,
      f (qBasis p) = g3Basis (a₁ * p.1 + b₁ * p.2 - p.1 ^ 2 * p.2, a₂ * p.1 + b₂ * p.2 + p.1 * p.2 ^ 2) := by
    rintro ⟨i, j⟩
    apply Subtype.ext
    change (f (QuotientGroup.mk (x ^ i.val * y ^ j.val)) : G) =
      u ^ (a₁ * i + b₁ * j - i ^ 2 * j).val * v ^ (a₂ * i + b₂ * j + i * j ^ 2).val
    rw [hf_eq]
    have hmc := mul_cube_class3 (x ^ i.val) (y ^ j.val)
      (hG2_pow3 _ (hcomm_mem_G2 _ _))
      (hG3_pow3 _ (hcomm_mem_G3 _ (hcomm_mem_G2 _ _) _))
      (hG3_pow3 _ (hcomm_mem_G3 _ (hcomm_mem_G2 _ _) _))
      (hG3_cent _ (hcomm_mem_G3 _ (hcomm_mem_G2 _ _) _))
      (hG3_cent _ (hcomm_mem_G3 _ (hcomm_mem_G2 _ _) _))
    rw [hmc]
    have htr1 : ⁅⁅x ^ i.val, y ^ j.val⁆, x ^ i.val⁆ = u ^ (i.val * j.val * i.val) := by
      rw [hcomm_pow_right _ (hcomm_mem_G2 _ _), htriple_pow_right, htriple_pow_left,
          ← pow_mul, ← pow_mul]
      congr 1; ring
    have htr2 : ⁅⁅x ^ i.val, y ^ j.val⁆, y ^ j.val⁆ = v ^ (i.val * j.val * j.val) := by
      rw [hcomm_pow_right _ (hcomm_mem_G2 _ _), htriple_pow_right, htriple_pow_left,
          ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [htr1, htr2, ← pow_mul x, mul_comm i.val 3, pow_mul x,
        ← pow_mul y, mul_comm j.val 3, pow_mul y, hx3_eq, hy3_eq]
    have huv_comm : ∀ m n : ℕ, v ^ m * u ^ n = u ^ n * v ^ m := fun m n => by
      induction m with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, hG3_cent v hv_mem, ← mul_assoc, ih, mul_assoc]
    have hpow_uv : ∀ r s k : ℕ, (u ^ r * v ^ s) ^ k = u ^ (r * k) * v ^ (s * k) := fun r s k => by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, mul_assoc (u ^ (r * m)), ← mul_assoc (v ^ (s * m)), huv_comm,
            mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, mul_add, mul_add, mul_one, mul_one]
    rw [hpow_uv, hpow_uv, ← pow_mul]
    have hcomb : u ^ (a₁.val * i.val) * v ^ (a₂.val * i.val) *
        (u ^ (b₁.val * j.val) * v ^ (b₂.val * j.val)) *
        u ^ (i.val * j.val * i.val * 2) * v ^ (i.val * j.val * j.val) =
        u ^ (a₁.val * i.val + b₁.val * j.val + 2 * i.val * i.val * j.val) *
        v ^ (a₂.val * i.val + b₂.val * j.val + i.val * j.val * j.val) := by
      calc
        u ^ (a₁.val * i.val) * v ^ (a₂.val * i.val) *
            (u ^ (b₁.val * j.val) * v ^ (b₂.val * j.val)) *
            u ^ (i.val * j.val * i.val * 2) * v ^ (i.val * j.val * j.val)
            = u ^ (a₁.val * i.val) * (v ^ (a₂.val * i.val) * u ^ (b₁.val * j.val)) *
              (v ^ (b₂.val * j.val) * u ^ (i.val * j.val * i.val * 2)) * v ^ (i.val * j.val * j.val) := by group
        _ = u ^ (a₁.val * i.val) * (u ^ (b₁.val * j.val) * v ^ (a₂.val * i.val)) *
              (u ^ (i.val * j.val * i.val * 2) * v ^ (b₂.val * j.val)) * v ^ (i.val * j.val * j.val) := by
              rw [huv_comm, huv_comm]
        _ = u ^ (a₁.val * i.val) * u ^ (b₁.val * j.val) *
              (v ^ (a₂.val * i.val) * u ^ (i.val * j.val * i.val * 2)) *
              v ^ (b₂.val * j.val) * v ^ (i.val * j.val * j.val) := by group
        _ = u ^ (a₁.val * i.val) * u ^ (b₁.val * j.val) *
              (u ^ (i.val * j.val * i.val * 2) * v ^ (a₂.val * i.val)) *
              v ^ (b₂.val * j.val) * v ^ (i.val * j.val * j.val) := by rw [huv_comm]
        _ = u ^ (a₁.val * i.val + b₁.val * j.val + 2 * i.val * i.val * j.val) *
              v ^ (a₂.val * i.val + b₂.val * j.val + i.val * j.val * j.val) := by
              rw [show i.val * j.val * i.val * 2 = 2 * i.val * i.val * j.val by ring]
              simp only [pow_add]; group
    rw [hcomb]
    have hu_mod : ∀ n : ℕ, u ^ n = u ^ (n % 3) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n 3]
      rw [pow_add, pow_mul, hG3_pow3 u hu_mem, one_pow, one_mul]
    have hv_mod : ∀ n : ℕ, v ^ n = v ^ (n % 3) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n 3]
      rw [pow_add, pow_mul, hG3_pow3 v hv_mem, one_pow, one_mul]
    have he1 : (a₁ * i + b₁ * j - i ^ 2 * j).val =
        (a₁.val * i.val + b₁.val * j.val + 2 * i.val * i.val * j.val) % 3 := by
      rw [← zmod3_val_cast_eq]
      congr 1
      push_cast
      simp only [ZMod.natCast_zmod_val]
      have h3 : (3 : ZMod 3) = 0 := rfl
      linear_combination -(i ^ 2 * j) * h3
    have he2 : (a₂ * i + b₂ * j + i * j ^ 2).val =
        (a₂.val * i.val + b₂.val * j.val + i.val * j.val * j.val) % 3 := by
      rw [← zmod3_val_cast_eq]
      congr 1
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    rw [he1, he2, ← hu_mod, ← hv_mod]
  -- Deduce that the polynomial map is bijective, hence `(a₁, a₂, b₁, b₂)` is one of the 3 matrices
  have hpoly_bij : Function.Bijective (fun p : ZMod 3 × ZMod 3 =>
      (a₁ * p.1 + b₁ * p.2 - p.1 ^ 2 * p.2, a₂ * p.1 + b₂ * p.2 + p.1 * p.2 ^ 2)) := by
    let F := fun p : ZMod 3 × ZMod 3 =>
      (a₁ * p.1 + b₁ * p.2 - p.1 ^ 2 * p.2, a₂ * p.1 + b₂ * p.2 + p.1 * p.2 ^ 2)
    have hcomp : g3Basis ∘ F = f ∘ qBasis := funext fun p => (hxy_cube_coord p).symm
    have hcomp_bij : Function.Bijective (g3Basis ∘ F) := by
      rw [hcomp]; exact hf_bij.comp hqBasis_bij
    exact ⟨fun p q h => hcomp_bij.1 (congrArg g3Basis h),
      fun q => by obtain ⟨p, hp⟩ := hcomp_bij.2 (g3Basis q); exact ⟨p, hg3Basis_bij.1 hp⟩⟩
  have hcases := good_matrix_cases a₁ a₂ b₁ b₂ hpoly_bij
  -- Now normalize `(x, y)` to a canonical triple `(x', y', c')` satisfying the presentation relations
  -- and whose `qBasis'` and `g3Basis'` are injective (hence `homOfTriple` is injective)
  have hcanonical : ∃ (x' y' : G),
      let c' := ⁅x', y'⁆
      let u' := ⁅c', x'⁆
      let v' := ⁅c', y'⁆
      x' ^ 3 = v' ∧ y' ^ 3 = u' ^ 2 ∧
      c' ∉ G₃ ∧
      (∀ p : ZMod 3 × ZMod 3, (QuotientGroup.mk (x' ^ p.1.val * y' ^ p.2.val) : G ⧸ G₂) = 1 → p = (0, 0)) ∧
      (∀ p : ZMod 3 × ZMod 3, u' ^ p.1.val * v' ^ p.2.val = 1 → p = (0, 0)) := by
    have hq_ker : ∀ p : ZMod 3 × ZMod 3, qBasis p = 1 → p = (0, 0) := by
      intro p hp
      apply hqBasis_bij.1
      simpa [qBasis] using hp
    have hg3_ker : ∀ p : ZMod 3 × ZMod 3, u ^ p.1.val * v ^ p.2.val = 1 → p = (0, 0) := by
      intro p hp
      apply hg3Basis_bij.1
      apply Subtype.ext
      simpa [g3Basis] using hp
    have hxy3 : (x * y) ^ 3 = x ^ 3 * y ^ 3 * u ^ 2 * v :=
      mul_cube_class3 x y (hG2_pow3 c hc_mem) (hG3_pow3 u hu_mem) (hG3_pow3 v hv_mem)
        (hG3_cent u hu_mem) (hG3_cent v hv_mem)
    rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · -- Case (0, 1, 2, 0): already canonical!
      refine ⟨x, y, ?_, ?_, hc_not_G3, hq_ker, hg3_ker⟩
      · simpa [val_one_zmod3] using hx3_eq
      · simpa [val_two_zmod3] using hy3_eq
    · -- Case (1, 1, 2, 1): x' = x, y' = x * y
      have hc' : ⁅x, x * y⁆ = u⁻¹ * c := by
        have h1 : ⁅x, x * y⁆ = x * c * x⁻¹ := by simp only [c, commutatorElement_def]; group
        have hcx' : c * x = x * c * u := hcomm_swap c hc_mem x
        rw [h1]
        calc
          x * c * x⁻¹ = (x * c * u) * u⁻¹ * x⁻¹ := by group
          _ = (c * x) * u⁻¹ * x⁻¹ := by rw [← hcx']
          _ = c * (x * u⁻¹) * x⁻¹ := by group
          _ = c * (u⁻¹ * x) * x⁻¹ := by
                have huinv : x * u⁻¹ = u⁻¹ * x := by
                  rw [inv_eq_sq_of_cube (hG3_pow3 u hu_mem), pow_two, ← mul_assoc,
                      ← hG3_cent u hu_mem, mul_assoc, ← hG3_cent u hu_mem, ← mul_assoc]
                rw [huinv]
          _ = c * u⁻¹ := by group
          _ = u⁻¹ * c := by
                rw [inv_eq_sq_of_cube (hG3_pow3 u hu_mem), pow_two, ← mul_assoc,
                    ← hG3_cent u hu_mem, mul_assoc, ← hG3_cent u hu_mem, ← mul_assoc]
      have hu' : ⁅⁅x, x * y⁆, x⁆ = u := by
        rw [hc', hcomm_mul_left _ (hG3_le_G2 (inv_mem hu_mem)) c hc_mem,
            hcomm_G3_left _ (inv_mem hu_mem), one_mul]
      have hv' : ⁅⁅x, x * y⁆, x * y⁆ = u * v := by
        rw [hc', hcomm_mul_left _ (hG3_le_G2 (inv_mem hu_mem)) c hc_mem,
            hcomm_G3_left _ (inv_mem hu_mem), one_mul, hcomm_mul_right c hc_mem]
      refine ⟨x, x * y, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hv']; simpa [val_one_zmod3] using hx3_eq
      · rw [hu', hxy3]
        simp only [val_one_zmod3, val_two_zmod3, pow_one] at hx3_eq hy3_eq
        rw [hx3_eq, hy3_eq]
        have hu3 := hG3_pow3 u hu_mem
        have hv3 := hG3_pow3 v hv_mem
        have huv := hG3_cent v hv_mem u
        have huv2 : v * u ^ 2 = u ^ 2 * v := by rw [pow_two, ← mul_assoc, huv, mul_assoc, huv, ← mul_assoc]
        calc
          u * v * (u ^ 2 * v) * u ^ 2 * v
              = u * (v * u ^ 2) * (v * u ^ 2) * v := by group
          _ = u * (u ^ 2 * v) * (u ^ 2 * v) * v := by rw [huv2]
          _ = u ^ 3 * (v * u ^ 2) * v ^ 2 := by
                rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add u 1 2, pow_one, pow_two v]; group
          _ = 1 * (u ^ 2 * v) * v ^ 2 := by rw [hu3, huv2]
          _ = u ^ 2 * v ^ 3 := by rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add v 1 2, pow_one]; group
          _ = u ^ 2 := by rw [hv3, mul_one]
      · rw [hc']
        intro hmem
        have : c = u * (u⁻¹ * c) := by group
        rw [this] at hc_not_G3
        exact hc_not_G3 (mul_mem hu_mem hmem)
      · rintro ⟨i, j⟩ hq
        have hmk : (QuotientGroup.mk (x ^ i.val * (x * y) ^ j.val) : G ⧸ G₂) =
            qBasis (i + j, j) := by
          simp only [qBasis, QuotientGroup.mk_mul, QuotientGroup.mk_pow]
          have hpow_xy : ∀ n : ℕ, (QuotientGroup.mk x * QuotientGroup.mk y : G ⧸ G₂) ^ n =
              (QuotientGroup.mk x : G ⧸ G₂) ^ n * (QuotientGroup.mk y : G ⧸ G₂) ^ n := fun n =>
            (Commute.mul_pow (hQ2_comm _ _) n)
          rw [hpow_xy, ← mul_assoc, ← pow_add]
          congr 1
          have hmod : ∀ n : ℕ, (QuotientGroup.mk x : G ⧸ G₂) ^ n = (QuotientGroup.mk x : G ⧸ G₂) ^ (n % 3) :=
            fun n => by
              conv_lhs => rw [← Nat.div_add_mod n 3]
              rw [pow_add, pow_mul, hQ2_pow3, one_pow, one_mul]
          rw [hmod, ← ZMod.val_add]
        rw [hmk] at hq
        have h0 := hq_ker (i + j, j) hq
        have hj : j = 0 := congrArg Prod.snd h0
        have hi : i + j = 0 := congrArg Prod.fst h0
        rw [hj, add_zero] at hi
        exact Prod.ext hi hj
      · rintro ⟨r, s⟩ h1
        rw [hu', hv'] at h1
        have hpow_uv : ∀ n : ℕ, (u * v) ^ n = u ^ n * v ^ n := fun n =>
          Commute.mul_pow (hG3_cent u hu_mem v) n
        rw [hpow_uv, ← mul_assoc, ← pow_add] at h1
        have hu_mod : ∀ n : ℕ, u ^ n = u ^ (n % 3) := fun n => by
          conv_lhs => rw [← Nat.div_add_mod n 3]
          rw [pow_add, pow_mul, hG3_pow3 u hu_mem, one_pow, one_mul]
        rw [hu_mod, ← ZMod.val_add] at h1
        have h0 := hg3_ker (r + s, s) h1
        have hs : s = 0 := congrArg Prod.snd h0
        have hr : r + s = 0 := congrArg Prod.fst h0
        rw [hs, add_zero] at hr
        exact Prod.ext hr hs
    · -- Case (2, 1, 2, 2): x' = x * y, y' = y
      have hc' : ⁅x * y, y⁆ = c := by simp only [c, commutatorElement_def]; group
      have hu' : ⁅⁅x * y, y⁆, x * y⁆ = u * v := by
        rw [hc', hcomm_mul_right c hc_mem]
      have hv' : ⁅⁅x * y, y⁆, y⁆ = v := by rw [hc']
      refine ⟨x * y, y, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hv', hxy3]
        simp only [val_one_zmod3, val_two_zmod3, pow_one] at hx3_eq hy3_eq
        rw [hx3_eq, hy3_eq]
        have hu3 := hG3_pow3 u hu_mem
        have hv3 := hG3_pow3 v hv_mem
        have huv := hG3_cent v hv_mem u
        have huv2 : v * u ^ 2 = u ^ 2 * v := by rw [pow_two, ← mul_assoc, huv, mul_assoc, huv, ← mul_assoc]
        have hv2u2 : v ^ 2 * u ^ 2 = u ^ 2 * v ^ 2 := by
          rw [pow_two, mul_assoc, huv2, ← mul_assoc, huv2, mul_assoc]
        calc
          u ^ 2 * v * (u ^ 2 * v ^ 2) * u ^ 2 * v
              = u ^ 2 * (v * u ^ 2) * (v ^ 2 * u ^ 2) * v := by group
          _ = u ^ 2 * (u ^ 2 * v) * (u ^ 2 * v ^ 2) * v := by rw [huv2, hv2u2]
          _ = u ^ 4 * (v * u ^ 2) * v ^ 3 := by
                rw [show (4 : ℕ) = 2 + 2 by rfl, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_add, pow_one]; group
          _ = u ^ 4 * (u ^ 2 * v) * 1 := by rw [huv2, hv3]
          _ = u ^ 6 * v := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add]; group
          _ = v := by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hu3, one_pow, one_mul]
      · rw [hu']
        simp only [val_one_zmod3, val_two_zmod3, pow_one] at hy3_eq
        rw [hy3_eq]
        exact (Commute.mul_pow (hG3_cent u hu_mem v) 2).symm
      · rw [hc']; exact hc_not_G3
      · rintro ⟨i, j⟩ hq
        have hmk : (QuotientGroup.mk ((x * y) ^ i.val * y ^ j.val) : G ⧸ G₂) =
            qBasis (i, i + j) := by
          simp only [qBasis, QuotientGroup.mk_mul, QuotientGroup.mk_pow]
          have hpow_xy : ∀ n : ℕ, (QuotientGroup.mk x * QuotientGroup.mk y : G ⧸ G₂) ^ n =
              (QuotientGroup.mk x : G ⧸ G₂) ^ n * (QuotientGroup.mk y : G ⧸ G₂) ^ n := fun n =>
            (Commute.mul_pow (hQ2_comm _ _) n)
          rw [hpow_xy, mul_assoc, ← pow_add]
          congr 1
          have hmod : ∀ n : ℕ, (QuotientGroup.mk y : G ⧸ G₂) ^ n = (QuotientGroup.mk y : G ⧸ G₂) ^ (n % 3) :=
            fun n => by
              conv_lhs => rw [← Nat.div_add_mod n 3]
              rw [pow_add, pow_mul, hQ2_pow3, one_pow, one_mul]
          rw [hmod, ← ZMod.val_add]
        rw [hmk] at hq
        have h0 := hq_ker (i, i + j) hq
        have hi : i = 0 := congrArg Prod.fst h0
        have hj : i + j = 0 := congrArg Prod.snd h0
        rw [hi, zero_add] at hj
        exact Prod.ext hi hj
      · rintro ⟨r, s⟩ h1
        rw [hu', hv'] at h1
        have hpow_uv : ∀ n : ℕ, (u * v) ^ n = u ^ n * v ^ n := fun n =>
          Commute.mul_pow (hG3_cent u hu_mem v) n
        rw [hpow_uv, mul_assoc, ← pow_add] at h1
        have hv_mod : ∀ n : ℕ, v ^ n = v ^ (n % 3) := fun n => by
          conv_lhs => rw [← Nat.div_add_mod n 3]
          rw [pow_add, pow_mul, hG3_pow3 v hv_mem, one_pow, one_mul]
        rw [hv_mod, ← ZMod.val_add] at h1
        have h0 := hg3_ker (r, r + s) h1
        have hr : r = 0 := congrArg Prod.fst h0
        have hs : r + s = 0 := congrArg Prod.snd h0
        rw [hr, zero_add] at hs
        exact Prod.ext hr hs
  -- Build the isomorphism `M ≃* G` from the normalized `(x', y')`
  obtain ⟨x', y', hx'3, hy'3, hc'_not_G3, hq'_ker, hg3'_ker⟩ := hcanonical
  set c' : G := ⁅x', y'⁆
  set u' : G := ⁅c', x'⁆
  set v' : G := ⁅c', y'⁆
  have hc'_mem : c' ∈ G₂ := hcomm_mem_G2 x' y'
  have hu'_mem : u' ∈ G₃ := hcomm_mem_G3 c' hc'_mem x'
  have hv'_mem : v' ∈ G₃ := hcomm_mem_G3 c' hc'_mem y'
  have hu'_eq_y6 : u' = y' ^ 6 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hy'3, ← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by rfl,
        pow_add, hG3_pow3 u' hu'_mem, one_mul, pow_one]
  have hcx' : c' * x' = x' * y' ^ 6 * c' := by
    calc
      c' * x' = x' * c' * u' := hcomm_swap c' hc'_mem x'
      _ = x' * (c' * u') := by group
      _ = x' * (u' * c') := by rw [← hG3_cent u' hu'_mem c']
      _ = x' * y' ^ 6 * c' := by rw [hu'_eq_y6]; group
  have hcy' : c' * y' = x' ^ 3 * y' * c' := by
    calc
      c' * y' = y' * c' * v' := hcomm_swap c' hc'_mem y'
      _ = v' * (y' * c') := (hG3_cent v' hv'_mem _).symm
      _ = x' ^ 3 * y' * c' := by rw [← hx'3]; group
  have hyx' : y' * x' = x' ^ 7 * y' ^ 4 * c' ^ 2 := by
    have h1 : y' * x' = c'⁻¹ * x' * y' := by
      simp only [c', commutatorElement_def]; group
    have hc'2x : c' ^ 2 * x' = x' * y' ^ 3 * c' ^ 2 := by
      calc
        c' ^ 2 * x' = c' * (c' * x') := by rw [pow_two, mul_assoc]
        _ = c' * (x' * y' ^ 6 * c') := by rw [hcx']
        _ = (c' * x') * y' ^ 6 * c' := by group
        _ = (x' * y' ^ 6 * c') * y' ^ 6 * c' := by rw [hcx']
        _ = x' * y' ^ 6 * (c' * y' ^ 6) * c' := by group
        _ = x' * y' ^ 6 * (y' ^ 6 * c') * c' := by
              rw [← hu'_eq_y6, ← hG3_cent u' hu'_mem c']
        _ = x' * y' ^ 12 * c' ^ 2 := by
              rw [show (12 : ℕ) = 6 + 6 by rfl, pow_add, pow_two]; group
        _ = x' * y' ^ 3 * c' ^ 2 := by
              rw [show (12 : ℕ) = 9 + 3 by rfl, pow_add, hpow9 y', one_mul]
    have hc'2y : c' ^ 2 * y' = x' ^ 6 * y' * c' ^ 2 := by
      calc
        c' ^ 2 * y' = c' * (c' * y') := by rw [pow_two, mul_assoc]
        _ = c' * (x' ^ 3 * y' * c') := by rw [hcy']
        _ = (c' * x' ^ 3) * y' * c' := by group
        _ = (x' ^ 3 * c') * y' * c' := by rw [← hcube_cent x' c']
        _ = x' ^ 3 * (c' * y') * c' := by group
        _ = x' ^ 3 * (x' ^ 3 * y' * c') * c' := by rw [hcy']
        _ = x' ^ 6 * y' * c' ^ 2 := by rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, pow_two]; group
    rw [h1, inv_eq_sq_of_cube (hG2_pow3 c' hc'_mem)]
    calc
      c' ^ 2 * x' * y' = (x' * y' ^ 3 * c' ^ 2) * y' := by rw [hc'2x]
      _ = x' * y' ^ 3 * (c' ^ 2 * y') := by group
      _ = x' * y' ^ 3 * (x' ^ 6 * y' * c' ^ 2) := by rw [hc'2y]
      _ = x' * (y' ^ 3 * x' ^ 6) * y' * c' ^ 2 := by group
      _ = x' * (x' ^ 6 * y' ^ 3) * y' * c' ^ 2 := by rw [hcube_cent y' (x' ^ 6)]
      _ = x' ^ 7 * y' ^ 4 * c' ^ 2 := by
            rw [show (7 : ℕ) = 1 + 6 by rfl, show (4 : ℕ) = 3 + 1 by rfl,
                pow_add, pow_add, pow_one, pow_one]; group
  let φ : M →* G := homOfTriple x' y' c' (hpow9 x') (hpow9 y') (hG2_pow3 c' hc'_mem)
    (hcube_cent x') (hcube_cent y') hcx' hcy' hyx'
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨a, b, k⟩ hm
    rw [Subgroup.mem_bot]
    have hval : x' ^ a.val * y' ^ b.val * c' ^ k.val = 1 := hm
    -- Step 1: project to `G ⧸ G₂` to show `3 ∣ a.val` and `3 ∣ b.val`
    have hq1 : (QuotientGroup.mk (x' ^ (mod3 a).val * y' ^ (mod3 b).val) : G ⧸ G₂) = 1 := by
      have hmk := congrArg (QuotientGroup.mk : G → G ⧸ G₂) hval
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_one] at hmk
      have hc1 : (QuotientGroup.mk c' : G ⧸ G₂) = 1 := (QuotientGroup.eq_one_iff c').mpr hc'_mem
      rw [hc1, one_pow, mul_one] at hmk
      have hmodx : (QuotientGroup.mk x' : G ⧸ G₂) ^ a.val =
          (QuotientGroup.mk x' : G ⧸ G₂) ^ (mod3 a).val := by
        have h1 : ∀ n : ℕ, (QuotientGroup.mk x' : G ⧸ G₂) ^ n = (QuotientGroup.mk x' : G ⧸ G₂) ^ (n % 3) :=
          fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 3]
            rw [pow_add, pow_mul, hQ2_pow3, one_pow, one_mul]
        rw [h1 a.val, mod3_val]
      have hmody : (QuotientGroup.mk y' : G ⧸ G₂) ^ b.val =
          (QuotientGroup.mk y' : G ⧸ G₂) ^ (mod3 b).val := by
        have h1 : ∀ n : ℕ, (QuotientGroup.mk y' : G ⧸ G₂) ^ n = (QuotientGroup.mk y' : G ⧸ G₂) ^ (n % 3) :=
          fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 3]
            rw [pow_add, pow_mul, hQ2_pow3, one_pow, one_mul]
        rw [h1 b.val, mod3_val]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow]
      rwa [← hmodx, ← hmody]
    have hab0 := hq'_ker (mod3 a, mod3 b) hq1
    have ha0 : mod3 a = 0 := congrArg Prod.fst hab0
    have hb0 : mod3 b = 0 := congrArg Prod.snd hab0
    obtain ⟨r, hr⟩ := eq_lift3_of_mod3_eq_zero a ha0
    obtain ⟨s, hs⟩ := eq_lift3_of_mod3_eq_zero b hb0
    have ha_val : a.val = 3 * r.val := by rw [hr]; exact lift3_val r
    have hb_val : b.val = 3 * s.val := by rw [hs]; exact lift3_val s
    -- Step 2: show `k = 0` since `x'^(3r), y'^(3s) ∈ G₃` and `c' ∉ G₃`
    have hck_mem : c' ^ k.val ∈ G₃ := by
      have h1 : c' ^ k.val = (x' ^ (3 * r.val) * y' ^ (3 * s.val))⁻¹ := by
        rw [ha_val, hb_val] at hval
        exact eq_inv_of_mul_eq_one_right hval
      rw [h1]
      exact inv_mem (mul_mem (by rw [pow_mul]; exact pow_mem (hcube_mem x') _)
        (by rw [pow_mul]; exact pow_mem (hcube_mem y') _))
    have hk0 : k = 0 := by
      have hlt : k.val < 3 := k.val_lt
      interval_cases hk : k.val
      · exact ZMod.val_injective 3 (by simpa using hk)
      · rw [pow_one] at hck_mem
        exact absurd hck_mem hc'_not_G3
      · exfalso
        have : c' = (c' ^ 2) ^ 2 := by
          rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by rfl, pow_add, hG2_pow3 c' hc'_mem, one_mul, pow_one]
        rw [this] at hc'_not_G3
        exact hc'_not_G3 (pow_mem hck_mem 2)
    -- Step 3: show `r = 0` and `s = 0` from `x'^(3r) * y'^(3s) = 1`
    rw [ha_val, hb_val, hk0, ZMod.val_zero, pow_zero, mul_one, pow_mul, pow_mul, hx'3, hy'3,
        ← pow_mul] at hval
    have huv_eq : u' ^ (2 * s).val * v' ^ r.val = 1 := by
      have hu_mod : ∀ n : ℕ, u' ^ n = u' ^ (n % 3) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n 3]
        rw [pow_add, pow_mul, hG3_pow3 u' hu'_mem, one_pow, one_mul]
      have h2s : (2 * s).val = (2 * s.val) % 3 := two_mul_val_zmod3 s
      have hvr : v' ^ r.val * u' ^ (2 * s.val) = u' ^ (2 * s.val) * v' ^ r.val := by
        induction r.val with
        | zero => simp
        | succ m ih => rw [pow_succ, mul_assoc, hG3_cent v' hv'_mem, ← mul_assoc, ih, mul_assoc]
      rw [h2s, ← hu_mod, ← hvr]
      exact hval
    have hrs0 := hg3'_ker (2 * s, r) huv_eq
    have hr0 : r = 0 := congrArg Prod.snd hrs0
    have hs0 : s = 0 := eq_zero_of_two_mul_zmod3 (congrArg Prod.fst hrs0)
    apply M.ext
    · change a = 0; rw [hr, hr0, lift3_zero]
    · change b = 0; rw [hs, hs0, lift3_zero]
    · exact hk0
  have hφ_bij : Function.Bijective φ :=
    (Nat.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [card_M, hcardG]⟩
  exact ⟨MulEquiv.ofBijective φ hφ_bij⟩

end OMA.P_mo_211598

theorem OMA.solution : type_of% @OMA.S_mo_211598.main := by
  refine ⟨⟨OMA.P_mo_211598.M, inferInstance, OMA.P_mo_211598.M_satisfies⟩, ?_⟩
  intro G₁ G₂ _ _ h₁ h₂
  obtain ⟨e₁⟩ := OMA.P_mo_211598.exists_mulEquiv_of_satisfies h₁
  obtain ⟨e₂⟩ := OMA.P_mo_211598.exists_mulEquiv_of_satisfies h₂
  exact ⟨e₁.symm.trans e₂⟩

