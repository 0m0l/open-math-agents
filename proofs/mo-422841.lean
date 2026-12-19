import OMAStatements.S_mo_422841
import Mathlib

/-!
# Counterexample to MathOverflow 422841

We construct an explicit finite group `ExG` of order `96`, `p = 2`, `K2 = AlgebraicClosure (ZMod 2)`,
a block `b = t + t^2` of `K2[ExG]`, a maximal `(ExG, b)`-Brauer pair `(P, eω)` of order `16`,
a normal `2`-subgroup `Q ◁ ExG` of order `4` (hence `N_P(Q) = P`, so `Q` is fully `F`-normalized)
with `e_Q = b`, and a subgroup `R ≤ N_P(Q)` of order `2` with `e_{QR} = eω`.
An element `x ∈ N_{ExG}(Q, e_Q)` centralizes `R` (`x ∈ C_H(R)`) while inverting `t`, so
`conjAlg K2 x eω = eω2 ≠ eω`. Hence `e_{QR}` is not central in `K2[C_H(R)]`.
-/

noncomputable section

namespace OMA.P_mo_422841

open OMA.S_mo_422841
open scoped BigOperators

/-! ### Base field `K2 = AlgebraicClosure (ZMod 2)` and primitive cube root `ω` -/

abbrev K2 : Type := AlgebraicClosure (ZMod 2)

lemma two_eq_zero : (2 : K2) = 0 := by
  have h : (algebraMap (ZMod 2) K2) 2 = 2 := map_ofNat _ 2
  rw [← h]
  have h0 : (2 : ZMod 2) = 0 := by decide
  rw [h0, map_zero]

instance : CharP K2 2 := by
  refine ⟨fun n => ?_⟩
  have hinj : Function.Injective (algebraMap (ZMod 2) K2) := RingHom.injective _
  rw [← map_natCast (algebraMap (ZMod 2) K2) n, ← map_zero (algebraMap (ZMod 2) K2),
    hinj.eq_iff]
  exact ZMod.natCast_eq_zero_iff n 2

lemma exists_omega : ∃ ω : K2, ω ^ 2 + ω + 1 = 0 := by
  let p : Polynomial K2 := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : p.degree ≠ 0 := by
    intro h0
    have hlt : p.degree < (2 : ℕ) := by
      rw [h0]
      exact WithBot.coe_lt_coe.mpr (by decide)
    have hc : p.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt hlt
    have hc1 : p.coeff 2 = 1 := by
      dsimp [p]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one]
      norm_num
    rw [hc1] at hc
    exact one_ne_zero hc
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨ω, ?_⟩
  simpa [p, Polynomial.IsRoot] using hω

lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide

lemma zmod3_eq (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma zmod4_eq (z : ZMod 4) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-! ### Auxiliary finite groups `S3`, `G12`, and `ExG` (order 96) -/

def epsZ (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

lemma epsZ_zero : epsZ 0 = 1 := rfl

lemma epsZ_one : epsZ 1 = -1 := by decide

lemma epsZ_add (u v : ZMod 2) : epsZ (u + v) = epsZ u * epsZ v := by
  fin_cases u <;> fin_cases v <;> decide

lemma epsZ_sq (u : ZMod 2) : epsZ u * epsZ u = 1 := by
  fin_cases u <;> decide

def delta2 (z : ZMod 2) : ZMod 4 := if z = 0 then 0 else 2

def ind4 (z : ZMod 2) : ZMod 4 := if z = 0 then 0 else 1

lemma delta2_mul_ind4_add (s u v : ZMod 2) :
    delta2 s * ind4 (u + v) = delta2 s * ind4 u + delta2 s * ind4 v := by
  fin_cases s <;> fin_cases u <;> fin_cases v <;> decide

lemma epsZ_mul_delta2 (x s u : ZMod 2) :
    (epsZ x : ZMod 4) * (delta2 s * ind4 u) = delta2 s * ind4 u := by
  fin_cases x <;> fin_cases s <;> fin_cases u <;> decide

lemma delta2_add (u v : ZMod 2) : delta2 (u + v) = delta2 u + delta2 v := by
  fin_cases u <;> fin_cases v <;> decide

@[simp] lemma delta2_mul_ind4_add_self (s b : ZMod 2) :
    delta2 s * ind4 b + delta2 s * ind4 b = 0 := by
  rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

structure S3 where
  c : ZMod 3
  u : ZMod 2
  deriving DecidableEq

lemma S3.ext {g1 g2 : S3} (hc : g1.c = g2.c) (hu : g1.u = g2.u) : g1 = g2 := by
  rcases g1 with ⟨c1, u1⟩; rcases g2 with ⟨c2, u2⟩
  dsimp only at hc hu; rw [hc, hu]

lemma S3.ext_iff (g1 g2 : S3) : g1 = g2 ↔ g1.c = g2.c ∧ g1.u = g2.u :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨hc, hu⟩ => S3.ext hc hu⟩

def S3.equiv : S3 ≃ ZMod 3 × ZMod 2 where
  toFun g := (g.c, g.u)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl

instance : Fintype S3 := Fintype.ofEquiv (ZMod 3 × ZMod 2) S3.equiv.symm

instance : Group S3 where
  one := ⟨0, 0⟩
  mul g1 g2 := ⟨g1.c + (epsZ g1.u : ZMod 3) * g2.c, g1.u + g2.u⟩
  inv g := ⟨-((epsZ g.u : ZMod 3) * g.c), g.u⟩
  mul_assoc g1 g2 g3 := by
    apply S3.ext
    · change (g1.c + (epsZ g1.u : ZMod 3) * g2.c) +
        (epsZ (g1.u + g2.u) : ZMod 3) * g3.c =
        g1.c + (epsZ g1.u : ZMod 3) * (g2.c + (epsZ g2.u : ZMod 3) * g3.c)
      rw [epsZ_add, Int.cast_mul]; ring
    · exact add_assoc _ _ _
  one_mul g := by
    apply S3.ext
    · change 0 + (epsZ 0 : ZMod 3) * g.c = g.c
      simp [epsZ_zero]
    · exact zero_add _
  mul_one g := by
    apply S3.ext
    · change g.c + (epsZ g.u : ZMod 3) * 0 = g.c
      ring
    · exact add_zero _
  inv_mul_cancel g := by
    apply S3.ext
    · change -((epsZ g.u : ZMod 3) * g.c) + (epsZ g.u : ZMod 3) * g.c = 0
      ring
    · change g.u + g.u = 0
      exact zmod2_add_self g.u

@[simp] lemma S3.one_c : (1 : S3).c = 0 := rfl
@[simp] lemma S3.one_u : (1 : S3).u = 0 := rfl
@[simp] lemma S3.mul_c (g1 g2 : S3) : (g1 * g2).c = g1.c + (epsZ g1.u : ZMod 3) * g2.c := rfl
@[simp] lemma S3.mul_u (g1 g2 : S3) : (g1 * g2).u = g1.u + g2.u := rfl
@[simp] lemma S3.inv_c (g : S3) : (g⁻¹).c = -((epsZ g.u : ZMod 3) * g.c) := rfl
@[simp] lemma S3.inv_u (g : S3) : (g⁻¹).u = g.u := rfl

structure G12 where
  c : ZMod 3
  s : ZMod 2
  x : ZMod 2
  deriving DecidableEq

lemma G12.ext {g1 g2 : G12} (hc : g1.c = g2.c) (hs : g1.s = g2.s) (hx : g1.x = g2.x) :
    g1 = g2 := by
  rcases g1 with ⟨c1, s1, x1⟩; rcases g2 with ⟨c2, s2, x2⟩
  dsimp only at hc hs hx; rw [hc, hs, hx]

lemma G12.ext_iff (g1 g2 : G12) : g1 = g2 ↔ g1.c = g2.c ∧ g1.s = g2.s ∧ g1.x = g2.x :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨hc, hs, hx⟩ => G12.ext hc hs hx⟩

def G12.equiv : G12 ≃ ZMod 3 × ZMod 2 × ZMod 2 where
  toFun g := (g.c, g.s, g.x)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance : Fintype G12 := Fintype.ofEquiv (ZMod 3 × ZMod 2 × ZMod 2) G12.equiv.symm

instance : Group G12 where
  one := ⟨0, 0, 0⟩
  mul g1 g2 := ⟨g1.c + (epsZ (g1.s + g1.x) : ZMod 3) * g2.c, g1.s + g2.s, g1.x + g2.x⟩
  inv g := ⟨-((epsZ (g.s + g.x) : ZMod 3) * g.c), g.s, g.x⟩
  mul_assoc g1 g2 g3 := by
    apply G12.ext
    · change (g1.c + (epsZ (g1.s + g1.x) : ZMod 3) * g2.c) +
        (epsZ ((g1.s + g2.s) + (g1.x + g2.x)) : ZMod 3) * g3.c =
        g1.c + (epsZ (g1.s + g1.x) : ZMod 3) * (g2.c + (epsZ (g2.s + g2.x) : ZMod 3) * g3.c)
      have h : (g1.s + g2.s) + (g1.x + g2.x) = (g1.s + g1.x) + (g2.s + g2.x) := by ring
      simp only [h, epsZ_add, Int.cast_mul]; ring
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
  one_mul g := by
    apply G12.ext
    · change 0 + (epsZ (0 + 0) : ZMod 3) * g.c = g.c
      simp [epsZ_zero]
    · exact zero_add _
    · exact zero_add _
  mul_one g := by
    apply G12.ext
    · change g.c + (epsZ (g.s + g.x) : ZMod 3) * 0 = g.c
      ring
    · exact add_zero _
    · exact add_zero _
  inv_mul_cancel g := by
    apply G12.ext
    · change -((epsZ (g.s + g.x) : ZMod 3) * g.c) + (epsZ (g.s + g.x) : ZMod 3) * g.c = 0
      ring
    · change g.s + g.s = 0; exact zmod2_add_self g.s
    · change g.x + g.x = 0; exact zmod2_add_self g.x

@[simp] lemma G12.one_c : (1 : G12).c = 0 := rfl
@[simp] lemma G12.one_s : (1 : G12).s = 0 := rfl
@[simp] lemma G12.one_x : (1 : G12).x = 0 := rfl
@[simp] lemma G12.mul_c (g1 g2 : G12) :
    (g1 * g2).c = g1.c + (epsZ (g1.s + g1.x) : ZMod 3) * g2.c := rfl
@[simp] lemma G12.mul_s (g1 g2 : G12) : (g1 * g2).s = g1.s + g2.s := rfl
@[simp] lemma G12.mul_x (g1 g2 : G12) : (g1 * g2).x = g1.x + g2.x := rfl
@[simp] lemma G12.inv_c (g : G12) :
    (g⁻¹).c = -((epsZ (g.s + g.x) : ZMod 3) * g.c) := rfl
@[simp] lemma G12.inv_s (g : G12) : (g⁻¹).s = g.s := rfl
@[simp] lemma G12.inv_x (g : G12) : (g⁻¹).x = g.x := rfl

structure ExG where
  a : ZMod 4
  b : ZMod 2
  c : ZMod 3
  s : ZMod 2
  x : ZMod 2
  deriving DecidableEq

lemma ExG.ext {g1 g2 : ExG} (ha : g1.a = g2.a) (hb : g1.b = g2.b) (hc : g1.c = g2.c)
    (hs : g1.s = g2.s) (hx : g1.x = g2.x) : g1 = g2 := by
  rcases g1 with ⟨a1, b1, c1, s1, x1⟩; rcases g2 with ⟨a2, b2, c2, s2, x2⟩
  dsimp only at ha hb hc hs hx; rw [ha, hb, hc, hs, hx]

lemma ExG.ext_iff (g1 g2 : ExG) :
    g1 = g2 ↔ g1.a = g2.a ∧ g1.b = g2.b ∧ g1.c = g2.c ∧ g1.s = g2.s ∧ g1.x = g2.x :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun ⟨ha, hb, hc, hs, hx⟩ => ExG.ext ha hb hc hs hx⟩

def ExG.equiv : ExG ≃ ZMod 4 × ZMod 2 × ZMod 3 × ZMod 2 × ZMod 2 where
  toFun g := (g.a, g.b, g.c, g.s, g.x)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _⟩; rfl

instance : Fintype ExG :=
  Fintype.ofEquiv (ZMod 4 × ZMod 2 × ZMod 3 × ZMod 2 × ZMod 2) ExG.equiv.symm

instance : Group ExG where
  one := ⟨0, 0, 0, 0, 0⟩
  mul g1 g2 :=
    { a := g1.a + (epsZ g1.x : ZMod 4) * g2.a + delta2 g1.s * ind4 g2.b
      b := g1.b + g2.b
      c := g1.c + (epsZ (g1.s + g1.x) : ZMod 3) * g2.c
      s := g1.s + g2.s
      x := g1.x + g2.x }
  inv g :=
    { a := -((epsZ g.x : ZMod 4) * g.a) + delta2 g.s * ind4 g.b
      b := g.b
      c := -((epsZ (g.s + g.x) : ZMod 3) * g.c)
      s := g.s
      x := g.x }
  mul_assoc g1 g2 g3 := by
    apply ExG.ext
    · change (g1.a + (epsZ g1.x : ZMod 4) * g2.a + delta2 g1.s * ind4 g2.b) +
        (epsZ (g1.x + g2.x) : ZMod 4) * g3.a + delta2 (g1.s + g2.s) * ind4 g3.b =
        g1.a + (epsZ g1.x : ZMod 4) * (g2.a + (epsZ g2.x : ZMod 4) * g3.a +
          delta2 g2.s * ind4 g3.b) + delta2 g1.s * ind4 (g2.b + g3.b)
      rw [epsZ_add, Int.cast_mul, mul_add, mul_add, epsZ_mul_delta2, delta2_mul_ind4_add,
        delta2_add, add_mul]
      ring
    · exact add_assoc _ _ _
    · change (g1.c + (epsZ (g1.s + g1.x) : ZMod 3) * g2.c) +
        (epsZ ((g1.s + g2.s) + (g1.x + g2.x)) : ZMod 3) * g3.c =
        g1.c + (epsZ (g1.s + g1.x) : ZMod 3) * (g2.c + (epsZ (g2.s + g2.x) : ZMod 3) * g3.c)
      have h : (g1.s + g2.s) + (g1.x + g2.x) = (g1.s + g1.x) + (g2.s + g2.x) := by ring
      simp only [h, epsZ_add, Int.cast_mul]; ring
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
  one_mul g := by
    apply ExG.ext
    · change 0 + (epsZ 0 : ZMod 4) * g.a + delta2 0 * ind4 g.b = g.a
      simp [epsZ_zero, delta2]
    · exact zero_add _
    · change 0 + (epsZ (0 + 0) : ZMod 3) * g.c = g.c
      simp [epsZ_zero]
    · exact zero_add _
    · exact zero_add _
  mul_one g := by
    apply ExG.ext
    · change g.a + (epsZ g.x : ZMod 4) * 0 + delta2 g.s * ind4 0 = g.a
      simp [ind4]
    · exact add_zero _
    · change g.c + (epsZ (g.s + g.x) : ZMod 3) * 0 = g.c
      ring
    · exact add_zero _
    · exact add_zero _
  inv_mul_cancel g := by
    apply ExG.ext
    · change (-((epsZ g.x : ZMod 4) * g.a) + delta2 g.s * ind4 g.b) +
        (epsZ g.x : ZMod 4) * g.a + delta2 g.s * ind4 g.b = 0
      linear_combination delta2_mul_ind4_add_self g.s g.b
    · change g.b + g.b = 0; exact zmod2_add_self g.b
    · change -((epsZ (g.s + g.x) : ZMod 3) * g.c) + (epsZ (g.s + g.x) : ZMod 3) * g.c = 0
      ring
    · change g.s + g.s = 0; exact zmod2_add_self g.s
    · change g.x + g.x = 0; exact zmod2_add_self g.x

@[simp] lemma ExG.one_a : (1 : ExG).a = 0 := rfl
@[simp] lemma ExG.one_b : (1 : ExG).b = 0 := rfl
@[simp] lemma ExG.one_c : (1 : ExG).c = 0 := rfl
@[simp] lemma ExG.one_s : (1 : ExG).s = 0 := rfl
@[simp] lemma ExG.one_x : (1 : ExG).x = 0 := rfl
@[simp] lemma ExG.mul_a (g1 g2 : ExG) :
    (g1 * g2).a = g1.a + (epsZ g1.x : ZMod 4) * g2.a + delta2 g1.s * ind4 g2.b := rfl
@[simp] lemma ExG.mul_b (g1 g2 : ExG) : (g1 * g2).b = g1.b + g2.b := rfl
@[simp] lemma ExG.mul_c (g1 g2 : ExG) :
    (g1 * g2).c = g1.c + (epsZ (g1.s + g1.x) : ZMod 3) * g2.c := rfl
@[simp] lemma ExG.mul_s (g1 g2 : ExG) : (g1 * g2).s = g1.s + g2.s := rfl
@[simp] lemma ExG.mul_x (g1 g2 : ExG) : (g1 * g2).x = g1.x + g2.x := rfl
@[simp] lemma ExG.inv_a (g : ExG) :
    (g⁻¹).a = -((epsZ g.x : ZMod 4) * g.a) + delta2 g.s * ind4 g.b := rfl
@[simp] lemma ExG.inv_b (g : ExG) : (g⁻¹).b = g.b := rfl
@[simp] lemma ExG.inv_c (g : ExG) :
    (g⁻¹).c = -((epsZ (g.s + g.x) : ZMod 3) * g.c) := rfl
@[simp] lemma ExG.inv_s (g : ExG) : (g⁻¹).s = g.s := rfl
@[simp] lemma ExG.inv_x (g : ExG) : (g⁻¹).x = g.x := rfl

/-! ### Key elements and subgroups of `ExG` -/

def q0 : ExG := ⟨1, 0, 0, 0, 0⟩
def r0 : ExG := ⟨0, 1, 0, 0, 0⟩
def t0 : ExG := ⟨0, 0, 1, 0, 0⟩
def s0 : ExG := ⟨0, 0, 0, 1, 0⟩
def x0 : ExG := ⟨0, 0, 0, 0, 1⟩

@[simp] lemma q0_mul_q0 : q0 * q0 = ⟨2, 0, 0, 0, 0⟩ := by decide
@[simp] lemma t0_mul_t0 : t0 * t0 = ⟨0, 0, 2, 0, 0⟩ := by decide
@[simp] lemma t0_cube : t0 * (t0 * t0) = 1 := by decide
@[simp] lemma r0_sq : r0 * r0 = 1 := by decide
@[simp] lemma x0_sq : x0 * x0 = 1 := by decide
@[simp] lemma s0_sq : s0 * s0 = 1 := by decide

lemma x0_comm_r0 : x0 * r0 = r0 * x0 := by decide

lemma conj_t0 (g : ExG) :
    g * t0 * g⁻¹ = if g.s + g.x = 0 then t0 else t0 * t0 := by
  have hsx := zmod2_eq_zero_or_one (g.s + g.x)
  have hind0 : ind4 0 = 0 := rfl
  apply ExG.ext
  · simp only [ExG.mul_a, ExG.inv_a, ExG.mul_x, ExG.mul_s, ExG.inv_b,
      t0, hind0, mul_zero, add_zero]
    rw [mul_add, mul_neg, ← mul_assoc, ← Int.cast_mul, epsZ_sq, Int.cast_one, one_mul,
      epsZ_mul_delta2]
    have h0 : g.a + (-g.a + delta2 g.s * ind4 g.b) + delta2 g.s * ind4 g.b = 0 := by
      linear_combination delta2_mul_ind4_add_self g.s g.b
    rw [h0]
    rcases hsx with h | h
    · simp [h]
    · simp [h, delta2, hind0]
  · simp only [ExG.mul_b, ExG.inv_b, t0, add_zero, zmod2_add_self]
    rcases hsx with h | h <;> simp [h]
  · simp only [ExG.mul_c, ExG.inv_c, ExG.mul_s, ExG.mul_x, t0, add_zero]
    rw [mul_neg, ← mul_assoc, ← Int.cast_mul, epsZ_sq, Int.cast_one, one_mul, mul_one]
    rcases hsx with h | h
    · simp [h, epsZ_zero]
    · simp [h, epsZ_one, epsZ_zero]; decide
  · simp only [ExG.mul_s, ExG.inv_s, t0, add_zero, zmod2_add_self]
    rcases hsx with h | h <;> simp [h]
  · simp only [ExG.mul_x, ExG.inv_x, t0, add_zero, zmod2_add_self]
    rcases hsx with h | h <;> simp [h]

lemma conj_t0_sq (g : ExG) :
    g * (t0 * t0) * g⁻¹ = if g.s + g.x = 0 then t0 * t0 else t0 := by
  have h : g * (t0 * t0) * g⁻¹ = (g * t0 * g⁻¹) * (g * t0 * g⁻¹) := by group
  rw [h, conj_t0]
  split_ifs <;> decide

def K_sub : Subgroup ExG where
  carrier := {g | g.a = 0 ∧ g.b = 0 ∧ g.s = 0 ∧ g.x = 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' := by
    rintro g1 g2 ⟨h1a, h1b, h1s, h1x⟩ ⟨h2a, h2b, h2s, h2x⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [ExG.mul_a, ExG.mul_b, ExG.mul_s, ExG.mul_x,
        h1a, h1b, h1s, h1x, h2a, h2b, h2s, h2x, delta2, ind4]
  inv_mem' := by
    rintro g ⟨ha, hb, hs, hx⟩
    refine ⟨?_, hb, hs, hx⟩
    simp [ExG.inv_a, ha, hb, hs, delta2, ind4]

def Q_sub : Subgroup ExG where
  carrier := {g | g.b = 0 ∧ g.c = 0 ∧ g.s = 0 ∧ g.x = 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' := by
    rintro g1 g2 ⟨h1b, h1c, h1s, h1x⟩ ⟨h2b, h2c, h2s, h2x⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [ExG.mul_b, ExG.mul_c, ExG.mul_s, ExG.mul_x,
        h1b, h1c, h1s, h1x, h2b, h2c, h2s, h2x]
  inv_mem' := by
    rintro g ⟨hb, hc, hs, hx⟩
    refine ⟨hb, ?_, hs, hx⟩
    simp [ExG.inv_c, hc]

def R_sub : Subgroup ExG where
  carrier := {g | g.a = 0 ∧ g.c = 0 ∧ g.s = 0 ∧ g.x = 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' := by
    rintro g1 g2 ⟨h1a, h1c, h1s, h1x⟩ ⟨h2a, h2c, h2s, h2x⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [ExG.mul_a, ExG.mul_c, ExG.mul_s, ExG.mul_x,
        h1a, h1c, h1s, h1x, h2a, h2c, h2s, h2x, delta2]
  inv_mem' := by
    rintro g ⟨ha, hc, hs, hx⟩
    refine ⟨?_, ?_, hs, hx⟩ <;> simp [ExG.inv_a, ExG.inv_c, ha, hc, hs, delta2]

def QR_sub : Subgroup ExG where
  carrier := {g | g.c = 0 ∧ g.s = 0 ∧ g.x = 0}
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' := by
    rintro g1 g2 ⟨h1c, h1s, h1x⟩ ⟨h2c, h2s, h2x⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [ExG.mul_c, ExG.mul_s, ExG.mul_x, h1c, h1s, h1x, h2c, h2s, h2x]
  inv_mem' := by
    rintro g ⟨hc, hs, hx⟩
    refine ⟨?_, hs, hx⟩
    simp [ExG.inv_c, hc]

def P_sub : Subgroup ExG where
  carrier := {g | g.c = 0 ∧ g.s = g.x}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro g1 g2 ⟨h1c, h1sx⟩ ⟨h2c, h2sx⟩
    refine ⟨?_, ?_⟩
    · simp [ExG.mul_c, h1c, h2c]
    · simp [ExG.mul_s, ExG.mul_x, h1sx, h2sx]
  inv_mem' := by
    rintro g ⟨hc, hsx⟩
    refine ⟨?_, hsx⟩
    simp [ExG.inv_c, hc]

lemma mem_K_iff (g : ExG) : g ∈ K_sub ↔ g.a = 0 ∧ g.b = 0 ∧ g.s = 0 ∧ g.x = 0 := Iff.rfl
lemma mem_Q_iff (g : ExG) : g ∈ Q_sub ↔ g.b = 0 ∧ g.c = 0 ∧ g.s = 0 ∧ g.x = 0 := Iff.rfl
lemma mem_R_iff (g : ExG) : g ∈ R_sub ↔ g.a = 0 ∧ g.c = 0 ∧ g.s = 0 ∧ g.x = 0 := Iff.rfl
lemma mem_QR_iff (g : ExG) : g ∈ QR_sub ↔ g.c = 0 ∧ g.s = 0 ∧ g.x = 0 := Iff.rfl
lemma mem_P_iff (g : ExG) : g ∈ P_sub ↔ g.c = 0 ∧ g.s = g.x := Iff.rfl

lemma q0_mem_Q : q0 ∈ Q_sub := ⟨rfl, rfl, rfl, rfl⟩
lemma r0_mem_R : r0 ∈ R_sub := ⟨rfl, rfl, rfl, rfl⟩
lemma t0_mem_K : t0 ∈ K_sub := ⟨rfl, rfl, rfl, rfl⟩

lemma Q_sup_R_eq_QR : Q_sub ⊔ R_sub = QR_sub := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro g hg
    rw [mem_Q_iff] at hg
    exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2⟩
  · intro g hg
    rw [mem_R_iff] at hg
    exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2⟩
  · intro g hg
    rw [mem_QR_iff] at hg
    have hfac : g = ⟨g.a, 0, 0, 0, 0⟩ * ⟨0, g.b, 0, 0, 0⟩ := by
      apply ExG.ext <;> simp [ExG.mul_a, ExG.mul_b, ExG.mul_c, ExG.mul_s, ExG.mul_x,
        epsZ_zero, delta2, hg.1, hg.2.1, hg.2.2]
    rw [hfac]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨rfl, rfl, rfl, rfl⟩)
      (Subgroup.mem_sup_right ⟨rfl, rfl, rfl, rfl⟩)

lemma Q_le_P : Q_sub ≤ P_sub := by
  intro g hg
  rw [mem_Q_iff] at hg
  exact ⟨hg.2.1, by rw [hg.2.2.1, hg.2.2.2]⟩

lemma QR_le_P : QR_sub ≤ P_sub := by
  intro g hg
  rw [mem_QR_iff] at hg
  exact ⟨hg.1, by rw [hg.2.1, hg.2.2]⟩

lemma Q_normal_all (g u : ExG) (hu : u ∈ Q_sub) : g * u * g⁻¹ ∈ Q_sub := by
  rw [mem_Q_iff] at hu ⊢
  rcases hu with ⟨hub, huc, hus, hux⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ExG.mul_b, ExG.inv_b, hub, add_zero, zmod2_add_self]
  · simp only [ExG.mul_c, ExG.inv_c, ExG.mul_s, ExG.mul_x, huc, hus, hux, mul_zero, add_zero]
    rw [mul_neg, ← mul_assoc, ← Int.cast_mul, epsZ_sq, Int.cast_one, one_mul, add_neg_cancel]
  · simp only [ExG.mul_s, ExG.inv_s, hus, add_zero, zmod2_add_self]
  · simp only [ExG.mul_x, ExG.inv_x, hux, add_zero, zmod2_add_self]

lemma Q_normalizer_eq_top : Subgroup.normalizer (Q_sub : Set ExG) = ⊤ := by
  ext g
  simp only [Subgroup.mem_normalizer_iff, Subgroup.mem_top, iff_true]
  intro u
  constructor
  · intro hu
    simpa [mul_assoc] using Q_normal_all g u hu
  · intro hu
    simpa [mul_assoc] using Q_normal_all g⁻¹ (g * u * g⁻¹) hu

lemma R_le_NPQ : R_sub ≤ Subgroup.normalizer (Q_sub : Set ExG) ⊓ P_sub := by
  rw [Q_normalizer_eq_top, top_inf_eq]
  exact le_trans (le_sup_right : R_sub ≤ Q_sub ⊔ R_sub) (by rw [Q_sup_R_eq_QR]; exact QR_le_P)

lemma QR_normal_in_P (v u : ExG) (hv : v ∈ P_sub) (hu : u ∈ QR_sub) : v * u * v⁻¹ ∈ QR_sub := by
  rw [mem_P_iff] at hv
  rw [mem_QR_iff] at hu ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp only [ExG.mul_c, ExG.inv_c, ExG.mul_s, ExG.mul_x, hv.1, hu.1, hu.2.1, hu.2.2]
    simp
  · simp only [ExG.mul_s, ExG.inv_s, hu.2.1, add_zero, zmod2_add_self]
  · simp only [ExG.mul_x, ExG.inv_x, hu.2.2, add_zero, zmod2_add_self]

lemma P_isPGroup : IsPGroup 2 P_sub := by
  intro ⟨g, hg⟩
  rw [mem_P_iff] at hg
  refine ⟨2, Subtype.ext ?_⟩
  change g ^ 4 = 1
  rcases g with ⟨a, b, c, s, x⟩
  change c = 0 ∧ s = x at hg
  rcases hg with ⟨rfl, rfl⟩
  rcases zmod4_eq a with rfl | rfl | rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    decide

lemma two_pow_mem_P_of_sx_eq {y : ExG} (hp : ∃ k : ℕ, y ^ (2 ^ k) = 1) (hsx : y.s = y.x) :
    y ∈ P_sub := by
  rw [mem_P_iff]
  refine ⟨?_, hsx⟩
  obtain ⟨k, hk⟩ := hp
  have hsx_n : ∀ m : ℕ, (y ^ m).s = (y ^ m).x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [pow_succ, ExG.mul_s, ExG.mul_x, ihm, hsx]
  have hpow : ∀ n : ℕ, (y ^ n).c = (n : ZMod 3) * y.c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ExG.mul_c]
      have hsum0 : (y ^ n).s + (y ^ n).x = 0 := by
        rw [hsx_n n, zmod2_add_self]
      rw [hsum0, epsZ_zero, Int.cast_one, one_mul, ih, Nat.cast_succ]
      ring
  have hc0 : (y ^ (2 ^ k)).c = 0 := by rw [hk]; rfl
  rw [hpow (2 ^ k)] at hc0
  have h2u : IsUnit ((2 : ZMod 3) ^ k) := IsUnit.pow k (by decide : IsUnit (2 : ZMod 3))
  push_cast at hc0
  exact h2u.mul_right_eq_zero.mp hc0

/-! ### Centralizer characterizations -/

lemma centralizer_Q_eq :
    (Subgroup.centralizer (Q_sub : Set ExG) : Set ExG) = {g : ExG | g.x = 0} := by
  ext g
  simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_setOf_eq]
  constructor
  · intro hg
    have hq := hg q0 q0_mem_Q
    have ha := congrArg ExG.a hq
    simp only [ExG.mul_a, q0, epsZ_zero, Int.cast_one, one_mul, delta2, ind4, ↓reduceIte,
      zero_mul, add_zero, mul_zero, mul_one] at ha
    rcases zmod2_eq_zero_or_one g.x with hx | hx
    · exact hx
    · rw [hx, epsZ_one] at ha
      have h1 : (1 : ZMod 4) = -1 := by linear_combination ha
      exact absurd h1 (by decide)
  · intro hx u hu
    rw [mem_Q_iff] at hu
    rcases hu with ⟨hub, huc, hus, hux⟩
    apply ExG.ext
    · simp only [ExG.mul_a, hux, hus, hx, hub, epsZ_zero, delta2, ind4]
      simp; ring
    · simp only [ExG.mul_b, hub, zero_add, add_zero]
    · simp only [ExG.mul_c, huc, hus, hux]
      simp [epsZ_zero]
    · simp only [ExG.mul_s, hus, zero_add, add_zero]
    · simp only [ExG.mul_x, hux, zero_add, add_zero]

lemma mem_centralizer_Q_iff (g : ExG) :
    g ∈ Subgroup.centralizer (Q_sub : Set ExG) ↔ g.x = 0 := by
  rw [← SetLike.mem_coe, centralizer_Q_eq]; rfl

lemma centralizer_QR_eq :
    (Subgroup.centralizer (QR_sub : Set ExG) : Set ExG) = {g : ExG | g.s = 0 ∧ g.x = 0} := by
  ext g
  simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_setOf_eq]
  constructor
  · intro hg
    have hx : g.x = 0 := by
      rw [← mem_centralizer_Q_iff, Subgroup.mem_centralizer_iff]
      intro u hu
      exact hg u (by rw [← Q_sup_R_eq_QR]; exact Subgroup.mem_sup_left hu)
    have hr := hg r0 (by rw [← Q_sup_R_eq_QR]; exact Subgroup.mem_sup_right r0_mem_R)
    have ha := congrArg ExG.a hr
    simp only [ExG.mul_a, r0, zero_add, epsZ_zero, Int.cast_one, one_mul, delta2, ↓reduceIte,
      zero_mul, add_zero, mul_zero] at ha
    refine ⟨?_, hx⟩
    rcases zmod2_eq_zero_or_one g.s with hs | hs
    · exact hs
    · rw [hs] at ha
      have ha' : (2 : ZMod 4) = 0 := by
        have hsub := congrArg (fun z : ZMod 4 => z - g.a) ha
        simpa [delta2, ind4] using hsub.symm
      exact absurd ha' (by decide)
  · rintro ⟨hs, hx⟩ u hu
    rw [mem_QR_iff] at hu
    rcases hu with ⟨huc, hus, hux⟩
    apply ExG.ext
    · simp only [ExG.mul_a, hus, hux, hs, hx, epsZ_zero, delta2]
      simp; ring
    · simp only [ExG.mul_b]; ring
    · simp only [ExG.mul_c, huc, hus, hux]
      simp [epsZ_zero]
    · simp only [ExG.mul_s, hus, hs]
    · simp only [ExG.mul_x, hux, hx]

lemma mem_centralizer_QR_iff (g : ExG) :
    g ∈ Subgroup.centralizer (QR_sub : Set ExG) ↔ g.s = 0 ∧ g.x = 0 := by
  rw [← SetLike.mem_coe, centralizer_QR_eq]; rfl

lemma centralizer_P_le_QR :
    Subgroup.centralizer (P_sub : Set ExG) ≤ Subgroup.centralizer (QR_sub : Set ExG) :=
  Subgroup.centralizer_le QR_le_P

lemma K_le_centralizer_P : K_sub ≤ Subgroup.centralizer (P_sub : Set ExG) := by
  intro g hg u hu
  rw [mem_K_iff] at hg
  rw [SetLike.mem_coe, mem_P_iff] at hu
  rcases hg with ⟨ha, hb, hs, hx⟩
  rcases hu with ⟨hc, hsx⟩
  have husx : u.s + u.x = 0 := by rw [hsx, zmod2_add_self]
  apply ExG.ext
  · simp only [ExG.mul_a, ha, hb, hs, hx, epsZ_zero, delta2, ind4]
    simp
  · simp only [ExG.mul_b, hb, zero_add, add_zero]
  · simp only [ExG.mul_c, hc, hs, hx, husx]
    simp [epsZ_zero]
  · simp only [ExG.mul_s, hs, zero_add, add_zero]
  · simp only [ExG.mul_x, hx, zero_add, add_zero]

lemma K_le_centralizer_of_le_P {U : Subgroup ExG} (hUP : U ≤ P_sub) :
    K_sub ≤ Subgroup.centralizer (U : Set ExG) :=
  le_trans K_le_centralizer_P (Subgroup.centralizer_le hUP)

lemma centralizer_QR_comm {u v : ExG}
    (hu : u ∈ Subgroup.centralizer (QR_sub : Set ExG))
    (hv : v ∈ Subgroup.centralizer (QR_sub : Set ExG)) : u * v = v * u := by
  rw [mem_centralizer_QR_iff] at hu hv
  apply ExG.ext
  · simp only [ExG.mul_a, hu.1, hu.2, hv.1, hv.2, epsZ_zero, delta2]
    simp; ring
  · simp only [ExG.mul_b]; ring
  · simp only [ExG.mul_c, hu.1, hu.2, hv.1, hv.2]
    simp [epsZ_zero]; ring
  · simp only [ExG.mul_s, hu.1, hv.1]
  · simp only [ExG.mul_x, hu.2, hv.2]

/-! ### Group algebra helpers and idempotents `e0`, `b0`, `eω`, `eω2` -/

abbrev sg (g : ExG) : MonoidAlgebra K2 ExG := MonoidAlgebra.single g (1 : K2)

lemma sg_mul (g h : ExG) : sg g * sg h = sg (g * h) := by
  rw [sg, sg, sg, MonoidAlgebra.single_mul_single, one_mul]

lemma sg_one : sg 1 = 1 := MonoidAlgebra.one_def.symm

lemma monoidAlgebra_eq_sum {G : Type*} [Group G] [Fintype G]
    (a : MonoidAlgebra K2 G) :
    a = ∑ g : G, a.coeff g • MonoidAlgebra.single g (1 : K2) := by
  classical
  ext z
  simp [MonoidAlgebra.coeff_sum]

lemma conjAlg_sg (g h : ExG) : conjAlg K2 g (sg h) = sg (g * h * g⁻¹) := by
  rw [conjAlg, sg_mul, sg_mul]

lemma conjAlg_add (g : ExG) (x y : MonoidAlgebra K2 ExG) :
    conjAlg K2 g (x + y) = conjAlg K2 g x + conjAlg K2 g y := by
  simp only [conjAlg, mul_add, add_mul]

lemma conjAlg_smul (g : ExG) (c : K2) (x : MonoidAlgebra K2 ExG) :
    conjAlg K2 g (c • x) = c • conjAlg K2 g x := by
  simp only [conjAlg, mul_smul_comm, smul_mul_assoc]

lemma conjAlg_mul_alg (g : ExG) (x y : MonoidAlgebra K2 ExG) :
    conjAlg K2 g (x * y) = conjAlg K2 g x * conjAlg K2 g y := by
  calc conjAlg K2 g (x * y)
      = sg g * x * (sg g⁻¹ * sg g) * y * sg g⁻¹ := by
          rw [sg_mul, inv_mul_cancel, sg_one]; simp only [conjAlg, sg, mul_one, mul_assoc]
    _ = (sg g * x * sg g⁻¹) * (sg g * y * sg g⁻¹) := by simp only [mul_assoc]

def e0 : MonoidAlgebra K2 ExG := sg 1 + sg t0 + sg (t0 * t0)
def b0 : MonoidAlgebra K2 ExG := sg t0 + sg (t0 * t0)
def eω (ω : K2) : MonoidAlgebra K2 ExG := sg 1 + ω ^ 2 • sg t0 + ω • sg (t0 * t0)
def eω2 (ω : K2) : MonoidAlgebra K2 ExG := sg 1 + ω • sg t0 + ω ^ 2 • sg (t0 * t0)

lemma alg_add_self {G : Type*} [Group G] (x : MonoidAlgebra K2 G) : x + x = 0 := by
  rw [← two_smul K2 x, two_eq_zero, zero_smul]

lemma e0_add_b0 : e0 + b0 = 1 := by
  unfold e0 b0
  rw [← sg_one]
  calc sg 1 + sg t0 + sg (t0 * t0) + (sg t0 + sg (t0 * t0))
      = sg 1 + (sg t0 + sg t0) + (sg (t0 * t0) + sg (t0 * t0)) := by abel
    _ = sg 1 := by rw [alg_add_self, alg_add_self, add_zero, add_zero]

lemma eω_add_eω2 {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) : eω ω + eω2 ω = b0 := by
  have h2 : (2 : K2) = 0 := two_eq_zero
  have hω1 : ω ^ 2 + ω = 1 := by linear_combination hω - h2
  unfold eω eω2 b0
  calc (sg 1 + ω ^ 2 • sg t0 + ω • sg (t0 * t0)) + (sg 1 + ω • sg t0 + ω ^ 2 • sg (t0 * t0))
      = (sg 1 + sg 1) + (ω ^ 2 + ω) • sg t0 + (ω + ω ^ 2) • sg (t0 * t0) := by
          module
    _ = sg t0 + sg (t0 * t0) := by
          rw [alg_add_self, zero_add, hω1, add_comm ω (ω ^ 2), hω1, one_smul, one_smul]

lemma k_comb_mul (a0 a1 a2 b0_ b1 b2 : K2) :
    (a0 • sg 1 + a1 • sg t0 + a2 • sg (t0 * t0)) *
      (b0_ • sg 1 + b1 • sg t0 + b2 • sg (t0 * t0)) =
    (a0 * b0_ + a1 * b2 + a2 * b1) • sg 1 +
      (a0 * b1 + a1 * b0_ + a2 * b2) • sg t0 +
      (a0 * b2 + a1 * b1 + a2 * b0_) • sg (t0 * t0) := by
  have ht4 : (t0 * t0) * (t0 * t0) = t0 := by decide
  have ht3l : (t0 * t0) * t0 = 1 := by decide
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sg_mul, one_mul, mul_one,
    t0_cube, ht3l, ht4]
  module

lemma k_comb_ext_eq {a0 a1 a2 b0_ b1 b2 : K2} (h0 : a0 = b0_) (h1 : a1 = b1) (h2 : a2 = b2) :
    a0 • sg 1 + a1 • sg t0 + a2 • sg (t0 * t0) =
      b0_ • sg 1 + b1 • sg t0 + b2 • sg (t0 * t0) := by
  rw [h0, h1, h2]

lemma e0_eq_kcomb : e0 = (1 : K2) • sg 1 + (1 : K2) • sg t0 + (1 : K2) • sg (t0 * t0) := by
  simp [e0]

lemma b0_eq_kcomb : b0 = (0 : K2) • sg 1 + (1 : K2) • sg t0 + (1 : K2) • sg (t0 * t0) := by
  simp [b0]

lemma eω_eq_kcomb (ω : K2) :
    eω ω = (1 : K2) • sg 1 + ω ^ 2 • sg t0 + ω • sg (t0 * t0) := by
  simp [eω]

lemma eω2_eq_kcomb (ω : K2) :
    eω2 ω = (1 : K2) • sg 1 + ω • sg t0 + ω ^ 2 • sg (t0 * t0) := by
  simp [eω2]

lemma e0_mul_e0 : e0 * e0 = e0 := by
  have h2 : (2 : K2) = 0 := two_eq_zero
  rw [e0_eq_kcomb, k_comb_mul]
  have c0 : (1 : K2) * 1 + 1 * 1 + 1 * 1 = 1 := by linear_combination h2
  exact k_comb_ext_eq c0 c0 c0

lemma b0_mul_b0 : b0 * b0 = b0 := by
  have h2 : (2 : K2) = 0 := two_eq_zero
  rw [b0_eq_kcomb, k_comb_mul]
  have c0 : (0 : K2) * 0 + 1 * 1 + 1 * 1 = 0 := by linear_combination h2
  exact k_comb_ext_eq c0 (by ring) (by ring)

lemma eω_mul_eω {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) : eω ω * eω ω = eω ω := by
  have h2 : (2 : K2) = 0 := two_eq_zero
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  rw [eω_eq_kcomb, k_comb_mul]
  have c0 : (1 : K2) * 1 + ω ^ 2 * ω + ω * ω ^ 2 = 1 := by linear_combination ω ^ 3 * h2
  have c1 : (1 : K2) * ω ^ 2 + ω ^ 2 * 1 + ω * ω = ω ^ 2 := by linear_combination ω ^ 2 * h2
  have c2 : (1 : K2) * ω + ω ^ 2 * ω ^ 2 + ω * 1 = ω := by
    linear_combination ω * hω3 + ω * h2
  exact k_comb_ext_eq c0 c1 c2

lemma eω2_mul_eω2 {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) : eω2 ω * eω2 ω = eω2 ω := by
  have h2 : (2 : K2) = 0 := two_eq_zero
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  rw [eω2_eq_kcomb, k_comb_mul]
  have c0 : (1 : K2) * 1 + ω * ω ^ 2 + ω ^ 2 * ω = 1 := by linear_combination ω ^ 3 * h2
  have c1 : (1 : K2) * ω + ω * 1 + ω ^ 2 * ω ^ 2 = ω := by
    linear_combination ω * hω3 + ω * h2
  have c2 : (1 : K2) * ω ^ 2 + ω * ω + ω ^ 2 * 1 = ω ^ 2 := by linear_combination ω ^ 2 * h2
  exact k_comb_ext_eq c0 c1 c2

lemma e0_mul_eω {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) : e0 * eω ω = 0 := by
  rw [e0_eq_kcomb, eω_eq_kcomb, k_comb_mul]
  have c0 : (1 : K2) * 1 + 1 * ω + 1 * ω ^ 2 = 0 := by linear_combination hω
  have c1 : (1 : K2) * ω ^ 2 + 1 * 1 + 1 * ω = 0 := by linear_combination hω
  have c2 : (1 : K2) * ω + 1 * ω ^ 2 + 1 * 1 = 0 := by linear_combination hω
  rw [c0, c1, c2]
  simp

lemma e0_mul_eω2 {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) : e0 * eω2 ω = 0 := by
  rw [e0_eq_kcomb, eω2_eq_kcomb, k_comb_mul]
  have c0 : (1 : K2) * 1 + 1 * ω ^ 2 + 1 * ω = 0 := by linear_combination hω
  have c1 : (1 : K2) * ω + 1 * 1 + 1 * ω ^ 2 = 0 := by linear_combination hω
  have c2 : (1 : K2) * ω ^ 2 + 1 * ω + 1 * 1 = 0 := by linear_combination hω
  rw [c0, c1, c2]
  simp

lemma eω2_mul_eω {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) : eω2 ω * eω ω = 0 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  rw [eω2_eq_kcomb, eω_eq_kcomb, k_comb_mul]
  have c0 : (1 : K2) * 1 + ω * ω + ω ^ 2 * ω ^ 2 = 0 := by linear_combination ω * hω3 + hω
  have c1 : (1 : K2) * ω ^ 2 + ω * 1 + ω ^ 2 * ω = 0 := by linear_combination hω + hω3
  have c2 : (1 : K2) * ω + ω * ω ^ 2 + ω ^ 2 * 1 = 0 := by linear_combination hω + hω3
  rw [c0, c1, c2]
  simp

lemma b0_mul_eω {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) : b0 * eω ω = eω ω := by
  rw [← eω_add_eω2 hω, add_mul, eω_mul_eω hω, eω2_mul_eω hω, add_zero]

lemma sg_t0_mul_eω {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) : sg t0 * eω ω = ω • eω ω := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hsg : sg t0 = (0 : K2) • sg 1 + (1 : K2) • sg t0 + (0 : K2) • sg (t0 * t0) := by simp
  rw [hsg, eω_eq_kcomb, k_comb_mul]
  simp only [smul_add, smul_smul]
  have c1 : (0 : K2) * ω ^ 2 + 1 * 1 + 0 * ω = ω * ω ^ 2 := by linear_combination -hω3
  exact k_comb_ext_eq (by ring) c1 (by ring)

lemma e0_ne_zero : e0 ≠ 0 := by
  intro h
  have hc := congrArg (fun a : MonoidAlgebra K2 ExG => a.coeff 1) h
  have h1 : t0 ≠ (1 : ExG) := by decide
  have h2 : (⟨0, 0, 2, 0, 0⟩ : ExG) ≠ 1 := by decide
  simp [e0, sg, h1, h2] at hc

lemma b0_ne_zero : b0 ≠ 0 := by
  intro h
  have hc := congrArg (fun a : MonoidAlgebra K2 ExG => a.coeff t0) h
  have h1 : (⟨0, 0, 2, 0, 0⟩ : ExG) ≠ t0 := by decide
  simp [b0, sg, h1] at hc

lemma eω_ne_zero (ω : K2) : eω ω ≠ 0 := by
  intro h
  have hc := congrArg (fun a : MonoidAlgebra K2 ExG => a.coeff 1) h
  have h1 : t0 ≠ (1 : ExG) := by decide
  have h2 : (⟨0, 0, 2, 0, 0⟩ : ExG) ≠ 1 := by decide
  simp [eω, sg, h1, h2] at hc

lemma eω2_ne_eω {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) : eω2 ω ≠ eω ω := by
  intro h
  have hc := congrArg (fun a : MonoidAlgebra K2 ExG => a.coeff t0) h
  have h1 : (1 : ExG) ≠ t0 := by decide
  have h2 : (⟨0, 0, 2, 0, 0⟩ : ExG) ≠ t0 := by decide
  simp [eω2, eω, sg, h1, h2] at hc
  have h2z : (2 : K2) = 0 := two_eq_zero
  have hbad : (1 : K2) = 0 := by linear_combination hω + hc - ω * h2z
  exact one_ne_zero hbad

lemma conjAlg_e0 (g : ExG) : conjAlg K2 g e0 = e0 := by
  unfold e0
  rw [conjAlg_add, conjAlg_add, conjAlg_sg, conjAlg_sg, conjAlg_sg]
  have h1 : g * 1 * g⁻¹ = 1 := by group
  rw [h1, conj_t0, conj_t0_sq]
  split_ifs <;> abel

lemma conjAlg_b0 (g : ExG) : conjAlg K2 g b0 = b0 := by
  unfold b0
  rw [conjAlg_add, conjAlg_sg, conjAlg_sg, conj_t0, conj_t0_sq]
  split_ifs <;> abel

lemma conjAlg_eω (ω : K2) (g : ExG) :
    conjAlg K2 g (eω ω) = if g.s + g.x = 0 then eω ω else eω2 ω := by
  unfold eω eω2
  rw [conjAlg_add, conjAlg_add, conjAlg_sg, conjAlg_smul, conjAlg_sg, conjAlg_smul, conjAlg_sg]
  have h1 : g * 1 * g⁻¹ = 1 := by group
  rw [h1, conj_t0, conj_t0_sq]
  split_ifs <;> abel

lemma conjAlg_eω2 (ω : K2) (g : ExG) :
    conjAlg K2 g (eω2 ω) = if g.s + g.x = 0 then eω2 ω else eω ω := by
  unfold eω eω2
  rw [conjAlg_add, conjAlg_add, conjAlg_sg, conjAlg_smul, conjAlg_sg, conjAlg_smul, conjAlg_sg]
  have h1 : g * 1 * g⁻¹ = 1 := by group
  rw [h1, conj_t0, conj_t0_sq]
  split_ifs <;> abel

lemma inSubalg_e0 (M : Subgroup ExG) (hKM : K_sub ≤ M) : inSubalg K2 M e0 := by
  intro g hg
  have h1 : g = 1 ∨ g = t0 ∨ g = t0 * t0 := by
    by_contra h
    push Not at h
    apply hg
    simp [e0, sg, Finsupp.add_apply,
      h.1.symm, h.2.1.symm, h.2.2.symm, -t0_mul_t0]
  rcases h1 with rfl | rfl | rfl
  · exact M.one_mem
  · exact hKM t0_mem_K
  · exact hKM (K_sub.mul_mem t0_mem_K t0_mem_K)

lemma inSubalg_b0 (M : Subgroup ExG) (hKM : K_sub ≤ M) : inSubalg K2 M b0 := by
  intro g hg
  have h1 : g = t0 ∨ g = t0 * t0 := by
    by_contra h
    push Not at h
    apply hg
    simp [b0, sg, Finsupp.add_apply,
      h.1.symm, h.2.symm, -t0_mul_t0]
  rcases h1 with rfl | rfl
  · exact hKM t0_mem_K
  · exact hKM (K_sub.mul_mem t0_mem_K t0_mem_K)

lemma inSubalg_eω (ω : K2) (M : Subgroup ExG) (hKM : K_sub ≤ M) : inSubalg K2 M (eω ω) := by
  intro g hg
  have h1 : g = 1 ∨ g = t0 ∨ g = t0 * t0 := by
    by_contra h
    push Not at h
    apply hg
    simp [eω, sg, Finsupp.add_apply,
      h.1.symm, h.2.1.symm, h.2.2.symm, -t0_mul_t0]
  rcases h1 with rfl | rfl | rfl
  · exact M.one_mem
  · exact hKM t0_mem_K
  · exact hKM (K_sub.mul_mem t0_mem_K t0_mem_K)

lemma inSubalg_eω2 (ω : K2) (M : Subgroup ExG) (hKM : K_sub ≤ M) : inSubalg K2 M (eω2 ω) := by
  intro g hg
  have h1 : g = 1 ∨ g = t0 ∨ g = t0 * t0 := by
    by_contra h
    push Not at h
    apply hg
    simp [eω2, sg, Finsupp.add_apply,
      h.1.symm, h.2.1.symm, h.2.2.symm, -t0_mul_t0]
  rcases h1 with rfl | rfl | rfl
  · exact M.one_mem
  · exact hKM t0_mem_K
  · exact hKM (K_sub.mul_mem t0_mem_K t0_mem_K)

lemma isCentralIn_e0 (M : Subgroup ExG) (hKM : K_sub ≤ M) : IsCentralIn K2 M e0 :=
  ⟨inSubalg_e0 M hKM, fun m _ => conjAlg_e0 m⟩

lemma isCentralIn_b0 (M : Subgroup ExG) (hKM : K_sub ≤ M) : IsCentralIn K2 M b0 :=
  ⟨inSubalg_b0 M hKM, fun m _ => conjAlg_b0 m⟩

lemma isCentralIn_eω {ω : K2} (M : Subgroup ExG) (hKM : K_sub ≤ M)
    (hsx : ∀ m ∈ M, m.s = 0 ∧ m.x = 0) : IsCentralIn K2 M (eω ω) := by
  refine ⟨inSubalg_eω ω M hKM, fun m hm => ?_⟩
  rw [conjAlg_eω]
  have hmsx := hsx m hm
  simp [hmsx.1, hmsx.2]

lemma isCentralIn_eω2 {ω : K2} (M : Subgroup ExG) (hKM : K_sub ≤ M)
    (hsx : ∀ m ∈ M, m.s = 0 ∧ m.x = 0) : IsCentralIn K2 M (eω2 ω) := by
  refine ⟨inSubalg_eω2 ω M hKM, fun m hm => ?_⟩
  rw [conjAlg_eω2]
  have hmsx := hsx m hm
  simp [hmsx.1, hmsx.2]

lemma central_mul_comm {M : Subgroup ExG} {f : MonoidAlgebra K2 ExG}
    (hf : IsCentralIn K2 M f) {m : ExG} (hm : m ∈ M) : sg m * f = f * sg m := by
  have h := hf.2 m hm
  calc sg m * f = (sg m * f * sg m⁻¹) * sg m := by
        rw [mul_assoc, mul_assoc, sg_mul, inv_mul_cancel, sg_one, mul_one]
    _ = f * sg m := by rw [← conjAlg, h]

lemma central_mul_kcomb {M : Subgroup ExG} {f : MonoidAlgebra K2 ExG}
    (hf : IsCentralIn K2 M f) (hKM : K_sub ≤ M) (a0 a1 a2 : K2) :
    (a0 • sg 1 + a1 • sg t0 + a2 • sg (t0 * t0)) * f =
      f * (a0 • sg 1 + a1 • sg t0 + a2 • sg (t0 * t0)) := by
  have c0 := central_mul_comm hf (M.one_mem)
  have c1 := central_mul_comm hf (hKM t0_mem_K)
  have c2 := central_mul_comm hf (hKM (K_sub.mul_mem t0_mem_K t0_mem_K))
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, c0, c1, c2]

lemma IsCentralIn.sub {M : Subgroup ExG} {f g : MonoidAlgebra K2 ExG}
    (hf : IsCentralIn K2 M f) (hg : IsCentralIn K2 M g) : IsCentralIn K2 M (f - g) := by
  refine ⟨fun x hx => ?_, fun m hm => ?_⟩
  · by_contra hxM
    apply hx
    have hfx : f.coeff x = 0 := by by_contra hc; exact hxM (hf.1 x hc)
    have hgx : g.coeff x = 0 := by by_contra hc; exact hxM (hg.1 x hc)
    simp [hfx, hgx]
  · rw [conjAlg, mul_sub, sub_mul, ← conjAlg, ← conjAlg, hf.2 m hm, hg.2 m hm]

lemma IsCentralIn.mul {M : Subgroup ExG} {f g : MonoidAlgebra K2 ExG}
    (hf : IsCentralIn K2 M f) (hg : IsCentralIn K2 M g) : IsCentralIn K2 M (f * g) := by
  refine ⟨fun x hx => ?_, fun m hm => ?_⟩
  · rw [monoidAlgebra_eq_sum f, monoidAlgebra_eq_sum g, Finset.sum_mul] at hx
    simp_rw [Finset.mul_sum] at hx
    simp only [smul_mul_assoc, mul_smul_comm, sg_mul] at hx
    by_contra hxM
    apply hx
    rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hu : f.coeff u = 0
    · simp [hu]
    · by_cases hv : g.coeff v = 0
      · simp [hv]
      · have hum : u ∈ M := hf.1 u hu
        have hvm : v ∈ M := hg.1 v hv
        have huv : u * v ≠ x := fun heq => hxM (heq ▸ M.mul_mem hum hvm)
        simp [sg, huv.symm]
  · rw [conjAlg_mul_alg, hf.2 m hm, hg.2 m hm]

/-! ### Brauer projection helpers -/

lemma sg_mul_coeff {G : Type*} [Group G] [Fintype G]
    (u : G) (a : MonoidAlgebra K2 G) (g : G) :
    (MonoidAlgebra.single u (1 : K2) * a).coeff g = a.coeff (u⁻¹ * g) := by
  classical
  conv_lhs => rw [monoidAlgebra_eq_sum a]
  rw [Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single (u⁻¹ * g)]
  · rw [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel_left]
    simp
  · intro h _ hne
    rw [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.coeff_single, smul_eq_mul]
    have hne2 : u * h ≠ g := fun heq => hne (by rw [← heq, inv_mul_cancel_left])
    simp [hne2.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

open Classical in
lemma brauerProj_coeff (U : Subgroup ExG) (a : MonoidAlgebra K2 ExG) (g : ExG) :
    (brauerProj K2 U a).coeff g =
      if g ∈ Subgroup.centralizer (U : Set ExG) then a.coeff g else 0 := by
  unfold brauerProj
  rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single g]
  · split_ifs with hg <;> simp
  · intro h _ hne
    split_ifs <;> simp [hne.symm]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

lemma brauerProj_eq_self {U : Subgroup ExG} {a : MonoidAlgebra K2 ExG}
    (ha : inSubalg K2 (Subgroup.centralizer (U : Set ExG)) a) :
    brauerProj K2 U a = a := by
  ext g
  rw [brauerProj_coeff]
  split_ifs with hg
  · rfl
  · by_contra hc
    exact hg (ha g (Ne.symm hc))

lemma brauerProj_add (U : Subgroup ExG) (x y : MonoidAlgebra K2 ExG) :
    brauerProj K2 U (x + y) = brauerProj K2 U x + brauerProj K2 U y := by
  ext g
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, brauerProj_coeff]
  split_ifs <;> simp

lemma brauerProj_smul (U : Subgroup ExG) (c : K2) (x : MonoidAlgebra K2 ExG) :
    brauerProj K2 U (c • x) = c • brauerProj K2 U x := by
  ext g
  simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, brauerProj_coeff]
  split_ifs <;> simp

lemma brauerProj_mul_sg {U : Subgroup ExG} {u : ExG}
    (hu : u ∈ Subgroup.centralizer (U : Set ExG)) (a : MonoidAlgebra K2 ExG) :
    brauerProj K2 U (sg u * a) = sg u * brauerProj K2 U a := by
  ext g
  rw [brauerProj_coeff, sg_mul_coeff, sg_mul_coeff, brauerProj_coeff]
  have heq : u⁻¹ * g ∈ Subgroup.centralizer (U : Set ExG) ↔
      g ∈ Subgroup.centralizer (U : Set ExG) :=
    (Subgroup.centralizer (U : Set ExG)).mul_mem_cancel_left
      ((Subgroup.centralizer (U : Set ExG)).inv_mem hu)
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (heq.2 h1) h2
  · exact absurd (heq.1 h2) h1
  · rfl

lemma brauerProj_mul_kcomb {U : Subgroup ExG} (hKU : K_sub ≤ Subgroup.centralizer (U : Set ExG))
    (a0 a1 a2 : K2) (x : MonoidAlgebra K2 ExG) :
    brauerProj K2 U ((a0 • sg 1 + a1 • sg t0 + a2 • sg (t0 * t0)) * x) =
      (a0 • sg 1 + a1 • sg t0 + a2 • sg (t0 * t0)) * brauerProj K2 U x := by
  have c0 := hKU K_sub.one_mem
  have c1 := hKU t0_mem_K
  have c2 := hKU (K_sub.mul_mem t0_mem_K t0_mem_K)
  simp only [add_mul, smul_mul_assoc, brauerProj_add, brauerProj_smul,
    brauerProj_mul_sg c0, brauerProj_mul_sg c1, brauerProj_mul_sg c2]

/-! ### Primitivity of `eω` in `K2[C_G(QR)]` and `K2[C_G(P)]` -/

lemma sum_commute_pow_zero {ι R : Type*} [Ring R] (S : Finset ι) (f : ι → R)
    (hpow : ∀ i ∈ S, ∃ k : ℕ, 1 ≤ k ∧ f i ^ k = 0)
    (hcomm : ∀ i j, Commute (f i) (f j)) :
    ∃ N : ℕ, 1 ≤ N ∧ (∑ i ∈ S, f i) ^ N = 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    refine ⟨1, le_rfl, ?_⟩
    simp
  | insert i s hi ih =>
    obtain ⟨k, hk1, hk⟩ := hpow i (Finset.mem_insert_self i s)
    obtain ⟨N, hN1, hN⟩ := ih (fun j hj => hpow j (Finset.mem_insert_of_mem hj))
    refine ⟨k + N, by omega, ?_⟩
    rw [Finset.sum_insert hi]
    have hcomm_sum : Commute (f i) (∑ j ∈ s, f j) :=
      Commute.sum_right s (fun j => f j) (f i) fun j _ => hcomm i j
    rw [hcomm_sum.add_pow]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    by_cases hmk : k ≤ m
    · have hpow_i : f i ^ m = 0 := pow_eq_zero_of_le hmk hk
      simp [hpow_i]
    · have hmN : N ≤ k + N - m := by omega
      have hpow_s : (∑ j ∈ s, f j) ^ (k + N - m) = 0 := pow_eq_zero_of_le hmN hN
      simp [hpow_s]

lemma m_pow_four_of_sx_zero {m : ExG} (hs : m.s = 0) (hx : m.x = 0) :
    m ^ 4 = ⟨0, 0, m.c, 0, 0⟩ := by
  have hm2 : m * m = ⟨2 * m.a, 0, 2 * m.c, 0, 0⟩ := by
    apply ExG.ext
    · simp only [ExG.mul_a, hs, hx, epsZ_zero, delta2]
      simp; ring
    · simp only [ExG.mul_b, zmod2_add_self]
    · simp only [ExG.mul_c, hs, hx, add_zero, epsZ_zero]
      simp; ring
    · simp only [ExG.mul_s, hs, add_zero]
    · simp only [ExG.mul_x, hx, add_zero]
  have hm4 : m ^ 4 = (m * m) * (m * m) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
  rw [hm4, hm2]
  apply ExG.ext
  · simp only [ExG.mul_a, epsZ_zero, delta2]
    simp
    have h4 : (4 : ZMod 4) = 0 := by decide
    linear_combination m.a * h4
  · rfl
  · simp only [ExG.mul_c, add_zero, epsZ_zero]
    simp
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination m.c * h3
  · rfl
  · rfl

lemma sg_k_elt_mul_eω {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) (c : ZMod 3) :
    sg ⟨0, 0, c, 0, 0⟩ * eω ω = ω ^ c.val • eω ω := by
  rcases zmod3_eq c with rfl | rfl | rfl
  · have h1 : (⟨0, 0, 0, 0, 0⟩ : ExG) = 1 := rfl
    rw [h1, sg_one, one_mul, ZMod.val_zero, pow_zero, one_smul]
  · have ht : (⟨0, 0, 1, 0, 0⟩ : ExG) = t0 := rfl
    rw [ht, ZMod.val_one, pow_one, sg_t0_mul_eω hω]
  · have ht2 : (⟨0, 0, 2, 0, 0⟩ : ExG) = t0 * t0 := t0_mul_t0.symm
    have h2v : (2 : ZMod 3).val = 2 := by decide
    rw [ht2, h2v, ← sg_mul, mul_assoc, sg_t0_mul_eω hω, mul_smul_comm, sg_t0_mul_eω hω,
      smul_smul, ← sq]

lemma char2_sub_pow_four {R : Type*} [Ring R] [Algebra K2 R] {A B : R} (hAB : Commute A B) :
    (A - B) ^ 4 = A ^ 4 - B ^ 4 := by
  have h2 : (2 : K2) = 0 := two_eq_zero
  have h2R : (2 : R) = 0 := by
    rw [← map_ofNat (algebraMap K2 R) 2, h2, map_zero]
  have hsq : (A - B) ^ 2 = A ^ 2 - B ^ 2 := by
    rw [sq, sub_mul, mul_sub, mul_sub, ← sq, ← sq, hAB.eq]
    have : A ^ 2 - B * A - (B * A - B ^ 2) = A ^ 2 - B ^ 2 - 2 * (B * A) + 2 * B ^ 2 := by
      noncomm_ring
    rw [this, h2R, zero_mul, zero_mul, sub_zero, add_zero]
  have hsq_comm : Commute (A ^ 2) (B ^ 2) := (hAB.pow_left 2).pow_right 2
  have hsq2 : (A ^ 2 - B ^ 2) ^ 2 = (A ^ 2) ^ 2 - (B ^ 2) ^ 2 := by
    rw [sq, sub_mul, mul_sub, mul_sub, ← sq, ← sq, hsq_comm.eq]
    have : (A ^ 2) ^ 2 - B ^ 2 * A ^ 2 - (B ^ 2 * A ^ 2 - (B ^ 2) ^ 2) =
        (A ^ 2) ^ 2 - (B ^ 2) ^ 2 - 2 * (B ^ 2 * A ^ 2) + 2 * (B ^ 2) ^ 2 := by
      noncomm_ring
    rw [this, h2R, zero_mul, zero_mul, sub_zero, add_zero]
  calc (A - B) ^ 4 = ((A - B) ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    _ = (A ^ 2 - B ^ 2) ^ 2 := by rw [hsq]
    _ = (A ^ 2) ^ 2 - (B ^ 2) ^ 2 := hsq2
    _ = A ^ 4 - B ^ 4 := by rw [← pow_mul, ← pow_mul]

lemma abelian_isBlock_eω {ω : K2} (hω : ω ^ 2 + ω + 1 = 0)
    (M : Subgroup ExG) (hKM : K_sub ≤ M) (hMle : M ≤ Subgroup.centralizer (QR_sub : Set ExG)) :
    IsBlock K2 M (eω ω) := by
  classical
  have hsx : ∀ m ∈ M, m.s = 0 ∧ m.x = 0 := fun m hm =>
    (mem_centralizer_QR_iff m).1 (hMle hm)
  have hcomm : ∀ u v : ExG, u ∈ M → v ∈ M → u * v = v * u := fun u v hu hv =>
    centralizer_QR_comm (hMle hu) (hMle hv)
  refine ⟨eω_ne_zero ω, eω_mul_eω hω, isCentralIn_eω M hKM hsx, fun f hf hff hfe => ?_⟩
  let lam : ExG → K2 := fun m => ω ^ m.c.val
  let S : Finset ExG := Finset.univ.filter (· ∈ M)
  let c_f : K2 := ∑ m ∈ S, f.coeff m * lam m
  let term : ExG → MonoidAlgebra K2 ExG := fun m =>
    f.coeff m • ((sg m - lam m • 1) * eω ω)
  let n_f : MonoidAlgebra K2 ExG := ∑ m ∈ S, term m
  have hf_sum : f = ∑ m ∈ S, f.coeff m • sg m := by
    conv_lhs => rw [monoidAlgebra_eq_sum f]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rfl
    · have h0 : f.coeff m = 0 := by
        by_contra hnz
        exact hm (hf.1 m hnz)
      simp [h0]
  have hsplit : f = c_f • eω ω + n_f := by
    calc f = f * eω ω := hfe.symm
      _ = ∑ m ∈ S, f.coeff m • (sg m * eω ω) := by
          conv_lhs => rw [hf_sum]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by rw [smul_mul_assoc]
      _ = ∑ m ∈ S, (f.coeff m * lam m) • eω ω + ∑ m ∈ S, term m := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp [term]
          rw [← smul_smul, ← smul_add, sub_mul, smul_mul_assoc, one_mul, add_sub_cancel]
      _ = c_f • eω ω + n_f := by
          rw [← Finset.sum_smul]
  have heω_n : eω ω * n_f = n_f := by
    dsimp [n_f, term]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter] at hm
    rw [mul_smul_comm]
    congr 1
    have hcm : Commute (eω ω) (sg m - lam m • 1) := by
      have hm_c : sg m * eω ω = eω ω * sg m :=
        central_mul_comm (@isCentralIn_eω ω M hKM hsx) hm.2
      have hl : (lam m • (1 : MonoidAlgebra K2 ExG)) * eω ω = eω ω * (lam m • 1) := by
        simp
      exact (Commute.sub_right hm_c.symm hl.symm)
    rw [← mul_assoc, hcm.eq, mul_assoc, eω_mul_eω hω]
  have hn_comm_e : Commute n_f (eω ω) := by
    dsimp [n_f, term]
    refine Commute.sum_left S (fun m => term m) (eω ω) fun m hm => ?_
    rw [Finset.mem_filter] at hm
    have hm_c : (sg m - lam m • 1) * eω ω = eω ω * (sg m - lam m • 1) := by
      have h1 := (central_mul_comm (@isCentralIn_eω ω M hKM hsx) hm.2).symm
      simp [sub_mul, mul_sub, h1]
    dsimp [term]
    simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [← mul_assoc (eω ω), ← hm_c, mul_assoc, eω_mul_eω hω]
  have hterm_pow : ∀ m ∈ S, ∃ k : ℕ, 1 ≤ k ∧ term m ^ k = 0 := by
    intro m hm
    rw [Finset.mem_filter] at hm
    refine ⟨4, by decide, ?_⟩
    dsimp [term]
    rw [smul_pow]
    have hcm : Commute (sg m - lam m • (1 : MonoidAlgebra K2 ExG)) (eω ω) := by
      have h1 := (central_mul_comm (@isCentralIn_eω ω M hKM hsx) hm.2).symm
      simp [Commute, SemiconjBy, sub_mul, mul_sub, h1]
    have he4 : eω ω ^ 4 = eω ω := by
      calc eω ω ^ 4 = (eω ω * eω ω) * (eω ω * eω ω) := by
            rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
        _ = eω ω := by rw [eω_mul_eω hω, eω_mul_eω hω]
    rw [hcm.mul_pow, he4]
    have hsglam : Commute (sg m) (lam m • (1 : MonoidAlgebra K2 ExG)) := by
      simp [Commute, SemiconjBy]
    rw [char2_sub_pow_four hsglam]
    have hmsx := hsx m hm.2
    have hm4 := m_pow_four_of_sx_zero hmsx.1 hmsx.2
    have hsg4 : sg m ^ 4 = sg (m ^ 4) := by
      calc sg m ^ 4 = (sg m * sg m) * (sg m * sg m) := by
            rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
        _ = sg (m * m * (m * m)) := by simp only [sg_mul]
        _ = sg (m ^ 4) := by congr 1; rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
    have hlam4 : (lam m • (1 : MonoidAlgebra K2 ExG)) ^ 4 = lam m • 1 := by
      rw [smul_pow, one_pow]
      have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
      have hlam_eq : lam m ^ 4 = lam m := by
        dsimp [lam]
        rw [← pow_mul]
        have hmul4 : m.c.val * 4 = 3 * m.c.val + m.c.val := by omega
        rw [hmul4, pow_add, pow_mul, hω3, one_pow, one_mul]
      rw [hlam_eq]
    rw [hsg4, hm4, hlam4, sub_mul, sg_k_elt_mul_eω hω m.c, smul_mul_assoc, one_mul, sub_self,
      smul_zero]
  have hterm_comm : ∀ m1 m2 : ExG, Commute (term m1) (term m2) := by
    intro m1 m2
    by_cases hm1 : m1 ∈ M
    · by_cases hm2 : m2 ∈ M
      · dsimp [term]
        have h12 : sg m1 * sg m2 = sg m2 * sg m1 := by
          rw [sg_mul, sg_mul, hcomm m1 m2 hm1 hm2]
        have he1 := (central_mul_comm (@isCentralIn_eω ω M hKM hsx) hm1).symm
        have he2 := (central_mul_comm (@isCentralIn_eω ω M hKM hsx) hm2).symm
        simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [mul_comm (f.coeff m1) (f.coeff m2)]
        congr 1
        simp only [sub_mul, mul_sub, one_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
        rw [eω_mul_eω hω]
        have b1 : (sg m1 * eω ω) * (sg m2 * eω ω) = sg m1 * sg m2 * eω ω := by
          calc (sg m1 * eω ω) * (sg m2 * eω ω)
              = sg m1 * (eω ω * sg m2) * eω ω := by simp only [mul_assoc]
            _ = sg m1 * (sg m2 * eω ω) * eω ω := by rw [he2]
            _ = sg m1 * sg m2 * (eω ω * eω ω) := by simp only [mul_assoc]
            _ = sg m1 * sg m2 * eω ω := by rw [eω_mul_eω hω]
        have b2 : (sg m2 * eω ω) * (sg m1 * eω ω) = sg m2 * sg m1 * eω ω := by
          calc (sg m2 * eω ω) * (sg m1 * eω ω)
              = sg m2 * (eω ω * sg m1) * eω ω := by simp only [mul_assoc]
            _ = sg m2 * (sg m1 * eω ω) * eω ω := by rw [he1]
            _ = sg m2 * sg m1 * (eω ω * eω ω) := by simp only [mul_assoc]
            _ = sg m2 * sg m1 * eω ω := by rw [eω_mul_eω hω]
        have b3 : (sg m1 * eω ω) * eω ω = sg m1 * eω ω := by rw [mul_assoc, eω_mul_eω hω]
        have b4 : (sg m2 * eω ω) * eω ω = sg m2 * eω ω := by rw [mul_assoc, eω_mul_eω hω]
        have b5 : eω ω * (sg m2 * eω ω) = sg m2 * eω ω := by
          rw [← mul_assoc, he2, mul_assoc, eω_mul_eω hω]
        have b6 : eω ω * (sg m1 * eω ω) = sg m1 * eω ω := by
          rw [← mul_assoc, he1, mul_assoc, eω_mul_eω hω]
        rw [b1, b2, b3, b4, b5, b6, h12, mul_comm (lam m1) (lam m2)]
        abel
      · have h0 : f.coeff m2 = 0 := by by_contra hc; exact hm2 (hf.1 m2 hc)
        simp [term, h0]
    · have h0 : f.coeff m1 = 0 := by by_contra hc; exact hm1 (hf.1 m1 hc)
      simp [term, h0]
  obtain ⟨N, hN1, hN⟩ := sum_commute_pow_zero S term hterm_pow hterm_comm
  change n_f ^ N = 0 at hN
  have hf_sq : c_f • eω ω + n_f = c_f ^ 2 • eω ω + n_f ^ 2 := by
    have heq := hff
    conv_lhs at heq => rw [hsplit]
    conv_rhs at heq => rw [hsplit]
    have hexp : (c_f • eω ω + n_f) * (c_f • eω ω + n_f) = c_f ^ 2 • eω ω + n_f ^ 2 := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        eω_mul_eω hω, mul_smul_comm, smul_mul_assoc, hn_comm_e.eq, heω_n, ← sq, ← sq]
      have h2n : c_f • n_f + c_f • n_f = 0 := alg_add_self _
      calc c_f ^ 2 • eω ω + c_f • n_f + (c_f • n_f + n_f ^ 2)
          = c_f ^ 2 • eω ω + (c_f • n_f + c_f • n_f) + n_f ^ 2 := by abel
        _ = c_f ^ 2 • eω ω + n_f ^ 2 := by rw [h2n, add_zero]
    rw [hexp] at heq
    exact heq.symm
  have hcf_rel : (c_f ^ 2 - c_f) • eω ω = n_f * (1 - n_f) := by
    have heq : (c_f ^ 2 - c_f) • eω ω = n_f - n_f ^ 2 := by
      rw [sub_smul]
      apply eq_of_sub_eq_zero
      calc c_f ^ 2 • eω ω - c_f • eω ω - (n_f - n_f ^ 2)
          = (c_f ^ 2 • eω ω + n_f ^ 2) - (c_f • eω ω + n_f) := by abel
        _ = 0 := by rw [hf_sq.symm, sub_self]
    rw [heq, mul_sub, mul_one, sq]
  have hcf_pow : ((c_f ^ 2 - c_f) ^ N) • eω ω = 0 := by
    have heω_pow : ∀ m : ℕ, 1 ≤ m → eω ω ^ m = eω ω := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [pow_succ, ih, eω_mul_eω hω]
    have heω_N : eω ω ^ N = eω ω := heω_pow N hN1
    calc ((c_f ^ 2 - c_f) ^ N) • eω ω = ((c_f ^ 2 - c_f) ^ N) • (eω ω ^ N) := by rw [heω_N]
      _ = ((c_f ^ 2 - c_f) • eω ω) ^ N := (smul_pow _ _ _).symm
      _ = (n_f * (1 - n_f)) ^ N := by rw [hcf_rel]
      _ = n_f ^ N * (1 - n_f) ^ N := (Commute.sub_right (Commute.one_right n_f) rfl).mul_pow N
      _ = 0 := by rw [hN, zero_mul]
  have hcf_zero_or_one : c_f = 0 ∨ c_f = 1 := by
    have hs : (c_f ^ 2 - c_f) ^ N = 0 := by
      by_contra hne
      have h0 : eω ω = 0 := by
        calc eω ω = ((c_f ^ 2 - c_f) ^ N)⁻¹ • (((c_f ^ 2 - c_f) ^ N) • eω ω) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = 0 := by rw [hcf_pow, smul_zero]
      exact eω_ne_zero ω h0
    have hs1 : c_f ^ 2 - c_f = 0 := by
      by_contra hc
      exact pow_ne_zero N hc hs
    have hfac : c_f * (c_f - 1) = 0 := by linear_combination hs1
    rcases mul_eq_zero.1 hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  rcases hcf_zero_or_one with hc0 | hc1
  · left
    rw [hsplit, hc0, zero_smul, zero_add] at hff ⊢
    have hfn : ∀ k : ℕ, 1 ≤ k → n_f ^ k = n_f := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [pow_succ, ih]; exact hff
    rw [← hfn N hN1, hN]
  · right
    have hdiff : eω ω - f = -n_f := by
      rw [hsplit, hc1, one_smul]
      abel
    have hdiff_sq : (eω ω - f) ^ 2 = eω ω - f := by
      have he_f : eω ω * f = f := by
        have hcm := central_mul_kcomb hf hKM 1 (ω ^ 2) ω
        have heq : (1 : K2) • sg 1 + ω ^ 2 • sg t0 + ω • sg (t0 * t0) = eω ω := by
          simp [eω]
        rw [heq] at hcm
        rw [hcm, hfe]
      rw [sq, sub_mul, mul_sub, mul_sub, eω_mul_eω hω, he_f, hfe, hff]
      have : eω ω - f - (f - f) = eω ω - f := by simp
      exact this
    have hdiff_pow : ∀ k : ℕ, 1 ≤ k → (eω ω - f) ^ k = eω ω - f := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [pow_succ, ih, ← sq]; exact hdiff_sq
    have hzero : eω ω - f = 0 := by
      rw [← hdiff_pow N hN1, hdiff, neg_pow, hN, mul_zero]
    exact (sub_eq_zero.1 hzero).symm

/-! ### Primitivity of `b0` in `K2[ExG]` and `K2[C_G(Q)]` via `S3` quotient -/

def pi1 : ExG →* G12 where
  toFun g := ⟨g.c, g.s, g.x⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def pi2 : G12 →* S3 where
  toFun g := ⟨g.c, g.s + g.x⟩
  map_one' := rfl
  map_mul' g1 g2 := by
    apply S3.ext
    · rfl
    · change (g1.s + g2.s) + (g1.x + g2.x) = (g1.s + g1.x) + (g2.s + g2.x); ring

def piS3 : ExG →* S3 := pi2.comp pi1

abbrev Pi1 : MonoidAlgebra K2 ExG →ₐ[K2] MonoidAlgebra K2 G12 :=
  MonoidAlgebra.mapDomainAlgHom K2 K2 pi1

abbrev Pi2 : MonoidAlgebra K2 G12 →ₐ[K2] MonoidAlgebra K2 S3 :=
  MonoidAlgebra.mapDomainAlgHom K2 K2 pi2

abbrev PiS3 : MonoidAlgebra K2 ExG →ₐ[K2] MonoidAlgebra K2 S3 :=
  MonoidAlgebra.mapDomainAlgHom K2 K2 piS3

lemma PiS3_eq (z : MonoidAlgebra K2 ExG) : PiS3 z = Pi2 (Pi1 z) := by
  rw [monoidAlgebra_eq_sum z]
  simp only [map_sum, map_smul, Pi1, Pi2, PiS3, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, piS3, MonoidHom.comp_apply]

abbrev sg12 (g : G12) : MonoidAlgebra K2 G12 := MonoidAlgebra.single g (1 : K2)
abbrev sg3 (g : S3) : MonoidAlgebra K2 S3 := MonoidAlgebra.single g (1 : K2)

lemma sg12_mul (g h : G12) : sg12 g * sg12 h = sg12 (g * h) := by
  rw [sg12, sg12, sg12, MonoidAlgebra.single_mul_single, one_mul]

lemma sg3_mul (g h : S3) : sg3 g * sg3 h = sg3 (g * h) := by
  rw [sg3, sg3, sg3, MonoidAlgebra.single_mul_single, one_mul]

lemma ker_Pi2_sq_zero (w : MonoidAlgebra K2 G12) (hw : Pi2 w = 0) : w * w = 0 := by
  let sx12 : G12 := ⟨0, 1, 1⟩
  have hsx_sq : sx12 * sx12 = 1 := by decide
  have hsx_comm : ∀ y : G12, y * sx12 = sx12 * y := by
    intro ⟨c, s, x⟩
    have h2 : s + x = (s + 1) + (x + 1) := by
      have : (2 : ZMod 2) = 0 := by decide
      linear_combination -this
    have hsum : (1 : ZMod 2) + 1 = 0 := by decide
    apply G12.ext
    · change c + (epsZ (s + x) : ZMod 3) * 0 = 0 + (epsZ ((1 : ZMod 2) + 1) : ZMod 3) * c
      rw [hsum, epsZ_zero]; simp
    · change s + 1 = 1 + s; ring
    · change x + 1 = 1 + x; ring
  have h1sx_comm : ∀ a : MonoidAlgebra K2 G12, a * (1 + sg12 sx12) = (1 + sg12 sx12) * a := by
    intro a
    rw [monoidAlgebra_eq_sum a, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul,
      sg12_mul, sg12_mul, hsx_comm y]
  have h1sx_sq : (1 + sg12 sx12) * (1 + sg12 sx12) = 0 := by
    have hsx : sg12 sx12 * sg12 sx12 = 1 := by
      rw [sg12_mul, hsx_sq, sg12, ← MonoidAlgebra.one_def]
    have h1 : (1 : MonoidAlgebra K2 G12) + 1 = 0 := alg_add_self _
    have h2 : sg12 sx12 + sg12 sx12 = 0 := alg_add_self _
    calc (1 + sg12 sx12) * (1 + sg12 sx12)
        = (1 + sg12 sx12) + (sg12 sx12 + 1) := by
            simp only [add_mul, mul_add, one_mul, mul_one, hsx]
      _ = (1 + 1) + (sg12 sx12 + sg12 sx12) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  have hcoeff : ∀ (c : ZMod 3) (u : ZMod 2),
      w.coeff ⟨c, 1, u + 1⟩ = w.coeff ⟨c, 0, u⟩ := by
    intro c u
    have hc0 := congrArg (fun a : MonoidAlgebra K2 S3 => a.coeff ⟨c, u⟩) hw
    rw [monoidAlgebra_eq_sum w, map_sum, MonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply] at hc0
    have hfib : (∑ y : G12, (Pi2 (w.coeff y • sg12 y)).coeff ⟨c, u⟩) =
        w.coeff ⟨c, 0, u⟩ + w.coeff ⟨c, 1, u + 1⟩ := by
      have h1 : ∀ y : G12, (Pi2 (w.coeff y • sg12 y)).coeff ⟨c, u⟩ =
          if y = ⟨c, 0, u⟩ ∨ y = ⟨c, 1, u + 1⟩ then w.coeff y else 0 := by
        intro ⟨cy, sy, xy⟩
        rw [map_smul, Pi2, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
          MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          MonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hcy : cy = c
        · subst hcy
          have hiff : pi2 ⟨cy, sy, xy⟩ = ⟨cy, u⟩ ↔
              (⟨cy, sy, xy⟩ : G12) = ⟨cy, 0, u⟩ ∨ (⟨cy, sy, xy⟩ : G12) = ⟨cy, 1, u + 1⟩ := by
            rcases zmod2_eq_zero_or_one sy with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one xy with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
              simp [pi2, S3.ext_iff, G12.ext_iff]
          by_cases hp : pi2 ⟨cy, sy, xy⟩ = ⟨cy, u⟩
          · rw [if_pos hp, mul_one, if_pos (hiff.mp hp)]
          · rw [if_neg hp, mul_zero, if_neg (fun h => hp (hiff.mpr h))]
        · have hne1 : pi2 ⟨cy, sy, xy⟩ ≠ ⟨c, u⟩ := fun h => hcy (congrArg S3.c h)
          have hne2 : (⟨cy, sy, xy⟩ : G12) ≠ ⟨c, 0, u⟩ := fun h => hcy (congrArg G12.c h)
          have hne3 : (⟨cy, sy, xy⟩ : G12) ≠ ⟨c, 1, u + 1⟩ := fun h => hcy (congrArg G12.c h)
          rw [if_neg hne1, mul_zero, if_neg (not_or.mpr ⟨hne2, hne3⟩)]
      simp_rw [h1]
      have hne : (⟨c, 0, u⟩ : G12) ≠ ⟨c, 1, u + 1⟩ := by
        intro heq
        have hs := congrArg G12.s heq
        simp at hs
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun y : G12 => y = ⟨c, 0, u⟩ ∨ y = ⟨c, 1, u + 1⟩) =
          {⟨c, 0, u⟩, ⟨c, 1, u + 1⟩} := by
        ext y; simp
      rw [hfilt, Finset.sum_pair hne]
    rw [hfib] at hc0
    have hzero : (w.coeff ⟨c, 1, u + 1⟩ : K2) + w.coeff ⟨c, 0, u⟩ = 0 := by
      simpa [add_comm] using hc0
    have h2 : (2 : K2) = 0 := two_eq_zero
    linear_combination hzero - w.coeff ⟨c, 0, u⟩ * h2
  have hw_fac : w = (∑ p : ZMod 3 × ZMod 2, w.coeff ⟨p.1, 0, p.2⟩ • sg12 ⟨p.1, 0, p.2⟩) *
      (1 + sg12 sx12) := by
    rw [Finset.sum_mul]
    have heq1 : (∑ p : ZMod 3 × ZMod 2, (w.coeff ⟨p.1, 0, p.2⟩ • sg12 ⟨p.1, 0, p.2⟩) *
        (1 + sg12 sx12)) =
        ∑ p : ZMod 3 × ZMod 2, (w.coeff ⟨p.1, 0, p.2⟩ • sg12 ⟨p.1, 0, p.2⟩ +
          w.coeff ⟨p.1, 1, p.2 + 1⟩ • sg12 ⟨p.1, 1, p.2 + 1⟩) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_mul_assoc, mul_add, mul_one, sg12_mul, smul_add, hcoeff p.1 p.2]
      have hmul : (⟨p.1, 0, p.2⟩ : G12) * sx12 = ⟨p.1, 1, p.2 + 1⟩ := by
        apply G12.ext
        · change p.1 + (epsZ (0 + p.2) : ZMod 3) * 0 = p.1; ring
        · rfl
        · rfl
      rw [hmul]
    rw [heq1, Finset.sum_add_distrib]
    have hpart : (∑ y : G12, w.coeff y • sg12 y) =
        (∑ p : ZMod 3 × ZMod 2, w.coeff ⟨p.1, 0, p.2⟩ • sg12 ⟨p.1, 0, p.2⟩) +
        (∑ p : ZMod 3 × ZMod 2, w.coeff ⟨p.1, 1, p.2 + 1⟩ • sg12 ⟨p.1, 1, p.2 + 1⟩) := by
      let e3 : (ZMod 3 × ZMod 2) × ZMod 2 ≃ G12 :=
        { toFun := fun ⟨(c, u), v⟩ => ⟨c, v, u + v⟩
          invFun := fun y => ((y.c, y.x + y.s), y.s)
          left_inv := fun ⟨(c, u), v⟩ => by
            ext
            · rfl
            · change (u + v) + v = u
              rw [add_assoc, zmod2_add_self, add_zero]
            · rfl
          right_inv := fun ⟨c, s, x⟩ => by
            apply G12.ext
            · rfl
            · rfl
            · change (x + s) + s = x
              rw [add_assoc, zmod2_add_self, add_zero] }
      rw [← Fintype.sum_equiv e3 _ (fun y => w.coeff y • sg12 y) (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right]
      have h2u : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      simp_rw [h2u, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      simp [e3, add_zero]
    conv_lhs => rw [monoidAlgebra_eq_sum w]
    exact hpart
  have hw2 : w * w = 0 := by
    rw [hw_fac]
    set A := ∑ p : ZMod 3 × ZMod 2, w.coeff ⟨p.1, 0, p.2⟩ • sg12 ⟨p.1, 0, p.2⟩
    calc (A * (1 + sg12 sx12)) * (A * (1 + sg12 sx12))
        = A * ((1 + sg12 sx12) * A) * (1 + sg12 sx12) := by simp only [mul_assoc]
      _ = A * (A * (1 + sg12 sx12)) * (1 + sg12 sx12) := by rw [h1sx_comm A]
      _ = (A * A) * ((1 + sg12 sx12) * (1 + sg12 sx12)) := by simp only [mul_assoc]
      _ = 0 := by rw [h1sx_sq, mul_zero]
  exact hw2

/-! ### Kernel of `Pi1` and nilpotency filtration -/

def dq : MonoidAlgebra K2 ExG := sg q0 - 1
def dr : MonoidAlgebra K2 ExG := sg r0 - 1

lemma dq_comm_dr : dq * dr = dr * dq := by
  have hqr : q0 * r0 = r0 * q0 := by decide
  unfold dq dr
  simp only [sub_mul, mul_sub, one_mul, mul_one, sg_mul, hqr]
  abel

lemma dq_pow_four : dq ^ 4 = 0 := by
  have hcm : Commute (sg q0) (1 : MonoidAlgebra K2 ExG) := Commute.one_right _
  have hq4 : q0 * q0 * (q0 * q0) = 1 := by decide
  have hsg4 : sg q0 ^ 4 = 1 := by
    calc sg q0 ^ 4 = (sg q0 * sg q0) * (sg q0 * sg q0) := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
      _ = sg (q0 * q0 * (q0 * q0)) := by simp only [sg_mul]
      _ = 1 := by rw [hq4, sg_one]
  calc dq ^ 4 = (sg q0 - 1) ^ 4 := rfl
    _ = sg q0 ^ 4 - 1 ^ 4 := char2_sub_pow_four hcm
    _ = 0 := by rw [hsg4, one_pow, sub_self]

lemma dr_sq : dr ^ 2 = 0 := by
  have h2R : (2 : MonoidAlgebra K2 ExG) = 0 := by
    rw [← map_ofNat (algebraMap K2 (MonoidAlgebra K2 ExG)) 2, two_eq_zero, map_zero]
  unfold dr
  simp only [sq, sub_mul, mul_sub, one_mul, mul_one, sg_mul, r0_sq, sg_one]
  have hsub : (1 : MonoidAlgebra K2 ExG) - sg r0 - (sg r0 - 1) = 2 * 1 - 2 * sg r0 := by
    noncomm_ring
  rw [hsub]
  simp only [h2R, zero_mul, sub_zero]

def filt (m : ℕ) : Submodule K2 (MonoidAlgebra K2 ExG) :=
  Submodule.span K2 {a | ∃ (g : ExG) (i j : ℕ), m ≤ i + j ∧ a = sg g * dq ^ i * dr ^ j}

lemma filt_anti {m n : ℕ} (hmn : m ≤ n) : filt n ≤ filt m := by
  refine Submodule.span_mono ?_
  rintro a ⟨g, i, j, hij, ha⟩
  exact ⟨g, i, j, hmn.trans hij, ha⟩

lemma sg_mul_mem_filt (h : ExG) {m : ℕ} {a : MonoidAlgebra K2 ExG} (ha : a ∈ filt m) :
    sg h * a ∈ filt m := by
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨g, i, j, hij, rfl⟩
    refine Submodule.subset_span ⟨h * g, i, j, hij, ?_⟩
    rw [← mul_assoc, ← mul_assoc, sg_mul]
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih

lemma mem_filt_mul_dq {m : ℕ} {a : MonoidAlgebra K2 ExG} (ha : a ∈ filt m) :
    a * dq ∈ filt (m + 1) := by
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨g, i, j, hij, rfl⟩
    refine Submodule.subset_span ⟨g, i + 1, j, by omega, ?_⟩
    have hcomm : dr ^ j * dq = dq * dr ^ j := (Commute.pow_left dq_comm_dr.symm j).eq
    calc (sg g * dq ^ i * dr ^ j) * dq
        = sg g * dq ^ i * (dr ^ j * dq) := by simp only [mul_assoc]
      _ = sg g * dq ^ i * (dq * dr ^ j) := by rw [hcomm]
      _ = sg g * (dq ^ i * dq) * dr ^ j := by simp only [mul_assoc]
      _ = sg g * dq ^ (i + 1) * dr ^ j := by rw [← pow_succ]
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

lemma mem_filt_mul_dr {m : ℕ} {a : MonoidAlgebra K2 ExG} (ha : a ∈ filt m) :
    a * dr ∈ filt (m + 1) := by
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨g, i, j, hij, rfl⟩
    refine Submodule.subset_span ⟨g, i, j + 1, by omega, ?_⟩
    calc (sg g * dq ^ i * dr ^ j) * dr
        = sg g * dq ^ i * (dr ^ j * dr) := by simp only [mul_assoc]
      _ = sg g * dq ^ i * dr ^ (j + 1) := by rw [← pow_succ]
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

lemma conj_q0_inv (h : ExG) :
    h⁻¹ * q0 * h = if h.x = 0 then q0 else q0 * q0 * q0 := by
  rcases h with ⟨ha, hb, hc, hs, hx⟩
  rcases zmod2_eq_zero_or_one hx with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one hs with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one hb with rfl | rfl <;>
    · apply ExG.ext <;> simp [ExG.mul_a, ExG.mul_b, ExG.mul_c, ExG.mul_s, ExG.mul_x,
        ExG.inv_a, ExG.inv_b, ExG.inv_c, ExG.inv_s, ExG.inv_x,
        q0, epsZ, delta2, ind4] <;> ring_nf <;> decide

lemma conj_r0_inv (h : ExG) :
    h⁻¹ * r0 * h = if h.s = 0 then r0 else r0 * (q0 * q0) := by
  rcases h with ⟨ha, hb, hc, hs, hx⟩
  rcases zmod2_eq_zero_or_one hs with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one hx with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one hb with rfl | rfl <;>
    · apply ExG.ext <;> simp [ExG.mul_a, ExG.mul_b, ExG.mul_c, ExG.mul_s, ExG.mul_x,
        ExG.inv_a, ExG.inv_b, ExG.inv_c, ExG.inv_s, ExG.inv_x,
        r0, q0, epsZ, delta2, ind4] <;> ring_nf <;> decide

lemma sg_q0_cube_sub_one : sg (q0 * q0 * q0) - 1 = dq + dq ^ 2 + dq ^ 3 := by
  have h1 : sg q0 = 1 + dq := by unfold dq; abel
  have h2 : (2 : MonoidAlgebra K2 ExG) = 0 := by
    rw [← map_ofNat (algebraMap K2 (MonoidAlgebra K2 ExG)) 2, two_eq_zero, map_zero]
  calc sg (q0 * q0 * q0) - 1 = (1 + dq) * (1 + dq) * (1 + dq) - 1 := by
        rw [← h1, sg_mul, sg_mul]
    _ = (dq + dq ^ 2 + dq ^ 3) + (2 * dq + 2 * dq ^ 2) := by noncomm_ring
    _ = dq + dq ^ 2 + dq ^ 3 := by simp only [h2, zero_mul, add_zero]

lemma sg_r0_q0_sq_sub_one : sg (r0 * (q0 * q0)) - 1 = dr + dq ^ 2 + dq ^ 2 * dr := by
  have hq : sg q0 = 1 + dq := by unfold dq; abel
  have hr : sg r0 = 1 + dr := by unfold dr; abel
  have h2 : (2 : MonoidAlgebra K2 ExG) = 0 := by
    rw [← map_ofNat (algebraMap K2 (MonoidAlgebra K2 ExG)) 2, two_eq_zero, map_zero]
  have hq2 : sg (q0 * q0) = 1 + dq ^ 2 := by
    rw [← sg_mul, hq]
    have : (1 + dq) * (1 + dq) = 1 + dq ^ 2 + 2 * dq := by noncomm_ring
    rw [this, h2, zero_mul, add_zero]
  calc sg (r0 * (q0 * q0)) - 1 = (1 + dr) * (1 + dq ^ 2) - 1 := by rw [← sg_mul, hr, hq2]
    _ = dr + dq ^ 2 + dr * dq ^ 2 := by noncomm_ring
    _ = dr + dq ^ 2 + dq ^ 2 * dr := by
        rw [(Commute.pow_right dq_comm_dr.symm 2).eq]

lemma sg_mul_mem_filt_of_add {m : ℕ} {a : MonoidAlgebra K2 ExG} (ha : a ∈ filt m)
    (h : ExG) : a * sg h ∈ filt m := by
  induction m using Nat.strong_induction_on generalizing a h with
  | _ m ih =>
    rcases m with _ | m
    · rw [monoidAlgebra_eq_sum (a * sg h)]
      refine Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨g, 0, 0, Nat.zero_le _, by simp [sg]⟩
    · induction ha using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨g, i, j, hij, rfl⟩
        by_cases hj : 1 ≤ j
        · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
          have hsub : sg g * dq ^ i * dr ^ j' ∈ filt m :=
            Submodule.subset_span ⟨g, i, j', by omega, rfl⟩
          have hIH := ih m (Nat.lt_succ_self m) hsub h
          have hdr_conj : dr * sg h = sg h * (sg (h⁻¹ * r0 * h) - 1) := by
            unfold dr
            rw [sub_mul, mul_sub, one_mul, mul_one, sg_mul, sg_mul]
            have : h * (h⁻¹ * r0 * h) = r0 * h := by group
            rw [this]
          have hstep : sg g * dq ^ i * dr ^ (j' + 1) * sg h =
              (sg g * dq ^ i * dr ^ j' * sg h) * (sg (h⁻¹ * r0 * h) - 1) := by
            calc sg g * dq ^ i * dr ^ (j' + 1) * sg h
                = (sg g * dq ^ i * dr ^ j') * (dr * sg h) := by
                    simp only [pow_succ, mul_assoc]
              _ = (sg g * dq ^ i * dr ^ j') * (sg h * (sg (h⁻¹ * r0 * h) - 1)) := by
                    rw [hdr_conj]
              _ = (sg g * dq ^ i * dr ^ j' * sg h) * (sg (h⁻¹ * r0 * h) - 1) := by
                    simp only [mul_assoc]
          rw [hstep, conj_r0_inv h]
          split_ifs
          · change (sg g * dq ^ i * dr ^ j' * sg h) * dr ∈ filt (m + 1)
            exact mem_filt_mul_dr hIH
          · rw [sg_r0_q0_sq_sub_one, mul_add, mul_add]
            refine Submodule.add_mem _ (Submodule.add_mem _ (mem_filt_mul_dr hIH) ?_) ?_
            · have h1 := mem_filt_mul_dq hIH
              have h2 := mem_filt_mul_dq h1
              have heq : (sg g * dq ^ i * dr ^ j' * sg h) * dq ^ 2 =
                  sg g * dq ^ i * dr ^ j' * sg h * dq * dq := by
                rw [sq]; simp only [mul_assoc]
              rw [heq]
              exact filt_anti (by omega) h2
            · have h1 := mem_filt_mul_dq (mem_filt_mul_dq hIH)
              have h2 := mem_filt_mul_dr h1
              have heq : (sg g * dq ^ i * dr ^ j' * sg h) * (dq ^ 2 * dr) =
                  sg g * dq ^ i * dr ^ j' * sg h * dq * dq * dr := by
                rw [sq]; simp only [mul_assoc]
              rw [heq]
              exact filt_anti (by omega) h2
        · have hi : 1 ≤ i := by omega
          obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
          have hsub : sg g * dq ^ i' * dr ^ j ∈ filt m :=
            Submodule.subset_span ⟨g, i', j, by omega, rfl⟩
          have hIH := ih m (Nat.lt_succ_self m) hsub h
          have hj0 : j = 0 := by omega
          subst hj0
          have hdq_conj : dq * sg h = sg h * (sg (h⁻¹ * q0 * h) - 1) := by
            unfold dq
            rw [sub_mul, mul_sub, one_mul, mul_one, sg_mul, sg_mul]
            have : h * (h⁻¹ * q0 * h) = q0 * h := by group
            rw [this]
          have hstep : sg g * dq ^ (i' + 1) * dr ^ 0 * sg h =
              (sg g * dq ^ i' * dr ^ 0 * sg h) * (sg (h⁻¹ * q0 * h) - 1) := by
            calc sg g * dq ^ (i' + 1) * dr ^ 0 * sg h
                = (sg g * dq ^ i') * (dq * sg h) := by
                    simp only [pow_zero, mul_one, pow_succ, mul_assoc]
              _ = (sg g * dq ^ i') * (sg h * (sg (h⁻¹ * q0 * h) - 1)) := by rw [hdq_conj]
              _ = (sg g * dq ^ i' * dr ^ 0 * sg h) * (sg (h⁻¹ * q0 * h) - 1) := by
                    simp only [pow_zero, mul_one, mul_assoc]
          rw [hstep, conj_q0_inv h]
          split_ifs
          · change (sg g * dq ^ i' * dr ^ 0 * sg h) * dq ∈ filt (m + 1)
            exact mem_filt_mul_dq hIH
          · rw [sg_q0_cube_sub_one, mul_add, mul_add]
            have d1 := mem_filt_mul_dq hIH
            have d2 := mem_filt_mul_dq d1
            have d3 := mem_filt_mul_dq d2
            have hd2 : (sg g * dq ^ i' * dr ^ 0 * sg h) * dq ^ 2 =
                sg g * dq ^ i' * dr ^ 0 * sg h * dq * dq := by
              rw [sq]; simp only [mul_assoc]
            have hd3 : (sg g * dq ^ i' * dr ^ 0 * sg h) * dq ^ 3 =
                sg g * dq ^ i' * dr ^ 0 * sg h * dq * dq * dq := by
              rw [pow_succ, sq]; simp only [mul_assoc]
            rw [hd2, hd3]
            exact Submodule.add_mem _ (Submodule.add_mem _ d1 (filt_anti (by omega) d2))
              (filt_anti (by omega) d3)
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
      | smul c _ _ ihc => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihc

lemma filt_mul_filt {m n : ℕ} {a b : MonoidAlgebra K2 ExG} (ha : a ∈ filt m) (hb : b ∈ filt n) :
    a * b ∈ filt (m + n) := by
  induction hb using Submodule.span_induction generalizing m a with
  | mem _ hx =>
    rcases hx with ⟨g, i, j, hij, rfl⟩
    have ha1 := sg_mul_mem_filt_of_add ha g
    have ha2 : (a * sg g) * dq ^ i ∈ filt (m + i) := by
      clear hij
      induction i with
      | zero => simp [ha1]
      | succ i ih =>
        rw [pow_succ, ← mul_assoc]
        exact mem_filt_mul_dq ih
    have ha3 : ((a * sg g) * dq ^ i) * dr ^ j ∈ filt (m + i + j) := by
      clear hij
      induction j with
      | zero => simp [ha2]
      | succ j ih =>
        rw [pow_succ, ← mul_assoc]
        exact mem_filt_mul_dr ih
    have hfin := filt_anti (show m + n ≤ m + i + j by omega) ha3
    simpa only [mul_assoc] using hfin
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ (ih1 ha) (ih2 ha)
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c (ih ha)

lemma filt_five_bot : filt 5 = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨g, i, j, hij, rfl⟩
    by_cases hi : 4 ≤ i
    · have : dq ^ i = 0 := pow_eq_zero_of_le hi dq_pow_four
      simp [this]
    · have hj : 2 ≤ j := by omega
      have : dr ^ j = 0 := pow_eq_zero_of_le hj dr_sq
      simp [this]
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih

lemma qr_sub_one_mem_filt (u : QR_sub) : sg u.1 - 1 ∈ filt 1 := by
  rcases u with ⟨⟨ua, ub, uc, us, ux⟩, hu⟩
  rw [mem_QR_iff] at hu
  rcases hu with ⟨rfl, rfl, rfl⟩
  have heq : (⟨ua, ub, 0, 0, 0⟩ : ExG) = ⟨ua, 0, 0, 0, 0⟩ * ⟨0, ub, 0, 0, 0⟩ := by
    apply ExG.ext <;> simp [ExG.mul_a, ExG.mul_b, ExG.mul_c, ExG.mul_s, ExG.mul_x, epsZ_zero, delta2]
  have ha_mem : sg (⟨ua, 0, 0, 0, 0⟩ : ExG) - 1 ∈ filt 1 := by
    rcases zmod4_eq ua with rfl | rfl | rfl | rfl
    · change sg 1 - 1 ∈ filt 1
      rw [sg_one, sub_self]; exact Submodule.zero_mem _
    · change sg q0 - 1 ∈ filt 1
      exact Submodule.subset_span ⟨1, 1, 0, le_rfl, by simp [dq, sg_one]⟩
    · change sg (q0 * q0) - 1 ∈ filt 1
      have h2 : (2 : MonoidAlgebra K2 ExG) = 0 := by
        rw [← map_ofNat (algebraMap K2 (MonoidAlgebra K2 ExG)) 2, two_eq_zero, map_zero]
      have hq : sg q0 = 1 + dq := by unfold dq; abel
      have : sg (q0 * q0) - 1 = dq ^ 2 := by
        rw [← sg_mul, hq]
        have : (1 + dq) * (1 + dq) - 1 = dq ^ 2 + 2 * dq := by noncomm_ring
        rw [this, h2, zero_mul, add_zero]
      rw [this]
      exact Submodule.subset_span ⟨1, 2, 0, by decide, by simp [sg_one]⟩
    · have hq3 : (⟨3, 0, 0, 0, 0⟩ : ExG) = q0 * q0 * q0 := by decide
      rw [hq3, sg_q0_cube_sub_one]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.subset_span ⟨1, 1, 0, by decide, by simp [sg_one]⟩)
        (Submodule.subset_span ⟨1, 2, 0, by decide, by simp [sg_one]⟩))
        (Submodule.subset_span ⟨1, 3, 0, by decide, by simp [sg_one]⟩)
  have hb_mem : sg (⟨0, ub, 0, 0, 0⟩ : ExG) - 1 ∈ filt 1 := by
    rcases zmod2_eq_zero_or_one ub with rfl | rfl
    · change sg 1 - 1 ∈ filt 1
      rw [sg_one, sub_self]; exact Submodule.zero_mem _
    · change sg r0 - 1 ∈ filt 1
      exact Submodule.subset_span ⟨1, 0, 1, le_rfl, by simp [dr, sg_one]⟩
  change sg ⟨ua, ub, 0, 0, 0⟩ - 1 ∈ filt 1
  rw [heq, ← sg_mul]
  have hdec : sg ⟨ua, 0, 0, 0, 0⟩ * sg ⟨0, ub, 0, 0, 0⟩ - 1 =
      (sg ⟨ua, 0, 0, 0, 0⟩ - 1) * sg ⟨0, ub, 0, 0, 0⟩ + (sg ⟨0, ub, 0, 0, 0⟩ - 1) := by
    noncomm_ring
  rw [hdec]
  exact Submodule.add_mem _ (sg_mul_mem_filt_of_add ha_mem _) hb_mem

lemma coeff_sum_apply {ι G : Type*} [Group G] (s : Finset ι)
    (f : ι → MonoidAlgebra K2 G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

lemma filt_pow_five_eq_zero {a : MonoidAlgebra K2 ExG} (ha : a ∈ filt 1) : a ^ 5 = 0 := by
  have h2 : a * a ∈ filt 2 := by
    have h := filt_mul_filt ha ha
    rwa [show (1 + 1 : ℕ) = 2 from rfl] at h
  have h3 : a * a * a ∈ filt 3 := by
    have h := filt_mul_filt h2 ha
    rwa [show (2 + 1 : ℕ) = 3 from rfl] at h
  have h4 : a * a * a * a ∈ filt 4 := by
    have h := filt_mul_filt h3 ha
    rwa [show (3 + 1 : ℕ) = 4 from rfl] at h
  have h5 : a * a * a * a * a ∈ filt 5 := by
    have h := filt_mul_filt h4 ha
    rwa [show (4 + 1 : ℕ) = 5 from rfl] at h
  have ha5 : a ^ 5 = a * a * a * a * a := by
    rw [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 from rfl,
      pow_add, pow_add, pow_add, pow_add, pow_one]
  rw [ha5]
  rw [filt_five_bot, Submodule.mem_bot] at h5
  exact h5

lemma ker_Pi1_pow_five (z : MonoidAlgebra K2 ExG) (hz : Pi1 z = 0) : z ^ 5 = 0 := by
  let repQR : ZMod 4 × ZMod 2 → ExG := fun u => ⟨u.1, u.2, 0, 0, 0⟩
  let rep12 : G12 → ExG := fun y => ⟨0, 0, y.c, y.s, y.x⟩
  let eQRG : (ZMod 4 × ZMod 2) × G12 ≃ ExG :=
    { toFun := fun p => repQR p.1 * rep12 p.2
      invFun := fun g => ((g.a, g.b), pi1 g)
      left_inv := fun ⟨⟨a, b⟩, ⟨cy, sy, xy⟩⟩ => by
        ext <;> simp [repQR, rep12, pi1, ExG.mul_a, ExG.mul_b, ExG.mul_c, ExG.mul_s, ExG.mul_x,
          epsZ_zero, delta2]
      right_inv := fun ⟨a, b, c, s, x⟩ => by
        apply ExG.ext <;> simp [repQR, rep12, pi1, ExG.mul_a, ExG.mul_b, ExG.mul_c, ExG.mul_s, ExG.mul_x,
          epsZ_zero, delta2] }
  have hcoeff : ∀ y : G12, ∑ u : ZMod 4 × ZMod 2, z.coeff (repQR u * rep12 y) = 0 := by
    intro y
    have hy := congrArg (fun a : MonoidAlgebra K2 G12 => a.coeff y) hz
    conv_lhs at hy => rw [monoidAlgebra_eq_sum z, map_sum, coeff_sum_apply]
    rw [← Fintype.sum_equiv eQRG (fun p => (Pi1 (z.coeff (eQRG p) • sg (eQRG p))).coeff y)
      (fun g => (Pi1 (z.coeff g • sg g)).coeff y) (fun _ => rfl)] at hy
    rw [Fintype.sum_prod_type_right] at hy
    have hpi : ∀ (u : ZMod 4 × ZMod 2) (y' : G12), pi1 (repQR u * rep12 y') = y' := by
      rintro ⟨ua, ub⟩ ⟨cy, sy, xy⟩
      apply G12.ext <;> simp [pi1, repQR, rep12, ExG.mul_c, ExG.mul_s, ExG.mul_x, epsZ_zero]
    have hterm : ∀ y' : G12,
        (∑ u : ZMod 4 × ZMod 2,
          (Pi1 (z.coeff (repQR u * rep12 y') • sg (repQR u * rep12 y'))).coeff y) =
          if y' = y then ∑ u : ZMod 4 × ZMod 2, z.coeff (repQR u * rep12 y') else 0 := by
      intro y'
      calc (∑ u : ZMod 4 × ZMod 2,
              (Pi1 (z.coeff (repQR u * rep12 y') • sg (repQR u * rep12 y'))).coeff y)
          = ∑ u : ZMod 4 × ZMod 2,
              (if y' = y then z.coeff (repQR u * rep12 y') else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [map_smul, Pi1, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
              hpi u y', MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
              MonoidAlgebra.coeff_single, Finsupp.single_apply]
            split_ifs with hy'
            · rw [hy', mul_one]
            · rw [mul_zero]
        _ = if y' = y then ∑ u : ZMod 4 × ZMod 2, z.coeff (repQR u * rep12 y') else 0 := by
            split_ifs <;> simp
    dsimp [eQRG] at hy
    simp_rw [hterm] at hy
    simpa using hy
  have hz_mem : z ∈ filt 1 := by
    have hsum : z = ∑ y : G12, ∑ u : ZMod 4 × ZMod 2,
        z.coeff (repQR u * rep12 y) • ((sg (repQR u) - 1) * sg (rep12 y)) := by
      have hsub : ∀ y : G12, (∑ u : ZMod 4 × ZMod 2,
          z.coeff (repQR u * rep12 y) • ((sg (repQR u) - 1) * sg (rep12 y))) =
          ∑ u : ZMod 4 × ZMod 2, z.coeff (repQR u * rep12 y) • sg (repQR u * rep12 y) := by
        intro y
        calc ∑ u : ZMod 4 × ZMod 2,
              z.coeff (repQR u * rep12 y) • ((sg (repQR u) - 1) * sg (rep12 y))
            = ∑ u : ZMod 4 × ZMod 2, (z.coeff (repQR u * rep12 y) • sg (repQR u * rep12 y) -
                z.coeff (repQR u * rep12 y) • sg (rep12 y)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [sub_mul, one_mul, smul_sub, sg_mul]
          _ = (∑ u : ZMod 4 × ZMod 2, z.coeff (repQR u * rep12 y) • sg (repQR u * rep12 y)) -
              (∑ u : ZMod 4 × ZMod 2, z.coeff (repQR u * rep12 y)) • sg (rep12 y) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
          _ = ∑ u : ZMod 4 × ZMod 2, z.coeff (repQR u * rep12 y) • sg (repQR u * rep12 y) := by
              rw [hcoeff y, zero_smul, sub_zero]
      simp_rw [hsub]
      conv_lhs => rw [monoidAlgebra_eq_sum z]
      rw [← Fintype.sum_equiv eQRG (fun p => z.coeff (eQRG p) • sg (eQRG p))
        (fun g => z.coeff g • sg g) (fun _ => rfl)]
      exact Fintype.sum_prod_type_right _
    rw [hsum]
    refine Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun u _ => ?_
    exact Submodule.smul_mem _ _ (sg_mul_mem_filt_of_add
      (qr_sub_one_mem_filt ⟨repQR u, ⟨rfl, rfl, rfl⟩⟩) _)
  exact filt_pow_five_eq_zero hz_mem

lemma ker_PiS3_idem_zero (z : MonoidAlgebra K2 ExG) (hzz : z * z = z) (hz : PiS3 z = 0) :
    z = 0 := by
  rw [PiS3_eq] at hz
  have h1sq : Pi1 z * Pi1 z = 0 := ker_Pi2_sq_zero (Pi1 z) hz
  have h1z : Pi1 z = 0 := by
    rw [← h1sq, ← map_mul, hzz]
  have h5 : z ^ 5 = 0 := ker_Pi1_pow_five z h1z
  have hzp : z ^ 5 = z := by
    calc z ^ 5 = (z * z) * (z * z) * z := by
          rw [show (5 : ℕ) = (2 + 2) + 1 from rfl, pow_add, pow_add, sq, pow_one]
      _ = z := by rw [hzz, hzz, hzz]
  rw [← hzp, h5]

lemma s3_isBlock_b0 (M : Subgroup ExG) (hKM : K_sub ≤ M)
    (hsurj : ∀ y : S3, ∃ m ∈ M, piS3 m = y) : IsBlock K2 M b0 := by
  refine ⟨b0_ne_zero, b0_mul_b0, isCentralIn_b0 M hKM, fun f hf hff hfb => ?_⟩
  let y := PiS3 f
  have hy_comm : ∀ g : S3, sg3 g * y = y * sg3 g := by
    intro g
    obtain ⟨m, hm, rfl⟩ := hsurj g
    have hcm := congrArg PiS3 (central_mul_comm hf hm)
    rw [map_mul, map_mul] at hcm
    dsimp [y]
    simpa [PiS3, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, sg3, sg]
      using hcm
  have hct : y.coeff ⟨1, 0⟩ = y.coeff ⟨2, 0⟩ := by
    have hs := congrArg (fun a : MonoidAlgebra K2 S3 => a.coeff ⟨2, 1⟩) (hy_comm ⟨0, 1⟩)
    have h2 : (⟨0, 1⟩ : S3)⁻¹ * ⟨2, 1⟩ = ⟨1, 0⟩ := by decide
    have hs' : (sg3 ⟨0, 1⟩ * y).coeff ⟨2, 1⟩ = (y * sg3 ⟨0, 1⟩).coeff ⟨2, 1⟩ := hs
    rw [sg_mul_coeff, h2] at hs'
    have hrhs : (y * sg3 ⟨0, 1⟩).coeff ⟨2, 1⟩ = y.coeff ⟨2, 0⟩ := by
      conv_lhs => rw [monoidAlgebra_eq_sum y]
      rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single (⟨2, 0⟩ : S3)]
      · rw [smul_mul_assoc, sg3_mul, show (⟨2, 0⟩ : S3) * ⟨0, 1⟩ = ⟨2, 1⟩ by decide]
        simp [sg3]
      · intro g _ hne
        rw [smul_mul_assoc, sg3_mul]
        have hne2 : g * ⟨0, 1⟩ ≠ ⟨2, 1⟩ := by
          intro h; apply hne
          calc g = g * (⟨0, 1⟩ * ⟨0, 1⟩) := by rw [show (⟨0, 1⟩ : S3) * ⟨0, 1⟩ = 1 by decide, mul_one]
            _ = (g * ⟨0, 1⟩) * ⟨0, 1⟩ := (mul_assoc _ _ _).symm
            _ = ⟨2, 1⟩ * ⟨0, 1⟩ := by rw [h]
            _ = ⟨2, 0⟩ := by decide
        simp [sg3, hne2.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs] at hs'
    exact hs'
  have hcs : ∀ c : ZMod 3, y.coeff ⟨c, 1⟩ = y.coeff ⟨0, 1⟩ := by
    intro c
    have hs := hy_comm ⟨1, 0⟩
    have hstep : ∀ c0 : ZMod 3, y.coeff ⟨c0 + 2, 1⟩ = y.coeff ⟨c0, 1⟩ := by
      intro c0
      have h := congrArg (fun a : MonoidAlgebra K2 S3 => a.coeff ⟨c0 + 1, 1⟩) hs
      have hl : (⟨1, 0⟩ : S3)⁻¹ * ⟨c0 + 1, 1⟩ = ⟨c0, 1⟩ := by
        apply S3.ext
        · simp only [S3.mul_c, S3.inv_c, S3.inv_u, epsZ_zero]; ring
        · rfl
      rw [sg_mul_coeff, hl] at h
      have hr : (y * sg3 ⟨1, 0⟩).coeff ⟨c0 + 1, 1⟩ = y.coeff ⟨c0 + 2, 1⟩ := by
        conv_lhs => rw [monoidAlgebra_eq_sum y]
        rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        rw [Finset.sum_eq_single (⟨c0 + 2, 1⟩ : S3)]
        · have hm : (⟨c0 + 2, 1⟩ : S3) * ⟨1, 0⟩ = ⟨c0 + 1, 1⟩ := by
            apply S3.ext
            · simp only [S3.mul_c, epsZ_one]; ring
            · rfl
          rw [smul_mul_assoc, sg3_mul, hm]
          simp [sg3]
        · intro g _ hne
          rw [smul_mul_assoc, sg3_mul]
          have hne2 : g * ⟨1, 0⟩ ≠ ⟨c0 + 1, 1⟩ := by
            intro heq; apply hne
            have hinv : (⟨1, 0⟩ : S3) * ⟨2, 0⟩ = 1 := by decide
            have hm2 : (⟨c0 + 1, 1⟩ : S3) * ⟨2, 0⟩ = ⟨c0 + 2, 1⟩ := by
              apply S3.ext
              · simp only [S3.mul_c, epsZ_one]
                have h3 : (3 : ZMod 3) = 0 := by decide
                linear_combination -h3
              · rfl
            calc g = g * (⟨1, 0⟩ * ⟨2, 0⟩) := by rw [hinv, mul_one]
              _ = (g * ⟨1, 0⟩) * ⟨2, 0⟩ := (mul_assoc _ _ _).symm
              _ = ⟨c0 + 1, 1⟩ * ⟨2, 0⟩ := by rw [heq]
              _ = ⟨c0 + 2, 1⟩ := hm2
          simp [sg3, hne2.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hr] at h
      exact h.symm
    rcases zmod3_eq c with rfl | rfl | rfl
    · rfl
    · rw [show (⟨1, 1⟩ : S3) = ⟨2 + 2, 1⟩ by decide]
      exact (hstep 2).trans (by rw [show (⟨2, 1⟩ : S3) = ⟨0 + 2, 1⟩ by decide]; exact hstep 0)
    · rw [show (⟨2, 1⟩ : S3) = ⟨0 + 2, 1⟩ by decide]
      exact hstep 0
  have hb3 : PiS3 b0 = sg3 ⟨1, 0⟩ + sg3 ⟨2, 0⟩ := by
    simp only [b0, map_add, PiS3, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
    rfl
  let α : K2 := y.coeff ⟨0, 0⟩ + y.coeff ⟨1, 0⟩
  have hyb : y * PiS3 b0 = α • PiS3 b0 := by
    have hy_exp : y = y.coeff ⟨0, 0⟩ • sg3 ⟨0, 0⟩ +
        y.coeff ⟨1, 0⟩ • (sg3 ⟨1, 0⟩ + sg3 ⟨2, 0⟩) +
        y.coeff ⟨0, 1⟩ • (sg3 ⟨0, 1⟩ + sg3 ⟨1, 1⟩ + sg3 ⟨2, 1⟩) := by
      conv_lhs => rw [monoidAlgebra_eq_sum y]
      have hs3 : (Finset.univ : Finset S3) =
          {⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩} := by decide
      rw [hs3]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hct, hcs 1, hcs 2]
      simp only [smul_add, sg3]
      abel
    rw [hy_exp, hb3]
    have h0 : sg3 ⟨0, 0⟩ * (sg3 ⟨1, 0⟩ + sg3 ⟨2, 0⟩) = sg3 ⟨1, 0⟩ + sg3 ⟨2, 0⟩ := by
      have h01 : (⟨0, 0⟩ : S3) * ⟨1, 0⟩ = ⟨1, 0⟩ := by decide
      have h02 : (⟨0, 0⟩ : S3) * ⟨2, 0⟩ = ⟨2, 0⟩ := by decide
      rw [mul_add, sg3_mul, sg3_mul, h01, h02]
    have h1 : (sg3 ⟨1, 0⟩ + sg3 ⟨2, 0⟩) * (sg3 ⟨1, 0⟩ + sg3 ⟨2, 0⟩) =
        sg3 ⟨1, 0⟩ + sg3 ⟨2, 0⟩ := by
      rw [add_mul, mul_add, mul_add, sg3_mul, sg3_mul, sg3_mul, sg3_mul]
      have ha : (⟨1, 0⟩ : S3) * ⟨1, 0⟩ = ⟨2, 0⟩ := by decide
      have hb : (⟨1, 0⟩ : S3) * ⟨2, 0⟩ = ⟨0, 0⟩ := by decide
      have hc : (⟨2, 0⟩ : S3) * ⟨1, 0⟩ = ⟨0, 0⟩ := by decide
      have hd : (⟨2, 0⟩ : S3) * ⟨2, 0⟩ = ⟨1, 0⟩ := by decide
      rw [ha, hb, hc, hd]
      calc sg3 ⟨2, 0⟩ + sg3 ⟨0, 0⟩ + (sg3 ⟨0, 0⟩ + sg3 ⟨1, 0⟩)
          = sg3 ⟨1, 0⟩ + sg3 ⟨2, 0⟩ + (sg3 ⟨0, 0⟩ + sg3 ⟨0, 0⟩) := by abel
        _ = sg3 ⟨1, 0⟩ + sg3 ⟨2, 0⟩ := by rw [alg_add_self, add_zero]
    have h2 : (sg3 ⟨0, 1⟩ + sg3 ⟨1, 1⟩ + sg3 ⟨2, 1⟩) * (sg3 ⟨1, 0⟩ + sg3 ⟨2, 0⟩) = 0 := by
      simp only [add_mul, mul_add, sg3_mul]
      have m1 : (⟨0, 1⟩ : S3) * ⟨1, 0⟩ = ⟨2, 1⟩ := by decide
      have m2 : (⟨0, 1⟩ : S3) * ⟨2, 0⟩ = ⟨1, 1⟩ := by decide
      have m3 : (⟨1, 1⟩ : S3) * ⟨1, 0⟩ = ⟨0, 1⟩ := by decide
      have m4 : (⟨1, 1⟩ : S3) * ⟨2, 0⟩ = ⟨2, 1⟩ := by decide
      have m5 : (⟨2, 1⟩ : S3) * ⟨1, 0⟩ = ⟨1, 1⟩ := by decide
      have m6 : (⟨2, 1⟩ : S3) * ⟨2, 0⟩ = ⟨0, 1⟩ := by decide
      rw [m1, m2, m3, m4, m5, m6]
      have h0a := alg_add_self (sg3 ⟨0, 1⟩)
      have h1a := alg_add_self (sg3 ⟨1, 1⟩)
      have h2a := alg_add_self (sg3 ⟨2, 1⟩)
      trans ((sg3 ⟨0, 1⟩ + sg3 ⟨0, 1⟩) + (sg3 ⟨1, 1⟩ + sg3 ⟨1, 1⟩) +
          (sg3 ⟨2, 1⟩ + sg3 ⟨2, 1⟩))
      · abel
      · rw [h0a, h1a, h2a, add_zero, add_zero]
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      h0, h1, h2, smul_zero, add_zero, ← add_smul]
  have hy_eq : y = α • PiS3 b0 := by
    calc y = PiS3 f := rfl
      _ = PiS3 (f * b0) := by rw [hfb]
      _ = y * PiS3 b0 := map_mul PiS3 f b0
      _ = α • PiS3 b0 := hyb
  have hα : α = 0 ∨ α = 1 := by
    have hysq : y * y = y := by
      calc y * y = PiS3 (f * f) := (map_mul PiS3 f f).symm
        _ = PiS3 f := by rw [hff]
    have hb3_sq : PiS3 b0 * PiS3 b0 = PiS3 b0 := by
      rw [← map_mul, b0_mul_b0]
    have hb3_ne : PiS3 b0 ≠ 0 := by
      intro h0
      have hc := congrArg (fun a : MonoidAlgebra K2 S3 => a.coeff ⟨1, 0⟩) h0
      rw [hb3] at hc
      have hne : (⟨2, 0⟩ : S3) ≠ ⟨1, 0⟩ := by decide
      simp [sg3, Finsupp.add_apply, hne] at hc
    rw [hy_eq, smul_mul_assoc, mul_smul_comm, smul_smul, hb3_sq] at hysq
    have hdiff : (α * α - α) • PiS3 b0 = 0 := by
      rw [sub_smul, hysq, sub_self]
    by_cases h0 : α * α - α = 0
    · have hfac : α * (α - 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.1 hfac with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    · exfalso
      apply hb3_ne
      calc PiS3 b0 = (α * α - α)⁻¹ • ((α * α - α) • PiS3 b0) := by
            rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
        _ = 0 := by rw [hdiff, smul_zero]
  rcases hα with hα0 | hα1
  · left
    rw [hα0, zero_smul] at hy_eq
    exact ker_PiS3_idem_zero f hff hy_eq
  · right
    rw [hα1, one_smul] at hy_eq
    have hbf_sq : (b0 - f) * (b0 - f) = b0 - f := by
      have hbf : b0 * f = f := by
        have hcm := central_mul_kcomb hf hKM 0 1 1
        have hb_eq : (0 : K2) • sg 1 + (1 : K2) • sg t0 + (1 : K2) • sg (t0 * t0) = b0 := by
          simp [b0]
        rw [hb_eq] at hcm
        rw [hcm, hfb]
      rw [sub_mul, mul_sub, mul_sub, b0_mul_b0, hbf, hfb, hff]
      have : b0 - f - (f - f) = b0 - f := by simp
      exact this
    have hbf_pi : PiS3 (b0 - f) = 0 := by
      have hy' : PiS3 f = PiS3 b0 := hy_eq
      rw [map_sub, hy', sub_self]
    have hzero := ker_PiS3_idem_zero (b0 - f) hbf_sq hbf_pi
    exact (sub_eq_zero.1 hzero).symm

lemma b0_isBlock_top : IsBlock K2 (⊤ : Subgroup ExG) b0 := by
  refine s3_isBlock_b0 ⊤ (fun _ _ => Subgroup.mem_top _) fun ⟨c, u⟩ => ?_
  exact ⟨⟨0, 0, c, u, 0⟩, Subgroup.mem_top _, by apply S3.ext <;> simp [piS3, pi2, pi1]⟩

lemma b0_isBlock_CGQ : IsBlock K2 (Subgroup.centralizer (Q_sub : Set ExG)) b0 := by
  refine s3_isBlock_b0 _ (K_le_centralizer_of_le_P Q_le_P) fun ⟨c, u⟩ => ?_
  refine ⟨⟨0, 0, c, u, 0⟩, ?_, by apply S3.ext <;> simp [piS3, pi2, pi1]⟩
  rw [mem_centralizer_Q_iff]

/-! ### Brauer pairs, maximality of `(P, eω)`, and uniqueness of `e_Q`, `e_{QR}` -/

lemma subpairLe_bot_b0_P_eω {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) :
    SubpairLe 2 K2 (⊥, b0) (P_sub, eω ω) := by
  have hbot_pg : IsPGroup 2 (⊥ : Subgroup ExG) := fun ⟨g, hg⟩ =>
    ⟨0, Subtype.ext (by simp [Subgroup.mem_bot.mp hg])⟩
  have hbot_cent : Subgroup.centralizer ((⊥ : Subgroup ExG) : Set ExG) = ⊤ := by
    ext g; simp [Subgroup.mem_centralizer_iff]
  refine Relation.ReflTransGen.single ?_
  refine ⟨⟨hbot_pg, ?_⟩, ⟨P_isPGroup, ?_⟩, bot_le, ?_, ?_, ?_⟩
  · rw [hbot_cent]; exact b0_isBlock_top
  · exact abelian_isBlock_eω hω _ K_le_centralizer_P centralizer_P_le_QR
  · intro v _ u hu
    rw [Subgroup.mem_bot] at hu
    simp [hu]
  · intro v _
    exact conjAlg_b0 v
  · rw [brauerProj_eq_self (inSubalg_b0 _ K_le_centralizer_P), b0_mul_eω hω]

lemma P_eω_maximal {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) :
    IsMaximalGBrauerPair 2 K2 b0 P_sub (eω ω) := by
  refine ⟨⟨⟨P_isPGroup, abelian_isBlock_eω hω _ K_le_centralizer_P centralizer_P_le_QR⟩,
    subpairLe_bot_b0_P_eω hω⟩, fun P' e' hP' hsub => ?_⟩
  have hind : ∀ x y : Subgroup ExG × MonoidAlgebra K2 ExG,
      Relation.ReflTransGen (fun a b => NormalSubpair 2 K2 a.1 b.1 a.2 b.2) x y →
      x = (P_sub, eω ω) → IsPGroup 2 y.1 → y.1 = P_sub ∧ y.2 = eω ω := by
    intro x y hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro rfl _
      exact ⟨rfl, rfl⟩
    | @head a b hstep hrest ih =>
      rintro rfl hp_y
      rcases hstep with ⟨_, hb_bp, hPb1, _, hstab, hbr⟩
      have hb1_eq : b.1 = P_sub := by
        by_contra hne
        have hlt : P_sub < b.1 := lt_of_le_of_ne hPb1 (Ne.symm hne)
        have hex : ∃ y ∈ b.1, y ∉ P_sub := by
          by_contra hall
          push Not at hall
          exact hlt.2 hall
        obtain ⟨y, hyb, hyP⟩ := hex
        have hy2 : ∃ k : ℕ, y ^ (2 ^ k) = 1 := hb_bp.1 ⟨y, hyb⟩ |> fun ⟨k, hk⟩ =>
          ⟨k, congrArg Subtype.val hk⟩
        have hsx_ne : y.s + y.x ≠ 0 := by
          intro hsx0
          have hsx : y.s = y.x := by
            have h2 : (2 : ZMod 2) = 0 := by decide
            linear_combination hsx0 - y.x * h2
          exact hyP (two_pow_mem_P_of_sx_eq hy2 hsx)
        have hc := hstab y hyb
        rw [conjAlg_eω, if_neg hsx_ne] at hc
        exact eω2_ne_eω hω hc
      have hb2_eq : b.2 = eω ω := by
        have hin : inSubalg K2 (Subgroup.centralizer (b.1 : Set ExG)) (eω ω) := by
          rw [hb1_eq]
          exact inSubalg_eω ω _ K_le_centralizer_P
        rw [brauerProj_eq_self hin] at hbr
        have hblk : IsBlock K2 (Subgroup.centralizer (P_sub : Set ExG)) (eω ω) :=
          abelian_isBlock_eω hω _ K_le_centralizer_P centralizer_P_le_QR
        have hcb : IsCentralIn K2 (Subgroup.centralizer (P_sub : Set ExG)) b.2 := by
          rw [← hb1_eq]; exact hb_bp.2.2.2.1
        have hcb_idem : b.2 * b.2 = b.2 := hb_bp.2.2.1
        have hmul_b : b.2 * eω ω = b.2 := by
          have hcm := central_mul_kcomb hcb K_le_centralizer_P 1 (ω ^ 2) ω
          rw [← eω_eq_kcomb] at hcm
          rw [← hcm, hbr]
        rcases hblk.2.2.2 b.2 hcb hcb_idem hmul_b with h0 | heq
        · exact absurd h0 hb_bp.2.1
        · exact heq
      have hbeq : b = (P_sub, eω ω) := Prod.ext hb1_eq hb2_eq
      exact ih hbeq hp_y
  exact hind (P_sub, eω ω) (P', e') hsub rfl hP'.1.1

lemma e0_mul_all_comm (x : MonoidAlgebra K2 ExG) : e0 * x = x * e0 := by
  rw [monoidAlgebra_eq_sum x, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  calc e0 * sg g = (sg g * sg g⁻¹) * e0 * sg g := by
        rw [sg_mul, mul_inv_cancel, sg_one, one_mul]
    _ = sg g * (sg g⁻¹ * e0 * sg g⁻¹⁻¹) := by simp only [inv_inv, mul_assoc]
    _ = sg g * conjAlg K2 g⁻¹ e0 := rfl
    _ = sg g * e0 := by rw [conjAlg_e0]

lemma eω2_mul_comm_of_inSubalg {ω : K2} {M : Subgroup ExG}
    (hsx : ∀ m ∈ M, m.s = 0 ∧ m.x = 0) {x : MonoidAlgebra K2 ExG} (hx : inSubalg K2 M x) :
    eω2 ω * x = x * eω2 ω := by
  rw [monoidAlgebra_eq_sum x, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : x.coeff g = 0
  · simp [hg]
  · have hm := hx g hg
    have hgsx := hsx g hm
    have hginv : g⁻¹.s + g⁻¹.x = 0 := by simp [hgsx.1, hgsx.2]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc eω2 ω * sg g = (sg g * sg g⁻¹) * eω2 ω * sg g := by
          rw [sg_mul, mul_inv_cancel, sg_one, one_mul]
      _ = sg g * (sg g⁻¹ * eω2 ω * sg g⁻¹⁻¹) := by simp only [inv_inv, mul_assoc]
      _ = sg g * conjAlg K2 g⁻¹ (eω2 ω) := rfl
      _ = sg g * eω2 ω := by rw [conjAlg_eω2, if_pos hginv]

lemma subpairLe_le_P_mul_e0 {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) :
    ∀ x : Subgroup ExG × MonoidAlgebra K2 ExG,
      SubpairLe 2 K2 x (P_sub, eω ω) → x.1 ≤ P_sub ∧ x.2 * e0 = 0 := by
  intro x hx
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨le_rfl, by rw [← e0_mul_all_comm, e0_mul_eω hω]⟩
  | @head a b hstep hrest ih =>
    rcases ih with ⟨hbP, hb0⟩
    rcases hstep with ⟨ha_bp, hb_bp, hab, _, _, hbr⟩
    have haP : a.1 ≤ P_sub := le_trans hab hbP
    refine ⟨haP, ?_⟩
    have hKa : K_sub ≤ Subgroup.centralizer (a.1 : Set ExG) := K_le_centralizer_of_le_P haP
    have hKb : K_sub ≤ Subgroup.centralizer (b.1 : Set ExG) := K_le_centralizer_of_le_P hbP
    have he0_cent : IsCentralIn K2 (Subgroup.centralizer (a.1 : Set ExG)) e0 :=
      isCentralIn_e0 _ hKa
    have ha_cent : IsCentralIn K2 (Subgroup.centralizer (a.1 : Set ExG)) a.2 :=
      ha_bp.2.2.2.1
    have hprod_cent : IsCentralIn K2 (Subgroup.centralizer (a.1 : Set ExG)) (e0 * a.2) :=
      IsCentralIn.mul he0_cent ha_cent
    have he0_comm : e0 * a.2 = a.2 * e0 := e0_mul_all_comm a.2
    have hprod_idem : (e0 * a.2) * (e0 * a.2) = e0 * a.2 := by
      calc (e0 * a.2) * (e0 * a.2)
          = (e0 * (a.2 * e0)) * a.2 := by simp only [mul_assoc]
        _ = (e0 * (e0 * a.2)) * a.2 := by rw [← he0_comm]
        _ = (e0 * e0) * (a.2 * a.2) := by simp only [mul_assoc]
        _ = e0 * a.2 := by rw [e0_mul_e0, ha_bp.2.2.1]
    have hprod_mul : (e0 * a.2) * a.2 = e0 * a.2 := by
      rw [mul_assoc, ha_bp.2.2.1]
    rcases ha_bp.2.2.2.2 (e0 * a.2) hprod_cent hprod_idem hprod_mul with h0 | heq
    · rw [← he0_comm, h0]
    · exfalso
      have hbr_e0 : brauerProj K2 b.1 (e0 * a.2) = e0 * brauerProj K2 b.1 a.2 := by
        rw [e0_eq_kcomb]
        exact brauerProj_mul_kcomb hKb 1 1 1 a.2
      have hb_zero : b.2 = 0 := by
        calc b.2 = brauerProj K2 b.1 a.2 * b.2 := hbr.symm
          _ = brauerProj K2 b.1 (e0 * a.2) * b.2 := by rw [heq]
          _ = (e0 * brauerProj K2 b.1 a.2) * b.2 := by rw [hbr_e0]
          _ = brauerProj K2 b.1 a.2 * (e0 * b.2) := by
              rw [e0_mul_all_comm (brauerProj K2 b.1 a.2), mul_assoc]
          _ = brauerProj K2 b.1 a.2 * (b.2 * e0) := by rw [e0_mul_all_comm b.2]
          _ = 0 := by rw [hb0, mul_zero]
      exact hb_bp.2.1 hb_zero

lemma subpairLe_qr_mul_eω2 {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) :
    ∀ x : Subgroup ExG × MonoidAlgebra K2 ExG,
      SubpairLe 2 K2 x (P_sub, eω ω) → QR_sub ≤ x.1 →
      x.1 ≤ P_sub ∧ x.2 * e0 = 0 ∧ x.2 * eω2 ω = 0 := by
  intro x hx
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [← e0_mul_all_comm, e0_mul_eω hω]
    · have hcm := central_mul_kcomb (@isCentralIn_eω ω _ K_le_centralizer_P (fun m hm =>
        (mem_centralizer_QR_iff m).1 (centralizer_P_le_QR hm))) K_le_centralizer_P 1 ω (ω ^ 2)
      rw [← eω2_eq_kcomb, eω2_mul_eω hω] at hcm
      exact hcm.symm
  | @head a b hstep hrest ih =>
    intro hQRa
    have ha0 : a.2 * e0 = 0 := (subpairLe_le_P_mul_e0 hω a
      (Relation.ReflTransGen.head hstep hrest)).2
    rcases hstep with ⟨ha_bp, hb_bp, hab, _, _, hbr⟩
    have hQRb : QR_sub ≤ b.1 := le_trans hQRa hab
    rcases ih hQRb with ⟨hbP, _, hbω2⟩
    have haP : a.1 ≤ P_sub := le_trans hab hbP
    have hKa : K_sub ≤ Subgroup.centralizer (a.1 : Set ExG) := K_le_centralizer_of_le_P haP
    have hKb : K_sub ≤ Subgroup.centralizer (b.1 : Set ExG) := K_le_centralizer_of_le_P hbP
    have haQR : Subgroup.centralizer (a.1 : Set ExG) ≤ Subgroup.centralizer (QR_sub : Set ExG) :=
      Subgroup.centralizer_le hQRa
    have ha_sx : ∀ m ∈ Subgroup.centralizer (a.1 : Set ExG), m.s = 0 ∧ m.x = 0 := fun m hm =>
      (mem_centralizer_QR_iff m).1 (haQR hm)
    refine ⟨haP, ha0, ?_⟩
    have heω2_cent : IsCentralIn K2 (Subgroup.centralizer (a.1 : Set ExG)) (eω2 ω) :=
      isCentralIn_eω2 _ hKa ha_sx
    have ha_cent : IsCentralIn K2 (Subgroup.centralizer (a.1 : Set ExG)) a.2 :=
      ha_bp.2.2.2.1
    have hprod_cent : IsCentralIn K2 (Subgroup.centralizer (a.1 : Set ExG)) (eω2 ω * a.2) :=
      IsCentralIn.mul heω2_cent ha_cent
    have heω2_comm : eω2 ω * a.2 = a.2 * eω2 ω := by
      rw [eω2_eq_kcomb]
      exact central_mul_kcomb ha_cent hKa 1 ω (ω ^ 2)
    have hprod_idem : (eω2 ω * a.2) * (eω2 ω * a.2) = eω2 ω * a.2 := by
      calc (eω2 ω * a.2) * (eω2 ω * a.2)
          = (eω2 ω * (a.2 * eω2 ω)) * a.2 := by simp only [mul_assoc]
        _ = (eω2 ω * (eω2 ω * a.2)) * a.2 := by rw [← heω2_comm]
        _ = (eω2 ω * eω2 ω) * (a.2 * a.2) := by simp only [mul_assoc]
        _ = eω2 ω * a.2 := by rw [eω2_mul_eω2 hω, ha_bp.2.2.1]
    have hprod_mul : (eω2 ω * a.2) * a.2 = eω2 ω * a.2 := by
      rw [mul_assoc, ha_bp.2.2.1]
    rcases ha_bp.2.2.2.2 (eω2 ω * a.2) hprod_cent hprod_idem hprod_mul with h0 | heq
    · rw [← heω2_comm, h0]
    · exfalso
      have hbr_eω2 : brauerProj K2 b.1 (eω2 ω * a.2) = eω2 ω * brauerProj K2 b.1 a.2 := by
        rw [eω2_eq_kcomb]
        exact brauerProj_mul_kcomb hKb 1 ω (ω ^ 2) a.2
      have hbQR : Subgroup.centralizer (b.1 : Set ExG) ≤ Subgroup.centralizer (QR_sub : Set ExG) :=
        Subgroup.centralizer_le hQRb
      have hb_sx : ∀ m ∈ Subgroup.centralizer (b.1 : Set ExG), m.s = 0 ∧ m.x = 0 := fun m hm =>
        (mem_centralizer_QR_iff m).1 (hbQR hm)
      have hin_br : inSubalg K2 (Subgroup.centralizer (b.1 : Set ExG)) (brauerProj K2 b.1 a.2) := by
        intro g hg
        by_contra hc
        apply hg
        rw [brauerProj_coeff, if_neg hc]
      have hbr_comm := @eω2_mul_comm_of_inSubalg ω _ hb_sx _ hin_br
      have heω2_comm_b : eω2 ω * b.2 = b.2 * eω2 ω := by
        rw [eω2_eq_kcomb]
        exact central_mul_kcomb hb_bp.2.2.2.1 hKb 1 ω (ω ^ 2)
      have hb_zero : b.2 = 0 := by
        calc b.2 = brauerProj K2 b.1 a.2 * b.2 := hbr.symm
          _ = brauerProj K2 b.1 (eω2 ω * a.2) * b.2 := by rw [heq]
          _ = (eω2 ω * brauerProj K2 b.1 a.2) * b.2 := by rw [hbr_eω2]
          _ = (brauerProj K2 b.1 a.2 * eω2 ω) * b.2 := by rw [hbr_comm]
          _ = brauerProj K2 b.1 a.2 * (eω2 ω * b.2) := by rw [mul_assoc]
          _ = brauerProj K2 b.1 a.2 * (b.2 * eω2 ω) := by rw [heω2_comm_b]
          _ = 0 := by rw [hbω2, mul_zero]
      exact hb_bp.2.1 hb_zero

lemma Q_eQ_isBrauerPair : IsBrauerPair 2 K2 Q_sub b0 :=
  ⟨fun ⟨g, hg⟩ => by
    obtain ⟨k, hk⟩ := P_isPGroup ⟨g, Q_le_P hg⟩
    refine ⟨k, Subtype.ext ?_⟩
    simpa [Subgroup.coe_pow] using congrArg Subtype.val hk, b0_isBlock_CGQ⟩

lemma Q_eQ_subpairLe {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) :
    SubpairLe 2 K2 (Q_sub, b0) (P_sub, eω ω) := by
  refine Relation.ReflTransGen.single ?_
  refine ⟨Q_eQ_isBrauerPair, ⟨P_isPGroup, abelian_isBlock_eω hω _ K_le_centralizer_P
    centralizer_P_le_QR⟩, Q_le_P, fun v _ u hu => Q_normal_all v u hu,
    fun v _ => conjAlg_b0 v, ?_⟩
  rw [brauerProj_eq_self (inSubalg_b0 _ K_le_centralizer_P), b0_mul_eω hω]

lemma Q_eQ_unique {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) :
    ∀ f, IsBrauerPair 2 K2 Q_sub f → SubpairLe 2 K2 (Q_sub, f) (P_sub, eω ω) → f = b0 := by
  intro f hf hsub
  have hf0 : f * e0 = 0 := (subpairLe_le_P_mul_e0 hω (Q_sub, f) hsub).2
  have hfb : f * b0 = f := by
    calc f * b0 = f * e0 + f * b0 := by rw [hf0, zero_add]
      _ = f * (e0 + b0) := (mul_add f e0 b0).symm
      _ = f * 1 := by rw [e0_add_b0]
      _ = f := mul_one f
  rcases b0_isBlock_CGQ.2.2.2 f hf.2.2.2.1 hf.2.2.1 hfb with h0 | heq
  · exact absurd h0 hf.2.1
  · exact heq

lemma Q_fullyNormalized {ω : K2} (_hω : ω ^ 2 + ω + 1 = 0) :
    IsFullyNormalized 2 K2 P_sub (eω ω) Q_sub := by
  classical
  refine ⟨Q_le_P, fun Q' _ _ => ?_⟩
  have hNPQ : Subgroup.normalizer (Q_sub : Set ExG) ⊓ P_sub = P_sub := by
    rw [Q_normalizer_eq_top, top_inf_eq]
  rw [hNPQ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective (Subgroup.inclusion inf_le_right)
    (Subgroup.inclusion_injective inf_le_right)

lemma QR_eQR_isBrauerPair {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) :
    IsBrauerPair 2 K2 (Q_sub ⊔ R_sub) (eω ω) := by
  rw [Q_sup_R_eq_QR]
  exact ⟨fun ⟨g, hg⟩ => by
      obtain ⟨k, hk⟩ := P_isPGroup ⟨g, QR_le_P hg⟩
      refine ⟨k, Subtype.ext ?_⟩
      simpa [Subgroup.coe_pow] using congrArg Subtype.val hk,
    abelian_isBlock_eω hω _ (K_le_centralizer_of_le_P QR_le_P) le_rfl⟩

lemma QR_eQR_subpairLe {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) :
    SubpairLe 2 K2 (Q_sub ⊔ R_sub, eω ω) (P_sub, eω ω) := by
  rw [Q_sup_R_eq_QR]
  refine Relation.ReflTransGen.single ?_
  refine ⟨⟨fun ⟨g, hg⟩ => by
      obtain ⟨k, hk⟩ := P_isPGroup ⟨g, QR_le_P hg⟩
      refine ⟨k, Subtype.ext ?_⟩
      simpa [Subgroup.coe_pow] using congrArg Subtype.val hk,
    abelian_isBlock_eω hω _ (K_le_centralizer_of_le_P QR_le_P) le_rfl⟩,
    ⟨P_isPGroup, abelian_isBlock_eω hω _ K_le_centralizer_P centralizer_P_le_QR⟩,
    QR_le_P, fun v hv u hu => QR_normal_in_P v u hv hu, fun v hv => ?_, ?_⟩
  · rw [mem_P_iff] at hv
    have hsx : v.s + v.x = 0 := by rw [hv.2, zmod2_add_self]
    rw [conjAlg_eω, if_pos hsx]
  · rw [brauerProj_eq_self (inSubalg_eω ω _ K_le_centralizer_P), eω_mul_eω hω]

lemma QR_eQR_unique {ω : K2} (hω : ω ^ 2 + ω + 1 = 0) :
    ∀ f, IsBrauerPair 2 K2 (Q_sub ⊔ R_sub) f →
      SubpairLe 2 K2 (Q_sub ⊔ R_sub, f) (P_sub, eω ω) → f = eω ω := by
  intro f hf hsub
  rw [Q_sup_R_eq_QR] at hf hsub
  obtain ⟨_, hf0, hfω2⟩ := subpairLe_qr_mul_eω2 hω (QR_sub, f) hsub le_rfl
  have hfeω : f * eω ω = f := by
    calc f * eω ω = f * e0 + f * eω ω + f * eω2 ω := by rw [hf0, hfω2, zero_add, add_zero]
      _ = f * (e0 + (eω ω + eω2 ω)) := by noncomm_ring
      _ = f * 1 := by rw [eω_add_eω2 hω, e0_add_b0]
      _ = f := mul_one f
  have hblk := abelian_isBlock_eω hω _ (K_le_centralizer_of_le_P QR_le_P) le_rfl
  rcases hblk.2.2.2 f hf.2.2.2.1 hf.2.2.1 hfeω with h0 | heq
  · exact absurd h0 hf.2.1
  · exact heq

lemma x0_mem_CHR :
    x0 ∈ Subgroup.centralizer (R_sub : Set ExG) ⊓ normalizerStab K2 Q_sub b0 := by
  refine ⟨?_, ?_, conjAlg_b0 x0⟩
  · intro u hu
    rw [SetLike.mem_coe, mem_R_iff] at hu
    rcases hu with ⟨hua, huc, hus, hux⟩
    have hu_eq : u = ⟨0, u.b, 0, 0, 0⟩ := by
      apply ExG.ext <;> simp [hua, huc, hus, hux]
    rcases zmod2_eq_zero_or_one u.b with hb0 | hb1
    · have hu1 : u = 1 := by rw [hu_eq, hb0]; rfl
      rw [hu1, mul_one, one_mul]
    · have hur : u = r0 := by rw [hu_eq, hb1]; rfl
      rw [hur, x0_comm_r0]
  · rw [Q_normalizer_eq_top]
    exact Subgroup.mem_top _

lemma x0_sx_ne : x0.s + x0.x ≠ 0 := by
  change (0 : ZMod 2) + 1 ≠ 0
  rw [zero_add]
  exact one_ne_zero

end OMA.P_mo_422841

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422841.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ω, hω⟩ := OMA.P_mo_422841.exists_omega
  have hcent := hmain
    OMA.P_mo_422841.ExG
    2
    OMA.P_mo_422841.K2
    OMA.P_mo_422841.b0
    OMA.P_mo_422841.b0_isBlock_top
    OMA.P_mo_422841.P_sub
    (OMA.P_mo_422841.eω ω)
    (OMA.P_mo_422841.P_eω_maximal hω)
    OMA.P_mo_422841.Q_sub
    OMA.P_mo_422841.b0
    (OMA.P_mo_422841.Q_fullyNormalized hω)
    OMA.P_mo_422841.Q_eQ_isBrauerPair
    (OMA.P_mo_422841.Q_eQ_subpairLe hω)
    (OMA.P_mo_422841.Q_eQ_unique hω)
    OMA.P_mo_422841.R_sub
    OMA.P_mo_422841.R_le_NPQ
    (OMA.P_mo_422841.eω ω)
    (OMA.P_mo_422841.QR_eQR_isBrauerPair hω)
    (OMA.P_mo_422841.QR_eQR_subpairLe hω)
    (OMA.P_mo_422841.QR_eQR_unique hω)
  have hx0_cent := hcent.2 OMA.P_mo_422841.x0 OMA.P_mo_422841.x0_mem_CHR
  rw [OMA.P_mo_422841.conjAlg_eω] at hx0_cent
  rw [if_neg OMA.P_mo_422841.x0_sx_ne] at hx0_cent
  exact OMA.P_mo_422841.eω2_ne_eω hω hx0_cent



