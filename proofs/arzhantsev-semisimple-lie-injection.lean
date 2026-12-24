import OMAStatements.S_arzhantsev_semisimple_lie_injection
import Mathlib

namespace OMA_Helpers

universe u v w

abbrev V := Fin 8 → ℚ

-- Coordinates for a rational form of su(2,1).
def br (x y : V) : V :=
  ![-2*(x 3*y 2 - x 2*y 3) - 2*(x 7*y 6 - x 6*y 7),
    2*(x 5*y 4 - x 4*y 5) + 2*(x 3*y 2 - x 2*y 3),
    -((x 0-x 1)*y 3 - (y 0-y 1)*x 3) + (x 6*y 4 - x 7*y 5 - y 6*x 4 + y 7*x 5),
    ((x 0-x 1)*y 2 - (y 0-y 1)*x 2) - (x 6*y 5 + x 7*y 4 - y 6*x 5 - y 7*x 4),
    -((x 0+2*x 1)*y 5 - (y 0+2*y 1)*x 5) - (x 2*y 6 - x 3*y 7 - y 2*x 6 + y 3*x 7),
    ((x 0+2*x 1)*y 4 - (y 0+2*y 1)*x 4) + (x 2*y 7 + x 3*y 6 - y 2*x 7 - y 3*x 6),
    -((-2*x 0-x 1)*y 7 - (-2*y 0-y 1)*x 7) - (x 4*y 2 - x 5*y 3 - y 4*x 2 + y 5*x 3),
    ((-2*x 0-x 1)*y 6 - (-2*y 0-y 1)*x 6) + (x 4*y 3 + x 5*y 2 - y 4*x 3 - y 5*x 2)]

theorem br_jac (x y z : V) :
    br x (br y z) = br (br x y) z + br y (br x z) := by
  ext i; fin_cases i <;> simp [br] <;> ring

def zz : V := ![1,1,0,0,0,0,0,0]

theorem not_comm (x y : V) : br x y ≠ zz := by
  intro h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  simp only [br, zz, Matrix.cons_val] at e0 e1 e2 e3 e4 e5 e6 e7
  -- The linear and quadratic identities come from pairing the bracket with x and its square.
  have h1 : 3*(x 0 + x 1) = 0 := by
    linear_combination (-(2*x 0+x 1))*e0 - (2*x 1+x 0)*e1 + 2*(x 6*e6+x 7*e7)
      + 2*(x 4*e4+x 5*e5) - 2*(x 2*e2+x 3*e3)
  have h2 : x 0^2+x 1^2 + (x 6^2+x 7^2) + (x 4^2+x 5^2) + 2*(x 2^2+x 3^2) = 0 := by
    linear_combination
      (-x 0^2 - (x 2^2+x 3^2) + (x 0+x 1)^2 - (x 4^2+x 5^2))*e0
      + (-x 1^2 - (x 2^2+x 3^2) + (x 0+x 1)^2 - (x 6^2+x 7^2))*e1
      + 2*((-(x 0+x 1)*x 2 + x 6*x 5+x 7*x 4)*e2 + (-(x 0+x 1)*x 3 + x 6*x 4-x 7*x 5)*e3)
      - 2*((x 0*x 4 - (x 2*x 7+x 3*x 6))*e4 + (x 0*x 5 - (x 2*x 6-x 3*x 7))*e5)
      - 2*((x 1*x 6 - (x 4*x 3+x 5*x 2))*e6 + (x 1*x 7 - (x 4*x 2-x 5*x 3))*e7)
      + 2/3*(x 0+x 1)*h1
  simp (disch := positivity) only [add_eq_zero_iff_of_nonneg, mul_eq_zero,
    pow_eq_zero_iff, OfNat.ofNat_ne_zero, false_or] at h2
  simp [h2] at e0

theorem no_sandwich (x : V) (h : ∀ y, br x (br x y) = 0) : x = 0 := by
  have a := congrFun (h ![1,0,0,0,0,0,0,0]) 1
  have b := congrFun (h ![1,0,0,0,0,0,0,0]) 0
  have c := congrFun (h ![0,0,1,0,0,0,0,0]) 2
  have d := congrFun (h ![0,0,0,0,1,0,0,0]) 4
  simp [br] at a b c d
  have ha : x 2^2 + x 3^2 + x 4^2 + x 5^2 = 0 := by linear_combination a/2
  have hb : x 6^2 + x 7^2 = 0 := by
    nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4),
      sq_nonneg (x 5), sq_nonneg (x 6), sq_nonneg (x 7)]
  simp (disch := positivity) only [add_eq_zero_iff_of_nonneg, pow_eq_zero_iff] at ha hb
  simp [ha, hb] at c d
  have h0 : x 0 = 0 := by linarith
  have h1 : x 1 = 0 := by linarith
  ext i; fin_cases i <;> simp [ha, hb, h0, h1]

-- Lift scalars, source and target independently.
abbrev KK : Type u := ULift.{u} ℚ
def LL : Type v := ULift.{v} (Fin 8) → ℚ
instance : AddCommGroup LL.{v} := inferInstanceAs (AddCommGroup (ULift.{v} (Fin 8) → ℚ))
instance : Module ℚ LL.{v} := inferInstanceAs (Module ℚ (ULift.{v} (Fin 8) → ℚ))

def dn (x : LL.{v}) : V := fun i => x ⟨i⟩
def up (x : V) : LL.{v} := fun i => x i.down
theorem dn_inj {x y : LL.{v}} (h : dn x = dn y) : x = y := congrArg up h

instance : LieRing LL.{v} where
  bracket x y := up (br (dn x) (dn y))
  add_lie x y z := by
    change up (br (dn x + dn y) (dn z)) = up (br (dn x) (dn z) + br (dn y) (dn z))
    congr 1; ext i; fin_cases i <;> simp [br] <;> ring
  lie_add x y z := by
    change up (br (dn x) (dn y + dn z)) = up (br (dn x) (dn y) + br (dn x) (dn z))
    congr 1; ext i; fin_cases i <;> simp [br] <;> ring
  lie_self x := by
    change up (br (dn x) (dn x)) = up 0
    congr 1; ext i; fin_cases i <;> simp [br] <;> ring
  leibniz_lie x y z := congrArg up (br_jac (dn x) (dn y) (dn z))

instance : LieAlgebra KK.{u} LL.{v} where
  lie_smul c x y := by
    change up (br (dn x) (c.down • dn y)) = up (c.down • br (dn x) (dn y))
    congr 1; ext i; fin_cases i <;> simp [br] <;> ring

instance : CharZero KK.{u} :=
  charZero_of_injective_ringHom (f := (ULift.ringEquiv : KK.{u} ≃+* ℚ).symm.toRingHom)
    ULift.ringEquiv.symm.injective

instance : FiniteDimensional KK.{u} LL.{v} := by
  let φ : (Fin 8 → KK.{u}) →ₗ[KK.{u}] LL.{v} :=
    { toFun := fun g => up (fun i => (g i).down)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective φ (fun x => ⟨fun i => ⟨dn x i⟩, rfl⟩)

instance : LieAlgebra.IsSemisimple KK.{u} LL.{v} := by
  have : LieAlgebra.HasTrivialRadical KK.{u} LL.{v} := by
    rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
    intro I hI
    rw [LieSubmodule.eq_bot_iff]
    intro x hx
    apply dn_inj
    apply no_sandwich
    intro y
    have hxy : ⁅x, up.{v} y⁆ ∈ I := lie_mem_left KK.{u} LL.{v} I x (up y) hx
    have h0 : ⁅x, ⁅x, up.{v} y⁆⁆ = 0 := by
      have := hI.trivial ⟨x, hx⟩ ⟨_, hxy⟩
      simpa using congrArg Subtype.val this
    exact congrArg dn h0
  infer_instance

def SS : Type w := LL.{w} × ℚ
instance : AddCommGroup SS.{w} := inferInstanceAs (AddCommGroup (LL.{w} × ℚ))
instance : LieRing SS.{w} where
  bracket x y := (⁅x.1, y.1⁆, 0)
  add_lie x y z := Prod.ext (add_lie x.1 y.1 z.1) (add_zero _).symm
  lie_add x y z := Prod.ext (lie_add x.1 y.1 z.1) (add_zero _).symm
  lie_self x := Prod.ext (lie_self x.1) rfl
  leibniz_lie x y z := Prod.ext (leibniz_lie x.1 y.1 z.1) (add_zero _).symm

-- The added central coordinate vanishes on all brackets.
def chi (x : V) : ℚ := if x = zz then 1 else 0
def ff (x : LL.{v}) : SS.{w} := (up (dn x), chi (dn x))

theorem ff_inj : Function.Injective ff.{v,w} := by
  intro x y h
  exact dn_inj (congrArg (fun z : SS.{w} => dn z.1) h)

theorem ff_lie (x y : LL.{v}) : ff.{v,w} ⁅x,y⁆ = ⁅ff x, ff y⁆ := by
  apply Prod.ext
  · rfl
  · change chi (br (dn x) (dn y)) = 0
    exact if_neg (not_comm _ _)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arzhantsev_semisimple_lie_injection.main) := by
  intro h
  have key := h KK LL SS ff ff_inj ff_lie (up zz) (up zz)
  have he := congrArg Prod.snd key
  change chi (zz + zz) = chi zz + chi zz at he
  have hn : zz + zz ≠ zz := by
    intro e
    have := congrFun e 0
    norm_num [zz] at this
  norm_num [chi, hn] at he
