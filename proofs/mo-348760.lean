import OMAStatements.S_mo_348760
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Pi

/-! The degree-zero, degree-one and degree-two coordinates correspond to vertices, all ordered arrows, and one terminal socle vector per vertex. For the earlier permutation construction see https://mathoverflow.net/a/259403. Source: https://mathoverflow.net/questions/348760 -/

namespace QFModel

variable {n : ℕ} {K : Type} [Field K]

abbrev V (n : ℕ) (K : Type) := (Fin n → K) × (Fin n → Fin n → K) × (Fin n → K)
def mul (f : Fin n → Fin n) (x y : V n K) : V n K :=
  (fun i => x.1 i * y.1 i,
   fun i j => x.1 i * y.2.1 i j + x.2.1 i j * y.1 j,
   fun i => x.1 i * y.2.2 i + x.2.2 i * y.1 (f i) +
     ∑ j, x.2.1 i j * y.2.1 j (f i))
def eps (i : Fin n) : V n K := (Pi.single i 1, 0, 0)
def soc (i : Fin n) : V n K := (0, 0, Pi.single i 1)
def one : V n K := (1,0,0)

end QFModel

namespace QFModel

variable {n : ℕ} {K : Type} [Field K]

private theorem extV {x y : V n K}
    (h₁ : ∀ i, x.1 i = y.1 i)
    (h₂ : ∀ i j, x.2.1 i j = y.2.1 i j)
    (h₃ : ∀ i, x.2.2 i = y.2.2 i) : x = y :=
  Prod.ext (funext h₁) (Prod.ext (funext fun i => funext (h₂ i)) (funext h₃))

theorem mul_assoc' (f : Fin n → Fin n) (x y z : V n K) :
    mul f (mul f x y) z = mul f x (mul f y z) := by
  apply extV
  · intro i
    exact mul_assoc _ _ _
  · intro i j
    dsimp [mul]
    ring
  · intro i
    simp only [mul, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_add_distrib, mul_assoc]
    ring

theorem one_mul' (f : Fin n → Fin n) (x : V n K) : mul f one x = x := by
  apply extV <;> intros <;> simp [mul, one]

theorem mul_one' (f : Fin n → Fin n) (x : V n K) : mul f x one = x := by
  apply extV <;> intros <;> simp [mul, one]

theorem add_mul' (f : Fin n → Fin n) (x y z : V n K) :
    mul f (x + y) z = mul f x z + mul f y z := by
  apply extV <;> intros <;>
    simp [mul, add_mul, Finset.sum_add_distrib, add_comm, add_left_comm, add_assoc]

theorem mul_add' (f : Fin n → Fin n) (x y z : V n K) :
    mul f x (y + z) = mul f x y + mul f x z := by
  apply extV <;> intros <;>
    simp [mul, mul_add, Finset.sum_add_distrib, add_comm, add_left_comm, add_assoc]

theorem smul_mul' (f : Fin n → Fin n) (a : K) (x y : V n K) :
    mul f (a • x) y = a • mul f x y := by
  apply extV <;> intros <;>
    simp [mul, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

theorem mul_smul' (f : Fin n → Fin n) (a : K) (x y : V n K) :
    mul f x (a • y) = a • mul f x y := by
  apply extV <;> intros <;>
    simp [mul, smul_eq_mul, mul_add, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem radical_cube (f : Fin n → Fin n) (x : V n K) (hx : x.1 = 0) :
    mul f (mul f x x) x = 0 := by
  apply extV <;> intros <;> simp [mul, hx]

end QFModel

namespace QFModel
variable {n : ℕ} {K : Type} [Field K]

theorem eps_diag (f : Fin n → Fin n) (i : Fin n) :
    mul f (eps i) (eps i) = eps (K := K) i := by
  apply Prod.ext
  · funext r
    by_cases h : i = r <;> simp [eps, mul, Pi.single_apply, h, eq_comm]
  · apply Prod.ext <;> ext <;> simp [eps, mul]

theorem eps_orth (f : Fin n → Fin n) {i j : Fin n} (h : i ≠ j) :
    mul f (eps i) (eps j) = (0 : V n K) := by
  apply Prod.ext
  · funext r
    by_cases hi : r = i
    · subst r; simp [eps, mul, Pi.single_apply, h]
    · simp [eps, mul, Pi.single_apply, hi]
  · apply Prod.ext <;> ext <;> simp [eps, mul]

theorem eps_complete : (∑ i : Fin n, eps (K := K) i) = one := by
  apply Prod.ext
  · funext r
    simp [eps, one, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · apply Prod.ext <;> ext <;> simp [eps, one, Prod.snd_sum]

theorem link (f : Fin n → Fin n) (i j : Fin n) :
    ∃ x : V n K, mul f (mul f (eps i) x) (eps j) ≠ 0 := by
  let x : V n K := (0, fun a b => if a = i ∧ b = j then 1 else 0, 0)
  refine ⟨x, fun h => ?_⟩
  have hij := congrArg (fun z : V n K => z.2.1 i j) h
  simp [x, mul, eps] at hij

end QFModel

namespace QFModel

variable {n : ℕ} {K : Type} [Field K]

theorem soc_nonzero (i : Fin n) : soc (K := K) i ≠ 0 := by
  intro h
  have hi := congrArg (fun z : V n K => z.2.2 i) h
  simp [soc] at hi

theorem soc_action (f : Fin n → Fin n) (i : Fin n) (x : V n K) :
    mul f (soc i) x = x.1 (f i) • soc i := by
  apply Prod.ext
  · funext r
    simp [mul, soc]
  apply Prod.ext
  · funext r j
    simp [mul, soc]
  funext r
  by_cases h : r = i
  · subst r
    simp [mul, soc]
  · simp [mul, soc, Pi.single_eq_of_ne h]

theorem eps_soc (f : Fin n → Fin n) (i : Fin n) :
    mul f (eps i) (soc (K := K) i) = soc i := by
  apply Prod.ext
  · funext r
    simp [mul, eps, soc]
  apply Prod.ext
  · funext r j
    simp [mul, eps, soc]
  funext r
  by_cases h : r = i
  · subst r
    simp [mul, eps, soc]
  · simp [mul, eps, soc, Pi.single_eq_of_ne h]

theorem soc_iff (f : Fin n → Fin n) (i : Fin n) (x : V n K)
    (hx : mul f (eps i) x = x) :
    (∀ y : V n K, y.1 = 0 → mul f x y = 0) ↔ ∃ c : K, x = c • soc i := by
  constructor
  · intro hann
    -- Testing against the terminal vector at r recovers the diagonal at r.
    have hdiag (r : Fin n) : x.1 r = 0 := by
      have h := congrArg (fun z : V n K => z.2.2 r) (hann (soc r) rfl)
      simpa [mul, soc] using h
    -- This sum of arrows starting at j tests the coefficient of r → j in every row r.
    have harrow (r j : Fin n) : x.2.1 r j = 0 := by
      let y : V n K := (0, fun a _ => if a = j then 1 else 0, 0)
      have h := congrArg (fun z : V n K => z.2.2 r) (hann y rfl)
      simpa [y, mul, mul_ite] using h
    refine ⟨x.2.2 i, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · funext r
      simpa [soc] using hdiag r
    · funext r j
      simpa [soc] using harrow r j
    · funext r
      by_cases h : r = i
      · subst r
        simp [soc]
      · have hr := congrArg (fun z : V n K => z.2.2 r) hx
        simpa [mul, eps, soc, Pi.single_eq_of_ne h] using hr.symm
  · rintro ⟨c, rfl⟩ y hy
    apply Prod.ext
    · funext r
      simp [mul, soc]
    apply Prod.ext
    · funext r j
      simp [mul, soc]
    funext r
    simp [mul, soc, hy]

end QFModel
namespace QFModel
open OMA.S_mo_348760

variable {K : Type} [Field K] {n : ℕ}

private abbrev buildRing (W : Type) [AddCommGroup W] (u : W) (m : W → W → W)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (leftUnit : ∀ x, m u x = x) (rightUnit : ∀ x, m x u = x)
    (ld : ∀ x y z, m x (y + z) = m x y + m x z)
    (rd : ∀ x y z, m (x + y) z = m x z + m y z)
    (lz : ∀ x, m 0 x = 0) (rz : ∀ x, m x 0 = 0) : Ring W :=
  letI : One W := ⟨u⟩
  letI : Mul W := ⟨m⟩
  { (inferInstance : AddCommGroup W) with
    mul_assoc := assoc, one_mul := leftUnit, mul_one := rightUnit,
    left_distrib := ld, right_distrib := rd, zero_mul := lz, mul_zero := rz }

private noncomputable abbrev modelRing (f : Fin n → Fin n) : Ring (V n K) :=
  buildRing (V n K) one (mul f) (mul_assoc' f) (one_mul' f) (mul_one' f)
    (mul_add' f) (add_mul' f)
    (fun x => by apply Prod.ext <;> ext <;> simp [mul])
    (fun x => by apply Prod.ext <;> ext <;> simp [mul])

private theorem cube_eq {R : Type} [Ring R] (x : R) : x ^ 3 = (x * x) * x := by
  rw [show 3 = 2 + 1 by rfl, pow_succ, pow_two]

theorem construct (K : Type) [Field K] (n : ℕ) (f : Fin n → Fin n) :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra K A) (_ : Module.Finite K A)
      (e : Fin n → A) (q : A →ₐ[K] (Fin n → K)), realizes f e q := by
  classical
  letI : Ring (V n K) := modelRing f
  letI : Semiring (V n K) := (modelRing f).toSemiring
  letI : Algebra K (V n K) := Algebra.ofModule
    (fun a x y => smul_mul' (K := K) f a x y)
    (fun a x y => mul_smul' (K := K) f a x y)
  let q : V n K →ₐ[K] (Fin n → K) :=
    { toFun := Prod.fst
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => by funext i; change c * (1 : K) = _; simp }
  refine ⟨V n K, inferInstance, inferInstance, inferInstance, eps, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨eps_diag f, fun _ _ h => eps_orth f h⟩, eps_complete⟩
  · intro x; exact ⟨(x,0,0), rfl⟩
  · intro x hx
    refine ⟨3, ?_⟩
    exact (@cube_eq _ (modelRing f) x).trans (radical_cube f x hx)
  · intro i j
    change (eps (K := K) i).1 j = _
    simp [eps, Pi.single_apply, eq_comm]
  · intro i j; exact .rel i j (link f i j)
  · intro i
    exact ⟨soc i, soc_nonzero i, eps_soc f i, soc_action f i, soc_iff f i⟩

end QFModel

theorem OMA.solution : type_of% @OMA.S_mo_348760.main := by
  intro K _ n _ f
  exact QFModel.construct K n f
