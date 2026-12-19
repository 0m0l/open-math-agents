import Mathlib

/-!
# Self-adjointness of a diagonal-plus-perturbation Hamiltonian on l^2 (Kato-Rellich form)
Source: https://mathoverflow.net/questions/140202

The asker considers `H = H0 + V` on `l^2`, where `H0 = diag(E_i)` and `V` has matrix elements
`V_ij`, and asks for conditions on `V` guaranteeing that `H` is self-adjoint.

The claim: let `E : N -> R` be any real sequence (the asker's case: increasing to infinity).
`H0` is the maximal diagonal operator with domain `dom E = {x in l^2 | (E_i x_i) in l^2}`.
Let `V : dom E -> l^2` be a linear map which is symmetric (`<Vx,y> = <x,Vy>`, i.e. the matrix
`V_ij = <e_i, V e_j>` is Hermitian) and `H0`-bounded with relative bound `a < 1`:
`||V x|| <= a ||H0 x|| + b ||x||`. Then `H0 + V` with domain `dom E` is self-adjoint, in the
sense of Mathlib's `LinearPMap` adjoint (so in particular densely defined).
This is the Kato-Rellich theorem specialised to the diagonal `H0`; a bounded Hermitian `V`
(for instance a Hermitian matrix with sup_i sum_j |V_ij| finite) is the case `a = 0`.
-/

namespace OMA.S_mo_140202

/-- The Hilbert space `l^2(N; C)`. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- The domain of the diagonal operator `diag(E_i)`: sequences `x` with `(E_i x_i)` in `l^2`. -/
def dom (E : ℕ → ℝ) : Submodule ℂ L2 where
  carrier := {x | Memℓp (fun i => (E i : ℂ) * x i) 2}
  zero_mem' := by
    show Memℓp (fun i => (E i : ℂ) * (0 : L2) i) 2
    have h0 : (fun i => (E i : ℂ) * (0 : L2) i) = (0 : ∀ _ : ℕ, ℂ) := by
      ext i
      simp
    rw [h0]
    exact zero_memℓp
  add_mem' := by
    intro x y hx hy
    have hx' : Memℓp (fun i => (E i : ℂ) * x i) 2 := hx
    have hy' : Memℓp (fun i => (E i : ℂ) * y i) 2 := hy
    show Memℓp (fun i => (E i : ℂ) * (x + y) i) 2
    have h := Memℓp.add hx' hy'
    convert h using 1
    ext i
    simp [mul_add]
  smul_mem' := by
    intro c x hx
    have hx' : Memℓp (fun i => (E i : ℂ) * x i) 2 := hx
    show Memℓp (fun i => (E i : ℂ) * (c • x) i) 2
    have h := Memℓp.const_smul hx' c
    convert h using 1
    ext i
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The diagonal operator `H0 x = (E_i x_i)_i` on its domain. -/
def H0 (E : ℕ → ℝ) : dom E →ₗ[ℂ] L2 where
  toFun x := ⟨fun i => (E i : ℂ) * (x : L2) i, x.2⟩
  map_add' x y := by
    refine lp.ext (funext fun i => ?_)
    simp only [lp.coeFn_add, Pi.add_apply, Submodule.coe_add, mul_add]
  map_smul' c x := by
    refine lp.ext (funext fun i => ?_)
    simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem main : ∀ (E : ℕ → ℝ) (V : dom E →ₗ[ℂ] L2) (a b : ℝ), 0 ≤ a → a < 1 → 0 ≤ b →
    (∀ x : dom E, ‖V x‖ ≤ a * ‖H0 E x‖ + b * ‖(x : L2)‖) →
    (∀ x y : dom E, inner ℂ (V x) (y : L2) = inner ℂ (x : L2) (V y)) →
    IsSelfAdjoint (LinearPMap.mk (dom E) (H0 E + V) : L2 →ₗ.[ℂ] L2) := by
  sorry

end OMA.S_mo_140202
