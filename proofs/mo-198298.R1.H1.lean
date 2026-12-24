import OMAReductions.R_mo_198298_R1

/-!
# The binomial case of Bergman's question, MathOverflow 198298

This is the free-group case of Proposition 10 in arXiv:1905.12704.
We give a direct proof. Over the integral group ring, polynomial elementary
matrices interpolate between the identity at zero and a diagonal matrix
at one whose first entry recovers the word. At the first coefficient
where two words differ, multiplying by arbitrary common left and right
contexts preserves that difference. An integer coordinate and Euclidean
division give a height that increases by one under every such substitution.
Exponential weights then annihilate all translates of the binomial and
give a nonzero value on the identity. No finiteness of the field is needed.
-/

noncomputable section

namespace WordHeight

open Polynomial

private abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

section Paths

variable {R : Type} [Ring R]

private lemma evmul (p q : R[X]) : (p*q).eval 1 = p.eval 1 * q.eval 1 :=
  eval₂_mul_noncomm (RingHom.id _) 1 (fun _ => Commute.one_right _)

private def shear (a : R) (h : a*a = 0) : R[X]ˣ :=
  let p : R[X] := C a * X
  have sq : p*p = 0 := by
    change C a * (X : R[X]) * (C a * X) = 0
    rw [mul_assoc, X_mul, ← mul_assoc, ← mul_assoc, ← map_mul, h, map_zero, zero_mul,
      zero_mul]
  ⟨1+p, 1-p, by rw [mul_sub, mul_one, add_mul, one_mul, sq]; abel,
    by rw [mul_add, mul_one, sub_mul, one_mul, sq]; abel⟩

private def up (a : R) : (Mat R)[X]ˣ :=
  shear !![0, a; 0, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

private def low (a : R) : (Mat R)[X]ˣ :=
  shear !![0, 0; a, 0] (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

private def flipPath (a b : R) := up a * low (-b) * up a

private lemma flip_zero (a b : R) :
    ((flipPath a b).val).coeff 0 = 1 := by
  simp [flipPath, up, low, shear, mul_coeff_zero]

private lemma flip_one {a b : R} (ab : a*b = 1) (ba : b*a = 1) :
    ((flipPath a b).val).eval 1 = !![0, a; -b, 0] := by
  simp only [flipPath, Units.val_mul, evmul, up, low, shear, eval_add, eval_one,
    eval_mul_X, eval_C, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ab, ba]

private def diagPath (a b : R) := flipPath a b * flipPath (-1) (-1)

private lemma diag_zero (a b : R) : (diagPath a b).val.coeff 0 = 1 := by
  rw [diagPath, Units.val_mul, mul_coeff_zero, flip_zero, flip_zero, one_mul]

private lemma diag_one {a b : R} (ab : a*b = 1) (ba : b*a = 1) :
    (diagPath a b).val.eval 1 = !![a, 0; 0, b] := by
  rw [diagPath, Units.val_mul, evmul, flip_one ab ba,
    flip_one (show (-1:R)*(-1) = 1 by simp) (by simp)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end Paths

open MonoidAlgebra (single single_mul_single)

variable {α : Type}

private abbrev ZG (α : Type) := MonoidAlgebra ℤ (FreeGroup α)
private abbrev basisZ (g : FreeGroup α) : ZG α := single g 1

private lemma basis_mul (g h : FreeGroup α) : basisZ g * basisZ h = basisZ (g*h) := by
  rw [basisZ, basisZ, single_mul_single, one_mul]

private lemma basis_one : basisZ (1 : FreeGroup α) = 1 := MonoidAlgebra.one_def.symm

private noncomputable def path : FreeGroup α →* (Mat (ZG α))[X]ˣ :=
  FreeGroup.lift fun a => diagPath (basisZ (FreeGroup.of a)) (basisZ (FreeGroup.of a)⁻¹)

private noncomputable def P (g : FreeGroup α) : (Mat (ZG α))[X] := (path g).val

private lemma P_mul (g h : FreeGroup α) : P (g*h) = P g * P h := by
  unfold P; rw [map_mul, Units.val_mul]

private lemma P_one : P (1 : FreeGroup α) = 1 := by simp [P]

private lemma path_spec (g : FreeGroup α) :
    (P g).coeff 0 = 1 ∧ (P g).eval 1 0 0 = basisZ g ∧ (P g).eval 1 0 1 = 0 := by
  induction g using FreeGroup.induction_on with
  | C1 => simp [P_one, basis_one]
  | of a =>
    let x := FreeGroup.of a
    have e : P (FreeGroup.of a) = (diagPath (basisZ x) (basisZ x⁻¹)).val := by
      rw [P, path, FreeGroup.lift_apply_of]
    rw [e, diag_zero, diag_one (by rw [basis_mul, mul_inv_cancel, basis_one])
      (by rw [basis_mul, inv_mul_cancel, basis_one])]
    exact ⟨rfl,rfl,rfl⟩
  | inv_of a ih =>
    let x := FreeGroup.of a
    have id : P x * P x⁻¹ = 1 := by rw [← P_mul, mul_inv_cancel, P_one]
    have z := congrArg (fun p => Polynomial.coeff p 0) id
    have m := congrArg (fun p => Polynomial.eval 1 p) id
    change (P x).coeff 0 = 1 ∧ (P x).eval 1 0 0 = basisZ x ∧ (P x).eval 1 0 1 = 0 at ih
    simp only [mul_coeff_zero, ih.1, one_mul, coeff_one_zero] at z
    rw [evmul, eval_one] at m
    have left (j : Fin 2) := congrArg (fun A : Mat (ZG α) => A 0 j) m
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ih.2.1, ih.2.2, zero_mul, add_zero] at left
    have recover (j : Fin 2) := congrArg (fun a => basisZ x⁻¹ * a) (left j)
    simp only [← mul_assoc, basis_mul, inv_mul_cancel, basis_one, one_mul] at recover
    refine ⟨z, ?_, ?_⟩
    · simpa using recover 0
    · simpa using recover 1
  | mul g h ig ih =>
    rw [P_mul, mul_coeff_zero, ig.1, ih.1, evmul]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ig.2.1, ig.2.2, ih.2.1, ih.2.2]

private lemma P_injective : Function.Injective (P (α := α)) := by
  classical
  intro g h e
  have eq : basisZ g = basisZ h := by rw [← (path_spec g).2.1, ← (path_spec h).2.1, e]
  by_contra ne
  have bad := congrArg (fun a : ZG α => a.coeff g) eq
  simp [basisZ, Ne.symm ne] at bad

section Initial

variable {R : Type} [Ring R]

private lemma first_left {n : ℕ} (p q : R[X]) (hp : p.coeff 0 = 1)
    (hq : ∀ i < n, q.coeff i = 0) : (p*q).coeff n = q.coeff n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [hp]
  intro i hi ne
  have b := Finset.mem_range.mp hi
  simp [hq (n-i) (by omega)]

private lemma first_right {n : ℕ} (p q : R[X]) (hp : p.coeff 0 = 1)
    (hq : ∀ i < n, q.coeff i = 0) : (q*p).coeff n = q.coeff n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single_of_mem n (by simp)]
  · simp [hp]
  intro i hi ne
  have b := Finset.mem_range.mp hi
  simp [hq i (by omega)]

private lemma first_both {n : ℕ} (p q r : R[X]) (hp : p.coeff 0 = 1) (hr : r.coeff 0 = 1)
    (hq : ∀ i < n, q.coeff i = 0) : (p*q*r).coeff n = q.coeff n := by
  refine Eq.trans (first_right r (p*q) hr ?_) (first_left p q hp hq)
  intro j hj
  rw [first_left p q hp (fun i hi => hq i (hi.trans hj)), hq j hj]

end Initial

/-- A single integral coordinate distinguishes the words, with the same
nonzero increment in all left and right contexts. -/
private lemma height {g h : FreeGroup α} (ne : g ≠ h) :
    ∃ H : FreeGroup α → ℤ, ∀ a b, H (a*h*b) = H (a*g*b) + 1 := by
  classical
  have diff : ∃ n, (P h - P g).coeff n ≠ 0 := by
    by_contra! hzero
    have e : P h - P g = 0 := Polynomial.ext (fun n => by rw [hzero, coeff_zero])
    exact ne (P_injective (sub_eq_zero.mp e)).symm
  let n := Nat.find diff
  let D := (P h - P g).coeff n
  have nz : D ≠ 0 := Nat.find_spec diff
  have pick : ∃ (i j : Fin 2) (u : FreeGroup α), (D i j).coeff u ≠ 0 := by
    by_contra! zero
    apply nz
    ext i j u
    exact zero i j u
  obtain ⟨i,j,u,hu⟩ := pick
  let F (z : FreeGroup α) := (((P z).coeff n) i j).coeff u
  let d := (D i j).coeff u
  refine ⟨fun z => F z / d, ?_⟩
  intro a b
  have low (m : ℕ) (hm : m < n) : (P h - P g).coeff m = 0 :=
    not_not.mp (Nat.find_min diff hm)
  have e : (P (a*h*b)).coeff n - (P (a*g*b)).coeff n = D := by
    rw [← Polynomial.coeff_sub, P_mul, P_mul a h, P_mul, P_mul a g, ← sub_mul, ← mul_sub]
    exact first_both (P a) _ (P b) (path_spec a).1 (path_spec b).1 low
  have ed : F (a*h*b) - F (a*g*b) = d := by
    have k := congrArg (fun M : Mat (ZG α) => (M i j).coeff u) e
    simpa [F, d, Matrix.sub_apply] using k
  change F (a*h*b) / d = F (a*g*b) / d + 1
  rw [show F (a*h*b) = F (a*g*b) + d by omega,
    Int.add_ediv_of_dvd_right (dvd_refl d), Int.ediv_self hu]

section Functional

variable {K : Type} [Field K] {G : Type} [Group G]

private def test (w : G → K) : MonoidAlgebra K G →+ K :=
  (Finsupp.linearCombination K w).toAddMonoidHom.comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma test_basis (w : G → K) (g : G) (a : K) :
    test w (single g a) = a * w g := by
  change Finsupp.linearCombination K w (Finsupp.single g a) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

private lemma kill {g h : G} {p q : K} (w : G → K)
    (cancel : ∀ a b, p * w (a*g*b) + q * w (a*h*b) = 0)
    (y z : MonoidAlgebra K G) :
    test w (y * (single g p + single h q) * z) = 0 := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y₁ y₂ i j => rw [add_mul, add_mul, map_add, i, j, add_zero]
  | single a s =>
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z₁ z₂ i j => rw [mul_add _ z₁ z₂, map_add, i, j, add_zero]
    | single b t =>
      rw [mul_add, add_mul, map_add, single_mul_single, single_mul_single,
        single_mul_single, single_mul_single, test_basis, test_basis]
      linear_combination s*t * cancel a b

private lemma binomial_of_height {g h : G} {p q : K} (hp : p ≠ 0) (hq : q ≠ 0)
    (H : G → ℤ) (step : ∀ a b, H (a*h*b) = H (a*g*b) + 1)
    (n : ℕ) (y z : Fin n → MonoidAlgebra K G) :
    ∑ i, y i * (single g p + single h q) * z i ≠ 1 := by
  let c := -p / q
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hp) hq
  have eq : q * c = -p := by dsimp [c]; field_simp
  let w (a : G) := c ^ H a
  have cancel (a b : G) : p * w (a*g*b) + q * w (a*h*b) = 0 := by
    unfold w
    rw [step, zpow_add₀ hc, zpow_one, mul_left_comm q, eq]
    ring
  intro e
  have he := congrArg (test w) e
  rw [map_sum, Finset.sum_eq_zero (fun i _ => kill w cancel (y i) (z i)),
    MonoidAlgebra.one_def, test_basis, one_mul] at he
  exact (zpow_ne_zero _ hc) he.symm

end Functional

/-- Two terms never generate the unit ideal over any field. -/
theorem binomial (K : Type) [Field K] (α : Type) (x : MonoidAlgebra K (FreeGroup α))
    (size : x.coeff.support.card = 2) (n : ℕ)
    (y z : Fin n → MonoidAlgebra K (FreeGroup α)) :
    ∑ i, y i * x * z i ≠ 1 := by
  classical
  obtain ⟨g,h,ne,supp⟩ := Finset.card_eq_two.mp size
  have hg : x.coeff g ≠ 0 := Finsupp.mem_support_iff.mp (by rw [supp]; simp)
  have hh : x.coeff h ≠ 0 := Finsupp.mem_support_iff.mp (by rw [supp]; simp)
  have pair : x = single g (x.coeff g) + single h (x.coeff h) := by
    calc
      x = x.coeff.sum single := (MonoidAlgebra.sum_coeff_single _).symm
      _ = _ := by
        unfold Finsupp.sum
        rw [supp, Finset.sum_pair ne]
  obtain ⟨H,step⟩ := height ne
  rw [pair]
  exact binomial_of_height hg hh H step n y z

end WordHeight

theorem OMA.solution : OMA.R_mo_198298_R1.H1 := by
  intro K _ _ α x
  exact WordHeight.binomial K α x

end
