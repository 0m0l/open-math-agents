import OMAReductions.R_mo_198298_R1_H2_R1

/-!
# An integer labelling for finite sets of words

We reuse the polynomial interpolation from our proof of mo-198298.R1.H1
for Bergman's binomial case. To handle an entire finite support, take
the first coefficient where any two words in the support differ. The
lower coefficients then agree simultaneously, so one coordinate gives
a nonconstant integer labelling that translates under every two-sided
context. This works even inside a single coset of the commutator subgroup.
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

end WordHeight

open WordHeight

theorem OMA.solution : OMA.R_mo_198298_R1_H2_R1.H1 := by
  classical
  intro α S size
  let varies (n : ℕ) := ∃ g ∈ S, ∃ h ∈ S, (P g).coeff n ≠ (P h).coeff n
  have some : ∃ n, varies n := by
    obtain ⟨g,hg,h,hh,ne⟩ := Finset.one_lt_card.mp size
    by_contra hn
    apply ne
    apply P_injective
    apply Polynomial.ext
    intro n
    by_contra diff
    exact hn ⟨n,g,hg,h,hh,diff⟩
  let n := Nat.find some
  obtain ⟨g,hg,h,hh,diff⟩ := (show varies n from Nat.find_spec some)
  have pick : ∃ (i j : Fin 2) (u : FreeGroup α),
      (((P g).coeff n) i j).coeff u ≠ (((P h).coeff n) i j).coeff u := by
    by_contra! same
    apply diff
    ext i j u
    exact same i j u
  obtain ⟨i,j,u,hu⟩ := pick
  let H (z : FreeGroup α) := (((P z).coeff n) i j).coeff u
  refine ⟨H,⟨g,hg,h,hh,hu⟩,?_⟩
  intro a b
  refine ⟨H (a*g*b) - H g, ?_⟩
  intro z hz
  have low (m : ℕ) (hm : m < n) : (P z - P g).coeff m = 0 := by
    rw [Polynomial.coeff_sub, sub_eq_zero]
    by_contra d
    exact Nat.find_min some hm ⟨z,hz,g,hg,d⟩
  have e : (P (a*z*b)).coeff n - (P (a*g*b)).coeff n =
      (P z).coeff n - (P g).coeff n := by
    rw [← Polynomial.coeff_sub, ← Polynomial.coeff_sub, P_mul, P_mul a z, P_mul,
      P_mul a g, ← sub_mul, ← mul_sub]
    exact first_both (P a) _ (P b) (path_spec a).1 (path_spec b).1 low
  have ed : H (a*z*b) - H (a*g*b) = H z - H g := by
    have k := congrArg (fun M : Mat (ZG α) => (M i j).coeff u) e
    simpa [H, Matrix.sub_apply] using k
  omega

end
