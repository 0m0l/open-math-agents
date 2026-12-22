import OMAStatements.S_mo_162259
import Mathlib

/-!
# Dehn function `n^d` with simply connected asymptotic cones

Witness for `d = k + 2`: the group `G_k = ℤ^(k+1) ⋊ ℤ` presented by generators `t, a_0, ..., a_k`,
the `a_i` commuting, `t a_i t⁻¹ = a_i a_(i+1)` for `i < k` and `t a_k t⁻¹ = a_k` (the unipotent
Jordan block of size `k + 1`; `ℤ^2` for `d = 2`, the Heisenberg group for `d = 3`).

References.
* G. Baumslag, C. F. Miller III, H. Short, Isoperimetric inequalities and the homology of groups,
  Invent. Math. 113 (1993). Our `G_k` is their `G_(k+1)` after inverting `t` and shifting the
  generator indices. On p. 10 they apply Theorem 8 to their `G_(k+2)` to obtain
  `Φ^cent_{G_(k+1)}(n) ⪰ n^(k+2)` for its quotient.
* M. R. Bridson and Ch. Pittet, Isoperimetric inequalities for the fundamental groups of torus
  bundles over the circle, Geom. Dedicata 49 (1994), 203–219.
* M. R. Bridson and T. R. Riley, The lengths of conjugators in the model filiform groups (preprint
  dated 29 May 2025, revised 9 January 2026). Our `G_k` is their `Γ_(k+1)`. Lemma 3.2 bounds the
  normal-form exponents in terms of word length, and Proposition 3.3 gives the converse bound up to
  a constant.
-/

namespace OMA_Helpers

open OMA.S_mo_162259
open Filter

variable {m : ℕ}

private noncomputable def jordanRels (k : ℕ) :
    Finset (FreeGroup (Fin (k + 2))) := by
  classical
  let t : FreeGroup (Fin (k + 2)) := FreeGroup.of 0
  let a (i : Fin (k + 1)) := FreeGroup.of i.succ
  let b (i : Fin (k + 1)) :=
    if h : i.val < k then a ⟨i.val + 1, by omega⟩ else 1
  let comm (p : Fin (k + 1) × Fin (k + 1)) :=
    a p.1 * a p.2 * (a p.1)⁻¹ * (a p.2)⁻¹
  let act (i : Fin (k + 1)) := t * a i * t⁻¹ * (a i * b i)⁻¹
  exact (Finset.univ.image comm) ∪ (Finset.univ.image act)


/-! ## Lower bound `jordanLower`: affine model over `ℤ[X]/(X^(k+2))` (central lift) -/

open Polynomial

structure Aff (R : Type) [CommRing R] where
  u : Rˣ
  v : R

namespace Aff
variable {R : Type} [CommRing R]
instance : Mul (Aff R) := ⟨fun a b => ⟨a.u * b.u, a.v + a.u * b.v⟩⟩
instance : One (Aff R) := ⟨⟨1, 0⟩⟩
instance : Inv (Aff R) := ⟨fun a => ⟨a.u⁻¹, -((a.u⁻¹ : Rˣ) * a.v)⟩⟩
theorem ext' {a b : Aff R} (hu : (a.u : R) = b.u) (hv : a.v = b.v) : a = b := by
  cases a; cases b; simp only [Aff.mk.injEq]; exact ⟨Units.ext hu, hv⟩
@[simp] lemma mul_u (a b : Aff R) : (a * b).u = a.u * b.u := rfl
@[simp] lemma mul_v (a b : Aff R) : (a * b).v = a.v + a.u * b.v := rfl
@[simp] lemma one_u : (1 : Aff R).u = 1 := rfl
@[simp] lemma one_v : (1 : Aff R).v = 0 := rfl
@[simp] lemma inv_u (a : Aff R) : a⁻¹.u = a.u⁻¹ := rfl
@[simp] lemma inv_v (a : Aff R) : a⁻¹.v = -((a.u⁻¹ : Rˣ) * a.v) := rfl
instance : Group (Aff R) := Group.ofLeftAxioms
  (fun a b c => by refine Aff.ext' ?_ ?_ <;> simp [mul_assoc, mul_add, add_assoc])
  (fun a => by refine Aff.ext' ?_ ?_ <;> simp)
  (fun a => by refine Aff.ext' ?_ ?_ <;> simp)

lemma tr_pow (p : R) (n : ℕ) : (⟨1, p⟩ : Aff R) ^ n = ⟨1, (n : R) * p⟩ := by
  induction n with
  | zero => refine Aff.ext' ?_ ?_ <;> simp
  | succ n ih => rw [pow_succ, ih]; refine Aff.ext' ?_ ?_ <;> simp; ring

lemma diag_pow (w : Rˣ) (n : ℕ) : (⟨w, 0⟩ : Aff R) ^ n = ⟨w ^ n, 0⟩ := by
  induction n with
  | zero => refine Aff.ext' ?_ ?_ <;> simp
  | succ n ih => rw [pow_succ, ih]; refine Aff.ext' ?_ ?_ <;> simp [pow_succ]
end Aff

lemma one_add_pow_expand {R : Type} [CommRing R] (x : R) (n : ℕ) :
    ∃ d : R, (1 + x) ^ n = 1 + n * x + x ^ 2 * d := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨n + d + x * d, by rw [pow_succ, hd]; push_cast; ring⟩

section Lower
variable (k : ℕ)

abbrev Rk : Type := Polynomial ℤ ⧸ Ideal.span {(X : ℤ[X]) ^ (k + 2)}

noncomputable abbrev xk : Rk k := Ideal.Quotient.mk _ X

theorem xk_pow : (xk k) ^ (k + 2) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _

theorem xk_order (c : ℤ) (h : (c : Rk k) * xk k ^ (k + 1) = 0) : c = 0 := by
  have h' : Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 2)}) (C c * X ^ (k + 1)) = 0 := by
    rw [map_mul, map_pow, show Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 2)}) (C c) =
      (c : Rk k) from eq_intCast ((Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 2)})).comp
        (C : ℤ →+* ℤ[X])) c]; exact h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h'
  simpa [Polynomial.coeff_C_mul_X_pow] using h' (k + 1) (by omega)

theorem key (n : ℕ) :
    (n : Rk k) * ((1 + xk k) ^ n - 1) ^ (k + 1) = (n : Rk k) ^ (k + 2) * xk k ^ (k + 1) := by
  obtain ⟨d, hd⟩ := one_add_pow_expand (xk k) n
  have h1 : (1 + xk k) ^ n - 1 = xk k * (n + xk k * d) := by rw [hd]; ring
  obtain ⟨f, hf⟩ : (xk k * d) ∣ (n + xk k * d) ^ (k + 1) - (n : Rk k) ^ (k + 1) := by
    simpa using sub_dvd_pow_sub_pow ((n : Rk k) + xk k * d) (n : Rk k) (k + 1)
  rw [sub_eq_iff_eq_add'] at hf
  rw [h1, mul_pow, hf]
  linear_combination ((n : Rk k) * d * f) * xk_pow k

noncomputable def U : (Rk k)ˣ := (IsNilpotent.isUnit_one_add ⟨k + 2, xk_pow k⟩).unit

@[simp] theorem U_val : ((U k : (Rk k)ˣ) : Rk k) = 1 + xk k :=
  IsUnit.unit_spec _

noncomputable def gen : Fin (k + 2) → Aff (Rk k) :=
  Fin.cases ⟨U k, 0⟩ (fun i => ⟨1, xk k ^ (i : ℕ)⟩)

noncomputable def psi : FreeGroup (Fin (k + 2)) →* Aff (Rk k) := FreeGroup.lift (gen k)

@[simp] theorem psi_zero : psi k (FreeGroup.of 0) = ⟨U k, 0⟩ := by
  simp [psi, FreeGroup.lift_apply_of, gen]

@[simp] theorem psi_succ (i : Fin (k + 1)) :
    psi k (FreeGroup.of i.succ) = ⟨1, xk k ^ (i : ℕ)⟩ := by
  simp [psi, FreeGroup.lift_apply_of, gen]

/-- Every relator maps to `1` or to the central translation by `x^(k+1)`. -/
theorem rel_img (r : FreeGroup (Fin (k + 2))) (hr : r ∈ jordanRels k) :
    ∃ s : ℤ, |s| ≤ 1 ∧ psi k r = ⟨1, (s : Rk k) * xk k ^ (k + 1)⟩ := by
  unfold jordanRels at hr
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hr
  rcases hr with ⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨0, by simp, ?_⟩
    refine Aff.ext' ?_ ?_ <;> simp
  · by_cases h : (i : ℕ) < k
    · refine ⟨0, by simp, ?_⟩
      simp only [dif_pos h, map_mul, map_inv, psi_zero, psi_succ]
      refine Aff.ext' ?_ ?_ <;> simp [pow_succ] <;> ring
    · have hi : (i : ℕ) = k := by omega
      refine ⟨1, by simp, ?_⟩
      refine Aff.ext' ?_ ?_ <;> simp [hi, pow_succ] <;> ring

theorem rel_sgn (r : FreeGroup (Fin (k + 2)))
    (hr : r ∈ jordanRels k ∨ r⁻¹ ∈ jordanRels k) :
    ∃ s : ℤ, |s| ≤ 1 ∧ psi k r = ⟨1, (s : Rk k) * xk k ^ (k + 1)⟩ := by
  rcases hr with hr | hr
  · exact rel_img k r hr
  · obtain ⟨s, hs, h⟩ := rel_img k _ hr
    refine ⟨-s, by simpa using hs, ?_⟩
    have : psi k r = (psi k r⁻¹)⁻¹ := by simp
    rw [this, h]; refine Aff.ext' ?_ ?_ <;> simp <;> ring

theorem central (g : FreeGroup (Fin (k + 2))) :
    ((psi k g).u : Rk k) * xk k ^ (k + 1) = xk k ^ (k + 1) := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    show ((psi k (FreeGroup.of x)).u : Rk k) * _ = _
    refine Fin.cases ?_ (fun i => ?_) x
    · simp only [psi_zero, U_val]
      linear_combination xk_pow k
    · simp
  | inv_of x hx =>
    rw [map_inv, Aff.inv_u]
    conv_lhs => rw [← hx]
    rw [← mul_assoc, Units.inv_mul, one_mul]
  | mul x y hx hy =>
    simp only [map_mul, Aff.mul_u, Units.val_mul]
    rw [mul_assoc, hy, hx]

theorem conj_center (a : Aff (Rk k)) (ha : (a.u : Rk k) * xk k ^ (k + 1) = xk k ^ (k + 1))
    (c : Rk k) : a * ⟨1, c * xk k ^ (k + 1)⟩ * a⁻¹ = ⟨1, c * xk k ^ (k + 1)⟩ := by
  refine Aff.ext' ?_ ?_
  · simp
  · simp only [Aff.mul_v, Aff.inv_v, Aff.mul_u, Units.val_mul, Units.val_one, mul_one]
    have : (a.u : Rk k) * (c * xk k ^ (k + 1)) = c * xk k ^ (k + 1) := by
      rw [mul_left_comm, ha]
    have h2 : (a.u : Rk k) * (((a.u⁻¹ : (Rk k)ˣ) : Rk k) * a.v) = a.v := by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [this]; linear_combination (-1 : Rk k) * h2

theorem list_count (l : List (FreeGroup (Fin (k + 2)) × FreeGroup (Fin (k + 2))))
    (hl : ∀ p ∈ l, p.2 ∈ jordanRels k ∨ p.2⁻¹ ∈ jordanRels k) :
    ∃ e : ℤ, |e| ≤ l.length ∧
      psi k (l.map fun p => p.1 * p.2 * p.1⁻¹).prod = ⟨1, (e : Rk k) * xk k ^ (k + 1)⟩ := by
  induction l with
  | nil => exact ⟨0, by simp, by refine Aff.ext' ?_ ?_ <;> simp⟩
  | cons p l ih =>
    obtain ⟨e, he, hprod⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    obtain ⟨s, hs, hps⟩ := rel_sgn k p.2 (hl p (by simp))
    refine ⟨s + e, ?_, ?_⟩
    · simp only [List.length_cons]; push_cast
      linarith [abs_add_le s e]
    · rw [List.map_cons, List.prod_cons, map_mul, hprod, map_mul, map_mul, map_inv, hps,
        conj_center k _ (central k p.1)]
      refine Aff.ext' ?_ ?_ <;> simp; push_cast; ring

/-- The lower-bound words: `u_0 = a_0^n`, `u_{j+1} = [t^n, u_j]`. -/
noncomputable def uw (n : ℕ) : ℕ → FreeGroup (Fin (k + 2))
  | 0 => FreeGroup.of (0 : Fin (k + 1)).succ ^ n
  | j + 1 => FreeGroup.of 0 ^ n * uw n j * (FreeGroup.of 0 ^ n)⁻¹ * (uw n j)⁻¹

theorem psi_uw (n j : ℕ) :
    psi k (uw k n j) = ⟨1, (n : Rk k) * ((1 + xk k) ^ n - 1) ^ j⟩ := by
  induction j with
  | zero =>
    simp only [uw]; rw [map_pow, psi_succ, Aff.tr_pow]; refine Aff.ext' ?_ ?_ <;> simp
  | succ j ih =>
    simp only [uw, map_mul, map_inv, map_pow, psi_zero, ih, Aff.diag_pow]
    refine Aff.ext' ?_ ?_
    · simp
    · simp [Units.val_pow_eq_pow_val]; ring

theorem uw_norm (n j : ℕ) : (uw k n j).norm ≤ 4 ^ j * n := by
  induction j with
  | zero => simp [uw, FreeGroup.norm_of_pow]
  | succ j ih =>
    simp only [uw]
    have e1 := FreeGroup.norm_mul_le (FreeGroup.of (0 : Fin (k + 2)) ^ n * uw k n j *
      (FreeGroup.of 0 ^ n)⁻¹) (uw k n j)⁻¹
    have e2 := FreeGroup.norm_mul_le (FreeGroup.of (0 : Fin (k + 2)) ^ n * uw k n j)
      (FreeGroup.of 0 ^ n)⁻¹
    have e3 := FreeGroup.norm_mul_le (FreeGroup.of (0 : Fin (k + 2)) ^ n) (uw k n j)
    rw [FreeGroup.norm_inv_eq] at e1 e2
    rw [FreeGroup.norm_of_pow] at e2 e3
    have h4 : 4 ^ (j + 1) * n = 4 * (4 ^ j * n) := by ring
    have h5 : n ≤ 4 ^ j * n := Nat.le_mul_of_pos_left n (by positivity)
    omega

/-- Area lower bound: any product of conjugates of relators equal to `u_(k+1)` has at least
`n^(k+2)` factors. -/
theorem area_ge (n : ℕ) (l : List (FreeGroup (Fin (k + 2)) × FreeGroup (Fin (k + 2))))
    (hl : ∀ p ∈ l, p.2 ∈ jordanRels k ∨ p.2⁻¹ ∈ jordanRels k)
    (hw : uw k n (k + 1) = (l.map fun p => p.1 * p.2 * p.1⁻¹).prod) :
    n ^ (k + 2) ≤ l.length := by
  obtain ⟨e, he, hprod⟩ := list_count k l hl
  rw [← hw, psi_uw, key] at hprod
  have hv := congrArg Aff.v hprod
  simp only at hv
  have h0 : (((n ^ (k + 2) : ℕ) : ℤ) - e : ℤ) = 0 := by
    apply xk_order k
    push_cast; rw [sub_mul, hv, sub_self]
  have : ((n ^ (k + 2) : ℕ) : ℤ) ≤ |e| := by rw [sub_eq_zero.1 h0]; exact le_abs_self e
  exact_mod_cast this.trans he

/-! ### `u_(k+1)` is trivial in `G_k`: filtration `V i = ⟨a_j : j ≥ i⟩` -/

theorem comm_of_rel {G : Type} [Group G] (x y : G) (h : x * y * x⁻¹ * y⁻¹ = 1) :
    x * y = y * x := by
  calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = y * x := by rw [h, one_mul]

noncomputable def tG : Grp (jordanRels k) := PresentedGroup.mk _ (FreeGroup.of 0)

noncomputable def aG (j : ℕ) : Grp (jordanRels k) :=
  if h : j < k + 1 then PresentedGroup.mk _ (FreeGroup.of (⟨j, h⟩ : Fin (k + 1)).succ) else 1

theorem aG_comm (i j : ℕ) : aG k i * aG k j = aG k j * aG k i := by
  by_cases hi : i < k + 1
  · by_cases hj : j < k + 1
    · rw [aG, aG, dif_pos hi, dif_pos hj]
      have h : (FreeGroup.of (⟨i, hi⟩ : Fin (k + 1)).succ * FreeGroup.of (⟨j, hj⟩ : Fin (k + 1)).succ *
          (FreeGroup.of (⟨i, hi⟩ : Fin (k + 1)).succ)⁻¹ *
          (FreeGroup.of (⟨j, hj⟩ : Fin (k + 1)).succ)⁻¹ : FreeGroup (Fin (k + 2))) ∈
          ((jordanRels k : Finset _) : Set (FreeGroup (Fin (k + 2)))) := by
        rw [Finset.mem_coe]; unfold jordanRels
        exact Finset.mem_union_left _
          (Finset.mem_image.2 ⟨(⟨i, hi⟩, ⟨j, hj⟩), Finset.mem_univ _, rfl⟩)
      have h1 := PresentedGroup.one_of_mem h
      simp only [map_mul, map_inv] at h1
      exact comm_of_rel _ _ h1
    · simp [aG, hj]
  · simp [aG, hi]

theorem aG_act (j : ℕ) : tG k * aG k j * (tG k)⁻¹ = aG k j * aG k (j + 1) := by
  by_cases hj : j < k + 1
  · have h : (FreeGroup.of 0 * FreeGroup.of (⟨j, hj⟩ : Fin (k + 1)).succ * (FreeGroup.of 0)⁻¹ *
        (FreeGroup.of (⟨j, hj⟩ : Fin (k + 1)).succ *
          (if h : j < k then FreeGroup.of (⟨j + 1, by omega⟩ : Fin (k + 1)).succ else 1))⁻¹ :
        FreeGroup (Fin (k + 2))) ∈ ((jordanRels k : Finset _) : Set (FreeGroup (Fin (k + 2)))) := by
      rw [Finset.mem_coe]; unfold jordanRels
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
    have h1 := PresentedGroup.one_of_mem h
    by_cases hjk : j < k
    · simp only [dif_pos hjk, map_mul, map_inv] at h1
      have h2 := mul_inv_eq_one.1 h1
      rw [tG, aG, aG, dif_pos hj, dif_pos (by omega : j + 1 < k + 1), h2]
    · simp only [dif_neg hjk, map_mul, map_inv, map_one, mul_one] at h1
      have h2 := mul_inv_eq_one.1 h1
      rw [tG, aG, aG, dif_pos hj, dif_neg (by omega : ¬ j + 1 < k + 1), h2, mul_one]
  · simp [aG, hj, show ¬ j + 1 < k + 1 by omega]

def VG (i : ℕ) : Subgroup (Grp (jordanRels k)) :=
  Subgroup.closure {g | ∃ j, i ≤ j ∧ g = aG k j}

theorem VG_mono {i i' : ℕ} (h : i ≤ i') : VG k i' ≤ VG k i := by
  apply Subgroup.closure_mono
  rintro g ⟨j, hj, rfl⟩
  exact ⟨j, by omega, rfl⟩

theorem VG_comm {x y : Grp (jordanRels k)} (hx : x ∈ VG k 0) (hy : y ∈ VG k 0) :
    x * y = y * x := by
  have hcomm : ∀ x ∈ {g | ∃ j, 0 ≤ j ∧ g = aG k j}, ∀ y ∈ {g | ∃ j, 0 ≤ j ∧ g = aG k j},
      x * y = y * x := by
    rintro x ⟨i, -, rfl⟩ y ⟨j, -, rfl⟩
    exact aG_comm k i j
  exact congrArg Subtype.val ((Subgroup.closureCommGroupOfComm hcomm).mul_comm ⟨x, hx⟩ ⟨y, hy⟩)

theorem VG_conj (i : ℕ) {x : Grp (jordanRels k)} (hx : x ∈ VG k i) :
    tG k * x * (tG k)⁻¹ ∈ VG k i := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [aG_act]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨j, hj, rfl⟩)
      (Subgroup.subset_closure ⟨j + 1, by omega, rfl⟩)
  | one => simp
  | mul x y _ _ hx hy =>
    have : tG k * (x * y) * (tG k)⁻¹ = (tG k * x * (tG k)⁻¹) * (tG k * y * (tG k)⁻¹) := by group
    rw [this]; exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    have : tG k * x⁻¹ * (tG k)⁻¹ = (tG k * x * (tG k)⁻¹)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ hx

theorem gen_comm (j n : ℕ) :
    tG k ^ n * aG k j * (tG k ^ n)⁻¹ * (aG k j)⁻¹ ∈ VG k (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : tG k ^ (n + 1) * aG k j * (tG k ^ (n + 1))⁻¹ * (aG k j)⁻¹ =
        (tG k * (tG k ^ n * aG k j * (tG k ^ n)⁻¹ * (aG k j)⁻¹) * (tG k)⁻¹) *
        ((tG k * aG k j * (tG k)⁻¹) * (aG k j)⁻¹) := by group
    rw [e, aG_act, aG_comm k j (j + 1), mul_inv_cancel_right]
    exact Subgroup.mul_mem _ (VG_conj k _ ih) (Subgroup.subset_closure ⟨j + 1, le_refl _, rfl⟩)

theorem VG_step (i : ℕ) {w : Grp (jordanRels k)} (hw : w ∈ VG k i) (n : ℕ) :
    tG k ^ n * w * (tG k ^ n)⁻¹ * w⁻¹ ∈ VG k (i + 1) := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact VG_mono k (by omega) (gen_comm k j n)
  | one => simp
  | mul x y hx' hy' hx hy =>
    have e : tG k ^ n * (x * y) * (tG k ^ n)⁻¹ * (x * y)⁻¹ =
        (tG k ^ n * x * (tG k ^ n)⁻¹ * x⁻¹) *
        (x * (tG k ^ n * y * (tG k ^ n)⁻¹ * y⁻¹) * x⁻¹) := by group
    have hc := VG_comm k (VG_mono k (Nat.zero_le i) hx') (VG_mono k (Nat.zero_le _) hy)
    rw [e, hc, mul_inv_cancel_right]
    exact Subgroup.mul_mem _ hx hy
  | inv x hx' hx =>
    have e : tG k ^ n * x⁻¹ * (tG k ^ n)⁻¹ * x⁻¹⁻¹ =
        x⁻¹ * (tG k ^ n * x * (tG k ^ n)⁻¹ * x⁻¹)⁻¹ * x := by group
    have hc := VG_comm k (Subgroup.inv_mem _ (VG_mono k (Nat.zero_le i) hx'))
      (Subgroup.inv_mem _ (VG_mono k (Nat.zero_le _) hx))
    rw [e, hc, inv_mul_cancel_right]
    exact Subgroup.inv_mem _ hx

theorem uw_mem (n j : ℕ) :
    PresentedGroup.mk ((jordanRels k : Finset _) : Set (FreeGroup (Fin (k + 2))))
      (uw k n j) ∈ VG k j := by
  induction j with
  | zero =>
    have h0 : PresentedGroup.mk ((jordanRels k : Finset _) : Set (FreeGroup (Fin (k + 2))))
        (FreeGroup.of (0 : Fin (k + 1)).succ) = aG k 0 := by
      rw [aG, dif_pos (Nat.succ_pos k)]; rfl
    simp only [uw, map_pow, h0]
    have hm : aG k 0 ∈ VG k 0 := Subgroup.subset_closure ⟨0, le_refl _, rfl⟩
    exact Subgroup.pow_mem _ hm _
  | succ j ih =>
    simp only [uw, map_mul, map_inv, map_pow]
    exact VG_step k j ih n

/-- The lower-bound words are trivial in the group. -/
theorem uw_trivial (n : ℕ) :
    PresentedGroup.mk ((jordanRels k : Finset _) : Set (FreeGroup (Fin (k + 2))))
      (uw k n (k + 1)) = 1 := by
  have hbot : VG k (k + 1) ≤ ⊥ := by
    rw [VG, Subgroup.closure_le]
    rintro g ⟨j, hj, rfl⟩
    simp [aG, show ¬ j < k + 1 by omega]
  exact Subgroup.mem_bot.1 (hbot (uw_mem k n (k + 1)))

/-- A word trivial in a presented group is a product of conjugates of relators. -/
theorem area_set_nonempty {m : ℕ} (rels : Finset (FreeGroup (Fin m))) (w : FreeGroup (Fin m))
    (hw : PresentedGroup.mk (rels : Set (FreeGroup (Fin m))) w = 1) :
    ∃ l : List (FreeGroup (Fin m) × FreeGroup (Fin m)),
      (∀ p ∈ l, p.2 ∈ rels ∨ p.2⁻¹ ∈ rels) ∧ w = (l.map fun p => p.1 * p.2 * p.1⁻¹).prod := by
  rw [PresentedGroup.mk_eq_one_iff, Subgroup.normalClosure] at hw
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨r, hr, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨g, rfl⟩ := isConj_iff.1 hc
    refine ⟨[(g, r)], ?_, by simp⟩
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact Or.inl (Finset.mem_coe.1 hr)
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l1, h1, rfl⟩ := hx
    obtain ⟨l2, h2, rfl⟩ := hy
    refine ⟨l1 ++ l2, ?_, by simp⟩
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h1 p hp
    · exact h2 p hp
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    refine ⟨(l.map fun p => (p.1, p.2⁻¹)).reverse, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_reverse, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simpa [or_comm] using hl q hq
    · rw [List.prod_inv_reverse]
      simp [List.map_reverse, Function.comp_def, mul_assoc]

theorem dehn_bdd {m : ℕ} (rels : Finset (FreeGroup (Fin m))) (n : ℕ) :
    BddAbove {a | ∃ w : FreeGroup (Fin m), w.norm ≤ n ∧
      PresentedGroup.mk (rels : Set (FreeGroup (Fin m))) w = 1 ∧ a = area rels w} := by
  apply Set.Finite.bddAbove
  have hfin : {w : FreeGroup (Fin m) | w.norm ≤ n}.Finite := by
    refine ((List.finite_length_le (Fin m × Bool) n).image FreeGroup.mk).subset ?_
    intro w hw
    exact ⟨w.toWord, hw, FreeGroup.mk_toWord⟩
  refine (hfin.image (area rels)).subset ?_
  rintro a ⟨w, hw, -, rfl⟩
  exact ⟨w, hw, rfl⟩

theorem jordanLower' : Preceq (fun n => n ^ (k + 2)) (dehn (jordanRels k)) := by
  refine ⟨4 ^ (k + 1), fun n => ?_⟩
  have hC : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hmem : area (jordanRels k) (uw k n (k + 1)) ∈ {a | ∃ w : FreeGroup (Fin (k + 2)),
      w.norm ≤ 4 ^ (k + 1) * n + 4 ^ (k + 1) ∧
      PresentedGroup.mk ((jordanRels k : Finset _) : Set (FreeGroup (Fin (k + 2)))) w = 1 ∧
      a = area (jordanRels k) w} := by
    rw [Set.mem_setOf_eq]
    exact ⟨uw k n (k + 1), (uw_norm k n (k + 1)).trans (Nat.le_add_right _ _), uw_trivial k n, rfl⟩
  have h1 : area (jordanRels k) (uw k n (k + 1)) ≤ dehn (jordanRels k) (4 ^ (k + 1) * n + 4 ^ (k + 1)) :=
    le_csSup (dehn_bdd _ _) hmem
  have h2 : n ^ (k + 2) ≤ area (jordanRels k) (uw k n (k + 1)) := by
    obtain ⟨l, hl, hw⟩ := area_set_nonempty _ _ (uw_trivial k n)
    unfold area
    refine le_csInf ⟨l.length, ?_⟩ ?_
    · exact ⟨l, rfl, hl, hw⟩
    rintro b ⟨l', rfl, hl', hw'⟩
    exact area_ge k n l' hl' hw'
  have h3 : dehn (jordanRels k) (4 ^ (k + 1) * n + 4 ^ (k + 1)) ≤
      4 ^ (k + 1) * dehn (jordanRels k) (4 ^ (k + 1) * n + 4 ^ (k + 1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  show n ^ (k + 2) ≤ _
  omega

end Lower

/-! ## Start on `jordanCoordinates`: the coordinate map `G_k → ℤ × Aff(ℤ[X]/(X^(k+1)))` -/

section Coords
variable (k : ℕ)

abbrev Rc : Type := Polynomial ℤ ⧸ Ideal.span {(X : ℤ[X]) ^ (k + 1)}

noncomputable abbrev xc : Rc k := Ideal.Quotient.mk _ X

theorem xc_pow : (xc k) ^ (k + 1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _

noncomputable def Uc : (Rc k)ˣ := (IsNilpotent.isUnit_one_add ⟨k + 1, xc_pow k⟩).unit

@[simp] theorem Uc_val : ((Uc k : (Rc k)ˣ) : Rc k) = 1 + xc k :=
  IsUnit.unit_spec _

/-- Model group: height in `Multiplicative ℤ`, abelian coordinates in the affine group. -/
abbrev Model : Type := Multiplicative ℤ × Aff (Rc k)

noncomputable def genc : Fin (k + 2) → Model k :=
  Fin.cases (Multiplicative.ofAdd 1, ⟨Uc k, 0⟩) (fun i => (1, ⟨1, xc k ^ (i : ℕ)⟩))

@[simp] theorem liftc_zero : FreeGroup.lift (genc k) (FreeGroup.of 0) =
    (Multiplicative.ofAdd 1, ⟨Uc k, 0⟩) := by
  rw [FreeGroup.lift_apply_of]; rfl

@[simp] theorem liftc_succ (i : Fin (k + 1)) : FreeGroup.lift (genc k) (FreeGroup.of i.succ) =
    (1, ⟨1, xc k ^ (i : ℕ)⟩) := by
  simp [FreeGroup.lift_apply_of, genc]

theorem genc_rels : ∀ r ∈ ((jordanRels k : Finset _) : Set (FreeGroup (Fin (k + 2)))),
    FreeGroup.lift (genc k) r = 1 := by
  intro r hr
  rw [Finset.mem_coe] at hr
  unfold jordanRels at hr
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hr
  rcases hr with ⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩
  · simp only [map_mul, map_inv, liftc_succ]
    refine Prod.ext ?_ (Aff.ext' ?_ ?_) <;> simp
  · by_cases h : (i : ℕ) < k
    · simp only [dif_pos h, map_mul, map_inv, liftc_zero, liftc_succ]
      refine Prod.ext ?_ (Aff.ext' ?_ ?_) <;> simp [pow_succ] <;> ring
    · have hi : (i : ℕ) = k := by omega
      simp only [dif_neg h, map_mul, map_inv, map_one, mul_one, liftc_zero, liftc_succ]
      refine Prod.ext ?_ (Aff.ext' ?_ ?_)
      · simp
      · simp
      · simp [hi]
        linear_combination xc_pow k

/-- The coordinate map. -/
noncomputable def coord : Grp (jordanRels k) →* Model k :=
  PresentedGroup.toGroup (genc_rels k)

@[simp] theorem coord_tG : coord k (tG k) = (Multiplicative.ofAdd 1, ⟨Uc k, 0⟩) := by
  exact PresentedGroup.toGroup.of (genc_rels k) (x := 0)

/-- `T⁻¹`-invariance of the abelian part (downward induction on the index). -/
theorem aG_conj_inv (d j : ℕ) (hd : k + 1 ≤ j + d) :
    (tG k)⁻¹ * aG k j * tG k ∈ VG k 0 := by
  induction d generalizing j with
  | zero =>
    have : aG k j = 1 := by simp [aG, show ¬ j < k + 1 by omega]
    simp [this]
  | succ d ih =>
    have h1 := ih (j + 1) (by omega)
    have e : (tG k)⁻¹ * aG k j * tG k =
        aG k j * ((tG k)⁻¹ * aG k (j + 1) * tG k)⁻¹ := by
      have h := aG_act k j
      calc (tG k)⁻¹ * aG k j * tG k
          = (tG k)⁻¹ * (aG k j * aG k (j + 1)) * tG k * ((tG k)⁻¹ * aG k (j + 1) * tG k)⁻¹ := by
            group
        _ = (tG k)⁻¹ * (tG k * aG k j * (tG k)⁻¹) * tG k *
              ((tG k)⁻¹ * aG k (j + 1) * tG k)⁻¹ := by rw [h]
        _ = aG k j * ((tG k)⁻¹ * aG k (j + 1) * tG k)⁻¹ := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨j, Nat.zero_le _, rfl⟩)
      (Subgroup.inv_mem _ h1)

theorem VG0_conj_inv {x : Grp (jordanRels k)} (hx : x ∈ VG k 0) :
    (tG k)⁻¹ * x * tG k ∈ VG k 0 := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, -, rfl⟩ := hx
    exact aG_conj_inv k (k + 1) j (by omega)
  | one => simp
  | mul x y _ _ hx hy =>
    have : (tG k)⁻¹ * (x * y) * tG k = ((tG k)⁻¹ * x * tG k) * ((tG k)⁻¹ * y * tG k) := by group
    rw [this]; exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    have : (tG k)⁻¹ * x⁻¹ * tG k = ((tG k)⁻¹ * x * tG k)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ hx

theorem VG0_conj_zpow (z : ℤ) {x : Grp (jordanRels k)} (hx : x ∈ VG k 0) :
    tG k ^ z * x * (tG k ^ z)⁻¹ ∈ VG k 0 := by
  induction z using Int.induction_on generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    have e : tG k ^ ((n : ℤ) + 1) * x * (tG k ^ ((n : ℤ) + 1))⁻¹ =
        tG k * (tG k ^ (n : ℤ) * x * (tG k ^ (n : ℤ))⁻¹) * (tG k)⁻¹ := by
      rw [zpow_add_one]; group
    rw [e]; exact VG_conj k 0 (ih hx)
  | pred n ih =>
    have e : tG k ^ (-(n : ℤ) - 1) * x * (tG k ^ (-(n : ℤ) - 1))⁻¹ =
        (tG k)⁻¹ * (tG k ^ (-(n : ℤ)) * x * (tG k ^ (-(n : ℤ)))⁻¹) * tG k := by
      rw [zpow_sub_one]; group
    rw [e]; exact VG0_conj_inv k (ih hx)

/-- Normal form, existence: every element is `t^h * w` with `w` in the abelian part. -/
theorem normal_form (g : Grp (jordanRels k)) : ∃ h : ℤ, ∃ w ∈ VG k 0, g = tG k ^ h * w := by
  induction g using PresentedGroup.induction_on with
  | H z =>
    induction z using FreeGroup.induction_on with
    | C1 => exact ⟨0, 1, Subgroup.one_mem _, by simp⟩
    | of x =>
      refine Fin.cases ?_ (fun i => ?_) x
      · exact ⟨1, 1, Subgroup.one_mem _, by simp [tG]⟩
      · refine ⟨0, aG k i, Subgroup.subset_closure ⟨i, Nat.zero_le _, rfl⟩, ?_⟩
        rw [zpow_zero, one_mul, aG, dif_pos i.isLt]
    | inv_of x hx =>
      obtain ⟨h, w, hw, e⟩ := hx
      refine ⟨-h, tG k ^ h * w⁻¹ * (tG k ^ h)⁻¹,
        VG0_conj_zpow k h (Subgroup.inv_mem _ hw), ?_⟩
      rw [map_inv, e]; group
    | mul x y hx hy =>
      obtain ⟨h, w, hw, e⟩ := hx
      obtain ⟨h', w', hw', e'⟩ := hy
      refine ⟨h + h', (tG k ^ (-h') * w * (tG k ^ (-h'))⁻¹) * w',
        Subgroup.mul_mem _ (VG0_conj_zpow k (-h') hw) hw', ?_⟩
      rw [map_mul, e, e']; group

/-! ### Faithfulness of the coordinate map -/

noncomputable def Fn (e : ℕ → ℤ) : ℕ → Grp (jordanRels k)
  | 0 => 1
  | m + 1 => Fn e m * aG k m ^ e m

theorem aG_mem (j : ℕ) : aG k j ∈ VG k 0 := Subgroup.subset_closure ⟨j, Nat.zero_le _, rfl⟩

theorem Fn_mem (e : ℕ → ℤ) (m : ℕ) : Fn k e m ∈ VG k 0 := by
  induction m with
  | zero => exact Subgroup.one_mem _
  | succ m ih => exact Subgroup.mul_mem _ ih (Subgroup.zpow_mem _ (aG_mem k m) _)

theorem Fn_add (e e' : ℕ → ℤ) (m : ℕ) : Fn k (e + e') m = Fn k e m * Fn k e' m := by
  induction m with
  | zero => simp [Fn]
  | succ m ih =>
    have hc := VG_comm k (Subgroup.zpow_mem _ (aG_mem k m) (e m)) (Fn_mem k e' m)
    simp only [Fn, ih, Pi.add_apply, zpow_add]
    simp only [mul_assoc]
    rw [← mul_assoc (Fn k e' m), ← hc]
    simp only [mul_assoc]

theorem Fn_zero_fun (m : ℕ) : Fn k (fun _ => 0) m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Fn, ih]

theorem Fn_congr (e : ℕ → ℤ) (m : ℕ) (h : ∀ j < m, e j = 0) : Fn k e m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Fn, ih (fun j hj => h j (by omega)), h m (by omega)]

theorem Fn_neg (e : ℕ → ℤ) (m : ℕ) : Fn k (-e) m = (Fn k e m)⁻¹ := by
  have h := Fn_add k (-e) e m
  rw [neg_add_cancel] at h
  have h0 : Fn k 0 m = 1 := Fn_zero_fun k m
  rw [h0] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem Fn_single (j m : ℕ) :
    Fn k (fun i => if i = j then 1 else 0) m = if j < m then aG k j else 1 := by
  induction m with
  | zero => simp [Fn]
  | succ m ih =>
    rw [Fn, ih]
    by_cases hmj : m = j
    · subst hmj; simp
    · have : (j < m + 1 ↔ j < m) := by omega
      simp [hmj, this]

theorem VG0_rep {w : Grp (jordanRels k)} (hw : w ∈ VG k 0) : ∃ e : ℕ → ℤ, w = Fn k e (k + 1) := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, -, rfl⟩ := hx
    by_cases hj : j < k + 1
    · exact ⟨fun i => if i = j then 1 else 0, by rw [Fn_single, if_pos hj]⟩
    · refine ⟨fun _ => 0, ?_⟩
      rw [Fn_zero_fun]; simp [aG, hj]
  | one => exact ⟨fun _ => 0, (Fn_zero_fun k _).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨e', rfl⟩ := hy
    exact ⟨e + e', (Fn_add k e e' _).symm⟩
  | inv x _ hx =>
    obtain ⟨e, rfl⟩ := hx
    exact ⟨-e, (Fn_neg k e _).symm⟩

lemma Aff.tr_zpow {R : Type} [CommRing R] (p : R) (z : ℤ) :
    (⟨1, p⟩ : Aff R) ^ z = ⟨1, (z : R) * p⟩ := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_coe, zpow_natCast, Aff.tr_pow]; simp
  | negSucc n =>
    rw [zpow_negSucc, Aff.tr_pow]
    refine Aff.ext' ?_ ?_ <;> simp [Int.negSucc_eq] <;> ring

theorem coord_aG (j : ℕ) : coord k (aG k j) = (1, ⟨1, xc k ^ j⟩) := by
  by_cases hj : j < k + 1
  · rw [aG, dif_pos hj]
    exact PresentedGroup.toGroup.of (genc_rels k) (x := (⟨j, hj⟩ : Fin (k + 1)).succ)
  · rw [aG, dif_neg hj, map_one, pow_eq_zero_of_le (by omega) (xc_pow k)]
    rfl

theorem coord_Fn (e : ℕ → ℤ) (m : ℕ) :
    coord k (Fn k e m) = (1, ⟨1, ∑ j ∈ Finset.range m, (e j : Rc k) * xc k ^ j⟩) := by
  induction m with
  | zero => simp [Fn]; rfl
  | succ m ih =>
    rw [Fn, map_mul, map_zpow, ih, coord_aG, Prod.pow_mk, one_zpow, Aff.tr_zpow,
      Finset.sum_range_succ]
    refine Prod.ext ?_ (Aff.ext' ?_ ?_) <;> simp

theorem coeffs_zero (e : ℕ → ℤ)
    (h : (∑ j ∈ Finset.range (k + 1), (e j : Rc k) * xc k ^ j) = 0) (j : ℕ) (hj : j < k + 1) :
    e j = 0 := by
  have hC : ∀ c : ℤ, Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 1)}) (C c) = (c : Rc k) :=
    fun c => eq_intCast ((Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 1)})).comp
      (C : ℤ →+* ℤ[X])) c
  have h' : Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 1)})
      (∑ i ∈ Finset.range (k + 1), C (e i) * X ^ i) = 0 := by
    simp only [map_sum, map_mul, map_pow, hC]; exact h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h'
  have := h' j hj
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hj] using this

/-- The coordinate map is faithful: `G_k` embeds in `ℤ × Aff(ℤ[X]/(X^(k+1)))`. -/
theorem coord_injective : Function.Injective (coord k) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨h, w, hw, rfl⟩ := normal_form k g
  obtain ⟨e, rfl⟩ := VG0_rep k hw
  rw [map_mul, map_zpow, coord_tG, coord_Fn] at hg
  have h0 : h = 0 := by
    have := congrArg (fun p => Multiplicative.toAdd p.1) hg
    simpa using this
  subst h0
  rw [zpow_zero, one_mul] at hg
  have hv := congrArg (fun p => p.2.v) hg
  simp only [Prod.snd_one, Aff.one_v] at hv
  rw [zpow_zero, one_mul]
  exact Fn_congr k e _ (coeffs_zero k e hv)

/-! ### Word-length API and short words for central powers -/

theorem wordNorm_spec {m : ℕ} (rels : Finset (FreeGroup (Fin m))) (g : Grp rels) :
    ∃ w : FreeGroup (Fin m), w.norm = wordNorm rels g ∧
      PresentedGroup.mk (rels : Set (FreeGroup (Fin m))) w = g := by
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ g
  have hne : {n | ∃ w : FreeGroup (Fin m), w.norm = n ∧
      PresentedGroup.mk (rels : Set (FreeGroup (Fin m))) w = g}.Nonempty := ⟨w.norm, w, rfl, hw⟩
  exact Nat.sInf_mem hne

theorem wordNorm_le_of {m : ℕ} (rels : Finset (FreeGroup (Fin m))) (w : FreeGroup (Fin m)) :
    wordNorm rels (PresentedGroup.mk (rels : Set (FreeGroup (Fin m))) w) ≤ w.norm := by
  unfold wordNorm
  apply Nat.sInf_le
  exact ⟨w, rfl, rfl⟩

theorem wordNorm_mul_le {m : ℕ} (rels : Finset (FreeGroup (Fin m))) (g h : Grp rels) :
    wordNorm rels (g * h) ≤ wordNorm rels g + wordNorm rels h := by
  obtain ⟨u, hu, rfl⟩ := wordNorm_spec rels g
  obtain ⟨v, hv, rfl⟩ := wordNorm_spec rels h
  rw [← hu, ← hv, ← map_mul]
  exact (wordNorm_le_of rels (u * v)).trans (FreeGroup.norm_mul_le u v)

theorem wordNorm_inv_le {m : ℕ} (rels : Finset (FreeGroup (Fin m))) (g : Grp rels) :
    wordNorm rels g⁻¹ ≤ wordNorm rels g := by
  obtain ⟨u, hu, rfl⟩ := wordNorm_spec rels g
  rw [← hu, ← map_inv]
  exact (wordNorm_le_of rels u⁻¹).trans (le_of_eq FreeGroup.norm_inv_eq)

theorem wordNorm_pow_le {m : ℕ} (rels : Finset (FreeGroup (Fin m))) (g : Grp rels) (n : ℕ) :
    wordNorm rels (g ^ n) ≤ n * wordNorm rels g := by
  induction n with
  | zero =>
    have := wordNorm_le_of rels 1
    simp only [map_one, FreeGroup.norm_one] at this
    simp [this]
  | succ n ih =>
    rw [pow_succ]
    have := wordNorm_mul_le rels (g ^ n) g
    nlinarith

theorem wordNorm_tG : wordNorm (jordanRels k) (tG k) ≤ 1 :=
  (wordNorm_le_of _ _).trans (le_of_eq (FreeGroup.norm_of _))

theorem wordNorm_aG (j : ℕ) : wordNorm (jordanRels k) (aG k j) ≤ 1 := by
  by_cases hj : j < k + 1
  · rw [aG, dif_pos hj]; exact (wordNorm_le_of _ _).trans (le_of_eq (FreeGroup.norm_of _))
  · rw [aG, dif_neg hj]
    have := wordNorm_le_of (jordanRels k) 1
    simp only [map_one, FreeGroup.norm_one] at this
    omega

/-- Iterated commutator with `t^R`. -/
noncomputable def itc (R : ℕ) (w : Grp (jordanRels k)) : ℕ → Grp (jordanRels k)
  | 0 => w
  | i + 1 => tG k ^ R * itc R w i * (tG k ^ R)⁻¹ * (itc R w i)⁻¹

theorem itc_norm (R : ℕ) (w : Grp (jordanRels k)) (i : ℕ) :
    wordNorm (jordanRels k) (itc k R w i) ≤ 4 ^ i * (wordNorm (jordanRels k) w + 2 * R) := by
  induction i with
  | zero => simp [itc]
  | succ i ih =>
    simp only [itc]
    set c := itc k R w i
    have hT : wordNorm (jordanRels k) (tG k ^ R) ≤ R := by
      have := wordNorm_pow_le (jordanRels k) (tG k) R
      have := wordNorm_tG k
      nlinarith
    have e1 := wordNorm_mul_le (jordanRels k) (tG k ^ R * c * (tG k ^ R)⁻¹) c⁻¹
    have e2 := wordNorm_mul_le (jordanRels k) (tG k ^ R * c) (tG k ^ R)⁻¹
    have e3 := wordNorm_mul_le (jordanRels k) (tG k ^ R) c
    have i1 := wordNorm_inv_le (jordanRels k) c
    have i2 := wordNorm_inv_le (jordanRels k) (tG k ^ R)
    have h4 : 4 ^ (i + 1) * (wordNorm (jordanRels k) w + 2 * R) =
        4 * (4 ^ i * (wordNorm (jordanRels k) w + 2 * R)) := by ring
    have h5 : R ≤ 4 ^ i * (wordNorm (jordanRels k) w + 2 * R) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
    omega

theorem coord_itc (R : ℕ) (w : Grp (jordanRels k)) (p : Rc k) (hw : coord k w = (1, ⟨1, p⟩))
    (i : ℕ) : coord k (itc k R w i) = (1, ⟨1, ((1 + xc k) ^ R - 1) ^ i * p⟩) := by
  induction i with
  | zero => simp [itc, hw]
  | succ i ih =>
    simp only [itc, map_mul, map_inv, map_pow, coord_tG, ih, Prod.pow_mk, Aff.diag_pow]
    refine Prod.ext ?_ (Aff.ext' ?_ ?_) <;> simp [Units.val_pow_eq_pow_val] <;> ring

theorem keyc (R i : ℕ) (hi : i ≤ k) :
    ((1 + xc k) ^ R - 1) ^ i * xc k ^ (k - i) = (R : Rc k) ^ i * xc k ^ k := by
  obtain ⟨d, hd⟩ := one_add_pow_expand (xc k) R
  have h1 : (1 + xc k) ^ R - 1 = xc k * (R + xc k * d) := by rw [hd]; ring
  obtain ⟨f, hf⟩ : (xc k * d) ∣ (R + xc k * d) ^ i - (R : Rc k) ^ i := by
    simpa using sub_dvd_pow_sub_pow ((R : Rc k) + xc k * d) (R : Rc k) i
  rw [sub_eq_iff_eq_add'] at hf
  have hk : xc k ^ k = xc k ^ i * xc k ^ (k - i) := by rw [← pow_add]; congr 1; omega
  have h0 : xc k ^ i * xc k ^ (k - i) * xc k = 0 := by
    rw [← pow_add, ← pow_succ, show i + (k - i) + 1 = k + 1 by omega]; exact xc_pow k
  rw [h1, mul_pow, hf, hk]
  linear_combination (d * f) * h0

theorem coord_aG_pow (j d : ℕ) : coord k (aG k j ^ d) = (1, ⟨1, (d : Rc k) * xc k ^ j⟩) := by
  rw [map_pow, coord_aG, Prod.pow_mk, one_pow, Aff.tr_pow]

/-- `[t^R, …, [t^R, a_(k-i)^d]]` (`i` times) is exactly `a_k^(d R^i)`. -/
theorem itc_eq (R d i : ℕ) (hi : i ≤ k) :
    itc k R (aG k (k - i) ^ d) i = aG k k ^ (d * R ^ i) := by
  apply coord_injective k
  rw [coord_itc k R _ _ (coord_aG_pow k (k - i) d) i, coord_aG_pow]
  have : ((1 + xc k) ^ R - 1) ^ i * ((d : Rc k) * xc k ^ (k - i)) =
      ((d * R ^ i : ℕ) : Rc k) * xc k ^ k := by
    rw [mul_left_comm, keyc k R i hi]; push_cast; ring
  rw [this]

/-- Short words for central powers in every `G_k`: `|a_k^m| ≤ 4^(i+2) R` for `m ≤ R^(i+1)`. -/
theorem central_short (R : ℕ) (hR : 1 ≤ R) (i : ℕ) (hi : i ≤ k) :
    ∀ m ≤ R ^ (i + 1), wordNorm (jordanRels k) (aG k k ^ m) ≤ 4 ^ (i + 2) * R := by
  induction i with
  | zero =>
    intro m hm
    have h1 := wordNorm_pow_le (jordanRels k) (aG k k) m
    have h2 := wordNorm_aG k k
    have h3 : 4 ^ (0 + 2) * R = 16 * R := by norm_num
    have h4 : m * wordNorm (jordanRels k) (aG k k) ≤ m * 1 := Nat.mul_le_mul_left _ h2
    simp only [zero_add, pow_one] at hm
    omega
  | succ i ih =>
    intro m hm
    have hP : 0 < R ^ (i + 1) := by positivity
    have hqr : R ^ (i + 1) * (m / R ^ (i + 1)) + m % R ^ (i + 1) = m := Nat.div_add_mod m _
    have hb : m / R ^ (i + 1) ≤ R := Nat.div_le_of_le_mul (by rw [← pow_succ]; exact hm)
    have hr : m % R ^ (i + 1) ≤ R ^ (i + 1) := (Nat.mod_lt _ hP).le
    set b := m / R ^ (i + 1)
    set r := m % R ^ (i + 1)
    have hsplit : aG k k ^ m = itc k R (aG k (k - (i + 1)) ^ b) (i + 1) * aG k k ^ r := by
      rw [itc_eq k R b (i + 1) hi, ← pow_add, ← hqr, mul_comm b]
    rw [hsplit]
    have e1 := wordNorm_mul_le (jordanRels k) (itc k R (aG k (k - (i + 1)) ^ b) (i + 1))
      (aG k k ^ r)
    have e2 := itc_norm k R (aG k (k - (i + 1)) ^ b) (i + 1)
    have e3 := wordNorm_pow_le (jordanRels k) (aG k (k - (i + 1))) b
    have e4 := wordNorm_aG k (k - (i + 1))
    have e5 := ih (by omega) r hr
    have e6 : wordNorm (jordanRels k) (aG k (k - (i + 1)) ^ b) ≤ R := by nlinarith
    have h4 : 4 ^ (i + 1 + 2) * R = 4 * (4 ^ (i + 2) * R) := by ring
    have h5 : 4 ^ (i + 1) * (wordNorm (jordanRels k) (aG k (k - (i + 1)) ^ b) + 2 * R) ≤
        4 ^ (i + 1) * (3 * R) := Nat.mul_le_mul_left _ (by omega)
    have h6 : 4 ^ (i + 2) * R = 4 * (4 ^ (i + 1) * R) := by ring
    have h7 : 4 ^ (i + 1) * (3 * R) = 3 * (4 ^ (i + 1) * R) := by ring
    omega

end Coords

/-! ## Upper bound `jordanUpper`: straight-line combing in the fiber -/

section Cost

variable {m : ℕ} {rels : Finset (FreeGroup (Fin m))}

/-- `u` is a product of at most `c` conjugates of signed relators. -/
abbrev Cst (rels : Finset (FreeGroup (Fin m))) (c : ℕ) (u : FreeGroup (Fin m)) : Prop :=
  ∃ l : List (FreeGroup (Fin m) × FreeGroup (Fin m)), l.length ≤ c ∧
    (∀ p ∈ l, p.2 ∈ rels ∨ p.2⁻¹ ∈ rels) ∧ u = (l.map fun p => p.1 * p.2 * p.1⁻¹).prod

theorem Cst_one (c : ℕ) : Cst rels c 1 := ⟨[], Nat.zero_le _, by simp, by simp⟩

theorem Cst_mono {c c' : ℕ} {u : FreeGroup (Fin m)} (h : Cst rels c u) (hc : c ≤ c') :
    Cst rels c' u := by
  obtain ⟨l, hl, hr, rfl⟩ := h
  exact ⟨l, hl.trans hc, hr, rfl⟩

theorem Cst_mul {c c' : ℕ} {u v : FreeGroup (Fin m)} (hu : Cst rels c u) (hv : Cst rels c' v) :
    Cst rels (c + c') (u * v) := by
  obtain ⟨l, hl, hr, rfl⟩ := hu
  obtain ⟨l', hl', hr', rfl⟩ := hv
  refine ⟨l ++ l', by simp; omega, ?_, by simp⟩
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact hr p hp
  · exact hr' p hp

theorem prod_conj_map (x : FreeGroup (Fin m)) (l : List (FreeGroup (Fin m) × FreeGroup (Fin m))) :
    x * (l.map fun p => p.1 * p.2 * p.1⁻¹).prod * x⁻¹ =
      ((l.map fun p => (x * p.1, p.2)).map fun p => p.1 * p.2 * p.1⁻¹).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih]; group

theorem Cst_conj {c : ℕ} {u : FreeGroup (Fin m)} (x : FreeGroup (Fin m)) (hu : Cst rels c u) :
    Cst rels c (x * u * x⁻¹) := by
  obtain ⟨l, hl, hr, rfl⟩ := hu
  refine ⟨l.map fun p => (x * p.1, p.2), by simpa using hl, ?_, prod_conj_map x l⟩
  intro p hp
  simp only [List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact hr q hq

theorem Cst_inv {c : ℕ} {u : FreeGroup (Fin m)} (hu : Cst rels c u) : Cst rels c u⁻¹ := by
  obtain ⟨l, hl, hr, rfl⟩ := hu
  refine ⟨(l.map fun p => (p.1, p.2⁻¹)).reverse, by simpa using hl, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_reverse, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simpa [or_comm] using hr q hq
  · rw [List.prod_inv_reverse]
    simp [List.map_reverse, Function.comp_def, mul_assoc]

theorem area_le_of_Cst {c : ℕ} {u : FreeGroup (Fin m)} (hu : Cst rels c u) : area rels u ≤ c := by
  obtain ⟨l, hl, hr, he⟩ := hu
  have h : area rels u ≤ l.length := Nat.sInf_le ⟨l, rfl, hr, he⟩
  exact h.trans hl

theorem Cst_area {u : FreeGroup (Fin m)}
    (hu : PresentedGroup.mk (rels : Set (FreeGroup (Fin m))) u = 1) :
    Cst rels (area rels u) u := by
  obtain ⟨l, hr, he⟩ := area_set_nonempty rels u hu
  have hne : {k | ∃ l : List (FreeGroup (Fin m) × FreeGroup (Fin m)), l.length = k ∧
      (∀ p ∈ l, p.2 ∈ rels ∨ p.2⁻¹ ∈ rels) ∧ u = (l.map fun p => p.1 * p.2 * p.1⁻¹).prod}.Nonempty :=
    ⟨l.length, l, rfl, hr, he⟩
  obtain ⟨l', hl', hr', he'⟩ := Nat.sInf_mem hne
  exact ⟨l', le_of_eq hl', hr', he'⟩

theorem Cst_cell {L : ℕ} {u : FreeGroup (Fin m)}
    (hu : PresentedGroup.mk (rels : Set (FreeGroup (Fin m))) u = 1) (hn : u.norm ≤ L) :
    Cst rels (dehn rels L) u :=
  Cst_mono (Cst_area hu) (le_csSup (dehn_bdd rels L) ⟨u, hn, hu, rfl⟩)

theorem Cst_null {c : ℕ} {u : FreeGroup (Fin m)} (hu : Cst rels c u) :
    PresentedGroup.mk (rels : Set (FreeGroup (Fin m))) u = 1 := by
  obtain ⟨l, -, hr, rfl⟩ := hu
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih (fun p hp => hr p (List.mem_cons_of_mem _ hp))]
    have ha : PresentedGroup.mk (rels : Set (FreeGroup (Fin m))) a.2 = 1 := by
      rcases hr a (by simp) with h | h
      · exact PresentedGroup.one_of_mem (Finset.mem_coe.2 h)
      · have := PresentedGroup.one_of_mem (rels := (rels : Set (FreeGroup (Fin m))))
          (Finset.mem_coe.2 h)
        rw [map_inv] at this; exact inv_eq_one.1 this
    simp [ha]

/-- Ordered product `f 0 * f 1 * ... * f (n-1)`. -/
def prodW (f : ℕ → FreeGroup (Fin m)) : ℕ → FreeGroup (Fin m)
  | 0 => 1
  | n + 1 => prodW f n * f n

theorem prodW_one (f : ℕ → FreeGroup (Fin m)) (h : ∀ i, f i = 1) (n : ℕ) : prodW f n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodW, ih, h, one_mul]

theorem prodW_conj (x : FreeGroup (Fin m)) (f : ℕ → FreeGroup (Fin m)) (n : ℕ) :
    prodW (fun i => x * f i * x⁻¹) n = x * prodW f n * x⁻¹ := by
  induction n with
  | zero => simp [prodW]
  | succ n ih => rw [prodW, prodW, ih]; group

/-- Ladder lemma: two paths whose cells are short null words differ by `N` cells. -/
theorem ladder (L : ℕ) (α β g : ℕ → FreeGroup (Fin m)) (N : ℕ)
    (hnull : ∀ i < N, PresentedGroup.mk (rels : Set (FreeGroup (Fin m)))
      (α i * g (i + 1) * (β i)⁻¹ * (g i)⁻¹) = 1)
    (hnorm : ∀ i < N, (α i * g (i + 1) * (β i)⁻¹ * (g i)⁻¹).norm ≤ L) :
    Cst rels (N * dehn rels L) (prodW α N * g N * (g 0 * prodW β N)⁻¹) := by
  induction N with
  | zero =>
    have e : prodW α 0 * g 0 * (g 0 * prodW β 0)⁻¹ = 1 := by simp [prodW]
    rw [e]; exact Cst_one _
  | succ N ih =>
    have h1 := ih (fun i hi => hnull i (by omega)) (fun i hi => hnorm i (by omega))
    have h2 := Cst_conj (prodW α N) (Cst_cell (hnull N (by omega)) (hnorm N (by omega)))
    have h3 := Cst_mul h2 h1
    have e : prodW α (N + 1) * g (N + 1) * (g 0 * prodW β (N + 1))⁻¹ =
        prodW α N * (α N * g (N + 1) * (β N)⁻¹ * (g N)⁻¹) * (prodW α N)⁻¹ *
          (prodW α N * g N * (g 0 * prodW β N)⁻¹) := by
      simp only [prodW]; group
    rw [e]; exact Cst_mono h3 (by rw [Nat.succ_mul]; omega)

theorem norm_cell4 (u v w z : FreeGroup (Fin m)) :
    (u * v * w⁻¹ * z⁻¹).norm ≤ u.norm + v.norm + w.norm + z.norm := by
  have h1 := FreeGroup.norm_mul_le (u * v * w⁻¹) z⁻¹
  have h2 := FreeGroup.norm_mul_le (u * v) w⁻¹
  have h3 := FreeGroup.norm_mul_le u v
  simp only [FreeGroup.norm_inv_eq] at h1 h2
  omega

theorem norm_conj3 (x u : FreeGroup (Fin m)) : (x * u * x⁻¹).norm ≤ u.norm + 2 * x.norm := by
  have h1 := FreeGroup.norm_mul_le (x * u) x⁻¹
  have h2 := FreeGroup.norm_mul_le x u
  simp only [FreeGroup.norm_inv_eq] at h1
  omega

end Cost

/-! ### Integer rounding -/

theorem ediv_close (N x y : ℤ) (hN : 0 < N) (h1 : x - y ≤ N) (h2 : y - x ≤ N) :
    x / N - y / N ≤ 2 ∧ y / N - x / N ≤ 2 := by
  have hx := Int.emod_add_mul_ediv x N
  have hy := Int.emod_add_mul_ediv y N
  have rx := Int.emod_nonneg x hN.ne'
  have ry := Int.emod_nonneg y hN.ne'
  have rx' := Int.emod_lt_of_pos x hN
  have ry' := Int.emod_lt_of_pos y hN
  constructor <;> nlinarith

theorem ediv_add_close (N x y : ℤ) (hN : 0 < N) :
    x / N + y / N - (x + y) / N ≤ 1 ∧ (x + y) / N - (x / N + y / N) ≤ 1 := by
  have hx := Int.emod_add_mul_ediv x N
  have hy := Int.emod_add_mul_ediv y N
  have hz := Int.emod_add_mul_ediv (x + y) N
  have rx := Int.emod_nonneg x hN.ne'
  have ry := Int.emod_nonneg y hN.ne'
  have rz := Int.emod_nonneg (x + y) hN.ne'
  have rx' := Int.emod_lt_of_pos x hN
  have ry' := Int.emod_lt_of_pos y hN
  have rz' := Int.emod_lt_of_pos (x + y) hN
  constructor <;> nlinarith

theorem natAbs_le_of_abs {x : ℤ} {D : ℕ} (h : |x| ≤ (D : ℤ)) : x.natAbs ≤ D := by
  rw [← Int.ofNat_le, Int.natCast_natAbs]; exact h

/-- Rounded straight line: `pr N e i = ⌊i e / N⌋` coordinatewise. -/
def pr (N : ℕ) (e : ℕ → ℤ) (i : ℕ) : ℕ → ℤ := fun j => ((i : ℤ) * e j) / (N : ℤ)

def st (N : ℕ) (e : ℕ → ℤ) (i : ℕ) : ℕ → ℤ := pr N e (i + 1) - pr N e i

/-- The matrix of `t`-conjugation on the fiber: `(A e)_j = e_j + e_(j-1)`. -/
def Amul (e : ℕ → ℤ) (j : ℕ) : ℤ := e j + if j = 0 then 0 else e (j - 1)

def Ainv (e : ℕ → ℤ) : ℕ → ℤ
  | 0 => e 0
  | j + 1 => e (j + 1) - Ainv e j

theorem Amul_Ainv (e : ℕ → ℤ) : Amul (Ainv e) = e := by
  funext j; cases j <;> simp [Amul, Ainv]

theorem pr_zero (N : ℕ) (e : ℕ → ℤ) : pr N e 0 = 0 := by funext j; simp [pr]

theorem pr_N (N : ℕ) (hN : 0 < N) (e : ℕ → ℤ) : pr N e N = e := by
  funext j; simp only [pr]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hN.ne')

theorem st_bd (N : ℕ) (hN : 0 < N) (e : ℕ → ℤ) (i j : ℕ) (h : |e j| ≤ N) : |st N e i j| ≤ 2 := by
  have h' := abs_le.mp h
  have hxy : (((i + 1 : ℕ) : ℤ) * e j) - ((i : ℤ) * e j) = e j := by push_cast; ring
  obtain ⟨a, b⟩ := ediv_close N (((i + 1 : ℕ) : ℤ) * e j) ((i : ℤ) * e j) (by exact_mod_cast hN)
    (by linarith) (by linarith)
  simp only [st, pr, Pi.sub_apply]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem agap_bd (N : ℕ) (hN : 0 < N) (e e' : ℕ → ℤ) (i j : ℕ) (hi : i ≤ N)
    (h : |e' j - e j| ≤ 1) : |pr N e' i j - pr N e i j| ≤ 2 := by
  have h' := abs_le.mp h
  have hi' : (i : ℤ) ≤ N := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := by positivity
  obtain ⟨a, b⟩ := ediv_close N ((i : ℤ) * e' j) ((i : ℤ) * e j) (by exact_mod_cast hN)
    (by nlinarith) (by nlinarith)
  simp only [pr]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tgap_bd (N : ℕ) (hN : 0 < N) (e : ℕ → ℤ) (i j : ℕ) :
    |Amul (pr N e i) j - pr N (Amul e) i j| ≤ 1 := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  by_cases hj : j = 0
  · subst hj; simp [Amul, pr]
  · obtain ⟨a, b⟩ := ediv_add_close N ((i : ℤ) * e j) ((i : ℤ) * e (j - 1)) hN'
    simp only [Amul, pr, hj, ↓reduceIte, mul_add]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Amul_bd (e : ℕ → ℤ) (D : ℤ) (j : ℕ) (h : ∀ i ≤ j, |e i| ≤ D) (hD : 0 ≤ D) :
    |Amul e j| ≤ 2 * D := by
  unfold Amul
  split_ifs with hj
  · have := h j le_rfl; simp; linarith
  · have h1 := h j le_rfl
    have h2 := h (j - 1) (by omega)
    calc |e j + e (j - 1)| ≤ |e j| + |e (j - 1)| := abs_add_le _ _
      _ ≤ 2 * D := by linarith

/-! ### Fiber words and the two strips -/

section Strips
variable (k : ℕ)

noncomputable abbrev mkJ : FreeGroup (Fin (k + 2)) →* Grp (jordanRels k) := PresentedGroup.mk _

noncomputable def aW (j : ℕ) : FreeGroup (Fin (k + 2)) :=
  if h : j < k + 1 then FreeGroup.of (⟨j, h⟩ : Fin (k + 1)).succ else 1

def tW : FreeGroup (Fin (k + 2)) := FreeGroup.of 0

theorem mk_aW (j : ℕ) : mkJ k (aW k j) = aG k j := by
  unfold aW aG; split_ifs <;> simp

theorem mk_tW : mkJ k (tW k) = tG k := rfl

noncomputable def FW (e : ℕ → ℤ) : ℕ → FreeGroup (Fin (k + 2))
  | 0 => 1
  | n + 1 => FW e n * aW k n ^ e n

theorem mk_FW (e : ℕ → ℤ) (n : ℕ) : mkJ k (FW k e n) = Fn k e n := by
  induction n with
  | zero => simp [FW, Fn]
  | succ n ih => rw [FW, Fn, map_mul, map_zpow, ih, mk_aW]

theorem FW_congr (e e' : ℕ → ℤ) (n : ℕ) (h : ∀ j < n, e j = e' j) : FW k e n = FW k e' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [FW]; rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem FW_zero (e : ℕ → ℤ) (n : ℕ) (h : ∀ j < n, e j = 0) : FW k e n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [FW, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem norm_aW_zpow (j : ℕ) (z : ℤ) : (aW k j ^ z).norm ≤ z.natAbs := by
  unfold aW
  split_ifs
  · cases z with
    | ofNat n => simp
    | negSucc n => rw [zpow_negSucc, FreeGroup.norm_inv_eq, FreeGroup.norm_of_pow]; simp
  · simp

theorem norm_FW (e : ℕ → ℤ) (n : ℕ) :
    (FW k e n).norm ≤ ∑ j ∈ Finset.range n, (e j).natAbs := by
  induction n with
  | zero => simp [FW]
  | succ n ih =>
    rw [FW, Finset.sum_range_succ]
    exact (FreeGroup.norm_mul_le _ _).trans (add_le_add ih (norm_aW_zpow k n (e n)))

theorem norm_FW_le (e : ℕ → ℤ) (D : ℕ) (h : ∀ j < k + 1, |e j| ≤ (D : ℤ)) :
    (FW k e (k + 1)).norm ≤ (k + 1) * D := by
  refine (norm_FW k e _).trans ?_
  calc ∑ j ∈ Finset.range (k + 1), (e j).natAbs ≤ ∑ j ∈ Finset.range (k + 1), D :=
        Finset.sum_le_sum (fun j hj => natAbs_le_of_abs (h j (Finset.mem_range.1 hj)))
    _ = (k + 1) * D := by simp

theorem Fn_cell (a b c d : ℕ → ℤ) (h : ∀ j < k + 1, a j + b j - c j - d j = 0) :
    Fn k a (k + 1) * Fn k b (k + 1) * (Fn k c (k + 1))⁻¹ * (Fn k d (k + 1))⁻¹ = 1 := by
  rw [← Fn_neg, ← Fn_neg, ← Fn_add, ← Fn_add, ← Fn_add]
  apply Fn_congr; intro j hj; have := h j hj
  simp only [Pi.add_apply, Pi.neg_apply]; linarith

theorem poly_A (e : ℕ → ℤ) :
    (∑ j ∈ Finset.range (k + 1), ((Amul e j : ℤ) : Rc k) * xc k ^ j) =
      (1 + xc k) * ∑ j ∈ Finset.range (k + 1), (e j : Rc k) * xc k ^ j := by
  have h1 : ∑ j ∈ Finset.range (k + 1), (((if j = 0 then 0 else e (j - 1)) : ℤ) : Rc k) * xc k ^ j
      = ∑ j ∈ Finset.range k, (e j : Rc k) * xc k ^ (j + 1) := by
    rw [Finset.sum_range_succ']; simp
  have h2 : ∑ j ∈ Finset.range (k + 1), (e j : Rc k) * xc k ^ (j + 1)
      = ∑ j ∈ Finset.range k, (e j : Rc k) * xc k ^ (j + 1) := by
    rw [Finset.sum_range_succ, xc_pow, mul_zero, add_zero]
  simp only [Amul, Int.cast_add, add_mul, Finset.sum_add_distrib, h1]
  rw [one_mul, Finset.mul_sum, ← h2]
  congr 1
  apply Finset.sum_congr rfl; intro j _; ring

theorem conj_Fn (e : ℕ → ℤ) : tG k * Fn k e (k + 1) * (tG k)⁻¹ = Fn k (Amul e) (k + 1) := by
  apply coord_injective k
  rw [map_mul, map_mul, map_inv, coord_Fn, coord_Fn, coord_tG, poly_A]
  refine Prod.ext ?_ (Aff.ext' ?_ ?_) <;> simp

/-- Straight-line combing word of a fiber vector, `N` steps. -/
noncomputable def gam (N : ℕ) (e : ℕ → ℤ) : FreeGroup (Fin (k + 2)) :=
  prodW (fun i => FW k (st N e i) (k + 1)) N

theorem mk_prodW_st (N : ℕ) (e : ℕ → ℤ) (M : ℕ) :
    mkJ k (prodW (fun i => FW k (st N e i) (k + 1)) M) = Fn k (pr N e M) (k + 1) := by
  induction M with
  | zero =>
    simp only [prodW, map_one]; rw [eq_comm]; apply Fn_congr; intro j _; simp [pr]
  | succ M ih =>
    rw [prodW, map_mul, ih, mk_FW, ← Fn_add]; congr 1; funext j; simp [st]

theorem mk_gam (N : ℕ) (hN : 0 < N) (e : ℕ → ℤ) : mkJ k (gam k N e) = Fn k e (k + 1) := by
  rw [gam, mk_prodW_st, pr_N N hN]

theorem gam_zero (N : ℕ) (e : ℕ → ℤ) (h : ∀ j < k + 1, e j = 0) : gam k N e = 1 := by
  unfold gam
  exact prodW_one _ (fun i => FW_zero k _ _ (fun j hj => by simp [st, pr, h j hj])) N

/-- Cell bound used for every strip. -/
def Lc : ℕ := 20 * (k + 1) + 20

theorem astrip (N : ℕ) (hN : 0 < N) (e e' : ℕ → ℤ)
    (he : ∀ j < k + 1, |e j| ≤ N) (he' : ∀ j < k + 1, |e' j| ≤ N)
    (hd : ∀ j < k + 1, |e' j - e j| ≤ 1) :
    Cst (jordanRels k) (N * dehn (jordanRels k) (Lc k))
      (gam k N e * FW k (e' - e) (k + 1) * (gam k N e')⁻¹) := by
  have hL := ladder (rels := jordanRels k) (Lc k) (fun i => FW k (st N e i) (k + 1))
    (fun i => FW k (st N e' i) (k + 1)) (fun i => FW k (pr N e' i - pr N e i) (k + 1)) N
    (fun i hi => by
      simp only [map_mul, map_inv]
      rw [mk_FW, mk_FW, mk_FW, mk_FW]
      apply Fn_cell; intro j _; simp only [st, Pi.sub_apply]; ring)
    (fun i hi => by
      refine (norm_cell4 _ _ _ _).trans ?_
      have b1 := norm_FW_le k (st N e i) 2 (fun j hj => by
        have := st_bd N hN e i j (he j hj); push_cast; linarith)
      have b2 := norm_FW_le k (pr N e' (i + 1) - pr N e (i + 1)) 2 (fun j hj => by
        have := agap_bd N hN e e' (i + 1) j (by omega) (hd j hj); push_cast; exact this)
      have b3 := norm_FW_le k (st N e' i) 2 (fun j hj => by
        have := st_bd N hN e' i j (he' j hj); push_cast; linarith)
      have b4 := norm_FW_le k (pr N e' i - pr N e i) 2 (fun j hj => by
        have := agap_bd N hN e e' i j (by omega) (hd j hj); push_cast; exact this)
      unfold Lc; nlinarith)
  rw [pr_zero, pr_zero, sub_zero, pr_N N hN, pr_N N hN] at hL
  rw [FW_zero k 0 (k + 1) (fun _ _ => rfl), one_mul] at hL
  exact hL

theorem tstrip (N : ℕ) (hN : 0 < N) (e : ℕ → ℤ)
    (he : ∀ j < k + 1, |e j| ≤ N) (hAe : ∀ j < k + 1, |Amul e j| ≤ N) :
    Cst (jordanRels k) (N * dehn (jordanRels k) (Lc k))
      (tW k * gam k N e * (tW k)⁻¹ * (gam k N (Amul e))⁻¹) := by
  have hL := ladder (rels := jordanRels k) (Lc k)
    (fun i => tW k * FW k (st N e i) (k + 1) * (tW k)⁻¹)
    (fun i => FW k (st N (Amul e) i) (k + 1))
    (fun i => FW k (pr N (Amul e) i - Amul (pr N e i)) (k + 1)) N
    (fun i hi => by
      simp only [map_mul, map_inv]
      simp only [mk_FW, mk_tW, conj_Fn]
      apply Fn_cell; intro j _
      simp only [st, Amul, Pi.sub_apply]
      split_ifs <;> ring)
    (fun i hi => by
      refine (norm_cell4 _ _ _ _).trans ?_
      have b0 := norm_conj3 (tW k) (FW k (st N e i) (k + 1))
      have ht : (tW k).norm = 1 := FreeGroup.norm_of _
      have b1 := norm_FW_le k (st N e i) 2 (fun j hj => by
        have := st_bd N hN e i j (he j hj); push_cast; linarith)
      have b2 := norm_FW_le k (pr N (Amul e) (i + 1) - Amul (pr N e (i + 1))) 2 (fun j hj => by
        have := tgap_bd N hN e (i + 1) j; rw [abs_sub_comm] at this
        simp only [Pi.sub_apply]; push_cast; linarith)
      have b3 := norm_FW_le k (st N (Amul e) i) 2 (fun j hj => by
        have := st_bd N hN (Amul e) i j (hAe j hj); push_cast; linarith)
      have b4 := norm_FW_le k (pr N (Amul e) i - Amul (pr N e i)) 2 (fun j hj => by
        have := tgap_bd N hN e i j; rw [abs_sub_comm] at this
        simp only [Pi.sub_apply]; push_cast; linarith)
      unfold Lc; nlinarith)
  have g0 : FW k (pr N (Amul e) 0 - Amul (pr N e 0)) (k + 1) = 1 :=
    FW_zero k _ _ (fun j _ => by simp [pr, Amul])
  have gN : FW k (pr N (Amul e) N - Amul (pr N e N)) (k + 1) = 1 :=
    FW_zero k _ _ (fun j _ => by rw [pr_N N hN, pr_N N hN]; simp)
  rw [prodW_conj, g0, gN, one_mul, mul_one] at hL
  exact hL

/-! ### Coordinates along the word, letter steps, telescoping -/

def dl (j : ℕ) (s : ℤ) : ℕ → ℤ := fun i => if i = j then s else 0

theorem Fn_dl (j m : ℕ) (s : ℤ) : Fn k (dl j s) m = if j < m then aG k j ^ s else 1 := by
  induction m with
  | zero => simp [Fn]
  | succ m ih =>
    rw [Fn, ih]
    by_cases hmj : m = j
    · subst hmj; simp [dl]
    · have : (j < m + 1 ↔ j < m) := by omega
      simp [dl, hmj, this]

theorem dl_bd (j i : ℕ) (b : Bool) : |dl j (if b then 1 else -1) i| ≤ 1 := by
  unfold dl; split_ifs <;> cases b <;> simp

/-- Exact height/fiber coordinates after one more letter. -/
def stepC (c : ℤ × (ℕ → ℤ)) (x : Fin (k + 2) × Bool) : ℤ × (ℕ → ℤ) :=
  if x.1 = 0 then (if x.2 then (c.1 + 1, Ainv c.2) else (c.1 - 1, Amul c.2))
  else (c.1, c.2 + dl (x.1.val - 1) (if x.2 then 1 else -1))

noncomputable def uC (N : ℕ) (c : ℤ × (ℕ → ℤ)) : FreeGroup (Fin (k + 2)) :=
  tW k ^ c.1 * gam k N c.2

theorem mk_letter (x : Fin (k + 2) × Bool) :
    FreeGroup.mk [x] = if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹ := by
  obtain ⟨a, b⟩ := x
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
  · rfl

theorem letter_step (N : ℕ) (hN : 0 < N) (c : ℤ × (ℕ → ℤ)) (x : Fin (k + 2) × Bool)
    (hc : ∀ j < k + 1, |c.2 j| ≤ N) (hc' : ∀ j < k + 1, |(stepC k c x).2 j| ≤ N) :
    Cst (jordanRels k) (N * dehn (jordanRels k) (Lc k) + dehn (jordanRels k) (Lc k))
      (uC k N c * FreeGroup.mk [x] * (uC k N (stepC k c x))⁻¹) := by
  obtain ⟨i, b⟩ := x
  rw [mk_letter]
  induction i using Fin.cases with
  | zero =>
    cases b with
    | true =>
      have hs : stepC k c (0, true) = (c.1 + 1, Ainv c.2) := by simp [stepC]
      rw [hs] at hc' ⊢
      have hT := tstrip k N hN (Ainv c.2) (fun j hj => hc' j hj)
        (fun j hj => by rw [Amul_Ainv]; exact hc j hj)
      rw [Amul_Ainv] at hT
      have e : uC k N c * (if (0, true).2 = true then FreeGroup.of ((0, true) : Fin (k + 2) × Bool).1
          else (FreeGroup.of ((0, true) : Fin (k + 2) × Bool).1)⁻¹) *
          (uC k N (c.1 + 1, Ainv c.2))⁻¹ =
          tW k ^ c.1 * (tW k * gam k N (Ainv c.2) * (tW k)⁻¹ * (gam k N c.2)⁻¹)⁻¹ *
            (tW k ^ c.1)⁻¹ := by
        simp only [uC, tW, ↓reduceIte]; group
      rw [e]; exact Cst_mono (Cst_conj _ (Cst_inv hT)) (by omega)
    | false =>
      have hs : stepC k c (0, false) = (c.1 - 1, Amul c.2) := by simp [stepC]
      rw [hs] at hc' ⊢
      have hT := tstrip k N hN c.2 hc hc'
      have e : uC k N c * (if (0, false).2 = true then FreeGroup.of ((0, false) : Fin (k + 2) × Bool).1
          else (FreeGroup.of ((0, false) : Fin (k + 2) × Bool).1)⁻¹) *
          (uC k N (c.1 - 1, Amul c.2))⁻¹ =
          tW k ^ (c.1 - 1) * (tW k * gam k N c.2 * (tW k)⁻¹ * (gam k N (Amul c.2))⁻¹) *
            (tW k ^ (c.1 - 1))⁻¹ := by
        simp only [uC, tW, Bool.false_eq_true, ↓reduceIte]; group
      rw [e]; exact Cst_mono (Cst_conj _ hT) (by omega)
  | succ j =>
    have hs : stepC k c (j.succ, b) = (c.1, c.2 + dl j (if b then 1 else -1)) := by
      simp [stepC, Fin.succ_ne_zero]
    rw [hs] at hc' ⊢
    set s : ℤ := if b then 1 else -1 with hsdef
    set y : FreeGroup (Fin (k + 2)) :=
      if (j.succ, b).2 = true then FreeGroup.of (j.succ, b).1 else (FreeGroup.of (j.succ, b).1)⁻¹
      with hy
    have hA := astrip k N hN c.2 (c.2 + dl j s) hc hc' (fun i hi => by
      rw [Pi.add_apply, add_sub_cancel_left]; exact dl_bd j i b)
    rw [add_sub_cancel_left] at hA
    have hcell : Cst (jordanRels k) (dehn (jordanRels k) (Lc k))
        (y * (FW k (dl j s) (k + 1))⁻¹) := by
      apply Cst_cell
      · rw [map_mul, map_inv, mk_FW, Fn_dl, if_pos j.isLt]
        have ha : aG k j = PresentedGroup.mk _ (FreeGroup.of j.succ) := by
          rw [aG, dif_pos j.isLt]
        rw [ha, hy, hsdef]
        cases b <;> simp
      · have h1 := FreeGroup.norm_mul_le y (FW k (dl j s) (k + 1))⁻¹
        have h2 : y.norm ≤ 1 := by rw [hy]; split_ifs <;> simp
        have h3 := norm_FW_le k (dl j s) 1 (fun i _ => by have := dl_bd j i b; push_cast; exact this)
        rw [FreeGroup.norm_inv_eq] at h1
        unfold Lc; nlinarith
    have e : uC k N c * y * (uC k N (c.1, c.2 + dl j s))⁻¹ =
        tW k ^ c.1 * (gam k N c.2 * (y * (FW k (dl j s) (k + 1))⁻¹) * (gam k N c.2)⁻¹ *
          (gam k N c.2 * FW k (dl j s) (k + 1) * (gam k N (c.2 + dl j s))⁻¹)) *
            (tW k ^ c.1)⁻¹ := by
      simp only [uC]; group
    rw [e]
    exact Cst_conj _ (Cst_mono (Cst_mul (Cst_conj (gam k N c.2) hcell) hA) (by omega))

/-! ### Polynomial bound on the coordinates of prefixes -/

def Bd (s : ℕ) (e : ℕ → ℤ) : Prop := ∀ j, |e j| ≤ ((s : ℤ) + 1) ^ (j + 1)

theorem pow_P1 (a : ℤ) (ha : 0 ≤ a) (j : ℕ) : a ^ (j + 1) + 1 ≤ (a + 1) ^ (j + 1) := by
  have h1 : a ^ j ≤ (a + 1) ^ j := pow_le_pow_left₀ ha (by linarith) j
  have h2 : 1 ≤ (a + 1) ^ j := one_le_pow₀ (by linarith)
  rw [pow_succ, pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 ha]

theorem pow_P2 (a : ℤ) (ha : 0 ≤ a) (j : ℕ) : a ^ (j + 2) + a ^ (j + 1) ≤ (a + 1) ^ (j + 2) := by
  have h1 : a ^ (j + 1) ≤ (a + 1) ^ (j + 1) := pow_le_pow_left₀ ha (by linarith) _
  have h0 : 0 ≤ a ^ (j + 1) := pow_nonneg ha _
  rw [show j + 2 = (j + 1) + 1 by ring, pow_succ, pow_succ (a + 1)]
  nlinarith

theorem Ainv_bd (a : ℤ) (ha : 0 ≤ a) (e : ℕ → ℤ) (h : ∀ j, |e j| ≤ a ^ (j + 1)) (j : ℕ) :
    |Ainv e j| ≤ (a + 1) ^ (j + 1) - 1 := by
  induction j with
  | zero => have := h 0; simp [Ainv] at this ⊢; linarith
  | succ j ih =>
    have h1 := h (j + 1)
    have h2 : a ^ (j + 1 + 1) ≤ a * (a + 1) ^ (j + 1) := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by linarith) _) ha
    have h3 : (a + 1) ^ (j + 1 + 1) = (a + 1) ^ (j + 1) * (a + 1) := pow_succ _ _
    calc |Ainv e (j + 1)| = |e (j + 1) - Ainv e j| := rfl
      _ ≤ |e (j + 1)| + |Ainv e j| := abs_sub _ _
      _ ≤ (a + 1) ^ (j + 1 + 1) - 1 := by nlinarith

theorem astep_bd (s : ℕ) (e : ℕ → ℤ) (h : Bd s e) (i : ℕ) (s' : ℤ) (hs' : |s'| ≤ 1) (j : ℕ) :
    |(e + dl i s') j| ≤ ((s : ℤ) + 1 + 1) ^ (j + 1) := by
  have ha : (0 : ℤ) ≤ (s : ℤ) + 1 := by positivity
  have h1 := h j
  have h2 : |dl i s' j| ≤ 1 := by unfold dl; split_ifs <;> simp [hs']
  have h3 := pow_P1 ((s : ℤ) + 1) ha j
  calc |(e + dl i s') j| ≤ |e j| + |dl i s' j| := abs_add_le _ _
    _ ≤ ((s : ℤ) + 1 + 1) ^ (j + 1) := by linarith

theorem Bd_step (s : ℕ) (c : ℤ × (ℕ → ℤ)) (x : Fin (k + 2) × Bool) (h : Bd s c.2) :
    Bd (s + 1) (stepC k c x).2 := by
  have ha : (0 : ℤ) ≤ (s : ℤ) + 1 := by positivity
  intro j
  push_cast
  unfold stepC
  split_ifs with h0 hb
  · have := Ainv_bd ((s : ℤ) + 1) ha c.2 h j
    dsimp only; linarith
  · dsimp only
    unfold Amul
    split_ifs with hj
    · subst hj; have := h 0; simp at this ⊢; linarith
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have h1 := h (j' + 1)
      have h2 := h j'
      have h3 := pow_P2 ((s : ℤ) + 1) ha j'
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      calc |c.2 (j' + 1) + c.2 j'| ≤ |c.2 (j' + 1)| + |c.2 j'| := abs_add_le _ _
        _ ≤ ((s : ℤ) + 1 + 1) ^ (j' + 1 + 1) := by
          rw [show j' + 1 + 1 = j' + 2 by ring]; linarith
  · exact astep_bd s c.2 h _ 1 (by norm_num) j
  · exact astep_bd s c.2 h _ (-1) (by norm_num) j

theorem Bd_le (s n : ℕ) (hs : s ≤ n) (e : ℕ → ℤ) (h : Bd s e) (j : ℕ) (hj : j < k + 1) :
    |e j| ≤ (((n + 1) ^ (k + 1) : ℕ) : ℤ) := by
  have hs' : (s : ℤ) + 1 ≤ (n : ℤ) + 1 := by exact_mod_cast Nat.add_le_add_right hs 1
  calc |e j| ≤ ((s : ℤ) + 1) ^ (j + 1) := h j
    _ ≤ ((n : ℤ) + 1) ^ (j + 1) := pow_le_pow_left₀ (by positivity) hs' _
    _ ≤ ((n : ℤ) + 1) ^ (k + 1) := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℤ) ≤ n)])
          (by omega)
    _ = (((n + 1) ^ (k + 1) : ℕ) : ℤ) := by push_cast; ring

theorem tele (n N : ℕ) (hN : N = (n + 1) ^ (k + 1)) (l : List (Fin (k + 2) × Bool)) :
    ∀ (s : ℕ) (c : ℤ × (ℕ → ℤ)), Bd s c.2 → s + l.length ≤ n →
      Cst (jordanRels k)
        (l.length * (N * dehn (jordanRels k) (Lc k) + dehn (jordanRels k) (Lc k)))
        (uC k N c * FreeGroup.mk l * (uC k N (l.foldl (stepC k) c))⁻¹) := by
  induction l with
  | nil =>
    intro s c _ _
    have h : FreeGroup.mk ([] : List (Fin (k + 2) × Bool)) = 1 := rfl
    rw [List.foldl_nil, h, mul_one, mul_inv_cancel, List.length_nil, zero_mul]
    exact Cst_one 0
  | cons x l ih =>
    intro s c hc hs
    have hNpos : 0 < N := by rw [hN]; positivity
    simp only [List.length_cons] at hs
    have h1 := letter_step k N hNpos c x
      (fun j hj => by rw [hN]; exact Bd_le k s n (by omega) c.2 hc j hj)
      (fun j hj => by rw [hN]; exact Bd_le k (s + 1) n (by omega) _ (Bd_step k s c x hc) j hj)
    have h2 := ih (s + 1) (stepC k c x) (Bd_step k s c x hc) (by omega)
    have e : uC k N c * FreeGroup.mk (x :: l) * (uC k N ((x :: l).foldl (stepC k) c))⁻¹ =
        (uC k N c * FreeGroup.mk [x] * (uC k N (stepC k c x))⁻¹) *
        (uC k N (stepC k c x) * FreeGroup.mk l *
          (uC k N (l.foldl (stepC k) (stepC k c x)))⁻¹) := by
      rw [List.foldl_cons, show x :: l = [x] ++ l from rfl, ← FreeGroup.mul_mk]; group
    rw [e]
    refine Cst_mono (Cst_mul h1 h2) (le_of_eq ?_)
    simp only [List.length_cons]; ring

theorem uC_end (N : ℕ) (hN : 0 < N) (c : ℤ × (ℕ → ℤ)) (h : mkJ k (uC k N c) = 1) :
    uC k N c = 1 := by
  have h' := congrArg (coord k) h
  simp only [uC, map_mul, map_zpow, mk_tW, mk_gam k N hN, coord_tG, coord_Fn, map_one] at h'
  have h1 : c.1 = 0 := by
    have := congrArg (fun p => Multiplicative.toAdd p.1) h'
    simpa using this
  rw [h1, zpow_zero, one_mul] at h'
  have hv := congrArg (fun p => p.2.v) h'
  simp only [Prod.snd_one, Aff.one_v] at hv
  rw [uC, h1, zpow_zero, one_mul]
  exact gam_zero k N c.2 (coeffs_zero k c.2 hv)

theorem jordanUpper' : Preceq (dehn (jordanRels k)) (fun n => n ^ (k + 2)) := by
  set D := dehn (jordanRels k) (Lc k) with hD
  refine ⟨2 * D + 2, fun n => ?_⟩
  set N := (n + 1) ^ (k + 1) with hN
  have hNpos : 0 < N := by positivity
  have hbound : ∀ w : FreeGroup (Fin (k + 2)), w.norm ≤ n → mkJ k w = 1 →
      area (jordanRels k) w ≤ n * (N * D + D) := by
    intro w hw h1
    have hT := tele k n N hN w.toWord 0 (0, 0) (fun j => by simp)
      (by simpa [FreeGroup.norm] using hw)
    rw [FreeGroup.mk_toWord] at hT
    have hu0 : uC k N (0, 0) = 1 := by
      rw [uC, zpow_zero, one_mul]; exact gam_zero k N _ (fun _ _ => rfl)
    rw [hu0, one_mul] at hT
    have hnull := Cst_null hT
    rw [map_mul, map_inv, h1, one_mul, inv_eq_one] at hnull
    rw [uC_end k N hNpos _ hnull, inv_one, mul_one] at hT
    refine (area_le_of_Cst hT).trans ?_
    exact Nat.mul_le_mul (by simpa [FreeGroup.norm] using hw) le_rfl
  have hS : dehn (jordanRels k) n ≤ n * (N * D + D) := by
    unfold dehn
    refine csSup_le ?_ ?_
    · exact ⟨area (jordanRels k) 1, (1 : FreeGroup (Fin (k + 2))), by simp, map_one _, rfl⟩
    rintro a ⟨w, hw, h1, rfl⟩
    exact hbound w hw h1
  have hM : 1 ≤ N := hNpos
  have hpow : (n + 1) ^ (k + 2) = (n + 1) * N := by rw [hN, pow_succ]; ring
  have h1 : n * (N * D + D) ≤ 2 * D * (n + 1) ^ (k + 2) := by
    rw [hpow]
    have := Nat.mul_le_mul_left (n * D) hM
    nlinarith
  have hC : n + 1 ≤ (2 * D + 2) * n + (2 * D + 2) := by nlinarith
  have h2 : (n + 1) ^ (k + 2) ≤ ((2 * D + 2) * n + (2 * D + 2)) ^ (k + 2) :=
    Nat.pow_le_pow_left hC _
  show dehn (jordanRels k) n ≤
    (2 * D + 2) * ((2 * D + 2) * n + (2 * D + 2)) ^ (k + 2) + (2 * D + 2) * n + (2 * D + 2)
  have h3 : 2 * D * (n + 1) ^ (k + 2) ≤
      (2 * D + 2) * ((2 * D + 2) * n + (2 * D + 2)) ^ (k + 2) :=
    Nat.mul_le_mul (by omega) h2
  omega



end Strips

/-! ## Cone pseudo-distance by ultralimits (start on the cone glue of `jordanCoordinates`) -/

open Topology

section Cone
variable {m : ℕ} {rels : Finset (FreeGroup (Fin m))} {U : Ultrafilter ℕ} {s : ℕ → ℝ}

theorem wordDist_comm (a b : Grp rels) : wordDist rels a b = wordDist rels b a := by
  unfold wordDist
  have h1 := wordNorm_inv_le rels (a⁻¹ * b)
  have h2 := wordNorm_inv_le rels (b⁻¹ * a)
  rw [mul_inv_rev, inv_inv] at h1 h2
  omega

theorem wordDist_triangle (a b c : Grp rels) :
    wordDist rels a c ≤ wordDist rels a b + wordDist rels b c := by
  unfold wordDist
  have := wordNorm_mul_le rels (a⁻¹ * b) (b⁻¹ * c)
  rwa [show a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by group] at this

theorem wordDist_self (a : Grp rels) : wordDist rels a a = 0 := by
  unfold wordDist
  have := wordNorm_le_of rels 1
  rw [inv_mul_cancel]
  simp only [map_one, FreeGroup.norm_one] at this
  omega

/-- The scaled distance sequence. -/
noncomputable def ratio (x y : ConePt rels U s) (n : ℕ) : ℝ :=
  (wordDist rels (x.seq n) (y.seq n) : ℝ) / s n

theorem ratio_bdd (hs : ∀ n, 0 < s n) (x y : ConePt rels U s) :
    ∃ C : ℝ, ∀ᶠ n in (U : Filter ℕ), ratio x y n ∈ Set.Icc 0 C := by
  obtain ⟨Cx, hx⟩ := x.bdd
  obtain ⟨Cy, hy⟩ := y.bdd
  refine ⟨Cx + Cy, ?_⟩
  filter_upwards [hx, hy] with n hxn hyn
  have t1 := wordDist_triangle (x.seq n) 1 (y.seq n)
  have t2 := wordDist_comm (rels := rels) (x.seq n) 1
  have t1' : (wordDist rels (x.seq n) (y.seq n) : ℝ) ≤
      wordDist rels 1 (x.seq n) + wordDist rels 1 (y.seq n) := by
    rw [← t2]; exact_mod_cast t1
  refine ⟨div_nonneg (by positivity) (hs n).le, ?_⟩
  unfold ratio
  rw [div_le_iff₀ (hs n)]
  linarith

theorem ratio_lim (hs : ∀ n, 0 < s n) (x y : ConePt rels U s) :
    ∃ D : ℝ, Tendsto (ratio x y) (U : Filter ℕ) (𝓝 D) := by
  obtain ⟨C, hC⟩ := ratio_bdd hs x y
  have hle : ((U.map (ratio x y) : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 C) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff]; exact hC
  obtain ⟨D, -, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).ultrafilter_le_nhds _ hle
  refine ⟨D, ?_⟩
  rw [Filter.Tendsto, ← Ultrafilter.coe_map]; exact hD

/-- The cone pseudo-distance `D(x,y) = lim_U dist(x n, y n) / s n`. -/
noncomputable def coneDist (hs : ∀ n, 0 < s n) (x y : ConePt rels U s) : ℝ :=
  Classical.choose (ratio_lim hs x y)

theorem coneDist_spec (hs : ∀ n, 0 < s n) (x y : ConePt rels U s) :
    Tendsto (ratio x y) (U : Filter ℕ) (𝓝 (coneDist hs x y)) :=
  Classical.choose_spec (ratio_lim hs x y)

theorem mem_coneBall_iff (hs : ∀ n, 0 < s n) (x y : ConePt rels U s) (r : ℝ) :
    y ∈ coneBall x r ↔ coneDist hs x y < r := by
  have hT := coneDist_spec hs x y
  constructor
  · rintro ⟨r', hr', hev⟩
    have : coneDist hs x y ≤ r' := by
      apply le_of_tendsto hT
      filter_upwards [hev] with n hn
      unfold ratio
      rw [div_le_iff₀ (hs n)]; exact hn
    linarith
  · intro h
    refine ⟨(coneDist hs x y + r) / 2, by linarith, ?_⟩
    have hev := hT.eventually (gt_mem_nhds
      (show coneDist hs x y < (coneDist hs x y + r) / 2 by linarith))
    filter_upwards [hev] with n hn
    unfold ratio at hn
    rw [div_lt_iff₀ (hs n)] at hn; exact hn.le

theorem coneDist_self (hs : ∀ n, 0 < s n) (x : ConePt rels U s) : coneDist hs x x = 0 := by
  have h0 : ratio x x = fun _ => 0 := by
    funext n; simp [ratio, wordDist_self]
  have := coneDist_spec hs x x
  rw [h0] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

theorem coneDist_comm (hs : ∀ n, 0 < s n) (x y : ConePt rels U s) :
    coneDist hs x y = coneDist hs y x := by
  have h := coneDist_spec hs y x
  have e : ratio y x = ratio x y := by funext n; simp [ratio, wordDist_comm]
  rw [e] at h
  exact tendsto_nhds_unique (coneDist_spec hs x y) h

theorem coneDist_triangle (hs : ∀ n, 0 < s n) (x y z : ConePt rels U s) :
    coneDist hs x z ≤ coneDist hs x y + coneDist hs y z := by
  refine le_of_tendsto_of_tendsto' (coneDist_spec hs x z)
    ((coneDist_spec hs x y).add (coneDist_spec hs y z)) (fun n => ?_)
  unfold ratio
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (hs n).le
  exact_mod_cast wordDist_triangle (x.seq n) (y.seq n) (z.seq n)

/-- The cone pseudometric (a structure, not an instance: the statement's topology is primary). -/
noncomputable def conePM (hs : ∀ n, 0 < s n) : PseudoMetricSpace (ConePt rels U s) where
  dist := coneDist hs
  dist_self := coneDist_self hs
  dist_comm := coneDist_comm hs
  dist_triangle := coneDist_triangle hs

theorem coneBall_eq_ball (hs : ∀ n, 0 < s n) (x : ConePt rels U s) (r : ℝ) :
    coneBall x r = @Metric.ball _ (conePM hs) x r := by
  ext y
  rw [mem_coneBall_iff hs, @Metric.mem_ball _ (conePM hs)]
  show _ ↔ coneDist hs y x < r
  rw [coneDist_comm]

/-- The statement's topology on cone points is the pseudometric topology of `coneDist`. -/
theorem cone_topology_eq (hs : ∀ n, 0 < s n) :
    (inferInstance : TopologicalSpace (ConePt rels U s)) =
      @UniformSpace.toTopologicalSpace _ (conePM hs).toUniformSpace := by
  apply le_antisymm
  · intro V hV
    rw [@Metric.isOpen_iff _ (conePM hs)] at hV
    rw [@isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := hV x hx
    refine ⟨coneBall x ε, ?_, ?_, ?_⟩
    · rw [coneBall_eq_ball hs]; exact hball
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, ε, rfl⟩
    · rw [mem_coneBall_iff hs, coneDist_self]; exact hε
  · apply le_generateFrom
    rintro B ⟨x, r, rfl⟩
    rw [coneBall_eq_ball hs]
    exact @Metric.isOpen_ball _ (conePM hs) x r

end Cone

/-! ## Coordinates of the asymptotic cone (`jordanCoordinates`) -/

section Box
variable (k : ℕ)

/-- Coefficient `l` of an element of `Rc k` (meaningful for `l ≤ k`). -/
noncomputable def cf (l : ℕ) (p : Rc k) : ℤ :=
  (Ideal.Quotient.mk_surjective (I := Ideal.span {(X : ℤ[X]) ^ (k + 1)}) p).choose.coeff l

theorem cf_mk (l : ℕ) (hl : l ≤ k) (q : ℤ[X]) :
    cf k l (Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 1)}) q) = q.coeff l := by
  unfold cf
  have h := (Ideal.Quotient.mk_surjective (I := Ideal.span {(X : ℤ[X]) ^ (k + 1)})
    (Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 1)}) q)).choose_spec
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  have := (Polynomial.X_pow_dvd_iff.1 h) l (by omega)
  rw [Polynomial.coeff_sub, sub_eq_zero] at this
  exact this

theorem cf_add (l : ℕ) (hl : l ≤ k) (p q : Rc k) : cf k l (p + q) = cf k l p + cf k l q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_add, cf_mk k l hl, cf_mk k l hl, cf_mk k l hl, Polynomial.coeff_add]

theorem cf_neg (l : ℕ) (hl : l ≤ k) (p : Rc k) : cf k l (-p) = -cf k l p := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [← map_neg, cf_mk k l hl, cf_mk k l hl, Polynomial.coeff_neg]

theorem cf_sub (l : ℕ) (hl : l ≤ k) (p q : Rc k) : cf k l (p - q) = cf k l p - cf k l q := by
  rw [sub_eq_add_neg, cf_add k l hl, cf_neg k l hl, ← sub_eq_add_neg]

theorem cf_zero (l : ℕ) (hl : l ≤ k) : cf k l 0 = 0 := by
  have := cf_add k l hl 0 0
  rw [add_zero] at this; linarith

theorem cf_xmul (l : ℕ) (hl : l ≤ k) (p : Rc k) :
    cf k l (xc k * p) = if l = 0 then 0 else cf k (l - 1) p := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [xc, ← map_mul, cf_mk k l hl]
  rcases l with _ | l
  · simp
  · rw [Polynomial.coeff_X_mul, if_neg (by omega), show l + 1 - 1 = l by omega, cf_mk k l (by omega)]

theorem cf_ixpow (l : ℕ) (hl : l ≤ k) (c : ℤ) (j : ℕ) :
    cf k l ((c : Rc k) * xc k ^ j) = if l = j then c else 0 := by
  have hC : ∀ c : ℤ, Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 1)}) (C c) = (c : Rc k) :=
    fun c => eq_intCast ((Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]) ^ (k + 1)})).comp
      (C : ℤ →+* ℤ[X])) c
  rw [← hC, xc, ← map_pow, ← map_mul, cf_mk k l hl, Polynomial.coeff_C_mul_X_pow]

theorem cf_xpow (l : ℕ) (hl : l ≤ k) (j : ℕ) :
    cf k l (xc k ^ j) = if l = j then 1 else 0 := by
  have := cf_ixpow k l hl 1 j
  rwa [Int.cast_one, one_mul] at this

theorem cf_xpow_mul (m : ℕ) (q : Rc k) (l : ℕ) (hl : l ≤ k) (hlm : l < m) :
    cf k l (xc k ^ m * q) = 0 := by
  induction m generalizing l with
  | zero => omega
  | succ m ih =>
    have e : xc k ^ (m + 1) * q = xc k * (xc k ^ m * q) := by ring
    rw [e, cf_xmul k l hl]
    split_ifs with h0
    · rfl
    · exact ih (l - 1) (by omega) (by omega)

theorem cf_ext (p q : Rc k) (h : ∀ l ≤ k, cf k l p = cf k l q) : p = q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  have := h d (by omega)
  rw [cf_mk k d (by omega), cf_mk k d (by omega)] at this
  rw [Polynomial.coeff_sub, this, sub_self]

theorem cf_sum (e : ℕ → ℤ) (m l : ℕ) (hl : l ≤ k) :
    cf k l (∑ j ∈ Finset.range m, (e j : Rc k) * xc k ^ j) = if l < m then e l else 0 := by
  induction m with
  | zero => simp [cf_zero k l hl]
  | succ m ih =>
    rw [Finset.sum_range_succ, cf_add k l hl, ih, cf_ixpow k l hl]
    by_cases h1 : l < m
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega), add_zero]
    · by_cases h2 : l = m
      · rw [if_neg h1, if_pos h2, if_pos (by omega), zero_add, h2]
      · rw [if_neg h1, if_neg h2, if_neg (by omega), add_zero]

/-! ### Weighted coefficient bounds and the action of `U = 1 + x` -/

def CB (p : Rc k) (b a : ℝ) : Prop := ∀ l ≤ k, |(cf k l p : ℝ)| ≤ b * a ^ l

theorem CB_b_nonneg {p : Rc k} {b a : ℝ} (h : CB k p b a) : 0 ≤ b := by
  have := h 0 (Nat.zero_le _)
  simp only [pow_zero, mul_one] at this
  exact (abs_nonneg _).trans this

theorem CB_mono {p : Rc k} {b a b' a' : ℝ} (h : CB k p b a) (ha : 0 ≤ a) (hb : b ≤ b')
    (ha' : a ≤ a') : CB k p b' a' := by
  intro l hl
  have hb0 := CB_b_nonneg k h
  have h1 : a ^ l ≤ a' ^ l := pow_le_pow_left₀ ha ha' l
  have h2 : 0 ≤ a ^ l := pow_nonneg ha l
  calc |(cf k l p : ℝ)| ≤ b * a ^ l := h l hl
    _ ≤ b' * a' ^ l := mul_le_mul hb h1 h2 (hb0.trans hb)

theorem pow_Q1 (a : ℝ) (ha : 0 ≤ a) (l : ℕ) : a ^ (l + 1) + a ^ l ≤ (a + 1) ^ (l + 1) := by
  have h1 : a ^ l ≤ (a + 1) ^ l := pow_le_pow_left₀ ha (by linarith) l
  rw [pow_succ, pow_succ]
  nlinarith [pow_nonneg ha l]

theorem pow_Q2 (a : ℝ) (ha : 0 ≤ a) (l : ℕ) : a ^ (l + 1) + (a + 1) ^ l ≤ (a + 1) ^ (l + 1) := by
  have h1 : a ^ l ≤ (a + 1) ^ l := pow_le_pow_left₀ ha (by linarith) l
  rw [pow_succ, pow_succ]
  nlinarith [pow_nonneg ha l]

theorem cf_U (l : ℕ) (hl : l ≤ k) (p : Rc k) :
    cf k l ((1 + xc k) * p) = cf k l p + if l = 0 then 0 else cf k (l - 1) p := by
  rw [add_mul, one_mul, cf_add k l hl, cf_xmul k l hl]

theorem CB_U {p : Rc k} {b a : ℝ} (ha : 0 ≤ a) (h : CB k p b a) :
    CB k ((1 + xc k) * p) b (a + 1) := by
  have hb := CB_b_nonneg k h
  intro l hl
  rw [cf_U k l hl]
  rcases l with _ | l
  · simpa using h 0 (Nat.zero_le _)
  · rw [if_neg (by omega), show l + 1 - 1 = l by omega]
    have h1 := h (l + 1) hl
    have h2 := h l (by omega)
    have h3 := pow_Q1 a ha l
    push_cast
    calc |(cf k (l + 1) p : ℝ) + cf k l p| ≤ |(cf k (l + 1) p : ℝ)| + |(cf k l p : ℝ)| :=
          abs_add_le _ _
      _ ≤ b * a ^ (l + 1) + b * a ^ l := add_le_add h1 h2
      _ ≤ b * (a + 1) ^ (l + 1) := by nlinarith

theorem CB_Uinv {p : Rc k} {b a : ℝ} (ha : 0 ≤ a) (h : CB k p b a) :
    CB k (((Uc k)⁻¹ : (Rc k)ˣ) * p) b (a + 1) := by
  have hb := CB_b_nonneg k h
  set q := (((Uc k)⁻¹ : (Rc k)ˣ) : Rc k) * p with hq
  have hpq : p = (1 + xc k) * q := by
    rw [hq, ← Uc_val, ← mul_assoc, Units.mul_inv, one_mul]
  intro l hl
  induction l with
  | zero =>
    have := cf_U k 0 hl q
    rw [if_pos rfl, add_zero, ← hpq] at this
    rw [← this]; simpa using h 0 hl
  | succ l ih =>
    have e := cf_U k (l + 1) hl q
    rw [if_neg (by omega), show l + 1 - 1 = l by omega, ← hpq] at e
    have h1 := h (l + 1) hl
    have h2 := ih (by omega)
    have h3 := pow_Q2 a ha l
    have e' : (cf k (l + 1) q : ℝ) = cf k (l + 1) p - cf k l q := by
      rw [e]; push_cast; ring
    rw [e']
    calc |(cf k (l + 1) p : ℝ) - cf k l q| ≤ |(cf k (l + 1) p : ℝ)| + |(cf k l q : ℝ)| :=
          abs_sub _ _
      _ ≤ b * a ^ (l + 1) + b * (a + 1) ^ l := add_le_add h1 h2
      _ ≤ b * (a + 1) ^ (l + 1) := by nlinarith

theorem CB_Upow_nat {p : Rc k} {b a : ℝ} (ha : 0 ≤ a) (h : CB k p b a) (n : ℕ) :
    CB k (((Uc k ^ (n : ℤ) : (Rc k)ˣ) : Rc k) * p) b (a + n) ∧
      CB k (((Uc k ^ (-(n : ℤ)) : (Rc k)ˣ) : Rc k) * p) b (a + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have han : 0 ≤ a + n := by positivity
    constructor
    · have := CB_U k han ih.1
      rw [← Uc_val, ← mul_assoc, ← Units.val_mul, ← zpow_one_add] at this
      have e1 : a + (n : ℝ) + 1 = a + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      have e2 : (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2] at this; exact this
    · have := CB_Uinv k han ih.2
      rw [← mul_assoc, ← Units.val_mul, ← zpow_neg_one, ← zpow_add] at this
      have e1 : a + (n : ℝ) + 1 = a + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      have e2 : (-1 : ℤ) + -(n : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2] at this; exact this

theorem CB_Upow {p : Rc k} {b a : ℝ} (ha : 0 ≤ a) (h : CB k p b a) (z : ℤ) :
    CB k (((Uc k ^ z : (Rc k)ˣ) : Rc k) * p) b (a + |z|) := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · have := (CB_Upow_nat k ha h n).1
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]; push_cast; exact this
  · have := (CB_Upow_nat k ha h n).2
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]; push_cast; exact this

/-! ### Coordinates `ht`, `vec` -/

noncomputable def ht (g : Grp (jordanRels k)) : ℤ := Multiplicative.toAdd (coord k g).1
noncomputable def vec (g : Grp (jordanRels k)) : Rc k := (coord k g).2.v

lemma Aff.diag_zpow {R : Type} [CommRing R] (w : Rˣ) (z : ℤ) :
    (⟨w, 0⟩ : Aff R) ^ z = ⟨w ^ z, 0⟩ := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_coe, zpow_natCast, zpow_natCast, Aff.diag_pow]
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, Aff.diag_pow]; refine Aff.ext' ?_ ?_ <;> simp

theorem coord_tG_zpow (z : ℤ) :
    coord k (tG k ^ z) = (Multiplicative.ofAdd z, ⟨Uc k ^ z, 0⟩) := by
  rw [map_zpow, coord_tG]
  show (Multiplicative.ofAdd (1 : ℤ) ^ z, (⟨Uc k, 0⟩ : Aff (Rc k)) ^ z) = _
  rw [Aff.diag_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

theorem coord_u (g : Grp (jordanRels k)) : (coord k g).2.u = Uc k ^ ht k g := by
  obtain ⟨h, w, hw, rfl⟩ := normal_form k g
  obtain ⟨e, rfl⟩ := VG0_rep k hw
  simp [ht, map_mul, coord_tG_zpow, coord_Fn]

theorem ht_mul (g g' : Grp (jordanRels k)) : ht k (g * g') = ht k g + ht k g' := by
  simp [ht, map_mul]

theorem ht_inv (g : Grp (jordanRels k)) : ht k g⁻¹ = -ht k g := by
  simp [ht, map_inv]

theorem vec_mul (g g' : Grp (jordanRels k)) :
    vec k (g * g') = vec k g + ((Uc k ^ ht k g : (Rc k)ˣ) : Rc k) * vec k g' := by
  simp only [vec, map_mul, Prod.snd_mul, Aff.mul_v, coord_u]

theorem vec_inv (g : Grp (jordanRels k)) :
    vec k g⁻¹ = -(((Uc k ^ (-ht k g) : (Rc k)ˣ) : Rc k) * vec k g) := by
  simp only [vec, map_inv, Prod.snd_inv, Aff.inv_v, coord_u, zpow_neg]

theorem vec_inv_mul (g g' : Grp (jordanRels k)) :
    vec k (g⁻¹ * g') = ((Uc k ^ (-ht k g) : (Rc k)ˣ) : Rc k) * (vec k g' - vec k g) := by
  rw [vec_mul, vec_inv, ht_inv]; ring

theorem ht_tG : ht k (tG k) = 1 := by simp [ht]
theorem vec_tG : vec k (tG k) = 0 := by simp [vec]
theorem ht_aG (j : ℕ) : ht k (aG k j) = 0 := by simp [ht, coord_aG]
theorem vec_aG (j : ℕ) : vec k (aG k j) = xc k ^ j := by simp [vec, coord_aG]

theorem coord_eq_of (g : Grp (jordanRels k)) (h0 : ht k g = 0) :
    coord k g = (1, ⟨1, vec k g⟩) := by
  have hu := coord_u k g
  rw [h0, zpow_zero] at hu
  refine Prod.ext ?_ (Aff.ext' ?_ ?_)
  · show Multiplicative.toAdd (coord k g).1 = 0; exact h0
  · rw [hu]
  · rfl

/-! ### Ball ⊂ box -/

theorem ball_box_list (l : List (Fin (k + 2) × Bool)) :
    |ht k (mkJ k (FreeGroup.mk l))| ≤ l.length ∧
      CB k (vec k (mkJ k (FreeGroup.mk l))) (l.length + 1) (l.length + 1) := by
  induction l with
  | nil =>
    have h1 : mkJ k (FreeGroup.mk ([] : List (Fin (k + 2) × Bool))) = 1 := by
      show mkJ k 1 = 1; exact map_one _
    rw [h1]
    refine ⟨by simp [ht], fun l hl => ?_⟩
    have : vec k 1 = 0 := by simp [vec]
    rw [this, cf_zero k l hl]; simp
  | cons x l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set n := l.length
    have hsplit : mkJ k (FreeGroup.mk (x :: l)) = mkJ k (FreeGroup.mk [x]) * mkJ k (FreeGroup.mk l) := by
      rw [← map_mul, FreeGroup.mul_mk]; rfl
    rw [hsplit, mk_letter, List.length_cons]
    set g := mkJ k (FreeGroup.mk l)
    have hn : (0 : ℝ) ≤ n + 1 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 + 1 := by push_cast; ring
    obtain ⟨a, bb⟩ := x
    refine Fin.cases ?_ (fun i => ?_) a
    · -- the letter `t^±1`
      have hT : mkJ k (FreeGroup.of 0) = tG k := rfl
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, hT]
        refine ⟨?_, ?_⟩
        · rw [ht_mul, ht_inv, ht_tG]; push_cast; rw [abs_le] at ih1 ⊢; constructor <;> omega
        · rw [vec_mul, vec_inv, vec_tG, ht_inv, ht_tG, mul_zero, neg_zero, zero_add,
            zpow_neg_one]
          exact CB_mono k (CB_Uinv k hn ih2) (by positivity) (by push_cast; linarith)
            (by push_cast; linarith)
      · simp only [↓reduceIte, hT]
        refine ⟨?_, ?_⟩
        · rw [ht_mul, ht_tG]; push_cast; rw [abs_le] at ih1 ⊢; constructor <;> omega
        · rw [vec_mul, vec_tG, ht_tG, zero_add, zpow_one]
          have h := CB_mono k (CB_U k hn ih2) (by positivity)
            (show (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 by push_cast; linarith)
            (show (n : ℝ) + 1 + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 by push_cast; linarith)
          rw [← Uc_val] at h; exact h
    · -- the letter `a_i^±1`
      have hA : mkJ k (FreeGroup.of i.succ) = aG k i := by
        rw [aG, dif_pos i.isLt]
      have hcf : ∀ l ≤ k, |(cf k l (xc k ^ (i : ℕ)) : ℝ)| ≤ 1 := by
        intro l hl; rw [cf_xpow k l hl]; split_ifs <;> simp
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, hA]
        refine ⟨?_, ?_⟩
        · rw [ht_mul, ht_inv, ht_aG, neg_zero, zero_add]; push_cast; rw [abs_le] at ih1 ⊢
          constructor <;> omega
        · rw [vec_mul, vec_inv, vec_aG, ht_inv, ht_aG, neg_zero, zpow_zero, Units.val_one,
            one_mul, one_mul]
          intro l hl
          rw [cf_add k l hl, cf_neg k l hl]
          have h1 := hcf l hl
          have h2 := ih2 l hl
          have h3 := pow_Q1 ((n : ℝ) + 1) hn l
          have h4 : (1 : ℝ) ≤ ((n : ℝ) + 1 + 1) ^ l := one_le_pow₀ (by linarith)
          push_cast
          calc |-(cf k l (xc k ^ (i : ℕ)) : ℝ) + cf k l (vec k g)|
              ≤ |(cf k l (xc k ^ (i : ℕ)) : ℝ)| + |(cf k l (vec k g) : ℝ)| := by
                rw [← abs_neg ((cf k l (xc k ^ (i : ℕ)) : ℝ))]; exact abs_add_le _ _
            _ ≤ 1 + ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ l := add_le_add h1 (by exact_mod_cast h2)
            _ ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 1) ^ l := by
                have h5 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ l := one_le_pow₀ (by linarith)
                rw [← pow_succ', ← pow_succ']; linarith
      · simp only [↓reduceIte, hA]
        refine ⟨?_, ?_⟩
        · rw [ht_mul, ht_aG, zero_add]; push_cast; rw [abs_le] at ih1 ⊢
          constructor <;> omega
        · rw [vec_mul, vec_aG, ht_aG, zpow_zero, Units.val_one, one_mul]
          intro l hl
          rw [cf_add k l hl]
          have h1 := hcf l hl
          have h2 := ih2 l hl
          have h3 := pow_Q1 ((n : ℝ) + 1) hn l
          push_cast
          calc |(cf k l (xc k ^ (i : ℕ)) : ℝ) + cf k l (vec k g)|
              ≤ |(cf k l (xc k ^ (i : ℕ)) : ℝ)| + |(cf k l (vec k g) : ℝ)| := abs_add_le _ _
            _ ≤ 1 + ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ l := add_le_add h1 (by exact_mod_cast h2)
            _ ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 1) ^ l := by
                have h5 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ l := one_le_pow₀ (by linarith)
                rw [← pow_succ', ← pow_succ']; linarith

/-- Ball ⊂ box: `|g| ≤ n ⇒ |ht g| ≤ n` and `|cf l (vec g)| ≤ (n+1)^(l+1)`. -/
theorem ball_box (g : Grp (jordanRels k)) (n : ℕ) (hg : wordNorm (jordanRels k) g ≤ n) :
    |ht k g| ≤ n ∧ CB k (vec k g) (n + 1) (n + 1) := by
  obtain ⟨w, hw, rfl⟩ := wordNorm_spec (jordanRels k) g
  have h := ball_box_list k w.toWord
  rw [FreeGroup.mk_toWord] at h
  have hlen : w.toWord.length ≤ n := by rw [← hw] at hg; exact hg
  refine ⟨h.1.trans (by exact_mod_cast hlen), CB_mono k h.2 (by positivity) ?_ ?_⟩ <;>
    · have : (w.toWord.length : ℝ) ≤ n := by exact_mod_cast hlen
      linarith

/-! ### Box ⊂ ball (downward induction on the level) -/

theorem vec_of_coord {g : Grp (jordanRels k)} {p : Rc k} (h : coord k g = (1, ⟨1, p⟩)) :
    vec k g = p := by simp [vec, h]

theorem coord_tr_inv_mul {g g' : Grp (jordanRels k)} {p p' : Rc k}
    (h : coord k g = (1, ⟨1, p⟩)) (h' : coord k g' = (1, ⟨1, p'⟩)) :
    coord k (g⁻¹ * g') = (1, ⟨1, p' - p⟩) := by
  rw [map_mul, map_inv, h, h']
  refine Prod.ext ?_ (Aff.ext' ?_ ?_)
  · simp
  · simp
  · simp [sub_eq_neg_add]

theorem coord_aG_zpow (j : ℕ) (z : ℤ) :
    coord k (aG k j ^ z) = (1, ⟨1, (z : Rc k) * xc k ^ j⟩) := by
  rw [map_zpow, coord_aG]
  show ((1 : Multiplicative ℤ) ^ z, (⟨1, xc k ^ j⟩ : Aff (Rc k)) ^ z) = _
  rw [one_zpow, Aff.tr_zpow]

theorem wordNorm_one' : wordNorm (jordanRels k) 1 = 0 := by
  have := wordNorm_le_of (jordanRels k) 1
  simp only [map_one, FreeGroup.norm_one] at this
  omega

theorem wordNorm_zpow_le (x : Grp (jordanRels k)) (z : ℤ) :
    wordNorm (jordanRels k) (x ^ z) ≤ z.natAbs * wordNorm (jordanRels k) x := by
  rcases Int.natAbs_eq z with h | h
  · rw [h, zpow_natCast]; exact wordNorm_pow_le _ _ _
  · rw [h, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact (wordNorm_inv_le _ _).trans (wordNorm_pow_le _ _ _)

theorem keyg (R i j : ℕ) (hi : i ≤ j) : ∃ q : Rc k,
    ((1 + xc k) ^ R - 1) ^ i * xc k ^ (j - i) = (R : Rc k) ^ i * xc k ^ j + xc k ^ (j + 1) * q := by
  obtain ⟨d, hd⟩ := one_add_pow_expand (xc k) R
  have h1 : (1 + xc k) ^ R - 1 = xc k * (R + xc k * d) := by rw [hd]; ring
  obtain ⟨f, hf⟩ : (xc k * d) ∣ (R + xc k * d) ^ i - (R : Rc k) ^ i := by
    simpa using sub_dvd_pow_sub_pow ((R : Rc k) + xc k * d) (R : Rc k) i
  rw [sub_eq_iff_eq_add'] at hf
  refine ⟨d * f, ?_⟩
  have hk1 : xc k ^ (j + 1) = xc k ^ i * xc k ^ (j - i) * xc k := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hk : xc k ^ j = xc k ^ i * xc k ^ (j - i) := by rw [← pow_add]; congr 1; omega
  rw [h1, mul_pow, hf, hk1, hk]; ring

def SBox (j : ℕ) : Prop := ∃ C : ℕ, ∀ R : ℕ, 1 ≤ R → ∀ (g : Grp (jordanRels k)) (p : Rc k),
  coord k g = (1, ⟨1, p⟩) → (∀ l < j, l ≤ k → cf k l p = 0) → CB k p R R →
    wordNorm (jordanRels k) g ≤ C * R

theorem SBox_top : SBox k (k + 1) := by
  refine ⟨0, fun R _ g p hg hp _ => ?_⟩
  have hp0 : p = 0 := cf_ext k p 0 (fun l hl => by rw [hp l (by omega) hl, cf_zero k l hl])
  have h1 : g = 1 := by
    apply coord_injective k
    rw [hg, hp0, map_one]; rfl
  rw [h1, wordNorm_one']; omega

theorem TBox (j : ℕ) (hj : j ≤ k) (hS : SBox k (j + 1)) (i : ℕ) (hi : i ≤ j) :
    ∃ C : ℕ, ∀ R : ℕ, 1 ≤ R → ∀ m : ℕ, m ≤ R ^ (i + 1) →
      wordNorm (jordanRels k) (aG k j ^ m) ≤ C * R := by
  obtain ⟨C', hC'⟩ := hS
  induction i with
  | zero =>
    refine ⟨1, fun R _ m hm => ?_⟩
    have h1 := wordNorm_pow_le (jordanRels k) (aG k j) m
    have h2 := wordNorm_aG k j
    have h4 : m * wordNorm (jordanRels k) (aG k j) ≤ m * 1 := Nat.mul_le_mul_left _ h2
    simp only [zero_add, pow_one] at hm
    omega
  | succ i ih =>
    obtain ⟨Ci, hCi⟩ := ih (by omega)
    refine ⟨3 * 4 ^ (i + 1) + C' * 4 ^ (i + 2) + Ci, fun R hR m hm => ?_⟩
    have hP : 0 < R ^ (i + 1) := by positivity
    have hqr : R ^ (i + 1) * (m / R ^ (i + 1)) + m % R ^ (i + 1) = m := Nat.div_add_mod m _
    have hb : m / R ^ (i + 1) ≤ R := Nat.div_le_of_le_mul (by rw [← pow_succ]; exact hm)
    have hr : m % R ^ (i + 1) ≤ R ^ (i + 1) := (Nat.mod_lt _ hP).le
    set b := m / R ^ (i + 1)
    set r := m % R ^ (i + 1)
    set w := itc k R (aG k (j - (i + 1)) ^ b) (i + 1) with hw
    set A := aG k j ^ (b * R ^ (i + 1)) with hA
    set P := ((1 + xc k) ^ R - 1) ^ (i + 1) * ((b : Rc k) * xc k ^ (j - (i + 1))) with hPdef
    have cw : coord k w = (1, ⟨1, P⟩) := coord_itc k R _ _ (coord_aG_pow k _ b) (i + 1)
    have cA : coord k A = (1, ⟨1, ((b * R ^ (i + 1) : ℕ) : Rc k) * xc k ^ j⟩) :=
      coord_aG_pow k j _
    have cz := coord_tr_inv_mul k cA cw
    obtain ⟨q, hq⟩ := keyg k R (i + 1) j hi
    have hPz : P - ((b * R ^ (i + 1) : ℕ) : Rc k) * xc k ^ j = xc k ^ (j + 1) * ((b : Rc k) * q) := by
      have : P = (b : Rc k) * (((1 + xc k) ^ R - 1) ^ (i + 1) * xc k ^ (j - (i + 1))) := by
        rw [hPdef]; ring
      rw [this, hq]; push_cast; ring
    rw [hPz] at cz
    -- bound on `|w|`
    have nw : wordNorm (jordanRels k) w ≤ 4 ^ (i + 1) * (3 * R) := by
      have e2 := itc_norm k R (aG k (j - (i + 1)) ^ b) (i + 1)
      have e3 := wordNorm_pow_le (jordanRels k) (aG k (j - (i + 1))) b
      have e4 := wordNorm_aG k (j - (i + 1))
      have e6 : wordNorm (jordanRels k) (aG k (j - (i + 1)) ^ b) ≤ R := by nlinarith
      exact e2.trans (Nat.mul_le_mul_left _ (by omega))
    have h4R : 1 ≤ 4 ^ (i + 1) * R := Nat.one_le_iff_ne_zero.2 (by positivity)
    set R' := 4 ^ (i + 2) * R with hR'
    have hwR : wordNorm (jordanRels k) w + 1 ≤ R' := by
      rw [hR', pow_succ]; nlinarith
    -- coordinates of `z = A⁻¹ w`
    obtain ⟨_, hbw⟩ := ball_box k w (wordNorm (jordanRels k) w) le_rfl
    rw [vec_of_coord k cw] at hbw
    have hz0 : ∀ l < j + 1, l ≤ k → cf k l (xc k ^ (j + 1) * ((b : Rc k) * q)) = 0 :=
      fun l hl hlk => cf_xpow_mul k _ _ l hlk hl
    have hzB : CB k (xc k ^ (j + 1) * ((b : Rc k) * q)) R' R' := by
      intro l hl
      by_cases hlj : l < j + 1
      · rw [hz0 l hlj hl]; simp only [Int.cast_zero, abs_zero]; positivity
      · rw [← hPz, cf_sub k l hl]
        have e1 : cf k l (((b * R ^ (i + 1) : ℕ) : Rc k) * xc k ^ j) = 0 := by
          have := cf_ixpow k l hl ((b * R ^ (i + 1) : ℕ) : ℤ) j
          rw [Int.cast_natCast, if_neg (by omega)] at this; exact this
        rw [e1, sub_zero]
        have := hbw l hl
        have hc : ((wordNorm (jordanRels k) w : ℕ) : ℝ) + 1 ≤ (R' : ℝ) := by exact_mod_cast hwR
        calc |(cf k l P : ℝ)| ≤ ((wordNorm (jordanRels k) w : ℕ) + 1) *
              ((wordNorm (jordanRels k) w : ℕ) + 1) ^ l := this
          _ ≤ (R' : ℝ) * (R' : ℝ) ^ l :=
              mul_le_mul hc (pow_le_pow_left₀ (by positivity) hc l) (by positivity)
                (by positivity)
    have hR'1 : 1 ≤ R' := by rw [hR']; nlinarith [Nat.one_le_two_pow (n := 2 * (i + 2))]
    have nz := hC' R' hR'1 _ _ cz hz0 hzB
    -- assemble
    have hAw : A = w * (A⁻¹ * w)⁻¹ := by group
    have hsplit : aG k j ^ m = A * aG k j ^ r := by
      rw [hA, ← pow_add, ← hqr, mul_comm b]
    rw [hsplit]
    have e1 := wordNorm_mul_le (jordanRels k) A (aG k j ^ r)
    have e2 : wordNorm (jordanRels k) A ≤ wordNorm (jordanRels k) w +
        wordNorm (jordanRels k) (A⁻¹ * w) := by
      conv_lhs => rw [hAw]
      exact (wordNorm_mul_le _ _ _).trans (Nat.add_le_add_left (wordNorm_inv_le _ _) _)
    have e3 := hCi R hR r hr
    have e4 : 4 ^ (i + 1) * (3 * R) = 3 * 4 ^ (i + 1) * R := by ring
    have e5 : C' * R' = C' * 4 ^ (i + 2) * R := by rw [hR']; ring
    have e6 : (3 * 4 ^ (i + 1) + C' * 4 ^ (i + 2) + Ci) * R =
        3 * 4 ^ (i + 1) * R + C' * 4 ^ (i + 2) * R + Ci * R := by ring
    have e7 : A⁻¹ * w = (aG k j ^ (b * R ^ (i + 1)))⁻¹ * w := rfl
    omega

theorem SBox_step (j : ℕ) (hj : j ≤ k) (hS : SBox k (j + 1)) : SBox k j := by
  obtain ⟨CT, hCT⟩ := TBox k j hj hS j le_rfl
  obtain ⟨C', hC'⟩ := hS
  refine ⟨CT + C', fun R hR g p hg hp hB => ?_⟩
  set M := cf k j p
  have hM : M.natAbs ≤ R ^ (j + 1) := by
    have := hB j hj
    have h2 : (|M| : ℝ) ≤ (R : ℝ) ^ (j + 1) := by
      rw [pow_succ']; push_cast at this ⊢; exact_mod_cast this
    have h3 : |M| ≤ ((R ^ (j + 1) : ℕ) : ℤ) := by exact_mod_cast h2
    exact natAbs_le_of_abs h3
  set A := aG k j ^ M
  have cA := coord_aG_zpow k j M
  have cg' := coord_tr_inv_mul k cA hg
  have hp' : ∀ l < j + 1, l ≤ k → cf k l (p - (M : Rc k) * xc k ^ j) = 0 := by
    intro l hl hlk
    rw [cf_sub k l hlk, cf_ixpow k l hlk]
    by_cases hlj : l = j
    · rw [if_pos hlj, hlj]; ring
    · rw [if_neg hlj, hp l (by omega) hlk, sub_zero]
  have hB' : CB k (p - (M : Rc k) * xc k ^ j) R R := by
    intro l hl
    by_cases hlj : l = j
    · rw [hp' l (by omega) hl]; simp only [Int.cast_zero, abs_zero]; positivity
    · rw [cf_sub k l hl, cf_ixpow k l hl, if_neg hlj, sub_zero]; exact hB l hl
  have n1 : wordNorm (jordanRels k) (A⁻¹ * g) ≤ C' * R := hC' R hR _ _ cg' hp' hB'
  have n2 : wordNorm (jordanRels k) A ≤ CT * R := by
    rcases Int.natAbs_eq M with h | h
    · show wordNorm (jordanRels k) (aG k j ^ M) ≤ CT * R
      rw [h, zpow_natCast]; exact hCT R hR _ hM
    · show wordNorm (jordanRels k) (aG k j ^ M) ≤ CT * R
      rw [h, zpow_neg, zpow_natCast]
      exact (wordNorm_inv_le _ _).trans (hCT R hR _ hM)
  have e : g = A * (A⁻¹ * g) := by group
  rw [e]
  have := wordNorm_mul_le (jordanRels k) A (A⁻¹ * g)
  have e2 : (CT + C') * R = CT * R + C' * R := by ring
  omega

theorem SBox_all : ∀ d j, j + d = k + 1 → SBox k j := by
  intro d
  induction d with
  | zero => intro j hj; rw [show j = k + 1 by omega]; exact SBox_top k
  | succ d ih => intro j hj; exact SBox_step k j (by omega) (ih (j + 1) (by omega))

/-- Box ⊂ ball. -/
theorem box_ball : ∃ C : ℕ, ∀ R : ℕ, 1 ≤ R → ∀ g : Grp (jordanRels k),
    |ht k g| ≤ R → CB k (vec k g) R R → wordNorm (jordanRels k) g ≤ C * R := by
  obtain ⟨C0, hC0⟩ := SBox_all k (k + 1) 0 (by omega)
  refine ⟨C0 + 1, fun R hR g hh hB => ?_⟩
  set g' := g * tG k ^ (-ht k g)
  have h0 : ht k g' = 0 := by
    simp only [g', ht_mul]
    have : ht k (tG k ^ (-ht k g)) = -ht k g := by simp [ht, coord_tG_zpow]
    rw [this]; ring
  have hv : vec k g' = vec k g := by
    simp only [g', vec_mul]
    have : vec k (tG k ^ (-ht k g)) = 0 := by simp [vec, coord_tG_zpow]
    rw [this, mul_zero, add_zero]
  have cg' := coord_eq_of k g' h0
  rw [hv] at cg'
  have n1 := hC0 R hR g' (vec k g) cg' (fun l hl _ => by omega) hB
  have e : g = g' * tG k ^ (ht k g) := by simp only [g']; group
  rw [e]
  have n2 := wordNorm_mul_le (jordanRels k) g' (tG k ^ (ht k g))
  have n3 := wordNorm_zpow_le k (tG k) (ht k g)
  have n4 := wordNorm_tG k
  have n5 : (ht k g).natAbs ≤ R := natAbs_le_of_abs hh
  have n6 : (ht k g).natAbs * wordNorm (jordanRels k) (tG k) ≤ R := by nlinarith
  have e2 : (C0 + 1) * R = C0 * R + R := by ring
  omega

/-! ### Real coordinates `phi`, weights `wt` -/

noncomputable def phi (g : Grp (jordanRels k)) : Fin (k + 2) → ℝ :=
  Fin.cases (ht k g : ℝ) (fun j : Fin (k + 1) => (cf k j (vec k g) : ℝ))

def wt : Fin (k + 2) → ℕ := Fin.cases 1 (fun j : Fin (k + 1) => (j : ℕ) + 1)

theorem wt_pos (i : Fin (k + 2)) : 1 ≤ wt k i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [wt]
  · simp [wt]

theorem wt_le (i : Fin (k + 2)) : wt k i ≤ k + 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [wt]
  · simp only [wt, Fin.cases_succ]; omega

theorem phi_bound (g : Grp (jordanRels k)) (n : ℕ) (hg : wordNorm (jordanRels k) g ≤ n)
    (i : Fin (k + 2)) : |phi k g i| ≤ ((n : ℝ) + 1) ^ wt k i := by
  obtain ⟨h1, h2⟩ := ball_box k g n hg
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [phi, wt, Fin.cases_zero, pow_one]
    have : |(ht k g : ℝ)| ≤ (n : ℝ) := by rw [← Int.cast_abs]; exact_mod_cast h1
    linarith
  · simp only [phi, wt, Fin.cases_succ]
    rw [pow_succ']; exact h2 j (by omega)

/-- Box ⊂ ball, real form. -/
theorem box_ball_real : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Grp (jordanRels k)) (S : ℝ), 1 ≤ S →
    (∀ i, |phi k g i| ≤ S ^ wt k i) → (wordNorm (jordanRels k) g : ℝ) ≤ C * S := by
  obtain ⟨C, hC⟩ := box_ball k
  refine ⟨2 * C, by positivity, fun g S hS hg => ?_⟩
  set R := ⌈S⌉₊ with hR
  have hR1 : S ≤ R := Nat.le_ceil S
  have hR2 : (R : ℝ) < S + 1 := Nat.ceil_lt_add_one (by linarith)
  have hR0 : 1 ≤ R := by exact_mod_cast hS.trans hR1
  have hht : |ht k g| ≤ (R : ℤ) := by
    have := hg 0
    simp only [phi, wt, Fin.cases_zero, pow_one] at this
    have h2 : |(ht k g : ℝ)| ≤ (R : ℝ) := this.trans hR1
    rw [← Int.cast_abs] at h2; exact_mod_cast h2
  have hcb : CB k (vec k g) R R := by
    intro l hl
    have := hg (Fin.succ ⟨l, by omega⟩)
    simp only [phi, wt, Fin.cases_succ] at this
    rw [← pow_succ']
    exact this.trans (pow_le_pow_left₀ (by linarith) hR1 _)
  have := hC R hR0 g hht hcb
  have h3 : (wordNorm (jordanRels k) g : ℝ) ≤ C * R := by exact_mod_cast this
  have h4 : (C : ℝ) * R ≤ C * (2 * S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- Close coordinates give close points. -/
theorem close_coords : ∃ K : ℝ, 0 < K ∧ ∀ (g g' : Grp (jordanRels k)) (S A ε η : ℝ), 1 ≤ S →
    0 ≤ A → |(ht k g : ℝ)| ≤ A * S → 0 < ε → ε ≤ 1 → 1 ≤ ε * S →
    η * (A + 1) ^ k ≤ ε ^ (k + 1) → η ≤ ε →
    (∀ i, |phi k g' i - phi k g i| ≤ η * S ^ wt k i) →
    (wordNorm (jordanRels k) (g⁻¹ * g') : ℝ) ≤ K * ε * S := by
  obtain ⟨C, hC0, hC⟩ := box_ball_real k
  refine ⟨C + 1, by linarith, fun g g' S A ε η hS hA hg hε hε1 hεS hη hηε hφ => ?_⟩
  have hη0 : 0 ≤ η := by
    have := hφ 0
    simp only [wt, Fin.cases_zero, pow_one] at this
    have h0 := (abs_nonneg _).trans this
    exact nonneg_of_mul_nonneg_left h0 (by linarith)
  set u := g⁻¹ * g'
  have hhu : ht k u = ht k g' - ht k g := by simp only [u, ht_mul, ht_inv]; ring
  have hvu : vec k u = ((Uc k ^ (-ht k g) : (Rc k)ˣ) : Rc k) * (vec k g' - vec k g) :=
    vec_inv_mul k g g'
  have hΔ : CB k (vec k g' - vec k g) (η * S) S := by
    intro l hl
    have := hφ (Fin.succ ⟨l, by omega⟩)
    simp only [phi, wt, Fin.cases_succ] at this
    rw [cf_sub k l hl]; push_cast
    calc |(cf k l (vec k g') : ℝ) - cf k l (vec k g)| ≤ η * S ^ (l + 1) := this
      _ = η * S * S ^ l := by ring
  have hU := CB_Upow k (by linarith : (0 : ℝ) ≤ S) hΔ (-ht k g)
  rw [← hvu] at hU
  have hz : ((|-ht k g| : ℤ) : ℝ) ≤ A * S := by push_cast; rw [abs_neg]; exact hg
  have hphi : ∀ i, |phi k u i| ≤ (ε * S) ^ wt k i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [phi, wt, Fin.cases_zero, pow_one]
      have := hφ 0
      simp only [phi, wt, Fin.cases_zero, pow_one] at this
      rw [hhu]; push_cast
      nlinarith
    · simp only [phi, wt, Fin.cases_succ]
      have hl : (j : ℕ) ≤ k := by omega
      have h1 := hU j hl
      have a1 : S + ((|-ht k g| : ℤ) : ℝ) ≤ (A + 1) * S := by linarith
      have a2 : (S + ((|-ht k g| : ℤ) : ℝ)) ^ (j : ℕ) ≤ ((A + 1) * S) ^ (j : ℕ) :=
        pow_le_pow_left₀ (by positivity) a1 _
      have a3 : (A + 1) ^ (j : ℕ) ≤ (A + 1) ^ k := pow_le_pow_right₀ (by linarith) hl
      have a4 : ε ^ (k + 1) ≤ ε ^ ((j : ℕ) + 1) :=
        pow_le_pow_of_le_one hε.le hε1 (by omega)
      have hSj : 0 ≤ S ^ ((j : ℕ) + 1) := by positivity
      calc |(cf k j (vec k u) : ℝ)| ≤ η * S * (S + ((|-ht k g| : ℤ) : ℝ)) ^ (j : ℕ) := h1
        _ ≤ η * S * ((A + 1) * S) ^ (j : ℕ) :=
            mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = (η * (A + 1) ^ (j : ℕ)) * S ^ ((j : ℕ) + 1) := by rw [mul_pow, pow_succ]; ring
        _ ≤ ε ^ ((j : ℕ) + 1) * S ^ ((j : ℕ) + 1) := by
            apply mul_le_mul_of_nonneg_right _ hSj
            calc η * (A + 1) ^ (j : ℕ) ≤ η * (A + 1) ^ k := mul_le_mul_of_nonneg_left a3 hη0
              _ ≤ ε ^ (k + 1) := hη
              _ ≤ ε ^ ((j : ℕ) + 1) := a4
        _ = (ε * S) ^ ((j : ℕ) + 1) := by rw [mul_pow]
  have := hC u (ε * S) hεS hphi
  have hεS0 : 0 ≤ ε * S := by positivity
  nlinarith

end Box

/-! ## The cone coordinate map and its inverse -/

section ConeCoords
variable (k : ℕ) {U : Ultrafilter ℕ} {s : ℕ → ℝ}

theorem ulim_exists (f : ℕ → ℝ) (C : ℝ) (h : ∀ᶠ n in (U : Filter ℕ), |f n| ≤ C) :
    ∃ L, Tendsto f (U : Filter ℕ) (𝓝 L) := by
  have hle : ((U.map f : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff]
    exact Filter.mem_map.2 (h.mono fun n hn => abs_le.1 hn)
  obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds _ hle
  exact ⟨L, by rw [Filter.Tendsto, ← Ultrafilter.coe_map]; exact hL⟩

open Classical in
noncomputable def ulim (U : Ultrafilter ℕ) (f : ℕ → ℝ) : ℝ :=
  if h : ∃ L, Tendsto f (U : Filter ℕ) (𝓝 L) then h.choose else 0

theorem ulim_spec {f : ℕ → ℝ} (h : ∃ L, Tendsto f (U : Filter ℕ) (𝓝 L)) :
    Tendsto f (U : Filter ℕ) (𝓝 (ulim U f)) := by
  rw [ulim, dif_pos h]; exact h.choose_spec

theorem ulim_eq {f : ℕ → ℝ} {L : ℝ} (h : Tendsto f (U : Filter ℕ) (𝓝 L)) : ulim U f = L :=
  tendsto_nhds_unique (ulim_spec ⟨L, h⟩) h

theorem cone_growth (hinf : Tendsto s (U : Filter ℕ) atTop) (x : ConePt (jordanRels k) U s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in (U : Filter ℕ),
      1 ≤ s n ∧ (wordNorm (jordanRels k) (x.seq n) : ℝ) ≤ A * s n := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, hinf.eventually_ge_atTop 1] with n hn hs1
  refine ⟨hs1, ?_⟩
  have e : wordDist (jordanRels k) 1 (x.seq n) = wordNorm (jordanRels k) (x.seq n) := by
    simp [wordDist]
  rw [e] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))

/-- Scaled coordinate sequence and the cone coordinate map. -/
noncomputable def sc (x : ConePt (jordanRels k) U s) (i : Fin (k + 2)) (n : ℕ) : ℝ :=
  phi k (x.seq n) i / s n ^ wt k i

noncomputable def Phi (x : ConePt (jordanRels k) U s) : Fin (k + 2) → ℝ :=
  fun i => ulim U (sc k x i)

theorem scale_bound (g : Grp (jordanRels k)) (A S : ℝ) (hS : 1 ≤ S)
    (hg : (wordNorm (jordanRels k) g : ℝ) ≤ A * S) (i : Fin (k + 2)) :
    |phi k g i| ≤ ((A + 1) * S) ^ wt k i := by
  have h1 := phi_bound k g _ le_rfl i
  have h2 : (wordNorm (jordanRels k) g : ℝ) + 1 ≤ (A + 1) * S := by nlinarith
  exact h1.trans (pow_le_pow_left₀ (by positivity) h2 _)

theorem Phi_spec (hs : ∀ n, 0 < s n) (hinf : Tendsto s (U : Filter ℕ) atTop)
    (x : ConePt (jordanRels k) U s) (i : Fin (k + 2)) :
    Tendsto (sc k x i) (U : Filter ℕ) (𝓝 (Phi k x i)) := by
  obtain ⟨A, hA, hev⟩ := cone_growth k hinf x
  apply ulim_spec
  apply ulim_exists _ ((A + 1) ^ wt k i)
  filter_upwards [hev] with n ⟨hs1, hn⟩
  have h1 := scale_bound k (x.seq n) A (s n) hs1 hn i
  have hp : 0 < s n ^ wt k i := pow_pos (hs n) _
  rw [sc, abs_div, abs_of_pos hp, div_le_iff₀ hp, ← mul_pow]
  exact h1

/-- Coordinates move little when the points are close. -/
theorem phi_lip (g g' : Grp (jordanRels k)) (S A δ : ℝ) (hS : 1 ≤ S) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hδS : 1 ≤ δ * S) (hg : (wordNorm (jordanRels k) g : ℝ) ≤ A * S)
    (hu : (wordNorm (jordanRels k) (g⁻¹ * g') : ℝ) ≤ δ * S) (i : Fin (k + 2)) :
    |phi k g' i - phi k g i| ≤ 2 * δ * (A + 2) ^ k * S ^ wt k i := by
  set u := g⁻¹ * g'
  have hg' : g' = g * u := by simp only [u]; group
  set nu := wordNorm (jordanRels k) u
  obtain ⟨b1, b2⟩ := ball_box k u nu le_rfl
  obtain ⟨c1, -⟩ := ball_box k g _ le_rfl
  have hnu : (nu : ℝ) + 1 ≤ 2 * δ * S := by linarith
  have hgh : |(ht k g : ℝ)| ≤ A * S := by
    have : |(ht k g : ℝ)| ≤ (wordNorm (jordanRels k) g : ℝ) := by
      rw [← Int.cast_abs]; exact_mod_cast c1
    linarith
  have hA2 : (1 : ℝ) ≤ (A + 2) ^ k := one_le_pow₀ (by linarith)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [phi, wt, Fin.cases_zero, pow_one]
    rw [hg', ht_mul]; push_cast
    have : |(ht k u : ℝ)| ≤ nu := by rw [← Int.cast_abs]; exact_mod_cast b1
    have e : (ht k g : ℝ) + ht k u - ht k g = ht k u := by ring
    rw [e]
    calc |(ht k u : ℝ)| ≤ 2 * δ * S := by linarith
      _ = 2 * δ * 1 * S := by ring
      _ ≤ 2 * δ * (A + 2) ^ k * S := by gcongr
  · simp only [phi, wt, Fin.cases_succ]
    have hl : (j : ℕ) ≤ k := by omega
    have hU := CB_Upow k (by positivity : (0 : ℝ) ≤ nu + 1) b2 (ht k g) j hl
    rw [hg', vec_mul, cf_add k j hl]
    push_cast
    have e : (cf k j (vec k g) : ℝ) + cf k j (((Uc k ^ ht k g : (Rc k)ˣ) : Rc k) * vec k u) -
        cf k j (vec k g) = cf k j (((Uc k ^ ht k g : (Rc k)ˣ) : Rc k) * vec k u) := by ring
    rw [e]
    have a1 : (nu : ℝ) + 1 + ((|ht k g| : ℤ) : ℝ) ≤ (A + 2) * S := by
      push_cast; nlinarith
    have a3 : (A + 2) ^ (j : ℕ) ≤ (A + 2) ^ k := pow_le_pow_right₀ (by linarith) hl
    calc |(cf k j (((Uc k ^ ht k g : (Rc k)ˣ) : Rc k) * vec k u) : ℝ)|
        ≤ ((nu : ℝ) + 1) * ((nu : ℝ) + 1 + ((|ht k g| : ℤ) : ℝ)) ^ (j : ℕ) := hU
      _ ≤ (2 * δ * S) * ((A + 2) * S) ^ (j : ℕ) := by
          apply mul_le_mul hnu (pow_le_pow_left₀ (by positivity) a1 _) (by positivity)
            (by positivity)
      _ = 2 * δ * (A + 2) ^ (j : ℕ) * S ^ ((j : ℕ) + 1) := by rw [mul_pow, pow_succ]; ring
      _ ≤ 2 * δ * (A + 2) ^ k * S ^ ((j : ℕ) + 1) := by gcongr

theorem eventually_ratio_lt (hs : ∀ n, 0 < s n) (x y : ConePt (jordanRels k) U s) (δ : ℝ)
    (h : coneDist hs x y < δ) :
    ∀ᶠ n in (U : Filter ℕ), (wordNorm (jordanRels k) ((x.seq n)⁻¹ * y.seq n) : ℝ) ≤ δ * s n := by
  have hev := (coneDist_spec hs x y).eventually (gt_mem_nhds h)
  filter_upwards [hev] with n hn
  unfold ratio at hn
  rw [div_lt_iff₀ (hs n)] at hn
  exact hn.le

theorem coneDist_le_of (hs : ∀ n, 0 < s n) (x y : ConePt (jordanRels k) U s) (c : ℝ)
    (h : ∀ᶠ n in (U : Filter ℕ), (wordNorm (jordanRels k) ((x.seq n)⁻¹ * y.seq n) : ℝ) ≤ c * s n) :
    coneDist hs x y ≤ c := by
  apply le_of_tendsto (coneDist_spec hs x y)
  filter_upwards [h] with n hn
  unfold ratio wordDist
  rw [div_le_iff₀ (hs n)]; exact hn

theorem coneDist_nonneg (hs : ∀ n, 0 < s n) (x y : ConePt (jordanRels k) U s) :
    0 ≤ coneDist hs x y := by
  apply ge_of_tendsto (coneDist_spec hs x y)
  filter_upwards with n
  unfold ratio; exact div_nonneg (by positivity) (hs n).le

theorem Phi_close (hs : ∀ n, 0 < s n) (hinf : Tendsto s (U : Filter ℕ) atTop)
    (x : ConePt (jordanRels k) U s) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : ConePt (jordanRels k) U s) (δ : ℝ),
      0 < δ → δ ≤ 1 → coneDist hs x y < δ → ∀ i, |Phi k y i - Phi k x i| ≤ B * δ := by
  obtain ⟨A, hA, hev⟩ := cone_growth k hinf x
  have hA2 : (0 : ℝ) ≤ A + 2 := by linarith
  refine ⟨2 * (A + 2) ^ k, by positivity, fun y δ hδ hδ1 hd i => ?_⟩
  have hT := ((Phi_spec k hs hinf y i).sub (Phi_spec k hs hinf x i)).abs
  apply le_of_tendsto hT
  filter_upwards [hev, eventually_ratio_lt k hs x y δ hd, hinf.eventually_ge_atTop (1 / δ)]
    with n ⟨hs1, hn⟩ hr hsd
  have hδS : 1 ≤ δ * s n := by rw [div_le_iff₀ hδ] at hsd; linarith
  have h1 := phi_lip k (x.seq n) (y.seq n) (s n) A δ hs1 hA hδ hδ1 hδS hn hr i
  have hp : 0 < s n ^ wt k i := pow_pos (hs n) _
  simp only [sc]
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  linarith

theorem Phi_eq_of_insep (hs : ∀ n, 0 < s n) (hinf : Tendsto s (U : Filter ℕ) atTop)
    (x y : ConePt (jordanRels k) U s) (h : coneDist hs x y = 0) : Phi k x = Phi k y := by
  obtain ⟨B, hB, hc⟩ := Phi_close k hs hinf x
  funext i
  have : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → |Phi k y i - Phi k x i| ≤ B * δ :=
    fun δ hδ hδ1 => hc y δ hδ hδ1 (by rw [h]; exact hδ) i
  by_contra hne
  have hpos : 0 < |Phi k y i - Phi k x i| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  set D := |Phi k y i - Phi k x i|
  have h1 := this (min 1 (D / (2 * (B + 1)))) (by positivity) (min_le_left _ _)
  have h2 : B * min 1 (D / (2 * (B + 1))) ≤ B * (D / (2 * (B + 1))) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hB
  have h3 : B * (D / (2 * (B + 1))) < D := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

theorem eq_zero_of_le_eps (D K : ℝ) (hK : 0 < K) (hD : 0 ≤ D)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → D ≤ K * ε) : D = 0 := by
  by_contra hne
  have hpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hne)
  have h1 := h (min 1 (D / (2 * K))) (by positivity) (min_le_left _ _)
  have h2 : K * min 1 (D / (2 * K)) ≤ K * (D / (2 * K)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
  have h3 : K * (D / (2 * K)) = D / 2 := by field_simp
  linarith

theorem insep_of_Phi_eq (hs : ∀ n, 0 < s n) (hinf : Tendsto s (U : Filter ℕ) atTop)
    (x y : ConePt (jordanRels k) U s) (h : Phi k x = Phi k y) : coneDist hs x y = 0 := by
  obtain ⟨K, hK, hCC⟩ := close_coords k
  obtain ⟨A, hA, hev⟩ := cone_growth k hinf x
  refine eq_zero_of_le_eps _ K hK (coneDist_nonneg k hs x y) (fun ε hε hε1 => ?_)
  set η := ε ^ (k + 1) / (A + 1) ^ k with hη
  have hA1 : (1 : ℝ) ≤ (A + 1) ^ k := one_le_pow₀ (by linarith)
  have hηpos : 0 < η := by positivity
  have hηk : η * (A + 1) ^ k ≤ ε ^ (k + 1) := by
    rw [hη, div_mul_cancel₀ _ (by positivity)]
  have hηε : η ≤ ε := by
    have : ε ^ (k + 1) ≤ ε := pow_le_of_le_one hε.le hε1 (by omega)
    rw [hη, div_le_iff₀ (by positivity)]; nlinarith
  have hT : ∀ i, Tendsto (fun n => sc k y i n - sc k x i n) (U : Filter ℕ) (𝓝 0) := by
    intro i
    have := (Phi_spec k hs hinf y i).sub (Phi_spec k hs hinf x i)
    rwa [h, sub_self] at this
  have hev2 : ∀ᶠ n in (U : Filter ℕ), ∀ i, |sc k y i n - sc k x i n| < η := by
    rw [Filter.eventually_all]
    intro i
    have := (hT i).eventually (Metric.ball_mem_nhds 0 hηpos)
    filter_upwards [this] with n hn
    simpa [Real.dist_eq] using hn
  apply coneDist_le_of k hs x y
  filter_upwards [hev, hev2, hinf.eventually_ge_atTop (1 / ε)] with n ⟨hs1, hn⟩ hd hse
  have hεS : 1 ≤ ε * s n := by rw [div_le_iff₀ hε] at hse; linarith
  have hgh : |(ht k (x.seq n) : ℝ)| ≤ A * s n := by
    obtain ⟨c1, -⟩ := ball_box k (x.seq n) _ le_rfl
    have : |(ht k (x.seq n) : ℝ)| ≤ (wordNorm (jordanRels k) (x.seq n) : ℝ) := by
      rw [← Int.cast_abs]; exact_mod_cast c1
    linarith
  have hφ : ∀ i, |phi k (y.seq n) i - phi k (x.seq n) i| ≤ η * s n ^ wt k i := by
    intro i
    have hp : 0 < s n ^ wt k i := pow_pos (hs n) _
    have := (hd i).le
    simp only [sc] at this
    rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp] at this
    exact this
  have := hCC (x.seq n) (y.seq n) (s n) A ε η hs1 hA hgh hε hε1 hεS hηk hηε hφ
  linarith

/-! ### The inverse map `Psi` -/

noncomputable def ecoord (v : Fin (k + 2) → ℝ) (S : ℝ) : ℕ → ℤ :=
  fun j => if h : j < k + 1 then round (v ⟨j + 1, by omega⟩ * S ^ (j + 1)) else 0

noncomputable def mkpt (v : Fin (k + 2) → ℝ) (S : ℝ) : Grp (jordanRels k) :=
  Fn k (ecoord k v S) (k + 1) * tG k ^ round (v 0 * S)

theorem phi_mkpt (v : Fin (k + 2) → ℝ) (S : ℝ) (i : Fin (k + 2)) :
    phi k (mkpt k v S) i = round (v i * S ^ wt k i) := by
  have hc : coord k (mkpt k v S) = (Multiplicative.ofAdd (round (v 0 * S)),
      ⟨Uc k ^ round (v 0 * S), ∑ j ∈ Finset.range (k + 1), (ecoord k v S j : Rc k) * xc k ^ j⟩) := by
    rw [mkpt, map_mul, coord_Fn, coord_tG_zpow]
    refine Prod.ext ?_ (Aff.ext' ?_ ?_) <;> simp
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [phi, wt, ht, hc]
  · simp only [phi, wt, Fin.cases_succ, vec, hc]
    rw [cf_sum k _ _ _ (by omega), if_pos j.isLt, ecoord, dif_pos j.isLt]
    rfl

theorem round_close (x : ℝ) : |(round x : ℝ) - x| ≤ 1 / 2 := by
  rw [abs_sub_comm]; exact abs_sub_round x

theorem mkpt_bound (v : Fin (k + 2) → ℝ) (S : ℝ) (hS : 1 ≤ S) (i : Fin (k + 2)) :
    |phi k (mkpt k v S) i| ≤ (((∑ i, |v i|) + 1) * S) ^ wt k i := by
  set V := ∑ i, |v i|
  have hv : |v i| ≤ V :=
    Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  rw [phi_mkpt]
  have hp : (0 : ℝ) < S ^ wt k i := by positivity
  have hSw : 1 ≤ S ^ wt k i := one_le_pow₀ hS
  have h3 : |(round (v i * S ^ wt k i) : ℝ)| ≤ |v i| * S ^ wt k i + 1 := by
    have e := abs_sub_abs_le_abs_sub (round (v i * S ^ wt k i) : ℝ) (v i * S ^ wt k i)
    have h1 := round_close (v i * S ^ wt k i)
    rw [abs_mul, abs_of_pos hp] at e
    linarith
  rw [mul_pow]
  have h4 : V + 1 ≤ (V + 1) ^ wt k i := le_self_pow₀ (by linarith) (by have := wt_pos k i; omega)
  have h5 : (V + 1) * S ^ wt k i ≤ (V + 1) ^ wt k i * S ^ wt k i :=
    mul_le_mul_of_nonneg_right h4 hp.le
  have h6 : |v i| * S ^ wt k i ≤ V * S ^ wt k i := mul_le_mul_of_nonneg_right hv hp.le
  nlinarith

theorem Phi_Psi_lim (hs : ∀ n, 0 < s n) (hinf : Tendsto s (U : Filter ℕ) atTop)
    (v : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    Tendsto (fun n => phi k (mkpt k v (s n)) i / s n ^ wt k i) (U : Filter ℕ) (𝓝 (v i)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ (hinf.inv_tendsto_atTop)
  filter_upwards [hinf.eventually_ge_atTop 1] with n hs1
  have hp : 0 < s n ^ wt k i := pow_pos (hs n) _
  have hw : s n ≤ s n ^ wt k i := le_self_pow₀ hs1 (by have := wt_pos k i; omega)
  rw [phi_mkpt, Real.norm_eq_abs]
  have e : (round (v i * s n ^ wt k i) : ℝ) / s n ^ wt k i - v i =
      ((round (v i * s n ^ wt k i) : ℝ) - v i * s n ^ wt k i) / s n ^ wt k i := by
    field_simp
  rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have h1 := round_close (v i * s n ^ wt k i)
  have h2 : (s n)⁻¹ * s n ^ wt k i ≥ 1 := by
    rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ (hs n)]; linarith
  show _ ≤ (s n)⁻¹ * s n ^ wt k i
  linarith

theorem Psi_bdd (hinf : Tendsto s (U : Filter ℕ) atTop) (v : Fin (k + 2) → ℝ) :
    ∃ C : ℝ, ∀ᶠ n in (U : Filter ℕ),
      (wordDist (jordanRels k) 1 (mkpt k v (s n)) : ℝ) ≤ C * s n := by
  obtain ⟨C, hC0, hC⟩ := box_ball_real k
  set V := ∑ i, |v i|
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨C * (V + 1), ?_⟩
  filter_upwards [hinf.eventually_ge_atTop 1] with n hs1
  have e : wordDist (jordanRels k) 1 (mkpt k v (s n)) = wordNorm (jordanRels k) (mkpt k v (s n)) := by
    simp [wordDist]
  rw [e]
  have := hC (mkpt k v (s n)) ((V + 1) * s n) (by nlinarith) (fun i => mkpt_bound k v (s n) hs1 i)
  calc (wordNorm (jordanRels k) (mkpt k v (s n)) : ℝ) ≤ C * ((V + 1) * s n) := this
    _ = C * (V + 1) * s n := by ring

noncomputable def Psi (hinf : Tendsto s (U : Filter ℕ) atTop) (v : Fin (k + 2) → ℝ) :
    ConePt (jordanRels k) U s :=
  ⟨fun n => mkpt k v (s n), Psi_bdd k hinf v⟩

theorem Phi_Psi (hs : ∀ n, 0 < s n) (hinf : Tendsto s (U : Filter ℕ) atTop)
    (v : Fin (k + 2) → ℝ) : Phi k (Psi k hinf v) = v := by
  funext i
  exact ulim_eq (Phi_Psi_lim k hs hinf v i)

theorem Psi_cont_at (hs : ∀ n, 0 < s n) (hinf : Tendsto s (U : Filter ℕ) atTop)
    (v : Fin (k + 2) → ℝ) (ε' : ℝ) (hε' : 0 < ε') : ∃ δ > 0, ∀ w : Fin (k + 2) → ℝ,
      dist w v < δ → coneDist hs (Psi k hinf v) (Psi k hinf w) < ε' := by
  obtain ⟨K, hK, hCC⟩ := close_coords k
  set V := ∑ i, |v i|
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set A := V + 1 with hAdef
  have hA : 0 ≤ A := by linarith
  set ε := min 1 (ε' / (2 * K)) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hKε : K * ε < ε' := by
    have h2 : K * ε ≤ K * (ε' / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
    have h3 : K * (ε' / (2 * K)) = ε' / 2 := by field_simp
    linarith
  set η := ε ^ (k + 1) / (A + 1) ^ k with hη
  have hA1 : (1 : ℝ) ≤ (A + 1) ^ k := one_le_pow₀ (by linarith)
  have hηpos : 0 < η := by positivity
  have hηk : η * (A + 1) ^ k ≤ ε ^ (k + 1) := by
    rw [hη, div_mul_cancel₀ _ (by positivity)]
  have hηε : η ≤ ε := by
    have : ε ^ (k + 1) ≤ ε := pow_le_of_le_one hε.le hε1 (by omega)
    rw [hη, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨η / 2, by positivity, fun w hw => ?_⟩
  have hwi : ∀ i, |w i - v i| < η / 2 := fun i => by
    have := (dist_pi_lt_iff (by positivity)).1 hw i
    rwa [Real.dist_eq] at this
  apply lt_of_le_of_lt _ hKε
  apply coneDist_le_of k hs
  filter_upwards [hinf.eventually_ge_atTop 1, hinf.eventually_ge_atTop (1 / ε),
    hinf.eventually_ge_atTop (2 / η)] with n hs1 hse hsη
  have hεS : 1 ≤ ε * s n := by rw [div_le_iff₀ hε] at hse; linarith
  have hgh : |(ht k (mkpt k v (s n)) : ℝ)| ≤ A * s n := by
    have := mkpt_bound k v (s n) hs1 0
    simp only [phi, wt, Fin.cases_zero, pow_one] at this
    exact this
  have hφ : ∀ i, |phi k (mkpt k w (s n)) i - phi k (mkpt k v (s n)) i| ≤ η * s n ^ wt k i := by
    intro i
    have hp : 0 < s n ^ wt k i := pow_pos (hs n) _
    have hSw : s n ≤ s n ^ wt k i := le_self_pow₀ hs1 (by have := wt_pos k i; omega)
    have h1 := round_close (w i * s n ^ wt k i)
    have h2 := round_close (v i * s n ^ wt k i)
    have h3 : |w i * s n ^ wt k i - v i * s n ^ wt k i| ≤ η / 2 * s n ^ wt k i := by
      rw [← sub_mul, abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right (hwi i).le hp.le
    have h4 : 1 ≤ η / 2 * s n ^ wt k i := by
      rw [div_le_iff₀ hηpos] at hsη
      have : η / 2 * s n ≤ η / 2 * s n ^ wt k i := mul_le_mul_of_nonneg_left hSw (by positivity)
      nlinarith
    rw [phi_mkpt, phi_mkpt]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> nlinarith
  have := hCC (mkpt k v (s n)) (mkpt k w (s n)) (s n) A ε η hs1 hA hgh hε hε1 hεS hηk hηε hφ
  exact this

/-! ### Topology glue -/

theorem insep_iff' (hs : ∀ n, 0 < s n) (x y : ConePt (jordanRels k) U s) :
    Inseparable x y ↔ coneDist hs x y = 0 := by
  have key := cone_topology_eq (rels := jordanRels k) (U := U) hs
  have h2 := @Metric.inseparable_iff _ (conePM hs) x y
  rw [← key] at h2
  exact h2

theorem Phi_continuous (hs : ∀ n, 0 < s n) (hinf : Tendsto s (U : Filter ℕ) atTop) :
    Continuous (Phi (U := U) (s := s) k) := by
  have key := cone_topology_eq (rels := jordanRels k) (U := U) hs
  have hc := (@Metric.continuous_iff _ _ (conePM hs) _ (Phi (U := U) (s := s) k)).2 (by
    intro x ε hε
    obtain ⟨B, hB, hc⟩ := Phi_close k hs hinf x
    refine ⟨min 1 (ε / (2 * (B + 1))), by positivity, fun y hy => ?_⟩
    have hy' : coneDist hs x y < min 1 (ε / (2 * (B + 1))) := by
      rw [coneDist_comm]; exact hy
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    have h1 := hc y _ (by positivity) (min_le_left _ _) hy' i
    have h2 : B * min 1 (ε / (2 * (B + 1))) ≤ B * (ε / (2 * (B + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hB
    have h3 : B * (ε / (2 * (B + 1))) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith)
  rw [← key] at hc
  exact hc

theorem Psi_continuous (hs : ∀ n, 0 < s n) (hinf : Tendsto s (U : Filter ℕ) atTop) :
    Continuous (Psi (U := U) k hinf) := by
  have key := cone_topology_eq (rels := jordanRels k) (U := U) hs
  have hc := (@Metric.continuous_iff _ _ _ (conePM hs) (Psi (U := U) k hinf)).2 (by
    intro v ε hε
    obtain ⟨δ, hδ, h⟩ := Psi_cont_at k hs hinf v ε hε
    refine ⟨δ, hδ, fun w hw => ?_⟩
    show coneDist hs (Psi k hinf w) (Psi k hinf v) < ε
    rw [coneDist_comm]; exact h w hw)
  rw [← key] at hc
  exact hc

end ConeCoords

/-- Every asymptotic cone of `G_k` is homeomorphic to `ℝ^(k+2)`. -/
theorem jordanCoordinates' (k : ℕ) (U : Ultrafilter ℕ) (s : ℕ → ℝ)
    (hU : (U : Filter ℕ) ≤ cofinite) (hs : ∀ n, 0 < s n)
    (hinf : Tendsto s (U : Filter ℕ) atTop) :
    Nonempty (AsymptoticCone (jordanRels k) U s ≃ₜ (Fin (k + 2) → ℝ)) := by
  have hlift : ∀ x y : ConePt (jordanRels k) U s, Inseparable x y → Phi k x = Phi k y :=
    fun x y h => Phi_eq_of_insep k hs hinf x y ((insep_iff' k hs x y).1 h)
  refine ⟨{ toFun := SeparationQuotient.lift (Phi k) hlift
            invFun := fun v => SeparationQuotient.mk (Psi k hinf v)
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := SeparationQuotient.continuous_lift (Phi_continuous k hs hinf)
            continuous_invFun := SeparationQuotient.continuous_mk.comp (Psi_continuous k hs hinf) }⟩
  · intro q
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    rw [SeparationQuotient.lift_mk, SeparationQuotient.mk_eq_mk, insep_iff' k hs]
    apply insep_of_Phi_eq k hs hinf
    rw [Phi_Psi k hs hinf]
  · intro v
    show SeparationQuotient.lift (Phi k) hlift (SeparationQuotient.mk (Psi k hinf v)) = v
    rw [SeparationQuotient.lift_mk]
    exact Phi_Psi k hs hinf v

/-- The statement, from the two Dehn bounds and the cone coordinates. -/
theorem main_jordan :
    ∀ d : ℕ, 2 ≤ d → ∃ (m : ℕ) (rels : Finset (FreeGroup (Fin m))),
      DehnEquiv (dehn rels) (fun n => n ^ d) ∧
      ∀ (U : Ultrafilter ℕ) (s : ℕ → ℝ), (U : Filter ℕ) ≤ cofinite → (∀ n, 0 < s n) →
        Tendsto s (U : Filter ℕ) atTop → SimplyConnectedSpace (AsymptoticCone rels U s) := by
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  refine ⟨k + 2, jordanRels k, ⟨jordanUpper' k, jordanLower' k⟩, ?_⟩
  intro U s hU hs hinf
  obtain ⟨e⟩ := jordanCoordinates' k U s hU hs hinf
  exact e.toHomotopyEquiv.simplyConnectedSpace

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_162259.main := OMA_Helpers.main_jordan
