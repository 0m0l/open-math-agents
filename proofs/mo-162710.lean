import OMAStatements.S_mo_162710
import Mathlib

-- Problem: mo-162710
-- Upstream: https://mathoverflow.net/questions/162710
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_162710
namespace OMA.Aux_mo_162710

def a : alt5 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide +kernel⟩
def b : alt5 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide +kernel⟩
def c : alt5 := ⟨cycle5, by decide +kernel⟩
def d : alt5 := c * c

def cl (x : alt5) : Finset alt5 := Finset.univ.image (fun g : alt5 => g * x * g⁻¹)

lemma classSum (χ : alt5 → ℤ) (h : IsClassFun alt5 χ) (x : alt5)
    (hx : x⁻¹ ∈ cl x) :
    ∑ y ∈ cl x, χ y * χ y⁻¹ = ((cl x).card : ℤ) * χ x ^ 2 := by
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
  have hi : χ x⁻¹ = χ x := hk ▸ h k x
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
  rw [h, mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc, h, hi, sq]

lemma impossible (w x y z : ℤ)
    (h : 9 + 15*w^2 + 20*x^2 + 12*y^2 + 12*z^2 = 60) : False := by
  have hw : w^2 ≤ 3 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hx : x^2 ≤ 2 := by nlinarith [sq_nonneg w, sq_nonneg y, sq_nonneg z]
  have hy : y^2 ≤ 4 := by nlinarith [sq_nonneg w, sq_nonneg x, sq_nonneg z]
  have hz : z^2 ≤ 4 := by nlinarith [sq_nonneg w, sq_nonneg x, sq_nonneg y]
  have aux (t : ℤ) (ht : t^2 ≤ 4) : t^2 = 0 ∨ t^2 = 1 ∨ t^2 = 4 := by
    have hl : -2 ≤ t := by nlinarith
    have hu : t ≤ 2 := by nlinarith
    interval_cases t <;> norm_num
  have := aux w (by omega)
  have := aux x (by omega)
  have := aux y hy
  have := aux z hz
  omega

lemma noChar : ¬ ∃ χ : alt5 → ℤ, IsClassFun alt5 χ ∧ χ 1 = 3 ∧ charInner χ χ = 60 := by
  rintro ⟨χ,h,h1,hn⟩
  have hall : ({1} ∪ cl a ∪ cl b ∪ cl c ∪ cl d : Finset alt5) = Finset.univ := by decide +kernel
  have hd : Disjoint ({1} ∪ cl a ∪ cl b ∪ cl c) (cl d) := by decide +kernel
  have hc : Disjoint ({1} ∪ cl a ∪ cl b) (cl c) := by decide +kernel
  have hb : Disjoint ({1} ∪ cl a) (cl b) := by decide +kernel
  have ha : Disjoint {1} (cl a) := by decide +kernel
  unfold charInner at hn
  rw [← hall, Finset.sum_union hd, Finset.sum_union hc, Finset.sum_union hb,
    Finset.sum_union ha, Finset.sum_singleton, inv_one, h1,
    classSum χ h a (by decide +kernel), classSum χ h b (by decide +kernel),
    classSum χ h c (by decide +kernel), classSum χ h d (by decide +kernel),
    show (cl a).card = 15 by decide +kernel, show (cl b).card = 20 by decide +kernel,
    show (cl c).card = 12 by decide +kernel, show (cl d).card = 12 by decide +kernel] at hn
  exact impossible (χ a) (χ b) (χ c) (χ d) (by norm_num at hn; exact hn)
theorem splitU :
(¬ ∃ g : Matrix (Fin 2) (Fin 2) (ZMod 3),
        g.det = 1 ∧ g * unip2 (1 : ZMod 3) = unip2 (2 : ZMod 3) * g) := by
  decide +kernel

theorem two :
((∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 → B.det ≠ 0 →
        ∀ p : Fin 3, p1ActionF2 (A * B) p = p1ActionF2 A (p1ActionF2 B p)) ∧
      (∀ σ : Equiv.Perm (Fin 3),
        ∃! A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 ∧ ∀ p : Fin 3, p1ActionF2 A p = σ p) ∧
      (∀ i j : Fin 3, charInner (irrepGL2F2 i) (irrepGL2F2 j) = if i = j then 6 else 0) ∧
      (∑ i : Fin 3, (irrepGL2F2 i 1) ^ 2 = 6) ∧
      (∀ σ : Equiv.Perm (Fin 3), (∀ p : Fin 3, σ p = p1ActionF2 (unip2 (1 : ZMod 2)) p) →
        ∀ i : Fin 3, irrepGL2F2 i σ = 0 ∨ irrepGL2F2 i σ = 1 ∨ irrepGL2F2 i σ = -1)) := by
  unfold ExistsUnique
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem three :
((∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 → B.det ≠ 0 →
        ∀ p : Fin 4, p1ActionF3 (A * B) p = p1ActionF3 A (p1ActionF3 B p)) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 →
        ((∀ p : Fin 4, p1ActionF3 A p = p) ↔ A = 1 ∨ A = -1)) ∧
      (∀ σ : Equiv.Perm (Fin 4),
        ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 ∧ ∀ p : Fin 4, p1ActionF3 A p = σ p) ∧
      (∀ i j : Fin 5, charInner (irrepPGL2F3 i) (irrepPGL2F3 j) = if i = j then 24 else 0) ∧
      (∑ i : Fin 5, (irrepPGL2F3 i 1) ^ 2 = 24) ∧
      (∀ σ : Equiv.Perm (Fin 4), (∀ p : Fin 4, σ p = p1ActionF3 (unip2 (1 : ZMod 3)) p) →
        ∀ i : Fin 5, irrepPGL2F3 i σ = 0 ∨ irrepPGL2F3 i σ = 1 ∨ irrepPGL2F3 i σ = -1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel


lemma reducePow {R : Type} [CommRing R] {n : ℕ} {ζ : R} (h : ζ ^ n = 1) (m : ℕ) :
    ζ ^ (m % n) = ζ ^ m := by
  calc
    _ = ζ ^ (m % n + n * (m / n)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

lemma denom (n : ℕ) (K : Type) [Field K] (ζ : K)
    (hn : 1 ≤ n) (h : IsPrimitiveNthRoot n ζ) : weylCoxeterDenom n ζ ≠ 0 := by
  have hp := IsPrimitiveRoot.mk_of_lt ζ hn h.1 h.2
  have hm : weylCoxeterMat n ζ (rhoWeight n) =
      Matrix.vandermonde (fun i => ζ ^ rhoWeight n i) := by
    ext i j
    rw [Matrix.vandermonde_apply, ← pow_mul, mul_comm]
    rfl
  rw [weylCoxeterDenom, hm, Matrix.det_vandermonde_ne_zero_iff]
  intro i j e
  have he := hp.pow_inj (i := rhoWeight n i) (j := rhoWeight n j)
    (by unfold rhoWeight; omega) (by unfold rhoWeight; omega) e
  unfold rhoWeight at he
  exact Fin.ext (by omega)

end OMA.Aux_mo_162710
open OMA.Aux_mo_162710

theorem OMA.solution : type_of% @OMA.S_mo_162710.main := by
  refine ⟨denom, ?_, ?_, ?_, splitU, two, three, ?_, ⟨?_, ?_⟩, ?_, noChar⟩
  · intro n K inst ζ μ hn h
    have row (i j : Fin n) : weylCoxeterMat n ζ μ i j = (ζ ^ (μ i % n)) ^ j.val := by
      rw [reducePow h.1, ← pow_mul, mul_comm]
      rfl
    have zero (hf : ¬ Function.Injective (fun i => μ i % n)) : weylCoxeterChar n ζ μ = 0 := by
      unfold Function.Injective at hf
      push Not at hf
      obtain ⟨i,j,e,ne⟩ := hf
      unfold weylCoxeterChar
      rw [Matrix.det_zero_of_row_eq ne (by funext k; rw [row, row, e]), zero_div]
    have sign (hf : Function.Injective (fun i => μ i % n)) :
        ∃ π : Equiv.Perm (Fin n), (∀ i, rhoWeight n (π i) = μ i % n) ∧
          weylCoxeterChar n ζ μ = ((Equiv.Perm.sign π : ℤ) : K) := by
      let f : Fin n → Fin n := fun i => ⟨μ i % n, Nat.mod_lt _ hn⟩
      have fi : Function.Injective f := fun _ _ e => hf (congrArg Fin.val e)
      let π := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)).trans Fin.revPerm
      have hr (i : Fin n) : rhoWeight n (π i) = μ i % n := by
        change n - 1 - (f i).rev.val = (f i).val
        rw [Fin.val_rev]
        omega
      refine ⟨π, hr, ?_⟩
      have hm : weylCoxeterMat n ζ μ =
          (weylCoxeterMat n ζ (rhoWeight n)).submatrix π id := by
        ext i j
        rw [row, Matrix.submatrix_apply, ← pow_mul, mul_comm]
        simp only [weylCoxeterMat, id_eq, hr]
      rw [weylCoxeterChar, hm, Matrix.det_permute]
      exact mul_div_cancel_right₀ _ (denom n K ζ hn h)
    refine ⟨zero, sign, ?_⟩
    by_cases hf : Function.Injective (fun i => μ i % n)
    · obtain ⟨π, _, he⟩ := sign hf
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [he, e]
    · exact Or.inl (zero hf)
  · intro n R inst ζ k hn h
    funext i
    let l : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single l]
    · simp only [coxeterShiftMat, l, if_true, one_mul, Pi.smul_apply, smul_eq_mul, fourierVec]
      rw [pow_mul, reducePow h, ← pow_mul, ← pow_add, add_mul, one_mul, add_comm]
    · intro j _ hj
      have ne : (i.val + 1) % n ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [coxeterShiftMat, ne]
    · simp
  · intro F inst t ht
    refine ⟨!![t,0;0,1], !![t⁻¹,0;0,1], ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, unip2, ht]
  · intro K inst h t
    have ne : (1 : K) - -1 ≠ 0 := sub_ne_zero.mpr h.symm
    simp only [weylCoxeterChar, weylCoxeterDenom, Matrix.det_fin_two, weylCoxeterMat,
      rhoWeight, Fin.val_zero, Fin.val_one, zero_mul, one_mul, pow_zero, mul_one]
    by_cases he : t % 2 = 0
    · have hp : (-1 : K)^t = 1 := (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero he)).neg_one_pow
      simp [he, pow_succ, hp]
      simpa using ne
    · have hp : (-1 : K)^t = -1 := (Nat.odd_iff.mpr (by omega : t % 2 = 1)).neg_one_pow
      simp [he, pow_succ, hp]
  · decide +kernel
  · decide +kernel
  · decide +kernel
