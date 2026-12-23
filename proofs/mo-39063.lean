import OMAStatements.S_mo_39063
import Mathlib
open OMA.S_mo_39063
open Matrix Finset Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise

namespace JacobiProof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma hpq {A : Matrix ι ι ℂ} (h : A.IsHermitian) (i j : ι) :
    star (A i j) = A j i := congr_fun (congr_fun h.eq j) i

lemma normstar (z : ℂ) : ‖star z‖ = ‖z‖ := by simp

lemma zstar (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℝ) := by
  rw [Complex.sq_norm]
  apply Complex.ext <;> simp [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring

lemma g_right (A : Matrix ι ι ℂ) (p q : ι) (h : p ≠ q) (c : ℝ) (s : ℂ) (i j : ι) :
    (A * givens p q c s) i j =
      if j = p then A i p * c - A i q * star s
      else if j = q then A i p * s + A i q * c else A i j := by
  by_cases jp : j = p
  · subst j
    rw [Matrix.mul_apply, if_pos rfl, ← Finset.sum_erase_add _ _ (Finset.mem_univ p),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ q⟩)]
    have H : ∑ x ∈ (univ.erase p).erase q, A i x * givens p q c s x p = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have xq := (mem_erase.mp hx).1
      have xp := (mem_erase.mp (mem_erase.mp hx).2).1
      simp [givens, xp, xq]
    rw [H]
    simp [givens, h.symm, sub_eq_add_neg, add_comm]
  · by_cases jq : j = q
    · subst j
      rw [Matrix.mul_apply, if_neg h.symm, if_pos rfl,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ q),
        ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ p⟩)]
      have H : ∑ x ∈ (univ.erase q).erase p, A i x * givens p q c s x q = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have xp := (mem_erase.mp hx).1
        have xq := (mem_erase.mp (mem_erase.mp hx).2).1
        simp [givens, h.symm, xp, xq]
      rw [H]
      simp [givens, h, h.symm]
    · simp [Matrix.mul_apply, givens, jp, jq, mul_ite, Finset.sum_ite_eq']

lemma g_left (A : Matrix ι ι ℂ) (p q : ι) (h : p ≠ q) (c : ℝ) (s : ℂ) (i j : ι) :
    ((givens p q c s)ᴴ * A) i j =
      if i = p then (c : ℂ) * A p j - s * A q j
      else if i = q then star s * A p j + (c : ℂ) * A q j else A i j := by
  have H := congr_fun (congr_fun (Matrix.conjTranspose_mul Aᴴ (givens p q c s)).symm i) j
  change ((givens p q c s)ᴴ * (Aᴴ)ᴴ) i j = star ((Aᴴ * givens p q c s) j i) at H
  rw [Matrix.conjTranspose_conjTranspose, g_right _ _ _ h] at H
  simpa only [apply_ite star, star_sub, star_add, star_mul', Matrix.conjTranspose_apply,
    star_star, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, mul_comm] using H

lemma jac_apply (A : Matrix ι ι ℂ) (p q : ι) (h : p ≠ q) (c : ℝ) (s : ℂ) (i j : ι) :
    jacobi A p q c s i j =
      if i = p then (c : ℂ) * (A * givens p q c s) p j - s * (A * givens p q c s) q j
      else if i = q then star s * (A * givens p q c s) p j +
        (c : ℂ) * (A * givens p q c s) q j else (A * givens p q c s) i j := by
  rw [jacobi, mul_assoc, g_left _ _ _ h]

lemma herm_jac {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (p q : ι) (c : ℝ) (s : ℂ) :
    (jacobi A p q c s).IsHermitian := by
  change (jacobi A p q c s)ᴴ = _
  simp [jacobi, Matrix.conjTranspose_mul, ha.eq, mul_assoc]

lemma unit_g (p q : ι) (h : p ≠ q) (c : ℝ) (s : ℂ)
    (hn : c ^ 2 + ‖s‖ ^ 2 = 1) :
    (givens p q c s)ᴴ * givens p q c s = 1 := by
  have H : (c : ℂ) ^ 2 + star s * s = 1 := by
    rw [zstar]
    exact_mod_cast hn
  ext i j
  rw [g_left _ _ _ h]
  by_cases ip : i = p
  · subst i
    by_cases jp : j = p
    · subst j
      simp [givens, Matrix.one_apply, h, h.symm]
      change (c : ℂ) * c + s * star s = 1
      linear_combination H
    · by_cases jq : j = q
      · subst j
        simp [givens, Matrix.one_apply, h, h.symm, mul_comm]
      · simp [givens, Matrix.one_apply, jp, Ne.symm jp, jq, Ne.symm jq, h, h.symm]
  · by_cases iq : i = q
    · subst i
      by_cases jp : j = p
      · subst j
        simp [givens, Matrix.one_apply, h, h.symm, mul_comm]
      · by_cases jq : j = q
        · subst j
          simp [givens, Matrix.one_apply, h, h.symm]
          change star s * s + (c : ℂ) * c = 1
          linear_combination H
        · simp [givens, Matrix.one_apply, jp, Ne.symm jp, jq, Ne.symm jq, h, h.symm]
    · by_cases jp : j = p
      · subst j
        simp [givens, Matrix.one_apply, ip, iq]
      · by_cases jq : j = q
        · subst j
          simp [givens, Matrix.one_apply, ip, iq, h.symm]
        · simp [givens, Matrix.one_apply, ip, iq, jp, jq]

lemma char_jac (A : Matrix ι ι ℂ) (p q : ι) (h : p ≠ q) (c : ℝ) (s : ℂ)
    (hn : c ^ 2 + ‖s‖ ^ 2 = 1) : (jacobi A p q c s).charpoly = A.charpoly := by
  have hu := mul_eq_one_comm.mp (unit_g p q h c s hn)
  rw [jacobi, Matrix.charpoly_mul_comm, ← mul_assoc, hu, one_mul]


lemma corners (A : Matrix ι ι ℂ) (p q : ι) (h : p ≠ q) (c : ℝ) (s : ℂ) :
    let B := jacobi A p q c s
    B p p = (c : ℂ) * (A p p * c - A p q * star s) -
      s * (A q p * c - A q q * star s) ∧
    B q q = star s * (A p p * s + A p q * c) +
      (c : ℂ) * (A q p * s + A q q * c) ∧
    B p q = (c : ℂ) * (A p p * s + A p q * c) -
      s * (A q p * s + A q q * c) ∧
    B q p = star s * (A p p * c - A p q * star s) +
      (c : ℂ) * (A q p * c - A q q * star s) := by
  dsimp
  simp only [jac_apply _ _ _ h, g_right _ _ _ h, if_pos rfl, if_neg h.symm, if_true]
  exact ⟨rfl, rfl, trivial, rfl⟩

lemma real_diag {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (i : ι) :
    ((A i i).re : ℂ) = A i i := by
  have H := congrArg Complex.im (hpq ha i i)
  apply Complex.ext <;> simp [Complex.star_def] at H ⊢
  linarith

lemma diag_sq {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (i : ι) :
    (↑(‖A i i‖ ^ 2) : ℂ) = A i i ^ 2 := by rw [← zstar, hpq ha, pow_two]

lemma energy_active {A : Matrix ι ι ℂ} (ha : A.IsHermitian)
    (p q : ι) (h : p ≠ q) (c : ℝ) (s : ℂ) (hn : c ^ 2 + ‖s‖ ^ 2 = 1)
    (hz : jacobi A p q c s p q = 0) :
    ‖jacobi A p q c s p p‖ ^ 2 + ‖jacobi A p q c s q q‖ ^ 2 =
      ‖A p p‖ ^ 2 + ‖A q q‖ ^ 2 + 2 * ‖A p q‖ ^ 2 := by
  let B := jacobi A p q c s
  have hb : B.IsHermitian := herm_jac ha _ _ _ _
  have H : (c : ℂ)^2 + star s * s = 1 := by rw [zstar]; exact_mod_cast hn
  have E : B p p ^ 2 + B q q ^ 2 + 2 * (B p q * B q p) =
      A p p ^ 2 + A q q ^ 2 + 2 * (A p q * A q p) := by
    obtain ⟨e₁,e₂,e₃,e₄⟩ := corners A p q h c s
    change B p p = _ at e₁
    change B q q = _ at e₂
    change B p q = _ at e₃
    change B q p = _ at e₄
    calc
      _ = ((c : ℂ)^2 + star s * s)^2 *
          (A p p ^ 2 + A q q ^ 2 + 2 * (A p q * A q p)) := by
            rw [e₁,e₂,e₃,e₄]
            ring
      _ = _ := by rw [H]; ring
  change B p q = 0 at hz
  rw [hz, zero_mul, mul_zero, add_zero, ← diag_sq hb, ← diag_sq hb,
    ← diag_sq ha, ← diag_sq ha, ← hpq ha p q, mul_comm (A p q), zstar] at E
  exact_mod_cast E

lemma trace_energy {A : Matrix ι ι ℂ} (ha : A.IsHermitian) :
    (A * A).trace = ↑(offSq A + ∑ i, ‖A i i‖ ^ 2) := by
  have H (i j : ι) : A i j * A j i = ↑(‖A i j‖ ^ 2) := by
    rw [← hpq ha i j, mul_comm, zstar]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, H, offSq, Complex.ofReal_add,
    Complex.ofReal_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [if_true, Complex.ofReal_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]

lemma trace_jac (A : Matrix ι ι ℂ) (p q : ι) (h : p ≠ q) (c : ℝ) (s : ℂ)
    (hn : c ^ 2 + ‖s‖ ^ 2 = 1) :
    (jacobi A p q c s * jacobi A p q c s).trace = (A * A).trace := by
  let G := givens p q c s
  have hG : G * Gᴴ = 1 := mul_eq_one_comm.mp (unit_g p q h c s hn)
  change ((Gᴴ * A * G) * (Gᴴ * A * G)).trace = _
  rw [Matrix.trace_mul_comm (Gᴴ * A * G) (Gᴴ * A * G)]
  rw [show (Gᴴ * A * G) * (Gᴴ * A * G) = Gᴴ * (A * A) * G by
    calc
      _ = Gᴴ * (A * ((G * Gᴴ) * (A * G))) := by simp only [mul_assoc]
      _ = _ := by rw [hG, one_mul, mul_assoc, mul_assoc]]
  rw [Matrix.trace_mul_comm, ← mul_assoc, hG, one_mul]

lemma energy {A : Matrix ι ι ℂ} (ha : A.IsHermitian)
    (p q : ι) (h : p ≠ q) (c : ℝ) (s : ℂ) (hn : c ^ 2 + ‖s‖ ^ 2 = 1)
    (hz : jacobi A p q c s p q = 0) :
    offSq (jacobi A p q c s) = offSq A - 2 * ‖A p q‖ ^ 2 := by
  let B := jacobi A p q c s
  have hb : B.IsHermitian := herm_jac ha _ _ _ _
  have he := trace_jac A p q h c s hn
  change (B * B).trace = _ at he
  rw [trace_energy hb, trace_energy ha] at he
  have he' : offSq B + ∑ i, ‖B i i‖ ^ 2 = offSq A + ∑ i, ‖A i i‖ ^ 2 := by
    exact_mod_cast he
  have hd := energy_active ha p q h c s hn hz
  have heq : ∑ i ∈ (univ.erase p).erase q, ‖B i i‖ ^ 2 =
      ∑ i ∈ (univ.erase p).erase q, ‖A i i‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have iq := (mem_erase.mp hi).1
    have ip := (mem_erase.mp (mem_erase.mp hi).2).1
    change ‖jacobi A p q c s i i‖ ^ 2 = _
    simp only [jac_apply _ _ _ h, g_right _ _ _ h, if_neg ip, if_neg iq]
  rw [← Finset.sum_erase_add _ _ (mem_univ p),
    ← Finset.sum_erase_add _ _ (mem_erase.mpr ⟨h.symm, mem_univ q⟩),
    ← Finset.sum_erase_add _ _ (mem_univ p),
    ← Finset.sum_erase_add _ _ (mem_erase.mpr ⟨h.symm, mem_univ q⟩), heq] at he'
  change ‖B p p‖ ^ 2 + ‖B q q‖ ^ 2 = _ at hd
  change offSq B = _
  linarith

lemma scalar_angle (r d : ℝ) (hr : 0 ≤ r) :
    ∃ t : ℝ, |t| ≤ 1 ∧ r * (1 - t^2) + d*t = 0 := by
  let f (x : ℝ) := r * x^2 + |d| * x - r
  have hf : Continuous f := by unfold f; fun_prop
  have hm : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    constructor <;> dsimp [f]
    · simpa using hr
    · simpa using abs_nonneg d
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hm
  have hu₀ : 0 ≤ u := hu.1
  have hu₁ : u ≤ 1 := hu.2
  change r * u^2 + |d| * u - r = 0 at he
  by_cases hd : 0 ≤ d
  · rw [abs_of_nonneg hd] at he
    refine ⟨-u, by simpa [abs_of_nonneg hu₀], ?_⟩
    nlinarith
  · rw [abs_of_nonpos (le_of_not_ge hd)] at he
    refine ⟨u, by simpa [abs_of_nonneg hu₀], ?_⟩
    nlinarith

lemma rotation {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (p q : ι) (h : p ≠ q) :
    ∃ c : ℝ, ∃ s : ℂ, 0 < c ∧ c ≤ 1 ∧ ‖s‖ ≤ c ∧ c^2 + ‖s‖^2 = 1 ∧
      jacobi A p q c s p q = 0 := by
  by_cases hz : A p q = 0
  · exact ⟨1, 0, by norm_num, le_rfl, by simp, by simp,
      by rw [(corners A p q h 1 0).2.2.1]; simp [hz]⟩
  let r := ‖A p q‖
  let d := (A p p).re - (A q q).re
  have hr : 0 < r := norm_pos_iff.mpr hz
  obtain ⟨t, ht, he⟩ := scalar_angle r d hr.le
  let c := (Real.sqrt (1 + t^2))⁻¹
  let s := (↑(c*t) : ℂ) * (A p q / (r : ℂ))
  have hsqrt : 0 < Real.sqrt (1 + t^2) := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < c := inv_pos.mpr hsqrt
  have hc₂ : c^2 * (1+t^2) = 1 := by
    dsimp [c]
    calc
      _ = ((Real.sqrt (1 + t^2))⁻¹ * Real.sqrt (1 + t^2))^2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ = _ := by rw [inv_mul_cancel₀ hsqrt.ne', one_pow]
  have hs : ‖s‖ = c * |t| := by
    have H : ‖A p q‖ / ‖(r : ℂ)‖ = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact div_self hr.ne'
    rw [show ‖s‖ = ‖(↑(c*t) : ℂ)‖ * (‖A p q‖ / ‖(r : ℂ)‖) by simp only [s, norm_mul, norm_div], H, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  have hN : c^2 + ‖s‖^2 = 1 := by rw [hs, mul_pow, sq_abs]; nlinarith
  refine ⟨c, s, hc, by nlinarith [sq_nonneg ‖s‖], by rw [hs]; exact mul_le_of_le_one_right hc.le ht, hN, ?_⟩
  rw [(corners A p q h c s).2.2.1]
  have hD : (d : ℂ) = A p p - A q q := by
    simp only [d, Complex.ofReal_sub, real_diag ha]
  have hE : (r : ℂ) * (1 - (t : ℂ)^2) + (d : ℂ)*(t : ℂ) = 0 := by exact_mod_cast he
  have hR : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hZ : A q p * A p q = (r : ℂ)^2 := by
    rw [← hpq ha p q, zstar]
    push_cast
    rfl
  change _ = 0
  simp only [s, Complex.ofReal_mul]
  field_simp
  linear_combination ((c : ℂ)^2 * A p q * (r : ℂ)) * hE -
    ((c : ℂ)^2 * (t : ℂ)^2 * A p q) * hZ -
    ((c : ℂ)^2 * (t : ℂ) * A p q * (r : ℂ)) * hD

lemma traj_exists (n : ℕ) (hn : 2 ≤ n) (A₀ : Matrix (Fin n) (Fin n) ℂ)
    (ha : A₀.IsHermitian) : ∃ T : StandardJacobiTrajectory n, T.matrix 0 = A₀ := by
  classical
  let M := {A : Matrix (Fin n) (Fin n) ℂ // A.IsHermitian}
  have hp (A : M) : ∃ e : UpperPair n, ∀ i j, i ≠ j →
      ‖A.val i j‖ ≤ ‖A.val e.val.1 e.val.2‖ := by
    let x : UpperPair n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change 0 < 1; omega⟩
    obtain ⟨e, _, he⟩ := Finset.exists_max_image (univ : Finset (UpperPair n))
      (fun e => ‖A.val e.val.1 e.val.2‖) ⟨x, mem_univ x⟩
    refine ⟨e, fun i j hij => ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact he ⟨(i,j),h⟩ (mem_univ _)
    · rw [← hpq A.property j i, normstar]
      exact he ⟨(j,i),h⟩ (mem_univ _)
  choose p hp using hp
  have hr (A : M) := rotation A.property (p A).val.1 (p A).val.2 (ne_of_lt (p A).property)
  choose c s hc hc₁ hs hN hz using hr
  let step (A : M) : M := ⟨jacobi A.val (p A).val.1 (p A).val.2 (c A) (s A),
    herm_jac A.property _ _ _ _⟩
  let seq : ℕ → M := fun k => Nat.rec ⟨A₀, ha⟩ (fun _ A => step A) k
  exact ⟨⟨fun k => (seq k).val, p ∘ seq, c ∘ seq, s ∘ seq, ha, fun k => hc _,
    fun k => hc₁ _, fun k => hs _, fun k => hN _, fun _ => rfl, fun k => hz _,
    fun k => hp _⟩, rfl⟩

variable {n : ℕ} (T : StandardJacobiTrajectory n)

lemma piv_ne (k : ℕ) : (T.pivot k).val.1 ≠ (T.pivot k).val.2 :=
  ne_of_lt (T.pivot k).property

lemma traj_herm (k : ℕ) : (T.matrix k).IsHermitian := by
  induction k with
  | zero => exact T.initial_hermitian
  | succ k ih => rw [T.update]; exact herm_jac ih _ _ _ _

lemma traj_char (k : ℕ) : (T.matrix k).charpoly = (T.matrix 0).charpoly := by
  induction k with
  | zero => rfl
  | succ k ih => rw [T.update, char_jac _ _ _ (piv_ne T k) _ _ (T.normalized k), ih]

lemma off_nonneg (A : Matrix ι ι ℂ) : 0 ≤ offSq A := by
  unfold offSq
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> positivity

lemma err_sq (A : Matrix ι ι ℂ) : error A ^ 2 = offSq A := Real.sq_sqrt (off_nonneg A)

lemma err_nonneg (A : Matrix ι ι ℂ) : 0 ≤ error A := Real.sqrt_nonneg _

lemma entry_err (A : Matrix ι ι ℂ) {i j : ι} (h : i ≠ j) : ‖A i j‖ ≤ error A := by
  have H (i j : ι) : 0 ≤ if i = j then (0 : ℝ) else ‖A i j‖ ^ 2 := by
    split <;> positivity
  have ha := Finset.single_le_sum (fun j (_ : j ∈ (univ : Finset ι)) => H i j) (mem_univ j)
  have hb := Finset.single_le_sum (fun x (_ : x ∈ (univ : Finset ι)) =>
    sum_nonneg (s := (univ : Finset ι)) fun y _ => H x y) (mem_univ i)
  rw [if_neg h] at ha
  have hh := ha.trans hb
  change ‖A i j‖ ^ 2 ≤ offSq A at hh
  rw [← err_sq] at hh
  nlinarith [err_nonneg A, norm_nonneg (A i j)]

lemma off_bound (A : Matrix (Fin n) (Fin n) ℂ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i j, i ≠ j → ‖A i j‖ ≤ u) : offSq A ≤ (n : ℝ)^2 * u^2 := by
  unfold offSq
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, u^2 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      split_ifs with hij
      · positivity
      · nlinarith [h i j hij, norm_nonneg (A i j)]
    _ = _ := by simp; ring

lemma err_bound (A : Matrix (Fin n) (Fin n) ℂ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i j, i ≠ j → ‖A i j‖ ≤ u) : error A ≤ n * u := by
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity, by rw [mul_pow]; exact off_bound A hu h⟩

lemma off_step (k : ℕ) : offSq (T.matrix (k+1)) =
    offSq (T.matrix k) - 2 * ‖T.matrix k (T.pivot k).val.1 (T.pivot k).val.2‖^2 := by
  have hz := T.annihilated k
  rw [T.update] at hz
  rw [T.update, energy (traj_herm T k) _ _ (piv_ne T k) _ _ (T.normalized k) hz]

lemma err_anti : Antitone (fun k => error (T.matrix k)) := by
  apply antitone_nat_of_succ_le
  intro k
  apply Real.sqrt_le_sqrt
  rw [off_step]
  linarith [sq_nonneg ‖T.matrix k (T.pivot k).val.1 (T.pivot k).val.2‖]

lemma off_limit (hn : 3 ≤ n) : Tendsto (fun k => offSq (T.matrix k)) atTop (𝓝 0) := by
  let a := (n : ℝ)^2
  let r := 1 - 2/a
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; positivity
  have hr₀ : 0 ≤ r := by
    dsimp [r]
    have h : 2 / a ≤ 1 := (div_le_iff₀ ha).2 (by dsimp [a]; nlinarith)
    linarith
  have hr₁ : r < 1 := sub_lt_self _ (div_pos (by norm_num) ha)
  have hstep (k : ℕ) : offSq (T.matrix (k+1)) ≤ r * offSq (T.matrix k) := by
    let u := ‖T.matrix k (T.pivot k).val.1 (T.pivot k).val.2‖
    have hu : offSq (T.matrix k) ≤ a * u^2 := off_bound _ (norm_nonneg _) (T.maximal k)
    have h : offSq (T.matrix k) / a ≤ u^2 := (div_le_iff₀ ha).2 (by linarith only [hu])
    rw [off_step]
    change offSq (T.matrix k) - 2 * u^2 ≤ r * offSq (T.matrix k)
    dsimp [r]
    linarith only [h, show (1 - 2 / a) * offSq (T.matrix k) =
      offSq (T.matrix k) - 2 * (offSq (T.matrix k) / a) by ring]
  have hiter (k : ℕ) : offSq (T.matrix k) ≤ r^k * offSq (T.matrix 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ']; exact (hstep k).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hr₀)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun k => r^k * offSq (T.matrix 0)) atTop (𝓝 0) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const (offSq (T.matrix 0)))
  · intro k; exact off_nonneg _
  · exact hiter

lemma err_limit (hn : 3 ≤ n) : Tendsto (fun k => error (T.matrix k)) atTop (𝓝 0) := by
  rw [← Real.sqrt_zero]
  exact (Real.continuous_sqrt.tendsto 0).comp (off_limit T hn)

lemma total_invariant (k : ℕ) : offSq (T.matrix k) + ∑ i, ‖T.matrix k i i‖ ^ 2 =
    offSq (T.matrix 0) + ∑ i, ‖T.matrix 0 i i‖ ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have H := trace_jac (T.matrix k) _ _ (piv_ne T k) _ _ (T.normalized k)
    rw [← T.update, trace_energy (traj_herm T (k+1)), trace_energy (traj_herm T k)] at H
    exact (Complex.ofReal_injective H).trans ih

lemma matrix_bound (k : ℕ) :
    ‖T.matrix k‖ ≤ Real.sqrt (offSq (T.matrix 0) + ∑ i, ‖T.matrix 0 i i‖ ^ 2) := by
  let R := Real.sqrt (offSq (T.matrix 0) + ∑ i, ‖T.matrix 0 i i‖ ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  change ‖(T.matrix k : Fin n → Fin n → ℂ)‖ ≤ R
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro i
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro j
  by_cases h : i = j
  · subst j
    apply (Real.le_sqrt (norm_nonneg _) (add_nonneg (off_nonneg _) (sum_nonneg fun j _ => sq_nonneg _))).2
    rw [← total_invariant T k]
    have hh := Finset.single_le_sum (fun j (_ : j ∈ (univ : Finset (Fin n))) =>
      sq_nonneg ‖T.matrix k j j‖) (mem_univ i)
    linarith [off_nonneg (T.matrix k)]
  · apply (entry_err _ h).trans
    apply Real.sqrt_le_sqrt
    rw [← total_invariant T k]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => sq_nonneg _)

lemma gap_pair (hn : 3 ≤ n) (hsep : (T.matrix 0).charpoly.Separable)
    (i j : Fin n) (hij : i ≠ j) :
    ∃ δ > 0, ∀ᶠ k in atTop, δ ≤ ‖T.matrix k i i - T.matrix k j j‖ := by
  classical
  by_contra! h
  have H (m : ℕ) : ∃ k ≥ m, ‖T.matrix k i i - T.matrix k j j‖ < 1 / ((m : ℝ)+1) := by
    have hpos : 0 < 1 / ((m : ℝ)+1) := by positivity
    obtain ⟨k, hk, hkm⟩ := ((h _ hpos).and_eventually (eventually_ge_atTop m)).exists
    exact ⟨k, hkm, hk⟩
  choose f hfm hfd using H
  let R := Real.sqrt (offSq (T.matrix 0) + ∑ i, ‖T.matrix 0 i i‖ ^ 2)
  obtain ⟨A, _, g, hg, hA⟩ := (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℂ) R).tendsto_subseq
    (x := fun m => T.matrix (f m)) (fun m => by simpa [Metric.mem_closedBall, dist_zero_right, R] using matrix_bound T (f m))
  have hf : Tendsto f atTop atTop := tendsto_atTop.2 fun m => eventually_atTop.2 ⟨m, fun k hk => hk.trans (hfm k)⟩
  have hjk (a b : Fin n) : Tendsto (fun m => T.matrix (f (g m)) a b) atTop (𝓝 (A a b)) :=
    (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hA) a)) b
  have hd : A i i = A j j := by
    have ht := ((hjk i i).sub (hjk j j)).norm
    have he : Tendsto (fun m => ‖T.matrix (f m) i i - T.matrix (f m) j j‖) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun m : ℕ => 1 / ((m : ℝ)+1)) atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
      · intro m; positivity
      · exact fun m => (hfd m).le
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique ht (he.comp hg.tendsto_atTop)))
  have ha_diag : A = Matrix.diagonal (fun a => A a a) := by
    ext a b
    by_cases hab : a = b
    · subst b; simp
    · rw [Matrix.diagonal_apply_ne _ hab]
      have he := ((err_limit T hn).comp hf).comp hg.tendsto_atTop
      have hh : Tendsto (fun m => ‖T.matrix (f (g m)) a b‖) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
          (fun m => norm_nonneg _) (fun m => entry_err _ hab)
      exact norm_eq_zero.mp (tendsto_nhds_unique (hjk a b).norm hh)
  have hchar : A.charpoly = (T.matrix 0).charpoly := by
    apply Polynomial.funext
    intro x
    simp only [Matrix.eval_charpoly]
    have H : Tendsto (fun m => ((Matrix.scalar (Fin n) x) - T.matrix (f (g m))).det)
        atTop (𝓝 (((Matrix.scalar (Fin n) x) - A).det)) :=
      (continuous_id.matrix_det.tendsto _).comp (tendsto_const_nhds.sub hA)
    have heq (m : ℕ) : ((Matrix.scalar (Fin n) x) - T.matrix (f (g m))).det =
        ((Matrix.scalar (Fin n) x) - T.matrix 0).det := by
      simp only [← Matrix.eval_charpoly, traj_char]
    simp only [heq] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  have hs : Squarefree A.charpoly := hchar ▸ hsep.squarefree
  rw [ha_diag, Matrix.charpoly_diagonal] at hs
  have hv := Finset.prod_dvd_prod_of_subset ({i,j} : Finset (Fin n)) univ
    (fun a => Polynomial.X - Polynomial.C (A a a)) (subset_univ _)
  rw [Finset.prod_insert (by simpa using hij), Finset.prod_singleton, ← hd] at hv
  have hunit := hs _ hv
  exact Polynomial.not_isUnit_X_sub_C _ hunit

lemma gap_all (hn : 3 ≤ n) (hsep : (T.matrix 0).charpoly.Separable) :
    ∃ δ > 0, ∀ᶠ k in atTop, ∀ i j, i ≠ j → δ ≤ ‖T.matrix k i i - T.matrix k j j‖ := by
  classical
  have H (i j : Fin n) : ∃ δ > 0, ∀ᶠ k in atTop, i ≠ j → δ ≤ ‖T.matrix k i i - T.matrix k j j‖ := by
    by_cases h : i = j
    · exact ⟨1, zero_lt_one, Eventually.of_forall (fun _ hn => (hn h).elim)⟩
    · obtain ⟨d, hd, he⟩ := gap_pair T hn hsep i j h
      exact ⟨d, hd, he.mono (fun _ hk _ => hk)⟩
  choose d hd he using H
  let S := (univ : Finset (Fin n × Fin n))
  have hS : S.Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), mem_univ _⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image S (fun p => d p.1 p.2) hS
  refine ⟨d p.1 p.2, hd _ _, ?_⟩
  have hh : ∀ᶠ k in atTop, ∀ i j, i ≠ j → d i j ≤ ‖T.matrix k i i - T.matrix k j j‖ := by
    simpa only [eventually_all] using he
  exact hh.mono (fun _ hk i j hij => (hp (i,j) (mem_univ _)).trans (hk i j hij))

lemma sine_bound (k : ℕ) {δ : ℝ} (hd : 0 < δ)
    (hg : δ ≤ ‖T.matrix k (T.pivot k).val.1 (T.pivot k).val.1 -
      T.matrix k (T.pivot k).val.2 (T.pivot k).val.2‖) :
    ‖T.sine k‖ ≤ (2 / δ) * error (T.matrix k) := by
  let A := T.matrix k
  let p := (T.pivot k).val.1
  let q := (T.pivot k).val.2
  let c := T.cosine k
  let s := T.sine k
  have hn := T.normalized k
  change c^2 + ‖s‖^2 = 1 at hn
  have hc : 0 < c := T.cosine_pos k
  have hs : ‖s‖ ≤ c := T.small_angle k
  have hc' : (1:ℝ) ≤ 2*c := by
    have H := mul_nonneg (sub_nonneg.mpr hs) (add_nonneg hc.le (norm_nonneg s))
    nlinarith
  have hz := T.annihilated k
  rw [T.update, (corners A p q (piv_ne T k) c s).2.2.1] at hz
  have hE : (c : ℂ)*s*(A p p - A q q) = s^2*A q p - (c : ℂ)^2*A p q := by
    linear_combination hz
  have hstar : star (A p q) = A q p := hpq (traj_herm T k) p q
  have hR : c * ‖s‖ * ‖A p p - A q q‖ ≤ ‖A p q‖ := by
    calc
      _ = ‖(c : ℂ)*s*(A p p - A q q)‖ := by rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      _ ≤ ‖s^2*A q p‖ + ‖(c : ℂ)^2*A p q‖ := by rw [hE]; exact norm_sub_le _ _
      _ = _ := by
        rw [norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hc, ← hstar, normstar, ← add_mul, add_comm (‖s‖^2), hn, one_mul]
  change ‖s‖ ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  have h1 := mul_le_mul_of_nonneg_left hg (mul_nonneg hc.le (norm_nonneg s))
  have h2 := mul_le_mul_of_nonneg_right hc' (mul_nonneg (norm_nonneg s) hd.le)
  have h3 := entry_err A (piv_ne T k)
  change ‖A p q‖ ≤ _ at h3
  nlinarith only [h1, h2, hR, h3]

lemma entry_step (k : ℕ) (i j : Fin n) (hij : i ≠ j) :
    ‖T.matrix (k+1) i j‖ ≤ ‖T.matrix k i j‖ + ‖T.sine k‖ * error (T.matrix k) := by
  let A := T.matrix k
  let B := T.matrix (k+1)
  let p := (T.pivot k).val.1
  let q := (T.pivot k).val.2
  let c := T.cosine k
  let s := T.sine k
  have hpq' : p ≠ q := piv_ne T k
  have hb : B = jacobi A p q c s := T.update k
  have hc : ‖(c : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (T.cosine_pos k)]; exact T.cosine_le_one k
  have hf (i j : Fin n) (ip : i ≠ p) (iq : i ≠ q) :
      ‖B i j‖ ≤ ‖A i j‖ + ‖s‖ * error A := by
    rw [hb, jac_apply _ _ _ hpq', if_neg ip, if_neg iq, g_right _ _ _ hpq']
    by_cases jp : j = p
    · subst j
      rw [if_pos rfl]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, normstar]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hc)
        (by rw [mul_comm ‖A i q‖]; exact mul_le_mul_of_nonneg_left (entry_err _ iq) (norm_nonneg _))
    · rw [if_neg jp]
      by_cases jq : j = q
      · subst j
        rw [if_pos rfl]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, add_comm]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hc)
          (by rw [mul_comm ‖A i p‖]; exact mul_le_mul_of_nonneg_left (entry_err _ ip) (norm_nonneg _))
      · rw [if_neg jq]
        exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (err_nonneg _))
  change ‖B i j‖ ≤ ‖A i j‖ + ‖s‖ * error A
  by_cases hi : i ≠ p ∧ i ≠ q
  · exact hf i j hi.1 hi.2
  by_cases hj : j ≠ p ∧ j ≠ q
  · have hB : star (B j i) = B i j := hpq (traj_herm T (k+1)) j i
    have hA : star (A j i) = A i j := hpq (traj_herm T k) j i
    rw [← hB, ← hA, normstar, normstar]
    exact hf j i hj.1 hj.2
  have hi' : i = p ∨ i = q := by by_cases h : i = p; exact Or.inl h; exact Or.inr (by by_contra h'; exact hi ⟨h,h'⟩)
  have hj' : j = p ∨ j = q := by by_cases h : j = p; exact Or.inl h; exact Or.inr (by by_contra h'; exact hj ⟨h,h'⟩)
  have hz : B p q = 0 := T.annihilated k
  have hz' : B q p = 0 := by
    have H := hpq (traj_herm T (k+1)) p q
    change star (B p q) = B q p at H
    simpa [hz] using H.symm
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact (hij rfl).elim
  · rw [hz, norm_zero]; exact add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (err_nonneg _))
  · rw [hz', norm_zero]; exact add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (err_nonneg _))
  · exact (hij rfl).elim

lemma upper_card (n : ℕ) : Fintype.card (UpperPair n) ≤ n.choose 2 := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard 2
  let f (e : UpperPair n) : S := ⟨{e.val.1,e.val.2}, by
    apply Finset.mem_powersetCard.mpr
    exact ⟨subset_univ _, by simp [ne_of_lt e.property]⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    have hh : ({x.val.1,x.val.2} : Finset (Fin n)) = {y.val.1,y.val.2} :=
      congrArg Subtype.val he
    have h₁ : x.val.1 ∈ ({y.val.1,y.val.2} : Finset (Fin n)) := by rw [← hh]; simp
    have h₂ : x.val.2 ∈ ({y.val.1,y.val.2} : Finset (Fin n)) := by rw [← hh]; simp
    simp only [mem_insert, mem_singleton] at h₁ h₂
    have hx := x.property
    have hy := y.property
    apply Subtype.ext
    apply Prod.ext <;> omega
  have hh := Fintype.card_le_of_injective f hf
  simpa [S, Finset.card_powersetCard] using hh

lemma block (hn : 3 ≤ n) (hsep : (T.matrix 0).charpoly.Separable) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      error (T.matrix (k + (n.choose 2 - 1))) ≤ C * error (T.matrix k)^2 := by
  let m := n.choose 2 - 1
  have hN : 3 ≤ n.choose 2 := (show 3 ≤ (3:ℕ).choose 2 by decide).trans (Nat.choose_le_choose 2 hn)
  obtain ⟨δ, hd, hg⟩ := gap_all T hn hsep
  obtain ⟨K, hK⟩ := eventually_atTop.1 hg
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  refine ⟨(n:ℝ) * (m * (2/δ)), by positivity, eventually_atTop.2 ⟨K+1, ?_⟩⟩
  intro k hk
  let E := error (T.matrix k)
  let D := (2/δ) * E^2
  have hD : 0 ≤ D := by positivity
  have hstep (l : ℕ) (hl : k ≤ l) (i j : Fin n) (hij : i ≠ j) :
      ‖T.matrix (l+1) i j‖ ≤ ‖T.matrix l i j‖ + D := by
    apply (entry_step T l i j hij).trans
    apply add_le_add_right
    have hS := sine_bound T l hd (hK l (by omega) _ _ (piv_ne T l))
    have hE := err_anti T hl
    have he : 0 ≤ error (T.matrix l) := err_nonneg _
    apply (mul_le_mul_of_nonneg_right hS he).trans
    change (2/δ) * error (T.matrix l) * error (T.matrix l) ≤ (2/δ) * E^2
    rw [mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hE 2) (by positivity)
  have hiter (l : ℕ) (hl : k ≤ l) (i j : Fin n) (hij : i ≠ j) (a : ℕ) :
      ‖T.matrix (l+a) i j‖ ≤ ‖T.matrix l i j‖ + a*D := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hh := hstep (l+a) (by omega) i j hij
      push_cast
      rw [← Nat.add_assoc]
      linarith only [hh, ih]
  let f (a : Fin (m+2)) := T.pivot (k-1+a.val)
  have hnot : ¬ Function.Injective f := by
    intro h
    have hh := (Fintype.card_le_of_injective f h).trans (upper_card n)
    simp only [Fintype.card_fin] at hh
    dsimp [m] at hh
    omega
  obtain ⟨a,b,hab,heq⟩ : ∃ a b : Fin (m+2), a < b ∧ f a = f b := by
    rw [Function.Injective] at hnot
    push_neg at hnot
    obtain ⟨a,b,he,hne⟩ := hnot
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a,b,h,he⟩
    · exact ⟨b,a,h,he.symm⟩
  let l := k-1+a.val
  let u := k-1+b.val
  have hku : k ≤ l+1 := by dsimp [l]; omega
  have hlu : l+1 ≤ u := by dsimp [l,u]; omega
  have hum : u ≤ k+m := by have := b.isLt; dsimp [u]; omega
  let p := (T.pivot l).val.1
  let q := (T.pivot l).val.2
  have hz : T.matrix (l+1) p q = 0 := T.annihilated l
  have hp := hiter (l+1) hku p q (piv_ne T l) (u-(l+1))
  rw [Nat.add_sub_of_le hlu, hz, norm_zero, zero_add] at hp
  have hmp : (↑(u-(l+1)) : ℝ) ≤ m := by exact_mod_cast (show u-(l+1) ≤ m by omega)
  have hp' : ‖T.matrix u p q‖ ≤ m*D := hp.trans (mul_le_mul_of_nonneg_right hmp hD)
  have hu : error (T.matrix u) ≤ (n:ℝ) * (m*D) := by
    apply err_bound _ (by positivity)
    intro i j hij
    change T.pivot l = T.pivot u at heq
    simpa only [← heq] using (T.maximal u i j hij).trans (show _ ≤ m*D by rw [← heq]; exact hp')
  exact (err_anti T hum).trans (by simpa only [D, ← mul_assoc] using hu)

lemma order_bound (e : ℕ → ℝ) (he₀ : ∀ k, 0 ≤ e k) (he₁ : Antitone e)
    (he₂ : Tendsto e atTop (𝓝 0)) {m : ℕ} (hm : 0 < m)
    {C : ℝ} (hC : 0 < C) (hquad : ∀ᶠ k in atTop, e (k+m) ≤ C * e k ^ 2) :
    HasROrderAtLeast e ((2 : ℝ) ^ (m : ℝ)⁻¹) := by
  let r := (2 : ℝ) ^ (m : ℝ)⁻¹
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (inv_pos.mpr hm')
  have hr₀ : 0 < r := lt_trans zero_lt_one hr
  have hrm : r^m = 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      inv_mul_cancel₀ hm'.ne', Real.rpow_one]
  have hsmall : ∀ᶠ k in atTop, C * e k ≤ Real.exp (-1) := by
    have H := (tendsto_const_nhds (x := C)).mul he₂
    rw [mul_zero] at H
    exact (H.eventually (gt_mem_nhds (Real.exp_pos (-1)))).mono (fun _ h => le_of_lt h)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hquad.and hsmall)
  have hiter (q : ℕ) : C * e (K+m*q) ≤ Real.exp (-((2 : ℝ)^q)) := by
    induction q with
    | zero => simpa using (hK K le_rfl).2
    | succ q ih =>
      have h := (hK (K+m*q) (by omega)).1
      rw [Nat.mul_succ, ← Nat.add_assoc]
      calc
        _ ≤ (C * e (K+m*q))^2 := by
          calc
            _ ≤ C * (C * e (K+m*q)^2) := mul_le_mul_of_nonneg_left h hC.le
            _ = _ := by ring
        _ ≤ (Real.exp (-((2:ℝ)^q)))^2 := pow_le_pow_left₀ (mul_nonneg hC.le (he₀ _)) ih 2
        _ = _ := by rw [pow_two (Real.exp _), ← Real.exp_add, pow_succ]; congr 1; ring
  refine ⟨hr, C⁻¹, (r^(K+m))⁻¹, inv_pos.mpr hC, inv_pos.mpr (pow_pos hr₀ _), K, ?_⟩
  intro k hk
  let q := (k-K)/m
  have hdiv := Nat.div_add_mod (k-K) m
  have hmod := Nat.mod_lt (k-K) hm
  change m*q+(k-K)%m = k-K at hdiv
  have hlow : K+m*q ≤ k := by omega
  have hhigh : k ≤ (K+m)+m*q := by omega
  have hpow : r^k ≤ r^(K+m) * (2:ℝ)^q := by
    calc
      _ ≤ r^((K+m)+m*q) := pow_le_pow_right₀ hr.le hhigh
      _ = _ := by rw [pow_add, pow_mul, hrm]
  have hpow' : (r^(K+m))⁻¹ * r^k ≤ (2:ℝ)^q := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (pow_pos hr₀ _)).2 (by simpa only [mul_comm] using hpow)
  have hE : C * e k ≤ Real.exp (-((r^(K+m))⁻¹ * r^k)) := by
    exact (mul_le_mul_of_nonneg_left (he₁ hlow) hC.le).trans
      ((hiter q).trans (Real.exp_le_exp.mpr (neg_le_neg hpow')))
  have hh := mul_le_mul_of_nonneg_left hE (inv_pos.mpr hC).le
  rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at hh
  simpa only [neg_mul] using hh

end JacobiProof

open JacobiProof

theorem OMA.solution : type_of% @OMA.S_mo_39063.main := by
  constructor
  · exact traj_exists
  · intro n hn T hs
    obtain ⟨C, hC, hq⟩ := block T hn hs
    let m := n.choose 2 - 1
    have hN : 3 ≤ n.choose 2 := (show 3 ≤ (3:ℕ).choose 2 by decide).trans (Nat.choose_le_choose 2 hn)
    have hm : 0 < m := by dsimp [m]; omega
    refine ⟨⟨C,hC,hq⟩, order_bound _ (fun k => err_nonneg _) (err_anti T) (err_limit T hn) hm hC hq, ?_⟩
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hl : (m : ℝ) < (n.choose 2 : ℝ) := by
      exact_mod_cast (show m < n.choose 2 by dsimp [m]; omega)
    simpa only [one_div] using one_div_lt_one_div_of_lt hm' hl
