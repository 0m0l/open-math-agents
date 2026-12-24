import OMAStatements.S_mo_442960
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_442960
open Polynomial Finset
open scoped PowerSeries

namespace OMA.P_mo_442960

variable {R : Type} [CommRing R]

abbrev E (R : Type) [CommRing R] := Module.End R R[X]
noncomputable abbrev D : E R := Polynomial.derivative
noncomputable abbrev M (a : R[X]) : E R := LinearMap.mulLeft R a

lemma trunc_apply' (F : R⟦X⟧) (p : R[X]) (N : ℕ) (h : p.natDegree < N) :
    shefferOp F p = ∑ k ∈ range N, PowerSeries.coeff k F • (D^[k] p) := by
  change (∑ k ∈ range (p.natDegree + 1), _) = _
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  rw [mem_range, not_lt] at hk
  rw [iterate_derivative_eq_zero (by omega : p.natDegree < k), smul_zero]

lemma compute (F : R⟦X⟧) (p : R[X]) (N : ℕ) (h : p.natDegree < N) :
    shefferOp F p = (Polynomial.aeval (D : E R) (PowerSeries.trunc N F)) p := by
  rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, trunc_apply' F p N h]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply, Module.End.pow_apply]

lemma polynomial_eval (P : R[X]) : shefferOp (P : R⟦X⟧) = Polynomial.aeval (D : E R) P := by
  apply LinearMap.ext
  intro p
  let N := max P.natDegree p.natDegree + 1
  rw [compute _ _ N (by dsimp [N]; omega)]
  congr 1
  congr 1
  ext i
  rw [PowerSeries.coeff_trunc, Polynomial.coeff_coe]
  split_ifs with hi
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [N] at hi; omega)).symm

lemma one_op : shefferOp (1 : R⟦X⟧) = (1 : E R) := by
  simpa using polynomial_eval (1 : R[X])

lemma mul_op (F G : R⟦X⟧) : shefferOp (F * G) = shefferOp F * shefferOp G := by
  apply LinearMap.ext
  intro p
  let N := max p.natDegree (shefferOp G p).natDegree + 1
  have hp : p.natDegree < N := by dsimp [N]; omega
  have hg : (shefferOp G p).natDegree < N := by dsimp [N]; omega
  have he : shefferOp (F * G) p =
      shefferOp ((PowerSeries.trunc N F * PowerSeries.trunc N G : R[X]) : R⟦X⟧) p := by
    rw [trunc_apply' _ _ N hp, trunc_apply' _ _ N hp]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    rw [PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc F G hk]
    simp
  rw [he, polynomial_eval, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    compute F _ N hg, compute G p N hp]

lemma commute_op (F : R⟦X⟧) : shefferOp F * D = D * shefferOp F := by
  apply LinearMap.ext
  intro p
  let N := p.natDegree + 1
  have h : (D p).natDegree < N := by
    have := Polynomial.natDegree_derivative_le p
    dsimp [N, D]
    omega
  simp only [Module.End.mul_apply]
  rw [trunc_apply' F _ N h, trunc_apply' F p N (by dsimp [N]; omega)]
  simp only [map_sum, map_smul]
  apply sum_congr rfl
  intro k _
  rw [← Function.iterate_succ_apply (f := (D : E R)) k p,
    ← Function.iterate_succ_apply' (f := (D : E R)) k p]

lemma x_comm (F : R⟦X⟧) : shefferOp F * M X - M X * shefferOp F =
    shefferOp (PowerSeries.derivative R F) := by
  apply LinearMap.ext
  intro p
  let N := p.natDegree + 1
  have h : (X * p).natDegree < N + 1 := by
    have h₁ := Polynomial.natDegree_mul_le (p := (X : R[X])) (q := p)
    have h₂ := Polynomial.natDegree_X_le (R := R)
    dsimp [N]
    omega
  have hp : p.natDegree < N := by dsimp [N]; omega
  simp only [LinearMap.sub_apply, Module.End.mul_apply, M, LinearMap.mulLeft_apply]
  rw [trunc_apply' F _ (N + 1) h, trunc_apply' F p (N + 1) (by omega),
    trunc_apply' _ p N hp, Finset.mul_sum, ← sum_sub_distrib]
  have he : (∑ k ∈ range (N + 1),
      (PowerSeries.coeff k F • (D^[k] (X * p)) -
      X * (PowerSeries.coeff k F • (D^[k] p)))) =
      ∑ k ∈ range (N + 1), PowerSeries.coeff k F • (k • D^[k - 1] p) := by
    apply sum_congr rfl
    intro k _
    change PowerSeries.coeff k F • (Polynomial.derivative^[k] (X * p)) - _ = _
    rw [mul_comm X p, Polynomial.iterate_derivative_mul_X, smul_add, mul_smul_comm,
      mul_comm X (D^[k] p), add_sub_cancel_left]
  rw [he]
  rw [sum_range_succ']
  simp only [Nat.zero_eq, zero_tsub, zero_nsmul, smul_zero, add_zero]
  apply sum_congr rfl
  intro k _
  rw [PowerSeries.coeff_derivative, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul R, smul_smul]
  norm_cast

lemma do_zero (n : ℕ) : IsGrothendieckDiffOp n (0 : E R) := by
  induction n with
  | zero => intro a; simp
  | succ n ih => intro a; simpa using ih

lemma do_sum {ι : Type} (n : ℕ) (s : Finset ι) (f : ι → E R)
    (h : ∀ i ∈ s, IsGrothendieckDiffOp n (f i)) :
    IsGrothendieckDiffOp n (∑ i ∈ s, f i) := by
  induction n generalizing f with
  | zero =>
    intro a
    change (∑ i ∈ s, f i) * M a = M a * (∑ i ∈ s, f i)
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun i hi => h i hi a
  | succ n ih =>
    intro a
    change IsGrothendieckDiffOp n ((∑ i ∈ s, f i) * M a - M a * (∑ i ∈ s, f i))
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    exact ih _ fun i hi => h i hi a

lemma do_add (n : ℕ) {f g : E R} (hf : IsGrothendieckDiffOp n f) (hg : IsGrothendieckDiffOp n g) :
    IsGrothendieckDiffOp n (f + g) := by
  induction n generalizing f g with
  | zero =>
    intro a
    change (f + g) * M a = M a * (f + g)
    have h₁ : f * M a = M a * f := hf a
    have h₂ : g * M a = M a * g := hg a
    rw [add_mul, mul_add, h₁, h₂]
  | succ n ih =>
    intro a
    change IsGrothendieckDiffOp n ((f + g) * M a - M a * (f + g))
    have h₁ : IsGrothendieckDiffOp n (f * M a - M a * f) := hf a
    have h₂ : IsGrothendieckDiffOp n (g * M a - M a * g) := hg a
    have he : (f + g) * M a - M a * (f + g) =
        (f * M a - M a * f) + (g * M a - M a * g) := by
      rw [add_mul, mul_add]
      abel
    rw [he]
    exact ih h₁ h₂

lemma m_comm (a b : R[X]) : M a * M b = M b * M a := by
  apply LinearMap.ext
  intro p
  simp [M, mul_left_comm]

lemma do_m (n : ℕ) (a : R[X]) {f : E R} (hf : IsGrothendieckDiffOp n f) :
    IsGrothendieckDiffOp n (M a * f) := by
  induction n generalizing f with
  | zero =>
    intro b
    change M a * f * M b = M b * (M a * f)
    have h : f * M b = M b * f := hf b
    rw [mul_assoc, h, ← mul_assoc, m_comm a b, mul_assoc]
  | succ n ih =>
    intro b
    change IsGrothendieckDiffOp n (M a * f * M b - M b * (M a * f))
    rw [← mul_assoc, ← m_comm a b, mul_assoc, mul_assoc, ← mul_sub]
    exact ih (hf b)

lemma do_one (n : ℕ) : IsGrothendieckDiffOp n (1 : E R) := by
  cases n with
  | zero => intro a; change 1 * M a = M a * 1; simp
  | succ n => intro a; change IsGrothendieckDiffOp n (1 * M a - M a * 1); simpa using do_zero (R := R) n

lemma d_comm (a : R[X]) : D * M a - M a * D = M (D a) := by
  apply LinearMap.ext
  intro p
  simp [M, D, Polynomial.derivative_mul]

lemma comm_prod (a : R[X]) (f : E R) :
    D * f * M a - M a * (D * f) = D * (f * M a - M a * f) + M (D a) * f := by
  rw [← d_comm]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

lemma diff_succ (n : ℕ) (f : E R) : IsGrothendieckDiffOp (n + 1) f ↔
    ∀ a : R[X], IsGrothendieckDiffOp n (f * M a - M a * f) := Iff.rfl

set_option maxHeartbeats 1500000 in
lemma do_d (n : ℕ) {f : E R} (hf : IsGrothendieckDiffOp n f) :
    IsGrothendieckDiffOp (n + 1) (D * f) := by
  induction n generalizing f with
  | zero =>
    apply (diff_succ 0 _).2
    intro a
    have h : f * M a = M a * f := hf a
    rw [comm_prod, h, sub_self, mul_zero, zero_add]
    exact do_m 0 _ hf
  | succ n ih =>
    apply (diff_succ (n + 1) _).2
    intro a
    rw [comm_prod]
    have h : IsGrothendieckDiffOp n (f * M a - M a * f) := hf a
    exact do_add (n + 1) (ih h) (do_m (n + 1) _ hf)

lemma do_pow (n k : ℕ) (h : k ≤ n) : IsGrothendieckDiffOp n ((D : E R)^k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    simpa using do_one (R := R) 0
  | succ n ih =>
    cases k with
    | zero => simpa using do_one (R := R) (n + 1)
    | succ k => rw [pow_succ']; exact do_d n (ih k (by omega))

lemma do_poly (n : ℕ) (P : R[X]) (h : P.natDegree ≤ n) :
    IsGrothendieckDiffOp n (shefferOp (P : R⟦X⟧)) := by
  rw [polynomial_eval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (hn := show P.natDegree < n + 1 by omega)]
  apply do_sum
  intro k hk
  rw [mem_range] at hk
  have he : algebraMap R (E R) (P.coeff k) = M (Polynomial.C (P.coeff k)) := by
    apply LinearMap.ext
    intro p
    simp [M, Polynomial.smul_eq_C_mul]
  rw [he]
  exact do_m n _ (do_pow n k (by omega))

end OMA.P_mo_442960

open OMA.P_mo_442960

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_442960.main := by
  intro R _
  refine ⟨⟨one_op, mul_op, commute_op⟩, ⟨x_comm, do_poly⟩, ?_⟩
  intro A hA
  let B := PowerSeries.invOfUnit A 1
  have h₁ : shefferOp A * shefferOp B = (1 : E R) := by
    rw [← mul_op, PowerSeries.mul_invOfUnit A 1 (by simpa using hA), one_op]
  have h₂ : shefferOp B * shefferOp A = (1 : E R) := by
    rw [← mul_op, PowerSeries.invOfUnit_mul A 1 (by simpa using hA), one_op]
  have hx : shefferOp A * M X * shefferOp B = M X + shefferOp (PowerSeries.derivative R A * B) := by
    rw [mul_op, ← x_comm, sub_mul, mul_assoc (M X), h₁, mul_one]
    abel
  change (∀ n : ℕ, D (shefferOp A (X ^ (n + 1))) = ((n + 1 : ℕ) : R) • shefferOp A (X ^ n)) ∧
    D (shefferOp A 1) = 0 ∧
    (∀ n : ℕ, ((shefferOp A * M X * shefferOp B : E R)) (shefferOp A (X ^ n)) = shefferOp A (X ^ (n + 1))) ∧
    _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, hx, ?_, h₁, h₂⟩
  · intro n
    change (D * shefferOp A : E R) (X ^ (n + 1)) = _
    rw [← commute_op, Module.End.mul_apply, D, Polynomial.derivative_X_pow,
      Nat.add_sub_cancel, ← Polynomial.smul_eq_C_mul, map_smul]
  · change (D * shefferOp A : E R) 1 = 0
    rw [← commute_op, Module.End.mul_apply, D, Polynomial.derivative_one, map_zero]
  · intro n
    change (shefferOp A * M X * shefferOp B * shefferOp A : E R) (X ^ n) = _
    rw [mul_assoc (shefferOp A * M X), h₂, mul_one]
    simp [M, pow_succ']
  · intro F
    change shefferOp F * (shefferOp A * M X * shefferOp B) -
        (shefferOp A * M X * shefferOp B) * shefferOp F = _
    rw [hx, mul_add, add_mul, ← mul_op, ← mul_op, mul_comm (PowerSeries.derivative R A * B)]
    rw [← x_comm]
    abel
