import OMAStatements.S_mo_284268

open OMA.S_mo_284268

namespace OMA.P_mo_284268

/-!
## Proof for MO 284268

We prove the closed-form solution for `tensorRec C ϕ n` by induction on `n`.
1. Establish commutation of `boxPow C z` with `grad`, `div`, `trace`, and `box`/`box.symm`.
2. Compute the action of `(∂ / □)(∂·)` and `(∂^2 / □)(')` on each basis term
   `T q r = □^{1-q-r} ∂^{q+2r} (∂^q · ϕ^{[r]})`.
3. Express `closedCoeff n q r` via factorials so the three recurrence contributions to
   `T q r` simplify to `(s / (n + 1))`, `(q / (n + 1))`, and `(r / (n + 1))` times
   `closedCoeff (n + 1) q r`, summing to `closedCoeff (n + 1) q r` since `s + q + r = n + 1`.
-/

section CalculusLemmas

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (C : HigherSpinCalculus V)

private lemma box_symm_grad (p : ℕ) (x : V) :
    C.box.symm (C.grad p x) = C.grad p (C.box.symm x) := by
  apply C.box.injective
  rw [C.box.apply_symm_apply, C.box_grad, C.box.apply_symm_apply]

private lemma box_symm_div (x : V) :
    C.box.symm (C.div x) = C.div (C.box.symm x) := by
  apply C.box.injective
  rw [C.box.apply_symm_apply, C.box_div, C.box.apply_symm_apply]

private lemma box_symm_trace (x : V) :
    C.box.symm (C.trace x) = C.trace (C.box.symm x) := by
  apply C.box.injective
  rw [C.box.apply_symm_apply, C.box_trace, C.box.apply_symm_apply]

private lemma boxPow_nat_comm (f : V →ₗ[ℚ] V) (hf : ∀ x, f (C.box x) = C.box (f x))
    (n : ℕ) (x : V) :
    f (((C.box.toLinearMap) ^ n) x) = ((C.box.toLinearMap) ^ n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    change f (C.box (((C.box.toLinearMap) ^ n) x)) = C.box (((C.box.toLinearMap) ^ n) (f x))
    rw [hf, ih]

private lemma boxPow_symm_nat_comm (f : V →ₗ[ℚ] V)
    (hf : ∀ x, f (C.box.symm x) = C.box.symm (f x))
    (n : ℕ) (x : V) :
    f (((C.box.symm.toLinearMap) ^ n) x) = ((C.box.symm.toLinearMap) ^ n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    change f (C.box.symm (((C.box.symm.toLinearMap) ^ n) x)) =
      C.box.symm (((C.box.symm.toLinearMap) ^ n) (f x))
    rw [hf, ih]

private lemma boxPow_comm (f : V →ₗ[ℚ] V)
    (hf : ∀ x, C.box (f x) = f (C.box x))
    (hfs : ∀ x, C.box.symm (f x) = f (C.box.symm x))
    (z : ℤ) (x : V) :
    f (boxPow C z x) = boxPow C z (f x) := by
  cases z with
  | ofNat n => exact boxPow_nat_comm C f (fun y => (hf y).symm) n x
  | negSucc n => exact boxPow_symm_nat_comm C f (fun y => (hfs y).symm) (n + 1) x

private lemma boxPow_grad (z : ℤ) (p : ℕ) (x : V) :
    C.grad p (boxPow C z x) = boxPow C z (C.grad p x) :=
  boxPow_comm C (C.grad p) (C.box_grad p) (box_symm_grad C p) z x

private lemma boxPow_div (z : ℤ) (x : V) :
    C.div (boxPow C z x) = boxPow C z (C.div x) :=
  boxPow_comm C C.div C.box_div (box_symm_div C) z x

private lemma boxPow_trace (z : ℤ) (x : V) :
    C.trace (boxPow C z x) = boxPow C z (C.trace x) :=
  boxPow_comm C C.trace C.box_trace (box_symm_trace C) z x

private lemma box_symm_boxPow (z : ℤ) (x : V) :
    C.box.symm (boxPow C z x) = boxPow C (z - 1) x := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change C.box.symm (((C.box.toLinearMap) ^ 0) x) = ((C.box.symm.toLinearMap) ^ 1) x
      simp
    | succ k =>
      have hsub : (Int.ofNat (k + 1) - 1 : ℤ) = Int.ofNat k := by
        change ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ); omega
      rw [hsub]
      change C.box.symm (((C.box.toLinearMap) ^ (k + 1)) x) = ((C.box.toLinearMap) ^ k) x
      rw [pow_succ', Module.End.mul_apply]
      exact C.box.symm_apply_apply _
  | negSucc n =>
    have hsub : (Int.negSucc n - 1 : ℤ) = Int.negSucc (n + 1) := by omega
    rw [hsub]
    change C.box.symm (((C.box.symm.toLinearMap) ^ (n + 1)) x) =
      ((C.box.symm.toLinearMap) ^ (n + 2)) x
    rw [pow_succ' (C.box.symm.toLinearMap) (n + 1), Module.End.mul_apply]
    rfl

private lemma box_boxPow_symm_cancel (z : ℤ) (x : V) :
    C.box.symm (C.box (boxPow C z x)) = boxPow C z x :=
  C.box.symm_apply_apply _

private lemma div_iterate_trace (q r : ℕ) (x : V) :
    C.trace (C.div^[q] (C.trace^[r] x)) = C.div^[q] (C.trace^[r + 1] x) := by
  induction q with
  | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply, Function.iterate_succ_apply']
  | succ q ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← C.div_trace, ih]

private def basisTerm (ϕ : V) (q r : ℕ) : V :=
  boxPow C (1 - (q : ℤ) - (r : ℤ)) (C.grad (q + 2 * r) (C.div^[q] (C.trace^[r] ϕ)))

private lemma op1_basisTerm (ϕ : V) (q r : ℕ) :
    C.box.symm (C.grad 1 (C.div (basisTerm C ϕ q r))) =
      ((q + 2 * r : ℕ) : ℚ) • basisTerm C ϕ q r +
      ((q + 2 * r + 1 : ℕ) : ℚ) • basisTerm C ϕ (q + 1) r := by
  set ψ := C.div^[q] (C.trace^[r] ϕ)
  set z : ℤ := 1 - (q : ℤ) - (r : ℤ)
  have hdiv_step : C.div ψ = C.div^[q + 1] (C.trace^[r] ϕ) :=
    (Function.iterate_succ_apply' C.div q (C.trace^[r] ϕ)).symm
  have hz1 : z - 1 = 1 - ((q + 1 : ℕ) : ℤ) - (r : ℤ) := by dsimp only [z]; omega
  have hpull : C.box.symm (C.grad 1 (C.div (basisTerm C ϕ q r))) =
      C.box.symm (boxPow C z (C.grad 1 (C.div (C.grad (q + 2 * r) ψ)))) := by
    dsimp only [basisTerm]
    rw [boxPow_div, boxPow_grad]
  rw [hpull]
  rcases hp : q + 2 * r with _ | p'
  · have hq0 : q = 0 := by omega
    have hr0 : r = 0 := by omega
    rw [C.grad_zero, LinearMap.id_apply, box_symm_boxPow, hz1]
    simp only [Nat.cast_zero, zero_smul, zero_add, Nat.cast_one, one_smul]
    dsimp only [basisTerm]
    rw [hdiv_step, hq0, hr0]
  · rw [C.div_grad_succ, map_add, ← C.box_grad, C.grad_grad 1 p', C.grad_grad 1 (p' + 1)]
    have hc1 : Nat.choose (1 + p') p' = p' + 1 := by
      rw [Nat.add_comm, Nat.choose_succ_self_right]
    have hc2 : Nat.choose (1 + (p' + 1)) (p' + 1) = p' + 2 := by
      rw [Nat.add_comm, Nat.choose_succ_self_right]
    rw [hc1, hc2, Nat.add_comm 1 p', Nat.add_comm 1 (p' + 1)]
    simp only [map_add, map_smul]
    have hbox_comm : boxPow C z (C.box (C.grad (p' + 1) ψ)) =
        C.box (boxPow C z (C.grad (p' + 1) ψ)) :=
      (boxPow_comm C C.box.toLinearMap (fun _ => rfl)
        (fun y => by change C.box.symm (C.box y) = C.box (C.box.symm y); simp) z _).symm
    rw [hbox_comm, C.box.symm_apply_apply, box_symm_boxPow, hz1]
    have h1 : basisTerm C ϕ q r = boxPow C z (C.grad (p' + 1) ψ) := by
      dsimp only [basisTerm, z, ψ]; rw [hp]
    have h2 : basisTerm C ϕ (q + 1) r =
        boxPow C (1 - ((q + 1 : ℕ) : ℤ) - (r : ℤ)) (C.grad (p' + 2) (C.div ψ)) := by
      dsimp only [basisTerm, ψ]
      rw [hdiv_step, show q + 1 + 2 * r = p' + 2 by omega]
    rw [← h1, ← h2]

private lemma choose_two_eq (k : ℕ) : Nat.choose (2 + k) k = Nat.choose (k + 2) 2 := by
  rw [Nat.add_comm 2 k]
  exact Nat.choose_symm_add (a := k) (b := 2)

private lemma op2_basisTerm (ϕ : V) (q r : ℕ) :
    C.box.symm (C.grad 2 (C.trace (basisTerm C ϕ q r))) =
      (Nat.choose (q + 2 * r) 2 : ℚ) • basisTerm C ϕ q r +
      (2 * (Nat.choose (q + 2 * r + 1) 2 : ℚ)) • basisTerm C ϕ (q + 1) r +
      (Nat.choose (q + 2 * r + 2) 2 : ℚ) • basisTerm C ϕ q (r + 1) := by
  set ψ := C.div^[q] (C.trace^[r] ϕ)
  set z : ℤ := 1 - (q : ℤ) - (r : ℤ)
  have hdiv_step : C.div ψ = C.div^[q + 1] (C.trace^[r] ϕ) :=
    (Function.iterate_succ_apply' C.div q (C.trace^[r] ϕ)).symm
  have htr_step : C.trace ψ = C.div^[q] (C.trace^[r + 1] ϕ) :=
    div_iterate_trace C q r ϕ
  have hz_q : z - 1 = 1 - ((q + 1 : ℕ) : ℤ) - (r : ℤ) := by dsimp only [z]; omega
  have hz_r : z - 1 = 1 - (q : ℤ) - ((r + 1 : ℕ) : ℤ) := by dsimp only [z]; omega
  have hpull : C.box.symm (C.grad 2 (C.trace (basisTerm C ϕ q r))) =
      C.box.symm (boxPow C z (C.grad 2 (C.trace (C.grad (q + 2 * r) ψ)))) := by
    dsimp only [basisTerm]
    rw [boxPow_trace, boxPow_grad]
  rw [hpull]
  rcases hp : q + 2 * r with _ | p1
  · rw [C.grad_zero, LinearMap.id_apply, box_symm_boxPow, hz_r]
    have hc0 : Nat.choose 0 2 = 0 := rfl
    have hc1 : Nat.choose 1 2 = 0 := rfl
    have hc2 : Nat.choose 2 2 = 1 := rfl
    rw [hc0, hc1, hc2]
    simp only [Nat.cast_zero, zero_smul, mul_zero, zero_add, Nat.cast_one, one_smul]
    dsimp only [basisTerm]
    rw [htr_step, show q + 2 * (r + 1) = 2 by omega]
  · rcases p1 with _ | p2
    · rw [C.trace_grad_one, map_add, map_smul, C.grad_grad 2 1]
      have hc1 : Nat.choose 1 2 = 0 := rfl
      have hc2 : Nat.choose 2 2 = 1 := rfl
      have hc3 : Nat.choose 3 2 = 3 := rfl
      have hc21 : Nat.choose (2 + 1) 1 = 3 := rfl
      rw [hc1, hc2, hc3, hc21]
      simp only [map_add, map_smul, box_symm_boxPow, Nat.cast_zero, zero_smul, zero_add,
        Nat.cast_one, mul_one]
      have hq_term : basisTerm C ϕ (q + 1) r =
          boxPow C (z - 1) (C.grad 2 (C.div ψ)) := by
        dsimp only [basisTerm, ψ]
        rw [hz_q, hdiv_step, show q + 1 + 2 * r = 2 by omega]
      have hr_term : basisTerm C ϕ q (r + 1) =
          boxPow C (z - 1) (C.grad 3 (C.trace ψ)) := by
        dsimp only [basisTerm, ψ]
        rw [hz_r, htr_step, show q + 2 * (r + 1) = 3 by omega]
      rw [hq_term, hr_term]
    · rw [C.trace_grad_add_two]
      simp only [map_add, map_smul]
      rw [← C.box_grad, C.grad_grad 2 p2, C.grad_grad 2 (p2 + 1), C.grad_grad 2 (p2 + 2)]
      rw [choose_two_eq p2, choose_two_eq (p2 + 1), choose_two_eq (p2 + 2),
        Nat.add_comm 2 p2, Nat.add_comm 2 (p2 + 1), Nat.add_comm 2 (p2 + 2)]
      simp only [map_smul]
      have hbox_comm : boxPow C z (C.box (C.grad (p2 + 2) ψ)) =
          C.box (boxPow C z (C.grad (p2 + 2) ψ)) :=
        (boxPow_comm C C.box.toLinearMap (fun _ => rfl)
          (fun y => by change C.box.symm (C.box y) = C.box (C.box.symm y); simp) z _).symm
      rw [hbox_comm, C.box.symm_apply_apply, box_symm_boxPow, box_symm_boxPow, smul_smul]
      have h0 : basisTerm C ϕ q r = boxPow C z (C.grad (p2 + 2) ψ) := by
        dsimp only [basisTerm, z, ψ]; rw [hp]
      have h1 : basisTerm C ϕ (q + 1) r =
          boxPow C (z - 1) (C.grad (p2 + 3) (C.div ψ)) := by
        dsimp only [basisTerm, ψ]
        rw [hz_q, hdiv_step, show q + 1 + 2 * r = p2 + 3 by omega]
      have h2 : basisTerm C ϕ q (r + 1) =
          boxPow C (z - 1) (C.grad (p2 + 4) (C.trace ψ)) := by
        dsimp only [basisTerm, ψ]
        rw [hz_r, htr_step, show q + 2 * (r + 1) = p2 + 4 by omega]
      rw [← h0, ← h1, ← h2]

end CalculusLemmas

section CoeffIdentity

private lemma cast_choose_eq_fact (a b : ℕ) (hba : b ≤ a) :
    (Nat.choose a b : ℚ) =
      (a.factorial : ℚ) / ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial hba
  have hq : (Nat.choose a b : ℚ) * ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) =
      (a.factorial : ℚ) := by
    have hq' : ((Nat.choose a b * b.factorial * (a - b).factorial : ℕ) : ℚ) = (a.factorial : ℚ) := by
      exact_mod_cast h
    push_cast at hq'
    linarith
  have hne : (b.factorial : ℚ) * ((a - b).factorial : ℚ) ≠ 0 := by
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact eq_div_of_mul_eq hne hq

private lemma closedCoeff_eq_fact (n q r : ℕ) (hqr : q + r ≤ n) :
    closedCoeff n q r =
      ((-2 : ℚ) ^ q * (n.factorial : ℚ) * ((q + 2 * r).factorial : ℚ) *
        ((2 * (n - q - r) + q).factorial : ℚ)) /
      ((r.factorial : ℚ) * (q.factorial : ℚ) * ((n - q - r).factorial : ℚ) *
        ((2 * n).factorial : ℚ)) := by
  unfold closedCoeff
  have hr : r ≤ n := by omega
  have hq : q ≤ n - r := by omega
  have hp : q + 2 * r ≤ 2 * n := by omega
  have hsub1 : n - r - q = n - q - r := by omega
  have hsub2 : 2 * n - (q + 2 * r) = 2 * (n - q - r) + q := by omega
  rw [cast_choose_eq_fact n r hr, cast_choose_eq_fact (n - r) q hq,
    cast_choose_eq_fact (2 * n) (q + 2 * r) hp, hsub1, hsub2]
  have hfac : ∀ k : ℕ, (k.factorial : ℚ) ≠ 0 :=
    fun k => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

private lemma cast_choose_two (p : ℕ) :
    (Nat.choose p 2 : ℚ) = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
  cases p with
  | zero => simp
  | succ k =>
    have h := Nat.choose_two_right (k + 1)
    have heven : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + m + 1) * m, by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
    have hq : ((Nat.choose (k + 1) 2 : ℕ) : ℚ) * 2 = ((k + 1 : ℕ) : ℚ) * (k : ℚ) := by
      have hmul : Nat.choose (k + 1) 2 * 2 = (k + 1) * k := by
        rw [h, Nat.add_sub_cancel]
        exact Nat.div_mul_cancel heven
      exact_mod_cast hmul
    push_cast at hq ⊢
    linarith

private def extCoeff (n q r : ℕ) : ℚ :=
  if q + r ≤ n then closedCoeff n q r else 0

private lemma fact_succ_q (k : ℕ) : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
  rw [Nat.factorial_succ]; push_cast; ring

private lemma fact_add_two_q (k : ℕ) :
    ((k + 2).factorial : ℚ) = ((k : ℚ) + 2) * ((k : ℚ) + 1) * (k.factorial : ℚ) := by
  rw [show k + 2 = (k + 1) + 1 by omega, fact_succ_q, fact_succ_q]; push_cast; ring

private lemma coeff_step (n q r : ℕ) (hqr : q + r ≤ n + 1) :
    closedCoeff (n + 1) q r =
      extCoeff n q r *
        (1 - ((q + 2 * r : ℕ) : ℚ) / (n + 1 : ℚ) +
          (Nat.choose (q + 2 * r) 2 : ℚ) / ((n + 1 : ℚ) * (2 * n + 1 : ℚ))) +
      (if 1 ≤ q then
        extCoeff n (q - 1) r *
          (-((q + 2 * r : ℕ) : ℚ) / (n + 1 : ℚ) +
            2 * (Nat.choose (q + 2 * r) 2 : ℚ) / ((n + 1 : ℚ) * (2 * n + 1 : ℚ)))
       else 0) +
      (if 1 ≤ r then
        extCoeff n q (r - 1) *
          ((Nat.choose (q + 2 * r) 2 : ℚ) / ((n + 1 : ℚ) * (2 * n + 1 : ℚ)))
       else 0) := by
  set s := n + 1 - q - r
  set p := q + 2 * r
  have hs_sum : s + q + r = n + 1 := by dsimp only [s]; omega
  have hfac : ∀ k : ℕ, (k.factorial : ℚ) ≠ 0 :=
    fun k => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2n1 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  have hterm1 :
      extCoeff n q r *
        (1 - (p : ℚ) / (n + 1 : ℚ) +
          (Nat.choose p 2 : ℚ) / ((n + 1 : ℚ) * (2 * n + 1 : ℚ))) =
      ((s : ℚ) / ((n : ℚ) + 1)) * closedCoeff (n + 1) q r := by
    by_cases hs0 : s = 0
    · have hnot : ¬ (q + r ≤ n) := by dsimp only [s] at hs0; omega
      simp [extCoeff, hnot, hs0]
    · have hle : q + r ≤ n := by dsimp only [s] at hs0; omega
      have hs_eq : n + 1 - q - r = (n - q - r) + 1 := by omega
      have h2s_eq : 2 * (n + 1 - q - r) + q = (2 * (n - q - r) + q) + 2 := by omega
      have h2n_eq : 2 * (n + 1) = 2 * n + 2 := by omega
      simp only [extCoeff, hle, ite_true]
      rw [closedCoeff_eq_fact n q r hle, closedCoeff_eq_fact (n + 1) q r hqr,
        cast_choose_two p, h2s_eq, hs_eq, h2n_eq, fact_succ_q n, fact_succ_q (n - q - r),
        fact_add_two_q (2 * (n - q - r) + q), fact_add_two_q (2 * n)]
      have hs_cast : (s : ℚ) = ((n - q - r : ℕ) : ℚ) + 1 := by
        dsimp only [s]; rw [hs_eq]; push_cast; ring
      have hp_cast : (p : ℚ) = 2 * (n : ℚ) + 2 - (2 * ((n - q - r : ℕ) : ℚ) + 2 + (q : ℚ)) := by
        have hpnat : p + (2 * (n - q - r) + 2 + q) = 2 * n + 2 := by dsimp only [p]; omega
        have hpq : (p : ℚ) + (2 * ((n - q - r : ℕ) : ℚ) + 2 + (q : ℚ)) = 2 * (n : ℚ) + 2 := by
          exact_mod_cast hpnat
        linarith
      rw [hs_cast, hp_cast]
      push_cast
      field_simp [hfac, hn1, h2n1]
      ring
  have hterm2 :
      (if 1 ≤ q then
        extCoeff n (q - 1) r *
          (-(p : ℚ) / (n + 1 : ℚ) +
            2 * (Nat.choose p 2 : ℚ) / ((n + 1 : ℚ) * (2 * n + 1 : ℚ)))
       else 0) =
      ((q : ℚ) / ((n : ℚ) + 1)) * closedCoeff (n + 1) q r := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      have hq1 : 1 ≤ q'.succ := by omega
      have hle : q' + r ≤ n := by omega
      have hp_eq : p = (q' + 2 * r) + 1 := by dsimp only [p]; omega
      have hsub1 : n - q' - r = n + 1 - q'.succ - r := by omega
      have h2s_eq : 2 * (n + 1 - q'.succ - r) + q'.succ = (2 * (n - q' - r) + q') + 1 := by omega
      have h2n_eq : 2 * (n + 1) = 2 * n + 2 := by omega
      simp only [hq1, ite_true, Nat.succ_sub_one, extCoeff, hle]
      rw [closedCoeff_eq_fact n q' r hle, closedCoeff_eq_fact (n + 1) q'.succ r hqr,
        cast_choose_two p, hp_eq, h2s_eq, ← hsub1, h2n_eq, pow_succ, fact_succ_q n,
        fact_succ_q q', fact_succ_q (2 * (n - q' - r) + q'), fact_add_two_q (2 * n)]
      have hsub_cast : ((n - q' - r : ℕ) : ℚ) = (n : ℚ) - (q' : ℚ) - (r : ℚ) := by
        have hnat : (n - q' - r) + q' + r = n := by omega
        have hrat : ((n - q' - r : ℕ) : ℚ) + (q' : ℚ) + (r : ℚ) = (n : ℚ) := by
          exact_mod_cast hnat
        linarith
      have hq2r : (q'.succ + 2 * r) = (q' + 2 * r) + 1 := by omega
      rw [hq2r, fact_succ_q (q' + 2 * r)]
      push_cast
      rw [hsub_cast]
      field_simp [hfac, hn1, h2n1]
      ring
  have hterm3 :
      (if 1 ≤ r then
        extCoeff n q (r - 1) *
          ((Nat.choose p 2 : ℚ) / ((n + 1 : ℚ) * (2 * n + 1 : ℚ)))
       else 0) =
      ((r : ℚ) / ((n : ℚ) + 1)) * closedCoeff (n + 1) q r := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      have hr1 : 1 ≤ r'.succ := by omega
      have hle : q + r' ≤ n := by omega
      have hp_eq : p = (q + 2 * r') + 2 := by dsimp only [p]; omega
      have hsub1 : n - q - r' = n + 1 - q - r'.succ := by omega
      have h2n_eq : 2 * (n + 1) = 2 * n + 2 := by omega
      simp only [hr1, ite_true, Nat.succ_sub_one, extCoeff, hle]
      rw [closedCoeff_eq_fact n q r' hle, closedCoeff_eq_fact (n + 1) q r'.succ hqr,
        cast_choose_two p, hp_eq, ← hsub1, h2n_eq, fact_succ_q n, fact_succ_q r',
        fact_add_two_q (2 * n)]
      have hq2r : q + 2 * r'.succ = (q + 2 * r') + 2 := by omega
      rw [hq2r, fact_add_two_q (q + 2 * r')]
      push_cast
      field_simp [hfac, hn1, h2n1]
      ring
  rw [hterm1, hterm2, hterm3]
  have hsum_q : ((s : ℚ) + (q : ℚ) + (r : ℚ)) = (n : ℚ) + 1 := by exact_mod_cast hs_sum
  symm
  calc ((s : ℚ) / ((n : ℚ) + 1)) * closedCoeff (n + 1) q r +
        ((q : ℚ) / ((n : ℚ) + 1)) * closedCoeff (n + 1) q r +
        ((r : ℚ) / ((n : ℚ) + 1)) * closedCoeff (n + 1) q r
      = (((s : ℚ) + (q : ℚ) + (r : ℚ)) / ((n : ℚ) + 1)) * closedCoeff (n + 1) q r := by ring
    _ = closedCoeff (n + 1) q r := by rw [hsum_q, div_self hn1, one_mul]

end CoeffIdentity

/-! ### Main Proof by Induction -/

private def tri (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun qr => qr.1 + qr.2 ≤ n

private lemma sum_tri_eq {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ qr ∈ tri n, f qr.1 qr.2 =
      ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1 - r), f q r := by
  have hsigma :
      ∑ r ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1 - r), f q r =
        ∑ qr ∈ (Finset.range (n + 1)).sigma (fun r => Finset.range (n + 1 - r)), f qr.2 qr.1 :=
    (Finset.sum_sigma (Finset.range (n + 1)) (fun r => Finset.range (n + 1 - r))
      (fun qr => f qr.2 qr.1)).symm
  rw [hsigma]
  refine Finset.sum_bij (fun qr _ => ⟨qr.2, qr.1⟩) ?_ ?_ ?_ ?_
  · intro qr hqr
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hqr
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro a _ b _ hab
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hab
    exact Prod.ext hab.2 hab.1
  · intro b hb
    simp only [Finset.mem_sigma, Finset.mem_range] at hb
    refine ⟨(b.2, b.1), ?_, rfl⟩
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro _ _; rfl

private lemma sum_tri_shift_q {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → ℕ → M) :
    ∑ qr ∈ tri n, g (qr.1 + 1) qr.2 =
      ∑ qr ∈ tri (n + 1), if 1 ≤ qr.1 then g qr.1 qr.2 else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun qr _ => (qr.1 + 1, qr.2)) ?_ ?_ ?_ ?_
  · intro qr hqr
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hqr ⊢
    omega
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (by omega) hab.2
  · intro b hb
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
    refine ⟨(b.1 - 1, b.2), ?_, ?_⟩
    · simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · exact Prod.ext (by omega) rfl
  · intro _ _; rfl

private lemma sum_tri_shift_r {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → ℕ → M) :
    ∑ qr ∈ tri n, g qr.1 (qr.2 + 1) =
      ∑ qr ∈ tri (n + 1), if 1 ≤ qr.2 then g qr.1 qr.2 else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun qr _ => (qr.1, qr.2 + 1)) ?_ ?_ ?_ ?_
  · intro qr hqr
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hqr ⊢
    omega
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (by omega)
  · intro b hb
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
    refine ⟨(b.1, b.2 - 1), ?_, ?_⟩
    · simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · exact Prod.ext rfl (by omega)
  · intro _ _; rfl

private lemma sum_tri_extend {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → ℕ → M)
    (hzero : ∀ q r, q + r = n + 1 → g q r = 0) :
    ∑ qr ∈ tri n, g qr.1 qr.2 = ∑ qr ∈ tri (n + 1), g qr.1 qr.2 := by
  refine Finset.sum_subset ?_ ?_
  · intro qr hqr
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hqr ⊢
    omega
  · intro qr hqr hnot
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hqr hnot
    exact hzero qr.1 qr.2 (by omega)

theorem main_proof : type_of% @OMA.S_mo_284268.main := by
  intro V _ _ C ϕ n
  rw [← sum_tri_eq]
  change tensorRec C ϕ n = ∑ qr ∈ tri n, closedCoeff n qr.1 qr.2 • basisTerm C ϕ qr.1 qr.2
  induction n with
  | zero =>
    have htri0 : tri 0 = {(0, 0)} := by decide
    rw [htri0, Finset.sum_singleton]
    have hc : closedCoeff 0 0 0 = 1 := by norm_num [closedCoeff]
    rw [hc, one_smul]
    change C.box ϕ = boxPow C (1 - 0 - 0) (C.grad 0 ϕ)
    rw [C.grad_zero, LinearMap.id_apply]
    change C.box ϕ = ((C.box.toLinearMap) ^ 1) ϕ
    simp
  | succ n ih =>
    set α : ℚ := (1 : ℚ) / (n + 1 : ℚ)
    set β : ℚ := (1 : ℚ) / ((n + 1 : ℚ) * (2 * n + 1 : ℚ))
    change tensorRec C ϕ n - α • C.box.symm (C.grad 1 (C.div (tensorRec C ϕ n))) +
        β • C.box.symm (C.grad 2 (C.trace (tensorRec C ϕ n))) =
      ∑ qr ∈ tri (n + 1), closedCoeff (n + 1) qr.1 qr.2 • basisTerm C ϕ qr.1 qr.2
    rw [ih]
    have hop1 : C.box.symm (C.grad 1 (C.div (∑ qr ∈ tri n,
        closedCoeff n qr.1 qr.2 • basisTerm C ϕ qr.1 qr.2))) =
        (∑ qr ∈ tri n, (closedCoeff n qr.1 qr.2 * ((qr.1 + 2 * qr.2 : ℕ) : ℚ)) •
          basisTerm C ϕ qr.1 qr.2) +
        (∑ qr ∈ tri n, (closedCoeff n qr.1 qr.2 * ((qr.1 + 2 * qr.2 + 1 : ℕ) : ℚ)) •
          basisTerm C ϕ (qr.1 + 1) qr.2) := by
      rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun qr _ => ?_
      rw [map_smul, map_smul, map_smul, op1_basisTerm, smul_add, smul_smul, smul_smul]
    have hop2 : C.box.symm (C.grad 2 (C.trace (∑ qr ∈ tri n,
        closedCoeff n qr.1 qr.2 • basisTerm C ϕ qr.1 qr.2))) =
        (∑ qr ∈ tri n, (closedCoeff n qr.1 qr.2 * (Nat.choose (qr.1 + 2 * qr.2) 2 : ℚ)) •
          basisTerm C ϕ qr.1 qr.2) +
        (∑ qr ∈ tri n, (closedCoeff n qr.1 qr.2 * (2 * (Nat.choose (qr.1 + 2 * qr.2 + 1) 2 : ℚ))) •
          basisTerm C ϕ (qr.1 + 1) qr.2) +
        (∑ qr ∈ tri n, (closedCoeff n qr.1 qr.2 * (Nat.choose (qr.1 + 2 * qr.2 + 2) 2 : ℚ)) •
          basisTerm C ϕ qr.1 (qr.2 + 1)) := by
      rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun qr _ => ?_
      rw [map_smul, map_smul, map_smul, op2_basisTerm, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul]
    rw [hop1, hop2]
    have hext_self : ∀ (w : ℕ → ℕ → ℚ),
        ∑ qr ∈ tri n, (closedCoeff n qr.1 qr.2 * w qr.1 qr.2) • basisTerm C ϕ qr.1 qr.2 =
          ∑ qr ∈ tri (n + 1), (extCoeff n qr.1 qr.2 * w qr.1 qr.2) • basisTerm C ϕ qr.1 qr.2 := by
      intro w
      rw [← sum_tri_extend n (fun q r => (extCoeff n q r * w q r) • basisTerm C ϕ q r)
        (fun q r h => by simp [extCoeff, show ¬ (q + r ≤ n) by omega])]
      refine Finset.sum_congr rfl fun qr hqr => ?_
      simp only [tri, Finset.mem_filter] at hqr
      simp [extCoeff, hqr.2]
    have hself0 : ∑ qr ∈ tri n, closedCoeff n qr.1 qr.2 • basisTerm C ϕ qr.1 qr.2 =
        ∑ qr ∈ tri (n + 1), extCoeff n qr.1 qr.2 • basisTerm C ϕ qr.1 qr.2 := by
      simpa using hext_self (fun _ _ => 1)
    have hshift_q1 :
        ∑ qr ∈ tri n, (closedCoeff n qr.1 qr.2 * ((qr.1 + 2 * qr.2 + 1 : ℕ) : ℚ)) •
          basisTerm C ϕ (qr.1 + 1) qr.2 =
        ∑ qr ∈ tri (n + 1), (if 1 ≤ qr.1 then
          (extCoeff n (qr.1 - 1) qr.2 * ((qr.1 + 2 * qr.2 : ℕ) : ℚ)) • basisTerm C ϕ qr.1 qr.2
          else 0) := by
      rw [← sum_tri_shift_q n (fun q r =>
        (extCoeff n (q - 1) r * ((q + 2 * r : ℕ) : ℚ)) • basisTerm C ϕ q r)]
      refine Finset.sum_congr rfl fun qr hqr => ?_
      simp only [tri, Finset.mem_filter] at hqr
      simp [extCoeff, hqr.2, show qr.1 + 1 + 2 * qr.2 = qr.1 + 2 * qr.2 + 1 by omega]
    have hshift_q2 :
        ∑ qr ∈ tri n, (closedCoeff n qr.1 qr.2 * (2 * (Nat.choose (qr.1 + 2 * qr.2 + 1) 2 : ℚ))) •
          basisTerm C ϕ (qr.1 + 1) qr.2 =
        ∑ qr ∈ tri (n + 1), (if 1 ≤ qr.1 then
          (extCoeff n (qr.1 - 1) qr.2 * (2 * (Nat.choose (qr.1 + 2 * qr.2) 2 : ℚ))) •
            basisTerm C ϕ qr.1 qr.2
          else 0) := by
      rw [← sum_tri_shift_q n (fun q r =>
        (extCoeff n (q - 1) r * (2 * (Nat.choose (q + 2 * r) 2 : ℚ))) • basisTerm C ϕ q r)]
      refine Finset.sum_congr rfl fun qr hqr => ?_
      simp only [tri, Finset.mem_filter] at hqr
      simp [extCoeff, hqr.2, show qr.1 + 1 + 2 * qr.2 = qr.1 + 2 * qr.2 + 1 by omega]
    have hshift_r2 :
        ∑ qr ∈ tri n, (closedCoeff n qr.1 qr.2 * (Nat.choose (qr.1 + 2 * qr.2 + 2) 2 : ℚ)) •
          basisTerm C ϕ qr.1 (qr.2 + 1) =
        ∑ qr ∈ tri (n + 1), (if 1 ≤ qr.2 then
          (extCoeff n qr.1 (qr.2 - 1) * (Nat.choose (qr.1 + 2 * qr.2) 2 : ℚ)) •
            basisTerm C ϕ qr.1 qr.2
          else 0) := by
      rw [← sum_tri_shift_r n (fun q r =>
        (extCoeff n q (r - 1) * (Nat.choose (q + 2 * r) 2 : ℚ)) • basisTerm C ϕ q r)]
      refine Finset.sum_congr rfl fun qr hqr => ?_
      simp only [tri, Finset.mem_filter] at hqr
      simp [extCoeff, hqr.2, show qr.1 + 2 * (qr.2 + 1) = qr.1 + 2 * qr.2 + 2 by omega]
    rw [hself0, hext_self (fun q r => ((q + 2 * r : ℕ) : ℚ)),
      hext_self (fun q r => (Nat.choose (q + 2 * r) 2 : ℚ)),
      hshift_q1, hshift_q2, hshift_r2]
    simp only [smul_add, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun qr hqr => ?_
    simp only [tri, Finset.mem_filter] at hqr
    have hstep := coeff_step n qr.1 qr.2 hqr.2
    rw [hstep]
    by_cases hq : 1 ≤ qr.1 <;> by_cases hr : 1 ≤ qr.2 <;>
      simp [hq, hr, smul_smul, ← add_smul, ← sub_smul] <;>
      congr 1 <;> dsimp only [α, β] <;> ring

end OMA.P_mo_284268

theorem OMA.solution : type_of% @OMA.S_mo_284268.main :=
  OMA.P_mo_284268.main_proof
