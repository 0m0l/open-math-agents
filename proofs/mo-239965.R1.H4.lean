import OMAReductions.R_mo_239965_R1

/-! Agent: codex
Model: gpt-6
-/

open OMA.S_mo_239965 OMA.R_mo_239965_R1
open scoped BigOperators

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_239965_R1.H4 := by
  classical
  intro R _ r c A h B u v p q t w ha hb ht hw b hrep
  let W : B.carrier →+ A.carrier := AddMonoidHom.mk' w hw.map_add
  let T : A.carrier →+ R := AddMonoidHom.mk' t ht.map_add
  let C : R →+ A.carrier := AddMonoidHom.mk' A.algebraMap A.map_add
  have hwp (z : A.carrier) : w (p.toFun z) = A.algebraMap (t z) := by
    obtain ⟨a, hz, _⟩ := ha.basis_repr z
    rw [hz, add_sum p.toFun p.map_add, add_sum t ht.map_add]
    change W (∑ i : Fin r, p.toFun (A.algebraMap (a i) * h ^ i.val)) =
      C (∑ i : Fin r, t (A.algebraMap (a i) * h ^ i.val))
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change w (p.toFun (A.algebraMap (a i) * h ^ i.val)) =
      A.algebraMap (t (A.algebraMap (a i) * h ^ i.val))
    rw [p.map_mul, p.commutes, hom_pow, hb.pr1_h, ht.map_smul, ht.push_pow,
      ← q.commutes, hw.proj_formula, hw.push_pow]
    split_ifs <;> simp [A.map_zero]
  have row (x : A.carrier) (j : Fin r) :
      w (p.toFun x * (p.toFun (b j) * v ^ j.val)) =
        A.algebraMap (t (x * b j)) * h ^ j.val := by
    rw [← mul_assoc, ← p.map_mul, ← hb.pr2_h, ← hom_pow q h j.val,
      mul_comm (p.toFun (x * b j)), hw.proj_formula, hwp, mul_comm]
  have ev (x : A.carrier) :
      (∑ j : Fin r, A.algebraMap (t (x * b j)) * h ^ j.val) = x := by
    have hx := hrep x
    rw [sum_fin, Finset.mul_sum] at hx
    change W (∑ j : Fin r, p.toFun x * (p.toFun (b j) * v ^ j.val)) = x at hx
    rw [map_sum] at hx
    calc
      _ = ∑ j : Fin r, W (p.toFun x * (p.toFun (b j) * v ^ j.val)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (row x j).symm
      _ = x := hx
  have dual (i j : Fin r) : t (h ^ i.val * b j) = if i = j then 1 else 0 := by
    obtain ⟨a, _, hu⟩ := ha.basis_repr (h ^ i.val)
    have h₁ : ∀ j : Fin r, t (h ^ i.val * b j) = a j := by
      apply hu
      rw [sum_fin]
      exact (ev _).symm
    have h₂ : ∀ j : Fin r, (if i = j then (1 : R) else 0) = a j := by
      apply hu
      rw [sum_fin]
      simp [apply_ite, A.map_one, A.map_zero, ite_mul]
    exact (h₁ j).trans (h₂ j).symm
  refine ⟨dual, ?_⟩
  intro D E he
  have tensor (z : A.carrier) (i j : Fin r) (a : R) :
      w (p.toFun z * (B.algebraMap a * u ^ i.val * v ^ j.val)) =
        A.algebraMap (a * t (z * h ^ i.val)) * h ^ j.val := by
    have e : p.toFun z * (B.algebraMap a * u ^ i.val * v ^ j.val) =
        q.toFun (A.algebraMap a) * (p.toFun (z * h ^ i.val) * q.toFun (h ^ j.val)) := by
      rw [q.commutes, p.map_mul, hom_pow, hb.pr1_h, hom_pow, hb.pr2_h]
      ac_rfl
    rw [e, hw.proj_formula, mul_comm (p.toFun (z * h ^ i.val)), hw.proj_formula,
      hwp, A.map_mul]
    ac_rfl
  have pair (z : A.carrier) (a : Fin r → Fin r → R) :
      w (p.toFun z * finSum (fun i : Fin r => finSum (fun j : Fin r =>
        B.algebraMap (a i j) * u ^ i.val * v ^ j.val))) =
        ∑ j : Fin r, A.algebraMap (∑ i : Fin r, a i j * t (z * h ^ i.val)) * h ^ j.val := by
    simp only [sum_fin, Finset.mul_sum]
    change W (∑ i : Fin r, ∑ j : Fin r,
      p.toFun z * (B.algebraMap (a i j) * u ^ i.val * v ^ j.val)) = _
    simp only [map_sum]
    change (∑ i : Fin r, ∑ j : Fin r,
      w (p.toFun z * (B.algebraMap (a i j) * u ^ i.val * v ^ j.val))) = _
    simp only [tensor]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    let F : R →+ A.carrier := C
    change (∑ i : Fin r, F (a i j * t (z * h ^ i.val)) * h ^ j.val) =
      F (∑ i : Fin r, a i j * t (z * h ^ i.val)) * h ^ j.val
    rw [map_sum, Finset.sum_mul]
  have eval (a : Fin r → Fin r → R) (k : Fin r) :
      (∑ j : Fin r, A.algebraMap (∑ i : Fin r, a i j * t (b k * h ^ i.val)) * h ^ j.val) =
        ∑ j : Fin r, A.algebraMap (a k j) * h ^ j.val := by
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    rw [Finset.sum_eq_single k]
    · rw [mul_comm (b k), dual, if_pos rfl, mul_one]
    · intro i _ hi
      rw [mul_comm (b k), dual, if_neg hi, mul_zero]
    · simp
  obtain ⟨a, hD, _⟩ := hb.kunneth_basis D
  obtain ⟨d, hE, _⟩ := hb.kunneth_basis E
  have eqrow (k : Fin r) :
      (∑ j : Fin r, A.algebraMap (a k j) * h ^ j.val) =
        ∑ j : Fin r, A.algebraMap (d k j) * h ^ j.val := by
    have hh := congrFun he (b k)
    change w (p.toFun (b k) * D) = w (p.toFun (b k) * E) at hh
    rw [hD, hE, pair, pair, eval, eval] at hh
    exact hh
  have eqcoeff (k j : Fin r) : a k j = d k j := by
    obtain ⟨c', _, hc'⟩ := ha.basis_repr (∑ l : Fin r, A.algebraMap (a k l) * h ^ l.val)
    have ha' : ∀ l, a k l = c' l := hc' (a k) (sum_fin _).symm
    have hd' : ∀ l, d k l = c' l := hc' (d k) (by rw [sum_fin, eqrow])
    exact (ha' j).trans (hd' j).symm
  rw [hD, hE]
  have : a = d := funext fun i => funext fun j => eqcoeff i j
  rw [this]
