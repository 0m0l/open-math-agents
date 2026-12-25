import OMAStatements.S_mo_470195

open OMA.S_mo_470195 Lean.Grind

namespace OMA.P_mo_470195

variable {K : Type} [Field K]

theorem dot_zero_left (m : Nat) (y : Fin m → K) :
    dot (fun _ => 0) y = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dot, Semiring.zero_mul, ih]
    grind

theorem dot_patch {m : Nat} (a y : Fin m → K) (i : Fin m) (c : K) :
    dot a (patch y i c) = dot a y + a i * (c - y i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have head : patch y 0 c 0 = c := by simp [patch]
      have tail : (fun j : Fin m => patch y 0 c j.succ) = fun j => y j.succ := by
        funext j
        simp [patch, Fin.succ_ne_zero]
      simp only [dot, head, tail]
      grind
    · have head : patch y j.succ c 0 = y 0 := by
        exact if_neg (Ne.symm (Fin.succ_ne_zero j))
      have tail : (fun k : Fin m => patch y j.succ c k.succ) =
          patch (fun k => y k.succ) j c := by
        funext k
        simp [patch, Fin.succ_inj]
      simp only [dot, head, tail, ih]
      grind

end OMA.P_mo_470195

open OMA.P_mo_470195

theorem OMA.solution : type_of% @OMA.S_mo_470195.main := by
  intro K _ n m l r o F connected x
  constructor
  · intro hx y
    have hx' : x = fun _ => x o := funext hx
    have ha : (fun j => x (l j) - x (r j)) = fun _ => 0 := by
      funext j
      rw [hx (l j), hx (r j)]
      grind
    unfold eqn
    rw [ha, dot_zero_left, ← hx']
    grind
  · intro hx
    have edge : ∃ i, x (l i) ≠ x (r i) := by
      apply Classical.byContradiction
      intro hn
      apply hx
      apply connected x
      intro j
      exact Classical.byContradiction (fun hj => hn ⟨j, hj⟩)
    obtain ⟨i, hi⟩ := edge
    let a : Fin m → K := fun j => x (l j) - x (r j)
    let b : K := F (fun _ => x o) - F x
    have ha : a i ≠ 0 := by
      intro hz
      apply hi
      change x (l i) - x (r i) = 0 at hz
      grind
    refine ⟨i, fun y => patch y i ((b - dot a y) / a i), ?_, ?_⟩
    · intro y hy
      constructor
      · change dot a (patch y i ((b - dot a y) / a i)) = b
        rw [dot_patch, hy]
        have hc : a i * ((b - dot a y) / a i) = b - dot a y := by
          rw [CommSemiring.mul_comm (a i), Field.div_mul_cancel ha]
        grind
      · funext j
        by_cases hj : j = i
        · subst j
          simp [patch, hy]
        · simp [patch, hj]
    · intro y hy
      change dot a y = b at hy
      constructor
      · simp [patch]
      · have hnum : b - dot a (patch y i 0) = y i * a i := by
          rw [dot_patch]
          grind
        have hc : (b - dot a (patch y i 0)) / a i = y i := by
          rw [hnum, Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel ha,
            Semiring.mul_one]
        change patch (patch y i 0) i ((b - dot a (patch y i 0)) / a i) = y
        rw [hc]
        funext j
        by_cases hj : j = i
        · subst j
          simp [patch]
        · simp [patch, hj]
