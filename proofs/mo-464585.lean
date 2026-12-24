import OMAStatements.S_mo_464585

namespace OMA.S_mo_464585.Proof

open OMA.S_mo_464585

/-! ## Section 1: Basic CommRingData, CommAlgData, LieAlgData, and LieActionOnAlg helpers -/

private theorem ring_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_right_neg (R : CommRingData) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_add_left_cancel (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply ring_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, ring_add_zero]

private theorem ring_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem alg_add_zero {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem alg_add_right_neg {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem alg_add_left_cancel {R : CommRingData} (A : CommAlgData R) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem alg_neg_eq_of_add_eq_zero {R : CommRingData} (A : CommAlgData R) {a b : A.Carrier}
    (h : A.add a b = A.zero) : b = A.neg a := by
  apply alg_add_left_cancel A (a := a)
  rw [h, alg_add_right_neg]

private theorem alg_neg_zero {R : CommRingData} (A : CommAlgData R) : A.neg A.zero = A.zero :=
  (alg_neg_eq_of_add_eq_zero A (A.zero_add A.zero)).symm

private theorem alg_neg_neg {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.neg (A.neg a) = a :=
  (alg_neg_eq_of_add_eq_zero A (A.add_left_neg a)).symm

private theorem alg_neg_add {R : CommRingData} (A : CommAlgData R) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply alg_neg_eq_of_add_eq_zero A
  calc A.add (A.add a b) (A.add (A.neg a) (A.neg b))
      = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by
          rw [A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc (A.neg a), ← A.add_assoc]
    _ = A.zero := by rw [alg_add_right_neg, alg_add_right_neg, A.zero_add]

private theorem alg_mul_one {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

private theorem alg_right_distrib {R : CommRingData} (A : CommAlgData R) (a b c : A.Carrier) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]

private theorem alg_mul_zero {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.mul a A.zero = A.zero := by
  apply alg_add_left_cancel A (a := A.mul a A.zero)
  rw [← A.left_distrib, A.zero_add, alg_add_zero]

private theorem alg_zero_mul {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.mul A.zero a = A.zero := by
  rw [A.mul_comm, alg_mul_zero]

private theorem alg_mul_neg {R : CommRingData} (A : CommAlgData R) (a b : A.Carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  apply alg_neg_eq_of_add_eq_zero A
  rw [← A.left_distrib, alg_add_right_neg, alg_mul_zero]

private theorem alg_neg_mul {R : CommRingData} (A : CommAlgData R) (a b : A.Carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  rw [A.mul_comm, alg_mul_neg, A.mul_comm]

private theorem alg_smul_zero {R : CommRingData} (A : CommAlgData R) (r : R.Carrier) :
    A.smul r A.zero = A.zero := by
  apply alg_add_left_cancel A (a := A.smul r A.zero)
  rw [← A.smul_add, A.zero_add, alg_add_zero]

private theorem alg_zero_smul {R : CommRingData} (A : CommAlgData R) (a : A.Carrier) :
    A.smul R.zero a = A.zero := by
  apply alg_add_left_cancel A (a := A.smul R.zero a)
  rw [← A.add_smul, R.zero_add, alg_add_zero]

private theorem alg_smul_neg {R : CommRingData} (A : CommAlgData R) (r : R.Carrier) (a : A.Carrier) :
    A.smul r (A.neg a) = A.neg (A.smul r a) := by
  apply alg_neg_eq_of_add_eq_zero A
  rw [← A.smul_add, alg_add_right_neg, alg_smul_zero]

private theorem alg_smul_mul_right {R : CommRingData} (A : CommAlgData R) (r : R.Carrier) (a b : A.Carrier) :
    A.mul a (A.smul r b) = A.smul r (A.mul a b) := by
  rw [A.mul_comm, ← A.smul_mul_assoc, A.mul_comm]

private instance {R : CommRingData} (A : CommAlgData R) : Std.Associative A.add := ⟨A.add_assoc⟩
private instance {R : CommRingData} (A : CommAlgData R) : Std.Commutative A.add := ⟨A.add_comm⟩
private instance {R : CommRingData} (A : CommAlgData R) : Std.Associative A.mul := ⟨A.mul_assoc⟩
private instance {R : CommRingData} (A : CommAlgData R) : Std.Commutative A.mul := ⟨A.mul_comm⟩

private theorem lie_add_zero {R : CommRingData} (g : LieAlgData R) (x : g.Carrier) :
    g.add x g.zero = x := by
  rw [g.add_comm, g.zero_add]

private theorem lie_add_right_neg {R : CommRingData} (g : LieAlgData R) (x : g.Carrier) :
    g.add x (g.neg x) = g.zero := by
  rw [g.add_comm, g.add_left_neg]

private theorem lie_add_left_cancel {R : CommRingData} (g : LieAlgData R) {x y z : g.Carrier}
    (h : g.add x y = g.add x z) : y = z := by
  have h1 := congrArg (g.add (g.neg x)) h
  rw [← g.add_assoc, ← g.add_assoc, g.add_left_neg, g.zero_add, g.zero_add] at h1
  exact h1

private theorem lie_neg_eq_of_add_eq_zero {R : CommRingData} (g : LieAlgData R) {x y : g.Carrier}
    (h : g.add x y = g.zero) : y = g.neg x := by
  apply lie_add_left_cancel g (x := x)
  rw [h, lie_add_right_neg]

private theorem lie_bracket_zero_right {R : CommRingData} (g : LieAlgData R) (x : g.Carrier) :
    g.bracket x g.zero = g.zero := by
  apply lie_add_left_cancel g (x := g.bracket x g.zero)
  rw [← g.bracket_add_right, g.zero_add, lie_add_zero]

private theorem lie_bracket_zero_left {R : CommRingData} (g : LieAlgData R) (x : g.Carrier) :
    g.bracket g.zero x = g.zero := by
  apply lie_add_left_cancel g (x := g.bracket g.zero x)
  rw [← g.bracket_add_left, g.zero_add, lie_add_zero]

private theorem lie_bracket_skew {R : CommRingData} (g : LieAlgData R) (x y : g.Carrier) :
    g.bracket y x = g.neg (g.bracket x y) := by
  apply lie_neg_eq_of_add_eq_zero g
  have h := g.bracket_self (g.add x y)
  rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right,
      g.bracket_self x, g.bracket_self y, g.zero_add, lie_add_zero] at h
  exact h

private theorem lie_bracket_neg_right {R : CommRingData} (g : LieAlgData R) (x y : g.Carrier) :
    g.bracket x (g.neg y) = g.neg (g.bracket x y) := by
  apply lie_neg_eq_of_add_eq_zero g
  rw [← g.bracket_add_right, lie_add_right_neg, lie_bracket_zero_right]

private theorem lie_bracket_neg_left {R : CommRingData} (g : LieAlgData R) (x y : g.Carrier) :
    g.bracket (g.neg x) y = g.neg (g.bracket x y) := by
  apply lie_neg_eq_of_add_eq_zero g
  rw [← g.bracket_add_left, lie_add_right_neg, lie_bracket_zero_left]

private theorem lie_jacobi_deriv {R : CommRingData} (g : LieAlgData R) (x y z : g.Carrier) :
    g.bracket x (g.bracket y z) =
    g.add (g.bracket (g.bracket x y) z) (g.bracket y (g.bracket x z)) := by
  have hj := g.jacobi x y z
  have h1 : g.bracket y (g.bracket z x) = g.neg (g.bracket y (g.bracket x z)) := by
    rw [lie_bracket_skew g x z, lie_bracket_neg_right]
  have h2 : g.bracket z (g.bracket x y) = g.neg (g.bracket (g.bracket x y) z) :=
    lie_bracket_skew g (g.bracket x y) z
  rw [h1, h2] at hj
  have h3 := congrArg (fun t => g.add t (g.add (g.bracket (g.bracket x y) z) (g.bracket y (g.bracket x z)))) hj
  rw [g.zero_add] at h3
  have h4 : g.add (g.add (g.add (g.bracket x (g.bracket y z)) (g.neg (g.bracket y (g.bracket x z))))
        (g.neg (g.bracket (g.bracket x y) z)))
      (g.add (g.bracket (g.bracket x y) z) (g.bracket y (g.bracket x z))) =
      g.bracket x (g.bracket y z) := by
    rw [g.add_assoc, ← g.add_assoc (g.neg (g.bracket (g.bracket x y) z)), g.add_left_neg, g.zero_add,
        g.add_assoc, g.add_left_neg, lie_add_zero]
  rw [h4] at h3
  exact h3

private theorem act_zero_alg {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) (x : g.Carrier) : act.act x A.zero = A.zero := by
  apply alg_add_left_cancel A (a := act.act x A.zero)
  rw [← act.act_add_alg, A.zero_add, alg_add_zero]

private theorem act_neg_alg {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) (x : g.Carrier) (a : A.Carrier) :
    act.act x (A.neg a) = A.neg (act.act x a) := by
  apply alg_neg_eq_of_add_eq_zero A
  rw [← act.act_add_alg, alg_add_right_neg, act_zero_alg]

private theorem act_zero_vec {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) (a : A.Carrier) : act.act g.zero a = A.zero := by
  apply alg_add_left_cancel A (a := act.act g.zero a)
  rw [← act.act_add_vec, g.zero_add, alg_add_zero]

/-! ## Section 2: Tuple, finSumAlg, and AltForm helpers -/

private theorem altForm_ext {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    {ω1 ω2 : AltForm R g A p} (h : ∀ v, ω1.toFun v = ω2.toFun v) : ω1 = ω2 := by
  cases ω1; cases ω2; simp only [AltForm.mk.injEq]; exact funext h

private theorem updateFin_self {α : Type} {p : Nat} (v : Fin p → α) (i : Fin p) :
    updateFin v i (v i) = v := by
  funext k; dsimp only [updateFin]
  by_cases h : k = i
  · subst h; rw [if_pos rfl]
  · rw [if_neg h]

private theorem updateFin_eq {α : Type} {p : Nat} (v : Fin p → α) (i : Fin p) (x : α) :
    updateFin v i x i = x := by
  dsimp only [updateFin]; rw [if_pos rfl]

private theorem updateFin_ne {α : Type} {p : Nat} (v : Fin p → α) {i k : Fin p} (h : k ≠ i) (x : α) :
    updateFin v i x k = v k := by
  dsimp only [updateFin]; rw [if_neg h]

private theorem updateFin_idem {α : Type} {p : Nat} (v : Fin p → α) (i : Fin p) (x y : α) :
    updateFin (updateFin v i x) i y = updateFin v i y := by
  funext k; dsimp only [updateFin]
  by_cases h : k = i
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg h, if_neg h]

private theorem updateFin_comm {α : Type} {p : Nat} (v : Fin p → α) {i j : Fin p} (hij : i ≠ j) (x y : α) :
    updateFin (updateFin v i x) j y = updateFin (updateFin v j y) i x := by
  funext k; dsimp only [updateFin]
  by_cases hkj : k = j
  · subst hkj; rw [if_pos rfl, if_neg hij.symm, if_pos rfl]
  · rw [if_neg hkj]
    by_cases hki : k = i
    · subst hki; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hki, if_neg hki, if_neg hkj]

private theorem consFin_tailFin {α : Type} {p : Nat} (v : Fin (p + 1) → α) :
    consFin (v ⟨0, Nat.zero_lt_succ p⟩) (tailFin v) = v := by
  funext k; cases k with
  | mk kv hkv =>
    cases kv with
    | zero => rfl
    | succ m => rfl

private theorem tailFin_consFin {α : Type} {p : Nat} (x : α) (v : Fin p → α) :
    tailFin (consFin x v) = v := by
  funext k; rfl

private theorem consFin_updateFin {α : Type} {p : Nat} (x : α) (v : Fin p → α) (i : Fin p) (y : α) :
    consFin x (updateFin v i y) = updateFin (consFin x v) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ y := by
  funext k; cases k with
  | mk kv hkv =>
    cases kv with
    | zero => rfl
    | succ m =>
      dsimp only [consFin, updateFin]
      by_cases hm : (⟨m, Nat.lt_of_succ_lt_succ hkv⟩ : Fin p) = i
      · subst hm; rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨m + 1, hkv⟩ : Fin (p + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
          intro heq; apply hm; cases i with | mk iv hiv =>
          have : m = iv := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl
        rw [if_neg hm, if_neg hne]

private theorem updateFin_zero_consFin {α : Type} {p : Nat} (x y : α) (v : Fin p → α) :
    updateFin (consFin x v) ⟨0, Nat.zero_lt_succ p⟩ y = consFin y v := by
  funext k; cases k with
  | mk kv hkv =>
    cases kv with
    | zero => rfl
    | succ m => rfl

private theorem altForm_zero_slot {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (ω : AltForm R g A p) (v : Fin p → g.Carrier) (i : Fin p) :
    ω.toFun (updateFin v i g.zero) = A.zero := by
  apply alg_add_left_cancel A (a := ω.toFun (updateFin v i g.zero))
  rw [← ω.map_add, g.zero_add, alg_add_zero]

private theorem altForm_neg_slot {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (ω : AltForm R g A p) (v : Fin p → g.Carrier) (i : Fin p) (x : g.Carrier) :
    ω.toFun (updateFin v i (g.neg x)) = A.neg (ω.toFun (updateFin v i x)) := by
  apply alg_neg_eq_of_add_eq_zero A
  rw [← ω.map_add, lie_add_right_neg, altForm_zero_slot]

private theorem altForm_skew {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (ω : AltForm R g A p) (v : Fin p → g.Carrier) {i j : Fin p} (hij : i ≠ j) (x y : g.Carrier) :
    ω.toFun (updateFin (updateFin v i y) j x) =
    A.neg (ω.toFun (updateFin (updateFin v i x) j y)) := by
  apply alg_neg_eq_of_add_eq_zero A
  have h0 : ω.toFun (updateFin (updateFin v i (g.add x y)) j (g.add x y)) = A.zero := by
    apply ω.map_alt _ i j hij
    rw [updateFin_ne _ hij, updateFin_eq, updateFin_eq]
  have h1 : updateFin (updateFin v i (g.add x y)) j x = updateFin (updateFin v j x) i (g.add x y) := updateFin_comm v hij _ _
  have h2 : updateFin (updateFin v i (g.add x y)) j y = updateFin (updateFin v j y) i (g.add x y) := updateFin_comm v hij _ _
  rw [ω.map_add, h1, h2, ω.map_add, ω.map_add] at h0
  have hxx : ω.toFun (updateFin (updateFin v j x) i x) = A.zero := by
    apply ω.map_alt _ i j hij
    rw [updateFin_eq, updateFin_ne _ hij.symm, updateFin_eq]
  have hyy : ω.toFun (updateFin (updateFin v j y) i y) = A.zero := by
    apply ω.map_alt _ i j hij
    rw [updateFin_eq, updateFin_ne _ hij.symm, updateFin_eq]
  rw [hxx, hyy, A.zero_add, alg_add_zero, updateFin_comm _ hij.symm, updateFin_comm _ hij.symm, A.add_comm] at h0
  exact h0

private theorem finSumAlg_congr {R : CommRingData} (A : CommAlgData R) {p : Nat}
    {f1 f2 : Fin p → A.Carrier} (h : ∀ k, f1 k = f2 k) :
    finSumAlg A f1 = finSumAlg A f2 := by
  induction p with
  | zero => rfl
  | succ n ih =>
    simp only [finSumAlg, h ⟨0, Nat.zero_lt_succ n⟩]
    congr 1; exact ih (fun k => h _)

private theorem finSumAlg_zero {R : CommRingData} (A : CommAlgData R) {p : Nat} :
    finSumAlg A (fun (_ : Fin p) => A.zero) = A.zero := by
  induction p with
  | zero => rfl
  | succ n ih => simp only [finSumAlg, A.zero_add]; exact ih

private theorem finSumAlg_add {R : CommRingData} (A : CommAlgData R) {p : Nat}
    (f1 f2 : Fin p → A.Carrier) :
    finSumAlg A (fun k => A.add (f1 k) (f2 k)) = A.add (finSumAlg A f1) (finSumAlg A f2) := by
  induction p with
  | zero => simp only [finSumAlg, A.zero_add]
  | succ n ih =>
    simp only [finSumAlg, ih]
    ac_rfl

private theorem finSumAlg_neg {R : CommRingData} (A : CommAlgData R) {p : Nat}
    (f : Fin p → A.Carrier) :
    finSumAlg A (fun k => A.neg (f k)) = A.neg (finSumAlg A f) := by
  induction p with
  | zero => exact (alg_neg_zero A).symm
  | succ n ih => simp only [finSumAlg, ih, alg_neg_add]

private theorem finSumAlg_smul {R : CommRingData} (A : CommAlgData R) {p : Nat}
    (r : R.Carrier) (f : Fin p → A.Carrier) :
    finSumAlg A (fun k => A.smul r (f k)) = A.smul r (finSumAlg A f) := by
  induction p with
  | zero => exact (alg_smul_zero A r).symm
  | succ n ih => simp only [finSumAlg, ih, A.smul_add]

private theorem finSumAlg_act {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x : g.Carrier) (f : Fin p → A.Carrier) :
    act.act x (finSumAlg A f) = finSumAlg A (fun k => act.act x (f k)) := by
  induction p with
  | zero => exact act_zero_alg act x
  | succ n ih => simp only [finSumAlg, act.act_add_alg, ih]

private theorem finSumAlg_swap {R : CommRingData} (A : CommAlgData R) {p q : Nat}
    (f : Fin p → Fin q → A.Carrier) :
    finSumAlg A (fun i => finSumAlg A (fun j => f i j)) =
    finSumAlg A (fun j => finSumAlg A (fun i => f i j)) := by
  induction p with
  | zero => simp only [finSumAlg, finSumAlg_zero]
  | succ n ih =>
    simp only [finSumAlg, ih, finSumAlg_add]

private theorem finSumAlg_pair_cancel {R : CommRingData} (A : CommAlgData R) {p : Nat}
    (f : Fin p → A.Carrier) (i j : Fin p) (hij : i ≠ j)
    (hzero : ∀ k, k ≠ i → k ≠ j → f k = A.zero)
    (hcancel : A.add (f i) (f j) = A.zero) :
    finSumAlg A f = A.zero := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [finSumAlg]
    cases i with | mk iv hiv =>
    cases j with | mk jv hjv =>
    cases iv with
    | zero =>
      cases jv with
      | zero => exact absurd rfl hij
      | succ j' =>
        have htail : finSumAlg A (fun (k : Fin n) => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) =
            f ⟨j' + 1, hjv⟩ := by
          have hsingle : ∀ (m : Nat) (h : Fin m → A.Carrier) (idx : Fin m),
              (∀ k, k ≠ idx → h k = A.zero) → finSumAlg A h = h idx := by
            intro m; induction m with
            | zero => intro h idx; exact Fin.elim0 idx
            | succ m' ihm =>
              intro h idx h0
              simp only [finSumAlg]
              cases idx with | mk iv' hiv' =>
              cases iv' with
              | zero =>
                have hz : finSumAlg A (fun (k : Fin m') => h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = A.zero := by
                  rw [finSumAlg_congr A (f2 := fun _ => A.zero) (fun k => h0 _ (by intro heq; cases heq)), finSumAlg_zero]
                rw [hz, alg_add_zero]
              | succ iv'' =>
                rw [h0 ⟨0, Nat.zero_lt_succ m'⟩ (by intro heq; cases heq), A.zero_add]
                exact ihm _ ⟨iv'', Nat.lt_of_succ_lt_succ hiv'⟩ (fun k hk => h0 _ (by
                  intro heq; apply hk; cases k with | mk kv hkv =>
                  have : kv = iv'' := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl))
          exact hsingle n _ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ (fun k hk => hzero _ (by intro heq; cases heq) (by
            intro heq; apply hk; cases k with | mk kv hkv =>
            have : kv = j' := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl))
        rw [htail]; exact hcancel
    | succ i' =>
      cases jv with
      | zero =>
        have htail : finSumAlg A (fun (k : Fin n) => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) =
            f ⟨i' + 1, hiv⟩ := by
          have hsingle : ∀ (m : Nat) (h : Fin m → A.Carrier) (idx : Fin m),
              (∀ k, k ≠ idx → h k = A.zero) → finSumAlg A h = h idx := by
            intro m; induction m with
            | zero => intro h idx; exact Fin.elim0 idx
            | succ m' ihm =>
              intro h idx h0
              simp only [finSumAlg]
              cases idx with | mk iv' hiv' =>
              cases iv' with
              | zero =>
                have hz : finSumAlg A (fun (k : Fin m') => h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = A.zero := by
                  rw [finSumAlg_congr A (f2 := fun _ => A.zero) (fun k => h0 _ (by intro heq; cases heq)), finSumAlg_zero]
                rw [hz, alg_add_zero]
              | succ iv'' =>
                rw [h0 ⟨0, Nat.zero_lt_succ m'⟩ (by intro heq; cases heq), A.zero_add]
                exact ihm _ ⟨iv'', Nat.lt_of_succ_lt_succ hiv'⟩ (fun k hk => h0 _ (by
                  intro heq; apply hk; cases k with | mk kv hkv =>
                  have : kv = iv'' := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl))
          exact hsingle n _ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ (fun k hk => hzero _ (by
            intro heq; apply hk; cases k with | mk kv hkv =>
            have : kv = i' := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl) (by intro heq; cases heq))
        rw [htail, A.add_comm]; exact hcancel
      | succ j' =>
        rw [hzero ⟨0, Nat.zero_lt_succ n⟩ (by intro heq; cases heq) (by intro heq; cases heq), A.zero_add]
        apply ih _ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩
        · intro heq; apply hij; have : i' = j' := congrArg Fin.val heq; subst this; rfl
        · intro k hki hkj
          apply hzero
          · intro heq; apply hki; cases k with | mk kv hkv =>
            have : kv = i' := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl
          · intro heq; apply hkj; cases k with | mk kv hkv =>
            have : kv = j' := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl
        · exact hcancel

/-! ## Section 3: Part 1 — Chevalley-Eilenberg Complex in All Degrees -/

private def ceLieDeriv {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x : g.Carrier) (ω : AltForm R g A p) : AltForm R g A p where
  toFun := ceLieDerivFun act x ω
  map_add := fun v i y z => by
    simp only [ceLieDerivFun, ω.map_add, act.act_add_alg]
    have hsum : finSumAlg A (fun k => ω.toFun (updateFin (updateFin v i (g.add y z)) k (g.bracket x (updateFin v i (g.add y z) k)))) =
        A.add (finSumAlg A (fun k => ω.toFun (updateFin (updateFin v i y) k (g.bracket x (updateFin v i y k)))))
              (finSumAlg A (fun k => ω.toFun (updateFin (updateFin v i z) k (g.bracket x (updateFin v i z k))))) := by
      rw [← finSumAlg_add]
      apply finSumAlg_congr A; intro k
      by_cases hki : k = i
      · subst hki
        rw [updateFin_eq, updateFin_eq, updateFin_eq, updateFin_idem, updateFin_idem, updateFin_idem,
            g.bracket_add_right, ω.map_add]
      · rw [updateFin_ne _ hki, updateFin_ne _ hki, updateFin_ne _ hki,
            updateFin_comm _ (Ne.symm hki), updateFin_comm _ (Ne.symm hki), updateFin_comm _ (Ne.symm hki),
            ω.map_add]
    rw [hsum, alg_neg_add]; ac_rfl
  map_smul := fun v i r y => by
    simp only [ceLieDerivFun, ω.map_smul, act.act_smul_alg]
    have hsum : finSumAlg A (fun k => ω.toFun (updateFin (updateFin v i (g.smul r y)) k (g.bracket x (updateFin v i (g.smul r y) k)))) =
        A.smul r (finSumAlg A (fun k => ω.toFun (updateFin (updateFin v i y) k (g.bracket x (updateFin v i y k))))) := by
      rw [← finSumAlg_smul]
      apply finSumAlg_congr A; intro k
      by_cases hki : k = i
      · subst hki
        rw [updateFin_eq, updateFin_eq, updateFin_idem, updateFin_idem, g.bracket_smul_right, ω.map_smul]
      · rw [updateFin_ne _ hki, updateFin_ne _ hki, updateFin_comm _ (Ne.symm hki), updateFin_comm _ (Ne.symm hki), ω.map_smul]
    rw [hsum, ← alg_smul_neg, ← A.smul_add]
  map_alt := fun v i j hij hv => by
    simp only [ceLieDerivFun]
    rw [ω.map_alt v i j hij hv, act_zero_alg, A.zero_add]
    have hsum : finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket x (v k)))) = A.zero := by
      apply finSumAlg_pair_cancel A _ i j hij
      · intro k hki hkj
        apply ω.map_alt _ i j hij
        rw [updateFin_ne _ hki.symm, updateFin_ne _ hkj.symm, hv]
      · have h1 : updateFin v i (g.bracket x (v i)) = updateFin (updateFin v i (g.bracket x (v i))) j (v i) := by
          rw [hv, updateFin_comm _ hij, updateFin_self]
        have h2 : updateFin v j (g.bracket x (v j)) = updateFin (updateFin v i (v i)) j (g.bracket x (v i)) := by
          rw [← hv, updateFin_self]
        rw [h1, h2, altForm_skew ω v hij (g.bracket x (v i)) (v i), alg_add_right_neg]
    rw [hsum, alg_neg_zero]

private theorem ceLieDeriv_add_vec {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x y : g.Carrier) (ω : AltForm R g A p) (v : Fin p → g.Carrier) :
    ceLieDerivFun act (g.add x y) ω v = A.add (ceLieDerivFun act x ω v) (ceLieDerivFun act y ω v) := by
  simp only [ceLieDerivFun, act.act_add_vec]
  have hsum : finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket (g.add x y) (v k)))) =
      A.add (finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket x (v k)))))
            (finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket y (v k))))) := by
    rw [← finSumAlg_add]
    apply finSumAlg_congr A; intro k
    rw [g.bracket_add_left, ω.map_add]
  rw [hsum, alg_neg_add]; ac_rfl

private theorem ceLieDeriv_smul_vec {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (r : R.Carrier) (x : g.Carrier) (ω : AltForm R g A p) (v : Fin p → g.Carrier) :
    ceLieDerivFun act (g.smul r x) ω v = A.smul r (ceLieDerivFun act x ω v) := by
  simp only [ceLieDerivFun, act.act_smul_vec]
  have hsum : finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket (g.smul r x) (v k)))) =
      A.smul r (finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket x (v k))))) := by
    rw [← finSumAlg_smul]
    apply finSumAlg_congr A; intro k
    rw [g.bracket_smul_left, ω.map_smul]
  rw [hsum, ← alg_smul_neg, ← A.smul_add]

private theorem ceLieDeriv_iota {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x y : g.Carrier) (ω : AltForm R g A (p + 1)) (v : Fin p → g.Carrier) :
    ceLieDerivFun act x ω (consFin y v) =
    A.add (ceLieDerivFun act x (ceIota y ω) v) (A.neg (ω.toFun (consFin (g.bracket x y) v))) := by
  simp only [ceLieDerivFun, ceIota, finSumAlg, consFin]
  rw [updateFin_zero_consFin]
  have htail : finSumAlg A (fun (k : Fin p) => ω.toFun (updateFin (consFin y v) ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ (g.bracket x (v k)))) =
      finSumAlg A (fun k => ω.toFun (consFin y (updateFin v k (g.bracket x (v k))))) := by
    apply finSumAlg_congr A; intro k
    rw [consFin_updateFin]
  rw [htail, alg_neg_add]; ac_rfl

private theorem ceIota_zero {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {p : Nat}
    (x : g.Carrier) (ω : AltForm R g A (p + 2)) (v : Fin p → g.Carrier) :
    (ceIota x (ceIota x ω)).toFun v = A.zero := by
  simp only [ceIota]
  exact ω.map_alt (consFin x (consFin x v)) ⟨0, Nat.zero_lt_succ (p + 1)⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ p)⟩
    (by intro h; cases h) rfl

private theorem ceDiffFun_zero_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : ∀ {p : Nat} (ω : AltForm R g A p),
    (∀ v, ω.toFun v = A.zero) → ∀ v, ceDiffFun act ω v = A.zero
  | 0, ω, h, v => by simp only [ceDiffFun, h, act_zero_alg]
  | p + 1, ω, h, v => by
    simp only [ceDiffFun, ceLieDerivFun, h, act_zero_alg, finSumAlg_zero, alg_neg_zero, A.zero_add]
    rw [ceDiffFun_zero_form act (ceIota _ ω) (fun u => h _), alg_neg_zero]

private theorem ceDiffFun_add_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : ∀ {p : Nat} (ω1 ω2 ω3 : AltForm R g A p),
    (∀ v, ω3.toFun v = A.add (ω1.toFun v) (ω2.toFun v)) →
    ∀ v, ceDiffFun act ω3 v = A.add (ceDiffFun act ω1 v) (ceDiffFun act ω2 v)
  | 0, ω1, ω2, ω3, h, v => by simp only [ceDiffFun, h, act.act_add_alg]
  | p + 1, ω1, ω2, ω3, h, v => by
    simp only [ceDiffFun]
    have hL : ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω3 (tailFin v) =
        A.add (ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω1 (tailFin v))
              (ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω2 (tailFin v)) := by
      simp only [ceLieDerivFun, h, act.act_add_alg, finSumAlg_add, alg_neg_add]; ac_rfl
    have hD := ceDiffFun_add_form act (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω1)
      (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω2) (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω3)
      (fun u => h (consFin _ u)) (tailFin v)
    rw [hL, hD, alg_neg_add]; ac_rfl

private theorem ceDiffFun_smul_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : ∀ {p : Nat} (r : R.Carrier) (ω1 ω2 : AltForm R g A p),
    (∀ v, ω2.toFun v = A.smul r (ω1.toFun v)) →
    ∀ v, ceDiffFun act ω2 v = A.smul r (ceDiffFun act ω1 v)
  | 0, r, ω1, ω2, h, v => by simp only [ceDiffFun, h, act.act_smul_alg]
  | p + 1, r, ω1, ω2, h, v => by
    simp only [ceDiffFun]
    have hL : ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω2 (tailFin v) =
        A.smul r (ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω1 (tailFin v)) := by
      simp only [ceLieDerivFun, h, act.act_smul_alg, finSumAlg_smul, ← alg_smul_neg, ← A.smul_add]
    have hD := ceDiffFun_smul_form act r (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω1)
      (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω2) (fun u => h (consFin _ u)) (tailFin v)
    rw [hL, hD, ← alg_smul_neg, ← A.smul_add]

private theorem ceDiffFun_neg_form {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : ∀ {p : Nat} (ω1 ω2 : AltForm R g A p),
    (∀ v, ω2.toFun v = A.neg (ω1.toFun v)) →
    ∀ v, ceDiffFun act ω2 v = A.neg (ceDiffFun act ω1 v)
  | 0, ω1, ω2, h, v => by simp only [ceDiffFun, h, act_neg_alg]
  | p + 1, ω1, ω2, h, v => by
    simp only [ceDiffFun]
    have hL : ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω2 (tailFin v) =
        A.neg (ceLieDerivFun act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω1 (tailFin v)) := by
      simp only [ceLieDerivFun, h, act_neg_alg, finSumAlg_neg, alg_neg_add]
    have hD := ceDiffFun_neg_form act (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω1)
      (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω2) (fun u => h (consFin _ u)) (tailFin v)
    rw [hL, hD, alg_neg_add]

private def ceDiffAux {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : ∀ {p : Nat} (ω : AltForm R g A p),
    { α : AltForm R g A (p + 1) // ∀ v, α.toFun v = ceDiffFun act ω v }
  | 0, ω =>
    ⟨{ toFun := ceDiffFun act ω
       map_add := fun v i x y => by
         cases i with | mk iv hiv =>
         cases iv with
         | zero =>
           simp only [ceDiffFun, updateFin_eq]
           have ht : ∀ u : Fin 1 → g.Carrier, tailFin u = fun k => Fin.elim0 k := fun _ => funext (fun k => Fin.elim0 k)
           rw [ht, ht, ht, act.act_add_vec]
         | succ m => exact absurd hiv (by omega)
       map_smul := fun v i r x => by
         cases i with | mk iv hiv =>
         cases iv with
         | zero =>
           simp only [ceDiffFun, updateFin_eq]
           have ht : ∀ u : Fin 1 → g.Carrier, tailFin u = fun k => Fin.elim0 k := fun _ => funext (fun k => Fin.elim0 k)
           rw [ht, ht, act.act_smul_vec]
         | succ m => exact absurd hiv (by omega)
       map_alt := fun _ i j hij _ => by
         cases i with | mk iv hiv =>
         cases j with | mk jv hjv =>
         exact absurd (Fin.ext (by omega)) hij }, fun _ => rfl⟩
  | p + 1, ω =>
    ⟨{ toFun := ceDiffFun act ω
       map_add := fun v i x y => by
         cases i with | mk iv hiv =>
         cases iv with
         | zero =>
           simp only [ceDiffFun, updateFin_eq]
           have ht : ∀ z, tailFin (updateFin v ⟨0, Nat.zero_lt_succ (p + 1)⟩ z) = tailFin v := fun _ => funext (fun k => by
             simp only [tailFin, updateFin]
             rw [if_neg (by intro h; cases h)])
           rw [ht, ht, ht, ceLieDeriv_add_vec]
           have hi := ceDiffFun_add_form act (ceIota x ω) (ceIota y ω) (ceIota (g.add x y) ω) (fun u => by
             simp only [ceIota]
             rw [← updateFin_zero_consFin x (g.add x y) u, ω.map_add, updateFin_zero_consFin, updateFin_zero_consFin]) (tailFin v)
           rw [hi, alg_neg_add]; ac_rfl
         | succ m =>
           simp only [ceDiffFun]
           have h0 : ∀ z, updateFin v ⟨m + 1, hiv⟩ z ⟨0, Nat.zero_lt_succ (p + 1)⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := fun _ =>
             updateFin_ne _ (by intro h; cases h) _
           have ht : ∀ z, tailFin (updateFin v ⟨m + 1, hiv⟩ z) = updateFin (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hiv⟩ z := fun z =>
             funext (fun k => by
               dsimp only [tailFin, updateFin]
               by_cases hkm : k = ⟨m, Nat.lt_of_succ_lt_succ hiv⟩
               · subst hkm; rw [if_pos rfl, if_pos rfl]
               · have hne : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (p + 2)) ≠ ⟨m + 1, hiv⟩ := by
                   intro heq; apply hkm; cases k with | mk kv hkv =>
                   have : kv = m := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl
                 rw [if_neg hkm, if_neg hne])
           rw [h0, h0, h0, ht, ht, ht]
           have hL := (ceLieDeriv act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω).map_add (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hiv⟩ x y
           have hD := (ceDiffAux act (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω)).val.map_add (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hiv⟩ x y
           have hDspec := (ceDiffAux act (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω)).property
           simp only [ceLieDeriv, hDspec] at hL hD
           rw [hL, hD, alg_neg_add]; ac_rfl
       map_smul := fun v i r x => by
         cases i with | mk iv hiv =>
         cases iv with
         | zero =>
           simp only [ceDiffFun, updateFin_eq]
           have ht : ∀ z, tailFin (updateFin v ⟨0, Nat.zero_lt_succ (p + 1)⟩ z) = tailFin v := fun _ => funext (fun k => by
             simp only [tailFin, updateFin]
             rw [if_neg (by intro h; cases h)])
           rw [ht, ht, ceLieDeriv_smul_vec]
           have hi := ceDiffFun_smul_form act r (ceIota x ω) (ceIota (g.smul r x) ω) (fun u => by
             simp only [ceIota]
             rw [← updateFin_zero_consFin x (g.smul r x) u, ω.map_smul, updateFin_zero_consFin]) (tailFin v)
           rw [hi, ← alg_smul_neg, ← A.smul_add]
         | succ m =>
           simp only [ceDiffFun]
           have h0 : ∀ z, updateFin v ⟨m + 1, hiv⟩ z ⟨0, Nat.zero_lt_succ (p + 1)⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := fun _ =>
             updateFin_ne _ (by intro h; cases h) _
           have ht : ∀ z, tailFin (updateFin v ⟨m + 1, hiv⟩ z) = updateFin (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hiv⟩ z := fun z =>
             funext (fun k => by
               dsimp only [tailFin, updateFin]
               by_cases hkm : k = ⟨m, Nat.lt_of_succ_lt_succ hiv⟩
               · subst hkm; rw [if_pos rfl, if_pos rfl]
               · have hne : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (p + 2)) ≠ ⟨m + 1, hiv⟩ := by
                   intro heq; apply hkm; cases k with | mk kv hkv =>
                   have : kv = m := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl
                 rw [if_neg hkm, if_neg hne])
           rw [h0, h0, ht, ht]
           have hL := (ceLieDeriv act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω).map_smul (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hiv⟩ r x
           have hD := (ceDiffAux act (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω)).val.map_smul (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hiv⟩ r x
           have hDspec := (ceDiffAux act (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω)).property
           simp only [ceLieDeriv, hDspec] at hL hD
           rw [hL, hD, ← alg_smul_neg, ← A.smul_add]
       map_alt := fun v i j hij hv => by
         have h01 : ∀ (u : Fin (p + 2) → g.Carrier),
             u ⟨0, Nat.zero_lt_succ (p + 1)⟩ = u ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ p)⟩ →
             ceDiffFun act ω u = A.zero := by
           intro u hu01
           let x := u ⟨0, Nat.zero_lt_succ (p + 1)⟩
           have htu : tailFin u = consFin x (tailFin (tailFin u)) := by
             rw [← consFin_tailFin (tailFin u)]
             congr 1; exact hu01.symm
           simp only [ceDiffFun]
           change A.add (ceLieDerivFun act x ω (tailFin u)) (A.neg (ceDiffFun act (ceIota x ω) (tailFin u))) = A.zero
           rw [htu, ceLieDeriv_iota, g.bracket_self]
           have h0w : ω.toFun (consFin g.zero (tailFin (tailFin u))) = A.zero := by
             rw [← updateFin_zero_consFin x g.zero, altForm_zero_slot]
           rw [h0w, alg_neg_zero, alg_add_zero]
           cases p with
           | zero =>
             simp only [ceDiffFun, ceLieDerivFun, finSumAlg, alg_neg_zero, alg_add_zero, tailFin_consFin]
             exact alg_add_right_neg A _
           | succ p' =>
             simp only [ceDiffFun, tailFin_consFin, consFin]
             rw [ceDiffFun_zero_form act (ceIota x (ceIota x ω)) (ceIota_zero x ω), alg_neg_zero, alg_add_zero]
             exact alg_add_right_neg A _
         cases i with | mk iv hiv =>
         cases j with | mk jv hjv =>
         cases iv with
         | zero =>
           cases jv with
           | zero => exact absurd rfl hij
           | succ j' =>
             cases j' with
             | zero => exact h01 v hv
             | succ j'' =>
               let tl := tailFin v
               let x := v ⟨0, Nat.zero_lt_succ (p + 1)⟩
               let y := tl ⟨0, Nat.zero_lt_succ p⟩
               let idx : Fin (p + 1) := ⟨j'' + 1, Nat.lt_of_succ_lt_succ hjv⟩
               have hidx0 : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) ≠ idx := fun h => by
                 have := congrArg Fin.val h; dsimp only [idx] at this; omega
               have htl_idx : tl idx = x := hv.symm
               let tl' := updateFin (updateFin tl ⟨0, Nat.zero_lt_succ p⟩ x) idx y
               have htl_eq : tl = updateFin (updateFin tl ⟨0, Nat.zero_lt_succ p⟩ y) idx x := by
                 rw [← htl_idx, updateFin_comm _ hidx0, updateFin_self, updateFin_self]
               have hL_skew : (ceLieDeriv act x ω).toFun tl = A.neg ((ceLieDeriv act x ω).toFun tl') := by
                 have hsk := altForm_skew (ceLieDeriv act x ω) tl hidx0 x y
                 rw [← htl_eq] at hsk; exact hsk
               have hD_skew : (ceDiffAux act (ceIota x ω)).val.toFun tl = A.neg ((ceDiffAux act (ceIota x ω)).val.toFun tl') := by
                 have hsk := altForm_skew (ceDiffAux act (ceIota x ω)).val tl hidx0 x y
                 rw [← htl_eq] at hsk; exact hsk
               have hDspec := (ceDiffAux act (ceIota x ω)).property
               have h01' : ceDiffFun act ω (consFin x tl') = A.zero := by
                 apply h01
                 simp only [consFin, tl', updateFin_ne _ hidx0, updateFin_eq]
               simp only [ceDiffFun] at h01' ⊢
               simp only [ceLieDeriv, hDspec] at hL_skew hD_skew
               rw [hL_skew, hD_skew, ← alg_neg_add]
               simp only [tailFin_consFin, consFin] at h01'
               rw [h01', alg_neg_zero]
         | succ i' =>
           cases jv with
           | zero =>
             cases i' with
             | zero => exact h01 v hv.symm
             | succ i'' =>
               let tl := tailFin v
               let x := v ⟨0, Nat.zero_lt_succ (p + 1)⟩
               let y := tl ⟨0, Nat.zero_lt_succ p⟩
               let idx : Fin (p + 1) := ⟨i'' + 1, Nat.lt_of_succ_lt_succ hiv⟩
               have hidx0 : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) ≠ idx := fun h => by
                 have := congrArg Fin.val h; dsimp only [idx] at this; omega
               have htl_idx : tl idx = x := hv
               let tl' := updateFin (updateFin tl ⟨0, Nat.zero_lt_succ p⟩ x) idx y
               have htl_eq : tl = updateFin (updateFin tl ⟨0, Nat.zero_lt_succ p⟩ y) idx x := by
                 rw [← htl_idx, updateFin_comm _ hidx0, updateFin_self, updateFin_self]
               have hL_skew : (ceLieDeriv act x ω).toFun tl = A.neg ((ceLieDeriv act x ω).toFun tl') := by
                 have hsk := altForm_skew (ceLieDeriv act x ω) tl hidx0 x y
                 rw [← htl_eq] at hsk; exact hsk
               have hD_skew : (ceDiffAux act (ceIota x ω)).val.toFun tl = A.neg ((ceDiffAux act (ceIota x ω)).val.toFun tl') := by
                 have hsk := altForm_skew (ceDiffAux act (ceIota x ω)).val tl hidx0 x y
                 rw [← htl_eq] at hsk; exact hsk
               have hDspec := (ceDiffAux act (ceIota x ω)).property
               have h01' : ceDiffFun act ω (consFin x tl') = A.zero := by
                 apply h01
                 simp only [consFin, tl', updateFin_ne _ hidx0, updateFin_eq]
               simp only [ceDiffFun] at h01' ⊢
               simp only [ceLieDeriv, hDspec] at hL_skew hD_skew
               rw [hL_skew, hD_skew, ← alg_neg_add]
               simp only [tailFin_consFin, consFin] at h01'
               rw [h01', alg_neg_zero]
           | succ j' =>
             have hij' : (⟨i', Nat.lt_of_succ_lt_succ hiv⟩ : Fin (p + 1)) ≠ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ := by
               intro heq; apply hij; have : i' = j' := congrArg Fin.val heq; subst this; rfl
             simp only [ceDiffFun]
             have hL := (ceLieDeriv act (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω).map_alt (tailFin v)
               ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ hij' hv
             have hD := (ceDiffAux act (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω)).val.map_alt (tailFin v)
               ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ hij' hv
             have hDspec := (ceDiffAux act (ceIota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω)).property
             simp only [ceLieDeriv, hDspec] at hL hD
             rw [hL, hD, alg_neg_zero, A.zero_add] }, fun _ => rfl⟩

private def ceDiff {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (ω : AltForm R g A p) : AltForm R g A (p + 1) :=
  (ceDiffAux act ω).val

private theorem ceDiff_toFun {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier) :
    (ceDiff act ω).toFun v = ceDiffFun act ω v :=
  (ceDiffAux act ω).property v

private theorem ceLieDeriv_comm {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {p : Nat} (x y : g.Carrier) (ω : AltForm R g A p) (v : Fin p → g.Carrier) :
    ceLieDerivFun act x (ceLieDeriv act y ω) v =
    A.add (ceLieDerivFun act y (ceLieDeriv act x ω) v) (ceLieDerivFun act (g.bracket x y) ω v) := by
  simp only [ceLieDerivFun, ceLieDeriv, act.act_add_alg, act_neg_alg, finSumAlg_act,
    finSumAlg_add, finSumAlg_neg, alg_neg_add, alg_neg_neg]
  -- Expand [x, y] action on ω(v)
  rw [act.act_bracket x y (ω.toFun v)]
  -- Expand the double sum: ∑_k ∑_j ω(v[k ↦ [x, v_k]][j ↦ [y, _]])
  -- Split into j = k and j ≠ k:
  have hdouble :
      A.add (finSumAlg A (fun k => finSumAlg A (fun j => ω.toFun (updateFin (updateFin v k (g.bracket x (v k))) j (g.bracket y (updateFin v k (g.bracket x (v k)) j))))))
            (A.neg (finSumAlg A (fun k => finSumAlg A (fun j => ω.toFun (updateFin (updateFin v k (g.bracket y (v k))) j (g.bracket x (updateFin v k (g.bracket y (v k)) j))))))) =
      A.neg (finSumAlg A (fun k => ω.toFun (updateFin v k (g.bracket (g.bracket x y) (v k))))) := by
    rw [finSumAlg_swap A (fun k j => ω.toFun (updateFin (updateFin v k (g.bracket y (v k))) j (g.bracket x (updateFin v k (g.bracket y (v k)) j)))),
        ← finSumAlg_neg, ← finSumAlg_add, ← finSumAlg_neg]
    apply finSumAlg_congr A; intro k
    rw [← finSumAlg_neg, ← finSumAlg_add]
    have hsingle : ∀ (m : Nat) (h : Fin m → A.Carrier) (idx : Fin m),
        (∀ j, j ≠ idx → h j = A.zero) → finSumAlg A h = h idx := by
      intro m; induction m with
      | zero => intro h idx; exact Fin.elim0 idx
      | succ m' ihm =>
        intro h idx h0
        simp only [finSumAlg]
        cases idx with | mk iv' hiv' =>
        cases iv' with
        | zero =>
          have hz : finSumAlg A (fun (j : Fin m') => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = A.zero := by
            rw [finSumAlg_congr A (f2 := fun _ => A.zero) (fun j => h0 _ (by intro heq; cases heq)), finSumAlg_zero]
          rw [hz, alg_add_zero]
        | succ iv'' =>
          rw [h0 ⟨0, Nat.zero_lt_succ m'⟩ (by intro heq; cases heq), A.zero_add]
          exact ihm _ ⟨iv'', Nat.lt_of_succ_lt_succ hiv'⟩ (fun j hj => h0 _ (by
            intro heq; apply hj; cases j with | mk jv hjv =>
            have : jv = iv'' := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl))
    rw [hsingle p _ k (fun j hjk => by
      rw [updateFin_ne _ hjk, updateFin_ne _ hjk.symm, updateFin_comm _ hjk.symm, alg_add_right_neg])]
    rw [updateFin_eq, updateFin_eq, updateFin_idem, updateFin_idem]
    rw [lie_jacobi_deriv g x y (v k), ω.map_add, alg_neg_add]
    have hcanc : ∀ a b : A.Carrier, A.add a (A.add (A.neg b) (A.neg a)) = A.neg b := by
      intro a b
      calc A.add a (A.add (A.neg b) (A.neg a)) = A.add (A.add a (A.neg a)) (A.neg b) := by ac_rfl
        _ = A.neg b := by rw [alg_add_right_neg, A.zero_add]
    exact hcanc _ _
  -- Now combine everything!
  have hmain : ∀ a1 a2 b1 c1 d1 d2 e : A.Carrier,
      A.add d1 (A.neg d2) = A.neg e →
      A.add (A.add a1 (A.neg b1)) (A.add (A.neg c1) d1) =
      A.add (A.add (A.add a2 (A.neg c1)) (A.add (A.neg b1) d2)) (A.add (A.add a1 (A.neg a2)) (A.neg e)) := by
    intro a1 a2 b1 c1 d1 d2 e hde
    symm
    calc A.add (A.add (A.add a2 (A.neg c1)) (A.add (A.neg b1) d2)) (A.add (A.add a1 (A.neg a2)) (A.neg e))
        = A.add (A.add (A.add a1 (A.neg b1)) (A.neg c1)) (A.add (A.add a2 (A.neg a2)) (A.add d2 (A.neg e))) := by ac_rfl
      _ = A.add (A.add (A.add a1 (A.neg b1)) (A.neg c1)) (A.add d2 (A.add d1 (A.neg d2))) := by
          rw [alg_add_right_neg, A.zero_add, ← hde]
      _ = A.add (A.add a1 (A.neg b1)) (A.add (A.neg c1) d1) := by
          have hd : A.add d2 (A.add d1 (A.neg d2)) = d1 := by
            calc A.add d2 (A.add d1 (A.neg d2)) = A.add d1 (A.add d2 (A.neg d2)) := by ac_rfl
              _ = d1 := by rw [alg_add_right_neg, alg_add_zero]
          rw [hd]; ac_rfl
  exact hmain _ _ _ _ _ _ _ hdouble

private theorem ceLieDeriv_ceDiff {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : ∀ {p : Nat} (x : g.Carrier) (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier),
    ceLieDerivFun act x (ceDiff act ω) v = ceDiffFun act (ceLieDeriv act x ω) v
  | 0, x, ω, v => by
    simp only [ceLieDerivFun, ceLieDeriv, ceDiff_toFun, ceDiffFun, finSumAlg, alg_add_zero, alg_neg_zero,
      updateFin_eq, act.act_bracket, alg_neg_add, alg_neg_neg]
    have ht : ∀ u : Fin 1 → g.Carrier, tailFin u = fun k => Fin.elim0 k := fun _ => funext (fun k => Fin.elim0 k)
    rw [ht, ht, ← A.add_assoc, alg_add_right_neg, A.zero_add]
  | p + 1, x, ω, v => by
    let y := v ⟨0, Nat.zero_lt_succ (p + 1)⟩
    let tl := tailFin v
    have hv : v = consFin y tl := (consFin_tailFin v).symm
    have hL0 : ceLieDerivFun act x (ceDiff act ω) v = ceLieDerivFun act x (ceDiff act ω) (consFin y tl) := by
      rw [← hv]
    rw [hL0, ceLieDeriv_iota]
    simp only [ceDiff_toFun, ceDiffFun, tailFin_consFin]
    have h1 : ceLieDerivFun act x (ceIota y (ceDiff act ω)) tl =
        A.add (ceLieDerivFun act x (ceLieDeriv act y ω) tl)
              (A.neg (ceLieDerivFun act x (ceDiff act (ceIota y ω)) tl)) := by
      have hsplit : ∀ u, (ceIota y (ceDiff act ω)).toFun u =
          A.add ((ceLieDeriv act y ω).toFun u) (A.neg ((ceDiff act (ceIota y ω)).toFun u)) := fun u => by
        simp only [ceIota, ceDiff_toFun, ceDiffFun, tailFin_consFin, ceLieDeriv, consFin]
      simp only [ceLieDerivFun, hsplit, act.act_add_alg, act_neg_alg, finSumAlg_add, finSumAlg_neg, alg_neg_add]; ac_rfl
    rw [h1, ceLieDeriv_comm, ceLieDeriv_ceDiff act x (ceIota y ω) tl]
    simp only [consFin, alg_neg_add, alg_neg_neg]
    -- Also relate ceIota y (ceLieDeriv act x ω) to ceLieDeriv act x (ceIota y ω) - ceIota [x,y] ω:
    have h3 : ceDiffFun act (ceIota y (ceLieDeriv act x ω)) tl =
        A.add (ceDiffFun act (ceLieDeriv act x (ceIota y ω)) tl)
              (A.neg (ceDiffFun act (ceIota (g.bracket x y) ω) tl)) := by
      have hneg : ∀ u, (ceIota y (ceLieDeriv act x ω)).toFun u =
          A.add ((ceLieDeriv act x (ceIota y ω)).toFun u) (A.neg ((ceIota (g.bracket x y) ω).toFun u)) := fun u => by
        simp only [ceIota, ceLieDeriv]; exact ceLieDeriv_iota act x y ω u
      let negForm : AltForm R g A p :=
        { toFun := fun u => A.neg ((ceIota (g.bracket x y) ω).toFun u)
          map_add := fun u i a b => by rw [(ceIota _ ω).map_add, alg_neg_add]
          map_smul := fun u i r a => by rw [(ceIota _ ω).map_smul, alg_smul_neg]
          map_alt := fun u i j hij hu => by rw [(ceIota _ ω).map_alt u i j hij hu, alg_neg_zero] }
      have hadd := ceDiffFun_add_form act (ceLieDeriv act x (ceIota y ω)) negForm (ceIota y (ceLieDeriv act x ω)) hneg tl
      have hnf := ceDiffFun_neg_form act (ceIota (g.bracket x y) ω) negForm (fun _ => rfl) tl
      rw [hadd, hnf]
    rw [h3, alg_neg_add, alg_neg_neg]
    -- Cancel ceLieDerivFun act (g.bracket x y) ω tl:
    have hcanc : ∀ a b c d : A.Carrier,
        A.add (A.add (A.add a b) (A.neg c)) (A.add (A.neg b) d) =
        A.add a (A.add (A.neg c) d) := by
      intro a b c d
      calc A.add (A.add (A.add a b) (A.neg c)) (A.add (A.neg b) d)
          = A.add (A.add b (A.neg b)) (A.add a (A.add (A.neg c) d)) := by ac_rfl
        _ = A.add a (A.add (A.neg c) d) := by rw [alg_add_right_neg, A.zero_add]
    exact hcanc _ _ _ _

private theorem ceDiff_ceDiff {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : ∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 2) → g.Carrier),
    ceDiffFun act (ceDiff act ω) v = A.zero
  | 0, ω, v => by
    let x := v ⟨0, Nat.zero_lt_succ 1⟩
    let y := v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    have hv : tailFin v = fun _ => y := funext (fun k => by
      cases k with | mk kv hkv => cases kv with | zero => rfl | succ _ => omega)
    simp only [ceDiffFun, ceLieDerivFun, ceDiff_toFun, ceIota, finSumAlg, alg_add_zero, hv, updateFin_eq]
    have ht : ∀ u : Fin 1 → g.Carrier, tailFin u = fun k => Fin.elim0 k := fun _ => funext (fun k => Fin.elim0 k)
    rw [ht, ht, act.act_bracket, alg_neg_add, alg_neg_neg]
    calc A.add (A.add (act.act x (act.act y (ω.toFun (fun k => Fin.elim0 k))))
            (A.add (A.neg (act.act x (act.act y (ω.toFun (fun k => Fin.elim0 k)))))
                   (act.act y (act.act x (ω.toFun (fun k => Fin.elim0 k))))))
          (A.neg (act.act y (act.act x (ω.toFun (fun k => Fin.elim0 k)))))
        = A.add (A.add (act.act x (act.act y (ω.toFun (fun k => Fin.elim0 k))))
            (A.neg (act.act x (act.act y (ω.toFun (fun k => Fin.elim0 k))))))
            (A.add (act.act y (act.act x (ω.toFun (fun k => Fin.elim0 k))))
            (A.neg (act.act y (act.act x (ω.toFun (fun k => Fin.elim0 k)))))) := by ac_rfl
      _ = A.zero := by rw [alg_add_right_neg, alg_add_right_neg, A.zero_add]
  | p + 1, ω, v => by
    let x := v ⟨0, Nat.zero_lt_succ (p + 2)⟩
    let tl := tailFin v
    simp only [ceDiffFun]
    rw [ceLieDeriv_ceDiff act x ω tl]
    -- ι_x (d ω) = L_x ω - d (ι_x ω)
    have hsplit : ∀ u, (ceIota x (ceDiff act ω)).toFun u =
        A.add ((ceLieDeriv act x ω).toFun u) (A.neg ((ceDiff act (ceIota x ω)).toFun u)) := fun u => by
      simp only [ceIota, ceDiff_toFun, ceDiffFun, tailFin_consFin, ceLieDeriv, consFin]
    let negForm : AltForm R g A (p + 1) :=
      { toFun := fun u => A.neg ((ceDiff act (ceIota x ω)).toFun u)
        map_add := fun u i a b => by rw [(ceDiff act _).map_add, alg_neg_add]
        map_smul := fun u i r a => by rw [(ceDiff act _).map_smul, alg_smul_neg]
        map_alt := fun u i j hij hu => by rw [(ceDiff act _).map_alt u i j hij hu, alg_neg_zero] }
    have hadd := ceDiffFun_add_form act (ceLieDeriv act x ω) negForm (ceIota x (ceDiff act ω)) hsplit tl
    have hnf := ceDiffFun_neg_form act (ceDiff act (ceIota x ω)) negForm (fun _ => rfl) tl
    have hih := ceDiff_ceDiff act (ceIota x ω) tl
    change A.add (ceDiffFun act (ceLieDeriv act x ω) tl) (A.neg (ceDiffFun act (ceIota x (ceDiff act ω)) tl)) = A.zero
    rw [hadd, hnf, hih, alg_neg_zero, alg_add_zero, alg_add_right_neg]

private theorem part1 (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R) (act : LieActionOnAlg R g A) :
    ∃ (dCE : ∀ {p : Nat}, AltForm R g A p → AltForm R g A (p + 1)),
      (∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier),
        (dCE ω).toFun v = ceDiffFun act ω v) ∧
      (∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 2) → g.Carrier),
        (dCE (dCE ω)).toFun v = A.zero) ∧
      (∀ (f : AltForm R g A 0) (x : g.Carrier),
        (dCE f).toFun (fun _ => x) = act.act x (f.toFun (fun k => Fin.elim0 k))) ∧
      (∀ (α : AltForm R g A 1) (x y : g.Carrier),
        (dCE α).toFun (consFin x (fun _ => y)) =
          A.add (A.add (act.act x (α.toFun (fun _ => y)))
                       (A.neg (act.act y (α.toFun (fun _ => x)))))
                (A.neg (α.toFun (fun _ => g.bracket x y)))) ∧
      (∀ (β : AltForm R g A 2) (x y z : g.Carrier),
        let f2 := fun a b => β.toFun (consFin a (fun _ => b))
        (dCE β).toFun (consFin x (consFin y (fun _ => z))) =
          A.add
            (A.add (act.act x (f2 y z))
              (A.add (A.neg (act.act y (f2 x z))) (act.act z (f2 x y))))
            (A.add (A.neg (f2 (g.bracket x y) z))
              (A.add (f2 (g.bracket x z) y) (A.neg (f2 (g.bracket y z) x))))) := by
  refine ⟨fun {p} ω => ceDiff act ω, fun ω v => ceDiff_toFun act ω v, fun ω v => by rw [ceDiff_toFun]; exact ceDiff_ceDiff act ω v, ?_, ?_, ?_⟩
  · intro f x
    simp only [ceDiff_toFun, ceDiffFun]
    congr 2; funext k; exact Fin.elim0 k
  · intro α x y
    simp only [ceDiff_toFun, ceDiffFun, ceLieDerivFun, ceIota, finSumAlg, alg_add_zero, tailFin_consFin, consFin]
    have hu : updateFin (fun (_ : Fin 1) => y) ⟨0, Nat.zero_lt_succ 0⟩ (g.bracket x y) = fun _ => g.bracket x y :=
      funext (fun k => by cases k with | mk kv hkv => cases kv with | zero => rfl | succ _ => omega)
    have hcons : consFin x (tailFin (fun (_ : Fin 1) => y)) = fun _ => x :=
      funext (fun k => by cases k with | mk kv hkv => cases kv with | zero => rfl | succ _ => omega)
    rw [hu, hcons]; ac_rfl
  · intro β x y z
    simp only [ceDiff_toFun, ceDiffFun, ceLieDerivFun, ceIota, finSumAlg, alg_add_zero, tailFin_consFin, consFin]
    have h1 : updateFin (consFin y (fun (_ : Fin 1) => z)) ⟨0, Nat.zero_lt_succ 1⟩ (g.bracket x y) =
        consFin (g.bracket x y) (fun _ => z) := updateFin_zero_consFin y (g.bracket x y) _
    have h2 : updateFin (consFin y (fun (_ : Fin 1) => z)) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (g.bracket x z) =
        consFin y (fun _ => g.bracket x z) := by
      funext k; cases k with | mk kv hkv => cases kv with
      | zero => rfl
      | succ m => cases m with | zero => rfl | succ _ => omega
    have h3 : updateFin (fun (_ : Fin 1) => z) ⟨0, Nat.zero_lt_succ 0⟩ (g.bracket y z) = fun _ => g.bracket y z :=
      funext (fun k => by cases k with | mk kv hkv => cases kv with | zero => rfl | succ _ => omega)
    have h4 : consFin y (tailFin (fun (_ : Fin 1) => z)) = fun _ => y :=
      funext (fun k => by cases k with | mk kv hkv => cases kv with | zero => rfl | succ _ => omega)
    rw [h1, h2, h3, h4]
    -- Skew symmetry: β(y, [x,z]) = -β([x,z], y), and β(x, [y,z]) = -β([y,z], x)
    have hsk1 : β.toFun (consFin y (fun _ => g.bracket x z)) = A.neg (β.toFun (consFin (g.bracket x z) (fun _ => y))) := by
      have h := altForm_skew β (consFin y (fun _ => g.bracket x z)) (i := ⟨0, Nat.zero_lt_succ 1⟩) (j := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) (by intro h; cases h) (g.bracket x z) y
      have hl : updateFin (updateFin (consFin y (fun _ => g.bracket x z)) ⟨0, Nat.zero_lt_succ 1⟩ y) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (g.bracket x z) =
          consFin y (fun _ => g.bracket x z) := by
        funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega
      have hr : updateFin (updateFin (consFin y (fun _ => g.bracket x z)) ⟨0, Nat.zero_lt_succ 1⟩ (g.bracket x z)) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ y =
          consFin (g.bracket x z) (fun _ => y) := by
        funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega
      rw [hl, hr] at h; exact h
    have hsk2 : β.toFun (consFin x (fun _ => g.bracket y z)) = A.neg (β.toFun (consFin (g.bracket y z) (fun _ => x))) := by
      have h := altForm_skew β (consFin x (fun _ => g.bracket y z)) (i := ⟨0, Nat.zero_lt_succ 1⟩) (j := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) (by intro h; cases h) (g.bracket y z) x
      have hl : updateFin (updateFin (consFin x (fun _ => g.bracket y z)) ⟨0, Nat.zero_lt_succ 1⟩ x) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (g.bracket y z) =
          consFin x (fun _ => g.bracket y z) := by
        funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega
      have hr : updateFin (updateFin (consFin x (fun _ => g.bracket y z)) ⟨0, Nat.zero_lt_succ 1⟩ (g.bracket y z)) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ x =
          consFin (g.bracket y z) (fun _ => x) := by
        funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => omega
      rw [hl, hr] at h; exact h
    rw [hsk1, hsk2]
    simp only [alg_neg_add, alg_neg_neg]
    change _ = A.add
      (A.add (act.act x (β.toFun (consFin y (fun _ => z))))
        (A.add (A.neg (act.act y (β.toFun (consFin x (fun _ => z))))) (act.act z (β.toFun (consFin x (fun _ => y))))))
      (A.add (A.neg (β.toFun (consFin (g.bracket x y) (fun _ => z))))
        (A.add (β.toFun (consFin (g.bracket x z) (fun _ => y))) (A.neg (β.toFun (consFin (g.bracket y z) (fun _ => x))))))
    have h6 : ∀ a b c d e f : A.Carrier,
        A.add (A.add a (A.add (A.neg d) e)) (A.add (A.add (A.neg b) (A.neg f)) c) =
        A.add (A.add a (A.add (A.neg b) c)) (A.add (A.neg d) (A.add e (A.neg f))) := fun a b c d e f => by ac_rfl
    exact h6 _ _ _ _ _ _

/-! ## Section 4: Part 2 — Differential Operator Algebra and Spencer-Koszul Duality -/

private theorem diffOpExprAct_respects {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) {e1 e2 : DiffOpExpr R g A} (h : DiffOpRel act e1 e2) :
    ∀ a : A.Carrier, diffOpExprAct act e1 a = diffOpExprAct act e2 a := by
  induction h with
  | refl _ => intro _; rfl
  | symm _ ih => intro a; exact (ih a).symm
  | trans _ _ ih1 ih2 => intro a; exact (ih1 a).trans (ih2 a)
  | add_congr _ _ ih1 ih2 => intro a; simp only [diffOpExprAct, ih1 a, ih2 a]
  | neg_congr _ ih => intro a; simp only [diffOpExprAct, ih a]
  | smul_congr r _ ih => intro a; simp only [diffOpExprAct, ih a]
  | mul_congr _ _ ih1 ih2 => intro a; simp only [diffOpExprAct, ih2 a, ih1]
  | add_assoc _ _ _ => intro a; exact A.add_assoc _ _ _
  | add_comm _ _ => intro a; exact A.add_comm _ _
  | zero_add _ => intro a; simp only [diffOpExprAct, alg_zero_mul, A.zero_add]
  | add_left_neg _ => intro a; simp only [diffOpExprAct, alg_zero_mul, A.add_left_neg]
  | mul_assoc _ _ _ => intro _; rfl
  | one_mul _ => intro a; simp only [diffOpExprAct, A.one_mul]
  | mul_one _ => intro a; simp only [diffOpExprAct, A.one_mul]
  | left_distrib _ _ _ =>
    intro a
    have hadd : ∀ (e : DiffOpExpr R g A) (b c : A.Carrier),
        diffOpExprAct act e (A.add b c) = A.add (diffOpExprAct act e b) (diffOpExprAct act e c) := by
      intro e; induction e with
      | ofAlg f => intro b c; exact A.left_distrib f b c
      | ofLie x => intro b c; exact act.act_add_alg x b c
      | add e1 e2 ih1 ih2 => intro b c; simp only [diffOpExprAct, ih1, ih2]; ac_rfl
      | neg e ih => intro b c; simp only [diffOpExprAct, ih, alg_neg_add]
      | smul r e ih => intro b c; simp only [diffOpExprAct, ih, A.smul_add]
      | mul e1 e2 ih1 ih2 => intro b c; simp only [diffOpExprAct, ih2, ih1]
    exact hadd _ _ _
  | right_distrib _ _ _ => intro _; rfl
  | smul_add r _ _ => intro a; exact A.smul_add r _ _
  | add_smul r s _ => intro a; exact A.add_smul r s _
  | mul_smul r s _ => intro a; exact A.mul_smul r s _
  | one_smul _ => intro a; exact A.one_smul _
  | smul_mul_left r _ _ => intro _; rfl
  | smul_mul_right r _ _ =>
    intro a
    have hsmul : ∀ (e : DiffOpExpr R g A) (b : A.Carrier),
        diffOpExprAct act e (A.smul r b) = A.smul r (diffOpExprAct act e b) := by
      intro e; induction e with
      | ofAlg f => intro b; exact alg_smul_mul_right A r f b
      | ofLie x => intro b; exact act.act_smul_alg x r b
      | add e1 e2 ih1 ih2 => intro b; simp only [diffOpExprAct, ih1, ih2, A.smul_add]
      | neg e ih => intro b; simp only [diffOpExprAct, ih, alg_smul_neg]
      | smul s e ih => intro b; simp only [diffOpExprAct, ih, ← A.mul_smul, R.mul_comm s r]
      | mul e1 e2 ih1 ih2 => intro b; simp only [diffOpExprAct, ih2, ih1]
    exact hsmul _ _
  | alg_add _ _ => intro a; exact alg_right_distrib A _ _ a
  | alg_neg _ => intro a; exact alg_neg_mul A _ a
  | alg_smul r _ => intro a; exact (A.smul_mul_assoc r _ a).symm
  | alg_mul _ _ => intro a; exact A.mul_assoc _ _ a
  | lie_add _ _ => intro a; exact act.act_add_vec _ _ a
  | lie_smul r _ => intro a; exact act.act_smul_vec r _ a
  | leibniz_comm x f =>
    intro a
    simp only [diffOpExprAct, act.leibniz]
    calc A.add (A.add (A.mul (act.act x f) a) (A.mul f (act.act x a))) (A.neg (A.mul f (act.act x a)))
        = A.add (A.mul (act.act x f) a) (A.add (A.mul f (act.act x a)) (A.neg (A.mul f (act.act x a)))) := A.add_assoc _ _ _
      _ = A.mul (act.act x f) a := by rw [alg_add_right_neg, alg_add_zero]
  | lie_comm x y => intro a; exact (act.act_bracket x y a).symm

private theorem part2 (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R) (act : LieActionOnAlg R g A) :
    ∃ (dAct : DiffOpAlg act → A.Carrier → A.Carrier),
      (∀ (e : DiffOpExpr R g A) (a : A.Carrier),
        dAct (mkDiffOp act e) a = diffOpExprAct act e a) ∧
      (∀ (p : Nat),
        ∃ (ev : SpencerCochain act dAct p → AltForm R g A p)
          (ext : AltForm R g A p → SpencerCochain act dAct p),
          (∀ (ψ : SpencerCochain act dAct p) (v : Fin p → g.Carrier),
            (ev ψ).toFun v = ψ.toFun (mkDiffOp act (.ofAlg A.one)) v) ∧
          (∀ (ω : AltForm R g A p), ev (ext ω) = ω) ∧
          (∀ (ψ : SpencerCochain act dAct p), ext (ev ψ) = ψ)) := by
  let dAct : DiffOpAlg act → A.Carrier → A.Carrier :=
    fun d a => Quot.lift (fun e => diffOpExprAct act e a) (fun _ _ h => diffOpExprAct_respects act h a) d
  have hdAct_add : ∀ d a b, dAct d (A.add a b) = A.add (dAct d a) (dAct d b) := by
    intro d; induction d using Quot.ind with
    | _ e =>
      induction e with
      | ofAlg f => intro a b; exact A.left_distrib f a b
      | ofLie x => intro a b; exact act.act_add_alg x a b
      | add e1 e2 ih1 ih2 => intro a b; simp only [dAct, diffOpExprAct, ih1, ih2]; ac_rfl
      | neg e ih => intro a b; simp only [dAct, diffOpExprAct, ih, alg_neg_add]
      | smul r e ih => intro a b; simp only [dAct, diffOpExprAct, ih, A.smul_add]
      | mul e1 e2 ih1 ih2 => intro a b; simp only [dAct, diffOpExprAct, ih2, ih1]
  have hdAct_smul : ∀ d r a, dAct d (A.smul r a) = A.smul r (dAct d a) := by
    intro d; induction d using Quot.ind with
    | _ e =>
      induction e with
      | ofAlg f => intro r a; exact alg_smul_mul_right A r f a
      | ofLie x => intro r a; exact act.act_smul_alg x r a
      | add e1 e2 ih1 ih2 => intro r a; simp only [dAct, diffOpExprAct, ih1, ih2, A.smul_add]
      | neg e ih => intro r a; simp only [dAct, diffOpExprAct, ih, alg_smul_neg]
      | smul s e ih => intro r a; simp only [dAct, diffOpExprAct, ih, ← A.mul_smul, R.mul_comm s r]
      | mul e1 e2 ih1 ih2 => intro r a; simp only [dAct, diffOpExprAct, ih2, ih1]
  have hdAct_zero : ∀ d, dAct d A.zero = A.zero := by
    intro d; apply alg_add_left_cancel A (a := dAct d A.zero)
    rw [← hdAct_add, A.zero_add, alg_add_zero]
  have hdAct_mul : ∀ d1 d2 a, dAct (diffOpMul act d1 d2) a = dAct d1 (dAct d2 a) := by
    intro d1 d2 a
    induction d1 using Quot.ind with | _ e1 =>
    induction d2 using Quot.ind with | _ e2 => rfl
  refine ⟨dAct, fun _ _ => rfl, fun p => ?_⟩
  let ev : SpencerCochain act dAct p → AltForm R g A p := fun ψ =>
    { toFun := fun v => ψ.toFun (mkDiffOp act (.ofAlg A.one)) v
      map_add := fun v i x y => ψ.map_add _ v i x y
      map_smul := fun v i r x => ψ.map_smul _ v i r x
      map_alt := fun v i j hij hv => ψ.map_alt _ v i j hij hv }
  let ext : AltForm R g A p → SpencerCochain act dAct p := fun ω =>
    { toFun := fun d v => dAct d (ω.toFun v)
      left_D_linear := fun d1 d2 v => hdAct_mul d1 d2 (ω.toFun v)
      map_add := fun d v i x y => by rw [ω.map_add, hdAct_add]
      map_smul := fun d v i r x => by rw [ω.map_smul, hdAct_smul]
      map_alt := fun d v i j hij hv => by rw [ω.map_alt v i j hij hv, hdAct_zero] }
  refine ⟨ev, ext, fun _ _ => rfl, ?_, ?_⟩
  · intro ω; apply altForm_ext; intro v
    exact A.one_mul (ω.toFun v)
  · intro ψ; cases ψ with | mk toFun left_D_linear map_add map_smul map_alt =>
    simp only [ext, ev, SpencerCochain.mk.injEq]
    funext d v
    have hmul1 : diffOpMul act d (mkDiffOp act (.ofAlg A.one)) = d := by
      induction d using Quot.ind with
      | _ e => exact Quot.sound (DiffOpRel.mul_one e)
    have hlin := left_D_linear d (mkDiffOp act (.ofAlg A.one)) v
    rw [hmul1] at hlin
    exact hlin.symm

/-! ## Section 5: Part 3 — Relative de Rham Complex Comparison and Cohomology Isomorphism -/

private theorem dRToCEFun_add {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω1 ω2 : Ω.Form p) (v : Fin p → g.Carrier),
      dRToCEFun Ω (Ω.add ω1 ω2) v = A.add (dRToCEFun Ω ω1 v) (dRToCEFun Ω ω2 v)
  | 0, ω1, ω2, _ => Ω.eval0_add ω1 ω2
  | _ + 1, ω1, ω2, v => by
    simp only [dRToCEFun, Ω.iota_add_form]
    exact dRToCEFun_add Ω _ _ (tailFin v)

private theorem dRToCEFun_neg {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω : Ω.Form p) (v : Fin p → g.Carrier),
      dRToCEFun Ω (Ω.neg ω) v = A.neg (dRToCEFun Ω ω v)
  | 0, ω, _ => Ω.eval0_neg ω
  | _ + 1, ω, v => by
    simp only [dRToCEFun, Ω.iota_neg_form]
    exact dRToCEFun_neg Ω _ (tailFin v)

private theorem dRToCEFun_zero {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (v : Fin p → g.Carrier), dRToCEFun Ω (Ω.zero p) v = A.zero
  | 0, _ => Ω.eval0_zero
  | _ + 1, v => by
    simp only [dRToCEFun, Ω.iota_zero_form]
    exact dRToCEFun_zero Ω (tailFin v)

private theorem dRToCEFun_swap01 {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) {p : Nat}
    (ω : Ω.Form (p + 2)) (x y : g.Carrier) (u : Fin p → g.Carrier) :
    dRToCEFun Ω ω (consFin x (consFin y u)) = A.neg (dRToCEFun Ω ω (consFin y (consFin x u))) := by
  simp only [dRToCEFun, tailFin_consFin, consFin]
  rw [Ω.iota_skew y x ω, dRToCEFun_neg]

private theorem dRToCEFun_map_add {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω : Ω.Form p) (v : Fin p → g.Carrier) (i : Fin p) (x y : g.Carrier),
      dRToCEFun Ω ω (updateFin v i (g.add x y)) =
      A.add (dRToCEFun Ω ω (updateFin v i x)) (dRToCEFun Ω ω (updateFin v i y))
  | 0, _, _, i, _, _ => Fin.elim0 i
  | p + 1, ω, v, i, x, y => by
    cases i with | mk iv hiv =>
    cases iv with
    | zero =>
      simp only [dRToCEFun, updateFin_eq]
      have ht : ∀ z, tailFin (updateFin v ⟨0, Nat.zero_lt_succ p⟩ z) = tailFin v := fun _ => funext (fun k => by
        simp only [tailFin, updateFin]; rw [if_neg (by intro h; cases h)])
      rw [ht, ht, ht, Ω.iota_add_vec, dRToCEFun_add]
    | succ m =>
      simp only [dRToCEFun]
      have h0 : ∀ z, updateFin v ⟨m + 1, hiv⟩ z ⟨0, Nat.zero_lt_succ p⟩ = v ⟨0, Nat.zero_lt_succ p⟩ := fun _ =>
        updateFin_ne _ (by intro h; cases h) _
      have ht : ∀ z, tailFin (updateFin v ⟨m + 1, hiv⟩ z) = updateFin (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hiv⟩ z := fun z =>
        funext (fun k => by
          dsimp only [tailFin, updateFin]
          by_cases hkm : k = ⟨m, Nat.lt_of_succ_lt_succ hiv⟩
          · subst hkm; rw [if_pos rfl, if_pos rfl]
          · have hne : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (p + 1)) ≠ ⟨m + 1, hiv⟩ := by
              intro heq; apply hkm; cases k with | mk kv hkv =>
              have : kv = m := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl
            rw [if_neg hkm, if_neg hne])
      rw [h0, h0, h0, ht, ht, ht]
      exact dRToCEFun_map_add Ω (Ω.iota (v ⟨0, Nat.zero_lt_succ p⟩) ω) (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hiv⟩ x y

private theorem dRToCEFun_map_smul {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω : Ω.Form p) (v : Fin p → g.Carrier) (i : Fin p) (r : R.Carrier) (x : g.Carrier),
      dRToCEFun Ω ω (updateFin v i (g.smul r x)) =
      A.smul r (dRToCEFun Ω ω (updateFin v i x))
  | 0, _, _, i, _, _ => Fin.elim0 i
  | 1, ω, v, i, r, x => by
    cases i with | mk iv hiv =>
    cases iv with
    | zero =>
      simp only [dRToCEFun, updateFin_eq, Ω.iota_smul_vec, Ω.eval0_smul]
    | succ _ => omega
  | p + 2, ω, v, i, r, x => by
    cases i with | mk iv hiv =>
    cases iv with
    | zero =>
      -- Swap slot 0 and slot 1, apply IH at slot 0 of p+1, then swap back!
      let y := v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ p)⟩
      let u := tailFin (tailFin v)
      have hv_eq : ∀ z, updateFin v ⟨0, Nat.zero_lt_succ (p + 1)⟩ z = consFin z (consFin y u) := fun z => by
        funext k; cases k with | mk kv hkv =>
        cases kv with
        | zero => dsimp only [updateFin, consFin]; rw [if_pos rfl]
        | succ m =>
          cases m with
          | zero => dsimp only [updateFin, consFin, y]; rw [if_neg (by intro h; cases h)]
          | succ m' => dsimp only [updateFin, consFin, u, tailFin]; rw [if_neg (by intro h; cases h)]
      rw [hv_eq (g.smul r x), hv_eq x, dRToCEFun_swap01 Ω ω (g.smul r x) y u, dRToCEFun_swap01 Ω ω x y u]
      have hsub : dRToCEFun Ω ω (consFin y (consFin (g.smul r x) u)) =
          A.smul r (dRToCEFun Ω ω (consFin y (consFin x u))) := by
        change dRToCEFun Ω (Ω.iota y ω) (consFin (g.smul r x) u) = A.smul r (dRToCEFun Ω (Ω.iota y ω) (consFin x u))
        have hu1 : consFin (g.smul r x) u = updateFin (consFin x u) ⟨0, Nat.zero_lt_succ p⟩ (g.smul r x) :=
          (updateFin_zero_consFin x (g.smul r x) u).symm
        have hu2 : consFin x u = updateFin (consFin x u) ⟨0, Nat.zero_lt_succ p⟩ x :=
          (updateFin_zero_consFin x x u).symm
        rw [hu1, dRToCEFun_map_smul Ω (Ω.iota y ω) (consFin x u) ⟨0, Nat.zero_lt_succ p⟩ r x, ← hu2]
      rw [hsub, alg_smul_neg]
    | succ m =>
      simp only [dRToCEFun]
      have h0 : ∀ z, updateFin v ⟨m + 1, hiv⟩ z ⟨0, Nat.zero_lt_succ (p + 1)⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := fun _ =>
        updateFin_ne _ (by intro h; cases h) _
      have ht : ∀ z, tailFin (updateFin v ⟨m + 1, hiv⟩ z) = updateFin (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hiv⟩ z := fun z =>
        funext (fun k => by
          dsimp only [tailFin, updateFin]
          by_cases hkm : k = ⟨m, Nat.lt_of_succ_lt_succ hiv⟩
          · subst hkm; rw [if_pos rfl, if_pos rfl]
          · have hne : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (p + 2)) ≠ ⟨m + 1, hiv⟩ := by
              intro heq; apply hkm; cases k with | mk kv hkv =>
              have : kv = m := Nat.succ.inj (congrArg Fin.val heq); subst this; rfl
            rw [if_neg hkm, if_neg hne])
      rw [h0, h0, ht, ht]
      exact dRToCEFun_map_smul Ω (Ω.iota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω) (tailFin v) ⟨m, Nat.lt_of_succ_lt_succ hiv⟩ r x

private theorem dRToCEFun_map_alt {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω : Ω.Form p) (v : Fin p → g.Carrier) (i j : Fin p),
      i ≠ j → v i = v j → dRToCEFun Ω ω v = A.zero
  | 0, _, _, i, _, _, _ => Fin.elim0 i
  | 1, _, _, i, j, hij, _ => by
    cases i with | mk iv hiv =>
    cases j with | mk jv hjv =>
    exact absurd (Fin.ext (by omega)) hij
  | p + 2, ω, v, i, j, hij, hv => by
    cases i with | mk iv hiv =>
    cases j with | mk jv hjv =>
    cases iv with
    | zero =>
      cases jv with
      | zero => exact absurd rfl hij
      | succ j' =>
        cases j' with
        | zero =>
          simp only [dRToCEFun]
          have h1 : tailFin v ⟨0, Nat.zero_lt_succ p⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := hv.symm
          rw [h1, Ω.iota_self, dRToCEFun_zero]
        | succ j'' =>
          let x := v ⟨0, Nat.zero_lt_succ (p + 1)⟩
          let y := v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ p)⟩
          let u := tailFin (tailFin v)
          have hveq : v = consFin x (consFin y u) := by
            funext k; cases k with | mk kv hkv =>
            cases kv with
            | zero => rfl
            | succ m => cases m with | zero => rfl | succ m' => rfl
          rw [hveq, dRToCEFun_swap01 Ω ω x y u]
          have hzero : dRToCEFun Ω ω (consFin y (consFin x u)) = A.zero :=
            dRToCEFun_map_alt Ω (Ω.iota y ω) (consFin x u)
              ⟨0, Nat.zero_lt_succ p⟩ ⟨j'' + 1, Nat.lt_of_succ_lt_succ hjv⟩
              (by intro h; cases h) hv
          rw [hzero, alg_neg_zero]
    | succ i' =>
      cases jv with
      | zero =>
        cases i' with
        | zero =>
          simp only [dRToCEFun]
          have h1 : tailFin v ⟨0, Nat.zero_lt_succ p⟩ = v ⟨0, Nat.zero_lt_succ (p + 1)⟩ := hv
          rw [h1, Ω.iota_self, dRToCEFun_zero]
        | succ i'' =>
          let x := v ⟨0, Nat.zero_lt_succ (p + 1)⟩
          let y := v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ p)⟩
          let u := tailFin (tailFin v)
          have hveq : v = consFin x (consFin y u) := by
            funext k; cases k with | mk kv hkv =>
            cases kv with
            | zero => rfl
            | succ m => cases m with | zero => rfl | succ m' => rfl
          rw [hveq, dRToCEFun_swap01 Ω ω x y u]
          have hzero : dRToCEFun Ω ω (consFin y (consFin x u)) = A.zero :=
            dRToCEFun_map_alt Ω (Ω.iota y ω) (consFin x u)
              ⟨0, Nat.zero_lt_succ p⟩ ⟨i'' + 1, Nat.lt_of_succ_lt_succ hiv⟩
              (by intro h; cases h) hv.symm
          rw [hzero, alg_neg_zero]
      | succ j' =>
        simp only [dRToCEFun]
        exact dRToCEFun_map_alt Ω (Ω.iota (v ⟨0, Nat.zero_lt_succ (p + 1)⟩) ω) (tailFin v)
          ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩
          (fun heq => hij (Fin.ext (congrArg (· + 1) (congrArg Fin.val heq)))) hv

private def dRToCE {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) (p : Nat) (ω : Ω.Form p) : AltForm R g A p where
  toFun := dRToCEFun Ω ω
  map_add := dRToCEFun_map_add Ω ω
  map_smul := dRToCEFun_map_smul Ω ω
  map_alt := dRToCEFun_map_alt Ω ω

private theorem dRToCEFun_lieDeriv {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (x : g.Carrier) (ω : Ω.Form p) (v : Fin p → g.Carrier),
      dRToCEFun Ω (Ω.lieDeriv x ω) v = ceLieDerivFun act x (dRToCE Ω p ω) v
  | 0, x, ω, v => by
    simp only [dRToCEFun, ceLieDerivFun, finSumAlg, alg_neg_zero, alg_add_zero]
    exact Ω.lieDeriv_0 x ω
  | p + 1, x, ω, v => by
    let y := v ⟨0, Nat.zero_lt_succ p⟩
    let tl := tailFin v
    have hv : v = consFin y tl := (consFin_tailFin v).symm
    have hR0 : ceLieDerivFun act x (dRToCE Ω (p + 1) ω) v = ceLieDerivFun act x (dRToCE Ω (p + 1) ω) (consFin y tl) := by
      rw [← hv]
    rw [hR0, ceLieDeriv_iota]
    simp only [dRToCEFun, Ω.lieDeriv_iota, dRToCEFun_add, dRToCEFun_neg]
    rw [dRToCEFun_lieDeriv Ω x (Ω.iota y ω) tl]
    have hi : ceIota y (dRToCE Ω (p + 1) ω) = dRToCE Ω p (Ω.iota y ω) := by
      apply altForm_ext; intro u; simp only [ceIota, dRToCE, dRToCEFun, tailFin_consFin, consFin]
    rw [hi]
    rfl

private theorem dRToCEFun_dR {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    {act : LieActionOnAlg R g A} (Ω : RelDeRhamComplex act) :
    ∀ {p : Nat} (ω : Ω.Form p) (v : Fin (p + 1) → g.Carrier),
      dRToCEFun Ω (Ω.dR ω) v = ceDiffFun act (dRToCE Ω p ω) v
  | 0, ω, v => by
    simp only [dRToCEFun, ceDiffFun, Ω.cartan_0, Ω.lieDeriv_0, dRToCE]
  | p + 1, ω, v => by
    let x := v ⟨0, Nat.zero_lt_succ (p + 1)⟩
    let tl := tailFin v
    change dRToCEFun Ω (Ω.iota x (Ω.dR ω)) tl = A.add (ceLieDerivFun act x (dRToCE Ω (p + 1) ω) tl) (A.neg (ceDiffFun act (ceIota x (dRToCE Ω (p + 1) ω)) tl))
    rw [Ω.cartan_succ, dRToCEFun_add, dRToCEFun_neg, dRToCEFun_lieDeriv Ω x ω tl, dRToCEFun_dR Ω (Ω.iota x ω) tl]
    have hi : ceIota x (dRToCE Ω (p + 1) ω) = dRToCE Ω p (Ω.iota x ω) := by
      apply altForm_ext; intro u; simp only [ceIota, dRToCE, dRToCEFun, tailFin_consFin, consFin]
    rw [hi]

private theorem part3 (R : CommRingData) (g : LieAlgData R) (A : CommAlgData R)
    (act : LieActionOnAlg R g A) (Ω : RelDeRhamComplex act) :
    ∃ (Φ : ∀ p : Nat, Ω.Form p → AltForm R g A p),
      (∀ (p : Nat) (ω : Ω.Form p) (v : Fin p → g.Carrier),
        (Φ p ω).toFun v = dRToCEFun Ω ω v) ∧
      (∀ (p : Nat) (ω : Ω.Form p) (v : Fin (p + 1) → g.Carrier),
        (Φ (p + 1) (Ω.dR ω)).toFun v = ceDiffFun act (Φ p ω) v) ∧
      ((∀ p : Nat,
          (∀ ω1 ω2 : Ω.Form p, Φ p ω1 = Φ p ω2 → ω1 = ω2) ∧
          (∀ α : AltForm R g A p, ∃ ω : Ω.Form p, Φ p ω = α)) →
        ∀ p : Nat,
          ∃ (Hiso : DRCohom Ω p → CECohom act p),
            (∀ (z : { ω : Ω.Form p // IsDRCocycle Ω ω }) (hz : IsCECocycle act (Φ p z.val)),
              Hiso (mkDRCohom Ω z) = mkCECohom act ⟨Φ p z.val, hz⟩) ∧
            (∀ a b : DRCohom Ω p, Hiso a = Hiso b → a = b) ∧
            (∀ b : CECohom act p, ∃ a : DRCohom Ω p, Hiso a = b)) := by
  refine ⟨dRToCE Ω, fun _ _ _ => rfl, fun p ω v => dRToCEFun_dR Ω ω v, fun hbij p => ?_⟩
  have hcoc_fwd : ∀ (z : { ω : Ω.Form p // IsDRCocycle Ω ω }), IsCECocycle act (dRToCE Ω p z.val) := by
    intro z v
    rw [← dRToCEFun_dR Ω z.val v, z.property, dRToCEFun_zero]
  let Hiso : DRCohom Ω p → CECohom act p :=
    Quot.lift (fun z => mkCECohom act ⟨dRToCE Ω p z.val, hcoc_fwd z⟩) (by
      intro z1 z2 hrel
      apply Quot.sound
      cases p with
      | zero =>
        simp only [DRCohomRel] at hrel
        simp only [CECohomRel, hrel]
      | succ q =>
        obtain ⟨η, hη⟩ := hrel
        refine ⟨dRToCE Ω q η, fun v => ?_⟩
        rw [← dRToCEFun_dR Ω η v, ← hη, dRToCEFun_add, dRToCEFun_neg]
        rfl)
  -- Construct inverse Hinv using Classical.choose from hbij
  let Ψ : ∀ n, AltForm R g A n → Ω.Form n := fun n α => Classical.choose ((hbij n).2 α)
  have hΦΨ : ∀ n α, dRToCE Ω n (Ψ n α) = α := fun n α => Classical.choose_spec ((hbij n).2 α)
  have hΨΦ : ∀ n ω, Ψ n (dRToCE Ω n ω) = ω := fun n ω => (hbij n).1 _ _ (hΦΨ n (dRToCE Ω n ω))
  have hcoc_bwd : ∀ (z : { α : AltForm R g A p // IsCECocycle act α }), IsDRCocycle Ω (Ψ p z.val) := by
    intro z
    apply (hbij (p + 1)).1
    apply altForm_ext; intro v
    simp only [dRToCE, dRToCEFun_zero]
    rw [dRToCEFun_dR Ω (Ψ p z.val) v, hΦΨ p z.val]
    exact z.property v
  let Hinv : CECohom act p → DRCohom Ω p :=
    Quot.lift (fun z => mkDRCohom Ω ⟨Ψ p z.val, hcoc_bwd z⟩) (by
      intro z1 z2 hrel
      apply Quot.sound
      cases p with
      | zero =>
        simp only [CECohomRel] at hrel
        simp only [DRCohomRel]
        have heq : z1.val = z2.val := altForm_ext (fun v => congrFun hrel v)
        rw [heq]
      | succ q =>
        obtain ⟨η, hη⟩ := hrel
        refine ⟨Ψ q η, ?_⟩
        apply (hbij (q + 1)).1
        apply altForm_ext; intro v
        simp only [dRToCE, dRToCEFun_add, dRToCEFun_neg]
        rw [dRToCEFun_dR Ω (Ψ q η) v, hΦΨ q η]
        have h1 : dRToCEFun Ω (Ψ (q + 1) z1.val) v = z1.val.toFun v :=
          congrArg (fun f => f.toFun v) (hΦΨ (q + 1) z1.val)
        have h2 : dRToCEFun Ω (Ψ (q + 1) z2.val) v = z2.val.toFun v :=
          congrArg (fun f => f.toFun v) (hΦΨ (q + 1) z2.val)
        rw [h1, h2, hη v])
  have hleft : ∀ a : DRCohom Ω p, Hinv (Hiso a) = a := by
    intro a; induction a using Quot.ind with
    | _ z =>
      simp only [Hiso, Hinv, mkDRCohom, mkCECohom]
      congr 1; apply Subtype.ext; exact hΨΦ p z.val
  have hright : ∀ b : CECohom act p, Hiso (Hinv b) = b := by
    intro b; induction b using Quot.ind with
    | _ z =>
      simp only [Hiso, Hinv, mkDRCohom, mkCECohom]
      congr 1; apply Subtype.ext; exact hΦΨ p z.val
  refine ⟨Hiso, fun z hz => rfl, fun a b hab => by rw [← hleft a, ← hleft b, hab], fun b => ⟨Hinv b, hright b⟩⟩


/-! ## Section 6: Part 4 — Concrete Non-Abelian Witness (`Aff_1` on `Z[x, x^{-1}, y]`) -/

private def intRangeSum (lo : Int) : Nat → (Int → Int) → Int
  | 0, _ => 0
  | n + 1, f => f lo + intRangeSum (lo + 1) n f

private theorem intRangeSum_congr (lo : Int) (n : Nat) {f g : Int → Int}
    (h : ∀ k : Int, lo ≤ k → k < lo + n → f k = g k) :
    intRangeSum lo n f = intRangeSum lo n g := by
  induction n generalizing lo with
  | zero => rfl
  | succ m ih =>
    simp only [intRangeSum]
    rw [h lo (by omega) (by omega), ih (lo + 1) (fun k h1 h2 => h k (by omega) (by omega))]

private theorem intRangeSum_zero (lo : Int) (n : Nat) :
    intRangeSum lo n (fun _ => 0) = 0 := by
  induction n generalizing lo with
  | zero => rfl
  | succ m ih => simp only [intRangeSum, Int.zero_add]; exact ih (lo + 1)

private theorem intRangeSum_add (lo : Int) (n : Nat) (f g : Int → Int) :
    intRangeSum lo n (fun k => f k + g k) = intRangeSum lo n f + intRangeSum lo n g := by
  induction n generalizing lo with
  | zero => rfl
  | succ m ih => simp only [intRangeSum, ih (lo + 1)]; omega

private theorem intRangeSum_mul_left (lo : Int) (n : Nat) (c : Int) (f : Int → Int) :
    intRangeSum lo n (fun k => c * f k) = c * intRangeSum lo n f := by
  induction n generalizing lo with
  | zero => simp only [intRangeSum, Int.mul_zero]
  | succ m ih => simp only [intRangeSum, ih (lo + 1), Int.mul_add]

private theorem intRangeSum_mul_right (lo : Int) (n : Nat) (c : Int) (f : Int → Int) :
    intRangeSum lo n (fun k => f k * c) = intRangeSum lo n f * c := by
  induction n generalizing lo with
  | zero => simp only [intRangeSum, Int.zero_mul]
  | succ m ih => simp only [intRangeSum, ih (lo + 1), Int.add_mul]

private theorem intRangeSum_swap (lo1 : Int) (n1 : Nat) (lo2 : Int) (n2 : Nat) (f : Int → Int → Int) :
    intRangeSum lo1 n1 (fun i => intRangeSum lo2 n2 (fun j => f i j)) =
    intRangeSum lo2 n2 (fun j => intRangeSum lo1 n1 (fun i => f i j)) := by
  induction n1 generalizing lo1 with
  | zero => simp only [intRangeSum, intRangeSum_zero]
  | succ m ih => simp only [intRangeSum, ih (lo1 + 1), intRangeSum_add]

private theorem intRangeSum_shift (lo : Int) (n : Nat) (d : Int) (f : Int → Int) :
    intRangeSum (lo + d) n f = intRangeSum lo n (fun k => f (k + d)) := by
  induction n generalizing lo with
  | zero => rfl
  | succ m ih =>
    simp only [intRangeSum]
    have h1 : lo + d + 1 = lo + 1 + d := by omega
    rw [h1, ih (lo + 1)]

private theorem intRangeSum_rev (lo : Int) (n : Nat) (c : Int) (f : Int → Int) :
    intRangeSum lo n (fun k => f (c - k)) = intRangeSum (c - (lo + n - 1)) n f := by
  have hstep : ∀ (a : Int) (k : Nat) (g : Int → Int),
      intRangeSum a (k + 1) g = intRangeSum a k g + g (a + k) := by
    intro a k g; induction k generalizing a with
    | zero =>
      simp only [intRangeSum, Int.add_zero, Int.zero_add]
      have h0 : a + ((0 : Nat) : Int) = a := by omega
      rw [h0]
    | succ k' ihk =>
      change g a + intRangeSum (a + 1) (k' + 1) g = g a + intRangeSum (a + 1) k' g + g (a + ((k' + 1 : Nat) : Int))
      rw [ihk (a + 1)]
      have ha : a + 1 + (k' : Int) = a + ((k' + 1 : Nat) : Int) := by omega
      rw [ha, Int.add_assoc]
  induction n generalizing lo with
  | zero => rfl
  | succ m ih =>
    change f (c - lo) + intRangeSum (lo + 1) m (fun k => f (c - k)) = intRangeSum (c - (lo + ((m + 1 : Nat) : Int) - 1)) (m + 1) f
    rw [ih (lo + 1), hstep]
    have hlo : c - (lo + 1 + (m : Int) - 1) = c - (lo + ((m + 1 : Nat) : Int) - 1) := by omega
    have hhi : c - (lo + ((m + 1 : Nat) : Int) - 1) + (m : Int) = c - lo := by omega
    rw [hlo, hhi, Int.add_comm]

private theorem intRangeSum_extend_right (lo : Int) (n : Nat) (f : Int → Int)
    (h : f (lo + n) = 0) : intRangeSum lo (n + 1) f = intRangeSum lo n f := by
  induction n generalizing lo with
  | zero =>
    simp only [intRangeSum, Int.add_zero]
    have h0 : lo + ((0 : Nat) : Int) = lo := by omega
    rw [h0] at h; rw [h]
  | succ m ih =>
    change f lo + intRangeSum (lo + 1) (m + 1) f = f lo + intRangeSum (lo + 1) m f
    have h1 : lo + 1 + (m : Int) = lo + ((m + 1 : Nat) : Int) := by omega
    rw [ih (lo + 1) (by rw [h1]; exact h)]

private theorem intRangeSum_extend_left (lo : Int) (n : Nat) (f : Int → Int)
    (h : f (lo - 1) = 0) : intRangeSum (lo - 1) (n + 1) f = intRangeSum lo n f := by
  simp only [intRangeSum, h, Int.zero_add]
  have h1 : lo - 1 + 1 = lo := by omega
  rw [h1]

private theorem intRangeSum_eq_of_support {lo1 lo2 : Int} {n1 n2 : Nat} {f : Int → Int}
    (h1 : ∀ k, (k < lo1 ∨ lo1 + n1 ≤ k) → f k = 0)
    (h2 : ∀ k, (k < lo2 ∨ lo2 + n2 ≤ k) → f k = 0) :
    intRangeSum lo1 n1 f = intRangeSum lo2 n2 f := by
  -- Extend both to a common interval [lo, lo + N)
  let lo := if lo1 ≤ lo2 then lo1 else lo2
  let hi := if lo1 + n1 ≤ lo2 + n2 then lo2 + n2 else lo1 + n1
  have hlo1 : lo ≤ lo1 := by dsimp only [lo]; split <;> omega
  have hlo2 : lo ≤ lo2 := by dsimp only [lo]; split <;> omega
  have hhi1 : lo1 + n1 ≤ hi := by dsimp only [hi]; split <;> omega
  have hhi2 : lo2 + n2 ≤ hi := by dsimp only [hi]; split <;> omega
  have hext : ∀ (a : Int) (m : Nat) (dL dR : Nat),
      (∀ k, (k < a ∨ a + m ≤ k) → f k = 0) →
      intRangeSum (a - dL) (dL + m + dR) f = intRangeSum a m f := by
    intro a m dL dR hsupp
    have hR : ∀ k, intRangeSum (a - dL) (dL + m + k) f = intRangeSum (a - dL) (dL + m) f := by
      intro k; induction k with
      | zero => rfl
      | succ k' ihk =>
        rw [Nat.add_succ, intRangeSum_extend_right _ _ _ (hsupp _ (Or.inr (by omega))), ihk]
    rw [hR dR]
    clear hR
    induction dL with
    | zero =>
      have h0 : a - ((0 : Nat) : Int) = a := by omega
      rw [h0, Nat.zero_add]
    | succ d' ihd =>
      have hsub : a - ((d' + 1 : Nat) : Int) = (a - (d' : Int)) - 1 := by omega
      have hlen : d' + 1 + m = d' + m + 1 := by omega
      rw [hsub, hlen]
      exact (intRangeSum_extend_left (a - (d' : Int)) (d' + m) f (hsupp _ (Or.inl (by omega)))).trans ihd
  have hN1 : (lo1 - lo).toNat + n1 + (hi - (lo1 + n1)).toNat = (hi - lo).toNat := by omega
  have hN2 : (lo2 - lo).toNat + n2 + (hi - (lo2 + n2)).toNat = (hi - lo).toNat := by omega
  have hL1 : lo1 - ((lo1 - lo).toNat : Int) = lo := by omega
  have hL2 : lo2 - ((lo2 - lo).toNat : Int) = lo := by omega
  have e1 := hext lo1 n1 (lo1 - lo).toNat (hi - (lo1 + n1)).toNat h1
  have e2 := hext lo2 n2 (lo2 - lo).toNat (hi - (lo2 + n2)).toNat h2
  rw [hL1, hN1] at e1
  rw [hL2, hN2] at e2
  exact e1.symm.trans e2

private def natRangeSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => natRangeSum n f + f n

private theorem natRangeSum_congr (n : Nat) {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) :
    natRangeSum n f = natRangeSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natRangeSum, h m (Nat.lt_succ_self m), ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

private theorem natRangeSum_zero (n : Nat) : natRangeSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natRangeSum, ih, Int.add_zero]

private theorem natRangeSum_add (n : Nat) (f g : Nat → Int) :
    natRangeSum n (fun k => f k + g k) = natRangeSum n f + natRangeSum n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natRangeSum, ih]; omega

private theorem natRangeSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    natRangeSum n (fun k => c * f k) = c * natRangeSum n f := by
  induction n with
  | zero => simp only [natRangeSum, Int.mul_zero]
  | succ m ih => simp only [natRangeSum, ih, Int.mul_add]

private theorem natRangeSum_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    natRangeSum n (fun k => f k * c) = natRangeSum n f * c := by
  induction n with
  | zero => simp only [natRangeSum, Int.zero_mul]
  | succ m ih => simp only [natRangeSum, ih, Int.add_mul]

private theorem natRangeSum_swap (n1 n2 : Nat) (f : Nat → Nat → Int) :
    natRangeSum n1 (fun i => natRangeSum n2 (fun j => f i j)) =
    natRangeSum n2 (fun j => natRangeSum n1 (fun i => f i j)) := by
  induction n1 with
  | zero => simp only [natRangeSum, natRangeSum_zero]
  | succ m ih => simp only [natRangeSum, ih, natRangeSum_add]

private theorem natRangeSum_rev (n : Nat) (f : Nat → Int) :
    natRangeSum (n + 1) (fun k => f (n - k)) = natRangeSum (n + 1) f := by
  have hgen : ∀ (m : Nat) (g : Nat → Int),
      natRangeSum (m + 1) (fun k => g (m - k)) = natRangeSum (m + 1) g := by
    intro m; induction m with
    | zero => intro g; rfl
    | succ m' ih =>
      intro g
      change natRangeSum (m' + 1) (fun k => g (m' + 1 - k)) + g (m' + 1 - (m' + 1)) = natRangeSum (m' + 2) g
      rw [Nat.sub_self]
      have h1 : natRangeSum (m' + 1) (fun k => g (m' + 1 - k)) =
          natRangeSum (m' + 1) (fun k => g (m' - k + 1)) := by
        apply natRangeSum_congr; intro k hk; congr 1; omega
      rw [h1, ih (fun k => g (k + 1))]
      -- Show natRangeSum (m' + 1) (fun k => g (k + 1)) + g 0 = natRangeSum (m' + 2) g
      have hshift : ∀ k, natRangeSum k (fun j => g (j + 1)) + g 0 = natRangeSum (k + 1) g := by
        intro k; induction k with
        | zero => simp only [natRangeSum, Int.zero_add]
        | succ k' ihk =>
          change natRangeSum k' (fun j => g (j + 1)) + g (k' + 1) + g 0 = natRangeSum (k' + 1) g + g (k' + 1)
          omega
      exact hshift (m' + 1)
  exact hgen n f

private theorem natRangeSum_eq_of_support {n1 n2 : Nat} {f : Nat → Int}
    (h1 : ∀ k, n1 ≤ k → f k = 0) (h2 : ∀ k, n2 ≤ k → f k = 0) :
    natRangeSum n1 f = natRangeSum n2 f := by
  have hext : ∀ (m d : Nat), (∀ k, m ≤ k → f k = 0) → natRangeSum (m + d) f = natRangeSum m f := by
    intro m d h; induction d with
    | zero => rfl
    | succ d' ih =>
      change natRangeSum (m + d') f + f (m + d') = natRangeSum m f
      rw [h (m + d') (by omega), Int.add_zero, ih]
  by_cases hle : n1 ≤ n2
  · have := hext n1 (n2 - n1) h1; rw [Nat.add_sub_of_le hle] at this; exact this.symm
  · have hle2 : n2 ≤ n1 := by omega
    have := hext n2 (n1 - n2) h2; rw [Nat.add_sub_of_le hle2] at this; exact this

private theorem intRangeSum_natRangeSum_swap (lo : Int) (n1 n2 : Nat) (f : Int → Nat → Int) :
    intRangeSum lo n1 (fun i => natRangeSum n2 (fun j => f i j)) =
    natRangeSum n2 (fun j => intRangeSum lo n1 (fun i => f i j)) := by
  induction n2 with
  | zero => simp only [natRangeSum, intRangeSum_zero]
  | succ m ih => simp only [natRangeSum, intRangeSum_add, ih]

private def aff1Zero : Aff1Poly where
  coeff := fun _ _ => 0
  xBound := 0
  yBound := 0
  zero_outside := fun _ _ _ => rfl

private def aff1One : Aff1Poly where
  coeff := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  xBound := 1
  yBound := 1
  zero_outside := fun i j h => by
    rw [if_neg (by omega)]

private def aff1Add (p q : Aff1Poly) : Aff1Poly where
  coeff := fun i j => p.coeff i j + q.coeff i j
  xBound := Nat.max p.xBound q.xBound
  yBound := Nat.max p.yBound q.yBound
  zero_outside := fun i j h => by
    have hpx : p.xBound ≤ Nat.max p.xBound q.xBound := Nat.le_max_left _ _
    have hqx : q.xBound ≤ Nat.max p.xBound q.xBound := Nat.le_max_right _ _
    have hpy : p.yBound ≤ Nat.max p.yBound q.yBound := Nat.le_max_left _ _
    have hqy : q.yBound ≤ Nat.max p.yBound q.yBound := Nat.le_max_right _ _
    have hp : p.coeff i j = 0 := p.zero_outside i j (by omega)
    have hq : q.coeff i j = 0 := q.zero_outside i j (by omega)
    rw [hp, hq, Int.add_zero]

private def aff1Neg (p : Aff1Poly) : Aff1Poly where
  coeff := fun i j => - p.coeff i j
  xBound := p.xBound
  yBound := p.yBound
  zero_outside := fun i j h => by rw [p.zero_outside i j h]; rfl

private def aff1Smul (r : Int) (p : Aff1Poly) : Aff1Poly where
  coeff := fun i j => r * p.coeff i j
  xBound := p.xBound
  yBound := p.yBound
  zero_outside := fun i j h => by rw [p.zero_outside i j h, Int.mul_zero]

private def aff1Mul (p q : Aff1Poly) : Aff1Poly where
  coeff := fun i j =>
    intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
      natRangeSum (j + 1) (fun j1 => p.coeff i1 j1 * q.coeff (i - i1) (j - j1)))
  xBound := p.xBound + q.xBound
  yBound := p.yBound + q.yBound
  zero_outside := fun i j h => by
    rw [intRangeSum_congr (-(p.xBound : Int)) (2 * p.xBound + 1) (g := fun _ => 0) (fun i1 h1 h2 => by
      rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun j1 hj1 => by
        by_cases hp : (p.xBound : Int) ≤ i1.natAbs ∨ p.yBound ≤ j1
        · rw [p.zero_outside i1 j1 hp, Int.zero_mul]
        · have hq : (q.xBound : Int) ≤ (i - i1).natAbs ∨ q.yBound ≤ j - j1 := by omega
          rw [q.zero_outside (i - i1) (j - j1) hq, Int.mul_zero]), natRangeSum_zero]),
      intRangeSum_zero]

private theorem aff1Mul_comm_coeff (p q : Aff1Poly) (i : Int) (j : Nat) :
    (aff1Mul p q).coeff i j = (aff1Mul q p).coeff i j := by
  simp only [aff1Mul]
  -- Swap sum order and reverse both i1 ↦ i - i1 and j1 ↦ j - j1
  have h1 : intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
      natRangeSum (j + 1) (fun j1 => p.coeff i1 j1 * q.coeff (i - i1) (j - j1))) =
      intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
      natRangeSum (j + 1) (fun j1 => q.coeff (i - i1) j1 * p.coeff i1 (j - j1))) := by
    apply intRangeSum_congr; intro i1 _ _
    rw [← natRangeSum_rev j (fun j1 => q.coeff (i - i1) j1 * p.coeff i1 (j - j1))]
    apply natRangeSum_congr; intro j1 hj1
    have hj : j - (j - j1) = j1 := by omega
    rw [hj, Int.mul_comm]
  rw [h1]
  have hrev := intRangeSum_rev (-(p.xBound : Int)) (2 * p.xBound + 1) i
    (fun k => natRangeSum (j + 1) (fun j1 => q.coeff k j1 * p.coeff (i - k) (j - j1)))
  have h2 : intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
      natRangeSum (j + 1) (fun j1 => q.coeff (i - i1) j1 * p.coeff i1 (j - j1))) =
      intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
      natRangeSum (j + 1) (fun j1 => q.coeff (i - i1) j1 * p.coeff (i - (i - i1)) (j - j1))) := by
    apply intRangeSum_congr; intro i1 _ _
    apply natRangeSum_congr; intro j1 _
    have hi : i - (i - i1) = i1 := by omega
    rw [hi]
  rw [h2, hrev]
  apply intRangeSum_eq_of_support
  · intro k hk
    rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun j1 _ => by
      rw [p.zero_outside (i - k) (j - j1) (Or.inl (by omega)), Int.mul_zero]), natRangeSum_zero]
  · intro k hk
    rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun j1 _ => by
      rw [q.zero_outside k j1 (Or.inl (by omega)), Int.zero_mul]), natRangeSum_zero]

private theorem aff1Mul_congr {p1 p2 q1 q2 : Aff1Poly} (hp : Aff1PolyEq p1 p2) (hq : Aff1PolyEq q1 q2) :
    Aff1PolyEq (aff1Mul p1 q1) (aff1Mul p2 q2) := by
  intro i j; simp only [aff1Mul]
  have h1 : intRangeSum (-(p1.xBound : Int)) (2 * p1.xBound + 1) (fun i1 =>
      natRangeSum (j + 1) (fun j1 => p1.coeff i1 j1 * q1.coeff (i - i1) (j - j1))) =
      intRangeSum (-(p1.xBound : Int)) (2 * p1.xBound + 1) (fun i1 =>
      natRangeSum (j + 1) (fun j1 => p2.coeff i1 j1 * q2.coeff (i - i1) (j - j1))) := by
    apply intRangeSum_congr; intro i1 _ _; apply natRangeSum_congr; intro j1 _
    rw [hp i1 j1, hq (i - i1) (j - j1)]
  rw [h1]
  apply intRangeSum_eq_of_support
  · intro k hk
    rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun j1 _ => by
      rw [← hp k j1, p1.zero_outside k j1 (Or.inl (by omega)), Int.zero_mul]), natRangeSum_zero]
  · intro k hk
    rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun j1 _ => by
      rw [p2.zero_outside k j1 (Or.inl (by omega)), Int.zero_mul]), natRangeSum_zero]

private theorem aff1Mul_assoc_coeff (p q r : Aff1Poly) (i : Int) (j : Nat) :
    (aff1Mul (aff1Mul p q) r).coeff i j = (aff1Mul p (aff1Mul q r)).coeff i j := by
  -- Both sides equal ∑_{i1} ∑_{i2} ∑_{j1} ∑_{j2} p(i1,j1) q(i2,j2) r(i-i1-i2, j-j1-j2)
  let B := p.xBound + q.xBound + r.xBound + i.natAbs
  -- Expand LHS:
  have hL : (aff1Mul (aff1Mul p q) r).coeff i j =
      intRangeSum (-(B : Int)) (2 * B + 1) (fun i1 =>
        intRangeSum (-(B : Int)) (2 * B + 1) (fun i2 =>
          natRangeSum (j + 1) (fun j1 =>
            natRangeSum (j + 1 - j1) (fun j2 =>
              p.coeff i1 j1 * q.coeff i2 j2 * r.coeff (i - i1 - i2) (j - j1 - j2))))) := by
    simp only [aff1Mul]
    have hstep1 : intRangeSum (-((p.xBound + q.xBound : Nat) : Int)) (2 * (p.xBound + q.xBound) + 1)
        (fun s => natRangeSum (j + 1) (fun k =>
          intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
            natRangeSum (k + 1) (fun j1 => p.coeff i1 j1 * q.coeff (s - i1) (k - j1))) * r.coeff (i - s) (j - k))) =
        intRangeSum (-(B : Int)) (2 * B + 1) (fun i1 =>
          intRangeSum (-(B : Int)) (2 * B + 1) (fun s =>
            natRangeSum (j + 1) (fun k =>
              natRangeSum (k + 1) (fun j1 => p.coeff i1 j1 * q.coeff (s - i1) (k - j1) * r.coeff (i - s) (j - k))))) := by
      have hext_s : intRangeSum (-((p.xBound + q.xBound : Nat) : Int)) (2 * (p.xBound + q.xBound) + 1)
          (fun s => natRangeSum (j + 1) (fun k =>
            intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
              natRangeSum (k + 1) (fun j1 => p.coeff i1 j1 * q.coeff (s - i1) (k - j1))) * r.coeff (i - s) (j - k))) =
          intRangeSum (-(B : Int)) (2 * B + 1) (fun s =>
            natRangeSum (j + 1) (fun k =>
              intRangeSum (-(B : Int)) (2 * B + 1) (fun i1 =>
                natRangeSum (k + 1) (fun j1 => p.coeff i1 j1 * q.coeff (s - i1) (k - j1) * r.coeff (i - s) (j - k))))) := by
        apply Eq.trans (intRangeSum_eq_of_support (lo2 := -(B : Int)) (n2 := 2 * B + 1)
          (fun s hs => by
            rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun k _ => by
              rw [intRangeSum_congr (-(p.xBound : Int)) (2 * p.xBound + 1) (g := fun _ => 0) (fun i1 _ _ => by
                rw [natRangeSum_congr (k + 1) (g := fun _ => 0) (fun j1 _ => by
                  by_cases hp : (p.xBound : Int) ≤ i1.natAbs
                  · rw [p.zero_outside i1 j1 (Or.inl hp), Int.zero_mul]
                  · rw [q.zero_outside (s - i1) (k - j1) (Or.inl (by omega)), Int.mul_zero]), natRangeSum_zero]),
                intRangeSum_zero, Int.zero_mul]), natRangeSum_zero])
          (fun s hs => by
            rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun k _ => by
              rw [r.zero_outside (i - s) (j - k) (Or.inl (by omega)), Int.mul_zero]), natRangeSum_zero]))
        apply intRangeSum_congr; intro s _ _
        apply natRangeSum_congr; intro k _
        rw [← intRangeSum_mul_right]
        apply Eq.trans (intRangeSum_eq_of_support (lo2 := -(B : Int)) (n2 := 2 * B + 1)
          (fun i1 hi1 => by
            rw [natRangeSum_congr (k + 1) (g := fun _ => 0) (fun j1 _ => by
              rw [p.zero_outside i1 j1 (Or.inl (by omega)), Int.zero_mul]), natRangeSum_zero, Int.zero_mul])
          (fun i1 hi1 => by
            rw [natRangeSum_congr (k + 1) (g := fun _ => 0) (fun j1 _ => by
              rw [p.zero_outside i1 j1 (Or.inl (by omega)), Int.zero_mul]), natRangeSum_zero, Int.zero_mul]))
        apply intRangeSum_congr; intro i1 _ _
        rw [← natRangeSum_mul_right]
      rw [hext_s]
      have hswap1 : ∀ s, natRangeSum (j + 1) (fun k =>
          intRangeSum (-(B : Int)) (2 * B + 1) (fun i1 =>
            natRangeSum (k + 1) (fun j1 => p.coeff i1 j1 * q.coeff (s - i1) (k - j1) * r.coeff (i - s) (j - k)))) =
          intRangeSum (-(B : Int)) (2 * B + 1) (fun i1 =>
            natRangeSum (j + 1) (fun k =>
              natRangeSum (k + 1) (fun j1 => p.coeff i1 j1 * q.coeff (s - i1) (k - j1) * r.coeff (i - s) (j - k)))) :=
        fun s => (intRangeSum_natRangeSum_swap _ _ _ _).symm
      rw [intRangeSum_congr _ _ (fun s _ _ => hswap1 s), intRangeSum_swap]
    rw [hstep1]
    apply intRangeSum_congr; intro i1 hi1_lo hi1_hi
    -- Shift s = i1 + i2 and re-index (k, j1) to (j1, j2 = k - j1)
    have htri : ∀ (f : Nat → Nat → Int),
        natRangeSum (j + 1) (fun k => natRangeSum (k + 1) (fun j1 => f j1 (k - j1))) =
        natRangeSum (j + 1) (fun j1 => natRangeSum (j + 1 - j1) (fun j2 => f j1 j2)) := by
      intro f
      have hpad : natRangeSum (j + 1) (fun k => natRangeSum (k + 1) (fun j1 => f j1 (k - j1))) =
          natRangeSum (j + 1) (fun k => natRangeSum (j + 1) (fun j1 => if j1 ≤ k then f j1 (k - j1) else 0)) := by
        apply natRangeSum_congr; intro k hk
        rw [natRangeSum_congr (k + 1) (g := fun j1 => if j1 ≤ k then f j1 (k - j1) else 0) (fun j1 hj1 => by rw [if_pos (by omega)])]
        apply natRangeSum_eq_of_support
        · intro j1 hj1; rw [if_neg (by omega)]
        · intro j1 hj1; rw [if_neg (by omega)]
      rw [hpad, natRangeSum_swap]
      apply natRangeSum_congr; intro j1 hj1
      have hshift : ∀ m, natRangeSum (j1 + m) (fun k => if j1 ≤ k then f j1 (k - j1) else 0) =
          natRangeSum m (fun j2 => f j1 j2) := by
        intro m; induction m with
        | zero =>
          rw [Nat.add_zero]
          rw [natRangeSum_congr j1 (g := fun _ => 0) (fun k hk => by rw [if_neg (by omega)]), natRangeSum_zero]; rfl
        | succ m' ihm =>
          change natRangeSum (j1 + m') (fun k => if j1 ≤ k then f j1 (k - j1) else 0) +
            (if j1 ≤ j1 + m' then f j1 (j1 + m' - j1) else 0) =
            natRangeSum m' (fun j2 => f j1 j2) + f j1 m'
          rw [ihm, if_pos (by omega), Nat.add_sub_cancel_left]
      have hj1m : j1 + (j + 1 - j1) = j + 1 := by omega
      exact (congrArg (fun n => natRangeSum n (fun k => if j1 ≤ k then f j1 (k - j1) else 0)) hj1m.symm).trans (hshift (j + 1 - j1))
    have htri_apply : ∀ s, natRangeSum (j + 1) (fun k => natRangeSum (k + 1) (fun j1 =>
          p.coeff i1 j1 * q.coeff (s - i1) (k - j1) * r.coeff (i - s) (j - k))) =
        natRangeSum (j + 1) (fun j1 => natRangeSum (j + 1 - j1) (fun j2 =>
          p.coeff i1 j1 * q.coeff (s - i1) j2 * r.coeff (i - s) (j - (j1 + j2)))) := by
      intro s
      rw [← htri (fun j1 j2 => p.coeff i1 j1 * q.coeff (s - i1) j2 * r.coeff (i - s) (j - (j1 + j2)))]
      apply natRangeSum_congr; intro k _
      apply natRangeSum_congr; intro j1 hj1
      have hk : j1 + (k - j1) = k := by omega
      rw [hk]
    rw [intRangeSum_congr _ _ (fun s _ _ => htri_apply s)]
    -- Now shift s ↦ i2 = s - i1
    have hshift_s : intRangeSum (-(B : Int)) (2 * B + 1) (fun s =>
        natRangeSum (j + 1) (fun j1 => natRangeSum (j + 1 - j1) (fun j2 =>
          p.coeff i1 j1 * q.coeff (s - i1) j2 * r.coeff (i - s) (j - (j1 + j2))))) =
        intRangeSum (-(B : Int) + i1) (2 * B + 1) (fun s =>
        natRangeSum (j + 1) (fun j1 => natRangeSum (j + 1 - j1) (fun j2 =>
          p.coeff i1 j1 * q.coeff (s - i1) j2 * r.coeff (i - s) (j - (j1 + j2))))) := by
      apply intRangeSum_eq_of_support
      · intro s hs
        rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun j1 _ => by
          rw [natRangeSum_congr (j + 1 - j1) (g := fun _ => 0) (fun j2 _ => by
            rw [r.zero_outside (i - s) (j - (j1 + j2)) (Or.inl (by omega)), Int.mul_zero]), natRangeSum_zero]), natRangeSum_zero]
      · intro s hs
        rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun j1 _ => by
          rw [natRangeSum_congr (j + 1 - j1) (g := fun _ => 0) (fun j2 _ => by
            rw [q.zero_outside (s - i1) j2 (Or.inl (by omega)), Int.mul_zero, Int.zero_mul]), natRangeSum_zero]), natRangeSum_zero]
    rw [hshift_s, intRangeSum_shift]
    apply intRangeSum_congr; intro i2 _ _
    apply natRangeSum_congr; intro j1 _
    apply natRangeSum_congr; intro j2 _
    have hs1 : i2 + i1 - i1 = i2 := by omega
    have hs2 : i - (i2 + i1) = i - i1 - i2 := by omega
    have hs3 : j - (j1 + j2) = j - j1 - j2 := by omega
    rw [hs1, hs2, hs3]
  -- Expand RHS:
  have hR : (aff1Mul p (aff1Mul q r)).coeff i j =
      intRangeSum (-(B : Int)) (2 * B + 1) (fun i1 =>
        intRangeSum (-(B : Int)) (2 * B + 1) (fun i2 =>
          natRangeSum (j + 1) (fun j1 =>
            natRangeSum (j + 1 - j1) (fun j2 =>
              p.coeff i1 j1 * q.coeff i2 j2 * r.coeff (i - i1 - i2) (j - j1 - j2))))) := by
    simp only [aff1Mul]
    apply Eq.trans (intRangeSum_eq_of_support (lo2 := -(B : Int)) (n2 := 2 * B + 1)
      (fun i1 hi1 => by
        rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun j1 _ => by
          rw [p.zero_outside i1 j1 (Or.inl (by omega)), Int.zero_mul]), natRangeSum_zero])
      (fun i1 hi1 => by
        rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun j1 _ => by
          rw [p.zero_outside i1 j1 (Or.inl (by omega)), Int.zero_mul]), natRangeSum_zero]))
    apply intRangeSum_congr; intro i1 _ _
    have hinner : natRangeSum (j + 1) (fun j1 =>
        p.coeff i1 j1 * intRangeSum (-(q.xBound : Int)) (2 * q.xBound + 1) (fun i2 =>
          natRangeSum (j - j1 + 1) (fun j2 => q.coeff i2 j2 * r.coeff (i - i1 - i2) (j - j1 - j2)))) =
        intRangeSum (-(B : Int)) (2 * B + 1) (fun i2 =>
          natRangeSum (j + 1) (fun j1 =>
            natRangeSum (j + 1 - j1) (fun j2 => p.coeff i1 j1 * q.coeff i2 j2 * r.coeff (i - i1 - i2) (j - j1 - j2)))) := by
      rw [intRangeSum_natRangeSum_swap]
      apply natRangeSum_congr; intro j1 hj1
      rw [← intRangeSum_mul_left]
      apply Eq.trans (intRangeSum_eq_of_support (lo2 := -(B : Int)) (n2 := 2 * B + 1)
        (fun i2 hi2 => by
          rw [natRangeSum_congr (j - j1 + 1) (g := fun _ => 0) (fun j2 _ => by
            rw [q.zero_outside i2 j2 (Or.inl (by omega)), Int.zero_mul]), natRangeSum_zero, Int.mul_zero])
        (fun i2 hi2 => by
          rw [natRangeSum_congr (j - j1 + 1) (g := fun _ => 0) (fun j2 _ => by
            rw [q.zero_outside i2 j2 (Or.inl (by omega)), Int.zero_mul]), natRangeSum_zero, Int.mul_zero]))
      apply intRangeSum_congr; intro i2 _ _
      have hj : j - j1 + 1 = j + 1 - j1 := by omega
      rw [hj, ← natRangeSum_mul_left]
      apply natRangeSum_congr; intro j2 _
      exact (Int.mul_assoc _ _ _).symm
    exact hinner
  exact hL.trans hR.symm

private def aff1AlgData : CommAlgData intCommRing where
  Carrier := Aff1Ring
  zero := Quot.mk Aff1PolyEq aff1Zero
  one := Quot.mk Aff1PolyEq aff1One
  add := fun x y => Quot.lift (fun p => Quot.lift (fun q => Quot.mk Aff1PolyEq (aff1Add p q))
      (fun _ _ hq => Quot.sound (fun i j => by simp only [aff1Add, hq i j])) y)
    (fun _ _ hp => by induction y using Quot.ind with | _ q => exact Quot.sound (fun i j => by simp only [aff1Add, hp i j])) x
  neg := Quot.lift (fun p => Quot.mk Aff1PolyEq (aff1Neg p))
    (fun _ _ hp => Quot.sound (fun i j => by simp only [aff1Neg, hp i j]))
  mul := fun x y => Quot.lift (fun p => Quot.lift (fun q => Quot.mk Aff1PolyEq (aff1Mul p q))
      (fun _ _ hq => Quot.sound (aff1Mul_congr (fun _ _ => rfl) hq)) y)
    (fun _ _ hp => by induction y using Quot.ind with | _ q => exact Quot.sound (aff1Mul_congr hp (fun _ _ => rfl))) x
  smul := fun r => Quot.lift (fun p => Quot.mk Aff1PolyEq (aff1Smul r p))
    (fun _ _ hp => Quot.sound (fun i j => by simp only [aff1Smul, hp i j]))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    exact Quot.sound (fun i j => Int.add_assoc _ _ _)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    exact Quot.sound (fun i j => Int.add_comm _ _)
  zero_add := fun x => by
    induction x using Quot.ind with | _ p =>
    exact Quot.sound (fun i j => Int.zero_add _)
  add_left_neg := fun x => by
    induction x using Quot.ind with | _ p =>
    exact Quot.sound (fun i j => Int.add_left_neg _)
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    exact Quot.sound (fun i j => aff1Mul_assoc_coeff p q r i j)
  mul_comm := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    exact Quot.sound (fun i j => aff1Mul_comm_coeff p q i j)
  one_mul := fun x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; intro i j
    simp only [aff1Mul, aff1One]
    have hlo : -((1 : Nat) : Int) = -1 := rfl
    rw [hlo]
    change natRangeSum (j + 1) (fun j1 => (if (-1 : Int) = 0 ∧ j1 = 0 then (1 : Int) else 0) * p.coeff (i - -1) (j - j1)) +
      (natRangeSum (j + 1) (fun j1 => (if ((-1 : Int) + 1) = 0 ∧ j1 = 0 then (1 : Int) else 0) * p.coeff (i - (-1 + 1)) (j - j1)) +
      (natRangeSum (j + 1) (fun j1 => (if ((-1 : Int) + 1 + 1) = 0 ∧ j1 = 0 then (1 : Int) else 0) * p.coeff (i - (-1 + 1 + 1)) (j - j1)) + 0)) =
      p.coeff i j
    have h0 : natRangeSum (j + 1) (fun j1 => (if (0 : Int) = 0 ∧ j1 = 0 then (1 : Int) else 0) * p.coeff (i - 0) (j - j1)) =
        p.coeff i j := by
      have hzero : natRangeSum (j + 1) (fun j1 => (if (0 : Int) = 0 ∧ j1 = 0 then (1 : Int) else 0) * p.coeff (i - 0) (j - j1)) =
          natRangeSum 1 (fun j1 => (if (0 : Int) = 0 ∧ j1 = 0 then (1 : Int) else 0) * p.coeff (i - 0) (j - j1)) :=
        natRangeSum_eq_of_support (fun k hk => by rw [if_neg (by omega), Int.zero_mul]) (fun k hk => by
          rw [if_neg (by omega), Int.zero_mul])
      rw [hzero]
      change 0 + (if (0 : Int) = 0 ∧ (0 : Nat) = 0 then (1 : Int) else 0) * p.coeff (i - 0) (j - 0) = p.coeff i j
      rw [if_pos (And.intro rfl rfl), Int.one_mul, Int.zero_add, Int.sub_zero, Nat.sub_zero]
    have hneg1 : natRangeSum (j + 1) (fun j1 => (if (-1 : Int) = 0 ∧ j1 = 0 then (1 : Int) else 0) * p.coeff (i - -1) (j - j1)) = 0 := by
      rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun _ _ => by rw [if_neg (by omega), Int.zero_mul]), natRangeSum_zero]
    have hpos1 : natRangeSum (j + 1) (fun j1 => (if (1 : Int) = 0 ∧ j1 = 0 then (1 : Int) else 0) * p.coeff (i - 1) (j - j1)) = 0 := by
      rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun _ _ => by rw [if_neg (by omega), Int.zero_mul]), natRangeSum_zero]
    have hadd1 : (-1 : Int) + 1 = 0 := rfl
    have hadd2 : (0 : Int) + 1 = 1 := rfl
    rw [hadd1, hadd2, hneg1, h0, hpos1, Int.zero_add, Int.add_zero, Int.add_zero]
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    apply Quot.sound; intro i j
    simp only [aff1Mul, aff1Add]
    rw [← intRangeSum_add]
    apply intRangeSum_congr; intro i1 _ _
    rw [← natRangeSum_add]
    apply natRangeSum_congr; intro j1 _
    exact Int.mul_add _ _ _
  smul_add := fun r x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    exact Quot.sound (fun i j => Int.mul_add _ _ _)
  add_smul := fun r s x => by
    induction x using Quot.ind with | _ p =>
    exact Quot.sound (fun i j => Int.add_mul _ _ _)
  mul_smul := fun r s x => by
    induction x using Quot.ind with | _ p =>
    exact Quot.sound (fun i j => Int.mul_assoc _ _ _)
  one_smul := fun x => by
    induction x using Quot.ind with | _ p =>
    exact Quot.sound (fun i j => Int.one_mul _)
  smul_mul_assoc := fun r x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; intro i j
    let r' : Int := r
    simp only [aff1Mul, aff1Smul]
    change r' * intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
      natRangeSum (j + 1) (fun j1 => p.coeff i1 j1 * q.coeff (i - i1) (j - j1))) =
      intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
      natRangeSum (j + 1) (fun j1 => (r' * p.coeff i1 j1) * q.coeff (i - i1) (j - j1)))
    rw [← intRangeSum_mul_left]
    apply intRangeSum_congr; intro i1 _ _
    rw [← natRangeSum_mul_left]
    apply natRangeSum_congr; intro j1 _
    exact (Int.mul_assoc _ _ _).symm

private theorem aff1DerivH_leibniz (p q : Aff1Poly) :
    Aff1PolyEq (aff1DerivH (aff1Mul p q)) (aff1Add (aff1Mul (aff1DerivH p) q) (aff1Mul p (aff1DerivH q))) := by
  intro i j; simp only [aff1DerivH, aff1Mul, aff1Add]
  rw [← intRangeSum_mul_left, ← intRangeSum_add]
  apply intRangeSum_congr; intro i1 _ _
  rw [← natRangeSum_mul_left, ← natRangeSum_add]
  apply natRangeSum_congr; intro j1 _
  have hi : i = i1 + (i - i1) := by omega
  have hL : i * (p.coeff i1 j1 * q.coeff (i - i1) (j - j1)) =
      (i1 + (i - i1)) * (p.coeff i1 j1 * q.coeff (i - i1) (j - j1)) := by rw [← hi]
  rw [hL, Int.add_mul]
  congr 1 <;> ac_rfl

private theorem aff1DerivE_leibniz (p q : Aff1Poly) :
    Aff1PolyEq (aff1DerivE (aff1Mul p q)) (aff1Add (aff1Mul (aff1DerivE p) q) (aff1Mul p (aff1DerivE q))) := by
  intro i j; simp only [aff1DerivE, aff1Mul, aff1Add]
  -- LHS: (j+1) * ∑_{i1} ∑_{j1 ≤ j+1} p(i1, j1) q(i-1-i1, j+1-j1)
  -- Split j+1 = j1 + (j+1-j1):
  have hL : ((j + 1 : Nat) : Int) * intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
      natRangeSum (j + 2) (fun j1 => p.coeff i1 j1 * q.coeff (i - 1 - i1) (j + 1 - j1))) =
      intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
        natRangeSum (j + 2) (fun j1 => (j1 : Int) * p.coeff i1 j1 * q.coeff (i - 1 - i1) (j + 1 - j1))) +
      intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
        natRangeSum (j + 2) (fun j1 => p.coeff i1 j1 * (((j + 1 - j1 : Nat) : Int) * q.coeff (i - 1 - i1) (j + 1 - j1)))) := by
    rw [← intRangeSum_mul_left, ← intRangeSum_add]
    apply intRangeSum_congr; intro i1 _ _
    rw [← natRangeSum_mul_left, ← natRangeSum_add]
    apply natRangeSum_congr; intro j1 hj1
    have hj : ((j + 1 : Nat) : Int) = (j1 : Int) + ((j + 1 - j1 : Nat) : Int) := by omega
    rw [hj, Int.add_mul]
    congr 1 <;> ac_rfl
  rw [hL]
  congr 1
  · -- First term: shift j1 = k + 1 and i1' = i1 + 1
    have hshift_j : ∀ i1, natRangeSum (j + 2) (fun j1 => (j1 : Int) * p.coeff i1 j1 * q.coeff (i - 1 - i1) (j + 1 - j1)) =
        natRangeSum (j + 1) (fun k => ((k + 1 : Nat) : Int) * p.coeff i1 (k + 1) * q.coeff (i - 1 - i1) (j - k)) := by
      intro i1
      have hs : ∀ m (g : Nat → Int), g 0 = 0 → natRangeSum (m + 1) g = natRangeSum m (fun k => g (k + 1)) := by
        intro m g hg0; induction m with
        | zero => simp only [natRangeSum, hg0, Int.zero_add]
        | succ m' ihm =>
          change natRangeSum (m' + 1) g + g (m' + 1) = natRangeSum m' (fun k => g (k + 1)) + g (m' + 1)
          rw [ihm]
      rw [hs (j + 1) _ (by show ((0 : Nat) : Int) * _ * _ = 0; rw [show ((0 : Nat) : Int) = 0 from rfl, Int.zero_mul, Int.zero_mul])]
      apply natRangeSum_congr; intro k _
      have hk : j + 1 - (k + 1) = j - k := by omega
      rw [hk]
    rw [intRangeSum_congr _ _ (fun i1 _ _ => hshift_j i1)]
    -- Shift i1 ↦ i1' = i1 + 1
    have hshift_i : intRangeSum (-(p.xBound : Int)) (2 * p.xBound + 1) (fun i1 =>
        natRangeSum (j + 1) (fun k => ((k + 1 : Nat) : Int) * p.coeff i1 (k + 1) * q.coeff (i - 1 - i1) (j - k))) =
        intRangeSum (-((p.xBound + 1 : Nat) : Int) + (-1)) (2 * (p.xBound + 1) + 1) (fun i1 =>
        natRangeSum (j + 1) (fun k => ((k + 1 : Nat) : Int) * p.coeff i1 (k + 1) * q.coeff (i - 1 - i1) (j - k))) := by
      apply intRangeSum_eq_of_support
      · intro i1 hi1
        rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun k _ => by
          rw [p.zero_outside i1 (k + 1) (Or.inl (by omega)), Int.mul_zero, Int.zero_mul]), natRangeSum_zero]
      · intro i1 hi1
        rw [natRangeSum_congr (j + 1) (g := fun _ => 0) (fun k _ => by
          rw [p.zero_outside i1 (k + 1) (Or.inl (by omega)), Int.mul_zero, Int.zero_mul]), natRangeSum_zero]
    rw [hshift_i, intRangeSum_shift]
    apply intRangeSum_congr; intro i1 _ _
    apply natRangeSum_congr; intro k _
    have hi1 : i1 + -1 = i1 - 1 := by omega
    have hi2 : i - 1 - (i1 - 1) = i - i1 := by omega
    rw [hi1, hi2]
  · -- Second term: drop j1 = j + 1 (since j + 1 - (j + 1) = 0)
    apply intRangeSum_congr; intro i1 _ _
    change natRangeSum (j + 1) (fun j1 => p.coeff i1 j1 * (((j + 1 - j1 : Nat) : Int) * q.coeff (i - 1 - i1) (j + 1 - j1))) +
      p.coeff i1 (j + 1) * (((j + 1 - (j + 1) : Nat) : Int) * q.coeff (i - 1 - i1) (j + 1 - (j + 1))) = _
    rw [Nat.sub_self, show ((0 : Nat) : Int) = 0 by rfl, Int.zero_mul, Int.mul_zero, Int.add_zero]
    apply natRangeSum_congr; intro j1 hj1
    have h1 : j + 1 - j1 = j - j1 + 1 := by omega
    have h2 : i - 1 - i1 = i - i1 - 1 := by omega
    rw [h1, h2]

private theorem aff1Deriv_comm (p : Aff1Poly) :
    Aff1PolyEq (aff1DerivE p) (aff1Add (aff1DerivH (aff1DerivE p)) (aff1Neg (aff1DerivE (aff1DerivH p)))) := by
  intro i j; simp only [aff1DerivH, aff1DerivE, aff1Add, aff1Neg]
  have h1 : ((j + 1 : Nat) : Int) * ((i - 1) * p.coeff (i - 1) (j + 1)) =
      (i - 1) * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)) := by ac_rfl
  rw [h1, Int.sub_mul, Int.one_mul]; omega

private def aff1ActData : LieActionOnAlg intCommRing aff1LieAlg aff1AlgData where
  act := fun u => Quot.lift (fun p => Quot.mk Aff1PolyEq (aff1Add (aff1Smul u.1 (aff1DerivH p)) (aff1Smul u.2 (aff1DerivE p))))
    (fun _ _ hp => Quot.sound (fun i j => by simp only [aff1Add, aff1Smul, aff1DerivH, aff1DerivE, hp i j, hp (i - 1) (j + 1)]))
  act_add_vec := fun u v x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; intro i j
    simp only [aff1LieAlg, aff1Add, aff1Smul, aff1DerivH, aff1DerivE, Int.add_mul]
    omega
  act_smul_vec := fun r u x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; intro i j
    simp only [aff1LieAlg, aff1Add, aff1Smul, aff1DerivH, aff1DerivE]
    rw [Int.mul_add r]; congr 1 <;> ac_rfl
  act_add_alg := fun u x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; intro i j
    simp only [aff1Add, aff1Smul, aff1DerivH, aff1DerivE, Int.mul_add]
    omega
  act_smul_alg := fun u r x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; intro i j
    simp only [aff1Add, aff1Smul, aff1DerivH, aff1DerivE]
    rw [Int.mul_add r]; congr 1 <;> ac_rfl
  leibniz := fun u x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    apply Quot.sound; intro i j
    have hH := aff1DerivH_leibniz p q i j
    have hE := aff1DerivE_leibniz p q i j
    have hsmul_mul1 : ∀ (c : Int) (a b : Aff1Poly),
        (aff1Mul (aff1Smul c a) b).coeff i j = c * (aff1Mul a b).coeff i j := fun c a b => by
      simp only [aff1Mul, aff1Smul]
      rw [← intRangeSum_mul_left]; apply intRangeSum_congr; intro i1 _ _
      rw [← natRangeSum_mul_left]; apply natRangeSum_congr; intro j1 _
      exact Int.mul_assoc _ _ _
    have hsmul_mul2 : ∀ (c : Int) (a b : Aff1Poly),
        (aff1Mul a (aff1Smul c b)).coeff i j = c * (aff1Mul a b).coeff i j := fun c a b => by
      simp only [aff1Mul, aff1Smul]
      rw [← intRangeSum_mul_left]; apply intRangeSum_congr; intro i1 _ _
      rw [← natRangeSum_mul_left]; apply natRangeSum_congr; intro j1 _
      ac_rfl
    have hadd_mul1 : ∀ (a1 a2 b : Aff1Poly),
        (aff1Mul (aff1Add a1 a2) b).coeff i j = (aff1Mul a1 b).coeff i j + (aff1Mul a2 b).coeff i j := fun a1 a2 b => by
      have h1 : (aff1Mul (aff1Add a1 a2) b).coeff i j = (aff1Mul b (aff1Add a1 a2)).coeff i j := aff1Mul_comm_coeff _ _ i j
      have h2 : (aff1Mul a1 b).coeff i j = (aff1Mul b a1).coeff i j := aff1Mul_comm_coeff _ _ i j
      have h3 : (aff1Mul a2 b).coeff i j = (aff1Mul b a2).coeff i j := aff1Mul_comm_coeff _ _ i j
      rw [h1, h2, h3]; simp only [aff1Mul, aff1Add]
      rw [← intRangeSum_add]; apply intRangeSum_congr; intro i1 _ _
      rw [← natRangeSum_add]; apply natRangeSum_congr; intro j1 _
      exact Int.mul_add _ _ _
    have hadd_mul2 : ∀ (a b1 b2 : Aff1Poly),
        (aff1Mul a (aff1Add b1 b2)).coeff i j = (aff1Mul a b1).coeff i j + (aff1Mul a b2).coeff i j := fun a b1 b2 => by
      simp only [aff1Mul, aff1Add]
      rw [← intRangeSum_add]; apply intRangeSum_congr; intro i1 _ _
      rw [← natRangeSum_add]; apply natRangeSum_congr; intro j1 _
      exact Int.mul_add _ _ _
    change u.1 * (aff1DerivH (aff1Mul p q)).coeff i j + u.2 * (aff1DerivE (aff1Mul p q)).coeff i j =
      (aff1Mul (aff1Add (aff1Smul u.1 (aff1DerivH p)) (aff1Smul u.2 (aff1DerivE p))) q).coeff i j +
      (aff1Mul p (aff1Add (aff1Smul u.1 (aff1DerivH q)) (aff1Smul u.2 (aff1DerivE q)))).coeff i j
    rw [hH, hE, hadd_mul1, hadd_mul2, hsmul_mul1, hsmul_mul1, hsmul_mul2, hsmul_mul2]
    simp only [aff1Add, Int.mul_add]; omega
  act_bracket := fun u v x => by
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; intro i j
    have hc := aff1Deriv_comm p i j
    simp only [aff1LieAlg, aff1Add, aff1Neg, aff1Smul, aff1DerivH, aff1DerivE] at hc ⊢
    -- Both sides expand to (u.1 v.2 - u.2 v.1) * E(p)(i, j)
    have h1 : u.1 * (i * (v.1 * (i * p.coeff i j) + v.2 * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)))) +
        u.2 * (((j + 1 : Nat) : Int) * (v.1 * ((i - 1) * p.coeff (i - 1) (j + 1)) +
          v.2 * (((j + 2 : Nat) : Int) * p.coeff (i - 1 - 1) (j + 2)))) +
        -(v.1 * (i * (u.1 * (i * p.coeff i j) + u.2 * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)))) +
        v.2 * (((j + 1 : Nat) : Int) * (u.1 * ((i - 1) * p.coeff (i - 1) (j + 1)) +
          u.2 * (((j + 2 : Nat) : Int) * p.coeff (i - 1 - 1) (j + 2))))) =
        (u.1 * v.2 - u.2 * v.1) * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)) := by
      simp only [Int.mul_add]
      rw [Int.sub_mul (u.1 * v.2) (u.2 * v.1)]
      have t1 : u.1 * (i * (v.1 * (i * p.coeff i j))) = v.1 * (i * (u.1 * (i * p.coeff i j))) := by ac_rfl
      have t2 : u.2 * (((j + 1 : Nat) : Int) * (v.2 * (((j + 2 : Nat) : Int) * p.coeff (i - 1 - 1) (j + 2)))) =
          v.2 * (((j + 1 : Nat) : Int) * (u.2 * (((j + 2 : Nat) : Int) * p.coeff (i - 1 - 1) (j + 2)))) := by ac_rfl
      have t3 : u.1 * (i * (v.2 * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)))) =
          (u.1 * v.2) * (i * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) := by ac_rfl
      have t4 : v.2 * (((j + 1 : Nat) : Int) * (u.1 * ((i - 1) * p.coeff (i - 1) (j + 1)))) =
          (u.1 * v.2) * ((i - 1) * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) := by ac_rfl
      have t5 : v.1 * (i * (u.2 * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)))) =
          (u.2 * v.1) * (i * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) := by ac_rfl
      have t6 : u.2 * (((j + 1 : Nat) : Int) * (v.1 * ((i - 1) * p.coeff (i - 1) (j + 1)))) =
          (u.2 * v.1) * ((i - 1) * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) := by ac_rfl
      have hsub1 : (u.1 * v.2) * (i * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) -
          (u.1 * v.2) * ((i - 1) * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) =
          (u.1 * v.2) * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)) := by
        rw [← Int.mul_sub, ← Int.sub_mul]; simp only [show i - (i - 1) = 1 by omega, Int.one_mul]
      have hsub2 : (u.2 * v.1) * (i * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) -
          (u.2 * v.1) * ((i - 1) * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1))) =
          (u.2 * v.1) * (((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1)) := by
        rw [← Int.mul_sub, ← Int.sub_mul]; simp only [show i - (i - 1) = 1 by omega, Int.one_mul]
      rw [t1, t2, t3, t4, t5, t6]
      omega
    rw [Int.zero_mul, Int.zero_add]
    exact h1.symm

private theorem aff1PolyEq_of_quot_eq {p q : Aff1Poly}
    (h : Quot.mk Aff1PolyEq p = Quot.mk Aff1PolyEq q) : Aff1PolyEq p q := by
  intro i j
  have heval : (Quot.lift (fun r : Aff1Poly => r.coeff i j) (fun _ _ hr => hr i j) (Quot.mk Aff1PolyEq p)) =
      (Quot.lift (fun r : Aff1Poly => r.coeff i j) (fun _ _ hr => hr i j) (Quot.mk Aff1PolyEq q)) :=
    congrArg _ h
  exact heval

private def ceRelDeRham {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) : RelDeRhamComplex act where
  Form := AltForm R g A
  zero := fun p =>
    { toFun := fun _ => A.zero
      map_add := fun _ _ _ _ => (A.zero_add A.zero).symm
      map_smul := fun _ _ r _ => (alg_smul_zero A r).symm
      map_alt := fun _ _ _ _ _ => rfl }
  add := fun ω1 ω2 =>
    { toFun := fun v => A.add (ω1.toFun v) (ω2.toFun v)
      map_add := fun v i x y => by rw [ω1.map_add, ω2.map_add]; ac_rfl
      map_smul := fun v i r x => by rw [ω1.map_smul, ω2.map_smul, A.smul_add]
      map_alt := fun v i j hij hv => by rw [ω1.map_alt v i j hij hv, ω2.map_alt v i j hij hv, A.zero_add] }
  neg := fun ω =>
    { toFun := fun v => A.neg (ω.toFun v)
      map_add := fun v i x y => by rw [ω.map_add, alg_neg_add]
      map_smul := fun v i r x => by rw [ω.map_smul, alg_smul_neg]
      map_alt := fun v i j hij hv => by rw [ω.map_alt v i j hij hv, alg_neg_zero] }
  smulR := fun r ω =>
    { toFun := fun v => A.smul r (ω.toFun v)
      map_add := fun v i x y => by rw [ω.map_add, A.smul_add]
      map_smul := fun v i s x => by rw [ω.map_smul, ← A.mul_smul, R.mul_comm r s, A.mul_smul]
      map_alt := fun v i j hij hv => by rw [ω.map_alt v i j hij hv, alg_smul_zero] }
  eval0 := fun ω => ω.toFun (fun k => Fin.elim0 k)
  of0 := fun a =>
    { toFun := fun _ => a
      map_add := fun _ i _ _ => Fin.elim0 i
      map_smul := fun _ i _ _ => Fin.elim0 i
      map_alt := fun _ i _ _ _ => Fin.elim0 i }
  eval0_of0 := fun _ => rfl
  of0_eval0 := fun ω => altForm_ext (fun v => by dsimp only; congr 1; funext k; exact Fin.elim0 k)
  eval0_zero := rfl
  eval0_add := fun _ _ => rfl
  eval0_neg := fun _ => rfl
  eval0_smul := fun _ _ => rfl
  dR := fun ω => ceDiff act ω
  dR_zero := fun {p} => altForm_ext (fun v => by rw [ceDiff_toFun]; exact ceDiffFun_zero_form act _ (fun _ => rfl) v)
  dR_add := fun ω1 ω2 => altForm_ext (fun v => by
    rw [ceDiff_toFun]; exact (ceDiffFun_add_form act ω1 ω2 _ (fun _ => rfl) v).trans (by dsimp only; rw [ceDiff_toFun, ceDiff_toFun]))
  dR_neg := fun ω => altForm_ext (fun v => by
    rw [ceDiff_toFun]; exact (ceDiffFun_neg_form act ω _ (fun _ => rfl) v).trans (by dsimp only; rw [ceDiff_toFun]))
  dR_dR := fun ω => altForm_ext (fun v => by rw [ceDiff_toFun]; exact ceDiff_ceDiff act ω v)
  iota := fun x ω => ceIota x ω
  iota_add_vec := fun x y ω => altForm_ext (fun v => by
    simp only [ceIota]
    rw [← updateFin_zero_consFin x (g.add x y) v, ω.map_add, updateFin_zero_consFin, updateFin_zero_consFin])
  iota_smul_vec := fun r x ω => altForm_ext (fun v => by
    simp only [ceIota]
    rw [← updateFin_zero_consFin x (g.smul r x) v, ω.map_smul, updateFin_zero_consFin])
  iota_add_form := fun _ _ _ => altForm_ext (fun _ => rfl)
  iota_neg_form := fun _ _ => altForm_ext (fun _ => rfl)
  iota_zero_form := fun _ => altForm_ext (fun _ => rfl)
  iota_self := fun x ω => altForm_ext (fun v => ceIota_zero x ω v)
  iota_skew := fun x y ω => altForm_ext (fun v => by
    simp only [ceIota]
    have h := altForm_skew ω (consFin y (consFin x v)) (i := ⟨0, Nat.zero_lt_succ _⟩) (j := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (by intro h; cases h) x y
    have hl : updateFin (updateFin (consFin y (consFin x v)) ⟨0, Nat.zero_lt_succ _⟩ y) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ x =
        consFin y (consFin x v) := by
      funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => rfl
    have hr : updateFin (updateFin (consFin y (consFin x v)) ⟨0, Nat.zero_lt_succ _⟩ x) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ y =
        consFin x (consFin y v) := by
      funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => rfl
    rw [hl, hr] at h; exact h)
  lieDeriv := fun x ω => ceLieDeriv act x ω
  lieDeriv_0 := fun x ω => by simp only [ceLieDeriv, ceLieDerivFun, finSumAlg, alg_neg_zero, alg_add_zero]
  cartan_0 := fun x ω => altForm_ext (fun v => by
    simp only [ceIota, ceDiff_toFun, ceDiffFun, ceLieDeriv, ceLieDerivFun, finSumAlg, alg_neg_zero, alg_add_zero]
    congr 2)
  cartan_succ := fun x ω => altForm_ext (fun v => by
    simp only [ceIota, ceDiff_toFun, ceDiffFun, ceLieDeriv, tailFin_consFin, consFin])
  lieDeriv_iota := fun x y ω => altForm_ext (fun v => ceLieDeriv_iota act x y ω v)

private theorem dRToCEFun_ceRelDeRham {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}
    (act : LieActionOnAlg R g A) :
    ∀ {p : Nat} (ω : (ceRelDeRham act).Form p) (v : Fin p → g.Carrier),
      dRToCEFun (ceRelDeRham act) ω v = ω.toFun v
  | 0, ω, v => by simp only [dRToCEFun, ceRelDeRham]; congr 1; funext k; exact Fin.elim0 k
  | p + 1, ω, v => by
    change dRToCEFun (ceRelDeRham act) (ceIota (v ⟨0, Nat.zero_lt_succ p⟩) ω) (tailFin v) = ω.toFun v
    rw [dRToCEFun_ceRelDeRham act (ceIota (v ⟨0, Nat.zero_lt_succ p⟩) ω) (tailFin v)]
    simp only [ceIota, consFin_tailFin]

private theorem part4 :
    aff1LieAlg.bracket (1, 0) (0, 1) = (0, 1) ∧
    ∃ (aff1Alg : CommAlgData intCommRing)
      (aff1Act : LieActionOnAlg intCommRing aff1LieAlg aff1Alg)
      (aff1DR : RelDeRhamComplex aff1Act),
      ∃ (hCarr : aff1Alg.Carrier = Aff1Ring),
        (∀ (p : Aff1Poly),
          cast hCarr (aff1Act.act (1, 0) (cast hCarr.symm (Quot.mk Aff1PolyEq p))) =
            Quot.mk Aff1PolyEq (aff1DerivH p)) ∧
        (∀ (p : Aff1Poly),
          cast hCarr (aff1Act.act (0, 1) (cast hCarr.symm (Quot.mk Aff1PolyEq p))) =
            Quot.mk Aff1PolyEq (aff1DerivE p)) ∧
        (∀ (p : Aff1Poly),
          IsLieInvariant aff1Act (cast hCarr.symm (Quot.mk Aff1PolyEq p)) ↔
          ∀ (i : Int) (j : Nat), (i ≠ 0 ∨ j ≠ 0) → p.coeff i j = 0) ∧
        (∀ p : Nat,
          (∀ ω1 ω2 : aff1DR.Form p,
            (∀ v : Fin p → aff1LieAlg.Carrier, dRToCEFun aff1DR ω1 v = dRToCEFun aff1DR ω2 v) →
            ω1 = ω2) ∧
          (∀ α : AltForm intCommRing aff1LieAlg aff1Alg p,
            ∃ ω : aff1DR.Form p,
              ∀ v : Fin p → aff1LieAlg.Carrier, dRToCEFun aff1DR ω v = α.toFun v)) ∧
        (∃ (ω : aff1DR.Form 1),
          IsDRCocycle aff1DR ω ∧
          ∀ (f : aff1DR.Form 0), aff1DR.dR f ≠ ω) := by
  refine ⟨rfl, aff1AlgData, aff1ActData, ceRelDeRham aff1ActData, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; apply Quot.sound; intro i j
    simp only [aff1Add, aff1Smul, aff1DerivH, aff1DerivE, Int.one_mul, Int.zero_mul, Int.add_zero]
  · intro p; apply Quot.sound; intro i j
    simp only [aff1Add, aff1Smul, aff1DerivH, aff1DerivE, Int.one_mul, Int.zero_mul, Int.zero_add]
  · intro p
    constructor
    · intro hinv i j hij
      have hH := aff1PolyEq_of_quot_eq (hinv (1, 0)) i j
      simp only [aff1Add, aff1Smul, aff1DerivH, aff1DerivE, aff1Zero, Int.one_mul, Int.zero_mul, Int.add_zero] at hH
      have hE := aff1PolyEq_of_quot_eq (hinv (0, 1)) (i + 1) (j - 1)
      simp only [aff1Add, aff1Smul, aff1DerivH, aff1DerivE, aff1Zero, Int.one_mul, Int.zero_mul, Int.zero_add] at hE
      rcases hij with hi | hj
      · have h0 : i = 0 ∨ p.coeff i j = 0 := Int.mul_eq_zero.mp hH
        rcases h0 with rfl | hc
        · exact absurd rfl hi
        · exact hc
      · have hj1 : j - 1 + 1 = j := by omega
        have hi1 : i + 1 - 1 = i := by omega
        rw [hj1, hi1] at hE
        have h0 : (j : Int) = 0 ∨ p.coeff i j = 0 := Int.mul_eq_zero.mp hE
        rcases h0 with h0 | hc
        · exact absurd (by omega) hj
        · exact hc
    · intro hcoeff u
      apply Quot.sound; intro i j
      simp only [aff1Add, aff1Smul, aff1DerivH, aff1DerivE, aff1Zero]
      have h1 : i * p.coeff i j = 0 := by
        by_cases hi : i = 0
        · rw [hi, Int.zero_mul]
        · rw [hcoeff i j (Or.inl hi), Int.mul_zero]
      have h2 : ((j + 1 : Nat) : Int) * p.coeff (i - 1) (j + 1) = 0 := by
        rw [hcoeff (i - 1) (j + 1) (Or.inr (by omega)), Int.mul_zero]
      rw [h1, h2, Int.mul_zero, Int.mul_zero, Int.add_zero]
  · intro p
    refine ⟨fun ω1 ω2 h => altForm_ext (fun v => by
      have hv := h v
      rw [dRToCEFun_ceRelDeRham, dRToCEFun_ceRelDeRham] at hv
      exact hv), fun α => ⟨α, fun v => dRToCEFun_ceRelDeRham aff1ActData α v⟩⟩
  · -- Nontrivial H^1 witness: ω(u) = u.1 • 1 (= dx/x)
    let ω : (ceRelDeRham aff1ActData).Form 1 :=
      { toFun := fun v => aff1AlgData.smul (v ⟨0, Nat.zero_lt_succ 0⟩).1 aff1AlgData.one
        map_add := fun v i x y => by
          cases i with | mk iv hiv => cases iv with
          | zero => simp only [updateFin_eq, aff1LieAlg]; exact aff1AlgData.add_smul x.1 y.1 aff1AlgData.one
          | succ _ => omega
        map_smul := fun v i r x => by
          cases i with | mk iv hiv => cases iv with
          | zero => simp only [updateFin_eq, aff1LieAlg]; exact aff1AlgData.mul_smul r x.1 aff1AlgData.one
          | succ _ => omega
        map_alt := fun _ i j hij _ => by
          cases i with | mk iv hiv => cases j with | mk jv hjv =>
          exact absurd (Fin.ext (by omega)) hij }
    refine ⟨ω, ?_, ?_⟩
    · -- IsDRCocycle: d(ω) = 0
      apply altForm_ext; intro v
      let x := v ⟨0, Nat.zero_lt_succ 1⟩
      let y := v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      have hv : v = consFin x (fun _ => y) := funext (fun k => by
        cases k with | mk kv hkv => cases kv with
        | zero => rfl
        | succ m => cases m with | zero => rfl | succ _ => omega)
      rw [hv]
      change (ceDiff aff1ActData ω).toFun (consFin x (fun _ => y)) = aff1AlgData.zero
      rw [ceDiff_toFun]
      simp only [ceDiffFun, ceLieDerivFun, ceIota, finSumAlg, alg_add_zero, tailFin_consFin, consFin]
      have hone_zero : ∀ u : aff1LieAlg.Carrier, aff1ActData.act u aff1AlgData.one = aff1AlgData.zero := by
        intro u
        apply Quot.sound; intro i j
        simp only [aff1Add, aff1Smul, aff1DerivH, aff1DerivE, aff1One, aff1Zero]
        have ha : i * (if i = 0 ∧ j = 0 then (1 : Int) else 0) = 0 := by
          by_cases h : i = 0 ∧ j = 0
          · rw [h.1, Int.zero_mul]
          · rw [if_neg h, Int.mul_zero]
        have hb : ((j + 1 : Nat) : Int) * (if i - 1 = 0 ∧ j + 1 = 0 then (1 : Int) else 0) = 0 := by
          rw [if_neg (by omega), Int.mul_zero]
        rw [ha, hb, Int.mul_zero, Int.mul_zero, Int.add_zero]
      have hact1 : aff1ActData.act x (aff1AlgData.smul y.1 aff1AlgData.one) = aff1AlgData.zero :=
        (aff1ActData.act_smul_alg x y.1 aff1AlgData.one).trans (by rw [hone_zero x]; exact alg_smul_zero aff1AlgData _)
      have hact2 : aff1ActData.act y (aff1AlgData.smul x.1 aff1AlgData.one) = aff1AlgData.zero :=
        (aff1ActData.act_smul_alg y x.1 aff1AlgData.one).trans (by rw [hone_zero y]; exact alg_smul_zero aff1AlgData _)
      have hbr : aff1AlgData.smul (aff1LieAlg.bracket x y).1 aff1AlgData.one = aff1AlgData.zero :=
        alg_zero_smul aff1AlgData aff1AlgData.one
      simp only [ω, updateFin_eq, consFin]
      rw [hact1, hact2, hbr, alg_neg_zero, alg_add_zero, alg_add_zero]
    · -- Not exact: ∀ f, d f ≠ ω
      intro f hf
      have hH := congrArg (fun (α : AltForm intCommRing aff1LieAlg aff1AlgData 1) => α.toFun (fun _ => (1, 0))) hf
      change (ceDiff aff1ActData f).toFun (fun _ => (1, 0)) = aff1AlgData.smul (1 : Int) aff1AlgData.one at hH
      have hd := ceDiff_toFun aff1ActData f (fun _ => (1, 0))
      have h1 : aff1AlgData.smul (1 : Int) aff1AlgData.one = aff1AlgData.one := aff1AlgData.one_smul aff1AlgData.one
      rw [hd, h1] at hH
      simp only [ceDiffFun] at hH
      have hf0 : ∃ p : Aff1Poly, f.toFun (tailFin (fun (_ : Fin 1) => ((1, 0) : aff1LieAlg.Carrier))) = Quot.mk Aff1PolyEq p := by
        induction hq : f.toFun (tailFin (fun (_ : Fin 1) => ((1, 0) : aff1LieAlg.Carrier))) using Quot.ind with
        | _ p => exact ⟨p, rfl⟩
      obtain ⟨p, hp⟩ := hf0
      rw [hp] at hH
      have hc := aff1PolyEq_of_quot_eq hH 0 0
      simp only [aff1Add, aff1Smul, aff1DerivH, aff1DerivE, aff1One, Int.zero_mul, Int.one_mul, Int.add_zero, and_self, if_true] at hc
      omega

end OMA.S_mo_464585.Proof

theorem OMA.solution : type_of% @OMA.S_mo_464585.main :=
  ⟨OMA.S_mo_464585.Proof.part1,
   OMA.S_mo_464585.Proof.part2,
   OMA.S_mo_464585.Proof.part3,
   OMA.S_mo_464585.Proof.part4⟩
