import OMAStatements.S_mo_315024

open OMA.S_mo_315024

namespace OMA.P_mo_315024

private theorem block_mul {R : Type} [Ring R] (A B : FormMatrix) (a b : R) :
    block A a * block B b = block (A * B) (a * b) := by
  ext r s
  simp only [Matrix.mul_apply, block, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro t _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem block_add_left {R : Type} [Ring R] (A B : FormMatrix) (a : R) :
    block (A + B) a = block A a + block B a := by
  ext r s
  exact add_smul (A r s) (B r s) a

private theorem block_add_right {R : Type} [Ring R] (A : FormMatrix) (a b : R) :
    block A (a + b) = block A a + block A b := by
  ext r s
  exact smul_add (A r s) a b

private theorem block_sub_right {R : Type} [Ring R] (A : FormMatrix) (a b : R) :
    block A (a - b) = block A a - block A b := by
  ext r s
  exact smul_sub (A r s) a b

private theorem block_neg_left {R : Type} [Ring R] (A : FormMatrix) (a : R) :
    block (-A) a = -block A a := by
  ext r s
  exact neg_smul (A r s) a

private theorem block_zero_left {R : Type} [Ring R] (a : R) :
    block 0 a = 0 := by
  ext r s
  exact zero_smul ℤ a

-- All the primitive form matrices send a wedge to a signed wedge or to zero.
private structure SignedWedge where
  target : Fin 8 → Fin 8
  sign : Fin 8 → ℤ

private def SignedWedge.matrix (A : SignedWedge) : FormMatrix :=
  fun r s => if r = A.target s then A.sign s else 0

private def SignedWedge.comp (A B : SignedWedge) : SignedWedge :=
  ⟨fun s => A.target (B.target s), fun s => A.sign (B.target s) * B.sign s⟩

private theorem signed_comp (A B : SignedWedge) :
    (A.comp B).matrix = A.matrix * B.matrix := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single (B.target s)]
  · by_cases h : r = A.target (B.target s) <;> simp [SignedWedge.matrix, SignedWedge.comp, h]
  · intro t _ ht
    simp [SignedWedge.matrix, ht]
  · simp

private def wedgeAction (i : Fin 3) : SignedWedge :=
  ⟨fun s => Fin.ofNat 8 (s.val + 2 ^ i.val),
    fun s => if s.val.testBit i.val then 0 else insertionSign i s⟩

private def contractAction (i : Fin 3) : SignedWedge :=
  ⟨fun s => Fin.ofNat 8 (s.val - 2 ^ i.val),
    fun s => if s.val.testBit i.val then insertionSign i s else 0⟩

private def hodgeAction : SignedWedge :=
  ⟨fun s => Fin.ofNat 8 (7 - s.val), hodgeSign⟩

private def parityAction : SignedWedge := ⟨id, fun s => (-1) ^ degree s⟩

private def middleAction : SignedWedge :=
  ⟨id, fun s => if degree s = 1 ∨ degree s = 2 then 1 else -1⟩

private theorem wedgeAction_matrix (i : Fin 3) : (wedgeAction i).matrix = wedge i := by
  have h : ∀ (i : Fin 3) (r s : Fin 8), (wedgeAction i).matrix r s = wedge i r s := by
    refine @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) ?_
    rfl
  exact Matrix.ext (h i)

private theorem contractAction_matrix (i : Fin 3) : (contractAction i).matrix = contract i := by
  have h : ∀ (i : Fin 3) (r s : Fin 8), (contractAction i).matrix r s = contract i r s := by
    refine @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) ?_
    rfl
  exact Matrix.ext (h i)

private theorem hodgeAction_matrix : hodgeAction.matrix = hodge := by
  have h : ∀ (r s : Fin 8), hodgeAction.matrix r s = hodge r s := by
    refine @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) ?_
    rfl
  exact Matrix.ext h

private theorem parityAction_matrix : parityAction.matrix = parity := by
  have h : ∀ (r s : Fin 8), parityAction.matrix r s = parity r s := by
    refine @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) ?_
    rfl
  exact Matrix.ext h

private theorem middleAction_matrix : middleAction.matrix = middleSign := by
  have h : ∀ (r s : Fin 8), middleAction.matrix r s = middleSign r s := by
    refine @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) ?_
    rfl
  exact Matrix.ext h

private theorem hodge_wedge (i : Fin 3) : hodge * wedge i * hodge = parity * contract i := by
  have h : ∀ (i : Fin 3) (r s : Fin 8),
      (hodge * wedge i * hodge) r s = (parity * contract i) r s := by
    simp only [← hodgeAction_matrix, ← wedgeAction_matrix, ← parityAction_matrix,
      ← contractAction_matrix, ← signed_comp]
    refine @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) ?_
    rfl
  exact Matrix.ext (h i)

private theorem hodge_contract (i : Fin 3) : hodge * contract i * hodge = wedge i * parity := by
  have h : ∀ (i : Fin 3) (r s : Fin 8),
      (hodge * contract i * hodge) r s = (wedge i * parity) r s := by
    simp only [← hodgeAction_matrix, ← wedgeAction_matrix, ← parityAction_matrix,
      ← contractAction_matrix, ← signed_comp]
    refine @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) ?_
    rfl
  exact Matrix.ext (h i)

private theorem hodge_degree (i : Fin 3) (r s : Fin 8) :
    (hodge * wedge i * hodge) r s =
      (-1 : ℤ) ^ (degree s - 1) * contract i r s := by
  have h : ∀ (i : Fin 3) (r s : Fin 8),
      (hodge * wedge i * hodge) r s =
        (-1 : ℤ) ^ (degree s - 1) * contract i r s := by
    simp only [hodge_wedge, ← parityAction_matrix, ← contractAction_matrix, ← signed_comp]
    refine @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) ?_
    rfl
  exact h i r s

private theorem coordinate {R : Type} [Ring R] (d b : Fin 3 → R) :
    exteriorD d + exteriorD b = exteriorD (fun i => d i + b i) := by
  simp only [exteriorD, block_add_right, Finset.sum_add_distrib]

private theorem conjugate_exteriorD {R : Type} [Ring R] (d : Fin 3 → R) :
    block hodge (1 : R) * exteriorD d * block hodge 1 =
      ∑ i, block (parity * contract i) (d i) := by
  simp only [exteriorD, Finset.mul_sum, Finset.sum_mul, block_mul, one_mul, mul_one, hodge_wedge]

private theorem wedge_pair (i j : Fin 3) :
    wedge i * hodge * middleSign * hodge * wedge j * middleSign =
      -(wedge i * wedge j * parity) := by
  have h : ∀ (i j : Fin 3) (r s : Fin 8),
      (wedge i * hodge * middleSign * hodge * wedge j * middleSign) r s =
        (-(wedge i * wedge j * parity)) r s := by
    simp only [← hodgeAction_matrix, ← wedgeAction_matrix, ← middleAction_matrix,
      ← parityAction_matrix, ← signed_comp]
    refine @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) ?_
    rfl
  exact Matrix.ext (h i j)

private theorem contract_pair (i j : Fin 3) :
    hodge * wedge i * middleSign * wedge j * hodge * middleSign =
      -(contract i * contract j * parity) := by
  have h : ∀ (i j : Fin 3) (r s : Fin 8),
      (hodge * wedge i * middleSign * wedge j * hodge * middleSign) r s =
        (-(contract i * contract j * parity)) r s := by
    simp only [← hodgeAction_matrix, ← wedgeAction_matrix, ← middleAction_matrix,
      ← contractAction_matrix, ← parityAction_matrix, ← signed_comp]
    refine @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) ?_
    rfl
  exact Matrix.ext (h i j)

private def chooseAction (lower : Bool) (i : Fin 3) : SignedWedge :=
  if lower then contractAction i else wedgeAction i

private theorem chooseAction_matrix (lower : Bool) (i : Fin 3) :
    (chooseAction lower i).matrix = (if lower then contract else wedge) i := by
  cases lower
  · exact wedgeAction_matrix i
  · exact contractAction_matrix i

private theorem square_and_swap (lower : Bool) :
    let op := if lower then contract else wedge
    (∀ i : Fin 3, op i * op i * parity = 0) ∧
    (∀ i j : Fin 3, op j * op i * parity = -(op i * op j * parity)) := by
  let op := fun lower : Bool => if lower then contract else wedge
  have diagonal : ∀ (b : Bool) (i : Fin 3) (r s : Fin 8),
      (op b i * op b i * parity) r s = 0 := by
    simp only [op, ← chooseAction_matrix, ← parityAction_matrix, ← signed_comp]
    refine @of_decide_eq_true _ (@Fintype.decidableForallFintype Bool _ (fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) inferInstance) ?_
    rfl
  have swap : ∀ (b : Bool) (i j : Fin 3) (r s : Fin 8),
      (op b j * op b i * parity) r s = (-(op b i * op b j * parity)) r s := by
    simp only [op, ← chooseAction_matrix, ← parityAction_matrix, ← signed_comp]
    refine @of_decide_eq_true _ (@Fintype.decidableForallFintype Bool _ (fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      @Nat.decidableForallFin _ _ fun _ =>
      Int.decEq _ _) inferInstance) ?_
    rfl
  exact ⟨fun i => Matrix.ext (diagonal lower i), fun i j => Matrix.ext (swap lower i j)⟩

-- Pair the two orders of the derivatives to form their commutator.
private theorem sum_pairs {R : Type} [Ring R] (lower : Bool) (d : Fin 3 → R) :
    let op := if lower then contract else wedge
    (∑ i, ∑ j, block (-(op i * op j * parity)) (d i * d j)) = -curvature op d := by
  dsimp only
  let op := if lower then contract else wedge
  obtain ⟨hdiag, hswap⟩ := square_and_swap lower
  change (∀ i, op i * op i * parity = 0) at hdiag
  have h10 : op 1 * op 0 * parity = -(op 0 * op 1 * parity) := hswap 0 1
  have h20 : op 2 * op 0 * parity = -(op 0 * op 2 * parity) := hswap 0 2
  have h21 : op 2 * op 1 * parity = -(op 1 * op 2 * parity) := hswap 1 2
  change (∑ i, ∑ j, block (-(op i * op j * parity)) (d i * d j)) = -curvature op d
  simp only [Fin.sum_univ_three, hdiag, h10, h20, h21, neg_zero, neg_neg, block_zero_left,
    block_neg_left, curvature, OMA.S_mo_315024.commutator, block_sub_right]
  abel

set_option maxHeartbeats 1000000 in
private theorem wedge_curvature {R : Type} [Ring R] (d : Fin 3 → R) :
    exteriorD d * block hodge 1 * block middleSign 1 * block hodge 1 *
      exteriorD d * block middleSign 1 = -curvature wedge d := by
  calc
    _ = ∑ i, ∑ j, block (-(wedge i * wedge j * parity)) (d i * d j) := by
      simp only [exteriorD, Finset.sum_mul, Finset.mul_sum, block_mul, mul_one, wedge_pair]
      exact Finset.sum_comm
    _ = _ := sum_pairs false d

set_option maxHeartbeats 1000000 in
private theorem contract_curvature {R : Type} [Ring R] (d : Fin 3 → R) :
    block hodge 1 * exteriorD d * block middleSign 1 * exteriorD d *
      block hodge 1 * block middleSign 1 = -curvature contract d := by
  calc
    _ = ∑ i, ∑ j, block (-(contract i * contract j * parity)) (d i * d j) := by
      simp only [exteriorD, Finset.sum_mul, Finset.mul_sum, block_mul, one_mul, mul_one,
        contract_pair]
      exact Finset.sum_comm
    _ = _ := sum_pairs true d

private def traceWeight (w : Fin 8 → ℤ) (A : FormMatrix) : ℤ := ∑ s, w s * A s s

private theorem weightedTrace_block {K : Type} [CommRing K] {n : ℕ} (w : Fin 8 → ℤ) (A : FormMatrix)
    (a : Matrix (Fin n) (Fin n) K) :
    weightedTrace w (block A a) = traceWeight w A • Matrix.trace a := by
  simp only [weightedTrace, block, Matrix.trace_smul, smul_smul, traceWeight, Finset.sum_smul]

private theorem traceWeight_add (w : Fin 8 → ℤ) (A B : FormMatrix) :
    traceWeight w (A + B) = traceWeight w A + traceWeight w B := by
  simp only [traceWeight, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private def leftTraceMatrix (i j k : Fin 3) : FormMatrix :=
  hodge * wedge i * middleSign * xTerm j k

private def rightTraceMatrix (i j k : Fin 3) : FormMatrix :=
  wedge i * hodge * middleSign * xTerm j k

private theorem trace_values :
    ∀ i j k : Fin 3,
      traceWeight oddWeight (rightTraceMatrix i j k) =
        traceWeight evenWeight (leftTraceMatrix i j k) ∧
      traceWeight oddWeight ((hodge * wedge i + wedge i * hodge) * middleSign * xTerm j k) =
        traceWeight (fun _ => 1) (leftTraceMatrix i j k) ∧
      traceWeight (fun _ => 1) (leftTraceMatrix i j k) = 2 * epsilon i j k := by
  simp only [leftTraceMatrix, rightTraceMatrix, xTerm, add_mul, mul_add,
    traceWeight_add, ← hodgeAction_matrix, ← wedgeAction_matrix, ← contractAction_matrix,
    ← middleAction_matrix, ← parityAction_matrix, ← signed_comp]
  decide

private theorem trace_terms (K : Type) [CommRing K] (n : ℕ) (i j k : Fin 3)
    (a b : Matrix (Fin n) (Fin n) K) :
    let S := block hodge (1 : Matrix (Fin n) (Fin n) K)
    let J := block middleSign (1 : Matrix (Fin n) (Fin n) K)
    let V := block (wedge i) a
    let X := block (xTerm j k) b
    weightedTrace oddWeight (V * S * J * X) =
      weightedTrace evenWeight (S * V * J * X) ∧
    weightedTrace oddWeight ((S * V + V * S) * J * X) =
      weightedTrace (fun _ => 1) (S * V * J * X) ∧
    weightedTrace (fun _ => 1) (S * V * J * X) =
      (2 * epsilon i j k) • Matrix.trace (a * b) := by
  obtain ⟨heven, hfull, hvalue⟩ := trace_values i j k
  simp only [block_mul, one_mul, mul_one, ← block_add_left, weightedTrace_block]
  exact ⟨congrArg (fun z : ℤ => z • Matrix.trace (a * b)) heven,
    congrArg (fun z : ℤ => z • Matrix.trace (a * b)) hfull,
    congrArg (fun z : ℤ => z • Matrix.trace (a * b)) hvalue⟩

theorem prove_main : type_of% @OMA.S_mo_315024.main := by
  refine ⟨fun i => ⟨hodge_wedge i, hodge_contract i, hodge_degree i⟩, ?_, ?_, trace_terms, ?_⟩
  · intro R _ d b
    refine ⟨coordinate d b, ?_⟩
    rw [coordinate]
    exact conjugate_exteriorD _
  · intro R _ d
    exact ⟨wedge_curvature d, contract_curvature d⟩
  · intro K L _ _ _ n e a b
    unfold adjointMatrix
    rw [LinearMap.trace_eq_matrix_trace K e, ← LinearMap.toMatrix_mul]
    rfl

end OMA.P_mo_315024

theorem OMA.solution : type_of% @OMA.S_mo_315024.main := OMA.P_mo_315024.prove_main
