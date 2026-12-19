import OMAStatements.S_mo_464508

open OMA.S_mo_464508

/-! ## Section 1: Field, `finSum`, and Matrix Algebra Helpers -/

private theorem k_two_eq {K : Type} [Field K] : (2 : K) = 1 + 1 := by
  have h1 : (Nat.cast 1 : K) = 1 := by
    calc (Nat.cast 1 : K) = (Nat.cast 0 : K) + 1 := AddMonoidWithOne.natCast_succ 0
      _ = 0 + 1 := congrArg (· + 1) Nat.cast_zero
      _ = 1 := zero_add 1
  calc (2 : K) = (Nat.cast 1 : K) + 1 := AddMonoidWithOne.natCast_succ 1
    _ = 1 + 1 := congrArg (· + 1) h1

private theorem k_two_mul {K : Type} [Field K] (a : K) : (2 : K) * a = a + a := by
  rw [k_two_eq, add_mul, one_mul]

private theorem k_neg_add_dist {K : Type} [Field K] (a b : K) : -(a + b) = -a + -b := by
  rw [neg_add_rev, add_comm]

private theorem k_mul_inv {K : Type} [Field K] {a : K} (ha : a ≠ 0) : a * a⁻¹ = 1 :=
  Field.mul_inv_cancel a ha

private theorem k_inv_mul {K : Type} [Field K] {a : K} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, k_mul_inv ha]

private theorem k_one_ne_zero {K : Type} [Field K] : (1 : K) ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne K
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [h]
    _ = y := mul_one y

private theorem k_inv_one {K : Type} [Field K] : (1 : K)⁻¹ = 1 := by
  have h := k_mul_inv (k_one_ne_zero (K := K))
  rwa [one_mul] at h

private theorem k_sub_zero {K : Type} [Field K] (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private theorem k_sub_neg {K : Type} [Field K] (a b : K) : a - -b = a + b := by
  rw [sub_eq_add_neg, neg_neg]

private theorem k_natCast_add {K : Type} [Field K] (a b : Nat) :
    ((a + b : Nat) : K) = (a : K) + (b : K) := by
  induction b with
  | zero => simp [add_zero]
  | succ b ih =>
    have h1 : ((a + b + 1 : Nat) : K) = ((a + b : Nat) : K) + 1 := AddMonoidWithOne.natCast_succ (a + b)
    have h2 : ((b + 1 : Nat) : K) = (b : K) + 1 := AddMonoidWithOne.natCast_succ b
    rw [← Nat.add_assoc, h1, h2, ih, add_assoc]

private theorem k_natCast_mul {K : Type} [Field K] (a b : Nat) :
    ((a * b : Nat) : K) = (a : K) * (b : K) := by
  induction b with
  | zero => simp [mul_zero]
  | succ b ih =>
    have h2 : ((b + 1 : Nat) : K) = (b : K) + 1 := AddMonoidWithOne.natCast_succ b
    rw [Nat.mul_succ, k_natCast_add, ih, h2, mul_add, mul_one]

private theorem fin4_forall (P : Fin 4 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩)
    (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩) : ∀ i : Fin 4, P i := by
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

private theorem finSum_congr {m : Nat} {K : Type} [Field K] {f g : Fin m → K}
    (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_zero {m : Nat} {K : Type} [Field K] :
    finSum (fun _ : Fin m => (0 : K)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSum, ih, add_zero]

private theorem finSum_add {m : Nat} {K : Type} [Field K] (f g : Fin m → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => simp only [finSum, add_zero]
  | succ m ih =>
    simp only [finSum, ih]
    rw [add_assoc (finSum (fun i : Fin m => f ⟨i.val, _⟩)),
        add_assoc (finSum (fun i : Fin m => f ⟨i.val, _⟩)),
        ← add_assoc (finSum (fun i : Fin m => g ⟨i.val, _⟩)),
        add_comm (finSum (fun i : Fin m => g ⟨i.val, _⟩)),
        add_assoc, ← add_assoc (finSum (fun i : Fin m => f ⟨i.val, _⟩))]

private theorem finSum_neg {m : Nat} {K : Type} [Field K] (f : Fin m → K) :
    finSum (fun i => -f i) = -finSum f := by
  induction m with
  | zero => simp only [finSum, neg_zero]
  | succ m ih => simp only [finSum, ih, k_neg_add_dist]

private theorem finSum_mul_left {m : Nat} {K : Type} [Field K] (c : K) (f : Fin m → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction m with
  | zero => simp only [finSum, mul_zero]
  | succ m ih => simp only [finSum, ih, mul_add]

private theorem finSum_mul_right {m : Nat} {K : Type} [Field K] (f : Fin m → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction m with
  | zero => simp only [finSum, zero_mul]
  | succ m ih => simp only [finSum, ih, add_mul]

private theorem finSum_swap {m p : Nat} {K : Type} [Field K] (f : Fin m → Fin p → K) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← finSum_add]

private theorem finSum_single {m : Nat} {K : Type} [Field K] (i0 : Fin m) (f : Fin m → K)
    (h : ∀ i, i ≠ i0 → f i = 0) : finSum f = f i0 := by
  induction m with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    simp only [finSum]
    by_cases hlast : i0.val = m
    · have hi0 : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      rw [finSum_congr (g := fun _ => 0), finSum_zero, zero_add, hi0]
      intro i
      apply h
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    · have hi0' : i0.val < m := by omega
      have hz : f ⟨m, Nat.lt_succ_self m⟩ = 0 := h ⟨m, Nat.lt_succ_self m⟩ (fun heq => by
        have := congrArg Fin.val heq; dsimp at this; omega)
      rw [hz, add_zero]
      exact ih ⟨i0.val, hi0'⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hne =>
        h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))))

private theorem matAdd_assoc {n : Nat} {K : Type} [Field K] (A B C : Mat n K) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact add_assoc _ _ _

private theorem matAdd_zero {n : Nat} {K : Type} [Field K] (A : Mat n K) :
    matAdd A matZero = A := by
  funext i j; exact add_zero _

private theorem matZero_add {n : Nat} {K : Type} [Field K] (A : Mat n K) :
    matAdd matZero A = A := by
  funext i j; exact zero_add _

private theorem matSub_eq {n : Nat} {K : Type} [Field K] (A B : Mat n K) :
    matSub A B = matAdd A (matNeg B) := by
  funext i j; exact sub_eq_add_neg _ _

private theorem matNeg_neg {n : Nat} {K : Type} [Field K] (A : Mat n K) :
    matNeg (matNeg A) = A := by
  funext i j; exact neg_neg _

private theorem matScale_zero {n : Nat} {K : Type} [Field K] (A : Mat n K) :
    matScale (0 : K) A = matZero := by
  funext i j; exact zero_mul _

private theorem matScale_add_left {n : Nat} {K : Type} [Field K] (a b : K) (A : Mat n K) :
    matScale (a + b) A = matAdd (matScale a A) (matScale b A) := by
  funext i j; exact add_mul _ _ _

private theorem matScale_mul {n : Nat} {K : Type} [Field K] (a b : K) (A : Mat n K) :
    matScale a (matScale b A) = matScale (a * b) A := by
  funext i j; exact (mul_assoc _ _ _).symm

private theorem matScale_neg {n : Nat} {K : Type} [Field K] (c : K) (A : Mat n K) :
    matScale (-c) A = matNeg (matScale c A) := by
  funext i j; exact neg_mul _ _

private theorem matMul_assoc {n : Nat} {K : Type} [Field K] (A B C : Mat n K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  trans (finSum (fun k => finSum (fun l => (A i l * B l k) * C k j)))
  · apply finSum_congr; intro k; exact (finSum_mul_right _ _).symm
  rw [finSum_swap]
  apply finSum_congr; intro l
  trans (finSum (fun k => A i l * (B l k * C k j)))
  · apply finSum_congr; intro k; exact mul_assoc _ _ _
  exact finSum_mul_left _ _

private theorem matMul_id_left {n : Nat} {K : Type} [Field K] (A : Mat n K) :
    matMul matId A = A := by
  funext i j
  unfold matMul matId
  rw [finSum_single i]
  · simp
  · intro k hk; simp [hk.symm]

private theorem matMul_id_right {n : Nat} {K : Type} [Field K] (A : Mat n K) :
    matMul A matId = A := by
  funext i j
  unfold matMul matId
  rw [finSum_single j]
  · simp
  · intro k hk; simp [hk]

private theorem matMul_zero_left {n : Nat} {K : Type} [Field K] (A : Mat n K) :
    matMul matZero A = matZero := by
  funext i j; unfold matMul matZero
  rw [finSum_congr (fun _ => zero_mul _), finSum_zero]

private theorem matMul_zero_right {n : Nat} {K : Type} [Field K] (A : Mat n K) :
    matMul A matZero = matZero := by
  funext i j; unfold matMul matZero
  rw [finSum_congr (fun _ => mul_zero _), finSum_zero]

private theorem matMul_add_left {n : Nat} {K : Type} [Field K] (A B C : Mat n K) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; unfold matMul matAdd
  rw [← finSum_add]
  apply finSum_congr; intro k; exact add_mul _ _ _

private theorem matMul_add_right {n : Nat} {K : Type} [Field K] (A B C : Mat n K) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; unfold matMul matAdd
  rw [← finSum_add]
  apply finSum_congr; intro k; exact mul_add _ _ _

private theorem matMul_neg_left {n : Nat} {K : Type} [Field K] (A B : Mat n K) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j; unfold matMul matNeg
  rw [← finSum_neg]
  apply finSum_congr; intro k; exact neg_mul _ _

private theorem matMul_neg_right {n : Nat} {K : Type} [Field K] (A B : Mat n K) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j; unfold matMul matNeg
  rw [← finSum_neg]
  apply finSum_congr; intro k; exact mul_neg _ _

private theorem matMul_sub_left {n : Nat} {K : Type} [Field K] (A B C : Mat n K) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  rw [matSub_eq, matSub_eq, matMul_add_left, matMul_neg_left]

private theorem matMul_sub_right {n : Nat} {K : Type} [Field K] (A B C : Mat n K) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  rw [matSub_eq, matSub_eq, matMul_add_right, matMul_neg_right]

private theorem matMul_scale_left {n : Nat} {K : Type} [Field K] (c : K) (A B : Mat n K) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j; unfold matMul matScale
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; exact mul_assoc _ _ _

private theorem matMul_scale_right {n : Nat} {K : Type} [Field K] (c : K) (A B : Mat n K) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j; unfold matMul matScale
  rw [← finSum_mul_left]
  apply finSum_congr; intro k
  rw [← mul_assoc, mul_comm (A i k) c, mul_assoc]

private theorem matPow_neg {n : Nat} {K : Type} [Field K] (A : Mat n K) (r : Nat) :
    matPow (matNeg A) r = if r % 2 = 0 then matPow A r else matNeg (matPow A r) := by
  induction r with
  | zero => simp [matPow]
  | succ r ih =>
    change matMul (matPow (matNeg A) r) (matNeg A) = _
    rw [ih]
    by_cases hr : r % 2 = 0
    · have hr1 : ¬ ((r + 1) % 2 = 0) := by omega
      rw [if_pos hr, if_neg hr1, matMul_neg_right]; rfl
    · have hr1 : (r + 1) % 2 = 0 := by omega
      rw [if_neg hr, if_pos hr1, matMul_neg_left, matMul_neg_right, matNeg_neg]; rfl

private theorem matPow_ge_zero {n : Nat} {K : Type} [Field K] (A : Mat n K) {m r : Nat}
    (hm : matPow A m = matZero) (hr : m ≤ r) : matPow A r = matZero := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero => exact hm
  | succ d ih =>
    change matMul (matPow A (m + d)) A = matZero
    rw [ih (by omega), matMul_zero_left]

private theorem matPow_conj {n : Nat} {K : Type} [Field K] (P Q A : Mat n K)
    (hPQ : matMul P Q = matId) (hQP : matMul Q P = matId) (r : Nat) :
    matPow (matMul P (matMul A Q)) r = matMul P (matMul (matPow A r) Q) := by
  induction r with
  | zero => simp only [matPow, matMul_id_left, hPQ]
  | succ r ih =>
    change matMul (matPow (matMul P (matMul A Q)) r) (matMul P (matMul A Q)) = _
    rw [ih, matMul_assoc P (matMul (matPow A r) Q) (matMul P (matMul A Q)),
        ← matMul_assoc (matMul (matPow A r) Q) P (matMul A Q),
        matMul_assoc (matPow A r) Q P, hQP, matMul_id_right,
        ← matMul_assoc (matPow A r) A Q]
    rfl

private theorem matTrace_mul_comm {n : Nat} {K : Type} [Field K] (A B : Mat n K) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [finSum_swap]
  apply finSum_congr; intro k
  apply finSum_congr; intro i
  exact mul_comm _ _

private theorem matTrace_conj {n : Nat} {K : Type} [Field K] (P Q A : Mat n K)
    (hQP : matMul Q P = matId) :
    matTrace (matMul P (matMul A Q)) = matTrace A := by
  rw [matTrace_mul_comm, matMul_assoc A Q P, hQP, matMul_id_right]

private theorem matBracket_conj {n : Nat} {K : Type} [Field K] (P Q X Y : Mat n K)
    (hQP : matMul Q P = matId) :
    matMul P (matMul (matBracket X Y) Q) =
      matBracket (matMul P (matMul X Q)) (matMul P (matMul Y Q)) := by
  unfold matBracket
  rw [matMul_sub_left, matMul_sub_right]
  have h1 : matMul (matMul P (matMul X Q)) (matMul P (matMul Y Q)) =
      matMul P (matMul (matMul X Y) Q) := by
    rw [matMul_assoc P, ← matMul_assoc (matMul X Q), matMul_assoc X Q P, hQP,
        matMul_id_right, ← matMul_assoc X Y Q]
  have h2 : matMul (matMul P (matMul Y Q)) (matMul P (matMul X Q)) =
      matMul P (matMul (matMul Y X) Q) := by
    rw [matMul_assoc P, ← matMul_assoc (matMul Y Q), matMul_assoc Y Q P, hQP,
        matMul_id_right, ← matMul_assoc Y X Q]
  rw [h1, h2]

/-! ## Section 2: Part 3 (`sp_4` in Characteristic ≠ 2 vs. Characteristic 2) -/

private theorem part3 {K : Type} [Field K] :
    ((2 : K) ≠ 0 →
      (∀ X : Mat 4 K, IsSp4 X → matTrace X = 0) ∧
      IsSp4 (sp4RootE13 (K := K)) ∧ IsSp4 (sp4RootH13 (K := K)) ∧ IsSp4 (sp4RootF13 (K := K)) ∧
      IsSL2Triple (matBracket (n := 4) (K := K)) sp4RootE13 sp4RootH13 sp4RootF13 ∧
      sp4RootH13 (K := K) ≠ matZero ∧
      matBracket (sp4RootH13 (K := K)) sp4RootE13 ≠ matZero ∧
      ¬ IsSp4 (sp4ExtraNilp (K := K))) ∧
    ((2 : K) = 0 →
      IsSp4 (sp4ExtraNilp (K := K)) ∧
      matPow (sp4ExtraNilp (K := K)) 2 = matZero ∧
      ∀ e h : Mat 4 K, matBracket h e = matScale (2 : K) e → matBracket h e = matZero) := by
  constructor
  · intro h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X hX
      have h02 := congrFun (congrFun hX ⟨0, by omega⟩) ⟨2, by omega⟩
      have h13 := congrFun (congrFun hX ⟨1, by omega⟩) ⟨3, by omega⟩
      unfold matAdd matMul matTrans omega4 matZero at h02 h13
      simp only [finSum] at h02 h13
      have htr0 : X ⟨0, by omega⟩ ⟨0, by omega⟩ + X ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 := by
        simpa [add_comm, add_assoc] using h02
      have htr1 : X ⟨1, by omega⟩ ⟨1, by omega⟩ + X ⟨3, by omega⟩ ⟨3, by omega⟩ = 0 := by
        simpa [add_comm, add_assoc] using h13
      unfold matTrace
      simp only [finSum]
      rw [zero_add]
      calc X ⟨0, by omega⟩ ⟨0, by omega⟩ + X ⟨1, by omega⟩ ⟨1, by omega⟩ + X ⟨2, by omega⟩ ⟨2, by omega⟩ + X ⟨3, by omega⟩ ⟨3, by omega⟩
          = X ⟨0, by omega⟩ ⟨0, by omega⟩ + (X ⟨1, by omega⟩ ⟨1, by omega⟩ + X ⟨2, by omega⟩ ⟨2, by omega⟩) + X ⟨3, by omega⟩ ⟨3, by omega⟩ := by
              rw [add_assoc (X ⟨0, by omega⟩ ⟨0, by omega⟩)]
        _ = X ⟨0, by omega⟩ ⟨0, by omega⟩ + (X ⟨2, by omega⟩ ⟨2, by omega⟩ + (X ⟨1, by omega⟩ ⟨1, by omega⟩ + X ⟨3, by omega⟩ ⟨3, by omega⟩)) := by
              rw [add_assoc (X ⟨0, by omega⟩ ⟨0, by omega⟩), add_comm (X ⟨1, by omega⟩ ⟨1, by omega⟩) (X ⟨2, by omega⟩ ⟨2, by omega⟩), add_assoc (X ⟨2, by omega⟩ ⟨2, by omega⟩)]
        _ = 0 := by rw [htr1, add_zero, htr0]
    · funext i j
      unfold matAdd matMul matTrans sp4RootE13 omega4 matZero
      simp only [finSum]
      revert i j
      apply fin4_forall <;> apply fin4_forall <;> simp
    · funext i j
      unfold matAdd matMul matTrans sp4RootH13 omega4 matZero
      simp only [finSum]
      revert i j
      apply fin4_forall <;> apply fin4_forall <;> simp
    · funext i j
      unfold matAdd matMul matTrans sp4RootF13 omega4 matZero
      simp only [finSum]
      revert i j
      apply fin4_forall <;> apply fin4_forall <;> simp
    · refine ⟨?_, ?_, ?_⟩
      · funext i j
        unfold matBracket matSub matMul matScale sp4RootH13 sp4RootE13
        simp only [finSum]
        revert i j
        apply fin4_forall <;> apply fin4_forall <;> simp [k_two_eq, k_sub_neg]
      · funext i j
        unfold matBracket matSub matMul matScale sp4RootH13 sp4RootF13
        simp only [finSum]
        revert i j
        apply fin4_forall <;> apply fin4_forall <;> simp [k_two_eq, sub_eq_add_neg]
      · funext i j
        unfold matBracket matSub matMul sp4RootE13 sp4RootF13 sp4RootH13
        simp only [finSum]
        revert i j
        apply fin4_forall <;> apply fin4_forall <;> simp [k_sub_zero]
    · intro h
      have h00 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
      unfold sp4RootH13 matZero at h00
      simp at h00
      exact k_one_ne_zero h00
    · intro h
      have h02 := congrFun (congrFun h ⟨0, by omega⟩) ⟨2, by omega⟩
      unfold matBracket matSub matMul sp4RootH13 sp4RootE13 matZero at h02
      simp [finSum, k_sub_neg, ← k_two_eq] at h02
      exact h2 h02
    · intro h
      have h02 := congrFun (congrFun h ⟨0, by omega⟩) ⟨2, by omega⟩
      unfold matAdd matMul matTrans sp4ExtraNilp omega4 matZero at h02
      simp only [finSum] at h02
      have h2zero : (2 : K) = 0 := by
        simpa [k_two_eq] using h02
      exact h2 h2zero
  · intro h2
    refine ⟨?_, ?_, ?_⟩
    · funext i j
      unfold matAdd matMul matTrans sp4ExtraNilp omega4 matZero
      simp only [finSum]
      revert i j
      have hneg : (-1 : K) + -1 = 0 := by rw [← k_neg_add_dist, ← k_two_eq, h2, neg_zero]
      apply fin4_forall <;> apply fin4_forall <;> (simp [← k_two_eq, h2]; try exact hneg)
    · funext i j
      change matMul (matMul matId (sp4ExtraNilp (K := K))) sp4ExtraNilp i j = matZero i j
      unfold matMul matId sp4ExtraNilp matZero
      simp only [finSum]
      revert i j
      apply fin4_forall <;> apply fin4_forall <;> simp [← k_two_eq, h2]
    · intro e h hbr
      rw [hbr, h2, matScale_zero]

/-! ## Section 3: Part 2b (`expAd` in Good Characteristic) -/

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_gt (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [binom, ih k (by omega), ih (k + 1) (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binom, ih, binom_gt n (n + 1) (by omega)]

private theorem natFact_binom (s : Nat) : ∀ a b : Nat, a + b = s →
    natFact a * natFact b * binom (a + b) a = natFact (a + b) := by
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ s ih =>
    intro a b hab
    cases a with
    | zero =>
      simp only [Nat.zero_add, natFact, binom, Nat.one_mul, Nat.mul_one]
    | succ a =>
      cases b with
      | zero =>
        simp only [Nat.add_zero, natFact, binom_self, Nat.mul_one]
      | succ b =>
        have h1 := ih a (b + 1) (by omega)
        have h2 := ih (a + 1) b (by omega)
        have ha : a + 1 + (b + 1) = (a + (b + 1)) + 1 := by omega
        have hb : a + (b + 1) = (a + 1) + b := by omega
        rw [ha, binom, Nat.mul_add]
        have term1 : natFact (a + 1) * natFact (b + 1) * binom (a + (b + 1)) a =
            (a + 1) * natFact (a + (b + 1)) := by
          calc natFact (a + 1) * natFact (b + 1) * binom (a + (b + 1)) a
              = ((a + 1) * natFact a) * natFact (b + 1) * binom (a + (b + 1)) a := rfl
            _ = (a + 1) * (natFact a * natFact (b + 1) * binom (a + (b + 1)) a) := by
                  simp only [Nat.mul_assoc]
            _ = (a + 1) * natFact (a + (b + 1)) := by rw [h1]
        have term2 : natFact (a + 1) * natFact (b + 1) * binom (a + (b + 1)) (a + 1) =
            (b + 1) * natFact (a + (b + 1)) := by
          calc natFact (a + 1) * natFact (b + 1) * binom (a + (b + 1)) (a + 1)
              = natFact (a + 1) * ((b + 1) * natFact b) * binom ((a + 1) + b) (a + 1) := by
                  rw [hb]; rfl
            _ = (b + 1) * (natFact (a + 1) * natFact b * binom ((a + 1) + b) (a + 1)) := by
                  rw [Nat.mul_left_comm (natFact (a + 1)) (b + 1), Nat.mul_assoc (b + 1)]
            _ = (b + 1) * natFact ((a + 1) + b) := by rw [h2]
            _ = (b + 1) * natFact (a + (b + 1)) := by rw [hb]
        rw [term1, term2, ← Nat.add_mul]
        have hadd : (a + 1) + (b + 1) = a + (b + 1) + 1 := by omega
        rw [hadd]; rfl

private def finSumMat {n : Nat} {K : Type} [Field K] (m : Nat) (f : Fin m → Mat n K) : Mat n K :=
  fun i j => finSum (fun t => f t i j)

private theorem finSumMat_congr {n m : Nat} {K : Type} [Field K] {f g : Fin m → Mat n K}
    (h : ∀ t, f t = g t) : finSumMat m f = finSumMat m g := by
  funext i j; unfold finSumMat; exact finSum_congr (fun t => congrFun (congrFun (h t) i) j)

private theorem finSumMat_zero {n m : Nat} {K : Type} [Field K] :
    finSumMat m (fun _ : Fin m => (matZero (n := n) (K := K))) = matZero := by
  funext i j; unfold finSumMat matZero; exact finSum_zero

private theorem finSumMat_add {n m : Nat} {K : Type} [Field K] (f g : Fin m → Mat n K) :
    finSumMat m (fun t => matAdd (f t) (g t)) = matAdd (finSumMat m f) (finSumMat m g) := by
  funext i j; unfold finSumMat matAdd; exact finSum_add _ _

private theorem finSumMat_neg {n m : Nat} {K : Type} [Field K] (f : Fin m → Mat n K) :
    finSumMat m (fun t => matNeg (f t)) = matNeg (finSumMat m f) := by
  funext i j; unfold finSumMat matNeg; exact finSum_neg _

private theorem finSumMat_scale {n m : Nat} {K : Type} [Field K] (c : K) (f : Fin m → Mat n K) :
    finSumMat m (fun t => matScale c (f t)) = matScale c (finSumMat m f) := by
  funext i j; unfold finSumMat matScale; exact finSum_mul_left _ _

private theorem finSumMat_mul_left {n m : Nat} {K : Type} [Field K] (A : Mat n K)
    (f : Fin m → Mat n K) :
    matMul A (finSumMat m f) = finSumMat m (fun t => matMul A (f t)) := by
  induction m with
  | zero => exact matMul_zero_right A
  | succ m ih =>
    funext i j
    have hsplit : finSumMat (m + 1) f =
        matAdd (finSumMat m (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩))
          (f ⟨m, Nat.lt_succ_self m⟩) := rfl
    rw [hsplit, matMul_add_right, ih]; rfl

private theorem finSumMat_mul_right {n m : Nat} {K : Type} [Field K] (f : Fin m → Mat n K)
    (B : Mat n K) :
    matMul (finSumMat m f) B = finSumMat m (fun t => matMul (f t) B) := by
  induction m with
  | zero => exact matMul_zero_left B
  | succ m ih =>
    funext i j
    have hsplit : finSumMat (m + 1) f =
        matAdd (finSumMat m (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩))
          (f ⟨m, Nat.lt_succ_self m⟩) := rfl
    rw [hsplit, matMul_add_left, ih]; rfl

private theorem finSumMat_prefix_zero {n : Nat} {K : Type} [Field K] (M N : Nat)
    (hMN : M ≤ N) (f : Nat → Mat n K) (hz : ∀ k, M ≤ k → f k = matZero) :
    finSumMat N (fun k => f k.val) = finSumMat M (fun k => f k.val) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : finSumMat (M + (d + 1)) (fun k => f k.val) =
        matAdd (finSumMat (M + d) (fun k => f k.val)) (f (M + d)) := rfl
    rw [hstep, hz (M + d) (by omega), matAdd_zero, ih (by omega)]

private theorem doubleSum_diag_eq {n : Nat} {K : Type} [Field K] (m : Nat)
    (F : Nat → Nat → Mat n K) (hzero : ∀ a b, (m ≤ a ∨ m ≤ b) → F a b = matZero) :
    finSumMat (2 * m) (fun k => finSumMat (k.val + 1) (fun a => F a.val (k.val - a.val))) =
    finSumMat m (fun a => finSumMat m (fun b => F a.val b.val)) := by
  have hgen : ∀ M : Nat,
      finSumMat M (fun k => finSumMat (k.val + 1) (fun a => F a.val (k.val - a.val))) =
      finSumMat M (fun a => finSumMat (M - a.val) (fun b => F a.val b.val)) := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
      have hL : finSumMat (M + 1) (fun k => finSumMat (k.val + 1) (fun a => F a.val (k.val - a.val))) =
          matAdd (finSumMat M (fun k => finSumMat (k.val + 1) (fun a => F a.val (k.val - a.val))))
            (finSumMat (M + 1) (fun a => F a.val (M - a.val))) := rfl
      rw [hL, ih]
      have hR : finSumMat (M + 1) (fun a => finSumMat (M + 1 - a.val) (fun b => F a.val b.val)) =
          matAdd (finSumMat M (fun a => finSumMat (M + 1 - a.val) (fun b => F a.val b.val)))
            (finSumMat (M + 1 - M) (fun b => F M b.val)) := rfl
      rw [hR]
      have hlast : finSumMat (M + 1 - M) (fun b => F M b.val) = F M 0 := by
        have h1 : M + 1 - M = 1 := by omega
        rw [h1]
        funext i j; unfold finSumMat; simp [finSum, zero_add]
      have hsplitM : finSumMat (M + 1) (fun a => F a.val (M - a.val)) =
          matAdd (finSumMat M (fun a => F a.val (M - a.val))) (F M 0) := by
        have : M - M = 0 := by omega
        change matAdd (finSumMat M (fun a => F a.val (M - a.val))) (F M (M - M)) = _
        rw [this]
      rw [hlast, hsplitM, ← matAdd_assoc]
      congr 1
      rw [← finSumMat_add]
      apply finSumMat_congr; intro a
      have ha : M + 1 - a.val = (M - a.val) + 1 := by omega
      rw [ha]; rfl
  rw [hgen (2 * m)]
  rw [finSumMat_prefix_zero m (2 * m) (by omega)
    (fun a => finSumMat (2 * m - a) (fun b => F a b.val))]
  · apply finSumMat_congr; intro a
    exact finSumMat_prefix_zero m (2 * m - a.val) (by omega) (fun b => F a.val b)
      (fun b hb => hzero a.val b (Or.inr hb))
  · intro a ha
    rw [← finSumMat_zero (n := n) (m := 2 * m - a)]
    apply finSumMat_congr; intro b
    exact hzero a b.val (Or.inl ha)

private theorem matPow_comm_single {n : Nat} {K : Type} [Field K] (A : Mat n K) (r : Nat) :
    matMul A (matPow A r) = matMul (matPow A r) A := by
  induction r with
  | zero => simp [matPow, matMul_id_left, matMul_id_right]
  | succ r ih =>
    change matMul A (matMul (matPow A r) A) = matMul (matMul (matPow A r) A) A
    rw [← matMul_assoc, ih, matMul_assoc]

private theorem adPow_eq_binomSum {n : Nat} {K : Type} [Field K] (e x : Mat n K) (k : Nat) :
    adPow e k x =
      finSumMat (k + 1) (fun j =>
        matScale (if (k - j.val) % 2 = 0 then (binom k j.val : K) else -(binom k j.val : K))
          (matMul (matMul (matPow e j.val) x) (matPow e (k - j.val)))) := by
  induction k with
  | zero =>
    funext i j
    unfold adPow finSumMat matScale matPow
    simp only [finSum, Nat.sub_zero, binom, matMul_id_left, matMul_id_right, Nat.cast_one, zero_add, if_pos True.intro, one_mul]
  | succ k ih =>
    change matBracket e (adPow e k x) = _
    rw [ih]
    unfold matBracket
    rw [finSumMat_mul_left, finSumMat_mul_right]
    have hL : finSumMat (k + 1) (fun j => matMul e (matScale
        (if (k - j.val) % 2 = 0 then (binom k j.val : K) else -(binom k j.val : K))
        (matMul (matMul (matPow e j.val) x) (matPow e (k - j.val))))) =
        finSumMat (k + 1) (fun j => matScale
          (if (k + 1 - (j.val + 1)) % 2 = 0 then (binom k j.val : K) else -(binom k j.val : K))
          (matMul (matMul (matPow e (j.val + 1)) x) (matPow e (k + 1 - (j.val + 1))))) := by
      apply finSumMat_congr; intro j
      rw [matMul_scale_right, ← matMul_assoc e, ← matMul_assoc e, matPow_comm_single]
      have hs : k + 1 - (j.val + 1) = k - j.val := by omega
      rw [hs]; rfl
    have hR : matNeg (finSumMat (k + 1) (fun j => matMul (matScale
        (if (k - j.val) % 2 = 0 then (binom k j.val : K) else -(binom k j.val : K))
        (matMul (matMul (matPow e j.val) x) (matPow e (k - j.val)))) e)) =
        finSumMat (k + 1) (fun j => matScale
          (if (k + 1 - j.val) % 2 = 0 then (binom k j.val : K) else -(binom k j.val : K))
          (matMul (matMul (matPow e j.val) x) (matPow e (k + 1 - j.val)))) := by
      rw [← finSumMat_neg]
      apply finSumMat_congr; intro j
      rw [matMul_scale_left, matMul_assoc (matMul (matPow e j.val) x)]
      have hs : k + 1 - j.val = (k - j.val) + 1 := by omega
      rw [hs]
      change matNeg (matScale _ (matMul (matMul (matPow e j.val) x) (matPow e ((k - j.val) + 1)))) = _
      rw [← matScale_neg]
      congr 1
      by_cases hp : (k - j.val) % 2 = 0
      · have hp1 : ¬ (((k - j.val) + 1) % 2 = 0) := by omega
        rw [if_pos hp, if_neg hp1]
      · have hp1 : ((k - j.val) + 1) % 2 = 0 := by omega
        rw [if_neg hp, if_pos hp1, neg_neg]
    rw [matSub_eq, hL, hR]
    let T : Nat → Mat n K := fun j => matMul (matMul (matPow e j) x) (matPow e (k + 1 - j))
    have hsplitL : finSumMat (k + 1) (fun j => matScale
        (if (k + 1 - (j.val + 1)) % 2 = 0 then (binom k j.val : K) else -(binom k j.val : K))
        (T (j.val + 1))) =
        finSumMat (k + 2) (fun j => if j.val = 0 then matZero else
          matScale (if (k + 1 - j.val) % 2 = 0 then (binom k (j.val - 1) : K) else -(binom k (j.val - 1) : K))
            (T j.val)) := by
      funext r s
      unfold finSumMat
      clear hL hR
      have hgen : ∀ M : Nat,
          finSum (fun j : Fin M => matScale (if (k + 1 - (j.val + 1)) % 2 = 0 then (binom k j.val : K) else -(binom k j.val : K)) (T (j.val + 1)) r s) =
          finSum (fun j : Fin (M + 1) => (if j.val = 0 then (matZero (n := n) (K := K)) else
            matScale (if (k + 1 - j.val) % 2 = 0 then (binom k (j.val - 1) : K) else -(binom k (j.val - 1) : K)) (T j.val)) r s) := by
        intro M
        induction M with
        | zero => simp [finSum, matZero]
        | succ m ihm =>
          simp only [finSum] at ihm ⊢
          rw [ihm]
          simp [matScale]
      exact hgen (k + 1)
    have hsplitR : finSumMat (k + 1) (fun j => matScale
        (if (k + 1 - j.val) % 2 = 0 then (binom k j.val : K) else -(binom k j.val : K))
        (T j.val)) =
        finSumMat (k + 2) (fun j => if j.val = k + 1 then matZero else
          matScale (if (k + 1 - j.val) % 2 = 0 then (binom k j.val : K) else -(binom k j.val : K))
            (T j.val)) := by
      have hlast : (if (k + 1 : Nat) = k + 1 then (matZero (n := n) (K := K)) else
          matScale (if (k + 1 - (k + 1)) % 2 = 0 then (binom k (k + 1) : K) else -(binom k (k + 1) : K))
            (T (k + 1))) = matZero := if_pos rfl
      change _ = matAdd (finSumMat (k + 1) _) (fun i j => (if k + 1 = k + 1 then (matZero (n := n) (K := K)) else
          matScale (if (k + 1 - (k + 1)) % 2 = 0 then (binom k (k + 1) : K) else -(binom k (k + 1) : K))
            (T (k + 1))) i j)
      have hlast2 : (fun (i j : Fin n) => (if k + 1 = k + 1 then (matZero (n := n) (K := K)) else
          matScale (if (k + 1 - (k + 1)) % 2 = 0 then (binom k (k + 1) : K) else -(binom k (k + 1) : K))
            (T (k + 1))) i j) = matZero := by funext r s; exact congrFun (congrFun hlast r) s
      rw [hlast2, matAdd_zero]
      apply finSumMat_congr; intro j
      have hj : j.val ≠ k + 1 := by omega
      funext r s; dsimp only; rw [if_neg hj]
    rw [hsplitL, hsplitR, ← finSumMat_add]
    apply finSumMat_congr; intro j
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0, if_neg (by omega), matZero_add, hj0]
      simp only [Nat.sub_zero, binom, T, matPow, matMul_id_left]
    · rw [if_neg hj0]
      by_cases hjk : j.val = k + 1
      · rw [if_pos hjk, matAdd_zero, hjk, Nat.add_sub_cancel, binom_self, binom_self]
      · rw [if_neg hjk]
        obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hj'1 : j.val = j' + 1 := hj'
        rw [hj'1]
        have hsub1 : j' + 1 - 1 = j' := Nat.add_sub_cancel j' 1
        rw [hsub1, binom, k_natCast_add]
        dsimp only [T]
        by_cases hp : (k + 1 - (j' + 1)) % 2 = 0
        · simp only [hp, ite_true, ← matScale_add_left]
        · simp only [hp, ite_false, k_neg_add_dist, ← matScale_add_left]

private def expMat {n : Nat} {K : Type} [Field K] (M : Nat) (e : Mat n K) : Mat n K :=
  match M with
  | 0 => matZero
  | m + 1 => matAdd (expMat m e) (matScale ((natFact m : K)⁻¹) (matPow e m))

private theorem expMat_eq_finSum {n : Nat} {K : Type} [Field K] (M : Nat) (e : Mat n K) :
    expMat M e = finSumMat M (fun a => matScale ((natFact a.val : K)⁻¹) (matPow e a.val)) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    change matAdd (expMat M e) _ = matAdd (finSumMat M _) _
    rw [ih]

private theorem expAd_eq_finSum {n : Nat} {K : Type} [Field K] (M : Nat) (e x : Mat n K) :
    expAd M e x = finSumMat M (fun k => matScale ((natFact k.val : K)⁻¹) (adPow e k.val x)) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    change matAdd (expAd M e x) _ = matAdd (finSumMat M _) _
    rw [ih]

private theorem expAd_eq_conj {n m : Nat} {K : Type} [Field K]
    (hfact : ∀ j : Nat, j < 2 * m → (natFact j : K) ≠ 0)
    (e x : Mat n K) (he : matPow e m = matZero) :
    expAd (2 * m) e x = matMul (expMat m e) (matMul x (expMat m (matNeg e))) := by
  cases m with
  | zero =>
    simp only [expAd, expMat, matMul_zero_left]
  | succ m =>
    let m' := m + 1
    let F : Nat → Nat → Mat n K := fun a b =>
      matScale ((if b % 2 = 0 then (1 : K) else -1) * (natFact a : K)⁻¹ * (natFact b : K)⁻¹)
        (matMul (matMul (matPow e a) x) (matPow e b))
    have hzero : ∀ a b, (m' ≤ a ∨ m' ≤ b) → F a b = matZero := by
      intro a b hab
      rcases hab with ha | hb
      · simp only [F, matPow_ge_zero e he ha, matMul_zero_left]
        funext i j; exact mul_zero _
      · simp only [F, matPow_ge_zero e he hb, matMul_zero_right]
        funext i j; exact mul_zero _
    have hL : expAd (2 * m') e x =
        finSumMat (2 * m') (fun k => finSumMat (k.val + 1) (fun a => F a.val (k.val - a.val))) := by
      rw [expAd_eq_finSum]
      apply finSumMat_congr; intro k
      rw [adPow_eq_binomSum]
      have hsc := finSumMat_scale (m := k.val + 1) (n := n) (K := K) (natFact k.val : K)⁻¹
        (fun j => matScale (if (k.val - j.val) % 2 = 0 then (binom k.val j.val : K) else -(binom k.val j.val : K))
          (matMul (matMul (matPow e j.val) x) (matPow e (k.val - j.val))))
      rw [← hsc]
      apply finSumMat_congr; intro a
      rw [matScale_mul]
      by_cases hbig : m' ≤ a.val ∨ m' ≤ k.val - a.val
      · rcases hbig with ha | hb
        · rw [hzero a.val (k.val - a.val) (Or.inl ha), matPow_ge_zero e he ha, matMul_zero_left, matMul_zero_left]
          funext i j; unfold matScale matZero; exact mul_zero _
        · rw [hzero a.val (k.val - a.val) (Or.inr hb), matPow_ge_zero e he hb, matMul_zero_right]
          funext i j; unfold matScale matZero; exact mul_zero _
      · have ha : a.val < m' := by omega
        have hb : k.val - a.val < m' := by omega
        have hka : a.val + (k.val - a.val) = k.val := by omega
        have hkf : (natFact k.val : K) ≠ 0 := hfact k.val k.isLt
        have haf : (natFact a.val : K) ≠ 0 := hfact a.val (by omega)
        have hbf : (natFact (k.val - a.val) : K) ≠ 0 := hfact (k.val - a.val) (by omega)
        have hbin := natFact_binom k.val a.val (k.val - a.val) hka
        rw [hka] at hbin
        have hbinK : (natFact a.val : K) * (natFact (k.val - a.val) : K) * (binom k.val a.val : K) =
            (natFact k.val : K) := by
          rw [← k_natCast_mul, ← k_natCast_mul, hbin]
        have hscalar : (natFact k.val : K)⁻¹ * (binom k.val a.val : K) =
            (natFact a.val : K)⁻¹ * (natFact (k.val - a.val) : K)⁻¹ := by
          have h1 : (natFact a.val : K)⁻¹ * (natFact (k.val - a.val) : K)⁻¹ *
              ((natFact a.val : K) * (natFact (k.val - a.val) : K) * (binom k.val a.val : K)) =
              (natFact a.val : K)⁻¹ * (natFact (k.val - a.val) : K)⁻¹ * (natFact k.val : K) :=
            congrArg _ hbinK
          have hlhs : (natFact a.val : K)⁻¹ * (natFact (k.val - a.val) : K)⁻¹ *
              ((natFact a.val : K) * (natFact (k.val - a.val) : K) * (binom k.val a.val : K)) =
              (binom k.val a.val : K) := by
            rw [mul_assoc (natFact a.val : K) (natFact (k.val - a.val) : K),
                mul_assoc (natFact a.val : K)⁻¹ (natFact (k.val - a.val) : K)⁻¹,
                ← mul_assoc (natFact (k.val - a.val) : K)⁻¹ (natFact a.val : K),
                mul_comm (natFact (k.val - a.val) : K)⁻¹ (natFact a.val : K),
                mul_assoc (natFact a.val : K),
                ← mul_assoc (natFact (k.val - a.val) : K)⁻¹ (natFact (k.val - a.val) : K),
                k_inv_mul hbf, one_mul,
                ← mul_assoc (natFact a.val : K)⁻¹, k_inv_mul haf, one_mul]
          rw [hlhs] at h1
          calc (natFact k.val : K)⁻¹ * (binom k.val a.val : K)
              = (natFact k.val : K)⁻¹ * ((natFact a.val : K)⁻¹ * (natFact (k.val - a.val) : K)⁻¹ * (natFact k.val : K)) := by
                  rw [← h1]
            _ = (natFact a.val : K)⁻¹ * (natFact (k.val - a.val) : K)⁻¹ := by
                  rw [mul_comm ((natFact a.val : K)⁻¹ * (natFact (k.val - a.val) : K)⁻¹),
                      ← mul_assoc, k_inv_mul hkf, one_mul]
        dsimp only [F]
        congr 1
        by_cases hp : (k.val - a.val) % 2 = 0
        · rw [if_pos hp, if_pos hp, one_mul, hscalar]
        · rw [if_neg hp, if_neg hp, mul_neg, neg_one_mul, neg_mul, hscalar]
    have hR : matMul (expMat m' e) (matMul x (expMat m' (matNeg e))) =
        finSumMat m' (fun a => finSumMat m' (fun b => F a.val b.val)) := by
      rw [expMat_eq_finSum, expMat_eq_finSum, finSumMat_mul_left, finSumMat_mul_right]
      apply finSumMat_congr; intro a
      rw [finSumMat_mul_left]
      apply finSumMat_congr; intro b
      rw [matMul_scale_right, matMul_scale_left, matMul_scale_right, matScale_mul, matPow_neg]
      by_cases hp : b.val % 2 = 0
      · rw [if_pos hp]; dsimp only [F]; rw [if_pos hp, one_mul, matMul_assoc]
      · rw [if_neg hp, matMul_neg_right, matMul_neg_right]
        funext i j; unfold matScale matNeg F
        rw [if_neg hp, matMul_assoc]; simp only [neg_mul, one_mul]; unfold matScale; rw [mul_neg, neg_mul]
    rw [hL, hR, doubleSum_diag_eq m' F hzero]

private theorem part2b {n m : Nat} {K : Type} [Field K]
    (hfact : ∀ j : Nat, j < 2 * m → (natFact j : K) ≠ 0)
    (e : Mat n K) (he : matPow e m = matZero) :
    (∀ x y : Mat n K,
      expAd (2 * m) e (matBracket x y) =
        matBracket (expAd (2 * m) e x) (expAd (2 * m) e y)) ∧
    (∀ x : Mat n K, expAd (2 * m) e (expAd (2 * m) (matNeg e) x) = x) ∧
    (∀ x : Mat n K, matTrace (expAd (2 * m) e x) = matTrace x) ∧
    (∀ x : Mat n K, IsNilpotent x → IsNilpotent (expAd (2 * m) e x)) := by
  cases m with
  | zero =>
    have h0 : ∀ x : Mat n K, x = matZero := by
      intro x
      have hid : (matId (n := n) (K := K)) = matZero := he
      rw [← matMul_id_left x, hid, matMul_zero_left]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y; rw [h0 x, h0 y]; simp [expAd, matBracket, matSub_eq, matMul_zero_left]; funext i j; simp [matAdd, matZero, matNeg, neg_zero]
    · intro x; exact (h0 x).symm
    · intro x; rw [h0 x]; simp [expAd]
    · intro x _; refine ⟨1, ?_⟩; simp [expAd, matPow, matMul_id_left]
  | succ m =>
    let m' := m + 1
    let P := expMat m' e
    let Q := expMat m' (matNeg e)
    have hnege : matPow (matNeg e) m' = matZero := by
      rw [matPow_neg, he]; split; · rfl
      · funext i j; exact neg_zero
    have hadId : ∀ (A : Mat n K) (k : Nat), 1 ≤ k → adPow A k matId = matZero := by
      intro A k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
      induction k' with
      | zero =>
        change matBracket A matId = matZero
        unfold matBracket
        rw [matMul_id_right, matMul_id_left, matSub_eq]
        funext i j; unfold matAdd matNeg matZero; exact add_neg_cancel _
      | succ k' ih =>
        have hstep : adPow A (1 + (k' + 1)) matId = matBracket A (adPow A (1 + k') matId) := by
          have : 1 + (k' + 1) = (1 + k') + 1 := by omega
          rw [this]; rfl
        rw [hstep, ih (by omega)]
        unfold matBracket
        rw [matMul_zero_right, matMul_zero_left, matSub_eq]
        funext i j; unfold matAdd matNeg matZero; exact add_neg_cancel _
    have hexpId : ∀ (A : Mat n K), expAd (2 * m') A matId = matId := by
      intro A
      rw [expAd_eq_finSum]
      have h2m : 1 ≤ 2 * m' := by omega
      have hexp := finSumMat_prefix_zero (n := n) (K := K) 1 (2 * m') h2m
      rw [hexp (fun k => matScale (natFact k : K)⁻¹ (adPow A k matId))]
      · funext i j; unfold finSumMat matScale adPow natFact
        simp only [finSum, zero_add]
        have h1 : ((1 : Nat) : K)⁻¹ = 1 := by
          have : ((1 : Nat) : K) = 1 := by
            calc ((1 : Nat) : K) = ((0 : Nat) : K) + 1 := AddMonoidWithOne.natCast_succ 0
              _ = 0 + 1 := congrArg (· + 1) Nat.cast_zero
              _ = 1 := zero_add 1
          rw [this]; exact k_inv_one
        rw [h1, one_mul]
      · intro k hk
        rw [hadId A k hk]
        funext i j; unfold matScale matZero; exact mul_zero _
    have hPQ : matMul P Q = matId := by
      have h1 := expAd_eq_conj hfact e matId he
      rw [matMul_id_left] at h1
      rw [← h1, hexpId e]
    have hQP : matMul Q P = matId := by
      have h1 := expAd_eq_conj hfact (matNeg e) matId hnege
      rw [matMul_id_left, matNeg_neg] at h1
      rw [← h1, hexpId (matNeg e)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      rw [expAd_eq_conj hfact e (matBracket x y) he,
          expAd_eq_conj hfact e x he,
          expAd_eq_conj hfact e y he]
      exact matBracket_conj P Q x y hQP
    · intro x
      rw [expAd_eq_conj hfact e (expAd (2 * m') (matNeg e) x) he,
          expAd_eq_conj hfact (matNeg e) x hnege, matNeg_neg]
      rw [← matMul_assoc (expMat m' e) (matMul (expMat m' (matNeg e)) (matMul x (expMat m' e))) (expMat m' (matNeg e)),
          ← matMul_assoc (expMat m' e) (expMat m' (matNeg e)) (matMul x (expMat m' e)),
          hPQ, matMul_id_left,
          matMul_assoc x (expMat m' e) (expMat m' (matNeg e)), hPQ, matMul_id_right]
    · intro x
      rw [expAd_eq_conj hfact e x he]
      exact matTrace_conj P Q x hQP
    · intro x ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [expAd_eq_conj hfact e x he, matPow_conj P Q x hPQ hQP r, hr, matMul_zero_left, matMul_zero_right]

/-! ## Section 4: Part 2a (Integral Jacobson-Morozov `sl_2`-Triples) -/

private theorem inJordanSuper_bound : ∀ (parts : List Nat) (off i j : Nat),
    inJordanSuper parts off i j = true →
    off ≤ i ∧ i + 1 < off + listSum parts ∧ j = i + 1
  | [], _, _, _, h => by simp [inJordanSuper] at h
  | a :: rest, off, i, j, h => by
    unfold inJordanSuper at h
    by_cases hc : off ≤ i ∧ i + 1 < off + a ∧ j = i + 1
    · simp only [listSum]; omega
    · rw [if_neg hc] at h
      have hr := inJordanSuper_bound rest (off + a) i j h
      simp only [listSum]; omega

private theorem jmHEntry_out {K : Type} [Field K] : ∀ (parts : List Nat) (off i : Nat),
    (i < off ∨ off + listSum parts ≤ i) → jmHEntry (K := K) parts off i = 0
  | [], _, _, _ => rfl
  | a :: rest, off, i, hi => by
    unfold jmHEntry
    have hnot : ¬ (off ≤ i ∧ i < off + a) := by simp only [listSum] at hi; omega
    rw [if_neg hnot]
    exact jmHEntry_out rest (off + a) i (by simp only [listSum] at hi; omega)

private theorem jmFEntry_bound {K : Type} [Field K] : ∀ (parts : List Nat) (off i j : Nat),
    jmFEntry (K := K) parts off i j ≠ 0 →
    off ≤ j ∧ j + 1 < off + listSum parts ∧ i = j + 1
  | [], _, _, _, h => False.elim (h rfl)
  | a :: rest, off, i, j, h => by
    unfold jmFEntry at h
    by_cases hc : off ≤ j ∧ j + 1 < off + a ∧ i = j + 1
    · simp only [listSum]; omega
    · rw [if_neg hc] at h
      have hr := jmFEntry_bound rest (off + a) i j h
      simp only [listSum]; omega

private theorem jmH_diff_super : ∀ (parts : List Nat) (off i j : Nat) (K : Type) [Field K],
    inJordanSuper parts off i j = true →
    jmHEntry (K := K) parts off i - jmHEntry (K := K) parts off j = (2 : K)
  | [], _, _, _, _, _, h => by simp [inJordanSuper] at h
  | a :: rest, off, i, j, K, _, h => by
    unfold inJordanSuper at h
    by_cases hc : off ≤ i ∧ i + 1 < off + a ∧ j = i + 1
    · unfold jmHEntry
      have hi : off ≤ i ∧ i < off + a := ⟨hc.1, by omega⟩
      have hj : off ≤ j ∧ j < off + a := ⟨by omega, by omega⟩
      rw [if_pos hi, if_pos hj, hc.2.2]
      have hsub : i + 1 - off = (i - off) + 1 := by omega
      rw [hsub, k_natCast_add]
      have h1 : ((1 : Nat) : K) = 1 := by
        calc ((1 : Nat) : K) = ((0 : Nat) : K) + 1 := AddMonoidWithOne.natCast_succ 0
          _ = 0 + 1 := congrArg (· + 1) Nat.cast_zero
          _ = 1 := zero_add 1
      rw [h1, mul_add, mul_one, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          k_neg_add_dist, k_neg_add_dist, k_neg_add_dist, neg_neg, neg_neg]
      have hstep1 : ∀ u v w : K, u + -v + (-u + (v + w)) = w := by
        intro u v w
        rw [add_assoc u (-v), add_comm (-v) (-u + (v + w)), add_assoc (-u) (v + w),
            ← add_assoc u (-u), add_neg_cancel, zero_add, add_comm (v + w) (-v),
            ← add_assoc (-v) v w, neg_add_cancel, zero_add]
      exact hstep1 ((a - 1 : Nat) : K) ((2 : K) * ((i - off : Nat) : K)) 2
    · rw [if_neg hc] at h
      have hb := inJordanSuper_bound rest (off + a) i j h
      unfold jmHEntry
      rw [if_neg (by omega), if_neg (by omega)]
      exact jmH_diff_super rest (off + a) i j K h

private theorem jmH_diff_sub : ∀ (parts : List Nat) (off i j : Nat) (K : Type) [Field K],
    off ≤ j → j + 1 < off + listSum parts → i = j + 1 →
    jmFEntry (K := K) parts off i j ≠ 0 →
    jmHEntry (K := K) parts off i - jmHEntry (K := K) parts off j = -(2 : K)
  | [], _, _, _, _, _, _, _, _, h => False.elim (h rfl)
  | a :: rest, off, i, j, K, _, _, _, hij, h => by
    unfold jmFEntry at h
    by_cases hc : off ≤ j ∧ j + 1 < off + a ∧ i = j + 1
    · unfold jmHEntry
      have hi : off ≤ i ∧ i < off + a := ⟨by omega, by omega⟩
      have hj : off ≤ j ∧ j < off + a := ⟨hc.1, by omega⟩
      rw [if_pos hi, if_pos hj, hij]
      have hsub : j + 1 - off = (j - off) + 1 := by omega
      rw [hsub, k_natCast_add]
      have h1 : ((1 : Nat) : K) = 1 := by
        calc ((1 : Nat) : K) = ((0 : Nat) : K) + 1 := AddMonoidWithOne.natCast_succ 0
          _ = 0 + 1 := congrArg (· + 1) Nat.cast_zero
          _ = 1 := zero_add 1
      rw [h1, mul_add, mul_one, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          k_neg_add_dist, k_neg_add_dist, neg_neg]
      have hstep2 : ∀ u v w : K, u + (-v + w) + (-u + v) = w := by
        intro u v w
        rw [add_assoc u (-v + w), add_comm (-v + w) (-u + v), add_assoc (-u) v,
            ← add_assoc u (-u), add_neg_cancel, zero_add, add_comm (-v) w,
            ← add_assoc v w (-v), add_comm v w, add_assoc w v (-v),
            add_neg_cancel, add_zero]
      exact hstep2 ((a - 1 : Nat) : K) ((2 : K) * ((j - off : Nat) : K)) (-(2 : K))
    · rw [if_neg hc] at h
      have hb := jmFEntry_bound rest (off + a) i j h
      unfold jmHEntry
      rw [if_neg (by omega), if_neg (by omega)]
      exact jmH_diff_sub rest (off + a) i j K hb.1 hb.2.1 hb.2.2 h

private theorem jmF_commutator_diag : ∀ (parts : List Nat) (off i : Nat) (K : Type) [Field K],
    (if i + 1 < off + listSum parts then
        (if inJordanSuper parts off i (i + 1) then jmFEntry (K := K) parts off (i + 1) i else 0)
      else 0) -
    (if off < i then
        (if inJordanSuper parts off (i - 1) i then jmFEntry (K := K) parts off i (i - 1) else 0)
      else 0) = jmHEntry (K := K) parts off i
  | [], off, i, K, _ => by
    simp [inJordanSuper, jmHEntry]
  | a :: rest, off, i, K, _ => by
    by_cases hlt : i < off
    · have h1 : inJordanSuper (a :: rest) off i (i + 1) = false := by
        cases hsup : inJordanSuper (a :: rest) off i (i + 1)
        · rfl
        · have hb := inJordanSuper_bound (a :: rest) off i (i + 1) hsup; omega
      have h2 : ¬ (off < i) := by omega
      rw [if_neg h2, jmHEntry_out (a :: rest) off i (Or.inl hlt)]
      split <;> simp [h1]
    · by_cases hin : i < off + a
      · have hrest1 : inJordanSuper rest (off + a) i (i + 1) = false := by
          cases hs : inJordanSuper rest (off + a) i (i + 1)
          · rfl
          · have hb := inJordanSuper_bound rest (off + a) i (i + 1) hs; omega
        have hrest2 : inJordanSuper rest (off + a) (i - 1) i = false := by
          cases hs : inJordanSuper rest (off + a) (i - 1) i
          · rfl
          · have hb := inJordanSuper_bound rest (off + a) (i - 1) i hs; omega
        have hsup1 : inJordanSuper (a :: rest) off i (i + 1) = decide (i + 1 < off + a) := by
          unfold inJordanSuper
          by_cases hc : i + 1 < off + a
          · rw [if_pos (by omega), decide_eq_true hc]
          · rw [if_neg (by omega), hrest1, decide_eq_false hc]
        have hsup2 : inJordanSuper (a :: rest) off (i - 1) i = decide (off < i) := by
          unfold inJordanSuper
          by_cases hc : off < i
          · rw [if_pos (by omega), decide_eq_true hc]
          · rw [if_neg (by omega), hrest2, decide_eq_false hc]
        have hf1 : (if i + 1 < off + listSum (a :: rest) then
            if inJordanSuper (a :: rest) off i (i + 1) then jmFEntry (K := K) (a :: rest) off (i + 1) i else 0
            else 0) =
            (((i - off + 1) * (a - 1 - (i - off)) : Nat) : K) := by
          rw [hsup1]
          by_cases hc : i + 1 < off + a
          · have hc2 : i + 1 < off + listSum (a :: rest) := by simp only [listSum]; omega
            rw [if_pos hc2, if_pos (by simp [hc])]
            unfold jmFEntry
            rw [if_pos (by omega)]
          · have hzero : a - 1 - (i - off) = 0 := by omega
            rw [hzero, Nat.mul_zero, Nat.cast_zero]
            by_cases hc2 : i + 1 < off + listSum (a :: rest)
            · rw [if_pos hc2, if_neg (by simp [hc])]
            · rw [if_neg hc2]
        have hf2 : (if off < i then
            if inJordanSuper (a :: rest) off (i - 1) i then jmFEntry (K := K) (a :: rest) off i (i - 1) else 0
            else 0) =
            (((i - off) * (a - (i - off)) : Nat) : K) := by
          rw [hsup2]
          by_cases hc : off < i
          · rw [if_pos hc, if_pos (by simp [hc])]
            unfold jmFEntry
            rw [if_pos (by omega)]
            have h1 : i - 1 - off + 1 = i - off := by omega
            have h2 : a - 1 - (i - 1 - off) = a - (i - off) := by omega
            rw [h1, h2]
          · have hzero : i - off = 0 := by omega
            rw [hzero, Nat.zero_mul, Nat.cast_zero, if_neg hc]
        rw [hf1, hf2]
        unfold jmHEntry
        rw [if_pos (by omega)]
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : (i - off) + 1 ≤ a)
        have h1 : a - 1 - (i - off) = d := by omega
        have h2 : a - (i - off) = d + 1 := by omega
        have h3 : a - 1 = (i - off) + d := by omega
        rw [h1, h2, h3]
        have hid : ((i - off) + 1) * d + 2 * (i - off) = (i - off) * (d + 1) + ((i - off) + d) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.two_mul]
          omega
        have hidK : ((((i - off) + 1) * d : Nat) : K) + (2 : K) * ((i - off : Nat) : K) =
            (((i - off) * (d + 1) : Nat) : K) + (((i - off) + d : Nat) : K) := by
          have := congrArg (Nat.cast : Nat → K) hid
          have h2K : ((2 : Nat) : K) = (2 : K) := by
            change ((1 + 1 : Nat) : K) = (2 : K)
            rw [k_natCast_add, Nat.cast_one, ← k_two_eq]
          rw [k_natCast_add, k_natCast_add, k_natCast_mul 2, h2K] at this
          exact this
        rw [sub_eq_add_neg, sub_eq_add_neg]
        have hadd := congrArg (· + (-(((i - off) * (d + 1) : Nat) : K) + -((2 : K) * ((i - off : Nat) : K)))) hidK
        have hmid : ∀ u v w z : K, u + v + (-u + z) = v + z := by
          intro u v w z
          rw [add_assoc u v, add_comm v (-u + z), add_assoc (-u) z,
              ← add_assoc u (-u), add_neg_cancel, zero_add, add_comm z v]
        calc ((((i - off) + 1) * d : Nat) : K) + -(((i - off) * (d + 1) : Nat) : K)
            = ((((i - off) + 1) * d : Nat) : K) + ((2 : K) * ((i - off : Nat) : K) +
                (-(((i - off) * (d + 1) : Nat) : K) + -((2 : K) * ((i - off : Nat) : K)))) := by
                  rw [add_comm (-(((i - off) * (d + 1) : Nat) : K)), ← add_assoc ((2 : K) * _),
                      add_neg_cancel, zero_add]
          _ = ((((i - off) + 1) * d : Nat) : K) + (2 : K) * ((i - off : Nat) : K) +
                (-(((i - off) * (d + 1) : Nat) : K) + -((2 : K) * ((i - off : Nat) : K))) := (add_assoc _ _ _).symm
          _ = (((i - off) * (d + 1) : Nat) : K) + (((i - off) + d : Nat) : K) +
                (-(((i - off) * (d + 1) : Nat) : K) + -((2 : K) * ((i - off : Nat) : K))) := hadd
          _ = (((i - off) + d : Nat) : K) + -((2 : K) * ((i - off : Nat) : K)) :=
                hmid _ _ (0 : K) _
      · have ih := jmF_commutator_diag rest (off + a) i K
        have hsum : off + listSum (a :: rest) = (off + a) + listSum rest := by
          simp only [listSum]; omega
        have ha1 : inJordanSuper (a :: rest) off i (i + 1) =
            inJordanSuper rest (off + a) i (i + 1) := by
          change (if off ≤ i ∧ i + 1 < off + a ∧ i + 1 = i + 1 then true else inJordanSuper rest (off + a) i (i + 1)) = _
          rw [if_neg (by omega)]
        have ha2 : inJordanSuper (a :: rest) off (i - 1) i =
            inJordanSuper rest (off + a) (i - 1) i := by
          change (if off ≤ i - 1 ∧ i - 1 + 1 < off + a ∧ i = i - 1 + 1 then true else inJordanSuper rest (off + a) (i - 1) i) = _
          rw [if_neg (by omega)]
        have hfa1 : jmFEntry (K := K) (a :: rest) off (i + 1) i =
            jmFEntry (K := K) rest (off + a) (i + 1) i := by
          change (if off ≤ i ∧ i + 1 < off + a ∧ i + 1 = i + 1 then _ else jmFEntry (K := K) rest (off + a) (i + 1) i) = _
          rw [if_neg (by omega)]
        have hfa2 : jmFEntry (K := K) (a :: rest) off i (i - 1) =
            jmFEntry (K := K) rest (off + a) i (i - 1) := by
          change (if off ≤ i - 1 ∧ i - 1 + 1 < off + a ∧ i = i - 1 + 1 then _ else jmFEntry (K := K) rest (off + a) i (i - 1)) = _
          rw [if_neg (by omega)]
        have hheq : jmHEntry (K := K) (a :: rest) off i = jmHEntry (K := K) rest (off + a) i := by
          change (if off ≤ i ∧ i < off + a then _ else jmHEntry (K := K) rest (off + a) i) = _
          rw [if_neg (by omega)]
        rw [hheq, ← ih, hsum, ha1, hfa1]
        by_cases hia : i = off + a
        · have hfalse : inJordanSuper rest (off + a) (i - 1) i = false := by
            cases hs : inJordanSuper rest (off + a) (i - 1) i
            · rfl
            · have hb := inJordanSuper_bound rest (off + a) (i - 1) i hs; omega
          have hL0 : (if off < i then if inJordanSuper (a :: rest) off (i - 1) i then jmFEntry (K := K) (a :: rest) off i (i - 1) else 0 else 0) = 0 := by
            rw [ha2, hfalse]; split <;> simp
          have hR0 : (if off + a < i then if inJordanSuper rest (off + a) (i - 1) i then jmFEntry (K := K) rest (off + a) i (i - 1) else 0 else 0) = 0 := by
            rw [if_neg (by omega)]
          rw [hL0, hR0]
        · have h1 : off < i := by omega
          have h2 : off + a < i := by omega
          rw [if_pos h1, if_pos h2, ha2, hfa2]

private theorem jmH_single_block_sum {K : Type} [Field K] (a : Nat) :
    ∀ k : Nat, k ≤ a →
    finSum (fun t : Fin k => ((a - 1 : Nat) : K) - (2 : K) * (t.val : K)) =
      (k : K) * ((a - k : Nat) : K) := by
  intro k hk
  induction k with
  | zero => simp [finSum, Nat.cast_zero, zero_mul]
  | succ k ih =>
    simp only [finSum]
    rw [ih (by omega)]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have h1 : a - k = d + 1 := by omega
    have h2 : a - (k + 1) = d := by omega
    have h3 : a - 1 = k + d := by omega
    rw [h1, h2, h3, k_natCast_add, k_natCast_add]
    have hc1 : ((1 : Nat) : K) = 1 := by
      calc ((1 : Nat) : K) = ((0 : Nat) : K) + 1 := AddMonoidWithOne.natCast_succ 0
        _ = 0 + 1 := congrArg (· + 1) Nat.cast_zero
        _ = 1 := zero_add 1
    rw [hc1, mul_add, mul_one, k_two_mul, sub_eq_add_neg, k_neg_add_dist, k_natCast_add, hc1, add_mul, one_mul]
    have hstep : ∀ u v w : K, u + v + (v + w + (-v + -v)) = u + w := by
      intro u v w
      rw [add_assoc u v, add_assoc v w (-v + -v), add_comm w (-v + -v),
          add_assoc (-v) (-v) w, ← add_assoc v (-v) (-v + w), add_neg_cancel, zero_add,
          ← add_assoc v (-v) w, add_neg_cancel, zero_add]
    exact hstep ((k : K) * (d : K)) (k : K) (d : K)

private theorem finSum_split {K : Type} [Field K] (a b : Nat) (f : Fin (a + b) → K) :
    finSum f = finSum (fun i : Fin a => f ⟨i.val, by omega⟩) +
      finSum (fun j : Fin b => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    change finSum f = finSum (fun i : Fin a => f ⟨i.val, by omega⟩) + 0
    rw [add_zero]
    apply finSum_congr; intro i; rfl
  | succ b ih =>
    change finSum (fun i : Fin (a + b) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨a + b, Nat.lt_succ_self (a + b)⟩ =
      finSum (fun i : Fin a => f ⟨i.val, by omega⟩) +
        (finSum (fun j : Fin b => f ⟨a + j.val, by omega⟩) + f ⟨a + b, Nat.lt_succ_self (a + b)⟩)
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), add_assoc]

private theorem jmH_block_trace {K : Type} [Field K] :
    ∀ (parts : List Nat) (off total : Nat), off + listSum parts ≤ total →
    finSum (fun i : Fin total =>
      if off ≤ i.val ∧ i.val < off + listSum parts then jmHEntry (K := K) parts off i.val else 0) = 0 := by
  intro parts
  induction parts with
  | nil =>
    intro off total _
    trans (finSum (fun _ : Fin total => (0 : K)))
    · apply finSum_congr; intro i; have hnot : ¬ (off ≤ i.val ∧ i.val < off + listSum []) := by simp [listSum]
      rw [if_neg hnot]
    · exact finSum_zero
  | cons a rest ih =>
    intro off total hsum
    have hsum_rest : (off + a) + listSum rest ≤ total := by simp only [listSum] at hsum; omega
    have hsplit : (fun i : Fin total =>
        if off ≤ i.val ∧ i.val < off + listSum (a :: rest) then jmHEntry (K := K) (a :: rest) off i.val else 0) =
        (fun i : Fin total =>
          (if off ≤ i.val ∧ i.val < off + a then ((a - 1 : Nat) : K) - (2 : K) * ((i.val - off : Nat) : K) else 0) +
          (if off + a ≤ i.val ∧ i.val < (off + a) + listSum rest then jmHEntry (K := K) rest (off + a) i.val else 0)) := by
      funext i
      have hsum_eq : off + listSum (a :: rest) = off + a + listSum rest := by simp only [listSum]; omega
      rw [hsum_eq]
      by_cases h1 : off ≤ i.val ∧ i.val < off + a
      · have h2 : off ≤ i.val ∧ i.val < off + a + listSum rest := by omega
        have h3 : ¬ (off + a ≤ i.val ∧ i.val < off + a + listSum rest) := by omega
        rw [if_pos h2, if_pos h1, if_neg h3, add_zero]
        change (if off ≤ i.val ∧ i.val < off + a then _ else _) = _
        rw [if_pos h1]
      · by_cases h2 : off + a ≤ i.val ∧ i.val < off + a + listSum rest
        · have h3 : off ≤ i.val ∧ i.val < off + a + listSum rest := by omega
          rw [if_pos h3, if_neg h1, if_pos h2, zero_add]
          change (if off ≤ i.val ∧ i.val < off + a then _ else _) = _
          rw [if_neg h1]
        · have h3 : ¬ (off ≤ i.val ∧ i.val < off + a + listSum rest) := by omega
          rw [if_neg h3, if_neg h1, if_neg h2, add_zero]
    rw [hsplit, finSum_add, ih (off + a) total hsum_rest, add_zero]
    -- Show the single block sum of length `a` starting at `off` is 0:
    have hblk : finSum (fun i : Fin total =>
        if off ≤ i.val ∧ i.val < off + a then ((a - 1 : Nat) : K) - (2 : K) * ((i.val - off : Nat) : K) else 0) =
        finSum (fun t : Fin a => ((a - 1 : Nat) : K) - (2 : K) * (t.val : K)) := by
      -- Prove for general `m` (`total`) by induction on `a`? Even simpler: split at `off + a`!
      have hle : off + a ≤ total := by simp only [listSum] at hsum; omega
      obtain ⟨rem, htot⟩ := Nat.exists_eq_add_of_le hle
      clear hsum hsum_rest hsplit
      subst htot
      have hsp := finSum_split (off + a) rem (fun i : Fin (off + a + rem) =>
        if off ≤ i.val ∧ i.val < off + a then ((a - 1 : Nat) : K) - (2 : K) * ((i.val - off : Nat) : K) else 0)
      rw [hsp]
      have hz2 : finSum (fun j : Fin rem =>
          if off ≤ (off + a + j.val) ∧ (off + a + j.val) < off + a then
            ((a - 1 : Nat) : K) - (2 : K) * ((off + a + j.val - off : Nat) : K) else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0), finSum_zero]
        intro j; rw [if_neg (by omega)]
      rw [hz2, add_zero]
      have hsp1 := finSum_split off a (fun i : Fin (off + a) =>
        if off ≤ i.val ∧ i.val < off + a then ((a - 1 : Nat) : K) - (2 : K) * ((i.val - off : Nat) : K) else 0)
      rw [hsp1]
      have hz1 : finSum (fun i : Fin off =>
          if off ≤ i.val ∧ i.val < off + a then ((a - 1 : Nat) : K) - (2 : K) * ((i.val - off : Nat) : K) else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0), finSum_zero]
        intro i; rw [if_neg (by omega)]
      rw [hz1, zero_add]
      apply finSum_congr; intro t
      rw [if_pos (⟨Nat.le_add_right off t.val, Nat.add_lt_add_left t.isLt off⟩ : off ≤ off + t.val ∧ off + t.val < off + a)]
      have hsub : off + t.val - off = t.val := Nat.add_sub_cancel_left off t.val
      rw [hsub]
    rw [hblk, jmH_single_block_sum a a (Nat.le_refl a), Nat.sub_self, Nat.cast_zero, mul_zero]

private theorem part2a {n : Nat} {K : Type} [Field K] (lam : Partition n) :
    IsSL2Triple (matBracket (n := n) (K := K)) (jmE lam) (jmH lam) (jmF lam) ∧
    matTrace (jmE (K := K) lam) = 0 ∧
    matTrace (jmH (K := K) lam) = 0 ∧
    matTrace (jmF (K := K) lam) = 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · funext i j
    unfold matBracket matSub matMul matScale jmH jmE jordanMat
    have hL : finSum (fun k : Fin n =>
        (if i = k then jmHEntry (K := K) lam.val 0 i.val else 0) *
        (if inJordanSuper lam.val 0 k.val j.val then 1 else 0)) =
        jmHEntry (K := K) lam.val 0 i.val * (if inJordanSuper lam.val 0 i.val j.val then 1 else 0) := by
      rw [finSum_single i]; simp
      intro k hk; rw [if_neg hk.symm, zero_mul]
    have hR : finSum (fun k : Fin n =>
        (if inJordanSuper lam.val 0 i.val k.val then 1 else 0) *
        (if k = j then jmHEntry (K := K) lam.val 0 k.val else 0)) =
        (if inJordanSuper lam.val 0 i.val j.val then 1 else 0) * jmHEntry (K := K) lam.val 0 j.val := by
      rw [finSum_single j]; simp
      intro k hk; rw [if_neg hk, mul_zero]
    rw [hL, hR]
    cases hs : inJordanSuper lam.val 0 i.val j.val
    · simp
    · simp only [ite_true, mul_one, one_mul]
      exact jmH_diff_super lam.val 0 i.val j.val K hs
  · funext i j
    unfold matBracket matSub matMul matScale jmH jmF
    have hL : finSum (fun k : Fin n =>
        (if i = k then jmHEntry (K := K) lam.val 0 i.val else 0) * jmFEntry (K := K) lam.val 0 k.val j.val) =
        jmHEntry (K := K) lam.val 0 i.val * jmFEntry (K := K) lam.val 0 i.val j.val := by
      rw [finSum_single i]; simp
      intro k hk; rw [if_neg hk.symm, zero_mul]
    have hR : finSum (fun k : Fin n =>
        jmFEntry (K := K) lam.val 0 i.val k.val * (if k = j then jmHEntry (K := K) lam.val 0 k.val else 0)) =
        jmFEntry (K := K) lam.val 0 i.val j.val * jmHEntry (K := K) lam.val 0 j.val := by
      rw [finSum_single j]; simp
      intro k hk; rw [if_neg hk, mul_zero]
    rw [hL, hR]
    by_cases hf : jmFEntry (K := K) lam.val 0 i.val j.val = 0
    · simp [hf]
    · have hb := jmFEntry_bound lam.val 0 i.val j.val hf
      rw [mul_comm (jmHEntry (K := K) lam.val 0 i.val) (jmFEntry (K := K) lam.val 0 i.val j.val),
          ← mul_sub_left_distrib, jmH_diff_sub lam.val 0 i.val j.val K hb.1 hb.2.1 hb.2.2 hf,
          mul_neg, mul_comm (jmFEntry (K := K) lam.val 0 i.val j.val) (2 : K), ← neg_mul]
  · funext i j
    unfold matBracket matSub matMul jmE jordanMat jmF jmH
    have hL : finSum (fun k : Fin n =>
        (if inJordanSuper lam.val 0 i.val k.val then 1 else 0) * jmFEntry (K := K) lam.val 0 k.val j.val) =
        if hi : i.val + 1 < n then
          (if inJordanSuper lam.val 0 i.val (i.val + 1) then jmFEntry (K := K) lam.val 0 (i.val + 1) j.val else 0)
        else 0 := by
      by_cases hi : i.val + 1 < n
      · rw [dif_pos hi, finSum_single ⟨i.val + 1, hi⟩]
        · simp
        · intro k hk
          cases hs : inJordanSuper lam.val 0 i.val k.val
          · simp
          · exfalso; apply hk
            have hb := inJordanSuper_bound lam.val 0 i.val k.val hs
            exact Fin.ext hb.2.2
      · rw [dif_neg hi, finSum_congr (g := fun _ => 0), finSum_zero]
        intro k
        cases hs : inJordanSuper lam.val 0 i.val k.val
        · simp
        · exfalso; apply hi
          have hb := inJordanSuper_bound lam.val 0 i.val k.val hs
          have hsum := lam.2.2
          omega
    have hR : finSum (fun k : Fin n =>
        jmFEntry (K := K) lam.val 0 i.val k.val * (if inJordanSuper lam.val 0 k.val j.val then 1 else 0)) =
        if hj : 0 < j.val then
          (if inJordanSuper lam.val 0 (j.val - 1) j.val then jmFEntry (K := K) lam.val 0 i.val (j.val - 1) else 0)
        else 0 := by
      by_cases hj : 0 < j.val
      · rw [dif_pos hj, finSum_single ⟨j.val - 1, by omega⟩]
        · simp
        · intro k hk
          cases hs : inJordanSuper lam.val 0 k.val j.val
          · simp
          · exfalso; apply hk
            have hb := inJordanSuper_bound lam.val 0 k.val j.val hs
            have hj_eq : j.val - 1 = k.val := by omega
            exact Fin.ext hj_eq.symm
      · rw [dif_neg hj, finSum_congr (g := fun _ => 0), finSum_zero]
        intro k
        cases hs : inJordanSuper lam.val 0 k.val j.val
        · simp
        · exfalso; apply hj
          have hb := inJordanSuper_bound lam.val 0 k.val j.val hs
          omega
    rw [hL, hR]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hsum : 0 + listSum lam.val = n := by rw [Nat.zero_add]; exact lam.2.2
      have hcomm := jmF_commutator_diag lam.val 0 i.val K
      rw [hsum] at hcomm
      simpa [Nat.pos_iff_ne_zero] using hcomm
    · rw [if_neg hij]
      have h1 : (if hi : i.val + 1 < n then
          if inJordanSuper lam.val 0 i.val (i.val + 1) then jmFEntry (K := K) lam.val 0 (i.val + 1) j.val else 0
          else 0) = 0 := by
        split
        · split
          · by_cases hf : jmFEntry (K := K) lam.val 0 (i.val + 1) j.val = 0
            · exact hf
            · exfalso; apply hij
              have hb := jmFEntry_bound lam.val 0 (i.val + 1) j.val hf
              exact Fin.ext (by omega)
          · rfl
        · rfl
      have h2 : (if hj : 0 < j.val then
          if inJordanSuper lam.val 0 (j.val - 1) j.val then jmFEntry (K := K) lam.val 0 i.val (j.val - 1) else 0
          else 0) = 0 := by
        split
        · split
          · by_cases hf : jmFEntry (K := K) lam.val 0 i.val (j.val - 1) = 0
            · exact hf
            · exfalso; apply hij
              have hb := jmFEntry_bound lam.val 0 i.val (j.val - 1) hf
              exact Fin.ext (by omega)
          · rfl
        · rfl
      rw [h1, h2, k_sub_zero]
  · unfold matTrace jmE jordanMat
    rw [finSum_congr (g := fun _ => 0), finSum_zero]
    intro i
    cases hs : inJordanSuper lam.val 0 i.val i.val
    · rfl
    · exfalso; have hb := inJordanSuper_bound lam.val 0 i.val i.val hs; omega
  · unfold matTrace jmH
    have hsum : 0 + listSum lam.val ≤ n := by rw [Nat.zero_add]; exact Nat.le_of_eq lam.2.2
    have hblk := jmH_block_trace (K := K) lam.val 0 n hsum
    rw [← hblk]
    apply finSum_congr; intro i
    rw [if_pos rfl]
    have hin : 0 ≤ i.val ∧ i.val < 0 + listSum lam.val := ⟨Nat.zero_le _, by rw [Nat.zero_add, lam.2.2]; exact i.isLt⟩
    rw [if_pos hin]
  · unfold matTrace jmF
    rw [finSum_congr (g := fun _ => 0), finSum_zero]
    intro i
    by_cases hf : jmFEntry (K := K) lam.val 0 i.val i.val = 0
    · exact hf
    · exfalso; have hb := jmFEntry_bound lam.val 0 i.val i.val hf; omega

/-! ## Section 5: Part 1 (Jordan Normal Form & Uniqueness over Any Field) -/

private theorem isConj_symm {n : Nat} {K : Type} [Field K] {A B : Mat n K}
    (h : IsConj A B) : IsConj B A := by
  rcases h with ⟨P, Q, hPQ, hQP, hPAQ⟩
  refine ⟨Q, P, hQP, hPQ, ?_⟩
  rw [← hPAQ]
  calc matMul Q (matMul (matMul P (matMul A Q)) P)
      = matMul (matMul Q P) (matMul (matMul A Q) P) := by
          rw [matMul_assoc P (matMul A Q) P, ← matMul_assoc Q P (matMul (matMul A Q) P)]
    _ = matMul (matMul A Q) P := by rw [hQP, matMul_id_left]
    _ = matMul A (matMul Q P) := matMul_assoc A Q P
    _ = A := by rw [hQP, matMul_id_right]

private theorem isConj_trans {n : Nat} {K : Type} [Field K] {A B C : Mat n K}
    (h1 : IsConj A B) (h2 : IsConj B C) : IsConj A C := by
  rcases h1 with ⟨P1, Q1, hPQ1, hQP1, h1eq⟩
  rcases h2 with ⟨P2, Q2, hPQ2, hQP2, h2eq⟩
  refine ⟨matMul P2 P1, matMul Q1 Q2, ?_, ?_, ?_⟩
  · rw [matMul_assoc, ← matMul_assoc P1 Q1 Q2, hPQ1, matMul_id_left, hPQ2]
  · rw [matMul_assoc, ← matMul_assoc Q2 P2 P1, hQP2, matMul_id_left, hQP1]
  · rw [← h2eq, ← h1eq]
    calc matMul (matMul P2 P1) (matMul A (matMul Q1 Q2))
        = matMul P2 (matMul P1 (matMul (matMul A Q1) Q2)) := by
            rw [matMul_assoc P2 P1, ← matMul_assoc A Q1 Q2]
      _ = matMul P2 (matMul (matMul P1 (matMul A Q1)) Q2) := by
            rw [← matMul_assoc P1 (matMul A Q1) Q2]

private def finFindNz {m : Nat} {K : Type} [Field K] [DecidableEq K] (v : Fin m → K) : Option (Fin m) :=
  match m with
  | 0 => none
  | m + 1 =>
    if v ⟨m, Nat.lt_succ_self m⟩ ≠ 0 then some ⟨m, Nat.lt_succ_self m⟩
    else match finFindNz (fun i : Fin m => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
      | none => none
      | some i => some ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private theorem finFindNz_some {m : Nat} {K : Type} [Field K] [DecidableEq K]
    (v : Fin m → K) {i : Fin m} (h : finFindNz v = some i) : v i ≠ 0 := by
  induction m with
  | zero => simp [finFindNz] at h
  | succ m ih =>
    unfold finFindNz at h
    by_cases hlast : v ⟨m, Nat.lt_succ_self m⟩ ≠ 0
    · rw [if_pos hlast] at h
      have hi : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = i := Option.some.inj h
      rw [← hi]; exact hlast
    · rw [if_neg hlast] at h
      cases hrec : finFindNz (fun j : Fin m => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with
      | none => rw [hrec] at h; simp at h
      | some j =>
        rw [hrec] at h
        have hj : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (m + 1)) = i := Option.some.inj h
        rw [← hj]
        exact ih _ hrec

private theorem finFindNz_none {m : Nat} {K : Type} [Field K] [DecidableEq K]
    (v : Fin m → K) (h : finFindNz v = none) : ∀ i : Fin m, v i = 0 := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    unfold finFindNz at h
    by_cases hlast : v ⟨m, Nat.lt_succ_self m⟩ ≠ 0
    · rw [if_pos hlast] at h; simp at h
    · rw [if_neg hlast] at h
      have hlast0 : v ⟨m, Nat.lt_succ_self m⟩ = 0 := by
        by_cases hz : v ⟨m, Nat.lt_succ_self m⟩ = 0
        · exact hz
        · exact False.elim (hlast hz)
      cases hrec : finFindNz (fun j : Fin m => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with
      | none =>
        intro i
        by_cases hi : i.val = m
        · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi; rw [this]; exact hlast0
        · exact ih _ hrec ⟨i.val, by omega⟩
      | some j => rw [hrec] at h; simp at h

private theorem linInj_le_dim {K : Type} [Field K] [DecidableEq K] :
    ∀ (d1 d2 : Nat) (f : (Fin d1 → K) → (Fin d2 → K)),
      (∀ c v, f (fun i => c * v i) = fun j => c * f v j) →
      (∀ u v, f (fun i => u i + v i) = fun j => f u j + f v j) →
      (∀ v, f v = (fun _ => 0) → v = (fun _ => 0)) →
      d1 ≤ d2 := by
  intro d1
  induction d1 with
  | zero => intro d2 _ _ _ _; exact Nat.zero_le d2
  | succ d1 ih =>
    intro d2 f hscale hadd hinj
    let e0 : Fin (d1 + 1) → K := fun i => if i.val = 0 then 1 else 0
    let v0 := f e0
    have hv0_nz : v0 ≠ (fun _ => 0) := by
      intro h0
      have he0 := hinj e0 h0
      have h00 := congrFun he0 ⟨0, by omega⟩
      simp [e0] at h00
      exact k_one_ne_zero h00
    cases hfind : finFindNz v0 with
    | none =>
      exfalso; apply hv0_nz
      funext j; exact finFindNz_none v0 hfind j
    | some j0 =>
      have hj0 : v0 j0 ≠ 0 := finFindNz_some v0 hfind
      have hd2_pos : 0 < d2 := Nat.lt_of_le_of_lt (Nat.zero_le _) j0.isLt
      let d2' := d2 - 1
      have hd2 : d2 = d2' + 1 := by omega
      let ins : Fin d2' → Fin d2 := fun t =>
        if t.val < j0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
      let lift : (Fin d1 → K) → (Fin (d1 + 1) → K) := fun w i =>
        if hi : i.val = 0 then 0 else w ⟨i.val - 1, by omega⟩
      let g : (Fin d1 → K) → (Fin d2' → K) := fun w t =>
        let fw := f (lift w)
        let c := fw j0 * (v0 j0)⁻¹
        fw (ins t) - c * v0 (ins t)
      have hsub_lin : ∀ (a b : Fin (d1 + 1) → K),
          f (fun i => a i - b i) = fun j => f a j - f b j := by
        intro a b
        have hneg : ∀ x, f (fun i => -x i) = fun j => -f x j := by
          intro x
          have h := hscale (-1) x
          funext j
          have hj := congrFun h j
          simpa using hj
        have hsum := hadd a (fun i => -b i)
        funext j
        have hj := congrFun hsum j
        rw [hneg b] at hj
        simpa [sub_eq_add_neg] using hj
      have hg_scale : ∀ c w, g (fun i => c * w i) = fun t => c * g w t := by
        intro c w; funext t; dsimp only [g]
        have hlift : lift (fun i => c * w i) = fun i => c * lift w i := by
          funext i; unfold lift; by_cases hi : i.val = 0 <;> simp [hi, mul_zero]
        rw [hlift, hscale]
        simp only [mul_sub, mul_assoc]
      have hg_add : ∀ u w, g (fun i => u i + w i) = fun t => g u t + g w t := by
        intro u w; funext t; dsimp only [g]
        have hlift : lift (fun i => u i + w i) = fun i => lift u i + lift w i := by
          funext i; unfold lift; by_cases hi : i.val = 0 <;> simp [hi, add_zero]
        rw [hlift, hadd]
        simp only [add_mul, sub_eq_add_neg, k_neg_add_dist]
        rw [add_assoc (f (lift u) (ins t)), add_assoc (f (lift u) (ins t)),
            ← add_assoc (f (lift w) (ins t)), add_comm (f (lift w) (ins t)),
            add_assoc, ← add_assoc (f (lift u) (ins t))]
      have hg_inj : ∀ w, g w = (fun _ => 0) → w = (fun _ => 0) := by
        intro w hgw
        let c := f (lift w) j0 * (v0 j0)⁻¹
        have hdiff0 : f (fun i => lift w i - c * e0 i) = (fun _ => 0) := by
          rw [hsub_lin, hscale]
          funext j
          by_cases hj : j = j0
          · subst hj
            dsimp only [c, v0]
            rw [mul_assoc, k_inv_mul hj0, mul_one, sub_self]
          · have hlt : j.val < j0.val ∨ j0.val < j.val := by
              have hne : j.val ≠ j0.val := fun h => hj (Fin.ext h)
              omega
            rcases hlt with h1 | h1
            · have ht : ins ⟨j.val, by omega⟩ = j := Fin.ext (by dsimp [ins]; rw [if_pos h1])
              have hgt := congrFun hgw ⟨j.val, by omega⟩
              dsimp only [g] at hgt
              rw [ht] at hgt
              exact hgt
            · have ht : ins ⟨j.val - 1, by omega⟩ = j := Fin.ext (by
                dsimp [ins]; rw [if_neg (by omega)]; dsimp; omega)
              have hgt := congrFun hgw ⟨j.val - 1, by omega⟩
              dsimp only [g] at hgt
              rw [ht] at hgt
              exact hgt
        have h0 := hinj _ hdiff0
        funext i
        have hi := congrFun h0 ⟨i.val + 1, by omega⟩
        dsimp only [lift, e0] at hi
        rw [dif_neg (by omega), if_neg (by omega), mul_zero, k_sub_zero] at hi
        simp only [Nat.add_sub_cancel] at hi
        exact hi
      have hle := ih d2' g hg_scale hg_add hg_inj
      omega

private def inJordanStep : List Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _ => false
  | a :: rest, off, i, j, r =>
      if off ≤ i ∧ j < off + a ∧ j = i + r then true
      else inJordanStep rest (off + a) i j r

private theorem inJordanStep_bound : ∀ (parts : List Nat) (off i j r : Nat),
    inJordanStep parts off i j r = true →
    off ≤ i ∧ j < off + listSum parts ∧ j = i + r
  | [], _, _, _, _, h => by simp [inJordanStep] at h
  | a :: rest, off, i, j, r, h => by
    unfold inJordanStep at h
    by_cases hc : off ≤ i ∧ j < off + a ∧ j = i + r
    · simp only [listSum]; omega
    · rw [if_neg hc] at h
      have hr := inJordanStep_bound rest (off + a) i j r h
      simp only [listSum]; omega

private theorem inJordanStep_succ : ∀ (parts : List Nat) (off i j r : Nat),
    inJordanStep parts off i j (r + 1) = true ↔
    (0 < j ∧ inJordanStep parts off i (j - 1) r = true ∧ inJordanSuper parts off (j - 1) j = true) := by
  intro parts
  induction parts with
  | nil => intro off i j r; simp [inJordanStep, inJordanSuper]
  | cons a rest ih =>
    intro off i j r
    unfold inJordanStep inJordanSuper
    by_cases hc : off ≤ i ∧ j < off + a ∧ j = i + (r + 1)
    · rw [if_pos hc]
      have h0 : 0 < j := by omega
      have hc1 : off ≤ i ∧ j - 1 < off + a ∧ j - 1 = i + r := by omega
      have hc2 : off ≤ j - 1 ∧ j - 1 + 1 < off + a ∧ j = j - 1 + 1 := by omega
      rw [if_pos hc1, if_pos hc2]
      simp [h0]
    · rw [if_neg hc]
      by_cases hi : i < off + a
      · have hrest1 : inJordanStep rest (off + a) i j (r + 1) = false := by
          cases hs : inJordanStep rest (off + a) i j (r + 1)
          · rfl
          · have hb := inJordanStep_bound rest (off + a) i j (r + 1) hs; omega
        have hrest2 : inJordanStep rest (off + a) i (j - 1) r = false := by
          cases hs : inJordanStep rest (off + a) i (j - 1) r
          · rfl
          · have hb := inJordanStep_bound rest (off + a) i (j - 1) r hs; omega
        rw [hrest1]
        constructor
        · intro h; simp at h
        · rintro ⟨h0, h1, h2⟩
          by_cases hc1 : off ≤ i ∧ j - 1 < off + a ∧ j - 1 = i + r
          · rw [if_pos hc1] at h1
            by_cases hc2 : off ≤ j - 1 ∧ j - 1 + 1 < off + a ∧ j = j - 1 + 1
            · omega
            · rw [if_neg hc2] at h2
              have hb := inJordanSuper_bound rest (off + a) (j - 1) j h2
              omega
          · rw [if_neg hc1, hrest2] at h1; simp at h1
      · have hc1 : ¬ (off ≤ i ∧ j - 1 < off + a ∧ j - 1 = i + r) := by omega
        rw [if_neg hc1]
        by_cases hc2 : off ≤ j - 1 ∧ j - 1 + 1 < off + a ∧ j = j - 1 + 1
        · rw [if_pos hc2]
          constructor
          · intro h
            have hb := inJordanStep_bound rest (off + a) i j (r + 1) h
            omega
          · rintro ⟨_, h1, _⟩
            have hb := inJordanStep_bound rest (off + a) i (j - 1) r h1
            omega
        · rw [if_neg hc2]
          exact ih (off + a) i j r

private theorem jordanMat_pow_eval {n : Nat} {K : Type} [Field K] (lam : Partition n)
    (r : Nat) (i j : Fin n) :
    matPow (jordanMat (K := K) lam) r i j =
      if inJordanStep lam.val 0 i.val j.val r then 1 else 0 := by
  induction r generalizing i j with
  | zero =>
    unfold matPow matId
    have heq : inJordanStep lam.val 0 i.val j.val 0 = decide (i = j) := by
      have hgen : ∀ (parts : List Nat) (off : Nat),
          off ≤ i.val → i.val < off + listSum parts →
          inJordanStep parts off i.val j.val 0 = decide (i.val = j.val) := by
        intro parts
        induction parts with
        | nil => intro off h1 h2; simp [listSum] at h2; omega
        | cons a rest ih =>
          intro off h1 h2
          unfold inJordanStep
          by_cases ha : i.val < off + a
          · by_cases hij : i.val = j.val
            · rw [if_pos (by omega), decide_eq_true hij]
            · rw [if_neg (by omega), decide_eq_false hij]
              cases hs : inJordanStep rest (off + a) i.val j.val 0
              · rfl
              · have hb := inJordanStep_bound rest (off + a) i.val j.val 0 hs; omega
          · rw [if_neg (by omega)]
            simp only [listSum] at h2
            exact ih (off + a) (by omega) (by omega)
      rw [hgen lam.val 0 (Nat.zero_le _) (by rw [Nat.zero_add, lam.2.2]; exact i.isLt)]
      by_cases hij : i = j
      · simp [hij]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hne]
    rw [heq]
    by_cases hij : i = j <;> simp [hij]
  | succ r ih =>
    change matMul (matPow (jordanMat (K := K) lam) r) (jordanMat lam) i j = _
    unfold matMul
    by_cases hk : i.val + r < n
    · rw [finSum_single ⟨i.val + r, hk⟩]
      · rw [ih i ⟨i.val + r, hk⟩]
        unfold jordanMat
        have hstep := inJordanStep_succ lam.val 0 i.val j.val r
        by_cases hres : inJordanStep lam.val 0 i.val j.val (r + 1) = true
        · rw [if_pos hres]
          have hs := hstep.mp hres
          have hsub : j.val - 1 = i.val + r := by
            have hb := inJordanStep_bound lam.val 0 i.val (j.val - 1) r hs.2.1; omega
          rw [hsub] at hs
          rw [if_pos hs.2.1, if_pos hs.2.2, one_mul]
        · have hfalse : inJordanStep lam.val 0 i.val j.val (r + 1) = false := by
            cases h : inJordanStep lam.val 0 i.val j.val (r + 1)
            · rfl
            · exact False.elim (hres h)
          rw [hfalse]
          simp only [Bool.false_eq_true, ite_false]
          by_cases h1 : inJordanStep lam.val 0 i.val (i.val + r) r = true
          · simp only [h1, ite_true, one_mul]
            by_cases h2 : inJordanSuper lam.val 0 (i.val + r) j.val = true
            · exfalso; apply hres; apply hstep.mpr
              have hb2 := inJordanSuper_bound lam.val 0 (i.val + r) j.val h2
              have h0 : 0 < j.val := by omega
              have hsub : j.val - 1 = i.val + r := by omega
              rw [hsub]; exact ⟨h0, h1, h2⟩
            · have hf2 : inJordanSuper lam.val 0 (i.val + r) j.val = false := by
                cases h : inJordanSuper lam.val 0 (i.val + r) j.val
                · rfl
                · exact False.elim (h2 h)
              rw [hf2]; simp
          · have hf1 : inJordanStep lam.val 0 i.val (i.val + r) r = false := by
              cases h : inJordanStep lam.val 0 i.val (i.val + r) r
              · rfl
              · exact False.elim (h1 h)
            rw [hf1]; simp
      · intro k hkne
        rw [ih i k]
        cases hs : inJordanStep lam.val 0 i.val k.val r
        · simp
        · exfalso; apply hkne
          have hb := inJordanStep_bound lam.val 0 i.val k.val r hs
          exact Fin.ext hb.2.2
    · have hfalse : inJordanStep lam.val 0 i.val j.val (r + 1) = false := by
        cases h : inJordanStep lam.val 0 i.val j.val (r + 1)
        · rfl
        · have hb := inJordanStep_bound lam.val 0 i.val j.val (r + 1) h
          have hsum := lam.2.2
          omega
      rw [hfalse, finSum_congr (g := fun _ => 0), finSum_zero]
      · simp
      · intro k
        rw [ih i k]
        cases hs : inJordanStep lam.val 0 i.val k.val r
        · simp
        · exfalso; apply hk
          have hb := inJordanStep_bound lam.val 0 i.val k.val r hs
          omega

private theorem jordanMat_pow_n_zero {n : Nat} {K : Type} [Field K] (lam : Partition n) :
    matPow (jordanMat (K := K) lam) n = matZero := by
  funext i j
  rw [jordanMat_pow_eval]
  cases hs : inJordanStep lam.val 0 i.val j.val n
  · rfl
  · exfalso
    have hb := inJordanStep_bound lam.val 0 i.val j.val n hs
    have hsum := lam.2.2
    omega

private def nullityCount : List Nat → Nat → Nat
  | [], _ => 0
  | a :: rest, r => min a r + nullityCount rest r

private def inKerBlock : List Nat → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | a :: rest, off, r, j =>
      if off ≤ j ∧ j < off + a then decide (j < off + r)
      else inKerBlock rest (off + a) r j

private def embedKer {K : Type} [Field K] : ∀ (parts : List Nat) (_off r total : Nat),
    (Fin (nullityCount parts r) → K) → (Fin total → K)
  | [], _, _, _, _ => fun _ => 0
  | a :: rest, off, r, total, f => fun j =>
      if _hj : off ≤ j.val ∧ j.val < off + a then
        if hlt : j.val - off < min a r then
          f ⟨j.val - off, Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩
        else 0
      else
        embedKer rest (off + a) r total (fun t => f ⟨min a r + t.val, Nat.add_lt_add_left t.isLt _⟩) j

private def projKer {K : Type} [Field K] : ∀ (parts : List Nat) (_off r total : Nat),
    (Fin total → K) → (Fin (nullityCount parts r) → K)
  | [], _, _, _, _ => fun t => Fin.elim0 t
  | a :: rest, off, r, total, v => fun t =>
      if ht : t.val < min a r then
        if hbound : off + t.val < total then v ⟨off + t.val, hbound⟩ else 0
      else
        projKer rest (off + a) r total v ⟨t.val - min a r, by
          have htlt : t.val < min a r + nullityCount rest r := t.isLt
          omega⟩

private theorem projKer_congr {K : Type} [Field K] :
    ∀ (parts : List Nat) (off r total : Nat) (v w : Fin total → K),
      (∀ j : Fin total, off ≤ j.val → j.val < off + listSum parts → v j = w j) →
      projKer parts off r total v = projKer parts off r total w := by
  intro parts
  induction parts with
  | nil => intro _ _ _ _ _ _; funext t; exact Fin.elim0 t
  | cons a rest ih =>
    intro off r total v w hvw
    funext t
    have hmin1 := Nat.min_le_left a r
    have htlt : t.val < min a r + nullityCount rest r := t.isLt
    simp only [projKer]
    by_cases ht : t.val < min a r
    · simp only [dif_pos ht]
      by_cases hbound : off + t.val < total
      · simp only [dif_pos hbound]
        apply hvw
        · dsimp; omega
        · dsimp; simp only [listSum]; omega
      · simp only [dif_neg hbound]
    · simp only [dif_neg ht]
      have hsub := ih (off + a) r total v w (fun j h1 h2 => by
        apply hvw j (by omega); simp only [listSum]; omega)
      exact congrFun hsub ⟨t.val - min a r, by omega⟩

private theorem proj_embed_ker {K : Type} [Field K] :
    ∀ (parts : List Nat) (off r total : Nat), off + listSum parts ≤ total →
      ∀ (f : Fin (nullityCount parts r) → K),
      projKer parts off r total (embedKer parts off r total f) = f := by
  intro parts
  induction parts with
  | nil => intro _ _ _ _ _; funext t; exact Fin.elim0 t
  | cons a rest ih =>
    intro off r total hsum f
    funext t
    have hmin1 := Nat.min_le_left a r
    have htlt : t.val < min a r + nullityCount rest r := t.isLt
    simp only [projKer]
    by_cases ht : t.val < min a r
    · have hbound : off + t.val < total := by simp only [listSum] at hsum; omega
      rw [dif_pos ht, dif_pos hbound]
      simp only [embedKer]
      rw [dif_pos (by omega), dif_pos (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    · rw [dif_neg ht]
      have hsum_rest : (off + a) + listSum rest ≤ total := by simp only [listSum] at hsum; omega
      have hcongr := projKer_congr rest (off + a) r total
        (embedKer (a :: rest) off r total f)
        (embedKer rest (off + a) r total (fun s => f ⟨min a r + s.val, Nat.add_lt_add_left s.isLt _⟩))
        (fun j hj1 _ => by simp only [embedKer]; rw [dif_neg (by omega)])
      rw [hcongr, ih (off + a) r total hsum_rest]
      congr 1; exact Fin.ext (by dsimp; omega)

private theorem embed_scale {K : Type} [Field K] :
    ∀ (parts : List Nat) (off r total : Nat) (c : K) (f : Fin (nullityCount parts r) → K),
      embedKer parts off r total (fun t => c * f t) = fun j => c * embedKer parts off r total f j := by
  intro parts
  induction parts with
  | nil => intro _ _ _ c f; funext j; simp [embedKer, mul_zero]
  | cons a rest ih =>
    intro off r total c f
    funext j
    simp only [embedKer]
    by_cases hj : off ≤ j.val ∧ j.val < off + a
    · simp only [dif_pos hj]
      by_cases hlt : j.val - off < min a r
      · simp only [dif_pos hlt]
      · simp only [dif_neg hlt, mul_zero]
    · simp only [dif_neg hj]
      exact congrFun (ih (off + a) r total c (fun t => f ⟨min a r + t.val, Nat.add_lt_add_left t.isLt _⟩)) j

private theorem embed_add {K : Type} [Field K] :
    ∀ (parts : List Nat) (off r total : Nat) (f g : Fin (nullityCount parts r) → K),
      embedKer parts off r total (fun t => f t + g t) =
        fun j => embedKer parts off r total f j + embedKer parts off r total g j := by
  intro parts
  induction parts with
  | nil => intro _ _ _ f g; funext j; simp [embedKer, add_zero]
  | cons a rest ih =>
    intro off r total f g
    funext j
    simp only [embedKer]
    by_cases hj : off ≤ j.val ∧ j.val < off + a
    · simp only [dif_pos hj]
      by_cases hlt : j.val - off < min a r
      · simp only [dif_pos hlt]
      · simp only [dif_neg hlt, add_zero]
    · simp only [dif_neg hj]
      exact congrFun (ih (off + a) r total
        (fun t => f ⟨min a r + t.val, Nat.add_lt_add_left t.isLt _⟩)
        (fun t => g ⟨min a r + t.val, Nat.add_lt_add_left t.isLt _⟩)) j

private theorem proj_scale {K : Type} [Field K] :
    ∀ (parts : List Nat) (off r total : Nat) (c : K) (v : Fin total → K),
      projKer parts off r total (fun j => c * v j) = fun t => c * projKer parts off r total v t := by
  intro parts
  induction parts with
  | nil => intro _ _ _ _ _; funext t; exact Fin.elim0 t
  | cons a rest ih =>
    intro off r total c v
    funext t
    have hmin1 := Nat.min_le_left a r
    have htlt : t.val < min a r + nullityCount rest r := t.isLt
    simp only [projKer]
    by_cases ht : t.val < min a r
    · simp only [dif_pos ht]
      by_cases hbound : off + t.val < total
      · simp only [dif_pos hbound]
      · simp only [dif_neg hbound, mul_zero]
    · simp only [dif_neg ht]
      exact congrFun (ih (off + a) r total c v) ⟨t.val - min a r, by omega⟩

private theorem proj_add {K : Type} [Field K] :
    ∀ (parts : List Nat) (off r total : Nat) (u v : Fin total → K),
      projKer parts off r total (fun j => u j + v j) =
        fun t => projKer parts off r total u t + projKer parts off r total v t := by
  intro parts
  induction parts with
  | nil => intro _ _ _ _ _; funext t; exact Fin.elim0 t
  | cons a rest ih =>
    intro off r total u v
    funext t
    have htlt : t.val < min a r + nullityCount rest r := t.isLt
    simp only [projKer]
    by_cases ht : t.val < min a r
    · simp only [dif_pos ht]
      by_cases hbound : off + t.val < total
      · simp only [dif_pos hbound]
      · simp only [dif_neg hbound, add_zero]
    · simp only [dif_neg ht]
      exact congrFun (ih (off + a) r total u v) ⟨t.val - min a r, by omega⟩

private theorem inKerBlock_embed_false {K : Type} [Field K] :
    ∀ (parts : List Nat) (off r total : Nat) (f : Fin (nullityCount parts r) → K)
      (j : Fin total),
      inKerBlock parts off r j.val = false → embedKer parts off r total f j = 0 := by
  intro parts
  induction parts with
  | nil => intro _ _ _ _ _ _; rfl
  | cons a rest ih =>
    intro off r total f j hf
    unfold inKerBlock at hf
    unfold embedKer
    by_cases hj : off ≤ j.val ∧ j.val < off + a
    · rw [if_pos hj] at hf
      have hfalse : ¬ (j.val < off + r) := by
        intro hlt; rw [decide_eq_true hlt] at hf; simp at hf
      have hmin2 := Nat.min_le_right a r
      rw [dif_pos hj, dif_neg (by omega)]
    · rw [if_neg hj] at hf
      rw [dif_neg hj]
      exact ih (off + a) r total _ j hf

private theorem embed_proj_ker {K : Type} [Field K] :
    ∀ (parts : List Nat) (off r total : Nat) (_hsum : off + listSum parts ≤ total)
      (v : Fin total → K),
      (∀ j : Fin total, off ≤ j.val → j.val < off + listSum parts →
        inKerBlock parts off r j.val = false → v j = 0) →
      ∀ j : Fin total, off ≤ j.val → j.val < off + listSum parts →
        embedKer parts off r total (projKer parts off r total v) j = v j := by
  intro parts
  induction parts with
  | nil => intro _ _ _ _ _ _ j _ h2; simp [listSum] at h2; omega
  | cons a rest ih =>
    intro off r total hsum v hv j hj1 hj2
    have hmin1 := Nat.min_le_left a r
    have hmin2 := Nat.min_le_right a r
    unfold embedKer
    by_cases hja : off ≤ j.val ∧ j.val < off + a
    · rw [dif_pos hja]
      by_cases hlt : j.val - off < min a r
      · rw [dif_pos hlt]
        unfold projKer
        have hjlt : j.val < total := j.isLt
        rw [dif_pos hlt, dif_pos (by dsimp; omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
      · rw [dif_neg hlt]
        symm; apply hv j hj1 hj2
        unfold inKerBlock; rw [if_pos hja, decide_eq_false (by omega)]
    · rw [dif_neg hja]
      have hsum_rest : (off + a) + listSum rest ≤ total := by simp only [listSum] at hsum; omega
      have h1 : off + a ≤ j.val := by omega
      have h2 : j.val < (off + a) + listSum rest := by simp only [listSum] at hj2; omega
      have hproj : (fun t : Fin (nullityCount rest r) =>
          projKer (a :: rest) off r total v ⟨min a r + t.val, Nat.add_lt_add_left t.isLt _⟩) =
          projKer rest (off + a) r total v := by
        funext t
        conv => lhs; unfold projKer
        have htlt : min a r + t.val < min a r + nullityCount rest r := Nat.add_lt_add_left t.isLt _
        rw [dif_neg (by dsimp; omega)]
        congr 1; exact Fin.ext (by dsimp only; exact Nat.add_sub_cancel_left (min a r) t.val)
      rw [hproj]
      exact ih (off + a) r total hsum_rest v (fun k hk1 hk2 hkf => by
        apply hv k (by omega) (by simp only [listSum]; omega)
        unfold inKerBlock; rw [if_neg (by omega)]; exact hkf) j h1 h2

private def matMulVec {m n : Nat} {K : Type} [Field K] (A : Fin m → Fin n → K) (v : Fin n → K) :
    Fin m → K :=
  fun i => finSum (fun j : Fin n => A i j * v j)

private theorem matMulVec_assoc {m p n : Nat} {K : Type} [Field K]
    (A : Fin m → Fin p → K) (B : Fin p → Fin n → K) (v : Fin n → K) :
    matMulVec (fun i j => finSum (fun k => A i k * B k j)) v = matMulVec A (matMulVec B v) := by
  funext i; unfold matMulVec
  trans (finSum (fun j => finSum (fun k => (A i k * B k j) * v j)))
  · apply finSum_congr; intro j; exact (finSum_mul_right _ _).symm
  rw [finSum_swap]
  apply finSum_congr; intro k
  trans (finSum (fun j => A i k * (B k j * v j)))
  · apply finSum_congr; intro j; exact mul_assoc _ _ _
  exact finSum_mul_left _ _

private theorem matMulVec_matMul {n : Nat} {K : Type} [Field K]
    (A B : Mat n K) (v : Fin n → K) :
    matMulVec (matMul A B) v = matMulVec A (matMulVec B v) :=
  matMulVec_assoc A B v

private theorem matMulVec_id {n : Nat} {K : Type} [Field K] (v : Fin n → K) :
    matMulVec (matId (n := n) (K := K)) v = v := by
  funext i; unfold matMulVec matId
  rw [finSum_single i]; simp
  intro j hj; rw [if_neg hj.symm, zero_mul]

private theorem matMulVec_scale {m n : Nat} {K : Type} [Field K] (A : Fin m → Fin n → K)
    (c : K) (v : Fin n → K) :
    matMulVec A (fun j => c * v j) = fun i => c * matMulVec A v i := by
  funext i; unfold matMulVec
  rw [← finSum_mul_left]
  apply finSum_congr; intro j
  rw [← mul_assoc, mul_comm (A i j) c, mul_assoc]

private theorem matMulVec_add {m n : Nat} {K : Type} [Field K] (A : Fin m → Fin n → K)
    (u v : Fin n → K) :
    matMulVec A (fun j => u j + v j) = fun i => matMulVec A u i + matMulVec A v i := by
  funext i; unfold matMulVec
  rw [← finSum_add]
  apply finSum_congr; intro j
  exact mul_add _ _ _

private theorem jordanMat_ker_iff {n : Nat} {K : Type} [Field K] (lam : Partition n)
    (r : Nat) (v : Fin n → K) :
    matMulVec (matPow (jordanMat (K := K) lam) r) v = (fun _ => 0) ↔
    ∀ j : Fin n, inKerBlock lam.val 0 r j.val = false → v j = 0 := by
  have heval : ∀ i : Fin n,
      matMulVec (matPow (jordanMat (K := K) lam) r) v i =
      if h : i.val + r < n then
        if inJordanStep lam.val 0 i.val (i.val + r) r then v ⟨i.val + r, h⟩ else 0
      else 0 := by
    intro i
    unfold matMulVec
    by_cases h : i.val + r < n
    · rw [dif_pos h, finSum_single ⟨i.val + r, h⟩]
      · rw [jordanMat_pow_eval]
        cases inJordanStep lam.val 0 i.val (i.val + r) r <;> simp [one_mul, zero_mul]
      · intro j hj
        rw [jordanMat_pow_eval]
        cases hs : inJordanStep lam.val 0 i.val j.val r
        · simp
        · exfalso; apply hj
          have hb := inJordanStep_bound lam.val 0 i.val j.val r hs
          exact Fin.ext hb.2.2
    · rw [dif_neg h, finSum_congr (g := fun _ => 0), finSum_zero]
      intro j
      rw [jordanMat_pow_eval]
      cases hs : inJordanStep lam.val 0 i.val j.val r
      · simp
      · exfalso; apply h
        have hb := inJordanStep_bound lam.val 0 i.val j.val r hs
        have hsum := lam.2.2
        omega
  have hlink : ∀ j : Fin n,
      inKerBlock lam.val 0 r j.val = false ↔
      (r ≤ j.val ∧ inJordanStep lam.val 0 (j.val - r) j.val r = true) := by
    intro j
    have hgen : ∀ (parts : List Nat) (off : Nat),
        off ≤ j.val → j.val < off + listSum parts →
        (inKerBlock parts off r j.val = false ↔
          (off + r ≤ j.val ∧ inJordanStep parts off (j.val - r) j.val r = true)) := by
      intro parts
      induction parts with
      | nil => intro off h1 h2; simp [listSum] at h2; omega
      | cons a rest ih =>
        intro off h1 h2
        unfold inKerBlock inJordanStep
        by_cases hja : off ≤ j.val ∧ j.val < off + a
        · rw [if_pos hja]
          by_cases hjr : j.val < off + r
          · rw [decide_eq_true hjr]
            constructor
            · intro h; simp at h
            · rintro ⟨hge, _⟩; omega
          · rw [decide_eq_false hjr]
            have hc : off ≤ j.val - r ∧ j.val < off + a ∧ j.val = j.val - r + r := by omega
            rw [if_pos hc]
            simp; omega
        · rw [if_neg hja]
          have hnot : ¬ (off ≤ j.val - r ∧ j.val < off + a ∧ j.val = j.val - r + r) := by omega
          rw [if_neg hnot]
          simp only [listSum] at h2
          have hih := ih (off + a) (by omega) (by omega)
          constructor
          · intro h; have ⟨hr, hst⟩ := hih.mp h; exact ⟨by omega, hst⟩
          · rintro ⟨hr, hst⟩
            have hb := inJordanStep_bound rest (off + a) (j.val - r) j.val r hst
            exact hih.mpr ⟨by omega, hst⟩
    have h0 := hgen lam.val 0 (Nat.zero_le _) (by rw [Nat.zero_add, lam.2.2]; exact j.isLt)
    simpa [Nat.zero_add] using h0
  constructor
  · intro hker j hjf
    have ⟨hr, hstep⟩ := (hlink j).mp hjf
    have hi := congrFun hker ⟨j.val - r, by omega⟩
    rw [heval ⟨j.val - r, by omega⟩] at hi
    have hlt : j.val - r + r < n := by omega
    rw [dif_pos hlt] at hi
    have hsub : j.val - r + r = j.val := by omega
    simp only [hsub] at hi
    rw [hstep, if_pos rfl] at hi
    exact hi
  · intro hv
    funext i
    rw [heval i]
    by_cases h : i.val + r < n
    · rw [dif_pos h]
      cases hs : inJordanStep lam.val 0 i.val (i.val + r) r
      · rfl
      · simp only [ite_true]
        apply hv ⟨i.val + r, h⟩
        exact (hlink ⟨i.val + r, h⟩).mpr ⟨by dsimp; omega, by
          have hsub : i.val + r - r = i.val := by omega
          rw [hsub]; exact hs⟩
    · rw [dif_neg h]

private theorem nullityCount_eq_imp_eq :
    ∀ (p1 p2 : List Nat), IsDescPos p1 → IsDescPos p2 →
      (∀ r : Nat, nullityCount p1 r = nullityCount p2 r) → p1 = p2 := by
  intro p1
  induction p1 with
  | nil =>
    intro p2 _ hp2 hnull
    cases p2 with
    | nil => rfl
    | cons b r2 =>
      exfalso
      have h1 := hnull 1
      have hb : 0 < b := by
        cases r2 <;> simp [IsDescPos] at hp2 <;> omega
      simp [nullityCount] at h1
      omega
  | cons a r1 ih =>
    intro p2 hp1 hp2 hnull
    cases p2 with
    | nil =>
      exfalso
      have h1 := hnull 1
      have ha : 0 < a := by
        cases r1 <;> simp [IsDescPos] at hp1 <;> omega
      simp [nullityCount] at h1
      omega
    | cons b r2 =>
      have hstep_le : ∀ (parts : List Nat) (r : Nat),
          IsDescPos parts → (∀ x, x ∈ parts → x ≤ r) →
          nullityCount parts (r + 1) = nullityCount parts r := by
        intro parts
        induction parts with
        | nil => intro r _ _; rfl
        | cons x xs ihx =>
          intro r hxs hle
          simp only [nullityCount]
          have hx : x ≤ r := hle x (by simp)
          have hmin : min x (r + 1) = min x r := by omega
          rw [hmin, ihx r (by cases xs <;> simp [IsDescPos] at hxs ⊢; exact hxs.2.2) (fun y hy => hle y (by simp [hy]))]
      have hstep_ge : ∀ (x : Nat) (xs : List Nat) (r : Nat),
          r < x → nullityCount (x :: xs) (r + 1) ≥ nullityCount (x :: xs) r + 1 := by
        intro x xs r hrx
        simp only [nullityCount]
        have hmono : ∀ (ys : List Nat), nullityCount ys r ≤ nullityCount ys (r + 1) := by
          intro ys; induction ys with
          | nil => simp [nullityCount]
          | cons y ys ihy => simp only [nullityCount]; omega
        have := hmono xs
        omega
      have ha_all : ∀ x, x ∈ a :: r1 → x ≤ a := by
        clear ih hnull hp2
        induction r1 generalizing a with
        | nil => intro x hx; simp at hx; omega
        | cons a2 r1' ihr =>
          intro x hx
          simp only [IsDescPos] at hp1
          rcases List.mem_cons.mp hx with rfl | hx2
          · exact Nat.le_refl _
          · have := ihr a2 hp1.2.2 x hx2
            omega
      have hb_all : ∀ x, x ∈ b :: r2 → x ≤ b := by
        clear ih hnull hp1
        induction r2 generalizing b with
        | nil => intro x hx; simp at hx; omega
        | cons b2 r2' ihr =>
          intro x hx
          simp only [IsDescPos] at hp2
          rcases List.mem_cons.mp hx with rfl | hx2
          · exact Nat.le_refl _
          · have := ihr b2 hp2.2.2 x hx2
            omega
      have hab : a = b := by
        by_cases hlt : a < b
        · exfalso
          have h1 := hstep_le (a :: r1) a hp1 ha_all
          have h2 := hstep_ge b r2 a hlt
          have hn1 := hnull a
          have hn2 := hnull (a + 1)
          omega
        · by_cases hgt : b < a
          · exfalso
            have h1 := hstep_le (b :: r2) b hp2 hb_all
            have h2 := hstep_ge a r1 b hgt
            have hn1 := hnull b
            have hn2 := hnull (b + 1)
            omega
          · omega
      subst hab
      congr 1
      apply ih r2
      · cases r1 <;> simp [IsDescPos] at hp1 ⊢; exact hp1.2.2
      · cases r2 <;> simp [IsDescPos] at hp2 ⊢; exact hp2.2.2
      · intro r
        have hr := hnull r
        simp only [nullityCount] at hr
        omega

private theorem jordan_unique {n : Nat} {K : Type} [Field K] [DecidableEq K]
    (lam mu : Partition n) (hconj : IsConj (jordanMat (K := K) mu) (jordanMat (K := K) lam)) :
    mu = lam := by
  have hle : ∀ (A B : Partition n),
      IsConj (jordanMat (K := K) A) (jordanMat (K := K) B) →
      ∀ r : Nat, nullityCount A.val r ≤ nullityCount B.val r := by
    intro A B ⟨P, Q, hPQ, hQP, hPAQ⟩ r
    let f : (Fin (nullityCount A.val r) → K) → (Fin (nullityCount B.val r) → K) :=
      fun u => projKer B.val 0 r n (matMulVec P (embedKer A.val 0 r n u))
    apply linInj_le_dim (nullityCount A.val r) (nullityCount B.val r) f
    · intro c u; dsimp only [f]
      rw [embed_scale]
      have hs := matMulVec_scale P c (embedKer A.val 0 r n u)
      rw [hs, proj_scale]
    · intro u v; dsimp only [f]
      rw [embed_add]
      have ha := matMulVec_add P (embedKer A.val 0 r n u) (embedKer A.val 0 r n v)
      rw [ha, proj_add]
    · intro u hu
      have hkerA : matMulVec (matPow (jordanMat (K := K) A) r) (embedKer A.val 0 r n u) =
          (fun _ => 0) := by
        rw [jordanMat_ker_iff]
        intro j hjf
        exact inKerBlock_embed_false A.val 0 r n u j hjf
      have hpow : matPow (jordanMat (K := K) B) r =
          matMul P (matMul (matPow (jordanMat (K := K) A) r) Q) := by
        rw [← hPAQ, matPow_conj P Q (jordanMat A) hPQ hQP r]
      have hkerB : matMulVec (matPow (jordanMat (K := K) B) r) (matMulVec P (embedKer A.val 0 r n u)) =
          (fun _ => 0) := by
        rw [hpow, matMulVec_matMul, matMulVec_matMul]
        have hQP_vec : matMulVec Q (matMulVec P (embedKer A.val 0 r n u)) = embedKer A.val 0 r n u := by
          rw [← matMulVec_matMul, hQP, matMulVec_id]
        rw [hQP_vec, hkerA]
        funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
      have hB_vanish := (jordanMat_ker_iff B r _).mp hkerB
      have hsumB : 0 + listSum B.val ≤ n := by rw [Nat.zero_add]; exact Nat.le_of_eq B.2.2
      have hsumA : 0 + listSum A.val ≤ n := by rw [Nat.zero_add]; exact Nat.le_of_eq A.2.2
      have hep : embedKer B.val 0 r n (projKer B.val 0 r n (matMulVec P (embedKer A.val 0 r n u))) =
          matMulVec P (embedKer A.val 0 r n u) := by
        funext j
        apply embed_proj_ker B.val 0 r n hsumB _ (fun k _ _ hkf => hB_vanish k hkf) j (Nat.zero_le _)
        rw [Nat.zero_add, B.2.2]; exact j.isLt
      have hu_eq : projKer B.val 0 r n (matMulVec P (embedKer A.val 0 r n u)) = (fun _ => 0) := hu
      rw [hu_eq] at hep
      have hzero_emb : ∀ (parts : List Nat) (off r total : Nat),
          embedKer (K := K) parts off r total (fun _ => 0) = (fun _ => 0) := by
        intro parts
        induction parts with
        | nil => intro _ _ _; rfl
        | cons a rest ih =>
          intro off r total; funext j; unfold embedKer
          by_cases hj : off ≤ j.val ∧ j.val < off + a
          · rw [dif_pos hj]; split <;> rfl
          · rw [dif_neg hj]; exact congrFun (ih (off + a) r total) j
      have hP0 : matMulVec P (embedKer A.val 0 r n u) = (fun _ => 0) := by
        rw [← hep, hzero_emb]
      have hEmb0 : embedKer A.val 0 r n u = (fun _ => 0) := by
        calc embedKer A.val 0 r n u
            = matMulVec Q (matMulVec P (embedKer A.val 0 r n u)) := by
                rw [← matMulVec_matMul, hQP, matMulVec_id]
          _ = matMulVec Q (fun _ => 0) := by rw [hP0]
          _ = (fun _ => 0) := by
                funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
      have hproj := congrArg (projKer A.val 0 r n) hEmb0
      rw [proj_embed_ker A.val 0 r n hsumA] at hproj
      rw [hproj]
      have hzero_proj : ∀ (parts : List Nat) (off r total : Nat),
          projKer (K := K) parts off r total (fun _ => 0) = (fun _ => 0) := by
        intro parts
        induction parts with
        | nil => intro _ _ _; funext t; exact Fin.elim0 t
        | cons a rest ih =>
          intro off r total; funext t; unfold projKer
          by_cases ht : t.val < min a r
          · rw [dif_pos ht]; split <;> rfl
          · rw [dif_neg ht]; exact congrFun (ih (off + a) r total) _
      exact hzero_proj A.val 0 r n
  apply Subtype.ext
  exact nullityCount_eq_imp_eq mu.val lam.val mu.2.1 lam.2.1 (fun r =>
    Nat.le_antisymm (hle mu lam hconj r) (hle lam mu (isConj_symm hconj) r))

/-! ## Section 5b: Constructive Jordan Existence -/

private theorem finSum_neg_dist {n : Nat} {K : Type} [Field K] (f : Fin n → K) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => simp [finSum, neg_zero]
  | succ m ih => simp only [finSum, k_neg_add_dist]; rw [ih]

private def rectMul {m p n : Nat} {K : Type} [Field K]
    (A : Fin m → Fin p → K) (B : Fin p → Fin n → K) : Fin m → Fin n → K :=
  fun i j => finSum (fun k : Fin p => A i k * B k j)

private def stdBasis {n : Nat} {K : Type} [Field K] (j : Fin n) : Fin n → K :=
  fun i => if i = j then 1 else 0

private theorem matMulVec_rectMul {m p n : Nat} {K : Type} [Field K]
    (A : Fin m → Fin p → K) (B : Fin p → Fin n → K) (v : Fin n → K) :
    matMulVec (rectMul A B) v = matMulVec A (matMulVec B v) :=
  matMulVec_assoc A B v

private theorem rectMul_assoc {m p q n : Nat} {K : Type} [Field K]
    (A : Fin m → Fin p → K) (B : Fin p → Fin q → K) (C : Fin q → Fin n → K) :
    rectMul (rectMul A B) C = rectMul A (rectMul B C) := by
  funext i j; unfold rectMul
  trans (finSum (fun l => finSum (fun k => (A i k * B k l) * C l j)))
  · apply finSum_congr; intro l; exact (finSum_mul_right _ _).symm
  rw [finSum_swap]
  apply finSum_congr; intro k
  trans (finSum (fun l => A i k * (B k l * C l j)))
  · apply finSum_congr; intro l; exact mul_assoc _ _ _
  exact finSum_mul_left _ _

private theorem rectMul_id_left {m n : Nat} {K : Type} [Field K]
    (A : Fin m → Fin n → K) : rectMul (matId (n := m) (K := K)) A = A := by
  funext i j; unfold rectMul matId
  rw [finSum_single i]; simp
  intro k hk; rw [if_neg hk.symm, zero_mul]

private theorem rectMul_id_right {m n : Nat} {K : Type} [Field K]
    (A : Fin m → Fin n → K) : rectMul A (matId (n := n) (K := K)) = A := by
  funext i j; unfold rectMul matId
  rw [finSum_single j]; simp
  intro k hk; rw [if_neg hk, mul_zero]

private def findNonzeroFin {K : Type} [Field K] [DecidableEq K] :
    ∀ {n : Nat} (v : Fin n → K), Option { i : Fin n // v i ≠ 0 }
  | 0, _ => none
  | n + 1, v =>
      if h0 : v ⟨0, Nat.zero_lt_succ n⟩ ≠ 0 then some ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
      else match findNonzeroFin (fun i : Fin n => v ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) with
        | none => none
        | some ⟨i, hi⟩ => some ⟨⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩, hi⟩

private theorem findNonzeroFin_none {K : Type} [Field K] [DecidableEq K] :
    ∀ {n : Nat} (v : Fin n → K), findNonzeroFin v = none → v = (fun _ => 0)
  | 0, v, _ => by funext i; exact Fin.elim0 i
  | n + 1, v, h => by
      unfold findNonzeroFin at h
      by_cases h0 : v ⟨0, Nat.zero_lt_succ n⟩ ≠ 0
      · rw [dif_pos h0] at h; cases h
      · rw [dif_neg h0] at h
        have h0eq : v ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
          by_cases he : v ⟨0, Nat.zero_lt_succ n⟩ = 0
          · exact he
          · exact False.elim (h0 he)
        cases hf : findNonzeroFin (fun i : Fin n => v ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) with
        | some p => rw [hf] at h; cases h
        | none =>
          have ih := findNonzeroFin_none _ hf
          funext i
          by_cases hi0 : i.val = 0
          · have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
            rw [this, h0eq]
          · have hi' : i.val - 1 < n := by omega
            have hsub : i = ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ := Fin.ext (by dsimp; omega)
            rw [hsub]
            exact congrFun ih ⟨i.val - 1, hi'⟩

private def rectKer {K : Type} [Field K] [DecidableEq K] :
    ∀ {r n : Nat} (C : Fin r → Fin n → K), r < n →
      { v : Fin n → K // v ≠ (fun _ => 0) ∧ matMulVec C v = (fun _ => 0) }
  | 0, n, C, hr =>
      ⟨stdBasis ⟨0, hr⟩,
       fun h => k_one_ne_zero (by have := congrFun h ⟨0, hr⟩; simpa [stdBasis] using this),
       by funext i; exact Fin.elim0 i⟩
  | r + 1, n, C, hr =>
      match h0 : findNonzeroFin (C ⟨0, Nat.zero_lt_succ r⟩) with
      | none =>
          let C' : Fin r → Fin n → K := fun i j => C ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ j
          let res := rectKer C' (by omega)
          ⟨res.1, res.2.1, by
            funext i
            by_cases hi0 : i.val = 0
            · have hi : i = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hi0
              rw [hi]
              have hrow := findNonzeroFin_none _ h0
              unfold matMulVec
              trans (finSum (fun _ : Fin n => (0 : K)))
              · apply finSum_congr; intro j; rw [congrFun hrow j, zero_mul]
              · exact finSum_zero
            · have hi' : i.val - 1 < r := by omega
              have hi : i = ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ := Fin.ext (by dsimp; omega)
              rw [hi]
              exact congrFun res.2.2 ⟨i.val - 1, hi'⟩⟩
      | some ⟨j0, hj0⟩ =>
          let c0 : K := C ⟨0, Nat.zero_lt_succ r⟩ j0
          let del : Fin (n - 1) → Fin n := fun t =>
            if h : t.val < j0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
          let C' : Fin r → Fin (n - 1) → K := fun i t =>
            C ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ (del t) -
            C ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ j0 * c0⁻¹ * C ⟨0, Nat.zero_lt_succ r⟩ (del t)
          let res := rectKer C' (by omega)
          let w := res.1
          let s0 : K := -(c0⁻¹ * finSum (fun t : Fin (n - 1) => C ⟨0, Nat.zero_lt_succ r⟩ (del t) * w t))
          let v : Fin n → K := fun j =>
            if hj : j = j0 then s0
            else if hlt : j.val < j0.val then w ⟨j.val, by omega⟩
            else w ⟨j.val - 1, by omega⟩
          have hv_del : ∀ t : Fin (n - 1), v (del t) = w t := by
            intro t
            dsimp only [v, del]
            by_cases hlt : t.val < j0.val
            · rw [dif_pos hlt]
              have hne : (⟨t.val, by omega⟩ : Fin n) ≠ j0 := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [dif_neg hne, dif_pos (by dsimp; omega)]
            · rw [dif_neg hlt]
              have hne : (⟨t.val + 1, by omega⟩ : Fin n) ≠ j0 := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [dif_neg hne, dif_neg (by dsimp; omega)]
              congr 1
          have hsplit : ∀ (f : Fin n → K),
              finSum f = f j0 + finSum (fun t : Fin (n - 1) => f (del t)) := by
            intro f
            have hj0_lt : j0.val < n := j0.isLt
            obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj0_lt)
            have hrem' : n = j0.val + (1 + rem) := by omega
            have hcast : ∀ {a b : Nat} (hab : a = b) (g : Fin a → K),
                finSum g = finSum (fun i : Fin b => g ⟨i.val, by omega⟩) := by
              intro a b hab g; subst hab; rfl
            rw [hcast hrem' f]
            have hf1 := finSum_split j0.val (1 + rem) (fun i : Fin (j0.val + (1 + rem)) => f ⟨i.val, by omega⟩)
            rw [hf1]
            have hf2 := finSum_split 1 rem (fun k : Fin (1 + rem) => f ⟨j0.val + k.val, by omega⟩)
            rw [hf2]
            have hmid : finSum (fun k : Fin 1 => f ⟨j0.val + k.val, by omega⟩) = f j0 := by
              simp only [finSum, zero_add]
              congr 1
            rw [hmid]
            have hdel_split := finSum_split j0.val rem (fun t : Fin (j0.val + rem) =>
              f (if h : t.val < j0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩))
            have hlen : n - 1 = j0.val + rem := by omega
            have hdel_eq : finSum (fun t : Fin (n - 1) => f (del t)) =
                finSum (fun t : Fin (j0.val + rem) =>
                  f (if h : t.val < j0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩)) := by
              rw [hcast hlen (fun t => f (del t))]
            rw [hdel_eq, hdel_split]
            have hpart1 : finSum (fun i : Fin j0.val =>
                f (if h : i.val < j0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)) =
                finSum (fun i : Fin j0.val => f ⟨i.val, by omega⟩) := by
              apply finSum_congr; intro i; rw [dif_pos i.isLt]
            have hpart2 : finSum (fun j : Fin rem =>
                f (if h : j0.val + j.val < j0.val then ⟨j0.val + j.val, by omega⟩ else ⟨j0.val + j.val + 1, by omega⟩)) =
                finSum (fun k : Fin rem => f ⟨j0.val + (1 + k.val), by omega⟩) := by
              apply finSum_congr; intro k
              rw [dif_neg (by omega)]
              congr 1; exact Fin.ext (by dsimp only; omega)
            rw [hpart1, hpart2]
            dsimp only
            rw [← add_assoc, add_comm (finSum (fun i : Fin j0.val => f ⟨i.val, by omega⟩)) (f j0), add_assoc]
          ⟨v,
           fun hv0 => res.2.1 (funext fun t => by show w t = 0; rw [← hv_del t, congrFun hv0 (del t)]),
           by
             funext i
             unfold matMulVec
             rw [hsplit (fun j => C i j * v j)]
             have hv0 : v j0 = s0 := dif_pos rfl
             rw [hv0]
             have hsum_del : finSum (fun t : Fin (n - 1) => C i (del t) * v (del t)) =
                 finSum (fun t : Fin (n - 1) => C i (del t) * w t) := by
               apply finSum_congr; intro t; rw [hv_del t]
             rw [hsum_del]
             by_cases hi0 : i.val = 0
             · have hi : i = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hi0
               rw [hi]
               dsimp only [s0, c0]
               rw [mul_neg, ← mul_assoc, k_mul_inv hj0, one_mul, neg_add_cancel]
             · have hi' : i.val - 1 < r := by omega
               have hi : i = ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ := Fin.ext (by dsimp; omega)
               rw [hi]
               have hrow := congrFun res.2.2 ⟨i.val - 1, hi'⟩
               unfold matMulVec at hrow
               dsimp only [C'] at hrow
               have hrow2 : finSum (fun t : Fin (n - 1) =>
                   (C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ (del t) * w t) -
                   (C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ j0 * c0⁻¹ *
                     (C ⟨0, Nat.zero_lt_succ r⟩ (del t) * w t))) = 0 := by
                 rw [← hrow]; apply finSum_congr; intro t
                 show _ = (C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ (del t) -
                   C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ j0 * c0⁻¹ *
                     C ⟨0, Nat.zero_lt_succ r⟩ (del t)) * w t
                 rw [sub_mul, mul_assoc (C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ j0 * c0⁻¹)]
               have hsub_sum : finSum (fun t : Fin (n - 1) =>
                   C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ (del t) * w t) -
                   C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ j0 * c0⁻¹ *
                   finSum (fun t : Fin (n - 1) => C ⟨0, Nat.zero_lt_succ r⟩ (del t) * w t) = 0 := by
                 rw [← hrow2, sub_eq_add_neg, ← finSum_mul_left (C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ j0 * c0⁻¹) (fun t => C ⟨0, Nat.zero_lt_succ r⟩ (del t) * w t)]
                 have hnegsum : -(finSum (fun t : Fin (n - 1) =>
                     C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ j0 * c0⁻¹ *
                       (C ⟨0, Nat.zero_lt_succ r⟩ (del t) * w t))) =
                     finSum (fun t : Fin (n - 1) =>
                       -(C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ j0 * c0⁻¹ *
                         (C ⟨0, Nat.zero_lt_succ r⟩ (del t) * w t))) :=
                   (finSum_neg_dist _).symm
                 rw [hnegsum, ← finSum_add]
                 apply finSum_congr; intro t; exact (sub_eq_add_neg _ _).symm
               dsimp only [s0]
               rw [mul_neg, ← mul_assoc]
               have heq : -(C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ j0 * c0⁻¹ *
                   finSum (fun t : Fin (n - 1) => C ⟨0, Nat.zero_lt_succ r⟩ (del t) * w t)) +
                   finSum (fun t : Fin (n - 1) => C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ (del t) * w t) =
                   finSum (fun t : Fin (n - 1) => C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ (del t) * w t) -
                   C ⟨(i.val - 1) + 1, Nat.add_lt_add_right hi' 1⟩ j0 * c0⁻¹ *
                   finSum (fun t : Fin (n - 1) => C ⟨0, Nat.zero_lt_succ r⟩ (del t) * w t) := by
                 rw [add_comm, ← sub_eq_add_neg]
               rw [heq, hsub_sum]⟩

private theorem leftInv_eq_rightInv {n : Nat} {K : Type} [Field K] [DecidableEq K]
    (L B : Mat n K) (hLB : matMul L B = matId) : matMul B L = matId := by
  apply funext; intro i; apply funext; intro j
  suffices h : matMulVec B (matMulVec L (stdBasis j)) = stdBasis j by
    have h1 : matMul B L i j = matMulVec (matMul B L) (stdBasis j) i := by
      unfold matMulVec stdBasis
      rw [finSum_single j]; simp
      intro k hk; rw [if_neg hk, mul_zero]
    rw [h1, matMulVec_matMul, h]; rfl
  let M : Fin n → Fin (n + 1) → K := fun r c =>
    if h : c.val < n then B r ⟨c.val, h⟩ else stdBasis j r
  obtain ⟨u, hu_ne, hu_ker⟩ := rectKer M (Nat.lt_succ_self n)
  let uHead : Fin n → K := fun c => u ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩
  let uLast : K := u ⟨n, Nat.lt_succ_self n⟩
  have hMu : matMulVec B uHead = fun r => -(uLast * stdBasis j r) := by
    funext r
    have hr := congrFun hu_ker r
    unfold matMulVec at hr ⊢
    simp only [finSum] at hr
    have hhead : finSum (fun k : Fin n => M r ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ * u ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
        finSum (fun k : Fin n => B r k * uHead k) := by
      apply finSum_congr; intro k; dsimp only [M, uHead]; rw [dif_pos k.isLt]
    have hlast : M r ⟨n, Nat.lt_succ_self n⟩ * u ⟨n, Nat.lt_succ_self n⟩ = uLast * stdBasis j r := by
      dsimp only [M, uLast]; rw [dif_neg (Nat.lt_irrefl n), mul_comm]
    rw [hhead, hlast] at hr
    have hr2 := congrArg (· + -(uLast * stdBasis j r)) hr
    rw [add_assoc, add_neg_cancel, add_zero, zero_add] at hr2
    exact hr2
  have huLast_ne : uLast ≠ 0 := by
    intro h0
    have hBu : matMulVec B uHead = (fun _ => 0) := by
      rw [hMu]; funext r; rw [h0, zero_mul, neg_zero]
    have huHead0 : uHead = (fun _ => 0) := by
      calc uHead = matMulVec (matMul L B) uHead := by rw [hLB, matMulVec_id]
        _ = matMulVec L (matMulVec B uHead) := matMulVec_matMul L B uHead
        _ = matMulVec L (fun _ => 0) := by rw [hBu]
        _ = (fun _ => 0) := by funext r; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
    apply hu_ne; funext c
    by_cases hc : c.val < n
    · have := congrFun huHead0 ⟨c.val, hc⟩; exact this
    · have hclt : c.val < n + 1 := c.isLt
      have : c = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
      rw [this]; exact h0
  let w : Fin n → K := fun c => -(uLast⁻¹ * uHead c)
  have hBw : matMulVec B w = stdBasis j := by
    have h1 : w = fun c => (-uLast⁻¹) * uHead c := by funext c; dsimp only [w]; rw [neg_mul]
    rw [h1, matMulVec_scale B (-uLast⁻¹) uHead, hMu]
    funext r; rw [mul_neg, neg_mul, neg_neg, ← mul_assoc, k_inv_mul huLast_ne, one_mul]
  calc matMulVec B (matMulVec L (stdBasis j))
      = matMulVec B (matMulVec L (matMulVec B w)) := by rw [hBw]
    _ = matMulVec B (matMulVec (matMul L B) w) := by rw [← matMulVec_matMul L B w]
    _ = matMulVec B w := by rw [hLB, matMulVec_id]
    _ = stdBasis j := hBw

private def rectFactor {K : Type} [Field K] [DecidableEq K] :
    ∀ {m n : Nat} (A : Fin m → Fin n → K),
      Σ' (r : Nat), Σ' (_ : r ≤ n),
      Σ' (B : Fin m → Fin r → K) (C : Fin r → Fin n → K)
         (L : Fin r → Fin m → K) (R : Fin n → Fin r → K),
        rectMul B C = A ∧ rectMul L B = matId ∧ rectMul A R = B
  | _, 0, A =>
      ⟨0, Nat.le_refl 0, (fun _ k => Fin.elim0 k), (fun k _ => Fin.elim0 k),
       (fun k _ => Fin.elim0 k), (fun j _ => Fin.elim0 j),
       ⟨by funext i j; exact Fin.elim0 j,
        by funext i j; exact Fin.elim0 i,
        by funext i j; exact Fin.elim0 j⟩⟩
  | m, n + 1, A =>
      let A' : Fin m → Fin n → K := fun i j => A i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      let a : Fin m → K := fun i => A i ⟨n, Nat.lt_succ_self n⟩
      let ⟨r, hr, B, C', L, R', hBC', hLB, hAR'⟩ := rectFactor A'
      let y : Fin r → K := matMulVec L a
      let v : Fin m → K := fun i => a i - matMulVec B y i
      have hLv : matMulVec L v = (fun _ => 0) := by
        have hv_eq : v = fun i => a i + (-1 : K) * matMulVec B y i := by
          funext i; dsimp only [v]; rw [neg_one_mul, sub_eq_add_neg]
        rw [hv_eq, matMulVec_add, matMulVec_scale, ← matMulVec_rectMul, hLB, matMulVec_id]
        funext i; dsimp only [y]; rw [neg_one_mul, add_neg_cancel]
      match hv : findNonzeroFin v with
      | none =>
          have hv0 : v = (fun _ => 0) := findNonzeroFin_none v hv
          have ha_eq : a = matMulVec B y := by
            funext i
            have hi := congrFun hv0 i
            dsimp only [v] at hi
            have hi2 := congrArg (· + matMulVec B y i) hi
            rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at hi2
            exact hi2
          let C : Fin r → Fin (n + 1) → K := fun k j =>
            if hj : j.val < n then C' k ⟨j.val, hj⟩ else y k
          let R : Fin (n + 1) → Fin r → K := fun j k =>
            if hj : j.val < n then R' ⟨j.val, hj⟩ k else 0
          ⟨r, Nat.le_succ_of_le hr, B, C, L, R,
           ⟨by
              funext i j
              by_cases hj : j.val < n
              · have h1 : (fun k => B i k * C k j) = fun k => B i k * C' k ⟨j.val, hj⟩ := by
                  funext k; dsimp only [C]; rw [dif_pos hj]
                unfold rectMul; rw [h1]
                have h2 := congrFun (congrFun hBC' i) ⟨j.val, hj⟩
                unfold rectMul at h2; exact h2
              · have hjlt : j.val < n + 1 := j.isLt
                have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
                rw [hjeq]
                have h1 : (fun k => B i k * C k ⟨n, Nat.lt_succ_self n⟩) = fun k => B i k * y k := by
                  funext k; dsimp only [C]; rw [dif_neg (Nat.lt_irrefl n)]
                unfold rectMul; rw [h1]
                exact (congrFun ha_eq i).symm,
            hLB,
            by
              funext i k
              unfold rectMul
              simp only [finSum]
              have h1 : finSum (fun j : Fin n => A i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
                  R ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ k) =
                  finSum (fun j : Fin n => A' i j * R' j k) := by
                apply finSum_congr; intro j; dsimp only [A', R]; rw [dif_pos j.isLt]
              have h2 : A i ⟨n, Nat.lt_succ_self n⟩ * R ⟨n, Nat.lt_succ_self n⟩ k = 0 := by
                dsimp only [R]; rw [dif_neg (Nat.lt_irrefl n), mul_zero]
              rw [h1, h2, add_zero]
              exact congrFun (congrFun hAR' i) k⟩⟩
      | some ⟨i0, hi0⟩ =>
          let Bnew : Fin m → Fin (r + 1) → K := fun i k =>
            if hk : k.val < r then B i ⟨k.val, hk⟩ else v i
          let Cnew : Fin (r + 1) → Fin (n + 1) → K := fun k j =>
            if hk : k.val < r then
              if hj : j.val < n then C' ⟨k.val, hk⟩ ⟨j.val, hj⟩ else y ⟨k.val, hk⟩
            else
              if hj : j.val < n then 0 else 1
          let lLast : Fin m → K := fun i =>
            (v i0)⁻¹ * (stdBasis i0 i - finSum (fun k : Fin r => B i0 k * L k i))
          let Lnew : Fin (r + 1) → Fin m → K := fun k i =>
            if hk : k.val < r then L ⟨k.val, hk⟩ i else lLast i
          let rLast : Fin (n + 1) → K := fun j =>
            if hj : j.val < n then -(matMulVec R' y ⟨j.val, hj⟩) else 1
          let Rnew : Fin (n + 1) → Fin (r + 1) → K := fun j k =>
            if hk : k.val < r then
              if hj : j.val < n then R' ⟨j.val, hj⟩ ⟨k.val, hk⟩ else 0
            else rLast j
          ⟨r + 1, Nat.succ_le_succ hr, Bnew, Cnew, Lnew, Rnew,
           ⟨by
              funext i j
              unfold rectMul
              simp only [finSum]
              by_cases hj : j.val < n
              · have h1 : finSum (fun k : Fin r => Bnew i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
                    Cnew ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ j) =
                    finSum (fun k : Fin r => B i k * C' k ⟨j.val, hj⟩) := by
                  apply finSum_congr; intro k; dsimp only [Bnew, Cnew]; rw [dif_pos k.isLt, dif_pos k.isLt, dif_pos hj]
                have h2 : Bnew i ⟨r, Nat.lt_succ_self r⟩ * Cnew ⟨r, Nat.lt_succ_self r⟩ j = 0 := by
                  dsimp only [Bnew, Cnew]; rw [dif_neg (Nat.lt_irrefl r), dif_neg (Nat.lt_irrefl r), dif_pos hj, mul_zero]
                rw [h1, h2, add_zero]
                have h3 := congrFun (congrFun hBC' i) ⟨j.val, hj⟩
                unfold rectMul at h3; exact h3
              · have hjlt : j.val < n + 1 := j.isLt
                have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
                rw [hjeq]
                have h1 : finSum (fun k : Fin r => Bnew i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
                    Cnew ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ ⟨n, Nat.lt_succ_self n⟩) = matMulVec B y i := by
                  unfold matMulVec; apply finSum_congr; intro k
                  dsimp only [Bnew, Cnew]; rw [dif_pos k.isLt, dif_pos k.isLt, dif_neg (Nat.lt_irrefl n)]
                have h2 : Bnew i ⟨r, Nat.lt_succ_self r⟩ * Cnew ⟨r, Nat.lt_succ_self r⟩ ⟨n, Nat.lt_succ_self n⟩ = v i := by
                  dsimp only [Bnew, Cnew]; rw [dif_neg (Nat.lt_irrefl r), dif_neg (Nat.lt_irrefl r), dif_neg (Nat.lt_irrefl n), mul_one]
                rw [h1, h2]
                dsimp only [v]
                rw [sub_eq_add_neg, add_comm (a i), ← add_assoc, add_neg_cancel, zero_add],
            by
              funext k1 k2
              unfold rectMul matId
              by_cases hk1 : k1.val < r
              · by_cases hk2 : k2.val < r
                · have h1 : finSum (fun i : Fin m => Lnew k1 i * Bnew i k2) =
                      finSum (fun i : Fin m => L ⟨k1.val, hk1⟩ i * B i ⟨k2.val, hk2⟩) := by
                    apply finSum_congr; intro i; dsimp only [Lnew, Bnew]; rw [dif_pos hk1, dif_pos hk2]
                  rw [h1]
                  have h2 := congrFun (congrFun hLB ⟨k1.val, hk1⟩) ⟨k2.val, hk2⟩
                  unfold rectMul matId at h2; rw [h2]
                  by_cases he : k1 = k2
                  · subst he; rw [if_pos rfl, if_pos rfl]
                  · have hne : (⟨k1.val, hk1⟩ : Fin r) ≠ ⟨k2.val, hk2⟩ := fun h => he (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
                    rw [if_neg he, if_neg hne]
                · have hk2lt : k2.val < r + 1 := k2.isLt
                  have hk2eq : k2 = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; omega)
                  rw [hk2eq]
                  have hne : k1 ≠ ⟨r, Nat.lt_succ_self r⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  rw [if_neg hne]
                  have h1 : finSum (fun i : Fin m => Lnew k1 i * Bnew i ⟨r, Nat.lt_succ_self r⟩) =
                      matMulVec L v ⟨k1.val, hk1⟩ := by
                    unfold matMulVec; apply finSum_congr; intro i
                    dsimp only [Lnew, Bnew]; rw [dif_pos hk1, dif_neg (Nat.lt_irrefl r)]
                  rw [h1, hLv]
              · have hk1lt : k1.val < r + 1 := k1.isLt
                have hk1eq : k1 = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; omega)
                rw [hk1eq]
                by_cases hk2 : k2.val < r
                · have hne : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ≠ k2 := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  rw [if_neg hne]
                  have h1 : finSum (fun i : Fin m => Lnew ⟨r, Nat.lt_succ_self r⟩ i * Bnew i k2) =
                      (v i0)⁻¹ * (finSum (fun i : Fin m => stdBasis i0 i * B i ⟨k2.val, hk2⟩) -
                        finSum (fun i : Fin m => finSum (fun k : Fin r => B i0 k * L k i) * B i ⟨k2.val, hk2⟩)) := by
                    have hterm : finSum (fun i : Fin m => Lnew ⟨r, Nat.lt_succ_self r⟩ i * Bnew i k2) =
                        finSum (fun i : Fin m => (v i0)⁻¹ * (stdBasis i0 i * B i ⟨k2.val, hk2⟩ -
                          finSum (fun k : Fin r => B i0 k * L k i) * B i ⟨k2.val, hk2⟩)) := by
                      apply finSum_congr; intro i
                      dsimp only [Lnew, Bnew, lLast]
                      rw [dif_neg (Nat.lt_irrefl r), dif_pos hk2, mul_assoc, sub_mul]
                    have hpull : finSum (fun i : Fin m => (v i0)⁻¹ * (stdBasis i0 i * B i ⟨k2.val, hk2⟩ -
                        finSum (fun k : Fin r => B i0 k * L k i) * B i ⟨k2.val, hk2⟩)) =
                        (v i0)⁻¹ * finSum (fun i : Fin m => stdBasis i0 i * B i ⟨k2.val, hk2⟩ -
                        finSum (fun k : Fin r => B i0 k * L k i) * B i ⟨k2.val, hk2⟩) := finSum_mul_left _ _
                    rw [hterm, hpull]
                    congr 1
                    simp only [sub_eq_add_neg]
                    rw [finSum_add]
                    congr 1
                    exact finSum_neg_dist _
                  rw [h1]
                  have hstd : finSum (fun i : Fin m => stdBasis i0 i * B i ⟨k2.val, hk2⟩) = B i0 ⟨k2.val, hk2⟩ := by
                    rw [finSum_single i0]; simp [stdBasis]
                    intro i hi; dsimp only [stdBasis]; rw [if_neg hi, zero_mul]
                  have hsw : finSum (fun i : Fin m => finSum (fun k : Fin r => B i0 k * L k i) * B i ⟨k2.val, hk2⟩) =
                      B i0 ⟨k2.val, hk2⟩ := by
                    trans (finSum (fun i : Fin m => finSum (fun k : Fin r => (B i0 k * L k i) * B i ⟨k2.val, hk2⟩)))
                    · apply finSum_congr; intro i; exact (finSum_mul_right _ _).symm
                    rw [finSum_swap]
                    trans (finSum (fun k : Fin r => B i0 k * rectMul L B k ⟨k2.val, hk2⟩))
                    · apply finSum_congr; intro k; unfold rectMul; rw [← finSum_mul_left]
                      apply finSum_congr; intro i; exact mul_assoc _ _ _
                    rw [hLB, finSum_single ⟨k2.val, hk2⟩]
                    · unfold matId; rw [if_pos rfl, mul_one]
                    · intro k hk; unfold matId; rw [if_neg hk, mul_zero]
                  rw [hstd, hsw, sub_self, mul_zero]
                · have hk2eq : k2 = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by omega)
                  rw [hk2eq, if_pos rfl]
                  have h1 : finSum (fun i : Fin m => Lnew ⟨r, Nat.lt_succ_self r⟩ i * Bnew i ⟨r, Nat.lt_succ_self r⟩) =
                      (v i0)⁻¹ * (finSum (fun i : Fin m => stdBasis i0 i * v i) -
                        finSum (fun i : Fin m => finSum (fun k : Fin r => B i0 k * L k i) * v i)) := by
                    have hterm : finSum (fun i : Fin m => Lnew ⟨r, Nat.lt_succ_self r⟩ i * Bnew i ⟨r, Nat.lt_succ_self r⟩) =
                        finSum (fun i : Fin m => (v i0)⁻¹ * (stdBasis i0 i * v i -
                          finSum (fun k : Fin r => B i0 k * L k i) * v i)) := by
                      apply finSum_congr; intro i
                      dsimp only [Lnew, Bnew, lLast]
                      rw [dif_neg (Nat.lt_irrefl r), dif_neg (Nat.lt_irrefl r), mul_assoc, sub_mul]
                    have hpull : finSum (fun i : Fin m => (v i0)⁻¹ * (stdBasis i0 i * v i -
                        finSum (fun k : Fin r => B i0 k * L k i) * v i)) =
                        (v i0)⁻¹ * finSum (fun i : Fin m => stdBasis i0 i * v i -
                        finSum (fun k : Fin r => B i0 k * L k i) * v i) := finSum_mul_left _ _
                    rw [hterm, hpull]
                    congr 1
                    simp only [sub_eq_add_neg]
                    rw [finSum_add]
                    congr 1
                    exact finSum_neg_dist _
                  rw [h1]
                  have hstd : finSum (fun i : Fin m => stdBasis i0 i * v i) = v i0 := by
                    rw [finSum_single i0]; simp [stdBasis]
                    intro i hi; dsimp only [stdBasis]; rw [if_neg hi, zero_mul]
                  have hsw : finSum (fun i : Fin m => finSum (fun k : Fin r => B i0 k * L k i) * v i) = 0 := by
                    trans (finSum (fun i : Fin m => finSum (fun k : Fin r => (B i0 k * L k i) * v i)))
                    · apply finSum_congr; intro i; exact (finSum_mul_right _ _).symm
                    rw [finSum_swap]
                    trans (finSum (fun k : Fin r => B i0 k * matMulVec L v k))
                    · apply finSum_congr; intro k; unfold matMulVec; rw [← finSum_mul_left]
                      apply finSum_congr; intro i; exact mul_assoc _ _ _
                    rw [hLv]
                    trans (finSum (fun _ : Fin r => (0 : K)))
                    · apply finSum_congr; intro k; exact mul_zero _
                    · exact finSum_zero
                  rw [hstd, hsw, k_sub_zero, k_inv_mul hi0],
            by
              funext i k
              unfold rectMul
              simp only [finSum]
              by_cases hk : k.val < r
              · have h1 : finSum (fun j : Fin n => A i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
                    Rnew ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ k) =
                    finSum (fun j : Fin n => A' i j * R' j ⟨k.val, hk⟩) := by
                  apply finSum_congr; intro j; dsimp only [A', Rnew]; rw [dif_pos hk, dif_pos j.isLt]
                have h2 : A i ⟨n, Nat.lt_succ_self n⟩ * Rnew ⟨n, Nat.lt_succ_self n⟩ k = 0 := by
                  dsimp only [Rnew]; rw [dif_pos hk, dif_neg (Nat.lt_irrefl n), mul_zero]
                rw [h1, h2, add_zero]
                have h3 := congrFun (congrFun hAR' i) ⟨k.val, hk⟩
                unfold rectMul at h3; rw [h3]
                dsimp only [Bnew]; rw [dif_pos hk]
              · have hklt : k.val < r + 1 := k.isLt
                have hkeq : k = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; omega)
                rw [hkeq]
                have h1 : finSum (fun j : Fin n => A i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
                    Rnew ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) =
                    -(matMulVec B y i) := by
                  have hterm : finSum (fun j : Fin n => A i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
                      Rnew ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) =
                      -(finSum (fun j : Fin n => A' i j * matMulVec R' y j)) := by
                    have hsum : finSum (fun j : Fin n => A i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
                        Rnew ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨r, Nat.lt_succ_self r⟩) =
                        finSum (fun j : Fin n => -(A' i j * matMulVec R' y j)) := by
                      apply finSum_congr; intro j
                      dsimp only [A', Rnew, rLast]
                      rw [dif_neg (Nat.lt_irrefl r), dif_pos j.isLt, mul_neg]
                    rw [hsum, finSum_neg_dist]
                  rw [hterm]
                  have hmat : finSum (fun j : Fin n => A' i j * matMulVec R' y j) = matMulVec B y i := by
                    change matMulVec A' (matMulVec R' y) i = matMulVec B y i
                    rw [← matMulVec_rectMul, hAR']
                  rw [hmat]
                have h2 : A i ⟨n, Nat.lt_succ_self n⟩ * Rnew ⟨n, Nat.lt_succ_self n⟩ ⟨r, Nat.lt_succ_self r⟩ = a i := by
                  dsimp only [a, Rnew, rLast]; rw [dif_neg (Nat.lt_irrefl r), dif_neg (Nat.lt_irrefl n), mul_one]
                rw [h1, h2]
                dsimp only [Bnew, v]
                rw [dif_neg (Nat.lt_irrefl r), sub_eq_add_neg, add_comm]⟩⟩

private theorem linInj_to_invertible {n : Nat} {K : Type} [Field K] [DecidableEq K]
    (P : Mat n K) (hinj : ∀ v : Fin n → K, matMulVec P v = (fun _ => 0) → v = (fun _ => 0)) :
    ∃ Q : Mat n K, matMul P Q = matId ∧ matMul Q P = matId := by
  let ⟨r, hr, B, C, L, R, hBC, hLB, hPR⟩ := rectFactor P
  have hr_eq : r = n := by
    by_cases hlt : r < n
    · exfalso
      obtain ⟨v, hv_ne, hv_ker⟩ := rectKer C hlt
      apply hv_ne
      apply hinj v
      rw [← hBC, matMulVec_rectMul, hv_ker]
      funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
    · omega
  subst hr_eq
  have hCR : rectMul C R = matId := by
    have h1 : rectMul C R = rectMul (matId (n := r) (K := K)) (rectMul C R) := (rectMul_id_left _).symm
    rw [h1, ← hLB, rectMul_assoc, ← rectMul_assoc B C R, hBC, hPR, hLB]
  have hBL : matMul B L = matId := leftInv_eq_rightInv L B hLB
  have hRC : matMul R C = matId := leftInv_eq_rightInv C R hCR
  refine ⟨matMul R L, ?_, ?_⟩
  · have h1 : rectMul (rectMul B C) (rectMul R L) = rectMul B (rectMul (rectMul C R) L) := by
      rw [rectMul_assoc, ← rectMul_assoc C R L]
    change rectMul P (rectMul R L) = matId
    rw [← hBC, h1, hCR, rectMul_id_left]; exact hBL
  · have h1 : rectMul (rectMul R L) (rectMul B C) = rectMul R (rectMul (rectMul L B) C) := by
      rw [rectMul_assoc, ← rectMul_assoc L B C]
    change rectMul (rectMul R L) P = matId
    rw [← hBC, h1, hLB, rectMul_id_left]; exact hRC

private theorem matPow_add {n : Nat} {K : Type} [Field K]
    (X : Mat n K) (a b : Nat) :
    matPow X (a + b) = matMul (matPow X a) (matPow X b) := by
  induction a with
  | zero => simp [matPow, matMul_id_left]
  | succ a ih => rw [Nat.succ_add]; simp only [matPow]; rw [ih, matMul_assoc, ← matPow_comm_single, ← matMul_assoc]

private theorem matPow_mulVec_add {n : Nat} {K : Type} [Field K]
    (X : Mat n K) (a b : Nat) (v : Fin n → K) :
    matMulVec (matPow X (a + b)) v = matMulVec (matPow X a) (matMulVec (matPow X b) v) := by
  rw [matPow_add, matMulVec_matMul]

private theorem isNilpotent_pow_n_zero {n : Nat} {K : Type} [Field K] [DecidableEq K]
    (X : Mat n K) (hX : IsNilpotent X) : matPow X n = matZero := by
  obtain ⟨k0, hk0⟩ := hX
  let P := matPow X n
  have hfind : ∀ j : Fin n, matMulVec P (stdBasis j) = (fun _ => 0) →
      ∀ i : Fin n, P i j = 0 := by
    intro j hj i
    have h1 : P i j = matMulVec P (stdBasis j) i := by
      unfold matMulVec stdBasis; rw [finSum_single j]; simp
      intro k hk; rw [if_neg hk, mul_zero]
    rw [h1, congrFun hj i]
  suffices hall : ∀ j : Fin n, matMulVec P (stdBasis j) = (fun _ => 0) by
    funext i j; exact hfind j (hall j) i
  intro j
  let v := stdBasis (n := n) (K := K) j
  by_cases hnz : matMulVec P v = (fun _ => 0)
  · exact hnz
  · exfalso
    have hkill : matMulVec (matPow X k0) v = (fun _ => 0) := by
      rw [hk0]; funext i; unfold matMulVec; have hz : ∀ j : Fin n, matZero i j * v j = 0 := fun _ => zero_mul _; rw [finSum_congr hz, finSum_zero]
    have hex_m : ∀ (b : Nat), matMulVec (matPow X b) v = (fun _ => 0) →
        ∃ m : Nat, m ≤ b ∧ matMulVec (matPow X m) v = (fun _ => 0) ∧
          (∀ t : Nat, t < m → matMulVec (matPow X t) v ≠ (fun _ => 0)) := by
      intro b hb
      induction b with
      | zero => exact ⟨0, Nat.le_refl 0, hb, fun _ ht => by omega⟩
      | succ b' ih =>
          by_cases hb' : matMulVec (matPow X b') v = (fun _ => 0)
          · obtain ⟨m, hm1, hm2, hm3⟩ := ih hb'
            exact ⟨m, Nat.le_succ_of_le hm1, hm2, hm3⟩
          · exact ⟨b' + 1, Nat.le_refl _, hb, fun t ht => by
              by_cases hteq : t = b'
              · rw [hteq]; exact hb'
              · intro htz
                have hgt : t < b' := by omega
                obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hgt)
                apply hb'
                have hpow : b' = d + t := by omega
                rw [hpow, matPow_mulVec_add, htz]
                funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]⟩
    obtain ⟨m, _, hm0, hmlt⟩ := hex_m k0 hkill
    have hnm : n < m := by
      by_cases hle : m ≤ n
      · exfalso; apply hnz
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        have hP : matPow X n = matPow X (d + m) := congrArg (matPow X) (by omega)
        have hPv : matMulVec P v = matMulVec (matPow X (d + m)) v := congrArg (fun M => matMulVec M v) hP
        have hm0' : matMulVec (matPow X m) v = (fun _ => 0) := hm0
        rw [hPv, matPow_mulVec_add, hm0']
        funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
      · omega
    let f : (Fin m → K) → (Fin n → K) := fun c i =>
      finSum (fun t : Fin m => c t * matMulVec (matPow X t.val) v i)
    have hf_scale : ∀ (a : K) (c : Fin m → K), f (fun t => a * c t) = fun i => a * f c i := by
      intro a c; funext i; dsimp only [f]
      rw [← finSum_mul_left]
      apply finSum_congr; intro t; rw [mul_assoc]
    have hf_add : ∀ c1 c2 : Fin m → K, f (fun t => c1 t + c2 t) = fun i => f c1 i + f c2 i := by
      intro c1 c2; funext i; dsimp only [f]
      rw [← finSum_add]
      apply finSum_congr; intro t; exact add_mul _ _ _
    have hf_inj : ∀ c : Fin m → K, f c = (fun _ => 0) → c = (fun _ => 0) := by
      intro c hfc
      cases hf_nz : findNonzeroFin c with
      | none => exact findNonzeroFin_none c hf_nz
      | some p =>
          obtain ⟨t0, ht0⟩ := p
          exfalso
          have hex_min : ∀ (b : Nat) (t : Fin m), t.val ≤ b → c t ≠ 0 →
              ∃ t1 : Fin m, c t1 ≠ 0 ∧ ∀ s : Fin m, s.val < t1.val → c s = 0 := by
            intro b
            induction b with
            | zero => intro t htb hct; exact ⟨t, hct, fun s hs => by omega⟩
            | succ b' ihb =>
                intro t htb hct
                by_cases hle : t.val ≤ b'
                · exact ihb t hle hct
                · by_cases hzero : ∀ s : Fin m, s.val < b' + 1 → c s = 0
                  · exact ⟨t, hct, fun s hs => hzero s (by omega)⟩
                  · have hfind' : ∃ s : Fin (b' + 1), c ⟨s.val, by omega⟩ ≠ 0 := by
                      cases hs : findNonzeroFin (fun s : Fin (b' + 1) => c ⟨s.val, by omega⟩) with
                      | none =>
                          exfalso; apply hzero
                          have hnone := findNonzeroFin_none _ hs
                          intro s hs'
                          exact congrFun hnone ⟨s.val, hs'⟩
                      | some q => exact ⟨q.1, q.2⟩
                    obtain ⟨s, hs⟩ := hfind'
                    exact ihb ⟨s.val, by omega⟩ (by dsimp; omega) hs
          obtain ⟨t1, ht1_ne, ht1_min⟩ := hex_min t0.val t0 (Nat.le_refl _) ht0
          let d := m - 1 - t1.val
          have happly : matMulVec (matPow X d) (f c) = (fun _ => 0) := by
            rw [hfc]; funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
          have heval : matMulVec (matPow X d) (f c) =
              fun i => c t1 * matMulVec (matPow X (m - 1)) v i := by
            funext i
            unfold matMulVec
            have hsw : finSum (fun j : Fin n => matPow X d i j * f c j) =
                finSum (fun t : Fin m => c t * matMulVec (matPow X (d + t.val)) v i) := by
              trans (finSum (fun j : Fin n => finSum (fun t : Fin m =>
                  c t * (matPow X d i j * matMulVec (matPow X t.val) v j))))
              · apply finSum_congr; intro j; dsimp only [f]
                rw [← finSum_mul_left]
                apply finSum_congr; intro t
                rw [← mul_assoc, mul_comm (matPow X d i j) (c t), mul_assoc]
              rw [finSum_swap]
              apply finSum_congr; intro t
              rw [finSum_mul_left, matPow_mulVec_add]; rfl
            rw [hsw, finSum_single t1]
            · have hsum : d + t1.val = m - 1 := by omega
              rw [hsum]; rfl
            · intro t ht
              by_cases hlt : t.val < t1.val
              · rw [ht1_min t hlt, zero_mul]
              · have hge : m ≤ d + t.val := by
                  have hne : t.val ≠ t1.val := fun h => ht (Fin.ext h)
                  omega
                obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hge
                have hzero : matMulVec (matPow X (d + t.val)) v = (fun _ => 0) := by
                  have he' : d + t.val = e + m := by omega
                  rw [he', matPow_mulVec_add, hm0]
                  funext r; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
                rw [hzero, mul_zero]
          rw [heval] at happly
          apply hmlt (m - 1) (by omega)
          funext i
          have hi := congrFun happly i
          have hi2 := congrArg ((c t1)⁻¹ * ·) hi
          change (c t1)⁻¹ * (c t1 * matMulVec (matPow X (m - 1)) v i) = (c t1)⁻¹ * 0 at hi2
          rw [← mul_assoc, k_inv_mul ht1_ne, one_mul, mul_zero] at hi2
          exact hi2
    have hle := linInj_le_dim m n f hf_scale hf_add hf_inj
    omega

private def listAt : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: rest, k + 1 => listAt rest k

private def listOff : List Nat → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | a :: rest, k + 1 => a + listOff rest k

private theorem listAt_pos : ∀ (parts : List Nat) (k : Nat),
    IsDescPos parts → k < parts.length → 0 < listAt parts k
  | [], _, _, hk => by simp at hk
  | a :: rest, 0, hp, _ => by
      cases rest <;> simp [IsDescPos] at hp <;> simp [listAt] <;> omega
  | _ :: rest, k + 1, hp, hk => by
      simp [listAt]
      apply listAt_pos rest k
      · cases rest <;> simp [IsDescPos] at hp ⊢; exact hp.2.2
      · simp at hk; omega

private theorem listOff_add_lt : ∀ (parts : List Nat) (k : Nat),
    k < parts.length → listOff parts k + listAt parts k ≤ listSum parts
  | [], _, hk => by simp at hk
  | a :: rest, 0, _ => by simp [listOff, listAt, listSum]
  | a :: rest, k + 1, hk => by
      simp [listOff, listAt, listSum]
      have := listOff_add_lt rest k (by simp at hk; omega)
      omega

private theorem inJordanSuper_listAt : ∀ (parts : List Nat) (off k s : Nat),
    k < parts.length → s + 1 < listAt parts k →
    inJordanSuper parts off (off + listOff parts k + s) (off + listOff parts k + s + 1) = true
  | [], _, _, _, hk, _ => by simp at hk
  | a :: rest, off, 0, s, _, hs => by
      unfold inJordanSuper
      simp [listOff, listAt] at hs ⊢
      left; omega
  | a :: rest, off, k + 1, s, hk, hs => by
      unfold inJordanSuper
      simp [listOff, listAt] at hs ⊢
      right
      have ih := inJordanSuper_listAt rest (off + a) k s (by simp at hk; omega) hs
      have heq : off + a + listOff rest k + s = off + (a + listOff rest k) + s := by omega
      rw [← heq]
      exact ih

private theorem inJordanSuper_listOff_false : ∀ (parts : List Nat) (off k j : Nat),
    k < parts.length → inJordanSuper parts off j (off + listOff parts k) = false
  | [], _, _, _, hk => by simp at hk
  | a :: rest, off, 0, j, _ => by
      unfold inJordanSuper
      have hne : ¬(off ≤ j ∧ j + 1 < off + a ∧ off + listOff (a :: rest) 0 = j + 1) := by
        simp only [listOff]; omega
      rw [if_neg hne]
      cases hs : inJordanSuper rest (off + a) j (off + listOff (a :: rest) 0)
      · rfl
      · have hb := inJordanSuper_bound rest (off + a) j (off + listOff (a :: rest) 0) hs
        simp only [listOff] at hb; omega
  | a :: rest, off, k + 1, j, hk => by
      unfold inJordanSuper
      have hne : ¬(off ≤ j ∧ j + 1 < off + a ∧ off + listOff (a :: rest) (k + 1) = j + 1) := by
        simp only [listOff]; omega
      rw [if_neg hne]
      have ih := inJordanSuper_listOff_false rest (off + a) k j (by simp at hk; omega)
      have heq : off + a + listOff rest k = off + listOff (a :: rest) (k + 1) := by simp [listOff]; omega
      rw [← heq]
      exact ih

private theorem isDescPos_map_succ_rep : ∀ (parts : List Nat) (c : Nat),
    IsDescPos parts → IsDescPos (parts.map (· + 1) ++ List.replicate c 1) := by
  intro parts c hp
  induction parts with
  | nil =>
      simp
      induction c with
      | zero => simp [IsDescPos]
      | succ c' ihc =>
          cases c' with
          | zero => simp [IsDescPos, List.replicate]
          | succ c'' => simp [List.replicate, IsDescPos] at ihc ⊢; exact ihc
  | cons a rest ihr =>
      have ha : 0 < a := by cases rest <;> simp [IsDescPos] at hp <;> omega
      have hrest : IsDescPos rest := by cases rest <;> simp [IsDescPos] at hp ⊢; exact hp.2.2
      have ih := ihr hrest
      cases rest with
      | nil =>
          simp
          cases c with
          | zero => simp [IsDescPos]
          | succ c' =>
              cases c' with
              | zero => simp [List.replicate, IsDescPos]
              | succ c'' => simp [List.replicate, IsDescPos] at ih ⊢; exact ih
      | cons b rest' =>
          simp only [IsDescPos] at hp
          simp only [List.map_cons, List.cons_append] at ih
          simp only [List.map_cons, List.cons_append, IsDescPos]
          exact ⟨by omega, by omega, ih⟩

private theorem listSum_map_succ_rep (parts : List Nat) (c : Nat) :
    listSum (parts.map (· + 1) ++ List.replicate c 1) = listSum parts + parts.length + c := by
  have h1 : ∀ p1 p2 : List Nat, listSum (p1 ++ p2) = listSum p1 + listSum p2 := by
    intro p1 p2; induction p1 with
    | nil => simp [listSum]
    | cons a r ih => simp [listSum, ih]; omega
  have h2 : listSum (parts.map (· + 1)) = listSum parts + parts.length := by
    induction parts with
    | nil => simp [listSum]
    | cons a r ih => simp [listSum, ih]; omega
  have h3 : listSum (List.replicate c 1) = c := by
    induction c with
    | zero => simp [listSum]
    | succ c' ih => simp [List.replicate, listSum, ih]; omega
  rw [h1, h2, h3]

private def findBlock : Nat → Nat → List Nat → (Nat × Nat)
  | j, m, [] => (m, j)
  | j, m, a :: rest =>
      if j < a + 1 then (m, j) else findBlock (j - (a + 1)) (m + 1) rest

private theorem findBlock_ge : ∀ (parts : List Nat) (m j : Nat),
    m ≤ (findBlock j m parts).1
  | [], m, _ => by simp [findBlock]
  | a :: rest, m, j => by
      simp only [findBlock]
      by_cases h : j < a + 1
      · rw [if_pos h]; simp
      · rw [if_neg h]; have := findBlock_ge rest (m + 1) (j - (a + 1)); omega

private theorem findBlock_spec : ∀ (parts : List Nat) (m j : Nat),
    j < listSum (parts.map (· + 1)) →
    let p := findBlock j m parts
    p.1 - m < parts.length ∧ p.2 < listAt parts (p.1 - m) + 1 ∧
    j = (listOff parts (p.1 - m) + (p.1 - m)) + p.2
  | [], _, _, hj => by simp [listSum] at hj
  | a :: rest, m, j, hj => by
      simp only [findBlock]
      by_cases hlt : j < a + 1
      · rw [if_pos hlt]
        simp [listOff, listAt, hlt]
      · rw [if_neg hlt]
        have hj' : j - (a + 1) < listSum (rest.map (· + 1)) := by
          simp [listSum] at hj; omega
        have hih := findBlock_spec rest (m + 1) (j - (a + 1)) hj'
        dsimp only at hih ⊢
        have hge := findBlock_ge rest (m + 1) (j - (a + 1))
        have hsub1 : (findBlock (j - (a + 1)) (m + 1) rest).1 - m =
            ((findBlock (j - (a + 1)) (m + 1) rest).1 - (m + 1)) + 1 := by omega
        rw [hsub1]
        refine ⟨by simp; omega, ?_, ?_⟩
        · simp [listAt]; exact hih.2.1
        · simp [listOff]; omega

private theorem findBlock_eval : ∀ (parts : List Nat) (m0 a b : Nat),
    a < parts.length → b < listAt parts a + 1 →
    findBlock ((listOff parts a + a) + b) m0 parts = (m0 + a, b)
  | [], _, _, _, ha, _ => by simp at ha
  | x :: xs, m0, 0, b, _, hb => by
      simp only [listOff, listAt, findBlock, Nat.zero_add, Nat.add_zero] at hb ⊢; rw [if_pos hb]
  | x :: xs, m0, a' + 1, b, ha, hb => by
      unfold findBlock
      have hnot : ¬ (listOff (x :: xs) (a' + 1) + (a' + 1) + b < x + 1) := by
        simp only [listOff]; omega
      rw [if_neg hnot]
      have hsub : listOff (x :: xs) (a' + 1) + (a' + 1) + b - (x + 1) = listOff xs a' + a' + b := by
        simp only [listOff]; omega
      rw [hsub, findBlock_eval xs (m0 + 1) a' b (by simp at ha; omega) (by simpa [listAt] using hb)]
      congr 1; omega

private theorem listOff_map_succ_rep : ∀ (parts : List Nat) (dComp a : Nat),
    a ≤ parts.length →
    listOff (parts.map (· + 1) ++ List.replicate dComp 1) a = listOff parts a + a
  | [], dComp, a, ha => by
      have : a = 0 := by simp at ha; exact ha
      subst this; cases dComp <;> simp [List.replicate, listOff]
  | _ :: _, _, 0, _ => by simp [listOff]
  | x :: xs, dComp, a' + 1, ha => by
      simp [listOff, listOff_map_succ_rep xs dComp a' (by simp at ha; omega)]; omega

private theorem listAt_map_succ_rep : ∀ (parts : List Nat) (dComp a : Nat),
    a < parts.length →
    listAt (parts.map (· + 1) ++ List.replicate dComp 1) a = listAt parts a + 1
  | [], _, _, ha => by simp at ha
  | _ :: _, _, 0, _ => by simp [listAt]
  | _ :: xs, dComp, a' + 1, ha => by
      simp [listAt]; exact listAt_map_succ_rep xs dComp a' (by simp at ha; omega)

private theorem jordan_exists_aux {K : Type} [Field K] [DecidableEq K] :
    ∀ (n : Nat) (X : Mat n K), matPow X n = matZero →
      ∃ lam : Partition n, IsConj X (jordanMat (K := K) lam)
  | n, X, hXn => by
      cases n with
      | zero =>
          refine ⟨⟨[], trivial, rfl⟩, matId, matId, matMul_id_left _, matMul_id_left _, ?_⟩
          funext i; exact Fin.elim0 i
      | succ n' =>
          let n := n' + 1
          let ⟨r, hr_le, B, C, L, R, hBC, hLB, hXR⟩ := rectFactor X
          have hr_lt : r < n := by
            by_cases hlt : r < n
            · exact hlt
            · exfalso
              have heq : r = n := by omega
              subst heq
              have hCR : rectMul C R = matId := by
                have h1 : rectMul C R = rectMul (matId (n := n) (K := K)) (rectMul C R) := (rectMul_id_left _).symm
                rw [h1, ← hLB, rectMul_assoc, ← rectMul_assoc B C R, hBC, hXR, hLB]
              have hBL : matMul B L = matId := leftInv_eq_rightInv L B hLB
              have hRC : matMul R C = matId := leftInv_eq_rightInv C R hCR
              let Y : Mat n K := matMul R L
              have hXY : matMul X Y = matId := by
                have h1 : rectMul (rectMul B C) (rectMul R L) = rectMul B (rectMul (rectMul C R) L) := by
                  rw [rectMul_assoc, ← rectMul_assoc C R L]
                change rectMul X (rectMul R L) = matId
                rw [← hBC, h1, hCR, rectMul_id_left]; exact hBL
              have hpow : ∀ m : Nat, matMul (matPow X m) (matPow Y m) = matId := by
                intro m; induction m with
                | zero => exact matMul_id_left _
                | succ m ihm =>
                    calc matMul (matPow X (m + 1)) (matPow Y (m + 1))
                        = matMul (matMul (matPow X m) X) (matMul Y (matPow Y m)) := by
                            rw [matPow_comm_single]; rfl
                      _ = matMul (matPow X m) (matMul (matMul X Y) (matPow Y m)) := by
                            rw [matMul_assoc, ← matMul_assoc X Y]
                      _ = matMul (matPow X m) (matPow Y m) := by rw [hXY, matMul_id_left]
                      _ = matId := ihm
              have hid := hpow n
              rw [hXn, matMul_zero_left] at hid
              have h00 := congrFun (congrFun hid ⟨0, Nat.zero_lt_succ n'⟩) ⟨0, Nat.zero_lt_succ n'⟩
              unfold matZero matId at h00
              simp at h00
              exact k_one_ne_zero h00.symm
          let Xim : Mat r K := rectMul C B
          have hXB : ∀ t : Nat, rectMul (matPow X t) B = rectMul B (matPow Xim t) := by
            intro t; induction t with
            | zero =>
                change rectMul matId B = rectMul B matId
                rw [rectMul_id_left, rectMul_id_right]
            | succ t ih =>
                calc rectMul (matPow X (t + 1)) B
                    = rectMul (matMul (matPow X t) X) B := rfl
                  _ = rectMul (matPow X t) (rectMul X B) := rectMul_assoc _ _ _
                  _ = rectMul (matPow X t) (rectMul (rectMul B C) B) := by rw [hBC]
                  _ = rectMul (matPow X t) (rectMul B Xim) := by rw [rectMul_assoc]
                  _ = rectMul (rectMul (matPow X t) B) Xim := (rectMul_assoc _ _ _).symm
                  _ = rectMul (rectMul B (matPow Xim t)) Xim := by rw [ih]
                  _ = rectMul B (matMul (matPow Xim t) Xim) := rectMul_assoc _ _ _
                  _ = rectMul B (matPow Xim (t + 1)) := rfl
          have hXim_nil : IsNilpotent Xim := by
            refine ⟨n, ?_⟩
            have h1 : rectMul (matId (n := r) (K := K)) (matPow Xim n) = matPow Xim n := rectMul_id_left _
            have h2 : rectMul (rectMul L B) (matPow Xim n) = rectMul L (rectMul B (matPow Xim n)) := rectMul_assoc _ _ _
            have h3 : rectMul L B = matId := hLB
            rw [← h1, ← h3, h2, ← hXB n, hXn]
            funext i j; unfold rectMul matZero
            trans (finSum (fun _ : Fin n => (0 : K)))
            · apply finSum_congr; intro l
              have hz : finSum (fun k : Fin n => (0 : K) * B k j) = 0 := by
                rw [finSum_congr (fun k => zero_mul (B k j)), finSum_zero]
              rw [hz, mul_zero]
            · exact finSum_zero
          have hXim_r : matPow Xim r = matZero := isNilpotent_pow_n_zero Xim hXim_nil
          obtain ⟨mu, Pim, Qim, hPQim, hQPim, hconj_im⟩ := jordan_exists_aux r Xim hXim_r
          have hXim_Qim : rectMul Xim Qim = rectMul Qim (jordanMat (K := K) mu) := by
            have h1 : rectMul (matId (n := r) (K := K)) (rectMul Xim Qim) = rectMul Xim Qim := rectMul_id_left _
            have h2 : rectMul (rectMul Qim Pim) (rectMul Xim Qim) = rectMul Qim (rectMul Pim (rectMul Xim Qim)) := rectMul_assoc _ _ _
            have h3 : rectMul Pim (rectMul Xim Qim) = jordanMat (K := K) mu := hconj_im
            rw [← h1, ← show rectMul Qim Pim = matId from hQPim, h2, h3]
          have hCR : rectMul C R = matId := by
            have h1 : rectMul (matId (n := r) (K := K)) (rectMul C R) = rectMul C R := rectMul_id_left _
            rw [← h1, ← hLB, rectMul_assoc, ← rectMul_assoc B C R, hBC, hXR, hLB]
          let projKerX : Mat n K := matSub matId (rectMul R C)
          have hC_proj : rectMul C projKerX = fun _ _ => 0 := by
            funext i j
            unfold rectMul projKerX matSub matId
            have h1 : finSum (fun l : Fin n => C i l * ((if l = j then 1 else 0) - rectMul R C l j)) =
                C i j - rectMul (rectMul C R) C i j := by
              have hterm : finSum (fun l : Fin n => C i l * ((if l = j then 1 else 0) - rectMul R C l j)) =
                  finSum (fun l : Fin n => C i l * (if l = j then 1 else 0) - C i l * rectMul R C l j) := by
                apply finSum_congr; intro l; exact mul_sub _ _ _
              rw [hterm]
              simp only [sub_eq_add_neg]
              rw [finSum_add]
              have ha : finSum (fun l : Fin n => C i l * (if l = j then 1 else 0)) = C i j := by
                rw [finSum_single j]; simp
                intro l hl; rw [if_neg hl, mul_zero]
              have hb : finSum (fun l : Fin n => -(C i l * rectMul R C l j)) = -rectMul (rectMul C R) C i j := by
                have hneg : finSum (fun l : Fin n => -(C i l * rectMul R C l j)) =
                    -finSum (fun l : Fin n => C i l * rectMul R C l j) :=
                  finSum_neg_dist _
                rw [hneg]; congr 1
                unfold rectMul
                trans (finSum (fun l : Fin n => finSum (fun k : Fin r => (C i l * R l k) * C k j)))
                · apply finSum_congr; intro l; rw [← finSum_mul_left]
                  apply finSum_congr; intro k; exact (mul_assoc _ _ _).symm
                rw [finSum_swap]
                apply finSum_congr; intro k; exact finSum_mul_right _ _
              rw [ha, hb]
            rw [h1, hCR, rectMul_id_left, sub_self]
          let ⟨d, _, Kker, Cker, Lker, Rker, hKC_ker, hLK_ker, hproj_Rker⟩ := rectFactor projKerX
          have hC_Kker : rectMul C Kker = fun _ _ => 0 := by
            calc rectMul C Kker = rectMul C (rectMul projKerX Rker) := by rw [hproj_Rker]
              _ = rectMul (rectMul C projKerX) Rker := (rectMul_assoc _ _ _).symm
              _ = fun _ _ => 0 := by
                  rw [hC_proj]; funext i j; unfold rectMul
                  trans (finSum (fun _ : Fin n => (0 : K)))
                  · apply finSum_congr; intro l; exact zero_mul _
                  · exact finSum_zero
          have hrd_eq : r + d = n := by
            let f1 : (Fin n → K) → (Fin (r + d) → K) := fun v t =>
              if ht : t.val < r then matMulVec C v ⟨t.val, ht⟩
              else matMulVec Cker v ⟨t.val - r, by omega⟩
            have hf1_scale : ∀ a v, f1 (fun i => a * v i) = fun t => a * f1 v t := by
              intro a v; funext t; dsimp only [f1]
              by_cases ht : t.val < r
              · rw [dif_pos ht, dif_pos ht, matMulVec_scale]
              · rw [dif_neg ht, dif_neg ht, matMulVec_scale]
            have hf1_add : ∀ u v, f1 (fun i => u i + v i) = fun t => f1 u t + f1 v t := by
              intro u v; funext t; dsimp only [f1]
              by_cases ht : t.val < r
              · rw [dif_pos ht, dif_pos ht, dif_pos ht, matMulVec_add]
              · rw [dif_neg ht, dif_neg ht, dif_neg ht, matMulVec_add]
            have hf1_inj : ∀ v, f1 v = (fun _ => 0) → v = (fun _ => 0) := by
              intro v hv
              have hCv : matMulVec C v = (fun _ => 0) := by
                funext k; have hk := congrFun hv ⟨k.val, by omega⟩
                dsimp only [f1] at hk; rw [dif_pos k.isLt] at hk; exact hk
              have hCker_v : matMulVec Cker v = (fun _ => 0) := by
                funext k; have hk := congrFun hv ⟨r + k.val, by omega⟩
                dsimp only [f1] at hk; rw [dif_neg (by omega)] at hk
                have hsub : r + k.val - r = k.val := Nat.add_sub_cancel_left r k.val
                simpa [hsub] using hk
              have hproj_v : matMulVec projKerX v = v := by
                funext i; unfold matMulVec projKerX matSub matId
                have hterm : finSum (fun j : Fin n => ((if i = j then 1 else 0) - rectMul R C i j) * v j) =
                    finSum (fun j : Fin n => (if i = j then 1 else 0) * v j - rectMul R C i j * v j) := by
                  apply finSum_congr; intro j; exact sub_mul _ _ _
                rw [hterm]; simp only [sub_eq_add_neg]; rw [finSum_add]
                have ha : finSum (fun j : Fin n => (if i = j then 1 else 0) * v j) = v i := by
                  rw [finSum_single i]; simp
                  intro j hj; rw [if_neg hj.symm, zero_mul]
                have hb : finSum (fun j : Fin n => -(rectMul R C i j * v j)) = 0 := by
                  have hmat : finSum (fun j : Fin n => rectMul R C i j * v j) =
                      matMulVec R (matMulVec C v) i := by
                    change matMulVec (rectMul R C) v i = _
                    rw [matMulVec_rectMul]
                  have hneg : finSum (fun j : Fin n => -(rectMul R C i j * v j)) =
                      -finSum (fun j : Fin n => rectMul R C i j * v j) :=
                    finSum_neg_dist _
                  rw [hneg, hmat, hCv]
                  have hz : matMulVec R (fun _ => 0) i = 0 := by
                    unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
                  rw [hz, neg_zero]
                rw [ha, hb, add_zero]
              calc v = matMulVec projKerX v := hproj_v.symm
                _ = matMulVec (rectMul Kker Cker) v := by rw [hKC_ker]
                _ = matMulVec Kker (matMulVec Cker v) := matMulVec_rectMul _ _ _
                _ = matMulVec Kker (fun _ => 0) := by rw [hCker_v]
                _ = (fun _ => 0) := by funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
            have hle1 := linInj_le_dim n (r + d) f1 hf1_scale hf1_add hf1_inj
            let f2 : (Fin (r + d) → K) → (Fin n → K) := fun w i =>
              matMulVec R (fun k => w ⟨k.val, by omega⟩) i +
              matMulVec Kker (fun k => w ⟨r + k.val, by omega⟩) i
            have hf2_scale : ∀ a w, f2 (fun t => a * w t) = fun i => a * f2 w i := by
              intro a w; funext i; dsimp only [f2]
              have h1 := congrFun (matMulVec_scale R a (fun k => w ⟨k.val, by omega⟩)) i
              have h2 := congrFun (matMulVec_scale Kker a (fun k => w ⟨r + k.val, by omega⟩)) i
              rw [h1, h2, ← mul_add]
            have hf2_add : ∀ w1 w2, f2 (fun t => w1 t + w2 t) = fun i => f2 w1 i + f2 w2 i := by
              intro w1 w2; funext i; dsimp only [f2]
              have h1 := congrFun (matMulVec_add R (fun k => w1 ⟨k.val, by omega⟩) (fun k => w2 ⟨k.val, by omega⟩)) i
              have h2 := congrFun (matMulVec_add Kker (fun k => w1 ⟨r + k.val, by omega⟩) (fun k => w2 ⟨r + k.val, by omega⟩)) i
              rw [h1, h2]
              let a := matMulVec R (fun k => w1 ⟨k.val, by omega⟩) i
              let b := matMulVec R (fun k => w2 ⟨k.val, by omega⟩) i
              let c := matMulVec Kker (fun k => w1 ⟨r + k.val, by omega⟩) i
              let d := matMulVec Kker (fun k => w2 ⟨r + k.val, by omega⟩) i
              change (a + b) + (c + d) = (a + c) + (b + d)
              rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]
            have hf2_inj : ∀ w, f2 w = (fun _ => 0) → w = (fun _ => 0) := by
              intro w hw
              let w1 : Fin r → K := fun k => w ⟨k.val, by omega⟩
              let w2 : Fin d → K := fun k => w ⟨r + k.val, by omega⟩
              have hCw : matMulVec C (f2 w) = w1 := by
                have hf2eq : f2 w = fun i => matMulVec R w1 i + matMulVec Kker w2 i := rfl
                rw [hf2eq, matMulVec_add, ← matMulVec_rectMul, hCR, matMulVec_id, ← matMulVec_rectMul, hC_Kker]
                funext k; unfold matMulVec; rw [finSum_congr (fun _ => zero_mul _), finSum_zero, add_zero]
              have hw1 : w1 = (fun _ => 0) := by rw [← hCw, hw]; funext k; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
              have hKw2 : matMulVec Kker w2 = (fun _ => 0) := by
                funext i; have hi := congrFun hw i
                have hR0 : matMulVec R w1 i = 0 := by
                  unfold matMulVec; rw [finSum_congr (fun k => by rw [congrFun hw1 k, mul_zero]), finSum_zero]
                change matMulVec R w1 i + matMulVec Kker w2 i = 0 at hi
                rw [hR0, zero_add] at hi; exact hi
              have hw2 : w2 = (fun _ => 0) := by
                calc w2 = matMulVec (rectMul Lker Kker) w2 := by rw [hLK_ker, matMulVec_id]
                  _ = matMulVec Lker (matMulVec Kker w2) := matMulVec_rectMul _ _ _
                  _ = matMulVec Lker (fun _ => 0) := by rw [hKw2]
                  _ = (fun _ => 0) := by funext k; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
              funext t
              by_cases ht : t.val < r
              · exact congrFun hw1 ⟨t.val, ht⟩
              · have := congrFun hw2 ⟨t.val - r, by omega⟩
                dsimp only [w2] at this
                have heq : (⟨r + (t.val - r), by omega⟩ : Fin (r + d)) = t := Fin.ext (by dsimp; omega)
                rw [heq] at this; exact this
            have hle2 := linInj_le_dim (r + d) n f2 hf2_scale hf2_add hf2_inj
            omega
          let k := mu.val.length
          let bw : Fin n → Fin k → K := fun i m =>
            let botIdx : Fin r := ⟨listOff mu.val m.val, by
              have h1 := listOff_add_lt mu.val m.val m.isLt
              have h2 := listAt_pos mu.val m.val mu.2.1 m.isLt
              have h3 := mu.2.2
              omega⟩
            rectMul B Qim i botIdx
          have hC_bw : rectMul C bw = fun _ _ => 0 := by
            funext i m
            have hm_lt : listOff mu.val m.val < r := by
              have h1 := listOff_add_lt mu.val m.val m.isLt
              have h2 := listAt_pos mu.val m.val mu.2.1 m.isLt
              have h3 := mu.2.2
              omega
            let botIdx : Fin r := ⟨listOff mu.val m.val, hm_lt⟩
            have h1 : (fun l => C i l * bw l m) = fun l => C i l * rectMul B Qim l botIdx := rfl
            change rectMul C (rectMul B Qim) i botIdx = 0
            rw [← rectMul_assoc C B Qim]
            change rectMul Xim Qim i botIdx = 0
            rw [hXim_Qim]
            unfold rectMul
            trans (finSum (fun _ : Fin r => (0 : K)))
            · apply finSum_congr; intro l
              unfold jordanMat
              have hf0 := inJordanSuper_listOff_false mu.val 0 m.val l.val m.isLt
              rw [Nat.zero_add] at hf0
              change Qim i l * (if inJordanSuper mu.val 0 l.val (listOff mu.val m.val) = true then 1 else 0) = 0
              rw [hf0]; simp [mul_zero]
            · exact finSum_zero
          let Z : Fin d → Fin k → K := rectMul Cker bw
          have hKZ : rectMul Kker Z = bw := by
            have hproj_bw : rectMul projKerX bw = bw := by
              funext i m; unfold rectMul projKerX matSub matId
              have hterm : finSum (fun l : Fin n => ((if i = l then 1 else 0) - rectMul R C i l) * bw l m) =
                  finSum (fun l : Fin n => (if i = l then 1 else 0) * bw l m - rectMul R C i l * bw l m) := by
                apply finSum_congr; intro l; exact sub_mul _ _ _
              rw [hterm]; simp only [sub_eq_add_neg]; rw [finSum_add]
              have ha : finSum (fun l : Fin n => (if i = l then 1 else 0) * bw l m) = bw i m := by
                rw [finSum_single i]; simp
                intro l hl; rw [if_neg hl.symm, zero_mul]
              have hb : finSum (fun l : Fin n => -(rectMul R C i l * bw l m)) = 0 := by
                have hmat : finSum (fun l : Fin n => rectMul R C i l * bw l m) =
                    rectMul R (rectMul C bw) i m := by
                  change rectMul (rectMul R C) bw i m = _
                  rw [rectMul_assoc]
                have hneg : finSum (fun l : Fin n => -(rectMul R C i l * bw l m)) =
                    -finSum (fun l : Fin n => rectMul R C i l * bw l m) :=
                  finSum_neg_dist _
                rw [hneg, hmat, hC_bw]
                have hz : rectMul R (fun (_ : Fin r) (_ : Fin k) => (0 : K)) i m = 0 := by
                  unfold rectMul; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
                rw [hz, neg_zero]
              rw [ha, hb, add_zero]
            calc rectMul Kker Z = rectMul (rectMul Kker Cker) bw := (rectMul_assoc _ _ _).symm
              _ = rectMul projKerX bw := by rw [hKC_ker]
              _ = bw := hproj_bw
          have hZ_inj : ∀ u : Fin k → K, matMulVec Z u = (fun _ => 0) → u = (fun _ => 0) := by
            intro u hu
            have hbwu : matMulVec bw u = (fun _ => 0) := by
              rw [← hKZ, matMulVec_rectMul, hu]
              funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
            let w : Fin r → K := fun j => finSum (fun m : Fin k =>
              if j.val = listOff mu.val m.val then u m else 0)
            have hbw_eq : matMulVec bw u = matMulVec B (matMulVec Qim w) := by
              funext i
              have h1 : matMulVec bw u i = finSum (fun m : Fin k => u m * rectMul B Qim i ⟨listOff mu.val m.val, by
                  have h1 := listOff_add_lt mu.val m.val m.isLt
                  have h2 := listAt_pos mu.val m.val mu.2.1 m.isLt
                  have h3 := mu.2.2; omega⟩) := by
                unfold matMulVec; apply finSum_congr; intro m; rw [mul_comm]
              rw [h1]
              have h2 : matMulVec B (matMulVec Qim w) i = matMulVec (rectMul B Qim) w i := (matMulVec_rectMul B Qim w |> fun h => congrFun h i).symm
              rw [h2]; unfold matMulVec
              have hsw : finSum (fun j : Fin r => rectMul B Qim i j * w j) =
                  finSum (fun m : Fin k => u m * finSum (fun j : Fin r =>
                    if j.val = listOff mu.val m.val then rectMul B Qim i j else 0)) := by
                trans (finSum (fun j : Fin r => finSum (fun m : Fin k =>
                    u m * (if j.val = listOff mu.val m.val then rectMul B Qim i j else 0))))
                · apply finSum_congr; intro j; dsimp only [w]
                  rw [← finSum_mul_left]
                  apply finSum_congr; intro m
                  by_cases hjm : j.val = listOff mu.val m.val
                  · rw [if_pos hjm, if_pos hjm, mul_comm]
                  · rw [if_neg hjm, if_neg hjm, mul_zero, mul_zero]
                rw [finSum_swap]
                apply finSum_congr; intro m; rw [← finSum_mul_left]
              rw [hsw]
              apply finSum_congr; intro m
              have hm_lt : listOff mu.val m.val < r := by
                have h1 := listOff_add_lt mu.val m.val m.isLt
                have h2 := listAt_pos mu.val m.val mu.2.1 m.isLt
                have h3 := mu.2.2; omega
              rw [finSum_single ⟨listOff mu.val m.val, hm_lt⟩]
              · simp
              · intro j hj
                rw [if_neg (fun heq => hj (Fin.ext heq))]
            rw [hbw_eq] at hbwu
            have hw0 : w = (fun _ => 0) := by
              have hQim_w : matMulVec Qim w = (fun _ => 0) := by
                calc matMulVec Qim w = matMulVec (rectMul L B) (matMulVec Qim w) := by rw [hLB, matMulVec_id]
                  _ = matMulVec L (matMulVec B (matMulVec Qim w)) := matMulVec_rectMul _ _ _
                  _ = matMulVec L (fun _ => 0) := by rw [hbwu]
                  _ = (fun _ => 0) := by funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
              calc w = matMulVec (rectMul Pim Qim) w := by rw [show rectMul Pim Qim = matId from hPQim, matMulVec_id]
                _ = matMulVec Pim (matMulVec Qim w) := matMulVec_rectMul _ _ _
                _ = matMulVec Pim (fun _ => 0) := by rw [hQim_w]
                _ = (fun _ => 0) := by funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
            have hlistOff_inj : ∀ m1 m2 : Fin k, listOff mu.val m1.val = listOff mu.val m2.val → m1 = m2 := by
              intro m1 m2 heq
              have hmono : ∀ (parts : List Nat) (a b : Nat),
                  IsDescPos parts → a < b → b < parts.length → listOff parts a < listOff parts b := by
                intro parts
                induction parts with
                | nil => intro _ _ _ _ hb; simp at hb
                | cons x xs ihx =>
                    intro a b hp hab hb
                    have hx : 0 < x := by cases xs <;> simp [IsDescPos] at hp <;> omega
                    have hxs : IsDescPos xs := by cases xs <;> simp [IsDescPos] at hp ⊢; exact hp.2.2
                    cases a with
                    | zero =>
                        cases b with
                        | zero => omega
                        | succ b' => simp [listOff]; omega
                    | succ a' =>
                        cases b with
                        | zero => omega
                        | succ b' =>
                            simp [listOff]
                            exact ihx a' b' hxs (by omega) (by simp at hb; omega)
              by_cases hlt : m1.val < m2.val
              · exfalso; have := hmono mu.val m1.val m2.val mu.2.1 hlt m2.isLt; omega
              · by_cases hgt : m2.val < m1.val
                · exfalso; have := hmono mu.val m2.val m1.val mu.2.1 hgt m1.isLt; omega
                · exact Fin.ext (by omega)
            funext m
            have hm_lt : listOff mu.val m.val < r := by
              have h1 := listOff_add_lt mu.val m.val m.isLt
              have h2 := listAt_pos mu.val m.val mu.2.1 m.isLt
              have h3 := mu.2.2; omega
            have hwm := congrFun hw0 ⟨listOff mu.val m.val, hm_lt⟩
            dsimp only [w] at hwm
            rw [finSum_single m] at hwm
            · simpa using hwm
            · intro m' hm'
              rw [if_neg (fun heq => hm' (hlistOff_inj m' m heq.symm))]
          let ⟨rZ, hrZ_le, BZ, CZ, LZ, RZ, hBC_Z, hLB_Z, hZR_Z⟩ := rectFactor Z
          have hrZ_eq : rZ = k := by
            by_cases hlt : rZ < k
            · exfalso
              obtain ⟨u, hu_ne, hu_ker⟩ := rectKer CZ hlt
              apply hu_ne; apply hZ_inj u
              rw [← hBC_Z, matMulVec_rectMul, hu_ker]
              funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
            · omega
          subst hrZ_eq
          have hCR_Z : rectMul CZ RZ = matId := by
            have h1 : rectMul (matId (n := k) (K := K)) (rectMul CZ RZ) = rectMul CZ RZ := rectMul_id_left _
            rw [← h1, ← hLB_Z, rectMul_assoc, ← rectMul_assoc BZ CZ RZ, hBC_Z, hZR_Z, hLB_Z]
          have hRC_Z : matMul RZ CZ = matId := leftInv_eq_rightInv CZ RZ hCR_Z
          let L_Z : Fin k → Fin d → K := rectMul RZ LZ
          have hLZ_Z : rectMul L_Z Z = matId := by
            have h1 : rectMul (rectMul RZ LZ) (rectMul BZ CZ) = rectMul RZ (rectMul (rectMul LZ BZ) CZ) := by
              rw [rectMul_assoc, ← rectMul_assoc LZ BZ CZ]
            dsimp only [L_Z]
            rw [← hBC_Z, h1, hLB_Z, rectMul_id_left]; exact hRC_Z
          let projComp : Mat d K := matSub matId (rectMul Z L_Z)
          have hLZ_proj : rectMul L_Z projComp = fun _ _ => 0 := by
            funext i j; unfold rectMul projComp matSub matId
            have hterm : finSum (fun l : Fin d => L_Z i l * ((if l = j then 1 else 0) - rectMul Z L_Z l j)) =
                L_Z i j - rectMul (rectMul L_Z Z) L_Z i j := by
              have ht : finSum (fun l : Fin d => L_Z i l * ((if l = j then 1 else 0) - rectMul Z L_Z l j)) =
                  finSum (fun l : Fin d => L_Z i l * (if l = j then 1 else 0) - L_Z i l * rectMul Z L_Z l j) := by
                apply finSum_congr; intro l; exact mul_sub _ _ _
              rw [ht]; simp only [sub_eq_add_neg]; rw [finSum_add]
              have ha : finSum (fun l : Fin d => L_Z i l * (if l = j then 1 else 0)) = L_Z i j := by
                rw [finSum_single j]; simp; intro l hl; rw [if_neg hl, mul_zero]
              have hb : finSum (fun l : Fin d => -(L_Z i l * rectMul Z L_Z l j)) = -rectMul (rectMul L_Z Z) L_Z i j := by
                have hneg : finSum (fun l : Fin d => -(L_Z i l * rectMul Z L_Z l j)) =
                    -finSum (fun l : Fin d => L_Z i l * rectMul Z L_Z l j) :=
                  finSum_neg_dist _
                rw [hneg]; congr 1; unfold rectMul
                trans (finSum (fun l : Fin d => finSum (fun t : Fin k => (L_Z i l * Z l t) * L_Z t j)))
                · apply finSum_congr; intro l; rw [← finSum_mul_left]
                  apply finSum_congr; intro t; exact (mul_assoc _ _ _).symm
                rw [finSum_swap]
                apply finSum_congr; intro t; exact finSum_mul_right _ _
              rw [ha, hb]
            rw [hterm, hLZ_Z, rectMul_id_left, sub_self]
          let ⟨dComp, _, Zcomp, Ccomp, Lcomp, Rcomp, hZC_comp, hLZ_comp, hproj_Rcomp⟩ := rectFactor projComp
          have hLZ_Zcomp : rectMul L_Z Zcomp = fun _ _ => 0 := by
            calc rectMul L_Z Zcomp = rectMul L_Z (rectMul projComp Rcomp) := by rw [hproj_Rcomp]
              _ = rectMul (rectMul L_Z projComp) Rcomp := (rectMul_assoc _ _ _).symm
              _ = fun _ _ => 0 := by
                  rw [hLZ_proj]; funext i j; unfold rectMul
                  trans (finSum (fun _ : Fin d => (0 : K)))
                  · apply finSum_congr; intro l; exact zero_mul _
                  · exact finSum_zero
          have hkd_eq : k + dComp = d := by
            let g1 : (Fin d → K) → (Fin (k + dComp) → K) := fun v t =>
              if ht : t.val < k then matMulVec L_Z v ⟨t.val, ht⟩
              else matMulVec Ccomp v ⟨t.val - k, by omega⟩
            have hg1_scale : ∀ a v, g1 (fun i => a * v i) = fun t => a * g1 v t := by
              intro a v; funext t; dsimp only [g1]
              by_cases ht : t.val < k
              · rw [dif_pos ht, dif_pos ht, matMulVec_scale]
              · rw [dif_neg ht, dif_neg ht, matMulVec_scale]
            have hg1_add : ∀ u v, g1 (fun i => u i + v i) = fun t => g1 u t + g1 v t := by
              intro u v; funext t; dsimp only [g1]
              by_cases ht : t.val < k
              · rw [dif_pos ht, dif_pos ht, dif_pos ht, matMulVec_add]
              · rw [dif_neg ht, dif_neg ht, dif_neg ht, matMulVec_add]
            have hg1_inj : ∀ v, g1 v = (fun _ => 0) → v = (fun _ => 0) := by
              intro v hv
              have hLv : matMulVec L_Z v = (fun _ => 0) := by
                funext t; have ht := congrFun hv ⟨t.val, by omega⟩
                dsimp only [g1] at ht; rw [dif_pos t.isLt] at ht; exact ht
              have hCv : matMulVec Ccomp v = (fun _ => 0) := by
                funext t; have ht := congrFun hv ⟨k + t.val, by omega⟩
                dsimp only [g1] at ht; rw [dif_neg (by omega)] at ht
                have hsub : k + t.val - k = t.val := Nat.add_sub_cancel_left k t.val
                simpa [hsub] using ht
              have hpv : matMulVec projComp v = v := by
                funext i; unfold matMulVec projComp matSub matId
                have hterm : finSum (fun j : Fin d => ((if i = j then 1 else 0) - rectMul Z L_Z i j) * v j) =
                    finSum (fun j : Fin d => (if i = j then 1 else 0) * v j - rectMul Z L_Z i j * v j) := by
                  apply finSum_congr; intro j; exact sub_mul _ _ _
                rw [hterm]; simp only [sub_eq_add_neg]; rw [finSum_add]
                have ha : finSum (fun j : Fin d => (if i = j then 1 else 0) * v j) = v i := by
                  rw [finSum_single i]; simp; intro j hj; rw [if_neg hj.symm, zero_mul]
                have hb : finSum (fun j : Fin d => -(rectMul Z L_Z i j * v j)) = 0 := by
                  have hmat : finSum (fun j : Fin d => rectMul Z L_Z i j * v j) =
                      matMulVec Z (matMulVec L_Z v) i := by
                    change matMulVec (rectMul Z L_Z) v i = _; rw [matMulVec_rectMul]
                  have hneg : finSum (fun j : Fin d => -(rectMul Z L_Z i j * v j)) =
                      -finSum (fun j : Fin d => rectMul Z L_Z i j * v j) :=
                    finSum_neg_dist _
                  rw [hneg, hmat, hLv]
                  have hz : matMulVec Z (fun _ => 0) i = 0 := by
                    unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
                  rw [hz, neg_zero]
                rw [ha, hb, add_zero]
              calc v = matMulVec projComp v := hpv.symm
                _ = matMulVec (rectMul Zcomp Ccomp) v := by rw [hZC_comp]
                _ = matMulVec Zcomp (matMulVec Ccomp v) := matMulVec_rectMul _ _ _
                _ = matMulVec Zcomp (fun _ => 0) := by rw [hCv]
                _ = (fun _ => 0) := by funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
            have hle1 := linInj_le_dim d (k + dComp) g1 hg1_scale hg1_add hg1_inj
            let g2 : (Fin (k + dComp) → K) → (Fin d → K) := fun w i =>
              matMulVec Z (fun t => w ⟨t.val, by omega⟩) i +
              matMulVec Zcomp (fun t => w ⟨k + t.val, by omega⟩) i
            have hg2_scale : ∀ a w, g2 (fun t => a * w t) = fun i => a * g2 w i := by
              intro a w; funext i; dsimp only [g2]
              have h1 := congrFun (matMulVec_scale Z a (fun t => w ⟨t.val, by omega⟩)) i
              have h2 := congrFun (matMulVec_scale Zcomp a (fun t => w ⟨k + t.val, by omega⟩)) i
              rw [h1, h2, ← mul_add]
            have hg2_add : ∀ w1 w2, g2 (fun t => w1 t + w2 t) = fun i => g2 w1 i + g2 w2 i := by
              intro w1 w2; funext i; dsimp only [g2]
              have h1 := congrFun (matMulVec_add Z (fun t => w1 ⟨t.val, by omega⟩) (fun t => w2 ⟨t.val, by omega⟩)) i
              have h2 := congrFun (matMulVec_add Zcomp (fun t => w1 ⟨k + t.val, by omega⟩) (fun t => w2 ⟨k + t.val, by omega⟩)) i
              rw [h1, h2]
              let a := matMulVec Z (fun t => w1 ⟨t.val, by omega⟩) i
              let b := matMulVec Z (fun t => w2 ⟨t.val, by omega⟩) i
              let c := matMulVec Zcomp (fun t => w1 ⟨k + t.val, by omega⟩) i
              let d := matMulVec Zcomp (fun t => w2 ⟨k + t.val, by omega⟩) i
              change (a + b) + (c + d) = (a + c) + (b + d)
              rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]
            have hg2_inj : ∀ w, g2 w = (fun _ => 0) → w = (fun _ => 0) := by
              intro w hw
              let w1 : Fin k → K := fun t => w ⟨t.val, by omega⟩
              let w2 : Fin dComp → K := fun t => w ⟨k + t.val, by omega⟩
              have hLw : matMulVec L_Z (g2 w) = w1 := by
                have hg2eq : g2 w = fun i => matMulVec Z w1 i + matMulVec Zcomp w2 i := rfl
                rw [hg2eq, matMulVec_add, ← matMulVec_rectMul, hLZ_Z, matMulVec_id, ← matMulVec_rectMul, hLZ_Zcomp]
                funext t; unfold matMulVec; rw [finSum_congr (fun _ => zero_mul _), finSum_zero, add_zero]
              have hw1 : w1 = (fun _ => 0) := by rw [← hLw, hw]; funext t; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
              have hZw2 : matMulVec Zcomp w2 = (fun _ => 0) := by
                funext i; have hi := congrFun hw i
                have hZ0 : matMulVec Z w1 i = 0 := by
                  unfold matMulVec; rw [finSum_congr (fun t => by rw [congrFun hw1 t, mul_zero]), finSum_zero]
                change matMulVec Z w1 i + matMulVec Zcomp w2 i = 0 at hi
                rw [hZ0, zero_add] at hi; exact hi
              have hw2 : w2 = (fun _ => 0) := by
                calc w2 = matMulVec (rectMul Lcomp Zcomp) w2 := by rw [hLZ_comp, matMulVec_id]
                  _ = matMulVec Lcomp (matMulVec Zcomp w2) := matMulVec_rectMul _ _ _
                  _ = matMulVec Lcomp (fun _ => 0) := by rw [hZw2]
                  _ = (fun _ => 0) := by funext t; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
              funext t
              by_cases ht : t.val < k
              · exact congrFun hw1 ⟨t.val, ht⟩
              · have := congrFun hw2 ⟨t.val - k, by omega⟩
                dsimp only [w2] at this
                have heq : (⟨k + (t.val - k), by omega⟩ : Fin (k + dComp)) = t := Fin.ext (by dsimp; omega)
                rw [heq] at this; exact this
            have hle2 := linInj_le_dim (k + dComp) d g2 hg2_scale hg2_add hg2_inj
            omega
          let lamParts : List Nat := mu.val.map (· + 1) ++ List.replicate dComp 1
          have hlam_desc : IsDescPos lamParts := isDescPos_map_succ_rep mu.val dComp mu.2.1
          have hlam_sum : listSum lamParts = n := by
            rw [listSum_map_succ_rep, mu.2.2]; omega
          let lam : Partition n := ⟨lamParts, hlam_desc, hlam_sum⟩
          let colVec : Fin n → (Fin n → K) := fun j =>
            if hj : j.val < r + k then
              let p := findBlock j.val 0 mu.val
              let m := p.1
              let s := p.2
              if hs : s < listAt mu.val m then
                fun i => rectMul B Qim i ⟨listOff mu.val m + s, by
                  have hb := findBlock_spec mu.val 0 j.val (by have h := listSum_map_succ_rep mu.val 0; simp at h; rw [h, mu.2.2]; exact hj)
                  have h1 := listOff_add_lt mu.val m (by simpa using hb.1)
                  have h2 := mu.2.2
                  omega⟩
              else
                fun i => rectMul R Qim i ⟨listOff mu.val m + listAt mu.val m - 1, by
                  have hb := findBlock_spec mu.val 0 j.val (by have h := listSum_map_succ_rep mu.val 0; simp at h; rw [h, mu.2.2]; exact hj)
                  have h1 := listOff_add_lt mu.val m (by simpa using hb.1)
                  have hpos := listAt_pos mu.val m mu.2.1 (by simpa using hb.1)
                  have h2 := mu.2.2
                  omega⟩
            else
              fun i => rectMul Kker Zcomp i ⟨j.val - (r + k), by omega⟩
          let Pinv : Mat n K := fun i j => colVec j i
          have hXP_eq : matMul X Pinv = matMul Pinv (jordanMat (K := K) lam) := by
            funext i j
            change matMulVec X (colVec j) i = matMulVec Pinv (fun l => jordanMat (K := K) lam l j) i
            by_cases hj : j.val < r + k
            · have hb := findBlock_spec mu.val 0 j.val (by have h := listSum_map_succ_rep mu.val 0; simp at h; rw [h, mu.2.2]; exact hj)
              dsimp only at hb
              let m := (findBlock j.val 0 mu.val).1
              let s := (findBlock j.val 0 mu.val).2
              have hm_lt : m < mu.val.length := by simpa using hb.1
              have hs_le : s < listAt mu.val m + 1 := by simpa using hb.2.1
              have hj_eq : j.val = (listOff mu.val m + m) + s := by simpa using hb.2.2
              by_cases hs : s < listAt mu.val m
              · have hcol : colVec j = fun i' => rectMul B Qim i' ⟨listOff mu.val m + s, by
                    have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩ := by
                  funext i'; dsimp only [colVec]; rw [dif_pos hj, dif_pos hs]
                rw [hcol]
                by_cases hs0 : s = 0
                · have hLHS : matMulVec X (fun i' => rectMul B Qim i' ⟨listOff mu.val m + s, by
                      have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩) i = 0 := by
                    change rectMul X (rectMul B Qim) i ⟨listOff mu.val m + s, _⟩ = 0
                    calc rectMul X (rectMul B Qim) i ⟨listOff mu.val m + s, _⟩
                        = rectMul (rectMul X B) Qim i ⟨listOff mu.val m + s, _⟩ := by rw [← rectMul_assoc X B Qim]
                      _ = rectMul (rectMul B Xim) Qim i ⟨listOff mu.val m + s, _⟩ := by
                            have hXB1 : rectMul X B = rectMul B Xim := by
                              rw [← hBC, rectMul_assoc B C B]
                            rw [hXB1]
                      _ = rectMul B (rectMul Xim Qim) i ⟨listOff mu.val m + s, _⟩ := by rw [rectMul_assoc B Xim Qim]
                      _ = rectMul B (rectMul Qim (jordanMat (K := K) mu)) i ⟨listOff mu.val m + s, _⟩ := by rw [hXim_Qim]
                      _ = rectMul (rectMul B Qim) (jordanMat (K := K) mu) i ⟨listOff mu.val m + s, _⟩ := by
                            rw [← rectMul_assoc B Qim (jordanMat (K := K) mu)]
                      _ = 0 := by
                          unfold rectMul
                          trans (finSum (fun _ : Fin r => (0 : K)))
                          · apply finSum_congr; intro l
                            unfold jordanMat
                            have hsub0 : listOff mu.val m + s = listOff mu.val m := by omega
                            simp only [hsub0]
                            have hf0 := inJordanSuper_listOff_false mu.val 0 m l.val hm_lt
                            rw [Nat.zero_add] at hf0
                            rw [hf0]; simp [mul_zero]
                          · exact finSum_zero
                  have hRHS : matMulVec Pinv (fun l => jordanMat (K := K) lam l j) i = 0 := by
                    unfold matMulVec
                    trans (finSum (fun _ : Fin n => (0 : K)))
                    · apply finSum_congr; intro l
                      unfold jordanMat
                      have hjoff : j.val = listOff lamParts m := by
                        have hmo := listOff_map_succ_rep mu.val dComp m (Nat.le_of_lt hm_lt)
                        change listOff lamParts m = listOff mu.val m + m at hmo
                        omega
                      have hf : inJordanSuper lamParts 0 l.val j.val = false := by
                        rw [hjoff]
                        have hf0 := inJordanSuper_listOff_false lamParts 0 m l.val (by simp [lamParts]; omega)
                        rw [Nat.zero_add] at hf0
                        exact hf0
                      dsimp only [lam]; rw [hf]; simp [mul_zero]
                    · exact finSum_zero
                  rw [hLHS, hRHS]
                · have hLHS : matMulVec X (fun i' => rectMul B Qim i' ⟨listOff mu.val m + s, by
                      have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩) i =
                      rectMul B Qim i ⟨listOff mu.val m + (s - 1), by
                      have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩ := by
                    change rectMul X (rectMul B Qim) i ⟨listOff mu.val m + s, _⟩ = _
                    calc rectMul X (rectMul B Qim) i ⟨listOff mu.val m + s, _⟩
                        = rectMul (rectMul B Qim) (jordanMat (K := K) mu) i ⟨listOff mu.val m + s, _⟩ := by
                            have hXB1 : rectMul X B = rectMul B Xim := by
                              rw [← hBC, rectMul_assoc B C B]
                            rw [← rectMul_assoc X B Qim, hXB1, rectMul_assoc B Xim Qim, hXim_Qim,
                                ← rectMul_assoc B Qim (jordanMat (K := K) mu)]
                      _ = rectMul B Qim i ⟨listOff mu.val m + (s - 1), _⟩ := by
                          unfold rectMul
                          have hl_lt : listOff mu.val m + (s - 1) < r := by
                            have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega
                          rw [finSum_single ⟨listOff mu.val m + (s - 1), hl_lt⟩]
                          · unfold jordanMat
                            have hsup := inJordanSuper_listAt mu.val 0 m (s - 1) hm_lt (by omega)
                            have heq1 : 0 + listOff mu.val m + (s - 1) + 1 = listOff mu.val m + s := by omega
                            have heq2 : 0 + listOff mu.val m + (s - 1) = listOff mu.val m + (s - 1) := by omega
                            rw [heq1, heq2] at hsup
                            rw [hsup, if_pos rfl, mul_one]
                          · intro l hl
                            unfold jordanMat
                            cases hs' : inJordanSuper mu.val 0 l.val (listOff mu.val m + s)
                            · simp [mul_zero]
                            · exfalso; apply hl
                              have hb' := inJordanSuper_bound mu.val 0 l.val (listOff mu.val m + s) hs'
                              exact Fin.ext (by dsimp; omega)
                  have hRHS : matMulVec Pinv (fun l => jordanMat (K := K) lam l j) i =
                      Pinv i ⟨j.val - 1, by omega⟩ := by
                    unfold matMulVec
                    rw [finSum_single ⟨j.val - 1, by omega⟩]
                    · unfold jordanMat
                      have hsup := inJordanSuper_listAt lamParts 0 m (s - 1)
                        (by simp [lamParts]; omega) (by
                          have hma := listAt_map_succ_rep mu.val dComp m hm_lt
                          change listAt lamParts m = listAt mu.val m + 1 at hma; omega)
                      have hmap_off : listOff lamParts m = listOff mu.val m + m :=
                        listOff_map_succ_rep mu.val dComp m (Nat.le_of_lt hm_lt)
                      rw [Nat.zero_add, hmap_off] at hsup
                      have heq1 : (listOff mu.val m + m) + (s - 1) = j.val - 1 := by omega
                      have heq2 : (listOff mu.val m + m) + (s - 1) + 1 = j.val := by omega
                      rw [heq2, heq1] at hsup
                      dsimp only [lam]; rw [hsup, if_pos rfl, mul_one]
                    · intro l hl
                      unfold jordanMat; dsimp only [lam]
                      cases hs' : inJordanSuper lamParts 0 l.val j.val
                      · simp [mul_zero]
                      · exfalso; apply hl
                        have hb' := inJordanSuper_bound lamParts 0 l.val j.val hs'
                        exact Fin.ext (by dsimp; omega)
                  have hcol_prev : Pinv i ⟨j.val - 1, by omega⟩ =
                      rectMul B Qim i ⟨listOff mu.val m + (s - 1), by
                        have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩ := by
                    dsimp only [Pinv, colVec]
                    rw [dif_pos (by omega)]
                    have hfb : findBlock (j.val - 1) 0 mu.val = (m, s - 1) := by
                      have h1 := findBlock_eval mu.val 0 m (s - 1) hm_lt (by omega)
                      have h2 : (listOff mu.val m + m) + (s - 1) = j.val - 1 := by omega
                      rw [← h2, h1]; simp
                    have hfb1 : (findBlock (j.val - 1) 0 mu.val).1 = m := by rw [hfb]
                    have hfb2 : (findBlock (j.val - 1) 0 mu.val).2 = s - 1 := by rw [hfb]
                    rw [dif_pos (by rw [hfb1, hfb2]; omega)]
                    congr 1; exact Fin.ext (by dsimp; rw [hfb1, hfb2])
                  rw [hLHS, hRHS, hcol_prev]
              · have hseq : s = listAt mu.val m := by omega
                have hcol : colVec j = fun i' => rectMul R Qim i' ⟨listOff mu.val m + listAt mu.val m - 1, by
                    have h1 := listOff_add_lt mu.val m hm_lt
                    have hpos := listAt_pos mu.val m mu.2.1 hm_lt
                    have h2 := mu.2.2; omega⟩ := by
                  funext i'; dsimp only [colVec]; rw [dif_pos hj, dif_neg hs]
                rw [hcol]
                have hLHS : matMulVec X (fun i' => rectMul R Qim i' ⟨listOff mu.val m + listAt mu.val m - 1, by
                    have h1 := listOff_add_lt mu.val m hm_lt
                    have hpos := listAt_pos mu.val m mu.2.1 hm_lt
                    have h2 := mu.2.2; omega⟩) i =
                    rectMul B Qim i ⟨listOff mu.val m + listAt mu.val m - 1, by
                    have h1 := listOff_add_lt mu.val m hm_lt
                    have hpos := listAt_pos mu.val m mu.2.1 hm_lt
                    have h2 := mu.2.2; omega⟩ := by
                  change rectMul X (rectMul R Qim) i _ = _
                  rw [← rectMul_assoc X R Qim, hXR]
                have hRHS : matMulVec Pinv (fun l => jordanMat (K := K) lam l j) i =
                    Pinv i ⟨j.val - 1, by omega⟩ := by
                  unfold matMulVec
                  have hpos := listAt_pos mu.val m mu.2.1 hm_lt
                  rw [finSum_single ⟨j.val - 1, by omega⟩]
                  · unfold jordanMat
                    have hsup := inJordanSuper_listAt lamParts 0 m (s - 1)
                      (by simp [lamParts]; omega) (by
                        have hma := listAt_map_succ_rep mu.val dComp m hm_lt
                        change listAt lamParts m = listAt mu.val m + 1 at hma; omega)
                    have hmap_off : listOff lamParts m = listOff mu.val m + m :=
                      listOff_map_succ_rep mu.val dComp m (Nat.le_of_lt hm_lt)
                    rw [Nat.zero_add, hmap_off] at hsup
                    have heq1 : (listOff mu.val m + m) + (s - 1) = j.val - 1 := by omega
                    have heq2 : (listOff mu.val m + m) + (s - 1) + 1 = j.val := by omega
                    rw [heq2, heq1] at hsup
                    dsimp only [lam]; rw [hsup, if_pos rfl, mul_one]
                  · intro l hl
                    unfold jordanMat; dsimp only [lam]
                    cases hs' : inJordanSuper lamParts 0 l.val j.val
                    · simp [mul_zero]
                    · exfalso; apply hl
                      have hb' := inJordanSuper_bound lamParts 0 l.val j.val hs'
                      exact Fin.ext (by dsimp; omega)
                have hcol_prev : Pinv i ⟨j.val - 1, by omega⟩ =
                    rectMul B Qim i ⟨listOff mu.val m + listAt mu.val m - 1, by
                      have h1 := listOff_add_lt mu.val m hm_lt
                      have hpos := listAt_pos mu.val m mu.2.1 hm_lt
                      have h2 := mu.2.2; omega⟩ := by
                  dsimp only [Pinv, colVec]
                  have hpos := listAt_pos mu.val m mu.2.1 hm_lt
                  rw [dif_pos (by omega)]
                  have hfb : findBlock (j.val - 1) 0 mu.val = (m, listAt mu.val m - 1) := by
                    have h1 := findBlock_eval mu.val 0 m (listAt mu.val m - 1) hm_lt (by omega)
                    have h2 : (listOff mu.val m + m) + (listAt mu.val m - 1) = j.val - 1 := by omega
                    rw [← h2, h1]; simp
                  have hfb1 : (findBlock (j.val - 1) 0 mu.val).1 = m := by rw [hfb]
                  have hfb2 : (findBlock (j.val - 1) 0 mu.val).2 = listAt mu.val m - 1 := by rw [hfb]
                  rw [dif_pos (by rw [hfb1, hfb2]; omega)]
                  congr 1; exact Fin.ext (by dsimp; rw [hfb1, hfb2]; omega)
                rw [hLHS, hRHS, hcol_prev]
            · have hcol : colVec j = fun i' => rectMul Kker Zcomp i' ⟨j.val - (r + k), by omega⟩ := by
                funext i'; dsimp only [colVec]; rw [dif_neg hj]
              rw [hcol]
              have hLHS : matMulVec X (fun i' => rectMul Kker Zcomp i' ⟨j.val - (r + k), by omega⟩) i = 0 := by
                change rectMul X (rectMul Kker Zcomp) i ⟨j.val - (r + k), _⟩ = 0
                have hXK : rectMul X Kker = fun _ _ => 0 := by
                  rw [← hBC, rectMul_assoc B C Kker, hC_Kker]
                  funext a b; unfold rectMul
                  rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
                rw [← rectMul_assoc X Kker Zcomp, hXK]
                unfold rectMul
                rw [finSum_congr (fun _ => zero_mul _), finSum_zero]
              have hRHS : matMulVec Pinv (fun l => jordanMat (K := K) lam l j) i = 0 := by
                unfold matMulVec
                trans (finSum (fun _ : Fin n => (0 : K)))
                · apply finSum_congr; intro l
                  unfold jordanMat
                  have hf : inJordanSuper lamParts 0 l.val j.val = false := by
                    cases hs : inJordanSuper lamParts 0 l.val j.val
                    · rfl
                    · exfalso
                      have hgen : ∀ (parts : List Nat) (off c l0 j0 : Nat),
                          off + listSum (parts.map (· + 1)) ≤ j0 →
                          inJordanSuper (parts.map (· + 1) ++ List.replicate c 1) off l0 j0 = false := by
                        intro parts
                        induction parts with
                        | nil =>
                            intro off c l0 j0 _
                            simp only [List.map_nil, List.nil_append]
                            have hrep : ∀ (c' off' : Nat), inJordanSuper (List.replicate c' 1) off' l0 j0 = false := by
                              intro c'; induction c' with
                              | zero => intro _; rfl
                              | succ c'' ihc =>
                                  intro off'; simp only [List.replicate, inJordanSuper]
                                  rw [if_neg (by omega)]; exact ihc (off' + 1)
                            exact hrep c off
                        | cons a rest ih =>
                            intro off c l0 j0 hj0
                            simp only [List.map_cons, List.cons_append, inJordanSuper]
                            simp only [List.map_cons, listSum] at hj0
                            rw [if_neg (by omega)]
                            exact ih (off + (a + 1)) c l0 j0 (by omega)
                      have hsum_map : 0 + listSum (mu.val.map (· + 1)) ≤ j.val := by
                        have := listSum_map_succ_rep mu.val 0
                        simp at this
                        rw [mu.2.2] at this
                        omega
                      have hfalse := hgen mu.val 0 dComp l.val j.val hsum_map
                      rw [hfalse] at hs; cases hs
                  dsimp only [lam]; rw [hf]; simp [mul_zero]
                · exact finSum_zero
              rw [hLHS, hRHS]
          have hPinv_inj : ∀ c : Fin n → K, matMulVec Pinv c = (fun _ => 0) → c = (fun _ => 0) := by
            intro c hc
            have hC_Pc : matMulVec C (matMulVec Pinv c) = (fun _ => 0) := by
              rw [hc]; funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
            have hPim_C_col : ∀ j : Fin n,
                matMulVec Pim (matMulVec C (colVec j)) =
                if hj : j.val < r + k then
                  let p := findBlock j.val 0 mu.val
                  let m := p.1
                  let s := p.2
                  if hs : s = 0 then (fun _ => 0)
                  else stdBasis ⟨listOff mu.val m + (s - 1), by
                    have hb := findBlock_spec mu.val 0 j.val (by have h := listSum_map_succ_rep mu.val 0; simp at h; rw [h, mu.2.2]; exact hj)
                    have h1 := listOff_add_lt mu.val m (by simpa using hb.1)
                    have h2 := mu.2.2
                    have h3 : s < listAt mu.val m + 1 := by simpa using hb.2.1
                    omega⟩
                else (fun _ => 0) := by
              intro j
              by_cases hj : j.val < r + k
              · rw [dif_pos hj]
                have hb := findBlock_spec mu.val 0 j.val (by have h := listSum_map_succ_rep mu.val 0; simp at h; rw [h, mu.2.2]; exact hj)
                dsimp only at hb
                let m := (findBlock j.val 0 mu.val).1
                let s := (findBlock j.val 0 mu.val).2
                have hm_lt : m < mu.val.length := by simpa using hb.1
                have hs_le : s < listAt mu.val m + 1 := by simpa using hb.2.1
                by_cases hs : s < listAt mu.val m
                · have hcol : colVec j = fun i' => rectMul B Qim i' ⟨listOff mu.val m + s, by
                      have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩ := by
                    funext i'; dsimp only [colVec]; rw [dif_pos hj, dif_pos hs]
                  rw [hcol]
                  have hCcol : matMulVec C (fun i' => rectMul B Qim i' ⟨listOff mu.val m + s, by
                      have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩) =
                      fun i' => rectMul Qim (jordanMat (K := K) mu) i' ⟨listOff mu.val m + s, by
                        have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩ := by
                    funext i'
                    change rectMul C (rectMul B Qim) i' _ = _
                    rw [← rectMul_assoc C B Qim]
                    change rectMul Xim Qim i' _ = _
                    rw [hXim_Qim]
                  rw [hCcol]
                  have hPcol : matMulVec Pim (fun i' => rectMul Qim (jordanMat (K := K) mu) i'
                      ⟨listOff mu.val m + s, by have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩) =
                      fun i' => jordanMat (K := K) mu i' ⟨listOff mu.val m + s, by
                        have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩ := by
                    funext i'
                    change rectMul Pim (rectMul Qim (jordanMat (K := K) mu)) i' _ = _
                    rw [← rectMul_assoc Pim Qim (jordanMat (K := K) mu)]
                    change rectMul (matMul Pim Qim) (jordanMat (K := K) mu) i' _ = _
                    rw [hPQim, rectMul_id_left (jordanMat (K := K) mu)]
                  rw [hPcol]
                  by_cases hs0 : s = 0
                  · rw [dif_pos hs0]
                    funext i'; unfold jordanMat
                    have hsub0 : listOff mu.val m + s = listOff mu.val m := by omega
                    simp only [hsub0]
                    have hf0 := inJordanSuper_listOff_false mu.val 0 m i'.val hm_lt
                    rw [Nat.zero_add] at hf0
                    rw [hf0]; rfl
                  · rw [dif_neg hs0]
                    funext i'; unfold jordanMat stdBasis
                    by_cases hi : i' = ⟨listOff mu.val m + (s - 1), by
                        have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩
                    · rw [hi, if_pos rfl]
                      have hsup := inJordanSuper_listAt mu.val 0 m (s - 1) hm_lt (by omega)
                      have heq1 : 0 + listOff mu.val m + (s - 1) + 1 = listOff mu.val m + s := by omega
                      have heq2 : 0 + listOff mu.val m + (s - 1) = listOff mu.val m + (s - 1) := by omega
                      rw [heq1, heq2] at hsup
                      rw [if_pos hsup]
                    · rw [if_neg hi]
                      cases hs' : inJordanSuper mu.val 0 i'.val (listOff mu.val m + s)
                      · rfl
                      · exfalso; apply hi
                        have hb' := inJordanSuper_bound mu.val 0 i'.val (listOff mu.val m + s) hs'
                        exact Fin.ext (by dsimp; omega)
                · have hseq : s = listAt mu.val m := by omega
                  have hpos := listAt_pos mu.val m mu.2.1 hm_lt
                  have hs0 : s ≠ 0 := by omega
                  rw [dif_neg hs0]
                  have hcol : colVec j = fun i' => rectMul R Qim i' ⟨listOff mu.val m + listAt mu.val m - 1, by
                      have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩ := by
                    funext i'; dsimp only [colVec]; rw [dif_pos hj, dif_neg hs]
                  rw [hcol]
                  have hCcol : matMulVec C (fun i' => rectMul R Qim i' ⟨listOff mu.val m + listAt mu.val m - 1, by
                      have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩) =
                      fun i' => Qim i' ⟨listOff mu.val m + listAt mu.val m - 1, by
                        have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega⟩ := by
                    funext i'
                    change rectMul C (rectMul R Qim) i' _ = _
                    rw [← rectMul_assoc C R Qim, hCR, rectMul_id_left Qim]
                  rw [hCcol]
                  funext i'
                  change matMul Pim Qim i' _ = _
                  rw [hPQim]
                  unfold matId stdBasis
                  congr 1; apply propext; constructor
                  · intro h; exact Fin.ext (by
                      have := congrArg Fin.val h; dsimp only at this
                      change i'.val = listOff mu.val m + listAt mu.val m - 1 at this
                      change i'.val = listOff mu.val m + (s - 1); omega)
                  · intro h; exact Fin.ext (by
                      have := congrArg Fin.val h; dsimp only at this
                      change i'.val = listOff mu.val m + (s - 1) at this
                      change i'.val = listOff mu.val m + listAt mu.val m - 1; omega)
              · rw [dif_neg hj]
                have hcol : colVec j = fun i' => rectMul Kker Zcomp i' ⟨j.val - (r + k), by omega⟩ := by
                  funext i'; dsimp only [colVec]; rw [dif_neg hj]
                rw [hcol]
                have hCcol : matMulVec C (fun i' => rectMul Kker Zcomp i' ⟨j.val - (r + k), by omega⟩) = (fun _ => 0) := by
                  funext i'
                  change rectMul C (rectMul Kker Zcomp) i' _ = 0
                  rw [← rectMul_assoc C Kker Zcomp, hC_Kker]
                  unfold rectMul
                  trans (finSum (fun _ : Fin d => (0 : K)))
                  · apply finSum_congr; intro l; exact zero_mul _
                  · exact finSum_zero
                rw [hCcol]
                funext i'; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
            have hPim_C_Pc : matMulVec Pim (matMulVec C (matMulVec Pinv c)) = (fun _ => 0) := by
              rw [hC_Pc]; funext i; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
            have hsum_Pim : matMulVec Pim (matMulVec C (matMulVec Pinv c)) =
                fun idx => finSum (fun j : Fin n => c j * matMulVec Pim (matMulVec C (colVec j)) idx) := by
              funext idx
              have h1 : matMulVec Pinv c = fun i => finSum (fun j : Fin n => c j * colVec j i) := by
                funext i; unfold matMulVec; apply finSum_congr; intro j; exact mul_comm _ _
              rw [h1]
              trans (finSum (fun i1 : Fin r => Pim idx i1 * finSum (fun j : Fin n =>
                  c j * matMulVec C (colVec j) i1)))
              · unfold matMulVec; apply finSum_congr; intro i1; congr 1
                trans (finSum (fun l : Fin n => finSum (fun j : Fin n => c j * (C i1 l * colVec j l))))
                · apply finSum_congr; intro l; rw [← finSum_mul_left]; apply finSum_congr; intro j
                  rw [← mul_assoc, mul_comm (C i1 l) (c j), mul_assoc]
                rw [finSum_swap]; apply finSum_congr; intro j; rw [← finSum_mul_left]
              trans (finSum (fun i1 : Fin r => finSum (fun j : Fin n =>
                  c j * (Pim idx i1 * matMulVec C (colVec j) i1))))
              · apply finSum_congr; intro i1; rw [← finSum_mul_left]; apply finSum_congr; intro j
                rw [← mul_assoc, mul_comm (Pim idx i1) (c j), mul_assoc]
              rw [finSum_swap]
              apply finSum_congr; intro j; exact finSum_mul_left _ _
            rw [hsum_Pim] at hPim_C_Pc
            have hc_nonbot : ∀ j : Fin n, (hj : j.val < r + k) →
                (findBlock j.val 0 mu.val).2 ≠ 0 → c j = 0 := by
              intro j hj hs0
              have hb := findBlock_spec mu.val 0 j.val (by have h := listSum_map_succ_rep mu.val 0; simp at h; rw [h, mu.2.2]; exact hj)
              dsimp only at hb
              let m := (findBlock j.val 0 mu.val).1
              let s := (findBlock j.val 0 mu.val).2
              have hm_lt : m < mu.val.length := by simpa using hb.1
              have hs_le : s < listAt mu.val m + 1 := by simpa using hb.2.1
              have hj_eq : j.val = (listOff mu.val m + m) + s := by simpa using hb.2.2
              have hidx_lt : listOff mu.val m + (s - 1) < r := by
                have h1 := listOff_add_lt mu.val m hm_lt; have h2 := mu.2.2; omega
              let idx : Fin r := ⟨listOff mu.val m + (s - 1), hidx_lt⟩
              have hev := congrFun hPim_C_Pc idx
              rw [finSum_single j] at hev
              · rw [hPim_C_col j, dif_pos hj, dif_neg hs0] at hev
                dsimp only [stdBasis] at hev
                rw [if_pos rfl, mul_one] at hev
                exact hev
              · intro j' hj'
                rw [hPim_C_col j']
                by_cases hj'lt : j'.val < r + k
                · rw [dif_pos hj'lt]
                  by_cases hs'0 : (findBlock j'.val 0 mu.val).2 = 0
                  · rw [dif_pos hs'0, mul_zero]
                  · rw [dif_neg hs'0]
                    dsimp only [stdBasis]
                    have hb' := findBlock_spec mu.val 0 j'.val (by have h := listSum_map_succ_rep mu.val 0; simp at h; rw [h, mu.2.2]; exact hj'lt)
                    dsimp only at hb'
                    let m' := (findBlock j'.val 0 mu.val).1
                    let s' := (findBlock j'.val 0 mu.val).2
                    have hm'_lt : m' < mu.val.length := by simpa using hb'.1
                    have hs'_le : s' < listAt mu.val m' + 1 := by simpa using hb'.2.1
                    have hj'_eq : j'.val = (listOff mu.val m' + m') + s' := by simpa using hb'.2.2
                    have hidx'_lt : listOff mu.val (findBlock j'.val 0 mu.val).1 + ((findBlock j'.val 0 mu.val).2 - 1) < r := by
                      have h1 := listOff_add_lt mu.val m' hm'_lt
                      have h2 := mu.2.2
                      change listOff mu.val m' + (s' - 1) < r; omega
                    have hne : idx ≠ ⟨listOff mu.val (findBlock j'.val 0 mu.val).1 +
                        ((findBlock j'.val 0 mu.val).2 - 1), hidx'_lt⟩ := by
                      intro heq
                      have hval := congrArg Fin.val heq; dsimp at hval
                      have hm_eq : m = m' := by
                        have hdisj : ∀ (parts : List Nat) (a b x y : Nat),
                            a < parts.length → b < parts.length →
                            x < listAt parts a → y < listAt parts b →
                            listOff parts a + x = listOff parts b + y → a = b := by
                          intro parts; induction parts with
                          | nil => intro _ _ _ _ ha; simp at ha
                          | cons p ps ihp =>
                              intro a b x y ha hb hx hy heq
                              cases a with
                              | zero =>
                                  cases b with
                                  | zero => rfl
                                  | succ b' => simp [listOff, listAt] at hx heq; omega
                              | succ a' =>
                                  cases b with
                                  | zero => simp [listOff, listAt] at hy heq; omega
                                  | succ b' =>
                                      simp [listOff, listAt] at hx hy heq
                                      congr 1; exact ihp a' b' x y (by simp at ha; omega) (by simp at hb; omega) hx hy (by omega)
                        exact hdisj mu.val m m' (s - 1) (s' - 1) hm_lt hm'_lt (by omega) (by omega) hval
                      apply hj'
                      change listOff mu.val m + (s - 1) = listOff mu.val m' + (s' - 1) at hval
                      rw [← hm_eq] at hval hj'_eq
                      exact Fin.ext (by omega)
                    rw [if_neg hne, mul_zero]
                · rw [dif_neg hj'lt, mul_zero]
            let uBot : Fin k → K := fun m => c ⟨listOff mu.val m.val + m.val, by
              have h1 := listOff_add_lt mu.val m.val m.isLt
              have h2 := listAt_pos mu.val m.val mu.2.1 m.isLt
              have h3 := mu.2.2
              omega⟩
            let uComp : Fin dComp → K := fun t => c ⟨r + k + t.val, by omega⟩
            have hrem : ∀ i : Fin n, finSum (fun m : Fin k => uBot m * bw i m) +
                finSum (fun t : Fin dComp => uComp t * rectMul Kker Zcomp i t) = 0 := by
              intro i
              have hci := congrFun hc i
              unfold matMulVec at hci
              have hsplit_n : finSum (fun j : Fin n => Pinv i j * c j) =
                  finSum (fun j : Fin (r + k) => Pinv i ⟨j.val, by omega⟩ * c ⟨j.val, by omega⟩) +
                  finSum (fun t : Fin dComp => Pinv i ⟨r + k + t.val, by omega⟩ * c ⟨r + k + t.val, by omega⟩) := by
                have hlen : n = (r + k) + dComp := by omega
                have hcast : ∀ {a b : Nat} (hab : a = b) (g : Fin a → K),
                    finSum g = finSum (fun t : Fin b => g ⟨t.val, by omega⟩) := by
                  intro a b hab g; subst hab; rfl
                rw [hcast hlen (fun j => Pinv i j * c j), finSum_split (r + k) dComp]
              rw [hsplit_n] at hci
              have hcomp_eq : finSum (fun t : Fin dComp => Pinv i ⟨r + k + t.val, by omega⟩ * c ⟨r + k + t.val, by omega⟩) =
                  finSum (fun t : Fin dComp => uComp t * rectMul Kker Zcomp i t) := by
                apply finSum_congr; intro t
                dsimp only [Pinv, colVec, uComp]
                rw [dif_neg (by omega), mul_comm]
                congr 1; congr 1; exact Fin.ext (by dsimp; omega)
              have hbot_eq : finSum (fun j : Fin (r + k) => Pinv i ⟨j.val, by omega⟩ * c ⟨j.val, by omega⟩) =
                  finSum (fun m : Fin k => uBot m * bw i m) := by
                have hgen2 : ∀ (parts : List Nat) (off : Nat) (f : Nat → K),
                    (∀ j : Nat, off ≤ j → j < off + listSum (parts.map (· + 1)) →
                      (∀ m : Nat, m < parts.length → j ≠ off + listOff parts m + m) → f j = 0) →
                    finSum (fun j : Fin (listSum (parts.map (· + 1))) => f (off + j.val)) =
                    finSum (fun m : Fin parts.length => f (off + listOff parts m.val + m.val)) := by
                  intro parts
                  induction parts with
                  | nil => intro off f _; rfl
                  | cons a rest ih =>
                      intro off f hf0
                      change finSum (fun j : Fin ((a + 1) + listSum (rest.map (· + 1))) => f (off + j.val)) =
                        finSum (fun m : Fin (rest.length + 1) => f (off + listOff (a :: rest) m.val + m.val))
                      have hsp := finSum_split (a + 1) (listSum (rest.map (· + 1)))
                        (fun j : Fin ((a + 1) + listSum (rest.map (· + 1))) => f (off + j.val))
                      rw [hsp]
                      have hhead : finSum (fun j : Fin (a + 1) => f (off + j.val)) = f (off + 0) := by
                        rw [finSum_single ⟨0, Nat.zero_lt_succ a⟩]
                        intro j hj
                        apply hf0 (off + j.val) (by omega) (by simp [listSum]; omega)
                        intro m hm
                        cases m with
                        | zero =>
                            simp only [listOff]
                            intro heq; apply hj; exact Fin.ext (by dsimp only; omega)
                        | succ m' =>
                            simp [listOff]; have := j.isLt; omega
                      have htail : finSum (fun j : Fin (listSum (rest.map (· + 1))) => f (off + (a + 1 + j.val))) =
                          finSum (fun m : Fin rest.length => f ((off + (a + 1)) + listOff rest m.val + m.val)) := by
                        have heq : (fun j : Fin (listSum (rest.map (· + 1))) => f (off + (a + 1 + j.val))) =
                            (fun j : Fin (listSum (rest.map (· + 1))) => f ((off + (a + 1)) + j.val)) := by
                          funext j; congr 1; omega
                        rw [heq]
                        apply ih (off + (a + 1)) f
                        intro j hj1 hj2 hm'
                        apply hf0 j (by omega) (by simp [listSum]; omega)
                        intro m hm
                        cases m with
                        | zero => simp [listOff]; omega
                        | succ m' =>
                            simp [listOff]
                            have := hm' m' (by simp at hm; omega)
                            omega
                      rw [hhead, htail]
                      have hrhs : finSum (fun m : Fin (rest.length + 1) =>
                          f (off + listOff (a :: rest) m.val + m.val)) =
                          f (off + 0) + finSum (fun m : Fin rest.length =>
                            f ((off + (a + 1)) + listOff rest m.val + m.val)) := by
                        have hsp2 := finSum_split 1 rest.length
                          (fun m : Fin (1 + rest.length) => f (off + listOff (a :: rest) m.val + m.val))
                        have hsp2' : finSum (fun m : Fin (rest.length + 1) => f (off + listOff (a :: rest) m.val + m.val)) =
                            finSum (fun m : Fin 1 => f (off + listOff (a :: rest) m.val + m.val)) +
                            finSum (fun m : Fin rest.length => f (off + listOff (a :: rest) (1 + m.val) + (1 + m.val))) := by
                          have hl : rest.length + 1 = 1 + rest.length := by omega
                          have hcast : ∀ {p q : Nat} (hpq : p = q) (g : Fin p → K),
                              finSum g = finSum (fun t : Fin q => g ⟨t.val, by omega⟩) := by
                            intro p q hpq g; subst hpq; rfl
                          rw [hcast hl, hsp2]
                        rw [hsp2']
                        congr 1
                        · simp [finSum, listOff]
                        · apply finSum_congr; intro m; rw [Nat.add_comm 1 m.val]; simp only [listOff]; congr 1; omega
                      rw [hrhs]
                have hf0 : ∀ j : Nat, 0 ≤ j → j < 0 + listSum (mu.val.map (· + 1)) →
                    (∀ m : Nat, m < mu.val.length → j ≠ 0 + listOff mu.val m + m) →
                    (fun j0 => if hj0 : j0 < n then Pinv i ⟨j0, hj0⟩ * c ⟨j0, hj0⟩ else 0) j = 0 := by
                  intro j _ hjlt hm_ne
                  have hj_rk : j < r + k := by have h := listSum_map_succ_rep mu.val 0; simp at h; rw [h, mu.2.2] at hjlt; omega
                  dsimp only
                  rw [dif_pos (by omega)]
                  have hfb := findBlock_spec mu.val 0 j (by simpa using hjlt)
                  dsimp only at hfb
                  have hs0 : (findBlock j 0 mu.val).2 ≠ 0 := by
                    intro hs
                    apply hm_ne (findBlock j 0 mu.val).1 (by simpa using hfb.1)
                    have hjeq := hfb.2.2
                    simp only [Nat.sub_zero] at hjeq
                    omega
                  rw [hc_nonbot ⟨j, by omega⟩ hj_rk hs0, mul_zero]
                have hrk_eq : r + k = listSum (mu.val.map (· + 1)) := by
                  have h := listSum_map_succ_rep mu.val 0; simp at h; rw [h, mu.2.2]
                have hsum_eq := hgen2 mu.val 0
                  (fun j0 => if hj0 : j0 < n then Pinv i ⟨j0, hj0⟩ * c ⟨j0, hj0⟩ else 0) hf0
                have hLHS_eq : finSum (fun j : Fin (r + k) => Pinv i ⟨j.val, by omega⟩ * c ⟨j.val, by omega⟩) =
                    finSum (fun j : Fin (listSum (mu.val.map (· + 1))) =>
                      if hj0 : 0 + j.val < n then Pinv i ⟨0 + j.val, hj0⟩ * c ⟨0 + j.val, hj0⟩ else 0) := by
                  have hcast : ∀ {a b : Nat} (hab : a = b) (g : Fin a → K),
                      finSum g = finSum (fun t : Fin b => g ⟨t.val, by omega⟩) := by
                    intro a b hab g; subst hab; rfl
                  rw [hcast hrk_eq]
                  apply finSum_congr; intro j
                  rw [dif_pos (by omega)]
                  congr 1
                  · congr 1; exact Fin.ext (by dsimp; omega)
                  · congr 1; exact Fin.ext (by dsimp; omega)
                rw [hLHS_eq, hsum_eq]
                apply finSum_congr; intro m
                have h1 := listOff_add_lt mu.val m.val m.isLt
                have h2 := listAt_pos mu.val m.val mu.2.1 m.isLt
                have h3 := mu.2.2
                rw [dif_pos (by omega)]
                dsimp only [Pinv, colVec, uBot]
                rw [dif_pos (by omega)]
                have hfb : findBlock (0 + listOff mu.val m.val + m.val) 0 mu.val = (m.val, 0) := by
                  have := findBlock_eval mu.val 0 m.val 0 m.isLt (by omega)
                  simpa using this
                have hfb1 : (findBlock (0 + listOff mu.val m.val + m.val) 0 mu.val).1 = m.val := congrArg Prod.fst hfb
                have hfb2 : (findBlock (0 + listOff mu.val m.val + m.val) 0 mu.val).2 = 0 := congrArg Prod.snd hfb
                rw [dif_pos (by rw [hfb1, hfb2]; omega), mul_comm]
                congr 1
                · congr 1; exact Fin.ext (by dsimp; omega)
                · dsimp only [bw]; congr 1; exact Fin.ext (by dsimp; rw [hfb1, hfb2]; omega)
              rw [hbot_eq, hcomp_eq] at hci
              exact hci
            have hK_zero : ∀ i : Fin n,
                matMulVec Kker (fun l => matMulVec Z uBot l + matMulVec Zcomp uComp l) i = 0 := by
              intro i
              have h1 := hrem i
              have hbw' : finSum (fun m : Fin k => uBot m * bw i m) = matMulVec bw uBot i := by
                unfold matMulVec; apply finSum_congr; intro m; exact mul_comm _ _
              have hzc' : finSum (fun t : Fin dComp => uComp t * rectMul Kker Zcomp i t) =
                  matMulVec (rectMul Kker Zcomp) uComp i := by
                unfold matMulVec; apply finSum_congr; intro t; exact mul_comm _ _
              rw [hbw', hzc', ← hKZ, matMulVec_rectMul Kker Z uBot, matMulVec_rectMul Kker Zcomp uComp] at h1
              rw [matMulVec_add]; exact h1
            have hZ_sum0 : (fun l => matMulVec Z uBot l + matMulVec Zcomp uComp l) = (fun _ => 0) := by
              have hK_eq : matMulVec Kker (fun l => matMulVec Z uBot l + matMulVec Zcomp uComp l) = (fun _ => 0) :=
                funext hK_zero
              calc (fun l => matMulVec Z uBot l + matMulVec Zcomp uComp l)
                  = matMulVec (rectMul Lker Kker) _ := by rw [hLK_ker, matMulVec_id]
                _ = matMulVec Lker (matMulVec Kker _) := matMulVec_rectMul _ _ _
                _ = matMulVec Lker (fun _ => 0) := by rw [hK_eq]
                _ = (fun _ => 0) := by funext l; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
            have huBot0 : uBot = (fun _ => 0) := by
              apply hZ_inj uBot
              have hL := congrArg (matMulVec L_Z) hZ_sum0
              rw [matMulVec_add, ← matMulVec_rectMul, hLZ_Z, matMulVec_id, ← matMulVec_rectMul, hLZ_Zcomp] at hL
              have hz1 : matMulVec (fun (_ : Fin k) (_ : Fin dComp) => (0 : K)) uComp = (fun _ => 0) := by
                funext l; unfold matMulVec; rw [finSum_congr (fun _ => zero_mul _), finSum_zero]
              have hz2 : matMulVec L_Z (fun _ => 0) = (fun _ => 0) := by
                funext l; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
              rw [hz1, hz2] at hL
              have hL' : uBot = (fun _ => 0) := by funext m; have hm := congrFun hL m; simpa using hm
              rw [hL']
              funext l; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
            have huComp0 : uComp = (fun _ => 0) := by
              have hZ0 : matMulVec Z uBot = (fun _ => 0) := by
                rw [huBot0]; funext l; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
              rw [hZ0] at hZ_sum0
              have hZc0 : matMulVec Zcomp uComp = (fun _ => 0) := by
                funext l; have hl := congrFun hZ_sum0 l; simpa using hl
              calc uComp = matMulVec (rectMul Lcomp Zcomp) uComp := by rw [hLZ_comp, matMulVec_id]
                _ = matMulVec Lcomp (matMulVec Zcomp uComp) := matMulVec_rectMul _ _ _
                _ = matMulVec Lcomp (fun _ => 0) := by rw [hZc0]
                _ = (fun _ => 0) := by funext l; unfold matMulVec; rw [finSum_congr (fun _ => mul_zero _), finSum_zero]
            funext j
            by_cases hj : j.val < r + k
            · have hb := findBlock_spec mu.val 0 j.val (by have h := listSum_map_succ_rep mu.val 0; simp at h; rw [h, mu.2.2]; exact hj)
              dsimp only at hb
              by_cases hs0 : (findBlock j.val 0 mu.val).2 = 0
              · let m : Fin k := ⟨(findBlock j.val 0 mu.val).1, by simpa using hb.1⟩
                have := congrFun huBot0 m
                dsimp only [uBot] at this
                have hjeq_val : j.val = (listOff mu.val m.val + m.val) + (findBlock j.val 0 mu.val).2 := by
                  simpa [m] using hb.2.2
                have hjeq : (⟨listOff mu.val m.val + m.val, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
                rw [hjeq] at this; exact this
              · exact hc_nonbot j hj hs0
            · let t : Fin dComp := ⟨j.val - (r + k), by omega⟩
              have := congrFun huComp0 t
              dsimp only [uComp] at this
              have hjeq : (⟨r + k + t.val, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [t]; omega)
              rw [hjeq] at this; exact this
          obtain ⟨P, hPinvP, hPPinv⟩ := linInj_to_invertible Pinv hPinv_inj
          refine ⟨lam, P, Pinv, hPPinv, hPinvP, ?_⟩
          calc matMul P (matMul X Pinv) = matMul P (matMul Pinv (jordanMat (K := K) lam)) := by rw [hXP_eq]
            _ = matMul (matMul P Pinv) (jordanMat (K := K) lam) := (matMul_assoc _ _ _).symm
            _ = jordanMat (K := K) lam := by rw [hPPinv, matMul_id_left]

private theorem jordan_exists {n : Nat} {K : Type} [Field K] [DecidableEq K]
    (X : Mat n K) (hX : IsNilpotent X) :
    ∃ lam : Partition n, IsConj X (jordanMat (K := K) lam) :=
  jordan_exists_aux n X (isNilpotent_pow_n_zero X hX)

theorem OMA.solution : type_of% @OMA.S_mo_464508.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n K _ _
    refine ⟨fun lam => ⟨(part2a lam).2.1, jordanMat_pow_n_zero lam⟩, ?_⟩
    intro X hX
    obtain ⟨lam, hconj⟩ := jordan_exists X hX
    refine ⟨lam, hconj, ?_⟩
    intro mu hconj_mu
    exact jordan_unique lam mu (isConj_trans (isConj_symm hconj_mu) hconj)
  · intro n K _ lam
    exact part2a lam
  · intro n m K _ hfact e he
    exact part2b hfact e he
  · intro K _
    exact part3


