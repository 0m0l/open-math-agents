import OMAStatements.S_mo_330158

namespace OMA_mo_330158

open OMA.S_mo_330158

/-! ### 1. Basic algebraic helpers for `AbGroupData`, `CommRingData`, and `FreeMod` -/

private lemma ab_add_right_neg (A : AbGroupData) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_zero (A : AbGroupData) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private lemma ab_neg_add (A : AbGroupData) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h1 : A.add (A.neg (A.add a b)) (A.add a b) = A.zero := A.add_left_neg _
  have h2 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a,
      A.add_left_neg, A.add_zero, A.add_left_neg]
  calc A.neg (A.add a b)
      = A.add (A.neg (A.add a b)) A.zero := (A.add_zero _).symm
    _ = A.add (A.neg (A.add a b)) (A.add (A.add a b) (A.add (A.neg a) (A.neg b))) := by
        rw [A.add_comm (A.add a b), h2]
    _ = A.add (A.add (A.neg (A.add a b)) (A.add a b)) (A.add (A.neg a) (A.neg b)) := (A.add_assoc _ _ _).symm
    _ = A.add (A.neg a) (A.neg b) := by rw [h1, A.zero_add]

private lemma ring_add_right_neg (R : CommRingData) (a : R.carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private lemma ring_right_distrib (R : CommRingData) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma ring_mul_zero (R : CommRingData) (a : R.carrier) :
    R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2

private lemma ring_zero_mul (R : CommRingData) (a : R.carrier) :
    R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private lemma ring_mul_neg (R : CommRingData) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h1 : R.add (R.mul a (R.neg b)) (R.mul a b) = R.zero := by
    rw [← R.left_distrib, R.add_left_neg, ring_mul_zero]
  calc R.mul a (R.neg b)
      = R.add (R.mul a (R.neg b)) R.zero := (R.add_zero _).symm
    _ = R.add (R.mul a (R.neg b)) (R.add (R.mul a b) (R.neg (R.mul a b))) := by rw [ring_add_right_neg]
    _ = R.add (R.add (R.mul a (R.neg b)) (R.mul a b)) (R.neg (R.mul a b)) := (R.add_assoc _ _ _).symm
    _ = R.neg (R.mul a b) := by rw [h1, R.zero_add]

private lemma ring_neg_mul (R : CommRingData) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_mul_neg, R.mul_comm]

private lemma ring_neg_neg (R : CommRingData) (a : R.carrier) :
    R.neg (R.neg a) = a := by
  calc R.neg (R.neg a)
      = R.add (R.neg (R.neg a)) R.zero := (R.add_zero _).symm
    _ = R.add (R.neg (R.neg a)) (R.add (R.neg a) a) := by rw [R.add_left_neg]
    _ = R.add (R.add (R.neg (R.neg a)) (R.neg a)) a := (R.add_assoc _ _ _).symm
    _ = a := by rw [R.add_left_neg, R.zero_add]

private lemma altSign_succ (R : CommRingData) (k : Nat) :
    altSign R (k + 1) = R.neg (altSign R k) := by
  simp only [altSign]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, ring_neg_neg]

/-! ### 2. `FreeMod` algebra lemmas -/

private lemma fm_add_assoc {R : CommRingData} {α : Type} (x y z : FreeMod R α) :
    FreeMod.add (FreeMod.add x y) z = FreeMod.add x (FreeMod.add y z) := by
  refine @Quot.ind _ _ (fun x => FreeMod.add (FreeMod.add x y) z = FreeMod.add x (FreeMod.add y z)) (fun a => ?_) x
  refine @Quot.ind _ _ (fun y => FreeMod.add (FreeMod.add (Quot.mk _ a) y) z = FreeMod.add (Quot.mk _ a) (FreeMod.add y z)) (fun b => ?_) y
  refine @Quot.ind _ _ (fun z => FreeMod.add (FreeMod.add (Quot.mk _ a) (Quot.mk _ b)) z = FreeMod.add (Quot.mk _ a) (FreeMod.add (Quot.mk _ b) z)) (fun c => ?_) z
  exact Quot.sound (FreeRel.add_assoc a b c)

private lemma fm_zero_add {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.add (FreeMod.zero R α) x = x :=
  @Quot.ind _ _ (fun x => FreeMod.add (FreeMod.zero R α) x = x) (fun a => Quot.sound (FreeRel.zero_add a)) x

private lemma fm_add_zero {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.add x (FreeMod.zero R α) = x :=
  @Quot.ind _ _ (fun x => FreeMod.add x (FreeMod.zero R α) = x) (fun a => Quot.sound (FreeRel.add_zero a)) x

private lemma fm_add_left_neg {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.add (FreeMod.neg x) x = FreeMod.zero R α :=
  @Quot.ind _ _ (fun x => FreeMod.add (FreeMod.neg x) x = FreeMod.zero R α) (fun a => Quot.sound (FreeRel.add_left_neg a)) x

private lemma fm_add_comm {R : CommRingData} {α : Type} (x y : FreeMod R α) :
    FreeMod.add x y = FreeMod.add y x := by
  refine @Quot.ind _ _ (fun x => FreeMod.add x y = FreeMod.add y x) (fun a => ?_) x
  refine @Quot.ind _ _ (fun y => FreeMod.add (Quot.mk _ a) y = FreeMod.add y (Quot.mk _ a)) (fun b => ?_) y
  exact Quot.sound (FreeRel.add_comm a b)

private lemma fm_add_right_neg {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.add x (FreeMod.neg x) = FreeMod.zero R α := by
  rw [fm_add_comm, fm_add_left_neg]

private lemma fm_sub_self {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.sub x x = FreeMod.zero R α := fm_add_right_neg x

private lemma fm_sub_zero {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.sub x (FreeMod.zero R α) = x := by
  have h0 : FreeMod.neg (FreeMod.zero R α) = FreeMod.zero R α := by
    have h := fm_add_left_neg (FreeMod.zero R α)
    rw [fm_add_zero] at h; exact h
  simp only [FreeMod.sub, h0, fm_add_zero]

private lemma fm_smul_zero {R : CommRingData} {α : Type} (r : R.carrier) :
    FreeMod.smul r (FreeMod.zero R α) = FreeMod.zero R α :=
  Quot.sound (FreeRel.smul_zero r)

private lemma fm_smul_add {R : CommRingData} {α : Type} (r : R.carrier) (x y : FreeMod R α) :
    FreeMod.smul r (FreeMod.add x y) = FreeMod.add (FreeMod.smul r x) (FreeMod.smul r y) := by
  refine @Quot.ind _ _ (fun x => FreeMod.smul r (FreeMod.add x y) = FreeMod.add (FreeMod.smul r x) (FreeMod.smul r y)) (fun a => ?_) x
  refine @Quot.ind _ _ (fun y => FreeMod.smul r (FreeMod.add (Quot.mk _ a) y) = FreeMod.add (FreeMod.smul r (Quot.mk _ a)) (FreeMod.smul r y)) (fun b => ?_) y
  exact Quot.sound (FreeRel.smul_add r a b)

private lemma fm_smul_neg {R : CommRingData} {α : Type} (r : R.carrier) (x : FreeMod R α) :
    FreeMod.smul r (FreeMod.neg x) = FreeMod.neg (FreeMod.smul r x) :=
  @Quot.ind _ _ (fun x => FreeMod.smul r (FreeMod.neg x) = FreeMod.neg (FreeMod.smul r x)) (fun a => Quot.sound (FreeRel.smul_neg r a)) x

private lemma fm_one_smul {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.smul R.one x = x :=
  @Quot.ind _ _ (fun x => FreeMod.smul R.one x = x) (fun a => Quot.sound (FreeRel.one_smul a)) x

private lemma fm_mul_smul {R : CommRingData} {α : Type} (r s : R.carrier) (x : FreeMod R α) :
    FreeMod.smul (R.mul r s) x = FreeMod.smul r (FreeMod.smul s x) :=
  @Quot.ind _ _ (fun x => FreeMod.smul (R.mul r s) x = FreeMod.smul r (FreeMod.smul s x)) (fun a => Quot.sound (FreeRel.mul_smul r s a)) x

private lemma fm_add_smul {R : CommRingData} {α : Type} (r s : R.carrier) (x : FreeMod R α) :
    FreeMod.smul (R.add r s) x = FreeMod.add (FreeMod.smul r x) (FreeMod.smul s x) :=
  @Quot.ind _ _ (fun x => FreeMod.smul (R.add r s) x = FreeMod.add (FreeMod.smul r x) (FreeMod.smul s x)) (fun a => Quot.sound (FreeRel.add_smul r s a)) x

private lemma fm_zero_smul {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.smul R.zero x = FreeMod.zero R α := by
  have h : FreeMod.add (FreeMod.smul R.zero x) (FreeMod.smul R.zero x) = FreeMod.smul R.zero x := by
    rw [← fm_add_smul, R.zero_add]
  have h2 := congrArg (FreeMod.add (FreeMod.neg (FreeMod.smul R.zero x))) h
  rw [← fm_add_assoc, fm_add_left_neg, fm_zero_add] at h2
  exact h2

private lemma fm_neg_one_smul {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.smul (R.neg R.one) x = FreeMod.neg x := by
  have h : FreeMod.add (FreeMod.smul (R.neg R.one) x) x = FreeMod.zero R α := by
    conv => lhs; rhs; rw [← fm_one_smul x]
    rw [← fm_add_smul, R.add_left_neg, fm_zero_smul]
  calc FreeMod.smul (R.neg R.one) x
      = FreeMod.add (FreeMod.smul (R.neg R.one) x) (FreeMod.zero R α) := (fm_add_zero _).symm
    _ = FreeMod.add (FreeMod.smul (R.neg R.one) x) (FreeMod.add x (FreeMod.neg x)) := by rw [fm_add_right_neg]
    _ = FreeMod.add (FreeMod.add (FreeMod.smul (R.neg R.one) x) x) (FreeMod.neg x) := (fm_add_assoc _ _ _).symm
    _ = FreeMod.neg x := by rw [h, fm_zero_add]

private lemma fm_neg_smul {R : CommRingData} {α : Type} (r : R.carrier) (x : FreeMod R α) :
    FreeMod.smul (R.neg r) x = FreeMod.neg (FreeMod.smul r x) := by
  have h : R.neg r = R.mul (R.neg R.one) r := by rw [ring_neg_mul, R.one_mul]
  rw [h, fm_mul_smul, fm_neg_one_smul]

private lemma fm_map_add {R : CommRingData} {α β : Type} (g : α → β) (x y : FreeMod R α) :
    FreeMod.map g (FreeMod.add x y) = FreeMod.add (FreeMod.map g x) (FreeMod.map g y) := by
  refine @Quot.ind _ _ (fun x => FreeMod.map g (FreeMod.add x y) = FreeMod.add (FreeMod.map g x) (FreeMod.map g y)) (fun a => ?_) x
  refine @Quot.ind _ _ (fun y => FreeMod.map g (FreeMod.add (Quot.mk _ a) y) = FreeMod.add (FreeMod.map g (Quot.mk _ a)) (FreeMod.map g y)) (fun _ => rfl) y

private lemma fm_map_smul {R : CommRingData} {α β : Type} (g : α → β) (r : R.carrier) (x : FreeMod R α) :
    FreeMod.map g (FreeMod.smul r x) = FreeMod.smul r (FreeMod.map g x) :=
  @Quot.ind _ _ (fun x => FreeMod.map g (FreeMod.smul r x) = FreeMod.smul r (FreeMod.map g x)) (fun _ => rfl) x

private lemma fm_map_id {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.map (fun a => a) x = x := by
  refine @Quot.ind _ _ (fun x => FreeMod.map (fun a => a) x = x) (fun a => ?_) x
  change Quot.mk (FreeRel R α) (a.map (fun u => u)) = Quot.mk (FreeRel R α) a
  congr 1
  induction a with
  | zero => rfl
  | single _ _ => rfl
  | add _ _ ih1 ih2 => simp only [FreeExpr.map, ih1, ih2]
  | neg _ ih => simp only [FreeExpr.map, ih]
  | smul _ _ ih => simp only [FreeExpr.map, ih]

private lemma fm_map_comp {R : CommRingData} {α β γ : Type} (f : α → β) (g : β → γ) (x : FreeMod R α) :
    FreeMod.map g (FreeMod.map f x) = FreeMod.map (fun a => g (f a)) x := by
  refine @Quot.ind _ _ (fun x => FreeMod.map g (FreeMod.map f x) = FreeMod.map (fun a => g (f a)) x) (fun a => ?_) x
  change Quot.mk (FreeRel R γ) ((a.map f).map g) = Quot.mk (FreeRel R γ) (a.map (fun u => g (f u)))
  congr 1
  induction a with
  | zero => rfl
  | single _ _ => rfl
  | add _ _ ih1 ih2 => simp only [FreeExpr.map, ih1, ih2]
  | neg _ ih => simp only [FreeExpr.map, ih]
  | smul _ _ ih => simp only [FreeExpr.map, ih]

private lemma freeSum_map {R : CommRingData} {α β : Type} (g : α → β) {n : Nat} (f : Fin n → FreeMod R α) :
    FreeMod.map g (freeSum f) = freeSum (fun i => FreeMod.map g (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change FreeMod.map g (FreeMod.add (freeSum (fun i => f i.castSucc)) (f (Fin.last k))) = _
    rw [fm_map_add, ih]; rfl

private lemma freeSum_smul {R : CommRingData} {α : Type} (r : R.carrier) {n : Nat} (f : Fin n → FreeMod R α) :
    FreeMod.smul r (freeSum f) = freeSum (fun i => FreeMod.smul r (f i)) := by
  induction n with
  | zero => exact fm_smul_zero r
  | succ k ih =>
    change FreeMod.smul r (FreeMod.add (freeSum (fun i => f i.castSucc)) (f (Fin.last k))) = _
    rw [fm_smul_add, ih]; rfl

private lemma freeSum_add {R : CommRingData} {α : Type} {n : Nat} (f g : Fin n → FreeMod R α) :
    FreeMod.add (freeSum f) (freeSum g) = freeSum (fun i => FreeMod.add (f i) (g i)) := by
  induction n with
  | zero => exact fm_zero_add _
  | succ k ih =>
    change FreeMod.add (FreeMod.add (freeSum (fun i => f i.castSucc)) (f (Fin.last k)))
      (FreeMod.add (freeSum (fun i => g i.castSucc)) (g (Fin.last k))) =
      FreeMod.add (freeSum (fun i => FreeMod.add (f i.castSucc) (g i.castSucc)))
        (FreeMod.add (f (Fin.last k)) (g (Fin.last k)))
    rw [← ih]
    rw [fm_add_assoc, ← fm_add_assoc (f (Fin.last k)), fm_add_comm (f (Fin.last k)),
      fm_add_assoc (freeSum (fun i => g i.castSucc)), ← fm_add_assoc]

private lemma freeSum_zero {R : CommRingData} {α : Type} {n : Nat} (f : Fin n → FreeMod R α)
    (hf : ∀ i, f i = FreeMod.zero R α) : freeSum f = FreeMod.zero R α := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change FreeMod.add (freeSum (fun i => f i.castSucc)) (f (Fin.last k)) = _
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last k), fm_zero_add]

private lemma freeSum_const {R : CommRingData} {α : Type} (n : Nat) (x : FreeMod R α) :
    freeSum (fun _ : Fin n => x) = FreeMod.smul (R.natCast n) x := by
  induction n with
  | zero => exact (fm_zero_smul x).symm
  | succ k ih =>
    change FreeMod.add (freeSum (fun _ : Fin k => x)) x = FreeMod.smul (R.add (R.natCast k) R.one) x
    rw [ih, fm_add_smul, fm_one_smul]

private lemma freeSum_succ_zero {R : CommRingData} {α : Type} {n : Nat} (f : Fin (n + 1) → FreeMod R α) :
    freeSum f = FreeMod.add (f ⟨0, Nat.succ_pos n⟩) (freeSum (fun i : Fin n => f ⟨i.val + 1, by omega⟩)) := by
  induction n with
  | zero =>
    change FreeMod.add (FreeMod.zero R α) (f ⟨0, Nat.succ_pos 0⟩) =
      FreeMod.add (f ⟨0, Nat.succ_pos 0⟩) (FreeMod.zero R α)
    rw [fm_zero_add, fm_add_zero]
  | succ k ih =>
    change FreeMod.add (freeSum (fun i : Fin (k + 1) => f i.castSucc)) (f (Fin.last (k + 1))) =
      FreeMod.add (f ⟨0, Nat.succ_pos (k + 1)⟩)
        (FreeMod.add (freeSum (fun i : Fin k => f ⟨i.val + 1, by omega⟩)) (f (Fin.last (k + 1))))
    rw [ih (fun i => f i.castSucc), fm_add_assoc]; rfl

private lemma freeSum_comm {R : CommRingData} {α : Type} {m n : Nat} (f : Fin m → Fin n → FreeMod R α) :
    freeSum (fun i => freeSum (fun j => f i j)) = freeSum (fun j => freeSum (fun i => f i j)) := by
  induction m with
  | zero =>
    exact (freeSum_zero (fun j => FreeMod.zero R α) (fun _ => rfl)).symm
  | succ k ih =>
    change FreeMod.add (freeSum (fun i : Fin k => freeSum (fun j => f i.castSucc j)))
      (freeSum (fun j => f (Fin.last k) j)) =
      freeSum (fun j => FreeMod.add (freeSum (fun i : Fin k => f i.castSucc j)) (f (Fin.last k) j))
    rw [ih (fun i j => f i.castSucc j), freeSum_add]

/-! ### 3. Part 1: Strict loop-space isomorphisms `Omega K(A, 2) ≅ K(A, 1)` and `Omega^2 K(A, 2) ≅ K(A, 0)` -/

private lemma ptAt_K1 (A : AbGroupData) (n : Nat) :
    ((K1 A).ptAt n).val = fun _ _ => A.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    funext i j
    change ((K1 A).ptAt k).val (finSigma ⟨0, Nat.succ_pos k⟩ i) (finSigma ⟨0, Nat.succ_pos k⟩ j) = A.zero
    rw [ih]

private lemma ptAt_K2 (A : AbGroupData) (n : Nat) :
    ((K2 A).ptAt n).val = fun _ _ _ => A.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    funext i j l
    change ((K2 A).ptAt k).val (finSigma ⟨0, Nat.succ_pos k⟩ i)
      (finSigma ⟨0, Nat.succ_pos k⟩ j) (finSigma ⟨0, Nat.succ_pos k⟩ l) = A.zero
    rw [ih]

private lemma finDelta_zero {n : Nat} (i : Fin (n + 1)) :
    finDelta ⟨0, Nat.succ_pos (n + 1)⟩ i = ⟨i.val + 1, by omega⟩ := by
  apply Fin.ext; simp [finDelta]

private lemma finDelta_succ_zero {n : Nat} (m : Fin (n + 2)) :
    finDelta ⟨m.val + 1, by omega⟩ ⟨0, Nat.succ_pos (n + 1)⟩ = ⟨0, Nat.succ_pos (n + 2)⟩ := by
  apply Fin.ext; simp [finDelta]

private lemma finDelta_succ_succ {n : Nat} (m : Fin (n + 2)) (i : Fin (n + 1)) :
    finDelta (n := n + 1) ⟨m.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ = ⟨(finDelta m i).val + 1, by omega⟩ := by
  apply Fin.ext; simp only [finDelta]; split <;> split <;> dsimp only <;> omega

private lemma finSigma_succ_zero {n : Nat} (m : Fin (n + 1)) :
    finSigma (n := n + 1) ⟨m.val + 1, by omega⟩ ⟨0, Nat.succ_pos (n + 2)⟩ = ⟨0, Nat.succ_pos (n + 1)⟩ := by
  apply Fin.ext; simp [finSigma]

private lemma finSigma_succ_succ {n : Nat} (m : Fin (n + 1)) (i : Fin (n + 2)) :
    finSigma (n := n + 1) ⟨m.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ = ⟨(finSigma m i).val + 1, by omega⟩ := by
  apply Fin.ext; simp only [finSigma]; split <;> split <;> dsimp only <;> omega

private lemma cocycle1_ext {A : AbGroupData} {n : Nat} {c₁ c₂ : Cocycle1 A n}
    (h : ∀ i j, c₁.val i j = c₂.val i j) : c₁ = c₂ := by
  cases c₁; cases c₂; congr 1; funext i j; exact h i j

private lemma cocycle2_ext {A : AbGroupData} {n : Nat} {c₁ c₂ : Cocycle2 A n}
    (h : ∀ i j k, c₁.val i j k = c₂.val i j k) : c₁ = c₂ := by
  cases c₁; cases c₂; congr 1; funext i j k; exact h i j k

/-- Strict isomorphism `Omega K(A, 2) ≅ K(A, 1)`. -/
private def isoLoopK2 (A : AbGroupData) : PointedSSetIso (loopSpace (K2 A)) (K1 A) where
  toFun :=
    { map := fun n x =>
        have hd0 : ∀ i j k : Fin (n + 1),
            x.1.val ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ = A.zero := by
          intro i j k
          have h := congrFun (congrFun (congrFun (congrArg Cocycle2.val x.2) i) j) k
          rw [ptAt_K2] at h
          simpa only [K2, finDelta_zero] using h
        { val := fun i j => x.1.val ⟨0, Nat.succ_pos (n + 1)⟩ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
          diag := fun i => x.1.degen2 ⟨0, Nat.succ_pos (n + 1)⟩ ⟨i.val + 1, by omega⟩
          cocycle := fun i j k hij hjk => by
            have hc := x.1.cocycle ⟨0, Nat.succ_pos (n + 1)⟩ ⟨i.val + 1, by omega⟩
              ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ (Nat.zero_le _) (by dsimp only; omega) (by dsimp only; omega)
            rw [hd0 i j k, A.zero_add, A.add_comm] at hc
            exact hc.symm
          nonmono := fun i j hji =>
            x.1.nonmono ⟨0, Nat.succ_pos (n + 1)⟩ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
              (Or.inr (by dsimp only; omega)) }
      map_face := fun {n} m x => by
        cases x with
        | mk c hc =>
          apply cocycle1_ext; intro i j
          change c.val (finDelta ⟨m.val + 1, by omega⟩ ⟨0, Nat.succ_pos (n + 1)⟩)
            (finDelta ⟨m.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩)
            (finDelta ⟨m.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) =
            c.val ⟨0, Nat.succ_pos (n + 2)⟩ ⟨(finDelta m i).val + 1, by omega⟩ ⟨(finDelta m j).val + 1, by omega⟩
          rw [finDelta_succ_zero, finDelta_succ_succ, finDelta_succ_succ]
      map_degen := fun {n} m x => by
        cases x with
        | mk c hc =>
          apply cocycle1_ext; intro i j
          change c.val (finSigma ⟨m.val + 1, by omega⟩ ⟨0, Nat.succ_pos (n + 2)⟩)
            (finSigma ⟨m.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩)
            (finSigma ⟨m.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) =
            c.val ⟨0, Nat.succ_pos (n + 1)⟩ ⟨(finSigma m i).val + 1, by omega⟩ ⟨(finSigma m j).val + 1, by omega⟩
          rw [finSigma_succ_zero, finSigma_succ_succ, finSigma_succ_succ]
      map_pt := by
        apply cocycle1_ext; intro i j
        dsimp only [K1, loopSpace]
        rw [ptAt_K2] }
  invFun :=
    { map := fun n c =>
        ⟨{ val := fun i j k =>
            if hi : i.val = 0 then
              if hj : j.val = 0 then A.zero
              else if hk : k.val = 0 then A.zero
              else c.val ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
            else A.zero
           degen1 := fun i j => by
             by_cases hi : i.val = 0
             · simp [hi]
             · simp [hi]
           degen2 := fun i j => by
             by_cases hi : i.val = 0
             · by_cases hj : j.val = 0
               · simp [hi, hj]
               · simp [hi, hj, c.diag]
             · simp [hi]
           cocycle := fun i j k l hij hjk hkl => by
             by_cases hi : i.val = 0
             · by_cases hj : j.val = 0
               · simp [hi, hj, A.add_zero]
               · have hk : k.val ≠ 0 := by omega
                 have hl : l.val ≠ 0 := by omega
                 simp only [hi, hj, hk, hl, ↓reduceDIte, A.zero_add]
                 rw [A.add_comm]
                 exact (c.cocycle ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩
                   (by dsimp only; omega) (by dsimp only; omega)).symm
             · have hj : j.val ≠ 0 := by omega
               simp [hi, hj, A.zero_add]
           nonmono := fun i j k h => by
             by_cases hi : i.val = 0
             · by_cases hj : j.val = 0
               · simp [hi, hj]
               · by_cases hk : k.val = 0
                 · simp [hi, hj, hk]
                 · simp only [hi, hj, hk, ↓reduceDIte]
                   apply c.nonmono
                   rcases h with h1 | h2 <;> dsimp only <;> omega
             · simp [hi] }, by
          cases hpt : (K2 A).ptAt n with
          | mk valp d1p d2p cocp nmp =>
            have hvp : valp = fun _ _ _ => A.zero := by
              have := ptAt_K2 A n; rw [hpt] at this; exact this
            subst hvp
            congr 1⟩
      map_face := fun {n} m c => by
        apply Subtype.ext; apply cocycle2_ext; intro i j k
        change (if hi : i.val = 0 then
            if hj : j.val = 0 then A.zero
            else if hk : k.val = 0 then A.zero
            else c.val (finDelta m ⟨j.val - 1, by omega⟩) (finDelta m ⟨k.val - 1, by omega⟩)
          else A.zero) =
          if hi : (finDelta ⟨m.val + 1, by omega⟩ i).val = 0 then
            if hj : (finDelta ⟨m.val + 1, by omega⟩ j).val = 0 then A.zero
            else if hk : (finDelta ⟨m.val + 1, by omega⟩ k).val = 0 then A.zero
            else c.val ⟨(finDelta ⟨m.val + 1, by omega⟩ j).val - 1, by omega⟩
                       ⟨(finDelta ⟨m.val + 1, by omega⟩ k).val - 1, by omega⟩
          else A.zero
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
        cases iv with
        | zero =>
          cases jv with
          | zero => simp [finDelta]
          | succ j' =>
            cases kv with
            | zero => simp [finDelta]
            | succ k' => by_cases hj : j' < m.val <;> by_cases hk : k' < m.val <;> simp [finDelta, hj, hk]
        | succ i' =>
          simp [finDelta_succ_succ m ⟨i', by omega⟩]
      map_degen := fun {n} m c => by
        apply Subtype.ext; apply cocycle2_ext; intro i j k
        change (if hi : i.val = 0 then
            if hj : j.val = 0 then A.zero
            else if hk : k.val = 0 then A.zero
            else c.val (finSigma m ⟨j.val - 1, by omega⟩) (finSigma m ⟨k.val - 1, by omega⟩)
          else A.zero) =
          if hi : (finSigma ⟨m.val + 1, by omega⟩ i).val = 0 then
            if hj : (finSigma ⟨m.val + 1, by omega⟩ j).val = 0 then A.zero
            else if hk : (finSigma ⟨m.val + 1, by omega⟩ k).val = 0 then A.zero
            else c.val ⟨(finSigma ⟨m.val + 1, by omega⟩ j).val - 1, by omega⟩
                       ⟨(finSigma ⟨m.val + 1, by omega⟩ k).val - 1, by omega⟩
          else A.zero
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
        cases iv with
        | zero =>
          cases jv with
          | zero => simp [finSigma]
          | succ j' =>
            cases kv with
            | zero => simp [finSigma]
            | succ k' =>
              by_cases hj : j' ≤ m.val <;> by_cases hk : k' ≤ m.val
              · simp [finSigma, hj, hk]
              · have hk0 : k' ≠ 0 := by omega
                simp [finSigma, hj, hk, hk0]
              · have hj0 : j' ≠ 0 := by omega
                simp [finSigma, hj, hk, hj0]
              · have hj0 : j' ≠ 0 := by omega
                have hk0 : k' ≠ 0 := by omega
                simp [finSigma, hj, hk, hj0, hk0]
        | succ i' =>
          simp [finSigma_succ_succ m ⟨i', by omega⟩]
      map_pt := by
        apply Subtype.ext; apply cocycle2_ext; intro i j k
        change (if hi : i.val = 0 then if hj : j.val = 0 then A.zero else if hk : k.val = 0 then A.zero else A.zero else A.zero) =
          ((K2 A).ptAt 1).val i j k
        rw [ptAt_K2]
        split <;> try rfl
        split <;> try rfl
        split <;> rfl }
  left_inv := fun n x => by
    cases x with
    | mk c hc =>
      have hd0 : ∀ i j k : Fin (n + 1),
          c.val ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ = A.zero := by
        intro i j k
        have h := congrFun (congrFun (congrFun (congrArg Cocycle2.val hc) i) j) k
        rw [ptAt_K2] at h
        simpa only [K2, finDelta_zero] using h
      apply Subtype.ext; apply cocycle2_ext; intro i j k; dsimp only
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
      cases iv with
      | zero =>
        cases jv with
        | zero => simp [c.degen1]
        | succ j' =>
          cases kv with
          | zero => simp; exact (c.nonmono 0 ⟨j' + 1, hjv⟩ 0 (Or.inr (by simp))).symm
          | succ k' => simp
      | succ i' =>
        cases jv with
        | zero => simp; exact (c.nonmono ⟨i' + 1, hiv⟩ 0 ⟨kv, hkv⟩ (Or.inl (by simp))).symm
        | succ j' =>
          cases kv with
          | zero => simp; exact (c.nonmono ⟨i' + 1, hiv⟩ ⟨j' + 1, hjv⟩ 0 (Or.inr (by simp))).symm
          | succ k' => simp [hd0 ⟨i', by omega⟩ ⟨j', by omega⟩ ⟨k', by omega⟩]
  right_inv := fun n c => by
    cases c; congr 1

/-- Strict isomorphism `Omega K(A, 1) ≅ K(A, 0)`. -/
private def isoLoopK1 (A : AbGroupData) : PointedSSetIso (loopSpace (K1 A)) (K0 A) where
  toFun :=
    { map := fun n x => x.1.val ⟨0, Nat.succ_pos (n + 1)⟩ ⟨1, by omega⟩
      map_face := fun {n} m x => by
        have hd0 : ∀ i j : Fin (n + 2),
            x.1.val ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = A.zero := by
          intro i j
          have h := congrFun (congrFun (congrArg Cocycle1.val x.2) i) j
          rw [ptAt_K1] at h
          simpa only [K1, finDelta_zero] using h
        change x.1.val (finDelta ⟨m.val + 1, by omega⟩ ⟨0, Nat.succ_pos (n + 1)⟩)
          (finDelta ⟨m.val + 1, by omega⟩ ⟨1, by omega⟩) =
          x.1.val ⟨0, Nat.succ_pos (n + 2)⟩ ⟨1, by omega⟩
        rw [finDelta_succ_zero, finDelta_succ_succ m ⟨0, Nat.succ_pos n⟩]
        have hc := x.1.cocycle ⟨0, Nat.succ_pos (n + 2)⟩ ⟨1, by omega⟩
          ⟨(finDelta m ⟨0, Nat.succ_pos n⟩).val + 1, by omega⟩ (Nat.zero_le 1) (by dsimp only; omega)
        rw [hd0 ⟨0, Nat.succ_pos (n + 1)⟩ (finDelta m ⟨0, Nat.succ_pos n⟩), A.add_zero] at hc
        exact hc.symm
      map_degen := fun {n} m x => by
        have hd0 : ∀ i j : Fin (n + 1),
            x.1.val ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = A.zero := by
          intro i j
          have h := congrFun (congrFun (congrArg Cocycle1.val x.2) i) j
          rw [ptAt_K1] at h
          simpa only [K1, finDelta_zero] using h
        change x.1.val (finSigma ⟨m.val + 1, by omega⟩ ⟨0, Nat.succ_pos (n + 2)⟩)
          (finSigma ⟨m.val + 1, by omega⟩ ⟨1, by omega⟩) =
          x.1.val ⟨0, Nat.succ_pos (n + 1)⟩ ⟨1, by omega⟩
        rw [finSigma_succ_zero, finSigma_succ_succ m ⟨0, Nat.succ_pos (n + 1)⟩]
        have h0 : (finSigma m ⟨0, Nat.succ_pos (n + 1)⟩).val = 0 := by simp [finSigma]
        have hfin : (⟨(finSigma m ⟨0, Nat.succ_pos (n + 1)⟩).val + 1, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]
      map_pt := by
        dsimp only [K0, loopSpace]
        rw [ptAt_K1] }
  invFun :=
    { map := fun n (a : A.carrier) =>
        ⟨{ val := fun i j => if i.val = 0 ∧ 0 < j.val then a else A.zero
           diag := fun i => by
             rw [if_neg (by omega)]
           cocycle := fun i j k hij hjk => by
             by_cases hi : i.val = 0
             · by_cases hj : 0 < j.val
               · have hk : 0 < k.val := by omega
                 have hj0 : j.val ≠ 0 := by omega
                 simp only [hi, hj, hk, hj0, and_self, false_and, ↓reduceIte]
                 exact A.add_zero a
               · have hj0 : j.val = 0 := by omega
                 by_cases hk : 0 < k.val
                 · simp only [hi, hj0, hk, and_self, ↓reduceIte, Nat.lt_irrefl]
                   exact A.zero_add a
                 · simp only [hi, hj0, hk, and_false, ↓reduceIte]
                   exact A.zero_add A.zero
             · have hj0 : j.val ≠ 0 := by omega
               simp only [hi, hj0, false_and, ↓reduceIte]
               exact A.zero_add A.zero
           nonmono := fun i j hji => by
             by_cases hi : i.val = 0
             · omega
             · simp [hi] }, by
          cases hpt : (K1 A).ptAt n with
          | mk valp dp cocp nmp =>
            have hvp : valp = fun _ _ => A.zero := by
              have := ptAt_K1 A n; rw [hpt] at this; exact this
            subst hvp
            congr 1⟩
      map_face := fun {n} m a => by
        apply Subtype.ext; apply cocycle1_ext; intro i j
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        cases iv with
        | zero =>
          cases jv with
          | zero => simp [K1, loopSpace, finDelta]
          | succ j' =>
            change a = if (finDelta ⟨m.val + 1, by omega⟩ ⟨0, hiv⟩).val = 0 ∧
              0 < (finDelta ⟨m.val + 1, by omega⟩ ⟨j' + 1, hjv⟩).val then a else A.zero
            rw [finDelta_succ_zero, finDelta_succ_succ m ⟨j', by omega⟩]; simp
        | succ i' =>
          change A.zero = if (finDelta ⟨m.val + 1, by omega⟩ ⟨i' + 1, hiv⟩).val = 0 ∧ _ then a else A.zero
          rw [finDelta_succ_succ m ⟨i', by omega⟩]; simp
      map_degen := fun {n} m a => by
        apply Subtype.ext; apply cocycle1_ext; intro i j
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        cases iv with
        | zero =>
          cases jv with
          | zero => simp [K1, loopSpace, finSigma]
          | succ j' =>
            change a = if (finSigma ⟨m.val + 1, by omega⟩ ⟨0, hiv⟩).val = 0 ∧
              0 < (finSigma ⟨m.val + 1, by omega⟩ ⟨j' + 1, hjv⟩).val then a else A.zero
            rw [finSigma_succ_zero, finSigma_succ_succ m ⟨j', by omega⟩]; simp
        | succ i' =>
          change A.zero = if (finSigma ⟨m.val + 1, by omega⟩ ⟨i' + 1, hiv⟩).val = 0 ∧ _ then a else A.zero
          rw [finSigma_succ_succ m ⟨i', by omega⟩]; simp
      map_pt := by
        apply Subtype.ext; apply cocycle1_ext; intro i j
        change (if i.val = 0 ∧ 0 < j.val then A.zero else A.zero) = ((K1 A).ptAt 1).val i j
        rw [ptAt_K1]; simp }
  left_inv := fun n x => by
    apply Subtype.ext
    cases x with
    | mk c hc =>
      have hd0 : ∀ i j : Fin (n + 1),
          c.val ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = A.zero := by
        intro i j
        have h := congrFun (congrFun (congrArg Cocycle1.val hc) i) j
        rw [ptAt_K1] at h
        simpa only [K1, finDelta_zero] using h
      apply cocycle1_ext; intro i j
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      cases iv with
      | zero =>
        cases jv with
        | zero => simp [c.diag]
        | succ j' =>
          change c.val ⟨0, Nat.succ_pos (n + 1)⟩ ⟨1, by omega⟩ = c.val ⟨0, hiv⟩ ⟨j' + 1, hjv⟩
          have hcoc := c.cocycle ⟨0, hiv⟩ ⟨1, by omega⟩ ⟨j' + 1, hjv⟩ (Nat.zero_le 1) (by dsimp only; omega)
          rw [hd0 ⟨0, Nat.succ_pos n⟩ ⟨j', by omega⟩, A.add_zero] at hcoc
          exact hcoc
      | succ i' =>
        cases jv with
        | zero =>
          change A.zero = c.val ⟨i' + 1, hiv⟩ ⟨0, hjv⟩
          exact (c.nonmono ⟨i' + 1, hiv⟩ ⟨0, hjv⟩ (by dsimp only; omega)).symm
        | succ j' => simp [hd0 ⟨i', by omega⟩ ⟨j', by omega⟩]
  right_inv := fun _ _ => rfl

/-- Composition of `PointedSSetIso`. -/
private def isoComp {X Y Z : PointedSSet} (e₁ : PointedSSetIso X Y) (e₂ : PointedSSetIso Y Z) :
    PointedSSetIso X Z where
  toFun :=
    { map := fun n x => e₂.toFun.map n (e₁.toFun.map n x)
      map_face := fun i x => by rw [e₁.toFun.map_face, e₂.toFun.map_face]
      map_degen := fun i x => by rw [e₁.toFun.map_degen, e₂.toFun.map_degen]
      map_pt := by rw [e₁.toFun.map_pt, e₂.toFun.map_pt] }
  invFun :=
    { map := fun n z => e₁.invFun.map n (e₂.invFun.map n z)
      map_face := fun i z => by rw [e₂.invFun.map_face, e₁.invFun.map_face]
      map_degen := fun i z => by rw [e₂.invFun.map_degen, e₁.invFun.map_degen]
      map_pt := by rw [e₂.invFun.map_pt, e₁.invFun.map_pt] }
  left_inv := fun n x => by dsimp only; rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun n z => by dsimp only; rw [e₁.right_inv, e₂.right_inv]

/-- Functoriality of `loopSpace` on `PointedSSetIso`. -/
private def loopIso {X Y : PointedSSet} (e : PointedSSetIso X Y) :
    PointedSSetIso (loopSpace X) (loopSpace Y) where
  toFun := loopMap e.toFun
  invFun := loopMap e.invFun
  left_inv := fun n x => by apply Subtype.ext; exact e.left_inv (n + 1) x.1
  right_inv := fun n y => by apply Subtype.ext; exact e.right_inv (n + 1) y.1

/-- Strict isomorphism `Omega^2 K(A, 2) ≅ K(A, 0)`. -/
private def isoLoop2K2 (A : AbGroupData) : PointedSSetIso (loopSpace2 (K2 A)) (K0 A) :=
  isoComp (loopIso (isoLoopK2 A)) (isoLoopK1 A)

/-! ### 4. Functoriality of `homologyMap` and transport along isomorphisms -/

private def compSSetMap {X Y Z : PointedSSet} (f : PointedSSetMap X Y) (g : PointedSSetMap Y Z) :
    PointedSSetMap X Z where
  map := fun n x => g.map n (f.map n x)
  map_face := fun i x => by rw [f.map_face, g.map_face]
  map_degen := fun i x => by rw [f.map_degen, g.map_degen]
  map_pt := by rw [f.map_pt, g.map_pt]

private lemma homologyMap_congr (R : CommRingData) {X Y : PointedSSet}
    (f g : PointedSSetMap X Y) (hfg : ∀ n x, f.map n x = g.map n x) (n : Nat) :
    homologyMap R f n = homologyMap R g n := by
  funext q
  refine @Quot.ind _ _ (fun q => homologyMap R f n q = homologyMap R g n q) (fun z => ?_) q
  change Quot.mk (Homologous R Y n) ⟨FreeMod.map (f.map n) z.1, _⟩ =
         Quot.mk (Homologous R Y n) ⟨FreeMod.map (g.map n) z.1, _⟩
  congr 1; apply Subtype.ext; dsimp only
  have hfun : f.map n = g.map n := funext (hfg n)
  rw [hfun]

private lemma homologyMap_comp (R : CommRingData) {X Y Z : PointedSSet}
    (f : PointedSSetMap X Y) (g : PointedSSetMap Y Z) (n : Nat) (q : Homology R X n) :
    homologyMap R g n (homologyMap R f n q) = homologyMap R (compSSetMap f g) n q := by
  refine @Quot.ind _ _ (fun q => homologyMap R g n (homologyMap R f n q) = homologyMap R (compSSetMap f g) n q) (fun z => ?_) q
  change Quot.mk (Homologous R Z n) ⟨FreeMod.map (g.map n) (FreeMod.map (f.map n) z.1), _⟩ =
         Quot.mk (Homologous R Z n) ⟨FreeMod.map (fun x => g.map n (f.map n x)) z.1, _⟩
  congr 1; apply Subtype.ext
  exact fm_map_comp (f.map n) (g.map n) z.1

private lemma homologyMap_id (R : CommRingData) (X : PointedSSet) (n : Nat)
    (f : PointedSSetMap X X) (hf : ∀ k x, f.map k x = x) (q : Homology R X n) :
    homologyMap R f n q = q := by
  refine @Quot.ind _ _ (fun q => homologyMap R f n q = q) (fun z => ?_) q
  change Quot.mk (Homologous R X n) ⟨FreeMod.map (f.map n) z.1, _⟩ = Quot.mk (Homologous R X n) z
  congr 1; apply Subtype.ext; dsimp only
  have hfun : f.map n = fun x => x := funext (hf n)
  rw [hfun]; exact fm_map_id z.1

private lemma isBijective_of_iso (R : CommRingData) {X Y : PointedSSet} (e : PointedSSetIso X Y) (n : Nat) :
    IsBijective (homologyMap R e.toFun n) := by
  have hl : ∀ q, homologyMap R e.invFun n (homologyMap R e.toFun n q) = q := fun q => by
    rw [homologyMap_comp]
    exact homologyMap_id R X n (compSSetMap e.toFun e.invFun) e.left_inv q
  have hr : ∀ q, homologyMap R e.toFun n (homologyMap R e.invFun n q) = q := fun q => by
    rw [homologyMap_comp]
    exact homologyMap_id R Y n (compSSetMap e.invFun e.toFun) e.right_inv q
  exact ⟨fun x y h => by rw [← hl x, ← hl y, h], fun y => ⟨homologyMap R e.invFun n y, hr y⟩⟩

private lemma isHREquiv_iff_of_iso_domain (R : CommRingData) {X X' Y : PointedSSet}
    (e : PointedSSetIso X X') (f : PointedSSetMap X Y) (f' : PointedSSetMap X' Y)
    (hcomm : ∀ n x, f'.map n (e.toFun.map n x) = f.map n x) :
    IsHREquiv R f ↔ IsHREquiv R f' := by
  have heq : ∀ n q, homologyMap R f' n (homologyMap R e.toFun n q) = homologyMap R f n q := fun n q => by
    rw [homologyMap_comp]
    exact congrFun (homologyMap_congr R (compSSetMap e.toFun f') f hcomm n) q
  constructor
  · intro hf n
    have hb := isBijective_of_iso R e n
    constructor
    · intro x y h
      rcases hb.2 x with ⟨x₀, rfl⟩
      rcases hb.2 y with ⟨y₀, rfl⟩
      rw [heq, heq] at h
      rw [(hf n).1 x₀ y₀ h]
    · intro z
      rcases (hf n).2 z with ⟨x₀, hx₀⟩
      exact ⟨homologyMap R e.toFun n x₀, by rw [heq, hx₀]⟩
  · intro hf' n
    have hb := isBijective_of_iso R e n
    constructor
    · intro x y h
      apply hb.1; apply (hf' n).1
      rw [heq, heq, h]
    · intro z
      rcases (hf' n).2 z with ⟨y, hy⟩
      rcases hb.2 y with ⟨x, rfl⟩
      exact ⟨x, by rw [← heq, hy]⟩

private lemma isHREquiv_iff_of_iso_codomain (R : CommRingData) {X Y Y' : PointedSSet}
    (e : PointedSSetIso Y Y') (f : PointedSSetMap X Y) (f' : PointedSSetMap X Y')
    (hcomm : ∀ n x, e.toFun.map n (f.map n x) = f'.map n x) :
    IsHREquiv R f ↔ IsHREquiv R f' := by
  have heq : ∀ n q, homologyMap R e.toFun n (homologyMap R f n q) = homologyMap R f' n q := fun n q => by
    rw [homologyMap_comp]
    exact congrFun (homologyMap_congr R (compSSetMap f e.toFun) f' hcomm n) q
  constructor
  · intro hf n
    have hb := isBijective_of_iso R e n
    constructor
    · intro x y h
      apply (hf n).1; apply hb.1
      rw [heq, heq, h]
    · intro z
      rcases hb.2 z with ⟨y, rfl⟩
      rcases (hf n).2 y with ⟨x, rfl⟩
      exact ⟨x, (heq n x).symm⟩
  · intro hf' n
    have hb := isBijective_of_iso R e n
    constructor
    · intro x y h
      apply (hf' n).1
      rw [← heq, ← heq, h]
    · intro y
      rcases (hf' n).2 (homologyMap R e.toFun n y) with ⟨x, hx⟩
      exact ⟨x, hb.1 _ _ (by rw [heq, hx])⟩

private def isoLoopPt : PointedSSetIso (loopSpace ptSSet) ptSSet where
  toFun := terminalMap _
  invFun :=
    { map := fun _ _ => ⟨(), rfl⟩
      map_face := fun _ _ => rfl
      map_degen := fun _ _ => rfl
      map_pt := rfl }
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

private def isoLoop2Pt : PointedSSetIso (loopSpace2 ptSSet) ptSSet :=
  isoComp (loopIso isoLoopPt) isoLoopPt

private lemma isHREquiv_loop_K2_iff (R : CommRingData) (A : AbGroupData) :
    IsHREquiv R (loopMap (terminalMap (K2 A))) ↔ IsHREquiv R (terminalMap (K1 A)) := by
  have h1 := isHREquiv_iff_of_iso_codomain R isoLoopPt
    (loopMap (terminalMap (K2 A))) (terminalMap (loopSpace (K2 A))) (fun _ _ => rfl)
  have h2 := isHREquiv_iff_of_iso_domain R (isoLoopK2 A)
    (terminalMap (loopSpace (K2 A))) (terminalMap (K1 A)) (fun _ _ => rfl)
  exact h1.trans h2

private lemma isHREquiv_loop2_K2_iff (R : CommRingData) (A : AbGroupData) :
    IsHREquiv R (loopMap2 (terminalMap (K2 A))) ↔ IsHREquiv R (terminalMap (K0 A)) := by
  have h1 := isHREquiv_iff_of_iso_codomain R isoLoop2Pt
    (loopMap2 (terminalMap (K2 A))) (terminalMap (loopSpace2 (K2 A))) (fun _ _ => rfl)
  have h2 := isHREquiv_iff_of_iso_domain R (isoLoop2K2 A)
    (terminalMap (loopSpace2 (K2 A))) (terminalMap (K0 A)) (fun _ _ => rfl)
  exact h1.trans h2

/-! ### 5. Homology of `ptSSet` and `K(Z/qZ, 1)` when `q` is invertible in `R` -/

private lemma homology_pt_subsingleton (R : CommRingData) (n : Nat) (hn : 1 ≤ n)
    (x y : Homology R ptSSet n) : x = y := by
  have hzero : ∀ q : Homology R ptSSet n, q = homologyZero R ptSSet n := by
    intro q
    refine @Quot.ind _ _ (fun q => q = homologyZero R ptSSet n) (fun z => ?_) q
    apply Quot.sound
    cases n with
    | zero => omega
    | succ k =>
      refine ⟨z.1, ?_⟩
      let z1 : FreeMod R (ptSSet.obj (k + 1)) := z.1
      change FreeMod.sub z1 (FreeMod.zero R (ptSSet.obj (k + 1))) = bdry R ptSSet (k + 1) z1
      rw [fm_sub_zero]
      -- On ptSSet, bdry (k + 1) z1 = z1 - bdry k z1 = z1 - 0 = z1!
      have hbd : bdry R ptSSet (k + 1) z1 = FreeMod.add z1 (FreeMod.neg (bdry R ptSSet k z1)) := by
        simp only [bdry]
        rw [freeSum_succ_zero]
        have h0 : FreeMod.smul (altSign R 0) (FreeMod.map (ptSSet.face ⟨0, Nat.succ_pos (k + 2)⟩) z1) = z1 := by
          simp only [altSign, Nat.zero_mod, ↓reduceIte, fm_one_smul]
          exact fm_map_id z1
        rw [h0]
        congr 1
        have h1 : freeSum (fun i : Fin (k + 2) =>
            FreeMod.smul (altSign R (i.val + 1)) (FreeMod.map (ptSSet.face (n := k + 1) ⟨i.val + 1, by omega⟩) z1)) =
            FreeMod.smul (R.neg R.one) (freeSum (fun i : Fin (k + 2) =>
              FreeMod.smul (altSign R i.val) (FreeMod.map (ptSSet.face i) z1))) := by
          rw [freeSum_smul]
          congr 1; funext i
          rw [altSign_succ, ← fm_mul_smul, ring_neg_mul, R.one_mul]
          rfl
        rw [h1, fm_neg_one_smul]; rfl
      have hz : bdry R ptSSet k z1 = FreeMod.zero R (ptSSet.obj k) := z.2
      rw [hbd, hz]
      exact (fm_sub_zero z1).symm
  rw [hzero x, hzero y]

private lemma isBijective_terminalMap_K1_zero (R : CommRingData) (A : AbGroupData) :
    IsBijective (homologyMap R (terminalMap (K1 A)) 0) := by
  have huniq : ∀ x : (K1 A).obj 0, x = (K1 A).pt := by
    intro x
    cases x with
    | mk v d coc nm =>
      congr 1; funext i j
      have hi : i = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
      have hj : j = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
      rw [hi, hj]; exact d _
  have hbdry0_K1 : ∀ b : Chain R (K1 A) 1, bdry R (K1 A) 0 b = FreeMod.zero R ((K1 A).obj 0) := by
    intro b
    simp only [bdry]
    change FreeMod.add (FreeMod.add (FreeMod.zero R _)
      (FreeMod.smul (altSign R 0) (FreeMod.map ((K1 A).face ⟨0, by omega⟩) b)))
      (FreeMod.smul (altSign R 1) (FreeMod.map ((K1 A).face ⟨1, by omega⟩) b)) = _
    rw [fm_zero_add]
    have hface : (K1 A).face ⟨0, by omega⟩ = (K1 A).face ⟨1, by omega⟩ :=
      funext (fun x => (huniq _).trans (huniq _).symm)
    rw [hface]
    simp only [altSign, Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.one_ne_zero]
    rw [fm_one_smul, fm_neg_one_smul]
    exact fm_add_right_neg _
  have hbdry0_pt : ∀ b : Chain R ptSSet 1, bdry R ptSSet 0 b = FreeMod.zero R (ptSSet.obj 0) := by
    intro b
    simp only [bdry]
    change FreeMod.add (FreeMod.add (FreeMod.zero R _)
      (FreeMod.smul (altSign R 0) (FreeMod.map (ptSSet.face ⟨0, by omega⟩) b)))
      (FreeMod.smul (altSign R 1) (FreeMod.map (ptSSet.face ⟨1, by omega⟩) b)) = _
    rw [fm_zero_add]
    simp only [altSign, Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.one_ne_zero]
    rw [fm_one_smul, fm_neg_one_smul]
    exact fm_add_right_neg _
  let inv0 : Chain R ptSSet 0 → Chain R (K1 A) 0 := FreeMod.map (fun _ => (K1 A).pt)
  have hlr : ∀ c : FreeMod R ((K1 A).obj 0), inv0 (chainMap R (terminalMap (K1 A)) 0 c) = c := fun c => by
    dsimp only [inv0, chainMap]
    rw [fm_map_comp]
    have hf : (fun _ : (K1 A).obj 0 => (K1 A).pt) = fun x => x := funext (fun x => (huniq x).symm)
    rw [hf]; exact fm_map_id c
  have hrl : ∀ c : FreeMod R (ptSSet.obj 0), chainMap R (terminalMap (K1 A)) 0 (inv0 c) = c := fun c => by
    dsimp only [inv0, chainMap]
    rw [fm_map_comp]
    exact fm_map_id c
  constructor
  · intro x y h
    -- Use Quot.ind and the fact that Homologous at 0 on ptSSet is equality!
    let proj0 : Homology R ptSSet 0 → FreeMod R (ptSSet.obj 0) :=
      Quot.lift (fun z : Cycle R ptSSet 0 => z.1) (fun z₁ z₂ ⟨b, hb⟩ => by
        rw [hbdry0_pt] at hb
        let x₁ : FreeMod R (ptSSet.obj 0) := z₁.1
        let x₂ : FreeMod R (ptSSet.obj 0) := z₂.1
        have hsub : FreeMod.add (FreeMod.sub x₁ x₂) x₂ = x₁ := by
          simp only [FreeMod.sub]; rw [fm_add_assoc, fm_add_left_neg, fm_add_zero]
        change x₁ = x₂
        rw [← hsub, hb, fm_zero_add])
    have hc := congrArg proj0 h
    refine @Quot.ind _ _ (fun x => ∀ y, proj0 (homologyMap R (terminalMap (K1 A)) 0 x) =
        proj0 (homologyMap R (terminalMap (K1 A)) 0 y) → x = y) (fun z₁ y => ?_) x y hc
    refine @Quot.ind _ _ (fun y => proj0 (homologyMap R (terminalMap (K1 A)) 0 (Quot.mk _ z₁)) =
        proj0 (homologyMap R (terminalMap (K1 A)) 0 y) → Quot.mk _ z₁ = y) (fun z₂ heq => ?_) y
    have h1 : chainMap R (terminalMap (K1 A)) 0 z₁.1 = chainMap R (terminalMap (K1 A)) 0 z₂.1 := heq
    have h2 : z₁.1 = z₂.1 := by rw [← hlr z₁.1, ← hlr z₂.1, h1]
    congr 1; exact Subtype.ext h2
  · intro y
    refine @Quot.ind _ _ (fun y => ∃ x, homologyMap R (terminalMap (K1 A)) 0 x = y) (fun z => ?_) y
    refine ⟨Quot.mk (Homologous R (K1 A) 0) ⟨inv0 z.1, trivial⟩, ?_⟩
    change Quot.mk (Homologous R ptSSet 0) ⟨chainMap R (terminalMap (K1 A)) 0 (inv0 z.1), trivial⟩ =
           Quot.mk (Homologous R ptSSet 0) z
    congr 1; apply Subtype.ext; exact hrl z.1

/-- Cone operator on `K1 A`: prepends vertex `0` with edge `g` to vertex `1`. -/
private def coneK1 (A : AbGroupData) (g : A.carrier) {n : Nat} (c : Cocycle1 A n) : Cocycle1 A (n + 1) where
  val := fun i j =>
    if hi : i.val = 0 then
      if hj : j.val = 0 then A.zero
      else A.add g (c.val ⟨0, Nat.succ_pos n⟩ ⟨j.val - 1, by omega⟩)
    else
      if hj : j.val = 0 then A.zero
      else c.val ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
  diag := fun i => by
    by_cases hi : i.val = 0
    · simp [hi]
    · simp [hi, c.diag]
  cocycle := fun i j k hij hjk => by
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · simp [hi, hj, A.zero_add]
      · have hk : k.val ≠ 0 := by omega
        simp only [hi, hj, hk, ↓reduceDIte]
        rw [A.add_assoc, c.cocycle ⟨0, Nat.succ_pos n⟩ ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
          (Nat.zero_le _) (by dsimp only; omega)]
    · have hj : j.val ≠ 0 := by omega
      have hk : k.val ≠ 0 := by omega
      simp only [hi, hj, hk, ↓reduceDIte]
      exact c.cocycle ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
        (by dsimp only; omega) (by dsimp only; omega)
  nonmono := fun i j hji => by
    by_cases hi : i.val = 0
    · omega
    · by_cases hj : j.val = 0
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceDIte]
        exact c.nonmono ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp only; omega)

private lemma face_zero_coneK1 (A : AbGroupData) (g : A.carrier) {n : Nat} (c : Cocycle1 A n) :
    (K1 A).face ⟨0, Nat.succ_pos (n + 1)⟩ (coneK1 A g c) = c := by
  apply cocycle1_ext; intro i j
  dsimp only [K1, coneK1]
  rw [finDelta_zero, finDelta_zero]; simp

private lemma face_succ_coneK1 (A : AbGroupData) (g : A.carrier) {n : Nat}
    (m : Fin (n + 2)) (c : Cocycle1 A (n + 1)) :
    (K1 A).face ⟨m.val + 1, by omega⟩ (coneK1 A g c) =
      coneK1 A (if m.val = 0 then A.add g (c.val ⟨0, Nat.succ_pos (n + 1)⟩ ⟨1, by omega⟩) else g)
        ((K1 A).face m c) := by
  apply cocycle1_ext; intro i j
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  cases iv with
  | zero =>
    cases jv with
    | zero =>
      dsimp only [K1, coneK1]
      rw [finDelta_succ_zero]; simp
    | succ j' =>
      dsimp only [K1, coneK1]
      rw [finDelta_succ_zero, finDelta_succ_succ m ⟨j', by omega⟩]
      simp only [↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      by_cases hm : m.val = 0
      · rw [if_pos hm, A.add_assoc]
        have hfd0 : finDelta m ⟨0, Nat.succ_pos n⟩ = ⟨1, by omega⟩ := by
          apply Fin.ext; simp [finDelta, hm]
        rw [hfd0]
        have hle : (1 : Nat) ≤ (finDelta m ⟨j', by omega⟩).val := by
          simp [finDelta, hm]
        rw [c.cocycle ⟨0, Nat.succ_pos (n + 1)⟩ ⟨1, by omega⟩ (finDelta m ⟨j', by omega⟩) (Nat.zero_le 1) hle]
      · rw [if_neg hm]
        have hfd0 : finDelta m ⟨0, Nat.succ_pos n⟩ = ⟨0, Nat.succ_pos (n + 1)⟩ := by
          apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;> omega
        rw [hfd0]
  | succ i' =>
    cases jv with
    | zero =>
      dsimp only [K1, coneK1]
      rw [finDelta_succ_succ m ⟨i', by omega⟩, finDelta_succ_zero]; simp
    | succ j' =>
      dsimp only [K1, coneK1]
      rw [finDelta_succ_succ m ⟨i', by omega⟩, finDelta_succ_succ m ⟨j', by omega⟩]; simp

/-- Reindexing a `freeSum` over `Fin q` by a bijection `a ↦ a + c` in `zmodAb q hq`. -/
private lemma freeSum_zmod_shift {R : CommRingData} {α : Type} (q : Nat) (hq : 0 < q)
    (c : Fin q) (f : Fin q → FreeMod R α) :
    freeSum (fun g : Fin q => f ((zmodAb q hq).add g c)) = freeSum f := by
  -- Use induction on `c.val`, shifting by 1 each step!
  have hstep : ∀ (g : Fin q → FreeMod R α),
      freeSum (fun i : Fin q => g ⟨(i.val + 1) % q, Nat.mod_lt _ hq⟩) = freeSum g := by
    intro g
    cases q with
    | zero => omega
    | succ m =>
      conv => rhs; rw [freeSum_succ_zero]
      change FreeMod.add (freeSum (fun i : Fin m => g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ hq⟩))
        (g ⟨(m + 1) % (m + 1), Nat.mod_lt _ hq⟩) =
        FreeMod.add (g ⟨0, hq⟩) (freeSum (fun i : Fin m => g ⟨i.val + 1, by omega⟩))
      rw [fm_add_comm]
      congr 1
      · congr 1; apply Fin.ext; exact Nat.mod_self (m + 1)
      · congr 1; funext i; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hiter : ∀ k : Nat, freeSum (fun i : Fin q => f ⟨(i.val + k) % q, Nat.mod_lt _ hq⟩) = freeSum f := by
    intro k
    induction k with
    | zero =>
      congr 1; funext i; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      have heq : (fun i : Fin q => f ⟨(i.val + (k + 1)) % q, Nat.mod_lt _ hq⟩) =
          (fun i : Fin q => (fun j : Fin q => f ⟨(j.val + k) % q, Nat.mod_lt _ hq⟩)
            ⟨(i.val + 1) % q, Nat.mod_lt _ hq⟩) := by
        funext i; congr 1; apply Fin.ext
        dsimp only
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]
      rw [heq]
      exact (hstep (fun j => f ⟨(j.val + k) % q, Nat.mod_lt _ hq⟩)).trans ih
  exact hiter c.val

private lemma isHREquiv_terminalMap_K1_zmod (R : CommRingData) (q : Nat) (hq : 2 ≤ q)
    (hunit : R.IsUnit (R.natCast q)) :
    IsHREquiv R (terminalMap (K1 (zmodAb q (by omega)))) := by
  let A := zmodAb q (by omega)
  rcases hunit with ⟨invq, hinvq⟩
  intro n
  cases n with
  | zero => exact isBijective_terminalMap_K1_zero R A
  | succ k =>
    -- Both H_{k+1}(K1 A; R) and H_{k+1}(ptSSet; R) are singletons!
    have hK1_zero : ∀ z : Cycle R (K1 A) (k + 1),
        Quot.mk (Homologous R (K1 A) (k + 1)) z = homologyZero R (K1 A) (k + 1) := by
      intro z
      apply Quot.sound
      -- Averaged contracting homotopy H(x) = invq • ∑_{g : Fin q} coneK1 A g x
      let coneG : {m : Nat} → Fin q → (K1 A).obj m → (K1 A).obj (m + 1) := fun g c => coneK1 A g c
      let H : {m : Nat} → Chain R (K1 A) m → Chain R (K1 A) (m + 1) := fun x =>
        FreeMod.smul invq (freeSum (fun g : Fin q => FreeMod.map (coneG g) x))
      refine ⟨H z.1, ?_⟩
      let z1 : FreeMod R ((K1 A).obj (k + 1)) := z.1
      change FreeMod.sub z1 (FreeMod.zero R ((K1 A).obj (k + 1))) = bdry R (K1 A) (k + 1) (H z1)
      rw [fm_sub_zero]
      -- Compute bdry (k + 1) (H z.1):
      have hcomm_sum : ∀ (m : Fin (k + 2)) (x : Chain R (K1 A) (k + 1)),
          freeSum (fun g : Fin q => FreeMod.map ((K1 A).face ⟨m.val + 1, by omega⟩) (FreeMod.map (coneG g) x)) =
          freeSum (fun g : Fin q => FreeMod.map (coneG g) (FreeMod.map ((K1 A).face m) x)) := by
        intro m x
        refine @Quot.ind _ _ (fun x =>
            freeSum (fun g : Fin q => FreeMod.map ((K1 A).face ⟨m.val + 1, by omega⟩) (FreeMod.map (coneG g) x)) =
            freeSum (fun g : Fin q => FreeMod.map (coneG g) (FreeMod.map ((K1 A).face m) x))) (fun e => ?_) x
        induction e with
        | zero => rfl
        | single r c =>
          change freeSum (fun g : Fin q => FreeMod.single r ((K1 A).face ⟨m.val + 1, by omega⟩ (coneG g c))) =
            freeSum (fun g : Fin q => FreeMod.single r (coneG g ((K1 A).face m c)))
          have hstep : ∀ g : Fin q,
              (K1 A).face ⟨m.val + 1, by omega⟩ (coneG g c) =
                coneG (if m.val = 0 then (zmodAb q (by omega)).add g (c.val ⟨0, Nat.succ_pos (k + 1)⟩ ⟨1, by omega⟩) else g)
                  ((K1 A).face m c) := fun g => face_succ_coneK1 A g m c
          simp only [hstep]
          by_cases hm : m.val = 0
          · simp only [hm, ↓reduceIte]
            exact freeSum_zmod_shift q (by omega) (c.val ⟨0, Nat.succ_pos (k + 1)⟩ ⟨1, by omega⟩)
              (fun g => FreeMod.single r (coneG g ((K1 A).face m c)))
          · simp only [hm, ↓reduceIte]
        | add e₁ e₂ ih1 ih2 =>
          change freeSum (fun g : Fin q => FreeMod.add
            (FreeMod.map ((K1 A).face ⟨m.val + 1, by omega⟩) (FreeMod.map (coneG g) (Quot.mk _ e₁)))
            (FreeMod.map ((K1 A).face ⟨m.val + 1, by omega⟩) (FreeMod.map (coneG g) (Quot.mk _ e₂)))) =
            freeSum (fun g : Fin q => FreeMod.add
              (FreeMod.map (coneG g) (FreeMod.map ((K1 A).face m) (Quot.mk _ e₁)))
              (FreeMod.map (coneG g) (FreeMod.map ((K1 A).face m) (Quot.mk _ e₂))))
          rw [← freeSum_add, ← freeSum_add, ih1, ih2]
        | neg e ih =>
          change freeSum (fun g : Fin q => FreeMod.neg
            (FreeMod.map ((K1 A).face ⟨m.val + 1, by omega⟩) (FreeMod.map (coneG g) (Quot.mk _ e)))) =
            freeSum (fun g : Fin q => FreeMod.neg
              (FreeMod.map (coneG g) (FreeMod.map ((K1 A).face m) (Quot.mk _ e))))
          have hneg : ∀ (f : Fin q → FreeMod R ((K1 A).obj (k + 1))),
              freeSum (fun g => FreeMod.neg (f g)) = FreeMod.smul (R.neg R.one) (freeSum f) := fun f => by
            rw [freeSum_smul]; congr 1; funext g; exact (fm_neg_one_smul _).symm
          rw [hneg, hneg, ih]
        | smul r e ih =>
          change freeSum (fun g : Fin q => FreeMod.smul r
            (FreeMod.map ((K1 A).face ⟨m.val + 1, by omega⟩) (FreeMod.map (coneG g) (Quot.mk _ e)))) =
            freeSum (fun g : Fin q => FreeMod.smul r
              (FreeMod.map (coneG g) (FreeMod.map ((K1 A).face m) (Quot.mk _ e))))
          rw [← freeSum_smul, ← freeSum_smul, ih]
      have hbd : bdry R (K1 A) (k + 1) (H z1) = FreeMod.sub z1 (H (bdry R (K1 A) k z1)) := by
        simp only [bdry]
        rw [freeSum_succ_zero]
        have h0 : FreeMod.smul (altSign R 0) (FreeMod.map ((K1 A).face ⟨0, Nat.succ_pos (k + 2)⟩) (H z1)) = z1 := by
          simp only [altSign, Nat.zero_mod, ↓reduceIte, fm_one_smul, H]
          rw [fm_map_smul, freeSum_map]
          have hfc : (fun g : Fin q => FreeMod.map ((K1 A).face ⟨0, Nat.succ_pos (k + 2)⟩) (FreeMod.map (coneG g) z1)) =
              fun _ => z1 := by
            funext g
            rw [fm_map_comp]
            have h1 : (fun c : (K1 A).obj (k + 1) => (K1 A).face ⟨0, Nat.succ_pos (k + 2)⟩ (coneG g c)) = fun c => c :=
              funext (face_zero_coneK1 A g)
            rw [h1]; exact fm_map_id z1
          rw [hfc, freeSum_const, ← fm_mul_smul, R.mul_comm, hinvq, fm_one_smul]
        rw [h0]
        change FreeMod.add z1 _ = FreeMod.add z1 (FreeMod.neg _)
        congr 1
        have hrest : freeSum (fun m : Fin (k + 2) =>
            FreeMod.smul (altSign R (m.val + 1)) (FreeMod.map ((K1 A).face ⟨m.val + 1, by omega⟩) (H z1))) =
            FreeMod.neg (H (freeSum (fun m : Fin (k + 2) =>
              FreeMod.smul (altSign R m.val) (FreeMod.map ((K1 A).face m) z1)))) := by
          dsimp only [H]
          rw [← fm_neg_one_smul, ← fm_mul_smul]
          have hlhs : (fun m : Fin (k + 2) =>
              FreeMod.smul (altSign R (m.val + 1)) (FreeMod.map ((K1 A).face ⟨m.val + 1, by omega⟩)
                (FreeMod.smul invq (freeSum (fun g : Fin q => FreeMod.map (coneG g) z1))))) =
              (fun m : Fin (k + 2) =>
                FreeMod.smul (R.mul (R.neg R.one) invq)
                  (freeSum (fun g : Fin q => FreeMod.map (coneG g)
                    (FreeMod.smul (altSign R m.val) (FreeMod.map ((K1 A).face m) z1))))) := by
            funext m
            rw [fm_map_smul, freeSum_map, hcomm_sum m z1, ← fm_mul_smul]
            have hcoef : R.mul (altSign R (m.val + 1)) invq = R.mul (R.mul (R.neg R.one) invq) (altSign R m.val) := by
              rw [altSign_succ, ring_neg_mul, ring_neg_mul, R.one_mul, ring_neg_mul, R.mul_comm]
            rw [hcoef, fm_mul_smul, freeSum_smul]
            congr 1; congr 1; funext g; rw [fm_map_smul]
          rw [hlhs, ← freeSum_smul, freeSum_comm]
          congr 1; congr 1; funext g
          rw [freeSum_map]
        exact hrest
      rw [hbd, z.2]
      have hH0 : H (FreeMod.zero R ((K1 A).obj k)) = FreeMod.zero R ((K1 A).obj (k + 1)) := by
        dsimp only [H]
        rw [freeSum_zero (fun g : Fin q => FreeMod.map (coneG g) (FreeMod.zero R ((K1 A).obj k))) (fun _ => rfl),
          fm_smul_zero]
      rw [hH0]
      exact (fm_sub_zero z1).symm
    constructor
    · intro x y _
      have hx : x = homologyZero R (K1 A) (k + 1) :=
        @Quot.ind _ _ (fun x => x = homologyZero R (K1 A) (k + 1)) hK1_zero x
      have hy : y = homologyZero R (K1 A) (k + 1) :=
        @Quot.ind _ _ (fun y => y = homologyZero R (K1 A) (k + 1)) hK1_zero y
      rw [hx, hy]
    · intro y
      exact ⟨homologyZero R (K1 A) (k + 1), homology_pt_subsingleton R (k + 1) (Nat.succ_pos k) _ y⟩

/-! ### 6. Disproof for `K(A, 0) → *` when `R` is nontrivial and `A` has a nonzero element -/

private def evalFreeExpr {R : CommRingData} {α : Type} (f : α → R.carrier) : FreeExpr R α → R.carrier
  | .zero => R.zero
  | .single r a => R.mul r (f a)
  | .add x y => R.add (evalFreeExpr f x) (evalFreeExpr f y)
  | .neg x => R.neg (evalFreeExpr f x)
  | .smul r x => R.mul r (evalFreeExpr f x)

private def evalFreeMod {R : CommRingData} {α : Type} (f : α → R.carrier) : FreeMod R α → R.carrier :=
  Quot.lift (evalFreeExpr f) (by
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => exact congrArg₂ R.add ih1 ih2
    | neg_congr _ ih => exact congrArg R.neg ih
    | smul_congr r _ ih => exact congrArg (R.mul r) ih
    | add_assoc _ _ _ => exact R.add_assoc _ _ _
    | zero_add _ => exact R.zero_add _
    | add_zero _ => exact R.add_zero _
    | add_left_neg _ => exact R.add_left_neg _
    | add_comm _ _ => exact R.add_comm _ _
    | single_zero _ => exact ring_zero_mul R _
    | single_add _ _ _ => exact ring_right_distrib R _ _ _
    | smul_single _ _ _ => exact (R.mul_assoc _ _ _).symm
    | smul_zero _ => exact ring_mul_zero R _
    | smul_add _ _ _ => exact R.left_distrib _ _ _
    | smul_neg _ _ => exact ring_mul_neg R _ _
    | one_smul _ => exact R.one_mul _
    | mul_smul _ _ _ => exact R.mul_assoc _ _ _
    | add_smul _ _ _ => exact ring_right_distrib R _ _ _)

private lemma k0_single_ne (R : CommRingData) (hR : R.Nontrivial)
    (A : AbGroupData) (a : A.carrier) (ha : a ≠ A.zero) :
    (Quot.mk (Homologous R (K0 A) 0) ⟨FreeMod.single R.one a, trivial⟩ : Homology R (K0 A) 0) ≠
    Quot.mk (Homologous R (K0 A) 0) ⟨FreeMod.single R.one A.zero, trivial⟩ := by
  intro heq
  have hbdry0 : ∀ b : Chain R (K0 A) 1, bdry R (K0 A) 0 b = FreeMod.zero R ((K0 A).obj 0) := by
    intro b
    simp only [bdry]
    change FreeMod.add (FreeMod.add (FreeMod.zero R _)
      (FreeMod.smul (altSign R 0) (FreeMod.map (fun x => x) b)))
      (FreeMod.smul (altSign R 1) (FreeMod.map (fun x => x) b)) = _
    rw [fm_zero_add]
    simp only [altSign, Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.one_ne_zero]
    rw [fm_one_smul, fm_neg_one_smul]
    exact fm_add_right_neg _
  let indA : A.carrier → R.carrier := fun x =>
    if @Decidable.decide (x = a) (Classical.propDecidable _) then R.one else R.zero
  let evH : Homology R (K0 A) 0 → R.carrier :=
    Quot.lift (fun z : Cycle R (K0 A) 0 => evalFreeMod indA z.1) (by
      intro z₁ z₂ ⟨b, hb⟩
      rw [hbdry0] at hb
      let x₁ : FreeMod R ((K0 A).obj 0) := z₁.1
      let x₂ : FreeMod R ((K0 A).obj 0) := z₂.1
      have hsub : FreeMod.add (FreeMod.sub x₁ x₂) x₂ = x₁ := by
        simp only [FreeMod.sub]
        rw [fm_add_assoc, fm_add_left_neg, fm_add_zero]
      have h1 : x₁ = x₂ := by
        rw [← hsub, hb, fm_zero_add]
      exact congrArg (evalFreeMod indA) h1)
  have hev := congrArg evH heq
  dsimp only [evH, evalFreeMod, evalFreeExpr, FreeMod.single, indA] at hev
  rw [R.one_mul, R.one_mul] at hev
  have h1 : @Decidable.decide (a = a) (Classical.propDecidable _) = true := by
    cases h : @Decidable.decide (a = a) (Classical.propDecidable _) with
    | true => rfl
    | false => exact absurd rfl (@of_decide_eq_false (a = a) (Classical.propDecidable _) h)
  have h2 : @Decidable.decide (A.zero = a) (Classical.propDecidable _) = false := by
    cases h : @Decidable.decide (A.zero = a) (Classical.propDecidable _) with
    | false => rfl
    | true => exact absurd (@of_decide_eq_true (A.zero = a) (Classical.propDecidable _) h).symm ha
  rw [h1, h2] at hev
  exact hR hev

private lemma not_isBijective_terminalMap_K0_zero (R : CommRingData) (hR : R.Nontrivial)
    (A : AbGroupData) (a : A.carrier) (ha : a ≠ A.zero) :
    ¬ IsBijective (homologyMap R (terminalMap (K0 A)) 0) := by
  intro hbij
  let x₁ : Homology R (K0 A) 0 := Quot.mk (Homologous R (K0 A) 0) ⟨FreeMod.single R.one a, trivial⟩
  let x₂ : Homology R (K0 A) 0 := Quot.mk (Homologous R (K0 A) 0) ⟨FreeMod.single R.one A.zero, trivial⟩
  exact k0_single_ne R hR A a ha (hbij.1 x₁ x₂ rfl)

/-! ### 7. Concrete ring facts (`ratRing`, `zmodRing`, `PeriodicHomology`) -/

private lemma ratRing_nontrivial : ratRing.Nontrivial := by
  intro h
  -- Use Quot.lift to distinguish (1, 0) from (0, 0)
  let isZero : RatQ → Prop := Quot.lift (fun p => p.1 = 0) (by
    intro a b hab
    dsimp only [RatRel] at hab
    apply propext; constructor
    · intro ha
      rw [ha, Int.zero_mul] at hab
      rcases Int.mul_eq_zero.mp hab.symm with h | h
      · exact h
      · exact absurd h (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero a.2))
    · intro hb
      rw [hb, Int.zero_mul] at hab
      rcases Int.mul_eq_zero.mp hab with h | h
      · exact h
      · exact absurd h (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero b.2)))
  have h0 : isZero ratRing.zero := rfl
  rw [← h] at h0
  exact Int.one_ne_zero h0

private lemma ratRing_two_isUnit : ratRing.IsUnit (ratRing.natCast 2) := by
  refine ⟨Quot.mk RatRel (1, 1), ?_⟩
  apply Quot.sound
  rfl

private lemma zmodRing_nontrivial (p : Nat) (hp : 1 < p) : (zmodRing p hp).Nontrivial := by
  intro h
  have := congrArg Fin.val h
  dsimp only [zmodRing] at this
  omega

private lemma zmodRing_natCast (p : Nat) (hp : 1 < p) (k : Nat) :
    (zmodRing p hp).natCast k = ⟨k % p, Nat.mod_lt k (by omega)⟩ := by
  induction k with
  | zero => apply Fin.ext; simp [CommRingData.natCast, zmodRing]
  | succ k ih =>
    apply Fin.ext
    change (((zmodRing p hp).natCast k).val + 1) % p = (k + 1) % p
    rw [ih]; dsimp only
    rw [Nat.mod_add_mod]

private lemma zmodRing_succ_isUnit (p : Nat) (hp : 1 < p) :
    (zmodRing p hp).IsUnit ((zmodRing p hp).natCast (p + 1)) := by
  refine ⟨(zmodRing p hp).one, ?_⟩
  rw [zmodRing_natCast]
  apply Fin.ext
  change ((p + 1) % p * 1) % p = 1
  have h1 : (p + 1) % p = 1 := by
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp]
  rw [h1, Nat.mul_one, Nat.mod_eq_of_lt hp]

private lemma isPeriodicEquiv_of_isHREquiv (p : Nat) (hp : 1 < p) (h : Nat)
    {X Y : PointedSSet} (f : PointedSSetMap X Y) (hf : IsHREquiv (zmodRing p hp) f) :
    IsPeriodicEquiv p hp h f := by
  intro n
  constructor
  · intro s₁ s₂ heq
    apply Subtype.ext; funext k
    exact (hf _).1 (s₁.1 k) (s₂.1 k) (congrFun (congrArg Subtype.val heq) k)
  · intro t
    let d := 2 * (p ^ h - 1)
    let r := intModNat n d
    let s : (k : Nat) → Homology (zmodRing p hp) X (r + k * d) :=
      fun k => Classical.choose ((hf (r + k * d)).2 (t.1 k))
    have hs : ∀ k, homologyMap (zmodRing p hp) f (r + k * d) (s k) = t.1 k :=
      fun k => Classical.choose_spec ((hf (r + k * d)).2 (t.1 k))
    have hsupp : ∃ N, ∀ k, N ≤ k → s k = homologyZero (zmodRing p hp) X (r + k * d) := by
      rcases t.2 with ⟨N, hN⟩
      refine ⟨N, fun k hk => ?_⟩
      apply (hf (r + k * d)).1
      rw [hs k, hN k hk]; rfl
    refine ⟨⟨s, hsupp⟩, ?_⟩
    apply Subtype.ext; funext k; exact hs k

private lemma not_isPeriodicEquiv_of_not_zero (p : Nat) (hp : 1 < p) (h : Nat)
    {X Y : PointedSSet} (f : PointedSSetMap X Y)
    (hnot : ∃ x₁ x₂ : Homology (zmodRing p hp) X 0,
      x₁ ≠ x₂ ∧ homologyMap (zmodRing p hp) f 0 x₁ = homologyMap (zmodRing p hp) f 0 x₂) :
    ¬ IsPeriodicEquiv p hp h f := by
  intro hper
  rcases hnot with ⟨x₁, x₂, hne, hsame⟩
  have hmod0 : intModNat 0 (2 * (p ^ h - 1)) = 0 := by simp [intModNat]
  let mkSeq : Homology (zmodRing p hp) X 0 → PeriodicHomology p hp h X 0 := fun x =>
    ⟨fun k =>
      if hk : k = 0 then
        (show 0 = intModNat 0 (2 * (p ^ h - 1)) + k * (2 * (p ^ h - 1)) by rw [hmod0, hk]; simp) ▸ x
      else homologyZero (zmodRing p hp) X _,
     ⟨1, fun k hk => by
       have hk0 : k ≠ 0 := by omega
       simp [hk0]⟩⟩
  have heq_map : periodicHomologyMap p hp h f 0 (mkSeq x₁) = periodicHomologyMap p hp h f 0 (mkSeq x₂) := by
    apply Subtype.ext; funext k
    dsimp only [periodicHomologyMap, mkSeq]
    by_cases hk : k = 0
    · simp only [dif_pos hk]
      have hdeg : 0 = intModNat 0 (2 * (p ^ h - 1)) + k * (2 * (p ^ h - 1)) := by rw [hmod0, hk]; simp
      exact (fun {m : Nat} (he : 0 = m) =>
        (by cases he; exact hsame : homologyMap (zmodRing p hp) f m (he ▸ x₁) = homologyMap (zmodRing p hp) f m (he ▸ x₂))) hdeg
    · simp only [dif_neg hk]
  have hseq_eq := (hper 0).1 (mkSeq x₁) (mkSeq x₂) heq_map
  have hk0 := congrFun (congrArg Subtype.val hseq_eq) 0
  dsimp only [mkSeq] at hk0
  simp only [↓reduceDIte] at hk0
  have hdeg0 : 0 = intModNat 0 (2 * (p ^ h - 1)) + 0 * (2 * (p ^ h - 1)) := by rw [hmod0]; simp
  have hx : x₁ = x₂ :=
    (fun {m : Nat} (he : 0 = m) (h : he ▸ x₁ = he ▸ x₂) => by cases he; exact h) hdeg0 hk0
  exact hne hx

/-! ### 8. Part 5: Positive contrast for integral homology `H_*(-; Z)` -/

private def nsmulAb (A : AbGroupData) : Nat → A.carrier → A.carrier
  | 0, _ => A.zero
  | n + 1, a => A.add (nsmulAb A n a) a

private def zsmulAb (A : AbGroupData) : Int → A.carrier → A.carrier
  | Int.ofNat n, a => nsmulAb A n a
  | Int.negSucc n, a => A.neg (nsmulAb A (n + 1) a)

private lemma nsmulAb_add (A : AbGroupData) (m n : Nat) (a : A.carrier) :
    nsmulAb A (m + n) a = A.add (nsmulAb A m a) (nsmulAb A n a) := by
  induction n with
  | zero => exact (A.add_zero _).symm
  | succ k ih =>
    change A.add (nsmulAb A (m + k) a) a = A.add (nsmulAb A m a) (A.add (nsmulAb A k a) a)
    rw [ih, A.add_assoc]

private lemma nsmulAb_mul (A : AbGroupData) (m n : Nat) (a : A.carrier) :
    nsmulAb A (m * n) a = nsmulAb A m (nsmulAb A n a) := by
  induction m with
  | zero => simp [nsmulAb]
  | succ k ih =>
    rw [Nat.succ_mul, nsmulAb_add, ih]; rfl

private lemma nsmulAb_add_right (A : AbGroupData) (n : Nat) (a b : A.carrier) :
    nsmulAb A n (A.add a b) = A.add (nsmulAb A n a) (nsmulAb A n b) := by
  induction n with
  | zero => exact (A.zero_add _).symm
  | succ k ih =>
    change A.add (nsmulAb A k (A.add a b)) (A.add a b) =
      A.add (A.add (nsmulAb A k a) a) (A.add (nsmulAb A k b) b)
    rw [ih, A.add_assoc, ← A.add_assoc (nsmulAb A k b), A.add_comm (nsmulAb A k b) a,
      A.add_assoc a, ← A.add_assoc]

private lemma zsmulAb_neg (A : AbGroupData) (z : Int) (a : A.carrier) :
    zsmulAb A (-z) a = A.neg (zsmulAb A z a) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact (ab_neg_zero A).symm
    | succ k => rfl
  | negSucc n =>
    have hnn : ∀ x : A.carrier, A.neg (A.neg x) = x := fun x => by
      calc A.neg (A.neg x)
          = A.add (A.neg (A.neg x)) A.zero := (A.add_zero _).symm
        _ = A.add (A.neg (A.neg x)) (A.add (A.neg x) x) := by rw [A.add_left_neg]
        _ = A.add (A.add (A.neg (A.neg x)) (A.neg x)) x := (A.add_assoc _ _ _).symm
        _ = x := by rw [A.add_left_neg, A.zero_add]
    exact (hnn _).symm

private lemma zsmulAb_add (A : AbGroupData) (z₁ z₂ : Int) (a : A.carrier) :
    zsmulAb A (z₁ + z₂) a = A.add (zsmulAb A z₁ a) (zsmulAb A z₂ a) := by
  have hsub : ∀ m n : Nat, zsmulAb A (Int.ofNat m + Int.negSucc n) a =
      A.add (nsmulAb A m a) (A.neg (nsmulAb A (n + 1) a)) := by
    intro m n
    by_cases h : n + 1 ≤ m
    · have heq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq]
      have hm : m = (m - (n + 1)) + (n + 1) := by omega
      conv => rhs; lhs; rw [hm, nsmulAb_add]
      rw [A.add_assoc, ab_add_right_neg, A.add_zero]; rfl
    · have heq : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq]
      have hn : n + 1 = (n - m + 1) + m := by omega
      conv => rhs; rhs; rw [hn, nsmulAb_add, ab_neg_add]
      rw [← A.add_assoc, A.add_comm (nsmulAb A m a), A.add_assoc, ab_add_right_neg, A.add_zero]; rfl
  cases z₁ with
  | ofNat m =>
    cases z₂ with
    | ofNat n => exact nsmulAb_add A m n a
    | negSucc n => exact hsub m n
  | negSucc m =>
    cases z₂ with
    | ofNat n => rw [Int.add_comm, A.add_comm]; exact hsub n m
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [heq]
      change A.neg (nsmulAb A (m + n + 2) a) = A.add (A.neg (nsmulAb A (m + 1) a)) (A.neg (nsmulAb A (n + 1) a))
      have h2 : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [h2, nsmulAb_add, ab_neg_add]

private lemma zsmulAb_add_right (A : AbGroupData) (z : Int) (a b : A.carrier) :
    zsmulAb A z (A.add a b) = A.add (zsmulAb A z a) (zsmulAb A z b) := by
  cases z with
  | ofNat n => exact nsmulAb_add_right A n a b
  | negSucc n =>
    change A.neg (nsmulAb A (n + 1) (A.add a b)) = _
    rw [nsmulAb_add_right, ab_neg_add]; rfl

private lemma zsmulAb_mul (A : AbGroupData) (z₁ z₂ : Int) (a : A.carrier) :
    zsmulAb A (z₁ * z₂) a = zsmulAb A z₁ (zsmulAb A z₂ a) := by
  have hneg_nsmul : ∀ n x, nsmulAb A n (A.neg x) = A.neg (nsmulAb A n x) := by
    intro n x; induction n with
    | zero => exact (ab_neg_zero A).symm
    | succ k ih =>
      change A.add (nsmulAb A k (A.neg x)) (A.neg x) = A.neg (A.add (nsmulAb A k x) x)
      rw [ih, ab_neg_add]
  cases z₁ with
  | ofNat m =>
    cases z₂ with
    | ofNat n => exact nsmulAb_mul A m n a
    | negSucc n =>
      have heq : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        simp [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.mul_neg]
      rw [heq, zsmulAb_neg]
      change A.neg (nsmulAb A (m * (n + 1)) a) = nsmulAb A m (A.neg (nsmulAb A (n + 1) a))
      rw [nsmulAb_mul, hneg_nsmul]
  | negSucc m =>
    cases z₂ with
    | ofNat n =>
      have heq : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        simp [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul]
      rw [heq, zsmulAb_neg]
      change A.neg (nsmulAb A ((m + 1) * n) a) = A.neg (nsmulAb A (m + 1) (nsmulAb A n a))
      rw [nsmulAb_mul]
    | negSucc n =>
      have heq : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        simp [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [heq]
      change nsmulAb A ((m + 1) * (n + 1)) a = A.neg (nsmulAb A (m + 1) (A.neg (nsmulAb A (n + 1) a)))
      rw [nsmulAb_mul, hneg_nsmul]
      have hnn : ∀ x : A.carrier, A.neg (A.neg x) = x := fun x => by
        calc A.neg (A.neg x)
            = A.add (A.neg (A.neg x)) A.zero := (A.add_zero _).symm
          _ = A.add (A.neg (A.neg x)) (A.add (A.neg x) x) := by rw [A.add_left_neg]
          _ = A.add (A.add (A.neg (A.neg x)) (A.neg x)) x := (A.add_assoc _ _ _).symm
          _ = x := by rw [A.add_left_neg, A.zero_add]
      exact (hnn _).symm

private def evalZExpr (A : AbGroupData) {α : Type} (f : α → A.carrier) : FreeExpr intRing α → A.carrier
  | .zero => A.zero
  | .single z a => zsmulAb A z (f a)
  | .add x y => A.add (evalZExpr A f x) (evalZExpr A f y)
  | .neg x => A.neg (evalZExpr A f x)
  | .smul z x => zsmulAb A z (evalZExpr A f x)

private def evalZMod (A : AbGroupData) {α : Type} (f : α → A.carrier) : FreeMod intRing α → A.carrier :=
  Quot.lift (evalZExpr A f) (by
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => exact congrArg₂ A.add ih1 ih2
    | neg_congr _ ih => exact congrArg A.neg ih
    | smul_congr r _ ih => exact congrArg (zsmulAb A r) ih
    | add_assoc _ _ _ => exact A.add_assoc _ _ _
    | zero_add _ => exact A.zero_add _
    | add_zero _ => exact A.add_zero _
    | add_left_neg _ => exact A.add_left_neg _
    | add_comm _ _ => exact A.add_comm _ _
    | single_zero _ => rfl
    | single_add _ _ _ => exact zsmulAb_add A _ _ _
    | smul_single _ _ _ => exact (zsmulAb_mul A _ _ _).symm
    | smul_zero r =>
      have h0 : ∀ n, nsmulAb A n A.zero = A.zero := by
        intro n; induction n with | zero => rfl | succ k ih => change A.add (nsmulAb A k A.zero) A.zero = _; rw [ih, A.add_zero]
      cases r with
      | ofNat n => exact h0 n
      | negSucc n => change A.neg (nsmulAb A (n + 1) A.zero) = A.zero; rw [h0, ab_neg_zero]
    | smul_add _ _ _ => exact zsmulAb_add_right A _ _ _
    | smul_neg r _ =>
      have h1 : ∀ z x, zsmulAb A z (A.neg x) = A.neg (zsmulAb A z x) := fun z x => by
        have h : A.add (zsmulAb A z (A.neg x)) (zsmulAb A z x) = A.zero := by
          rw [← zsmulAb_add_right, A.add_left_neg]
          have h0 : ∀ n, nsmulAb A n A.zero = A.zero := by
            intro n; induction n with | zero => rfl | succ k ih => change A.add (nsmulAb A k A.zero) A.zero = _; rw [ih, A.add_zero]
          cases z with
          | ofNat n => exact h0 n
          | negSucc n => change A.neg (nsmulAb A (n + 1) A.zero) = A.zero; rw [h0, ab_neg_zero]
        calc zsmulAb A z (A.neg x)
            = A.add (zsmulAb A z (A.neg x)) A.zero := (A.add_zero _).symm
          _ = A.add (zsmulAb A z (A.neg x)) (A.add (zsmulAb A z x) (A.neg (zsmulAb A z x))) := by rw [ab_add_right_neg]
          _ = A.add (A.add (zsmulAb A z (A.neg x)) (zsmulAb A z x)) (A.neg (zsmulAb A z x)) := (A.add_assoc _ _ _).symm
          _ = A.neg (zsmulAb A z x) := by rw [h, A.zero_add]
      exact h1 r _
    | one_smul _ => exact A.zero_add _
    | mul_smul _ _ _ => exact zsmulAb_mul A _ _ _
    | add_smul _ _ _ => exact zsmulAb_add A _ _ _)

private lemma not_isHREquiv_int_K1_of_ne_zero (A : AbGroupData) (a : A.carrier) (ha : a ≠ A.zero) :
    ¬ IsHREquiv intRing (terminalMap (K1 A)) := by
  intro heq
  let f1 : (K1 A).obj 1 → A.carrier := fun c => c.val ⟨0, by omega⟩ ⟨1, by omega⟩
  have hbdry1 : ∀ b : Chain intRing (K1 A) 2, evalZMod A f1 (bdry intRing (K1 A) 1 b) = A.zero := by
    intro b
    refine @Quot.ind _ _ (fun b => evalZMod A f1 (bdry intRing (K1 A) 1 b) = A.zero) (fun e => ?_) b
    induction e with
    | zero =>
      change evalZMod A f1 (bdry intRing (K1 A) 1 (FreeMod.zero intRing _)) = A.zero
      have h0 : bdry intRing (K1 A) 1 (FreeMod.zero intRing _) = FreeMod.zero intRing _ := by
        simp only [bdry]; exact freeSum_zero _ (fun _ => fm_smul_zero _)
      rw [h0]; rfl
    | single z σ =>
      let z' : Int := z
      change evalZMod A f1 (bdry intRing (K1 A) 1 (FreeMod.single z' σ)) = A.zero
      have hval : evalZMod A f1 (bdry intRing (K1 A) 1 (FreeMod.single z' σ)) =
          zsmulAb A z' (A.add (A.add (σ.val ⟨1, by omega⟩ ⟨2, by omega⟩)
            (A.neg (σ.val ⟨0, by omega⟩ ⟨2, by omega⟩))) (σ.val ⟨0, by omega⟩ ⟨1, by omega⟩)) := by
        simp only [bdry, freeSum, altSign, evalZMod, evalZExpr, FreeMod.add, FreeMod.smul,
          FreeMod.map, FreeMod.single, FreeMod.zero, FreeExpr.map, intRing]
        dsimp only [K1, f1, finDelta]
        simp only [Fin.val_last, Fin.val_castSucc, A.zero_add]
        have h1z : ∀ x, zsmulAb A (1 : Int) (zsmulAb A z' x) = zsmulAb A z' x := fun x => by
          rw [← zsmulAb_mul, Int.one_mul]
        have hnz : ∀ x, zsmulAb A (Int.neg 1) (zsmulAb A z' x) = zsmulAb A z' (A.neg x) := fun x => by
          rw [← zsmulAb_mul]
          have h1 : Int.neg 1 * z' = -z' := by change (-1) * z' = -z'; rw [Int.neg_mul, Int.one_mul]
          rw [h1, zsmulAb_neg]
          have h2 : A.add (zsmulAb A z' (A.neg x)) (zsmulAb A z' x) = A.zero := by
            rw [← zsmulAb_add_right, A.add_left_neg]
            have h0z : ∀ n, nsmulAb A n A.zero = A.zero := by
              intro n; induction n with | zero => rfl | succ k ih => change A.add (nsmulAb A k A.zero) A.zero = _; rw [ih, A.add_zero]
            cases z' with
            | ofNat n => exact h0z n
            | negSucc n => change A.neg (nsmulAb A (n + 1) A.zero) = A.zero; rw [h0z, ab_neg_zero]
          calc A.neg (zsmulAb A z' x)
              = A.add A.zero (A.neg (zsmulAb A z' x)) := (A.zero_add _).symm
            _ = A.add (A.add (zsmulAb A z' (A.neg x)) (zsmulAb A z' x)) (A.neg (zsmulAb A z' x)) := by rw [h2]
            _ = A.add (zsmulAb A z' (A.neg x)) (A.add (zsmulAb A z' x) (A.neg (zsmulAb A z' x))) := A.add_assoc _ _ _
            _ = zsmulAb A z' (A.neg x) := by rw [ab_add_right_neg, A.add_zero]
        simp [h1z, hnz, zsmulAb_add_right]
      rw [hval]
      have hcoc := σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide)
      have h0 : A.add (A.add (σ.val ⟨1, by omega⟩ ⟨2, by omega⟩)
          (A.neg (σ.val ⟨0, by omega⟩ ⟨2, by omega⟩))) (σ.val ⟨0, by omega⟩ ⟨1, by omega⟩) = A.zero := by
        rw [← hcoc, A.add_comm (σ.val ⟨1, by omega⟩ ⟨2, by omega⟩), A.add_assoc,
          A.add_comm (σ.val ⟨1, by omega⟩ ⟨2, by omega⟩), hcoc, A.add_left_neg]
      rw [h0]
      have h0z : ∀ n, nsmulAb A n A.zero = A.zero := by
        intro n; induction n with | zero => rfl | succ k ih => change A.add (nsmulAb A k A.zero) A.zero = _; rw [ih, A.add_zero]
      cases z with
      | ofNat n => exact h0z n
      | negSucc n => change A.neg (nsmulAb A (n + 1) A.zero) = A.zero; rw [h0z, ab_neg_zero]
    | add e₁ e₂ ih1 ih2 =>
      let q₁ : FreeMod intRing ((K1 A).obj 2) := Quot.mk _ e₁
      let q₂ : FreeMod intRing ((K1 A).obj 2) := Quot.mk _ e₂
      have hadd : bdry intRing (K1 A) 1 (FreeMod.add q₁ q₂) =
          FreeMod.add (bdry intRing (K1 A) 1 q₁) (bdry intRing (K1 A) 1 q₂) := by
        simp only [bdry]
        rw [freeSum_add]
        congr 1; funext i; rw [fm_map_add, fm_smul_add]
      change evalZMod A f1 (bdry intRing (K1 A) 1 (FreeMod.add q₁ q₂)) = A.zero
      rw [hadd]
      have hev_add : ∀ x y : FreeMod intRing ((K1 A).obj 1), evalZMod A f1 (FreeMod.add x y) = A.add (evalZMod A f1 x) (evalZMod A f1 y) := by
        intro x y
        refine @Quot.ind _ _ (fun x => evalZMod A f1 (FreeMod.add x y) = A.add (evalZMod A f1 x) (evalZMod A f1 y)) (fun a => ?_) x
        refine @Quot.ind _ _ (fun y => evalZMod A f1 (FreeMod.add (Quot.mk _ a) y) = A.add (evalZMod A f1 (Quot.mk _ a)) (evalZMod A f1 y)) (fun _ => rfl) y
      rw [hev_add (bdry intRing (K1 A) 1 q₁) (bdry intRing (K1 A) 1 q₂), ih1, ih2, A.zero_add]
    | neg e ih =>
      let q : FreeMod intRing ((K1 A).obj 2) := Quot.mk _ e
      have hneg : bdry intRing (K1 A) 1 (FreeMod.neg q) =
          FreeMod.neg (bdry intRing (K1 A) 1 q) := by
        rw [← fm_neg_one_smul q, ← fm_neg_one_smul (bdry intRing (K1 A) 1 q)]
        simp only [bdry]; rw [freeSum_smul]
        congr 1; funext i; rw [fm_map_smul, ← fm_mul_smul, ← fm_mul_smul, intRing.mul_comm]
      change evalZMod A f1 (bdry intRing (K1 A) 1 (FreeMod.neg q)) = A.zero
      rw [hneg]
      have hev_neg : ∀ x : FreeMod intRing ((K1 A).obj 1), evalZMod A f1 (FreeMod.neg x) = A.neg (evalZMod A f1 x) :=
        fun x => @Quot.ind _ _ (fun x => evalZMod A f1 (FreeMod.neg x) = A.neg (evalZMod A f1 x)) (fun _ => rfl) x
      rw [hev_neg (bdry intRing (K1 A) 1 q), ih, ab_neg_zero]
    | smul z e ih =>
      let q : FreeMod intRing ((K1 A).obj 2) := Quot.mk _ e
      have hsm : bdry intRing (K1 A) 1 (FreeMod.smul z q) =
          FreeMod.smul z (bdry intRing (K1 A) 1 q) := by
        simp only [bdry]; rw [freeSum_smul]
        congr 1; funext i; rw [fm_map_smul, ← fm_mul_smul, ← fm_mul_smul, intRing.mul_comm]
      change evalZMod A f1 (bdry intRing (K1 A) 1 (FreeMod.smul z q)) = A.zero
      rw [hsm]
      have hev_sm : ∀ x : FreeMod intRing ((K1 A).obj 1), evalZMod A f1 (FreeMod.smul z x) = zsmulAb A z (evalZMod A f1 x) :=
        fun x => @Quot.ind _ _ (fun x => evalZMod A f1 (FreeMod.smul z x) = zsmulAb A z (evalZMod A f1 x)) (fun _ => rfl) x
      rw [hev_sm (bdry intRing (K1 A) 1 q), ih]
      have h0z : ∀ n, nsmulAb A n A.zero = A.zero := by
        intro n; induction n with | zero => rfl | succ k ih => change A.add (nsmulAb A k A.zero) A.zero = _; rw [ih, A.add_zero]
      cases z with
      | ofNat n => exact h0z n
      | negSucc n => change A.neg (nsmulAb A (n + 1) A.zero) = A.zero; rw [h0z, ab_neg_zero]
  let evH1 : Homology intRing (K1 A) 1 → A.carrier :=
    Quot.lift (fun z : Cycle intRing (K1 A) 1 => evalZMod A f1 z.1) (by
      intro z₁ z₂ ⟨b, hb⟩
      have hsub : evalZMod A f1 (FreeMod.sub z₁.1 z₂.1) =
          A.add (evalZMod A f1 z₁.1) (A.neg (evalZMod A f1 z₂.1)) := by
        refine @Quot.ind _ _ (fun x => evalZMod A f1 (FreeMod.sub x z₂.1) = A.add (evalZMod A f1 x) (A.neg (evalZMod A f1 z₂.1))) (fun a => ?_) z₁.1
        refine @Quot.ind _ _ (fun y => evalZMod A f1 (FreeMod.sub (Quot.mk _ a) y) = A.add (evalZMod A f1 (Quot.mk _ a)) (A.neg (evalZMod A f1 y))) (fun _ => rfl) z₂.1
      rw [hb, hbdry1] at hsub
      calc evalZMod A f1 z₁.1
          = A.add (evalZMod A f1 z₁.1) A.zero := (A.add_zero _).symm
        _ = A.add (evalZMod A f1 z₁.1) (A.add (A.neg (evalZMod A f1 z₂.1)) (evalZMod A f1 z₂.1)) := by rw [A.add_left_neg]
        _ = A.add (A.add (evalZMod A f1 z₁.1) (A.neg (evalZMod A f1 z₂.1))) (evalZMod A f1 z₂.1) := (A.add_assoc _ _ _).symm
        _ = evalZMod A f1 z₂.1 := by rw [← hsub, A.zero_add])
  -- Construct 1-cycle edge(a)
  let edgeA : Cocycle1 A 1 :=
    { val := fun i j => if i.val = 0 ∧ j.val = 1 then a else A.zero
      diag := fun i => by
        split
        · omega
        · rfl
      cocycle := fun i j k hij hjk => by
        rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩; rcases k with ⟨kv, _⟩
        dsimp only at hij hjk
        (rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl) <;>
          (rcases (show jv = 0 ∨ jv = 1 by omega) with rfl | rfl) <;>
          (rcases (show kv = 0 ∨ kv = 1 by omega) with rfl | rfl) <;>
          first | omega | simp [A.zero_add, A.add_zero]
      nonmono := fun i j hji => by
        rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
        dsimp only at hji
        have : iv = 1 := by omega
        simp [this] }
  have hcyc : IsCycle intRing (K1 A) 1 (FreeMod.single (1 : Int) edgeA) := by
    have huniq : ∀ x : (K1 A).obj 0, x = (K1 A).pt := by
      intro x; cases x with | mk v d _ _ =>
        congr 1; funext i j
        have hi : i = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
        have hj : j = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
        rw [hi, hj]; exact d _
    simp only [IsCycle, bdry]
    change FreeMod.add (FreeMod.add (FreeMod.zero intRing _)
      (FreeMod.smul (altSign intRing 0) (FreeMod.map ((K1 A).face ⟨0, by omega⟩) _)))
      (FreeMod.smul (altSign intRing 1) (FreeMod.map ((K1 A).face ⟨1, by omega⟩) _)) = _
    rw [fm_zero_add]
    have hface : (K1 A).face ⟨0, by omega⟩ = (K1 A).face ⟨1, by omega⟩ :=
      funext (fun x => (huniq _).trans (huniq _).symm)
    rw [hface]
    simp only [altSign, Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.one_ne_zero]
    rw [fm_one_smul, fm_neg_one_smul]
    exact fm_add_right_neg _
  let c1 : Homology intRing (K1 A) 1 := Quot.mk (Homologous intRing (K1 A) 1) ⟨FreeMod.single (1 : Int) edgeA, hcyc⟩
  let c0 : Homology intRing (K1 A) 1 := homologyZero intRing (K1 A) 1
  have hsame : homologyMap intRing (terminalMap (K1 A)) 1 c1 = homologyMap intRing (terminalMap (K1 A)) 1 c0 :=
    homology_pt_subsingleton intRing 1 (Nat.le_refl 1) _ _
  have heq_c := (heq 1).1 c1 c0 hsame
  have hev := congrArg evH1 heq_c
  dsimp only [evH1, c1, c0, homologyZero, evalZMod, evalZExpr, FreeMod.single, f1, edgeA, zsmulAb, nsmulAb] at hev
  simp only [and_self, ↓reduceIte, A.zero_add] at hev
  exact ha hev

private lemma isHREquiv_of_trivial_Ab (R : CommRingData) (A : AbGroupData)
    (htriv : ∀ a : A.carrier, a = A.zero) :
    IsHREquiv R (terminalMap (K1 A)) ∧ IsHREquiv R (terminalMap (K0 A)) := by
  have hcoc_eq : ∀ {m : Nat} (c₁ c₂ : Cocycle1 A m), c₁ = c₂ := fun c₁ c₂ => by
    cases c₁ with | mk v1 _ _ _ => cases c₂ with | mk v2 _ _ _ => congr 1; funext i j; rw [htriv (v1 i j), htriv (v2 i j)]
  have iso1 : PointedSSetIso (K1 A) ptSSet :=
    { toFun := terminalMap (K1 A)
      invFun :=
        { map := fun n _ => (K1 A).ptAt n
          map_face := fun _ _ => hcoc_eq _ _
          map_degen := fun _ _ => hcoc_eq _ _
          map_pt := rfl }
      left_inv := fun _ _ => hcoc_eq _ _
      right_inv := fun _ _ => rfl }
  have iso0 : PointedSSetIso (K0 A) ptSSet :=
    { toFun := terminalMap (K0 A)
      invFun :=
        { map := fun _ _ => A.zero
          map_face := fun _ _ => rfl
          map_degen := fun _ _ => rfl
          map_pt := rfl }
      left_inv := fun _ a => (htriv a).symm
      right_inv := fun _ _ => rfl }
  exact ⟨fun n => isBijective_of_iso R iso1 n, fun n => isBijective_of_iso R iso0 n⟩

end OMA_mo_330158

theorem OMA.solution : type_of% @OMA.S_mo_330158.main := by
  open OMA.S_mo_330158 OMA_mo_330158 in
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- Part 1: strict loop-space isomorphisms
    intro A
    exact ⟨⟨isoLoopK2 A⟩, ⟨isoLoop2K2 A⟩⟩
  · -- Part 2: general disproof over any nontrivial R with q ≥ 2 invertible
    intro R hR q hq hunit
    refine ⟨?_, ?_⟩
    · rw [isHREquiv_loop_K2_iff]
      exact isHREquiv_terminalMap_K1_zmod R q hq hunit
    · rw [isHREquiv_loop2_K2_iff]
      intro h
      exact not_isBijective_terminalMap_K0_zero R hR (zmodAb q (by omega)) ⟨1, by omega⟩
        (fun heq => by have := congrArg Fin.val heq; dsimp only [zmodAb] at this; omega) (h 0)
  · -- Part 3a: counterexample over Q
    refine ⟨K2 (zmodAb 2 (by omega)), ptSSet, terminalMap _, ?_, ?_⟩
    · rw [isHREquiv_loop_K2_iff]
      exact isHREquiv_terminalMap_K1_zmod ratRing 2 (Nat.le_refl 2) ratRing_two_isUnit
    · rw [isHREquiv_loop2_K2_iff]
      intro h
      exact not_isBijective_terminalMap_K0_zero ratRing ratRing_nontrivial (zmodAb 2 (by omega))
        ⟨1, by omega⟩ (fun heq => by have := congrArg Fin.val heq; dsimp only [zmodAb] at this; omega) (h 0)
  · -- Part 3b: counterexample over Z/pZ for every p > 1
    intro p hp
    refine ⟨K2 (zmodAb (p + 1) (by omega)), ptSSet, terminalMap _, ?_, ?_⟩
    · rw [isHREquiv_loop_K2_iff]
      exact isHREquiv_terminalMap_K1_zmod (zmodRing p hp) (p + 1) (by omega) (zmodRing_succ_isUnit p hp)
    · rw [isHREquiv_loop2_K2_iff]
      intro h
      exact not_isBijective_terminalMap_K0_zero (zmodRing p hp) (zmodRing_nontrivial p hp)
        (zmodAb (p + 1) (by omega)) ⟨1, by omega⟩
        (fun heq => by have := congrArg Fin.val heq; dsimp only [zmodAb] at this; omega) (h 0)
  · -- Part 4: counterexample for 2(p^h - 1)-periodic F_p-homology
    intro p hp h hh
    let X := K2 (zmodAb (p + 1) (by omega))
    let f := terminalMap X
    refine ⟨X, ptSSet, f, ?_, ?_⟩
    · apply isPeriodicEquiv_of_isHREquiv p hp h (loopMap f)
      rw [isHREquiv_loop_K2_iff]
      exact isHREquiv_terminalMap_K1_zmod (zmodRing p hp) (p + 1) (by omega) (zmodRing_succ_isUnit p hp)
    · apply not_isPeriodicEquiv_of_not_zero p hp h (loopMap2 f)
      -- Transfer non-injectivity on H_0 from K0 (Z/(p+1)Z) to loopSpace2 X
      let e := isoLoop2K2 (zmodAb (p + 1) (by omega))
      let a1 : (zmodAb (p + 1) (by omega)).carrier := ⟨1, by omega⟩
      let a0 : (zmodAb (p + 1) (by omega)).carrier := ⟨0, by omega⟩
      let y1 : Homology (zmodRing p hp) (K0 (zmodAb (p + 1) (by omega))) 0 :=
        Quot.mk _ ⟨FreeMod.single (zmodRing p hp).one a1, trivial⟩
      let y2 : Homology (zmodRing p hp) (K0 (zmodAb (p + 1) (by omega))) 0 :=
        Quot.mk _ ⟨FreeMod.single (zmodRing p hp).one a0, trivial⟩
      let x1 := homologyMap (zmodRing p hp) e.invFun 0 y1
      let x2 := homologyMap (zmodRing p hp) e.invFun 0 y2
      refine ⟨x1, x2, ?_, ?_⟩
      · intro heq
        have hy : y1 = y2 := by
          have := congrArg (homologyMap (zmodRing p hp) e.toFun 0) heq
          dsimp only [x1, x2] at this
          rw [homologyMap_comp, homologyMap_comp,
            homologyMap_id (zmodRing p hp) _ 0 _ e.right_inv,
            homologyMap_id (zmodRing p hp) _ 0 _ e.right_inv] at this
          exact this
        exact k0_single_ne (zmodRing p hp) (zmodRing_nontrivial p hp) (zmodAb (p + 1) (by omega)) a1
          (fun h1 => by have := congrArg Fin.val h1; dsimp only [a1, zmodAb] at this; omega) hy
      · have h1 := homologyMap_comp (zmodRing p hp) e.invFun (loopMap2 f) 0 y1
        have h2 := homologyMap_comp (zmodRing p hp) e.invFun (loopMap2 f) 0 y2
        dsimp only [x1, x2]
        rw [h1, h2]
        rfl
  · -- Part 5: positive contrast for integral homology
    intro A
    refine ⟨?_, ?_⟩
    · rw [isHREquiv_loop_K2_iff]
      constructor
      · intro heq a
        exact Classical.byContradiction (fun ha => not_isHREquiv_int_K1_of_ne_zero A a ha heq)
      · intro htriv
        exact (isHREquiv_of_trivial_Ab intRing A htriv).1
    · rw [isHREquiv_loop2_K2_iff]
      constructor
      · intro heq a
        exact Classical.byContradiction (fun ha =>
          not_isBijective_terminalMap_K0_zero intRing (by intro h; exact Int.one_ne_zero h) A a ha (heq 0))
      · intro htriv
        exact (isHREquiv_of_trivial_Ab intRing A htriv).2
