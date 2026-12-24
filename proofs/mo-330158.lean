import OMAStatements.S_mo_330158

/-!
# Proof of mo-330158

If `Omega f` is an `E_*`-equivalence, need `Omega^2 f` be an `E_*`-equivalence?

We prove all five conjuncts of `OMA.S_mo_330158.main` constructively (without
`Classical.choice`):
1. Strict loop-space isomorphisms `Omega K(A, 2) ≅ K(A, 1)` and `Omega^2 K(A, 2) ≅ K(A, 0)`.
2. General counterexample over any nontrivial commutative ring `R` with an invertible
   integer `q >= 2` via an explicit contracting homotopy on `C_*(K(Z/qZ, 1); R)` and an
   explicit `H_0` evaluation functional on `K(Z/qZ, 0)`.
3. Concrete disproofs over `Q` (a PID, `q = 2`) and over `Z/pZ` (`q = p + 1`) for every
   `p >= 2`.
4. Concrete disproofs for `2(p^h - 1)`-periodic `F_p`-homology for every `p >= 2`, `h >= 1`.
5. Positive contrast for integral homology `H_*(-; Z)` via the Hurewicz evaluation map
   `H_1(K(A, 1); Z) -> A` and `H_0(K(A, 0); Z) -> A`.
-/

namespace OMA

open OMA.S_mo_330158

/-! ## Section 1: Basic Algebraic Lemmas -/

private lemma ab_add_zero (A : AbGroupData) (x : A.carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg (A : AbGroupData) (x : A.carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_zero (A : AbGroupData) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private lemma ab_neg_add (A : AbGroupData) (x y : A.carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h1 : A.add (A.neg (A.add x y)) (A.add x y) = A.zero := A.add_left_neg _
  have h2 : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
      A.add_assoc x (A.neg y) y, A.add_left_neg, ab_add_zero, A.add_left_neg]
  have h3 : A.add (A.neg (A.add x y)) (A.add (A.add x y) (A.add (A.neg x) (A.neg y))) =
      A.add (A.neg (A.add x y)) A.zero := by
    rw [A.add_comm (A.add x y), h2]
  rw [← A.add_assoc, h1, A.zero_add, ab_add_zero] at h3
  exact h3.symm

private lemma ab_neg_neg (A : AbGroupData) (x : A.carrier) : A.neg (A.neg x) = x := by
  have h : A.add (A.neg (A.neg x)) (A.add (A.neg x) x) = A.add (A.neg (A.neg x)) A.zero := by
    rw [A.add_left_neg]
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, ab_add_zero] at h
  exact h.symm

private lemma ring_add_zero (R : CommRingData) (x : R.carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private lemma ring_add_right_neg (R : CommRingData) (x : R.carrier) :
    R.add x (R.neg x) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private lemma ring_add_left_cancel (R : CommRingData) {a b c : R.carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private lemma ring_right_distrib (R : CommRingData) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma ring_mul_zero (R : CommRingData) (a : R.carrier) :
    R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, ring_add_zero]
  exact ring_add_left_cancel R h

private lemma ring_zero_mul (R : CommRingData) (a : R.carrier) :
    R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private lemma ring_neg_neg (R : CommRingData) (a : R.carrier) :
    R.neg (R.neg a) = a := by
  have h : R.add (R.neg a) (R.neg (R.neg a)) = R.add (R.neg a) a := by
    rw [ring_add_right_neg, R.add_left_neg]
  exact ring_add_left_cancel R h

private lemma altSign_succ (R : CommRingData) (k : Nat) :
    altSign R (k + 1) = R.neg (altSign R k) := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1, ring_neg_neg]

/-! ## Section 2: FreeMod Module Axioms and Universal Property -/

private lemma fm_add_assoc {R : CommRingData} {α : Type} (x y z : FreeMod R α) :
    FreeMod.add (FreeMod.add x y) z = FreeMod.add x (FreeMod.add y z) := by
  refine @Quot.ind _ _ (fun a => FreeMod.add (FreeMod.add a y) z = FreeMod.add a (FreeMod.add y z))
    (fun a => ?_) x
  refine @Quot.ind _ _ (fun b => FreeMod.add (FreeMod.add (Quot.mk _ a) b) z =
    FreeMod.add (Quot.mk _ a) (FreeMod.add b z)) (fun b => ?_) y
  refine @Quot.ind _ _ (fun c => FreeMod.add (FreeMod.add (Quot.mk _ a) (Quot.mk _ b)) c =
    FreeMod.add (Quot.mk _ a) (FreeMod.add (Quot.mk _ b) c)) (fun c => ?_) z
  exact Quot.sound (FreeRel.add_assoc a b c)

private lemma fm_zero_add {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.add (FreeMod.zero R α) x = x := by
  refine @Quot.ind _ _ (fun a => FreeMod.add (FreeMod.zero R α) a = a) (fun a => ?_) x
  exact Quot.sound (FreeRel.zero_add a)

private lemma fm_add_comm {R : CommRingData} {α : Type} (x y : FreeMod R α) :
    FreeMod.add x y = FreeMod.add y x := by
  refine @Quot.ind _ _ (fun a => FreeMod.add a y = FreeMod.add y a) (fun a => ?_) x
  refine @Quot.ind _ _ (fun b => FreeMod.add (Quot.mk _ a) b = FreeMod.add b (Quot.mk _ a))
    (fun b => ?_) y
  exact Quot.sound (FreeRel.add_comm a b)

private lemma fm_add_zero {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.add x (FreeMod.zero R α) = x := by
  rw [fm_add_comm, fm_zero_add]

private lemma fm_add_left_neg {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.add (FreeMod.neg x) x = FreeMod.zero R α := by
  refine @Quot.ind _ _ (fun a => FreeMod.add (FreeMod.neg a) a = FreeMod.zero R α) (fun a => ?_) x
  exact Quot.sound (FreeRel.add_left_neg a)

private lemma fm_add_right_neg {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.add x (FreeMod.neg x) = FreeMod.zero R α := by
  rw [fm_add_comm, fm_add_left_neg]

private lemma fm_add_left_cancel {R : CommRingData} {α : Type} {a b c : FreeMod R α}
    (h : FreeMod.add a b = FreeMod.add a c) : b = c := by
  have h1 := congrArg (FreeMod.add (FreeMod.neg a)) h
  rw [← fm_add_assoc, ← fm_add_assoc, fm_add_left_neg, fm_zero_add, fm_zero_add] at h1
  exact h1

private lemma fm_neg_zero {R : CommRingData} {α : Type} :
    FreeMod.neg (FreeMod.zero R α) = FreeMod.zero R α := by
  have h := fm_add_left_neg (FreeMod.zero R α)
  rw [fm_add_zero] at h
  exact h

private lemma fm_neg_add {R : CommRingData} {α : Type} (x y : FreeMod R α) :
    FreeMod.neg (FreeMod.add x y) = FreeMod.add (FreeMod.neg x) (FreeMod.neg y) := by
  have h : FreeMod.add (FreeMod.add x y) (FreeMod.neg (FreeMod.add x y)) =
      FreeMod.add (FreeMod.add x y) (FreeMod.add (FreeMod.neg x) (FreeMod.neg y)) := by
    rw [fm_add_right_neg, fm_add_assoc, ← fm_add_assoc y (FreeMod.neg x) (FreeMod.neg y),
      fm_add_comm y (FreeMod.neg x), fm_add_assoc (FreeMod.neg x) y (FreeMod.neg y),
      fm_add_right_neg, fm_add_zero, fm_add_right_neg]
  exact fm_add_left_cancel h

private lemma fm_sub_zero {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.sub x (FreeMod.zero R α) = x := by
  change FreeMod.add x (FreeMod.neg (FreeMod.zero R α)) = x
  rw [fm_neg_zero, fm_add_zero]

private lemma fm_smul_add {R : CommRingData} {α : Type} (r : R.carrier) (x y : FreeMod R α) :
    FreeMod.smul r (FreeMod.add x y) = FreeMod.add (FreeMod.smul r x) (FreeMod.smul r y) := by
  refine @Quot.ind _ _ (fun a => FreeMod.smul r (FreeMod.add a y) =
    FreeMod.add (FreeMod.smul r a) (FreeMod.smul r y)) (fun a => ?_) x
  refine @Quot.ind _ _ (fun b => FreeMod.smul r (FreeMod.add (Quot.mk _ a) b) =
    FreeMod.add (FreeMod.smul r (Quot.mk _ a)) (FreeMod.smul r b)) (fun b => ?_) y
  exact Quot.sound (FreeRel.smul_add r a b)

private lemma fm_add_smul {R : CommRingData} {α : Type} (r s : R.carrier) (x : FreeMod R α) :
    FreeMod.smul (R.add r s) x = FreeMod.add (FreeMod.smul r x) (FreeMod.smul s x) := by
  refine @Quot.ind _ _ (fun a => FreeMod.smul (R.add r s) a =
    FreeMod.add (FreeMod.smul r a) (FreeMod.smul s a)) (fun a => ?_) x
  exact Quot.sound (FreeRel.add_smul r s a)

private lemma fm_smul_smul {R : CommRingData} {α : Type} (r s : R.carrier) (x : FreeMod R α) :
    FreeMod.smul r (FreeMod.smul s x) = FreeMod.smul (R.mul r s) x := by
  refine @Quot.ind _ _ (fun a => FreeMod.smul r (FreeMod.smul s a) =
    FreeMod.smul (R.mul r s) a) (fun a => ?_) x
  exact (Quot.sound (FreeRel.mul_smul r s a)).symm

private lemma fm_one_smul {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.smul R.one x = x := by
  refine @Quot.ind _ _ (fun a => FreeMod.smul R.one a = a) (fun a => ?_) x
  exact Quot.sound (FreeRel.one_smul a)

private lemma fm_zero_smul {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.smul R.zero x = FreeMod.zero R α := by
  have h : FreeMod.add (FreeMod.smul R.zero x) (FreeMod.smul R.zero x) =
      FreeMod.add (FreeMod.smul R.zero x) (FreeMod.zero R α) := by
    rw [← fm_add_smul, R.zero_add, fm_add_zero]
  exact fm_add_left_cancel h

private lemma fm_smul_zero {R : CommRingData} {α : Type} (r : R.carrier) :
    FreeMod.smul r (FreeMod.zero R α) = FreeMod.zero R α := by
  have h : FreeMod.add (FreeMod.smul r (FreeMod.zero R α)) (FreeMod.smul r (FreeMod.zero R α)) =
      FreeMod.add (FreeMod.smul r (FreeMod.zero R α)) (FreeMod.zero R α) := by
    rw [← fm_smul_add, fm_zero_add, fm_add_zero]
  exact fm_add_left_cancel h

private lemma fm_neg_smul {R : CommRingData} {α : Type} (r : R.carrier) (x : FreeMod R α) :
    FreeMod.smul (R.neg r) x = FreeMod.neg (FreeMod.smul r x) := by
  have h : FreeMod.add (FreeMod.smul r x) (FreeMod.smul (R.neg r) x) =
      FreeMod.add (FreeMod.smul r x) (FreeMod.neg (FreeMod.smul r x)) := by
    rw [← fm_add_smul, ring_add_right_neg, fm_zero_smul, fm_add_right_neg]
  exact fm_add_left_cancel h

private lemma fm_smul_neg {R : CommRingData} {α : Type} (r : R.carrier) (x : FreeMod R α) :
    FreeMod.smul r (FreeMod.neg x) = FreeMod.neg (FreeMod.smul r x) := by
  have h : FreeMod.add (FreeMod.smul r x) (FreeMod.smul r (FreeMod.neg x)) =
      FreeMod.add (FreeMod.smul r x) (FreeMod.neg (FreeMod.smul r x)) := by
    rw [← fm_smul_add, fm_add_right_neg, fm_smul_zero, fm_add_right_neg]
  exact fm_add_left_cancel h

private lemma fm_smul_single {R : CommRingData} {α : Type} (r s : R.carrier) (a : α) :
    FreeMod.smul r (FreeMod.single s a) = FreeMod.single (R.mul r s) a :=
  Quot.sound (FreeRel.smul_single r s a)

private lemma fm_map_add {R : CommRingData} {α β : Type} (f : α → β) (x y : FreeMod R α) :
    FreeMod.map f (FreeMod.add x y) = FreeMod.add (FreeMod.map f x) (FreeMod.map f y) := by
  refine @Quot.ind _ _ (fun a => FreeMod.map f (FreeMod.add a y) =
    FreeMod.add (FreeMod.map f a) (FreeMod.map f y)) (fun a => ?_) x
  refine @Quot.ind _ _ (fun b => FreeMod.map f (FreeMod.add (Quot.mk _ a) b) =
    FreeMod.add (FreeMod.map f (Quot.mk _ a)) (FreeMod.map f b)) (fun _ => rfl) y

private lemma fm_map_neg {R : CommRingData} {α β : Type} (f : α → β) (x : FreeMod R α) :
    FreeMod.map f (FreeMod.neg x) = FreeMod.neg (FreeMod.map f x) :=
  @Quot.ind _ _ (fun a => FreeMod.map f (FreeMod.neg a) = FreeMod.neg (FreeMod.map f a))
    (fun _ => rfl) x

private lemma fm_map_smul {R : CommRingData} {α β : Type} (f : α → β) (r : R.carrier)
    (x : FreeMod R α) :
    FreeMod.map f (FreeMod.smul r x) = FreeMod.smul r (FreeMod.map f x) :=
  @Quot.ind _ _ (fun a => FreeMod.map f (FreeMod.smul r a) = FreeMod.smul r (FreeMod.map f a))
    (fun _ => rfl) x

private lemma fm_map_id {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.map (fun a => a) x = x := by
  refine @Quot.ind _ _ (fun a => FreeMod.map (fun t => t) a = a) (fun a => ?_) x
  change Quot.mk (FreeRel R α) (a.map (fun t => t)) = Quot.mk (FreeRel R α) a
  congr 1
  induction a with
  | zero => rfl
  | single r t => rfl
  | add u v ih1 ih2 => simp only [FreeExpr.map, ih1, ih2]
  | neg u ih => simp only [FreeExpr.map, ih]
  | smul r u ih => simp only [FreeExpr.map, ih]

private lemma fm_map_comp {R : CommRingData} {α β γ : Type} (g : β → γ) (f : α → β)
    (x : FreeMod R α) :
    FreeMod.map g (FreeMod.map f x) = FreeMod.map (fun a => g (f a)) x := by
  refine @Quot.ind _ _ (fun a => FreeMod.map g (FreeMod.map f a) =
    FreeMod.map (fun t => g (f t)) a) (fun a => ?_) x
  change Quot.mk (FreeRel R γ) ((a.map f).map g) = Quot.mk (FreeRel R γ) (a.map (fun t => g (f t)))
  congr 1
  induction a with
  | zero => rfl
  | single r t => rfl
  | add u v ih1 ih2 => simp only [FreeExpr.map, ih1, ih2]
  | neg u ih => simp only [FreeExpr.map, ih]
  | smul r u ih => simp only [FreeExpr.map, ih]

/-! ### Finite sums in `FreeMod` -/

private lemma freeSum_congr {R : CommRingData} {α : Type} {n : Nat}
    {f g : Fin n → FreeMod R α} (h : ∀ i, f i = g i) : freeSum f = freeSum g := by
  have hfg : f = g := funext h
  rw [hfg]

private lemma freeSum_add {R : CommRingData} {α : Type} {n : Nat}
    (f g : Fin n → FreeMod R α) :
    freeSum (fun i => FreeMod.add (f i) (g i)) = FreeMod.add (freeSum f) (freeSum g) := by
  induction n with
  | zero => exact (fm_zero_add _).symm
  | succ k ih =>
    change FreeMod.add (freeSum (fun i : Fin k => FreeMod.add (f i.castSucc) (g i.castSucc)))
        (FreeMod.add (f (Fin.last k)) (g (Fin.last k))) =
      FreeMod.add (FreeMod.add (freeSum (fun i : Fin k => f i.castSucc)) (f (Fin.last k)))
        (FreeMod.add (freeSum (fun i : Fin k => g i.castSucc)) (g (Fin.last k)))
    rw [ih]
    rw [fm_add_assoc, ← fm_add_assoc (freeSum (fun i : Fin k => g i.castSucc)) (f (Fin.last k)),
      fm_add_comm (freeSum (fun i : Fin k => g i.castSucc)) (f (Fin.last k)),
      fm_add_assoc (f (Fin.last k)), ← fm_add_assoc]

private lemma freeSum_smul {R : CommRingData} {α : Type} {n : Nat}
    (r : R.carrier) (f : Fin n → FreeMod R α) :
    FreeMod.smul r (freeSum f) = freeSum (fun i => FreeMod.smul r (f i)) := by
  induction n with
  | zero => exact fm_smul_zero r
  | succ k ih =>
    change FreeMod.smul r (FreeMod.add (freeSum (fun i : Fin k => f i.castSucc)) (f (Fin.last k))) =
      FreeMod.add (freeSum (fun i : Fin k => FreeMod.smul r (f i.castSucc)))
        (FreeMod.smul r (f (Fin.last k)))
    rw [fm_smul_add, ih]

private lemma freeSum_neg {R : CommRingData} {α : Type} {n : Nat}
    (f : Fin n → FreeMod R α) :
    FreeMod.neg (freeSum f) = freeSum (fun i => FreeMod.neg (f i)) := by
  induction n with
  | zero => exact fm_neg_zero
  | succ k ih =>
    change FreeMod.neg (FreeMod.add (freeSum (fun i : Fin k => f i.castSucc)) (f (Fin.last k))) =
      FreeMod.add (freeSum (fun i : Fin k => FreeMod.neg (f i.castSucc)))
        (FreeMod.neg (f (Fin.last k)))
    rw [fm_neg_add, ih]

private lemma freeSum_map {R : CommRingData} {α β : Type} {n : Nat}
    (g : α → β) (f : Fin n → FreeMod R α) :
    FreeMod.map g (freeSum f) = freeSum (fun i => FreeMod.map g (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change FreeMod.map g (FreeMod.add (freeSum (fun i : Fin k => f i.castSucc)) (f (Fin.last k))) =
      FreeMod.add (freeSum (fun i : Fin k => FreeMod.map g (f i.castSucc)))
        (FreeMod.map g (f (Fin.last k)))
    rw [fm_map_add, ih]

private lemma freeSum_const {R : CommRingData} {α : Type} (n : Nat) (x : FreeMod R α) :
    freeSum (fun _ : Fin n => x) = FreeMod.smul (R.natCast n) x := by
  induction n with
  | zero => exact (fm_zero_smul x).symm
  | succ k ih =>
    change FreeMod.add (freeSum (fun _ : Fin k => x)) x =
      FreeMod.smul (R.add (R.natCast k) R.one) x
    rw [ih, fm_add_smul, fm_one_smul]

private lemma freeSum_split_first {R : CommRingData} {α : Type} {n : Nat}
    (f : Fin (n + 1) → FreeMod R α) :
    freeSum f = FreeMod.add (f ⟨0, Nat.succ_pos n⟩)
      (freeSum (fun i : Fin n => f ⟨i.val + 1, by omega⟩)) := by
  induction n with
  | zero =>
    change FreeMod.add (FreeMod.zero R α) (f (Fin.last 0)) =
      FreeMod.add (f ⟨0, Nat.succ_pos 0⟩) (FreeMod.zero R α)
    rw [fm_zero_add, fm_add_zero]
    rfl
  | succ k ih =>
    change FreeMod.add (freeSum (fun i : Fin (k + 1) => f i.castSucc)) (f (Fin.last (k + 1))) =
      FreeMod.add (f ⟨0, Nat.succ_pos (k + 1)⟩)
        (FreeMod.add (freeSum (fun i : Fin k => f ⟨i.val + 1, by omega⟩))
          (f ⟨k + 1, by omega⟩))
    rw [ih (fun i : Fin (k + 1) => f i.castSucc), fm_add_assoc]
    rfl

private lemma freeSum_shift1 {R : CommRingData} {α : Type} {q : Nat} (hq : 0 < q)
    (f : Fin q → FreeMod R α) :
    freeSum (fun i : Fin q => f ⟨(i.val + 1) % q, Nat.mod_lt _ hq⟩) = freeSum f := by
  cases q with
  | zero => omega
  | succ m =>
    rw [freeSum_split_first f]
    change FreeMod.add
        (freeSum (fun i : Fin m => f ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ hq⟩))
        (f ⟨(m + 1) % (m + 1), Nat.mod_lt _ hq⟩) =
      FreeMod.add (f ⟨0, Nat.succ_pos m⟩)
        (freeSum (fun i : Fin m => f ⟨i.val + 1, by omega⟩))
    rw [fm_add_comm]
    congr 1
    · congr 1; apply Fin.ext; exact Nat.mod_self (m + 1)
    · apply freeSum_congr; intro i; congr 1; apply Fin.ext
      exact Nat.mod_eq_of_lt (by omega)

private lemma freeSum_shift {R : CommRingData} {α : Type} {q : Nat} (hq : 0 < q)
    (k : Nat) (f : Fin q → FreeMod R α) :
    freeSum (fun i : Fin q => f ⟨(i.val + k) % q, Nat.mod_lt _ hq⟩) = freeSum f := by
  induction k with
  | zero =>
    apply freeSum_congr; intro i; congr 1; apply Fin.ext
    simpa using Nat.mod_eq_of_lt i.isLt
  | succ m ih =>
    have h1 := freeSum_shift1 hq (fun i : Fin q => f ⟨(i.val + m) % q, Nat.mod_lt _ hq⟩)
    rw [ih] at h1
    rw [← h1]
    apply freeSum_congr; intro i; congr 1; apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m]

/-! ### Universal Extension `freeExtend` and Linear Functionals `freeEvalR`, `freeEvalAb` -/

private def freeExtendExpr {R : CommRingData} {α β : Type} (f : α → FreeMod R β) :
    FreeExpr R α → FreeMod R β
  | .zero => FreeMod.zero R β
  | .single r a => FreeMod.smul r (f a)
  | .add x y => FreeMod.add (freeExtendExpr f x) (freeExtendExpr f y)
  | .neg x => FreeMod.neg (freeExtendExpr f x)
  | .smul r x => FreeMod.smul r (freeExtendExpr f x)

private def freeExtend {R : CommRingData} {α β : Type} (f : α → FreeMod R β) :
    FreeMod R α → FreeMod R β :=
  Quot.lift (freeExtendExpr f) (by
    intro x y h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => simp only [freeExtendExpr, ih1, ih2]
    | neg_congr _ ih => simp only [freeExtendExpr, ih]
    | smul_congr _ _ ih => simp only [freeExtendExpr, ih]
    | add_assoc _ _ _ => exact fm_add_assoc _ _ _
    | zero_add _ => exact fm_zero_add _
    | add_zero _ => exact fm_add_zero _
    | add_left_neg _ => exact fm_add_left_neg _
    | add_comm _ _ => exact fm_add_comm _ _
    | smul_add _ _ _ => exact fm_smul_add _ _ _
    | add_smul _ _ _ => exact fm_add_smul _ _ _
    | mul_smul _ _ _ => exact (fm_smul_smul _ _ _).symm
    | one_smul _ => exact fm_one_smul _
    | smul_zero _ => exact fm_smul_zero _
    | smul_neg _ _ => exact fm_smul_neg _ _
    | single_zero _ => exact fm_zero_smul _
    | single_add _ _ _ => exact fm_add_smul _ _ _
    | smul_single _ _ _ => exact fm_smul_smul _ _ _)

private lemma freeExtend_add {R : CommRingData} {α β : Type} (f : α → FreeMod R β)
    (x y : FreeMod R α) :
    freeExtend f (FreeMod.add x y) = FreeMod.add (freeExtend f x) (freeExtend f y) := by
  refine @Quot.ind _ _ (fun a => freeExtend f (FreeMod.add a y) =
    FreeMod.add (freeExtend f a) (freeExtend f y)) (fun a => ?_) x
  refine @Quot.ind _ _ (fun b => freeExtend f (FreeMod.add (Quot.mk _ a) b) =
    FreeMod.add (freeExtend f (Quot.mk _ a)) (freeExtend f b)) (fun _ => rfl) y

private lemma freeExtend_smul {R : CommRingData} {α β : Type} (f : α → FreeMod R β)
    (r : R.carrier) (x : FreeMod R α) :
    freeExtend f (FreeMod.smul r x) = FreeMod.smul r (freeExtend f x) :=
  @Quot.ind _ _ (fun a => freeExtend f (FreeMod.smul r a) = FreeMod.smul r (freeExtend f a))
    (fun _ => rfl) x

private lemma freeExtend_sum {R : CommRingData} {α β : Type} {n : Nat}
    (f : α → FreeMod R β) (s : Fin n → FreeMod R α) :
    freeExtend f (freeSum s) = freeSum (fun i => freeExtend f (s i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change freeExtend f (FreeMod.add (freeSum (fun i : Fin k => s i.castSucc)) (s (Fin.last k))) =
      FreeMod.add (freeSum (fun i : Fin k => freeExtend f (s i.castSucc)))
        (freeExtend f (s (Fin.last k)))
    rw [freeExtend_add, ih]

private lemma freeExtend_linear_eq {R : CommRingData} {α β : Type}
    (F G : FreeMod R α → FreeMod R β)
    (hF0 : F (FreeMod.zero R α) = FreeMod.zero R β)
    (hG0 : G (FreeMod.zero R α) = FreeMod.zero R β)
    (hFadd : ∀ x y, F (FreeMod.add x y) = FreeMod.add (F x) (F y))
    (hGadd : ∀ x y, G (FreeMod.add x y) = FreeMod.add (G x) (G y))
    (hFneg : ∀ x, F (FreeMod.neg x) = FreeMod.neg (F x))
    (hGneg : ∀ x, G (FreeMod.neg x) = FreeMod.neg (G x))
    (hFsmul : ∀ r x, F (FreeMod.smul r x) = FreeMod.smul r (F x))
    (hGsmul : ∀ r x, G (FreeMod.smul r x) = FreeMod.smul r (G x))
    (hgen : ∀ a : α, F (FreeMod.single R.one a) = G (FreeMod.single R.one a))
    (x : FreeMod R α) : F x = G x := by
  refine @Quot.ind _ _ (fun t => F t = G t) (fun e => ?_) x
  induction e with
  | zero => exact hF0.trans hG0.symm
  | single r a =>
    have hs : Quot.mk (FreeRel R α) (FreeExpr.single r a) =
        FreeMod.smul r (FreeMod.single R.one a) := by
      rw [fm_smul_single, R.mul_one]; rfl
    rw [hs, hFsmul, hGsmul, hgen]
  | add u v ih1 ih2 =>
    let x1 : FreeMod R α := Quot.mk (FreeRel R α) u
    let x2 : FreeMod R α := Quot.mk (FreeRel R α) v
    change F (FreeMod.add x1 x2) = G (FreeMod.add x1 x2)
    rw [hFadd x1 x2, hGadd x1 x2, ih1, ih2]
  | neg u ih =>
    let x1 : FreeMod R α := Quot.mk (FreeRel R α) u
    change F (FreeMod.neg x1) = G (FreeMod.neg x1)
    rw [hFneg x1, hGneg x1, ih]
  | smul r u ih =>
    let x1 : FreeMod R α := Quot.mk (FreeRel R α) u
    change F (FreeMod.smul r x1) = G (FreeMod.smul r x1)
    rw [hFsmul r x1, hGsmul r x1, ih]

private def freeEvalExprR (R : CommRingData) {α : Type} (v : α → R.carrier) :
    FreeExpr R α → R.carrier
  | .zero => R.zero
  | .single r a => R.mul r (v a)
  | .add x y => R.add (freeEvalExprR R v x) (freeEvalExprR R v y)
  | .neg x => R.neg (freeEvalExprR R v x)
  | .smul r x => R.mul r (freeEvalExprR R v x)

private def freeEvalR (R : CommRingData) {α : Type} (v : α → R.carrier) :
    FreeMod R α → R.carrier :=
  Quot.lift (freeEvalExprR R v) (by
    intro x y h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => simp only [freeEvalExprR, ih1, ih2]
    | neg_congr _ ih => simp only [freeEvalExprR, ih]
    | smul_congr _ _ ih => simp only [freeEvalExprR, ih]
    | add_assoc _ _ _ => exact R.add_assoc _ _ _
    | zero_add _ => exact R.zero_add _
    | add_zero _ => exact ring_add_zero R _
    | add_left_neg _ => exact R.add_left_neg _
    | add_comm _ _ => exact R.add_comm _ _
    | smul_add _ _ _ => exact R.left_distrib _ _ _
    | add_smul _ _ _ => exact ring_right_distrib R _ _ _
    | mul_smul _ _ _ => exact R.mul_assoc _ _ _
    | one_smul _ => exact R.one_mul _
    | smul_zero r =>
      change R.mul r R.zero = R.zero
      rw [R.mul_comm, ring_zero_mul]
    | smul_neg r a =>
      change R.mul r (R.neg (freeEvalExprR R v a)) = R.neg (R.mul r (freeEvalExprR R v a))
      have h : R.add (R.mul r (R.neg (freeEvalExprR R v a))) (R.mul r (freeEvalExprR R v a)) = R.zero := by
        rw [← R.left_distrib, R.add_left_neg, R.mul_comm, ring_zero_mul]
      have h2 := congrArg (fun t => R.add t (R.neg (R.mul r (freeEvalExprR R v a)))) h
      rw [R.add_assoc, R.add_comm (R.mul r (freeEvalExprR R v a)), R.add_left_neg, ring_add_zero, R.zero_add] at h2
      exact h2
    | single_zero _ => exact ring_zero_mul R _
    | single_add _ _ _ => exact ring_right_distrib R _ _ _
    | smul_single _ _ _ => exact (R.mul_assoc _ _ _).symm)

private lemma freeEvalR_sub (R : CommRingData) {α : Type} (v : α → R.carrier)
    (x y : FreeMod R α) :
    freeEvalR R v (FreeMod.sub x y) = R.add (freeEvalR R v x) (R.neg (freeEvalR R v y)) := by
  refine @Quot.ind _ _ (fun a => freeEvalR R v (FreeMod.sub a y) =
    R.add (freeEvalR R v a) (R.neg (freeEvalR R v y))) (fun a => ?_) x
  refine @Quot.ind _ _ (fun b => freeEvalR R v (FreeMod.sub (Quot.mk _ a) b) =
    R.add (freeEvalR R v (Quot.mk _ a)) (R.neg (freeEvalR R v b))) (fun _ => rfl) y

/-! ### `Int`-scalar multiplication on an `AbGroupData` and `freeEvalAb` -/

private def natSmul (A : AbGroupData) : Nat → A.carrier → A.carrier
  | 0, _ => A.zero
  | n + 1, x => A.add (natSmul A n x) x

private lemma natSmul_zero (A : AbGroupData) (n : Nat) : natSmul A n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ k ih => change A.add (natSmul A k A.zero) A.zero = A.zero; rw [ih, A.zero_add]

private lemma natSmul_add_left (A : AbGroupData) (m n : Nat) (x : A.carrier) :
    natSmul A (m + n) x = A.add (natSmul A m x) (natSmul A n x) := by
  induction n with
  | zero => change natSmul A m x = A.add (natSmul A m x) A.zero; exact (ab_add_zero A _).symm
  | succ k ih =>
    change A.add (natSmul A (m + k) x) x = A.add (natSmul A m x) (A.add (natSmul A k x) x)
    rw [ih, A.add_assoc]

private lemma natSmul_add_right (A : AbGroupData) (n : Nat) (x y : A.carrier) :
    natSmul A n (A.add x y) = A.add (natSmul A n x) (natSmul A n y) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ k ih =>
    change A.add (natSmul A k (A.add x y)) (A.add x y) =
      A.add (A.add (natSmul A k x) x) (A.add (natSmul A k y) y)
    rw [ih, A.add_assoc, ← A.add_assoc (natSmul A k y) x y, A.add_comm (natSmul A k y) x,
      A.add_assoc x (natSmul A k y) y, ← A.add_assoc]

private lemma natSmul_neg (A : AbGroupData) (n : Nat) (x : A.carrier) :
    natSmul A n (A.neg x) = A.neg (natSmul A n x) := by
  induction n with
  | zero => exact (ab_neg_zero A).symm
  | succ k ih =>
    change A.add (natSmul A k (A.neg x)) (A.neg x) = A.neg (A.add (natSmul A k x) x)
    rw [ih, ab_neg_add]

private lemma natSmul_mul (A : AbGroupData) (m n : Nat) (x : A.carrier) :
    natSmul A (m * n) x = natSmul A m (natSmul A n x) := by
  induction m with
  | zero => simp [natSmul]
  | succ k ih =>
    rw [Nat.succ_mul, natSmul_add_left, ih]
    rfl

private def intSmul (A : AbGroupData) : Int → A.carrier → A.carrier
  | Int.ofNat n, x => natSmul A n x
  | Int.negSucc n, x => A.neg (natSmul A (n + 1) x)

private lemma intSmul_one (A : AbGroupData) (x : A.carrier) : intSmul A 1 x = x := by
  change A.add A.zero x = x
  exact A.zero_add x

private lemma intSmul_zero (A : AbGroupData) (x : A.carrier) : intSmul A 0 x = A.zero := rfl

private lemma intSmul_neg (A : AbGroupData) (k : Int) (x : A.carrier) :
    intSmul A (-k) x = A.neg (intSmul A k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (ab_neg_zero A).symm
    | succ m => rfl
  | negSucc n =>
    change natSmul A (n + 1) x = A.neg (A.neg (natSmul A (n + 1) x))
    exact (ab_neg_neg A _).symm

private lemma intSmul_add_right (A : AbGroupData) (k : Int) (x y : A.carrier) :
    intSmul A k (A.add x y) = A.add (intSmul A k x) (intSmul A k y) := by
  cases k with
  | ofNat n => exact natSmul_add_right A n x y
  | negSucc n =>
    change A.neg (natSmul A (n + 1) (A.add x y)) =
      A.add (A.neg (natSmul A (n + 1) x)) (A.neg (natSmul A (n + 1) y))
    rw [natSmul_add_right, ab_neg_add]

private lemma intSmul_subNat (A : AbGroupData) (m n : Nat) (x : A.carrier) :
    intSmul A (Int.ofNat m - Int.ofNat n) x = A.add (natSmul A m x) (A.neg (natSmul A n x)) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have hi : Int.ofNat m - Int.ofNat n = Int.ofNat (m - n) :=
      show (m : Int) - (n : Int) = ((m - n : Nat) : Int) by omega
    rw [hi]
    change natSmul A (m - n) x = A.add (natSmul A m x) (A.neg (natSmul A n x))
    have hm1 : natSmul A m x = natSmul A ((m - n) + n) x := congrArg (fun k => natSmul A k x) hm
    have hrhs : A.add (natSmul A m x) (A.neg (natSmul A n x)) = natSmul A (m - n) x := by
      rw [hm1, natSmul_add_left, A.add_assoc, ab_add_right_neg, ab_add_zero]
    exact hrhs.symm
  · have hn : n = (n - m) + m := by omega
    have hi : Int.ofNat m - Int.ofNat n = Int.negSucc (n - m - 1) :=
      show (m : Int) - (n : Int) = Int.negSucc (n - m - 1) by omega
    rw [hi]
    change A.neg (natSmul A (n - m - 1 + 1) x) = A.add (natSmul A m x) (A.neg (natSmul A n x))
    have hnm : n - m - 1 + 1 = n - m := by omega
    rw [hnm]
    have hn1 : natSmul A n x = natSmul A ((n - m) + m) x := congrArg (fun k => natSmul A k x) hn
    have hrhs : A.add (natSmul A m x) (A.neg (natSmul A n x)) = A.neg (natSmul A (n - m) x) := by
      rw [hn1, natSmul_add_left, ab_neg_add, A.add_comm (A.neg (natSmul A (n - m) x)),
        ← A.add_assoc, ab_add_right_neg, A.zero_add]
    exact hrhs.symm

private lemma intSmul_add_left (A : AbGroupData) (k l : Int) (x : A.carrier) :
    intSmul A (k + l) x = A.add (intSmul A k x) (intSmul A l x) := by
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n =>
      exact natSmul_add_left A m n x
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) :=
        show (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) by omega
      rw [h]
      exact intSmul_subNat A m (n + 1) x
  | negSucc m =>
    cases l with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) :=
        show Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int) by omega
      rw [h, A.add_comm]
      exact intSmul_subNat A n (m + 1) x
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change A.neg (natSmul A (m + n + 1 + 1) x) =
        A.add (A.neg (natSmul A (m + 1) x)) (A.neg (natSmul A (n + 1) x))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, natSmul_add_left, ab_neg_add]

private lemma intSmul_mul (A : AbGroupData) (k l : Int) (x : A.carrier) :
    intSmul A k (intSmul A l x) = intSmul A (k * l) x := by
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n =>
      exact (natSmul_mul A m n x).symm
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        change Int.ofNat m * -(Int.ofNat (n + 1)) = -(Int.ofNat (m * (n + 1)))
        rw [Int.mul_neg]; rfl
      rw [h, intSmul_neg]
      change natSmul A m (A.neg (natSmul A (n + 1) x)) = A.neg (natSmul A (m * (n + 1)) x)
      rw [natSmul_neg, natSmul_mul]
  | negSucc m =>
    cases l with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change -(Int.ofNat (m + 1)) * Int.ofNat n = -(Int.ofNat ((m + 1) * n))
        rw [Int.neg_mul]; rfl
      rw [h, intSmul_neg]
      change A.neg (natSmul A (m + 1) (natSmul A n x)) = A.neg (natSmul A ((m + 1) * n) x)
      rw [natSmul_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change -(Int.ofNat (m + 1)) * -(Int.ofNat (n + 1)) = Int.ofNat ((m + 1) * (n + 1))
        rw [Int.neg_mul_neg]; rfl
      rw [h]
      change A.neg (natSmul A (m + 1) (A.neg (natSmul A (n + 1) x))) =
        natSmul A ((m + 1) * (n + 1)) x
      rw [natSmul_neg, ab_neg_neg, natSmul_mul]

private def freeEvalExprAb (A : AbGroupData) {α : Type} (v : α → A.carrier) :
    FreeExpr intRing α → A.carrier
  | .zero => A.zero
  | .single r a => intSmul A r (v a)
  | .add x y => A.add (freeEvalExprAb A v x) (freeEvalExprAb A v y)
  | .neg x => A.neg (freeEvalExprAb A v x)
  | .smul r x => intSmul A r (freeEvalExprAb A v x)

private def freeEvalAb (A : AbGroupData) {α : Type} (v : α → A.carrier) :
    FreeMod intRing α → A.carrier :=
  Quot.lift (freeEvalExprAb A v) (by
    intro x y h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => simp only [freeEvalExprAb, ih1, ih2]
    | neg_congr _ ih => simp only [freeEvalExprAb, ih]
    | smul_congr _ _ ih => simp only [freeEvalExprAb, ih]
    | add_assoc _ _ _ => exact A.add_assoc _ _ _
    | zero_add _ => exact A.zero_add _
    | add_zero _ => exact ab_add_zero A _
    | add_left_neg _ => exact A.add_left_neg _
    | add_comm _ _ => exact A.add_comm _ _
    | smul_add _ _ _ => exact intSmul_add_right A _ _ _
    | add_smul _ _ _ => exact intSmul_add_left A _ _ _
    | mul_smul _ _ _ => exact (intSmul_mul A _ _ _).symm
    | one_smul _ => exact intSmul_one A _
    | smul_zero r =>
      cases r with
      | ofNat m => exact natSmul_zero A m
      | negSucc m =>
        change A.neg (natSmul A (m + 1) A.zero) = A.zero
        rw [natSmul_zero, ab_neg_zero]
    | smul_neg r a =>
      cases r with
      | ofNat m => exact natSmul_neg A m _
      | negSucc m =>
        change A.neg (natSmul A (m + 1) (A.neg (freeEvalExprAb A v a))) =
          A.neg (A.neg (natSmul A (m + 1) (freeEvalExprAb A v a)))
        rw [natSmul_neg]
    | single_zero _ => exact intSmul_zero A _
    | single_add _ _ _ => exact intSmul_add_left A _ _ _
    | smul_single _ _ _ => exact intSmul_mul A _ _ _)

private lemma freeEvalAb_add (A : AbGroupData) {α : Type} (v : α → A.carrier)
    (x y : FreeMod intRing α) :
    freeEvalAb A v (FreeMod.add x y) = A.add (freeEvalAb A v x) (freeEvalAb A v y) := by
  refine @Quot.ind _ _ (fun a => freeEvalAb A v (FreeMod.add a y) =
    A.add (freeEvalAb A v a) (freeEvalAb A v y)) (fun a => ?_) x
  refine @Quot.ind _ _ (fun b => freeEvalAb A v (FreeMod.add (Quot.mk _ a) b) =
    A.add (freeEvalAb A v (Quot.mk _ a)) (freeEvalAb A v b)) (fun _ => rfl) y

private lemma freeEvalAb_neg (A : AbGroupData) {α : Type} (v : α → A.carrier)
    (x : FreeMod intRing α) :
    freeEvalAb A v (FreeMod.neg x) = A.neg (freeEvalAb A v x) :=
  @Quot.ind _ _ (fun a => freeEvalAb A v (FreeMod.neg a) = A.neg (freeEvalAb A v a))
    (fun _ => rfl) x

private lemma freeEvalAb_sub (A : AbGroupData) {α : Type} (v : α → A.carrier)
    (x y : FreeMod intRing α) :
    freeEvalAb A v (FreeMod.sub x y) = A.add (freeEvalAb A v x) (A.neg (freeEvalAb A v y)) := by
  change freeEvalAb A v (FreeMod.add x (FreeMod.neg y)) = _
  rw [freeEvalAb_add, freeEvalAb_neg]

private lemma freeEvalAb_smul (A : AbGroupData) {α : Type} (v : α → A.carrier)
    (r : Int) (x : FreeMod intRing α) :
    freeEvalAb A v (FreeMod.smul r x) = intSmul A r (freeEvalAb A v x) :=
  @Quot.ind _ _ (fun a => freeEvalAb A v (FreeMod.smul r a) = intSmul A r (freeEvalAb A v a))
    (fun _ => rfl) x

/-! ## Section 3: Functoriality of Homology and Simplicial Isomorphism Invariance -/

private def idSSetMap (X : PointedSSet) : PointedSSetMap X X where
  map _ x := x
  map_face _ _ := rfl
  map_degen _ _ := rfl
  map_pt := rfl

private def compSSetMap {X Y Z : PointedSSet} (g : PointedSSetMap Y Z)
    (f : PointedSSetMap X Y) : PointedSSetMap X Z where
  map n x := g.map n (f.map n x)
  map_face i x := by rw [f.map_face, g.map_face]
  map_degen i x := by rw [f.map_degen, g.map_degen]
  map_pt := by rw [f.map_pt, g.map_pt]

private def ptSSetMap (X : PointedSSet) : PointedSSetMap ptSSet X where
  map n _ := X.ptAt n
  map_face := fun {n} i _ => by
    induction n with
    | zero =>
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      exact (X.face_degen_eq i ⟨0, Nat.succ_pos 0⟩ hi X.pt).symm
    | succ k ih =>
      by_cases h : i.val ≤ 1
      · have hi : i.val = 0 ∨ i.val = 1 := by omega
        exact (X.face_degen_eq i ⟨0, Nat.succ_pos (k + 1)⟩ hi (X.ptAt (k + 1))).symm
      · have hgt : (0 : Nat) + 1 < i.val := by omega
        change X.degen ⟨0, Nat.succ_pos k⟩ (X.ptAt k) =
          X.face i (X.degen ⟨0, Nat.succ_pos (k + 1)⟩ (X.ptAt (k + 1)))
        rw [X.face_degen_gt i ⟨0, Nat.succ_pos (k + 1)⟩ hgt (X.ptAt (k + 1))]
        exact congrArg (X.degen ⟨0, Nat.succ_pos k⟩) (ih ⟨i.val - 1, by omega⟩ ())
  map_degen := fun {n} i _ => by
    induction n with
    | zero =>
      have hi : i = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
      rw [hi]; rfl
    | succ k ih =>
      cases hi : i.val with
      | zero =>
        have h0 : i = ⟨0, Nat.succ_pos (k + 1)⟩ := Fin.ext hi
        rw [h0]; rfl
      | succ m =>
        have hle : (0 : Nat) ≤ m := Nat.zero_le m
        have heq : i = ⟨m + 1, by omega⟩ := Fin.ext hi
        rw [heq]
        change X.degen ⟨0, Nat.succ_pos (k + 1)⟩ (X.ptAt (k + 1)) =
          X.degen ⟨m + 1, by omega⟩ (X.degen ⟨0, Nat.succ_pos k⟩ (X.ptAt k))
        rw [← X.degen_degen ⟨0, Nat.succ_pos k⟩ ⟨m, by omega⟩ hle (X.ptAt k)]
        exact congrArg (X.degen ⟨0, Nat.succ_pos (k + 1)⟩) (ih ⟨m, by omega⟩ ())
  map_pt := rfl

private lemma comp_terminal_pt (X : PointedSSet) :
    compSSetMap (terminalMap X) (ptSSetMap X) = idSSetMap ptSSet := by
  cases X
  rfl

private lemma homologyMap_id (R : CommRingData) (X : PointedSSet) (n : Nat)
    (x : Homology R X n) : homologyMap R (idSSetMap X) n x = x := by
  refine @Quot.ind _ _ (fun a => homologyMap R (idSSetMap X) n a = a) (fun z => ?_) x
  change Quot.mk (Homologous R X n) ⟨FreeMod.map (fun t => t) z.1, _⟩ = Quot.mk (Homologous R X n) z
  congr 1
  apply Subtype.ext
  exact fm_map_id z.1

private lemma homologyMap_comp (R : CommRingData) {X Y Z : PointedSSet}
    (g : PointedSSetMap Y Z) (f : PointedSSetMap X Y) (n : Nat) (x : Homology R X n) :
    homologyMap R (compSSetMap g f) n x = homologyMap R g n (homologyMap R f n x) := by
  refine @Quot.ind _ _ (fun a => homologyMap R (compSSetMap g f) n a =
    homologyMap R g n (homologyMap R f n a)) (fun z => ?_) x
  change Quot.mk (Homologous R Z n) ⟨FreeMod.map (fun t => g.map n (f.map n t)) z.1, _⟩ =
    Quot.mk (Homologous R Z n) ⟨FreeMod.map (g.map n) (FreeMod.map (f.map n) z.1), _⟩
  congr 1
  apply Subtype.ext
  exact (fm_map_comp (g.map n) (f.map n) z.1).symm

private lemma homologyMap_eq_of_map_eq (R : CommRingData) {X Y : PointedSSet}
    {f g : PointedSSetMap X Y} (h : ∀ n x, f.map n x = g.map n x) (n : Nat)
    (x : Homology R X n) : homologyMap R f n x = homologyMap R g n x := by
  have hfg : f = g := by
    cases f; cases g; congr 1; funext m a; exact h m a
  rw [hfg]

private lemma homologyMap_bijective_of_iso (R : CommRingData) {X Y : PointedSSet}
    (e : PointedSSetIso X Y) (n : Nat) : IsBijective (homologyMap R e.toFun n) := by
  have hleft : ∀ x, homologyMap R e.invFun n (homologyMap R e.toFun n x) = x := by
    intro x
    rw [← homologyMap_comp]
    rw [homologyMap_eq_of_map_eq R (f := compSSetMap e.invFun e.toFun) (g := idSSetMap X)
      (fun m a => e.left_inv m a)]
    exact homologyMap_id R X n x
  have hright : ∀ y, homologyMap R e.toFun n (homologyMap R e.invFun n y) = y := by
    intro y
    rw [← homologyMap_comp]
    rw [homologyMap_eq_of_map_eq R (f := compSSetMap e.toFun e.invFun) (g := idSSetMap Y)
      (fun m a => e.right_inv m a)]
    exact homologyMap_id R Y n y
  exact ⟨fun x y hxy => by rw [← hleft x, ← hleft y, hxy], fun y => ⟨homologyMap R e.invFun n y, hright y⟩⟩

private lemma isBijective_comp {α β γ : Type} {g : β → γ} {f : α → β}
    (hg : IsBijective g) (hf : IsBijective f) : IsBijective (fun x => g (f x)) :=
  ⟨fun x y h => hf.1 x y (hg.1 _ _ h), fun z => by
    rcases hg.2 z with ⟨y, hy⟩
    rcases hf.2 y with ⟨x, hx⟩
    exact ⟨x, by dsimp only; rw [hx, hy]⟩⟩

private lemma isBijective_of_comp_right {α β γ : Type} {g : β → γ} {f : α → β}
    (hf : IsBijective f) (hgf : IsBijective (fun x => g (f x))) : IsBijective g :=
  ⟨fun y₁ y₂ hy => by
    rcases hf.2 y₁ with ⟨x₁, hx₁⟩
    rcases hf.2 y₂ with ⟨x₂, hx₂⟩
    rw [← hx₁, ← hx₂]
    exact congrArg f (hgf.1 x₁ x₂ (by dsimp only; rw [hx₁, hx₂, hy])),
   fun z => by
    rcases hgf.2 z with ⟨x, hx⟩
    exact ⟨f x, hx⟩⟩

private lemma isBijective_of_comp_left {α β γ : Type} {g : β → γ} {f : α → β}
    (hg : IsBijective g) (hgf : IsBijective (fun x => g (f x))) : IsBijective f :=
  ⟨fun x₁ x₂ hx => hgf.1 x₁ x₂ (congrArg g hx),
   fun y => by
    rcases hgf.2 (g y) with ⟨x, hx⟩
    exact ⟨x, hg.1 _ _ hx⟩⟩

private lemma isHREquiv_of_iso_terminal (R : CommRingData) {X Y : PointedSSet}
    (e : PointedSSetIso X Y) :
    IsHREquiv R (terminalMap X) ↔ IsHREquiv R (terminalMap Y) := by
  have hcomp : ∀ n x, homologyMap R (terminalMap X) n x =
      homologyMap R (terminalMap Y) n (homologyMap R e.toFun n x) := by
    intro n x
    rw [← homologyMap_comp]
    exact homologyMap_eq_of_map_eq R (fun _ _ => rfl) n x
  constructor
  · intro hX n
    have hgf : IsBijective (fun x => homologyMap R (terminalMap Y) n (homologyMap R e.toFun n x)) := by
      have heq : (fun x => homologyMap R (terminalMap Y) n (homologyMap R e.toFun n x)) =
          homologyMap R (terminalMap X) n := funext (fun x => (hcomp n x).symm)
      rw [heq]; exact hX n
    exact isBijective_of_comp_right (homologyMap_bijective_of_iso R e n) hgf
  · intro hY n
    have heq : homologyMap R (terminalMap X) n =
        (fun x => homologyMap R (terminalMap Y) n (homologyMap R e.toFun n x)) :=
      funext (hcomp n)
    rw [heq]
    exact isBijective_comp (hY n) (homologyMap_bijective_of_iso R e n)

private def loopIso {X Y : PointedSSet} (e : PointedSSetIso X Y) :
    PointedSSetIso (loopSpace X) (loopSpace Y) where
  toFun := loopMap e.toFun
  invFun := loopMap e.invFun
  left_inv n x := by apply Subtype.ext; exact e.left_inv (n + 1) x.1
  right_inv n y := by apply Subtype.ext; exact e.right_inv (n + 1) y.1

private def compIso {X Y Z : PointedSSet} (e2 : PointedSSetIso Y Z) (e1 : PointedSSetIso X Y) :
    PointedSSetIso X Z where
  toFun := compSSetMap e2.toFun e1.toFun
  invFun := compSSetMap e1.invFun e2.invFun
  left_inv n x := by change e1.invFun.map n (e2.invFun.map n (e2.toFun.map n (e1.toFun.map n x))) = x
                     rw [e2.left_inv, e1.left_inv]
  right_inv n z := by change e2.toFun.map n (e1.toFun.map n (e1.invFun.map n (e2.invFun.map n z))) = z
                      rw [e1.right_inv, e2.right_inv]

private def loopPtIso : PointedSSetIso (loopSpace ptSSet) ptSSet where
  toFun := terminalMap (loopSpace ptSSet)
  invFun := ptSSetMap (loopSpace ptSSet)
  left_inv _ x := by apply Subtype.ext; rfl
  right_inv _ _ := rfl

private lemma isHREquiv_loopMap_terminal_iff (R : CommRingData) (X : PointedSSet) :
    IsHREquiv R (loopMap (terminalMap X)) ↔ IsHREquiv R (terminalMap (loopSpace X)) := by
  have hcomp : ∀ n x, homologyMap R (terminalMap (loopSpace X)) n x =
      homologyMap R loopPtIso.toFun n (homologyMap R (loopMap (terminalMap X)) n x) := by
    intro n x
    rw [← homologyMap_comp]
    exact homologyMap_eq_of_map_eq R (fun _ _ => rfl) n x
  constructor
  · intro h n
    have heq : homologyMap R (terminalMap (loopSpace X)) n =
        (fun x => homologyMap R loopPtIso.toFun n (homologyMap R (loopMap (terminalMap X)) n x)) :=
      funext (hcomp n)
    rw [heq]
    exact isBijective_comp (homologyMap_bijective_of_iso R loopPtIso n) (h n)
  · intro h n
    have hgf : IsBijective (fun x => homologyMap R loopPtIso.toFun n
        (homologyMap R (loopMap (terminalMap X)) n x)) := by
      have heq : (fun x => homologyMap R loopPtIso.toFun n
          (homologyMap R (loopMap (terminalMap X)) n x)) =
          homologyMap R (terminalMap (loopSpace X)) n := funext (fun x => (hcomp n x).symm)
      rw [heq]; exact h n
    exact isBijective_of_comp_left (homologyMap_bijective_of_iso R loopPtIso n) hgf

private def loop2PtIso : PointedSSetIso (loopSpace2 ptSSet) ptSSet :=
  compIso loopPtIso (loopIso loopPtIso)

private lemma isHREquiv_loopMap2_terminal_iff (R : CommRingData) (X : PointedSSet) :
    IsHREquiv R (loopMap2 (terminalMap X)) ↔ IsHREquiv R (terminalMap (loopSpace2 X)) := by
  have hcomp : ∀ n x, homologyMap R (terminalMap (loopSpace2 X)) n x =
      homologyMap R loop2PtIso.toFun n (homologyMap R (loopMap2 (terminalMap X)) n x) := by
    intro n x
    rw [← homologyMap_comp]
    exact homologyMap_eq_of_map_eq R (fun _ _ => rfl) n x
  constructor
  · intro h n
    have heq : homologyMap R (terminalMap (loopSpace2 X)) n =
        (fun x => homologyMap R loop2PtIso.toFun n (homologyMap R (loopMap2 (terminalMap X)) n x)) :=
      funext (hcomp n)
    rw [heq]
    exact isBijective_comp (homologyMap_bijective_of_iso R loop2PtIso n) (h n)
  · intro h n
    have hgf : IsBijective (fun x => homologyMap R loop2PtIso.toFun n
        (homologyMap R (loopMap2 (terminalMap X)) n x)) := by
      have heq : (fun x => homologyMap R loop2PtIso.toFun n
          (homologyMap R (loopMap2 (terminalMap X)) n x)) =
          homologyMap R (terminalMap (loopSpace2 X)) n := funext (fun x => (hcomp n x).symm)
      rw [heq]; exact h n
    exact isBijective_of_comp_left (homologyMap_bijective_of_iso R loop2PtIso n) hgf

private lemma homologyMap_terminal_surjective (R : CommRingData) (X : PointedSSet) (n : Nat) :
    ∀ y : Homology R ptSSet n, ∃ x : Homology R X n, homologyMap R (terminalMap X) n x = y := by
  intro y
  refine ⟨homologyMap R (ptSSetMap X) n y, ?_⟩
  rw [← homologyMap_comp, comp_terminal_pt]
  exact homologyMap_id R ptSSet n y

/-! ## Section 4: Conjunct 1 — Strict Loop-Space Isomorphisms -/

private lemma K1_ptAt_val (A : AbGroupData) (n : Nat) (i j : Fin (n + 1)) :
    ((K1 A).ptAt n).val i j = A.zero := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih _ _

private lemma K2_ptAt_val (A : AbGroupData) (n : Nat) (i j k : Fin (n + 1)) :
    ((K2 A).ptAt n).val i j k = A.zero := by
  induction n with
  | zero => rfl
  | succ m ih => exact ih _ _ _

private lemma finDelta_succ_zero {n : Nat} (m : Fin (n + 2)) :
    finDelta ⟨m.val + 1, by omega⟩ ⟨0, Nat.succ_pos (n + 1)⟩ = ⟨0, Nat.succ_pos (n + 2)⟩ := by
  apply Fin.ext
  simp only [finDelta]
  split <;> dsimp only <;> omega

private lemma finDelta_succ_succ {n : Nat} (m : Fin (n + 2)) (u : Fin (n + 1)) :
    finDelta ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩ =
      ⟨(finDelta m u).val + 1, Nat.succ_lt_succ (finDelta m u).isLt⟩ := by
  apply Fin.ext
  simp only [finDelta]
  split <;> dsimp only
  all_goals split <;> dsimp only <;> omega

private lemma finSigma_succ_zero {n : Nat} (m : Fin (n + 1)) :
    finSigma ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨0, Nat.succ_pos (n + 2)⟩ =
      ⟨0, Nat.succ_pos (n + 1)⟩ := by
  apply Fin.ext
  simp only [finSigma, Nat.zero_le, ↓reduceDIte]

private lemma finSigma_succ_succ {n : Nat} (m : Fin (n + 1)) (u : Fin (n + 2)) :
    finSigma ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩ =
      ⟨(finSigma m u).val + 1, Nat.succ_lt_succ (finSigma m u).isLt⟩ := by
  apply Fin.ext
  simp only [finSigma]
  split <;> dsimp only
  all_goals split <;> dsimp only <;> omega

private lemma cocycle1_ext {A : AbGroupData} {n : Nat} {c₁ c₂ : Cocycle1 A n}
    (h : ∀ i j, c₁.val i j = c₂.val i j) : c₁ = c₂ := by
  cases c₁; cases c₂
  congr 1
  funext i j
  exact h i j

private lemma cocycle2_ext {A : AbGroupData} {n : Nat} {c₁ c₂ : Cocycle2 A n}
    (h : ∀ i j k, c₁.val i j k = c₂.val i j k) : c₁ = c₂ := by
  cases c₁; cases c₂
  congr 1
  funext i j k
  exact h i j k

private def isoLoopK2K1 (A : AbGroupData) : PointedSSetIso (loopSpace (K2 A)) (K1 A) where
  toFun :=
    { map := fun n c =>
        { val := fun i j => c.1.val ⟨0, Nat.succ_pos (n + 1)⟩
            ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
          diag := fun i => c.1.degen2 ⟨0, Nat.succ_pos (n + 1)⟩ ⟨i.val + 1, by omega⟩
          cocycle := fun i j k hij hjk => by
            have hcoc := c.1.cocycle ⟨0, Nat.succ_pos (n + 1)⟩
              ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
              (Nat.zero_le _) (show i.val + 1 ≤ j.val + 1 by omega)
              (show j.val + 1 ≤ k.val + 1 by omega)
            have hd0 : c.1.val ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ =
                A.zero := by
              have hval := congrArg (fun (x : Cocycle2 A n) => x.val i j k) c.2
              rw [K2_ptAt_val] at hval
              have hf : ∀ u : Fin (n + 1), finDelta ⟨0, Nat.succ_pos (n + 1)⟩ u =
                  ⟨u.val + 1, by omega⟩ := by
                intro u; apply Fin.ext; simp only [finDelta]
                split <;> dsimp only <;> omega
              change ((K2 A).face ⟨0, Nat.succ_pos (n + 1)⟩ c.1).val i j k = A.zero at hval
              dsimp only [K2] at hval
              rw [hf i, hf j, hf k] at hval
              exact hval
            rw [hd0, A.zero_add, A.add_comm] at hcoc
            exact hcoc.symm
          nonmono := fun i j hji =>
            c.1.nonmono ⟨0, Nat.succ_pos (n + 1)⟩ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
              (Or.inr (by dsimp only; omega)) }
      map_face := fun {n} m c => by
        cases c with
        | mk c1 c2 =>
          congr 1; funext i j
          dsimp only [loopSpace, K2, K1]
          rw [finDelta_succ_zero m, finDelta_succ_succ m i, finDelta_succ_succ m j]
      map_degen := fun {n} m c => by
        cases c with
        | mk c1 c2 =>
          congr 1; funext i j
          dsimp only [loopSpace, K2, K1]
          rw [finSigma_succ_zero m, finSigma_succ_succ m i, finSigma_succ_succ m j]
      map_pt := by
        apply cocycle1_ext; intro i j
        exact K2_ptAt_val A 1 ⟨0, Nat.succ_pos 1⟩ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ }
  invFun :=
    { map := fun n b =>
        ⟨{ val := fun i j k =>
             if hi : i.val = 0 then
               if hj : 0 < j.val then
                 if hk : 0 < k.val then
                   b.val ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
                 else A.zero
               else A.zero
             else A.zero
           degen1 := fun i j => by
             split
             · next hi =>
               split
               · next hj => omega
               · rfl
             · rfl
           degen2 := fun i j => by
             split
             · next hi =>
               split
               · next hj => exact b.diag _
               · rfl
             · rfl
           cocycle := fun i j k l hij hjk hkl => by
             by_cases hi : i.val = 0
             · by_cases hj : 0 < j.val
               · have hk : 0 < k.val := by omega
                 have hl : 0 < l.val := by omega
                 have hj0 : j.val ≠ 0 := by omega
                 simp only [hi, hj, hk, hl, hj0, ↓reduceDIte]
                 rw [A.zero_add, A.add_comm]
                 exact (b.cocycle ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩
                   (show j.val - 1 ≤ k.val - 1 by omega)
                   (show k.val - 1 ≤ l.val - 1 by omega)).symm
               · have hj0 : j.val = 0 := by omega
                 simp only [hi, hj0, Nat.lt_irrefl, ↓reduceDIte]
             · have hj0 : j.val ≠ 0 := by omega
               simp only [hi, hj0, ↓reduceDIte]
           nonmono := fun i j k h => by
             by_cases hi : i.val = 0
             · by_cases hj : 0 < j.val
               · by_cases hk : 0 < k.val
                 · simp only [hi, hj, hk, ↓reduceDIte]
                   apply b.nonmono
                   rcases h with h1 | h2 <;> dsimp only <;> omega
                 · simp only [hi, hj, hk, ↓reduceDIte]
               · simp only [hi, hj, ↓reduceDIte]
             · simp only [hi, ↓reduceDIte] },
         by
          apply cocycle2_ext; intro u v w
          rw [K2_ptAt_val]
          dsimp only [K2]
          have hne : (finDelta ⟨0, Nat.succ_pos (n + 1)⟩ u).val ≠ 0 := by
            simp only [finDelta]; split <;> dsimp only <;> omega
          simp only [hne, ↓reduceDIte]⟩
      map_face := fun {n} m b => by
        apply Subtype.ext
        apply cocycle2_ext; intro i j k
        dsimp only [loopSpace, K2, K1]
        have hdm0 : ∀ x : Fin (n + 2), (finDelta ⟨m.val + 1, by omega⟩ x).val = 0 ↔ x.val = 0 := by
          intro x; simp only [finDelta]; split <;> dsimp only <;> omega
        by_cases hi : i.val = 0
        · have hi' : (finDelta ⟨m.val + 1, by omega⟩ i).val = 0 := (hdm0 i).mpr hi
          by_cases hj : 0 < j.val
          · have hj' : 0 < (finDelta ⟨m.val + 1, by omega⟩ j).val := by
              have hne : (finDelta ⟨m.val + 1, by omega⟩ j).val ≠ 0 := fun e => by
                have := (hdm0 j).mp e; omega
              omega
            by_cases hk : 0 < k.val
            · have hk' : 0 < (finDelta ⟨m.val + 1, by omega⟩ k).val := by
                have hne : (finDelta ⟨m.val + 1, by omega⟩ k).val ≠ 0 := fun e => by
                  have := (hdm0 k).mp e; omega
                omega
              simp only [hi, hi', hj, hj', hk, hk', ↓reduceDIte]
              congr 1
              · apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;>
                (split <;> dsimp only <;> omega)
              · apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;>
                (split <;> dsimp only <;> omega)
            · have hk' : ¬ 0 < (finDelta ⟨m.val + 1, by omega⟩ k).val := by
                have hk0 : k.val = 0 := by omega
                have := (hdm0 k).mpr hk0; omega
              simp only [hi, hi', hj, hj', hk, hk', ↓reduceDIte]
          · have hj' : ¬ 0 < (finDelta ⟨m.val + 1, by omega⟩ j).val := by
              have hj0 : j.val = 0 := by omega
              have := (hdm0 j).mpr hj0; omega
            simp only [hi, hi', hj, hj', ↓reduceDIte]
        · have hi' : (finDelta ⟨m.val + 1, by omega⟩ i).val ≠ 0 := fun e => hi ((hdm0 i).mp e)
          simp only [hi, hi', ↓reduceDIte]
      map_degen := fun {n} m b => by
        apply Subtype.ext
        apply cocycle2_ext; intro i j k
        dsimp only [loopSpace, K2, K1]
        have hsm0 : ∀ x : Fin (n + 3), (finSigma ⟨m.val + 1, by omega⟩ x).val = 0 ↔ x.val = 0 := by
          intro x; simp only [finSigma]; split <;> dsimp only <;> omega
        by_cases hi : i.val = 0
        · have hi' : (finSigma ⟨m.val + 1, by omega⟩ i).val = 0 := (hsm0 i).mpr hi
          by_cases hj : 0 < j.val
          · have hj' : 0 < (finSigma ⟨m.val + 1, by omega⟩ j).val := by
              have hne : (finSigma ⟨m.val + 1, by omega⟩ j).val ≠ 0 := fun e => by
                have := (hsm0 j).mp e; omega
              omega
            by_cases hk : 0 < k.val
            · have hk' : 0 < (finSigma ⟨m.val + 1, by omega⟩ k).val := by
                have hne : (finSigma ⟨m.val + 1, by omega⟩ k).val ≠ 0 := fun e => by
                  have := (hsm0 k).mp e; omega
                omega
              simp only [hi, hi', hj, hj', hk, hk', ↓reduceDIte]
              congr 1
              · apply Fin.ext; simp only [finSigma]; split <;> dsimp only <;>
                (split <;> dsimp only <;> omega)
              · apply Fin.ext; simp only [finSigma]; split <;> dsimp only <;>
                (split <;> dsimp only <;> omega)
            · have hk' : ¬ 0 < (finSigma ⟨m.val + 1, by omega⟩ k).val := by
                have hk0 : k.val = 0 := by omega
                have := (hsm0 k).mpr hk0; omega
              simp only [hi, hi', hj, hj', hk, hk', ↓reduceDIte]
          · have hj' : ¬ 0 < (finSigma ⟨m.val + 1, by omega⟩ j).val := by
              have hj0 : j.val = 0 := by omega
              have := (hsm0 j).mpr hj0; omega
            simp only [hi, hi', hj, hj', ↓reduceDIte]
        · have hi' : (finSigma ⟨m.val + 1, by omega⟩ i).val ≠ 0 := fun e => hi ((hsm0 i).mp e)
          simp only [hi, hi', ↓reduceDIte]
      map_pt := by
        apply Subtype.ext
        apply cocycle2_ext; intro i j k
        dsimp only [loopSpace]
        rw [K2_ptAt_val]
        by_cases hi : i.val = 0
        · by_cases hj : 0 < j.val
          · by_cases hk : 0 < k.val
            · simp only [hi, hj, hk, ↓reduceDIte]; rfl
            · simp only [hi, hj, hk, ↓reduceDIte]
          · simp only [hi, hj, ↓reduceDIte]
        · simp only [hi, ↓reduceDIte] }
  left_inv n c := by
    apply Subtype.ext
    apply cocycle2_ext; intro i j k
    dsimp only
    by_cases hi : i.val = 0
    · by_cases hj : 0 < j.val
      · by_cases hk : 0 < k.val
        · simp only [hi, hj, hk, ↓reduceDIte]
          let f := c.1.val
          have h1 : (⟨0, Nat.succ_pos (n + 1)⟩ : Fin (n + 2)) = i := Fin.ext hi.symm
          have h2 : (⟨j.val - 1 + 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by dsimp only; omega)
          have h3 : (⟨k.val - 1 + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext (by dsimp only; omega)
          change f ⟨0, Nat.succ_pos (n + 1)⟩ ⟨j.val - 1 + 1, by omega⟩ ⟨k.val - 1 + 1, by omega⟩ = f i j k
          rw [h1, h2, h3]
        · simp only [hi, hj, hk, ↓reduceDIte]
          exact (c.1.nonmono i j k (Or.inr (by omega))).symm
      · simp only [hi, hj, ↓reduceDIte]
        have hij : j = i := Fin.ext (by omega)
        rw [hij]; exact (c.1.degen1 i k).symm
    · simp only [hi, ↓reduceDIte]
      by_cases hnm : j.val < i.val ∨ k.val < j.val
      · exact (c.1.nonmono i j k hnm).symm
      · have hj : 0 < j.val := by omega
        have hk : 0 < k.val := by omega
        have hval := congrArg (fun (x : Cocycle2 A n) => x.val ⟨i.val - 1, by omega⟩
          ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩) c.2
        rw [K2_ptAt_val] at hval
        change ((K2 A).face ⟨0, Nat.succ_pos (n + 1)⟩ c.1).val _ _ _ = A.zero at hval
        dsimp only [K2] at hval
        have hf : ∀ (u : Fin (n + 2)), 0 < u.val →
            finDelta ⟨0, Nat.succ_pos (n + 1)⟩ ⟨u.val - 1, by omega⟩ = u := by
          intro u hu; apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;> omega
        rw [hf i (by omega), hf j hj, hf k hk] at hval
        exact hval.symm
  right_inv n b := by
    apply cocycle1_ext; intro i j
    dsimp only
    have h1 : 0 < i.val + 1 := Nat.succ_pos i.val
    have h2 : 0 < j.val + 1 := Nat.succ_pos j.val
    simp only [h1, h2, ↓reduceDIte]
    exact congrArg₂ b.val (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

private def isoLoopK1K0 (A : AbGroupData) : PointedSSetIso (loopSpace (K1 A)) (K0 A) where
  toFun :=
    { map := fun n c => c.1.val ⟨0, Nat.succ_pos (n + 1)⟩ ⟨1, by omega⟩
      map_face := fun {n} m c => by
        dsimp only [loopSpace, K1, K0]
        rw [finDelta_succ_zero m]
        have h1 : (finDelta ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩).val =
            (finDelta m ⟨0, Nat.succ_pos n⟩).val + 1 :=
          congrArg Fin.val (finDelta_succ_succ m ⟨0, Nat.succ_pos n⟩)
        have hpos : 0 < (finDelta ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩).val := by omega
        have hcoc := c.1.cocycle ⟨0, Nat.succ_pos (n + 2)⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos (n + 1))⟩
          (finDelta ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩)
          (Nat.zero_le _) (by dsimp only; omega)
        have hd0 : c.1.val ⟨1, Nat.succ_lt_succ (Nat.succ_pos (n + 1))⟩
            (finDelta ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩) = A.zero := by
          have hval := congrArg (fun (x : Cocycle1 A (n + 1)) =>
            x.val ⟨0, Nat.succ_pos (n + 1)⟩ ⟨(finDelta m ⟨0, Nat.succ_pos n⟩).val, (finDelta m ⟨0, Nat.succ_pos n⟩).isLt⟩) c.2
          rw [K1_ptAt_val] at hval
          change ((K1 A).face ⟨0, Nat.succ_pos (n + 2)⟩ c.1).val _ _ = A.zero at hval
          dsimp only [K1] at hval
          have hf0 : finDelta ⟨0, Nat.succ_pos (n + 2)⟩ ⟨0, Nat.succ_pos (n + 1)⟩ =
              ⟨1, Nat.succ_lt_succ (Nat.succ_pos (n + 1))⟩ := by
            apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;> omega
          have hf1 : finDelta ⟨0, Nat.succ_pos (n + 2)⟩
              ⟨(finDelta m ⟨0, Nat.succ_pos n⟩).val, (finDelta m ⟨0, Nat.succ_pos n⟩).isLt⟩ =
              finDelta ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ ⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩ := by
            apply Fin.ext
            rw [h1]
            simp only [finDelta, Nat.not_lt_zero, ↓reduceIte]
          rw [hf0, hf1] at hval
          exact hval
        rw [hd0, ab_add_zero] at hcoc
        exact hcoc.symm
      map_degen := fun {n} m c => by
        dsimp only [loopSpace, K1, K0]
        rw [finSigma_succ_zero m]
        have h1 : finSigma ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩
            ⟨1, Nat.succ_lt_succ (Nat.succ_pos (n + 1))⟩ =
            ⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩ := by
          apply Fin.ext; simp only [finSigma]; split <;> dsimp only <;> omega
        rw [h1]
      map_pt := K1_ptAt_val A 1 _ _ }
  invFun :=
    { map := fun n a =>
        ⟨{ val := fun i j => if i.val = 0 ∧ 0 < j.val then a else A.zero
           diag := fun i => if_neg (by omega)
           cocycle := fun i j k hij hjk => by
             by_cases hi : i.val = 0
             · by_cases hj : 0 < j.val
               · have hk : 0 < k.val := by omega
                 have hj0 : j.val ≠ 0 := by omega
                 simp only [hi, hj, hk, hj0, and_self, false_and, ↓reduceIte]
                 exact ab_add_zero A a
               · have hj0 : j.val = 0 := by omega
                 by_cases hk : 0 < k.val
                 · simp only [hi, hj0, hk, Nat.lt_irrefl, and_self, and_false, ↓reduceIte]
                   exact A.zero_add a
                 · simp only [hi, hj0, hk, Nat.lt_irrefl, and_false, ↓reduceIte]
                   exact A.zero_add A.zero
             · have hj0 : j.val ≠ 0 := by omega
               simp only [hi, hj0, false_and, ↓reduceIte]
               exact A.zero_add A.zero
           nonmono := fun i j hji => by
             have hi : i.val ≠ 0 := by omega
             simp only [hi, false_and, ↓reduceIte] },
         by
          apply cocycle1_ext; intro u v
          rw [K1_ptAt_val]
          dsimp only [K1]
          have hne : (finDelta ⟨0, Nat.succ_pos (n + 1)⟩ u).val ≠ 0 := by
            simp only [finDelta]; split <;> dsimp only <;> omega
          simp only [hne, false_and, ↓reduceIte]⟩
      map_face := fun {n} m a => by
        apply Subtype.ext
        apply cocycle1_ext; intro i j
        dsimp only [loopSpace, K1, K0]
        have hdm0 : ∀ x : Fin (n + 2), (finDelta ⟨m.val + 1, by omega⟩ x).val = 0 ↔ x.val = 0 := by
          intro x; simp only [finDelta]; split <;> dsimp only <;> omega
        by_cases h : i.val = 0 ∧ 0 < j.val
        · have h' : (finDelta ⟨m.val + 1, by omega⟩ i).val = 0 ∧
              0 < (finDelta ⟨m.val + 1, by omega⟩ j).val := by
            constructor
            · exact (hdm0 i).mpr h.1
            · have hne : (finDelta ⟨m.val + 1, by omega⟩ j).val ≠ 0 := fun e => by
                have := (hdm0 j).mp e; omega
              omega
          simp only [h, h']
        · have h' : ¬ ((finDelta ⟨m.val + 1, by omega⟩ i).val = 0 ∧
              0 < (finDelta ⟨m.val + 1, by omega⟩ j).val) := fun ⟨e1, e2⟩ => by
            have hi0 := (hdm0 i).mp e1
            have hj0 : 0 < j.val := by
              by_cases hj : j.val = 0
              · have := (hdm0 j).mpr hj; omega
              · omega
            exact h ⟨hi0, hj0⟩
          simp only [h, h', ↓reduceIte]
      map_degen := fun {n} m a => by
        apply Subtype.ext
        apply cocycle1_ext; intro i j
        dsimp only [loopSpace, K1, K0]
        have hsm0 : ∀ x : Fin (n + 3), (finSigma ⟨m.val + 1, by omega⟩ x).val = 0 ↔ x.val = 0 := by
          intro x; simp only [finSigma]; split <;> dsimp only <;> omega
        by_cases h : i.val = 0 ∧ 0 < j.val
        · have h' : (finSigma ⟨m.val + 1, by omega⟩ i).val = 0 ∧
              0 < (finSigma ⟨m.val + 1, by omega⟩ j).val := by
            constructor
            · exact (hsm0 i).mpr h.1
            · have hne : (finSigma ⟨m.val + 1, by omega⟩ j).val ≠ 0 := fun e => by
                have := (hsm0 j).mp e; omega
              omega
          simp only [h, h']
        · have h' : ¬ ((finSigma ⟨m.val + 1, by omega⟩ i).val = 0 ∧
              0 < (finSigma ⟨m.val + 1, by omega⟩ j).val) := fun ⟨e1, e2⟩ => by
            have hi0 := (hsm0 i).mp e1
            have hj0 : 0 < j.val := by
              by_cases hj : j.val = 0
              · have := (hsm0 j).mpr hj; omega
              · omega
            exact h ⟨hi0, hj0⟩
          simp only [h, h', ↓reduceIte]
      map_pt := by
        apply Subtype.ext
        apply cocycle1_ext; intro i j
        dsimp only [loopSpace]
        rw [K1_ptAt_val]
        dsimp only [K0]
        split <;> rfl }
  left_inv n c := by
    apply Subtype.ext
    apply cocycle1_ext; intro i j
    dsimp only
    cases hc : c.1 with
    | mk cv cd cc cn =>
      dsimp only
      by_cases h : i.val = 0 ∧ 0 < j.val
      · simp only [h]
        have hi0 : i = ⟨0, Nat.succ_pos (n + 1)⟩ := Fin.ext h.1
        rw [hi0]
        have hcoc := cc ⟨0, Nat.succ_pos (n + 1)⟩ ⟨1, by omega⟩ j (Nat.zero_le _) (show 1 ≤ j.val by omega)
        have hd0 : cv ⟨1, by omega⟩ j = A.zero := by
          have hval := congrArg (fun (x : Cocycle1 A n) =>
            x.val ⟨0, Nat.succ_pos n⟩ ⟨j.val - 1, by omega⟩) c.2
          rw [K1_ptAt_val] at hval
          change ((K1 A).face ⟨0, Nat.succ_pos (n + 1)⟩ c.1).val _ _ = A.zero at hval
          rw [hc] at hval
          dsimp only [K1] at hval
          have hf0 : finDelta ⟨0, Nat.succ_pos (n + 1)⟩ ⟨0, Nat.succ_pos n⟩ = ⟨1, by omega⟩ := by
            apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;> omega
          have hf1 : finDelta ⟨0, Nat.succ_pos (n + 1)⟩ ⟨j.val - 1, by omega⟩ = j := by
            apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;> omega
          rw [hf0, hf1] at hval
          exact hval
        rw [hd0, ab_add_zero] at hcoc
        exact hcoc
      · simp only [h, ↓reduceIte]
        by_cases hji : j.val < i.val
        · exact (cn i j hji).symm
        · by_cases hi0 : i.val = 0
          · have hij : j = i := Fin.ext (by omega)
            rw [hij]; exact (cd i).symm
          · have hj0 : 0 < j.val := by omega
            have hval := congrArg (fun (x : Cocycle1 A n) =>
              x.val ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩) c.2
            rw [K1_ptAt_val] at hval
            change ((K1 A).face ⟨0, Nat.succ_pos (n + 1)⟩ c.1).val _ _ = A.zero at hval
            rw [hc] at hval
            dsimp only [K1] at hval
            have hf : ∀ (u : Fin (n + 2)), 0 < u.val →
                finDelta ⟨0, Nat.succ_pos (n + 1)⟩ ⟨u.val - 1, by omega⟩ = u := by
              intro u hu; apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;> omega
            rw [hf i (by omega), hf j hj0] at hval
            exact hval.symm
  right_inv _ _ := rfl

private def isoLoop2K2K0 (A : AbGroupData) : PointedSSetIso (loopSpace2 (K2 A)) (K0 A) :=
  compIso (isoLoopK1K0 A) (loopIso (isoLoopK2K1 A))

private lemma part1_main :
    ∀ A : AbGroupData,
      Nonempty (PointedSSetIso (loopSpace (K2 A)) (K1 A)) ∧
      Nonempty (PointedSSetIso (loopSpace2 (K2 A)) (K0 A)) :=
  fun A => ⟨⟨isoLoopK2K1 A⟩, ⟨isoLoop2K2K0 A⟩⟩

/-! ## Section 5: Conjunct 2 — Contracting Homotopy on K(Z/qZ, 1) and H_0 Obstruction on K(Z/qZ, 0) -/

private lemma bdry0_const_zero (R : CommRingData) (X : PointedSSet)
    (hface : ∀ x : X.obj 1, X.face ⟨0, by omega⟩ x = X.face ⟨1, by omega⟩ x)
    (b : Chain R X 1) : bdry R X 0 b = FreeMod.zero R (X.obj 0) := by
  change FreeMod.add (FreeMod.add (FreeMod.zero R (X.obj 0))
      (FreeMod.smul (altSign R 0) (FreeMod.map (X.face ⟨0, by omega⟩) b)))
    (FreeMod.smul (altSign R 1) (FreeMod.map (X.face ⟨1, by omega⟩) b)) = FreeMod.zero R (X.obj 0)
  have hf : FreeMod.map (X.face ⟨1, by omega⟩) b = FreeMod.map (X.face ⟨0, by omega⟩) b := by
    have heq : X.face ⟨1, by omega⟩ = X.face ⟨0, by omega⟩ := funext (fun x => (hface x).symm)
    rw [heq]
  rw [fm_zero_add, hf]
  have hs0 : altSign R 0 = R.one := rfl
  have hs1 : altSign R 1 = R.neg R.one := rfl
  rw [hs0, hs1, fm_one_smul, fm_neg_smul, fm_one_smul, fm_add_right_neg]

private lemma K1_obj0_subsingleton (A : AbGroupData) (x y : (K1 A).obj 0) : x = y := by
  cases x with | mk xv xd xc xn =>
  cases y with | mk yv yd yc yn =>
  congr 1; funext i j
  have hi : i = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
  have hj : j = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
  rw [hi, hj, xd, yd]

private lemma homologyMap_K1_terminal_zero_bij (R : CommRingData) (A : AbGroupData) :
    IsBijective (homologyMap R (terminalMap (K1 A)) 0) := by
  refine ⟨?_, homologyMap_terminal_surjective R (K1 A) 0⟩
  intro x y hxy
  refine @Quot.ind _ _ (fun a => ∀ b, homologyMap R (terminalMap (K1 A)) 0 a =
    homologyMap R (terminalMap (K1 A)) 0 b → a = b) (fun z₁ => ?_) x y hxy
  intro b hb
  refine @Quot.ind _ _ (fun b' => homologyMap R (terminalMap (K1 A)) 0 (Quot.mk _ z₁) =
    homologyMap R (terminalMap (K1 A)) 0 b' → Quot.mk _ z₁ = b') (fun z₂ h12 => ?_) b hb
  -- Extract chain-level equality in `ptSSet` using `Quot.lift` with `bdry 0 = 0`
  let proj : Homology R ptSSet 0 → Chain R ptSSet 0 :=
    Quot.lift (fun z => z.1) (by
      intro w₁ w₂ ⟨c, hc⟩
      have h0 : bdry R ptSSet 0 c = FreeMod.zero R Unit :=
        bdry0_const_zero R ptSSet (fun _ => rfl) c
      rw [h0] at hc
      have hadd := congrArg (fun t => FreeMod.add t w₂.1) hc
      let x1 : FreeMod R Unit := w₁.1
      let x2 : FreeMod R Unit := w₂.1
      change FreeMod.add (FreeMod.add x1 (FreeMod.neg x2)) x2 =
        FreeMod.add (FreeMod.zero R Unit) x2 at hadd
      rw [fm_add_assoc, fm_add_left_neg, fm_add_zero, fm_zero_add] at hadd
      exact hadd)
  have heq : chainMap R (terminalMap (K1 A)) 0 z₁.1 = chainMap R (terminalMap (K1 A)) 0 z₂.1 :=
    congrArg proj h12
  have hinv : ∀ t : Chain R (K1 A) 0,
      FreeMod.map (fun _ : Unit => (K1 A).pt) (chainMap R (terminalMap (K1 A)) 0 t) = t := by
    intro t
    let t' : FreeMod R ((K1 A).obj 0) := t
    change FreeMod.map (fun _ : Unit => (K1 A).pt) (FreeMod.map (fun _ => ()) t') = t'
    rw [fm_map_comp]
    have hconst : (fun _ : (K1 A).obj 0 => (K1 A).pt) = (fun a => a) :=
      funext (fun a => K1_obj0_subsingleton A _ a)
    rw [hconst, fm_map_id]
  have hz : z₁.1 = z₂.1 := by
    rw [← hinv z₁.1, ← hinv z₂.1, heq]
  have hzeq : z₁ = z₂ := Subtype.ext hz
  rw [hzeq]

/-- Prepend a group element `g : A` to a 1-cocycle `c : Cocycle1 A n` to form a 1-cocycle
in `Cocycle1 A (n + 1)` (the cone/bar-resolution shift operator). -/
private def prependCocycle {A : AbGroupData} {n : Nat} (g : A.carrier) (c : Cocycle1 A n) :
    Cocycle1 A (n + 1) where
  val i j :=
    if hi : i.val = 0 then
      if hj : 0 < j.val then A.add g (c.val ⟨0, Nat.succ_pos n⟩ ⟨j.val - 1, by omega⟩)
      else A.zero
    else
      if hj : 0 < j.val then c.val ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
      else A.zero
  diag i := by
    by_cases hi : i.val = 0
    · simp only [hi, Nat.lt_irrefl, ↓reduceDIte]
    · have hj : 0 < i.val := by omega
      simp only [hi, hj, ↓reduceDIte]
      exact c.diag _
  cocycle i j k hij hjk := by
    by_cases hi : i.val = 0
    · by_cases hj : 0 < j.val
      · have hk : 0 < k.val := by omega
        have hj0 : j.val ≠ 0 := by omega
        simp only [hi, hj, hk, hj0, ↓reduceDIte]
        rw [A.add_assoc]
        congr 1
        exact c.cocycle ⟨0, Nat.succ_pos n⟩ ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
          (Nat.zero_le _) (show j.val - 1 ≤ k.val - 1 by omega)
      · have hj0 : j.val = 0 := by omega
        by_cases hk : 0 < k.val
        · simp only [hi, hj0, hk, Nat.lt_irrefl, ↓reduceDIte]
          exact A.zero_add _
        · simp only [hi, hj0, hk, Nat.lt_irrefl, ↓reduceDIte]
          exact A.zero_add A.zero
    · have hj : 0 < j.val := by omega
      have hk : 0 < k.val := by omega
      have hj0 : j.val ≠ 0 := by omega
      simp only [hi, hj, hk, hj0, ↓reduceDIte]
      exact c.cocycle ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
        (show i.val - 1 ≤ j.val - 1 by omega) (show j.val - 1 ≤ k.val - 1 by omega)
  nonmono i j hji := by
    have hi : i.val ≠ 0 := by omega
    by_cases hj : 0 < j.val
    · simp only [hi, hj, ↓reduceDIte]
      exact c.nonmono _ _ (by dsimp only; omega)
    · simp only [hi, hj, ↓reduceDIte]

private lemma face0_prependCocycle {A : AbGroupData} {n : Nat} (g : A.carrier)
    (c : Cocycle1 A n) :
    (K1 A).face ⟨0, Nat.succ_pos (n + 1)⟩ (prependCocycle g c) = c := by
  apply cocycle1_ext; intro i j
  dsimp only [K1, prependCocycle]
  have hf : ∀ u : Fin (n + 1), finDelta ⟨0, Nat.succ_pos (n + 1)⟩ u = ⟨u.val + 1, by omega⟩ := by
    intro u; apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;> omega
  rw [hf i, hf j]
  have hi : i.val + 1 ≠ 0 := Nat.succ_ne_zero i.val
  have hj : 0 < j.val + 1 := Nat.succ_pos j.val
  simp only [hi, hj, ↓reduceDIte]
  exact congrArg₂ c.val (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

private lemma face1_prependCocycle {A : AbGroupData} {k : Nat} (g : A.carrier)
    (c : Cocycle1 A (k + 1)) :
    (K1 A).face ⟨1, by omega⟩ (prependCocycle g c) =
      prependCocycle (A.add g (c.val ⟨0, Nat.succ_pos (k + 1)⟩ ⟨1, by omega⟩))
        ((K1 A).face ⟨0, Nat.succ_pos (k + 1)⟩ c) := by
  apply cocycle1_ext; intro i j
  dsimp only [K1, prependCocycle]
  have hf1_0 : finDelta ⟨1, by omega⟩ ⟨0, Nat.succ_pos (k + 1)⟩ = ⟨0, Nat.succ_pos (k + 2)⟩ := by
    apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;> omega
  have hf1_pos : ∀ u : Fin (k + 2), 0 < u.val →
      finDelta ⟨1, by omega⟩ u = ⟨u.val + 1, by omega⟩ := by
    intro u hu; apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;> omega
  have hf0 : ∀ u : Fin (k + 1), finDelta ⟨0, Nat.succ_pos (k + 1)⟩ u = ⟨u.val + 1, by omega⟩ := by
    intro u; apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;> omega
  by_cases hi : i.val = 0
  · have hi' : i = ⟨0, Nat.succ_pos (k + 1)⟩ := Fin.ext hi
    rw [hi', hf1_0]
    by_cases hj : 0 < j.val
    · rw [hf1_pos j hj]
      have hj' : 0 < j.val + 1 := Nat.succ_pos j.val
      simp only [hj, hj', ↓reduceDIte]
      rw [hf0 ⟨0, Nat.succ_pos k⟩, hf0 ⟨j.val - 1, by omega⟩, A.add_assoc]
      congr 1
      have hcoc := c.cocycle ⟨0, Nat.succ_pos (k + 1)⟩ ⟨1, by omega⟩ ⟨j.val, by omega⟩
        (Nat.zero_le _) (show 1 ≤ j.val by omega)
      have heq1 : (⟨j.val - 1 + 1, by omega⟩ : Fin (k + 2)) = ⟨j.val, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      have heq2 : (⟨j.val + 1 - 1, by omega⟩ : Fin (k + 2)) = ⟨j.val, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [heq1, heq2]
      exact hcoc.symm
    · have hj0 : j = ⟨0, Nat.succ_pos (k + 1)⟩ := Fin.ext (by omega)
      rw [hj0, hf1_0]
      simp only [↓reduceDIte, Nat.lt_irrefl]
  · rw [hf1_pos i (by omega)]
    have hi' : i.val + 1 ≠ 0 := Nat.succ_ne_zero i.val
    by_cases hj : 0 < j.val
    · rw [hf1_pos j hj]
      have hj' : 0 < j.val + 1 := Nat.succ_pos j.val
      simp only [hi, hi', hj, hj', ↓reduceDIte]
      rw [hf0 ⟨i.val - 1, by omega⟩, hf0 ⟨j.val - 1, by omega⟩]
      congr 1 <;> (apply Fin.ext; dsimp only; omega)
    · have hj0 : j = ⟨0, Nat.succ_pos (k + 1)⟩ := Fin.ext (show j.val = 0 by omega)
      rw [hj0, hf1_0]
      simp only [hi, hi', ↓reduceDIte, Nat.lt_irrefl]

private lemma faceSucc_prependCocycle {A : AbGroupData} {k : Nat} (m : Fin (k + 2))
    (hm : 0 < m.val) (g : A.carrier) (c : Cocycle1 A (k + 1)) :
    (K1 A).face ⟨m.val + 1, by omega⟩ (prependCocycle g c) =
      prependCocycle g ((K1 A).face m c) := by
  apply cocycle1_ext; intro i j
  dsimp only [K1, prependCocycle]
  have hdm0 : ∀ u : Fin (k + 2), (finDelta ⟨m.val + 1, by omega⟩ u).val = 0 ↔ u.val = 0 := by
    intro u; simp only [finDelta]; split <;> dsimp only <;> omega
  have hfm0 : finDelta m ⟨0, Nat.succ_pos k⟩ = ⟨0, Nat.succ_pos (k + 1)⟩ := by
    apply Fin.ext; simp only [finDelta, hm, ↓reduceIte]
  by_cases hi : i.val = 0
  · have hi' : (finDelta ⟨m.val + 1, by omega⟩ i).val = 0 := (hdm0 i).mpr hi
    by_cases hj : 0 < j.val
    · have hj' : 0 < (finDelta ⟨m.val + 1, by omega⟩ j).val := by
        have hne : (finDelta ⟨m.val + 1, by omega⟩ j).val ≠ 0 := fun e => by
          have := (hdm0 j).mp e; omega
        omega
      simp only [hi, hi', hj, hj', ↓reduceDIte]
      rw [hfm0]
      congr 2
      apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;>
      (split <;> dsimp only <;> omega)
    · have hj' : ¬ 0 < (finDelta ⟨m.val + 1, by omega⟩ j).val := by
        have hj0 : j.val = 0 := by omega
        have := (hdm0 j).mpr hj0; omega
      simp only [hi, hi', hj, hj', ↓reduceDIte]
  · have hi' : (finDelta ⟨m.val + 1, by omega⟩ i).val ≠ 0 := fun e => hi ((hdm0 i).mp e)
    by_cases hj : 0 < j.val
    · have hj' : 0 < (finDelta ⟨m.val + 1, by omega⟩ j).val := by
        have hne : (finDelta ⟨m.val + 1, by omega⟩ j).val ≠ 0 := fun e => by
          have := (hdm0 j).mp e; omega
        omega
      simp only [hi, hi', hj, hj', ↓reduceDIte]
      congr 1
      · apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;>
        (split <;> dsimp only <;> omega)
      · apply Fin.ext; simp only [finDelta]; split <;> dsimp only <;>
        (split <;> dsimp only <;> omega)
    · have hj' : ¬ 0 < (finDelta ⟨m.val + 1, by omega⟩ j).val := by
        have hj0 : j.val = 0 := by omega
        have := (hdm0 j).mpr hj0; omega
      simp only [hi, hi', hj, hj', ↓reduceDIte]

/-- Explicit contracting homotopy `H_n : C_n(K(Z/qZ, 1); R) -> C_{n+1}(K(Z/qZ, 1); R)`
when `u * q = 1` in `R`. -/
private def coneHomotopy (R : CommRingData) (q : Nat) (hq : 0 < q) (u : R.carrier) (n : Nat) :
    Chain R (K1 (zmodAb q hq)) n → Chain R (K1 (zmodAb q hq)) (n + 1) :=
  freeExtend (fun c =>
    FreeMod.smul u (freeSum (fun g : Fin q => FreeMod.single R.one (prependCocycle g c))))

private lemma bdry_zero (R : CommRingData) (X : PointedSSet) (m : Nat) :
    bdry R X m (FreeMod.zero R (X.obj (m + 1))) = FreeMod.zero R (X.obj m) := by
  change freeSum (fun i : Fin (m + 2) =>
    FreeMod.smul (altSign R i.val) (FreeMod.map (X.face i) (FreeMod.zero R (X.obj (m + 1))))) =
    FreeMod.zero R (X.obj m)
  refine Eq.trans (b := freeSum (fun _ : Fin (m + 2) => FreeMod.zero R (X.obj m))) ?_ ?_
  · apply freeSum_congr; intro i; exact fm_smul_zero _
  · rw [freeSum_const, fm_smul_zero]

private lemma bdry_add (R : CommRingData) (X : PointedSSet) (m : Nat)
    (x y : FreeMod R (X.obj (m + 1))) :
    bdry R X m (FreeMod.add x y) = FreeMod.add (bdry R X m x) (bdry R X m y) := by
  change freeSum (fun i : Fin (m + 2) =>
      FreeMod.smul (altSign R i.val) (FreeMod.map (X.face i) (FreeMod.add x y))) =
    FreeMod.add (freeSum (fun i : Fin (m + 2) =>
        FreeMod.smul (altSign R i.val) (FreeMod.map (X.face i) x)))
      (freeSum (fun i : Fin (m + 2) =>
        FreeMod.smul (altSign R i.val) (FreeMod.map (X.face i) y)))
  rw [← freeSum_add]
  apply freeSum_congr; intro i
  rw [fm_map_add, fm_smul_add]

private lemma bdry_neg (R : CommRingData) (X : PointedSSet) (m : Nat)
    (x : FreeMod R (X.obj (m + 1))) :
    bdry R X m (FreeMod.neg x) = FreeMod.neg (bdry R X m x) := by
  change freeSum (fun i : Fin (m + 2) =>
      FreeMod.smul (altSign R i.val) (FreeMod.map (X.face i) (FreeMod.neg x))) =
    FreeMod.neg (freeSum (fun i : Fin (m + 2) =>
      FreeMod.smul (altSign R i.val) (FreeMod.map (X.face i) x)))
  rw [freeSum_neg]
  apply freeSum_congr; intro i
  rw [fm_map_neg, fm_smul_neg]

private lemma bdry_smul (R : CommRingData) (X : PointedSSet) (m : Nat)
    (r : R.carrier) (x : FreeMod R (X.obj (m + 1))) :
    bdry R X m (FreeMod.smul r x) = FreeMod.smul r (bdry R X m x) := by
  change freeSum (fun i : Fin (m + 2) =>
      FreeMod.smul (altSign R i.val) (FreeMod.map (X.face i) (FreeMod.smul r x))) =
    FreeMod.smul r (freeSum (fun i : Fin (m + 2) =>
      FreeMod.smul (altSign R i.val) (FreeMod.map (X.face i) x)))
  rw [freeSum_smul]
  apply freeSum_congr; intro i
  rw [fm_map_smul, fm_smul_smul, fm_smul_smul, R.mul_comm]

private lemma bdry_sub (R : CommRingData) (X : PointedSSet) (m : Nat)
    (x y : FreeMod R (X.obj (m + 1))) :
    bdry R X m (FreeMod.sub x y) = FreeMod.sub (bdry R X m x) (bdry R X m y) := by
  change bdry R X m (FreeMod.add x (FreeMod.neg y)) =
    FreeMod.add (bdry R X m x) (FreeMod.neg (bdry R X m y))
  rw [bdry_add, bdry_neg]

private lemma bdry_coneHomotopy (R : CommRingData) (q : Nat) (hq : 0 < q)
    (u : R.carrier) (hu : R.mul u (R.natCast q) = R.one) (k : Nat)
    (z : Chain R (K1 (zmodAb q hq)) (k + 1)) :
    bdry R (K1 (zmodAb q hq)) (k + 1) (coneHomotopy R q hq u (k + 1) z) =
      FreeMod.sub z (coneHomotopy R q hq u k (bdry R (K1 (zmodAb q hq)) k z)) := by
  let A := zmodAb q hq
  let X := K1 A
  let F : FreeMod R (X.obj (k + 1)) → FreeMod R (X.obj (k + 1)) :=
    fun t => bdry R X (k + 1) (coneHomotopy R q hq u (k + 1) t)
  let G : FreeMod R (X.obj (k + 1)) → FreeMod R (X.obj (k + 1)) :=
    fun t => FreeMod.sub t (coneHomotopy R q hq u k (bdry R X k t))
  have hH0 : ∀ m, coneHomotopy R q hq u m (FreeMod.zero R (X.obj m)) =
      FreeMod.zero R (X.obj (m + 1)) := fun _ => rfl
  have hHadd : ∀ m (x y : FreeMod R (X.obj m)),
      coneHomotopy R q hq u m (FreeMod.add x y) =
        FreeMod.add (coneHomotopy R q hq u m x) (coneHomotopy R q hq u m y) :=
    fun m x y => freeExtend_add _ x y
  have hHneg : ∀ m (x : FreeMod R (X.obj m)),
      coneHomotopy R q hq u m (FreeMod.neg x) = FreeMod.neg (coneHomotopy R q hq u m x) :=
    fun _ x => @Quot.ind _ _ (fun a => coneHomotopy R q hq u _ (FreeMod.neg a) =
      FreeMod.neg (coneHomotopy R q hq u _ a)) (fun _ => rfl) x
  have hHsmul : ∀ m r (x : FreeMod R (X.obj m)),
      coneHomotopy R q hq u m (FreeMod.smul r x) = FreeMod.smul r (coneHomotopy R q hq u m x) :=
    fun m r x => freeExtend_smul _ r x
  apply freeExtend_linear_eq F G
  · change bdry R X (k + 1) (FreeMod.zero R (X.obj (k + 2))) = FreeMod.zero R (X.obj (k + 1))
    exact bdry_zero R X (k + 1)
  · change FreeMod.sub (FreeMod.zero R (X.obj (k + 1)))
        (coneHomotopy R q hq u k (bdry R X k (FreeMod.zero R (X.obj (k + 1))))) =
      FreeMod.zero R (X.obj (k + 1))
    rw [bdry_zero R X k, hH0 k, fm_sub_zero]
  · intro x y; dsimp only [F]
    rw [hHadd (k + 1) x y, bdry_add R X (k + 1) (coneHomotopy R q hq u (k + 1) x) (coneHomotopy R q hq u (k + 1) y)]
  · intro x y; dsimp only [G]
    change FreeMod.add (FreeMod.add x y) (FreeMod.neg (coneHomotopy R q hq u k (bdry R X k (FreeMod.add x y)))) =
      FreeMod.add (FreeMod.add x (FreeMod.neg (coneHomotopy R q hq u k (bdry R X k x))))
        (FreeMod.add y (FreeMod.neg (coneHomotopy R q hq u k (bdry R X k y))))
    rw [bdry_add R X k x y, hHadd k (bdry R X k x) (bdry R X k y),
      fm_neg_add (coneHomotopy R q hq u k (bdry R X k x)) (coneHomotopy R q hq u k (bdry R X k y))]
    let ax : FreeMod R (X.obj (k + 1)) := FreeMod.neg (coneHomotopy R q hq u k (bdry R X k x))
    let ay : FreeMod R (X.obj (k + 1)) := FreeMod.neg (coneHomotopy R q hq u k (bdry R X k y))
    change FreeMod.add (FreeMod.add x y) (FreeMod.add ax ay) =
      FreeMod.add (FreeMod.add x ax) (FreeMod.add y ay)
    rw [fm_add_assoc, ← fm_add_assoc y ax ay, fm_add_comm y ax, fm_add_assoc ax y ay, ← fm_add_assoc]
  · intro x; dsimp only [F]
    rw [hHneg (k + 1) x, bdry_neg R X (k + 1) (coneHomotopy R q hq u (k + 1) x)]
  · intro x; dsimp only [G]
    change FreeMod.add (FreeMod.neg x) (FreeMod.neg (coneHomotopy R q hq u k (bdry R X k (FreeMod.neg x)))) =
      FreeMod.neg (FreeMod.add x (FreeMod.neg (coneHomotopy R q hq u k (bdry R X k x))))
    rw [bdry_neg R X k x, hHneg k (bdry R X k x), fm_neg_add]
  · intro r x; dsimp only [F]
    rw [hHsmul (k + 1) r x, bdry_smul R X (k + 1) r (coneHomotopy R q hq u (k + 1) x)]
  · intro r x; dsimp only [G]
    change FreeMod.add (FreeMod.smul r x) (FreeMod.neg (coneHomotopy R q hq u k (bdry R X k (FreeMod.smul r x)))) =
      FreeMod.smul r (FreeMod.add x (FreeMod.neg (coneHomotopy R q hq u k (bdry R X k x))))
    rw [bdry_smul R X k r x, hHsmul k r (bdry R X k x), fm_smul_add,
      fm_smul_neg r (coneHomotopy R q hq u k (bdry R X k x))]
  · intro c
    dsimp only [F, G]
    have hHc : coneHomotopy R q hq u (k + 1) (FreeMod.single R.one c) =
        FreeMod.smul u (freeSum (fun g : Fin q => FreeMod.single R.one (prependCocycle g c))) := by
      change FreeMod.smul R.one _ = _
      exact fm_one_smul _
    rw [hHc]
    change freeSum (fun i : Fin (k + 3) =>
        FreeMod.smul (altSign R i.val) (FreeMod.map (X.face i)
          (FreeMod.smul u (freeSum (fun g : Fin q => FreeMod.single R.one (prependCocycle g c)))))) =
      FreeMod.add (FreeMod.single R.one c)
        (FreeMod.neg (coneHomotopy R q hq u k (freeSum (fun m : Fin (k + 2) =>
          FreeMod.smul (altSign R m.val) (FreeMod.map (X.face m) (FreeMod.single R.one c))))))
    rw [freeSum_split_first]
    congr 1
    · -- i = 0 term equals `FreeMod.single R.one c`
      change FreeMod.smul R.one (FreeMod.map (X.face ⟨0, Nat.succ_pos (k + 2)⟩)
          (FreeMod.smul u (freeSum (fun g : Fin q => FreeMod.single R.one (prependCocycle g c))))) =
        FreeMod.single R.one c
      rw [fm_one_smul, fm_map_smul, freeSum_map]
      have hconst : freeSum (fun g : Fin q =>
          FreeMod.map (X.face ⟨0, Nat.succ_pos (k + 2)⟩) (FreeMod.single R.one (prependCocycle g c))) =
          freeSum (fun _ : Fin q => FreeMod.single R.one c) := by
        apply freeSum_congr; intro g
        exact congrArg (FreeMod.single R.one) (face0_prependCocycle g c)
      rw [hconst, freeSum_const, fm_smul_smul, hu, fm_one_smul]
    · -- i = m + 1 terms equal `- H_k (bdry k [c])`
      have hHsum : ∀ {n : Nat} (s : Fin n → FreeMod R (X.obj k)),
          coneHomotopy R q hq u k (freeSum s) = freeSum (fun i => coneHomotopy R q hq u k (s i)) :=
        fun s => freeExtend_sum _ s
      have hneg := freeSum_neg (fun i : Fin (k + 2) =>
        (coneHomotopy R q hq u k (FreeMod.smul (altSign R i.val) (FreeMod.map (X.face i) (FreeMod.single R.one c))) :
          FreeMod R (X.obj (k + 1))))
      rw [hHsum, hneg]
      apply freeSum_congr; intro m
      rw [altSign_succ, fm_neg_smul, hHsmul]
      congr 2
      change FreeMod.map (X.face ⟨m.val + 1, by omega⟩)
          (FreeMod.smul u (freeSum (fun g : Fin q => FreeMod.single R.one (prependCocycle g c)))) =
        coneHomotopy R q hq u k (FreeMod.single R.one (X.face m c))
      have hHm : coneHomotopy R q hq u k (FreeMod.single R.one (X.face m c)) =
          FreeMod.smul u (freeSum (fun g : Fin q => FreeMod.single R.one (prependCocycle g (X.face m c)))) := by
        change FreeMod.smul R.one _ = _
        exact fm_one_smul _
      rw [hHm, fm_map_smul, freeSum_map]
      congr 1
      by_cases hm : m.val = 0
      · have hm0 : m = ⟨0, Nat.succ_pos (k + 1)⟩ := Fin.ext hm
        subst hm0
        have hstep : freeSum (fun g : Fin q =>
            FreeMod.map (X.face ⟨0 + 1, by omega⟩) (FreeMod.single R.one (prependCocycle g c))) =
            freeSum (fun g : Fin q =>
              FreeMod.single R.one (prependCocycle
                (⟨(g.val + (c.val ⟨0, Nat.succ_pos (k + 1)⟩ ⟨1, by omega⟩).val) % q, Nat.mod_lt _ hq⟩ : Fin q)
                (X.face ⟨0, Nat.succ_pos (k + 1)⟩ c))) := by
          apply freeSum_congr; intro g
          exact congrArg (FreeMod.single R.one) (face1_prependCocycle (A := A) g c)
        rw [hstep]
        exact freeSum_shift hq (c.val ⟨0, Nat.succ_pos (k + 1)⟩ ⟨1, by omega⟩).val
          (fun g : Fin q => FreeMod.single R.one (prependCocycle g (X.face ⟨0, Nat.succ_pos (k + 1)⟩ c)))
      · apply freeSum_congr; intro g
        change FreeMod.single R.one ((K1 A).face ⟨m.val + 1, by omega⟩ (prependCocycle g c)) = _
        rw [faceSucc_prependCocycle m (by omega) g c]
        rfl

private lemma isHREquiv_K1_zmod_terminal (R : CommRingData) (q : Nat) (hq : 0 < q)
    (hu : R.IsUnit (R.natCast q)) :
    IsHREquiv R (terminalMap (K1 (zmodAb q hq))) := by
  rcases hu with ⟨u, hu⟩
  intro n
  cases n with
  | zero => exact homologyMap_K1_terminal_zero_bij R (zmodAb q hq)
  | succ k =>
    refine ⟨?_, homologyMap_terminal_surjective R (K1 (zmodAb q hq)) (k + 1)⟩
    intro x y _
    refine @Quot.ind _ _ (fun a => ∀ b, a = b) (fun z₁ => ?_) x y
    intro b
    refine @Quot.ind _ _ (fun b' => Quot.mk _ z₁ = b') (fun z₂ => ?_) b
    apply Quot.sound
    let b1 := coneHomotopy R q hq u (k + 1) z₁.1
    let b2 := coneHomotopy R q hq u (k + 1) z₂.1
    refine ⟨FreeMod.sub b1 b2, ?_⟩
    have hu' : R.mul u (R.natCast q) = R.one := (R.mul_comm u _).trans hu
    have hb1 : bdry R (K1 (zmodAb q hq)) (k + 1) b1 = z₁.1 := by
      have h := bdry_coneHomotopy R q hq u hu' k z₁.1
      have hz1 : bdry R (K1 (zmodAb q hq)) k z₁.1 = FreeMod.zero R _ := z₁.2
      rw [hz1] at h
      exact h.trans (fm_sub_zero (z₁.1 : FreeMod R _))
    have hb2 : bdry R (K1 (zmodAb q hq)) (k + 1) b2 = z₂.1 := by
      have h := bdry_coneHomotopy R q hq u hu' k z₂.1
      have hz2 : bdry R (K1 (zmodAb q hq)) k z₂.1 = FreeMod.zero R _ := z₂.2
      rw [hz2] at h
      exact h.trans (fm_sub_zero (z₂.1 : FreeMod R _))
    have hbdry_sub : bdry R (K1 (zmodAb q hq)) (k + 1) (FreeMod.sub b1 b2) =
        FreeMod.sub (bdry R (K1 (zmodAb q hq)) (k + 1) b1)
          (bdry R (K1 (zmodAb q hq)) (k + 1) b2) :=
      bdry_sub R (K1 (zmodAb q hq)) (k + 1) b1 b2
    rw [hbdry_sub, hb1, hb2]

private lemma not_inj_K0_zmod_zero (R : CommRingData) (hR : R.Nontrivial)
    (q : Nat) (hq : 2 ≤ q) :
    ∃ x y : Homology R (K0 (zmodAb q (by omega))) 0,
      homologyMap R (terminalMap (K0 (zmodAb q (by omega)))) 0 x =
        homologyMap R (terminalMap (K0 (zmodAb q (by omega)))) 0 y ∧
      x ≠ y := by
  let A := zmodAb q (by omega)
  let x : Homology R (K0 A) 0 := Quot.mk _ ⟨FreeMod.single R.one ⟨0, by omega⟩, trivial⟩
  let y : Homology R (K0 A) 0 := Quot.mk _ ⟨FreeMod.single R.one ⟨1, by omega⟩, trivial⟩
  refine ⟨x, y, rfl, ?_⟩
  intro hxy
  let v : Fin q → R.carrier := fun i => if i.val = 0 then R.one else R.zero
  let inv : Homology R (K0 A) 0 → R.carrier :=
    Quot.lift (fun z => freeEvalR R v z.1) (by
      intro z₁ z₂ ⟨b, hb⟩
      have h0 : bdry R (K0 A) 0 b = FreeMod.zero R (Fin q) :=
        bdry0_const_zero R (K0 A) (fun _ => rfl) b
      rw [h0] at hb
      have hev := congrArg (freeEvalR R v) hb
      let a1 : FreeMod R (Fin q) := z₁.1
      let a2 : FreeMod R (Fin q) := z₂.1
      change freeEvalR R v (FreeMod.sub a1 a2) = freeEvalR R v (FreeMod.zero R (Fin q)) at hev
      rw [freeEvalR_sub] at hev
      change R.add (freeEvalR R v z₁.1) (R.neg (freeEvalR R v z₂.1)) = R.zero at hev
      have h1 := congrArg (fun t => R.add t (freeEvalR R v z₂.1)) hev
      rw [R.add_assoc, R.add_left_neg, ring_add_zero, R.zero_add] at h1
      exact h1)
  have h10 : inv x = inv y := congrArg inv hxy
  change R.mul R.one (if (0 : Nat) = 0 then R.one else R.zero) =
    R.mul R.one (if (1 : Nat) = 0 then R.one else R.zero) at h10
  simp only [↓reduceIte, Nat.one_ne_zero, R.one_mul] at h10
  exact hR h10

private lemma part2_main :
    ∀ (R : CommRingData), R.Nontrivial →
      ∀ (q : Nat) (hq : 2 ≤ q), R.IsUnit (R.natCast q) →
        IsHREquiv R (loopMap (terminalMap (K2 (zmodAb q (by omega))))) ∧
        ¬ IsHREquiv R (loopMap2 (terminalMap (K2 (zmodAb q (by omega))))) := by
  intro R hR q hq hu
  let A := zmodAb q (by omega)
  constructor
  · rw [isHREquiv_loopMap_terminal_iff, isHREquiv_of_iso_terminal R (isoLoopK2K1 A)]
    exact isHREquiv_K1_zmod_terminal R q (by omega) hu
  · rw [isHREquiv_loopMap2_terminal_iff, isHREquiv_of_iso_terminal R (isoLoop2K2K0 A)]
    intro hEquiv
    rcases not_inj_K0_zmod_zero R hR q hq with ⟨x, y, hmap, hne⟩
    exact hne ((hEquiv 0).1 x y hmap)

/-! ## Section 6: Conjunct 3 — Concrete Counterexamples over `Q` and `Z/pZ` -/

private lemma ratRing_nontrivial : ratRing.Nontrivial := by
  intro h10
  let isZero : RatQ → Prop :=
    Quot.lift (fun a => a.1 = 0) (by
      intro a b hab
      apply propext
      constructor
      · intro ha
        change a.1 * Int.ofNat (b.2 + 1) = b.1 * Int.ofNat (a.2 + 1) at hab
        rw [ha, Int.zero_mul] at hab
        have hpos : Int.ofNat (a.2 + 1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)
        rcases Int.mul_eq_zero.mp hab.symm with h | h
        · exact h
        · exact absurd h hpos
      · intro hb
        change a.1 * Int.ofNat (b.2 + 1) = b.1 * Int.ofNat (a.2 + 1) at hab
        rw [hb, Int.zero_mul] at hab
        have hpos : Int.ofNat (b.2 + 1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)
        rcases Int.mul_eq_zero.mp hab with h | h
        · exact h
        · exact absurd h hpos)
  have h := congrArg isZero h10
  have htrue : isZero ratRing.zero := rfl
  rw [← h] at htrue
  exact (by omega : (1 : Int) ≠ 0) htrue

private lemma ratRing_isUnit_two : ratRing.IsUnit (ratRing.natCast 2) := by
  refine ⟨Quot.mk RatRel (1, 1), ?_⟩
  apply Quot.sound
  change (1 * ((0 * 1 + 1 * 1) * 1 + 1 * ((1 * 1 - 1) + 1))) * Int.ofNat (0 + 1) =
    1 * Int.ofNat (((1 + 1) * ((((1 * 1 - 1) + 1) * (0 + 1) - 1) + 1) - 1) + 1)
  rfl

private lemma zmodRing_nontrivial (p : Nat) (hp : 1 < p) : (zmodRing p hp).Nontrivial := by
  intro h10
  have h := congrArg Fin.val h10
  exact Nat.one_ne_zero h

private lemma zmodRing_natCast_val (p : Nat) (hp : 1 < p) (n : Nat) :
    ((zmodRing p hp).natCast n).val = n % p := by
  induction n with
  | zero => exact (Nat.zero_mod p).symm
  | succ k ih =>
    change (((zmodRing p hp).natCast k).val + 1) % p = (k + 1) % p
    rw [ih, Nat.mod_add_mod]

private lemma zmodRing_isUnit_succ (p : Nat) (hp : 1 < p) :
    (zmodRing p hp).IsUnit ((zmodRing p hp).natCast (p + 1)) := by
  have heq : (zmodRing p hp).natCast (p + 1) = (zmodRing p hp).one := by
    apply Fin.ext
    rw [zmodRing_natCast_val]
    change (p + 1) % p = 1
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt hp
  rw [heq]
  exact ⟨(zmodRing p hp).one, (zmodRing p hp).one_mul _⟩

private lemma part3_main :
    (∃ (X Y : PointedSSet) (f : PointedSSetMap X Y),
        IsHREquiv ratRing (loopMap f) ∧ ¬ IsHREquiv ratRing (loopMap2 f)) ∧
    (∀ (p : Nat) (hp : 1 < p),
        ∃ (X Y : PointedSSet) (f : PointedSSetMap X Y),
          IsHREquiv (zmodRing p hp) (loopMap f) ∧
          ¬ IsHREquiv (zmodRing p hp) (loopMap2 f)) := by
  constructor
  · refine ⟨K2 (zmodAb 2 (by omega)), ptSSet, terminalMap _, ?_⟩
    exact part2_main ratRing ratRing_nontrivial 2 (by omega) ratRing_isUnit_two
  · intro p hp
    refine ⟨K2 (zmodAb (p + 1) (by omega)), ptSSet, terminalMap _, ?_⟩
    exact part2_main (zmodRing p hp) (zmodRing_nontrivial p hp) (p + 1) (by omega)
      (zmodRing_isUnit_succ p hp)

/-! ## Section 7: Conjunct 4 — Disproof for `2(p^h - 1)`-Periodic `F_p`-Homology -/

private lemma part4_main :
    ∀ (p : Nat) (hp : 1 < p) (h : Nat), 1 ≤ h →
      ∃ (X Y : PointedSSet) (f : PointedSSetMap X Y),
        IsPeriodicEquiv p hp h (loopMap f) ∧
        ¬ IsPeriodicEquiv p hp h (loopMap2 f) := by
  intro p hp h _hh
  let A := zmodAb (p + 1) (by omega)
  let X := K2 A
  let f := terminalMap X
  have h12 := part2_main (zmodRing p hp) (zmodRing_nontrivial p hp) (p + 1) (by omega)
    (zmodRing_isUnit_succ p hp)
  refine ⟨X, ptSSet, f, ?_, ?_⟩
  · -- `IsPeriodicEquiv p hp h (loopMap f)`
    intro n
    constructor
    · intro s₁ s₂ hs
      apply Subtype.ext
      funext k
      have hk := congrArg (fun (t : PeriodicHomology p hp h (loopSpace ptSSet) n) => t.1 k) hs
      exact (h12.1 _).1 _ _ hk
    · intro t
      let ptM : PointedSSetMap (loopSpace ptSSet) (loopSpace X) := compSSetMap (ptSSetMap (loopSpace X)) loopPtIso.toFun
      have hsec : ∀ m (w : Homology (zmodRing p hp) (loopSpace ptSSet) m),
          homologyMap (zmodRing p hp) (loopMap f) m (homologyMap (zmodRing p hp) ptM m w) = w := by
        intro m w
        rw [← homologyMap_comp]
        rw [homologyMap_eq_of_map_eq (zmodRing p hp)
          (f := compSSetMap (loopMap f) ptM) (g := idSSetMap (loopSpace ptSSet))
          (fun _ a => by apply Subtype.ext; rfl)]
        exact homologyMap_id (zmodRing p hp) (loopSpace ptSSet) m w
      refine ⟨⟨fun k => homologyMap (zmodRing p hp) ptM _ (t.1 k), ?_⟩, ?_⟩
      · rcases t.2 with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        dsimp only
        rw [hN k hk]
        rfl
      · apply Subtype.ext
        funext k
        exact hsec _ (t.1 k)
  · -- `¬ IsPeriodicEquiv p hp h (loopMap2 f)`
    intro hPer
    rcases not_inj_K0_zmod_zero (zmodRing p hp) (zmodRing_nontrivial p hp) (p + 1) (by omega) with
      ⟨x0, y0, hmap0, hne0⟩
    let e := isoLoop2K2K0 A
    let x : Homology (zmodRing p hp) (loopSpace2 X) 0 :=
      homologyMap (zmodRing p hp) e.invFun 0 x0
    let y : Homology (zmodRing p hp) (loopSpace2 X) 0 :=
      homologyMap (zmodRing p hp) e.invFun 0 y0
    have hxy_ne : x ≠ y := by
      intro heq
      have hbij := homologyMap_bijective_of_iso (zmodRing p hp) e 0
      have hto : ∀ w, homologyMap (zmodRing p hp) e.toFun 0
          (homologyMap (zmodRing p hp) e.invFun 0 w) = w := by
        intro w
        rw [← homologyMap_comp]
        rw [homologyMap_eq_of_map_eq (zmodRing p hp)
          (f := compSSetMap e.toFun e.invFun) (g := idSSetMap (K0 A))
          (fun m a => e.right_inv m a)]
        exact homologyMap_id (zmodRing p hp) (K0 A) 0 w
      have := congrArg (homologyMap (zmodRing p hp) e.toFun 0) heq
      rw [hto, hto] at this
      exact hne0 this
    have hxy_map : homologyMap (zmodRing p hp) (loopMap2 f) 0 x =
        homologyMap (zmodRing p hp) (loopMap2 f) 0 y := by
      have hbij := homologyMap_bijective_of_iso (zmodRing p hp) loop2PtIso 0
      apply hbij.1
      rw [← homologyMap_comp (zmodRing p hp) loop2PtIso.toFun (loopMap2 f) 0 x,
          ← homologyMap_comp (zmodRing p hp) loop2PtIso.toFun (loopMap2 f) 0 y]
      have h1 : ∀ w, homologyMap (zmodRing p hp) (compSSetMap loop2PtIso.toFun (loopMap2 f)) 0
          (homologyMap (zmodRing p hp) e.invFun 0 w) =
          homologyMap (zmodRing p hp) (terminalMap (K0 A)) 0 w := by
        intro w
        rw [← homologyMap_comp]
        exact homologyMap_eq_of_map_eq (zmodRing p hp) (fun _ _ => rfl) 0 w
      rw [h1 x0, h1 y0]
      exact hmap0
    have hdeg0 : 0 = intModNat 0 (2 * (p ^ h - 1)) + 0 * (2 * (p ^ h - 1)) := by
      simp [intModNat]
    let castH : ∀ {n m : Nat}, n = m →
        Homology (zmodRing p hp) (loopSpace2 X) n → Homology (zmodRing p hp) (loopSpace2 X) m :=
      fun heq w => heq ▸ w
    have hcast_inj : ∀ {n m : Nat} (heq : n = m) {u v : Homology (zmodRing p hp) (loopSpace2 X) n},
        castH heq u = castH heq v → u = v := by
      intro n m heq u v h
      subst heq
      exact h
    have hcast_map : ∀ {n m : Nat} (heq : n = m) (u v : Homology (zmodRing p hp) (loopSpace2 X) n),
        homologyMap (zmodRing p hp) (loopMap2 f) n u = homologyMap (zmodRing p hp) (loopMap2 f) n v →
        homologyMap (zmodRing p hp) (loopMap2 f) m (castH heq u) =
          homologyMap (zmodRing p hp) (loopMap2 f) m (castH heq v) := by
      intro n m heq u v h
      subst heq
      exact h
    let mkSeq (w : Homology (zmodRing p hp) (loopSpace2 X) 0) :
        PeriodicHomology p hp h (loopSpace2 X) 0 :=
      ⟨fun k =>
        match k with
        | 0 => castH hdeg0 w
        | m + 1 => homologyZero (zmodRing p hp) (loopSpace2 X) _,
       ⟨1, fun k hk => by
         cases k with
         | zero => omega
         | succ m => rfl⟩⟩
    have hseq_map : periodicHomologyMap p hp h (loopMap2 f) 0 (mkSeq x) =
        periodicHomologyMap p hp h (loopMap2 f) 0 (mkSeq y) := by
      apply Subtype.ext
      funext k
      cases k with
      | zero => exact hcast_map hdeg0 x y hxy_map
      | succ m => rfl
    have hseq_eq := (hPer 0).1 (mkSeq x) (mkSeq y) hseq_map
    have hk0 := congrArg (fun (s : PeriodicHomology p hp h (loopSpace2 X) 0) => s.1 0) hseq_eq
    exact hxy_ne (hcast_inj hdeg0 hk0)

/-! ## Section 8: Conjunct 5 — Positive Contrast for Integral Homology `H_*(-; Z)` -/

private lemma K0_ptAt_eq_zero (A : AbGroupData) (n : Nat) : (K0 A).ptAt n = A.zero := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

private def isoK0PtOfTrivial (A : AbGroupData) (hA : ∀ a : A.carrier, a = A.zero) :
    PointedSSetIso (K0 A) ptSSet where
  toFun := terminalMap (K0 A)
  invFun := ptSSetMap (K0 A)
  left_inv n a := (K0_ptAt_eq_zero A n).trans (hA a).symm
  right_inv _ _ := rfl

private def isoK1PtOfTrivial (A : AbGroupData) (hA : ∀ a : A.carrier, a = A.zero) :
    PointedSSetIso (K1 A) ptSSet where
  toFun := terminalMap (K1 A)
  invFun := ptSSetMap (K1 A)
  left_inv n c := by
    apply cocycle1_ext; intro i j
    exact (K1_ptAt_val A n i j).trans (hA (c.val i j)).symm
  right_inv _ _ := rfl

private lemma isHREquiv_terminal_pt (R : CommRingData) : IsHREquiv R (terminalMap ptSSet) := by
  intro n
  have heq : homologyMap R (terminalMap ptSSet) n = (fun x => x) :=
    funext (fun x => by
      rw [homologyMap_eq_of_map_eq R (f := terminalMap ptSSet) (g := idSSetMap ptSSet)
        (fun _ _ => rfl)]
      exact homologyMap_id R ptSSet n x)
  rw [heq]
  exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

private lemma part5_main :
    ∀ A : AbGroupData,
      (IsHREquiv intRing (loopMap (terminalMap (K2 A))) ↔ ∀ a : A.carrier, a = A.zero) ∧
      (IsHREquiv intRing (loopMap2 (terminalMap (K2 A))) ↔ ∀ a : A.carrier, a = A.zero) := by
  intro A
  constructor
  · rw [isHREquiv_loopMap_terminal_iff, isHREquiv_of_iso_terminal intRing (isoLoopK2K1 A)]
    constructor
    · intro hEquiv a
      -- Evaluation functional `H_1(K(A, 1); Z) -> A` sending `[c] |-> c(0, 1)`
      let v : (K1 A).obj 1 → A.carrier := fun c => c.val ⟨0, by omega⟩ ⟨1, by omega⟩
      have hbdry_eval : ∀ b : Chain intRing (K1 A) 2,
          freeEvalAb A v (bdry intRing (K1 A) 1 b) = A.zero := by
        intro b
        refine @Quot.ind _ _ (fun t => freeEvalAb A v (bdry intRing (K1 A) 1 t) = A.zero)
          (fun e => ?_) b
        induction e with
        | zero =>
          change freeEvalAb A v (bdry intRing (K1 A) 1 (FreeMod.zero intRing ((K1 A).obj 2))) = A.zero
          rw [bdry_zero intRing (K1 A) 1]
          rfl
        | single r c =>
          have hs : Quot.mk (FreeRel intRing ((K1 A).obj 2)) (FreeExpr.single r c) =
              FreeMod.smul r (FreeMod.single intRing.one c) := by
            rw [fm_smul_single, intRing.mul_one]; rfl
          rw [hs]
          have hsm : bdry intRing (K1 A) 1 (FreeMod.smul r (FreeMod.single intRing.one c)) =
              FreeMod.smul r (bdry intRing (K1 A) 1 (FreeMod.single intRing.one c)) :=
            bdry_smul intRing (K1 A) 1 r (FreeMod.single intRing.one c)
          rw [hsm]
          have hsm_ev : freeEvalAb A v (FreeMod.smul r (bdry intRing (K1 A) 1 (FreeMod.single intRing.one c))) =
              intSmul A r (freeEvalAb A v (bdry intRing (K1 A) 1 (FreeMod.single intRing.one c))) :=
            freeEvalAb_smul A v r (bdry intRing (K1 A) 1 (FreeMod.single intRing.one c))
          rw [hsm_ev]
          have hgen : freeEvalAb A v (bdry intRing (K1 A) 1 (FreeMod.single intRing.one c)) = A.zero := by
            change freeEvalAb A v (FreeMod.add
                (FreeMod.add
                  (FreeMod.add (FreeMod.zero intRing _)
                    (FreeMod.smul (1 : Int) (FreeMod.single (1 : Int) ((K1 A).face ⟨0, by omega⟩ c))))
                  (FreeMod.smul (-1 : Int) (FreeMod.single (1 : Int) ((K1 A).face ⟨1, by omega⟩ c))))
                (FreeMod.smul (1 : Int) (FreeMod.single (1 : Int) ((K1 A).face ⟨2, by omega⟩ c)))) = A.zero
            rw [freeEvalAb_add, freeEvalAb_add, freeEvalAb_add]
            change A.add (A.add (A.add A.zero (intSmul A 1 (intSmul A 1 (v ((K1 A).face ⟨0, by omega⟩ c)))))
                (intSmul A (-1) (intSmul A 1 (v ((K1 A).face ⟨1, by omega⟩ c)))))
              (intSmul A 1 (intSmul A 1 (v ((K1 A).face ⟨2, by omega⟩ c)))) = A.zero
            rw [A.zero_add, intSmul_one, intSmul_one, intSmul_one, intSmul_one, intSmul_one]
            have hneg1 : ∀ x : A.carrier, intSmul A (-1) x = A.neg x := fun x => by
              change A.neg (A.add A.zero x) = A.neg x; rw [A.zero_add]
            rw [hneg1]
            have hf0 : v ((K1 A).face ⟨0, by omega⟩ c) = c.val ⟨1, by omega⟩ ⟨2, by omega⟩ := rfl
            have hf1 : v ((K1 A).face ⟨1, by omega⟩ c) = c.val ⟨0, by omega⟩ ⟨2, by omega⟩ := rfl
            have hf2 : v ((K1 A).face ⟨2, by omega⟩ c) = c.val ⟨0, by omega⟩ ⟨1, by omega⟩ := rfl
            rw [hf0, hf1, hf2]
            have hcoc := c.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega)
            rw [A.add_comm (A.add _ _), ← A.add_assoc, hcoc, ab_add_right_neg]
          rw [hgen]
          cases r with
          | ofNat m => exact natSmul_zero A m
          | negSucc m =>
            change A.neg (natSmul A (m + 1) A.zero) = A.zero
            rw [natSmul_zero, ab_neg_zero]
        | add u w ih1 ih2 =>
          let x1 : FreeMod intRing ((K1 A).obj 2) := Quot.mk (FreeRel intRing ((K1 A).obj 2)) u
          let x2 : FreeMod intRing ((K1 A).obj 2) := Quot.mk (FreeRel intRing ((K1 A).obj 2)) w
          change freeEvalAb A v (bdry intRing (K1 A) 1 (FreeMod.add x1 x2)) = A.zero
          rw [bdry_add intRing (K1 A) 1 x1 x2]
          have hadd_ev := freeEvalAb_add A v (bdry intRing (K1 A) 1 x1) (bdry intRing (K1 A) 1 x2)
          rw [hadd_ev, ih1, ih2, A.zero_add]
        | neg u ih =>
          let x1 : FreeMod intRing ((K1 A).obj 2) := Quot.mk (FreeRel intRing ((K1 A).obj 2)) u
          change freeEvalAb A v (bdry intRing (K1 A) 1 (FreeMod.neg x1)) = A.zero
          rw [bdry_neg intRing (K1 A) 1 x1]
          have hneg_ev := freeEvalAb_neg A v (bdry intRing (K1 A) 1 x1)
          rw [hneg_ev, ih, ab_neg_zero]
        | smul r u ih =>
          let x1 : FreeMod intRing ((K1 A).obj 2) := Quot.mk (FreeRel intRing ((K1 A).obj 2)) u
          change freeEvalAb A v (bdry intRing (K1 A) 1 (FreeMod.smul r x1)) = A.zero
          rw [bdry_smul intRing (K1 A) 1 r x1]
          have hsm_ev := freeEvalAb_smul A v r (bdry intRing (K1 A) 1 x1)
          rw [hsm_ev, ih]
          cases r with
          | ofNat m => exact natSmul_zero A m
          | negSucc m =>
            change A.neg (natSmul A (m + 1) A.zero) = A.zero
            rw [natSmul_zero, ab_neg_zero]
      let inv1 : Homology intRing (K1 A) 1 → A.carrier :=
        Quot.lift (fun z => freeEvalAb A v z.1) (by
          intro z₁ z₂ ⟨b, hb⟩
          have hev := congrArg (freeEvalAb A v) hb
          let a1 : FreeMod intRing ((K1 A).obj 1) := z₁.1
          let a2 : FreeMod intRing ((K1 A).obj 1) := z₂.1
          change freeEvalAb A v (FreeMod.sub a1 a2) = freeEvalAb A v (bdry intRing (K1 A) 1 b) at hev
          rw [freeEvalAb_sub, hbdry_eval] at hev
          have h1 := congrArg (fun t => A.add t (freeEvalAb A v z₂.1)) hev
          rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
          exact h1)
      -- Construct 1-cycles `c_a` and `c_0` in `K(A, 1)`
      let mkC1 (x : A.carrier) : Cocycle1 A 1 :=
        { val := fun i j => if i.val = 0 ∧ j.val = 1 then x else A.zero
          diag := fun i => if_neg (by omega)
          cocycle := fun i j k hij hjk => by
            have hi : i.val < 2 := i.isLt
            have hj : j.val < 2 := j.isLt
            have hk : k.val < 2 := k.isLt
            by_cases h1 : i.val = 0 ∧ j.val = 1
            · have hk1 : k.val = 1 := by omega
              simp only [h1, hk1, and_self, Nat.one_ne_zero, false_and, ↓reduceIte]
              exact ab_add_zero A x
            · by_cases h2 : j.val = 0 ∧ k.val = 1
              · have hi0 : i.val = 0 := by omega
                simp only [h2, hi0, and_self, ↓reduceIte]
                exact A.zero_add x
              · have h3 : ¬ (i.val = 0 ∧ k.val = 1) := by omega
                simp only [h1, h2, h3, ↓reduceIte]
                exact A.zero_add A.zero
          nonmono := fun i j hji => by
            have hi : i.val ≠ 0 := by omega
            simp only [hi, false_and, ↓reduceIte] }
      have hcyc : ∀ x : A.carrier, IsCycle intRing (K1 A) 1 (FreeMod.single (1 : Int) (mkC1 x)) :=
        fun x => bdry0_const_zero intRing (K1 A)
          (fun c => K1_obj0_subsingleton A _ _) (FreeMod.single (1 : Int) (mkC1 x))
      let z_a : Homology intRing (K1 A) 1 := Quot.mk _ ⟨FreeMod.single (1 : Int) (mkC1 a), hcyc a⟩
      let z_0 : Homology intRing (K1 A) 1 := Quot.mk _ ⟨FreeMod.single (1 : Int) (mkC1 A.zero), hcyc A.zero⟩
      have hmap : homologyMap intRing (terminalMap (K1 A)) 1 z_a =
          homologyMap intRing (terminalMap (K1 A)) 1 z_0 := rfl
      have hzeq := (hEquiv 1).1 z_a z_0 hmap
      have hev := congrArg inv1 hzeq
      change intSmul A 1 (if (0 : Nat) = 0 ∧ (1 : Nat) = 1 then a else A.zero) =
        intSmul A 1 (if (0 : Nat) = 0 ∧ (1 : Nat) = 1 then A.zero else A.zero) at hev
      simp only [and_self, ↓reduceIte, intSmul_one] at hev
      exact hev
    · intro hA
      rw [isHREquiv_of_iso_terminal intRing (isoK1PtOfTrivial A hA)]
      exact isHREquiv_terminal_pt intRing
  · rw [isHREquiv_loopMap2_terminal_iff, isHREquiv_of_iso_terminal intRing (isoLoop2K2K0 A)]
    constructor
    · intro hEquiv a
      let inv0 : Homology intRing (K0 A) 0 → A.carrier :=
        Quot.lift (fun z => freeEvalAb A (fun x => x) z.1) (by
          intro z₁ z₂ ⟨b, hb⟩
          have h0 : bdry intRing (K0 A) 0 b = FreeMod.zero intRing A.carrier :=
            bdry0_const_zero intRing (K0 A) (fun _ => rfl) b
          rw [h0] at hb
          have hev := congrArg (freeEvalAb A (fun x => x)) hb
          let a1 : FreeMod intRing A.carrier := z₁.1
          let a2 : FreeMod intRing A.carrier := z₂.1
          change freeEvalAb A (fun x => x) (FreeMod.sub a1 a2) =
            freeEvalAb A (fun x => x) (FreeMod.zero intRing A.carrier) at hev
          rw [freeEvalAb_sub] at hev
          change A.add (freeEvalAb A (fun x => x) z₁.1)
              (A.neg (freeEvalAb A (fun x => x) z₂.1)) = A.zero at hev
          have h1 := congrArg (fun t => A.add t (freeEvalAb A (fun x => x) z₂.1)) hev
          rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
          exact h1)
      let z_a : Homology intRing (K0 A) 0 := Quot.mk _ ⟨FreeMod.single (1 : Int) a, trivial⟩
      let z_0 : Homology intRing (K0 A) 0 := Quot.mk _ ⟨FreeMod.single (1 : Int) A.zero, trivial⟩
      have hmap : homologyMap intRing (terminalMap (K0 A)) 0 z_a =
          homologyMap intRing (terminalMap (K0 A)) 0 z_0 := rfl
      have hzeq := (hEquiv 0).1 z_a z_0 hmap
      have hev := congrArg inv0 hzeq
      change intSmul A 1 a = intSmul A 1 A.zero at hev
      rw [intSmul_one, intSmul_one] at hev
      exact hev
    · intro hA
      rw [isHREquiv_of_iso_terminal intRing (isoK0PtOfTrivial A hA)]
      exact isHREquiv_terminal_pt intRing

/-! ## Section 9: Main Solution -/

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_330158.main :=
  ⟨OMA.part1_main, OMA.part2_main, OMA.part3_main, OMA.part4_main, OMA.part5_main⟩
