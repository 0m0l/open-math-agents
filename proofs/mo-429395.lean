import OMAStatements.S_mo_429395

namespace OMA.P_mo_429395

open OMA.S_mo_429395

/-! ### Section 1: Linear Algebra over a Field `k` and Subspace Complements -/

section LinAlg

variable {k : Type} [Field k]

private lemma k_mul_zero (a : k) : a * (0 : k) = 0 := by
  have h := mul_add a (0 : k) (0 : k)
  rw [add_zero] at h
  have h1 := congrArg (fun u => -(a * 0) + u) h
  rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h1
  exact h1.symm

private lemma k_zero_mul (a : k) : (0 : k) * a = 0 := by
  rw [mul_comm]; exact k_mul_zero a

private lemma k_neg_one_mul (a : k) : (-1 : k) * a = -a := by
  have h : (-1 : k) * a + a = 0 := by
    have h1 := add_mul (-1 : k) (1 : k) a
    rw [neg_add_cancel, one_mul, k_zero_mul] at h1
    exact h1.symm
  have h2 := congrArg (fun u => u + -a) h
  rw [add_assoc, add_comm a (-a), neg_add_cancel, add_zero, zero_add] at h2
  exact h2

private lemma k_neg_mul (a b : k) : (-a) * b = -(a * b) := by
  rw [← k_neg_one_mul a, mul_assoc, k_neg_one_mul]

private lemma k_mul_neg (a b : k) : a * (-b) = -(a * b) := by
  rw [mul_comm, k_neg_mul, mul_comm]

private lemma k_neg_neg (a : k) : -(-a) = a := by
  have h := neg_add_cancel (-a)
  have h2 := congrArg (fun u => u + a) h
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
  exact h2

private lemma k_neg_zero : -(0 : k) = 0 := by
  have h := neg_add_cancel (0 : k)
  rw [add_zero] at h
  exact h

private lemma k_neg_add (a b : k) : -(a + b) = -a + -b := by
  rw [← k_neg_one_mul, mul_add, k_neg_one_mul, k_neg_one_mul]

private lemma k_add_neg_cancel (a : k) : a + -a = 0 := by
  rw [add_comm]; exact neg_add_cancel a

private lemma k_inv_mul_cancel {a : k} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm]; exact DivisionRing.mul_inv_cancel a ha

private lemma k_eq_zero_of_mul_eq_zero {a b : k} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  have h1 := congrArg (fun u => a⁻¹ * u) h
  rw [← mul_assoc, k_inv_mul_cancel ha, one_mul, k_mul_zero] at h1
  exact h1

private lemma k_natCast_zero : ((0 : Nat) : k) = 0 :=
  AddMonoidWithOne.natCast_zero

private lemma k_natCast_succ (n : Nat) : ((n + 1 : Nat) : k) = (n : k) + 1 :=
  AddMonoidWithOne.natCast_succ n

private lemma k_natCast_add (m n : Nat) : ((m + n : Nat) : k) = (m : k) + (n : k) := by
  induction n with
  | zero => rw [Nat.add_zero, k_natCast_zero, add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    change (((m + n) + 1 : Nat) : k) = (m : k) + ((n + 1 : Nat) : k)
    rw [k_natCast_succ, k_natCast_succ, ih, add_assoc]

private lemma k_natCast_mul (m n : Nat) : ((m * n : Nat) : k) = (m : k) * (n : k) := by
  induction n with
  | zero => rw [Nat.mul_zero, k_natCast_zero, k_mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, k_natCast_add, ih, k_natCast_succ, mul_add, mul_one]

private lemma k_intCast_neg_succ (n : Nat) :
    ((-(Int.ofNat n) : Int) : k) = -((n : Nat) : k) := by
  cases n with
  | zero =>
    have h0 : ((0 : Int) : k) = ((0 : Nat) : k) := AddGroupWithOne.intCast_ofNat 0
    change ((0 : Int) : k) = -((0 : Nat) : k)
    rw [h0, k_natCast_zero, k_neg_zero]
  | succ m =>
    exact AddGroupWithOne.intCast_negSucc m

private lemma koszulSign_sq (i : Nat) : koszulSign k i * koszulSign k i = 1 := by
  unfold koszulSign
  split
  · exact one_mul 1
  · rw [k_neg_one_mul, k_neg_neg]

private lemma koszulSign_succ (i : Nat) : koszulSign k (i + 1) = -(koszulSign k i) := by
  unfold koszulSign
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte, k_neg_neg]

private lemma koszulSign_add_succ (i : Nat) : koszulSign k i + koszulSign k (i + 1) = 0 := by
  rw [koszulSign_succ, k_add_neg_cancel]

private lemma koszulSign_mul (i j : Nat) :
    koszulSign k (i + j) = koszulSign k i * koszulSign k j := by
  unfold koszulSign
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
  · have hij : (i + j) % 2 = 0 := by omega
    simp only [hi, hj, hij, ↓reduceIte, one_mul]
  · have hij : (i + j) % 2 ≠ 0 := by omega
    simp only [hi, hj, hij, ↓reduceIte, one_mul]
  · have hij : (i + j) % 2 ≠ 0 := by omega
    simp only [hi, hj, hij, ↓reduceIte, mul_one]
  · have hij : (i + j) % 2 = 0 := by omega
    simp only [hi, hj, hij, ↓reduceIte, k_neg_one_mul, k_neg_neg]

-- Basic KVec lemmas
private lemma kvec_add_zero (V : KVec k) (x : V.carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private lemma kvec_add_neg_cancel (V : KVec k) (x : V.carrier) : V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.neg_add_cancel]

private lemma kvec_add_left_cancel (V : KVec k) {x y z : V.carrier}
    (h : V.add x y = V.add x z) : y = z := by
  have h1 := congrArg (V.add (V.neg x)) h
  rw [← V.add_assoc, ← V.add_assoc, V.neg_add_cancel, V.zero_add, V.zero_add] at h1
  exact h1

private lemma kvec_zero_smul (V : KVec k) (x : V.carrier) : V.smul (0 : k) x = V.zero := by
  have h := V.add_smul (0 : k) (0 : k) x
  rw [add_zero] at h
  have h1 := congrArg (V.add (V.neg (V.smul (0 : k) x))) h
  rw [V.neg_add_cancel, ← V.add_assoc, V.neg_add_cancel, V.zero_add] at h1
  exact h1.symm

private lemma kvec_smul_zero (V : KVec k) (a : k) : V.smul a V.zero = V.zero := by
  have h := V.smul_add a V.zero V.zero
  rw [V.zero_add] at h
  have h1 := congrArg (V.add (V.neg (V.smul a V.zero))) h
  rw [V.neg_add_cancel, ← V.add_assoc, V.neg_add_cancel, V.zero_add] at h1
  exact h1.symm

private lemma kvec_neg_eq_smul (V : KVec k) (x : V.carrier) : V.neg x = V.smul (-1 : k) x := by
  have h := V.add_smul (-1 : k) (1 : k) x
  rw [neg_add_cancel, kvec_zero_smul, V.one_smul] at h
  have h1 := congrArg (fun u => V.add u (V.neg x)) h
  rw [V.add_assoc, kvec_add_neg_cancel, kvec_add_zero, V.zero_add] at h1
  exact h1

private lemma kvec_neg_add (V : KVec k) (x y : V.carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  rw [kvec_neg_eq_smul, kvec_neg_eq_smul, kvec_neg_eq_smul, V.smul_add]

private lemma kvec_neg_neg (V : KVec k) (x : V.carrier) : V.neg (V.neg x) = x := by
  rw [kvec_neg_eq_smul, kvec_neg_eq_smul, ← V.mul_smul, k_neg_one_mul, k_neg_neg, V.one_smul]

private lemma kvec_neg_zero (V : KVec k) : V.neg V.zero = V.zero := by
  rw [kvec_neg_eq_smul, kvec_smul_zero]

private lemma kvec_smul_neg (V : KVec k) (a : k) (x : V.carrier) :
    V.smul a (V.neg x) = V.neg (V.smul a x) := by
  rw [kvec_neg_eq_smul, kvec_neg_eq_smul, ← V.mul_smul, ← V.mul_smul, mul_comm]

private lemma kvec_neg_smul (V : KVec k) (a : k) (x : V.carrier) :
    V.smul (-a) x = V.neg (V.smul a x) := by
  rw [← k_neg_one_mul a, V.mul_smul, ← kvec_neg_eq_smul]

private lemma kvec_sub_eq_zero (V : KVec k) {x y : V.carrier}
    (h : V.add x (V.neg y) = V.zero) : x = y := by
  have h1 := congrArg (fun u => V.add u y) h
  rw [V.add_assoc, V.neg_add_cancel, kvec_add_zero, V.zero_add] at h1
  exact h1

private lemma kvec_eq_of_sub_zero (V : KVec k) {x y : V.carrier} (h : x = y) :
    V.add x (V.neg y) = V.zero := by
  rw [h, kvec_add_neg_cancel]

private lemma kvec_add_four (V : KVec k) (a b c d : V.carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private lemma kvec_smul_eq_zero_iff (V : KVec k) {a : k} {x : V.carrier}
    (ha : a ≠ 0) (h : V.smul a x = V.zero) : x = V.zero := by
  have h1 := congrArg (V.smul a⁻¹) h
  rw [← V.mul_smul, k_inv_mul_cancel ha, V.one_smul, kvec_smul_zero] at h1
  exact h1

-- kVecFinSum lemmas
private lemma kvec_finSum_zero (V : KVec k) (N : Nat) :
    kVecFinSum V (fun _ : Fin N => V.zero) = V.zero := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change V.add (kVecFinSum V (fun _ : Fin N => V.zero)) V.zero = V.zero
    rw [ih, V.zero_add]

private lemma kvec_finSum_congr (V : KVec k) {N : Nat} {f g : Fin N → V.carrier}
    (h : ∀ i, f i = g i) : kVecFinSum V f = kVecFinSum V g := by
  congr 1; exact funext h

private lemma kvec_finSum_add (V : KVec k) {N : Nat} (f g : Fin N → V.carrier) :
    kVecFinSum V (fun i => V.add (f i) (g i)) = V.add (kVecFinSum V f) (kVecFinSum V g) := by
  induction N with
  | zero => exact (V.zero_add V.zero).symm
  | succ N ih =>
    change V.add (kVecFinSum V (fun i : Fin N => V.add (f i.castSucc) (g i.castSucc)))
        (V.add (f (Fin.last N)) (g (Fin.last N))) =
      V.add (V.add (kVecFinSum V (fun i : Fin N => f i.castSucc)) (f (Fin.last N)))
            (V.add (kVecFinSum V (fun i : Fin N => g i.castSucc)) (g (Fin.last N)))
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), kvec_add_four]

private lemma kvec_finSum_smul (V : KVec k) {N : Nat} (a : k) (f : Fin N → V.carrier) :
    kVecFinSum V (fun i => V.smul a (f i)) = V.smul a (kVecFinSum V f) := by
  induction N with
  | zero => exact (kvec_smul_zero V a).symm
  | succ N ih =>
    change V.add (kVecFinSum V (fun i : Fin N => V.smul a (f i.castSucc)))
        (V.smul a (f (Fin.last N))) =
      V.smul a (V.add (kVecFinSum V (fun i : Fin N => f i.castSucc)) (f (Fin.last N)))
    rw [ih (fun i => f i.castSucc), V.smul_add]

private lemma kvec_finSum_neg (V : KVec k) {N : Nat} (f : Fin N → V.carrier) :
    kVecFinSum V (fun i => V.neg (f i)) = V.neg (kVecFinSum V f) := by
  calc kVecFinSum V (fun i => V.neg (f i))
      = kVecFinSum V (fun i => V.smul (-1 : k) (f i)) :=
        kvec_finSum_congr V (fun i => kvec_neg_eq_smul V (f i))
    _ = V.smul (-1 : k) (kVecFinSum V f) := kvec_finSum_smul V (-1 : k) f
    _ = V.neg (kVecFinSum V f) := (kvec_neg_eq_smul V _).symm

private lemma kvec_finSum_single (V : KVec k) {N : Nat} (j : Fin N) (f : Fin N → V.carrier)
    (hf : ∀ i : Fin N, i ≠ j → f i = V.zero) :
    kVecFinSum V f = f j := by
  induction N with
  | zero => exact Fin.elim0 j
  | succ N ih =>
    change V.add (kVecFinSum V (fun i : Fin N => f i.castSucc)) (f (Fin.last N)) = f j
    by_cases hj : j = Fin.last N
    · subst hj
      have hz : kVecFinSum V (fun i : Fin N => f i.castSucc) = V.zero := by
        rw [kvec_finSum_congr V (fun i => hf i.castSucc (by
          intro h; have := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at this; omega))]
        exact kvec_finSum_zero V N
      rw [hz, V.zero_add]
    · have hjlt : j.val < N := by
        have h1 : j.val ≠ N := fun h => hj (Fin.ext h)
        omega
      let j' : Fin N := ⟨j.val, hjlt⟩
      have hlast : f (Fin.last N) = V.zero := hf (Fin.last N) (Ne.symm hj)
      rw [hlast, kvec_add_zero]
      have hsub := ih j' (fun i => f i.castSucc) (fun i hi =>
        hf i.castSucc (fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))))
      have hj'eq : j'.castSucc = j := Fin.ext rfl
      rw [hsub, hj'eq]

private lemma kvec_finSum_comm (V : KVec k) {M N : Nat} (f : Fin M → Fin N → V.carrier) :
    kVecFinSum V (fun i => kVecFinSum V (fun j => f i j)) =
    kVecFinSum V (fun j => kVecFinSum V (fun i => f i j)) := by
  induction M with
  | zero => exact (kvec_finSum_zero V N).symm
  | succ M ih =>
    change V.add (kVecFinSum V (fun i : Fin M => kVecFinSum V (fun j => f i.castSucc j)))
        (kVecFinSum V (fun j => f (Fin.last M) j)) = _
    rw [ih (fun i j => f i.castSucc j), ← kvec_finSum_add]
    rfl

-- KLinMap helpers
private lemma klin_map_zero {V W : KVec k} (f : KLinMap V W) : f.toFun V.zero = W.zero := by
  have h := f.map_smul (0 : k) V.zero
  rw [kvec_zero_smul, kvec_zero_smul] at h
  exact h

private lemma klin_map_neg {V W : KVec k} (f : KLinMap V W) (x : V.carrier) :
    f.toFun (V.neg x) = W.neg (f.toFun x) := by
  rw [kvec_neg_eq_smul, f.map_smul, ← kvec_neg_eq_smul]

private lemma klin_map_finSum {V W : KVec k} (f : KLinMap V W) {N : Nat}
    (g : Fin N → V.carrier) :
    f.toFun (kVecFinSum V g) = kVecFinSum W (fun i => f.toFun (g i)) := by
  induction N with
  | zero => exact klin_map_zero f
  | succ N ih =>
    change f.toFun (V.add (kVecFinSum V (fun i : Fin N => g i.castSucc)) (g (Fin.last N))) =
      W.add (kVecFinSum W (fun i : Fin N => f.toFun (g i.castSucc))) (f.toFun (g (Fin.last N)))
    rw [f.map_add, ih (fun i => g i.castSucc)]

private def klin_comp {U V W : KVec k} (g : KLinMap V W) (f : KLinMap U V) : KLinMap U W where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul a x := by rw [f.map_smul, g.map_smul]

private def klin_zero (V W : KVec k) : KLinMap V W where
  toFun _ := W.zero
  map_add _ _ := (W.zero_add W.zero).symm
  map_smul a _ := (kvec_smul_zero W a).symm

private lemma klin_ext {V W : KVec k} {f g : KLinMap V W}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact funext h

-- KLinEquiv helpers
private def kequiv_refl (V : KVec k) : KLinEquiv V V where
  toLin := KLinMap.id V
  invLin := KLinMap.id V
  left_inv _ := rfl
  right_inv _ := rfl

private def kequiv_symm {V W : KVec k} (e : KLinEquiv V W) : KLinEquiv W V where
  toLin := e.invLin
  invLin := e.toLin
  left_inv := e.right_inv
  right_inv := e.left_inv

private def kequiv_trans {U V W : KVec k} (e₁ : KLinEquiv U V) (e₂ : KLinEquiv V W) :
    KLinEquiv U W where
  toLin := klin_comp e₂.toLin e₁.toLin
  invLin := klin_comp e₁.invLin e₂.invLin
  left_inv x := by change e₁.invLin.toFun (e₂.invLin.toFun (e₂.toLin.toFun (e₁.toLin.toFun x))) = x
                   rw [e₂.left_inv, e₁.left_inv]
  right_inv y := by change e₂.toLin.toFun (e₁.toLin.toFun (e₁.invLin.toFun (e₂.invLin.toFun y))) = y
                    rw [e₁.right_inv, e₂.right_inv]

private lemma kequiv_bijective {V W : KVec k} (e : KLinEquiv V W) :
    IsBijective e.toLin.toFun :=
  ⟨fun x₁ x₂ h => by
    have h1 := congrArg e.invLin.toFun h
    rw [e.left_inv, e.left_inv] at h1; exact h1,
   fun y => ⟨e.invLin.toFun y, e.right_inv y⟩⟩

private noncomputable def kequiv_of_bijective {V W : KVec k} (f : KLinMap V W)
    (hf : IsBijective f.toFun) : KLinEquiv V W :=
  let g : W.carrier → V.carrier := fun y => Classical.choose (hf.2 y)
  have hg : ∀ y, f.toFun (g y) = y := fun y => Classical.choose_spec (hf.2 y)
  have hfg : ∀ x, g (f.toFun x) = x := fun x => hf.1 _ _ (hg (f.toFun x))
  { toLin := f
    invLin :=
      { toFun := g
        map_add := fun y₁ y₂ => hf.1 _ _ (by rw [hg, f.map_add, hg, hg])
        map_smul := fun a y => hf.1 _ _ (by rw [hg, f.map_smul, hg]) }
    left_inv := hfg
    right_inv := hg }

private lemma isBijective_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hg : IsBijective g) (hf : IsBijective f) : IsBijective (fun x => g (f x)) :=
  ⟨fun _ _ h => hf.1 _ _ (hg.1 _ _ h),
   fun z => by
     rcases hg.2 z with ⟨y, rfl⟩
     rcases hf.2 y with ⟨x, rfl⟩
     exact ⟨x, rfl⟩⟩

private lemma isBijective_of_left_right {α β : Type} {f : α → β} {g : β → α}
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : IsBijective f :=
  ⟨fun x₁ x₂ h => by have := congrArg g h; rw [hl, hl] at this; exact this,
   fun y => ⟨g y, hr y⟩⟩

-- Quotient helper: two elements have equal class iff their difference is in W
private lemma kquot_mk_eq_iff {V : KVec k} {W : KSubspace V} {x y : V.carrier} :
    (Quot.mk (KQuotRel W) x : (KQuotient V W).carrier) = Quot.mk (KQuotRel W) y ↔
    W.mem (V.add x (V.neg y)) := by
  constructor
  · intro h
    let P : (KQuotient V W).carrier → Prop :=
      Quot.lift (fun z => W.mem (V.add x (V.neg z))) (fun a b hab => propext ⟨fun hxa => by
        have h1 := W.add_mem hxa hab
        rw [V.add_assoc, ← V.add_assoc (V.neg a) a, V.neg_add_cancel, V.zero_add] at h1
        exact h1, fun hxb => by
        have hba : W.mem (V.add b (V.neg a)) := by
          have h1 := W.smul_mem (-1 : k) hab
          rw [← kvec_neg_eq_smul, kvec_neg_add, kvec_neg_neg, V.add_comm] at h1
          exact h1
        have h1 := W.add_mem hxb hba
        rw [V.add_assoc, ← V.add_assoc (V.neg b) b, V.neg_add_cancel, V.zero_add] at h1
        exact h1⟩)
    have hPx : P (Quot.mk (KQuotRel W) x) := by
      change W.mem (V.add x (V.neg x)); rw [kvec_add_neg_cancel]; exact W.zero_mem
    rw [h] at hPx
    exact hPx
  · intro h
    exact Quot.sound h

-- Tensor product lemmas
private lemma pureTensor_add_left {V W : KVec k} (v₁ v₂ : V.carrier) (w : W.carrier) :
    pureTensor (V.add v₁ v₂) w = (KTensor V W).add (pureTensor v₁ w) (pureTensor v₂ w) :=
  Quot.sound (TensorRel.pure_add_left v₁ v₂ w)

private lemma pureTensor_add_right {V W : KVec k} (v : V.carrier) (w₁ w₂ : W.carrier) :
    pureTensor v (W.add w₁ w₂) = (KTensor V W).add (pureTensor v w₁) (pureTensor v w₂) :=
  Quot.sound (TensorRel.pure_add_right v w₁ w₂)

private lemma pureTensor_smul_left {V W : KVec k} (a : k) (v : V.carrier) (w : W.carrier) :
    pureTensor (V.smul a v) w = (KTensor V W).smul a (pureTensor v w) :=
  Quot.sound (TensorRel.pure_smul_left a v w)

private lemma pureTensor_smul_right {V W : KVec k} (a : k) (v : V.carrier) (w : W.carrier) :
    pureTensor v (W.smul a w) = (KTensor V W).smul a (pureTensor v w) :=
  Quot.sound (TensorRel.pure_smul_right a v w)

private lemma pureTensor_zero_left {V W : KVec k} (w : W.carrier) :
    pureTensor V.zero w = (KTensor V W).zero := by
  rw [← kvec_zero_smul V V.zero, pureTensor_smul_left, kvec_zero_smul]

private lemma pureTensor_zero_right {V W : KVec k} (v : V.carrier) :
    pureTensor v W.zero = (KTensor V W).zero := by
  rw [← kvec_zero_smul W W.zero, pureTensor_smul_right, kvec_zero_smul]

private lemma ktensor_ext {V W U : KVec k} {f g : KLinMap (KTensor V W) U}
    (h : ∀ v w, f.toFun (pureTensor v w) = g.toFun (pureTensor v w)) : f = g := by
  apply klin_ext
  intro x
  induction x using Quot.ind with
  | _ t =>
    induction t with
    | zero => exact (klin_map_zero f).trans (klin_map_zero g).symm
    | pure v w => exact h v w
    | add a b iha ihb =>
      let qa : (KTensor V W).carrier := Quot.mk (TensorRel V W) a
      let qb : (KTensor V W).carrier := Quot.mk (TensorRel V W) b
      change f.toFun ((KTensor V W).add qa qb) = g.toFun ((KTensor V W).add qa qb)
      rw [f.map_add, g.map_add, iha, ihb]
    | neg a iha =>
      let qa : (KTensor V W).carrier := Quot.mk (TensorRel V W) a
      change f.toFun ((KTensor V W).neg qa) = g.toFun ((KTensor V W).neg qa)
      rw [klin_map_neg f, klin_map_neg g, iha]
    | smul r a iha =>
      let qa : (KTensor V W).carrier := Quot.mk (TensorRel V W) a
      change f.toFun ((KTensor V W).smul r qa) = g.toFun ((KTensor V W).smul r qa)
      rw [f.map_smul, g.map_smul, iha]

private lemma ktensor_map_pure {V₁ V₂ W₁ W₂ : KVec k}
    (f : KLinMap V₁ V₂) (g : KLinMap W₁ W₂) (v : V₁.carrier) (w : W₁.carrier) :
    (KTensor.map f g).toFun (pureTensor v w) = pureTensor (f.toFun v) (g.toFun w) := rfl

private lemma ktensor_map_comp {V₁ V₂ V₃ W₁ W₂ W₃ : KVec k}
    (f₂ : KLinMap V₂ V₃) (f₁ : KLinMap V₁ V₂)
    (g₂ : KLinMap W₂ W₃) (g₁ : KLinMap W₁ W₂) :
    klin_comp (KTensor.map f₂ g₂) (KTensor.map f₁ g₁) =
    KTensor.map (klin_comp f₂ f₁) (klin_comp g₂ g₁) := by
  apply ktensor_ext; intro v w; rfl

private lemma ktensor_map_id (V W : KVec k) :
    KTensor.map (KLinMap.id V) (KLinMap.id W) = KLinMap.id (KTensor V W) := by
  apply ktensor_ext; intro v w; rfl

private def ktensor_equiv {V₁ V₂ W₁ W₂ : KVec k}
    (e₁ : KLinEquiv V₁ V₂) (e₂ : KLinEquiv W₁ W₂) :
    KLinEquiv (KTensor V₁ W₁) (KTensor V₂ W₂) where
  toLin := KTensor.map e₁.toLin e₂.toLin
  invLin := KTensor.map e₁.invLin e₂.invLin
  left_inv x := by
    have h : klin_comp (KTensor.map e₁.invLin e₂.invLin) (KTensor.map e₁.toLin e₂.toLin) =
        KLinMap.id (KTensor V₁ W₁) := by
      apply ktensor_ext; intro v w
      change pureTensor (e₁.invLin.toFun (e₁.toLin.toFun v)) (e₂.invLin.toFun (e₂.toLin.toFun w)) = _
      rw [e₁.left_inv, e₂.left_inv]; rfl
    exact congrArg (fun φ => φ.toFun x) h
  right_inv y := by
    have h : klin_comp (KTensor.map e₁.toLin e₂.toLin) (KTensor.map e₁.invLin e₂.invLin) =
        KLinMap.id (KTensor V₂ W₂) := by
      apply ktensor_ext; intro v w
      change pureTensor (e₁.toLin.toFun (e₁.invLin.toFun v)) (e₂.toLin.toFun (e₂.invLin.toFun w)) = _
      rw [e₁.right_inv, e₂.right_inv]; rfl
    exact congrArg (fun φ => φ.toFun y) h

private lemma ktensor_map_add_left {V₁ V₂ W₁ W₂ : KVec k}
    (f₁ f₂ : KLinMap V₁ V₂) (g : KLinMap W₁ W₂) (x : (KTensor V₁ W₁).carrier) :
    (KTensor.map ⟨fun v => V₂.add (f₁.toFun v) (f₂.toFun v),
      fun v₁ v₂ => by rw [f₁.map_add, f₂.map_add, kvec_add_four],
      fun a v => by rw [f₁.map_smul, f₂.map_smul, V₂.smul_add]⟩ g).toFun x =
    (KTensor V₂ W₂).add ((KTensor.map f₁ g).toFun x) ((KTensor.map f₂ g).toFun x) := by
  let lhs : KLinMap (KTensor V₁ W₁) (KTensor V₂ W₂) :=
    KTensor.map ⟨fun v => V₂.add (f₁.toFun v) (f₂.toFun v),
      fun v₁ v₂ => by rw [f₁.map_add, f₂.map_add, kvec_add_four],
      fun a v => by rw [f₁.map_smul, f₂.map_smul, V₂.smul_add]⟩ g
  let rhs : KLinMap (KTensor V₁ W₁) (KTensor V₂ W₂) :=
    ⟨fun t => (KTensor V₂ W₂).add ((KTensor.map f₁ g).toFun t) ((KTensor.map f₂ g).toFun t),
     fun t₁ t₂ => by rw [(KTensor.map f₁ g).map_add, (KTensor.map f₂ g).map_add, kvec_add_four],
     fun a t => by rw [(KTensor.map f₁ g).map_smul, (KTensor.map f₂ g).map_smul, (KTensor V₂ W₂).smul_add]⟩
  have h : lhs = rhs := by
    apply ktensor_ext; intro v w
    exact pureTensor_add_left (f₁.toFun v) (f₂.toFun v) (g.toFun w)
  exact congrArg (fun φ => φ.toFun x) h

private lemma ktensor_map_add_right {V₁ V₂ W₁ W₂ : KVec k}
    (f : KLinMap V₁ V₂) (g₁ g₂ : KLinMap W₁ W₂) (x : (KTensor V₁ W₁).carrier) :
    (KTensor.map f ⟨fun w => W₂.add (g₁.toFun w) (g₂.toFun w),
      fun w₁ w₂ => by rw [g₁.map_add, g₂.map_add, kvec_add_four],
      fun a w => by rw [g₁.map_smul, g₂.map_smul, W₂.smul_add]⟩).toFun x =
    (KTensor V₂ W₂).add ((KTensor.map f g₁).toFun x) ((KTensor.map f g₂).toFun x) := by
  let lhs : KLinMap (KTensor V₁ W₁) (KTensor V₂ W₂) :=
    KTensor.map f ⟨fun w => W₂.add (g₁.toFun w) (g₂.toFun w),
      fun w₁ w₂ => by rw [g₁.map_add, g₂.map_add, kvec_add_four],
      fun a w => by rw [g₁.map_smul, g₂.map_smul, W₂.smul_add]⟩
  let rhs : KLinMap (KTensor V₁ W₁) (KTensor V₂ W₂) :=
    ⟨fun t => (KTensor V₂ W₂).add ((KTensor.map f g₁).toFun t) ((KTensor.map f g₂).toFun t),
     fun t₁ t₂ => by rw [(KTensor.map f g₁).map_add, (KTensor.map f g₂).map_add, kvec_add_four],
     fun a t => by rw [(KTensor.map f g₁).map_smul, (KTensor.map f g₂).map_smul, (KTensor V₂ W₂).smul_add]⟩
  have h : lhs = rhs := by
    apply ktensor_ext; intro v w
    exact pureTensor_add_right (f.toFun v) (g₁.toFun w) (g₂.toFun w)
  exact congrArg (fun φ => φ.toFun x) h

private lemma ktensor_map_zero_left {V₁ V₂ W₁ W₂ : KVec k} (g : KLinMap W₁ W₂)
    (x : (KTensor V₁ W₁).carrier) :
    (KTensor.map (klin_zero V₁ V₂) g).toFun x = (KTensor V₂ W₂).zero := by
  have h : KTensor.map (klin_zero V₁ V₂) g = klin_zero (KTensor V₁ W₁) (KTensor V₂ W₂) := by
    apply ktensor_ext; intro _ w; exact pureTensor_zero_left (g.toFun w)
  exact congrArg (fun φ => φ.toFun x) h

private lemma ktensor_map_zero_right {V₁ V₂ W₁ W₂ : KVec k} (f : KLinMap V₁ V₂)
    (x : (KTensor V₁ W₁).carrier) :
    (KTensor.map f (klin_zero W₁ W₂)).toFun x = (KTensor V₂ W₂).zero := by
  have h : KTensor.map f (klin_zero W₁ W₂) = klin_zero (KTensor V₁ W₁) (KTensor V₂ W₂) := by
    apply ktensor_ext; intro v _; exact pureTensor_zero_right (f.toFun v)
  exact congrArg (fun φ => φ.toFun x) h

-- Subspace complement via Bourbaki-Witt fixed point theorem on subspaces disjoint from W
private def SubDisj {V : KVec k} (W : KSubspace V) : Type :=
  { U : KSubspace V // ∀ x, W.mem x → U.mem x → x = V.zero }

private def subDisjLe {V : KVec k} {W : KSubspace V} (U₁ U₂ : SubDisj W) : Prop :=
  ∀ x, U₁.1.mem x → U₂.1.mem x

private lemma subDisj_ext {V : KVec k} {W : KSubspace V} {U₁ U₂ : SubDisj W}
    (h1 : subDisjLe U₁ U₂) (h2 : subDisjLe U₂ U₁) : U₁ = U₂ := by
  cases U₁ with | mk u₁ p₁ =>
  cases U₂ with | mk u₂ p₂ =>
  have hu : u₁ = u₂ := by
    cases u₁; cases u₂; congr 1; funext x; exact propext ⟨h1 x, h2 x⟩
  subst hu; rfl

private def IsSubChain {V : KVec k} {W : KSubspace V} (C : SubDisj W → Prop) : Prop :=
  ∀ U₁ U₂, C U₁ → C U₂ → subDisjLe U₁ U₂ ∨ subDisjLe U₂ U₁

private def subChainUnion {V : KVec k} {W : KSubspace V} (C : SubDisj W → Prop)
    (hC : IsSubChain C) : SubDisj W :=
  ⟨{ mem := fun x => x = V.zero ∨ ∃ U, C U ∧ U.1.mem x
     zero_mem := Or.inl rfl
     add_mem := fun {x y} hx hy => by
       rcases hx with rfl | ⟨U₁, hU₁, hx₁⟩
       · rw [V.zero_add]; exact hy
       · rcases hy with rfl | ⟨U₂, hU₂, hy₂⟩
         · rw [kvec_add_zero]; exact Or.inr ⟨U₁, hU₁, hx₁⟩
         · rcases hC U₁ U₂ hU₁ hU₂ with h12 | h21
           · exact Or.inr ⟨U₂, hU₂, U₂.1.add_mem (h12 x hx₁) hy₂⟩
           · exact Or.inr ⟨U₁, hU₁, U₁.1.add_mem hx₁ (h21 y hy₂)⟩
     smul_mem := fun a {x} hx => by
       rcases hx with rfl | ⟨U, hU, hxU⟩
       · left; exact kvec_smul_zero V a
       · exact Or.inr ⟨U, hU, U.1.smul_mem a hxU⟩ },
   fun x hxW hxU => by
     rcases hxU with rfl | ⟨U, _, hxU⟩
     · rfl
     · exact U.2 x hxW hxU⟩

private lemma subChainUnion_ub {V : KVec k} {W : KSubspace V} {C : SubDisj W → Prop}
    (hC : IsSubChain C) {U : SubDisj W} (hU : C U) : subDisjLe U (subChainUnion C hC) :=
  fun _ hx => Or.inr ⟨U, hU, hx⟩

private lemma subChainUnion_lub {V : KVec k} {W : KSubspace V} {C : SubDisj W → Prop}
    (hC : IsSubChain C) {B : SubDisj W} (hB : ∀ U, C U → subDisjLe U B) :
    subDisjLe (subChainUnion C hC) B := by
  intro x hx
  rcases hx with rfl | ⟨U, hU, hxU⟩
  · exact B.1.zero_mem
  · exact hB U hU x hxU

private def subAddLine {V : KVec k} {W : KSubspace V} (U : SubDisj W) (v : V.carrier)
    (hv : ∀ w u, W.mem w → U.1.mem u → V.add w u ≠ v) : SubDisj W :=
  ⟨{ mem := fun x => ∃ u, U.1.mem u ∧ ∃ a : k, x = V.add u (V.smul a v)
     zero_mem := ⟨V.zero, U.1.zero_mem, 0, by rw [kvec_zero_smul, V.zero_add]⟩
     add_mem := fun {x y} hx hy => by
       rcases hx with ⟨u₁, hu₁, a₁, rfl⟩
       rcases hy with ⟨u₂, hu₂, a₂, rfl⟩
       exact ⟨V.add u₁ u₂, U.1.add_mem hu₁ hu₂, a₁ + a₂, by
         rw [V.add_smul, kvec_add_four]⟩
     smul_mem := fun r {x} hx => by
       rcases hx with ⟨u, hu, a, rfl⟩
       exact ⟨V.smul r u, U.1.smul_mem r hu, r * a, by
         rw [V.smul_add, V.mul_smul]⟩ },
   fun x hxW hxU => by
     rcases hxU with ⟨u, hu, a, rfl⟩
     by_cases ha : a = 0
     · subst ha
       rw [kvec_zero_smul, kvec_add_zero] at hxW ⊢
       exact U.2 u hxW hu
     · exfalso
       have h1 : V.add (V.smul a⁻¹ (V.add u (V.smul a v))) (V.smul (-a⁻¹) u) = v := by
         rw [V.smul_add, ← V.mul_smul, k_inv_mul_cancel ha, V.one_smul,
             kvec_neg_smul, V.add_comm (V.smul a⁻¹ u) v, V.add_assoc,
             kvec_add_neg_cancel, kvec_add_zero]
       exact hv _ _ (W.smul_mem a⁻¹ hxW) (U.1.smul_mem (-a⁻¹) hu) h1⟩

private theorem exists_complement {V : KVec k} (W : KSubspace V) :
    ∃ W' : KSubspace V,
      (∀ x, W.mem x → W'.mem x → x = V.zero) ∧
      (∀ v : V.carrier, ∃ w w', W.mem w ∧ W'.mem w' ∧ v = V.add w w') := by
  apply Classical.byContradiction; intro hno
  have hstep : ∀ U : SubDisj W, ∃ U' : SubDisj W, subDisjLe U U' ∧ U ≠ U' := by
    intro U
    have hnotSpan : ¬ (∀ v : V.carrier, ∃ w u, W.mem w ∧ U.1.mem u ∧ v = V.add w u) :=
      fun h => hno ⟨U.1, U.2, h⟩
    have hv : ∃ v : V.carrier, ∀ w u, W.mem w → U.1.mem u → V.add w u ≠ v := by
      apply Classical.byContradiction; intro hall
      apply hnotSpan
      intro v
      apply Classical.byContradiction; intro hnv
      apply hall
      refine ⟨v, fun w u hw hu heq => hnv ⟨w, u, hw, hu, heq.symm⟩⟩
    rcases hv with ⟨v, hv⟩
    refine ⟨subAddLine U v hv, ?_, ?_⟩
    · intro x hx
      exact ⟨x, hx, 0, by rw [kvec_zero_smul, kvec_add_zero]⟩
    · intro heq
      have hvin : (subAddLine U v hv).1.mem v :=
        ⟨V.zero, U.1.zero_mem, 1, by rw [V.zero_add, V.one_smul]⟩
      rw [← heq] at hvin
      exact hv V.zero v W.zero_mem hvin (V.zero_add v)
  let f : SubDisj W → SubDisj W := fun U => Classical.choose (hstep U)
  have hf_le : ∀ U, subDisjLe U (f U) := fun U => (Classical.choose_spec (hstep U)).1
  have hf_ne : ∀ U, U ≠ f U := fun U => (Classical.choose_spec (hstep U)).2
  let IsTower : (SubDisj W → Prop) → Prop := fun T =>
    (∀ U, T U → T (f U)) ∧
    (∀ C, ∀ (hC : IsSubChain C), (∀ U, C U → T U) → T (subChainUnion C hC))
  let T₀ : SubDisj W → Prop := fun U => ∀ T, IsTower T → T U
  have hT₀_tower : IsTower T₀ :=
    ⟨fun U hU T hT => hT.1 U (hU T hT),
     fun C hC hCT T hT => hT.2 C hC (fun U hU => hCT U hU T hT)⟩
  let Extreme : SubDisj W → Prop := fun U =>
    T₀ U ∧ ∀ Y, T₀ Y → subDisjLe Y U → Y = U ∨ subDisjLe (f Y) U
  have hExt_comp : ∀ U, Extreme U → ∀ Y, T₀ Y → subDisjLe Y U ∨ subDisjLe (f U) Y := by
    intro U hU
    let A : SubDisj W → Prop := fun Y => T₀ Y ∧ (subDisjLe Y U ∨ subDisjLe (f U) Y)
    have hA : IsTower A := by
      refine ⟨fun Y hY => ⟨hT₀_tower.1 Y hY.1, ?_⟩,
              fun C hC hCA => ⟨hT₀_tower.2 C hC (fun Y hY => (hCA Y hY).1), ?_⟩⟩
      · rcases hY.2 with hYU | hfUY
        · rcases hU.2 Y hY.1 hYU with rfl | hfYU
          · exact Or.inr (fun _ hx => hx)
          · exact Or.inl hfYU
        · exact Or.inr (fun x hx => hf_le Y x (hfUY x hx))
      · by_cases hall : ∀ Y, C Y → subDisjLe Y U
        · exact Or.inl (subChainUnion_lub hC hall)
        · right
          have hex : ∃ Y, C Y ∧ ¬ subDisjLe Y U := by
            apply Classical.byContradiction; intro hn; apply hall; intro Y hY
            apply Classical.byContradiction; intro hnl; exact hn ⟨Y, hY, hnl⟩
          rcases hex with ⟨Y, hYC, hYnl⟩
          have hfUY : subDisjLe (f U) Y := by
            rcases (hCA Y hYC).2 with hYU | hfUY
            · exact False.elim (hYnl hYU)
            · exact hfUY
          exact fun x hx => subChainUnion_ub hC hYC x (hfUY x hx)
    intro Y hY
    exact (hY A hA).2
  have hExt_tower : IsTower Extreme := by
    refine ⟨?_, ?_⟩
    · intro U hU
      refine ⟨hT₀_tower.1 U hU.1, fun Y hY hYfU => ?_⟩
      rcases hExt_comp U hU Y hY with hYU | hfUY
      · rcases hU.2 Y hY hYU with rfl | hfYU
        · exact Or.inr (fun _ hx => hx)
        · exact Or.inr (fun x hx => hf_le U x (hfYU x hx))
      · exact Or.inl (subDisj_ext hYfU hfUY)
    · intro C hC hCE
      let M := subChainUnion C hC
      refine ⟨hT₀_tower.2 C hC (fun U hU => (hCE U hU).1), fun Y hY hYM => ?_⟩
      by_cases hall : ∀ U, C U → subDisjLe (f U) Y
      · left
        apply subDisj_ext hYM
        exact subChainUnion_lub hC (fun U hU x hx => hall U hU x (hf_le U x hx))
      · have hex : ∃ U, C U ∧ ¬ subDisjLe (f U) Y := by
          apply Classical.byContradiction; intro hn; apply hall; intro U hU
          apply Classical.byContradiction; intro hnl; exact hn ⟨U, hU, hnl⟩
        rcases hex with ⟨U, hUC, hUnl⟩
        have hYU : subDisjLe Y U := by
          rcases hExt_comp U (hCE U hUC) Y hY with hYU | hfUY
          · exact hYU
          · exact False.elim (hUnl hfUY)
        rcases (hCE U hUC).2 Y hY hYU with rfl | hfYU
        · by_cases htop : ∀ U', C U' → subDisjLe U' Y
          · exact Or.inl (subDisj_ext hYM (subChainUnion_lub hC htop))
          · right
            have hex2 : ∃ U', C U' ∧ ¬ subDisjLe U' Y := by
              apply Classical.byContradiction; intro hn; apply htop; intro U' hU'
              apply Classical.byContradiction; intro hnl; exact hn ⟨U', hU', hnl⟩
            rcases hex2 with ⟨U', hU'C, hU'nl⟩
            have hYU' : subDisjLe Y U' := by
              rcases hC Y U' hUC hU'C with h1 | h2
              · exact h1
              · exact False.elim (hU'nl h2)
            have hYneU' : Y ≠ U' := fun h => hU'nl (by rw [h]; exact fun _ hx => hx)
            rcases (hCE U' hU'C).2 Y hY hYU' with heq | hfYU'
            · exact False.elim (hYneU' heq)
            · exact fun x hx => subChainUnion_ub hC hU'C x (hfYU' x hx)
        · exact Or.inr (fun x hx => subChainUnion_ub hC hUC x (hfYU x hx))
  have hT₀_chain : IsSubChain T₀ := by
    intro U₁ U₂ h₁ h₂
    rcases hExt_comp U₁ (h₁ Extreme hExt_tower) U₂ h₂ with h21 | hf12
    · exact Or.inr h21
    · exact Or.inl (fun x hx => hf12 x (hf_le U₁ x hx))
  let M := subChainUnion T₀ hT₀_chain
  have hMT₀ : T₀ M := hT₀_tower.2 T₀ hT₀_chain (fun _ h => h)
  have hfMT₀ : T₀ (f M) := hT₀_tower.1 M hMT₀
  have hfM_le_M : subDisjLe (f M) M := subChainUnion_ub hT₀_chain hfMT₀
  exact hf_ne M (subDisj_ext (hf_le M) hfM_le_M)

end LinAlg

/-! ### Section 2: Strong Deformation Retraction `C ≃ H(C)` and Part 1 (Universal Künneth) -/

section Kunneth

variable {k : Type} [Field k]

-- Zero-differential cohomology complex H•(C)
private def cohomComplex (C : CochainComplex k) : CochainComplex k where
  obj n := Cohomology C n
  d n := klin_zero (Cohomology C n) (Cohomology C (n + 1))
  d_comp_d _ _ := rfl

-- For a zero-differential complex, Cohomology is canonically isomorphic to the underlying KVec
private def cohomOfZeroDiff (C : CochainComplex k)
    (hd : ∀ n x, (C.d n).toFun x = (C.obj (n + 1)).zero) (n : Nat) :
    KLinEquiv (C.obj n) (Cohomology C n) where
  toLin :=
    { toFun := fun x => cohomClass ⟨x, hd n x⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  invLin :=
    { toFun := Quot.lift (fun z => z.1) (fun x y h => by
        have hzero : (C.obj n).add x.1 ((C.obj n).neg y.1) = (C.obj n).zero := by
          cases n with
          | zero => exact h
          | succ m =>
            rcases h with ⟨u, hu⟩
            dsimp only [KSubspace.toKVec] at hu
            rw [← hu, hd m u]
        exact kvec_sub_eq_zero (C.obj n) hzero)
      map_add := fun x y => by
        induction x using Quot.ind with | _ _ =>
        induction y using Quot.ind with | _ _ => rfl
      map_smul := fun _ x => by
        induction x using Quot.ind with | _ _ => rfl }
  left_inv _ := rfl
  right_inv q := by
    induction q using Quot.ind with | _ z => rfl

-- Cochain map composition and identity
private def cochainMap_id (C : CochainComplex k) : CochainMap C C where
  f n := KLinMap.id (C.obj n)
  comm _ _ := rfl

private def cochainMap_comp {C D E : CochainComplex k}
    (ψ : CochainMap D E) (φ : CochainMap C D) : CochainMap C E where
  f n := klin_comp (ψ.f n) (φ.f n)
  comm n x := by
    change (E.d n).toFun ((ψ.f n).toFun ((φ.f n).toFun x)) =
      (ψ.f (n + 1)).toFun ((φ.f (n + 1)).toFun ((C.d n).toFun x))
    rw [ψ.comm, φ.comm]

private lemma onCohomology_id (C : CochainComplex k) (n : Nat) :
    (cochainMap_id C).onCohomology n = KLinMap.id (Cohomology C n) := by
  apply klin_ext
  intro q
  induction q using Quot.ind with | _ z => rfl

private lemma onCohomology_comp {C D E : CochainComplex k}
    (ψ : CochainMap D E) (φ : CochainMap C D) (n : Nat) :
    (cochainMap_comp ψ φ).onCohomology n =
    klin_comp (ψ.onCohomology n) (φ.onCohomology n) := by
  apply klin_ext
  intro q
  induction q using Quot.ind with | _ z => rfl

-- Cochain homotopy implies equal maps on cohomology
private structure CochainHomotopy {C D : CochainComplex k} (φ ψ : CochainMap C D) where
  h : ∀ n : Nat, KLinMap (C.obj (n + 1)) (D.obj n)
  homotopy_zero : ∀ x : (C.obj 0).carrier,
    (D.obj 0).add ((φ.f 0).toFun x) ((D.obj 0).neg ((ψ.f 0).toFun x)) =
      (h 0).toFun ((C.d 0).toFun x)
  homotopy_succ : ∀ (n : Nat) (x : (C.obj (n + 1)).carrier),
    (D.obj (n + 1)).add ((φ.f (n + 1)).toFun x) ((D.obj (n + 1)).neg ((ψ.f (n + 1)).toFun x)) =
      (D.obj (n + 1)).add ((D.d n).toFun ((h n).toFun x))
                          ((h (n + 1)).toFun ((C.d (n + 1)).toFun x))

private lemma onCohomology_eq_of_homotopy {C D : CochainComplex k}
    {φ ψ : CochainMap C D} (H : CochainHomotopy φ ψ) (n : Nat) :
    φ.onCohomology n = ψ.onCohomology n := by
  apply klin_ext
  intro q
  induction q using Quot.ind with | _ z =>
  apply Quot.sound
  cases n with
  | zero =>
    change (D.obj 0).add ((φ.f 0).toFun z.1) ((D.obj 0).neg ((ψ.f 0).toFun z.1)) = (D.obj 0).zero
    rw [H.homotopy_zero z.1, z.2, klin_map_zero]
  | succ m =>
    refine ⟨(H.h m).toFun z.1, ?_⟩
    change (D.d m).toFun ((H.h m).toFun z.1) =
      (D.obj (m + 1)).add ((φ.f (m + 1)).toFun z.1) ((D.obj (m + 1)).neg ((ψ.f (m + 1)).toFun z.1))
    rw [H.homotopy_succ m z.1, z.2, klin_map_zero, kvec_add_zero]

private lemma cochainEquiv_isQuasiIso {C D : CochainComplex k} (e : CochainEquiv C D) :
    IsQuasiIso e.toMap := by
  intro n
  refine isBijective_of_left_right (g := (e.invMap.onCohomology n).toFun) ?_ ?_
  · intro q
    have h1 : cochainMap_comp e.invMap e.toMap = cochainMap_id C := by
      cases e with | mk tm im li _ =>
      dsimp only [cochainMap_comp, cochainMap_id]
      congr 1; funext m; apply klin_ext; intro x; exact li m x
    have h2 := congrArg (fun (χ : CochainMap C C) => (χ.onCohomology n).toFun q) h1
    rw [onCohomology_comp, onCohomology_id] at h2
    exact h2
  · intro q
    have h1 : cochainMap_comp e.toMap e.invMap = cochainMap_id D := by
      cases e with | mk tm im _ ri =>
      dsimp only [cochainMap_comp, cochainMap_id]
      congr 1; funext m; apply klin_ext; intro y; exact ri m y
    have h2 := congrArg (fun (χ : CochainMap D D) => (χ.onCohomology n).toFun q) h1
    rw [onCohomology_comp, onCohomology_id] at h2
    exact h2

-- Strong deformation retraction of any cochain complex C onto its cohomology complex H•(C)
private structure StrongDeformRetract (C : CochainComplex k) where
  ι : CochainMap (cohomComplex C) C
  π : CochainMap C (cohomComplex C)
  h : ∀ n : Nat, KLinMap (C.obj (n + 1)) (C.obj n)
  π_comp_ι : ∀ n x, (π.f n).toFun ((ι.f n).toFun x) = x
  ι_is_cocycle : ∀ n q, (C.d n).toFun ((ι.f n).toFun q) = (C.obj (n + 1)).zero
  ι_class : ∀ n (z : (cocycles C n).toKVec.carrier),
    cohomClass ⟨(ι.f n).toFun (cohomClass z), ι_is_cocycle n (cohomClass z)⟩ = cohomClass z
  π_on_cocycle : ∀ n (z : (cocycles C n).toKVec.carrier),
    (π.f n).toFun z.1 = cohomClass z
  homotopy_zero : ∀ x : (C.obj 0).carrier,
    (C.obj 0).add x ((C.obj 0).neg ((ι.f 0).toFun ((π.f 0).toFun x))) =
      (h 0).toFun ((C.d 0).toFun x)
  homotopy_succ : ∀ (n : Nat) (x : (C.obj (n + 1)).carrier),
    (C.obj (n + 1)).add x ((C.obj (n + 1)).neg ((ι.f (n + 1)).toFun ((π.f (n + 1)).toFun x))) =
      (C.obj (n + 1)).add ((C.d n).toFun ((h n).toFun x))
                          ((h (n + 1)).toFun ((C.d (n + 1)).toFun x))

private noncomputable def buildSDR (C : CochainComplex k) : StrongDeformRetract C := by
  let compB : ∀ n, { H' : KSubspace (cocycles C n).toKVec //
      (∀ z, (coboundaries C n).mem z → H'.mem z → z = (cocycles C n).toKVec.zero) ∧
      (∀ z, ∃ b h', (coboundaries C n).mem b ∧ H'.mem h' ∧
        z = (cocycles C n).toKVec.add b h') } :=
    fun n =>
      let ex := exists_complement (coboundaries C n)
      ⟨Classical.choose ex, Classical.choose_spec ex⟩
  let compZ : ∀ n, { E : KSubspace (C.obj n) //
      (∀ x, (cocycles C n).mem x → E.mem x → x = (C.obj n).zero) ∧
      (∀ x, ∃ z e, (cocycles C n).mem z ∧ E.mem e ∧ x = (C.obj n).add z e) } :=
    fun n =>
      let ex := exists_complement (cocycles C n)
      ⟨Classical.choose ex, Classical.choose_spec ex⟩
  have hze_uniq : ∀ n (z₁ z₂ e₁ e₂ : (C.obj n).carrier),
      (cocycles C n).mem z₁ → (cocycles C n).mem z₂ →
      (compZ n).1.mem e₁ → (compZ n).1.mem e₂ →
      (C.obj n).add z₁ e₁ = (C.obj n).add z₂ e₂ → z₁ = z₂ ∧ e₁ = e₂ := by
    intro n z₁ z₂ e₁ e₂ hz₁ hz₂ he₁ he₂ heq
    let V := C.obj n
    have hdiff : V.add z₁ (V.neg z₂) = V.add e₂ (V.neg e₁) := by
      have h1 := congrArg (fun u => V.add u (V.add (V.neg z₂) (V.neg e₁))) heq
      rw [kvec_add_four, kvec_add_neg_cancel, kvec_add_zero] at h1
      rw [V.add_comm z₂ e₂, V.add_comm (V.neg z₂) (V.neg e₁), kvec_add_four,
          kvec_add_neg_cancel, kvec_add_zero] at h1
      exact h1
    have hz_mem : (cocycles C n).mem (V.add z₁ (V.neg z₂)) :=
      (cocycles C n).add_mem hz₁ (by rw [kvec_neg_eq_smul]; exact (cocycles C n).smul_mem (-1 : k) hz₂)
    have he_mem : (compZ n).1.mem (V.add e₂ (V.neg e₁)) :=
      (compZ n).1.add_mem he₂ (by rw [kvec_neg_eq_smul]; exact (compZ n).1.smul_mem (-1 : k) he₁)
    have h0 : V.add z₁ (V.neg z₂) = V.zero := (compZ n).2.1 _ hz_mem (hdiff ▸ he_mem)
    have h0' : V.add e₂ (V.neg e₁) = V.zero := hdiff.symm.trans h0
    exact ⟨kvec_sub_eq_zero V h0, (kvec_sub_eq_zero V h0').symm⟩
  let zPart : ∀ n, (C.obj n).carrier → (cocycles C n).toKVec.carrier := fun n x =>
    ⟨Classical.choose ((compZ n).2.2 x),
     (Classical.choose_spec (Classical.choose_spec ((compZ n).2.2 x))).1⟩
  let ePart : ∀ n, (C.obj n).carrier → (C.obj n).carrier := fun n x =>
    Classical.choose (Classical.choose_spec ((compZ n).2.2 x))
  have hePart_mem : ∀ n x, (compZ n).1.mem (ePart n x) :=
    fun n x => (Classical.choose_spec (Classical.choose_spec ((compZ n).2.2 x))).2.1
  have hze_eq : ∀ n x, x = (C.obj n).add (zPart n x).1 (ePart n x) :=
    fun n x => (Classical.choose_spec (Classical.choose_spec ((compZ n).2.2 x))).2.2
  have hzPart_add : ∀ n x y, zPart n ((C.obj n).add x y) =
      (cocycles C n).toKVec.add (zPart n x) (zPart n y) := by
    intro n x y
    apply Subtype.ext
    have h1 : (C.obj n).add (zPart n ((C.obj n).add x y)).1 (ePart n ((C.obj n).add x y)) =
        (C.obj n).add ((C.obj n).add (zPart n x).1 (zPart n y).1)
                      ((C.obj n).add (ePart n x) (ePart n y)) := by
      rw [← hze_eq n ((C.obj n).add x y), kvec_add_four, ← hze_eq n x, ← hze_eq n y]
    exact (hze_uniq n _ _ _ _ (zPart n _).2
      ((cocycles C n).add_mem (zPart n x).2 (zPart n y).2)
      (hePart_mem n _) ((compZ n).1.add_mem (hePart_mem n x) (hePart_mem n y)) h1).1
  have hzPart_smul : ∀ n a x, zPart n ((C.obj n).smul a x) =
      (cocycles C n).toKVec.smul a (zPart n x) := by
    intro n a x
    apply Subtype.ext
    have h1 : (C.obj n).add (zPart n ((C.obj n).smul a x)).1 (ePart n ((C.obj n).smul a x)) =
        (C.obj n).add ((C.obj n).smul a (zPart n x).1) ((C.obj n).smul a (ePart n x)) := by
      rw [← hze_eq n ((C.obj n).smul a x), ← (C.obj n).smul_add, ← hze_eq n x]
    exact (hze_uniq n _ _ _ _ (zPart n _).2 ((cocycles C n).smul_mem a (zPart n x).2)
      (hePart_mem n _) ((compZ n).1.smul_mem a (hePart_mem n x)) h1).1
  have hzPart_on_cocycle : ∀ n (z : (cocycles C n).toKVec.carrier), zPart n z.1 = z := by
    intro n z
    apply Subtype.ext
    have h1 : (C.obj n).add (zPart n z.1).1 (ePart n z.1) = (C.obj n).add z.1 (C.obj n).zero := by
      rw [← hze_eq n z.1, kvec_add_zero]
    exact (hze_uniq n _ _ _ _ (zPart n z.1).2 z.2 (hePart_mem n z.1) (compZ n).1.zero_mem h1).1
  -- Decompose any cocycle z = b + h' uniquely with b ∈ B^n, h' ∈ H'_n
  have hbh_uniq : ∀ n (b₁ b₂ h₁ h₂ : (cocycles C n).toKVec.carrier),
      (coboundaries C n).mem b₁ → (coboundaries C n).mem b₂ →
      (compB n).1.mem h₁ → (compB n).1.mem h₂ →
      (cocycles C n).toKVec.add b₁ h₁ = (cocycles C n).toKVec.add b₂ h₂ → b₁ = b₂ ∧ h₁ = h₂ := by
    intro n b₁ b₂ h₁ h₂ hb₁ hb₂ hh₁ hh₂ heq
    let V := (cocycles C n).toKVec
    have hdiff : V.add b₁ (V.neg b₂) = V.add h₂ (V.neg h₁) := by
      have h1 := congrArg (fun u => V.add u (V.add (V.neg b₂) (V.neg h₁))) heq
      rw [kvec_add_four, kvec_add_neg_cancel, kvec_add_zero] at h1
      rw [V.add_comm b₂ h₂, V.add_comm (V.neg b₂) (V.neg h₁), kvec_add_four,
          kvec_add_neg_cancel, kvec_add_zero] at h1
      exact h1
    have hb_mem : (coboundaries C n).mem (V.add b₁ (V.neg b₂)) :=
      (coboundaries C n).add_mem hb₁ (by rw [kvec_neg_eq_smul]; exact (coboundaries C n).smul_mem (-1 : k) hb₂)
    have hh_mem : (compB n).1.mem (V.add h₂ (V.neg h₁)) :=
      (compB n).1.add_mem hh₂ (by rw [kvec_neg_eq_smul]; exact (compB n).1.smul_mem (-1 : k) hh₁)
    have h0 : V.add b₁ (V.neg b₂) = V.zero := (compB n).2.1 _ hb_mem (hdiff ▸ hh_mem)
    have h0' : V.add h₂ (V.neg h₁) = V.zero := hdiff.symm.trans h0
    exact ⟨kvec_sub_eq_zero V h0, (kvec_sub_eq_zero V h0').symm⟩
  let bPart : ∀ n, (cocycles C n).toKVec.carrier → (cocycles C n).toKVec.carrier := fun n z =>
    Classical.choose ((compB n).2.2 z)
  let hPart : ∀ n, (cocycles C n).toKVec.carrier → (cocycles C n).toKVec.carrier := fun n z =>
    Classical.choose (Classical.choose_spec ((compB n).2.2 z))
  have hbPart_mem : ∀ n z, (coboundaries C n).mem (bPart n z) :=
    fun n z => (Classical.choose_spec (Classical.choose_spec ((compB n).2.2 z))).1
  have hhPart_mem : ∀ n z, (compB n).1.mem (hPart n z) :=
    fun n z => (Classical.choose_spec (Classical.choose_spec ((compB n).2.2 z))).2.1
  have hbh_eq : ∀ n z, z = (cocycles C n).toKVec.add (bPart n z) (hPart n z) :=
    fun n z => (Classical.choose_spec (Classical.choose_spec ((compB n).2.2 z))).2.2
  have hhPart_rel : ∀ n z₁ z₂, KQuotRel (coboundaries C n) z₁ z₂ → hPart n z₁ = hPart n z₂ := by
    intro n z₁ z₂ hrel
    let V := (cocycles C n).toKVec
    have hdiff : V.add z₁ (V.neg z₂) =
        V.add (V.add (bPart n z₁) (V.neg (bPart n z₂)))
              (V.add (hPart n z₁) (V.neg (hPart n z₂))) := by
      calc V.add z₁ (V.neg z₂)
          = V.add (V.add (bPart n z₁) (hPart n z₁)) (V.neg (V.add (bPart n z₂) (hPart n z₂))) := by
            rw [← hbh_eq n z₁, ← hbh_eq n z₂]
        _ = V.add (V.add (bPart n z₁) (V.neg (bPart n z₂))) (V.add (hPart n z₁) (V.neg (hPart n z₂))) := by
            rw [kvec_neg_add, kvec_add_four]
    have h1 : V.add (V.add z₁ (V.neg z₂)) V.zero =
        V.add (V.add (bPart n z₁) (V.neg (bPart n z₂)))
              (V.add (hPart n z₁) (V.neg (hPart n z₂))) := by
      rw [kvec_add_zero]; exact hdiff
    have hb1 : (coboundaries C n).mem (V.add (bPart n z₁) (V.neg (bPart n z₂))) :=
      (coboundaries C n).add_mem (hbPart_mem n z₁)
        (by rw [kvec_neg_eq_smul]; exact (coboundaries C n).smul_mem (-1 : k) (hbPart_mem n z₂))
    have hh1 : (compB n).1.mem (V.add (hPart n z₁) (V.neg (hPart n z₂))) :=
      (compB n).1.add_mem (hhPart_mem n z₁)
        (by rw [kvec_neg_eq_smul]; exact (compB n).1.smul_mem (-1 : k) (hhPart_mem n z₂))
    have h0 := (hbh_uniq n _ _ _ _ hrel hb1 (compB n).1.zero_mem hh1 h1).2
    exact kvec_sub_eq_zero V h0.symm
  have hhPart_add : ∀ n z₁ z₂, hPart n ((cocycles C n).toKVec.add z₁ z₂) =
      (cocycles C n).toKVec.add (hPart n z₁) (hPart n z₂) := by
    intro n z₁ z₂
    let V := (cocycles C n).toKVec
    have h1 : V.add (bPart n (V.add z₁ z₂)) (hPart n (V.add z₁ z₂)) =
        V.add (V.add (bPart n z₁) (bPart n z₂)) (V.add (hPart n z₁) (hPart n z₂)) := by
      rw [← hbh_eq n (V.add z₁ z₂), kvec_add_four, ← hbh_eq n z₁, ← hbh_eq n z₂]
    exact (hbh_uniq n _ _ _ _ (hbPart_mem n _)
      ((coboundaries C n).add_mem (hbPart_mem n z₁) (hbPart_mem n z₂))
      (hhPart_mem n _) ((compB n).1.add_mem (hhPart_mem n z₁) (hhPart_mem n z₂)) h1).2
  have hhPart_smul : ∀ n a z, hPart n ((cocycles C n).toKVec.smul a z) =
      (cocycles C n).toKVec.smul a (hPart n z) := by
    intro n a z
    let V := (cocycles C n).toKVec
    have h1 : V.add (bPart n (V.smul a z)) (hPart n (V.smul a z)) =
        V.add (V.smul a (bPart n z)) (V.smul a (hPart n z)) := by
      rw [← hbh_eq n (V.smul a z), ← V.smul_add, ← hbh_eq n z]
    exact (hbh_uniq n _ _ _ _ (hbPart_mem n _) ((coboundaries C n).smul_mem a (hbPart_mem n z))
      (hhPart_mem n _) ((compB n).1.smul_mem a (hhPart_mem n z)) h1).2
  -- Define ι : H•(C) → C and π : C → H•(C)
  let ιMap : CochainMap (cohomComplex C) C :=
    { f := fun n =>
        { toFun := Quot.lift (fun z => (hPart n z).1)
            (fun z₁ z₂ h => congrArg Subtype.val (hhPart_rel n z₁ z₂ h))
          map_add := fun q₁ q₂ => by
            induction q₁ using Quot.ind with | _ z₁ =>
            induction q₂ using Quot.ind with | _ z₂ =>
            exact congrArg Subtype.val (hhPart_add n z₁ z₂)
          map_smul := fun a q => by
            induction q using Quot.ind with | _ z =>
            exact congrArg Subtype.val (hhPart_smul n a z) }
      comm := fun n q => by
        induction q using Quot.ind with | _ z =>
        change (C.d n).toFun (hPart n z).1 = (hPart (n + 1) (cocycles C (n + 1)).toKVec.zero).1
        have hhz : hPart (n + 1) (cocycles C (n + 1)).toKVec.zero = (cocycles C (n + 1)).toKVec.zero := by
          have h1 := hhPart_smul (n + 1) (0 : k) (cocycles C (n + 1)).toKVec.zero
          rw [kvec_zero_smul, kvec_zero_smul] at h1
          exact h1
        rw [hhz]
        exact (hPart n z).2 }
  let πMap : CochainMap C (cohomComplex C) :=
    { f := fun n =>
        { toFun := fun x => cohomClass (zPart n x)
          map_add := fun x y => by
            change cohomClass (zPart n ((C.obj n).add x y)) =
              cohomClass ((cocycles C n).toKVec.add (zPart n x) (zPart n y))
            rw [hzPart_add]
          map_smul := fun a x => by
            change cohomClass (zPart n ((C.obj n).smul a x)) =
              cohomClass ((cocycles C n).toKVec.smul a (zPart n x))
            rw [hzPart_smul] }
      comm := fun n x => by
        change (Cohomology C (n + 1)).zero = cohomClass (zPart (n + 1) ((C.d n).toFun x))
        have hdx_cyc : (cocycles C (n + 1)).mem ((C.d n).toFun x) := C.d_comp_d n x
        have hz_eq : zPart (n + 1) ((C.d n).toFun x) = ⟨(C.d n).toFun x, hdx_cyc⟩ :=
          hzPart_on_cocycle (n + 1) ⟨(C.d n).toFun x, hdx_cyc⟩
        rw [hz_eq]
        symm
        apply Quot.sound
        refine ⟨x, ?_⟩
        change (C.d n).toFun x = (C.obj (n + 1)).add ((C.d n).toFun x) ((C.obj (n + 1)).neg (C.obj (n + 1)).zero)
        rw [kvec_neg_zero, kvec_add_zero] }
  -- Define homotopy h n : C^{n+1} → C^n sending b ∈ B^{n+1} to its unique preimage in E_n
  have hex_pre : ∀ (n : Nat) (b : (cocycles C (n + 1)).toKVec.carrier),
      (coboundaries C (n + 1)).mem b →
      ∃ e : (C.obj n).carrier, (compZ n).1.mem e ∧ (C.d n).toFun e = b.1 := by
    intro n b ⟨u, hu⟩
    refine ⟨ePart n u, hePart_mem n u, ?_⟩
    have h1 := congrArg (C.d n).toFun (hze_eq n u)
    rw [(C.d n).map_add, (zPart n u).2, (C.obj (n + 1)).zero_add] at h1
    rw [← h1, hu]
  have hpre_uniq : ∀ (n : Nat) (e₁ e₂ : (C.obj n).carrier),
      (compZ n).1.mem e₁ → (compZ n).1.mem e₂ →
      (C.d n).toFun e₁ = (C.d n).toFun e₂ → e₁ = e₂ := by
    intro n e₁ e₂ he₁ he₂ heq
    have hsub_cyc : (cocycles C n).mem ((C.obj n).add e₁ ((C.obj n).neg e₂)) := by
      change (C.d n).toFun ((C.obj n).add e₁ ((C.obj n).neg e₂)) = (C.obj (n + 1)).zero
      rw [(C.d n).map_add, klin_map_neg, heq, kvec_add_neg_cancel]
    have hsub_E : (compZ n).1.mem ((C.obj n).add e₁ ((C.obj n).neg e₂)) :=
      (compZ n).1.add_mem he₁ (by rw [kvec_neg_eq_smul]; exact (compZ n).1.smul_mem (-1 : k) he₂)
    exact kvec_sub_eq_zero (C.obj n) ((compZ n).2.1 _ hsub_cyc hsub_E)
  let hFun : ∀ n, (C.obj (n + 1)).carrier → (C.obj n).carrier := fun n x =>
    Classical.choose (hex_pre n (bPart (n + 1) (zPart (n + 1) x)) (hbPart_mem (n + 1) (zPart (n + 1) x)))
  have hhFun_mem : ∀ n x, (compZ n).1.mem (hFun n x) :=
    fun n x => (Classical.choose_spec (hex_pre n (bPart (n + 1) (zPart (n + 1) x)) (hbPart_mem (n + 1) (zPart (n + 1) x)))).1
  have hhFun_d : ∀ n x, (C.d n).toFun (hFun n x) = (bPart (n + 1) (zPart (n + 1) x)).1 :=
    fun n x => (Classical.choose_spec (hex_pre n (bPart (n + 1) (zPart (n + 1) x)) (hbPart_mem (n + 1) (zPart (n + 1) x)))).2
  have hbPart_add : ∀ n z₁ z₂, bPart n ((cocycles C n).toKVec.add z₁ z₂) =
      (cocycles C n).toKVec.add (bPart n z₁) (bPart n z₂) := by
    intro n z₁ z₂
    let V := (cocycles C n).toKVec
    have h1 : V.add (bPart n (V.add z₁ z₂)) (hPart n (V.add z₁ z₂)) =
        V.add (V.add (bPart n z₁) (bPart n z₂)) (V.add (hPart n z₁) (hPart n z₂)) := by
      rw [← hbh_eq n (V.add z₁ z₂), kvec_add_four, ← hbh_eq n z₁, ← hbh_eq n z₂]
    exact (hbh_uniq n _ _ _ _ (hbPart_mem n _)
      ((coboundaries C n).add_mem (hbPart_mem n z₁) (hbPart_mem n z₂))
      (hhPart_mem n _) ((compB n).1.add_mem (hhPart_mem n z₁) (hhPart_mem n z₂)) h1).1
  have hbPart_smul : ∀ n a z, bPart n ((cocycles C n).toKVec.smul a z) =
      (cocycles C n).toKVec.smul a (bPart n z) := by
    intro n a z
    let V := (cocycles C n).toKVec
    have h1 : V.add (bPart n (V.smul a z)) (hPart n (V.smul a z)) =
        V.add (V.smul a (bPart n z)) (V.smul a (hPart n z)) := by
      rw [← hbh_eq n (V.smul a z), ← V.smul_add, ← hbh_eq n z]
    exact (hbh_uniq n _ _ _ _ (hbPart_mem n _) ((coboundaries C n).smul_mem a (hbPart_mem n z))
      (hhPart_mem n _) ((compB n).1.smul_mem a (hhPart_mem n z)) h1).1
  let hMap : ∀ n, KLinMap (C.obj (n + 1)) (C.obj n) := fun n =>
    { toFun := hFun n
      map_add := fun x y => by
        apply hpre_uniq n _ _ (hhFun_mem n _) ((compZ n).1.add_mem (hhFun_mem n x) (hhFun_mem n y))
        rw [hhFun_d n _, (C.d n).map_add, hhFun_d n x, hhFun_d n y, hzPart_add, hbPart_add]
        rfl
      map_smul := fun a x => by
        apply hpre_uniq n _ _ (hhFun_mem n _) ((compZ n).1.smul_mem a (hhFun_mem n x))
        rw [hhFun_d n _, (C.d n).map_smul, hhFun_d n x, hzPart_smul, hbPart_smul]
        rfl }
  have hhd_eq_e : ∀ n x, hFun n ((C.d n).toFun x) = ePart n x := by
    intro n x
    apply hpre_uniq n _ _ (hhFun_mem n _) (hePart_mem n x)
    rw [hhFun_d]
    have hdx_cyc : (cocycles C (n + 1)).mem ((C.d n).toFun x) := C.d_comp_d n x
    have hz_eq : zPart (n + 1) ((C.d n).toFun x) = ⟨(C.d n).toFun x, hdx_cyc⟩ :=
      hzPart_on_cocycle (n + 1) ⟨(C.d n).toFun x, hdx_cyc⟩
    rw [hz_eq]
    have hb_eq : bPart (n + 1) ⟨(C.d n).toFun x, hdx_cyc⟩ = ⟨(C.d n).toFun x, hdx_cyc⟩ := by
      let z : (cocycles C (n + 1)).toKVec.carrier := ⟨(C.d n).toFun x, hdx_cyc⟩
      have h1 : (cocycles C (n + 1)).toKVec.add (bPart (n + 1) z) (hPart (n + 1) z) =
          (cocycles C (n + 1)).toKVec.add z (cocycles C (n + 1)).toKVec.zero := by
        rw [← hbh_eq (n + 1) z, kvec_add_zero]
      exact (hbh_uniq (n + 1) _ _ _ _ (hbPart_mem (n + 1) z) ⟨x, rfl⟩
        (hhPart_mem (n + 1) z) (compB (n + 1)).1.zero_mem h1).1
    rw [hb_eq]
    have h1 := congrArg (C.d n).toFun (hze_eq n x)
    rw [(C.d n).map_add, (zPart n x).2, (C.obj (n + 1)).zero_add] at h1
    exact h1
  exact
    { ι := ιMap
      π := πMap
      h := hMap
      π_comp_ι := fun n q => by
        induction q using Quot.ind with | _ z =>
        change cohomClass (zPart n (hPart n z).1) = cohomClass z
        rw [hzPart_on_cocycle n (hPart n z)]
        apply Quot.sound
        have h1 := hbh_eq n z
        have h2 : (cocycles C n).toKVec.add (hPart n z) ((cocycles C n).toKVec.neg z) =
            (cocycles C n).toKVec.neg (bPart n z) := by
          let V := (cocycles C n).toKVec
          calc V.add (hPart n z) (V.neg z)
              = V.add (hPart n z) (V.neg (V.add (bPart n z) (hPart n z))) := by rw [← h1]
            _ = V.add (hPart n z) (V.add (V.neg (hPart n z)) (V.neg (bPart n z))) := by
                rw [kvec_neg_add, V.add_comm (V.neg (bPart n z)) (V.neg (hPart n z))]
            _ = V.neg (bPart n z) := by
                rw [← V.add_assoc, kvec_add_neg_cancel, V.zero_add]
        change (coboundaries C n).mem ((cocycles C n).toKVec.add (hPart n z) ((cocycles C n).toKVec.neg z))
        rw [h2, kvec_neg_eq_smul]
        exact (coboundaries C n).smul_mem (-1 : k) (hbPart_mem n z)
      ι_is_cocycle := fun n q => by
        induction q using Quot.ind with | _ z => exact (hPart n z).2
      ι_class := fun n z => by
        change cohomClass (hPart n z) = cohomClass z
        apply Quot.sound
        have h1 := hbh_eq n z
        have h2 : (cocycles C n).toKVec.add (hPart n z) ((cocycles C n).toKVec.neg z) =
            (cocycles C n).toKVec.neg (bPart n z) := by
          let V := (cocycles C n).toKVec
          calc V.add (hPart n z) (V.neg z)
              = V.add (hPart n z) (V.neg (V.add (bPart n z) (hPart n z))) := by rw [← h1]
            _ = V.add (hPart n z) (V.add (V.neg (hPart n z)) (V.neg (bPart n z))) := by
                rw [kvec_neg_add, V.add_comm (V.neg (bPart n z)) (V.neg (hPart n z))]
            _ = V.neg (bPart n z) := by
                rw [← V.add_assoc, kvec_add_neg_cancel, V.zero_add]
        change (coboundaries C n).mem ((cocycles C n).toKVec.add (hPart n z) ((cocycles C n).toKVec.neg z))
        rw [h2, kvec_neg_eq_smul]
        exact (coboundaries C n).smul_mem (-1 : k) (hbPart_mem n z)
      π_on_cocycle := fun n z => by
        change cohomClass (zPart n z.1) = cohomClass z
        rw [hzPart_on_cocycle n z]
      homotopy_zero := fun x => by
        change (C.obj 0).add x ((C.obj 0).neg (hPart 0 (zPart 0 x)).1) = hFun 0 ((C.d 0).toFun x)
        rw [hhd_eq_e 0 x]
        have hb0 : (bPart 0 (zPart 0 x)).1 = (C.obj 0).zero := hbPart_mem 0 (zPart 0 x)
        have hz_eq : (zPart 0 x).1 = (hPart 0 (zPart 0 x)).1 := by
          have h1 := congrArg Subtype.val (hbh_eq 0 (zPart 0 x))
          change (zPart 0 x).1 = (C.obj 0).add (bPart 0 (zPart 0 x)).1 (hPart 0 (zPart 0 x)).1 at h1
          rw [hb0, (C.obj 0).zero_add] at h1
          exact h1
        calc (C.obj 0).add x ((C.obj 0).neg (hPart 0 (zPart 0 x)).1)
            = (C.obj 0).add ((C.obj 0).add (hPart 0 (zPart 0 x)).1 (ePart 0 x))
                ((C.obj 0).neg (hPart 0 (zPart 0 x)).1) := by rw [← hz_eq, ← hze_eq 0 x]
          _ = ePart 0 x := by
              rw [(C.obj 0).add_comm (hPart 0 (zPart 0 x)).1 (ePart 0 x),
                  (C.obj 0).add_assoc, kvec_add_neg_cancel, kvec_add_zero]
      homotopy_succ := fun n x => by
        change (C.obj (n + 1)).add x ((C.obj (n + 1)).neg (hPart (n + 1) (zPart (n + 1) x)).1) =
          (C.obj (n + 1)).add ((C.d n).toFun (hFun n x)) (hFun (n + 1) ((C.d (n + 1)).toFun x))
        rw [hhFun_d n x, hhd_eq_e (n + 1) x]
        have hz_eq : (zPart (n + 1) x).1 =
            (C.obj (n + 1)).add (bPart (n + 1) (zPart (n + 1) x)).1
                                (hPart (n + 1) (zPart (n + 1) x)).1 :=
          congrArg Subtype.val (hbh_eq (n + 1) (zPart (n + 1) x))
        let V := C.obj (n + 1)
        let b := (bPart (n + 1) (zPart (n + 1) x)).1
        let h' := (hPart (n + 1) (zPart (n + 1) x)).1
        let e := ePart (n + 1) x
        calc V.add x (V.neg h')
            = V.add (V.add (V.add b h') e) (V.neg h') := by rw [← hz_eq, ← hze_eq (n + 1) x]
          _ = V.add b e := by
              rw [V.add_assoc b h' e, V.add_assoc b (V.add h' e) (V.neg h'),
                  V.add_comm h' e, V.add_assoc e h' (V.neg h'), kvec_add_neg_cancel, kvec_add_zero] }

-- kVecCast2 helper lemmas
private lemma kvecCast2_zero (F : Nat → Nat → KVec k) {p₁ p₂ q₁ q₂ : Nat}
    (hp : p₁ = p₂) (hq : q₁ = q₂) :
    (kVecCast2 F hp hq).toFun (F p₁ q₁).zero = (F p₂ q₂).zero := by
  subst hp; subst hq; rfl

private lemma kvecCast2_comp (F : Nat → Nat → KVec k)
    {p₁ p₂ p₃ q₁ q₂ q₃ : Nat} (hp₁ : p₁ = p₂) (hq₁ : q₁ = q₂)
    (hp₂ : p₂ = p₃) (hq₂ : q₂ = q₃) (x : (F p₁ q₁).carrier) :
    (kVecCast2 F hp₂ hq₂).toFun ((kVecCast2 F hp₁ hq₁).toFun x) =
    (kVecCast2 F (hp₁.trans hp₂) (hq₁.trans hq₂)).toFun x := by
  subst hp₁; subst hq₁; subst hp₂; subst hq₂; rfl

private lemma kvecCast2_nat_map {F₁ F₂ : Nat → Nat → KVec k}
    (Φ : ∀ p q, KLinMap (F₁ p q) (F₂ p q))
    {p₁ p₂ q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂) (x : (F₁ p₁ q₁).carrier) :
    (Φ p₂ q₂).toFun ((kVecCast2 F₁ hp hq).toFun x) =
    (kVecCast2 F₂ hp hq).toFun ((Φ p₁ q₁).toFun x) := by
  subst hp; subst hq; rfl

-- Prove tensorTotDiff squares to zero
private theorem tensorTotDiff_comp_diff (C D : CochainComplex k) (n : Nat)
    (x : (tensorTotObj C D n).carrier) :
    (tensorTotDiff C D (n + 1)).toFun ((tensorTotDiff C D n).toFun x) =
    (tensorTotObj C D (n + 2)).zero := by
  funext j
  let F : Nat → Nat → KVec k := fun p q => KTensor (C.obj p) (D.obj q)
  let V := F j.val (n + 2 - j.val)
  change V.add
    (if hj1 : 0 < j.val then
      (kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                   (by omega : (n + 1) - (j.val - 1) = n + 2 - j.val)).toFun
        ((KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj ((n + 1) - (j.val - 1))))).toFun
          ((tensorTotDiff C D n).toFun x ⟨j.val - 1, by omega⟩))
    else V.zero)
    (if hj2 : j.val < n + 2 then
      V.smul (koszulSign k j.val)
        ((kVecCast2 F rfl (by omega : (n + 1 - j.val) + 1 = n + 2 - j.val)).toFun
          ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n + 1 - j.val))).toFun
            ((tensorTotDiff C D n).toFun x ⟨j.val, hj2⟩)))
    else V.zero) = V.zero
  -- Helper: d_C^2 ⊗ id = 0 and id ⊗ d_D^2 = 0
  have hdC2 : ∀ (p q : Nat) (t : (F p q).carrier),
      (KTensor.map (C.d (p + 1)) (KLinMap.id (D.obj q))).toFun
        ((KTensor.map (C.d p) (KLinMap.id (D.obj q))).toFun t) = (F (p + 2) q).zero := by
    intro p q t
    have hcomp : klin_comp (KTensor.map (C.d (p + 1)) (KLinMap.id (D.obj q)))
                           (KTensor.map (C.d p) (KLinMap.id (D.obj q))) =
        klin_zero (F p q) (F (p + 2) q) := by
      apply ktensor_ext; intro u v
      change pureTensor ((C.d (p + 1)).toFun ((C.d p).toFun u)) v = (F (p + 2) q).zero
      rw [C.d_comp_d p u, pureTensor_zero_left]
    exact congrArg (fun φ => φ.toFun t) hcomp
  have hdD2 : ∀ (p q : Nat) (t : (F p q).carrier),
      (KTensor.map (KLinMap.id (C.obj p)) (D.d (q + 1))).toFun
        ((KTensor.map (KLinMap.id (C.obj p)) (D.d q)).toFun t) = (F p (q + 2)).zero := by
    intro p q t
    have hcomp : klin_comp (KTensor.map (KLinMap.id (C.obj p)) (D.d (q + 1)))
                           (KTensor.map (KLinMap.id (C.obj p)) (D.d q)) =
        klin_zero (F p q) (F p (q + 2)) := by
      apply ktensor_ext; intro u v
      change pureTensor u ((D.d (q + 1)).toFun ((D.d q).toFun v)) = (F p (q + 2)).zero
      rw [D.d_comp_d q v, pureTensor_zero_right]
    exact congrArg (fun φ => φ.toFun t) hcomp
  have hcommCD : ∀ (p q : Nat) (t : (F p q).carrier),
      (KTensor.map (C.d p) (KLinMap.id (D.obj (q + 1)))).toFun
        ((KTensor.map (KLinMap.id (C.obj p)) (D.d q)).toFun t) =
      (KTensor.map (KLinMap.id (C.obj (p + 1))) (D.d q)).toFun
        ((KTensor.map (C.d p) (KLinMap.id (D.obj q))).toFun t) := by
    intro p q t
    have h : klin_comp (KTensor.map (C.d p) (KLinMap.id (D.obj (q + 1))))
                       (KTensor.map (KLinMap.id (C.obj p)) (D.d q)) =
             klin_comp (KTensor.map (KLinMap.id (C.obj (p + 1))) (D.d q))
                       (KTensor.map (C.d p) (KLinMap.id (D.obj q))) := by
      apply ktensor_ext; intro u v; rfl
    exact congrArg (fun φ => φ.toFun t) h
  -- Split by cases on j.val = 0, j.val = n + 2, or 0 < j.val < n + 2
  by_cases hj1 : 0 < j.val
  · by_cases hj2 : j.val < n + 2
    · -- Interior case: 0 < j.val < n + 2
      simp only [hj1, hj2, ↓reduceDIte]
      -- Unfold (tensorTotDiff C D n).toFun at j.val - 1 and at j.val
      -- At j.val - 1: termL needs 0 < j.val - 1, termR needs j.val - 1 < n + 1 (true since hj2)
      -- At j.val: termL needs 0 < j.val (true since hj1), termR needs j.val < n + 1
      have hj1m : j.val - 1 < n + 1 := by omega
      -- Compute first summand (L)
      let cL1 := (kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                              (by omega : (n + 1) - (j.val - 1) = n + 2 - j.val))
      let dL1 := KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj ((n + 1) - (j.val - 1))))
      have hL : cL1.toFun (dL1.toFun ((tensorTotDiff C D n).toFun x ⟨j.val - 1, by omega⟩)) =
          V.smul (koszulSign k (j.val - 1))
            ((kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                          (by omega : (n - (j.val - 1)) + 1 = n + 2 - j.val)).toFun
              ((KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj ((n - (j.val - 1)) + 1)))).toFun
                ((KTensor.map (KLinMap.id (C.obj (j.val - 1))) (D.d (n - (j.val - 1)))).toFun
                  (x ⟨j.val - 1, hj1m⟩)))) := by
        dsimp only [tensorTotDiff]
        simp only [hj1m, ↓reduceDIte]
        rw [dL1.map_add, cL1.map_add]
        -- First part (d_C ∘ d_C) is zero
        have hLL : cL1.toFun (dL1.toFun (if h : 0 < j.val - 1 then
            (kVecCast2 F (by omega : (j.val - 1 - 1) + 1 = j.val - 1)
                         (by omega : n - (j.val - 1 - 1) = n + 1 - (j.val - 1))).toFun
              ((KTensor.map (C.d (j.val - 1 - 1)) (KLinMap.id (D.obj (n - (j.val - 1 - 1))))).toFun
                (x ⟨j.val - 1 - 1, by omega⟩))
            else (F (j.val - 1) (n + 1 - (j.val - 1))).zero)) = V.zero := by
          by_cases h0 : 0 < j.val - 1
          · simp only [h0, ↓reduceDIte]
            have hnat := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F (p + 1) q)
              (fun p q => KTensor.map (C.d p) (KLinMap.id (D.obj q)))
              (by omega : (j.val - 1 - 1) + 1 = j.val - 1)
              (by omega : n - (j.val - 1 - 1) = n + 1 - (j.val - 1))
              ((KTensor.map (C.d (j.val - 1 - 1)) (KLinMap.id (D.obj (n - (j.val - 1 - 1))))).toFun
                (x ⟨j.val - 1 - 1, by omega⟩))
            change cL1.toFun ((KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj (n + 1 - (j.val - 1))))).toFun _) = V.zero
            rw [hnat, hdC2, kvecCast2_zero (fun p q => F (p + 1) q), klin_map_zero]
          · simp only [h0, ↓reduceDIte]; rw [klin_map_zero, klin_map_zero]
        rw [hLL, V.zero_add]
        rw [dL1.map_smul, cL1.map_smul]
        congr 1
        have hnat := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F (p + 1) q)
          (fun p q => KTensor.map (C.d p) (KLinMap.id (D.obj q)))
          (rfl : j.val - 1 = j.val - 1)
          (by omega : (n - (j.val - 1)) + 1 = n + 1 - (j.val - 1))
          ((KTensor.map (KLinMap.id (C.obj (j.val - 1))) (D.d (n - (j.val - 1)))).toFun
            (x ⟨j.val - 1, hj1m⟩))
        change cL1.toFun ((KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj (n + 1 - (j.val - 1))))).toFun _) = _
        rw [hnat]
        have hcast : ∀ (q₁ : Nat) (hq : q₁ = n + 1 - (j.val - 1)) (y : (F ((j.val - 1) + 1) q₁).carrier),
            cL1.toFun ((kVecCast2 (fun p q => F (p + 1) q) rfl hq).toFun y) =
            (kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                         (hq.trans (by omega : n + 1 - (j.val - 1) = n + 2 - j.val))).toFun y := by
          intro q₁ hq y; subst hq; rfl
        exact hcast _ _ _
      -- Compute second summand (R)
      let cR1 := kVecCast2 F (rfl : j.val = j.val) (by omega : (n + 1 - j.val) + 1 = n + 2 - j.val)
      let dR1 := KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n + 1 - j.val))
      have hR : V.smul (koszulSign k j.val)
          (cR1.toFun (dR1.toFun ((tensorTotDiff C D n).toFun x ⟨j.val, hj2⟩))) =
          V.smul (koszulSign k j.val)
            ((kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                          (by omega : (n - (j.val - 1)) + 1 = n + 2 - j.val)).toFun
              ((KTensor.map (KLinMap.id (C.obj ((j.val - 1) + 1))) (D.d (n - (j.val - 1)))).toFun
                ((KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj (n - (j.val - 1))))).toFun
                  (x ⟨j.val - 1, hj1m⟩)))) := by
        congr 1
        dsimp only [tensorTotDiff]
        simp only [hj1, ↓reduceDIte]
        rw [dR1.map_add, cR1.map_add]
        -- Second part (d_D ∘ d_D) is zero
        have hRR : cR1.toFun (dR1.toFun (if h : j.val < n + 1 then
            (F j.val (n + 1 - j.val)).smul (koszulSign k j.val)
              ((kVecCast2 F rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
                ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).toFun (x ⟨j.val, h⟩)))
            else (F j.val (n + 1 - j.val)).zero)) = V.zero := by
          by_cases h0 : j.val < n + 1
          · simp only [h0, ↓reduceDIte]
            rw [dR1.map_smul, cR1.map_smul]
            have hnat := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F p (q + 1))
              (fun p q => KTensor.map (KLinMap.id (C.obj p)) (D.d q))
              (rfl : j.val = j.val)
              (by omega : (n - j.val) + 1 = n + 1 - j.val)
              ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).toFun (x ⟨j.val, h0⟩))
            change V.smul (koszulSign k j.val)
              (cR1.toFun ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n + 1 - j.val))).toFun _)) = V.zero
            rw [hnat, hdD2, kvecCast2_zero (fun p q => F p (q + 1)), klin_map_zero, kvec_smul_zero]
          · simp only [h0, ↓reduceDIte]; rw [klin_map_zero, klin_map_zero]
        rw [hRR, kvec_add_zero]
        have hnat := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F p (q + 1))
          (fun p q => KTensor.map (KLinMap.id (C.obj p)) (D.d q))
          (by omega : (j.val - 1) + 1 = j.val)
          (by omega : n - (j.val - 1) = n + 1 - j.val)
          ((KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj (n - (j.val - 1))))).toFun
            (x ⟨j.val - 1, hj1m⟩))
        change cR1.toFun ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n + 1 - j.val))).toFun _) = _
        rw [hnat]
        have hcast : ∀ (p₁ p₂ q₁ q₂ r : Nat) (hp : p₁ = p₂) (hq : q₁ = q₂)
            (hq' : q₂ + 1 = r) (y : (F p₁ (q₁ + 1)).carrier),
            (kVecCast2 F (rfl : p₂ = p₂) hq').toFun ((kVecCast2 (fun p q => F p (q + 1)) hp hq).toFun y) =
            (kVecCast2 F hp ((congrArg (· + 1) hq).trans hq')).toFun y := by
          intro p₁ p₂ q₁ q₂ r hp hq hq' y; subst hp; subst hq; subst hq'; rfl
        exact hcast _ _ _ _ _ _ _ _ _
      rw [hL, hR, hcommCD (j.val - 1) (n - (j.val - 1)) (x ⟨j.val - 1, hj1m⟩), ← V.add_smul]
      have hsign : koszulSign k (j.val - 1) + koszulSign k j.val = 0 := by
        have hj_eq : j.val = (j.val - 1) + 1 := by omega
        calc koszulSign k (j.val - 1) + koszulSign k j.val
            = koszulSign k (j.val - 1) + koszulSign k ((j.val - 1) + 1) := by rw [← hj_eq]
          _ = 0 := koszulSign_add_succ (j.val - 1)
      rw [hsign, kvec_zero_smul]
    · -- Boundary case: j.val = n + 2 (so 0 < j.val and ¬ j.val < n + 2)
      simp only [hj1, hj2, ↓reduceDIte, kvec_add_zero]
      have hj_eq : j.val = n + 2 := by omega
      have hj1m : ¬ (j.val - 1 < n + 1) := by omega
      have h0 : 0 < j.val - 1 := by omega
      dsimp only [tensorTotDiff]
      simp only [h0, hj1m, ↓reduceDIte, kvec_add_zero]
      have hnat := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F (p + 1) q)
        (fun p q => KTensor.map (C.d p) (KLinMap.id (D.obj q)))
        (by omega : (j.val - 1 - 1) + 1 = j.val - 1)
        (by omega : n - (j.val - 1 - 1) = n + 1 - (j.val - 1))
        ((KTensor.map (C.d (j.val - 1 - 1)) (KLinMap.id (D.obj (n - (j.val - 1 - 1))))).toFun
          (x ⟨j.val - 1 - 1, by omega⟩))
      rw [hnat, hdC2, kvecCast2_zero (fun p q => F (p + 1) q), klin_map_zero]
  · -- Boundary case: j.val = 0 (so ¬ 0 < j.val and j.val < n + 2)
    have hj2 : j.val < n + 2 := by omega
    have h0 : j.val < n + 1 := by omega
    simp only [hj1, hj2, ↓reduceDIte, V.zero_add]
    dsimp only [tensorTotDiff]
    simp only [hj1, h0, ↓reduceDIte]
    rw [(KTensor (C.obj j.val) (D.obj (n + 1 - j.val))).zero_add,
        (KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n + 1 - j.val))).map_smul,
        (kVecCast2 F rfl (by omega : (n + 1 - j.val) + 1 = n + 2 - j.val)).map_smul]
    have hnat := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F p (q + 1))
      (fun p q => KTensor.map (KLinMap.id (C.obj p)) (D.d q))
      (rfl : j.val = j.val)
      (by omega : (n - j.val) + 1 = n + 1 - j.val)
      ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).toFun (x ⟨j.val, h0⟩))
    rw [hnat, hdD2, kvecCast2_zero (fun p q => F p (q + 1)), klin_map_zero,
        kvec_smul_zero, kvec_smul_zero]

-- Tensor product of two cochain maps is a cochain map on Tot
private def tensorTotComplex (C D : CochainComplex k) : CochainComplex k :=
  ⟨tensorTotObj C D, tensorTotDiff C D, tensorTotDiff_comp_diff C D⟩

private def tensorTotMap {C₁ C₂ D₁ D₂ : CochainComplex k}
    (φ : CochainMap C₁ C₂) (ψ : CochainMap D₁ D₂)
    (h₁ : ∀ n x, (tensorTotDiff C₁ D₁ (n + 1)).toFun ((tensorTotDiff C₁ D₁ n).toFun x) =
      (tensorTotObj C₁ D₁ (n + 2)).zero)
    (h₂ : ∀ n x, (tensorTotDiff C₂ D₂ (n + 1)).toFun ((tensorTotDiff C₂ D₂ n).toFun x) =
      (tensorTotObj C₂ D₂ (n + 2)).zero) :
    CochainMap ⟨tensorTotObj C₁ D₁, tensorTotDiff C₁ D₁, h₁⟩
               ⟨tensorTotObj C₂ D₂, tensorTotDiff C₂ D₂, h₂⟩ where
  f := tensorTotMapFun φ ψ
  comm n x := by
    funext j
    let F₁ : Nat → Nat → KVec k := fun p q => KTensor (C₁.obj p) (D₁.obj q)
    let F₂ : Nat → Nat → KVec k := fun p q => KTensor (C₂.obj p) (D₂.obj q)
    let Φ : ∀ p q, KLinMap (F₁ p q) (F₂ p q) := fun p q => KTensor.map (φ.f p) (ψ.f q)
    change (F₂ j.val (n + 1 - j.val)).add _ _ =
      (Φ j.val (n + 1 - j.val)).toFun ((F₁ j.val (n + 1 - j.val)).add _ _)
    rw [(Φ j.val (n + 1 - j.val)).map_add]
    congr 1
    · by_cases hj : 0 < j.val
      · simp only [hj, ↓reduceDIte]
        rw [kvecCast2_nat_map Φ]
        congr 1
        have h : klin_comp (KTensor.map (C₂.d (j.val - 1)) (KLinMap.id (D₂.obj (n - (j.val - 1)))))
                           (KTensor.map (φ.f (j.val - 1)) (ψ.f (n - (j.val - 1)))) =
                 klin_comp (KTensor.map (φ.f ((j.val - 1) + 1)) (ψ.f (n - (j.val - 1))))
                           (KTensor.map (C₁.d (j.val - 1)) (KLinMap.id (D₁.obj (n - (j.val - 1))))) := by
          apply ktensor_ext; intro u v
          change pureTensor ((C₂.d (j.val - 1)).toFun ((φ.f (j.val - 1)).toFun u)) _ =
                 pureTensor ((φ.f ((j.val - 1) + 1)).toFun ((C₁.d (j.val - 1)).toFun u)) _
          rw [φ.comm]; rfl
        exact congrArg (fun χ => χ.toFun (x ⟨j.val - 1, by omega⟩)) h
      · simp only [hj, ↓reduceDIte]; exact (klin_map_zero _).symm
    · by_cases hj : j.val < n + 1
      · simp only [hj, ↓reduceDIte]
        rw [(Φ j.val (n + 1 - j.val)).map_smul, kvecCast2_nat_map Φ]
        congr 2
        have h : klin_comp (KTensor.map (KLinMap.id (C₂.obj j.val)) (D₂.d (n - j.val)))
                           (KTensor.map (φ.f j.val) (ψ.f (n - j.val))) =
                 klin_comp (KTensor.map (φ.f j.val) (ψ.f ((n - j.val) + 1)))
                           (KTensor.map (KLinMap.id (C₁.obj j.val)) (D₁.d (n - j.val))) := by
          apply ktensor_ext; intro u v
          change pureTensor _ ((D₂.d (n - j.val)).toFun ((ψ.f (n - j.val)).toFun v)) =
                 pureTensor _ ((ψ.f ((n - j.val) + 1)).toFun ((D₁.d (n - j.val)).toFun v))
          rw [ψ.comm]; rfl
        exact congrArg (fun χ => χ.toFun (x ⟨j.val, hj⟩)) h
      · simp only [hj, ↓reduceDIte]; exact (klin_map_zero _).symm

-- Build tensor cochain homotopy from SDRs of C and D
private def tensorTotHomotopy {C D : CochainComplex k}
    (sC : StrongDeformRetract C) (sD : StrongDeformRetract D) :
    CochainHomotopy
      (cochainMap_id (tensorTotComplex C D))
      (cochainMap_comp
        (tensorTotMap sC.ι sD.ι (tensorTotDiff_comp_diff _ _) (tensorTotDiff_comp_diff _ _))
        (tensorTotMap sC.π sD.π (tensorTotDiff_comp_diff _ _) (tensorTotDiff_comp_diff _ _))) := by
  let F : Nat → Nat → KVec k := fun p q => KTensor (C.obj p) (D.obj q)
  let pC : ∀ i, KLinMap (C.obj i) (C.obj i) := fun i => klin_comp (sC.ι.f i) (sC.π.f i)
  let pD : ∀ j, KLinMap (D.obj j) (D.obj j) := fun j => klin_comp (sD.ι.f j) (sD.π.f j)
  -- H_n : Tot^{n+1}(C ⊗ D) → Tot^n(C ⊗ D)
  -- (H_n x)_i = (hC_i ⊗ id)(x_{i+1}) + (-1)^i (pC_i ⊗ hD_{n-i})(x_i)
  let H : ∀ n, KLinMap (tensorTotObj C D (n + 1)) (tensorTotObj C D n) := fun n =>
    { toFun := fun x i =>
        let t1 : (F i.val (n - i.val)).carrier :=
          (kVecCast2 F rfl (by omega : n + 1 - (i.val + 1) = n - i.val)).toFun
            ((KTensor.map (sC.h i.val) (KLinMap.id (D.obj (n + 1 - (i.val + 1))))).toFun
              (x ⟨i.val + 1, by omega⟩))
        let t2 : (F i.val (n - i.val)).carrier :=
          (F i.val (n - i.val)).smul (koszulSign k i.val)
            ((KTensor.map (pC i.val) (sD.h (n - i.val))).toFun
              ((kVecCast2 F rfl (by omega : n + 1 - i.val = (n - i.val) + 1)).toFun
                (x ⟨i.val, by omega⟩)))
        (F i.val (n - i.val)).add t1 t2
      map_add := fun x y => funext (fun i => by
        dsimp only [tensorTotObj, KFinDirectSum, KPi]
        rw [(KTensor.map (sC.h i.val) _).map_add, (kVecCast2 F _ _).map_add,
            (kVecCast2 F _ _).map_add, (KTensor.map (pC i.val) _).map_add,
            (F i.val (n - i.val)).smul_add, kvec_add_four])
      map_smul := fun a x => funext (fun i => by
        dsimp only [tensorTotObj, KFinDirectSum, KPi]
        rw [(KTensor.map (sC.h i.val) _).map_smul, (kVecCast2 F _ _).map_smul,
            (kVecCast2 F _ _).map_smul, (KTensor.map (pC i.val) _).map_smul,
            ← (F i.val (n - i.val)).mul_smul, mul_comm (koszulSign k i.val) a,
            (F i.val (n - i.val)).mul_smul, (F i.val (n - i.val)).smul_add]) }
  -- Helper: check d_C ∘ pC = 0 and pC ∘ d_C = 0
  have hdC_pC : ∀ i u, (C.d i).toFun ((pC i).toFun u) = (C.obj (i + 1)).zero :=
    fun i u => sC.ι_is_cocycle i ((sC.π.f i).toFun u)
  have hpC_dC : ∀ i u, (pC (i + 1)).toFun ((C.d i).toFun u) = (C.obj (i + 1)).zero := by
    intro i u
    change (sC.ι.f (i + 1)).toFun ((sC.π.f (i + 1)).toFun ((C.d i).toFun u)) = (C.obj (i + 1)).zero
    rw [← sC.π.comm i u]
    exact klin_map_zero (sC.ι.f (i + 1))
  -- Prove homotopy_zero and homotopy_succ by checking on pure tensors in each summand!
  -- Wait: x is a direct sum element, so we can check componentwise at each i : Fin (n+1)
  -- using KTensor linearity (via ktensor_ext on each input summand)!
  -- Even simpler: prove a single lemma for any pure tensor in summand `i`?
  -- No, `x` only enters at indices `i-1, i, i+1`! Let's check component `i` directly!
  have hcomp_zero : ∀ x : (tensorTotObj C D 0).carrier,
      (tensorTotObj C D 0).add x
        ((tensorTotObj C D 0).neg
          ((tensorTotMapFun sC.ι sD.ι 0).toFun ((tensorTotMapFun sC.π sD.π 0).toFun x))) =
      (H 0).toFun ((tensorTotDiff C D 0).toFun x) := by
    intro x; funext i
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi
    -- Both sides are KLinMaps of `x ⟨0, _⟩` from `F 0 0` to `F 0 0`!
    let lhs : KLinMap (F 0 0) (F 0 0) :=
      { toFun := fun t => (F 0 0).add t ((F 0 0).neg ((KTensor.map (pC 0) (pD 0)).toFun t))
        map_add := fun a b => by
          rw [(KTensor.map (pC 0) (pD 0)).map_add, kvec_neg_add, kvec_add_four]
        map_smul := fun r a => by
          rw [(KTensor.map (pC 0) (pD 0)).map_smul, ← kvec_smul_neg (F 0 0), (F 0 0).smul_add] }
    let rhs : KLinMap (F 0 0) (F 0 0) :=
      { toFun := fun t => (F 0 0).add
          ((KTensor.map (sC.h 0) (KLinMap.id (D.obj 0))).toFun
            ((KTensor.map (C.d 0) (KLinMap.id (D.obj 0))).toFun t))
          ((KTensor.map (pC 0) (sD.h 0)).toFun
            ((KTensor.map (KLinMap.id (C.obj 0)) (D.d 0)).toFun t))
        map_add := fun a b => by
          rw [(KTensor.map (C.d 0) _).map_add, (KTensor.map (sC.h 0) _).map_add,
              (KTensor.map _ (D.d 0)).map_add, (KTensor.map (pC 0) _).map_add, kvec_add_four]
        map_smul := fun r a => by
          rw [(KTensor.map (C.d 0) _).map_smul, (KTensor.map (sC.h 0) _).map_smul,
              (KTensor.map _ (D.d 0)).map_smul, (KTensor.map (pC 0) _).map_smul, (F 0 0).smul_add] }
    have heq : lhs = rhs := by
      apply ktensor_ext; intro u v
      change (F 0 0).add (pureTensor u v) ((F 0 0).neg (pureTensor ((pC 0).toFun u) ((pD 0).toFun v))) =
        (F 0 0).add (pureTensor ((sC.h 0).toFun ((C.d 0).toFun u)) v)
                    (pureTensor ((pC 0).toFun u) ((sD.h 0).toFun ((D.d 0).toFun v)))
      rw [← sC.homotopy_zero u, ← sD.homotopy_zero v]
      rw [pureTensor_add_left, pureTensor_add_right]
      have hneg1 : pureTensor ((C.obj 0).neg ((sC.ι.f 0).toFun ((sC.π.f 0).toFun u))) v =
          (F 0 0).neg (pureTensor ((pC 0).toFun u) v) := by
        rw [kvec_neg_eq_smul, pureTensor_smul_left, ← kvec_neg_eq_smul]; rfl
      have hneg2 : pureTensor ((pC 0).toFun u) ((D.obj 0).neg ((sD.ι.f 0).toFun ((sD.π.f 0).toFun v))) =
          (F 0 0).neg (pureTensor ((pC 0).toFun u) ((pD 0).toFun v)) := by
        rw [kvec_neg_eq_smul, pureTensor_smul_right, ← kvec_neg_eq_smul]; rfl
      rw [hneg1, hneg2]; dsimp only [F]
      rw [(KTensor (C.obj 0) (D.obj 0)).add_assoc,
          ← (KTensor (C.obj 0) (D.obj 0)).add_assoc ((KTensor (C.obj 0) (D.obj 0)).neg (pureTensor ((pC 0).toFun u) v)),
          (KTensor (C.obj 0) (D.obj 0)).neg_add_cancel, (KTensor (C.obj 0) (D.obj 0)).zero_add]
    have h1 := congrArg (fun χ => χ.toFun (x ⟨0, by omega⟩)) heq
    -- Match RHS with (H 0).toFun ((tensorTotDiff C D 0).toFun x) ⟨0, _⟩
    dsimp only [lhs, rhs] at h1
    change (F 0 0).add (x ⟨0, by omega⟩)
        ((F 0 0).neg ((KTensor.map (sC.ι.f 0) (sD.ι.f 0)).toFun
          ((KTensor.map (sC.π.f 0) (sD.π.f 0)).toFun (x ⟨0, by omega⟩)))) =
      (H 0).toFun ((tensorTotDiff C D 0).toFun x) ⟨0, by omega⟩
    have hcomp : (KTensor.map (sC.ι.f 0) (sD.ι.f 0)).toFun
        ((KTensor.map (sC.π.f 0) (sD.π.f 0)).toFun (x ⟨0, by omega⟩)) =
        (KTensor.map (pC 0) (pD 0)).toFun (x ⟨0, by omega⟩) :=
      congrArg (fun χ => χ.toFun (x ⟨0, by omega⟩))
        (ktensor_map_comp (sC.ι.f 0) (sC.π.f 0) (sD.ι.f 0) (sD.π.f 0))
    rw [hcomp, h1]
    have hL1 : (tensorTotDiff C D 0).toFun x ⟨1, by omega⟩ =
        (KTensor.map (C.d 0) (KLinMap.id (D.obj 0))).toFun (x ⟨0, by omega⟩) := by
      dsimp only [tensorTotDiff, kVecCast2]
      have h1a : 0 < (1 : Nat) := by omega
      have h1b : ¬ ((1 : Nat) < 0 + 1) := by omega
      simp only [h1a, h1b, ↓reduceDIte]
      exact kvec_add_zero (F 1 0) _
    have hL0 : (tensorTotDiff C D 0).toFun x ⟨0, by omega⟩ =
        (KTensor.map (KLinMap.id (C.obj 0)) (D.d 0)).toFun (x ⟨0, by omega⟩) := by
      dsimp only [tensorTotDiff, kVecCast2, koszulSign]
      have h0a : ¬ (0 < (0 : Nat)) := by omega
      have h0b : (0 : Nat) < 0 + 1 := by omega
      simp only [h0a, h0b, ↓reduceDIte, Nat.zero_mod, ↓reduceIte]
      rw [(F 0 1).zero_add, (F 0 1).one_smul]
    change (F 0 0).add _ _ = (F 0 0).add
      ((kVecCast2 F rfl (by omega : 0 + 1 - (0 + 1) = 0 - 0)).toFun
        ((KTensor.map (sC.h 0) (KLinMap.id (D.obj (0 + 1 - (0 + 1))))).toFun
          ((tensorTotDiff C D 0).toFun x ⟨1, by omega⟩)))
      ((F 0 0).smul (koszulSign k 0)
        ((KTensor.map (pC 0) (sD.h 0)).toFun
          ((kVecCast2 F rfl (by omega : 0 + 1 - 0 = (0 - 0) + 1)).toFun
            ((tensorTotDiff C D 0).toFun x ⟨0, by omega⟩))))
    rw [hL1, hL0]
    have hks : koszulSign k 0 = 1 := by unfold koszulSign; simp
    rw [hks, (F 0 0).one_smul]
    rfl
  -- Now prove homotopy_succ for any n and x : Tot^{n+1}(C ⊗ D)
  have hcomp_succ : ∀ (n : Nat) (x : (tensorTotObj C D (n + 1)).carrier),
      (tensorTotObj C D (n + 1)).add x
        ((tensorTotObj C D (n + 1)).neg
          ((tensorTotMapFun sC.ι sD.ι (n + 1)).toFun
            ((tensorTotMapFun sC.π sD.π (n + 1)).toFun x))) =
      (tensorTotObj C D (n + 1)).add
        ((tensorTotDiff C D n).toFun ((H n).toFun x))
        ((H (n + 1)).toFun ((tensorTotDiff C D (n + 1)).toFun x)) := by
    intro n x
    -- Strategy: Both sides are KLinMaps of `x : Tot^{n+1}` into `Tot^{n+1}`!
    -- Even better: `x = ∑_{r : Fin (n+2)} inj_r (x r)`, so it suffices to check on a single
    -- summand `inj_r (pureTensor u v)`!
    let inj : ∀ (r : Fin (n + 2)), KLinMap (F r.val (n + 1 - r.val)) (tensorTotObj C D (n + 1)) :=
      fun r =>
        { toFun := fun t j => if h : j = r then h ▸ t else (F j.val (n + 1 - j.val)).zero
          map_add := fun a b => funext (fun j => by
            dsimp only [tensorTotObj, KFinDirectSum, KPi]
            by_cases h : j = r
            · subst h; simp only [↓reduceDIte]; rfl
            · simp only [h, ↓reduceDIte]; exact ((F j.val (n + 1 - j.val)).zero_add _).symm)
          map_smul := fun c a => funext (fun j => by
            dsimp only [tensorTotObj, KFinDirectSum, KPi]
            by_cases h : j = r
            · subst h; simp only [↓reduceDIte]; rfl
            · simp only [h, ↓reduceDIte]; exact (kvec_smul_zero _ c).symm) }
    have hx_decomp : x = kVecFinSum (tensorTotObj C D (n + 1)) (fun r => (inj r).toFun (x r)) := by
      funext j
      -- Evaluate kVecFinSum pointwise in KFinDirectSum
      have hpt : ∀ {M : Nat} (g : Fin M → (tensorTotObj C D (n + 1)).carrier),
          (kVecFinSum (tensorTotObj C D (n + 1)) g) j =
          kVecFinSum (F j.val (n + 1 - j.val)) (fun r => g r j) := by
        intro M g; induction M with
        | zero => rfl
        | succ M ih =>
          change (F j.val (n + 1 - j.val)).add (kVecFinSum (tensorTotObj C D (n + 1)) (fun r : Fin M => g r.castSucc) j) (g (Fin.last M) j) = _
          rw [ih]; rfl
      rw [hpt, kvec_finSum_single (F j.val (n + 1 - j.val)) j]
      · dsimp only [inj]; simp only [↓reduceDIte]
      · intro r hr; dsimp only [inj]; simp only [Ne.symm hr, ↓reduceDIte]
    let LHS : KLinMap (tensorTotObj C D (n + 1)) (tensorTotObj C D (n + 1)) :=
      { toFun := fun y => (tensorTotObj C D (n + 1)).add y
          ((tensorTotObj C D (n + 1)).neg
            ((tensorTotMapFun sC.ι sD.ι (n + 1)).toFun
              ((tensorTotMapFun sC.π sD.π (n + 1)).toFun y)))
        map_add := fun a b => by
          rw [(tensorTotMapFun sC.π sD.π (n + 1)).map_add,
              (tensorTotMapFun sC.ι sD.ι (n + 1)).map_add, kvec_neg_add, kvec_add_four]
        map_smul := fun c a => by
          rw [(tensorTotMapFun sC.π sD.π (n + 1)).map_smul,
              (tensorTotMapFun sC.ι sD.ι (n + 1)).map_smul, ← kvec_smul_neg (tensorTotObj C D (n + 1)),
              (tensorTotObj C D (n + 1)).smul_add] }
    let RHS : KLinMap (tensorTotObj C D (n + 1)) (tensorTotObj C D (n + 1)) :=
      { toFun := fun y => (tensorTotObj C D (n + 1)).add
          ((tensorTotDiff C D n).toFun ((H n).toFun y))
          ((H (n + 1)).toFun ((tensorTotDiff C D (n + 1)).toFun y))
        map_add := fun a b => by
          rw [(H n).map_add, (tensorTotDiff C D n).map_add,
              (tensorTotDiff C D (n + 1)).map_add, (H (n + 1)).map_add, kvec_add_four]
        map_smul := fun c a => by
          rw [(H n).map_smul, (tensorTotDiff C D n).map_smul,
              (tensorTotDiff C D (n + 1)).map_smul, (H (n + 1)).map_smul,
              (tensorTotObj C D (n + 1)).smul_add] }
    change LHS.toFun x = RHS.toFun x
    rw [hx_decomp, klin_map_finSum LHS, klin_map_finSum RHS]
    apply kvec_finSum_congr
    intro r
    have hcomp_eq : klin_comp LHS (inj r) = klin_comp RHS (inj r) := by
      apply ktensor_ext
      intro u v
      funext j
      -- Now evaluate LHS and RHS on `inj r (pureTensor u v)` at component `j`!
      -- Let p = r.val, q = n + 1 - r.val.
      -- Notice:
      --   H n (inj r (u ⊗ v)) is nonzero ONLY at:
      --     - index r-1 (if 0 < r): hC_{r-1}(u) ⊗ v
      --     - index r   (if r < n+1): (-1)^r pC_r(u) ⊗ hD_{q-1}(v)
      --   So d_n (H n (inj r (u ⊗ v))) can only be nonzero at j = r-1, r, r+1!
      --   And d_{n+1} (inj r (u ⊗ v)) is nonzero ONLY at:
      --     - index r+1: d_C u ⊗ v
      --     - index r:   (-1)^r u ⊗ d_D v
      --   So H_{n+1} (d_{n+1} (inj r (u ⊗ v))) can only be nonzero at j = r-1, r, r+1!
      -- Let's check the 4 cases: j = r, j = r - 1 (when 0 < r), j = r + 1 (when r < n + 1), and all other j!
      have hcast_pure : ∀ {p₁ p₂ q₁ q₂ : Nat} (hp : p₁ = p₂) (hq : q₁ = q₂)
          (a : (C.obj p₁).carrier) (b : (D.obj q₁).carrier),
          (kVecCast2 F hp hq).toFun (pureTensor a b) = pureTensor (hp ▸ a) (hq ▸ b) := by
        intro p₁ p₂ q₁ q₂ hp hq a b; subst hp; subst hq; rfl
      have hcast_id : ∀ {p q : Nat} (hp : p = p) (hq : q = q) (t : (F p q).carrier),
          (kVecCast2 F hp hq).toFun t = t := fun _ _ _ => rfl
      -- Compute (H n (inj r (u ⊗ v))) at any idx : Fin (n + 1)
      have hHn_val : ∀ (idx : Fin (n + 1)),
          (H n).toFun ((inj r).toFun (pureTensor u v)) idx =
          (F idx.val (n - idx.val)).add
            (if h1 : idx.val + 1 = r.val then
              (kVecCast2 F rfl (by omega : n + 1 - r.val = n - idx.val)).toFun
                (pureTensor ((sC.h idx.val).toFun (h1 ▸ u)) v)
             else (F idx.val (n - idx.val)).zero)
            (if h2 : idx.val = r.val then
              (F idx.val (n - idx.val)).smul (koszulSign k idx.val)
                (pureTensor ((pC idx.val).toFun (h2 ▸ u))
                  ((sD.h (n - idx.val)).toFun ((by omega : n + 1 - r.val = (n - idx.val) + 1) ▸ v)))
             else (F idx.val (n - idx.val)).zero) := by
        intro idx
        dsimp only [H, inj]
        congr 1
        · by_cases h1 : (⟨idx.val + 1, by omega⟩ : Fin (n + 2)) = r
          · have h1v : idx.val + 1 = r.val := congrArg Fin.val h1
            simp only [h1v, ↓reduceDIte]
            cases r with | mk rv hrv =>
            dsimp only at h1 h1v
            subst h1v
            rfl
          · have h1v : idx.val + 1 ≠ r.val := fun hv => h1 (Fin.ext hv)
            simp only [h1, h1v, ↓reduceDIte]
            rw [klin_map_zero, klin_map_zero]
        · by_cases h2 : (⟨idx.val, by omega⟩ : Fin (n + 2)) = r
          · have h2v : idx.val = r.val := congrArg Fin.val h2
            simp only [h2v, ↓reduceDIte]
            cases r with | mk rv hrv =>
            dsimp only at h2 h2v
            subst h2v
            congr 1
            rw [hcast_pure]; rfl
          · have h2v : idx.val ≠ r.val := fun hv => h2 (Fin.ext hv)
            simp only [h2, h2v, ↓reduceDIte]
            rw [klin_map_zero, klin_map_zero, kvec_smul_zero]
      -- Compute (d_{n+1} (inj r (u ⊗ v))) at any idx : Fin (n + 3)
      have hd_val : ∀ (idx : Fin (n + 3)),
          (tensorTotDiff C D (n + 1)).toFun ((inj r).toFun (pureTensor u v)) idx =
          (F idx.val (n + 2 - idx.val)).add
            (if h1 : r.val + 1 = idx.val then
              (kVecCast2 F h1 (by omega : n + 1 - r.val = n + 2 - idx.val)).toFun
                (pureTensor ((C.d r.val).toFun u) v)
             else (F idx.val (n + 2 - idx.val)).zero)
            (if h2 : idx.val = r.val then
              (F idx.val (n + 2 - idx.val)).smul (koszulSign k r.val)
                ((kVecCast2 F h2.symm (by omega : (n + 1 - r.val) + 1 = n + 2 - idx.val)).toFun
                  (pureTensor u ((D.d (n + 1 - r.val)).toFun v)))
             else (F idx.val (n + 2 - idx.val)).zero) := by
        intro idx
        dsimp only [tensorTotDiff, inj]
        congr 1
        · by_cases hj0 : 0 < idx.val
          · simp only [hj0, ↓reduceDIte]
            by_cases h1 : (⟨idx.val - 1, by omega⟩ : Fin (n + 2)) = r
            · have h1v : r.val + 1 = idx.val := by
                have := congrArg Fin.val h1; dsimp only at this; omega
              simp only [h1v, ↓reduceDIte]
              cases r with | mk rv hrv =>
              dsimp only at h1 h1v
              have hrv_eq : idx.val - 1 = rv := by omega
              subst hrv_eq; simp only [↓reduceDIte]; rfl
            · have h1v : ¬ (r.val + 1 = idx.val) := fun hv => h1 (Fin.ext (by dsimp only; omega))
              simp only [h1, h1v, ↓reduceDIte]
              rw [klin_map_zero, klin_map_zero]
          · have h1v : ¬ (r.val + 1 = idx.val) := by omega
            simp only [hj0, h1v, ↓reduceDIte]; rfl
        · by_cases hjn : idx.val < n + 2
          · simp only [hjn, ↓reduceDIte]
            by_cases h2 : (⟨idx.val, hjn⟩ : Fin (n + 2)) = r
            · have h2v : idx.val = r.val := congrArg Fin.val h2
              simp only [h2v, ↓reduceDIte]
              cases r with | mk rv hrv =>
              dsimp only at h2 h2v
              subst h2v; rfl
            · have h2v : idx.val ≠ r.val := fun hv => h2 (Fin.ext hv)
              simp only [h2, h2v, ↓reduceDIte]
              rw [klin_map_zero, klin_map_zero, kvec_smul_zero]
          · have h2v : idx.val ≠ r.val := by omega
            simp only [hjn, h2v, ↓reduceDIte]; rfl
      -- Helper: compute d_n (H n (inj r (u ⊗ v))) at j and H (n+1) (d_{n+1} (inj r (u ⊗ v))) at j
      -- Case split: j = r, j.val + 1 = r.val, r.val + 1 = j.val, or otherwise!
      by_cases hjeq : j = r
      · -- Case 1: j = r (the diagonal, where we get u ⊗ v - pC u ⊗ pD v)
        subst hjeq
        let V := F j.val (n + 1 - j.val)
        -- LHS at j is u ⊗ v - pC u ⊗ pD v
        have hLHS : (LHS.toFun ((inj j).toFun (pureTensor u v))) j =
            V.add (pureTensor u v) (V.neg (pureTensor ((pC j.val).toFun u) ((pD (n + 1 - j.val)).toFun v))) := by
          dsimp only [LHS, inj, tensorTotMapFun, tensorTotObj, KFinDirectSum, KPi]
          simp only [↓reduceDIte]; rfl
        change (LHS.toFun ((inj j).toFun (pureTensor u v))) j =
          (RHS.toFun ((inj j).toFun (pureTensor u v))) j
        rw [hLHS]
        -- Compute RHS at j: d_n (H n ...) j + H (n+1) (d_{n+1} ...) j
        -- Term 1: d_n (H n ...) j = termL (if 0 < j) + termR (if j < n + 1)
        --   At j-1 (if 0 < j): H n has t1 = hC_{j-1}(u) ⊗ v, t2 = 0 (since j-1 ≠ j).
        --     So termL gives d_C (hC_{j-1} u) ⊗ v!
        --   At j (if j < n + 1): H n has t1 = 0 (since j+1 ≠ j), t2 = (-1)^j pC_j(u) ⊗ hD_{q-1}(v).
        --     So termR gives (-1)^j * (-1)^j pC_j(u) ⊗ d_D (hD_{q-1} v) = pC_j(u) ⊗ d_D (hD_{q-1} v)!
        -- Term 2: H (n+1) (d_{n+1} ...) j = t1 (at j+1) + t2 (at j)
        --   At j+1: d_{n+1} has termL = d_C u ⊗ v, termR = 0 (since j+1 ≠ j).
        --     So t1 gives hC_j (d_C u) ⊗ v!
        --   At j: d_{n+1} has termL = 0 (since j+1 ≠ j), termR = (-1)^j u ⊗ d_D v.
        --     So t2 gives (-1)^j * (-1)^j pC_j(u) ⊗ hD_q (d_D v) = pC_j(u) ⊗ hD_q (d_D v)!
        have hHd_j : (H (n + 1)).toFun ((tensorTotDiff C D (n + 1)).toFun ((inj j).toFun (pureTensor u v))) j =
            V.add
              (pureTensor ((sC.h j.val).toFun ((C.d j.val).toFun u)) v)
              (pureTensor ((pC j.val).toFun u) ((sD.h (n + 1 - j.val)).toFun ((D.d (n + 1 - j.val)).toFun v))) := by
          dsimp only [H]
          congr 1
          · rw [hd_val ⟨j.val + 1, by omega⟩]
            have h2 : j.val + 1 ≠ j.val := by omega
            simp only [h2, ↓reduceDIte, kvec_add_zero]
            have hq : n + 1 - j.val = n + 2 - (j.val + 1) := by omega
            change (kVecCast2 F rfl hq.symm).toFun
              ((KTensor.map (sC.h j.val) (KLinMap.id (D.obj (n + 2 - (j.val + 1))))).toFun
                ((kVecCast2 F rfl hq).toFun (pureTensor ((C.d j.val).toFun u) v))) = _
            rw [hcast_pure]
            have hmap : (KTensor.map (sC.h j.val) (KLinMap.id (D.obj (n + 2 - (j.val + 1))))).toFun
                (pureTensor ((C.d j.val).toFun u) (hq ▸ v)) =
                pureTensor ((sC.h j.val).toFun ((C.d j.val).toFun u)) (hq ▸ v) := rfl
            rw [hmap, hcast_pure]
            have hc : ∀ {q1 q2 : Nat} (e : q1 = q2) (w : (D.obj q1).carrier), e.symm ▸ (e ▸ w) = w :=
              fun e w => by subst e; rfl
            rw [hc hq]
          · rw [hd_val ⟨j.val, by omega⟩]
            have h1 : j.val + 1 ≠ j.val := by omega
            simp only [h1, ↓reduceDIte, (F j.val (n + 2 - j.val)).zero_add]
            rw [(kVecCast2 F rfl (by omega : n + 2 - j.val = (n + 1 - j.val) + 1)).map_smul,
                (KTensor.map (pC j.val) (sD.h (n + 1 - j.val))).map_smul,
                ← V.mul_smul, koszulSign_sq, V.one_smul]
            have hq : (n + 1 - j.val) + 1 = n + 2 - j.val := by omega
            change (KTensor.map (pC j.val) (sD.h (n + 1 - j.val))).toFun
              ((kVecCast2 F rfl hq.symm).toFun
                ((kVecCast2 F rfl hq).toFun (pureTensor u ((D.d (n + 1 - j.val)).toFun v)))) = _
            rw [hcast_pure, hcast_pure]
            have hc : ∀ {q1 q2 : Nat} (e : q1 = q2) (w : (D.obj q1).carrier), e.symm ▸ (e ▸ w) = w :=
              fun e w => by subst e; rfl
            rw [hc hq]; rfl
        have hC_pair : V.add
            (if hj0 : 0 < j.val then
              (kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                           (by omega : n - (j.val - 1) = n + 1 - j.val)).toFun
                ((KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj (n - (j.val - 1))))).toFun
                  ((H n).toFun ((inj j).toFun (pureTensor u v)) ⟨j.val - 1, by omega⟩))
             else V.zero)
            (pureTensor ((sC.h j.val).toFun ((C.d j.val).toFun u)) v) =
            V.add (pureTensor u v) (V.neg (pureTensor ((pC j.val).toFun u) v)) := by
          have hneg1 : V.neg (pureTensor ((pC j.val).toFun u) v) =
              pureTensor ((C.obj j.val).neg ((pC j.val).toFun u)) v := by
            rw [kvec_neg_eq_smul, ← pureTensor_smul_left, ← kvec_neg_eq_smul]
          rw [hneg1, ← pureTensor_add_left]
          cases j with | mk jv hjv =>
          cases jv with
          | zero =>
            simp only [Nat.lt_irrefl, ↓reduceDIte, V.zero_add]
            exact congrArg (fun a => pureTensor a v) (sC.homotopy_zero u).symm
          | succ m =>
            simp only [Nat.zero_lt_succ, ↓reduceDIte]
            rw [hHn_val ⟨m + 1 - 1, by omega⟩]
            have h1 : (m + 1 - 1) + 1 = m + 1 := by omega
            have h2 : m + 1 - 1 ≠ m + 1 := by omega
            simp only [h1, h2, ↓reduceDIte, kvec_add_zero]
            have hq : n + 1 - (m + 1) = n - m := by omega
            have hterm : (kVecCast2 F rfl hq.symm).toFun
                ((KTensor.map (C.d m) (KLinMap.id (D.obj (n - m)))).toFun
                  ((kVecCast2 F rfl hq).toFun (pureTensor ((sC.h m).toFun u) v))) =
                pureTensor ((C.d m).toFun ((sC.h m).toFun u)) v := by
              rw [hcast_pure]
              have hmap : (KTensor.map (C.d m) (KLinMap.id (D.obj (n - m)))).toFun
                  (pureTensor ((sC.h m).toFun u) (hq ▸ v)) =
                  pureTensor ((C.d m).toFun ((sC.h m).toFun u)) (hq ▸ v) := rfl
              rw [hmap, hcast_pure]
              have hc : ∀ {q1 q2 : Nat} (e : q1 = q2) (w : (D.obj q1).carrier), e.symm ▸ (e ▸ w) = w :=
                fun e w => by subst e; rfl
              rw [hc hq]
            change V.add ((kVecCast2 F rfl hq.symm).toFun
              ((KTensor.map (C.d m) (KLinMap.id (D.obj (n - m)))).toFun
                ((kVecCast2 F rfl hq).toFun (pureTensor ((sC.h m).toFun u) v)))) _ = _
            rw [hterm, ← pureTensor_add_left]
            exact congrArg (fun a => pureTensor a v) (sC.homotopy_succ m u).symm
        have hD_pair : V.add
            (if hjn : j.val < n + 1 then
              V.smul (koszulSign k j.val)
                ((kVecCast2 F rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
                  ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).toFun
                    ((H n).toFun ((inj j).toFun (pureTensor u v)) ⟨j.val, hjn⟩)))
             else V.zero)
            (pureTensor ((pC j.val).toFun u) ((sD.h (n + 1 - j.val)).toFun ((D.d (n + 1 - j.val)).toFun v))) =
            V.add (pureTensor ((pC j.val).toFun u) v)
                  (V.neg (pureTensor ((pC j.val).toFun u) ((pD (n + 1 - j.val)).toFun v))) := by
          have hneg2 : V.neg (pureTensor ((pC j.val).toFun u) ((pD (n + 1 - j.val)).toFun v)) =
              pureTensor ((pC j.val).toFun u) ((D.obj (n + 1 - j.val)).neg ((pD (n + 1 - j.val)).toFun v)) := by
            rw [kvec_neg_eq_smul, ← pureTensor_smul_right, ← kvec_neg_eq_smul]
          rw [hneg2, ← pureTensor_add_right]
          by_cases hjn : j.val < n + 1
          · simp only [hjn, ↓reduceDIte]
            rw [hHn_val ⟨j.val, hjn⟩]
            have h1 : j.val + 1 ≠ j.val := by omega
            simp only [h1, ↓reduceDIte, (F j.val (n - j.val)).zero_add]
            rw [(KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).map_smul,
                (kVecCast2 F rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).map_smul,
                ← V.mul_smul, koszulSign_sq, V.one_smul]
            have hq : n + 1 - j.val = (n - j.val) + 1 := by omega
            have hterm : (kVecCast2 F rfl hq.symm).toFun
                ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).toFun
                  (pureTensor ((pC j.val).toFun u) ((sD.h (n - j.val)).toFun (hq ▸ v)))) =
                pureTensor ((pC j.val).toFun u)
                  (hq.symm ▸ (D.d (n - j.val)).toFun ((sD.h (n - j.val)).toFun (hq ▸ v))) := by
              have hmap : (KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).toFun
                  (pureTensor ((pC j.val).toFun u) ((sD.h (n - j.val)).toFun (hq ▸ v))) =
                  pureTensor ((pC j.val).toFun u) ((D.d (n - j.val)).toFun ((sD.h (n - j.val)).toFun (hq ▸ v))) := rfl
              rw [hmap, hcast_pure]
            change V.add ((kVecCast2 F rfl hq.symm).toFun
              ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).toFun
                (pureTensor ((pC j.val).toFun u) ((sD.h (n - j.val)).toFun (hq ▸ v))))) _ = _
            rw [hterm, ← pureTensor_add_right]
            apply congrArg (fun b => pureTensor ((pC j.val).toFun u) b)
            have hD_aux : ∀ (m q : Nat) (hm : m = q + 1) (w : (D.obj m).carrier),
                (D.obj m).add (hm.symm ▸ (D.d q).toFun ((sD.h q).toFun (hm ▸ w)))
                  ((sD.h m).toFun ((D.d m).toFun w)) =
                (D.obj m).add w ((D.obj m).neg ((pD m).toFun w)) := by
              intro m q hm w; subst hm; exact (sD.homotopy_succ q w).symm
            exact hD_aux (n + 1 - j.val) (n - j.val) hq v
          · simp only [hjn, ↓reduceDIte, V.zero_add]
            apply congrArg (fun b => pureTensor ((pC j.val).toFun u) b)
            have hD0_aux : ∀ (m : Nat) (hm : m = 0) (w : (D.obj m).carrier),
                (sD.h m).toFun ((D.d m).toFun w) =
                (D.obj m).add w ((D.obj m).neg ((pD m).toFun w)) := by
              intro m hm w; subst hm; exact (sD.homotopy_zero w).symm
            exact hD0_aux (n + 1 - j.val) (by omega) v
        change _ = V.add
          ((tensorTotDiff C D n).toFun ((H n).toFun ((inj j).toFun (pureTensor u v))) j)
          ((H (n + 1)).toFun ((tensorTotDiff C D (n + 1)).toFun ((inj j).toFun (pureTensor u v))) j)
        rw [hHd_j]
        change _ = V.add (V.add _ _) (V.add _ _)
        rw [kvec_add_four, hC_pair, hD_pair]
        rw [V.add_assoc, ← V.add_assoc (V.neg (pureTensor ((pC j.val).toFun u) v)),
            V.neg_add_cancel, V.zero_add]
      · -- Off-diagonal: LHS is 0!
        let V := F j.val (n + 1 - j.val)
        have hLHS : (LHS.toFun ((inj r).toFun (pureTensor u v))) j = V.zero := by
          dsimp only [LHS, inj, tensorTotMapFun, tensorTotObj, KFinDirectSum, KPi]
          simp only [hjeq, ↓reduceDIte]
          rw [klin_map_zero, klin_map_zero, kvec_neg_zero, V.zero_add]
        change (LHS.toFun ((inj r).toFun (pureTensor u v))) j =
          (RHS.toFun ((inj r).toFun (pureTensor u v))) j
        rw [hLHS]
        symm
        change V.add
          ((tensorTotDiff C D n).toFun ((H n).toFun ((inj r).toFun (pureTensor u v))) j)
          ((H (n + 1)).toFun ((tensorTotDiff C D (n + 1)).toFun ((inj r).toFun (pureTensor u v))) j) = V.zero
        by_cases hjm1 : j.val + 1 = r.val
        · -- Case 2: j = r - 1 (cross term: (-1)^{r-1} hC_{r-1}(u) ⊗ d_D v + (-1)^r hC_{r-1}(u) ⊗ d_D v = 0)
          -- Compute d_n (H n ...) j:
          --   termL (at j-1): j-1+1 = j ≠ r and j-1 ≠ r → 0
          --   termR (at j, j < n+1): H n at j has t1 = hC_j(u) ⊗ v, t2 = 0 (since j ≠ r)
          --     so termR = (-1)^j hC_j(u) ⊗ d_D v
          have hjn : j.val < n + 1 := by omega
          have hdH : (tensorTotDiff C D n).toFun ((H n).toFun ((inj r).toFun (pureTensor u v))) j =
              V.smul (koszulSign k j.val)
                ((kVecCast2 F rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
                  (pureTensor ((sC.h j.val).toFun (hjm1 ▸ u))
                    ((D.d (n - j.val)).toFun ((by omega : n + 1 - r.val = n - j.val) ▸ v)))) := by
            dsimp only [tensorTotDiff]
            have hL0 : (if hj0 : 0 < j.val then
                (kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                             (by omega : n - (j.val - 1) = n + 1 - j.val)).toFun
                  ((KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj (n - (j.val - 1))))).toFun
                    ((H n).toFun ((inj r).toFun (pureTensor u v)) ⟨j.val - 1, by omega⟩))
                else V.zero) = V.zero := by
              by_cases hj0 : 0 < j.val
              · simp only [hj0, ↓reduceDIte]
                rw [hHn_val ⟨j.val - 1, by omega⟩]
                have ha : (j.val - 1) + 1 ≠ r.val := by omega
                have hb : j.val - 1 ≠ r.val := by omega
                simp only [ha, hb, ↓reduceDIte, (F (j.val - 1) (n - (j.val - 1))).zero_add]
                rw [klin_map_zero, klin_map_zero]
              · simp only [hj0, ↓reduceDIte]
            rw [hL0, V.zero_add]
            simp only [hjn, ↓reduceDIte]
            rw [hHn_val ⟨j.val, hjn⟩]
            have hb : j.val ≠ r.val := by omega
            simp only [hjm1, hb, ↓reduceDIte, kvec_add_zero]
            congr 2
            have hq : n + 1 - r.val = n - j.val := by omega
            rw [hcast_pure]; rfl
          -- Compute H (n+1) (d_{n+1} ...) j:
          --   t1 (at j+1 = r): d_{n+1} at r has termL = 0 (r+1 ≠ r), termR = (-1)^r u ⊗ d_D v
          --     so t1 = (-1)^r hC_j(u) ⊗ d_D v
          --   t2 (at j): d_{n+1} at j has termL = 0 (r+1 ≠ j), termR = 0 (j ≠ r) → 0
          have hHd : (H (n + 1)).toFun ((tensorTotDiff C D (n + 1)).toFun ((inj r).toFun (pureTensor u v))) j =
              V.smul (koszulSign k r.val)
                ((kVecCast2 F rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
                  (pureTensor ((sC.h j.val).toFun (hjm1 ▸ u))
                    ((D.d (n - j.val)).toFun ((by omega : n + 1 - r.val = n - j.val) ▸ v)))) := by
            dsimp only [H]
            have ht2 : V.smul (koszulSign k j.val)
                ((KTensor.map (pC j.val) (sD.h (n + 1 - j.val))).toFun
                  ((kVecCast2 F rfl (by omega : n + 2 - j.val = (n + 1 - j.val) + 1)).toFun
                    ((tensorTotDiff C D (n + 1)).toFun ((inj r).toFun (pureTensor u v)) ⟨j.val, by omega⟩))) = V.zero := by
              rw [hd_val ⟨j.val, by omega⟩]
              have ha : r.val + 1 ≠ j.val := by omega
              have hb : j.val ≠ r.val := by omega
              simp only [ha, hb, ↓reduceDIte, (F j.val (n + 2 - j.val)).zero_add]
              rw [klin_map_zero, klin_map_zero, kvec_smul_zero]
            rw [ht2, kvec_add_zero]
            rw [hd_val ⟨j.val + 1, by omega⟩]
            have ha : r.val + 1 ≠ j.val + 1 := by omega
            simp only [ha, ↓reduceDIte, (F (j.val + 1) (n + 2 - (j.val + 1))).zero_add]
            simp only [hjm1, ↓reduceDIte]
            rw [(KTensor.map (sC.h j.val) _).map_smul, (kVecCast2 F _ _).map_smul]
            congr 1
            cases r with | mk rv hrv =>
            dsimp only at hjm1
            subst hjm1
            have hq : n + 1 - (j.val + 1) = n - j.val := by omega
            have hq2 : (n + 1 - (j.val + 1)) + 1 = n + 2 - (j.val + 1) := by omega
            rw [hcast_pure]
            have hmap : (KTensor.map (sC.h j.val) (KLinMap.id (D.obj (n + 2 - (j.val + 1))))).toFun
                (pureTensor u (hq2 ▸ (D.d (n + 1 - (j.val + 1))).toFun v)) =
                pureTensor ((sC.h j.val).toFun u) (hq2 ▸ (D.d (n + 1 - (j.val + 1))).toFun v) := rfl
            rw [hmap, hcast_pure, hcast_pure]
            congr 1
            have hD_cast : ∀ {a b c d : Nat} (e1 : a = b) (e2 : a + 1 = c) (e3 : c = d) (e4 : b + 1 = d)
                (w : (D.obj a).carrier),
                e3 ▸ (e2 ▸ (D.d a).toFun w) = e4 ▸ (D.d b).toFun (e1 ▸ w) := by
              intro a b c d e1 e2 e3 e4 w; subst e1; subst e2; subst e3; rfl
            exact hD_cast hq hq2 (by omega) (by omega) v
          rw [hdH, hHd, ← V.add_smul]
          have hks : koszulSign k j.val + koszulSign k r.val = 0 := by
            rw [← hjm1]; exact koszulSign_add_succ j.val
          rw [hks, kvec_zero_smul]
        · by_cases hjp1 : r.val + 1 = j.val
          · -- Case 3: j = r + 1 (both terms vanish by d_C ∘ pC = 0 and pC ∘ d_C = 0!)
            have hj0 : 0 < j.val := by omega
            have hdH : (tensorTotDiff C D n).toFun ((H n).toFun ((inj r).toFun (pureTensor u v))) j = V.zero := by
              dsimp only [tensorTotDiff]
              have hR0 : (if hjn : j.val < n + 1 then
                  V.smul (koszulSign k j.val)
                    ((kVecCast2 F rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
                      ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).toFun
                        ((H n).toFun ((inj r).toFun (pureTensor u v)) ⟨j.val, hjn⟩)))
                  else V.zero) = V.zero := by
                by_cases hjn : j.val < n + 1
                · simp only [hjn, ↓reduceDIte]
                  rw [hHn_val ⟨j.val, hjn⟩]
                  have ha : j.val + 1 ≠ r.val := by omega
                  have hb : j.val ≠ r.val := by omega
                  simp only [ha, hb, ↓reduceDIte, (F j.val (n - j.val)).zero_add]
                  rw [klin_map_zero, klin_map_zero, kvec_smul_zero]
                · simp only [hjn, ↓reduceDIte]
              rw [hR0, kvec_add_zero]
              simp only [hj0, ↓reduceDIte]
              rw [hHn_val ⟨j.val - 1, by omega⟩]
              have hb : j.val - 1 = r.val := by omega
              have ha' : r.val + 1 ≠ r.val := by omega
              dsimp only
              simp only [hb, ha', ↓reduceDIte]
              rw [(F (j.val - 1) (n - (j.val - 1))).zero_add,
                  (KTensor.map (C.d (j.val - 1)) _).map_smul, (kVecCast2 F _ _).map_smul]
              change V.smul (koszulSign k r.val)
                ((kVecCast2 F _ _).toFun (pureTensor ((C.d (j.val - 1)).toFun ((pC (j.val - 1)).toFun (hb ▸ u))) _)) = V.zero
              rw [hdC_pC, pureTensor_zero_left, klin_map_zero, kvec_smul_zero]
            have hHd : (H (n + 1)).toFun ((tensorTotDiff C D (n + 1)).toFun ((inj r).toFun (pureTensor u v))) j = V.zero := by
              dsimp only [H]
              have ht1 : (kVecCast2 F rfl (by omega : n + 2 - (j.val + 1) = n + 1 - j.val)).toFun
                  ((KTensor.map (sC.h j.val) (KLinMap.id (D.obj (n + 2 - (j.val + 1))))).toFun
                    ((tensorTotDiff C D (n + 1)).toFun ((inj r).toFun (pureTensor u v)) ⟨j.val + 1, by omega⟩)) = V.zero := by
                rw [hd_val ⟨j.val + 1, by omega⟩]
                have ha : r.val + 1 ≠ j.val + 1 := by omega
                have hb : j.val + 1 ≠ r.val := by omega
                simp only [ha, hb, ↓reduceDIte, (F (j.val + 1) (n + 2 - (j.val + 1))).zero_add]
                rw [klin_map_zero, klin_map_zero]
              rw [ht1, V.zero_add]
              rw [hd_val ⟨j.val, by omega⟩]
              have hb : j.val ≠ r.val := by omega
              simp only [hjp1, hb, ↓reduceDIte, kvec_add_zero]
              rw [hcast_pure, hcast_pure]
              change V.smul (koszulSign k j.val)
                (pureTensor ((pC j.val).toFun (hjp1 ▸ (C.d r.val).toFun u)) _) = V.zero
              cases j with | mk jv hjv =>
              dsimp only at hjp1
              subst hjp1
              rw [hpC_dC, pureTensor_zero_left, kvec_smul_zero]
            rw [hdH, hHd, V.zero_add]
          · -- Case 4: |j - r| ≥ 2 (every term is immediately 0!)
            have hdH : (tensorTotDiff C D n).toFun ((H n).toFun ((inj r).toFun (pureTensor u v))) j = V.zero := by
              dsimp only [tensorTotDiff]
              have hL0 : (if hj0 : 0 < j.val then
                  (kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                               (by omega : n - (j.val - 1) = n + 1 - j.val)).toFun
                    ((KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj (n - (j.val - 1))))).toFun
                      ((H n).toFun ((inj r).toFun (pureTensor u v)) ⟨j.val - 1, by omega⟩))
                  else V.zero) = V.zero := by
                by_cases hj0 : 0 < j.val
                · simp only [hj0, ↓reduceDIte]
                  rw [hHn_val ⟨j.val - 1, by omega⟩]
                  have ha : (j.val - 1) + 1 ≠ r.val := fun h => hjeq (Fin.ext (by omega))
                  have hb : j.val - 1 ≠ r.val := by omega
                  simp only [ha, hb, ↓reduceDIte, (F (j.val - 1) (n - (j.val - 1))).zero_add]
                  rw [klin_map_zero, klin_map_zero]
                · simp only [hj0, ↓reduceDIte]
              have hR0 : (if hjn : j.val < n + 1 then
                  V.smul (koszulSign k j.val)
                    ((kVecCast2 F rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
                      ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).toFun
                        ((H n).toFun ((inj r).toFun (pureTensor u v)) ⟨j.val, hjn⟩)))
                  else V.zero) = V.zero := by
                by_cases hjn : j.val < n + 1
                · simp only [hjn, ↓reduceDIte]
                  rw [hHn_val ⟨j.val, hjn⟩]
                  have hb : j.val ≠ r.val := fun h => hjeq (Fin.ext h)
                  simp only [hjm1, hb, ↓reduceDIte, (F j.val (n - j.val)).zero_add]
                  rw [klin_map_zero, klin_map_zero, kvec_smul_zero]
                · simp only [hjn, ↓reduceDIte]
              rw [hL0, hR0, V.zero_add]
            have hHd : (H (n + 1)).toFun ((tensorTotDiff C D (n + 1)).toFun ((inj r).toFun (pureTensor u v))) j = V.zero := by
              dsimp only [H]
              have ht1 : (kVecCast2 F rfl (by omega : n + 2 - (j.val + 1) = n + 1 - j.val)).toFun
                  ((KTensor.map (sC.h j.val) (KLinMap.id (D.obj (n + 2 - (j.val + 1))))).toFun
                    ((tensorTotDiff C D (n + 1)).toFun ((inj r).toFun (pureTensor u v)) ⟨j.val + 1, by omega⟩)) = V.zero := by
                rw [hd_val ⟨j.val + 1, by omega⟩]
                have ha : r.val + 1 ≠ j.val + 1 := fun h => hjeq (Fin.ext (by omega))
                simp only [ha, hjm1, ↓reduceDIte, (F (j.val + 1) (n + 2 - (j.val + 1))).zero_add]
                rw [klin_map_zero, klin_map_zero]
              have ht2 : V.smul (koszulSign k j.val)
                  ((KTensor.map (pC j.val) (sD.h (n + 1 - j.val))).toFun
                    ((kVecCast2 F rfl (by omega : n + 2 - j.val = (n + 1 - j.val) + 1)).toFun
                      ((tensorTotDiff C D (n + 1)).toFun ((inj r).toFun (pureTensor u v)) ⟨j.val, by omega⟩))) = V.zero := by
                rw [hd_val ⟨j.val, by omega⟩]
                have hb : j.val ≠ r.val := fun h => hjeq (Fin.ext h)
                simp only [hjp1, hb, ↓reduceDIte, (F j.val (n + 2 - j.val)).zero_add]
                rw [klin_map_zero, klin_map_zero, kvec_smul_zero]
              rw [ht1, ht2, V.zero_add]
            rw [hdH, hHd, V.zero_add]
    exact congrArg (fun χ => χ.toFun (x r)) hcomp_eq
  exact
    { h := H
      homotopy_zero := hcomp_zero
      homotopy_succ := hcomp_succ }

-- Zero differential on Tot(H(C) ⊗ H(D))
private lemma tensorTotDiff_cohom_zero (C D : CochainComplex k) (n : Nat)
    (x : (tensorTotObj (cohomComplex C) (cohomComplex D) n).carrier) :
    (tensorTotDiff (cohomComplex C) (cohomComplex D) n).toFun x =
    (tensorTotObj (cohomComplex C) (cohomComplex D) (n + 1)).zero := by
  funext j
  dsimp only [tensorTotDiff, cohomComplex, tensorTotObj, KFinDirectSum, KPi]
  have hL : (if hj : 0 < j.val then
      (kVecCast2 (fun p q => KTensor (Cohomology C p) (Cohomology D q))
        (by omega : (j.val - 1) + 1 = j.val) (by omega : n - (j.val - 1) = n + 1 - j.val)).toFun
        ((KTensor.map (klin_zero (Cohomology C (j.val - 1)) (Cohomology C ((j.val - 1) + 1)))
                      (KLinMap.id (Cohomology D (n - (j.val - 1))))).toFun (x ⟨j.val - 1, by omega⟩))
      else (KTensor (Cohomology C j.val) (Cohomology D (n + 1 - j.val))).zero) =
      (KTensor (Cohomology C j.val) (Cohomology D (n + 1 - j.val))).zero := by
    by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte]
      have hz := ktensor_map_zero_left (V₁ := Cohomology C (j.val - 1)) (V₂ := Cohomology C ((j.val - 1) + 1))
        (KLinMap.id (Cohomology D (n - (j.val - 1)))) (x ⟨j.val - 1, by omega⟩)
      rw [hz, klin_map_zero]
    · simp only [hj, ↓reduceDIte]
  have hR : (if hj : j.val < n + 1 then
      (KTensor (Cohomology C j.val) (Cohomology D (n + 1 - j.val))).smul (koszulSign k j.val)
        ((kVecCast2 (fun p q => KTensor (Cohomology C p) (Cohomology D q))
          rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
          ((KTensor.map (KLinMap.id (Cohomology C j.val))
                        (klin_zero (Cohomology D (n - j.val)) (Cohomology D ((n - j.val) + 1)))).toFun
            (x ⟨j.val, hj⟩)))
      else (KTensor (Cohomology C j.val) (Cohomology D (n + 1 - j.val))).zero) =
      (KTensor (Cohomology C j.val) (Cohomology D (n + 1 - j.val))).zero := by
    by_cases hj : j.val < n + 1
    · simp only [hj, ↓reduceDIte]
      have hz := ktensor_map_zero_right (W₁ := Cohomology D (n - j.val)) (W₂ := Cohomology D ((n - j.val) + 1))
        (KLinMap.id (Cohomology C j.val)) (x ⟨j.val, hj⟩)
      rw [hz, klin_map_zero, kvec_smul_zero]
    · simp only [hj, ↓reduceDIte]
  rw [hL, hR, (KTensor _ _).zero_add]

-- Part 1a: Canonical Künneth map is bijective and satisfies IsKunnethMap
private theorem part1a_kunneth (C D : CochainComplex k)
    (hTot : ∀ n x, (tensorTotDiff C D (n + 1)).toFun ((tensorTotDiff C D n).toFun x) =
      (tensorTotObj C D (n + 2)).zero)
    (n : Nat) :
    ∃ κ : KLinMap (kunnethDomain C D n)
                  (Cohomology ⟨tensorTotObj C D, tensorTotDiff C D, hTot⟩ n),
      IsKunnethMap C D hTot n κ ∧ IsBijective κ.toFun := by
  let sC := buildSDR C
  let sD := buildSDR D
  let TotH := tensorTotComplex (cohomComplex C) (cohomComplex D)
  let TotCD : CochainComplex k := ⟨tensorTotObj C D, tensorTotDiff C D, hTot⟩
  let ιCD : CochainMap TotH TotCD :=
    tensorTotMap sC.ι sD.ι (tensorTotDiff_comp_diff _ _) hTot
  let πCD : CochainMap TotCD TotH :=
    tensorTotMap sC.π sD.π hTot (tensorTotDiff_comp_diff _ _)
  let e0 : KLinEquiv (kunnethDomain C D n) (Cohomology TotH n) :=
    cohomOfZeroDiff TotH (tensorTotDiff_cohom_zero C D) n
  let κ : KLinMap (kunnethDomain C D n) (Cohomology TotCD n) :=
    klin_comp (ιCD.onCohomology n) e0.toLin
  refine ⟨κ, ?_, ?_⟩
  · -- Prove IsKunnethMap
    intro i x y
    let lhsElem : (kunnethDomain C D n).carrier := fun j =>
      if h : j = i then h ▸ pureTensor (cohomClass x) (cohomClass y)
      else (KTensor (Cohomology C j.val) (Cohomology D (n - j.val))).zero
    let rhsElem : (tensorTotObj C D n).carrier := fun j =>
      if h : j = i then h ▸ pureTensor x.1 y.1
      else (KTensor (C.obj j.val) (D.obj (n - j.val))).zero
    -- First show rhsElem is a cocycle
    have hcocyc : (cocycles TotCD n).mem rhsElem := by
      change (tensorTotDiff C D n).toFun rhsElem = (tensorTotObj C D (n + 1)).zero
      funext j
      dsimp only [tensorTotDiff, rhsElem]
      have hL0 : (if hj : 0 < j.val then
          (kVecCast2 (fun p q => KTensor (C.obj p) (D.obj q))
            (by omega : (j.val - 1) + 1 = j.val) (by omega : n - (j.val - 1) = n + 1 - j.val)).toFun
            ((KTensor.map (C.d (j.val - 1)) (KLinMap.id (D.obj (n - (j.val - 1))))).toFun
              (rhsElem ⟨j.val - 1, by omega⟩))
          else (KTensor (C.obj j.val) (D.obj (n + 1 - j.val))).zero) =
          (KTensor (C.obj j.val) (D.obj (n + 1 - j.val))).zero := by
        by_cases hj : 0 < j.val
        · simp only [hj, ↓reduceDIte, rhsElem]
          by_cases h : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = i
          · simp only [h, ↓reduceDIte]
            cases i with | mk iv hiv =>
            have hv : j.val - 1 = iv := congrArg Fin.val h
            subst hv
            change (kVecCast2 (fun p q => KTensor (C.obj p) (D.obj q)) _ _).toFun
              (pureTensor ((C.d (j.val - 1)).toFun x.1) y.1) = _
            rw [x.2, pureTensor_zero_left, klin_map_zero]
          · simp only [h, ↓reduceDIte]; rw [klin_map_zero, klin_map_zero]
        · simp only [hj, ↓reduceDIte]
      have hR0 : (if hj : j.val < n + 1 then
          (KTensor (C.obj j.val) (D.obj (n + 1 - j.val))).smul (koszulSign k j.val)
            ((kVecCast2 (fun p q => KTensor (C.obj p) (D.obj q))
              rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
              ((KTensor.map (KLinMap.id (C.obj j.val)) (D.d (n - j.val))).toFun
                (rhsElem ⟨j.val, hj⟩)))
          else (KTensor (C.obj j.val) (D.obj (n + 1 - j.val))).zero) =
          (KTensor (C.obj j.val) (D.obj (n + 1 - j.val))).zero := by
        by_cases hj : j.val < n + 1
        · simp only [hj, ↓reduceDIte, rhsElem]
          by_cases h : (⟨j.val, hj⟩ : Fin (n + 1)) = i
          · simp only [h, ↓reduceDIte]
            cases i with | mk iv hiv =>
            have hv : j.val = iv := congrArg Fin.val h
            subst hv
            change (KTensor _ _).smul _ ((kVecCast2 (fun p q => KTensor (C.obj p) (D.obj q)) _ _).toFun
              (pureTensor x.1 ((D.d (n - j.val)).toFun y.1))) = _
            rw [y.2, pureTensor_zero_right, klin_map_zero, kvec_smul_zero]
          · simp only [h, ↓reduceDIte]; rw [klin_map_zero, klin_map_zero, kvec_smul_zero]
        · simp only [hj, ↓reduceDIte]
      change (KTensor _ _).add _ _ = (KTensor _ _).zero
      rw [hL0, hR0, (KTensor _ _).zero_add]
    refine ⟨hcocyc, ?_⟩
    -- Now show κ(lhsElem) = cohomClass ⟨rhsElem, hcocyc⟩!
    -- Notice κ(lhsElem) = cohomClass ⟨ιCD.f n lhsElem, _⟩.
    -- And (ιCD.f n lhsElem) j = if j = i then ι_C([x]) ⊗ ι_D([y]) else 0.
    -- Since πCD.f n (rhsElem) = lhsElem and πCD.onCohomology n is injective (left inverse of ιCD.onCohomology n)!!
    -- WAIT A SECOND!! THAT'S A 3-LINE PROOF!!
    -- Check: (πCD.f n).toFun rhsElem = lhsElem because sC.π_on_cocycle and sD.π_on_cocycle!
    -- Therefore (πCD.onCohomology n).toFun (cohomClass ⟨rhsElem, hcocyc⟩) = e0.toLin.toFun lhsElem!
    -- And (ιCD.onCohomology n) ∘ (πCD.onCohomology n) = id (by tensorTotHomotopy)!
    -- Applying (ιCD.onCohomology n) to both sides gives:
    --   cohomClass ⟨rhsElem, hcocyc⟩ = (ιCD.onCohomology n).toFun (e0.toLin.toFun lhsElem) = κ.toFun lhsElem!!
    have hπ_rhs : (πCD.f n).toFun rhsElem = lhsElem := by
      funext j
      dsimp only [πCD, tensorTotMap, tensorTotMapFun, rhsElem, lhsElem]
      by_cases h : j = i
      · subst h
        simp only [↓reduceDIte]
        change pureTensor ((sC.π.f j.val).toFun x.1) ((sD.π.f (n - j.val)).toFun y.1) =
               pureTensor (cohomClass x) (cohomClass y)
        rw [sC.π_on_cocycle j.val x, sD.π_on_cocycle (n - j.val) y]; rfl
      · simp only [h, ↓reduceDIte]; exact klin_map_zero _
    have hπ_cohom : (πCD.onCohomology n).toFun (cohomClass ⟨rhsElem, hcocyc⟩) =
        e0.toLin.toFun lhsElem := by
      change cohomClass ⟨(πCD.f n).toFun rhsElem, _⟩ = cohomClass ⟨lhsElem, _⟩
      exact congrArg cohomClass (Subtype.ext hπ_rhs)
    have hhom := onCohomology_eq_of_homotopy (tensorTotHomotopy sC sD) n
    dsimp only [tensorTotComplex] at hhom
    rw [onCohomology_id, onCohomology_comp] at hhom
    have hιπ_all : ∀ q : (Cohomology TotCD n).carrier,
        (ιCD.onCohomology n).toFun ((πCD.onCohomology n).toFun q) = q := by
      intro q
      exact (congrArg (fun χ => χ.toFun q) hhom).symm
    change (ιCD.onCohomology n).toFun (e0.toLin.toFun lhsElem) = cohomClass ⟨rhsElem, hcocyc⟩
    rw [← hπ_cohom, hιπ_all]
  · -- Prove IsBijective κ.toFun
    have hπ_comp_ι : ∀ q : (Cohomology TotH n).carrier,
        (πCD.onCohomology n).toFun ((ιCD.onCohomology n).toFun q) = q := by
      intro q
      induction q using Quot.ind with | _ z =>
      apply congrArg cohomClass
      apply Subtype.ext
      funext j
      have h1 : klin_comp (KTensor.map (sC.π.f j.val) (sD.π.f (n - j.val)))
                          (KTensor.map (sC.ι.f j.val) (sD.ι.f (n - j.val))) =
                KLinMap.id (KTensor (Cohomology C j.val) (Cohomology D (n - j.val))) := by
        apply ktensor_ext; intro u v
        change pureTensor ((sC.π.f j.val).toFun ((sC.ι.f j.val).toFun u))
                          ((sD.π.f (n - j.val)).toFun ((sD.ι.f (n - j.val)).toFun v)) = _
        rw [sC.π_comp_ι, sD.π_comp_ι]; rfl
      exact congrArg (fun χ => χ.toFun (z.1 j)) h1
    have hι_bij : IsBijective (ιCD.onCohomology n).toFun := by
      refine isBijective_of_left_right (g := (πCD.onCohomology n).toFun) hπ_comp_ι ?_
      intro q
      have hhom := onCohomology_eq_of_homotopy (tensorTotHomotopy sC sD) n
      dsimp only [tensorTotComplex] at hhom
      rw [onCohomology_id, onCohomology_comp] at hhom
      exact (congrArg (fun χ => χ.toFun q) hhom).symm
    change IsBijective (fun x => (ιCD.onCohomology n).toFun (e0.toLin.toFun x))
    exact isBijective_comp hι_bij (kequiv_bijective e0)

-- Part 1b: Derived zig-zag W ← Z → Tot(C ⊗ D) yields KLinEquiv on cohomology
private theorem part1b_derived_zigzag (C D W Z : CochainComplex k)
    (hTot : ∀ n x, (tensorTotDiff C D (n + 1)).toFun ((tensorTotDiff C D n).toFun x) =
      (tensorTotObj C D (n + 2)).zero)
    (f : CochainMap Z W) (g : CochainMap Z ⟨tensorTotObj C D, tensorTotDiff C D, hTot⟩)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g) (n : Nat) :
    Nonempty (KLinEquiv (kunnethDomain C D n) (Cohomology W n)) := by
  rcases part1a_kunneth C D hTot n with ⟨κ, _, hκ_bij⟩
  let e1 := kequiv_of_bijective κ hκ_bij
  let e2 := kequiv_symm (kequiv_of_bijective (g.onCohomology n) (hg n))
  let e3 := kequiv_of_bijective (f.onCohomology n) (hf n)
  exact ⟨kequiv_trans (kequiv_trans e1 e2) e3⟩

-- Part 1c: Tensoring over k preserves quasi-isomorphisms
private theorem part1c_quasiIso_tensor {C₁ C₂ D₁ D₂ : CochainComplex k}
    (φ : CochainMap C₁ C₂) (ψ : CochainMap D₁ D₂)
    (hφ : IsQuasiIso φ) (hψ : IsQuasiIso ψ)
    (h₁ : ∀ n x, (tensorTotDiff C₁ D₁ (n + 1)).toFun ((tensorTotDiff C₁ D₁ n).toFun x) =
      (tensorTotObj C₁ D₁ (n + 2)).zero)
    (h₂ : ∀ n x, (tensorTotDiff C₂ D₂ (n + 1)).toFun ((tensorTotDiff C₂ D₂ n).toFun x) =
      (tensorTotObj C₂ D₂ (n + 2)).zero) :
    ∃ Φ : CochainMap ⟨tensorTotObj C₁ D₁, tensorTotDiff C₁ D₁, h₁⟩
                     ⟨tensorTotObj C₂ D₂, tensorTotDiff C₂ D₂, h₂⟩,
      (∀ n, Φ.f n = tensorTotMapFun φ ψ n) ∧ IsQuasiIso Φ := by
  let Φ := tensorTotMap φ ψ h₁ h₂
  refine ⟨Φ, fun _ => rfl, fun n => ?_⟩
  rcases part1a_kunneth C₁ D₁ h₁ n with ⟨κ₁, hκ₁_map, hκ₁_bij⟩
  rcases part1a_kunneth C₂ D₂ h₂ n with ⟨κ₂, hκ₂_map, hκ₂_bij⟩
  -- Define Hφψ : kunnethDomain C₁ D₁ n → kunnethDomain C₂ D₂ n
  let Hφψ : KLinMap (kunnethDomain C₁ D₁ n) (kunnethDomain C₂ D₂ n) :=
    { toFun := fun x i =>
        (KTensor.map (φ.onCohomology i.val) (ψ.onCohomology (n - i.val))).toFun (x i)
      map_add := fun x y => funext (fun i =>
        (KTensor.map (φ.onCohomology i.val) (ψ.onCohomology (n - i.val))).map_add (x i) (y i))
      map_smul := fun a x => funext (fun i =>
        (KTensor.map (φ.onCohomology i.val) (ψ.onCohomology (n - i.val))).map_smul a (x i)) }
  -- Hφψ is bijective since each summand is KTensor of bijective KLinMaps
  have hHφψ_bij : IsBijective Hφψ.toFun := by
    let eSummand : ∀ i : Fin (n + 1),
        KLinEquiv (KTensor (Cohomology C₁ i.val) (Cohomology D₁ (n - i.val)))
                  (KTensor (Cohomology C₂ i.val) (Cohomology D₂ (n - i.val))) :=
      fun i => ktensor_equiv
        (kequiv_of_bijective (φ.onCohomology i.val) (hφ i.val))
        (kequiv_of_bijective (ψ.onCohomology (n - i.val)) (hψ (n - i.val)))
    refine isBijective_of_left_right (g := fun y i => (eSummand i).invLin.toFun (y i)) ?_ ?_
    · intro x; funext i; exact (eSummand i).left_inv (x i)
    · intro y; funext i; exact (eSummand i).right_inv (y i)
  -- Naturality: Φ.onCohomology n ∘ κ₁ = κ₂ ∘ Hφψ
  have hnat : klin_comp (Φ.onCohomology n) κ₁ = klin_comp κ₂ Hφψ := by
    let inj : ∀ i : Fin (n + 1),
        KLinMap (KTensor (Cohomology C₁ i.val) (Cohomology D₁ (n - i.val))) (kunnethDomain C₁ D₁ n) :=
      fun i =>
        { toFun := fun t j => if h : j = i then h ▸ t else (KTensor _ _).zero
          map_add := fun a b => funext (fun j => by
            dsimp only [kunnethDomain, KFinDirectSum, KPi]
            by_cases h : j = i
            · subst h; simp only [↓reduceDIte]
            · simp only [h, ↓reduceDIte]; exact ((KTensor _ _).zero_add _).symm)
          map_smul := fun c a => funext (fun j => by
            dsimp only [kunnethDomain, KFinDirectSum, KPi]
            by_cases h : j = i
            · subst h; simp only [↓reduceDIte]
            · simp only [h, ↓reduceDIte]; exact (kvec_smul_zero _ c).symm) }
    apply klin_ext; intro x
    have hx_decomp : x = kVecFinSum (kunnethDomain C₁ D₁ n) (fun i => (inj i).toFun (x i)) := by
      funext j
      have hpt : ∀ {M : Nat} (g : Fin M → (kunnethDomain C₁ D₁ n).carrier),
          (kVecFinSum (kunnethDomain C₁ D₁ n) g) j =
          kVecFinSum (KTensor (Cohomology C₁ j.val) (Cohomology D₁ (n - j.val))) (fun r => g r j) := by
        intro M g; induction M with
        | zero => rfl
        | succ M ih =>
          change (KTensor _ _).add (kVecFinSum (kunnethDomain C₁ D₁ n) (fun r : Fin M => g r.castSucc) j)
            (g (Fin.last M) j) = _
          rw [ih]; rfl
      rw [hpt, kvec_finSum_single _ j]
      · dsimp only [inj]; simp only [↓reduceDIte]
      · intro i hi; dsimp only [inj]; simp only [Ne.symm hi, ↓reduceDIte]
    rw [hx_decomp, klin_map_finSum, klin_map_finSum]
    apply kvec_finSum_congr
    intro i
    have hcomp_i : klin_comp (klin_comp (Φ.onCohomology n) κ₁) (inj i) =
                   klin_comp (klin_comp κ₂ Hφψ) (inj i) := by
      apply ktensor_ext
      intro q₁ q₂
      induction q₁ using Quot.ind with | _ a =>
      induction q₂ using Quot.ind with | _ b =>
      rcases hκ₁_map i a b with ⟨hz₁, hκ₁_eq⟩
      let a₂ : (cocycles C₂ i.val).toKVec.carrier :=
        ⟨(φ.f i.val).toFun a.1, by
          change (C₂.d i.val).toFun ((φ.f i.val).toFun a.1) = (C₂.obj (i.val + 1)).zero
          rw [φ.comm, a.2, klin_map_zero]⟩
      let b₂ : (cocycles D₂ (n - i.val)).toKVec.carrier :=
        ⟨(ψ.f (n - i.val)).toFun b.1, by
          change (D₂.d (n - i.val)).toFun ((ψ.f (n - i.val)).toFun b.1) = (D₂.obj ((n - i.val) + 1)).zero
          rw [ψ.comm, b.2, klin_map_zero]⟩
      rcases hκ₂_map i a₂ b₂ with ⟨hz₂, hκ₂_eq⟩
      change (Φ.onCohomology n).toFun (κ₁.toFun (fun j =>
        if h : j = i then h ▸ pureTensor (cohomClass a) (cohomClass b)
        else (KTensor (Cohomology C₁ j.val) (Cohomology D₁ (n - j.val))).zero)) =
        κ₂.toFun (Hφψ.toFun ((inj i).toFun (pureTensor (cohomClass a) (cohomClass b))))
      rw [hκ₁_eq]
      have hH_val : Hφψ.toFun ((inj i).toFun (pureTensor (cohomClass a) (cohomClass b))) =
          (fun j => if h : j = i then h ▸ pureTensor (cohomClass a₂) (cohomClass b₂)
                    else (KTensor (Cohomology C₂ j.val) (Cohomology D₂ (n - j.val))).zero) := by
        funext j; dsimp only [Hφψ, inj]
        by_cases h : j = i
        · subst h; simp only [↓reduceDIte]; rfl
        · simp only [h, ↓reduceDIte, klin_map_zero]
      rw [hH_val, hκ₂_eq]
      apply congrArg cohomClass
      apply Subtype.ext
      funext j
      dsimp only [Φ, tensorTotMap, tensorTotMapFun]
      by_cases h : j = i
      · subst h; simp only [↓reduceDIte]; rfl
      · simp only [h, ↓reduceDIte, klin_map_zero]
    exact congrArg (fun χ => χ.toFun (x i)) hcomp_i
  -- Deduce IsBijective (Φ.onCohomology n).toFun from Φ^* = κ₂ ∘ Hφψ ∘ κ₁⁻¹
  let eκ₁ := kequiv_of_bijective κ₁ hκ₁_bij
  have hΦ_eq : (Φ.onCohomology n).toFun = fun y => κ₂.toFun (Hφψ.toFun (eκ₁.invLin.toFun y)) := by
    funext y
    have h1 := congrArg (fun χ => χ.toFun (eκ₁.invLin.toFun y)) hnat
    have hr : κ₁.toFun (eκ₁.invLin.toFun y) = y := eκ₁.right_inv y
    change (Φ.onCohomology n).toFun (κ₁.toFun (eκ₁.invLin.toFun y)) =
      κ₂.toFun (Hφψ.toFun (eκ₁.invLin.toFun y)) at h1
    rw [hr] at h1
    exact h1
  rw [hΦ_eq]
  exact isBijective_comp hκ₂_bij (isBijective_comp hHφψ_bij (kequiv_bijective (kequiv_symm eκ₁)))

end Kunneth


/-! ### Section 3: Part 2 — Global Čech–de Rham Künneth Formula -/

section CechDeRham

variable {k : Type} [Field k]

-- Antisymmetric double sum cancellation lemma: ∑_{b : Fin (N+1)} ∑_{a : Fin N} M b a = 0
private lemma kvec_finSum_antisymm_pair (V : KVec k) :
    ∀ (N : Nat) (M : Fin (N + 1) → Fin N → V.carrier),
      (∀ (b : Fin (N + 1)) (a : Fin N) (h : a.val < b.val),
        M b a = V.neg (M ⟨a.val, by omega⟩ ⟨b.val - 1, by omega⟩)) →
      kVecFinSum V (fun b => kVecFinSum V (fun a => M b a)) = V.zero := by
  intro N
  induction N with
  | zero =>
    intro M _
    change V.add V.zero V.zero = V.zero
    exact V.zero_add V.zero
  | succ d ih =>
    intro M hpair
    -- Split outer sum at Fin.last (d + 1), and each inner sum for b : Fin (d + 1) at Fin.last d
    change V.add
      (kVecFinSum V (fun b : Fin (d + 1) =>
        V.add (kVecFinSum V (fun a : Fin d => M b.castSucc a.castSucc))
              (M b.castSucc (Fin.last d))))
      (kVecFinSum V (fun a : Fin (d + 1) => M (Fin.last (d + 1)) a)) = V.zero
    rw [kvec_finSum_add]
    have hinner : kVecFinSum V (fun b : Fin (d + 1) =>
        kVecFinSum V (fun a : Fin d => M b.castSucc a.castSucc)) = V.zero := by
      apply ih (fun b a => M b.castSucc a.castSucc)
      intro b a h
      have h1 := hpair b.castSucc a.castSucc h
      exact h1
    rw [hinner, V.zero_add]
    have hrow : kVecFinSum V (fun a : Fin (d + 1) => M (Fin.last (d + 1)) a) =
        kVecFinSum V (fun a : Fin (d + 1) => V.neg (M a.castSucc (Fin.last d))) := by
      apply kvec_finSum_congr
      intro a
      have hlt : a.val < (Fin.last (d + 1)).val := by
        change a.val < d + 1; exact a.isLt
      have h1 := hpair (Fin.last (d + 1)) a hlt
      exact h1
    rw [hrow, ← kvec_finSum_add]
    have hzero_each : ∀ a : Fin (d + 1),
        V.add (M a.castSucc (Fin.last d)) (V.neg (M a.castSucc (Fin.last d))) = V.zero :=
      fun a => kvec_add_neg_cancel V _
    rw [kvec_finSum_congr V hzero_each]
    exact kvec_finSum_zero V (d + 1)

-- Čech differential squares to zero: δ^{p+1} ∘ δ^p = 0
private lemma cechDiff_comp_diff {m : Nat} (U : FiniteAffineDeRhamCover k m) (p q : Nat)
    (x : (cechDeRhamBiObj U p q).carrier) :
    (cechDiff U (p + 1) q).toFun ((cechDiff U p q).toFun x) =
    (cechDeRhamBiObj U (p + 2) q).zero := by
  funext t
  let V := (U.omega (p + 2) t).obj q
  let M : Fin (p + 3) → Fin (p + 2) → V.carrier := fun b a =>
    V.smul (koszulSign k b.val * koszulSign k a.val)
      (((U.res t b).f q).toFun
        (((U.res (fun j => t (finSkip b j)) a).f q).toFun
          (x (fun j => t (finSkip b (finSkip a j))))))
  have h1 : ((cechDiff U (p + 1) q).toFun ((cechDiff U p q).toFun x)) t =
      kVecFinSum V (fun b => kVecFinSum V (fun a => M b a)) := by
    change kVecFinSum V (fun b : Fin (p + 3) =>
      V.smul (koszulSign k b.val)
        (((U.res t b).f q).toFun
          (kVecFinSum ((U.omega (p + 1) (fun j => t (finSkip b j))).obj q) (fun a : Fin (p + 2) =>
            ((U.omega (p + 1) (fun j => t (finSkip b j))).obj q).smul (koszulSign k a.val)
              (((U.res (fun j => t (finSkip b j)) a).f q).toFun
                (x (fun j => t (finSkip b (finSkip a j))))))))) = _
    apply kvec_finSum_congr
    intro b
    rw [klin_map_finSum, ← kvec_finSum_smul]
    apply kvec_finSum_congr
    intro a
    rw [((U.res t b).f q).map_smul, ← V.mul_smul]
  rw [h1]
  apply kvec_finSum_antisymm_pair V (p + 2) M
  intro b a hab
  dsimp only [M]
  have hrc := U.res_comp t a b q (x (fun j => t (finSkip b (finSkip a j)))) hab
  -- kVecCast on x s₁ equals x s₂
  have hcast_x : ∀ (s₁ s₂ : Fin (p + 1) → Fin m) (heq : s₁ = s₂),
      (kVecCast (F := fun s : Fin (p + 1) → Fin m => (U.omega p s).obj q) heq).toFun (x s₁) = x s₂ := by
    intro s₁ s₂ heq; subst heq; rfl
  rw [hcast_x] at hrc
  rw [hrc]
  have hsign : koszulSign k b.val * koszulSign k a.val =
      -(koszulSign k a.val * koszulSign k (b.val - 1)) := by
    have hb : b.val = (b.val - 1) + 1 := by omega
    calc koszulSign k b.val * koszulSign k a.val
        = koszulSign k ((b.val - 1) + 1) * koszulSign k a.val := by rw [← hb]
      _ = -(koszulSign k (b.val - 1)) * koszulSign k a.val := by rw [koszulSign_succ]
      _ = -(koszulSign k (b.val - 1) * koszulSign k a.val) := k_neg_mul _ _
      _ = -(koszulSign k a.val * koszulSign k (b.val - 1)) := by rw [mul_comm]
  rw [hsign, ← k_neg_one_mul, V.mul_smul, ← kvec_neg_eq_smul]

-- Čech differential commutes with de Rham differential
private lemma cechDiff_comm_dR {m : Nat} (U : FiniteAffineDeRhamCover k m) (p q : Nat)
    (x : (cechDeRhamBiObj U p q).carrier) :
    (fun t => ((U.omega (p + 1) t).d q).toFun ((cechDiff U p q).toFun x t)) =
    (cechDiff U p (q + 1)).toFun (fun s => ((U.omega p s).d q).toFun (x s)) := by
  funext t
  let V := (U.omega (p + 1) t).obj (q + 1)
  change ((U.omega (p + 1) t).d q).toFun (kVecFinSum ((U.omega (p + 1) t).obj q) _) = _
  rw [klin_map_finSum]
  dsimp only [cechDiff]
  apply kvec_finSum_congr
  intro r
  rw [((U.omega (p + 1) t).d q).map_smul, (U.res t r).comm q]

-- Čech–de Rham total differential squares to zero: D^{n+1} ∘ D^n = 0
private lemma cechDeRhamDiff_comp_diff {m : Nat} (U : FiniteAffineDeRhamCover k m) (n : Nat)
    (x : (cechDeRhamObj U n).carrier) :
    (cechDeRhamDiff U (n + 1)).toFun ((cechDeRhamDiff U n).toFun x) =
    (cechDeRhamObj U (n + 2)).zero := by
  funext j
  let F : Nat → Nat → KVec k := cechDeRhamBiObj U
  let V := F j.val (n + 2 - j.val)
  -- Helper: vertical differential dR : F p q → F p (q + 1)
  let dR : ∀ p q, KLinMap (F p q) (F p (q + 1)) := fun p q =>
    { toFun := fun y t => ((U.omega p t).d q).toFun (y t)
      map_add := fun y₁ y₂ => funext (fun t => ((U.omega p t).d q).map_add (y₁ t) (y₂ t))
      map_smul := fun a y => funext (fun t => ((U.omega p t).d q).map_smul a (y t)) }
  have hdR2 : ∀ p q (y : (F p q).carrier), (dR p (q + 1)).toFun ((dR p q).toFun y) = (F p (q + 2)).zero :=
    fun p q y => funext (fun t => (U.omega p t).d_comp_d q (y t))
  have hcomm : ∀ p q (y : (F p q).carrier),
      (dR (p + 1) q).toFun ((cechDiff U p q).toFun y) = (cechDiff U p (q + 1)).toFun ((dR p q).toFun y) :=
    fun p q y => cechDiff_comm_dR U p q y
  have hδ2 : ∀ p q (y : (F p q).carrier),
      (cechDiff U (p + 1) q).toFun ((cechDiff U p q).toFun y) = (F (p + 2) q).zero :=
    fun p q y => cechDiff_comp_diff U p q y
  -- Unfold outer cechDeRhamDiff U (n + 1) at j
  change V.add
    (if hj1 : 0 < j.val then
      (kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                   (by omega : (n + 1) - (j.val - 1) = n + 2 - j.val)).toFun
        ((cechDiff U (j.val - 1) (n + 1 - (j.val - 1))).toFun
          ((cechDeRhamDiff U n).toFun x ⟨j.val - 1, by omega⟩))
     else V.zero)
    (if hj2 : j.val < n + 2 then
      V.smul (koszulSign k j.val)
        ((kVecCast2 F rfl (by omega : (n + 1 - j.val) + 1 = n + 2 - j.val)).toFun
          ((dR j.val (n + 1 - j.val)).toFun
            ((cechDeRhamDiff U n).toFun x ⟨j.val, hj2⟩)))
     else V.zero) = V.zero
  by_cases hj1 : 0 < j.val
  · by_cases hj2 : j.val < n + 2
    · -- Interior case: 0 < j.val < n + 2
      simp only [hj1, hj2, ↓reduceDIte]
      have h1 : (j.val - 1) < n + 1 := by omega
      -- Expand inner cechDeRhamDiff at j-1 and j
      have hL_exp : (cechDeRhamDiff U n).toFun x ⟨j.val - 1, by omega⟩ =
          (F (j.val - 1) (n + 1 - (j.val - 1))).add
            (if h0 : 0 < j.val - 1 then
              (kVecCast2 F (by omega : (j.val - 1 - 1) + 1 = j.val - 1)
                           (by omega : n - (j.val - 1 - 1) = n + 1 - (j.val - 1))).toFun
                ((cechDiff U (j.val - 1 - 1) (n - (j.val - 1 - 1))).toFun (x ⟨j.val - 1 - 1, by omega⟩))
             else (F (j.val - 1) (n + 1 - (j.val - 1))).zero)
            ((F (j.val - 1) (n + 1 - (j.val - 1))).smul (koszulSign k (j.val - 1))
              ((kVecCast2 F rfl (by omega : (n - (j.val - 1)) + 1 = n + 1 - (j.val - 1))).toFun
                ((dR (j.val - 1) (n - (j.val - 1))).toFun (x ⟨j.val - 1, h1⟩)))) := by
        dsimp only [cechDeRhamDiff]; simp only [h1, ↓reduceDIte]; rfl
      have hR_exp : (cechDeRhamDiff U n).toFun x ⟨j.val, hj2⟩ =
          (F j.val (n + 1 - j.val)).add
            ((kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                          (by omega : n - (j.val - 1) = n + 1 - j.val)).toFun
              ((cechDiff U (j.val - 1) (n - (j.val - 1))).toFun (x ⟨j.val - 1, h1⟩)))
            (if h2 : j.val < n + 1 then
              (F j.val (n + 1 - j.val)).smul (koszulSign k j.val)
                ((kVecCast2 F rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
                  ((dR j.val (n - j.val)).toFun (x ⟨j.val, h2⟩)))
             else (F j.val (n + 1 - j.val)).zero) := by
        dsimp only [cechDeRhamDiff]; simp only [hj1, ↓reduceDIte]; rfl
      rw [hL_exp, hR_exp]
      rw [(cechDiff U _ _).map_add, (kVecCast2 F _ _).map_add,
          (dR _ _).map_add, (kVecCast2 F _ _).map_add, V.smul_add]
      -- δ² term vanishes
      have hδ_zero : (kVecCast2 F (by omega : (j.val - 1) + 1 = j.val)
                        (by omega : (n + 1) - (j.val - 1) = n + 2 - j.val)).toFun
          ((cechDiff U (j.val - 1) (n + 1 - (j.val - 1))).toFun
            (if h0 : 0 < j.val - 1 then
              (kVecCast2 F (by omega : (j.val - 1 - 1) + 1 = j.val - 1)
                           (by omega : n - (j.val - 1 - 1) = n + 1 - (j.val - 1))).toFun
                ((cechDiff U (j.val - 1 - 1) (n - (j.val - 1 - 1))).toFun (x ⟨j.val - 1 - 1, by omega⟩))
             else (F (j.val - 1) (n + 1 - (j.val - 1))).zero)) = V.zero := by
        by_cases h0 : 0 < j.val - 1
        · simp only [h0, ↓reduceDIte]
          have hnat := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F (p + 1) q)
            (fun p q => cechDiff U p q)
            (by omega : (j.val - 1 - 1) + 1 = j.val - 1)
            (by omega : n - (j.val - 1 - 1) = n + 1 - (j.val - 1))
            ((cechDiff U (j.val - 1 - 1) (n - (j.val - 1 - 1))).toFun (x ⟨j.val - 1 - 1, by omega⟩))
          rw [hnat, hδ2, kvecCast2_zero (fun p q => F (p + 1) q), klin_map_zero]
        · simp only [h0, ↓reduceDIte]; rw [klin_map_zero, klin_map_zero]
      -- dR² term vanishes
      have hdR_zero : V.smul (koszulSign k j.val)
          ((kVecCast2 F rfl (by omega : (n + 1 - j.val) + 1 = n + 2 - j.val)).toFun
            ((dR j.val (n + 1 - j.val)).toFun
              (if h2 : j.val < n + 1 then
                (F j.val (n + 1 - j.val)).smul (koszulSign k j.val)
                  ((kVecCast2 F rfl (by omega : (n - j.val) + 1 = n + 1 - j.val)).toFun
                    ((dR j.val (n - j.val)).toFun (x ⟨j.val, h2⟩)))
               else (F j.val (n + 1 - j.val)).zero))) = V.zero := by
        by_cases h2 : j.val < n + 1
        · simp only [h2, ↓reduceDIte]
          rw [(dR _ _).map_smul, (kVecCast2 F _ _).map_smul]
          have hnat := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F p (q + 1))
            (fun p q => dR p q)
            (rfl : j.val = j.val)
            (by omega : (n - j.val) + 1 = n + 1 - j.val)
            ((dR j.val (n - j.val)).toFun (x ⟨j.val, h2⟩))
          rw [hnat, hdR2, kvecCast2_zero (fun p q => F p (q + 1)), klin_map_zero,
              kvec_smul_zero, kvec_smul_zero]
        · simp only [h2, ↓reduceDIte]; rw [klin_map_zero, klin_map_zero, kvec_smul_zero]
      rw [hδ_zero, V.zero_add, hdR_zero, kvec_add_zero]
      -- Cross terms cancel: (-1)^(j-1) (δ ∘ dR) + (-1)^j (dR ∘ δ) = 0
      rw [(cechDiff U _ _).map_smul, (kVecCast2 F _ _).map_smul]
      have hnat1 := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F (p + 1) q)
        (fun p q => cechDiff U p q)
        (rfl : j.val - 1 = j.val - 1)
        (by omega : (n - (j.val - 1)) + 1 = n + 1 - (j.val - 1))
        ((dR (j.val - 1) (n - (j.val - 1))).toFun (x ⟨j.val - 1, h1⟩))
      have hnat2 := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F p (q + 1))
        (fun p q => dR p q)
        (by omega : (j.val - 1) + 1 = j.val)
        (by omega : n - (j.val - 1) = n + 1 - j.val)
        ((cechDiff U (j.val - 1) (n - (j.val - 1))).toFun (x ⟨j.val - 1, h1⟩))
      rw [hnat1, hnat2]
      have hcc : ∀ (p₁ p₃ q₁ q₂ q₃ : Nat)
          (hq1 : q₁ + 1 = q₂) (hp2 : p₁ + 1 = p₃) (hq2 : q₂ = q₃)
          (hp3 : p₁ + 1 = p₃) (hq3 : q₁ + 1 = q₃)
          (y : (F (p₁ + 1) (q₁ + 1)).carrier),
          (kVecCast2 F hp2 hq2).toFun ((kVecCast2 (fun p q => F (p + 1) q) rfl hq1).toFun y) =
          (kVecCast2 F hp3 hq3).toFun y := by
        intro p₁ p₃ q₁ q₂ q₃ hq1 hp2 hq2 hp3 hq3 y
        subst hq1; subst hp2; subst hq2; rfl
      have hcc2 : ∀ (p₁ p₂ p₃ q₁ q₂ q₃ : Nat)
          (hp1 : p₁ + 1 = p₂) (hq1 : q₁ = q₂) (hp2 : p₂ = p₃) (hq2 : q₂ + 1 = q₃)
          (hp3 : p₁ + 1 = p₃) (hq3 : q₁ + 1 = q₃)
          (y : (F (p₁ + 1) (q₁ + 1)).carrier),
          (kVecCast2 F hp2 hq2).toFun ((kVecCast2 (fun p q => F p (q + 1)) hp1 hq1).toFun y) =
          (kVecCast2 F hp3 hq3).toFun y := by
        intro p₁ p₂ p₃ q₁ q₂ q₃ hp1 hq1 hp2 hq2 hp3 hq3 y
        subst hp1; subst hq1; subst hp2; subst hq2; rfl
      rw [hcc (j.val - 1) j.val (n - (j.val - 1)) (n + 1 - (j.val - 1)) (n + 2 - j.val)
            (by omega) (by omega) (by omega) (by omega) (by omega),
          hcc2 (j.val - 1) j.val j.val (n - (j.val - 1)) (n + 1 - j.val) (n + 2 - j.val)
            (by omega) (by omega) rfl (by omega) (by omega) (by omega),
          hcomm (j.val - 1) (n - (j.val - 1)) (x ⟨j.val - 1, h1⟩),
          ← V.add_smul]
      have hks : koszulSign k (j.val - 1) + koszulSign k j.val = 0 := by
        have hjeq : (j.val - 1) + 1 = j.val := by omega
        rw [← hjeq]; exact koszulSign_add_succ (j.val - 1)
      rw [hks, kvec_zero_smul]
    · -- Boundary case: j.val = n + 2 (only δ² term)
      simp only [hj1, hj2, ↓reduceDIte, kvec_add_zero]
      have hj1m : ¬ (j.val - 1 < n + 1) := by omega
      have h0 : 0 < j.val - 1 := by omega
      dsimp only [cechDeRhamDiff]
      simp only [h0, hj1m, ↓reduceDIte, kvec_add_zero]
      have hnat := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F (p + 1) q)
        (fun p q => cechDiff U p q)
        (by omega : (j.val - 1 - 1) + 1 = j.val - 1)
        (by omega : n - (j.val - 1 - 1) = n + 1 - (j.val - 1))
        ((cechDiff U (j.val - 1 - 1) (n - (j.val - 1 - 1))).toFun (x ⟨j.val - 1 - 1, by omega⟩))
      rw [hnat, hδ2, kvecCast2_zero (fun p q => F (p + 1) q), klin_map_zero]
  · -- Boundary case: j.val = 0 (only dR² term)
    have hj2 : j.val < n + 2 := by omega
    have h0 : j.val < n + 1 := by omega
    simp only [hj1, hj2, ↓reduceDIte, V.zero_add]
    dsimp only [cechDeRhamDiff]
    simp only [hj1, h0, ↓reduceDIte]
    rw [(F j.val (n + 1 - j.val)).zero_add,
        (dR j.val (n + 1 - j.val)).map_smul,
        (kVecCast2 F rfl (by omega : (n + 1 - j.val) + 1 = n + 2 - j.val)).map_smul]
    have hnat := kvecCast2_nat_map (F₁ := F) (F₂ := fun p q => F p (q + 1))
      (fun p q => dR p q)
      (rfl : j.val = j.val)
      (by omega : (n - j.val) + 1 = n + 1 - j.val)
      ((dR j.val (n - j.val)).toFun (x ⟨j.val, h0⟩))
    rw [hnat, hdR2, kvecCast2_zero (fun p q => F p (q + 1)), klin_map_zero,
        kvec_smul_zero, kvec_smul_zero]

-- Finite enumeration structure for tensor-product / finite-product distributivity
private structure FinEnum (α : Type) where
  card : Nat
  toFun : Fin card → α
  invFun : α → Fin card
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ a, toFun (invFun a) = a

private def finEnumFin (n : Nat) : FinEnum (Fin n) where
  card := n
  toFun i := i
  invFun i := i
  left_inv _ := rfl
  right_inv _ := rfl

private def finEnumFun (r m : Nat) : FinEnum (Fin r → Fin m) :=
  match r with
  | 0 =>
    { card := 1
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ⟨0, by omega⟩
      left_inv := fun i => Fin.ext (by omega)
      right_inv := fun f => funext (fun i => Fin.elim0 i) }
  | r' + 1 =>
    let e := finEnumFun r' m
    if hm : m = 0 then
      { card := 0
        toFun := fun i => Fin.elim0 i
        invFun := fun f => Fin.elim0 (hm ▸ f ⟨0, by omega⟩)
        left_inv := fun i => Fin.elim0 i
        right_inv := fun f => Fin.elim0 (hm ▸ f ⟨0, by omega⟩) }
    else
      have hm_pos : 0 < m := by omega
      { card := m * e.card
        toFun := fun idx j =>
          if h0 : j.val = 0 then
            ⟨idx.val % m, Nat.mod_lt _ hm_pos⟩
          else
            e.toFun ⟨idx.val / m, (Nat.div_lt_iff_lt_mul hm_pos).2 (by rw [Nat.mul_comm e.card m]; exact idx.isLt)⟩
              ⟨j.val - 1, by omega⟩
        invFun := fun f =>
          let tail : Fin r' → Fin m := fun j => f ⟨j.val + 1, by omega⟩
          let q := (e.invFun tail).val
          let rem := (f ⟨0, by omega⟩).val
          ⟨q * m + rem, by
            have hq : q < e.card := (e.invFun tail).isLt
            have hrem : rem < m := (f ⟨0, by omega⟩).isLt
            calc q * m + rem < q * m + m := Nat.add_lt_add_left hrem _
              _ = (q + 1) * m := by rw [Nat.succ_mul]
              _ ≤ e.card * m := Nat.mul_le_mul_right m hq
              _ = m * e.card := Nat.mul_comm _ _⟩
        left_inv := fun idx => by
          apply Fin.ext
          dsimp only
          have htail : (fun j : Fin r' =>
              if h0 : (⟨j.val + 1, by omega⟩ : Fin (r' + 1)).val = 0 then
                ⟨idx.val % m, Nat.mod_lt _ hm_pos⟩
              else
                e.toFun ⟨idx.val / m, (Nat.div_lt_iff_lt_mul hm_pos).2 (by rw [Nat.mul_comm e.card m]; exact idx.isLt)⟩
                  ⟨(⟨j.val + 1, by omega⟩ : Fin (r' + 1)).val - 1, by omega⟩) =
              e.toFun ⟨idx.val / m, (Nat.div_lt_iff_lt_mul hm_pos).2 (by rw [Nat.mul_comm e.card m]; exact idx.isLt)⟩ := by
            funext j
            have hne : j.val + 1 ≠ 0 := by omega
            simp only [hne, ↓reduceDIte]
            exact congrArg _ (Fin.ext (Nat.add_sub_cancel j.val 1))
          rw [htail, e.left_inv]
          simp only [↓reduceDIte]
          rw [Nat.mul_comm (idx.val / m) m]
          exact Nat.div_add_mod idx.val m
        right_inv := fun f => by
          funext j
          dsimp only
          let tail : Fin r' → Fin m := fun i => f ⟨i.val + 1, by omega⟩
          let q := (e.invFun tail).val
          let rem := (f ⟨0, by omega⟩).val
          have hrem : rem < m := (f ⟨0, by omega⟩).isLt
          by_cases h0 : j.val = 0
          · simp only [h0, ↓reduceDIte]
            apply Fin.ext
            change (q * m + rem) % m = (f j).val
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
            have hj : j = ⟨0, by omega⟩ := Fin.ext h0
            rw [hj]
          · simp only [h0, ↓reduceDIte]
            have hdiv : (q * m + rem) / m = q := by
              rw [Nat.mul_comm q m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hrem, Nat.add_zero]
            have hidx : (⟨(q * m + rem) / m, (Nat.div_lt_iff_lt_mul hm_pos).2
                (by
                  have hq : q < e.card := (e.invFun tail).isLt
                  calc q * m + rem < q * m + m := Nat.add_lt_add_left hrem _
                    _ = (q + 1) * m := by rw [Nat.succ_mul]
                    _ ≤ e.card * m := Nat.mul_le_mul_right m hq)⟩ : Fin e.card) = e.invFun tail :=
              Fin.ext hdiv
            rw [hidx, e.right_inv]
            dsimp only [tail]
            congr 1; apply Fin.ext; dsimp only; omega }

-- Pointwise KLinEquiv on KPi
private def kpi_equiv_of_pointwise {ι : Type} {F G : ι → KVec k}
    (e : ∀ i, KLinEquiv (F i) (G i)) : KLinEquiv (KPi ι F) (KPi ι G) where
  toLin :=
    { toFun := fun x i => (e i).toLin.toFun (x i)
      map_add := fun x y => funext (fun i => (e i).toLin.map_add (x i) (y i))
      map_smul := fun a x => funext (fun i => (e i).toLin.map_smul a (x i)) }
  invLin :=
    { toFun := fun y i => (e i).invLin.toFun (y i)
      map_add := fun x y => funext (fun i => (e i).invLin.map_add (x i) (y i))
      map_smul := fun a x => funext (fun i => (e i).invLin.map_smul a (x i)) }
  left_inv x := funext (fun i => (e i).left_inv (x i))
  right_inv y := funext (fun i => (e i).right_inv (y i))

-- Currying KPi α (fun a => KPi β (F a)) ≃ KPi (α × β) (fun p => F p.1 p.2)
private def kpi_curry {α β : Type} (F : α → β → KVec k) :
    KLinEquiv (KPi α (fun a => KPi β (fun b => F a b)))
              (KPi (α × β) (fun p => F p.1 p.2)) where
  toLin :=
    { toFun := fun x p => x p.1 p.2
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  invLin :=
    { toFun := fun y a b => y (a, b)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  left_inv _ := rfl
  right_inv _ := rfl

-- Finite-product / tensor distributivity on the left: (∏_{i ∈ ι} F i) ⊗ W ≃ ∏_{i ∈ ι} (F i ⊗ W)
private def ktensor_kpi_left {ι : Type} (enum : FinEnum ι) (F : ι → KVec k) (W : KVec k) :
    KLinEquiv (KTensor (KPi ι F) W) (KPi ι (fun i => KTensor (F i) W)) := by
  haveI : DecidableEq ι := fun a b =>
    if h : enum.invFun a = enum.invFun b then
      isTrue (by rw [← enum.right_inv a, ← enum.right_inv b, h])
    else isFalse (fun hab => h (congrArg enum.invFun hab))
  let proj : ∀ i : ι, KLinMap (KPi ι F) (F i) := fun i =>
    { toFun := fun x => x i, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  let inj : ∀ i : ι, KLinMap (F i) (KPi ι F) := fun i =>
    { toFun := fun v j => if h : j = i then h ▸ v else (F j).zero
      map_add := fun a b => funext (fun j => by
        dsimp only [KPi]
        by_cases h : j = i
        · subst h; simp only [↓reduceDIte]
        · simp only [h, ↓reduceDIte]; exact ((F j).zero_add _).symm)
      map_smul := fun c a => funext (fun j => by
        dsimp only [KPi]
        by_cases h : j = i
        · subst h; simp only [↓reduceDIte]
        · simp only [h, ↓reduceDIte]; exact (kvec_smul_zero _ c).symm) }
  let toLin : KLinMap (KTensor (KPi ι F) W) (KPi ι (fun i => KTensor (F i) W)) :=
    { toFun := fun t i => (KTensor.map (proj i) (KLinMap.id W)).toFun t
      map_add := fun t₁ t₂ => funext (fun i => (KTensor.map (proj i) (KLinMap.id W)).map_add t₁ t₂)
      map_smul := fun a t => funext (fun i => (KTensor.map (proj i) (KLinMap.id W)).map_smul a t) }
  let invLin : KLinMap (KPi ι (fun i => KTensor (F i) W)) (KTensor (KPi ι F) W) :=
    { toFun := fun y =>
        kVecFinSum (KTensor (KPi ι F) W) (fun r : Fin enum.card =>
          (KTensor.map (inj (enum.toFun r)) (KLinMap.id W)).toFun (y (enum.toFun r)))
      map_add := fun y₁ y₂ => by
        rw [← kvec_finSum_add]
        apply kvec_finSum_congr; intro r
        exact (KTensor.map (inj (enum.toFun r)) (KLinMap.id W)).map_add _ _
      map_smul := fun a y => by
        rw [← kvec_finSum_smul]
        apply kvec_finSum_congr; intro r
        exact (KTensor.map (inj (enum.toFun r)) (KLinMap.id W)).map_smul a _ }
  refine ⟨toLin, invLin, ?_, ?_⟩
  · intro t
    have hcomp : klin_comp invLin toLin = KLinMap.id (KTensor (KPi ι F) W) := by
      apply ktensor_ext; intro x w
      change kVecFinSum (KTensor (KPi ι F) W) (fun r : Fin enum.card =>
        pureTensor ((inj (enum.toFun r)).toFun (x (enum.toFun r))) w) = pureTensor x w
      -- Show ∑_r pureTensor (inj (toFun r) (x (toFun r))) w = pureTensor (∑_r inj (toFun r) (x (toFun r))) w
      have hsum_pure : ∀ (N : Nat) (g : Fin N → (KPi ι F).carrier),
          kVecFinSum (KTensor (KPi ι F) W) (fun r => pureTensor (g r) w) =
          pureTensor (kVecFinSum (KPi ι F) g) w := by
        intro N; induction N with
        | zero => intro _; exact (pureTensor_zero_left (V := KPi ι F) (W := W) w).symm
        | succ d ih =>
          intro g
          change (KTensor (KPi ι F) W).add (kVecFinSum _ _) (pureTensor (g (Fin.last d)) w) =
            pureTensor ((KPi ι F).add (kVecFinSum (KPi ι F) _) (g (Fin.last d))) w
          rw [ih, pureTensor_add_left]
      rw [hsum_pure]
      congr 1
      funext j
      have hpt : ∀ {N : Nat} (g : Fin N → (KPi ι F).carrier),
          (kVecFinSum (KPi ι F) g) j = kVecFinSum (F j) (fun r => g r j) := by
        intro N g; induction N with
        | zero => rfl
        | succ d ih =>
          change (F j).add (kVecFinSum (KPi ι F) (fun r : Fin d => g r.castSucc) j) (g (Fin.last d) j) = _
          rw [ih]; rfl
      rw [hpt, kvec_finSum_single (F j) (enum.invFun j)]
      · dsimp only [inj]
        have heq : j = enum.toFun (enum.invFun j) := (enum.right_inv j).symm
        rw [dif_pos heq]
        have hcast : ∀ {a b : ι} (h : a = b), h ▸ x b = x a := fun h => by subst h; rfl
        exact hcast heq
      · intro r hr
        dsimp only [inj]
        have hne : j ≠ enum.toFun r := fun h => hr (by rw [← enum.left_inv r, ← h])
        simp only [hne, ↓reduceDIte]
    exact congrArg (fun χ => χ.toFun t) hcomp
  · intro y
    funext j
    change (KTensor.map (proj j) (KLinMap.id W)).toFun
      (kVecFinSum (KTensor (KPi ι F) W) (fun r : Fin enum.card =>
        (KTensor.map (inj (enum.toFun r)) (KLinMap.id W)).toFun (y (enum.toFun r)))) = y j
    rw [klin_map_finSum, kvec_finSum_single (KTensor (F j) W) (enum.invFun j)]
    · have heq : enum.toFun (enum.invFun j) = j := enum.right_inv j
      have haux : ∀ (i : ι) (h : i = j),
          (KTensor.map (proj j) (KLinMap.id W)).toFun
            ((KTensor.map (inj i) (KLinMap.id W)).toFun (y i)) = y j := by
        intro i h; subst h
        have hid : klin_comp (KTensor.map (proj i) (KLinMap.id W))
                             (KTensor.map (inj i) (KLinMap.id W)) =
                   KLinMap.id (KTensor (F i) W) := by
          apply ktensor_ext; intro v w
          change pureTensor (if h : i = i then h ▸ v else (F i).zero) w = pureTensor v w
          simp only [↓reduceDIte]
        exact congrArg (fun χ => χ.toFun (y i)) hid
      exact haux (enum.toFun (enum.invFun j)) heq
    · intro r hr
      have hne : j ≠ enum.toFun r := fun h => hr (by rw [← enum.left_inv r, ← h])
      have hz : klin_comp (KTensor.map (proj j) (KLinMap.id W))
                          (KTensor.map (inj (enum.toFun r)) (KLinMap.id W)) =
                klin_zero (KTensor (F (enum.toFun r)) W) (KTensor (F j) W) := by
        apply ktensor_ext; intro v w
        change pureTensor (if h : j = enum.toFun r then h ▸ v else (F j).zero) w = (KTensor (F j) W).zero
        simp only [hne, ↓reduceDIte]
        exact pureTensor_zero_left w
      exact congrArg (fun χ => χ.toFun (y (enum.toFun r))) hz

-- Finite-product / tensor distributivity on the right: V ⊗ (∏_{i ∈ ι} G i) ≃ ∏_{i ∈ ι} (V ⊗ G i)
private def ktensor_kpi_right {ι : Type} (enum : FinEnum ι) (V : KVec k) (G : ι → KVec k) :
    KLinEquiv (KTensor V (KPi ι G)) (KPi ι (fun i => KTensor V (G i))) := by
  haveI : DecidableEq ι := fun a b =>
    if h : enum.invFun a = enum.invFun b then
      isTrue (by rw [← enum.right_inv a, ← enum.right_inv b, h])
    else isFalse (fun hab => h (congrArg enum.invFun hab))
  let proj : ∀ i : ι, KLinMap (KPi ι G) (G i) := fun i =>
    { toFun := fun x => x i, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  let inj : ∀ i : ι, KLinMap (G i) (KPi ι G) := fun i =>
    { toFun := fun w j => if h : j = i then h ▸ w else (G j).zero
      map_add := fun a b => funext (fun j => by
        dsimp only [KPi]
        by_cases h : j = i
        · subst h; simp only [↓reduceDIte]
        · simp only [h, ↓reduceDIte]; exact ((G j).zero_add _).symm)
      map_smul := fun c a => funext (fun j => by
        dsimp only [KPi]
        by_cases h : j = i
        · subst h; simp only [↓reduceDIte]
        · simp only [h, ↓reduceDIte]; exact (kvec_smul_zero _ c).symm) }
  let toLin : KLinMap (KTensor V (KPi ι G)) (KPi ι (fun i => KTensor V (G i))) :=
    { toFun := fun t i => (KTensor.map (KLinMap.id V) (proj i)).toFun t
      map_add := fun t₁ t₂ => funext (fun i => (KTensor.map (KLinMap.id V) (proj i)).map_add t₁ t₂)
      map_smul := fun a t => funext (fun i => (KTensor.map (KLinMap.id V) (proj i)).map_smul a t) }
  let invLin : KLinMap (KPi ι (fun i => KTensor V (G i))) (KTensor V (KPi ι G)) :=
    { toFun := fun y =>
        kVecFinSum (KTensor V (KPi ι G)) (fun r : Fin enum.card =>
          (KTensor.map (KLinMap.id V) (inj (enum.toFun r))).toFun (y (enum.toFun r)))
      map_add := fun y₁ y₂ => by
        rw [← kvec_finSum_add]
        apply kvec_finSum_congr; intro r
        exact (KTensor.map (KLinMap.id V) (inj (enum.toFun r))).map_add _ _
      map_smul := fun a y => by
        rw [← kvec_finSum_smul]
        apply kvec_finSum_congr; intro r
        exact (KTensor.map (KLinMap.id V) (inj (enum.toFun r))).map_smul a _ }
  refine ⟨toLin, invLin, ?_, ?_⟩
  · intro t
    have hcomp : klin_comp invLin toLin = KLinMap.id (KTensor V (KPi ι G)) := by
      apply ktensor_ext; intro v x
      change kVecFinSum (KTensor V (KPi ι G)) (fun r : Fin enum.card =>
        pureTensor v ((inj (enum.toFun r)).toFun (x (enum.toFun r)))) = pureTensor v x
      have hsum_pure : ∀ (N : Nat) (g : Fin N → (KPi ι G).carrier),
          kVecFinSum (KTensor V (KPi ι G)) (fun r => pureTensor v (g r)) =
          pureTensor v (kVecFinSum (KPi ι G) g) := by
        intro N; induction N with
        | zero => intro _; exact (pureTensor_zero_right (V := V) (W := KPi ι G) v).symm
        | succ d ih =>
          intro g
          change (KTensor V (KPi ι G)).add (kVecFinSum _ _) (pureTensor v (g (Fin.last d))) =
            pureTensor v ((KPi ι G).add (kVecFinSum (KPi ι G) _) (g (Fin.last d)))
          rw [ih, pureTensor_add_right]
      rw [hsum_pure]
      congr 1
      funext j
      have hpt : ∀ {N : Nat} (g : Fin N → (KPi ι G).carrier),
          (kVecFinSum (KPi ι G) g) j = kVecFinSum (G j) (fun r => g r j) := by
        intro N g; induction N with
        | zero => rfl
        | succ d ih =>
          change (G j).add (kVecFinSum (KPi ι G) (fun r : Fin d => g r.castSucc) j) (g (Fin.last d) j) = _
          rw [ih]; rfl
      rw [hpt, kvec_finSum_single (G j) (enum.invFun j)]
      · dsimp only [inj]
        have heq : j = enum.toFun (enum.invFun j) := (enum.right_inv j).symm
        rw [dif_pos heq]
        have hcast : ∀ {a b : ι} (h : a = b), h ▸ x b = x a := fun h => by subst h; rfl
        exact hcast heq
      · intro r hr
        dsimp only [inj]
        have hne : j ≠ enum.toFun r := fun h => hr (by rw [← enum.left_inv r, ← h])
        simp only [hne, ↓reduceDIte]
    exact congrArg (fun χ => χ.toFun t) hcomp
  · intro y
    funext j
    change (KTensor.map (KLinMap.id V) (proj j)).toFun
      (kVecFinSum (KTensor V (KPi ι G)) (fun r : Fin enum.card =>
        (KTensor.map (KLinMap.id V) (inj (enum.toFun r))).toFun (y (enum.toFun r)))) = y j
    rw [klin_map_finSum, kvec_finSum_single (KTensor V (G j)) (enum.invFun j)]
    · have heq : enum.toFun (enum.invFun j) = j := enum.right_inv j
      have haux : ∀ (i : ι) (h : i = j),
          (KTensor.map (KLinMap.id V) (proj j)).toFun
            ((KTensor.map (KLinMap.id V) (inj i)).toFun (y i)) = y j := by
        intro i h; subst h
        have hid : klin_comp (KTensor.map (KLinMap.id V) (proj i))
                             (KTensor.map (KLinMap.id V) (inj i)) =
                   KLinMap.id (KTensor V (G i)) := by
          apply ktensor_ext; intro v w
          change pureTensor v (if h : i = i then h ▸ w else (G i).zero) = pureTensor v w
          simp only [↓reduceDIte]
        exact congrArg (fun χ => χ.toFun (y i)) hid
      exact haux (enum.toFun (enum.invFun j)) heq
    · intro r hr
      have hne : j ≠ enum.toFun r := fun h => hr (by rw [← enum.left_inv r, ← h])
      have hz : klin_comp (KTensor.map (KLinMap.id V) (proj j))
                          (KTensor.map (KLinMap.id V) (inj (enum.toFun r))) =
                klin_zero (KTensor V (G (enum.toFun r))) (KTensor V (G j)) := by
        apply ktensor_ext; intro v w
        change pureTensor v (if h : j = enum.toFun r then h ▸ w else (G j).zero) = (KTensor V (G j)).zero
        simp only [hne, ↓reduceDIte]
        exact pureTensor_zero_right v
      exact congrArg (fun χ => χ.toFun (y (enum.toFun r))) hz

-- Degreewise isomorphism Tot^d(Č(U) ⊗ Č(V)) ≃ prodCechDeRhamObj U V d
private def prodCechEquiv {m n : Nat} (U : FiniteAffineDeRhamCover k m)
    (V : FiniteAffineDeRhamCover k n)
    (hU : ∀ d x, (cechDeRhamDiff U (d + 1)).toFun ((cechDeRhamDiff U d).toFun x) =
      (cechDeRhamObj U (d + 2)).zero)
    (hV : ∀ d x, (cechDeRhamDiff V (d + 1)).toFun ((cechDeRhamDiff V d).toFun x) =
      (cechDeRhamObj V (d + 2)).zero)
    (d : Nat) :
    KLinEquiv (tensorTotObj ⟨cechDeRhamObj U, cechDeRhamDiff U, hU⟩
                            ⟨cechDeRhamObj V, cechDeRhamDiff V, hV⟩ d)
              (prodCechDeRhamObj U V d) :=
  kpi_equiv_of_pointwise (fun a : Fin (d + 1) =>
    kequiv_trans
      (ktensor_kpi_left (finEnumFin (a.val + 1))
        (fun p₁ => cechDeRhamBiObj U p₁.val (a.val - p₁.val))
        (cechDeRhamObj V (d - a.val)))
      (kpi_equiv_of_pointwise (fun p₁ : Fin (a.val + 1) =>
        kequiv_trans
          (ktensor_kpi_right (finEnumFin (d - a.val + 1))
            (cechDeRhamBiObj U p₁.val (a.val - p₁.val))
            (fun p₂ => cechDeRhamBiObj V p₂.val (d - a.val - p₂.val)))
          (kpi_equiv_of_pointwise (fun p₂ : Fin (d - a.val + 1) =>
            kequiv_trans
              (ktensor_kpi_left (finEnumFun (p₁.val + 1) m)
                (fun t₁ => (U.omega p₁.val t₁).obj (a.val - p₁.val))
                (cechDeRhamBiObj V p₂.val (d - a.val - p₂.val)))
              (kequiv_trans
                (kpi_equiv_of_pointwise (fun t₁ =>
                  ktensor_kpi_right (finEnumFun (p₂.val + 1) n)
                    ((U.omega p₁.val t₁).obj (a.val - p₁.val))
                    (fun t₂ => (V.omega p₂.val t₂).obj (d - a.val - p₂.val))))
                (kpi_curry (fun t₁ t₂ =>
                  KTensor ((U.omega p₁.val t₁).obj (a.val - p₁.val))
                          ((V.omega p₂.val t₂).obj (d - a.val - p₂.val))))))))))

-- Part 2 theorem: Global Čech–de Rham Künneth for finite affine covers with affine diagonal
private theorem part2_cech_kunneth (m n : Nat)
    (U : FiniteAffineDeRhamCover k m) (V : FiniteAffineDeRhamCover k n) :
    ∃ (hU : ∀ d x, (cechDeRhamDiff U (d + 1)).toFun ((cechDeRhamDiff U d).toFun x) =
          (cechDeRhamObj U (d + 2)).zero)
      (hV : ∀ d x, (cechDeRhamDiff V (d + 1)).toFun ((cechDeRhamDiff V d).toFun x) =
          (cechDeRhamObj V (d + 2)).zero)
      (dP : ∀ d, KLinMap (prodCechDeRhamObj U V d) (prodCechDeRhamObj U V (d + 1)))
      (hP : ∀ d x, (dP (d + 1)).toFun ((dP d).toFun x) = (prodCechDeRhamObj U V (d + 2)).zero)
      (hTot : ∀ d x,
        (tensorTotDiff ⟨cechDeRhamObj U, cechDeRhamDiff U, hU⟩
                       ⟨cechDeRhamObj V, cechDeRhamDiff V, hV⟩ (d + 1)).toFun
          ((tensorTotDiff ⟨cechDeRhamObj U, cechDeRhamDiff U, hU⟩
                          ⟨cechDeRhamObj V, cechDeRhamDiff V, hV⟩ d).toFun x) =
        (tensorTotObj ⟨cechDeRhamObj U, cechDeRhamDiff U, hU⟩
                      ⟨cechDeRhamObj V, cechDeRhamDiff V, hV⟩ (d + 2)).zero),
      let CU : CochainComplex k := ⟨cechDeRhamObj U, cechDeRhamDiff U, hU⟩
      let CV : CochainComplex k := ⟨cechDeRhamObj V, cechDeRhamDiff V, hV⟩
      let P : CochainComplex k := ⟨prodCechDeRhamObj U V, dP, hP⟩
      let TotUV : CochainComplex k := ⟨tensorTotObj CU CV, tensorTotDiff CU CV, hTot⟩
      Nonempty (CochainEquiv TotUV P) ∧
      (∀ d : Nat, Nonempty (KLinEquiv (kunnethDomain CU CV d) (Cohomology P d))) := by
  let hU := cechDeRhamDiff_comp_diff U
  let hV := cechDeRhamDiff_comp_diff V
  let CU : CochainComplex k := ⟨cechDeRhamObj U, cechDeRhamDiff U, hU⟩
  let CV : CochainComplex k := ⟨cechDeRhamObj V, cechDeRhamDiff V, hV⟩
  let hTot := tensorTotDiff_comp_diff CU CV
  let e : ∀ d, KLinEquiv (tensorTotObj CU CV d) (prodCechDeRhamObj U V d) :=
    fun d => prodCechEquiv U V hU hV d
  let dP : ∀ d, KLinMap (prodCechDeRhamObj U V d) (prodCechDeRhamObj U V (d + 1)) :=
    fun d => klin_comp (e (d + 1)).toLin (klin_comp (tensorTotDiff CU CV d) (e d).invLin)
  have hP : ∀ d x, (dP (d + 1)).toFun ((dP d).toFun x) = (prodCechDeRhamObj U V (d + 2)).zero := by
    intro d x
    change (e (d + 2)).toLin.toFun ((tensorTotDiff CU CV (d + 1)).toFun
      ((e (d + 1)).invLin.toFun ((e (d + 1)).toLin.toFun
        ((tensorTotDiff CU CV d).toFun ((e d).invLin.toFun x))))) = _
    rw [(e (d + 1)).left_inv, hTot, klin_map_zero]
  let P : CochainComplex k := ⟨prodCechDeRhamObj U V, dP, hP⟩
  let TotUV : CochainComplex k := ⟨tensorTotObj CU CV, tensorTotDiff CU CV, hTot⟩
  let ce : CochainEquiv TotUV P :=
    { toMap :=
        { f := fun d => (e d).toLin
          comm := fun d x => by
            change (e (d + 1)).toLin.toFun ((tensorTotDiff CU CV d).toFun
              ((e d).invLin.toFun ((e d).toLin.toFun x))) =
              (e (d + 1)).toLin.toFun ((tensorTotDiff CU CV d).toFun x)
            rw [(e d).left_inv] }
      invMap :=
        { f := fun d => (e d).invLin
          comm := fun d x => by
            change (tensorTotDiff CU CV d).toFun ((e d).invLin.toFun x) =
              (e (d + 1)).invLin.toFun ((e (d + 1)).toLin.toFun
                ((tensorTotDiff CU CV d).toFun ((e d).invLin.toFun x)))
            rw [(e (d + 1)).left_inv] }
      left_inv := fun d x => (e d).left_inv x
      right_inv := fun d y => (e d).right_inv y }
  refine ⟨hU, hV, dP, hP, hTot, ⟨ce⟩, fun d => ?_⟩
  rcases part1a_kunneth CU CV hTot d with ⟨κ, _, hκ_bij⟩
  exact ⟨kequiv_trans (kequiv_of_bijective κ hκ_bij)
    (kequiv_of_bijective (ce.toMap.onCohomology d) (cochainEquiv_isQuasiIso ce d))⟩

end CechDeRham


/-! ### Section 4: Part 3a — Explicit `𝔸¹_k × 𝔸¹_k = 𝔸²_k` Künneth & Char `p > 0` Infinite-Dimensionality -/

section AffineExamples

variable {k : Type} [Field k]

-- Helper: KTensor with KZero vanishes
private lemma ktensor_kzero_left (W : KVec k) (t : (KTensor (KZero k) W).carrier) :
    t = (KTensor (KZero k) W).zero := by
  have h : KLinMap.id (KTensor (KZero k) W) = klin_zero (KTensor (KZero k) W) (KTensor (KZero k) W) := by
    apply ktensor_ext; intro u w
    exact pureTensor_zero_left (V := KZero k) (W := W) w
  exact congrArg (fun χ => χ.toFun t) h

private lemma ktensor_kzero_right (V : KVec k) (t : (KTensor V (KZero k)).carrier) :
    t = (KTensor V (KZero k)).zero := by
  have h : KLinMap.id (KTensor V (KZero k)) = klin_zero (KTensor V (KZero k)) (KTensor V (KZero k)) := by
    apply ktensor_ext; intro v u
    exact pureTensor_zero_right (V := V) (W := KZero k) v
  exact congrArg (fun χ => χ.toFun t) h

private def kFinSum {N : Nat} (f : Fin N → k) : k :=
  match N with
  | 0 => 0
  | m + 1 => kFinSum (fun i : Fin m => f i.castSucc) + f (Fin.last m)

private lemma kfinSum_congr {N : Nat} {f g : Fin N → k} (h : ∀ i, f i = g i) :
    kFinSum f = kFinSum g := by
  induction N with
  | zero => rfl
  | succ m ih =>
    change kFinSum (fun i : Fin m => f i.castSucc) + f (Fin.last m) =
      kFinSum (fun i : Fin m => g i.castSucc) + g (Fin.last m)
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private lemma kfinSum_zero (N : Nat) : kFinSum (fun _ : Fin N => (0 : k)) = 0 := by
  induction N with
  | zero => rfl
  | succ m ih =>
    change kFinSum (fun _ : Fin m => (0 : k)) + 0 = 0
    rw [ih, add_zero]

private lemma kfinSum_single {N : Nat} (i : Fin N) {f : Fin N → k}
    (h : ∀ j, j ≠ i → f j = 0) : kFinSum f = f i := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    change kFinSum (fun j : Fin m => f j.castSucc) + f (Fin.last m) = f i
    by_cases hi : i.val < m
    · have hne : Fin.last m ≠ i := fun heq => by
        have := congrArg Fin.val heq; change m = i.val at this; omega
      rw [h (Fin.last m) hne, add_zero]
      have h1 := ih ⟨i.val, hi⟩ (f := fun j : Fin m => f j.castSucc) (fun j hj => by
        apply h j.castSucc
        intro heq
        have hv : j.val = i.val := congrArg Fin.val heq
        exact hj (Fin.ext hv))
      exact h1.trans (congrArg f (Fin.ext rfl))
    · have hieq : i = Fin.last m := Fin.ext (by change i.val = m; omega)
      subst hieq
      have hz : ∀ j : Fin m, f j.castSucc = 0 := fun j =>
        h j.castSucc (fun heq => by have := congrArg Fin.val heq; change j.val = m at this; omega)
      rw [kfinSum_congr hz, kfinSum_zero, zero_add]

-- Evaluation of kVecFinSum in Poly1 k
private lemma poly1_finSum_apply {N : Nat} (g : Fin N → (Poly1 k).carrier) (d : Nat) :
    (kVecFinSum (Poly1 k) g).1 d = kFinSum (fun i => (g i).1 d) := by
  induction N with
  | zero => rfl
  | succ m ih =>
    change (kVecFinSum (Poly1 k) (fun i : Fin m => g i.castSucc)).1 d + (g (Fin.last m)).1 d = _
    rw [ih]; rfl

-- Evaluation of kVecFinSum in Poly2 k
private lemma poly2_finSum_apply {N : Nat} (g : Fin N → (Poly2 k).carrier) (a b : Nat) :
    (kVecFinSum (Poly2 k) g).1 a b = kFinSum (fun i => (g i).1 a b) := by
  induction N with
  | zero => rfl
  | succ m ih =>
    change (kVecFinSum (Poly2 k) (fun i : Fin m => g i.castSucc)).1 a b + (g (Fin.last m)).1 a b = _
    rw [ih]; rfl

-- Finite-sum expansion of f ∈ Poly1 k in the monomial basis mono1
private lemma poly1_eq_finSum_mono1 (f : (Poly1 k).carrier) (N : Nat)
    (hN : ∀ d, N ≤ d → f.1 d = 0) :
    f = kVecFinSum (Poly1 k) (fun i : Fin N => (Poly1 k).smul (f.1 i.val) (mono1 i.val)) := by
  apply Subtype.ext; funext d
  rw [poly1_finSum_apply]
  by_cases hd : d < N
  · rw [kfinSum_single ⟨d, hd⟩]
    · change f.1 d = f.1 d * (if d = d then (1 : k) else 0)
      simp only [↓reduceIte, mul_one]
    · intro i hi
      have hne : d ≠ i.val := fun h => hi (Fin.ext h.symm)
      change f.1 i.val * (if d = i.val then (1 : k) else 0) = 0
      simp only [hne, ↓reduceIte, k_mul_zero]
  · rw [hN d (by omega)]
    symm
    have hz : ∀ i : Fin N, ((Poly1 k).smul (f.1 i.val) (mono1 i.val)).1 d = 0 := by
      intro i
      have hne : d ≠ i.val := by omega
      change f.1 i.val * (if d = i.val then (1 : k) else 0) = 0
      simp only [hne, ↓reduceIte, k_mul_zero]
    rw [kfinSum_congr hz, kfinSum_zero]

-- Helper: extending a double finite sum in a KVec k when extra terms vanish
private lemma kvec_finSum_extend (V : KVec k) {M N : Nat} (hMN : M ≤ N)
    (g : Nat → V.carrier) (hzero : ∀ i, M ≤ i → g i = V.zero) :
    kVecFinSum V (fun i : Fin M => g i.val) = kVecFinSum V (fun i : Fin N => g i.val) := by
  induction N with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0; rfl
  | succ d ih =>
    by_cases hMd : M ≤ d
    · change kVecFinSum V (fun i : Fin M => g i.val) =
        V.add (kVecFinSum V (fun i : Fin d => g i.val)) (g d)
      rw [← ih hMd, hzero d hMd, kvec_add_zero]
    · have hEq : M = d + 1 := by omega
      subst hEq; rfl

-- Canonical isomorphism k[x] ⊗_k k[y] ≃ k[x, y]
private noncomputable def polyTensorEquiv : KLinEquiv (KTensor (Poly1 k) (Poly1 k)) (Poly2 k) := by
  let toLin : KLinMap (KTensor (Poly1 k) (Poly1 k)) (Poly2 k) :=
    KTensor.lift
      (fun f g => ⟨fun i j => f.1 i * g.1 j, by
        rcases f.2 with ⟨Nf, hf⟩; rcases g.2 with ⟨Ng, hg⟩
        exact ⟨Nf + Ng, fun i j hij => by
          dsimp only
          cases hij with
          | inl hi => rw [hf i (by omega), k_zero_mul]
          | inr hj => rw [hg j (by omega), k_mul_zero]⟩⟩)
      (fun f₁ f₂ g => Subtype.ext (funext (fun i => funext (fun j => add_mul (f₁.1 i) (f₂.1 i) (g.1 j)))))
      (fun f g₁ g₂ => Subtype.ext (funext (fun i => funext (fun j => mul_add (f.1 i) (g₁.1 j) (g₂.1 j)))))
      (fun a f g => Subtype.ext (funext (fun i => funext (fun j => mul_assoc a (f.1 i) (g.1 j)))))
      (fun a f g => Subtype.ext (funext (fun i => funext (fun j => by
        change f.1 i * (a * g.1 j) = a * (f.1 i * g.1 j)
        rw [← mul_assoc, mul_comm (f.1 i) a, mul_assoc]))))
  let T := KTensor (Poly1 k) (Poly1 k)
  let invAux : (Poly2 k).carrier → Nat → T.carrier := fun h N =>
    kVecFinSum T (fun i : Fin N =>
      kVecFinSum T (fun j : Fin N =>
        T.smul (h.1 i.val j.val) (pureTensor (mono1 i.val) (mono1 j.val))))
  have hinvAux_indep : ∀ (h : (Poly2 k).carrier) (M N : Nat),
      M ≤ N → (∀ i j, M ≤ i ∨ M ≤ j → h.1 i j = 0) → invAux h M = invAux h N := by
    intro h M N hMN hM
    dsimp only [invAux]
    have hinner : ∀ i : Fin M,
        kVecFinSum T (fun j : Fin M => T.smul (h.1 i.val j.val) (pureTensor (mono1 i.val) (mono1 j.val))) =
        kVecFinSum T (fun j : Fin N => T.smul (h.1 i.val j.val) (pureTensor (mono1 i.val) (mono1 j.val))) := by
      intro i
      exact kvec_finSum_extend T hMN
        (fun j => T.smul (h.1 i.val j) (pureTensor (mono1 i.val) (mono1 j)))
        (fun j hj => by rw [hM i.val j (Or.inr hj), kvec_zero_smul])
    rw [kvec_finSum_congr T hinner]
    exact kvec_finSum_extend T hMN
      (fun i => kVecFinSum T (fun j : Fin N => T.smul (h.1 i j.val) (pureTensor (mono1 i) (mono1 j.val))))
      (fun i hi => by
        have hz : ∀ j : Fin N, T.smul (h.1 i j.val) (pureTensor (mono1 i) (mono1 j.val)) = T.zero := by
          intro j; rw [hM i j.val (Or.inl hi), kvec_zero_smul]
        rw [kvec_finSum_congr T hz, kvec_finSum_zero])
  have hinvAux_eq : ∀ (h : (Poly2 k).carrier) (N : Nat),
      (∀ i j, N ≤ i ∨ N ≤ j → h.1 i j = 0) → invAux h (Classical.choose h.2) = invAux h N := by
    intro h N hN
    let M := Classical.choose h.2
    have hM : ∀ i j, M ≤ i ∨ M ≤ j → h.1 i j = 0 := Classical.choose_spec h.2
    rw [hinvAux_indep h M (M + N) (by omega) hM, ← hinvAux_indep h N (M + N) (by omega) hN]
  let invLin : KLinMap (Poly2 k) T :=
    { toFun := fun h => invAux h (Classical.choose h.2)
      map_add := fun h₁ h₂ => by
        let N₁ := Classical.choose h₁.2
        let N₂ := Classical.choose h₂.2
        have hN₁ : ∀ i j, N₁ ≤ i ∨ N₁ ≤ j → h₁.1 i j = 0 := Classical.choose_spec h₁.2
        have hN₂ : ∀ i j, N₂ ≤ i ∨ N₂ ≤ j → h₂.1 i j = 0 := Classical.choose_spec h₂.2
        have hN12 : ∀ i j, (N₁ + N₂) ≤ i ∨ (N₁ + N₂) ≤ j → ((Poly2 k).add h₁ h₂).1 i j = 0 := by
          intro i j hij
          change h₁.1 i j + h₂.1 i j = 0
          rw [hN₁ i j (by omega), hN₂ i j (by omega), add_zero]
        rw [hinvAux_eq ((Poly2 k).add h₁ h₂) (N₁ + N₂) hN12,
            hinvAux_eq h₁ (N₁ + N₂) (fun i j hij => hN₁ i j (by omega)),
            hinvAux_eq h₂ (N₁ + N₂) (fun i j hij => hN₂ i j (by omega))]
        dsimp only [invAux]
        rw [← kvec_finSum_add]
        apply kvec_finSum_congr; intro i
        rw [← kvec_finSum_add]
        apply kvec_finSum_congr; intro j
        exact T.add_smul (h₁.1 i.val j.val) (h₂.1 i.val j.val) _
      map_smul := fun a h => by
        let N := Classical.choose h.2
        have hN : ∀ i j, N ≤ i ∨ N ≤ j → h.1 i j = 0 := Classical.choose_spec h.2
        have hNa : ∀ i j, N ≤ i ∨ N ≤ j → ((Poly2 k).smul a h).1 i j = 0 := by
          intro i j hij
          change a * h.1 i j = 0
          rw [hN i j hij, k_mul_zero]
        rw [hinvAux_eq ((Poly2 k).smul a h) N hNa]
        dsimp only [invAux]
        rw [← kvec_finSum_smul]
        apply kvec_finSum_congr; intro i
        rw [← kvec_finSum_smul]
        apply kvec_finSum_congr; intro j
        exact T.mul_smul a (h.1 i.val j.val) _ }
  refine ⟨toLin, invLin, ?_, ?_⟩
  · intro t
    have hcomp : klin_comp invLin toLin = KLinMap.id T := by
      apply ktensor_ext; intro f g
      rcases f.2 with ⟨Nf, hf⟩
      rcases g.2 with ⟨Ng, hg⟩
      let N := Nf + Ng
      have hN : ∀ i j, N ≤ i ∨ N ≤ j → (toLin.toFun (pureTensor f g)).1 i j = 0 := by
        intro i j hij
        change f.1 i * g.1 j = 0
        cases hij with
        | inl hi => rw [hf i (by omega), k_zero_mul]
        | inr hj => rw [hg j (by omega), k_mul_zero]
      change invLin.toFun (toLin.toFun (pureTensor f g)) = pureTensor f g
      dsimp only [invLin]
      rw [hinvAux_eq (toLin.toFun (pureTensor f g)) N hN]
      dsimp only [invAux]
      -- Pull pureTensor out of double sum
      have hsum_left : ∀ (M : Nat) (u : Fin M → (Poly1 k).carrier) (v : (Poly1 k).carrier),
          kVecFinSum T (fun i => pureTensor (u i) v) = pureTensor (kVecFinSum (Poly1 k) u) v := by
        intro M; induction M with
        | zero => intro _ v; exact (pureTensor_zero_left (V := Poly1 k) (W := Poly1 k) v).symm
        | succ d ih =>
          intro u v
          change T.add (kVecFinSum T _) (pureTensor (u (Fin.last d)) v) =
            pureTensor ((Poly1 k).add (kVecFinSum (Poly1 k) _) (u (Fin.last d))) v
          rw [ih, pureTensor_add_left]
      have hsum_right : ∀ (M : Nat) (u : (Poly1 k).carrier) (v : Fin M → (Poly1 k).carrier),
          kVecFinSum T (fun j => pureTensor u (v j)) = pureTensor u (kVecFinSum (Poly1 k) v) := by
        intro M; induction M with
        | zero => intro u _; exact (pureTensor_zero_right (V := Poly1 k) (W := Poly1 k) u).symm
        | succ d ih =>
          intro u v
          change T.add (kVecFinSum T _) (pureTensor u (v (Fin.last d))) =
            pureTensor u ((Poly1 k).add (kVecFinSum (Poly1 k) _) (v (Fin.last d)))
          rw [ih, pureTensor_add_right]
      have hrow : ∀ i : Fin N,
          kVecFinSum T (fun j : Fin N =>
            T.smul ((toLin.toFun (pureTensor f g)).1 i.val j.val) (pureTensor (mono1 i.val) (mono1 j.val))) =
          pureTensor ((Poly1 k).smul (f.1 i.val) (mono1 i.val))
            (kVecFinSum (Poly1 k) (fun j : Fin N => (Poly1 k).smul (g.1 j.val) (mono1 j.val))) := by
        intro i
        rw [← hsum_right]
        apply kvec_finSum_congr; intro j
        change T.smul (f.1 i.val * g.1 j.val) (pureTensor (mono1 i.val) (mono1 j.val)) = _
        rw [T.mul_smul, ← pureTensor_smul_right, ← pureTensor_smul_left]
      rw [kvec_finSum_congr T hrow, hsum_left,
          ← poly1_eq_finSum_mono1 f N (fun d hd => hf d (by omega)),
          ← poly1_eq_finSum_mono1 g N (fun d hd => hg d (by omega))]
    exact congrArg (fun χ => χ.toFun t) hcomp
  · intro h
    let N := Classical.choose h.2
    have hN : ∀ i j, N ≤ i ∨ N ≤ j → h.1 i j = 0 := Classical.choose_spec h.2
    apply Subtype.ext; funext a; funext b
    change (toLin.toFun (invAux h N)).1 a b = h.1 a b
    dsimp only [invAux]
    rw [klin_map_finSum, poly2_finSum_apply]
    have hinner : ∀ i : Fin N,
        (toLin.toFun (kVecFinSum T (fun j : Fin N =>
          T.smul (h.1 i.val j.val) (pureTensor (mono1 i.val) (mono1 j.val))))).1 a b =
        kFinSum (fun j : Fin N => h.1 i.val j.val * ((mono1 i.val).1 a * (mono1 j.val).1 b)) := by
      intro i
      rw [klin_map_finSum, poly2_finSum_apply]
      apply kfinSum_congr; intro j
      rw [toLin.map_smul]; rfl
    rw [kfinSum_congr hinner]
    by_cases hab : a < N ∧ b < N
    · rw [kfinSum_single ⟨a, hab.1⟩]
      · rw [kfinSum_single ⟨b, hab.2⟩]
        · change h.1 a b * ((if a = a then (1 : k) else 0) * (if b = b then (1 : k) else 0)) = h.1 a b
          simp only [↓reduceIte, mul_one]
        · intro j hj
          have hne : b ≠ j.val := fun heq => hj (Fin.ext heq.symm)
          change h.1 a j.val * ((mono1 a).1 a * (if b = j.val then (1 : k) else 0)) = 0
          simp only [hne, ↓reduceIte, k_mul_zero]
      · intro i hi
        have hne : a ≠ i.val := fun heq => hi (Fin.ext heq.symm)
        have hz : ∀ j : Fin N, h.1 i.val j.val * ((mono1 i.val).1 a * (mono1 j.val).1 b) = 0 := by
          intro j
          change h.1 i.val j.val * ((if a = i.val then (1 : k) else 0) * (mono1 j.val).1 b) = 0
          simp only [hne, ↓reduceIte, k_zero_mul, k_mul_zero]
        rw [kfinSum_congr hz, kfinSum_zero]
    · rw [hN a b (by omega)]
      have hz : ∀ i : Fin N,
          kFinSum (fun j : Fin N => h.1 i.val j.val * ((mono1 i.val).1 a * (mono1 j.val).1 b)) = 0 := by
        intro i
        have hz2 : ∀ j : Fin N, h.1 i.val j.val * ((mono1 i.val).1 a * (mono1 j.val).1 b) = 0 := by
          intro j
          by_cases ha : a < N
          · have hne : b ≠ j.val := by omega
            change h.1 i.val j.val * ((mono1 i.val).1 a * (if b = j.val then (1 : k) else 0)) = 0
            simp only [hne, ↓reduceIte, k_mul_zero]
          · have hne : a ≠ i.val := by omega
            change h.1 i.val j.val * ((if a = i.val then (1 : k) else 0) * (mono1 j.val).1 b) = 0
            simp only [hne, ↓reduceIte, k_zero_mul, k_mul_zero]
        rw [kfinSum_congr hz2, kfinSum_zero]
      rw [kfinSum_congr hz, kfinSum_zero]

-- Compatibility of polyTensorEquiv with partial derivatives
private lemma polyTensorEquiv_dx (t : (KTensor (Poly1 k) (Poly1 k)).carrier) :
    (polyTensorEquiv.toLin.toFun ((KTensor.map ((a1DeRham k).d 0) (KLinMap.id (Poly1 k))).toFun t)) =
    ((a2DeRham k).d 0).toFun (polyTensorEquiv.toLin.toFun t) ⟨0, by omega⟩ := by
  let L1 : KLinMap (KTensor (Poly1 k) (Poly1 k)) (Poly2 k) :=
    klin_comp polyTensorEquiv.toLin (KTensor.map ((a1DeRham k).d 0) (KLinMap.id (Poly1 k)))
  let L2 : KLinMap (KTensor (Poly1 k) (Poly1 k)) (Poly2 k) :=
    { toFun := fun s => ((a2DeRham k).d 0).toFun (polyTensorEquiv.toLin.toFun s) ⟨0, by omega⟩
      map_add := fun s₁ s₂ => by
        rw [polyTensorEquiv.toLin.map_add]
        exact congrArg (fun g => g ⟨0, by omega⟩)
          (((a2DeRham k).d 0).map_add (polyTensorEquiv.toLin.toFun s₁) (polyTensorEquiv.toLin.toFun s₂))
      map_smul := fun c s => by
        rw [polyTensorEquiv.toLin.map_smul]
        exact congrArg (fun g => g ⟨0, by omega⟩)
          (((a2DeRham k).d 0).map_smul c (polyTensorEquiv.toLin.toFun s)) }
  have h : L1 = L2 := by
    apply ktensor_ext; intro f g
    apply Subtype.ext; funext i; funext j
    change (((i + 1 : Nat) : k) * f.1 (i + 1)) * g.1 j =
      ((i + 1 : Nat) : k) * (f.1 (i + 1) * g.1 j)
    exact mul_assoc _ _ _
  exact congrArg (fun χ => χ.toFun t) h

private lemma polyTensorEquiv_dy (t : (KTensor (Poly1 k) (Poly1 k)).carrier) :
    (polyTensorEquiv.toLin.toFun ((KTensor.map (KLinMap.id (Poly1 k)) ((a1DeRham k).d 0)).toFun t)) =
    ((a2DeRham k).d 0).toFun (polyTensorEquiv.toLin.toFun t) ⟨1, by omega⟩ := by
  let L1 : KLinMap (KTensor (Poly1 k) (Poly1 k)) (Poly2 k) :=
    klin_comp polyTensorEquiv.toLin (KTensor.map (KLinMap.id (Poly1 k)) ((a1DeRham k).d 0))
  let L2 : KLinMap (KTensor (Poly1 k) (Poly1 k)) (Poly2 k) :=
    { toFun := fun s => ((a2DeRham k).d 0).toFun (polyTensorEquiv.toLin.toFun s) ⟨1, by omega⟩
      map_add := fun s₁ s₂ => by
        rw [polyTensorEquiv.toLin.map_add]
        exact congrArg (fun g => g ⟨1, by omega⟩)
          (((a2DeRham k).d 0).map_add (polyTensorEquiv.toLin.toFun s₁) (polyTensorEquiv.toLin.toFun s₂))
      map_smul := fun c s => by
        rw [polyTensorEquiv.toLin.map_smul]
        exact congrArg (fun g => g ⟨1, by omega⟩)
          (((a2DeRham k).d 0).map_smul c (polyTensorEquiv.toLin.toFun s)) }
  have h : L1 = L2 := by
    apply ktensor_ext; intro f g
    apply Subtype.ext; funext i; funext j
    change f.1 i * (((j + 1 : Nat) : k) * g.1 (j + 1)) =
      ((j + 1 : Nat) : k) * (f.1 i * g.1 (j + 1))
    rw [← mul_assoc, mul_comm (f.1 i) (((j + 1 : Nat) : k)), mul_assoc]
  exact congrArg (fun χ => χ.toFun t) h

-- CochainEquiv Tot(Ω•(𝔸¹) ⊗ Ω•(𝔸¹)) ≃ Ω•(𝔸²)
private noncomputable def a1TensorA2Equiv
    (hA : ∀ n x, (tensorTotDiff (a1DeRham k) (a1DeRham k) (n + 1)).toFun
            ((tensorTotDiff (a1DeRham k) (a1DeRham k) n).toFun x) =
          (tensorTotObj (a1DeRham k) (a1DeRham k) (n + 2)).zero) :
    CochainEquiv
      ⟨tensorTotObj (a1DeRham k) (a1DeRham k), tensorTotDiff (a1DeRham k) (a1DeRham k), hA⟩
      (a2DeRham k) := by
  let A1 := a1DeRham k
  let A2 := a2DeRham k
  let Tot := (⟨tensorTotObj A1 A1, tensorTotDiff A1 A1, hA⟩ : CochainComplex k)
  let eP := polyTensorEquiv (k := k)
  -- Degreewise KLinEquiv e n : Tot.obj n ≃ A2.obj n
  let e : ∀ n, KLinEquiv (Tot.obj n) (A2.obj n) := fun n =>
    match n with
    | 0 =>
      { toLin :=
          { toFun := fun x => eP.toLin.toFun (x ⟨0, by omega⟩)
            map_add := fun x y => eP.toLin.map_add _ _
            map_smul := fun a x => eP.toLin.map_smul a _ }
        invLin :=
          { toFun := fun h i => match i with | ⟨0, _⟩ => eP.invLin.toFun h | ⟨_ + 1, hlt⟩ => absurd hlt (by omega)
            map_add := fun h₁ h₂ => funext (fun i => by
              rcases i with ⟨iv, hiv⟩; match iv with | 0 => exact eP.invLin.map_add h₁ h₂ | _ + 1 => omega)
            map_smul := fun a h => funext (fun i => by
              rcases i with ⟨iv, hiv⟩; match iv with | 0 => exact eP.invLin.map_smul a h | _ + 1 => omega) }
        left_inv := fun x => funext (fun i => by
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hi; exact eP.left_inv _)
        right_inv := fun h => eP.right_inv h }
    | 1 =>
      { toLin :=
          { toFun := fun x idx =>
              if idx.val = 0 then eP.toLin.toFun (x ⟨1, by omega⟩)
              else eP.toLin.toFun (x ⟨0, by omega⟩)
            map_add := fun x y => funext (fun idx => by
              dsimp only [Tot, A1, A2, a2DeRham, tensorTotObj, KFinDirectSum, KPi]
              by_cases h : idx.val = 0 <;> simp only [h, ↓reduceIte] <;> exact eP.toLin.map_add _ _)
            map_smul := fun a x => funext (fun idx => by
              dsimp only [Tot, A1, A2, a2DeRham, tensorTotObj, KFinDirectSum, KPi]
              by_cases h : idx.val = 0 <;> simp only [h, ↓reduceIte] <;> exact eP.toLin.map_smul a _) }
        invLin :=
          { toFun := fun g i =>
              match i with
              | ⟨0, _⟩ => eP.invLin.toFun (g ⟨1, by omega⟩)
              | ⟨1, _⟩ => eP.invLin.toFun (g ⟨0, by omega⟩)
              | ⟨_ + 2, h⟩ => absurd h (by omega)
            map_add := fun g₁ g₂ => funext (fun i => by
              rcases i with ⟨iv, hiv⟩
              match iv with
              | 0 => exact eP.invLin.map_add _ _
              | 1 => exact eP.invLin.map_add _ _
              | _ + 2 => omega)
            map_smul := fun a g => funext (fun i => by
              rcases i with ⟨iv, hiv⟩
              match iv with
              | 0 => exact eP.invLin.map_smul a _
              | 1 => exact eP.invLin.map_smul a _
              | _ + 2 => omega) }
        left_inv := fun x => funext (fun i => by
          rcases i with ⟨iv, hiv⟩
          match iv with
          | 0 => exact eP.left_inv _
          | 1 => exact eP.left_inv _
          | _ + 2 => omega)
        right_inv := fun g => funext (fun idx => by
          rcases idx with ⟨iv, hiv⟩
          match iv with
          | 0 => exact eP.right_inv _
          | 1 => exact eP.right_inv _
          | _ + 2 => omega) }
    | 2 =>
      { toLin :=
          { toFun := fun x => eP.toLin.toFun (x ⟨1, by omega⟩)
            map_add := fun x y => eP.toLin.map_add _ _
            map_smul := fun a x => eP.toLin.map_smul a _ }
        invLin :=
          { toFun := fun h i =>
              match i with
              | ⟨0, _⟩ => (KTensor (Poly1 k) (KZero k)).zero
              | ⟨1, _⟩ => eP.invLin.toFun h
              | ⟨2, _⟩ => (KTensor (KZero k) (Poly1 k)).zero
              | ⟨_ + 3, hlt⟩ => absurd hlt (by omega)
            map_add := fun h₁ h₂ => funext (fun i => by
              rcases i with ⟨iv, hiv⟩
              match iv with
              | 0 => exact ((KTensor (Poly1 k) (KZero k)).zero_add _).symm
              | 1 => exact eP.invLin.map_add _ _
              | 2 => exact ((KTensor (KZero k) (Poly1 k)).zero_add _).symm
              | _ + 3 => omega)
            map_smul := fun a h => funext (fun i => by
              rcases i with ⟨iv, hiv⟩
              match iv with
              | 0 => exact (kvec_smul_zero _ a).symm
              | 1 => exact eP.invLin.map_smul a _
              | 2 => exact (kvec_smul_zero _ a).symm
              | _ + 3 => omega) }
        left_inv := fun x => funext (fun i => by
          rcases i with ⟨iv, hiv⟩
          match iv with
          | 0 => exact (ktensor_kzero_right (Poly1 k) (x ⟨0, hiv⟩)).symm
          | 1 => exact eP.left_inv _
          | 2 => exact (ktensor_kzero_left (Poly1 k) (x ⟨2, hiv⟩)).symm
          | _ + 3 => omega)
        right_inv := fun h => eP.right_inv h }
    | m + 3 =>
      { toLin := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
        invLin := ⟨fun _ => (Tot.obj (m + 3)).zero,
          fun _ _ => ((Tot.obj (m + 3)).zero_add _).symm,
          fun a _ => (kvec_smul_zero _ a).symm⟩
        left_inv := fun x => funext (fun i => by
          by_cases hi : i.val < 2
          · have hq : m + 3 - i.val = (m + 1 - i.val) + 2 := by omega
            have hobj : ∀ (q r : Nat) (hq : q = r + 2) (t : (KTensor (A1.obj i.val) (A1.obj q)).carrier),
                (KTensor (A1.obj i.val) (A1.obj q)).zero = t := by
              intro q r hq t; subst hq; exact (ktensor_kzero_right (A1.obj i.val) t).symm
            exact hobj (m + 3 - i.val) (m + 1 - i.val) hq (x i)
          · have hp : i.val = (i.val - 2) + 2 := by omega
            have hobj : ∀ (p r : Nat) (hp : p = r + 2) (t : (KTensor (A1.obj p) (A1.obj (m + 3 - i.val))).carrier),
                (KTensor (A1.obj p) (A1.obj (m + 3 - i.val))).zero = t := by
              intro p r hp t; subst hp; exact (ktensor_kzero_left (A1.obj (m + 3 - i.val)) t).symm
            exact hobj i.val (i.val - 2) hp (x i))
        right_inv := fun _ => rfl }
  -- Check comm for toMap: A2.d n ∘ (e n).toLin = (e (n + 1)).toLin ∘ Tot.d n
  have hcomm_to : ∀ n x, (A2.d n).toFun ((e n).toLin.toFun x) = (e (n + 1)).toLin.toFun ((Tot.d n).toFun x) := by
    intro n x
    cases n with
    | zero =>
      funext idx
      rcases idx with ⟨iv, hiv⟩
      match iv with
      | 0 =>
        change ((A2.d 0).toFun (eP.toLin.toFun (x ⟨0, by omega⟩))) ⟨0, by omega⟩ =
          eP.toLin.toFun ((tensorTotDiff A1 A1 0).toFun x ⟨1, by omega⟩)
        have hd1 : (tensorTotDiff A1 A1 0).toFun x ⟨1, by omega⟩ =
            (KTensor.map (A1.d 0) (KLinMap.id (Poly1 k))).toFun (x ⟨0, by omega⟩) := by
          dsimp only [tensorTotDiff, kVecCast2]
          have h1a : 0 < (1 : Nat) := by omega
          have h1b : ¬ ((1 : Nat) < 0 + 1) := by omega
          simp only [h1a, h1b, ↓reduceDIte]
          exact kvec_add_zero (KTensor (Poly1 k) (Poly1 k)) _
        rw [hd1]; exact (polyTensorEquiv_dx (x ⟨0, by omega⟩)).symm
      | 1 =>
        change ((A2.d 0).toFun (eP.toLin.toFun (x ⟨0, by omega⟩))) ⟨1, by omega⟩ =
          eP.toLin.toFun ((tensorTotDiff A1 A1 0).toFun x ⟨0, by omega⟩)
        have hd0 : (tensorTotDiff A1 A1 0).toFun x ⟨0, by omega⟩ =
            (KTensor.map (KLinMap.id (Poly1 k)) (A1.d 0)).toFun (x ⟨0, by omega⟩) := by
          dsimp only [tensorTotDiff, kVecCast2, koszulSign]
          have h0a : ¬ (0 < (0 : Nat)) := by omega
          have h0b : (0 : Nat) < 0 + 1 := by omega
          simp only [h0a, h0b, ↓reduceDIte, Nat.zero_mod, ↓reduceIte]
          change (KTensor (Poly1 k) (Poly1 k)).add (KTensor (Poly1 k) (Poly1 k)).zero
            ((KTensor (Poly1 k) (Poly1 k)).smul 1
              ((KTensor.map (KLinMap.id (Poly1 k)) (A1.d 0)).toFun (x ⟨0, by omega⟩))) = _
          rw [(KTensor (Poly1 k) (Poly1 k)).zero_add]; exact (KTensor (Poly1 k) (Poly1 k)).one_smul _
        rw [hd0]; exact (polyTensorEquiv_dy (x ⟨0, by omega⟩)).symm
      | _ + 2 => omega
    | succ m =>
      cases m with
      | zero =>
        -- Degree 1 → 2
        change (A2.d 1).toFun ((e 1).toLin.toFun x) =
          eP.toLin.toFun ((tensorTotDiff A1 A1 1).toFun x ⟨1, by omega⟩)
        have hd1 : (tensorTotDiff A1 A1 1).toFun x ⟨1, by omega⟩ =
            (KTensor (Poly1 k) (Poly1 k)).add
              ((KTensor.map (A1.d 0) (KLinMap.id (Poly1 k))).toFun (x ⟨0, by omega⟩))
              ((KTensor (Poly1 k) (Poly1 k)).neg
                ((KTensor.map (KLinMap.id (Poly1 k)) (A1.d 0)).toFun (x ⟨1, by omega⟩))) := by
          dsimp only [tensorTotDiff, kVecCast2, koszulSign]
          have h1a : 0 < (1 : Nat) := by omega
          have h1b : (1 : Nat) < 1 + 1 := by omega
          simp only [h1a, h1b, ↓reduceDIte]
          have hmod : ¬ (1 % 2 = 0) := by omega
          simp only [hmod, ↓reduceIte]
          change (KTensor (Poly1 k) (Poly1 k)).add
            ((KTensor.map (A1.d 0) (KLinMap.id (Poly1 k))).toFun (x ⟨0, by omega⟩))
            ((KTensor (Poly1 k) (Poly1 k)).smul (-1)
              ((KTensor.map (KLinMap.id (Poly1 k)) (A1.d 0)).toFun (x ⟨1, by omega⟩))) = _
          exact congrArg ((KTensor (Poly1 k) (Poly1 k)).add _) (kvec_neg_eq_smul (KTensor (Poly1 k) (Poly1 k)) _).symm
        have hadd := eP.toLin.map_add
          ((KTensor.map (A1.d 0) (KLinMap.id (Poly1 k))).toFun (x ⟨0, by omega⟩))
          ((KTensor (Poly1 k) (Poly1 k)).neg
            ((KTensor.map (KLinMap.id (Poly1 k)) (A1.d 0)).toFun (x ⟨1, by omega⟩)))
        have hneg := klin_map_neg eP.toLin
          ((KTensor.map (KLinMap.id (Poly1 k)) (A1.d 0)).toFun (x ⟨1, by omega⟩))
        have hstep := (congrArg eP.toLin.toFun hd1).trans
          (hadd.trans ((congrArg ((Poly2 k).add _) hneg).trans
            ((congrArg (fun u => (Poly2 k).add u _) (polyTensorEquiv_dx (x ⟨0, by omega⟩))).trans
              (congrArg ((Poly2 k).add _) (congrArg (Poly2 k).neg (polyTensorEquiv_dy (x ⟨1, by omega⟩)))))))
        refine Eq.trans ?_ hstep.symm
        apply Subtype.ext; funext i; funext j; rfl
      | succ r =>
        cases r <;> rfl
  refine
    { toMap := { f := fun n => (e n).toLin, comm := hcomm_to }
      invMap :=
        { f := fun n => (e n).invLin
          comm := fun n y => by
            have h1 := hcomm_to n ((e n).invLin.toFun y)
            rw [(e n).right_inv y] at h1
            have h2 := congrArg (e (n + 1)).invLin.toFun h1
            rw [(e (n + 1)).left_inv] at h2
            exact h2.symm }
      left_inv := fun n x => (e n).left_inv x
      right_inv := fun n y => (e n).right_inv y }

-- Part 3a (2): Infinite-dimensionality of H^0(𝔸¹) and H^1(𝔸¹) in characteristic p ≥ 2
private theorem part3a_char_p_indep (p : Nat) (hp : 2 ≤ p) (hchar : (p : k) = 0) (N : Nat) :
    (∃ z0 : Fin N → (cocycles (a1DeRham k) 0).toKVec.carrier,
      (∀ j : Fin N, (z0 j).1 = mono1 (p * j.val)) ∧
      KLinIndep (Cohomology (a1DeRham k) 0) (fun j => cohomClass (z0 j))) ∧
    (∃ z1 : Fin N → (cocycles (a1DeRham k) 1).toKVec.carrier,
      (∀ j : Fin N, (z1 j).1 = mono1 (p * j.val + (p - 1))) ∧
      KLinIndep (Cohomology (a1DeRham k) 1) (fun j => cohomClass (z1 j))) := by
  have hp_pos : 0 < p := by omega
  constructor
  · -- H^0: z0 j = mono1 (p * j)
    let z0 : Fin N → (cocycles (a1DeRham k) 0).toKVec.carrier := fun j =>
      ⟨mono1 (p * j.val), by
        apply Subtype.ext; funext d
        change ((d + 1 : Nat) : k) * (if d + 1 = p * j.val then (1 : k) else 0) = 0
        by_cases h : d + 1 = p * j.val
        · simp only [h, ↓reduceIte, mul_one]
          rw [k_natCast_mul, hchar, k_zero_mul]
        · simp only [h, ↓reduceIte, k_mul_zero]⟩
    refine ⟨z0, fun _ => rfl, ?_⟩
    intro c hsum i
    -- Push linear combination into cocycles
    have hq_sum : ∀ (M : Nat) (g : Fin M → (cocycles (a1DeRham k) 0).toKVec.carrier),
        kVecFinSum (Cohomology (a1DeRham k) 0) (fun j => cohomClass (g j)) =
        cohomClass (kVecFinSum (cocycles (a1DeRham k) 0).toKVec g) := by
      intro M; induction M with
      | zero => intro _; rfl
      | succ d ih =>
        intro g
        change (Cohomology (a1DeRham k) 0).add (kVecFinSum _ _) (cohomClass (g (Fin.last d))) =
          cohomClass ((cocycles (a1DeRham k) 0).toKVec.add _ _)
        rw [ih]; rfl
    have hsmul_cls : ∀ (a : k) (z : (cocycles (a1DeRham k) 0).toKVec.carrier),
        (Cohomology (a1DeRham k) 0).smul a (cohomClass z) =
        cohomClass ((cocycles (a1DeRham k) 0).toKVec.smul a z) := fun _ _ => rfl
    have hsum' : cohomClass (kVecFinSum (cocycles (a1DeRham k) 0).toKVec
        (fun j => (cocycles (a1DeRham k) 0).toKVec.smul (c j) (z0 j))) =
        cohomClass (cocycles (a1DeRham k) 0).toKVec.zero := by
      rw [← hq_sum]; exact hsum
    have hmem : (coboundaries (a1DeRham k) 0).mem
        ((cocycles (a1DeRham k) 0).toKVec.add
          (kVecFinSum (cocycles (a1DeRham k) 0).toKVec (fun j => (cocycles (a1DeRham k) 0).toKVec.smul (c j) (z0 j)))
          ((cocycles (a1DeRham k) 0).toKVec.neg (cocycles (a1DeRham k) 0).toKVec.zero)) :=
      kquot_mk_eq_iff.1 hsum'
    rw [kvec_neg_zero, kvec_add_zero] at hmem
    have hval0 : (kVecFinSum (cocycles (a1DeRham k) 0).toKVec
        (fun j => (cocycles (a1DeRham k) 0).toKVec.smul (c j) (z0 j))).1 = (Poly1 k).zero := hmem
    have hpt : ∀ (M : Nat) (g : Fin M → (cocycles (a1DeRham k) 0).toKVec.carrier),
        (kVecFinSum (cocycles (a1DeRham k) 0).toKVec g).1 = kVecFinSum (Poly1 k) (fun j => (g j).1) := by
      intro M; induction M with
      | zero => intro _; rfl
      | succ d ih =>
        intro g
        change (Poly1 k).add (kVecFinSum (cocycles (a1DeRham k) 0).toKVec _).1 (g (Fin.last d)).1 = _
        rw [ih]; rfl
    rw [hpt] at hval0
    have heval := congrArg (fun (f : (Poly1 k).carrier) => f.1 (p * i.val)) hval0
    rw [poly1_finSum_apply (g := fun j => ((cocycles (a1DeRham k) 0).toKVec.smul (c j) (z0 j)).1)] at heval
    rw [kfinSum_single i] at heval
    · change c i * (if p * i.val = p * i.val then (1 : k) else 0) = 0 at heval
      simp only [↓reduceIte, mul_one] at heval
      exact heval
    · intro j hj
      have hne : p * i.val ≠ p * j.val := by
        intro heq
        have hval : i.val = j.val := Nat.eq_of_mul_eq_mul_left hp_pos heq
        exact hj (Fin.ext hval.symm)
      change c j * (if p * i.val = p * j.val then (1 : k) else 0) = 0
      simp only [hne, ↓reduceIte, k_mul_zero]
  · -- H^1: z1 j = mono1 (p * j + (p - 1))
    let z1 : Fin N → (cocycles (a1DeRham k) 1).toKVec.carrier :=
      fun j => ⟨mono1 (p * j.val + (p - 1)), rfl⟩
    refine ⟨z1, fun _ => rfl, ?_⟩
    intro c hsum i
    have hq_sum : ∀ (M : Nat) (g : Fin M → (cocycles (a1DeRham k) 1).toKVec.carrier),
        kVecFinSum (Cohomology (a1DeRham k) 1) (fun j => cohomClass (g j)) =
        cohomClass (kVecFinSum (cocycles (a1DeRham k) 1).toKVec g) := by
      intro M; induction M with
      | zero => intro _; rfl
      | succ d ih =>
        intro g
        change (Cohomology (a1DeRham k) 1).add (kVecFinSum _ _) (cohomClass (g (Fin.last d))) =
          cohomClass ((cocycles (a1DeRham k) 1).toKVec.add _ _)
        rw [ih]; rfl
    have hsum' : cohomClass (kVecFinSum (cocycles (a1DeRham k) 1).toKVec
        (fun j => (cocycles (a1DeRham k) 1).toKVec.smul (c j) (z1 j))) =
        cohomClass (cocycles (a1DeRham k) 1).toKVec.zero := by
      rw [← hq_sum]; exact hsum
    have hmem : (coboundaries (a1DeRham k) 1).mem
        ((cocycles (a1DeRham k) 1).toKVec.add
          (kVecFinSum (cocycles (a1DeRham k) 1).toKVec (fun j => (cocycles (a1DeRham k) 1).toKVec.smul (c j) (z1 j)))
          ((cocycles (a1DeRham k) 1).toKVec.neg (cocycles (a1DeRham k) 1).toKVec.zero)) :=
      kquot_mk_eq_iff.1 hsum'
    rw [kvec_neg_zero, kvec_add_zero] at hmem
    rcases hmem with ⟨f, hf⟩
    have hpt : ∀ (M : Nat) (g : Fin M → (cocycles (a1DeRham k) 1).toKVec.carrier),
        (kVecFinSum (cocycles (a1DeRham k) 1).toKVec g).1 = kVecFinSum (Poly1 k) (fun j => (g j).1) := by
      intro M; induction M with
      | zero => intro _; rfl
      | succ d ih =>
        intro g
        change (Poly1 k).add (kVecFinSum (cocycles (a1DeRham k) 1).toKVec _).1 (g (Fin.last d)).1 = _
        rw [ih]; rfl
    rw [hpt] at hf
    let d := p * i.val + (p - 1)
    have heval := congrArg (fun (u : (Poly1 k).carrier) => u.1 d) hf
    rw [poly1_finSum_apply (g := fun j => ((cocycles (a1DeRham k) 1).toKVec.smul (c j) (z1 j)).1),
        kfinSum_single i] at heval
    · change (((d + 1 : Nat) : k) * f.1 (d + 1)) = c i * (if d = d then (1 : k) else 0) at heval
      simp only [↓reduceIte, mul_one] at heval
      have hd1 : d + 1 = p * (i.val + 1) := by
        dsimp only [d]; rw [Nat.mul_succ]; omega
      rw [hd1, k_natCast_mul, hchar, k_zero_mul, k_zero_mul] at heval
      exact heval.symm
    · intro j hj
      have hne : d ≠ p * j.val + (p - 1) := by
        intro heq
        have hmul : p * i.val = p * j.val := by dsimp only [d] at heq; omega
        have hval : i.val = j.val := Nat.eq_of_mul_eq_mul_left hp_pos hmul
        exact hj (Fin.ext hval.symm)
      change c j * (if d = p * j.val + (p - 1) then (1 : k) else 0) = 0
      simp only [hne, ↓reduceIte, k_mul_zero]

end AffineExamples

/-! ### Section 5: Part 3b — Standard 2-Chart Affine Cover of `ℙ¹_k` -/

section ProjectiveLine

variable {k : Type} [Field k]

-- Chart inclusion ι0 : Ω•(Spec k[t]) → Ω•(Spec k[t, t⁻¹])
private def p1Inclusion0 : CochainMap (a1DeRham k) (gmDeRham k) where
  f n := match n with
    | 0 =>
      { toFun := fun f =>
          ⟨fun m => match m with | Int.ofNat d => f.1 d | Int.negSucc _ => 0, by
            rcases f.2 with ⟨Nf, hf⟩
            exact ⟨Nf, fun m hm => by
              cases m with
              | ofNat d => exact hf d hm
              | negSucc _ => rfl⟩⟩
        map_add := fun f g => Subtype.ext (funext (fun m => by
          cases m with
          | ofNat d => rfl
          | negSucc _ => exact (add_zero (0 : k)).symm))
        map_smul := fun a f => Subtype.ext (funext (fun m => by
          cases m with
          | ofNat d => rfl
          | negSucc _ => exact (k_mul_zero a).symm)) }
    | 1 =>
      { toFun := fun f =>
          ⟨fun m => match m with | Int.ofNat d => f.1 d | Int.negSucc _ => 0, by
            rcases f.2 with ⟨Nf, hf⟩
            exact ⟨Nf, fun m hm => by
              cases m with
              | ofNat d => exact hf d hm
              | negSucc _ => rfl⟩⟩
        map_add := fun f g => Subtype.ext (funext (fun m => by
          cases m with
          | ofNat d => rfl
          | negSucc _ => exact (add_zero (0 : k)).symm))
        map_smul := fun a f => Subtype.ext (funext (fun m => by
          cases m with
          | ofNat d => rfl
          | negSucc _ => exact (k_mul_zero a).symm)) }
    | _ + 2 => KLinMap.id (KZero k)
  comm n x := by
    cases n with
    | zero =>
      apply Subtype.ext; funext m
      cases m with
      | ofNat d =>
        change ((Int.ofNat (d + 1) : Int) : k) * x.1 (d + 1) = ((d + 1 : Nat) : k) * x.1 (d + 1)
        have hcast : ((Int.ofNat (d + 1) : Int) : k) = ((d + 1 : Nat) : k) :=
          AddGroupWithOne.intCast_ofNat (d + 1)
        rw [hcast]
      | negSucc r =>
        cases r with
        | zero =>
          change (((0 : Int) : k) * x.1 0) = 0
          have h0 : ((0 : Int) : k) = ((0 : Nat) : k) := AddGroupWithOne.intCast_ofNat 0
          rw [h0, k_natCast_zero, k_zero_mul]
        | succ s =>
          change (((Int.negSucc s : Int) : k) * (0 : k)) = 0
          exact k_mul_zero _
    | succ r => cases r <;> rfl

-- Chart inclusion ι1 : Ω•(Spec k[s]) → Ω•(Spec k[t, t⁻¹]) via s = t⁻¹, ds = -t⁻² dt
private def p1Inclusion1 : CochainMap (a1DeRham k) (gmDeRham k) where
  f n := match n with
    | 0 =>
      { toFun := fun f =>
          ⟨fun m => if m ≤ 0 then f.1 m.natAbs else 0, by
            rcases f.2 with ⟨Nf, hf⟩
            exact ⟨Nf, fun m hm => by
              dsimp only
              by_cases hle : m ≤ 0
              · simp only [hle, ↓reduceIte]; exact hf m.natAbs hm
              · simp only [hle, ↓reduceIte]⟩⟩
        map_add := fun f g => Subtype.ext (funext (fun m => by
          change (if m ≤ 0 then f.1 m.natAbs + g.1 m.natAbs else 0) =
            (if m ≤ 0 then f.1 m.natAbs else 0) + (if m ≤ 0 then g.1 m.natAbs else 0)
          by_cases hle : m ≤ 0
          · simp only [hle, ↓reduceIte]
          · simp only [hle, ↓reduceIte]; exact (add_zero (0 : k)).symm))
        map_smul := fun a f => Subtype.ext (funext (fun m => by
          change (if m ≤ 0 then a * f.1 m.natAbs else 0) =
            a * (if m ≤ 0 then f.1 m.natAbs else 0)
          by_cases hle : m ≤ 0
          · simp only [hle, ↓reduceIte]
          · simp only [hle, ↓reduceIte]; exact (k_mul_zero a).symm)) }
    | 1 =>
      { toFun := fun g =>
          ⟨fun m => if m ≤ -2 then -(g.1 (m + 2).natAbs) else 0, by
            rcases g.2 with ⟨Ng, hg⟩
            exact ⟨Ng + 2, fun m hm => by
              dsimp only
              by_cases hle : m ≤ -2
              · simp only [hle, ↓reduceIte]
                rw [hg (m + 2).natAbs (by omega), k_neg_zero]
              · simp only [hle, ↓reduceIte]⟩⟩
        map_add := fun f g => Subtype.ext (funext (fun m => by
          change (if m ≤ -2 then -(f.1 (m + 2).natAbs + g.1 (m + 2).natAbs) else 0) =
            (if m ≤ -2 then -(f.1 (m + 2).natAbs) else 0) + (if m ≤ -2 then -(g.1 (m + 2).natAbs) else 0)
          by_cases hle : m ≤ -2
          · simp only [hle, ↓reduceIte]; exact k_neg_add _ _
          · simp only [hle, ↓reduceIte]; exact (add_zero (0 : k)).symm))
        map_smul := fun a f => Subtype.ext (funext (fun m => by
          change (if m ≤ -2 then -(a * f.1 (m + 2).natAbs) else 0) =
            a * (if m ≤ -2 then -(f.1 (m + 2).natAbs) else 0)
          by_cases hle : m ≤ -2
          · simp only [hle, ↓reduceIte]; exact (k_mul_neg a _).symm
          · simp only [hle, ↓reduceIte]; exact (k_mul_zero a).symm)) }
    | _ + 2 => KLinMap.id (KZero k)
  comm n x := by
    cases n with
    | zero =>
      apply Subtype.ext; funext m
      change ((m + 1 : Int) : k) * (if m + 1 ≤ 0 then x.1 (m + 1).natAbs else 0) =
        if m ≤ -2 then -((((m + 2).natAbs + 1 : Nat) : k) * x.1 ((m + 2).natAbs + 1)) else 0
      by_cases hle2 : m ≤ -2
      · have hle1 : m + 1 ≤ 0 := by omega
        simp only [hle1, hle2, ↓reduceIte]
        have habs : (m + 1).natAbs = (m + 2).natAbs + 1 := by omega
        have hm1 : m + 1 = -(Int.ofNat ((m + 2).natAbs + 1)) := by
          change m + 1 = -(((m + 2).natAbs + 1 : Nat) : Int); omega
        rw [habs, hm1, k_intCast_neg_succ, k_neg_mul]
      · simp only [hle2, ↓reduceIte]
        by_cases hle1 : m + 1 ≤ 0
        · have hm : m + 1 = 0 := by omega
          rw [if_pos hle1, hm]
          have h0 : ((0 : Int) : k) = ((0 : Nat) : k) := AddGroupWithOne.intCast_ofNat 0
          rw [h0, k_natCast_zero, k_zero_mul]
        · simp only [hle1, ↓reduceIte, k_mul_zero]
    | succ r => cases r <;> rfl

-- 3-valued chart classifier for ℙ¹_k (chart U_0, chart U_1, or overlap U_0 ∩ U_1 = 𝔾_m)
private inductive P1Chart : Type
  | c0
  | c1
  | inter

private def p1ChartOf {p : Nat} (t : Fin (p + 1) → Fin 2) : P1Chart :=
  if (∀ i, t i = ⟨0, by omega⟩) then P1Chart.c0
  else if (∀ i, t i = ⟨1, by omega⟩) then P1Chart.c1
  else P1Chart.inter

private def p1ChartComplex (k : Type) [Field k] : P1Chart → CochainComplex k
  | P1Chart.c0 => a1DeRham k
  | P1Chart.c1 => a1DeRham k
  | P1Chart.inter => gmDeRham k

private def p1ChartMor (k : Type) [Field k] (a b : P1Chart) :
    CochainMap (p1ChartComplex k a) (p1ChartComplex k b) :=
  match a, b with
  | P1Chart.c0, P1Chart.c0 => cochainMap_id (a1DeRham k)
  | P1Chart.c1, P1Chart.c1 => cochainMap_id (a1DeRham k)
  | P1Chart.inter, P1Chart.inter => cochainMap_id (gmDeRham k)
  | P1Chart.c0, P1Chart.inter => p1Inclusion0
  | P1Chart.c1, P1Chart.inter => p1Inclusion1
  | P1Chart.c0, P1Chart.c1 => cochainMap_id (a1DeRham k)
  | P1Chart.c1, P1Chart.c0 => cochainMap_id (a1DeRham k)
  | P1Chart.inter, P1Chart.c0 =>
      { f := fun _ => klin_zero _ _, comm := fun _ _ => klin_map_zero _ }
  | P1Chart.inter, P1Chart.c1 =>
      { f := fun _ => klin_zero _ _, comm := fun _ _ => klin_map_zero _ }

private lemma p1ChartOf_sub {p q : Nat} (s : Fin (p + 1) → Fin 2) (t : Fin (q + 1) → Fin 2)
    (h0 : (∀ i, t i = ⟨0, by omega⟩) → (∀ j, s j = ⟨0, by omega⟩))
    (h1 : (∀ i, t i = ⟨1, by omega⟩) → (∀ j, s j = ⟨1, by omega⟩)) :
    (p1ChartOf t = P1Chart.c0 → p1ChartOf s = P1Chart.c0) ∧
    (p1ChartOf t = P1Chart.c1 → p1ChartOf s = P1Chart.c1) := by
  constructor
  · intro ht
    unfold p1ChartOf at ht ⊢
    by_cases ht0 : ∀ i, t i = ⟨0, by omega⟩
    · rw [if_pos (h0 ht0)]
    · rw [if_neg ht0] at ht
      by_cases ht1 : ∀ i, t i = ⟨1, by omega⟩
      · rw [if_pos ht1] at ht; cases ht
      · rw [if_neg ht1] at ht; cases ht
  · intro ht
    unfold p1ChartOf at ht ⊢
    by_cases ht0 : ∀ i, t i = ⟨0, by omega⟩
    · rw [if_pos ht0] at ht; cases ht
    · rw [if_neg ht0] at ht
      by_cases ht1 : ∀ i, t i = ⟨1, by omega⟩
      · have hs1 := h1 ht1
        have hs0 : ¬ (∀ j, s j = ⟨0, by omega⟩) := by
          intro h
          have hA : (s ⟨0, by omega⟩).val = 0 := congrArg Fin.val (h ⟨0, by omega⟩)
          have hB : (s ⟨0, by omega⟩).val = 1 := congrArg Fin.val (hs1 ⟨0, by omega⟩)
          omega
        rw [if_neg hs0, if_pos hs1]
      · rw [if_neg ht1] at ht; cases ht

private lemma p1ChartMor_comp (a b c : P1Chart)
    (hbc0 : c = P1Chart.c0 → b = P1Chart.c0)
    (hbc1 : c = P1Chart.c1 → b = P1Chart.c1)
    (hab0 : b = P1Chart.c0 → a = P1Chart.c0)
    (hab1 : b = P1Chart.c1 → a = P1Chart.c1)
    (q : Nat) (y : ((p1ChartComplex k a).obj q).carrier) :
    ((p1ChartMor k b c).f q).toFun (((p1ChartMor k a b).f q).toFun y) =
    ((p1ChartMor k a c).f q).toFun y := by
  cases c with
  | c0 =>
    have hb := hbc0 rfl; subst hb
    have ha := hab0 rfl; subst ha
    dsimp only [p1ChartMor, cochainMap_id, KLinMap.id]
  | c1 =>
    have hb := hbc1 rfl; subst hb
    have ha := hab1 rfl; subst ha
    dsimp only [p1ChartMor, cochainMap_id, KLinMap.id]
  | inter =>
    cases b with
    | c0 => have ha := hab0 rfl; subst ha; dsimp only [p1ChartMor, cochainMap_id, KLinMap.id]
    | c1 => have ha := hab1 rfl; subst ha; dsimp only [p1ChartMor, cochainMap_id, KLinMap.id]
    | inter => cases a <;> dsimp only [p1ChartMor, cochainMap_id, KLinMap.id]

-- Standard 2-chart affine cover of ℙ¹_k
private def p1Cover (k : Type) [Field k] : FiniteAffineDeRhamCover k 2 where
  omega _ t := p1ChartComplex k (p1ChartOf t)
  res t r := p1ChartMor k (p1ChartOf (fun j => t (finSkip r j))) (p1ChartOf t)
  res_comp {p} t a b q x hab := by
    let sb : Fin (p + 2) → Fin 2 := fun j => t (finSkip b j)
    let sa : Fin (p + 2) → Fin 2 := fun j => t (finSkip ⟨a.val, by omega⟩ j)
    let s₁ : Fin (p + 1) → Fin 2 := fun j => t (finSkip b (finSkip a j))
    let s₂ : Fin (p + 1) → Fin 2 := fun j => t (finSkip ⟨a.val, by omega⟩ (finSkip ⟨b.val - 1, by omega⟩ j))
    have hs_eq : s₁ = s₂ := funext (fun j => by
      dsimp only [s₁, s₂]; congr 1; apply Fin.ext
      unfold finSkip
      by_cases h1 : j.val < a.val
      · have h2 : j.val < b.val := by omega
        have h3 : j.val < b.val - 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
      · by_cases h2 : j.val + 1 < b.val
        · have h3 : j.val < b.val - 1 := by omega
          simp only [h1, h2, h3, ↓reduceIte]
        · have h3 : ¬ (j.val < b.val - 1) := by omega
          have h4 : ¬ (j.val + 1 < a.val) := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte])
    have h1 := p1ChartOf_sub s₁ sb (fun h j => h _) (fun h j => h _)
    have h2 := p1ChartOf_sub sb t (fun h j => h _) (fun h j => h _)
    have h3 := p1ChartOf_sub s₂ sa (fun h j => h _) (fun h j => h _)
    have h4 := p1ChartOf_sub sa t (fun h j => h _) (fun h j => h _)
    rw [p1ChartMor_comp _ _ _ h2.1 h2.2 h1.1 h1.2 q x,
        p1ChartMor_comp _ _ _ h4.1 h4.2 h3.1 h3.2 q]
    have hcast : ∀ (u₁ u₂ : Fin (p + 1) → Fin 2) (heq : u₁ = u₂)
        (y : ((p1ChartComplex k (p1ChartOf u₁)).obj q).carrier),
        ((p1ChartMor k (p1ChartOf u₁) (p1ChartOf t)).f q).toFun y =
        ((p1ChartMor k (p1ChartOf u₂) (p1ChartOf t)).f q).toFun
          ((kVecCast (F := fun s => (p1ChartComplex k (p1ChartOf s)).obj q) heq).toFun y) := by
      intro u₁ u₂ heq y; subst heq; rfl
    exact hcast s₁ s₂ hs_eq x

private lemma p1Cover_isP1Cover (k : Type) [Field k] : IsP1Cover (p1Cover k) := by
  intro p t
  change p1ChartComplex k (p1ChartOf t) = _
  unfold p1ChartOf
  by_cases h0 : ∀ i, t i = ⟨0, by omega⟩
  · rw [if_pos h0, if_pos h0]; rfl
  · by_cases h1 : ∀ i, t i = ⟨1, by omega⟩
    · rw [if_neg h0, if_neg h0, if_pos h1, if_pos h1]; rfl
    · rw [if_neg h0, if_neg h0, if_neg h1, if_neg h1]; rfl

end ProjectiveLine

end OMA.P_mo_429395

/-! ### Section 6: Final Assembly (`OMA.solution`) -/

open OMA.S_mo_429395 OMA.P_mo_429395 in
theorem OMA.solution : type_of% @OMA.S_mo_429395.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1a & 1b
    intro C D
    refine ⟨tensorTotDiff_comp_diff C D, fun n => part1a_kunneth C D (tensorTotDiff_comp_diff C D) n, ?_⟩
    intro W Z f g hf hg n
    exact part1b_derived_zigzag C D W Z (tensorTotDiff_comp_diff C D) f g hf hg n
  · -- Part 1c
    intro C₁ C₂ D₁ D₂ φ ψ hφ hψ h₁ h₂
    exact part1c_quasiIso_tensor φ ψ hφ hψ h₁ h₂
  · -- Part 2: Global Čech–de Rham Künneth
    intro m n U V
    exact part2_cech_kunneth m n U V
  · -- Part 3a: 𝔸¹ × 𝔸¹ = 𝔸² Künneth & char p > 0 infinite-dimensionality
    refine ⟨?_, fun p hp hchar N => part3a_char_p_indep p hp hchar N⟩
    let hA := tensorTotDiff_comp_diff (a1DeRham k) (a1DeRham k)
    let ce := a1TensorA2Equiv hA
    refine ⟨hA, ⟨ce⟩, fun d => ?_⟩
    rcases part1a_kunneth (a1DeRham k) (a1DeRham k) hA d with ⟨κ, _, hκ_bij⟩
    exact ⟨kequiv_trans (kequiv_of_bijective κ hκ_bij)
      (kequiv_of_bijective (ce.toMap.onCohomology d) (cochainEquiv_isQuasiIso ce d))⟩
  · -- Part 3b: Projective line ℙ¹_k 2-chart affine cover
    exact ⟨p1Cover k, p1Cover_isP1Cover k⟩
