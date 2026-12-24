import OMAStatements.S_mo_379026

open OMA.S_mo_379026

namespace OMA.P_mo_379026

abbrev G := Equiv.Perm (Fin 4)

def mkPerm (a0 a1 a2 a3 b0 b1 b2 b3 : Fin 4)
    (h1 : ∀ x : Fin 4,
      (match (match x with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3) with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) = x := by decide)
    (h2 : ∀ x : Fin 4,
      (match (match x with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) with
        | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3) = x := by decide) : G where
  toFun := fun | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
  invFun := fun | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
  left_inv := h1
  right_inv := h2

def permOfFin : Fin 24 → G
  | ⟨0, _⟩ => mkPerm 0 1 2 3 0 1 2 3
  | ⟨1, _⟩ => mkPerm 0 1 3 2 0 1 3 2
  | ⟨2, _⟩ => mkPerm 0 2 1 3 0 2 1 3
  | ⟨3, _⟩ => mkPerm 0 2 3 1 0 3 1 2
  | ⟨4, _⟩ => mkPerm 0 3 1 2 0 2 3 1
  | ⟨5, _⟩ => mkPerm 0 3 2 1 0 3 2 1
  | ⟨6, _⟩ => mkPerm 1 0 2 3 1 0 2 3
  | ⟨7, _⟩ => mkPerm 1 0 3 2 1 0 3 2
  | ⟨8, _⟩ => mkPerm 1 2 0 3 2 0 1 3
  | ⟨9, _⟩ => mkPerm 1 2 3 0 3 0 1 2
  | ⟨10, _⟩ => mkPerm 1 3 0 2 2 0 3 1
  | ⟨11, _⟩ => mkPerm 1 3 2 0 3 0 2 1
  | ⟨12, _⟩ => mkPerm 2 0 1 3 1 2 0 3
  | ⟨13, _⟩ => mkPerm 2 0 3 1 1 3 0 2
  | ⟨14, _⟩ => mkPerm 2 1 0 3 2 1 0 3
  | ⟨15, _⟩ => mkPerm 2 1 3 0 3 1 0 2
  | ⟨16, _⟩ => mkPerm 2 3 0 1 2 3 0 1
  | ⟨17, _⟩ => mkPerm 2 3 1 0 3 2 0 1
  | ⟨18, _⟩ => mkPerm 3 0 1 2 1 2 3 0
  | ⟨19, _⟩ => mkPerm 3 0 2 1 1 3 2 0
  | ⟨20, _⟩ => mkPerm 3 1 0 2 2 1 3 0
  | ⟨21, _⟩ => mkPerm 3 1 2 0 3 1 2 0
  | ⟨22, _⟩ => mkPerm 3 2 0 1 2 3 1 0
  | ⟨23, _⟩ => mkPerm 3 2 1 0 3 2 1 0
  | ⟨_ + 24, h⟩ => absurd h (by omega)

def finOfPerm (p : G) : Fin 24 :=
  match p 0, p 1, p 2 with
  | 0, 1, 2 => ⟨0, by decide⟩
  | 0, 1, 3 => ⟨1, by decide⟩
  | 0, 2, 1 => ⟨2, by decide⟩
  | 0, 2, 3 => ⟨3, by decide⟩
  | 0, 3, 1 => ⟨4, by decide⟩
  | 0, 3, 2 => ⟨5, by decide⟩
  | 1, 0, 2 => ⟨6, by decide⟩
  | 1, 0, 3 => ⟨7, by decide⟩
  | 1, 2, 0 => ⟨8, by decide⟩
  | 1, 2, 3 => ⟨9, by decide⟩
  | 1, 3, 0 => ⟨10, by decide⟩
  | 1, 3, 2 => ⟨11, by decide⟩
  | 2, 0, 1 => ⟨12, by decide⟩
  | 2, 0, 3 => ⟨13, by decide⟩
  | 2, 1, 0 => ⟨14, by decide⟩
  | 2, 1, 3 => ⟨15, by decide⟩
  | 2, 3, 0 => ⟨16, by decide⟩
  | 2, 3, 1 => ⟨17, by decide⟩
  | 3, 0, 1 => ⟨18, by decide⟩
  | 3, 0, 2 => ⟨19, by decide⟩
  | 3, 1, 0 => ⟨20, by decide⟩
  | 3, 1, 2 => ⟨21, by decide⟩
  | 3, 2, 0 => ⟨22, by decide⟩
  | 3, 2, 1 => ⟨23, by decide⟩
  | _, _, _ => ⟨0, by decide⟩

lemma finOfPerm_permOfFin (i : Fin 24) : finOfPerm (permOfFin i) = i := by
  revert i; decide

lemma permOfFin_finOfPerm (p : G) : permOfFin (finOfPerm p) = p := by
  revert p; decide

def permEquiv : Fin 24 ≃ G where
  toFun := permOfFin
  invFun := finOfPerm
  left_inv := finOfPerm_permOfFin
  right_inv := permOfFin_finOfPerm

def mulIdx (i j : Fin 24) : Fin 24 :=
  finOfPerm (permOfFin i * permOfFin j)

lemma permOfFin_mulIdx (i j : Fin 24) :
    permOfFin (mulIdx i j) = permOfFin i * permOfFin j :=
  permOfFin_finOfPerm _

lemma permOfFin_zero : permOfFin 0 = 1 := by decide

def bvSingle (i : Fin 24) : BitVec 24 :=
  BitVec.ofNat 24 (1 <<< i.1)

def bvOne : BitVec 24 := bvSingle 0

def bvMul (a b : BitVec 24) : BitVec 24 :=
  (List.finRange 24).foldl (fun acc i =>
    if a.getLsbD i.1 then
      (List.finRange 24).foldl (fun acc2 j =>
        if b.getLsbD j.1 then acc2 ^^^ bvSingle (mulIdx i j) else acc2) acc
    else acc) (BitVec.ofNat 24 0)

def bvE1 : BitVec 24 := BitVec.ofNat 24 4353
def bvF1 : BitVec 24 := BitVec.ofNat 24 16705
def bvF2 : BitVec 24 := BitVec.ofNat 24 20545
def bvU  : BitVec 24 := BitVec.ofNat 24 4420
def bvV  : BitVec 24 := BitVec.ofNat 24 20740
def bvS3 : BitVec 24 := BitVec.ofNat 24 20805
def bvSigV4 : BitVec 24 := BitVec.ofNat 24 8454273
def bvG0 : BitVec 24 := BitVec.ofNat 24 129
def bvG1 : BitVec 24 := BitVec.ofNat 24 65537
def bvG2 : BitVec 24 := BitVec.ofNat 24 8388609
def bvT1 : BitVec 24 := bvMul bvSigV4 bvS3
def bvT20 : BitVec 24 := bvMul bvSigV4 bvF1
def bvT21 : BitVec 24 := bvMul bvSigV4 bvV
def bvW212 : BitVec 24 := bvMul (bvMul bvF1 bvG0) bvF1

def mat2Bool : Fin 24 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (true, false, false, true)
  | ⟨1, _⟩ => (true, false, true, true)
  | ⟨2, _⟩ => (false, true, true, false)
  | ⟨3, _⟩ => (true, true, true, false)
  | ⟨4, _⟩ => (false, true, true, true)
  | ⟨5, _⟩ => (true, true, false, true)
  | ⟨6, _⟩ => (true, false, true, true)
  | ⟨7, _⟩ => (true, false, false, true)
  | ⟨8, _⟩ => (false, true, true, true)
  | ⟨9, _⟩ => (true, true, false, true)
  | ⟨10, _⟩ => (false, true, true, false)
  | ⟨11, _⟩ => (true, true, true, false)
  | ⟨12, _⟩ => (true, true, true, false)
  | ⟨13, _⟩ => (false, true, true, false)
  | ⟨14, _⟩ => (true, true, false, true)
  | ⟨15, _⟩ => (false, true, true, true)
  | ⟨16, _⟩ => (true, false, false, true)
  | ⟨17, _⟩ => (true, false, true, true)
  | ⟨18, _⟩ => (true, true, false, true)
  | ⟨19, _⟩ => (false, true, true, true)
  | ⟨20, _⟩ => (true, true, true, false)
  | ⟨21, _⟩ => (false, true, true, false)
  | ⟨22, _⟩ => (true, false, true, true)
  | ⟨23, _⟩ => (true, false, false, true)
  | ⟨_ + 24, h⟩ => absurd h (by omega)

def mat2BoolMul (m n : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (xor (m.1 && n.1) (m.2.1 && n.2.2.1),
   xor (m.1 && n.2.1) (m.2.1 && n.2.2.2),
   xor (m.2.2.1 && n.1) (m.2.2.2 && n.2.2.1),
   xor (m.2.2.1 && n.2.1) (m.2.2.2 && n.2.2.2))

lemma mat2Bool_mulIdx (i j : Fin 24) :
    mat2Bool (mulIdx i j) = mat2BoolMul (mat2Bool i) (mat2Bool j) := by
  revert i j; decide

lemma mat2Bool_zero : mat2Bool 0 = (true, false, false, true) := by decide

def projBv (i : Fin 24) : BitVec 24 :=
  let m := mat2Bool i
  bvE1 ^^^
    (if m.1 then bvF1 else BitVec.ofNat 24 0) ^^^
    (if m.2.2.2 then bvF2 else BitVec.ofNat 24 0) ^^^
    (if m.2.1 then bvU else BitVec.ofNat 24 0) ^^^
    (if m.2.2.1 then bvV else BitVec.ofNat 24 0)

def s3Part (i : Fin 24) : Fin 24 :=
  let p := permOfFin i
  match p 3 with
  | 3 => i
  | 2 => mulIdx ⟨7, by decide⟩ i
  | 1 => mulIdx ⟨16, by decide⟩ i
  | 0 => mulIdx ⟨23, by decide⟩ i

section AlgebraOverK

variable {k : Type*} [Field k] [CharP k 2]

abbrev Alg (k : Type*) [Field k] := MonoidAlgebra k G

lemma add_self_eq_zero_k (x : k) : x + x = 0 := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  calc x + x = (2 : k) * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

lemma add_self_eq_zero_A (x : Alg k) : x + x = 0 := by
  ext g
  simp [add_self_eq_zero_k]

lemma sub_eq_add_A (x y : Alg k) : x - y = x + y := by
  have hy : -y = y := by
    have := add_self_eq_zero_A y
    exact neg_eq_iff_add_eq_zero.mpr this
  rw [sub_eq_add_neg, hy]

lemma boolToK_xor (a b : Bool) :
    ((if xor a b then (1 : k) else 0)) = (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> simp [add_self_eq_zero_k]

lemma boolToK_and (a b : Bool) :
    ((if a && b then (1 : k) else 0)) = (if a then 1 else 0) * (if b then 1 else 0) := by
  cases a <;> cases b <;> simp

noncomputable def lift (v : BitVec 24) : Alg k :=
  ∑ i : Fin 24, if v.getLsbD i.1 then MonoidAlgebra.single (permOfFin i) (1 : k) else 0

lemma lift_zero : lift (k := k) (BitVec.ofNat 24 0) = 0 := by
  simp [lift]

lemma lift_xor (a b : BitVec 24) : lift (k := k) (a ^^^ b) = lift a + lift b := by
  simp only [lift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BitVec.getLsbD_xor]
  cases a.getLsbD i.1 <;> cases b.getLsbD i.1 <;> simp [add_self_eq_zero_A]

lemma lift_bvSingle (i : Fin 24) :
    lift (k := k) (bvSingle i) = MonoidAlgebra.single (permOfFin i) 1 := by
  unfold lift
  rw [Finset.sum_eq_single i]
  · have h : (bvSingle i).getLsbD i.1 = true := by revert i; decide
    rw [h]; simp
  · intro j _ hji
    have h : (bvSingle i).getLsbD j.1 = false := by revert i j hji; decide
    rw [h]; simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma lift_one : lift (k := k) bvOne = 1 := by
  rw [bvOne, lift_bvSingle, permOfFin_zero]
  rfl

lemma lift_foldl_cond {α : Type*} (l : List α) (p : α → Bool) (f : α → BitVec 24)
    (init : BitVec 24) :
    lift (k := k) (l.foldl (fun acc x => if p x then acc ^^^ f x else acc) init) =
      lift init + (l.map (fun x => if p x then lift (k := k) (f x) else 0)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases hp : p a
    · simp [ih]
    · simp only [↓reduceIte]
      rw [ih, lift_xor, add_assoc]

lemma lift_bvMul_inner (b : BitVec 24) (i : Fin 24) (init : BitVec 24) :
    lift (k := k) ((List.finRange 24).foldl (fun acc j =>
      if b.getLsbD j.1 then acc ^^^ bvSingle (mulIdx i j) else acc) init) =
    lift init + MonoidAlgebra.single (permOfFin i) 1 * lift b := by
  rw [lift_foldl_cond]
  congr 1
  rw [lift, Finset.mul_sum, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro j _
  cases b.getLsbD j.1
  · simp
  · simp [lift_bvSingle, permOfFin_mulIdx, MonoidAlgebra.single_mul_single]

lemma lift_mul (a b : BitVec 24) : lift (k := k) (bvMul a b) = lift a * lift b := by
  unfold bvMul
  have hfold : ∀ (l : List (Fin 24)) (init : BitVec 24),
      lift (k := k) (l.foldl (fun acc i =>
        if a.getLsbD i.1 then
          (List.finRange 24).foldl (fun acc2 j =>
            if b.getLsbD j.1 then acc2 ^^^ bvSingle (mulIdx i j) else acc2) acc
        else acc) init) =
      lift init + (l.map (fun i =>
        if a.getLsbD i.1 then MonoidAlgebra.single (permOfFin i) 1 * lift b else 0)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons i t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      cases ha : a.getLsbD i.1
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih init
      · simp only [↓reduceIte]
        rw [ih, lift_bvMul_inner, add_assoc]
  rw [hfold, lift_zero, zero_add]
  conv_rhs => rw [lift, Finset.sum_mul, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  cases a.getLsbD i.1 <;> simp

lemma lift_apply (v : BitVec 24) (i : Fin 24) :
    (lift (k := k) v).coeff (permOfFin i) = if v.getLsbD i.1 then 1 else 0 := by
  unfold lift
  rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finset.sum_eq_single i]
  · cases v.getLsbD i.1 <;> simp [MonoidAlgebra.coeff_single]
  · intro j _ hji
    cases v.getLsbD j.1
    · simp
    · simp only [↓reduceIte, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [if_neg]
      intro heq
      exact hji (permEquiv.injective heq)
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma lift_injective : Function.Injective (lift (k := k)) := by
  intro a b hab
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun x : Alg k => x.coeff (permOfFin ⟨i, hi⟩)) hab
  rw [lift_apply, lift_apply] at h
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

noncomputable def e1 : Alg k := lift bvE1
noncomputable def f1 : Alg k := lift bvF1
noncomputable def f2 : Alg k := lift bvF2
noncomputable def uA : Alg k := lift bvU
noncomputable def vA : Alg k := lift bvV
noncomputable def s3 : Alg k := lift bvS3
noncomputable def sigV4 : Alg k := lift bvSigV4
noncomputable def g0 : Alg k := lift bvG0
noncomputable def g1 : Alg k := lift bvG1
noncomputable def g2 : Alg k := lift bvG2
noncomputable def t1 : Alg k := lift bvT1
noncomputable def t20 : Alg k := lift bvT20
noncomputable def t21 : Alg k := lift bvT21
noncomputable def w212 : Alg k := lift bvW212

lemma e1_mul_e1 : (e1 : Alg k) * e1 = e1 := by
  simpa [e1, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvE1 bvE1 = bvE1)
lemma f1_mul_f1 : (f1 : Alg k) * f1 = f1 := by
  simpa [f1, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvF1 bvF1 = bvF1)
lemma f2_mul_f2 : (f2 : Alg k) * f2 = f2 := by
  simpa [f2, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvF2 bvF2 = bvF2)
lemma e1_add_f1_add_f2 : (e1 : Alg k) + f1 + f2 = 1 := by
  simpa [e1, f1, f2, lift_xor, lift_one] using
    congrArg (lift (k := k)) (by decide : bvE1 ^^^ bvF1 ^^^ bvF2 = bvOne)
lemma e1_mul_f1 : (e1 : Alg k) * f1 = 0 := by
  simpa [e1, f1, lift_mul, lift_zero] using
    congrArg (lift (k := k)) (by decide : bvMul bvE1 bvF1 = BitVec.ofNat 24 0)
lemma f1_mul_e1 : (f1 : Alg k) * e1 = 0 := by
  simpa [e1, f1, lift_mul, lift_zero] using
    congrArg (lift (k := k)) (by decide : bvMul bvF1 bvE1 = BitVec.ofNat 24 0)
lemma e1_mul_f2 : (e1 : Alg k) * f2 = 0 := by
  simpa [e1, f2, lift_mul, lift_zero] using
    congrArg (lift (k := k)) (by decide : bvMul bvE1 bvF2 = BitVec.ofNat 24 0)
lemma f2_mul_e1 : (f2 : Alg k) * e1 = 0 := by
  simpa [e1, f2, lift_mul, lift_zero] using
    congrArg (lift (k := k)) (by decide : bvMul bvF2 bvE1 = BitVec.ofNat 24 0)
lemma f1_mul_f2 : (f1 : Alg k) * f2 = 0 := by
  simpa [f1, f2, lift_mul, lift_zero] using
    congrArg (lift (k := k)) (by decide : bvMul bvF1 bvF2 = BitVec.ofNat 24 0)
lemma f2_mul_f1 : (f2 : Alg k) * f1 = 0 := by
  simpa [f1, f2, lift_mul, lift_zero] using
    congrArg (lift (k := k)) (by decide : bvMul bvF2 bvF1 = BitVec.ofNat 24 0)
lemma uA_mul_vA : (uA : Alg k) * vA = f1 := by
  simpa [uA, vA, f1, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvU bvV = bvF1)
lemma vA_mul_uA : (vA : Alg k) * uA = f2 := by
  simpa [uA, vA, f2, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvV bvU = bvF2)
lemma f1_mul_uA : (f1 : Alg k) * uA = uA := by
  simpa [f1, uA, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvF1 bvU = bvU)
lemma uA_mul_f2 : (uA : Alg k) * f2 = uA := by
  simpa [f2, uA, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvU bvF2 = bvU)
lemma f2_mul_vA : (f2 : Alg k) * vA = vA := by
  simpa [f2, vA, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvF2 bvV = bvV)
lemma vA_mul_f1 : (vA : Alg k) * f1 = vA := by
  simpa [f1, vA, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvV bvF1 = bvV)
lemma uA_mul_e1 : (uA : Alg k) * e1 = 0 := by
  simpa [uA, e1, lift_mul, lift_zero] using
    congrArg (lift (k := k)) (by decide : bvMul bvU bvE1 = BitVec.ofNat 24 0)
lemma uA_mul_f1 : (uA : Alg k) * f1 = 0 := by
  simpa [uA, f1, lift_mul, lift_zero] using
    congrArg (lift (k := k)) (by decide : bvMul bvU bvF1 = BitVec.ofNat 24 0)
lemma e1_mul_vA : (e1 : Alg k) * vA = 0 := by
  simpa [e1, vA, lift_mul, lift_zero] using
    congrArg (lift (k := k)) (by decide : bvMul bvE1 bvV = BitVec.ofNat 24 0)
lemma f1_mul_vA : (f1 : Alg k) * vA = 0 := by
  simpa [f1, vA, lift_mul, lift_zero] using
    congrArg (lift (k := k)) (by decide : bvMul bvF1 bvV = BitVec.ofNat 24 0)

-- Section 3: phi1, phi2, S1, S2

noncomputable def phi1 : Alg k →+* k :=
  (MonoidAlgebra.lift k k G (1 : G →* k)).toRingHom

lemma phi1_single (g : G) (c : k) : phi1 (MonoidAlgebra.single g c) = c := by
  simp [phi1, MonoidAlgebra.lift_single]

def mat2OfBool (m : Bool × Bool × Bool × Bool) : Matrix (Fin 2) (Fin 2) k :=
  !![(if m.1 then 1 else 0), (if m.2.1 then 1 else 0);
     (if m.2.2.1 then 1 else 0), (if m.2.2.2 then 1 else 0)]

lemma mat2OfBool_mul (m n : Bool × Bool × Bool × Bool) :
    mat2OfBool (k := k) (mat2BoolMul m n) = mat2OfBool m * mat2OfBool n := by
  have h4 : ∀ a b c d : Bool,
      (if (a && b) = (c && d) then (0 : k) else 1) =
      (if b = true then if a = true then 1 else 0 else 0) +
      (if d = true then if c = true then 1 else 0 else 0) := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> simp [add_self_eq_zero_k]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat2OfBool, mat2BoolMul, Matrix.mul_apply, Fin.sum_univ_two, h4]

def rho : G →* Matrix (Fin 2) (Fin 2) k where
  toFun g := mat2OfBool (mat2Bool (finOfPerm g))
  map_one' := by
    have h0 : finOfPerm (1 : G) = 0 := by decide
    rw [h0, mat2Bool_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfBool]
  map_mul' g h := by
    have hmul : finOfPerm (g * h) = mulIdx (finOfPerm g) (finOfPerm h) := by
      simp [mulIdx, permOfFin_finOfPerm]
    rw [hmul, mat2Bool_mulIdx, mat2OfBool_mul]

noncomputable def phi2 : Alg k →+* Matrix (Fin 2) (Fin 2) k :=
  (MonoidAlgebra.lift k (Matrix (Fin 2) (Fin 2) k) G (rho (k := k))).toRingHom

lemma phi2_single (g : G) (c : k) : phi2 (MonoidAlgebra.single g c) = c • rho g := by
  simp [phi2, MonoidAlgebra.lift_single, Algebra.smul_def]

def phi1Bv (v : BitVec 24) : Bool :=
  (List.finRange 24).foldl (fun acc i => if v.getLsbD i.1 then !acc else acc) false

def phi2Bv (v : BitVec 24) : Bool × Bool × Bool × Bool :=
  (List.finRange 24).foldl (fun acc i =>
    if v.getLsbD i.1 then
      let m := mat2Bool i
      (xor acc.1 m.1, xor acc.2.1 m.2.1, xor acc.2.2.1 m.2.2.1, xor acc.2.2.2 m.2.2.2)
    else acc) (false, false, false, false)

lemma phi1_lift (v : BitVec 24) :
    phi1 (lift (k := k) v) = if phi1Bv v then 1 else 0 := by
  unfold lift phi1Bv
  rw [map_sum]
  have hcond : ∀ b : Bool, (if b then (1 : k) else 0) = cond b 1 0 := by
    intro b; cases b <;> rfl
  rw [hcond]
  have hfold : ∀ (l : List (Fin 24)) (init : Bool),
      cond (l.foldl (fun acc i => if v.getLsbD i.1 then !acc else acc) init) (1 : k) 0 =
      cond init 1 0 + (l.map (fun i => if v.getLsbD i.1 then (1 : k) else 0)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons i t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      cases v.getLsbD i.1 <;> cases init <;> simp [← add_assoc, add_self_eq_zero_k]
  rw [hfold]
  simp only [cond_false, zero_add, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  cases v.getLsbD i.1 <;> simp [phi1_single]

lemma phi2_lift (v : BitVec 24) :
    phi2 (lift (k := k) v) = mat2OfBool (phi2Bv v) := by
  unfold lift phi2Bv
  rw [map_sum]
  have hbeq : ∀ a b : Bool, (if a = b then (0 : k) else 1) = (if a then 1 else 0) + (if b then 1 else 0) := by
    intro a b; cases a <;> cases b <;> simp [add_self_eq_zero_k]
  have hfold : ∀ (l : List (Fin 24)) (init : Bool × Bool × Bool × Bool),
      mat2OfBool (k := k) (l.foldl (fun acc i =>
        if v.getLsbD i.1 then
          let m := mat2Bool i
          (xor acc.1 m.1, xor acc.2.1 m.2.1, xor acc.2.2.1 m.2.2.1, xor acc.2.2.2 m.2.2.2)
        else acc) init) =
      mat2OfBool init + (l.map (fun i =>
        if v.getLsbD i.1 then mat2OfBool (k := k) (mat2Bool i) else 0)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons i t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      cases v.getLsbD i.1
      · simp
      · simp only [↓reduceIte]
        rw [← add_assoc]
        congr 1
        ext r c
        fin_cases r <;> fin_cases c <;> simp [mat2OfBool, hbeq]
  rw [hfold]
  have hzero : mat2OfBool (k := k) (false, false, false, false) = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [mat2OfBool]
  rw [hzero, zero_add, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  cases v.getLsbD i.1
  · simp
  · simp [phi2_single, rho, finOfPerm_permOfFin]

lemma phi1_e1 : phi1 (e1 : Alg k) = 1 := by
  rw [e1, phi1_lift, show phi1Bv bvE1 = true by decide]; rfl
lemma phi1_f1 : phi1 (f1 : Alg k) = 0 := by
  rw [f1, phi1_lift, show phi1Bv bvF1 = false by decide]; rfl
lemma phi1_f2 : phi1 (f2 : Alg k) = 0 := by
  rw [f2, phi1_lift, show phi1Bv bvF2 = false by decide]; rfl
lemma phi1_uA : phi1 (uA : Alg k) = 0 := by
  rw [uA, phi1_lift, show phi1Bv bvU = false by decide]; rfl
lemma phi1_vA : phi1 (vA : Alg k) = 0 := by
  rw [vA, phi1_lift, show phi1Bv bvV = false by decide]; rfl
lemma phi1_g0 : phi1 (g0 : Alg k) = 0 := by
  rw [g0, phi1_lift, show phi1Bv bvG0 = false by decide]; rfl
lemma phi1_g1 : phi1 (g1 : Alg k) = 0 := by
  rw [g1, phi1_lift, show phi1Bv bvG1 = false by decide]; rfl
lemma phi1_g2 : phi1 (g2 : Alg k) = 0 := by
  rw [g2, phi1_lift, show phi1Bv bvG2 = false by decide]; rfl
lemma phi1_s3 : phi1 (s3 : Alg k) = 0 := by
  rw [s3, phi1_lift, show phi1Bv bvS3 = false by decide]; rfl

lemma phi2_e1 : phi2 (e1 : Alg k) = 0 := by
  rw [e1, phi2_lift, show phi2Bv bvE1 = (false, false, false, false) by decide]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfBool]
lemma phi2_f1 : phi2 (f1 : Alg k) = !![1, 0; 0, 0] := by
  rw [f1, phi2_lift, show phi2Bv bvF1 = (true, false, false, false) by decide]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfBool]
lemma phi2_f2 : phi2 (f2 : Alg k) = !![0, 0; 0, 1] := by
  rw [f2, phi2_lift, show phi2Bv bvF2 = (false, false, false, true) by decide]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfBool]
lemma phi2_uA : phi2 (uA : Alg k) = !![0, 1; 0, 0] := by
  rw [uA, phi2_lift, show phi2Bv bvU = (false, true, false, false) by decide]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfBool]
lemma phi2_vA : phi2 (vA : Alg k) = !![0, 0; 1, 0] := by
  rw [vA, phi2_lift, show phi2Bv bvV = (false, false, true, false) by decide]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfBool]
lemma phi2_g0 : phi2 (g0 : Alg k) = 0 := by
  rw [g0, phi2_lift, show phi2Bv bvG0 = (false, false, false, false) by decide]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfBool]
lemma phi2_g1 : phi2 (g1 : Alg k) = 0 := by
  rw [g1, phi2_lift, show phi2Bv bvG1 = (false, false, false, false) by decide]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfBool]
lemma phi2_g2 : phi2 (g2 : Alg k) = 0 := by
  rw [g2, phi2_lift, show phi2Bv bvG2 = (false, false, false, false) by decide]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfBool]
lemma phi2_s3 : phi2 (s3 : Alg k) = 0 := by
  rw [s3, phi2_lift, show phi2Bv bvS3 = (false, false, false, false) by decide]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfBool]

lemma single_one_eq_smul_one (c : k) : MonoidAlgebra.single (1 : G) c = c • (1 : Alg k) := by
  ext g
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  change (Finsupp.single (1 : G) c) g = c * (Finsupp.single (1 : G) (1 : k)) g
  by_cases hg : (1 : G) = g <;> simp [Finsupp.single_apply, hg]

lemma phi1_smul (c : k) (a : Alg k) : phi1 (c • a) = c * phi1 a := by
  have h : c • a = MonoidAlgebra.single (1 : G) c * a := by
    rw [single_one_eq_smul_one, smul_mul_assoc, one_mul]
  rw [h, map_mul, phi1_single]

lemma phi2_smul (c : k) (a : Alg k) : phi2 (c • a) = c • phi2 a := by
  have h : c • a = MonoidAlgebra.single (1 : G) c * a := by
    rw [single_one_eq_smul_one, smul_mul_assoc, one_mul]
  rw [h, map_mul, phi2_single, map_one, smul_mul_assoc, one_mul]

lemma phi2_surjective : Function.Surjective (phi2 (k := k)) := by
  intro M
  refine ⟨M 0 0 • f1 + M 0 1 • uA + M 1 0 • vA + M 1 1 • f2, ?_⟩
  simp only [map_add, phi2_smul, phi2_f1, phi2_uA, phi2_vA, phi2_f2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

structure S1 (k : Type*) where
  val : k

def s1Equiv : S1 k ≃ k where
  toFun x := x.val
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (S1 k) := (s1Equiv (k := k)).addCommGroup

@[simp] lemma S1_add_val (x y : S1 k) : (x + y).val = x.val + y.val := by have _ := CharP.cast_eq_zero k 2; rfl
@[simp] lemma S1_zero_val : (0 : S1 k).val = 0 := by have _ := CharP.cast_eq_zero k 2; rfl

instance : Module k (S1 k) where
  smul c x := ⟨c * x.val⟩
  one_smul x := by cases x; exact congrArg S1.mk (one_mul _)
  mul_smul c d x := by cases x; exact congrArg S1.mk (mul_assoc c d _)
  smul_zero c := congrArg S1.mk (mul_zero c)
  smul_add c x y := congrArg S1.mk (mul_add c x.val y.val)
  add_smul c d x := congrArg S1.mk (add_mul c d x.val)
  zero_smul x := congrArg S1.mk (zero_mul x.val)

noncomputable instance : Module (Alg k) (S1 k) where
  smul a x := ⟨phi1 a * x.val⟩
  one_smul x := by cases x; change S1.mk (phi1 1 * _) = S1.mk _; rw [map_one, one_mul]
  mul_smul a b x := by cases x; change S1.mk (phi1 (a * b) * _) = S1.mk (phi1 a * (phi1 b * _)); rw [map_mul, mul_assoc]
  smul_zero a := by change S1.mk (phi1 a * 0) = S1.mk 0; rw [mul_zero]
  smul_add a x y := by cases x; cases y; change S1.mk (phi1 a * (_ + _)) = S1.mk (phi1 a * _ + phi1 a * _); rw [mul_add]; rfl
  add_smul a b x := by cases x; change S1.mk (phi1 (a + b) * _) = S1.mk (phi1 a * _ + phi1 b * _); rw [map_add, add_mul]
  zero_smul x := by cases x; change S1.mk (phi1 0 * _) = S1.mk 0; rw [map_zero, zero_mul]

instance : IsScalarTower k (Alg k) (S1 k) where
  smul_assoc c a x := by
    cases x
    change S1.mk (phi1 (c • a) * _) = S1.mk (c * (phi1 a * _))
    rw [phi1_smul, mul_assoc]

def s1EquivK : S1 k ≃ₗ[k] k where
  toFun x := x.val
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := S1_add_val x y
  map_smul' _ _ := rfl

lemma finrank_S1 : Module.finrank k (S1 k) = 1 := by
  rw [s1EquivK.finrank_eq, Module.finrank_self]

lemma isSimpleModule_S1 : IsSimpleModule (Alg k) (S1 k) := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have : (⟨1⟩ : S1 k) ∈ (⊥ : Submodule (Alg k) (S1 k)) := h ▸ Submodule.mem_top
    simp only [Submodule.mem_bot] at this
    have h0 := congrArg S1.val this
    rw [S1_zero_val] at h0
    exact one_ne_zero h0
  · intro N
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · right
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      have hyval : y.val ≠ 0 := fun h => hy0 (by cases y; exact congrArg S1.mk (h.trans (S1_zero_val (k := k)).symm))
      have hx : x = (MonoidAlgebra.single (1 : G) (x.val * y.val⁻¹)) • y := by
        cases x; cases y
        change S1.mk _ = S1.mk (phi1 (MonoidAlgebra.single 1 _) * _)
        rw [phi1_single, mul_assoc, inv_mul_cancel₀ hyval, mul_one]
      rw [hx]
      exact N.smul_mem _ hyN

structure S2 (k : Type*) where
  val : Fin 2 → k

def s2Equiv : S2 k ≃ (Fin 2 → k) where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (S2 k) := (s2Equiv (k := k)).addCommGroup

@[simp] lemma S2_add_val (x y : S2 k) : (x + y).val = x.val + y.val := by have _ := CharP.cast_eq_zero k 2; rfl
@[simp] lemma S2_zero_val : (0 : S2 k).val = 0 := by have _ := CharP.cast_eq_zero k 2; rfl

instance : Module k (S2 k) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by cases x; exact congrArg S2.mk (one_smul k _)
  mul_smul c d x := by cases x; exact congrArg S2.mk (mul_smul c d _)
  smul_zero c := congrArg S2.mk (smul_zero c)
  smul_add c x y := congrArg S2.mk (smul_add c x.val y.val)
  add_smul c d x := congrArg S2.mk (add_smul c d x.val)
  zero_smul x := congrArg S2.mk (zero_smul k x.val)

noncomputable instance : Module (Alg k) (S2 k) where
  smul a x := ⟨Matrix.mulVec (phi2 a) x.val⟩
  one_smul x := by cases x; change S2.mk (Matrix.mulVec (phi2 1) _) = S2.mk _; rw [map_one, Matrix.one_mulVec]
  mul_smul a b x := by cases x; change S2.mk (Matrix.mulVec (phi2 (a * b)) _) = S2.mk (Matrix.mulVec (phi2 a) (Matrix.mulVec (phi2 b) _)); rw [map_mul, Matrix.mulVec_mulVec]
  smul_zero a := by
    cases h0 : (0 : S2 k) with
    | mk v =>
      have hv : v = 0 := by rw [← S2_zero_val (k := k), h0]
      subst hv
      exact congrArg S2.mk (Matrix.mulVec_zero _)
  smul_add a x y := by
    have hadd : ∀ u v : S2 k, u + v = ⟨u.val + v.val⟩ := fun u v => by
      cases h : u + v with
      | mk w => exact congrArg S2.mk (by rw [← S2_add_val u v, h])
    rw [hadd, hadd]
    exact congrArg S2.mk (Matrix.mulVec_add _ _ _)
  add_smul a b x := by
    have hadd : ∀ u v : S2 k, u + v = ⟨u.val + v.val⟩ := fun u v => by
      cases h : u + v with
      | mk w => exact congrArg S2.mk (by rw [← S2_add_val u v, h])
    rw [hadd]
    exact congrArg S2.mk (by rw [map_add, Matrix.add_mulVec]; rfl)
  zero_smul x := by
    cases h0 : (0 : S2 k) with
    | mk v =>
      have hv : v = 0 := by rw [← S2_zero_val (k := k), h0]
      subst hv
      exact congrArg S2.mk (by rw [map_zero, Matrix.zero_mulVec])

instance : IsScalarTower k (Alg k) (S2 k) where
  smul_assoc c a x := by
    cases x
    change S2.mk (Matrix.mulVec (phi2 (c • a)) _) = S2.mk (c • Matrix.mulVec (phi2 a) _)
    rw [phi2_smul, Matrix.smul_mulVec]

def s2EquivFin2 : S2 k ≃ₗ[k] (Fin 2 → k) where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := S2_add_val x y
  map_smul' _ _ := rfl

lemma finrank_S2 : Module.finrank k (S2 k) = 2 := by
  rw [s2EquivFin2.finrank_eq, Module.finrank_fin_fun]

lemma isSimpleModule_S2 : IsSimpleModule (Alg k) (S2 k) := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have : (⟨![1, 0]⟩ : S2 k) ∈ (⊥ : Submodule (Alg k) (S2 k)) := h ▸ Submodule.mem_top
    simp only [Submodule.mem_bot] at this
    have h0 := congrFun (congrArg S2.val this) 0
    simp only [S2_zero_val, Pi.zero_apply, Matrix.cons_val_zero] at h0
    exact one_ne_zero h0
  · intro N
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · right
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      have hyval : y.val ≠ 0 := fun h => hy0 (by cases y; exact congrArg S2.mk (h.trans (S2_zero_val (k := k)).symm))
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, y.val i ≠ 0 := Function.ne_iff.mp hyval
      let M : Matrix (Fin 2) (Fin 2) k := fun r c => if c = i then x.val r * (y.val i)⁻¹ else 0
      obtain ⟨a, ha⟩ := phi2_surjective (k := k) M
      have hx : a • y = x := by
        cases x; cases y
        change S2.mk (Matrix.mulVec (phi2 a) _) = S2.mk _
        congr 1
        ext r
        simp only [ha, Matrix.mulVec, dotProduct, M]
        rw [Finset.sum_eq_single i]
        · simp [mul_assoc, inv_mul_cancel₀ hi]
        · intro j _ hji; simp [hji]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [← hx]
      exact N.smul_mem a hyN

-- Section 4: Jacobson radical J = Ideal.span {g0, g1, g2, s3}

noncomputable def K0 : Ideal (Alg k) := Ideal.span {g0, g1, g2}
noncomputable def J0 : Ideal (Alg k) := Ideal.span {g0, g1, g2, s3}

lemma g0_mem_K0 : (g0 : Alg k) ∈ K0 := by have _ := CharP.cast_eq_zero k 2; exact Ideal.subset_span (by simp)
lemma g1_mem_K0 : (g1 : Alg k) ∈ K0 := by have _ := CharP.cast_eq_zero k 2; exact Ideal.subset_span (by simp)
lemma g2_mem_K0 : (g2 : Alg k) ∈ K0 := by have _ := CharP.cast_eq_zero k 2; exact Ideal.subset_span (by simp)

lemma K0_le_J0 : (K0 : Ideal (Alg k)) ≤ J0 := by
  have _ := CharP.cast_eq_zero k 2
  exact Ideal.span_mono fun x hx => by rcases hx with rfl | rfl | rfl <;> simp

lemma g0_mem_J0 : (g0 : Alg k) ∈ J0 := K0_le_J0 g0_mem_K0
lemma g1_mem_J0 : (g1 : Alg k) ∈ J0 := K0_le_J0 g1_mem_K0
lemma g2_mem_J0 : (g2 : Alg k) ∈ J0 := K0_le_J0 g2_mem_K0
lemma s3_mem_J0 : (s3 : Alg k) ∈ J0 := by have _ := CharP.cast_eq_zero k 2; exact Ideal.subset_span (by simp)

lemma g_comm_single (z : Alg k) (hz : z ∈ ({g0, g1, g2} : Set (Alg k))) (g : G) :
    ∃ z' ∈ ({g0, g1, g2} : Set (Alg k)),
      z * MonoidAlgebra.single g 1 = MonoidAlgebra.single g 1 * z' := by
  have hdec : ∀ (b0 : BitVec 24), (b0 = bvG0 ∨ b0 = bvG1 ∨ b0 = bvG2) → ∀ (i0 : Fin 24),
      bvMul b0 (bvSingle i0) = bvMul (bvSingle i0) bvG0 ∨
      bvMul b0 (bvSingle i0) = bvMul (bvSingle i0) bvG1 ∨
      bvMul b0 (bvSingle i0) = bvMul (bvSingle i0) bvG2 := by
    intro b0 hb0
    rcases hb0 with rfl | rfl | rfl <;> intro i0 <;> revert i0 <;> decide
  rw [← permOfFin_finOfPerm g]
  rcases hz with rfl | rfl | rfl
  · rcases hdec bvG0 (Or.inl rfl) (finOfPerm g) with h | h | h
    · exact ⟨g0, by simp, by simpa [g0, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) h⟩
    · exact ⟨g1, by simp, by simpa [g0, g1, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) h⟩
    · exact ⟨g2, by simp, by simpa [g0, g2, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) h⟩
  · rcases hdec bvG1 (Or.inr (Or.inl rfl)) (finOfPerm g) with h | h | h
    · exact ⟨g0, by simp, by simpa [g1, g0, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) h⟩
    · exact ⟨g1, by simp, by simpa [g1, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) h⟩
    · exact ⟨g2, by simp, by simpa [g1, g2, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) h⟩
  · rcases hdec bvG2 (Or.inr (Or.inr rfl)) (finOfPerm g) with h | h | h
    · exact ⟨g0, by simp, by simpa [g2, g0, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) h⟩
    · exact ⟨g1, by simp, by simpa [g2, g1, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) h⟩
    · exact ⟨g2, by simp, by simpa [g2, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) h⟩

lemma K0_mul_right {x : Alg k} (hx : x ∈ K0) (a : Alg k) : x * a ∈ K0 := by
  have hsingle : ∀ (y : Alg k), y ∈ K0 → ∀ (g : G), y * MonoidAlgebra.single g 1 ∈ K0 := by
    intro y hy g
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨z', hz', heq⟩ := g_comm_single z hz g
      rw [heq]
      exact Ideal.mul_mem_left K0 _ (Ideal.subset_span hz')
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact K0.add_mem hu hv
    | smul r u _ hu => rw [smul_mul_assoc]; exact K0.smul_mem r hu
  induction a using MonoidAlgebra.induction_on with
  | of g => exact hsingle x hx g
  | add a b ha hb => rw [mul_add]; exact K0.add_mem ha hb
  | smul c a ha => rw [mul_smul_comm]; exact Submodule.smul_of_tower_mem K0 c ha

lemma sigV4_comm_single (i : Fin 24) :
    (sigV4 : Alg k) * MonoidAlgebra.single (permOfFin i) 1 =
      MonoidAlgebra.single (permOfFin i) 1 * sigV4 := by
  have h : bvMul bvSigV4 (bvSingle i) = bvMul (bvSingle i) bvSigV4 := by revert i; decide
  simpa [sigV4, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) h

lemma sigV4_comm (a : Alg k) : (sigV4 : Alg k) * a = a * sigV4 := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [← permOfFin_finOfPerm g]
    exact sigV4_comm_single (finOfPerm g)
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul c a ha => rw [mul_smul_comm, smul_mul_assoc, ha]

lemma K0_mul_K0_le : ∀ x ∈ (K0 : Ideal (Alg k)), ∀ y ∈ K0, x * y ∈ Ideal.span {sigV4} := by
  have hgen : ∀ y ∈ (K0 : Ideal (Alg k)), ∀ z ∈ ({g0, g1, g2} : Set (Alg k)),
      z * y ∈ Ideal.span {sigV4} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem w hw =>
      intro z hz
      have hprod : z * w = 0 ∨ z * w = sigV4 := by
        rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
        · left; simpa [g0, lift_mul, lift_zero] using congrArg (lift (k := k)) (by decide : bvMul bvG0 bvG0 = BitVec.ofNat 24 0)
        · right; simpa [g0, g1, sigV4, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvG0 bvG1 = bvSigV4)
        · right; simpa [g0, g2, sigV4, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvG0 bvG2 = bvSigV4)
        · right; simpa [g0, g1, sigV4, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvG1 bvG0 = bvSigV4)
        · left; simpa [g1, lift_mul, lift_zero] using congrArg (lift (k := k)) (by decide : bvMul bvG1 bvG1 = BitVec.ofNat 24 0)
        · right; simpa [g1, g2, sigV4, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvG1 bvG2 = bvSigV4)
        · right; simpa [g0, g2, sigV4, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvG2 bvG0 = bvSigV4)
        · right; simpa [g1, g2, sigV4, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul bvG2 bvG1 = bvSigV4)
        · left; simpa [g2, lift_mul, lift_zero] using congrArg (lift (k := k)) (by decide : bvMul bvG2 bvG2 = BitVec.ofNat 24 0)
      rcases hprod with h0 | h1
      · rw [h0]; exact zero_mem _
      · rw [h1]; exact Ideal.subset_span rfl
    | zero => intro z _; simp
    | add u v _ _ hu hv => intro z hz; rw [mul_add]; exact Ideal.add_mem _ (hu z hz) (hv z hz)
    | smul r u _ hu =>
      intro z hz
      change z * (r * u) ∈ Ideal.span {sigV4}
      induction r using MonoidAlgebra.induction_on with
      | of g =>
        change z * (MonoidAlgebra.single g 1 * u) ∈ Ideal.span {sigV4}
        rw [← mul_assoc]
        obtain ⟨z', hz', heq⟩ := g_comm_single z hz g
        rw [heq, mul_assoc]
        exact Ideal.mul_mem_left _ _ (hu z' hz')
      | add a b ha hb => rw [add_mul, mul_add]; exact Ideal.add_mem _ ha hb
      | smul c a ha => rw [smul_mul_assoc, mul_smul_comm]; exact Submodule.smul_of_tower_mem _ c ha
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem z hz => exact hgen y hy z hz
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact Ideal.add_mem _ hu hv
  | smul r u _ hu => rw [smul_mul_assoc]; exact Ideal.mul_mem_left _ r hu

lemma sigV4_mul_K0_eq_zero {z : Alg k} (hz : z ∈ K0) : (sigV4 : Alg k) * z = 0 := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    rcases hw with rfl | rfl | rfl
    · simpa [sigV4, g0, lift_mul, lift_zero] using congrArg (lift (k := k)) (by decide : bvMul bvSigV4 bvG0 = BitVec.ofNat 24 0)
    · simpa [sigV4, g1, lift_mul, lift_zero] using congrArg (lift (k := k)) (by decide : bvMul bvSigV4 bvG1 = BitVec.ofNat 24 0)
    · simpa [sigV4, g2, lift_mul, lift_zero] using congrArg (lift (k := k)) (by decide : bvMul bvSigV4 bvG2 = BitVec.ofNat 24 0)
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add, hu, hv, add_zero]
  | smul r u _ hu =>
    change sigV4 * (r * u) = 0
    rw [← mul_assoc, sigV4_comm r, mul_assoc, hu, mul_zero]

lemma K0_mul_K0_mul_K0_eq_zero {x y z : Alg k} (hx : x ∈ K0) (hy : y ∈ K0) (hz : z ∈ K0) :
    x * y * z = 0 := by
  have hxy : x * y ∈ Ideal.span ({sigV4} : Set (Alg k)) := K0_mul_K0_le x hx y hy
  generalize x * y = w at hxy ⊢
  induction hxy using Submodule.span_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff] at hw
    rw [hw]
    exact sigV4_mul_K0_eq_zero hz
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul, hu, hv, add_zero]
  | smul r u _ hu => rw [smul_mul_assoc, hu, smul_zero]

lemma s3_mul_any_mul_s3 (a : Alg k) : (s3 : Alg k) * a * s3 = 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change s3 * MonoidAlgebra.single g 1 * s3 = 0
    rw [← permOfFin_finOfPerm g]
    have hdec : ∀ i : Fin 24, bvMul (bvMul bvS3 (bvSingle i)) bvS3 = BitVec.ofNat 24 0 := by
      decide
    simpa [s3, lift_bvSingle, lift_mul, lift_zero] using congrArg (lift (k := k)) (hdec (finOfPerm g))
  | add a b ha hb => rw [mul_add, add_mul, ha, hb, add_zero]
  | smul c a ha => rw [mul_smul_comm, smul_mul_assoc, ha, smul_zero]

lemma single_mul_s3_sub_mem_K0 (g : G) :
    MonoidAlgebra.single g (1 : k) * s3 - s3 ∈ K0 := by
  rw [sub_eq_add_A, ← permOfFin_finOfPerm g, ← lift_bvSingle]
  have hdec : ∀ i : Fin 24,
      bvMul (bvSingle i) bvS3 ^^^ bvS3 = BitVec.ofNat 24 0 ∨
      bvMul (bvSingle i) bvS3 ^^^ bvS3 = bvMul bvG0 bvS3 ∨
      bvMul (bvSingle i) bvS3 ^^^ bvS3 = bvMul bvG1 bvS3 ∨
      bvMul (bvSingle i) bvS3 ^^^ bvS3 = bvMul bvG2 bvS3 := by
    decide
  rw [s3, ← lift_mul, ← lift_xor]
  rcases hdec (finOfPerm g) with h | h | h | h
  · rw [h, lift_zero]; exact zero_mem K0
  · rw [h, lift_mul]; exact K0_mul_right g0_mem_K0 _
  · rw [h, lift_mul]; exact K0_mul_right g1_mem_K0 _
  · rw [h, lift_mul]; exact K0_mul_right g2_mem_K0 _

lemma mem_J0_decomp {x : Alg k} (hx : x ∈ J0) :
    ∃ y ∈ (K0 : Ideal (Alg k)), ∃ c : k, x = y + c • s3 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨g0, g0_mem_K0, 0, by simp⟩
    · exact ⟨g1, g1_mem_K0, 0, by simp⟩
    · exact ⟨g2, g2_mem_K0, 0, by simp⟩
    · exact ⟨0, zero_mem K0, 1, by simp⟩
  | zero => exact ⟨0, zero_mem K0, 0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨yu, hyu, cu, rfl⟩ := hu
    obtain ⟨yv, hyv, cv, rfl⟩ := hv
    exact ⟨yu + yv, K0.add_mem hyu hyv, cu + cv, by rw [add_smul]; abel⟩
  | smul r u _ hu =>
    obtain ⟨y, hy, c, rfl⟩ := hu
    have hrs3 : ∃ y' ∈ (K0 : Ideal (Alg k)), ∃ d : k, r * s3 = y' + d • s3 := by
      induction r using MonoidAlgebra.induction_on with
      | of g =>
        refine ⟨MonoidAlgebra.single g 1 * s3 - s3, single_mul_s3_sub_mem_K0 g, 1, ?_⟩
        change MonoidAlgebra.single g 1 * s3 = _
        simp
      | add a b ha hb =>
        obtain ⟨ya, hya, da, ha'⟩ := ha
        obtain ⟨yb, hyb, db, hb'⟩ := hb
        exact ⟨ya + yb, K0.add_mem hya hyb, da + db, by rw [add_mul, ha', hb', add_smul]; abel⟩
      | smul d a ha =>
        obtain ⟨ya, hya, da, ha'⟩ := ha
        exact ⟨d • ya, Submodule.smul_of_tower_mem K0 d hya, d * da, by rw [smul_mul_assoc, ha', smul_add, mul_smul]⟩
    obtain ⟨y', hy', d, hrs3'⟩ := hrs3
    refine ⟨r * y + c • y', K0.add_mem (Ideal.mul_mem_left K0 r hy) (Submodule.smul_of_tower_mem K0 c hy'), c * d, ?_⟩
    change r * (y + c • s3) = _
    rw [mul_add, mul_smul_comm, hrs3', smul_add, mul_smul, add_assoc]

lemma J0_mul4_eq_zero {a b c d : Alg k} (ha : a ∈ J0) (hb : b ∈ J0) (hc : c ∈ J0) (hd : d ∈ J0) :
    a * b * c * d = 0 := by
  obtain ⟨a', ha', ca, rfl⟩ := mem_J0_decomp ha
  obtain ⟨b', hb', cb, rfl⟩ := mem_J0_decomp hb
  obtain ⟨c', hc', cc, rfl⟩ := mem_J0_decomp hc
  obtain ⟨d', hd', cd, rfl⟩ := mem_J0_decomp hd
  have h1 : ∀ (x y z : Alg k), x ∈ K0 → y ∈ K0 → z ∈ K0 →
      (x * y * z) * d' = 0 ∧ (x * y * z) * (cd • s3) = 0 := by
    intro x y z hx hy hz
    rw [K0_mul_K0_mul_K0_eq_zero hx hy hz]
    simp
  have h2 : ∀ (x y : Alg k), x ∈ K0 → y ∈ K0 →
      x * (cb • s3) * y * d' = 0 := fun x y hx hy =>
    K0_mul_K0_mul_K0_eq_zero (K0_mul_right hx _) hy hd'
  have h3 : ∀ (x y : Alg k), x ∈ K0 → y ∈ K0 →
      (ca • s3) * x * y * d' = 0 := by
    intro x y hx hy
    have : ca • s3 * x * y * d' = ca • (s3 * (x * y * d')) := by
      simp [mul_assoc]
    rw [this, K0_mul_K0_mul_K0_eq_zero hx hy hd', mul_zero, smul_zero]
  have hs : ∀ (x y : Alg k), s3 * x * s3 * y = 0 := fun x y => by
    rw [s3_mul_any_mul_s3, zero_mul]
  have hs' : ∀ (x y : Alg k), x * s3 * y * s3 = 0 := fun x y => by
    calc x * s3 * y * s3 = x * (s3 * y * s3) := by simp [mul_assoc]
      _ = 0 := by rw [s3_mul_any_mul_s3, mul_zero]
  have hs'' : ∀ (x y : Alg k), x * y * s3 * s3 = 0 := fun x y => by
    have h0 : (s3 : Alg k) * s3 = 0 := by simpa using s3_mul_any_mul_s3 (1 : Alg k)
    calc x * y * s3 * s3 = x * y * (s3 * s3) := by simp [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  have hs3 : ∀ (x y : Alg k), s3 * s3 * x * y = 0 := fun x y => by
    have h0 : (s3 : Alg k) * s3 = 0 := by simpa using s3_mul_any_mul_s3 (1 : Alg k)
    rw [h0, zero_mul, zero_mul]
  have hs4 : ∀ (x y : Alg k), x * s3 * s3 * y = 0 := fun x y => by
    have h0 : (s3 : Alg k) * s3 = 0 := by simpa using s3_mul_any_mul_s3 (1 : Alg k)
    calc x * s3 * s3 * y = x * (s3 * s3) * y := by simp [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have hs5 : ∀ (x y : Alg k), s3 * x * y * s3 = 0 := fun x y => by
    calc s3 * x * y * s3 = s3 * (x * y) * s3 := by simp [mul_assoc]
      _ = 0 := s3_mul_any_mul_s3 (x * y)
  have h1a := (h1 a' b' c' ha' hb' hc').1
  have h1b := (h1 a' b' c' ha' hb' hc').2
  have h2a := h2 a' c' ha' hc'
  have h2b : a' * b' * (cc • s3) * d' = 0 := by
    rw [mul_assoc a' b']
    exact K0_mul_K0_mul_K0_eq_zero ha' (K0_mul_right hb' _) hd'
  have h3a := h3 b' c' hb' hc'
  simp only [add_mul, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm] at h1b h2a h2b h3a ⊢
  rw [h1a, h1b, h2a, h2b, h3a, hs, hs, hs', hs', hs'', hs'', hs3, hs3, hs4, hs4, hs5]
  simp

lemma J0_pow_four_eq_bot : (J0 : Ideal (Alg k)) ^ 4 = ⊥ := by
  rw [eq_bot_iff, Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_one]
  let S3 : Submodule (Alg k) (Alg k) :=
    { carrier := {x : Alg k | ∀ d ∈ J0, x * d = 0}
      add_mem' := fun hx hy d hd => by rw [add_mul, hx d hd, hy d hd, add_zero]
      zero_mem' := fun d _ => zero_mul d
      smul_mem' := fun r x hx d hd => by
        change (r * x) * d = 0
        rw [mul_assoc, hx d hd, mul_zero] }
  let S2 : Submodule (Alg k) (Alg k) :=
    { carrier := {y : Alg k | ∀ c ∈ J0, ∀ d ∈ J0, y * c * d = 0}
      add_mem' := fun hx hy c hc d hd => by rw [add_mul, add_mul, hx c hc d hd, hy c hc d hd, add_zero]
      zero_mem' := fun c _ d _ => by simp
      smul_mem' := fun r y hy c hc d hd => by
        change (r * y) * c * d = 0
        rw [mul_assoc, mul_assoc, ← mul_assoc y c d, hy c hc d hd, mul_zero] }
  have h2 : (J0 : Ideal (Alg k)) * J0 ≤ S2 :=
    Submodule.mul_le.mpr fun a ha b hb c hc d hd => J0_mul4_eq_zero ha hb hc hd
  have h3 : (J0 : Ideal (Alg k)) * J0 * J0 ≤ S3 :=
    Submodule.mul_le.mpr fun y hy c hc d hd => h2 hy c hc d hd
  exact Submodule.mul_le.mpr fun x hx d hd => h3 hx d hd

lemma t1_eq_g0_g1_s3 : (t1 : Alg k) = g0 * g1 * s3 := by
  simpa [t1, bvT1, g0, g1, s3, lift_mul] using
    congrArg (lift (k := k)) (by decide : bvMul bvSigV4 bvS3 = bvMul (bvMul bvG0 bvG1) bvS3)

lemma t1_ne_zero : (t1 : Alg k) ≠ 0 := by
  rw [t1, ← lift_zero]
  exact lift_injective.ne (by decide)

lemma t1_mem_J0_pow_three : (t1 : Alg k) ∈ (J0 : Ideal (Alg k)) ^ 3 := by
  rw [t1_eq_g0_g1_s3, Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_one]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul g0_mem_J0 g1_mem_J0) s3_mem_J0

lemma J0_pow_three_ne_bot : (J0 : Ideal (Alg k)) ^ 3 ≠ ⊥ := by
  intro h
  have : (t1 : Alg k) ∈ (⊥ : Ideal (Alg k)) := h ▸ t1_mem_J0_pow_three
  exact t1_ne_zero this

lemma J0_le_jacobson : (J0 : Ideal (Alg k)) ≤ Ring.jacobson (Alg k) := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine le_sInf fun m hm => ?_
  intro x hx
  by_contra hxm
  have htop : m ⊔ Ideal.span {x} = ⊤ := by
    by_contra hne
    have hmeq : m = m ⊔ Ideal.span {x} := hm.eq_of_le hne le_sup_left
    have hx' : x ∈ m ⊔ Ideal.span {x} := Submodule.mem_sup_right (Ideal.subset_span rfl)
    rw [← hmeq] at hx'
    exact hxm hx'
  have h1 : (1 : Alg k) ∈ m ⊔ Ideal.span {x} := htop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨y, hy, z, hz, hyz⟩ := h1
  rw [Submodule.mem_span_singleton] at hz
  obtain ⟨a, rfl⟩ := hz
  change y + a * x = 1 at hyz
  have hax : a * x ∈ J0 := Ideal.mul_mem_left J0 a hx
  have hax4 : (a * x) ^ 4 = 0 := by
    have : (a * x) ^ 4 = (a * x) * (a * x) * (a * x) * (a * x) := by noncomm_ring
    rw [this]
    exact J0_mul4_eq_zero hax hax hax hax
  have hy_eq : y = 1 - a * x := eq_sub_of_add_eq hyz
  have hinv : (1 + a * x + (a * x) ^ 2 + (a * x) ^ 3) * y = 1 := by
    rw [hy_eq]
    calc (1 + a * x + (a * x) ^ 2 + (a * x) ^ 3) * (1 - a * x)
        = 1 - (a * x) ^ 4 := by noncomm_ring
      _ = 1 := by rw [hax4, sub_zero]
  have h1m : (1 : Alg k) ∈ m := by
    rw [← hinv]
    exact Ideal.mul_mem_left m _ hy
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)

lemma jacobson_le_ker :
    Ring.jacobson (Alg k) ≤ RingHom.ker (phi1 (k := k)) ⊓ RingHom.ker (phi2 (k := k)) := by
  intro r hr
  have : IsSimpleModule (Alg k) (S1 k) := isSimpleModule_S1
  have : IsSimpleModule (Alg k) (S2 k) := isSimpleModule_S2
  have h1 : r ∈ Module.annihilator (Alg k) (S1 k) :=
    IsSemisimpleModule.jacobson_le_annihilator (Alg k) (S1 k) hr
  have h2 : r ∈ Module.annihilator (Alg k) (S2 k) :=
    IsSemisimpleModule.jacobson_le_annihilator (Alg k) (S2 k) hr
  rw [Module.mem_annihilator] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, RingHom.mem_ker]
    have h1' := congrArg S1.val (h1 ⟨1⟩)
    rw [S1_zero_val] at h1'
    change phi1 r * 1 = 0 at h1'
    simpa using h1'
  · rw [SetLike.mem_coe, RingHom.mem_ker]
    ext i j
    fin_cases j
    · have h2' := congrFun (congrArg S2.val (h2 ⟨![1, 0]⟩)) i
      rw [S2_zero_val] at h2'
      change (Matrix.mulVec (phi2 r) ![1, 0]) i = 0 at h2'
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2'
    · have h2' := congrFun (congrArg S2.val (h2 ⟨![0, 1]⟩)) i
      rw [S2_zero_val] at h2'
      change (Matrix.mulVec (phi2 r) ![0, 1]) i = 0 at h2'
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2'

lemma single_sub_proj_mem_J0 (i : Fin 24) :
    MonoidAlgebra.single (permOfFin i) (1 : k) - lift (projBv i) ∈ J0 := by
  rw [sub_eq_add_A, ← lift_bvSingle i, ← lift_xor]
  have h1 : bvSingle i ^^^ bvSingle (s3Part i) = BitVec.ofNat 24 0 ∨
      bvSingle i ^^^ bvSingle (s3Part i) = bvMul bvG0 (bvSingle (s3Part i)) ∨
      bvSingle i ^^^ bvSingle (s3Part i) = bvMul bvG1 (bvSingle (s3Part i)) ∨
      bvSingle i ^^^ bvSingle (s3Part i) = bvMul bvG2 (bvSingle (s3Part i)) := by
    revert i; decide
  have h2 : bvSingle (s3Part i) ^^^ projBv i = BitVec.ofNat 24 0 ∨
      bvSingle (s3Part i) ^^^ projBv i = bvS3 := by
    revert i; decide
  have hsplit : bvSingle i ^^^ projBv i =
      (bvSingle i ^^^ bvSingle (s3Part i)) ^^^ (bvSingle (s3Part i) ^^^ projBv i) := by
    revert i; decide
  rw [hsplit, lift_xor]
  refine J0.add_mem ?_ ?_
  · rcases h1 with h | h | h | h
    · rw [h, lift_zero]; exact zero_mem J0
    · rw [h, lift_mul]; exact K0_le_J0 (K0_mul_right g0_mem_K0 _)
    · rw [h, lift_mul]; exact K0_le_J0 (K0_mul_right g1_mem_K0 _)
    · rw [h, lift_mul]; exact K0_le_J0 (K0_mul_right g2_mem_K0 _)
  · rcases h2 with h | h
    · rw [h, lift_zero]; exact zero_mem J0
    · rw [h]; exact s3_mem_J0

lemma lift_projBv (i : Fin 24) :
    lift (k := k) (projBv i) =
      phi1 (MonoidAlgebra.single (permOfFin i) (1 : k)) • e1 +
      (phi2 (MonoidAlgebra.single (permOfFin i) (1 : k)) 0 0) • f1 +
      (phi2 (MonoidAlgebra.single (permOfFin i) (1 : k)) 1 1) • f2 +
      (phi2 (MonoidAlgebra.single (permOfFin i) (1 : k)) 0 1) • uA +
      (phi2 (MonoidAlgebra.single (permOfFin i) (1 : k)) 1 0) • vA := by
  unfold projBv
  simp only [lift_xor, phi1_single, phi2_single, one_smul, rho, MonoidHom.coe_mk, OneHom.coe_mk,
    finOfPerm_permOfFin, mat2OfBool, e1, f1, f2, uA, vA]
  cases (mat2Bool i).1 <;> cases (mat2Bool i).2.1 <;>
    cases (mat2Bool i).2.2.1 <;> cases (mat2Bool i).2.2.2 <;>
    simp [lift_zero]

lemma sub_proj_mem_J0 (a : Alg k) :
    a - (phi1 a • e1 + (phi2 a 0 0) • f1 + (phi2 a 1 1) • f2 +
      (phi2 a 0 1) • uA + (phi2 a 1 0) • vA) ∈ J0 := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    simp only [MonoidAlgebra.of_apply]
    rw [← permOfFin_finOfPerm g, ← lift_projBv]
    exact single_sub_proj_mem_J0 (finOfPerm g)
  | add a b ha hb =>
    have heq :
        (a + b) - (phi1 (a + b) • e1 + (phi2 (a + b) 0 0) • f1 + (phi2 (a + b) 1 1) • f2 +
          (phi2 (a + b) 0 1) • uA + (phi2 (a + b) 1 0) • vA) =
        (a - (phi1 a • e1 + (phi2 a 0 0) • f1 + (phi2 a 1 1) • f2 +
          (phi2 a 0 1) • uA + (phi2 a 1 0) • vA)) +
        (b - (phi1 b • e1 + (phi2 b 0 0) • f1 + (phi2 b 1 1) • f2 +
          (phi2 b 0 1) • uA + (phi2 b 1 0) • vA)) := by
      simp only [map_add, Matrix.add_apply, add_smul]
      abel
    rw [heq]
    exact J0.add_mem ha hb
  | smul c a ha =>
    have heq :
        (c • a) - (phi1 (c • a) • e1 + (phi2 (c • a) 0 0) • f1 + (phi2 (c • a) 1 1) • f2 +
          (phi2 (c • a) 0 1) • uA + (phi2 (c • a) 1 0) • vA) =
        c • (a - (phi1 a • e1 + (phi2 a 0 0) • f1 + (phi2 a 1 1) • f2 +
          (phi2 a 0 1) • uA + (phi2 a 1 0) • vA)) := by
      simp only [phi1_smul, phi2_smul, Matrix.smul_apply, smul_eq_mul, smul_sub, smul_add, mul_smul]
    rw [heq]
    exact Submodule.smul_of_tower_mem J0 c ha

lemma ker_le_J0 :
    RingHom.ker (phi1 (k := k)) ⊓ RingHom.ker (phi2 (k := k)) ≤ J0 := by
  intro a ha
  have h1 : phi1 a = 0 := ha.1
  have h2 : phi2 a = 0 := ha.2
  have hmem := sub_proj_mem_J0 a
  simp only [h1, h2, Matrix.zero_apply, zero_smul, add_zero, sub_zero] at hmem
  exact hmem

lemma jacobson_eq_J0 : Ring.jacobson (Alg k) = J0 :=
  le_antisymm (jacobson_le_ker.trans ker_le_J0) J0_le_jacobson

lemma jacobson_eq_ker :
    Ring.jacobson (Alg k) = RingHom.ker (phi1 (k := k)) ⊓ RingHom.ker (phi2 (k := k)) :=
  le_antisymm jacobson_le_ker (ker_le_J0.trans J0_le_jacobson)

lemma jacobson_pow_four_eq_bot : Ring.jacobson (Alg k) ^ 4 = ⊥ := by
  rw [jacobson_eq_J0]; exact J0_pow_four_eq_bot

lemma jacobson_pow_three_ne_bot : Ring.jacobson (Alg k) ^ 3 ≠ ⊥ := by
  rw [jacobson_eq_J0]; exact J0_pow_three_ne_bot

-- Section 5: Classification of all simple A-modules in any universe v

lemma bijective_of_nonzero_simple {M N : Type*} [AddCommGroup M] [Module (Alg k) M]
    [AddCommGroup N] [Module (Alg k) N] [IsSimpleModule (Alg k) M] [IsSimpleModule (Alg k) N]
    (f : M →ₗ[Alg k] N) (hf : f ≠ 0) : Function.Bijective f := by
  have _ := CharP.cast_eq_zero k 2
  constructor
  · rw [← LinearMap.ker_eq_bot]
    rcases eq_bot_or_eq_top (LinearMap.ker f) with h | h
    · exact h
    · exfalso; apply hf; ext x
      have hx : x ∈ LinearMap.ker f := h ▸ Submodule.mem_top
      exact hx
  · rw [← LinearMap.range_eq_top]
    rcases eq_bot_or_eq_top (LinearMap.range f) with h | h
    · exfalso; apply hf; ext x
      have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
      rw [h] at hx
      exact hx
    · exact h

lemma classify_simple {S : Type*} [AddCommGroup S] [Module (Alg k) S]
    [IsSimpleModule (Alg k) S] :
    Nonempty (S ≃ₗ[Alg k] S1 k) ∨ Nonempty (S ≃ₗ[Alg k] S2 k) := by
  have : IsSimpleModule (Alg k) (S1 k) := isSimpleModule_S1
  have : IsSimpleModule (Alg k) (S2 k) := isSimpleModule_S2
  have hJ : RingHom.ker (phi1 (k := k)) ⊓ RingHom.ker (phi2 (k := k)) ≤
      Module.annihilator (Alg k) S :=
    jacobson_eq_ker (k := k) ▸ IsSemisimpleModule.jacobson_le_annihilator (Alg k) S
  have hann : ∀ a : Alg k, phi1 a = 0 → phi2 a = 0 → ∀ x : S, a • x = 0 := fun a h1 h2 x =>
    Module.mem_annihilator.mp (hJ ⟨h1, h2⟩) x
  obtain ⟨s, _, hs⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (bot_ne_top (α := Submodule (Alg k) S)).symm
  have hsum : (e1 : Alg k) • s + (f1 : Alg k) • s + (f2 : Alg k) • s = s := by
    rw [← add_smul, ← add_smul, e1_add_f1_add_f2, one_smul]
  by_cases he1 : (e1 : Alg k) • s ≠ 0
  · left
    let φ : S1 k →ₗ[Alg k] S :=
      { toFun := fun x => (MonoidAlgebra.single (1 : G) x.val) • ((e1 : Alg k) • s)
        map_add' := fun x y => by
          simp only [S1_add_val, MonoidAlgebra.single_add, add_smul]
        map_smul' := fun a x => by
          change (MonoidAlgebra.single 1 (phi1 a * x.val)) • ((e1 : Alg k) • s) =
            a • ((MonoidAlgebra.single 1 x.val) • ((e1 : Alg k) • s))
          rw [smul_smul, smul_smul, smul_smul]
          have hker1 : phi1 (MonoidAlgebra.single (1 : G) (phi1 a * x.val) * e1 -
              a * (MonoidAlgebra.single (1 : G) x.val * e1)) = 0 := by
            simp [map_sub, map_mul, phi1_single, phi1_e1]
          have hker2 : phi2 (MonoidAlgebra.single (1 : G) (phi1 a * x.val) * e1 -
              a * (MonoidAlgebra.single (1 : G) x.val * e1)) = 0 := by
            simp [map_sub, map_mul, phi2_e1]
          have hz := hann _ hker1 hker2 s
          rw [sub_smul, sub_eq_zero] at hz
          rw [mul_assoc]
          exact hz }
    have hφ : φ ≠ 0 := by
      intro h0
      have := congrArg (fun f => f ⟨1⟩) h0
      simp only [LinearMap.zero_apply, φ, LinearMap.coe_mk, AddHom.coe_mk] at this
      have h1 : MonoidAlgebra.single (1 : G) (1 : k) = (1 : Alg k) := rfl
      rw [h1, one_smul] at this
      exact he1 this
    exact ⟨(LinearEquiv.ofBijective φ (bijective_of_nonzero_simple φ hφ)).symm⟩
  · right
    push Not at he1
    have ht_ex : ∃ t : S, t ≠ 0 ∧ (f1 : Alg k) • t = t := by
      by_cases hf1 : (f1 : Alg k) • s ≠ 0
      · exact ⟨f1 • s, hf1, by rw [smul_smul, f1_mul_f1]⟩
      · push Not at hf1
        have hf2 : (f2 : Alg k) • s ≠ 0 := by
          intro h0
          rw [he1, hf1, h0, zero_add, zero_add] at hsum
          exact hs hsum.symm
        refine ⟨(uA : Alg k) • ((f2 : Alg k) • s), ?_, ?_⟩
        · intro h0
          have := congrArg (fun x : S => (vA : Alg k) • x) h0
          rw [smul_zero, smul_smul, vA_mul_uA, smul_smul, f2_mul_f2] at this
          exact hf2 this
        · rw [smul_smul, f1_mul_uA]
    obtain ⟨t, ht0, hft⟩ := ht_ex
    let φ : S2 k →ₗ[Alg k] S :=
      { toFun := fun x =>
          (MonoidAlgebra.single (1 : G) (x.val 0) * f1 +
           MonoidAlgebra.single (1 : G) (x.val 1) * vA) • t
        map_add' := fun x y => by
          simp only [S2_add_val, Pi.add_apply, MonoidAlgebra.single_add, add_mul, add_smul]
          abel
        map_smul' := fun a x => by
          change (MonoidAlgebra.single 1 ((Matrix.mulVec (phi2 a) x.val) 0) * f1 +
            MonoidAlgebra.single 1 ((Matrix.mulVec (phi2 a) x.val) 1) * vA) • t =
            a • ((MonoidAlgebra.single 1 (x.val 0) * f1 +
              MonoidAlgebra.single 1 (x.val 1) * vA) • t)
          rw [smul_smul]
          have hker1 : phi1 ((MonoidAlgebra.single 1 ((Matrix.mulVec (phi2 a) x.val) 0) * f1 +
              MonoidAlgebra.single 1 ((Matrix.mulVec (phi2 a) x.val) 1) * vA) -
              a * (MonoidAlgebra.single 1 (x.val 0) * f1 +
                MonoidAlgebra.single 1 (x.val 1) * vA)) = 0 := by
            simp [map_sub, map_add, map_mul, phi1_f1, phi1_vA]
          have hker2 : phi2 ((MonoidAlgebra.single 1 ((Matrix.mulVec (phi2 a) x.val) 0) * f1 +
              MonoidAlgebra.single 1 ((Matrix.mulVec (phi2 a) x.val) 1) * vA) -
              a * (MonoidAlgebra.single 1 (x.val 0) * f1 +
                MonoidAlgebra.single 1 (x.val 1) * vA)) = 0 := by
            simp only [map_sub, map_add, map_mul, phi2_single, map_one, phi2_f1, phi2_vA,
              Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two]
          have hz := hann _ hker1 hker2 t
          rw [sub_smul, sub_eq_zero] at hz
          exact hz }
    have hφ : φ ≠ 0 := by
      intro h0
      have := congrArg (fun f => f ⟨![1, 0]⟩) h0
      simp only [LinearMap.zero_apply, φ, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        MonoidAlgebra.single_zero, zero_mul, add_zero] at this
      have h1 : MonoidAlgebra.single (1 : G) (1 : k) = (1 : Alg k) := rfl
      rw [h1, one_mul, hft] at this
      exact ht0 this
    exact ⟨(LinearEquiv.ofBijective φ (bijective_of_nonzero_simple φ hφ)).symm⟩

-- Section 6: Projective modules P1, P2 and A ≃ₗ[A] P1 × P2 × P2

noncomputable def P1Sub : Submodule (Alg k) (Alg k) := Submodule.span (Alg k) {e1}
noncomputable def P2Sub : Submodule (Alg k) (Alg k) := Submodule.span (Alg k) {f1}

abbrev P1 (k : Type*) [Field k] [CharP k 2] := ↥(P1Sub (k := k))
abbrev P2 (k : Type*) [Field k] [CharP k 2] := ↥(P2Sub (k := k))

lemma mem_P1Sub_iff {x : Alg k} : x ∈ P1Sub ↔ x * e1 = x := by
  constructor
  · intro hx
    rw [P1Sub, Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    change (a * e1) * e1 = a * e1
    rw [mul_assoc, e1_mul_e1]
  · intro hx
    rw [P1Sub, Submodule.mem_span_singleton]
    exact ⟨x, hx⟩

lemma mem_P2Sub_iff {x : Alg k} : x ∈ P2Sub ↔ x * f1 = x := by
  constructor
  · intro hx
    rw [P2Sub, Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    change (a * f1) * f1 = a * f1
    rw [mul_assoc, f1_mul_f1]
  · intro hx
    rw [P2Sub, Submodule.mem_span_singleton]
    exact ⟨x, hx⟩

lemma e1_mem_P1Sub : (e1 : Alg k) ∈ P1Sub := mem_P1Sub_iff.mpr e1_mul_e1
lemma f1_mem_P2Sub : (f1 : Alg k) ∈ P2Sub := mem_P2Sub_iff.mpr f1_mul_f1

noncomputable def algEquivProd : Alg k ≃ₗ[Alg k] P1 k × P2 k × P2 k where
  toFun a :=
    (⟨a * e1, mem_P1Sub_iff.mpr (by rw [mul_assoc, e1_mul_e1])⟩,
     ⟨a * f1, mem_P2Sub_iff.mpr (by rw [mul_assoc, f1_mul_f1])⟩,
     ⟨a * vA, mem_P2Sub_iff.mpr (by rw [mul_assoc, vA_mul_f1])⟩)
  invFun p := p.1.1 + p.2.1.1 + p.2.2.1 * uA
  left_inv a := by
    simp only
    calc a * e1 + a * f1 + a * vA * uA
        = a * e1 + a * f1 + a * (vA * uA) := by rw [mul_assoc]
      _ = a * (e1 + f1 + f2) := by rw [vA_mul_uA, mul_add, mul_add]
      _ = a := by rw [e1_add_f1_add_f2, mul_one]
  right_inv p := by
    rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    rw [mem_P1Sub_iff] at hx
    rw [mem_P2Sub_iff] at hy hz
    ext
    · simp only [add_mul, hx, mul_assoc, uA_mul_e1, mul_zero, add_zero]
      rw [← hy, mul_assoc, f1_mul_e1, mul_zero, add_zero]
    · simp only [add_mul, hy, mul_assoc, uA_mul_f1, mul_zero, add_zero]
      rw [← hx, mul_assoc, e1_mul_f1, mul_zero, zero_add]
    · simp only [add_mul, mul_assoc, uA_mul_vA, hz]
      rw [← hx, ← hy, mul_assoc, mul_assoc, e1_mul_vA, f1_mul_vA, mul_zero, mul_zero,
        zero_add, zero_add]
  map_add' a b := by ext <;> simp [add_mul]
  map_smul' r a := by ext <;> simp [smul_eq_mul, mul_assoc]

lemma projective_P1 : Module.Projective (Alg k) (P1 k) := by
  refine Module.Projective.of_split
    (P1Sub.subtype)
    ({ toFun := fun a => ⟨a * e1, mem_P1Sub_iff.mpr (by rw [mul_assoc, e1_mul_e1])⟩
       map_add' := fun a b => by ext; simp [add_mul]
       map_smul' := fun r a => by ext; simp [smul_eq_mul, mul_assoc] } : Alg k →ₗ[Alg k] P1 k)
    ?_
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  apply Subtype.ext
  exact mem_P1Sub_iff.mp hx

lemma projective_P2 : Module.Projective (Alg k) (P2 k) := by
  refine Module.Projective.of_split
    (P2Sub.subtype)
    ({ toFun := fun a => ⟨a * f1, mem_P2Sub_iff.mpr (by rw [mul_assoc, f1_mul_f1])⟩
       map_add' := fun a b => by ext; simp [add_mul]
       map_smul' := fun r a => by ext; simp [smul_eq_mul, mul_assoc] } : Alg k →ₗ[Alg k] P2 k)
    ?_
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  apply Subtype.ext
  exact mem_P2Sub_iff.mp hx

-- Section 7: Socle submodules T1, T2

noncomputable def T1Sub : Submodule (Alg k) (Alg k) := Submodule.span (Alg k) {t1}
noncomputable def T2Sub : Submodule (Alg k) (Alg k) := Submodule.span (Alg k) {t20, t21}

lemma single_mul_t1 (g : G) : MonoidAlgebra.single g (1 : k) * t1 = t1 := by
  rw [← permOfFin_finOfPerm g, ← lift_bvSingle, t1, ← lift_mul]
  have hdec : ∀ i : Fin 24, bvMul (bvSingle i) bvT1 = bvT1 := by decide
  exact congrArg (lift (k := k)) (hdec (finOfPerm g))

lemma mul_t1 (a : Alg k) : a * t1 = phi1 a • t1 := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change MonoidAlgebra.single g 1 * t1 = phi1 (MonoidAlgebra.single g 1) • t1
    rw [single_mul_t1, phi1_single, one_smul]
  | add a b ha hb => rw [add_mul, ha, hb, map_add, add_smul]
  | smul c a ha => rw [smul_mul_assoc, ha, phi1_smul, mul_smul]

set_option maxRecDepth 2000 in
lemma single_mul_t20 (g : G) :
    MonoidAlgebra.single g (1 : k) * t20 =
      (rho (k := k) g 0 0) • t20 + (rho (k := k) g 1 0) • t21 := by
  rw [← permOfFin_finOfPerm g, ← lift_bvSingle, t20, t21, ← lift_mul]
  have hdec : ∀ i : Fin 24,
      bvMul (bvSingle i) bvT20 =
        (if (mat2Bool i).1 then bvT20 else BitVec.ofNat 24 0) ^^^
        (if (mat2Bool i).2.2.1 then bvT21 else BitVec.ofNat 24 0) := by
    decide
  rw [hdec (finOfPerm g), lift_xor]
  simp only [rho, MonoidHom.coe_mk, OneHom.coe_mk, finOfPerm_permOfFin, mat2OfBool]
  cases (mat2Bool (finOfPerm g)).1 <;> cases (mat2Bool (finOfPerm g)).2.2.1 <;>
    simp [lift_zero]

set_option maxRecDepth 2000 in
lemma single_mul_t21 (g : G) :
    MonoidAlgebra.single g (1 : k) * t21 =
      (rho (k := k) g 0 1) • t20 + (rho (k := k) g 1 1) • t21 := by
  rw [← permOfFin_finOfPerm g, ← lift_bvSingle, t20, t21, ← lift_mul]
  have hdec : ∀ i : Fin 24,
      bvMul (bvSingle i) bvT21 =
        (if (mat2Bool i).2.1 then bvT20 else BitVec.ofNat 24 0) ^^^
        (if (mat2Bool i).2.2.2 then bvT21 else BitVec.ofNat 24 0) := by
    decide
  rw [hdec (finOfPerm g), lift_xor]
  simp only [rho, MonoidHom.coe_mk, OneHom.coe_mk, finOfPerm_permOfFin, mat2OfBool]
  cases (mat2Bool (finOfPerm g)).2.1 <;> cases (mat2Bool (finOfPerm g)).2.2.2 <;>
    simp [lift_zero]

lemma mul_t20 (a : Alg k) : a * t20 = (phi2 a 0 0) • t20 + (phi2 a 1 0) • t21 := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change MonoidAlgebra.single g 1 * t20 =
      (phi2 (MonoidAlgebra.single g 1) 0 0) • t20 + (phi2 (MonoidAlgebra.single g 1) 1 0) • t21
    simp [single_mul_t20, phi2_single]
  | add a b ha hb => rw [add_mul, ha, hb, map_add]; simp [add_smul]; abel
  | smul c a ha => rw [smul_mul_assoc, ha, phi2_smul]; simp [smul_add, mul_smul]

lemma mul_t21 (a : Alg k) : a * t21 = (phi2 a 0 1) • t20 + (phi2 a 1 1) • t21 := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change MonoidAlgebra.single g 1 * t21 =
      (phi2 (MonoidAlgebra.single g 1) 0 1) • t20 + (phi2 (MonoidAlgebra.single g 1) 1 1) • t21
    simp [single_mul_t21, phi2_single]
  | add a b ha hb => rw [add_mul, ha, hb, map_add]; simp [add_smul]; abel
  | smul c a ha => rw [smul_mul_assoc, ha, phi2_smul]; simp [smul_add, mul_smul]

lemma t20_ne_zero : (t20 : Alg k) ≠ 0 := by
  rw [t20, ← lift_zero]; exact lift_injective.ne (by decide)

noncomputable def s1ToT1 : S1 k →ₗ[Alg k] T1Sub (k := k) where
  toFun x := ⟨x.val • t1, Submodule.smul_of_tower_mem T1Sub x.val (Submodule.subset_span rfl)⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [S1_add_val, add_smul, Submodule.coe_add]
  map_smul' a x := by
    apply Subtype.ext
    change (phi1 a * x.val) • t1 = a * (x.val • t1)
    rw [mul_smul_comm, mul_t1, smul_smul, mul_comm]

lemma s1ToT1_bijective : Function.Bijective (s1ToT1 (k := k)) := by
  constructor
  · intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only [s1ToT1, LinearMap.coe_mk, AddHom.coe_mk] at h
    have h0 : (x.val - y.val) • (t1 : Alg k) = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp h0 with hxy' | ht
    · cases x; cases y; exact congrArg S1.mk (sub_eq_zero.mp hxy')
    · exact absurd ht t1_ne_zero
  · rintro ⟨y, hy⟩
    rw [T1Sub, Submodule.mem_span_singleton] at hy
    obtain ⟨a, rfl⟩ := hy
    refine ⟨⟨phi1 a⟩, ?_⟩
    apply Subtype.ext
    change phi1 a • t1 = a * t1
    exact (mul_t1 a).symm

noncomputable def t1EquivS1 : T1Sub (k := k) ≃ₗ[Alg k] S1 k :=
  (LinearEquiv.ofBijective s1ToT1 s1ToT1_bijective).symm

noncomputable def s2ToT2 : S2 k →ₗ[Alg k] T2Sub (k := k) where
  toFun x :=
    ⟨x.val 0 • t20 + x.val 1 • t21,
     T2Sub.add_mem (Submodule.smul_of_tower_mem T2Sub (x.val 0) (Submodule.subset_span (by simp)))
       (Submodule.smul_of_tower_mem T2Sub (x.val 1) (Submodule.subset_span (by simp)))⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [S2_add_val, Pi.add_apply, add_smul, Submodule.coe_add]
    abel
  map_smul' a x := by
    apply Subtype.ext
    change (Matrix.mulVec (phi2 a) x.val 0) • t20 + (Matrix.mulVec (phi2 a) x.val 1) • t21 =
      a * (x.val 0 • t20 + x.val 1 • t21)
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_t20, mul_t21]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_add, add_smul, smul_smul]
    have h0 : x.val 0 * phi2 a 0 0 = phi2 a 0 0 * x.val 0 := mul_comm _ _
    have h1 : x.val 0 * phi2 a 1 0 = phi2 a 1 0 * x.val 0 := mul_comm _ _
    have h2 : x.val 1 * phi2 a 0 1 = phi2 a 0 1 * x.val 1 := mul_comm _ _
    have h3 : x.val 1 * phi2 a 1 1 = phi2 a 1 1 * x.val 1 := mul_comm _ _
    rw [h0, h1, h2, h3]
    abel

lemma s2ToT2_bijective : Function.Bijective (s2ToT2 (k := k)) := by
  have : IsSimpleModule (Alg k) (S2 k) := isSimpleModule_S2
  constructor
  · rw [← LinearMap.ker_eq_bot]
    rcases eq_bot_or_eq_top (LinearMap.ker (s2ToT2 (k := k))) with h | h
    · exact h
    · exfalso
      have hmem : (⟨![1, 0]⟩ : S2 k) ∈ LinearMap.ker (s2ToT2 (k := k)) := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      have hv := congrArg Subtype.val hmem
      simp [s2ToT2] at hv
      exact t20_ne_zero (k := k) hv
  · rintro ⟨y, hy⟩
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ⟨⟨![1, 0]⟩, by apply Subtype.ext; simp [s2ToT2]⟩
      · exact ⟨⟨![0, 1]⟩, by apply Subtype.ext; simp [s2ToT2]⟩
    | zero => exact ⟨0, map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨xu, hxu⟩ := hu
      obtain ⟨xv, hxv⟩ := hv
      exact ⟨xu + xv, by rw [map_add, hxu, hxv]; rfl⟩
    | smul a u _ hu =>
      obtain ⟨xu, hxu⟩ := hu
      exact ⟨a • xu, by rw [map_smul, hxu]; rfl⟩

noncomputable def t2EquivS2 : T2Sub (k := k) ≃ₗ[Alg k] S2 k :=
  (LinearEquiv.ofBijective s2ToT2 s2ToT2_bijective).symm

-- Prove socle(A) ∩ P1 ≤ T1 and socle(A) ∩ P2 ≤ T2
def s3FinList : List (Fin 24) := [0, 2, 6, 8, 12, 14]

lemma mem_V4_eq_of_ann {y : Alg k} (h0 : g0 * y = 0) (h1 : g1 * y = 0) (h2 : g2 * y = 0) :
    y = sigV4 * (s3FinList.map (fun j => y.coeff (permOfFin j) • MonoidAlgebra.single (permOfFin j) 1)).sum := by
  have hv : ∀ (v : Fin 24), (v = ⟨0, by decide⟩ ∨ v = ⟨7, by decide⟩ ∨
      v = ⟨16, by decide⟩ ∨ v = ⟨23, by decide⟩) →
      MonoidAlgebra.single (permOfFin v) (1 : k) * y = y := by
    intro v hv
    rcases hv with rfl | rfl | rfl | rfl
    · have h0' : permOfFin ⟨0, by decide⟩ = 1 := by decide
      rw [h0']; change 1 * y = y; rw [one_mul]
    · have hg : (g0 : Alg k) = 1 + MonoidAlgebra.single (permOfFin ⟨7, by decide⟩) 1 := by
        simpa [g0, lift_xor, lift_one, lift_bvSingle] using
          congrArg (lift (k := k)) (by decide : bvG0 = bvOne ^^^ bvSingle ⟨7, by decide⟩)
      rw [hg, add_mul, one_mul] at h0
      have := congrArg (fun z => z + y) h0
      simp only [zero_add, add_comm y _, add_assoc, add_self_eq_zero_A, add_zero] at this
      exact this
    · have hg : (g1 : Alg k) = 1 + MonoidAlgebra.single (permOfFin ⟨16, by decide⟩) 1 := by
        simpa [g1, lift_xor, lift_one, lift_bvSingle] using
          congrArg (lift (k := k)) (by decide : bvG1 = bvOne ^^^ bvSingle ⟨16, by decide⟩)
      rw [hg, add_mul, one_mul] at h1
      have := congrArg (fun z => z + y) h1
      simp only [zero_add, add_comm y _, add_assoc, add_self_eq_zero_A, add_zero] at this
      exact this
    · have hg : (g2 : Alg k) = 1 + MonoidAlgebra.single (permOfFin ⟨23, by decide⟩) 1 := by
        simpa [g2, lift_xor, lift_one, lift_bvSingle] using
          congrArg (lift (k := k)) (by decide : bvG2 = bvOne ^^^ bvSingle ⟨23, by decide⟩)
      rw [hg, add_mul, one_mul] at h2
      have := congrArg (fun z => z + y) h2
      simp only [zero_add, add_comm y _, add_assoc, add_self_eq_zero_A, add_zero] at this
      exact this
  have hys : ∀ (i : Fin 24), y.coeff (permOfFin i) = y.coeff (permOfFin (s3Part i)) := by
    intro i
    have hdecomp : permOfFin i = permOfFin (s3Part i) ∨
        permOfFin i = permOfFin ⟨7, by decide⟩ * permOfFin (s3Part i) ∨
        permOfFin i = permOfFin ⟨16, by decide⟩ * permOfFin (s3Part i) ∨
        permOfFin i = permOfFin ⟨23, by decide⟩ * permOfFin (s3Part i) := by
      revert i; decide
    have hcoeff : ∀ (v : Fin 24) (g : G),
        (MonoidAlgebra.single (permOfFin v) (1 : k) * y).coeff (permOfFin v * g) = y.coeff g := by
      intro v g
      rw [MonoidAlgebra.coeff_single_mul_apply]
      simp
    rcases hdecomp with h | h | h | h
    · rw [h]
    · conv_lhs => rw [h, ← hv ⟨7, by decide⟩ (Or.inr (Or.inl rfl)), hcoeff]
    · conv_lhs => rw [h, ← hv ⟨16, by decide⟩ (Or.inr (Or.inr (Or.inl rfl))), hcoeff]
    · conv_lhs => rw [h, ← hv ⟨23, by decide⟩ (Or.inr (Or.inr (Or.inr rfl))), hcoeff]
  ext g
  rw [← permOfFin_finOfPerm g]
  have hrhs : ∀ (i : Fin 24),
      ((sigV4 : Alg k) * (s3FinList.map (fun j => y.coeff (permOfFin j) • MonoidAlgebra.single (permOfFin j) (1 : k))).sum).coeff
        (permOfFin i) = y.coeff (permOfFin (s3Part i)) := by
    intro i
    simp only [s3FinList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      mul_add, mul_smul_comm, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    simp only [sigV4, ← lift_bvSingle, ← lift_mul]
    have hlift : ∀ (v : BitVec 24), (lift (k := k) v).coeff (permOfFin i) = if v.getLsbD i.1 then 1 else 0 :=
      fun v => lift_apply v i
    rw [hlift, hlift, hlift, hlift, hlift, hlift]
    have h0' : (bvMul bvSigV4 (bvSingle (0 : Fin 24))).getLsbD i.1 = decide (s3Part i = 0) :=
      (by decide : ∀ j : Fin 24, (bvMul bvSigV4 (bvSingle (0 : Fin 24))).getLsbD j.1 = decide (s3Part j = 0)) i
    have h2' : (bvMul bvSigV4 (bvSingle (2 : Fin 24))).getLsbD i.1 = decide (s3Part i = 2) :=
      (by decide : ∀ j : Fin 24, (bvMul bvSigV4 (bvSingle (2 : Fin 24))).getLsbD j.1 = decide (s3Part j = 2)) i
    have h6' : (bvMul bvSigV4 (bvSingle (6 : Fin 24))).getLsbD i.1 = decide (s3Part i = 6) :=
      (by decide : ∀ j : Fin 24, (bvMul bvSigV4 (bvSingle (6 : Fin 24))).getLsbD j.1 = decide (s3Part j = 6)) i
    have h8' : (bvMul bvSigV4 (bvSingle (8 : Fin 24))).getLsbD i.1 = decide (s3Part i = 8) :=
      (by decide : ∀ j : Fin 24, (bvMul bvSigV4 (bvSingle (8 : Fin 24))).getLsbD j.1 = decide (s3Part j = 8)) i
    have h12' : (bvMul bvSigV4 (bvSingle (12 : Fin 24))).getLsbD i.1 = decide (s3Part i = 12) :=
      (by decide : ∀ j : Fin 24, (bvMul bvSigV4 (bvSingle (12 : Fin 24))).getLsbD j.1 = decide (s3Part j = 12)) i
    have h14' : (bvMul bvSigV4 (bvSingle (14 : Fin 24))).getLsbD i.1 = decide (s3Part i = 14) :=
      (by decide : ∀ j : Fin 24, (bvMul bvSigV4 (bvSingle (14 : Fin 24))).getLsbD j.1 = decide (s3Part j = 14)) i
    rw [h0', h2', h6', h8', h12', h14']
    have hcases : s3Part i = 0 ∨ s3Part i = 2 ∨ s3Part i = 6 ∨
        s3Part i = 8 ∨ s3Part i = 12 ∨ s3Part i = 14 :=
      (by decide : ∀ j : Fin 24, s3Part j = 0 ∨ s3Part j = 2 ∨ s3Part j = 6 ∨
        s3Part j = 8 ∨ s3Part j = 12 ∨ s3Part j = 14) i
    rcases hcases with h | h | h | h | h | h <;> rw [h] <;> simp
  rw [hrhs, hys]

set_option maxRecDepth 2000 in
lemma soc_P1_le_T1 {y : Alg k} (hy : y * e1 = y) (hJ : ∀ x ∈ J0, x * y = 0) :
    y ∈ T1Sub := by
  have hy_eq := mem_V4_eq_of_ann (hJ g0 g0_mem_J0) (hJ g1 g1_mem_J0) (hJ g2 g2_mem_J0)
  have hmul : y = sigV4 * ((s3FinList.map (fun j =>
      y.coeff (permOfFin j) • (MonoidAlgebra.single (permOfFin j) 1 * e1))).sum) := by
    conv_lhs => rw [← hy, hy_eq, mul_assoc]
    congr 1
    simp only [s3FinList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      add_mul, smul_mul_assoc]
  have h0 : MonoidAlgebra.single (permOfFin (0 : Fin 24)) (1 : k) * e1 = e1 := by
    simpa [e1, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (0 : Fin 24)) bvE1 = bvE1)
  have h2 : MonoidAlgebra.single (permOfFin (2 : Fin 24)) (1 : k) * e1 = e1 + s3 := by
    simpa [e1, s3, lift_bvSingle, lift_mul, lift_xor] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (2 : Fin 24)) bvE1 = bvE1 ^^^ bvS3)
  have h6 : MonoidAlgebra.single (permOfFin (6 : Fin 24)) (1 : k) * e1 = e1 + s3 := by
    simpa [e1, s3, lift_bvSingle, lift_mul, lift_xor] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (6 : Fin 24)) bvE1 = bvE1 ^^^ bvS3)
  have h8 : MonoidAlgebra.single (permOfFin (8 : Fin 24)) (1 : k) * e1 = e1 := by
    simpa [e1, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (8 : Fin 24)) bvE1 = bvE1)
  have h12 : MonoidAlgebra.single (permOfFin (12 : Fin 24)) (1 : k) * e1 = e1 := by
    simpa [e1, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (12 : Fin 24)) bvE1 = bvE1)
  have h14 : MonoidAlgebra.single (permOfFin (14 : Fin 24)) (1 : k) * e1 = e1 + s3 := by
    simpa [e1, s3, lift_bvSingle, lift_mul, lift_xor] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (14 : Fin 24)) bvE1 = bvE1 ^^^ bvS3)
  simp only [s3FinList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    h0, h2, h6, h8, h12, h14] at hmul
  set c1 : k := y.coeff (permOfFin 0) + y.coeff (permOfFin 2) +
    y.coeff (permOfFin 6) + y.coeff (permOfFin 8) +
    y.coeff (permOfFin 12) + y.coeff (permOfFin 14)
  set c2 : k := y.coeff (permOfFin 2) + y.coeff (permOfFin 6) +
    y.coeff (permOfFin 14)
  have hy_lin : y = c1 • (sigV4 * e1) + c2 • t1 := by
    conv_lhs => rw [hmul]
    have ht1 : (sigV4 : Alg k) * s3 = t1 := by
      simp [sigV4, s3, t1, bvT1, lift_mul]
    rw [← ht1]
    simp only [smul_add, add_smul, mul_add, mul_smul_comm, c1, c2]
    abel
  have hs3y : s3 * y = 0 := hJ s3 s3_mem_J0
  rw [hy_lin, mul_add, mul_smul_comm, mul_smul_comm] at hs3y
  have hs3_sig_e1 : (s3 : Alg k) * (sigV4 * e1) = t1 := by
    simpa [s3, sigV4, e1, t1, bvT1, lift_mul] using
      congrArg (lift (k := k)) (by decide : bvMul bvS3 (bvMul bvSigV4 bvE1) = bvT1)
  have hs3_t1 : (s3 : Alg k) * t1 = 0 := by
    simpa [s3, t1, bvT1, lift_mul, lift_zero] using
      congrArg (lift (k := k)) (by decide : bvMul bvS3 bvT1 = BitVec.ofNat 24 0)
  rw [hs3_sig_e1, hs3_t1, smul_zero, add_zero] at hs3y
  have hc1 : c1 = 0 := (smul_eq_zero.mp hs3y).resolve_right t1_ne_zero
  rw [hy_lin, hc1, zero_smul, zero_add]
  exact Submodule.smul_of_tower_mem T1Sub c2 (Submodule.subset_span rfl)

lemma soc_P2_le_T2 {y : Alg k} (hy : y * f1 = y) (hJ : ∀ x ∈ J0, x * y = 0) :
    y ∈ T2Sub := by
  have hy_eq := mem_V4_eq_of_ann (hJ g0 g0_mem_J0) (hJ g1 g1_mem_J0) (hJ g2 g2_mem_J0)
  have hmul : y = sigV4 * ((s3FinList.map (fun j =>
      y.coeff (permOfFin j) • (MonoidAlgebra.single (permOfFin j) 1 * f1))).sum) := by
    conv_lhs => rw [← hy, hy_eq, mul_assoc]
    congr 1
    simp only [s3FinList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      add_mul, smul_mul_assoc]
  have h0 : MonoidAlgebra.single (permOfFin (0 : Fin 24)) (1 : k) * f1 = f1 := by
    simpa [f1, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (0 : Fin 24)) bvF1 = bvF1)
  have h2 : MonoidAlgebra.single (permOfFin (2 : Fin 24)) (1 : k) * f1 = vA := by
    simpa [f1, vA, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (2 : Fin 24)) bvF1 = bvV)
  have h6 : MonoidAlgebra.single (permOfFin (6 : Fin 24)) (1 : k) * f1 = f1 + vA := by
    simpa [f1, vA, lift_bvSingle, lift_mul, lift_xor] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (6 : Fin 24)) bvF1 = bvF1 ^^^ bvV)
  have h8 : MonoidAlgebra.single (permOfFin (8 : Fin 24)) (1 : k) * f1 = vA := by
    simpa [f1, vA, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (8 : Fin 24)) bvF1 = bvV)
  have h12 : MonoidAlgebra.single (permOfFin (12 : Fin 24)) (1 : k) * f1 = f1 + vA := by
    simpa [f1, vA, lift_bvSingle, lift_mul, lift_xor] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (12 : Fin 24)) bvF1 = bvF1 ^^^ bvV)
  have h14 : MonoidAlgebra.single (permOfFin (14 : Fin 24)) (1 : k) * f1 = f1 := by
    simpa [f1, lift_bvSingle, lift_mul] using congrArg (lift (k := k)) (by decide : bvMul (bvSingle (14 : Fin 24)) bvF1 = bvF1)
  simp only [s3FinList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    h0, h2, h6, h8, h12, h14] at hmul
  set c0 : k := y.coeff (permOfFin 0) + y.coeff (permOfFin 6) +
    y.coeff (permOfFin 12) + y.coeff (permOfFin 14)
  set c1 : k := y.coeff (permOfFin 2) + y.coeff (permOfFin 6) +
    y.coeff (permOfFin 8) + y.coeff (permOfFin 12)
  have hy_lin : y = c0 • t20 + c1 • t21 := by
    conv_lhs => rw [hmul]
    have ht20 : (sigV4 : Alg k) * f1 = t20 := by simp [sigV4, f1, t20, bvT20, lift_mul]
    have ht21 : (sigV4 : Alg k) * vA = t21 := by simp [sigV4, vA, t21, bvT21, lift_mul]
    simp only [smul_add, add_smul, mul_add, mul_smul_comm, ht20, ht21, c0, c1]
    abel
  rw [hy_lin]
  exact T2Sub.add_mem
    (Submodule.smul_of_tower_mem T2Sub c0 (Submodule.subset_span (by simp)))
    (Submodule.smul_of_tower_mem T2Sub c1 (Submodule.subset_span (by simp)))

-- Section 8: Loewy layer surjections, dimension squeeze, and isomorphisms

lemma jacobson_pow_mul_right (r : ℕ) {x : Alg k} (hx : x ∈ Ring.jacobson (Alg k) ^ r) (a : Alg k) :
    x * a ∈ Ring.jacobson (Alg k) ^ r := by
  have _ := CharP.cast_eq_zero k 2
  induction r generalizing x with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ r ih =>
    rw [Submodule.pow_succ] at hx ⊢
    have hle : Ring.jacobson (Alg k) ^ r * Ring.jacobson (Alg k) ≤
        Submodule.comap (LinearMap.mulRight (Alg k) a)
          (Ring.jacobson (Alg k) ^ r * Ring.jacobson (Alg k)) := by
      refine Submodule.mul_le.mpr fun u hu v hv => ?_
      change (u * v) * a ∈ Ring.jacobson (Alg k) ^ r * Ring.jacobson (Alg k)
      rw [mul_assoc]
      exact Submodule.mul_mem_mul hu (Ideal.IsTwoSided.mul_mem_of_left a hv)
    exact hle hx

lemma jacobson_pow_mul_one (r : ℕ) :
    Ring.jacobson (Alg k) ^ r * (1 : Ideal (Alg k)) = Ring.jacobson (Alg k) ^ r := by
  refine le_antisymm ?_ ?_
  · refine Submodule.mul_le.mpr fun a ha b _ => jacobson_pow_mul_right r ha b
  · intro a ha
    have h1 : (1 : Alg k) ∈ (1 : Ideal (Alg k)) := by rw [Ideal.one_eq_top]; exact Submodule.mem_top
    simpa only [mul_one] using Submodule.mul_mem_mul ha h1

lemma jacobson_pow_succ' (r : ℕ) :
    Ring.jacobson (Alg k) ^ (r + 1) = Ring.jacobson (Alg k) * Ring.jacobson (Alg k) ^ r := by
  induction r with
  | zero =>
    rw [Submodule.pow_zero, Submodule.pow_one]
    have h := jacobson_pow_mul_one (k := k) 1
    rw [Submodule.pow_one] at h
    exact h.symm
  | succ r ih =>
    calc Ring.jacobson (Alg k) ^ (r + 1 + 1)
        = Ring.jacobson (Alg k) ^ (r + 1) * Ring.jacobson (Alg k) := Submodule.pow_succ _
      _ = (Ring.jacobson (Alg k) * Ring.jacobson (Alg k) ^ r) * Ring.jacobson (Alg k) := by rw [ih]
      _ = Ring.jacobson (Alg k) * (Ring.jacobson (Alg k) ^ r * Ring.jacobson (Alg k)) := mul_assoc _ _ _
      _ = Ring.jacobson (Alg k) * Ring.jacobson (Alg k) ^ (r + 1) := by rw [← Submodule.pow_succ]

lemma jacobson_pow_add (m n : ℕ) :
    Ring.jacobson (Alg k) ^ (m + n) = Ring.jacobson (Alg k) ^ m * Ring.jacobson (Alg k) ^ n := by
  induction n with
  | zero =>
    rw [Nat.add_zero, Submodule.pow_zero, jacobson_pow_mul_one]
  | succ n ih =>
    rw [← Nat.add_assoc, Submodule.pow_succ, ih, mul_assoc, ← Submodule.pow_succ]

lemma J_pow_smul_P_iff (e : Alg k) (he : e * e = e) (r : ℕ)
    (P : Submodule (Alg k) (Alg k)) (hP : ∀ x : Alg k, x ∈ P ↔ x * e = x)
    (x : P) :
    x ∈ (Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P) ↔
      x.1 ∈ Ring.jacobson (Alg k) ^ r := by
  constructor
  · intro hx
    have hle : (Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P) ≤
        Submodule.comap P.subtype (Ring.jacobson (Alg k) ^ r) := by
      refine Submodule.smul_le.mpr fun a ha p _ => ?_
      change a * p.1 ∈ Ring.jacobson (Alg k) ^ r
      exact jacobson_pow_mul_right r ha p.1
    exact hle hx
  · intro hx
    have hxe : x = x.1 • (⟨e, (hP e).mpr he⟩ : P) := by
      apply Subtype.ext
      exact ((hP x.1).mp x.2).symm
    rw [hxe]
    exact Submodule.smul_mem_smul hx Submodule.mem_top

lemma surj_of_nonzero_to_simple {R : Type*} [Ring R] {M N : Type*}
    [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
    (hN : IsSimpleModule R N) (f : M →ₗ[R] N) (hf : ∃ x : M, f x ≠ 0) :
    Function.Surjective f := by
  have : IsSimpleModule R N := hN
  rw [← LinearMap.range_eq_top]
  rcases eq_bot_or_eq_top (LinearMap.range f) with h | h
  · exfalso
    obtain ⟨x, hx⟩ := hf
    have hmem : f x ∈ LinearMap.range f := ⟨x, rfl⟩
    rw [h] at hmem
    exact hx hmem
  · exact h

lemma surj_prod_S1_S2 {M : Type*} [AddCommMonoid M] [Module (Alg k) M]
    (f1 : M →ₗ[Alg k] S1 k) (f2 : M →ₗ[Alg k] S2 k)
    (hf1 : Function.Surjective f1) (hf2 : Function.Surjective f2) :
    Function.Surjective (f1.prod f2) := by
  have : IsSimpleModule (Alg k) (S1 k) := isSimpleModule_S1
  have : IsSimpleModule (Alg k) (S2 k) := isSimpleModule_S2
  rw [← LinearMap.range_eq_top]
  set R := LinearMap.range (f1.prod f2)
  have h1 : ∀ y : S1 k, ∃ z : S2 k, (y, z) ∈ R := fun y => by
    obtain ⟨m, rfl⟩ := hf1 y; exact ⟨f2 m, m, rfl⟩
  have h2 : ∀ z : S2 k, ∃ y : S1 k, (y, z) ∈ R := fun z => by
    obtain ⟨m, rfl⟩ := hf2 z; exact ⟨f1 m, m, rfl⟩
  let K2 : Submodule (Alg k) (S2 k) :=
    R.comap (LinearMap.inr (Alg k) (S1 k) (S2 k))
  rcases eq_bot_or_eq_top K2 with hK2 | hK2
  · exfalso
    -- K2 = ⊥ means R is the graph of an A-linear surjection S1 → S2, impossible by finrank
    have huniq : ∀ y : S1 k, ∃! z : S2 k, (y, z) ∈ R := fun y => by
      obtain ⟨z, hz⟩ := h1 y
      refine ⟨z, hz, fun z' hz' => ?_⟩
      have hdiff : ((0 : S1 k), z' - z) ∈ R := by
        have := R.sub_mem hz' hz
        simpa using this
      have hmem : z' - z ∈ K2 := hdiff
      rw [hK2] at hmem
      exact sub_eq_zero.mp hmem
    let g : S1 k →ₗ[Alg k] S2 k :=
      { toFun := fun y => Classical.choose (h1 y)
        map_add' := fun y1 y2 => by
          have ha := Classical.choose_spec (h1 y1)
          have hb := Classical.choose_spec (h1 y2)
          have hab := Classical.choose_spec (h1 (y1 + y2))
          exact (huniq (y1 + y2)).unique hab (R.add_mem ha hb)
        map_smul' := fun a y => by
          have ha := Classical.choose_spec (h1 y)
          have hsm := Classical.choose_spec (h1 (a • y))
          exact (huniq (a • y)).unique hsm (R.smul_mem a ha) }
    have hg_surj : Function.Surjective g := fun z => by
      obtain ⟨y, hy⟩ := h2 z
      exact ⟨y, (huniq y).unique (Classical.choose_spec (h1 y)) hy⟩
    have : Module.Finite k (S1 k) := s1EquivK.symm.finiteDimensional
    have hle : Module.finrank k (S2 k) ≤ Module.finrank k (S1 k) :=
      LinearMap.finrank_le_finrank_of_surjective (f := g.restrictScalars k) hg_surj
    rw [finrank_S1, finrank_S2] at hle
    omega
  · rw [eq_top_iff]
    rintro ⟨y, z⟩ _
    obtain ⟨z', hz'⟩ := h1 y
    have hdiff : ((0 : S1 k), z - z') ∈ R := by
      have : z - z' ∈ K2 := hK2 ▸ Submodule.mem_top
      exact this
    have hsum := R.add_mem hz' hdiff
    simpa using hsum

lemma descend_to_loewyLayer {P M : Type*} [AddCommGroup P] [Module (Alg k) P]
    [AddCommGroup M] [Module (Alg k) M]
    (hJ : ∀ a ∈ Ring.jacobson (Alg k), ∀ m : M, a • m = 0)
    (r : ℕ)
    (f : ↥((Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)) →ₗ[Alg k] M)
    (hf : Function.Surjective f) :
    ∃ g : loewyLayer (Alg k) P r →ₗ[Alg k] M, Function.Surjective g := by
  have hle : ((Ring.jacobson (Alg k) ^ (r + 1)) • (⊤ : Submodule (Alg k) P)).comap
      ((Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)).subtype ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker]
    rw [Submodule.mem_comap] at hx
    have hpow : Ring.jacobson (Alg k) ^ (r + 1) =
        Ring.jacobson (Alg k) * Ring.jacobson (Alg k) ^ r := jacobson_pow_succ' r
    rw [hpow, Submodule.mul_smul] at hx
    have hle2 : (Ring.jacobson (Alg k)) •
        ((Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)) ≤
        Submodule.map ((Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)).subtype
          (LinearMap.ker f) := by
      refine Submodule.smul_le.mpr fun a ha q hq => ?_
      refine ⟨a • ⟨q, hq⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul]
      exact hJ a ha (f ⟨q, hq⟩)
    obtain ⟨y, hyker, hyx⟩ := hle2 hx
    have hyeq : y = x := Subtype.ext hyx
    rw [← hyeq]
    exact hyker
  refine ⟨Submodule.liftQ _ f hle, ?_⟩
  intro m
  obtain ⟨x, rfl⟩ := hf m
  exact ⟨Submodule.Quotient.mk x, rfl⟩

lemma jacobson_ann_S1 (a : Alg k) (ha : a ∈ Ring.jacobson (Alg k)) (m : S1 k) : a • m = 0 := by
  have : IsSimpleModule (Alg k) (S1 k) := isSimpleModule_S1
  exact Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator (Alg k) (S1 k) ha) m

lemma jacobson_ann_S2 (a : Alg k) (ha : a ∈ Ring.jacobson (Alg k)) (m : S2 k) : a • m = 0 := by
  have : IsSimpleModule (Alg k) (S2 k) := isSimpleModule_S2
  exact Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator (Alg k) (S2 k) ha) m

lemma jacobson_ann_S1xS2 (a : Alg k) (ha : a ∈ Ring.jacobson (Alg k)) (m : S1 k × S2 k) :
    a • m = 0 :=
  Prod.ext (jacobson_ann_S1 a ha m.1) (jacobson_ann_S2 a ha m.2)

-- Right-multiplication map from J^r P to S1 (or S2) via w ∈ J^(3-r) e_j
lemma mul_right_mem_T1 {r : ℕ} {x w : Alg k}
    (hx : x ∈ Ring.jacobson (Alg k) ^ r)
    (hw : w ∈ Ring.jacobson (Alg k) ^ (3 - r))
    (hr : r ≤ 3) (hwe : w * e1 = w) : x * w ∈ T1Sub := by
  have hxw : x * w ∈ Ring.jacobson (Alg k) ^ 3 := by
    have hadd : r + (3 - r) = 3 := Nat.add_sub_cancel' hr
    rw [← hadd, jacobson_pow_add]
    exact Submodule.mul_mem_mul hx hw
  refine soc_P1_le_T1 (by rw [mul_assoc, hwe]) fun a ha => ?_
  rw [← jacobson_eq_J0] at ha
  have h4 : a * (x * w) ∈ Ring.jacobson (Alg k) ^ 4 := by
    rw [jacobson_pow_succ' 3]
    exact Submodule.mul_mem_mul ha hxw
  rw [jacobson_pow_four_eq_bot] at h4
  exact h4

lemma mul_right_mem_T2 {r : ℕ} {x w : Alg k}
    (hx : x ∈ Ring.jacobson (Alg k) ^ r)
    (hw : w ∈ Ring.jacobson (Alg k) ^ (3 - r))
    (hr : r ≤ 3) (hwf : w * f1 = w) : x * w ∈ T2Sub := by
  have hxw : x * w ∈ Ring.jacobson (Alg k) ^ 3 := by
    have hadd : r + (3 - r) = 3 := Nat.add_sub_cancel' hr
    rw [← hadd, jacobson_pow_add]
    exact Submodule.mul_mem_mul hx hw
  refine soc_P2_le_T2 (by rw [mul_assoc, hwf]) fun a ha => ?_
  rw [← jacobson_eq_J0] at ha
  have h4 : a * (x * w) ∈ Ring.jacobson (Alg k) ^ 4 := by
    rw [jacobson_pow_succ' 3]
    exact Submodule.mul_mem_mul ha hxw
  rw [jacobson_pow_four_eq_bot] at h4
  exact h4

noncomputable def mkSurjToS1 (e : Alg k) (he : e * e = e)
    (P : Submodule (Alg k) (Alg k)) (hP : ∀ x : Alg k, x ∈ P ↔ x * e = x)
    (r : ℕ) (hr : r ≤ 3)
    (w : Alg k) (hw : w ∈ Ring.jacobson (Alg k) ^ (3 - r)) (hwe : w * e1 = w)
    (x0 : Alg k) (hx0P : x0 ∈ P) (hx0J : x0 ∈ Ring.jacobson (Alg k) ^ r)
    (hne : x0 * w ≠ 0) :
    { f : ↥((Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)) →ₗ[Alg k] S1 k //
      Function.Surjective f } := by
  let f : ↥((Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)) →ₗ[Alg k] S1 k :=
    { toFun := fun x =>
        t1EquivS1 ⟨x.1.1 * w, mul_right_mem_T1
          ((J_pow_smul_P_iff e he r P hP x.1).mp x.2) hw hr hwe⟩
      map_add' := fun x y => by
        rw [← map_add]; congr 1; apply Subtype.ext; exact add_mul _ _ _
      map_smul' := fun a x => by
        rw [← map_smul]; congr 1; apply Subtype.ext; exact mul_assoc _ _ _ }
  refine ⟨f, surj_of_nonzero_to_simple isSimpleModule_S1 f ?_⟩
  refine ⟨⟨⟨x0, hx0P⟩, (J_pow_smul_P_iff e he r P hP ⟨x0, hx0P⟩).mpr hx0J⟩, ?_⟩
  intro h0
  have h1 := congrArg t1EquivS1.symm h0
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply, map_zero] at h1
  exact hne (congrArg Subtype.val h1)

noncomputable def mkSurjToS2 (e : Alg k) (he : e * e = e)
    (P : Submodule (Alg k) (Alg k)) (hP : ∀ x : Alg k, x ∈ P ↔ x * e = x)
    (r : ℕ) (hr : r ≤ 3)
    (w : Alg k) (hw : w ∈ Ring.jacobson (Alg k) ^ (3 - r)) (hwf : w * f1 = w)
    (x0 : Alg k) (hx0P : x0 ∈ P) (hx0J : x0 ∈ Ring.jacobson (Alg k) ^ r)
    (hne : x0 * w ≠ 0) :
    { f : ↥((Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)) →ₗ[Alg k] S2 k //
      Function.Surjective f } := by
  let f : ↥((Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)) →ₗ[Alg k] S2 k :=
    { toFun := fun x =>
        t2EquivS2 ⟨x.1.1 * w, mul_right_mem_T2
          ((J_pow_smul_P_iff e he r P hP x.1).mp x.2) hw hr hwf⟩
      map_add' := fun x y => by
        rw [← map_add]; congr 1; apply Subtype.ext; exact add_mul _ _ _
      map_smul' := fun a x => by
        rw [← map_smul]; congr 1; apply Subtype.ext; exact mul_assoc _ _ _ }
  refine ⟨f, surj_of_nonzero_to_simple isSimpleModule_S2 f ?_⟩
  refine ⟨⟨⟨x0, hx0P⟩, (J_pow_smul_P_iff e he r P hP ⟨x0, hx0P⟩).mpr hx0J⟩, ?_⟩
  intro h0
  have h1 := congrArg t2EquivS2.symm h0
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply, map_zero] at h1
  exact hne (congrArg Subtype.val h1)

-- Special map for P2 layer 1 -> S2 using w212 = f1 * g0 * f1
lemma J_P2_mul_w212_mem_T2 {x : Alg k} (hxJ : x ∈ Ring.jacobson (Alg k)) (hxP : x * f1 = x) :
    x * w212 ∈ T2Sub := by
  rw [jacobson_eq_J0] at hxJ
  have hw_f1 : (f1 : Alg k) * w212 = w212 := by
    simpa [f1, w212, bvW212, lift_mul] using
      congrArg (lift (k := k)) (by decide : bvMul bvF1 bvW212 = bvW212)
  rw [← hxP, mul_assoc, hw_f1]
  clear hxP
  induction hxJ using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | rfl | rfl | rfl
    · have h : (g0 : Alg k) * w212 = t20 + t21 := by
        simpa [g0, w212, bvW212, t20, t21, lift_mul, lift_xor] using
          congrArg (lift (k := k)) (by decide : bvMul bvG0 bvW212 = bvT20 ^^^ bvT21)
      rw [h]; exact T2Sub.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · have h : (g1 : Alg k) * w212 = t20 := by
        simpa [g1, w212, bvW212, t20, lift_mul] using
          congrArg (lift (k := k)) (by decide : bvMul bvG1 bvW212 = bvT20)
      rw [h]; exact Submodule.subset_span (by simp)
    · have h : (g2 : Alg k) * w212 = t21 := by
        simpa [g2, w212, bvW212, t21, lift_mul] using
          congrArg (lift (k := k)) (by decide : bvMul bvG2 bvW212 = bvT21)
      rw [h]; exact Submodule.subset_span (by simp)
    · have h : (s3 : Alg k) * w212 = 0 := by
        simpa [s3, w212, bvW212, lift_mul, lift_zero] using
          congrArg (lift (k := k)) (by decide : bvMul bvS3 bvW212 = BitVec.ofNat 24 0)
      rw [h]; exact zero_mem T2Sub
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact T2Sub.add_mem hu hv
  | smul r u _ hu => rw [smul_mul_assoc]; exact T2Sub.smul_mem r hu

-- Construct all 8 Loewy layer surjections!

lemma loewy_P1_0_surj : ∃ f : loewyLayer (Alg k) (P1 k) 0 →ₗ[Alg k] S1 k, Function.Surjective f := by
  let f0 : ↥((Ring.jacobson (Alg k) ^ 0) • (⊤ : Submodule (Alg k) (P1 k))) →ₗ[Alg k] S1 k :=
    { toFun := fun x => ⟨phi1 x.1.1⟩
      map_add' := fun x y => by
        cases x; cases y
        exact congrArg S1.mk (by simp only [Submodule.coe_add, map_add]; exact (S1_add_val (k := k) _ _).symm)
      map_smul' := fun a x => by
        cases x
        exact congrArg S1.mk (by simp only [SetLike.val_smul, smul_eq_mul, map_mul]; rfl) }
  refine descend_to_loewyLayer jacobson_ann_S1 0 f0 (surj_of_nonzero_to_simple isSimpleModule_S1 f0 ?_)
  refine ⟨⟨⟨e1, e1_mem_P1Sub⟩, ?_⟩, ?_⟩
  · rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
  · intro h0
    have h1 := congrArg S1.val h0
    simp only [f0, LinearMap.coe_mk, AddHom.coe_mk, phi1_e1, S1_zero_val] at h1
    exact one_ne_zero h1

lemma loewy_P1_1_surj :
    ∃ f : loewyLayer (Alg k) (P1 k) 1 →ₗ[Alg k] S1 k × S2 k, Function.Surjective f := by
  have h1 := mkSurjToS1 (k := k) e1 e1_mul_e1 P1Sub (fun _ => mem_P1Sub_iff) 1 (by omega)
    (g0 * g1 * e1)
    (jacobson_pow_mul_right 2
      (by rw [jacobson_eq_J0, show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
          exact Submodule.mul_mem_mul g0_mem_J0 g1_mem_J0) e1)
    (by rw [mul_assoc, e1_mul_e1])
    (s3 * e1)
    (mem_P1Sub_iff.mpr (by rw [mul_assoc, e1_mul_e1]))
    (jacobson_pow_mul_right 1 (by rw [jacobson_eq_J0, Submodule.pow_one]; exact s3_mem_J0) e1)
    (by
      have h : bvMul (bvMul bvS3 bvE1) (bvMul (bvMul bvG0 bvG1) bvE1) ≠ BitVec.ofNat 24 0 := by decide
      simpa [s3, e1, g0, g1, lift_mul, lift_zero] using (lift_injective (k := k)).ne h)
  have h2 := mkSurjToS2 (k := k) e1 e1_mul_e1 P1Sub (fun _ => mem_P1Sub_iff) 1 (by omega)
    (s3 * g0 * f1)
    (jacobson_pow_mul_right 2
      (by rw [jacobson_eq_J0, show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
          exact Submodule.mul_mem_mul s3_mem_J0 g0_mem_J0) f1)
    (by rw [mul_assoc, f1_mul_f1])
    (g0 * e1)
    (mem_P1Sub_iff.mpr (by rw [mul_assoc, e1_mul_e1]))
    (jacobson_pow_mul_right 1 (by rw [jacobson_eq_J0, Submodule.pow_one]; exact g0_mem_J0) e1)
    (by
      have h : bvMul (bvMul bvG0 bvE1) (bvMul (bvMul bvS3 bvG0) bvF1) ≠ BitVec.ofNat 24 0 := by decide
      simpa [s3, e1, f1, g0, lift_mul, lift_zero] using (lift_injective (k := k)).ne h)
  exact descend_to_loewyLayer jacobson_ann_S1xS2 1 (h1.1.prod h2.1)
    (surj_prod_S1_S2 h1.1 h2.1 h1.2 h2.2)

set_option maxRecDepth 2000 in
lemma loewy_P1_2_surj :
    ∃ f : loewyLayer (Alg k) (P1 k) 2 →ₗ[Alg k] S1 k × S2 k, Function.Surjective f := by
  have h1 := mkSurjToS1 (k := k) e1 e1_mul_e1 P1Sub (fun _ => mem_P1Sub_iff) 2 (by omega)
    (s3 * e1)
    (jacobson_pow_mul_right 1 (by rw [jacobson_eq_J0, Submodule.pow_one]; exact s3_mem_J0) e1)
    (by rw [mul_assoc, e1_mul_e1])
    (g0 * g1 * e1)
    (mem_P1Sub_iff.mpr (by rw [mul_assoc, e1_mul_e1]))
    (jacobson_pow_mul_right 2
      (by rw [jacobson_eq_J0, show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
          exact Submodule.mul_mem_mul g0_mem_J0 g1_mem_J0) e1)
    (by
      have h : bvMul (bvMul (bvMul bvG0 bvG1) bvE1) (bvMul bvS3 bvE1) ≠ BitVec.ofNat 24 0 := by decide
      simpa [s3, e1, g0, g1, lift_mul, lift_zero] using (lift_injective (k := k)).ne h)
  have h2 := mkSurjToS2 (k := k) e1 e1_mul_e1 P1Sub (fun _ => mem_P1Sub_iff) 2 (by omega)
    (g0 * f1)
    (jacobson_pow_mul_right 1 (by rw [jacobson_eq_J0, Submodule.pow_one]; exact g0_mem_J0) f1)
    (by rw [mul_assoc, f1_mul_f1])
    (g0 * s3 * e1)
    (mem_P1Sub_iff.mpr (by rw [mul_assoc, e1_mul_e1]))
    (jacobson_pow_mul_right 2
      (by rw [jacobson_eq_J0, show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
          exact Submodule.mul_mem_mul g0_mem_J0 s3_mem_J0) e1)
    (by
      have h : bvMul (bvMul (bvMul bvG0 bvS3) bvE1) (bvMul bvG0 bvF1) ≠ BitVec.ofNat 24 0 := by decide
      simpa [s3, e1, f1, g0, lift_mul, lift_zero] using (lift_injective (k := k)).ne h)
  exact descend_to_loewyLayer jacobson_ann_S1xS2 2 (h1.1.prod h2.1)
    (surj_prod_S1_S2 h1.1 h2.1 h1.2 h2.2)

lemma loewy_P1_3_surj :
    ∃ f : loewyLayer (Alg k) (P1 k) 3 →ₗ[Alg k] S1 k, Function.Surjective f := by
  have h1 := mkSurjToS1 (k := k) e1 e1_mul_e1 P1Sub (fun _ => mem_P1Sub_iff) 3 (by omega)
    e1
    (by rw [show 3 - 3 = 0 from rfl, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    e1_mul_e1
    (t1 * e1)
    (mem_P1Sub_iff.mpr (by rw [mul_assoc, e1_mul_e1]))
    (jacobson_pow_mul_right 3 (by rw [jacobson_eq_J0]; exact t1_mem_J0_pow_three) e1)
    (by
      have h : bvMul (bvMul bvT1 bvE1) bvE1 ≠ BitVec.ofNat 24 0 := by decide
      simpa [t1, e1, lift_mul, lift_zero] using (lift_injective (k := k)).ne h)
  exact descend_to_loewyLayer jacobson_ann_S1 3 h1.1 h1.2

lemma loewy_P2_0_surj : ∃ f : loewyLayer (Alg k) (P2 k) 0 →ₗ[Alg k] S2 k, Function.Surjective f := by
  let f0 : ↥((Ring.jacobson (Alg k) ^ 0) • (⊤ : Submodule (Alg k) (P2 k))) →ₗ[Alg k] S2 k :=
    { toFun := fun x => ⟨Matrix.mulVec (phi2 x.1.1) ![1, 0]⟩
      map_add' := fun x y => by
        cases x; cases y
        exact congrArg S2.mk (by simp only [Submodule.coe_add, map_add, Matrix.add_mulVec]; exact (S2_add_val (k := k) ⟨_⟩ ⟨_⟩).symm)
      map_smul' := fun a x => by
        cases x
        exact congrArg S2.mk (by simp only [SetLike.val_smul, smul_eq_mul, map_mul, Matrix.mulVec_mulVec]; rfl) }
  refine descend_to_loewyLayer jacobson_ann_S2 0 f0 (surj_of_nonzero_to_simple isSimpleModule_S2 f0 ?_)
  refine ⟨⟨⟨f1, f1_mem_P2Sub⟩, ?_⟩, ?_⟩
  · rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
  · intro h0
    have h1 := congrFun (congrArg S2.val h0) 0
    simp [f0, phi2_f1] at h1

set_option maxRecDepth 2000 in
lemma loewy_P2_1_surj :
    ∃ f : loewyLayer (Alg k) (P2 k) 1 →ₗ[Alg k] S1 k × S2 k, Function.Surjective f := by
  have h1 := mkSurjToS1 (k := k) f1 f1_mul_f1 P2Sub (fun _ => mem_P2Sub_iff) 1 (by omega)
    (g1 * s3 * e1)
    (jacobson_pow_mul_right 2
      (by rw [jacobson_eq_J0, show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
          exact Submodule.mul_mem_mul g1_mem_J0 s3_mem_J0) e1)
    (by rw [mul_assoc, e1_mul_e1])
    (g0 * f1)
    (mem_P2Sub_iff.mpr (by rw [mul_assoc, f1_mul_f1]))
    (jacobson_pow_mul_right 1 (by rw [jacobson_eq_J0, Submodule.pow_one]; exact g0_mem_J0) f1)
    (by
      have h : bvMul (bvMul bvG0 bvF1) (bvMul (bvMul bvG1 bvS3) bvE1) ≠ BitVec.ofNat 24 0 := by decide
      simpa [s3, e1, f1, g0, g1, lift_mul, lift_zero] using (lift_injective (k := k)).ne h)
  let f2map : ↥((Ring.jacobson (Alg k) ^ 1) • (⊤ : Submodule (Alg k) (P2 k))) →ₗ[Alg k] S2 k :=
    { toFun := fun x =>
        t2EquivS2 ⟨x.1.1 * w212, J_P2_mul_w212_mem_T2
          (by simpa [Submodule.pow_one] using (J_pow_smul_P_iff f1 f1_mul_f1 1 P2Sub (fun _ => mem_P2Sub_iff) x.1).mp x.2)
          (mem_P2Sub_iff.mp x.1.2)⟩
      map_add' := fun x y => by rw [← map_add]; congr 1; apply Subtype.ext; exact add_mul _ _ _
      map_smul' := fun a x => by rw [← map_smul]; congr 1; apply Subtype.ext; exact mul_assoc _ _ _ }
  have h2surj : Function.Surjective f2map := by
    refine surj_of_nonzero_to_simple isSimpleModule_S2 f2map ?_
    refine ⟨⟨⟨g0 * f1, mem_P2Sub_iff.mpr (by rw [mul_assoc, f1_mul_f1])⟩,
      (J_pow_smul_P_iff f1 f1_mul_f1 1 P2Sub (fun _ => mem_P2Sub_iff) _).mpr
        (jacobson_pow_mul_right 1 (by rw [jacobson_eq_J0, Submodule.pow_one]; exact g0_mem_J0) f1)⟩, ?_⟩
    intro h0
    have h1' := congrArg t2EquivS2.symm h0
    simp only [f2map, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply, map_zero] at h1'
    have hne : (g0 : Alg k) * f1 * w212 ≠ 0 := by
      have h : bvMul (bvMul bvG0 bvF1) bvW212 ≠ BitVec.ofNat 24 0 := by decide
      simpa [g0, f1, w212, lift_mul, lift_zero] using (lift_injective (k := k)).ne h
    exact hne (congrArg Subtype.val h1')
  exact descend_to_loewyLayer jacobson_ann_S1xS2 1 (h1.1.prod f2map)
    (surj_prod_S1_S2 h1.1 f2map h1.2 h2surj)

set_option maxRecDepth 2000 in
lemma loewy_P2_2_surj :
    ∃ f : loewyLayer (Alg k) (P2 k) 2 →ₗ[Alg k] S1 k, Function.Surjective f := by
  have h1 := mkSurjToS1 (k := k) f1 f1_mul_f1 P2Sub (fun _ => mem_P2Sub_iff) 2 (by omega)
    (g1 * e1)
    (jacobson_pow_mul_right 1 (by rw [jacobson_eq_J0, Submodule.pow_one]; exact g1_mem_J0) e1)
    (by rw [mul_assoc, e1_mul_e1])
    (s3 * g0 * f1)
    (mem_P2Sub_iff.mpr (by rw [mul_assoc, f1_mul_f1]))
    (jacobson_pow_mul_right 2
      (by rw [jacobson_eq_J0, show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
          exact Submodule.mul_mem_mul s3_mem_J0 g0_mem_J0) f1)
    (by
      have h : bvMul (bvMul (bvMul bvS3 bvG0) bvF1) (bvMul bvG1 bvE1) ≠ BitVec.ofNat 24 0 := by decide
      simpa [s3, e1, f1, g0, g1, lift_mul, lift_zero] using (lift_injective (k := k)).ne h)
  exact descend_to_loewyLayer jacobson_ann_S1 2 h1.1 h1.2

set_option maxRecDepth 2000 in
lemma loewy_P2_3_surj :
    ∃ f : loewyLayer (Alg k) (P2 k) 3 →ₗ[Alg k] S2 k, Function.Surjective f := by
  have h1 := mkSurjToS2 (k := k) f1 f1_mul_f1 P2Sub (fun _ => mem_P2Sub_iff) 3 (by omega)
    f1
    (by rw [show 3 - 3 = 0 from rfl, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    f1_mul_f1
    (g0 * s3 * g0 * f1)
    (mem_P2Sub_iff.mpr (by rw [mul_assoc, f1_mul_f1]))
    (jacobson_pow_mul_right 3
      (by rw [jacobson_eq_J0, show (3 : ℕ) = 2 + 1 from rfl, Submodule.pow_succ,
            show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
          exact Submodule.mul_mem_mul (Submodule.mul_mem_mul g0_mem_J0 s3_mem_J0) g0_mem_J0) f1)
    (by
      have h : bvMul (bvMul (bvMul (bvMul bvG0 bvS3) bvG0) bvF1) bvF1 ≠ BitVec.ofNat 24 0 := by decide
      simpa [g0, s3, f1, lift_mul, lift_zero] using (lift_injective (k := k)).ne h)
  exact descend_to_loewyLayer jacobson_ann_S2 3 h1.1 h1.2

-- Telescoping finrank for Loewy layers

lemma finrank_loewyLayer_add {P : Type*} [AddCommGroup P] [Module (Alg k) P]
    [Module k P] [IsScalarTower k (Alg k) P] [FiniteDimensional k P] (r : ℕ) :
    Module.finrank k (loewyLayer (Alg k) P r) +
      Module.finrank k ↥((Ring.jacobson (Alg k) ^ (r + 1)) • (⊤ : Submodule (Alg k) P)) =
    Module.finrank k ↥((Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)) := by
  have _ := CharP.cast_eq_zero k 2
  let N1 : Submodule (Alg k) P := (Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)
  let N2 : Submodule (Alg k) P := (Ring.jacobson (Alg k) ^ (r + 1)) • (⊤ : Submodule (Alg k) P)
  have hle : N2 ≤ N1 := by
    change (Ring.jacobson (Alg k) ^ (r + 1)) • (⊤ : Submodule (Alg k) P) ≤
      (Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)
    rw [Submodule.pow_succ, Submodule.mul_smul]
    exact Submodule.smul_mono le_rfl le_top
  have : FiniteDimensional k N1 :=
    FiniteDimensional.of_injective (N1.subtype.restrictScalars k) Subtype.val_injective
  let K : Submodule k N1 := (N2.comap N1.subtype).restrictScalars k
  have hq : Module.finrank k (loewyLayer (Alg k) P r) = Module.finrank k (N1 ⧸ K) := rfl
  have hadd := Submodule.finrank_quotient_add_finrank K
  have hK : Module.finrank k K = Module.finrank k N2 := by
    let e : K ≃ₗ[k] N2 :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  rw [hq, ← hK]
  exact hadd

lemma finrank_loewy_sum {P : Type*} [AddCommGroup P] [Module (Alg k) P]
    [Module k P] [IsScalarTower k (Alg k) P] [FiniteDimensional k P] :
    Module.finrank k (loewyLayer (Alg k) P 0) +
    Module.finrank k (loewyLayer (Alg k) P 1) +
    Module.finrank k (loewyLayer (Alg k) P 2) +
    Module.finrank k (loewyLayer (Alg k) P 3) = Module.finrank k P := by
  have h0 := finrank_loewyLayer_add (k := k) (P := P) 0
  have h1 := finrank_loewyLayer_add (k := k) (P := P) 1
  have h2 := finrank_loewyLayer_add (k := k) (P := P) 2
  have h3 := finrank_loewyLayer_add (k := k) (P := P) 3
  change Module.finrank k (loewyLayer (Alg k) P 0) +
      Module.finrank k ↥((Ring.jacobson (Alg k) ^ 1) • (⊤ : Submodule (Alg k) P)) = _ at h0
  change Module.finrank k (loewyLayer (Alg k) P 1) +
      Module.finrank k ↥((Ring.jacobson (Alg k) ^ 2) • (⊤ : Submodule (Alg k) P)) = _ at h1
  change Module.finrank k (loewyLayer (Alg k) P 2) +
      Module.finrank k ↥((Ring.jacobson (Alg k) ^ 3) • (⊤ : Submodule (Alg k) P)) = _ at h2
  change Module.finrank k (loewyLayer (Alg k) P 3) +
      Module.finrank k ↥((Ring.jacobson (Alg k) ^ 4) • (⊤ : Submodule (Alg k) P)) = _ at h3
  have htop : Module.finrank k ↥((Ring.jacobson (Alg k) ^ 0) • (⊤ : Submodule (Alg k) P)) =
      Module.finrank k P := by
    rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact (Submodule.topEquiv (R := k) (M := P)).finrank_eq
  have hbot : Module.finrank k ↥((Ring.jacobson (Alg k) ^ 4) • (⊤ : Submodule (Alg k) P)) = 0 := by
    rw [jacobson_pow_four_eq_bot, Submodule.bot_smul]
    exact finrank_bot k P
  omega

lemma finiteDimensional_loewyLayer {P : Type*} [AddCommGroup P] [Module (Alg k) P]
    [Module k P] [IsScalarTower k (Alg k) P] [FiniteDimensional k P] (r : ℕ) :
    FiniteDimensional k (loewyLayer (Alg k) P r) := by
  have _ := CharP.cast_eq_zero k 2
  let N1 : Submodule (Alg k) P := (Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) P)
  have : FiniteDimensional k N1 :=
    FiniteDimensional.of_injective (N1.subtype.restrictScalars k) Subtype.val_injective
  exact Module.Finite.of_surjective ((Submodule.mkQ _).restrictScalars k)
    (Submodule.Quotient.mk_surjective _)

noncomputable def algEquivFun : Alg k ≃ₗ[k] (G → k) where
  toFun a g := a.coeff g
  invFun f := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)
  left_inv a := by ext g; simp
  right_inv f := by ext g; simp
  map_add' a b := by ext g; simp
  map_smul' c a := by ext g; simp

lemma finrank_Alg : Module.finrank k (Alg k) = 24 := by
  have _ := CharP.cast_eq_zero k 2
  rw [(algEquivFun (k := k)).finrank_eq, Module.finrank_fintype_fun_eq_card]
  have : Fintype.card G = Fintype.card (Fin 24) := Fintype.card_congr permEquiv.symm
  rw [this, Fintype.card_fin]

lemma finiteDimensional_Alg : FiniteDimensional k (Alg k) := by
  have _ := CharP.cast_eq_zero k 2
  exact (algEquivFun (k := k)).symm.finiteDimensional

lemma equiv_of_surj_of_finrank_eq {M N : Type*} [AddCommGroup M] [Module (Alg k) M]
    [Module k M] [IsScalarTower k (Alg k) M] [FiniteDimensional k M]
    [AddCommGroup N] [Module (Alg k) N]
    [Module k N] [IsScalarTower k (Alg k) N] [FiniteDimensional k N]
    (f : M →ₗ[Alg k] N) (hf : Function.Surjective f)
    (hdim : Module.finrank k M = Module.finrank k N) :
    Nonempty (M ≃ₗ[Alg k] N) := by
  have _ := CharP.cast_eq_zero k 2
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.restrictScalars k) hdim).mpr hf
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hf⟩⟩

-- Section 9: Indecomposability and non-isomorphism

lemma indecomposable_of_simple_head {P : Type*} [AddCommGroup P] [Module (Alg k) P]
    (hhead : IsSimpleModule (Alg k) (loewyLayer (Alg k) P 0)) :
    ∀ M N : Submodule (Alg k) P, M ⊔ N = ⊤ → M ⊓ N = ⊥ → M = ⊥ ∨ N = ⊥ := by
  intro M N hsup hinf
  let J := Ring.jacobson (Alg k)
  let N0 : Submodule (Alg k) P := (J ^ 0) • (⊤ : Submodule (Alg k) P)
  let N1 : Submodule (Alg k) P := (J ^ 1) • (⊤ : Submodule (Alg k) P)
  have hN0 : N0 = ⊤ := by simp [N0, Submodule.pow_zero, Ideal.one_eq_top]
  have hN1 : N1 = J • (⊤ : Submodule (Alg k) P) := by simp [N1, Submodule.pow_one]
  let toN0 : P →ₗ[Alg k] N0 :=
    { toFun := fun x => ⟨x, hN0 ▸ Submodule.mem_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π : P →ₗ[Alg k] loewyLayer (Alg k) P 0 := (Submodule.mkQ _).comp toN0
  have hkerπ : LinearMap.ker π = J • (⊤ : Submodule (Alg k) P) := by
    ext x
    simp only [π, toN0, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, zero_add]
    rw [Submodule.pow_one]
  have hJP : J • (⊤ : Submodule (Alg k) P) = J • M ⊔ J • N := by
    rw [← hsup, Submodule.smul_sup]
  have hnil : ∀ L : Submodule (Alg k) P, L ≤ J • L → L = ⊥ := by
    intro L hL
    have h4 : L ≤ (J ^ 4) • L := by
      have h1 : L ≤ J • L := hL
      have h2 : L ≤ J • (J • L) := h1.trans (Submodule.smul_mono le_rfl h1)
      have h3 : L ≤ J • (J • (J • L)) := h1.trans (Submodule.smul_mono le_rfl h2)
      have h4' : L ≤ J • (J • (J • (J • L))) := h1.trans (Submodule.smul_mono le_rfl h3)
      rw [← Submodule.mul_smul, ← Submodule.mul_smul, ← Submodule.mul_smul] at h4'
      have hJ4 : J * J * J * J = J ^ 4 := by
        dsimp only [J]
        rw [Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_one]
      rwa [hJ4] at h4'
    rw [jacobson_pow_four_eq_bot, Submodule.bot_smul] at h4
    exact le_bot_iff.mp h4
  have hM_bot_of_map : Submodule.map π M = ⊥ → M = ⊥ := by
    intro hM
    refine hnil M fun m hm => ?_
    have hmp : m ∈ LinearMap.ker π := by
      have : π m ∈ Submodule.map π M := ⟨m, hm, rfl⟩
      rwa [hM, Submodule.mem_bot] at this
    rw [hkerπ, hJP, Submodule.mem_sup] at hmp
    obtain ⟨x, hx, y, hy, hxy⟩ := hmp
    have hxM : x ∈ M := (Submodule.smul_le_right : J • M ≤ M) hx
    have hyN : y ∈ N := (Submodule.smul_le_right : J • N ≤ N) hy
    have hy0 : y = 0 := by
      have hyM : y ∈ M := by
        have : y = m - x := eq_sub_of_add_eq' hxy
        rw [this]; exact M.sub_mem hm hxM
      have : y ∈ M ⊓ N := ⟨hyM, hyN⟩
      rwa [hinf, Submodule.mem_bot] at this
    rw [hy0, add_zero] at hxy
    rwa [← hxy]
  have hN_bot_of_map : Submodule.map π N = ⊥ → N = ⊥ := by
    intro hN
    refine hnil N fun n hn => ?_
    have hnp : n ∈ LinearMap.ker π := by
      have : π n ∈ Submodule.map π N := ⟨n, hn, rfl⟩
      rwa [hN, Submodule.mem_bot] at this
    rw [hkerπ, hJP, Submodule.mem_sup] at hnp
    obtain ⟨x, hx, y, hy, hxy⟩ := hnp
    have hxM : x ∈ M := (Submodule.smul_le_right : J • M ≤ M) hx
    have hyN : y ∈ N := (Submodule.smul_le_right : J • N ≤ N) hy
    have hx0 : x = 0 := by
      have hxN : x ∈ N := by
        have : x = n - y := eq_sub_of_add_eq hxy
        rw [this]; exact N.sub_mem hn hyN
      have : x ∈ M ⊓ N := ⟨hxM, hxN⟩
      rwa [hinf, Submodule.mem_bot] at this
    rw [hx0, zero_add] at hxy
    rwa [← hxy]
  rcases eq_bot_or_eq_top (Submodule.map π M) with hM | hM
  · exact Or.inl (hM_bot_of_map hM)
  · right
    refine hN_bot_of_map ?_
    rcases eq_bot_or_eq_top (Submodule.map π N) with hN | hN
    · exact hN
    · exfalso
      -- Both map π M = ⊤ and map π N = ⊤, wait: their intersection is ⊥!
      have hdisj : Submodule.map π M ⊓ Submodule.map π N = ⊥ := by
        rw [eq_bot_iff]
        rintro z ⟨⟨m, hm, rfl⟩, ⟨n, hn, hmn⟩⟩
        have hdiff : m - n ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, hmn, sub_self]
        rw [hkerπ, hJP, Submodule.mem_sup] at hdiff
        obtain ⟨x, hx, y, hy, hxy⟩ := hdiff
        have hxM : x ∈ M := (Submodule.smul_le_right : J • M ≤ M) hx
        have hyN : y ∈ N := (Submodule.smul_le_right : J • N ≤ N) hy
        have hmx : m - x = n + y := by
          have hm' : m = x + y + n := eq_add_of_sub_eq hxy.symm
          rw [hm']; abel
        have hmx0 : m - x = 0 := by
          have h1 : m - x ∈ M := M.sub_mem hm hxM
          have h2 : m - x ∈ N := hmx ▸ N.add_mem hn hyN
          have : m - x ∈ M ⊓ N := ⟨h1, h2⟩
          rwa [hinf, Submodule.mem_bot] at this
        have hmeq : m = x := sub_eq_zero.mp hmx0
        have hmker : m ∈ LinearMap.ker π := by
          rw [hkerπ, hJP, hmeq]
          exact Submodule.mem_sup_left hx
        exact hmker
      rw [hM, hN, top_inf_eq] at hdisj
      exact bot_ne_top hdisj.symm

noncomputable def loewyLayer_equiv_of_equiv {M N : Type*} [AddCommGroup M] [Module (Alg k) M]
    [AddCommGroup N] [Module (Alg k) N] (e : M ≃ₗ[Alg k] N) (r : ℕ) :
    loewyLayer (Alg k) M r ≃ₗ[Alg k] loewyLayer (Alg k) N r := by
  have hmap : ∀ n : ℕ,
      Submodule.map e.toLinearMap ((Ring.jacobson (Alg k) ^ n) • (⊤ : Submodule (Alg k) M)) =
        (Ring.jacobson (Alg k) ^ n) • (⊤ : Submodule (Alg k) N) := fun n => by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  have hmap_symm : ∀ n : ℕ,
      Submodule.map e.symm.toLinearMap ((Ring.jacobson (Alg k) ^ n) • (⊤ : Submodule (Alg k) N)) =
        (Ring.jacobson (Alg k) ^ n) • (⊤ : Submodule (Alg k) M) := fun n => by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  let e1 : ↥((Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) M)) ≃ₗ[Alg k]
      ↥((Ring.jacobson (Alg k) ^ r) • (⊤ : Submodule (Alg k) N)) :=
    { toFun := fun x => ⟨e x.1, hmap r ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨e.symm y.1, hmap_symm r ▸ ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun a x => Subtype.ext (e.map_smul a x.1) }
  let fwd : loewyLayer (Alg k) M r →ₗ[Alg k] loewyLayer (Alg k) N r :=
    Submodule.mapQ _ _ e1.toLinearMap (fun x hx => by
      rw [Submodule.mem_comap] at hx ⊢
      change e x.1 ∈ (Ring.jacobson (Alg k) ^ (r + 1)) • (⊤ : Submodule (Alg k) N)
      rw [← hmap (r + 1)]
      exact ⟨x.1, hx, rfl⟩)
  let bwd : loewyLayer (Alg k) N r →ₗ[Alg k] loewyLayer (Alg k) M r :=
    Submodule.mapQ _ _ e1.symm.toLinearMap (fun y hy => by
      rw [Submodule.mem_comap] at hy ⊢
      change e.symm y.1 ∈ (Ring.jacobson (Alg k) ^ (r + 1)) • (⊤ : Submodule (Alg k) M)
      rw [← hmap_symm (r + 1)]
      exact ⟨y.1, hy, rfl⟩)
  exact LinearEquiv.ofLinearMap fwd bwd
    (by ext y; simp [fwd, bwd, e1])
    (by ext x; simp [fwd, bwd, e1])

end AlgebraOverK

-- Master assembly for fixed k
universe u v

lemma main_for_k {k : Type u} [Field k] [CharP k 2] :
    let A := Alg k
    (Ring.jacobson A ^ 4 = ⊥ ∧ Ring.jacobson A ^ 3 ≠ ⊥) ∧
    ∃ (S₁ S₂ P₁ P₂ : Type u)
      (_ : AddCommGroup S₁) (_ : Module A S₁) (_ : Module k S₁) (_ : IsScalarTower k A S₁)
      (_ : AddCommGroup S₂) (_ : Module A S₂) (_ : Module k S₂) (_ : IsScalarTower k A S₂)
      (_ : AddCommGroup P₁) (_ : Module A P₁) (_ : Module k P₁) (_ : IsScalarTower k A P₁)
      (_ : AddCommGroup P₂) (_ : Module A P₂) (_ : Module k P₂) (_ : IsScalarTower k A P₂),
      IsSimpleModule A S₁ ∧ Module.finrank k S₁ = 1 ∧
      IsSimpleModule A S₂ ∧ Module.finrank k S₂ = 2 ∧
      (∀ (S : Type v) [AddCommGroup S] [Module A S],
        IsSimpleModule A S → Nonempty (S ≃ₗ[A] S₁) ∨ Nonempty (S ≃ₗ[A] S₂)) ∧
      Module.Projective A P₁ ∧ Module.Projective A P₂ ∧
      (∀ M N : Submodule A P₁, M ⊔ N = ⊤ → M ⊓ N = ⊥ → M = ⊥ ∨ N = ⊥) ∧
      (∀ M N : Submodule A P₂, M ⊔ N = ⊤ → M ⊓ N = ⊥ → M = ⊥ ∨ N = ⊥) ∧
      Module.finrank k P₁ = 8 ∧ Module.finrank k P₂ = 8 ∧
      IsEmpty (P₁ ≃ₗ[A] P₂) ∧
      Nonempty (A ≃ₗ[A] P₁ × P₂ × P₂) ∧
      Nonempty (loewyLayer A P₁ 0 ≃ₗ[A] S₁) ∧
      Nonempty (loewyLayer A P₁ 1 ≃ₗ[A] S₁ × S₂) ∧
      Nonempty (loewyLayer A P₁ 2 ≃ₗ[A] S₁ × S₂) ∧
      Nonempty (loewyLayer A P₁ 3 ≃ₗ[A] S₁) ∧
      (Ring.jacobson A ^ 4) • (⊤ : Submodule A P₁) = ⊥ ∧
      Nonempty (loewyLayer A P₂ 0 ≃ₗ[A] S₂) ∧
      Nonempty (loewyLayer A P₂ 1 ≃ₗ[A] S₁ × S₂) ∧
      Nonempty (loewyLayer A P₂ 2 ≃ₗ[A] S₁) ∧
      Nonempty (loewyLayer A P₂ 3 ≃ₗ[A] S₂) ∧
      (Ring.jacobson A ^ 4) • (⊤ : Submodule A P₂) = ⊥ := by
  have : FiniteDimensional k (Alg k) := finiteDimensional_Alg
  have : FiniteDimensional k (P1 k) :=
    FiniteDimensional.of_injective (P1Sub.subtype.restrictScalars k) Subtype.val_injective
  have : FiniteDimensional k (P2 k) :=
    FiniteDimensional.of_injective (P2Sub.subtype.restrictScalars k) Subtype.val_injective
  have : FiniteDimensional k (S1 k) := s1EquivK.symm.finiteDimensional
  have : FiniteDimensional k (S2 k) := s2EquivFin2.symm.finiteDimensional
  have : ∀ r, FiniteDimensional k (loewyLayer (Alg k) (P1 k) r) :=
    fun r => finiteDimensional_loewyLayer r
  have : ∀ r, FiniteDimensional k (loewyLayer (Alg k) (P2 k) r) :=
    fun r => finiteDimensional_loewyLayer r
  have : IsSimpleModule (Alg k) (S1 k) := isSimpleModule_S1
  have : IsSimpleModule (Alg k) (S2 k) := isSimpleModule_S2
  obtain ⟨f10, hf10⟩ := loewy_P1_0_surj (k := k)
  obtain ⟨f11, hf11⟩ := loewy_P1_1_surj (k := k)
  obtain ⟨f12, hf12⟩ := loewy_P1_2_surj (k := k)
  obtain ⟨f13, hf13⟩ := loewy_P1_3_surj (k := k)
  obtain ⟨f20, hf20⟩ := loewy_P2_0_surj (k := k)
  obtain ⟨f21, hf21⟩ := loewy_P2_1_surj (k := k)
  obtain ⟨f22, hf22⟩ := loewy_P2_2_surj (k := k)
  obtain ⟨f23, hf23⟩ := loewy_P2_3_surj (k := k)
  have hS1xS2 : Module.finrank k (S1 k × S2 k) = 3 := by
    rw [Module.finrank_prod, finrank_S1, finrank_S2]
  have hd10 : 1 ≤ Module.finrank k (loewyLayer (Alg k) (P1 k) 0) :=
    le_trans (le_of_eq (finrank_S1 (k := k)).symm)
      (LinearMap.finrank_le_finrank_of_surjective (f := f10.restrictScalars k) hf10)
  have hd11 : 3 ≤ Module.finrank k (loewyLayer (Alg k) (P1 k) 1) :=
    le_trans (le_of_eq hS1xS2.symm)
      (LinearMap.finrank_le_finrank_of_surjective (f := f11.restrictScalars k) hf11)
  have hd12 : 3 ≤ Module.finrank k (loewyLayer (Alg k) (P1 k) 2) :=
    le_trans (le_of_eq hS1xS2.symm)
      (LinearMap.finrank_le_finrank_of_surjective (f := f12.restrictScalars k) hf12)
  have hd13 : 1 ≤ Module.finrank k (loewyLayer (Alg k) (P1 k) 3) :=
    le_trans (le_of_eq (finrank_S1 (k := k)).symm)
      (LinearMap.finrank_le_finrank_of_surjective (f := f13.restrictScalars k) hf13)
  have hd20 : 2 ≤ Module.finrank k (loewyLayer (Alg k) (P2 k) 0) :=
    le_trans (le_of_eq (finrank_S2 (k := k)).symm)
      (LinearMap.finrank_le_finrank_of_surjective (f := f20.restrictScalars k) hf20)
  have hd21 : 3 ≤ Module.finrank k (loewyLayer (Alg k) (P2 k) 1) :=
    le_trans (le_of_eq hS1xS2.symm)
      (LinearMap.finrank_le_finrank_of_surjective (f := f21.restrictScalars k) hf21)
  have hd22 : 1 ≤ Module.finrank k (loewyLayer (Alg k) (P2 k) 2) :=
    le_trans (le_of_eq (finrank_S1 (k := k)).symm)
      (LinearMap.finrank_le_finrank_of_surjective (f := f22.restrictScalars k) hf22)
  have hd23 : 2 ≤ Module.finrank k (loewyLayer (Alg k) (P2 k) 3) :=
    le_trans (le_of_eq (finrank_S2 (k := k)).symm)
      (LinearMap.finrank_le_finrank_of_surjective (f := f23.restrictScalars k) hf23)
  have hsum1 := finrank_loewy_sum (k := k) (P := P1 k)
  have hsum2 := finrank_loewy_sum (k := k) (P := P2 k)
  have htot : Module.finrank k (P1 k) + Module.finrank k (P2 k) + Module.finrank k (P2 k) = 24 := by
    have heq := ((algEquivProd (k := k)).restrictScalars k).finrank_eq
    rw [finrank_Alg, Module.finrank_prod, Module.finrank_prod] at heq
    omega
  have hP1dim : Module.finrank k (P1 k) = 8 := by omega
  have hP2dim : Module.finrank k (P2 k) = 8 := by omega
  have heq10 : Nonempty (loewyLayer (Alg k) (P1 k) 0 ≃ₗ[Alg k] S1 k) :=
    equiv_of_surj_of_finrank_eq f10 hf10 (by rw [finrank_S1]; omega)
  have heq11 : Nonempty (loewyLayer (Alg k) (P1 k) 1 ≃ₗ[Alg k] S1 k × S2 k) :=
    equiv_of_surj_of_finrank_eq f11 hf11 (by rw [hS1xS2]; omega)
  have heq12 : Nonempty (loewyLayer (Alg k) (P1 k) 2 ≃ₗ[Alg k] S1 k × S2 k) :=
    equiv_of_surj_of_finrank_eq f12 hf12 (by rw [hS1xS2]; omega)
  have heq13 : Nonempty (loewyLayer (Alg k) (P1 k) 3 ≃ₗ[Alg k] S1 k) :=
    equiv_of_surj_of_finrank_eq f13 hf13 (by rw [finrank_S1]; omega)
  have heq20 : Nonempty (loewyLayer (Alg k) (P2 k) 0 ≃ₗ[Alg k] S2 k) :=
    equiv_of_surj_of_finrank_eq f20 hf20 (by rw [finrank_S2]; omega)
  have heq21 : Nonempty (loewyLayer (Alg k) (P2 k) 1 ≃ₗ[Alg k] S1 k × S2 k) :=
    equiv_of_surj_of_finrank_eq f21 hf21 (by rw [hS1xS2]; omega)
  have heq22 : Nonempty (loewyLayer (Alg k) (P2 k) 2 ≃ₗ[Alg k] S1 k) :=
    equiv_of_surj_of_finrank_eq f22 hf22 (by rw [finrank_S1]; omega)
  have heq23 : Nonempty (loewyLayer (Alg k) (P2 k) 3 ≃ₗ[Alg k] S2 k) :=
    equiv_of_surj_of_finrank_eq f23 hf23 (by rw [finrank_S2]; omega)
  have hind1 : ∀ M N : Submodule (Alg k) (P1 k), M ⊔ N = ⊤ → M ⊓ N = ⊥ → M = ⊥ ∨ N = ⊥ := by
    obtain ⟨e⟩ := heq10
    have hsimp : IsSimpleModule (Alg k) (loewyLayer (Alg k) (P1 k) 0) :=
      { exists_pair_ne := ⟨⊥, ⊤, fun h => by
          have := congrArg (Submodule.orderIsoMapComap e) h
          simp only [map_bot, map_top] at this
          exact bot_ne_top this⟩
        eq_bot_or_eq_top := fun N => by
          rcases eq_bot_or_eq_top (Submodule.orderIsoMapComap e N) with h | h
          · left; exact (Submodule.orderIsoMapComap e).injective (by simpa using h)
          · right; exact (Submodule.orderIsoMapComap e).injective (by simpa using h) }
    exact indecomposable_of_simple_head hsimp
  have hind2 : ∀ M N : Submodule (Alg k) (P2 k), M ⊔ N = ⊤ → M ⊓ N = ⊥ → M = ⊥ ∨ N = ⊥ := by
    obtain ⟨e⟩ := heq20
    have hsimp : IsSimpleModule (Alg k) (loewyLayer (Alg k) (P2 k) 0) :=
      { exists_pair_ne := ⟨⊥, ⊤, fun h => by
          have := congrArg (Submodule.orderIsoMapComap e) h
          simp only [map_bot, map_top] at this
          exact bot_ne_top this⟩
        eq_bot_or_eq_top := fun N => by
          rcases eq_bot_or_eq_top (Submodule.orderIsoMapComap e N) with h | h
          · left; exact (Submodule.orderIsoMapComap e).injective (by simpa using h)
          · right; exact (Submodule.orderIsoMapComap e).injective (by simpa using h) }
    exact indecomposable_of_simple_head hsimp
  have hneP : IsEmpty (P1 k ≃ₗ[Alg k] P2 k) := by
    refine ⟨fun e => ?_⟩
    obtain ⟨e10⟩ := heq10
    obtain ⟨e20⟩ := heq20
    have eS : S1 k ≃ₗ[Alg k] S2 k :=
      e10.symm ≪≫ₗ loewyLayer_equiv_of_equiv e 0 ≪≫ₗ e20
    have hdim := (eS.restrictScalars k).finrank_eq
    rw [finrank_S1, finrank_S2] at hdim
    omega
  refine ⟨⟨jacobson_pow_four_eq_bot, jacobson_pow_three_ne_bot⟩,
    S1 k, S2 k, P1 k, P2 k,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    isSimpleModule_S1, finrank_S1,
    isSimpleModule_S2, finrank_S2,
    fun S _ _ hS => @classify_simple k _ _ S _ _ hS,
    projective_P1, projective_P2,
    hind1, hind2,
    hP1dim, hP2dim,
    hneP,
    ⟨algEquivProd⟩,
    heq10, heq11, heq12, heq13,
    by rw [jacobson_pow_four_eq_bot, Submodule.bot_smul],
    heq20, heq21, heq22, heq23,
    by rw [jacobson_pow_four_eq_bot, Submodule.bot_smul]⟩

end OMA.P_mo_379026

theorem OMA.solution : type_of% @OMA.S_mo_379026.main := by
  intro k _ _
  exact OMA.P_mo_379026.main_for_k
