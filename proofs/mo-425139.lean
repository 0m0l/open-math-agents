import OMAStatements.S_mo_425139
import Mathlib.Logic.Equiv.Defs

namespace OMA.P_mo_425139

open OMA.S_mo_425139

section FieldAndVec

theorem fadd_zero (K : FieldData) (a : K.F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem fadd_right_neg (K : FieldData) (a : K.F) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

theorem fadd_left_cancel (K : FieldData) {a b c : K.F} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

theorem fneg_zero (K : FieldData) : K.neg K.zero = K.zero := by
  apply fadd_left_cancel K (a := K.zero)
  rw [fadd_right_neg, K.zero_add]

theorem fneg_neg (K : FieldData) (a : K.F) : K.neg (K.neg a) = a := by
  apply fadd_left_cancel K (a := K.neg a)
  rw [fadd_right_neg, K.add_left_neg]

theorem fneg_add (K : FieldData) (a b : K.F) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  apply fadd_left_cancel K (a := K.add a b)
  rw [fadd_right_neg, K.add_assoc, ← K.add_assoc b (K.neg a) (K.neg b), K.add_comm b (K.neg a),
      K.add_assoc (K.neg a) b (K.neg b), fadd_right_neg, fadd_zero, fadd_right_neg]

theorem fmul_one (K : FieldData) (a : K.F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem fright_distrib (K : FieldData) (a b c : K.F) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem fmul_zero (K : FieldData) (a : K.F) : K.mul a K.zero = K.zero := by
  apply fadd_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, fadd_zero]

theorem fzero_mul (K : FieldData) (a : K.F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, fmul_zero]

theorem fmul_neg (K : FieldData) (a b : K.F) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply fadd_left_cancel K (a := K.mul a b)
  rw [← K.left_distrib, fadd_right_neg, fmul_zero, fadd_right_neg]

theorem fneg_mul (K : FieldData) (a b : K.F) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, fmul_neg, K.mul_comm]

theorem fneg_one_mul (K : FieldData) (a : K.F) : K.mul (K.neg K.one) a = K.neg a := by
  rw [fneg_mul, K.one_mul]

theorem fadd_neg_eq_zero_iff (K : FieldData) (a b : K.F) :
    K.add a (K.neg b) = K.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => K.add x b) h
    rw [K.add_assoc, K.add_left_neg, fadd_zero, K.zero_add] at h1
    exact h1
  · intro h
    rw [h, fadd_right_neg]

theorem finv_mul_cancel (K : FieldData) {a : K.F} (ha : a ≠ K.zero) : K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

theorem vadd_zero {K : FieldData} {V : Type} (vV : KVec K V) (x : V) : vV.add x vV.zero = x := by
  rw [vV.add_comm, vV.zero_add]

theorem vadd_right_neg {K : FieldData} {V : Type} (vV : KVec K V) (x : V) :
    vV.add x (vV.neg x) = vV.zero := by
  rw [vV.add_comm, vV.add_left_neg]

theorem vadd_left_cancel {K : FieldData} {V : Type} (vV : KVec K V) {x y z : V}
    (h : vV.add x y = vV.add x z) : y = z := by
  have h1 := congrArg (vV.add (vV.neg x)) h
  rw [← vV.add_assoc, ← vV.add_assoc, vV.add_left_neg, vV.zero_add, vV.zero_add] at h1
  exact h1

theorem vzero_smul {K : FieldData} {V : Type} (vV : KVec K V) (x : V) :
    vV.smul K.zero x = vV.zero := by
  apply vadd_left_cancel vV (x := vV.smul K.zero x)
  rw [← vV.add_smul, K.zero_add, vadd_zero]

theorem vsmul_zero {K : FieldData} {V : Type} (vV : KVec K V) (a : K.F) :
    vV.smul a vV.zero = vV.zero := by
  apply vadd_left_cancel vV (x := vV.smul a vV.zero)
  rw [← vV.smul_add, vV.zero_add, vadd_zero]

theorem vneg_one_smul {K : FieldData} {V : Type} (vV : KVec K V) (x : V) :
    vV.smul (K.neg K.one) x = vV.neg x := by
  apply vadd_left_cancel vV (x := x)
  have h1 : vV.add x (vV.smul (K.neg K.one) x) = vV.add (vV.smul K.one x) (vV.smul (K.neg K.one) x) := by
    rw [vV.one_smul]
  rw [h1, ← vV.add_smul, fadd_right_neg, vzero_smul, vadd_right_neg]

theorem vneg_eq_of_add_eq_zero {K : FieldData} {V : Type} (vV : KVec K V) {x y : V}
    (h : vV.add x y = vV.zero) : y = vV.neg x := by
  apply vadd_left_cancel vV (x := x)
  rw [h, vadd_right_neg]

theorem lin_map_zero {K : FieldData} {V W : Type} {vV : KVec K V} {vW : KVec K W}
    (f : LinMap K vV vW) : f.toFun vV.zero = vW.zero := by
  have h := f.map_smul K.zero vV.zero
  rw [vzero_smul, vzero_smul] at h
  exact h

theorem lin_map_neg {K : FieldData} {V W : Type} {vV : KVec K V} {vW : KVec K W}
    (f : LinMap K vV vW) (x : V) : f.toFun (vV.neg x) = vW.neg (f.toFun x) := by
  rw [← vneg_one_smul vV, f.map_smul, vneg_one_smul vW]

theorem iterEndo_zero {K : FieldData} {V : Type} {vV : KVec K V}
    (f : LinMap K vV vV) : ∀ r, iterEndo f.toFun r vV.zero = vV.zero
  | 0 => rfl
  | r + 1 => by
    change f.toFun (iterEndo f.toFun r vV.zero) = vV.zero
    rw [iterEndo_zero f r, lin_map_zero]

theorem iterEndo_add {K : FieldData} {V : Type} {vV : KVec K V}
    (f : LinMap K vV vV) (r : Nat) (x y : V) :
    iterEndo f.toFun r (vV.add x y) = vV.add (iterEndo f.toFun r x) (iterEndo f.toFun r y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change f.toFun (iterEndo f.toFun r (vV.add x y)) = _
    rw [ih, f.map_add]
    rfl

theorem iterEndo_smul {K : FieldData} {V : Type} {vV : KVec K V}
    (f : LinMap K vV vV) (r : Nat) (a : K.F) (x : V) :
    iterEndo f.toFun r (vV.smul a x) = vV.smul a (iterEndo f.toFun r x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change f.toFun (iterEndo f.toFun r (vV.smul a x)) = _
    rw [ih, f.map_smul]
    rfl

def evecKVec (K : FieldData) (n : Nat) : KVec K (EVec K n) where
  zero := fun _ => K.zero
  add := evecAdd K
  neg := fun u a => K.neg (u a)
  smul := evecSmul K
  add_assoc := fun x y z => funext fun a => K.add_assoc (x a) (y a) (z a)
  add_comm := fun x y => funext fun a => K.add_comm (x a) (y a)
  zero_add := fun x => funext fun a => K.zero_add (x a)
  add_left_neg := fun x => funext fun a => K.add_left_neg (x a)
  one_smul := fun x => funext fun a => K.one_mul (x a)
  mul_smul := fun a b x => funext fun i => K.mul_assoc a b (x i)
  smul_add := fun a x y => funext fun i => K.left_distrib a (x i) (y i)
  add_smul := fun a b x => funext fun i => fright_distrib K a b (x i)

def gradedKVec (K : FieldData) (n₁ n₂ : Bool → Nat) (b : Bool) :
    KVec K (GradedTensor K n₁ n₂ b) where
  zero := (fun _ _ => K.zero, fun _ _ => K.zero)
  add := gradedAdd K
  neg := fun x => (fun a c => K.neg (x.1 a c), fun a c => K.neg (x.2 a c))
  smul := gradedSmul K
  add_assoc := fun _ _ _ => Prod.ext (funext fun _ => funext fun _ => K.add_assoc _ _ _)
                                     (funext fun _ => funext fun _ => K.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (funext fun _ => funext fun _ => K.add_comm _ _)
                                  (funext fun _ => funext fun _ => K.add_comm _ _)
  zero_add := fun _ => Prod.ext (funext fun _ => funext fun _ => K.zero_add _)
                                (funext fun _ => funext fun _ => K.zero_add _)
  add_left_neg := fun _ => Prod.ext (funext fun _ => funext fun _ => K.add_left_neg _)
                                    (funext fun _ => funext fun _ => K.add_left_neg _)
  one_smul := fun _ => Prod.ext (funext fun _ => funext fun _ => K.one_mul _)
                                (funext fun _ => funext fun _ => K.one_mul _)
  mul_smul := fun a b _ => Prod.ext (funext fun _ => funext fun _ => K.mul_assoc a b _)
                                    (funext fun _ => funext fun _ => K.mul_assoc a b _)
  smul_add := fun a _ _ => Prod.ext (funext fun _ => funext fun _ => K.left_distrib a _ _)
                                    (funext fun _ => funext fun _ => K.left_distrib a _ _)
  add_smul := fun a b _ => Prod.ext (funext fun _ => funext fun _ => fright_distrib K a b _)
                                    (funext fun _ => funext fun _ => fright_distrib K a b _)

def unitKVec (K : FieldData) : KVec K Unit where
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

def prodKVec {K : FieldData} {V W : Type} (vV : KVec K V) (vW : KVec K W) : KVec K (V × W) where
  zero := (vV.zero, vW.zero)
  add x y := (vV.add x.1 y.1, vW.add x.2 y.2)
  neg x := (vV.neg x.1, vW.neg x.2)
  smul a x := (vV.smul a x.1, vW.smul a x.2)
  add_assoc _ _ _ := Prod.ext (vV.add_assoc _ _ _) (vW.add_assoc _ _ _)
  add_comm _ _ := Prod.ext (vV.add_comm _ _) (vW.add_comm _ _)
  zero_add _ := Prod.ext (vV.zero_add _) (vW.zero_add _)
  add_left_neg _ := Prod.ext (vV.add_left_neg _) (vW.add_left_neg _)
  one_smul _ := Prod.ext (vV.one_smul _) (vW.one_smul _)
  mul_smul _ _ _ := Prod.ext (vV.mul_smul _ _ _) (vW.mul_smul _ _ _)
  smul_add _ _ _ := Prod.ext (vV.smul_add _ _ _) (vW.smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (vV.add_smul _ _ _) (vW.add_smul _ _ _)

def seqKVec (K : FieldData) : KVec K (Nat → K.F) where
  zero := fun _ => K.zero
  add x y := fun n => K.add (x n) (y n)
  neg x := fun n => K.neg (x n)
  smul a x := fun n => K.mul a (x n)
  add_assoc _ _ _ := funext fun _ => K.add_assoc _ _ _
  add_comm _ _ := funext fun _ => K.add_comm _ _
  zero_add _ := funext fun _ => K.zero_add _
  add_left_neg _ := funext fun _ => K.add_left_neg _
  one_smul _ := funext fun _ => K.one_mul _
  mul_smul _ _ _ := funext fun _ => K.mul_assoc _ _ _
  smul_add _ _ _ := funext fun _ => K.left_distrib _ _ _
  add_smul _ _ _ := funext fun _ => fright_distrib K _ _ _

end FieldAndVec

section Obstructions

theorem obstruction_unsigned (K : FieldData) (hchar : K.add K.one K.one ≠ K.zero) :
    ¬ ∃ C : ExactCouple K (fun b => GradedTensor K (fun _ => 1) (fun _ => 1) b),
      ∀ b x, (C.j (!b)).toFun ((C.k b).toFun x) = unsignedOpB1 K b x := by
  rintro ⟨C, hjk⟩
  let x₀ : GradedTensor K (fun _ => 1) (fun _ => 1) false :=
    (fun _ _ => K.zero, fun _ _ => K.one)
  have h1 : (C.j true).toFun ((C.k false).toFun x₀) = unsignedOpB1 K false x₀ := hjk false x₀
  have h2 : (C.j false).toFun ((C.k true).toFun ((C.j true).toFun ((C.k false).toFun x₀))) =
      unsignedOpB1 K true (unsignedOpB1 K false x₀) := by
    rw [h1]
    exact hjk true (unsignedOpB1 K false x₀)
  have hkj : (C.k true).toFun ((C.j true).toFun ((C.k false).toFun x₀)) = (C.vecD false).zero :=
    (C.exact_jk true _).mpr ⟨(C.k false).toFun x₀, rfl⟩
  rw [hkj, lin_map_zero] at h2
  let x₁ : GradedTensor K (fun _ => 1) (fun _ => 1) false :=
    (fun _ _ => K.zero, fun _ _ => K.zero)
  have h3a : (C.j true).toFun ((C.k false).toFun x₁) = unsignedOpB1 K false x₁ := hjk false x₁
  have h3 : (C.j false).toFun ((C.k true).toFun ((C.j true).toFun ((C.k false).toFun x₁))) =
      unsignedOpB1 K true (unsignedOpB1 K false x₁) := by
    rw [h3a]
    exact hjk true (unsignedOpB1 K false x₁)
  have hkj2 : (C.k true).toFun ((C.j true).toFun ((C.k false).toFun x₁)) = (C.vecD false).zero :=
    (C.exact_jk true _).mpr ⟨(C.k false).toFun x₁, rfl⟩
  rw [hkj2, lin_map_zero] at h3
  have heq : unsignedOpB1 K true (unsignedOpB1 K false x₀) =
             unsignedOpB1 K true (unsignedOpB1 K false x₁) :=
    h2.symm.trans h3
  have hcoord := congrArg (fun p => p.1 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩) heq
  change K.add K.one K.one = K.add K.zero K.zero at hcoord
  rw [K.zero_add] at hcoord
  exact hchar hcoord

theorem two_vecs_cannot_span_4 (K : FieldData) (w₁ w₂ : EVec K 4)
    (hspan : ∀ w : EVec K 4, ∃ a b : K.F, w = evecAdd K (evecSmul K a w₁) (evecSmul K b w₂)) :
    False := by
  let e : Fin 4 → EVec K 4 := fun i j => if i = j then K.one else K.zero
  rcases hspan (e ⟨0, by decide⟩) with ⟨a₀, b₀, h0⟩
  rcases hspan (e ⟨1, by decide⟩) with ⟨a₁, b₁, h1⟩
  rcases hspan (e ⟨2, by decide⟩) with ⟨a₂, b₂, h2⟩
  let l₀ := K.add (K.mul a₁ b₂) (K.neg (K.mul a₂ b₁))
  let l₁ := K.add (K.mul a₂ b₀) (K.neg (K.mul a₀ b₂))
  let l₂ := K.add (K.mul a₀ b₁) (K.neg (K.mul a₁ b₀))
  have hsum_a : K.add (K.mul l₀ a₀) (K.add (K.mul l₁ a₁) (K.mul l₂ a₂)) = K.zero := by
    simp only [l₀, l₁, l₂]
    rw [fright_distrib, fright_distrib, fright_distrib, fneg_mul, fneg_mul, fneg_mul]
    have t1 : K.mul (K.mul a₁ b₂) a₀ = K.mul (K.mul a₀ a₁) b₂ := by
      rw [K.mul_comm (K.mul a₁ b₂) a₀, ← K.mul_assoc]
    have t2 : K.mul (K.mul a₂ b₁) a₀ = K.mul (K.mul a₀ a₂) b₁ := by
      rw [K.mul_comm (K.mul a₂ b₁) a₀, ← K.mul_assoc]
    have t3 : K.mul (K.mul a₂ b₀) a₁ = K.mul (K.mul a₁ a₂) b₀ := by
      rw [K.mul_comm (K.mul a₂ b₀) a₁, ← K.mul_assoc]
    have t4 : K.mul (K.mul a₀ b₂) a₁ = K.mul (K.mul a₀ a₁) b₂ := by
      rw [K.mul_assoc, K.mul_comm b₂ a₁, ← K.mul_assoc]
    have t5 : K.mul (K.mul a₀ b₁) a₂ = K.mul (K.mul a₀ a₂) b₁ := by
      rw [K.mul_assoc, K.mul_comm b₁ a₂, ← K.mul_assoc]
    have t6 : K.mul (K.mul a₁ b₀) a₂ = K.mul (K.mul a₁ a₂) b₀ := by
      rw [K.mul_assoc, K.mul_comm b₀ a₂, ← K.mul_assoc]
    rw [t1, t2, t3, t4, t5, t6]
    let x := K.mul (K.mul a₀ a₁) b₂
    let y := K.mul (K.mul a₀ a₂) b₁
    let z := K.mul (K.mul a₁ a₂) b₀
    change K.add (K.add x (K.neg y)) (K.add (K.add z (K.neg x)) (K.add y (K.neg z))) = K.zero
    rw [K.add_assoc z (K.neg x), K.add_comm (K.neg x) (K.add y (K.neg z)),
        ← K.add_assoc z (K.add y (K.neg z)) (K.neg x),
        K.add_comm y (K.neg z), ← K.add_assoc z (K.neg z) y, fadd_right_neg, K.zero_add,
        ← K.add_assoc (K.add x (K.neg y)) y (K.neg x), K.add_assoc x (K.neg y) y,
        K.add_left_neg, fadd_zero, fadd_right_neg]
  have hsum_b : K.add (K.mul l₀ b₀) (K.add (K.mul l₁ b₁) (K.mul l₂ b₂)) = K.zero := by
    simp only [l₀, l₁, l₂]
    rw [fright_distrib, fright_distrib, fright_distrib, fneg_mul, fneg_mul, fneg_mul]
    have t1 : K.mul (K.mul a₁ b₂) b₀ = K.mul a₁ (K.mul b₀ b₂) := by
      rw [K.mul_assoc, K.mul_comm b₂ b₀]
    have t2 : K.mul (K.mul a₂ b₁) b₀ = K.mul a₂ (K.mul b₀ b₁) := by
      rw [K.mul_assoc, K.mul_comm b₁ b₀]
    have t3 : K.mul (K.mul a₂ b₀) b₁ = K.mul a₂ (K.mul b₀ b₁) := by
      rw [K.mul_assoc]
    have t4 : K.mul (K.mul a₀ b₂) b₁ = K.mul a₀ (K.mul b₁ b₂) := by
      rw [K.mul_assoc, K.mul_comm b₂ b₁]
    have t5 : K.mul (K.mul a₀ b₁) b₂ = K.mul a₀ (K.mul b₁ b₂) := by
      rw [K.mul_assoc]
    have t6 : K.mul (K.mul a₁ b₀) b₂ = K.mul a₁ (K.mul b₀ b₂) := by
      rw [K.mul_assoc]
    rw [t1, t2, t3, t4, t5, t6]
    let x := K.mul a₁ (K.mul b₀ b₂)
    let y := K.mul a₂ (K.mul b₀ b₁)
    let z := K.mul a₀ (K.mul b₁ b₂)
    change K.add (K.add x (K.neg y)) (K.add (K.add y (K.neg z)) (K.add z (K.neg x))) = K.zero
    rw [K.add_assoc y (K.neg z), ← K.add_assoc (K.neg z) z (K.neg x), K.add_left_neg, K.zero_add,
        ← K.add_assoc (K.add x (K.neg y)) y (K.neg x), K.add_assoc x (K.neg y) y,
        K.add_left_neg, fadd_zero, fadd_right_neg]
  have hcomb : ∀ j : Fin 4,
      K.add (K.mul l₀ (e ⟨0, by decide⟩ j))
        (K.add (K.mul l₁ (e ⟨1, by decide⟩ j)) (K.mul l₂ (e ⟨2, by decide⟩ j))) = K.zero := by
    intro j
    have c0 := congrFun h0 j
    have c1 := congrFun h1 j
    have c2 := congrFun h2 j
    change e ⟨0, by decide⟩ j = K.add (K.mul a₀ (w₁ j)) (K.mul b₀ (w₂ j)) at c0
    change e ⟨1, by decide⟩ j = K.add (K.mul a₁ (w₁ j)) (K.mul b₁ (w₂ j)) at c1
    change e ⟨2, by decide⟩ j = K.add (K.mul a₂ (w₁ j)) (K.mul b₂ (w₂ j)) at c2
    rw [c0, c1, c2, K.left_distrib, K.left_distrib, K.left_distrib]
    rw [← K.mul_assoc, ← K.mul_assoc, ← K.mul_assoc, ← K.mul_assoc, ← K.mul_assoc, ← K.mul_assoc]
    have hrearr : ∀ p1 q1 p2 q2 p3 q3 : K.F,
        K.add (K.add p1 q1) (K.add (K.add p2 q2) (K.add p3 q3)) =
        K.add (K.add p1 (K.add p2 p3)) (K.add q1 (K.add q2 q3)) := by
      intro p1 q1 p2 q2 p3 q3
      have h23 : K.add (K.add p2 q2) (K.add p3 q3) = K.add (K.add p2 p3) (K.add q2 q3) := by
        rw [K.add_assoc p2 q2, ← K.add_assoc q2 p3 q3, K.add_comm q2 p3,
            K.add_assoc p3 q2 q3, ← K.add_assoc p2 p3]
      rw [h23, K.add_assoc p1 q1, ← K.add_assoc q1 (K.add p2 p3), K.add_comm q1 (K.add p2 p3),
          K.add_assoc (K.add p2 p3) q1, ← K.add_assoc p1]
    rw [hrearr, ← fright_distrib, ← fright_distrib, ← fright_distrib, ← fright_distrib,
        hsum_a, hsum_b, fzero_mul, fzero_mul, K.zero_add]
  have hl2 : l₂ = K.zero := by
    have hc := hcomb ⟨2, by decide⟩
    change K.add (K.mul l₀ K.zero) (K.add (K.mul l₁ K.zero) (K.mul l₂ K.one)) = K.zero at hc
    rw [fmul_zero, fmul_zero, fmul_one, K.zero_add, K.zero_add] at hc
    exact hc
  have h10 : K.mul a₀ b₁ = K.mul a₁ b₀ := by
    have h' := congrArg (K.add · (K.mul a₁ b₀)) hl2
    change K.add (K.add (K.mul a₀ b₁) (K.neg (K.mul a₁ b₀))) (K.mul a₁ b₀) = K.add K.zero (K.mul a₁ b₀) at h'
    rw [K.add_assoc, K.add_left_neg, fadd_zero, K.zero_add] at h'
    exact h'
  have he0_0 : K.one = K.add (K.mul a₀ (w₁ ⟨0, by decide⟩)) (K.mul b₀ (w₂ ⟨0, by decide⟩)) := congrFun h0 ⟨0, by decide⟩
  have he0_1 : K.zero = K.add (K.mul a₀ (w₁ ⟨1, by decide⟩)) (K.mul b₀ (w₂ ⟨1, by decide⟩)) := congrFun h0 ⟨1, by decide⟩
  have he1_1 : K.one = K.add (K.mul a₁ (w₁ ⟨1, by decide⟩)) (K.mul b₁ (w₂ ⟨1, by decide⟩)) := congrFun h1 ⟨1, by decide⟩
  have hmul_a0 : a₀ = K.zero := by
    have hstep : K.mul a₀ K.one = K.mul a₁ K.zero := by
      rw [he1_1, he0_1, K.left_distrib, K.left_distrib,
          ← K.mul_assoc a₀ a₁, ← K.mul_assoc a₀ b₁, h10,
          ← K.mul_assoc a₁ a₀, ← K.mul_assoc a₁ b₀, K.mul_comm a₀ a₁]
    rw [fmul_one, fmul_zero] at hstep
    exact hstep
  have hmul_b0 : b₀ = K.zero := by
    have hstep : K.mul b₀ K.one = K.mul b₁ K.zero := by
      rw [he1_1, he0_1, K.left_distrib, K.left_distrib,
          ← K.mul_assoc b₀ a₁, K.mul_comm b₀ a₁, ← h10,
          ← K.mul_assoc b₀ b₁, K.mul_comm b₀ b₁,
          ← K.mul_assoc b₁ a₀, K.mul_comm b₁ a₀, ← K.mul_assoc b₁ b₀]
    rw [fmul_one, fmul_zero] at hstep
    exact hstep
  rw [hmul_a0, hmul_b0, fzero_mul, fzero_mul, K.zero_add] at he0_0
  exact K.zero_ne_one he0_0.symm

theorem obstruction_no_tor1 (K : FieldData) (E : Bool → Type) (C : ExactCouple K E)
    (φ : Equiv (C.D false) (EVec K 2))
    (hφ_add : ∀ x y, φ ((C.vecD false).add x y) = evecAdd K (φ x) (φ y))
    (hφ_smul : ∀ a x, φ ((C.vecD false).smul a x) = evecSmul K a (φ x))
    (hφ_i : ∀ x, φ ((C.i false).toFun x) = shiftVec K (φ x))
    (hD1 : ∀ y : C.D true, y = (C.vecD true).zero) :
    ¬ ∃ f : (E false × E true) → (Fin 4 → K.F),
      (∀ x y, f ((C.vecE false).add x.1 y.1, (C.vecE true).add x.2 y.2) = evecAdd K (f x) (f y)) ∧
      (∀ a x, f ((C.vecE false).smul a x.1, (C.vecE true).smul a x.2) = evecSmul K a (f x)) ∧
      (∀ w : Fin 4 → K.F, ∃ x, f x = w) := by
  rintro ⟨f, hf_add, hf_smul, hf_surj⟩
  have hφ_zero : φ (C.vecD false).zero = fun _ => K.zero := by
    have h := hφ_smul K.zero (C.vecD false).zero
    rw [vzero_smul] at h
    rw [h]
    funext a
    exact fzero_mul K _
  have hφ_neg : ∀ x, φ ((C.vecD false).neg x) = fun a => K.neg (φ x a) := by
    intro x
    rw [← vneg_one_smul (C.vecD false), hφ_smul]
    funext a
    exact fneg_one_mul K _
  let v0 : EVec K 2 := fun a => if a.val = 0 then K.one else K.zero
  let v1 : EVec K 2 := fun a => if a.val = 1 then K.one else K.zero
  let e_bot : E false := (C.j false).toFun (φ.symm v0)
  have hi_v1 : (C.i false).toFun (φ.symm v1) = (C.vecD false).zero := by
    apply φ.injective
    rw [hφ_i, φ.apply_symm_apply, hφ_zero]
    funext a
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hex_top : ∃ e : E true, (C.k true).toFun e = φ.symm v1 :=
    (C.exact_ki true (φ.symm v1)).mp hi_v1
  rcases hex_top with ⟨e_top, he_top⟩
  have hE0_span : ∀ e₀ : E false, ∃ a : K.F, e₀ = (C.vecE false).smul a e_bot := by
    intro e₀
    have hk0 : (C.k false).toFun e₀ = (C.vecD true).zero := hD1 _
    rcases (C.exact_jk false e₀).mp hk0 with ⟨x, hx⟩
    let c0 : K.F := φ x ⟨0, by decide⟩
    let diff : C.D false := (C.vecD false).add x ((C.vecD false).neg ((C.vecD false).smul c0 (φ.symm v0)))
    have hdiff_im : ∃ y, (C.i false).toFun y = diff := by
      let y0 : EVec K 2 := fun a => if a.val = 0 then φ x ⟨1, by decide⟩ else K.zero
      refine ⟨φ.symm y0, ?_⟩
      apply φ.injective
      rw [hφ_i, φ.apply_symm_apply, hφ_add, hφ_neg, hφ_smul, φ.apply_symm_apply]
      funext a
      match a with
      | ⟨0, _⟩ =>
        change K.zero = K.add (φ x ⟨0, by decide⟩) (K.neg (K.mul c0 K.one))
        rw [fmul_one, fadd_right_neg]
      | ⟨1, _⟩ =>
        change φ x ⟨1, by decide⟩ = K.add (φ x ⟨1, by decide⟩) (K.neg (K.mul c0 K.zero))
        rw [fmul_zero, fneg_zero, fadd_zero]
    have hj_diff : (C.j false).toFun diff = (C.vecE false).zero := (C.exact_ij false diff).mpr hdiff_im
    rw [(C.j false).map_add, lin_map_neg, (C.j false).map_smul, hx] at hj_diff
    refine ⟨c0, ?_⟩
    have h1 := congrArg (fun z => (C.vecE false).add z ((C.vecE false).smul c0 e_bot)) hj_diff
    rw [(C.vecE false).add_assoc, (C.vecE false).add_left_neg, vadd_zero, (C.vecE false).zero_add] at h1
    exact h1
  have hE1_span : ∀ e₁ : E true, ∃ b : K.F, e₁ = (C.vecE true).smul b e_top := by
    intro e₁
    have hik : (C.i false).toFun ((C.k true).toFun e₁) = (C.vecD false).zero :=
      (C.exact_ki true _).mpr ⟨e₁, rfl⟩
    have hshift : shiftVec K (φ ((C.k true).toFun e₁)) = fun _ => K.zero := by
      rw [← hφ_i, hik, hφ_zero]
    have hcoord0 : φ ((C.k true).toFun e₁) ⟨0, by decide⟩ = K.zero :=
      congrFun hshift ⟨1, by decide⟩
    let c1 : K.F := φ ((C.k true).toFun e₁) ⟨1, by decide⟩
    let diffE : E true := (C.vecE true).add e₁ ((C.vecE true).neg ((C.vecE true).smul c1 e_top))
    have hk_diff : (C.k true).toFun diffE = (C.vecD false).zero := by
      apply φ.injective
      rw [(C.k true).map_add, lin_map_neg, (C.k true).map_smul, he_top]
      change φ ((C.vecD false).add ((C.k true).toFun e₁)
          ((C.vecD false).neg ((C.vecD false).smul c1 (φ.symm v1)))) = φ (C.vecD false).zero
      rw [hφ_add, hφ_neg, hφ_smul, φ.apply_symm_apply, hφ_zero]
      funext a
      match a with
      | ⟨0, _⟩ =>
        change K.add (φ ((C.k true).toFun e₁) ⟨0, by decide⟩) (K.neg (K.mul c1 K.zero)) = K.zero
        rw [hcoord0, fmul_zero, fneg_zero, K.zero_add]
      | ⟨1, _⟩ =>
        change K.add c1 (K.neg (K.mul c1 K.one)) = K.zero
        rw [fmul_one, fadd_right_neg]
    rcases (C.exact_jk true diffE).mp hk_diff with ⟨y, hy⟩
    have hy0 : y = (C.vecD true).zero := hD1 y
    rw [hy0, lin_map_zero] at hy
    refine ⟨c1, ?_⟩
    have h1 := congrArg (fun z => (C.vecE true).add z ((C.vecE true).smul c1 e_top)) hy.symm
    rw [(C.vecE true).add_assoc, (C.vecE true).add_left_neg, vadd_zero, (C.vecE true).zero_add] at h1
    exact h1
  apply two_vecs_cannot_span_4 K (f (e_bot, (C.vecE true).zero)) (f ((C.vecE false).zero, e_top))
  intro w
  rcases hf_surj w with ⟨⟨e₀, e₁⟩, hfe⟩
  rcases hE0_span e₀ with ⟨a, rfl⟩
  rcases hE1_span e₁ with ⟨b, rfl⟩
  refine ⟨a, b, ?_⟩
  rw [← hfe, ← hf_smul, ← hf_smul, ← hf_add]
  congr 1
  apply Prod.ext
  · dsimp only
    rw [vsmul_zero, vadd_zero]
  · dsimp only
    rw [vsmul_zero, (C.vecE true).zero_add]

end Obstructions

section TorsionModuleIdent

theorem finSumK_zero (K : FieldData) : ∀ n : Nat, finSumK K (fun _ : Fin n => K.zero) = K.zero
  | 0 => rfl
  | n + 1 => by
    change K.add K.zero (finSumK K (fun _ : Fin n => K.zero)) = K.zero
    rw [finSumK_zero K n, K.zero_add]

theorem finSumK_congr (K : FieldData) : ∀ {n : Nat} {f g : Fin n → K.F},
    (∀ i, f i = g i) → finSumK K f = finSumK K g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    change K.add (f ⟨0, _⟩) (finSumK K (fun i => f ⟨i.val + 1, _⟩)) =
           K.add (g ⟨0, _⟩) (finSumK K (fun i => g ⟨i.val + 1, _⟩))
    rw [h ⟨0, _⟩, finSumK_congr K (fun i => h ⟨i.val + 1, _⟩)]

theorem finSumK_add (K : FieldData) : ∀ {n : Nat} (f g : Fin n → K.F),
    finSumK K (fun i => K.add (f i) (g i)) = K.add (finSumK K f) (finSumK K g)
  | 0, _, _ => (K.zero_add K.zero).symm
  | _ + 1, f, g => by
    change K.add (K.add (f ⟨0, _⟩) (g ⟨0, _⟩)) (finSumK K (fun i => K.add (f ⟨i.val + 1, _⟩) (g ⟨i.val + 1, _⟩))) =
           K.add (K.add (f ⟨0, _⟩) (finSumK K (fun i => f ⟨i.val + 1, _⟩)))
                 (K.add (g ⟨0, _⟩) (finSumK K (fun i => g ⟨i.val + 1, _⟩)))
    rw [finSumK_add K (fun i => f ⟨i.val + 1, _⟩) (fun i => g ⟨i.val + 1, _⟩)]
    rw [K.add_assoc (f ⟨0, _⟩) (g ⟨0, _⟩), ← K.add_assoc (g ⟨0, _⟩),
        K.add_comm (g ⟨0, _⟩) (finSumK K (fun i => f ⟨i.val + 1, _⟩)),
        K.add_assoc (finSumK K (fun i => f ⟨i.val + 1, _⟩)) (g ⟨0, _⟩),
        ← K.add_assoc (f ⟨0, _⟩)]

theorem finSumK_neg (K : FieldData) : ∀ {n : Nat} (f : Fin n → K.F),
    finSumK K (fun i => K.neg (f i)) = K.neg (finSumK K f)
  | 0, _ => (fneg_zero K).symm
  | _ + 1, f => by
    change K.add (K.neg (f ⟨0, _⟩)) (finSumK K (fun i => K.neg (f ⟨i.val + 1, _⟩))) =
           K.neg (K.add (f ⟨0, _⟩) (finSumK K (fun i => f ⟨i.val + 1, _⟩)))
    rw [finSumK_neg K (fun i => f ⟨i.val + 1, _⟩), fneg_add]

theorem finSumK_single (K : FieldData) : ∀ {n : Nat} (k : Fin n) (f : Fin n → K.F),
    (∀ i, i ≠ k → f i = K.zero) → finSumK K f = f k
  | 0, k, _, _ => Fin.elim0 k
  | _ + 1, ⟨0, _⟩, f, h0 => by
    change K.add (f ⟨0, _⟩) (finSumK K (fun i => f ⟨i.val + 1, _⟩)) = f ⟨0, _⟩
    have htail : finSumK K (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = K.zero := by
      rw [finSumK_congr K (g := fun _ => K.zero) (fun i => h0 ⟨i.val + 1, _⟩ (by intro h; cases h))]
      exact finSumK_zero K _
    rw [htail, fadd_zero]
  | _ + 1, ⟨k + 1, hk⟩, f, h0 => by
    change K.add (f ⟨0, _⟩) (finSumK K (fun i => f ⟨i.val + 1, _⟩)) = f ⟨k + 1, hk⟩
    have hhead : f ⟨0, Nat.zero_lt_succ _⟩ = K.zero := h0 ⟨0, _⟩ (by intro h; cases h)
    rw [hhead, K.zero_add]
    exact finSumK_single K ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i => f ⟨i.val + 1, _⟩)
      (fun i hi => h0 ⟨i.val + 1, _⟩ (by intro h; apply hi; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))))

theorem finSumK_succ_last (K : FieldData) : ∀ {n : Nat} (f : Fin (n + 1) → K.F),
    finSumK K f = K.add (finSumK K (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)
  | 0, f => by
    change K.add (f ⟨0, _⟩) K.zero = K.add K.zero (f ⟨0, _⟩)
    rw [fadd_zero, K.zero_add]
  | n + 1, f => by
    change K.add (f ⟨0, _⟩) (finSumK K (fun i : Fin (n + 1) => f ⟨i.val + 1, _⟩)) =
           K.add (K.add (f ⟨0, _⟩) (finSumK K (fun i : Fin n => f ⟨i.val + 1, _⟩))) (f ⟨n + 1, _⟩)
    rw [finSumK_succ_last K (fun i : Fin (n + 1) => f ⟨i.val + 1, _⟩), K.add_assoc]

theorem finSumK_telescope (K : FieldData) (g : Nat → K.F) :
    ∀ n : Nat,
      finSumK K (fun i : Fin n => K.add (g i.val) (K.neg (g (i.val + 1)))) =
      K.add (g 0) (K.neg (g n))
  | 0 => (fadd_right_neg K (g 0)).symm
  | n + 1 => by
    change K.add (K.add (g 0) (K.neg (g 1)))
                 (finSumK K (fun i : Fin n => K.add (g (i.val + 1)) (K.neg (g (i.val + 2))))) =
           K.add (g 0) (K.neg (g (n + 1)))
    have ih := finSumK_telescope K (fun m => g (m + 1)) n
    rw [ih, K.add_assoc, ← K.add_assoc (K.neg (g 1)) (g 1) (K.neg (g (n + 1))),
        K.add_left_neg, K.zero_add]

theorem finSumK_prefix_eq_sub (K : FieldData) : ∀ {m n : Nat}, m ≤ n → ∀ (f : Nat → K.F),
    (∀ k, m ≤ k → k < n → f k = K.zero) →
    finSumK K (fun i : Fin n => f i.val) = finSumK K (fun i : Fin m => f i.val) := by
  intro m n hm f hzero
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    rfl
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn; rfl
    · have hle : m ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm hmn)
      rw [finSumK_succ_last K (fun i : Fin (n + 1) => f i.val)]
      rw [hzero n hle (Nat.lt_succ_self n), fadd_zero]
      exact ih hle (fun k hk1 hk2 => hzero k hk1 (Nat.lt_succ_of_lt hk2))

theorem finSumK_rev (K : FieldData) : ∀ (n : Nat) (f : Nat → K.F),
    finSumK K (fun i : Fin n => f (n - 1 - i.val)) = finSumK K (fun i : Fin n => f i.val)
  | 0, _ => rfl
  | n + 1, f => by
    rw [finSumK_succ_last K (fun i : Fin (n + 1) => f i.val)]
    have hstep : finSumK K (fun i : Fin (n + 1) => f (n + 1 - 1 - i.val)) =
                 K.add (f n) (finSumK K (fun i : Fin n => f (n - 1 - i.val))) := by
      change K.add (f (n + 1 - 1 - 0)) (finSumK K (fun i : Fin n => f (n + 1 - 1 - (i.val + 1)))) = _
      congr 1
      apply finSumK_congr K
      intro i
      congr 1
      omega
    rw [hstep, finSumK_rev K n f, K.add_comm]

theorem tensorProj_surj (K : FieldData) {r s : Nat} (hr : 0 < r)
    (c : Fin (min r s) → K.F) : ∃ M : Mat K r s, tensorProj K M = c := by
  refine ⟨fun a b => if h : a.val = 0 ∧ b.val < min r s then c ⟨b.val, h.2⟩ else K.zero, ?_⟩
  funext d
  unfold tensorProj
  rw [finSumK_single K ⟨0, hr⟩]
  · simp only [Nat.zero_le, ↓reduceDIte, Nat.sub_zero, d.isLt, and_self]
  · intro i hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    split
    · simp only [hne, false_and, ↓reduceDIte]
    · rfl

theorem tensorProj_deltaOp (K : FieldData) {r s : Nat} (N : Mat K r s) :
    tensorProj K (deltaOp K N) = fun _ => K.zero := by
  funext d
  unfold tensorProj
  let g : Nat → K.F := fun k =>
    if hk : 0 < k ∧ k ≤ d.val then
      N ⟨k - 1, by omega⟩ ⟨d.val - k, by omega⟩
    else K.zero
  have hterm : ∀ a : Fin r,
      (if h : a.val ≤ d.val then
        deltaOp K N a ⟨d.val - a.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le d.isLt (Nat.min_le_right r s))⟩
      else K.zero) = K.add (g a.val) (K.neg (g (a.val + 1))) := by
    intro a
    by_cases ha : a.val ≤ d.val
    · simp only [ha, ↓reduceDIte, deltaOp, g]
      congr 1
      · by_cases ha0 : 0 < a.val
        · simp only [ha0, and_self, ↓reduceDIte]
        · simp only [ha0, false_and, ↓reduceDIte]
      · congr 1
        by_cases hb0 : 0 < d.val - a.val
        · have h1 : 0 < a.val + 1 ∧ a.val + 1 ≤ d.val := by omega
          rw [dif_pos hb0, dif_pos h1]
          exact congrArg₂ N (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
        · have h1 : ¬ (0 < a.val + 1 ∧ a.val + 1 ≤ d.val) := by omega
          simp only [hb0, h1, ↓reduceDIte]
    · have h2 : ¬ (0 < a.val + 1 ∧ a.val + 1 ≤ d.val) := by omega
      simp only [ha, ↓reduceDIte, g, h2, and_false]
      rw [fneg_zero, K.zero_add]
  rw [finSumK_congr K hterm, finSumK_telescope K g r]
  have hg0 : g 0 = K.zero := by simp [g]
  have hgr : g r = K.zero := by
    have : ¬ (0 < r ∧ r ≤ d.val) := by omega
    simp [g, this]
  rw [hg0, hgr, fneg_zero, K.zero_add]

theorem exists_deltaOp_of_tensorProj_zero (K : FieldData) {r s : Nat} (M : Mat K r s)
    (hM : tensorProj K M = fun _ => K.zero) : ∃ N : Mat K r s, deltaOp K N = M := by
  by_cases hrs : r ≤ s
  · let S : Nat → Nat → K.F := fun k m =>
      finSumK K (fun i : Fin r =>
        if h : i.val < k ∧ i.val ≤ m ∧ m - i.val < s then
          M i ⟨m - i.val, h.2.2⟩
        else K.zero)
    refine ⟨fun a b => K.neg (S (a.val + 1) (a.val + b.val + 1)), ?_⟩
    funext a b
    unfold deltaOp
    have ht1 : (if h : 0 < a.val then K.neg (S ((a.val - 1) + 1) ((a.val - 1) + b.val + 1)) else K.zero) =
               K.neg (S a.val (a.val + b.val)) := by
      by_cases ha : 0 < a.val
      · simp only [ha, ↓reduceDIte]
        have h1 : a.val - 1 + 1 = a.val := by omega
        have h2 : a.val - 1 + b.val + 1 = a.val + b.val := by omega
        rw [h1, h2]
      · simp only [ha, ↓reduceDIte]
        have ha0 : a.val = 0 := by omega
        rw [ha0]
        have hs0 : S 0 (0 + b.val) = K.zero := by
          simp only [S]
          rw [finSumK_congr K (g := fun _ => K.zero) (fun i => by simp)]
          exact finSumK_zero K r
        rw [hs0, fneg_zero]
    have ht2 : K.neg (if h : 0 < b.val then K.neg (S (a.val + 1) (a.val + (b.val - 1) + 1)) else K.zero) =
               S (a.val + 1) (a.val + b.val) := by
      by_cases hb : 0 < b.val
      · simp only [hb, ↓reduceDIte, fneg_neg]
        have h2 : a.val + (b.val - 1) + 1 = a.val + b.val := by omega
        rw [h2]
      · simp only [hb, ↓reduceDIte, fneg_zero]
        have hb0 : b.val = 0 := by omega
        rw [hb0, Nat.add_zero]
        have hd : a.val < min r s := by omega
        have hproj := congrFun hM ⟨a.val, hd⟩
        unfold tensorProj at hproj
        symm
        rw [← hproj]
        apply finSumK_congr K
        intro i
        by_cases hi : i.val ≤ a.val
        · have hc : i.val < a.val + 1 ∧ i.val ≤ a.val + 0 ∧ a.val + 0 - i.val < s := by omega
          rw [dif_pos hc, dif_pos hi]
          exact congrArg (M i) (Fin.ext (by dsimp only; omega))
        · have hc : ¬ (i.val < a.val + 1 ∧ i.val ≤ a.val + 0 ∧ a.val + 0 - i.val < s) := by omega
          simp only [hi, hc, ↓reduceDIte]
    change K.add (if h : 0 < a.val then K.neg (S ((a.val - 1) + 1) ((a.val - 1) + b.val + 1)) else K.zero)
                 (K.neg (if h : 0 < b.val then K.neg (S (a.val + 1) (a.val + (b.val - 1) + 1)) else K.zero)) = M a b
    rw [ht1, ht2]
    simp only [S]
    rw [← finSumK_neg, ← finSumK_add, finSumK_single K a]
    · have hc1 : ¬ (a.val < a.val ∧ a.val ≤ a.val + b.val ∧ a.val + b.val - a.val < s) := by omega
      have hc2 : a.val < a.val + 1 ∧ a.val ≤ a.val + b.val ∧ a.val + b.val - a.val < s := by omega
      rw [dif_neg hc1, dif_pos hc2, fneg_zero, K.zero_add]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro i hi
      have hne : i.val ≠ a.val := fun h => hi (Fin.ext h)
      have hiff : (i.val < a.val ∧ i.val ≤ a.val + b.val ∧ a.val + b.val - i.val < s) ↔
                  (i.val < a.val + 1 ∧ i.val ≤ a.val + b.val ∧ a.val + b.val - i.val < s) := by omega
      by_cases hc : i.val < a.val ∧ i.val ≤ a.val + b.val ∧ a.val + b.val - i.val < s
      · have hc' : i.val < a.val + 1 ∧ i.val ≤ a.val + b.val ∧ a.val + b.val - i.val < s := hiff.mp hc
        rw [dif_pos hc, dif_pos hc', K.add_left_neg]
      · have hc' : ¬ (i.val < a.val + 1 ∧ i.val ≤ a.val + b.val ∧ a.val + b.val - i.val < s) := fun h => hc (hiff.mpr h)
        rw [dif_neg hc, dif_neg hc', fneg_zero, K.zero_add]
  · let T : Nat → Nat → K.F := fun k m =>
      finSumK K (fun j : Fin s =>
        if h : j.val < k ∧ j.val ≤ m ∧ m - j.val < r then
          M ⟨m - j.val, h.2.2⟩ j
        else K.zero)
    refine ⟨fun a b => T (b.val + 1) (a.val + b.val + 1), ?_⟩
    funext a b
    unfold deltaOp
    have ht1 : (if h : 0 < a.val then T (b.val + 1) ((a.val - 1) + b.val + 1) else K.zero) =
               T (b.val + 1) (a.val + b.val) := by
      by_cases ha : 0 < a.val
      · simp only [ha, ↓reduceDIte]
        have h2 : a.val - 1 + b.val + 1 = a.val + b.val := by omega
        rw [h2]
      · simp only [ha, ↓reduceDIte]
        have ha0 : a.val = 0 := by omega
        rw [ha0, Nat.zero_add]
        have hd : b.val < min r s := by omega
        have hproj := congrFun hM ⟨b.val, hd⟩
        unfold tensorProj at hproj
        symm
        rw [← hproj]
        let f : Nat → K.F := fun k =>
          if hk : k ≤ b.val then M ⟨k, by omega⟩ ⟨b.val - k, by omega⟩ else K.zero
        have hLHS : T (b.val + 1) b.val = finSumK K (fun j : Fin (b.val + 1) => f (b.val - j.val)) := by
          simp only [T]
          have hsub := finSumK_prefix_eq_sub K (m := b.val + 1) (n := s) (by omega)
            (fun j => if h : j < b.val + 1 ∧ j ≤ b.val ∧ b.val - j < r then M ⟨b.val - j, h.2.2⟩ ⟨j, by omega⟩ else K.zero)
            (fun k hk _ => by
              have : ¬ (k < b.val + 1 ∧ k ≤ b.val ∧ b.val - k < r) := by omega
              simp [this])
          have heq1 : finSumK K (fun j : Fin s =>
                if h : j.val < b.val + 1 ∧ j.val ≤ b.val ∧ b.val - j.val < r then M ⟨b.val - j.val, h.2.2⟩ j else K.zero) =
              finSumK K (fun j : Fin s =>
                if h : j.val < b.val + 1 ∧ j.val ≤ b.val ∧ b.val - j.val < r then M ⟨b.val - j.val, h.2.2⟩ ⟨j.val, by omega⟩ else K.zero) :=
            finSumK_congr K (fun j => rfl)
          rw [heq1, hsub]
          apply finSumK_congr K
          intro j
          have hc1 : j.val < b.val + 1 ∧ j.val ≤ b.val ∧ b.val - j.val < r := by omega
          have hc2 : b.val - j.val ≤ b.val := by omega
          rw [dif_pos hc1]
          simp only [f]
          rw [dif_pos hc2]
          exact congrArg (M _) (Fin.ext (by dsimp only; omega))
        have hRHS : finSumK K (fun i : Fin r =>
              if _ : i.val ≤ b.val then M i ⟨b.val - i.val, by omega⟩ else K.zero) =
            finSumK K (fun i : Fin (b.val + 1) => f i.val) := by
          have hsub := finSumK_prefix_eq_sub K (m := b.val + 1) (n := r) (by omega) f
            (fun k hk _ => by
              have : ¬ (k ≤ b.val) := by omega
              simp [f, this])
          exact hsub
        rw [hLHS, hRHS]
        exact finSumK_rev K (b.val + 1) f
    have ht2 : K.neg (if h : 0 < b.val then T ((b.val - 1) + 1) (a.val + (b.val - 1) + 1) else K.zero) =
               K.neg (T b.val (a.val + b.val)) := by
      by_cases hb : 0 < b.val
      · simp only [hb, ↓reduceDIte]
        have h1 : b.val - 1 + 1 = b.val := by omega
        have h2 : a.val + (b.val - 1) + 1 = a.val + b.val := by omega
        rw [h1, h2]
      · simp only [hb, ↓reduceDIte]
        have hb0 : b.val = 0 := by omega
        rw [hb0]
        have ht0 : T 0 (a.val + 0) = K.zero := by
          simp only [T]
          rw [finSumK_congr K (g := fun _ => K.zero) (fun j => by simp)]
          exact finSumK_zero K s
        rw [ht0]
    change K.add (if h : 0 < a.val then T (b.val + 1) ((a.val - 1) + b.val + 1) else K.zero)
                 (K.neg (if h : 0 < b.val then T ((b.val - 1) + 1) (a.val + (b.val - 1) + 1) else K.zero)) = M a b
    rw [ht1, ht2]
    simp only [T]
    rw [← finSumK_neg, ← finSumK_add, finSumK_single K b]
    · have hc1 : b.val < b.val + 1 ∧ b.val ≤ a.val + b.val ∧ a.val + b.val - b.val < r := by omega
      have hc2 : ¬ (b.val < b.val ∧ b.val ≤ a.val + b.val ∧ a.val + b.val - b.val < r) := by omega
      rw [dif_pos hc1, dif_neg hc2, fneg_zero, fadd_zero]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro j hj
      have hne : j.val ≠ b.val := fun h => hj (Fin.ext h)
      have hiff : (j.val < b.val + 1 ∧ j.val ≤ a.val + b.val ∧ a.val + b.val - j.val < r) ↔
                  (j.val < b.val ∧ j.val ≤ a.val + b.val ∧ a.val + b.val - j.val < r) := by omega
      by_cases hc : j.val < b.val ∧ j.val ≤ a.val + b.val ∧ a.val + b.val - j.val < r
      · have hc' : j.val < b.val + 1 ∧ j.val ≤ a.val + b.val ∧ a.val + b.val - j.val < r := hiff.mpr hc
        rw [dif_pos hc', dif_pos hc, fadd_right_neg]
      · have hc' : ¬ (j.val < b.val + 1 ∧ j.val ≤ a.val + b.val ∧ a.val + b.val - j.val < r) := fun h => hc (hiff.mp h)
        rw [dif_neg hc', dif_neg hc, fneg_zero, K.zero_add]

theorem tensorProj_shiftLeftMat (K : FieldData) {r s : Nat} (hr : 0 < r) (M : Mat K r s) :
    tensorProj K (shiftLeftMat K M) = shiftVec K (tensorProj K M) := by
  funext d
  unfold tensorProj shiftVec
  by_cases hd : 0 < d.val
  · simp only [hd, ↓reduceDIte]
    cases r with
    | zero => exact absurd hr (Nat.lt_irrefl 0)
    | succ r' =>
      change K.add (if _ : 0 ≤ d.val then shiftLeftMat K M ⟨0, _⟩ ⟨d.val - 0, _⟩ else K.zero)
                   (finSumK K (fun i : Fin r' =>
                     if _ : i.val + 1 ≤ d.val then shiftLeftMat K M ⟨i.val + 1, _⟩ ⟨d.val - (i.val + 1), _⟩ else K.zero)) =
             finSumK K (fun a : Fin (r' + 1) =>
               if _ : a.val ≤ d.val - 1 then M a ⟨d.val - 1 - a.val, _⟩ else K.zero)
      have h0 : (if _ : 0 ≤ d.val then shiftLeftMat K M ⟨0, Nat.zero_lt_succ r'⟩ ⟨d.val - 0, by omega⟩ else K.zero) = K.zero := by
        simp [shiftLeftMat]
      rw [h0, K.zero_add]
      rw [finSumK_succ_last K (fun a : Fin (r' + 1) =>
        if _ : a.val ≤ d.val - 1 then M a ⟨d.val - 1 - a.val, by omega⟩ else K.zero)]
      have hlast : (if _ : r' ≤ d.val - 1 then M ⟨r', Nat.lt_succ_self r'⟩ ⟨d.val - 1 - r', by omega⟩ else K.zero) = K.zero := by
        have : ¬ (r' ≤ d.val - 1) := by omega
        simp [this]
      rw [hlast, fadd_zero]
      apply finSumK_congr K
      intro i
      by_cases hi : i.val + 1 ≤ d.val
      · have hi' : i.val ≤ d.val - 1 := by omega
        simp only [hi, hi', ↓reduceDIte, shiftLeftMat, Nat.zero_lt_succ]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      · have hi' : ¬ (i.val ≤ d.val - 1) := by omega
        simp only [hi, hi', ↓reduceDIte]
  · simp only [hd, ↓reduceDIte]
    have hd0 : d.val = 0 := by omega
    rw [finSumK_congr K (g := fun _ => K.zero)]
    · exact finSumK_zero K r
    · intro a
      by_cases ha : a.val ≤ d.val
      · have ha0 : a.val = 0 := by omega
        rw [dif_pos ha]
        simp only [shiftLeftMat, ha0, Nat.lt_irrefl, ↓reduceDIte]
      · simp only [ha, ↓reduceDIte]

theorem torEmbed_inj (K : FieldData) {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    (c₁ c₂ : Fin (min r s) → K.F) (h : torEmbed K c₁ = torEmbed K c₂) : c₁ = c₂ := by
  funext d
  by_cases hrs : r ≤ s
  · have hval := congrFun (congrFun h ⟨d.val, by omega⟩) ⟨s - 1, by omega⟩
    unfold torEmbed at hval
    have h1 : r + s ≤ d.val + (s - 1) + 1 + min r s := by omega
    have h2 : d.val + (s - 1) + 1 + min r s - (r + s) < min r s := by omega
    simp only [h1, h2, ↓reduceDIte] at hval
    have heq : (⟨d.val + (s - 1) + 1 + min r s - (r + s), h2⟩ : Fin (min r s)) = d :=
      Fin.ext (by dsimp only; omega)
    rw [heq] at hval
    exact hval
  · have hval := congrFun (congrFun h ⟨r - 1, by omega⟩) ⟨d.val, by omega⟩
    unfold torEmbed at hval
    have h1 : r + s ≤ (r - 1) + d.val + 1 + min r s := by omega
    have h2 : (r - 1) + d.val + 1 + min r s - (r + s) < min r s := by omega
    simp only [h1, h2, ↓reduceDIte] at hval
    have heq : (⟨(r - 1) + d.val + 1 + min r s - (r + s), h2⟩ : Fin (min r s)) = d :=
      Fin.ext (by dsimp only; omega)
    rw [heq] at hval
    exact hval

theorem deltaOp_torEmbed (K : FieldData) {r s : Nat} (c : Fin (min r s) → K.F) :
    deltaOp K (torEmbed K c) = fun _ _ => K.zero := by
  funext a b
  unfold deltaOp
  by_cases ha : 0 < a.val
  · by_cases hb : 0 < b.val
    · simp only [ha, hb, ↓reduceDIte, torEmbed]
      have hsum : a.val - 1 + b.val + 1 + min r s = a.val + (b.val - 1) + 1 + min r s := by omega
      rw [hsum, fadd_right_neg]
    · simp only [ha, hb, ↓reduceDIte, fneg_zero, fadd_zero, torEmbed]
      have hb0 : b.val = 0 := by omega
      have hlt : ¬ (r + s ≤ a.val - 1 + b.val + 1 + min r s) := by omega
      simp only [hlt, ↓reduceDIte]
  · by_cases hb : 0 < b.val
    · simp only [ha, hb, ↓reduceDIte, K.zero_add, torEmbed]
      have ha0 : a.val = 0 := by omega
      have hlt : ¬ (r + s ≤ a.val + (b.val - 1) + 1 + min r s) := by omega
      simp only [hlt, ↓reduceDIte, fneg_zero]
    · simp only [ha, hb, ↓reduceDIte, fneg_zero, K.zero_add]

theorem exists_torEmbed_of_deltaOp_zero (K : FieldData) {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    (M : Mat K r s) (hM : deltaOp K M = fun _ _ => K.zero) :
    ∃ c : Fin (min r s) → K.F, torEmbed K c = M := by
  have hstep : ∀ (a : Fin r) (b : Fin s),
      (if _ : 0 < a.val then M ⟨a.val - 1, by omega⟩ b else K.zero) =
      (if _ : 0 < b.val then M a ⟨b.val - 1, by omega⟩ else K.zero) := by
    intro a b
    have h := congrFun (congrFun hM a) b
    exact (fadd_neg_eq_zero_iff K _ _).mp h
  have hdiag_step : ∀ (a : Nat) (b : Nat) (ha : a + 1 < r) (hb : b + 1 < s),
      M ⟨a, by omega⟩ ⟨b + 1, hb⟩ = M ⟨a + 1, ha⟩ ⟨b, by omega⟩ := by
    intro a b ha hb
    have h := hstep ⟨a + 1, ha⟩ ⟨b + 1, hb⟩
    simp only [Nat.zero_lt_succ, ↓reduceDIte] at h
    exact h
  have hdiag_le : ∀ (k : Nat) (a : Nat) (b : Nat) (ha : a + k < r) (hb : b + k < s),
      M ⟨a, by omega⟩ ⟨b + k, hb⟩ = M ⟨a + k, ha⟩ ⟨b, by omega⟩ := by
    intro k
    induction k with
    | zero => intro a b _ _; rfl
    | succ k ih =>
      intro a b ha hb
      have h1 : M ⟨a, by omega⟩ ⟨b + (k + 1), hb⟩ = M ⟨a + 1, by omega⟩ ⟨b + k, by omega⟩ :=
        hdiag_step a (b + k) (by omega) hb
      have h2 : M ⟨a + 1, by omega⟩ ⟨b + k, by omega⟩ = M ⟨a + 1 + k, by omega⟩ ⟨b, by omega⟩ :=
        ih (a + 1) b (by omega) (by omega)
      rw [h1, h2]
      congr 1
      exact Fin.ext (by dsimp only; omega)
  have hdiag : ∀ (a₁ a₂ : Fin r) (b₁ b₂ : Fin s),
      a₁.val + b₁.val = a₂.val + b₂.val → M a₁ b₁ = M a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ heq
    by_cases hle : a₁.val ≤ a₂.val
    · have h := hdiag_le (a₂.val - a₁.val) a₁.val b₂.val (by omega) (by omega)
      have ha1 : (⟨a₁.val, by omega⟩ : Fin r) = a₁ := Fin.ext rfl
      have hb1 : (⟨b₂.val + (a₂.val - a₁.val), by omega⟩ : Fin s) = b₁ := Fin.ext (by dsimp only; omega)
      have ha2 : (⟨a₁.val + (a₂.val - a₁.val), by omega⟩ : Fin r) = a₂ := Fin.ext (by dsimp only; omega)
      have hb2 : (⟨b₂.val, by omega⟩ : Fin s) = b₂ := Fin.ext rfl
      rw [ha1, hb1, ha2, hb2] at h
      exact h
    · have h := hdiag_le (a₁.val - a₂.val) a₂.val b₁.val (by omega) (by omega)
      have ha2 : (⟨a₂.val, by omega⟩ : Fin r) = a₂ := Fin.ext rfl
      have hb2 : (⟨b₁.val + (a₁.val - a₂.val), by omega⟩ : Fin s) = b₂ := Fin.ext (by dsimp only; omega)
      have ha1 : (⟨a₂.val + (a₁.val - a₂.val), by omega⟩ : Fin r) = a₁ := Fin.ext (by dsimp only; omega)
      have hb1 : (⟨b₁.val, by omega⟩ : Fin s) = b₁ := Fin.ext rfl
      rw [ha2, hb2, ha1, hb1] at h
      exact h.symm
  let c : Fin (min r s) → K.F := fun d =>
    if _ : r ≤ s then M ⟨d.val, by omega⟩ ⟨s - 1, by omega⟩
    else M ⟨r - 1, by omega⟩ ⟨d.val, by omega⟩
  refine ⟨c, ?_⟩
  funext a b
  unfold torEmbed
  by_cases h1 : r + s ≤ a.val + b.val + 1 + min r s
  · have h2 : a.val + b.val + 1 + min r s - (r + s) < min r s := by omega
    simp only [h1, h2, ↓reduceDIte, c]
    by_cases hrs : r ≤ s
    · simp only [hrs, ↓reduceDIte]
      exact hdiag _ a _ b (by dsimp only; omega)
    · simp only [hrs, ↓reduceDIte]
      exact hdiag _ a _ b (by dsimp only; omega)
  · simp only [h1, ↓reduceDIte]
    by_cases hrs : r ≤ s
    · have hlt : a.val + b.val + 1 < s := by omega
      have h0 := hstep ⟨0, hr⟩ ⟨a.val + b.val + 1, hlt⟩
      simp only [Nat.lt_irrefl, Nat.zero_lt_succ, ↓reduceDIte] at h0
      rw [h0]
      exact hdiag ⟨0, hr⟩ a ⟨a.val + b.val, by omega⟩ b (by dsimp only; omega)
    · have hlt : a.val + b.val + 1 < r := by omega
      have h0 := hstep ⟨a.val + b.val + 1, hlt⟩ ⟨0, hs⟩
      simp only [Nat.lt_irrefl, Nat.zero_lt_succ, ↓reduceDIte] at h0
      rw [← h0]
      exact hdiag ⟨a.val + b.val, by omega⟩ a ⟨0, hs⟩ b (by dsimp only; omega)

theorem shiftLeftMat_torEmbed (K : FieldData) {r s : Nat} (c : Fin (min r s) → K.F) :
    shiftLeftMat K (torEmbed K c) = torEmbed K (shiftVec K c) := by
  funext a b
  unfold shiftLeftMat torEmbed shiftVec
  by_cases ha : 0 < a.val
  · simp only [ha, ↓reduceDIte]
    by_cases h1 : r + s ≤ a.val + b.val + 1 + min r s
    · have h2 : a.val + b.val + 1 + min r s - (r + s) < min r s := by omega
      simp only [h1, h2, ↓reduceDIte]
      by_cases hd0 : 0 < a.val + b.val + 1 + min r s - (r + s)
      · have h1' : r + s ≤ a.val - 1 + b.val + 1 + min r s := by omega
        have h2' : a.val - 1 + b.val + 1 + min r s - (r + s) < min r s := by omega
        simp only [hd0, h1', h2', ↓reduceDIte]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      · have h1' : ¬ (r + s ≤ a.val - 1 + b.val + 1 + min r s) := by omega
        simp only [hd0, h1', ↓reduceDIte]
    · have h1' : ¬ (r + s ≤ a.val - 1 + b.val + 1 + min r s) := by omega
      simp only [h1, h1', ↓reduceDIte]
  · simp only [ha, ↓reduceDIte]
    have ha0 : a.val = 0 := by omega
    by_cases h1 : r + s ≤ a.val + b.val + 1 + min r s
    · have h2 : a.val + b.val + 1 + min r s - (r + s) < min r s := by omega
      have hd0 : ¬ (0 < a.val + b.val + 1 + min r s - (r + s)) := by omega
      simp only [h1, h2, hd0, ↓reduceDIte]
    · simp only [h1, ↓reduceDIte]

end TorsionModuleIdent


section TensorCombinators

def prodCouple {K : FieldData} {E F : Bool → Type}
    (C : ExactCouple K E) (A : ExactCouple K F) :
    ExactCouple K (fun b => E b × F b) where
  D b := C.D b × A.D b
  vecD b := prodKVec (C.vecD b) (A.vecD b)
  vecE b := prodKVec (C.vecE b) (A.vecE b)
  i b := {
    toFun := fun x => ((C.i b).toFun x.1, (A.i b).toFun x.2)
    map_add := fun x y => Prod.ext ((C.i b).map_add x.1 y.1) ((A.i b).map_add x.2 y.2)
    map_smul := fun c x => Prod.ext ((C.i b).map_smul c x.1) ((A.i b).map_smul c x.2)
  }
  j b := {
    toFun := fun x => ((C.j b).toFun x.1, (A.j b).toFun x.2)
    map_add := fun x y => Prod.ext ((C.j b).map_add x.1 y.1) ((A.j b).map_add x.2 y.2)
    map_smul := fun c x => Prod.ext ((C.j b).map_smul c x.1) ((A.j b).map_smul c x.2)
  }
  k b := {
    toFun := fun e => ((C.k b).toFun e.1, (A.k b).toFun e.2)
    map_add := fun x y => Prod.ext ((C.k b).map_add x.1 y.1) ((A.k b).map_add x.2 y.2)
    map_smul := fun c x => Prod.ext ((C.k b).map_smul c x.1) ((A.k b).map_smul c x.2)
  }
  exact_ij b x := by
    constructor
    · intro h
      have h1 : (C.j b).toFun x.1 = (C.vecE b).zero := congrArg Prod.fst h
      have h2 : (A.j b).toFun x.2 = (A.vecE b).zero := congrArg Prod.snd h
      rcases (C.exact_ij b x.1).mp h1 with ⟨y1, hy1⟩
      rcases (A.exact_ij b x.2).mp h2 with ⟨y2, hy2⟩
      exact ⟨(y1, y2), Prod.ext hy1 hy2⟩
    · rintro ⟨⟨y1, y2⟩, hy⟩
      exact Prod.ext ((C.exact_ij b x.1).mpr ⟨y1, congrArg Prod.fst hy⟩)
                     ((A.exact_ij b x.2).mpr ⟨y2, congrArg Prod.snd hy⟩)
  exact_jk b e := by
    constructor
    · intro h
      have h1 : (C.k b).toFun e.1 = (C.vecD (!b)).zero := congrArg Prod.fst h
      have h2 : (A.k b).toFun e.2 = (A.vecD (!b)).zero := congrArg Prod.snd h
      rcases (C.exact_jk b e.1).mp h1 with ⟨x1, hx1⟩
      rcases (A.exact_jk b e.2).mp h2 with ⟨x2, hx2⟩
      exact ⟨(x1, x2), Prod.ext hx1 hx2⟩
    · rintro ⟨⟨x1, x2⟩, hx⟩
      exact Prod.ext ((C.exact_jk b e.1).mpr ⟨x1, congrArg Prod.fst hx⟩)
                     ((A.exact_jk b e.2).mpr ⟨x2, congrArg Prod.snd hx⟩)
  exact_ki b x := by
    constructor
    · intro h
      have h1 : (C.i (!b)).toFun x.1 = (C.vecD (!b)).zero := congrArg Prod.fst h
      have h2 : (A.i (!b)).toFun x.2 = (A.vecD (!b)).zero := congrArg Prod.snd h
      rcases (C.exact_ki b x.1).mp h1 with ⟨e1, he1⟩
      rcases (A.exact_ki b x.2).mp h2 with ⟨e2, he2⟩
      exact ⟨(e1, e2), Prod.ext he1 he2⟩
    · rintro ⟨⟨e1, e2⟩, he⟩
      exact Prod.ext ((C.exact_ki b x.1).mpr ⟨e1, congrArg Prod.fst he⟩)
                     ((A.exact_ki b x.2).mpr ⟨e2, congrArg Prod.snd he⟩)

theorem iterEndo_prodCouple {K : FieldData} {E F : Bool → Type}
    (C : ExactCouple K E) (A : ExactCouple K F) (b : Bool) :
    ∀ (r : Nat) (x : C.D b × A.D b),
      iterEndo ((prodCouple C A).i b).toFun r x =
      (iterEndo (C.i b).toFun r x.1, iterEndo (A.i b).toFun r x.2)
  | 0, _ => rfl
  | r + 1, x => by
    change (((C.i b).toFun (iterEndo ((prodCouple C A).i b).toFun r x).1),
            ((A.i b).toFun (iterEndo ((prodCouple C A).i b).toFun r x).2)) = _
    rw [iterEndo_prodCouple C A b r x]
    rfl

theorem isCycle_prodCouple {K : FieldData} {E F : Bool → Type}
    (C : ExactCouple K E) (A : ExactCouple K F) (r : Nat) (b : Bool) (e : E b) (f : F b) :
    IsCycle (prodCouple C A) r b (e, f) ↔ IsCycle C r b e ∧ IsCycle A r b f := by
  constructor
  · rintro ⟨⟨x1, x2⟩, hx⟩
    rw [iterEndo_prodCouple] at hx
    exact ⟨⟨x1, congrArg Prod.fst hx⟩, ⟨x2, congrArg Prod.snd hx⟩⟩
  · rintro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
    refine ⟨(x1, x2), ?_⟩
    rw [iterEndo_prodCouple]
    exact Prod.ext hx1 hx2

theorem isBoundary_prodCouple {K : FieldData} {E F : Bool → Type}
    (C : ExactCouple K E) (A : ExactCouple K F) (r : Nat) (b : Bool) (e : E b) (f : F b) :
    IsBoundary (prodCouple C A) r b (e, f) ↔ IsBoundary C r b e ∧ IsBoundary A r b f := by
  constructor
  · rintro ⟨⟨x1, x2⟩, hx1, hx2⟩
    rw [iterEndo_prodCouple] at hx1
    exact ⟨⟨x1, congrArg Prod.fst hx1, congrArg Prod.fst hx2⟩,
           ⟨x2, congrArg Prod.snd hx1, congrArg Prod.snd hx2⟩⟩
  · rintro ⟨⟨x1, hx1a, hx1b⟩, ⟨x2, hx2a, hx2b⟩⟩
    refine ⟨(x1, x2), ?_, Prod.ext hx1b hx2b⟩
    rw [iterEndo_prodCouple]
    exact Prod.ext hx1a hx2a

theorem pageDiffRel_prodCouple {K : FieldData} {E F : Bool → Type}
    (C : ExactCouple K E) (A : ExactCouple K F) (r : Nat) (b : Bool)
    (e : E b) (f : F b) (e' : E (!b)) (f' : F (!b)) :
    PageDiffRel (prodCouple C A) r b (e, f) (e', f') ↔
      PageDiffRel C r b e e' ∧ PageDiffRel A r b f f' := by
  constructor
  · rintro ⟨⟨x1, x2⟩, hx1, hx2⟩
    rw [iterEndo_prodCouple] at hx1
    have hb := (isBoundary_prodCouple C A r (!b) _ _).mp hx2
    exact ⟨⟨x1, congrArg Prod.fst hx1, hb.1⟩, ⟨x2, congrArg Prod.snd hx1, hb.2⟩⟩
  · rintro ⟨⟨x1, hx1, hb1⟩, ⟨x2, hx2, hb2⟩⟩
    refine ⟨(x1, x2), ?_, (isBoundary_prodCouple C A r (!b) _ _).mpr ⟨hb1, hb2⟩⟩
    rw [iterEndo_prodCouple]
    exact Prod.ext hx1 hx2

def transportCouple {K : FieldData} {E E' : Bool → Type}
    (C : ExactCouple K E) (vecE' : ∀ b, KVec K (E' b))
    (φ : ∀ b, Equiv (E' b) (E b))
    (hadd : ∀ b x y, φ b ((vecE' b).add x y) = (C.vecE b).add (φ b x) (φ b y))
    (hsmul : ∀ b a x, φ b ((vecE' b).smul a x) = (C.vecE b).smul a (φ b x)) :
    ExactCouple K E' where
  D := C.D
  vecD := C.vecD
  vecE := vecE'
  i := C.i
  j b := {
    toFun := fun x => (φ b).symm ((C.j b).toFun x)
    map_add := fun x y => by
      apply (φ b).injective
      rw [hadd, (φ b).apply_symm_apply, (φ b).apply_symm_apply, (φ b).apply_symm_apply, (C.j b).map_add]
    map_smul := fun a x => by
      apply (φ b).injective
      rw [hsmul, (φ b).apply_symm_apply, (φ b).apply_symm_apply, (C.j b).map_smul]
  }
  k b := {
    toFun := fun e => (C.k b).toFun (φ b e)
    map_add := fun x y => by rw [hadd, (C.k b).map_add]
    map_smul := fun a x => by rw [hsmul, (C.k b).map_smul]
  }
  exact_ij b x := by
    have hzero : φ b (vecE' b).zero = (C.vecE b).zero := by
      have h := hsmul b K.zero (vecE' b).zero
      rw [vzero_smul, vzero_smul] at h
      exact h
    constructor
    · intro h
      have h' : (C.j b).toFun x = (C.vecE b).zero := by
        have h1 := congrArg (φ b) h
        rw [(φ b).apply_symm_apply, hzero] at h1
        exact h1
      exact (C.exact_ij b x).mp h'
    · intro h
      apply (φ b).injective
      rw [(φ b).apply_symm_apply, hzero]
      exact (C.exact_ij b x).mpr h
  exact_jk b e := by
    constructor
    · intro h
      rcases (C.exact_jk b (φ b e)).mp h with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      apply (φ b).injective
      rw [(φ b).apply_symm_apply, hx]
    · rintro ⟨x, hx⟩
      apply (C.exact_jk b (φ b e)).mpr
      refine ⟨x, ?_⟩
      have h1 := congrArg (φ b) hx
      rw [(φ b).apply_symm_apply] at h1
      exact h1
  exact_ki b x := by
    constructor
    · intro h
      rcases (C.exact_ki b x).mp h with ⟨e, he⟩
      exact ⟨(φ b).symm e, by change (C.k b).toFun (φ b ((φ b).symm e)) = x; rw [(φ b).apply_symm_apply, he]⟩
    · rintro ⟨e, he⟩
      exact (C.exact_ki b x).mpr ⟨φ b e, he⟩

theorem isCycle_transportCouple {K : FieldData} {E E' : Bool → Type}
    (C : ExactCouple K E) (vecE' : ∀ b, KVec K (E' b))
    (φ : ∀ b, Equiv (E' b) (E b))
    (hadd : ∀ b x y, φ b ((vecE' b).add x y) = (C.vecE b).add (φ b x) (φ b y))
    (hsmul : ∀ b a x, φ b ((vecE' b).smul a x) = (C.vecE b).smul a (φ b x))
    (r : Nat) (b : Bool) (e : E' b) :
    IsCycle (transportCouple C vecE' φ hadd hsmul) r b e ↔ IsCycle C r b (φ b e) := Iff.rfl

theorem isBoundary_transportCouple {K : FieldData} {E E' : Bool → Type}
    (C : ExactCouple K E) (vecE' : ∀ b, KVec K (E' b))
    (φ : ∀ b, Equiv (E' b) (E b))
    (hadd : ∀ b x y, φ b ((vecE' b).add x y) = (C.vecE b).add (φ b x) (φ b y))
    (hsmul : ∀ b a x, φ b ((vecE' b).smul a x) = (C.vecE b).smul a (φ b x))
    (r : Nat) (b : Bool) (e : E' b) :
    IsBoundary (transportCouple C vecE' φ hadd hsmul) r b e ↔ IsBoundary C r b (φ b e) := by
  constructor
  · rintro ⟨x, hx1, hx2⟩
    refine ⟨x, hx1, ?_⟩
    have h : φ b ((φ b).symm ((C.j b).toFun x)) = φ b e := congrArg (φ b) hx2
    rw [(φ b).apply_symm_apply] at h
    exact h
  · rintro ⟨x, hx1, hx2⟩
    refine ⟨x, hx1, ?_⟩
    apply (φ b).injective
    change φ b ((φ b).symm ((C.j b).toFun x)) = φ b e
    rw [(φ b).apply_symm_apply, hx2]

theorem pageDiffRel_transportCouple {K : FieldData} {E E' : Bool → Type}
    (C : ExactCouple K E) (vecE' : ∀ b, KVec K (E' b))
    (φ : ∀ b, Equiv (E' b) (E b))
    (hadd : ∀ b x y, φ b ((vecE' b).add x y) = (C.vecE b).add (φ b x) (φ b y))
    (hsmul : ∀ b a x, φ b ((vecE' b).smul a x) = (C.vecE b).smul a (φ b x))
    (r : Nat) (b : Bool) (e : E' b) (e' : E' (!b)) :
    PageDiffRel (transportCouple C vecE' φ hadd hsmul) r b e e' ↔
      PageDiffRel C r b (φ b e) (φ (!b) e') := by
  have hneg : ∀ c x, φ c ((vecE' c).neg x) = (C.vecE c).neg (φ c x) := by
    intro c x
    rw [← vneg_one_smul (vecE' c), hsmul, vneg_one_smul (C.vecE c)]
  constructor
  · rintro ⟨x, hx1, hx2⟩
    refine ⟨x, hx1, ?_⟩
    have hb := (isBoundary_transportCouple C vecE' φ hadd hsmul r (!b) _).mp hx2
    change IsBoundary C r (!b) (φ (!b) ((vecE' (!b)).add e' ((vecE' (!b)).neg ((φ (!b)).symm ((C.j (!b)).toFun x))))) at hb
    rw [hadd, hneg, (φ (!b)).apply_symm_apply] at hb
    exact hb
  · rintro ⟨x, hx1, hx2⟩
    refine ⟨x, hx1, ?_⟩
    apply (isBoundary_transportCouple C vecE' φ hadd hsmul r (!b) _).mpr
    change IsBoundary C r (!b) (φ (!b) ((vecE' (!b)).add e' ((vecE' (!b)).neg ((φ (!b)).symm ((C.j (!b)).toFun x)))))
    rw [hadd, hneg, (φ (!b)).apply_symm_apply]
    exact hx2

def evecSplitEquiv (K : FieldData) (m n : Nat) :
    Equiv (EVec K (m + n)) (EVec K m × EVec K n) where
  toFun u := (fun i => u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩,
              fun j => u ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)
  invFun p := fun a =>
    if h : a.val < m then p.1 ⟨a.val, h⟩
    else p.2 ⟨a.val - m, by omega⟩
  left_inv u := by
    funext a
    by_cases h : a.val < m
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp only; omega)
  right_inv p := by
    apply Prod.ext
    · funext i
      simp only [i.isLt, ↓reduceDIte]
    · funext j
      have h : ¬ (m + j.val < m) := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

def evecCastEquiv (K : FieldData) {m n : Nat} (h : m = n) :
    Equiv (EVec K m) (EVec K n) where
  toFun u i := u ⟨i.val, h ▸ i.isLt⟩
  invFun v j := v ⟨j.val, h.symm ▸ j.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def matRowSplitEquiv (K : FieldData) (m₁ m₂ n : Nat) :
    Equiv (Mat K (m₁ + m₂) n) (Mat K m₁ n × Mat K m₂ n) where
  toFun M := (fun i j => M ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m₁ m₂)⟩ j,
              fun i j => M ⟨m₁ + i.val, Nat.add_lt_add_left i.isLt m₁⟩ j)
  invFun P := fun a b =>
    if h : a.val < m₁ then P.1 ⟨a.val, h⟩ b
    else P.2 ⟨a.val - m₁, by omega⟩ b
  left_inv M := by
    funext a b
    by_cases h : a.val < m₁
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      exact congrArg (fun x => M x b) (Fin.ext (by dsimp only; omega))
  right_inv P := by
    apply Prod.ext
    · funext i j
      simp only [i.isLt, ↓reduceDIte]
    · funext i j
      have h : ¬ (m₁ + i.val < m₁) := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg (fun x => P.2 x j) (Fin.ext (by dsimp only; omega))

def matColSplitEquiv (K : FieldData) (m n₁ n₂ : Nat) :
    Equiv (Mat K m (n₁ + n₂)) (Mat K m n₁ × Mat K m n₂) where
  toFun M := (fun i j => M i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n₁ n₂)⟩,
              fun i j => M i ⟨n₁ + j.val, Nat.add_lt_add_left j.isLt n₁⟩)
  invFun P := fun a b =>
    if h : b.val < n₁ then P.1 a ⟨b.val, h⟩
    else P.2 a ⟨b.val - n₁, by omega⟩
  left_inv M := by
    funext a b
    by_cases h : b.val < n₁
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      exact congrArg (M a) (Fin.ext (by dsimp only; omega))
  right_inv P := by
    apply Prod.ext
    · funext i j
      simp only [j.isLt, ↓reduceDIte]
    · funext i j
      have h : ¬ (n₁ + j.val < n₁) := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg (P.2 i) (Fin.ext (by dsimp only; omega))

def gradedRowSplitEquiv (K : FieldData) (n₁ n₁' n₂ : Bool → Nat) (b : Bool) :
    Equiv (GradedTensor K (fun c => n₁ c + n₁' c) n₂ b)
          (GradedTensor K n₁ n₂ b × GradedTensor K n₁' n₂ b) where
  toFun x :=
    (((matRowSplitEquiv K (n₁ false) (n₁' false) (n₂ b) x.1).1,
      (matRowSplitEquiv K (n₁ true) (n₁' true) (n₂ (!b)) x.2).1),
     ((matRowSplitEquiv K (n₁ false) (n₁' false) (n₂ b) x.1).2,
      (matRowSplitEquiv K (n₁ true) (n₁' true) (n₂ (!b)) x.2).2))
  invFun p :=
    ((matRowSplitEquiv K (n₁ false) (n₁' false) (n₂ b)).symm (p.1.1, p.2.1),
     (matRowSplitEquiv K (n₁ true) (n₁' true) (n₂ (!b))).symm (p.1.2, p.2.2))
  left_inv x := Prod.ext ((matRowSplitEquiv K _ _ _).left_inv x.1)
                         ((matRowSplitEquiv K _ _ _).left_inv x.2)
  right_inv p := by
    dsimp only
    rw [(matRowSplitEquiv K (n₁ false) (n₁' false) (n₂ b)).apply_symm_apply,
        (matRowSplitEquiv K (n₁ true) (n₁' true) (n₂ (!b))).apply_symm_apply]

def gradedColSplitEquiv (K : FieldData) (n₁ n₂ n₂' : Bool → Nat) (b : Bool) :
    Equiv (GradedTensor K n₁ (fun c => n₂ c + n₂' c) b)
          (GradedTensor K n₁ n₂ b × GradedTensor K n₁ n₂' b) where
  toFun x :=
    (((matColSplitEquiv K (n₁ false) (n₂ b) (n₂' b) x.1).1,
      (matColSplitEquiv K (n₁ true) (n₂ (!b)) (n₂' (!b)) x.2).1),
     ((matColSplitEquiv K (n₁ false) (n₂ b) (n₂' b) x.1).2,
      (matColSplitEquiv K (n₁ true) (n₂ (!b)) (n₂' (!b)) x.2).2))
  invFun p :=
    ((matColSplitEquiv K (n₁ false) (n₂ b) (n₂' b)).symm (p.1.1, p.2.1),
     (matColSplitEquiv K (n₁ true) (n₂ (!b)) (n₂' (!b))).symm (p.1.2, p.2.2))
  left_inv x := Prod.ext ((matColSplitEquiv K _ _ _).left_inv x.1)
                         ((matColSplitEquiv K _ _ _).left_inv x.2)
  right_inv p := by
    dsimp only
    rw [(matColSplitEquiv K (n₁ false) (n₂ b) (n₂' b)).apply_symm_apply,
        (matColSplitEquiv K (n₁ true) (n₂ (!b)) (n₂' (!b))).apply_symm_apply]

def zeroEVecCouple (K : FieldData) : ExactCouple K (fun _ => EVec K 0) where
  D _ := Unit
  vecD _ := unitKVec K
  vecE _ := evecKVec K 0
  i _ := { toFun := fun _ => (), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  j _ := { toFun := fun _ a => Fin.elim0 a,
           map_add := fun _ _ => funext fun a => Fin.elim0 a,
           map_smul := fun _ _ => funext fun a => Fin.elim0 a }
  k _ := { toFun := fun _ => (), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  exact_ij _ _ := ⟨fun _ => ⟨(), rfl⟩, fun _ => funext fun a => Fin.elim0 a⟩
  exact_jk _ _ := ⟨fun _ => ⟨(), funext fun a => Fin.elim0 a⟩, fun _ => rfl⟩
  exact_ki _ _ := ⟨fun _ => ⟨fun a => Fin.elim0 a, rfl⟩, fun _ => rfl⟩

def sumEVecCouple {K : FieldData} {n₁ n₂ : Bool → Nat}
    (C₁ : ExactCouple K (fun b => EVec K (n₁ b)))
    (C₂ : ExactCouple K (fun b => EVec K (n₂ b)))
    (h1 : C₁.vecE = fun b => evecKVec K (n₁ b))
    (h2 : C₂.vecE = fun b => evecKVec K (n₂ b)) :
    ExactCouple K (fun b => EVec K (n₁ b + n₂ b)) :=
  transportCouple (prodCouple C₁ C₂)
    (fun b => evecKVec K (n₁ b + n₂ b))
    (fun b => evecSplitEquiv K (n₁ b) (n₂ b))
    (fun b _ _ => by
      have h1b := congrFun h1 b
      have h2b := congrFun h2 b
      change (evecSplitEquiv K (n₁ b) (n₂ b) (evecAdd K _ _)) =
             ((C₁.vecE b).add _ _, (C₂.vecE b).add _ _)
      rw [h1b, h2b]
      rfl)
    (fun b _ _ => by
      have h1b := congrFun h1 b
      have h2b := congrFun h2 b
      change (evecSplitEquiv K (n₁ b) (n₂ b) (evecSmul K _ _)) =
             ((C₁.vecE b).smul _ _, (C₂.vecE b).smul _ _)
      rw [h1b, h2b]
      rfl)

def TensorSpec (K : FieldData) {n₁ n₂ : Bool → Nat}
    (p₁ p₂ : Nat → Bool → Nat)
    (C₁ : ExactCouple K (fun b => EVec K (n₁ b)))
    (C₂ : ExactCouple K (fun b => EVec K (n₂ b)))
    (C₁₂ : ExactCouple K (fun b => GradedTensor K n₁ n₂ b)) : Prop :=
  C₁.vecE = (fun b => evecKVec K (n₁ b)) ∧
  C₂.vecE = (fun b => evecKVec K (n₂ b)) ∧
  C₁₂.vecE = (fun b => gradedKVec K n₁ n₂ b) ∧
  (∀ (r : Nat) (b : Bool),
    let kDim := p₁ r false * p₂ r b + p₁ r true * p₂ r (!b)
    (∃ (rep : EVec K kDim → GradedTensor K n₁ n₂ b)
       (proj : GradedTensor K n₁ n₂ b → EVec K kDim),
      (∀ v, IsCycle C₁₂ r b (rep v)) ∧
      (∀ e, IsBoundary C₁₂ r b e → proj e = fun _ => K.zero) ∧
      (∀ v, proj (rep v) = v) ∧
      (∀ e, IsCycle C₁₂ r b e →
        IsBoundary C₁₂ r b ((C₁₂.vecE b).add e ((C₁₂.vecE b).neg (rep (proj e)))))) ∧
    (∀ (p q : Bool) (u : EVec K (n₁ p)) (v : EVec K (n₂ q)),
      (IsCycle C₁ r p u → IsCycle C₂ r q v →
        IsCycle C₁₂ r (xor p q) (pureGraded K p q u v)) ∧
      ((IsBoundary C₁ r p u ∧ IsCycle C₂ r q v) ∨
       (IsCycle C₁ r p u ∧ IsBoundary C₂ r q v) →
        IsBoundary C₁₂ r (xor p q) (pureGraded K p q u v)) ∧
      (∀ (u' : EVec K (n₁ (!p))) (v' : EVec K (n₂ (!q))),
        PageDiffRel C₁ r p u u' → PageDiffRel C₂ r q v v' →
        PageDiffRel C₁₂ r (xor p q) (pureGraded K p q u v)
          (gradedAdd K (pureGradedLeft K p q u' v)
            (gradedSmul K (koszulSign K p) (pureGradedRight K p q u v'))))))

def zeroGradedCouple (K : FieldData) {n₁ n₂ : Bool → Nat}
    (hzero : ∀ b (x : GradedTensor K n₁ n₂ b), x = (gradedKVec K n₁ n₂ b).zero) :
    ExactCouple K (fun b => GradedTensor K n₁ n₂ b) where
  D _ := Unit
  vecD _ := unitKVec K
  vecE b := gradedKVec K n₁ n₂ b
  i _ := { toFun := fun _ => (), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  j b := { toFun := fun _ => (gradedKVec K n₁ n₂ b).zero,
           map_add := fun _ _ => ((gradedKVec K n₁ n₂ b).zero_add _).symm,
           map_smul := fun a _ => (vsmul_zero (gradedKVec K n₁ n₂ b) a).symm }
  k _ := { toFun := fun _ => (), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  exact_ij _ _ := ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_jk b e := ⟨fun _ => ⟨(), (hzero b e).symm⟩, fun _ => rfl⟩
  exact_ki b _ := ⟨fun _ => ⟨(gradedKVec K n₁ n₂ b).zero, rfl⟩, fun _ => rfl⟩

theorem zeroLeftTensorSpec (K : FieldData) {n₂ : Bool → Nat} (p₂ : Nat → Bool → Nat)
    (C₂ : ExactCouple K (fun b => EVec K (n₂ b)))
    (hC₂ : C₂.vecE = fun b => evecKVec K (n₂ b)) :
    ∃ C₁₂ : ExactCouple K (fun b => GradedTensor K (fun _ => 0) n₂ b),
      TensorSpec K (fun _ _ => 0) p₂ (zeroEVecCouple K) C₂ C₁₂ := by
  have hz : ∀ b (x : GradedTensor K (fun _ => 0) n₂ b),
      x = (gradedKVec K (fun _ => 0) n₂ b).zero := fun _ _ =>
    Prod.ext (funext fun a => Fin.elim0 a) (funext fun a => Fin.elim0 a)
  refine ⟨zeroGradedCouple K hz, rfl, hC₂, rfl, ?_⟩
  intro r b
  have hk0 : 0 * p₂ r b + 0 * p₂ r (!b) = 0 := by omega
  constructor
  · refine ⟨fun _ => (gradedKVec K _ _ b).zero, fun _ _ => K.zero,
      fun _ => ⟨(), rfl⟩, fun _ _ => rfl, ?_, fun e _ => ⟨(), rfl, (hz b _).symm⟩⟩
    intro v
    funext i
    exact Fin.elim0 ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hk0⟩
  · intro p q u v
    refine ⟨fun _ _ => ⟨(), rfl⟩, fun _ => ⟨(), rfl, (hz _ _).symm⟩,
      fun _ _ _ _ => ⟨(), rfl, ⟨(), rfl, (hz _ _).symm⟩⟩⟩

theorem zeroRightTensorSpec (K : FieldData) {n₁ : Bool → Nat} (p₁ : Nat → Bool → Nat)
    (C₁ : ExactCouple K (fun b => EVec K (n₁ b)))
    (hC₁ : C₁.vecE = fun b => evecKVec K (n₁ b)) :
    ∃ C₁₂ : ExactCouple K (fun b => GradedTensor K n₁ (fun _ => 0) b),
      TensorSpec K p₁ (fun _ _ => 0) C₁ (zeroEVecCouple K) C₁₂ := by
  have hz : ∀ b (x : GradedTensor K n₁ (fun _ => 0) b),
      x = (gradedKVec K n₁ (fun _ => 0) b).zero := fun _ _ =>
    Prod.ext (funext fun _ => funext fun a => Fin.elim0 a)
             (funext fun _ => funext fun a => Fin.elim0 a)
  refine ⟨zeroGradedCouple K hz, hC₁, rfl, rfl, ?_⟩
  intro r b
  have hk0 : p₁ r false * 0 + p₁ r true * 0 = 0 := by omega
  constructor
  · refine ⟨fun _ => (gradedKVec K _ _ b).zero, fun _ _ => K.zero,
      fun _ => ⟨(), rfl⟩, fun _ _ => rfl, ?_, fun e _ => ⟨(), rfl, (hz b _).symm⟩⟩
    intro v
    funext i
    exact Fin.elim0 ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hk0⟩
  · intro p q u v
    refine ⟨fun _ _ => ⟨(), rfl⟩, fun _ => ⟨(), rfl, (hz _ _).symm⟩,
      fun _ _ _ _ => ⟨(), rfl, ⟨(), rfl, (hz _ _).symm⟩⟩⟩

theorem leftSumTensorSpec (K : FieldData) {n₁ n₁' n₂ : Bool → Nat}
    {p₁ p₁' p₂ : Nat → Bool → Nat}
    {C₁ : ExactCouple K (fun b => EVec K (n₁ b))}
    {C₁' : ExactCouple K (fun b => EVec K (n₁' b))}
    {C₂ : ExactCouple K (fun b => EVec K (n₂ b))}
    {C₁₂ : ExactCouple K (fun b => GradedTensor K n₁ n₂ b)}
    {C₁₂' : ExactCouple K (fun b => GradedTensor K n₁' n₂ b)}
    (hS : TensorSpec K p₁ p₂ C₁ C₂ C₁₂)
    (hS' : TensorSpec K p₁' p₂ C₁' C₂ C₁₂') :
    ∃ C_sum : ExactCouple K (fun b => GradedTensor K (fun c => n₁ c + n₁' c) n₂ b),
      TensorSpec K (fun r b => p₁ r b + p₁' r b) p₂
        (sumEVecCouple C₁ C₁' hS.1 hS'.1) C₂ C_sum := by
  let haddG : ∀ b x y, gradedRowSplitEquiv K n₁ n₁' n₂ b ((gradedKVec K (fun c => n₁ c + n₁' c) n₂ b).add x y) =
      ((prodCouple C₁₂ C₁₂').vecE b).add (gradedRowSplitEquiv K n₁ n₁' n₂ b x) (gradedRowSplitEquiv K n₁ n₁' n₂ b y) := by
    intro b x y
    have h1 := congrFun hS.2.2.1 b
    have h2 := congrFun hS'.2.2.1 b
    change _ = ((C₁₂.vecE b).add _ _, (C₁₂'.vecE b).add _ _)
    rw [h1, h2]
    rfl
  let hsmulG : ∀ b a x, gradedRowSplitEquiv K n₁ n₁' n₂ b ((gradedKVec K (fun c => n₁ c + n₁' c) n₂ b).smul a x) =
      ((prodCouple C₁₂ C₁₂').vecE b).smul a (gradedRowSplitEquiv K n₁ n₁' n₂ b x) := by
    intro b a x
    have h1 := congrFun hS.2.2.1 b
    have h2 := congrFun hS'.2.2.1 b
    change _ = ((C₁₂.vecE b).smul _ _, (C₁₂'.vecE b).smul _ _)
    rw [h1, h2]
    rfl
  let C_sum := transportCouple (prodCouple C₁₂ C₁₂')
    (fun b => gradedKVec K (fun c => n₁ c + n₁' c) n₂ b)
    (fun b => gradedRowSplitEquiv K n₁ n₁' n₂ b) haddG hsmulG
  refine ⟨C_sum, rfl, hS.2.1, rfl, ?_⟩
  intro r b
  rcases hS.2.2.2 r b with ⟨⟨rep1, proj1, hcyc1, hbd1, hpr1, hrem1⟩, hpure1⟩
  rcases hS'.2.2.2 r b with ⟨⟨rep2, proj2, hcyc2, hbd2, hpr2, hrem2⟩, hpure2⟩
  let d1 := p₁ r false * p₂ r b + p₁ r true * p₂ r (!b)
  let d2 := p₁' r false * p₂ r b + p₁' r true * p₂ r (!b)
  have hdim : (p₁ r false + p₁' r false) * p₂ r b + (p₁ r true + p₁' r true) * p₂ r (!b) = d1 + d2 := by
    simp only [d1, d2, Nat.add_mul]
    omega
  let castE := evecCastEquiv K hdim
  let splitE := evecSplitEquiv K d1 d2
  let rep : EVec K ((p₁ r false + p₁' r false) * p₂ r b + (p₁ r true + p₁' r true) * p₂ r (!b)) →
      GradedTensor K (fun c => n₁ c + n₁' c) n₂ b :=
    fun v => (gradedRowSplitEquiv K n₁ n₁' n₂ b).symm
      (rep1 (splitE (castE v)).1, rep2 (splitE (castE v)).2)
  let proj : GradedTensor K (fun c => n₁ c + n₁' c) n₂ b →
      EVec K ((p₁ r false + p₁' r false) * p₂ r b + (p₁ r true + p₁' r true) * p₂ r (!b)) :=
    fun e => castE.symm (splitE.symm
      (proj1 (gradedRowSplitEquiv K n₁ n₁' n₂ b e).1,
       proj2 (gradedRowSplitEquiv K n₁ n₁' n₂ b e).2))
  constructor
  · refine ⟨rep, proj, ?_, ?_, ?_, ?_⟩
    · intro v
      rw [isCycle_transportCouple, (gradedRowSplitEquiv K n₁ n₁' n₂ b).apply_symm_apply, isCycle_prodCouple]
      exact ⟨hcyc1 _, hcyc2 _⟩
    · intro e he
      rw [isBoundary_transportCouple, isBoundary_prodCouple] at he
      simp only [proj, hbd1 _ he.1, hbd2 _ he.2]
      funext i
      change (if _ : i.val < d1 then K.zero else K.zero) = K.zero
      split <;> rfl
    · intro v
      simp only [proj, rep, (gradedRowSplitEquiv K n₁ n₁' n₂ b).apply_symm_apply, hpr1, hpr2,
        splitE.symm_apply_apply, castE.symm_apply_apply]
    · intro e he
      rw [isCycle_transportCouple, isCycle_prodCouple] at he
      rw [isBoundary_transportCouple]
      have hnegG : ∀ x, gradedRowSplitEquiv K n₁ n₁' n₂ b ((gradedKVec K (fun c => n₁ c + n₁' c) n₂ b).neg x) =
          ((prodCouple C₁₂ C₁₂').vecE b).neg (gradedRowSplitEquiv K n₁ n₁' n₂ b x) := by
        intro x
        rw [← vneg_one_smul (gradedKVec K (fun c => n₁ c + n₁' c) n₂ b), hsmulG, vneg_one_smul ((prodCouple C₁₂ C₁₂').vecE b)]
      change IsBoundary (prodCouple C₁₂ C₁₂') r b (gradedRowSplitEquiv K n₁ n₁' n₂ b
        ((gradedKVec K (fun c => n₁ c + n₁' c) n₂ b).add e ((gradedKVec K (fun c => n₁ c + n₁' c) n₂ b).neg (rep (proj e)))))
      rw [haddG, hnegG]
      simp only [rep, proj, (gradedRowSplitEquiv K n₁ n₁' n₂ b).apply_symm_apply,
        castE.apply_symm_apply, splitE.apply_symm_apply]
      rw [isBoundary_prodCouple]
      exact ⟨hrem1 _ he.1, hrem2 _ he.2⟩
  · intro p q u v
    let u1 := (evecSplitEquiv K (n₁ p) (n₁' p) u).1
    let u2 := (evecSplitEquiv K (n₁ p) (n₁' p) u).2
    have hpure_split : gradedRowSplitEquiv K n₁ n₁' n₂ (xor p q) (pureGraded K p q u v) =
        (pureGraded K p q u1 v, pureGraded K p q u2 v) := by
      cases p <;> cases q <;> rfl
    have hcyc_iff : IsCycle (sumEVecCouple C₁ C₁' hS.1 hS'.1) r p u ↔
        IsCycle C₁ r p u1 ∧ IsCycle C₁' r p u2 := by
      unfold sumEVecCouple
      rw [isCycle_transportCouple, isCycle_prodCouple]
    have hbd_iff : IsBoundary (sumEVecCouple C₁ C₁' hS.1 hS'.1) r p u ↔
        IsBoundary C₁ r p u1 ∧ IsBoundary C₁' r p u2 := by
      unfold sumEVecCouple
      rw [isBoundary_transportCouple, isBoundary_prodCouple]
    refine ⟨?_, ?_, ?_⟩
    · intro hu hv
      rw [hcyc_iff] at hu
      rw [isCycle_transportCouple, hpure_split, isCycle_prodCouple]
      exact ⟨((hS.2.2.2 r (xor p q)).2 p q u1 v).1 hu.1 hv,
             ((hS'.2.2.2 r (xor p q)).2 p q u2 v).1 hu.2 hv⟩
    · intro h
      rw [isBoundary_transportCouple, hpure_split, isBoundary_prodCouple]
      rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hbd_iff] at hu
        exact ⟨((hS.2.2.2 r (xor p q)).2 p q u1 v).2.1 (Or.inl ⟨hu.1, hv⟩),
               ((hS'.2.2.2 r (xor p q)).2 p q u2 v).2.1 (Or.inl ⟨hu.2, hv⟩)⟩
      · rw [hcyc_iff] at hu
        exact ⟨((hS.2.2.2 r (xor p q)).2 p q u1 v).2.1 (Or.inr ⟨hu.1, hv⟩),
               ((hS'.2.2.2 r (xor p q)).2 p q u2 v).2.1 (Or.inr ⟨hu.2, hv⟩)⟩
    · intro u' v' hu' hv'
      let u1' := (evecSplitEquiv K (n₁ (!p)) (n₁' (!p)) u').1
      let u2' := (evecSplitEquiv K (n₁ (!p)) (n₁' (!p)) u').2
      have hdiff_u : PageDiffRel C₁ r p u1 u1' ∧ PageDiffRel C₁' r p u2 u2' := by
        unfold sumEVecCouple at hu'
        rw [pageDiffRel_transportCouple, pageDiffRel_prodCouple] at hu'
        exact hu'
      have hleft_split : gradedRowSplitEquiv K n₁ n₁' n₂ (!(xor p q)) (pureGradedLeft K p q u' v) =
          (pureGradedLeft K p q u1' v, pureGradedLeft K p q u2' v) := by
        cases p <;> cases q <;> rfl
      have hright_split : gradedRowSplitEquiv K n₁ n₁' n₂ (!(xor p q)) (pureGradedRight K p q u v') =
          (pureGradedRight K p q u1 v', pureGradedRight K p q u2 v') := by
        cases p <;> cases q <;> rfl
      rw [pageDiffRel_transportCouple, hpure_split]
      have hrhs_split : gradedRowSplitEquiv K n₁ n₁' n₂ (!(xor p q))
          (gradedAdd K (pureGradedLeft K p q u' v)
            (gradedSmul K (koszulSign K p) (pureGradedRight K p q u v'))) =
          (gradedAdd K (pureGradedLeft K p q u1' v)
            (gradedSmul K (koszulSign K p) (pureGradedRight K p q u1 v')),
           gradedAdd K (pureGradedLeft K p q u2' v)
            (gradedSmul K (koszulSign K p) (pureGradedRight K p q u2 v'))) := by
        cases p <;> cases q <;> rfl
      rw [hrhs_split, pageDiffRel_prodCouple]
      exact ⟨((hS.2.2.2 r (xor p q)).2 p q u1 v).2.2 u1' v' hdiff_u.1 hv',
             ((hS'.2.2.2 r (xor p q)).2 p q u2 v).2.2 u2' v' hdiff_u.2 hv'⟩

theorem rightSumTensorSpec (K : FieldData) {n₁ n₂ n₂' : Bool → Nat}
    {p₁ p₂ p₂' : Nat → Bool → Nat}
    {C₁ : ExactCouple K (fun b => EVec K (n₁ b))}
    {C₂ : ExactCouple K (fun b => EVec K (n₂ b))}
    {C₂' : ExactCouple K (fun b => EVec K (n₂' b))}
    {C₁₂ : ExactCouple K (fun b => GradedTensor K n₁ n₂ b)}
    {C₁₂' : ExactCouple K (fun b => GradedTensor K n₁ n₂' b)}
    (hS : TensorSpec K p₁ p₂ C₁ C₂ C₁₂)
    (hS' : TensorSpec K p₁ p₂' C₁ C₂' C₁₂') :
    ∃ C_sum : ExactCouple K (fun b => GradedTensor K n₁ (fun c => n₂ c + n₂' c) b),
      TensorSpec K p₁ (fun r b => p₂ r b + p₂' r b)
        C₁ (sumEVecCouple C₂ C₂' hS.2.1 hS'.2.1) C_sum := by
  let haddG : ∀ b x y, gradedColSplitEquiv K n₁ n₂ n₂' b ((gradedKVec K n₁ (fun c => n₂ c + n₂' c) b).add x y) =
      ((prodCouple C₁₂ C₁₂').vecE b).add (gradedColSplitEquiv K n₁ n₂ n₂' b x) (gradedColSplitEquiv K n₁ n₂ n₂' b y) := by
    intro b x y
    have h1 := congrFun hS.2.2.1 b
    have h2 := congrFun hS'.2.2.1 b
    change _ = ((C₁₂.vecE b).add _ _, (C₁₂'.vecE b).add _ _)
    rw [h1, h2]
    rfl
  let hsmulG : ∀ b a x, gradedColSplitEquiv K n₁ n₂ n₂' b ((gradedKVec K n₁ (fun c => n₂ c + n₂' c) b).smul a x) =
      ((prodCouple C₁₂ C₁₂').vecE b).smul a (gradedColSplitEquiv K n₁ n₂ n₂' b x) := by
    intro b a x
    have h1 := congrFun hS.2.2.1 b
    have h2 := congrFun hS'.2.2.1 b
    change _ = ((C₁₂.vecE b).smul _ _, (C₁₂'.vecE b).smul _ _)
    rw [h1, h2]
    rfl
  let C_sum := transportCouple (prodCouple C₁₂ C₁₂')
    (fun b => gradedKVec K n₁ (fun c => n₂ c + n₂' c) b)
    (fun b => gradedColSplitEquiv K n₁ n₂ n₂' b) haddG hsmulG
  refine ⟨C_sum, hS.1, rfl, rfl, ?_⟩
  intro r b
  rcases hS.2.2.2 r b with ⟨⟨rep1, proj1, hcyc1, hbd1, hpr1, hrem1⟩, hpure1⟩
  rcases hS'.2.2.2 r b with ⟨⟨rep2, proj2, hcyc2, hbd2, hpr2, hrem2⟩, hpure2⟩
  let d1 := p₁ r false * p₂ r b + p₁ r true * p₂ r (!b)
  let d2 := p₁ r false * p₂' r b + p₁ r true * p₂' r (!b)
  have hdim : p₁ r false * (p₂ r b + p₂' r b) + p₁ r true * (p₂ r (!b) + p₂' r (!b)) = d1 + d2 := by
    simp only [d1, d2, Nat.mul_add]
    omega
  let castE := evecCastEquiv K hdim
  let splitE := evecSplitEquiv K d1 d2
  let rep : EVec K (p₁ r false * (p₂ r b + p₂' r b) + p₁ r true * (p₂ r (!b) + p₂' r (!b))) →
      GradedTensor K n₁ (fun c => n₂ c + n₂' c) b :=
    fun v => (gradedColSplitEquiv K n₁ n₂ n₂' b).symm
      (rep1 (splitE (castE v)).1, rep2 (splitE (castE v)).2)
  let proj : GradedTensor K n₁ (fun c => n₂ c + n₂' c) b →
      EVec K (p₁ r false * (p₂ r b + p₂' r b) + p₁ r true * (p₂ r (!b) + p₂' r (!b))) :=
    fun e => castE.symm (splitE.symm
      (proj1 (gradedColSplitEquiv K n₁ n₂ n₂' b e).1,
       proj2 (gradedColSplitEquiv K n₁ n₂ n₂' b e).2))
  constructor
  · refine ⟨rep, proj, ?_, ?_, ?_, ?_⟩
    · intro v
      rw [isCycle_transportCouple, (gradedColSplitEquiv K n₁ n₂ n₂' b).apply_symm_apply, isCycle_prodCouple]
      exact ⟨hcyc1 _, hcyc2 _⟩
    · intro e he
      rw [isBoundary_transportCouple, isBoundary_prodCouple] at he
      simp only [proj, hbd1 _ he.1, hbd2 _ he.2]
      funext i
      change (if _ : i.val < d1 then K.zero else K.zero) = K.zero
      split <;> rfl
    · intro v
      simp only [proj, rep, (gradedColSplitEquiv K n₁ n₂ n₂' b).apply_symm_apply, hpr1, hpr2,
        splitE.symm_apply_apply, castE.symm_apply_apply]
    · intro e he
      rw [isCycle_transportCouple, isCycle_prodCouple] at he
      rw [isBoundary_transportCouple]
      have hnegG : ∀ x, gradedColSplitEquiv K n₁ n₂ n₂' b ((gradedKVec K n₁ (fun c => n₂ c + n₂' c) b).neg x) =
          ((prodCouple C₁₂ C₁₂').vecE b).neg (gradedColSplitEquiv K n₁ n₂ n₂' b x) := by
        intro x
        rw [← vneg_one_smul (gradedKVec K n₁ (fun c => n₂ c + n₂' c) b), hsmulG, vneg_one_smul ((prodCouple C₁₂ C₁₂').vecE b)]
      change IsBoundary (prodCouple C₁₂ C₁₂') r b (gradedColSplitEquiv K n₁ n₂ n₂' b
        ((gradedKVec K n₁ (fun c => n₂ c + n₂' c) b).add e ((gradedKVec K n₁ (fun c => n₂ c + n₂' c) b).neg (rep (proj e)))))
      rw [haddG, hnegG]
      simp only [rep, proj, (gradedColSplitEquiv K n₁ n₂ n₂' b).apply_symm_apply,
        castE.apply_symm_apply, splitE.apply_symm_apply]
      rw [isBoundary_prodCouple]
      exact ⟨hrem1 _ he.1, hrem2 _ he.2⟩
  · intro p q u v
    let v1 := (evecSplitEquiv K (n₂ q) (n₂' q) v).1
    let v2 := (evecSplitEquiv K (n₂ q) (n₂' q) v).2
    have hpure_split : gradedColSplitEquiv K n₁ n₂ n₂' (xor p q) (pureGraded K p q u v) =
        (pureGraded K p q u v1, pureGraded K p q u v2) := by
      cases p <;> cases q <;> rfl
    have hcyc_iff : IsCycle (sumEVecCouple C₂ C₂' hS.2.1 hS'.2.1) r q v ↔
        IsCycle C₂ r q v1 ∧ IsCycle C₂' r q v2 := by
      unfold sumEVecCouple
      rw [isCycle_transportCouple, isCycle_prodCouple]
    have hbd_iff : IsBoundary (sumEVecCouple C₂ C₂' hS.2.1 hS'.2.1) r q v ↔
        IsBoundary C₂ r q v1 ∧ IsBoundary C₂' r q v2 := by
      unfold sumEVecCouple
      rw [isBoundary_transportCouple, isBoundary_prodCouple]
    refine ⟨?_, ?_, ?_⟩
    · intro hu hv
      rw [hcyc_iff] at hv
      rw [isCycle_transportCouple, hpure_split, isCycle_prodCouple]
      exact ⟨((hS.2.2.2 r (xor p q)).2 p q u v1).1 hu hv.1,
             ((hS'.2.2.2 r (xor p q)).2 p q u v2).1 hu hv.2⟩
    · intro h
      rw [isBoundary_transportCouple, hpure_split, isBoundary_prodCouple]
      rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hcyc_iff] at hv
        exact ⟨((hS.2.2.2 r (xor p q)).2 p q u v1).2.1 (Or.inl ⟨hu, hv.1⟩),
               ((hS'.2.2.2 r (xor p q)).2 p q u v2).2.1 (Or.inl ⟨hu, hv.2⟩)⟩
      · rw [hbd_iff] at hv
        exact ⟨((hS.2.2.2 r (xor p q)).2 p q u v1).2.1 (Or.inr ⟨hu, hv.1⟩),
               ((hS'.2.2.2 r (xor p q)).2 p q u v2).2.1 (Or.inr ⟨hu, hv.2⟩)⟩
    · intro u' v' hu' hv'
      let v1' := (evecSplitEquiv K (n₂ (!q)) (n₂' (!q)) v').1
      let v2' := (evecSplitEquiv K (n₂ (!q)) (n₂' (!q)) v').2
      have hdiff_v : PageDiffRel C₂ r q v1 v1' ∧ PageDiffRel C₂' r q v2 v2' := by
        unfold sumEVecCouple at hv'
        rw [pageDiffRel_transportCouple, pageDiffRel_prodCouple] at hv'
        exact hv'
      rw [pageDiffRel_transportCouple, hpure_split]
      have hrhs_split : gradedColSplitEquiv K n₁ n₂ n₂' (!(xor p q))
          (gradedAdd K (pureGradedLeft K p q u' v)
            (gradedSmul K (koszulSign K p) (pureGradedRight K p q u v'))) =
          (gradedAdd K (pureGradedLeft K p q u' v1)
            (gradedSmul K (koszulSign K p) (pureGradedRight K p q u v1')),
           gradedAdd K (pureGradedLeft K p q u' v2)
            (gradedSmul K (koszulSign K p) (pureGradedRight K p q u v2'))) := by
        cases p <;> cases q <;> rfl
      rw [hrhs_split, pageDiffRel_prodCouple]
      exact ⟨((hS.2.2.2 r (xor p q)).2 p q u v1).2.2 u' v1' hu' hdiff_v.1,
             ((hS'.2.2.2 r (xor p q)).2 p q u v2).2.2 u' v2' hu' hdiff_v.2⟩

end TensorCombinators


section ElementaryCouples

def shiftSeq (K : FieldData) (s : Nat → K.F) : Nat → K.F :=
  fun n => match n with
  | 0 => K.zero
  | n + 1 => s n

theorem iterEndo_shiftSeq (K : FieldData) : ∀ (r : Nat) (s : Nat → K.F) (n : Nat),
    iterEndo (shiftSeq K) r s n = if r ≤ n then s (n - r) else K.zero
  | 0, s, n => by simp [iterEndo]
  | r + 1, s, 0 => by
    change K.zero = if r + 1 ≤ 0 then s (0 - (r + 1)) else K.zero
    simp
  | r + 1, s, n + 1 => by
    change iterEndo (shiftSeq K) r s n = if r + 1 ≤ n + 1 then s (n + 1 - (r + 1)) else K.zero
    rw [iterEndo_shiftSeq K r s n]
    have hiff : r ≤ n ↔ r + 1 ≤ n + 1 := by omega
    by_cases h : r ≤ n
    · have h' : r + 1 ≤ n + 1 := hiff.mp h
      simp only [h, h', ↓reduceIte]
      congr 1; omega
    · have h' : ¬ (r + 1 ≤ n + 1) := fun hc => h (hiff.mpr hc)
      simp only [h, h', ↓reduceIte]

theorem iterEndo_shiftVec (K : FieldData) {m : Nat} : ∀ (r : Nat) (v : Fin m → K.F) (a : Fin m),
    iterEndo (shiftVec K) r v a =
      if _ : r ≤ a.val then v ⟨a.val - r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ else K.zero
  | 0, v, a => by simp [iterEndo]
  | r + 1, v, a => by
    change shiftVec K (iterEndo (shiftVec K) r v) a = _
    by_cases ha : 0 < a.val
    · have hstep : shiftVec K (iterEndo (shiftVec K) r v) a =
          iterEndo (shiftVec K) r v ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ := by
        unfold shiftVec; rw [dif_pos ha]
      rw [hstep, iterEndo_shiftVec K r v ⟨a.val - 1, _⟩]
      by_cases hr : r + 1 ≤ a.val
      · have hr' : r ≤ a.val - 1 := by omega
        rw [dif_pos hr', dif_pos hr]
        exact congrArg v (Fin.ext (by dsimp only; omega))
      · have hr' : ¬ (r ≤ a.val - 1) := by omega
        rw [dif_neg hr', dif_neg hr]
    · have hstep : shiftVec K (iterEndo (shiftVec K) r v) a = K.zero := by
        unfold shiftVec; rw [dif_neg ha]
      have hr : ¬ (r + 1 ≤ a.val) := by omega
      rw [hstep, dif_neg hr]

theorem koszulSign_ne_zero (K : FieldData) (p : Bool) : koszulSign K p ≠ K.zero := by
  cases p
  · exact K.zero_ne_one.symm
  · intro h
    have h1 : K.neg (K.neg K.one) = K.neg K.zero := congrArg K.neg h
    rw [fneg_neg, fneg_zero] at h1
    exact K.zero_ne_one h1.symm

theorem koszulSign_not (K : FieldData) (p : Bool) : koszulSign K (!p) = K.neg (koszulSign K p) := by
  cases p
  · rfl
  · exact (fneg_neg K K.one).symm

def flipParityCouple {K : FieldData} {E : Bool → Type}
    (C : ExactCouple K E) : ExactCouple K (fun b => E (!b)) where
  D b := C.D (!b)
  vecD b := C.vecD (!b)
  vecE b := C.vecE (!b)
  i b := C.i (!b)
  j b := C.j (!b)
  k b := match b with
    | false => C.k true
    | true => C.k false
  exact_ij b x := C.exact_ij (!b) x
  exact_jk b e := match b with
    | false => C.exact_jk true e
    | true => C.exact_jk false e
  exact_ki b x := match b with
    | false => C.exact_ki true x
    | true => C.exact_ki false x

theorem isCycle_flipParity {K : FieldData} {E : Bool → Type}
    (C : ExactCouple K E) (r : Nat) (b : Bool) (e : E (!b)) :
    IsCycle (flipParityCouple C) r b e ↔ IsCycle C r (!b) e := by
  cases b <;> rfl

theorem isBoundary_flipParity {K : FieldData} {E : Bool → Type}
    (C : ExactCouple K E) (r : Nat) (b : Bool) (e : E (!b)) :
    IsBoundary (flipParityCouple C) r b e ↔ IsBoundary C r (!b) e := by
  cases b <;> rfl

theorem pageDiffRel_flipParity {K : FieldData} {E : Bool → Type}
    (C : ExactCouple K E) (r : Nat) (b : Bool) (e : E (!b)) (e' : E (!(!b))) :
    PageDiffRel (flipParityCouple C) r b e e' ↔ PageDiffRel C r (!b) e e' := by
  cases b <;> rfl

def freeCouple0 (K : FieldData) :
    ExactCouple K (fun b => EVec K (summandDimE (.free false) b)) where
  D
    | false => Nat → K.F
    | true => Unit
  vecD
    | false => seqKVec K
    | true => unitKVec K
  vecE b := evecKVec K (summandDimE (.free false) b)
  i
    | false => {
        toFun := shiftSeq K
        map_add := fun _ _ => funext fun n => match n with
          | 0 => (K.zero_add K.zero).symm
          | _ + 1 => rfl
        map_smul := fun a _ => funext fun n => match n with
          | 0 => (fmul_zero K a).symm
          | _ + 1 => rfl
      }
    | true => { toFun := fun _ => (), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  j
    | false => { toFun := fun s _ => s 0, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    | true => {
        toFun := fun _ a => Fin.elim0 a
        map_add := fun _ _ => funext fun a => Fin.elim0 a
        map_smul := fun _ _ => funext fun a => Fin.elim0 a
      }
  k
    | false => { toFun := fun _ => (), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    | true => {
        toFun := fun _ _ => K.zero
        map_add := fun _ _ => funext fun _ => (K.zero_add K.zero).symm
        map_smul := fun a _ => funext fun _ => (fmul_zero K a).symm
      }
  exact_ij
    | false, x => by
      constructor
      · intro hx
        have h0 : x 0 = K.zero := congrFun hx ⟨0, Nat.zero_lt_succ 0⟩
        refine ⟨fun n => x (n + 1), ?_⟩
        funext n
        cases n with
        | zero => exact h0.symm
        | succ _ => rfl
      · rintro ⟨_, rfl⟩
        funext _
        rfl
    | true, _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => funext fun a => Fin.elim0 a⟩
  exact_jk
    | false, e => ⟨fun _ => ⟨fun _ => e ⟨0, Nat.zero_lt_succ 0⟩,
        funext fun a => congrArg e (Fin.ext (by have ha : a.val < 1 := a.isLt; dsimp only; omega))⟩, fun _ => rfl⟩
    | true, _ => ⟨fun _ => ⟨(), funext fun a => Fin.elim0 a⟩, fun _ => rfl⟩
  exact_ki
    | false, _ => ⟨fun _ => ⟨fun _ => K.zero, rfl⟩, fun _ => rfl⟩
    | true, x => by
      constructor
      · intro hx
        refine ⟨fun a => Fin.elim0 a, ?_⟩
        funext n
        exact (congrFun hx (n + 1)).symm
      · rintro ⟨_, hx⟩
        rw [← hx]
        funext n
        cases n <;> rfl

theorem isCycle_freeCouple0 (K : FieldData) (r : Nat) (b : Bool)
    (e : EVec K (summandDimE (.free false) b)) :
    IsCycle (freeCouple0 K) r b e := by
  cases b
  · exact ⟨(), rfl⟩
  · exact ⟨fun _ => K.zero, iterEndo_zero ((freeCouple0 K).i false) r⟩

theorem isBoundary_freeCouple0 (K : FieldData) (r : Nat) (b : Bool)
    (e : EVec K (summandDimE (.free false) b)) :
    IsBoundary (freeCouple0 K) r b e ↔ e = fun _ => K.zero := by
  cases b
  · constructor
    · rintro ⟨x, hx1, hx2⟩
      have h0 : x 0 = K.zero := by
        let x' : Nat → K.F := x
        have hstep : iterEndo (shiftSeq K) r x' r = K.zero := congrFun hx1 r
        rw [iterEndo_shiftSeq] at hstep
        simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self] at hstep
        exact hstep
      rw [← hx2]
      funext _
      exact h0
    · intro he
      refine ⟨fun _ => K.zero, iterEndo_zero ((freeCouple0 K).i false) r, ?_⟩
      rw [he]; rfl
  · exact ⟨fun _ => funext fun a => Fin.elim0 a,
           fun _ => ⟨(), rfl, funext fun a => Fin.elim0 a⟩⟩

theorem pageDiffRel_freeCouple0 (K : FieldData) (r : Nat) (b : Bool)
    (e : EVec K (summandDimE (.free false) b)) (e' : EVec K (summandDimE (.free false) (!b))) :
    PageDiffRel (freeCouple0 K) r b e e' ↔ e' = fun _ => K.zero := by
  cases b
  · exact ⟨fun _ => funext fun a => Fin.elim0 a,
           fun _ => ⟨(), rfl, ⟨(), rfl, funext fun a => Fin.elim0 a⟩⟩⟩
  · constructor
    · rintro ⟨x, hx1, hx2⟩
      rw [isBoundary_freeCouple0] at hx2
      have h0 : x 0 = K.zero := by
        let x' : Nat → K.F := x
        have hstep : iterEndo (shiftSeq K) r x' r = K.zero := congrFun hx1 r
        rw [iterEndo_shiftSeq] at hstep
        simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self] at hstep
        exact hstep
      funext a
      have ha := congrFun hx2 a
      change K.add (e' a) (K.neg (x 0)) = K.zero at ha
      rw [h0, fneg_zero, fadd_zero] at ha
      exact ha
    · intro he'
      refine ⟨fun _ => K.zero, iterEndo_zero ((freeCouple0 K).i false) r, ?_⟩
      rw [isBoundary_freeCouple0, he']
      funext _
      change K.add K.zero (K.neg K.zero) = K.zero
      rw [fneg_zero, K.zero_add]

def freeCouple (K : FieldData) (p : Bool) :
    ExactCouple K (fun b => EVec K (summandDimE (.free p) b)) :=
  match p with
  | false => freeCouple0 K
  | true => transportCouple (flipParityCouple (freeCouple0 K))
      (fun b => evecKVec K (summandDimE (.free true) b))
      (fun b => evecCastEquiv K (by cases b <;> rfl))
      (fun b _ _ => by cases b <;> rfl)
      (fun b _ _ => by cases b <;> rfl)

theorem freeCouple_vecE (K : FieldData) (p : Bool) :
    (freeCouple K p).vecE = fun b => evecKVec K (summandDimE (.free p) b) := by
  cases p <;> rfl

theorem isCycle_freeCouple (K : FieldData) (p : Bool) (r : Nat) (b : Bool)
    (e : EVec K (summandDimE (.free p) b)) :
    IsCycle (freeCouple K p) r b e := by
  cases p
  · exact isCycle_freeCouple0 K r b e
  · unfold freeCouple
    rw [isCycle_transportCouple, isCycle_flipParity]
    exact isCycle_freeCouple0 K r (!b) _

theorem isBoundary_freeCouple (K : FieldData) (p : Bool) (r : Nat) (b : Bool)
    (e : EVec K (summandDimE (.free p) b)) :
    IsBoundary (freeCouple K p) r b e ↔ e = fun _ => K.zero := by
  cases p
  · exact isBoundary_freeCouple0 K r b e
  · unfold freeCouple
    rw [isBoundary_transportCouple, isBoundary_flipParity, isBoundary_freeCouple0]
    cases b <;> constructor <;> intro h <;> funext a <;> exact congrFun h a

theorem pageDiffRel_freeCouple (K : FieldData) (p : Bool) (r : Nat) (b : Bool)
    (e : EVec K (summandDimE (.free p) b)) (e' : EVec K (summandDimE (.free p) (!b))) :
    PageDiffRel (freeCouple K p) r b e e' ↔ e' = fun _ => K.zero := by
  cases p
  · exact pageDiffRel_freeCouple0 K r b e e'
  · unfold freeCouple
    rw [pageDiffRel_transportCouple, pageDiffRel_flipParity, pageDiffRel_freeCouple0]
    cases b <;> constructor <;> intro h <;> funext a <;> exact congrFun h a

def torsCouple0 (K : FieldData) (m : Nat) (hm : 0 < m)
    (σ : K.F) (hσ : σ ≠ K.zero) :
    ExactCouple K (fun _ => EVec K 1) where
  D
    | false => Unit
    | true => Fin m → K.F
  vecD
    | false => unitKVec K
    | true => evecKVec K m
  vecE _ := evecKVec K 1
  i
    | false => { toFun := fun _ => (), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    | true => {
        toFun := shiftVec K
        map_add := fun x y => funext fun a => by
          dsimp only [evecKVec, shiftVec, evecAdd]
          by_cases ha : 0 < a.val
          · simp only [ha, ↓reduceDIte]
          · simp only [ha, ↓reduceDIte, K.zero_add]
        map_smul := fun c x => funext fun a => by
          dsimp only [evecKVec, shiftVec, evecSmul]
          by_cases ha : 0 < a.val
          · simp only [ha, ↓reduceDIte]
          · simp only [ha, ↓reduceDIte, fmul_zero]
      }
  j
    | false => {
        toFun := fun _ _ => K.zero
        map_add := fun _ _ => funext fun _ => (K.zero_add K.zero).symm
        map_smul := fun a _ => funext fun _ => (fmul_zero K a).symm
      }
    | true => {
        toFun := fun v _ => K.mul σ (v ⟨0, hm⟩)
        map_add := fun _ _ => funext fun _ => K.left_distrib σ _ _
        map_smul := fun a _ => funext fun _ => by
          change K.mul σ (K.mul a _) = K.mul a (K.mul σ _)
          rw [← K.mul_assoc, K.mul_comm σ a, K.mul_assoc]
      }
  k
    | false => {
        toFun := fun e a => if a.val + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero
        map_add := fun x y => funext fun a => by
          change (if a.val + 1 = m then K.add (x ⟨0, _⟩) (y ⟨0, _⟩) else K.zero) =
                 K.add (if a.val + 1 = m then x ⟨0, _⟩ else K.zero) (if a.val + 1 = m then y ⟨0, _⟩ else K.zero)
          by_cases ha : a.val + 1 = m
          · simp only [ha, ↓reduceIte]
          · simp only [ha, ↓reduceIte]; exact (K.zero_add K.zero).symm
        map_smul := fun c x => funext fun a => by
          change (if a.val + 1 = m then K.mul c (x ⟨0, _⟩) else K.zero) =
                 K.mul c (if a.val + 1 = m then x ⟨0, _⟩ else K.zero)
          by_cases ha : a.val + 1 = m
          · simp only [ha, ↓reduceIte]
          · simp only [ha, ↓reduceIte]; exact (fmul_zero K c).symm
      }
    | true => { toFun := fun _ => (), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  exact_ij
    | false, _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
    | true, x => by
      constructor
      · intro hx
        have h0 : K.mul σ (x ⟨0, hm⟩) = K.zero := congrFun hx ⟨0, Nat.zero_lt_succ 0⟩
        have hx0 : x ⟨0, hm⟩ = K.zero := by
          have h1 := congrArg (K.mul (K.inv σ)) h0
          rw [← K.mul_assoc, finv_mul_cancel K hσ, K.one_mul, fmul_zero] at h1
          exact h1
        refine ⟨fun a => if ha : a.val + 1 < m then x ⟨a.val + 1, ha⟩ else K.zero, ?_⟩
        funext a
        change (if _ : 0 < a.val then (if ha1 : a.val - 1 + 1 < m then x ⟨a.val - 1 + 1, ha1⟩ else K.zero) else K.zero) = x a
        by_cases ha : 0 < a.val
        · have ha1 : a.val - 1 + 1 < m := by omega
          rw [dif_pos ha, dif_pos ha1]
          exact congrArg x (Fin.ext (by dsimp only; omega))
        · rw [dif_neg ha]
          have ha0 : a = ⟨0, hm⟩ := Fin.ext (by dsimp only; omega)
          rw [ha0, hx0]
      · rintro ⟨y, rfl⟩
        funext _
        change K.mul σ K.zero = K.zero
        exact fmul_zero K σ
  exact_jk
    | false, e => by
      constructor
      · intro he
        have h0 := congrFun he ⟨m - 1, by omega⟩
        have hm1 : m - 1 + 1 = m := by omega
        simp only [hm1, ↓reduceIte] at h0
        refine ⟨(), ?_⟩
        funext a
        have ha0 : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
        rw [ha0]
        exact h0.symm
      · rintro ⟨_, rfl⟩
        funext a
        change (if a.val + 1 = m then K.zero else K.zero) = K.zero
        by_cases ha : a.val + 1 = m <;> simp [ha]
    | true, e => by
      refine ⟨fun _ => ⟨fun _ => K.mul (K.inv σ) (e ⟨0, Nat.zero_lt_succ 0⟩), ?_⟩, fun _ => rfl⟩
      funext a
      have ha0 : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [ha0]
      change K.mul σ (K.mul (K.inv σ) (e ⟨0, Nat.zero_lt_succ 0⟩)) = e ⟨0, Nat.zero_lt_succ 0⟩
      rw [← K.mul_assoc, K.mul_inv_cancel σ hσ, K.one_mul]
  exact_ki
    | false, x => by
      constructor
      · intro hx
        refine ⟨fun _ => x ⟨m - 1, by omega⟩, ?_⟩
        funext a
        by_cases ha : a.val + 1 = m
        · simp only [ha, ↓reduceIte]
          exact congrArg x (Fin.ext (by dsimp only; omega))
        · simp only [ha, ↓reduceIte]
          have hlt : a.val + 1 < m := by omega
          have hstep := congrFun hx ⟨a.val + 1, hlt⟩
          change (if _ : 0 < a.val + 1 then x ⟨a.val + 1 - 1, _⟩ else K.zero) = K.zero at hstep
          rw [dif_pos (Nat.zero_lt_succ _)] at hstep
          have heq : (⟨a.val + 1 - 1, by omega⟩ : Fin m) = a := Fin.ext (by dsimp only; omega)
          rw [heq] at hstep
          exact hstep.symm
      · rintro ⟨e, rfl⟩
        funext a
        change (if _ : 0 < a.val then (if a.val - 1 + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero) else K.zero) = K.zero
        by_cases ha : 0 < a.val
        · have hne : a.val - 1 + 1 ≠ m := by omega
          rw [dif_pos ha, if_neg hne]
        · rw [dif_neg ha]
    | true, _ => ⟨fun _ => ⟨fun _ => K.zero, rfl⟩, fun _ => rfl⟩

theorem isCycle_torsCouple0 (K : FieldData) (m : Nat) (hm : 0 < m)
    (σ : K.F) (hσ : σ ≠ K.zero) (r : Nat) (b : Bool) (e : EVec K 1) :
    IsCycle (torsCouple0 K m hm σ hσ) r b e ↔ (b = true ∨ r < m ∨ e = fun _ => K.zero) := by
  cases b
  · constructor
    · rintro ⟨x, hx⟩
      by_cases hrm : r < m
      · exact Or.inr (Or.inl hrm)
      · right; right
        let x' : Fin m → K.F := x
        have hstep : iterEndo (shiftVec K) r x' ⟨m - 1, by omega⟩ =
            (if m - 1 + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero) := congrFun hx ⟨m - 1, by omega⟩
        rw [iterEndo_shiftVec] at hstep
        have hnr : ¬ (r ≤ m - 1) := by omega
        have hm1 : m - 1 + 1 = m := by omega
        rw [dif_neg hnr] at hstep
        change K.zero = (if m - 1 + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero) at hstep
        rw [if_pos hm1] at hstep
        funext a
        have ha0 : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
        rw [ha0, ← hstep]
    · rintro (hcontra | hrm | he0)
      · cases hcontra
      · refine ⟨fun a => if a.val + r + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero, ?_⟩
        funext a
        change iterEndo (shiftVec K) r (fun a => if a.val + r + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero) a = _
        rw [iterEndo_shiftVec]
        by_cases hra : r ≤ a.val
        · rw [dif_pos hra]
          have hiff : (a.val - r + r + 1 = m) ↔ (a.val + 1 = m) := by omega
          by_cases ha : a.val + 1 = m
          · rw [if_pos (hiff.mpr ha)]; change e ⟨0, _⟩ = (if a.val + 1 = m then _ else _); rw [if_pos ha]
          · rw [if_neg (fun hc => ha (hiff.mp hc))]; change K.zero = (if a.val + 1 = m then _ else _); rw [if_neg ha]
        · have hne : a.val + 1 ≠ m := by omega
          rw [dif_neg hra]; change K.zero = (if a.val + 1 = m then _ else _); rw [if_neg hne]
      · refine ⟨fun _ => K.zero, ?_⟩
        funext a
        change iterEndo (shiftVec K) r (fun _ => K.zero) a = (if a.val + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero)
        rw [iterEndo_shiftVec, he0]
        by_cases hra : r ≤ a.val <;> by_cases ha : a.val + 1 = m <;> simp [hra, ha]
  · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨(), rfl⟩⟩

theorem isBoundary_torsCouple0 (K : FieldData) (m : Nat) (hm : 0 < m)
    (σ : K.F) (hσ : σ ≠ K.zero) (r : Nat) (b : Bool) (e : EVec K 1) :
    IsBoundary (torsCouple0 K m hm σ hσ) r b e ↔ ((b = true ∧ m ≤ r) ∨ e = fun _ => K.zero) := by
  cases b
  · constructor
    · rintro ⟨_, _, hx2⟩; exact Or.inr hx2.symm
    · rintro (⟨hcontra, _⟩ | he0)
      · cases hcontra
      · exact ⟨(), rfl, he0.symm⟩
  · constructor
    · rintro ⟨x, hx1, hx2⟩
      by_cases hmr : m ≤ r
      · exact Or.inl ⟨rfl, hmr⟩
      · right
        let x' : Fin m → K.F := x
        have hstep : iterEndo (shiftVec K) r x' ⟨r, by omega⟩ = K.zero := congrFun hx1 ⟨r, by omega⟩
        rw [iterEndo_shiftVec, dif_pos (Nat.le_refl r)] at hstep
        have h0 : x' ⟨0, hm⟩ = K.zero := by
          have heq : (⟨r - r, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hstep
          exact hstep
        rw [← hx2]
        funext _
        change K.mul σ (x' ⟨0, hm⟩) = K.zero
        rw [h0, fmul_zero]
    · rintro (⟨_, hmr⟩ | he0)
      · refine ⟨fun _ => K.mul (K.inv σ) (e ⟨0, Nat.zero_lt_succ 0⟩), ?_, ?_⟩
        · funext a
          change iterEndo (shiftVec K) r _ a = K.zero
          rw [iterEndo_shiftVec]
          have hnr : ¬ (r ≤ a.val) := by omega
          rw [dif_neg hnr]
        · funext a
          have ha0 : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
          rw [ha0]
          change K.mul σ (K.mul (K.inv σ) (e ⟨0, Nat.zero_lt_succ 0⟩)) = e ⟨0, Nat.zero_lt_succ 0⟩
          rw [← K.mul_assoc, K.mul_inv_cancel σ hσ, K.one_mul]
      · refine ⟨fun _ => K.zero, ?_, ?_⟩
        · funext a
          change iterEndo (shiftVec K) r (fun _ => K.zero) a = K.zero
          rw [iterEndo_shiftVec]
          by_cases hra : r ≤ a.val <;> simp [hra]
        · rw [he0]; funext _; exact fmul_zero K σ

theorem pageDiffRel_torsCouple0 (K : FieldData) (m : Nat) (hm : 0 < m)
    (σ : K.F) (hσ : σ ≠ K.zero) (r : Nat) (b : Bool) (e e' : EVec K 1) :
    PageDiffRel (torsCouple0 K m hm σ hσ) r b e e' ↔
      match b with
      | false =>
        if r + 1 < m then e' = fun _ => K.zero
        else if r + 1 = m then e' ⟨0, Nat.zero_lt_succ 0⟩ = K.mul σ (e ⟨0, Nat.zero_lt_succ 0⟩)
        else e = fun _ => K.zero
      | true => e' = fun _ => K.zero := by
  cases b
  · by_cases hlt : r + 1 < m
    · rw [if_pos hlt]
      constructor
      · rintro ⟨x, hx1, hx2⟩
        rw [isBoundary_torsCouple0] at hx2
        rcases hx2 with ⟨_, hmr⟩ | hzero
        · omega
        · have hx0 : x ⟨0, hm⟩ = K.zero := by
            let x' : Fin m → K.F := x
            have hstep : iterEndo (shiftVec K) r x' ⟨r, by omega⟩ =
                (if r + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero) := congrFun hx1 ⟨r, by omega⟩
            rw [iterEndo_shiftVec, dif_pos (Nat.le_refl r)] at hstep
            have hne : r + 1 ≠ m := by omega
            rw [if_neg hne] at hstep
            have heq : (⟨r - r, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (by dsimp only; omega)
            rw [heq] at hstep
            exact hstep
          funext a
          have ha := congrFun hzero a
          change K.add (e' a) (K.neg (K.mul σ (x ⟨0, hm⟩))) = K.zero at ha
          rw [hx0, fmul_zero, fneg_zero, fadd_zero] at ha
          exact ha
      · intro he'
        refine ⟨fun a => if a.val + r + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero, ?_, ?_⟩
        · funext a
          change iterEndo (shiftVec K) r _ a = (if a.val + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero)
          rw [iterEndo_shiftVec]
          by_cases hra : r ≤ a.val
          · rw [dif_pos hra]
            have hiff : (a.val - r + r + 1 = m) ↔ (a.val + 1 = m) := by omega
            by_cases ha : a.val + 1 = m
            · rw [if_pos (hiff.mpr ha)]; change e ⟨0, _⟩ = (if a.val + 1 = m then _ else _); rw [if_pos ha]
            · rw [if_neg (fun hc => ha (hiff.mp hc))]; change K.zero = (if a.val + 1 = m then _ else _); rw [if_neg ha]
          · have hne : a.val + 1 ≠ m := by omega
            rw [dif_neg hra]; change K.zero = (if a.val + 1 = m then _ else _); rw [if_neg hne]
        · rw [isBoundary_torsCouple0]
          right
          funext a
          have hne : 0 + r + 1 ≠ m := by omega
          change K.add (e' a) (K.neg (K.mul σ (if 0 + r + 1 = m then e ⟨0, _⟩ else K.zero))) = K.zero
          rw [if_neg hne, he', fmul_zero, fneg_zero, K.zero_add]
    · rw [if_neg hlt]
      by_cases heq : r + 1 = m
      · rw [if_pos heq]
        constructor
        · rintro ⟨x, hx1, hx2⟩
          rw [isBoundary_torsCouple0] at hx2
          rcases hx2 with ⟨_, hmr⟩ | hzero
          · omega
          · have hx0 : x ⟨0, hm⟩ = e ⟨0, Nat.zero_lt_succ 0⟩ := by
              let x' : Fin m → K.F := x
              have hstep : iterEndo (shiftVec K) r x' ⟨r, by omega⟩ =
                  (if r + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero) := congrFun hx1 ⟨r, by omega⟩
              rw [iterEndo_shiftVec, dif_pos (Nat.le_refl r)] at hstep
              rw [if_pos heq] at hstep
              have heq0 : (⟨r - r, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (by dsimp only; omega)
              rw [heq0] at hstep
              exact hstep
            have ha := congrFun hzero ⟨0, Nat.zero_lt_succ 0⟩
            change K.add (e' ⟨0, _⟩) (K.neg (K.mul σ (x ⟨0, hm⟩))) = K.zero at ha
            rw [hx0] at ha
            exact (fadd_neg_eq_zero_iff K _ _).mp ha
        · intro he'
          refine ⟨fun a => if a.val = 0 then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero, ?_, ?_⟩
          · funext a
            change iterEndo (shiftVec K) r _ a = (if a.val + 1 = m then e ⟨0, Nat.zero_lt_succ 0⟩ else K.zero)
            rw [iterEndo_shiftVec]
            by_cases hra : r ≤ a.val
            · have ha1 : a.val = r := by omega
              have ha2 : a.val - r = 0 := by omega
              have ha3 : a.val + 1 = m := by omega
              rw [dif_pos hra]
              change (if a.val - r = 0 then e ⟨0, _⟩ else K.zero) = (if a.val + 1 = m then e ⟨0, _⟩ else K.zero)
              rw [if_pos ha2, if_pos ha3]
            · have ha3 : a.val + 1 ≠ m := by omega
              rw [dif_neg hra]
              change K.zero = (if a.val + 1 = m then e ⟨0, _⟩ else K.zero)
              rw [if_neg ha3]
          · rw [isBoundary_torsCouple0]
            right
            funext a
            have ha0 : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
            rw [ha0]
            change K.add (e' ⟨0, _⟩) (K.neg (K.mul σ (if 0 = 0 then e ⟨0, _⟩ else K.zero))) = K.zero
            rw [if_pos rfl, he', fadd_right_neg]
      · rw [if_neg heq]
        have hmr : m ≤ r := by omega
        constructor
        · rintro ⟨x, hx1, _⟩
          have hcyc : IsCycle (torsCouple0 K m hm σ hσ) r false e := ⟨x, hx1⟩
          rw [isCycle_torsCouple0] at hcyc
          rcases hcyc with hcontra | hrm | he0
          · cases hcontra
          · omega
          · exact he0
        · intro he0
          refine ⟨fun _ => K.zero, ?_, ?_⟩
          · rw [he0]
            funext a
            change iterEndo (shiftVec K) r (fun _ => K.zero) a = (if a.val + 1 = m then K.zero else K.zero)
            rw [iterEndo_shiftVec]
            by_cases hra : r ≤ a.val <;> by_cases ha : a.val + 1 = m <;> simp [hra, ha]
          · rw [isBoundary_torsCouple0]
            exact Or.inl ⟨rfl, hmr⟩
  · constructor
    · rintro ⟨_, _, hx2⟩
      rw [isBoundary_torsCouple0] at hx2
      rcases hx2 with ⟨hcontra, _⟩ | hzero
      · cases hcontra
      · funext a
        have ha := congrFun hzero a
        change K.add (e' a) (K.neg K.zero) = K.zero at ha
        rw [fneg_zero, fadd_zero] at ha
        exact ha
    · intro he'
      refine ⟨(), rfl, ?_⟩
      rw [isBoundary_torsCouple0]
      right
      funext a
      change K.add (e' a) (K.neg K.zero) = K.zero
      rw [he', fneg_zero, K.zero_add]

def torsCouple (K : FieldData) (m : Nat) (hm : 0 < m) (p : Bool)
    (σ : K.F) (hσ : σ ≠ K.zero) : ExactCouple K (fun _ => EVec K 1) :=
  match p with
  | false => torsCouple0 K m hm σ hσ
  | true => flipParityCouple (torsCouple0 K m hm σ hσ)

theorem torsCouple_vecE (K : FieldData) (m : Nat) (hm : 0 < m) (p : Bool)
    (σ : K.F) (hσ : σ ≠ K.zero) :
    (torsCouple K m hm p σ hσ).vecE = fun _ => evecKVec K 1 := by
  cases p <;> rfl

theorem isCycle_torsCouple (K : FieldData) (m : Nat) (hm : 0 < m) (p : Bool)
    (σ : K.F) (hσ : σ ≠ K.zero) (r : Nat) (b : Bool) (e : EVec K 1) :
    IsCycle (torsCouple K m hm p σ hσ) r b e ↔ (b = !p ∨ r < m ∨ e = fun _ => K.zero) := by
  cases p
  · exact isCycle_torsCouple0 K m hm σ hσ r b e
  · unfold torsCouple
    rw [isCycle_flipParity, isCycle_torsCouple0]
    cases b <;> simp

theorem isBoundary_torsCouple (K : FieldData) (m : Nat) (hm : 0 < m) (p : Bool)
    (σ : K.F) (hσ : σ ≠ K.zero) (r : Nat) (b : Bool) (e : EVec K 1) :
    IsBoundary (torsCouple K m hm p σ hσ) r b e ↔ ((b = !p ∧ m ≤ r) ∨ e = fun _ => K.zero) := by
  cases p
  · exact isBoundary_torsCouple0 K m hm σ hσ r b e
  · unfold torsCouple
    rw [isBoundary_flipParity, isBoundary_torsCouple0]
    cases b <;> simp

theorem pageDiffRel_torsCouple (K : FieldData) (m : Nat) (hm : 0 < m) (p : Bool)
    (σ : K.F) (hσ : σ ≠ K.zero) (r : Nat) (b : Bool) (e e' : EVec K 1) :
    PageDiffRel (torsCouple K m hm p σ hσ) r b e e' ↔
      if b == p then
        if r + 1 < m then e' = fun _ => K.zero
        else if r + 1 = m then e' ⟨0, Nat.zero_lt_succ 0⟩ = K.mul σ (e ⟨0, Nat.zero_lt_succ 0⟩)
        else e = fun _ => K.zero
      else
        e' = fun _ => K.zero := by
  cases p
  · unfold torsCouple
    rw [pageDiffRel_torsCouple0]
    cases b <;> rfl
  · unfold torsCouple
    rw [pageDiffRel_flipParity, pageDiffRel_torsCouple0]
    cases b <;> rfl

def summandCouple (K : FieldData) : (s : Summand) → ExactCouple K (fun b => EVec K (summandDimE s b))
  | .free p => freeCouple K p
  | .tors m hm p => torsCouple K m hm p K.one K.zero_ne_one.symm

theorem summandCouple_vecE (K : FieldData) (s : Summand) :
    (summandCouple K s).vecE = fun b => evecKVec K (summandDimE s b) := by
  cases s with
  | free p => exact freeCouple_vecE K p
  | tors m hm p => exact torsCouple_vecE K m hm p K.one K.zero_ne_one.symm


theorem isCycle_summand_tors (K : FieldData) (m : Nat) (hm : 0 < m) (p : Bool) (r : Nat) (b : Bool)
    (e : EVec K (summandDimE (.tors m hm p) b)) :
    IsCycle (summandCouple K (.tors m hm p)) r b e ↔ (b = !p ∨ r < m ∨ e = fun _ => K.zero) :=
  isCycle_torsCouple K m hm p K.one K.zero_ne_one.symm r b e

theorem isBoundary_summand_tors (K : FieldData) (m : Nat) (hm : 0 < m) (p : Bool) (r : Nat) (b : Bool)
    (e : EVec K (summandDimE (.tors m hm p) b)) :
    IsBoundary (summandCouple K (.tors m hm p)) r b e ↔ ((b = !p ∧ m ≤ r) ∨ e = fun _ => K.zero) :=
  isBoundary_torsCouple K m hm p K.one K.zero_ne_one.symm r b e

theorem pageDiffRel_summand_tors (K : FieldData) (m : Nat) (hm : 0 < m) (p : Bool) (r : Nat) (b : Bool)
    (e : EVec K (summandDimE (.tors m hm p) b)) (e' : EVec K (summandDimE (.tors m hm p) (!b))) :
    PageDiffRel (summandCouple K (.tors m hm p)) r b e e' ↔
      if b == p then
        if r + 1 < m then e' = fun _ => K.zero
        else if r + 1 = m then e' ⟨0, Nat.zero_lt_succ 0⟩ = K.mul K.one (e ⟨0, Nat.zero_lt_succ 0⟩)
        else e = fun _ => K.zero
      else
        e' = fun _ => K.zero :=
  pageDiffRel_torsCouple K m hm p K.one K.zero_ne_one.symm r b e e'

end ElementaryCouples


section PairTensorProofs

def finZeroFree (p : Bool) : Fin (summandDimE (.free p) p) :=
  ⟨0, by cases p <;> decide⟩

theorem evec1_eq_zero_iff (K : FieldData) (u : EVec K 1) :
    u = (fun _ => K.zero) ↔ u ⟨0, Nat.zero_lt_succ 0⟩ = K.zero := by
  constructor
  · intro h; rw [h]
  · intro h; funext a; have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha, h]

def freeFreeEquiv (K : FieldData) (p₁ p₂ b : Bool) :
    Equiv (GradedTensor K (summandDimE (.free p₁)) (summandDimE (.free p₂)) b)
          (EVec K (summandDimE (.free (xor p₁ p₂)) b)) :=
  match p₁, p₂, b with
  | false, false, false => {
      toFun := fun x _ => x.1 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
      invFun := fun u => (fun _ _ => u ⟨0, Nat.zero_lt_succ 0⟩, fun a _ => Fin.elim0 a)
      left_inv := fun x => Prod.ext
        (funext fun a => funext fun c => by
          have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
          rw [ha, hc])
        (funext fun a => Fin.elim0 a)
      right_inv := fun u => funext fun a => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha]
    }
  | false, false, true => {
      toFun := fun _ a => Fin.elim0 a
      invFun := fun _ => (fun _ c => Fin.elim0 c, fun a _ => Fin.elim0 a)
      left_inv := fun _ => Prod.ext (funext fun _ => funext fun c => Fin.elim0 c) (funext fun a => Fin.elim0 a)
      right_inv := fun _ => funext fun a => Fin.elim0 a
    }
  | false, true, false => {
      toFun := fun _ a => Fin.elim0 a
      invFun := fun _ => (fun _ c => Fin.elim0 c, fun a _ => Fin.elim0 a)
      left_inv := fun _ => Prod.ext (funext fun _ => funext fun c => Fin.elim0 c) (funext fun a => Fin.elim0 a)
      right_inv := fun _ => funext fun a => Fin.elim0 a
    }
  | false, true, true => {
      toFun := fun x _ => x.1 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
      invFun := fun u => (fun _ _ => u ⟨0, Nat.zero_lt_succ 0⟩, fun a _ => Fin.elim0 a)
      left_inv := fun x => Prod.ext
        (funext fun a => funext fun c => by
          have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
          rw [ha, hc])
        (funext fun a => Fin.elim0 a)
      right_inv := fun u => funext fun a => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha]
    }
  | true, false, false => {
      toFun := fun _ a => Fin.elim0 a
      invFun := fun _ => (fun a _ => Fin.elim0 a, fun _ c => Fin.elim0 c)
      left_inv := fun _ => Prod.ext (funext fun a => Fin.elim0 a) (funext fun _ => funext fun c => Fin.elim0 c)
      right_inv := fun _ => funext fun a => Fin.elim0 a
    }
  | true, false, true => {
      toFun := fun x _ => x.2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
      invFun := fun u => (fun a _ => Fin.elim0 a, fun _ _ => u ⟨0, Nat.zero_lt_succ 0⟩)
      left_inv := fun x => Prod.ext
        (funext fun a => Fin.elim0 a)
        (funext fun a => funext fun c => by
          have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
          rw [ha, hc])
      right_inv := fun u => funext fun a => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha]
    }
  | true, true, false => {
      toFun := fun x _ => x.2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
      invFun := fun u => (fun a _ => Fin.elim0 a, fun _ _ => u ⟨0, Nat.zero_lt_succ 0⟩)
      left_inv := fun x => Prod.ext
        (funext fun a => Fin.elim0 a)
        (funext fun a => funext fun c => by
          have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
          rw [ha, hc])
      right_inv := fun u => funext fun a => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha]
    }
  | true, true, true => {
      toFun := fun _ a => Fin.elim0 a
      invFun := fun _ => (fun a _ => Fin.elim0 a, fun _ c => Fin.elim0 c)
      left_inv := fun _ => Prod.ext (funext fun a => Fin.elim0 a) (funext fun _ => funext fun c => Fin.elim0 c)
      right_inv := fun _ => funext fun a => Fin.elim0 a
    }

theorem pairTensorSpec_free_free (K : FieldData) (p₁ p₂ : Bool) :
    ∃ C₁₂ : ExactCouple K (fun b => GradedTensor K (summandDimE (.free p₁)) (summandDimE (.free p₂)) b),
      TensorSpec K (summandPageDim (.free p₁)) (summandPageDim (.free p₂))
        (summandCouple K (.free p₁)) (summandCouple K (.free p₂)) C₁₂ := by
  let hadd : ∀ b x y, freeFreeEquiv K p₁ p₂ b ((gradedKVec K _ _ b).add x y) =
      ((freeCouple K (xor p₁ p₂)).vecE b).add (freeFreeEquiv K p₁ p₂ b x) (freeFreeEquiv K p₁ p₂ b y) := by
    intro b x y
    rw [freeCouple_vecE]
    cases p₁ <;> cases p₂ <;> cases b <;> (try rfl) <;> (funext a; exact Fin.elim0 a)
  let hsmul : ∀ b a x, freeFreeEquiv K p₁ p₂ b ((gradedKVec K _ _ b).smul a x) =
      ((freeCouple K (xor p₁ p₂)).vecE b).smul a (freeFreeEquiv K p₁ p₂ b x) := by
    intro b a x
    rw [freeCouple_vecE]
    cases p₁ <;> cases p₂ <;> cases b <;> (try rfl) <;> (funext i; exact Fin.elim0 i)
  let C₁₂ := transportCouple (freeCouple K (xor p₁ p₂))
    (fun b => gradedKVec K (summandDimE (.free p₁)) (summandDimE (.free p₂)) b)
    (fun b => freeFreeEquiv K p₁ p₂ b) hadd hsmul
  refine ⟨C₁₂, freeCouple_vecE K p₁, freeCouple_vecE K p₂, rfl, ?_⟩
  intro r b
  have hdim : summandPageDim (.free p₁) r false * summandPageDim (.free p₂) r b +
              summandPageDim (.free p₁) r true * summandPageDim (.free p₂) r (!b) =
              summandDimE (.free (xor p₁ p₂)) b := by
    cases p₁ <;> cases p₂ <;> cases b <;> rfl
  let castE := evecCastEquiv K hdim
  constructor
  · refine ⟨fun v => (freeFreeEquiv K p₁ p₂ b).symm (castE v),
            fun e => castE.symm (freeFreeEquiv K p₁ p₂ b e),
            ?_, ?_, ?_, ?_⟩
    · intro v
      rw [isCycle_transportCouple]
      exact isCycle_freeCouple K (xor p₁ p₂) r b _
    · intro e he
      rw [isBoundary_transportCouple, isBoundary_freeCouple] at he
      dsimp only
      rw [he]
      rfl
    · intro v
      simp only [(freeFreeEquiv K p₁ p₂ b).apply_symm_apply, castE.symm_apply_apply]
    · intro e _
      rw [isBoundary_transportCouple, isBoundary_freeCouple]
      have hneg : ∀ x, freeFreeEquiv K p₁ p₂ b ((gradedKVec K _ _ b).neg x) =
          ((freeCouple K (xor p₁ p₂)).vecE b).neg (freeFreeEquiv K p₁ p₂ b x) := by
        intro x
        rw [← vneg_one_smul (gradedKVec K _ _ b), hsmul, vneg_one_smul ((freeCouple K (xor p₁ p₂)).vecE b)]
      change freeFreeEquiv K p₁ p₂ b ((gradedKVec K _ _ b).add e ((gradedKVec K _ _ b).neg _)) = _
      rw [hadd, hneg, (freeFreeEquiv K p₁ p₂ b).apply_symm_apply, castE.apply_symm_apply]
      rw [vadd_right_neg, freeCouple_vecE]
      rfl
  · intro p q u v
    refine ⟨fun _ _ => ?_, fun h => ?_, fun u' v' hu' hv' => ?_⟩
    · rw [isCycle_transportCouple]
      exact isCycle_freeCouple K (xor p₁ p₂) r (xor p q) _
    · rw [isBoundary_transportCouple, isBoundary_freeCouple]
      rcases h with ⟨hu, _⟩ | ⟨_, hv⟩
      · rw [summandCouple, isBoundary_freeCouple] at hu
        rw [hu]
        cases p₁ <;> cases p₂ <;> cases p <;> cases q <;> funext a <;>
          (try exact Fin.elim0 a) <;> (try rfl) <;> exact fzero_mul K _
      · rw [summandCouple, isBoundary_freeCouple] at hv
        rw [hv]
        cases p₁ <;> cases p₂ <;> cases p <;> cases q <;> funext a <;>
          (try exact Fin.elim0 a) <;> (try rfl) <;> exact fmul_zero K _
    · rw [summandCouple, pageDiffRel_freeCouple] at hu' hv'
      rw [pageDiffRel_transportCouple, pageDiffRel_freeCouple, hu', hv']
      cases p₁ <;> cases p₂ <;> cases p <;> cases q <;> funext a <;>
        (try exact Fin.elim0 a) <;>
        (try (change K.add (K.mul K.zero _) (K.mul _ K.zero) = K.zero;
              rw [fzero_mul, fmul_zero, K.zero_add])) <;>
        (try (change K.add K.zero (K.mul _ (K.mul _ K.zero)) = K.zero;
              rw [fmul_zero, fmul_zero, K.zero_add]))

def freeTorsEquiv (K : FieldData) (p₁ : Bool) (s : Nat) (hs : 0 < s) (p₂ b : Bool) :
    Equiv (GradedTensor K (summandDimE (.free p₁)) (summandDimE (.tors s hs p₂)) b) (EVec K 1) :=
  match p₁ with
  | false => {
      toFun := fun x _ => x.1 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
      invFun := fun u => (fun _ _ => u ⟨0, Nat.zero_lt_succ 0⟩, fun a _ => Fin.elim0 a)
      left_inv := fun x => Prod.ext
        (funext fun a => funext fun c => by
          have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
          rw [ha, hc])
        (funext fun a => Fin.elim0 a)
      right_inv := fun u => funext fun a => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha]
    }
  | true => {
      toFun := fun x _ => x.2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
      invFun := fun u => (fun a _ => Fin.elim0 a, fun _ _ => u ⟨0, Nat.zero_lt_succ 0⟩)
      left_inv := fun x => Prod.ext
        (funext fun a => Fin.elim0 a)
        (funext fun a => funext fun c => by
          have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
          rw [ha, hc])
      right_inv := fun u => funext fun a => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha]
    }

theorem pairTensorSpec_free_tors (K : FieldData) (p₁ : Bool) (s : Nat) (hs : 0 < s) (p₂ : Bool) :
    ∃ C₁₂ : ExactCouple K (fun b => GradedTensor K (summandDimE (.free p₁)) (summandDimE (.tors s hs p₂)) b),
      TensorSpec K (summandPageDim (.free p₁)) (summandPageDim (.tors s hs p₂))
        (summandCouple K (.free p₁)) (summandCouple K (.tors s hs p₂)) C₁₂ := by
  let σ := koszulSign K p₁
  let hσ := koszulSign_ne_zero K p₁
  let base := torsCouple K s hs (xor p₁ p₂) σ hσ
  let φ := fun b => freeTorsEquiv K p₁ s hs p₂ b
  let hadd : ∀ b x y, φ b ((gradedKVec K (summandDimE (.free p₁)) (summandDimE (.tors s hs p₂)) b).add x y) =
      (base.vecE b).add (φ b x) (φ b y) := by
    intro b x y
    rw [torsCouple_vecE]
    cases p₁ <;> rfl
  let hsmul : ∀ b a x, φ b ((gradedKVec K (summandDimE (.free p₁)) (summandDimE (.tors s hs p₂)) b).smul a x) =
      (base.vecE b).smul a (φ b x) := by
    intro b a x
    rw [torsCouple_vecE]
    cases p₁ <;> rfl
  let C₁₂ := transportCouple base
    (fun b => gradedKVec K (summandDimE (.free p₁)) (summandDimE (.tors s hs p₂)) b)
    φ hadd hsmul
  refine ⟨C₁₂, freeCouple_vecE K p₁, torsCouple_vecE K s hs p₂ K.one K.zero_ne_one.symm, rfl, ?_⟩
  intro r b
  have hdim : summandPageDim (.free p₁) r false * summandPageDim (.tors s hs p₂) r b +
              summandPageDim (.free p₁) r true * summandPageDim (.tors s hs p₂) r (!b) =
              if r < s then 1 else 0 := by
    cases p₁ <;> by_cases hrs : r < s <;> simp [summandPageDim, hrs]
  constructor
  · by_cases hrs : r < s
    · have hdim1 : summandPageDim (.free p₁) r false * summandPageDim (.tors s hs p₂) r b +
                   summandPageDim (.free p₁) r true * summandPageDim (.tors s hs p₂) r (!b) = 1 := by
        rw [hdim, if_pos hrs]
      let castE := evecCastEquiv K hdim1
      refine ⟨fun v => (φ b).symm (castE v),
              fun e => castE.symm (φ b e), ?_, ?_, ?_, ?_⟩
      · intro v
        rw [isCycle_transportCouple, isCycle_torsCouple]
        exact Or.inr (Or.inl hrs)
      · intro e he
        rw [isBoundary_transportCouple, isBoundary_torsCouple] at he
        rcases he with ⟨_, hsr⟩ | hzero
        · omega
        · dsimp only; rw [hzero]; rfl
      · intro v
        simp only [(φ b).apply_symm_apply, castE.symm_apply_apply]
      · intro e _
        rw [isBoundary_transportCouple, isBoundary_torsCouple]
        right
        have hneg : ∀ x, φ b ((gradedKVec K _ _ b).neg x) =
            (base.vecE b).neg (φ b x) := by
          intro x
          rw [← vneg_one_smul (gradedKVec K _ _ b), hsmul, vneg_one_smul (base.vecE b)]
        change φ b ((gradedKVec K _ _ b).add e ((gradedKVec K _ _ b).neg _)) = _
        rw [hadd, hneg, (φ b).apply_symm_apply, castE.apply_symm_apply, vadd_right_neg, torsCouple_vecE]
        rfl
    · have hdim0 : summandPageDim (.free p₁) r false * summandPageDim (.tors s hs p₂) r b +
                   summandPageDim (.free p₁) r true * summandPageDim (.tors s hs p₂) r (!b) = 0 := by
        rw [hdim, if_neg hrs]
      refine ⟨fun _ => (gradedKVec K _ _ b).zero, fun _ _ => K.zero, ?_, fun _ _ => rfl, ?_, ?_⟩
      · intro _
        rw [isCycle_transportCouple, isCycle_torsCouple]
        right; right
        cases p₁ <;> rfl
      · intro v
        funext i
        exact Fin.elim0 ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hdim0⟩
      · intro e he
        rw [isCycle_transportCouple, isCycle_torsCouple] at he
        rw [isBoundary_transportCouple, isBoundary_torsCouple]
        have hsub : (gradedKVec K (summandDimE (.free p₁)) (summandDimE (.tors s hs p₂)) b).add e
            ((gradedKVec K (summandDimE (.free p₁)) (summandDimE (.tors s hs p₂)) b).neg
              (gradedKVec K (summandDimE (.free p₁)) (summandDimE (.tors s hs p₂)) b).zero) = e := by
          have h0 : (gradedKVec K (summandDimE (.free p₁)) (summandDimE (.tors s hs p₂)) b).neg
              (gradedKVec K (summandDimE (.free p₁)) (summandDimE (.tors s hs p₂)) b).zero =
              (gradedKVec K (summandDimE (.free p₁)) (summandDimE (.tors s hs p₂)) b).zero := by
            rw [← vneg_one_smul, vsmul_zero]
          rw [h0, vadd_zero]
        dsimp only [C₁₂, transportCouple]
        rw [hsub]
        rcases he with hb | hlt | h0
        · exact Or.inl ⟨hb, by omega⟩
        · exact absurd hlt hrs
        · exact Or.inr h0
  · intro p q u v
    refine ⟨?_, ?_, ?_⟩
    · intro _ hv
      rw [isCycle_summand_tors] at hv
      rw [isCycle_transportCouple, isCycle_torsCouple]
      by_cases hp : p = p₁
      · subst hp
        rcases hv with hq | hrs | hv0
        · left; subst hq; cases p <;> cases p₂ <;> rfl
        · exact Or.inr (Or.inl hrs)
        · right; right
          rw [hv0]
          cases p <;> cases q <;> funext _ <;> exact fmul_zero K _
      · right; right
        have hu0 : u = fun _ => K.zero := by
          funext a
          have hdim0 : summandDimE (.free p₁) p = 0 := by cases p₁ <;> cases p <;> simp_all [summandDimE]
          exact Fin.elim0 ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hdim0⟩
        rw [hu0]
        cases p₁ <;> cases p <;> cases q <;> funext _ <;>
          (try exact fzero_mul K _) <;> (try rfl)
    · intro h
      rw [isBoundary_transportCouple, isBoundary_torsCouple]
      rcases h with ⟨hu, _⟩ | ⟨_, hv⟩
      · rw [summandCouple, isBoundary_freeCouple] at hu
        right
        rw [hu]
        cases p₁ <;> cases p <;> cases q <;> funext _ <;>
          (try exact fzero_mul K _) <;> (try rfl)
      · rw [isBoundary_summand_tors] at hv
        by_cases hp : p = p₁
        · subst hp
          rcases hv with ⟨hq, hsr⟩ | hv0
          · left; refine ⟨?_, hsr⟩; subst hq; cases p <;> cases p₂ <;> rfl
          · right; rw [hv0]; cases p <;> cases q <;> funext _ <;> exact fmul_zero K _
        · right
          have hu0 : u = fun _ => K.zero := by
            funext a
            have hdim0 : summandDimE (.free p₁) p = 0 := by cases p₁ <;> cases p <;> simp_all [summandDimE]
            exact Fin.elim0 ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hdim0⟩
          rw [hu0]
          cases p₁ <;> cases p <;> cases q <;> funext _ <;>
            (try exact fzero_mul K _) <;> (try rfl)
    · intro u' v' hu' hv'
      rw [summandCouple, pageDiffRel_freeCouple] at hu'
      rw [pageDiffRel_summand_tors] at hv'
      rw [pageDiffRel_transportCouple, pageDiffRel_torsCouple]
      by_cases hp : p = p₁
      · subst hp
        have hxor_eq : (xor p q == xor p p₂) = (q == p₂) := by cases p <;> cases q <;> cases p₂ <;> rfl
        rw [hxor_eq]
        have hrhs : φ (!(xor p q))
            (gradedAdd K (pureGradedLeft K p q u' v)
              (gradedSmul K (koszulSign K p) (pureGradedRight K p q u v'))) =
            fun _ => K.mul (koszulSign K p) (K.mul (u (finZeroFree p)) (v' ⟨0, Nat.zero_lt_succ 0⟩)) := by
          have hu0' : u' = fun _ => K.zero := hu'
          clear hu' hv'
          rw [hu0']
          cases p <;> cases q <;> funext _ <;>
            (change K.add K.zero (K.mul _ (K.mul _ _)) = _; rw [K.zero_add]; rfl)
        have hlhs : φ (xor p q) (pureGraded K p q u v) =
            fun _ => K.mul (u (finZeroFree p)) (v ⟨0, Nat.zero_lt_succ 0⟩) := by
          cases p <;> cases q <;> rfl
        rw [hrhs, hlhs]
        clear hrhs hlhs
        by_cases hqp : q == p₂
        · simp only [hqp, ↓reduceIte] at hv' ⊢
          by_cases hlt : r + 1 < s
          · simp only [hlt, ↓reduceIte] at hv' ⊢
            rw [hv']; funext _; rw [fmul_zero, fmul_zero]
          · simp only [hlt, ↓reduceIte] at hv' ⊢
            by_cases heq : r + 1 = s
            · simp only [heq, ↓reduceIte] at hv' ⊢
              rw [hv', K.one_mul]
            · simp only [heq, ↓reduceIte] at hv' ⊢
              rw [hv']; funext _; exact fmul_zero K _
        · simp only [hqp] at hv' ⊢
          change (fun _ => K.mul (koszulSign K p) (K.mul (u (finZeroFree p)) (v' ⟨0, Nat.zero_lt_succ 0⟩))) = _
          rw [hv']; funext _; rw [fmul_zero, fmul_zero]
      · have hu0 : u = fun _ => K.zero := by
          funext a
          have hdim0 : summandDimE (.free p₁) p = 0 := by cases p₁ <;> cases p <;> simp_all [summandDimE]
          exact Fin.elim0 ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hdim0⟩
        have hlhs0 : φ (xor p q) (pureGraded K p q u v) = fun _ => K.zero := by
          rw [hu0]; cases p₁ <;> cases p <;> cases q <;> funext _ <;> (try rfl) <;> exact fzero_mul K _
        have hrhs0 : φ (!(xor p q))
            (gradedAdd K (pureGradedLeft K p q u' v)
              (gradedSmul K (koszulSign K p) (pureGradedRight K p q u v'))) = fun _ => K.zero := by
          rw [hu', hu0]
          cases p₁ <;> cases p <;> (try exact absurd rfl hp) <;> cases q <;> funext _ <;>
            (change K.add (K.mul K.zero _) (K.mul _ K.zero) = K.zero; rw [fzero_mul, fmul_zero, K.zero_add])
        rw [hlhs0, hrhs0]
        split
        · split
          · rfl
          · split
            · exact (fmul_zero K _).symm
            · rfl
        · rfl

def torsFreeEquiv (K : FieldData) (m : Nat) (hm : 0 < m) (p₁ p₂ b : Bool) :
    Equiv (GradedTensor K (summandDimE (.tors m hm p₁)) (summandDimE (.free p₂)) b) (EVec K 1) :=
  match p₂, b with
  | false, false => {
      toFun := fun x _ => x.1 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
      invFun := fun u => (fun _ _ => u ⟨0, Nat.zero_lt_succ 0⟩, fun _ c => Fin.elim0 c)
      left_inv := fun x => Prod.ext
        (funext fun a => funext fun c => by
          have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
          rw [ha, hc])
        (funext fun _ => funext fun c => Fin.elim0 c)
      right_inv := fun u => funext fun a => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha]
    }
  | false, true => {
      toFun := fun x _ => x.2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
      invFun := fun u => (fun _ c => Fin.elim0 c, fun _ _ => u ⟨0, Nat.zero_lt_succ 0⟩)
      left_inv := fun x => Prod.ext
        (funext fun _ => funext fun c => Fin.elim0 c)
        (funext fun a => funext fun c => by
          have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
          rw [ha, hc])
      right_inv := fun u => funext fun a => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha]
    }
  | true, false => {
      toFun := fun x _ => x.2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
      invFun := fun u => (fun _ c => Fin.elim0 c, fun _ _ => u ⟨0, Nat.zero_lt_succ 0⟩)
      left_inv := fun x => Prod.ext
        (funext fun _ => funext fun c => Fin.elim0 c)
        (funext fun a => funext fun c => by
          have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
          rw [ha, hc])
      right_inv := fun u => funext fun a => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha]
    }
  | true, true => {
      toFun := fun x _ => x.1 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
      invFun := fun u => (fun _ _ => u ⟨0, Nat.zero_lt_succ 0⟩, fun _ c => Fin.elim0 c)
      left_inv := fun x => Prod.ext
        (funext fun a => funext fun c => by
          have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
          rw [ha, hc])
        (funext fun _ => funext fun c => Fin.elim0 c)
      right_inv := fun u => funext fun a => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha]
    }

theorem pairTensorSpec_tors_free (K : FieldData) (m : Nat) (hm : 0 < m) (p₁ p₂ : Bool) :
    ∃ C₁₂ : ExactCouple K (fun b => GradedTensor K (summandDimE (.tors m hm p₁)) (summandDimE (.free p₂)) b),
      TensorSpec K (summandPageDim (.tors m hm p₁)) (summandPageDim (.free p₂))
        (summandCouple K (.tors m hm p₁)) (summandCouple K (.free p₂)) C₁₂ := by
  let base := torsCouple K m hm (xor p₁ p₂) K.one K.zero_ne_one.symm
  let φ := fun b => torsFreeEquiv K m hm p₁ p₂ b
  let hadd : ∀ b x y, φ b ((gradedKVec K (summandDimE (.tors m hm p₁)) (summandDimE (.free p₂)) b).add x y) =
      (base.vecE b).add (φ b x) (φ b y) := by
    intro b x y
    rw [torsCouple_vecE]
    cases p₂ <;> cases b <;> rfl
  let hsmul : ∀ b a x, φ b ((gradedKVec K (summandDimE (.tors m hm p₁)) (summandDimE (.free p₂)) b).smul a x) =
      (base.vecE b).smul a (φ b x) := by
    intro b a x
    rw [torsCouple_vecE]
    cases p₂ <;> cases b <;> rfl
  let C₁₂ := transportCouple base
    (fun b => gradedKVec K (summandDimE (.tors m hm p₁)) (summandDimE (.free p₂)) b)
    φ hadd hsmul
  refine ⟨C₁₂, torsCouple_vecE K m hm p₁ K.one K.zero_ne_one.symm, freeCouple_vecE K p₂, rfl, ?_⟩
  intro r b
  have hdim : summandPageDim (.tors m hm p₁) r false * summandPageDim (.free p₂) r b +
              summandPageDim (.tors m hm p₁) r true * summandPageDim (.free p₂) r (!b) =
              if r < m then 1 else 0 := by
    cases p₂ <;> cases b <;> by_cases hrm : r < m <;> simp [summandPageDim, hrm]
  constructor
  · by_cases hrm : r < m
    · have hdim1 : summandPageDim (.tors m hm p₁) r false * summandPageDim (.free p₂) r b +
                   summandPageDim (.tors m hm p₁) r true * summandPageDim (.free p₂) r (!b) = 1 := by
        rw [hdim, if_pos hrm]
      let castE := evecCastEquiv K hdim1
      refine ⟨fun v => (φ b).symm (castE v),
              fun e => castE.symm (φ b e), ?_, ?_, ?_, ?_⟩
      · intro v
        rw [isCycle_transportCouple, isCycle_torsCouple]
        exact Or.inr (Or.inl hrm)
      · intro e he
        rw [isBoundary_transportCouple, isBoundary_torsCouple] at he
        rcases he with ⟨_, hmr⟩ | hzero
        · omega
        · dsimp only; rw [hzero]; rfl
      · intro v
        simp only [(φ b).apply_symm_apply, castE.symm_apply_apply]
      · intro e _
        rw [isBoundary_transportCouple, isBoundary_torsCouple]
        right
        have hneg : ∀ x, φ b ((gradedKVec K _ _ b).neg x) =
            (base.vecE b).neg (φ b x) := by
          intro x
          rw [← vneg_one_smul (gradedKVec K _ _ b), hsmul, vneg_one_smul (base.vecE b)]
        change φ b ((gradedKVec K _ _ b).add e ((gradedKVec K _ _ b).neg _)) = _
        rw [hadd, hneg, (φ b).apply_symm_apply, castE.apply_symm_apply, vadd_right_neg, torsCouple_vecE]
        rfl
    · have hdim0 : summandPageDim (.tors m hm p₁) r false * summandPageDim (.free p₂) r b +
                   summandPageDim (.tors m hm p₁) r true * summandPageDim (.free p₂) r (!b) = 0 := by
        rw [hdim, if_neg hrm]
      refine ⟨fun _ => (gradedKVec K _ _ b).zero, fun _ _ => K.zero, ?_, fun _ _ => rfl, ?_, ?_⟩
      · intro _
        rw [isCycle_transportCouple, isCycle_torsCouple]
        right; right
        cases p₂ <;> cases b <;> rfl
      · intro v
        funext i
        exact Fin.elim0 ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hdim0⟩
      · intro e he
        rw [isCycle_transportCouple, isCycle_torsCouple] at he
        rw [isBoundary_transportCouple, isBoundary_torsCouple]
        have hsub : (gradedKVec K (summandDimE (.tors m hm p₁)) (summandDimE (.free p₂)) b).add e
            ((gradedKVec K (summandDimE (.tors m hm p₁)) (summandDimE (.free p₂)) b).neg
              (gradedKVec K (summandDimE (.tors m hm p₁)) (summandDimE (.free p₂)) b).zero) = e := by
          have h0 : (gradedKVec K (summandDimE (.tors m hm p₁)) (summandDimE (.free p₂)) b).neg
              (gradedKVec K (summandDimE (.tors m hm p₁)) (summandDimE (.free p₂)) b).zero =
              (gradedKVec K (summandDimE (.tors m hm p₁)) (summandDimE (.free p₂)) b).zero := by
            rw [← vneg_one_smul, vsmul_zero]
          rw [h0, vadd_zero]
        dsimp only [C₁₂, transportCouple]
        rw [hsub]
        rcases he with hb | hlt | h0
        · exact Or.inl ⟨hb, by omega⟩
        · exact absurd hlt hrm
        · exact Or.inr h0
  · intro p q u v
    refine ⟨?_, ?_, ?_⟩
    · intro hu _
      rw [isCycle_summand_tors] at hu
      rw [isCycle_transportCouple, isCycle_torsCouple]
      by_cases hq : q = p₂
      · subst hq
        rcases hu with hp | hrm | hu0
        · left; subst hp; cases p₁ <;> cases q <;> rfl
        · exact Or.inr (Or.inl hrm)
        · right; right
          rw [hu0]
          cases p <;> cases q <;> funext _ <;> exact fzero_mul K _
      · right; right
        have hv0 : v = fun _ => K.zero := by
          funext a
          have hdim0 : summandDimE (.free p₂) q = 0 := by cases p₂ <;> cases q <;> simp_all [summandDimE]
          exact Fin.elim0 ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hdim0⟩
        rw [hv0]
        cases p₂ <;> cases p <;> cases q <;> funext _ <;> (try rfl) <;> exact fmul_zero K _
    · intro h
      rw [isBoundary_transportCouple, isBoundary_torsCouple]
      rcases h with ⟨hu, _⟩ | ⟨_, hv⟩
      · rw [isBoundary_summand_tors] at hu
        by_cases hq : q = p₂
        · subst hq
          rcases hu with ⟨hp, hmr⟩ | hu0
          · left; refine ⟨?_, hmr⟩; subst hp; cases p₁ <;> cases q <;> rfl
          · right; rw [hu0]; cases p <;> cases q <;> funext _ <;> exact fzero_mul K _
        · right
          have hv0 : v = fun _ => K.zero := by
            funext a
            have hdim0 : summandDimE (.free p₂) q = 0 := by cases p₂ <;> cases q <;> simp_all [summandDimE]
            exact Fin.elim0 ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hdim0⟩
          rw [hv0]
          cases p₂ <;> cases p <;> cases q <;> funext _ <;> (try rfl) <;> exact fmul_zero K _
      · rw [summandCouple, isBoundary_freeCouple] at hv
        right
        rw [hv]
        cases p₂ <;> cases p <;> cases q <;> funext _ <;> (try rfl) <;> exact fmul_zero K _
    · intro u' v' hu' hv'
      rw [pageDiffRel_summand_tors] at hu'
      rw [summandCouple, pageDiffRel_freeCouple] at hv'
      rw [pageDiffRel_transportCouple, pageDiffRel_torsCouple]
      by_cases hq : q = p₂
      · subst hq
        have hxor_eq : (xor p q == xor p₁ q) = (p == p₁) := by cases p <;> cases p₁ <;> cases q <;> rfl
        rw [hxor_eq]
        have hrhs : φ (!(xor p q))
            (gradedAdd K (pureGradedLeft K p q u' v)
              (gradedSmul K (koszulSign K p) (pureGradedRight K p q u v'))) =
            fun _ => K.mul (u' ⟨0, Nat.zero_lt_succ 0⟩) (v (finZeroFree q)) := by
          have hv0' : v' = fun _ => K.zero := hv'
          clear hu' hv'
          rw [hv0']
          cases p <;> cases q <;> funext _ <;>
            (change K.add (K.mul _ _) (K.mul _ K.zero) = _; rw [fmul_zero, fadd_zero]; rfl)
        have hlhs : φ (xor p q) (pureGraded K p q u v) =
            fun _ => K.mul (u ⟨0, Nat.zero_lt_succ 0⟩) (v (finZeroFree q)) := by
          cases p <;> cases q <;> rfl
        rw [hrhs, hlhs]
        clear hrhs hlhs
        by_cases hpp : p == p₁
        · simp only [hpp, ↓reduceIte] at hu' ⊢
          by_cases hlt : r + 1 < m
          · simp only [hlt, ↓reduceIte] at hu' ⊢
            rw [hu']; funext _; exact fzero_mul K _
          · simp only [hlt, ↓reduceIte] at hu' ⊢
            by_cases heq : r + 1 = m
            · simp only [heq, ↓reduceIte] at hu' ⊢
              rw [hu', K.one_mul, K.one_mul]
            · simp only [heq, ↓reduceIte] at hu' ⊢
              rw [hu']; funext _; exact fzero_mul K _
        · simp only [hpp] at hu' ⊢
          change (fun _ => K.mul (u' ⟨0, Nat.zero_lt_succ 0⟩) (v (finZeroFree q))) = _
          rw [hu']; funext _; exact fzero_mul K _
      · have hv0 : v = fun _ => K.zero := by
          funext a
          have hdim0 : summandDimE (.free p₂) q = 0 := by cases p₂ <;> cases q <;> simp_all [summandDimE]
          exact Fin.elim0 ⟨a.val, Nat.lt_of_lt_of_eq a.isLt hdim0⟩
        have hlhs0 : φ (xor p q) (pureGraded K p q u v) = fun _ => K.zero := by
          rw [hv0]; cases p₂ <;> cases p <;> cases q <;> funext _ <;> (try rfl) <;> exact fmul_zero K _
        have hrhs0 : φ (!(xor p q))
            (gradedAdd K (pureGradedLeft K p q u' v)
              (gradedSmul K (koszulSign K p) (pureGradedRight K p q u v'))) = fun _ => K.zero := by
          rw [hv', hv0]
          cases p₂ <;> cases q <;> (try exact absurd rfl hq) <;> cases p <;> funext _ <;>
            (change K.add K.zero (K.mul _ (K.mul _ K.zero)) = K.zero; rw [fmul_zero, fmul_zero, K.zero_add])
        rw [hlhs0, hrhs0]
        split
        · split
          · rfl
          · split
            · exact (fmul_zero K _).symm
            · rfl
        · rfl


def torsTorsBaseEquiv (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ b : Bool) :
    Equiv (GradedTensor K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b)
          (EVec K 1 × EVec K 1) :=
  if b == p₂ then {
    toFun := fun x => (fun _ => x.1 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩,
                       fun _ => x.2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)
    invFun := fun y => (fun _ _ => y.1 ⟨0, Nat.zero_lt_succ 0⟩,
                        fun _ _ => y.2 ⟨0, Nat.zero_lt_succ 0⟩)
    left_inv := fun x => Prod.ext
      (funext fun a => funext fun c => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
        have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
        rw [ha, hc])
      (funext fun a => funext fun c => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
        have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
        rw [ha, hc])
    right_inv := fun y => Prod.ext
      (funext fun a => by have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha])
      (funext fun a => by have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha])
  } else {
    toFun := fun x => (fun _ => x.2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩,
                       fun _ => x.1 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)
    invFun := fun y => (fun _ _ => y.2 ⟨0, Nat.zero_lt_succ 0⟩,
                        fun _ _ => y.1 ⟨0, Nat.zero_lt_succ 0⟩)
    left_inv := fun x => Prod.ext
      (funext fun a => funext fun c => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
        have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
        rw [ha, hc])
      (funext fun a => funext fun c => by
        have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
        have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
        rw [ha, hc])
    right_inv := fun y => Prod.ext
      (funext fun a => by have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha])
      (funext fun a => by have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt); rw [ha])
  }

def swapEVec1Equiv (K : FieldData) : Equiv (EVec K 1 × EVec K 1) (EVec K 1 × EVec K 1) where
  toFun := fun y => (y.2, y.1)
  invFun := fun y => (y.2, y.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def shearEVec1Equiv (K : FieldData) (σ : K.F) : Equiv (EVec K 1 × EVec K 1) (EVec K 1 × EVec K 1) where
  toFun := fun y => (y.1, fun i => K.add (y.2 i) (K.neg (K.mul σ (y.1 i))))
  invFun := fun y => (y.1, fun i => K.add (y.2 i) (K.mul σ (y.1 i)))
  left_inv := fun y => Prod.ext rfl (funext fun i => by
    dsimp only
    rw [K.add_assoc, K.add_comm (K.neg (K.mul σ (y.1 i))), fadd_right_neg, fadd_zero])
  right_inv := fun y => Prod.ext rfl (funext fun i => by
    dsimp only
    rw [K.add_assoc, fadd_right_neg, fadd_zero])

def torsTorsModeEquiv (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ : Bool) (mode : Nat) (b : Bool) :
    Equiv (GradedTensor K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b)
          (EVec K 1 × EVec K 1) :=
  let e0 := torsTorsBaseEquiv K r hr p₁ s hs p₂ b
  if b == xor p₁ p₂ then e0
  else match mode with
    | 0 => e0
    | 1 => e0.trans (swapEVec1Equiv K)
    | _ => e0.trans (shearEVec1Equiv K (koszulSign K p₁))

theorem torsTorsModeEquiv_1_apply (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ b : Bool) (x) :
    torsTorsModeEquiv K r hr p₁ s hs p₂ 1 b x =
      if b == xor p₁ p₂ then torsTorsBaseEquiv K r hr p₁ s hs p₂ b x
      else swapEVec1Equiv K (torsTorsBaseEquiv K r hr p₁ s hs p₂ b x) := by
  unfold torsTorsModeEquiv
  split <;> rfl

theorem torsTorsModeEquiv_2_apply (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ b : Bool) (x) :
    torsTorsModeEquiv K r hr p₁ s hs p₂ 2 b x =
      if b == xor p₁ p₂ then torsTorsBaseEquiv K r hr p₁ s hs p₂ b x
      else shearEVec1Equiv K (koszulSign K p₁) (torsTorsBaseEquiv K r hr p₁ s hs p₂ b x) := by
  unfold torsTorsModeEquiv
  split <;> rfl

theorem torsTorsBaseEquiv_add (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ b : Bool) (x y) :
    torsTorsBaseEquiv K r hr p₁ s hs p₂ b
      ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).add x y) =
    (prodKVec (evecKVec K 1) (evecKVec K 1)).add
      (torsTorsBaseEquiv K r hr p₁ s hs p₂ b x)
      (torsTorsBaseEquiv K r hr p₁ s hs p₂ b y) := by
  unfold torsTorsBaseEquiv
  split <;> rfl

theorem torsTorsBaseEquiv_smul (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ b : Bool) (a : K.F) (x) :
    torsTorsBaseEquiv K r hr p₁ s hs p₂ b
      ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).smul a x) =
    (prodKVec (evecKVec K 1) (evecKVec K 1)).smul a
      (torsTorsBaseEquiv K r hr p₁ s hs p₂ b x) := by
  unfold torsTorsBaseEquiv
  split <;> rfl

theorem torsTorsModeEquiv_add (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ : Bool) (mode : Nat) (b : Bool) (x y) :
    torsTorsModeEquiv K r hr p₁ s hs p₂ mode b
      ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).add x y) =
    (prodKVec (evecKVec K 1) (evecKVec K 1)).add
      (torsTorsModeEquiv K r hr p₁ s hs p₂ mode b x)
      (torsTorsModeEquiv K r hr p₁ s hs p₂ mode b y) := by
  unfold torsTorsModeEquiv
  split
  · exact torsTorsBaseEquiv_add K r hr p₁ s hs p₂ b x y
  · cases mode with
    | zero => exact torsTorsBaseEquiv_add K r hr p₁ s hs p₂ b x y
    | succ m =>
      cases m with
      | zero =>
        change swapEVec1Equiv K (torsTorsBaseEquiv K r hr p₁ s hs p₂ b _) = _
        rw [torsTorsBaseEquiv_add]; rfl
      | succ _ =>
        change shearEVec1Equiv K (koszulSign K p₁) (torsTorsBaseEquiv K r hr p₁ s hs p₂ b _) =
          (prodKVec (evecKVec K 1) (evecKVec K 1)).add
            (shearEVec1Equiv K (koszulSign K p₁) (torsTorsBaseEquiv K r hr p₁ s hs p₂ b x))
            (shearEVec1Equiv K (koszulSign K p₁) (torsTorsBaseEquiv K r hr p₁ s hs p₂ b y))
        rw [torsTorsBaseEquiv_add]
        apply Prod.ext
        · rfl
        · funext i
          dsimp only [shearEVec1Equiv, Equiv.coe_fn_mk, prodKVec, evecKVec, evecAdd]
          rw [K.left_distrib, fneg_add]
          have hperm : ∀ u1 u2 v1 v2 : K.F,
              K.add (K.add u1 u2) (K.add v1 v2) = K.add (K.add u1 v1) (K.add u2 v2) := by
            intro u1 u2 v1 v2
            rw [K.add_assoc, ← K.add_assoc u2 v1 v2, K.add_comm u2 v1, K.add_assoc v1 u2 v2, ← K.add_assoc]
          exact hperm _ _ _ _

theorem torsTorsModeEquiv_smul (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ : Bool) (mode : Nat) (b : Bool) (a : K.F) (x) :
    torsTorsModeEquiv K r hr p₁ s hs p₂ mode b
      ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).smul a x) =
    (prodKVec (evecKVec K 1) (evecKVec K 1)).smul a
      (torsTorsModeEquiv K r hr p₁ s hs p₂ mode b x) := by
  unfold torsTorsModeEquiv
  split
  · exact torsTorsBaseEquiv_smul K r hr p₁ s hs p₂ b a x
  · cases mode with
    | zero => exact torsTorsBaseEquiv_smul K r hr p₁ s hs p₂ b a x
    | succ m =>
      cases m with
      | zero =>
        change swapEVec1Equiv K (torsTorsBaseEquiv K r hr p₁ s hs p₂ b _) = _
        rw [torsTorsBaseEquiv_smul]; rfl
      | succ _ =>
        change shearEVec1Equiv K (koszulSign K p₁) (torsTorsBaseEquiv K r hr p₁ s hs p₂ b _) =
          (prodKVec (evecKVec K 1) (evecKVec K 1)).smul a
            (shearEVec1Equiv K (koszulSign K p₁) (torsTorsBaseEquiv K r hr p₁ s hs p₂ b x))
        rw [torsTorsBaseEquiv_smul]
        apply Prod.ext
        · rfl
        · funext i
          dsimp only [shearEVec1Equiv, Equiv.coe_fn_mk, prodKVec, evecKVec, evecSmul]
          rw [K.left_distrib, fmul_neg, ← K.mul_assoc, K.mul_comm (koszulSign K p₁) a, K.mul_assoc]

theorem torsTors_rep_proj (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ : Bool) (mode : Nat)
    (α₁ : K.F) (hα₁ : α₁ ≠ K.zero) (α₂ : K.F) (hα₂ : α₂ ≠ K.zero) :
    let m := min r s
    let hm : 0 < m := by omega
    let p₀ := xor p₁ p₂
    let base := prodCouple (torsCouple K m hm p₀ α₁ hα₁) (torsCouple K m hm (!p₀) α₂ hα₂)
    let φ := fun b => torsTorsModeEquiv K r hr p₁ s hs p₂ mode b
    let hadd : ∀ b x y, φ b ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).add x y) =
        (base.vecE b).add (φ b x) (φ b y) := by
      intro b x y
      change φ b _ = (prodKVec ((torsCouple K m hm p₀ α₁ hα₁).vecE b) ((torsCouple K m hm (!p₀) α₂ hα₂).vecE b)).add _ _
      rw [torsCouple_vecE, torsCouple_vecE]
      exact torsTorsModeEquiv_add K r hr p₁ s hs p₂ mode b x y
    let hsmul : ∀ b a x, φ b ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).smul a x) =
        (base.vecE b).smul a (φ b x) := by
      intro b a x
      change φ b _ = (prodKVec ((torsCouple K m hm p₀ α₁ hα₁).vecE b) ((torsCouple K m hm (!p₀) α₂ hα₂).vecE b)).smul a _
      rw [torsCouple_vecE, torsCouple_vecE]
      exact torsTorsModeEquiv_smul K r hr p₁ s hs p₂ mode b a x
    let C₁₂ := transportCouple base
      (fun b => gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b)
      φ hadd hsmul
    ∀ (q : Nat) (b : Bool),
      let kDim := summandPageDim (.tors r hr p₁) q false * summandPageDim (.tors s hs p₂) q b +
                  summandPageDim (.tors r hr p₁) q true * summandPageDim (.tors s hs p₂) q (!b)
      ∃ (rep : EVec K kDim → GradedTensor K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b)
        (proj : GradedTensor K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b → EVec K kDim),
        (∀ v, IsCycle C₁₂ q b (rep v)) ∧
        (∀ e, IsBoundary C₁₂ q b e → proj e = fun _ => K.zero) ∧
        (∀ v, proj (rep v) = v) ∧
        (∀ e, IsCycle C₁₂ q b e →
          IsBoundary C₁₂ q b ((C₁₂.vecE b).add e ((C₁₂.vecE b).neg (rep (proj e))))) := by
  intro m hm p₀ base φ hadd hsmul C₁₂ q b kDim
  have hdim : kDim = if q < m then 2 else 0 := by
    dsimp only [kDim, summandPageDim]
    by_cases hqm : q < m
    · have hqr : q < r := by omega
      have hqs : q < s := by omega
      simp [hqm, hqr, hqs]
    · by_cases hqr : q < r
      · have hqs : ¬ (q < s) := by omega
        simp [hqm, hqr, hqs]
      · simp [hqm, hqr]
  by_cases hqm : q < m
  · have hdim2 : kDim = 1 + 1 := by rw [hdim, if_pos hqm]
    let castE := evecCastEquiv K hdim2
    let splitE := evecSplitEquiv K 1 1
    let toProd := castE.trans splitE
    refine ⟨fun v => (φ b).symm (toProd v),
            fun e => toProd.symm (φ b e), ?_, ?_, ?_, ?_⟩
    · intro v
      rw [isCycle_transportCouple, (φ b).apply_symm_apply, isCycle_prodCouple,
          isCycle_torsCouple, isCycle_torsCouple]
      exact ⟨Or.inr (Or.inl hqm), Or.inr (Or.inl hqm)⟩
    · intro e he
      rw [isBoundary_transportCouple, isBoundary_prodCouple,
          isBoundary_torsCouple, isBoundary_torsCouple] at he
      rcases he with ⟨⟨_, hmq⟩ | h1, ⟨_, hmq⟩ | h2⟩
      · omega
      · omega
      · omega
      · have hpair : φ b e = (fun _ => K.zero, fun _ => K.zero) := Prod.ext h1 h2
        dsimp only
        rw [hpair]
        funext i
        change (if _ : i.val < 1 then K.zero else K.zero) = K.zero
        split <;> rfl
    · intro v
      simp only [(φ b).apply_symm_apply, toProd.symm_apply_apply]
    · intro e _
      rw [isBoundary_transportCouple, isBoundary_prodCouple,
          isBoundary_torsCouple, isBoundary_torsCouple]
      have hneg : ∀ x, φ b ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).neg x) =
          (base.vecE b).neg (φ b x) := by
        intro x
        rw [← vneg_one_smul (gradedKVec K _ _ b), hsmul, vneg_one_smul (base.vecE b)]
      change _ ∧ _
      have hsub : φ b ((C₁₂.vecE b).add e ((C₁₂.vecE b).neg ((φ b).symm (toProd (toProd.symm (φ b e)))))) =
          (fun _ => K.zero, fun _ => K.zero) := by
        dsimp only [C₁₂, transportCouple]
        rw [hadd, hneg, (φ b).apply_symm_apply, toProd.apply_symm_apply, vadd_right_neg]
        have h0 : (base.vecE b).zero = (fun _ => K.zero, fun _ => K.zero) := by
          change (((torsCouple K m hm p₀ α₁ hα₁).vecE b).zero, ((torsCouple K m hm (!p₀) α₂ hα₂).vecE b).zero) = _
          rw [torsCouple_vecE, torsCouple_vecE]; rfl
        exact h0
      exact ⟨Or.inr (congrArg Prod.fst hsub), Or.inr (congrArg Prod.snd hsub)⟩
  · have hdim0 : kDim = 0 := by rw [hdim, if_neg hqm]
    refine ⟨fun _ => (gradedKVec K _ _ b).zero, fun _ _ => K.zero, ?_, fun _ _ => rfl, ?_, ?_⟩
    · intro _
      rw [isCycle_transportCouple, isCycle_prodCouple, isCycle_torsCouple, isCycle_torsCouple]
      have h0 : φ b (gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).zero =
          (fun _ => K.zero, fun _ => K.zero) := by
        have hzero : (gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).zero =
            (gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).smul K.zero
              (gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).zero := by
          rw [vzero_smul]
        rw [hzero, hsmul, vzero_smul]
        change (((torsCouple K m hm p₀ α₁ hα₁).vecE b).zero, ((torsCouple K m hm (!p₀) α₂ hα₂).vecE b).zero) = _
        rw [torsCouple_vecE, torsCouple_vecE]; rfl
      exact ⟨Or.inr (Or.inr (congrArg Prod.fst h0)), Or.inr (Or.inr (congrArg Prod.snd h0))⟩
    · intro v
      funext i
      exact Fin.elim0 ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hdim0⟩
    · intro e he
      rw [isCycle_transportCouple, isCycle_prodCouple,
          isCycle_torsCouple, isCycle_torsCouple] at he
      rw [isBoundary_transportCouple, isBoundary_prodCouple,
          isBoundary_torsCouple, isBoundary_torsCouple]
      have hsub : (gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).add e
          ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).neg
            (gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).zero) = e := by
        have h0 : (gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).neg
            (gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).zero =
            (gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).zero := by
          rw [← vneg_one_smul, vsmul_zero]
        rw [h0, vadd_zero]
      dsimp only [C₁₂, transportCouple]
      rw [hsub]
      constructor
      · rcases he.1 with hb | hlt | h0
        · exact Or.inl ⟨hb, by omega⟩
        · exact absurd hlt hqm
        · exact Or.inr h0
      · rcases he.2 with hb | hlt | h0
        · exact Or.inl ⟨hb, by omega⟩
        · exact absurd hlt hqm
        · exact Or.inr h0

theorem torsTorsBaseEquiv_pure (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ : Bool) (p q : Bool)
    (u : EVec K (summandDimE (.tors r hr p₁) p))
    (v : EVec K (summandDimE (.tors s hs p₂) q)) :
    torsTorsBaseEquiv K r hr p₁ s hs p₂ (xor p q) (pureGraded K p q u v) =
      if q == p₂ then
        (fun _ => K.mul (u ⟨0, Nat.zero_lt_succ 0⟩) (v ⟨0, Nat.zero_lt_succ 0⟩), fun _ => K.zero)
      else
        (fun _ => K.zero, fun _ => K.mul (u ⟨0, Nat.zero_lt_succ 0⟩) (v ⟨0, Nat.zero_lt_succ 0⟩)) := by
  unfold torsTorsBaseEquiv
  cases p <;> cases q <;> cases p₂ <;> rfl

theorem torsTorsBaseEquiv_leibniz (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ : Bool) (p q : Bool)
    (u : EVec K (summandDimE (.tors r hr p₁) p))
    (v : EVec K (summandDimE (.tors s hs p₂) q))
    (u' : EVec K (summandDimE (.tors r hr p₁) (!p)))
    (v' : EVec K (summandDimE (.tors s hs p₂) (!q))) :
    torsTorsBaseEquiv K r hr p₁ s hs p₂ (!(xor p q))
      (gradedAdd K (pureGradedLeft K p q u' v)
        (gradedSmul K (koszulSign K p) (pureGradedRight K p q u v'))) =
      if q == p₂ then
        (fun _ => K.mul (u' ⟨0, Nat.zero_lt_succ 0⟩) (v ⟨0, Nat.zero_lt_succ 0⟩),
         fun _ => K.mul (koszulSign K p) (K.mul (u ⟨0, Nat.zero_lt_succ 0⟩) (v' ⟨0, Nat.zero_lt_succ 0⟩)))
      else
        (fun _ => K.mul (koszulSign K p) (K.mul (u ⟨0, Nat.zero_lt_succ 0⟩) (v' ⟨0, Nat.zero_lt_succ 0⟩)),
         fun _ => K.mul (u' ⟨0, Nat.zero_lt_succ 0⟩) (v ⟨0, Nat.zero_lt_succ 0⟩)) := by
  unfold torsTorsBaseEquiv
  cases p <;> cases q <;> cases p₂ <;>
    (apply Prod.ext <;> funext _ <;>
      dsimp only [gradedAdd, pureGradedLeft, gradedSmul, pureGradedRight, pureMat] <;>
      split <;> split <;> first
        | contradiction
        | (dsimp only [Equiv.coe_fn_mk]; (try (rw [fmul_zero, fadd_zero])); (try (rw [K.zero_add]))))

theorem pairTensorSpec_tors_tors (K : FieldData) (r : Nat) (hr : 0 < r) (p₁ : Bool)
    (s : Nat) (hs : 0 < s) (p₂ : Bool) :
    ∃ C₁₂ : ExactCouple K (fun b => GradedTensor K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b),
      TensorSpec K (summandPageDim (.tors r hr p₁)) (summandPageDim (.tors s hs p₂))
        (summandCouple K (.tors r hr p₁)) (summandCouple K (.tors s hs p₂)) C₁₂ := by
  let m := min r s
  have hm : 0 < m := by omega
  let p₀ := xor p₁ p₂
  let σ₁ := koszulSign K p₁
  have hσ₁ : σ₁ ≠ K.zero := koszulSign_ne_zero K p₁
  have hnσ₁ : K.neg σ₁ ≠ K.zero := by
    intro h
    apply hσ₁
    have := congrArg K.neg h
    rw [fneg_neg, fneg_zero] at this
    exact this
  -- Choose (mode, α₁, hα₁, α₂, hα₂) by trichotomy on r vs s
  by_cases hrs : r < s
  · -- Case 1: r < s, m = r, mode = 0, α₁ = 1, α₂ = 1
    have hmr : m = r := by omega
    let base := prodCouple (torsCouple K m hm p₀ K.one K.zero_ne_one.symm)
                           (torsCouple K m hm (!p₀) K.one K.zero_ne_one.symm)
    let φ := fun b => torsTorsModeEquiv K r hr p₁ s hs p₂ 0 b
    let hadd : ∀ b x y, φ b ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).add x y) =
        (base.vecE b).add (φ b x) (φ b y) := by
      intro b x y
      change φ b _ = (prodKVec ((torsCouple K m hm p₀ K.one _).vecE b) ((torsCouple K m hm (!p₀) K.one _).vecE b)).add _ _
      rw [torsCouple_vecE, torsCouple_vecE]
      exact torsTorsModeEquiv_add K r hr p₁ s hs p₂ 0 b x y
    let hsmul : ∀ b a x, φ b ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).smul a x) =
        (base.vecE b).smul a (φ b x) := by
      intro b a x
      change φ b _ = (prodKVec ((torsCouple K m hm p₀ K.one _).vecE b) ((torsCouple K m hm (!p₀) K.one _).vecE b)).smul a _
      rw [torsCouple_vecE, torsCouple_vecE]
      exact torsTorsModeEquiv_smul K r hr p₁ s hs p₂ 0 b a x
    let C₁₂ := transportCouple base
      (fun b => gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b)
      φ hadd hsmul
    refine ⟨C₁₂, torsCouple_vecE K r hr p₁ K.one K.zero_ne_one.symm,
            torsCouple_vecE K s hs p₂ K.one K.zero_ne_one.symm, rfl, ?_⟩
    intro q b
    constructor
    · exact torsTors_rep_proj K r hr p₁ s hs p₂ 0 K.one K.zero_ne_one.symm K.one K.zero_ne_one.symm q b
    · intro p q' u v
      have hφ_eq : ∀ c x, φ c x = torsTorsBaseEquiv K r hr p₁ s hs p₂ c x := by
        intro c x; unfold φ torsTorsModeEquiv; split <;> rfl
      refine ⟨?_, ?_, ?_⟩
      · intro hu hv
        rw [isCycle_summand_tors] at hu hv
        rw [isCycle_transportCouple, hφ_eq, torsTorsBaseEquiv_pure, isCycle_prodCouple,
            isCycle_torsCouple, isCycle_torsCouple]
        split
        · rename_i hq
          have hq' : q' = p₂ := by cases q' <;> cases p₂ <;> simp_all
          subst hq'
          refine ⟨?_, Or.inr (Or.inr rfl)⟩
          rcases hu with hp | hqr | hu0
          · left; subst hp; cases p₁ <;> cases q' <;> rfl
          · exact Or.inr (Or.inl (by omega))
          · right; right; funext _; rw [hu0]; exact fzero_mul K _
        · rename_i hq
          have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
          subst hq'
          refine ⟨Or.inr (Or.inr rfl), ?_⟩
          rcases hu with hp | hqr | hu0
          · left; subst hp; cases p₁ <;> cases p₂ <;> rfl
          · exact Or.inr (Or.inl (by omega))
          · right; right; funext _; rw [hu0]; exact fzero_mul K _
      · intro h
        rw [isBoundary_transportCouple, hφ_eq, torsTorsBaseEquiv_pure, isBoundary_prodCouple,
            isBoundary_torsCouple, isBoundary_torsCouple]
        rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [isBoundary_summand_tors] at hu
          rw [isCycle_summand_tors] at hv
          split
          · rename_i hq
            have hq' : q' = p₂ := by cases q' <;> cases p₂ <;> simp_all
            subst hq'
            refine ⟨?_, Or.inr rfl⟩
            rcases hu with ⟨hp, hrq⟩ | hu0
            · left; refine ⟨?_, by omega⟩; subst hp; cases p₁ <;> cases q' <;> rfl
            · right; funext _; rw [hu0]; exact fzero_mul K _
          · rename_i hq
            have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
            subst hq'
            refine ⟨Or.inr rfl, ?_⟩
            rcases hu with ⟨hp, hrq⟩ | hu0
            · left; refine ⟨?_, by omega⟩; subst hp; cases p₁ <;> cases p₂ <;> rfl
            · right; funext _; rw [hu0]; exact fzero_mul K _
        · rw [isCycle_summand_tors] at hu
          rw [isBoundary_summand_tors] at hv
          split
          · rename_i hq
            have hq' : q' = p₂ := by cases q' <;> cases p₂ <;> simp_all
            subst hq'
            refine ⟨?_, Or.inr rfl⟩
            rcases hv with ⟨hcontra, _⟩ | hv0
            · cases q' <;> cases hcontra
            · right; funext _; rw [hv0]; exact fmul_zero K _
          · rename_i hq
            have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
            subst hq'
            refine ⟨Or.inr rfl, ?_⟩
            rcases hv with ⟨_, hsq⟩ | hv0
            · rcases hu with hp | hqr | hu0
              · left; refine ⟨?_, by omega⟩; subst hp; cases p₁ <;> cases p₂ <;> rfl
              · omega
              · right; funext _; rw [hu0]; exact fzero_mul K _
            · right; funext _; rw [hv0]; exact fmul_zero K _
      · intro u' v' hu' hv'
        rw [pageDiffRel_summand_tors] at hu' hv'
        rw [pageDiffRel_transportCouple, hφ_eq, hφ_eq, torsTorsBaseEquiv_pure, torsTorsBaseEquiv_leibniz,
            pageDiffRel_prodCouple, pageDiffRel_torsCouple, pageDiffRel_torsCouple]
        by_cases hq : q' = p₂
        · subst hq
          have hqb : (q' == q') = true := by cases q' <;> rfl
          simp only [hqb, ↓reduceIte] at hv' ⊢
          by_cases hp : p = p₁
          · subst hp
            have hpb : (p == p) = true := by cases p <;> rfl
            have h1 : (xor p q' == p₀) = true := by cases p <;> cases q' <;> rfl
            have h2 : (xor p q' == !p₀) = false := by cases p <;> cases q' <;> rfl
            simp only [hpb, h1, h2, ↓reduceIte] at hu' ⊢
            by_cases hlt : q + 1 < r
            · have hltm : q + 1 < m := by omega
              have hlts : q + 1 < s := by omega
              simp only [hlt, hltm, hlts, ↓reduceIte] at hu' hv' ⊢
              exact ⟨by rw [hu']; funext _; exact fzero_mul K _,
                     by rw [hv']; funext _; rw [fmul_zero, fmul_zero]⟩
            · by_cases heq : q + 1 = r
              · have hltm : ¬ (q + 1 < m) := by omega
                have heqm : q + 1 = m := by omega
                have hlts : q + 1 < s := by omega
                simp only [hlt, hltm, hlts, ↓reduceIte] at hu' hv' ⊢
                simp only [heqm, ↓reduceIte]
                simp only [heq, ↓reduceIte] at hu' hv' ⊢
                exact ⟨by rw [hu', K.one_mul, K.one_mul],
                       by rw [hv']; funext _; rw [fmul_zero, fmul_zero]⟩
              · have hltm : ¬ (q + 1 < m) := by omega
                have heqm : ¬ (q + 1 = m) := by omega
                simp only [hlt, hltm, ↓reduceIte] at hu' ⊢
                simp only [heqm, ↓reduceIte]
                simp only [heq, ↓reduceIte] at hu' ⊢
                exact ⟨by rw [hu']; funext _; exact fzero_mul K _,
                       by rw [hu']; funext _; rw [fzero_mul, fmul_zero]⟩
          · have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
            subst hp'
            have hpb : ((!p₁) == p₁) ≠ true := by cases p₁ <;> decide
            rw [if_neg hpb] at hu'
            have h1 : (xor (!p₁) q' == p₀) = false := by cases p₁ <;> cases q' <;> rfl
            have h2 : (xor (!p₁) q' == !p₀) = true := by cases p₁ <;> cases q' <;> rfl
            simp only [h1, h2, ↓reduceIte]
            constructor
            · rw [hu']; funext _; exact fzero_mul K _
            · by_cases hlt : q + 1 < r
              · have hltm : q + 1 < m := by omega
                have hlts : q + 1 < s := by omega
                simp only [hltm, hlts, ↓reduceIte] at hv' ⊢
                rw [hv']; funext _; rw [fmul_zero, fmul_zero]
              · by_cases heq : q + 1 = r
                · have hltm : ¬ (q + 1 < m) := by omega
                  have heqm : q + 1 = m := by omega
                  have hlts : q + 1 < s := by omega
                  simp only [hltm, hlts, ↓reduceIte] at hv' ⊢
                  simp only [heqm, ↓reduceIte] at hv' ⊢
                  rw [hv']; change K.mul _ (K.mul _ K.zero) = K.mul K.one K.zero
                  rw [fmul_zero, fmul_zero, fmul_zero]
                · have hltm : ¬ (q + 1 < m) := by omega
                  have heqm : ¬ (q + 1 = m) := by omega
                  simp only [hltm, ↓reduceIte]
                  simp only [heqm, ↓reduceIte]
        · have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
          subst hq'
          have hqb : ((!p₂) == p₂) ≠ true := by cases p₂ <;> decide
          rw [if_neg hqb] at hv'
          simp only [hqb, Bool.false_eq_true, ↓reduceIte]
          by_cases hp : p = p₁
          · subst hp
            have hpb : (p == p) = true := by cases p <;> rfl
            have h1 : (xor p (!p₂) == p₀) = false := by cases p <;> cases p₂ <;> rfl
            have h2 : (xor p (!p₂) == !p₀) = true := by cases p <;> cases p₂ <;> rfl
            simp only [hpb, h1, h2, ↓reduceIte] at hu' ⊢
            constructor
            · rw [hv']; funext _; rw [fmul_zero, fmul_zero]
            · by_cases hlt : q + 1 < r
              · have hltm : q + 1 < m := by omega
                simp only [hlt, hltm, ↓reduceIte] at hu' ⊢
                rw [hu']; funext _; exact fzero_mul K _
              · by_cases heq : q + 1 = r
                · have hltm : ¬ (q + 1 < m) := by omega
                  have heqm : q + 1 = m := by omega
                  simp only [hlt, hltm, ↓reduceIte] at hu' ⊢
                  simp only [heqm, ↓reduceIte]
                  simp only [heq, ↓reduceIte] at hu' ⊢
                  rw [hu', K.one_mul, K.one_mul]
                · have hltm : ¬ (q + 1 < m) := by omega
                  have heqm : ¬ (q + 1 = m) := by omega
                  simp only [hlt, hltm, ↓reduceIte] at hu' ⊢
                  simp only [heqm, ↓reduceIte]
                  simp only [heq, ↓reduceIte] at hu' ⊢
                  rw [hu']; funext _; exact fzero_mul K _
          · have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
            subst hp'
            have hpb : ((!p₁) == p₁) ≠ true := by cases p₁ <;> decide
            rw [if_neg hpb] at hu'
            have h1 : (xor (!p₁) (!p₂) == p₀) = true := by cases p₁ <;> cases p₂ <;> rfl
            have h2 : (xor (!p₁) (!p₂) == !p₀) = false := by cases p₁ <;> cases p₂ <;> rfl
            simp only [h1, h2, ↓reduceIte]
            constructor
            · by_cases hlt : q + 1 < m
              · simp only [hlt, ↓reduceIte]; rw [hv']; funext _; rw [fmul_zero, fmul_zero]
              · by_cases heq : q + 1 = m
                · simp only [hlt, ↓reduceIte]
                  simp only [heq, ↓reduceIte]
                  rw [hv']; change K.mul _ (K.mul _ K.zero) = K.mul K.one K.zero
                  rw [fmul_zero, fmul_zero, fmul_zero]
                · simp only [hlt, ↓reduceIte]; simp only [heq, ↓reduceIte]
            · rw [hu']; funext _; exact fzero_mul K _
  · by_cases hsr : s < r
    · -- Case 2: s < r, m = s, mode = 1, α₁ = σ₁, α₂ = K.neg σ₁
      have hms : m = s := by omega
      let base := prodCouple (torsCouple K m hm p₀ σ₁ hσ₁)
                             (torsCouple K m hm (!p₀) (K.neg σ₁) hnσ₁)
      let φ := fun b => torsTorsModeEquiv K r hr p₁ s hs p₂ 1 b
      let hadd : ∀ b x y, φ b ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).add x y) =
          (base.vecE b).add (φ b x) (φ b y) := by
        intro b x y
        change φ b _ = (prodKVec ((torsCouple K m hm p₀ σ₁ hσ₁).vecE b) ((torsCouple K m hm (!p₀) (K.neg σ₁) hnσ₁).vecE b)).add _ _
        rw [torsCouple_vecE, torsCouple_vecE]
        exact torsTorsModeEquiv_add K r hr p₁ s hs p₂ 1 b x y
      let hsmul : ∀ b a x, φ b ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).smul a x) =
          (base.vecE b).smul a (φ b x) := by
        intro b a x
        change φ b _ = (prodKVec ((torsCouple K m hm p₀ σ₁ hσ₁).vecE b) ((torsCouple K m hm (!p₀) (K.neg σ₁) hnσ₁).vecE b)).smul a _
        rw [torsCouple_vecE, torsCouple_vecE]
        exact torsTorsModeEquiv_smul K r hr p₁ s hs p₂ 1 b a x
      let C₁₂ := transportCouple base
        (fun b => gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b)
        φ hadd hsmul
      refine ⟨C₁₂, torsCouple_vecE K r hr p₁ K.one K.zero_ne_one.symm,
              torsCouple_vecE K s hs p₂ K.one K.zero_ne_one.symm, rfl, ?_⟩
      intro q b
      constructor
      · exact torsTors_rep_proj K r hr p₁ s hs p₂ 1 σ₁ hσ₁ (K.neg σ₁) hnσ₁ q b
      · intro p q' u v
        have hφ_pure : φ (xor p q') (pureGraded K p q' u v) =
            if p == p₁ then
              (fun _ => K.mul (u ⟨0, Nat.zero_lt_succ 0⟩) (v ⟨0, Nat.zero_lt_succ 0⟩), fun _ => K.zero)
            else
              (fun _ => K.zero, fun _ => K.mul (u ⟨0, Nat.zero_lt_succ 0⟩) (v ⟨0, Nat.zero_lt_succ 0⟩)) := by
          dsimp only [φ]
          rw [torsTorsModeEquiv_1_apply, torsTorsBaseEquiv_pure]
          cases p <;> cases q' <;> cases p₁ <;> cases p₂ <;> rfl
        refine ⟨?_, ?_, ?_⟩
        · intro hu hv
          rw [isCycle_summand_tors] at hu hv
          rw [isCycle_transportCouple, hφ_pure, isCycle_prodCouple,
              isCycle_torsCouple, isCycle_torsCouple]
          split
          · rename_i hp
            have hp' : p = p₁ := by cases p <;> cases p₁ <;> simp_all
            subst hp'
            refine ⟨?_, Or.inr (Or.inr rfl)⟩
            rcases hv with hq | hqs | hv0
            · left; subst hq; cases p <;> cases p₂ <;> rfl
            · exact Or.inr (Or.inl (by omega))
            · right; right; funext _; rw [hv0]; exact fmul_zero K _
          · rename_i hp
            have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
            subst hp'
            refine ⟨Or.inr (Or.inr rfl), ?_⟩
            rcases hv with hq | hqs | hv0
            · left; subst hq; cases p₁ <;> cases p₂ <;> rfl
            · exact Or.inr (Or.inl (by omega))
            · right; right; funext _; rw [hv0]; exact fmul_zero K _
        · intro h
          rw [isBoundary_transportCouple, hφ_pure, isBoundary_prodCouple,
              isBoundary_torsCouple, isBoundary_torsCouple]
          rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [isBoundary_summand_tors] at hu
            rw [isCycle_summand_tors] at hv
            split
            · rename_i hp
              have hp' : p = p₁ := by cases p <;> cases p₁ <;> simp_all
              subst hp'
              refine ⟨?_, Or.inr rfl⟩
              rcases hu with ⟨hcontra, _⟩ | hu0
              · cases p <;> cases hcontra
              · right; funext _; rw [hu0]; exact fzero_mul K _
            · rename_i hp
              have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
              subst hp'
              refine ⟨Or.inr rfl, ?_⟩
              rcases hu with ⟨_, hrq⟩ | hu0
              · rcases hv with hq | hqs | hv0
                · left; refine ⟨?_, by omega⟩; subst hq; cases p₁ <;> cases p₂ <;> rfl
                · omega
                · right; funext _; rw [hv0]; exact fmul_zero K _
              · right; funext _; rw [hu0]; exact fzero_mul K _
          · rw [isCycle_summand_tors] at hu
            rw [isBoundary_summand_tors] at hv
            split
            · rename_i hp
              have hp' : p = p₁ := by cases p <;> cases p₁ <;> simp_all
              subst hp'
              refine ⟨?_, Or.inr rfl⟩
              rcases hv with ⟨hq, hsq⟩ | hv0
              · left; refine ⟨?_, by omega⟩; subst hq; cases p <;> cases p₂ <;> rfl
              · right; funext _; rw [hv0]; exact fmul_zero K _
            · rename_i hp
              have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
              subst hp'
              refine ⟨Or.inr rfl, ?_⟩
              rcases hv with ⟨hq, hsq⟩ | hv0
              · left; refine ⟨?_, by omega⟩; subst hq; cases p₁ <;> cases p₂ <;> rfl
              · right; funext _; rw [hv0]; exact fmul_zero K _
        · intro u' v' hu' hv'
          have hφ_leib : φ (!(xor p q'))
              (gradedAdd K (pureGradedLeft K p q' u' v)
                (gradedSmul K (koszulSign K p) (pureGradedRight K p q' u v'))) =
              if p == p₁ then
                (fun _ => K.mul (koszulSign K p) (K.mul (u ⟨0, Nat.zero_lt_succ 0⟩) (v' ⟨0, Nat.zero_lt_succ 0⟩)),
                 fun _ => K.mul (u' ⟨0, Nat.zero_lt_succ 0⟩) (v ⟨0, Nat.zero_lt_succ 0⟩))
              else
                (fun _ => K.mul (u' ⟨0, Nat.zero_lt_succ 0⟩) (v ⟨0, Nat.zero_lt_succ 0⟩),
                 fun _ => K.mul (koszulSign K p) (K.mul (u ⟨0, Nat.zero_lt_succ 0⟩) (v' ⟨0, Nat.zero_lt_succ 0⟩))) := by
            dsimp only [φ]
            rw [torsTorsModeEquiv_1_apply, torsTorsBaseEquiv_leibniz]
            cases p <;> cases q' <;> cases p₁ <;> cases p₂ <;> rfl
          rw [pageDiffRel_summand_tors] at hu' hv'
          rw [pageDiffRel_transportCouple, hφ_pure, hφ_leib,
              pageDiffRel_prodCouple, pageDiffRel_torsCouple, pageDiffRel_torsCouple]
          by_cases hp : p = p₁
          · subst hp
            have hpb : (p == p) = true := by cases p <;> rfl
            simp only [hpb, ↓reduceIte] at hu' ⊢
            by_cases hq : q' = p₂
            · subst hq
              have hqb : (q' == q') = true := by cases q' <;> rfl
              have h1 : (xor p q' == p₀) = true := by cases p <;> cases q' <;> rfl
              have h2 : (xor p q' == !p₀) = false := by cases p <;> cases q' <;> rfl
              simp only [hqb, h1, h2, ↓reduceIte] at hv' ⊢
              by_cases hlt : q + 1 < s
              · have hltm : q + 1 < m := by omega
                have hltr : q + 1 < r := by omega
                simp only [hlt, hltm, hltr, ↓reduceIte] at hu' hv' ⊢
                exact ⟨by rw [hv']; funext _; rw [fmul_zero, fmul_zero],
                       by rw [hu']; funext _; exact fzero_mul K _⟩
              · by_cases heq : q + 1 = s
                · have hltm : ¬ (q + 1 < m) := by omega
                  have heqm : q + 1 = m := by omega
                  have hltr : q + 1 < r := by omega
                  simp only [hlt, hltm, hltr, ↓reduceIte] at hu' hv' ⊢
                  simp only [heqm, ↓reduceIte]
                  simp only [heq, ↓reduceIte] at hu' hv' ⊢
                  exact ⟨by rw [hv', K.one_mul],
                         by rw [hu']; funext _; exact fzero_mul K _⟩
                · have hltm : ¬ (q + 1 < m) := by omega
                  have heqm : ¬ (q + 1 = m) := by omega
                  simp only [hlt, hltm, ↓reduceIte] at hv' ⊢
                  simp only [heqm, ↓reduceIte]
                  simp only [heq, ↓reduceIte] at hv' ⊢
                  exact ⟨by rw [hv']; funext _; exact fmul_zero K _,
                         by rw [hv']; funext _; exact fmul_zero K _⟩
            · have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
              subst hq'
              have hqb : ((!p₂) == p₂) ≠ true := by cases p₂ <;> decide
              rw [if_neg hqb] at hv'
              have h1 : (xor p (!p₂) == p₀) = false := by cases p <;> cases p₂ <;> rfl
              have h2 : (xor p (!p₂) == !p₀) = true := by cases p <;> cases p₂ <;> rfl
              simp only [h1, h2, ↓reduceIte]
              constructor
              · rw [hv']; funext _; rw [fmul_zero, fmul_zero]
              · by_cases hlt : q + 1 < s
                · have hltm : q + 1 < m := by omega
                  have hltr : q + 1 < r := by omega
                  simp only [hltm, hltr, ↓reduceIte] at hu' ⊢
                  rw [hu']; funext _; exact fzero_mul K _
                · by_cases heq : q + 1 = s
                  · have hltm : ¬ (q + 1 < m) := by omega
                    have heqm : q + 1 = m := by omega
                    have hltr : q + 1 < r := by omega
                    simp only [hltm, hltr, ↓reduceIte] at hu' ⊢
                    simp only [heqm, ↓reduceIte] at hu' ⊢
                    rw [hu']; change K.mul K.zero _ = K.mul _ K.zero
                    rw [fzero_mul, fmul_zero]
                  · have hltm : ¬ (q + 1 < m) := by omega
                    have heqm : ¬ (q + 1 = m) := by omega
                    simp only [hltm, ↓reduceIte]
                    simp only [heqm, ↓reduceIte]
          · have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
            subst hp'
            have hpb : ((!p₁) == p₁) ≠ true := by cases p₁ <;> decide
            rw [if_neg hpb] at hu'
            simp only [hpb, Bool.false_eq_true, ↓reduceIte]
            by_cases hq : q' = p₂
            · subst hq
              have hqb : (q' == q') = true := by cases q' <;> rfl
              have h1 : (xor (!p₁) q' == p₀) = false := by cases p₁ <;> cases q' <;> rfl
              have h2 : (xor (!p₁) q' == !p₀) = true := by cases p₁ <;> cases q' <;> rfl
              simp only [hqb, h1, h2, ↓reduceIte] at hv' ⊢
              constructor
              · rw [hu']; funext _; exact fzero_mul K _
              · by_cases hlt : q + 1 < s
                · have hltm : q + 1 < m := by omega
                  simp only [hlt, hltm, ↓reduceIte] at hv' ⊢
                  rw [hv']; funext _; rw [fmul_zero, fmul_zero]
                · by_cases heq : q + 1 = s
                  · have hltm : ¬ (q + 1 < m) := by omega
                    have heqm : q + 1 = m := by omega
                    simp only [hlt, hltm, ↓reduceIte] at hv' ⊢
                    simp only [heqm, ↓reduceIte]
                    simp only [heq, ↓reduceIte] at hv' ⊢
                    rw [hv', K.one_mul, koszulSign_not]
                  · have hltm : ¬ (q + 1 < m) := by omega
                    have heqm : ¬ (q + 1 = m) := by omega
                    simp only [hlt, hltm, ↓reduceIte] at hv' ⊢
                    simp only [heqm, ↓reduceIte]
                    simp only [heq, ↓reduceIte] at hv' ⊢
                    rw [hv']; funext _; exact fmul_zero K _
            · have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
              subst hq'
              have hqb : ((!p₂) == p₂) ≠ true := by cases p₂ <;> decide
              rw [if_neg hqb] at hv'
              have h1 : (xor (!p₁) (!p₂) == p₀) = true := by cases p₁ <;> cases p₂ <;> rfl
              have h2 : (xor (!p₁) (!p₂) == !p₀) = false := by cases p₁ <;> cases p₂ <;> rfl
              simp only [h1, h2, ↓reduceIte]
              constructor
              · by_cases hlt : q + 1 < m
                · simp only [hlt, ↓reduceIte]; rw [hu']; funext _; exact fzero_mul K _
                · by_cases heq : q + 1 = m
                  · simp only [hlt, ↓reduceIte]
                    simp only [heq, ↓reduceIte]
                    rw [hu']; change K.mul K.zero _ = K.mul _ K.zero
                    rw [fzero_mul, fmul_zero]
                  · simp only [hlt, ↓reduceIte]; simp only [heq, ↓reduceIte]
              · rw [hv']; funext _; rw [fmul_zero, fmul_zero]
    · -- Case 3: r = s, m = r = s, mode = 2 (shear), α₁ = 1, α₂ = 1
      have hre : r = s := by omega
      have hmr : m = r := by omega
      let base := prodCouple (torsCouple K m hm p₀ K.one K.zero_ne_one.symm)
                             (torsCouple K m hm (!p₀) K.one K.zero_ne_one.symm)
      let φ := fun b => torsTorsModeEquiv K r hr p₁ s hs p₂ 2 b
      let hadd : ∀ b x y, φ b ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).add x y) =
          (base.vecE b).add (φ b x) (φ b y) := by
        intro b x y
        change φ b _ = (prodKVec ((torsCouple K m hm p₀ K.one _).vecE b) ((torsCouple K m hm (!p₀) K.one _).vecE b)).add _ _
        rw [torsCouple_vecE, torsCouple_vecE]
        exact torsTorsModeEquiv_add K r hr p₁ s hs p₂ 2 b x y
      let hsmul : ∀ b a x, φ b ((gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b).smul a x) =
          (base.vecE b).smul a (φ b x) := by
        intro b a x
        change φ b _ = (prodKVec ((torsCouple K m hm p₀ K.one _).vecE b) ((torsCouple K m hm (!p₀) K.one _).vecE b)).smul a _
        rw [torsCouple_vecE, torsCouple_vecE]
        exact torsTorsModeEquiv_smul K r hr p₁ s hs p₂ 2 b a x
      let C₁₂ := transportCouple base
        (fun b => gradedKVec K (summandDimE (.tors r hr p₁)) (summandDimE (.tors s hs p₂)) b)
        φ hadd hsmul
      refine ⟨C₁₂, torsCouple_vecE K r hr p₁ K.one K.zero_ne_one.symm,
              torsCouple_vecE K s hs p₂ K.one K.zero_ne_one.symm, rfl, ?_⟩
      intro q b
      constructor
      · exact torsTors_rep_proj K r hr p₁ s hs p₂ 2 K.one K.zero_ne_one.symm K.one K.zero_ne_one.symm q b
      · intro p q' u v
        refine ⟨?_, ?_, ?_⟩
        · intro hu hv
          rw [isCycle_summand_tors] at hu hv
          rw [isCycle_transportCouple]
          dsimp only [φ]
          rw [torsTorsModeEquiv_2_apply, show xor p₁ p₂ = p₀ from rfl, torsTorsBaseEquiv_pure,
              isCycle_prodCouple, isCycle_torsCouple, isCycle_torsCouple]
          by_cases hp : p = p₁ <;> by_cases hq : q' = p₂
          · subst hp; subst hq
            have h1 : ((xor p q') == p₀) = true := by cases p <;> cases q' <;> rfl
            have h2 : (q' == q') = true := by cases q' <;> rfl
            rw [if_pos h1, if_pos h2]
            refine ⟨?_, Or.inr (Or.inr rfl)⟩
            rcases hu with hcontra | hqr | hu0
            · cases p <;> cases hcontra
            · exact Or.inr (Or.inl (by omega))
            · right; right; funext _; rw [hu0]; exact fzero_mul K _
          · subst hp
            have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
            subst hq'
            have h1 : ((xor p (!p₂)) == p₀) ≠ true := by cases p <;> cases p₂ <;> decide
            have h2 : ((!p₂) == p₂) ≠ true := by cases p₂ <;> decide
            rw [if_neg h1, if_neg h2]
            dsimp only [shearEVec1Equiv, Equiv.coe_fn_mk]
            refine ⟨Or.inr (Or.inr rfl), ?_⟩
            rcases hu with hcontra | hqr | hu0
            · cases p <;> cases hcontra
            · exact Or.inr (Or.inl (by omega))
            · right; right; funext _; rw [hu0, fzero_mul, fmul_zero, fneg_zero, K.zero_add]
          · subst hq
            have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
            subst hp'
            have h1 : ((xor (!p₁) q') == p₀) ≠ true := by cases p₁ <;> cases q' <;> decide
            have h2 : (q' == q') = true := by cases q' <;> rfl
            rw [if_neg h1, if_pos h2]
            dsimp only [shearEVec1Equiv, Equiv.coe_fn_mk]
            constructor
            · left; cases p₁ <;> cases q' <;> rfl
            · rcases hv with hcontra | hqs | hv0
              · cases q' <;> cases hcontra
              · exact Or.inr (Or.inl (by omega))
              · right; right; funext _
                rw [hv0, fmul_zero, fmul_zero, fneg_zero, K.zero_add]
          · have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
            have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
            subst hp'; subst hq'
            have h1 : ((xor (!p₁) (!p₂)) == p₀) = true := by cases p₁ <;> cases p₂ <;> rfl
            have h2 : ((!p₂) == p₂) ≠ true := by cases p₂ <;> decide
            rw [if_pos h1, if_neg h2]
            exact ⟨Or.inr (Or.inr rfl), Or.inl (by cases p₁ <;> cases p₂ <;> rfl)⟩
        · intro h
          rw [isBoundary_transportCouple]
          dsimp only [φ]
          rw [torsTorsModeEquiv_2_apply, show xor p₁ p₂ = p₀ from rfl, torsTorsBaseEquiv_pure,
              isBoundary_prodCouple, isBoundary_torsCouple, isBoundary_torsCouple]
          have hmul0_of_eq : ∀ (huv : u = (fun _ => K.zero) ∨ v = (fun _ => K.zero)),
              K.mul (u ⟨0, Nat.zero_lt_succ 0⟩) (v ⟨0, Nat.zero_lt_succ 0⟩) = K.zero := by
            rintro (hu0 | hv0)
            · rw [hu0]; exact fzero_mul K _
            · rw [hv0]; exact fmul_zero K _
          by_cases hp : p = p₁ <;> by_cases hq : q' = p₂
          · subst hp; subst hq
            have h1 : ((xor p q') == p₀) = true := by cases p <;> cases q' <;> rfl
            have h2 : (q' == q') = true := by cases q' <;> rfl
            rw [if_pos h1, if_pos h2]
            have huv : u = (fun _ => K.zero) ∨ v = (fun _ => K.zero) := by
              rcases h with ⟨hu, _⟩ | ⟨_, hv⟩
              · rw [isBoundary_summand_tors] at hu
                rcases hu with ⟨hcontra, _⟩ | hu0
                · cases p <;> cases hcontra
                · exact Or.inl hu0
              · rw [isBoundary_summand_tors] at hv
                rcases hv with ⟨hcontra, _⟩ | hv0
                · cases q' <;> cases hcontra
                · exact Or.inr hv0
            exact ⟨Or.inr (funext fun _ => hmul0_of_eq huv), Or.inr rfl⟩
          · subst hp
            have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
            subst hq'
            have h1 : ((xor p (!p₂)) == p₀) ≠ true := by cases p <;> cases p₂ <;> decide
            have h2 : ((!p₂) == p₂) ≠ true := by cases p₂ <;> decide
            rw [if_neg h1, if_neg h2]
            dsimp only [shearEVec1Equiv, Equiv.coe_fn_mk]
            have huv : u = (fun _ => K.zero) ∨ v = (fun _ => K.zero) := by
              rcases h with ⟨hu, _⟩ | ⟨hu, hv⟩
              · rw [isBoundary_summand_tors] at hu
                rcases hu with ⟨hcontra, _⟩ | hu0
                · cases p <;> cases hcontra
                · exact Or.inl hu0
              · rw [isCycle_summand_tors] at hu
                rw [isBoundary_summand_tors] at hv
                rcases hv with ⟨_, hsq⟩ | hv0
                · rcases hu with hcontra | hqr | hu0
                  · cases p <;> cases hcontra
                  · omega
                  · exact Or.inl hu0
                · exact Or.inr hv0
            refine ⟨Or.inr rfl, Or.inr ?_⟩
            funext _
            rw [hmul0_of_eq huv, fmul_zero, fneg_zero, K.zero_add]
          · subst hq
            have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
            subst hp'
            have h1 : ((xor (!p₁) q') == p₀) ≠ true := by cases p₁ <;> cases q' <;> decide
            have h2 : (q' == q') = true := by cases q' <;> rfl
            rw [if_neg h1, if_pos h2]
            dsimp only [shearEVec1Equiv, Equiv.coe_fn_mk]
            have huv : u = (fun _ => K.zero) ∨ v = (fun _ => K.zero) := by
              rcases h with ⟨hu, hv⟩ | ⟨_, hv⟩
              · rw [isBoundary_summand_tors] at hu
                rw [isCycle_summand_tors] at hv
                rcases hu with ⟨_, hrq⟩ | hu0
                · rcases hv with hcontra | hqs | hv0
                  · cases q' <;> cases hcontra
                  · omega
                  · exact Or.inr hv0
                · exact Or.inl hu0
              · rw [isBoundary_summand_tors] at hv
                rcases hv with ⟨hcontra, _⟩ | hv0
                · cases q' <;> cases hcontra
                · exact Or.inr hv0
            refine ⟨Or.inr (funext fun _ => hmul0_of_eq huv), Or.inr ?_⟩
            funext _
            rw [hmul0_of_eq huv, fmul_zero, fneg_zero, K.zero_add]
          · have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
            have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
            subst hp'; subst hq'
            have h1 : ((xor (!p₁) (!p₂)) == p₀) = true := by cases p₁ <;> cases p₂ <;> rfl
            have h2 : ((!p₂) == p₂) ≠ true := by cases p₂ <;> decide
            rw [if_pos h1, if_neg h2]
            refine ⟨Or.inr rfl, ?_⟩
            rcases h with ⟨hu, _⟩ | ⟨_, hv⟩
            · rw [isBoundary_summand_tors] at hu
              rcases hu with ⟨_, hrq⟩ | hu0
              · left; exact ⟨by cases p₁ <;> cases p₂ <;> rfl, by omega⟩
              · right; funext _; rw [hu0]; exact fzero_mul K _
            · rw [isBoundary_summand_tors] at hv
              rcases hv with ⟨_, hsq⟩ | hv0
              · left; exact ⟨by cases p₁ <;> cases p₂ <;> rfl, by omega⟩
              · right; funext _; rw [hv0]; exact fmul_zero K _
        · intro u' v' hu' hv'
          rw [pageDiffRel_summand_tors] at hu' hv'
          rw [pageDiffRel_transportCouple]
          dsimp only [φ]
          rw [torsTorsModeEquiv_2_apply, torsTorsModeEquiv_2_apply, show xor p₁ p₂ = p₀ from rfl,
              torsTorsBaseEquiv_pure, torsTorsBaseEquiv_leibniz,
              pageDiffRel_prodCouple, pageDiffRel_torsCouple, pageDiffRel_torsCouple]
          by_cases hp : p = p₁ <;> by_cases hq : q' = p₂
          · subst hp; subst hq
            have hpb : (p == p) = true := by cases p <;> rfl
            have hqb : (q' == q') = true := by cases q' <;> rfl
            have h1 : ((xor p q') == p₀) = true := by cases p <;> cases q' <;> rfl
            have h2 : ((xor p q') == !p₀) ≠ true := by cases p <;> cases q' <;> decide
            have h3 : ((!(xor p q')) == p₀) ≠ true := by cases p <;> cases q' <;> decide
            rw [if_pos hpb] at hu'
            rw [if_pos hqb] at hv'
            rw [if_pos h1, if_neg h2, if_neg h3]; repeat (first | rw [if_pos h1] | rw [if_pos hqb])
            dsimp only [shearEVec1Equiv, Equiv.coe_fn_mk]
            by_cases hlt : q + 1 < r
            · have hltm : q + 1 < m := by omega
              have hlts : q + 1 < s := by omega
              rw [if_pos hlt] at hu'
              rw [if_pos hlts] at hv'
              rw [if_pos hltm]
              constructor
              · rw [hu']; funext _; exact fzero_mul K _
              · funext _
                rw [hu', hv', fzero_mul, fmul_zero, fmul_zero, fneg_zero, K.zero_add]
            · by_cases heq : q + 1 = r
              · have hltm : ¬ (q + 1 < m) := by omega
                have heqm : q + 1 = m := by omega
                have hlts : ¬ (q + 1 < s) := by omega
                have heqs : q + 1 = s := by omega
                rw [if_neg hlt, if_pos heq] at hu'
                rw [if_neg hlts, if_pos heqs] at hv'
                rw [if_neg hltm, if_pos heqm]
                constructor
                · rw [hu', K.one_mul, K.one_mul]
                · funext _
                  rw [hu', hv', K.one_mul, K.one_mul, fadd_right_neg]
              · have hltm : ¬ (q + 1 < m) := by omega
                have heqm : ¬ (q + 1 = m) := by omega
                have hlts : ¬ (q + 1 < s) := by omega
                have heqs : ¬ (q + 1 = s) := by omega
                rw [if_neg hlt, if_neg heq] at hu'
                rw [if_neg hlts, if_neg heqs] at hv'
                rw [if_neg hltm, if_neg heqm]
                constructor
                · rw [hu']; funext _; exact fzero_mul K _
                · funext _
                  rw [hu', hv', fmul_zero, fzero_mul, fmul_zero, fneg_zero, K.zero_add]
          · subst hp
            have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
            subst hq'
            have hpb : (p == p) = true := by cases p <;> rfl
            have hqb : ((!p₂) == p₂) ≠ true := by cases p₂ <;> decide
            have h1 : ((xor p (!p₂)) == p₀) ≠ true := by cases p <;> cases p₂ <;> decide
            have h2 : ((xor p (!p₂)) == !p₀) = true := by cases p <;> cases p₂ <;> rfl
            have h3 : ((!(xor p (!p₂))) == p₀) = true := by cases p <;> cases p₂ <;> rfl
            rw [if_pos hpb] at hu'
            rw [if_neg hqb] at hv'
            rw [if_neg h1, if_pos h2, if_pos h3]; repeat (first | rw [if_neg h1] | rw [if_neg hqb])
            dsimp only [shearEVec1Equiv, Equiv.coe_fn_mk]
            constructor
            · rw [hv']; funext _; rw [fmul_zero, fmul_zero]
            · by_cases hlt : q + 1 < r
              · have hltm : q + 1 < m := by omega
                rw [if_pos hlt] at hu'
                rw [if_pos hltm]
                rw [hu']; funext _; exact fzero_mul K _
              · by_cases heq : q + 1 = r
                · have hltm : ¬ (q + 1 < m) := by omega
                  have heqm : q + 1 = m := by omega
                  rw [if_neg hlt, if_pos heq] at hu'
                  rw [if_neg hltm, if_pos heqm]
                  rw [hu', K.one_mul, K.one_mul, fmul_zero, fneg_zero, fadd_zero]
                · have hltm : ¬ (q + 1 < m) := by omega
                  have heqm : ¬ (q + 1 = m) := by omega
                  rw [if_neg hlt, if_neg heq] at hu'
                  rw [if_neg hltm, if_neg heqm]
                  funext _
                  rw [hu', fzero_mul, fmul_zero, fneg_zero, K.zero_add]
          · subst hq
            have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
            subst hp'
            have hpb : ((!p₁) == p₁) ≠ true := by cases p₁ <;> decide
            have hqb : (q' == q') = true := by cases q' <;> rfl
            have h1 : ((xor (!p₁) q') == p₀) ≠ true := by cases p₁ <;> cases q' <;> decide
            have h2 : ((xor (!p₁) q') == !p₀) = true := by cases p₁ <;> cases q' <;> rfl
            have h3 : ((!(xor (!p₁) q')) == p₀) = true := by cases p₁ <;> cases q' <;> rfl
            rw [if_neg hpb] at hu'
            rw [if_pos hqb] at hv'
            rw [if_neg h1, if_pos h2, if_pos h3]; repeat (first | rw [if_neg h1] | rw [if_pos hqb])
            dsimp only [shearEVec1Equiv, Equiv.coe_fn_mk]
            constructor
            · rw [hu']; funext _; exact fzero_mul K _
            · by_cases hlt : q + 1 < s
              · have hltm : q + 1 < m := by omega
                rw [if_pos hlt] at hv'
                rw [if_pos hltm]
                rw [hv']; funext _; rw [fmul_zero, fmul_zero]
              · by_cases heq : q + 1 = s
                · have hltm : ¬ (q + 1 < m) := by omega
                  have heqm : q + 1 = m := by omega
                  rw [if_neg hlt, if_pos heq] at hv'
                  rw [if_neg hltm, if_pos heqm]
                  rw [hv', K.one_mul, K.one_mul, K.zero_add, koszulSign_not, fneg_mul]
                · have hltm : ¬ (q + 1 < m) := by omega
                  have heqm : ¬ (q + 1 = m) := by omega
                  rw [if_neg hlt, if_neg heq] at hv'
                  rw [if_neg hltm, if_neg heqm]
                  funext _
                  rw [hv', fmul_zero, fmul_zero, fneg_zero, K.zero_add]
          · have hp' : p = !p₁ := by cases p <;> cases p₁ <;> simp_all
            have hq' : q' = !p₂ := by cases q' <;> cases p₂ <;> simp_all
            subst hp'; subst hq'
            have hpb : ((!p₁) == p₁) ≠ true := by cases p₁ <;> decide
            have hqb : ((!p₂) == p₂) ≠ true := by cases p₂ <;> decide
            have h1 : ((xor (!p₁) (!p₂)) == p₀) = true := by cases p₁ <;> cases p₂ <;> rfl
            have h2 : ((xor (!p₁) (!p₂)) == !p₀) ≠ true := by cases p₁ <;> cases p₂ <;> decide
            have h3 : ((!(xor (!p₁) (!p₂))) == p₀) ≠ true := by cases p₁ <;> cases p₂ <;> decide
            rw [if_neg hpb] at hu'
            rw [if_neg hqb] at hv'
            rw [if_pos h1, if_neg h2, if_neg h3]; repeat (first | rw [if_pos h1] | rw [if_neg hqb])
            dsimp only [shearEVec1Equiv, Equiv.coe_fn_mk]
            constructor
            · by_cases hlt : q + 1 < m
              · rw [if_pos hlt, hv']; funext _; rw [fmul_zero, fmul_zero]
              · by_cases heq : q + 1 = m
                · rw [if_neg hlt, if_pos heq, hv']
                  rw [fmul_zero, fmul_zero, fmul_zero]
                · rw [if_neg hlt, if_neg heq]
            · funext _
              rw [hu', hv', fzero_mul, fmul_zero, fmul_zero, fmul_zero, fneg_zero, K.zero_add]

theorem pairTensorSpec (K : FieldData) (s₁ s₂ : Summand) :
    ∃ C₁₂ : ExactCouple K (fun b => GradedTensor K (summandDimE s₁) (summandDimE s₂) b),
      TensorSpec K (summandPageDim s₁) (summandPageDim s₂)
        (summandCouple K s₁) (summandCouple K s₂) C₁₂ := by
  cases s₁ with
  | free p₁ =>
    cases s₂ with
    | free p₂ => exact pairTensorSpec_free_free K p₁ p₂
    | tors s hs p₂ => exact pairTensorSpec_free_tors K p₁ s hs p₂
  | tors r hr p₁ =>
    cases s₂ with
    | free p₂ => exact pairTensorSpec_tors_free K r hr p₁ p₂
    | tors s hs p₂ => exact pairTensorSpec_tors_tors K r hr p₁ s hs p₂

def listCoupleAux (K : FieldData) : (L : List Summand) →
    { C : ExactCouple K (fun b => EVec K (listDimE L b)) // C.vecE = fun b => evecKVec K (listDimE L b) }
  | [] => ⟨zeroEVecCouple K, rfl⟩
  | s :: L =>
    let tail := listCoupleAux K L
    ⟨sumEVecCouple (summandCouple K s) tail.1 (summandCouple_vecE K s) tail.2, rfl⟩

def listCouple (K : FieldData) (L : List Summand) : ExactCouple K (fun b => EVec K (listDimE L b)) :=
  (listCoupleAux K L).1

theorem listCouple_vecE (K : FieldData) (L : List Summand) :
    (listCouple K L).vecE = fun b => evecKVec K (listDimE L b) :=
  (listCoupleAux K L).2

theorem summandListTensorSpec (K : FieldData) (s₁ : Summand) :
    ∀ (L₂ : List Summand),
      ∃ C₁₂ : ExactCouple K (fun b => GradedTensor K (summandDimE s₁) (listDimE L₂) b),
        TensorSpec K (summandPageDim s₁) (listPageDim L₂)
          (summandCouple K s₁) (listCouple K L₂) C₁₂
  | [] => zeroRightTensorSpec K (summandPageDim s₁) (summandCouple K s₁) (summandCouple_vecE K s₁)
  | s₂ :: L₂ => by
    rcases pairTensorSpec K s₁ s₂ with ⟨C_head, h_head⟩
    rcases summandListTensorSpec K s₁ L₂ with ⟨C_tail, h_tail⟩
    exact rightSumTensorSpec K h_head h_tail

theorem listTensorSpec (K : FieldData) :
    ∀ (L₁ L₂ : List Summand),
      ∃ C₁₂ : ExactCouple K (fun b => GradedTensor K (listDimE L₁) (listDimE L₂) b),
        TensorSpec K (listPageDim L₁) (listPageDim L₂)
          (listCouple K L₁) (listCouple K L₂) C₁₂
  | [], L₂ => zeroLeftTensorSpec K (listPageDim L₂) (listCouple K L₂) (listCouple_vecE K L₂)
  | s₁ :: L₁, L₂ => by
    rcases summandListTensorSpec K s₁ L₂ with ⟨C_head, h_head⟩
    rcases listTensorSpec K L₁ L₂ with ⟨C_tail, h_tail⟩
    exact leftSumTensorSpec K h_head h_tail

end PairTensorProofs

end OMA.P_mo_425139

theorem OMA.solution : type_of% @OMA.S_mo_425139.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L₁ L₂
    rcases OMA.P_mo_425139.listTensorSpec K L₁ L₂ with ⟨C₁₂, h1, h2, h12, hspec⟩
    refine ⟨OMA.P_mo_425139.listCouple K L₁, OMA.P_mo_425139.listCouple K L₂, C₁₂, ?_, ?_, ?_, ?_, hspec⟩
    · intro b u v; rw [h1]; rfl
    · intro b u v; rw [h2]; rfl
    · intro b x y; rw [h12]; rfl
    · intro b s x; rw [h12]; rfl
  · intro K r s hr hs
    exact ⟨OMA.P_mo_425139.tensorProj_surj K hr,
           fun M => ⟨OMA.P_mo_425139.exists_deltaOp_of_tensorProj_zero K M,
                     fun ⟨N, hN⟩ => hN ▸ OMA.P_mo_425139.tensorProj_deltaOp K N⟩,
           OMA.P_mo_425139.tensorProj_shiftLeftMat K hr,
           OMA.P_mo_425139.torEmbed_inj K hr hs,
           fun M => ⟨OMA.P_mo_425139.exists_torEmbed_of_deltaOp_zero K hr hs M,
                     fun ⟨c, hc⟩ => hc ▸ OMA.P_mo_425139.deltaOp_torEmbed K c⟩,
           OMA.P_mo_425139.shiftLeftMat_torEmbed K⟩
  · intro K E C φ hadd hsmul hi hDtrue
    exact OMA.P_mo_425139.obstruction_no_tor1 K E C φ hadd hsmul hi hDtrue
  · intro K hchar
    exact OMA.P_mo_425139.obstruction_unsigned K hchar

