import Mathlib.Init

/-!
# Obstructions to cohomology ring realization

Source: https://mathoverflow.net/questions/312272

For the first question, consider realizations subject to Poincare duality
and hard Lefschetz, for instance cohomology of a connected smooth complex
projective variety. The argument uses these two standard properties as
tests on candidate algebras. It derives symmetry, monotonicity up to the
middle degree and parity restrictions, then exhibits a duality algebra
passing the numerical tests that still admits no Lefschetz class.
Consequently such an algebra cannot occur in this setting.

The remaining examples compare explicit multiplication tables and
integral intersection forms. No general sufficiency criterion or
construction of varieties with prescribed cohomology is asserted.
-/

namespace OMA.S_mo_312272

def natCast {α : Type} (z o : α) (add : α → α → α) : Nat → α
  | 0 => z
  | n + 1 => add (natCast z o add n) o

structure FieldChar0 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  decEq : DecidableEq Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  char_zero : ∀ n : Nat, n ≠ 0 → natCast zero one add n ≠ zero

def finSum (K : FieldChar0) : (n : Nat) → (Fin n → K.Carrier) → K.Carrier
  | 0, _ => K.zero
  | n + 1, f => K.add (finSum K n (fun i => f i.castSucc)) (f (Fin.last n))

def vZero (K : FieldChar0) (n : Nat) : Fin n → K.Carrier :=
  fun _ => K.zero

def vAdd (K : FieldChar0) {n : Nat} (u v : Fin n → K.Carrier) : Fin n → K.Carrier :=
  fun i => K.add (u i) (v i)

def vSmul (K : FieldChar0) {n : Nat} (c : K.Carrier) (v : Fin n → K.Carrier) : Fin n → K.Carrier :=
  fun i => K.mul c (v i)

def stdBasis (K : FieldChar0) {n : Nat} (i : Fin n) : Fin n → K.Carrier :=
  fun j => @ite _ (i = j) (inferInstance) K.one K.zero

def castVec {K : FieldChar0} {m n : Nat} (h : m = n) (v : Fin m → K.Carrier) : Fin n → K.Carrier :=
  fun i => v (i.cast h.symm)

def matMul (K : FieldChar0) {m k n : Nat}
    (A : Fin m → Fin k → K.Carrier) (B : Fin k → Fin n → K.Carrier) : Fin m → Fin n → K.Carrier :=
  fun i j => finSum K k (fun r => K.mul (A i r) (B r j))

def matId (K : FieldChar0) (n : Nat) : Fin n → Fin n → K.Carrier :=
  fun i j => if i = j then K.one else K.zero

def matVec (K : FieldChar0) {m n : Nat}
    (A : Fin m → Fin n → K.Carrier) (v : Fin n → K.Carrier) : Fin m → K.Carrier :=
  fun i => finSum K n (fun j => K.mul (A i j) (v j))

def IsInvertible (K : FieldChar0) {m n : Nat} (A : Fin m → Fin n → K.Carrier) : Prop :=
  ∃ B : Fin n → Fin m → K.Carrier, matMul K A B = matId K m ∧ matMul K B A = matId K n

def IsInjectiveMat (K : FieldChar0) {m n : Nat} (A : Fin m → Fin n → K.Carrier) : Prop :=
  ∀ v : Fin n → K.Carrier, matVec K A v = vZero K m → v = vZero K n

def signK (K : FieldChar0) (n : Nat) : K.Carrier :=
  if n % 2 = 0 then K.one else K.neg K.one

structure GradedCommAlg (K : FieldChar0) (dim : Nat → Nat) where
  unit : Fin (dim 0) → K.Carrier
  mul : (i j : Nat) → (Fin (dim i) → K.Carrier) → (Fin (dim j) → K.Carrier) →
    (Fin (dim (i + j)) → K.Carrier)
  mul_add_left : ∀ i j x₁ x₂ y,
    mul i j (vAdd K x₁ x₂) y = vAdd K (mul i j x₁ y) (mul i j x₂ y)
  mul_smul_left : ∀ i j c x y,
    mul i j (vSmul K c x) y = vSmul K c (mul i j x y)
  mul_add_right : ∀ i j x y₁ y₂,
    mul i j x (vAdd K y₁ y₂) = vAdd K (mul i j x y₁) (mul i j x y₂)
  mul_smul_right : ∀ i j c x y,
    mul i j x (vSmul K c y) = vSmul K c (mul i j x y)
  mul_assoc : ∀ i j k x y z,
    castVec (congrArg dim (Nat.add_assoc i j k)) (mul (i + j) k (mul i j x y) z) =
      mul i (j + k) x (mul j k y z)
  mul_graded_comm : ∀ i j x y,
    castVec (congrArg dim (Nat.add_comm i j)) (mul i j x y) =
      vSmul K (signK K (i * j)) (mul j i y x)
  mul_one_left : ∀ j y,
    castVec (congrArg dim (Nat.zero_add j)) (mul 0 j unit y) = y
  mul_one_right : ∀ i x,
    castVec (congrArg dim (Nat.add_zero i)) (mul i 0 x unit) = x

def powL (K : FieldChar0) {dim : Nat → Nat} (A : GradedCommAlg K dim)
    (L : Fin (dim 2) → K.Carrier) : (k : Nat) → (Fin (dim (2 * k)) → K.Carrier)
  | 0 => A.unit
  | k + 1 => A.mul (2 * k) 2 (powL K A L k) L

def pdMatrix (K : FieldChar0) {dim : Nat → Nat} (A : GradedCommAlg K dim) (d : Nat)
    (htop : dim (2 * d) = 1) (i : Nat) (hi : i ≤ 2 * d) :
    Fin (dim i) → Fin (dim (2 * d - i)) → K.Carrier :=
  fun a b =>
    let prod := A.mul i (2 * d - i) (stdBasis K a) (stdBasis K b)
    let hdeg : dim (i + (2 * d - i)) = 1 :=
      Eq.trans (congrArg dim (Nat.add_sub_of_le hi)) htop
    castVec hdeg prod ⟨0, Nat.zero_lt_one⟩

def PoincareDuality (K : FieldChar0) {dim : Nat → Nat} (A : GradedCommAlg K dim) (d : Nat) : Prop :=
  dim 0 = 1 ∧
  ∃ htop : dim (2 * d) = 1,
    (∀ i, 2 * d < i → dim i = 0) ∧
    (∀ i (hi : i ≤ 2 * d), IsInvertible K (pdMatrix K A d htop i hi))

def lefschetzMatrix (K : FieldChar0) {dim : Nat → Nat} (A : GradedCommAlg K dim) (d : Nat)
    (L : Fin (dim 2) → K.Carrier) (i : Nat) (hi : i ≤ d) :
    Fin (dim (2 * d - i)) → Fin (dim i) → K.Carrier :=
  fun r c =>
    let prod := A.mul i (2 * (d - i)) (stdBasis K c) (powL K A L (d - i))
    let hdeg : dim (i + 2 * (d - i)) = dim (2 * d - i) :=
      congrArg dim (by omega)
    castVec hdeg prod r

def HardLefschetz (K : FieldChar0) {dim : Nat → Nat} (A : GradedCommAlg K dim) (d : Nat) : Prop :=
  ∃ L : Fin (dim 2) → K.Carrier,
    ∀ i (hi : i ≤ d), IsInvertible K (lefschetzMatrix K A d L i hi)

def GradedAlgIso (K : FieldChar0) {dimA dimB : Nat → Nat}
    (A : GradedCommAlg K dimA) (B : GradedCommAlg K dimB) : Prop :=
  ∃ f : (i : Nat) → Fin (dimB i) → Fin (dimA i) → K.Carrier,
    (∀ i, IsInvertible K (f i)) ∧
    matVec K (f 0) A.unit = B.unit ∧
    (∀ i j x y,
      matVec K (f (i + j)) (A.mul i j x y) = B.mul i j (matVec K (f i) x) (matVec K (f j) y))

def hopfDim : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | _ => 0

def hopfMul (K : FieldChar0) :
    (i j : Nat) → (Fin (hopfDim i) → K.Carrier) → (Fin (hopfDim j) → K.Carrier) →
      (Fin (hopfDim (i + j)) → K.Carrier)
  | 0, j, x, y => fun idx =>
      K.mul (x ⟨0, Nat.zero_lt_one⟩) (y (idx.cast (congrArg hopfDim (Nat.zero_add j))))
  | 1, 0, x, y => fun idx => K.mul (x idx) (y ⟨0, Nat.zero_lt_one⟩)
  | 1, 3, x, y => fun _ => K.mul (x ⟨0, Nat.zero_lt_one⟩) (y ⟨0, Nat.zero_lt_one⟩)
  | 3, 0, x, y => fun idx => K.mul (x idx) (y ⟨0, Nat.zero_lt_one⟩)
  | 3, 1, x, y => fun _ => K.neg (K.mul (x ⟨0, Nat.zero_lt_one⟩) (y ⟨0, Nat.zero_lt_one⟩))
  | 4, 0, x, y => fun idx => K.mul (x idx) (y ⟨0, Nat.zero_lt_one⟩)
  | _, _, _, _ => fun _ => K.zero

def nlDim : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0

def nlMul (K : FieldChar0) :
    (i j : Nat) → (Fin (nlDim i) → K.Carrier) → (Fin (nlDim j) → K.Carrier) →
      (Fin (nlDim (i + j)) → K.Carrier)
  | 0, j, x, y => fun idx =>
      K.mul (x ⟨0, Nat.zero_lt_one⟩) (y (idx.cast (congrArg nlDim (Nat.zero_add j))))
  | 1, 0, x, y => fun idx => K.mul (x idx) (y ⟨0, Nat.zero_lt_one⟩)
  | 1, 3, x, y => fun _ =>
      K.add (K.mul (x ⟨0, by decide⟩) (y ⟨0, by decide⟩))
            (K.mul (x ⟨1, by decide⟩) (y ⟨1, by decide⟩))
  | 2, 0, x, y => fun idx => K.mul (x idx) (y ⟨0, Nat.zero_lt_one⟩)
  | 2, 2, x, y => fun _ => K.mul (x ⟨0, Nat.zero_lt_one⟩) (y ⟨0, Nat.zero_lt_one⟩)
  | 3, 0, x, y => fun idx => K.mul (x idx) (y ⟨0, Nat.zero_lt_one⟩)
  | 3, 1, x, y => fun _ =>
      K.neg (K.add (K.mul (x ⟨0, by decide⟩) (y ⟨0, by decide⟩))
                   (K.mul (x ⟨1, by decide⟩) (y ⟨1, by decide⟩)))
  | 4, 0, x, y => fun idx => K.mul (x idx) (y ⟨0, Nat.zero_lt_one⟩)
  | _, _, _, _ => fun _ => K.zero

def projDim (d : Nat) (i : Nat) : Nat :=
  if i % 2 = 0 ∧ i ≤ 2 * d then 1 else 0

def projMul (K : FieldChar0) (d : Nat) (i j : Nat)
    (x : Fin (projDim d i) → K.Carrier) (y : Fin (projDim d j) → K.Carrier) :
    Fin (projDim d (i + j)) → K.Carrier :=
  fun idx =>
    if hi : i % 2 = 0 ∧ i ≤ 2 * d then
      if hj : j % 2 = 0 ∧ j ≤ 2 * d then
        let hx : 0 < projDim d i := by dsimp [projDim]; simp [hi]
        let hy : 0 < projDim d j := by dsimp [projDim]; simp [hj]
        K.mul (x ⟨0, hx⟩) (y ⟨0, hy⟩)
      else K.zero
    else
      let _ := idx
      K.zero

def curveDim (g : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 2 * g
  | 2 => 1
  | _ => 0

def curveMul (K : FieldChar0) (g : Nat) :
    (i j : Nat) → (Fin (curveDim g i) → K.Carrier) → (Fin (curveDim g j) → K.Carrier) →
      (Fin (curveDim g (i + j)) → K.Carrier)
  | 0, j, x, y => fun idx =>
      K.mul (x ⟨0, Nat.zero_lt_one⟩) (y (idx.cast (congrArg (curveDim g) (Nat.zero_add j))))
  | 1, 0, x, y => fun idx => K.mul (x idx) (y ⟨0, Nat.zero_lt_one⟩)
  | 1, 1, x, y => fun _ =>
      finSum K g (fun r =>
        K.add (K.mul (x ⟨2 * r.val, by change _ < 2 * g; omega⟩)
                     (y ⟨2 * r.val + 1, by change _ < 2 * g; omega⟩))
              (K.neg (K.mul (x ⟨2 * r.val + 1, by change _ < 2 * g; omega⟩)
                            (y ⟨2 * r.val, by change _ < 2 * g; omega⟩))))
  | 2, 0, x, y => fun idx => K.mul (x idx) (y ⟨0, Nat.zero_lt_one⟩)
  | _, _, _, _ => fun _ => K.zero

def hirzDim : Nat → Nat
  | 0 => 1
  | 2 => 2
  | 4 => 1
  | _ => 0

def hirzMul (K : FieldChar0) (n : Nat) :
    (i j : Nat) → (Fin (hirzDim i) → K.Carrier) → (Fin (hirzDim j) → K.Carrier) →
      (Fin (hirzDim (i + j)) → K.Carrier)
  | 0, j, x, y => fun idx =>
      K.mul (x ⟨0, Nat.zero_lt_one⟩) (y (idx.cast (congrArg hirzDim (Nat.zero_add j))))
  | 2, 0, x, y => fun idx => K.mul (x idx) (y ⟨0, Nat.zero_lt_one⟩)
  | 2, 2, x, y => fun _ =>
      let x0 := x ⟨0, by decide⟩
      let x1 := x ⟨1, by decide⟩
      let y0 := y ⟨0, by decide⟩
      let y1 := y ⟨1, by decide⟩
      let nK := natCast K.zero K.one K.add n
      K.add (K.add (K.mul x0 y1) (K.mul x1 y0)) (K.neg (K.mul nK (K.mul x1 y1)))
  | 4, 0, x, y => fun idx => K.mul (x idx) (y ⟨0, Nat.zero_lt_one⟩)
  | _, _, _, _ => fun _ => K.zero

def hirzIntForm (n : Nat) (x y : Int) : Int :=
  2 * x * y - (n : Int) * (y * y)

theorem main :

    (Nonempty FieldChar0 ∧
     (∀ (K : FieldChar0) (dim : Nat → Nat) (A : GradedCommAlg K dim) (i : Nat), i % 2 = 1 →
        ∀ x : Fin (dim i) → K.Carrier, A.mul i i x x = vZero K (dim (i + i))) ∧
     (∀ (K : FieldChar0) (n : Nat) (S : Fin n → Fin n → K.Carrier),
        (∀ i j, S j i = K.neg (S i j)) → IsInjectiveMat K S → n % 2 = 0) ∧
     (∀ (K : FieldChar0) (d : Nat) (dim : Nat → Nat) (A : GradedCommAlg K dim),
        PoincareDuality K A d → HardLefschetz K A d →
          (∀ i, i ≤ 2 * d → dim i = dim (2 * d - i)) ∧
          (∀ i, i + 1 ≤ d → dim i ≤ dim (i + 2)) ∧
          (∀ i, i % 2 = 1 → dim i % 2 = 0))) ∧

    ((∀ K : FieldChar0,
        ∃ A : GradedCommAlg K hopfDim, A.mul = hopfMul K ∧
          PoincareDuality K A 2 ∧ ¬ HardLefschetz K A 2) ∧
     (∀ K : FieldChar0,
        ∃ A : GradedCommAlg K nlDim, A.mul = nlMul K ∧
          PoincareDuality K A 2 ∧
          (∀ i, i % 2 = 1 → nlDim i % 2 = 0) ∧
          (∀ i, i + 1 ≤ 2 → nlDim i ≤ nlDim (i + 2)) ∧
          ¬ HardLefschetz K A 2)) ∧

    ((∀ (K : FieldChar0) (d : Nat),
        ∃ A : GradedCommAlg K (projDim d), A.mul = projMul K d ∧
          PoincareDuality K A d ∧ HardLefschetz K A d) ∧
     (∀ (K : FieldChar0) (g : Nat),
        ∃ A : GradedCommAlg K (curveDim g), A.mul = curveMul K g ∧
          PoincareDuality K A 1 ∧ HardLefschetz K A 1)) ∧

    ((∀ K : FieldChar0,
        ∃ F : Nat → GradedCommAlg K hirzDim,
          ∀ n : Nat, (F n).mul = hirzMul K n ∧
            PoincareDuality K (F n) 2 ∧ HardLefschetz K (F n) 2 ∧
            GradedAlgIso K (F n) (F 0)) ∧
     (∀ m : Nat,
        ∃ a b c d : Int, a * d - b * c = 1 ∧
          ∀ x y : Int, hirzIntForm (2 * m) (a * x + b * y) (c * x + d * y) = hirzIntForm 0 x y) ∧
     (∀ m : Nat,
        ¬ ∃ a b c d : Int,
          ∀ x y : Int, hirzIntForm 0 (a * x + b * y) (c * x + d * y) = hirzIntForm (2 * m + 1) x y)) := by
  sorry

end OMA.S_mo_312272
