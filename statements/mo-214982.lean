import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_214982

/-!
# Formalization of MathOverflow 214982: Centers of Noetherian Algebras and K-theory

Let E be a (possibly noncommutative) unital ring that is finitely generated over its
commutative center Z, with extension-of-scalars map F_* : K_1(Z) -> K_1(E) and
restriction-of-scalars map U_* : K_1(E) -> K_1(Z).

We formalize:
1. Projection formula for U_* o F_* on K_1: for any commutative ring Z and any Z-algebra E
   that is free of rank r >= 1 over Z, the composite U_* o F_* : K_1^(1)(Z) -> K_1^(r)(Z)
   satisfies U_*(F_*([u])) = [elemDiag_r(0, u)]^r for every u in Z^x.
2. Exact integral splitting for augmented Z-algebras: if E admits a Z-algebra augmentation
   eps : E -> Z (eps o algMap = id_Z), then F_* : K_1^(n)(Z) -> K_1^(n)(E) splits integrally
   via eps_* for every n >= 1.
3. Positive witness (endomorphism ring E = M_3(Z) = End_Z(Z^3)): E is noncommutative over Z,
   K_1^(1)(Z) is non-trivial ([-1] != [1]), and F_* : K_1^(1)(Z) -> K_1^(1)(M_3(Z)) splits
   integrally via a group homomorphism retraction (given by the 3x3 determinant).
4. Negative witness / obstruction to integral splitting (endomorphism ring E = M_2(Z)):
   for Z = Int and E = M_2(Int), F_*([-1]) = [1] in K_1^(1)(M_2(Int)) (since -I_2 is a
   commutator in GL_2(Int)), while [-1] != [1] in K_1^(1)(Int), so F_* admits NO retraction.
-/

/-! ### Part A: Rings, Algebras, Matrices, and GL_n -/

/-- Unital associative ring (self-contained, constructive). -/
structure ARing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_zero : ∀ a : Carrier, add a zero = a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero
  add_comm : ∀ a b : Carrier, add a b = add b a
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : Carrier, mul (add a b) c = add (mul a c) (mul b c)

/-- Commutative unital ring. -/
structure CommARing extends ARing where
  mul_comm : ∀ a b : Carrier, mul a b = mul b a

/-- Unital ring homomorphism. -/
structure ARingHom (R S : ARing) where
  toFun : R.Carrier → S.Carrier
  map_one : toFun R.one = S.one
  map_add : ∀ a b : R.Carrier, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b : R.Carrier, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- A (possibly noncommutative) Z-algebra: a ring E with a central ring map Z -> E. -/
structure ZAlgebra (Z : CommARing) where
  E : ARing
  algMap : ARingHom Z.toARing E
  central : ∀ (z : Z.Carrier) (e : E.Carrier), E.mul (algMap.toFun z) e = E.mul e (algMap.toFun z)

/-- Finite sum of f : Fin n -> R.Carrier in an ARing. -/
def finSum (R : ARing) : ∀ {n : Nat}, (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum R (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Basis data witnessing that a Z-algebra E is free of rank r over Z. -/
structure FreeZAlgBasis {Z : CommARing} (A : ZAlgebra Z) (r : Nat) where
  basis : Fin r → A.E.Carrier
  coord : A.E.Carrier → Fin r → Z.Carrier
  coord_add : ∀ (x y : A.E.Carrier) (i : Fin r),
    coord (A.E.add x y) i = Z.add (coord x i) (coord y i)
  coord_smul : ∀ (z : Z.Carrier) (x : A.E.Carrier) (i : Fin r),
    coord (A.E.mul (A.algMap.toFun z) x) i = Z.mul z (coord x i)
  expand : ∀ x : A.E.Carrier,
    finSum A.E (fun i : Fin r => A.E.mul (A.algMap.toFun (coord x i)) (basis i)) = x
  coord_basis : ∀ i j : Fin r,
    coord (basis j) i = if i.val = j.val then Z.one else Z.zero

/-- n x n matrices over R. -/
def Mat (n : Nat) (R : ARing) : Type := Fin n → Fin n → R.Carrier

/-- Identity n x n matrix. -/
def matId (n : Nat) (R : ARing) : Mat n R :=
  fun i j => if i.val = j.val then R.one else R.zero

/-- Matrix multiplication over R. -/
def matMul {n : Nat} (R : ARing) (A B : Mat n R) : Mat n R :=
  fun i j => finSum R (fun k : Fin n => R.mul (A i k) (B k j))

/-- Invertible n x n matrices GL_n(R). -/
structure GL (n : Nat) (R : ARing) where
  mat : Mat n R
  inv : Mat n R
  mul_inv : matMul R mat inv = matId n R
  inv_mul : matMul R inv mat = matId n R

/-- Identity element of GL_n(R). -/
def glOne (n : Nat) (R : ARing) : GL n R :=
  let h : matMul R (matId n R) (matId n R) = matId n R := by
    have hz_l : ∀ x : R.Carrier, R.mul R.zero x = R.zero := by
      intro x
      have h1 := R.right_distrib R.zero R.zero x
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul R.zero x))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      exact h2.symm
    have hz_r : ∀ x : R.Carrier, R.mul x R.zero = R.zero := by
      intro x
      have h1 := R.left_distrib x R.zero R.zero
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul x R.zero))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      exact h2.symm
    funext i j
    have hsum : ∀ (m : Nat) (hm : m ≤ n),
        finSum R (fun k : Fin m =>
          R.mul (if i.val = k.val then R.one else R.zero)
                (if k.val = j.val then R.one else R.zero)) =
        if i.val = j.val ∧ i.val < m then R.one else R.zero := by
      intro m
      induction m with
      | zero =>
        intro _
        dsimp only [finSum]
        rw [if_neg (fun hc => Nat.not_lt_zero i.val hc.2)]
      | succ m ih =>
        intro hm
        dsimp only [finSum]
        rw [ih (Nat.le_of_succ_le hm)]
        if hij : i.val = j.val then
          if hlt : i.val < m then
            have hne : i.val ≠ m := Nat.ne_of_lt hlt
            rw [if_pos ⟨hij, hlt⟩, if_neg hne, hz_l, R.add_zero,
                if_pos ⟨hij, Nat.lt_succ_of_lt hlt⟩]
          else
            rw [if_neg (fun hc => hlt hc.2)]
            if him : i.val = m then
              have hjm : m = j.val := him.symm.trans hij
              rw [if_pos him, if_pos hjm, R.one_mul, R.zero_add,
                  if_pos ⟨hij, by rw [him]; exact Nat.lt_succ_self m⟩]
            else
              have hnotlt : ¬ (i.val < m + 1) := by
                intro hlt1
                cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt1) with
                | inl h => exact hlt h
                | inr h => exact him h
              rw [if_neg him, hz_l, R.add_zero, if_neg (fun hc => hnotlt hc.2)]
        else
          rw [if_neg (fun hc : i.val = j.val ∧ i.val < m => hij hc.1),
              if_neg (fun hc : i.val = j.val ∧ i.val < m + 1 => hij hc.1)]
          if him : i.val = m then
            have hjm : m ≠ j.val := fun h => hij (him.trans h)
            rw [if_pos him, if_neg hjm, hz_r, R.add_zero]
          else
            rw [if_neg him, hz_l, R.add_zero]
    dsimp only [matMul, matId]
    rw [hsum n (Nat.le_refl n)]
    if hij : i.val = j.val then
      rw [if_pos ⟨hij, i.isLt⟩, if_pos hij]
    else
      rw [if_neg (fun hc => hij hc.1), if_neg hij]
  ⟨matId n R, matId n R, h, h⟩

/-- Multiplication in GL_n(R). -/
def glMul {n : Nat} {R : ARing} (A B : GL n R) : GL n R :=
  let hcore :
      (∀ X Y W : Mat n R, matMul R (matMul R X Y) W = matMul R X (matMul R Y W)) ∧
      (∀ X : Mat n R, matMul R (matId n R) X = X) := by
    have hz_l : ∀ x : R.Carrier, R.mul R.zero x = R.zero := by
      intro x
      have h1 := R.right_distrib R.zero R.zero x
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul R.zero x))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      exact h2.symm
    have hz_r : ∀ x : R.Carrier, R.mul x R.zero = R.zero := by
      intro x
      have h1 := R.left_distrib x R.zero R.zero
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul x R.zero))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      exact h2.symm
    have hsum_add : ∀ {m : Nat} (f g : Fin m → R.Carrier),
        finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
      intro m
      induction m with
      | zero => intro _ _; exact (R.zero_add R.zero).symm
      | succ m ih =>
        intro f g
        dsimp only [finSum]
        rw [ih]
        simp only [R.add_assoc]
        apply congrArg (R.add _)
        rw [← R.add_assoc (finSum R _), R.add_comm (finSum R _) (f ⟨m, _⟩), R.add_assoc]
    have hsum_lmul : ∀ {m : Nat} (c : R.Carrier) (f : Fin m → R.Carrier),
        R.mul c (finSum R f) = finSum R (fun i => R.mul c (f i)) := by
      intro m
      induction m with
      | zero => intro c _; exact hz_r c
      | succ m ih => intro c f; dsimp only [finSum]; rw [R.left_distrib, ih]
    have hsum_rmul : ∀ {m : Nat} (f : Fin m → R.Carrier) (c : R.Carrier),
        R.mul (finSum R f) c = finSum R (fun i => R.mul (f i) c) := by
      intro m
      induction m with
      | zero => intro _ c; exact hz_l c
      | succ m ih => intro f c; dsimp only [finSum]; rw [R.right_distrib, ih]
    have hsum_comm : ∀ {m k : Nat} (f : Fin m → Fin k → R.Carrier),
        finSum R (fun i => finSum R (fun j => f i j)) =
        finSum R (fun j => finSum R (fun i => f i j)) := by
      intro m
      induction m with
      | zero =>
        intro k f
        induction k with
        | zero => rfl
        | succ k ihk =>
          have h0 := ihk (fun i j => f i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          dsimp only [finSum] at h0 ⊢
          rw [← h0, R.zero_add]
      | succ m ihm =>
        intro k f
        dsimp only [finSum]
        rw [ihm, ← hsum_add]
    refine ⟨?_, ?_⟩
    · intro X Y W
      funext i j
      dsimp only [matMul]
      have h1 : finSum R (fun k : Fin n => R.mul (finSum R (fun l : Fin n => R.mul (X i l) (Y l k))) (W k j)) =
                finSum R (fun k : Fin n => finSum R (fun l : Fin n => R.mul (R.mul (X i l) (Y l k)) (W k j))) := by
        congr 1; funext k; exact hsum_rmul _ _
      rw [h1, hsum_comm]
      congr 1; funext l
      rw [hsum_lmul]
      congr 1; funext k
      exact R.mul_assoc _ _ _
    · intro X
      funext i j
      have hsum : ∀ (m : Nat) (hm : m ≤ n),
          finSum R (fun k : Fin m =>
            R.mul (if i.val = k.val then R.one else R.zero)
                  (X ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ j)) =
          if i.val < m then X i j else R.zero := by
        intro m
        induction m with
        | zero =>
          intro _
          dsimp only [finSum]
          rw [if_neg (Nat.not_lt_zero i.val)]
        | succ m ih =>
          intro hm
          dsimp only [finSum]
          rw [ih (Nat.le_of_succ_le hm)]
          if hlt : i.val < m then
            rw [if_pos hlt, if_neg (Nat.ne_of_lt hlt), hz_l, R.add_zero,
                if_pos (Nat.lt_succ_of_lt hlt)]
          else
            rw [if_neg hlt]
            if him : i.val = m then
              have hfin : (⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ : Fin n) = i :=
                Fin.ext him.symm
              rw [if_pos him, hfin, R.one_mul, R.zero_add,
                  if_pos (by rw [him]; exact Nat.lt_succ_self m)]
            else
              have hnotlt : ¬ (i.val < m + 1) := by
                intro hlt1
                cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt1) with
                | inl h => exact hlt h
                | inr h => exact him h
              rw [if_neg him, hz_l, R.add_zero, if_neg hnotlt]
      dsimp only [matMul, matId]
      rw [hsum n (Nat.le_refl n), if_pos i.isLt]
  ⟨matMul R A.mat B.mat, matMul R B.inv A.inv,
   by rw [hcore.1, ← hcore.1 B.mat B.inv A.inv, B.mul_inv, hcore.2, A.mul_inv],
   by rw [hcore.1, ← hcore.1 A.inv A.mat B.mat, A.inv_mul, hcore.2, B.inv_mul]⟩

/-- Inverse in GL_n(R). -/
def glInv {n : Nat} {R : ARing} (A : GL n R) : GL n R where
  mat := A.inv
  inv := A.mat
  mul_inv := A.inv_mul
  inv_mul := A.mul_inv

/-- Map on GL_n induced by a ring homomorphism phi : R -> S. -/
def glMap (n : Nat) {R S : ARing} (phi : ARingHom R S) (A : GL n R) : GL n S :=
  let hzero : phi.toFun R.zero = S.zero := by
    have h1 := phi.map_add R.zero R.zero
    rw [R.zero_add] at h1
    have h2 := congrArg (S.add (S.neg (phi.toFun R.zero))) h1
    rw [S.add_left_neg, ← S.add_assoc, S.add_left_neg, S.zero_add] at h2
    exact h2.symm
  let hsum : ∀ {m : Nat} (f : Fin m → R.Carrier),
      phi.toFun (finSum R f) = finSum S (fun k => phi.toFun (f k)) := by
    intro m
    induction m with
    | zero => intro _; exact hzero
    | succ m ih => intro f; dsimp only [finSum]; rw [phi.map_add, ih]
  let hpres : ∀ X Y : Mat n R, matMul R X Y = matId n R →
      matMul S (fun i j => phi.toFun (X i j)) (fun i j => phi.toFun (Y i j)) = matId n S := by
    intro X Y hXY
    funext i j
    have hij := congrArg phi.toFun (congrFun (congrFun hXY i) j)
    dsimp only [matMul, matId] at hij ⊢
    rw [hsum] at hij
    have heq : (fun k : Fin n => phi.toFun (R.mul (X i k) (Y k j))) =
               (fun k : Fin n => S.mul (phi.toFun (X i k)) (phi.toFun (Y k j))) := by
      funext k; exact phi.map_mul _ _
    rw [heq] at hij
    rw [hij]
    if h : i.val = j.val then
      rw [if_pos h, if_pos h]; exact phi.map_one
    else
      rw [if_neg h, if_neg h]; exact hzero
  ⟨fun i j => phi.toFun (A.mat i j), fun i j => phi.toFun (A.inv i j),
   hpres A.mat A.inv A.mul_inv, hpres A.inv A.mat A.inv_mul⟩

/-! ### Part B: Abelianization K_1^(n)(R) = GL_n(R)^ab -/

/-- Abelianization congruence on GL_n(R): smallest congruence identifying A * B with B * A. -/
inductive K1Rel (n : Nat) (R : ARing) : GL n R → GL n R → Prop
  | refl (A : GL n R) : K1Rel n R A A
  | symm {A B : GL n R} : K1Rel n R A B → K1Rel n R B A
  | trans {A B C : GL n R} : K1Rel n R A B → K1Rel n R B C → K1Rel n R A C
  | mul_compat {A1 A2 B1 B2 : GL n R} :
      K1Rel n R A1 A2 → K1Rel n R B1 B2 → K1Rel n R (glMul A1 B1) (glMul A2 B2)
  | comm (A B : GL n R) : K1Rel n R (glMul A B) (glMul B A)

def k1Setoid (n : Nat) (R : ARing) : Setoid (GL n R) where
  r := K1Rel n R
  iseqv := ⟨K1Rel.refl, K1Rel.symm, K1Rel.trans⟩

/-- Degree-n K_1 group K_1^(n)(R) = GL_n(R)^ab. -/
def K1 (n : Nat) (R : ARing) : Type := Quotient (k1Setoid n R)

/-- Canonical class [A] in K_1^(n)(R). -/
def k1Mk {n : Nat} {R : ARing} (A : GL n R) : K1 n R := Quotient.mk (k1Setoid n R) A

/-- Identity element [I_n] in K_1^(n)(R). -/
def k1One (n : Nat) (R : ARing) : K1 n R := k1Mk (glOne n R)

/-- Multiplication in K_1^(n)(R). -/
def k1Mul {n : Nat} {R : ARing} : K1 n R → K1 n R → K1 n R :=
  Quotient.lift₂ (fun A B => k1Mk (glMul A B))
    (fun _ _ _ _ h1 h2 => Quotient.sound (K1Rel.mul_compat h1 h2))

/-- Natural power x^r in K_1^(n)(R). -/
def k1Pow {n : Nat} {R : ARing} (x : K1 n R) : Nat → K1 n R
  | 0 => k1One n R
  | r + 1 => k1Mul (k1Pow x r) x

/-- Induced group homomorphism K_1^(n)(R) -> K_1^(n)(S) from a ring homomorphism phi : R -> S. -/
def k1Map (n : Nat) {R S : ARing} (phi : ARingHom R S) : K1 n R → K1 n S :=
  Quotient.lift (fun A => k1Mk (glMap n phi A)) (fun A B h => by
    have hmul : ∀ X Y : GL n R, glMap n phi (glMul X Y) = glMul (glMap n phi X) (glMap n phi Y) := by
      intro X Y
      have hzero : phi.toFun R.zero = S.zero := by
        have h1 := phi.map_add R.zero R.zero
        rw [R.zero_add] at h1
        have h2 := congrArg (S.add (S.neg (phi.toFun R.zero))) h1
        rw [S.add_left_neg, ← S.add_assoc, S.add_left_neg, S.zero_add] at h2
        exact h2.symm
      have hsum : ∀ {m : Nat} (f : Fin m → R.Carrier),
          phi.toFun (finSum R f) = finSum S (fun k => phi.toFun (f k)) := by
        intro m
        induction m with
        | zero => intro _; exact hzero
        | succ m ih => intro f; dsimp only [finSum]; rw [phi.map_add, ih]
      cases X; cases Y
      dsimp only [glMap, glMul]
      congr 1
      · funext i j; dsimp only [matMul]; rw [hsum]; congr 1; funext k; exact phi.map_mul _ _
      · funext i j; dsimp only [matMul]; rw [hsum]; congr 1; funext k; exact phi.map_mul _ _
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | mul_compat _ _ ih1 ih2 =>
      rw [hmul, hmul]
      exact Quotient.sound (K1Rel.mul_compat (Quotient.exact ih1) (Quotient.exact ih2))
    | comm X Y =>
      rw [hmul, hmul]
      exact Quotient.sound (K1Rel.comm _ _))

/-- Extension-of-scalars map F_* : K_1^(n)(Z) -> K_1^(n)(E) for a Z-algebra A. -/
def k1Ext {Z : CommARing} (A : ZAlgebra Z) (n : Nat) : K1 n Z.toARing → K1 n A.E :=
  k1Map n A.algMap

/-- Elementary diagonal matrix diag(u, 1, ..., 1) in GL_{r+1}(Z) from u in GL_1(Z). -/
def elemDiag0 (r : Nat) {Z : CommARing} (u : GL 1 Z.toARing) : GL (r + 1) Z.toARing :=
  let mkDiag (c : Z.Carrier) : Mat (r + 1) Z.toARing :=
    fun i j => if i.val = j.val then (if i.val = 0 then c else Z.one) else Z.zero
  let hdiag : ∀ a b : Z.Carrier, Z.mul a b = Z.one →
      matMul Z.toARing (mkDiag a) (mkDiag b) = matId (r + 1) Z.toARing := by
    intro a b hab
    have hz_l : ∀ x : Z.Carrier, Z.mul Z.zero x = Z.zero := by
      intro x
      have h1 := Z.right_distrib Z.zero Z.zero x
      rw [Z.zero_add] at h1
      have h2 := congrArg (Z.add (Z.neg (Z.mul Z.zero x))) h1
      rw [Z.add_left_neg, ← Z.add_assoc, Z.add_left_neg, Z.zero_add] at h2
      exact h2.symm
    have hz_r : ∀ x : Z.Carrier, Z.mul x Z.zero = Z.zero := by
      intro x; rw [Z.mul_comm]; exact hz_l x
    funext i j
    have hsum : ∀ (m : Nat) (hm : m ≤ r + 1),
        finSum Z.toARing (fun k : Fin m =>
          Z.mul (if i.val = k.val then (if i.val = 0 then a else Z.one) else Z.zero)
                (if k.val = j.val then (if k.val = 0 then b else Z.one) else Z.zero)) =
        if i.val = j.val ∧ i.val < m then Z.one else Z.zero := by
      intro m
      induction m with
      | zero =>
        intro _
        dsimp only [finSum]
        rw [if_neg (fun hc => Nat.not_lt_zero i.val hc.2)]
      | succ m ih =>
        intro hm
        dsimp only [finSum]
        rw [ih (Nat.le_of_succ_le hm)]
        if hij : i.val = j.val then
          if hlt : i.val < m then
            rw [if_pos ⟨hij, hlt⟩, if_neg (Nat.ne_of_lt hlt), hz_l, Z.add_zero,
                if_pos ⟨hij, Nat.lt_succ_of_lt hlt⟩]
          else
            rw [if_neg (fun hc => hlt hc.2)]
            if him : i.val = m then
              have hjm : m = j.val := him.symm.trans hij
              have hlt1 : i.val < m + 1 := by rw [him]; exact Nat.lt_succ_self m
              rw [if_pos him, if_pos hjm, Z.zero_add,
                  if_pos (c := i.val = j.val ∧ i.val < m + 1) ⟨hij, hlt1⟩, him]
              if hm0 : m = 0 then
                rw [if_pos hm0, if_pos hm0]; exact hab
              else
                rw [if_neg hm0, if_neg hm0]; exact Z.one_mul Z.one
            else
              have hnotlt : ¬ (i.val < m + 1) := by
                intro hlt1
                cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt1) with
                | inl h => exact hlt h
                | inr h => exact him h
              rw [if_neg him, hz_l, Z.add_zero,
                  if_neg (fun hc : i.val = j.val ∧ i.val < m + 1 => hnotlt hc.2)]
        else
          rw [if_neg (fun hc : i.val = j.val ∧ i.val < m => hij hc.1),
              if_neg (fun hc : i.val = j.val ∧ i.val < m + 1 => hij hc.1)]
          if him : i.val = m then
            have hjm : m ≠ j.val := fun h => hij (him.trans h)
            rw [if_pos him, if_neg hjm, hz_r, Z.add_zero]
          else
            rw [if_neg him, hz_l, Z.add_zero]
    dsimp only [matMul, matId, mkDiag]
    rw [hsum (r + 1) (Nat.le_refl (r + 1))]
    if hij : i.val = j.val then
      rw [if_pos ⟨hij, i.isLt⟩, if_pos hij]
    else
      rw [if_neg (fun hc => hij hc.1), if_neg hij]
  let hu1 : Z.mul (u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
                  (u.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) = Z.one := by
    have h := congrFun (congrFun u.mul_inv ⟨0, Nat.lt_succ_self 0⟩) ⟨0, Nat.lt_succ_self 0⟩
    dsimp only [matMul, matId, finSum] at h
    rw [Z.zero_add, if_pos rfl] at h
    exact h
  let hu2 : Z.mul (u.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩)
                  (u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) = Z.one := by
    rw [Z.mul_comm]; exact hu1
  ⟨mkDiag (u.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩),
   mkDiag (u.inv ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩),
   hdiag _ _ hu1, hdiag _ _ hu2⟩

/-- Regular representation matrix of e in E with respect to a Z-basis B of rank r. -/
def regRepMat {Z : CommARing} {A : ZAlgebra Z} {r : Nat} (B : FreeZAlgBasis A r)
    (e : A.E.Carrier) : Mat r Z.toARing :=
  fun i j => B.coord (A.E.mul e (B.basis j)) i

/-- Ring of integers Z as a CommARing. -/
def intCommRing : CommARing where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  mul_comm := Int.mul_comm

/-- Main theorem of MathOverflow 214982 (Centers of Noetherian Algebras and K-theory):
    (1) Projection formula for restriction-of-scalars U_* composed with extension-of-scalars F_*:
        for any commutative ring Z, any Z-algebra A that is free of rank r + 1 over Z with
        basis B, there exists a restriction-of-scalars homomorphism U_* : K_1^(1)(E) -> K_1^(r+1)(Z)
        mapping [e] to the class of its regular-representation matrix regRepMat B e, such that
        for every u in GL_1(Z), U_*(F_*([u])) = [elemDiag0 r u]^(r + 1) in K_1^(r+1)(Z).
    (2) Exact integral splitting for augmented Z-algebras: if a Z-algebra A admits a Z-algebra
        augmentation eps : E -> Z (eps o algMap = id_Z), then for every n >= 1, F_* : K_1^(n)(Z) -> K_1^(n)(E)
        splits integrally via eps_* (eps_*(F_*(x)) = x for all x in K_1^(n)(Z)).
    (3) Positive witness (noncommutative endomorphism algebra E = M_3(Int) over Int):
        there exists a noncommutative Int-algebra A (namely M_3(Int)) such that K_1^(1)(Int) is
        non-trivial (there exist x != y in K_1^(1)(Int)) and F_* : K_1^(1)(Int) -> K_1^(1)(E)
        admits a multiplicative group-homomorphism splitting s : K_1^(1)(E) -> K_1^(1)(Int).
    (4) Negative witness (obstruction to integral splitting for E = M_2(Int) over Int):
        there exists a noncommutative Int-algebra A (namely M_2(Int)) free of rank 4 over Int
        such that F_* : K_1^(1)(Int) -> K_1^(1)(E) is NOT injective (there exist x != y in
        K_1^(1)(Int) with F_*(x) = F_*(y)), and hence admits NO retraction s with s o F_* = id. -/
theorem main :
    -- (1) Projection formula U_* o F_* = (r + 1)-th power of stabilization on K_1
    (∀ (Z : CommARing) (A : ZAlgebra Z) (r : Nat) (B : FreeZAlgBasis A (r + 1)),
      ∃ U : K1 1 A.E → K1 (r + 1) Z.toARing,
        (∀ x y : K1 1 A.E, U (k1Mul x y) = k1Mul (U x) (U y)) ∧
        (∀ (e : GL 1 A.E), ∃ (M : GL (r + 1) Z.toARing),
          M.mat = regRepMat B (e.mat ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩) ∧
          U (k1Mk e) = k1Mk M) ∧
        (∀ u : GL 1 Z.toARing,
          U (k1Ext A 1 (k1Mk u)) = k1Pow (k1Mk (elemDiag0 r u)) (r + 1))) ∧
    -- (2) Integral splitting for augmented Z-algebras
    (∀ (Z : CommARing) (A : ZAlgebra Z) (eps : ARingHom A.E Z.toARing),
      (∀ z : Z.Carrier, eps.toFun (A.algMap.toFun z) = z) →
      ∀ (n : Nat) (x : K1 n Z.toARing),
        k1Map n eps (k1Ext A n x) = x) ∧
    -- (3) Positive witness: noncommutative Int-algebra M_3(Int) where F_* splits integrally
    (∃ (A : ZAlgebra intCommRing),
      (∃ a b : A.E.Carrier, A.E.mul a b ≠ A.E.mul b a) ∧
      (∃ x y : K1 1 intCommRing.toARing, x ≠ y) ∧
      (∃ s : K1 1 A.E → K1 1 intCommRing.toARing,
        (∀ u v : K1 1 A.E, s (k1Mul u v) = k1Mul (s u) (s v)) ∧
        (∀ x : K1 1 intCommRing.toARing, s (k1Ext A 1 x) = x))) ∧
    -- (4) Negative witness: noncommutative rank-4 free Int-algebra M_2(Int) where F_* cannot split
    (∃ (A : ZAlgebra intCommRing) (_ : FreeZAlgBasis A 4),
      (∃ a b : A.E.Carrier, A.E.mul a b ≠ A.E.mul b a) ∧
      (∃ x y : K1 1 intCommRing.toARing, x ≠ y ∧ k1Ext A 1 x = k1Ext A 1 y) ∧
      (¬ ∃ s : K1 1 A.E → K1 1 intCommRing.toARing,
        ∀ x : K1 1 intCommRing.toARing, s (k1Ext A 1 x) = x)) := by
  sorry

end OMA.S_mo_214982
