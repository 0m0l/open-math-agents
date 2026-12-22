import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 321179:
"Cohomological indices VS cup-length, Lusternik-Schnirelmann category,
betti sum in critical point set theory"
https://mathoverflow.net/questions/321179

Formalization of the algebraic cohomology framework comparing:
1. The Fadell-Rabinowitz cohomological index `ind_α(φ)` (smallest `d` with `φ(α^d) = 0`);
2. The Givental-style image-dimension index `ind̃(φ) = dim im(φ)`;
3. Cup-length `CL(B)` and Betti sum `BS(B) = dim B`;
4. Monotonicity under equivariant factorizations `φ_X = ψ ∘ φ_Y`, subadditivity under
   relative cup-product annihilation (Fadell-Rabinowitz / Théret critical-set jump);
5. Non-degenerate witnesses over `GF(2)` showing:
   - strict separation `ind_u(φ) = 1 < 2 = ind̃(φ)` for a 2-generator classifying algebra;
   - failure of monotonicity of `CL` and `BS` under `S¹ ↪ D²` (`CL(S¹) = 1 > 0 = CL(D²)`,
     `BS(S¹) = 2 > 1 = BS(D²)`), answering Question 4 in the negative.
-/

namespace OMA.S_mo_321179

/-- A discrete field (constructive field with decidable equality). -/
structure BaseField where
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
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul (inv a) a = one

/-- An `ℕ`-graded associative unital algebra over a field `K`, equipped with
homogeneous predicates and degree-`n` linear projections. -/
structure GradedAlg (K : BaseField) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero
  zero_smul : ∀ x, smul K.zero x = zero
  one_smul : ∀ x, smul K.one x = x
  smul_zero : ∀ c, smul c zero = zero
  mul_smul : ∀ a b x, smul (K.mul a b) x = smul a (smul b x)
  add_smul : ∀ a b x, smul (K.add a b) x = add (smul a x) (smul b x)
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  Homog : Nat → Carrier → Prop
  homog_zero : ∀ n, Homog n zero
  homog_one : Homog 0 one
  homog_add : ∀ n x y, Homog n x → Homog n y → Homog n (add x y)
  homog_smul : ∀ n c x, Homog n x → Homog n (smul c x)
  homog_mul : ∀ m n x y, Homog m x → Homog n y → Homog (m + n) (mul x y)
  proj : Nat → Carrier → Carrier
  proj_zero : ∀ n, proj n zero = zero
  proj_add : ∀ n x y, proj n (add x y) = add (proj n x) (proj n y)
  proj_smul : ∀ n c x, proj n (smul c x) = smul c (proj n x)
  proj_homog_eq : ∀ n x, Homog n x → proj n x = x
  proj_homog_ne : ∀ m n x, Homog m x → m ≠ n → proj n x = zero

/-- A graded `K`-algebra homomorphism (modeling `f* : H*(BG) → H*(X_G)` or
restriction `j* : H*(Y_G) → H*(X_G)`). -/
structure GradedAlgHom {K : BaseField} (A B : GradedAlg K) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (A.smul c x) = B.smul c (toFun x)
  map_homog : ∀ n x, A.Homog n x → B.Homog n (toFun x)

/-- Composition of graded algebra homomorphisms. -/
def GradedAlgHom.comp {K : BaseField} {A B C : GradedAlg K}
    (ψ : GradedAlgHom B C) (φ : GradedAlgHom A B) : GradedAlgHom A C where
  toFun x := ψ.toFun (φ.toFun x)
  map_zero := by rw [φ.map_zero, ψ.map_zero]
  map_one := by rw [φ.map_one, ψ.map_one]
  map_add x y := by rw [φ.map_add, ψ.map_add]
  map_mul x y := by rw [φ.map_mul, ψ.map_mul]
  map_smul c x := by rw [φ.map_smul, ψ.map_smul]
  map_homog n x hx := ψ.map_homog n _ (φ.map_homog n x hx)

/-- Powers `x^k` in a graded algebra `A`. -/
def algPow {K : BaseField} (A : GradedAlg K) (x : A.Carrier) : Nat → A.Carrier
  | 0 => A.one
  | k + 1 => A.mul (algPow A x k) x

/-- List of powers `[1, x, x^2, …, x^{n-1}]`. -/
def powerList {K : BaseField} (A : GradedAlg K) (x : A.Carrier) (n : Nat) : List A.Carrier :=
  (List.range n).map (algPow A x)

/-- Linear combination `∑ c_i • v_i`. -/
def linComb {K : BaseField} (A : GradedAlg K) : List (K.Carrier × A.Carrier) → A.Carrier
  | [] => A.zero
  | (c, v) :: rest => A.add (A.smul c v) (linComb A rest)

/-- Linear independence of a finite list of elements in `A`. -/
def LinIndep {K : BaseField} (A : GradedAlg K) (vs : List A.Carrier) : Prop :=
  ∀ cs : List K.Carrier,
    cs.length = vs.length →
    linComb A (cs.zip vs) = A.zero →
    ∀ c ∈ cs, c = K.zero

/-- Membership in the `K`-linear span of a finite list `vs`. -/
def InSpan {K : BaseField} (A : GradedAlg K) (vs : List A.Carrier) (x : A.Carrier) : Prop :=
  ∃ cs : List K.Carrier, cs.length = vs.length ∧ linComb A (cs.zip vs) = x

/-- A subset `P ⊆ A` has `K`-dimension at least `n`. -/
def HasDimAtLeast {K : BaseField} (A : GradedAlg K) (P : A.Carrier → Prop) (n : Nat) : Prop :=
  ∃ vs : List A.Carrier, vs.length = n ∧ (∀ v ∈ vs, P v) ∧ LinIndep A vs

/-- A subset `P ⊆ A` has `K`-dimension at most `n`. -/
def HasDimAtMost {K : BaseField} (A : GradedAlg K) (P : A.Carrier → Prop) (n : Nat) : Prop :=
  ∃ vs : List A.Carrier, vs.length ≤ n ∧ ∀ x, P x → InSpan A vs x

/-- A subset `P ⊆ A` has exact `K`-dimension `n`. -/
def HasExactDim {K : BaseField} (A : GradedAlg K) (P : A.Carrier → Prop) (n : Nat) : Prop :=
  HasDimAtLeast A P n ∧ HasDimAtMost A P n

/-- Image predicate of a graded algebra homomorphism. -/
def InImg {K : BaseField} {A B : GradedAlg K} (φ : GradedAlgHom A B) (y : B.Carrier) : Prop :=
  ∃ x : A.Carrier, φ.toFun x = y

/-- Fadell-Rabinowitz cohomological index `ind_α(φ) = d`:
`φ(α^k) ≠ 0` for all `k < d`, and `φ(α^d) = 0`.
(Gives `0` for the empty space `H*(∅) = 0`, `1` for a point, `n` for `ℂP^{n-1}`.) -/
def HasFRIndex {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (α : A.Carrier) (d : Nat) : Prop :=
  (∀ k, k < d → φ.toFun (algPow A α k) ≠ B.zero) ∧
  φ.toFun (algPow A α d) = B.zero

/-- Givental-style image-dimension index `ind̃(φ) = dim_K im(φ)`. -/
def HasGiventalIndex {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (d : Nat) : Prop :=
  HasExactDim B (InImg φ) d

/-- `A` is singly generated as a `K`-algebra by powers of `α` (modeling `H*(BS¹; K) = K[u]`). -/
def IsSinglyGenerated {K : BaseField} (A : GradedAlg K) (α : A.Carrier) : Prop :=
  ∀ x : A.Carrier, ∃ n : Nat, InSpan A (powerList A α n) x

/-- Existence of a nonzero `k`-fold cup product of positive-degree homogeneous classes in `B`. -/
def HasNonzeroPosProd {K : BaseField} (B : GradedAlg K) (k : Nat) : Prop :=
  ∃ xs : List (Nat × B.Carrier),
    xs.length = k ∧
    (∀ p ∈ xs, p.1 > 0 ∧ B.Homog p.1 p.2) ∧
    xs.foldl (fun acc p => B.mul acc p.2) B.one ≠ B.zero

/-- Cup-length `CL(B) = c`: there is a nonzero `c`-fold cup product of positive-degree
classes, and every `(c + 1)`-fold product of positive-degree classes vanishes. -/
def HasCupLength {K : BaseField} (B : GradedAlg K) (c : Nat) : Prop :=
  HasNonzeroPosProd B c ∧ ¬ HasNonzeroPosProd B (c + 1)

/-- Betti sum `BS(B) = dim_K B` (total cohomology dimension). -/
def HasBettiSum {K : BaseField} (B : GradedAlg K) (b : Nat) : Prop :=
  HasExactDim B (fun _ => True) b

/-- Relative cup-product annihilation for a cover `X = U ∪ V` with restriction maps
`r_U : H*(X) → H*(U)` and `r_V : H*(X) → H*(V)`. -/
def RelativeCupAnnihilation {K : BaseField} {B BU BV : GradedAlg K}
    (rU : GradedAlgHom B BU) (rV : GradedAlgHom B BV) : Prop :=
  ∀ x y : B.Carrier, rU.toFun x = BU.zero → rV.toFun y = BV.zero → B.mul x y = B.zero

/-- The finite field `GF(2)` on `Bool`. -/
def gf2 : BaseField where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  decEq := inferInstance
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero := by decide
  mul_inv_cancel a ha := by cases a with | false => exact absurd rfl ha | true => rfl

/-- `GF(2)` concentrated in degree `0`, modeling `H*(D²; GF(2))` or `H*(pt; GF(2))`. -/
def gf2Deg0Alg : GradedAlg gf2 where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  smul := and
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  zero_smul a := by cases a <;> rfl
  one_smul a := by cases a <;> rfl
  smul_zero c := by cases c <;> rfl
  mul_smul a b x := by cases a <;> cases b <;> cases x <;> rfl
  add_smul a b x := by cases a <;> cases b <;> cases x <;> rfl
  smul_add c x y := by cases c <;> cases x <;> cases y <;> rfl
  Homog n x := (n = 0) ∨ (x = false)
  homog_zero _ := Or.inr rfl
  homog_one := Or.inl rfl
  homog_add n x y hx hy := by
    cases hx with
    | inl hn => exact Or.inl hn
    | inr hx0 =>
      cases hy with
      | inl hn => exact Or.inl hn
      | inr hy0 => rw [hx0, hy0]; exact Or.inr rfl
  homog_smul n c x hx := by
    cases hx with
    | inl hn => exact Or.inl hn
    | inr hx0 => rw [hx0]; cases c <;> exact Or.inr rfl
  homog_mul m n x y hx hy := by
    cases hx with
    | inl hm =>
      cases hy with
      | inl hn => rw [hm, hn]; exact Or.inl rfl
      | inr hy0 => rw [hy0]; cases x <;> exact Or.inr rfl
    | inr hx0 => rw [hx0]; exact Or.inr rfl
  proj n x := if n = 0 then x else false
  proj_zero n := by split <;> rfl
  proj_add n x y := by split <;> rfl
  proj_smul n c x := by
    split
    · rfl
    · cases c <;> rfl
  proj_homog_eq n x hx := by
    cases hx with
    | inl hn => simp [hn]
    | inr hx0 => rw [hx0]; split <;> rfl
  proj_homog_ne m n x hx hne := by
    cases hx with
    | inl hm =>
      have hn0 : n ≠ 0 := fun h => hne (hm.trans h.symm)
      simp [hn0]
    | inr hx0 => rw [hx0]; split <;> rfl

/-- Dual numbers `GF(2)[x]/(x²)` with `deg(x) = d` (`d > 0`), modeling `H*(S^d; GF(2))`
(for `d = 1`, `H*(S¹)`; for `d = 2`, `H*(ℂP¹)`). -/
def gf2DualAlg (d : Nat) (hd : d > 0) : GradedAlg gf2 where
  Carrier := Bool × Bool
  zero := (false, false)
  one := (true, false)
  add x y := (xor x.1 y.1, xor x.2 y.2)
  neg := id
  mul x y := (and x.1 y.1, xor (and x.1 y.2) (and x.2 y.1))
  smul c x := (and c x.1, and c x.2)
  add_assoc x y z := by
    cases x; cases y; cases z; simp
  add_comm x y := by
    cases x; cases y; simp [Bool.xor_comm]
  zero_add x := by cases x; simp
  add_neg x := by cases x; simp
  mul_assoc x y z := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
  one_mul x := by rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  mul_one x := by rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  zero_mul x := by rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  mul_zero x := by rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  zero_smul x := by rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  one_smul x := by rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  smul_zero c := by cases c <;> rfl
  mul_smul a b x := by
    rcases x with ⟨x1, x2⟩; cases a <;> cases b <;> cases x1 <;> cases x2 <;> rfl
  add_smul a b x := by
    rcases x with ⟨x1, x2⟩; cases a <;> cases b <;> cases x1 <;> cases x2 <;> rfl
  smul_add c x y := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    cases c <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  Homog n x := (n = 0 ∧ x.2 = false) ∨ (n = d ∧ x.1 = false) ∨ (x = (false, false))
  homog_zero _ := Or.inr (Or.inr rfl)
  homog_one := Or.inl ⟨rfl, rfl⟩
  homog_add n x y hx hy := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · rcases hy with ⟨_, rfl⟩ | ⟨h0d, _⟩ | h0
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd h0d (Nat.ne_of_lt hd)
      · cases h0; exact Or.inl ⟨rfl, rfl⟩
    · rcases hy with ⟨hd0, _⟩ | ⟨_, rfl⟩ | h0
      · exact absurd hd0 (Nat.ne_of_gt hd)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases h0; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases h0
      rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases h0; exact Or.inr (Or.inr rfl)
  homog_smul n c x hx := by
    rcases x with ⟨x1, x2⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · cases c <;> exact Or.inl ⟨rfl, rfl⟩
    · cases c <;> exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases h0; cases c <;> exact Or.inr (Or.inr rfl)
  homog_mul m n x y hx hy := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
      · cases x1 <;> cases y1 <;> exact Or.inl ⟨rfl, rfl⟩
      · cases x1 <;> cases y2 <;> exact Or.inr (Or.inl ⟨Nat.zero_add _, rfl⟩)
      · cases h0; cases x1 <;> exact Or.inr (Or.inr rfl)
    · rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
      · cases x2 <;> cases y1 <;> exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases x2 <;> cases y2 <;> exact Or.inr (Or.inr rfl)
      · cases h0; cases x2 <;> exact Or.inr (Or.inr rfl)
    · cases h0; cases y1 <;> cases y2 <;> exact Or.inr (Or.inr rfl)
  proj n x :=
    if n = 0 then (x.1, false)
    else if n = d then (false, x.2)
    else (false, false)
  proj_zero n := by
    split
    · rfl
    · split <;> rfl
  proj_add n x y := by
    split
    · rfl
    · split <;> rfl
  proj_smul n c x := by
    split
    · cases c <;> rfl
    · split
      · cases c <;> rfl
      · cases c <;> rfl
  proj_homog_eq n x hx := by
    rcases x with ⟨x1, x2⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · simp
    · have hn0 : n ≠ 0 := Nat.ne_of_gt hd
      simp [hn0]
    · cases h0
      split
      · rfl
      · split <;> rfl
  proj_homog_ne m n x hx hne := by
    rcases x with ⟨x1, x2⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · have hn0 : n ≠ 0 := fun h => hne h.symm
      simp [hn0]
    · split
      · rfl
      · rw [if_neg (fun h => hne h.symm)]
    · cases h0
      split
      · rfl
      · split <;> rfl

/-- Truncated 2-generator algebra `GF(2)[u, v]/(u², uv, v²)` with `deg(u) = deg(v) = 2`,
modeling the low-degree cohomology of `B(S¹ × S¹)`. -/
def gf2TwoGenAlg : GradedAlg gf2 where
  Carrier := Bool × Bool × Bool
  zero := (false, false, false)
  one := (true, false, false)
  add x y := (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)
  neg := id
  mul x y :=
    (and x.1 y.1,
     xor (and x.1 y.2.1) (and x.2.1 y.1),
     xor (and x.1 y.2.2) (and x.2.2 y.1))
  smul c x := (and c x.1, and c x.2.1, and c x.2.2)
  add_assoc x y z := by
    rcases x with ⟨a1, a2, a3⟩; rcases y with ⟨b1, b2, b3⟩; rcases z with ⟨c1, c2, c3⟩
    simp
  add_comm x y := by
    rcases x with ⟨a1, a2, a3⟩; rcases y with ⟨b1, b2, b3⟩
    simp [Bool.xor_comm]
  zero_add x := by rcases x with ⟨a1, a2, a3⟩; simp
  add_neg x := by rcases x with ⟨a1, a2, a3⟩; simp
  mul_assoc x y z := by
    rcases x with ⟨a1, a2, a3⟩; rcases y with ⟨b1, b2, b3⟩; rcases z with ⟨c1, c2, c3⟩
    cases a1 <;> cases a2 <;> cases a3 <;>
    cases b1 <;> cases b2 <;> cases b3 <;>
    cases c1 <;> cases c2 <;> cases c3 <;> rfl
  one_mul x := by
    rcases x with ⟨a1, a2, a3⟩; cases a1 <;> cases a2 <;> cases a3 <;> rfl
  mul_one x := by
    rcases x with ⟨a1, a2, a3⟩; cases a1 <;> cases a2 <;> cases a3 <;> rfl
  zero_mul x := by
    rcases x with ⟨a1, a2, a3⟩; cases a1 <;> cases a2 <;> cases a3 <;> rfl
  mul_zero x := by
    rcases x with ⟨a1, a2, a3⟩; cases a1 <;> cases a2 <;> cases a3 <;> rfl
  zero_smul x := by
    rcases x with ⟨a1, a2, a3⟩; cases a1 <;> cases a2 <;> cases a3 <;> rfl
  one_smul x := by
    rcases x with ⟨a1, a2, a3⟩; cases a1 <;> cases a2 <;> cases a3 <;> rfl
  smul_zero c := by cases c <;> rfl
  mul_smul a b x := by
    rcases x with ⟨x1, x2, x3⟩
    cases a <;> cases b <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
  add_smul a b x := by
    rcases x with ⟨x1, x2, x3⟩
    cases a <;> cases b <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
  smul_add c x y := by
    rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
    cases c <;> cases x1 <;> cases x2 <;> cases x3 <;>
    cases y1 <;> cases y2 <;> cases y3 <;> rfl
  Homog n x :=
    (n = 0 ∧ x.2.1 = false ∧ x.2.2 = false) ∨
    (n = 2 ∧ x.1 = false) ∨
    (x = (false, false, false))
  homog_zero _ := Or.inr (Or.inr rfl)
  homog_one := Or.inl ⟨rfl, rfl, rfl⟩
  homog_add n x y hx hy := by
    rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · rcases hy with ⟨_, rfl, rfl⟩ | ⟨h02, _⟩ | h0
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · cases h02
      · cases h0; exact Or.inl ⟨rfl, rfl, rfl⟩
    · rcases hy with ⟨h20, _⟩ | ⟨_, rfl⟩ | h0
      · cases h20
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases h0; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases h0
      rcases hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases h0; exact Or.inr (Or.inr rfl)
  homog_smul n c x hx := by
    rcases x with ⟨x1, x2, x3⟩
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · cases c <;> exact Or.inl ⟨rfl, rfl, rfl⟩
    · cases c <;> exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases h0; cases c <;> exact Or.inr (Or.inr rfl)
  homog_mul m n x y hx hy := by
    rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · rcases hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
      · cases x1 <;> cases y1 <;> exact Or.inl ⟨rfl, rfl, rfl⟩
      · cases x1 <;> cases y2 <;> cases y3 <;> exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases h0; cases x1 <;> exact Or.inr (Or.inr rfl)
    · rcases hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
      · cases x2 <;> cases x3 <;> cases y1 <;> exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases x2 <;> cases x3 <;> cases y2 <;> cases y3 <;> exact Or.inr (Or.inr rfl)
      · cases h0; cases x2 <;> cases x3 <;> exact Or.inr (Or.inr rfl)
    · cases h0; cases y1 <;> cases y2 <;> cases y3 <;> exact Or.inr (Or.inr rfl)
  proj n x :=
    if n = 0 then (x.1, false, false)
    else if n = 2 then (false, x.2.1, x.2.2)
    else (false, false, false)
  proj_zero n := by
    split
    · rfl
    · split <;> rfl
  proj_add n x y := by
    split
    · rfl
    · split <;> rfl
  proj_smul n c x := by
    split
    · cases c <;> rfl
    · split
      · cases c <;> rfl
      · cases c <;> rfl
  proj_homog_eq n x hx := by
    rcases x with ⟨x1, x2, x3⟩
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · simp
    · simp
    · cases h0
      split
      · rfl
      · split <;> rfl
  proj_homog_ne m n x hx hne := by
    rcases x with ⟨x1, x2, x3⟩
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · have hn0 : n ≠ 0 := fun h => hne h.symm
      simp [hn0]
    · split
      · rfl
      · rw [if_neg (fun h => hne h.symm)]
    · cases h0
      split
      · rfl
      · split <;> rfl

/-- Projection homomorphism `GF(2)[u, v]/(u², uv, v²) → GF(2)[v]/(v²)` killing `u`
and preserving `v`. -/
def projTwoToOne : GradedAlgHom gf2TwoGenAlg (gf2DualAlg 2 (by decide)) where
  toFun x := (x.1, x.2.2)
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl
  map_homog n x hx := by
    rcases x with ⟨x1, x2, x3⟩
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | h0
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases h0; exact Or.inr (Or.inr rfl)

/-- Cohomology restriction `H*(D²; GF(2)) → H*(S¹; GF(2))` induced by the inclusion
`S¹ ↪ D²`. -/
def inclDiskToCircle : GradedAlgHom gf2Deg0Alg (gf2DualAlg 1 (by decide)) where
  toFun c := (c, false)
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul a b := by cases a <;> cases b <;> rfl
  map_smul c a := by cases c <;> cases a <;> rfl
  map_homog n x hx := by
    cases hx with
    | inl hn => exact Or.inl ⟨hn, rfl⟩
    | inr hx0 => rw [hx0]; exact Or.inr (Or.inr rfl)

/--
Main theorem answering MathOverflow 321179:
1. **Index inequalities & singly-generated equality**: For any graded `K`-algebra
   homomorphism `φ : A → B` and positive-degree homogeneous class `α ∈ A_degα`:
   - `ind_α(φ) ≤ ind̃(φ) ≤ BS(B)` and `ind_α(φ) ≤ CL(B) + 1`;
   - if `A` is singly generated by `α` (the `H*(BS¹; K) = K[u]` case), then
     `ind_α(φ) = ind̃(φ)` with exact equality.
2. **Monotonicity under equivariant factorizations**: If `φ_X = ψ ∘ φ_Y` (modeling an
   equivariant inclusion `X ↪ Y` over `BG`), then both `ind_α(φ_X) ≤ ind_α(φ_Y)` and
   `ind̃(φ_X) ≤ ind̃(φ_Y)`.
3. **Subadditivity & critical-set jump**: Under relative cup-product annihilation for a
   cover `X = U ∪ V`, `ind_α(X) ≤ ind_α(U) + ind_α(V)`; hence if `ind_α(X) > ind_α(U) + 1`,
   then `ind_α(V) ≥ 2`.
4. **Non-degenerate separation witness (`ind_α < ind̃`)**: For `projTwoToOne` on
   `GF(2)[u, v]/(u², uv, v²)`, `ind_u = 1` while `ind̃ = 2` (`1 < 2`).
5. **Non-degenerate counterexample to monotonicity of `CL` and `BS` (Question 4)**:
   For the inclusion `S¹ ↪ D²` (`inclDiskToCircle : H*(D²) → H*(S¹)`),
   `ind̃(inclDiskToCircle) = 1`, while `CL(S¹) = 1 > 0 = CL(D²)` and
   `BS(S¹) = 2 > 1 = BS(D²)`.
-/
theorem main :
    (∀ {K : BaseField} {A B : GradedAlg K} (φ : GradedAlgHom A B)
       (α : A.Carrier) (degα dFR dGiv c b : Nat),
       degα > 0 → A.Homog degα α →
       HasFRIndex φ α dFR →
       (HasGiventalIndex φ dGiv → dFR ≤ dGiv) ∧
       (HasGiventalIndex φ dGiv → HasBettiSum B b → dGiv ≤ b) ∧
       (HasCupLength B c → dFR ≤ c + 1) ∧
       (IsSinglyGenerated A α → HasGiventalIndex φ dFR)) ∧
    (∀ {K : BaseField} {A BX BY : GradedAlg K}
       (φY : GradedAlgHom A BY) (ψ : GradedAlgHom BY BX)
       (α : A.Carrier) (dX dY gX gY : Nat),
       (HasFRIndex (ψ.comp φY) α dX → HasFRIndex φY α dY → dX ≤ dY) ∧
       (HasGiventalIndex (ψ.comp φY) gX → HasGiventalIndex φY gY → gX ≤ gY)) ∧
    (∀ {K : BaseField} {A B BU BV : GradedAlg K}
       (φ : GradedAlgHom A B) (rU : GradedAlgHom B BU) (rV : GradedAlgHom B BV)
       (α : A.Carrier) (dX dU dV : Nat),
       RelativeCupAnnihilation rU rV →
       HasFRIndex φ α dX →
       HasFRIndex (rU.comp φ) α dU →
       HasFRIndex (rV.comp φ) α dV →
       dX ≤ dU + dV ∧ (dX > dU + 1 → dV ≥ 2)) ∧
    (HasFRIndex projTwoToOne (false, true, false) 1 ∧
     HasGiventalIndex projTwoToOne 2) ∧
    (HasGiventalIndex inclDiskToCircle 1 ∧
     HasCupLength (gf2DualAlg 1 (by decide)) 1 ∧
     HasCupLength gf2Deg0Alg 0 ∧
     HasBettiSum (gf2DualAlg 1 (by decide)) 2 ∧
     HasBettiSum gf2Deg0Alg 1) := by
  sorry

end OMA.S_mo_321179
