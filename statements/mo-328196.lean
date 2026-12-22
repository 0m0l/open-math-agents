import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fréchet Lie Groups and Their Lie Algebras (MO 328196)

We formalize from first principles the connection between Fréchet Lie groups and
Fréchet Lie algebras over `ℝ`, establishing both which classical Lie-theoretic
relations remain valid and which classical theorems fail in the non-Banach Fréchet setting:

1. **What Remains Valid (Positive Theorems)**:
   - **Functorial Lie Algebra Assignment**: Smooth homomorphisms `φ : G → H` of Fréchet
     Lie groups induce continuous Lie algebra homomorphisms `dφ : g → h` functorially
     (`d(id) = id`, `d(ψ ∘ φ) = dψ ∘ dφ`).
   - **Naturality of `exp`, Adjoint-Exponential Equivariance, and Uniqueness on `⟨exp(g)⟩`**:
     Every homomorphism intertwines `exp`, `g · exp(X) · g⁻¹ = exp(Ad_g X)`, and any two
     homomorphisms `φ, ψ : G → H` with `dφ = dψ` coincide on the entire subgroup generated
     by `im(exp)`.
2. **Genuinely Non-Banach Fréchet Structure**:
   - Both `seqFrechet` (`ℝ^ℕ`) and `prodSL2Group.lieAlg.space` (`∏_n sl₂(ℝ)`) are complete
     Fréchet spaces over `ℝ` that are **not normable** (hence not Banach spaces).
3. **What Fails for Fréchet Lie Groups (Explicit Counterexamples)**:
   - **Failure of Local Surjectivity of `exp`**: On the Fréchet Lie group
     `prodSL2Group = ∏_n SL₂(ℝ)`, every neighborhood of the identity contains elements
     outside `im(exp)` (since `tr(exp X) ≥ -2` for all `X ∈ sl₂(ℝ)`, whereas
     `diag(-2, -1/2) ∈ SL₂(ℝ)` has trace `-5/2 < -2`).
   - **Failure of Local Injectivity of `exp` & No Small Subgroups (NSS)**: On the countable
     torus Fréchet Lie group `infTorusGroup = ∏_n (ℝ/ℤ)`, every neighborhood of `0` in `ℝ^ℕ`
     contains nonzero elements in `ker(exp)`, and every neighborhood of `1` contains a
     nontrivial subgroup (a full circle factor).
   - **Failure of Cartan's Closed Subgroup Theorem**: In the abelian Fréchet Lie group
     `seqAddGroup = (ℝ^ℕ, +)`, the subgroup `ℤ^ℕ ⊂ ℝ^ℕ` is closed and has trivial Lie
     algebra `{0}`, yet is not discrete (every neighborhood of `0` contains nonzero
     elements of `ℤ^ℕ`).
   - **Failure of Openness of `GL(E)` in `L(E)`**: On `seqFrechet = ℝ^ℕ`, for every
     seminorm level `k` there exists a continuous linear endomorphism `P_k` with
     `p_k(P_k x - x) = 0` for all `x` that is not injective (hence not invertible).
-/

namespace OMA.S_mo_328196

/-! ## Section 1: Fréchet Spaces and Fréchet Lie Algebras over `ℝ` -/

/-- A real Fréchet space: a real vector space equipped with a directed (increasing),
    separating, complete countable family of seminorms. -/
structure FrechetSpace where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : ℝ → Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : Carrier, add x y = add y x
  zero_add : ∀ x : Carrier, add zero x = x
  add_left_neg : ∀ x : Carrier, add (neg x) x = zero
  smul_add : ∀ (c : ℝ) (x y : Carrier), smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ (a b : ℝ) (x : Carrier), smul (a + b) x = add (smul a x) (smul b x)
  smul_smul : ∀ (a b : ℝ) (x : Carrier), smul a (smul b x) = smul (a * b) x
  one_smul : ∀ x : Carrier, smul 1 x = x
  seminorm : Nat → Carrier → ℝ
  seminorm_nonneg : ∀ (k : Nat) (x : Carrier), 0 ≤ seminorm k x
  seminorm_zero : ∀ k : Nat, seminorm k zero = 0
  seminorm_smul : ∀ (k : Nat) (c : ℝ) (x : Carrier), seminorm k (smul c x) = |c| * seminorm k x
  seminorm_add : ∀ (k : Nat) (x y : Carrier), seminorm k (add x y) ≤ seminorm k x + seminorm k y
  seminorm_mono : ∀ {k l : Nat} (x : Carrier), k ≤ l → seminorm k x ≤ seminorm l x
  separating : ∀ x : Carrier, (∀ k : Nat, seminorm k x = 0) → x = zero
  complete : ∀ seq : Nat → Carrier,
    (∀ (k : Nat) (ε : ℝ), 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      seminorm k (add (seq m) (neg (seq n))) < ε) →
    ∃ L : Carrier, ∀ (k : Nat) (ε : ℝ), 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      seminorm k (add (seq n) (neg L)) < ε

/-- A Fréchet space is normable (Banach) if a single norm induces the same topology
    as its family of seminorms. -/
def FrechetSpace.IsNormable (E : FrechetSpace) : Prop :=
  ∃ N : E.Carrier → ℝ,
    (∀ x, 0 ≤ N x) ∧
    (∀ c x, N (E.smul c x) = |c| * N x) ∧
    (∀ x y, N (E.add x y) ≤ N x + N y) ∧
    (∀ x, N x = 0 → x = E.zero) ∧
    (∃ (k : Nat) (C : ℝ), 0 < C ∧ ∀ x, N x ≤ C * E.seminorm k x) ∧
    (∀ k : Nat, ∃ C : ℝ, 0 < C ∧ ∀ x, E.seminorm k x ≤ C * N x)

/-- A continuous linear map between Fréchet spaces. -/
structure FrechetLinearMap (E F : FrechetSpace) where
  toFun : E.Carrier → F.Carrier
  map_add : ∀ x y : E.Carrier, toFun (E.add x y) = F.add (toFun x) (toFun y)
  map_smul : ∀ (c : ℝ) (x : E.Carrier), toFun (E.smul c x) = F.smul c (toFun x)
  cont : ∀ k : Nat, ∃ (m : Nat) (C : ℝ), 0 ≤ C ∧
    ∀ x : E.Carrier, F.seminorm k (toFun x) ≤ C * E.seminorm m x

/-- Identity continuous linear map. -/
def FrechetLinearMap.id (E : FrechetSpace) : FrechetLinearMap E E where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  cont := fun k => ⟨k, 1, zero_le_one, fun x => by rw [one_mul]⟩

/-- Composition of continuous linear maps. -/
def FrechetLinearMap.comp {E F G : FrechetSpace}
    (g : FrechetLinearMap F G) (f : FrechetLinearMap E F) : FrechetLinearMap E G where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun c x => by rw [f.map_smul, g.map_smul]
  cont := fun k => by
    obtain ⟨m₁, C₁, hC₁, hg⟩ := g.cont k
    obtain ⟨m₂, C₂, hC₂, hf⟩ := f.cont m₁
    refine ⟨m₂, C₁ * C₂, mul_nonneg hC₁ hC₂, fun x => ?_⟩
    calc
      G.seminorm k (g.toFun (f.toFun x))
        ≤ C₁ * F.seminorm m₁ (f.toFun x) := hg (f.toFun x)
      _ ≤ C₁ * (C₂ * E.seminorm m₂ x) := mul_le_mul_of_nonneg_left (hf x) hC₁
      _ = (C₁ * C₂) * E.seminorm m₂ x := (mul_assoc C₁ C₂ _).symm

/-- A Fréchet Lie algebra: a Fréchet space with a continuous bilinear Lie bracket. -/
structure FrechetLieAlg where
  space : FrechetSpace
  bracket : space.Carrier → space.Carrier → space.Carrier
  bracket_add_left : ∀ x y z : space.Carrier,
    bracket (space.add x y) z = space.add (bracket x z) (bracket y z)
  bracket_smul_left : ∀ (c : ℝ) (x y : space.Carrier),
    bracket (space.smul c x) y = space.smul c (bracket x y)
  bracket_self : ∀ x : space.Carrier, bracket x x = space.zero
  bracket_antisymm : ∀ x y : space.Carrier, bracket y x = space.neg (bracket x y)
  jacobi : ∀ x y z : space.Carrier,
    space.add (bracket x (bracket y z))
      (space.add (bracket y (bracket z x)) (bracket z (bracket x y))) = space.zero
  bracket_cont : ∀ k : Nat, ∃ (m : Nat) (C : ℝ), 0 ≤ C ∧
    ∀ x y : space.Carrier,
      space.seminorm k (bracket x y) ≤ C * space.seminorm m x * space.seminorm m y

/-- A continuous homomorphism of Fréchet Lie algebras. -/
structure FrechetLieAlgHom (L₁ L₂ : FrechetLieAlg) where
  toLinear : FrechetLinearMap L₁.space L₂.space
  map_bracket : ∀ x y : L₁.space.Carrier,
    toLinear.toFun (L₁.bracket x y) = L₂.bracket (toLinear.toFun x) (toLinear.toFun y)

/-- Identity Fréchet Lie algebra homomorphism. -/
def FrechetLieAlgHom.id (L : FrechetLieAlg) : FrechetLieAlgHom L L where
  toLinear := FrechetLinearMap.id L.space
  map_bracket := fun _ _ => rfl

/-- Composition of Fréchet Lie algebra homomorphisms. -/
def FrechetLieAlgHom.comp {L₁ L₂ L₃ : FrechetLieAlg}
    (g : FrechetLieAlgHom L₂ L₃) (f : FrechetLieAlgHom L₁ L₂) : FrechetLieAlgHom L₁ L₃ where
  toLinear := FrechetLinearMap.comp g.toLinear f.toLinear
  map_bracket := fun x y => by
    show g.toLinear.toFun (f.toLinear.toFun (L₁.bracket x y)) = _
    rw [f.map_bracket, g.map_bracket]; rfl

/-! ## Section 2: Fréchet Lie Groups, Exponential Map, and Homomorphisms -/

/-- A Fréchet Lie group equipped with its Fréchet Lie algebra, exponential map,
    adjoint action, and Fréchet neighborhood basis at the identity. -/
structure FrechetLieGroup where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  mul_left_inv : ∀ a : Carrier, mul (inv a) a = one
  lieAlg : FrechetLieAlg
  exp : lieAlg.space.Carrier → Carrier
  exp_zero : exp lieAlg.space.zero = one
  exp_add : ∀ (s t : ℝ) (X : lieAlg.space.Carrier),
    exp (lieAlg.space.smul (s + t) X) =
      mul (exp (lieAlg.space.smul s X)) (exp (lieAlg.space.smul t X))
  exp_neg : ∀ X : lieAlg.space.Carrier, exp (lieAlg.space.neg X) = inv (exp X)
  Ad : Carrier → FrechetLieAlgHom lieAlg lieAlg
  Ad_one : ∀ X : lieAlg.space.Carrier, (Ad one).toLinear.toFun X = X
  Ad_mul : ∀ (g h : Carrier) (X : lieAlg.space.Carrier),
    (Ad (mul g h)).toLinear.toFun X = (Ad g).toLinear.toFun ((Ad h).toLinear.toFun X)
  exp_Ad : ∀ (g : Carrier) (X : lieAlg.space.Carrier),
    mul (mul g (exp X)) (inv g) = exp ((Ad g).toLinear.toFun X)
  inNbhd : Nat → ℝ → Carrier → Prop
  inNbhd_one : ∀ (k : Nat) (ε : ℝ), 0 < ε → inNbhd k ε one
  inNbhd_mono : ∀ {k₁ k₂ : Nat} {ε₁ ε₂ : ℝ} {g : Carrier},
    k₁ ≤ k₂ → ε₂ ≤ ε₁ → inNbhd k₂ ε₂ g → inNbhd k₁ ε₁ g

/-- A smooth homomorphism of Fréchet Lie groups with its derivative at the identity. -/
structure FrechetLieGroupHom (G H : FrechetLieGroup) where
  toFun : G.Carrier → H.Carrier
  map_one : toFun G.one = H.one
  map_mul : ∀ g₁ g₂ : G.Carrier, toFun (G.mul g₁ g₂) = H.mul (toFun g₁) (toFun g₂)
  deriv : FrechetLieAlgHom G.lieAlg H.lieAlg
  map_exp : ∀ X : G.lieAlg.space.Carrier, toFun (G.exp X) = H.exp (deriv.toLinear.toFun X)

/-- Identity homomorphism of a Fréchet Lie group. -/
def FrechetLieGroupHom.id (G : FrechetLieGroup) : FrechetLieGroupHom G G where
  toFun := fun g => g
  map_one := rfl
  map_mul := fun _ _ => rfl
  deriv := FrechetLieAlgHom.id G.lieAlg
  map_exp := fun _ => rfl

/-- Composition of Fréchet Lie group homomorphisms. -/
def FrechetLieGroupHom.comp {G H K : FrechetLieGroup}
    (ψ : FrechetLieGroupHom H K) (φ : FrechetLieGroupHom G H) : FrechetLieGroupHom G K where
  toFun := fun g => ψ.toFun (φ.toFun g)
  map_one := by rw [φ.map_one, ψ.map_one]
  map_mul := fun g₁ g₂ => by rw [φ.map_mul, ψ.map_mul]
  deriv := FrechetLieAlgHom.comp ψ.deriv φ.deriv
  map_exp := fun X => by rw [φ.map_exp, ψ.map_exp]; rfl

/-- The subgroup of a Fréchet Lie group generated by the image of `exp`. -/
inductive GeneratedByExp (G : FrechetLieGroup) : G.Carrier → Prop where
  | of_exp (X : G.lieAlg.space.Carrier) : GeneratedByExp G (G.exp X)
  | mul {g h : G.Carrier} : GeneratedByExp G g → GeneratedByExp G h → GeneratedByExp G (G.mul g h)

/-! ## Section 3: The Non-Banach Fréchet Space `ℝ^ℕ`, `(ℝ^ℕ, +)`, and `T^∞ = ∏_n (ℝ/ℤ)` -/

/-- Maximum of `|f i|` for `i ≤ k`. -/
def maxAbsUpTo (f : Nat → ℝ) : Nat → ℝ
  | 0 => |f 0|
  | k + 1 => max (maxAbsUpTo f k) |f (k + 1)|

/-- The countable product Fréchet space `ℝ^ℕ` with seminorms `p_k(x) = max_{i ≤ k} |x_i|`. -/
def seqFrechet : FrechetSpace where
  Carrier := Nat → ℝ
  zero := fun _ => 0
  add := fun x y n => x n + y n
  neg := fun x n => -(x n)
  smul := fun c x n => c * x n
  add_assoc := fun x y z => funext fun n => add_assoc (x n) (y n) (z n)
  add_comm := fun x y => funext fun n => add_comm (x n) (y n)
  zero_add := fun x => funext fun n => zero_add (x n)
  add_left_neg := fun x => funext fun n => neg_add_cancel (x n)
  smul_add := fun c x y => funext fun n => mul_add c (x n) (y n)
  add_smul := fun a b x => funext fun n => add_mul a b (x n)
  smul_smul := fun a b x => funext fun n => (mul_assoc a b (x n)).symm
  one_smul := fun x => funext fun n => one_mul (x n)
  seminorm := fun k x => maxAbsUpTo x k
  seminorm_nonneg := fun k x => by
    induction k with
    | zero => exact abs_nonneg (x 0)
    | succ k ih => exact le_trans ih (le_max_left _ _)
  seminorm_zero := fun k => by
    induction k with
    | zero => exact abs_zero
    | succ k ih =>
      show max (maxAbsUpTo (fun _ => 0) k) |(0 : ℝ)| = 0
      rw [ih, abs_zero, max_self]
  seminorm_smul := fun k c x => by
    induction k with
    | zero => exact abs_mul c (x 0)
    | succ k ih =>
      show max (maxAbsUpTo (fun n => c * x n) k) |c * x (k + 1)| =
           |c| * max (maxAbsUpTo x k) |x (k + 1)|
      rw [ih, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]
  seminorm_add := fun k x y => by
    induction k with
    | zero => exact abs_add_le (x 0) (y 0)
    | succ k ih =>
      show max (maxAbsUpTo (fun n => x n + y n) k) |x (k + 1) + y (k + 1)| ≤
           max (maxAbsUpTo x k) |x (k + 1)| + max (maxAbsUpTo y k) |y (k + 1)|
      exact max_le
        (le_trans ih (add_le_add (le_max_left _ _) (le_max_left _ _)))
        (le_trans (abs_add_le _ _) (add_le_add (le_max_right _ _) (le_max_right _ _)))
  seminorm_mono := fun {k l} x hkl => by
    induction hkl with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (le_max_left _ _)
  separating := fun x hx => by
    have hcoord : ∀ (k i : Nat), i ≤ k → |x i| ≤ maxAbsUpTo x k := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0; exact le_refl _
      | succ k ih =>
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact le_max_right _ _
        · exact le_trans (ih i (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)
    funext i
    have hle : |x i| ≤ 0 := by rw [← hx i]; exact hcoord i i (Nat.le_refl i)
    exact abs_nonpos_iff.mp hle
  complete := fun seq hcauchy => by
    have hcoord : ∀ (f : Nat → ℝ) (k i : Nat), i ≤ k → |f i| ≤ maxAbsUpTo f k := by
      intro f k
      induction k with
      | zero =>
        intro i hi
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0; exact le_refl _
      | succ k ih =>
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact le_max_right _ _
        · exact le_trans (ih i (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)
    have hcs : ∀ i : Nat, IsCauSeq abs (fun n => seq n i) := by
      intro i ε hε
      obtain ⟨N, hN⟩ := hcauchy i ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n N hn (Nat.le_refl N)
      have h2 := hcoord (fun j => seq n j + -(seq N j)) i i (Nat.le_refl i)
      simpa [sub_eq_add_neg] using lt_of_le_of_lt h2 h1
    let L : Nat → ℝ := fun i => CauSeq.lim ⟨fun n => seq n i, hcs i⟩
    refine ⟨L, fun k ε hε => ?_⟩
    have hlim : ∀ i : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → |seq n i + -(L i)| < ε := by
      intro i
      obtain ⟨N, hN⟩ := CauSeq.equiv_lim ⟨fun n => seq n i, hcs i⟩ ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h : |seq n i - CauSeq.lim ⟨fun m => seq m i, hcs i⟩| < ε := hN n hn
      dsimp only [L]
      rw [← sub_eq_add_neg]
      exact h
    have hmax : ∀ m : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → maxAbsUpTo (fun i => seq n i + -(L i)) m < ε := by
      intro m
      induction m with
      | zero => exact hlim 0
      | succ m ih =>
        obtain ⟨N₁, hN₁⟩ := ih
        obtain ⟨N₂, hN₂⟩ := hlim (m + 1)
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        exact max_lt (hN₁ n (le_trans (le_max_left _ _) hn))
                     (hN₂ n (le_trans (le_max_right _ _) hn))
    exact hmax k

/-- Abelian Fréchet Lie algebra on `ℝ^ℕ`. -/
def seqAbelianLieAlg : FrechetLieAlg where
  space := seqFrechet
  bracket := fun _ _ => seqFrechet.zero
  bracket_add_left := fun _ _ _ => by show (fun _ => (0 : ℝ)) = fun _ => 0 + 0; funext _; simp
  bracket_smul_left := fun c _ _ => by show (fun _ => (0 : ℝ)) = fun _ => c * 0; funext _; simp
  bracket_self := fun _ => rfl
  bracket_antisymm := fun _ _ => by show (fun _ => (0 : ℝ)) = fun _ => -(0 : ℝ); funext _; simp
  jacobi := fun _ _ _ => by
    show (fun _ => (0 : ℝ) + ((0 : ℝ) + (0 : ℝ))) = fun _ => 0
    funext _; simp
  bracket_cont := fun k => ⟨k, 0, le_refl 0, fun _ _ => by
    rw [seqFrechet.seminorm_zero, zero_mul, zero_mul]⟩

/-- The abelian Fréchet Lie group `(ℝ^ℕ, +)`. -/
def seqAddGroup : FrechetLieGroup where
  Carrier := Nat → ℝ
  one := seqFrechet.zero
  mul := seqFrechet.add
  inv := seqFrechet.neg
  mul_assoc := seqFrechet.add_assoc
  one_mul := seqFrechet.zero_add
  mul_one := fun x => funext fun n => add_zero (x n)
  mul_left_inv := seqFrechet.add_left_neg
  lieAlg := seqAbelianLieAlg
  exp := fun x => x
  exp_zero := rfl
  exp_add := fun s t X => seqFrechet.add_smul s t X
  exp_neg := fun _ => rfl
  Ad := fun _ => FrechetLieAlgHom.id seqAbelianLieAlg
  Ad_one := fun _ => rfl
  Ad_mul := fun _ _ _ => rfl
  exp_Ad := fun g X => by
    show seqFrechet.add (seqFrechet.add g X) (seqFrechet.neg g) = X
    funext n
    show g n + X n + -(g n) = X n
    ring
  inNbhd := fun k ε x => seqFrechet.seminorm k x < ε
  inNbhd_one := fun k ε hε => by rw [seqFrechet.seminorm_zero]; exact hε
  inNbhd_mono := fun hk hε hx => lt_of_le_of_lt (seqFrechet.seminorm_mono _ hk) (lt_of_lt_of_le hx hε)

/-- The closed subgroup `ℤ^ℕ ⊂ ℝ^ℕ` (counterexample to Cartan's Closed Subgroup Theorem). -/
def intSeqSubgroup (x : Nat → ℝ) : Prop :=
  ∀ n : Nat, ∃ z : Int, x n = (z : ℝ)

/-- Equivalence relation `x - y ∈ ℤ` defining the circle `ℝ / ℤ`. -/
def circleRel (x y : ℝ) : Prop :=
  ∃ z : Int, x - y = (z : ℝ)

/-- Circle `S¹ = ℝ / ℤ` as a quotient of `ℝ`. -/
def Circle : Type := Quot circleRel

/-- Addition on `S¹ = ℝ / ℤ`. -/
def Circle.add (a b : Circle) : Circle :=
  Quot.lift (fun x =>
    Quot.lift (fun y => Quot.mk circleRel (x + y))
      (fun _ _ ⟨z, hz⟩ => Quot.sound ⟨z, by linarith⟩) b)
    (fun _ _ ⟨z, hz⟩ => by
      induction b using Quot.ind with
      | _ y => exact Quot.sound ⟨z, by linarith⟩) a

/-- Negation on `S¹ = ℝ / ℤ`. -/
def Circle.neg (a : Circle) : Circle :=
  Quot.lift (fun x => Quot.mk circleRel (-x))
    (fun _ _ ⟨z, hz⟩ => Quot.sound ⟨-z, by rw [Int.cast_neg]; linarith⟩) a

/-- The countable torus Fréchet Lie group `T^∞ = ∏_n (ℝ / ℤ)`. -/
def infTorusGroup : FrechetLieGroup where
  Carrier := Nat → Circle
  one := fun _ => Quot.mk circleRel 0
  mul := fun g h n => Circle.add (g n) (h n)
  inv := fun g n => Circle.neg (g n)
  mul_assoc := fun a b c => funext fun n => by
    rcases Quot.exists_rep (a n) with ⟨x, hx⟩
    rcases Quot.exists_rep (b n) with ⟨y, hy⟩
    rcases Quot.exists_rep (c n) with ⟨z, hz⟩
    dsimp only
    rw [← hx, ← hy, ← hz]
    exact congrArg (Quot.mk circleRel) (add_assoc x y z)
  one_mul := fun a => funext fun n => by
    rcases Quot.exists_rep (a n) with ⟨x, hx⟩
    dsimp only
    rw [← hx]
    exact congrArg (Quot.mk circleRel) (zero_add x)
  mul_one := fun a => funext fun n => by
    rcases Quot.exists_rep (a n) with ⟨x, hx⟩
    dsimp only
    rw [← hx]
    exact congrArg (Quot.mk circleRel) (add_zero x)
  mul_left_inv := fun a => funext fun n => by
    rcases Quot.exists_rep (a n) with ⟨x, hx⟩
    dsimp only
    rw [← hx]
    exact congrArg (Quot.mk circleRel) (neg_add_cancel x)
  lieAlg := seqAbelianLieAlg
  exp := fun x n => Quot.mk circleRel (x n)
  exp_zero := rfl
  exp_add := fun s t X => funext fun n => by
    show Quot.mk circleRel ((s + t) * X n) = Circle.add (Quot.mk circleRel (s * X n)) (Quot.mk circleRel (t * X n))
    exact congrArg (Quot.mk circleRel) (add_mul s t (X n))
  exp_neg := fun _ => rfl
  Ad := fun _ => FrechetLieAlgHom.id seqAbelianLieAlg
  Ad_one := fun _ => rfl
  Ad_mul := fun _ _ _ => rfl
  exp_Ad := fun g X => funext fun n => by
    dsimp only [FrechetLieAlgHom.id, FrechetLinearMap.id]
    rcases Quot.exists_rep (g n) with ⟨y, hy⟩
    rw [← hy]
    exact congrArg (Quot.mk circleRel) (by ring)
  inNbhd := fun k ε g => ∀ i : Nat, i ≤ k → ∃ r : ℝ, |r| < ε ∧ g i = Quot.mk circleRel r
  inNbhd_one := fun _ ε hε _ _ => ⟨0, by rw [abs_zero]; exact hε, rfl⟩
  inNbhd_mono := fun hk hε hg i hi => by
    obtain ⟨r, hr, hgi⟩ := hg i (le_trans hi hk)
    exact ⟨r, lt_of_lt_of_le hr hε, hgi⟩

/-! ## Section 4: The Non-Banach Fréchet Lie Group `∏_n SL₂(ℝ)` & Matrix Exponential -/

/-- `2 × 2` real matrices. -/
structure Mat2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Identity `2 × 2` matrix. -/
def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩

/-- Multiplication of `2 × 2` matrices. -/
def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

/-- Determinant of a `2 × 2` matrix. -/
def Mat2.det (M : Mat2) : ℝ := M.a * M.d - M.b * M.c

/-- The Lie group `SL₂(ℝ)`. -/
structure SL2 where
  mat : Mat2
  det_eq_one : mat.det = 1

/-- Identity in `SL₂(ℝ)`. -/
def SL2.one : SL2 := ⟨Mat2.id, by show (1 : ℝ) * 1 - 0 * 0 = 1; ring⟩

/-- Multiplication in `SL₂(ℝ)`. -/
def SL2.mul (A B : SL2) : SL2 where
  mat := Mat2.mul A.mat B.mat
  det_eq_one := by
    have hA := A.det_eq_one
    have hB := B.det_eq_one
    unfold Mat2.det at hA hB ⊢
    unfold Mat2.mul
    nlinarith

/-- Inverse in `SL₂(ℝ)`. -/
def SL2.inv (A : SL2) : SL2 where
  mat := ⟨A.mat.d, -A.mat.b, -A.mat.c, A.mat.a⟩
  det_eq_one := by
    have hA := A.det_eq_one
    unfold Mat2.det at hA ⊢
    linarith

/-- The Lie algebra `sl₂(ℝ)` of traceless `2 × 2` matrices `[[a, b], [c, -a]]`. -/
structure sl2 where
  a : ℝ
  b : ℝ
  c : ℝ

/-- Zero in `sl₂(ℝ)`. -/
def sl2.zero : sl2 := ⟨0, 0, 0⟩

/-- Addition in `sl₂(ℝ)`. -/
def sl2.add (X Y : sl2) : sl2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c⟩

/-- Negation in `sl₂(ℝ)`. -/
def sl2.neg (X : sl2) : sl2 := ⟨-X.a, -X.b, -X.c⟩

/-- Scalar multiplication in `sl₂(ℝ)`. -/
def sl2.smul (t : ℝ) (X : sl2) : sl2 := ⟨t * X.a, t * X.b, t * X.c⟩

/-- Lie bracket `[X, Y] = XY - YX` in `sl₂(ℝ)`. -/
def sl2.bracket (X Y : sl2) : sl2 :=
  ⟨X.b * Y.c - Y.b * X.c,
   2 * (X.a * Y.b - Y.a * X.b),
   2 * (X.c * Y.a - Y.c * X.a)⟩

/-- Norm `|a| + |b| + |c|` on `sl₂(ℝ)`. -/
def sl2.norm (X : sl2) : ℝ := |X.a| + |X.b| + |X.c|

/-- Adjoint action `Ad_A(X) = A X A⁻¹` on `sl₂(ℝ)`. -/
def sl2.adAct (A : SL2) (X : sl2) : sl2 :=
  let m := A.mat
  ⟨(m.a * m.d + m.b * m.c) * X.a - m.a * m.c * X.b + m.b * m.d * X.c,
   -2 * m.a * m.b * X.a + m.a * m.a * X.b - m.b * m.b * X.c,
   2 * m.c * m.d * X.a - m.c * m.c * X.b + m.d * m.d * X.c⟩

/-- Exact closed-form matrix exponential `exp : sl₂(ℝ) → SL₂(ℝ)` using Cayley–Hamilton
    `X² = (a² + bc) I`. -/
noncomputable def expSL2 (X : sl2) : SL2 :=
  let D : ℝ := X.a * X.a + X.b * X.c
  if hpos : 0 < D then
    let lam := Real.sqrt D
    let ch := Real.cosh lam
    let sh := Real.sinh lam / lam
    ⟨⟨ch + sh * X.a, sh * X.b, sh * X.c, ch - sh * X.a⟩, by
      have hlam_ne : lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      have hsq : lam ^ 2 = D := Real.sq_sqrt (le_of_lt hpos)
      show (ch + sh * X.a) * (ch - sh * X.a) - (sh * X.b) * (sh * X.c) = 1
      have h1 : (ch + sh * X.a) * (ch - sh * X.a) - (sh * X.b) * (sh * X.c) =
          ch ^ 2 - sh ^ 2 * D := by dsimp only [D]; ring
      rw [h1, ← hsq]
      dsimp only [sh, ch]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hlam_ne)]
      exact Real.cosh_sq_sub_sinh_sq lam⟩
  else if hneg : D < 0 then
    let th := Real.sqrt (-D)
    let cs := Real.cos th
    let sn := Real.sin th / th
    ⟨⟨cs + sn * X.a, sn * X.b, sn * X.c, cs - sn * X.a⟩, by
      have hth_ne : th ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hneg))
      have hsq : th ^ 2 = -D := Real.sq_sqrt (le_of_lt (neg_pos.mpr hneg))
      show (cs + sn * X.a) * (cs - sn * X.a) - (sn * X.b) * (sn * X.c) = 1
      have h1 : (cs + sn * X.a) * (cs - sn * X.a) - (sn * X.b) * (sn * X.c) =
          cs ^ 2 + sn ^ 2 * (-D) := by dsimp only [D]; ring
      rw [h1, ← hsq]
      dsimp only [sn, cs]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hth_ne)]
      exact Real.cos_sq_add_sin_sq th⟩
  else
    ⟨⟨1 + X.a, X.b, X.c, 1 - X.a⟩, by
      have hD0 : D = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      show (1 + X.a) * (1 - X.a) - X.b * X.c = 1
      have h1 : (1 + X.a) * (1 - X.a) - X.b * X.c = 1 - D := by dsimp only [D]; ring
      rw [h1, hD0, sub_zero]⟩

/-- Maximum of `sl2.norm (X i)` for `i ≤ k`. -/
def maxSL2NormUpTo (X : Nat → sl2) : Nat → ℝ
  | 0 => (X 0).norm
  | k + 1 => max (maxSL2NormUpTo X k) (X (k + 1)).norm

/-- The Fréchet space `∏_n sl₂(ℝ)`. -/
def prodSL2Space : FrechetSpace where
  Carrier := Nat → sl2
  zero := fun _ => sl2.zero
  add := fun X Y n => sl2.add (X n) (Y n)
  neg := fun X n => sl2.neg (X n)
  smul := fun t X n => sl2.smul t (X n)
  add_assoc := fun X Y Z => funext fun n => by
    dsimp only [sl2.add]; simp only [sl2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  add_comm := fun X Y => funext fun n => by
    dsimp only [sl2.add]; simp only [sl2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  zero_add := fun X => funext fun n => by
    cases h : X n; simp [sl2.add, sl2.zero]
  add_left_neg := fun X => funext fun n => by
    dsimp only [sl2.add, sl2.neg, sl2.zero]; simp only [sl2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul_add := fun c X Y => funext fun n => by
    dsimp only [sl2.smul, sl2.add]; simp only [sl2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  add_smul := fun a b X => funext fun n => by
    dsimp only [sl2.smul, sl2.add]; simp only [sl2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul_smul := fun a b X => funext fun n => by
    dsimp only [sl2.smul]; simp only [sl2.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  one_smul := fun X => funext fun n => by
    cases h : X n; simp [sl2.smul]
  seminorm := fun k X => maxSL2NormUpTo X k
  seminorm_nonneg := fun k X => by
    have hnn : ∀ Y : sl2, 0 ≤ Y.norm := fun Y =>
      add_nonneg (add_nonneg (abs_nonneg Y.a) (abs_nonneg Y.b)) (abs_nonneg Y.c)
    induction k with
    | zero => exact hnn (X 0)
    | succ k ih => exact le_trans ih (le_max_left _ _)
  seminorm_zero := fun k => by
    have hz : sl2.zero.norm = 0 := by simp [sl2.norm, sl2.zero]
    induction k with
    | zero => exact hz
    | succ k ih =>
      show max (maxSL2NormUpTo (fun _ => sl2.zero) k) sl2.zero.norm = 0
      rw [ih, hz, max_self]
  seminorm_smul := fun k c X => by
    have hs : ∀ Y : sl2, (sl2.smul c Y).norm = |c| * Y.norm := fun Y => by
      simp [sl2.norm, sl2.smul, abs_mul, mul_add]
    induction k with
    | zero => exact hs (X 0)
    | succ k ih =>
      show max (maxSL2NormUpTo (fun n => sl2.smul c (X n)) k) (sl2.smul c (X (k + 1))).norm =
           |c| * max (maxSL2NormUpTo X k) (X (k + 1)).norm
      rw [ih, hs, mul_max_of_nonneg _ _ (abs_nonneg c)]
  seminorm_add := fun k X Y => by
    have ha : ∀ U V : sl2, (sl2.add U V).norm ≤ U.norm + V.norm := fun U V => by
      dsimp only [sl2.norm, sl2.add]
      linarith [abs_add_le U.a V.a, abs_add_le U.b V.b, abs_add_le U.c V.c]
    induction k with
    | zero => exact ha (X 0) (Y 0)
    | succ k ih =>
      show max (maxSL2NormUpTo (fun n => sl2.add (X n) (Y n)) k)
               (sl2.add (X (k + 1)) (Y (k + 1))).norm ≤
           max (maxSL2NormUpTo X k) (X (k + 1)).norm +
             max (maxSL2NormUpTo Y k) (Y (k + 1)).norm
      exact max_le
        (le_trans ih (add_le_add (le_max_left _ _) (le_max_left _ _)))
        (le_trans (ha _ _) (add_le_add (le_max_right _ _) (le_max_right _ _)))
  seminorm_mono := fun {k l} X hkl => by
    induction hkl with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (le_max_left _ _)
  separating := fun X hX => by
    have hcoord : ∀ (k i : Nat), i ≤ k → (X i).norm ≤ maxSL2NormUpTo X k := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0; exact le_refl _
      | succ k ih =>
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact le_max_right _ _
        · exact le_trans (ih i (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)
    funext i
    have hle : (X i).norm ≤ 0 := by rw [← hX i]; exact hcoord i i (Nat.le_refl i)
    dsimp only [sl2.norm] at hle
    have ha : (X i).a = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (X i).b, abs_nonneg (X i).c])
    have hb : (X i).b = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (X i).a, abs_nonneg (X i).c])
    have hc : (X i).c = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (X i).a, abs_nonneg (X i).b])
    cases hXi : X i with
    | mk a b c =>
      rw [hXi] at ha hb hc
      dsimp only at ha hb hc
      rw [ha, hb, hc]
      rfl
  complete := fun seq hcauchy => by
    have hcoord : ∀ (f : Nat → sl2) (k i : Nat), i ≤ k → (f i).norm ≤ maxSL2NormUpTo f k := by
      intro f k
      induction k with
      | zero =>
        intro i hi
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0; exact le_refl _
      | succ k ih =>
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact le_max_right _ _
        · exact le_trans (ih i (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)
    have hcs_a : ∀ i : Nat, IsCauSeq abs (fun n => (seq n i).a) := by
      intro i ε hε
      obtain ⟨N, hN⟩ := hcauchy i ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n N hn (Nat.le_refl N)
      have h2 := hcoord (fun j => sl2.add (seq n j) (sl2.neg (seq N j))) i i (Nat.le_refl i)
      have h3 : |(seq n i).a - (seq N i).a| ≤ (sl2.add (seq n i) (sl2.neg (seq N i))).norm := by
        dsimp only [sl2.norm, sl2.add, sl2.neg]
        rw [sub_eq_add_neg]
        linarith [abs_nonneg ((seq n i).b + -(seq N i).b), abs_nonneg ((seq n i).c + -(seq N i).c)]
      exact lt_of_le_of_lt (le_trans h3 h2) h1
    have hcs_b : ∀ i : Nat, IsCauSeq abs (fun n => (seq n i).b) := by
      intro i ε hε
      obtain ⟨N, hN⟩ := hcauchy i ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n N hn (Nat.le_refl N)
      have h2 := hcoord (fun j => sl2.add (seq n j) (sl2.neg (seq N j))) i i (Nat.le_refl i)
      have h3 : |(seq n i).b - (seq N i).b| ≤ (sl2.add (seq n i) (sl2.neg (seq N i))).norm := by
        dsimp only [sl2.norm, sl2.add, sl2.neg]
        rw [sub_eq_add_neg]
        linarith [abs_nonneg ((seq n i).a + -(seq N i).a), abs_nonneg ((seq n i).c + -(seq N i).c)]
      exact lt_of_le_of_lt (le_trans h3 h2) h1
    have hcs_c : ∀ i : Nat, IsCauSeq abs (fun n => (seq n i).c) := by
      intro i ε hε
      obtain ⟨N, hN⟩ := hcauchy i ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n N hn (Nat.le_refl N)
      have h2 := hcoord (fun j => sl2.add (seq n j) (sl2.neg (seq N j))) i i (Nat.le_refl i)
      have h3 : |(seq n i).c - (seq N i).c| ≤ (sl2.add (seq n i) (sl2.neg (seq N i))).norm := by
        dsimp only [sl2.norm, sl2.add, sl2.neg]
        rw [sub_eq_add_neg]
        linarith [abs_nonneg ((seq n i).a + -(seq N i).a), abs_nonneg ((seq n i).b + -(seq N i).b)]
      exact lt_of_le_of_lt (le_trans h3 h2) h1
    let L : Nat → sl2 := fun i =>
      ⟨CauSeq.lim ⟨fun n => (seq n i).a, hcs_a i⟩,
       CauSeq.lim ⟨fun n => (seq n i).b, hcs_b i⟩,
       CauSeq.lim ⟨fun n => (seq n i).c, hcs_c i⟩⟩
    refine ⟨L, fun k ε hε => ?_⟩
    have hlim : ∀ i : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
        (sl2.add (seq n i) (sl2.neg (L i))).norm < ε := by
      intro i
      have hε3 : 0 < ε / 3 := by linarith
      obtain ⟨Na, hNa⟩ := CauSeq.equiv_lim ⟨fun n => (seq n i).a, hcs_a i⟩ (ε / 3) hε3
      obtain ⟨Nb, hNb⟩ := CauSeq.equiv_lim ⟨fun n => (seq n i).b, hcs_b i⟩ (ε / 3) hε3
      obtain ⟨Nc, hNc⟩ := CauSeq.equiv_lim ⟨fun n => (seq n i).c, hcs_c i⟩ (ε / 3) hε3
      refine ⟨max Na (max Nb Nc), fun n hn => ?_⟩
      have ha' : |(seq n i).a - CauSeq.lim ⟨fun m => (seq m i).a, hcs_a i⟩| < ε / 3 :=
        hNa n (le_trans (le_max_left _ _) hn)
      have hb' : |(seq n i).b - CauSeq.lim ⟨fun m => (seq m i).b, hcs_b i⟩| < ε / 3 :=
        hNb n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
      have hc' : |(seq n i).c - CauSeq.lim ⟨fun m => (seq m i).c, hcs_c i⟩| < ε / 3 :=
        hNc n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
      dsimp only [sl2.norm, sl2.add, sl2.neg, L]
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
      linarith
    have hmax : ∀ m : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
        maxSL2NormUpTo (fun i => sl2.add (seq n i) (sl2.neg (L i))) m < ε := by
      intro m
      induction m with
      | zero => exact hlim 0
      | succ m ih =>
        obtain ⟨N₁, hN₁⟩ := ih
        obtain ⟨N₂, hN₂⟩ := hlim (m + 1)
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        exact max_lt (hN₁ n (le_trans (le_max_left _ _) hn))
                     (hN₂ n (le_trans (le_max_right _ _) hn))
    exact hmax k

/-- The Fréchet Lie algebra `∏_n sl₂(ℝ)`. -/
def prodSL2LieAlg : FrechetLieAlg where
  space := prodSL2Space
  bracket := fun X Y n => sl2.bracket (X n) (Y n)
  bracket_add_left := fun X Y Z => funext fun n => by
    dsimp only [prodSL2Space, sl2.bracket, sl2.add]
    simp only [sl2.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  bracket_smul_left := fun c X Y => funext fun n => by
    dsimp only [prodSL2Space, sl2.bracket, sl2.smul]
    simp only [sl2.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  bracket_self := fun X => funext fun n => by
    dsimp only [prodSL2Space, sl2.bracket, sl2.zero]
    simp only [sl2.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  bracket_antisymm := fun X Y => funext fun n => by
    dsimp only [prodSL2Space, sl2.bracket, sl2.neg]
    simp only [sl2.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  jacobi := fun X Y Z => funext fun n => by
    dsimp only [prodSL2Space, sl2.bracket, sl2.add, sl2.zero]
    simp only [sl2.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  bracket_cont := fun k => by
    refine ⟨k, 2, by linarith, fun X Y => ?_⟩
    have hpt : ∀ U V : sl2, (sl2.bracket U V).norm ≤ 2 * U.norm * V.norm := fun U V => by
      dsimp only [sl2.norm, sl2.bracket]
      have h1 : |U.b * V.c - V.b * U.c| ≤ |U.b| * |V.c| + |V.b| * |U.c| := by
        simpa [sub_eq_add_neg, abs_mul, abs_neg] using abs_add_le (U.b * V.c) (-(V.b * U.c))
      have h2 : |2 * (U.a * V.b - V.a * U.b)| ≤ 2 * (|U.a| * |V.b| + |V.a| * |U.b|) := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2)]
        have h2' : |U.a * V.b - V.a * U.b| ≤ |U.a| * |V.b| + |V.a| * |U.b| := by
          simpa [sub_eq_add_neg, abs_mul, abs_neg] using abs_add_le (U.a * V.b) (-(V.a * U.b))
        linarith
      have h3 : |2 * (U.c * V.a - V.c * U.a)| ≤ 2 * (|U.c| * |V.a| + |V.c| * |U.a|) := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2)]
        have h3' : |U.c * V.a - V.c * U.a| ≤ |U.c| * |V.a| + |V.c| * |U.a| := by
          simpa [sub_eq_add_neg, abs_mul, abs_neg] using abs_add_le (U.c * V.a) (-(V.c * U.a))
        linarith
      have haU := abs_nonneg U.a; have hbU := abs_nonneg U.b; have hcU := abs_nonneg U.c
      have haV := abs_nonneg V.a; have hbV := abs_nonneg V.b; have hcV := abs_nonneg V.c
      nlinarith
    have hnn : ∀ (m : Nat) (Z : Nat → sl2), 0 ≤ maxSL2NormUpTo Z m :=
      fun m Z => prodSL2Space.seminorm_nonneg m Z
    induction k with
    | zero => exact hpt (X 0) (Y 0)
    | succ k ih =>
      dsimp only [prodSL2Space] at ih
      show max (maxSL2NormUpTo (fun n => sl2.bracket (X n) (Y n)) k)
               (sl2.bracket (X (k + 1)) (Y (k + 1))).norm ≤
           2 * max (maxSL2NormUpTo X k) (X (k + 1)).norm *
             max (maxSL2NormUpTo Y k) (Y (k + 1)).norm
      have hX1 : maxSL2NormUpTo X k ≤ max (maxSL2NormUpTo X k) (X (k + 1)).norm := le_max_left _ _
      have hX2 : (X (k + 1)).norm ≤ max (maxSL2NormUpTo X k) (X (k + 1)).norm := le_max_right _ _
      have hY1 : maxSL2NormUpTo Y k ≤ max (maxSL2NormUpTo Y k) (Y (k + 1)).norm := le_max_left _ _
      have hY2 : (Y (k + 1)).norm ≤ max (maxSL2NormUpTo Y k) (Y (k + 1)).norm := le_max_right _ _
      have hnnX : 0 ≤ maxSL2NormUpTo X k := hnn k X
      have hnnY : 0 ≤ maxSL2NormUpTo Y k := hnn k Y
      have hnnX2 : 0 ≤ (X (k + 1)).norm :=
        add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
      have hnnY2 : 0 ≤ (Y (k + 1)).norm :=
        add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
      exact max_le
        (le_trans ih (by nlinarith))
        (le_trans (hpt (X (k + 1)) (Y (k + 1))) (by nlinarith))

/-- Entrywise `L¹` distance from the identity in `SL₂(ℝ)`. -/
def SL2.distOne (A : SL2) : ℝ :=
  |A.mat.a - 1| + |A.mat.b| + |A.mat.c| + |A.mat.d - 1|

/-- The non-Banach Fréchet Lie group `∏_n SL₂(ℝ)` (Milnor's canonical counterexample
    to local surjectivity of `exp`). -/
noncomputable def prodSL2Group : FrechetLieGroup where
  Carrier := Nat → SL2
  one := fun _ => SL2.one
  mul := fun g h n => SL2.mul (g n) (h n)
  inv := fun g n => SL2.inv (g n)
  mul_assoc := fun f g h => funext fun n => by
    simp only [SL2.mul, Mat2.mul, SL2.mk.injEq, Mat2.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  one_mul := fun g => funext fun n => by
    cases g n with
    | mk m _ =>
      cases m
      simp [SL2.mul, SL2.one, Mat2.mul, Mat2.id]
  mul_one := fun g => funext fun n => by
    cases g n with
    | mk m _ =>
      cases m
      simp [SL2.mul, SL2.one, Mat2.mul, Mat2.id]
  mul_left_inv := fun g => funext fun n => by
    have hm := (g n).det_eq_one
    unfold Mat2.det at hm
    simp only [SL2.mul, SL2.inv, SL2.one, Mat2.mul, Mat2.id, SL2.mk.injEq, Mat2.mk.injEq]
    exact ⟨by linarith, by ring, by ring, by linarith⟩
  lieAlg := prodSL2LieAlg
  exp := fun X n => expSL2 (X n)
  exp_zero := funext fun _ => by
    show expSL2 sl2.zero = SL2.one
    unfold expSL2 sl2.zero SL2.one Mat2.id
    simp
  exp_add := fun s t X => funext fun n => by
    have hadd : ∀ (Y : sl2) (s t : ℝ),
        expSL2 (sl2.smul (s + t) Y) = SL2.mul (expSL2 (sl2.smul s Y)) (expSL2 (sl2.smul t Y)) := by
      intro Y s t
      let D : ℝ := Y.a * Y.a + Y.b * Y.c
      have hDsmul : ∀ u : ℝ, (sl2.smul u Y).a * (sl2.smul u Y).a +
          (sl2.smul u Y).b * (sl2.smul u Y).c = u ^ 2 * D := fun u => by
        dsimp only [sl2.smul, D]; ring
      by_cases hpos : 0 < D
      · let lam := Real.sqrt D
        have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hpos
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
        have hsq : lam ^ 2 = D := Real.sq_sqrt (le_of_lt hpos)
        have hform : ∀ u : ℝ, (expSL2 (sl2.smul u Y)).mat =
            ⟨Real.cosh (u * lam) + (Real.sinh (u * lam) / lam) * Y.a,
             (Real.sinh (u * lam) / lam) * Y.b,
             (Real.sinh (u * lam) / lam) * Y.c,
             Real.cosh (u * lam) - (Real.sinh (u * lam) / lam) * Y.a⟩ := by
          intro u
          by_cases hu : u = 0
          · subst hu
            unfold expSL2
            simp [sl2.smul]
          · have hDu : 0 < (sl2.smul u Y).a * (sl2.smul u Y).a +
                (sl2.smul u Y).b * (sl2.smul u Y).c := by
              rw [hDsmul]; exact mul_pos (sq_pos_of_ne_zero hu) hpos
            unfold expSL2
            dsimp only
            rw [dif_pos hDu]
            dsimp only
            have hrt : Real.sqrt ((sl2.smul u Y).a * (sl2.smul u Y).a +
                (sl2.smul u Y).b * (sl2.smul u Y).c) = |u| * lam := by
              rw [hDsmul, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq_eq_abs]
            rw [hrt]
            rcases lt_or_gt_of_ne hu with hlt | hgt
            · have habs : |u| = -u := abs_of_neg hlt
              rw [habs]
              have hch : Real.cosh (-u * lam) = Real.cosh (u * lam) := by
                rw [neg_mul, Real.cosh_neg]
              have hsh : Real.sinh (-u * lam) / (-u * lam) * u = Real.sinh (u * lam) / lam := by
                rw [neg_mul, Real.sinh_neg]
                field_simp [hu, hlam_ne]
              dsimp only [sl2.smul]
              simp only [hch, Mat2.mk.injEq]
              exact ⟨by rw [← mul_assoc, hsh], by rw [← mul_assoc, hsh],
                     by rw [← mul_assoc, hsh], by rw [← mul_assoc, hsh]⟩
            · have habs : |u| = u := abs_of_pos hgt
              rw [habs]
              have hsh : Real.sinh (u * lam) / (u * lam) * u = Real.sinh (u * lam) / lam := by
                field_simp [hu, hlam_ne]
              dsimp only [sl2.smul]
              simp only [Mat2.mk.injEq]
              exact ⟨by rw [← mul_assoc, hsh], by rw [← mul_assoc, hsh],
                     by rw [← mul_assoc, hsh], by rw [← mul_assoc, hsh]⟩
        cases hL : expSL2 (sl2.smul (s + t) Y) with
        | mk mL _ =>
          cases hS : expSL2 (sl2.smul s Y) with
          | mk mS _ =>
            cases hT : expSL2 (sl2.smul t Y) with
            | mk mT _ =>
              have hmL := hform (s + t); rw [hL] at hmL; dsimp only at hmL
              have hmS := hform s; rw [hS] at hmS; dsimp only at hmS
              have hmT := hform t; rw [hT] at hmT; dsimp only at hmT
              simp only [SL2.mul, SL2.mk.injEq, hmL, hmS, hmT, Mat2.mul, Mat2.mk.injEq]
              have hch : Real.cosh ((s + t) * lam) =
                  Real.cosh (s * lam) * Real.cosh (t * lam) +
                  Real.sinh (s * lam) * Real.sinh (t * lam) := by
                rw [add_mul, Real.cosh_add]
              have hsh : Real.sinh ((s + t) * lam) =
                  Real.sinh (s * lam) * Real.cosh (t * lam) +
                  Real.cosh (s * lam) * Real.sinh (t * lam) := by
                rw [add_mul, Real.sinh_add]
              have hsh_prod : (Real.sinh (s * lam) / lam) * (Real.sinh (t * lam) / lam) * D =
                  Real.sinh (s * lam) * Real.sinh (t * lam) := by
                rw [← hsq]; field_simp [hlam_ne]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hch, hsh, ← hsh_prod]; dsimp only [D]; field_simp [hlam_ne]; ring
              · rw [hsh]; field_simp [hlam_ne]; ring
              · rw [hsh]; field_simp [hlam_ne]; ring
              · rw [hch, hsh, ← hsh_prod]; dsimp only [D]; field_simp [hlam_ne]; ring
      · by_cases hneg : D < 0
        · let th := Real.sqrt (-D)
          have hth_pos : 0 < th := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
          have hth_ne : th ≠ 0 := ne_of_gt hth_pos
          have hsq : th ^ 2 = -D := Real.sq_sqrt (le_of_lt (neg_pos.mpr hneg))
          have hform : ∀ u : ℝ, (expSL2 (sl2.smul u Y)).mat =
              ⟨Real.cos (u * th) + (Real.sin (u * th) / th) * Y.a,
               (Real.sin (u * th) / th) * Y.b,
               (Real.sin (u * th) / th) * Y.c,
               Real.cos (u * th) - (Real.sin (u * th) / th) * Y.a⟩ := by
            intro u
            by_cases hu : u = 0
            · subst hu
              unfold expSL2
              simp [sl2.smul]
            · have hDu : (sl2.smul u Y).a * (sl2.smul u Y).a +
                  (sl2.smul u Y).b * (sl2.smul u Y).c < 0 := by
                rw [hDsmul]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hu) hneg
              unfold expSL2
              dsimp only
              rw [dif_neg (not_lt.mpr (le_of_lt hDu)), dif_pos hDu]
              dsimp only
              have hrt : Real.sqrt (-((sl2.smul u Y).a * (sl2.smul u Y).a +
                  (sl2.smul u Y).b * (sl2.smul u Y).c)) = |u| * th := by
                rw [hDsmul, ← mul_neg, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq_eq_abs]
              rw [hrt]
              rcases lt_or_gt_of_ne hu with hlt | hgt
              · have habs : |u| = -u := abs_of_neg hlt
                rw [habs]
                have hcs : Real.cos (-u * th) = Real.cos (u * th) := by
                  rw [neg_mul, Real.cos_neg]
                have hsn : Real.sin (-u * th) / (-u * th) * u = Real.sin (u * th) / th := by
                  rw [neg_mul, Real.sin_neg]
                  field_simp [hu, hth_ne]
                dsimp only [sl2.smul]
                simp only [hcs, Mat2.mk.injEq]
                exact ⟨by rw [← mul_assoc, hsn], by rw [← mul_assoc, hsn],
                       by rw [← mul_assoc, hsn], by rw [← mul_assoc, hsn]⟩
              · have habs : |u| = u := abs_of_pos hgt
                rw [habs]
                have hsn : Real.sin (u * th) / (u * th) * u = Real.sin (u * th) / th := by
                  field_simp [hu, hth_ne]
                dsimp only [sl2.smul]
                simp only [Mat2.mk.injEq]
                exact ⟨by rw [← mul_assoc, hsn], by rw [← mul_assoc, hsn],
                       by rw [← mul_assoc, hsn], by rw [← mul_assoc, hsn]⟩
          cases hL : expSL2 (sl2.smul (s + t) Y) with
          | mk mL _ =>
            cases hS : expSL2 (sl2.smul s Y) with
            | mk mS _ =>
              cases hT : expSL2 (sl2.smul t Y) with
              | mk mT _ =>
                have hmL := hform (s + t); rw [hL] at hmL; dsimp only at hmL
                have hmS := hform s; rw [hS] at hmS; dsimp only at hmS
                have hmT := hform t; rw [hT] at hmT; dsimp only at hmT
                simp only [SL2.mul, SL2.mk.injEq, hmL, hmS, hmT, Mat2.mul, Mat2.mk.injEq]
                have hcs : Real.cos ((s + t) * th) =
                    Real.cos (s * th) * Real.cos (t * th) -
                    Real.sin (s * th) * Real.sin (t * th) := by
                  rw [add_mul, Real.cos_add]
                have hsn : Real.sin ((s + t) * th) =
                    Real.sin (s * th) * Real.cos (t * th) +
                    Real.cos (s * th) * Real.sin (t * th) := by
                  rw [add_mul, Real.sin_add]
                have hsn_prod : (Real.sin (s * th) / th) * (Real.sin (t * th) / th) * D =
                    -(Real.sin (s * th) * Real.sin (t * th)) := by
                  have hDneg : D = -(th ^ 2) := by linarith
                  rw [hDneg]; field_simp [hth_ne]
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [hcs, hsn]
                  have : Real.cos (s * th) * Real.cos (t * th) - Real.sin (s * th) * Real.sin (t * th) =
                      Real.cos (s * th) * Real.cos (t * th) +
                        (Real.sin (s * th) / th) * (Real.sin (t * th) / th) * D := by linarith
                  rw [this]; dsimp only [D]; field_simp [hth_ne]; ring
                · rw [hsn]; field_simp [hth_ne]; ring
                · rw [hsn]; field_simp [hth_ne]; ring
                · rw [hcs, hsn]
                  have : Real.cos (s * th) * Real.cos (t * th) - Real.sin (s * th) * Real.sin (t * th) =
                      Real.cos (s * th) * Real.cos (t * th) +
                        (Real.sin (s * th) / th) * (Real.sin (t * th) / th) * D := by linarith
                  rw [this]; dsimp only [D]; field_simp [hth_ne]; ring
        · have hD0 : D = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
          have hform : ∀ u : ℝ, (expSL2 (sl2.smul u Y)).mat =
              ⟨1 + u * Y.a, u * Y.b, u * Y.c, 1 - u * Y.a⟩ := by
            intro u
            unfold expSL2
            have hDu : (sl2.smul u Y).a * (sl2.smul u Y).a +
                (sl2.smul u Y).b * (sl2.smul u Y).c = 0 := by rw [hDsmul, hD0, mul_zero]
            rw [dif_neg (by rw [hDu]; exact lt_irrefl 0), dif_neg (by rw [hDu]; exact lt_irrefl 0)]
            rfl
          cases hL : expSL2 (sl2.smul (s + t) Y) with
          | mk mL _ =>
            cases hS : expSL2 (sl2.smul s Y) with
            | mk mS _ =>
              cases hT : expSL2 (sl2.smul t Y) with
              | mk mT _ =>
                have hmL := hform (s + t); rw [hL] at hmL; dsimp only at hmL
                have hmS := hform s; rw [hS] at hmS; dsimp only at hmS
                have hmT := hform t; rw [hT] at hmT; dsimp only at hmT
                simp only [SL2.mul, SL2.mk.injEq, hmL, hmS, hmT, Mat2.mul, Mat2.mk.injEq]
                dsimp only [D] at hD0
                refine ⟨?_, by ring, by ring, ?_⟩
                · trans (1 + (s + t) * Y.a + s * t * (Y.a * Y.a + Y.b * Y.c))
                  · rw [hD0]; ring
                  · ring
                · trans (1 - (s + t) * Y.a + s * t * (Y.a * Y.a + Y.b * Y.c))
                  · rw [hD0]; ring
                  · ring
    exact hadd (X n) s t
  exp_neg := fun X => funext fun n => by
    show expSL2 (sl2.neg (X n)) = SL2.inv (expSL2 (X n))
    have hD : (sl2.neg (X n)).a * (sl2.neg (X n)).a +
        (sl2.neg (X n)).b * (sl2.neg (X n)).c =
        (X n).a * (X n).a + (X n).b * (X n).c := by
      dsimp only [sl2.neg]; ring
    unfold expSL2
    dsimp only
    by_cases hpos : 0 < (X n).a * (X n).a + (X n).b * (X n).c
    · rw [dif_pos (by rw [hD]; exact hpos), dif_pos hpos]
      simp only [SL2.inv, sl2.neg, SL2.mk.injEq, Mat2.mk.injEq]
      have hD' : (-(X n).a) * (-(X n).a) + (-(X n).b) * (-(X n).c) =
          (X n).a * (X n).a + (X n).b * (X n).c := by ring
      rw [hD']
      exact ⟨by ring, by ring, by ring, by ring⟩
    · rw [dif_neg (by rw [hD]; exact hpos), dif_neg hpos]
      by_cases hneg : (X n).a * (X n).a + (X n).b * (X n).c < 0
      · rw [dif_pos (by rw [hD]; exact hneg), dif_pos hneg]
        simp only [SL2.inv, sl2.neg, SL2.mk.injEq, Mat2.mk.injEq]
        have hD' : (-(X n).a) * (-(X n).a) + (-(X n).b) * (-(X n).c) =
            (X n).a * (X n).a + (X n).b * (X n).c := by ring
        rw [hD']
        exact ⟨by ring, by ring, by ring, by ring⟩
      · rw [dif_neg (by rw [hD]; exact hneg), dif_neg hneg]
        simp only [SL2.inv, sl2.neg, SL2.mk.injEq, Mat2.mk.injEq]
        exact ⟨by ring, trivial, trivial, by ring⟩
  Ad := fun g =>
    { toLinear :=
        { toFun := fun X n => sl2.adAct (g n) (X n)
          map_add := fun X Y => funext fun n => by
            dsimp only [sl2.adAct, prodSL2LieAlg, prodSL2Space, sl2.add]
            simp only [sl2.mk.injEq]
            exact ⟨by ring, by ring, by ring⟩
          map_smul := fun c X => funext fun n => by
            dsimp only [sl2.adAct, prodSL2LieAlg, prodSL2Space, sl2.smul]
            simp only [sl2.mk.injEq]
            exact ⟨by ring, by ring, by ring⟩
          cont := fun k => by
            have hpt : ∀ (A : SL2), ∃ C : ℝ, 0 ≤ C ∧
                ∀ U : sl2, (sl2.adAct A U).norm ≤ C * U.norm := by
              intro A
              let m := A.mat
              let B := max (|m.a * m.d + m.b * m.c| + |2 * m.a * m.b| + |2 * m.c * m.d|)
                       (max (|m.a * m.c| + |m.a * m.a| + |m.c * m.c|)
                            (|m.b * m.d| + |m.b * m.b| + |m.d * m.d|))
              have hB0 : 0 ≤ B := le_trans (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (le_max_left _ _)
              refine ⟨B, hB0, fun U => ?_⟩
              have hBa : |m.a * m.d + m.b * m.c| + |2 * m.a * m.b| + |2 * m.c * m.d| ≤ B := le_max_left _ _
              have hBb : |m.a * m.c| + |m.a * m.a| + |m.c * m.c| ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
              have hBc : |m.b * m.d| + |m.b * m.b| + |m.d * m.d| ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
              dsimp only [sl2.norm, sl2.adAct]
              have h1 : |(m.a * m.d + m.b * m.c) * U.a - m.a * m.c * U.b + m.b * m.d * U.c| ≤
                  |m.a * m.d + m.b * m.c| * |U.a| + |m.a * m.c| * |U.b| + |m.b * m.d| * |U.c| := by
                calc
                  |(m.a * m.d + m.b * m.c) * U.a - m.a * m.c * U.b + m.b * m.d * U.c|
                    ≤ |(m.a * m.d + m.b * m.c) * U.a - m.a * m.c * U.b| + |m.b * m.d * U.c| := abs_add_le _ _
                  _ ≤ |(m.a * m.d + m.b * m.c) * U.a| + |-(m.a * m.c * U.b)| + |m.b * m.d * U.c| :=
                        add_le_add (abs_add_le _ _) (le_refl _)
                  _ = |m.a * m.d + m.b * m.c| * |U.a| + |m.a * m.c| * |U.b| + |m.b * m.d| * |U.c| := by
                        simp [abs_mul, abs_neg]
              have h2 : |-2 * m.a * m.b * U.a + m.a * m.a * U.b - m.b * m.b * U.c| ≤
                  |2 * m.a * m.b| * |U.a| + |m.a * m.a| * |U.b| + |m.b * m.b| * |U.c| := by
                calc
                  |-2 * m.a * m.b * U.a + m.a * m.a * U.b - m.b * m.b * U.c|
                    ≤ |-2 * m.a * m.b * U.a + m.a * m.a * U.b| + |-(m.b * m.b * U.c)| := abs_add_le _ _
                  _ ≤ |-2 * m.a * m.b * U.a| + |m.a * m.a * U.b| + |-(m.b * m.b * U.c)| :=
                        add_le_add (abs_add_le _ _) (le_refl _)
                  _ = |2 * m.a * m.b| * |U.a| + |m.a * m.a| * |U.b| + |m.b * m.b| * |U.c| := by
                        have hneg2 : |-2 * m.a * m.b * U.a| = |2 * m.a * m.b| * |U.a| := by
                          rw [show -2 * m.a * m.b * U.a = -(2 * m.a * m.b) * U.a by ring, abs_mul, abs_neg]
                        simp only [hneg2, abs_neg, abs_mul]
              have h3 : |2 * m.c * m.d * U.a - m.c * m.c * U.b + m.d * m.d * U.c| ≤
                  |2 * m.c * m.d| * |U.a| + |m.c * m.c| * |U.b| + |m.d * m.d| * |U.c| := by
                calc
                  |2 * m.c * m.d * U.a - m.c * m.c * U.b + m.d * m.d * U.c|
                    ≤ |2 * m.c * m.d * U.a - m.c * m.c * U.b| + |m.d * m.d * U.c| := abs_add_le _ _
                  _ ≤ |2 * m.c * m.d * U.a| + |-(m.c * m.c * U.b)| + |m.d * m.d * U.c| :=
                        add_le_add (abs_add_le _ _) (le_refl _)
                  _ = |2 * m.c * m.d| * |U.a| + |m.c * m.c| * |U.b| + |m.d * m.d| * |U.c| := by
                        simp [abs_mul, abs_neg]
              have ha := abs_nonneg U.a; have hb := abs_nonneg U.b; have hc := abs_nonneg U.c
              nlinarith
            have hmax : ∀ m : Nat, ∃ C : ℝ, 0 ≤ C ∧
                ∀ X : Nat → sl2, maxSL2NormUpTo (fun n => sl2.adAct (g n) (X n)) m ≤
                  C * maxSL2NormUpTo X m := by
              intro m
              induction m with
              | zero =>
                obtain ⟨C, hC0, hC⟩ := hpt (g 0)
                exact ⟨C, hC0, fun X => hC (X 0)⟩
              | succ m ih =>
                obtain ⟨C₁, hC₁, h1⟩ := ih
                obtain ⟨C₂, hC₂, h2⟩ := hpt (g (m + 1))
                refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun X => ?_⟩
                have hnn1 := prodSL2Space.seminorm_nonneg m X
                have hnn2 : 0 ≤ (X (m + 1)).norm :=
                  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
                show max (maxSL2NormUpTo (fun n => sl2.adAct (g n) (X n)) m)
                         (sl2.adAct (g (m + 1)) (X (m + 1))).norm ≤
                     max C₁ C₂ * max (maxSL2NormUpTo X m) (X (m + 1)).norm
                exact max_le
                  (le_trans (h1 X) (mul_le_mul (le_max_left _ _) (le_max_left _ _) hnn1 (le_trans hC₁ (le_max_left _ _))))
                  (le_trans (h2 (X (m + 1))) (mul_le_mul (le_max_right _ _) (le_max_right _ _) hnn2 (le_trans hC₁ (le_max_left _ _))))
            obtain ⟨C, hC0, hC⟩ := hmax k
            exact ⟨k, C, hC0, hC⟩ }
      map_bracket := fun X Y => funext fun n => by
        have hd := (g n).det_eq_one
        unfold Mat2.det at hd
        dsimp only [sl2.adAct, sl2.bracket, prodSL2LieAlg]
        simp only [sl2.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · trans (((g n).mat.a * (g n).mat.d - (g n).mat.b * (g n).mat.c) *
            (((g n).mat.a * (g n).mat.d + (g n).mat.b * (g n).mat.c) * ((X n).b * (Y n).c - (Y n).b * (X n).c) -
             (g n).mat.a * (g n).mat.c * (2 * ((X n).a * (Y n).b - (Y n).a * (X n).b)) +
             (g n).mat.b * (g n).mat.d * (2 * ((X n).c * (Y n).a - (Y n).c * (X n).a))))
          · rw [hd, one_mul]
          · ring
        · trans (((g n).mat.a * (g n).mat.d - (g n).mat.b * (g n).mat.c) *
            (-2 * (g n).mat.a * (g n).mat.b * ((X n).b * (Y n).c - (Y n).b * (X n).c) +
             (g n).mat.a * (g n).mat.a * (2 * ((X n).a * (Y n).b - (Y n).a * (X n).b)) -
             (g n).mat.b * (g n).mat.b * (2 * ((X n).c * (Y n).a - (Y n).c * (X n).a))))
          · rw [hd, one_mul]
          · ring
        · trans (((g n).mat.a * (g n).mat.d - (g n).mat.b * (g n).mat.c) *
            (2 * (g n).mat.c * (g n).mat.d * ((X n).b * (Y n).c - (Y n).b * (X n).c) -
             (g n).mat.c * (g n).mat.c * (2 * ((X n).a * (Y n).b - (Y n).a * (X n).b)) +
             (g n).mat.d * (g n).mat.d * (2 * ((X n).c * (Y n).a - (Y n).c * (X n).a))))
          · rw [hd, one_mul]
          · ring }
  Ad_one := fun X => funext fun n => by
    dsimp only [sl2.adAct, SL2.one, Mat2.id]
    cases X n
    simp only [sl2.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  Ad_mul := fun g h X => funext fun n => by
    dsimp only [sl2.adAct, SL2.mul, Mat2.mul]
    simp only [sl2.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  exp_Ad := fun g X => funext fun n => by
    have hd := (g n).det_eq_one
    unfold Mat2.det at hd
    have hD : (sl2.adAct (g n) (X n)).a * (sl2.adAct (g n) (X n)).a +
        (sl2.adAct (g n) (X n)).b * (sl2.adAct (g n) (X n)).c =
        (X n).a * (X n).a + (X n).b * (X n).c := by
      dsimp only [sl2.adAct]
      trans (((g n).mat.a * (g n).mat.d - (g n).mat.b * (g n).mat.c) ^ 2 *
          ((X n).a * (X n).a + (X n).b * (X n).c))
      · ring
      · rw [hd, one_pow, one_mul]
    have hconj : ∀ (p q : ℝ),
        Mat2.mul (Mat2.mul (g n).mat ⟨p + q * (X n).a, q * (X n).b, q * (X n).c, p - q * (X n).a⟩)
          (SL2.inv (g n)).mat =
        ⟨p + q * (sl2.adAct (g n) (X n)).a,
         q * (sl2.adAct (g n) (X n)).b,
         q * (sl2.adAct (g n) (X n)).c,
         p - q * (sl2.adAct (g n) (X n)).a⟩ := by
      intro p q
      dsimp only [SL2.inv, Mat2.mul, sl2.adAct]
      simp only [Mat2.mk.injEq]
      refine ⟨?_, by ring, by ring, ?_⟩
      · trans (p * ((g n).mat.a * (g n).mat.d - (g n).mat.b * (g n).mat.c) +
          q * (((g n).mat.a * (g n).mat.d + (g n).mat.b * (g n).mat.c) * (X n).a -
            (g n).mat.a * (g n).mat.c * (X n).b + (g n).mat.b * (g n).mat.d * (X n).c))
        · ring
        · rw [hd, mul_one]
      · trans (p * ((g n).mat.a * (g n).mat.d - (g n).mat.b * (g n).mat.c) -
          q * (((g n).mat.a * (g n).mat.d + (g n).mat.b * (g n).mat.c) * (X n).a -
            (g n).mat.a * (g n).mat.c * (X n).b + (g n).mat.b * (g n).mat.d * (X n).c))
        · ring
        · rw [hd, mul_one]
    unfold expSL2
    simp only [hD]
    split_ifs
    · simp only [SL2.mul, SL2.mk.injEq]; exact hconj _ _
    · simp only [SL2.mul, SL2.mk.injEq]; exact hconj _ _
    · simp only [SL2.mul, SL2.mk.injEq]
      simpa only [one_mul] using hconj 1 1
  inNbhd := fun k ε g => ∀ i : Nat, i ≤ k → (g i).distOne < ε
  inNbhd_one := fun _ ε hε _ _ => by
    show |((1 : ℝ) - 1)| + |(0 : ℝ)| + |(0 : ℝ)| + |((1 : ℝ) - 1)| < ε
    simpa using hε
  inNbhd_mono := fun hk hε hg i hi => lt_of_lt_of_le (hg i (le_trans hi hk)) hε

/-! ## Section 5: Main Theorem (MO 328196) -/

/-- Main Theorem (MO 328196 — Fréchet Lie Groups and Their Lie Algebras):
    1. **What Remains Valid**:
       - Functoriality of the Lie algebra assignment (`id` and `comp`).
       - Uniqueness of smooth homomorphisms on the subgroup `GeneratedByExp G`: if
         `φ.deriv = ψ.deriv`, then `φ` and `ψ` agree on every element of `GeneratedByExp G`.
       - Adjoint-exponential equivariance `g · exp(X) · g⁻¹ = exp(Ad_g X)`.
    2. **Genuinely Non-Banach Fréchet Spaces**:
       - Neither `seqFrechet` (`ℝ^ℕ`) nor `prodSL2LieAlg.space` (`∏_n sl₂(ℝ)`) is normable.
    3. **What Fails in the Fréchet Setting**:
       - **Failure of Local Surjectivity of `exp`**: In `prodSL2Group = ∏_n SL₂(ℝ)`, every
         neighborhood of `1` contains elements not in `im(exp)`.
       - **Failure of Local Injectivity of `exp` & No Small Subgroups**: In
         `infTorusGroup = ∏_n (ℝ/ℤ)`, every neighborhood of `0` in `ℝ^ℕ` contains nonzero
         elements in `ker(exp)`, and every neighborhood of `1` contains a nontrivial subgroup.
       - **Failure of Cartan's Closed Subgroup Theorem**: In `seqAddGroup = (ℝ^ℕ, +)`,
         `intSeqSubgroup = ℤ^ℕ` is a closed subgroup with trivial Lie algebra `{0}`, yet
         every neighborhood of `0` contains nonzero elements of `ℤ^ℕ` (not discrete).
       - **Failure of Openness of `GL(E)` in `L(E)`**: On `seqFrechet = ℝ^ℕ`, for every
         seminorm level `k` there exists a continuous linear endomorphism `P` with
         `p_k(P x - x) = 0` for all `x` that is not injective. -/
theorem main :
    -- (1) What remains valid for all Fréchet Lie groups
    ((∀ G : FrechetLieGroup,
        (FrechetLieGroupHom.id G).deriv = FrechetLieAlgHom.id G.lieAlg) ∧
     (∀ {G H K : FrechetLieGroup} (ψ : FrechetLieGroupHom H K) (φ : FrechetLieGroupHom G H),
        (FrechetLieGroupHom.comp ψ φ).deriv = FrechetLieAlgHom.comp ψ.deriv φ.deriv) ∧
     (∀ {G H : FrechetLieGroup} (φ ψ : FrechetLieGroupHom G H),
        φ.deriv = ψ.deriv → ∀ g : G.Carrier, GeneratedByExp G g → φ.toFun g = ψ.toFun g)) ∧
    -- (2) Genuinely non-Banach Fréchet spaces
    (¬ seqFrechet.IsNormable ∧ ¬ prodSL2LieAlg.space.IsNormable) ∧
    -- (3) What fails for Fréchet Lie groups
    ((∀ (k : Nat) (ε : ℝ), 0 < ε →
        ∃ g : prodSL2Group.Carrier,
          prodSL2Group.inNbhd k ε g ∧ ¬ ∃ X : prodSL2Group.lieAlg.space.Carrier, prodSL2Group.exp X = g) ∧
     (∀ (k : Nat) (ε : ℝ), 0 < ε →
        ∃ v : infTorusGroup.lieAlg.space.Carrier,
          v ≠ infTorusGroup.lieAlg.space.zero ∧
          infTorusGroup.lieAlg.space.seminorm k v < ε ∧
          infTorusGroup.exp v = infTorusGroup.one) ∧
     (∀ (k : Nat) (ε : ℝ), 0 < ε →
        ∃ H : infTorusGroup.Carrier → Prop,
          H infTorusGroup.one ∧
          (∀ a b, H a → H b → H (infTorusGroup.mul a b)) ∧
          (∀ a, H a → H (infTorusGroup.inv a)) ∧
          (∃ a, H a ∧ a ≠ infTorusGroup.one) ∧
          (∀ a, H a → infTorusGroup.inNbhd k ε a)) ∧
     ((intSeqSubgroup seqAddGroup.one ∧
       (∀ x y, intSeqSubgroup x → intSeqSubgroup y → intSeqSubgroup (seqAddGroup.mul x y)) ∧
       (∀ x, intSeqSubgroup x → intSeqSubgroup (seqAddGroup.inv x)) ∧
       (∀ (seq : Nat → seqFrechet.Carrier) (L : seqFrechet.Carrier),
          (∀ n, intSeqSubgroup (seq n)) →
          (∀ (k : Nat) (ε : ℝ), 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
            seqFrechet.seminorm k (seqFrechet.add (seq n) (seqFrechet.neg L)) < ε) →
          intSeqSubgroup L) ∧
       (∀ v : seqFrechet.Carrier,
          (∀ t : ℝ, intSeqSubgroup (seqFrechet.smul t v)) → v = seqFrechet.zero) ∧
       (∀ (k : Nat) (ε : ℝ), 0 < ε →
          ∃ x : seqAddGroup.Carrier,
            intSeqSubgroup x ∧ x ≠ seqAddGroup.one ∧ seqAddGroup.inNbhd k ε x))) ∧
     (∀ k : Nat, ∃ P : FrechetLinearMap seqFrechet seqFrechet,
        (∀ x : seqFrechet.Carrier,
          seqFrechet.seminorm k (seqFrechet.add (P.toFun x) (seqFrechet.neg x)) = 0) ∧
        (∃ x : seqFrechet.Carrier, x ≠ seqFrechet.zero ∧ P.toFun x = seqFrechet.zero))) := by
  sorry

end OMA.S_mo_328196
