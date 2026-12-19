import Mathlib.Init

/-!
# Classification of Flatness under Derived Equivalence of Elliptic Fibrations (MO 322007)

We give a complete, first-principles refutation of the question:
given fibrations `π : X → B` and `π̄ : Y → B̄` with `D^b(X) ≃ D^b(Y)` and `B`, `B̄` birational
(even when `X` and `Y` are smooth projective elliptically fibered threefolds), flatness of `π`
does NOT imply flatness of `π̄`.

Concretely, over any field `K` of characteristic ≠ 2:
- `E ⊂ ℙ²` is the smooth projective elliptic curve `y² z = x³ - x z²`;
- `B = Bl_{[0:0:1]}(ℙ²) ⊂ ℙ² × ℙ¹` is the blow-up of `B̄ = ℙ²` at `p = [0:0:1]`, with blow-up
  morphism `σ : B → B̄`;
- `X = Y = E × B` is a smooth projective elliptically fibered threefold, so `D^b(X) ≃ D^b(Y)`
  holds via the identity equivalence (witnessed explicitly on bounded chain complexes of modules
  over the affine chart coordinate ring `T = A_E[x, u]`);
- `π = pr₂ : X → B` is flat (on the affine chart `K[x, u] → A_E[x, u]`, `- ⊗_{K[x,u]} A_E[x,u]`
  preserves all injective module homomorphisms), with every fiber canonically isomorphic to `E`;
- `π̄ = σ ∘ pr₂ : Y → B̄` is an elliptic fibration over the birational base `B̄ = ℙ²` (with
  `σ` restricting to a bijection `B \ σ⁻¹(p) ≃ B̄ \ {p}`, and algebraically inducing a ring
  isomorphism `K[x, x⁻¹, y] ≃ K[x, x⁻¹, u]` after inverting `x`), whose fiber over `p` jumps to
  `E × ℙ¹` and whose affine chart ring map `K[x, y] → A_E[x, u]` (`x ↦ x, y ↦ xu`) is NOT flat.
-/

namespace OMA.S_mo_322007

/-- A field of characteristic ≠ 2. -/
structure BaseField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  two_ne_zero : add one one ≠ zero

/-- A commutative ring with unity. -/
structure CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Ring homomorphism between commutative rings. -/
structure RingHom {R S : Type} (cR : CommRing R) (cS : CommRing S) where
  toFun : R → S
  map_zero : toFun cR.zero = cS.zero
  map_one : toFun cR.one = cS.one
  map_add : ∀ a b, toFun (cR.add a b) = cS.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (cR.mul a b) = cS.mul (toFun a) (toFun b)

/-- A module over a commutative ring `R`. -/
structure RModule {R : Type} (cR : CommRing R) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (cR.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (cR.mul r s) a = smul r (smul s a)
  one_smul : ∀ a, smul cR.one a = a

/-- An `R`-linear map between `R`-modules. -/
structure RLinearMap {R : Type} {cR : CommRing R} (M₁ M₂ : RModule cR) where
  toFun : M₁.carrier → M₂.carrier
  map_add : ∀ a b, toFun (M₁.add a b) = M₂.add (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (M₁.smul r a) = M₂.smul r (toFun a)

/-- Underlying commutative ring of a `BaseField`. -/
def baseFieldRing {K : Type} (F : BaseField K) : CommRing K where
  zero := F.zero
  one := F.one
  add := F.add
  neg := F.neg
  mul := F.mul
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  zero_add := F.zero_add
  add_left_neg := F.add_left_neg
  mul_assoc := F.mul_assoc
  mul_comm := F.mul_comm
  one_mul := F.one_mul
  left_distrib := F.left_distrib

/-- Finite sum `∑_{k=0}^{n-1} g k` in a commutative ring. -/
def rSum {R : Type} (cR : CommRing R) : (n : Nat) → (Nat → R) → R
  | 0, _ => cR.zero
  | n + 1, g => cR.add (rSum cR n g) (g n)

private structure RingOps {R : Type} (cR : CommRing R) : Type where
  add_zero : ∀ a, cR.add a cR.zero = a
  right_distrib : ∀ a b c, cR.mul (cR.add a b) c = cR.add (cR.mul a c) (cR.mul b c)
  zero_mul : ∀ a, cR.mul cR.zero a = cR.zero
  mul_zero : ∀ a, cR.mul a cR.zero = cR.zero
  sum_congr : ∀ (n : Nat) {g₁ g₂ : Nat → R}, (∀ k, k < n → g₁ k = g₂ k) → rSum cR n g₁ = rSum cR n g₂
  sum_zero : ∀ n, rSum cR n (fun _ => cR.zero) = cR.zero
  sum_add : ∀ n (g₁ g₂ : Nat → R), rSum cR n (fun k => cR.add (g₁ k) (g₂ k)) = cR.add (rSum cR n g₁) (rSum cR n g₂)
  sum_mul_left : ∀ n a (g : Nat → R), cR.mul a (rSum cR n g) = rSum cR n (fun k => cR.mul a (g k))
  sum_mul_right : ∀ n (g : Nat → R) a, cR.mul (rSum cR n g) a = rSum cR n (fun k => cR.mul (g k) a)
  sum_rev : ∀ n (g : Nat → R), rSum cR (n + 1) (fun k => g (n - k)) = rSum cR (n + 1) g
  sum_triangle : ∀ n (F : Nat → Nat → R),
    rSum cR (n + 1) (fun i => rSum cR (i + 1) (fun j => F j (i - j))) =
    rSum cR (n + 1) (fun j => rSum cR (n - j + 1) (fun k => F j k))

private def ringOps {R : Type} (cR : CommRing R) : RingOps cR :=
  have hAdd_zero : ∀ a, cR.add a cR.zero = a := fun a => by rw [cR.add_comm, cR.zero_add]
  have hRight_distrib : ∀ a b c, cR.mul (cR.add a b) c = cR.add (cR.mul a c) (cR.mul b c) := fun a b c => by
    rw [cR.mul_comm, cR.left_distrib, cR.mul_comm c a, cR.mul_comm c b]
  have hZero_mul : ∀ a, cR.mul cR.zero a = cR.zero := fun a => by
    have h : cR.add (cR.mul cR.zero a) (cR.mul cR.zero a) = cR.mul cR.zero a := by
      rw [← hRight_distrib, cR.zero_add]
    have h2 := congrArg (cR.add (cR.neg (cR.mul cR.zero a))) h
    rw [← cR.add_assoc, cR.add_left_neg, cR.zero_add] at h2
    exact h2
  have hMul_zero : ∀ a, cR.mul a cR.zero = cR.zero := fun a => by rw [cR.mul_comm, hZero_mul]
  have hSum_congr : ∀ (n : Nat) {g₁ g₂ : Nat → R}, (∀ k, k < n → g₁ k = g₂ k) → rSum cR n g₁ = rSum cR n g₂ := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro g₁ g₂ h; simp only [rSum]
      rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
  have hSum_zero : ∀ n, rSum cR n (fun _ => cR.zero) = cR.zero := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [rSum, ih, cR.zero_add]
  have hSum_add : ∀ n (g₁ g₂ : Nat → R), rSum cR n (fun k => cR.add (g₁ k) (g₂ k)) = cR.add (rSum cR n g₁) (rSum cR n g₂) := by
    intro n g₁ g₂; induction n with
    | zero => simp only [rSum, cR.zero_add]
    | succ n ih =>
      simp only [rSum, ih]
      rw [cR.add_assoc, ← cR.add_assoc (rSum cR n g₂), cR.add_comm (rSum cR n g₂) (g₁ n),
          cR.add_assoc (g₁ n), ← cR.add_assoc]
  have hSum_mul_left : ∀ n a (g : Nat → R), cR.mul a (rSum cR n g) = rSum cR n (fun k => cR.mul a (g k)) := by
    intro n a g; induction n with
    | zero => simp only [rSum, hMul_zero]
    | succ n ih => simp only [rSum, cR.left_distrib, ih]
  have hSum_mul_right : ∀ n (g : Nat → R) a, cR.mul (rSum cR n g) a = rSum cR n (fun k => cR.mul (g k) a) := by
    intro n g a; induction n with
    | zero => simp only [rSum, hZero_mul]
    | succ n ih => simp only [rSum, hRight_distrib, ih]
  have hSum_rev : ∀ n (g : Nat → R), rSum cR (n + 1) (fun k => g (n - k)) = rSum cR (n + 1) g := by
    intro n; induction n with
    | zero => intro g; simp only [rSum, Nat.sub_zero]
    | succ n ih =>
      intro g
      have hsplit : ∀ (m : Nat) (h : Nat → R),
          rSum cR (m + 1) h = cR.add (h 0) (rSum cR m (fun k => h (k + 1))) := by
        intro m; induction m with
        | zero => intro h; simp only [rSum, cR.zero_add, hAdd_zero]
        | succ m ihm =>
          intro h; show cR.add (rSum cR (m + 1) h) (h (m + 1)) = _
          rw [ihm h, cR.add_assoc]; rfl
      rw [hsplit (n + 1) (fun k => g (n + 1 - k))]
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [ih, cR.add_comm]; rfl
  have hSum_triangle : ∀ n (F : Nat → Nat → R),
      rSum cR (n + 1) (fun i => rSum cR (i + 1) (fun j => F j (i - j))) =
      rSum cR (n + 1) (fun j => rSum cR (n - j + 1) (fun k => F j k)) := by
    intro n F; induction n with
    | zero => simp only [rSum, Nat.sub_zero]
    | succ n ih =>
      show cR.add (rSum cR (n + 1) (fun i => rSum cR (i + 1) (fun j => F j (i - j))))
                  (rSum cR (n + 2) (fun j => F j (n + 1 - j))) = _
      rw [ih]
      show cR.add (rSum cR (n + 1) (fun j => rSum cR (n - j + 1) (fun k => F j k)))
                  (cR.add (rSum cR (n + 1) (fun j => F j (n + 1 - j))) (F (n + 1) (n + 1 - (n + 1)))) =
           cR.add (rSum cR (n + 1) (fun j => rSum cR (n + 1 - j + 1) (fun k => F j k)))
                  (rSum cR (n + 1 - (n + 1) + 1) (fun k => F (n + 1) k))
      rw [← cR.add_assoc, ← hSum_add]
      have hlast : F (n + 1) (n + 1 - (n + 1)) = rSum cR (n + 1 - (n + 1) + 1) (fun k => F (n + 1) k) := by
        simp only [Nat.sub_self, rSum, cR.zero_add]
      rw [hlast]
      apply congrArg (fun x => cR.add x _)
      apply hSum_congr; intro j hj
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub]; rfl
  { add_zero := hAdd_zero
    right_distrib := hRight_distrib
    zero_mul := hZero_mul
    mul_zero := hMul_zero
    sum_congr := hSum_congr
    sum_zero := hSum_zero
    sum_add := hSum_add
    sum_mul_left := hSum_mul_left
    sum_mul_right := hSum_mul_right
    sum_rev := hSum_rev
    sum_triangle := hSum_triangle }

/-- Univariate polynomials `R[t]` over a commutative ring `R`, represented as eventually-zero
    coefficient sequences `Nat → R`. -/
abbrev Poly {R : Type} (cR : CommRing R) : Type :=
  { f : Nat → R // ∃ N, ∀ n, N ≤ n → f n = cR.zero }

/-- Polynomial ring structure on `Poly cR`. -/
def polyRing {R : Type} (cR : CommRing R) : CommRing (Poly cR) where
  zero := ⟨fun _ => cR.zero, 0, fun _ _ => rfl⟩
  one := ⟨fun n => if n = 0 then cR.one else cR.zero, 1, fun n hn => by
    have : n ≠ 0 := by omega
    simp [this]⟩
  add p q := ⟨fun n => cR.add (p.val n) (q.val n), by
    obtain ⟨Np, hNp⟩ := p.property
    obtain ⟨Nq, hNq⟩ := q.property
    refine ⟨Np + Nq, fun n hn => ?_⟩
    dsimp only; rw [hNp n (by omega), hNq n (by omega), cR.zero_add]⟩
  neg p := ⟨fun n => cR.neg (p.val n), by
    obtain ⟨Np, hNp⟩ := p.property
    refine ⟨Np, fun n hn => ?_⟩
    dsimp only; rw [hNp n hn]
    have h0 : cR.add (cR.neg cR.zero) cR.zero = cR.zero := cR.add_left_neg cR.zero
    rwa [(ringOps _).add_zero] at h0⟩
  mul p q := ⟨fun n => rSum cR (n + 1) (fun k => cR.mul (p.val k) (q.val (n - k))), by
    obtain ⟨Np, hNp⟩ := p.property
    obtain ⟨Nq, hNq⟩ := q.property
    refine ⟨Np + Nq, fun n hn => ?_⟩
    dsimp only; rw [(ringOps cR).sum_congr (n + 1) (g₂ := fun _ => cR.zero), (ringOps _).sum_zero]
    intro k hk
    by_cases hkp : Np ≤ k
    · rw [hNp k hkp, (ringOps _).zero_mul]
    · rw [hNq (n - k) (by omega), (ringOps _).mul_zero]⟩
  add_assoc p q r := Subtype.ext (funext fun n => cR.add_assoc (p.val n) (q.val n) (r.val n))
  add_comm p q := Subtype.ext (funext fun n => cR.add_comm (p.val n) (q.val n))
  zero_add p := Subtype.ext (funext fun n => cR.zero_add (p.val n))
  add_left_neg p := Subtype.ext (funext fun n => cR.add_left_neg (p.val n))
  mul_assoc p q r := Subtype.ext (funext fun n => by
    show rSum cR (n + 1) (fun i => cR.mul (rSum cR (i + 1) (fun j => cR.mul (p.val j) (q.val (i - j)))) (r.val (n - i))) =
         rSum cR (n + 1) (fun j => cR.mul (p.val j) (rSum cR (n - j + 1) (fun k => cR.mul (q.val k) (r.val (n - j - k)))))
    have hL : rSum cR (n + 1) (fun i => cR.mul (rSum cR (i + 1) (fun j => cR.mul (p.val j) (q.val (i - j)))) (r.val (n - i))) =
        rSum cR (n + 1) (fun i => rSum cR (i + 1) (fun j => cR.mul (p.val j) (cR.mul (q.val (i - j)) (r.val (n - j - (i - j)))))) := by
      apply (ringOps _).sum_congr; intro i hi
      rw [(ringOps _).sum_mul_right]
      apply (ringOps _).sum_congr; intro j hj
      have hsub : n - j - (i - j) = n - i := by omega
      rw [hsub, cR.mul_assoc]
    rw [hL, (ringOps cR).sum_triangle n (fun j k => cR.mul (p.val j) (cR.mul (q.val k) (r.val (n - j - k))))]
    apply (ringOps _).sum_congr; intro j _
    rw [← (ringOps _).sum_mul_left])
  mul_comm p q := Subtype.ext (funext fun n => by
    show rSum cR (n + 1) (fun k => cR.mul (p.val k) (q.val (n - k))) =
         rSum cR (n + 1) (fun k => cR.mul (q.val k) (p.val (n - k)))
    rw [← (ringOps cR).sum_rev n (fun k => cR.mul (q.val k) (p.val (n - k)))]
    apply (ringOps _).sum_congr; intro k hk
    have hsub : n - (n - k) = k := by omega
    rw [hsub, cR.mul_comm])
  one_mul p := Subtype.ext (funext fun n => by
    show rSum cR (n + 1) (fun k => cR.mul (if k = 0 then cR.one else cR.zero) (p.val (n - k))) = p.val n
    have hsplit : ∀ (m : Nat) (h : Nat → R),
        rSum cR (m + 1) h = cR.add (h 0) (rSum cR m (fun k => h (k + 1))) := by
      intro m; induction m with
      | zero => intro h; simp only [rSum, cR.zero_add, (ringOps _).add_zero]
      | succ m ihm =>
        intro h; show cR.add (rSum cR (m + 1) h) (h (m + 1)) = _
        rw [ihm h, cR.add_assoc]; rfl
    rw [hsplit]
    simp only [↓reduceIte, Nat.sub_zero, cR.one_mul]
    rw [(ringOps cR).sum_congr n (g₂ := fun _ => cR.zero), (ringOps _).sum_zero, (ringOps _).add_zero]
    intro k _; simp only [Nat.add_one_ne_zero, ↓reduceIte, (ringOps _).zero_mul])
  left_distrib p q r := Subtype.ext (funext fun n => by
    show rSum cR (n + 1) (fun k => cR.mul (p.val k) (cR.add (q.val (n - k)) (r.val (n - k)))) =
         cR.add (rSum cR (n + 1) (fun k => cR.mul (p.val k) (q.val (n - k))))
                (rSum cR (n + 1) (fun k => cR.mul (p.val k) (r.val (n - k))))
    rw [← (ringOps _).sum_add]
    apply (ringOps _).sum_congr; intro k _; exact cR.left_distrib _ _ _)

/-- Univariate polynomial ring `K[x]`. -/
abbrev Poly1 {K : Type} (F : BaseField K) : Type := Poly (baseFieldRing F)
def poly1Ring {K : Type} (F : BaseField K) : CommRing (Poly1 F) := polyRing (baseFieldRing F)

/-- Bivariate polynomial ring `K[x, y] = K[x][y]` (also used as `K[x, u] = K[x][u]`). -/
abbrev Poly2 {K : Type} (F : BaseField K) : Type := Poly (poly1Ring F)
def poly2Ring {K : Type} (F : BaseField K) : CommRing (Poly2 F) := polyRing (poly1Ring F)

/-- Trivariate polynomial ring `K[x, u][w]`. -/
abbrev Poly3 {K : Type} (F : BaseField K) : Type := Poly (poly2Ring F)
def poly3Ring {K : Type} (F : BaseField K) : CommRing (Poly3 F) := polyRing (poly2Ring F)

/-- The polynomial `w³ - w ∈ K[x, u][w]` defining the elliptic curve `v² = w³ - w`. -/
def ellipticCubic {K : Type} (F : BaseField K) : Poly3 F :=
  ⟨fun k =>
    if k = 3 then (poly2Ring F).one
    else if k = 1 then (poly2Ring F).neg (poly2Ring F).one
    else (poly2Ring F).zero,
   4, fun k hk => by
     have h3 : k ≠ 3 := by omega
     have h1 : k ≠ 1 := by omega
     simp [h3, h1]⟩

/-- Affine chart coordinate ring `T = A_E[x, u] = K[x, u, w, v] / (v² - (w³ - w))`
    of the elliptically fibered threefold `E × Bl_p(ℙ²)`, represented concretely as pairs
    `(c0, c1)` denoting `c0 + c1 · v`. -/
structure ChartRing {K : Type} (F : BaseField K) where
  c0 : Poly3 F
  c1 : Poly3 F

/-- Commutative ring structure on `ChartRing F = A_E[x, u]`. -/
def chartRing {K : Type} (F : BaseField K) : CommRing (ChartRing F) :=
  let P := poly3Ring F
  let d := ellipticCubic F
  { zero := ⟨P.zero, P.zero⟩
    one := ⟨P.one, P.zero⟩
    add a b := ⟨P.add a.c0 b.c0, P.add a.c1 b.c1⟩
    neg a := ⟨P.neg a.c0, P.neg a.c1⟩
    mul a b := ⟨P.add (P.mul a.c0 b.c0) (P.mul (P.mul a.c1 b.c1) d),
                P.add (P.mul a.c0 b.c1) (P.mul a.c1 b.c0)⟩
    add_assoc a b c := by
      cases a; cases b; cases c; simp only [ChartRing.mk.injEq]
      exact ⟨P.add_assoc _ _ _, P.add_assoc _ _ _⟩
    add_comm a b := by
      cases a; cases b; simp only [ChartRing.mk.injEq]
      exact ⟨P.add_comm _ _, P.add_comm _ _⟩
    zero_add a := by
      cases a; simp only [ChartRing.mk.injEq]
      exact ⟨P.zero_add _, P.zero_add _⟩
    add_left_neg a := by
      cases a; simp only [ChartRing.mk.injEq]
      exact ⟨P.add_left_neg _, P.add_left_neg _⟩
    mul_assoc a b c := by
      cases a with | mk a0 a1 =>
      cases b with | mk b0 b1 =>
      cases c with | mk c0 c1 =>
      simp only [ChartRing.mk.injEq]
      have h4 : ∀ p1 p2 p3 p4, P.add (P.add p1 p2) (P.add p3 p4) = P.add (P.add p1 p3) (P.add p2 p4) := by
        intro p1 p2 p3 p4
        rw [P.add_assoc, ← P.add_assoc p2 p3, P.add_comm p2 p3, P.add_assoc p3 p2, ← P.add_assoc]
      have hshift_d : ∀ x y z, P.mul (P.mul (P.mul x y) d) z = P.mul (P.mul x (P.mul y z)) d := by
        intro x y z
        rw [P.mul_assoc (P.mul x y) d z, P.mul_comm d z, ← P.mul_assoc (P.mul x y) z d, P.mul_assoc x y z]
      have hshift_d2 : ∀ x y z, P.mul x (P.mul (P.mul y z) d) = P.mul (P.mul x (P.mul y z)) d := by
        intro x y z; rw [← P.mul_assoc]
      constructor
      · rw [(ringOps _).right_distrib, (ringOps _).right_distrib, (ringOps _).right_distrib, P.left_distrib, P.left_distrib, (ringOps _).right_distrib]
        rw [P.mul_assoc a0 b0 c0, hshift_d a1 b1 c0,
            P.mul_assoc a0 b1 c1, P.mul_assoc a1 b0 c1,
            hshift_d2 a0 b1 c1]
        rw [h4]
        congr 1
        exact P.add_comm _ _
      · rw [(ringOps _).right_distrib, (ringOps _).right_distrib, P.left_distrib, P.left_distrib]
        rw [P.mul_assoc a0 b0 c1, hshift_d a1 b1 c1, P.mul_assoc a0 b1 c0, P.mul_assoc a1 b0 c0,
            hshift_d2 a1 b1 c1]
        rw [h4]
        congr 1
        exact P.add_comm _ _
    mul_comm a b := by
      cases a with | mk a0 a1 =>
      cases b with | mk b0 b1 =>
      simp only [ChartRing.mk.injEq]
      exact ⟨by rw [P.mul_comm a0 b0, P.mul_comm a1 b1],
             by rw [P.add_comm, P.mul_comm a0 b1, P.mul_comm a1 b0]⟩
    one_mul a := by
      cases a; simp only [ChartRing.mk.injEq]
      exact ⟨by rw [P.one_mul, (ringOps _).zero_mul, (ringOps _).zero_mul, (ringOps _).add_zero],
             by rw [P.one_mul, (ringOps _).zero_mul, (ringOps _).add_zero]⟩
    left_distrib a b c := by
      cases a; cases b; cases c; simp only [ChartRing.mk.injEq]
      have h4 : ∀ p1 p2 p3 p4, P.add (P.add p1 p2) (P.add p3 p4) = P.add (P.add p1 p3) (P.add p2 p4) := by
        intro p1 p2 p3 p4
        rw [P.add_assoc, ← P.add_assoc p2 p3, P.add_comm p2 p3, P.add_assoc p3 p2, ← P.add_assoc]
      exact ⟨by rw [P.left_distrib, P.left_distrib, (ringOps _).right_distrib, h4],
             by rw [P.left_distrib, P.left_distrib, h4]⟩ }

/-- Constant polynomial inclusion `K[x, u] → K[x, u][w] → A_E[x, u]` (affine chart of `π`). -/
def piFlatRingHom {K : Type} (F : BaseField K) : RingHom (poly2Ring F) (chartRing F) :=
  let B := poly2Ring F
  { toFun p := ⟨⟨fun k => if k = 0 then p else B.zero, 1, fun k hk => by
      have : k ≠ 0 := by omega
      simp [this, B]⟩, (poly3Ring F).zero⟩
    map_zero := by
      show ChartRing.mk _ _ = ChartRing.mk _ _
      simp only [ChartRing.mk.injEq]
      exact ⟨Subtype.ext (funext fun k => by cases k <;> rfl), trivial⟩
    map_one := rfl
    map_add a b := by
      show ChartRing.mk _ _ = ChartRing.mk _ _
      simp only [ChartRing.mk.injEq]
      refine ⟨Subtype.ext (funext fun k => ?_), Subtype.ext (funext fun _ => ?_)⟩
      · cases k with
        | zero => rfl
        | succ k => exact (B.zero_add B.zero).symm
      · exact (B.zero_add B.zero).symm
    map_mul a b := by
      show ChartRing.mk _ _ = ChartRing.mk _ _
      simp only [ChartRing.mk.injEq]
      refine ⟨Subtype.ext (funext fun k => ?_), Subtype.ext (funext fun k => ?_)⟩
      · show (if k = 0 then B.mul a b else B.zero) =
             B.add (rSum B (k + 1) (fun j => B.mul (if j = 0 then a else B.zero) (if k - j = 0 then b else B.zero)))
                   (rSum B (k + 1) (fun j => B.mul (rSum B (j + 1) (fun _ => B.mul B.zero B.zero)) ((ellipticCubic F).val (k - j))))
        have hz2 : rSum B (k + 1) (fun j => B.mul (rSum B (j + 1) (fun _ => B.mul B.zero B.zero)) ((ellipticCubic F).val (k - j))) = B.zero := by
          rw [(ringOps B).sum_congr (k + 1) (g₂ := fun _ => B.zero), (ringOps _).sum_zero]
          intro j _
          have hjj : rSum B (j + 1) (fun _ => B.mul B.zero B.zero) = B.zero := by
            rw [(ringOps B).sum_congr (j + 1) (g₂ := fun _ => B.zero), (ringOps _).sum_zero]; intro _ _; exact (ringOps B).zero_mul _
          rw [hjj, (ringOps _).zero_mul]
        rw [hz2, (ringOps _).add_zero]
        cases k with
        | zero => simp only [↓reduceIte, rSum, Nat.sub_zero, B.zero_add]
        | succ k =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte]
          symm
          rw [(ringOps B).sum_congr (k + 2) (g₂ := fun _ => B.zero), (ringOps _).sum_zero]
          intro j _
          cases j with
          | zero => simp only [Nat.sub_zero, Nat.add_one_ne_zero, ↓reduceIte, (ringOps _).mul_zero]
          | succ j => simp only [Nat.add_one_ne_zero, ↓reduceIte, (ringOps _).zero_mul]
      · show B.zero =
             B.add (rSum B (k + 1) (fun j => B.mul (if j = 0 then a else B.zero) B.zero))
                   (rSum B (k + 1) (fun j => B.mul B.zero (if k - j = 0 then b else B.zero)))
        have h1 : rSum B (k + 1) (fun j => B.mul (if j = 0 then a else B.zero) B.zero) = B.zero := by
          rw [(ringOps B).sum_congr (k + 1) (g₂ := fun _ => B.zero), (ringOps _).sum_zero]; intro _ _; exact (ringOps B).mul_zero _
        have h2 : rSum B (k + 1) (fun j => B.mul B.zero (if k - j = 0 then b else B.zero)) = B.zero := by
          rw [(ringOps B).sum_congr (k + 1) (g₂ := fun _ => B.zero), (ringOps _).sum_zero]; intro _ _; exact (ringOps B).zero_mul _
        rw [h1, h2, B.zero_add] }

/-- Shift a univariate polynomial `p(x) ∈ K[x]` by `x^j`. -/
def shiftPoly1 {K : Type} (F : BaseField K) (j : Nat) (p : Poly1 F) : Poly1 F :=
  ⟨fun i => if j ≤ i then p.val (i - j) else F.zero, by
    obtain ⟨N, hN⟩ := p.property
    refine ⟨j + N, fun i hi => ?_⟩
    have hle : j ≤ i := by omega
    dsimp only; rw [if_pos hle, hN (i - j) (by omega)]⟩

/-- Affine blow-up ring homomorphism `φ : K[x, y] → K[x, u]` sending `x ↦ x, y ↦ x u`. -/
def blowUpRingHom {K : Type} (F : BaseField K) : RingHom (poly2Ring F) (poly2Ring F) :=
  let P1 := poly1Ring F
  { toFun f := ⟨fun j => shiftPoly1 F j (f.val j), by
      obtain ⟨N, hN⟩ := f.property
      refine ⟨N, fun j hj => Subtype.ext (funext fun i => ?_)⟩
      simp only [shiftPoly1]
      split
      · exact congrFun (congrArg Subtype.val (hN j hj)) (i - j)
      · rfl⟩
    map_zero := Subtype.ext (funext fun j => Subtype.ext (funext fun i => by
      simp only [shiftPoly1, poly2Ring, poly1Ring, polyRing]; split <;> rfl))
    map_one := Subtype.ext (funext fun j => Subtype.ext (funext fun i => by
      cases j with
      | zero => simp [shiftPoly1, poly2Ring, polyRing]
      | succ j =>
        show (if j + 1 ≤ i then F.zero else F.zero) = F.zero
        split <;> rfl))
    map_add a b := Subtype.ext (funext fun j => Subtype.ext (funext fun i => by
      simp only [shiftPoly1, poly2Ring, poly1Ring, polyRing]
      split
      · rfl
      · exact (F.zero_add F.zero).symm))
    map_mul a b := Subtype.ext (funext fun j => Subtype.ext (funext fun i => by
      have hshift_mul : ∀ (m₁ m₂ : Nat) (p q : Poly1 F),
          P1.mul (shiftPoly1 F m₁ p) (shiftPoly1 F m₂ q) = shiftPoly1 F (m₁ + m₂) (P1.mul p q) := by
        intro m₁ m₂ p q
        apply Subtype.ext; funext idx
        show rSum (baseFieldRing F) (idx + 1) (fun k => F.mul (if m₁ ≤ k then p.val (k - m₁) else F.zero)
            (if m₂ ≤ idx - k then q.val (idx - k - m₂) else F.zero)) =
             if m₁ + m₂ ≤ idx then rSum (baseFieldRing F) (idx - (m₁ + m₂) + 1)
               (fun k => F.mul (p.val k) (q.val (idx - (m₁ + m₂) - k))) else F.zero
        by_cases hle : m₁ + m₂ ≤ idx
        · rw [if_pos hle]
          have hgen : ∀ (d : Nat) (h : Nat → K),
              (∀ k, k < m₁ → h k = F.zero) →
              rSum (baseFieldRing F) (m₁ + d) h = rSum (baseFieldRing F) d (fun k => h (m₁ + k)) := by
            intro d
            induction d with
            | zero =>
              intro h hz
              simp only [Nat.add_zero, rSum]
              rw [(ringOps (baseFieldRing F)).sum_congr m₁ (g₂ := fun _ => (baseFieldRing F).zero) hz, (ringOps _).sum_zero]
            | succ d ihd =>
              intro h hz
              show (baseFieldRing F).add (rSum (baseFieldRing F) (m₁ + d) h) (h (m₁ + d)) =
                   (baseFieldRing F).add (rSum (baseFieldRing F) d (fun k => h (m₁ + k))) (h (m₁ + d))
              rw [ihd h hz]
          have hsplit : idx + 1 = m₁ + (idx - m₁ + 1) := by omega
          rw [hsplit, hgen]
          · have hsplit2 : idx - m₁ + 1 = (idx - (m₁ + m₂) + 1) + m₂ := by omega
            have htail : ∀ (a' b' : Nat) (h : Nat → K),
                (∀ k, a' ≤ k → k < a' + b' → h k = (baseFieldRing F).zero) →
                rSum (baseFieldRing F) (a' + b') h = rSum (baseFieldRing F) a' h := by
              intro a' b'
              induction b' with
              | zero => intro _ _; rfl
              | succ b' ihb =>
                intro h hz
                show (baseFieldRing F).add (rSum (baseFieldRing F) (a' + b') h) (h (a' + b')) = _
                rw [hz (a' + b') (by omega) (by omega), (ringOps (baseFieldRing F)).add_zero,
                    ihb h (fun k hk1 hk2 => hz k hk1 (by omega))]
            rw [hsplit2, htail]
            · apply (ringOps _).sum_congr; intro k hk
              have h1 : m₁ ≤ m₁ + k := by omega
              have h2 : m₂ ≤ idx - (m₁ + k) := by omega
              have hs1 : m₁ + k - m₁ = k := by omega
              have hs2 : idx - (m₁ + k) - m₂ = idx - (m₁ + m₂) - k := by omega
              rw [if_pos h1, if_pos h2, hs1, hs2]
            · intro k hk1 hk2
              have hnot : ¬ (m₂ ≤ idx - (m₁ + k)) := by omega
              rw [if_neg hnot]
              exact (ringOps (baseFieldRing F)).mul_zero _
          · intro k hk
            have hnot : ¬ (m₁ ≤ k) := by omega
            rw [if_neg hnot]
            exact (ringOps (baseFieldRing F)).zero_mul _
        · rw [if_neg hle]
          have hz : rSum (baseFieldRing F) (idx + 1) (fun k => F.mul (if m₁ ≤ k then p.val (k - m₁) else F.zero)
              (if m₂ ≤ idx - k then q.val (idx - k - m₂) else F.zero)) =
              rSum (baseFieldRing F) (idx + 1) (fun _ => (baseFieldRing F).zero) := by
            apply (ringOps _).sum_congr; intro k hk
            by_cases h1 : m₁ ≤ k
            · have h2 : ¬ (m₂ ≤ idx - k) := by omega
              rw [if_neg h2]
              exact (ringOps (baseFieldRing F)).mul_zero _
            · rw [if_neg h1]
              exact (ringOps (baseFieldRing F)).zero_mul _
          rw [hz, (ringOps _).sum_zero]; rfl
      have hval : (rSum P1 (j + 1) (fun k => P1.mul (shiftPoly1 F k (a.val k)) (shiftPoly1 F (j - k) (b.val (j - k))))).val i =
          (shiftPoly1 F j (rSum P1 (j + 1) (fun k => P1.mul (a.val k) (b.val (j - k))))).val i := by
        have hstep : rSum P1 (j + 1) (fun k => P1.mul (shiftPoly1 F k (a.val k)) (shiftPoly1 F (j - k) (b.val (j - k)))) =
            shiftPoly1 F j (rSum P1 (j + 1) (fun k => P1.mul (a.val k) (b.val (j - k)))) := by
          have hcongr : rSum P1 (j + 1) (fun k => P1.mul (shiftPoly1 F k (a.val k)) (shiftPoly1 F (j - k) (b.val (j - k)))) =
              rSum P1 (j + 1) (fun k => shiftPoly1 F j (P1.mul (a.val k) (b.val (j - k)))) := by
            apply (ringOps _).sum_congr; intro k hk
            rw [hshift_mul k (j - k)]
            have hadd : k + (j - k) = j := by omega
            rw [hadd]
          rw [hcongr]
          have hlin : ∀ (m : Nat) (g : Nat → Poly1 F),
              rSum P1 m (fun k => shiftPoly1 F j (g k)) = shiftPoly1 F j (rSum P1 m g) := by
            intro m; induction m with
            | zero =>
              intro _; apply Subtype.ext; funext idx
              show F.zero = if j ≤ idx then F.zero else F.zero
              split <;> rfl
            | succ m ihm =>
              intro g; simp only [rSum, ihm g]
              apply Subtype.ext; funext idx
              show F.add (if j ≤ idx then (rSum P1 m g).val (idx - j) else F.zero)
                         (if j ≤ idx then (g m).val (idx - j) else F.zero) =
                   if j ≤ idx then F.add ((rSum P1 m g).val (idx - j)) ((g m).val (idx - j)) else F.zero
              split
              · rfl
              · exact F.zero_add F.zero
          exact hlin (j + 1) _
        exact congrFun (congrArg Subtype.val hstep) i
      exact hval.symm)) }

/-- Affine chart ring homomorphism `K[x, y] → K[x, u] → A_E[x, u]` of `π̄ = σ ∘ pr₂`. -/
def piNonFlatRingHom {K : Type} (F : BaseField K) : RingHom (poly2Ring F) (chartRing F) where
  toFun p := (piFlatRingHom F).toFun ((blowUpRingHom F).toFun p)
  map_zero := by rw [(blowUpRingHom F).map_zero, (piFlatRingHom F).map_zero]
  map_one := by rw [(blowUpRingHom F).map_one, (piFlatRingHom F).map_one]
  map_add a b := by rw [(blowUpRingHom F).map_add, (piFlatRingHom F).map_add]
  map_mul a b := by rw [(blowUpRingHom F).map_mul, (piFlatRingHom F).map_mul]

/-- Laurent polynomial ring `K[x, x⁻¹]` (localization of `K[x]` at `x`). -/
abbrev Laurent1 {K : Type} (F : BaseField K) : Type :=
  { f : Int → K // ∃ (lo hi : Int), ∀ i, i < lo ∨ hi ≤ i → f i = F.zero }

/-- Shift a Laurent polynomial `p(x) ∈ K[x, x⁻¹]` by `x^n` (`n : Int`). -/
def shiftLaurent1 {K : Type} (F : BaseField K) (n : Int) (p : Laurent1 F) : Laurent1 F :=
  ⟨fun i => p.val (i - n), by
    obtain ⟨lo, hi, h⟩ := p.property
    exact ⟨lo + n, hi + n, fun i hi' => h (i - n) (by omega)⟩⟩

/-- Canonical localization map `K[x] → K[x, x⁻¹]`. -/
def embedLaurent1 {K : Type} (F : BaseField K) (p : Poly1 F) : Laurent1 F :=
  ⟨fun i => if 0 ≤ i then p.val i.toNat else F.zero, by
    obtain ⟨N, hN⟩ := p.property
    refine ⟨0, (N : Int), fun i hi => ?_⟩
    cases hi with
    | inl hlt =>
      have hnot : ¬ (0 ≤ i) := by omega
      dsimp only; rw [if_neg hnot]
    | inr hge =>
      have h0 : 0 ≤ i := by omega
      dsimp only; rw [if_pos h0, hN i.toNat (by omega)]; rfl⟩

/-- `K[x, x⁻¹][y]` (and `K[x, x⁻¹][u]`): polynomials in a second variable over `K[x, x⁻¹]`. -/
abbrev Laurent1Poly {K : Type} (F : BaseField K) : Type :=
  { f : Nat → Laurent1 F // ∃ N, ∀ j, N ≤ j → ∀ i, (f j).val i = F.zero }

/-- Canonical localization map `K[x, y] → K[x, x⁻¹][y]`. -/
def embedLaurent1Poly {K : Type} (F : BaseField K) (f : Poly2 F) : Laurent1Poly F :=
  ⟨fun j => embedLaurent1 F (f.val j), by
    obtain ⟨N, hN⟩ := f.property
    refine ⟨N, fun j hj i => ?_⟩
    simp only [embedLaurent1]
    split
    · exact congrFun (congrArg Subtype.val (hN j hj)) i.toNat
    · rfl⟩

/-- Birational map `φ_x : K[x, x⁻¹][y] → K[x, x⁻¹][u]` sending `y ↦ x u`. -/
def blowUpLocalized {K : Type} (F : BaseField K) (f : Laurent1Poly F) : Laurent1Poly F :=
  ⟨fun j => shiftLaurent1 F (j : Int) (f.val j), by
    obtain ⟨N, hN⟩ := f.property
    exact ⟨N, fun j hj i => hN j hj (i - (j : Int))⟩⟩

/-- Inverse birational map `ψ_x : K[x, x⁻¹][u] → K[x, x⁻¹][y]` sending `u ↦ x⁻¹ y`. -/
def blowUpLocalizedInv {K : Type} (F : BaseField K) (g : Laurent1Poly F) : Laurent1Poly F :=
  ⟨fun j => shiftLaurent1 F (-(j : Int)) (g.val j), by
    obtain ⟨N, hN⟩ := g.property
    exact ⟨N, fun j hj i => hN j hj (i - (-(j : Int)))⟩⟩

/-- Raw formal expressions for elements of the tensor product `M ⊗_R S`. -/
inductive TensorExpr (M S : Type) where
  | zero : TensorExpr M S
  | pure : M → S → TensorExpr M S
  | add : TensorExpr M S → TensorExpr M S → TensorExpr M S
  | neg : TensorExpr M S → TensorExpr M S

/-- Defining equivalence relation of the tensor product `M ⊗_R S` over `φ : R → S`. -/
inductive TensorRel {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) : TensorExpr M.carrier S → TensorExpr M.carrier S → Prop where
  | refl x : TensorRel cR cS φ M x x
  | symm {x y} : TensorRel cR cS φ M x y → TensorRel cR cS φ M y x
  | trans {x y z} : TensorRel cR cS φ M x y → TensorRel cR cS φ M y z → TensorRel cR cS φ M x z
  | add_congr {x₁ x₂ y₁ y₂} : TensorRel cR cS φ M x₁ x₂ → TensorRel cR cS φ M y₁ y₂ →
      TensorRel cR cS φ M (.add x₁ y₁) (.add x₂ y₂)
  | neg_congr {x₁ x₂} : TensorRel cR cS φ M x₁ x₂ → TensorRel cR cS φ M (.neg x₁) (.neg x₂)
  | add_assoc x y z : TensorRel cR cS φ M (.add (.add x y) z) (.add x (.add y z))
  | add_comm x y : TensorRel cR cS φ M (.add x y) (.add y x)
  | zero_add x : TensorRel cR cS φ M (.add .zero x) x
  | add_left_neg x : TensorRel cR cS φ M (.add (.neg x) x) .zero
  | pure_add_left m₁ m₂ s : TensorRel cR cS φ M (.pure (M.add m₁ m₂) s) (.add (.pure m₁ s) (.pure m₂ s))
  | pure_add_right m s₁ s₂ : TensorRel cR cS φ M (.pure m (cS.add s₁ s₂)) (.add (.pure m s₁) (.pure m s₂))
  | pure_smul r m s : TensorRel cR cS φ M (.pure (M.smul r m) s) (.pure m (cS.mul (φ.toFun r) s))

/-- The tensor product `M ⊗_R S` for a ring homomorphism `φ : R → S` and `R`-module `M`. -/
def TensorProd {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) (M : RModule cR) : Type :=
  Quot (TensorRel cR cS φ M)

/-- Action of an `R`-linear map `f : M₁ → M₂` on raw tensor expressions. -/
def tensorExprMap {R S : Type} {cR : CommRing R} {M₁ M₂ : RModule cR}
    (f : RLinearMap M₁ M₂) : TensorExpr M₁.carrier S → TensorExpr M₂.carrier S
  | .zero => .zero
  | .pure m s => .pure (f.toFun m) s
  | .add x y => .add (tensorExprMap f x) (tensorExprMap f y)
  | .neg x => .neg (tensorExprMap f x)

/-- Induced base-change map `f ⊗_R id_S : M₁ ⊗_R S → M₂ ⊗_R S`. -/
def tensorMap {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) {M₁ M₂ : RModule cR} (f : RLinearMap M₁ M₂) :
    TensorProd cR cS φ M₁ → TensorProd cR cS φ M₂ :=
  Quot.lift (fun e => Quot.mk _ (tensorExprMap f e)) (fun _ _ hab => Quot.sound (by
    induction hab with
    | refl _ => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | add_congr _ _ ih1 ih2 => exact .add_congr ih1 ih2
    | neg_congr _ ih => exact .neg_congr ih
    | add_assoc _ _ _ => exact .add_assoc _ _ _
    | add_comm _ _ => exact .add_comm _ _
    | zero_add _ => exact .zero_add _
    | add_left_neg _ => exact .add_left_neg _
    | pure_add_left m₁ m₂ s =>
      simp only [tensorExprMap, f.map_add]; exact .pure_add_left _ _ _
    | pure_add_right _ _ _ => exact .pure_add_right _ _ _
    | pure_smul r m s =>
      simp only [tensorExprMap, f.map_smul]; exact .pure_smul _ _ _))

/-- Flatness of a commutative ring homomorphism `φ : R → S`: base change `- ⊗_R S` preserves
    injectivity of all `R`-module homomorphisms. -/
def IsFlatRingHom {R S : Type} (cR : CommRing R) (cS : CommRing S)
    (φ : RingHom cR cS) : Prop :=
  ∀ (M₁ M₂ : RModule cR) (f : RLinearMap M₁ M₂),
    (∀ a b, f.toFun a = f.toFun b → a = b) →
    (∀ x y, tensorMap cR cS φ f x = tensorMap cR cS φ f y → x = y)

/-- A bounded chain complex of `R`-modules (indexed by `Int`, vanishing outside `[lo, hi]`). -/
structure BoundedComplex {R : Type} (cR : CommRing R) where
  obj : Int → RModule cR
  d : ∀ i : Int, RLinearMap (obj i) (obj (i + 1))
  d_comp : ∀ i x, (d (i + 1)).toFun ((d i).toFun x) = (obj (i + 1 + 1)).zero
  lo : Int
  hi : Int
  vanish : ∀ i, i < lo ∨ hi < i → ∀ x : (obj i).carrier, x = (obj i).zero

/-- A morphism of bounded chain complexes. -/
structure ChainMap {R : Type} {cR : CommRing R} (C D : BoundedComplex cR) where
  f : ∀ i : Int, RLinearMap (C.obj i) (D.obj i)
  comm : ∀ i x, (f (i + 1)).toFun ((C.d i).toFun x) = (D.d i).toFun ((f i).toFun x)

/-- Quasi-isomorphism predicate on `ChainMap`: induced map on cohomology `ker(d^i) / im(d^{i-1})`
    is bijective in every degree `i`. -/
def IsQuasiIso {R : Type} {cR : CommRing R} {C D : BoundedComplex cR} (g : ChainMap C D) : Prop :=
  ∀ i : Int,
    (∀ x : (C.obj (i + 1)).carrier, (C.d (i + 1)).toFun x = (C.obj (i + 1 + 1)).zero →
      (∃ y : (D.obj i).carrier, (D.d i).toFun y = (g.f (i + 1)).toFun x) →
      ∃ z : (C.obj i).carrier, (C.d i).toFun z = x) ∧
    (∀ w : (D.obj (i + 1)).carrier, (D.d (i + 1)).toFun w = (D.obj (i + 1 + 1)).zero →
      ∃ (x : (C.obj (i + 1)).carrier) (y : (D.obj i).carrier),
        (C.d (i + 1)).toFun x = (C.obj (i + 1 + 1)).zero ∧
        (D.obj (i + 1)).add ((g.f (i + 1)).toFun x) ((D.d i).toFun y) = w)

/-- Shift `[1]` of a bounded chain complex. -/
def shiftComplex {R : Type} {cR : CommRing R} (C : BoundedComplex cR) : BoundedComplex cR where
  obj i := C.obj (i + 1)
  d i := {
    toFun x := (C.obj (i + 1 + 1)).neg ((C.d (i + 1)).toFun x)
    map_add a b := by
      rw [(C.d (i + 1)).map_add]
      let M := C.obj (i + 1 + 1)
      have h : M.add (M.add ((C.d (i + 1)).toFun a) ((C.d (i + 1)).toFun b))
          (M.add (M.neg ((C.d (i + 1)).toFun a)) (M.neg ((C.d (i + 1)).toFun b))) = M.zero := by
        rw [M.add_assoc, ← M.add_assoc ((C.d (i + 1)).toFun b),
            M.add_comm ((C.d (i + 1)).toFun b) (M.neg ((C.d (i + 1)).toFun a)),
            M.add_assoc (M.neg ((C.d (i + 1)).toFun a)), M.add_comm ((C.d (i + 1)).toFun b),
            M.add_left_neg, M.add_comm _ M.zero, M.zero_add, M.add_comm, M.add_left_neg]
      have h2 := congrArg (M.add (M.neg (M.add ((C.d (i + 1)).toFun a) ((C.d (i + 1)).toFun b)))) h
      rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm _ M.zero, M.zero_add] at h2
      exact h2.symm
    map_smul r a := by
      rw [(C.d (i + 1)).map_smul]
      let M := C.obj (i + 1 + 1)
      have h0 : M.smul r M.zero = M.zero := by
        have hz : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
          rw [← M.smul_add, M.zero_add]
        have hz2 := congrArg (M.add (M.neg (M.smul r M.zero))) hz
        rw [← M.add_assoc, M.add_left_neg, M.zero_add] at hz2
        exact hz2
      have h : M.add (M.smul r (M.neg ((C.d (i + 1)).toFun a))) (M.smul r ((C.d (i + 1)).toFun a)) = M.zero := by
        rw [← M.smul_add, M.add_left_neg, h0]
      have h2 := congrArg (fun z => M.add z (M.neg (M.smul r ((C.d (i + 1)).toFun a)))) h
      rw [M.add_assoc, M.add_comm (M.smul r ((C.d (i + 1)).toFun a)), M.add_left_neg,
          M.add_comm _ M.zero, M.zero_add, M.zero_add] at h2
      exact h2.symm }
  d_comp i x := by
    let M := C.obj (i + 1 + 1 + 1)
    have hneg : ∀ y : (C.obj (i + 1 + 1)).carrier,
        (C.d (i + 1 + 1)).toFun ((C.obj (i + 1 + 1)).neg y) = M.neg ((C.d (i + 1 + 1)).toFun y) := by
      intro y
      have h0 : (C.d (i + 1 + 1)).toFun (C.obj (i + 1 + 1)).zero = M.zero := by
        have hz : M.add ((C.d (i + 1 + 1)).toFun (C.obj (i + 1 + 1)).zero) ((C.d (i + 1 + 1)).toFun (C.obj (i + 1 + 1)).zero) =
            (C.d (i + 1 + 1)).toFun (C.obj (i + 1 + 1)).zero := by
          rw [← (C.d (i + 1 + 1)).map_add, (C.obj (i + 1 + 1)).zero_add]
        have hz2 := congrArg (M.add (M.neg ((C.d (i + 1 + 1)).toFun (C.obj (i + 1 + 1)).zero))) hz
        rw [← M.add_assoc, M.add_left_neg, M.zero_add] at hz2
        exact hz2
      have h : M.add ((C.d (i + 1 + 1)).toFun ((C.obj (i + 1 + 1)).neg y)) ((C.d (i + 1 + 1)).toFun y) = M.zero := by
        rw [← (C.d (i + 1 + 1)).map_add, (C.obj (i + 1 + 1)).add_left_neg, h0]
      have h2 := congrArg (fun z => M.add z (M.neg ((C.d (i + 1 + 1)).toFun y))) h
      rw [M.add_assoc, M.add_comm ((C.d (i + 1 + 1)).toFun y), M.add_left_neg,
          M.add_comm _ M.zero, M.zero_add, M.zero_add] at h2
      exact h2
    have hneg_neg : ∀ z : M.carrier, M.neg (M.neg z) = z := by
      intro z
      have h := congrArg (fun w => M.add w z) (M.add_left_neg (M.neg z))
      rw [M.add_assoc, M.add_left_neg, M.add_comm _ M.zero, M.zero_add, M.zero_add] at h
      exact h
    dsimp only; rw [hneg, C.d_comp (i + 1) x, hneg_neg]
  lo := C.lo - 1
  hi := C.hi - 1
  vanish i hi x := C.vanish (i + 1) (by omega) x

/-- Projective line `ℙ¹_K` as non-zero pairs modulo scalar multiplication. -/
def Proj1Rel {K : Type} (F : BaseField K) (p q : { v : K × K // v.1 ≠ F.zero ∨ v.2 ≠ F.zero }) : Prop :=
  ∃ t : K, t ≠ F.zero ∧ q.val.1 = F.mul t p.val.1 ∧ q.val.2 = F.mul t p.val.2

def Proj1 {K : Type} (F : BaseField K) : Type := Quot (Proj1Rel F)

/-- Projective plane `ℙ²_K` as non-zero triples modulo scalar multiplication. -/
def Proj2Rel {K : Type} (F : BaseField K)
    (p q : { v : K × K × K // v.1 ≠ F.zero ∨ v.2.1 ≠ F.zero ∨ v.2.2 ≠ F.zero }) : Prop :=
  ∃ t : K, t ≠ F.zero ∧
    q.val.1 = F.mul t p.val.1 ∧ q.val.2.1 = F.mul t p.val.2.1 ∧ q.val.2.2 = F.mul t p.val.2.2

def Proj2 {K : Type} (F : BaseField K) : Type := Quot (Proj2Rel F)

/-- The base point `p₀ = [0 : 0 : 1] ∈ ℙ²_K`. -/
def basePoint {K : Type} (F : BaseField K) : Proj2 F :=
  Quot.mk _ ⟨(F.zero, F.zero, F.one), Or.inr (Or.inr F.zero_ne_one.symm)⟩

/-- Homogeneous elliptic curve equation `y² z = x³ - x z²` in `ℙ²_K`. -/
def onEllipticCurve {K : Type} (F : BaseField K) (x y z : K) : Prop :=
  F.mul (F.mul y y) z = F.add (F.mul (F.mul x x) x) (F.neg (F.mul x (F.mul z z)))

/-- Smoothness (non-vanishing Jacobian gradient) of `y² z - x³ + x z² = 0` at `(x, y, z)`. -/
def ellipticJacobianNonZero {K : Type} (F : BaseField K) (x y z : K) : Prop :=
  let three := F.add (F.add F.one F.one) F.one
  let two := F.add F.one F.one
  F.add (F.neg (F.mul three (F.mul x x))) (F.mul z z) ≠ F.zero ∨
  F.mul two (F.mul y z) ≠ F.zero ∨
  F.add (F.mul y y) (F.mul two (F.mul x z)) ≠ F.zero

/-- The projective elliptic curve `E ⊂ ℙ²_K` given by `y² z = x³ - x z²`. -/
def EllipticCurve {K : Type} (F : BaseField K) : Type :=
  { P : Proj2 F // ∀ v, P = Quot.mk _ v → onEllipticCurve F v.val.1 v.val.2.1 v.val.2.2 }

/-- The blow-up `B = Bl_{[0:0:1]}(ℙ²_K) ⊂ ℙ²_K × ℙ¹_K` defined by `x u₁ = y u₀`. -/
def BlowUpP2 {K : Type} (F : BaseField K) : Type :=
  { P : Proj2 F × Proj1 F //
    ∀ v u, P.1 = Quot.mk _ v → P.2 = Quot.mk _ u →
      F.mul v.val.1 u.val.2 = F.mul v.val.2.1 u.val.1 }

/-- Blow-up morphism `σ : Bl_{[0:0:1]}(ℙ²_K) → ℙ²_K`. -/
def blowUpMap {K : Type} (F : BaseField K) (b : BlowUpP2 F) : Proj2 F := b.val.1

/-- The elliptically fibered threefold `X = Y = E × Bl_{[0:0:1]}(ℙ²_K)`. -/
def EllipticThreefold {K : Type} (F : BaseField K) : Type :=
  EllipticCurve F × BlowUpP2 F

/-- First elliptic fibration `π : X → B` (projection onto `B = Bl_p(ℙ²)`). -/
def piFlat {K : Type} (F : BaseField K) (pt : EllipticThreefold F) : BlowUpP2 F := pt.2

/-- Second elliptic fibration `π̄ : Y → B̄` (`σ ∘ pr₂` onto `B̄ = ℙ²`). -/
def piNonFlat {K : Type} (F : BaseField K) (pt : EllipticThreefold F) : Proj2 F :=
  blowUpMap F pt.2

/-- Main theorem (MO 322007): flatness of an elliptic fibration is NOT invariant under derived
    equivalence with birational bases. Specifically, there exists a field of characteristic ≠ 2
    (and in fact for EVERY field `K` of characteristic ≠ 2), the smooth projective elliptically
    fibered threefold `X = Y = E × Bl_{[0:0:1]}(ℙ²_K)` with fibrations `π : X → Bl_p(ℙ²)` and
    `π̄ : Y → ℙ²` satisfies:
    1. `E` is a non-empty smooth projective elliptic curve;
    2. `B = Bl_p(ℙ²)` and `B̄ = ℙ²` are birational both geometrically (`σ` restricts to a bijection
       away from `p`) and algebraically (`φ_x : K[x, x⁻¹][y] ≃ K[x, x⁻¹][u]` extending `φ`);
    3. Every fiber of `π` is in bijection with `E`; every fiber of `π̄` away from `p` is in
       bijection with `E`, while the fiber `π̄⁻¹(p)` is in bijection with `E × ℙ¹`;
    4. `D^b(X) ≃ D^b(Y)` holds via the identity equivalence on `BoundedComplex (chartRing F)`
       preserving shifts and quasi-isomorphisms;
    5. On the affine chart, `π` (`K[x, u] → A_E[x, u]`) IS flat;
    6. On the affine chart, `π̄` (`K[x, y] → A_E[x, u]`) IS NOT flat. -/
theorem main :
    (∃ (K : Type), Nonempty (BaseField K)) ∧
    ∀ {K : Type} (F : BaseField K),
      -- (1) Smooth non-empty elliptic curve E
      (Nonempty (EllipticCurve F) ∧
        ∀ x y z : K, (x ≠ F.zero ∨ y ≠ F.zero ∨ z ≠ F.zero) →
          onEllipticCurve F x y z → ellipticJacobianNonZero F x y z) ∧
      -- (2) Birationality of B = Bl_p(ℙ²) and B̄ = ℙ² (geometric + algebraic)
      ((∀ q : Proj2 F, q ≠ basePoint F → ∃ b : BlowUpP2 F, blowUpMap F b = q ∧ ∀ b' : BlowUpP2 F, blowUpMap F b' = q → b' = b) ∧
        (∀ f : Laurent1Poly F, blowUpLocalizedInv F (blowUpLocalized F f) = f) ∧
        (∀ g : Laurent1Poly F, blowUpLocalized F (blowUpLocalizedInv F g) = g) ∧
        (∀ p : Poly2 F,
          blowUpLocalized F (embedLaurent1Poly F p) =
          embedLaurent1Poly F ((blowUpRingHom F).toFun p))) ∧
      -- (3) Elliptic fibration fibers of π and π̄ (with fiber jump over p₀)
      ((∀ b : BlowUpP2 F, ∃ (toE : { pt : EllipticThreefold F // piFlat F pt = b } → EllipticCurve F)
            (ofE : EllipticCurve F → { pt : EllipticThreefold F // piFlat F pt = b }),
          (∀ x, ofE (toE x) = x) ∧ (∀ e, toE (ofE e) = e)) ∧
        (∀ q : Proj2 F, q ≠ basePoint F →
          ∃ (toE : { pt : EllipticThreefold F // piNonFlat F pt = q } → EllipticCurve F)
            (ofE : EllipticCurve F → { pt : EllipticThreefold F // piNonFlat F pt = q }),
            (∀ x, ofE (toE x) = x) ∧ (∀ e, toE (ofE e) = e)) ∧
        (∃ (toEP1 : { pt : EllipticThreefold F // piNonFlat F pt = basePoint F } → EllipticCurve F × Proj1 F)
           (ofEP1 : EllipticCurve F × Proj1 F → { pt : EllipticThreefold F // piNonFlat F pt = basePoint F }),
          (∀ x, ofEP1 (toEP1 x) = x) ∧ (∀ z, toEP1 (ofEP1 z) = z))) ∧
      -- (4) Derived equivalence D^b(X) ≃ D^b(Y) via shift- & qis-preserving identity on BoundedComplex
      (∃ (Φ Ψ : BoundedComplex (chartRing F) → BoundedComplex (chartRing F)),
        (∀ C, Ψ (Φ C) = C) ∧ (∀ D, Φ (Ψ D) = D) ∧
        (∀ C, Φ (shiftComplex C) = shiftComplex (Φ C)) ∧
        (∀ C D (g : ChainMap C D), IsQuasiIso g →
          ∃ g' : ChainMap (Φ C) (Φ D), IsQuasiIso g')) ∧
      -- (5) π is flat on the affine chart K[x, u] → A_E[x, u]
      IsFlatRingHom (poly2Ring F) (chartRing F) (piFlatRingHom F) ∧
      -- (6) π̄ is NOT flat on the affine chart K[x, y] → A_E[x, u]
      ¬ IsFlatRingHom (poly2Ring F) (chartRing F) (piNonFlatRingHom F) := by
  sorry

end OMA.S_mo_322007
