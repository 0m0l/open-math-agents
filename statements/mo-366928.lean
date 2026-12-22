import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 366928: Detecting a semi-free DG-module from its bar resolution

Given a DG-algebra `A` over a field `k` and a DG-`A`-module `M`, we study how
semi-freeness (existence of a finite exhaustive filtration with quotients that
are finite direct sums of shifts of free rank-1 `A`-modules) is detected from
the canonical two-sided bar resolution `ε : B(A, A, M) → M`:

1. **(Existence & Universal Necessary Condition, without smoothness)**
   Every DG-module `M` over any DG-algebra `A` admits a canonical bar resolution
   `BR : BarResolution A M` (a left-free graded `A`-module equipped with an
   augmentation `ε`, a `k`-linear contracting homotopy `s`, and an increasing
   bar filtration `barStage`). If `M` admits a finite semi-free filtration of
   length `p`, then `ε : B(A, A, M) → M` admits a DG-`A`-module section `σ`
   landing inside the finite bar-filtration stage `barStage p`.

2. **(Complete Detection over a Non-Smooth Proper DG-Algebra)**
   Over the proper, finite-dimensional, non-smooth DG-algebra `k[ε]/(ε²)`
   concentrated in degree `0`, a finite-dimensional degree-`0` DG-module `M` is
   finite semi-free if and only if its bar resolution admits a DG-module
   section. Moreover, the 1-dimensional trivial module `k` witnesses that
   `k[ε]/(ε²)` is not smooth.

3. **(Obstruction without Locality)**
   Over the proper, finite-dimensional non-local DG-algebra `k × k`, the
   1-dimensional module `k × 0` admits a DG-module section into stage `0` of
   every bar resolution, yet is not finite semi-free.
-/

namespace OMA.S_mo_366928

/-- Koszul sign `(-1)^n` in a field `k`. -/
def sign {k : Type} [Field k] (n : Int) : k :=
  if n % 2 = 0 then 1 else -1

/-- A `ℤ`-graded vector space over a field `k`. -/
structure GradedVect (k : Type) [Field k] where
  V : Int → Type
  zero : ∀ {p : Int}, V p
  add : ∀ {p : Int}, V p → V p → V p
  neg : ∀ {p : Int}, V p → V p
  smul : ∀ {p : Int}, k → V p → V p
  add_assoc : ∀ {p : Int} (x y z : V p), add (add x y) z = add x (add y z)
  add_comm : ∀ {p : Int} (x y : V p), add x y = add y x
  zero_add : ∀ {p : Int} (x : V p), add zero x = x
  add_neg_cancel : ∀ {p : Int} (x : V p), add x (neg x) = zero
  smul_add : ∀ {p : Int} (c : k) (x y : V p), smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ {p : Int} (a b : k) (x : V p), smul (a + b) x = add (smul a x) (smul b x)
  smul_smul : ∀ {p : Int} (a b : k) (x : V p), smul (a * b) x = smul a (smul b x)
  one_smul : ∀ {p : Int} (x : V p), smul 1 x = x

/-- Finite sum of a `Fin r`-indexed family in degree `d` of a graded vector space. -/
def finSum {k : Type} [Field k] (M : GradedVect k) {d : Int} :
    ∀ {r : Nat}, (Fin r → M.V d) → M.V d
  | 0, _ => M.zero
  | _ + 1, f => M.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum M (fun j => f j.succ))

/-- An associative unital differential graded algebra over `k`. -/
structure DGAlg (k : Type) [Field k] extends GradedVect k where
  one : V 0
  mul : ∀ {p q : Int}, V p → V q → V (p + q)
  mul_add_left : ∀ {p q : Int} (a b : V p) (c : V q),
    mul (add a b) c = add (mul a c) (mul b c)
  mul_add_right : ∀ {p q : Int} (a : V p) (b c : V q),
    mul a (add b c) = add (mul a b) (mul a c)
  mul_smul_left : ∀ {p q : Int} (c : k) (a : V p) (b : V q),
    mul (smul c a) b = smul c (mul a b)
  mul_smul_right : ∀ {p q : Int} (c : k) (a : V p) (b : V q),
    mul a (smul c b) = smul c (mul a b)
  mul_assoc : ∀ {p q r : Int} (a : V p) (b : V q) (c : V r),
    (Int.add_assoc p q r) ▸ mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ {p : Int} (a : V p), (Int.zero_add p) ▸ mul one a = a
  mul_one : ∀ {p : Int} (a : V p), (Int.add_zero p) ▸ mul a one = a
  d : ∀ {p : Int}, V p → V (p + 1)
  d_add : ∀ {p : Int} (a b : V p), d (add a b) = add (d a) (d b)
  d_smul : ∀ {p : Int} (c : k) (a : V p), d (smul c a) = smul c (d a)
  d_sq : ∀ {p : Int} (a : V p), d (d a) = zero
  d_one : d one = zero
  d_mul : ∀ {p q : Int} (a : V p) (b : V q),
    d (mul a b) =
      add ((by omega : (p + 1) + q = p + q + 1) ▸ mul (d a) b)
        (smul (sign p) ((by omega : p + (q + 1) = p + q + 1) ▸ mul a (d b)))

/-- A left differential graded module over a DG-algebra `A`. -/
structure DGMod {k : Type} [Field k] (A : DGAlg k) extends GradedVect k where
  act : ∀ {p q : Int}, A.V p → V q → V (p + q)
  act_add_left : ∀ {p q : Int} (a b : A.V p) (m : V q),
    act (A.add a b) m = add (act a m) (act b m)
  act_add_right : ∀ {p q : Int} (a : A.V p) (m n : V q),
    act a (add m n) = add (act a m) (act a n)
  act_smul_left : ∀ {p q : Int} (c : k) (a : A.V p) (m : V q),
    act (A.smul c a) m = smul c (act a m)
  act_smul_right : ∀ {p q : Int} (c : k) (a : A.V p) (m : V q),
    act a (smul c m) = smul c (act a m)
  act_assoc : ∀ {p q r : Int} (a : A.V p) (b : A.V q) (m : V r),
    (Int.add_assoc p q r) ▸ act (A.mul a b) m = act a (act b m)
  one_act : ∀ {p : Int} (m : V p), (Int.zero_add p) ▸ act A.one m = m
  d : ∀ {p : Int}, V p → V (p + 1)
  d_add : ∀ {p : Int} (m n : V p), d (add m n) = add (d m) (d n)
  d_smul : ∀ {p : Int} (c : k) (m : V p), d (smul c m) = smul c (d m)
  d_sq : ∀ {p : Int} (m : V p), d (d m) = zero
  d_act : ∀ {p q : Int} (a : A.V p) (m : V q),
    d (act a m) =
      add ((by omega : (p + 1) + q = p + q + 1) ▸ act (A.d a) m)
        (smul (sign p) ((by omega : p + (q + 1) = p + q + 1) ▸ act a (d m)))

/-- A degree-`0` morphism of left DG-`A`-modules. -/
structure DGModHom {k : Type} [Field k] {A : DGAlg k} (M N : DGMod A) where
  f : ∀ {p : Int}, M.V p → N.V p
  map_add : ∀ {p : Int} (x y : M.V p), f (M.add x y) = N.add (f x) (f y)
  map_smul : ∀ {p : Int} (c : k) (x : M.V p), f (M.smul c x) = N.smul c (f x)
  map_act : ∀ {p q : Int} (a : A.V p) (x : M.V q), f (M.act a x) = N.act a (f x)
  map_d : ∀ {p : Int} (x : M.V p), f (M.d x) = N.d (f x)

/-- A finite exhaustive semi-free filtration `0 = M₀ ⊂ M₁ ⊂ ⋯ ⊂ Mₚ = M` of a DG-`A`-module `M`,
where each subquotient `M_{i+1}/M_i` is a finite direct sum of shifts of the free rank-1 module `A`. -/
structure SemiFreeFiltration {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (p : Nat) where
  stage : Fin (p + 1) → ∀ d : Int, M.V d → Prop
  stage_zero_mem : ∀ i d, stage i d M.zero
  stage_add : ∀ i d x y, stage i d x → stage i d y → stage i d (M.add x y)
  stage_neg : ∀ i d x, stage i d x → stage i d (M.neg x)
  stage_smul : ∀ i d c x, stage i d x → stage i d (M.smul c x)
  stage_act : ∀ i {q d} (a : A.V q) (x : M.V d), stage i d x → stage i (q + d) (M.act a x)
  stage_d : ∀ i {d} (x : M.V d), stage i d x → stage i (d + 1) (M.d x)
  stage_bot : ∀ d x, stage ⟨0, Nat.zero_lt_succ p⟩ d x ↔ x = M.zero
  stage_mono : ∀ (i : Fin p) d x,
    stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d x → stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ d x
  stage_top : ∀ d x, stage ⟨p, Nat.lt_succ_self p⟩ d x
  rank : Fin p → Nat
  genDeg : ∀ (i : Fin p), Fin (rank i) → Int
  gen : ∀ (i : Fin p) (j : Fin (rank i)), M.V (genDeg i j)
  gen_mem : ∀ (i : Fin p) (j : Fin (rank i)),
    stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (genDeg i j) (gen i j)
  gen_d_mem : ∀ (i : Fin p) (j : Fin (rank i)),
    stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (genDeg i j + 1) (M.d (gen i j))
  decompY : ∀ (i : Fin p) (d : Int) (x : M.V d),
    stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ d x → M.V d
  decompC : ∀ (i : Fin p) (d : Int) (x : M.V d),
    stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ d x → ∀ j : Fin (rank i), A.V (d - genDeg i j)
  decompY_mem : ∀ (i : Fin p) (d : Int) (x : M.V d) (hx : stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ d x),
    stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d (decompY i d x hx)
  decomp_eq : ∀ (i : Fin p) (d : Int) (x : M.V d) (hx : stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ d x),
    x = M.add (decompY i d x hx)
      (finSum M.toGradedVect (fun j =>
        (Int.sub_add_cancel d (genDeg i j)) ▸ M.act (decompC i d x hx j) (gen i j)))
  decomp_uniq : ∀ (i : Fin p) (d : Int) (y₁ y₂ : M.V d)
    (c₁ c₂ : ∀ j : Fin (rank i), A.V (d - genDeg i j)),
    stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d y₁ →
    stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d y₂ →
    M.add y₁ (finSum M.toGradedVect (fun j =>
      (Int.sub_add_cancel d (genDeg i j)) ▸ M.act (c₁ j) (gen i j))) =
    M.add y₂ (finSum M.toGradedVect (fun j =>
      (Int.sub_add_cancel d (genDeg i j)) ▸ M.act (c₂ j) (gen i j))) →
    y₁ = y₂ ∧ ∀ j, c₁ j = c₂ j

/-- `M` admits a finite semi-free filtration of length `p`. -/
def IsFiniteSemiFreeLen {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (p : Nat) : Prop :=
  Nonempty (SemiFreeFiltration M p)

/-- `M` is finite semi-free over `A`. -/
def IsFiniteSemiFree {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) : Prop :=
  ∃ p : Nat, IsFiniteSemiFreeLen M p

/-- Universal property expressing that a graded left `A`-module `B` is isomorphic to
a free graded left `A`-module `A ⊗_k V` for a graded `k`-vector space `V`. -/
structure IsTensorFree {k : Type} [Field k] (A : DGAlg k) (B : DGMod A) where
  V : GradedVect k
  t : ∀ {p q : Int}, A.V p → V.V q → B.V (p + q)
  t_add_left : ∀ {p q : Int} (a₁ a₂ : A.V p) (v : V.V q),
    t (A.add a₁ a₂) v = B.add (t a₁ v) (t a₂ v)
  t_add_right : ∀ {p q : Int} (a : A.V p) (v₁ v₂ : V.V q),
    t a (V.add v₁ v₂) = B.add (t a v₁) (t a v₂)
  t_smul_left : ∀ {p q : Int} (c : k) (a : A.V p) (v : V.V q),
    t (A.smul c a) v = B.smul c (t a v)
  t_smul_right : ∀ {p q : Int} (c : k) (a : A.V p) (v : V.V q),
    t a (V.smul c v) = B.smul c (t a v)
  t_act : ∀ {p q r : Int} (a : A.V p) (b : A.V q) (v : V.V r),
    (Int.add_assoc p q r) ▸ t (A.mul a b) v = B.act a (t b v)
  lift : ∀ (W : GradedVect k) (φ : ∀ {p q : Int}, A.V p → V.V q → W.V (p + q)),
    (∀ {p q : Int} (a₁ a₂ : A.V p) (v : V.V q), φ (A.add a₁ a₂) v = W.add (φ a₁ v) (φ a₂ v)) →
    (∀ {p q : Int} (a : A.V p) (v₁ v₂ : V.V q), φ a (V.add v₁ v₂) = W.add (φ a v₁) (φ a v₂)) →
    (∀ {p q : Int} (c : k) (a : A.V p) (v : V.V q), φ (A.smul c a) v = W.smul c (φ a v)) →
    (∀ {p q : Int} (c : k) (a : A.V p) (v : V.V q), φ a (V.smul c v) = W.smul c (φ a v)) →
    ∀ {d : Int}, B.V d → W.V d
  lift_add : ∀ (W : GradedVect k) (φ : ∀ {p q : Int}, A.V p → V.V q → W.V (p + q))
    h₁ h₂ h₃ h₄ {d : Int} (x y : B.V d),
    lift W φ h₁ h₂ h₃ h₄ (B.add x y) = W.add (lift W φ h₁ h₂ h₃ h₄ x) (lift W φ h₁ h₂ h₃ h₄ y)
  lift_smul : ∀ (W : GradedVect k) (φ : ∀ {p q : Int}, A.V p → V.V q → W.V (p + q))
    h₁ h₂ h₃ h₄ {d : Int} (c : k) (x : B.V d),
    lift W φ h₁ h₂ h₃ h₄ (B.smul c x) = W.smul c (lift W φ h₁ h₂ h₃ h₄ x)
  lift_t : ∀ (W : GradedVect k) (φ : ∀ {p q : Int}, A.V p → V.V q → W.V (p + q))
    h₁ h₂ h₃ h₄ {p q : Int} (a : A.V p) (v : V.V q),
    lift W φ h₁ h₂ h₃ h₄ (t a v) = φ a v
  lift_uniq : ∀ (W : GradedVect k) (g₁ g₂ : ∀ {d : Int}, B.V d → W.V d),
    (∀ {d : Int} (x y : B.V d), g₁ (B.add x y) = W.add (g₁ x) (g₁ y)) →
    (∀ {d : Int} (c : k) (x : B.V d), g₁ (B.smul c x) = W.smul c (g₁ x)) →
    (∀ {d : Int} (x y : B.V d), g₂ (B.add x y) = W.add (g₂ x) (g₂ y)) →
    (∀ {d : Int} (c : k) (x : B.V d), g₂ (B.smul c x) = W.smul c (g₂ x)) →
    (∀ {p q : Int} (a : A.V p) (v : V.V q), g₁ (t a v) = g₂ (t a v)) →
    ∀ {d : Int} (x : B.V d), g₁ x = g₂ x

/-- A bar resolution of a DG-`A`-module `M`: a left-free graded `A`-module `B`
with augmentation `eps : B → M`, `k`-linear section `iota`, contracting homotopy `s`,
and an increasing bar filtration `barStage`. -/
structure BarResolution {k : Type} [Field k] (A : DGAlg k) (M : DGMod A) where
  B : DGMod A
  eps : DGModHom B M
  iota : ∀ {d : Int}, M.V d → B.V d
  iota_add : ∀ {d : Int} (x y : M.V d), iota (M.add x y) = B.add (iota x) (iota y)
  iota_smul : ∀ {d : Int} (c : k) (x : M.V d), iota (M.smul c x) = B.smul c (iota x)
  eps_iota : ∀ {d : Int} (x : M.V d), eps.f (iota x) = x
  s : ∀ {d : Int}, B.V d → B.V (d - 1)
  s_add : ∀ {d : Int} (x y : B.V d), s (B.add x y) = B.add (s x) (s y)
  s_smul : ∀ {d : Int} (c : k) (x : B.V d), s (B.smul c x) = B.smul c (s x)
  eps_s : ∀ {d : Int} (x : B.V d), eps.f (s x) = M.zero
  contracting : ∀ {d : Int} (x : B.V d),
    B.add ((by omega : (d - 1) + 1 = d) ▸ B.d (s x))
      ((by omega : (d + 1) - 1 = d) ▸ s (B.d x)) =
      B.add x (B.neg (iota (eps.f x)))
  barStage : Nat → ∀ d : Int, B.V d → Prop
  barStage_zero_mem : ∀ n d, barStage n d B.zero
  barStage_add : ∀ n d x y, barStage n d x → barStage n d y → barStage n d (B.add x y)
  barStage_neg : ∀ n d x, barStage n d x → barStage n d (B.neg x)
  barStage_smul : ∀ n d c x, barStage n d x → barStage n d (B.smul c x)
  barStage_act : ∀ n {q d} (a : A.V q) (x : B.V d),
    barStage n d x → barStage n (q + d) (B.act a x)
  barStage_d : ∀ n {d} (x : B.V d), barStage n d x → barStage n (d + 1) (B.d x)
  barStage_mono : ∀ n d x, barStage n d x → barStage (n + 1) d x
  iota_mem_zero : ∀ {d : Int} (x : M.V d), barStage 0 d (iota x)
  s_mem_succ : ∀ n {d : Int} (x : B.V d), barStage n d x → barStage (n + 1) (d - 1) (s x)
  tensorFree : IsTensorFree A B

/-- A DG-module `M` is finite-dimensional and concentrated in degree `0`. -/
def IsFinDimDegZero {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) : Prop :=
  (∀ d : Int, d ≠ 0 → ∀ x : M.V d, x = M.zero) ∧
  ∃ (n : Nat) (toCoord : M.V 0 → Fin n → k) (ofCoord : (Fin n → k) → M.V 0),
    (∀ x y i, toCoord (M.add x y) i = toCoord x i + toCoord y i) ∧
    (∀ c x i, toCoord (M.smul c x) i = c * toCoord x i) ∧
    (∀ x, ofCoord (toCoord x) = x) ∧
    (∀ v, toCoord (ofCoord v) = v)

/-- The proper, finite-dimensional, non-smooth DG-algebra `k[ε]/(ε²)` concentrated in degree `0`. -/
def dualNumbersAlg (k : Type) [Field k] : DGAlg k where
  V d := (d = 0) → k × k
  zero _ := (0, 0)
  add x y h := ((x h).1 + (y h).1, (x h).2 + (y h).2)
  neg x h := (-(x h).1, -(x h).2)
  smul c x h := (c * (x h).1, c * (x h).2)
  add_assoc x y z := funext fun h => Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm x y := funext fun h => Prod.ext (add_comm _ _) (add_comm _ _)
  zero_add x := funext fun h => Prod.ext (zero_add _) (zero_add _)
  add_neg_cancel x := funext fun h => Prod.ext (add_neg_cancel _) (add_neg_cancel _)
  smul_add c x y := funext fun h => Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul a b x := funext fun h => Prod.ext (add_mul _ _ _) (add_mul _ _ _)
  smul_smul a b x := funext fun h => Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_smul x := funext fun h => Prod.ext (one_mul _) (one_mul _)
  one _ := (1, 0)
  mul {p q} x y h :=
    if hp : p = 0 then
      let hq : q = 0 := by omega
      ((x hp).1 * (y hq).1, (x hp).1 * (y hq).2 + (x hp).2 * (y hq).1)
    else (0, 0)
  mul_add_left {p q} a b c := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]
      apply Prod.ext
      · exact add_mul _ _ _
      · dsimp only
        rw [add_mul, add_mul, add_assoc, add_assoc]
        congr 1
        rw [← add_assoc, add_comm ((b hp).1 * _), add_assoc]
    · simp only [dif_neg hp]; exact Prod.ext (zero_add _).symm (zero_add _).symm
  mul_add_right {p q} a b c := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]
      apply Prod.ext
      · exact mul_add _ _ _
      · dsimp only
        rw [mul_add, mul_add, add_assoc, add_assoc]
        congr 1
        rw [← add_assoc, add_comm ((a hp).1 * _), add_assoc]
    · simp only [dif_neg hp]; exact Prod.ext (zero_add _).symm (zero_add _).symm
  mul_smul_left {p q} c a b := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]
      apply Prod.ext
      · exact mul_assoc _ _ _
      · dsimp only; rw [mul_add, mul_assoc, mul_assoc]
    · simp only [dif_neg hp]; exact Prod.ext (mul_zero _).symm (mul_zero _).symm
  mul_smul_right {p q} c a b := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]
      apply Prod.ext
      · dsimp only; rw [← mul_assoc, mul_comm _ c, mul_assoc]
      · dsimp only
        rw [mul_add, ← mul_assoc, mul_comm (a hp).1 c, mul_assoc,
          ← mul_assoc (a hp).2, mul_comm (a hp).2 c, mul_assoc]
    · simp only [dif_neg hp]; exact Prod.ext (mul_zero _).symm (mul_zero _).symm
  mul_assoc {p q r} a b c := funext fun h => by
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k × k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (Int.add_assoc p q r)]
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · have hpq : p + q = 0 := by omega
        simp only [dif_pos hp, dif_pos hpq, dif_pos hq]
        apply Prod.ext
        · exact mul_assoc _ _ _
        · dsimp only; rw [add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc]
      · have hpq : p + q ≠ 0 := by omega
        simp only [dif_pos hp, dif_neg hpq, dif_neg hq, mul_zero, add_zero]
    · by_cases hpq : p + q = 0
      · simp only [dif_neg hp, dif_pos hpq, zero_mul, add_zero]
      · simp only [dif_neg hp, dif_neg hpq]
  one_mul {p} a := funext fun h => by
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k × k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (Int.zero_add p)]
    simp only [↓reduceDIte, one_mul, zero_mul, add_zero]
  mul_one {p} a := funext fun h => by
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k × k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (Int.add_zero p)]
    simp only [dif_pos h, mul_one, mul_zero, zero_add]
  d _ _ := (0, 0)
  d_add _ _ := funext fun _ => Prod.ext (zero_add _).symm (zero_add _).symm
  d_smul _ _ := funext fun _ => Prod.ext (mul_zero _).symm (mul_zero _).symm
  d_sq _ := rfl
  d_one := rfl
  d_mul {p q} a b := funext fun h => by
    dsimp only
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k × k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (by omega : (p + 1) + q = p + q + 1),
      hcast (by omega : p + (q + 1) = p + q + 1)]
    by_cases hp1 : p + 1 = 0
    · have hp : p ≠ 0 := by omega
      simp only [dif_pos hp1, dif_neg hp, zero_mul, add_zero, mul_zero]
    · by_cases hp : p = 0
      · simp only [dif_neg hp1, dif_pos hp, mul_zero, zero_mul, add_zero]
      · simp only [dif_neg hp1, dif_neg hp, mul_zero, add_zero]

/-- The 1-dimensional trivial DG-module `k` over `k[ε]/(ε²)` with `ε · x = 0`. -/
def dualNumbersTrivMod (k : Type) [Field k] : DGMod (dualNumbersAlg k) where
  V d := (d = 0) → k
  zero _ := 0
  add x y h := x h + y h
  neg x h := -(x h)
  smul c x h := c * x h
  add_assoc _ _ _ := funext fun _ => add_assoc _ _ _
  add_comm _ _ := funext fun _ => add_comm _ _
  zero_add _ := funext fun _ => zero_add _
  add_neg_cancel _ := funext fun _ => add_neg_cancel _
  smul_add _ _ _ := funext fun _ => mul_add _ _ _
  add_smul _ _ _ := funext fun _ => add_mul _ _ _
  smul_smul _ _ _ := funext fun _ => mul_assoc _ _ _
  one_smul _ := funext fun _ => one_mul _
  act {p q} a m h :=
    if hp : p = 0 then (a hp).1 * m (by omega) else 0
  act_add_left {p q} a b m := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]; exact add_mul _ _ _
    · simp only [dif_neg hp]; exact (zero_add _).symm
  act_add_right {p q} a m n := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]; exact mul_add _ _ _
    · simp only [dif_neg hp]; exact (zero_add _).symm
  act_smul_left {p q} c a m := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]; exact mul_assoc _ _ _
    · simp only [dif_neg hp]; exact (mul_zero _).symm
  act_smul_right {p q} c a m := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]; rw [← mul_assoc, mul_comm _ c, mul_assoc]
    · simp only [dif_neg hp]; exact (mul_zero _).symm
  act_assoc {p q r} a b m := funext fun h => by
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (Int.add_assoc p q r)]
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · have hpq : p + q = 0 := by omega
        simp only [dualNumbersAlg, dif_pos hp, dif_pos hpq, dif_pos hq]
        exact mul_assoc _ _ _
      · have hpq : p + q ≠ 0 := by omega
        simp only [dif_pos hp, dif_neg hpq, dif_neg hq, mul_zero]
    · by_cases hpq : p + q = 0
      · simp only [dualNumbersAlg, dif_neg hp, dif_pos hpq, zero_mul]
      · simp only [dif_neg hp, dif_neg hpq]
  one_act {p} m := funext fun h => by
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (Int.zero_add p)]; exact one_mul _
  d _ _ := 0
  d_add _ _ := funext fun _ => (zero_add _).symm
  d_smul _ _ := funext fun _ => (mul_zero _).symm
  d_sq _ := rfl
  d_act {p q} a m := funext fun h => by
    dsimp only
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (by omega : (p + 1) + q = p + q + 1),
      hcast (by omega : p + (q + 1) = p + q + 1)]
    by_cases hp1 : p + 1 = 0
    · have hp : p ≠ 0 := by omega
      simp only [dualNumbersAlg, dif_pos hp1, dif_neg hp, zero_mul, mul_zero, add_zero]
    · by_cases hp : p = 0
      · simp only [dif_neg hp1, dif_pos hp, mul_zero, zero_add]
      · simp only [dif_neg hp1, dif_neg hp, mul_zero, add_zero]

/-- The proper, finite-dimensional, non-local DG-algebra `k × k` concentrated in degree `0`. -/
def prodFieldAlg (k : Type) [Field k] : DGAlg k where
  V d := (d = 0) → k × k
  zero _ := (0, 0)
  add x y h := ((x h).1 + (y h).1, (x h).2 + (y h).2)
  neg x h := (-(x h).1, -(x h).2)
  smul c x h := (c * (x h).1, c * (x h).2)
  add_assoc _ _ _ := funext fun _ => Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm _ _ := funext fun _ => Prod.ext (add_comm _ _) (add_comm _ _)
  zero_add _ := funext fun _ => Prod.ext (zero_add _) (zero_add _)
  add_neg_cancel _ := funext fun _ => Prod.ext (add_neg_cancel _) (add_neg_cancel _)
  smul_add _ _ _ := funext fun _ => Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := funext fun _ => Prod.ext (add_mul _ _ _) (add_mul _ _ _)
  smul_smul _ _ _ := funext fun _ => Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_smul _ := funext fun _ => Prod.ext (one_mul _) (one_mul _)
  one _ := (1, 1)
  mul {p q} x y h :=
    if hp : p = 0 then
      let hq : q = 0 := by omega
      ((x hp).1 * (y hq).1, (x hp).2 * (y hq).2)
    else (0, 0)
  mul_add_left {p q} a b c := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]; exact Prod.ext (add_mul _ _ _) (add_mul _ _ _)
    · simp only [dif_neg hp]; exact Prod.ext (zero_add _).symm (zero_add _).symm
  mul_add_right {p q} a b c := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]; exact Prod.ext (mul_add _ _ _) (mul_add _ _ _)
    · simp only [dif_neg hp]; exact Prod.ext (zero_add _).symm (zero_add _).symm
  mul_smul_left {p q} c a b := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]; exact Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
    · simp only [dif_neg hp]; exact Prod.ext (mul_zero _).symm (mul_zero _).symm
  mul_smul_right {p q} c a b := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]
      exact Prod.ext
        (by dsimp only; rw [← mul_assoc, mul_comm (a hp).1 c, mul_assoc])
        (by dsimp only; rw [← mul_assoc, mul_comm (a hp).2 c, mul_assoc])
    · simp only [dif_neg hp]; exact Prod.ext (mul_zero _).symm (mul_zero _).symm
  mul_assoc {p q r} a b c := funext fun h => by
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k × k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (Int.add_assoc p q r)]
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · have hpq : p + q = 0 := by omega
        simp only [dif_pos hp, dif_pos hpq, dif_pos hq]
        exact Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
      · have hpq : p + q ≠ 0 := by omega
        simp only [dif_pos hp, dif_neg hpq, dif_neg hq, mul_zero]
    · by_cases hpq : p + q = 0
      · simp only [dif_neg hp, dif_pos hpq, zero_mul]
      · simp only [dif_neg hp, dif_neg hpq]
  one_mul {p} a := funext fun h => by
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k × k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (Int.zero_add p)]
    exact Prod.ext (one_mul _) (one_mul _)
  mul_one {p} a := funext fun h => by
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k × k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (Int.add_zero p)]
    simp only [dif_pos h]
    exact Prod.ext (mul_one _) (mul_one _)
  d _ _ := (0, 0)
  d_add _ _ := funext fun _ => Prod.ext (zero_add _).symm (zero_add _).symm
  d_smul _ _ := funext fun _ => Prod.ext (mul_zero _).symm (mul_zero _).symm
  d_sq _ := rfl
  d_one := rfl
  d_mul {p q} a b := funext fun h => by
    dsimp only
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k × k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (by omega : (p + 1) + q = p + q + 1),
      hcast (by omega : p + (q + 1) = p + q + 1)]
    by_cases hp1 : p + 1 = 0
    · have hp : p ≠ 0 := by omega
      simp only [dif_pos hp1, dif_neg hp, zero_mul, mul_zero, add_zero]
    · by_cases hp : p = 0
      · simp only [dif_neg hp1, dif_pos hp, mul_zero, zero_add]
      · simp only [dif_neg hp1, dif_neg hp, mul_zero, add_zero]

/-- The 1-dimensional projective (but non-free) DG-module `k × 0` over `k × k`. -/
def prodFieldLeftMod (k : Type) [Field k] : DGMod (prodFieldAlg k) where
  V d := (d = 0) → k
  zero _ := 0
  add x y h := x h + y h
  neg x h := -(x h)
  smul c x h := c * x h
  add_assoc _ _ _ := funext fun _ => add_assoc _ _ _
  add_comm _ _ := funext fun _ => add_comm _ _
  zero_add _ := funext fun _ => zero_add _
  add_neg_cancel _ := funext fun _ => add_neg_cancel _
  smul_add _ _ _ := funext fun _ => mul_add _ _ _
  add_smul _ _ _ := funext fun _ => add_mul _ _ _
  smul_smul _ _ _ := funext fun _ => mul_assoc _ _ _
  one_smul _ := funext fun _ => one_mul _
  act {p q} a m h :=
    if hp : p = 0 then (a hp).1 * m (by omega) else 0
  act_add_left {p q} a b m := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]; exact add_mul _ _ _
    · simp only [dif_neg hp]; exact (zero_add _).symm
  act_add_right {p q} a m n := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]; exact mul_add _ _ _
    · simp only [dif_neg hp]; exact (zero_add _).symm
  act_smul_left {p q} c a m := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]; exact mul_assoc _ _ _
    · simp only [dif_neg hp]; exact (mul_zero _).symm
  act_smul_right {p q} c a m := funext fun h => by
    by_cases hp : p = 0
    · simp only [dif_pos hp]; rw [← mul_assoc, mul_comm _ c, mul_assoc]
    · simp only [dif_neg hp]; exact (mul_zero _).symm
  act_assoc {p q r} a b m := funext fun h => by
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (Int.add_assoc p q r)]
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · have hpq : p + q = 0 := by omega
        simp only [prodFieldAlg, dif_pos hp, dif_pos hpq, dif_pos hq]
        exact mul_assoc _ _ _
      · have hpq : p + q ≠ 0 := by omega
        simp only [dif_pos hp, dif_neg hpq, dif_neg hq, mul_zero]
    · by_cases hpq : p + q = 0
      · simp only [prodFieldAlg, dif_neg hp, dif_pos hpq, zero_mul]
      · simp only [dif_neg hp, dif_neg hpq]
  one_act {p} m := funext fun h => by
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (Int.zero_add p)]; exact one_mul _
  d _ _ := 0
  d_add _ _ := funext fun _ => (zero_add _).symm
  d_smul _ _ := funext fun _ => (mul_zero _).symm
  d_sq _ := rfl
  d_act {p q} a m := funext fun h => by
    dsimp only
    have hcast : ∀ {a b : Int} (e : a = b) (u : (a = 0) → k) (hb : b = 0), (e ▸ u) hb = u (e.trans hb) := fun e _ _ => by cases e; rfl
    rw [hcast (by omega : (p + 1) + q = p + q + 1),
      hcast (by omega : p + (q + 1) = p + q + 1)]
    by_cases hp1 : p + 1 = 0
    · have hp : p ≠ 0 := by omega
      simp only [prodFieldAlg, dif_pos hp1, dif_neg hp, zero_mul, mul_zero, add_zero]
    · by_cases hp : p = 0
      · simp only [dif_neg hp1, dif_pos hp, mul_zero, zero_add]
      · simp only [dif_neg hp1, dif_neg hp, mul_zero, add_zero]

/-- Main theorem for MathOverflow 366928:
1. Every DG-module `M` over any DG-algebra `A` admits a canonical bar resolution `BR`,
   and if `M` has a finite semi-free filtration of length `p`, then `BR.eps` admits a
   DG-`A`-module section landing in the finite bar stage `BR.barStage p`.
2. Over the proper, finite-dimensional, non-smooth DG-algebra `k[ε]/(ε²)`, a
   finite-dimensional degree-`0` DG-module is finite semi-free iff its bar resolution
   admits a DG-module section, with the trivial module `k` witnessing non-smoothness.
3. Over the proper non-local DG-algebra `k × k`, the projective module `k × 0` admits
   a stage-`0` bar section for every bar resolution yet is not finite semi-free. -/
theorem main :
    ∀ (k : Type) [Field k] [DecidableEq k],
      (∀ (A : DGAlg k) (M : DGMod A), Nonempty (BarResolution A M)) ∧
      (∀ (A : DGAlg k) (M : DGMod A) (BR : BarResolution A M) (p : Nat),
        IsFiniteSemiFreeLen M p →
        ∃ σ : DGModHom M BR.B,
          (∀ d (x : M.V d), BR.eps.f (σ.f x) = x) ∧
          (∀ d (x : M.V d), BR.barStage p d (σ.f x))) ∧
      (∀ (M : DGMod (dualNumbersAlg k)),
        IsFinDimDegZero M →
        (IsFiniteSemiFree M ↔
          ∀ (BR : BarResolution (dualNumbersAlg k) M),
            ∃ σ : DGModHom M BR.B, ∀ d (x : M.V d), BR.eps.f (σ.f x) = x)) ∧
      (IsFinDimDegZero (dualNumbersTrivMod k) ∧ ¬ IsFiniteSemiFree (dualNumbersTrivMod k)) ∧
      ((∀ (BR : BarResolution (prodFieldAlg k) (prodFieldLeftMod k)),
          ∃ σ : DGModHom (prodFieldLeftMod k) BR.B,
            (∀ d (x : (prodFieldLeftMod k).V d), BR.eps.f (σ.f x) = x) ∧
            (∀ d (x : (prodFieldLeftMod k).V d), BR.barStage 0 d (σ.f x))) ∧
        ¬ IsFiniteSemiFree (prodFieldLeftMod k)) := by
  sorry

end OMA.S_mo_366928
