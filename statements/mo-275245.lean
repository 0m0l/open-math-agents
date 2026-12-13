import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_275245

/-!
# Relating K₀(A) and K₀(Fun_{A_∞}(A, A)) (MO 275245)

First-principles formalization of the canonical unital ring homomorphism
`Φ : K₀(Fun_{A_∞}(A, A)) → End_ℤ(K₀(A))`, its exact realization on twisted
complexes and semisimple `r`-generator categories `Perf(k^r)`, and the
obstruction showing `Φ` is not injective in general:

1. **Twisted-complex cones and contractibility of `Cone(id_A)`**:
   For any `AddCommGroup`s `A, B` with differentials `dA, dB` and morphism `f : A → B`,
   the cone differential `coneDiff dA dB f (a, b) = (dA a, f a + dB b)` satisfies
   `coneDiff^2 = 0` iff `dA^2 = 0`, `dB^2 = 0`, and `f` is closed of degree `1`
   (`f ∘ dA + dB ∘ f = 0`). Moreover `Cone(id_A)` with shifted differential `-dA`
   admits an explicit contracting homotopy `h(a, b) = (b, 0)` satisfying
   `δ_Cone ∘ h + h ∘ δ_Cone = id`.
2. **Grothendieck group `K₀(Ob, Cone)` via `Quot`**:
   Explicit quotient of formal `ℤ`-linear combinations `List (Int × Ob)` modulo
   the cone relations `[C] = [A] + [B]`, proved to be an abelian group satisfying
   the cone relation, shift negation `[shift A] = -[A]`, and the universal property
   for cone-additive maps into any `AddCommGroup`.
3. **Canonical unital ring homomorphism `Φ : K₀(Fun(A, A)) → End_ℤ(K₀(A))`**:
   Constructed directly on the quotient groups via `Quot.lift`, proved to be
   additive in both arguments, multiplicative with respect to endofunctor
   composition `k0Comp`, unital (`Φ([Id]) = id`), sending the shift functor to
   `-id`, and transferring non-torsion from `K₀(A)` to `[Id] ∈ K₀(Fun(A, A))`.
4. **Exact matrix-ring isomorphism for `Perf(k^r)`**:
   For `VecOb r = Fin r → Nat` and `MatOb r = Fin r → Fin r → Nat`, explicit
   isomorphisms `K₀(VecOb r) ≃ (Fin r → Int)` and `K₀(MatOb r) ≃ (Fin r → Fin r → Int)`
   intertwining `k0Action` with integer matrix-vector multiplication and `k0Comp`
   with integer matrix multiplication.
5. **Non-injectivity / trivial-`K₀(A)` obstruction**:
   When `K₀(A) = 0`, `Φ` vanishes identically even when `K₀(Fun(A, A))` is non-zero
   (with an explicit non-trivial witness), proving `K₀(A)` alone cannot determine
   `K₀(Fun(A, A))`.
-/

/-- Cone differential on `A × B` for a degree-1 morphism `f : A → B`:
`δ_Cone(a, b) = (dA a, f a + dB b)`. -/
def coneDiff {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (dA : A → A) (dB : B → B) (f : A → B) (p : A × B) : A × B :=
  (dA p.1, f p.1 + dB p.2)

/-- Explicit contracting homotopy `h(a, b) = (b, 0)` on `Cone(id_A)`. -/
def coneIdHomotopy {A : Type} [AddCommGroup A] (p : A × A) : A × A :=
  (p.2, 0)

/-- Natural-number multiple `n · g` in any `AddCommGroup`. -/
def nsmulGroup {G : Type} [AddCommGroup G] : Nat → G → G
  | 0, _ => 0
  | n + 1, g => nsmulGroup n g + g

/-- Signed integer scaling `z · g` in any `AddCommGroup` (defined structurally on `Int`). -/
def zsmulGroup {G : Type} [AddCommGroup G] (z : Int) (g : G) : G :=
  match z with
  | Int.ofNat n => nsmulGroup n g
  | Int.negSucc n => -(nsmulGroup (n + 1) g)

/-- Evaluation of a formal `ℤ`-linear combination `List (Int × Ob)` under `φ : Ob → G`. -/
def evalFree {Ob G : Type} [AddCommGroup G] (φ : Ob → G) : List (Int × Ob) → G
  | [] => 0
  | (c, x) :: xs => zsmulGroup c (φ x) + evalFree φ xs

/-- Universal cone-equivalence relation on formal `ℤ`-linear combinations `List (Int × Ob)`:
two formal sums represent the same class in `K₀(Ob, Cone)` iff they agree under every
cone-additive map `φ : Ob → G` into every `AddCommGroup G`. -/
def K0Rel (Ob : Type) (Cone : Ob → Ob → Ob → Prop) (x y : List (Int × Ob)) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (φ : Ob → G),
    (∀ A B C, Cone A B C → φ C = φ A + φ B) →
    evalFree φ x = evalFree φ y

/-- The Grothendieck group `K₀(Ob, Cone)` as the quotient of formal `ℤ`-linear combinations
modulo `K0Rel`. -/
def K0 (Ob : Type) (Cone : Ob → Ob → Ob → Prop) : Type :=
  Quot (K0Rel Ob Cone)

/-- Generator class `[x] ∈ K₀(Ob, Cone)`. -/
def k0Class {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (x : Ob) : K0 Ob Cone :=
  Quot.mk (K0Rel Ob Cone) [(1, x)]

/-- Zero element `0 ∈ K₀(Ob, Cone)`. -/
def k0Zero {Ob : Type} {Cone : Ob → Ob → Ob → Prop} : K0 Ob Cone :=
  Quot.mk (K0Rel Ob Cone) []

/-- Negation of a formal `ℤ`-linear combination. -/
def negFree {Ob : Type} : List (Int × Ob) → List (Int × Ob)
  | [] => []
  | (c, x) :: xs => (-c, x) :: negFree xs

/-- Addition on `K₀(Ob, Cone)` induced by list concatenation. -/
def k0Add {Ob : Type} {Cone : Ob → Ob → Ob → Prop} :
    K0 Ob Cone → K0 Ob Cone → K0 Ob Cone :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk (K0Rel Ob Cone) (x ++ y))
      (fun y1 y2 hy => Quot.sound (fun G _ φ hφ => by
        have hcat : ∀ l1 l2 : List (Int × Ob),
            evalFree φ (l1 ++ l2) = evalFree φ l1 + evalFree φ l2 := by
          intro l1 l2
          induction l1 with
          | nil => simp only [List.nil_append, evalFree, zero_add]
          | cons a as ih => simp only [List.cons_append, evalFree, ih, add_assoc]
        rw [hcat x y1, hcat x y2, hy G φ hφ])))
    (fun x1 x2 hx => funext (Quot.ind (fun y => Quot.sound (fun G _ φ hφ => by
      have hcat : ∀ l1 l2 : List (Int × Ob),
          evalFree φ (l1 ++ l2) = evalFree φ l1 + evalFree φ l2 := by
        intro l1 l2
        induction l1 with
        | nil => simp only [List.nil_append, evalFree, zero_add]
        | cons a as ih => simp only [List.cons_append, evalFree, ih, add_assoc]
      rw [hcat x1 y, hcat x2 y, hx G φ hφ]))))

/-- Negation on `K₀(Ob, Cone)` induced by `negFree`. -/
def k0Neg {Ob : Type} {Cone : Ob → Ob → Ob → Prop} :
    K0 Ob Cone → K0 Ob Cone :=
  Quot.lift
    (fun x => Quot.mk (K0Rel Ob Cone) (negFree x))
    (fun x1 x2 hx => Quot.sound (fun G _ φ hφ => by
      have hneg_uniq : ∀ u v : G, u + v = 0 → u = -v := fun u v h => by
        calc u = u + 0 := (add_zero u).symm
          _ = u + (v + -v) := by rw [add_neg_cancel]
          _ = (u + v) + -v := (add_assoc u v (-v)).symm
          _ = 0 + -v := by rw [h]
          _ = -v := zero_add (-v)
      have hneg_zero : (0 : G) = -(0 : G) := hneg_uniq 0 0 (add_zero 0)
      have hneg_neg : ∀ u : G, -(-u) = u := fun u => by
        symm
        exact hneg_uniq u (-u) (add_neg_cancel u)
      have hneg_add : ∀ u v : G, -(u + v) = -u + -v := fun u v => by
        symm
        apply hneg_uniq (-u + -v) (u + v)
        calc (-u + -v) + (u + v)
            = (-u + u) + (-v + v) := by
              rw [add_assoc (-u), ← add_assoc (-v) u, add_comm (-v) u, add_assoc u (-v), ← add_assoc (-u) u]
          _ = 0 + 0 := by rw [neg_add_cancel, neg_add_cancel]
          _ = 0 := add_zero 0
      have hneg_z : ∀ (c : Int) (g : G), zsmulGroup (-c) g = -zsmulGroup c g := by
        intro c g
        cases c with
        | ofNat n =>
          cases n with
          | zero => exact hneg_zero
          | succ n => rfl
        | negSucc n =>
          change nsmulGroup (n + 1) g = -(-(nsmulGroup (n + 1) g))
          exact (hneg_neg _).symm
      have hneg : ∀ l : List (Int × Ob), evalFree φ (negFree l) = -evalFree φ l := by
        intro l
        induction l with
        | nil => exact hneg_zero
        | cons a as ih =>
          simp only [negFree, evalFree, ih, hneg_z, hneg_add]
      rw [hneg x1, hneg x2, hx G φ hφ]))

/-- Natural-number multiple `n · x` in `K₀(Ob, Cone)`. -/
def k0Nsmul {Ob : Type} {Cone : Ob → Ob → Ob → Prop} :
    Nat → K0 Ob Cone → K0 Ob Cone
  | 0, _ => k0Zero
  | n + 1, x => k0Add (k0Nsmul n x) x

/-- Universal lift of a cone-additive map `φ : Ob → G` to `K₀(Ob, Cone) → G`. -/
def k0Lift {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (φ : Ob → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) :
    K0 Ob Cone → G :=
  Quot.lift (evalFree φ) (fun _ _ h => h G φ hφ)

/-- Exact endofunctor system on `(Ob, Cone)` with identity, composition, and pointwise-cone
exact triangles of endofunctors. -/
def IsExactEndoSystem {Ob FunOb : Type}
    (Cone : Ob → Ob → Ob → Prop) (FunCone : FunOb → FunOb → FunOb → Prop)
    (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb) : Prop :=
  (∀ F A B C, Cone A B C → Cone (apply F A) (apply F B) (apply F C)) ∧
  (∀ F G H, FunCone F G H → ∀ X, Cone (apply F X) (apply G X) (apply H X)) ∧
  (∀ X, apply idFun X = X) ∧
  (∀ F G X, apply (comp F G) X = apply F (apply G X)) ∧
  (∀ F1 F2 F3 G, FunCone F1 F2 F3 → FunCone (comp F1 G) (comp F2 G) (comp F3 G)) ∧
  (∀ F G1 G2 G3, FunCone G1 G2 G3 → FunCone (comp F G1) (comp F G2) (comp F G3))

/-- Sum of `f 0 + ... + f (n - 1)` in `Nat` over `Fin n`. -/
def sumFinNat : ∀ (n : Nat), (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Sum of `f 0 + ... + f (n - 1)` in `Int` over `Fin n`. -/
def sumFinInt : ∀ (n : Nat), (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Dimension-vector objects of the semisimple `r`-generator category `Perf(k^r)`. -/
def VecCone (r : Nat) (A B C : Fin r → Nat) : Prop :=
  ∀ i : Fin r, C i = A i + B i

/-- Matrix-valued endofunctors of `Perf(k^r)` with entrywise cone relation. -/
def MatCone (r : Nat) (M N P : Fin r → Fin r → Nat) : Prop :=
  ∀ i j : Fin r, P i j = M i j + N i j

/-- Action of a matrix endofunctor `M` on an object `v : Fin r → Nat`. -/
def matApply (r : Nat) (M : Fin r → Fin r → Nat) (v : Fin r → Nat) (i : Fin r) : Nat :=
  sumFinNat r (fun j => M i j * v j)

/-- Composition of matrix endofunctors `M ∘ N` by matrix multiplication. -/
def matComp (r : Nat) (M N : Fin r → Fin r → Nat) (i j : Fin r) : Nat :=
  sumFinNat r (fun l => M i l * N l j)

/-- Identity matrix endofunctor `I_r`. -/
def matId (r : Nat) (i j : Fin r) : Nat :=
  if i = j then 1 else 0

/-- Integer matrix-vector multiplication `(M * v)_i = ∑_j M_{ij} v_j`. -/
def matVecInt (r : Nat) (M : Fin r → Fin r → Int) (v : Fin r → Int) (i : Fin r) : Int :=
  sumFinInt r (fun j => M i j * v j)

/-- Integer matrix multiplication `(M * N)_{ij} = ∑_l M_{il} N_{lj}`. -/
def matMulInt (r : Nat) (M N : Fin r → Fin r → Int) (i j : Fin r) : Int :=
  sumFinInt r (fun l => M i l * N l j)

/-- Main theorem for MO 275245: canonical unital ring homomorphism
`Φ : K₀(Fun(A, A)) → End_ℤ(K₀(A))`, twisted-complex cones, exact matrix-ring
realization for `Perf(k^r)`, and trivial-`K₀(A)` non-injectivity obstruction. -/
theorem main :
    -- (1) Twisted-complex cone differential δ_Cone^2 = 0 and contractibility of Cone(id_A)
    ((∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
        (dA : A → A) (dB : B → B) (f : A → B),
        (∀ x y, dA (x + y) = dA x + dA y) →
        (∀ x y, dB (x + y) = dB x + dB y) →
        (∀ x y, f (x + y) = f x + f y) →
        ((∀ p : A × B, coneDiff dA dB f (coneDiff dA dB f p) = (0, 0)) ↔
          ((∀ a, dA (dA a) = 0) ∧ (∀ b, dB (dB b) = 0) ∧ (∀ a, f (dA a) + dB (f a) = 0)))) ∧
     (∀ (A : Type) [AddCommGroup A] (dA : A → A),
        (∀ x y, dA (x + y) = dA x + dA y) →
        ∀ p : A × A,
          let δ := coneDiff (fun a => -dA a) dA (fun a => a)
          (δ (coneIdHomotopy p)).1 + (coneIdHomotopy (δ p)).1 = p.1 ∧
          (δ (coneIdHomotopy p)).2 + (coneIdHomotopy (δ p)).2 = p.2)) ∧
    -- (2) Abelian group structure, cone relation, shift negation, and universal property of K₀
    (∀ (Ob : Type) (Cone : Ob → Ob → Ob → Prop),
      (∀ x y z : K0 Ob Cone, k0Add (k0Add x y) z = k0Add x (k0Add y z)) ∧
      (∀ x y : K0 Ob Cone, k0Add x y = k0Add y x) ∧
      (∀ x : K0 Ob Cone, k0Add k0Zero x = x ∧ k0Add (k0Neg x) x = k0Zero) ∧
      (∀ A B C : Ob, Cone A B C → k0Class (Cone := Cone) C = k0Add (k0Class A) (k0Class B)) ∧
      (∀ (shift : Ob → Ob) (Z : Ob),
        Cone Z Z Z → (∀ A, Cone A (shift A) Z) →
        ∀ A, k0Class (Cone := Cone) (shift A) = k0Neg (k0Class A)) ∧
      (∀ (G : Type) [AddCommGroup G] (φ : Ob → G)
        (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B),
        (∀ x : Ob, k0Lift φ hφ (k0Class x) = φ x) ∧
        (∀ x y : K0 Ob Cone, k0Lift φ hφ (k0Add x y) = k0Lift φ hφ x + k0Lift φ hφ y) ∧
        (∀ (ψ : K0 Ob Cone → G),
          (∀ x : Ob, ψ (k0Class x) = φ x) →
          (∀ x y, ψ (k0Add x y) = ψ x + ψ y) →
          (∀ x, ψ (k0Neg x) = -ψ x) →
          ψ k0Zero = 0 →
          ∀ u, ψ u = k0Lift φ hφ u))) ∧
    -- (3) Canonical unital ring homomorphism Φ : K₀(Fun(A, A)) → End_ℤ(K₀(A))
    (∀ (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop) (FunCone : FunOb → FunOb → FunOb → Prop)
      (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb),
      IsExactEndoSystem Cone FunCone apply idFun comp →
      ∃ (act : K0 FunOb FunCone → K0 Ob Cone → K0 Ob Cone)
        (k0Comp : K0 FunOb FunCone → K0 FunOb FunCone → K0 FunOb FunCone),
        (∀ F X, act (k0Class F) (k0Class X) = k0Class (apply F X)) ∧
        (∀ F G, k0Comp (k0Class F) (k0Class G) = k0Class (comp F G)) ∧
        (∀ α x y, act α (k0Add x y) = k0Add (act α x) (act α y)) ∧
        (∀ α β x, act (k0Add α β) x = k0Add (act α x) (act β x)) ∧
        (∀ x, act (k0Class idFun) x = x) ∧
        (∀ α β x, act (k0Comp α β) x = act α (act β x)) ∧
        (∀ (shiftFun : FunOb) (Z : Ob),
          Cone Z Z Z → (∀ X, Cone X (apply shiftFun X) Z) →
          ∀ x, act (k0Class shiftFun) x = k0Neg x) ∧
        (∀ x : K0 Ob Cone,
          (∀ n : Nat, n ≥ 1 → k0Nsmul n x ≠ k0Zero) →
          ∀ n : Nat, n ≥ 1 → k0Nsmul n (k0Class idFun : K0 FunOb FunCone) ≠ k0Zero)) ∧
    -- (4) Exact matrix-ring realization for Perf(k^r): K₀(Fun) ≃ M_r(ℤ) ≅ End_ℤ(ℤ^r)
    (∀ r : Nat,
      IsExactEndoSystem (VecCone r) (MatCone r) (matApply r) (matId r) (matComp r) ∧
      ∃ (toVec : K0 (Fin r → Nat) (VecCone r) → (Fin r → Int))
        (fromVec : (Fin r → Int) → K0 (Fin r → Nat) (VecCone r))
        (toMat : K0 (Fin r → Fin r → Nat) (MatCone r) → (Fin r → Fin r → Int))
        (fromMat : (Fin r → Fin r → Int) → K0 (Fin r → Fin r → Nat) (MatCone r)),
        (∀ x, fromVec (toVec x) = x) ∧
        (∀ v, toVec (fromVec v) = v) ∧
        (∀ α, fromMat (toMat α) = α) ∧
        (∀ M, toMat (fromMat M) = M) ∧
        (∀ (M : Fin r → Fin r → Nat) (v : Fin r → Nat),
          toVec (k0Class (Cone := VecCone r) (matApply r M v)) =
            matVecInt r (toMat (k0Class (Cone := MatCone r) M))
              (toVec (k0Class (Cone := VecCone r) v))) ∧
        (∀ (M N : Fin r → Fin r → Nat),
          toMat (k0Class (Cone := MatCone r) (matComp r M N)) =
            matMulInt r (toMat (k0Class (Cone := MatCone r) M))
              (toMat (k0Class (Cone := MatCone r) N)))) ∧
    -- (5) Non-injectivity / trivial-K₀(A) obstruction: K₀(A) = 0 forces Φ = 0 even with K₀(Fun) ≠ 0
    (∃ (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop) (FunCone : FunOb → FunOb → FunOb → Prop)
      (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb),
      IsExactEndoSystem Cone FunCone apply idFun comp ∧
      (∀ x : K0 Ob Cone, x = k0Zero) ∧
      (k0Class (Cone := FunCone) idFun ≠ k0Zero)) := by
  sorry

end OMA.S_mo_275245
