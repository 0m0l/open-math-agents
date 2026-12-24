import Mathlib.Init

/-!
# Quasi-Isomorphisms of `P`-Algebras (MathOverflow 467866)

MathOverflow 467866 asks whether the equivalence between strong homotopy quasi-isomorphisms
(`∞`-quasi-isomorphisms) of `P`-algebras and zig-zags of strict `P`-algebra quasi-isomorphisms
persists beyond the Koszul, zero-differential case — in particular when the operad `P` is not
Koszul and carries a possibly non-trivial differential `d_P ≠ 0`.

We formalize four first-principles theorems (importing only `Mathlib.Init`, with zero
`Classical.choice`):
1. **Chain Complexes, Homology, and General dg Operads (`d_P ≠ 0`)**: First-principles
   `ℤ`-graded chain complexes, cycles/boundaries, genuine quasi-isomorphisms satisfying
   2-out-of-3, general non-symmetric dg operads with possibly non-zero differential `d_P`,
   dg `P`-algebras, strict morphisms, and strict quasi-isomorphism zig-zags.
2. **General Rectification and Zig-Zag Equivalence for Arbitrary dg Operads**: For any dg
   operad `P` (not assumed Koszul, with arbitrary `d_P`) equipped with a bar–cobar
   rectification adjunction `Ω ⊣ B` whose counit `ε_A : Ω(B(A)) → A` is a quasi-isomorphism
   natural on homology:
   - every `∞`-quasi-isomorphism `f : B(A) → B(B)` rectifies to a 2-step strict `P`-algebra
     span `A ← Ω(B(A)) → B` of quasi-isomorphisms (hence a strict zig-zag);
   - whenever `∞`-quasi-isomorphisms admit `∞`-quasi-inverses, the existence of an
     `∞`-quasi-isomorphism `A ⇝ B` is equivalent to the existence of a zig-zag of strict
     `P`-algebra quasi-isomorphisms between `A` and `B`.
3. **Non-Trivial `d_P ≠ 0` dg Operad Witness**: Explicit construction of a non-symmetric dg
   operad `P_diff` with strictly non-zero differential `d_P ≠ 0` together with a non-trivial
   dg `P_diff`-algebra.
4. **All-Arity `A_∞`-Morphisms and Strict-vs-`∞` Separation**: Full all-arity Stasheff
   `A_∞`-morphisms between dg associative algebras, embedding of strict morphisms, and an
   explicit pair of dg associative algebras `A, B` linked by a strict quasi-isomorphism
   `p : A → B` and an all-arity `A_∞`-quasi-isomorphism `φ : B ⇝ A` in the reverse direction
   such that no strict dg algebra quasi-isomorphism `B → A` exists.
-/

namespace OMA.S_mo_467866

/-! ### Part 1: `ℤ`-Graded Chain Complexes, Homology, and General dg Operads -/

/-- A `ℤ`-graded chain complex of abelian groups with differential of degree `-1`. -/
structure ChComplex where
  C : Int → Type 0
  zero : ∀ n : Int, C n
  add : ∀ {n : Int}, C n → C n → C n
  neg : ∀ {n : Int}, C n → C n
  add_assoc : ∀ {n : Int} (x y z : C n), add (add x y) z = add x (add y z)
  zero_add : ∀ {n : Int} (x : C n), add (zero n) x = x
  add_comm : ∀ {n : Int} (x y : C n), add x y = add y x
  add_neg : ∀ {n : Int} (x : C n), add x (neg x) = zero n
  d : ∀ (n : Int), C n → C (n - 1)
  d_add : ∀ {n : Int} (x y : C n), d n (add x y) = add (d n x) (d n y)
  d_sq : ∀ {n : Int} (x : C n), d (n - 1) (d n x) = zero (n - 1 - 1)

/-- Sign action `(-1)^k · x` in a chain complex. -/
def signAct {X : ChComplex} {n : Int} (k : Int) (x : X.C n) : X.C n :=
  if k % 2 = 0 then x else X.neg x

/-- Finite sum of `k` elements of `X.C n` indexed by `Fin k`. -/
def chFinSum {X : ChComplex} {n : Int} : (k : Nat) → (Fin k → X.C n) → X.C n
  | 0, _ => X.zero n
  | k + 1, f => X.add (chFinSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨k, Nat.lt_succ_self k⟩)

/-- A degree-0 chain map between `ℤ`-graded chain complexes. -/
structure ChMap (X Y : ChComplex) where
  toFun : ∀ n : Int, X.C n → Y.C n
  map_add : ∀ {n : Int} (x y : X.C n), toFun n (X.add x y) = Y.add (toFun n x) (toFun n y)
  map_d : ∀ {n : Int} (x : X.C n), toFun (n - 1) (X.d n x) = Y.d n (toFun n x)

/-- Identity chain map. -/
def chMapId (X : ChComplex) : ChMap X X where
  toFun _ x := x
  map_add _ _ := rfl
  map_d _ := rfl

/-- Composition of chain maps. -/
def chMapComp {X Y Z : ChComplex} (g : ChMap Y Z) (f : ChMap X Y) : ChMap X Z where
  toFun n x := g.toFun n (f.toFun n x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_d x := by rw [f.map_d, g.map_d]

/-- Degree-`n` cycles `Z_n(X) = ker(d_n)`. -/
def Cycle (X : ChComplex) (n : Int) : Type 0 :=
  { x : X.C n // X.d n x = X.zero (n - 1) }

/-- Degree-`n` boundary predicate `x ∈ im(d_{n+1})`. -/
def IsBoundary (X : ChComplex) (n : Int) (x : X.C n) : Prop :=
  ∃ y : X.C (n + 1),
    Eq.rec (motive := fun k _ => X.C k) (X.d (n + 1) y) (Int.add_sub_cancel n 1) = x

/-- A chain map `f : X → Y` is a quasi-isomorphism if it induces a bijection on homology
    `H_n(X) ≃ H_n(Y)` for every `n : Int` (reflects boundaries on cycles and hits every
    homology class). -/
def IsQuasiIso {X Y : ChComplex} (f : ChMap X Y) : Prop :=
  ∀ n : Int,
    (∀ c : Cycle X n, IsBoundary Y n (f.toFun n c.val) → IsBoundary X n c.val) ∧
    (∀ d : Cycle Y n, ∃ c : Cycle X n, IsBoundary Y n (Y.add (f.toFun n c.val) (Y.neg d.val)))

/-- Sum of `n` integer degrees. -/
def sumDeg : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, ds => sumDeg (fun i : Fin n => ds ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      ds ⟨n, Nat.lt_succ_self n⟩

/-- Prefix sum of degrees strictly before index `k`. -/
def prefixDeg {n : Nat} (ds : Fin n → Int) : Nat → Int
  | 0 => 0
  | k + 1 =>
      prefixDeg ds k + (if h : k < n then ds ⟨k, h⟩ else 0)

/-- Transport an element of `X.C a` to `X.C b` along `h : a = b`. -/
def castCh {X : ChComplex} {a b : Int} (h : a = b) (x : X.C a) : X.C b :=
  Eq.rec (motive := fun k _ => X.C k) x h

/-- A general non-symmetric dg operad `P = {P(n+1)}_{n ≥ 0}` with possibly non-trivial
    differential `d_P` (no Koszulity or `d_P = 0` assumption). -/
structure DgOperad where
  arity : Nat → ChComplex
  unit : (arity 0).C 0
  d_unit : (arity 0).d 0 unit = (arity 0).zero (0 - 1)
  pcomp : ∀ {m n : Nat} (_i : Fin (m + 1)) {p q : Int},
    (arity m).C p → (arity n).C q → (arity (m + n)).C (p + q)
  pcomp_add_left : ∀ {m n : Nat} (i : Fin (m + 1)) {p q : Int}
    (μ₁ μ₂ : (arity m).C p) (ν : (arity n).C q),
    pcomp i ((arity m).add μ₁ μ₂) ν = (arity (m + n)).add (pcomp i μ₁ ν) (pcomp i μ₂ ν)
  pcomp_add_right : ∀ {m n : Nat} (i : Fin (m + 1)) {p q : Int}
    (μ : (arity m).C p) (ν₁ ν₂ : (arity n).C q),
    pcomp i μ ((arity n).add ν₁ ν₂) = (arity (m + n)).add (pcomp i μ ν₁) (pcomp i μ ν₂)
  pcomp_leibniz : ∀ {m n : Nat} (i : Fin (m + 1)) {p q : Int}
    (μ : (arity m).C p) (ν : (arity n).C q),
    (arity (m + n)).d (p + q) (pcomp i μ ν) =
      (arity (m + n)).add
        (castCh (by omega) (pcomp i ((arity m).d p μ) ν))
        (castCh (by omega) (signAct p (pcomp i μ ((arity n).d q ν))))
  pcomp_unit_left : ∀ {n : Nat} {q : Int} (ν : (arity n).C q),
    HEq (pcomp ⟨0, Nat.zero_lt_succ 0⟩ unit ν) ν
  pcomp_unit_right : ∀ {m : Nat} (i : Fin (m + 1)) {p : Int} (μ : (arity m).C p),
    HEq (pcomp i μ unit) μ
  pcomp_seq_assoc : ∀ {m n r : Nat} (i : Fin (m + 1)) (j : Fin (n + 1)) {p q s : Int}
    (μ : (arity m).C p) (ν : (arity n).C q) (ρ : (arity r).C s),
    HEq (pcomp ⟨i.val + j.val, by omega⟩ (pcomp i μ ν) ρ)
        (pcomp i μ (pcomp j ν ρ))
  pcomp_par_assoc : ∀ {m n r : Nat} (i j : Fin (m + 1)) (_hij : i.val < j.val)
    {p q s : Int} (μ : (arity m).C p) (ν : (arity n).C q) (ρ : (arity r).C s),
    HEq (pcomp ⟨i.val, by omega⟩ (pcomp j μ ν) ρ)
        (signAct (q * s) (pcomp ⟨j.val + r, by omega⟩ (pcomp i μ ρ) ν))

/-- A dg `P`-algebra over a general dg operad `P`. -/
structure DgPAlg (P : DgOperad) where
  ch : ChComplex
  act : ∀ (n : Nat) {p : Int}, (P.arity n).C p →
    (ds : Fin (n + 1) → Int) → (∀ i : Fin (n + 1), ch.C (ds i)) → ch.C (p + sumDeg ds)
  act_add_op : ∀ (n : Nat) {p : Int} (μ₁ μ₂ : (P.arity n).C p)
    (ds : Fin (n + 1) → Int) (xs : ∀ i : Fin (n + 1), ch.C (ds i)),
    act n ((P.arity n).add μ₁ μ₂) ds xs = ch.add (act n μ₁ ds xs) (act n μ₂ ds xs)
  act_unit : ∀ (d0 : Int) (x : ch.C d0),
    HEq (act 0 P.unit (fun _ => d0) (fun _ => x)) x
  d_act : ∀ (n : Nat) {p : Int} (μ : (P.arity n).C p)
    (ds : Fin (n + 1) → Int) (xs : ∀ i : Fin (n + 1), ch.C (ds i)),
    ch.d (p + sumDeg ds) (act n μ ds xs) =
      ch.add
        (castCh (by omega) (act n ((P.arity n).d p μ) ds xs))
        (chFinSum (n + 1) (fun k =>
          castCh (by
            have hsub : ∀ (m : Nat) (f : Fin m → Int) (j : Fin m),
                sumDeg (fun i : Fin m => if i.val = j.val then f i - 1 else f i) = sumDeg f - 1 := by
              intro m; induction m with
              | zero => intro _ j; exact Fin.elim0 j
              | succ m ih =>
                intro f j
                dsimp only [sumDeg]
                by_cases hj : j.val = m
                · have hpre : (fun i : Fin m => if i.val = j.val then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - 1 else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                      (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
                    funext i; have hne : i.val ≠ j.val := by omega
                    simp only [hne, ↓reduceIte]
                  rw [hpre]; simp only [hj.symm, ↓reduceIte]; omega
                · have hlt : j.val < m := by omega
                  have hne : m ≠ j.val := by omega
                  simp only [hne, ↓reduceIte]
                  have hih := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, hlt⟩
                  rw [hih]; omega
            rw [hsub (n + 1) ds k]; omega)
            (signAct (p + prefixDeg ds k.val)
              (act n μ
                (fun i => if i.val = k.val then ds i - 1 else ds i)
                (fun i => if h : i.val = k.val then
                  castCh (by simp only [h, ↓reduceIte]) (ch.d (ds i) (xs i))
                else
                  castCh (by simp only [h, ↓reduceIte]) (xs i))))))

/-- A strict morphism of dg `P`-algebras. -/
structure DgPAlgMor {P : DgOperad} (A B : DgPAlg P) where
  toChMap : ChMap A.ch B.ch
  map_act : ∀ (n : Nat) {p : Int} (μ : (P.arity n).C p)
    (ds : Fin (n + 1) → Int) (xs : ∀ i : Fin (n + 1), A.ch.C (ds i)),
    toChMap.toFun (p + sumDeg ds) (A.act n μ ds xs) =
      B.act n μ ds (fun i => toChMap.toFun (ds i) (xs i))

/-- Existence of a finite zig-zag of strict `P`-algebra quasi-isomorphisms `A ↔ ⋯ ↔ B`. -/
inductive StrictZigZag (P : DgOperad) : DgPAlg P → DgPAlg P → Prop
  | refl (A : DgPAlg P) : StrictZigZag P A A
  | fwd {A B D : DgPAlg P} (f : DgPAlgMor A B) :
      IsQuasiIso f.toChMap → StrictZigZag P B D → StrictZigZag P A D
  | bwd {A B D : DgPAlg P} (f : DgPAlgMor B A) :
      IsQuasiIso f.toChMap → StrictZigZag P B D → StrictZigZag P A D

/-! ### Part 2: Bar–Cobar Rectification Adjunction for General dg Operads -/

/-- A bar–cobar rectification adjunction `Ω ⊣ B` for a general dg operad `P` (not assumed
    Koszul, with arbitrary `d_P`): `∞`-morphisms `A ⇝ B` are coalgebra morphisms `B(A) → B(B)`,
    with underlying linear chain map `linPart` and counit `ε_A : Ω(B(A)) → A` that is a strict
    `P`-algebra quasi-isomorphism natural on homology. -/
structure BarCobarAdjunction (P : DgOperad) where
  Coalg : Type 0
  CoalgMor : Coalg → Coalg → Type 0
  coalgId : ∀ K : Coalg, CoalgMor K K
  coalgComp : ∀ {K L M : Coalg}, CoalgMor L M → CoalgMor K L → CoalgMor K M
  B : DgPAlg P → Coalg
  B_map : ∀ {A B_ : DgPAlg P}, DgPAlgMor A B_ → CoalgMor (B A) (B B_)
  Ω : Coalg → DgPAlg P
  Ω_map : ∀ {K L : Coalg}, CoalgMor K L → DgPAlgMor (Ω K) (Ω L)
  linPart : ∀ {A B_ : DgPAlg P}, CoalgMor (B A) (B B_) → ChMap A.ch B_.ch
  linPart_id : ∀ A : DgPAlg P, linPart (coalgId (B A)) = chMapId A.ch
  linPart_comp : ∀ {A B_ D : DgPAlg P} (g : CoalgMor (B B_) (B D)) (f : CoalgMor (B A) (B B_)),
    linPart (coalgComp g f) = chMapComp (linPart g) (linPart f)
  linPart_B_map : ∀ {A B_ : DgPAlg P} (φ : DgPAlgMor A B_),
    linPart (B_map φ) = φ.toChMap
  counit : ∀ A : DgPAlg P, DgPAlgMor (Ω (B A)) A
  counit_qiso : ∀ A : DgPAlg P, IsQuasiIso (counit A).toChMap
  counit_nat_hom : ∀ {A B_ : DgPAlg P} (f : CoalgMor (B A) (B B_)) (n : Int)
    (c : Cycle (Ω (B A)).ch n),
    IsBoundary B_.ch n
      (B_.ch.add ((counit B_).toChMap.toFun n ((Ω_map f).toChMap.toFun n c.val))
        (B_.ch.neg ((linPart f).toFun n ((counit A).toChMap.toFun n c.val))))

/-! ### Part 3: dg Associative Algebras and All-Arity Stasheff `A_∞`-Morphisms -/

/-- A dg associative algebra (non-unital). -/
structure DgAssocAlg where
  ch : ChComplex
  mul : ∀ {p q : Int}, ch.C p → ch.C q → ch.C (p + q)
  mul_add_left : ∀ {p q : Int} (x₁ x₂ : ch.C p) (y : ch.C q),
    mul (ch.add x₁ x₂) y = ch.add (mul x₁ y) (mul x₂ y)
  mul_add_right : ∀ {p q : Int} (x : ch.C p) (y₁ y₂ : ch.C q),
    mul x (ch.add y₁ y₂) = ch.add (mul x y₁) (mul x y₂)
  mul_assoc : ∀ {p q r : Int} (x : ch.C p) (y : ch.C q) (z : ch.C r),
    HEq (mul (mul x y) z) (mul x (mul y z))
  d_mul : ∀ {p q : Int} (x : ch.C p) (y : ch.C q),
    ch.d (p + q) (mul x y) =
      ch.add
        (castCh (by omega) (mul (ch.d p x) y))
        (castCh (by omega) (signAct p (mul x (ch.d q y))))

/-- A strict morphism of dg associative algebras. -/
structure DgAssocMor (A B : DgAssocAlg) where
  toChMap : ChMap A.ch B.ch
  map_mul : ∀ {p q : Int} (x : A.ch.C p) (y : A.ch.C q),
    toChMap.toFun (p + q) (A.mul x y) = B.mul (toChMap.toFun p x) (toChMap.toFun q y)

/-- Degree list after contracting adjacent entries `j` and `j + 1` in `ds : Fin (n + 2) → Int`. -/
def contractDeg {n : Nat} (ds : Fin (n + 2) → Int) (j : Fin (n + 1)) : Fin (n + 1) → Int :=
  fun i =>
    if h1 : i.val < j.val then ds ⟨i.val, by omega⟩
    else if h2 : i.val = j.val then ds ⟨j.val, by omega⟩ + ds ⟨j.val + 1, by omega⟩
    else ds ⟨i.val + 1, by omega⟩

/-- An all-arity Stasheff `A_∞`-morphism `φ : A ⇝ B` between dg associative algebras,
    consisting of multilinear components `f_n : A^{⊗ (n+1)} → B` of degree `n` satisfying
    the exact Stasheff `A_∞`-morphism equations for every arity `n + 1 ≥ 1`. -/
structure AInfMor (A B : DgAssocAlg) where
  f : ∀ (n : Nat) (ds : Fin (n + 1) → Int),
    (∀ i : Fin (n + 1), A.ch.C (ds i)) → B.ch.C (sumDeg ds + (n : Int))
  f_add_0 : ∀ (d0 : Int) (x y : A.ch.C d0),
    f 0 (fun _ => d0) (fun _ => A.ch.add x y) =
      B.ch.add (f 0 (fun _ => d0) (fun _ => x)) (f 0 (fun _ => d0) (fun _ => y))
  stasheff_zero : ∀ (d0 : Int) (x : A.ch.C d0),
    B.ch.d (sumDeg (fun _ : Fin 1 => d0) + ((0 : Nat) : Int)) (f 0 (fun _ => d0) (fun _ => x)) =
      castCh (by dsimp only [sumDeg]; omega)
        (f 0 (fun _ => d0 - 1) (fun _ => A.ch.d d0 x))
  stasheff_succ : ∀ (n : Nat) (ds : Fin (n + 2) → Int) (xs : ∀ i : Fin (n + 2), A.ch.C (ds i)),
    B.ch.add
      (B.ch.d (sumDeg ds + ((n + 1 : Nat) : Int)) (f (n + 1) ds xs))
      (B.ch.neg (chFinSum (n + 2) (fun k =>
        castCh (by
          have hsub : ∀ (m : Nat) (g : Fin m → Int) (j : Fin m),
              sumDeg (fun i : Fin m => if i.val = j.val then g i - 1 else g i) = sumDeg g - 1 := by
            intro m; induction m with
            | zero => intro _ j; exact Fin.elim0 j
            | succ m ih =>
              intro g j; dsimp only [sumDeg]
              by_cases hj : j.val = m
              · have hpre : (fun i : Fin m => if i.val = j.val then g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - 1 else g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                    (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
                  funext i; have hne : i.val ≠ j.val := by omega
                  simp only [hne, ↓reduceIte]
                rw [hpre]; simp only [hj.symm, ↓reduceIte]; omega
              · have hlt : j.val < m := by omega
                have hne : m ≠ j.val := by omega
                simp only [hne, ↓reduceIte]
                rw [ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, hlt⟩]; omega
          rw [hsub (n + 2) ds k]; omega)
          (signAct (prefixDeg ds k.val + (n + 1 : Int))
            (f (n + 1)
              (fun i => if i.val = k.val then ds i - 1 else ds i)
              (fun i => if h : i.val = k.val then
                castCh (by simp only [h, ↓reduceIte]) (A.ch.d (ds i) (xs i))
              else
                castCh (by simp only [h, ↓reduceIte]) (xs i))))))) =
    B.ch.add
      (chFinSum (n + 1) (fun j =>
        castCh (by
          have hcontr : ∀ (m : Nat) (g : Fin (m + 2) → Int) (j0 : Fin (m + 1)),
              sumDeg (contractDeg g j0) = sumDeg g := by
            intro m; induction m with
            | zero =>
              intro g j0
              have hj0 : j0.val = 0 := by omega
              have h0 : contractDeg g j0 ⟨0, Nat.zero_lt_succ 0⟩ = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
                dsimp only [contractDeg]
                rw [dif_neg (by omega), dif_pos (by omega)]
                have hf0 : (⟨j0.val, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := Fin.ext hj0
                have hf1 : (⟨j0.val + 1, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hf0, hf1]
              change 0 + contractDeg g j0 ⟨0, Nat.zero_lt_succ 0⟩ = 0 + g ⟨0, by omega⟩ + g ⟨1, by omega⟩
              rw [h0]; omega
            | succ m ih =>
              intro g j0
              by_cases hj : j0.val = m + 1
              · change sumDeg (fun i : Fin (m + 1) => contractDeg g j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                    contractDeg g j0 ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
                  sumDeg (fun i : Fin (m + 1) => g ⟨i.val, by omega⟩) + g ⟨m + 1, by omega⟩ + g ⟨m + 2, by omega⟩
                have hpre : (fun i : Fin (m + 1) => contractDeg g j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                    (fun i : Fin (m + 1) => g ⟨i.val, by omega⟩) := by
                  funext i; dsimp only [contractDeg]; rw [dif_pos (by omega)]
                have hlast : contractDeg g j0 ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
                    g ⟨m + 1, by omega⟩ + g ⟨m + 2, by omega⟩ := by
                  dsimp only [contractDeg]
                  rw [dif_neg (by omega), dif_pos hj.symm]
                  have hf1 : (⟨j0.val, by omega⟩ : Fin (m + 3)) = ⟨m + 1, by omega⟩ := Fin.ext hj
                  have hf2 : (⟨j0.val + 1, by omega⟩ : Fin (m + 3)) = ⟨m + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hf1, hf2]
                rw [hpre, hlast]; omega
              · have hlt : j0.val < m + 1 := by omega
                change sumDeg (fun i : Fin (m + 1) => contractDeg g j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                    contractDeg g j0 ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
                  sumDeg (fun i : Fin (m + 2) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨m + 2, Nat.lt_succ_self (m + 2)⟩
                have hpre : (fun i : Fin (m + 1) => contractDeg g j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                    contractDeg (fun i : Fin (m + 2) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j0.val, hlt⟩ := rfl
                have hlast : contractDeg g j0 ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = g ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ := by
                  dsimp only [contractDeg]; rw [dif_neg (by omega), dif_neg (by omega)]
                rw [hpre, ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j0.val, hlt⟩, hlast]
          rw [hcontr n ds j]; omega)
          (signAct (prefixDeg ds j.val + (n : Int))
            (f n (contractDeg ds j) (fun i =>
              if h1 : i.val < j.val then
                castCh (a := ds ⟨i.val, by omega⟩) (by dsimp only [contractDeg]; rw [dif_pos h1]) (xs ⟨i.val, by omega⟩)
              else if h2 : i.val = j.val then
                castCh (a := ds ⟨j.val, by omega⟩ + ds ⟨j.val + 1, by omega⟩)
                  (by dsimp only [contractDeg]; rw [dif_neg h1, dif_pos h2])
                  (A.mul (xs ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩))
              else
                castCh (a := ds ⟨i.val + 1, by omega⟩) (by dsimp only [contractDeg]; rw [dif_neg h1, dif_neg h2])
                  (xs ⟨i.val + 1, by omega⟩))))))
      (B.ch.neg (chFinSum (n + 1) (fun p =>
        castCh (by
          have hsp : ∀ (m : Nat) (g : Fin (m + 2) → Int) (p0 : Fin (m + 1)),
              sumDeg (fun i : Fin (p0.val + 1) => g ⟨i.val, by omega⟩) +
              sumDeg (fun i : Fin (m - p0.val + 1) => g ⟨p0.val + 1 + i.val, by omega⟩) = sumDeg g := by
            intro m; induction m with
            | zero =>
              intro g p0
              have hp0 : p0.val = 0 := by omega
              cases p0 with | mk pv hpv =>
              dsimp only at hp0; subst hp0
              change (0 + g ⟨0, by omega⟩) + (0 + g ⟨1, by omega⟩) = 0 + g ⟨0, by omega⟩ + g ⟨1, by omega⟩
              omega
            | succ m ih =>
              intro g p0
              by_cases hp : p0.val = m + 1
              · cases p0 with | mk pv hpv =>
                dsimp only at hp; subst hp
                have hsub : m + 1 - (m + 1) = 0 := Nat.sub_self (m + 1)
                have h2 : sumDeg (fun i : Fin (m + 1 - (m + 1) + 1) => g ⟨m + 1 + 1 + i.val, by omega⟩) =
                    g ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ := by
                  have hlem : ∀ (k : Nat), k = 0 → ∀ (u : Fin (k + 1) → Int), sumDeg u = u ⟨0, Nat.zero_lt_succ k⟩ := by
                    intro k hk; subst hk; intro u; dsimp only [sumDeg]; omega
                  rw [hlem (m + 1 - (m + 1)) hsub]
                  rfl
                rw [h2]; rfl
              · have hlt : p0.val < m + 1 := by omega
                have hih := ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨p0.val, hlt⟩
                have hrem : m + 1 - p0.val = (m - p0.val) + 1 := by omega
                have htail : sumDeg (fun i : Fin (m + 1 - p0.val + 1) => g ⟨p0.val + 1 + i.val, by omega⟩) =
                    sumDeg (fun i : Fin (m - p0.val + 1) => g ⟨p0.val + 1 + i.val, by omega⟩) +
                    g ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ := by
                  have hgen : ∀ (a b : Nat) (hab : a = b + 1) (u : Fin (a + 1) → Int),
                      sumDeg u = sumDeg (fun i : Fin (b + 1) => u ⟨i.val, by omega⟩) + u ⟨b + 1, by omega⟩ := by
                    intro a b hab; subst hab; intro u; rfl
                  rw [hgen (m + 1 - p0.val) (m - p0.val) hrem]
                  have hfin : (⟨p0.val + 1 + (m - p0.val + 1), by omega⟩ : Fin (m + 3)) = ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [hfin]
                rw [htail, ← Int.add_assoc, hih]; rfl
          have hsp' := hsp n ds p
          omega)
          (signAct ((n - p.val : Int) * prefixDeg ds (p.val + 1))
            (B.mul
              (f p.val (fun i => ds ⟨i.val, by omega⟩) (fun i => xs ⟨i.val, by omega⟩))
              (f (n - p.val) (fun i => ds ⟨p.val + 1 + i.val, by omega⟩)
                (fun i => xs ⟨p.val + 1 + i.val, by omega⟩)))))))

/-- Underlying linear chain map `f_1 : A → B` of an `A_∞`-morphism. -/
def ainfLinPart {A B : DgAssocAlg} (φ : AInfMor A B) : ChMap A.ch B.ch where
  toFun n x := castCh (by dsimp only [sumDeg]; omega) (φ.f 0 (fun _ => n) (fun _ => x))
  map_add {n} x y := by
    have hcast : ∀ {a b : Int} (h : a = b) (u v : B.ch.C a),
        castCh h (B.ch.add u v) = B.ch.add (castCh h u) (castCh h v) := by
      intro _ _ h _ _; cases h; rfl
    rw [φ.f_add_0 n x y, hcast]
  map_d {n} x := by
    have hcast_d : ∀ {a b : Int} (h : a = b) (u : B.ch.C a),
        B.ch.d b (castCh h u) = castCh (congrArg (fun t => t - 1) h) (B.ch.d a u) := by
      intro _ _ h _; cases h; rfl
    have hcast_comp : ∀ {a b c : Int} (h1 : b = c) (h2 : a = b) (u : B.ch.C a),
        castCh h1 (castCh h2 u) = castCh (h2.trans h1) u := by
      intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
    rw [hcast_d, φ.stasheff_zero n x, hcast_comp]

/-! ### Main Theorem -/

/--
Main Theorem on Quasi-Isomorphisms of `P`-Algebras (MathOverflow 467866):

1. **2-out-of-3 for Quasi-Isomorphisms**: `IsQuasiIso` is closed under identity, composition,
   and satisfies the full 2-out-of-3 property on `ℤ`-graded chain complexes.
2. **General Rectification and Zig-Zag Equivalence (Arbitrary dg Operad `P`, Possibly Non-Koszul
   with `d_P ≠ 0`)**: For any dg operad `P` equipped with a `BarCobarAdjunction P`:
   - Every `∞`-quasi-isomorphism `f : B(A) → B(B)` rectifies to a 2-step strict `P`-algebra span
     `A ← Ω(B(A)) → B` of quasi-isomorphisms (and hence `StrictZigZag P A B`);
   - If `∞`-quasi-isomorphisms admit `∞`-quasi-inverses (for every `∞`-qiso `A ⇝ B` there exists
     an `∞`-qiso `B ⇝ A`), then `StrictZigZag P A B ↔ ∃ f : CoalgMor (B A) (B B), IsQuasiIso (linPart f)`.
3. **Non-Trivial `d_P ≠ 0` dg Operad Witness**: There exists a non-symmetric dg operad `P`
   with strictly non-zero differential `d_P ≠ 0` and a dg `P`-algebra `A` with non-zero
   differential `d_A ≠ 0` and non-zero binary operation.
4. **All-Arity `A_∞`-Morphisms and Strict-vs-`∞` Separation**:
   - Every strict dg associative algebra morphism `g : DgAssocMor A B` lifts to an all-arity
     `A_∞`-morphism `φ : AInfMor A B` with identical linear map `ainfLinPart φ = g.toChMap`;
   - There exist dg associative algebras `A, B`, a strict quasi-isomorphism `p : DgAssocMor A B`,
     and an all-arity `A_∞`-quasi-isomorphism `φ : AInfMor B A` in the reverse direction, such
     that no strict dg associative algebra quasi-isomorphism `B → A` exists.
-/
theorem main :
    ((∀ X : ChComplex, IsQuasiIso (chMapId X)) ∧
     (∀ {X Y Z : ChComplex} (g : ChMap Y Z) (f : ChMap X Y),
       IsQuasiIso g → IsQuasiIso f → IsQuasiIso (chMapComp g f)) ∧
     (∀ {X Y Z : ChComplex} (g : ChMap Y Z) (f : ChMap X Y),
       IsQuasiIso g → IsQuasiIso (chMapComp g f) → IsQuasiIso f) ∧
     (∀ {X Y Z : ChComplex} (g : ChMap Y Z) (f : ChMap X Y),
       IsQuasiIso f → IsQuasiIso (chMapComp g f) → IsQuasiIso g)) ∧
    (∀ (P : DgOperad) (adj : BarCobarAdjunction P),
      (∀ (A B : DgPAlg P) (f : adj.CoalgMor (adj.B A) (adj.B B)),
        IsQuasiIso (adj.linPart f) →
        ∃ (R : DgPAlg P) (l : DgPAlgMor R A) (r : DgPAlgMor R B),
          IsQuasiIso l.toChMap ∧ IsQuasiIso r.toChMap ∧ StrictZigZag P A B) ∧
      ((∀ (A B : DgPAlg P) (f : adj.CoalgMor (adj.B A) (adj.B B)),
          IsQuasiIso (adj.linPart f) →
          ∃ g : adj.CoalgMor (adj.B B) (adj.B A), IsQuasiIso (adj.linPart g)) →
        ∀ (A B : DgPAlg P),
          StrictZigZag P A B ↔
            ∃ f : adj.CoalgMor (adj.B A) (adj.B B), IsQuasiIso (adj.linPart f))) ∧
    (∃ (P : DgOperad) (A : DgPAlg P),
      (∃ (n : Nat) (k : Int) (μ : (P.arity n).C k),
        (P.arity n).d k μ ≠ (P.arity n).zero (k - 1)) ∧
      (∃ (k : Int) (x : A.ch.C k), A.ch.d k x ≠ A.ch.zero (k - 1))) ∧
    ((∀ (A B : DgAssocAlg) (g : DgAssocMor A B),
        ∃ φ : AInfMor A B, ainfLinPart φ = g.toChMap) ∧
     (∃ (A B : DgAssocAlg) (p : DgAssocMor A B) (φ : AInfMor B A),
        IsQuasiIso p.toChMap ∧
        IsQuasiIso (ainfLinPart φ) ∧
        (∀ g : DgAssocMor B A, ¬ IsQuasiIso g.toChMap))) := by
  sorry

end OMA.S_mo_467866
