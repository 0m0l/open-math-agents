import Mathlib.Logic.Equiv.Defs

/-!
# `mo-381683` — $K$-theory with respect to two different choices of quasi-isomorphisms

Formalization of MathOverflow 381683
(<https://mathoverflow.net/questions/381683>):
For an idempotent-complete, extension-closed exact subcategory $\mathcal{C} \subseteq \mathcal{A}$
(not necessarily closed under kernels of surjections in the ambient abelian category $\mathcal{A}$),
consider bounded chain complexes $\mathrm{Ch}^b(\mathcal{C})$ with two classes of acyclic complexes:
- $q_1$: complexes acyclic in the ambient category $\mathcal{A}$;
- $q_2$: complexes strictly acyclic in $\mathcal{C}$ (all intermediate kernels/images lie in $\mathcal{C}$).

We formalize:
1. Strict inclusion $q_2 \subseteq q_1$ and the Gillet–Waldhausen isomorphism
   $K_0(\mathrm{Ch}^b(\mathcal{C}), q_2) \simeq K_0(\mathcal{C})$ via the Euler characteristic.
2. The Waldhausen fibration / localization exact comparison sequence on $K_0$:
   $$K_0(\mathrm{Ch}^b(\mathcal{C})^{q_1}, q_2) \xrightarrow{j_*} K_0(\mathrm{Ch}^b(\mathcal{C}), q_2)
     \xrightarrow{\Phi} K_0(\mathrm{Ch}^b(\mathcal{C}), q_1) \longrightarrow 0,$$
   characterizing $\ker(\Phi) = \operatorname{im}(j_*)$ and surjectivity of $\Phi$.
3. Kernel-closure sufficiency: if $\mathcal{C}$ is closed under kernels of surjections in $\mathcal{A}$,
   then $q_1 = q_2$ and $\Phi : K_0(\mathrm{Ch}^b(\mathcal{C}), q_2) \xrightarrow{\sim} K_0(\mathrm{Ch}^b(\mathcal{C}), q_1)$
   is an isomorphism.
4. Positive non-degenerate witness (`intFreeEmb`): $\mathrm{Free}_{\mathrm{fg}}(\mathbb{Z})$ is
   kernel-closed with $K_0(q_2) \simeq \mathbb{Z} \simeq K_0(q_1)$.
5. Negative non-degenerate witness (`a3ExactEmb`): $\mathcal{C} = \{V \in \mathrm{Ch}^{[0,2]}(\mathrm{Vect}_{\mathrm{fd}}) \mid H_1(V) = 0\}$
   is idempotent-complete and extension-closed, NOT closed under kernels of surjections,
   admits an explicit 4-term $q_1$-acyclic complex $E_\bullet$ that is NOT $q_2$-acyclic,
   and satisfies $K_0(q_2) \simeq \mathbb{Z}^4$ while $K_0(q_1) \simeq \mathbb{Z}^3$ with
   $[E_\bullet] \neq 0$ in $\ker(\Phi)$.
-/

namespace OMA.S_mo_381683

/-- An exact embedding of an idempotent-complete, extension-closed full additive subcategory
`C` (cut out by `inC`) inside an ambient exact/abelian category `A`. -/
structure ExactEmbedding where
  Obj : Type
  zeroObj : Obj
  oplus : Obj → Obj → Obj
  IsSES : Obj → Obj → Obj → Prop
  ses_split : ∀ X Y, IsSES X (oplus X Y) Y
  ses_id_left : ∀ X, IsSES X X zeroObj
  ses_id_right : ∀ X, IsSES zeroObj X X
  ses_zero_right_eq : ∀ X Y, IsSES X Y zeroObj → X = Y
  ses_zero_left_eq : ∀ X Y, IsSES zeroObj X Y → X = Y
  inC : Obj → Prop
  inC_zero : inC zeroObj
  inC_oplus : ∀ X Y, inC X → inC Y → inC (oplus X Y)
  /-- Idempotent completeness: closed under direct summands. -/
  inC_summand_left : ∀ X Y, inC (oplus X Y) → inC X
  inC_summand_right : ∀ X Y, inC (oplus X Y) → inC Y
  /-- Extension closure in the ambient category `A`. -/
  inC_extension : ∀ X Y Z, IsSES X Y Z → inC X → inC Z → inC Y

/-- Subtype of objects in the exact subcategory `C`. -/
abbrev ObjC (E : ExactEmbedding) : Type := { X : E.Obj // E.inC X }

/-- `C` is closed under kernels of surjections in the ambient category `A`. -/
def KernelClosed (E : ExactEmbedding) : Prop :=
  ∀ X Y Z : E.Obj, E.IsSES X Y Z → E.inC Y → E.inC Z → E.inC X

/-- A bounded chain complex in `Ch^b(C)` of length `len` (degrees `0, ..., len`). -/
structure BoundedComplex (E : ExactEmbedding) where
  len : Nat
  obj : Fin (len + 1) → ObjC E

/-- Concentrated complex placing `X ∈ C` in degree `0`. -/
def singleComplex (E : ExactEmbedding) (X : ObjC E) : BoundedComplex E where
  len := 0
  obj := fun _ => X

/-- Pad a bounded complex with a trailing zero object at degree `C.len + 1`. -/
def padZero (E : ExactEmbedding) (C : BoundedComplex E) : BoundedComplex E where
  len := C.len + 1
  obj := fun i =>
    if h : i.val < C.len + 1 then C.obj ⟨i.val, h⟩
    else ⟨E.zeroObj, E.inC_zero⟩

/-- Degreewise short exact sequence `0 → X• → Y• → Z• → 0` in `Ch^b(C)`. -/
def IsDegSES (E : ExactEmbedding) (X Y Z : BoundedComplex E) : Prop :=
  ∃ (hXY : X.len = Y.len) (hYZ : Y.len = Z.len),
    ∀ i : Fin (X.len + 1),
      E.IsSES (X.obj i).val (Y.obj (hXY ▸ i)).val (Z.obj ((hXY.trans hYZ) ▸ i)).val

/-- A bounded complex `C•` is acyclic with intermediate kernels/images satisfying `P`. -/
def IsAcyclicVia (E : ExactEmbedding) (P : E.Obj → Prop) (C : BoundedComplex E) : Prop :=
  ∃ Z : Fin (C.len + 2) → E.Obj,
    Z ⟨0, Nat.zero_lt_succ _⟩ = E.zeroObj ∧
    Z ⟨C.len + 1, Nat.lt_succ_self _⟩ = E.zeroObj ∧
    (∀ k : Fin (C.len + 2), P (Z k)) ∧
    (∀ i : Fin (C.len + 1),
      E.IsSES (Z ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (C.obj i).val
        (Z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

/-- `q_1`-acyclic complexes: exact in the ambient category `A`. -/
def IsQ1Acyclic (E : ExactEmbedding) (C : BoundedComplex E) : Prop :=
  IsAcyclicVia E (fun _ => True) C

/-- `q_2`-acyclic complexes: exact in `A` with all intermediate kernels/images in `C`. -/
def IsQ2Acyclic (E : ExactEmbedding) (C : BoundedComplex E) : Prop :=
  IsAcyclicVia E E.inC C

/-- Formal group expressions over generators `α`. -/
inductive FreeGrp (α : Type) : Type where
  | zero : FreeGrp α
  | gen : α → FreeGrp α
  | add : FreeGrp α → FreeGrp α → FreeGrp α
  | neg : FreeGrp α → FreeGrp α

/-- Congruence for `K_0(C)`. -/
inductive K0CatRel (E : ExactEmbedding) : FreeGrp (ObjC E) → FreeGrp (ObjC E) → Prop where
  | refl {x} : K0CatRel E x x
  | symm {x y} : K0CatRel E x y → K0CatRel E y x
  | trans {x y z} : K0CatRel E x y → K0CatRel E y z → K0CatRel E x z
  | cong_add {x₁ x₂ y₁ y₂} : K0CatRel E x₁ x₂ → K0CatRel E y₁ y₂ → K0CatRel E (.add x₁ y₁) (.add x₂ y₂)
  | cong_neg {x y} : K0CatRel E x y → K0CatRel E (.neg x) (.neg y)
  | add_assoc (x y z) : K0CatRel E (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y) : K0CatRel E (.add x y) (.add y x)
  | zero_add (x) : K0CatRel E (.add .zero x) x
  | add_neg (x) : K0CatRel E (.add x (.neg x)) .zero
  | ses (X Y Z : ObjC E) : E.IsSES X.val Y.val Z.val →
      K0CatRel E (.gen Y) (.add (.gen X) (.gen Z))

/-- The Grothendieck group `K_0(C)`. -/
def K0Cat (E : ExactEmbedding) : Type := Quot (K0CatRel E)

def K0Cat.zero (E : ExactEmbedding) : K0Cat E := Quot.mk _ .zero
def K0Cat.ofObj (E : ExactEmbedding) (X : ObjC E) : K0Cat E := Quot.mk _ (.gen X)
def K0Cat.add {E : ExactEmbedding} : K0Cat E → K0Cat E → K0Cat E :=
  Quot.lift₂ (fun x y => Quot.mk _ (.add x y))
    (fun _ _ _ h => Quot.sound (.cong_add .refl h))
    (fun _ _ _ h => Quot.sound (.cong_add h .refl))
def K0Cat.neg {E : ExactEmbedding} : K0Cat E → K0Cat E :=
  Quot.lift (fun x => Quot.mk _ (.neg x)) (fun _ _ h => Quot.sound (.cong_neg h))

/-- Alternating sum helper for Euler characteristic in `K_0(C)`. -/
def eulerPrefix (E : ExactEmbedding) (C : BoundedComplex E) :
    (k : Nat) → k ≤ C.len + 1 → K0Cat E
  | 0, _ => K0Cat.zero E
  | k + 1, hk =>
      let prev := eulerPrefix E C k (Nat.le_of_succ_le hk)
      let term := K0Cat.ofObj E (C.obj ⟨k, hk⟩)
      if k % 2 = 0 then K0Cat.add prev term else K0Cat.add prev (K0Cat.neg term)

/-- Euler characteristic `χ(C•) = ∑_i (-1)^i [C_i] ∈ K_0(C)`. -/
def eulerChar (E : ExactEmbedding) (C : BoundedComplex E) : K0Cat E :=
  eulerPrefix E C (C.len + 1) (Nat.le_refl _)

/-- Congruence for Waldhausen `K_0(Ch^b(C), w_Acyc)`. -/
inductive K0WaldRel (E : ExactEmbedding) (Acyc : BoundedComplex E → Prop) :
    FreeGrp (BoundedComplex E) → FreeGrp (BoundedComplex E) → Prop where
  | refl {x} : K0WaldRel E Acyc x x
  | symm {x y} : K0WaldRel E Acyc x y → K0WaldRel E Acyc y x
  | trans {x y z} : K0WaldRel E Acyc x y → K0WaldRel E Acyc y z → K0WaldRel E Acyc x z
  | cong_add {x₁ x₂ y₁ y₂} :
      K0WaldRel E Acyc x₁ x₂ → K0WaldRel E Acyc y₁ y₂ → K0WaldRel E Acyc (.add x₁ y₁) (.add x₂ y₂)
  | cong_neg {x y} : K0WaldRel E Acyc x y → K0WaldRel E Acyc (.neg x) (.neg y)
  | add_assoc (x y z) : K0WaldRel E Acyc (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y) : K0WaldRel E Acyc (.add x y) (.add y x)
  | zero_add (x) : K0WaldRel E Acyc (.add .zero x) x
  | add_neg (x) : K0WaldRel E Acyc (.add x (.neg x)) .zero
  | deg_ses (X Y Z : BoundedComplex E) : IsDegSES E X Y Z →
      K0WaldRel E Acyc (.gen Y) (.add (.gen X) (.gen Z))
  | pad_zero (C : BoundedComplex E) :
      K0WaldRel E Acyc (.gen (padZero E C)) (.gen C)
  | acyc (C : BoundedComplex E) : Acyc C → K0WaldRel E Acyc (.gen C) .zero

/-- Waldhausen Grothendieck group `K_0(Ch^b(C), w_Acyc)`. -/
def K0Wald (E : ExactEmbedding) (Acyc : BoundedComplex E → Prop) : Type :=
  Quot (K0WaldRel E Acyc)

def K0Wald.zero (E : ExactEmbedding) (Acyc : BoundedComplex E → Prop) : K0Wald E Acyc :=
  Quot.mk _ .zero
def K0Wald.ofComplex {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop}
    (C : BoundedComplex E) : K0Wald E Acyc :=
  Quot.mk _ (.gen C)
def K0Wald.add {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop} :
    K0Wald E Acyc → K0Wald E Acyc → K0Wald E Acyc :=
  Quot.lift₂ (fun x y => Quot.mk _ (.add x y))
    (fun _ _ _ h => Quot.sound (.cong_add .refl h))
    (fun _ _ _ h => Quot.sound (.cong_add h .refl))
def K0Wald.neg {E : ExactEmbedding} {Acyc : BoundedComplex E → Prop} :
    K0Wald E Acyc → K0Wald E Acyc :=
  Quot.lift (fun x => Quot.mk _ (.neg x)) (fun _ _ h => Quot.sound (.cong_neg h))

/-- `K_0(Ch^b(C), q_1)` and `K_0(Ch^b(C), q_2)`. -/
abbrev K0Q1 (E : ExactEmbedding) : Type := K0Wald E (IsQ1Acyclic E)
abbrev K0Q2 (E : ExactEmbedding) : Type := K0Wald E (IsQ2Acyclic E)

/-- Subtype of `q_1`-acyclic bounded complexes in `Ch^b(C)`. -/
abbrev Q1AcyclicComplex (E : ExactEmbedding) : Type :=
  { C : BoundedComplex E // IsQ1Acyclic E C }

/-- Congruence for the Waldhausen fiber `K_0(Ch^b(C)^{q_1}, q_2)`. -/
inductive K0FibRel (E : ExactEmbedding) :
    FreeGrp (Q1AcyclicComplex E) → FreeGrp (Q1AcyclicComplex E) → Prop where
  | refl {x} : K0FibRel E x x
  | symm {x y} : K0FibRel E x y → K0FibRel E y x
  | trans {x y z} : K0FibRel E x y → K0FibRel E y z → K0FibRel E x z
  | cong_add {x₁ x₂ y₁ y₂} :
      K0FibRel E x₁ x₂ → K0FibRel E y₁ y₂ → K0FibRel E (.add x₁ y₁) (.add x₂ y₂)
  | cong_neg {x y} : K0FibRel E x y → K0FibRel E (.neg x) (.neg y)
  | add_assoc (x y z) : K0FibRel E (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y) : K0FibRel E (.add x y) (.add y x)
  | zero_add (x) : K0FibRel E (.add .zero x) x
  | add_neg (x) : K0FibRel E (.add x (.neg x)) .zero
  | deg_ses (X Y Z : Q1AcyclicComplex E) : IsDegSES E X.val Y.val Z.val →
      K0FibRel E (.gen Y) (.add (.gen X) (.gen Z))
  | acyc (C : Q1AcyclicComplex E) : IsQ2Acyclic E C.val → K0FibRel E (.gen C) .zero

/-- The Waldhausen fiber Grothendieck group `K_0(Ch^b(C)^{q_1}, q_2)`. -/
def K0Fib (E : ExactEmbedding) : Type := Quot (K0FibRel E)

def K0Fib.zero (E : ExactEmbedding) : K0Fib E := Quot.mk _ .zero
def K0Fib.ofComplex {E : ExactEmbedding} (C : Q1AcyclicComplex E) : K0Fib E := Quot.mk _ (.gen C)
def K0Fib.add {E : ExactEmbedding} : K0Fib E → K0Fib E → K0Fib E :=
  Quot.lift₂ (fun x y => Quot.mk _ (.add x y))
    (fun _ _ _ h => Quot.sound (.cong_add .refl h))
    (fun _ _ _ h => Quot.sound (.cong_add h .refl))

/-- Positive witness: `Free_fg(ℤ)` embedded in itself (objects indexed by rank `n : Nat`). -/
def intFreeEmb : ExactEmbedding where
  Obj := Nat
  zeroObj := 0
  oplus := Nat.add
  IsSES := fun x y z => y = x + z
  ses_split := fun _ _ => rfl
  ses_id_left := fun _ => rfl
  ses_id_right := fun x => (Nat.zero_add x).symm
  ses_zero_right_eq := fun _ _ h => h.symm
  ses_zero_left_eq := fun _ _ h => h.trans (Nat.zero_add _)
  inC := fun _ => True
  inC_zero := trivial
  inC_oplus := fun _ _ _ _ => trivial
  inC_summand_left := fun _ _ _ => trivial
  inC_summand_right := fun _ _ _ => trivial
  inC_extension := fun _ _ _ _ _ _ => trivial

/-- Objects of `Ch^{[0,2]}(Vect_fd)` up to isomorphism:
`(a, s, b, c, d)` represents `S_0^a ⊕ S_1^s ⊕ P_{01}^b ⊕ P_{12}^c ⊕ S_2^d`. -/
structure A3Obj where
  a : Nat
  s : Nat
  b : Nat
  c : Nat
  d : Nat

def A3Obj.zero : A3Obj := ⟨0, 0, 0, 0, 0⟩
def A3Obj.oplus (X Y : A3Obj) : A3Obj :=
  ⟨X.a + Y.a, X.s + Y.s, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩

/-- Exactness of `0 → X → Y → Z → 0` in `Ch^{[0,2]}(Vect_fd)` via the long exact sequence
in homology with connecting-homomorphism ranks `δ₀, δ₁`. -/
def A3Obj.IsSES (X Y Z : A3Obj) : Prop :=
  ∃ δ₀ δ₁ : Nat,
    δ₀ ≤ Z.a ∧ δ₀ ≤ X.s ∧ δ₁ ≤ Z.s ∧ δ₁ ≤ X.d ∧
    Y.a + δ₀ = X.a + Z.a ∧
    Y.s + δ₀ + δ₁ = X.s + Z.s ∧
    Y.d + δ₁ = X.d + Z.d ∧
    Y.b = X.b + Z.b + δ₀ ∧
    Y.c = X.c + Z.c + δ₁

/-- Negative witness: `C = { V ∈ Ch^{[0,2]}(Vect_fd) | H_1(V) = 0 }` (`s = 0`).
Idempotent-complete and extension-closed, but NOT closed under kernels of surjections. -/
def a3ExactEmb : ExactEmbedding where
  Obj := A3Obj
  zeroObj := A3Obj.zero
  oplus := A3Obj.oplus
  IsSES := A3Obj.IsSES
  ses_split := fun _ _ => ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    rfl, rfl, rfl, rfl, rfl⟩
  ses_id_left := fun _ => ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    rfl, rfl, rfl, rfl, rfl⟩
  ses_id_right := fun X => ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    (Nat.zero_add X.a).symm, (Nat.zero_add X.s).symm, (Nat.zero_add X.d).symm,
    (Nat.zero_add X.b).symm, (Nat.zero_add X.c).symm⟩
  ses_zero_right_eq := fun X Y ⟨δ₀, δ₁, h1, _, h3, _, ha, hs, hd, hb, hc⟩ => by
    have hδ0 : δ₀ = 0 := Nat.eq_zero_of_le_zero h1
    have hδ1 : δ₁ = 0 := Nat.eq_zero_of_le_zero h3
    subst hδ0; subst hδ1
    cases X; cases Y
    simp only [A3Obj.zero] at ha hs hd hb hc
    congr 1 <;> omega
  ses_zero_left_eq := fun X Y ⟨δ₀, δ₁, _, h2, _, h4, ha, hs, hd, hb, hc⟩ => by
    have hδ0 : δ₀ = 0 := Nat.eq_zero_of_le_zero h2
    have hδ1 : δ₁ = 0 := Nat.eq_zero_of_le_zero h4
    subst hδ0; subst hδ1
    cases X; cases Y
    simp only [A3Obj.zero] at ha hs hd hb hc
    congr 1 <;> omega
  inC := fun X => X.s = 0
  inC_zero := rfl
  inC_oplus := fun _ _ hx hy => by simp only [A3Obj.oplus, hx, hy]
  inC_summand_left := fun _ _ h => Nat.eq_zero_of_add_eq_zero_right h
  inC_summand_right := fun _ _ h => Nat.eq_zero_of_add_eq_zero_left h
  inC_extension := fun _ _ _ ⟨_, _, _, _, _, _, _, hs, _, _, _⟩ hx hz => by omega

/-- The explicit 4-term complex `0 → S_2 → P_{12} → P_{01} → S_0 → 0` in `Ch^b(C)`. -/
def a3WitnessComplex : BoundedComplex a3ExactEmb where
  len := 3
  obj := fun i =>
    match i.val with
    | 0 => ⟨⟨1, 0, 0, 0, 0⟩, rfl⟩
    | 1 => ⟨⟨0, 0, 1, 0, 0⟩, rfl⟩
    | 2 => ⟨⟨0, 0, 0, 1, 0⟩, rfl⟩
    | _ => ⟨⟨0, 0, 0, 0, 1⟩, rfl⟩

/-- Main theorem for `mo-381683`: comparison of $K$-theory for the two choices of
quasi-isomorphisms $q_2 \subseteq q_1$ on $\mathrm{Ch}^b(\mathcal{C})$. -/
theorem main :
    /- 1. Strict inclusion `q_2 ⊆ q_1` and Gillet–Waldhausen isomorphism `K_0(Ch^b(C), q_2) ≃ K_0(C)` -/
    (∀ (E : ExactEmbedding),
      (∀ C : BoundedComplex E, IsQ2Acyclic E C → IsQ1Acyclic E C) ∧
      ∃ e : K0Q2 E ≃ K0Cat E,
        (∀ C : BoundedComplex E, e (K0Wald.ofComplex C) = eulerChar E C) ∧
        (∀ X : ObjC E, e.symm (K0Cat.ofObj E X) = K0Wald.ofComplex (singleComplex E X))) ∧
    /- 2. Waldhausen fibration / localization exact comparison sequence on `K_0` -/
    (∀ (E : ExactEmbedding),
      ∃ (Φ : K0Q2 E → K0Q1 E) (j : K0Fib E → K0Q2 E),
        (∀ C : BoundedComplex E, Φ (K0Wald.ofComplex C) = K0Wald.ofComplex C) ∧
        (∀ C : Q1AcyclicComplex E, j (K0Fib.ofComplex C) = K0Wald.ofComplex C.val) ∧
        (∀ x y, Φ (K0Wald.add x y) = K0Wald.add (Φ x) (Φ y)) ∧
        (∀ x y, j (K0Fib.add x y) = K0Wald.add (j x) (j y)) ∧
        (∀ y : K0Q1 E, ∃ x : K0Q2 E, Φ x = y) ∧
        (∀ x : K0Q2 E, Φ x = K0Wald.zero E (IsQ1Acyclic E) ↔ ∃ z : K0Fib E, j z = x)) ∧
    /- 3. Kernel-closure sufficiency: `KernelClosed E → q_1 = q_2` and `Φ` is an isomorphism -/
    (∀ (E : ExactEmbedding), KernelClosed E →
      (∀ C : BoundedComplex E, IsQ1Acyclic E C ↔ IsQ2Acyclic E C) ∧
      ∃ e : K0Q2 E ≃ K0Q1 E,
        ∀ C : BoundedComplex E, e (K0Wald.ofComplex C) = K0Wald.ofComplex C) ∧
    /- 4. Positive witness: `intFreeEmb` is kernel-closed with `K_0(q_2) ≃ ℤ` and `K_0(q_1) ≃ ℤ` -/
    (KernelClosed intFreeEmb ∧
      (∃ e₂ : K0Q2 intFreeEmb ≃ Int,
        ∀ n : Nat, e₂ (K0Wald.ofComplex (singleComplex intFreeEmb ⟨n, trivial⟩)) = (n : Int)) ∧
      (∃ e₁ : K0Q1 intFreeEmb ≃ Int,
        ∀ n : Nat, e₁ (K0Wald.ofComplex (singleComplex intFreeEmb ⟨n, trivial⟩)) = (n : Int))) ∧
    /- 5. Negative witness: `a3ExactEmb` is NOT kernel-closed, `a3WitnessComplex` separates `q_1` from `q_2`,
          and `K_0(q_2) ≃ ℤ⁴` strictly surjects onto `K_0(q_1) ≃ ℤ³` with nontrivial kernel `[a3WitnessComplex]` -/
    (¬ KernelClosed a3ExactEmb ∧
      IsQ1Acyclic a3ExactEmb a3WitnessComplex ∧
      ¬ IsQ2Acyclic a3ExactEmb a3WitnessComplex ∧
      (K0Wald.ofComplex (Acyc := IsQ2Acyclic a3ExactEmb) a3WitnessComplex ≠
        K0Wald.zero a3ExactEmb (IsQ2Acyclic a3ExactEmb)) ∧
      (K0Wald.ofComplex (Acyc := IsQ1Acyclic a3ExactEmb) a3WitnessComplex =
        K0Wald.zero a3ExactEmb (IsQ1Acyclic a3ExactEmb)) ∧
      (∃ e₂ : K0Q2 a3ExactEmb ≃ (Int × Int × Int × Int),
        ∀ X : ObjC a3ExactEmb,
          e₂ (K0Wald.ofComplex (singleComplex a3ExactEmb X)) =
            ((X.val.a : Int), (X.val.b : Int), (X.val.c : Int), (X.val.d : Int))) ∧
      (∃ e₁ : K0Q1 a3ExactEmb ≃ (Int × Int × Int),
        ∀ X : ObjC a3ExactEmb,
          e₁ (K0Wald.ofComplex (singleComplex a3ExactEmb X)) =
            (((X.val.a + X.val.b : Nat) : Int),
             ((X.val.b + X.val.c : Nat) : Int),
             ((X.val.c + X.val.d : Nat) : Int)))) := by
  sorry

end OMA.S_mo_381683
