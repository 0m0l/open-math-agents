import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow #460494: Does a fusion ring with F and R-symbols uniquely determine a braided tensor category?

Source: https://mathoverflow.net/questions/460494

A braided fusion datum over a commutative ring `k` specifies:
- a set of simple object labels `I` with tensor unit `unit : I`,
- fusion multiplicity bases `V a b c` (representing `Hom(c, a ⊗ b)`),
- invertible left and right unitors `leftUnit`, `rightUnit`,
- invertible `F`-symbols (6j-symbols) satisfying the pentagon and triangle equations,
- invertible `R`-symbols satisfying both hexagon equations.

From any braided fusion datum `D` we constructively build the full `k`-linear braided monoidal
category `catOf D` on `I`-graded free `k`-modules (the semisimple `k`-linear category with
simple objects `I`), proving naturality, pentagon, triangle, and both hexagon axioms for all
objects.

Main theorem (`OMA.S_mo_460494.main`):
1. **Uniqueness (MO #460494)**: If two braided fusion data `D₁, D₂` are gauge equivalent
   (`GaugeEquiv D₁ D₂`), then `catOf D₁` and `catOf D₂` are braided monoidally equivalent
   (`BraidedMonoidalEquiv (catOf D₁) (catOf D₂)`).
2. **Converse**: Conversely, any braided monoidal equivalence `E : BraidedMonoidalEquiv (catOf D₁) (catOf D₂)`
   compatible with a unit-preserving simple-object bijection `σ : D₁.I ≃ D₂.I`
   (`SimpleRelabeling E σ`) yields a gauge equivalence `GaugeEquiv D₁ D₂`.
3. **Positive non-degenerate witness**: Over `ℤ`, on `ℤ/2 × ℤ/2`, `kleinStd` and `kleinTwisted`
   have strictly distinct `R`-symbols yet are gauge equivalent and induce braided monoidally
   equivalent categories.
4. **Negative non-degenerate witness**: Over `ℤ`, on `ℤ/2`, bosonic `vecZ2` and fermionic
   `sVecZ2` share identical fusion rules and `F`-symbols, yet `IsEmpty (GaugeEquiv vecZ2 sVecZ2)`,
   demonstrating that `R`-symbols are essential beyond fusion rules and `F`-symbols.
-/

namespace OMA.S_mo_460494

/-! ### 1. Commutative Rings and Free `k`-Modules (Constructive) -/

structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

private def CommRingData.add_zero (k : CommRingData) (a : k.Carrier) : k.add a k.zero = a :=
  (k.add_comm a k.zero).trans (k.zero_add a)

private def CommRingData.mul_one (k : CommRingData) (a : k.Carrier) : k.mul a k.one = a :=
  (k.mul_comm a k.one).trans (k.one_mul a)

private def CommRingData.right_distrib (k : CommRingData) (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]

private def CommRingData.zero_mul (k : CommRingData) (a : k.Carrier) : k.mul k.zero a = k.zero := by
  have h1 : k.add (k.mul k.zero a) (k.mul k.zero a) = k.mul k.zero a := by
    rw [← k.right_distrib, k.zero_add]
  have h2 := congrArg (k.add (k.neg (k.mul k.zero a))) h1
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
  exact h2

private def CommRingData.mul_zero (k : CommRingData) (a : k.Carrier) : k.mul a k.zero = k.zero :=
  (k.mul_comm a k.zero).trans (k.zero_mul a)

inductive FreeTerm (k : CommRingData) (α : Type) : Type where
  | zero : FreeTerm k α
  | basis : α → FreeTerm k α
  | add : FreeTerm k α → FreeTerm k α → FreeTerm k α
  | smul : k.Carrier → FreeTerm k α → FreeTerm k α

inductive FreeRel (k : CommRingData) (α : Type) : FreeTerm k α → FreeTerm k α → Prop where
  | add_assoc (x y z) : FreeRel k α (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y) : FreeRel k α (.add x y) (.add y x)
  | zero_add (x) : FreeRel k α (.add .zero x) x
  | smul_zero (r) : FreeRel k α (.smul r .zero) .zero
  | zero_smul (x) : FreeRel k α (.smul k.zero x) .zero
  | one_smul (x) : FreeRel k α (.smul k.one x) x
  | smul_add (r x y) : FreeRel k α (.smul r (.add x y)) (.add (.smul r x) (.smul r y))
  | add_smul (r s x) : FreeRel k α (.smul (k.add r s) x) (.add (.smul r x) (.smul s x))
  | mul_smul (r s x) : FreeRel k α (.smul (k.mul r s) x) (.smul r (.smul s x))
  | add_congr_left {x₁ x₂} (y) : FreeRel k α x₁ x₂ → FreeRel k α (.add x₁ y) (.add x₂ y)
  | add_congr_right (x) {y₁ y₂} : FreeRel k α y₁ y₂ → FreeRel k α (.add x y₁) (.add x y₂)
  | smul_congr (r) {x₁ x₂} : FreeRel k α x₁ x₂ → FreeRel k α (.smul r x₁) (.smul r x₂)

/-- Free `k`-module on a basis type `α` (constructive quotient, zero `Classical.choice`). -/
abbrev FreeMod (k : CommRingData) (α : Type) : Type := Quot (FreeRel k α)

namespace FreeMod

variable {k : CommRingData} {α β γ : Type}

def zero : FreeMod k α := Quot.mk _ .zero
def basis (a : α) : FreeMod k α := Quot.mk _ (.basis a)

def add : FreeMod k α → FreeMod k α → FreeMod k α :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk _ (.add x y))
      (fun _ _ h => Quot.sound (.add_congr_right x h)))
    (fun _ _ h => funext fun y => Quot.inductionOn y fun y' => Quot.sound (FreeRel.add_congr_left y' h))

def smul (r : k.Carrier) : FreeMod k α → FreeMod k α :=
  Quot.lift (fun x => Quot.mk _ (.smul r x))
    (fun _ _ h => Quot.sound (.smul_congr r h))

private def add_assoc (x y z : FreeMod k α) : add (add x y) z = add x (add y z) :=
  Quot.inductionOn x fun x' => Quot.inductionOn y fun y' => Quot.inductionOn z fun z' =>
    Quot.sound (FreeRel.add_assoc x' y' z')

private def add_comm (x y : FreeMod k α) : add x y = add y x :=
  Quot.inductionOn x fun x' => Quot.inductionOn y fun y' => Quot.sound (FreeRel.add_comm x' y')

private def zero_add (x : FreeMod k α) : add zero x = x :=
  Quot.inductionOn x fun x' => Quot.sound (FreeRel.zero_add x')

private def smul_zero (r : k.Carrier) : smul (α := α) r zero = zero :=
  Quot.sound (.smul_zero r)

private def zero_smul (x : FreeMod k α) : smul k.zero x = zero :=
  Quot.inductionOn x fun x' => Quot.sound (FreeRel.zero_smul x')

private def one_smul (x : FreeMod k α) : smul k.one x = x :=
  Quot.inductionOn x fun x' => Quot.sound (FreeRel.one_smul x')

private def smul_add (r : k.Carrier) (x y : FreeMod k α) :
    smul r (add x y) = add (smul r x) (smul r y) :=
  Quot.inductionOn x fun x' => Quot.inductionOn y fun y' => Quot.sound (FreeRel.smul_add r x' y')

private def add_smul (r s : k.Carrier) (x : FreeMod k α) :
    smul (k.add r s) x = add (smul r x) (smul s x) :=
  Quot.inductionOn x fun x' => Quot.sound (FreeRel.add_smul r s x')

private def mul_smul (r s : k.Carrier) (x : FreeMod k α) :
    smul (k.mul r s) x = smul r (smul s x) :=
  Quot.inductionOn x fun x' => Quot.sound (FreeRel.mul_smul r s x')

private def bindTerm (f : α → FreeMod k β) : FreeTerm k α → FreeMod k β
  | .zero => zero
  | .basis a => f a
  | .add x y => add (bindTerm f x) (bindTerm f y)
  | .smul r x => smul r (bindTerm f x)

private def bindTerm_rel (f : α → FreeMod k β) {x y : FreeTerm k α}
    (h : FreeRel k α x y) : bindTerm f x = bindTerm f y := by
  induction h with
  | add_assoc _ _ _ => exact add_assoc _ _ _
  | add_comm _ _ => exact add_comm _ _
  | zero_add _ => exact zero_add _
  | smul_zero r => exact smul_zero r
  | zero_smul _ => exact zero_smul _
  | one_smul _ => exact one_smul _
  | smul_add r _ _ => exact smul_add r _ _
  | add_smul r s _ => exact add_smul r s _
  | mul_smul r s _ => exact mul_smul r s _
  | add_congr_left _ _ ih => exact congrArg (fun z => add z _) ih
  | add_congr_right _ _ ih => exact congrArg (add _) ih
  | smul_congr r _ ih => exact congrArg (smul r) ih

def bind (f : α → FreeMod k β) : FreeMod k α → FreeMod k β :=
  Quot.lift (bindTerm f) (fun _ _ h => bindTerm_rel f h)

def map (g : α → β) : FreeMod k α → FreeMod k β :=
  bind (fun a => basis (g a))

private def evalTerm (φ : α → k.Carrier) : FreeTerm k α → k.Carrier
  | .zero => k.zero
  | .basis a => φ a
  | .add x y => k.add (evalTerm φ x) (evalTerm φ y)
  | .smul r x => k.mul r (evalTerm φ x)

private def evalTerm_rel (φ : α → k.Carrier) {x y : FreeTerm k α}
    (h : FreeRel k α x y) : evalTerm φ x = evalTerm φ y := by
  induction h with
  | add_assoc _ _ _ => exact k.add_assoc _ _ _
  | add_comm _ _ => exact k.add_comm _ _
  | zero_add _ => exact k.zero_add _
  | smul_zero r => exact k.mul_zero r
  | zero_smul _ => exact k.zero_mul _
  | one_smul _ => exact k.one_mul _
  | smul_add r _ _ => exact k.left_distrib r _ _
  | add_smul r s _ => exact k.right_distrib r s _
  | mul_smul r s _ => exact k.mul_assoc r s _
  | add_congr_left _ _ ih => exact congrArg (fun z => k.add z _) ih
  | add_congr_right _ _ ih => exact congrArg (k.add _) ih
  | smul_congr r _ ih => exact congrArg (k.mul r) ih

def eval (φ : α → k.Carrier) : FreeMod k α → k.Carrier :=
  Quot.lift (evalTerm φ) (fun _ _ h => evalTerm_rel φ h)

private def bind_basis (f : α → FreeMod k β) (a : α) : bind f (basis a) = f a := rfl
private def bind_zero (f : α → FreeMod k β) : bind f zero = zero := rfl

private def bind_add (f : α → FreeMod k β) (x y : FreeMod k α) :
    bind f (add x y) = add (bind f x) (bind f y) :=
  Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private def bind_smul (f : α → FreeMod k β) (r : k.Carrier) (x : FreeMod k α) :
    bind f (smul r x) = smul r (bind f x) :=
  Quot.inductionOn x fun _ => rfl

private def bind_id (x : FreeMod k α) : bind basis x = x := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => rfl
  | basis _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change add (bind basis (Quot.mk _ t₁)) (bind basis (Quot.mk _ t₂)) =
      add (Quot.mk _ t₁) (Quot.mk _ t₂)
    rw [ih₁, ih₂]
  | smul r t ih =>
    change smul r (bind basis (Quot.mk _ t)) = smul r (Quot.mk _ t)
    rw [ih]

private def bind_bind (g : β → FreeMod k γ) (f : α → FreeMod k β) (x : FreeMod k α) :
    bind g (bind f x) = bind (fun a => bind g (f a)) x := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => rfl
  | basis _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change bind g (add (bind f (Quot.mk _ t₁)) (bind f (Quot.mk _ t₂))) =
      add (bind (fun a => bind g (f a)) (Quot.mk _ t₁))
          (bind (fun a => bind g (f a)) (Quot.mk _ t₂))
    rw [bind_add, ih₁, ih₂]
  | smul r t ih =>
    change bind g (smul r (bind f (Quot.mk _ t))) =
      smul r (bind (fun a => bind g (f a)) (Quot.mk _ t))
    rw [bind_smul, ih]

private def bind_congr {f g : α → FreeMod k β} (h : ∀ a, f a = g a) (x : FreeMod k α) :
    bind f x = bind g x :=
  congrArg (fun fn => bind fn x) (funext h)

private def bind_zero_fn (x : FreeMod k α) : bind (fun _ => (zero : FreeMod k β)) x = zero := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => rfl
  | basis _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change add (bind (fun _ => zero) (Quot.mk _ t₁)) (bind (fun _ => zero) (Quot.mk _ t₂)) = zero
    rw [ih₁, ih₂, zero_add]
  | smul r t ih =>
    change smul r (bind (fun _ => zero) (Quot.mk _ t)) = zero
    rw [ih, smul_zero]

private def bind_add_fn (f g : α → FreeMod k β) (x : FreeMod k α) :
    bind (fun a => add (f a) (g a)) x = add (bind f x) (bind g x) := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => exact (zero_add zero).symm
  | basis _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change add (bind (fun a => add (f a) (g a)) (Quot.mk _ t₁))
               (bind (fun a => add (f a) (g a)) (Quot.mk _ t₂)) =
           add (add (bind f (Quot.mk _ t₁)) (bind f (Quot.mk _ t₂)))
               (add (bind g (Quot.mk _ t₁)) (bind g (Quot.mk _ t₂)))
    rw [ih₁, ih₂, add_assoc, add_assoc]
    apply congrArg (add _)
    rw [← add_assoc (bind g (Quot.mk _ t₁)), add_comm (bind g (Quot.mk _ t₁)), add_assoc]
  | smul r t ih =>
    change smul r (bind (fun a => add (f a) (g a)) (Quot.mk _ t)) =
      add (smul r (bind f (Quot.mk _ t))) (smul r (bind g (Quot.mk _ t)))
    rw [ih, smul_add]

private def bind_smul_fn (r : k.Carrier) (f : α → FreeMod k β) (x : FreeMod k α) :
    bind (fun a => smul r (f a)) x = smul r (bind f x) := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => exact (smul_zero r).symm
  | basis _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change add (bind (fun a => smul r (f a)) (Quot.mk _ t₁))
               (bind (fun a => smul r (f a)) (Quot.mk _ t₂)) =
           smul r (add (bind f (Quot.mk _ t₁)) (bind f (Quot.mk _ t₂)))
    rw [ih₁, ih₂, smul_add]
  | smul s t ih =>
    change smul s (bind (fun a => smul r (f a)) (Quot.mk _ t)) =
      smul r (smul s (bind f (Quot.mk _ t)))
    rw [ih, ← mul_smul, k.mul_comm s r, mul_smul]

/-- Fubini / commutativity of independent `bind`s (bilinearity over commutative ring `k`). -/
private def bind_comm (f : α → β → FreeMod k γ) (x : FreeMod k α) (y : FreeMod k β) :
    bind (fun a => bind (fun b => f a b) y) x =
    bind (fun b => bind (fun a => f a b) x) y := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => exact (bind_zero_fn y).symm
  | basis a => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change add (bind (fun a => bind (fun b => f a b) y) (Quot.mk _ t₁))
               (bind (fun a => bind (fun b => f a b) y) (Quot.mk _ t₂)) =
           bind (fun b => add (bind (fun a => f a b) (Quot.mk _ t₁))
                              (bind (fun a => f a b) (Quot.mk _ t₂))) y
    rw [ih₁, ih₂, bind_add_fn]
  | smul r t ih =>
    change smul r (bind (fun a => bind (fun b => f a b) y) (Quot.mk _ t)) =
      bind (fun b => smul r (bind (fun a => f a b) (Quot.mk _ t))) y
    rw [ih, bind_smul_fn]

private def map_basis (k : CommRingData) (g : α → β) (a : α) : @map k _ _ g (basis a) = basis (g a) := rfl

end FreeMod

/-! ### 2. Kleisli `k`-Linear Maps and Isomorphisms -/

abbrev LinMap (k : CommRingData) (α β : Type) : Type := α → FreeMod k β

namespace LinMap

variable {k : CommRingData} {α β γ : Type}

def id {k : CommRingData} {α : Type} : LinMap k α α := FreeMod.basis

def comp (g : LinMap k β γ) (f : LinMap k α β) : LinMap k α γ :=
  fun a => FreeMod.bind g (f a)

private def id_comp (f : LinMap k α β) : comp (k := k) id f = f :=
  funext fun a => FreeMod.bind_id (f a)

private def comp_id (f : LinMap k α β) : comp (k := k) f id = f := rfl

private def comp_assoc {δ : Type} (h : LinMap k γ δ) (g : LinMap k β γ) (f : LinMap k α β) :
    comp (comp h g) f = comp h (comp g f) :=
  funext fun a => (FreeMod.bind_bind h g (f a)).symm

end LinMap

structure LinIso (k : CommRingData) (α β : Type) where
  toFun : LinMap k α β
  invFun : LinMap k β α
  inv_comp : LinMap.comp invFun toFun = LinMap.id
  comp_inv : LinMap.comp toFun invFun = LinMap.id

/-! ### 3. Braided Fusion Data and Gauge Equivalence -/

structure BraidedFusionData (k : CommRingData) where
  I : Type
  unit : I
  V : I → I → I → Type
  leftUnit : ∀ (a c : I), LinIso k (V unit a c) (PLift (a = c))
  rightUnit : ∀ (a c : I), LinIso k (V a unit c) (PLift (a = c))
  F : ∀ (a b c d : I),
    LinIso k (Σ e : I, V a b e × V e c d) (Σ f : I, V b c f × V a f d)
  R : ∀ (a b c : I), LinIso k (V a b c) (V b a c)
  pentagon : ∀ (a b c d g : I) (p q : I) (μ₁ : V a b q) (μ₂ : V q c p) (μ₃ : V p d g),
    FreeMod.bind
      (fun ⟨r, μbc, μar⟩ =>
        FreeMod.bind
          (fun ⟨t, μrd, μat⟩ =>
            FreeMod.bind
              (fun ⟨s, μcd, μbs⟩ => FreeMod.basis (⟨t, μat, ⟨s, μcd, μbs⟩⟩ :
                Σ t : I, V a t g × Σ s : I, V c d s × V b s t))
              ((F b c d t).toFun ⟨r, μbc, μrd⟩))
          ((F a r d g).toFun ⟨p, μar, μ₃⟩))
      ((F a b c p).toFun ⟨q, μ₁, μ₂⟩) =
    FreeMod.bind
      (fun ⟨s, μcd, μqs⟩ =>
        FreeMod.bind
          (fun ⟨t, μbs, μat⟩ => FreeMod.basis (⟨t, μat, ⟨s, μcd, μbs⟩⟩ :
            Σ t : I, V a t g × Σ s : I, V c d s × V b s t))
          ((F a b s g).toFun ⟨q, μ₁, μqs⟩))
      ((F q c d g).toFun ⟨p, μ₂, μ₃⟩)
  triangle : ∀ (a b c e : I) (μ₁ : V a unit e) (μ₂ : V e b c),
    FreeMod.bind
      (fun ⟨f, μub, μaf⟩ =>
        FreeMod.bind (fun h : PLift (b = f) => FreeMod.basis (h.down ▸ μaf : V a b c))
          ((leftUnit b f).toFun μub))
      ((F a unit b c).toFun ⟨e, μ₁, μ₂⟩) =
    FreeMod.bind (fun h : PLift (a = e) => FreeMod.basis (h.down ▸ μ₂ : V a b c))
      ((rightUnit a e).toFun μ₁)
  hexagon1 : ∀ (a b c d e : I) (μ₁ : V a b e) (μ₂ : V e c d),
    FreeMod.bind
      (fun ⟨f, μbc, μaf⟩ =>
        FreeMod.bind
          (fun μfa => (F b c a d).toFun ⟨f, μbc, μfa⟩)
          ((R a f d).toFun μaf))
      ((F a b c d).toFun ⟨e, μ₁, μ₂⟩) =
    FreeMod.bind
      (fun μba =>
        FreeMod.bind
          (fun ⟨f, μac, μbf⟩ =>
            FreeMod.bind
              (fun μca => FreeMod.basis (⟨f, μca, μbf⟩ : Σ f : I, V c a f × V b f d))
              ((R a c f).toFun μac))
          ((F b a c d).toFun ⟨e, μba, μ₂⟩))
      ((R a b e).toFun μ₁)
  hexagon2 : ∀ (a b c d f : I) (μ₁ : V b c f) (μ₂ : V a f d),
    FreeMod.bind
      (fun ⟨e, μab, μec⟩ =>
        FreeMod.bind
          (fun μce => (F c a b d).invFun ⟨e, μab, μce⟩)
          ((R e c d).toFun μec))
      ((F a b c d).invFun ⟨f, μ₁, μ₂⟩) =
    FreeMod.bind
      (fun μcb =>
        FreeMod.bind
          (fun ⟨e, μac, μeb⟩ =>
            FreeMod.bind
              (fun μca => FreeMod.basis (⟨e, μca, μeb⟩ : Σ e : I, V c a e × V e b d))
              ((R a c e).toFun μac))
          ((F a c b d).invFun ⟨f, μcb, μ₂⟩))
      ((R b c f).toFun μ₁)

structure GaugeEquiv {k : CommRingData} (D₁ D₂ : BraidedFusionData k) where
  σ : D₁.I ≃ D₂.I
  map_unit : σ D₁.unit = D₂.unit
  u : ∀ (a b c : D₁.I), LinIso k (D₁.V a b c) (D₂.V (σ a) (σ b) (σ c))
  u_leftUnit : ∀ (a c : D₁.I) (μ : D₁.V D₁.unit a c),
    FreeMod.bind (fun ν => (D₂.leftUnit (σ a) (σ c)).toFun (map_unit ▸ ν))
      ((u D₁.unit a c).toFun μ) =
    FreeMod.map (fun h : PLift (a = c) => PLift.up (congrArg σ h.down))
      ((D₁.leftUnit a c).toFun μ)
  u_rightUnit : ∀ (a c : D₁.I) (μ : D₁.V a D₁.unit c),
    FreeMod.bind (fun ν => (D₂.rightUnit (σ a) (σ c)).toFun (map_unit ▸ ν))
      ((u a D₁.unit c).toFun μ) =
    FreeMod.map (fun h : PLift (a = c) => PLift.up (congrArg σ h.down))
      ((D₁.rightUnit a c).toFun μ)
  u_F : ∀ (a b c d e : D₁.I) (μ₁ : D₁.V a b e) (μ₂ : D₁.V e c d),
    FreeMod.bind
      (fun ⟨f, νbc, νaf⟩ =>
        FreeMod.bind
          (fun wbc => FreeMod.map (fun waf => (⟨σ f, wbc, waf⟩ :
            Σ f' : D₂.I, D₂.V (σ b) (σ c) f' × D₂.V (σ a) f' (σ d)))
            ((u a f d).toFun νaf))
          ((u b c f).toFun νbc))
      ((D₁.F a b c d).toFun ⟨e, μ₁, μ₂⟩) =
    FreeMod.bind
      (fun w₁ =>
        FreeMod.bind
          (fun w₂ => (D₂.F (σ a) (σ b) (σ c) (σ d)).toFun ⟨σ e, w₁, w₂⟩)
          ((u e c d).toFun μ₂))
      ((u a b e).toFun μ₁)
  u_R : ∀ (a b c : D₁.I) (μ : D₁.V a b c),
    FreeMod.bind (u b a c).toFun ((D₁.R a b c).toFun μ) =
    FreeMod.bind (D₂.R (σ a) (σ b) (σ c)).toFun ((u a b c).toFun μ)

/-! ### 4. Braided Monoidal Categories & Equivalences -/

structure BraidedMonoidalCat (k : CommRingData) where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂}, Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂}
      (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
      tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  unitObj : Obj
  assocHom : ∀ X Y Z, Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assocInv : ∀ X Y Z, Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  assoc_inv_hom : ∀ X Y Z, comp (assocInv X Y Z) (assocHom X Y Z) = id _
  assoc_hom_inv : ∀ X Y Z, comp (assocHom X Y Z) (assocInv X Y Z) = id _
  assoc_nat : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂}
      (f : Hom X₁ X₂) (g : Hom Y₁ Y₂) (h : Hom Z₁ Z₂),
      comp (assocHom X₂ Y₂ Z₂) (tensorHom (tensorHom f g) h) =
      comp (tensorHom f (tensorHom g h)) (assocHom X₁ Y₁ Z₁)
  leftUnitHom : ∀ X, Hom (tensorObj unitObj X) X
  leftUnitInv : ∀ X, Hom X (tensorObj unitObj X)
  leftUnit_inv_hom : ∀ X, comp (leftUnitInv X) (leftUnitHom X) = id _
  leftUnit_hom_inv : ∀ X, comp (leftUnitHom X) (leftUnitInv X) = id _
  leftUnit_nat : ∀ {X Y} (f : Hom X Y),
    comp (leftUnitHom Y) (tensorHom (id unitObj) f) = comp f (leftUnitHom X)
  rightUnitHom : ∀ X, Hom (tensorObj X unitObj) X
  rightUnitInv : ∀ X, Hom X (tensorObj X unitObj)
  rightUnit_inv_hom : ∀ X, comp (rightUnitInv X) (rightUnitHom X) = id _
  rightUnit_hom_inv : ∀ X, comp (rightUnitHom X) (rightUnitInv X) = id _
  rightUnit_nat : ∀ {X Y} (f : Hom X Y),
    comp (rightUnitHom Y) (tensorHom f (id unitObj)) = comp f (rightUnitHom X)
  pentagon : ∀ W X Y Z,
    comp (tensorHom (id W) (assocHom X Y Z))
      (comp (assocHom W (tensorObj X Y) Z) (tensorHom (assocHom W X Y) (id Z))) =
    comp (assocHom W X (tensorObj Y Z)) (assocHom (tensorObj W X) Y Z)
  triangle : ∀ X Y,
    comp (tensorHom (id X) (leftUnitHom Y)) (assocHom X unitObj Y) =
    tensorHom (rightUnitHom X) (id Y)
  braidHom : ∀ X Y, Hom (tensorObj X Y) (tensorObj Y X)
  braidInv : ∀ X Y, Hom (tensorObj Y X) (tensorObj X Y)
  braid_inv_hom : ∀ X Y, comp (braidInv X Y) (braidHom X Y) = id _
  braid_hom_inv : ∀ X Y, comp (braidHom X Y) (braidInv X Y) = id _
  braid_nat : ∀ {X₁ X₂ Y₁ Y₂} (f : Hom X₁ X₂) (g : Hom Y₁ Y₂),
    comp (braidHom X₂ Y₂) (tensorHom f g) = comp (tensorHom g f) (braidHom X₁ Y₁)
  hexagon1 : ∀ X Y Z,
    comp (assocHom Y Z X) (comp (braidHom X (tensorObj Y Z)) (assocHom X Y Z)) =
    comp (tensorHom (id Y) (braidHom X Z))
      (comp (assocHom Y X Z) (tensorHom (braidHom X Y) (id Z)))
  hexagon2 : ∀ X Y Z,
    comp (assocInv Z X Y) (comp (braidHom (tensorObj X Y) Z) (assocInv X Y Z)) =
    comp (tensorHom (braidHom X Z) (id Y))
      (comp (assocInv X Z Y) (tensorHom (id X) (braidHom Y Z)))

structure CatIso {k : CommRingData} (C : BraidedMonoidalCat k) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

structure BraidedMonoidalEquiv {k : CommRingData} (C₁ C₂ : BraidedMonoidalCat k) where
  onObj : C₁.Obj → C₂.Obj
  onHom : ∀ {X Y}, C₁.Hom X Y → C₂.Hom (onObj X) (onObj Y)
  map_id : ∀ X, onHom (C₁.id X) = C₂.id (onObj X)
  map_comp : ∀ {X Y Z} (g : C₁.Hom Y Z) (f : C₁.Hom X Y),
    onHom (C₁.comp g f) = C₂.comp (onHom g) (onHom f)
  invObj : C₂.Obj → C₁.Obj
  invHom : ∀ {X Y}, C₂.Hom X Y → C₁.Hom (invObj X) (invObj Y)
  inv_map_id : ∀ X, invHom (C₂.id X) = C₁.id (invObj X)
  inv_map_comp : ∀ {X Y Z} (g : C₂.Hom Y Z) (f : C₂.Hom X Y),
    invHom (C₂.comp g f) = C₁.comp (invHom g) (invHom f)
  unitIso : ∀ X, CatIso C₁ X (invObj (onObj X))
  unitIso_nat : ∀ {X Y} (f : C₁.Hom X Y),
    C₁.comp (unitIso Y).hom f = C₁.comp (invHom (onHom f)) (unitIso X).hom
  counitIso : ∀ Y, CatIso C₂ (onObj (invObj Y)) Y
  counitIso_nat : ∀ {X Y} (g : C₂.Hom X Y),
    C₂.comp g (counitIso X).hom = C₂.comp (counitIso Y).hom (onHom (invHom g))
  J : ∀ X Y, CatIso C₂ (C₂.tensorObj (onObj X) (onObj Y)) (onObj (C₁.tensorObj X Y))
  J_nat : ∀ {X₁ X₂ Y₁ Y₂} (f : C₁.Hom X₁ X₂) (g : C₁.Hom Y₁ Y₂),
    C₂.comp (J X₂ Y₂).hom (C₂.tensorHom (onHom f) (onHom g)) =
    C₂.comp (onHom (C₁.tensorHom f g)) (J X₁ Y₁).hom
  J₀ : CatIso C₂ C₂.unitObj (onObj C₁.unitObj)
  J_assoc : ∀ X Y Z,
    C₂.comp (onHom (C₁.assocHom X Y Z))
      (C₂.comp (J (C₁.tensorObj X Y) Z).hom (C₂.tensorHom (J X Y).hom (C₂.id (onObj Z)))) =
    C₂.comp (J X (C₁.tensorObj Y Z)).hom
      (C₂.comp (C₂.tensorHom (C₂.id (onObj X)) (J Y Z).hom)
        (C₂.assocHom (onObj X) (onObj Y) (onObj Z)))
  J_leftUnit : ∀ X,
    C₂.comp (onHom (C₁.leftUnitHom X))
      (C₂.comp (J C₁.unitObj X).hom (C₂.tensorHom J₀.hom (C₂.id (onObj X)))) =
    C₂.leftUnitHom (onObj X)
  J_rightUnit : ∀ X,
    C₂.comp (onHom (C₁.rightUnitHom X))
      (C₂.comp (J X C₁.unitObj).hom (C₂.tensorHom (C₂.id (onObj X)) J₀.hom)) =
    C₂.rightUnitHom (onObj X)
  J_braid : ∀ X Y,
    C₂.comp (onHom (C₁.braidHom X Y)) (J X Y).hom =
    C₂.comp (J Y X).hom (C₂.braidHom (onObj X) (onObj Y))

/-! ### 5. Constructive Reconstruction `catOf D : BraidedMonoidalCat k` -/

abbrev GradedObj (I : Type) : Type 1 := I → Type

abbrev GradedHom (k : CommRingData) {I : Type} (X Y : GradedObj I) : Type :=
  ∀ i : I, LinMap k (X i) (Y i)

abbrev simpleObj {I : Type} (a : I) : GradedObj I := fun i => PLift (a = i)

abbrev fusionTensorObj {k : CommRingData} (D : BraidedFusionData k)
    (X Y : GradedObj D.I) : GradedObj D.I :=
  fun c => Σ a : D.I, Σ b : D.I, X a × Y b × D.V a b c

def fusionTensorHom {k : CommRingData} (D : BraidedFusionData k)
    {X₁ Y₁ X₂ Y₂ : GradedObj D.I}
    (f : GradedHom k X₁ Y₁) (g : GradedHom k X₂ Y₂) :
    GradedHom k (fusionTensorObj D X₁ X₂) (fusionTensorObj D Y₁ Y₂) :=
  fun _ ⟨a, b, x, y, μ⟩ =>
    FreeMod.bind (fun x' => FreeMod.map (fun y' => (⟨a, b, x', y', μ⟩ :
      Σ a b, Y₁ a × Y₂ b × D.V a b _)) (g b y)) (f a x)

def fusionAssocHom {k : CommRingData} (D : BraidedFusionData k)
    (X Y Z : GradedObj D.I) :
    GradedHom k (fusionTensorObj D (fusionTensorObj D X Y) Z)
                (fusionTensorObj D X (fusionTensorObj D Y Z)) :=
  fun d ⟨e, c, ⟨a, b, x, y, μ₁⟩, z, μ₂⟩ =>
    FreeMod.map (fun ⟨f, νbc, νaf⟩ => ⟨a, f, x, ⟨b, c, y, z, νbc⟩, νaf⟩)
      ((D.F a b c d).toFun ⟨e, μ₁, μ₂⟩)

def fusionAssocInv {k : CommRingData} (D : BraidedFusionData k)
    (X Y Z : GradedObj D.I) :
    GradedHom k (fusionTensorObj D X (fusionTensorObj D Y Z))
                (fusionTensorObj D (fusionTensorObj D X Y) Z) :=
  fun d ⟨a, f, x, ⟨b, c, y, z, νbc⟩, νaf⟩ =>
    FreeMod.map (fun ⟨e, μ₁, μ₂⟩ => ⟨e, c, ⟨a, b, x, y, μ₁⟩, z, μ₂⟩)
      ((D.F a b c d).invFun ⟨f, νbc, νaf⟩)

def fusionLeftUnitHom {k : CommRingData} (D : BraidedFusionData k)
    (X : GradedObj D.I) :
    GradedHom k (fusionTensorObj D (simpleObj D.unit) X) X :=
  fun c ⟨_, a, hu, x, μ⟩ =>
    FreeMod.map (fun h : PLift (a = c) => h.down ▸ x)
      ((D.leftUnit a c).toFun (hu.down ▸ μ))

def fusionLeftUnitInv {k : CommRingData} (D : BraidedFusionData k)
    (X : GradedObj D.I) :
    GradedHom k X (fusionTensorObj D (simpleObj D.unit) X) :=
  fun c x =>
    FreeMod.map (fun μ => ⟨D.unit, c, PLift.up rfl, x, μ⟩)
      ((D.leftUnit c c).invFun (PLift.up rfl))

def fusionRightUnitHom {k : CommRingData} (D : BraidedFusionData k)
    (X : GradedObj D.I) :
    GradedHom k (fusionTensorObj D X (simpleObj D.unit)) X :=
  fun c ⟨a, _, x, hu, μ⟩ =>
    FreeMod.map (fun h : PLift (a = c) => h.down ▸ x)
      ((D.rightUnit a c).toFun (hu.down ▸ μ))

def fusionRightUnitInv {k : CommRingData} (D : BraidedFusionData k)
    (X : GradedObj D.I) :
    GradedHom k X (fusionTensorObj D X (simpleObj D.unit)) :=
  fun c x =>
    FreeMod.map (fun μ => ⟨c, D.unit, x, PLift.up rfl, μ⟩)
      ((D.rightUnit c c).invFun (PLift.up rfl))

def fusionBraidHom {k : CommRingData} (D : BraidedFusionData k)
    (X Y : GradedObj D.I) :
    GradedHom k (fusionTensorObj D X Y) (fusionTensorObj D Y X) :=
  fun c ⟨a, b, x, y, μ⟩ =>
    FreeMod.map (fun ν => ⟨b, a, y, x, ν⟩) ((D.R a b c).toFun μ)

def fusionBraidInv {k : CommRingData} (D : BraidedFusionData k)
    (X Y : GradedObj D.I) :
    GradedHom k (fusionTensorObj D Y X) (fusionTensorObj D X Y) :=
  fun c ⟨b, a, y, x, ν⟩ =>
    FreeMod.map (fun μ => ⟨a, b, x, y, μ⟩) ((D.R a b c).invFun ν)

/-- Constructive reconstruction of a full `k`-linear braided monoidal category from any
    braided fusion datum `D` (fusion rules + `F`-symbols + `R`-symbols). -/
def catOf {k : CommRingData} (D : BraidedFusionData k) : BraidedMonoidalCat k where
  Obj := GradedObj D.I
  Hom X Y := GradedHom k X Y
  id _ _ := LinMap.id
  comp g f i := LinMap.comp (g i) (f i)
  id_comp f := funext fun i => LinMap.id_comp (f i)
  comp_id _ := rfl
  comp_assoc h g f := funext fun i => LinMap.comp_assoc (h i) (g i) (f i)
  tensorObj := fusionTensorObj D
  tensorHom := fusionTensorHom D
  tensor_id X Y := funext fun c => funext fun ⟨a, b, x, y, μ⟩ => rfl
  tensor_comp g₁ f₁ g₂ f₂ := funext fun c => funext fun ⟨a, b, x, y, μ⟩ => by
    simp only [LinMap.comp, fusionTensorHom, FreeMod.map, FreeMod.bind_bind, FreeMod.bind_basis]
    apply FreeMod.bind_congr; intro x'
    rw [FreeMod.bind_comm]
  unitObj := simpleObj D.unit
  assocHom := fusionAssocHom D
  assocInv := fusionAssocInv D
  assoc_inv_hom X Y Z := funext fun d => funext fun ⟨e, c, ⟨a, b, x, y, μ₁⟩, z, μ₂⟩ => by
    have h := congrArg (FreeMod.map (fun q : Σ e', D.V a b e' × D.V e' c d =>
      (⟨q.1, c, ⟨a, b, x, y, q.2.1⟩, z, q.2.2⟩ : fusionTensorObj D (fusionTensorObj D X Y) Z d)))
      (congrFun (D.F a b c d).inv_comp ⟨e, μ₁, μ₂⟩)
    simpa only [LinMap.comp, LinMap.id, fusionAssocHom, fusionAssocInv, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis] using h
  assoc_hom_inv X Y Z := funext fun d => funext fun ⟨a, f, x, ⟨b, c, y, z, νbc⟩, νaf⟩ => by
    have h := congrArg (FreeMod.map (fun q : Σ f', D.V b c f' × D.V a f' d =>
      (⟨a, q.1, x, ⟨b, c, y, z, q.2.1⟩, q.2.2⟩ : fusionTensorObj D X (fusionTensorObj D Y Z) d)))
      (congrFun (D.F a b c d).comp_inv ⟨f, νbc, νaf⟩)
    simpa only [LinMap.comp, LinMap.id, fusionAssocHom, fusionAssocInv, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis] using h
  assoc_nat f g h := funext fun d => funext fun ⟨e, c, ⟨a, b, x, y, μ₁⟩, z, μ₂⟩ => by
    simp only [LinMap.comp, fusionAssocHom, fusionTensorHom, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis]
    symm
    rw [FreeMod.bind_comm]; apply FreeMod.bind_congr; intro x'
    rw [FreeMod.bind_comm]; apply FreeMod.bind_congr; intro y'
    rw [FreeMod.bind_comm]
  leftUnitHom := fusionLeftUnitHom D
  leftUnitInv := fusionLeftUnitInv D
  leftUnit_inv_hom X := funext fun c => funext fun ⟨u, a, hu, x, μ⟩ => by
    rcases hu with ⟨rfl⟩
    have h := congrArg (FreeMod.map (fun ν : D.V D.unit a c =>
      (⟨D.unit, a, PLift.up rfl, x, ν⟩ : fusionTensorObj D (simpleObj D.unit) X c)))
      (congrFun (D.leftUnit a c).inv_comp μ)
    simp only [LinMap.comp, LinMap.id, fusionLeftUnitHom, fusionLeftUnitInv, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis] at h ⊢
    refine Eq.trans ?_ h
    apply FreeMod.bind_congr; intro ⟨h'⟩; subst h'; rfl
  leftUnit_hom_inv X := funext fun c => funext fun x => by
    have h := congrArg (FreeMod.map (fun h' : PLift (c = c) => h'.down ▸ x))
      (congrFun (D.leftUnit c c).comp_inv (PLift.up rfl))
    simpa only [LinMap.comp, LinMap.id, fusionLeftUnitHom, fusionLeftUnitInv, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis] using h
  leftUnit_nat f := funext fun c => funext fun ⟨u, a, hu, x, μ⟩ => by
    rcases hu with ⟨rfl⟩
    simp only [LinMap.comp, LinMap.id, fusionLeftUnitHom, fusionTensorHom, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis]
    rw [FreeMod.bind_comm]
    apply FreeMod.bind_congr; intro ⟨h'⟩; subst h'; exact FreeMod.bind_id (f a x)
  rightUnitHom := fusionRightUnitHom D
  rightUnitInv := fusionRightUnitInv D
  rightUnit_inv_hom X := funext fun c => funext fun ⟨a, u, x, hu, μ⟩ => by
    rcases hu with ⟨rfl⟩
    have h := congrArg (FreeMod.map (fun ν : D.V a D.unit c =>
      (⟨a, D.unit, x, PLift.up rfl, ν⟩ : fusionTensorObj D X (simpleObj D.unit) c)))
      (congrFun (D.rightUnit a c).inv_comp μ)
    simp only [LinMap.comp, LinMap.id, fusionRightUnitHom, fusionRightUnitInv, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis] at h ⊢
    refine Eq.trans ?_ h
    apply FreeMod.bind_congr; intro ⟨h'⟩; subst h'; rfl
  rightUnit_hom_inv X := funext fun c => funext fun x => by
    have h := congrArg (FreeMod.map (fun h' : PLift (c = c) => h'.down ▸ x))
      (congrFun (D.rightUnit c c).comp_inv (PLift.up rfl))
    simpa only [LinMap.comp, LinMap.id, fusionRightUnitHom, fusionRightUnitInv, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis] using h
  rightUnit_nat f := funext fun c => funext fun ⟨a, u, x, hu, μ⟩ => by
    rcases hu with ⟨rfl⟩
    simp only [LinMap.comp, LinMap.id, fusionRightUnitHom, fusionTensorHom, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis]
    rw [FreeMod.bind_comm]
    apply FreeMod.bind_congr; intro ⟨h'⟩; subst h'; exact FreeMod.bind_id (f a x)
  pentagon W X Y Z := funext fun g => funext fun ⟨p, d, ⟨q, c, ⟨a, b, w, x, μ₁⟩, y, μ₂⟩, z, μ₃⟩ => by
    have hP := D.pentagon a b c d g p q μ₁ μ₂ μ₃
    have hLift := congrArg (FreeMod.map (fun ⟨t, μat, ⟨s, μcd, μbs⟩⟩ =>
      (⟨a, t, w, ⟨b, s, x, ⟨c, d, y, z, μcd⟩, μbs⟩, μat⟩ :
        fusionTensorObj D W (fusionTensorObj D X (fusionTensorObj D Y Z)) g))) hP
    refine Eq.trans ?_ (hLift.trans ?_)
    · simp only [LinMap.comp, LinMap.id, fusionAssocHom, fusionTensorHom, FreeMod.map,
        FreeMod.bind_bind, FreeMod.bind_basis]
    · simp only [LinMap.comp, fusionAssocHom, FreeMod.map,
        FreeMod.bind_bind, FreeMod.bind_basis]
  triangle X Y := funext fun c => funext fun ⟨e, b, ⟨a, u, x, hu, μ₁⟩, y, μ₂⟩ => by
    rcases hu with ⟨rfl⟩
    have hT := D.triangle a b c e μ₁ μ₂
    have hLift := congrArg (FreeMod.map (fun μ : D.V a b c =>
      (⟨a, b, x, y, μ⟩ : fusionTensorObj D X Y c))) hT
    refine Eq.trans ?_ (hLift.trans ?_)
    · simp only [LinMap.comp, LinMap.id, fusionAssocHom, fusionLeftUnitHom, fusionTensorHom,
        FreeMod.map, FreeMod.bind_bind, FreeMod.bind_basis]
      apply FreeMod.bind_congr; intro ⟨f, μub, μaf⟩
      dsimp only
      apply FreeMod.bind_congr; intro ⟨h'⟩; subst h'; rfl
    · simp only [LinMap.id, fusionRightUnitHom, fusionTensorHom,
        FreeMod.map, FreeMod.bind_bind, FreeMod.bind_basis]
      apply FreeMod.bind_congr; intro ⟨h'⟩; subst h'; rfl
  braidHom := fusionBraidHom D
  braidInv := fusionBraidInv D
  braid_inv_hom X Y := funext fun c => funext fun ⟨a, b, x, y, μ⟩ => by
    have h := congrArg (FreeMod.map (fun μ' : D.V a b c =>
      (⟨a, b, x, y, μ'⟩ : fusionTensorObj D X Y c))) (congrFun (D.R a b c).inv_comp μ)
    simpa only [LinMap.comp, LinMap.id, fusionBraidHom, fusionBraidInv, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis] using h
  braid_hom_inv X Y := funext fun c => funext fun ⟨b, a, y, x, ν⟩ => by
    have h := congrArg (FreeMod.map (fun ν' : D.V b a c =>
      (⟨b, a, y, x, ν'⟩ : fusionTensorObj D Y X c))) (congrFun (D.R a b c).comp_inv ν)
    simpa only [LinMap.comp, LinMap.id, fusionBraidHom, fusionBraidInv, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis] using h
  braid_nat f g := funext fun c => funext fun ⟨a, b, x, y, μ⟩ => by
    simp only [LinMap.comp, fusionBraidHom, fusionTensorHom, FreeMod.map,
      FreeMod.bind_bind, FreeMod.bind_basis]
    have h1 : FreeMod.bind (fun x' => FreeMod.bind (fun y' =>
        FreeMod.bind (fun ν => FreeMod.basis (⟨b, a, y', x', ν⟩ : fusionTensorObj D _ _ c))
          ((D.R a b c).toFun μ)) (g b y)) (f a x) =
      FreeMod.bind (fun x' => FreeMod.bind (fun ν =>
        FreeMod.bind (fun y' => FreeMod.basis (⟨b, a, y', x', ν⟩ : fusionTensorObj D _ _ c))
          (g b y)) ((D.R a b c).toFun μ)) (f a x) := by
      apply FreeMod.bind_congr; intro x'; exact FreeMod.bind_comm _ (g b y) ((D.R a b c).toFun μ)
    refine h1.trans ((FreeMod.bind_comm _ (f a x) ((D.R a b c).toFun μ)).trans ?_)
    apply FreeMod.bind_congr; intro ν
    exact FreeMod.bind_comm _ (f a x) (g b y)
  hexagon1 X Y Z := funext fun d => funext fun ⟨e, c, ⟨a, b, x, y, μ₁⟩, z, μ₂⟩ => by
    dsimp only [LinMap.comp, LinMap.id, fusionAssocHom, fusionBraidHom, fusionTensorHom, FreeMod.map]
    have hH := D.hexagon1 a b c d e μ₁ μ₂
    have hLift := congrArg (FreeMod.map (fun ⟨f, μca, μbf⟩ =>
      (⟨b, f, y, ⟨c, a, z, x, μca⟩, μbf⟩ :
        fusionTensorObj D Y (fusionTensorObj D Z X) d))) hH
    dsimp only [FreeMod.map] at hLift
    rw [FreeMod.bind_bind, FreeMod.bind_bind] at hLift
    refine Eq.trans ?_ (hLift.trans ?_)
    · simp only [fusionBraidHom, fusionAssocHom, FreeMod.map, FreeMod.bind_bind, FreeMod.bind_basis]
    · simp only [fusionTensorHom, fusionBraidHom, fusionAssocHom, FreeMod.map, FreeMod.bind_bind, FreeMod.bind_basis]
  hexagon2 X Y Z := funext fun d => funext fun ⟨a, f, x, ⟨b, c, y, z, μ₁⟩, μ₂⟩ => by
    dsimp only [LinMap.comp, LinMap.id, fusionAssocInv, fusionBraidHom, fusionTensorHom, FreeMod.map]
    have hH := D.hexagon2 a b c d f μ₁ μ₂
    have hLift := congrArg (FreeMod.map (fun ⟨e, μca, μeb⟩ =>
      (⟨e, b, ⟨c, a, z, x, μca⟩, y, μeb⟩ :
        fusionTensorObj D (fusionTensorObj D Z X) Y d))) hH
    dsimp only [FreeMod.map] at hLift
    rw [FreeMod.bind_bind, FreeMod.bind_bind] at hLift
    refine Eq.trans ?_ (hLift.trans ?_)
    · simp only [fusionBraidHom, fusionAssocInv, FreeMod.map, FreeMod.bind_bind, FreeMod.bind_basis]
    · simp only [fusionTensorHom, fusionBraidHom, fusionAssocInv, FreeMod.map, FreeMod.bind_bind, FreeMod.bind_basis]

/-! ### 6. Simple-Object Relabeling Compatibility -/

def relabelObj {I₁ I₂ : Type} (σ : I₁ ≃ I₂) (X : GradedObj I₁) : GradedObj I₂ :=
  fun j => X (σ.symm j)

def relabelHom {k : CommRingData} {I₁ I₂ : Type} (σ : I₁ ≃ I₂)
    {X Y : GradedObj I₁} (f : GradedHom k X Y) :
    GradedHom k (relabelObj σ X) (relabelObj σ Y) :=
  fun j => f (σ.symm j)

/-- Compatibility of a braided monoidal equivalence `E : catOf D₁ ≃ catOf D₂` with a
    simple-object bijection `σ : D₁.I ≃ D₂.I`: a natural isomorphism `θ X : E.onObj X ≅ relabelObj σ X`. -/
structure SimpleRelabeling {k : CommRingData} {D₁ D₂ : BraidedFusionData k}
    (E : BraidedMonoidalEquiv (catOf D₁) (catOf D₂)) (σ : D₁.I ≃ D₂.I) where
  iso : ∀ X : GradedObj D₁.I, CatIso (catOf D₂) (E.onObj X) (relabelObj σ X)
  nat : ∀ {X Y : GradedObj D₁.I} (f : GradedHom k X Y),
    (catOf D₂).comp (iso Y).hom (E.onHom f) =
    (catOf D₂).comp (relabelHom σ f) (iso X).hom

/-! ### 7. Explicit Non-Degenerate Witnesses over `ℤ` -/

def intRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

abbrev GroupV {G : Type} (op : G → G → G) (a b c : G) : Type := PLift (op a b = c)

def boolSign (b : Bool) : intRing.Carrier := if b then (-1 : Int) else (1 : Int)

private def boolSign_sq (b : Bool) : intRing.mul (boolSign b) (boolSign b) = intRing.one := by
  cases b <;> rfl

private def sigma_groupV_ext_r {G : Type} {op : G → G → G} {x y z w f₁ f₂ : G}
    (hf : f₁ = f₂) (p₁ : GroupV op x y f₁ × GroupV op z f₁ w)
    (p₂ : GroupV op x y f₂ × GroupV op z f₂ w) :
    (⟨f₁, p₁⟩ : Σ f, GroupV op x y f × GroupV op z f w) = ⟨f₂, p₂⟩ := by
  subst hf; cases p₁ with | mk a₁ b₁ => cases p₂ with | mk a₂ b₂ =>
  cases a₁; cases a₂; cases b₁; cases b₂; rfl

private def sigma_groupV_ext_l {G : Type} {op : G → G → G} {x y z w e₁ e₂ : G}
    (he : e₁ = e₂) (p₁ : GroupV op x y e₁ × GroupV op e₁ z w)
    (p₂ : GroupV op x y e₂ × GroupV op e₂ z w) :
    (⟨e₁, p₁⟩ : Σ e, GroupV op x y e × GroupV op e z w) = ⟨e₂, p₂⟩ := by
  subst he; cases p₁ with | mk a₁ b₁ => cases p₂ with | mk a₂ b₂ =>
  cases a₁; cases a₂; cases b₁; cases b₂; rfl

/-- Generic abelian group braided fusion datum over `ℤ` with trivial `F = 1` and bicharacter
    `R`-symbol `R(a, b) = (-1)^{rSign a b}`. -/
def mkAbelianData {G : Type} (unit : G) (op : G → G → G)
    (h_id_l : ∀ a, op unit a = a) (h_id_r : ∀ a, op a unit = a)
    (h_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (h_comm : ∀ a b, op a b = op b a)
    (rSign : G → G → Bool)
    (hhex1 : ∀ a b c,
      boolSign (rSign a (op b c)) = intRing.mul (boolSign (rSign a b)) (boolSign (rSign a c)))
    (hhex2 : ∀ a b c,
      boolSign (rSign (op a b) c) = intRing.mul (boolSign (rSign a c)) (boolSign (rSign b c))) :
    BraidedFusionData intRing where
  I := G
  unit := unit
  V := GroupV op
  leftUnit a c :=
    { toFun := fun h => FreeMod.basis (PLift.up ((h_id_l a).symm.trans h.down))
      invFun := fun h => FreeMod.basis (PLift.up ((h_id_l a).trans h.down))
      inv_comp := funext fun _ => rfl
      comp_inv := funext fun _ => rfl }
  rightUnit a c :=
    { toFun := fun h => FreeMod.basis (PLift.up ((h_id_r a).symm.trans h.down))
      invFun := fun h => FreeMod.basis (PLift.up ((h_id_r a).trans h.down))
      inv_comp := funext fun _ => rfl
      comp_inv := funext fun _ => rfl }
  F a b c d :=
    { toFun := fun ⟨e, h₁, h₂⟩ =>
        FreeMod.basis ⟨op b c, PLift.up rfl,
          PLift.up ((h_assoc a b c).symm.trans ((congrArg (fun x => op x c) h₁.down).trans h₂.down))⟩
      invFun := fun ⟨f, h₁, h₂⟩ =>
        FreeMod.basis ⟨op a b, PLift.up rfl,
          PLift.up ((h_assoc a b c).trans ((congrArg (op a) h₁.down).trans h₂.down))⟩
      inv_comp := funext fun ⟨e, h₁, h₂⟩ => by cases h₁ with | up he => subst he; rfl
      comp_inv := funext fun ⟨f, h₁, h₂⟩ => by cases h₁ with | up hf => subst hf; rfl }
  R a b c :=
    { toFun := fun h => FreeMod.smul (boolSign (rSign a b)) (FreeMod.basis (PLift.up ((h_comm b a).trans h.down)))
      invFun := fun h => FreeMod.smul (boolSign (rSign a b)) (FreeMod.basis (PLift.up ((h_comm a b).trans h.down)))
      inv_comp := funext fun h => by
        change FreeMod.bind _ (FreeMod.smul _ (FreeMod.basis _)) = FreeMod.basis h
        rw [FreeMod.bind_smul, FreeMod.bind_basis, ← FreeMod.mul_smul, boolSign_sq, FreeMod.one_smul]
      comp_inv := funext fun h => by
        change FreeMod.bind _ (FreeMod.smul _ (FreeMod.basis _)) = FreeMod.basis h
        rw [FreeMod.bind_smul, FreeMod.bind_basis, ← FreeMod.mul_smul, boolSign_sq, FreeMod.one_smul] }
  pentagon a b c d g p q μ₁ μ₂ μ₃ := by
    rcases μ₁ with ⟨rfl⟩; rcases μ₂ with ⟨rfl⟩; rcases μ₃ with ⟨rfl⟩
    change FreeMod.basis _ = FreeMod.basis _
    apply congrArg FreeMod.basis
    have hEq : ∀ {t₁ t₂ : G} (ht : t₁ = t₂)
        (p₁ : GroupV op a t₁ (op (op (op a b) c) d) × Σ s, GroupV op c d s × GroupV op b s t₁)
        (p₂ : GroupV op a t₂ (op (op (op a b) c) d) × Σ s, GroupV op c d s × GroupV op b s t₂),
        p₁.2.1 = p₂.2.1 →
        (⟨t₁, p₁⟩ : Σ t, GroupV op a t (op (op (op a b) c) d) × Σ s, GroupV op c d s × GroupV op b s t) =
        ⟨t₂, p₂⟩ := by
      intro t₁ t₂ ht p₁ p₂ hs
      subst ht
      rcases p₁ with ⟨⟨_⟩, ⟨s₁, ⟨_⟩, ⟨_⟩⟩⟩
      rcases p₂ with ⟨⟨_⟩, ⟨s₂, ⟨_⟩, ⟨_⟩⟩⟩
      cases hs; rfl
    exact hEq (h_assoc b c d) _ _ rfl
  triangle a b c e μ₁ μ₂ := by
    rcases μ₁ with ⟨h₁⟩; rcases μ₂ with ⟨rfl⟩; have he : a = e := (h_id_r a).symm.trans h₁; subst he; rfl
  hexagon1 a b c d e μ₁ μ₂ := by
    rcases μ₁ with ⟨rfl⟩; rcases μ₂ with ⟨rfl⟩
    dsimp only
    rw [FreeMod.bind_basis, FreeMod.bind_smul, FreeMod.bind_basis,
        FreeMod.bind_smul, FreeMod.bind_basis, FreeMod.bind_basis,
        FreeMod.bind_smul, FreeMod.bind_basis, ← FreeMod.mul_smul, hhex1]
    exact congrArg (FreeMod.smul _) (congrArg FreeMod.basis (sigma_groupV_ext_r (h_comm c a) _ _))
  hexagon2 a b c d f μ₁ μ₂ := by
    rcases μ₁ with ⟨rfl⟩; rcases μ₂ with ⟨rfl⟩
    dsimp only
    rw [FreeMod.bind_basis, FreeMod.bind_smul, FreeMod.bind_basis,
        FreeMod.bind_smul, FreeMod.bind_basis, FreeMod.bind_basis,
        FreeMod.bind_smul, FreeMod.bind_basis, ← FreeMod.mul_smul,
        intRing.mul_comm (boolSign (rSign b c)), hhex2]
    exact congrArg (FreeMod.smul _) (congrArg FreeMod.basis (sigma_groupV_ext_l (h_comm c a) _ _))

def z2Op : Bool → Bool → Bool := xor

def kleinOp : (Bool × Bool) → (Bool × Bool) → (Bool × Bool) :=
  fun x y => (xor x.1 y.1, xor x.2 y.2)

/-- Bosonic `Vec_{ℤ/2}` over `ℤ`: trivial `F = 1`, trivial `R = +1`. -/
def vecZ2 : BraidedFusionData intRing :=
  mkAbelianData false z2Op
    (fun a => by cases a <;> rfl)
    (fun a => by cases a <;> rfl)
    (fun a b c => by cases a <;> cases b <;> cases c <;> rfl)
    (fun a b => by cases a <;> cases b <;> rfl)
    (fun _ _ => false)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

/-- Fermionic super-vector spaces `sVec` over `ℤ`: same fusion rules & `F = 1`, `R(ψ, ψ) = -1`. -/
def sVecZ2 : BraidedFusionData intRing :=
  mkAbelianData false z2Op
    (fun a => by cases a <;> rfl)
    (fun a => by cases a <;> rfl)
    (fun a b c => by cases a <;> cases b <;> cases c <;> rfl)
    (fun a b => by cases a <;> cases b <;> rfl)
    (fun a b => a && b)
    (fun a b c => by cases a <;> cases b <;> cases c <;> rfl)
    (fun a b c => by cases a <;> cases b <;> cases c <;> rfl)

/-- Standard `Vec_{ℤ/2 × ℤ/2}` over `ℤ`: trivial `F = 1`, trivial `R = +1`. -/
def kleinStd : BraidedFusionData intRing :=
  mkAbelianData (false, false) kleinOp
    (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)
    (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)
    (fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => by
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl)
    (fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ => by cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl)
    (fun _ _ => false)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

/-- Gauge-twisted `Vec_{ℤ/2 × ℤ/2}` over `ℤ`: trivial `F = 1`, alternating bicharacter
    `R((a₁,a₂), (b₁,b₂)) = (-1)^{a₁b₂ ⊕ a₂b₁}` (strictly distinct from `kleinStd`, yet gauge equivalent!). -/
def kleinTwisted : BraidedFusionData intRing :=
  mkAbelianData (false, false) kleinOp
    (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)
    (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)
    (fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => by
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl)
    (fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ => by cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl)
    (fun x y => xor (x.1 && y.2) (x.2 && y.1))
    (fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => by
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl)
    (fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => by
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl)

/-! ### 8. Main Statement -/

/-- Main theorem for MathOverflow #460494:
    1. Gauge-equivalent braided fusion rings (`(I, unit, V, F, R)`) yield braided monoidally
       equivalent braided tensor categories (`catOf D₁ ≃ catOf D₂`).
    2. Conversely, any braided monoidal equivalence between `catOf D₁` and `catOf D₂` inducing
       a unit-preserving simple-object bijection `σ : D₁.I ≃ D₂.I` yields a gauge equivalence
       `GaugeEquiv D₁ D₂`.
    3. Positive non-degenerate witness: `kleinStd` and `kleinTwisted` over `ℤ` have strictly
       distinct `R`-symbols yet are gauge equivalent and braided monoidally equivalent.
    4. Negative non-degenerate witness: `vecZ2` and `sVecZ2` over `ℤ` share identical fusion
       rules and `F`-symbols, yet admit no gauge equivalence (`IsEmpty (GaugeEquiv vecZ2 sVecZ2)`). -/
theorem main :
    (∀ (k : CommRingData) (D₁ D₂ : BraidedFusionData k),
      GaugeEquiv D₁ D₂ → Nonempty (BraidedMonoidalEquiv (catOf D₁) (catOf D₂))) ∧
    (∀ (k : CommRingData) (D₁ D₂ : BraidedFusionData k)
      (E : BraidedMonoidalEquiv (catOf D₁) (catOf D₂)) (σ : D₁.I ≃ D₂.I),
      σ D₁.unit = D₂.unit → SimpleRelabeling E σ → Nonempty (GaugeEquiv D₁ D₂)) ∧
    ((kleinStd.R (true, false) (false, true) (true, true)).toFun (PLift.up rfl) ≠
        (kleinTwisted.R (true, false) (false, true) (true, true)).toFun (PLift.up rfl) ∧
      Nonempty (GaugeEquiv kleinStd kleinTwisted) ∧
      Nonempty (BraidedMonoidalEquiv (catOf kleinStd) (catOf kleinTwisted))) ∧
    (vecZ2.V = sVecZ2.V ∧
      (∀ a b c d, vecZ2.F a b c d = sVecZ2.F a b c d) ∧
      IsEmpty (GaugeEquiv vecZ2 sVecZ2)) := by
  sorry

end OMA.S_mo_460494
