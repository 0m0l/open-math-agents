import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 128471: Mayer–Vietoris on Fibered Products & Bundle Gerbe 3-Curvature Descent

Given a surjective submersion `π : U → X` (with local sections `s_i` and a subordinate
partition of unity `ρ_i`), the simplicial nerve of fibered products
`U ×_X U ×_X U ⇉ U ×_X U ⇉ U → X`
induces the Čech–submersion sequence on differential `k`-forms:
`0 → Ω^k(X) —π*→ Ω^k(U) —δ₀→ Ω^k(U ×_X U) —δ₁→ Ω^k(U ×_X U ×_X U)`
where `δ₀(λ) = π₂*(λ) - π₁*(λ)` and `δ₁(κ) = π₁₂*(κ) + π₂₃*(κ) - π₁₃*(κ)`.

We formalize:
1. **Exactness of the Fibered-Product Mayer–Vietoris Sequence**: For any functorial
   de Rham complex `Ω` over a commutative ring `R` and any map `π : U → X` equipped
   with sections `s : Fin m → X → U` and a partition of unity `ρ : Fin m → X → R`,
   the sequence is exact at `Ω^k(X)`, `Ω^k(U)`, and `Ω^k(U ×_X U)`.
2. **Bundle Gerbe 3-Curvature Descent (MO-128471 Edit)**: Any closed 2-form `κ` on
   `U ×_X U` satisfying `π₁₂*(κ) + π₂₃*(κ) = π₁₃*(κ)` admits a 2-form `λ` on `U` with
   `κ = π₂*(λ) - π₁*(λ)` and a closed 3-form `ξ` on `X` (`d ξ = 0`) with `d λ = π*(ξ)`.
3. **Cohomological Uniqueness of the 3-Curvature Class `[ξ] ∈ H³(X)`**: Any two choices
   `(λ₁, ξ₁)` and `(λ₂, ξ₂)` differ by an exact 3-form `ξ₂ - ξ₁ = d β` on `X`.
4. **Non-Degenerate Positive Witness**: On `Bool → Unit` with a 2-piece partition of
   unity (`ρ₀ = 2, ρ₁ = -1`), an explicit non-zero closed 2-form cocycle `κ ≠ 0`
   descends to a non-zero curving `λ ≠ 0` and a non-zero closed 3-curvature `ξ ≠ 0`.
5. **Non-Degenerate Counterexample Witness**: For the non-surjective map `Empty → Unit`
   (no local sections), `π*` on 3-forms is not injective, demonstrating that surjectivity
   / local sections are necessary for descent and closedness of `ξ`.
-/

namespace OMA.S_mo_128471

/-! ## Commutative Rings and Modules -/

/-- A commutative unital ring. -/
structure CommRingStruct where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A module over a commutative ring `R`. -/
structure RModule (R : CommRingStruct) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

/-- Finite sum in a commutative ring `R`. -/
def ringFinSum (R : CommRingStruct) : ∀ n, (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (f ⟨0, Nat.zero_lt_succ n⟩) (ringFinSum R n (fun i => f i.succ))

/-- Finite sum in an `R`-module `M`. -/
def modFinSum (R : CommRingStruct) (M : RModule R) : ∀ n, (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (f ⟨0, Nat.zero_lt_succ n⟩) (modFinSum R M n (fun i => f i.succ))

/-! ## Fibered Products and Projection Maps -/

/-- Double fibered product `U ×_X U = {(u₁, u₂) | π(u₁) = π(u₂)}`. -/
def FibProd2 {U X : Type} (π : U → X) : Type :=
  { p : U × U // π p.1 = π p.2 }

/-- Triple fibered product `U ×_X U ×_X U = {(u₁, u₂, u₃) | π(u₁) = π(u₂) = π(u₃)}`. -/
def FibProd3 {U X : Type} (π : U → X) : Type :=
  { t : U × U × U // π t.1 = π t.2.1 ∧ π t.2.1 = π t.2.2 }

/-- First projection `π₁ : U ×_X U → U`. -/
def fibProj1 {U X : Type} (π : U → X) (p : FibProd2 π) : U := p.1.1

/-- Second projection `π₂ : U ×_X U → U`. -/
def fibProj2 {U X : Type} (π : U → X) (p : FibProd2 π) : U := p.1.2

/-- Projection `π₁₂ : U ×_X U ×_X U → U ×_X U`. -/
def fibProj12 {U X : Type} (π : U → X) (t : FibProd3 π) : FibProd2 π :=
  ⟨(t.1.1, t.1.2.1), t.2.1⟩

/-- Projection `π₂₃ : U ×_X U ×_X U → U ×_X U`. -/
def fibProj23 {U X : Type} (π : U → X) (t : FibProd3 π) : FibProd2 π :=
  ⟨(t.1.2.1, t.1.2.2), t.2.2⟩

/-- Projection `π₁₃ : U ×_X U ×_X U → U ×_X U`. -/
def fibProj13 {U X : Type} (π : U → X) (t : FibProd3 π) : FibProd2 π :=
  ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩

/-- A map `π : U → X` equipped with sections `s_i` and a partition of unity `ρ_i` on `X`. -/
structure SubmersionCover (R : CommRingStruct) (U X : Type) where
  π : U → X
  rank : Nat
  sec : Fin rank → X → U
  sec_spec : ∀ i x, π (sec i x) = x
  pou : Fin rank → X → R.Carrier
  pou_sum : ∀ x, ringFinSum R rank (fun i => pou i x) = R.one

/-! ## Functorial Differential Forms (`Ω^k`) and de Rham Complex (`Ω^2 → Ω^3 → Ω^4`) -/

/-- A functorial assignment of degree-`k` differential forms `Ω(S)` (an `R`-module equipped with
multiplication by functions `S → R` and contravariant pullbacks `f*`). -/
structure FormDegree (R : CommRingStruct) where
  space : Type → RModule R
  fMul : ∀ {S : Type}, (S → R.Carrier) → (space S).Carrier → (space S).Carrier
  fMul_one : ∀ {S : Type} (ω : (space S).Carrier), fMul (fun _ => R.one) ω = ω
  fMul_zero : ∀ {S : Type} (ω : (space S).Carrier), fMul (fun _ => R.zero) ω = (space S).zero
  fMul_add_left : ∀ {S : Type} (φ ψ : S → R.Carrier) (ω : (space S).Carrier),
    fMul (fun s => R.add (φ s) (ψ s)) ω = (space S).add (fMul φ ω) (fMul ψ ω)
  fMul_add_right : ∀ {S : Type} (φ : S → R.Carrier) (ω₁ ω₂ : (space S).Carrier),
    fMul φ ((space S).add ω₁ ω₂) = (space S).add (fMul φ ω₁) (fMul φ ω₂)
  fMul_neg_right : ∀ {S : Type} (φ : S → R.Carrier) (ω : (space S).Carrier),
    fMul φ ((space S).neg ω) = (space S).neg (fMul φ ω)
  pull : ∀ {S T : Type}, (S → T) → (space T).Carrier → (space S).Carrier
  pull_id : ∀ {S : Type} (ω : (space S).Carrier), pull id ω = ω
  pull_comp : ∀ {S T W : Type} (f : S → T) (g : T → W) (ω : (space W).Carrier),
    pull f (pull g ω) = pull (fun s => g (f s)) ω
  pull_zero : ∀ {S T : Type} (f : S → T), pull f (space T).zero = (space S).zero
  pull_add : ∀ {S T : Type} (f : S → T) (ω₁ ω₂ : (space T).Carrier),
    pull f ((space T).add ω₁ ω₂) = (space S).add (pull f ω₁) (pull f ω₂)
  pull_neg : ∀ {S T : Type} (f : S → T) (ω : (space T).Carrier),
    pull f ((space T).neg ω) = (space S).neg (pull f ω)
  pull_fMul : ∀ {S T : Type} (f : S → T) (φ : T → R.Carrier) (ω : (space T).Carrier),
    pull f (fMul φ ω) = fMul (fun s => φ (f s)) (pull f ω)

/-- A de Rham differential complex segment `Ω² —d₂→ Ω³ —d₃→ Ω⁴` with natural exterior derivatives. -/
structure DeRhamSegment (R : CommRingStruct) where
  form2 : FormDegree R
  form3 : FormDegree R
  form4 : FormDegree R
  d2 : ∀ {S : Type}, (form2.space S).Carrier → (form3.space S).Carrier
  d3 : ∀ {S : Type}, (form3.space S).Carrier → (form4.space S).Carrier
  d2_zero : ∀ {S : Type}, d2 (form2.space S).zero = (form3.space S).zero
  d2_add : ∀ {S : Type} (α β : (form2.space S).Carrier),
    d2 ((form2.space S).add α β) = (form3.space S).add (d2 α) (d2 β)
  d2_neg : ∀ {S : Type} (α : (form2.space S).Carrier),
    d2 ((form2.space S).neg α) = (form3.space S).neg (d2 α)
  d2_pull : ∀ {S T : Type} (f : S → T) (α : (form2.space T).Carrier),
    d2 (form2.pull f α) = form3.pull f (d2 α)
  d3_zero : ∀ {S : Type}, d3 (form3.space S).zero = (form4.space S).zero
  d3_pull : ∀ {S T : Type} (f : S → T) (ξ : (form3.space T).Carrier),
    d3 (form3.pull f ξ) = form4.pull f (d3 ξ)
  d3_d2 : ∀ {S : Type} (α : (form2.space S).Carrier),
    d3 (d2 α) = (form4.space S).zero

/-! ## Concrete `ℤ`-Valued Witness Model -/

/-- The commutative ring `ℤ`. -/
def intRing : CommRingStruct where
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
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- Module of functions `S → ℤ × ℤ` (witness 2-forms). -/
def intPairFormMod (S : Type) : RModule intRing where
  Carrier := S → Int × Int
  zero := fun _ => (0, 0)
  add f g := fun s => ((f s).1 + (g s).1, (f s).2 + (g s).2)
  neg f := fun s => (-(f s).1, -(f s).2)
  smul r f := fun s => (Int.mul r (f s).1, Int.mul r (f s).2)
  add_assoc _ _ _ := funext fun _ => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add _ := funext fun _ => Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_zero _ := funext fun _ => Prod.ext (Int.add_zero _) (Int.add_zero _)
  add_left_neg _ := funext fun _ => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)
  add_comm _ _ := funext fun _ => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  one_smul _ := funext fun _ => Prod.ext (Int.one_mul _) (Int.one_mul _)
  mul_smul _ _ _ := funext fun _ => Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _)
  smul_add _ _ _ := funext fun _ => Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _)
  add_smul _ _ _ := funext fun _ => Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _)

/-- Module of functions `S → ℤ` (witness 3-forms). -/
def intScalarFormMod (S : Type) : RModule intRing where
  Carrier := S → Int
  zero := fun _ => 0
  add f g := fun s => f s + g s
  neg f := fun s => -(f s)
  smul r f := fun s => Int.mul r (f s)
  add_assoc _ _ _ := funext fun _ => Int.add_assoc _ _ _
  zero_add _ := funext fun _ => Int.zero_add _
  add_zero _ := funext fun _ => Int.add_zero _
  add_left_neg _ := funext fun _ => Int.add_left_neg _
  add_comm _ _ := funext fun _ => Int.add_comm _ _
  one_smul _ := funext fun _ => Int.one_mul _
  mul_smul _ _ _ := funext fun _ => Int.mul_assoc _ _ _
  smul_add _ _ _ := funext fun _ => Int.mul_add _ _ _
  add_smul _ _ _ := funext fun _ => Int.add_mul _ _ _

/-- Zero module `S → Unit` (witness 4-forms). -/
def unitFormMod (S : Type) : RModule intRing where
  Carrier := S → Unit
  zero := fun _ => ()
  add _ _ := fun _ => ()
  neg _ := fun _ => ()
  smul _ _ := fun _ => ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

/-- Witness `FormDegree` for 2-forms `S → ℤ × ℤ`. -/
def witnessForm2 : FormDegree intRing where
  space := intPairFormMod
  fMul φ (ω : _ → Int × Int) := (fun s => (Int.mul (φ s) (ω s).1, Int.mul (φ s) (ω s).2) : _ → Int × Int)
  fMul_one _ := funext fun _ => Prod.ext (Int.one_mul _) (Int.one_mul _)
  fMul_zero _ := funext fun _ => Prod.ext (Int.zero_mul _) (Int.zero_mul _)
  fMul_add_left _ _ _ := funext fun _ => Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _)
  fMul_add_right _ _ _ := funext fun _ => Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _)
  fMul_neg_right _ _ := funext fun _ => Prod.ext (Int.mul_neg _ _) (Int.mul_neg _ _)
  pull f (ω : _ → Int × Int) := (fun s => ω (f s) : _ → Int × Int)
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  pull_zero _ := rfl
  pull_add _ _ _ := rfl
  pull_neg _ _ := rfl
  pull_fMul _ _ _ := rfl

/-- Witness `FormDegree` for 3-forms `S → ℤ`. -/
def witnessForm3 : FormDegree intRing where
  space := intScalarFormMod
  fMul φ (ω : _ → Int) := (fun s => Int.mul (φ s) (ω s) : _ → Int)
  fMul_one _ := funext fun _ => Int.one_mul _
  fMul_zero _ := funext fun _ => Int.zero_mul _
  fMul_add_left _ _ _ := funext fun _ => Int.add_mul _ _ _
  fMul_add_right _ _ _ := funext fun _ => Int.mul_add _ _ _
  fMul_neg_right _ _ := funext fun _ => Int.mul_neg _ _
  pull f (ω : _ → Int) := (fun s => ω (f s) : _ → Int)
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  pull_zero _ := rfl
  pull_add _ _ _ := rfl
  pull_neg _ _ := rfl
  pull_fMul _ _ _ := rfl

/-- Witness `FormDegree` for 4-forms `S → Unit`. -/
def witnessForm4 : FormDegree intRing where
  space := unitFormMod
  fMul _ _ := (fun _ => () : _ → Unit)
  fMul_one _ := rfl
  fMul_zero _ := rfl
  fMul_add_left _ _ _ := rfl
  fMul_add_right _ _ _ := rfl
  fMul_neg_right _ _ := rfl
  pull _ _ := (fun _ => () : _ → Unit)
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  pull_zero _ := rfl
  pull_add _ _ _ := rfl
  pull_neg _ _ := rfl
  pull_fMul _ _ _ := rfl

/-- Concrete de Rham segment with `d₂(a, b) = b` and `d₃ = 0`. -/
def witnessDeRham : DeRhamSegment intRing where
  form2 := witnessForm2
  form3 := witnessForm3
  form4 := witnessForm4
  d2 (α : _ → Int × Int) := (fun s => (α s).2 : _ → Int)
  d3 _ := (fun _ => () : _ → Unit)
  d2_zero := rfl
  d2_add _ _ := rfl
  d2_neg _ := rfl
  d2_pull _ _ := rfl
  d3_zero := rfl
  d3_pull _ _ := rfl
  d3_d2 _ := rfl

/-- Concrete 2-section submersion cover `Bool → Unit` with non-trivial partition of unity `2 + (-1) = 1`. -/
def boolCover : SubmersionCover intRing Bool Unit where
  π _ := ()
  rank := 2
  sec i _ := if i.1 = 0 then false else true
  sec_spec _ _ := rfl
  pou i _ := if i.1 = 0 then (2 : Int) else (-1 : Int)
  pou_sum _ := rfl

/-! ## Main Theorem -/

/-- **Main Theorem (MathOverflow 128471 — Mayer–Vietoris on Fibered Products & Gerbe 3-Curvature)**:
1. **Exactness of the Fibered-Product Mayer–Vietoris Sequence**: For any commutative ring `R`,
   any `SubmersionCover R U X`, and any `FormDegree R`:
   - `π* : Ω(X) → Ω(U)` is injective;
   - `π₂*(α) = π₁*(α) ↔ ∃ ξ, π*(ξ) = α`;
   - `π₁₂*(κ) + π₂₃*(κ) = π₁₃*(κ) ↔ ∃ λ, π₂*(λ) - π₁*(λ) = κ`.
2. **Bundle Gerbe 3-Curvature Descent**: Given any `DeRhamSegment R` and any closed 2-form
   `κ ∈ Ω²(U ×_X U)` (`d₂ κ = 0`) satisfying the cocycle condition
   `π₁₂*(κ) + π₂₃*(κ) = π₁₃*(κ)`, there exist a 2-form `λ ∈ Ω²(U)` and a closed 3-form
   `ξ ∈ Ω³(X)` (`d₃ ξ = 0`) such that `κ = π₂*(λ) - π₁*(λ)` and `d₂ λ = π*(ξ)`.
3. **Cohomological Well-Definedness of `[ξ] ∈ H³(X)`**: Any two pairs `(λ₁, ξ₁)` and
   `(λ₂, ξ₂)` satisfying `κ = π₂*(λ_j) - π₁*(λ_j)` and `d₂ λ_j = π*(ξ_j)` satisfy
   `ξ₂ - ξ₁ = d₂ β` for some 2-form `β ∈ Ω²(X)`.
4. **Non-Degenerate Positive Witness**: On `boolCover` (`Bool → Unit`) with `witnessDeRham`,
   there exist non-zero `κ ≠ 0`, `λ ≠ 0`, and `ξ ≠ 0` satisfying `d₂ κ = 0`,
   `π₁₂*(κ) + π₂₃*(κ) = π₁₃*(κ)`, `κ = π₂*(λ) - π₁*(λ)`, `d₂ λ = π*(ξ)`, and `d₃ ξ = 0`.
5. **Non-Degenerate Counterexample Witness**: For the non-surjective map `Empty.elim : Empty → Unit`,
   `π*` on `witnessForm3` fails to be injective (`∃ ξ ≠ 0, π* ξ = 0`). -/
theorem main :
    -- (1) Exactness of the fibered-product Mayer–Vietoris sequence
    (∀ (R : CommRingStruct) (U X : Type) (cov : SubmersionCover R U X) (Ω : FormDegree R),
      (∀ ω₁ ω₂ : (Ω.space X).Carrier, Ω.pull cov.π ω₁ = Ω.pull cov.π ω₂ → ω₁ = ω₂) ∧
      (∀ α : (Ω.space U).Carrier,
        Ω.pull (fibProj2 cov.π) α = Ω.pull (fibProj1 cov.π) α ↔
        ∃ ξ : (Ω.space X).Carrier, Ω.pull cov.π ξ = α) ∧
      (∀ κ : (Ω.space (FibProd2 cov.π)).Carrier,
        (Ω.space (FibProd3 cov.π)).add
          (Ω.pull (fibProj12 cov.π) κ) (Ω.pull (fibProj23 cov.π) κ) =
          Ω.pull (fibProj13 cov.π) κ ↔
        ∃ lam : (Ω.space U).Carrier,
          (Ω.space (FibProd2 cov.π)).add
            (Ω.pull (fibProj2 cov.π) lam)
            ((Ω.space (FibProd2 cov.π)).neg (Ω.pull (fibProj1 cov.π) lam)) = κ)) ∧
    -- (2) Bundle gerbe 3-curvature descent
    (∀ (R : CommRingStruct) (U X : Type) (cov : SubmersionCover R U X) (D : DeRhamSegment R)
       (κ : (D.form2.space (FibProd2 cov.π)).Carrier),
      D.d2 κ = (D.form3.space (FibProd2 cov.π)).zero →
      (D.form2.space (FibProd3 cov.π)).add
        (D.form2.pull (fibProj12 cov.π) κ) (D.form2.pull (fibProj23 cov.π) κ) =
        D.form2.pull (fibProj13 cov.π) κ →
      ∃ (lam : (D.form2.space U).Carrier) (ξ : (D.form3.space X).Carrier),
        (D.form2.space (FibProd2 cov.π)).add
          (D.form2.pull (fibProj2 cov.π) lam)
          ((D.form2.space (FibProd2 cov.π)).neg (D.form2.pull (fibProj1 cov.π) lam)) = κ ∧
        D.d2 lam = D.form3.pull cov.π ξ ∧
        D.d3 ξ = (D.form4.space X).zero) ∧
    -- (3) Independence of the 3-curvature cohomology class [ξ] from the choice of λ
    (∀ (R : CommRingStruct) (U X : Type) (cov : SubmersionCover R U X) (D : DeRhamSegment R)
       (κ : (D.form2.space (FibProd2 cov.π)).Carrier)
       (lam1 lam2 : (D.form2.space U).Carrier)
       (ξ1 ξ2 : (D.form3.space X).Carrier),
      (D.form2.space (FibProd2 cov.π)).add
        (D.form2.pull (fibProj2 cov.π) lam1)
        ((D.form2.space (FibProd2 cov.π)).neg (D.form2.pull (fibProj1 cov.π) lam1)) = κ →
      (D.form2.space (FibProd2 cov.π)).add
        (D.form2.pull (fibProj2 cov.π) lam2)
        ((D.form2.space (FibProd2 cov.π)).neg (D.form2.pull (fibProj1 cov.π) lam2)) = κ →
      D.d2 lam1 = D.form3.pull cov.π ξ1 →
      D.d2 lam2 = D.form3.pull cov.π ξ2 →
      ∃ β : (D.form2.space X).Carrier,
        (D.form3.space X).add ξ2 ((D.form3.space X).neg ξ1) = D.d2 β) ∧
    -- (4) Non-degenerate positive witness (non-zero κ, λ, and closed 3-curvature ξ)
    (∃ (κ : (witnessDeRham.form2.space (FibProd2 boolCover.π)).Carrier)
       (lam : (witnessDeRham.form2.space Bool).Carrier)
       (ξ : (witnessDeRham.form3.space Unit).Carrier),
      κ ≠ (witnessDeRham.form2.space (FibProd2 boolCover.π)).zero ∧
      lam ≠ (witnessDeRham.form2.space Bool).zero ∧
      ξ ≠ (witnessDeRham.form3.space Unit).zero ∧
      witnessDeRham.d2 κ = (witnessDeRham.form3.space (FibProd2 boolCover.π)).zero ∧
      (witnessDeRham.form2.space (FibProd3 boolCover.π)).add
        (witnessDeRham.form2.pull (fibProj12 boolCover.π) κ)
        (witnessDeRham.form2.pull (fibProj23 boolCover.π) κ) =
        witnessDeRham.form2.pull (fibProj13 boolCover.π) κ ∧
      (witnessDeRham.form2.space (FibProd2 boolCover.π)).add
        (witnessDeRham.form2.pull (fibProj2 boolCover.π) lam)
        ((witnessDeRham.form2.space (FibProd2 boolCover.π)).neg
          (witnessDeRham.form2.pull (fibProj1 boolCover.π) lam)) = κ ∧
      witnessDeRham.d2 lam = witnessDeRham.form3.pull boolCover.π ξ ∧
      witnessDeRham.d3 ξ = (witnessDeRham.form4.space Unit).zero) ∧
    -- (5) Non-degenerate counterexample witness (non-surjective map => π* not injective)
    (∃ ξ : (witnessForm3.space Unit).Carrier,
      ξ ≠ (witnessForm3.space Unit).zero ∧
      witnessForm3.pull (Empty.elim : Empty → Unit) ξ = (witnessForm3.space Empty).zero) := by
  sorry

end OMA.S_mo_128471
