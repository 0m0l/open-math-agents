import Mathlib.Init

namespace OMA.S_mo_101104

/-!
# Fourier Analysis on Crystallographic Groups (`mo-101104`)

First-principles formalization of the Bieberbach extension structure, Mackey little-group
multiplier, induced matrix Fourier transform, convolution theorem, trace formula, and
non-symmorphic obstruction on crystallographic groups $1 \to \Lambda \to \Gamma \to G \to 1$:

1. **Crystallographic Group Extension Structure**:
   For any lattice $\Lambda$, finite point group $G$, automorphism action $\rho : G \to \mathrm{Aut}(\Lambda)$,
   and normalized $2$-cocycle $\omega : G \times G \to \Lambda$, the twisted product
   $\Gamma = \Lambda \times_\omega G$ is a group in which $\Lambda$ embeds as a normal subgroup
   with conjugation $(v, g)(u, 1)(v, g)^{-1} = (\rho(g)(u), 1)$ independent of $\omega$,
   and $\pi(v, g) = g$ is a surjective homomorphism with $\ker \pi = \mathrm{im}\,\iota$.
2. **Contragredient Dual Action & Mackey Little-Group Cocycle**:
   Over any commutative ring $R$, the point group $G$ acts contragrediently on lattice
   characters $\chi \in \widehat{\Lambda}$ via $(g \cdot \chi)(v) = \chi(\rho(g^{-1})(v))$,
   and on the stabilizer $G_\chi = \{g \in G \mid g \cdot \chi = \chi\}$ the scalar
   multiplier $\sigma_\chi(g_1, g_2) = \chi(\omega(g_1, g_2))$ satisfies the normalized
   projective $2$-cocycle identity.
3. **Induced Matrix Representation, Crystallographic Fourier Convolution & Trace Formula**:
   For every $\chi \in \widehat{\Lambda}$, the $|G| \times |G|$ induced representation
   $\pi_\chi = \mathrm{Ind}_\Lambda^\Gamma(\chi)$ is a group homomorphism
   $\pi_\chi(\gamma_1 \gamma_2) = \pi_\chi(\gamma_1)\pi_\chi(\gamma_2)$ with $\pi_\chi(1) = I$;
   its linear extension $\Pi_\chi(f) = \sum f(\gamma)\pi_\chi(\gamma)$ turns group-algebra
   convolution into exact matrix multiplication $\Pi_\chi(f_1 *_\Gamma f_2) = \Pi_\chi(f_1)\Pi_\chi(f_2)$
   and satisfies the orbit trace formula
   $\mathrm{Tr}(\Pi_\chi(f)) = \sum_{g \in G} \sum_{(v, 1)} f(v, 1) (g \cdot \chi)(v)$.
4. **Non-Symmorphic Plane Crystallographic Group `pg` (Glide-Reflection Group)**:
   The $2$-dimensional crystallographic group $\mathbf{pg} = \mathbb{Z}^2 \times_\omega (\mathbb{Z}/2\mathbb{Z})$
   with $\rho(1)(x, y) = (x, -y)$ and $\omega(1, 1) = (1, 0)$ is genuinely non-split (admits no
   homomorphic section $G \to \mathbf{pg}$), and at the $G$-invariant character
   $\chi(x, y) = (-1)^x$ has nontrivial Mackey projective cocycle $\sigma_\chi(1, 1) = -1 \ne 1$.
-/

/-- A finite group with explicit enumeration and decidable equality. -/
structure FinGroup where
  Carrier : Type
  elems : List Carrier
  nodup : elems.Nodup
  complete : ∀ g : Carrier, g ∈ elems
  decEq : DecidableEq Carrier
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- An additive abelian group modeling a crystallographic translation lattice `Λ`. -/
structure Lattice where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

/-- A commutative unital ring of Fourier coefficients. -/
structure CommRing1 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Defining data of a crystallographic group extension `1 → Λ → Γ → G → 1`. -/
structure CrystData where
  L : Lattice
  G : FinGroup
  act : G.Carrier → L.Carrier → L.Carrier
  act_zero : ∀ g, act g L.zero = L.zero
  act_add : ∀ g u v, act g (L.add u v) = L.add (act g u) (act g v)
  act_one : ∀ u, act G.one u = u
  act_mul : ∀ g h u, act (G.mul g h) u = act g (act h u)
  cocycle : G.Carrier → G.Carrier → L.Carrier
  cocycle_one_left : ∀ g, cocycle G.one g = L.zero
  cocycle_one_right : ∀ g, cocycle g G.one = L.zero
  cocycle_id : ∀ g₁ g₂ g₃,
    L.add (act g₁ (cocycle g₂ g₃)) (cocycle g₁ (G.mul g₂ g₃)) =
    L.add (cocycle (G.mul g₁ g₂) g₃) (cocycle g₁ g₂)

/-- Elements of the crystallographic group `Γ = Λ ×_ω G`. -/
abbrev CrystElem (D : CrystData) := D.L.Carrier × D.G.Carrier

/-- Identity element `(0, 1)` of `Γ`. -/
def crystOne (D : CrystData) : CrystElem D := (D.L.zero, D.G.one)

/-- Twisted group multiplication `(v₁, g₁) · (v₂, g₂) = (v₁ + ρ(g₁)(v₂) + ω(g₁, g₂), g₁ g₂)`. -/
def crystMul (D : CrystData) (x y : CrystElem D) : CrystElem D :=
  (D.L.add (D.L.add x.1 (D.act x.2 y.1)) (D.cocycle x.2 y.2), D.G.mul x.2 y.2)

/-- Group inverse in `Γ`: `(v, g)⁻¹ = (-ρ(g⁻¹)(v) - ω(g⁻¹, g), g⁻¹)`. -/
def crystInv (D : CrystData) (x : CrystElem D) : CrystElem D :=
  (D.L.add (D.L.neg (D.act (D.G.inv x.2) x.1)) (D.L.neg (D.cocycle (D.G.inv x.2) x.2)),
   D.G.inv x.2)

/-- Canonical embedding `Λ ↪ Γ`, `v ↦ (v, 1)`. -/
def crystEmbed (D : CrystData) (v : D.L.Carrier) : CrystElem D := (v, D.G.one)

/-- Canonical point-group projection `Γ ↠ G`, `(v, g) ↦ g`. -/
def crystProj (D : CrystData) (x : CrystElem D) : D.G.Carrier := x.2

/-- A multiplicative character `χ : Λ → R` of the translation lattice `Λ`. -/
structure LatChar (L : Lattice) (R : CommRing1) where
  val : L.Carrier → R.Carrier
  val_zero : val L.zero = R.one
  val_add : ∀ u v, val (L.add u v) = R.mul (val u) (val v)

/-- Contragredient point-group action `(g · χ)(v) = χ(ρ(g⁻¹)(v))`. -/
def charActVal (D : CrystData) (R : CommRing1) (g : D.G.Carrier)
    (χ : LatChar D.L R) (v : D.L.Carrier) : R.Carrier :=
  χ.val (D.act (D.G.inv g) v)

/-- Mackey projective 2-cocycle `σ_χ(g₁, g₂) = χ(ω(g₁, g₂))`. -/
def mackeyCocycle (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (g₁ g₂ : D.G.Carrier) : R.Carrier :=
  χ.val (D.cocycle g₁ g₂)

/-- Finite sum in `CommRing1` over a list. -/
def sumList (R : CommRing1) {α : Type} (l : List α) (f : α → R.Carrier) : R.Carrier :=
  l.foldl (fun acc x => R.add acc (f x)) R.zero

/-- Induced `|G| × |G|` matrix representation `π_χ = Ind_Λ^Γ(χ)`. -/
def inducedMat (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (γ : CrystElem D) (g₁ g₂ : D.G.Carrier) : R.Carrier :=
  letI : DecidableEq D.G.Carrier := D.G.decEq
  if g₁ = D.G.mul γ.2 g₂ then
    χ.val (D.act (D.G.inv g₁) (D.L.add γ.1 (D.cocycle γ.2 g₂)))
  else R.zero

/-- Matrix multiplication on `G`-indexed matrices over `R`. -/
def matMul (D : CrystData) (R : CommRing1)
    (A B : D.G.Carrier → D.G.Carrier → R.Carrier) (g₁ g₃ : D.G.Carrier) : R.Carrier :=
  sumList R D.G.elems (fun g₂ => R.mul (A g₁ g₂) (B g₂ g₃))

/-- Identity `G`-indexed matrix over `R`. -/
def matId (D : CrystData) (R : CommRing1) (g₁ g₂ : D.G.Carrier) : R.Carrier :=
  letI : DecidableEq D.G.Carrier := D.G.decEq
  if g₁ = g₂ then R.one else R.zero

/-- Trace of a `G`-indexed matrix over `R`. -/
def matTrace (D : CrystData) (R : CommRing1)
    (A : D.G.Carrier → D.G.Carrier → R.Carrier) : R.Carrier :=
  sumList R D.G.elems (fun g => A g g)

/-- Finitely supported group-algebra elements `R[Γ]` as weighted lists of group elements. -/
abbrev GroupAlg (D : CrystData) (R : CommRing1) := List (R.Carrier × CrystElem D)

/-- Convolution product in `R[Γ]`. -/
def convAlg (D : CrystData) (R : CommRing1) (f₁ f₂ : GroupAlg D R) : GroupAlg D R :=
  f₁.flatMap (fun t₁ => f₂.map (fun t₂ => (R.mul t₁.1 t₂.1, crystMul D t₁.2 t₂.2)))

/-- Matrix-valued crystallographic Fourier transform `Π_χ(f) = ∑ f(γ) π_χ(γ)`. -/
def fourierTransform (D : CrystData) (R : CommRing1) (χ : LatChar D.L R)
    (f : GroupAlg D R) (g₁ g₂ : D.G.Carrier) : R.Carrier :=
  sumList R f (fun t => R.mul t.1 (inducedMat D R χ t.2 g₁ g₂))

/-- Lattice `ℤ²`. -/
abbrev latZ2 : Lattice where
  Carrier := Int × Int
  zero := (0, 0)
  add u v := (u.1 + v.1, u.2 + v.2)
  neg u := (-u.1, -u.2)
  add_assoc a b c := by
    cases a; cases b; cases c; simp [Int.add_assoc]
  add_comm a b := by
    cases a; cases b; simp [Int.add_comm]
  zero_add a := by
    cases a; simp
  add_neg a := by
    cases a; simp [Int.add_right_neg]

/-- Cyclic group `ℤ/2ℤ` on `Bool` (`false = 0`, `true = 1`). -/
abbrev grpZ2 : FinGroup where
  Carrier := Bool
  elems := [false, true]
  nodup := by decide
  complete g := by cases g <;> decide
  decEq := inferInstance
  one := false
  mul a b := xor a b
  inv a := a
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

/-- Integer commutative ring `ℤ`. -/
abbrev ringInt : CommRing1 where
  Carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Non-symmorphic 2D plane crystallographic group `pg` (glide-reflection group):
`Λ = ℤ²`, `G = ℤ/2ℤ`, `ρ(1)(x, y) = (x, -y)`, `ω(1, 1) = (1, 0)`. -/
abbrev crystPG : CrystData where
  L := latZ2
  G := grpZ2
  act g u := match g with | true => (u.1, -u.2) | false => u
  act_zero g := by cases g <;> rfl
  act_add g u v := by
    cases g
    · rfl
    · cases u; cases v; simp [Int.neg_add]
  act_one _ := rfl
  act_mul g h u := by
    cases g <;> cases h <;> cases u <;> simp
  cocycle g h := if g && h then (1, 0) else (0, 0)
  cocycle_one_left g := by cases g <;> rfl
  cocycle_one_right g := by cases g <;> rfl
  cocycle_id g₁ g₂ g₃ := by
    cases g₁ <;> cases g₂ <;> cases g₃ <;> rfl

/-- The `G`-invariant character `χ(x, y) = (-1)^x` on `ℤ²`. -/
def charPG : LatChar latZ2 ringInt where
  val u := if u.1 % 2 = 0 then (1 : Int) else (-1 : Int)
  val_zero := rfl
  val_add u v := by
    cases u with | mk x₁ y₁ =>
    cases v with | mk x₂ y₂ =>
    simp only [ringInt]
    by_cases h1 : x₁ % 2 = 0 <;> by_cases h2 : x₂ % 2 = 0
    · have h12 : (x₁ + x₂) % 2 = 0 := by omega
      simp [h1, h2, h12]
    · have h12 : (x₁ + x₂) % 2 ≠ 0 := by omega
      simp [h1, h2, h12]
    · have h12 : (x₁ + x₂) % 2 ≠ 0 := by omega
      simp [h1, h2, h12]
    · have h12 : (x₁ + x₂) % 2 = 0 := by omega
      simp [h1, h2, h12]

/-- Main theorem for `mo-101104` (*Fourier analysis on crystallographic groups*):
1. **Crystallographic Group Extension Laws**:
   `crystMul` is associative with identity `crystOne` and two-sided inverse `crystInv`;
   `crystEmbed` is an injective homomorphism onto `ker crystProj` with conjugation
   `(v, g)(u, 1)(v, g)⁻¹ = (ρ(g)(u), 1)`.
2. **Contragredient Dual Action & Mackey Little-Group Cocycle**:
   `charActVal` defines a left `G`-action by lattice characters, and on the stabilizer
   `G_χ = {g | g · χ = χ}` the scalar multiplier `σ_χ(g₁, g₂) = χ(ω(g₁, g₂))` satisfies
   the normalized projective 2-cocycle identity.
3. **Induced Representation, Crystallographic Fourier Convolution & Trace Formula**:
   `inducedMat` is a group homomorphism `Γ → M_{|G|}(R)` sending `1` to `I`;
   `fourierTransform` turns `convAlg` into exact matrix multiplication `matMul`;
   and `matTrace (fourierTransform D R χ f)` equals the `G`-orbit sum of the
   `h = 1` Fourier components.
4. **Non-Symmorphic Obstruction on `pg`**:
   The plane crystallographic group `crystPG` admits no homomorphic section `s : ℤ/2ℤ → pg`,
   and `charPG` is `G`-invariant with nontrivial Mackey cocycle `σ_{charPG}(true, true) = -1 ≠ 1`. -/
theorem main :
    -- (1) Crystallographic group extension structure
    (∀ (D : CrystData),
      (∀ x y z : CrystElem D, crystMul D (crystMul D x y) z = crystMul D x (crystMul D y z)) ∧
      (∀ x : CrystElem D, crystMul D (crystOne D) x = x ∧ crystMul D x (crystOne D) = x) ∧
      (∀ x : CrystElem D, crystMul D (crystInv D x) x = crystOne D ∧ crystMul D x (crystInv D x) = crystOne D) ∧
      (∀ u v, crystEmbed D (D.L.add u v) = crystMul D (crystEmbed D u) (crystEmbed D v)) ∧
      (∀ (x : CrystElem D) (u : D.L.Carrier),
        crystMul D (crystMul D x (crystEmbed D u)) (crystInv D x) = crystEmbed D (D.act x.2 u)) ∧
      (∀ x : CrystElem D, crystProj D x = D.G.one ↔ ∃ u, x = crystEmbed D u)) ∧
    -- (2) Contragredient dual action & Mackey little-group 2-cocycle
    (∀ (D : CrystData) (R : CommRing1) (χ : LatChar D.L R),
      (∀ g u v, charActVal D R g χ (D.L.add u v) =
        R.mul (charActVal D R g χ u) (charActVal D R g χ v)) ∧
      (∀ g₁ g₂ v, charActVal D R (D.G.mul g₁ g₂) χ v =
        charActVal D R g₂ χ (D.act (D.G.inv g₁) v)) ∧
      (∀ v, charActVal D R D.G.one χ v = χ.val v) ∧
      (∀ g, mackeyCocycle D R χ D.G.one g = R.one ∧ mackeyCocycle D R χ g D.G.one = R.one) ∧
      (∀ g₁ g₂ g₃,
        (∀ v, charActVal D R (D.G.inv g₁) χ v = χ.val v) →
        R.mul (mackeyCocycle D R χ g₂ g₃) (mackeyCocycle D R χ g₁ (D.G.mul g₂ g₃)) =
        R.mul (mackeyCocycle D R χ (D.G.mul g₁ g₂) g₃) (mackeyCocycle D R χ g₁ g₂))) ∧
    -- (3) Induced matrix representation, Fourier convolution theorem & trace formula
    (∀ (D : CrystData) (R : CommRing1) (χ : LatChar D.L R),
      (∀ g₁ g₂, inducedMat D R χ (crystOne D) g₁ g₂ = matId D R g₁ g₂) ∧
      (∀ γ₁ γ₂ g₁ g₃,
        inducedMat D R χ (crystMul D γ₁ γ₂) g₁ g₃ =
        matMul D R (inducedMat D R χ γ₁) (inducedMat D R χ γ₂) g₁ g₃) ∧
      (∀ f₁ f₂ g₁ g₃,
        fourierTransform D R χ (convAlg D R f₁ f₂) g₁ g₃ =
        matMul D R (fourierTransform D R χ f₁) (fourierTransform D R χ f₂) g₁ g₃) ∧
      (∀ f,
        matTrace D R (fourierTransform D R χ f) =
        sumList R D.G.elems (fun g =>
          sumList R f (fun t =>
            letI : DecidableEq D.G.Carrier := D.G.decEq
            if t.2.2 = D.G.one then R.mul t.1 (charActVal D R g χ t.2.1) else R.zero)))) ∧
    -- (4) Concrete non-symmorphic witness `pg`
    ((¬ ∃ s : Bool → CrystElem crystPG,
        (∀ g, crystProj crystPG (s g) = g) ∧
        (∀ g₁ g₂, s (grpZ2.mul g₁ g₂) = crystMul crystPG (s g₁) (s g₂))) ∧
      (∀ g v, charActVal crystPG ringInt g charPG v = charPG.val v) ∧
      (mackeyCocycle crystPG ringInt charPG true true = (-1 : Int))) := by
  sorry

end OMA.S_mo_101104
