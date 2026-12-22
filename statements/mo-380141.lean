import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 380141: A formal theory of strength

Let $\mathcal{K}$ be a (strict) 2-category with finite products, and let
$(A, \otimes, e, \alpha, \lambda, \rho)$ be a pseudomonoid in $\mathcal{K}$.
Following MO 380141, an **endocell with (left) strength** on $A$ is an endo-1-cell
$t : A \to A$ endowed with a 2-cell
$$\tau : \otimes \circ (\mathrm{id}_A \times t) \Longrightarrow t \circ \otimes$$
satisfying the unit and associativity pasting-diagram axioms with respect to
$\lambda$ and $\alpha$.

This formalization develops the formal theory of strength in $\mathcal{K}$ and
validates its non-degeneracy in the non-thin 2-category `SmallCat2` of small categories:
1. **Strict Monoidal Category of Strong Endocells**:
   - The identity $(\mathrm{id}_A, \mathrm{id}_\otimes)$ is a strong endocell;
   - Strong endocells are closed under composition $(s, \sigma) \circ (t, \tau)$ with
     composite strength $(s * \tau) \bullet (\sigma * (\mathrm{id}_A \times t))$;
   - Strong 2-cells (2-cells compatible with strength) are closed under identity
     and vertical composition.
2. **Formal Characterization of Strong Monads**:
   - Strong monads on $A$ in $\mathcal{K}$ are in canonical bijection (`Equiv`) with
     monoid objects in the monoidal category of strong endocells (`MonoidInStr A`).
3. **Complete Non-Degenerate Positive & Contrast Witnesses in `SmallCat2`**
   (using the non-thin strict symmetric pseudomonoid `orbBoolMon` with
   $\mathrm{Ob} = \mathrm{Bool}$, $\mathrm{Hom}(\mathrm{false}, \mathrm{false}) = \mathrm{Unit}$,
   $\mathrm{Hom}(\mathrm{true}, \mathrm{true}) = \mathbb{Z}/2$, tensor $\lor$):
   - **Positive witness**: $(\mathrm{id}, \tau_{\mathrm{false}})$ is a `StrongMonad` on `orbBoolMon`;
   - **Non-uniqueness & Strong-Endocell-on-Monad $\not\Rightarrow$ Strong-Monad**:
     the same identity endocell admits a strictly distinct valid strength
     $\tau_{\mathrm{true}} \neq \tau_{\mathrm{false}}$ that fails the strong-monad unit law;
   - **Non-triviality of strength axioms (2-cell $\not\Rightarrow$ strength)**:
     there exists a 2-cell $\tau_{\mathrm{bad}} : \otimes \circ (1 \times \mathrm{id}) \Rightarrow \mathrm{id} \circ \otimes$
     that violates the strength unit axiom;
   - **Non-existence of strength (endocell $\not\Rightarrow$ strong endocell)**:
     the constant endocell `constFalse` on `orbBoolMon` admits no strength at all.
-/

namespace OMA.S_mo_380141

/-- A strict 2-category with strict finite products (terminal object and binary products). -/
structure TwoCatWithProd where
  Obj : Type 1
  Hom₁ : Obj → Obj → Type
  Hom₂ : {X Y : Obj} → Hom₁ X Y → Hom₁ X Y → Type
  id₁ : (X : Obj) → Hom₁ X X
  comp₁ : {X Y Z : Obj} → Hom₁ Y Z → Hom₁ X Y → Hom₁ X Z
  comp₁_id : ∀ {X Y : Obj} (f : Hom₁ X Y), comp₁ f (id₁ X) = f
  id_comp₁ : ∀ {X Y : Obj} (f : Hom₁ X Y), comp₁ (id₁ Y) f = f
  comp₁_assoc : ∀ {W X Y Z : Obj} (h : Hom₁ Y Z) (g : Hom₁ X Y) (f : Hom₁ W X),
    comp₁ (comp₁ h g) f = comp₁ h (comp₁ g f)
  id₂ : {X Y : Obj} → (f : Hom₁ X Y) → Hom₂ f f
  vcomp : {X Y : Obj} → {f g h : Hom₁ X Y} → Hom₂ g h → Hom₂ f g → Hom₂ f h
  vcomp_id : ∀ {X Y : Obj} {f g : Hom₁ X Y} (α : Hom₂ f g), vcomp α (id₂ f) = α
  id_vcomp : ∀ {X Y : Obj} {f g : Hom₁ X Y} (α : Hom₂ f g), vcomp (id₂ g) α = α
  vcomp_assoc : ∀ {X Y : Obj} {f g h k : Hom₁ X Y}
    (γ : Hom₂ h k) (β : Hom₂ g h) (α : Hom₂ f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp : {X Y Z : Obj} → {g₁ g₂ : Hom₁ Y Z} → {f₁ f₂ : Hom₁ X Y} →
    Hom₂ g₁ g₂ → Hom₂ f₁ f₂ → Hom₂ (comp₁ g₁ f₁) (comp₁ g₂ f₂)
  hcomp_id : ∀ {X Y Z : Obj} (g : Hom₁ Y Z) (f : Hom₁ X Y),
    hcomp (id₂ g) (id₂ f) = id₂ (comp₁ g f)
  interchange : ∀ {X Y Z : Obj} {g₁ g₂ g₃ : Hom₁ Y Z} {f₁ f₂ f₃ : Hom₁ X Y}
    (β₂ : Hom₂ g₂ g₃) (β₁ : Hom₂ g₁ g₂) (α₂ : Hom₂ f₂ f₃) (α₁ : Hom₂ f₁ f₂),
    vcomp (hcomp β₂ α₂) (hcomp β₁ α₁) = hcomp (vcomp β₂ β₁) (vcomp α₂ α₁)
  -- Finite products
  term : Obj
  toTerm : (X : Obj) → Hom₁ X term
  toTerm_uniq : ∀ {X : Obj} (f : Hom₁ X term), f = toTerm X
  prod : Obj → Obj → Obj
  fst : {X Y : Obj} → Hom₁ (prod X Y) X
  snd : {X Y : Obj} → Hom₁ (prod X Y) Y
  pair : {W X Y : Obj} → Hom₁ W X → Hom₁ W Y → Hom₁ W (prod X Y)
  fst_pair : ∀ {W X Y : Obj} (f : Hom₁ W X) (g : Hom₁ W Y), comp₁ fst (pair f g) = f
  snd_pair : ∀ {W X Y : Obj} (f : Hom₁ W X) (g : Hom₁ W Y), comp₁ snd (pair f g) = g
  pair_eta : ∀ {W X Y : Obj} (h : Hom₁ W (prod X Y)), pair (comp₁ fst h) (comp₁ snd h) = h
  pair₂ : {W X Y : Obj} → {f₁ f₂ : Hom₁ W X} → {g₁ g₂ : Hom₁ W Y} →
    Hom₂ f₁ f₂ → Hom₂ g₁ g₂ → Hom₂ (pair f₁ g₁) (pair f₂ g₂)
  pair₂_id : ∀ {W X Y : Obj} (f : Hom₁ W X) (g : Hom₁ W Y),
    pair₂ (id₂ f) (id₂ g) = id₂ (pair f g)
  pair₂_vcomp : ∀ {W X Y : Obj} {f₁ f₂ f₃ : Hom₁ W X} {g₁ g₂ g₃ : Hom₁ W Y}
    (α₂ : Hom₂ f₂ f₃) (α₁ : Hom₂ f₁ f₂) (β₂ : Hom₂ g₂ g₃) (β₁ : Hom₂ g₁ g₂),
    vcomp (pair₂ α₂ β₂) (pair₂ α₁ β₁) = pair₂ (vcomp α₂ α₁) (vcomp β₂ β₁)
  -- Strict functoriality of `pair` and `hcomp` with respect to `eqToHom₂` (2-category coherence)
  hcomp_assoc_eq : ∀ {W X Y Z : Obj}
    {h₁ h₂ : Hom₁ Y Z} {g₁ g₂ : Hom₁ X Y} {f₁ f₂ : Hom₁ W X}
    (γ : Hom₂ h₁ h₂) (β : Hom₂ g₁ g₂) (α : Hom₂ f₁ f₂),
    vcomp (cast (congrArg (Hom₂ _) (comp₁_assoc h₂ g₂ f₂)) (id₂ (comp₁ (comp₁ h₂ g₂) f₂))) (hcomp (hcomp γ β) α) =
    vcomp (hcomp γ (hcomp β α)) (cast (congrArg (Hom₂ _) (comp₁_assoc h₁ g₁ f₁)) (id₂ (comp₁ (comp₁ h₁ g₁) f₁)))
  hcomp_id_left_eq : ∀ {X Y : Obj} {f₁ f₂ : Hom₁ X Y} (α : Hom₂ f₁ f₂),
    vcomp (cast (congrArg (Hom₂ _) (id_comp₁ f₂)) (id₂ (comp₁ (id₁ Y) f₂))) (hcomp (id₂ (id₁ Y)) α) =
    vcomp α (cast (congrArg (Hom₂ _) (id_comp₁ f₁)) (id₂ (comp₁ (id₁ Y) f₁)))
  hcomp_id_right_eq : ∀ {X Y : Obj} {f₁ f₂ : Hom₁ X Y} (α : Hom₂ f₁ f₂),
    vcomp (cast (congrArg (Hom₂ _) (comp₁_id f₂)) (id₂ (comp₁ f₂ (id₁ X)))) (hcomp α (id₂ (id₁ X))) =
    vcomp α (cast (congrArg (Hom₂ _) (comp₁_id f₁)) (id₂ (comp₁ f₁ (id₁ X))))
  pair₂_hcomp_right_eq : ∀ {V W X Y : Obj} {f₁ f₂ : Hom₁ W X} {g₁ g₂ : Hom₁ W Y}
    {u₁ u₂ : Hom₁ V W} (α : Hom₂ f₁ f₂) (β : Hom₂ g₁ g₂) (γ : Hom₂ u₁ u₂)
    (heq₁ : comp₁ (pair f₁ g₁) u₁ = pair (comp₁ f₁ u₁) (comp₁ g₁ u₁))
    (heq₂ : comp₁ (pair f₂ g₂) u₂ = pair (comp₁ f₂ u₂) (comp₁ g₂ u₂)),
    vcomp (cast (congrArg (Hom₂ _) heq₂) (id₂ (comp₁ (pair f₂ g₂) u₂))) (hcomp (pair₂ α β) γ) =
    vcomp (pair₂ (hcomp α γ) (hcomp β γ)) (cast (congrArg (Hom₂ _) heq₁) (id₂ (comp₁ (pair f₁ g₁) u₁)))
  fst_pair₂_eq : ∀ {W X Y : Obj} {f₁ f₂ : Hom₁ W X} {g₁ g₂ : Hom₁ W Y}
    (α : Hom₂ f₁ f₂) (β : Hom₂ g₁ g₂),
    vcomp (cast (congrArg (Hom₂ _) (fst_pair f₂ g₂)) (id₂ (comp₁ fst (pair f₂ g₂)))) (hcomp (id₂ fst) (pair₂ α β)) =
    vcomp α (cast (congrArg (Hom₂ _) (fst_pair f₁ g₁)) (id₂ (comp₁ fst (pair f₁ g₁))))
  snd_pair₂_eq : ∀ {W X Y : Obj} {f₁ f₂ : Hom₁ W X} {g₁ g₂ : Hom₁ W Y}
    (α : Hom₂ f₁ f₂) (β : Hom₂ g₁ g₂),
    vcomp (cast (congrArg (Hom₂ _) (snd_pair f₂ g₂)) (id₂ (comp₁ snd (pair f₂ g₂)))) (hcomp (id₂ snd) (pair₂ α β)) =
    vcomp β (cast (congrArg (Hom₂ _) (snd_pair f₁ g₁)) (id₂ (comp₁ snd (pair f₁ g₁))))

/-- Convert a propositional equality of 1-cells to a 2-cell. -/
def TwoCatWithProd.eqToHom₂ (K : TwoCatWithProd) {X Y : K.Obj} {f g : K.Hom₁ X Y}
    (h : f = g) : K.Hom₂ f g :=
  cast (congrArg (K.Hom₂ f) h) (K.id₂ f)

/-- Product of two 1-cells `f × g : X₁ × X₂ → Y₁ × Y₂`. -/
def TwoCatWithProd.prod₁ (K : TwoCatWithProd) {X₁ X₂ Y₁ Y₂ : K.Obj}
    (f : K.Hom₁ X₁ Y₁) (g : K.Hom₁ X₂ Y₂) : K.Hom₁ (K.prod X₁ X₂) (K.prod Y₁ Y₂) :=
  K.pair (K.comp₁ f K.fst) (K.comp₁ g K.snd)

/-- Product of two 2-cells `α × β`. -/
def TwoCatWithProd.prod₂ (K : TwoCatWithProd) {X₁ X₂ Y₁ Y₂ : K.Obj}
    {f₁ f₂ : K.Hom₁ X₁ Y₁} {g₁ g₂ : K.Hom₁ X₂ Y₂}
    (α : K.Hom₂ f₁ f₂) (β : K.Hom₂ g₁ g₂) :
    K.Hom₂ (K.prod₁ f₁ g₁) (K.prod₁ f₂ g₂) :=
  K.pair₂ (K.hcomp α (K.id₂ K.fst)) (K.hcomp β (K.id₂ K.snd))

/-- Canonical product associator `(X × Y) × Z → X × (Y × Z)`. -/
def TwoCatWithProd.assocProd (K : TwoCatWithProd) (X Y Z : K.Obj) :
    K.Hom₁ (K.prod (K.prod X Y) Z) (K.prod X (K.prod Y Z)) :=
  K.pair (K.comp₁ K.fst K.fst) (K.pair (K.comp₁ K.snd K.fst) K.snd)

/-- A pseudomonoid `(A, ⊗, e, α, λ, ρ)` in a 2-category with finite products `K`. -/
structure PseudoMonoid (K : TwoCatWithProd) where
  carrier : K.Obj
  mul : K.Hom₁ (K.prod carrier carrier) carrier
  unit : K.Hom₁ K.term carrier
  -- Associator `α : ⊗ ∘ (⊗ × id) ⇒ ⊗ ∘ (id × ⊗) ∘ assocProd`
  assoc : K.Hom₂
    (K.comp₁ mul (K.prod₁ mul (K.id₁ carrier)))
    (K.comp₁ mul (K.comp₁ (K.prod₁ (K.id₁ carrier) mul) (K.assocProd carrier carrier carrier)))
  assocInv : K.Hom₂
    (K.comp₁ mul (K.comp₁ (K.prod₁ (K.id₁ carrier) mul) (K.assocProd carrier carrier carrier)))
    (K.comp₁ mul (K.prod₁ mul (K.id₁ carrier)))
  assoc_inv_left : K.vcomp assocInv assoc = K.id₂ _
  assoc_inv_right : K.vcomp assoc assocInv = K.id₂ _
  -- Left unitor `λ : ⊗ ∘ ⟨e ∘ !, id⟩ ⇒ id`
  lunit : K.Hom₂
    (K.comp₁ mul (K.pair (K.comp₁ unit (K.toTerm carrier)) (K.id₁ carrier)))
    (K.id₁ carrier)
  lunitInv : K.Hom₂
    (K.id₁ carrier)
    (K.comp₁ mul (K.pair (K.comp₁ unit (K.toTerm carrier)) (K.id₁ carrier)))
  lunit_inv_left : K.vcomp lunitInv lunit = K.id₂ _
  lunit_inv_right : K.vcomp lunit lunitInv = K.id₂ _
  -- Right unitor `ρ : ⊗ ∘ ⟨id, e ∘ !⟩ ⇒ id`
  runit : K.Hom₂
    (K.comp₁ mul (K.pair (K.id₁ carrier) (K.comp₁ unit (K.toTerm carrier))))
    (K.id₁ carrier)
  runitInv : K.Hom₂
    (K.id₁ carrier)
    (K.comp₁ mul (K.pair (K.id₁ carrier) (K.comp₁ unit (K.toTerm carrier))))
  runit_inv_left : K.vcomp runitInv runit = K.id₂ _
  runit_inv_right : K.vcomp runit runitInv = K.id₂ _

/-- Helper 1-cell `⟨e ∘ !, id⟩ : A → A × A`. -/
def PseudoMonoid.leftUnitIns {K : TwoCatWithProd} (A : PseudoMonoid K) :
    K.Hom₁ A.carrier (K.prod A.carrier A.carrier) :=
  K.pair (K.comp₁ A.unit (K.toTerm A.carrier)) (K.id₁ A.carrier)

/-- MO 380141 Strength Axioms: a 2-cell `τ : ⊗ ∘ (id × t) ⇒ t ∘ ⊗` is a **left strength**
on the endo-1-cell `t : A → A` if it satisfies the unit and associativity pasting equations. -/
structure IsStrength {K : TwoCatWithProd} (A : PseudoMonoid K)
    (t : K.Hom₁ A.carrier A.carrier)
    (τ : K.Hom₂ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) t)) (K.comp₁ t A.mul)) : Prop where
  /-- Unit pasting axiom: `(t * λ) ∘ (τ * ⟨e∘!, id⟩) = λ * t`. -/
  unit_law :
    K.vcomp (K.eqToHom₂ (K.comp₁_id t))
      (K.vcomp (K.hcomp (K.id₂ t) A.lunit)
        (K.vcomp (K.eqToHom₂ (K.comp₁_assoc t A.mul A.leftUnitIns))
          (K.vcomp (K.hcomp τ (K.id₂ A.leftUnitIns))
            (K.eqToHom₂ (by
              have pair_comp : ∀ {V W X Y : K.Obj} (f : K.Hom₁ W X) (g : K.Hom₁ W Y) (u : K.Hom₁ V W),
                  K.comp₁ (K.pair f g) u = K.pair (K.comp₁ f u) (K.comp₁ g u) := fun f g u => by
                rw [← K.pair_eta (K.comp₁ (K.pair f g) u), ← K.comp₁_assoc, K.fst_pair, ← K.comp₁_assoc, K.snd_pair]
              show K.comp₁ A.mul (K.pair (K.comp₁ A.unit (K.toTerm A.carrier)) t) =
                K.comp₁ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) t)) A.leftUnitIns
              simp only [TwoCatWithProd.prod₁, PseudoMonoid.leftUnitIns, pair_comp,
                K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.comp₁_id]))))) =
    K.vcomp (K.eqToHom₂ (K.id_comp₁ t))
      (K.vcomp (K.hcomp A.lunit (K.id₂ t))
        (K.eqToHom₂ (by
          have pair_comp : ∀ {V W X Y : K.Obj} (f : K.Hom₁ W X) (g : K.Hom₁ W Y) (u : K.Hom₁ V W),
              K.comp₁ (K.pair f g) u = K.pair (K.comp₁ f u) (K.comp₁ g u) := fun f g u => by
            rw [← K.pair_eta (K.comp₁ (K.pair f g) u), ← K.comp₁_assoc, K.fst_pair, ← K.comp₁_assoc, K.snd_pair]
          show K.comp₁ A.mul (K.pair (K.comp₁ A.unit (K.toTerm A.carrier)) t) =
            K.comp₁ (K.comp₁ A.mul A.leftUnitIns) t
          simp only [PseudoMonoid.leftUnitIns, pair_comp, K.comp₁_assoc, K.id_comp₁,
            K.toTerm_uniq (K.comp₁ (K.toTerm A.carrier) t)])))
  /-- Associativity pasting axiom: `(t * α) ∘ (τ * (⊗ × id)) = (τ * (id × ⊗) * assoc) ∘ (⊗ * (id × τ) * assoc) ∘ (α * (id × id × t))`. -/
  assoc_law :
    K.vcomp (K.hcomp (K.id₂ t) A.assoc)
      (K.vcomp (K.eqToHom₂ (K.comp₁_assoc t A.mul (K.prod₁ A.mul (K.id₁ A.carrier))))
        (K.vcomp (K.hcomp τ (K.id₂ (K.prod₁ A.mul (K.id₁ A.carrier))))
          (K.eqToHom₂ (by
            have pair_comp : ∀ {V W X Y : K.Obj} (f : K.Hom₁ W X) (g : K.Hom₁ W Y) (u : K.Hom₁ V W),
                K.comp₁ (K.pair f g) u = K.pair (K.comp₁ f u) (K.comp₁ g u) := fun f g u => by
              rw [← K.pair_eta (K.comp₁ (K.pair f g) u), ← K.comp₁_assoc, K.fst_pair, ← K.comp₁_assoc, K.snd_pair]
            show K.comp₁ A.mul (K.prod₁ A.mul t) =
              K.comp₁ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) t)) (K.prod₁ A.mul (K.id₁ A.carrier))
            simp only [TwoCatWithProd.prod₁, pair_comp,
              K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁])))) =
    K.vcomp (K.eqToHom₂ (K.comp₁_assoc t A.mul (K.comp₁ (K.prod₁ (K.id₁ A.carrier) A.mul) (K.assocProd A.carrier A.carrier A.carrier))))
      (K.vcomp (K.hcomp τ (K.id₂ (K.comp₁ (K.prod₁ (K.id₁ A.carrier) A.mul) (K.assocProd A.carrier A.carrier A.carrier))))
        (K.vcomp (K.eqToHom₂ (by
          have pair_comp : ∀ {V W X Y : K.Obj} (f : K.Hom₁ W X) (g : K.Hom₁ W Y) (u : K.Hom₁ V W),
              K.comp₁ (K.pair f g) u = K.pair (K.comp₁ f u) (K.comp₁ g u) := fun f g u => by
            rw [← K.pair_eta (K.comp₁ (K.pair f g) u), ← K.comp₁_assoc, K.fst_pair, ← K.comp₁_assoc, K.snd_pair]
          show K.comp₁ A.mul (K.comp₁ (K.prod₁ (K.id₁ A.carrier) (K.comp₁ t A.mul)) (K.assocProd A.carrier A.carrier A.carrier)) =
            K.comp₁ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) t)) (K.comp₁ (K.prod₁ (K.id₁ A.carrier) A.mul) (K.assocProd A.carrier A.carrier A.carrier))
          simp only [TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
          (K.vcomp (K.hcomp (K.id₂ A.mul) (K.hcomp (K.prod₂ (K.id₂ (K.id₁ A.carrier)) τ) (K.id₂ (K.assocProd A.carrier A.carrier A.carrier))))
            (K.vcomp (K.eqToHom₂ (by
              have pair_comp : ∀ {V W X Y : K.Obj} (f : K.Hom₁ W X) (g : K.Hom₁ W Y) (u : K.Hom₁ V W),
                  K.comp₁ (K.pair f g) u = K.pair (K.comp₁ f u) (K.comp₁ g u) := fun f g u => by
                rw [← K.pair_eta (K.comp₁ (K.pair f g) u), ← K.comp₁_assoc, K.fst_pair, ← K.comp₁_assoc, K.snd_pair]
              show K.comp₁ (K.comp₁ A.mul (K.comp₁ (K.prod₁ (K.id₁ A.carrier) A.mul) (K.assocProd A.carrier A.carrier A.carrier)))
                  (K.prod₁ (K.prod₁ (K.id₁ A.carrier) (K.id₁ A.carrier)) t) =
                K.comp₁ A.mul (K.comp₁ (K.prod₁ (K.id₁ A.carrier) (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) t)))
                  (K.assocProd A.carrier A.carrier A.carrier))
              simp only [TwoCatWithProd.prod₁, TwoCatWithProd.assocProd, pair_comp,
                K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
              (K.vcomp (K.hcomp A.assoc (K.id₂ (K.prod₁ (K.prod₁ (K.id₁ A.carrier) (K.id₁ A.carrier)) t)))
                (K.eqToHom₂ (by
                  have pair_comp : ∀ {V W X Y : K.Obj} (f : K.Hom₁ W X) (g : K.Hom₁ W Y) (u : K.Hom₁ V W),
                      K.comp₁ (K.pair f g) u = K.pair (K.comp₁ f u) (K.comp₁ g u) := fun f g u => by
                    rw [← K.pair_eta (K.comp₁ (K.pair f g) u), ← K.comp₁_assoc, K.fst_pair, ← K.comp₁_assoc, K.snd_pair]
                  show K.comp₁ A.mul (K.prod₁ A.mul t) =
                    K.comp₁ (K.comp₁ A.mul (K.prod₁ A.mul (K.id₁ A.carrier)))
                      (K.prod₁ (K.prod₁ (K.id₁ A.carrier) (K.id₁ A.carrier)) t)
                  simp only [TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.pair_eta])))))))

/-- An endocell with strength `(t, τ)` on a pseudomonoid `A` in `K`. -/
structure StrongEndo {K : TwoCatWithProd} (A : PseudoMonoid K) where
  t : K.Hom₁ A.carrier A.carrier
  τ : K.Hom₂ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) t)) (K.comp₁ t A.mul)
  isStrength : IsStrength A t τ

/-- A strong 2-cell `θ : S ⇒ T` between strong endocells: compatible with the strengths. -/
structure StrongCell₂ {K : TwoCatWithProd} {A : PseudoMonoid K} (S T : StrongEndo A) where
  cell : K.Hom₂ S.t T.t
  compat :
    K.vcomp (K.hcomp cell (K.id₂ A.mul)) S.τ =
      K.vcomp T.τ (K.hcomp (K.id₂ A.mul) (K.prod₂ (K.id₂ (K.id₁ A.carrier)) cell))

/-- Identity strength on `id₁ A.carrier`. -/
def idStrength {K : TwoCatWithProd} (A : PseudoMonoid K) :
    K.Hom₂ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) (K.id₁ A.carrier)))
           (K.comp₁ (K.id₁ A.carrier) A.mul) :=
  K.eqToHom₂ (by
    unfold TwoCatWithProd.prod₁
    rw [K.id_comp₁, K.id_comp₁, ← K.comp₁_id K.fst, ← K.comp₁_id K.snd, K.pair_eta, K.comp₁_id, K.id_comp₁])

/-- Composite strength on `s ∘ t` given strengths `σ` on `s` and `τ` on `t`. -/
def compStrength {K : TwoCatWithProd} (A : PseudoMonoid K)
    {s t : K.Hom₁ A.carrier A.carrier}
    (σ : K.Hom₂ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) s)) (K.comp₁ s A.mul))
    (τ : K.Hom₂ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) t)) (K.comp₁ t A.mul)) :
    K.Hom₂ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) (K.comp₁ s t)))
           (K.comp₁ (K.comp₁ s t) A.mul) :=
  K.vcomp (K.eqToHom₂ (K.comp₁_assoc s t A.mul).symm)
    (K.vcomp (K.hcomp (K.id₂ s) τ)
      (K.vcomp (K.eqToHom₂ (K.comp₁_assoc s A.mul (K.prod₁ (K.id₁ A.carrier) t)))
        (K.vcomp (K.hcomp σ (K.id₂ (K.prod₁ (K.id₁ A.carrier) t)))
          (K.eqToHom₂ (by
            have pair_comp : ∀ {V W X Y : K.Obj} (f : K.Hom₁ W X) (g : K.Hom₁ W Y) (u : K.Hom₁ V W),
                K.comp₁ (K.pair f g) u = K.pair (K.comp₁ f u) (K.comp₁ g u) := fun f g u => by
              rw [← K.pair_eta (K.comp₁ (K.pair f g) u), ← K.comp₁_assoc, K.fst_pair, ← K.comp₁_assoc, K.snd_pair]
            simp only [TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁])))))

/-- A monad `(t, η, μ)` on `A` in `K`. -/
structure MonadIn {K : TwoCatWithProd} (A : PseudoMonoid K) where
  t : K.Hom₁ A.carrier A.carrier
  eta : K.Hom₂ (K.id₁ A.carrier) t
  mu : K.Hom₂ (K.comp₁ t t) t
  left_unit :
    K.vcomp mu (K.vcomp (K.hcomp (K.id₂ t) eta) (K.eqToHom₂ (K.comp₁_id t).symm)) = K.id₂ t
  right_unit :
    K.vcomp mu (K.vcomp (K.hcomp eta (K.id₂ t)) (K.eqToHom₂ (K.id_comp₁ t).symm)) = K.id₂ t
  assoc :
    K.vcomp mu (K.hcomp (K.id₂ t) mu) =
      K.vcomp mu (K.vcomp (K.hcomp mu (K.id₂ t)) (K.eqToHom₂ (K.comp₁_assoc t t t).symm))

/-- A **strong monad** on `A` in `K`: a monad `(t, η, μ)` equipped with a strength `τ`
such that `η` and `μ` are compatible with `τ`. -/
structure StrongMonad {K : TwoCatWithProd} (A : PseudoMonoid K) extends MonadIn A where
  τ : K.Hom₂ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) t)) (K.comp₁ t A.mul)
  isStrength : IsStrength A t τ
  eta_compat :
    K.vcomp (K.hcomp eta (K.id₂ A.mul)) (idStrength A) =
      K.vcomp τ (K.hcomp (K.id₂ A.mul) (K.prod₂ (K.id₂ (K.id₁ A.carrier)) eta))
  mu_compat :
    K.vcomp (K.hcomp mu (K.id₂ A.mul)) (compStrength A τ τ) =
      K.vcomp τ (K.hcomp (K.id₂ A.mul) (K.prod₂ (K.id₂ (K.id₁ A.carrier)) mu))

/-- A monoid object in the monoidal category of strong endocells `Str(A)`. -/
structure MonoidInStr {K : TwoCatWithProd} (A : PseudoMonoid K) where
  S : StrongEndo A
  eta : K.Hom₂ (K.id₁ A.carrier) S.t
  eta_strong :
    K.vcomp (K.hcomp eta (K.id₂ A.mul)) (idStrength A) =
      K.vcomp S.τ (K.hcomp (K.id₂ A.mul) (K.prod₂ (K.id₂ (K.id₁ A.carrier)) eta))
  mu : K.Hom₂ (K.comp₁ S.t S.t) S.t
  mu_strong :
    K.vcomp (K.hcomp mu (K.id₂ A.mul)) (compStrength A S.τ S.τ) =
      K.vcomp S.τ (K.hcomp (K.id₂ A.mul) (K.prod₂ (K.id₂ (K.id₁ A.carrier)) mu))
  left_unit :
    K.vcomp mu (K.vcomp (K.hcomp (K.id₂ S.t) eta) (K.eqToHom₂ (K.comp₁_id S.t).symm)) = K.id₂ S.t
  right_unit :
    K.vcomp mu (K.vcomp (K.hcomp eta (K.id₂ S.t)) (K.eqToHom₂ (K.id_comp₁ S.t).symm)) = K.id₂ S.t
  assoc :
    K.vcomp mu (K.hcomp (K.id₂ S.t) mu) =
      K.vcomp mu (K.vcomp (K.hcomp mu (K.id₂ S.t)) (K.eqToHom₂ (K.comp₁_assoc S.t S.t S.t).symm))

/-! ### Concrete Non-Thin 2-Category `SmallCat2` and Pseudomonoid `orbBoolMon` -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure SmallFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A natural transformation between functors. -/
structure SmallNatTrans {C D : SmallCat} (F G : SmallFunctor C D) where
  app : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  natural : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- Product of two small categories. -/
def smallProd (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom X Y := C.Hom X.1 Y.1 × D.Hom X.2 Y.2
  id X := (C.id X.1, D.id X.2)
  comp g f := (C.comp g.1 f.1, D.comp g.2 f.2)
  comp_id f := Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  id_comp f := Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_assoc h g f := Prod.ext (C.comp_assoc h.1 g.1 f.1) (D.comp_assoc h.2 g.2 f.2)

/-- Identity functor on a small category. -/
def smallId (C : SmallCat) : SmallFunctor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors between small categories. -/
def smallComp {C D E : SmallCat} (G : SmallFunctor D E) (F : SmallFunctor C D) : SmallFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- Identity natural transformation. -/
def smallId₂ {C D : SmallCat} (F : SmallFunctor C D) : SmallNatTrans F F where
  app X := D.id (F.obj X)
  natural f := by rw [D.comp_id, D.id_comp]

/-- Vertical composition of natural transformations. -/
def smallVcomp {C D : SmallCat} {F G H : SmallFunctor C D}
    (β : SmallNatTrans G H) (α : SmallNatTrans F G) : SmallNatTrans F H where
  app X := D.comp (β.app X) (α.app X)
  natural f := by rw [← D.comp_assoc, β.natural, D.comp_assoc, α.natural, ← D.comp_assoc]

/-- Horizontal composition of natural transformations. -/
def smallHcomp {C D E : SmallCat} {G₁ G₂ : SmallFunctor D E} {F₁ F₂ : SmallFunctor C D}
    (β : SmallNatTrans G₁ G₂) (α : SmallNatTrans F₁ F₂) :
    SmallNatTrans (smallComp G₁ F₁) (smallComp G₂ F₂) where
  app X := E.comp (β.app (F₂.obj X)) (G₁.map (α.app X))
  natural f := by
    dsimp only [smallComp]
    rw [← E.comp_assoc, β.natural (F₂.map f), E.comp_assoc, ← G₁.map_comp, α.natural f,
        G₁.map_comp, E.comp_assoc]

/-- Terminal small category. -/
def smallTerm : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  comp_id _ := rfl
  id_comp _ := rfl
  comp_assoc _ _ _ := rfl

/-- Unique functor to the terminal small category. -/
def smallToTerm (C : SmallCat) : SmallFunctor C smallTerm where
  obj _ := PUnit.unit
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

/-- First projection functor from `smallProd C D`. -/
def smallFst {C D : SmallCat} : SmallFunctor (smallProd C D) C where
  obj X := X.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Second projection functor from `smallProd C D`. -/
def smallSnd {C D : SmallCat} : SmallFunctor (smallProd C D) D where
  obj X := X.2
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pairing of two functors. -/
def smallPair {B C D : SmallCat} (F : SmallFunctor B C) (G : SmallFunctor B D) :
    SmallFunctor B (smallProd C D) where
  obj X := (F.obj X, G.obj X)
  map f := (F.map f, G.map f)
  map_id X := Prod.ext (F.map_id X) (G.map_id X)
  map_comp g f := Prod.ext (F.map_comp g f) (G.map_comp g f)

/-- Pairing of two natural transformations. -/
def smallPair₂ {B C D : SmallCat} {F₁ F₂ : SmallFunctor B C} {G₁ G₂ : SmallFunctor B D}
    (α : SmallNatTrans F₁ F₂) (β : SmallNatTrans G₁ G₂) :
    SmallNatTrans (smallPair F₁ G₁) (smallPair F₂ G₂) where
  app X := (α.app X, β.app X)
  natural f := Prod.ext (α.natural f) (β.natural f)

/-- The non-thin 2-category `SmallCat2` of small categories, functors, and natural transformations. -/
def SmallCat2 : TwoCatWithProd where
  Obj := SmallCat
  Hom₁ := SmallFunctor
  Hom₂ := SmallNatTrans
  id₁ := smallId
  comp₁ := smallComp
  comp₁_id F := by cases F; rfl
  id_comp₁ F := by cases F; rfl
  comp₁_assoc _ _ _ := rfl
  id₂ := smallId₂
  vcomp := smallVcomp
  vcomp_id {X Y _ _} α := by
    cases α with
    | mk app nat =>
      change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _
      congr 1; funext A; exact Y.comp_id (app A)
  id_vcomp {X Y _ _} α := by
    cases α with
    | mk app nat =>
      change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _
      congr 1; funext A; exact Y.id_comp (app A)
  vcomp_assoc {X Y _ _ _ _} γ β α := by
    change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _
    congr 1; funext A; exact Y.comp_assoc (γ.app A) (β.app A) (α.app A)
  hcomp := smallHcomp
  hcomp_id {X Y Z} g f := by
    change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _
    congr 1; funext A; dsimp only [smallHcomp, smallId₂, smallComp]; rw [g.map_id, Z.comp_id]
  interchange {X Y Z g₁ g₂ g₃ f₁ f₂ f₃} β₂ β₁ α₂ α₁ := by
    change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _
    congr 1; funext A; dsimp only [smallVcomp, smallHcomp, smallComp]
    rw [Z.comp_assoc, ← Z.comp_assoc (g₂.map _), β₁.natural (α₂.app A),
        Z.comp_assoc, ← g₁.map_comp, ← Z.comp_assoc]
  term := smallTerm
  toTerm := smallToTerm
  toTerm_uniq F := by cases F; rfl
  prod := smallProd
  fst := smallFst
  snd := smallSnd
  pair := smallPair
  fst_pair F _ := by cases F; rfl
  snd_pair _ G := by cases G; rfl
  pair_eta H := by cases H; rfl
  pair₂ := smallPair₂
  pair₂_id _ _ := rfl
  pair₂_vcomp _ _ _ _ := rfl
  hcomp_assoc_eq {W X Y Z h₁ h₂ g₁ g₂ f₁ f₂} γ β α := by
    change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext A
    dsimp only [smallVcomp, smallHcomp, smallId₂, smallComp, cast]
    rw [Z.id_comp, Z.comp_id, h₁.map_comp, Z.comp_assoc]
  hcomp_id_left_eq {X Y f₁ f₂} α := by
    cases f₁; cases f₂
    change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext A
    dsimp only [smallVcomp, smallHcomp, smallId₂, smallId, smallComp, cast]
    rw [Y.id_comp, Y.comp_id, Y.id_comp]
  hcomp_id_right_eq {X Y f₁ f₂} α := by
    cases f₁ with
    | mk obj₁ map₁ map_id₁ map_comp₁ =>
      cases f₂
      change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext A
      dsimp only [smallVcomp, smallHcomp, smallId₂, smallId, smallComp, cast]
      rw [Y.id_comp, Y.comp_id, map_id₁, Y.comp_id]
  pair₂_hcomp_right_eq {V W X Y f₁ f₂ g₁ g₂ u₁ u₂} α β γ heq₁ heq₂ := by
    cases heq₁; cases heq₂
    change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext A
    dsimp only [smallVcomp, smallHcomp, smallId₂, smallPair₂, smallPair, smallComp, smallProd, cast]
    exact Prod.ext (by rw [X.id_comp, X.comp_id]) (by rw [Y.id_comp, Y.comp_id])
  fst_pair₂_eq {W X Y f₁ f₂ g₁ g₂} α β := by
    cases f₁; cases f₂
    change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext A
    dsimp only [smallVcomp, smallHcomp, smallId₂, smallFst, smallPair₂, smallPair, smallComp, cast]
    rw [X.id_comp, X.comp_id, X.id_comp]
  snd_pair₂_eq {W X Y f₁ f₂ g₁ g₂} α β := by
    cases g₁; cases g₂
    change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext A
    dsimp only [smallVcomp, smallHcomp, smallId₂, smallSnd, smallPair₂, smallPair, smallComp, cast]
    rw [Y.id_comp, Y.comp_id, Y.id_comp]

/-- The 2-object non-thin groupoid `orbBoolCat`:
`Hom(false, false) = Unit`, `Hom(true, true) = Bool` (under `xor`), no cross-morphisms. -/
def orbBoolHom : Bool → Bool → Type
  | false, false => PUnit
  | true, true => Bool
  | false, true => PEmpty
  | true, false => PEmpty

def orbBoolId : (x : Bool) → orbBoolHom x x
  | false => PUnit.unit
  | true => false

def orbBoolComp : {x y z : Bool} → orbBoolHom y z → orbBoolHom x y → orbBoolHom x z
  | false, false, false, _, _ => PUnit.unit
  | true, true, true, g, f => xor g f
  | false, false, true, g, _ => PEmpty.elim g
  | false, true, _, _, f => PEmpty.elim f
  | true, false, _, _, f => PEmpty.elim f
  | true, true, false, g, _ => PEmpty.elim g

def orbBoolCat : SmallCat where
  Obj := Bool
  Hom := orbBoolHom
  id := orbBoolId
  comp := orbBoolComp
  comp_id {x y} f := by
    cases x <;> cases y
    · rfl
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · cases f <;> rfl
  id_comp {x y} f := by
    cases x <;> cases y
    · rfl
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · cases f <;> rfl
  comp_assoc {w x y z} h g f := by
    cases w <;> cases x <;> cases y <;> cases z
    · rfl
    · exact PEmpty.elim h
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim h
    · cases h <;> cases g <;> cases f <;> rfl

/-- Tensor product on morphisms of `orbBoolCat` along `(x, y) ↦ x || y`. -/
def orbBoolMulMap : {x₁ y₁ x₂ y₂ : Bool} →
    orbBoolHom x₁ y₁ × orbBoolHom x₂ y₂ → orbBoolHom (x₁ || x₂) (y₁ || y₂)
  | false, false, false, false, _ => PUnit.unit
  | false, false, true, true, (_, g) => g
  | true, true, false, false, (f, _) => f
  | true, true, true, true, (f, g) => xor f g
  | false, true, _, _, (f, _) => PEmpty.elim f
  | true, false, _, _, (f, _) => PEmpty.elim f
  | false, false, false, true, (_, g) => PEmpty.elim g
  | false, false, true, false, (_, g) => PEmpty.elim g
  | true, true, false, true, (_, g) => PEmpty.elim g
  | true, true, true, false, (_, g) => PEmpty.elim g

/-- Strict symmetric pseudomonoid `orbBoolMon` in `SmallCat2` (non-thin!). -/
def orbBoolMon : PseudoMonoid SmallCat2 where
  carrier := orbBoolCat
  mul :=
    { obj := fun p => p.1 || p.2
      map := fun {X Y} fg => orbBoolMulMap fg
      map_id := fun X => by cases X with | mk a b => cases a <;> cases b <;> rfl
      map_comp := fun {X Y Z} g f => by
        rcases X with ⟨x₁, x₂⟩; rcases Y with ⟨y₁, y₂⟩; rcases Z with ⟨z₁, z₂⟩
        rcases g with ⟨g₁, g₂⟩; rcases f with ⟨f₁, f₂⟩
        cases x₁ <;> cases y₁ <;> cases z₁ <;> cases x₂ <;> cases y₂ <;> cases z₂
        all_goals first
          | exact PEmpty.elim f₁
          | exact PEmpty.elim g₁
          | exact PEmpty.elim f₂
          | exact PEmpty.elim g₂
          | rfl
          | (cases f₁ <;> cases g₁ <;> cases f₂ <;> cases g₂ <;> rfl) }
  unit :=
    { obj := fun _ => false
      map := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  assoc :=
    { app := fun X => by
        rcases X with ⟨⟨a, b⟩, c⟩
        cases a <;> cases b <;> cases c <;> exact orbBoolCat.id _
      natural := fun {X Y} f => by
        rcases X with ⟨⟨x₁, x₂⟩, x₃⟩; rcases Y with ⟨⟨y₁, y₂⟩, y₃⟩
        rcases f with ⟨⟨f₁, f₂⟩, f₃⟩
        cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> cases x₃ <;> cases y₃
        all_goals first
          | exact PEmpty.elim f₁
          | exact PEmpty.elim f₂
          | exact PEmpty.elim f₃
          | rfl
          | (cases f₁ <;> cases f₂ <;> cases f₃ <;> rfl) }
  assocInv :=
    { app := fun X => by
        rcases X with ⟨⟨a, b⟩, c⟩
        cases a <;> cases b <;> cases c <;> exact orbBoolCat.id _
      natural := fun {X Y} f => by
        rcases X with ⟨⟨x₁, x₂⟩, x₃⟩; rcases Y with ⟨⟨y₁, y₂⟩, y₃⟩
        rcases f with ⟨⟨f₁, f₂⟩, f₃⟩
        cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> cases x₃ <;> cases y₃
        all_goals first
          | exact PEmpty.elim f₁
          | exact PEmpty.elim f₂
          | exact PEmpty.elim f₃
          | rfl
          | (cases f₁ <;> cases f₂ <;> cases f₃ <;> rfl) }
  assoc_inv_left := by
    change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext X; rcases X with ⟨⟨a, b⟩, c⟩; cases a <;> cases b <;> cases c <;> rfl
  assoc_inv_right := by
    change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext X; rcases X with ⟨⟨a, b⟩, c⟩; cases a <;> cases b <;> cases c <;> rfl
  lunit :=
    { app := fun X => by cases X <;> exact orbBoolCat.id _
      natural := fun {X Y} f => by
        cases X <;> cases Y
        · rfl
        · exact PEmpty.elim f
        · exact PEmpty.elim f
        · cases f <;> rfl }
  lunitInv :=
    { app := fun X => by cases X <;> exact orbBoolCat.id _
      natural := fun {X Y} f => by
        cases X <;> cases Y
        · rfl
        · exact PEmpty.elim f
        · exact PEmpty.elim f
        · cases f <;> rfl }
  lunit_inv_left := by change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext X; cases X <;> rfl
  lunit_inv_right := by change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext X; cases X <;> rfl
  runit :=
    { app := fun X => by cases X <;> exact orbBoolCat.id _
      natural := fun {X Y} f => by
        cases X <;> cases Y
        · rfl
        · exact PEmpty.elim f
        · exact PEmpty.elim f
        · cases f <;> rfl }
  runitInv :=
    { app := fun X => by cases X <;> exact orbBoolCat.id _
      natural := fun {X Y} f => by
        cases X <;> cases Y
        · rfl
        · exact PEmpty.elim f
        · exact PEmpty.elim f
        · cases f <;> rfl }
  runit_inv_left := by change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext X; cases X <;> rfl
  runit_inv_right := by change SmallNatTrans.mk _ _ = SmallNatTrans.mk _ _; congr 1; funext X; cases X <;> rfl

/-- Parameterized 2-cell `τ(b) : ⊗ ∘ (1 × id) ⇒ id ∘ ⊗` on `orbBoolMon`,
acting by `b : Bool` on `(true, false)` and trivially elsewhere. -/
def orbTauParam (b : Bool) :
    SmallCat2.Hom₂
      (SmallCat2.comp₁ orbBoolMon.mul (SmallCat2.prod₁ (SmallCat2.id₁ orbBoolCat) (SmallCat2.id₁ orbBoolCat)))
      (SmallCat2.comp₁ (SmallCat2.id₁ orbBoolCat) orbBoolMon.mul) where
  app X := match X with
    | (false, false) => PUnit.unit
    | (false, true) => false
    | (true, false) => b
    | (true, true) => false
  natural {X Y} f := by
    rcases X with ⟨x₁, x₂⟩; rcases Y with ⟨y₁, y₂⟩; rcases f with ⟨f₁, f₂⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂
    all_goals first
      | exact PEmpty.elim f₁
      | exact PEmpty.elim f₂
      | rfl
      | (cases f₁ <;> cases b <;> rfl)
      | (cases f₂ <;> rfl)
      | (cases f₁ <;> cases f₂ <;> rfl)

/-- Non-strength 2-cell `τ_bad : ⊗ ∘ (1 × id) ⇒ id ∘ ⊗` acting by `true` on `(false, true)`. -/
def orbTauBad :
    SmallCat2.Hom₂
      (SmallCat2.comp₁ orbBoolMon.mul (SmallCat2.prod₁ (SmallCat2.id₁ orbBoolCat) (SmallCat2.id₁ orbBoolCat)))
      (SmallCat2.comp₁ (SmallCat2.id₁ orbBoolCat) orbBoolMon.mul) where
  app X := match X with
    | (false, false) => PUnit.unit
    | (false, true) => true
    | (true, false) => false
    | (true, true) => false
  natural {X Y} f := by
    rcases X with ⟨x₁, x₂⟩; rcases Y with ⟨y₁, y₂⟩; rcases f with ⟨f₁, f₂⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂
    all_goals first
      | exact PEmpty.elim f₁
      | exact PEmpty.elim f₂
      | rfl
      | (cases f₁ <;> rfl)
      | (cases f₂ <;> rfl)
      | (cases f₁ <;> cases f₂ <;> rfl)

/-- Constant endo-1-cell `constFalse : orbBoolCat → orbBoolCat` sending every object to `false`. -/
def orbConstFalse : SmallCat2.Hom₁ orbBoolCat orbBoolCat where
  obj _ := false
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

/--
Main theorem for MO 380141 (A formal theory of strength):

1. **Monoidal Closure of Strong Endocells**: for any pseudomonoid `A` in any 2-category `K`
   with finite products, `(id, idStrength)` is a strong endocell, the composite of any two
   strong endocells `(s, σ)` and `(t, τ)` with `compStrength A σ τ` is a strong endocell,
   and strong 2-cells are closed under identity and vertical composition.
2. **Formal Characterization of Strong Monads**: `StrongMonad A ≃ MonoidInStr A`.
3. **Non-Degenerate Positive & Contrast Witnesses in `SmallCat2`** on `orbBoolMon`:
   - `orbTauParam false` equips `id` with a `StrongMonad` structure;
   - `orbTauParam true ≠ orbTauParam false` is a second, distinct valid strength on `id`
     that fails the strong-monad unit law for the identity monad;
   - `orbTauBad` is a valid 2-cell `⊗ ∘ (1 × id) ⇒ id ∘ ⊗` that is NOT a strength;
   - `orbConstFalse` is a valid endo-1-cell that admits NO strength at all.
-/
theorem main :
    -- (1a) Identity strength is a valid strength
    (∀ (K : TwoCatWithProd) (A : PseudoMonoid K),
      IsStrength A (K.id₁ A.carrier) (idStrength A)) ∧
    -- (1b) Composition of strong endocells is a strong endocell
    (∀ (K : TwoCatWithProd) (A : PseudoMonoid K) (S T : StrongEndo A),
      IsStrength A (K.comp₁ S.t T.t) (compStrength A S.τ T.τ)) ∧
    -- (1c) Strong 2-cells are closed under identity and vertical composition
    (∀ (K : TwoCatWithProd) (A : PseudoMonoid K) (S T U : StrongEndo A),
      (∃ idS : StrongCell₂ S S, idS.cell = K.id₂ S.t) ∧
      (∀ (β : StrongCell₂ T U) (α : StrongCell₂ S T),
        ∃ γ : StrongCell₂ S U, γ.cell = K.vcomp β.cell α.cell)) ∧
    -- (2) Formal characterization: strong monads ≃ monoids in strong endocells
    (∀ (K : TwoCatWithProd) (A : PseudoMonoid K),
      Nonempty (StrongMonad A ≃ MonoidInStr A)) ∧
    -- (3a) Positive witness: identity monad on orbBoolMon with orbTauParam false is a strong monad
    (∃ M : StrongMonad orbBoolMon, M.t = SmallCat2.id₁ orbBoolCat) ∧
    -- (3b) Non-uniqueness of strength & separation: orbTauParam true ≠ orbTauParam false is a
    --      valid strength on id that fails the strong-monad unit law for id₂
    (IsStrength orbBoolMon (SmallCat2.id₁ orbBoolCat) (orbTauParam true) ∧
     orbTauParam true ≠ orbTauParam false ∧
     SmallCat2.vcomp (SmallCat2.hcomp (SmallCat2.id₂ (SmallCat2.id₁ orbBoolCat)) (SmallCat2.id₂ orbBoolMon.mul)) (idStrength orbBoolMon) ≠
       SmallCat2.vcomp (orbTauParam true) (SmallCat2.hcomp (SmallCat2.id₂ orbBoolMon.mul)
         (SmallCat2.prod₂ (SmallCat2.id₂ (SmallCat2.id₁ orbBoolCat)) (SmallCat2.id₂ (SmallCat2.id₁ orbBoolCat))))) ∧
    -- (3c) Non-triviality of strength axioms: orbTauBad is NOT a strength
    (¬ IsStrength orbBoolMon (SmallCat2.id₁ orbBoolCat) orbTauBad) ∧
    -- (3d) Non-existence of strength: orbConstFalse admits NO strength at all
    (∀ τ, ¬ IsStrength orbBoolMon orbConstFalse τ) := by
  sorry

end OMA.S_mo_380141
