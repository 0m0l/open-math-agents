import Mathlib

/-!
# About isometric Banach algebra isomorphisms and WAP functionals

Source: https://mathoverflow.net/questions/443705

Formalizes Onur Oktay's MathOverflow question 443705 (asked 2023-03-28):

Given a Banach algebra `B` and a closed subalgebra `A ⊆ B` (via an isometric algebra
embedding `ι : A → B`), restriction `F ↦ F ∘ ι` induces a quotient map
`φ : B*/wap(B) → A*/wap(A)`. Following the post, `B` is called a small extension of `A`
(equivalently `A` is a large subalgebra of `B`) if `φ` is injective, i.e., every
continuous linear extension `F ∈ B*` of a functional in `wap(A)` lies in `wap(B)`.

For `A = ℓ¹(S)` (the convolution Banach algebra of a discrete cancellative semigroup `S`,
paired with its predual `c₀(S)`) and `B = wap(A)*` (equipped with the Arens product):
* Q1 asks for which classes of discrete cancellative semigroups `S`, `B = wap(A)*` is a
  small extension of `A`. We state the exact characterization: `B` is a small extension
  of `A` if and only if `S` is finite.
* Q2 asks whether, whenever Q1 is affirmative for `A = ℓ¹(S)`, there exists a reflexive
  Banach space `E` and a weak*-homeomorphic isometric algebra embedding `π : A → B(E)`
  such that `B(E)` is a small extension of `π(A)`. We state the affirmative answer.
-/

namespace OMA.S_mo_443705

universe u

/-- A complex Banach algebra multiplication on an existing complex normed space `A`. -/
structure BanachAlgMul (A : Type u) [NormedAddCommGroup A] [NormedSpace ℂ A] where
  mul : A → A → A
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  left_distrib : ∀ x y z, mul x (y + z) = mul x y + mul x z
  right_distrib : ∀ x y z, mul (x + y) z = mul x z + mul y z
  smul_mul : ∀ (c : ℂ) (x y : A), mul (c • x) y = c • mul x y
  mul_smul : ∀ (c : ℂ) (x y : A), mul x (c • y) = c • mul x y
  norm_mul_le : ∀ x y, ‖mul x y‖ ≤ ‖x‖ * ‖y‖

/-- The standard composition Banach algebra multiplication on `B(E) = E →L[ℂ] E`. -/
def opAlgMul (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    BanachAlgMul (E →L[ℂ] E) where
  mul := ContinuousLinearMap.comp
  mul_assoc := ContinuousLinearMap.comp_assoc
  left_distrib := ContinuousLinearMap.comp_add
  right_distrib := ContinuousLinearMap.add_comp
  smul_mul := ContinuousLinearMap.smul_comp
  mul_smul := fun c x y => ContinuousLinearMap.comp_smul x c y
  norm_mul_le := ContinuousLinearMap.opNorm_comp_le

/-- Left multiplication by `a` as a continuous linear endomorphism of `A`. -/
noncomputable def leftMulCLM {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (m : BanachAlgMul A) (a : A) : A →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun x => m.mul a x
      map_add' := m.left_distrib a
      map_smul' := fun c x => m.mul_smul c a x }
    ‖a‖ (m.norm_mul_le a)

/-- The right `A`-module action `(f · a)(x) = f(a * x)` on `A*`. -/
noncomputable def rightAction {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (m : BanachAlgMul A) (f : A →L[ℂ] ℂ) (a : A) : A →L[ℂ] ℂ :=
  f.comp (leftMulCLM m a)

/-- `f ∈ A*` is weakly almost periodic (`f ∈ wap(A)`) iff the image of the closed unit
ball under `a ↦ f · a` is relatively weakly compact in `A*`. -/
def IsWAP {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (m : BanachAlgMul A) (f : A →L[ℂ] ℂ) : Prop :=
  ∃ K : Set (WeakSpace ℂ (A →L[ℂ] ℂ)), IsCompact K ∧
    ∀ a : A, ‖a‖ ≤ 1 → (rightAction m f a : WeakSpace ℂ (A →L[ℂ] ℂ)) ∈ K

/-- `ι : A →L[ℂ] B` is an isometric algebra embedding. -/
def IsIsometricAlgEmbedding {A B : Type u}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mA : BanachAlgMul A) (mB : BanachAlgMul B) (ι : A →L[ℂ] B) : Prop :=
  (∀ x y : A, ι (mA.mul x y) = mB.mul (ι x) (ι y)) ∧ (∀ x : A, ‖ι x‖ = ‖x‖)

/-- `B` is a small extension of `A` along `ι : A →L[ℂ] B` iff the quotient map
`φ : B*/wap(B) → A*/wap(A)` induced by restriction `F ↦ F ∘ ι` is injective. -/
def IsSmallExtension {A B : Type u}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mA : BanachAlgMul A) (mB : BanachAlgMul B) (ι : A →L[ℂ] B) : Prop :=
  ∀ F : B →L[ℂ] ℂ, IsWAP mA (F.comp ι) → IsWAP mB F

/-- The Banach space `ℓ¹(S)` of absolutely summable complex functions on `S`. -/
abbrev L1Space (S : Type u) : Type u := lp (fun _ : S => ℂ) 1

/-- The predual `c₀(S)` of complex functions on `S` vanishing at infinity. -/
def C0Space (S : Type u) : Type u :=
  { g : S → ℂ // Filter.Tendsto g Filter.cofinite (nhds 0) }

/-- The canonical pairing between `c₀(S)` and `ℓ¹(S)`. -/
noncomputable def evalC0 {S : Type u} (g : C0Space S) (a : L1Space S) : ℂ :=
  ∑' s : S, (a : S → ℂ) s * g.1 s

/-- `mA` is the convolution multiplication on `ℓ¹(S)`: on point masses `δ_s * δ_t = δ_{s*t}`. -/
def IsL1Convolution (S : Type u) [Semigroup S] (mA : BanachAlgMul (L1Space S)) : Prop :=
  ∀ [DecidableEq S] (s t : S),
    mA.mul (lp.single 1 s (1 : ℂ)) (lp.single 1 t (1 : ℂ)) = lp.single 1 (s * t) (1 : ℂ)

/-- Wrapper giving a subspace `W ⊆ A*` its inherited normed-space topology cleanly. -/
def SubspaceNormed {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Subspace ℂ E) : Type u := ↥W

noncomputable instance {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Subspace ℂ E) : NormedAddCommGroup (SubspaceNormed W) :=
  Submodule.normedAddCommGroup W

noncomputable instance {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Subspace ℂ E) : NormedSpace ℂ (SubspaceNormed W) :=
  Submodule.normedSpace W

/-- The canonical inclusion `SubspaceNormed W →L[ℂ] E`. -/
noncomputable def subspaceIncl {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Subspace ℂ E) : SubspaceNormed W →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun w => w.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun w => (one_mul ‖w‖).symm.le)

/-- The canonical evaluation map `A → W*` for a subspace `W ⊆ A*`. -/
noncomputable def evalEmb {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (W : Subspace ℂ (A →L[ℂ] ℂ)) : A →L[ℂ] (SubspaceNormed W →L[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun a => (NormedSpace.inclusionInDoubleDual ℂ A a).comp (subspaceIncl W)
      map_add' := fun x y =>
        ContinuousLinearMap.ext fun w => map_add w.1 x y
      map_smul' := fun c x =>
        ContinuousLinearMap.ext fun w => map_smul w.1 c x }
    1
    (fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg a)) fun w =>
        (ContinuousLinearMap.le_opNorm w.1 a).trans
          (le_of_eq ((mul_comm ‖w.1‖ ‖a‖).trans (congrArg (· * ‖w.1‖) (one_mul ‖a‖).symm))))

/-- `mB` is the Arens product on `B = W*` (where `W = wap(A)`). -/
def IsArensProduct {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (mA : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (mB : BanachAlgMul (SubspaceNormed W →L[ℂ] ℂ)) : Prop :=
  ∀ (F G : SubspaceNormed W →L[ℂ] ℂ) (f g : SubspaceNormed W),
    (∀ (a : A) (hfa : rightAction mA f.1 a ∈ W),
      g.1 a = G (⟨rightAction mA f.1 a, hfa⟩ : SubspaceNormed W)) →
    (mB.mul F G) f = F g

/-- A complex Banach space `E` is reflexive iff the canonical map `E → E**` is surjective. -/
def IsReflexive (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ E)

/-- `π : ℓ¹(S) → B(E)` is weak*-to-weak* continuous and its inverse on `π(ℓ¹(S))` is
weak*-to-weak* continuous, with respect to the predual `c₀(S)` of `ℓ¹(S)` and the
projective tensor predual `E ⊗̂_π E*` of `B(E)`. -/
def IsWeakStarHomeoEmb (S : Type u) {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (π : L1Space S →L[ℂ] (E →L[ℂ] E)) : Prop :=
  (∀ (x : ℕ → E) (ξ : ℕ → (E →L[ℂ] ℂ)),
    Summable (fun n => ‖x n‖ * ‖ξ n‖) →
    ∃ g : C0Space S, ∀ a : L1Space S, ∑' n, ξ n (π a (x n)) = evalC0 g a) ∧
  (∀ g : C0Space S,
    ∃ (x : ℕ → E) (ξ : ℕ → (E →L[ℂ] ℂ)),
      Summable (fun n => ‖x n‖ * ‖ξ n‖) ∧
      ∀ a : L1Space S, evalC0 g a = ∑' n, ξ n (π a (x n)))

/-- Complete resolution of MO 443705 (Q1 and Q2) for every discrete cancellative semigroup `S`:
1. The convolution algebra `A = ℓ¹(S)`, its WAP subspace `W = wap(A)`, and the Arens-product
   dual algebra `B = W*` exist with canonical isometric algebra embedding `evalEmb W : A → B`.
2. (Q1) `B = wap(A)*` is a small extension of `A = ℓ¹(S)` if and only if `S` is finite.
3. (Q2) Whenever `B = wap(A)*` is a small extension of `A = ℓ¹(S)`, there exists a reflexive
   Banach space `E` and a weak*-homeomorphic isometric algebra embedding `π : A → B(E)` such
   that `B(E)` is a small extension of `π(A)`. -/
theorem main :
    ∀ (S : Type u) [Semigroup S] [IsCancelMul S],
      (∃ (mA : BanachAlgMul (L1Space S))
         (W : Subspace ℂ (L1Space S →L[ℂ] ℂ))
         (mB : BanachAlgMul (SubspaceNormed W →L[ℂ] ℂ)),
         IsL1Convolution S mA ∧
         (∀ f : L1Space S →L[ℂ] ℂ, f ∈ W ↔ IsWAP mA f) ∧
         IsArensProduct mA W mB ∧
         IsIsometricAlgEmbedding mA mB (evalEmb W)) ∧
      (∀ (mA : BanachAlgMul (L1Space S))
         (W : Subspace ℂ (L1Space S →L[ℂ] ℂ))
         (mB : BanachAlgMul (SubspaceNormed W →L[ℂ] ℂ)),
         IsL1Convolution S mA →
         (∀ f : L1Space S →L[ℂ] ℂ, f ∈ W ↔ IsWAP mA f) →
         IsArensProduct mA W mB →
         (IsSmallExtension mA mB (evalEmb W) ↔ Finite S) ∧
         (IsSmallExtension mA mB (evalEmb W) →
           ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
             (π : L1Space S →L[ℂ] (E →L[ℂ] E)),
             IsReflexive E ∧
             IsIsometricAlgEmbedding mA (opAlgMul E) π ∧
             IsWeakStarHomeoEmb S π ∧
             IsSmallExtension mA (opAlgMul E) π)) := by
  sorry

end OMA.S_mo_443705
