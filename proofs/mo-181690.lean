import OMAStatements.S_mo_181690

/-!
# Proof of MathOverflow 181690: Regular-singular flat connections descend from `ℂ` to `ℚ̄`

We prove the general descent theorem for any base field `K₀`, any algebraically closed
extension `k / K₀` (`ℚ̄`), and any field extension `L / k` (`ℂ`) with `IsScalarTower K₀ k L`:
if pullback `f_L*` along `f : V → W` induces an equivalence of categories between regular-singular
flat vector bundles on `W_L` and on `V_L`, then pullback `f_k*` induces an equivalence of
categories between regular-singular flat vector bundles on `W_k` and on `V_k`.

The proof proceeds in four completely algebraic steps:
1. Functoriality and reflection of `IsFlatConn`, `IsFlatConnHom`, `IsFlatConnIso`, and
   `HasRegSingularities` along any `K₀`-algebra homomorphism `φ : R →ₐ[K₀] S` (and reflection
   along injective `φ`, using flatness of every `K₀`-vector space over the field `K₀`).
2. Spreading out: every finite family of matrices over `L ⊗[K₀] M` descends to
   `R ⊗[K₀] M` for `R = Algebra.adjoin k (T : Set L)` with a finite set `T : Finset L`.
3. Specialization via Zariski's Lemma / Hilbert's Nullstellensatz: since `k` is algebraically
   closed and `R` is a nonzero finitely generated `k`-algebra, `R` has a `k`-algebra
   retraction `σ : R →ₐ[k] k`, whose scalar restriction `σ₀ : R →ₐ[K₀] k` satisfies
   `σ₀ ∘ ι_{k→R} = id_k`.
4. Applying spreading out, reflection along `R ↪ L`, and base change along `σ₀ : R → k`
   immediately yields all four parts of `IsPullbackEquiv K₀ k V W f`: preservation of regular
   singularities, faithfulness, fullness, and essential surjectivity.
-/

namespace OMA.P_mo_181690

open OMA.S_mo_181690
open scoped TensorProduct Matrix BigOperators

section TensorBaseChange

variable {K₀ R S T : Type} [Field K₀] [CommRing R] [Algebra K₀ R]
  [CommRing S] [Algebra K₀ S] [CommRing T] [Algebra K₀ T]

/-- Base change of `R ⊗[K₀] M` along a `K₀`-algebra homomorphism `φ : R →ₐ[K₀] S`. -/
noncomputable def mapT (φ : R →ₐ[K₀] S) (M : Type) [AddCommMonoid M] [Module K₀ M] :
    (R ⊗[K₀] M) →ₗ[K₀] (S ⊗[K₀] M) :=
  φ.toLinearMap.rTensor M

lemma mapT_tmul (φ : R →ₐ[K₀] S) {M : Type} [AddCommMonoid M] [Module K₀ M] (r : R) (m : M) :
    mapT φ M (r ⊗ₜ[K₀] m) = φ r ⊗ₜ[K₀] m :=
  rfl

lemma mapT_id {M : Type} [AddCommMonoid M] [Module K₀ M] (x : S ⊗[K₀] M) :
    mapT (AlgHom.id K₀ S) M x = x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro s m; rfl
  · intro x₁ x₂ h₁ h₂; simp [h₁, h₂]

lemma mapT_comp (ψ : S →ₐ[K₀] T) (φ : R →ₐ[K₀] S) {M : Type} [AddCommMonoid M] [Module K₀ M]
    (x : R ⊗[K₀] M) :
    mapT ψ M (mapT φ M x) = mapT (ψ.comp φ) M x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro r m; rfl
  · intro x₁ x₂ h₁ h₂; simp [h₁, h₂]

lemma mapT_mul (φ : R →ₐ[K₀] S) {A : Type} [CommRing A] [Algebra K₀ A] (x y : R ⊗[K₀] A) :
    mapT φ A (x * y) = mapT φ A x * mapT φ A y := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro r₁ a₁
    refine TensorProduct.induction_on y ?_ ?_ ?_
    · simp
    · intro r₂ a₂
      simp [Algebra.TensorProduct.tmul_mul_tmul, mapT_tmul, map_mul]
    · intro y₁ y₂ h₁ h₂
      simp [mul_add, map_add, h₁, h₂]
  · intro x₁ x₂ h₁ h₂
    simp [add_mul, map_add, h₁, h₂]

lemma smulT_tmul {A M : Type} [CommRing A] [Algebra K₀ A]
    [AddCommGroup M] [Module K₀ M] [Module A M] [IsScalarTower K₀ A M]
    (s₁ s₂ : S) (a : A) (m : M) :
    smulT K₀ S (s₁ ⊗ₜ[K₀] a) (s₂ ⊗ₜ[K₀] m) = (s₁ * s₂) ⊗ₜ[K₀] (a • m) := by
  simp [smulT, TensorProduct.mapBilinear]

lemma wedgeT_tmul {M₁ M₂ : Type} [AddCommGroup M₁] [Module K₀ M₁]
    [AddCommGroup M₂] [Module K₀ M₂] (w : M₁ →ₗ[K₀] M₁ →ₗ[K₀] M₂)
    (s₁ s₂ : S) (m₁ m₂ : M₁) :
    wedgeT K₀ S w (s₁ ⊗ₜ[K₀] m₁) (s₂ ⊗ₜ[K₀] m₂) = (s₁ * s₂) ⊗ₜ[K₀] (w m₁ m₂) := by
  simp [wedgeT, TensorProduct.mapBilinear]

lemma mapT_smulT (φ : R →ₐ[K₀] S) {A M : Type} [CommRing A] [Algebra K₀ A]
    [AddCommGroup M] [Module K₀ M] [Module A M] [IsScalarTower K₀ A M]
    (x : R ⊗[K₀] A) (y : R ⊗[K₀] M) :
    mapT φ M (smulT K₀ R x y) = smulT K₀ S (mapT φ A x) (mapT φ M y) := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro r₁ a
    refine TensorProduct.induction_on y ?_ ?_ ?_
    · simp
    · intro r₂ m
      simp [smulT_tmul, mapT_tmul, map_mul]
    · intro y₁ y₂ h₁ h₂
      simp [map_add, h₁, h₂]
  · intro x₁ x₂ h₁ h₂
    simp [map_add, h₁, h₂]

lemma mapT_wedgeT (φ : R →ₐ[K₀] S) {M₁ M₂ : Type} [AddCommGroup M₁] [Module K₀ M₁]
    [AddCommGroup M₂] [Module K₀ M₂] (w : M₁ →ₗ[K₀] M₁ →ₗ[K₀] M₂)
    (x y : R ⊗[K₀] M₁) :
    mapT φ M₂ (wedgeT K₀ R w x y) = wedgeT K₀ S w (mapT φ M₁ x) (mapT φ M₁ y) := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro r₁ m₁
    refine TensorProduct.induction_on y ?_ ?_ ?_
    · simp
    · intro r₂ m₂
      simp [wedgeT_tmul, mapT_tmul, map_mul]
    · intro y₁ y₂ h₁ h₂
      simp [map_add, h₁, h₂]
  · intro x₁ x₂ h₁ h₂
    simp [map_add, h₁, h₂]

lemma mapT_lTensor (φ : R →ₐ[K₀] S) {M₁ M₂ : Type} [AddCommMonoid M₁] [Module K₀ M₁]
    [AddCommMonoid M₂] [Module K₀ M₂] (g : M₁ →ₗ[K₀] M₂) (x : R ⊗[K₀] M₁) :
    mapT φ M₂ (LinearMap.lTensor R g x) = LinearMap.lTensor S g (mapT φ M₁ x) := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro r m
    simp [mapT_tmul]
  · intro x₁ x₂ h₁ h₂
    simp [map_add, h₁, h₂]

lemma mapT_injective (φ : R →ₐ[K₀] S) (hφ : Function.Injective φ)
    (M : Type) [AddCommGroup M] [Module K₀ M] :
    Function.Injective (mapT φ M) := by
  let _ : Module.Free K₀ M := Module.Free.of_divisionRing K₀ M
  let _ : Module.Flat K₀ M := Module.Flat.of_free
  exact Module.Flat.rTensor_preserves_injective_linearMap φ.toLinearMap hφ

lemma matMap_id_mapT {m n : ℕ} {M : Type} [AddCommMonoid M] [Module K₀ M]
    (P : Matrix (Fin m) (Fin n) (S ⊗[K₀] M)) :
    matMap (mapT (AlgHom.id K₀ S) M) P = P := by
  ext a b
  exact mapT_id (P a b)

lemma matMap_comp_mapT (ψ : S →ₐ[K₀] T) (φ : R →ₐ[K₀] S) {m n : ℕ}
    {M : Type} [AddCommMonoid M] [Module K₀ M]
    (P : Matrix (Fin m) (Fin n) (R ⊗[K₀] M)) :
    matMap (mapT ψ M) (matMap (mapT φ M) P) = matMap (mapT (ψ.comp φ) M) P := by
  ext a b
  exact mapT_comp ψ φ (P a b)

lemma matMap_mapT_lTensor (φ : R →ₐ[K₀] S) {m n : ℕ}
    {M₁ M₂ : Type} [AddCommMonoid M₁] [Module K₀ M₁]
    [AddCommMonoid M₂] [Module K₀ M₂] (g : M₁ →ₗ[K₀] M₂)
    (P : Matrix (Fin m) (Fin n) (R ⊗[K₀] M₁)) :
    matMap (mapT φ M₂) (matMap (LinearMap.lTensor R g) P) =
      matMap (LinearMap.lTensor S g) (matMap (mapT φ M₁) P) := by
  ext a b
  exact mapT_lTensor φ g (P a b)

lemma mapT_eq_algMap (φ : R →ₐ[K₀] S) {A : Type} [CommRing A] [Algebra K₀ A]
    (x : R ⊗[K₀] A) :
    mapT φ A x = Algebra.TensorProduct.map φ (AlgHom.id K₀ A) x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro r a; rfl
  · intro x₁ x₂ h₁ h₂; simp [map_add, h₁, h₂]

lemma mapT_sum (φ : R →ₐ[K₀] S) {ι M : Type} [AddCommMonoid M] [Module K₀ M]
    (s : Finset ι) (f : ι → R ⊗[K₀] M) :
    mapT φ M (∑ b ∈ s, f b) = ∑ b ∈ s, mapT φ M (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact map_zero (mapT φ M)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

lemma matMap_mapT_mul (φ : R →ₐ[K₀] S) {A : Type} [CommRing A] [Algebra K₀ A] {m n p : ℕ}
    (P : Matrix (Fin m) (Fin n) (R ⊗[K₀] A)) (Q : Matrix (Fin n) (Fin p) (R ⊗[K₀] A)) :
    matMap (mapT φ A) (P * Q) = matMap (mapT φ A) P * matMap (mapT φ A) Q := by
  have h : (mapT φ A : R ⊗[K₀] A → S ⊗[K₀] A) =
      Algebra.TensorProduct.map φ (AlgHom.id K₀ A) :=
    funext (mapT_eq_algMap φ)
  rw [h]
  exact Matrix.map_mul (f := Algebra.TensorProduct.map φ (AlgHom.id K₀ A))

lemma matMap_mapT_smulL (φ : R →ₐ[K₀] S) {A M : Type} [CommRing A] [Algebra K₀ A]
    [AddCommGroup M] [Module K₀ M] [Module A M] [IsScalarTower K₀ A M] {m n p : ℕ}
    (P : Matrix (Fin m) (Fin n) (R ⊗[K₀] A)) (Q : Matrix (Fin n) (Fin p) (R ⊗[K₀] M)) :
    matMap (mapT φ M) (matSmulL K₀ R P Q) =
      matSmulL K₀ S (matMap (mapT φ A) P) (matMap (mapT φ M) Q) := by
  ext a c
  change mapT φ M (∑ b : Fin n, smulT K₀ R (P a b) (Q b c)) =
    ∑ b : Fin n, smulT K₀ S (mapT φ A (P a b)) (mapT φ M (Q b c))
  rw [mapT_sum]
  exact Finset.sum_congr rfl fun b _ => mapT_smulT φ (P a b) (Q b c)

lemma matMap_mapT_smulR (φ : R →ₐ[K₀] S) {A M : Type} [CommRing A] [Algebra K₀ A]
    [AddCommGroup M] [Module K₀ M] [Module A M] [IsScalarTower K₀ A M] {m n p : ℕ}
    (Q : Matrix (Fin m) (Fin n) (R ⊗[K₀] M)) (P : Matrix (Fin n) (Fin p) (R ⊗[K₀] A)) :
    matMap (mapT φ M) (matSmulR K₀ R Q P) =
      matSmulR K₀ S (matMap (mapT φ M) Q) (matMap (mapT φ A) P) := by
  ext a c
  change mapT φ M (∑ b : Fin n, smulT K₀ R (P b c) (Q a b)) =
    ∑ b : Fin n, smulT K₀ S (mapT φ A (P b c)) (mapT φ M (Q a b))
  rw [mapT_sum]
  exact Finset.sum_congr rfl fun b _ => mapT_smulT φ (P b c) (Q a b)

lemma matMap_mapT_wedge (φ : R →ₐ[K₀] S) {M₁ M₂ : Type} [AddCommGroup M₁] [Module K₀ M₁]
    [AddCommGroup M₂] [Module K₀ M₂] (w : M₁ →ₗ[K₀] M₁ →ₗ[K₀] M₂) {m n p : ℕ}
    (Ω₁ : Matrix (Fin m) (Fin n) (R ⊗[K₀] M₁))
    (Ω₂ : Matrix (Fin n) (Fin p) (R ⊗[K₀] M₁)) :
    matMap (mapT φ M₂) (matWedge K₀ R w Ω₁ Ω₂) =
      matWedge K₀ S w (matMap (mapT φ M₁) Ω₁) (matMap (mapT φ M₁) Ω₂) := by
  ext a c
  change mapT φ M₂ (∑ b : Fin n, wedgeT K₀ R w (Ω₁ a b) (Ω₂ b c)) =
    ∑ b : Fin n, wedgeT K₀ S w (mapT φ M₁ (Ω₁ a b)) (mapT φ M₁ (Ω₂ b c))
  rw [mapT_sum]
  exact Finset.sum_congr rfl fun b _ => mapT_wedgeT φ w (Ω₁ a b) (Ω₂ b c)

lemma matMap_mapT_add (φ : R →ₐ[K₀] S) {M : Type} [AddCommMonoid M] [Module K₀ M] {m n : ℕ}
    (P Q : Matrix (Fin m) (Fin n) (R ⊗[K₀] M)) :
    matMap (mapT φ M) (P + Q) = matMap (mapT φ M) P + matMap (mapT φ M) Q := by
  ext a c
  exact map_add (mapT φ M) (P a c) (Q a c)

lemma matMap_mapT_zero (φ : R →ₐ[K₀] S) {M : Type} [AddCommMonoid M] [Module K₀ M] {m n : ℕ} :
    matMap (mapT φ M) (0 : Matrix (Fin m) (Fin n) (R ⊗[K₀] M)) = 0 := by
  ext a c
  exact map_zero (mapT φ M)

lemma matMap_mapT_injective (φ : R →ₐ[K₀] S) (hφ : Function.Injective φ) {m n : ℕ}
    (M : Type) [AddCommGroup M] [Module K₀ M] :
    Function.Injective (matMap (mapT φ M) :
      Matrix (Fin m) (Fin n) (R ⊗[K₀] M) → Matrix (Fin m) (Fin n) (S ⊗[K₀] M)) := by
  intro P Q h
  ext a b
  exact mapT_injective φ hφ M (congr_fun (congr_fun h a) b)

end TensorBaseChange

section ConnBaseChange

variable {K₀ R S T : Type} [Field K₀] [CommRing R] [Algebra K₀ R]
  [CommRing S] [Algebra K₀ S] [CommRing T] [Algebra K₀ T]

/-- Base change of `ConnData` along `φ : R →ₐ[K₀] S`. -/
noncomputable def bcConn {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S)
    (E : ConnData K₀ R X) : ConnData K₀ S X where
  dim := E.dim
  proj := fun i => matMap (mapT φ (X.A i)) (E.proj i)
  glue := fun i j => matMap (mapT φ (X.A₂ i j)) (E.glue i j)
  glueInv := fun i j => matMap (mapT φ (X.A₂ i j)) (E.glueInv i j)
  form := fun i => matMap (mapT φ (X.Om1 i)) (E.form i)

/-- Base change of `ConnHomData` along `φ : R →ₐ[K₀] S`. -/
noncomputable def bcHom {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S)
    {E F : ConnData K₀ R X} (η : ConnHomData K₀ R X E F) :
    ConnHomData K₀ S X (bcConn φ E) (bcConn φ F) where
  mat := fun i => matMap (mapT φ (X.A i)) (η.mat i)

lemma bcConn_id {X : DiffAtlas K₀} (E : ConnData K₀ S X) :
    bcConn (AlgHom.id K₀ S) E = E := by
  cases E
  simp [bcConn, matMap_id_mapT]

lemma bcConn_comp {X : DiffAtlas K₀} (ψ : S →ₐ[K₀] T) (φ : R →ₐ[K₀] S)
    (E : ConnData K₀ R X) :
    bcConn ψ (bcConn φ E) = bcConn (ψ.comp φ) E := by
  cases E
  simp [bcConn, matMap_comp_mapT]

lemma bcConn_pullback {X Y : DiffAtlas K₀} (φ : R →ₐ[K₀] S)
    (f : AtlasMorphism K₀ X Y) (E : ConnData K₀ R Y) :
    bcConn φ (pullbackConnData K₀ R f E) = pullbackConnData K₀ S f (bcConn φ E) := by
  simp [bcConn, pullbackConnData, matMap_mapT_lTensor]

lemma bcHom_injective {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S) (hφ : Function.Injective φ)
    {E F : ConnData K₀ R X} :
    Function.Injective (bcHom φ : ConnHomData K₀ R X E F →
      ConnHomData K₀ S X (bcConn φ E) (bcConn φ F)) := by
  intro η₁ η₂ h
  cases η₁ with | mk m₁ =>
  cases η₂ with | mk m₂ =>
  congr
  funext i
  exact matMap_mapT_injective φ hφ (X.A i) (congr_fun (congr_arg ConnHomData.mat h) i)

lemma bcHom_comp_apply {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S)
    {E F G : ConnData K₀ R X}
    (ψ : ConnHomData K₀ R X F G) (η : ConnHomData K₀ R X E F) :
    bcHom φ (compHomData K₀ R X ψ η) = compHomData K₀ S X (bcHom φ ψ) (bcHom φ η) := by
  cases ψ with | mk mψ =>
  cases η with | mk mη =>
  simp only [bcHom, compHomData]
  congr
  funext i
  exact matMap_mapT_mul φ (mψ i) (mη i)

lemma bcHom_idHomData {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S) (E : ConnData K₀ R X) :
    bcHom φ (idHomData K₀ R X E) = idHomData K₀ S X (bcConn φ E) := by
  rfl

lemma connHomData_eq_of_heq {X : DiffAtlas K₀} {E F : ConnData K₀ S X}
    {η₁ η₂ : ConnHomData K₀ S X E F} (hmat : ∀ i, HEq (η₁.mat i) (η₂.mat i)) :
    η₁ = η₂ := by
  cases η₁; cases η₂; congr; funext i; exact eq_of_heq (hmat i)

lemma isFlatConnHom_congr {X : DiffAtlas K₀}
    {E₁ E₂ F₁ F₂ : ConnData K₀ S X}
    (hE : E₁ = E₂) (hF : F₁ = F₂)
    {η₁ : ConnHomData K₀ S X E₁ F₁} {η₂ : ConnHomData K₀ S X E₂ F₂}
    (hmat : ∀ i, HEq (η₁.mat i) (η₂.mat i))
    (h : IsFlatConnHom K₀ S X E₁ F₁ η₁) :
    IsFlatConnHom K₀ S X E₂ F₂ η₂ := by
  subst hE; subst hF
  have hη : η₁ = η₂ := connHomData_eq_of_heq hmat
  rwa [← hη]

lemma isFlatConnIso_congr {X : DiffAtlas K₀}
    {E₁ E₂ F₁ F₂ : ConnData K₀ S X}
    (hE : E₁ = E₂) (hF : F₁ = F₂)
    {η₁ : ConnHomData K₀ S X E₁ F₁} {η₂ : ConnHomData K₀ S X E₂ F₂}
    (hmat : ∀ i, HEq (η₁.mat i) (η₂.mat i))
    (h : IsFlatConnIso K₀ S X E₁ F₁ η₁) :
    IsFlatConnIso K₀ S X E₂ F₂ η₂ := by
  subst hE; subst hF
  have hη : η₁ = η₂ := connHomData_eq_of_heq hmat
  rwa [← hη]

lemma isFlatConn_bc {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S) {E : ConnData K₀ R X}
    (hE : IsFlatConn K₀ R X E) :
    IsFlatConn K₀ S X (bcConn φ E) := by
  rcases hE with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h := congr_arg (matMap (mapT φ (X.A i))) (h1 i)
    simp only [matMap_mapT_mul] at h
    exact h
  · intro i j
    have h := congr_arg (matMap (mapT φ (X.A₂ i j))) (h2 i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor] at h
    exact h
  · intro i j
    have h := congr_arg (matMap (mapT φ (X.A₂ i j))) (h3 i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor] at h
    exact h
  · intro i j
    have h := congr_arg (matMap (mapT φ (X.A₂ i j))) (h4 i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor] at h
    exact h
  · intro i j
    have h := congr_arg (matMap (mapT φ (X.A₂ i j))) (h5 i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor] at h
    exact h
  · intro i j
    have h := congr_arg (matMap (mapT φ (X.A₂ i j))) (h6 i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor] at h
    exact h
  · intro i j
    have h := congr_arg (matMap (mapT φ (X.A₂ i j))) (h7 i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor] at h
    exact h
  · intro i
    have h := congr_arg (matMap (mapT φ (X.A₂ i i))) (h8 i)
    simp only [matMap_mapT_lTensor] at h
    exact h
  · intro i j l
    have h := congr_arg (matMap (mapT φ (X.A₃ i j l))) (h9 i j l)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor] at h
    exact h
  · intro i
    have h := congr_arg (matMap (mapT φ (X.Om1 i))) (h10 i)
    simp only [matMap_mapT_smulL] at h
    exact h
  · intro i
    have h := congr_arg (matMap (mapT φ (X.Om1 i))) (h11 i)
    simp only [matMap_mapT_smulR] at h
    exact h
  · intro i j
    have h := congr_arg (matMap (mapT φ (X.Om12 i j))) (h12 i j)
    simp only [matMap_mapT_add, matMap_mapT_smulL, matMap_mapT_smulR, matMap_mapT_lTensor] at h
    exact h
  · intro i
    have h := congr_arg (matMap (mapT φ (X.Om2 i))) (h13 i)
    simp only [matMap_mapT_add, matMap_mapT_zero, matMap_mapT_smulL, matMap_mapT_smulR,
      matMap_mapT_wedge, matMap_mapT_lTensor] at h
    exact h

lemma isFlatConn_of_bc_injective {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S)
    (hφ : Function.Injective φ) {E : ConnData K₀ R X}
    (hE : IsFlatConn K₀ S X (bcConn φ E)) :
    IsFlatConn K₀ R X E := by
  rcases hE with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply matMap_mapT_injective φ hφ (X.A i)
    simp only [matMap_mapT_mul]
    exact h1 i
  · intro i j
    apply matMap_mapT_injective φ hφ (X.A₂ i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor]
    exact h2 i j
  · intro i j
    apply matMap_mapT_injective φ hφ (X.A₂ i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor]
    exact h3 i j
  · intro i j
    apply matMap_mapT_injective φ hφ (X.A₂ i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor]
    exact h4 i j
  · intro i j
    apply matMap_mapT_injective φ hφ (X.A₂ i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor]
    exact h5 i j
  · intro i j
    apply matMap_mapT_injective φ hφ (X.A₂ i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor]
    exact h6 i j
  · intro i j
    apply matMap_mapT_injective φ hφ (X.A₂ i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor]
    exact h7 i j
  · intro i
    apply matMap_mapT_injective φ hφ (X.A₂ i i)
    simp only [matMap_mapT_lTensor]
    exact h8 i
  · intro i j l
    apply matMap_mapT_injective φ hφ (X.A₃ i j l)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor]
    exact h9 i j l
  · intro i
    apply matMap_mapT_injective φ hφ (X.Om1 i)
    simp only [matMap_mapT_smulL]
    exact h10 i
  · intro i
    apply matMap_mapT_injective φ hφ (X.Om1 i)
    simp only [matMap_mapT_smulR]
    exact h11 i
  · intro i j
    apply matMap_mapT_injective φ hφ (X.Om12 i j)
    simp only [matMap_mapT_add, matMap_mapT_smulL, matMap_mapT_smulR, matMap_mapT_lTensor]
    exact h12 i j
  · intro i
    apply matMap_mapT_injective φ hφ (X.Om2 i)
    simp only [matMap_mapT_add, matMap_mapT_zero, matMap_mapT_smulL, matMap_mapT_smulR,
      matMap_mapT_wedge, matMap_mapT_lTensor]
    exact h13 i

lemma isFlatConnHom_bc {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S)
    {E F : ConnData K₀ R X} {η : ConnHomData K₀ R X E F}
    (hη : IsFlatConnHom K₀ R X E F η) :
    IsFlatConnHom K₀ S X (bcConn φ E) (bcConn φ F) (bcHom φ η) := by
  rcases hη with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have h := congr_arg (matMap (mapT φ (X.A i))) (h1 i)
    simp only [matMap_mapT_mul] at h
    exact h
  · intro i
    have h := congr_arg (matMap (mapT φ (X.A i))) (h2 i)
    simp only [matMap_mapT_mul] at h
    exact h
  · intro i j
    have h := congr_arg (matMap (mapT φ (X.A₂ i j))) (h3 i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor] at h
    exact h
  · intro i
    have h := congr_arg (matMap (mapT φ (X.Om1 i))) (h4 i)
    simp only [matMap_mapT_add, matMap_mapT_smulL, matMap_mapT_smulR, matMap_mapT_lTensor] at h
    exact h

lemma isFlatConnHom_of_bc_injective {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S)
    (hφ : Function.Injective φ)
    {E F : ConnData K₀ R X} {η : ConnHomData K₀ R X E F}
    (hη : IsFlatConnHom K₀ S X (bcConn φ E) (bcConn φ F) (bcHom φ η)) :
    IsFlatConnHom K₀ R X E F η := by
  rcases hη with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    apply matMap_mapT_injective φ hφ (X.A i)
    simp only [matMap_mapT_mul]
    exact h1 i
  · intro i
    apply matMap_mapT_injective φ hφ (X.A i)
    simp only [matMap_mapT_mul]
    exact h2 i
  · intro i j
    apply matMap_mapT_injective φ hφ (X.A₂ i j)
    simp only [matMap_mapT_mul, matMap_mapT_lTensor]
    exact h3 i j
  · intro i
    apply matMap_mapT_injective φ hφ (X.Om1 i)
    simp only [matMap_mapT_add, matMap_mapT_smulL, matMap_mapT_smulR, matMap_mapT_lTensor]
    exact h4 i

lemma isFlatConnIso_bc {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S)
    {E F : ConnData K₀ R X} {η : ConnHomData K₀ R X E F}
    (hη : IsFlatConnIso K₀ R X E F η) :
    IsFlatConnIso K₀ S X (bcConn φ E) (bcConn φ F) (bcHom φ η) := by
  rcases hη with ⟨h1, ψ, hψ, hL, hR⟩
  refine ⟨isFlatConnHom_bc φ h1, bcHom φ ψ, isFlatConnHom_bc φ hψ, ?_, ?_⟩
  · rw [← bcHom_comp_apply, hL, bcHom_idHomData]
  · rw [← bcHom_comp_apply, hR, bcHom_idHomData]

lemma isFlatConnIso_of_bc_injective {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S)
    (hφ : Function.Injective φ)
    {E F : ConnData K₀ R X}
    {η : ConnHomData K₀ R X E F} {ψ : ConnHomData K₀ R X F E}
    (hη : IsFlatConnHom K₀ S X (bcConn φ E) (bcConn φ F) (bcHom φ η))
    (hψ : IsFlatConnHom K₀ S X (bcConn φ F) (bcConn φ E) (bcHom φ ψ))
    (hL : compHomData K₀ S X (bcHom φ ψ) (bcHom φ η) = idHomData K₀ S X (bcConn φ E))
    (hR : compHomData K₀ S X (bcHom φ η) (bcHom φ ψ) = idHomData K₀ S X (bcConn φ F)) :
    IsFlatConnIso K₀ R X E F η := by
  refine ⟨isFlatConnHom_of_bc_injective φ hφ hη, ψ, isFlatConnHom_of_bc_injective φ hφ hψ, ?_, ?_⟩
  · apply bcHom_injective φ hφ
    rw [bcHom_comp_apply, bcHom_idHomData, hL]
  · apply bcHom_injective φ hφ
    rw [bcHom_comp_apply, bcHom_idHomData, hR]

lemma isFlatConnIso_of_bc_eq {X : DiffAtlas K₀} (φ : R →ₐ[K₀] S)
    (hφ : Function.Injective φ)
    {E_R F_R : ConnData K₀ R X} {E_S F_S : ConnData K₀ S X}
    (hE : bcConn φ E_R = E_S) (hF : bcConn φ F_R = F_S)
    {α_R : ConnHomData K₀ R X E_R F_R} {β_R : ConnHomData K₀ R X F_R E_R}
    {α_S : ConnHomData K₀ S X E_S F_S} {β_S : ConnHomData K₀ S X F_S E_S}
    (hαm : ∀ i, HEq ((bcHom φ α_R).mat i) (α_S.mat i))
    (hβm : ∀ i, HEq ((bcHom φ β_R).mat i) (β_S.mat i))
    (hα : IsFlatConnHom K₀ S X E_S F_S α_S)
    (hβ : IsFlatConnHom K₀ S X F_S E_S β_S)
    (hβα : compHomData K₀ S X β_S α_S = idHomData K₀ S X E_S)
    (hαβ : compHomData K₀ S X α_S β_S = idHomData K₀ S X F_S) :
    IsFlatConnIso K₀ R X E_R F_R α_R := by
  subst hE; subst hF
  have hαeq : bcHom φ α_R = α_S := connHomData_eq_of_heq hαm
  have hβeq : bcHom φ β_R = β_S := connHomData_eq_of_heq hβm
  rw [← hαeq] at hα hβα hαβ
  rw [← hβeq] at hβ hβα hαβ
  exact isFlatConnIso_of_bc_injective φ hφ hα hβ hβα hαβ

lemma hasRegSingularities_bc {X : CompactifiedVariety K₀} (φ : R →ₐ[K₀] S)
    {E : ConnData K₀ R X.openAtlas}
    (hE : HasRegSingularities K₀ R X E) :
    HasRegSingularities K₀ S X (bcConn φ E) := by
  rcases hE with ⟨Ebar, hEbar, α, hα⟩
  refine ⟨bcConn φ Ebar, isFlatConn_bc φ hEbar, ⟨(bcHom φ α).mat⟩, ?_⟩
  exact isFlatConnIso_congr (bcConn_pullback φ X.openEmb Ebar) rfl
    (fun _ => HEq.rfl) (isFlatConnIso_bc φ hα)

lemma isRegFlatConn_bc {X : CompactifiedVariety K₀} (φ : R →ₐ[K₀] S)
    {E : ConnData K₀ R X.openAtlas}
    (hE : IsRegFlatConn K₀ R X E) :
    IsRegFlatConn K₀ S X (bcConn φ E) :=
  ⟨isFlatConn_bc φ hE.1, hasRegSingularities_bc φ hE.2⟩

end ConnBaseChange

section SpreadingOut

variable {K₀ k L : Type} [Field K₀] [Field k] [Algebra K₀ k]
  [Field L] [Algebra K₀ L] [Algebra k L] [IsScalarTower K₀ k L]

/-- The inclusion `R →ₐ[K₀] L` of a `k`-subalgebra `R ⊆ L`. -/
def subalgIncl (R : Subalgebra k L) : R →ₐ[K₀] L :=
  R.val.restrictScalars K₀

/-- The structure map `k →ₐ[K₀] R` into a `k`-subalgebra `R ⊆ L`. -/
def subalgBase (R : Subalgebra k L) : k →ₐ[K₀] R :=
  (Algebra.ofId k R).restrictScalars K₀

lemma subalgIncl_injective (R : Subalgebra k L) :
    Function.Injective (subalgIncl (K₀ := K₀) R) :=
  Subtype.val_injective

lemma subalgIncl_comp_base (R : Subalgebra k L) :
    (subalgIncl (K₀ := K₀) R).comp (subalgBase (K₀ := K₀) R) =
      (Algebra.ofId k L).restrictScalars K₀ := by
  ext x
  rfl

/-- Every element of `L ⊗[K₀] M` lies in the image of `R ⊗[K₀] M` for any `k`-subalgebra
`R ⊆ L` containing a finite set of coefficients `T : Finset L`. -/
lemma exists_finset_lift {M : Type} [AddCommGroup M] [Module K₀ M] (x : L ⊗[K₀] M) :
    ∃ T : Finset L, ∀ (R : Subalgebra k L), (T : Set L) ⊆ R →
      ∃ y : R ⊗[K₀] M, mapT (subalgIncl (K₀ := K₀) R) M y = x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · exact ⟨∅, fun R _ => ⟨0, by simp⟩⟩
  · intro c m
    refine ⟨{c}, fun R hR => ?_⟩
    have hc : c ∈ R := hR (by simp)
    exact ⟨(⟨c, hc⟩ : R) ⊗ₜ[K₀] m, rfl⟩
  · intro x₁ x₂ ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
    classical
    refine ⟨T₁ ∪ T₂, fun R hR => ?_⟩
    obtain ⟨y₁, hy₁⟩ := h₁ R (fun z hz => hR (by simp [hz]))
    obtain ⟨y₂, hy₂⟩ := h₂ R (fun z hz => hR (by simp [hz]))
    exact ⟨y₁ + y₂, by simp [hy₁, hy₂]⟩

/-- Every matrix over `L ⊗[K₀] M` lifts to `R ⊗[K₀] M` once `R` contains a finite set `T`. -/
lemma exists_finset_lift_matrix {α β : Type} [Fintype α] [Fintype β]
    {M : Type} [AddCommGroup M] [Module K₀ M]
    (P : Matrix α β (L ⊗[K₀] M)) :
    ∃ T : Finset L, ∀ (R : Subalgebra k L), (T : Set L) ⊆ R →
      ∃ Q : Matrix α β (R ⊗[K₀] M),
        matMap (mapT (subalgIncl (K₀ := K₀) R) M) Q = P := by
  classical
  have h : ∀ a b, ∃ T : Finset L, ∀ (R : Subalgebra k L), (T : Set L) ⊆ R →
      ∃ y : R ⊗[K₀] M, mapT (subalgIncl (K₀ := K₀) R) M y = P a b :=
    fun a b => exists_finset_lift (P a b)
  choose Tf hTf using h
  refine ⟨Finset.univ.biUnion fun a => Finset.univ.biUnion fun b => Tf a b, fun R hR => ?_⟩
  have hmem : ∀ a b, ∃ y : R ⊗[K₀] M, mapT (subalgIncl (K₀ := K₀) R) M y = P a b := by
    intro a b
    refine hTf a b R fun z hz => hR ?_
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hz⟩⟩)
  choose Q hQ using hmem
  exact ⟨Q, by ext a b; exact hQ a b⟩

/-- Every `ConnData` over `L` lifts to `R` with definitionally equal `dim` once `R` contains a
finite set `T : Finset L`. -/
lemma exists_finset_lift_connData {X : DiffAtlas K₀} (E : ConnData K₀ L X) :
    ∃ T : Finset L, ∀ (R : Subalgebra k L), (T : Set L) ⊆ R →
      ∃ (p : ∀ i, Matrix (Fin (E.dim i)) (Fin (E.dim i)) (R ⊗[K₀] X.A i))
        (g : ∀ i j, Matrix (Fin (E.dim i)) (Fin (E.dim j)) (R ⊗[K₀] X.A₂ i j))
        (gi : ∀ i j, Matrix (Fin (E.dim j)) (Fin (E.dim i)) (R ⊗[K₀] X.A₂ i j))
        (f : ∀ i, Matrix (Fin (E.dim i)) (Fin (E.dim i)) (R ⊗[K₀] X.Om1 i)),
        bcConn (subalgIncl (K₀ := K₀) R) ⟨E.dim, p, g, gi, f⟩ = E := by
  classical
  have hp := fun i => exists_finset_lift_matrix (K₀ := K₀) (k := k) (E.proj i)
  have hg := fun i j => exists_finset_lift_matrix (K₀ := K₀) (k := k) (E.glue i j)
  have hgi := fun i j => exists_finset_lift_matrix (K₀ := K₀) (k := k) (E.glueInv i j)
  have hf := fun i => exists_finset_lift_matrix (K₀ := K₀) (k := k) (E.form i)
  choose Tp hTp using hp
  choose Tg hTg using hg
  choose Tgi hTgi using hgi
  choose Tf hTf using hf
  let T : Finset L :=
    (Finset.univ.biUnion Tp) ∪
    (Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => Tg i j) ∪
    (Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => Tgi i j) ∪
    (Finset.univ.biUnion Tf)
  refine ⟨T, fun R hR => ?_⟩
  have h1 : ∀ i, ∃ Q, matMap (mapT (subalgIncl (K₀ := K₀) R) (X.A i)) Q = E.proj i := by
    intro i
    refine hTp i R fun z hz => hR ?_
    simp only [T, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl ⟨i, hz⟩))
  have h2 : ∀ i j, ∃ Q, matMap (mapT (subalgIncl (K₀ := K₀) R) (X.A₂ i j)) Q = E.glue i j := by
    intro i j
    refine hTg i j R fun z hz => hR ?_
    simp only [T, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨i, j, hz⟩))
  have h3 : ∀ i j, ∃ Q,
      matMap (mapT (subalgIncl (K₀ := K₀) R) (X.A₂ i j)) Q = E.glueInv i j := by
    intro i j
    refine hTgi i j R fun z hz => hR ?_
    simp only [T, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨i, j, hz⟩)
  have h4 : ∀ i, ∃ Q, matMap (mapT (subalgIncl (K₀ := K₀) R) (X.Om1 i)) Q = E.form i := by
    intro i
    refine hTf i R fun z hz => hR ?_
    simp only [T, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, hz⟩
  choose Qp hQp using h1
  choose Qg hQg using h2
  choose Qgi hQgi using h3
  choose Qf hQf using h4
  refine ⟨Qp, Qg, Qgi, Qf, ?_⟩
  cases E
  simp only [bcConn]
  congr
  · funext i; exact hQp i
  · funext i j; exact hQg i j
  · funext i j; exact hQgi i j
  · funext i; exact hQf i

/-- Every family of matrices underlying a `ConnHomData` over `L` lifts to `R` once `R` contains
a finite set `T : Finset L`. -/
lemma exists_finset_lift_homMats {X : DiffAtlas K₀} {dE dF : X.ι → ℕ}
    (mats : ∀ i, Matrix (Fin (dF i)) (Fin (dE i)) (L ⊗[K₀] X.A i)) :
    ∃ T : Finset L, ∀ (R : Subalgebra k L), (T : Set L) ⊆ R →
      ∃ mats_R : ∀ i, Matrix (Fin (dF i)) (Fin (dE i)) (R ⊗[K₀] X.A i),
        ∀ i, matMap (mapT (subalgIncl (K₀ := K₀) R) (X.A i)) (mats_R i) = mats i := by
  classical
  have hm := fun i => exists_finset_lift_matrix (K₀ := K₀) (k := k) (mats i)
  choose Tm hTm using hm
  refine ⟨Finset.univ.biUnion Tm, fun R hR => ?_⟩
  have h1 : ∀ i, ∃ Q, matMap (mapT (subalgIncl (K₀ := K₀) R) (X.A i)) Q = mats i := by
    intro i
    refine hTm i R fun z hz => hR ?_
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)
  choose Q hQ using h1
  exact ⟨Q, hQ⟩

/-- Zariski's Lemma / Nullstellensatz retraction: for any algebraically closed field `k`, any field
extension `L / k`, and any finite set `T : Finset L`, the finitely generated `k`-subalgebra
`R = Algebra.adjoin k (T : Set L)` has a `k`-algebra homomorphism `σ : R →ₐ[k] k`. -/
lemma exists_retraction [IsAlgClosed k] (T : Finset L) :
    Nonempty ((Algebra.adjoin k (T : Set L)) →ₐ[k] k) := by
  let R := Algebra.adjoin k (T : Set L)
  have hnt : Nontrivial R :=
    ⟨⟨0, 1, fun h => zero_ne_one (congr_arg Subtype.val h)⟩⟩
  obtain ⟨I, hI⟩ := @Ideal.exists_maximal R _ hnt
  have : I.IsMaximal := hI
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  let π : MvPolynomial T k →ₐ[k] R :=
    MvPolynomial.aeval (fun t : T => (⟨t.val, Algebra.subset_adjoin t.prop⟩ : R))
  have hπ : Function.Surjective π := by
    intro ⟨x, hx⟩
    have hx' : x ∈ (MvPolynomial.aeval (R := k) (fun t : T => t.val)).range := by
      refine Algebra.adjoin_le ?_ hx
      intro t ht
      exact ⟨MvPolynomial.X ⟨t, ht⟩, by simp⟩
    obtain ⟨p, hp⟩ := hx'
    refine ⟨p, Subtype.ext ?_⟩
    have heq : R.val.comp π = MvPolynomial.aeval (R := k) (fun t : T => t.val) := by
      ext t
      simp [π]
    have hval := congr_arg (fun f : MvPolynomial T k →ₐ[k] L => f p) heq
    simpa [AlgHom.comp_apply] using hval.trans hp
  let q : MvPolynomial T k →ₐ[k] (R ⧸ I) := (Ideal.Quotient.mkₐ k I).comp π
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective.comp hπ
  have hInt : Algebra.IsIntegral k (R ⧸ I) := by
    rw [← algebraMap_isIntegral_iff]
    have hcomp : q.toRingHom.comp MvPolynomial.C = algebraMap k (R ⧸ I) := by
      ext c
      simp [q]
    rw [← hcomp]
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing q.toRingHom hq
  have hτ : Nonempty ((R ⧸ I) →ₐ[k] k) :=
    IntermediateField.nonempty_algHom_of_adjoin_splits
      (fun x _ => ⟨hInt.isIntegral x, IsAlgClosed.splits _⟩)
      (IntermediateField.adjoin_univ k (R ⧸ I))
  obtain ⟨τ⟩ := hτ
  exact ⟨τ.comp (Ideal.Quotient.mkₐ k I)⟩

lemma retraction_comp_base (R : Subalgebra k L) (σ : R →ₐ[k] k) :
    (σ.restrictScalars K₀).comp (subalgBase (K₀ := K₀) R) = AlgHom.id K₀ k := by
  ext x
  exact σ.commutes x

end SpreadingOut

section DescentTheorem

variable {K₀ k L : Type} [Field K₀] [Field k] [Algebra K₀ k]
  [Field L] [Algebra K₀ L] [Algebra k L] [IsScalarTower K₀ k L]

private def kToL : k →ₐ[K₀] L := (Algebra.ofId k L).restrictScalars K₀

private lemma kToL_injective : Function.Injective (kToL (K₀ := K₀) (k := k) (L := L)) :=
  RingHom.injective (algebraMap k L)

/-- General algebraic descent theorem: if `f_L*` is an equivalence on regular-singular flat
connections over `L`, then `f_k*` is an equivalence over the algebraically closed subfield `k`. -/
theorem descent_isPullbackEquiv [IsAlgClosed k]
    (V W : CompactifiedVariety K₀)
    (f : AtlasMorphism K₀ V.openAtlas W.openAtlas)
    (hL : IsPullbackEquiv K₀ L V W f) :
    IsPullbackEquiv K₀ k V W f := by
  rcases hL with ⟨hL_pres, hL_faith, hL_full, hL_ess⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Part 1: Preservation of regular singularities
  · intro E hE
    let ι := kToL (K₀ := K₀) (k := k) (L := L)
    have hE_L : IsRegFlatConn K₀ L W (bcConn ι E) := isRegFlatConn_bc ι hE
    have hpb_L : IsRegFlatConn K₀ L V (pullbackConnData K₀ L f (bcConn ι E)) := hL_pres _ hE_L
    have hpb_eq : bcConn ι (pullbackConnData K₀ k f E) = pullbackConnData K₀ L f (bcConn ι E) :=
      bcConn_pullback ι f E
    have hFlat_k : IsFlatConn K₀ k V.openAtlas (pullbackConnData K₀ k f E) := by
      apply isFlatConn_of_bc_injective ι kToL_injective
      rw [hpb_eq]
      exact hpb_L.1
    refine ⟨hFlat_k, ?_⟩
    rcases hpb_L.2 with ⟨Fbar_L, hFbar_L, α_L, hα_L, β_L, hβ_L, hβα_L, hαβ_L⟩
    classical
    obtain ⟨T1, hT1⟩ := exists_finset_lift_connData (K₀ := K₀) (k := k) Fbar_L
    obtain ⟨T2, hT2⟩ := exists_finset_lift_homMats (K₀ := K₀) (k := k) α_L.mat
    obtain ⟨T3, hT3⟩ := exists_finset_lift_homMats (K₀ := K₀) (k := k) β_L.mat
    let T : Finset L := T1 ∪ T2 ∪ T3
    let R : Subalgebra k L := Algebra.adjoin k (T : Set L)
    have hsub1 : (T1 : Set L) ⊆ R := fun z hz => Algebra.subset_adjoin (by simp [T, hz])
    have hsub2 : (T2 : Set L) ⊆ R := fun z hz => Algebra.subset_adjoin (by simp [T, hz])
    have hsub3 : (T3 : Set L) ⊆ R := fun z hz => Algebra.subset_adjoin (by simp [T, hz])
    obtain ⟨pF, gF, giF, fF, hFbar_eq⟩ := hT1 R hsub1
    obtain ⟨α_Rmats, hα_Rmats⟩ := hT2 R hsub2
    obtain ⟨β_Rmats, hβ_Rmats⟩ := hT3 R hsub3
    let Fbar_R : ConnData K₀ R V.compAtlas := ⟨Fbar_L.dim, pF, gF, giF, fF⟩
    let incl : R →ₐ[K₀] L := subalgIncl (K₀ := K₀) R
    let base : k →ₐ[K₀] R := subalgBase (K₀ := K₀) R
    have hincl : Function.Injective incl := subalgIncl_injective R
    have hFbar_R_flat : IsFlatConn K₀ R V.compAtlas Fbar_R := by
      apply isFlatConn_of_bc_injective incl hincl
      rw [hFbar_eq]
      exact hFbar_L
    let pbE_R : ConnData K₀ R V.openAtlas := bcConn base (pullbackConnData K₀ k f E)
    let pbFbar_R : ConnData K₀ R V.openAtlas := pullbackConnData K₀ R V.openEmb Fbar_R
    have hpbE_L : bcConn incl pbE_R = pullbackConnData K₀ L f (bcConn ι E) := by
      rw [bcConn_comp, subalgIncl_comp_base]
      exact hpb_eq
    have hpbFbar_L : bcConn incl pbFbar_R = pullbackConnData K₀ L V.openEmb Fbar_L := by
      rw [bcConn_pullback, hFbar_eq]
    let α_R : ConnHomData K₀ R V.openAtlas pbFbar_R pbE_R := ⟨α_Rmats⟩
    let β_R : ConnHomData K₀ R V.openAtlas pbE_R pbFbar_R := ⟨β_Rmats⟩
    have hα_R_iso : IsFlatConnIso K₀ R V.openAtlas pbFbar_R pbE_R α_R :=
      isFlatConnIso_of_bc_eq incl hincl hpbFbar_L hpbE_L
        (fun i => heq_of_eq (hα_Rmats i)) (fun i => heq_of_eq (hβ_Rmats i))
        hα_L hβ_L hβα_L hαβ_L
    obtain ⟨σ⟩ := exists_retraction (k := k) (L := L) T
    let σ₀ : R →ₐ[K₀] k := σ.restrictScalars K₀
    have hσb : σ₀.comp base = AlgHom.id K₀ k := retraction_comp_base R σ
    have hEq_pbE : bcConn σ₀ pbE_R = pullbackConnData K₀ k f E := by
      simp [pbE_R, bcConn_comp, hσb, bcConn_id]
    have hEq_pbF : bcConn σ₀ pbFbar_R = pullbackConnData K₀ k V.openEmb (bcConn σ₀ Fbar_R) :=
      bcConn_pullback σ₀ V.openEmb Fbar_R
    refine ⟨bcConn σ₀ Fbar_R, isFlatConn_bc σ₀ hFbar_R_flat, ⟨(bcHom σ₀ α_R).mat⟩, ?_⟩
    exact isFlatConnIso_congr hEq_pbF hEq_pbE (fun _ => HEq.rfl) (isFlatConnIso_bc σ₀ hα_R_iso)
  -- Part 2: Faithfulness
  · intro E₁ E₂ hE₁ hE₂ φ₁ φ₂ hφ₁ hφ₂ hpb
    let ι := kToL (K₀ := K₀) (k := k) (L := L)
    have hι : Function.Injective ι := kToL_injective
    have hE₁L := isRegFlatConn_bc ι hE₁
    have hE₂L := isRegFlatConn_bc ι hE₂
    have hφ₁L := isFlatConnHom_bc ι hφ₁
    have hφ₂L := isFlatConnHom_bc ι hφ₂
    have hpbL : pullbackHomData K₀ L f (bcHom ι φ₁) = pullbackHomData K₀ L f (bcHom ι φ₂) := by
      cases φ₁ with | mk m₁ =>
      cases φ₂ with | mk m₂ =>
      have hm : ∀ i, matMap (LinearMap.lTensor k (f.ringMap i).toLinearMap) (m₁ (f.idx i)) =
          matMap (LinearMap.lTensor k (f.ringMap i).toLinearMap) (m₂ (f.idx i)) :=
        fun i => congr_fun (congr_arg ConnHomData.mat hpb) i
      simp only [pullbackHomData, bcHom]
      congr
      funext i
      ext a c
      change LinearMap.lTensor L (f.ringMap i).toLinearMap
          (mapT ι (W.openAtlas.A (f.idx i)) (m₁ (f.idx i) a c)) =
        LinearMap.lTensor L (f.ringMap i).toLinearMap
          (mapT ι (W.openAtlas.A (f.idx i)) (m₂ (f.idx i) a c))
      rw [← mapT_lTensor, ← mapT_lTensor]
      exact congr_arg (mapT ι (V.openAtlas.A i)) (congr_fun (congr_fun (hm i) a) c)
    exact bcHom_injective ι hι (hL_faith _ _ hE₁L hE₂L _ _ hφ₁L hφ₂L hpbL)
  -- Part 3: Fullness
  · intro E₁ E₂ hE₁ hE₂ ψ hψ
    let ι := kToL (K₀ := K₀) (k := k) (L := L)
    have hE₁L := isRegFlatConn_bc ι hE₁
    have hE₂L := isRegFlatConn_bc ι hE₂
    let ψ_L : ConnHomData K₀ L V.openAtlas
        (pullbackConnData K₀ L f (bcConn ι E₁)) (pullbackConnData K₀ L f (bcConn ι E₂)) :=
      ⟨(bcHom ι ψ).mat⟩
    have hψL : IsFlatConnHom K₀ L V.openAtlas
        (pullbackConnData K₀ L f (bcConn ι E₁)) (pullbackConnData K₀ L f (bcConn ι E₂)) ψ_L :=
      isFlatConnHom_congr (bcConn_pullback ι f E₁) (bcConn_pullback ι f E₂)
        (fun _ => HEq.rfl) (isFlatConnHom_bc ι hψ)
    obtain ⟨φ_L, hφ_L, hpbφ_L⟩ := hL_full _ _ hE₁L hE₂L ψ_L hψL
    obtain ⟨T, hT⟩ := exists_finset_lift_homMats (K₀ := K₀) (k := k) φ_L.mat
    let R : Subalgebra k L := Algebra.adjoin k (T : Set L)
    obtain ⟨φ_Rmats, hφ_Rmats⟩ := hT R Algebra.subset_adjoin
    let incl : R →ₐ[K₀] L := subalgIncl (K₀ := K₀) R
    let base : k →ₐ[K₀] R := subalgBase (K₀ := K₀) R
    have hincl : Function.Injective incl := subalgIncl_injective R
    let φ_R : ConnHomData K₀ R W.openAtlas (bcConn base E₁) (bcConn base E₂) := ⟨φ_Rmats⟩
    have hbc1 : bcConn incl (bcConn base E₁) = bcConn ι E₁ := by
      rw [bcConn_comp, subalgIncl_comp_base]; rfl
    have hbc2 : bcConn incl (bcConn base E₂) = bcConn ι E₂ := by
      rw [bcConn_comp, subalgIncl_comp_base]; rfl
    have hφ_R_hom : IsFlatConnHom K₀ R W.openAtlas (bcConn base E₁) (bcConn base E₂) φ_R := by
      apply isFlatConnHom_of_bc_injective incl hincl
      exact isFlatConnHom_congr hbc1.symm hbc2.symm
        (fun i => heq_of_eq (hφ_Rmats i).symm) hφ_L
    have hpb_R : ∀ i a c,
        LinearMap.lTensor R (f.ringMap i).toLinearMap (φ_R.mat (f.idx i) a c) =
          mapT base (V.openAtlas.A i) (ψ.mat i a c) := by
      intro i a c
      apply mapT_injective incl hincl (V.openAtlas.A i)
      rw [mapT_lTensor, mapT_comp, subalgIncl_comp_base]
      have h1 : mapT incl (W.openAtlas.A (f.idx i)) (φ_R.mat (f.idx i) a c) =
          φ_L.mat (f.idx i) a c :=
        congr_fun (congr_fun (hφ_Rmats (f.idx i)) a) c
      rw [h1]
      exact congr_fun (congr_fun (congr_fun (congr_arg ConnHomData.mat hpbφ_L) i) a) c
    obtain ⟨σ⟩ := exists_retraction (k := k) (L := L) T
    let σ₀ : R →ₐ[K₀] k := σ.restrictScalars K₀
    have hσb : σ₀.comp base = AlgHom.id K₀ k := retraction_comp_base R σ
    let φ₀ : ConnHomData K₀ k W.openAtlas E₁ E₂ := ⟨(bcHom σ₀ φ_R).mat⟩
    have hφ₀_hom : IsFlatConnHom K₀ k W.openAtlas E₁ E₂ φ₀ := by
      have h1 : bcConn σ₀ (bcConn base E₁) = E₁ := by rw [bcConn_comp, hσb, bcConn_id]
      have h2 : bcConn σ₀ (bcConn base E₂) = E₂ := by rw [bcConn_comp, hσb, bcConn_id]
      exact isFlatConnHom_congr h1 h2 (fun _ => HEq.rfl) (isFlatConnHom_bc σ₀ hφ_R_hom)
    refine ⟨φ₀, hφ₀_hom, ?_⟩
    cases ψ with | mk mψ =>
    simp only [pullbackHomData, φ₀, bcHom]
    congr
    funext i
    ext a c
    change LinearMap.lTensor k (f.ringMap i).toLinearMap
        (mapT σ₀ (W.openAtlas.A (f.idx i)) (φ_R.mat (f.idx i) a c)) = mψ i a c
    rw [← mapT_lTensor, hpb_R i a c, mapT_comp, hσb, mapT_id]
  -- Part 4: Essential surjectivity
  · intro F hF
    let ι := kToL (K₀ := K₀) (k := k) (L := L)
    have hF_L := isRegFlatConn_bc ι hF
    obtain ⟨E_L, ⟨hE_L_flat, Ebar_L, hEbar_L_flat, γ_L, hγ_L, δ_L, hδ_L, hδγ_L, hγδ_L⟩,
      α_L, hα_L, β_L, hβ_L, hβα_L, hαβ_L⟩ := hL_ess _ hF_L
    classical
    obtain ⟨T1, hT1⟩ := exists_finset_lift_connData (K₀ := K₀) (k := k) E_L
    obtain ⟨T2, hT2⟩ := exists_finset_lift_connData (K₀ := K₀) (k := k) Ebar_L
    obtain ⟨T3, hT3⟩ := exists_finset_lift_homMats (K₀ := K₀) (k := k) γ_L.mat
    obtain ⟨T4, hT4⟩ := exists_finset_lift_homMats (K₀ := K₀) (k := k) δ_L.mat
    obtain ⟨T5, hT5⟩ := exists_finset_lift_homMats (K₀ := K₀) (k := k) α_L.mat
    obtain ⟨T6, hT6⟩ := exists_finset_lift_homMats (K₀ := K₀) (k := k) β_L.mat
    let T : Finset L := T1 ∪ T2 ∪ T3 ∪ T4 ∪ T5 ∪ T6
    let R : Subalgebra k L := Algebra.adjoin k (T : Set L)
    have hs1 : (T1 : Set L) ⊆ R := fun z hz => Algebra.subset_adjoin (by simp [T, hz])
    have hs2 : (T2 : Set L) ⊆ R := fun z hz => Algebra.subset_adjoin (by simp [T, hz])
    have hs3 : (T3 : Set L) ⊆ R := fun z hz => Algebra.subset_adjoin (by simp [T, hz])
    have hs4 : (T4 : Set L) ⊆ R := fun z hz => Algebra.subset_adjoin (by simp [T, hz])
    have hs5 : (T5 : Set L) ⊆ R := fun z hz => Algebra.subset_adjoin (by simp [T, hz])
    have hs6 : (T6 : Set L) ⊆ R := fun z hz => Algebra.subset_adjoin (by simp [T, hz])
    obtain ⟨pE, gE, giE, fE, hE_eq⟩ := hT1 R hs1
    obtain ⟨pEb, gEb, giEb, fEb, hEbar_eq⟩ := hT2 R hs2
    obtain ⟨γ_Rmats, hγ_Rmats⟩ := hT3 R hs3
    obtain ⟨δ_Rmats, hδ_Rmats⟩ := hT4 R hs4
    obtain ⟨α_Rmats, hα_Rmats⟩ := hT5 R hs5
    obtain ⟨β_Rmats, hβ_Rmats⟩ := hT6 R hs6
    let E_R : ConnData K₀ R W.openAtlas := ⟨E_L.dim, pE, gE, giE, fE⟩
    let Ebar_R : ConnData K₀ R W.compAtlas := ⟨Ebar_L.dim, pEb, gEb, giEb, fEb⟩
    let incl : R →ₐ[K₀] L := subalgIncl (K₀ := K₀) R
    let base : k →ₐ[K₀] R := subalgBase (K₀ := K₀) R
    have hincl : Function.Injective incl := subalgIncl_injective R
    have hE_R_flat : IsFlatConn K₀ R W.openAtlas E_R := by
      apply isFlatConn_of_bc_injective incl hincl
      rw [hE_eq]; exact hE_L_flat
    have hEbar_R_flat : IsFlatConn K₀ R W.compAtlas Ebar_R := by
      apply isFlatConn_of_bc_injective incl hincl
      rw [hEbar_eq]; exact hEbar_L_flat
    -- Regularity of E_R over R
    let pbEbar_R := pullbackConnData K₀ R W.openEmb Ebar_R
    have hpbEbar_L : bcConn incl pbEbar_R = pullbackConnData K₀ L W.openEmb Ebar_L := by
      rw [bcConn_pullback, hEbar_eq]
    let γ_R : ConnHomData K₀ R W.openAtlas pbEbar_R E_R := ⟨γ_Rmats⟩
    let δ_R : ConnHomData K₀ R W.openAtlas E_R pbEbar_R := ⟨δ_Rmats⟩
    have hγ_R_iso : IsFlatConnIso K₀ R W.openAtlas pbEbar_R E_R γ_R :=
      isFlatConnIso_of_bc_eq incl hincl hpbEbar_L hE_eq
        (fun i => heq_of_eq (hγ_Rmats i)) (fun i => heq_of_eq (hδ_Rmats i))
        hγ_L hδ_L hδγ_L hγδ_L
    -- Isomorphism f_R^*(E_R) ≅ F_R over R
    let pbE_R := pullbackConnData K₀ R f E_R
    let F_R := bcConn base F
    have hpbE_L : bcConn incl pbE_R = pullbackConnData K₀ L f E_L := by
      rw [bcConn_pullback, hE_eq]
    have hF_R_L : bcConn incl F_R = bcConn ι F := by
      rw [bcConn_comp, subalgIncl_comp_base]; rfl
    let α_R : ConnHomData K₀ R V.openAtlas pbE_R F_R := ⟨α_Rmats⟩
    let β_R : ConnHomData K₀ R V.openAtlas F_R pbE_R := ⟨β_Rmats⟩
    have hα_R_iso : IsFlatConnIso K₀ R V.openAtlas pbE_R F_R α_R :=
      isFlatConnIso_of_bc_eq incl hincl hpbE_L hF_R_L
        (fun i => heq_of_eq (hα_Rmats i)) (fun i => heq_of_eq (hβ_Rmats i))
        hα_L hβ_L hβα_L hαβ_L
    -- Specialize along Nullstellensatz retraction σ : R →ₐ[k] k
    obtain ⟨σ⟩ := exists_retraction (k := k) (L := L) T
    let σ₀ : R →ₐ[K₀] k := σ.restrictScalars K₀
    have hσb : σ₀.comp base = AlgHom.id K₀ k := retraction_comp_base R σ
    have hE_R_reg : IsRegFlatConn K₀ R W E_R :=
      ⟨hE_R_flat, Ebar_R, hEbar_R_flat, γ_R, hγ_R_iso⟩
    have hEq_pbE : bcConn σ₀ pbE_R = pullbackConnData K₀ k f (bcConn σ₀ E_R) :=
      bcConn_pullback σ₀ f E_R
    have hEq_F : bcConn σ₀ F_R = F := by
      simp [F_R, bcConn_comp, hσb, bcConn_id]
    refine ⟨bcConn σ₀ E_R, isRegFlatConn_bc σ₀ hE_R_reg, ⟨(bcHom σ₀ α_R).mat⟩, ?_⟩
    exact isFlatConnIso_congr hEq_pbE hEq_F (fun _ => HEq.rfl) (isFlatConnIso_bc σ₀ hα_R_iso)

end DescentTheorem

end OMA.P_mo_181690

/-- Affirmative solution to MathOverflow 181690. -/
theorem OMA.solution : type_of% @OMA.S_mo_181690.main := by
  intro K₀ _ _ _ _ _ _ V W f hC
  exact OMA.P_mo_181690.descent_isPullbackEquiv V W f hC
