import OMAStatements.S_mo_364303

namespace OMA.P_mo_364303

open OMA.S_mo_364303
open scoped TensorProduct

private lemma PathAlgebra.ext {k V : Type} [Field k] [Quiver.{0} V]
    {x y : PathAlgebra k V} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; congr

private lemma HomToSelf.ext {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    {φ ψ : HomToSelf R P} (h : ∀ p, φ.toLinearMap p = ψ.toLinearMap p) : φ = ψ := by
  cases φ; cases ψ; congr; exact LinearMap.ext h

private lemma AuslanderReitenTranslate.ext {k R M : Type} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module R M] {P : MinProjPresentation R M}
    {ψ₁ ψ₂ : AuslanderReitenTranslate k P}
    (h : ∀ x, ψ₁.toLinearMap x = ψ₂.toLinearMap x) : ψ₁ = ψ₂ := by
  cases ψ₁; cases ψ₂; congr; exact LinearMap.ext h

/-! ## Section 1: Path Algebra Basics and Finite-Dimensionality -/

section PathBasics

variable {k V : Type} [Field k] [Quiver.{0} V]

noncomputable def pathAlgebraEquivFinsupp : PathAlgebra k V ≃ₗ[k] (QPath V →₀ k) where
  toFun := PathAlgebra.toFinsupp
  invFun := PathAlgebra.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def pathBasis : Module.Basis (QPath V) k (PathAlgebra k V) :=
  (Finsupp.basisSingleOne).map pathAlgebraEquivFinsupp.symm

lemma pathBasis_apply (p : QPath V) : pathBasis (k := k) p = ⟨Finsupp.single p 1⟩ := by
  simp [pathBasis, pathAlgebraEquivFinsupp]

/-- Vertex idempotent `e v = ofPath nil 1`. -/
noncomputable def vertIdem (v : V) : PathAlgebra k V :=
  PathAlgebra.ofPath (Quiver.Path.nil : Quiver.Path v v) 1

/-- Arrow element in `PathAlgebra k V`. -/
noncomputable def arrowElem {u v : V} (a : u ⟶ v) : PathAlgebra k V :=
  PathAlgebra.ofPath a.toPath 1

lemma ofPath_zero {u v : V} (p : Quiver.Path u v) :
    PathAlgebra.ofPath (k := k) p 0 = 0 := by
  apply PathAlgebra.ext; simp [PathAlgebra.ofPath]; rfl

lemma ofPath_smul {u v : V} (p : Quiver.Path u v) (c a : k) :
    c • PathAlgebra.ofPath p a = PathAlgebra.ofPath p (c * a) := by
  apply PathAlgebra.ext
  change c • Finsupp.single (⟨u, v, p⟩ : QPath V) a = Finsupp.single (⟨u, v, p⟩ : QPath V) (c * a)
  rw [Finsupp.smul_single, smul_eq_mul]

lemma ofPath_mul_ofPath [Fintype V] {u₁ v₁ u₂ v₂ : V}
    (p : Quiver.Path u₁ v₁) (q : Quiver.Path u₂ v₂) (a b : k) :
    PathAlgebra.ofPath p a * PathAlgebra.ofPath q b =
      open Classical in
      if h : v₁ = u₂ then PathAlgebra.ofPath (p.comp (h ▸ q)) (a * b) else 0 := by
  classical
  apply PathAlgebra.ext
  change PathAlgebra.mulFinsupp (Finsupp.single ⟨u₁, v₁, p⟩ a) (Finsupp.single ⟨u₂, v₂, q⟩ b) = _
  unfold PathAlgebra.mulFinsupp
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    · unfold PathAlgebra.singleMul pathCompOption
      by_cases h : v₁ = u₂
      · subst h; simp [PathAlgebra.ofPath]
      · simp [h]; rfl
    · unfold PathAlgebra.singleMul
      cases h : pathCompOption (⟨u₁, v₁, p⟩ : QPath V) ⟨u₂, v₂, q⟩ <;> simp
  · unfold Finsupp.sum
    exact Finset.sum_eq_zero fun r _ => by
      unfold PathAlgebra.singleMul
      cases h : pathCompOption (⟨u₁, v₁, p⟩ : QPath V) r <;> simp [h]

lemma ofPath_mul_same [Fintype V] {u v w : V}
    (p : Quiver.Path u v) (q : Quiver.Path v w) (a b : k) :
    PathAlgebra.ofPath p a * PathAlgebra.ofPath q b = PathAlgebra.ofPath (p.comp q) (a * b) := by
  rw [ofPath_mul_ofPath]
  simp

lemma ofPath_mul_ne [Fintype V] {u₁ v₁ u₂ v₂ : V}
    (p : Quiver.Path u₁ v₁) (q : Quiver.Path u₂ v₂) (a b : k) (h : v₁ ≠ u₂) :
    PathAlgebra.ofPath p a * PathAlgebra.ofPath q b = 0 := by
  rw [ofPath_mul_ofPath]
  simp [h]

lemma vertIdem_mul_vertIdem [Fintype V] (u v : V) :
    vertIdem (k := k) u * vertIdem v = open Classical in if u = v then vertIdem u else 0 := by
  classical
  unfold vertIdem
  by_cases h : u = v
  · subst h; rw [ofPath_mul_same]; simp
  · rw [ofPath_mul_ne _ _ _ _ h]; simp [h]

lemma vertIdem_mul_self [Fintype V] (v : V) :
    vertIdem (k := k) v * vertIdem v = vertIdem v := by
  rw [vertIdem_mul_vertIdem]; simp

lemma vertIdem_mul_ofPath_same [Fintype V] {u v : V} (p : Quiver.Path u v) (c : k) :
    vertIdem u * PathAlgebra.ofPath p c = PathAlgebra.ofPath p c := by
  unfold vertIdem; rw [ofPath_mul_same]; simp

lemma ofPath_mul_vertIdem_same [Fintype V] {u v : V} (p : Quiver.Path u v) (c : k) :
    PathAlgebra.ofPath p c * vertIdem v = PathAlgebra.ofPath p c := by
  unfold vertIdem; rw [ofPath_mul_same]; simp

lemma vertIdem_mul_ofPath_ne [Fintype V] {u v w : V} (p : Quiver.Path u v) (c : k) (h : w ≠ u) :
    vertIdem w * PathAlgebra.ofPath p c = 0 := by
  unfold vertIdem; exact ofPath_mul_ne _ _ _ _ h

lemma ofPath_mul_vertIdem_ne [Fintype V] {u v w : V} (p : Quiver.Path u v) (c : k) (h : v ≠ w) :
    PathAlgebra.ofPath p c * vertIdem w = 0 := by
  unfold vertIdem; exact ofPath_mul_ne _ _ _ _ h

lemma sum_vertIdem [Fintype V] : ∑ v : V, vertIdem (k := k) v = 1 := by
  apply PathAlgebra.ext
  change (∑ v : V, vertIdem (k := k) v).toFinsupp = PathAlgebra.oneFinsupp
  have hsum : ∀ s : Finset V,
      (∑ v ∈ s, vertIdem (k := k) v).toFinsupp =
      ∑ v ∈ s, Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : QPath V) (1 : k) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (vertIdem (k := k) a).toFinsupp + (∑ v ∈ s, vertIdem (k := k) v).toFinsupp = _
      rw [ih]; rfl
  exact hsum Finset.univ

lemma regularAction_tmul [Fintype V] (a b x : PathAlgebra k V) :
    ((a ⊗ₜ[k] MulOpposite.op b) : EnvelopingAlgebra k V) • x = a * x * b := by
  change (regularAction k V (a ⊗ₜ[k] MulOpposite.op b)) x = a * x * b
  unfold regularAction
  have h := Algebra.TensorProduct.lift_tmul
    (Algebra.lmul k (PathAlgebra k V))
    ({ toFun := fun b => LinearMap.mulRight k b.unop
       map_one' := by ext y; simp
       map_mul' := fun b₁ b₂ => by ext y; simp [mul_assoc]
       map_zero' := by ext y; simp
       map_add' := fun b₁ b₂ => by ext y; simp [mul_add]
       commutes' := fun c => by ext y; simp [Algebra.smul_def, Algebra.commutes] } :
      (PathAlgebra k V)ᵐᵒᵖ →ₐ[k] Module.End k (PathAlgebra k V))
    (fun a₁ b₁ => by ext y; simp [mul_assoc]) a (MulOpposite.op b)
  rw [h]
  simp [mul_assoc]

/-! ### Acyclicity implies `Fintype (QPath V)` -/

/-- List of vertices visited along a path (including both endpoints). -/
def pathVertices {u : V} : ∀ {v : V}, Quiver.Path u v → List V
  | _, .nil => [u]
  | c, .cons p _ => pathVertices p ++ [c]

lemma pathVertices_length {u v : V} (p : Quiver.Path u v) :
    (pathVertices p).length = p.length + 1 := by
  induction p with
  | nil => simp [pathVertices]
  | cons p e ih => simp [pathVertices, ih]

lemma exists_suffix_of_mem_pathVertices {u v w : V} (p : Quiver.Path u v)
    (hw : w ∈ pathVertices p) : Nonempty (Quiver.Path w v) := by
  induction p with
  | nil =>
    simp [pathVertices] at hw
    subst hw
    exact ⟨.nil⟩
  | cons p e ih =>
    simp only [pathVertices, List.mem_append, List.mem_singleton] at hw
    rcases hw with h | rfl
    · obtain ⟨q⟩ := ih h
      exact ⟨q.cons e⟩
    · exact ⟨.nil⟩

lemma pathVertices_nodup (hacyc : IsAcyclic V) {u v : V} (p : Quiver.Path u v) :
    (pathVertices p).Nodup := by
  induction p with
  | nil => simp [pathVertices]
  | @cons b c p e ih =>
    simp only [pathVertices, List.nodup_append, List.nodup_singleton, List.mem_singleton]
    refine ⟨ih, trivial, ?_⟩
    intro x hx y hy hxy
    subst hy; subst hxy
    obtain ⟨q⟩ := exists_suffix_of_mem_pathVertices p hx
    have h0 := hacyc x (q.cons e)
    simp at h0

lemma path_length_lt_card [Fintype V] (hacyc : IsAcyclic V) {u v : V} (p : Quiver.Path u v) :
    p.length < Fintype.card V := by
  have hlen : (pathVertices p).length ≤ Fintype.card V :=
    (pathVertices_nodup hacyc p).length_le_card
  rw [pathVertices_length] at hlen
  omega

/-- Paths of exact length `n` in `V`, indexed by their source and target vertices. -/
def PathOfLen (V : Type) [Quiver.{0} V] : ℕ → V → V → Type
  | 0, u, v => PLift (u = v)
  | n + 1, u, w => Σ (v : V), PathOfLen V n u v × (v ⟶ w)

noncomputable instance fintypePathOfLen [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] :
    ∀ (n : ℕ) (u v : V), Fintype (PathOfLen V n u v)
  | 0, u, v => by classical dsimp [PathOfLen]; infer_instance
  | n + 1, u, w => by
    letI : ∀ v, Fintype (PathOfLen V n u v) := fun v => fintypePathOfLen n u v
    dsimp [PathOfLen]
    infer_instance

def pathToLen : ∀ {u v : V} (p : Quiver.Path u v), PathOfLen V p.length u v
  | _, _, .nil => ⟨rfl⟩
  | _, _, .cons p e => ⟨_, pathToLen p, e⟩

def pathOfLenToPath : ∀ {n : ℕ} {u v : V}, PathOfLen V n u v → Quiver.Path u v
  | 0, _, _, ⟨h⟩ => h ▸ .nil
  | _ + 1, _, _, ⟨_, p, e⟩ => (pathOfLenToPath p).cons e

lemma pathOfLenToPath_pathToLen {u v : V} (p : Quiver.Path u v) :
    pathOfLenToPath (pathToLen p) = p := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [pathToLen, pathOfLenToPath, ih]

lemma pathOfLenToPath_eq_of_heq {u v : V} {n₁ n₂ : ℕ}
    (x₁ : PathOfLen V n₁ u v) (x₂ : PathOfLen V n₂ u v)
    (hn : n₁ = n₂) (hx : x₁ ≍ x₂) :
    pathOfLenToPath x₁ = pathOfLenToPath x₂ := by
  subst hn
  rw [eq_of_heq hx]

private lemma sigma_heq_snd {α : Type*} {β : α → Type*} {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂}
    (h : (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩) : b₁ ≍ b₂ := by
  cases h; rfl

noncomputable def fintypeQPath [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) :
    Fintype (QPath V) := by
  let f : QPath V → Σ (i : Fin (Fintype.card V) × V × V), PathOfLen V i.1.1 i.2.1 i.2.2 :=
    fun ⟨u, v, p⟩ => ⟨(⟨p.length, path_length_lt_card hacyc p⟩, u, v), pathToLen p⟩
  have hf : Function.Injective f := by
    rintro ⟨u₁, v₁, p₁⟩ ⟨u₂, v₂, p₂⟩ h
    have hlen : p₁.length = p₂.length := congrArg (fun x => x.1.1.1) h
    have hu : u₁ = u₂ := congrArg (fun x => x.1.2.1) h
    have hv : v₁ = v₂ := congrArg (fun x => x.1.2.2) h
    have hheq : pathToLen p₁ ≍ pathToLen p₂ := sigma_heq_snd h
    subst hu; subst hv
    have hp := pathOfLenToPath_eq_of_heq (pathToLen p₁) (pathToLen p₂) hlen hheq
    rw [pathOfLenToPath_pathToLen, pathOfLenToPath_pathToLen] at hp
    subst hp; rfl
  exact Fintype.ofInjective f hf

lemma finite_pathAlgebra [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) :
    Module.Finite k (PathAlgebra k V) := by
  let : Fintype (QPath V) := fintypeQPath hacyc
  exact Module.Finite.of_basis (pathBasis (k := k) (V := V))

lemma finite_envelopingAlgebra [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) :
    Module.Finite k (EnvelopingAlgebra k V) := by
  have : Module.Finite k (PathAlgebra k V) := finite_pathAlgebra hacyc
  have : Module.Finite k (PathAlgebra k V)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k (M := PathAlgebra k V))
  infer_instance

end PathBasics

/-! ## Section 2: Uniqueness of Minimal Projective Presentations -/

section MinProjUniq

variable {k R M : Type} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module R M]

/-- Every minimal projective presentation of a finite-dimensional module over a finite-dimensional
`k`-algebra has finite-dimensional `P₀` and `P₁`. -/
lemma minProj_finite_P0 [Module.Finite k R] [Module k M] [IsScalarTower k R M]
    [Module.Finite k M] (P : MinProjPresentation R M) :
    @Module.Finite k P.P₀ _ _ (Module.compHom P.P₀ (algebraMap k R)) := by
  let : Module k P.P₀ := Module.compHom P.P₀ (algebraMap k R)
  have : IsScalarTower k R P.P₀ :=
    ⟨fun c r x => by rw [Algebra.smul_def]; exact mul_smul (algebraMap k R c) r x⟩
  obtain ⟨s, hs⟩ := (Module.finite_def.mp ‹Module.Finite k M›)
  classical
  have hpre : ∀ m : M, ∃ p : P.P₀, P.g p = m := P.surj_g
  choose lift hlift using hpre
  let N : Submodule R P.P₀ := Submodule.span R (s.image lift : Set P.P₀)
  have hsup : N ⊔ LinearMap.ker P.g = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hgx : P.g x ∈ Submodule.span k (s : Set M) := by rw [hs]; trivial
    have hgxR : P.g x ∈ Submodule.span R (s : Set M) := by
      have hle : Submodule.span k (s : Set M) ≤ (Submodule.span R (s : Set M)).restrictScalars k :=
        Submodule.span_le.mpr Submodule.subset_span
      exact hle hgx
    have hmap : Submodule.map P.g N = Submodule.span R (s : Set M) := by
      dsimp [N]
      rw [LinearMap.map_span]
      congr 1
      ext m
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨m', hm', rfl⟩, rfl⟩; rwa [hlift]
      · intro hm; exact ⟨lift m, ⟨m, hm, rfl⟩, hlift m⟩
    rw [← hmap] at hgxR
    obtain ⟨y, hyN, hy⟩ := Submodule.mem_map.mp hgxR
    have hker : x - y ∈ LinearMap.ker P.g := by
      rw [LinearMap.mem_ker, map_sub, hy, sub_self]
    rw [← add_sub_cancel y x]
    exact Submodule.add_mem_sup hyN hker
  have hNtop : N = ⊤ := P.sup_g N hsup
  have : Module.Finite R P.P₀ := Module.finite_def.mpr ⟨s.image lift, by simpa [N] using hNtop⟩
  exact Module.Finite.trans R P.P₀

lemma minProj_finite_P1 [Module.Finite k R] [Module k M] [IsScalarTower k R M]
    [Module.Finite k M] (P : MinProjPresentation R M) :
    @Module.Finite k P.P₁ _ _ (Module.compHom P.P₁ (algebraMap k R)) := by
  let : Module k P.P₀ := Module.compHom P.P₀ (algebraMap k R)
  let : Module k P.P₁ := Module.compHom P.P₁ (algebraMap k R)
  have : IsScalarTower k R P.P₀ :=
    ⟨fun c r x => by rw [Algebra.smul_def]; exact mul_smul (algebraMap k R c) r x⟩
  have : IsScalarTower k R P.P₁ :=
    ⟨fun c r x => by rw [Algebra.smul_def]; exact mul_smul (algebraMap k R c) r x⟩
  have : Module.Finite k P.P₀ := minProj_finite_P0 P
  let K : Submodule k P.P₀ := (LinearMap.ker P.g).restrictScalars k
  have : Module.Finite k K := inferInstance
  obtain ⟨s, hs⟩ := Module.finite_def.mp ‹Module.Finite k K›
  classical
  have hpre : ∀ x : K, ∃ y : P.P₁, P.f y = x.1 := by
    intro x
    have hx : x.1 ∈ LinearMap.range P.f := by rw [P.exact_fg]; exact x.2
    exact hx
  choose lift hlift using hpre
  let N : Submodule R P.P₁ := Submodule.span R (s.image lift : Set P.P₁)
  have hsup : N ⊔ LinearMap.ker P.f = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hfx : P.f x ∈ LinearMap.ker P.g := by rw [← P.exact_fg]; exact ⟨x, rfl⟩
    let fxK : K := ⟨P.f x, hfx⟩
    have hmemk : fxK ∈ Submodule.span k (s : Set K) := by rw [hs]; trivial
    have hmemR : P.f x ∈ Submodule.map P.f N := by
      have h1 : P.f x ∈ Submodule.span k ((Subtype.val '' (s : Set K))) := by
        have := Submodule.mem_map_of_mem (f := K.subtype) hmemk
        rwa [LinearMap.map_span] at this
      have h2 : Submodule.span k (Subtype.val '' (s : Set K)) ≤
          (Submodule.map P.f N).restrictScalars k := by
        rw [Submodule.span_le]
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨lift a, Submodule.subset_span ?_, hlift a⟩
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem lift ha)
      exact h2 h1
    obtain ⟨y, hyN, hy⟩ := Submodule.mem_map.mp hmemR
    have hker : x - y ∈ LinearMap.ker P.f := by
      rw [LinearMap.mem_ker, map_sub, hy, sub_self]
    rw [← add_sub_cancel y x]
    exact Submodule.add_mem_sup hyN hker
  have hNtop : N = ⊤ := P.sup_f N hsup
  have : Module.Finite R P.P₁ := Module.finite_def.mpr ⟨s.image lift, by simpa [N] using hNtop⟩
  exact Module.Finite.trans R P.P₁

/-- Two minimal projective presentations of the same finite-dimensional `R`-module are isomorphic. -/
lemma minProj_iso [Module.Finite k R] [Module k M] [IsScalarTower k R M] [Module.Finite k M]
    (P P' : MinProjPresentation R M) :
    ∃ (e₀ : P.P₀ ≃ₗ[R] P'.P₀) (e₁ : P.P₁ ≃ₗ[R] P'.P₁),
      P'.f.comp e₁.toLinearMap = e₀.toLinearMap.comp P.f := by
  let : Module k P.P₀ := Module.compHom P.P₀ (algebraMap k R)
  let : Module k P'.P₀ := Module.compHom P'.P₀ (algebraMap k R)
  let : Module k P.P₁ := Module.compHom P.P₁ (algebraMap k R)
  let : Module k P'.P₁ := Module.compHom P'.P₁ (algebraMap k R)
  have : IsScalarTower k R P.P₀ :=
    ⟨fun c r x => by rw [Algebra.smul_def]; exact mul_smul (algebraMap k R c) r x⟩
  have : IsScalarTower k R P'.P₀ :=
    ⟨fun c r x => by rw [Algebra.smul_def]; exact mul_smul (algebraMap k R c) r x⟩
  have : IsScalarTower k R P.P₁ :=
    ⟨fun c r x => by rw [Algebra.smul_def]; exact mul_smul (algebraMap k R c) r x⟩
  have : IsScalarTower k R P'.P₁ :=
    ⟨fun c r x => by rw [Algebra.smul_def]; exact mul_smul (algebraMap k R c) r x⟩
  have : Module.Finite k P.P₀ := minProj_finite_P0 P
  have : Module.Finite k P'.P₀ := minProj_finite_P0 P'
  have : Module.Finite k P.P₁ := minProj_finite_P1 P
  have : Module.Finite k P'.P₁ := minProj_finite_P1 P'
  obtain ⟨φ₀, hφ₀⟩ := Module.projective_lifting_property P'.g P.g P'.surj_g
  obtain ⟨ψ₀, hψ₀⟩ := Module.projective_lifting_property P.g P'.g P.surj_g
  have hcomp0 : P.g.comp (ψ₀.comp φ₀) = P.g := by rw [← LinearMap.comp_assoc, hψ₀, hφ₀]
  have hcomp0' : P'.g.comp (φ₀.comp ψ₀) = P'.g := by rw [← LinearMap.comp_assoc, hφ₀, hψ₀]
  have hsurj0 : Function.Surjective (ψ₀.comp φ₀) := by
    rw [← LinearMap.range_eq_top]
    apply P.sup_g
    rw [eq_top_iff]
    intro x _
    have hker : x - (ψ₀.comp φ₀) x ∈ LinearMap.ker P.g := by
      rw [LinearMap.mem_ker, map_sub]
      have := LinearMap.congr_fun hcomp0 x
      simp only [LinearMap.comp_apply] at this ⊢
      rw [this, sub_self]
    rw [← add_sub_cancel ((ψ₀.comp φ₀) x) x]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ hker
  have hsurj0' : Function.Surjective (φ₀.comp ψ₀) := by
    rw [← LinearMap.range_eq_top]
    apply P'.sup_g
    rw [eq_top_iff]
    intro x _
    have hker : x - (φ₀.comp ψ₀) x ∈ LinearMap.ker P'.g := by
      rw [LinearMap.mem_ker, map_sub]
      have := LinearMap.congr_fun hcomp0' x
      simp only [LinearMap.comp_apply] at this ⊢
      rw [this, sub_self]
    rw [← add_sub_cancel ((φ₀.comp ψ₀) x) x]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ hker
  have hinj0 : Function.Injective (ψ₀.comp φ₀) :=
    (LinearMap.injective_iff_surjective (f := (ψ₀.comp φ₀).restrictScalars k)).mpr hsurj0
  let e₀ : P.P₀ ≃ₗ[R] P'.P₀ :=
    LinearEquiv.ofBijective φ₀ ⟨Function.Injective.of_comp hinj0, Function.Surjective.of_comp hsurj0'⟩
  let f'_to_ker : P'.P₁ →ₗ[R] LinearMap.ker P'.g :=
    P'.f.codRestrict (LinearMap.ker P'.g) fun x => by rw [← P'.exact_fg]; exact ⟨x, rfl⟩
  have hf'_surj : Function.Surjective f'_to_ker := by
    rintro ⟨y, hy⟩
    rw [← P'.exact_fg] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  let f_to_ker' : P.P₁ →ₗ[R] LinearMap.ker P'.g :=
    (e₀.toLinearMap.comp P.f).codRestrict (LinearMap.ker P'.g) fun x => by
      rw [LinearMap.mem_ker]
      change P'.g (φ₀ (P.f x)) = 0
      have h1 := LinearMap.congr_fun hφ₀ (P.f x)
      simp only [LinearMap.comp_apply] at h1
      rw [h1]
      have h2 : P.f x ∈ LinearMap.ker P.g := by rw [← P.exact_fg]; exact ⟨x, rfl⟩
      exact h2
  obtain ⟨φ₁, hφ₁'⟩ := Module.projective_lifting_property f'_to_ker f_to_ker' hf'_surj
  have hφ₁ : P'.f.comp φ₁ = e₀.toLinearMap.comp P.f := by
    ext x
    exact congrArg Subtype.val (LinearMap.congr_fun hφ₁' x)
  let f_to_ker : P.P₁ →ₗ[R] LinearMap.ker P.g :=
    P.f.codRestrict (LinearMap.ker P.g) fun x => by rw [← P.exact_fg]; exact ⟨x, rfl⟩
  have hf_surj : Function.Surjective f_to_ker := by
    rintro ⟨y, hy⟩
    rw [← P.exact_fg] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  let f'_to_ker0 : P'.P₁ →ₗ[R] LinearMap.ker P.g :=
    (e₀.symm.toLinearMap.comp P'.f).codRestrict (LinearMap.ker P.g) fun x => by
      rw [LinearMap.mem_ker]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have h1 : P'.g (e₀ (e₀.symm (P'.f x))) = P.g (e₀.symm (P'.f x)) :=
        LinearMap.congr_fun hφ₀ (e₀.symm (P'.f x))
      rw [e₀.apply_symm_apply] at h1
      rw [← h1]
      have h2 : P'.f x ∈ LinearMap.ker P'.g := by rw [← P'.exact_fg]; exact ⟨x, rfl⟩
      exact h2
  obtain ⟨ψ₁, hψ₁'⟩ := Module.projective_lifting_property f_to_ker f'_to_ker0 hf_surj
  have hψ₁ : P.f.comp ψ₁ = e₀.symm.toLinearMap.comp P'.f := by
    ext x
    exact congrArg Subtype.val (LinearMap.congr_fun hψ₁' x)
  have hcomp1 : P.f.comp (ψ₁.comp φ₁) = P.f := by
    ext x
    simp only [LinearMap.comp_apply]
    have h1 := LinearMap.congr_fun hψ₁ (φ₁ x)
    have h2 := LinearMap.congr_fun hφ₁ x
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2]
    exact e₀.symm_apply_apply (P.f x)
  have hcomp1' : P'.f.comp (φ₁.comp ψ₁) = P'.f := by
    ext x
    simp only [LinearMap.comp_apply]
    have h1 := LinearMap.congr_fun hφ₁ (ψ₁ x)
    have h2 := LinearMap.congr_fun hψ₁ x
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2]
    exact e₀.apply_symm_apply (P'.f x)
  have hsurj1 : Function.Surjective (ψ₁.comp φ₁) := by
    rw [← LinearMap.range_eq_top]
    apply P.sup_f
    rw [eq_top_iff]
    intro x _
    have hker : x - (ψ₁.comp φ₁) x ∈ LinearMap.ker P.f := by
      rw [LinearMap.mem_ker, map_sub]
      have := LinearMap.congr_fun hcomp1 x
      simp only [LinearMap.comp_apply] at this ⊢
      rw [this, sub_self]
    rw [← add_sub_cancel ((ψ₁.comp φ₁) x) x]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ hker
  have hsurj1' : Function.Surjective (φ₁.comp ψ₁) := by
    rw [← LinearMap.range_eq_top]
    apply P'.sup_f
    rw [eq_top_iff]
    intro x _
    have hker : x - (φ₁.comp ψ₁) x ∈ LinearMap.ker P'.f := by
      rw [LinearMap.mem_ker, map_sub]
      have := LinearMap.congr_fun hcomp1' x
      simp only [LinearMap.comp_apply] at this ⊢
      rw [this, sub_self]
    rw [← add_sub_cancel ((φ₁.comp ψ₁) x) x]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ hker
  have hinj1 : Function.Injective (ψ₁.comp φ₁) :=
    (LinearMap.injective_iff_surjective (f := (ψ₁.comp φ₁).restrictScalars k)).mpr hsurj1
  let e₁ : P.P₁ ≃ₗ[R] P'.P₁ :=
    LinearEquiv.ofBijective φ₁ ⟨Function.Injective.of_comp hinj1, Function.Surjective.of_comp hsurj1'⟩
  exact ⟨e₀, e₁, hφ₁⟩

/-- Isomorphic minimal projective presentations induce `R`-linearly isomorphic Auslander–Reiten
translates. -/
noncomputable def tauEquivOfMinProj
    [Module.Finite k R] [Module k M] [IsScalarTower k R M] [Module.Finite k M]
    (P P' : MinProjPresentation R M) :
    AuslanderReitenTranslate k P ≃ₗ[R] AuslanderReitenTranslate k P' := by
  classical
  let h := minProj_iso (k := k) P P'
  let e₀ : P.P₀ ≃ₗ[R] P'.P₀ := h.choose
  let e₁ : P.P₁ ≃ₗ[R] P'.P₁ := h.choose_spec.choose
  have hcomm : P'.f.comp e₁.toLinearMap = e₀.toLinearMap.comp P.f := h.choose_spec.choose_spec
  let d₁ : HomToSelf R P'.P₁ ≃ₗ[Rᵐᵒᵖ] HomToSelf R P.P₁ :=
    { toFun := fun φ => ⟨φ.toLinearMap.comp e₁.toLinearMap⟩
      invFun := fun ψ => ⟨ψ.toLinearMap.comp e₁.symm.toLinearMap⟩
      left_inv := fun φ => HomToSelf.ext fun x => by simp
      right_inv := fun ψ => HomToSelf.ext fun x => by simp
      map_add' := fun _ _ => HomToSelf.ext fun _ => rfl
      map_smul' := fun _ _ => HomToSelf.ext fun _ => rfl }
  have hmap : Submodule.map d₁.toLinearMap (LinearMap.range (HomToSelf.dualMap P'.f)) =
      LinearMap.range (HomToSelf.dualMap P.f) := by
    ext ψ
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      refine ⟨⟨φ.toLinearMap.comp e₀.toLinearMap⟩, HomToSelf.ext fun x => ?_⟩
      change φ.toLinearMap (e₀ (P.f x)) = φ.toLinearMap (P'.f (e₁ x))
      have := LinearMap.congr_fun hcomm x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this
      rw [this]
    · rintro ⟨φ, rfl⟩
      refine ⟨HomToSelf.dualMap P'.f ⟨φ.toLinearMap.comp e₀.symm.toLinearMap⟩, ⟨_, rfl⟩,
        HomToSelf.ext fun x => ?_⟩
      change φ.toLinearMap (e₀.symm (P'.f (e₁ x))) = φ.toLinearMap (P.f x)
      have := LinearMap.congr_fun hcomm x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this
      rw [this, e₀.symm_apply_apply]
  let eTr : Transpose P' ≃ₗ[Rᵐᵒᵖ] Transpose P := Submodule.Quotient.equiv _ _ d₁ hmap
  exact
    { toFun := fun ψ =>
        ⟨{ toFun := fun x => ψ.toLinearMap (eTr x)
           map_add' := fun x y => by simp
           map_smul' := fun c x => by
             change ψ.toLinearMap (eTr (algebraMap k Rᵐᵒᵖ c • x)) = _
             rw [eTr.map_smul]
             exact ψ.toLinearMap.map_smul c (eTr x) }⟩
      invFun := fun ψ =>
        ⟨{ toFun := fun x => ψ.toLinearMap (eTr.symm x)
           map_add' := fun x y => by simp
           map_smul' := fun c x => by
             change ψ.toLinearMap (eTr.symm (algebraMap k Rᵐᵒᵖ c • x)) = _
             rw [eTr.symm.map_smul]
             exact ψ.toLinearMap.map_smul c (eTr.symm x) }⟩
      left_inv := fun ψ => AuslanderReitenTranslate.ext fun x => by simp
      right_inv := fun ψ => AuslanderReitenTranslate.ext fun x => by simp
      map_add' := fun _ _ => AuslanderReitenTranslate.ext fun _ => rfl
      map_smul' := fun r ψ => AuslanderReitenTranslate.ext fun x => by
        change ψ.toLinearMap (MulOpposite.op r • eTr x) = ψ.toLinearMap (eTr (MulOpposite.op r • x))
        rw [eTr.map_smul] }

end MinProjUniq

/-! ## Section 3: Canonical Minimal Projective Resolution of `PathAlgebra k V` over `Aᵉ` -/

section CanonRes

variable {k V : Type} [Field k] [Quiver.{0} V] [Fintype V]

/-- The type of all arrows in `V`. -/
abbrev QArrow (V : Type) [Quiver.{0} V] : Type :=
  Σ u v : V, (u ⟶ v)

/-- Left ideal `R * E` generated by an element `E : R`. -/
def LeftIdem {R : Type} [Ring R] (E : R) : Submodule R R :=
  LinearMap.range (LinearMap.mulRight R E)

lemma mem_leftIdem_iff {R : Type} [Ring R] {E : R} (hE : E * E = E) (x : R) :
    x ∈ LeftIdem E ↔ x * E = x := by
  constructor
  · rintro ⟨y, rfl⟩
    change y * E * E = y * E
    rw [mul_assoc, hE]
  · intro h
    exact ⟨x, h⟩

lemma projective_leftIdem {R : Type} [Ring R] {E : R} (hE : E * E = E) :
    Module.Projective R (LeftIdem E) := by
  let i : LeftIdem E →ₗ[R] R := (LeftIdem E).subtype
  let p : R →ₗ[R] LeftIdem E := (LinearMap.mulRight R E).rangeRestrict
  have hpi : p.comp i = LinearMap.id := by
    ext ⟨x, hx⟩
    change x * E = x
    exact (mem_leftIdem_iff hE x).mp hx
  exact Module.Projective.of_split i p hpi

lemma projective_pi {R ι : Type} [Ring R] [Fintype ι]
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Projective R (M i)] :
    Module.Projective R (∀ i, M i) := by
  classical
  have : Module.Projective R (DirectSum ι M) :=
    (Module.Projective.directSum_iff (R := R) (M := M)).mpr inferInstance
  let e : DirectSum ι M ≃ₗ[R] (∀ i, M i) := DirectSum.linearEquivFunOnFintype R ι M
  exact Module.Projective.of_split e.symm.toLinearMap e.toLinearMap (by ext x; simp)

noncomputable def idemE0 (v : V) : EnvelopingAlgebra k V :=
  vertIdem v ⊗ₜ[k] MulOpposite.op (vertIdem v)

noncomputable def idemE1 (α : QArrow V) : EnvelopingAlgebra k V :=
  vertIdem α.1 ⊗ₜ[k] MulOpposite.op (vertIdem α.2.1)

lemma idemE0_sq (v : V) : idemE0 (k := k) v * idemE0 v = idemE0 v := by
  simp [idemE0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, vertIdem_mul_self]

lemma idemE1_sq (α : QArrow V) : idemE1 (k := k) α * idemE1 α = idemE1 α := by
  simp [idemE1, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, vertIdem_mul_self]

/-- Target differential generator `α ⊗ e_jᵒᵖ` for `α : i → j`. -/
noncomputable def dTgt (α : QArrow V) : EnvelopingAlgebra k V :=
  arrowElem α.2.2 ⊗ₜ[k] MulOpposite.op (vertIdem α.2.1)

/-- Source differential generator `e_i ⊗ αᵒᵖ` for `α : i → j`. -/
noncomputable def dSrc (α : QArrow V) : EnvelopingAlgebra k V :=
  vertIdem α.1 ⊗ₜ[k] MulOpposite.op (arrowElem α.2.2)

lemma dTgt_mul_idemE0 (α : QArrow V) : dTgt (k := k) α * idemE0 α.2.1 = dTgt α := by
  simp [dTgt, idemE0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    arrowElem, ofPath_mul_vertIdem_same, vertIdem_mul_self]

lemma dSrc_mul_idemE0 (α : QArrow V) : dSrc (k := k) α * idemE0 α.1 = dSrc α := by
  simp [dSrc, idemE0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    arrowElem, vertIdem_mul_ofPath_same, vertIdem_mul_self]

lemma idemE1_mul_dTgt (α : QArrow V) : idemE1 (k := k) α * dTgt α = dTgt α := by
  simp [idemE1, dTgt, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    arrowElem, vertIdem_mul_ofPath_same, vertIdem_mul_self]

lemma idemE1_mul_dSrc (α : QArrow V) : idemE1 (k := k) α * dSrc α = dSrc α := by
  simp [idemE1, dSrc, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    arrowElem, ofPath_mul_vertIdem_same, vertIdem_mul_self]

lemma dTgt_smul_one (α : QArrow V) :
    dTgt (k := k) α • (1 : PathAlgebra k V) = arrowElem α.2.2 := by
  rw [dTgt, regularAction_tmul, mul_one]
  exact ofPath_mul_vertIdem_same _ _

lemma dSrc_smul_one (α : QArrow V) :
    dSrc (k := k) α • (1 : PathAlgebra k V) = arrowElem α.2.2 := by
  rw [dSrc, regularAction_tmul, mul_one]
  exact vertIdem_mul_ofPath_same _ _

abbrev CanonP0 (k V : Type) [Field k] [Quiver.{0} V] [Fintype V] : Type :=
  ∀ v : V, LeftIdem (idemE0 (k := k) v)

abbrev CanonP1 (k V : Type) [Field k] [Quiver.{0} V] [Fintype V] : Type :=
  ∀ α : QArrow V, LeftIdem (idemE1 (k := k) α)

noncomputable instance : Module.Projective (EnvelopingAlgebra k V) (CanonP0 k V) := by
  have : ∀ v : V, Module.Projective (EnvelopingAlgebra k V) (LeftIdem (idemE0 (k := k) (V := V) v)) :=
    fun v => projective_leftIdem (idemE0_sq v)
  exact projective_pi (R := EnvelopingAlgebra k V) (fun v => LeftIdem (idemE0 (k := k) (V := V) v))

noncomputable instance [∀ u v : V, Fintype (u ⟶ v)] :
    Module.Projective (EnvelopingAlgebra k V) (CanonP1 k V) := by
  have : ∀ α : QArrow V, Module.Projective (EnvelopingAlgebra k V) (LeftIdem (idemE1 (k := k) (V := V) α)) :=
    fun α => projective_leftIdem (idemE1_sq α)
  exact projective_pi (R := EnvelopingAlgebra k V) (fun α => LeftIdem (idemE1 (k := k) (V := V) α))

/-- Augmentation `μ : P₀ → A` sending `(x_v)` to `∑ v, x_v • 1`. -/
noncomputable def canonMu : CanonP0 k V →ₗ[EnvelopingAlgebra k V] PathAlgebra k V where
  toFun x := ∑ v : V, (x v).1 • (1 : PathAlgebra k V)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, Pi.smul_apply, Submodule.coe_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    change (r * (x v).1) • (1 : PathAlgebra k V) = r • ((x v).1 • (1 : PathAlgebra k V))
    rw [mul_smul]

lemma canonMu_surj : Function.Surjective (canonMu (k := k) (V := V)) := by
  intro a
  let x : CanonP0 k V := fun v =>
    ⟨(a * vertIdem v) ⊗ₜ[k] MulOpposite.op (vertIdem v),
      (mem_leftIdem_iff (idemE0_sq v) _).mpr (by
        simp [idemE0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          mul_assoc, vertIdem_mul_self])⟩
  refine ⟨x, ?_⟩
  change ∑ v : V, ((a * vertIdem v) ⊗ₜ[k] MulOpposite.op (vertIdem v) : EnvelopingAlgebra k V) • (1 : PathAlgebra k V) = a
  simp_rw [regularAction_tmul, mul_one, mul_assoc, vertIdem_mul_self]
  rw [← Finset.mul_sum, sum_vertIdem, mul_one]

private lemma sum_ite_add {α M : Type*} [AddCommMonoid M] (s : Finset α) (p : α → Prop)
    [DecidablePred p] (f g : α → M) :
    (∑ a ∈ s, if p a then f a + g a else 0) =
    (∑ a ∈ s, if p a then f a else 0) + (∑ a ∈ s, if p a then g a else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- Differential `δ : P₁ → P₀` sending `(y_α)` at vertex `v` to
`∑_{α : i → v} y_α * (α ⊗ e_vᵒᵖ) - ∑_{α : v → j} y_α * (e_v ⊗ αᵒᵖ)`. -/
noncomputable def canonDelta [∀ u v : V, Fintype (u ⟶ v)] :
    CanonP1 k V →ₗ[EnvelopingAlgebra k V] CanonP0 k V where
  toFun y v :=
    open Classical in
    ⟨(∑ α : QArrow V, if α.2.1 = v then (y α).1 * dTgt α else 0) -
     (∑ α : QArrow V, if α.1 = v then (y α).1 * dSrc α else 0), by
      rw [mem_leftIdem_iff (idemE0_sq v), sub_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs with h
        · subst h; rw [mul_assoc, dTgt_mul_idemE0]
        · simp
      · refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs with h
        · subst h; rw [mul_assoc, dSrc_mul_idemE0]
        · simp⟩
  map_add' y₁ y₂ := by
    classical
    ext v
    change (∑ α : QArrow V, if α.2.1 = v then ((y₁ α).1 + (y₂ α).1) * dTgt α else 0) -
      (∑ α : QArrow V, if α.1 = v then ((y₁ α).1 + (y₂ α).1) * dSrc α else 0) =
      ((∑ α : QArrow V, if α.2.1 = v then (y₁ α).1 * dTgt α else 0) -
       (∑ α : QArrow V, if α.1 = v then (y₁ α).1 * dSrc α else 0)) +
      ((∑ α : QArrow V, if α.2.1 = v then (y₂ α).1 * dTgt α else 0) -
       (∑ α : QArrow V, if α.1 = v then (y₂ α).1 * dSrc α else 0))
    simp only [add_mul, sum_ite_add]
    abel
  map_smul' r y := by
    classical
    ext v
    change (∑ α : QArrow V, if α.2.1 = v then (r * (y α).1) * dTgt α else 0) -
      (∑ α : QArrow V, if α.1 = v then (r * (y α).1) * dSrc α else 0) =
      r * ((∑ α : QArrow V, if α.2.1 = v then (y α).1 * dTgt α else 0) -
      (∑ α : QArrow V, if α.1 = v then (y α).1 * dSrc α else 0))
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun α _ => ?_
      split_ifs <;> simp [mul_assoc]
    · refine Finset.sum_congr rfl fun α _ => ?_
      split_ifs <;> simp [mul_assoc]

lemma canonMu_canonDelta [∀ u v : V, Fintype (u ⟶ v)] (y : CanonP1 k V) :
    canonMu (canonDelta y) = 0 := by
  classical
  change ∑ v : V, ((∑ α : QArrow V, if α.2.1 = v then (y α).1 * dTgt α else 0) -
    (∑ α : QArrow V, if α.1 = v then (y α).1 * dSrc α else 0)) • (1 : PathAlgebra k V) = 0
  simp_rw [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  have h1 : ∀ v : V,
      ∑ α : QArrow V, (if α.2.1 = v then (y α).1 * dTgt α else 0) • (1 : PathAlgebra k V) =
      ∑ α : QArrow V, if α.2.1 = v then (y α).1 • arrowElem α.2.2 else 0 := by
    intro v
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · rw [mul_smul, dTgt_smul_one]
    · exact zero_smul (EnvelopingAlgebra k V) (1 : PathAlgebra k V)
  have h2 : ∀ v : V,
      ∑ α : QArrow V, (if α.1 = v then (y α).1 * dSrc α else 0) • (1 : PathAlgebra k V) =
      ∑ α : QArrow V, if α.1 = v then (y α).1 • arrowElem α.2.2 else 0 := by
    intro v
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · rw [mul_smul, dSrc_smul_one]
    · exact zero_smul (EnvelopingAlgebra k V) (1 : PathAlgebra k V)
  simp_rw [h1, h2]
  have s1 : (∑ v : V, ∑ α : QArrow V, if α.2.1 = v then (y α).1 • arrowElem (k := k) α.2.2 else 0) =
      ∑ α : QArrow V, (y α).1 • arrowElem (k := k) α.2.2 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have s2 : (∑ v : V, ∑ α : QArrow V, if α.1 = v then (y α).1 • arrowElem (k := k) α.2.2 else 0) =
      ∑ α : QArrow V, (y α).1 • arrowElem (k := k) α.2.2 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [s1, s2, sub_self]

/-! ### Section 3b: Coordinate Basis on `Aᵉ`, Exactness, Injectivity, Superfluousness -/

noncomputable def pathBasisOp : Module.Basis (QPath V) k (PathAlgebra k V)ᵐᵒᵖ :=
  (pathBasis (k := k) (V := V)).map (MulOpposite.opLinearEquiv k)

noncomputable def envBasis :
    Module.Basis (QPath V × QPath V) k (EnvelopingAlgebra k V) :=
  (pathBasis (k := k) (V := V)).tensorProduct (pathBasisOp (k := k) (V := V))

noncomputable def envCoord :
    EnvelopingAlgebra k V ≃ₗ[k] (QPath V × QPath V →₀ k) :=
  (envBasis (k := k) (V := V)).repr

lemma envBasis_apply (p q : QPath V) :
    envBasis (k := k) (V := V) (p, q) =
      PathAlgebra.ofPath p.2.2 1 ⊗ₜ[k] MulOpposite.op (PathAlgebra.ofPath q.2.2 1) := by
  simp [envBasis, pathBasisOp, pathBasis_apply, PathAlgebra.ofPath]

lemma envCoord_envBasis (pq : QPath V × QPath V) :
    envCoord (envBasis (k := k) (V := V) pq) = Finsupp.single pq 1 :=
  (envBasis (k := k) (V := V)).repr_self pq

def pathCastSrc {u₁ u₂ v : V} (h : u₁ = u₂) (p : Quiver.Path u₂ v) : Quiver.Path u₁ v :=
  h ▸ p

def pathCastTgt {u v₁ v₂ : V} (h : v₁ = v₂) (p : Quiver.Path u v₁) : Quiver.Path u v₂ :=
  h ▸ p

lemma envCoord_tmul_ofPath {u₁ v₁ u₂ v₂ : V}
    (p : Quiver.Path u₁ v₁) (q : Quiver.Path u₂ v₂) (a b : k) :
    envCoord (PathAlgebra.ofPath p a ⊗ₜ[k] MulOpposite.op (PathAlgebra.ofPath q b)) =
      Finsupp.single (⟨u₁, v₁, p⟩, ⟨u₂, v₂, q⟩) (a * b) := by
  have hp : PathAlgebra.ofPath p a = a • PathAlgebra.ofPath p 1 := by
    rw [ofPath_smul, mul_one]
  have hq : PathAlgebra.ofPath q b = b • PathAlgebra.ofPath q 1 := by
    rw [ofPath_smul, mul_one]
  rw [hp, hq, MulOpposite.op_smul, TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul,
    ← envBasis_apply ⟨u₁, v₁, p⟩ ⟨u₂, v₂, q⟩, map_smul, envCoord_envBasis,
    Finsupp.smul_single, smul_eq_mul, mul_one]

lemma env_induction {P : EnvelopingAlgebra k V → Prop}
    (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsingle : ∀ (pq : QPath V × QPath V) (c : k), P (c • envBasis pq))
    (x : EnvelopingAlgebra k V) : P x := by
  have hx : x = envCoord.symm (envCoord x) := (envCoord.symm_apply_apply x).symm
  rw [hx]
  induction (envCoord x) using Finsupp.induction_linear with
  | zero => simpa using h0
  | add f g hf hg => rw [map_add]; exact hadd _ _ hf hg
  | single pq c =>
    have h1 : envCoord.symm (Finsupp.single pq c) = c • envBasis (k := k) (V := V) pq := by
      apply envCoord.injective
      rw [LinearEquiv.apply_symm_apply, map_smul, envCoord_envBasis, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    rw [h1]
    exact hsingle pq c

lemma envBasis_mul_envBasis (p₁ q₁ p₂ q₂ : QPath V) :
    envBasis (k := k) (V := V) (p₁, q₁) * envBasis (p₂, q₂) =
      open Classical in
      if h₁ : p₁.2.1 = p₂.1 then
        if h₂ : q₂.2.1 = q₁.1 then
          envBasis (⟨p₁.1, p₂.2.1, p₁.2.2.comp (pathCastSrc h₁ p₂.2.2)⟩,
                    ⟨q₂.1, q₁.2.1, q₂.2.2.comp (pathCastSrc h₂ q₁.2.2)⟩)
        else 0
      else 0 := by
  classical
  rcases p₁ with ⟨u₁, v₁, p₁⟩
  rcases q₁ with ⟨u₂, v₂, q₁⟩
  rcases p₂ with ⟨u₃, v₃, p₂⟩
  rcases q₂ with ⟨u₄, v₄, q₂⟩
  rw [envBasis_apply, envBasis_apply, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    ofPath_mul_ofPath, ofPath_mul_ofPath]
  by_cases h₁ : v₁ = u₃
  · subst h₁
    by_cases h₂ : v₄ = u₂
    · subst h₂
      simp [envBasis_apply, pathCastSrc]
    · simp [h₂]
  · simp [h₁]

lemma envCoord_mul_idemRight (x : EnvelopingAlgebra k V) (v w : V) (p q : QPath V) :
    envCoord (x * (vertIdem v ⊗ₜ[k] MulOpposite.op (vertIdem w))) (p, q) =
      open Classical in
      if p.2.1 = v ∧ q.1 = w then envCoord x (p, q) else 0 := by
  classical
  induction x using env_induction with
  | h0 => simp
  | hadd x y hx hy =>
    rw [add_mul, map_add, Finsupp.add_apply, map_add, Finsupp.add_apply, hx, hy]
    split_ifs <;> simp
  | hsingle pq c =>
    rcases pq with ⟨p', q'⟩
    rw [smul_mul_assoc, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    have hmul : envBasis (k := k) (V := V) (p', q') *
        (vertIdem v ⊗ₜ[k] MulOpposite.op (vertIdem w)) =
        if p'.2.1 = v ∧ q'.1 = w then envBasis (p', q') else 0 := by
      have hvw : (vertIdem (k := k) v ⊗ₜ[k] MulOpposite.op (vertIdem w)) =
          envBasis (⟨v, v, .nil⟩, ⟨w, w, .nil⟩) := by
        rw [envBasis_apply]; rfl
      rw [hvw, envBasis_mul_envBasis]
      rcases p' with ⟨u₁, v₁, p₁⟩; rcases q' with ⟨u₂, v₂, q₁⟩
      by_cases h₁ : v₁ = v
      · subst h₁
        by_cases h₂ : w = u₂
        · subst h₂; simp [pathCastSrc]
        · have h₂' : u₂ ≠ w := Ne.symm h₂
          simp [h₂, h₂']
      · simp [h₁]
    rw [hmul]
    split_ifs with h1 h2 h2
    · rfl
    · rw [envCoord_envBasis, Finsupp.single_apply]
      have hne : (p', q') ≠ (p, q) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h2 h1
      rw [if_neg hne, smul_zero]
    · rw [map_zero, Finsupp.zero_apply, smul_zero, envCoord_envBasis, Finsupp.single_apply]
      have hne : (p', q') ≠ (p, q) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h1 h2
      rw [if_neg hne, smul_zero]
    · simp

lemma mem_leftIdem_envCoord {v w : V} {x : EnvelopingAlgebra k V}
    (hx : x ∈ LeftIdem (vertIdem (k := k) v ⊗ₜ[k] MulOpposite.op (vertIdem (k := k) w)))
    (p q : QPath V) (hne : envCoord x (p, q) ≠ 0) :
    p.2.1 = v ∧ q.1 = w := by
  classical
  have hsq : (vertIdem (k := k) v ⊗ₜ[k] MulOpposite.op (vertIdem (k := k) w)) *
      (vertIdem (k := k) v ⊗ₜ[k] MulOpposite.op (vertIdem (k := k) w)) =
      (vertIdem (k := k) v ⊗ₜ[k] MulOpposite.op (vertIdem (k := k) w)) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, vertIdem_mul_self (k := k)]
  have heq := (mem_leftIdem_iff hsq x).mp hx
  have hc := congrArg (fun z => envCoord z (p, q)) heq
  rw [envCoord_mul_idemRight (k := k)] at hc
  by_contra h
  rw [if_neg h] at hc
  exact hne hc.symm

omit [Fintype V] in
private lemma path_cons_inj {u x₁ x₂ w : V} {p₁ : Quiver.Path u x₁} {p₂ : Quiver.Path u x₂}
    {b₁ : x₁ ⟶ w} {b₂ : x₂ ⟶ w}
    (h : p₁.cons b₁ = p₂.cons b₂) : x₁ = x₂ ∧ p₁ ≍ p₂ ∧ b₁ ≍ b₂ := by
  cases h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩

omit [Fintype V] in
private lemma qpath_cons_eq {v₁ v₂ x w : V} {q₁ : Quiver.Path v₁ x} {q₂ : Quiver.Path v₂ x}
    (hq : (⟨v₁, x, q₁⟩ : QPath V) = ⟨v₂, x, q₂⟩) (b : x ⟶ w) :
    (⟨v₁, w, q₁.cons b⟩ : QPath V) = ⟨v₂, w, q₂.cons b⟩ := by
  have hv : v₁ = v₂ := congrArg Sigma.fst hq
  subst hv
  have hq' : q₁ = q₂ := by
    have h1 := Sigma.mk.inj_iff.mp hq
    have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
    exact eq_of_heq h2.2
  subst hq'; rfl

omit [Fintype V] in
lemma path_first_arrow_unique {u v₁ v₂ w : V}
    {a₁ : u ⟶ v₁} {a₂ : u ⟶ v₂} {q₁ : Quiver.Path v₁ w} {q₂ : Quiver.Path v₂ w}
    (h : a₁.toPath.comp q₁ = a₂.toPath.comp q₂) :
    (⟨u, v₁, a₁⟩ : QArrow V) = ⟨u, v₂, a₂⟩ ∧ (⟨v₁, w, q₁⟩ : QPath V) = ⟨v₂, w, q₂⟩ := by
  induction q₁ with
  | nil =>
    cases q₂ with
    | nil =>
      obtain ⟨_, _, ha⟩ := path_cons_inj h
      exact ⟨by rw [eq_of_heq ha], rfl⟩
    | cons q₂' b₂ =>
      have hlen := congrArg Quiver.Path.length h
      simp at hlen
  | cons q₁' b₁ ih =>
    cases q₂ with
    | nil =>
      have hlen := congrArg Quiver.Path.length h
      simp at hlen
    | cons q₂' b₂ =>
      simp only [Quiver.Path.comp_cons] at h
      obtain ⟨rfl, hp, hb⟩ := path_cons_inj h
      obtain ⟨ha, hq⟩ := ih (eq_of_heq hp)
      rw [eq_of_heq hb]
      exact ⟨ha, qpath_cons_eq hq b₂⟩

lemma envCoord_mul_dTgt_nil (x : EnvelopingAlgebra k V) (α : QArrow V) (u : V) (q : QPath V) :
    envCoord (x * dTgt α) (⟨u, u, .nil⟩, q) = 0 := by
  classical
  induction x using env_induction with
  | h0 => simp
  | hadd x y hx hy => rw [add_mul, map_add, Finsupp.add_apply, hx, hy, add_zero]
  | hsingle pq c =>
    rcases pq with ⟨p', q'⟩
    rw [smul_mul_assoc, map_smul, Finsupp.smul_apply]
    have hd : dTgt (k := k) α = envBasis (⟨α.1, α.2.1, α.2.2.toPath⟩, ⟨α.2.1, α.2.1, .nil⟩) := by
      rw [envBasis_apply]; rfl
    rw [hd, envBasis_mul_envBasis]
    split_ifs with h₁ h₂
    · rw [envCoord_envBasis, Finsupp.single_apply]
      have hne : (⟨p'.1, α.2.1, p'.2.2.comp (pathCastSrc h₁ α.2.2.toPath)⟩ : QPath V) ≠ ⟨u, u, .nil⟩ := by
        intro heq
        have hlen := congrArg (fun r : QPath V => r.2.2.length) heq
        rcases p' with ⟨u', v', p'⟩
        dsimp at h₁ hlen; subst h₁
        simp [pathCastSrc] at hlen
      simp [hne]
    · simp
    · simp

lemma envCoord_mul_dTgt_cons (x : EnvelopingAlgebra k V) (α : QArrow V)
    {u b c : V} (p' : Quiver.Path u b) (e : b ⟶ c) (q : QPath V) :
    envCoord (x * dTgt α) (⟨u, c, p'.cons e⟩, q) =
      open Classical in
      if (⟨b, c, e⟩ : QArrow V) = α ∧ q.1 = α.2.1 then envCoord x (⟨u, b, p'⟩, q) else 0 := by
  classical
  induction x using env_induction with
  | h0 => simp
  | hadd x y hx hy =>
    rw [add_mul, map_add, Finsupp.add_apply, map_add, Finsupp.add_apply, hx, hy]
    split_ifs <;> simp
  | hsingle pq c₀ =>
    rcases pq with ⟨p₁, q₁⟩
    rw [smul_mul_assoc, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    have hd : dTgt (k := k) α = envBasis (⟨α.1, α.2.1, α.2.2.toPath⟩, ⟨α.2.1, α.2.1, .nil⟩) := by
      rw [envBasis_apply]; rfl
    rw [hd, envBasis_mul_envBasis]
    rcases α with ⟨i, j, a⟩
    rcases p₁ with ⟨u₁, v₁, p₁⟩
    rcases q₁ with ⟨u₂, v₂, q₁⟩
    by_cases h₁ : v₁ = i
    · subst v₁
      by_cases h₂ : j = u₂
      · subst u₂
        simp only [↓reduceDIte, envCoord_envBasis, Finsupp.single_apply, pathCastSrc, Quiver.Path.nil_comp]
        by_cases hcond : (⟨b, c, e⟩ : QArrow V) = ⟨i, j, a⟩ ∧ q.1 = j
        · rw [if_pos hcond]
          rcases hcond with ⟨ha, _⟩
          have hb : b = i := congrArg Sigma.fst ha
          have hc : c = j := congrArg (fun z => z.2.1) ha
          subst b; subst c
          have he : e = a := by
            have h1' := Sigma.mk.inj_iff.mp ha
            have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
            exact eq_of_heq h2'.2
          subst e
          have hiff : ((⟨u₁, j, p₁.comp a.toPath⟩ : QPath V), (⟨j, v₂, q₁⟩ : QPath V)) =
              (⟨u, j, p'.cons a⟩, q) ↔
              ((⟨u₁, i, p₁⟩ : QPath V), (⟨j, v₂, q₁⟩ : QPath V)) = (⟨u, i, p'⟩, q) := by
            simp only [Prod.mk.injEq, and_congr_left_iff]
            intro _
            constructor
            · intro hp
              have hu : u₁ = u := congrArg Sigma.fst hp
              subst u₁
              have h1' := Sigma.mk.inj_iff.mp hp
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              have h3' : p₁.cons a = p'.cons a := eq_of_heq h2'.2
              obtain ⟨_, hp', _⟩ := path_cons_inj h3'
              rw [eq_of_heq hp']
            · intro hp
              have hu : u₁ = u := congrArg Sigma.fst hp
              subst u₁
              have h1' := Sigma.mk.inj_iff.mp hp
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              have h3' : p₁ = p' := eq_of_heq h2'.2
              subst h3'; rfl
          by_cases hEq : ((⟨u₁, i, p₁⟩ : QPath V), (⟨j, v₂, q₁⟩ : QPath V)) = (⟨u, i, p'⟩, q)
          · rw [if_pos (hiff.mpr hEq), if_pos hEq]
          · rw [if_neg (fun hh => hEq (hiff.mp hh)), if_neg hEq]
        · rw [if_neg hcond]
          have hne : ((⟨u₁, j, p₁.comp a.toPath⟩ : QPath V), (⟨j, v₂, q₁⟩ : QPath V)) ≠
              (⟨u, c, p'.cons e⟩, q) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨hp, hq⟩
            have hu : u₁ = u := congrArg Sigma.fst hp
            have hc : j = c := congrArg (fun z => z.2.1) hp
            subst hu; subst hc
            have h1' := Sigma.mk.inj_iff.mp hp
            have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
            have h3' : p₁.cons a = p'.cons e := eq_of_heq h2'.2
            obtain ⟨rfl, _, ha⟩ := path_cons_inj h3'
            rw [eq_of_heq ha] at hcond
            exact hcond ⟨rfl, (congrArg Sigma.fst hq).symm⟩
          rw [if_neg hne, smul_zero]
      · simp only [↓reduceDIte, h₂, map_zero, Finsupp.zero_apply, smul_zero]
        split_ifs with hcond
        · rw [envCoord_envBasis, Finsupp.single_apply]
          have hne : ((⟨u₁, i, p₁⟩ : QPath V), (⟨u₂, v₂, q₁⟩ : QPath V)) ≠ (⟨u, b, p'⟩, q) := by
            intro heq
            have hq := (Prod.mk.inj heq).2
            exact h₂ (hcond.2.symm.trans (congrArg Sigma.fst hq).symm)
          rw [if_neg hne, smul_zero]
        · rfl
    · simp only [h₁, ↓reduceDIte, map_zero, Finsupp.zero_apply, smul_zero]
      split_ifs with hcond
      · rw [envCoord_envBasis, Finsupp.single_apply]
        have hne : ((⟨u₁, v₁, p₁⟩ : QPath V), (⟨u₂, v₂, q₁⟩ : QPath V)) ≠ (⟨u, b, p'⟩, q) := by
          intro heq
          have hp := (Prod.mk.inj heq).1
          have hb : b = i := congrArg Sigma.fst hcond.1
          exact h₁ ((congrArg (fun z => z.2.1) hp).trans hb)
        rw [if_neg hne, smul_zero]
      · rfl

lemma envCoord_mul_dSrc_comp (x : EnvelopingAlgebra k V) (α : QArrow V)
    (p : QPath V) {u v w : V} (e : u ⟶ v) (q' : Quiver.Path v w) :
    envCoord (x * dSrc α) (p, ⟨u, w, e.toPath.comp q'⟩) =
      open Classical in
      if (⟨u, v, e⟩ : QArrow V) = α ∧ p.2.1 = α.1 then envCoord x (p, ⟨v, w, q'⟩) else 0 := by
  classical
  induction x using env_induction with
  | h0 => simp
  | hadd x y hx hy =>
    rw [add_mul, map_add, Finsupp.add_apply, map_add, Finsupp.add_apply, hx, hy]
    split_ifs <;> simp
  | hsingle pq c₀ =>
    rcases pq with ⟨p₁, q₁⟩
    rw [smul_mul_assoc, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    have hd : dSrc (k := k) α = envBasis (⟨α.1, α.1, .nil⟩, ⟨α.1, α.2.1, α.2.2.toPath⟩) := by
      rw [envBasis_apply]; rfl
    rw [hd, envBasis_mul_envBasis]
    rcases α with ⟨i, j, a⟩
    rcases p₁ with ⟨u₁, v₁, p₁⟩
    rcases q₁ with ⟨u₂, v₂, q₁⟩
    by_cases h₁ : v₁ = i
    · subst v₁
      by_cases h₂ : j = u₂
      · subst u₂
        simp only [↓reduceDIte, envCoord_envBasis, Finsupp.single_apply, pathCastSrc, Quiver.Path.comp_nil]
        by_cases hcond : (⟨u, v, e⟩ : QArrow V) = ⟨i, j, a⟩ ∧ p.2.1 = i
        · rw [if_pos hcond]
          rcases hcond with ⟨ha, _⟩
          have hu : u = i := congrArg Sigma.fst ha
          have hv : v = j := congrArg (fun z => z.2.1) ha
          subst hu; subst hv
          have he : e = a := by
            have h1' := Sigma.mk.inj_iff.mp ha
            have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
            exact eq_of_heq h2'.2
          subst he
          have hiff : ((⟨u₁, u, p₁⟩ : QPath V), (⟨u, v₂, e.toPath.comp q₁⟩ : QPath V)) =
              (p, ⟨u, w, e.toPath.comp q'⟩) ↔
              ((⟨u₁, u, p₁⟩ : QPath V), (⟨v, v₂, q₁⟩ : QPath V)) = (p, ⟨v, w, q'⟩) := by
            simp only [Prod.mk.injEq, and_congr_right_iff]
            intro _
            constructor
            · intro hq
              have hw : v₂ = w := congrArg (fun z => z.2.1) hq
              subst hw
              have h1' := Sigma.mk.inj_iff.mp hq
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              exact (path_first_arrow_unique (eq_of_heq h2'.2)).2
            · intro hq
              have hw : v₂ = w := congrArg (fun z => z.2.1) hq
              subst hw
              have h1' := Sigma.mk.inj_iff.mp hq
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              have h3' : q₁ = q' := eq_of_heq h2'.2
              subst h3'; rfl
          by_cases hEq : ((⟨u₁, u, p₁⟩ : QPath V), (⟨v, v₂, q₁⟩ : QPath V)) = (p, ⟨v, w, q'⟩)
          · rw [if_pos (hiff.mpr hEq), if_pos hEq]
          · rw [if_neg (fun hh => hEq (hiff.mp hh)), if_neg hEq]
        · rw [if_neg hcond]
          have hne : ((⟨u₁, i, p₁⟩ : QPath V), (⟨i, v₂, a.toPath.comp q₁⟩ : QPath V)) ≠
              (p, ⟨u, w, e.toPath.comp q'⟩) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨hp, hq⟩
            have hu : i = u := congrArg Sigma.fst hq
            have hw : v₂ = w := congrArg (fun z => z.2.1) hq
            subst hu; subst hw
            have h1' := Sigma.mk.inj_iff.mp hq
            have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
            have ⟨ha, _⟩ := path_first_arrow_unique (eq_of_heq h2'.2)
            exact hcond ⟨ha.symm, (congrArg (fun z => z.2.1) hp).symm⟩
          rw [if_neg hne, smul_zero]
      · simp only [↓reduceDIte, h₂, map_zero, Finsupp.zero_apply, smul_zero]
        split_ifs with hcond
        · rw [envCoord_envBasis, Finsupp.single_apply]
          have hne : ((⟨u₁, i, p₁⟩ : QPath V), (⟨u₂, v₂, q₁⟩ : QPath V)) ≠ (p, ⟨v, w, q'⟩) := by
            intro heq
            have hq := (Prod.mk.inj heq).2
            have hv : v = j := congrArg (fun z => z.2.1) hcond.1
            exact h₂ (hv.symm.trans (congrArg Sigma.fst hq).symm)
          rw [if_neg hne, smul_zero]
        · rfl
    · simp only [h₁, ↓reduceDIte, map_zero, Finsupp.zero_apply, smul_zero]
      split_ifs with hcond
      · rw [envCoord_envBasis, Finsupp.single_apply]
        have hne : ((⟨u₁, v₁, p₁⟩ : QPath V), (⟨u₂, v₂, q₁⟩ : QPath V)) ≠ (p, ⟨v, w, q'⟩) := by
          intro heq
          have hp := (Prod.mk.inj heq).1
          exact h₁ ((congrArg (fun z => z.2.1) hp).trans hcond.2)
        rw [if_neg hne, smul_zero]
      · rfl

lemma canonDelta_injective [∀ u v : V, Fintype (u ⟶ v)] :
    Function.Injective (canonDelta (k := k) (V := V)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hzero : ∀ (n : ℕ) (α : QArrow V) (p q : QPath V),
      p.2.2.length = n → envCoord (y α).1 (p, q) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro α p q hlen
      by_cases hmem : p.2.1 = α.1 ∧ q.1 = α.2.1
      · rcases α with ⟨i, j, a⟩
        rcases p with ⟨u, v_p, p₀⟩
        rcases q with ⟨u_q, w, q₀⟩
        dsimp at hmem hlen
        rcases hmem with ⟨hv, hu⟩
        subst v_p; subst u_q
        have hyi : (canonDelta y i).1 = 0 := congrArg (fun z => (z i).1) hy
        have hc := congrArg (fun z => envCoord z (⟨u, i, p₀⟩, ⟨i, w, a.toPath.comp q₀⟩)) hyi
        change envCoord ((∑ β : QArrow V, if β.2.1 = i then (y β).1 * dTgt β else 0) -
            (∑ β : QArrow V, if β.1 = i then (y β).1 * dSrc β else 0))
            (⟨u, i, p₀⟩, ⟨i, w, a.toPath.comp q₀⟩) = 0 at hc
        rw [map_sub, Finsupp.sub_apply, map_sum, map_sum,
          Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hc
        have hsum1 : (∑ β : QArrow V, envCoord (if β.2.1 = i then (y β).1 * dTgt β else 0)
            (⟨u, i, p₀⟩, ⟨i, w, a.toPath.comp q₀⟩)) = 0 := by
          refine Finset.sum_eq_zero fun β _ => ?_
          split_ifs with hβ
          · cases p₀ with
            | nil => exact envCoord_mul_dTgt_nil _ _ _ _
            | @cons b _ p' e =>
              rw [envCoord_mul_dTgt_cons]
              split_ifs
              · exact ih p'.length (by simp [← hlen]) β ⟨u, b, p'⟩ ⟨i, w, a.toPath.comp q₀⟩ rfl
              · rfl
          · simp
        have hsum2 : (∑ β : QArrow V, envCoord (if β.1 = i then (y β).1 * dSrc β else 0)
            (⟨u, i, p₀⟩, ⟨i, w, a.toPath.comp q₀⟩)) =
            envCoord (y ⟨i, j, a⟩).1 (⟨u, i, p₀⟩, ⟨j, w, q₀⟩) := by
          rw [Finset.sum_eq_single (⟨i, j, a⟩ : QArrow V)]
          · simp only [↓reduceIte]
            rw [envCoord_mul_dSrc_comp]
            simp
          · intro β _ hne
            split_ifs with hβ
            · rw [envCoord_mul_dSrc_comp]
              simp [Ne.symm hne]
            · simp
          · intro hmem'; exact (hmem' (Finset.mem_univ _)).elim
        rw [hsum1, hsum2, zero_sub, neg_eq_zero] at hc
        exact hc
      · by_contra hne
        exact hmem (mem_leftIdem_envCoord (y α).2 p q hne)
  funext α
  apply Subtype.ext
  apply envCoord.injective
  ext ⟨p, q⟩
  exact hzero p.2.2.length α p q rfl

lemma isSuperfluous_ker_canonDelta [∀ u v : V, Fintype (u ⟶ v)] :
    IsSuperfluous (LinearMap.ker (canonDelta (k := k) (V := V))) := by
  intro N hN
  rw [LinearMap.ker_eq_bot.mpr canonDelta_injective, sup_bot_eq] at hN
  exact hN

/-- Basis element of `CanonP0 k V` supported at vertex `v` with tensor `p ⊗ qᵒᵖ`. -/
noncomputable def e0Elem {u v w : V} (p : Quiver.Path u v) (q : Quiver.Path v w) : CanonP0 k V :=
  open Classical in
  Pi.single v ⟨PathAlgebra.ofPath p 1 ⊗ₜ[k] MulOpposite.op (PathAlgebra.ofPath q 1),
    (mem_leftIdem_iff (idemE0_sq v) _).mpr (by
      simp [idemE0, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        ofPath_mul_vertIdem_same, vertIdem_mul_ofPath_same])⟩

/-- Basis element of `CanonP1 k V` supported at arrow `α : i → j` with tensor `p ⊗ qᵒᵖ`. -/
noncomputable def e1Elem {u i j w : V} (a : i ⟶ j)
    (p : Quiver.Path u i) (q : Quiver.Path j w) : CanonP1 k V :=
  open Classical in
  Pi.single (⟨i, j, a⟩ : QArrow V)
    ⟨PathAlgebra.ofPath p 1 ⊗ₜ[k] MulOpposite.op (PathAlgebra.ofPath q 1),
      (mem_leftIdem_iff (idemE1_sq ⟨i, j, a⟩) _).mpr (by
        simp [idemE1, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          ofPath_mul_vertIdem_same, vertIdem_mul_ofPath_same])⟩

lemma canonDelta_e1Elem [∀ u v : V, Fintype (u ⟶ v)] {u i j w : V} (a : i ⟶ j)
    (p : Quiver.Path u i) (q : Quiver.Path j w) :
    canonDelta (k := k) (e1Elem a p q) =
      e0Elem (p.cons a) q - e0Elem p (a.toPath.comp q) := by
  classical
  funext v
  apply Subtype.ext
  change (∑ β : QArrow V, if β.2.1 = v then (e1Elem a p q β).1 * dTgt β else 0) -
    (∑ β : QArrow V, if β.1 = v then (e1Elem a p q β).1 * dSrc β else 0) =
    (e0Elem (k := k) (p.cons a) q v).1 - (e0Elem (k := k) p (a.toPath.comp q) v).1
  congr 1
  · rw [Finset.sum_eq_single (⟨i, j, a⟩ : QArrow V)]
    · dsimp [e1Elem, e0Elem]
      simp only [Pi.single_eq_same]
      split_ifs with hv
      · subst hv
        simp only [Pi.single_eq_same]
        rw [dTgt, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, arrowElem,
          ofPath_mul_same, vertIdem_mul_ofPath_same, mul_one]
        rfl
      · rw [Pi.single_eq_of_ne (Ne.symm hv)]; rfl
    · intro β _ hne
      dsimp [e1Elem]
      rw [Pi.single_eq_of_ne hne]
      simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single (⟨i, j, a⟩ : QArrow V)]
    · dsimp [e1Elem, e0Elem]
      simp only [Pi.single_eq_same]
      split_ifs with hv
      · subst hv
        simp only [Pi.single_eq_same]
        rw [dSrc, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, arrowElem,
          ofPath_mul_vertIdem_same, ofPath_mul_same, mul_one]
      · rw [Pi.single_eq_of_ne (Ne.symm hv)]; rfl
    · intro β _ hne
      dsimp [e1Elem]
      rw [Pi.single_eq_of_ne hne]
      simp
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma e0Elem_sub_nil_mem_range [∀ u v : V, Fintype (u ⟶ v)] {u v w : V}
    (p : Quiver.Path u v) (q : Quiver.Path v w) :
    e0Elem (k := k) p q - e0Elem Quiver.Path.nil (p.comp q) ∈
      LinearMap.range (canonDelta (k := k) (V := V)) := by
  induction p with
  | nil => simp
  | @cons b c p' a ih =>
    have hstep : e0Elem (k := k) (p'.cons a) q - e0Elem p' (a.toPath.comp q) ∈
        LinearMap.range (canonDelta (k := k) (V := V)) :=
      ⟨e1Elem a p' q, canonDelta_e1Elem a p' q⟩
    have hih := ih (a.toPath.comp q)
    have hcomp : p'.comp (a.toPath.comp q) = (p'.cons a).comp q := by
      rw [← Quiver.Path.comp_assoc]; rfl
    rw [hcomp] at hih
    have hadd := Submodule.add_mem _ hstep hih
    simpa [sub_add_sub_cancel] using hadd

lemma canonMu_e0Elem {u v w : V} (p : Quiver.Path u v) (q : Quiver.Path v w) :
    canonMu (k := k) (e0Elem p q) = PathAlgebra.ofPath (p.comp q) 1 := by
  classical
  change ∑ x : V, (e0Elem (k := k) p q x).1 • (1 : PathAlgebra k V) = _
  rw [Finset.sum_eq_single v]
  · dsimp [e0Elem]
    rw [Pi.single_eq_same, regularAction_tmul, mul_one, ofPath_mul_same, mul_one]
  · intro x _ hne
    dsimp [e0Elem]
    rw [Pi.single_eq_of_ne hne]
    exact zero_smul (EnvelopingAlgebra k V) (1 : PathAlgebra k V)
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma env_eq_sum_support (x : EnvelopingAlgebra k V) :
    x = ∑ pq ∈ (envCoord x).support, (envCoord x pq) • envBasis (k := k) (V := V) pq := by
  have h := (envBasis (k := k) (V := V)).linearCombination_repr x
  rw [Finsupp.linearCombination_apply] at h
  exact h.symm

lemma ker_canonMu_eq_range_canonDelta [∀ u v : V, Fintype (u ⟶ v)] :
    LinearMap.range (canonDelta (k := k) (V := V)) =
      LinearMap.ker (canonMu (k := k) (V := V)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact canonMu_canonDelta y
  · intro x hx
    have hx_expand : x = ∑ v : V, ∑ pq ∈ (envCoord (x v).1).support,
        (envCoord (x v).1 pq) •
          (if h : pq.1.2.1 = v ∧ pq.2.1 = v then
            e0Elem (k := k) (pathCastTgt h.1 pq.1.2.2) (pathCastSrc h.2.symm pq.2.2.2)
          else 0) := by
      funext v₀
      apply Subtype.ext
      simp only [Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, Submodule.coe_smul_of_tower]
      rw [Finset.sum_eq_single v₀]
      · conv_lhs => rw [env_eq_sum_support (x v₀).1]
        refine Finset.sum_congr rfl fun pq hpq => ?_
        have hmem := mem_leftIdem_envCoord (x v₀).2 pq.1 pq.2 (Finsupp.mem_support_iff.mp hpq)
        rw [dif_pos hmem]
        rcases pq with ⟨⟨u₁, v₁, p₁⟩, ⟨u₂, v₂, q₁⟩⟩
        dsimp at hmem
        rcases hmem with ⟨hv1, hu2⟩
        subst v₁; subst u₂
        change (envCoord (x v₀).1 _) • envBasis (⟨u₁, v₀, p₁⟩, ⟨v₀, v₂, q₁⟩) =
          (envCoord (x v₀).1 _) • (e0Elem (k := k) p₁ q₁ v₀).1
        dsimp [e0Elem]
        rw [Pi.single_eq_same, envBasis_apply]
      · intro v _ hne
        refine Finset.sum_eq_zero fun pq _ => ?_
        split_ifs with h
        · dsimp [e0Elem]; rw [Pi.single_eq_of_ne (Ne.symm hne)]; simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    let x₀ : CanonP0 k V := ∑ v : V, ∑ pq ∈ (envCoord (x v).1).support,
      (envCoord (x v).1 pq) •
        (if h : pq.1.2.1 = v ∧ pq.2.1 = v then
          e0Elem (k := k) Quiver.Path.nil
            ((pathCastTgt h.1 pq.1.2.2).comp (pathCastSrc h.2.symm pq.2.2.2))
        else 0)
    have hdiff : x - x₀ ∈ LinearMap.range (canonDelta (k := k) (V := V)) := by
      have hx' : x - x₀ = (∑ v : V, ∑ pq ∈ (envCoord (x v).1).support,
          (envCoord (x v).1 pq) •
            (if h : pq.1.2.1 = v ∧ pq.2.1 = v then
              e0Elem (k := k) (pathCastTgt h.1 pq.1.2.2) (pathCastSrc h.2.symm pq.2.2.2)
            else 0)) - x₀ := congrArg (· - x₀) hx_expand
      rw [hx']
      dsimp [x₀]
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun v _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun pq _ => ?_
      have hsmul_sub : ∀ (c : k) (a b : CanonP0 k V), c • a - c • b = c • (a - b) := by
        intro c a b; funext w; apply Subtype.ext
        exact (smul_sub c (a w).1 (b w).1).symm
      rw [hsmul_sub]
      have hsmul : ∀ (c : k) (z : CanonP0 k V),
          z ∈ LinearMap.range (canonDelta (k := k) (V := V)) →
          c • z ∈ LinearMap.range (canonDelta (k := k) (V := V)) := by
        intro c z hz
        have : c • z = algebraMap k (EnvelopingAlgebra k V) c • z := by
          funext w; apply Subtype.ext
          change c • (z w).1 = algebraMap k (EnvelopingAlgebra k V) c * (z w).1
          exact Algebra.smul_def c (z w).1
        rw [this]
        exact Submodule.smul_mem _ _ hz
      apply hsmul
      split_ifs with h
      · exact e0Elem_sub_nil_mem_range _ _
      · simp
    have hx₀_ker : canonMu x₀ = 0 := by
      have hmu_diff : canonMu (x - x₀) = 0 := by
        obtain ⟨y, hy⟩ := hdiff
        rw [← hy]
        exact canonMu_canonDelta y
      rw [map_sub, LinearMap.mem_ker.mp hx, zero_sub, neg_eq_zero] at hmu_diff
      exact hmu_diff
    have hx₀_eq : x₀ = ∑ v : V, ∑ pq ∈ (envCoord (x v).1).support,
        (envCoord (x v).1 pq) •
          (if h : pq.1.2.1 = v ∧ pq.2.1 = v then
            e0Elem (k := k) Quiver.Path.nil
              ((pathCastTgt h.1 pq.1.2.2).comp (pathCastSrc h.2.symm pq.2.2.2))
          else 0) := rfl
    have hmu_x₀ : ∀ (u w : V) (r : Quiver.Path u w),
        envCoord (x₀ u).1 (⟨u, u, .nil⟩, ⟨u, w, r⟩) = (canonMu x₀).toFinsupp ⟨u, w, r⟩ := by
      intro u w r
      have hcoord_e0 : ∀ {u' w' : V} (r' : Quiver.Path u' w'),
          envCoord (e0Elem (k := k) Quiver.Path.nil r' u).1 (⟨u, u, .nil⟩, ⟨u, w, r⟩) =
            (canonMu (e0Elem (k := k) Quiver.Path.nil r')).toFinsupp ⟨u, w, r⟩ := by
        intro u' w' r'
        rw [canonMu_e0Elem, Quiver.Path.nil_comp]
        change _ = (Finsupp.single (⟨u', w', r'⟩ : QPath V) (1 : k)) ⟨u, w, r⟩
        by_cases hu : u' = u
        · subst hu
          dsimp [e0Elem]
          rw [Pi.single_eq_same, envCoord_tmul_ofPath, mul_one, Finsupp.single_apply,
            Finsupp.single_apply]
          simp
        · dsimp [e0Elem]
          rw [Pi.single_eq_of_ne (Ne.symm hu)]
          simp only [ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply, Finsupp.single_apply]
          have hne : (⟨u', w', r'⟩ : QPath V) ≠ ⟨u, w, r⟩ := fun heq => hu (congrArg Sigma.fst heq)
          rw [if_neg hne]
      conv_lhs => rw [hx₀_eq]
      conv_rhs => rw [hx₀_eq]
      simp only [Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, Submodule.coe_smul_of_tower,
        map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply]
      have hmu_smul : ∀ (c : k) (z : CanonP0 k V), canonMu (c • z) = c • canonMu z := by
        intro c z
        have h1 : c • z = algebraMap k (EnvelopingAlgebra k V) c • z := by
          funext a; apply Subtype.ext
          change c • (z a).1 = algebraMap k (EnvelopingAlgebra k V) c * (z a).1
          exact Algebra.smul_def c (z a).1
        rw [h1, LinearMap.map_smul]
        change (regularAction k V (algebraMap k (EnvelopingAlgebra k V) c)) (canonMu z) = _
        rw [AlgHom.commutes]; rfl
      have hsum_toF : ∀ {ι : Type} (s : Finset ι) (f : ι → PathAlgebra k V),
          (∑ i ∈ s, f i).toFinsupp ⟨u, w, r⟩ = ∑ i ∈ s, (f i).toFinsupp ⟨u, w, r⟩ := by
        intro ι s f
        change pathAlgebraEquivFinsupp (∑ i ∈ s, f i) ⟨u, w, r⟩ = _
        rw [map_sum, Finsupp.finsetSum_apply]
        rfl
      rw [hsum_toF]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hsum_toF]
      refine Finset.sum_congr rfl fun pq _ => ?_
      rw [hmu_smul]
      change (envCoord (x v).1 pq) * _ = (envCoord (x v).1 pq) * _
      congr 1
      split_ifs with h
      · exact hcoord_e0 _
      · simp; rfl
    have hx₀_zero : x₀ = 0 := by
      funext u
      apply Subtype.ext
      apply envCoord.injective
      ext ⟨p, q⟩
      change envCoord (x₀ u).1 (p, q) = envCoord 0 (p, q)
      rw [map_zero, Finsupp.zero_apply]
      by_cases hp : p = ⟨u, u, .nil⟩ ∧ q.1 = u
      · rcases hp with ⟨rfl, hq1⟩
        rcases q with ⟨u', w, r⟩
        dsimp at hq1; subst hq1
        rw [hmu_x₀, hx₀_ker]; rfl
      · conv_lhs => rw [hx₀_eq]
        simp only [Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, Submodule.coe_smul_of_tower,
          map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply]
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun pq _ => ?_
        split_ifs with h
        · by_cases hu : pq.1.1 = u
          · dsimp [e0Elem]
            subst hu
            rw [Pi.single_eq_same, envCoord_tmul_ofPath, mul_one, Finsupp.single_apply]
            have hne : ((⟨pq.1.1, pq.1.1, .nil⟩ : QPath V),
                (⟨pq.1.1, pq.2.2.1,
                  (pathCastTgt h.1 pq.1.2.2).comp (pathCastSrc h.2.symm pq.2.2.2)⟩ : QPath V)) ≠ (p, q) := by
              intro heq
              rcases Prod.mk.inj heq with ⟨hp', hq'⟩
              exact hp ⟨hp'.symm, (congrArg Sigma.fst hq').symm⟩
            rw [if_neg hne, mul_zero]
          · dsimp [e0Elem]
            rw [Pi.single_eq_of_ne (Ne.symm hu)]
            simp
        · simp
    rw [hx₀_zero, sub_zero] at hdiff
    exact hdiff

/-! ### Superfluousness of `ker canonMu` -/

/-- Elements of `EnvelopingAlgebra k V` supported on path pairs of total length `≥ m`. -/
def envLenPred (m : ℕ) (r : EnvelopingAlgebra k V) : Prop :=
  ∀ p q : QPath V, envCoord r (p, q) ≠ 0 → m ≤ p.2.2.length + q.2.2.length

lemma envLenPred_mul {m n : ℕ} {r s : EnvelopingAlgebra k V}
    (hr : envLenPred m r) (hs : envLenPred n s) :
    envLenPred (m + n) (r * s) := by
  classical
  intro p q hne
  by_contra hlt
  apply hne
  rw [env_eq_sum_support r, env_eq_sum_support s, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Finset.sum_eq_zero fun pq₁ h₁ => Finset.sum_eq_zero fun pq₂ h₂ => ?_
  have hm := hr pq₁.1 pq₁.2 (Finsupp.mem_support_iff.mp h₁)
  have hn := hs pq₂.1 pq₂.2 (Finsupp.mem_support_iff.mp h₂)
  rw [envBasis_mul_envBasis]
  split_ifs with ha hb
  · rw [envCoord_envBasis, Finsupp.single_apply]
    have hneq : (⟨pq₁.1.1, pq₂.1.2.1, pq₁.1.2.2.comp (pathCastSrc ha pq₂.1.2.2)⟩,
        ⟨pq₂.2.1, pq₁.2.2.1, pq₂.2.2.2.comp (pathCastSrc hb pq₁.2.2.2)⟩) ≠ (p, q) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨hp', hq'⟩
      have lp := congrArg (fun z : QPath V => z.2.2.length) hp'
      have lq := congrArg (fun z : QPath V => z.2.2.length) hq'
      rcases pq₁ with ⟨⟨_, _, p₁⟩, ⟨_, _, q₁⟩⟩
      rcases pq₂ with ⟨⟨_, _, p₂⟩, ⟨_, _, q₂⟩⟩
      dsimp at ha hb hm hn lp lq
      subst ha; subst hb
      simp only [pathCastSrc, Quiver.Path.length_comp] at lp lq
      omega
    rw [if_neg hneq, smul_zero, smul_zero]
  · simp
  · simp

/-- Submodule of `CanonP0 k V` of elements supported on path pairs of total length `≥ m`. -/
def canonP0LenSub (m : ℕ) : Submodule (EnvelopingAlgebra k V) (CanonP0 k V) where
  carrier := {x | ∀ v : V, envLenPred m (x v).1}
  zero_mem' := fun v p q h => by simp at h
  add_mem' := fun {x y} hx hy v p q hne => by
    change envCoord ((x v).1 + (y v).1) (p, q) ≠ 0 at hne
    rw [map_add, Finsupp.add_apply] at hne
    by_cases h1 : envCoord (x v).1 (p, q) = 0
    · rw [h1, zero_add] at hne; exact hy v p q hne
    · exact hx v p q h1
  smul_mem' := fun r {x} hx v => by
    have h0 : envLenPred 0 r := fun _ _ _ => Nat.zero_le _
    simpa [Nat.zero_add] using envLenPred_mul h0 (hx v)

lemma range_canonDelta_le_lenSub1 [∀ u v : V, Fintype (u ⟶ v)] :
    LinearMap.range (canonDelta (k := k) (V := V)) ≤ canonP0LenSub 1 := by
  classical
  rintro _ ⟨y, rfl⟩ v p q hne
  change envCoord ((∑ α : QArrow V, if α.2.1 = v then (y α).1 * dTgt α else 0) -
      (∑ α : QArrow V, if α.1 = v then (y α).1 * dSrc α else 0)) (p, q) ≠ 0 at hne
  have h1 : ∀ α : QArrow V, envLenPred 1 ((y α).1 * dTgt α) := by
    intro α
    have hd : envLenPred 1 (dTgt (k := k) α) := by
      intro p' q' h'
      rw [dTgt, arrowElem, vertIdem, envCoord_tmul_ofPath, mul_one, Finsupp.single_apply] at h'
      have heq : (⟨α.1, α.2.1, α.2.2.toPath⟩, ⟨α.2.1, α.2.1, .nil⟩) = (p', q') := by
        by_contra hc; rw [if_neg hc] at h'; exact h' rfl
      rcases Prod.mk.inj heq with ⟨hp', _⟩
      have lp := congrArg (fun z : QPath V => z.2.2.length) hp'
      dsimp at lp; simp [← lp]
    simpa [Nat.zero_add] using envLenPred_mul (fun _ _ _ => Nat.zero_le _) hd
  have h2 : ∀ α : QArrow V, envLenPred 1 ((y α).1 * dSrc α) := by
    intro α
    have hd : envLenPred 1 (dSrc (k := k) α) := by
      intro p' q' h'
      rw [dSrc, arrowElem, vertIdem, envCoord_tmul_ofPath, mul_one, Finsupp.single_apply] at h'
      have heq : (⟨α.1, α.1, .nil⟩, ⟨α.1, α.2.1, α.2.2.toPath⟩) = (p', q') := by
        by_contra hc; rw [if_neg hc] at h'; exact h' rfl
      rcases Prod.mk.inj heq with ⟨_, hq'⟩
      have lq := congrArg (fun z : QPath V => z.2.2.length) hq'
      dsimp at lq; simp [← lq]
    simpa [Nat.zero_add] using envLenPred_mul (fun _ _ _ => Nat.zero_le _) hd
  -- Sum and difference preserve `envLenPred 1`.
  have hsub : envLenPred 1
      ((∑ α : QArrow V, if α.2.1 = v then (y α).1 * dTgt α else 0) -
       (∑ α : QArrow V, if α.1 = v then (y α).1 * dSrc α else 0)) := by
    intro p' q' h'
    by_contra hlt
    apply h'
    rw [map_sub, Finsupp.sub_apply, map_sum, map_sum,
      Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    have z1 : (∑ α : QArrow V, envCoord (if α.2.1 = v then (y α).1 * dTgt α else 0) (p', q')) = 0 :=
      Finset.sum_eq_zero fun α _ => by
        split_ifs
        · by_contra hz; exact hlt (h1 α p' q' hz)
        · simp
    have z2 : (∑ α : QArrow V, envCoord (if α.1 = v then (y α).1 * dSrc α else 0) (p', q')) = 0 :=
      Finset.sum_eq_zero fun α _ => by
        split_ifs
        · by_contra hz; exact hlt (h2 α p' q' hz)
        · simp
    rw [z1, z2, sub_self]
  exact hsub p q hne

lemma canonP0LenSub_eq_bot (hacyc : IsAcyclic V) :
    canonP0LenSub (k := k) (V := V) (2 * Fintype.card V) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  change x = 0
  funext v
  apply Subtype.ext
  apply envCoord.injective
  ext ⟨p, q⟩
  change envCoord (x v).1 (p, q) = envCoord 0 (p, q)
  rw [map_zero, Finsupp.zero_apply]
  by_contra hne
  have hm := hx v p q hne
  have hlp := path_length_lt_card hacyc p.2.2
  have hlq := path_length_lt_card hacyc q.2.2
  omega

lemma isSuperfluous_ker_canonMu [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) :
    IsSuperfluous (LinearMap.ker (canonMu (k := k) (V := V))) := by
  classical
  intro N hN
  have hker_le : LinearMap.ker (canonMu (k := k) (V := V)) ≤ canonP0LenSub 1 := by
    rw [← ker_canonMu_eq_range_canonDelta]
    exact range_canonDelta_le_lenSub1
  have hstep : ∀ m : ℕ, N ⊔ canonP0LenSub m = ⊤ → N ⊔ canonP0LenSub (m + 1) = ⊤ := by
    intro m hm
    rw [eq_top_iff, ← hm]
    refine sup_le le_sup_left ?_
    intro x hx
    have hx_eq : x = ∑ v : V, ∑ pq ∈ (envCoord (x v).1).support,
        (envCoord (x v).1 pq • envBasis (k := k) (V := V) pq) •
          e0Elem (k := k) (Quiver.Path.nil : Quiver.Path v v) Quiver.Path.nil := by
      funext v₀
      apply Subtype.ext
      simp only [Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, Submodule.coe_smul]
      rw [Finset.sum_eq_single v₀]
      · conv_lhs => rw [env_eq_sum_support (x v₀).1]
        refine Finset.sum_congr rfl fun pq hpq => ?_
        have hmem := mem_leftIdem_envCoord (x v₀).2 pq.1 pq.2 (Finsupp.mem_support_iff.mp hpq)
        change envCoord (x v₀).1 pq • envBasis (k := k) (V := V) pq =
            (envCoord (x v₀).1 pq • envBasis (k := k) (V := V) pq) *
              (e0Elem (k := k) Quiver.Path.nil Quiver.Path.nil v₀).1
        symm
        dsimp [e0Elem]
        rw [Pi.single_eq_same, smul_mul_assoc]
        congr 1
        change envBasis (k := k) (V := V) pq *
            (PathAlgebra.ofPath (Quiver.Path.nil : Quiver.Path v₀ v₀) (1 : k) ⊗ₜ[k]
              MulOpposite.op (PathAlgebra.ofPath (Quiver.Path.nil : Quiver.Path v₀ v₀) 1)) =
          envBasis (k := k) (V := V) pq
        have hvw : (PathAlgebra.ofPath (Quiver.Path.nil : Quiver.Path v₀ v₀) (1 : k) ⊗ₜ[k]
            MulOpposite.op (PathAlgebra.ofPath (Quiver.Path.nil : Quiver.Path v₀ v₀) 1)) =
            envBasis (⟨v₀, v₀, .nil⟩, ⟨v₀, v₀, .nil⟩) := by
          rw [envBasis_apply]
        rw [hvw, envBasis_mul_envBasis]
        rcases pq with ⟨⟨u₁, v₁, p₁⟩, ⟨u₂, v₂, q₁⟩⟩
        dsimp at hmem
        rcases hmem with ⟨rfl, rfl⟩
        simp [pathCastSrc]
      · intro v _ hne
        refine Finset.sum_eq_zero fun pq _ => ?_
        dsimp [e0Elem]
        rw [Pi.single_eq_of_ne (Ne.symm hne)]
        simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hx_eq]
    refine Submodule.sum_mem _ fun v _ => Submodule.sum_mem _ fun pq hpq => ?_
    let z : CanonP0 k V := e0Elem (k := k) (Quiver.Path.nil : Quiver.Path v v) Quiver.Path.nil
    have hz_mem : z ∈ N ⊔ LinearMap.ker (canonMu (k := k) (V := V)) := by rw [hN]; trivial
    obtain ⟨n, hn, l, hl, hnl⟩ := Submodule.mem_sup.mp hz_mem
    let r : EnvelopingAlgebra k V := envCoord (x v).1 pq • envBasis (k := k) (V := V) pq
    have hr : envLenPred m r := by
      intro p' q' h'
      dsimp [r] at h'
      rw [map_smul, envCoord_envBasis, Finsupp.smul_apply, Finsupp.single_apply] at h'
      have heq : pq = (p', q') := by
        by_contra hc; rw [if_neg hc, smul_zero] at h'; exact h' rfl
      rw [heq] at hpq
      exact hx v p' q' (Finsupp.mem_support_iff.mp hpq)
    change r • z ∈ N ⊔ canonP0LenSub (m + 1)
    rw [← hnl, smul_add]
    refine Submodule.add_mem_sup (Submodule.smul_mem N r hn) ?_
    intro w
    exact envLenPred_mul hr (hker_le hl w)
  have hall : ∀ m : ℕ, N ⊔ canonP0LenSub m = ⊤ := by
    intro m
    induction m with
    | zero =>
      have h0 : canonP0LenSub (k := k) (V := V) 0 = ⊤ := by
        rw [eq_top_iff]; intro x _ v p q _; exact Nat.zero_le _
      rw [h0, sup_top_eq]
    | succ m ih => exact hstep m ih
  have htop := hall (2 * Fintype.card V)
  rw [canonP0LenSub_eq_bot hacyc, sup_bot_eq] at htop
  exact htop

/-- The canonical minimal projective presentation `0 → P₁ →[δ] P₀ →[μ] A → 0` of `A = PathAlgebra k V`
over its enveloping algebra `Aᵉ = EnvelopingAlgebra k V`. -/
noncomputable def canonPres [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) :
    MinProjPresentation (EnvelopingAlgebra k V) (PathAlgebra k V) where
  P₀ := CanonP0 k V
  P₁ := CanonP1 k V
  g := canonMu
  f := canonDelta
  surj_g := canonMu_surj
  exact_fg := ker_canonMu_eq_range_canonDelta
  sup_g := isSuperfluous_ker_canonMu hacyc
  sup_f := isSuperfluous_ker_canonDelta

end CanonRes

/-! ## Section 4: Coordinate Model of `δ*`, Vanishing of `ker δ*`, and the Cartan Equation -/

section DualAndCartan

variable {k V : Type} [Field k] [Quiver.{0} V] [Fintype V]

/-- Finiteness of `Quiver.Path u v` for an acyclic finite quiver. -/
noncomputable def fintypePath [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) (u v : V) :
    Fintype (Quiver.Path u v) :=
  letI : Fintype (QPath V) := fintypeQPath hacyc
  Fintype.ofInjective (fun p : Quiver.Path u v => (⟨u, v, p⟩ : QPath V))
    (fun p₁ p₂ h => by
      have h1 := Sigma.mk.inj_iff.mp h
      have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
      exact eq_of_heq h2.2)

/-- Coordinate index type for `P₀* = Hom_{Aᵉ}(P₀, Aᵉ)`: `(u, v, w, q : u →* v, p : v →* w)`. -/
abbrev Idx0 (V : Type) [Quiver.{0} V] : Type :=
  Σ (u v w : V), Quiver.Path u v × Quiver.Path v w

/-- Coordinate index type for `P₁* = Hom_{Aᵉ}(P₁, Aᵉ)`: `(u, α : i → j, w, q : u →* j, p : i →* w)`. -/
abbrev Idx1 (V : Type) [Quiver.{0} V] : Type :=
  Σ (u : V) (α : QArrow V) (w : V), Quiver.Path u α.2.1 × Quiver.Path α.1 w

/-- Canonical generator of the `v`-summand of `CanonP0 k V`. -/
noncomputable def e0Gen (v : V) : CanonP0 k V :=
  e0Elem (k := k) (Quiver.Path.nil : Quiver.Path v v) Quiver.Path.nil

/-- Canonical generator of the `α`-summand of `CanonP1 k V`. -/
noncomputable def e1Gen (α : QArrow V) : CanonP1 k V :=
  e1Elem (k := k) α.2.2 (Quiver.Path.nil : Quiver.Path α.1 α.1)
    (Quiver.Path.nil : Quiver.Path α.2.1 α.2.1)

lemma canonP0_eq_sum_e0Gen (x : CanonP0 k V) :
    x = ∑ v : V, (x v).1 • e0Gen (k := k) v := by
  classical
  funext v₀
  apply Subtype.ext
  simp only [Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, Submodule.coe_smul]
  rw [Finset.sum_eq_single v₀]
  · change (x v₀).1 = (x v₀).1 * (e0Gen (k := k) v₀ v₀).1
    have hgen : (e0Gen (k := k) v₀ v₀).1 = idemE0 (k := k) v₀ := by
      dsimp [e0Gen, e0Elem]; rw [Pi.single_eq_same]; rfl
    rw [hgen]
    exact ((mem_leftIdem_iff (idemE0_sq v₀) (x v₀).1).mp (x v₀).2).symm
  · intro v _ hne
    change (x v).1 * (e0Gen (k := k) v v₀).1 = 0
    dsimp [e0Gen, e0Elem]
    rw [Pi.single_eq_of_ne (Ne.symm hne)]
    simp
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma canonP1_eq_sum_e1Gen [∀ u v : V, Fintype (u ⟶ v)] (y : CanonP1 k V) :
    y = ∑ α : QArrow V, (y α).1 • e1Gen (k := k) α := by
  classical
  funext α₀
  apply Subtype.ext
  simp only [Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, Submodule.coe_smul]
  rw [Finset.sum_eq_single α₀]
  · change (y α₀).1 = (y α₀).1 * (e1Gen (k := k) α₀ α₀).1
    have hgen : (e1Gen (k := k) α₀ α₀).1 = idemE1 (k := k) α₀ := by
      dsimp [e1Gen, e1Elem]; rw [Pi.single_eq_same]; rfl
    rw [hgen]
    exact ((mem_leftIdem_iff (idemE1_sq α₀) (y α₀).1).mp (y α₀).2).symm
  · intro α _ hne
    change (y α).1 * (e1Gen (k := k) α α₀).1 = 0
    dsimp [e1Gen, e1Elem]
    rw [Pi.single_eq_of_ne (Ne.symm hne)]
    simp
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma idemE0_smul_e0Gen (v : V) : idemE0 (k := k) v • e0Gen (k := k) v = e0Gen (k := k) v := by
  classical
  funext w
  apply Subtype.ext
  change idemE0 (k := k) v * (e0Gen (k := k) v w).1 = (e0Gen (k := k) v w).1
  dsimp [e0Gen, e0Elem]
  by_cases h : w = v
  · subst w; simp only [Pi.single_eq_same]; exact idemE0_sq v
  · rw [Pi.single_eq_of_ne h]; simp

lemma idemE1_smul_e1Gen (α : QArrow V) :
    idemE1 (k := k) α • e1Gen (k := k) α = e1Gen (k := k) α := by
  classical
  funext β
  apply Subtype.ext
  change idemE1 (k := k) α * (e1Gen (k := k) α β).1 = (e1Gen (k := k) α β).1
  dsimp [e1Gen, e1Elem]
  by_cases h : β = α
  · subst β; simp only [Pi.single_eq_same]; exact idemE1_sq α
  · rw [Pi.single_eq_of_ne h]; simp

lemma canonDelta_e1Gen [∀ u v : V, Fintype (u ⟶ v)] (α : QArrow V) :
    canonDelta (k := k) (e1Gen (k := k) α) =
      dTgt (k := k) α • e0Gen (k := k) α.2.1 - dSrc (k := k) α • e0Gen (k := k) α.1 := by
  classical
  rcases α with ⟨i, j, a⟩
  change canonDelta (k := k) (e1Elem a Quiver.Path.nil Quiver.Path.nil) = _
  rw [canonDelta_e1Elem]
  funext v
  apply Subtype.ext
  change (e0Elem (Quiver.Path.nil.cons a) Quiver.Path.nil v).1 -
    (e0Elem Quiver.Path.nil (a.toPath.comp Quiver.Path.nil) v).1 =
    dTgt (k := k) ⟨i, j, a⟩ * (e0Gen (k := k) j v).1 -
    dSrc (k := k) ⟨i, j, a⟩ * (e0Gen (k := k) i v).1
  congr 1
  · dsimp [e0Elem, e0Gen]
    by_cases h : v = j
    · subst v; simp only [Pi.single_eq_same]
      have h1 : dTgt (k := k) ⟨i, j, a⟩ * idemE0 (k := k) j = dTgt (k := k) ⟨i, j, a⟩ :=
        dTgt_mul_idemE0 ⟨i, j, a⟩
      exact h1.symm
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; simp
  · dsimp [e0Elem, e0Gen]
    by_cases h : v = i
    · subst v; simp only [Pi.single_eq_same, Quiver.Path.comp_nil]
      have h1 : dSrc (k := k) ⟨i, j, a⟩ * idemE0 (k := k) i = dSrc (k := k) ⟨i, j, a⟩ :=
        dSrc_mul_idemE0 ⟨i, j, a⟩
      exact h1.symm
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; simp

lemma envCoord_idemLeft_mul (v w : V) (x : EnvelopingAlgebra k V) (p q : QPath V) :
    envCoord ((vertIdem v ⊗ₜ[k] MulOpposite.op (vertIdem w)) * x) (p, q) =
      open Classical in
      if p.1 = v ∧ q.2.1 = w then envCoord x (p, q) else 0 := by
  classical
  induction x using env_induction with
  | h0 => simp
  | hadd x y hx hy =>
    rw [mul_add, map_add, Finsupp.add_apply, map_add, Finsupp.add_apply, hx, hy]
    split_ifs <;> simp
  | hsingle pq c =>
    rcases pq with ⟨p', q'⟩
    rw [mul_smul_comm, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    have hmul : (vertIdem (k := k) v ⊗ₜ[k] MulOpposite.op (vertIdem w)) *
        envBasis (k := k) (V := V) (p', q') =
        if p'.1 = v ∧ q'.2.1 = w then envBasis (p', q') else 0 := by
      have hvw : (vertIdem (k := k) v ⊗ₜ[k] MulOpposite.op (vertIdem w)) =
          envBasis (⟨v, v, .nil⟩, ⟨w, w, .nil⟩) := by
        rw [envBasis_apply]; rfl
      rw [hvw, envBasis_mul_envBasis]
      rcases p' with ⟨u₁, v₁, p₁⟩; rcases q' with ⟨u₂, v₂, q₁⟩
      by_cases h₁ : v = u₁
      · subst u₁
        by_cases h₂ : v₂ = w
        · subst v₂; simp [pathCastSrc]
        · simp [h₂]
      · have h₁' : u₁ ≠ v := Ne.symm h₁
        simp [h₁, h₁']
    rw [hmul]
    split_ifs with h1 h2 h2
    · rfl
    · rw [envCoord_envBasis, Finsupp.single_apply]
      have hne : (p', q') ≠ (p, q) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h2 h1
      rw [if_neg hne, smul_zero]
    · rw [map_zero, Finsupp.zero_apply, smul_zero, envCoord_envBasis, Finsupp.single_apply]
      have hne : (p', q') ≠ (p, q) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h1 h2
      rw [if_neg hne, smul_zero]
    · simp

/-- If `p : Path i w` starts with arrow `a : i ⟶ j`, return the suffix `p' : Path j w`. -/
noncomputable def splitFirstArrow {i j w : V} (a : i ⟶ j) (p : Quiver.Path i w) :
    Option (Quiver.Path j w) :=
  open Classical in
  if h : ∃ p' : Quiver.Path j w, p = a.toPath.comp p' then some h.choose else none

omit [Fintype V] in
lemma splitFirstArrow_comp {i j w : V} (a : i ⟶ j) (p' : Quiver.Path j w) :
    splitFirstArrow a (a.toPath.comp p') = some p' := by
  classical
  have h : ∃ q : Quiver.Path j w, a.toPath.comp p' = a.toPath.comp q := ⟨p', rfl⟩
  rw [splitFirstArrow, dif_pos h]
  congr 1
  have hq := (path_first_arrow_unique h.choose_spec).2
  have h1 := Sigma.mk.inj_iff.mp hq
  have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
  exact (eq_of_heq h2.2).symm

omit [Fintype V] in
lemma splitFirstArrow_eq_some_iff {i j w : V} (a : i ⟶ j)
    (p : Quiver.Path i w) (p' : Quiver.Path j w) :
    splitFirstArrow a p = some p' ↔ p = a.toPath.comp p' := by
  classical
  constructor
  · intro h
    unfold splitFirstArrow at h
    by_cases hex : ∃ q : Quiver.Path j w, p = a.toPath.comp q
    · rw [dif_pos hex] at h
      have := Option.some.inj h
      rw [← this]
      exact hex.choose_spec
    · rw [dif_neg hex] at h; cases h
  · rintro rfl; exact splitFirstArrow_comp a p'

/-- If `q : Path u j` ends with arrow `a : i ⟶ j`, return the prefix `q' : Path u i`. -/
noncomputable def splitLastArrow {u i j : V} (a : i ⟶ j) :
    Quiver.Path u j → Option (Quiver.Path u i)
  | .nil => none
  | .cons (b := b) q' e =>
    open Classical in
    if h : (⟨b, j, e⟩ : QArrow V) = ⟨i, j, a⟩ then
      some (pathCastTgt (congrArg Sigma.fst h) q')
    else none

omit [Fintype V] in
lemma splitLastArrow_cons {u i j : V} (a : i ⟶ j) (q' : Quiver.Path u i) :
    splitLastArrow a (q'.cons a) = some q' := by
  classical
  unfold splitLastArrow
  simp [pathCastTgt]

omit [Fintype V] in
lemma splitLastArrow_eq_some_iff {u i j : V} (a : i ⟶ j)
    (q : Quiver.Path u j) (q' : Quiver.Path u i) :
    splitLastArrow a q = some q' ↔ q = q'.cons a := by
  classical
  constructor
  · intro h
    cases q with
    | nil => simp [splitLastArrow] at h
    | @cons b _ q'' e =>
      dsimp only [splitLastArrow] at h
      by_cases heq : (⟨b, j, e⟩ : QArrow V) = ⟨i, j, a⟩
      · rw [dif_pos heq] at h
        have hb : b = i := congrArg Sigma.fst heq
        subst b
        have he : e = a := by
          have h1 := Sigma.mk.inj_iff.mp heq
          have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
          exact eq_of_heq h2.2
        subst e
        simp only [pathCastTgt, Option.some.injEq] at h
        subst h; rfl
      · rw [dif_neg heq] at h; cases h
  · rintro rfl; exact splitLastArrow_cons a q'

lemma envCoord_dTgt_mul (x : EnvelopingAlgebra k V) (α : QArrow V) {u w : V}
    (p : Quiver.Path α.1 w) (q : Quiver.Path u α.2.1) :
    envCoord (dTgt (k := k) α * x) (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩) =
      match splitFirstArrow α.2.2 p with
      | some p' => envCoord x (⟨α.2.1, w, p'⟩, ⟨u, α.2.1, q⟩)
      | none => 0 := by
  classical
  rcases α with ⟨i, j, a⟩
  induction x using env_induction with
  | h0 => cases splitFirstArrow a p <;> simp
  | hadd x y hx hy =>
    rw [mul_add, map_add, Finsupp.add_apply, hx, hy]
    cases splitFirstArrow a p <;> simp
  | hsingle pq c =>
    rcases pq with ⟨⟨u₁, v₁, p₁⟩, ⟨u₂, v₂, q₁⟩⟩
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply]
    have hd : dTgt (k := k) ⟨i, j, a⟩ = envBasis (⟨i, j, a.toPath⟩, ⟨j, j, .nil⟩) := by
      rw [envBasis_apply]; rfl
    rw [hd, envBasis_mul_envBasis]
    dsimp only
    by_cases h₁ : j = u₁
    · subst u₁
      by_cases h₂ : v₂ = j
      · subst v₂
        simp only [↓reduceDIte, pathCastSrc, Quiver.Path.comp_nil, envCoord_envBasis,
          Finsupp.single_apply]
        cases hsp : splitFirstArrow a p with
        | none =>
          have hne : ((⟨i, v₁, a.toPath.comp p₁⟩ : QPath V), (⟨u₂, j, q₁⟩ : QPath V)) ≠
              (⟨i, w, p⟩, ⟨u, j, q⟩) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨hp, _⟩
            have hv : v₁ = w := congrArg (fun z => z.2.1) hp
            subst v₁
            have h1' := Sigma.mk.inj_iff.mp hp
            have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
            have hp' : a.toPath.comp p₁ = p := eq_of_heq h2'.2
            rw [← hp', splitFirstArrow_comp] at hsp
            cases hsp
          rw [if_neg hne, smul_zero]
        | some p' =>
          have hp_eq : p = a.toPath.comp p' := (splitFirstArrow_eq_some_iff a p p').mp hsp
          dsimp only
          rw [map_smul, Finsupp.smul_apply, envCoord_envBasis, Finsupp.single_apply]
          have hiff : ((⟨i, v₁, a.toPath.comp p₁⟩ : QPath V), (⟨u₂, j, q₁⟩ : QPath V)) =
              (⟨i, w, p⟩, ⟨u, j, q⟩) ↔
              ((⟨j, v₁, p₁⟩ : QPath V), (⟨u₂, j, q₁⟩ : QPath V)) = (⟨j, w, p'⟩, ⟨u, j, q⟩) := by
            simp only [Prod.mk.injEq, and_congr_left_iff]
            intro _
            subst hp_eq
            constructor
            · intro hp
              have hv : v₁ = w := congrArg (fun z => z.2.1) hp
              subst v₁
              have h1' := Sigma.mk.inj_iff.mp hp
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              exact (path_first_arrow_unique (eq_of_heq h2'.2)).2
            · intro hp
              have hv : v₁ = w := congrArg (fun z => z.2.1) hp
              subst v₁
              have h1' := Sigma.mk.inj_iff.mp hp
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              have h3' : p₁ = p' := eq_of_heq h2'.2
              subst h3'; rfl
          by_cases hEq : ((⟨j, v₁, p₁⟩ : QPath V), (⟨u₂, j, q₁⟩ : QPath V)) = (⟨j, w, p'⟩, ⟨u, j, q⟩)
          · rw [if_pos (hiff.mpr hEq), if_pos hEq]
          · rw [if_neg (fun hh => hEq (hiff.mp hh)), if_neg hEq]
      · simp only [↓reduceDIte, h₂, map_zero, Finsupp.zero_apply, smul_zero]
        cases splitFirstArrow a p with
        | none => rfl
        | some p' =>
          dsimp only
          rw [map_smul, Finsupp.smul_apply, envCoord_envBasis, Finsupp.single_apply]
          have hne : ((⟨j, v₁, p₁⟩ : QPath V), (⟨u₂, v₂, q₁⟩ : QPath V)) ≠ (⟨j, w, p'⟩, ⟨u, j, q⟩) := by
            intro heq
            exact h₂ (congrArg (fun z => z.2.1) (Prod.mk.inj heq).2)
          rw [if_neg hne, smul_zero]
    · simp only [h₁, ↓reduceDIte, map_zero, Finsupp.zero_apply, smul_zero]
      cases splitFirstArrow a p with
      | none => rfl
      | some p' =>
        dsimp only
        rw [map_smul, Finsupp.smul_apply, envCoord_envBasis, Finsupp.single_apply]
        have hne : ((⟨u₁, v₁, p₁⟩ : QPath V), (⟨u₂, v₂, q₁⟩ : QPath V)) ≠ (⟨j, w, p'⟩, ⟨u, j, q⟩) := by
          intro heq
          exact h₁ (congrArg Sigma.fst (Prod.mk.inj heq).1).symm
        rw [if_neg hne, smul_zero]

lemma envCoord_dSrc_mul (x : EnvelopingAlgebra k V) (α : QArrow V) {u w : V}
    (p : Quiver.Path α.1 w) (q : Quiver.Path u α.2.1) :
    envCoord (dSrc (k := k) α * x) (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩) =
      match splitLastArrow α.2.2 q with
      | some q' => envCoord x (⟨α.1, w, p⟩, ⟨u, α.1, q'⟩)
      | none => 0 := by
  classical
  rcases α with ⟨i, j, a⟩
  induction x using env_induction with
  | h0 => cases splitLastArrow a q <;> simp
  | hadd x y hx hy =>
    rw [mul_add, map_add, Finsupp.add_apply, hx, hy]
    cases splitLastArrow a q <;> simp
  | hsingle pq c =>
    rcases pq with ⟨⟨u₁, v₁, p₁⟩, ⟨u₂, v₂, q₁⟩⟩
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply]
    have hd : dSrc (k := k) ⟨i, j, a⟩ = envBasis (⟨i, i, .nil⟩, ⟨i, j, a.toPath⟩) := by
      rw [envBasis_apply]; rfl
    rw [hd, envBasis_mul_envBasis]
    dsimp only
    by_cases h₁ : i = u₁
    · subst u₁
      by_cases h₂ : v₂ = i
      · subst v₂
        simp only [↓reduceDIte, pathCastSrc, Quiver.Path.nil_comp, envCoord_envBasis,
          Finsupp.single_apply]
        cases hsp : splitLastArrow a q with
        | none =>
          have hne : ((⟨i, v₁, p₁⟩ : QPath V), (⟨u₂, j, q₁.comp a.toPath⟩ : QPath V)) ≠
              (⟨i, w, p⟩, ⟨u, j, q⟩) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨_, hq⟩
            have hu : u₂ = u := congrArg Sigma.fst hq
            subst u₂
            have h1' := Sigma.mk.inj_iff.mp hq
            have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
            have hq' : q₁.cons a = q := eq_of_heq h2'.2
            rw [← hq', splitLastArrow_cons] at hsp
            cases hsp
          rw [if_neg hne, smul_zero]
        | some q' =>
          have hq_eq : q = q'.cons a := (splitLastArrow_eq_some_iff a q q').mp hsp
          dsimp only
          rw [map_smul, Finsupp.smul_apply, envCoord_envBasis, Finsupp.single_apply]
          have hiff : ((⟨i, v₁, p₁⟩ : QPath V), (⟨u₂, j, q₁.comp a.toPath⟩ : QPath V)) =
              (⟨i, w, p⟩, ⟨u, j, q⟩) ↔
              ((⟨i, v₁, p₁⟩ : QPath V), (⟨u₂, i, q₁⟩ : QPath V)) = (⟨i, w, p⟩, ⟨u, i, q'⟩) := by
            simp only [Prod.mk.injEq, and_congr_right_iff]
            intro _
            subst hq_eq
            constructor
            · intro hq
              have hu : u₂ = u := congrArg Sigma.fst hq
              subst u₂
              have h1' := Sigma.mk.inj_iff.mp hq
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              have h3' : q₁.cons a = q'.cons a := eq_of_heq h2'.2
              obtain ⟨_, hq'', _⟩ := path_cons_inj h3'
              rw [eq_of_heq hq'']
            · intro hq
              have hu : u₂ = u := congrArg Sigma.fst hq
              subst u₂
              have h1' := Sigma.mk.inj_iff.mp hq
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              have h3' : q₁ = q' := eq_of_heq h2'.2
              subst h3'; rfl
          by_cases hEq : ((⟨i, v₁, p₁⟩ : QPath V), (⟨u₂, i, q₁⟩ : QPath V)) = (⟨i, w, p⟩, ⟨u, i, q'⟩)
          · rw [if_pos (hiff.mpr hEq), if_pos hEq]
          · rw [if_neg (fun hh => hEq (hiff.mp hh)), if_neg hEq]
      · simp only [↓reduceDIte, h₂, map_zero, Finsupp.zero_apply, smul_zero]
        cases splitLastArrow a q with
        | none => rfl
        | some q' =>
          dsimp only
          rw [map_smul, Finsupp.smul_apply, envCoord_envBasis, Finsupp.single_apply]
          have hne : ((⟨i, v₁, p₁⟩ : QPath V), (⟨u₂, v₂, q₁⟩ : QPath V)) ≠ (⟨i, w, p⟩, ⟨u, i, q'⟩) := by
            intro heq
            exact h₂ (congrArg (fun z => z.2.1) (Prod.mk.inj heq).2)
          rw [if_neg hne, smul_zero]
    · simp only [h₁, ↓reduceDIte, map_zero, Finsupp.zero_apply, smul_zero]
      cases splitLastArrow a q with
      | none => rfl
      | some q' =>
        dsimp only
        rw [map_smul, Finsupp.smul_apply, envCoord_envBasis, Finsupp.single_apply]
        have hne : ((⟨u₁, v₁, p₁⟩ : QPath V), (⟨u₂, v₂, q₁⟩ : QPath V)) ≠ (⟨i, w, p⟩, ⟨u, i, q'⟩) := by
          intro heq
          exact h₁ (congrArg Sigma.fst (Prod.mk.inj heq).1).symm
        rw [if_neg hne, smul_zero]

noncomputable instance instModuleKHomToSelf {P : Type} [AddCommGroup P]
    [Module (EnvelopingAlgebra k V) P] :
    Module k (HomToSelf (EnvelopingAlgebra k V) P) :=
  Module.compHom (HomToSelf (EnvelopingAlgebra k V) P)
    (algebraMap k (EnvelopingAlgebra k V)ᵐᵒᵖ)

instance instIsScalarTowerKHomToSelf {P : Type} [AddCommGroup P]
    [Module (EnvelopingAlgebra k V) P] :
    IsScalarTower k (EnvelopingAlgebra k V)ᵐᵒᵖ (HomToSelf (EnvelopingAlgebra k V) P) :=
  ⟨fun c r x => by
    have h : c • r = algebraMap k (EnvelopingAlgebra k V)ᵐᵒᵖ c * r := Algebra.smul_def c r
    rw [h]; exact mul_smul _ _ _⟩

instance instIsScalarTowerKTranspose
    (P : MinProjPresentation (EnvelopingAlgebra k V) (PathAlgebra k V)) :
    IsScalarTower k (EnvelopingAlgebra k V)ᵐᵒᵖ (Transpose P) :=
  ⟨fun c r x => by
    have h : c • r = algebraMap k (EnvelopingAlgebra k V)ᵐᵒᵖ c * r := Algebra.smul_def c r
    rw [h]; exact mul_smul _ _ _⟩

lemma homToSelf_k_smul {P : Type} [AddCommGroup P] [Module (EnvelopingAlgebra k V) P]
    (c : k) (φ : HomToSelf (EnvelopingAlgebra k V) P) (x : P) :
    (c • φ).toLinearMap x = c • (φ.toLinearMap x) := by
  change φ.toLinearMap x * algebraMap k (EnvelopingAlgebra k V) c = c • φ.toLinearMap x
  rw [← Algebra.commutes, ← Algebra.smul_def]

/-- `k`-linear equivalence identifying `Hom_{Aᵉ}(P₀, Aᵉ)` with `(Idx0 V → k)`. -/
noncomputable def homP0Equiv [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) :
    HomToSelf (EnvelopingAlgebra k V) (CanonP0 k V) ≃ₗ[k] (Idx0 V → k) := by
  classical
  letI : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
  refine
    { toFun := fun φ ⟨u, v, w, q, p⟩ =>
        envCoord (φ.toLinearMap (e0Gen (k := k) v)) (⟨v, w, p⟩, ⟨u, v, q⟩)
      invFun := fun f =>
        ⟨{ toFun := fun x => ∑ v : V, (x v).1 *
              (∑ u : V, ∑ w : V, ∑ q : Quiver.Path u v, ∑ p : Quiver.Path v w,
                f ⟨u, v, w, q, p⟩ • envBasis (⟨v, w, p⟩, ⟨u, v, q⟩))
           map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
           map_smul' := fun r x => by
             change ∑ v : V, (r * (x v).1) * _ = r * ∑ v : V, (x v).1 * _
             rw [Finset.mul_sum]
             exact Finset.sum_congr rfl fun v _ => mul_assoc _ _ _ }⟩
      left_inv := fun φ => by
        apply HomToSelf.ext
        intro x
        conv_rhs => rw [canonP0_eq_sum_e0Gen x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [LinearMap.map_smul, smul_eq_mul]
        congr 1
        have hfix : idemE0 (k := k) v * φ.toLinearMap (e0Gen (k := k) v) =
            φ.toLinearMap (e0Gen (k := k) v) := by
          rw [← smul_eq_mul, ← LinearMap.map_smul, idemE0_smul_e0Gen]
        apply envCoord.injective
        ext ⟨p₀, q₀⟩
        simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
          envCoord_envBasis, Finsupp.single_apply]
        by_cases hmem : p₀.1 = v ∧ q₀.2.1 = v
        · rcases p₀ with ⟨u₁, w₁, p₁⟩
          rcases q₀ with ⟨u₂, v₂, q₁⟩
          dsimp at hmem
          rcases hmem with ⟨hu1, hv2⟩
          subst u₁; subst v₂
          rw [Finset.sum_eq_single u₂]
          · rw [Finset.sum_eq_single w₁]
            · rw [Finset.sum_eq_single q₁]
              · rw [Finset.sum_eq_single p₁]
                · simp
                · intro p' _ hne
                  have hne' : ((⟨v, w₁, p'⟩ : QPath V), (⟨u₂, v, q₁⟩ : QPath V)) ≠
                      (⟨v, w₁, p₁⟩, ⟨u₂, v, q₁⟩) := by
                    intro heq; apply hne
                    have hp := (Prod.mk.inj heq).1
                    have h1' := Sigma.mk.inj_iff.mp hp
                    have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
                    exact eq_of_heq h2'.2
                  rw [if_neg hne', smul_zero]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro q' _ hne
                refine Finset.sum_eq_zero fun p' _ => ?_
                have hne' : ((⟨v, w₁, p'⟩ : QPath V), (⟨u₂, v, q'⟩ : QPath V)) ≠
                    (⟨v, w₁, p₁⟩, ⟨u₂, v, q₁⟩) := by
                  intro heq; apply hne
                  have hq := (Prod.mk.inj heq).2
                  have h1' := Sigma.mk.inj_iff.mp hq
                  have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
                  exact eq_of_heq h2'.2
                rw [if_neg hne', smul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro w' _ hne
              refine Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun p' _ => ?_
              have hne' : ((⟨v, w', p'⟩ : QPath V), (⟨u₂, v, q'⟩ : QPath V)) ≠
                  (⟨v, w₁, p₁⟩, ⟨u₂, v, q₁⟩) := by
                intro heq; exact hne (congrArg (fun z => z.2.1) (Prod.mk.inj heq).1)
              rw [if_neg hne', smul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro u' _ hne
            refine Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun q' _ =>
              Finset.sum_eq_zero fun p' _ => ?_
            have hne' : ((⟨v, w', p'⟩ : QPath V), (⟨u', v, q'⟩ : QPath V)) ≠
                (⟨v, w₁, p₁⟩, ⟨u₂, v, q₁⟩) := by
              intro heq; exact hne (congrArg Sigma.fst (Prod.mk.inj heq).2)
            rw [if_neg hne', smul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hzero : envCoord (φ.toLinearMap (e0Gen (k := k) v)) (p₀, q₀) = 0 := by
            rw [← hfix, idemE0, envCoord_idemLeft_mul, if_neg hmem]
          rw [hzero]
          refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun w' _ =>
            Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun p' _ => ?_
          have hne' : ((⟨v, w', p'⟩ : QPath V), (⟨u', v, q'⟩ : QPath V)) ≠ (p₀, q₀) := by
            intro heq; rcases Prod.mk.inj heq with ⟨hp, hq⟩
            exact hmem ⟨(congrArg Sigma.fst hp).symm, (congrArg (fun z => z.2.1) hq).symm⟩
          rw [if_neg hne', smul_zero]
      right_inv := fun f => by
        funext ⟨u, v, w, q, p⟩
        change envCoord (∑ v' : V, (e0Gen (k := k) v v').1 *
            (∑ u' : V, ∑ w' : V, ∑ q' : Quiver.Path u' v', ∑ p' : Quiver.Path v' w',
              f ⟨u', v', w', q', p'⟩ • envBasis (⟨v', w', p'⟩, ⟨u', v', q'⟩)))
            (⟨v, w, p⟩, ⟨u, v, q⟩) = f ⟨u, v, w, q, p⟩
        rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single v]
        · have hgen : (e0Gen (k := k) v v).1 = idemE0 (k := k) v := by
            dsimp [e0Gen, e0Elem]; rw [Pi.single_eq_same]; rfl
          rw [hgen, idemE0, envCoord_idemLeft_mul, if_pos ⟨rfl, rfl⟩]
          simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
            envCoord_envBasis, Finsupp.single_apply]
          rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single w]
            · rw [Finset.sum_eq_single q]
              · rw [Finset.sum_eq_single p]
                · simp
                · intro p' _ hne
                  have hne' : ((⟨v, w, p'⟩ : QPath V), (⟨u, v, q⟩ : QPath V)) ≠
                      (⟨v, w, p⟩, ⟨u, v, q⟩) := by
                    intro heq; apply hne
                    have hp := (Prod.mk.inj heq).1
                    have h1' := Sigma.mk.inj_iff.mp hp
                    have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
                    exact eq_of_heq h2'.2
                  rw [if_neg hne', smul_zero]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro q' _ hne
                refine Finset.sum_eq_zero fun p' _ => ?_
                have hne' : ((⟨v, w, p'⟩ : QPath V), (⟨u, v, q'⟩ : QPath V)) ≠
                    (⟨v, w, p⟩, ⟨u, v, q⟩) := by
                  intro heq; apply hne
                  have hq := (Prod.mk.inj heq).2
                  have h1' := Sigma.mk.inj_iff.mp hq
                  have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
                  exact eq_of_heq h2'.2
                rw [if_neg hne', smul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro w' _ hne
              refine Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun p' _ => ?_
              have hne' : ((⟨v, w', p'⟩ : QPath V), (⟨u, v, q'⟩ : QPath V)) ≠
                  (⟨v, w, p⟩, ⟨u, v, q⟩) := by
                intro heq; exact hne (congrArg (fun z => z.2.1) (Prod.mk.inj heq).1)
              rw [if_neg hne', smul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro u' _ hne
            refine Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun q' _ =>
              Finset.sum_eq_zero fun p' _ => ?_
            have hne' : ((⟨v, w', p'⟩ : QPath V), (⟨u', v, q'⟩ : QPath V)) ≠
                (⟨v, w, p⟩, ⟨u, v, q⟩) := by
              intro heq; exact hne (congrArg Sigma.fst (Prod.mk.inj heq).2)
            rw [if_neg hne', smul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro v' _ hne
          dsimp [e0Gen, e0Elem]
          rw [Pi.single_eq_of_ne hne]; simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      map_add' := fun φ₁ φ₂ => by
        funext ⟨u, v, w, q, p⟩
        change envCoord (φ₁.toLinearMap (e0Gen (k := k) v) + φ₂.toLinearMap (e0Gen (k := k) v)) _ = _
        rw [map_add, Finsupp.add_apply]; rfl
      map_smul' := fun c φ => by
        funext ⟨u, v, w, q, p⟩
        change envCoord ((c • φ).toLinearMap (e0Gen (k := k) v)) _ = _
        rw [homToSelf_k_smul, map_smul, Finsupp.smul_apply]; rfl }

/-- `k`-linear equivalence identifying `Hom_{Aᵉ}(P₁, Aᵉ)` with `(Idx1 V → k)`. -/
noncomputable def homP1Equiv [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) :
    HomToSelf (EnvelopingAlgebra k V) (CanonP1 k V) ≃ₗ[k] (Idx1 V → k) := by
  classical
  letI : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
  refine
    { toFun := fun ψ ⟨u, α, w, q, p⟩ =>
        envCoord (ψ.toLinearMap (e1Gen (k := k) α)) (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩)
      invFun := fun g =>
        ⟨{ toFun := fun y => ∑ α : QArrow V, (y α).1 *
              (∑ u : V, ∑ w : V, ∑ q : Quiver.Path u α.2.1, ∑ p : Quiver.Path α.1 w,
                g ⟨u, α, w, q, p⟩ • envBasis (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩))
           map_add' := fun y₁ y₂ => by simp [add_mul, Finset.sum_add_distrib]
           map_smul' := fun r y => by
             change ∑ α : QArrow V, (r * (y α).1) * _ = r * ∑ α : QArrow V, (y α).1 * _
             rw [Finset.mul_sum]
             exact Finset.sum_congr rfl fun α _ => mul_assoc _ _ _ }⟩
      left_inv := fun ψ => by
        apply HomToSelf.ext
        intro y
        conv_rhs => rw [canonP1_eq_sum_e1Gen y]
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [LinearMap.map_smul, smul_eq_mul]
        congr 1
        have hfix : idemE1 (k := k) α * ψ.toLinearMap (e1Gen (k := k) α) =
            ψ.toLinearMap (e1Gen (k := k) α) := by
          rw [← smul_eq_mul, ← LinearMap.map_smul, idemE1_smul_e1Gen]
        apply envCoord.injective
        ext ⟨p₀, q₀⟩
        simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
          envCoord_envBasis, Finsupp.single_apply]
        by_cases hmem : p₀.1 = α.1 ∧ q₀.2.1 = α.2.1
        · rcases p₀ with ⟨u₁, w₁, p₁⟩
          rcases q₀ with ⟨u₂, v₂, q₁⟩
          dsimp at hmem
          rcases hmem with ⟨hu1, hv2⟩
          subst u₁; subst v₂
          rw [Finset.sum_eq_single u₂]
          · rw [Finset.sum_eq_single w₁]
            · rw [Finset.sum_eq_single q₁]
              · rw [Finset.sum_eq_single p₁]
                · simp
                · intro p' _ hne
                  have hne' : ((⟨α.1, w₁, p'⟩ : QPath V), (⟨u₂, α.2.1, q₁⟩ : QPath V)) ≠
                      (⟨α.1, w₁, p₁⟩, ⟨u₂, α.2.1, q₁⟩) := by
                    intro heq; apply hne
                    have hp := (Prod.mk.inj heq).1
                    have h1' := Sigma.mk.inj_iff.mp hp
                    have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
                    exact eq_of_heq h2'.2
                  rw [if_neg hne', smul_zero]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro q' _ hne
                refine Finset.sum_eq_zero fun p' _ => ?_
                have hne' : ((⟨α.1, w₁, p'⟩ : QPath V), (⟨u₂, α.2.1, q'⟩ : QPath V)) ≠
                    (⟨α.1, w₁, p₁⟩, ⟨u₂, α.2.1, q₁⟩) := by
                  intro heq; apply hne
                  have hq := (Prod.mk.inj heq).2
                  have h1' := Sigma.mk.inj_iff.mp hq
                  have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
                  exact eq_of_heq h2'.2
                rw [if_neg hne', smul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro w' _ hne
              refine Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun p' _ => ?_
              have hne' : ((⟨α.1, w', p'⟩ : QPath V), (⟨u₂, α.2.1, q'⟩ : QPath V)) ≠
                  (⟨α.1, w₁, p₁⟩, ⟨u₂, α.2.1, q₁⟩) := by
                intro heq; exact hne (congrArg (fun z => z.2.1) (Prod.mk.inj heq).1)
              rw [if_neg hne', smul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro u' _ hne
            refine Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun q' _ =>
              Finset.sum_eq_zero fun p' _ => ?_
            have hne' : ((⟨α.1, w', p'⟩ : QPath V), (⟨u', α.2.1, q'⟩ : QPath V)) ≠
                (⟨α.1, w₁, p₁⟩, ⟨u₂, α.2.1, q₁⟩) := by
              intro heq; exact hne (congrArg Sigma.fst (Prod.mk.inj heq).2)
            rw [if_neg hne', smul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hzero : envCoord (ψ.toLinearMap (e1Gen (k := k) α)) (p₀, q₀) = 0 := by
            rw [← hfix, idemE1, envCoord_idemLeft_mul, if_neg hmem]
          rw [hzero]
          refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun w' _ =>
            Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun p' _ => ?_
          have hne' : ((⟨α.1, w', p'⟩ : QPath V), (⟨u', α.2.1, q'⟩ : QPath V)) ≠ (p₀, q₀) := by
            intro heq; rcases Prod.mk.inj heq with ⟨hp, hq⟩
            exact hmem ⟨(congrArg Sigma.fst hp).symm, (congrArg (fun z => z.2.1) hq).symm⟩
          rw [if_neg hne', smul_zero]
      right_inv := fun g => by
        funext ⟨u, α, w, q, p⟩
        change envCoord (∑ α' : QArrow V, (e1Gen (k := k) α α').1 *
            (∑ u' : V, ∑ w' : V, ∑ q' : Quiver.Path u' α'.2.1, ∑ p' : Quiver.Path α'.1 w',
              g ⟨u', α', w', q', p'⟩ • envBasis (⟨α'.1, w', p'⟩, ⟨u', α'.2.1, q'⟩)))
            (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩) = g ⟨u, α, w, q, p⟩
        rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single α]
        · have hgen : (e1Gen (k := k) α α).1 = idemE1 (k := k) α := by
            dsimp [e1Gen, e1Elem]; rw [Pi.single_eq_same]; rfl
          rw [hgen, idemE1, envCoord_idemLeft_mul, if_pos ⟨rfl, rfl⟩]
          simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
            envCoord_envBasis, Finsupp.single_apply]
          rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single w]
            · rw [Finset.sum_eq_single q]
              · rw [Finset.sum_eq_single p]
                · simp
                · intro p' _ hne
                  have hne' : ((⟨α.1, w, p'⟩ : QPath V), (⟨u, α.2.1, q⟩ : QPath V)) ≠
                      (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩) := by
                    intro heq; apply hne
                    have hp := (Prod.mk.inj heq).1
                    have h1' := Sigma.mk.inj_iff.mp hp
                    have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
                    exact eq_of_heq h2'.2
                  rw [if_neg hne', smul_zero]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro q' _ hne
                refine Finset.sum_eq_zero fun p' _ => ?_
                have hne' : ((⟨α.1, w, p'⟩ : QPath V), (⟨u, α.2.1, q'⟩ : QPath V)) ≠
                    (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩) := by
                  intro heq; apply hne
                  have hq := (Prod.mk.inj heq).2
                  have h1' := Sigma.mk.inj_iff.mp hq
                  have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
                  exact eq_of_heq h2'.2
                rw [if_neg hne', smul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro w' _ hne
              refine Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun p' _ => ?_
              have hne' : ((⟨α.1, w', p'⟩ : QPath V), (⟨u, α.2.1, q'⟩ : QPath V)) ≠
                  (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩) := by
                intro heq; exact hne (congrArg (fun z => z.2.1) (Prod.mk.inj heq).1)
              rw [if_neg hne', smul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro u' _ hne
            refine Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun q' _ =>
              Finset.sum_eq_zero fun p' _ => ?_
            have hne' : ((⟨α.1, w', p'⟩ : QPath V), (⟨u', α.2.1, q'⟩ : QPath V)) ≠
                (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩) := by
              intro heq; exact hne (congrArg Sigma.fst (Prod.mk.inj heq).2)
            rw [if_neg hne', smul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro α' _ hne
          dsimp [e1Gen, e1Elem]
          rw [Pi.single_eq_of_ne hne]; simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      map_add' := fun ψ₁ ψ₂ => by
        funext ⟨u, α, w, q, p⟩
        change envCoord (ψ₁.toLinearMap (e1Gen (k := k) α) + ψ₂.toLinearMap (e1Gen (k := k) α)) _ = _
        rw [map_add, Finsupp.add_apply]; rfl
      map_smul' := fun c ψ => by
        funext ⟨u, α, w, q, p⟩
        change envCoord ((c • ψ).toLinearMap (e1Gen (k := k) α)) _ = _
        rw [homToSelf_k_smul, map_smul, Finsupp.smul_apply]; rfl }

/-- Coordinate representation of `δ* : P₀* → P₁*`. -/
noncomputable def coordDualDelta : (Idx0 V → k) →ₗ[k] (Idx1 V → k) where
  toFun c := fun ⟨u, ⟨i, j, a⟩, w, q, p⟩ =>
    (match splitFirstArrow a p with | some p' => c ⟨u, j, w, q, p'⟩ | none => 0) -
    (match splitLastArrow a q with | some q' => c ⟨u, i, w, q', p⟩ | none => 0)
  map_add' c₁ c₂ := by
    funext ⟨u, ⟨i, j, a⟩, w, q, p⟩
    dsimp only [Pi.add_apply]
    cases splitFirstArrow a p <;> cases splitLastArrow a q <;> ring
  map_smul' r c := by
    funext ⟨u, ⟨i, j, a⟩, w, q, p⟩
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases splitFirstArrow a p <;> cases splitLastArrow a q <;> ring

lemma homP1Equiv_dualMap [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V)
    (φ : HomToSelf (EnvelopingAlgebra k V) (CanonP0 k V)) :
    homP1Equiv hacyc (HomToSelf.dualMap (canonDelta (k := k) (V := V)) φ) =
      coordDualDelta (homP0Equiv hacyc φ) := by
  funext ⟨u, ⟨i, j, a⟩, w, q, p⟩
  change envCoord (φ.toLinearMap (canonDelta (e1Gen (k := k) ⟨i, j, a⟩))) _ =
    (match splitFirstArrow a p with | some p' => homP0Equiv hacyc φ ⟨u, j, w, q, p'⟩ | none => 0) -
    (match splitLastArrow a q with | some q' => homP0Equiv hacyc φ ⟨u, i, w, q', p⟩ | none => 0)
  rw [canonDelta_e1Gen, map_sub, LinearMap.map_smul, LinearMap.map_smul,
    smul_eq_mul, smul_eq_mul, map_sub, Finsupp.sub_apply,
    envCoord_dTgt_mul, envCoord_dSrc_mul]
  cases splitFirstArrow a p <;> cases splitLastArrow a q <;> rfl

lemma homP1Equiv_op_vertIdemLeft [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V)
    (w₀ : V) (ψ : HomToSelf (EnvelopingAlgebra k V) (CanonP1 k V)) :
    homP1Equiv hacyc
        (MulOpposite.op ((vertIdem (k := k) w₀) ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) • ψ) =
      fun idx => open Classical in if idx.2.2.1 = w₀ then homP1Equiv hacyc ψ idx else 0 := by
  classical
  funext ⟨u, α, w, q, p⟩
  change envCoord (ψ.toLinearMap (e1Gen (k := k) α) *
      (vertIdem (k := k) w₀ ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)))
      (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩) = _
  have h1 : (vertIdem (k := k) w₀ ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) =
      ∑ v : V, (vertIdem (k := k) w₀ ⊗ₜ[k] MulOpposite.op (vertIdem (k := k) v)) := by
    have hone : (1 : (PathAlgebra k V)ᵐᵒᵖ) = ∑ v : V, MulOpposite.op (vertIdem (k := k) v) := by
      rw [← MulOpposite.op_one, ← sum_vertIdem (k := k)]
      exact map_sum (MulOpposite.opAddEquiv : PathAlgebra k V ≃+ (PathAlgebra k V)ᵐᵒᵖ) _ _
    rw [hone, TensorProduct.tmul_sum]
  rw [h1, Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single u]
  · rw [envCoord_mul_idemRight (k := k)]
    simp [homP1Equiv]
  · intro v _ hne
    rw [envCoord_mul_idemRight (k := k)]
    have hfalse : ¬ (w = w₀ ∧ u = v) := fun h => hne h.2.symm
    rw [if_neg hfalse]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Index types restricted to fixed `w₀ : V`. -/
abbrev Idx0W (V : Type) [Quiver.{0} V] (w₀ : V) : Type :=
  { idx : Idx0 V // idx.2.2.1 = w₀ }

abbrev Idx1W (V : Type) [Quiver.{0} V] (w₀ : V) : Type :=
  { idx : Idx1 V // idx.2.2.1 = w₀ }

/-- Projection `(Idx0 V → k) → (Idx0W w₀ → k)` and restriction of `coordDualDelta` to fixed `w₀`. -/
noncomputable def coordDualDeltaW (w₀ : V) : (Idx0W V w₀ → k) →ₗ[k] (Idx1W V w₀ → k) where
  toFun c := fun ⟨⟨u, ⟨i, j, a⟩, w, q, p⟩, hw⟩ =>
    (match splitFirstArrow a p with | some p' => c ⟨⟨u, j, w, q, p'⟩, hw⟩ | none => 0) -
    (match splitLastArrow a q with | some q' => c ⟨⟨u, i, w, q', p⟩, hw⟩ | none => 0)
  map_add' c₁ c₂ := by
    funext ⟨⟨u, ⟨i, j, a⟩, w, q, p⟩, hw⟩
    dsimp only [Pi.add_apply]
    cases splitFirstArrow a p <;> cases splitLastArrow a q <;> ring
  map_smul' r c := by
    funext ⟨⟨u, ⟨i, j, a⟩, w, q, p⟩, hw⟩
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases splitFirstArrow a p <;> cases splitLastArrow a q <;> ring

/-- Path counts and degree invariants on `V`. -/
noncomputable def arrowCount [∀ u v : V, Fintype (u ⟶ v)] (u v : V) : ℕ :=
  Fintype.card (u ⟶ v)

noncomputable def adjCount [∀ u v : V, Fintype (u ⟶ v)] (u v : V) : ℕ :=
  arrowCount u v + arrowCount v u

noncomputable def pathCount [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) (u v : V) : ℕ :=
  @Fintype.card (Quiver.Path u v) (fintypePath hacyc u v)

noncomputable def cOut [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) (v : V) : ℕ :=
  ∑ w : V, pathCount hacyc v w

noncomputable def rIn [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) (v : V) : ℕ :=
  ∑ u : V, pathCount hacyc u v

noncomputable def wVal [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) (v : V) : ℕ :=
  cOut hacyc v + rIn hacyc v

lemma card_idx0W [∀ u v : V, Fintype (u ⟶ v)] [DecidableEq V] (hacyc : IsAcyclic V) (w₀ : V) :
    letI : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
    Fintype.card (Idx0W V w₀) = ∑ v : V, pathCount hacyc v w₀ * rIn hacyc v := by
  classical
  letI : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
  let e : Idx0W V w₀ ≃ Σ (v : V), Quiver.Path v w₀ × (Σ u : V, Quiver.Path u v) :=
    { toFun := fun ⟨⟨u, v, w, q, p⟩, hw⟩ => ⟨v, pathCastTgt hw p, ⟨u, q⟩⟩
      invFun := fun ⟨v, p, ⟨u, q⟩⟩ => ⟨⟨u, v, w₀, q, p⟩, rfl⟩
      left_inv := fun ⟨⟨u, v, w, q, p⟩, hw⟩ => by subst hw; rfl
      right_inv := fun ⟨v, p, ⟨u, q⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.card_prod, Fintype.card_sigma]
  rfl

lemma card_idx1W [∀ u v : V, Fintype (u ⟶ v)] [DecidableEq V] (hacyc : IsAcyclic V) (w₀ : V) :
    letI : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
    Fintype.card (Idx1W V w₀) = ∑ α : QArrow V, pathCount hacyc α.1 w₀ * rIn hacyc α.2.1 := by
  classical
  letI : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
  let e : Idx1W V w₀ ≃ Σ (α : QArrow V), Quiver.Path α.1 w₀ × (Σ u : V, Quiver.Path u α.2.1) :=
    { toFun := fun ⟨⟨u, α, w, q, p⟩, hw⟩ => ⟨α, pathCastTgt hw p, ⟨u, q⟩⟩
      invFun := fun ⟨α, p, ⟨u, q⟩⟩ => ⟨⟨u, α, w₀, q, p⟩, rfl⟩
      left_inv := fun ⟨⟨u, α, w, q, p⟩, hw⟩ => by subst hw; rfl
      right_inv := fun ⟨α, p, ⟨u, q⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.card_prod, Fintype.card_sigma]
  rfl

/-- Left multiplication by `a : PathAlgebra k V` as a `k`-linear endomorphism of an `A`-module. -/
noncomputable def lmulK {M : Type} [AddCommGroup M] [Module (PathAlgebra k V) M]
    [Module k M] [IsScalarTower k (PathAlgebra k V) M]
    (a : PathAlgebra k V) : M →ₗ[k] M where
  toFun x := a • x
  map_add' := smul_add a
  map_smul' c x := by
    simp only [RingHom.id_apply]
    have h1 : c • x = algebraMap k (PathAlgebra k V) c • x := by
      rw [← smul_one_smul (PathAlgebra k V) c x, Algebra.smul_def, mul_one]
    have h2 : c • (a • x) = algebraMap k (PathAlgebra k V) c • (a • x) := by
      rw [← smul_one_smul (PathAlgebra k V) c (a • x), Algebra.smul_def, mul_one]
    rw [h1, h2, ← mul_smul, ← mul_smul, Algebra.commutes]

lemma finrank_idem_eq_of_linearEquiv {M N : Type}
    [AddCommGroup M] [Module (PathAlgebra k V) M] [Module k M] [IsScalarTower k (PathAlgebra k V) M]
    [AddCommGroup N] [Module (PathAlgebra k V) N] [Module k N] [IsScalarTower k (PathAlgebra k V) N]
    (e : M ≃ₗ[PathAlgebra k V] N) (a : PathAlgebra k V) :
    Module.finrank k (LinearMap.range (lmulK (k := k) (M := M) a)) =
    Module.finrank k (LinearMap.range (lmulK (k := k) (M := N) a)) := by
  let ek : M ≃ₗ[k] N := e.restrictScalars k
  have hmap : Submodule.map ek.toLinearMap (LinearMap.range (lmulK (k := k) (M := M) a)) =
      LinearMap.range (lmulK (k := k) (M := N) a) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (e.map_smul a x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨a • e.symm x, ⟨e.symm x, rfl⟩, by
        change e (a • e.symm x) = a • x; rw [e.map_smul, e.apply_symm_apply]⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective ek.toLinearMap ek.injective _).finrank_eq

/-- For a `k`-linear idempotent `p` on a finite-dimensional space `T`, the range of its dual `p*`
has the same `finrank` as the range of `p`. -/
lemma finrank_dual_idempotent {T : Type} [AddCommGroup T] [Module k T] [Module.Finite k T]
    (p : T →ₗ[k] T) (hp : p.comp p = p) :
    Module.finrank k (LinearMap.range (p.dualMap)) = Module.finrank k (LinearMap.range p) := by
  let fwd : LinearMap.range p.dualMap →ₗ[k] Module.Dual k (LinearMap.range p) :=
    { toFun := fun φ => φ.1.comp (LinearMap.range p).subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bwd : Module.Dual k (LinearMap.range p) →ₗ[k] LinearMap.range p.dualMap :=
    { toFun := fun ψ => ⟨ψ.comp p.rangeRestrict,
        ⟨ψ.comp p.rangeRestrict, by
          ext x
          change ψ ⟨p (p x), _⟩ = ψ ⟨p x, _⟩
          congr 1; apply Subtype.ext
          exact LinearMap.congr_fun hp x⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let hfb : LinearMap.range p.dualMap ≃ₗ[k] Module.Dual k (LinearMap.range p) :=
    LinearEquiv.ofLinear fwd bwd
      (by ext ψ ⟨_, x, rfl⟩; change ψ ⟨p (p x), _⟩ = ψ ⟨p x, _⟩; congr 1; apply Subtype.ext; exact LinearMap.congr_fun hp x)
      (by
        ext ⟨_, φ, rfl⟩ x
        change φ (p (p x)) = φ (p x)
        rw [show p (p x) = p x from LinearMap.congr_fun hp x])
  exact hfb.finrank_eq.trans Subspace.dual_finrank_eq

/-- `k`-linear equivalence identifying `Transpose (canonPres hacyc)` with `coker coordDualDelta`. -/
noncomputable def transposeEquivCoord [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) :
    Transpose (canonPres (k := k) hacyc) ≃ₗ[k]
      ((Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V))) := by
  let P := canonPres (k := k) hacyc
  let e1 : HomToSelf (EnvelopingAlgebra k V) (CanonP1 k V) ≃ₗ[k] (Idx1 V → k) := homP1Equiv (k := k) hacyc
  let e0 : HomToSelf (EnvelopingAlgebra k V) (CanonP0 k V) ≃ₗ[k] (Idx0 V → k) := homP0Equiv (k := k) hacyc
  let fwdAdd : Transpose P →+
      ((Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V))) :=
    QuotientAddGroup.lift
      (LinearMap.range (HomToSelf.dualMap (canonDelta (k := k) (V := V)))).toAddSubgroup
      ((Submodule.mkQ (LinearMap.range (coordDualDelta (k := k) (V := V)))).comp e1.toLinearMap).toAddMonoidHom
      (by
        rintro _ ⟨φ, rfl⟩
        change Submodule.Quotient.mk (e1 (HomToSelf.dualMap canonDelta φ)) = 0
        rw [Submodule.Quotient.mk_eq_zero, homP1Equiv_dualMap]
        exact ⟨e0 φ, rfl⟩)
  let fwd : Transpose P →ₗ[k]
      ((Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V))) :=
    { toFun := fwdAdd
      map_add' := fwdAdd.map_add
      map_smul' := fun c x => by
        obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (e1 (c • ψ)) = c • Submodule.Quotient.mk (e1 ψ)
        rw [show e1 (c • ψ) = c • e1 ψ from e1.map_smul c ψ]; rfl }
  let bwdAdd : ((Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V))) →+
      Transpose P :=
    QuotientAddGroup.lift (LinearMap.range (coordDualDelta (k := k) (V := V))).toAddSubgroup
      ((QuotientAddGroup.mk' _).comp e1.symm.toLinearMap.toAddMonoidHom)
      (by
        rintro _ ⟨c, rfl⟩
        change Submodule.Quotient.mk
          (p := LinearMap.range (HomToSelf.dualMap (canonDelta (k := k) (V := V))))
          (e1.symm (coordDualDelta c)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨e0.symm c, ?_⟩
        apply e1.injective
        rw [show e1 (HomToSelf.dualMap canonDelta (e0.symm c)) = coordDualDelta (e0 (e0.symm c)) from
          homP1Equiv_dualMap hacyc (e0.symm c),
          show e0 (e0.symm c) = c from e0.apply_symm_apply c,
          show e1 (e1.symm (coordDualDelta c)) = coordDualDelta c from e1.apply_symm_apply _])
  let bwd : ((Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V))) →ₗ[k]
      Transpose P :=
    { toFun := bwdAdd
      map_add' := bwdAdd.map_add
      map_smul' := fun c x => by
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change (Submodule.Quotient.mk (e1.symm (c • g)) : Transpose P) =
          c • (Submodule.Quotient.mk (e1.symm g) : Transpose P)
        rw [show e1.symm (c • g) = c • e1.symm g from e1.symm.map_smul c g]; rfl }
  exact LinearEquiv.ofLinear fwd bwd
    (by
      apply LinearMap.ext; intro x
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (e1 (e1.symm g)) = Submodule.Quotient.mk g
      rw [show e1 (e1.symm g) = g from e1.apply_symm_apply g])
    (by
      apply LinearMap.ext; intro x
      obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change (Submodule.Quotient.mk (e1.symm (e1 ψ)) : Transpose P) =
        (Submodule.Quotient.mk ψ : Transpose P)
      rw [show e1.symm (e1 ψ) = ψ from e1.symm_apply_apply ψ])

/-- Dimension identity at vertex `w₀` from a left `A`-module isomorphism `τ(A) ≃ A`. -/
lemma left_dim_eq_at_vertex [∀ u v : V, Fintype (u ⟶ v)] [DecidableEq V] (hacyc : IsAcyclic V)
    (eL : RestrictLeft k V (AuslanderReitenTranslate k (canonPres (k := k) hacyc)) ≃ₗ[PathAlgebra k V]
          RestrictLeft k V (PathAlgebra k V))
    (w₀ : V) :
    letI : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
    cOut hacyc w₀ + Fintype.card (Idx0W V w₀) =
      Fintype.card (Idx1W V w₀) + Module.finrank k (LinearMap.ker (coordDualDeltaW (k := k) w₀)) := by
  classical
  letI : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
  let P := canonPres (k := k) hacyc
  letI : Module k (RestrictLeft k V (AuslanderReitenTranslate k P)) :=
    Module.compHom _ (algebraMap k (PathAlgebra k V))
  letI : IsScalarTower k (PathAlgebra k V) (RestrictLeft k V (AuslanderReitenTranslate k P)) :=
    ⟨fun c r x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  letI : Module k (RestrictLeft k V (PathAlgebra k V)) :=
    Module.compHom _ (algebraMap k (PathAlgebra k V))
  letI : IsScalarTower k (PathAlgebra k V) (RestrictLeft k V (PathAlgebra k V)) :=
    ⟨fun c r x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  have hfin := finrank_idem_eq_of_linearEquiv (k := k) eL (vertIdem (k := k) w₀)
  -- RHS: `finrank` of `vertIdem w₀ • A` equals `cOut hacyc w₀`.
  have hrhs : Module.finrank k
      (LinearMap.range (lmulK (k := k) (M := RestrictLeft k V (PathAlgebra k V)) (vertIdem w₀))) =
      cOut hacyc w₀ := by
    have heq : LinearMap.range (lmulK (k := k) (M := RestrictLeft k V (PathAlgebra k V)) (vertIdem w₀)) ≃ₗ[k]
        ({ p : QPath V // p.1 = w₀ } → k) :=
      { toFun := fun x p => x.1.toFinsupp p.1
        invFun := fun f =>
          ⟨⟨∑ p : { p : QPath V // p.1 = w₀ }, Finsupp.single p.1 (f p)⟩,
           ⟨⟨∑ p : { p : QPath V // p.1 = w₀ }, Finsupp.single p.1 (f p)⟩, by
             change (vertIdem (k := k) w₀ ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) •
               (⟨∑ p : { p : QPath V // p.1 = w₀ }, Finsupp.single p.1 (f p)⟩ : PathAlgebra k V) = _
             rw [← MulOpposite.op_one, regularAction_tmul, mul_one]
             have hsum : (⟨∑ p : { p : QPath V // p.1 = w₀ }, Finsupp.single p.1 (f p)⟩ : PathAlgebra k V) =
                 ∑ p : { p : QPath V // p.1 = w₀ }, PathAlgebra.ofPath p.1.2.2 (f p) := by
               apply PathAlgebra.ext
               have : ∀ s : Finset { p : QPath V // p.1 = w₀ },
                   (∑ p ∈ s, PathAlgebra.ofPath (k := k) p.1.2.2 (f p)).toFinsupp =
                   ∑ p ∈ s, Finsupp.single p.1 (f p) := by
                 intro s
                 induction s using Finset.induction_on with
                 | empty => rfl
                 | insert a s ha ih =>
                   rw [Finset.sum_insert ha, Finset.sum_insert ha]
                   change (PathAlgebra.ofPath a.1.2.2 (f a)).toFinsupp + _ = _
                   rw [ih]; rfl
               exact (this Finset.univ).symm
             rw [hsum, Finset.mul_sum]
             refine Finset.sum_congr rfl fun ⟨⟨u, v, p⟩, hu⟩ _ => ?_
             dsimp at hu; subst hu
             exact vertIdem_mul_ofPath_same p (f _)⟩⟩
        left_inv := fun ⟨x, y, hy⟩ => by
          apply Subtype.ext
          apply PathAlgebra.ext
          ext q
          change (∑ p : { p : QPath V // p.1 = w₀ }, Finsupp.single p.1 (x.toFinsupp p.1)) q =
            x.toFinsupp q
          rw [Finsupp.finsetSum_apply]
          by_cases hq : q.1 = w₀
          · rw [Finset.sum_eq_single ⟨q, hq⟩]
            · simp
            · intro p _ hne
              rw [Finsupp.single_apply, if_neg (fun h => hne (Subtype.ext h))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hzero : x.toFinsupp q = 0 := by
              rw [← hy]
              let yA : PathAlgebra k V := y
              change ((vertIdem (k := k) w₀ ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) • yA).toFinsupp q = 0
              rw [← MulOpposite.op_one, regularAction_tmul, mul_one]
              have hy_eq : yA = ∑ p ∈ yA.toFinsupp.support, PathAlgebra.ofPath p.2.2 (yA.toFinsupp p) := by
                apply PathAlgebra.ext
                have : ∀ s : Finset (QPath V),
                    (∑ p ∈ s, PathAlgebra.ofPath (k := k) p.2.2 (yA.toFinsupp p)).toFinsupp =
                    ∑ p ∈ s, Finsupp.single p (yA.toFinsupp p) := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => rfl
                  | insert a s ha ih =>
                    rw [Finset.sum_insert ha, Finset.sum_insert ha]
                    change (PathAlgebra.ofPath a.2.2 _).toFinsupp + _ = _
                    rw [ih]; rfl
                rw [this]
                exact (Finsupp.sum_single yA.toFinsupp).symm
              rw [hy_eq, Finset.mul_sum]
              have htoF : ∀ s : Finset (QPath V),
                  (∑ p ∈ s, vertIdem (k := k) w₀ * PathAlgebra.ofPath p.2.2 (yA.toFinsupp p)).toFinsupp q =
                  ∑ p ∈ s, (vertIdem (k := k) w₀ * PathAlgebra.ofPath p.2.2 (yA.toFinsupp p)).toFinsupp q := by
                intro s
                change pathAlgebraEquivFinsupp (∑ p ∈ s, _) q = _
                rw [map_sum, Finsupp.finsetSum_apply]; rfl
              rw [htoF]
              refine Finset.sum_eq_zero fun p _ => ?_
              by_cases hp : p.1 = w₀
              · rcases p with ⟨u, v, p⟩; dsimp at hp; subst u
                rw [vertIdem_mul_ofPath_same]
                change Finsupp.single (⟨w₀, v, p⟩ : QPath V) _ q = 0
                rw [Finsupp.single_apply, if_neg (fun h => hq (congrArg Sigma.fst h).symm)]
              · rw [vertIdem_mul_ofPath_ne _ _ (Ne.symm hp)]; rfl
            rw [hzero]
            refine Finset.sum_eq_zero fun p _ => ?_
            rw [Finsupp.single_apply, if_neg (fun h => hq (by rw [← h]; exact p.2))]
        right_inv := fun f => by
          funext ⟨q, hq⟩
          change (∑ p : { p : QPath V // p.1 = w₀ }, Finsupp.single p.1 (f p)) q = f ⟨q, hq⟩
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨q, hq⟩]
          · simp
          · intro p _ hne
            rw [Finsupp.single_apply, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact (h (Finset.mem_univ _)).elim
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => by
          funext p
          let xA : PathAlgebra k V := x.1
          change ((algebraMap k (PathAlgebra k V) c ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) • xA).toFinsupp p.1 =
            c * xA.toFinsupp p.1
          rw [← MulOpposite.op_one, regularAction_tmul, mul_one, ← Algebra.smul_def]
          rfl }
    rw [heq.finrank_eq, Module.finrank_pi]
    let eQ : { p : QPath V // p.1 = w₀ } ≃ Σ w : V, Quiver.Path w₀ w :=
      { toFun := fun ⟨⟨u, w, p⟩, hu⟩ => ⟨w, pathCastSrc hu.symm p⟩
        invFun := fun ⟨w, p⟩ => ⟨⟨w₀, w, p⟩, rfl⟩
        left_inv := fun ⟨⟨u, w, p⟩, hu⟩ => by subst hu; rfl
        right_inv := fun ⟨w, p⟩ => rfl }
    rw [Fintype.card_congr eQ, Fintype.card_sigma]
    rfl
  -- LHS: compute `finrank` of `vertIdem w₀ • τ(canonPres)` via `coordDualDeltaW w₀`.
  let htr : Transpose P ≃ₗ[k] ((Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V))) :=
    transposeEquivCoord (k := k) hacyc
  -- Project `Idx1 V → k` onto `w = w₀` and descend to quotient.
  let proj1 : (Idx1 V → k) →ₗ[k] (Idx1 V → k) :=
    { toFun := fun g idx => if idx.2.2.1 = w₀ then g idx else 0
      map_add' := fun _ _ => by funext idx; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ => by funext idx; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hproj1_idem : proj1.comp proj1 = proj1 := by
    ext g idx; dsimp [proj1]; split_ifs <;> simp
  have hproj1_range : Submodule.map proj1 (LinearMap.range (coordDualDelta (k := k) (V := V))) ≤
      LinearMap.range (coordDualDelta (k := k) (V := V)) := by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun idx => if idx.2.2.1 = w₀ then c idx else 0, ?_⟩
    funext ⟨u, ⟨i, j, a⟩, w, q, p⟩
    dsimp [proj1, coordDualDelta]
    by_cases hw : w = w₀
    · subst hw; simp
    · simp only [hw, ↓reduceIte]
      cases splitFirstArrow a p <;> cases splitLastArrow a q <;> simp
  let projQ : ((Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V))) →ₗ[k]
      ((Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V))) :=
    Submodule.mapQ _ _ proj1 (Submodule.map_le_iff_le_comap.mp hproj1_range)
  have hprojQ_idem : projQ.comp projQ = projQ := by
    apply LinearMap.ext; intro x
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (proj1 (proj1 g)) = Submodule.Quotient.mk (proj1 g)
    rw [show proj1 (proj1 g) = proj1 g from LinearMap.congr_fun hproj1_idem g]
  -- Directly relate `lsmul (vertIdem w₀)` on `RestrictLeft (AuslanderReitenTranslate k P)`
  -- to `projQ.dualMap` via a `k`-linear equivalence on `RestrictLeft`.
  have htau_eq : Module.finrank k
      (LinearMap.range (lmulK (k := k) (M := RestrictLeft k V (AuslanderReitenTranslate k P)) (vertIdem w₀))) =
      Module.finrank k (LinearMap.range projQ.dualMap) := by
    let eD : RestrictLeft k V (AuslanderReitenTranslate k P) ≃ₗ[k]
        Module.Dual k ((Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V))) :=
      { toFun := fun ψ => ψ.toLinearMap.comp htr.symm.toLinearMap
        invFun := fun φ => ⟨φ.comp htr.toLinearMap⟩
        left_inv := fun ψ => AuslanderReitenTranslate.ext fun x => by simp
        right_inv := fun φ => by ext x; simp
        map_add' := fun _ _ => rfl
        map_smul' := fun c ψ => by
          apply LinearMap.ext; intro x
          change ψ.toLinearMap (MulOpposite.op (algebraMap k (PathAlgebra k V) c ⊗ₜ[k]
              (1 : (PathAlgebra k V)ᵐᵒᵖ)) • htr.symm x) = c * ψ.toLinearMap (htr.symm x)
          have halg : MulOpposite.op (algebraMap k (PathAlgebra k V) c ⊗ₜ[k]
              (1 : (PathAlgebra k V)ᵐᵒᵖ)) = algebraMap k (EnvelopingAlgebra k V)ᵐᵒᵖ c := rfl
          rw [halg]
          exact ψ.toLinearMap.map_smul c (htr.symm x) }
    have hmap : Submodule.map eD.toLinearMap
        (LinearMap.range (lmulK (k := k) (M := RestrictLeft k V (AuslanderReitenTranslate k P)) (vertIdem w₀))) =
        LinearMap.range projQ.dualMap := by
      have hcomm : ∀ (ψ : RestrictLeft k V (AuslanderReitenTranslate k P)),
          eD (vertIdem (k := k) w₀ • ψ) = projQ.dualMap (eD ψ) := by
        intro ψ
        apply LinearMap.ext; intro x
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change ψ.toLinearMap (MulOpposite.op (vertIdem w₀ ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) •
            htr.symm (Submodule.Quotient.mk g)) =
          ψ.toLinearMap (htr.symm (Submodule.Quotient.mk (proj1 g)))
        congr 1
        apply htr.injective
        rw [htr.apply_symm_apply]
        have hmk : htr.symm (Submodule.Quotient.mk g) =
            Submodule.Quotient.mk ((homP1Equiv hacyc).symm g) := rfl
        rw [hmk]
        change htr (Submodule.Quotient.mk (MulOpposite.op (vertIdem w₀ ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) •
            (homP1Equiv hacyc).symm g)) = Submodule.Quotient.mk (proj1 g)
        change Submodule.Quotient.mk (homP1Equiv hacyc (MulOpposite.op (vertIdem (k := k) w₀ ⊗ₜ[k]
            (1 : (PathAlgebra k V)ᵐᵒᵖ)) • (homP1Equiv hacyc).symm g)) = Submodule.Quotient.mk (proj1 g)
        rw [homP1Equiv_op_vertIdemLeft (k := k) hacyc w₀, LinearEquiv.apply_symm_apply]
        congr 1; funext idx; dsimp [proj1]; split_ifs <;> rfl
      ext φ
      simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩
        exact ⟨eD ψ, (hcomm ψ).symm⟩
      · rintro ⟨φ₀, rfl⟩
        exact ⟨vertIdem (k := k) w₀ • eD.symm φ₀, ⟨eD.symm φ₀, rfl⟩, by
          change eD (vertIdem (k := k) w₀ • eD.symm φ₀) = projQ.dualMap φ₀
          rw [hcomm, eD.apply_symm_apply]⟩
    rw [← hmap]
    exact (Submodule.equivMapOfInjective eD.toLinearMap eD.injective _).finrank_eq
  -- Identify `LinearMap.range projQ` with `(Idx1W V w₀ → k) ⧸ LinearMap.range (coordDualDeltaW w₀)`.
  have hrange_projQ : LinearMap.range projQ ≃ₗ[k]
      ((Idx1W V w₀ → k) ⧸ LinearMap.range (coordDualDeltaW (k := k) w₀)) := by
    let res1 : (Idx1 V → k) →ₗ[k] (Idx1W V w₀ → k) :=
      { toFun := fun g x => g x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ext1 : (Idx1W V w₀ → k) →ₗ[k] (Idx1 V → k) :=
      { toFun := fun g idx => if h : idx.2.2.1 = w₀ then g ⟨idx, h⟩ else 0
        map_add' := fun _ _ => by funext idx; dsimp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun _ _ => by funext idx; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    have hres_map : Submodule.map res1 (LinearMap.range (coordDualDelta (k := k) (V := V))) ≤
        LinearMap.range (coordDualDeltaW (k := k) w₀) := by
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨fun x => c x.1, by funext ⟨⟨u, ⟨i, j, a⟩, w, q, p⟩, hw⟩; rfl⟩
    have hext_map : Submodule.map ext1 (LinearMap.range (coordDualDeltaW (k := k) w₀)) ≤
        LinearMap.range (coordDualDelta (k := k) (V := V)) := by
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨fun idx => if h : idx.2.2.1 = w₀ then c ⟨idx, h⟩ else 0, ?_⟩
      funext ⟨u, ⟨i, j, a⟩, w, q, p⟩
      dsimp [ext1, coordDualDelta, coordDualDeltaW]
      by_cases hw : w = w₀
      · subst hw; simp
      · simp only [hw, ↓reduceDIte]
        cases splitFirstArrow a p <;> cases splitLastArrow a q <;> simp
    let fwd : LinearMap.range projQ →ₗ[k]
        ((Idx1W V w₀ → k) ⧸ LinearMap.range (coordDualDeltaW (k := k) w₀)) :=
      (Submodule.mapQ _ _ res1 (Submodule.map_le_iff_le_comap.mp hres_map)).comp (LinearMap.range projQ).subtype
    let bwd : ((Idx1W V w₀ → k) ⧸ LinearMap.range (coordDualDeltaW (k := k) w₀)) →ₗ[k]
        LinearMap.range projQ :=
      (Submodule.mapQ _ _ ext1 (Submodule.map_le_iff_le_comap.mp hext_map)).codRestrict (LinearMap.range projQ) fun z => by
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        refine ⟨Submodule.Quotient.mk (ext1 g), ?_⟩
        change Submodule.Quotient.mk (proj1 (ext1 g)) = Submodule.Quotient.mk (ext1 g)
        congr 1; funext idx; dsimp [proj1, ext1]; split_ifs <;> rfl
    refine LinearEquiv.ofLinear fwd bwd ?_ ?_
    · apply LinearMap.ext; intro x
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (res1 (ext1 g)) = Submodule.Quotient.mk g
      congr 1; funext ⟨idx, h⟩; dsimp [res1, ext1]; simp [h]
    · apply LinearMap.ext; rintro ⟨z, y, rfl⟩
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      apply Subtype.ext
      change Submodule.Quotient.mk (ext1 (res1 (proj1 g))) = Submodule.Quotient.mk (proj1 g)
      congr 1; funext idx; dsimp [ext1, res1, proj1]; split_ifs <;> rfl
  have h1 : cOut hacyc w₀ =
      Module.finrank k ((Idx1W V w₀ → k) ⧸ LinearMap.range (coordDualDeltaW (k := k) w₀)) := by
    rw [← hrhs, ← hfin, htau_eq, finrank_dual_idempotent projQ hprojQ_idem, hrange_projQ.finrank_eq]
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (coordDualDeltaW (k := k) w₀))
  have hrk := LinearMap.finrank_range_add_finrank_ker (coordDualDeltaW (k := k) w₀)
  rw [Module.finrank_pi] at hq hrk
  omega

/-! ### Vanishing of `ker (coordDualDeltaW w₀)` via connected component analysis -/

omit [Fintype V] in
/-- Directed paths stay inside a single weakly connected component. -/
lemma mk_eq_of_path {u v : V} (p : Quiver.Path u v) :
    Quiver.WeaklyConnectedComponent.mk u = Quiver.WeaklyConnectedComponent.mk v := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    exact ih.trans (Quotient.sound ⟨Quiver.Path.cons (V := Quiver.Symmetrify V) .nil (Sum.inl e)⟩)

omit [Fintype V] in
/-- Reachability by undirected paths (i.e. paths in `Quiver.Symmetrify V`). -/
lemma mem_of_weaklyConnected_closed {S : Set V}
    (h_fwd : ∀ {a b : V}, a ∈ S → Nonempty (a ⟶ b) → b ∈ S)
    (h_bwd : ∀ {a b : V}, b ∈ S → Nonempty (a ⟶ b) → a ∈ S)
    {u v : V} (hu : u ∈ S)
    (heq : Quiver.WeaklyConnectedComponent.mk u = Quiver.WeaklyConnectedComponent.mk v) :
    v ∈ S := by
  obtain ⟨p⟩ := Quotient.exact heq
  clear heq
  induction p with
  | nil => exact hu
  | cons p e ih =>
    rcases e with e | e
    · exact h_fwd ih ⟨e⟩
    · exact h_bwd ih ⟨e⟩

/-- Split a path `p : Quiver.Path u v` at step `t ≤ p.length` into a vertex `x`,
a prefix of length `t`, and a suffix. -/
def pathSplit {u : V} : ∀ {v : V} (p : Quiver.Path u v) (t : ℕ), t ≤ p.length →
    Σ x : V, Quiver.Path u x × Quiver.Path x v
  | _, .nil, _, _ => ⟨u, .nil, .nil⟩
  | c, .cons p' a, t, ht =>
    if h : t ≤ p'.length then
      let s := pathSplit p' t h
      ⟨s.1, s.2.1, s.2.2.cons a⟩
    else
      ⟨c, p'.cons a, .nil⟩

omit [Fintype V] in
lemma pathSplit_comp {u v : V} (p : Quiver.Path u v) (t : ℕ) (ht : t ≤ p.length) :
    (pathSplit p t ht).2.1.comp (pathSplit p t ht).2.2 = p := by
  induction p with
  | nil => rfl
  | cons p' a ih =>
    dsimp only [pathSplit]
    by_cases h : t ≤ p'.length
    · rw [dif_pos h]
      exact congrArg (fun q => q.cons a) (ih h)
    · rw [dif_neg h]; rfl

omit [Fintype V] in
lemma pathSplit_length {u v : V} (p : Quiver.Path u v) (t : ℕ) (ht : t ≤ p.length) :
    (pathSplit p t ht).2.1.length = t := by
  induction p with
  | nil => rw [Quiver.Path.length_nil] at ht; simp [pathSplit]; omega
  | cons p' a ih =>
    dsimp only [pathSplit]
    by_cases h : t ≤ p'.length
    · rw [dif_pos h]; exact ih h
    · rw [dif_neg h]; simp only [Quiver.Path.length_cons] at ht ⊢; omega

omit [Fintype V] in
lemma pathSplit_zero {u v : V} (p : Quiver.Path u v) :
    pathSplit p 0 (Nat.zero_le _) = ⟨u, .nil, p⟩ := by
  induction p with
  | nil => rfl
  | cons p' a ih =>
    dsimp only [pathSplit]
    rw [dif_pos (Nat.zero_le _), ih]

omit [Fintype V] in
lemma pathSplit_last {u v : V} (p : Quiver.Path u v) :
    pathSplit p p.length (le_refl _) = ⟨v, p, .nil⟩ := by
  cases p with
  | nil => rfl
  | cons p' a =>
    dsimp only [pathSplit]
    rw [dif_neg (by simp)]

omit [Fintype V] in
lemma pathSplit_unique {u v x₁ x₂ : V} {p : Quiver.Path u v}
    {q₁ : Quiver.Path u x₁} {s₁ : Quiver.Path x₁ v}
    {q₂ : Quiver.Path u x₂} {s₂ : Quiver.Path x₂ v}
    (hc1 : q₁.comp s₁ = p) (hc2 : q₂.comp s₂ = p) (hl : q₁.length = q₂.length) :
    (⟨x₁, q₁, s₁⟩ : Σ x : V, Quiver.Path u x × Quiver.Path x v) = ⟨x₂, q₂, s₂⟩ := by
  induction s₁ generalizing x₂ q₂ with
  | nil =>
    cases s₂ with
    | nil =>
      simp only [Quiver.Path.comp_nil] at hc1 hc2
      subst hc1; subst hc2; rfl
    | cons s₂' e₂ =>
      have hl1 := congrArg Quiver.Path.length hc1
      have hl2 := congrArg Quiver.Path.length hc2
      simp only [Quiver.Path.comp_nil, Quiver.Path.length_comp, Quiver.Path.length_cons] at hl1 hl2
      omega
  | @cons b₁ c₁ s₁' e₁ ih =>
    cases s₂ with
    | nil =>
      have hl1 := congrArg Quiver.Path.length hc1
      have hl2 := congrArg Quiver.Path.length hc2
      simp only [Quiver.Path.comp_nil, Quiver.Path.length_comp, Quiver.Path.length_cons] at hl1 hl2
      omega
    | @cons b₂ c₂ s₂' e₂ =>
      simp only [Quiver.Path.comp_cons] at hc1 hc2
      have heq : (q₁.comp s₁').cons e₁ = (q₂.comp s₂').cons e₂ := hc1.trans hc2.symm
      obtain ⟨rfl, hp', he⟩ := path_cons_inj heq
      rw [eq_of_heq he]
      have hsub := ih rfl (eq_of_heq hp').symm hl
      have hx : x₁ = x₂ := congrArg Sigma.fst hsub
      subst hx
      have hpair : (q₁, s₁') = (q₂, s₂') := eq_of_heq (Sigma.mk.inj_iff.mp hsub).2
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rfl

/-- Vertex at position `t` along a path `p : Quiver.Path u v`. -/
def pathVertAt {u v : V} (p : Quiver.Path u v) (t : Fin (p.length + 1)) : V :=
  (pathSplit p t.1 (Nat.lt_succ_iff.mp t.2)).1

/-- Prefix of `p` ending at `pathVertAt p t`. -/
def pathPrefixAt {u v : V} (p : Quiver.Path u v) (t : Fin (p.length + 1)) :
    Quiver.Path u (pathVertAt p t) :=
  (pathSplit p t.1 (Nat.lt_succ_iff.mp t.2)).2.1

/-- Suffix of `p` starting at `pathVertAt p t`. -/
def pathSuffixAt {u v : V} (p : Quiver.Path u v) (t : Fin (p.length + 1)) :
    Quiver.Path (pathVertAt p t) v :=
  (pathSplit p t.1 (Nat.lt_succ_iff.mp t.2)).2.2

omit [Fintype V] in
lemma pathPrefix_comp_suffix {u v : V} (p : Quiver.Path u v) (t : Fin (p.length + 1)) :
    (pathPrefixAt p t).comp (pathSuffixAt p t) = p :=
  pathSplit_comp p t.1 (Nat.lt_succ_iff.mp t.2)

omit [Fintype V] in
lemma pathPrefixAt_length {u v : V} (p : Quiver.Path u v) (t : Fin (p.length + 1)) :
    (pathPrefixAt p t).length = t.1 :=
  pathSplit_length p t.1 (Nat.lt_succ_iff.mp t.2)

omit [Fintype V] in
lemma pathVertAt_zero {u v : V} (p : Quiver.Path u v) :
    pathVertAt p ⟨0, Nat.succ_pos _⟩ = u := by
  unfold pathVertAt; rw [pathSplit_zero]

omit [Fintype V] in
lemma pathVertAt_last {u v : V} (p : Quiver.Path u v) :
    pathVertAt p ⟨p.length, Nat.lt_succ_self _⟩ = v := by
  unfold pathVertAt; rw [pathSplit_last]

omit [Fintype V] in
lemma pathVertAt_injective (hacyc : IsAcyclic V) {u v : V} (p : Quiver.Path u v) :
    Function.Injective (pathVertAt p) := by
  intro t₁ t₂ heq
  by_contra hne
  have hlt_or : t₁.1 < t₂.1 ∨ t₂.1 < t₁.1 := by
    have : t₁.1 ≠ t₂.1 := fun h => hne (Fin.ext h)
    omega
  have hno : ∀ (a b : Fin (p.length + 1)), pathVertAt p a = pathVertAt p b → a.1 < b.1 → False := by
    intro a b hab hlt
    let q₂ := pathPrefixAt p b
    have hq₂len : q₂.length = b.1 := pathPrefixAt_length p b
    have hle : a.1 ≤ q₂.length := by omega
    let s := pathSplit q₂ a.1 hle
    have hs_comp : s.2.1.comp (s.2.2.comp (pathSuffixAt p b)) = p := by
      rw [← Quiver.Path.comp_assoc, pathSplit_comp q₂ a.1 hle, pathPrefix_comp_suffix p b]
    have hs_len : s.2.1.length = (pathPrefixAt p a).length := by
      rw [pathSplit_length q₂ a.1 hle, pathPrefixAt_length p a]
    have huniq := pathSplit_unique hs_comp (pathPrefix_comp_suffix p a) hs_len
    have hs1 : s.1 = pathVertAt p a := congrArg Sigma.fst huniq
    have hs_cyc : s.1 = pathVertAt p b := hs1.trans hab
    have hlen_s2 : s.2.2.length = b.1 - a.1 := by
      have hl := congrArg Quiver.Path.length (pathSplit_comp q₂ a.1 hle)
      have hl1 : s.2.1.length = a.1 := pathSplit_length q₂ a.1 hle
      change (s.2.1.comp s.2.2).length = q₂.length at hl
      rw [Quiver.Path.length_comp, hl1, hq₂len] at hl
      omega
    have h0 := hacyc s.1 (pathCastTgt hs_cyc.symm s.2.2)
    have hcast_len : ∀ {x y z : V} (h : y = z) (q : Quiver.Path x y),
        (pathCastTgt h q).length = q.length := by
      intro x y z h q; subst h; rfl
    rw [hcast_len, hlen_s2] at h0
    omega
  rcases hlt_or with h | h
  · exact hno t₁ t₂ heq h
  · exact hno t₂ t₁ heq.symm h

omit [Fintype V] in
lemma path_eq_cons_of_length_succ {u v : V} (q : Quiver.Path u v) {t : ℕ} (hl : q.length = t + 1) :
    ∃ (x : V) (q' : Quiver.Path u x) (e : x ⟶ v), q = q'.cons e ∧ q'.length = t := by
  cases q with
  | nil => simp at hl
  | cons q' e => exact ⟨_, q', e, rfl, by simp at hl; omega⟩

omit [Fintype V] in
/-- For `t < p.length`, there exists an arrow `pathVertAt p t ⟶ pathVertAt p (t + 1)`
compatible with `pathPrefixAt` and `pathSuffixAt`. -/
lemma pathSplit_step {u v : V} (p : Quiver.Path u v) (t : ℕ) (ht : t < p.length) :
    ∃ a : pathVertAt p ⟨t, by omega⟩ ⟶ pathVertAt p ⟨t + 1, by omega⟩,
      pathPrefixAt p ⟨t + 1, by omega⟩ = (pathPrefixAt p ⟨t, by omega⟩).cons a ∧
      pathSuffixAt p ⟨t, by omega⟩ = a.toPath.comp (pathSuffixAt p ⟨t + 1, by omega⟩) := by
  have hlen : (pathPrefixAt p ⟨t + 1, by omega⟩).length = t + 1 :=
    pathPrefixAt_length p ⟨t + 1, by omega⟩
  obtain ⟨x, q', e, hpref, hq'len⟩ := path_eq_cons_of_length_succ (pathPrefixAt p ⟨t + 1, by omega⟩) hlen
  have hcomp : q'.comp (e.toPath.comp (pathSuffixAt p ⟨t + 1, by omega⟩)) = p := by
    have : q'.comp (e.toPath.comp (pathSuffixAt p ⟨t + 1, by omega⟩)) =
        (q'.cons e).comp (pathSuffixAt p ⟨t + 1, by omega⟩) := by
      rw [← Quiver.Path.comp_assoc]; rfl
    rw [this, ← hpref, pathPrefix_comp_suffix]
  have huniq := pathSplit_unique hcomp (pathPrefix_comp_suffix p ⟨t, by omega⟩)
    (by rw [hq'len, pathPrefixAt_length])
  have hcast : ∀ {y : V} (q₀ : Quiver.Path u y) (s₀ : Quiver.Path y v)
      (heq : (⟨x, q', e.toPath.comp (pathSuffixAt p ⟨t + 1, by omega⟩)⟩ :
        Σ z : V, Quiver.Path u z × Quiver.Path z v) = ⟨y, q₀, s₀⟩),
      ∃ a : y ⟶ pathVertAt p ⟨t + 1, by omega⟩,
        pathPrefixAt p ⟨t + 1, by omega⟩ = q₀.cons a ∧
        s₀ = a.toPath.comp (pathSuffixAt p ⟨t + 1, by omega⟩) := by
    intro y q₀ s₀ heq
    have hx : x = y := congrArg Sigma.fst heq
    subst hx
    have hpair : (q', e.toPath.comp (pathSuffixAt p ⟨t + 1, by omega⟩)) = (q₀, s₀) :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    rcases Prod.mk.inj hpair with ⟨rfl, hs⟩
    exact ⟨e, hpref, hs.symm⟩
  exact hcast (pathPrefixAt p ⟨t, by omega⟩) (pathSuffixAt p ⟨t, by omega⟩) huniq

/-- Canonical step arrow along `p` from index `t` to `t + 1`. -/
noncomputable def pathStepArrow {u v : V} (p : Quiver.Path u v) (t : ℕ) (ht : t < p.length) :
    pathVertAt p ⟨t, by omega⟩ ⟶ pathVertAt p ⟨t + 1, by omega⟩ :=
  (pathSplit_step p t ht).choose

omit [Fintype V] in
lemma pathPrefixAt_succ {u v : V} (p : Quiver.Path u v) (t : ℕ) (ht : t < p.length) :
    pathPrefixAt p ⟨t + 1, by omega⟩ =
      (pathPrefixAt p ⟨t, by omega⟩).cons (pathStepArrow p t ht) :=
  (pathSplit_step p t ht).choose_spec.1

omit [Fintype V] in
lemma pathSuffixAt_step {u v : V} (p : Quiver.Path u v) (t : ℕ) (ht : t < p.length) :
    pathSuffixAt p ⟨t, by omega⟩ =
      (pathStepArrow p t ht).toPath.comp (pathSuffixAt p ⟨t + 1, by omega⟩) :=
  (pathSplit_step p t ht).choose_spec.2

/-- Decompose a path into either `nil` or its first arrow followed by the remaining path. -/
def splitFirst {u : V} : ∀ {w : V}, Quiver.Path u w →
    PLift (u = w) ⊕ Σ x : V, (u ⟶ x) × Quiver.Path x w
  | _, .nil => Sum.inl ⟨rfl⟩
  | _, .cons p' e =>
    match splitFirst p' with
    | Sum.inl ⟨h⟩ => Sum.inr ⟨_, h ▸ e, .nil⟩
    | Sum.inr ⟨x, a, q⟩ => Sum.inr ⟨x, a, q.cons e⟩

omit [Fintype V] in
lemma splitFirst_inv {u w : V} (p : Quiver.Path u w) :
    (match splitFirst p with
     | Sum.inl ⟨h⟩ => h ▸ Quiver.Path.nil
     | Sum.inr ⟨_, a, q⟩ => a.toPath.comp q) = p := by
  induction p with
  | nil => rfl
  | cons p' e ih =>
    dsimp [splitFirst]
    cases hs : splitFirst p' with
    | inl h =>
      rcases h with ⟨rfl⟩
      rw [hs] at ih
      dsimp at ih
      subst ih; rfl
    | inr val =>
      rcases val with ⟨x, a, q⟩
      rw [hs] at ih
      dsimp at ih ⊢
      rw [ih]

omit [Fintype V] in
lemma splitFirst_comp {u x w : V} (a : u ⟶ x) (q : Quiver.Path x w) :
    splitFirst (a.toPath.comp q) = Sum.inr ⟨x, a, q⟩ := by
  induction q with
  | nil => rfl
  | cons q' e ih =>
    rw [Quiver.Path.comp_cons]
    dsimp [splitFirst]
    rw [ih]

/-- If `c ∈ ker (coordDualDeltaW w₀)`, its value is invariant under moving the split point along a path. -/
lemma ker_coordDualDeltaW_const {w₀ : V} {c : Idx0W V w₀ → k}
    (hc : coordDualDeltaW (k := k) w₀ c = 0)
    {u v : V} (q : Quiver.Path u v) (p : Quiver.Path v w₀) :
    c ⟨⟨u, v, w₀, q, p⟩, rfl⟩ = c ⟨⟨u, u, w₀, .nil, q.comp p⟩, rfl⟩ := by
  induction q with
  | nil => simp
  | @cons b d q' a ih =>
    have h0 := congrFun hc ⟨⟨u, ⟨b, d, a⟩, w₀, q'.cons a, a.toPath.comp p⟩, rfl⟩
    dsimp [coordDualDeltaW] at h0
    rw [splitFirstArrow_comp, splitLastArrow_cons] at h0
    have heq : c ⟨⟨u, d, w₀, q'.cons a, p⟩, rfl⟩ = c ⟨⟨u, b, w₀, q', a.toPath.comp p⟩, rfl⟩ :=
      sub_eq_zero.mp h0
    rw [heq, ih (a.toPath.comp p)]
    have hcomp : q'.comp (a.toPath.comp p) = (q'.cons a).comp p := by
      rw [← Quiver.Path.comp_assoc]; rfl
    rw [hcomp]

lemma ker_coordDualDeltaW_out_arrow {w₀ : V} {c : Idx0W V w₀ → k}
    (hc : coordDualDeltaW (k := k) w₀ c = 0)
    {u x y : V} (q : Quiver.Path u x) (p : Quiver.Path x w₀)
    (hne : c ⟨⟨u, x, w₀, q, p⟩, rfl⟩ ≠ 0) (a : x ⟶ y) :
    ∃ p' : Quiver.Path y w₀, p = a.toPath.comp p' := by
  by_contra hno
  have hsp : splitFirstArrow a p = none := by
    cases h : splitFirstArrow a p with
    | none => rfl
    | some p' => exact (hno ⟨p', (splitFirstArrow_eq_some_iff a p p').mp h⟩).elim
  have h0 := congrFun hc ⟨⟨u, ⟨x, y, a⟩, w₀, q.cons a, p⟩, rfl⟩
  dsimp [coordDualDeltaW] at h0
  rw [hsp, splitLastArrow_cons, zero_sub, neg_eq_zero] at h0
  exact hne h0

lemma ker_coordDualDeltaW_in_arrow {w₀ : V} {c : Idx0W V w₀ → k}
    (hc : coordDualDeltaW (k := k) w₀ c = 0)
    {u x y : V} (q : Quiver.Path u x) (p : Quiver.Path x w₀)
    (hne : c ⟨⟨u, x, w₀, q, p⟩, rfl⟩ ≠ 0) (a : y ⟶ x) :
    ∃ q' : Quiver.Path u y, q = q'.cons a := by
  by_contra hno
  have hsp : splitLastArrow a q = none := by
    cases h : splitLastArrow a q with
    | none => rfl
    | some q' => exact (hno ⟨q', (splitLastArrow_eq_some_iff a q q').mp h⟩).elim
  have h0 := congrFun hc ⟨⟨u, ⟨y, x, a⟩, w₀, q, a.toPath.comp p⟩, rfl⟩
  dsimp [coordDualDeltaW] at h0
  rw [splitFirstArrow_comp, hsp, sub_zero] at h0
  exact hne h0

/-- Under `RestrictLeft τ ≃ RestrictLeft A`, `coordDualDeltaW w₀` is injective for every `w₀ : V`. -/
lemma ker_coordDualDeltaW_eq_bot [∀ u v : V, Fintype (u ⟶ v)] [DecidableEq V] (hacyc : IsAcyclic V)
    (eL : RestrictLeft k V (AuslanderReitenTranslate k (canonPres (k := k) hacyc)) ≃ₗ[PathAlgebra k V]
          RestrictLeft k V (PathAlgebra k V))
    (w₀ : V) :
    LinearMap.ker (coordDualDeltaW (k := k) w₀) = ⊥ := by
  classical
  let : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
  rw [eq_bot_iff]
  intro c hc
  by_contra hc_ne
  change c ≠ 0 at hc_ne
  have hex : ∃ idx : Idx0W V w₀, c idx ≠ 0 := by
    by_contra hall
    apply hc_ne; funext idx; by_contra hne; exact hall ⟨idx, hne⟩
  obtain ⟨⟨⟨u, v, w₁, q₀, p₀⟩, hw₁⟩, hne0⟩ := hex
  dsimp at hw₁; subst w₁
  let r : Quiver.Path u w₀ := q₀.comp p₀
  let m : ℕ := r.length + 1
  have hcr : c ⟨⟨u, u, w₀, .nil, r⟩, rfl⟩ ≠ 0 := by
    rwa [← ker_coordDualDeltaW_const hc q₀ p₀]
  have hsplit_ne : ∀ t : Fin m,
      c ⟨⟨u, pathVertAt r t, w₀, pathPrefixAt r t, pathSuffixAt r t⟩, rfl⟩ ≠ 0 := by
    intro t
    rw [ker_coordDualDeltaW_const hc, pathPrefix_comp_suffix]
    exact hcr
  -- Helper: any outgoing arrow from `pathVertAt r t` forces `t + 1 < m` and lands at `pathVertAt r (t + 1)`.
  have hout : ∀ (t : Fin m) (y : V) (a : pathVertAt r t ⟶ y),
      ∃ ht : t.1 + 1 < m, y = pathVertAt r ⟨t.1 + 1, ht⟩ ∧
        (⟨pathVertAt r t, y, a⟩ : QArrow V) = ⟨pathVertAt r t, pathVertAt r ⟨t.1 + 1, ht⟩, pathStepArrow r t.1 (by omega)⟩ := by
    intro t y a
    obtain ⟨p', hp'⟩ := ker_coordDualDeltaW_out_arrow hc (pathPrefixAt r t) (pathSuffixAt r t) (hsplit_ne t) a
    have hlen_suf : (pathSuffixAt r t).length = r.length - t.1 := by
      have hl := congrArg Quiver.Path.length (pathPrefix_comp_suffix r t)
      rw [Quiver.Path.length_comp, pathPrefixAt_length] at hl; omega
    have hlt : t.1 + 1 < m := by
      have hl := congrArg Quiver.Path.length hp'
      rw [Quiver.Path.length_comp, Quiver.Path.length_toPath] at hl
      omega
    have hstep_suf : pathSuffixAt r t =
        (pathStepArrow r t.1 (by omega)).toPath.comp (pathSuffixAt r ⟨t.1 + 1, hlt⟩) :=
      pathSuffixAt_step r t.1 (by omega)
    rw [hstep_suf] at hp'
    have ⟨ha, _⟩ := path_first_arrow_unique hp'.symm
    exact ⟨hlt, congrArg (fun z => z.2.1) ha, ha⟩
  -- Symmetric helper for incoming arrows into `pathVertAt r t`.
  have hin : ∀ (t : Fin m) (y : V) (a : y ⟶ pathVertAt r t),
      ∃ ht : 0 < t.1, y = pathVertAt r ⟨t.1 - 1, by omega⟩ := by
    intro t y a
    obtain ⟨q', hq'⟩ := ker_coordDualDeltaW_in_arrow hc (pathPrefixAt r t) (pathSuffixAt r t) (hsplit_ne t) a
    have hpos : 0 < t.1 := by
      have hl := congrArg Quiver.Path.length hq'
      rw [pathPrefixAt_length, Quiver.Path.length_cons] at hl; omega
    have hlt_prev : t.1 - 1 < r.length := by omega
    have ht_eq : (⟨t.1 - 1 + 1, by omega⟩ : Fin m) = t := Fin.ext (by dsimp; omega)
    have hstep := pathPrefixAt_succ r (t.1 - 1) hlt_prev
    have hq_eq : (⟨u, pathVertAt r ⟨t.1 - 1 + 1, by omega⟩,
        (pathPrefixAt r ⟨t.1 - 1, by omega⟩).cons (pathStepArrow r (t.1 - 1) hlt_prev)⟩ : QPath V) =
        ⟨u, pathVertAt r t, q'.cons a⟩ := by
      rw [← hstep, ← hq', ht_eq]
    have hpenult : ∀ {x₁ x₂ w₁ w₂ : V} {p₁ : Quiver.Path u x₁} {p₂ : Quiver.Path u x₂}
        {e₁ : x₁ ⟶ w₁} {e₂ : x₂ ⟶ w₂},
        (⟨u, w₁, p₁.cons e₁⟩ : QPath V) = ⟨u, w₂, p₂.cons e₂⟩ → x₁ = x₂ := by
      intro x₁ x₂ w₁ w₂ p₁ p₂ e₁ e₂ h
      have hw : w₁ = w₂ := congrArg (fun z => z.2.1) h
      subst hw
      have h1 := Sigma.mk.inj_iff.mp h
      have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
      exact (path_cons_inj (eq_of_heq h2.2)).1
    exact ⟨hpos, (hpenult hq_eq).symm⟩
  -- Now every vertex `x` in `comp := WeaklyConnectedComponent.mk w₀` equals `pathVertAt r t` for a unique `t : Fin m`.
  let comp := Quiver.WeaklyConnectedComponent.mk w₀
  have hmem_comp : ∀ t : Fin m, Quiver.WeaklyConnectedComponent.mk (pathVertAt r t) = comp :=
    fun t => mk_eq_of_path (pathSuffixAt r t)
  have hcomp_range : ∀ x : V, Quiver.WeaklyConnectedComponent.mk x = comp →
      ∃ t : Fin m, pathVertAt r t = x := by
    intro x hx
    have hclosed : x ∈ Set.range (pathVertAt r) := by
      refine mem_of_weaklyConnected_closed (S := Set.range (pathVertAt r)) ?_ ?_
        ⟨⟨r.length, Nat.lt_succ_self _⟩, pathVertAt_last r⟩ hx.symm
      · rintro a b ⟨t, rfl⟩ ⟨e⟩
        obtain ⟨ht, rfl, _⟩ := hout t b e
        exact ⟨⟨t.1 + 1, ht⟩, rfl⟩
      · rintro a b ⟨t, rfl⟩ ⟨e⟩
        obtain ⟨ht, rfl⟩ := hin t a e
        exact ⟨⟨t.1 - 1, by omega⟩, rfl⟩
    exact hclosed
  -- Compute exact path counts and arrow counts on `comp`.
  have hpath_card : ∀ s t : Fin m,
      pathCount hacyc (pathVertAt r s) (pathVertAt r t) = if s.1 ≤ t.1 then 1 else 0 := by
    intro s t
    unfold pathCount
    by_cases hst : s.1 ≤ t.1
    · rw [if_pos hst]
      -- Existence: take subpath from `s` to `t` along `r`!
      have hex_p : ∃ p : Quiver.Path (pathVertAt r s) (pathVertAt r t), True := by
        -- Induction on `t.1 - s.1` using `pathStepArrow`!
        have hstep_all : ∀ d : ℕ, ∀ hd : s.1 + d < m,
            Nonempty (Quiver.Path (pathVertAt r s) (pathVertAt r ⟨s.1 + d, hd⟩)) := by
          intro d
          induction d with
          | zero => intro hd; exact ⟨.nil⟩
          | succ d ih =>
            intro hd
            obtain ⟨p⟩ := ih (by omega)
            exact ⟨p.cons (pathStepArrow r (s.1 + d) (by omega))⟩
        obtain ⟨p⟩ := hstep_all (t.1 - s.1) (by omega)
        have hteq : (⟨s.1 + (t.1 - s.1), by omega⟩ : Fin m) = t := Fin.ext (by dsimp; omega)
        exact ⟨hteq ▸ p, trivial⟩
      -- Uniqueness: any two paths from `pathVertAt r s` to `pathVertAt r t` are equal because out-degree ≤ 1!
      have huniq : ∀ p₁ p₂ : Quiver.Path (pathVertAt r s) (pathVertAt r t), p₁ = p₂ := by
        have hgen : ∀ (n : ℕ) {y : V} (s' : Fin m) (p₁ p₂ : Quiver.Path (pathVertAt r s') y),
            p₁.length = n → p₁ = p₂ := by
          intro n
          induction n with
          | zero =>
            intro y s' p₁ p₂ hlen
            cases p₁ with
            | nil =>
              cases p₂ with
              | nil => rfl
              | cons q e =>
                have h0 := hacyc _ (q.cons e); simp at h0
            | cons _ _ => simp at hlen
          | succ n ih =>
            intro y s' p₁ p₂ hlen
            have h1 := splitFirst_inv p₁
            have h2 := splitFirst_inv p₂
            cases hs1 : splitFirst p₁ with
            | inl h =>
              rcases h with ⟨rfl⟩
              rw [hs1] at h1; dsimp at h1; rw [← h1] at hlen; simp at hlen
            | inr v1 =>
              rcases v1 with ⟨x₁, a₁, q₁⟩
              rw [hs1] at h1; dsimp at h1
              cases hs2 : splitFirst p₂ with
              | inl h =>
                rcases h with ⟨rfl⟩
                have h0 := hacyc _ p₁; rw [h0] at hlen; omega
              | inr v2 =>
                rcases v2 with ⟨x₂, a₂, q₂⟩
                rw [hs2] at h2; dsimp at h2
                obtain ⟨hs1', rfl, ha1⟩ := hout s' x₁ a₁
                obtain ⟨hs2', rfl, ha2⟩ := hout s' x₂ a₂
                have haeq : (⟨pathVertAt r s', pathVertAt r ⟨s'.1 + 1, hs1'⟩, a₁⟩ : QArrow V) =
                    ⟨pathVertAt r s', pathVertAt r ⟨s'.1 + 1, hs2'⟩, a₂⟩ := ha1.trans ha2.symm
                have ha_eq : a₁ = a₂ := by
                  have h1' := Sigma.mk.inj_iff.mp haeq
                  have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
                  exact eq_of_heq h2'.2
                subst ha_eq
                have hqlen : q₁.length = n := by
                  rw [← h1, Quiver.Path.length_comp, Quiver.Path.length_toPath] at hlen; omega
                have hqeq := ih ⟨s'.1 + 1, hs1'⟩ q₁ q₂ hqlen
                rw [← h1, ← h2, hqeq]
        exact fun p₁ p₂ => hgen p₁.length s p₁ p₂ rfl
      obtain ⟨p, _⟩ := hex_p
      exact @Fintype.card_eq_one_iff _ (fintypePath hacyc _ _) |>.mpr ⟨p, fun q => huniq q p⟩
    · rw [if_neg hst]
      apply @Fintype.card_eq_zero_iff _ (fintypePath hacyc _ _) |>.mpr
      constructor
      intro p
      -- Any path starting at `pathVertAt r s` only increases index, contradicting `t.1 < s.1`!
      have hinc : ∀ {y : V} (q : Quiver.Path (pathVertAt r s) y),
          ∃ t' : Fin m, pathVertAt r t' = y ∧ s.1 ≤ t'.1 := by
        intro y q
        induction q with
        | nil => exact ⟨s, rfl, le_refl _⟩
        | cons q' e ih =>
          obtain ⟨t', rfl, hle⟩ := ih
          obtain ⟨ht', rfl, _⟩ := hout t' _ e
          exact ⟨⟨t'.1 + 1, ht'⟩, rfl, by dsimp; omega⟩
      obtain ⟨t', ht', hle⟩ := hinc p
      have heq := pathVertAt_injective hacyc r ht'
      rw [heq] at hle
      exact hst hle
  -- From `hpath_card`, every vertex outside `comp` has 0 paths to/from `comp`.
  have hcomp_zero : ∀ x y : V,
      Quiver.WeaklyConnectedComponent.mk x ≠ Quiver.WeaklyConnectedComponent.mk y →
      pathCount hacyc x y = 0 := by
    intro x y hne
    unfold pathCount
    apply @Fintype.card_eq_zero_iff _ (fintypePath hacyc x y) |>.mpr
    constructor
    intro p
    exact hne (mk_eq_of_path p)
  -- Sum `left_dim_eq_at_vertex` over `t : Fin m` (i.e. all vertices in `comp`)!
  have hsum_eq := Finset.sum_congr rfl fun (t : Fin m) (_ : t ∈ Finset.univ) =>
    left_dim_eq_at_vertex hacyc eL (pathVertAt r t)
  simp only [Finset.sum_add_distrib] at hsum_eq
  -- Compute `cOut (pathVertAt r t) = m - t.1` and `rIn (pathVertAt r t) = t.1 + 1`.
  have hcOut : ∀ t : Fin m, cOut hacyc (pathVertAt r t) = m - t.1 := by
    intro t
    unfold cOut
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => Quiver.WeaklyConnectedComponent.mk x = comp)]
    have hnot : ∑ x ∈ Finset.univ.filter (fun x => ¬ Quiver.WeaklyConnectedComponent.mk x = comp),
        pathCount hacyc (pathVertAt r t) x = 0 :=
      Finset.sum_eq_zero fun x hx =>
        hcomp_zero _ _ (by rw [hmem_comp t]; exact Ne.symm (Finset.mem_filter.mp hx).2)
    rw [hnot, add_zero]
    rw [← Finset.sum_bij (fun (s : Fin m) _ => pathVertAt r s)
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_comp s⟩)
      (fun s₁ _ s₂ _ h => pathVertAt_injective hacyc r h)
      (fun x hx => by
        obtain ⟨s, rfl⟩ := hcomp_range x (Finset.mem_filter.mp hx).2
        exact ⟨s, Finset.mem_univ _, rfl⟩)
      (fun s _ => rfl)]
    simp_rw [hpath_card]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun s : Fin m => t.1 ≤ s.1)).card = m - t.1 := by
      have := Nat.card_Ico t.1 m
      rw [← this]
      refine Finset.card_bij (fun (s : Fin m) _ => s.1)
        (fun s hs => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hs).2, s.2⟩)
        (fun s₁ _ s₂ _ h => Fin.ext h)
        (fun n hn => ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hn).1⟩, rfl⟩)
    exact hcard
  have hrIn : ∀ t : Fin m, rIn hacyc (pathVertAt r t) = t.1 + 1 := by
    intro t
    unfold rIn
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => Quiver.WeaklyConnectedComponent.mk x = comp)]
    have hnot : ∑ x ∈ Finset.univ.filter (fun x => ¬ Quiver.WeaklyConnectedComponent.mk x = comp),
        pathCount hacyc x (pathVertAt r t) = 0 :=
      Finset.sum_eq_zero fun x hx =>
        hcomp_zero _ _ (by rw [hmem_comp t]; exact (Finset.mem_filter.mp hx).2)
    rw [hnot, add_zero]
    rw [← Finset.sum_bij (fun (s : Fin m) _ => pathVertAt r s)
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_comp s⟩)
      (fun s₁ _ s₂ _ h => pathVertAt_injective hacyc r h)
      (fun x hx => by
        obtain ⟨s, rfl⟩ := hcomp_range x (Finset.mem_filter.mp hx).2
        exact ⟨s, Finset.mem_univ _, rfl⟩)
      (fun s _ => rfl)]
    simp_rw [hpath_card]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun s : Fin m => s.1 ≤ t.1)).card = t.1 + 1 := by
      have := Finset.card_range (t.1 + 1)
      have htm := t.2
      rw [← this]
      refine Finset.card_bij (fun (s : Fin m) _ => s.1)
        (fun s hs => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))
        (fun s₁ _ s₂ _ h => Fin.ext h)
        (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.mp hn; omega⟩, rfl⟩)
    exact hcard
  -- Compute `∑ t, card (Idx0W (pathVertAt r t))` and `∑ t, card (Idx1W (pathVertAt r t))`.
  have hsum0 : ∑ t : Fin m, Fintype.card (Idx0W V (pathVertAt r t)) =
      ∑ t : Fin m, (t.1 + 1) * (m - t.1) := by
    simp_rw [card_idx0W]
    rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => Quiver.WeaklyConnectedComponent.mk x = comp)]
    have hnot : ∑ x ∈ Finset.univ.filter (fun x => ¬ Quiver.WeaklyConnectedComponent.mk x = comp),
        ∑ t : Fin m, pathCount hacyc x (pathVertAt r t) * rIn hacyc x = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun t _ => by
        rw [hcomp_zero _ _ (by rw [hmem_comp t]; exact (Finset.mem_filter.mp hx).2), zero_mul]
    rw [hnot, add_zero]
    rw [← Finset.sum_bij (fun (s : Fin m) _ => pathVertAt r s)
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_comp s⟩)
      (fun s₁ _ s₂ _ h => pathVertAt_injective hacyc r h)
      (fun x hx => by
        obtain ⟨s, rfl⟩ := hcomp_range x (Finset.mem_filter.mp hx).2
        exact ⟨s, Finset.mem_univ _, rfl⟩)
      (fun s _ => rfl)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, hrIn s, mul_comm]
    congr 1
    have := hcOut s
    unfold cOut at this
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => Quiver.WeaklyConnectedComponent.mk x = comp)] at this
    have hnot' : ∑ x ∈ Finset.univ.filter (fun x => ¬ Quiver.WeaklyConnectedComponent.mk x = comp),
        pathCount hacyc (pathVertAt r s) x = 0 :=
      Finset.sum_eq_zero fun x hx =>
        hcomp_zero _ _ (by rw [hmem_comp s]; exact Ne.symm (Finset.mem_filter.mp hx).2)
    rw [hnot', add_zero] at this
    rw [← this]
    exact (Finset.sum_bij (fun (t : Fin m) _ => pathVertAt r t)
      (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_comp t⟩)
      (fun t₁ _ t₂ _ h => pathVertAt_injective hacyc r h)
      (fun x hx => by
        obtain ⟨t, rfl⟩ := hcomp_range x (Finset.mem_filter.mp hx).2
        exact ⟨t, Finset.mem_univ _, rfl⟩)
      (fun t _ => rfl))
  have hsum1 : ∑ t : Fin m, Fintype.card (Idx1W V (pathVertAt r t)) =
      ∑ t : Fin r.length, (t.1 + 2) * (m - t.1) := by
    simp_rw [card_idx1W]
    rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun α : QArrow V => Quiver.WeaklyConnectedComponent.mk α.1 = comp)]
    have hnot : ∑ α ∈ Finset.univ.filter (fun α : QArrow V => ¬ Quiver.WeaklyConnectedComponent.mk α.1 = comp),
        ∑ t : Fin m, pathCount hacyc α.1 (pathVertAt r t) * rIn hacyc α.2.1 = 0 :=
      Finset.sum_eq_zero fun α hα => Finset.sum_eq_zero fun t _ => by
        rw [hcomp_zero _ _ (by rw [hmem_comp t]; exact (Finset.mem_filter.mp hα).2), zero_mul]
    rw [hnot, add_zero]
    have hbij : ∑ t : Fin r.length,
        ∑ s : Fin m, pathCount hacyc (pathVertAt r ⟨t.1, by omega⟩) (pathVertAt r s) *
          rIn hacyc (pathVertAt r ⟨t.1 + 1, by omega⟩) =
      ∑ α ∈ Finset.univ.filter (fun α : QArrow V => Quiver.WeaklyConnectedComponent.mk α.1 = comp),
        ∑ s : Fin m, pathCount hacyc α.1 (pathVertAt r s) * rIn hacyc α.2.1 :=
      Finset.sum_bij (fun (t : Fin r.length) _ =>
          (⟨pathVertAt r ⟨t.1, by omega⟩, pathVertAt r ⟨t.1 + 1, by omega⟩, pathStepArrow r t.1 t.2⟩ : QArrow V))
        (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_comp ⟨t.1, by omega⟩⟩)
        (fun t₁ _ t₂ _ h => by
          have hv : pathVertAt r ⟨t₁.1, by omega⟩ = pathVertAt r ⟨t₂.1, by omega⟩ :=
            congrArg (fun α : QArrow V => α.1) h
          have hfin := pathVertAt_injective hacyc r hv
          exact Fin.ext (congrArg (Fin.val (n := m)) hfin))
        (fun α hα => by
          obtain ⟨s, hs⟩ := hcomp_range α.1 (Finset.mem_filter.mp hα).2
          rcases α with ⟨x, y, a⟩
          dsimp at hs; subst hs
          obtain ⟨hs1, rfl, ha⟩ := hout s y a
          exact ⟨⟨s.1, by omega⟩, Finset.mem_univ _, ha.symm⟩)
        (fun t _ => rfl)
    rw [← hbij]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, hrIn ⟨t.1 + 1, by omega⟩, mul_comm]
    congr 1
    have := hcOut ⟨t.1, by omega⟩
    unfold cOut at this
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => Quiver.WeaklyConnectedComponent.mk x = comp)] at this
    have hnot' : ∑ x ∈ Finset.univ.filter (fun x => ¬ Quiver.WeaklyConnectedComponent.mk x = comp),
        pathCount hacyc (pathVertAt r ⟨t.1, by omega⟩) x = 0 :=
      Finset.sum_eq_zero fun x hx =>
        hcomp_zero _ _ (by rw [hmem_comp ⟨t.1, by omega⟩]; exact Ne.symm (Finset.mem_filter.mp hx).2)
    rw [hnot', add_zero] at this
    rw [← this]
    exact (Finset.sum_bij (fun (s : Fin m) _ => pathVertAt r s)
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_comp s⟩)
      (fun s₁ _ s₂ _ h => pathVertAt_injective hacyc r h)
      (fun x hx => by
        obtain ⟨s, rfl⟩ := hcomp_range x (Finset.mem_filter.mp hx).2
        exact ⟨s, Finset.mem_univ _, rfl⟩)
      (fun s _ => rfl))
  -- Bound `∑ t, finrank k (ker (coordDualDeltaW (pathVertAt r t))) ≤ 1`!
  have hsum_ker : ∑ t : Fin m, Module.finrank k (LinearMap.ker (coordDualDeltaW (k := k) (pathVertAt r t))) ≤ 1 := by
    rw [Finset.sum_eq_single ⟨r.length, Nat.lt_succ_self _⟩]
    · -- At `w₀ = pathVertAt r ⟨r.length, _⟩`, `ker` embeds into `k` via evaluation at `(u, u, w₀, nil, r)`!
      let ev : LinearMap.ker (coordDualDeltaW (k := k) (pathVertAt r ⟨r.length, Nat.lt_succ_self _⟩)) →ₗ[k] k :=
        { toFun := fun f => f.1 ⟨⟨u, u, pathVertAt r ⟨r.length, Nat.lt_succ_self _⟩, .nil,
              pathCastTgt (pathVertAt_last r).symm r⟩, rfl⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hev_inj : Function.Injective ev := by
        rw [injective_iff_map_eq_zero]
        intro ⟨f, hf⟩ h0
        apply Subtype.ext
        funext ⟨⟨u', v', w', q', p'⟩, hw'⟩
        by_contra hne
        dsimp at hw'
        have hu_mem : Quiver.WeaklyConnectedComponent.mk u' = comp := by
          have : Quiver.WeaklyConnectedComponent.mk u' = Quiver.WeaklyConnectedComponent.mk w' :=
            mk_eq_of_path (q'.comp p')
          rw [this, hw', hmem_comp]
        obtain ⟨s, hs⟩ := hcomp_range u' hu_mem
        have hs0 : s.1 = 0 := by
          by_contra hpos
          have hlt : s.1 - 1 < r.length := by omega
          have hs_eq : pathVertAt r ⟨s.1 - 1 + 1, by omega⟩ = u' := by
            rw [← hs]; congr 1; apply Fin.ext; dsimp; omega
          have hstep : pathVertAt r ⟨s.1 - 1, by omega⟩ ⟶ u' := hs_eq ▸ pathStepArrow r (s.1 - 1) hlt
          have hne_nil : f ⟨⟨u', u', w', .nil, q'.comp p'⟩, hw'⟩ ≠ 0 := by
            subst hw'; rwa [← ker_coordDualDeltaW_const hf q' p']
          subst hw'
          obtain ⟨q'', hq''⟩ := ker_coordDualDeltaW_in_arrow hf Quiver.Path.nil (q'.comp p') hne_nil hstep
          have hl := congrArg Quiver.Path.length hq''
          simp at hl
        have hu'_eq : u' = u := by
          rw [← hs, show s = ⟨0, Nat.succ_pos _⟩ from Fin.ext hs0, pathVertAt_zero]
        clear hs hs0
        subst hw'
        cases hu'_eq
        have hfp : f ⟨⟨u, v', pathVertAt r ⟨r.length, Nat.lt_succ_self _⟩, q', p'⟩, rfl⟩ =
            f ⟨⟨u, u, pathVertAt r ⟨r.length, Nat.lt_succ_self _⟩, .nil, q'.comp p'⟩, rfl⟩ :=
          ker_coordDualDeltaW_const hf q' p'
        have huniq_r : q'.comp p' = pathCastTgt (pathVertAt_last r).symm r := by
          have hc1 : @Fintype.card (Quiver.Path u (pathVertAt r ⟨r.length, Nat.lt_succ_self _⟩))
              (fintypePath hacyc _ _) = 1 := by
            have := hpath_card ⟨0, Nat.succ_pos _⟩ ⟨r.length, Nat.lt_succ_self _⟩
            rw [pathVertAt_zero] at this
            simpa [pathCount] using this
          obtain ⟨_, hsub⟩ := (@Fintype.card_eq_one_iff _ (fintypePath hacyc _ _)).mp hc1
          exact (hsub _).trans (hsub _).symm
        change f ⟨⟨u, v', pathVertAt r ⟨r.length, Nat.lt_succ_self _⟩, q', p'⟩, rfl⟩ ≠ 0 at hne
        rw [hfp, huniq_r] at hne
        exact hne h0
      have hle := LinearMap.finrank_le_finrank_of_injective hev_inj
      simpa using hle
    · intro t _ hne
      have hbot : LinearMap.ker (coordDualDeltaW (k := k) (pathVertAt r t)) = ⊥ := by
        rw [eq_bot_iff]
        intro f hf
        change f = 0
        funext ⟨⟨u', v', w', q', p'⟩, hw'⟩
        by_contra hnz
        dsimp at hw'; subst hw'
        have hnz' : f ⟨⟨u', pathVertAt r t, pathVertAt r t, q'.comp p', .nil⟩, rfl⟩ ≠ 0 := by
          rw [ker_coordDualDeltaW_const hf, Quiver.Path.comp_nil]
          rwa [← ker_coordDualDeltaW_const hf q' p']
        have htlt : t.1 < r.length := by
          have := t.2
          have : t.1 ≠ r.length := fun h => hne (Fin.ext h)
          omega
        obtain ⟨p'', hp''⟩ := ker_coordDualDeltaW_out_arrow hf (q'.comp p') Quiver.Path.nil hnz'
          (pathStepArrow r t.1 htlt)
        have hl := congrArg Quiver.Path.length hp''
        rw [Quiver.Path.length_comp, Quiver.Path.length_toPath] at hl
        simp at hl
        omega
      rw [hbot]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Combine `hsum_eq`, `hcOut`, `hsum0`, `hsum1`, `hsum_ker` for the 1-line contradiction!
  rw [hsum0, hsum1] at hsum_eq
  simp_rw [hcOut] at hsum_eq
  have hlhs : (∑ t : Fin m, (m - t.1)) + ∑ t : Fin m, (t.1 + 1) * (m - t.1) =
      (∑ t : Fin r.length, (t.1 + 2) * (m - t.1)) + (m + 1) := by
    rw [← Finset.sum_add_distrib]
    change ∑ t : Fin (r.length + 1), _ = _
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_; dsimp; ring
    · have hsub1 : m - r.length = 1 := by dsimp [m]; omega
      dsimp only [Fin.val_last]
      rw [hsub1, mul_one]
      dsimp [m]; omega
  rw [hlhs] at hsum_eq
  omega

/-! ### Path Count Recurrences and Derivation of the Cartan Equation -/

lemma pathCount_self [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) (v : V) :
    pathCount hacyc v v = 1 := by
  unfold pathCount
  rw [@Fintype.card_eq_one_iff _ (fintypePath hacyc v v)]
  refine ⟨.nil, fun p => ?_⟩
  cases p with
  | nil => rfl
  | cons p' e =>
    have h0 := hacyc v (p'.cons e)
    simp at h0

lemma pathCount_rec_first [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) (u w : V) :
    pathCount hacyc u w =
      (open Classical in if u = w then 1 else 0) + ∑ x : V, arrowCount u x * pathCount hacyc x w := by
  classical
  let : ∀ a b : V, Fintype (Quiver.Path a b) := fintypePath hacyc
  let e : Quiver.Path u w ≃ PLift (u = w) ⊕ Σ x : V, (u ⟶ x) × Quiver.Path x w :=
    { toFun := splitFirst
      invFun := fun s =>
        match s with
        | Sum.inl ⟨h⟩ => h ▸ .nil
        | Sum.inr ⟨_, a, q⟩ => a.toPath.comp q
      left_inv := splitFirst_inv
      right_inv := fun s => by
        rcases s with ⟨⟨rfl⟩⟩ | ⟨x, a, q⟩
        · rfl
        · exact splitFirst_comp a q }
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_sigma] at hc
  simp_rw [Fintype.card_prod] at hc
  have hpl : Fintype.card (PLift (u = w)) = if u = w then 1 else 0 := by
    by_cases h : u = w
    · subst h; rw [if_pos rfl]
      have : Unique (PLift (u = u)) := ⟨⟨⟨rfl⟩⟩, fun ⟨_⟩ => rfl⟩
      exact Fintype.card_unique
    · rw [if_neg h]; exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨h'⟩ => h h'⟩
  rw [hpl] at hc
  exact hc

lemma pathCount_rec_last [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) (u w : V) :
    pathCount hacyc u w =
      (open Classical in if u = w then 1 else 0) + ∑ x : V, pathCount hacyc u x * arrowCount x w := by
  classical
  let : ∀ a b : V, Fintype (Quiver.Path a b) := fintypePath hacyc
  let e : Quiver.Path u w ≃ PLift (u = w) ⊕ Σ x : V, Quiver.Path u x × (x ⟶ w) :=
    { toFun := fun p =>
        match p with
        | .nil => Sum.inl ⟨rfl⟩
        | .cons p' a => Sum.inr ⟨_, p', a⟩
      invFun := fun s =>
        match s with
        | Sum.inl ⟨h⟩ => h ▸ .nil
        | Sum.inr ⟨_, p', a⟩ => p'.cons a
      left_inv := fun p => by cases p <;> rfl
      right_inv := fun s => by rcases s with ⟨⟨rfl⟩⟩ | ⟨x, p', a⟩ <;> rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_sigma] at hc
  simp_rw [Fintype.card_prod] at hc
  have hpl : Fintype.card (PLift (u = w)) = if u = w then 1 else 0 := by
    by_cases h : u = w
    · subst h; rw [if_pos rfl]
      have : Unique (PLift (u = u)) := ⟨⟨⟨rfl⟩⟩, fun ⟨_⟩ => rfl⟩
      exact Fintype.card_unique
    · rw [if_neg h]; exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨h'⟩ => h h'⟩
  rw [hpl] at hc
  exact hc

lemma cOut_rec [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) (u : V) :
    cOut hacyc u = 1 + ∑ x : V, arrowCount u x * cOut hacyc x := by
  classical
  unfold cOut
  simp_rw [pathCount_rec_first hacyc u, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm

lemma rIn_rec [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) (w : V) :
    rIn hacyc w = 1 + ∑ x : V, arrowCount x w * rIn hacyc x := by
  classical
  unfold rIn
  simp_rw [pathCount_rec_last hacyc _ w, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm, ← Finset.sum_mul]

lemma rIn_lt_of_path_ne [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) {i w : V}
    (hpos : 0 < pathCount hacyc i w) (hne : i ≠ w) :
    rIn hacyc i < rIn hacyc w := by
  classical
  let : ∀ a b : V, Fintype (Quiver.Path a b) := fintypePath hacyc
  have hne_p : Nonempty (Quiver.Path i w) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have : pathCount hacyc i w = 0 := @Fintype.card_eq_zero _ (fintypePath hacyc i w) hempty
    omega
  obtain ⟨q⟩ := hne_p
  -- Embed `(Σ u, Path u i) ⊕ Unit` injectively into `Σ u, Path u w`!
  let f : (Σ u : V, Quiver.Path u i) ⊕ Unit → (Σ u : V, Quiver.Path u w)
    | Sum.inl ⟨u, p⟩ => ⟨u, p.comp q⟩
    | Sum.inr () => ⟨w, .nil⟩
  have hf : Function.Injective f := by
    rintro (⟨u₁, p₁⟩ | ⟨⟩) (⟨u₂, p₂⟩ | ⟨⟩) h
    · have hu : u₁ = u₂ := congrArg Sigma.fst h
      subst u₁
      have h1 := Sigma.mk.inj_iff.mp h
      have hp : p₁.comp q = p₂.comp q := eq_of_heq h1.2
      have hcancel : ∀ {a b d : V} (s : Quiver.Path b d) (r₁ r₂ : Quiver.Path a b),
          r₁.comp s = r₂.comp s → r₁ = r₂ := by
        intro a b d s
        induction s with
        | nil => intro r₁ r₂ h'; simpa using h'
        | cons s' e ih =>
          intro r₁ r₂ h'
          simp only [Quiver.Path.comp_cons] at h'
          obtain ⟨_, hr, _⟩ := path_cons_inj h'
          exact ih r₁ r₂ (eq_of_heq hr)
      rw [hcancel q p₁ p₂ hp]
    · have hu : u₁ = w := congrArg Sigma.fst h
      subst u₁
      have h1 := Sigma.mk.inj_iff.mp h
      have hp : p₁.comp q = .nil := eq_of_heq h1.2
      have hlen := congrArg Quiver.Path.length hp
      rw [Quiver.Path.length_comp] at hlen
      cases q with
      | nil => exact (hne rfl).elim
      | cons _ _ => simp at hlen
    · have hu : w = u₂ := congrArg Sigma.fst h
      subst u₂
      have h1 := Sigma.mk.inj_iff.mp h
      have hp : .nil = p₂.comp q := eq_of_heq h1.2
      have hlen := congrArg Quiver.Path.length hp
      rw [Quiver.Path.length_comp] at hlen
      cases q with
      | nil => exact (hne rfl).elim
      | cons _ _ => simp at hlen
    · rfl
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_sigma] at hle
  change rIn hacyc i + 1 ≤ rIn hacyc w at hle
  omega

/-- The Cartan equation `2 * w_v = 2 + ∑_u (B_{uv} + B_{vu}) * w_u` derived from
`RestrictLeft τ ≃ RestrictLeft A`. -/
lemma cartan_eq [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V)
    (eL : RestrictLeft k V (AuslanderReitenTranslate k (canonPres (k := k) hacyc)) ≃ₗ[PathAlgebra k V]
          RestrictLeft k V (PathAlgebra k V)) :
    ∀ v : V, 2 * wVal hacyc v = 2 + ∑ u : V, adjCount u v * wVal hacyc u := by
  classical
  let : ∀ a b : V, Fintype (Quiver.Path a b) := fintypePath hacyc
  let d : V → ℤ := fun v =>
    (∑ j : V, (arrowCount v j : ℤ) * (rIn hacyc j : ℤ)) +
    (∑ i : V, (arrowCount i v : ℤ) * (cOut hacyc i : ℤ)) -
    (rIn hacyc v : ℤ) - (cOut hacyc v : ℤ)
  have hMd : ∀ w : V, ∑ i : V, (pathCount hacyc i w : ℤ) * d i = 0 := by
    intro w
    have hdim := left_dim_eq_at_vertex hacyc eL w
    rw [ker_coordDualDeltaW_eq_bot hacyc eL w, finrank_bot, add_zero,
      card_idx0W hacyc w, card_idx1W hacyc w] at hdim
    -- Rewrite `∑ α : QArrow V, pathCount α.1 w * rIn α.2.1` as `∑ i, pathCount i w * ∑ j, B i j * rIn j`.
    have h1 : (∑ α : QArrow V, pathCount hacyc α.1 w * rIn hacyc α.2.1) =
        ∑ i : V, pathCount hacyc i w * ∑ j : V, arrowCount i j * rIn hacyc j := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      unfold arrowCount; ring
    rw [h1] at hdim
    have hdimZ : (cOut hacyc w : ℤ) + ∑ i : V, (pathCount hacyc i w : ℤ) * (rIn hacyc i : ℤ) =
        ∑ i : V, (pathCount hacyc i w : ℤ) * ∑ j : V, (arrowCount i j : ℤ) * (rIn hacyc j : ℤ) := by
      exact_mod_cast hdim
    have h2 : ∑ i : V, (pathCount hacyc i w : ℤ) *
        (∑ x : V, (arrowCount x i : ℤ) * (cOut hacyc x : ℤ)) =
        (∑ x : V, (pathCount hacyc x w : ℤ) * (cOut hacyc x : ℤ)) - (cOut hacyc w : ℤ) := by
      have hswap : ∑ i : V, (pathCount hacyc i w : ℤ) *
          (∑ x : V, (arrowCount x i : ℤ) * (cOut hacyc x : ℤ)) =
          ∑ x : V, (∑ i : V, (arrowCount x i : ℤ) * (pathCount hacyc i w : ℤ)) * (cOut hacyc x : ℤ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hswap]
      have hrec : ∀ x : V, (∑ i : V, (arrowCount x i : ℤ) * (pathCount hacyc i w : ℤ)) =
          (pathCount hacyc x w : ℤ) - (if x = w then 1 else 0) := by
        intro x
        have hr := pathCount_rec_first hacyc x w
        have hrZ : (pathCount hacyc x w : ℤ) = (if x = w then 1 else 0) +
            ∑ i : V, (arrowCount x i : ℤ) * (pathCount hacyc i w : ℤ) := by
          split_ifs at hr ⊢ <;> exact_mod_cast hr
        linarith
      simp_rw [hrec, sub_mul, Finset.sum_sub_distrib]
      congr 1
      simp
    have hexpand : ∑ i : V, (pathCount hacyc i w : ℤ) * d i =
        (∑ i : V, (pathCount hacyc i w : ℤ) * ∑ j : V, (arrowCount i j : ℤ) * (rIn hacyc j : ℤ)) +
        (∑ i : V, (pathCount hacyc i w : ℤ) * ∑ x : V, (arrowCount x i : ℤ) * (cOut hacyc x : ℤ)) -
        (∑ i : V, (pathCount hacyc i w : ℤ) * (rIn hacyc i : ℤ)) -
        (∑ i : V, (pathCount hacyc i w : ℤ) * (cOut hacyc i : ℤ)) := by
      simp only [d, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hexpand, h2]
    linarith
  -- Deduce `d w = 0` for all `w : V` by strong induction on `rIn hacyc w`.
  have hd0 : ∀ n : ℕ, ∀ w : V, rIn hacyc w = n → d w = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hr
      have hsum := hMd w
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at hsum
      have herase : ∑ i ∈ Finset.univ.erase w, (pathCount hacyc i w : ℤ) * d i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        by_cases hpos : 0 < pathCount hacyc i w
        · have hne : i ≠ w := (Finset.mem_erase.mp hi).1
          have hlt := rIn_lt_of_path_ne hacyc hpos hne
          rw [ih (rIn hacyc i) (hr ▸ hlt) i rfl, mul_zero]
        · have hz : pathCount hacyc i w = 0 := by omega
          rw [hz]; simp
      rw [herase, add_zero, pathCount_self hacyc w] at hsum
      simpa using hsum
  intro v
  have hvZ : d v = 0 := hd0 (rIn hacyc v) v rfl
  have h1 : (∑ j : V, (arrowCount v j : ℤ) * (rIn hacyc j : ℤ)) +
      (∑ i : V, (arrowCount i v : ℤ) * (cOut hacyc i : ℤ)) =
      (rIn hacyc v : ℤ) + (cOut hacyc v : ℤ) := by
    dsimp [d] at hvZ; linarith
  have hcZ : (cOut hacyc v : ℤ) = 1 + ∑ j : V, (arrowCount v j : ℤ) * (cOut hacyc j : ℤ) := by
    exact_mod_cast cOut_rec hacyc v
  have hrZ : (rIn hacyc v : ℤ) = 1 + ∑ i : V, (arrowCount i v : ℤ) * (rIn hacyc i : ℤ) := by
    exact_mod_cast rIn_rec hacyc v
  have hZ : (2 * wVal hacyc v : ℤ) = (2 + ∑ u : V, adjCount u v * wVal hacyc u : ℤ) := by
    push_cast [wVal, adjCount]
    have hsum : ∑ u : V, ((arrowCount u v : ℤ) + (arrowCount v u : ℤ)) *
        ((cOut hacyc u : ℤ) + (rIn hacyc u : ℤ)) =
        (∑ u : V, (arrowCount u v : ℤ) * (cOut hacyc u : ℤ)) +
        (∑ u : V, (arrowCount u v : ℤ) * (rIn hacyc u : ℤ)) +
        (∑ u : V, (arrowCount v u : ℤ) * (cOut hacyc u : ℤ)) +
        (∑ u : V, (arrowCount v u : ℤ) * (rIn hacyc u : ℤ)) := by
      simp_rw [add_mul, mul_add, Finset.sum_add_distrib]; ring
    rw [hsum]
    linarith
  exact_mod_cast hZ

end DualAndCartan

/-! ## Section 5: Pure Combinatorial Classification from the Cartan Equation -/

section CombinatorialClassification

variable {W : Type} [Quiver.{0} W] [Fintype W] [∀ x y : W, Fintype (x ⟶ y)] [DecidableEq W]

lemma adjCount_comm (x y : W) : adjCount x y = adjCount y x := by
  unfold adjCount; ring

lemma adjCount_self (hacyc : IsAcyclic W) (x : W) : adjCount x x = 0 := by
  have hempty : IsEmpty (x ⟶ x) := ⟨fun a => by have h0 := hacyc x a.toPath; simp at h0⟩
  unfold adjCount arrowCount
  simp [Fintype.card_eq_zero]

noncomputable def nbrs (x : W) : Finset W :=
  Finset.univ.filter (fun y => 0 < adjCount y x)

noncomputable def deg (x : W) : ℕ :=
  ∑ y : W, adjCount y x

/-- Null-vector obstruction: the Cartan equation forbids any nonzero subharmonic `α : W → ℕ`. -/
lemma cartan_no_subharmonic (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (α : W → ℕ) (hpos : ∃ x : W, 0 < α x)
    (hsub : ∀ x : W, 2 * α x ≤ ∑ y : W, adjCount y x * α y) :
    False := by
  have h1 : ∑ x : W, α x * (2 * wVal hacyc x) =
      2 * (∑ x : W, α x) + ∑ x : W, α x * (∑ y : W, adjCount y x * wVal hacyc y) := by
    calc ∑ x : W, α x * (2 * wVal hacyc x)
        = ∑ x : W, α x * (2 + ∑ y : W, adjCount y x * wVal hacyc y) :=
          Finset.sum_congr rfl fun x _ => by rw [hCartan x]
      _ = (∑ x : W, α x * 2) + ∑ x : W, α x * (∑ y : W, adjCount y x * wVal hacyc y) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ = 2 * (∑ x : W, α x) + ∑ x : W, α x * (∑ y : W, adjCount y x * wVal hacyc y) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  have h2 : ∑ x : W, α x * (2 * wVal hacyc x) ≤
      ∑ x : W, α x * (∑ y : W, adjCount y x * wVal hacyc y) := by
    calc ∑ x : W, α x * (2 * wVal hacyc x)
        = ∑ x : W, (2 * α x) * wVal hacyc x :=
          Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x : W, (∑ y : W, adjCount y x * α y) * wVal hacyc x :=
          Finset.sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hsub x)
      _ = ∑ y : W, α y * (∑ x : W, adjCount x y * wVal hacyc x) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by rw [adjCount_comm y x]; ring
  obtain ⟨x₀, hx₀⟩ := hpos
  have hsum_pos : 0 < ∑ x : W, α x :=
    lt_of_lt_of_le hx₀ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x₀))
  omega

lemma adj_le_one (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (u v : W) : adjCount u v ≤ 1 := by
  by_contra h
  have hge : 2 ≤ adjCount u v := by omega
  have hne : u ≠ v := by rintro rfl; rw [adjCount_self hacyc] at hge; omega
  let α : W → ℕ := fun x => if x = u ∨ x = v then 1 else 0
  refine cartan_no_subharmonic hacyc hCartan α ⟨u, by simp [α]⟩ ?_
  intro x
  by_cases hxu : x = u
  · subst hxu
    have hterm := Finset.single_le_sum (f := fun y => adjCount y x * α y)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    simp only [α, or_true, ↓reduceIte, mul_one, true_or] at hterm ⊢
    rw [adjCount_comm] at hterm; omega
  · by_cases hxv : x = v
    · subst hxv
      have hterm := Finset.single_le_sum (f := fun y => adjCount y x * α y)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      simp only [α, or_true, ↓reduceIte, mul_one, true_or] at hterm ⊢
      omega
    · simp [α, hxu, hxv]

lemma deg_eq_card_nbrs (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (x : W) : deg x = (nbrs x).card := by
  unfold deg nbrs
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hle := adj_le_one hacyc hCartan y x
  split_ifs <;> omega

lemma cartan_sum_nbrs (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (x : W) : 2 * wVal hacyc x = 2 + ∑ y ∈ nbrs x, wVal hacyc y := by
  rw [hCartan x]
  congr 1
  unfold nbrs
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hle := adj_le_one hacyc hCartan y x
  split_ifs with h
  · have : adjCount y x = 1 := by omega
    rw [this, one_mul]
  · have : adjCount y x = 0 := by omega
    rw [this, zero_mul]

lemma deg_le_three (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (v : W) : deg v ≤ 3 := by
  by_contra h
  have hge : 4 ≤ (nbrs v).card := by rw [← deg_eq_card_nbrs hacyc hCartan v]; omega
  let α : W → ℕ := fun x => if x = v then 2 else if x ∈ nbrs v then 1 else 0
  refine cartan_no_subharmonic hacyc hCartan α ⟨v, by simp [α]⟩ ?_
  intro x
  by_cases hxv : x = v
  · subst hxv
    have hsum : ∑ y ∈ nbrs x, adjCount y x * α y ≤ ∑ y : W, adjCount y x * α y :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hval : ∑ y ∈ nbrs x, adjCount y x * α y = (nbrs x).card := by
      have hcard_eq : (nbrs x).card = ∑ _y ∈ nbrs x, 1 := by simp
      rw [hcard_eq]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hpos : 0 < adjCount y x := (Finset.mem_filter.mp hy).2
      have hle := adj_le_one hacyc hCartan y x
      have hne : y ≠ x := by rintro rfl; rw [adjCount_self hacyc] at hpos; omega
      simp only [α, hne, ↓reduceIte, hy]
      omega
    have h2α : 2 * α x = 4 := by simp [α]
    omega
  · by_cases hmem : x ∈ nbrs v
    · have hterm := Finset.single_le_sum (f := fun y => adjCount y x * α y)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      have hpos : 0 < adjCount x v := (Finset.mem_filter.mp hmem).2
      rw [adjCount_comm] at hpos
      simp only [α, hxv, hmem, ↓reduceIte] at hterm ⊢
      have : 1 ≤ adjCount v x := hpos
      nlinarith
    · simp [α, hxv, hmem]

/-- Undirected walks and simple walks in `W`. -/
def IsWalk (l : List W) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < l.length), adjCount l[i] l[i + 1] = 1

def IsSimpleWalk (l : List W) : Prop :=
  0 < l.length ∧ IsWalk l ∧ l.Nodup

lemma isWalk_reverse {l : List W} (hl : IsWalk l) : IsWalk l.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h1 : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
  have h2 := hl (l.length - 1 - (i + 1)) (by omega)
  rw [adjCount_comm]
  simpa [h1] using h2

lemma isSimpleWalk_reverse {l : List W} (hl : IsSimpleWalk l) : IsSimpleWalk l.reverse :=
  ⟨by simpa using hl.1, isWalk_reverse hl.2.1, List.nodup_reverse.mpr hl.2.2⟩

lemma isWalk_drop {l : List W} (hl : IsWalk l) (k : ℕ) : IsWalk (l.drop k) := by
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  have := hl (k + i) (by omega)
  simpa [Nat.add_assoc] using this

lemma isWalk_take {l : List W} (hl : IsWalk l) (k : ℕ) : IsWalk (l.take k) := by
  intro i hi
  rw [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact hl i (by omega)

lemma isWalk_append {l₁ l₂ : List W} (h₁ : IsWalk l₁) (h₂ : IsWalk l₂)
    (hlink : ∀ (h1 : 0 < l₁.length) (h2 : 0 < l₂.length),
      adjCount (l₁[l₁.length - 1]'(by omega)) (l₂[0]'h2) = 1) :
    IsWalk (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h₁ i hlt
  · by_cases heq : i + 1 = l₁.length
    · have h1 : 0 < l₁.length := by omega
      have h2 : 0 < l₂.length := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h1' : l₁[i]'(by omega) = l₁[l₁.length - 1]'(by omega) := by congr 1; omega
      have h2' : l₂[i + 1 - l₁.length]'(by omega) = l₂[0]'h2 := by congr 1; omega
      rw [h1', h2']
      exact hlink h1 h2
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hsub : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simpa [hsub] using h₂ (i - l₁.length) (by omega)

private lemma nodup_getElem_inj {α : Type*} {l : List α} (h : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)

/-- No undirected cycle of length `≥ 3` can exist under the Cartan equation. -/
lemma no_cycle (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (l : List W) (hlen : 3 ≤ l.length) (hnodup : l.Nodup) (hwalk : IsWalk l)
    (hclose : adjCount (l[l.length - 1]'(by omega)) (l[0]'(by omega)) = 1) :
    False := by
  let α : W → ℕ := fun x => if x ∈ l then 1 else 0
  have hpos : ∃ x : W, 0 < α x :=
    ⟨l[0]'(by omega), by simp [α, List.getElem_mem]⟩
  refine cartan_no_subharmonic hacyc hCartan α hpos ?_
  intro x
  by_cases hx : x ∈ l
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    let j₁ := (i + 1) % l.length
    let j₂ := (i + l.length - 1) % l.length
    have hj₁ : j₁ < l.length := Nat.mod_lt _ (by omega)
    have hj₂ : j₂ < l.length := Nat.mod_lt _ (by omega)
    have hjne : j₁ ≠ j₂ := by
      dsimp [j₁, j₂]
      by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases hil : i + 1 = l.length
        · have h1 : (i + 1) % l.length = 0 := by rw [hil, Nat.mod_self]
          have h2 : i + l.length - 1 = l.length + (i - 1) := by omega
          rw [h1, h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        · have h2 : i + l.length - 1 = l.length + (i - 1) := by omega
          rw [Nat.mod_eq_of_lt (by omega), h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    have hne_v : l[j₁]'hj₁ ≠ l[j₂]'hj₂ := fun h =>
      hjne (nodup_getElem_inj hnodup hj₁ hj₂ h)
    have hadj1 : adjCount (l[j₁]'hj₁) (l[i]'hi) = 1 := by
      rw [adjCount_comm]
      by_cases hil : i + 1 = l.length
      · have h1 : j₁ = 0 := by dsimp [j₁]; rw [hil, Nat.mod_self]
        have hi' : i = l.length - 1 := by omega
        simpa [h1, hi'] using hclose
      · have h1 : j₁ = i + 1 := Nat.mod_eq_of_lt (by omega)
        simpa [h1] using hwalk i (by omega)
    have hadj2 : adjCount (l[j₂]'hj₂) (l[i]'hi) = 1 := by
      by_cases hi0 : i = 0
      · subst hi0
        have h2 : j₂ = l.length - 1 := by
          dsimp [j₂]; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        simpa [h2] using hclose
      · have h2 : j₂ = i - 1 := by
          dsimp [j₂]
          have : i + l.length - 1 = l.length + (i - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hsucc : (i - 1) + 1 = i := by omega
        simpa [h2, hsucc] using hwalk (i - 1) (by omega)
    have hpair : ({l[j₁]'hj₁, l[j₂]'hj₂} : Finset W).sum (fun y => adjCount y (l[i]'hi) * α y) ≤
        ∑ y : W, adjCount y (l[i]'hi) * α y :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [Finset.sum_pair hne_v] at hpair
    simp only [α, List.getElem_mem, ↓reduceIte, hadj1, hadj2] at hpair ⊢
    omega
  · simp [α, hx]

lemma exists_simpleWalk (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (hconn : ∀ x y : W, Nonempty (Quiver.Path (V := Quiver.Symmetrify W) x y))
    (x y : W) :
    ∃ l : List W, IsSimpleWalk l ∧ l[0]? = some x ∧ l.getLast? = some y := by
  have hex_walk : ∃ n : ℕ, ∃ l : List W,
      l.length = n ∧ 0 < l.length ∧ IsWalk l ∧ l[0]? = some x ∧ l.getLast? = some y := by
    obtain ⟨p⟩ := hconn x y
    induction p with
    | nil =>
      refine ⟨1, [x], rfl, Nat.zero_lt_one, fun i hi => by simp at hi, rfl, rfl⟩
    | @cons b c p e ih =>
      obtain ⟨n, l, rfl, hpos, hwalk, h0, hlast⟩ := ih
      have hadj : adjCount b c = 1 := by
        have hle := adj_le_one hacyc hCartan b c
        rcases e with e | e
        · have hpos' : 0 < arrowCount b c := Fintype.card_pos_iff.mpr ⟨e⟩
          unfold adjCount at hle ⊢; omega
        · have hpos' : 0 < arrowCount c b := Fintype.card_pos_iff.mpr ⟨e⟩
          unfold adjCount at hle ⊢; omega
      refine ⟨l.length + 1, l ++ [c], by simp, by simp, ?_, ?_, by simp⟩
      · refine isWalk_append hwalk (fun i hi => by simp at hi) fun h1 _ => ?_
        have hlast_eq : l[l.length - 1]'(by omega) = b := by
          have := List.getLast?_eq_getElem? (l := l)
          rw [hlast, List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this.symm
        simpa [hlast_eq] using hadj
      · rw [List.getElem?_append_left hpos]; exact h0
  classical
  let n₀ := Nat.find hex_walk
  obtain ⟨l, hlen, hpos, hwalk, h0, hlast⟩ := Nat.find_spec hex_walk
  refine ⟨l, ⟨hpos, hwalk, ?_⟩, h0, hlast⟩
  by_contra hdup
  rw [List.nodup_iff_injective_getElem] at hdup
  unfold Function.Injective at hdup
  push_neg at hdup
  obtain ⟨i, j, hlt_or, hij⟩ : ∃ (i j : ℕ) (h : i < j ∧ j < l.length),
      l[i]'(by omega) = l[j]'(by omega) := by
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hdup
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    by_cases hlt : i < j
    · exact ⟨i, j, ⟨hlt, hj⟩, heq⟩
    · exact ⟨j, i, ⟨by omega, hi⟩, heq.symm⟩
  -- Shortcut `l` by removing the loop between `i` and `j`.
  let l' := l.take i ++ l.drop j
  have hl'_lt : l'.length < n₀ := by
    dsimp [l']; rw [List.length_append, List.length_take, List.length_drop]; omega
  have hl'_pos : 0 < l'.length := by
    dsimp [l']; rw [List.length_append, List.length_drop]; omega
  have hl'_walk : IsWalk l' := by
    refine isWalk_append (isWalk_take hwalk i) (isWalk_drop hwalk j) fun h1 h2 => ?_
    rw [List.length_take] at h1
    rw [List.getElem_take, List.getElem_drop]
    have hi_pos : 0 < i := by omega
    have hprev := hwalk (i - 1) (by omega)
    have hsucc : i - 1 + 1 = i := by omega
    have hmin' : l[(l.take i).length - 1]'(by rw [List.length_take]; omega) = l[i - 1]'(by omega) := by
      congr 1; rw [List.length_take]; omega
    simp only [Nat.add_zero]
    rw [hmin', ← hij]
    simpa [hsucc] using hprev
  have hl'_0 : l'[0]? = some x := by
    dsimp [l']
    by_cases hi0 : i = 0
    · subst hi0
      simp only [List.take_zero, List.nil_append, List.getElem?_drop, Nat.add_zero]
      rw [List.getElem?_eq_getElem hlt_or.2, ← hij, ← List.getElem?_eq_getElem (by omega)]
      exact h0
    · rw [List.getElem?_append_left (by rw [List.length_take]; omega),
        List.getElem?_take_of_lt (by omega)]
      exact h0
  have hl'_last : l'.getLast? = some y := by
    dsimp [l']
    have hne_drop : l.drop j ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
    rw [List.getLast?_append_of_ne_nil _ hne_drop]
    rw [List.getLast?_eq_getElem?, List.length_drop, List.getElem?_drop]
    have hidx : j + (l.length - j - 1) = l.length - 1 := by omega
    rw [hidx, ← List.getLast?_eq_getElem?]
    exact hlast
  exact Nat.find_min hex_walk hl'_lt ⟨l', rfl, hl'_pos, hl'_walk, hl'_0, hl'_last⟩

/-- Uniqueness of simple walks between two vertices (i.e. `W` is a tree). -/
lemma simpleWalk_unique (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    {l₁ l₂ : List W} (h₁ : IsSimpleWalk l₁) (h₂ : IsSimpleWalk l₂)
    (hhead : l₁[0]? = l₂[0]?) (hlast : l₁.getLast? = l₂.getLast?) :
    l₁ = l₂ := by
  by_contra hne
  have hex_diff : ∃ k : ℕ, l₁[k]? ≠ l₂[k]? := by
    by_contra hall
    push_neg at hall
    exact hne (List.ext_getElem? hall)
  classical
  let k := Nat.find hex_diff
  have hk_ne : l₁[k]? ≠ l₂[k]? := Nat.find_spec hex_diff
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_ne
    exact hk_ne hhead
  have hk_prev : l₁[k - 1]? = l₂[k - 1]? := not_not.mp (Nat.find_min hex_diff (by omega))
  -- Show `k < l₁.length` and `k < l₂.length`: neither can end at `k - 1`.
  have hk_lt1 : k < l₁.length := by
    by_contra hge
    have heq1 : l₁.length = k := by
      have : k - 1 < l₁.length := by
        by_contra hge'
        have hnone1 : l₁[k - 1]? = none := List.getElem?_eq_none (by omega)
        have hnone2 : l₂[k - 1]? = none := hk_prev.symm.trans hnone1
        have hlt2 : l₂.length ≤ k - 1 := List.getElem?_eq_none_iff.mp hnone2
        exact hk_ne ((List.getElem?_eq_none (by omega)).trans (List.getElem?_eq_none (by omega)).symm)
      omega
    have hk_lt2 : k < l₂.length := by
      by_contra hge2
      exact hk_ne ((List.getElem?_eq_none (by omega)).trans (List.getElem?_eq_none (by omega)).symm)
    -- Then `l₁.getLast? = l₁[k-1]? = l₂[k-1]?`, contradicting `l₂.Nodup` since `l₂[k-1] = l₂[l₂.length - 1]`!
    have hlast1 : l₁.getLast? = l₁[k - 1]? := by rw [List.getLast?_eq_getElem?, heq1]
    have hlast2 : l₂.getLast? = l₂[l₂.length - 1]? := List.getLast?_eq_getElem? (l := l₂)
    have heq_el : l₂[k - 1]'(by omega) = l₂[l₂.length - 1]'(by omega) := by
      have hopt : l₂[k - 1]? = l₂[l₂.length - 1]? := hk_prev.symm.trans (hlast1.symm.trans (hlast.trans hlast2))
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hopt
      exact Option.some.inj hopt
    have hidx := nodup_getElem_inj h₂.2.2 (by omega) (by omega) heq_el
    omega
  have hk_lt2 : k < l₂.length := by
    by_contra hge
    have heq2 : l₂.length = k := by
      have : k - 1 < l₂.length := by
        have hsome1 : l₁[k - 1]? = some (l₁[k - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
        have hsome2 : l₂[k - 1]? = some (l₁[k - 1]'(by omega)) := hk_prev.symm.trans hsome1
        by_contra hge'
        rw [List.getElem?_eq_none (by omega)] at hsome2
        cases hsome2
      omega
    have hlast2 : l₂.getLast? = l₂[k - 1]? := by rw [List.getLast?_eq_getElem?, heq2]
    have hlast1 : l₁.getLast? = l₁[l₁.length - 1]? := List.getLast?_eq_getElem? (l := l₁)
    have heq_el : l₁[k - 1]'(by omega) = l₁[l₁.length - 1]'(by omega) := by
      have hopt : l₁[k - 1]? = l₁[l₁.length - 1]? := hk_prev.trans (hlast2.symm.trans (hlast.symm.trans hlast1))
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hopt
      exact Option.some.inj hopt
    have hidx := nodup_getElem_inj h₁.2.2 (by omega) (by omega) heq_el
    omega
  have hprev_eq : l₁[k - 1]'(by omega) = l₂[k - 1]'(by omega) := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hk_prev
    exact Option.some.inj hk_prev
  have hk_diff : l₁[k]'hk_lt1 ≠ l₂[k]'hk_lt2 := by
    intro h; apply hk_ne
    rw [List.getElem?_eq_getElem hk_lt1, List.getElem?_eq_getElem hk_lt2, h]
  -- Find minimal `j₁ ≥ k` such that `l₁[j₁] ∈ l₂.drop k`.
  have hex_j1 : ∃ j₁ : ℕ, k ≤ j₁ ∧ ∃ hj₁ : j₁ < l₁.length, l₁[j₁]'hj₁ ∈ l₂.drop k := by
    refine ⟨l₁.length - 1, by omega, by omega, ?_⟩
    have hl_eq : l₁[l₁.length - 1]'(by omega) = l₂[l₂.length - 1]'(by omega) := by
      rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    rw [hl_eq]
    have : l₂[l₂.length - 1]'(by omega) = (l₂.drop k)[l₂.length - 1 - k]'(by rw [List.length_drop]; omega) := by
      rw [List.getElem_drop]; congr 1; omega
    rw [this]; exact List.getElem_mem _
  let j₁ := Nat.find hex_j1
  obtain ⟨hj₁_ge, hj₁_lt, hj₁_mem⟩ := Nat.find_spec hex_j1
  obtain ⟨d₂, hd₂_lt, hd₂_eq⟩ := List.mem_iff_getElem.mp hj₁_mem
  rw [List.length_drop] at hd₂_lt
  rw [List.getElem_drop] at hd₂_eq
  let j₂ := k + d₂
  have hj₂_lt : j₂ < l₂.length := by omega
  have hj_eq : l₂[j₂]'hj₂_lt = l₁[j₁]'hj₁_lt := hd₂_eq
  -- Build the cycle `C = [l₁[k-1]] ++ (l₁.drop k).take (j₁ - k + 1) ++ ((l₂.drop k).take d₂).reverse`.
  let seg1 := (l₁.drop k).take (j₁ - k + 1)
  let seg2 := ((l₂.drop k).take d₂).reverse
  let C : List W := [l₁[k - 1]'(by omega)] ++ seg1 ++ seg2
  have hlen1 : seg1.length = j₁ - k + 1 := by
    dsimp [seg1]; rw [List.length_take, List.length_drop]; omega
  have hlen2 : seg2.length = d₂ := by
    dsimp [seg2]; rw [List.length_reverse, List.length_take, List.length_drop]; omega
  have hlenC : C.length = 1 + (j₁ - k + 1) + d₂ := by
    dsimp [C]; rw [List.length_append, hlen1, hlen2]; omega
  have hC_ge3 : 3 ≤ C.length := by
    by_contra hlt
    have h01 : j₁ = k ∧ d₂ = 0 := by omega
    rcases h01 with ⟨hj1k, hd20⟩
    have : l₂[k]'hk_lt2 = l₁[k]'hk_lt1 := by
      have hj2k : j₂ = k := by omega
      simpa [hj2k, hj1k] using hj_eq
    exact hk_diff this.symm
  have hC_nodup : C.Nodup := by
    have hn1 : seg1.Nodup := (h₁.2.2.sublist (List.drop_sublist k l₁)).sublist (List.take_sublist _ _)
    have hn2 : seg2.Nodup := List.nodup_reverse.mpr ((h₂.2.2.sublist (List.drop_sublist k l₂)).sublist (List.take_sublist _ _))
    have hx_not1 : l₁[k - 1]'(by omega) ∉ seg1 := by
      intro hm
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hm
      dsimp [seg1] at ht hteq
      rw [List.length_take, List.length_drop] at ht
      rw [List.getElem_take, List.getElem_drop] at hteq
      have := nodup_getElem_inj h₁.2.2 (by omega) (by omega) hteq
      omega
    have hx_not2 : l₁[k - 1]'(by omega) ∉ seg2 := by
      intro hm
      rw [hprev_eq] at hm
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hm)
      rw [List.length_take, List.length_drop] at ht
      rw [List.getElem_take, List.getElem_drop] at hteq
      have := nodup_getElem_inj h₂.2.2 (by omega) (by omega) hteq
      omega
    have hdisj : ∀ z ∈ seg1, z ∉ seg2 := by
      intro z hz1 hz2
      obtain ⟨t₁, ht₁, h1eq⟩ := List.mem_iff_getElem.mp hz1
      obtain ⟨t₂, ht₂, h2eq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hz2)
      rw [List.length_take, List.length_drop] at ht₁ ht₂
      rw [List.getElem_take, List.getElem_drop] at h1eq h2eq
      by_cases hlast1 : t₁ = j₁ - k
      · have hkt : k + t₁ = j₁ := by omega
        have h1eq' : l₁[k + t₁]'(by omega) = l₁[j₁]'hj₁_lt := by congr 1
        have heq2 : l₂[k + t₂]'(by omega) = l₂[j₂]'hj₂_lt :=
          h2eq.trans (h1eq.symm.trans (h1eq'.trans hj_eq.symm))
        have := nodup_getElem_inj h₂.2.2 (by omega) hj₂_lt heq2
        omega
      · have hlt_j1 : k + t₁ < j₁ := by omega
        have hmem_drop : l₁[k + t₁]'(by omega) ∈ l₂.drop k := by
          have hd : l₂[k + t₂]'(by omega) = (l₂.drop k)[t₂]'(by rw [List.length_drop]; omega) :=
            (List.getElem_drop (xs := l₂) (i := k) (j := t₂)).symm
          rw [h1eq, ← h2eq, hd]
          exact List.getElem_mem _
        exact Nat.find_min hex_j1 hlt_j1 ⟨by omega, by omega, hmem_drop⟩
    dsimp [C]
    rw [List.nodup_cons, List.mem_append, List.nodup_append]
    exact ⟨fun h => h.elim hx_not1 hx_not2, hn1, hn2, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hC_walk : IsWalk C := by
    have hw1 : IsWalk ([l₁[k - 1]'(by omega)] ++ seg1) := by
      refine isWalk_append (fun i hi => by simp at hi) (isWalk_take (isWalk_drop h₁.2.1 k) _) fun _ _ => ?_
      dsimp [seg1]
      rw [List.getElem_take, List.getElem_drop]
      simpa [show k - 1 + 1 = k by omega] using h₁.2.1 (k - 1) (by omega)
    refine isWalk_append hw1 (isWalk_reverse (isWalk_take (isWalk_drop h₂.2.1 k) d₂)) fun h1 h2 => ?_
    have hlast_left : ([l₁[k - 1]'(by omega)] ++ seg1)[([l₁[k - 1]'(by omega)] ++ seg1).length - 1]'(by omega) =
        l₁[j₁]'hj₁_lt := by
      rw [List.getElem_append_right (by simp; omega)]
      dsimp [seg1]
      rw [List.getElem_take, List.getElem_drop]
      congr 1; simp [hlen1]; omega
    have hfirst_right : seg2[0]'h2 = l₂[j₂ - 1]'(by omega) := by
      dsimp [seg2]
      rw [List.getElem_reverse, List.getElem_take, List.getElem_drop]
      congr 1
      rw [List.length_take, List.length_drop]
      omega
    rw [hlast_left, hfirst_right, ← hj_eq, adjCount_comm]
    have hstep := h₂.2.1 (j₂ - 1) (by omega)
    simpa [show j₂ - 1 + 1 = j₂ by omega] using hstep
  have hC_close : adjCount (C[C.length - 1]'(by omega)) (C[0]'(by omega)) = 1 := by
    have hC0 : C[0]'(by omega) = l₁[k - 1]'(by omega) := rfl
    rw [hC0, hprev_eq]
    have hcons_last : ∀ {a : W} {s : List W} (hs : 0 < s.length),
        (a :: s)[s.length]'(by simp) = s[s.length - 1]'(by omega) := by
      intro a s hs
      cases s with
      | nil => simp at hs
      | cons x xs => simp
    by_cases hd0 : d₂ = 0
    · have hseg2_nil : seg2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hClast : C[C.length - 1]'(by omega) = l₁[j₁]'hj₁_lt := by
        dsimp [C]; simp only [hseg2_nil, List.append_nil]
        rw [hcons_last (by omega)]
        dsimp [seg1]
        rw [List.getElem_take, List.getElem_drop]
        congr 1; rw [hlen1]; omega
      rw [hClast, ← hj_eq, adjCount_comm]
      have hj2k : j₂ = k := by omega
      simpa [hj2k, show k - 1 + 1 = k by omega] using h₂.2.1 (k - 1) (by omega)
    · have hClast : C[C.length - 1]'(by omega) = l₂[k]'hk_lt2 := by
        dsimp [C]
        rw [hcons_last (by rw [List.length_append]; omega),
          List.getElem_append_right (by rw [List.length_append]; omega)]
        dsimp [seg2]
        rw [List.getElem_reverse, List.getElem_take, List.getElem_drop]
        congr 1
        rw [List.length_append, hlen1, hlen2, List.length_take, List.length_drop]
        omega
      rw [hClast, adjCount_comm]
      simpa [show k - 1 + 1 = k by omega] using h₂.2.1 (k - 1) (by omega)
  exact no_cycle hacyc hCartan C hC_ge3 hC_nodup hC_walk hC_close

/-- At most one vertex can have degree `3`. -/
lemma deg_three_unique (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (hconn : ∀ x y : W, Nonempty (Quiver.Path (V := Quiver.Symmetrify W) x y))
    {v₁ v₂ : W} (h1 : deg v₁ = 3) (h2 : deg v₂ = 3) : v₁ = v₂ := by
  by_contra hne
  obtain ⟨l, hl, h0, hlast⟩ := exists_simpleWalk hacyc hCartan hconn v₁ v₂
  have hlen2 : 2 ≤ l.length := by
    by_contra hlt
    have hl1 : l.length = 1 := by have := hl.1; omega
    have hv1 : l[0]'(by omega) = v₁ := by
      rw [List.getElem?_eq_getElem (by omega)] at h0; exact Option.some.inj h0
    have hv2 : l[0]'(by omega) = v₂ := by
      rw [List.getLast?_eq_getElem?, hl1, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    exact hne (hv1.symm.trans hv2)
  have hl0 : l[0]'(by omega) = v₁ := by
    rw [List.getElem?_eq_getElem (by omega)] at h0; exact Option.some.inj h0
  have hll : l[l.length - 1]'(by omega) = v₂ := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  let α : W → ℕ := fun x => if x ∈ l then 2 else if x ∈ nbrs v₁ ∨ x ∈ nbrs v₂ then 1 else 0
  refine cartan_no_subharmonic hacyc hCartan α ⟨v₁, by simp [α, ← hl0, List.getElem_mem]⟩ ?_
  intro x
  by_cases hxl : x ∈ l
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxl
    by_cases hi0 : i = 0
    · subst hi0
      rw [hl0]
      have hcard : (nbrs v₁).card = 3 := by rw [← deg_eq_card_nbrs hacyc hCartan v₁, h1]
      have h1mem : l[1]'(by omega) ∈ nbrs v₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [adjCount_comm, ← hl0, hl.2.1 0 (by omega)]; exact Nat.zero_lt_one
      have hsum_le : ∑ y ∈ nbrs v₁, adjCount y v₁ * α y ≤ ∑ y : W, adjCount y v₁ * α y :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [← Finset.add_sum_erase _ _ h1mem] at hsum_le
      have h1val : adjCount (l[1]'(by omega)) v₁ * α (l[1]'(by omega)) = 2 := by
        have ha : adjCount (l[1]'(by omega)) v₁ = 1 := by
          rw [adjCount_comm, ← hl0]; exact hl.2.1 0 (by omega)
        simp only [ha, one_mul, α, List.getElem_mem, ↓reduceIte]
      have herase_ge : 2 ≤ ∑ y ∈ (nbrs v₁).erase (l[1]'(by omega)), adjCount y v₁ * α y := by
        have hc : ((nbrs v₁).erase (l[1]'(by omega))).card = 2 := by
          rw [Finset.card_erase_of_mem h1mem, hcard]
        calc 2 = ∑ _y ∈ (nbrs v₁).erase (l[1]'(by omega)), 1 := by simp [hc]
          _ ≤ ∑ y ∈ (nbrs v₁).erase (l[1]'(by omega)), adjCount y v₁ * α y := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hmem : y ∈ nbrs v₁ := Finset.mem_of_mem_erase hy
              have hpos : 0 < adjCount y v₁ := (Finset.mem_filter.mp hmem).2
              have hα : 1 ≤ α y := by dsimp [α]; split_ifs <;> simp_all
              nlinarith
      have hαv1 : α v₁ = 2 := by simp [α, ← hl0, List.getElem_mem]
      rw [h1val] at hsum_le
      omega
    · by_cases hil : i = l.length - 1
      · subst hil
        rw [hll]
        have hcard : (nbrs v₂).card = 3 := by rw [← deg_eq_card_nbrs hacyc hCartan v₂, h2]
        have hstep_v2 : adjCount (l[l.length - 2]'(by omega)) v₂ = 1 := by
          have hstep := hl.2.1 (l.length - 2) (by omega)
          have heq_l : l[l.length - 2 + 1]'(by omega) = v₂ := by rw [← hll]; congr 1; omega
          rwa [heq_l] at hstep
        have hpmem : l[l.length - 2]'(by omega) ∈ nbrs v₂ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hstep_v2]; exact Nat.zero_lt_one
        have hsum_le : ∑ y ∈ nbrs v₂, adjCount y v₂ * α y ≤ ∑ y : W, adjCount y v₂ * α y :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        rw [← Finset.add_sum_erase _ _ hpmem] at hsum_le
        have hpval : adjCount (l[l.length - 2]'(by omega)) v₂ * α (l[l.length - 2]'(by omega)) = 2 := by
          simp only [hstep_v2, one_mul, α, List.getElem_mem, ↓reduceIte]
        have herase_ge : 2 ≤ ∑ y ∈ (nbrs v₂).erase (l[l.length - 2]'(by omega)), adjCount y v₂ * α y := by
          have hc : ((nbrs v₂).erase (l[l.length - 2]'(by omega))).card = 2 := by
            rw [Finset.card_erase_of_mem hpmem, hcard]
          calc 2 = ∑ _y ∈ (nbrs v₂).erase (l[l.length - 2]'(by omega)), 1 := by simp [hc]
            _ ≤ ∑ y ∈ (nbrs v₂).erase (l[l.length - 2]'(by omega)), adjCount y v₂ * α y := by
                refine Finset.sum_le_sum fun y hy => ?_
                have hmem : y ∈ nbrs v₂ := Finset.mem_of_mem_erase hy
                have hpos : 0 < adjCount y v₂ := (Finset.mem_filter.mp hmem).2
                have hα : 1 ≤ α y := by dsimp [α]; split_ifs <;> simp_all
                nlinarith
        have hαv2 : α v₂ = 2 := by simp [α, ← hll, List.getElem_mem]
        rw [hpval] at hsum_le
        omega
      · -- Interior vertex `0 < i < l.length - 1`: two neighbors in `l`, each with `α = 2`.
        have hne_nb : l[i - 1]'(by omega) ≠ l[i + 1]'(by omega) := fun h => by
          have := nodup_getElem_inj hl.2.2 (by omega) (by omega) h; omega
        have hpair : ({l[i - 1]'(by omega), l[i + 1]'(by omega)} : Finset W).sum
            (fun y => adjCount y (l[i]'hi) * α y) ≤ ∑ y : W, adjCount y (l[i]'hi) * α y :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        rw [Finset.sum_pair hne_nb] at hpair
        have ha1 : adjCount (l[i - 1]'(by omega)) (l[i]'hi) = 1 := by
          simpa [show i - 1 + 1 = i by omega] using hl.2.1 (i - 1) (by omega)
        have ha2 : adjCount (l[i + 1]'(by omega)) (l[i]'hi) = 1 := by
          rw [adjCount_comm]; exact hl.2.1 i (by omega)
        simp only [α, List.getElem_mem, ↓reduceIte, ha1, ha2] at hpair ⊢
        omega
  · by_cases hnb : x ∈ nbrs v₁ ∨ x ∈ nbrs v₂
    · rcases hnb with hnb1 | hnb2
      · have hterm := Finset.single_le_sum (f := fun y => adjCount y x * α y)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v₁)
        have hpos : 0 < adjCount v₁ x := by rw [adjCount_comm]; exact (Finset.mem_filter.mp hnb1).2
        have hαx : α x = 1 := by simp [α, hxl, hnb1]
        have hαv : α v₁ = 2 := by simp [α, ← hl0, List.getElem_mem]
        rw [hαv] at hterm; rw [hαx]
        nlinarith
      · have hterm := Finset.single_le_sum (f := fun y => adjCount y x * α y)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v₂)
        have hpos : 0 < adjCount v₂ x := by rw [adjCount_comm]; exact (Finset.mem_filter.mp hnb2).2
        have hαx : α x = 1 := by simp [α, hxl, hnb2]
        have hαv : α v₂ = 2 := by simp [α, ← hll, List.getElem_mem]
        rw [hαv] at hterm; rw [hαx]
        nlinarith
    · simp [α, hxl, hnb]

/-- Universal tree bound `w_v ≤ |W| + 1`. -/
lemma wVal_le_card_add_one (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (v : W) : wVal hacyc v ≤ Fintype.card W + 1 := by
  -- Every directed path has simple vertex list, hence `pathCount a b ≤ 1`.
  have hpv_simple : ∀ {a b : W} (p : Quiver.Path a b),
      IsSimpleWalk (pathVertices p) ∧ (pathVertices p)[0]? = some a ∧
        (pathVertices p).getLast? = some b := by
    intro a b p
    induction p with
    | nil => exact ⟨⟨by simp [pathVertices], fun i hi => by simp [pathVertices] at hi,
        by simp [pathVertices]⟩, rfl, rfl⟩
    | @cons x y p' e ih =>
      rcases ih with ⟨⟨hpos, hwalk, hnod⟩, h0, hlast⟩
      have hadj : adjCount x y = 1 := by
        have hle := adj_le_one hacyc hCartan x y
        have hpos' : 0 < arrowCount x y := Fintype.card_pos_iff.mpr ⟨e⟩
        unfold adjCount at hle ⊢; omega
      refine ⟨⟨by simp [pathVertices], ?_, pathVertices_nodup hacyc (p'.cons e)⟩, ?_, ?_⟩
      · refine isWalk_append hwalk (fun i hi => by simp at hi) fun h1 _ => ?_
        have hlast_eq : (pathVertices p')[(pathVertices p').length - 1]'(by omega) = x := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
          exact Option.some.inj hlast
        simpa [hlast_eq] using hadj
      · unfold pathVertices
        rw [List.getElem?_append_left hpos]; exact h0
      · simp [pathVertices]
  have hp_inj : ∀ {a b : W} (p₁ p₂ : Quiver.Path a b),
      pathVertices p₁ = pathVertices p₂ → p₁ = p₂ := by
    intro a b p₁
    induction p₁ with
    | nil =>
      intro p₂ h
      cases p₂ with
      | nil => rfl
      | cons q e =>
        have hl := congrArg List.length h
        simp [pathVertices_length] at hl
    | @cons x₁ y p₁' e₁ ih =>
      intro p₂ h
      cases p₂ with
      | nil =>
        have hl := congrArg List.length h
        simp [pathVertices_length] at hl
      | @cons x₂ _ p₂' e₂ =>
        unfold pathVertices at h
        have h1 : pathVertices p₁' = pathVertices p₂' := List.append_inj_left' h rfl
        have hx : x₁ = x₂ := by
          have hl1 := (hpv_simple p₁').2.2
          have hl2 := (hpv_simple p₂').2.2
          rw [h1] at hl1
          exact Option.some.inj (hl1.symm.trans hl2)
        subst hx
        have hp' := ih p₂' h1
        subst hp'
        have hcard1 : Fintype.card (x₁ ⟶ y) ≤ 1 := by
          have hle := adj_le_one hacyc hCartan x₁ y
          unfold adjCount arrowCount at hle; omega
        have heq : e₁ = e₂ := Fintype.card_le_one_iff.mp hcard1 e₁ e₂
        subst heq; rfl
  have hpc_le1 : ∀ a b : W, pathCount hacyc a b ≤ 1 := by
    intro a b
    unfold pathCount
    rw [@Fintype.card_le_one_iff _ (fintypePath hacyc a b)]
    intro p₁ p₂
    have h1 := hpv_simple p₁
    have h2 := hpv_simple p₂
    exact hp_inj p₁ p₂ (simpleWalk_unique hacyc hCartan h1.1 h2.1 (h1.2.1.trans h2.2.1.symm)
      (h1.2.2.trans h2.2.2.symm))
  have hpc_sum : ∀ u : W, u ≠ v → pathCount hacyc v u + pathCount hacyc u v ≤ 1 := by
    intro u hne
    by_contra hgt
    have h1 : 0 < pathCount hacyc v u := by have := hpc_le1 u v; omega
    have h2 : 0 < pathCount hacyc u v := by have := hpc_le1 v u; omega
    obtain ⟨p⟩ := (@Fintype.card_pos_iff _ (fintypePath hacyc v u)).mp h1
    obtain ⟨q⟩ := (@Fintype.card_pos_iff _ (fintypePath hacyc u v)).mp h2
    have h0 := hacyc v (p.comp q)
    rw [Quiver.Path.length_comp] at h0
    cases p with
    | nil => exact hne rfl
    | cons _ _ => simp at h0
  unfold wVal cOut rIn
  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    pathCount_self hacyc v]
  have herase : ∑ u ∈ Finset.univ.erase v, (pathCount hacyc v u + pathCount hacyc u v) ≤
      (Finset.univ.erase v).card := by
    calc ∑ u ∈ Finset.univ.erase v, (pathCount hacyc v u + pathCount hacyc u v)
        ≤ ∑ _u ∈ Finset.univ.erase v, 1 :=
          Finset.sum_le_sum fun u hu => hpc_sum u (Finset.mem_erase.mp hu).1
      _ = (Finset.univ.erase v).card := by simp
  have hcard_e : (Finset.univ.erase v).card = Fintype.card W - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hposW : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- Leg recurrence along a simple walk starting at a degree-1 leaf with degree-2 interior vertices. -/
lemma leg_formula (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (l : List W) (hl : IsSimpleWalk l) (hdeg0 : deg (l[0]'hl.1) = 1)
    (hdeg_int : ∀ i (hi1 : 0 < i) (hi2 : i + 1 < l.length), deg (l[i]'(by omega)) = 2) :
    ∀ (k : ℕ) (hk : k < l.length),
      wVal hacyc (l[k]'hk) + k * (k + 1) = (k + 1) * wVal hacyc (l[0]'hl.1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero => simp
    | succ k' =>
      cases k' with
      | zero =>
        -- `k = 1`: `nbrs l[0] = {l[1]}`
        have hnb1 : l[1]'hk ∈ nbrs (l[0]'hl.1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [adjCount_comm, hl.2.1 0 hk]; exact Nat.zero_lt_one
        have hcard1 : (nbrs (l[0]'hl.1)).card = 1 := by
          rw [← deg_eq_card_nbrs hacyc hCartan, hdeg0]
        have hsing : nbrs (l[0]'hl.1) = {l[1]'hk} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hnb1, fun y hy => by
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
            rw [hz, Finset.mem_singleton] at hnb1 hy
            rw [hy, hnb1]⟩
        have hc0 := cartan_sum_nbrs hacyc hCartan (l[0]'hl.1)
        rw [hsing, Finset.sum_singleton] at hc0
        change wVal hacyc (l[1]'hk) + 1 * (1 + 1) = (1 + 1) * wVal hacyc (l[0]'hl.1)
        omega
      | succ k'' =>
        -- `k = k'' + 2`: `nbrs l[k'' + 1] = {l[k''], l[k'' + 2]}`
        have hlt1 : k'' + 1 < l.length := by omega
        have hlt0 : k'' < l.length := by omega
        have hne : l[k'']'hlt0 ≠ l[k'' + 2]'hk := fun h => by
          have := nodup_getElem_inj hl.2.2 hlt0 hk h; omega
        have hm1 : l[k'']'hlt0 ∈ nbrs (l[k'' + 1]'hlt1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hl.2.1 k'' hlt1]; exact Nat.zero_lt_one
        have hm2 : l[k'' + 2]'hk ∈ nbrs (l[k'' + 1]'hlt1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [adjCount_comm, hl.2.1 (k'' + 1) hk]; exact Nat.zero_lt_one
        have hsub : {l[k'']'hlt0, l[k'' + 2]'hk} ⊆ nbrs (l[k'' + 1]'hlt1) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hcard2 : (nbrs (l[k'' + 1]'hlt1)).card = 2 := by
          rw [← deg_eq_card_nbrs hacyc hCartan, hdeg_int (k'' + 1) (by omega) hk]
        have heq_nb : nbrs (l[k'' + 1]'hlt1) = {l[k'']'hlt0, l[k'' + 2]'hk} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hcard2])).symm
        have hc := cartan_sum_nbrs hacyc hCartan (l[k'' + 1]'hlt1)
        rw [heq_nb, Finset.sum_pair hne] at hc
        have ih0 := ih k'' (by omega) hlt0
        have ih1 := ih (k'' + 1) (by omega) hlt1
        nlinarith

private lemma exists_maximal_list (P : List W → Prop)
    (hbound : ∀ l, P l → l.length ≤ Fintype.card W) (hex : ∃ l, P l) :
    ∃ l, P l ∧ ∀ l', P l' → l'.length ≤ l.length := by
  obtain ⟨l₀, hl₀⟩ := hex
  suffices ∀ m (l : List W), P l → Fintype.card W - l.length ≤ m →
      ∃ l', P l' ∧ ∀ l'', P l'' → l''.length ≤ l'.length by
    exact this (Fintype.card W) l₀ hl₀ (Nat.sub_le _ _)
  intro m
  induction m with
  | zero =>
    intro l hl hm
    exact ⟨l, hl, fun l'' hl'' => by have := hbound l'' hl''; omega⟩
  | succ m ih =>
    intro l hl hm
    by_cases hmax : ∀ l'', P l'' → l''.length ≤ l.length
    · exact ⟨l, hl, hmax⟩
    · push_neg at hmax
      obtain ⟨l₁, hl₁, hlt⟩ := hmax
      have := hbound l₁ hl₁
      exact ih l₁ hl₁ (by omega)

/-- Endpoint of a maximal simple walk starting `x :: y :: ...` (or any maximal simple walk)
has degree `1`. -/
lemma maximal_walk_last_deg_one (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (l : List W) (hl : IsSimpleWalk l) (hlen2 : 2 ≤ l.length)
    (hmax : ∀ z : W, z ∉ l → adjCount (l[l.length - 1]'(by omega)) z = 1 → False) :
    deg (l[l.length - 1]'(by omega)) = 1 := by
  rw [deg_eq_card_nbrs hacyc hCartan]
  have hprev_mem : l[l.length - 2]'(by omega) ∈ nbrs (l[l.length - 1]'(by omega)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have ha : adjCount (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega)) = 1 := by
      simpa [show l.length - 2 + 1 = l.length - 1 by omega] using hl.2.1 (l.length - 2) (by omega)
    rw [ha]; exact Nat.zero_lt_one
  apply Finset.card_eq_one.mpr
  refine ⟨l[l.length - 2]'(by omega), Finset.eq_singleton_iff_unique_mem.mpr ⟨hprev_mem, fun z hz => ?_⟩⟩
  have hadj : adjCount (l[l.length - 1]'(by omega)) z = 1 := by
    have hpos := (Finset.mem_filter.mp hz).2
    have hle := adj_le_one hacyc hCartan z (l[l.length - 1]'(by omega))
    rw [adjCount_comm]; omega
  by_cases hzm : z ∈ l
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hzm
    by_cases hi_prev : i = l.length - 2
    · subst hi_prev; rfl
    · have hi_ne_last : i ≠ l.length - 1 := by
        rintro rfl; rw [adjCount_self hacyc] at hadj; omega
      have hsub := no_cycle hacyc hCartan (l.drop i) (by rw [List.length_drop]; omega)
        (hl.2.2.sublist (List.drop_sublist i l)) (isWalk_drop hl.2.1 i) (by
          have hlast_d : (l.drop i)[(l.drop i).length - 1]'(by rw [List.length_drop]; omega) =
              l[l.length - 1]'(by omega) := by
            rw [List.getElem_drop]; congr 1; rw [List.length_drop]; omega
          have hfirst_d : (l.drop i)[0]'(by rw [List.length_drop]; omega) = l[i]'hi := by
            rw [List.getElem_drop]; congr 1
          rw [hlast_d, hfirst_d]; exact hadj)
      exact hsub.elim
  · exact (hmax z hzm hadj).elim

/-- Clean strong-induction version: any simple walk starting with the same two vertices as a
maximal degree-`≤ 2` leg is a prefix of that leg. -/
lemma walk_prefix_of_leg (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (l : List W) (hl : IsSimpleWalk l) (hlen2 : 2 ≤ l.length)
    (hdeg_tail : ∀ i (hi1 : 0 < i) (hi2 : i < l.length), deg (l[i]'hi2) ≤ 2)
    (hdeg_last : deg (l[l.length - 1]'(by omega)) = 1)
    (p : List W) (hp : IsSimpleWalk p) (hplen : 2 ≤ p.length)
    (h0 : p[0]'(by omega) = l[0]'(by omega))
    (h1 : p[1]'(by omega) = l[1]'(by omega)) :
    ∀ (t : ℕ) (ht : t < p.length), ∃ (ht' : t < l.length), p[t]'ht = l[t]'ht' := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    cases t with
    | zero => exact ⟨by omega, h0⟩
    | succ t' =>
      cases t' with
      | zero => exact ⟨by omega, h1⟩
      | succ s =>
        obtain ⟨hs0, heq0⟩ := ih s (by omega) (by omega)
        obtain ⟨hs1, heq1⟩ := ih (s + 1) (by omega) (by omega)
        have hne_p : p[s]'(by omega) ≠ p[s + 2]'ht := fun h => by
          have := nodup_getElem_inj hp.2.2 (by omega) ht h; omega
        have hm0 : p[s]'(by omega) ∈ nbrs (l[s + 1]'hs1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have ha : adjCount (p[s]'(by omega)) (l[s + 1]'hs1) = 1 := by
            rw [← heq1]; exact hp.2.1 s (by omega)
          rw [ha]; exact Nat.zero_lt_one
        have hm2 : p[s + 2]'ht ∈ nbrs (l[s + 1]'hs1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have ha : adjCount (p[s + 2]'ht) (l[s + 1]'hs1) = 1 := by
            rw [← heq1, adjCount_comm]; exact hp.2.1 (s + 1) ht
          rw [ha]; exact Nat.zero_lt_one
        have hdeg2 : 2 ≤ deg (l[s + 1]'hs1) := by
          rw [deg_eq_card_nbrs hacyc hCartan]
          have hsub : {p[s]'(by omega), p[s + 2]'ht} ⊆ nbrs (l[s + 1]'hs1) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          calc 2 = ({p[s]'(by omega), p[s + 2]'ht} : Finset W).card := (Finset.card_pair hne_p).symm
            _ ≤ (nbrs (l[s + 1]'hs1)).card := Finset.card_le_card hsub
        have hs2 : s + 2 < l.length := by
          by_contra hge
          have heq_last : s + 1 = l.length - 1 := by omega
          have h1' : deg (l[s + 1]'hs1) = 1 := by simpa [heq_last] using hdeg_last
          omega
        have hdeg_eq2 : (nbrs (l[s + 1]'hs1)).card = 2 := by
          rw [← deg_eq_card_nbrs hacyc hCartan]
          have := hdeg_tail (s + 1) (by omega) hs1; omega
        have hne_l : l[s]'hs0 ≠ l[s + 2]'hs2 := fun h => by
          have := nodup_getElem_inj hl.2.2 hs0 hs2 h; omega
        have hlm0 : l[s]'hs0 ∈ nbrs (l[s + 1]'hs1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hl.2.1 s hs1]; exact Nat.zero_lt_one
        have hlm2 : l[s + 2]'hs2 ∈ nbrs (l[s + 1]'hs1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [adjCount_comm, hl.2.1 (s + 1) hs2]; exact Nat.zero_lt_one
        have hnb_eq : nbrs (l[s + 1]'hs1) = {l[s]'hs0, l[s + 2]'hs2} :=
          (Finset.eq_of_subset_of_card_le (by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption) (by rw [Finset.card_pair hne_l, hdeg_eq2])).symm
        rw [hnb_eq, Finset.mem_insert, Finset.mem_singleton] at hm2
        rcases hm2 with hbad | hgood
        · exact (hne_p (heq0.trans hbad.symm)).elim
        · exact ⟨hs2, hgood⟩

/-- No vertex can have degree `3` (kills all spider trees). -/
lemma no_deg_three (hacyc : IsAcyclic W)
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y)
    (hconn : ∀ x y : W, Nonempty (Quiver.Path (V := Quiver.Symmetrify W) x y))
    (v₀ : W) : deg v₀ ≠ 3 := by
  intro hdeg3
  have hdeg_other : ∀ z : W, z ≠ v₀ → deg z ≤ 2 := by
    intro z hne
    have hle := deg_le_three hacyc hCartan z
    have hne3 : deg z ≠ 3 := fun h3 => hne (deg_three_unique hacyc hCartan hconn h3 hdeg3)
    omega
  -- For each neighbor `a ∈ nbrs v₀`, build the maximal simple walk `leg a` starting `v₀ :: a :: ...`.
  have hex_leg : ∀ a : W, a ∈ nbrs v₀ →
      ∃ l : List W, IsSimpleWalk l ∧ ∃ (h2 : 2 ≤ l.length),
        l[0]'(by omega) = v₀ ∧ l[1]'(by omega) = a ∧
        deg (l[l.length - 1]'(by omega)) = 1 ∧
        (∀ i (hi1 : 0 < i) (hi2 : i + 1 < l.length), deg (l[i]'(by omega)) = 2) ∧
        (∀ z : W, (∃ p : List W, IsSimpleWalk p ∧ ∃ (hp2 : 2 ≤ p.length),
            p[0]'(by omega) = v₀ ∧ p[1]'(by omega) = a ∧ p[p.length - 1]'(by omega) = z) →
          z ∈ l.tail) := by
    intro a ha
    let P : List W → Prop := fun l =>
      IsSimpleWalk l ∧ ∃ h2 : 2 ≤ l.length, l[0]'(by omega) = v₀ ∧ l[1]'(by omega) = a
    have hadj : adjCount v₀ a = 1 := by
      have hpos := (Finset.mem_filter.mp ha).2
      have hle := adj_le_one hacyc hCartan a v₀
      rw [adjCount_comm]; omega
    have hne_va : v₀ ≠ a := by rintro rfl; rw [adjCount_self hacyc] at hadj; omega
    have hexP : ∃ l, P l :=
      ⟨[v₀, a], ⟨by simp, fun i hi => by
        have : i = 0 := by simp at hi; omega
        subst this; exact hadj, by simp [hne_va]⟩, by simp, rfl, rfl⟩
    obtain ⟨l, ⟨hl, hlen2, hl0, hl1⟩, hmax⟩ := exists_maximal_list P
      (fun l' h' => h'.1.2.2.length_le_card) hexP
    have hdeg_tail : ∀ i (hi1 : 0 < i) (hi2 : i < l.length), deg (l[i]'hi2) ≤ 2 := by
      intro i hi1 hi2
      apply hdeg_other
      intro heq
      have := nodup_getElem_inj hl.2.2 hi2 (by omega) (heq.trans hl0.symm)
      omega
    have hdeg_last : deg (l[l.length - 1]'(by omega)) = 1 := by
      refine maximal_walk_last_deg_one hacyc hCartan l hl hlen2 fun z hzm hadjz => ?_
      have hP' : P (l ++ [z]) := by
        refine ⟨⟨by simp, ?_, ?_⟩, by simp; omega, ?_, ?_⟩
        · refine isWalk_append hl.2.1 (fun i hi => by simp at hi) fun _ _ => hadjz
        · rw [List.nodup_append]
          exact ⟨hl.2.2, List.nodup_singleton z, fun u hu v hv heq => by
            simp at hv; subst hv; subst heq; exact hzm hu⟩
        · rw [List.getElem_append_left (by omega)]; exact hl0
        · rw [List.getElem_append_left (by omega)]; exact hl1
      have := hmax (l ++ [z]) hP'
      simp at this
    have hdeg_int : ∀ i (hi1 : 0 < i) (hi2 : i + 1 < l.length), deg (l[i]'(by omega)) = 2 := by
      intro i hi1 hi2
      have hle := hdeg_tail i hi1 (by omega)
      have hne_nb : l[i - 1]'(by omega) ≠ l[i + 1]'hi2 := fun h => by
        have := nodup_getElem_inj hl.2.2 (by omega) hi2 h; omega
      have hge : 2 ≤ deg (l[i]'(by omega)) := by
        rw [deg_eq_card_nbrs hacyc hCartan]
        have hsub : {l[i - 1]'(by omega), l[i + 1]'hi2} ⊆ nbrs (l[i]'(by omega)) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have ha' : adjCount (l[i - 1]'(by omega)) (l[i]'(by omega)) = 1 := by
              simpa [show i - 1 + 1 = i by omega] using hl.2.1 (i - 1) (by omega)
            rw [ha']; exact Nat.zero_lt_one
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have ha' : adjCount (l[i + 1]'hi2) (l[i]'(by omega)) = 1 := by
              rw [adjCount_comm]; exact hl.2.1 i hi2
            rw [ha']; exact Nat.zero_lt_one
        calc 2 = ({l[i - 1]'(by omega), l[i + 1]'hi2} : Finset W).card := (Finset.card_pair hne_nb).symm
          _ ≤ (nbrs (l[i]'(by omega))).card := Finset.card_le_card hsub
      omega
    refine ⟨l, hl, hlen2, hl0, hl1, hdeg_last, hdeg_int, ?_⟩
    rintro z ⟨p, hp, hplen, hp0, hp1, hplast⟩
    obtain ⟨hlt', heq⟩ := walk_prefix_of_leg hacyc hCartan l hl hlen2 hdeg_tail hdeg_last
      p hp hplen (hp0.trans hl0.symm) (hp1.trans hl1.symm) (p.length - 1) (by omega)
    rw [hplast] at heq
    rw [heq]
    have hmem_t : l[p.length - 1]'hlt' = l.tail[p.length - 2]'(by rw [List.length_tail]; omega) := by
      rw [List.getElem_tail]; congr 1; omega
    rw [hmem_t]; exact List.getElem_mem _
  -- Apply `leg_formula` to the reversed leg of each `a ∈ nbrs v₀` to get `2 * w(a) ≥ w(v₀) + 2 * (l.length - 1)`.
  have hleg_ineq : ∀ a : W, a ∈ nbrs v₀ →
      ∃ L : ℕ, ∃ S : Finset W, S.card = L ∧ v₀ ∉ S ∧
        (∀ z : W, (∃ p : List W, IsSimpleWalk p ∧ ∃ (hp2 : 2 ≤ p.length),
            p[0]'(by omega) = v₀ ∧ p[1]'(by omega) = a ∧ p[p.length - 1]'(by omega) = z) → z ∈ S) ∧
        wVal hacyc v₀ + 2 * L ≤ 2 * wVal hacyc a := by
    intro a ha
    obtain ⟨l, hl, hlen2, hl0, hl1, hdeg_last, hdeg_int, hcov⟩ := hex_leg a ha
    let L := l.length - 1
    let lr := l.reverse
    have hlr : IsSimpleWalk lr := isSimpleWalk_reverse hl
    have hlr_len : lr.length = L + 1 := by dsimp [lr, L]; rw [List.length_reverse]; omega
    have hlr0 : lr[0]'hlr.1 = l[l.length - 1]'(by omega) := by
      dsimp [lr]; rw [List.getElem_reverse]; congr 1
    have hlrL : lr[L]'(by omega) = v₀ := by
      dsimp [lr]; rw [List.getElem_reverse]; simpa [L, show l.length - 1 - (l.length - 1) = 0 by omega] using hl0
    have hlrLm1 : lr[L - 1]'(by omega) = a := by
      dsimp [lr]; rw [List.getElem_reverse]
      have hidx : l.length - 1 - (L - 1) = 1 := by omega
      simpa [hidx] using hl1
    have hlr_deg0 : deg (lr[0]'hlr.1) = 1 := by rw [hlr0]; exact hdeg_last
    have hlr_deg_int : ∀ i (hi1 : 0 < i) (hi2 : i + 1 < lr.length), deg (lr[i]'(by omega)) = 2 := by
      intro i hi1 hi2
      dsimp [lr]
      rw [List.getElem_reverse]
      exact hdeg_int (l.length - 1 - i) (by rw [List.length_reverse] at hi2; omega)
        (by rw [List.length_reverse] at hi2; omega)
    have hfL := leg_formula hacyc hCartan lr hlr hlr_deg0 hlr_deg_int L (by omega)
    have hfLm1 := leg_formula hacyc hCartan lr hlr hlr_deg0 hlr_deg_int (L - 1) (by omega)
    rw [hlrL] at hfL
    rw [hlrLm1] at hfLm1
    have hL1 : 1 ≤ L := by omega
    have hsub1 : L - 1 + 1 = L := by omega
    rw [hsub1] at hfLm1
    -- Eliminate `wVal (lr[0])`!
    have heq_mul : (L + 1) * wVal hacyc a = L * wVal hacyc v₀ + L * (L + 1) := by
      have h1 : (L + 1) * (wVal hacyc a + (L - 1) * L) = L * (wVal hacyc v₀ + L * (L + 1)) := by
        calc (L + 1) * (wVal hacyc a + (L - 1) * L)
            = (L + 1) * (L * wVal hacyc (lr[0]'hlr.1)) := by rw [hfLm1]
          _ = L * ((L + 1) * wVal hacyc (lr[0]'hlr.1)) := by ring
          _ = L * (wVal hacyc v₀ + L * (L + 1)) := by rw [hfL]
      have h2 : (L - 1) * L + L = L * L := by
        have : L = (L - 1) + 1 := by omega
        nlinarith
      nlinarith
    have hineq : wVal hacyc v₀ + 2 * L ≤ 2 * wVal hacyc a := by
      have h2L : L + 1 ≤ 2 * L := by omega
      have hmul : (L + 1) * (wVal hacyc v₀ + 2 * L) ≤ (L + 1) * (2 * wVal hacyc a) := by nlinarith
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos L)
    refine ⟨L, l.tail.toFinset, ?_, ?_, fun z hz => List.mem_toFinset.mpr (hcov z hz), hineq⟩
    · rw [List.toFinset_card_of_nodup hl.2.2.tail, List.length_tail]
    · rw [List.mem_toFinset]
      intro hm
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hm
      rw [List.length_tail] at ht
      rw [List.getElem_tail] at hteq
      have := nodup_getElem_inj hl.2.2 (by omega) (by omega) (hteq.trans hl0.symm)
      omega
  -- Sum over the 3 neighbors in `nbrs v₀`: their sets `S_a` cover `Finset.univ.erase v₀`!
  choose L_of S_of hcardS hv0_not hcovS hineqS using hleg_ineq
  have hcov_all : Finset.univ.erase v₀ ⊆ (nbrs v₀).biUnion (fun a => if h : a ∈ nbrs v₀ then S_of a h else ∅) := by
    intro z hz
    have hne : z ≠ v₀ := (Finset.mem_erase.mp hz).1
    obtain ⟨p, hp, hp0, hplast⟩ := exists_simpleWalk hacyc hCartan hconn v₀ z
    have hplen : 2 ≤ p.length := by
      by_contra hlt
      have hp1 : p.length = 1 := by have := hp.1; omega
      have hv0' : p[0]'(by omega) = v₀ := by rw [List.getElem?_eq_getElem (by omega)] at hp0; exact Option.some.inj hp0
      have hz' : p[0]'(by omega) = z := by
        rw [List.getLast?_eq_getElem?, hp1, List.getElem?_eq_getElem (by omega)] at hplast
        exact Option.some.inj hplast
      exact hne (hz'.symm.trans hv0')
    have hp0' : p[0]'(by omega) = v₀ := by rw [List.getElem?_eq_getElem (by omega)] at hp0; exact Option.some.inj hp0
    have hpl' : p[p.length - 1]'(by omega) = z := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hplast
      exact Option.some.inj hplast
    have ha_mem : p[1]'(by omega) ∈ nbrs v₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [adjCount_comm, ← hp0', hp.2.1 0 (by omega)]; exact Nat.zero_lt_one
    refine Finset.mem_biUnion.mpr ⟨p[1]'(by omega), ha_mem, ?_⟩
    rw [dif_pos ha_mem]
    exact hcovS (p[1]'(by omega)) ha_mem z ⟨p, hp, hplen, hp0', rfl, hpl'⟩
  have hcard_le : Fintype.card W - 1 ≤ ∑ a ∈ (nbrs v₀).attach, L_of a.1 a.2 := by
    have h1 : (Finset.univ.erase v₀).card ≤
        ((nbrs v₀).biUnion (fun a => if h : a ∈ nbrs v₀ then S_of a h else ∅)).card :=
      Finset.card_le_card hcov_all
    have h2 := Finset.card_biUnion_le (s := nbrs v₀) (t := fun a => if h : a ∈ nbrs v₀ then S_of a h else ∅)
    have h3 : (∑ a ∈ nbrs v₀, (if h : a ∈ nbrs v₀ then S_of a h else ∅).card) =
        ∑ a ∈ (nbrs v₀).attach, L_of a.1 a.2 := by
      rw [← Finset.sum_attach (s := nbrs v₀)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dif_pos a.2, hcardS a.1 a.2]
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at h1
    omega
  have hsum_ineq : ∑ a ∈ (nbrs v₀).attach, (wVal hacyc v₀ + 2 * L_of a.1 a.2) ≤
      ∑ a ∈ (nbrs v₀).attach, 2 * wVal hacyc a.1 :=
    Finset.sum_le_sum fun a _ => hineqS a.1 a.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_attach, ← deg_eq_card_nbrs hacyc hCartan v₀, hdeg3, smul_eq_mul] at hsum_ineq
  have hsum_att : ∑ a ∈ (nbrs v₀).attach, wVal hacyc a.1 = ∑ a ∈ nbrs v₀, wVal hacyc a :=
    Finset.sum_attach (nbrs v₀) (wVal hacyc)
  rw [hsum_att] at hsum_ineq
  have hc0 := cartan_sum_nbrs hacyc hCartan v₀
  have hub := wVal_le_card_add_one hacyc hCartan v₀
  have hposW : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

/-- Main classification theorem for a single connected finite acyclic quiver satisfying the Cartan equation. -/
lemma classify_connected_of_cartan [Nonempty W] (hacyc : IsAcyclic W)
    (hconn : ∀ x y : W, Nonempty (Quiver.Path (V := Quiver.Symmetrify W) x y))
    (hCartan : ∀ x : W, 2 * wVal hacyc x = 2 + ∑ y : W, adjCount y x * wVal hacyc y) :
    Nonempty (QuiverIso W ThreeSink) ∨ Nonempty (QuiverIso W ThreeSource) := by
  have hdeg_le2 : ∀ x : W, deg x ≤ 2 := by
    intro x
    have h3 := deg_le_three hacyc hCartan x
    have hne3 := no_deg_three hacyc hCartan hconn x
    omega
  -- Exclude `card W = 1`.
  have hcard_ge2 : 2 ≤ Fintype.card W := by
    by_contra hlt
    obtain ⟨v₀⟩ := ‹Nonempty W›
    have hcard1 : Fintype.card W = 1 := by
      have := Fintype.card_pos_iff.mpr ⟨v₀⟩; omega
    have hdeg0 : deg v₀ = 0 := by
      unfold deg
      refine Finset.sum_eq_zero fun y _ => ?_
      have hy : y = v₀ := Fintype.card_le_one_iff.mp (by omega) y v₀
      subst y; exact adjCount_self hacyc v₀
    have hc0 := hCartan v₀
    have hsum0 : ∑ y : W, adjCount y v₀ * wVal hacyc y = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      have hy : y = v₀ := Fintype.card_le_one_iff.mp (by omega) y v₀
      subst y; rw [adjCount_self hacyc, zero_mul]
    rw [hsum0, add_zero] at hc0
    have hw2 : 2 ≤ wVal hacyc v₀ := by
      unfold wVal cOut rIn
      have h1 : pathCount hacyc v₀ v₀ ≤ ∑ w : W, pathCount hacyc v₀ w :=
        Finset.single_le_sum (f := fun w => pathCount hacyc v₀ w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v₀)
      have h2 : pathCount hacyc v₀ v₀ ≤ ∑ u : W, pathCount hacyc u v₀ :=
        Finset.single_le_sum (f := fun u => pathCount hacyc u v₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v₀)
      rw [pathCount_self hacyc v₀] at h1 h2; omega
    omega
  -- Take a maximal simple walk `l` in `W`.
  obtain ⟨l, hl, hmax⟩ := exists_maximal_list (W := W) IsSimpleWalk
    (fun l' h' => h'.2.2.length_le_card)
    (by
      obtain ⟨v₀⟩ := ‹Nonempty W›
      exact ⟨[v₀], by simp, fun i hi => by simp at hi, by simp⟩)
  have hlen2 : 2 ≤ l.length := by
    by_contra hlt
    have hl1 : l.length = 1 := by have := hl.1; omega
    obtain ⟨v₁, hv₁⟩ : ∃ v₁ : W, v₁ ≠ l[0]'hl.1 := by
      by_contra hall; push_neg at hall
      have hle1 : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
      omega
    obtain ⟨p, hp, hp0, hpl⟩ := exists_simpleWalk hacyc hCartan hconn (l[0]'hl.1) v₁
    have hp_ge2 : 2 ≤ p.length := by
      by_contra hp1
      have hpe1 : p.length = 1 := by have := hp.1; omega
      have h1' : p[0]'(by omega) = l[0]'hl.1 := by rw [List.getElem?_eq_getElem (by omega)] at hp0; exact Option.some.inj hp0
      have h2' : p[0]'(by omega) = v₁ := by
        rw [List.getLast?_eq_getElem?, hpe1, List.getElem?_eq_getElem (by omega)] at hpl
        exact Option.some.inj hpl
      exact hv₁ (h2'.symm.trans h1')
    have := hmax p hp; omega
  have hdeg_last : deg (l[l.length - 1]'(by omega)) = 1 := by
    refine maximal_walk_last_deg_one hacyc hCartan l hl hlen2 fun z hzm hadj => ?_
    have hl' : IsSimpleWalk (l ++ [z]) := ⟨by simp,
      isWalk_append hl.2.1 (fun i hi => by simp at hi) fun _ _ => hadj,
      by rw [List.nodup_append]; exact ⟨hl.2.2, List.nodup_singleton z,
        fun u hu v hv heq => by simp at hv; subst hv; subst heq; exact hzm hu⟩⟩
    have := hmax (l ++ [z]) hl'; simp at this
  have hdeg_first : deg (l[0]'hl.1) = 1 := by
    have hrev := maximal_walk_last_deg_one hacyc hCartan l.reverse (isSimpleWalk_reverse hl)
      (by simpa using hlen2) fun z hzm hadj => ?_
    · simpa [List.getElem_reverse] using hrev
    · have hzm' : z ∉ l := fun h => hzm (List.mem_reverse.mpr h)
      have hl' : IsSimpleWalk (l.reverse ++ [z]) := ⟨by simp,
        isWalk_append (isWalk_reverse hl.2.1) (fun i hi => by simp at hi) fun _ _ => hadj,
        by rw [List.nodup_append]; exact ⟨List.nodup_reverse.mpr hl.2.2, List.nodup_singleton z,
          fun u hu v hv heq => by simp at hv; subst hv; subst heq; exact hzm hu⟩⟩
      have := hmax (l.reverse ++ [z]) hl'
      simp at this
  have hdeg_int : ∀ i (hi1 : 0 < i) (hi2 : i + 1 < l.length), deg (l[i]'(by omega)) = 2 := by
    intro i hi1 hi2
    have hle := hdeg_le2 (l[i]'(by omega))
    have hne_nb : l[i - 1]'(by omega) ≠ l[i + 1]'hi2 := fun h => by
      have := nodup_getElem_inj hl.2.2 (by omega) hi2 h; omega
    have hge : 2 ≤ deg (l[i]'(by omega)) := by
      rw [deg_eq_card_nbrs hacyc hCartan]
      have hsub : {l[i - 1]'(by omega), l[i + 1]'hi2} ⊆ nbrs (l[i]'(by omega)) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have ha : adjCount (l[i - 1]'(by omega)) (l[i]'(by omega)) = 1 := by
            simpa [show i - 1 + 1 = i by omega] using hl.2.1 (i - 1) (by omega)
          rw [ha]; exact Nat.zero_lt_one
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have ha : adjCount (l[i + 1]'hi2) (l[i]'(by omega)) = 1 := by
            rw [adjCount_comm]; exact hl.2.1 i hi2
          rw [ha]; exact Nat.zero_lt_one
      calc 2 = ({l[i - 1]'(by omega), l[i + 1]'hi2} : Finset W).card := (Finset.card_pair hne_nb).symm
        _ ≤ (nbrs (l[i]'(by omega))).card := Finset.card_le_card hsub
    omega
  -- Every vertex of `W` lies in `l`!
  have hcov : ∀ z : W, z ∈ l := by
    intro z
    by_cases hz0 : z = l[0]'hl.1
    · rw [hz0]; exact List.getElem_mem _
    · obtain ⟨p, hp, hp0, hpl⟩ := exists_simpleWalk hacyc hCartan hconn (l[0]'hl.1) z
      have hplen : 2 ≤ p.length := by
        by_contra hlt
        have hp1 : p.length = 1 := by have := hp.1; omega
        have h1' : p[0]'(by omega) = l[0]'hl.1 := by rw [List.getElem?_eq_getElem (by omega)] at hp0; exact Option.some.inj hp0
        have h2' : p[0]'(by omega) = z := by
          rw [List.getLast?_eq_getElem?, hp1, List.getElem?_eq_getElem (by omega)] at hpl
          exact Option.some.inj hpl
        exact hz0 (h2'.symm.trans h1')
      have hp0' : p[0]'(by omega) = l[0]'hl.1 := by rw [List.getElem?_eq_getElem (by omega)] at hp0; exact Option.some.inj hp0
      have hpl' : p[p.length - 1]'(by omega) = z := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hpl
        exact Option.some.inj hpl
      -- Since `deg l[0] = 1`, `p[1]` MUST equal `l[1]`!
      have hp1' : p[1]'(by omega) = l[1]'(by omega) := by
        have hm1 : p[1]'(by omega) ∈ nbrs (l[0]'hl.1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [adjCount_comm, ← hp0', hp.2.1 0 (by omega)]; exact Nat.zero_lt_one
        have hm2 : l[1]'(by omega) ∈ nbrs (l[0]'hl.1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [adjCount_comm, hl.2.1 0 (by omega)]; exact Nat.zero_lt_one
        have hc1 : (nbrs (l[0]'hl.1)).card = 1 := by rw [← deg_eq_card_nbrs hacyc hCartan, hdeg_first]
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
        rw [hy, Finset.mem_singleton] at hm1 hm2
        exact hm1.trans hm2.symm
      obtain ⟨hlt', heq⟩ := walk_prefix_of_leg hacyc hCartan l hl hlen2
        (fun i _ hi2 => hdeg_le2 _) hdeg_last p hp hplen hp0' hp1' (p.length - 1) (by omega)
      rw [← hpl', heq]; exact List.getElem_mem _
  have hlen_card : l.length = Fintype.card W := by
    have hto : l.toFinset = Finset.univ := Finset.ext fun z => ⟨fun _ => Finset.mem_univ z,
      fun _ => List.mem_toFinset.mpr (hcov z)⟩
    rw [← List.toFinset_card_of_nodup hl.2.2, hto, Finset.card_univ]
  -- Apply `leg_formula` to force `l.length = 3` and `w = (3, 4, 3)`!
  let n := l.length
  have hfn1 := leg_formula hacyc hCartan l hl hdeg_first hdeg_int (n - 1) (by omega)
  have hfn2 := leg_formula hacyc hCartan l hl hdeg_first hdeg_int (n - 2) (by omega)
  have hnb_last : nbrs (l[n - 1]'(by omega)) = {l[n - 2]'(by omega)} := by
    have hm : l[n - 2]'(by omega) ∈ nbrs (l[n - 1]'(by omega)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have ha : adjCount (l[n - 2]'(by omega)) (l[n - 1]'(by omega)) = 1 := by
        simpa [show n - 2 + 1 = n - 1 by omega] using hl.2.1 (n - 2) (by omega)
      rw [ha]; exact Nat.zero_lt_one
    have hc1 : (nbrs (l[n - 1]'(by omega))).card = 1 := by
      rw [← deg_eq_card_nbrs hacyc hCartan, hdeg_last]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
    rw [hy, Finset.mem_singleton] at hm
    rw [hy, hm]
  have hclast := cartan_sum_nbrs hacyc hCartan (l[n - 1]'(by omega))
  rw [hnb_last, Finset.sum_singleton] at hclast
  have hw0_eq : wVal hacyc (l[0]'hl.1) = n := by
    have hsub1 : n - 1 + 1 = n := by omega
    have hsub2 : n - 2 + 1 = n - 1 := by omega
    rw [hsub1] at hfn1
    rw [hsub2] at hfn2
    have hmul : (n + 1) * wVal hacyc (l[0]'hl.1) = (n + 1) * n := by
      have : (n - 2) * (n - 1) + 2 * (n - 1) = n * (n - 1) := by
        have : n = (n - 2) + 2 := by omega
        nlinarith
      nlinarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul
  have hf1 := leg_formula hacyc hCartan l hl hdeg_first hdeg_int 1 (by omega)
  have hub1 := wVal_le_card_add_one hacyc hCartan (l[1]'(by omega))
  rw [← hlen_card] at hub1
  have hn_le3 : n ≤ 3 := by
    change wVal hacyc (l[1]'(by omega)) + 1 * (1 + 1) = (1 + 1) * wVal hacyc (l[0]'hl.1) at hf1
    omega
  -- Exclude `n = 2`.
  have hn_eq3 : n = 3 := by
    by_contra hne3
    have hn2 : n = 2 := by omega
    have hu0_ne_u1 : l[0]'(by omega) ≠ l[1]'(by omega) := fun h => by
      have := nodup_getElem_inj hl.2.2 (by omega) (by omega) h; omega
    have hadj01 : adjCount (l[0]'(by omega)) (l[1]'(by omega)) = 1 := hl.2.1 0 (by omega)
    unfold adjCount at hadj01
    have hdir : 0 < arrowCount (l[0]'(by omega)) (l[1]'(by omega)) ∨
        0 < arrowCount (l[1]'(by omega)) (l[0]'(by omega)) := by omega
    rcases hdir with h01 | h10
    · obtain ⟨e⟩ := Fintype.card_pos_iff.mp h01
      have hpc01 : 1 ≤ pathCount hacyc (l[0]'(by omega)) (l[1]'(by omega)) :=
        (@Fintype.card_pos_iff _ (fintypePath hacyc _ _)).mpr ⟨e.toPath⟩
      have hge3 : 3 ≤ wVal hacyc (l[0]'(by omega)) := by
        unfold wVal cOut rIn
        have hc : pathCount hacyc (l[0]'(by omega)) (l[0]'(by omega)) +
            pathCount hacyc (l[0]'(by omega)) (l[1]'(by omega)) ≤
            ∑ w : W, pathCount hacyc (l[0]'(by omega)) w := by
          rw [← Finset.sum_pair hu0_ne_u1]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have hr : pathCount hacyc (l[0]'(by omega)) (l[0]'(by omega)) ≤
            ∑ u : W, pathCount hacyc u (l[0]'(by omega)) :=
          Finset.single_le_sum (f := fun u => pathCount hacyc u (l[0]'(by omega)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        rw [pathCount_self hacyc] at hc hr; omega
      omega
    · obtain ⟨e⟩ := Fintype.card_pos_iff.mp h10
      have hpc10 : 1 ≤ pathCount hacyc (l[1]'(by omega)) (l[0]'(by omega)) :=
        (@Fintype.card_pos_iff _ (fintypePath hacyc _ _)).mpr ⟨e.toPath⟩
      have hge3 : 3 ≤ wVal hacyc (l[1]'(by omega)) := by
        unfold wVal cOut rIn
        have hc : pathCount hacyc (l[1]'(by omega)) (l[1]'(by omega)) +
            pathCount hacyc (l[1]'(by omega)) (l[0]'(by omega)) ≤
            ∑ w : W, pathCount hacyc (l[1]'(by omega)) w := by
          rw [← Finset.sum_pair hu0_ne_u1.symm]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have hr : pathCount hacyc (l[1]'(by omega)) (l[1]'(by omega)) ≤
            ∑ u : W, pathCount hacyc u (l[1]'(by omega)) :=
          Finset.single_le_sum (f := fun u => pathCount hacyc u (l[1]'(by omega)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        rw [pathCount_self hacyc] at hc hr; omega
      have hw1_eq2 : wVal hacyc (l[1]'(by omega)) = 2 := by
        have hw0_2 : wVal hacyc (l[0]'hl.1) = 2 := by rw [hw0_eq, hn2]
        have h22 : wVal hacyc (l[1]'(by omega)) + 2 = 2 + 2 := by
          have := hf1
          rw [hw0_2] at this
          simpa using this
        exact Nat.add_right_cancel h22
      omega
  -- Now `n = 3`: `l = [u₀, u₁, u₂]` with `w(u₀) = 3, w(u₁) = 4, w(u₂) = 3`!
  let u₀ := l[0]'(by omega)
  let u₁ := l[1]'(by omega)
  let u₂ := l[2]'(by omega)
  have h01_ne : u₀ ≠ u₁ := fun h => by have := nodup_getElem_inj hl.2.2 (by omega) (by omega) h; omega
  have h12_ne : u₁ ≠ u₂ := fun h => by have := nodup_getElem_inj hl.2.2 (by omega) (by omega) h; omega
  have h02_ne : u₀ ≠ u₂ := fun h => by have := nodup_getElem_inj hl.2.2 (by omega) (by omega) h; omega
  have hall_u : ∀ x : W, x = u₀ ∨ x = u₁ ∨ x = u₂ := by
    intro x
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hcov x)
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hadj01 : adjCount u₀ u₁ = 1 := hl.2.1 0 (by omega)
  have hadj12 : adjCount u₁ u₂ = 1 := hl.2.1 1 (by omega)
  have hadj02 : adjCount u₀ u₂ = 0 := by
    by_contra hne0
    have hpos : 0 < adjCount u₀ u₂ := by omega
    have hle := adj_le_one hacyc hCartan u₀ u₂
    have h1 : adjCount u₀ u₂ = 1 := by omega
    have hclose : adjCount (l[l.length - 1]'(by omega)) (l[0]'(by omega)) = 1 := by
      have h2 : l.length - 1 = 2 := by omega
      rw [adjCount_comm]; simpa [h2, u₀, u₂] using h1
    exact no_cycle hacyc hCartan l (by omega) hl.2.2 hl.2.1 hclose
  have hw0_3 : wVal hacyc u₀ = 3 := by simpa [u₀, hn_eq3] using hw0_eq
  have hw2_3 : wVal hacyc u₂ = 3 := by
    have hfn2' := leg_formula hacyc hCartan l hl hdeg_first hdeg_int 2 (by omega)
    simpa [u₂, u₀, hw0_3] using hfn2'
  -- Helper: from `arrowCount a b = 1` and `arrowCount c d = 1` on a 3-vertex path, build `QuiverIso`.
  have hcase01 : (arrowCount u₀ u₁ = 1 ∧ arrowCount u₁ u₀ = 0) ∨
      (arrowCount u₀ u₁ = 0 ∧ arrowCount u₁ u₀ = 1) := by unfold adjCount at hadj01; omega
  have hcase12 : (arrowCount u₁ u₂ = 1 ∧ arrowCount u₂ u₁ = 0) ∨
      (arrowCount u₁ u₂ = 0 ∧ arrowCount u₂ u₁ = 1) := by unfold adjCount at hadj12; omega
  have h02_zero : arrowCount u₀ u₂ = 0 ∧ arrowCount u₂ u₀ = 0 := by unfold adjCount at hadj02; omega
  have hself_zero : ∀ x : W, arrowCount x x = 0 := fun x => by
    have := adjCount_self hacyc x; unfold adjCount at this; omega
  -- Helper to construct `Equiv` between `W` and `ThreeSink`/`ThreeSource`.
  rcases hcase01 with ⟨h01, h10⟩ | ⟨h01, h10⟩ <;> rcases hcase12 with ⟨h12, h21⟩ | ⟨h12, h21⟩
  · -- `u₀ → u₁ → u₂`: impossible since `wVal u₀ ≥ 4`!
    unfold arrowCount at h01 h12
    obtain ⟨e1⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (u₀ ⟶ u₁))
    obtain ⟨e2⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (u₁ ⟶ u₂))
    have hpc01 : 1 ≤ pathCount hacyc u₀ u₁ := (@Fintype.card_pos_iff _ (fintypePath hacyc _ _)).mpr ⟨e1.toPath⟩
    have hpc02 : 1 ≤ pathCount hacyc u₀ u₂ := (@Fintype.card_pos_iff _ (fintypePath hacyc _ _)).mpr ⟨e1.toPath.cons e2⟩
    have hge4 : 4 ≤ wVal hacyc u₀ := by
      unfold wVal cOut rIn
      have hset : ({u₀, u₁, u₂} : Finset W).sum (pathCount hacyc u₀) ≤ ∑ w : W, pathCount hacyc u₀ w :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [Finset.sum_insert (by simp [h01_ne, h02_ne]), Finset.sum_pair h12_ne, pathCount_self hacyc] at hset
      have hr : pathCount hacyc u₀ u₀ ≤ ∑ u : W, pathCount hacyc u u₀ :=
        Finset.single_le_sum (f := fun u => pathCount hacyc u u₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u₀)
      rw [pathCount_self hacyc] at hr; omega
    omega
  · -- `u₀ → u₁ ← u₂`: isomorphic to `ThreeSink`!
    classical
    left
    haveI : ∀ a b : ThreeSink, Subsingleton (a ⟶ b) := fun _ _ => ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
    letI : ∀ a b : ThreeSink, Fintype (a ⟶ b) := fun a b => Fintype.ofFinite _
    let eV : W ≃ ThreeSink :=
      { toFun := fun x => if x = u₀ then .v0 else if x = u₁ then .v1 else .v2
        invFun := fun | .v0 => u₀ | .v1 => u₁ | .v2 => u₂
        left_inv := fun x => by
          rcases hall_u x with rfl | rfl | rfl
          · simp
          · simp [h01_ne.symm]
          · simp [h02_ne.symm, h12_ne.symm]
        right_inv := fun t => by
          cases t with
          | v0 => simp
          | v1 => simp [h01_ne.symm]
          | v2 => simp [h02_ne.symm, h12_ne.symm] }
    have hhom : ∀ x y : W, Nonempty ((x ⟶ y) ≃ (eV x ⟶ eV y)) := by
      intro x y
      have hcard_eq : Fintype.card (x ⟶ y) = Fintype.card (eV x ⟶ eV y) := by
        have hts : ∀ a b : ThreeSink, Fintype.card (a ⟶ b) =
            if (a = .v0 ∧ b = .v1) ∨ (a = .v2 ∧ b = .v1) then 1 else 0 := by
          intro a b
          by_cases h : (a = .v0 ∧ b = .v1) ∨ (a = .v2 ∧ b = .v1)
          · rw [if_pos h]
            have : Unique (a ⟶ b) := ⟨⟨⟨h⟩⟩, fun ⟨_⟩ => rfl⟩
            exact Fintype.card_unique
          · rw [if_neg h]
            exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨h'⟩ => h h'⟩
        rw [hts]
        simp only [arrowCount] at h01 h10 h12 h21 h02_zero hself_zero
        rcases hall_u x with rfl | rfl | rfl <;> rcases hall_u y with rfl | rfl | rfl
        · simp [eV, hself_zero u₀]
        · simp [eV, h01_ne.symm, h01]
        · simp [eV, h02_ne.symm, h12_ne.symm, h02_zero.1]
        · simp [eV, h01_ne.symm, h10]
        · simp [eV, h01_ne.symm, hself_zero u₁]
        · simp [eV, h01_ne.symm, h02_ne.symm, h12_ne.symm, h12]
        · simp [eV, h02_ne.symm, h12_ne.symm, h02_zero.2]
        · simp [eV, h01_ne.symm, h02_ne.symm, h12_ne.symm, h21]
        · simp [eV, h02_ne.symm, h12_ne.symm, hself_zero u₂]
      exact ⟨Fintype.equivOfCardEq hcard_eq⟩
    exact ⟨⟨eV, fun x y => (hhom x y).some⟩⟩
  · -- `u₀ ← u₁ → u₂`: isomorphic to `ThreeSource`!
    classical
    right
    haveI : ∀ a b : ThreeSource, Subsingleton (a ⟶ b) := fun _ _ => ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
    letI : ∀ a b : ThreeSource, Fintype (a ⟶ b) := fun a b => Fintype.ofFinite _
    let eV : W ≃ ThreeSource :=
      { toFun := fun x => if x = u₀ then .v0 else if x = u₁ then .v1 else .v2
        invFun := fun | .v0 => u₀ | .v1 => u₁ | .v2 => u₂
        left_inv := fun x => by
          rcases hall_u x with rfl | rfl | rfl
          · simp
          · simp [h01_ne.symm]
          · simp [h02_ne.symm, h12_ne.symm]
        right_inv := fun t => by
          cases t with
          | v0 => simp
          | v1 => simp [h01_ne.symm]
          | v2 => simp [h02_ne.symm, h12_ne.symm] }
    have hhom : ∀ x y : W, Nonempty ((x ⟶ y) ≃ (eV x ⟶ eV y)) := by
      intro x y
      have hcard_eq : Fintype.card (x ⟶ y) = Fintype.card (eV x ⟶ eV y) := by
        have hts : ∀ a b : ThreeSource, Fintype.card (a ⟶ b) =
            if (a = .v1 ∧ b = .v0) ∨ (a = .v1 ∧ b = .v2) then 1 else 0 := by
          intro a b
          by_cases h : (a = .v1 ∧ b = .v0) ∨ (a = .v1 ∧ b = .v2)
          · rw [if_pos h]
            have : Unique (a ⟶ b) := ⟨⟨⟨h⟩⟩, fun ⟨_⟩ => rfl⟩
            exact Fintype.card_unique
          · rw [if_neg h]
            exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨h'⟩ => h h'⟩
        rw [hts]
        simp only [arrowCount] at h01 h10 h12 h21 h02_zero hself_zero
        rcases hall_u x with rfl | rfl | rfl <;> rcases hall_u y with rfl | rfl | rfl
        · simp [eV, hself_zero u₀]
        · simp [eV, h01_ne.symm, h01]
        · simp [eV, h02_ne.symm, h12_ne.symm, h02_zero.1]
        · simp [eV, h01_ne.symm, h10]
        · simp [eV, h01_ne.symm, hself_zero u₁]
        · simp [eV, h01_ne.symm, h02_ne.symm, h12_ne.symm, h12]
        · simp [eV, h02_ne.symm, h12_ne.symm, h02_zero.2]
        · simp [eV, h01_ne.symm, h02_ne.symm, h12_ne.symm, h21]
        · simp [eV, h02_ne.symm, h12_ne.symm, hself_zero u₂]
      exact ⟨Fintype.equivOfCardEq hcard_eq⟩
    exact ⟨⟨eV, fun x y => (hhom x y).some⟩⟩
  · -- `u₀ ← u₁ ← u₂`: impossible since `wVal u₂ ≥ 4`!
    unfold arrowCount at h10 h21
    obtain ⟨e1⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (u₁ ⟶ u₀))
    obtain ⟨e2⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (u₂ ⟶ u₁))
    have hpc21 : 1 ≤ pathCount hacyc u₂ u₁ := (@Fintype.card_pos_iff _ (fintypePath hacyc _ _)).mpr ⟨e2.toPath⟩
    have hpc20 : 1 ≤ pathCount hacyc u₂ u₀ := (@Fintype.card_pos_iff _ (fintypePath hacyc _ _)).mpr ⟨e2.toPath.cons e1⟩
    have hge4 : 4 ≤ wVal hacyc u₂ := by
      unfold wVal cOut rIn
      have hset : ({u₂, u₁, u₀} : Finset W).sum (pathCount hacyc u₂) ≤ ∑ w : W, pathCount hacyc u₂ w :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [Finset.sum_insert (by simp [h12_ne.symm, h02_ne.symm]), Finset.sum_pair h01_ne.symm,
        pathCount_self hacyc] at hset
      have hr : pathCount hacyc u₂ u₂ ≤ ∑ u : W, pathCount hacyc u u₂ :=
        Finset.single_le_sum (f := fun u => pathCount hacyc u u₂) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u₂)
      rw [pathCount_self hacyc] at hr; omega
    omega

private def mapCompPath {V : Type} [Quiver.{0} V] {c : Quiver.WeaklyConnectedComponent V}
    {a : ComponentSubquiver c} : ∀ {b : ComponentSubquiver c}, Quiver.Path a b → Quiver.Path a.1 b.1
  | _, .nil => .nil
  | _, .cons p' e => (mapCompPath p').cons e

private lemma mapCompPath_length {V : Type} [Quiver.{0} V] {c : Quiver.WeaklyConnectedComponent V}
    {a b : ComponentSubquiver c} (p : Quiver.Path a b) :
    (mapCompPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private def liftCompPath {V : Type} [Quiver.{0} V] {c : Quiver.WeaklyConnectedComponent V}
    {a : V} (ha : Quiver.WeaklyConnectedComponent.mk a = c) :
    ∀ {b : V} (hb : Quiver.WeaklyConnectedComponent.mk b = c),
      Quiver.Path a b → Quiver.Path (V := ComponentSubquiver c) ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil => .nil
  | _, _, .cons p' e => (liftCompPath ha ((mk_eq_of_path p').symm.trans ha) p').cons e

private lemma liftCompPath_mapCompPath {V : Type} [Quiver.{0} V]
    {c : Quiver.WeaklyConnectedComponent V} {x y : ComponentSubquiver c}
    (p : Quiver.Path x y) :
    liftCompPath x.2 y.2 (mapCompPath p) = p := by
  induction p with
  | nil => rfl
  | cons p' e ih => exact congrArg (fun q => q.cons e) ih

private lemma mapCompPath_liftCompPath {V : Type} [Quiver.{0} V]
    {c : Quiver.WeaklyConnectedComponent V} {a : V}
    (ha : Quiver.WeaklyConnectedComponent.mk a = c) {b : V}
    (hb : Quiver.WeaklyConnectedComponent.mk b = c) (p : Quiver.Path a b) :
    mapCompPath (liftCompPath ha hb p) = p := by
  induction p with
  | nil => rfl
  | cons p' e ih => exact congrArg (fun q => q.cons e) (ih ((mk_eq_of_path p').symm.trans ha))

/-- Lift the Cartan equation on `V` to every weakly connected component `ComponentSubquiver c`. -/
lemma classify_components_of_cartan {V : Type} [Quiver.{0} V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V)
    (hCartan : ∀ v : V, 2 * wVal hacyc v = 2 + ∑ u : V, adjCount u v * wVal hacyc u) :
    ∀ c : Quiver.WeaklyConnectedComponent V,
      Nonempty (QuiverIso (ComponentSubquiver c) ThreeSink) ∨
      Nonempty (QuiverIso (ComponentSubquiver c) ThreeSource) := by
  classical
  intro c
  let W := ComponentSubquiver c
  haveI : Nonempty W := by
    obtain ⟨v, rfl⟩ := Quot.exists_rep c
    exact ⟨⟨v, rfl⟩⟩
  haveI : Fintype W := Subtype.fintype _
  letI : ∀ x y : W, Fintype (x ⟶ y) := fun x y => inferInstanceAs (Fintype (x.1 ⟶ y.1))
  have hacycW : IsAcyclic W := by
    intro x p
    have h0 := hacyc x.1 (mapCompPath p)
    rwa [mapCompPath_length] at h0
  have hpath_eq : ∀ x y : W, pathCount hacycW x y = pathCount hacyc x.1 y.1 := by
    intro x y
    unfold pathCount
    let : Fintype (Quiver.Path x y) := fintypePath hacycW x y
    let : Fintype (Quiver.Path x.1 y.1) := fintypePath hacyc x.1 y.1
    refine Fintype.card_congr
      { toFun := mapCompPath
        invFun := liftCompPath x.2 y.2
        left_inv := liftCompPath_mapCompPath
        right_inv := mapCompPath_liftCompPath x.2 y.2 }
  have hcomp_zero : ∀ u v : V,
      Quiver.WeaklyConnectedComponent.mk u ≠ Quiver.WeaklyConnectedComponent.mk v →
      pathCount hacyc u v = 0 := by
    intro u v hne
    unfold pathCount
    exact @Fintype.card_eq_zero_iff _ (fintypePath hacyc u v) |>.mpr ⟨fun p => hne (mk_eq_of_path p)⟩
  have hw_eq : ∀ x : W, wVal hacycW x = wVal hacyc x.1 := by
    intro x
    unfold wVal cOut rIn
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : V => Quiver.WeaklyConnectedComponent.mk v = c)]
      have hnot : ∑ v ∈ Finset.univ.filter (fun v : V => ¬ Quiver.WeaklyConnectedComponent.mk v = c),
          pathCount hacyc x.1 v = 0 :=
        Finset.sum_eq_zero fun v hv => hcomp_zero _ _ (by rw [x.2]; exact Ne.symm (Finset.mem_filter.mp hv).2)
      rw [hnot, add_zero]
      exact Finset.sum_bij (fun (y : W) _ => y.1)
        (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
        (fun y₁ _ y₂ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
        (fun y _ => hpath_eq x y)
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : V => Quiver.WeaklyConnectedComponent.mk u = c)]
      have hnot : ∑ u ∈ Finset.univ.filter (fun u : V => ¬ Quiver.WeaklyConnectedComponent.mk u = c),
          pathCount hacyc u x.1 = 0 :=
        Finset.sum_eq_zero fun u hu => hcomp_zero _ _ (by rw [x.2]; exact (Finset.mem_filter.mp hu).2)
      rw [hnot, add_zero]
      exact Finset.sum_bij (fun (y : W) _ => y.1)
        (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
        (fun y₁ _ y₂ _ h => Subtype.ext h)
        (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
        (fun y _ => hpath_eq y x)
  have hconnW : ∀ x y : W, Nonempty (Quiver.Path (V := Quiver.Symmetrify W) x y) := by
    intro x y
    obtain ⟨p⟩ := Quotient.exact (x.2.trans y.2.symm)
    have hlift : ∀ {a b : V} (ha : Quiver.WeaklyConnectedComponent.mk a = c)
        (hb : Quiver.WeaklyConnectedComponent.mk b = c),
        Quiver.Path (V := Quiver.Symmetrify V) a b →
        Quiver.Path (V := Quiver.Symmetrify W) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb q
      induction q with
      | nil => exact .nil
      | @cons u v q' e ih =>
        have hu : Quiver.WeaklyConnectedComponent.mk u = c := by
          rcases e with e | e
          · exact (mk_eq_of_path e.toPath).trans hb
          · exact (mk_eq_of_path e.toPath).symm.trans hb
        rcases e with e | e
        · exact (ih hu).cons (Sum.inl e)
        · exact (ih hu).cons (Sum.inr e)
    exact ⟨hlift x.2 y.2 p⟩
  have hCartanW : ∀ x : W, 2 * wVal hacycW x = 2 + ∑ y : W, adjCount y x * wVal hacycW y := by
    intro x
    rw [hw_eq x, hCartan x.1]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : V => Quiver.WeaklyConnectedComponent.mk u = c)]
    have hnot : ∑ u ∈ Finset.univ.filter (fun u : V => ¬ Quiver.WeaklyConnectedComponent.mk u = c),
        adjCount u x.1 * wVal hacyc u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hne : Quiver.WeaklyConnectedComponent.mk u ≠ c := (Finset.mem_filter.mp hu).2
      have ha1 : arrowCount u x.1 = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun e =>
        hne ((mk_eq_of_path e.toPath).trans x.2)⟩
      have ha2 : arrowCount x.1 u = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun e =>
        hne ((mk_eq_of_path e.toPath).symm.trans x.2)⟩
      simp [adjCount, ha1, ha2]
    rw [hnot, add_zero]
    exact (Finset.sum_bij (fun (y : W) _ => y.1)
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
      (fun y₁ _ y₂ _ h => Subtype.ext h)
      (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
      (fun y _ => by rw [hw_eq y]; rfl)).symm
  exact classify_connected_of_cartan hacycW hconnW hCartanW

end CombinatorialClassification

/-! ## Section 6: Backward Direction — Explicit Bimodule Equivalence on `ThreeSink` / `ThreeSource` -/

section BackwardDirection

variable {k V : Type} [Field k] [Quiver.{0} V] [Fintype V]

private lemma pathAlgebra_induction {P : PathAlgebra k V → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsingle : ∀ (p : QPath V) (c : k), P (c • PathAlgebra.ofPath p.2.2 1))
    (x : PathAlgebra k V) : P x := by
  have hx : x = pathAlgebraEquivFinsupp.symm x.toFinsupp := rfl
  rw [hx]
  induction x.toFinsupp using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd _ _ hf hg
  | single p c =>
    have : pathAlgebraEquivFinsupp.symm (Finsupp.single p c) = c • PathAlgebra.ofPath p.2.2 1 := by
      apply PathAlgebra.ext
      change Finsupp.single p c = c • Finsupp.single p 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]; exact hsingle p c

omit [Fintype V] in
private lemma splitFirstArrow_nil {i j : V} (a : i ⟶ j) :
    splitFirstArrow a (.nil : Quiver.Path i i) = none := by
  cases h : splitFirstArrow a (.nil : Quiver.Path i i) with
  | none => rfl
  | some p' =>
    have hp := (splitFirstArrow_eq_some_iff a .nil p').mp h
    have hl := congrArg Quiver.Path.length hp
    rw [Quiver.Path.length_nil, Quiver.Path.length_comp, Quiver.Path.length_toPath] at hl
    omega

omit [Fintype V] in
private lemma splitFirstArrow_toPath_self {i j : V} (a : i ⟶ j) :
    splitFirstArrow a a.toPath = some .nil := by
  simpa using splitFirstArrow_comp a (.nil : Quiver.Path j j)

omit [Fintype V] in
private lemma splitFirstArrow_toPath_ne {i j₁ j₂ : V} (a₁ : i ⟶ j₁) (a₂ : i ⟶ j₂) (h : j₁ ≠ j₂) :
    splitFirstArrow a₁ a₂.toPath = none := by
  cases hsp : splitFirstArrow a₁ a₂.toPath with
  | none => rfl
  | some p' =>
    have hp := (splitFirstArrow_eq_some_iff a₁ a₂.toPath p').mp hsp
    have hfa := path_first_arrow_unique (hp.symm.trans (Quiver.Path.comp_nil _).symm)
    exact (h (congrArg (fun z => z.2.1) hfa.1)).elim

omit [Fintype V] in
private lemma splitLastArrow_nil {i j : V} (a : i ⟶ j) :
    splitLastArrow a (.nil : Quiver.Path j j) = none := rfl

omit [Fintype V] in
private lemma splitLastArrow_toPath_self {i j : V} (a : i ⟶ j) :
    splitLastArrow a a.toPath = some .nil :=
  splitLastArrow_cons a .nil

omit [Fintype V] in
private lemma splitLastArrow_toPath_ne {i₁ i₂ j : V} (a₁ : i₁ ⟶ j) (a₂ : i₂ ⟶ j) (h : i₁ ≠ i₂) :
    splitLastArrow a₁ a₂.toPath = none := by
  cases hsp : splitLastArrow a₁ a₂.toPath with
  | none => rfl
  | some q' =>
    have hq := (splitLastArrow_eq_some_iff a₁ a₂.toPath q').mp hsp
    exact (h (path_cons_inj hq).1.symm).elim

omit [Fintype V] in
private lemma qpath_ne_of_src {u₁ v₁ u₂ v₂ : V} {p₁ : Quiver.Path u₁ v₁} {p₂ : Quiver.Path u₂ v₂}
    (h : u₁ ≠ u₂) : (⟨u₁, v₁, p₁⟩ : QPath V) ≠ ⟨u₂, v₂, p₂⟩ :=
  fun heq => h (congrArg Sigma.fst heq)

omit [Fintype V] in
private lemma qpath_ne_of_tgt {u₁ v₁ u₂ v₂ : V} {p₁ : Quiver.Path u₁ v₁} {p₂ : Quiver.Path u₂ v₂}
    (h : v₁ ≠ v₂) : (⟨u₁, v₁, p₁⟩ : QPath V) ≠ ⟨u₂, v₂, p₂⟩ :=
  fun heq => h (congrArg (fun z => z.2.1) heq)

/-! ### Coordinate Action Formulas on `homP1Equiv` -/

lemma envCoord_mul_arrowLeft (x : EnvelopingAlgebra k V) {i j : V} (a : i ⟶ j) (p q : QPath V) :
    envCoord (x * (arrowElem (k := k) a ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ))) (p, q) =
      open Classical in
      if h : p.2.1 = j then
        match splitLastArrow a (pathCastTgt h p.2.2) with
        | some p' => envCoord x (⟨p.1, i, p'⟩, q)
        | none => 0
      else 0 := by
  classical
  induction x using env_induction with
  | h0 =>
    simp only [zero_mul, map_zero, Finsupp.zero_apply]
    split_ifs with h
    · cases splitLastArrow a (pathCastTgt h p.2.2) <;> rfl
    · rfl
  | hadd x y hx hy =>
    rw [add_mul, map_add, Finsupp.add_apply, hx, hy]
    split_ifs with h
    · cases splitLastArrow a (pathCastTgt h p.2.2) <;> simp
    · simp
  | hsingle pq c =>
    rcases pq with ⟨⟨u₁, v₁, p₁⟩, q₁⟩
    rw [smul_mul_assoc, map_smul, Finsupp.smul_apply]
    have hmul : envBasis (k := k) (V := V) (⟨u₁, v₁, p₁⟩, q₁) *
        (arrowElem a ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) =
        if hv : v₁ = i then envBasis (⟨u₁, j, (pathCastTgt hv p₁).cons a⟩, q₁) else 0 := by
      rw [envBasis_apply, arrowElem, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        ofPath_mul_ofPath]
      by_cases hv : v₁ = i
      · subst hv
        simp only [↓reduceDIte, mul_one, envBasis_apply, pathCastTgt]; rfl
      · simp [hv]
    rw [hmul]
    by_cases hv : v₁ = i
    · subst v₁
      simp only [↓reduceDIte, pathCastTgt, envCoord_envBasis, Finsupp.single_apply]
      by_cases hp : p.2.1 = j
      · rcases p with ⟨u, v, p⟩
        dsimp at hp; subst v
        simp only [↓reduceDIte, pathCastTgt]
        cases hsp : splitLastArrow a p with
        | none =>
          have hne : ((⟨u₁, j, p₁.cons a⟩ : QPath V), q₁) ≠ (⟨u, j, p⟩, q) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨hpeq, _⟩
            have hu : u₁ = u := congrArg Sigma.fst hpeq
            subst hu
            have h1' := Sigma.mk.inj_iff.mp hpeq
            have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
            have hp' : p₁.cons a = p := eq_of_heq h2'.2
            rw [← hp', splitLastArrow_cons] at hsp
            cases hsp
          rw [if_neg hne, smul_zero]
        | some p' =>
          have hp_eq : p = p'.cons a := (splitLastArrow_eq_some_iff a p p').mp hsp
          dsimp only
          rw [map_smul, Finsupp.smul_apply, envCoord_envBasis, Finsupp.single_apply]
          have hiff : ((⟨u₁, j, p₁.cons a⟩ : QPath V), q₁) = (⟨u, j, p⟩, q) ↔
              ((⟨u₁, i, p₁⟩ : QPath V), q₁) = (⟨u, i, p'⟩, q) := by
            simp only [Prod.mk.injEq, and_congr_left_iff]
            intro _
            subst hp_eq
            constructor
            · intro hpeq
              have hu : u₁ = u := congrArg Sigma.fst hpeq
              subst hu
              have h1' := Sigma.mk.inj_iff.mp hpeq
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              obtain ⟨_, hp'', _⟩ := path_cons_inj (eq_of_heq h2'.2)
              rw [eq_of_heq hp'']
            · intro hpeq
              have hu : u₁ = u := congrArg Sigma.fst hpeq
              subst hu
              have h1' := Sigma.mk.inj_iff.mp hpeq
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              have h3' : p₁ = p' := eq_of_heq h2'.2
              subst h3'; rfl
          by_cases hEq : ((⟨u₁, i, p₁⟩ : QPath V), q₁) = (⟨u, i, p'⟩, q)
          · rw [if_pos (hiff.mpr hEq), if_pos hEq]
          · rw [if_neg (fun hh => hEq (hiff.mp hh)), if_neg hEq]
      · rw [dif_neg hp]
        have hne : ((⟨u₁, j, p₁.cons a⟩ : QPath V), q₁) ≠ (p, q) := fun heq =>
          hp (congrArg (fun z => z.2.1) (Prod.mk.inj heq).1).symm
        rw [if_neg hne, smul_zero]
    · simp only [hv, ↓reduceDIte, map_zero, Finsupp.zero_apply, smul_zero]
      split_ifs with hp
      · cases splitLastArrow a (pathCastTgt hp p.2.2) with
        | none => rfl
        | some p' =>
          dsimp only
          rw [map_smul, Finsupp.smul_apply, envCoord_envBasis, Finsupp.single_apply]
          have hne : ((⟨u₁, v₁, p₁⟩ : QPath V), q₁) ≠ (⟨p.1, i, p'⟩, q) := fun heq =>
            hv (congrArg (fun z => z.2.1) (Prod.mk.inj heq).1)
          rw [if_neg hne, smul_zero]
      · rfl

lemma envCoord_mul_vertIdemRight (x : EnvelopingAlgebra k V) (v : V) (p q : QPath V) :
    envCoord (x * ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (vertIdem (k := k) v))) (p, q) =
      open Classical in
      if q.1 = v then envCoord x (p, q) else 0 := by
  classical
  induction x using env_induction with
  | h0 => simp
  | hadd x y hx hy =>
    rw [add_mul, map_add, Finsupp.add_apply, map_add, Finsupp.add_apply, hx, hy]
    split_ifs <;> simp
  | hsingle pq c =>
    rcases pq with ⟨p₁, ⟨u₂, v₂, q₁⟩⟩
    rw [smul_mul_assoc, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    have hmul : envBasis (k := k) (V := V) (p₁, ⟨u₂, v₂, q₁⟩) *
        ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (vertIdem (k := k) v)) =
        if u₂ = v then envBasis (p₁, ⟨u₂, v₂, q₁⟩) else 0 := by
      rw [envBasis_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← MulOpposite.op_mul]
      by_cases hu : u₂ = v
      · subst u₂
        rw [vertIdem_mul_ofPath_same, if_pos rfl, ← envBasis_apply]
      · rw [vertIdem_mul_ofPath_ne _ _ (Ne.symm hu), if_neg hu]; simp
    rw [hmul]
    by_cases hu : u₂ = v
    · subst u₂
      simp only [↓reduceIte, envCoord_envBasis, Finsupp.single_apply]
      by_cases hq : q.1 = v
      · rw [if_pos hq]
      · rw [if_neg hq]
        have hne : (p₁, (⟨v, v₂, q₁⟩ : QPath V)) ≠ (p, q) := fun heq =>
          hq (congrArg Sigma.fst (Prod.mk.inj heq).2).symm
        rw [if_neg hne, smul_zero]
    · simp only [hu, ↓reduceIte, map_zero, Finsupp.zero_apply, smul_zero]
      split_ifs with hq
      · rw [envCoord_envBasis, Finsupp.single_apply]
        have hne : (p₁, (⟨u₂, v₂, q₁⟩ : QPath V)) ≠ (p, q) := fun heq =>
          hu ((congrArg Sigma.fst (Prod.mk.inj heq).2).trans hq)
        rw [if_neg hne, smul_zero]
      · rfl

lemma envCoord_mul_arrowRight (x : EnvelopingAlgebra k V) {i j : V} (a : i ⟶ j) (p q : QPath V) :
    envCoord (x * ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (arrowElem (k := k) a))) (p, q) =
      open Classical in
      if h : q.1 = i then
        match splitFirstArrow a (pathCastSrc h.symm q.2.2) with
        | some q' => envCoord x (p, ⟨j, q.2.1, q'⟩)
        | none => 0
      else 0 := by
  classical
  induction x using env_induction with
  | h0 =>
    simp only [zero_mul, map_zero, Finsupp.zero_apply]
    split_ifs with h
    · cases splitFirstArrow a (pathCastSrc h.symm q.2.2) <;> rfl
    · rfl
  | hadd x y hx hy =>
    rw [add_mul, map_add, Finsupp.add_apply, hx, hy]
    split_ifs with h
    · cases splitFirstArrow a (pathCastSrc h.symm q.2.2) <;> simp
    · simp
  | hsingle pq c =>
    rcases pq with ⟨p₁, ⟨u₂, v₂, q₁⟩⟩
    rw [smul_mul_assoc, map_smul, Finsupp.smul_apply]
    have hmul : envBasis (k := k) (V := V) (p₁, ⟨u₂, v₂, q₁⟩) *
        ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (arrowElem (k := k) a)) =
        if hu : j = u₂ then envBasis (p₁, ⟨i, v₂, a.toPath.comp (pathCastSrc hu q₁)⟩) else 0 := by
      rw [envBasis_apply, arrowElem, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        ← MulOpposite.op_mul, ofPath_mul_ofPath]
      by_cases hu : j = u₂
      · subst hu
        simp only [↓reduceDIte, mul_one, envBasis_apply, pathCastSrc]
      · simp [hu]
    rw [hmul]
    by_cases hu : j = u₂
    · subst u₂
      simp only [↓reduceDIte, pathCastSrc, envCoord_envBasis, Finsupp.single_apply]
      by_cases hq : q.1 = i
      · rcases q with ⟨u, v, q⟩
        dsimp at hq; subst u
        simp only [↓reduceDIte, pathCastSrc]
        cases hsp : splitFirstArrow a q with
        | none =>
          have hne : (p₁, (⟨i, v₂, a.toPath.comp q₁⟩ : QPath V)) ≠ (p, ⟨i, v, q⟩) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨_, hqeq⟩
            have hv : v₂ = v := congrArg (fun z => z.2.1) hqeq
            subst hv
            have h1' := Sigma.mk.inj_iff.mp hqeq
            have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
            have hq' : a.toPath.comp q₁ = q := eq_of_heq h2'.2
            rw [← hq', splitFirstArrow_comp] at hsp
            cases hsp
          rw [if_neg hne, smul_zero]
        | some q' =>
          have hq_eq : q = a.toPath.comp q' := (splitFirstArrow_eq_some_iff a q q').mp hsp
          dsimp only
          rw [map_smul, Finsupp.smul_apply, envCoord_envBasis, Finsupp.single_apply]
          have hiff : (p₁, (⟨i, v₂, a.toPath.comp q₁⟩ : QPath V)) = (p, ⟨i, v, q⟩) ↔
              (p₁, (⟨j, v₂, q₁⟩ : QPath V)) = (p, ⟨j, v, q'⟩) := by
            simp only [Prod.mk.injEq, and_congr_right_iff]
            intro _
            subst hq_eq
            constructor
            · intro hqeq
              have hv : v₂ = v := congrArg (fun z => z.2.1) hqeq
              subst hv
              have h1' := Sigma.mk.inj_iff.mp hqeq
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              have h3' := (path_first_arrow_unique (eq_of_heq h2'.2)).2
              rw [h3']
            · intro hqeq
              have hv : v₂ = v := congrArg (fun z => z.2.1) hqeq
              subst hv
              have h1' := Sigma.mk.inj_iff.mp hqeq
              have h2' := Sigma.mk.inj_iff.mp (eq_of_heq h1'.2)
              have h3' : q₁ = q' := eq_of_heq h2'.2
              subst h3'; rfl
          by_cases hEq : (p₁, (⟨j, v₂, q₁⟩ : QPath V)) = (p, ⟨j, v, q'⟩)
          · rw [if_pos (hiff.mpr hEq), if_pos hEq]
          · rw [if_neg (fun hh => hEq (hiff.mp hh)), if_neg hEq]
      · rw [dif_neg hq]
        have hne : (p₁, (⟨i, v₂, a.toPath.comp q₁⟩ : QPath V)) ≠ (p, q) := fun heq =>
          hq (congrArg Sigma.fst (Prod.mk.inj heq).2).symm
        rw [if_neg hne, smul_zero]
    · simp only [hu, ↓reduceDIte, map_zero, Finsupp.zero_apply, smul_zero]
      split_ifs with hq
      · cases splitFirstArrow a (pathCastSrc hq.symm q.2.2) with
        | none => rfl
        | some q' =>
          dsimp only
          rw [map_smul, Finsupp.smul_apply, envCoord_envBasis, Finsupp.single_apply]
          have hne : (p₁, (⟨u₂, v₂, q₁⟩ : QPath V)) ≠ (p, ⟨j, q.2.1, q'⟩) := fun heq =>
            hu (congrArg Sigma.fst (Prod.mk.inj heq).2).symm
          rw [if_neg hne, smul_zero]
      · rfl

lemma homP1Equiv_op_arrowLeft [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V)
    {i j : V} (a : i ⟶ j) (ψ : HomToSelf (EnvelopingAlgebra k V) (CanonP1 k V)) :
    homP1Equiv hacyc
        (MulOpposite.op (arrowElem (k := k) a ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) • ψ) =
      fun ⟨u, α, w, q, p⟩ => open Classical in
        if h : w = j then
          match splitLastArrow a (pathCastTgt h p) with
          | some p' => homP1Equiv hacyc ψ ⟨u, α, i, q, p'⟩
          | none => 0
        else 0 := by
  classical
  funext ⟨u, α, w, q, p⟩
  change envCoord (ψ.toLinearMap (e1Gen (k := k) α) *
      (arrowElem (k := k) a ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ))) (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩) = _
  rw [envCoord_mul_arrowLeft]
  by_cases hw : w = j
  · subst hw
    simp only [↓reduceDIte, pathCastTgt]
    cases splitLastArrow a p <;> rfl
  · simp [hw]

lemma homP1Equiv_op_vertIdemRight [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V)
    (v : V) (ψ : HomToSelf (EnvelopingAlgebra k V) (CanonP1 k V)) :
    homP1Equiv hacyc
        (MulOpposite.op ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (vertIdem (k := k) v)) • ψ) =
      fun idx => open Classical in if idx.1 = v then homP1Equiv hacyc ψ idx else 0 := by
  classical
  funext ⟨u, α, w, q, p⟩
  change envCoord (ψ.toLinearMap (e1Gen (k := k) α) *
      ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (vertIdem (k := k) v))) (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩) = _
  rw [envCoord_mul_vertIdemRight]
  by_cases hu : u = v <;> simp [hu, homP1Equiv]

lemma homP1Equiv_op_arrowRight [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V)
    {i j : V} (a : i ⟶ j) (ψ : HomToSelf (EnvelopingAlgebra k V) (CanonP1 k V)) :
    homP1Equiv hacyc
        (MulOpposite.op ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (arrowElem (k := k) a)) • ψ) =
      fun ⟨u, α, w, q, p⟩ => open Classical in
        if h : u = i then
          match splitFirstArrow a (pathCastSrc h.symm q) with
          | some q' => homP1Equiv hacyc ψ ⟨j, α, w, q', p⟩
          | none => 0
        else 0 := by
  classical
  funext ⟨u, α, w, q, p⟩
  change envCoord (ψ.toLinearMap (e1Gen (k := k) α) *
      ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (arrowElem (k := k) a))) (⟨α.1, w, p⟩, ⟨u, α.2.1, q⟩) = _
  rw [envCoord_mul_arrowRight]
  by_cases hu : u = i
  · subst hu
    simp only [↓reduceDIte, pathCastSrc]
    cases splitFirstArrow a q <;> rfl
  · simp [hu]

/-! ### Component Structure Data for `ThreeSink` / `ThreeSource` Quivers -/

/-- Explicit vertices and arrows of a weakly connected component isomorphic to `ThreeSink` or `ThreeSource`. -/
inductive CompData (V : Type) [Quiver.{0} V] (c : Quiver.WeaklyConnectedComponent V) : Type
  | sink (v0 v1 v2 : V)
      (hv0 : Quiver.WeaklyConnectedComponent.mk v0 = c)
      (hv1 : Quiver.WeaklyConnectedComponent.mk v1 = c)
      (hv2 : Quiver.WeaklyConnectedComponent.mk v2 = c)
      (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
      (a0 : v0 ⟶ v1) (a2 : v2 ⟶ v1)
      (hvert : ∀ v : V, Quiver.WeaklyConnectedComponent.mk v = c → v = v0 ∨ v = v1 ∨ v = v2)
      (harr : ∀ α : QArrow V, Quiver.WeaklyConnectedComponent.mk α.1 = c →
        α = ⟨v0, v1, a0⟩ ∨ α = ⟨v2, v1, a2⟩)
  | source (v0 v1 v2 : V)
      (hv0 : Quiver.WeaklyConnectedComponent.mk v0 = c)
      (hv1 : Quiver.WeaklyConnectedComponent.mk v1 = c)
      (hv2 : Quiver.WeaklyConnectedComponent.mk v2 = c)
      (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
      (a0 : v1 ⟶ v0) (a2 : v1 ⟶ v2)
      (hvert : ∀ v : V, Quiver.WeaklyConnectedComponent.mk v = c → v = v0 ∨ v = v1 ∨ v = v2)
      (harr : ∀ α : QArrow V, Quiver.WeaklyConnectedComponent.mk α.1 = c →
        α = ⟨v1, v0, a0⟩ ∨ α = ⟨v1, v2, a2⟩)

omit [Fintype V] in
private noncomputable def mkCompData
    (hcomp : ∀ c : Quiver.WeaklyConnectedComponent V,
      Nonempty (QuiverIso (ComponentSubquiver c) ThreeSink) ∨
      Nonempty (QuiverIso (ComponentSubquiver c) ThreeSource))
    (c : Quiver.WeaklyConnectedComponent V) : CompData V c := by
  classical
  by_cases hs : Nonempty (QuiverIso (ComponentSubquiver c) ThreeSink)
  · let e : QuiverIso (ComponentSubquiver c) ThreeSink := Classical.choice hs
    let x0 := e.toEquiv.symm .v0
    let x1 := e.toEquiv.symm .v1
    let x2 := e.toEquiv.symm .v2
    have h01 : x0.1 ≠ x1.1 := fun h => by
      have := e.toEquiv.symm.injective (Subtype.ext h); cases this
    have h12 : x1.1 ≠ x2.1 := fun h => by
      have := e.toEquiv.symm.injective (Subtype.ext h); cases this
    have h02 : x0.1 ≠ x2.1 := fun h => by
      have := e.toEquiv.symm.injective (Subtype.ext h); cases this
    let a0 : x0.1 ⟶ x1.1 := (e.homEquiv x0 x1).symm
      ⟨Or.inl ⟨e.toEquiv.apply_symm_apply .v0, e.toEquiv.apply_symm_apply .v1⟩⟩
    let a2 : x2.1 ⟶ x1.1 := (e.homEquiv x2 x1).symm
      ⟨Or.inr ⟨e.toEquiv.apply_symm_apply .v2, e.toEquiv.apply_symm_apply .v1⟩⟩
    refine .sink x0.1 x1.1 x2.1 x0.2 x1.2 x2.2 h01 h12 h02 a0 a2 ?_ ?_
    · intro v hv
      have hsymm := congrArg Subtype.val (e.toEquiv.symm_apply_apply ⟨v, hv⟩)
      cases ht : e.toEquiv ⟨v, hv⟩ with
      | v0 => left; rw [ht] at hsymm; exact hsymm.symm
      | v1 => right; left; rw [ht] at hsymm; exact hsymm.symm
      | v2 => right; right; rw [ht] at hsymm; exact hsymm.symm
    · rintro ⟨x, y, a⟩ hx
      have hy : Quiver.WeaklyConnectedComponent.mk y = c := (mk_eq_of_path a.toPath).symm.trans hx
      have hhom : e.toEquiv ⟨x, hx⟩ ⟶ e.toEquiv ⟨y, hy⟩ := e.homEquiv ⟨x, hx⟩ ⟨y, hy⟩ a
      rcases hhom.down with ⟨hxv, hyv⟩ | ⟨hxv, hyv⟩
      · left
        have hx' : (⟨x, hx⟩ : ComponentSubquiver c) = x0 := by
          apply e.toEquiv.injective; rw [hxv, e.toEquiv.apply_symm_apply]
        have hy' : (⟨y, hy⟩ : ComponentSubquiver c) = x1 := by
          apply e.toEquiv.injective; rw [hyv, e.toEquiv.apply_symm_apply]
        have hxe : x = x0.1 := congrArg Subtype.val hx'
        have hye : y = x1.1 := congrArg Subtype.val hy'
        subst hxe; subst hye
        have ha : a = a0 := by
          apply (e.homEquiv x0 x1).injective
          haveI : Subsingleton (e.toEquiv x0 ⟶ e.toEquiv x1) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
          exact Subsingleton.elim _ _
        subst ha; rfl
      · right
        have hx' : (⟨x, hx⟩ : ComponentSubquiver c) = x2 := by
          apply e.toEquiv.injective; rw [hxv, e.toEquiv.apply_symm_apply]
        have hy' : (⟨y, hy⟩ : ComponentSubquiver c) = x1 := by
          apply e.toEquiv.injective; rw [hyv, e.toEquiv.apply_symm_apply]
        have hxe : x = x2.1 := congrArg Subtype.val hx'
        have hye : y = x1.1 := congrArg Subtype.val hy'
        subst hxe; subst hye
        have ha : a = a2 := by
          apply (e.homEquiv x2 x1).injective
          haveI : Subsingleton (e.toEquiv x2 ⟶ e.toEquiv x1) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
          exact Subsingleton.elim _ _
        subst ha; rfl
  · have hsrc : Nonempty (QuiverIso (ComponentSubquiver c) ThreeSource) :=
      (hcomp c).resolve_left hs
    let e : QuiverIso (ComponentSubquiver c) ThreeSource := Classical.choice hsrc
    let x0 := e.toEquiv.symm .v0
    let x1 := e.toEquiv.symm .v1
    let x2 := e.toEquiv.symm .v2
    have h01 : x0.1 ≠ x1.1 := fun h => by
      have := e.toEquiv.symm.injective (Subtype.ext h); cases this
    have h12 : x1.1 ≠ x2.1 := fun h => by
      have := e.toEquiv.symm.injective (Subtype.ext h); cases this
    have h02 : x0.1 ≠ x2.1 := fun h => by
      have := e.toEquiv.symm.injective (Subtype.ext h); cases this
    let a0 : x1.1 ⟶ x0.1 := (e.homEquiv x1 x0).symm
      ⟨Or.inl ⟨e.toEquiv.apply_symm_apply .v1, e.toEquiv.apply_symm_apply .v0⟩⟩
    let a2 : x1.1 ⟶ x2.1 := (e.homEquiv x1 x2).symm
      ⟨Or.inr ⟨e.toEquiv.apply_symm_apply .v1, e.toEquiv.apply_symm_apply .v2⟩⟩
    refine .source x0.1 x1.1 x2.1 x0.2 x1.2 x2.2 h01 h12 h02 a0 a2 ?_ ?_
    · intro v hv
      have hsymm := congrArg Subtype.val (e.toEquiv.symm_apply_apply ⟨v, hv⟩)
      cases ht : e.toEquiv ⟨v, hv⟩ with
      | v0 => left; rw [ht] at hsymm; exact hsymm.symm
      | v1 => right; left; rw [ht] at hsymm; exact hsymm.symm
      | v2 => right; right; rw [ht] at hsymm; exact hsymm.symm
    · rintro ⟨x, y, a⟩ hx
      have hy : Quiver.WeaklyConnectedComponent.mk y = c := (mk_eq_of_path a.toPath).symm.trans hx
      have hhom : e.toEquiv ⟨x, hx⟩ ⟶ e.toEquiv ⟨y, hy⟩ := e.homEquiv ⟨x, hx⟩ ⟨y, hy⟩ a
      rcases hhom.down with ⟨hxv, hyv⟩ | ⟨hxv, hyv⟩
      · left
        have hx' : (⟨x, hx⟩ : ComponentSubquiver c) = x1 := by
          apply e.toEquiv.injective; rw [hxv, e.toEquiv.apply_symm_apply]
        have hy' : (⟨y, hy⟩ : ComponentSubquiver c) = x0 := by
          apply e.toEquiv.injective; rw [hyv, e.toEquiv.apply_symm_apply]
        have hxe : x = x1.1 := congrArg Subtype.val hx'
        have hye : y = x0.1 := congrArg Subtype.val hy'
        subst hxe; subst hye
        have ha : a = a0 := by
          apply (e.homEquiv x1 x0).injective
          haveI : Subsingleton (e.toEquiv x1 ⟶ e.toEquiv x0) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
          exact Subsingleton.elim _ _
        subst ha; rfl
      · right
        have hx' : (⟨x, hx⟩ : ComponentSubquiver c) = x1 := by
          apply e.toEquiv.injective; rw [hxv, e.toEquiv.apply_symm_apply]
        have hy' : (⟨y, hy⟩ : ComponentSubquiver c) = x2 := by
          apply e.toEquiv.injective; rw [hyv, e.toEquiv.apply_symm_apply]
        have hxe : x = x1.1 := congrArg Subtype.val hx'
        have hye : y = x2.1 := congrArg Subtype.val hy'
        subst hxe; subst hye
        have ha : a = a2 := by
          apply (e.homEquiv x1 x2).injective
          haveI : Subsingleton (e.toEquiv x1 ⟶ e.toEquiv x2) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
          exact Subsingleton.elim _ _
        subst ha; rfl

omit [Fintype V] in
private lemma comp_path_cases_sink {c : Quiver.WeaklyConnectedComponent V}
    {v0 v1 v2 : V} {h01 : v0 ≠ v1} {h12 : v1 ≠ v2}
    {a0 : v0 ⟶ v1} {a2 : v2 ⟶ v1}
    (hvert : ∀ v : V, Quiver.WeaklyConnectedComponent.mk v = c → v = v0 ∨ v = v1 ∨ v = v2)
    (harr : ∀ α : QArrow V, Quiver.WeaklyConnectedComponent.mk α.1 = c →
      α = ⟨v0, v1, a0⟩ ∨ α = ⟨v2, v1, a2⟩)
    (p : QPath V) (hp : Quiver.WeaklyConnectedComponent.mk p.1 = c) :
    p = ⟨v0, v0, .nil⟩ ∨ p = ⟨v1, v1, .nil⟩ ∨ p = ⟨v2, v2, .nil⟩ ∨
    p = ⟨v0, v1, a0.toPath⟩ ∨ p = ⟨v2, v1, a2.toPath⟩ := by
  rcases p with ⟨u, v, p⟩
  dsimp at hp
  cases p with
  | nil =>
    rcases hvert u hp with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | @cons x _ p' e =>
    cases p' with
    | nil =>
      rcases harr ⟨u, v, e⟩ hp with h | h
      · have hu : u = v0 := congrArg Sigma.fst h
        have hv : v = v1 := congrArg (fun z => z.2.1) h
        subst hu; subst hv
        have he : e = a0 := by
          have h1 := Sigma.mk.inj_iff.mp h
          have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
          exact eq_of_heq h2.2
        subst he
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hu : u = v2 := congrArg Sigma.fst h
        have hv : v = v1 := congrArg (fun z => z.2.1) h
        subst hu; subst hv
        have he : e = a2 := by
          have h1 := Sigma.mk.inj_iff.mp h
          have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
          exact eq_of_heq h2.2
        subst he
        exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | @cons w _ p'' e₁ =>
      have hw : Quiver.WeaklyConnectedComponent.mk w = c := (mk_eq_of_path p'').symm.trans hp
      have hx : Quiver.WeaklyConnectedComponent.mk x = c := (mk_eq_of_path (p''.cons e₁)).symm.trans hp
      have hx_tgt : x = v1 := by
        rcases harr ⟨w, x, e₁⟩ hw with h | h <;> exact congrArg (fun z => z.2.1) h
      rcases harr ⟨x, v, e⟩ hx with h | h
      · exact (h01 ((congrArg Sigma.fst h).symm.trans hx_tgt)).elim
      · exact (h12 (hx_tgt.symm.trans (congrArg Sigma.fst h))).elim

omit [Fintype V] in
private lemma comp_path_cases_source {c : Quiver.WeaklyConnectedComponent V}
    {v0 v1 v2 : V} {h01 : v0 ≠ v1} {h12 : v1 ≠ v2}
    {a0 : v1 ⟶ v0} {a2 : v1 ⟶ v2}
    (hvert : ∀ v : V, Quiver.WeaklyConnectedComponent.mk v = c → v = v0 ∨ v = v1 ∨ v = v2)
    (harr : ∀ α : QArrow V, Quiver.WeaklyConnectedComponent.mk α.1 = c →
      α = ⟨v1, v0, a0⟩ ∨ α = ⟨v1, v2, a2⟩)
    (p : QPath V) (hp : Quiver.WeaklyConnectedComponent.mk p.1 = c) :
    p = ⟨v0, v0, .nil⟩ ∨ p = ⟨v1, v1, .nil⟩ ∨ p = ⟨v2, v2, .nil⟩ ∨
    p = ⟨v1, v0, a0.toPath⟩ ∨ p = ⟨v1, v2, a2.toPath⟩ := by
  rcases p with ⟨u, v, p⟩
  dsimp at hp
  cases p with
  | nil =>
    rcases hvert u hp with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | @cons x _ p' e =>
    cases p' with
    | nil =>
      rcases harr ⟨u, v, e⟩ hp with h | h
      · have hu : u = v1 := congrArg Sigma.fst h
        have hv : v = v0 := congrArg (fun z => z.2.1) h
        subst hu; subst hv
        have he : e = a0 := by
          have h1 := Sigma.mk.inj_iff.mp h
          have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
          exact eq_of_heq h2.2
        subst he
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hu : u = v1 := congrArg Sigma.fst h
        have hv : v = v2 := congrArg (fun z => z.2.1) h
        subst hu; subst hv
        have he : e = a2 := by
          have h1 := Sigma.mk.inj_iff.mp h
          have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
          exact eq_of_heq h2.2
        subst he
        exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | @cons w _ p'' e₁ =>
      have hw : Quiver.WeaklyConnectedComponent.mk w = c := (mk_eq_of_path p'').symm.trans hp
      have hx : Quiver.WeaklyConnectedComponent.mk x = c := (mk_eq_of_path (p''.cons e₁)).symm.trans hp
      have hx_src : x = v1 := by
        rcases harr ⟨x, v, e⟩ hx with h | h <;> exact congrArg Sigma.fst h
      rcases harr ⟨w, x, e₁⟩ hw with h | h
      · exact (h01 ((congrArg (fun z => z.2.1) h).symm.trans hx_src)).elim
      · exact (h12 (hx_src.symm.trans (congrArg (fun z => z.2.1) h))).elim

/-! ### Vanishing of `ker coordDualDelta` and Exact Dimension Formula -/

private lemma ker_coordDualDelta_eq_bot_of_comp
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c) :
    LinearMap.ker (coordDualDelta (k := k) (V := V)) = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  by_contra hne
  change c ≠ 0 at hne
  have hex : ∃ idx : Idx0 V, c idx ≠ 0 := by
    by_contra hall; apply hne; funext idx; by_contra h; exact hall ⟨idx, h⟩
  obtain ⟨⟨u, v, w, q, p⟩, hcv⟩ := hex
  let cW : Idx0W V w → k := fun x => c x.1
  have hcW : coordDualDeltaW (k := k) w cW = 0 := by
    funext ⟨⟨u', ⟨i, j, a⟩, w', q', p'⟩, hw'⟩
    exact congrFun hc ⟨u', ⟨i, j, a⟩, w', q', p'⟩
  have hcvW : cW ⟨⟨u, v, w, q, p⟩, rfl⟩ ≠ 0 := hcv
  cases hD : D (Quiver.WeaklyConnectedComponent.mk v) with
  | sink v0 v1 v2 _ _ _ _ _ h02 a0 a2 hvert _ =>
    have hv1_absurd : ∀ (q₁ : Quiver.Path u v1) (p₁ : Quiver.Path v1 w),
        cW ⟨⟨u, v1, w, q₁, p₁⟩, rfl⟩ ≠ 0 → False := by
      intro q₁ p₁ h1
      obtain ⟨q0', hq0⟩ := ker_coordDualDeltaW_in_arrow hcW q₁ p₁ h1 a0
      obtain ⟨q2', hq2⟩ := ker_coordDualDeltaW_in_arrow hcW q₁ p₁ h1 a2
      exact h02 (path_cons_inj (hq0.symm.trans hq2)).1
    rcases hvert v rfl with rfl | rfl | rfl
    · obtain ⟨p', hp'⟩ := ker_coordDualDeltaW_out_arrow hcW q p hcvW a0
      subst hp'
      have hmove : cW ⟨⟨u, v1, w, q.cons a0, p'⟩, rfl⟩ ≠ 0 := by
        rw [ker_coordDualDeltaW_const hcW]
        rw [ker_coordDualDeltaW_const hcW] at hcvW
        have hcomp : (q.cons a0).comp p' = q.comp (a0.toPath.comp p') := by
          rw [← Quiver.Path.comp_assoc]; rfl
        rwa [hcomp]
      exact hv1_absurd _ _ hmove
    · exact hv1_absurd q p hcvW
    · obtain ⟨p', hp'⟩ := ker_coordDualDeltaW_out_arrow hcW q p hcvW a2
      subst hp'
      have hmove : cW ⟨⟨u, v1, w, q.cons a2, p'⟩, rfl⟩ ≠ 0 := by
        rw [ker_coordDualDeltaW_const hcW]
        rw [ker_coordDualDeltaW_const hcW] at hcvW
        have hcomp : (q.cons a2).comp p' = q.comp (a2.toPath.comp p') := by
          rw [← Quiver.Path.comp_assoc]; rfl
        rwa [hcomp]
      exact hv1_absurd _ _ hmove
  | source v0 v1 v2 _ _ _ _ _ h02 a0 a2 hvert _ =>
    have hv1_absurd : ∀ (q₁ : Quiver.Path u v1) (p₁ : Quiver.Path v1 w),
        cW ⟨⟨u, v1, w, q₁, p₁⟩, rfl⟩ ≠ 0 → False := by
      intro q₁ p₁ h1
      obtain ⟨p0', hp0⟩ := ker_coordDualDeltaW_out_arrow hcW q₁ p₁ h1 a0
      obtain ⟨p2', hp2⟩ := ker_coordDualDeltaW_out_arrow hcW q₁ p₁ h1 a2
      exact h02 (congrArg (fun z => z.2.1) (path_first_arrow_unique (hp0.symm.trans hp2)).1)
    rcases hvert v rfl with rfl | rfl | rfl
    · obtain ⟨q', hq'⟩ := ker_coordDualDeltaW_in_arrow hcW q p hcvW a0
      subst hq'
      have hmove : cW ⟨⟨u, v1, w, q', a0.toPath.comp p⟩, rfl⟩ ≠ 0 := by
        rw [ker_coordDualDeltaW_const hcW]
        rw [ker_coordDualDeltaW_const hcW] at hcvW
        have hcomp : q'.comp (a0.toPath.comp p) = (q'.cons a0).comp p := by
          rw [← Quiver.Path.comp_assoc]; rfl
        rwa [hcomp]
      exact hv1_absurd _ _ hmove
    · exact hv1_absurd q p hcvW
    · obtain ⟨q', hq'⟩ := ker_coordDualDeltaW_in_arrow hcW q p hcvW a2
      subst hq'
      have hmove : cW ⟨⟨u, v1, w, q', a2.toPath.comp p⟩, rfl⟩ ≠ 0 := by
        rw [ker_coordDualDeltaW_const hcW]
        rw [ker_coordDualDeltaW_const hcW] at hcvW
        have hcomp : q'.comp (a2.toPath.comp p) = (q'.cons a2).comp p := by
          rw [← Quiver.Path.comp_assoc]; rfl
        rwa [hcomp]
      exact hv1_absurd _ _ hmove

private lemma card_idx1_eq_card_idx0_add_card_qpath [∀ u v : V, Fintype (u ⟶ v)]
    (hacyc : IsAcyclic V) (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c) :
    letI : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
    letI : Fintype (QPath V) := fintypeQPath hacyc
    Fintype.card (Idx1 V) = Fintype.card (Idx0 V) + Fintype.card (QPath V) := by
  classical
  letI : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
  letI : Fintype (QPath V) := fintypeQPath hacyc
  haveI : Finite (Quiver.WeaklyConnectedComponent V) :=
    Finite.of_surjective Quiver.WeaklyConnectedComponent.mk Quot.exists_rep
  letI : Fintype (Quiver.WeaklyConnectedComponent V) := Fintype.ofFinite _
  -- Rewrite cardinalities in terms of `cOut` and `rIn`.
  have hcardQ : Fintype.card (QPath V) = ∑ v : V, cOut hacyc v := by
    let e : QPath V ≃ Σ v : V, Unit × (Σ w : V, Quiver.Path v w) :=
      { toFun := fun ⟨u, v, p⟩ => ⟨u, (), ⟨v, p⟩⟩
        invFun := fun ⟨u, (), ⟨v, p⟩⟩ => ⟨u, v, p⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.card_prod, Fintype.card_unit, one_mul, Fintype.card_sigma]; rfl
  have hcard0 : Fintype.card (Idx0 V) = ∑ v : V, cOut hacyc v * rIn hacyc v := by
    let e : Idx0 V ≃ Σ v : V, (Σ w : V, Quiver.Path v w) × (Σ u : V, Quiver.Path u v) :=
      { toFun := fun ⟨u, v, w, q, p⟩ => ⟨v, ⟨w, p⟩, ⟨u, q⟩⟩
        invFun := fun ⟨v, ⟨w, p⟩, ⟨u, q⟩⟩ => ⟨u, v, w, q, p⟩
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_sigma]; rfl
  have hcard1 : Fintype.card (Idx1 V) = ∑ α : QArrow V, cOut hacyc α.1 * rIn hacyc α.2.1 := by
    let e : Idx1 V ≃ Σ α : QArrow V, (Σ w : V, Quiver.Path α.1 w) × (Σ u : V, Quiver.Path u α.2.1) :=
      { toFun := fun ⟨u, α, w, q, p⟩ => ⟨α, ⟨w, p⟩, ⟨u, q⟩⟩
        invFun := fun ⟨α, ⟨w, p⟩, ⟨u, q⟩⟩ => ⟨u, α, w, q, p⟩
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_sigma]; rfl
  rw [hcard1, hcard0, hcardQ]
  -- Partition each sum over `c : WeaklyConnectedComponent V`.
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (QArrow V)))
        (t := (Finset.univ : Finset (Quiver.WeaklyConnectedComponent V)))
        (g := fun α : QArrow V => Quiver.WeaklyConnectedComponent.mk α.1)
        (fun _ _ => Finset.mem_univ _),
      ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
        (t := (Finset.univ : Finset (Quiver.WeaklyConnectedComponent V)))
        (g := Quiver.WeaklyConnectedComponent.mk)
        (fun _ _ => Finset.mem_univ _),
      ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
        (t := (Finset.univ : Finset (Quiver.WeaklyConnectedComponent V)))
        (g := Quiver.WeaklyConnectedComponent.mk)
        (fun _ _ => Finset.mem_univ _),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases hD : D c with
  | sink v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr =>
    have hverts : Finset.univ.filter (fun v : V => Quiver.WeaklyConnectedComponent.mk v = c) =
        {v0, v1, v2} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨hvert v, fun h => by rcases h with rfl | rfl | rfl <;> assumption⟩
    have harrows : Finset.univ.filter (fun α : QArrow V => Quiver.WeaklyConnectedComponent.mk α.1 = c) =
        {⟨v0, v1, a0⟩, ⟨v2, v1, a2⟩} := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨harr α, fun h => by rcases h with rfl | rfl; exact hv0; exact hv2⟩
    have ha_ne : (⟨v0, v1, a0⟩ : QArrow V) ≠ ⟨v2, v1, a2⟩ := fun h => h02 (congrArg Sigma.fst h)
    have hB_v1 : ∀ y : V, arrowCount v1 y = 0 := fun y =>
      Fintype.card_eq_zero_iff.mpr ⟨fun e => by
        rcases harr ⟨v1, y, e⟩ hv1 with h | h
        · exact h01 (congrArg Sigma.fst h).symm
        · exact h12 (congrArg Sigma.fst h)⟩
    have hB_v0 : ∀ y : V, arrowCount v0 y = if y = v1 then 1 else 0 := fun y => by
      by_cases hy : y = v1
      · subst y; rw [if_pos rfl]
        refine Fintype.card_eq_one_iff.mpr ⟨a0, fun e => ?_⟩
        rcases harr ⟨v0, v1, e⟩ hv0 with h | h
        · have h1 := Sigma.mk.inj_iff.mp h
          have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
          exact eq_of_heq h2.2
        · exact (h02 (congrArg Sigma.fst h)).elim
      · rw [if_neg hy]
        exact Fintype.card_eq_zero_iff.mpr ⟨fun e => by
          rcases harr ⟨v0, y, e⟩ hv0 with h | h <;> exact hy (congrArg (fun z => z.2.1) h)⟩
    have hB_v2 : ∀ y : V, arrowCount v2 y = if y = v1 then 1 else 0 := fun y => by
      by_cases hy : y = v1
      · subst y; rw [if_pos rfl]
        refine Fintype.card_eq_one_iff.mpr ⟨a2, fun e => ?_⟩
        rcases harr ⟨v2, v1, e⟩ hv2 with h | h
        · exact (h02 (congrArg Sigma.fst h).symm).elim
        · have h1 := Sigma.mk.inj_iff.mp h
          have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
          exact eq_of_heq h2.2
      · rw [if_neg hy]
        exact Fintype.card_eq_zero_iff.mpr ⟨fun e => by
          rcases harr ⟨v2, y, e⟩ hv2 with h | h <;> exact hy (congrArg (fun z => z.2.1) h)⟩
    have hBin_v0 : ∀ x : V, arrowCount x v0 = 0 := fun x =>
      Fintype.card_eq_zero_iff.mpr ⟨fun e => by
        have hx : Quiver.WeaklyConnectedComponent.mk x = c := (mk_eq_of_path e.toPath).trans hv0
        rcases harr ⟨x, v0, e⟩ hx with h | h <;> exact h01 (congrArg (fun z => z.2.1) h)⟩
    have hBin_v2 : ∀ x : V, arrowCount x v2 = 0 := fun x =>
      Fintype.card_eq_zero_iff.mpr ⟨fun e => by
        have hx : Quiver.WeaklyConnectedComponent.mk x = c := (mk_eq_of_path e.toPath).trans hv2
        rcases harr ⟨x, v2, e⟩ hx with h | h <;> exact h12 (congrArg (fun z => z.2.1) h).symm⟩
    have hBin_v1 : ∀ x : V, arrowCount x v1 = if x = v0 ∨ x = v2 then 1 else 0 := fun x => by
      by_cases hx : x = v0 ∨ x = v2
      · rw [if_pos hx]
        rcases hx with rfl | rfl
        · simpa using hB_v0 v1
        · simpa using hB_v2 v1
      · rw [if_neg hx]
        exact Fintype.card_eq_zero_iff.mpr ⟨fun e => by
          have hxc : Quiver.WeaklyConnectedComponent.mk x = c := (mk_eq_of_path e.toPath).trans hv1
          rcases harr ⟨x, v1, e⟩ hxc with h | h
          · exact hx (Or.inl (congrArg Sigma.fst h))
          · exact hx (Or.inr (congrArg Sigma.fst h))⟩
    have hc1 : cOut hacyc v1 = 1 := by rw [cOut_rec]; simp [hB_v1]
    have hc0 : cOut hacyc v0 = 2 := by rw [cOut_rec]; simp [hB_v0, hc1]
    have hc2 : cOut hacyc v2 = 2 := by rw [cOut_rec]; simp [hB_v2, hc1]
    have hr0 : rIn hacyc v0 = 1 := by rw [rIn_rec]; simp [hBin_v0]
    have hr2 : rIn hacyc v2 = 1 := by rw [rIn_rec]; simp [hBin_v2]
    have hr1 : rIn hacyc v1 = 3 := by
      rw [rIn_rec]
      simp_rw [hBin_v1]
      have hsum : (∑ x : V, (if x = v0 ∨ x = v2 then 1 else 0) * rIn hacyc x) =
          rIn hacyc v0 + rIn hacyc v2 := by
        simp only [ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun x : V => x = v0 ∨ x = v2) = {v0, v2} := by
          ext x; simp
        rw [hf, Finset.sum_pair h02]
      rw [hsum, hr0, hr2]
    rw [hverts, harrows, Finset.sum_pair ha_ne,
      Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12,
      Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
    simp [hc0, hc1, hc2, hr0, hr1, hr2]
  | source v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr =>
    have hverts : Finset.univ.filter (fun v : V => Quiver.WeaklyConnectedComponent.mk v = c) =
        {v0, v1, v2} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨hvert v, fun h => by rcases h with rfl | rfl | rfl <;> assumption⟩
    have harrows : Finset.univ.filter (fun α : QArrow V => Quiver.WeaklyConnectedComponent.mk α.1 = c) =
        {⟨v1, v0, a0⟩, ⟨v1, v2, a2⟩} := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨harr α, fun h => by rcases h with rfl | rfl <;> exact hv1⟩
    have ha_ne : (⟨v1, v0, a0⟩ : QArrow V) ≠ ⟨v1, v2, a2⟩ := fun h => h02 (congrArg (fun z => z.2.1) h)
    have hB_v0 : ∀ y : V, arrowCount v0 y = 0 := fun y =>
      Fintype.card_eq_zero_iff.mpr ⟨fun e => by
        rcases harr ⟨v0, y, e⟩ hv0 with h | h <;> exact h01 (congrArg Sigma.fst h)⟩
    have hB_v2 : ∀ y : V, arrowCount v2 y = 0 := fun y =>
      Fintype.card_eq_zero_iff.mpr ⟨fun e => by
        rcases harr ⟨v2, y, e⟩ hv2 with h | h <;> exact h12 (congrArg Sigma.fst h).symm⟩
    have hB_v1 : ∀ y : V, arrowCount v1 y = if y = v0 ∨ y = v2 then 1 else 0 := fun y => by
      by_cases hy : y = v0 ∨ y = v2
      · rw [if_pos hy]
        rcases hy with hy0 | hy2
        · subst y
          refine Fintype.card_eq_one_iff.mpr ⟨a0, fun e => ?_⟩
          rcases harr ⟨v1, v0, e⟩ hv1 with h | h
          · have h1 := Sigma.mk.inj_iff.mp h
            have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
            exact eq_of_heq h2.2
          · exact (h02 (congrArg (fun z => z.2.1) h)).elim
        · subst y
          refine Fintype.card_eq_one_iff.mpr ⟨a2, fun e => ?_⟩
          rcases harr ⟨v1, v2, e⟩ hv1 with h | h
          · exact (h02 (congrArg (fun z => z.2.1) h).symm).elim
          · have h1 := Sigma.mk.inj_iff.mp h
            have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
            exact eq_of_heq h2.2
      · rw [if_neg hy]
        exact Fintype.card_eq_zero_iff.mpr ⟨fun e => by
          rcases harr ⟨v1, y, e⟩ hv1 with h | h
          · exact hy (Or.inl (congrArg (fun z => z.2.1) h))
          · exact hy (Or.inr (congrArg (fun z => z.2.1) h))⟩
    have hBin_v1 : ∀ x : V, arrowCount x v1 = 0 := fun x =>
      Fintype.card_eq_zero_iff.mpr ⟨fun e => by
        have hxc : Quiver.WeaklyConnectedComponent.mk x = c := (mk_eq_of_path e.toPath).trans hv1
        rcases harr ⟨x, v1, e⟩ hxc with h | h
        · exact h01 (congrArg (fun z => z.2.1) h).symm
        · exact h12 (congrArg (fun z => z.2.1) h)⟩
    have hBin_v0 : ∀ x : V, arrowCount x v0 = if x = v1 then 1 else 0 := fun x => by
      by_cases hx : x = v1
      · subst hx; simpa using hB_v1 v0
      · rw [if_neg hx]
        exact Fintype.card_eq_zero_iff.mpr ⟨fun e => by
          have hxc : Quiver.WeaklyConnectedComponent.mk x = c := (mk_eq_of_path e.toPath).trans hv0
          rcases harr ⟨x, v0, e⟩ hxc with h | h <;> exact hx (congrArg Sigma.fst h)⟩
    have hBin_v2 : ∀ x : V, arrowCount x v2 = if x = v1 then 1 else 0 := fun x => by
      by_cases hx : x = v1
      · subst hx; simpa using hB_v1 v2
      · rw [if_neg hx]
        exact Fintype.card_eq_zero_iff.mpr ⟨fun e => by
          have hxc : Quiver.WeaklyConnectedComponent.mk x = c := (mk_eq_of_path e.toPath).trans hv2
          rcases harr ⟨x, v2, e⟩ hxc with h | h <;> exact hx (congrArg Sigma.fst h)⟩
    have hc0 : cOut hacyc v0 = 1 := by rw [cOut_rec]; simp [hB_v0]
    have hc2 : cOut hacyc v2 = 1 := by rw [cOut_rec]; simp [hB_v2]
    have hc1 : cOut hacyc v1 = 3 := by
      rw [cOut_rec]
      simp_rw [hB_v1]
      have hsum : (∑ y : V, (if y = v0 ∨ y = v2 then 1 else 0) * cOut hacyc y) =
          cOut hacyc v0 + cOut hacyc v2 := by
        simp only [ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun y : V => y = v0 ∨ y = v2) = {v0, v2} := by
          ext y; simp
        rw [hf, Finset.sum_pair h02]
      rw [hsum, hc0, hc2]
    have hr1 : rIn hacyc v1 = 1 := by rw [rIn_rec]; simp [hBin_v1]
    have hr0 : rIn hacyc v0 = 2 := by rw [rIn_rec]; simp [hBin_v0, hr1]
    have hr2 : rIn hacyc v2 = 2 := by rw [rIn_rec]; simp [hBin_v2, hr1]
    rw [hverts, harrows, Finset.sum_pair ha_ne,
      Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12,
      Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
    simp [hc0, hc1, hc2, hr0, hr1, hr2]

/-! ### Explicit Basis Functional `phiCoord` and Algebra Automorphism `sigmaPath` -/

private noncomputable def phiCoord (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    (p : QPath V) : (Idx1 V → k) →ₗ[k] k :=
  open Classical in
  match D (Quiver.WeaklyConnectedComponent.mk p.1) with
  | .sink v0 v1 v2 _ _ _ _ _ _ a0 a2 _ _ =>
    if p = ⟨v0, v0, .nil⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v2, v1, a2⟩, v2, a0.toPath, .nil⟩
    else if p = ⟨v1, v1, .nil⟩ then
      -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v0, v1, a0⟩, v1, .nil, a0.toPath⟩ +
       LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v2, v1, a2⟩, v1, .nil, a2.toPath⟩
    else if p = ⟨v2, v2, .nil⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v0, v1, a0⟩, v0, a2.toPath, .nil⟩
    else if p = ⟨v0, v1, a0.toPath⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v2, v1, a2⟩, v2, .nil, .nil⟩
    else if p = ⟨v2, v1, a2.toPath⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v0, v1, a0⟩, v0, .nil, .nil⟩
    else 0
  | .source v0 v1 v2 _ _ _ _ _ _ a0 a2 _ _ =>
    if p = ⟨v0, v0, .nil⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v1, v0, a0⟩, v2, .nil, a2.toPath⟩
    else if p = ⟨v1, v1, .nil⟩ then
      -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v1, v0, a0⟩, v1, a0.toPath, .nil⟩ +
       LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v1, v2, a2⟩, v1, a2.toPath, .nil⟩
    else if p = ⟨v2, v2, .nil⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v1, v2, a2⟩, v0, .nil, a0.toPath⟩
    else if p = ⟨v1, v0, a0.toPath⟩ then -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v1, v0, a0⟩, v1, .nil, .nil⟩
    else if p = ⟨v1, v2, a2.toPath⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v1, v2, a2⟩, v1, .nil, .nil⟩
    else 0

private noncomputable def sigmaPath (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    (p : QPath V) : PathAlgebra k V :=
  open Classical in
  match D (Quiver.WeaklyConnectedComponent.mk p.1) with
  | .sink v0 v1 v2 _ _ _ _ _ _ a0 a2 _ _ =>
    if p = ⟨v0, v0, .nil⟩ then vertIdem v2
    else if p = ⟨v1, v1, .nil⟩ then vertIdem v1
    else if p = ⟨v2, v2, .nil⟩ then vertIdem v0
    else if p = ⟨v0, v1, a0.toPath⟩ then -arrowElem a2
    else if p = ⟨v2, v1, a2.toPath⟩ then arrowElem a0
    else 0
  | .source v0 v1 v2 _ _ _ _ _ _ a0 a2 _ _ =>
    if p = ⟨v0, v0, .nil⟩ then vertIdem v2
    else if p = ⟨v1, v1, .nil⟩ then vertIdem v1
    else if p = ⟨v2, v2, .nil⟩ then vertIdem v0
    else if p = ⟨v1, v0, a0.toPath⟩ then arrowElem a2
    else if p = ⟨v1, v2, a2.toPath⟩ then -arrowElem a0
    else 0

private noncomputable def sigmaInvPath (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    (p : QPath V) : PathAlgebra k V :=
  open Classical in
  match D (Quiver.WeaklyConnectedComponent.mk p.1) with
  | .sink v0 v1 v2 _ _ _ _ _ _ a0 a2 _ _ =>
    if p = ⟨v0, v0, .nil⟩ then vertIdem v2
    else if p = ⟨v1, v1, .nil⟩ then vertIdem v1
    else if p = ⟨v2, v2, .nil⟩ then vertIdem v0
    else if p = ⟨v0, v1, a0.toPath⟩ then arrowElem a2
    else if p = ⟨v2, v1, a2.toPath⟩ then -arrowElem a0
    else 0
  | .source v0 v1 v2 _ _ _ _ _ _ a0 a2 _ _ =>
    if p = ⟨v0, v0, .nil⟩ then vertIdem v2
    else if p = ⟨v1, v1, .nil⟩ then vertIdem v1
    else if p = ⟨v2, v2, .nil⟩ then vertIdem v0
    else if p = ⟨v1, v0, a0.toPath⟩ then -arrowElem a2
    else if p = ⟨v1, v2, a2.toPath⟩ then arrowElem a0
    else 0

private lemma phiCoord_of_sink (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {c : Quiver.WeaklyConnectedComponent V} {v0 v1 v2 : V} {hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr}
    (hD : D c = .sink v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr)
    (p : QPath V) (hp : Quiver.WeaklyConnectedComponent.mk p.1 = c) :
    phiCoord (k := k) D p = open Classical in
      if p = ⟨v0, v0, .nil⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v2, v1, a2⟩, v2, a0.toPath, .nil⟩
      else if p = ⟨v1, v1, .nil⟩ then
        -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v0, v1, a0⟩, v1, .nil, a0.toPath⟩ +
         LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v2, v1, a2⟩, v1, .nil, a2.toPath⟩
      else if p = ⟨v2, v2, .nil⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v0, v1, a0⟩, v0, a2.toPath, .nil⟩
      else if p = ⟨v0, v1, a0.toPath⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v2, v1, a2⟩, v2, .nil, .nil⟩
      else if p = ⟨v2, v1, a2.toPath⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v0, v1, a0⟩, v0, .nil, .nil⟩
      else 0 := by
  unfold phiCoord; cases hp; rw [hD]

private lemma phiCoord_of_source (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {c : Quiver.WeaklyConnectedComponent V} {v0 v1 v2 : V} {hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr}
    (hD : D c = .source v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr)
    (p : QPath V) (hp : Quiver.WeaklyConnectedComponent.mk p.1 = c) :
    phiCoord (k := k) D p = open Classical in
      if p = ⟨v0, v0, .nil⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v1, v0, a0⟩, v2, .nil, a2.toPath⟩
      else if p = ⟨v1, v1, .nil⟩ then
        -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v1, v0, a0⟩, v1, a0.toPath, .nil⟩ +
         LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v1, v2, a2⟩, v1, a2.toPath, .nil⟩
      else if p = ⟨v2, v2, .nil⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v1, v2, a2⟩, v0, .nil, a0.toPath⟩
      else if p = ⟨v1, v0, a0.toPath⟩ then -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v1, v0, a0⟩, v1, .nil, .nil⟩
      else if p = ⟨v1, v2, a2.toPath⟩ then LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v1, v2, a2⟩, v1, .nil, .nil⟩
      else 0 := by
  unfold phiCoord; cases hp; rw [hD]

private lemma sigmaPath_of_sink (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {c : Quiver.WeaklyConnectedComponent V} {v0 v1 v2 : V} {hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr}
    (hD : D c = .sink v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr)
    (p : QPath V) (hp : Quiver.WeaklyConnectedComponent.mk p.1 = c) :
    sigmaPath (k := k) D p = open Classical in
      if p = ⟨v0, v0, .nil⟩ then vertIdem v2
      else if p = ⟨v1, v1, .nil⟩ then vertIdem v1
      else if p = ⟨v2, v2, .nil⟩ then vertIdem v0
      else if p = ⟨v0, v1, a0.toPath⟩ then -arrowElem a2
      else if p = ⟨v2, v1, a2.toPath⟩ then arrowElem a0
      else 0 := by
  unfold sigmaPath; cases hp; rw [hD]

private lemma sigmaPath_of_source (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {c : Quiver.WeaklyConnectedComponent V} {v0 v1 v2 : V} {hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr}
    (hD : D c = .source v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr)
    (p : QPath V) (hp : Quiver.WeaklyConnectedComponent.mk p.1 = c) :
    sigmaPath (k := k) D p = open Classical in
      if p = ⟨v0, v0, .nil⟩ then vertIdem v2
      else if p = ⟨v1, v1, .nil⟩ then vertIdem v1
      else if p = ⟨v2, v2, .nil⟩ then vertIdem v0
      else if p = ⟨v1, v0, a0.toPath⟩ then arrowElem a2
      else if p = ⟨v1, v2, a2.toPath⟩ then -arrowElem a0
      else 0 := by
  unfold sigmaPath; cases hp; rw [hD]

private lemma sigmaInvPath_of_sink (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {c : Quiver.WeaklyConnectedComponent V} {v0 v1 v2 : V} {hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr}
    (hD : D c = .sink v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr)
    (p : QPath V) (hp : Quiver.WeaklyConnectedComponent.mk p.1 = c) :
    sigmaInvPath (k := k) D p = open Classical in
      if p = ⟨v0, v0, .nil⟩ then vertIdem v2
      else if p = ⟨v1, v1, .nil⟩ then vertIdem v1
      else if p = ⟨v2, v2, .nil⟩ then vertIdem v0
      else if p = ⟨v0, v1, a0.toPath⟩ then arrowElem a2
      else if p = ⟨v2, v1, a2.toPath⟩ then -arrowElem a0
      else 0 := by
  unfold sigmaInvPath; cases hp; rw [hD]

private lemma sigmaInvPath_of_source (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {c : Quiver.WeaklyConnectedComponent V} {v0 v1 v2 : V} {hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr}
    (hD : D c = .source v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr)
    (p : QPath V) (hp : Quiver.WeaklyConnectedComponent.mk p.1 = c) :
    sigmaInvPath (k := k) D p = open Classical in
      if p = ⟨v0, v0, .nil⟩ then vertIdem v2
      else if p = ⟨v1, v1, .nil⟩ then vertIdem v1
      else if p = ⟨v2, v2, .nil⟩ then vertIdem v0
      else if p = ⟨v1, v0, a0.toPath⟩ then -arrowElem a2
      else if p = ⟨v1, v2, a2.toPath⟩ then arrowElem a0
      else 0 := by
  unfold sigmaInvPath; cases hp; rw [hD]

private lemma phiCoord_vanish (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    (p : QPath V) :
    LinearMap.range (coordDualDelta (k := k) (V := V)) ≤ LinearMap.ker (phiCoord (k := k) D p) := by
  classical
  rintro _ ⟨c, rfl⟩
  rw [LinearMap.mem_ker]
  unfold phiCoord
  cases hD : D (Quiver.WeaklyConnectedComponent.mk p.1) with
  | sink v0 v1 v2 _ _ _ _ _ h02 a0 a2 _ _ =>
    dsimp only
    split_ifs
    · change coordDualDelta c ⟨v0, ⟨v2, v1, a2⟩, v2, a0.toPath, .nil⟩ = 0
      simp only [coordDualDelta, LinearMap.coe_mk, AddHom.coe_mk, splitFirstArrow_nil,
        splitLastArrow_toPath_ne a2 a0 h02.symm, sub_self]
    · change -coordDualDelta c ⟨v1, ⟨v0, v1, a0⟩, v1, .nil, a0.toPath⟩ +
        coordDualDelta c ⟨v1, ⟨v2, v1, a2⟩, v1, .nil, a2.toPath⟩ = 0
      simp only [coordDualDelta, LinearMap.coe_mk, AddHom.coe_mk, splitLastArrow,
        splitFirstArrow_toPath_self]
      ring
    · change coordDualDelta c ⟨v2, ⟨v0, v1, a0⟩, v0, a2.toPath, .nil⟩ = 0
      simp only [coordDualDelta, LinearMap.coe_mk, AddHom.coe_mk, splitFirstArrow_nil,
        splitLastArrow_toPath_ne a0 a2 h02, sub_self]
    · change coordDualDelta c ⟨v1, ⟨v2, v1, a2⟩, v2, .nil, .nil⟩ = 0
      simp only [coordDualDelta, LinearMap.coe_mk, AddHom.coe_mk, splitLastArrow,
        splitFirstArrow_nil, sub_self]
    · change coordDualDelta c ⟨v1, ⟨v0, v1, a0⟩, v0, .nil, .nil⟩ = 0
      simp only [coordDualDelta, LinearMap.coe_mk, AddHom.coe_mk, splitLastArrow,
        splitFirstArrow_nil, sub_self]
    · rfl
  | source v0 v1 v2 _ _ _ _ _ h02 a0 a2 _ _ =>
    dsimp only
    split_ifs
    · change coordDualDelta c ⟨v0, ⟨v1, v0, a0⟩, v2, .nil, a2.toPath⟩ = 0
      simp only [coordDualDelta, LinearMap.coe_mk, AddHom.coe_mk, splitLastArrow,
        splitFirstArrow_toPath_ne a0 a2 h02, sub_self]
    · change -coordDualDelta c ⟨v1, ⟨v1, v0, a0⟩, v1, a0.toPath, .nil⟩ +
        coordDualDelta c ⟨v1, ⟨v1, v2, a2⟩, v1, a2.toPath, .nil⟩ = 0
      simp only [coordDualDelta, LinearMap.coe_mk, AddHom.coe_mk, splitFirstArrow_nil,
        splitLastArrow_toPath_self]
      ring
    · change coordDualDelta c ⟨v2, ⟨v1, v2, a2⟩, v0, .nil, a0.toPath⟩ = 0
      simp only [coordDualDelta, LinearMap.coe_mk, AddHom.coe_mk, splitLastArrow,
        splitFirstArrow_toPath_ne a2 a0 h02.symm, sub_self]
    · change -coordDualDelta c ⟨v0, ⟨v1, v0, a0⟩, v1, .nil, .nil⟩ = 0
      simp only [coordDualDelta, LinearMap.coe_mk, AddHom.coe_mk, splitLastArrow,
        splitFirstArrow_nil, sub_self, neg_zero]
    · change coordDualDelta c ⟨v2, ⟨v1, v2, a2⟩, v1, .nil, .nil⟩ = 0
      simp only [coordDualDelta, LinearMap.coe_mk, AddHom.coe_mk, splitLastArrow,
        splitFirstArrow_nil, sub_self]
    · rfl

/-- Helper: every index in the support of `phiCoord D q` has a specific `(u, w)` pair uniquely
determining `q`! -/
private lemma phiCoord_single_eq_zero_of_ne [DecidableEq (Idx1 V)]
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {p q : QPath V} (idx : Idx1 V)
    (hidx_comp : Quiver.WeaklyConnectedComponent.mk idx.1 = Quiver.WeaklyConnectedComponent.mk p.1)
    (hidx_uw : ∀ (hcomp_eq : Quiver.WeaklyConnectedComponent.mk q.1 = Quiver.WeaklyConnectedComponent.mk p.1),
      q ≠ p → phiCoord (k := k) D q (Pi.single idx (1 : k)) = 0) :
    q ≠ p → phiCoord (k := k) D q (Pi.single idx (1 : k)) = 0 := by
  classical
  intro hne
  by_cases hc : Quiver.WeaklyConnectedComponent.mk q.1 = Quiver.WeaklyConnectedComponent.mk p.1
  · exact hidx_uw hc hne
  · unfold phiCoord
    cases hD : D (Quiver.WeaklyConnectedComponent.mk q.1) with
    | sink v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
      have hne0 : idx.1 ≠ v0 := fun h => hc (hv0.symm.trans (h ▸ hidx_comp))
      have hne1 : idx.1 ≠ v1 := fun h => hc (hv1.symm.trans (h ▸ hidx_comp))
      have hne2 : idx.1 ≠ v2 := fun h => hc (hv2.symm.trans (h ▸ hidx_comp))
      have h1 : ∀ {z : Idx1 V}, z.1 = v0 → Pi.single (M := fun _ : Idx1 V => k) idx (1 : k) z = 0 := fun hz =>
        Pi.single_eq_of_ne (M := fun _ : Idx1 V => k) (fun h => hne0 (hz ▸ congrArg Sigma.fst h.symm)) (1 : k)
      have h2 : ∀ {z : Idx1 V}, z.1 = v1 → Pi.single (M := fun _ : Idx1 V => k) idx (1 : k) z = 0 := fun hz =>
        Pi.single_eq_of_ne (M := fun _ : Idx1 V => k) (fun h => hne1 (hz ▸ congrArg Sigma.fst h.symm)) (1 : k)
      have h3 : ∀ {z : Idx1 V}, z.1 = v2 → Pi.single (M := fun _ : Idx1 V => k) idx (1 : k) z = 0 := fun hz =>
        Pi.single_eq_of_ne (M := fun _ : Idx1 V => k) (fun h => hne2 (hz ▸ congrArg Sigma.fst h.symm)) (1 : k)
      dsimp only
      split_ifs
      · exact h1 rfl
      · change -(Pi.single (M := fun _ : Idx1 V => k) idx (1 : k) _) +
          Pi.single (M := fun _ : Idx1 V => k) idx (1 : k) _ = 0
        rw [h2 rfl, h2 rfl, neg_zero, add_zero]
      · exact h3 rfl
      · exact h2 rfl
      · exact h2 rfl
      · rfl
    | source v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
      have hne0 : idx.1 ≠ v0 := fun h => hc (hv0.symm.trans (h ▸ hidx_comp))
      have hne1 : idx.1 ≠ v1 := fun h => hc (hv1.symm.trans (h ▸ hidx_comp))
      have hne2 : idx.1 ≠ v2 := fun h => hc (hv2.symm.trans (h ▸ hidx_comp))
      have h1 : ∀ {z : Idx1 V}, z.1 = v0 → Pi.single (M := fun _ : Idx1 V => k) idx (1 : k) z = 0 := fun hz =>
        Pi.single_eq_of_ne (M := fun _ : Idx1 V => k) (fun h => hne0 (hz ▸ congrArg Sigma.fst h.symm)) (1 : k)
      have h2 : ∀ {z : Idx1 V}, z.1 = v1 → Pi.single (M := fun _ : Idx1 V => k) idx (1 : k) z = 0 := fun hz =>
        Pi.single_eq_of_ne (M := fun _ : Idx1 V => k) (fun h => hne1 (hz ▸ congrArg Sigma.fst h.symm)) (1 : k)
      have h3 : ∀ {z : Idx1 V}, z.1 = v2 → Pi.single (M := fun _ : Idx1 V => k) idx (1 : k) z = 0 := fun hz =>
        Pi.single_eq_of_ne (M := fun _ : Idx1 V => k) (fun h => hne2 (hz ▸ congrArg Sigma.fst h.symm)) (1 : k)
      dsimp only
      split_ifs
      · exact h1 rfl
      · change -(Pi.single (M := fun _ : Idx1 V => k) idx (1 : k) _) +
          Pi.single (M := fun _ : Idx1 V => k) idx (1 : k) _ = 0
        rw [h2 rfl, h2 rfl, neg_zero, add_zero]
      · exact h3 rfl
      · change -(Pi.single (M := fun _ : Idx1 V => k) idx (1 : k) _) = 0
        rw [h1 rfl, neg_zero]
      · exact h3 rfl
      · rfl

private lemma phiCoord_witness [DecidableEq (Idx1 V)]
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    (p : QPath V) :
    ∃ (idx : Idx1 V), phiCoord (k := k) D p (Pi.single idx (1 : k)) ≠ 0 ∧
      ∀ q : QPath V, q ≠ p → phiCoord (k := k) D q (Pi.single idx (1 : k)) = 0 := by
  classical
  have hsingle_ne : ∀ {x y : Idx1 V}, (x.1 ≠ y.1 ∨ x.2.2.1 ≠ y.2.2.1) →
      Pi.single (M := fun _ : Idx1 V => k) x (1 : k) y = 0 := fun h =>
    Pi.single_eq_of_ne (M := fun _ : Idx1 V => k)
      (fun heq => by subst heq; rcases h with h | h <;> exact h rfl) (1 : k)
  cases hD : D (Quiver.WeaklyConnectedComponent.mk p.1) with
  | sink v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr =>
    have hp0 : phiCoord (k := k) D ⟨v0, v0, .nil⟩ =
        LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v2, v1, a2⟩, v2, a0.toPath, .nil⟩ := by
      rw [phiCoord_of_sink D hD _ hv0]; simp
    have hp1 : phiCoord (k := k) D ⟨v1, v1, .nil⟩ =
        -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v0, v1, a0⟩, v1, .nil, a0.toPath⟩ +
         LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v2, v1, a2⟩, v1, .nil, a2.toPath⟩ := by
      rw [phiCoord_of_sink D hD _ hv1]; simp [qpath_ne_of_src h01.symm]
    have hp2 : phiCoord (k := k) D ⟨v2, v2, .nil⟩ =
        LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v0, v1, a0⟩, v0, a2.toPath, .nil⟩ := by
      rw [phiCoord_of_sink D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm]
    have hpa0 : phiCoord (k := k) D ⟨v0, v1, a0.toPath⟩ =
        LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v2, v1, a2⟩, v2, .nil, .nil⟩ := by
      rw [phiCoord_of_sink D hD _ hv0]; simp [qpath_ne_of_tgt h01.symm, qpath_ne_of_src h01, qpath_ne_of_src h02]
    have hpa2 : phiCoord (k := k) D ⟨v2, v1, a2.toPath⟩ =
        LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v0, v1, a0⟩, v0, .nil, .nil⟩ := by
      rw [phiCoord_of_sink D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, qpath_ne_of_tgt h12]
    rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr p rfl with
      rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨v0, ⟨v2, v1, a2⟩, v2, a0.toPath, .nil⟩, ?_, fun q hq => ?_⟩
      · rw [hp0]; simp [Pi.single_eq_same]
      · refine phiCoord_single_eq_zero_of_ne D _ hv0 (fun hc hne => ?_) hq
        rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr q hc with
          rfl | rfl | rfl | rfl | rfl
        · exact (hne rfl).elim
        · rw [hp1]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) +
            Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _ = 0
          rw [hsingle_ne (Or.inl h01), hsingle_ne (Or.inl h01), neg_zero, add_zero]
        · rw [hp2]; exact hsingle_ne (Or.inl h02)
        · rw [hpa0]; exact hsingle_ne (Or.inl h01)
        · rw [hpa2]; exact hsingle_ne (Or.inl h01)
    · refine ⟨⟨v1, ⟨v2, v1, a2⟩, v1, .nil, a2.toPath⟩, ?_, fun q hq => ?_⟩
      · rw [hp1]
        have hidx_ne : (⟨v1, ⟨v0, v1, a0⟩, v1, .nil, a0.toPath⟩ : Idx1 V) ≠
            ⟨v1, ⟨v2, v1, a2⟩, v1, .nil, a2.toPath⟩ := fun h => by
          have h1 := Sigma.mk.inj_iff.mp h
          have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
          exact h02 (congrArg Sigma.fst h2.1)
        simp [Pi.single_apply, hidx_ne]
      · refine phiCoord_single_eq_zero_of_ne D _ hv1 (fun hc hne => ?_) hq
        rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr q hc with
          rfl | rfl | rfl | rfl | rfl
        · rw [hp0]; exact hsingle_ne (Or.inl h01.symm)
        · exact (hne rfl).elim
        · rw [hp2]; exact hsingle_ne (Or.inl h12)
        · rw [hpa0]; exact hsingle_ne (Or.inr h12)
        · rw [hpa2]; exact hsingle_ne (Or.inr h01.symm)
    · refine ⟨⟨v2, ⟨v0, v1, a0⟩, v0, a2.toPath, .nil⟩, ?_, fun q hq => ?_⟩
      · rw [hp2]; simp [Pi.single_eq_same]
      · refine phiCoord_single_eq_zero_of_ne D _ hv2 (fun hc hne => ?_) hq
        rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr q hc with
          rfl | rfl | rfl | rfl | rfl
        · rw [hp0]; exact hsingle_ne (Or.inl h02.symm)
        · rw [hp1]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) +
            Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _ = 0
          rw [hsingle_ne (Or.inl h12.symm), hsingle_ne (Or.inl h12.symm), neg_zero, add_zero]
        · exact (hne rfl).elim
        · rw [hpa0]; exact hsingle_ne (Or.inl h12.symm)
        · rw [hpa2]; exact hsingle_ne (Or.inl h12.symm)
    · refine ⟨⟨v1, ⟨v2, v1, a2⟩, v2, .nil, .nil⟩, ?_, fun q hq => ?_⟩
      · rw [hpa0]; simp [Pi.single_eq_same]
      · refine phiCoord_single_eq_zero_of_ne D _ (hv1.trans hv0.symm) (fun hc hne => ?_) hq
        rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr q hc with
          rfl | rfl | rfl | rfl | rfl
        · rw [hp0]; exact hsingle_ne (Or.inl h01.symm)
        · rw [hp1]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) +
            Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _ = 0
          rw [hsingle_ne (Or.inr h12.symm), hsingle_ne (Or.inr h12.symm), neg_zero, add_zero]
        · rw [hp2]; exact hsingle_ne (Or.inl h12)
        · exact (hne rfl).elim
        · rw [hpa2]; exact hsingle_ne (Or.inr h02.symm)
    · refine ⟨⟨v1, ⟨v0, v1, a0⟩, v0, .nil, .nil⟩, ?_, fun q hq => ?_⟩
      · rw [hpa2]; simp [Pi.single_eq_same]
      · refine phiCoord_single_eq_zero_of_ne D _ (hv1.trans hv2.symm) (fun hc hne => ?_) hq
        rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr q hc with
          rfl | rfl | rfl | rfl | rfl
        · rw [hp0]; exact hsingle_ne (Or.inl h01.symm)
        · rw [hp1]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) +
            Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _ = 0
          rw [hsingle_ne (Or.inr h01), hsingle_ne (Or.inr h01), neg_zero, add_zero]
        · rw [hp2]; exact hsingle_ne (Or.inl h12)
        · rw [hpa0]; exact hsingle_ne (Or.inr h02)
        · exact (hne rfl).elim
  | source v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr =>
    have hp0 : phiCoord (k := k) D ⟨v0, v0, .nil⟩ =
        LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v1, v0, a0⟩, v2, .nil, a2.toPath⟩ := by
      rw [phiCoord_of_source D hD _ hv0]; simp
    have hp1 : phiCoord (k := k) D ⟨v1, v1, .nil⟩ =
        -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v1, v0, a0⟩, v1, a0.toPath, .nil⟩ +
         LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v1, v2, a2⟩, v1, a2.toPath, .nil⟩ := by
      rw [phiCoord_of_source D hD _ hv1]; simp [qpath_ne_of_src h01.symm]
    have hp2 : phiCoord (k := k) D ⟨v2, v2, .nil⟩ =
        LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v1, v2, a2⟩, v0, .nil, a0.toPath⟩ := by
      rw [phiCoord_of_source D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm]
    have hpa0 : phiCoord (k := k) D ⟨v1, v0, a0.toPath⟩ =
        -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v1, v0, a0⟩, v1, .nil, .nil⟩ := by
      rw [phiCoord_of_source D hD _ hv1]; simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h01, qpath_ne_of_src h12]
    have hpa2 : phiCoord (k := k) D ⟨v1, v2, a2.toPath⟩ =
        LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v1, v2, a2⟩, v1, .nil, .nil⟩ := by
      rw [phiCoord_of_source D hD _ hv1]
      simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h12.symm, qpath_ne_of_src h12, qpath_ne_of_tgt h02.symm]
    rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr p rfl with
      rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨v0, ⟨v1, v0, a0⟩, v2, .nil, a2.toPath⟩, ?_, fun q hq => ?_⟩
      · rw [hp0]; simp [Pi.single_eq_same]
      · refine phiCoord_single_eq_zero_of_ne D _ hv0 (fun hc hne => ?_) hq
        rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr q hc with
          rfl | rfl | rfl | rfl | rfl
        · exact (hne rfl).elim
        · rw [hp1]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) +
            Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _ = 0
          rw [hsingle_ne (Or.inl h01), hsingle_ne (Or.inl h01), neg_zero, add_zero]
        · rw [hp2]; exact hsingle_ne (Or.inl h02)
        · rw [hpa0]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) = 0
          rw [hsingle_ne (Or.inr h12.symm), neg_zero]
        · rw [hpa2]; exact hsingle_ne (Or.inl h02)
    · refine ⟨⟨v1, ⟨v1, v2, a2⟩, v1, a2.toPath, .nil⟩, ?_, fun q hq => ?_⟩
      · rw [hp1]
        have hidx_ne : (⟨v1, ⟨v1, v0, a0⟩, v1, a0.toPath, .nil⟩ : Idx1 V) ≠
            ⟨v1, ⟨v1, v2, a2⟩, v1, a2.toPath, .nil⟩ := fun h => by
          have h1 := Sigma.mk.inj_iff.mp h
          have h2 := Sigma.mk.inj_iff.mp (eq_of_heq h1.2)
          exact h02 (congrArg (fun z => z.2.1) h2.1)
        simp [Pi.single_apply, hidx_ne]
      · refine phiCoord_single_eq_zero_of_ne D _ hv1 (fun hc hne => ?_) hq
        rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr q hc with
          rfl | rfl | rfl | rfl | rfl
        · rw [hp0]; exact hsingle_ne (Or.inl h01.symm)
        · exact (hne rfl).elim
        · rw [hp2]; exact hsingle_ne (Or.inl h12)
        · rw [hpa0]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) = 0
          rw [hsingle_ne (Or.inl h01.symm), neg_zero]
        · rw [hpa2]; exact hsingle_ne (Or.inl h12)
    · refine ⟨⟨v2, ⟨v1, v2, a2⟩, v0, .nil, a0.toPath⟩, ?_, fun q hq => ?_⟩
      · rw [hp2]; simp [Pi.single_eq_same]
      · refine phiCoord_single_eq_zero_of_ne D _ hv2 (fun hc hne => ?_) hq
        rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr q hc with
          rfl | rfl | rfl | rfl | rfl
        · rw [hp0]; exact hsingle_ne (Or.inl h02.symm)
        · rw [hp1]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) +
            Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _ = 0
          rw [hsingle_ne (Or.inl h12.symm), hsingle_ne (Or.inl h12.symm), neg_zero, add_zero]
        · exact (hne rfl).elim
        · rw [hpa0]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) = 0
          rw [hsingle_ne (Or.inl h02.symm), neg_zero]
        · rw [hpa2]; exact hsingle_ne (Or.inr h01)
    · refine ⟨⟨v0, ⟨v1, v0, a0⟩, v1, .nil, .nil⟩, ?_, fun q hq => ?_⟩
      · rw [hpa0]; simp [Pi.single_eq_same]
      · refine phiCoord_single_eq_zero_of_ne D _ (hv0.trans hv1.symm) (fun hc hne => ?_) hq
        rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr q hc with
          rfl | rfl | rfl | rfl | rfl
        · rw [hp0]; exact hsingle_ne (Or.inr h12)
        · rw [hp1]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) +
            Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _ = 0
          rw [hsingle_ne (Or.inl h01), hsingle_ne (Or.inl h01), neg_zero, add_zero]
        · rw [hp2]; exact hsingle_ne (Or.inl h02)
        · exact (hne rfl).elim
        · rw [hpa2]; exact hsingle_ne (Or.inl h02)
    · refine ⟨⟨v2, ⟨v1, v2, a2⟩, v1, .nil, .nil⟩, ?_, fun q hq => ?_⟩
      · rw [hpa2]; simp [Pi.single_eq_same]
      · refine phiCoord_single_eq_zero_of_ne D _ (hv2.trans hv1.symm) (fun hc hne => ?_) hq
        rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr q hc with
          rfl | rfl | rfl | rfl | rfl
        · rw [hp0]; exact hsingle_ne (Or.inl h02.symm)
        · rw [hp1]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) +
            Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _ = 0
          rw [hsingle_ne (Or.inl h12.symm), hsingle_ne (Or.inl h12.symm), neg_zero, add_zero]
        · rw [hp2]; exact hsingle_ne (Or.inr h01.symm)
        · rw [hpa0]; change -(Pi.single (M := fun _ : Idx1 V => k) _ (1 : k) _) = 0
          rw [hsingle_ne (Or.inl h02.symm), neg_zero]
        · exact (hne rfl).elim

/-! ### Componentwise Action Helpers for `phiCoord` and `sigmaPath` -/

private lemma sigmaLin_ofPath (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {u v : V} (p : Quiver.Path u v) :
    (pathBasis (k := k) (V := V)).constr k (sigmaPath (k := k) D) (PathAlgebra.ofPath p 1) =
      sigmaPath (k := k) D ⟨u, v, p⟩ := by
  have h : PathAlgebra.ofPath (k := k) p 1 = pathBasis (k := k) ⟨u, v, p⟩ := by
    rw [pathBasis_apply]; rfl
  rw [h, Module.Basis.constr_basis]

private lemma sigmaInvLin_ofPath (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {u v : V} (p : Quiver.Path u v) :
    (pathBasis (k := k) (V := V)).constr k (sigmaInvPath (k := k) D) (PathAlgebra.ofPath p 1) =
      sigmaInvPath (k := k) D ⟨u, v, p⟩ := by
  have h : PathAlgebra.ofPath (k := k) p 1 = pathBasis (k := k) ⟨u, v, p⟩ := by
    rw [pathBasis_apply]; rfl
  rw [h, Module.Basis.constr_basis]

private noncomputable def sigmaEquiv
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c) :
    PathAlgebra k V ≃ₗ[k] PathAlgebra k V := by
  classical
  let sF := (pathBasis (k := k) (V := V)).constr k (sigmaPath (k := k) D)
  let sI := (pathBasis (k := k) (V := V)).constr k (sigmaInvPath (k := k) D)
  have hsF : ∀ {u v : V} (r : Quiver.Path u v), sF (PathAlgebra.ofPath r 1) = sigmaPath (k := k) D ⟨u, v, r⟩ :=
    fun r => sigmaLin_ofPath D r
  have hsI : ∀ {u v : V} (r : Quiver.Path u v), sI (PathAlgebra.ofPath r 1) = sigmaInvPath (k := k) D ⟨u, v, r⟩ :=
    fun r => sigmaInvLin_ofPath D r
  refine LinearEquiv.ofLinear sF sI ?_ ?_
  · apply (pathBasis (k := k) (V := V)).ext; intro p
    have hp : pathBasis (k := k) p = PathAlgebra.ofPath p.2.2 1 := by rw [pathBasis_apply]; rfl
    change sF (sI (pathBasis p)) = pathBasis p
    rw [hp, hsI]
    cases hD : D (Quiver.WeaklyConnectedComponent.mk p.1) with
    | sink v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr =>
      rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr p rfl with
        rfl | rfl | rfl | rfl | rfl
      · rw [sigmaInvPath_of_sink D hD _ rfl]; simp only [↓reduceIte, vertIdem, hsF]
        rw [sigmaPath_of_sink D hD _ (hv2.trans hv0.symm)]
        simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, vertIdem]
      · rw [sigmaInvPath_of_sink D hD _ rfl]; simp only [qpath_ne_of_src h01.symm, ↓reduceIte, vertIdem, hsF]
        rw [sigmaPath_of_sink D hD _ rfl]; simp [qpath_ne_of_src h01.symm, vertIdem]
      · rw [sigmaInvPath_of_sink D hD _ rfl]
        simp only [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, ↓reduceIte, vertIdem, hsF]
        rw [sigmaPath_of_sink D hD _ (hv0.trans hv2.symm)]; simp [vertIdem]
      · rw [sigmaInvPath_of_sink D hD _ rfl]
        simp only [qpath_ne_of_tgt h01.symm, qpath_ne_of_src h01, qpath_ne_of_src h02, ↓reduceIte,
          arrowElem, hsF]
        rw [sigmaPath_of_sink D hD _ (hv2.trans hv0.symm)]
        simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, qpath_ne_of_tgt h12, arrowElem]
      · rw [sigmaInvPath_of_sink D hD _ rfl]
        simp only [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, qpath_ne_of_tgt h12, ↓reduceIte,
          map_neg, arrowElem, hsF]
        rw [sigmaPath_of_sink D hD _ (hv0.trans hv2.symm)]
        simp [qpath_ne_of_tgt h01.symm, qpath_ne_of_src h01, qpath_ne_of_src h02, arrowElem]
    | source v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr =>
      rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr p rfl with
        rfl | rfl | rfl | rfl | rfl
      · rw [sigmaInvPath_of_source D hD _ rfl]; simp only [↓reduceIte, vertIdem, hsF]
        rw [sigmaPath_of_source D hD _ (hv2.trans hv0.symm)]
        simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, vertIdem]
      · rw [sigmaInvPath_of_source D hD _ rfl]; simp only [qpath_ne_of_src h01.symm, ↓reduceIte, vertIdem, hsF]
        rw [sigmaPath_of_source D hD _ rfl]; simp [qpath_ne_of_src h01.symm, vertIdem]
      · rw [sigmaInvPath_of_source D hD _ rfl]
        simp only [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, ↓reduceIte, vertIdem, hsF]
        rw [sigmaPath_of_source D hD _ (hv0.trans hv2.symm)]; simp [vertIdem]
      · rw [sigmaInvPath_of_source D hD _ rfl]
        simp only [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h01, qpath_ne_of_src h12, ↓reduceIte,
          map_neg, arrowElem, hsF]
        rw [sigmaPath_of_source D hD ⟨v1, v2, a2.toPath⟩ rfl]
        simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h12.symm, qpath_ne_of_src h12,
          qpath_ne_of_tgt h02.symm, arrowElem]
      · rw [sigmaInvPath_of_source D hD _ rfl]
        simp only [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h12.symm, qpath_ne_of_src h12,
          qpath_ne_of_tgt h02.symm, ↓reduceIte, arrowElem, hsF]
        rw [sigmaPath_of_source D hD ⟨v1, v0, a0.toPath⟩ rfl]
        simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h01, qpath_ne_of_src h12, arrowElem]
  · apply (pathBasis (k := k) (V := V)).ext; intro p
    have hp : pathBasis (k := k) p = PathAlgebra.ofPath p.2.2 1 := by rw [pathBasis_apply]; rfl
    change sI (sF (pathBasis p)) = pathBasis p
    rw [hp, hsF]
    cases hD : D (Quiver.WeaklyConnectedComponent.mk p.1) with
    | sink v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr =>
      rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr p rfl with
        rfl | rfl | rfl | rfl | rfl
      · rw [sigmaPath_of_sink D hD _ rfl]; simp only [↓reduceIte, vertIdem, hsI]
        rw [sigmaInvPath_of_sink D hD _ (hv2.trans hv0.symm)]
        simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, vertIdem]
      · rw [sigmaPath_of_sink D hD _ rfl]; simp only [qpath_ne_of_src h01.symm, ↓reduceIte, vertIdem, hsI]
        rw [sigmaInvPath_of_sink D hD _ rfl]; simp [qpath_ne_of_src h01.symm, vertIdem]
      · rw [sigmaPath_of_sink D hD _ rfl]
        simp only [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, ↓reduceIte, vertIdem, hsI]
        rw [sigmaInvPath_of_sink D hD _ (hv0.trans hv2.symm)]; simp [vertIdem]
      · rw [sigmaPath_of_sink D hD _ rfl]
        simp only [qpath_ne_of_tgt h01.symm, qpath_ne_of_src h01, qpath_ne_of_src h02, ↓reduceIte,
          map_neg, arrowElem, hsI]
        rw [sigmaInvPath_of_sink D hD _ (hv2.trans hv0.symm)]
        simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, qpath_ne_of_tgt h12, arrowElem]
      · rw [sigmaPath_of_sink D hD _ rfl]
        simp only [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, qpath_ne_of_tgt h12, ↓reduceIte,
          arrowElem, hsI]
        rw [sigmaInvPath_of_sink D hD _ (hv0.trans hv2.symm)]
        simp [qpath_ne_of_tgt h01.symm, qpath_ne_of_src h01, qpath_ne_of_src h02, arrowElem]
    | source v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr =>
      rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr p rfl with
        rfl | rfl | rfl | rfl | rfl
      · rw [sigmaPath_of_source D hD _ rfl]; simp only [↓reduceIte, vertIdem, hsI]
        rw [sigmaInvPath_of_source D hD _ (hv2.trans hv0.symm)]
        simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, vertIdem]
      · rw [sigmaPath_of_source D hD _ rfl]; simp only [qpath_ne_of_src h01.symm, ↓reduceIte, vertIdem, hsI]
        rw [sigmaInvPath_of_source D hD _ rfl]; simp [qpath_ne_of_src h01.symm, vertIdem]
      · rw [sigmaPath_of_source D hD _ rfl]
        simp only [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, ↓reduceIte, vertIdem, hsI]
        rw [sigmaInvPath_of_source D hD _ (hv0.trans hv2.symm)]; simp [vertIdem]
      · rw [sigmaPath_of_source D hD _ rfl]
        simp only [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h01, qpath_ne_of_src h12, ↓reduceIte,
          arrowElem, hsI]
        rw [sigmaInvPath_of_source D hD ⟨v1, v2, a2.toPath⟩ rfl]
        simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h12.symm, qpath_ne_of_src h12,
          qpath_ne_of_tgt h02.symm, arrowElem]
      · rw [sigmaPath_of_source D hD _ rfl]
        simp only [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h12.symm, qpath_ne_of_src h12,
          qpath_ne_of_tgt h02.symm, ↓reduceIte, map_neg, arrowElem, hsI]
        rw [sigmaInvPath_of_source D hD ⟨v1, v0, a0.toPath⟩ rfl]
        simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h01, qpath_ne_of_src h12, arrowElem]

private lemma sigmaEquiv_mul (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    (a b : PathAlgebra k V) :
    sigmaEquiv (k := k) D (a * b) = sigmaEquiv (k := k) D a * sigmaEquiv (k := k) D b := by
  classical
  induction a using pathAlgebra_induction with
  | h0 => simp
  | hadd a₁ a₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
  | hsingle p c =>
    rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc]
    congr 1
    induction b using pathAlgebra_induction with
    | h0 => simp
    | hadd b₁ b₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
    | hsingle q d =>
      rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm]
      congr 1
      rw [show sigmaEquiv (k := k) D (PathAlgebra.ofPath p.2.2 1) = sigmaPath (k := k) D p from
            sigmaLin_ofPath D p.2.2,
          show sigmaEquiv (k := k) D (PathAlgebra.ofPath q.2.2 1) = sigmaPath (k := k) D q from
            sigmaLin_ofPath D q.2.2]
      by_cases hcomp : Quiver.WeaklyConnectedComponent.mk p.1 = Quiver.WeaklyConnectedComponent.mk q.1
      · cases hD : D (Quiver.WeaklyConnectedComponent.mk p.1) with
        | sink v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr =>
          have hs0 : sigmaPath (k := k) D ⟨v0, v0, .nil⟩ = vertIdem v2 := by
            rw [sigmaPath_of_sink D hD _ hv0]; simp
          have hs1 : sigmaPath (k := k) D ⟨v1, v1, .nil⟩ = vertIdem v1 := by
            rw [sigmaPath_of_sink D hD _ hv1]; simp [qpath_ne_of_src h01.symm]
          have hs2 : sigmaPath (k := k) D ⟨v2, v2, .nil⟩ = vertIdem v0 := by
            rw [sigmaPath_of_sink D hD _ hv2]
            simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm]
          have hsa0 : sigmaPath (k := k) D ⟨v0, v1, a0.toPath⟩ = -arrowElem a2 := by
            rw [sigmaPath_of_sink D hD _ hv0]
            simp [qpath_ne_of_tgt h01.symm, qpath_ne_of_src h01, qpath_ne_of_src h02]
          have hsa2 : sigmaPath (k := k) D ⟨v2, v1, a2.toPath⟩ = arrowElem a0 := by
            rw [sigmaPath_of_sink D hD _ hv2]
            simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, qpath_ne_of_tgt h12]
          have hsp_eq : ∀ {u v : V} (r : Quiver.Path u v),
              sigmaEquiv (k := k) D (PathAlgebra.ofPath r 1) = sigmaPath (k := k) D ⟨u, v, r⟩ :=
            fun r => sigmaLin_ofPath D r
          rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr p rfl with
            rfl | rfl | rfl | rfl | rfl <;>
          rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr q hcomp.symm with
            rfl | rfl | rfl | rfl | rfl <;>
          simp only [hs0, hs1, hs2, hsa0, hsa2, neg_mul, mul_neg, neg_neg,
            vertIdem, arrowElem, ofPath_mul_ofPath, Quiver.Path.nil_comp, Quiver.Path.comp_nil,
            mul_one, h01, h12, h02, h01.symm, h12.symm, h02.symm, ↓reduceDIte, map_zero,
            hsp_eq, hs0, hs1, hs2, hsa0, hsa2, neg_zero]
        | source v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr =>
          have hs0 : sigmaPath (k := k) D ⟨v0, v0, .nil⟩ = vertIdem v2 := by
            rw [sigmaPath_of_source D hD _ hv0]; simp
          have hs1 : sigmaPath (k := k) D ⟨v1, v1, .nil⟩ = vertIdem v1 := by
            rw [sigmaPath_of_source D hD _ hv1]; simp [qpath_ne_of_src h01.symm]
          have hs2 : sigmaPath (k := k) D ⟨v2, v2, .nil⟩ = vertIdem v0 := by
            rw [sigmaPath_of_source D hD _ hv2]
            simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm]
          have hsa0 : sigmaPath (k := k) D ⟨v1, v0, a0.toPath⟩ = arrowElem a2 := by
            rw [sigmaPath_of_source D hD _ hv1]
            simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h01, qpath_ne_of_src h12]
          have hsa2 : sigmaPath (k := k) D ⟨v1, v2, a2.toPath⟩ = -arrowElem a0 := by
            rw [sigmaPath_of_source D hD _ hv1]
            simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h12.symm, qpath_ne_of_src h12,
              qpath_ne_of_tgt h02.symm]
          have hsp_eq : ∀ {u v : V} (r : Quiver.Path u v),
              sigmaEquiv (k := k) D (PathAlgebra.ofPath r 1) = sigmaPath (k := k) D ⟨u, v, r⟩ :=
            fun r => sigmaLin_ofPath D r
          rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr p rfl with
            rfl | rfl | rfl | rfl | rfl <;>
          rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr q hcomp.symm with
            rfl | rfl | rfl | rfl | rfl <;>
          simp only [hs0, hs1, hs2, hsa0, hsa2, neg_mul, mul_neg, neg_neg,
            vertIdem, arrowElem, ofPath_mul_ofPath, Quiver.Path.nil_comp, Quiver.Path.comp_nil,
            mul_one, h01, h12, h02, h01.symm, h12.symm, h02.symm, ↓reduceDIte, map_zero,
            hsp_eq, hs0, hs1, hs2, hsa0, hsa2, neg_zero]
      · -- Different components: both sides are `0`!
        have hpq_ne : p.2.1 ≠ q.1 := fun h => hcomp ((mk_eq_of_path p.2.2).trans (h ▸ rfl))
        rw [ofPath_mul_ne _ _ _ _ hpq_ne, map_zero]
        have hcomp_mul : ∀ (x y : PathAlgebra k V),
            (∀ r : QPath V, x.toFinsupp r ≠ 0 → Quiver.WeaklyConnectedComponent.mk r.2.1 = Quiver.WeaklyConnectedComponent.mk p.1) →
            (∀ s : QPath V, y.toFinsupp s ≠ 0 → Quiver.WeaklyConnectedComponent.mk s.1 = Quiver.WeaklyConnectedComponent.mk q.1) →
            x * y = 0 := by
          intro x y hx hy
          apply PathAlgebra.ext
          change PathAlgebra.mulFinsupp x.toFinsupp y.toFinsupp = 0
          unfold PathAlgebra.mulFinsupp Finsupp.sum
          refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
          have hne : r.2.1 ≠ s.1 := fun h => hcomp ((hx r (Finsupp.mem_support_iff.mp hr)).symm.trans
            (h ▸ hy s (Finsupp.mem_support_iff.mp hs)))
          rcases r with ⟨ur, vr, r⟩; rcases s with ⟨us, vs, s⟩; dsimp at hne
          unfold PathAlgebra.singleMul pathCompOption; simp [hne]
        symm
        refine hcomp_mul (sigmaPath D p) (sigmaPath D q) ?_ ?_
        · intro r hr
          unfold sigmaPath at hr
          cases hD : D (Quiver.WeaklyConnectedComponent.mk p.1) with
          | sink v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
            rw [hD] at hr; dsimp only at hr
            split_ifs at hr
            · have : r = ⟨v2, v2, .nil⟩ := by
                by_contra h; exact hr (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv2
            · have : r = ⟨v1, v1, .nil⟩ := by
                by_contra h; exact hr (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv1
            · have : r = ⟨v0, v0, .nil⟩ := by
                by_contra h; exact hr (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv0
            · have : r = ⟨v2, v1, a2.toPath⟩ := by
                by_contra h; exact hr (by
                  change -(Finsupp.single (⟨v2, v1, a2.toPath⟩ : QPath V) (1 : k)) r ≠ 0 at hr
                  simp [Finsupp.single_apply, Ne.symm h] at hr)
              subst this; exact hv1
            · have : r = ⟨v0, v1, a0.toPath⟩ := by
                by_contra h; exact hr (by simp [arrowElem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv1
            · exact (hr rfl).elim
          | source v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
            rw [hD] at hr; dsimp only at hr
            split_ifs at hr
            · have : r = ⟨v2, v2, .nil⟩ := by
                by_contra h; exact hr (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv2
            · have : r = ⟨v1, v1, .nil⟩ := by
                by_contra h; exact hr (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv1
            · have : r = ⟨v0, v0, .nil⟩ := by
                by_contra h; exact hr (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv0
            · have : r = ⟨v1, v2, a2.toPath⟩ := by
                by_contra h; exact hr (by simp [arrowElem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv2
            · have : r = ⟨v1, v0, a0.toPath⟩ := by
                by_contra h; exact hr (by
                  change -(Finsupp.single (⟨v1, v0, a0.toPath⟩ : QPath V) (1 : k)) r ≠ 0 at hr
                  simp [Finsupp.single_apply, Ne.symm h] at hr)
              subst this; exact hv0
            · exact (hr rfl).elim
        · intro s hs
          unfold sigmaPath at hs
          cases hD : D (Quiver.WeaklyConnectedComponent.mk q.1) with
          | sink v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
            rw [hD] at hs; dsimp only at hs
            split_ifs at hs
            · have : s = ⟨v2, v2, .nil⟩ := by
                by_contra h; exact hs (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv2
            · have : s = ⟨v1, v1, .nil⟩ := by
                by_contra h; exact hs (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv1
            · have : s = ⟨v0, v0, .nil⟩ := by
                by_contra h; exact hs (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv0
            · have : s = ⟨v2, v1, a2.toPath⟩ := by
                by_contra h; exact hs (by
                  change -(Finsupp.single (⟨v2, v1, a2.toPath⟩ : QPath V) (1 : k)) s ≠ 0 at hs
                  simp [Finsupp.single_apply, Ne.symm h] at hs)
              subst this; exact hv2
            · have : s = ⟨v0, v1, a0.toPath⟩ := by
                by_contra h; exact hs (by simp [arrowElem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv0
            · exact (hs rfl).elim
          | source v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
            rw [hD] at hs; dsimp only at hs
            split_ifs at hs
            · have : s = ⟨v2, v2, .nil⟩ := by
                by_contra h; exact hs (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv2
            · have : s = ⟨v1, v1, .nil⟩ := by
                by_contra h; exact hs (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv1
            · have : s = ⟨v0, v0, .nil⟩ := by
                by_contra h; exact hs (by simp [vertIdem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv0
            · have : s = ⟨v1, v2, a2.toPath⟩ := by
                by_contra h; exact hs (by simp [arrowElem, PathAlgebra.ofPath, Finsupp.single_apply, Ne.symm h])
              subst this; exact hv1
            · have : s = ⟨v1, v0, a0.toPath⟩ := by
                by_contra h; exact hs (by
                  change -(Finsupp.single (⟨v1, v0, a0.toPath⟩ : QPath V) (1 : k)) s ≠ 0 at hs
                  simp [Finsupp.single_apply, Ne.symm h] at hs)
              subst this; exact hv1
            · exact (hs rfl).elim

/-! ### Main Backward Direction Construction -/

private noncomputable def phiDualMap (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c) :
    PathAlgebra k V →ₗ[k]
      Module.Dual k ((Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V))) :=
  (pathBasis (k := k) (V := V)).constr k
    (fun p => Submodule.liftQ (LinearMap.range (coordDualDelta (k := k) (V := V)))
      (phiCoord (k := k) D p) (phiCoord_vanish D p))

private lemma phiDualMap_ofPath (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {u v : V} (p : Quiver.Path u v) (g : Idx1 V → k) :
    phiDualMap (k := k) D (PathAlgebra.ofPath p 1) (Submodule.Quotient.mk g) =
      phiCoord (k := k) D ⟨u, v, p⟩ g := by
  have hp : PathAlgebra.ofPath (k := k) p 1 = pathBasis (k := k) ⟨u, v, p⟩ := by
    rw [pathBasis_apply]; rfl
  unfold phiDualMap
  rw [hp, Module.Basis.constr_basis]
  rfl

private lemma phiDualMap_bijective [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V)
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c) :
    Function.Bijective (phiDualMap (k := k) D) := by
  classical
  letI : ∀ u v : V, Fintype (Quiver.Path u v) := fintypePath hacyc
  letI : Fintype (QPath V) := fintypeQPath hacyc
  have hinj : Function.Injective (phiDualMap (k := k) D) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply PathAlgebra.ext
    ext p
    obtain ⟨idx, hne_self, hzero_other⟩ := phiCoord_witness (k := k) D p
    have hsum_x : x = ∑ q : QPath V, x.toFinsupp q • PathAlgebra.ofPath (k := k) q.2.2 1 := by
      apply PathAlgebra.ext
      have h1 : (∑ q : QPath V, x.toFinsupp q • PathAlgebra.ofPath (k := k) q.2.2 1).toFinsupp =
          ∑ q : QPath V, Finsupp.single q (x.toFinsupp q) := by
        change pathAlgebraEquivFinsupp (∑ q : QPath V, _) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [map_smul]; change x.toFinsupp q • Finsupp.single q 1 = _
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1]
      ext r
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single r]
      · simp
      · intro q _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hev : phiDualMap (k := k) D x (Submodule.Quotient.mk (Pi.single idx (1 : k))) = 0 := by
      rw [hx]; rfl
    rw [hsum_x, map_sum, LinearMap.sum_apply] at hev
    rw [Finset.sum_eq_single p] at hev
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, phiDualMap_ofPath] at hev
      exact (mul_eq_zero.mp hev).resolve_right hne_self
    · intro q _ hne
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, phiDualMap_ofPath, hzero_other q hne, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfin_A : Module.finrank k (PathAlgebra k V) = Fintype.card (QPath V) :=
    Module.finrank_eq_card_basis (pathBasis (k := k) (V := V))
  have hfin_D : Module.finrank k
      (Module.Dual k ((Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V)))) =
      Fintype.card (QPath V) := by
    rw [Subspace.dual_finrank_eq]
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (coordDualDelta (k := k) (V := V)))
    have hrk := LinearMap.finrank_range_add_finrank_ker (coordDualDelta (k := k) (V := V))
    rw [Module.finrank_pi] at hq hrk
    rw [ker_coordDualDelta_eq_bot_of_comp D, finrank_bot, add_zero] at hrk
    have hcards : Fintype.card (Idx1 V) = Fintype.card (Idx0 V) + Fintype.card (QPath V) := by
      convert card_idx1_eq_card_idx0_add_card_qpath hacyc D
    omega
  haveI : Module.Finite k (PathAlgebra k V) := finite_pathAlgebra hacyc
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin_A.trans hfin_D.symm)).mp hinj⟩

/-! ### Pure Coordinate Actions (decoupled from `homP1Equiv` for fast elaboration) -/

private noncomputable def coordRightAct (r : QPath V) (g : Idx1 V → k) : Idx1 V → k :=
  match r with
  | ⟨v, _, .nil⟩ => fun idx => open Classical in if idx.1 = v then g idx else 0
  | ⟨i, j, .cons .nil a⟩ => fun ⟨u, α, w, q, p⟩ => open Classical in
      if h : u = i then
        match splitFirstArrow a (pathCastSrc h.symm q) with
        | some q' => g ⟨j, α, w, q', p⟩
        | none => 0
      else 0
  | ⟨_, _, .cons (.cons _ _) _⟩ => 0

private noncomputable def coordLeftAct (r : QPath V) (g : Idx1 V → k) : Idx1 V → k :=
  match r with
  | ⟨v, _, .nil⟩ => fun idx => open Classical in if idx.2.2.1 = v then g idx else 0
  | ⟨i, j, .cons .nil a⟩ => fun ⟨u, α, w, q, p⟩ => open Classical in
      if h : w = j then
        match splitLastArrow a (pathCastTgt h p) with
        | some p' => g ⟨u, α, i, q, p'⟩
        | none => 0
      else 0
  | ⟨_, _, .cons (.cons _ _) _⟩ => 0

private lemma coordRightAct_nil (v : V) (g : Idx1 V → k) :
    coordRightAct (k := k) ⟨v, v, .nil⟩ g =
      fun idx => open Classical in if idx.1 = v then g idx else 0 := rfl

private lemma coordRightAct_toPath {i j : V} (a : i ⟶ j) (g : Idx1 V → k) :
    coordRightAct (k := k) ⟨i, j, a.toPath⟩ g =
      fun ⟨u, α, w, q, p⟩ => open Classical in
        if h : u = i then
          match splitFirstArrow a (pathCastSrc h.symm q) with
          | some q' => g ⟨j, α, w, q', p⟩
          | none => 0
        else 0 := rfl

private lemma coordLeftAct_nil (v : V) (g : Idx1 V → k) :
    coordLeftAct (k := k) ⟨v, v, .nil⟩ g =
      fun idx => open Classical in if idx.2.2.1 = v then g idx else 0 := rfl

private lemma coordLeftAct_toPath {i j : V} (a : i ⟶ j) (g : Idx1 V → k) :
    coordLeftAct (k := k) ⟨i, j, a.toPath⟩ g =
      fun ⟨u, α, w, q, p⟩ => open Classical in
        if h : w = j then
          match splitLastArrow a (pathCastTgt h p) with
          | some p' => g ⟨u, α, i, q, p'⟩
          | none => 0
        else 0 := rfl

private lemma homP1Equiv_op_right_eq_coordRightAct [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V)
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c) (r : QPath V) (g : Idx1 V → k) :
    homP1Equiv hacyc
      (MulOpposite.op ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (PathAlgebra.ofPath (k := k) r.2.2 1)) •
        (homP1Equiv hacyc).symm g) =
      coordRightAct (k := k) r g := by
  classical
  cases hD : D (Quiver.WeaklyConnectedComponent.mk r.1) with
  | sink v0 v1 v2 _ _ _ h01 h12 _ a0 a2 hvert harr =>
    rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr r rfl with
      rfl | rfl | rfl | rfl | rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v0 from rfl,
        homP1Equiv_op_vertIdemRight, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v1 from rfl,
        homP1Equiv_op_vertIdemRight, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v2 from rfl,
        homP1Equiv_op_vertIdemRight, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) a0.toPath 1 = arrowElem (k := k) a0 from rfl,
        homP1Equiv_op_arrowRight, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) a2.toPath 1 = arrowElem (k := k) a2 from rfl,
        homP1Equiv_op_arrowRight, LinearEquiv.apply_symm_apply]; rfl
  | source v0 v1 v2 _ _ _ h01 h12 _ a0 a2 hvert harr =>
    rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr r rfl with
      rfl | rfl | rfl | rfl | rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v0 from rfl,
        homP1Equiv_op_vertIdemRight, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v1 from rfl,
        homP1Equiv_op_vertIdemRight, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v2 from rfl,
        homP1Equiv_op_vertIdemRight, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) a0.toPath 1 = arrowElem (k := k) a0 from rfl,
        homP1Equiv_op_arrowRight, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) a2.toPath 1 = arrowElem (k := k) a2 from rfl,
        homP1Equiv_op_arrowRight, LinearEquiv.apply_symm_apply]; rfl

private lemma homP1Equiv_op_left_eq_coordLeftAct [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V)
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c) (r : QPath V) (g : Idx1 V → k) :
    homP1Equiv hacyc
      (MulOpposite.op (PathAlgebra.ofPath (k := k) r.2.2 1 ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) •
        (homP1Equiv hacyc).symm g) =
      coordLeftAct (k := k) r g := by
  classical
  cases hD : D (Quiver.WeaklyConnectedComponent.mk r.1) with
  | sink v0 v1 v2 _ _ _ h01 h12 _ a0 a2 hvert harr =>
    rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr r rfl with
      rfl | rfl | rfl | rfl | rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v0 from rfl,
        homP1Equiv_op_vertIdemLeft, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v1 from rfl,
        homP1Equiv_op_vertIdemLeft, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v2 from rfl,
        homP1Equiv_op_vertIdemLeft, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) a0.toPath 1 = arrowElem (k := k) a0 from rfl,
        homP1Equiv_op_arrowLeft, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) a2.toPath 1 = arrowElem (k := k) a2 from rfl,
        homP1Equiv_op_arrowLeft, LinearEquiv.apply_symm_apply]; rfl
  | source v0 v1 v2 _ _ _ h01 h12 _ a0 a2 hvert harr =>
    rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr r rfl with
      rfl | rfl | rfl | rfl | rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v0 from rfl,
        homP1Equiv_op_vertIdemLeft, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v1 from rfl,
        homP1Equiv_op_vertIdemLeft, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) Quiver.Path.nil 1 = vertIdem (k := k) v2 from rfl,
        homP1Equiv_op_vertIdemLeft, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) a0.toPath 1 = arrowElem (k := k) a0 from rfl,
        homP1Equiv_op_arrowLeft, LinearEquiv.apply_symm_apply]; rfl
    · rw [show PathAlgebra.ofPath (k := k) a2.toPath 1 = arrowElem (k := k) a2 from rfl,
        homP1Equiv_op_arrowLeft, LinearEquiv.apply_symm_apply]; rfl

private lemma phiCoord_right_basis_sink
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {c : Quiver.WeaklyConnectedComponent V} {v0 v1 v2 : V}
    {hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr}
    (hD : D c = .sink v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr)
    (q r : QPath V) (hq : Quiver.WeaklyConnectedComponent.mk q.1 = c)
    (hr : Quiver.WeaklyConnectedComponent.mk r.1 = c) (g : Idx1 V → k) :
    phiCoord (k := k) D q (coordRightAct (k := k) r g) =
    phiDualMap (k := k) D (PathAlgebra.ofPath (k := k) q.2.2 1 * PathAlgebra.ofPath (k := k) r.2.2 1)
      (Submodule.Quotient.mk g) := by
  classical
  have hp0 : phiCoord (k := k) D ⟨v0, v0, .nil⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v2, v1, a2⟩, v2, a0.toPath, .nil⟩ := by
    rw [phiCoord_of_sink D hD _ hv0]; simp
  have hp1 : phiCoord (k := k) D ⟨v1, v1, .nil⟩ =
      -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v0, v1, a0⟩, v1, .nil, a0.toPath⟩ +
       LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v2, v1, a2⟩, v1, .nil, a2.toPath⟩ := by
    rw [phiCoord_of_sink D hD _ hv1]; simp [qpath_ne_of_src h01.symm]
  have hp2 : phiCoord (k := k) D ⟨v2, v2, .nil⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v0, v1, a0⟩, v0, a2.toPath, .nil⟩ := by
    rw [phiCoord_of_sink D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm]
  have hpa0 : phiCoord (k := k) D ⟨v0, v1, a0.toPath⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v2, v1, a2⟩, v2, .nil, .nil⟩ := by
    rw [phiCoord_of_sink D hD _ hv0]; simp [qpath_ne_of_tgt h01.symm, qpath_ne_of_src h01, qpath_ne_of_src h02]
  have hpa2 : phiCoord (k := k) D ⟨v2, v1, a2.toPath⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v0, v1, a0⟩, v0, .nil, .nil⟩ := by
    rw [phiCoord_of_sink D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, qpath_ne_of_tgt h12]
  rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr q hq with
    rfl | rfl | rfl | rfl | rfl <;>
  rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr r hr with
    rfl | rfl | rfl | rfl | rfl <;>
  simp only [hp0, hp1, hp2, hpa0, hpa2, coordRightAct_nil, coordRightAct_toPath,
    ofPath_mul_ofPath, Quiver.Path.nil_comp, Quiver.Path.comp_nil, mul_one,
    h01, h12, h02, h01.symm, h12.symm, h02.symm, ↓reduceDIte, ↓reduceIte,
    map_zero, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.proj_apply, pathCastSrc, splitFirstArrow_nil, splitFirstArrow_toPath_self,
    phiDualMap_ofPath, neg_zero, add_zero]

private lemma phiCoord_right_basis_source
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {c : Quiver.WeaklyConnectedComponent V} {v0 v1 v2 : V}
    {hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr}
    (hD : D c = .source v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr)
    (q r : QPath V) (hq : Quiver.WeaklyConnectedComponent.mk q.1 = c)
    (hr : Quiver.WeaklyConnectedComponent.mk r.1 = c) (g : Idx1 V → k) :
    phiCoord (k := k) D q (coordRightAct (k := k) r g) =
    phiDualMap (k := k) D (PathAlgebra.ofPath (k := k) q.2.2 1 * PathAlgebra.ofPath (k := k) r.2.2 1)
      (Submodule.Quotient.mk g) := by
  classical
  have hp0 : phiCoord (k := k) D ⟨v0, v0, .nil⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v1, v0, a0⟩, v2, .nil, a2.toPath⟩ := by
    rw [phiCoord_of_source D hD _ hv0]; simp
  have hp1 : phiCoord (k := k) D ⟨v1, v1, .nil⟩ =
      -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v1, v0, a0⟩, v1, a0.toPath, .nil⟩ +
       LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v1, v2, a2⟩, v1, a2.toPath, .nil⟩ := by
    rw [phiCoord_of_source D hD _ hv1]; simp [qpath_ne_of_src h01.symm]
  have hp2 : phiCoord (k := k) D ⟨v2, v2, .nil⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v1, v2, a2⟩, v0, .nil, a0.toPath⟩ := by
    rw [phiCoord_of_source D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm]
  have hpa0 : phiCoord (k := k) D ⟨v1, v0, a0.toPath⟩ =
      -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v1, v0, a0⟩, v1, .nil, .nil⟩ := by
    rw [phiCoord_of_source D hD _ hv1]; simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h01, qpath_ne_of_src h12]
  have hpa2 : phiCoord (k := k) D ⟨v1, v2, a2.toPath⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v1, v2, a2⟩, v1, .nil, .nil⟩ := by
    rw [phiCoord_of_source D hD _ hv1]
    simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h12.symm, qpath_ne_of_src h12, qpath_ne_of_tgt h02.symm]
  rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr q hq with
    rfl | rfl | rfl | rfl | rfl <;>
  rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr r hr with
    rfl | rfl | rfl | rfl | rfl <;>
  simp only [hp0, hp1, hp2, hpa0, hpa2, coordRightAct_nil, coordRightAct_toPath,
    ofPath_mul_ofPath, Quiver.Path.nil_comp, Quiver.Path.comp_nil, mul_one,
    h01, h12, h02, h01.symm, h12.symm, h02.symm, ↓reduceDIte, ↓reduceIte,
    map_zero, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.proj_apply, pathCastSrc, splitFirstArrow_nil, splitFirstArrow_toPath_self,
    splitFirstArrow_toPath_ne a0 a2 h02, splitFirstArrow_toPath_ne a2 a0 h02.symm,
    phiDualMap_ofPath, neg_zero, add_zero, zero_add]

private lemma phiCoord_right_basis_diff
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    (q r : QPath V) (hcq : Quiver.WeaklyConnectedComponent.mk q.1 ≠ Quiver.WeaklyConnectedComponent.mk r.1)
    (g : Idx1 V → k) :
    phiCoord (k := k) D q (coordRightAct (k := k) r g) =
    phiDualMap (k := k) D (PathAlgebra.ofPath (k := k) q.2.2 1 * PathAlgebra.ofPath (k := k) r.2.2 1)
      (Submodule.Quotient.mk g) := by
  classical
  have hqr_ne : q.2.1 ≠ r.1 := fun h => hcq ((mk_eq_of_path q.2.2).trans (h ▸ rfl))
  rw [ofPath_mul_ne _ _ _ _ hqr_ne, map_zero, LinearMap.zero_apply]
  have hr_act_zero : ∀ idx : Idx1 V, Quiver.WeaklyConnectedComponent.mk idx.1 =
      Quiver.WeaklyConnectedComponent.mk q.1 →
      coordRightAct (k := k) r g idx = 0 := by
    intro idx hidx
    have hne_u : idx.1 ≠ r.1 := fun h => hcq (hidx.symm.trans (h ▸ rfl))
    rcases r with ⟨ur, vr, pr⟩
    cases pr with
    | nil => simp [coordRightAct_nil, hne_u]
    | cons pr' a =>
      cases pr' with
      | nil =>
        rcases idx with ⟨u, α, w, qq, pp⟩
        have hne_u' : u ≠ ur := hne_u
        change coordRightAct (k := k) ⟨ur, vr, a.toPath⟩ g ⟨u, α, w, qq, pp⟩ = 0
        simp only [coordRightAct_toPath, hne_u', ↓reduceDIte]
      | cons _ _ => rfl
  unfold phiCoord
  cases hDq : D (Quiver.WeaklyConnectedComponent.mk q.1) with
  | sink v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
    dsimp only
    split_ifs
    · exact hr_act_zero _ hv0
    · rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.proj_apply, LinearMap.proj_apply,
        hr_act_zero ⟨v1, ⟨v0, v1, a0⟩, v1, .nil, a0.toPath⟩ hv1,
        hr_act_zero ⟨v1, ⟨v2, v1, a2⟩, v1, .nil, a2.toPath⟩ hv1, neg_zero, add_zero]
    · exact hr_act_zero _ hv2
    · exact hr_act_zero _ hv1
    · exact hr_act_zero _ hv1
    · rfl
  | source v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
    dsimp only
    split_ifs
    · exact hr_act_zero _ hv0
    · rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.proj_apply, LinearMap.proj_apply,
        hr_act_zero ⟨v1, ⟨v1, v0, a0⟩, v1, a0.toPath, .nil⟩ hv1,
        hr_act_zero ⟨v1, ⟨v1, v2, a2⟩, v1, a2.toPath, .nil⟩ hv1, neg_zero, add_zero]
    · exact hr_act_zero _ hv2
    · rw [LinearMap.neg_apply, LinearMap.proj_apply,
        hr_act_zero ⟨v0, ⟨v1, v0, a0⟩, v1, .nil, .nil⟩ hv0, neg_zero]
    · exact hr_act_zero _ hv2
    · rfl

private lemma phiCoord_left_basis_sink
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {c : Quiver.WeaklyConnectedComponent V} {v0 v1 v2 : V}
    {hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr}
    (hD : D c = .sink v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr)
    (q r : QPath V) (hq : Quiver.WeaklyConnectedComponent.mk q.1 = c)
    (hr : Quiver.WeaklyConnectedComponent.mk r.1 = c) (g : Idx1 V → k) :
    phiCoord (k := k) D q (coordLeftAct (k := k) r g) =
    phiDualMap (k := k) D (sigmaPath (k := k) D r * PathAlgebra.ofPath (k := k) q.2.2 1)
      (Submodule.Quotient.mk g) := by
  classical
  have hp0 : phiCoord (k := k) D ⟨v0, v0, .nil⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v2, v1, a2⟩, v2, a0.toPath, .nil⟩ := by
    rw [phiCoord_of_sink D hD _ hv0]; simp
  have hp1 : phiCoord (k := k) D ⟨v1, v1, .nil⟩ =
      -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v0, v1, a0⟩, v1, .nil, a0.toPath⟩ +
       LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v2, v1, a2⟩, v1, .nil, a2.toPath⟩ := by
    rw [phiCoord_of_sink D hD _ hv1]; simp [qpath_ne_of_src h01.symm]
  have hp2 : phiCoord (k := k) D ⟨v2, v2, .nil⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v0, v1, a0⟩, v0, a2.toPath, .nil⟩ := by
    rw [phiCoord_of_sink D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm]
  have hpa0 : phiCoord (k := k) D ⟨v0, v1, a0.toPath⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v2, v1, a2⟩, v2, .nil, .nil⟩ := by
    rw [phiCoord_of_sink D hD _ hv0]; simp [qpath_ne_of_tgt h01.symm, qpath_ne_of_src h01, qpath_ne_of_src h02]
  have hpa2 : phiCoord (k := k) D ⟨v2, v1, a2.toPath⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v0, v1, a0⟩, v0, .nil, .nil⟩ := by
    rw [phiCoord_of_sink D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, qpath_ne_of_tgt h12]
  have hs0 : sigmaPath (k := k) D ⟨v0, v0, .nil⟩ = vertIdem v2 := by
    rw [sigmaPath_of_sink D hD _ hv0]; simp
  have hs1 : sigmaPath (k := k) D ⟨v1, v1, .nil⟩ = vertIdem v1 := by
    rw [sigmaPath_of_sink D hD _ hv1]; simp [qpath_ne_of_src h01.symm]
  have hs2 : sigmaPath (k := k) D ⟨v2, v2, .nil⟩ = vertIdem v0 := by
    rw [sigmaPath_of_sink D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm]
  have hsa0 : sigmaPath (k := k) D ⟨v0, v1, a0.toPath⟩ = -arrowElem a2 := by
    rw [sigmaPath_of_sink D hD _ hv0]; simp [qpath_ne_of_tgt h01.symm, qpath_ne_of_src h01, qpath_ne_of_src h02]
  have hsa2 : sigmaPath (k := k) D ⟨v2, v1, a2.toPath⟩ = arrowElem a0 := by
    rw [sigmaPath_of_sink D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm, qpath_ne_of_tgt h12]
  rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr q hq with
    rfl | rfl | rfl | rfl | rfl <;>
  rcases comp_path_cases_sink (h01 := h01) (h12 := h12) hvert harr r hr with
    rfl | rfl | rfl | rfl | rfl <;>
  simp only [hp0, hp1, hp2, hpa0, hpa2, hs0, hs1, hs2, hsa0, hsa2,
    coordLeftAct_nil, coordLeftAct_toPath, neg_mul, vertIdem, arrowElem,
    ofPath_mul_ofPath, Quiver.Path.nil_comp, Quiver.Path.comp_nil, mul_one,
    h01, h12, h02, h01.symm, h12.symm, h02.symm, ↓reduceDIte, ↓reduceIte,
    map_zero, map_neg, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.proj_apply, pathCastTgt, splitLastArrow_nil, splitLastArrow_toPath_self,
    splitLastArrow_toPath_ne a0 a2 h02, splitLastArrow_toPath_ne a2 a0 h02.symm,
    phiDualMap_ofPath, neg_zero, add_zero, zero_add]

private lemma phiCoord_left_basis_source
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    {c : Quiver.WeaklyConnectedComponent V} {v0 v1 v2 : V}
    {hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr}
    (hD : D c = .source v0 v1 v2 hv0 hv1 hv2 h01 h12 h02 a0 a2 hvert harr)
    (q r : QPath V) (hq : Quiver.WeaklyConnectedComponent.mk q.1 = c)
    (hr : Quiver.WeaklyConnectedComponent.mk r.1 = c) (g : Idx1 V → k) :
    phiCoord (k := k) D q (coordLeftAct (k := k) r g) =
    phiDualMap (k := k) D (sigmaPath (k := k) D r * PathAlgebra.ofPath (k := k) q.2.2 1)
      (Submodule.Quotient.mk g) := by
  classical
  have hp0 : phiCoord (k := k) D ⟨v0, v0, .nil⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v1, v0, a0⟩, v2, .nil, a2.toPath⟩ := by
    rw [phiCoord_of_source D hD _ hv0]; simp
  have hp1 : phiCoord (k := k) D ⟨v1, v1, .nil⟩ =
      -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v1, v0, a0⟩, v1, a0.toPath, .nil⟩ +
       LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v1, ⟨v1, v2, a2⟩, v1, a2.toPath, .nil⟩ := by
    rw [phiCoord_of_source D hD _ hv1]; simp [qpath_ne_of_src h01.symm]
  have hp2 : phiCoord (k := k) D ⟨v2, v2, .nil⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v1, v2, a2⟩, v0, .nil, a0.toPath⟩ := by
    rw [phiCoord_of_source D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm]
  have hpa0 : phiCoord (k := k) D ⟨v1, v0, a0.toPath⟩ =
      -LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v0, ⟨v1, v0, a0⟩, v1, .nil, .nil⟩ := by
    rw [phiCoord_of_source D hD _ hv1]; simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h01, qpath_ne_of_src h12]
  have hpa2 : phiCoord (k := k) D ⟨v1, v2, a2.toPath⟩ =
      LinearMap.proj (R := k) (φ := fun _ : Idx1 V => k) ⟨v2, ⟨v1, v2, a2⟩, v1, .nil, .nil⟩ := by
    rw [phiCoord_of_source D hD _ hv1]
    simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h12.symm, qpath_ne_of_src h12, qpath_ne_of_tgt h02.symm]
  have hs0 : sigmaPath (k := k) D ⟨v0, v0, .nil⟩ = vertIdem v2 := by
    rw [sigmaPath_of_source D hD _ hv0]; simp
  have hs1 : sigmaPath (k := k) D ⟨v1, v1, .nil⟩ = vertIdem v1 := by
    rw [sigmaPath_of_source D hD _ hv1]; simp [qpath_ne_of_src h01.symm]
  have hs2 : sigmaPath (k := k) D ⟨v2, v2, .nil⟩ = vertIdem v0 := by
    rw [sigmaPath_of_source D hD _ hv2]; simp [qpath_ne_of_src h02.symm, qpath_ne_of_src h12.symm]
  have hsa0 : sigmaPath (k := k) D ⟨v1, v0, a0.toPath⟩ = arrowElem a2 := by
    rw [sigmaPath_of_source D hD _ hv1]; simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h01, qpath_ne_of_src h12]
  have hsa2 : sigmaPath (k := k) D ⟨v1, v2, a2.toPath⟩ = -arrowElem a0 := by
    rw [sigmaPath_of_source D hD _ hv1]
    simp [qpath_ne_of_src h01.symm, qpath_ne_of_tgt h12.symm, qpath_ne_of_src h12, qpath_ne_of_tgt h02.symm]
  rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr q hq with
    rfl | rfl | rfl | rfl | rfl <;>
  rcases comp_path_cases_source (h01 := h01) (h12 := h12) hvert harr r hr with
    rfl | rfl | rfl | rfl | rfl <;>
  simp only [hp0, hp1, hp2, hpa0, hpa2, hs0, hs1, hs2, hsa0, hsa2,
    coordLeftAct_nil, coordLeftAct_toPath, neg_mul, vertIdem, arrowElem,
    ofPath_mul_ofPath, Quiver.Path.nil_comp, Quiver.Path.comp_nil, mul_one,
    h01, h12, h02, h01.symm, h12.symm, h02.symm, ↓reduceDIte, ↓reduceIte,
    map_zero, map_neg, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.proj_apply, pathCastTgt, splitLastArrow_nil, splitLastArrow_toPath_self,
    phiDualMap_ofPath, neg_zero, add_zero, zero_add, neg_neg]

private lemma phiCoord_left_basis_diff
    (D : ∀ c : Quiver.WeaklyConnectedComponent V, CompData V c)
    (q r : QPath V) (hcq : Quiver.WeaklyConnectedComponent.mk q.1 ≠ Quiver.WeaklyConnectedComponent.mk r.1)
    (g : Idx1 V → k) :
    phiCoord (k := k) D q (coordLeftAct (k := k) r g) =
    phiDualMap (k := k) D (sigmaPath (k := k) D r * PathAlgebra.ofPath (k := k) q.2.2 1)
      (Submodule.Quotient.mk g) := by
  classical
  have hsrq_zero : sigmaPath (k := k) D r * PathAlgebra.ofPath (k := k) q.2.2 1 = 0 := by
    unfold sigmaPath
    cases hDr : D (Quiver.WeaklyConnectedComponent.mk r.1) with
    | sink v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
      have hne0 : v0 ≠ q.1 := fun h => hcq (h ▸ hv0)
      have hne1 : v1 ≠ q.1 := fun h => hcq (h ▸ hv1)
      have hne2 : v2 ≠ q.1 := fun h => hcq (h ▸ hv2)
      dsimp only
      split_ifs
      · exact vertIdem_mul_ofPath_ne _ _ hne2
      · exact vertIdem_mul_ofPath_ne _ _ hne1
      · exact vertIdem_mul_ofPath_ne _ _ hne0
      · rw [neg_mul]; unfold arrowElem; rw [ofPath_mul_ne _ _ _ _ hne1, neg_zero]
      · unfold arrowElem; exact ofPath_mul_ne _ _ _ _ hne1
      · exact zero_mul _
    | source v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
      have hne0 : v0 ≠ q.1 := fun h => hcq (h ▸ hv0)
      have hne1 : v1 ≠ q.1 := fun h => hcq (h ▸ hv1)
      have hne2 : v2 ≠ q.1 := fun h => hcq (h ▸ hv2)
      dsimp only
      split_ifs
      · exact vertIdem_mul_ofPath_ne _ _ hne2
      · exact vertIdem_mul_ofPath_ne _ _ hne1
      · exact vertIdem_mul_ofPath_ne _ _ hne0
      · unfold arrowElem; exact ofPath_mul_ne _ _ _ _ hne2
      · rw [neg_mul]; unfold arrowElem; rw [ofPath_mul_ne _ _ _ _ hne0, neg_zero]
      · exact zero_mul _
  rw [hsrq_zero, map_zero, LinearMap.zero_apply]
  have hr_act_zero : ∀ idx : Idx1 V, Quiver.WeaklyConnectedComponent.mk idx.2.2.1 =
      Quiver.WeaklyConnectedComponent.mk q.1 →
      coordLeftAct (k := k) r g idx = 0 := by
    intro idx hidx
    have hne_w : idx.2.2.1 ≠ r.2.1 := fun h =>
      hcq (hidx.symm.trans (h ▸ (mk_eq_of_path r.2.2).symm))
    rcases r with ⟨ur, vr, pr⟩
    cases pr with
    | nil => simp [coordLeftAct_nil, hne_w]
    | cons pr' a =>
      cases pr' with
      | nil =>
        rcases idx with ⟨u, α, w, qq, pp⟩
        have hne_w' : w ≠ vr := hne_w
        change coordLeftAct (k := k) ⟨ur, vr, a.toPath⟩ g ⟨u, α, w, qq, pp⟩ = 0
        simp only [coordLeftAct_toPath, hne_w', ↓reduceDIte]
      | cons _ _ => rfl
  unfold phiCoord
  cases hDq : D (Quiver.WeaklyConnectedComponent.mk q.1) with
  | sink v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
    dsimp only
    split_ifs
    · exact hr_act_zero _ hv2
    · rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.proj_apply, LinearMap.proj_apply,
        hr_act_zero ⟨v1, ⟨v0, v1, a0⟩, v1, .nil, a0.toPath⟩ hv1,
        hr_act_zero ⟨v1, ⟨v2, v1, a2⟩, v1, .nil, a2.toPath⟩ hv1, neg_zero, add_zero]
    · exact hr_act_zero _ hv0
    · exact hr_act_zero _ hv2
    · exact hr_act_zero _ hv0
    · rfl
  | source v0 v1 v2 hv0 hv1 hv2 _ _ _ a0 a2 _ _ =>
    dsimp only
    split_ifs
    · exact hr_act_zero _ hv2
    · rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.proj_apply, LinearMap.proj_apply,
        hr_act_zero ⟨v1, ⟨v1, v0, a0⟩, v1, a0.toPath, .nil⟩ hv1,
        hr_act_zero ⟨v1, ⟨v1, v2, a2⟩, v1, a2.toPath, .nil⟩ hv1, neg_zero, add_zero]
    · exact hr_act_zero _ hv0
    · rw [LinearMap.neg_apply, LinearMap.proj_apply,
        hr_act_zero ⟨v0, ⟨v1, v0, a0⟩, v1, .nil, .nil⟩ hv1, neg_zero]
    · exact hr_act_zero _ hv1
    · rfl

lemma backward_direction [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V)
    (hcomp : ∀ c : Quiver.WeaklyConnectedComponent V,
      Nonempty (QuiverIso (ComponentSubquiver c) ThreeSink) ∨
      Nonempty (QuiverIso (ComponentSubquiver c) ThreeSource)) :
    Nonempty (RestrictLeft k V (AuslanderReitenTranslate k (canonPres (k := k) hacyc)) ≃ₗ[PathAlgebra k V]
                RestrictLeft k V (PathAlgebra k V)) ∧
    Nonempty (RestrictRight k V (AuslanderReitenTranslate k (canonPres (k := k) hacyc)) ≃ₗ[(PathAlgebra k V)ᵐᵒᵖ]
                RestrictRight k V (PathAlgebra k V)) := by
  classical
  let D := mkCompData hcomp
  let P := canonPres (k := k) hacyc
  let QSpace := (Idx1 V → k) ⧸ LinearMap.range (coordDualDelta (k := k) (V := V))
  let htr : Transpose P ≃ₗ[k] QSpace := transposeEquivCoord (k := k) hacyc
  let phiDualEquiv : PathAlgebra k V ≃ₗ[k] Module.Dual k QSpace :=
    LinearEquiv.ofBijective (phiDualMap (k := k) D) (phiDualMap_bijective hacyc D)
  let toTau : Module.Dual k QSpace ≃+ AuslanderReitenTranslate k P :=
    { toFun := fun φ => ⟨φ.comp htr.toLinearMap⟩
      invFun := fun ψ => ψ.toLinearMap.comp htr.symm.toLinearMap
      left_inv := fun φ => by apply LinearMap.ext; intro x; simp
      right_inv := fun ψ => AuslanderReitenTranslate.ext fun x => by simp
      map_add' := fun _ _ => AuslanderReitenTranslate.ext fun _ => rfl }
  let phiAdd : PathAlgebra k V ≃+ AuslanderReitenTranslate k P :=
    phiDualEquiv.toAddEquiv.trans toTau
  have hphiAdd_smul_k : ∀ (c : k) (x : PathAlgebra k V),
      (phiAdd (c • x)).toLinearMap = c • (phiAdd x).toLinearMap := by
    intro c x
    apply LinearMap.ext; intro y
    change phiDualMap (k := k) D (c • x) (htr y) = c * phiDualMap (k := k) D x (htr y)
    rw [map_smul]; rfl
  have htau_ext : ∀ {ψ₁ ψ₂ : AuslanderReitenTranslate k P},
      (∀ g : Idx1 V → k, ψ₁.toLinearMap (htr.symm (Submodule.Quotient.mk g)) =
                         ψ₂.toLinearMap (htr.symm (Submodule.Quotient.mk g))) →
      ψ₁ = ψ₂ := by
    intro ψ₁ ψ₂ h
    apply AuslanderReitenTranslate.ext; intro z
    have hz : z = htr.symm (htr z) := (htr.symm_apply_apply z).symm
    rw [hz]
    obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (htr z)
    rw [← hg]; exact h g
  have htr_op_act : ∀ (r : EnvelopingAlgebra k V) (g : Idx1 V → k),
      htr (MulOpposite.op r • htr.symm (Submodule.Quotient.mk g)) =
        Submodule.Quotient.mk (homP1Equiv hacyc (MulOpposite.op r • (homP1Equiv hacyc).symm g)) :=
    fun _ _ => rfl
  have hscal : ∀ (c : k) (ψ : AuslanderReitenTranslate k P) (z : Transpose P),
      (algebraMap k (EnvelopingAlgebra k V) c • ψ).toLinearMap z = c * ψ.toLinearMap z := by
    intro c ψ z
    change ψ.toLinearMap (MulOpposite.op (algebraMap k (EnvelopingAlgebra k V) c) • z) = _
    have halg : MulOpposite.op (algebraMap k (EnvelopingAlgebra k V) c) =
        algebraMap k (EnvelopingAlgebra k V)ᵐᵒᵖ c := rfl
    rw [halg]
    exact ψ.toLinearMap.map_smul c z
  have hzero_smul_tau : ∀ (ψ : AuslanderReitenTranslate k P),
      (0 : EnvelopingAlgebra k V) • ψ = 0 := fun ψ =>
    add_left_cancel (a := (0 : EnvelopingAlgebra k V) • ψ) (by rw [← add_smul, zero_add, add_zero])
  have hright : ∀ (b x : PathAlgebra k V),
      ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op b) • phiAdd x = phiAdd (x * b) := by
    intro b x
    induction b using pathAlgebra_induction with
    | h0 =>
      rw [MulOpposite.op_zero, TensorProduct.tmul_zero, hzero_smul_tau, mul_zero, map_zero]
    | hadd b₁ b₂ h₁ h₂ =>
      rw [MulOpposite.op_add, TensorProduct.tmul_add, add_smul, mul_add, map_add, h₁, h₂]
    | hsingle r c =>
      have hsc : ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (c • PathAlgebra.ofPath (k := k) r.2.2 1)) =
          algebraMap k (EnvelopingAlgebra k V) c *
            ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (PathAlgebra.ofPath (k := k) r.2.2 1)) := by
        change (1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (c • PathAlgebra.ofPath (k := k) r.2.2 1) =
          (algebraMap k (PathAlgebra k V) c ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) *
            ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (PathAlgebra.ofPath (k := k) r.2.2 1))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Algebra.smul_def,
          TensorProduct.smul_tmul, ← MulOpposite.op_smul]
      rw [hsc, mul_smul, mul_smul_comm]
      have hcore : ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (PathAlgebra.ofPath (k := k) r.2.2 1)) • phiAdd x =
          phiAdd (x * PathAlgebra.ofPath (k := k) r.2.2 1) := by
        induction x using pathAlgebra_induction with
        | h0 => rw [map_zero, smul_zero, zero_mul, map_zero]
        | hadd x₁ x₂ h₁ h₂ => rw [map_add, smul_add, add_mul, map_add, h₁, h₂]
        | hsingle q d =>
          apply htau_ext; intro g
          change (phiAdd (d • PathAlgebra.ofPath (k := k) q.2.2 1)).toLinearMap
              (MulOpposite.op ((1 : PathAlgebra k V) ⊗ₜ[k] MulOpposite.op (PathAlgebra.ofPath (k := k) r.2.2 1)) •
                htr.symm (Submodule.Quotient.mk g)) =
            (phiAdd ((d • PathAlgebra.ofPath (k := k) q.2.2 1) * PathAlgebra.ofPath (k := k) r.2.2 1)).toLinearMap
              (htr.symm (Submodule.Quotient.mk g))
          rw [hphiAdd_smul_k, smul_mul_assoc, hphiAdd_smul_k]
          change d * (phiDualMap (k := k) D (PathAlgebra.ofPath (k := k) q.2.2 1)
              (htr (MulOpposite.op _ • htr.symm (Submodule.Quotient.mk g)))) =
            d * (phiDualMap (k := k) D (PathAlgebra.ofPath (k := k) q.2.2 1 * PathAlgebra.ofPath (k := k) r.2.2 1)
              (htr (htr.symm (Submodule.Quotient.mk g))))
          rw [htr_op_act, phiDualMap_ofPath, htr.apply_symm_apply,
            homP1Equiv_op_right_eq_coordRightAct hacyc D r g]
          congr 1
          by_cases hcq : Quiver.WeaklyConnectedComponent.mk q.1 = Quiver.WeaklyConnectedComponent.mk r.1
          · cases hD : D (Quiver.WeaklyConnectedComponent.mk q.1) with
            | sink _ _ _ _ _ _ _ _ _ _ _ _ _ =>
              exact phiCoord_right_basis_sink D hD q r rfl hcq.symm g
            | source _ _ _ _ _ _ _ _ _ _ _ _ _ =>
              exact phiCoord_right_basis_source D hD q r rfl hcq.symm g
          · exact phiCoord_right_basis_diff D q r hcq g
      apply htau_ext; intro g
      rw [hscal, hphiAdd_smul_k, hcore]; rfl
  have hleft : ∀ (a x : PathAlgebra k V),
      (a ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) • phiAdd x = phiAdd (sigmaEquiv (k := k) D a * x) := by
    intro a x
    induction a using pathAlgebra_induction with
    | h0 =>
      rw [TensorProduct.zero_tmul, hzero_smul_tau, map_zero, zero_mul, map_zero]
    | hadd a₁ a₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul, add_smul, map_add, add_mul, map_add, h₁, h₂]
    | hsingle r c =>
      have hsc : ((c • PathAlgebra.ofPath (k := k) r.2.2 1) ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) =
          algebraMap k (EnvelopingAlgebra k V) c *
            (PathAlgebra.ofPath (k := k) r.2.2 1 ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) := by
        change (c • PathAlgebra.ofPath (k := k) r.2.2 1) ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ) =
          (algebraMap k (PathAlgebra k V) c ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) *
            (PathAlgebra.ofPath (k := k) r.2.2 1 ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Algebra.smul_def]
      rw [hsc, mul_smul, map_smul, smul_mul_assoc]
      have hcore : (PathAlgebra.ofPath (k := k) r.2.2 1 ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) • phiAdd x =
          phiAdd (sigmaEquiv (k := k) D (PathAlgebra.ofPath (k := k) r.2.2 1) * x) := by
        induction x using pathAlgebra_induction with
        | h0 => rw [map_zero, smul_zero, mul_zero, map_zero]
        | hadd x₁ x₂ h₁ h₂ => rw [map_add, smul_add, mul_add, map_add, h₁, h₂]
        | hsingle q d =>
          apply htau_ext; intro g
          change (phiAdd (d • PathAlgebra.ofPath (k := k) q.2.2 1)).toLinearMap
              (MulOpposite.op (PathAlgebra.ofPath (k := k) r.2.2 1 ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) •
                htr.symm (Submodule.Quotient.mk g)) =
            (phiAdd (sigmaEquiv (k := k) D (PathAlgebra.ofPath (k := k) r.2.2 1) *
                (d • PathAlgebra.ofPath (k := k) q.2.2 1))).toLinearMap
              (htr.symm (Submodule.Quotient.mk g))
          rw [hphiAdd_smul_k, mul_smul_comm, hphiAdd_smul_k]
          change d * (phiDualMap (k := k) D (PathAlgebra.ofPath (k := k) q.2.2 1)
              (htr (MulOpposite.op _ • htr.symm (Submodule.Quotient.mk g)))) =
            d * (phiDualMap (k := k) D
              (sigmaEquiv (k := k) D (PathAlgebra.ofPath (k := k) r.2.2 1) * PathAlgebra.ofPath (k := k) q.2.2 1)
              (htr (htr.symm (Submodule.Quotient.mk g))))
          rw [htr_op_act, phiDualMap_ofPath, htr.apply_symm_apply,
            homP1Equiv_op_left_eq_coordLeftAct hacyc D r g,
            show sigmaEquiv (k := k) D (PathAlgebra.ofPath (k := k) r.2.2 1) =
              sigmaPath (k := k) D r from sigmaLin_ofPath D r.2.2]
          congr 1
          by_cases hcq : Quiver.WeaklyConnectedComponent.mk q.1 = Quiver.WeaklyConnectedComponent.mk r.1
          · cases hD : D (Quiver.WeaklyConnectedComponent.mk q.1) with
            | sink _ _ _ _ _ _ _ _ _ _ _ _ _ =>
              exact phiCoord_left_basis_sink D hD q r rfl hcq.symm g
            | source _ _ _ _ _ _ _ _ _ _ _ _ _ =>
              exact phiCoord_left_basis_source D hD q r rfl hcq.symm g
          · exact phiCoord_left_basis_diff D q r hcq g
      apply htau_ext; intro g
      rw [hscal, hphiAdd_smul_k, hcore]; rfl
  let eRightInv : RestrictRight k V (PathAlgebra k V) ≃ₗ[(PathAlgebra k V)ᵐᵒᵖ]
      RestrictRight k V (AuslanderReitenTranslate k P) :=
    { toFun := fun x => phiAdd x
      invFun := fun ψ => phiAdd.symm ψ
      left_inv := fun x => phiAdd.symm_apply_apply x
      right_inv := fun ψ => phiAdd.apply_symm_apply ψ
      map_add' := fun x y => phiAdd.map_add x y
      map_smul' := fun b x => by
        let xA : PathAlgebra k V := x
        change phiAdd (((1 : PathAlgebra k V) ⊗ₜ[k] b) • xA) =
          ((1 : PathAlgebra k V) ⊗ₜ[k] b) • phiAdd xA
        rw [← MulOpposite.op_unop b, regularAction_tmul, one_mul]
        exact (hright b.unop xA).symm }
  let eLeftInv : RestrictLeft k V (PathAlgebra k V) ≃ₗ[PathAlgebra k V]
      RestrictLeft k V (AuslanderReitenTranslate k P) :=
    { toFun := fun x => phiAdd (sigmaEquiv (k := k) D x)
      invFun := fun ψ => (sigmaEquiv (k := k) D).symm (phiAdd.symm ψ)
      left_inv := fun x => by
        let xA : PathAlgebra k V := x
        change (sigmaEquiv (k := k) D).symm (phiAdd.symm (phiAdd (sigmaEquiv (k := k) D xA))) = xA
        rw [phiAdd.symm_apply_apply, (sigmaEquiv (k := k) D).symm_apply_apply]
      right_inv := fun ψ => by
        let ψT : AuslanderReitenTranslate k P := ψ
        change phiAdd (sigmaEquiv (k := k) D ((sigmaEquiv (k := k) D).symm (phiAdd.symm ψT))) = ψT
        rw [(sigmaEquiv (k := k) D).apply_symm_apply, phiAdd.apply_symm_apply]
      map_add' := fun x y => by
        let xA : PathAlgebra k V := x
        let yA : PathAlgebra k V := y
        change phiAdd (sigmaEquiv (k := k) D (xA + yA)) =
          phiAdd (sigmaEquiv (k := k) D xA) + phiAdd (sigmaEquiv (k := k) D yA)
        rw [map_add, map_add]
      map_smul' := fun a x => by
        let xA : PathAlgebra k V := x
        change phiAdd (sigmaEquiv (k := k) D ((a ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) • xA)) =
          (a ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) • phiAdd (sigmaEquiv (k := k) D xA)
        rw [← MulOpposite.op_one, regularAction_tmul, mul_one, sigmaEquiv_mul D a xA]
        exact (hleft a (sigmaEquiv (k := k) D xA)).symm }
  exact ⟨⟨eLeftInv.symm⟩, ⟨eRightInv.symm⟩⟩

end BackwardDirection

end OMA.P_mo_364303

/-! ## Final Theorem: `OMA.solution` -/

section FinalTheorem

open OMA.S_mo_364303 OMA.P_mo_364303
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_364303.main := by
  classical
  intro k _ V _ _ _ hacyc
  haveI : Module.Finite k (PathAlgebra k V) := finite_pathAlgebra hacyc
  haveI : Module.Finite k (EnvelopingAlgebra k V) := finite_envelopingAlgebra hacyc
  haveI : IsScalarTower k (EnvelopingAlgebra k V) (PathAlgebra k V) :=
    ⟨fun c r x => by
      change (c • r) • x = c • (r • x)
      rw [Algebra.smul_def c r, mul_smul]
      change (algebraMap k (PathAlgebra k V) c ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) • (r • x) = _
      rw [← MulOpposite.op_one, regularAction_tmul, mul_one, ← Algebra.smul_def]⟩
  refine ⟨⟨canonPres (k := k) hacyc⟩, fun P => ?_⟩
  let eTau : AuslanderReitenTranslate k P ≃ₗ[EnvelopingAlgebra k V]
      AuslanderReitenTranslate k (canonPres (k := k) hacyc) :=
    tauEquivOfMinProj (k := k) P (canonPres (k := k) hacyc)
  let eLTr : RestrictLeft k V (AuslanderReitenTranslate k P) ≃ₗ[PathAlgebra k V]
      RestrictLeft k V (AuslanderReitenTranslate k (canonPres (k := k) hacyc)) :=
    { toFun := eTau
      invFun := eTau.symm
      left_inv := eTau.left_inv
      right_inv := eTau.right_inv
      map_add' := eTau.map_add
      map_smul' := fun a x => eTau.map_smul (a ⊗ₜ[k] (1 : (PathAlgebra k V)ᵐᵒᵖ)) x }
  let eRTr : RestrictRight k V (AuslanderReitenTranslate k P) ≃ₗ[(PathAlgebra k V)ᵐᵒᵖ]
      RestrictRight k V (AuslanderReitenTranslate k (canonPres (k := k) hacyc)) :=
    { toFun := eTau
      invFun := eTau.symm
      left_inv := eTau.left_inv
      right_inv := eTau.right_inv
      map_add' := eTau.map_add
      map_smul' := fun b x => eTau.map_smul ((1 : PathAlgebra k V) ⊗ₜ[k] b) x }
  constructor
  · rintro ⟨⟨eL⟩, _⟩
    exact classify_components_of_cartan hacyc (cartan_eq hacyc (eLTr.symm.trans eL))
  · intro hcomp
    obtain ⟨⟨eL⟩, ⟨eR⟩⟩ := backward_direction (k := k) hacyc hcomp
    exact ⟨⟨eLTr.trans eL⟩, ⟨eRTr.trans eR⟩⟩

end FinalTheorem
