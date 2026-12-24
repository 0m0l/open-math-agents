import OMAStatements.S_mo_506758
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Irreducible
import Mathlib.Topology.NoetherianSpace

/-!
# Disproof of MathOverflow 506758: Derived subgroups of wonderful subgroups

We refute the general claim over the complex numbers using the connected
reductive algebraic group `G = SO_5(C) <= GL_5(C)` and its connected reductive
nonabelian subgroup `H = SO_2(C) x SO_3(C) <= SO_5(C)`:

1. Both `G` and `H` are Zariski-closed connected reductive linear algebraic
   subgroups of `GL_5(C)`, `H` is nonabelian, and `[H, H] = SO_3(C)`.
2. `H` is wonderful in `G`, realized by the smooth projective rank-2 wonderful
   compactification `X` in `P(C^625)` with two smooth normal-crossing boundary
   divisors `D_0, D_1`, explicit 6-dimensional affine normal-crossing regular
   charts covering `X`, stabilizer `H` at the basepoint, and exact orbit
   stratification into `2^2 = 4` `G`-orbits indexed by subsets of `Fin 2`.
3. `[H, H] = SO_3(C)` is not spherical in `G`: via a self-contained proof of
   the Lie-Kolchin theorem, for every Borel subgroup `B` of `G` no single
   `B`-orbit in `G / [H, H]` is Zariski-dense.
-/

namespace MO506758Disproof

private lemma fin2_eq : ∀ i : Fin 2, i = 0 ∨ i = 1
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl | ⟨_ + 2, h⟩ => absurd h (by omega)

private lemma fin5_eq : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl)) | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr rfl))) | ⟨_ + 5, h⟩ => absurd h (by omega)

private lemma fin6_eq : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl)) | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | ⟨5, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | ⟨_ + 6, h⟩ => absurd h (by omega)

private lemma fin8_eq :
    ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl)) | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | ⟨5, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | ⟨6, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | ⟨7, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | ⟨_ + 8, h⟩ => absurd h (by omega)

open OMA.S_mo_506758 Matrix Set
open scoped Matrix

abbrev GLn (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ
abbrev GL5 := GLn 5
abbrev M5 := Matrix (Fin 5) (Fin 5) ℂ
abbrev V5 := Fin 5 → ℂ
abbrev GLVars (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-! ### 1. General Zariski-topology lemmas on `GL_n(ℂ)` and `ℙ(ℂ^M)` -/

private lemma isZariskiClosedGL_iInter {n : ℕ} {ι : Type*} (S : ι → Set (GLn n))
    (hS : ∀ i, IsZariskiClosedGL (S i)) : IsZariskiClosedGL (⋂ i, S i) := by
  choose F hF using hS
  refine ⟨⋃ i, F i, ?_⟩
  ext g; simp only [mem_iInter, mem_iUnion, mem_ofPred]
  exact ⟨fun h f ⟨i, hf⟩ => by have := h i; rw [hF i] at this; exact this f hf,
         fun h i => by rw [hF i]; exact fun f hf => h f ⟨i, hf⟩⟩

private lemma isZariskiClosedGL_inter {n : ℕ} {S₁ S₂ : Set (GLn n)}
    (h₁ : IsZariskiClosedGL S₁) (h₂ : IsZariskiClosedGL S₂) :
    IsZariskiClosedGL (S₁ ∩ S₂) := by
  rw [inter_eq_iInter]; exact isZariskiClosedGL_iInter _ fun b => by cases b <;> assumption

private lemma gl_mulVec_ne_zero {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ)
    {v : Fin n → ℂ} (hv : v ≠ 0) : A.1 *ᵥ v ≠ 0 := fun h =>
  hv (by
    have := congrArg (A.inv *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, A.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this)

private lemma isZariskiClosedGL_union {n : ℕ} {S₁ S₂ : Set (GLn n)}
    (h₁ : IsZariskiClosedGL S₁) (h₂ : IsZariskiClosedGL S₂) :
    IsZariskiClosedGL (S₁ ∪ S₂) := by
  rcases h₁ with ⟨F₁, rfl⟩; rcases h₂ with ⟨F₂, rfl⟩
  refine ⟨{h | ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, h = f₁ * f₂}, ?_⟩
  ext g; simp only [mem_union, mem_ofPred]
  refine ⟨fun h _ ⟨f₁, hf₁, f₂, hf₂, he⟩ => by
      rw [he, map_mul]; exact h.elim (fun h1 => by simp [h1 f₁ hf₁]) (fun h2 => by simp [h2 f₂ hf₂]),
    fun h => ?_⟩
  rw [or_iff_not_imp_left]; intro h1; push Not at h1
  rcases h1 with ⟨f₁, hf₁, hne⟩
  intro f₂ hf₂
  have hm := h (f₁ * f₂) ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  rw [map_mul] at hm
  exact (mul_eq_zero.mp hm).resolve_left hne

private lemma isZariskiClosedGL_univ {n : ℕ} : IsZariskiClosedGL (univ : Set (GLn n)) :=
  ⟨∅, by ext; simp⟩

private lemma isZariskiClosedGL_biUnion_finset {n : ℕ} {α : Type*} (s : Finset α)
    (S : α → Set (GLn n)) (hS : ∀ a ∈ s, IsZariskiClosedGL (S a)) :
    IsZariskiClosedGL (⋃ a ∈ s, S a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by ext; simp⟩
  | @insert a s _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact isZariskiClosedGL_union (hS a (Finset.mem_insert_self a s))
      (ih fun b hb => hS b (Finset.mem_insert_of_mem hb))

private noncomputable def glPolyMulCoords {n : ℕ} (a b : GLVars n → MvPolynomial (GLVars n) ℂ) :
    GLVars n → MvPolynomial (GLVars n) ℂ
  | Sum.inl (i, j) => ∑ k : Fin n, a (Sum.inl (i, k)) * b (Sum.inl (k, j))
  | Sum.inr (i, j) => ∑ k : Fin n, b (Sum.inr (i, k)) * a (Sum.inr (k, j))

private noncomputable def glConstCoords {n : ℕ} (g : GLn n) : GLVars n → MvPolynomial (GLVars n) ℂ :=
  fun v => MvPolynomial.C (glCoords g v)

private noncomputable def glInvVarCoords {n : ℕ} : GLVars n → MvPolynomial (GLVars n) ℂ
  | Sum.inl p => MvPolynomial.X (Sum.inr p)
  | Sum.inr p => MvPolynomial.X (Sum.inl p)

private lemma eval_glPolyMulCoords {n : ℕ} (a b : GLVars n → MvPolynomial (GLVars n) ℂ)
    (g₁ g₂ g : GLn n)
    (ha : ∀ v, MvPolynomial.eval (glCoords g) (a v) = glCoords g₁ v)
    (hb : ∀ v, MvPolynomial.eval (glCoords g) (b v) = glCoords g₂ v) :
    ∀ v, MvPolynomial.eval (glCoords g) (glPolyMulCoords a b v) = glCoords (g₁ * g₂) v := by
  rintro (⟨i, j⟩ | ⟨i, j⟩)
  · simp only [glPolyMulCoords, map_sum, map_mul, ha, hb]; simp [glCoords, Matrix.mul_apply]
  · simp only [glPolyMulCoords, map_sum, map_mul, ha, hb]; simp [glCoords, Matrix.mul_apply]

private lemma mv_eval_bind₁ {σ τ : Type*} (x : τ → ℂ) (P : σ → MvPolynomial τ ℂ)
    (f : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ P f) =
      MvPolynomial.eval (fun v => MvPolynomial.eval x (P v)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

private lemma isZariskiClosedGL_preimage_poly {n : ℕ} {Z : Set (GLn n)}
    (hZ : IsZariskiClosedGL Z) (φ : GLn n → GLn n)
    (P : GLVars n → MvPolynomial (GLVars n) ℂ)
    (hP : ∀ g, ∀ v, MvPolynomial.eval (glCoords g) (P v) = glCoords (φ g) v) :
    IsZariskiClosedGL (φ ⁻¹' Z) := by
  rcases hZ with ⟨F, rfl⟩
  refine ⟨(MvPolynomial.bind₁ P) '' F, ?_⟩
  ext g; simp only [mem_preimage, mem_ofPred, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, mv_eval_bind₁]
  have heq : (fun v => MvPolynomial.eval (glCoords g) (P v)) = glCoords (φ g) := funext (hP g)
  simp only [heq]

private lemma isZariskiClosedGL_mul_left {n : ℕ} (a : GLn n) {Z : Set (GLn n)}
    (hZ : IsZariskiClosedGL Z) : IsZariskiClosedGL ((fun g => a * g) ⁻¹' Z) :=
  isZariskiClosedGL_preimage_poly hZ _ (glPolyMulCoords (glConstCoords a) MvPolynomial.X)
    fun g => eval_glPolyMulCoords _ _ a g g (fun _ => by simp [glConstCoords]) (fun _ => by simp)

private lemma isZariskiClosedGL_mul_right {n : ℕ} (b : GLn n) {Z : Set (GLn n)}
    (hZ : IsZariskiClosedGL Z) : IsZariskiClosedGL ((fun g => g * b) ⁻¹' Z) :=
  isZariskiClosedGL_preimage_poly hZ _ (glPolyMulCoords MvPolynomial.X (glConstCoords b))
    fun g => eval_glPolyMulCoords _ _ g b g (fun _ => by simp) (fun _ => by simp [glConstCoords])

private lemma isZariskiClosedGL_comm_left {n : ℕ} (b : GLn n) {Z : Set (GLn n)}
    (hZ : IsZariskiClosedGL Z) : IsZariskiClosedGL ((fun g => g * b * g⁻¹ * b⁻¹) ⁻¹' Z) :=
  isZariskiClosedGL_preimage_poly hZ _
    (glPolyMulCoords
      (glPolyMulCoords (glPolyMulCoords MvPolynomial.X (glConstCoords b)) glInvVarCoords)
      (glConstCoords b⁻¹))
    fun g => eval_glPolyMulCoords _ _ (g * b * g⁻¹) b⁻¹ g
      (eval_glPolyMulCoords _ _ (g * b) g⁻¹ g
        (eval_glPolyMulCoords _ _ g b g (fun _ => by simp) (fun _ => by simp [glConstCoords]))
        (by rintro (p | p) <;> simp [glInvVarCoords, glCoords]))
      (fun _ => by simp [glConstCoords])

private lemma isIrred_two_arg {n : ℕ} {S T : Set (GLn n)}
    (hS : IsZariskiIrreducibleGL S) (hT : IsZariskiIrreducibleGL T)
    (op : GLn n → GLn n → GLn n)
    (hL : ∀ s Z, IsZariskiClosedGL Z → IsZariskiClosedGL ((fun t => op s t) ⁻¹' Z))
    (hR : ∀ t Z, IsZariskiClosedGL Z → IsZariskiClosedGL ((fun s => op s t) ⁻¹' Z)) :
    IsZariskiIrreducibleGL {q | ∃ s ∈ S, ∃ t ∈ T, q = op s t} := by
  rcases hS with ⟨⟨s₀, hs₀⟩, hSi⟩; rcases hT with ⟨⟨t₀, ht₀⟩, hTi⟩
  refine ⟨⟨op s₀ t₀, s₀, hs₀, t₀, ht₀, rfl⟩, fun Z₁ Z₂ hZ₁ hZ₂ hsub => ?_⟩
  let W₁ : Set (GLn n) := ⋂ t : T, (fun s => op s t.1) ⁻¹' Z₁
  let W₂ : Set (GLn n) := ⋂ t : T, (fun s => op s t.1) ⁻¹' Z₂
  have hW₁ : IsZariskiClosedGL W₁ := isZariskiClosedGL_iInter _ fun t => hR t.1 Z₁ hZ₁
  have hW₂ : IsZariskiClosedGL W₂ := isZariskiClosedGL_iInter _ fun t => hR t.1 Z₂ hZ₂
  have hSW : S ⊆ W₁ ∪ W₂ := fun s hs => by
    have hTsub : T ⊆ (fun t => op s t) ⁻¹' Z₁ ∪ (fun t => op s t) ⁻¹' Z₂ := fun t ht =>
      hsub ⟨s, hs, t, ht, rfl⟩
    rcases hTi _ _ (hL s Z₁ hZ₁) (hL s Z₂ hZ₂) hTsub with h1 | h2
    · exact Or.inl (mem_iInter.mpr fun t => h1 t.2)
    · exact Or.inr (mem_iInter.mpr fun t => h2 t.2)
  rcases hSi W₁ W₂ hW₁ hW₂ hSW with h1 | h2
  · left; rintro _ ⟨s, hs, t, ht, rfl⟩; exact mem_iInter.mp (h1 hs) ⟨t, ht⟩
  · right; rintro _ ⟨s, hs, t, ht, rfl⟩; exact mem_iInter.mp (h2 hs) ⟨t, ht⟩

private lemma isIrred_mul {n : ℕ} {S T : Set (GLn n)}
    (hS : IsZariskiIrreducibleGL S) (hT : IsZariskiIrreducibleGL T) :
    IsZariskiIrreducibleGL {q | ∃ s ∈ S, ∃ t ∈ T, q = s * t} :=
  isIrred_two_arg hS hT (· * ·) (fun s _ => isZariskiClosedGL_mul_left s)
    (fun t _ => isZariskiClosedGL_mul_right t)

private lemma isIrred_subgroup_closure {n : ℕ} {S : Set (GLn n)}
    (hF : ∃ (ι : Type*) (T : ι → Set (GLn n)),
      (∀ i, (1 : GLn n) ∈ T i ∧ (∀ g ∈ T i, g⁻¹ ∈ T i) ∧ IsZariskiIrreducibleGL (T i)) ∧
      S = ⋃ i, T i) :
    IsZariskiIrreducibleGL (Subgroup.closure S : Set (GLn n)) := by
  rcases hF with ⟨ι, T, hT, hSU⟩
  have hprod : ∀ L : List ι, IsZariskiIrreducibleGL
      (List.foldr (fun i acc => {q | ∃ s ∈ T i, ∃ t ∈ acc, q = s * t}) {(1 : GLn n)} L) := by
    intro L; induction L with
    | nil =>
      refine ⟨⟨1, rfl⟩, fun Z₁ Z₂ _ _ h => ?_⟩
      rcases h rfl with h1' | h2'
      · exact Or.inl fun _ hx => hx ▸ h1'
      · exact Or.inr fun _ hx => hx ▸ h2'
    | cons i L ih => exact isIrred_mul (hT i).2.2 ih
  let P : List ι → Set (GLn n) :=
    List.foldr (fun i acc => {q | ∃ s ∈ T i, ∃ t ∈ acc, q = s * t}) {(1 : GLn n)}
  have hP_one : ∀ L, (1 : GLn n) ∈ P L := fun L => by
    induction L with
    | nil => rfl
    | cons i L ih => exact ⟨1, (hT i).1, 1, ih, by simp⟩
  have hP_sub : ∀ L, P L ⊆ (Subgroup.closure S : Set (GLn n)) := fun L => by
    induction L with
    | nil => rintro _ rfl; exact Subgroup.one_mem _
    | cons i L ih =>
      rintro _ ⟨s, hs, t, ht, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (hSU ▸ mem_iUnion.mpr ⟨i, hs⟩)) (ih ht)
  have hP_mul : ∀ L₁ L₂ g₁ g₂, g₁ ∈ P L₁ → g₂ ∈ P L₂ → g₁ * g₂ ∈ P (L₁ ++ L₂) := by
    intro L₁; induction L₁ with
    | nil => intro L₂ g₁ g₂ hg₁ hg₂; rw [show g₁ = 1 from hg₁, one_mul]; exact hg₂
    | cons i L₁ ih =>
      rintro L₂ _ g₂ ⟨s, hs, t, ht, rfl⟩ hg₂
      exact ⟨s, hs, t * g₂, ih L₂ t g₂ ht hg₂, mul_assoc s t g₂⟩
  have hP_inv : ∀ L g, g ∈ P L → g⁻¹ ∈ P L.reverse := by
    intro L; induction L with
    | nil => intro g hg; simp [show g = 1 from hg, P]
    | cons i L ih =>
      rintro _ ⟨s, hs, t, ht, rfl⟩
      rw [_root_.mul_inv_rev, List.reverse_cons]
      exact hP_mul L.reverse [i] t⁻¹ s⁻¹ (ih t ht) ⟨s⁻¹, (hT i).2.1 s hs, 1, rfl, (mul_one _).symm⟩
  have hmem : ∀ g ∈ Subgroup.closure S, ∃ L, g ∈ P L := fun g hg => by
    refine Subgroup.closure_induction (fun x hx => ?_) ⟨[], rfl⟩
      (fun x y _ _ ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ => ⟨L₁ ++ L₂, hP_mul L₁ L₂ x y h₁ h₂⟩)
      (fun x _ ⟨L, hL⟩ => ⟨L.reverse, hP_inv L x hL⟩) hg
    rw [hSU, mem_iUnion] at hx; rcases hx with ⟨i, hi⟩
    exact ⟨[i], x, hi, 1, rfl, (mul_one x).symm⟩
  refine ⟨⟨1, Subgroup.one_mem _⟩, fun Z₁ Z₂ hZ₁ hZ₂ hsub => ?_⟩
  by_contra hnot; rw [not_or, Set.not_subset, Set.not_subset] at hnot
  rcases hnot with ⟨⟨g₁, hg₁, hn₁⟩, ⟨g₂, hg₂, hn₂⟩⟩
  rcases hmem g₁ hg₁ with ⟨L₁, hL₁⟩
  rcases hmem g₂ hg₂ with ⟨L₂, hL₂⟩
  have hg₁' : g₁ ∈ P (L₁ ++ L₂) := by simpa using hP_mul L₁ L₂ g₁ 1 hL₁ (hP_one L₂)
  have hg₂' : g₂ ∈ P (L₁ ++ L₂) := by simpa using hP_mul L₁ L₂ 1 g₂ (hP_one L₁) hL₂
  rcases (hprod (L₁ ++ L₂)).2 Z₁ Z₂ hZ₁ hZ₂ ((hP_sub _).trans hsub) with h1' | h2'
  · exact hn₁ (h1' hg₁')
  · exact hn₂ (h2' hg₂')

private lemma isIrred_commutator {n : ℕ} (B : Subgroup (GLn n))
    (hB : IsZariskiIrreducibleGL (B : Set (GLn n))) :
    IsZariskiIrreducibleGL ((⁅B, B⁆ : Subgroup (GLn n)) : Set (GLn n)) := by
  let C : Set (GLn n) := {q | ∃ x ∈ (B : Set (GLn n)), ∃ y ∈ (B : Set (GLn n)),
    q = x * y * x⁻¹ * y⁻¹}
  have hC_irred : IsZariskiIrreducibleGL C :=
    isIrred_two_arg hB hB (fun x y => x * y * x⁻¹ * y⁻¹)
      (fun x Z hZ => by
        have h1 : (fun y => x * y * x⁻¹ * y⁻¹) = (fun y => x * (y * x⁻¹ * y⁻¹ * x) * x⁻¹) := by
          ext y; group
        rw [h1]
        exact isZariskiClosedGL_comm_left x⁻¹
          (isZariskiClosedGL_mul_left x (isZariskiClosedGL_mul_right x⁻¹ hZ)))
      (fun y _ => isZariskiClosedGL_comm_left y)
  have hC1 : (1 : GLn n) ∈ C := ⟨1, B.one_mem, 1, B.one_mem, by group⟩
  have hCinv : ∀ g ∈ C, g⁻¹ ∈ C := by
    rintro _ ⟨x, hx, y, hy, rfl⟩; exact ⟨y, hy, x, hx, by group⟩
  have hcl : Subgroup.closure C = ⁅B, B⁆ := by
    rw [Subgroup.commutator_def]
    apply le_antisymm <;> apply Subgroup.closure_mono
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, hx, y, hy, by simp [commutatorElement_def]⟩
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, hx, y, hy, by simp [commutatorElement_def]⟩
  rw [← hcl]
  exact isIrred_subgroup_closure
    ⟨Unit, fun _ => C, fun _ => ⟨hC1, hCinv, hC_irred⟩, by ext; simp⟩

private lemma poly_eq_zero_of_forall_eval {p : Polynomial ℂ} (h : ∀ t : ℂ, p.eval t = 0) :
    p = 0 := by
  by_contra hp
  have hfin : (p.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have huniv : (univ : Set ℂ) ⊆ (p.roots.toFinset : Set ℂ) := fun t _ =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h t))
  exact Set.infinite_univ (hfin.subset huniv)

private lemma poly_eq_zero_of_forall_unit {p : Polynomial ℂ}
    (h : ∀ u : ℂˣ, p.eval (u : ℂ) = 0) : p = 0 := by
  by_contra hp
  have hfin : (insert (0 : ℂ) (p.roots.toFinset : Set ℂ)).Finite :=
    (Finset.finite_toSet _).insert 0
  have huniv : (univ : Set ℂ) ⊆ insert (0 : ℂ) (p.roots.toFinset : Set ℂ) := fun t _ => by
    by_cases ht : t = 0
    · exact Or.inl ht
    · exact Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h (Units.mk0 t ht))))
  exact Set.infinite_univ (hfin.subset huniv)

private lemma poly_eq_zero_of_forall_nat {p : Polynomial ℂ}
    (h : ∀ m : ℕ, p.eval (m : ℂ) = 0) : p = 0 := by
  by_contra hp
  have hinf : (Set.range (fun m : ℕ => (m : ℂ))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hsub : Set.range (fun m : ℕ => (m : ℂ)) ⊆ (p.roots.toFinset : Set ℂ) := by
    rintro _ ⟨m, rfl⟩; exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h m))
  exact hinf ((Finset.finite_toSet _).subset hsub)

private lemma isIrred_poly_curve {n : ℕ} (γ : ℂ → GLn n)
    (P : GLVars n → Polynomial ℂ)
    (hP : ∀ t v, (P v).eval t = glCoords (γ t) v) :
    IsZariskiIrreducibleGL (Set.range γ) := by
  refine ⟨⟨γ 0, 0, rfl⟩, fun Z₁ Z₂ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ hsub => ?_⟩
  subst hF₁; subst hF₂
  by_contra hnot; rw [not_or, Set.not_subset, Set.not_subset] at hnot
  rcases hnot with ⟨⟨_, ⟨t₁, rfl⟩, hn₁⟩, ⟨_, ⟨t₂, rfl⟩, hn₂⟩⟩
  simp only [mem_ofPred, not_forall] at hn₁ hn₂
  rcases hn₁ with ⟨f₁, hf₁, hn₁⟩; rcases hn₂ with ⟨f₂, hf₂, hn₂⟩
  let q₁ : Polynomial ℂ := MvPolynomial.aeval P f₁
  let q₂ : Polynomial ℂ := MvPolynomial.aeval P f₂
  have hev : ∀ (f : MvPolynomial (GLVars n) ℂ) (t : ℂ),
      (MvPolynomial.aeval P f).eval t = MvPolynomial.eval (glCoords (γ t)) f := fun f t => by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v hp => simp [hp, hP]
  have hmul : q₁ * q₂ = 0 := poly_eq_zero_of_forall_eval fun t => by
    rw [Polynomial.eval_mul, hev, hev]
    rcases hsub ⟨t, rfl⟩ with h1 | h2
    · simp [h1 f₁ hf₁]
    · simp [h2 f₂ hf₂]
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact hn₁ (by rw [← hev]; simp [q₁, h1])
  · exact hn₂ (by rw [← hev]; simp [q₂, h2])

private lemma isIrred_laurent_curve {n : ℕ} (γ : ℂˣ → GLn n)
    (P : GLVars n → Polynomial ℂ) (D : ℕ)
    (hP : ∀ (u : ℂˣ) v, (P v).eval (u : ℂ) = (u : ℂ) ^ D * glCoords (γ u) v) :
    IsZariskiIrreducibleGL (Set.range γ) := by
  refine ⟨⟨γ 1, 1, rfl⟩, fun Z₁ Z₂ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ hsub => ?_⟩
  subst hF₁; subst hF₂
  by_contra hnot; rw [not_or, Set.not_subset, Set.not_subset] at hnot
  rcases hnot with ⟨⟨_, ⟨u₁, rfl⟩, hn₁⟩, ⟨_, ⟨u₂, rfl⟩, hn₂⟩⟩
  simp only [mem_ofPred, not_forall] at hn₁ hn₂
  rcases hn₁ with ⟨f₁, hf₁, hn₁⟩; rcases hn₂ with ⟨f₂, hf₂, hn₂⟩
  have hrep : ∀ f : MvPolynomial (GLVars n) ℂ, ∃ (q : Polynomial ℂ) (K : ℕ),
      ∀ u : ℂˣ, q.eval (u : ℂ) = (u : ℂ) ^ K * MvPolynomial.eval (glCoords (γ u)) f := by
    intro f; induction f using MvPolynomial.induction_on with
    | C c => exact ⟨Polynomial.C c, 0, fun _ => by simp⟩
    | add p r hp hr =>
      rcases hp with ⟨qp, Kp, hqp⟩; rcases hr with ⟨qr, Kr, hqr⟩
      refine ⟨Polynomial.X ^ Kr * qp + Polynomial.X ^ Kp * qr, Kp + Kr, fun u => ?_⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        hqp, hqr, map_add, pow_add]; ring
    | mul_X p v hp =>
      rcases hp with ⟨qp, Kp, hqp⟩
      refine ⟨qp * P v, Kp + D, fun u => ?_⟩
      simp only [Polynomial.eval_mul, hqp, hP, map_mul, MvPolynomial.eval_X, pow_add]; ring
  rcases hrep f₁ with ⟨q₁, K₁, hq₁⟩; rcases hrep f₂ with ⟨q₂, K₂, hq₂⟩
  have hmul : q₁ * q₂ = 0 := poly_eq_zero_of_forall_unit fun u => by
    rw [Polynomial.eval_mul, hq₁, hq₂]
    rcases hsub ⟨u, rfl⟩ with h1 | h2
    · simp [h1 f₁ hf₁]
    · simp [h2 f₂ hf₂]
  rcases mul_eq_zero.mp hmul with h1 | h2
  · have := hq₁ u₁; rw [h1, Polynomial.eval_zero] at this
    exact hn₁ ((mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ u₁.ne_zero))
  · have := hq₂ u₂; rw [h2, Polynomial.eval_zero] at this
    exact hn₂ ((mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ u₂.ne_zero))

/-! ### 2. Self-contained Lie-Kolchin theorem for connected solvable subgroups of `GL_n(ℂ)` -/

private lemma gl_mulVec_inj {m : ℕ} (g : Matrix.GeneralLinearGroup (Fin m) ℂ) :
    Function.Injective (Matrix.mulVecLin g.1) :=
  fun u v h => by
    have := congrArg (g.inv *ᵥ ·) h
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using this

private lemma exists_common_eigenvector_comm {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (hpos : 0 < Module.finrank ℂ W)
    (S : Set (W →ₗ[ℂ] W)) (hcomm : ∀ f ∈ S, ∀ g ∈ S, f ∘ₗ g = g ∘ₗ f) :
    ∃ v : W, v ≠ 0 ∧ ∀ f ∈ S, ∃ μ : ℂ, f v = μ • v := by
  induction hd : Module.finrank ℂ W using Nat.strong_induction_on generalizing W with
  | h d ih =>
    by_cases hsc : ∀ f ∈ S, ∃ μ : ℂ, f = μ • LinearMap.id
    · have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      refine ⟨v, hv, fun f hf => ?_⟩
      rcases hsc f hf with ⟨μ, rfl⟩; exact ⟨μ, rfl⟩
    · push Not at hsc; rcases hsc with ⟨f₀, hf₀, hnotsc⟩
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue f₀
      let E : Submodule ℂ W := Module.End.eigenspace f₀ μ₀
      have hE_ne : E ≠ ⊥ := hμ₀
      have hE_pos : 0 < Module.finrank ℂ E :=
        by have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE_ne; exact Module.finrank_pos
      have hE_lt : Module.finrank ℂ E < d := by
        rw [← hd]
        refine lt_of_le_of_ne (Submodule.finrank_le E) fun heq => hnotsc μ₀ ?_
        have htop : E = ⊤ := Submodule.eq_top_of_finrank_eq heq
        ext w; have hw : w ∈ E := htop ▸ Submodule.mem_top
        simpa [E, Module.End.mem_eigenspace_iff] using hw
      have hE_inv : ∀ f ∈ S, ∀ w ∈ E, f w ∈ E := fun f hf w hw => by
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        have hc := LinearMap.congr_fun (hcomm f₀ hf₀ f hf) w
        simp only [LinearMap.comp_apply] at hc
        rw [hc, hw, map_smul]
      let S' : Set (E →ₗ[ℂ] E) :=
        {f' | ∃ (f : W →ₗ[ℂ] W) (hf : f ∈ S), f' = f.restrict (hE_inv f hf)}
      have hcomm' : ∀ f' ∈ S', ∀ g' ∈ S', f' ∘ₗ g' = g' ∘ₗ f' := by
        rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
        ext w; exact LinearMap.congr_fun (hcomm f hf g hg) w.1
      obtain ⟨⟨v, hvE⟩, hv0, hveig⟩ := ih _ hE_lt hE_pos S' hcomm' rfl
      refine ⟨v, fun h => hv0 (Subtype.ext h), fun f hf => ?_⟩
      obtain ⟨μ, hμ⟩ := hveig (f.restrict (hE_inv f hf)) ⟨f, hf, rfl⟩
      exact ⟨μ, congrArg Subtype.val hμ⟩

private lemma eigenspaces_direct {W : Type*} [AddCommGroup W] [Module ℂ W]
    {G : Type*} (act : G → W →ₗ[ℂ] W) :
    ∀ (s : Finset (G → ℂ)) (u : (G → ℂ) → W),
      (∀ χ ∈ s, ∀ g : G, act g (u χ) = χ g • u χ) →
      (∑ χ ∈ s, u χ) = 0 → ∀ χ ∈ s, u χ = 0 := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert χ₀ s hnot ih =>
    intro u heig hsum
    by_cases hu₀ : u χ₀ = 0
    · rw [Finset.sum_insert hnot, hu₀, zero_add] at hsum
      intro χ hχ
      rcases Finset.mem_insert.mp hχ with rfl | hχs
      · exact hu₀
      · exact ih u (fun c hc => heig c (Finset.mem_insert_of_mem hc)) hsum χ hχs
    · exfalso
      have hne_all : ∀ χ ∈ s, u χ = 0 := by
        by_contra hns; push Not at hns
        rcases hns with ⟨χ₁, hχ₁, hu₁⟩
        have hχ_ne : χ₁ ≠ χ₀ := fun h => hnot (h ▸ hχ₁)
        have hex : ∃ g : G, χ₁ g ≠ χ₀ g := by
          by_contra hall; push Not at hall; exact hχ_ne (funext hall)
        rcases hex with ⟨g, hgg⟩
        have h1 : act g (∑ χ ∈ insert χ₀ s, u χ) = 0 := by rw [hsum, map_zero]
        rw [map_sum, Finset.sum_insert hnot] at h1
        have h2 : χ₀ g • (∑ χ ∈ insert χ₀ s, u χ) = 0 := by rw [hsum, smul_zero]
        rw [Finset.sum_insert hnot, smul_add, Finset.smul_sum] at h2
        have hdiff := sub_eq_zero.mpr (h1.trans h2.symm)
        simp only [heig χ₀ (Finset.mem_insert_self _ _)] at hdiff
        have hsimp : ∑ χ ∈ s, (χ g - χ₀ g) • u χ = 0 := by
          have : (∑ x ∈ s, act g (u x)) - ∑ x ∈ s, χ₀ g • u x = 0 := by
            have h3 : (χ₀ g • u χ₀ + ∑ x ∈ s, act g (u x)) -
                (χ₀ g • u χ₀ + ∑ x ∈ s, χ₀ g • u x) = 0 := hdiff
            simpa [add_sub_add_left_eq_sub] using h3
          rw [← Finset.sum_sub_distrib] at this
          refine (Finset.sum_congr rfl (fun χ hχ => ?_)).trans this
          rw [heig χ (Finset.mem_insert_of_mem hχ), sub_smul]
        have hkill := ih (fun χ => (χ g - χ₀ g) • u χ)
          (fun χ hχ g' => by
            rw [map_smul, heig χ (Finset.mem_insert_of_mem hχ), smul_comm])
          hsimp χ₁ hχ₁
        exact hu₁ ((smul_eq_zero.mp hkill).resolve_left (sub_ne_zero.mpr hgg))
      rw [Finset.sum_insert hnot, Finset.sum_eq_zero hne_all, add_zero] at hsum
      exact hu₀ hsum

private def derSer {n : ℕ} (B : Subgroup (GLn n)) : ℕ → Subgroup (GLn n)
  | 0 => B
  | k + 1 => ⁅derSer B k, derSer B k⁆

private lemma derSer_comm {n : ℕ} (B : Subgroup (GLn n)) (j : ℕ) :
    derSer ⁅B, B⁆ j = derSer B (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [derSer, ih]

private lemma lie_kolchin_aux {n : ℕ} :
    ∀ (k : ℕ) (B : Subgroup (GLn n)),
      derSer B k = ⊥ →
      IsZariskiIrreducibleGL (B : Set (GLn n)) →
      ∀ (W : Submodule ℂ (Fin n → ℂ)), W ≠ ⊥ →
        (∀ b ∈ B, ∀ w ∈ W, Matrix.mulVecLin b.1 w ∈ W) →
        ∃ v ∈ W, v ≠ 0 ∧ ∀ b ∈ B, ∃ μ : ℂ, Matrix.mulVecLin b.1 v = μ • v := by
  classical
  intro k; induction k with
  | zero =>
    intro B hB _ W hW _
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    refine ⟨v, hvW, hv0, fun b hb => ?_⟩
    have hb1 : b = 1 := Subgroup.mem_bot.mp (hB ▸ hb)
    exact ⟨1, by simp [hb1]⟩
  | succ k ih =>
    intro B hBk hBirr W hW hWinv
    let Ssub : Set ℕ := {m | ∃ W₀ : Submodule ℂ (Fin n → ℂ),
      0 < m ∧ m = Module.finrank ℂ W₀ ∧ W₀ ≤ W ∧
      ∀ b ∈ B, ∀ w ∈ W₀, Matrix.mulVecLin b.1 w ∈ W₀}
    have hWpos : 0 < Module.finrank ℂ W :=
      by have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW; exact Module.finrank_pos
    have hSne : Ssub.Nonempty := ⟨Module.finrank ℂ W, W, hWpos, rfl, le_rfl, hWinv⟩
    let m₀ := Nat.find hSne
    obtain ⟨W₀, hm₀_pos, hm₀_eq, hW₀_le, hW₀_inv⟩ := Nat.find_spec hSne
    have hW₀_min : ∀ U : Submodule ℂ (Fin n → ℂ), U ≤ W₀ → U ≠ ⊥ →
        (∀ b ∈ B, ∀ w ∈ U, Matrix.mulVecLin b.1 w ∈ U) → U = W₀ := by
      intro U hU hUne hUinv
      have hUpos : 0 < Module.finrank ℂ U :=
        by have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hUne; exact Module.finrank_pos
      have hge : m₀ ≤ Module.finrank ℂ U :=
        Nat.find_min' hSne ⟨U, hUpos, rfl, hU.trans hW₀_le, hUinv⟩
      exact Submodule.eq_of_le_of_finrank_eq hU (le_antisymm (Submodule.finrank_mono hU)
        (hm₀_eq ▸ hge))
    let B' : Subgroup (GLn n) := ⁅B, B⁆
    have hB'k : derSer B' k = ⊥ := (derSer_comm B k).trans hBk
    have hB'irr : IsZariskiIrreducibleGL (B' : Set (GLn n)) := isIrred_commutator B hBirr
    have hB'_norm : ∀ b ∈ B, ∀ u ∈ B', b * u * b⁻¹ ∈ B' := fun b hb u hu => by
      have h1 := Subgroup.commutator_mem_commutator hb (Subgroup.commutator_le_self B hu)
      rw [commutatorElement_def] at h1
      have h2 := B'.mul_mem h1 hu
      rwa [mul_assoc (b * u * b⁻¹), inv_mul_cancel, mul_one] at h2
    have hB'_inv : ∀ u ∈ B', ∀ w ∈ W₀, Matrix.mulVecLin u.1 w ∈ W₀ :=
      fun u hu => hW₀_inv u (Subgroup.commutator_le_self B hu)
    let actB : B → (W₀ →ₗ[ℂ] W₀) := fun b =>
      (Matrix.mulVecLin b.1.1).restrict (hW₀_inv b.1 b.2)
    let actB' : B' → (W₀ →ₗ[ℂ] W₀) := fun u =>
      (Matrix.mulVecLin u.1.1).restrict (hB'_inv u.1 u.2)
    let wt : (B' → ℂ) → Submodule ℂ W₀ := fun χ =>
      { carrier := {w | ∀ u : B', actB' u w = χ u • w}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb u => by rw [map_add, ha u, hb u, smul_add]
        smul_mem' := fun c {a} ha u => by rw [map_smul, ha u, smul_comm] }
    have hW₀_ne : W₀ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hm₀_eq; omega
    obtain ⟨v₀, hv₀W, hv₀0, hv₀eig⟩ := ih B' hB'k hB'irr W₀ hW₀_ne hB'_inv
    choose χ₀ hχ₀ using fun u : B' => hv₀eig u.1 u.2
    have hv₀_wt : (⟨v₀, hv₀W⟩ : W₀) ∈ wt χ₀ := fun u => Subtype.ext (hχ₀ u)
    have hχ₀_ne : wt χ₀ ≠ ⊥ := fun h => by
      have : (⟨v₀, hv₀W⟩ : W₀) = 0 := (Submodule.mem_bot ℂ).mp (by rwa [← h])
      exact hv₀0 (congrArg Subtype.val this)
    let conjWt : B → (B' → ℂ) → (B' → ℂ) := fun b χ u =>
      χ ⟨b.1⁻¹ * u.1 * b.1, by simpa using hB'_norm b.1⁻¹ (B.inv_mem b.2) u.1 u.2⟩
    have hmap_wt : ∀ (b : B) (χ : B' → ℂ) (w : W₀), w ∈ wt χ → actB b w ∈ wt (conjWt b χ) := by
      intro b χ w hw u; apply Subtype.ext
      have h1 := congrArg Subtype.val (hw ⟨b.1⁻¹ * u.1 * b.1,
        by simpa using hB'_norm b.1⁻¹ (B.inv_mem b.2) u.1 u.2⟩)
      change (u.1.1 *ᵥ (b.1.1 *ᵥ w.1)) = conjWt b χ u • (b.1.1 *ᵥ w.1)
      have hmem : b.1⁻¹ * u.1 * b.1 ∈ B' := by simpa using hB'_norm b.1⁻¹ (B.inv_mem b.2) u.1 u.2
      have h2 : u.1.1 *ᵥ (b.1.1 *ᵥ w.1) = b.1.1 *ᵥ ((b.1⁻¹ * u.1 * b.1).1 *ᵥ w.1) := by
        simp [Matrix.mulVec_mulVec, ← mul_assoc]
      rw [h2]; change b.1.1 *ᵥ ((actB' ⟨b.1⁻¹ * u.1 * b.1, hmem⟩ w).1) = _
      rw [h1]; simp [Matrix.mulVec_smul, conjWt]
    let Active : Set (B' → ℂ) := {χ | wt χ ≠ ⊥}
    have hActive_fin : Active.Finite := by
      by_contra hinf
      obtain ⟨s, hsA, hscard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (m₀ + 1)
      have hex : ∀ χ : B' → ℂ, ∃ u : W₀, u ∈ wt χ ∧ (χ ∈ s → u ≠ 0) := fun χ => by
        by_cases hχ : χ ∈ s
        · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hsA hχ)
          exact ⟨u, hu, fun _ => hu0⟩
        · exact ⟨0, Submodule.zero_mem _, fun h => (hχ h).elim⟩
      choose u hu_wt hu_ne using hex
      have hli : LinearIndepOn ℂ u (s : Set (B' → ℂ)) := by
        rw [linearIndepOn_finset_iff]
        intro c hcsum χ hχ
        have h0 := eigenspaces_direct actB' s (fun χ' => c χ' • u χ')
          (fun χ' _ g => by rw [map_smul, hu_wt χ' g, smul_comm]) hcsum χ hχ
        exact (smul_eq_zero.mp h0).resolve_right (hu_ne χ hχ)
      have hle := hli.fintype_card_le_finrank
      have hfc : Fintype.card (s : Set (B' → ℂ)) = s.card := Fintype.card_coe s; rw [hfc, hscard, ← hm₀_eq] at hle
      omega
    let sA : Finset (B' → ℂ) := hActive_fin.toFinset
    let Zχ : (B' → ℂ) → Set (GLn n) := fun χ =>
      {g | ∀ (u : B') (i : Fin n), (u.1.1 *ᵥ (g.1 *ᵥ v₀)) i = χ u * (g.1 *ᵥ v₀) i}
    have hZχ_cl : ∀ χ, IsZariskiClosedGL (Zχ χ) := fun χ => by
      refine ⟨{f | ∃ (u : B') (i : Fin n), f =
        (∑ j : Fin n, MvPolynomial.C (u.1.1 i j) *
          (∑ l : Fin n, MvPolynomial.C (v₀ l) * MvPolynomial.X (Sum.inl (j, l)))) -
        MvPolynomial.C (χ u) *
          (∑ l : Fin n, MvPolynomial.C (v₀ l) * MvPolynomial.X (Sum.inl (i, l)))}, ?_⟩
      ext g; simp only [Zχ, mem_ofPred]
      refine ⟨?_, fun h u i => ?_⟩
      · rintro h _ ⟨u, i, rfl⟩
        simp only [map_sub, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, glCoords, Sum.elim_inl]
        have hi := h u i; simp only [Matrix.mulVec, dotProduct] at hi
        have hi' : (∑ j : Fin n, u.1.1 i j * ∑ l : Fin n, v₀ l * g.1 j l) =
            χ u * ∑ l : Fin n, v₀ l * g.1 i l := by simpa only [mul_comm (v₀ _)] using hi
        exact sub_eq_zero.mpr hi'
      · have hi := h _ ⟨u, i, rfl⟩
        simp only [map_sub, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, glCoords,
          Sum.elim_inl, sub_eq_zero] at hi
        simpa only [Matrix.mulVec, dotProduct, mul_comm (v₀ _)] using hi
    have hB_cov : (B : Set (GLn n)) ⊆ ⋃ χ ∈ sA, Zχ χ := fun b hb => by
      have hw := hmap_wt ⟨b, hb⟩ χ₀ ⟨v₀, hv₀W⟩ hv₀_wt
      have hne : wt (conjWt ⟨b, hb⟩ χ₀) ≠ ⊥ := fun h => by
        have h0 : actB ⟨b, hb⟩ ⟨v₀, hv₀W⟩ = 0 := (Submodule.mem_bot ℂ).mp (by rwa [← h])
        have hbv : Matrix.mulVecLin b.1 v₀ = 0 := congrArg Subtype.val h0
        exact hv₀0 ((gl_mulVec_inj b) (hbv.trans (map_zero _).symm))
      refine mem_biUnion (hActive_fin.mem_toFinset.mpr hne) fun u i => ?_
      exact congrFun (congrArg Subtype.val (hw u)) i
    have hex_single : ∀ (s : Finset (B' → ℂ)), (B : Set (GLn n)) ⊆ ⋃ χ ∈ s, Zχ χ →
        ∃ χ ∈ s, (B : Set (GLn n)) ⊆ Zχ χ := by
      intro s; induction s using Finset.induction_on with
      | empty => intro h; have h1 := h B.one_mem; simp at h1
      | @insert a s _ ihs =>
        intro h; simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at h
        rcases hBirr.2 _ _ (hZχ_cl a)
          (isZariskiClosedGL_biUnion_finset s Zχ fun c _ => hZχ_cl c) h with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · rcases ihs h2 with ⟨c, hc, hBc⟩
          exact ⟨c, Finset.mem_insert_of_mem hc, hBc⟩
    obtain ⟨χ₁, _, hBχ₁⟩ := hex_single sA hB_cov
    have hχ₁_eq : χ₁ = χ₀ := funext fun u => by
      obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := Function.ne_iff.mp hv₀0
      have h1 := hBχ₁ B.one_mem u i
      simp only [Units.val_one, Matrix.one_mulVec] at h1
      have h0 := congrFun (hχ₀ u) i
      change (u.1.1 *ᵥ v₀) i = χ₀ u * v₀ i at h0
      exact mul_right_cancel₀ hi (h1.symm.trans h0)
    rw [hχ₁_eq] at hBχ₁
    let U₀ : Submodule ℂ (Fin n → ℂ) := Submodule.map W₀.subtype (wt χ₀)
    have hU₀_le : U₀ ≤ W₀ := by rintro _ ⟨w, _, rfl⟩; exact w.2
    have hU₀_ne : U₀ ≠ ⊥ := fun h => by
      have : v₀ ∈ U₀ := ⟨⟨v₀, hv₀W⟩, hv₀_wt, rfl⟩
      exact hv₀0 ((Submodule.mem_bot ℂ).mp (by rwa [← h]))
    have hU₀_inv : ∀ b ∈ B, ∀ w ∈ U₀, Matrix.mulVecLin b.1 w ∈ U₀ := by
      rintro b hb _ ⟨w, hw, rfl⟩
      refine ⟨actB ⟨b, hb⟩ w, fun u => ?_, rfl⟩
      have hcj : conjWt ⟨b, hb⟩ χ₀ = χ₀ := funext fun u' => by
        obtain ⟨i, hi⟩ : ∃ i, (b.1 *ᵥ v₀) i ≠ 0 := by
          refine Function.ne_iff.mp fun h0 => hv₀0 ?_
          exact (gl_mulVec_inj b) (h0.trans (map_zero _).symm)
        have h1 := hBχ₁ hb u' i
        have h2 := congrFun (congrArg Subtype.val
          (hmap_wt ⟨b, hb⟩ χ₀ ⟨v₀, hv₀W⟩ hv₀_wt u')) i
        change (u'.1.1 *ᵥ (b.1 *ᵥ v₀)) i = conjWt ⟨b, hb⟩ χ₀ u' * (b.1 *ᵥ v₀) i at h2
        exact mul_right_cancel₀ hi (h2.symm.trans h1)
      simpa [hcj] using hmap_wt ⟨b, hb⟩ χ₀ w hw u
    have hU₀_eq : U₀ = W₀ := hW₀_min U₀ hU₀_le hU₀_ne hU₀_inv
    have hall_wt : ∀ w : W₀, ∀ u : B', actB' u w = χ₀ u • w := fun w => by
      have hw : w.1 ∈ U₀ := hU₀_eq.symm ▸ w.2
      rcases hw with ⟨w', hw', hval⟩
      have : w' = w := Subtype.ext hval
      exact this ▸ hw'
    let endAut : B →* (W₀ →ₗ[ℂ] W₀)ˣ :=
      { toFun := fun b =>
          { val := actB b
            inv := actB b⁻¹
            val_inv := by apply LinearMap.ext; intro w; apply Subtype.ext; change b.1.1 *ᵥ (b.1.inv *ᵥ w.1) = w.1; simp [Matrix.mulVec_mulVec]
            inv_val := by apply LinearMap.ext; intro w; apply Subtype.ext; change b.1.inv *ᵥ (b.1.1 *ᵥ w.1) = w.1; simp [Matrix.mulVec_mulVec] }
        map_one' := by ext w; simp [actB]
        map_mul' := fun a b => by ext w; simp [actB, Matrix.mulVec_mulVec] }
    have hdet_one : ∀ u : B', LinearMap.det (actB' u) = 1 := fun u => by
      have hu : u.1 ∈ ⁅B, B⁆ := u.2
      rw [Subgroup.commutator_def] at hu
      have hB'eq := Subgroup.commutator_def B B
      refine Subgroup.closure_induction
        (p := fun g _ => ∀ hg : g ∈ B', LinearMap.det (actB' ⟨g, hg⟩) = 1)
        (fun x hx hg' => ?_)
        (fun _ => by
          have : actB' ⟨1, B'.one_mem⟩ = LinearMap.id := by
            apply LinearMap.ext; intro w; apply Subtype.ext; simp [actB']
          exact this ▸ LinearMap.det_id)
        (fun x y hx hy ihx ihy hxy => by
          have hx' : x ∈ B' := by change x ∈ ⁅B, B⁆; rwa [hB'eq]
          have hy' : y ∈ B' := by change y ∈ ⁅B, B⁆; rwa [hB'eq]
          have hcomp : actB' ⟨x * y, hxy⟩ = actB' ⟨x, hx'⟩ ∘ₗ actB' ⟨y, hy'⟩ := by
            apply LinearMap.ext; intro w; apply Subtype.ext; simp [actB', Matrix.mulVec_mulVec]
          rw [hcomp, LinearMap.det_comp, ihx hx', ihy hy', mul_one])
        (fun x hx ihx hxi => by
          have hx' : x ∈ B' := by change x ∈ ⁅B, B⁆; rwa [hB'eq]
          have hcomp : actB' ⟨x, hx'⟩ ∘ₗ actB' ⟨x⁻¹, hxi⟩ = LinearMap.id := by
            apply LinearMap.ext; intro w; apply Subtype.ext; simp [actB', Matrix.mulVec_mulVec]
          have hd := congrArg LinearMap.det hcomp
          rw [LinearMap.det_comp, ihx hx', one_mul, LinearMap.det_id] at hd; exact hd)
        hu u.2
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      let ea := endAut ⟨a, ha⟩
      let eb := endAut ⟨b, hb⟩
      have heq : actB' ⟨_, hg'⟩ = (ea * eb * ea⁻¹ * eb⁻¹).1 := by
        apply LinearMap.ext; intro w; apply Subtype.ext
        simp [actB', ea, eb, endAut, actB, commutatorElement_def, Matrix.mulVec_mulVec, mul_assoc]
      have hda : LinearMap.det ea.1 * LinearMap.det (ea⁻¹).1 = 1 := by
        rw [← LinearMap.det_comp]; change LinearMap.det (ea * ea⁻¹).1 = 1; simp
      have hdb : LinearMap.det eb.1 * LinearMap.det (eb⁻¹).1 = 1 := by
        rw [← LinearMap.det_comp]; change LinearMap.det (eb * eb⁻¹).1 = 1; simp
      rw [heq]; simp only [Units.val_mul, Module.End.mul_eq_comp, LinearMap.det_comp]
      calc LinearMap.det ea.1 * LinearMap.det eb.1 * LinearMap.det (ea⁻¹).1 * LinearMap.det (eb⁻¹).1
          = (LinearMap.det ea.1 * LinearMap.det (ea⁻¹).1) * (LinearMap.det eb.1 * LinearMap.det (eb⁻¹).1) := by ring
        _ = 1 := by rw [hda, hdb, mul_one]
    have hpow_one : ∀ u : B', χ₀ u ^ m₀ = 1 := fun u => by
      have heq : actB' u = χ₀ u • LinearMap.id := by ext w; simp [hall_wt w u]
      have hd := hdet_one u
      rw [heq, LinearMap.det_smul, LinearMap.det_id, mul_one, ← hm₀_eq] at hd
      exact hd
    obtain ⟨i₀, hi₀⟩ : ∃ i, v₀ i ≠ 0 := Function.ne_iff.mp hv₀0
    let pRoot : Polynomial ℂ := Polynomial.X ^ m₀ - 1
    have hpRoot_ne : pRoot ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hm₀_pos 1
    let rts : Finset ℂ := pRoot.roots.toFinset
    let Rζ : ℂ → Set (GLn n) := fun ζ => {g | (g.1 *ᵥ v₀) i₀ = ζ * v₀ i₀}
    have hRζ_cl : ∀ ζ, IsZariskiClosedGL (Rζ ζ) := fun ζ => by
      refine ⟨{(∑ l : Fin n, MvPolynomial.C (v₀ l) * MvPolynomial.X (Sum.inl (i₀, l))) -
        MvPolynomial.C (ζ * v₀ i₀)}, ?_⟩
      ext g; simp [Rζ, glCoords, Matrix.mulVec, dotProduct, sub_eq_zero, mul_comm (v₀ _)]
    have hB'_cov : (B' : Set (GLn n)) ⊆ ⋃ ζ ∈ rts, Rζ ζ := fun u hu => by
      have hrt : χ₀ ⟨u, hu⟩ ∈ rts := Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hpRoot_ne).mpr (by simp [pRoot, hpow_one ⟨u, hu⟩]))
      refine mem_biUnion hrt ?_
      exact congrFun (hχ₀ ⟨u, hu⟩) i₀
    have hex_rt : ∀ (s : Finset ℂ), (B' : Set (GLn n)) ⊆ ⋃ ζ ∈ s, Rζ ζ →
        ∃ ζ ∈ s, (B' : Set (GLn n)) ⊆ Rζ ζ := by
      intro s; induction s using Finset.induction_on with
      | empty => intro h; have h1 := h B'.one_mem; simp at h1
      | @insert a s _ ihs =>
        intro h; simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at h
        rcases hB'irr.2 _ _ (hRζ_cl a)
          (isZariskiClosedGL_biUnion_finset s Rζ fun c _ => hRζ_cl c) h with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · rcases ihs h2 with ⟨c, hc, hBc⟩
          exact ⟨c, Finset.mem_insert_of_mem hc, hBc⟩
    obtain ⟨ζ₀, _, hB'ζ₀⟩ := hex_rt rts hB'_cov
    have hζ₀_one : ζ₀ = 1 := by
      have h1 := hB'ζ₀ B'.one_mem
      have h1' : v₀ i₀ = ζ₀ * v₀ i₀ := by simpa [Rζ] using h1
      exact mul_right_cancel₀ hi₀ (h1'.symm.trans (one_mul _).symm)
    rw [hζ₀_one] at hB'ζ₀
    have hχ₀_one : ∀ u : B', χ₀ u = 1 := fun u => by
      have h1 := hB'ζ₀ u.2; simp only [Rζ, one_mul] at h1
      have h2 : (u.1.1 *ᵥ v₀) i₀ = χ₀ u * v₀ i₀ := congrFun (hχ₀ u) i₀
      exact mul_right_cancel₀ hi₀ (h2.symm.trans (h1.trans (one_mul _).symm))
    have hB_comm : ∀ f ∈ Set.range actB, ∀ g ∈ Set.range actB, f ∘ₗ g = g ∘ₗ f := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      have hu : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ ∈ B' := by
        simpa [commutatorElement_def, mul_assoc] using
          Subgroup.commutator_mem_commutator a.2 b.2
      have hid : actB' ⟨_, hu⟩ = LinearMap.id := by
        ext w; simp [hall_wt w, hχ₀_one]
      ext w
      have h1 := congrArg Subtype.val (LinearMap.congr_fun hid (actB b (actB a w)))
      change (a.1 * b.1 * a.1⁻¹ * b.1⁻¹).1 *ᵥ (b.1.1 *ᵥ (a.1.1 *ᵥ w.1)) =
        b.1.1 *ᵥ (a.1.1 *ᵥ w.1) at h1
      exact congrFun (by simpa [actB, Matrix.mulVec_mulVec, mul_assoc] using h1) _
    obtain ⟨⟨v, hvW₀⟩, hv0, hveig⟩ :=
      exists_common_eigenvector_comm (hm₀_eq ▸ hm₀_pos) (Set.range actB) hB_comm
    refine ⟨v, hW₀_le hvW₀, fun h => hv0 (Subtype.ext h), fun b hb => ?_⟩
    obtain ⟨μ, hμ⟩ := hveig (actB ⟨b, hb⟩) ⟨⟨b, hb⟩, rfl⟩
    exact ⟨μ, congrArg Subtype.val hμ⟩

private lemma lie_kolchin {n : ℕ} (hn : 0 < n) (B : Subgroup (GLn n))
    (hBirr : IsZariskiIrreducibleGL (B : Set (GLn n))) (hBsolv : Group.IsSolvable B) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ b ∈ B, ∃ μ : ℂ, b.1 *ᵥ v = μ • v := by
  rcases hBsolv with ⟨k, hk⟩
  have hds : derSer B k = ⊥ := by
    have hmap : ∀ j, Subgroup.map B.subtype (derivedSeries B j) = derSer B j := by
      intro j; induction j with
      | zero =>
        ext g; simp [derSer, _root_.derivedSeries_zero]
      | succ j ih =>
        rw [_root_.derivedSeries_succ, derSer, ← ih, Subgroup.commutator_def,
          Subgroup.commutator_def, MonoidHom.map_closure]
        congr 1; ext g; constructor
        · rintro ⟨⟨_, hxB⟩, ⟨⟨a, haB⟩, ha, ⟨b, hbB⟩, hb, hab⟩, rfl⟩
          exact ⟨a, ⟨⟨a, haB⟩, ha, rfl⟩, b, ⟨⟨b, hbB⟩, hb, rfl⟩,
            by simpa [commutatorElement_def] using congrArg Subtype.val hab⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          let c : B := a * b * a⁻¹ * b⁻¹
          exact ⟨c, ⟨a, ha, b, hb, by rw [commutatorElement_def]⟩, by simp [c, commutatorElement_def]⟩
    rw [← hmap k, hk]; simp
  have htop : (⊤ : Submodule ℂ (Fin n → ℂ)) ≠ ⊥ := by
    intro h
    have hf : (0 : Fin n → ℂ) ≠ Pi.single ⟨0, hn⟩ 1 := fun e =>
      one_ne_zero (congrFun e ⟨0, hn⟩).symm
    have hm : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := h ▸ Submodule.mem_top
    exact hf ((Submodule.mem_bot ℂ).mp hm).symm
  obtain ⟨v, _, hv0, hveig⟩ := lie_kolchin_aux k B hds hBirr ⊤ htop (fun _ _ _ _ => trivial)
  exact ⟨v, hv0, hveig⟩

/-! ### 3. The group `G = SO₅(ℂ)` and its subgroup `H = SO₂(ℂ) × SO₃(ℂ)` -/

private def rev5 (i : Fin 5) : Fin 5 := ⟨4 - i.val, by omega⟩

@[simp] private lemma rev5_rev5 (i : Fin 5) : rev5 (rev5 i) = i := by
  ext; simp [rev5]; omega

private lemma rev5_involutive : Function.Involutive rev5 := rev5_rev5

private noncomputable def J5 : M5 := Matrix.of fun i j => if j = rev5 i then 1 else 0

private lemma J5_apply (i j : Fin 5) : J5 i j = if j = rev5 i then 1 else 0 := rfl

private lemma J5_mul (A : M5) (i j : Fin 5) : (J5 * A) i j = A (rev5 i) j := by
  simp [Matrix.mul_apply, J5_apply]

private lemma mul_J5 (A : M5) (i j : Fin 5) : (A * J5) i j = A i (rev5 j) := by
  rw [Matrix.mul_apply]
  have : ∀ x : Fin 5, A i x * J5 x j = if x = rev5 j then A i x else 0 := fun x => by
    simp only [J5_apply]
    by_cases h : j = rev5 x
    · subst h; simp
    · have h' : x ≠ rev5 j := fun hx => h (by subst hx; simp)
      simp [h, h']
  simp [this]

private lemma J5_mul_J5 : J5 * J5 = 1 := by
  ext i j; rw [J5_mul, J5_apply, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma J5_transpose : J5ᵀ = J5 := by
  ext i j; simp only [Matrix.transpose_apply, J5_apply]
  by_cases h : i = rev5 j
  · subst h; simp
  · have h' : j ≠ rev5 i := fun hj => h (by subst hj; simp)
    simp [h, h']

private noncomputable def bilin (u v : V5) : ℂ := ∑ i : Fin 5, u i * v (rev5 i)

private lemma bilin_comm (u v : V5) : bilin u v = bilin v u := by
  unfold bilin
  let σ : Equiv.Perm (Fin 5) := ⟨rev5, rev5, rev5_rev5, rev5_rev5⟩
  have h1 := Equiv.sum_comp σ (fun i => v i * u (rev5 i))
  rw [← h1]; refine Finset.sum_congr rfl fun i _ => ?_
  change u i * v (rev5 i) = v (rev5 i) * u (rev5 (rev5 i))
  rw [rev5_rev5, mul_comm]

private lemma bilin_add_left (u₁ u₂ v : V5) :
    bilin (u₁ + u₂) v = bilin u₁ v + bilin u₂ v := by
  simp [bilin, add_mul, Finset.sum_add_distrib]

private lemma bilin_add_right (u v₁ v₂ : V5) :
    bilin u (v₁ + v₂) = bilin u v₁ + bilin u v₂ := by
  rw [bilin_comm, bilin_add_left, bilin_comm v₁, bilin_comm v₂]

private lemma bilin_smul_left (c : ℂ) (u v : V5) : bilin (c • u) v = c * bilin u v := by
  simp [bilin, mul_assoc, Finset.mul_sum]

private lemma bilin_smul_right (c : ℂ) (u v : V5) : bilin u (c • v) = c * bilin u v := by
  rw [bilin_comm, bilin_smul_left, bilin_comm]

private lemma bilin_zero_left (v : V5) : bilin 0 v = 0 := by simp [bilin]
private lemma bilin_zero_right (u : V5) : bilin u 0 = 0 := by simp [bilin]

private lemma bilin_explicit (u v : V5) :
    bilin u v = u 0 * v 4 + u 1 * v 3 + u 2 * v 2 + u 3 * v 1 + u 4 * v 0 := by
  simp only [bilin, Fin.sum_univ_five]; rfl

private lemma quad_explicit (v : V5) :
    bilin v v = 2 * (v 0 * v 4 + v 1 * v 3) + v 2 ^ 2 := by
  rw [bilin_explicit]; ring

private def SO5 : Subgroup GL5 where
  carrier := {g | g.1ᵀ * J5 * g.1 = J5 ∧ g.1.det = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => ⟨by
    calc (a.1 * b.1)ᵀ * J5 * (a.1 * b.1)
        = b.1ᵀ * (a.1ᵀ * J5 * a.1) * b.1 := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = J5 := by rw [ha1, hb1],
    by simp [ha2, hb2]⟩
  inv_mem' := fun {a} ⟨ha1, ha2⟩ => ⟨by
    calc a.invᵀ * J5 * a.inv
        = a.invᵀ * (a.1ᵀ * J5 * a.1) * a.inv := by conv_lhs => rw [← ha1]
      _ = (a.1 * a.inv)ᵀ * J5 * (a.1 * a.inv) := by
          rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = J5 := by simp,
    by
      have h : (a.1 * a.inv).det = 1 := by simp
      rw [Matrix.det_mul, ha2, one_mul] at h; exact h⟩

private lemma SO5_inv_eq {g : GL5} (hg : g ∈ SO5) : g.inv = J5 * g.1ᵀ * J5 := by
  have hmul : (J5 * g.1ᵀ * J5) * g.1 = 1 := by
    calc (J5 * g.1ᵀ * J5) * g.1 = J5 * (g.1ᵀ * J5 * g.1) := by simp [Matrix.mul_assoc]
      _ = J5 * J5 := by rw [hg.1]
      _ = 1 := J5_mul_J5
  calc g.inv = ((J5 * g.1ᵀ * J5) * g.1) * g.inv := by rw [hmul, one_mul]
    _ = J5 * g.1ᵀ * J5 := by simp [Matrix.mul_assoc]

private lemma SO5_bilin {g : GL5} (hg : g ∈ SO5) (u v : V5) :
    bilin (g.1 *ᵥ u) (g.1 *ᵥ v) = bilin u v := by
  have h1 : ∀ a b : V5, bilin a b = a ⬝ᵥ (J5 *ᵥ b) := fun a b => by
    simp only [bilin, dotProduct, Matrix.mulVec, J5_apply]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_eq_single (rev5 i) (fun j _ hj => by simp [hj]) (by simp), if_pos rfl, one_mul]
  have h2 : ∀ a b : V5, (g.1 *ᵥ a) ⬝ᵥ (J5 *ᵥ (g.1 *ᵥ b)) = a ⬝ᵥ ((g.1ᵀ * J5 * g.1) *ᵥ b) := fun a b => by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, h1, h2, hg.1]

private lemma isZariskiClosed_SO5 : IsZariskiClosedGL (SO5 : Set GL5) := by
  let entry (i j : Fin 5) : MvPolynomial (GLVars 5) ℂ := MvPolynomial.X (Sum.inl (i, j))
  let pOrth (i j : Fin 5) : MvPolynomial (GLVars 5) ℂ :=
    (∑ k : Fin 5, entry k i * entry (rev5 k) j) - MvPolynomial.C (J5 i j)
  let pDet : MvPolynomial (GLVars 5) ℂ :=
    (Matrix.of entry).det - 1
  refine ⟨insert pDet (Set.range fun p : Fin 5 × Fin 5 => pOrth p.1 p.2), ?_⟩
  ext g
  have horth_entry : ∀ i j, (g.1ᵀ * J5 * g.1) i j = ∑ k : Fin 5, g.1 k i * g.1 (rev5 k) j := by
    intro i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, J5_mul]
  have hevDet : MvPolynomial.eval (glCoords g) pDet = g.1.det - 1 := by
    simp only [pDet, map_sub, map_one]
    congr 1
    have := RingHom.map_det (MvPolynomial.eval (glCoords g)) (Matrix.of entry)
    have hm : (Matrix.of entry).map (MvPolynomial.eval (glCoords g)) = g.1 := by
      ext i j; simp [entry, glCoords]
    rw [← hm]; simpa [RingHom.mapMatrix_apply] using this
  simp only [SetLike.mem_coe, SO5, Subgroup.mem_mk, mem_ofPred, mem_insert_iff, mem_range,
    forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff, hevDet, sub_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h2, fun p => ?_⟩, fun ⟨h2, h1⟩ => ⟨?_, h2⟩⟩
  · simp only [pOrth, map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      entry, glCoords, Sum.elim_inl, sub_eq_zero, ← horth_entry, h1]
  · ext i j
    have hp := h1 (i, j)
    simp only [pOrth, map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      entry, glCoords, Sum.elim_inl, sub_eq_zero, ← horth_entry] at hp
    exact hp

private def isHMat (A : M5) : Prop :=
  (∀ i : Fin 5, i ≠ 0 → A i 0 = 0) ∧ (∀ i : Fin 5, i ≠ 4 → A i 4 = 0)

private lemma H_row_zero {g : GL5} (hg : g ∈ SO5) (hH : isHMat g.1) :
    g.1 0 0 * g.1 4 4 = 1 ∧ g.1 0 0 ≠ 0 ∧ g.1 4 4 ≠ 0 ∧
    (∀ j : Fin 5, j ≠ 0 → g.1 0 j = 0) ∧ (∀ j : Fin 5, j ≠ 4 → g.1 4 j = 0) := by
  have hentry : ∀ i j : Fin 5, (∑ k : Fin 5, g.1 k i * g.1 (rev5 k) j) = J5 i j := fun i j => by
    rw [← hg.1, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, J5_mul]
  have h04 : g.1 0 0 * g.1 4 4 = 1 := by
    have h := hentry 0 4
    rw [Fin.sum_univ_five] at h
    simp only [hH.1 1 (by omega), hH.1 2 (by omega), hH.1 3 (by omega), hH.1 4 (by omega),
      zero_mul, add_zero] at h
    exact h
  have h00_ne : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one h04
  have h44_ne : g.1 4 4 ≠ 0 := right_ne_zero_of_mul_eq_one h04
  refine ⟨h04, h00_ne, h44_ne, fun j hj => ?_, fun j hj => ?_⟩
  · have h := hentry 4 j
    rw [Fin.sum_univ_five] at h
    simp only [hH.2 0 (by omega), hH.2 1 (by omega), hH.2 2 (by omega), hH.2 3 (by omega),
      zero_mul, zero_add] at h
    have hj5 : J5 4 j = 0 := by simp [J5_apply, rev5, hj]
    rw [hj5] at h; exact (mul_eq_zero.mp h).resolve_left h44_ne
  · have h := hentry 0 j
    rw [Fin.sum_univ_five] at h
    simp only [hH.1 1 (by omega), hH.1 2 (by omega), hH.1 3 (by omega), hH.1 4 (by omega),
      zero_mul, add_zero] at h
    have hj5 : J5 0 j = 0 := by simp [J5_apply, rev5, hj]
    rw [hj5] at h; exact (mul_eq_zero.mp h).resolve_left h00_ne

private def Hsub : Subgroup GL5 where
  carrier := {g | g ∈ SO5 ∧ isHMat g.1}
  one_mem' := ⟨SO5.one_mem, fun i hi => Matrix.one_apply_ne hi, fun i hi => Matrix.one_apply_ne hi⟩
  mul_mem' := fun {a b} ⟨haS, haH⟩ ⟨hbS, hbH⟩ => ⟨SO5.mul_mem haS hbS,
    fun i hi => by
      change (a.1 * b.1) i 0 = 0
      rw [Matrix.mul_apply, Finset.sum_eq_single 0
        (fun k _ hk => by simp [hbH.1 k hk]) (by simp), haH.1 i hi, zero_mul],
    fun i hi => by
      change (a.1 * b.1) i 4 = 0
      rw [Matrix.mul_apply, Finset.sum_eq_single 4
        (fun k _ hk => by simp [hbH.2 k hk]) (by simp), haH.2 i hi, zero_mul]⟩
  inv_mem' := fun {a} ⟨haS, haH⟩ => by
    obtain ⟨_, _, _, hr0, hr4⟩ := H_row_zero haS haH
    refine ⟨SO5.inv_mem haS, fun i hi => ?_, fun i hi => ?_⟩
    · change a.inv i 0 = 0
      rw [SO5_inv_eq haS, Matrix.mul_assoc, J5_mul, mul_J5, Matrix.transpose_apply]
      exact hr4 (rev5 i) fun h => hi (by have := congrArg rev5 h; rw [rev5_rev5] at this; exact this)
    · change a.inv i 4 = 0
      rw [SO5_inv_eq haS, Matrix.mul_assoc, J5_mul, mul_J5, Matrix.transpose_apply]
      exact hr0 (rev5 i) fun h => hi (by have := congrArg rev5 h; rw [rev5_rev5] at this; exact this)

private lemma Hsub_le_SO5 : Hsub ≤ SO5 := fun _ h => h.1

private lemma Hsub_mul_00 {a b : GL5} (_ha : a ∈ Hsub) (hb : b ∈ Hsub) :
    (a * b).1 0 0 = a.1 0 0 * b.1 0 0 := by
  change (a.1 * b.1) 0 0 = _
  rw [Matrix.mul_apply, Finset.sum_eq_single 0
    (fun k _ hk => by simp [hb.2.1 k hk]) (by simp)]

private lemma isZariskiClosed_Hsub : IsZariskiClosedGL (Hsub : Set GL5) := by
  have h1 : IsZariskiClosedGL {g : GL5 | isHMat g.1} := by
    refine ⟨{f | (∃ i : Fin 5, i ≠ 0 ∧ f = MvPolynomial.X (Sum.inl (i, 0))) ∨
                 (∃ i : Fin 5, i ≠ 4 ∧ f = MvPolynomial.X (Sum.inl (i, 4)))}, ?_⟩
    ext g; simp only [isHMat, mem_ofPred]
    refine ⟨fun ⟨h0, h4⟩ f hf => ?_, fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · rcases hf with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> simp [glCoords, h0, h4, hi]
    · simpa [glCoords] using h _ (Or.inl ⟨i, hi, rfl⟩)
    · simpa [glCoords] using h _ (Or.inr ⟨i, hi, rfl⟩)
  exact isZariskiClosedGL_inter isZariskiClosed_SO5 h1

/-! ### 4. Explicit root subgroups, torus, Bruhat generation, irreducibility, and `[H, H]` -/

private noncomputable def lieElem (i j : Fin 5) : M5 :=
  Matrix.single i j 1 - Matrix.single (rev5 j) (rev5 i) 1

private lemma lieElem_skew (i j : Fin 5) : (lieElem i j)ᵀ * J5 + J5 * lieElem i j = 0 := by
  ext a b
  rw [Matrix.add_apply, mul_J5, J5_mul, Matrix.transpose_apply, Matrix.zero_apply]
  simp only [lieElem, Matrix.sub_apply, Matrix.single_apply]
  have h1 : (rev5 b = i ∧ a = j) ↔ (rev5 a = rev5 j ∧ b = rev5 i) :=
    ⟨fun ⟨h, k⟩ => ⟨by rw [k], by rw [← h, rev5_rev5]⟩,
     fun ⟨h, k⟩ => ⟨by rw [k, rev5_rev5], rev5_involutive.injective h⟩⟩
  have h2 : (rev5 b = rev5 j ∧ a = rev5 i) ↔ (rev5 a = i ∧ b = j) :=
    ⟨fun ⟨h, k⟩ => ⟨by rw [k, rev5_rev5], rev5_involutive.injective h⟩,
     fun ⟨h, k⟩ => ⟨by rw [k], by rw [← h, rev5_rev5]⟩⟩
  have h1' : (i = rev5 b ∧ j = a) ↔ (rev5 j = rev5 a ∧ rev5 i = b) := by simpa [eq_comm] using h1
  have h2' : (rev5 j = rev5 b ∧ rev5 i = a) ↔ (i = rev5 a ∧ j = b) := by simpa [eq_comm] using h2
  rw [if_congr h1' rfl rfl, if_congr h2' rfl rfl]; ring

private noncomputable def exp2Mat (X : M5) (t : ℂ) : M5 :=
  1 + t • X + (t ^ 2 / 2) • (X ^ 2)

private lemma exp2Mat_mul {X : M5} (hX : X ^ 3 = 0) (s t : ℂ) :
    exp2Mat X s * exp2Mat X t = exp2Mat X (s + t) := by
  have hX3 : X * (X * X) = 0 := by simpa [pow_succ', sq, Matrix.mul_assoc] using hX
  have hX4 : X * (X * (X * X)) = 0 := by rw [hX3, mul_zero]
  have h1 : (1 : ℂ) = 1 := rfl
  calc exp2Mat X s * exp2Mat X t
      = 1 + (s + t) • X + ((s ^ 2 + 2 * s * t + t ^ 2) / 2) • (X * X) +
          ((s ^ 2 * t + s * t ^ 2) / 2) • (X * (X * X)) +
          (s ^ 2 * t ^ 2 / 4) • (X * (X * (X * X))) := by
        simp only [exp2Mat, sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one, Matrix.mul_assoc]
        ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    _ = exp2Mat X (s + t) := by
        rw [hX3, mul_zero, smul_zero, add_zero, smul_zero, add_zero,
          show (s ^ 2 + 2 * s * t + t ^ 2) / 2 = (s + t) ^ 2 / 2 by ring]
        simp only [exp2Mat, sq]

private lemma exp2Mat_orth {X : M5} (hX : X ^ 3 = 0) (hsk : Xᵀ * J5 + J5 * X = 0) (t : ℂ) :
    (exp2Mat X t)ᵀ * J5 * exp2Mat X t = J5 := by
  have hJ : Xᵀ * J5 = -(J5 * X) := eq_neg_of_add_eq_zero_left hsk
  have hJ2 : (X ^ 2)ᵀ * J5 = J5 * X ^ 2 := by
    calc (X ^ 2)ᵀ * J5 = Xᵀ * (Xᵀ * J5) := by simp [sq, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Xᵀ * -(J5 * X) := by rw [hJ]
      _ = -((Xᵀ * J5) * X) := by simp [Matrix.mul_assoc]
      _ = J5 * X ^ 2 := by rw [hJ]; simp [sq, Matrix.mul_assoc]
  have hL : (exp2Mat X t)ᵀ * J5 = J5 * exp2Mat X (-t) := by
    simp only [exp2Mat, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hJ, hJ2, neg_smul, smul_neg, Matrix.mul_neg, neg_sq]
  rw [hL, Matrix.mul_assoc, exp2Mat_mul hX, neg_add_cancel]
  simp [exp2Mat]

private noncomputable def mkExp2GL (X : M5) (hX : X ^ 3 = 0) (_hsk : Xᵀ * J5 + J5 * X = 0)
    (_hdet : ∀ t : ℂ, (exp2Mat X t).det = 1) (t : ℂ) : GL5 where
  val := exp2Mat X t
  inv := exp2Mat X (-t)
  val_inv := by rw [exp2Mat_mul hX, add_neg_cancel]; simp [exp2Mat]
  inv_val := by rw [exp2Mat_mul hX, neg_add_cancel]; simp [exp2Mat]

private lemma mkExp2GL_mem_SO5 (X : M5) (hX : X ^ 3 = 0) (hsk : Xᵀ * J5 + J5 * X = 0)
    (hdet : ∀ t : ℂ, (exp2Mat X t).det = 1) (t : ℂ) :
    mkExp2GL X hX hsk hdet t ∈ SO5 :=
  ⟨exp2Mat_orth hX hsk t, hdet t⟩

private lemma mkExp2GL_irred (X : M5) (hX : X ^ 3 = 0) (hsk : Xᵀ * J5 + J5 * X = 0)
    (hdet : ∀ t : ℂ, (exp2Mat X t).det = 1) :
    IsZariskiIrreducibleGL (Set.range (mkExp2GL X hX hsk hdet)) := by
  let poly (s : ℂ) (i j : Fin 5) : Polynomial ℂ :=
    Polynomial.C ((1 : M5) i j) + Polynomial.C (s * X i j) * Polynomial.X +
      Polynomial.C (s ^ 2 / 2 * (X ^ 2) i j) * Polynomial.X ^ 2
  refine isIrred_poly_curve _ (Sum.elim (fun p => poly 1 p.1 p.2) (fun p => poly (-1) p.1 p.2)) ?_
  rintro t (⟨i, j⟩ | ⟨i, j⟩) <;>
    simp [poly, glCoords, mkExp2GL, exp2Mat] <;> ring

private lemma det_ut {A : M5} (h : A.BlockTriangular id) (hd : ∀ i, A i i = 1) : A.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular h]; simp [hd]

private lemma det_lt {A : M5} (h : ∀ i j : Fin 5, i < j → A i j = 0) (hd : ∀ i, A i i = 1) :
    A.det = 1 := by
  have hut : Aᵀ.BlockTriangular id := fun i j hij => h j i hij
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hut]; simp [hd]

private noncomputable def rootPairs : Fin 8 → Fin 5 × Fin 5
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (0, 3)
  | 3 => (3, 0)
  | 4 => (0, 2)
  | 5 => (2, 0)
  | 6 => (1, 2)
  | 7 => (2, 1)

private lemma lieElem_sq_apply (r : Fin 8) :
    (lieElem (rootPairs r).1 (rootPairs r).2) ^ 2 =
      match r with
      | 4 => -Matrix.single 0 4 1
      | 5 => -Matrix.single 4 0 1
      | 6 => -Matrix.single 1 3 1
      | 7 => -Matrix.single 3 1 1
      | _ => 0 := by
  have sm : ∀ (a b c d : Fin 5), Matrix.single a b (1 : ℂ) * Matrix.single c d 1 =
      if b = c then Matrix.single a d 1 else 0 := fun a b c d => by
    by_cases h : b = c
    · subst h; simp [Matrix.single_mul_single_same]
    · simp only [h, ↓reduceIte]; ext x y; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ => by by_cases h1 : b = k <;> by_cases h2 : c = k <;> simp [h1, h2]; exact (h (h1.trans h2.symm)).elim
  rcases fin8_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sq, rootPairs, lieElem, rev5, sub_mul, mul_sub, sm]

private lemma rootPairs_cube_zero (r : Fin 8) :
    (lieElem (rootPairs r).1 (rootPairs r).2) ^ 3 = 0 := by
  have sm : ∀ (a b c d : Fin 5), Matrix.single a b (1 : ℂ) * Matrix.single c d 1 =
      if b = c then Matrix.single a d 1 else 0 := fun a b c d => by
    by_cases h : b = c
    · subst h; simp [Matrix.single_mul_single_same]
    · simp only [h, ↓reduceIte]; ext x y; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ => by by_cases h1 : b = k <;> by_cases h2 : c = k <;> simp [h1, h2]; exact (h (h1.trans h2.symm)).elim
  rw [pow_succ, lieElem_sq_apply]
  rcases fin8_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rootPairs, lieElem, rev5, mul_sub, sm]

private lemma single_ut {p q a b : Fin 5} (hp : p.1 < q.1) (h : b.1 ≤ a.1) :
    Matrix.single p q (1 : ℂ) a b = 0 := by
  rw [Matrix.single_apply, if_neg]; rintro ⟨rfl, rfl⟩; omega

private lemma single_lt {p q a b : Fin 5} (hp : q.1 < p.1) (h : a.1 ≤ b.1) :
    Matrix.single p q (1 : ℂ) a b = 0 := by
  rw [Matrix.single_apply, if_neg]; rintro ⟨rfl, rfl⟩; omega

private lemma rootU_ut_det (r : Fin 8) (t : ℂ)
    (hr : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6) :
    (exp2Mat (lieElem (rootPairs r).1 (rootPairs r).2) t).det = 1 := by
  have h1 : ∀ a b : Fin 5, b.1 < a.1 → (1 : M5) a b = 0 := fun a b h =>
    Matrix.one_apply_ne (fun e => by rw [e] at h; omega)
  have hsq := lieElem_sq_apply r
  rcases hr with rfl | rfl | rfl | rfl <;>
    refine det_ut (fun a b h => by
      have hb : b.1 ≤ a.1 := Nat.le_of_lt h
      rw [exp2Mat, hsq]
      simp only [rootPairs, lieElem, rev5, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul, h1 a b h]
      repeat rw [single_ut (by norm_num) hb]
      simp only [mul_zero, sub_zero, neg_zero, add_zero])
    (fun a => by
      have hb : a.1 ≤ a.1 := Nat.le_refl _
      rw [exp2Mat, hsq]
      simp only [rootPairs, lieElem, rev5, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul, Matrix.one_apply_eq]
      repeat rw [single_ut (by norm_num) hb]
      simp only [mul_zero, sub_zero, neg_zero, add_zero])

private lemma rootU_lt_det (r : Fin 8) (t : ℂ)
    (hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) :
    (exp2Mat (lieElem (rootPairs r).1 (rootPairs r).2) t).det = 1 := by
  have h1 : ∀ a b : Fin 5, a.1 < b.1 → (1 : M5) a b = 0 := fun a b h =>
    Matrix.one_apply_ne (fun e => by rw [e] at h; omega)
  have hsq := lieElem_sq_apply r
  rcases hr with rfl | rfl | rfl | rfl <;>
    refine det_lt (fun a b h => by
      have hb : a.1 ≤ b.1 := Nat.le_of_lt h
      rw [exp2Mat, hsq]
      simp only [rootPairs, lieElem, rev5, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul, h1 a b h]
      repeat rw [single_lt (by norm_num) hb]
      simp only [mul_zero, sub_zero, neg_zero, add_zero])
    (fun a => by
      have hb : a.1 ≤ a.1 := Nat.le_refl _
      rw [exp2Mat, hsq]
      simp only [rootPairs, lieElem, rev5, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul, Matrix.one_apply_eq]
      repeat rw [single_lt (by norm_num) hb]
      simp only [mul_zero, sub_zero, neg_zero, add_zero])

private lemma rootPairs_det_one (r : Fin 8) (t : ℂ) :
    (exp2Mat (lieElem (rootPairs r).1 (rootPairs r).2) t).det = 1 := by
  rcases fin8_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootU_ut_det 0 t (by simp)
  · exact rootU_lt_det 1 t (by simp)
  · exact rootU_ut_det 2 t (by simp)
  · exact rootU_lt_det 3 t (by simp)
  · exact rootU_ut_det 4 t (by simp)
  · exact rootU_lt_det 5 t (by simp)
  · exact rootU_ut_det 6 t (by simp)
  · exact rootU_lt_det 7 t (by simp)

private noncomputable def rootU (r : Fin 8) (t : ℂ) : GL5 :=
  mkExp2GL (lieElem (rootPairs r).1 (rootPairs r).2)
    (rootPairs_cube_zero r) (lieElem_skew _ _) (rootPairs_det_one r) t

private lemma rootU_mem_SO5 (r : Fin 8) (t : ℂ) : rootU r t ∈ SO5 :=
  mkExp2GL_mem_SO5 _ (rootPairs_cube_zero r) (lieElem_skew _ _) (rootPairs_det_one r) t

private lemma rootU_zero (r : Fin 8) : rootU r 0 = 1 := by
  ext a b; simp [rootU, mkExp2GL, exp2Mat]

private lemma rootU_mul (r : Fin 8) (s t : ℂ) : rootU r s * rootU r t = rootU r (s + t) := by
  apply Units.ext; exact exp2Mat_mul (rootPairs_cube_zero r) s t

private lemma rootU_inv (r : Fin 8) (t : ℂ) : (rootU r t)⁻¹ = rootU r (-t) := by
  apply Units.ext; rfl

private lemma rootU_irred (r : Fin 8) : IsZariskiIrreducibleGL (Set.range (rootU r)) :=
  mkExp2GL_irred _ (rootPairs_cube_zero r) (lieElem_skew _ _) (rootPairs_det_one r)

private lemma rootU_val (r : Fin 8) (t : ℂ) :
    (rootU r t).1 = exp2Mat (lieElem (rootPairs r).1 (rootPairs r).2) t := rfl

private lemma rootU6_mem_H (t : ℂ) : rootU 6 t ∈ Hsub := by
  have hsq := lieElem_sq_apply 6
  refine ⟨rootU_mem_SO5 6 t, fun i hi => ?_, fun i hi => ?_⟩ <;>
    (rw [rootU_val, exp2Mat, hsq]; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [rootPairs, lieElem, rev5])

private lemma rootU7_mem_H (t : ℂ) : rootU 7 t ∈ Hsub := by
  have hsq := lieElem_sq_apply 7
  refine ⟨rootU_mem_SO5 7 t, fun i hi => ?_, fun i hi => ?_⟩ <;>
    (rw [rootU_val, exp2Mat, hsq]; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [rootPairs, lieElem, rev5])

private noncomputable def torus (a b : ℂˣ) : GL5 where
  val := Matrix.diagonal ![(a : ℂ), (b : ℂ), 1, ((b⁻¹ : ℂˣ) : ℂ), ((a⁻¹ : ℂˣ) : ℂ)]
  inv := Matrix.diagonal ![((a⁻¹ : ℂˣ) : ℂ), ((b⁻¹ : ℂˣ) : ℂ), 1, (b : ℂ), (a : ℂ)]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma torus_mem_SO5 (a b : ℂˣ) : torus a b ∈ SO5 := by
  refine ⟨?_, ?_⟩
  · let d : Fin 5 → ℂ := ![a.1, b.1, 1, (b⁻¹ : ℂˣ).1, (a⁻¹ : ℂˣ).1]
    change (Matrix.diagonal d)ᵀ * J5 * Matrix.diagonal d = J5
    rw [Matrix.diagonal_transpose, Matrix.mul_assoc]; ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, J5_apply]
    by_cases h : j = rev5 i
    · subst h; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [d, rev5]
    · simp [h]
  · simp only [torus, Matrix.det_diagonal, Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_inv_eq_inv_val]
    field_simp [a.ne_zero, b.ne_zero]

private lemma torus_mem_H (a b : ℂˣ) : torus a b ∈ Hsub :=
  ⟨torus_mem_SO5 a b,
   fun i hi => by rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp_all [torus],
   fun i hi => by rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp_all [torus]⟩

private noncomputable def K3 : Subgroup GL5 :=
  Subgroup.closure (Set.range (rootU 6) ∪ Set.range (rootU 7))

private noncomputable def K5 : Subgroup GL5 :=
  Subgroup.closure (⋃ r : Fin 8, Set.range (rootU r))

private lemma K3_le_K5 : K3 ≤ K5 :=
  Subgroup.closure_mono fun _ h => h.elim (fun hx => mem_iUnion.mpr ⟨6, hx⟩)
    (fun hx => mem_iUnion.mpr ⟨7, hx⟩)

private lemma rootU_mem_K5 (r : Fin 8) (t : ℂ) : rootU r t ∈ K5 :=
  Subgroup.subset_closure (mem_iUnion.mpr ⟨r, t, rfl⟩)

private lemma rootU6_mem_K3 (t : ℂ) : rootU 6 t ∈ K3 :=
  Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)

private lemma rootU7_mem_K3 (t : ℂ) : rootU 7 t ∈ K3 :=
  Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)

private lemma K3_irred : IsZariskiIrreducibleGL (K3 : Set GL5) :=
  isIrred_subgroup_closure
    ⟨Bool, fun b => if b then Set.range (rootU 6) else Set.range (rootU 7),
     fun b => by
       cases b <;> refine ⟨⟨0, rootU_zero _⟩, ?_, rootU_irred _⟩ <;>
         (rintro _ ⟨t, rfl⟩; exact ⟨-t, (rootU_inv _ t).symm⟩),
     by ext x; simp [Bool.exists_bool, or_comm]⟩

private lemma K5_irred : IsZariskiIrreducibleGL (K5 : Set GL5) :=
  isIrred_subgroup_closure
    ⟨Fin 8, fun r => Set.range (rootU r),
     fun r => ⟨⟨0, rootU_zero r⟩, by rintro _ ⟨t, rfl⟩; exact ⟨-t, (rootU_inv r t).symm⟩,
       rootU_irred r⟩, rfl⟩

private lemma rootU_mv (r : Fin 8) (t : ℂ) (v : V5) :
    (rootU r t).1 *ᵥ v = match r with
      | 0 => ![v 0 + t * v 1, v 1, v 2, v 3 - t * v 4, v 4]
      | 1 => ![v 0, v 1 + t * v 0, v 2, v 3, v 4 - t * v 3]
      | 2 => ![v 0 + t * v 3, v 1 - t * v 4, v 2, v 3, v 4]
      | 3 => ![v 0, v 1, v 2, v 3 + t * v 0, v 4 - t * v 1]
      | 4 => ![v 0 + t * v 2 - t ^ 2 / 2 * v 4, v 1, v 2 - t * v 4, v 3, v 4]
      | 5 => ![v 0, v 1, v 2 + t * v 0, v 3, v 4 - t * v 2 - t ^ 2 / 2 * v 0]
      | 6 => ![v 0, v 1 + t * v 2 - t ^ 2 / 2 * v 3, v 2 - t * v 3, v 3, v 4]
      | 7 => ![v 0, v 1, v 2 + t * v 1, v 3 - t * v 2 - t ^ 2 / 2 * v 1, v 4] := by
  have hsmv : ∀ (p q a : Fin 5), (Matrix.single p q (1 : ℂ) *ᵥ v) a = if a = p then v q else 0 :=
    fun p q a => by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single q
        (fun k hk => by rw [Matrix.single_apply, if_neg (fun h => hk h.2.symm), zero_mul])]
      by_cases h : a = p
      · subst h; rw [Matrix.single_apply, if_pos ⟨rfl, rfl⟩, one_mul, if_pos rfl]
      · rw [Matrix.single_apply, if_neg (fun e => h e.1.symm), zero_mul, if_neg h]
  have hs0 : ∀ (p q a : Fin 5),
      ((1 + t • (Matrix.single p q (1 : ℂ) - Matrix.single (rev5 q) (rev5 p) 1)) *ᵥ v) a =
        v a + t * ((if a = p then v q else 0) - (if a = rev5 q then v (rev5 p) else 0)) :=
    fun p q a => by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hsmv]
  have hs2 : ∀ (p q c d a : Fin 5),
      ((1 + t • (Matrix.single p q (1 : ℂ) - Matrix.single (rev5 q) (rev5 p) 1) +
        (t ^ 2 / 2) • (-Matrix.single c d (1 : ℂ))) *ᵥ v) a =
        v a + t * ((if a = p then v q else 0) - (if a = rev5 q then v (rev5 p) else 0)) -
          t ^ 2 / 2 * (if a = c then v d else 0) :=
    fun p q c d a => by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec,
        Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul,
        hsmv]; ring
  have hsq := lieElem_sq_apply r
  ext a; rw [rootU_val, exp2Mat, hsq]
  rcases fin8_eq r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [smul_zero, add_zero, rootPairs, lieElem]; rw [hs0]; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> (simp [rev5]; try ring)
  · simp only [smul_zero, add_zero, rootPairs, lieElem]; rw [hs0]; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> (simp [rev5]; try ring)
  · simp only [smul_zero, add_zero, rootPairs, lieElem]; rw [hs0]; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> (simp [rev5]; try ring)
  · simp only [smul_zero, add_zero, rootPairs, lieElem]; rw [hs0]; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> (simp [rev5]; try ring)
  · simp only [rootPairs, lieElem]; rw [hs2]; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> (simp [rev5]; try ring)
  · simp only [rootPairs, lieElem]; rw [hs2]; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> (simp [rev5]; try ring)
  · simp only [rootPairs, lieElem]; rw [hs2]; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> (simp [rev5]; try ring)
  · simp only [rootPairs, lieElem]; rw [hs2]; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> (simp [rev5]; try ring)

private lemma eq_of_forall_mulVec {A B : M5} (h : ∀ v : V5, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single j 1)) i

private lemma short_pair_45 (c : ℂˣ) :
    rootU 5 (-(1 - (c : ℂ)) / (c : ℂ)) * rootU 4 (-2) *
      rootU 5 (-((c : ℂ) - 1)) * rootU 4 (2 / (c : ℂ)) = torus (c ^ 2) 1 := by
  have hc : (c : ℂ) ≠ 0 := c.ne_zero
  apply Units.ext; refine eq_of_forall_mulVec fun v => ?_
  let w : V5 := ![v 0 + 2 / (c : ℂ) * v 2 - 2 / (c : ℂ) ^ 2 * v 4, v 1,
    -((c : ℂ) - 1) * v 0 + (2 - (c : ℂ)) / (c : ℂ) * v 2 - 2 / (c : ℂ) ^ 2 * v 4, v 3,
    -(((c : ℂ) - 1) ^ 2 / 2) * v 0 + ((c : ℂ) - 1) / (c : ℂ) * v 2 + 1 / (c : ℂ) ^ 2 * v 4]
  have hw : (rootU 5 (-((c : ℂ) - 1))).1 *ᵥ ((rootU 4 (2 / (c : ℂ))).1 *ᵥ v) = w := by
    rw [rootU_mv, rootU_mv]; ext a
    rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue];
       try (field_simp [hc]; try ring))
  have hw2 : (rootU 5 (-(1 - (c : ℂ)) / (c : ℂ))).1 *ᵥ ((rootU 4 (-2)).1 *ᵥ w) =
      ![(c : ℂ) ^ 2 * v 0, v 1, v 2, v 3, ((c : ℂ) ^ 2)⁻¹ * v 4] := by
    rw [rootU_mv, rootU_mv]; ext a
    rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue];
       try (field_simp [hc]; try ring))
  change ((rootU 5 _).1 * (rootU 4 _).1 * (rootU 5 _).1 * (rootU 4 _).1) *ᵥ v = _
  simp only [← Matrix.mulVec_mulVec]; rw [hw, hw2]
  ext a; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;>
    simp [torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]

private lemma short_pair_67 (c : ℂˣ) :
    rootU 7 (-(1 - (c : ℂ)) / (c : ℂ)) * rootU 6 (-2) *
      rootU 7 (-((c : ℂ) - 1)) * rootU 6 (2 / (c : ℂ)) = torus 1 (c ^ 2) := by
  have hc : (c : ℂ) ≠ 0 := c.ne_zero
  apply Units.ext; refine eq_of_forall_mulVec fun v => ?_
  let w : V5 := ![v 0, v 1 + 2 / (c : ℂ) * v 2 - 2 / (c : ℂ) ^ 2 * v 3,
    -((c : ℂ) - 1) * v 1 + (2 - (c : ℂ)) / (c : ℂ) * v 2 - 2 / (c : ℂ) ^ 2 * v 3,
    -(((c : ℂ) - 1) ^ 2 / 2) * v 1 + ((c : ℂ) - 1) / (c : ℂ) * v 2 + 1 / (c : ℂ) ^ 2 * v 3, v 4]
  have hw : (rootU 7 (-((c : ℂ) - 1))).1 *ᵥ ((rootU 6 (2 / (c : ℂ))).1 *ᵥ v) = w := by
    rw [rootU_mv, rootU_mv]; ext a
    rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue];
       try (field_simp [hc]; try ring))
  have hw2 : (rootU 7 (-(1 - (c : ℂ)) / (c : ℂ))).1 *ᵥ ((rootU 6 (-2)).1 *ᵥ w) =
      ![v 0, (c : ℂ) ^ 2 * v 1, v 2, ((c : ℂ) ^ 2)⁻¹ * v 3, v 4] := by
    rw [rootU_mv, rootU_mv]; ext a
    rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue];
       try (field_simp [hc]; try ring))
  change ((rootU 7 _).1 * (rootU 6 _).1 * (rootU 7 _).1 * (rootU 6 _).1) *ᵥ v = _
  simp only [← Matrix.mulVec_mulVec]; rw [hw, hw2]
  ext a; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;>
    simp [torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]

private lemma exists_unit_sq (b : ℂˣ) : ∃ c : ℂˣ, c ^ 2 = b := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (b : ℂ)
  have hz0 : z ≠ 0 := fun h => b.ne_zero (by simp [hz, h])
  exact ⟨Units.mk0 z hz0, Units.ext (by change z ^ 2 = (b : ℂ); rw [sq, ← hz])⟩

private lemma torus_1_mem_K3 (b : ℂˣ) : torus 1 b ∈ K3 := by
  obtain ⟨c, rfl⟩ := exists_unit_sq b
  have heq : rootU 7 (-(1 - (c : ℂ)) / (c : ℂ)) * rootU 6 (-2) *
      rootU 7 (-((c : ℂ) - 1)) * rootU 6 (2 / (c : ℂ)) = torus 1 (c ^ 2) := short_pair_67 c
  rw [← heq]
  exact K3.mul_mem (K3.mul_mem (K3.mul_mem (rootU7_mem_K3 _) (rootU6_mem_K3 _))
    (rootU7_mem_K3 _)) (rootU6_mem_K3 _)

private lemma torus_mem_K5 (a b : ℂˣ) : torus a b ∈ K5 := by
  have hmul : torus a b = torus a 1 * torus 1 b := by
    apply Units.ext; change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp
  rw [hmul]; refine K5.mul_mem ?_ (K3_le_K5 (torus_1_mem_K3 b))
  obtain ⟨c, rfl⟩ := exists_unit_sq a
  have heq : rootU 5 (-(1 - (c : ℂ)) / (c : ℂ)) * rootU 4 (-2) *
      rootU 5 (-((c : ℂ) - 1)) * rootU 4 (2 / (c : ℂ)) = torus (c ^ 2) 1 := short_pair_45 c
  rw [← heq]
  exact K5.mul_mem (K5.mul_mem (K5.mul_mem (rootU_mem_K5 5 _) (rootU_mem_K5 4 _))
    (rootU_mem_K5 5 _)) (rootU_mem_K5 4 _)

private noncomputable def stdBasis (i : Fin 5) : V5 := Pi.single i 1

private lemma mat_eq_rootU6 (A : M5)
    (hc0 : ∀ i : Fin 5, i ≠ 0 → A i 0 = 0) (hc4 : ∀ i : Fin 5, i ≠ 4 → A i 4 = 0)
    (hr0 : ∀ j : Fin 5, j ≠ 0 → A 0 j = 0) (hr4 : ∀ j : Fin 5, j ≠ 4 → A 4 j = 0)
    (h00 : A 0 0 = 1) (h44 : A 4 4 = 1)
    (hcol1 : ∀ i : Fin 5, A i 1 = if i = 1 then 1 else 0)
    (h22 : A 2 2 = 1) (h32 : A 3 2 = 0) (h33 : A 3 3 = 1)
    (h23 : A 2 3 = -A 1 2) (h13 : A 1 3 = -(A 1 2) ^ 2 / 2) :
    A = (rootU 6 (A 1 2)).1 := by
  have hmv : ∀ (j : Fin 5) (w : V5), (∀ i, A i j = w i) → (rootU 6 (A 1 2)).1 *ᵥ stdBasis j = w →
      ∀ i, A i j = (rootU 6 (A 1 2)).1 i j := fun j w hw hr i => by
    have : (rootU 6 (A 1 2)).1 i j = ((rootU 6 (A 1 2)).1 *ᵥ stdBasis j) i := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single j
        (fun k hk => by simp [stdBasis, Pi.single_eq_of_ne hk])]
      simp [stdBasis]
    rw [hw i, this, hr]
  have c0 : ∀ i, A i 0 = (rootU 6 (A 1 2)).1 i 0 := hmv 0 ![1, 0, 0, 0, 0]
    (fun i => by rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [h00, hc0 1 (by omega), hc0 2 (by omega), hc0 3 (by omega), hc0 4 (by omega)])
    (by rw [rootU_mv]; simp [stdBasis])
  have c1 : ∀ i, A i 1 = (rootU 6 (A 1 2)).1 i 1 := hmv 1 ![0, 1, 0, 0, 0]
    (fun i => by rw [hcol1]; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp)
    (by rw [rootU_mv]; simp [stdBasis])
  have c2 : ∀ i, A i 2 = (rootU 6 (A 1 2)).1 i 2 := hmv 2 ![0, A 1 2, 1, 0, 0]
    (fun i => by rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [hr0 2 (by omega), h22, h32, hr4 2 (by omega)])
    (by rw [rootU_mv]; simp [stdBasis])
  have c3 : ∀ i, A i 3 = (rootU 6 (A 1 2)).1 i 3 := hmv 3 ![0, -(A 1 2) ^ 2 / 2, -A 1 2, 1, 0]
    (fun i => by rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [hr0 3 (by omega), h13, h23, h33, hr4 3 (by omega)])
    (by rw [rootU_mv]; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> (simp [stdBasis]; try ring))
  have c4 : ∀ i, A i 4 = (rootU 6 (A 1 2)).1 i 4 := hmv 4 ![0, 0, 0, 0, 1]
    (fun i => by rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [hc4 0 (by omega), hc4 1 (by omega), hc4 2 (by omega), hc4 3 (by omega), h44])
    (by rw [rootU_mv]; simp [stdBasis])
  ext i j; match j with
  | ⟨0, _⟩ => exact c0 i | ⟨1, _⟩ => exact c1 i | ⟨2, _⟩ => exact c2 i
  | ⟨3, _⟩ => exact c3 i | ⟨4, _⟩ => exact c4 i | ⟨_ + 5, _⟩ => omega

private lemma K3_eq_Hsub_one : (K3 : Set GL5) = {g | g ∈ Hsub ∧ g.1 0 0 = 1} := by
  ext g; refine ⟨fun hg => ?_, fun ⟨hgH, hg0⟩ => ?_⟩
  · refine Subgroup.closure_induction (fun x hx => ?_) ⟨Hsub.one_mem, rfl⟩
      (fun a b _ _ ha hb => ⟨Hsub.mul_mem ha.1 hb.1, by rw [Hsub_mul_00 ha.1 hb.1, ha.2, hb.2, mul_one]⟩)
      (fun a _ ha => ⟨Hsub.inv_mem ha.1, by
        have h := Hsub_mul_00 (Hsub.inv_mem ha.1) ha.1
        have h1 : (a⁻¹ * a).1 0 0 = 1 := by rw [inv_mul_cancel]; rfl
        rw [h1, ha.2, mul_one] at h; exact h.symm⟩) hg
    rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨rootU6_mem_H t, by have := congrFun (rootU_mv 6 t (Pi.single 0 1)) 0; simpa using this⟩
    · exact ⟨rootU7_mem_H t, by have := congrFun (rootU_mv 7 t (Pi.single 0 1)) 0; simpa using this⟩
  · obtain ⟨h04, _, _, hr0, hr4⟩ := H_row_zero hgH.1 hgH.2
    have hg4 : g.1 4 4 = 1 := by rwa [hg0, one_mul] at h04
    let v : V5 := g.1 *ᵥ stdBasis 1
    have hv0 : v 0 = 0 := by simp [v, stdBasis, hr0 1 (by omega)]
    have hv4 : v 4 = 0 := by simp [v, stdBasis, hr4 1 (by omega)]
    have hvq : 2 * (v 1 * v 3) + v 2 ^ 2 = 0 := by
      have h := SO5_bilin hgH.1 (stdBasis 1) (stdBasis 1)
      have hrhs : bilin (stdBasis 1) (stdBasis 1) = 0 := by simp [quad_explicit, stdBasis]
      change bilin v v = _ at h; rw [hrhs, quad_explicit, hv0, hv4] at h; linear_combination h
    have hv_ne : v 1 ≠ 0 ∨ v 3 ≠ 0 := by
      by_contra hn; push Not at hn
      have hv2 : v 2 = 0 := sq_eq_zero_iff.mp (by linear_combination hvq - 2 * v 3 * hn.1)
      have hvz : v = 0 := by rcases hn with ⟨h1, h3⟩; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hs1 : stdBasis 1 = 0 := by
        have := congrArg (g.inv *ᵥ ·) hvz; simpa [v, Matrix.mulVec_mulVec] using this
      exact one_ne_zero (congrFun hs1 1)
    obtain ⟨k₁, hk₁, hk₁v⟩ : ∃ k₁ ∈ K3, (k₁.1 *ᵥ v) 1 ≠ 0 := by
      rcases hv_ne with h1 | h3
      · exact ⟨1, K3.one_mem, by simpa using h1⟩
      · let w13 := rootU 6 (-1) * rootU 7 2 * rootU 6 (-1)
        have hw13 : w13 ∈ K3 :=
          K3.mul_mem (K3.mul_mem (rootU6_mem_K3 _) (rootU7_mem_K3 _)) (rootU6_mem_K3 _)
        refine ⟨w13, hw13, ?_⟩
        have hval : (w13.1 *ᵥ v) 1 = -(1 / 2 : ℂ) * v 3 := by
          change (((rootU 6 (-1)).1 * (rootU 7 2).1 * (rootU 6 (-1)).1) *ᵥ v) 1 = _
          simp only [← Matrix.mulVec_mulVec, rootU_mv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv0, hv4]
          norm_num; ring
        have hval' : v 1 = 0 → (w13.1 *ᵥ v) 1 ≠ 0 := fun _ => by rw [hval]; simp [h3]
        by_cases h1 : v 1 = 0
        · exact hval' h1
        · rw [hval]; simp [h3]
    let v' : V5 := k₁.1 *ᵥ v
    have hk₁S : k₁ ∈ SO5 := by
      have : k₁ ∈ Hsub := by
        refine Subgroup.closure_induction (fun x hx => hx.elim
          (fun ⟨t, ht⟩ => ht ▸ rootU6_mem_H t) (fun ⟨t, ht⟩ => ht ▸ rootU7_mem_H t))
          Hsub.one_mem (fun _ _ _ _ => Hsub.mul_mem) (fun _ _ => Hsub.inv_mem) hk₁
      exact this.1
    let b : ℂˣ := Units.mk0 (v' 1) hk₁v
    obtain ⟨k₂, hk₂_def⟩ : ∃ x : GL5, x = torus 1 b⁻¹ * rootU 7 (-v' 2 / v' 1) * k₁ := ⟨_, rfl⟩
    have hk₂ : k₂ ∈ K3 := hk₂_def ▸
      K3.mul_mem (K3.mul_mem (torus_1_mem_K3 b⁻¹) (rootU7_mem_K3 _)) hk₁
    obtain ⟨h, hh_def⟩ : ∃ x : GL5, x = k₂ * g := ⟨_, rfl⟩
    have hhH : h ∈ Hsub ∧ h.1 0 0 = 1 := by
      have hk₂H : k₂ ∈ Hsub ∧ k₂.1 0 0 = 1 := by
        refine Subgroup.closure_induction (fun x hx => ?_) ⟨Hsub.one_mem, rfl⟩
          (fun a c _ _ ha hc => ⟨Hsub.mul_mem ha.1 hc.1, by
            rw [Hsub_mul_00 ha.1 hc.1, ha.2, hc.2, mul_one]⟩)
          (fun a _ ha => ⟨Hsub.inv_mem ha.1, by
            have hm := Hsub_mul_00 (Hsub.inv_mem ha.1) ha.1
            have h1 : (a⁻¹ * a).1 0 0 = 1 := by rw [inv_mul_cancel]; rfl
            rw [h1, ha.2, mul_one] at hm; exact hm.symm⟩) hk₂
        rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨rootU6_mem_H t, by have := congrFun (rootU_mv 6 t (Pi.single 0 1)) 0; simpa using this⟩
        · exact ⟨rootU7_mem_H t, by have := congrFun (rootU_mv 7 t (Pi.single 0 1)) 0; simpa using this⟩
      exact hh_def ▸ ⟨Hsub.mul_mem hk₂H.1 hgH, by rw [Hsub_mul_00 hk₂H.1 hgH, hk₂H.2, hg0, mul_one]⟩
    obtain ⟨hh04, _, _, hhr0, hhr4⟩ := H_row_zero hhH.1.1 hhH.1.2
    have hh4 : h.1 4 4 = 1 := by rwa [hhH.2, one_mul] at hh04
    have hcol1 : ∀ i : Fin 5, h.1 i 1 = if i = 1 then 1 else 0 := by
      have hv'0 : v' 0 = 0 := by
        have : (k₁ * g) ∈ Hsub := Hsub.mul_mem (by
          refine Subgroup.closure_induction (fun x hx => hx.elim
            (fun ⟨t, ht⟩ => ht ▸ rootU6_mem_H t) (fun ⟨t, ht⟩ => ht ▸ rootU7_mem_H t))
            Hsub.one_mem (fun _ _ _ _ => Hsub.mul_mem) (fun _ _ => Hsub.inv_mem) hk₁) hgH
        have h0 := (H_row_zero this.1 this.2).2.2.2.1 1 (by omega)
        simpa [v', v, stdBasis, Matrix.mulVec_mulVec] using h0
      have hv'4 : v' 4 = 0 := by
        have : (k₁ * g) ∈ Hsub := Hsub.mul_mem (by
          refine Subgroup.closure_induction (fun x hx => hx.elim
            (fun ⟨t, ht⟩ => ht ▸ rootU6_mem_H t) (fun ⟨t, ht⟩ => ht ▸ rootU7_mem_H t))
            Hsub.one_mem (fun _ _ _ _ => Hsub.mul_mem) (fun _ _ => Hsub.inv_mem) hk₁) hgH
        have h0 := (H_row_zero this.1 this.2).2.2.2.2 1 (by omega)
        simpa [v', v, stdBasis, Matrix.mulVec_mulVec] using h0
      have hv'q : 2 * (v' 1 * v' 3) + v' 2 ^ 2 = 0 := by
        have hq := SO5_bilin hk₁S v v
        change bilin v' v' = bilin v v at hq
        rw [quad_explicit, hv'0, hv'4, quad_explicit, hv0, hv4] at hq
        linear_combination hq + hvq
      let v'' : V5 := (rootU 7 (-v' 2 / v' 1)).1 *ᵥ v'
      have hv''1 : v'' 1 = v' 1 := by simp [v'', rootU_mv]
      have hv''2 : v'' 2 = 0 := by
        simp only [v'', rootU_mv, Matrix.cons_val]
        rw [div_mul_cancel₀ _ hk₁v, add_neg_cancel]
      have hv''3 : v'' 3 = 0 := by
        simp only [v'', rootU_mv, Matrix.cons_val]
        have halg : ∀ a b c : ℂ, a ≠ 0 → 2 * (a * c) + b ^ 2 = 0 →
            c - (-b / a) * b - (-b / a) ^ 2 / 2 * a = 0 := fun a b c ha hq => by
          have : 2 * a * (c - (-b / a) * b - (-b / a) ^ 2 / 2 * a) = 0 := by
            field_simp; linear_combination hq
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero ha)
        exact halg (v' 1) (v' 2) (v' 3) hk₁v hv'q
      intro i
      have hhi : h.1 i 1 = ((torus 1 b⁻¹).1 *ᵥ v'') i := by
        have he1 : h.1 i 1 = (h.1 *ᵥ stdBasis 1) i := by simp [Matrix.mulVec, dotProduct, stdBasis, Pi.single_apply]
        rw [he1]; simp only [hh_def, hk₂_def, Units.val_mul, ← Matrix.mulVec_mulVec]; rfl
      rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl
      · exact hhr0 1 (by omega)
      · rw [hhi]; simp [torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hv''1, b, Units.val_inv_eq_inv_val, Units.val_mk0]; exact inv_mul_cancel₀ hk₁v
      · rw [hhi]; simp [torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hv''2]
      · rw [hhi]; simp [torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hv''3]
      · exact hhr4 1 (by omega)
    have hentry : ∀ i j : Fin 5, (∑ k : Fin 5, h.1 k i * h.1 (rev5 k) j) = J5 i j := fun i j => by
      rw [← hhH.1.1.1, Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, J5_mul]
    have hh33 : h.1 3 3 = 1 := by simpa [Fin.sum_univ_five, hcol1, J5_apply, rev5] using hentry 1 3
    have hh32 : h.1 3 2 = 0 := by simpa [Fin.sum_univ_five, hcol1, J5_apply, rev5] using hentry 1 2
    have hhut : h.1.BlockTriangular id := fun i j hij => by
      have hc0 := hhH.1.2.1
      change j < i at hij
      have h10 := hc0 1 (by omega); have h20 := hc0 2 (by omega); have h30 := hc0 3 (by omega); have h40 := hc0 4 (by omega)
      have h41 := hhr4 1 (by omega); have h42 := hhr4 2 (by omega); have h43 := hhr4 3 (by omega)
      have h21 := hcol1 2; have h31 := hcol1 3
      generalize h.1 = A at h10 h20 h30 h40 h41 h42 h43 h21 h31 hh32 ⊢
      have hij' : j.1 < i.1 := hij
      match i, j with
      | ⟨1, _⟩, ⟨0, _⟩ => exact h10
      | ⟨2, _⟩, ⟨0, _⟩ => exact h20
      | ⟨3, _⟩, ⟨0, _⟩ => exact h30
      | ⟨4, _⟩, ⟨0, _⟩ => exact h40
      | ⟨2, _⟩, ⟨1, _⟩ => exact h21
      | ⟨3, _⟩, ⟨1, _⟩ => exact h31
      | ⟨4, _⟩, ⟨1, _⟩ => exact h41
      | ⟨3, _⟩, ⟨2, _⟩ => exact hh32
      | ⟨4, _⟩, ⟨2, _⟩ => exact h42
      | ⟨4, _⟩, ⟨3, _⟩ => exact h43
      | ⟨0, _⟩, ⟨_, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩
      | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨4, _⟩
      | ⟨4, _⟩, ⟨4, _⟩ | ⟨_ + 5, _⟩, _ | _, ⟨_ + 5, _⟩ => simp only at hij'; omega
    have hh22 : h.1 2 2 = 1 := by
      have hd := hhH.1.1.2
      rw [Matrix.det_of_isUpperTriangular hhut, Fin.prod_univ_five] at hd
      simpa [hhH.2, hcol1 1, hh33, hh4] using hd
    have hh23 : h.1 2 3 = -h.1 1 2 := by
      have := hentry 2 3
      have hrs : rev5 0 = 4 ∧ rev5 1 = 3 ∧ rev5 2 = 2 ∧ rev5 3 = 1 ∧ rev5 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [Fin.sum_univ_five, Fin.isValue, hrs.1, hrs.2.1, hrs.2.2.1, hrs.2.2.2.1, hrs.2.2.2.2,
        hhr0 2 (by omega), hhr4 2 (by omega), hh22, hh32, hh33, J5_apply,
        show (3 : Fin 5) ≠ 2 from fun e => by have := congrArg Fin.val e; norm_num at this, ↓reduceIte] at this
      linear_combination this
    have hh13 : h.1 1 3 = -(h.1 1 2) ^ 2 / 2 := by
      have := hentry 3 3
      have hrs : rev5 0 = 4 ∧ rev5 1 = 3 ∧ rev5 2 = 2 ∧ rev5 3 = 1 ∧ rev5 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [Fin.sum_univ_five, Fin.isValue, hrs.1, hrs.2.1, hrs.2.2.1, hrs.2.2.2.1, hrs.2.2.2.2,
        hhr0 3 (by omega), hhr4 3 (by omega), hh33, hh23, J5_apply,
        show (3 : Fin 5) ≠ 1 from fun e => by have := congrArg Fin.val e; norm_num at this, ↓reduceIte] at this
      linear_combination this / 2
    have hheq : h = rootU 6 (h.1 1 2) := Units.ext
      (mat_eq_rootU6 h.1 hhH.1.2.1 hhH.1.2.2 hhr0 hhr4 hhH.2 hh4 hcol1 hh22 hh32 hh33 hh23 hh13)
    have hhK : h ∈ K3 := hheq ▸ rootU6_mem_K3 _
    have hgeq : g = k₂⁻¹ * h := by rw [hh_def, inv_mul_cancel_left]
    rw [hgeq]; exact K3.mul_mem (K3.inv_mem hk₂) hhK

private lemma torus_inv_mulVec_e0 (a : ℂˣ) (u' : V5)
    (h0 : u' 0 = (a : ℂ)) (h1 : u' 1 = 0) (h2 : u' 2 = 0) (h3 : u' 3 = 0) (h4 : u' 4 = 0) :
    (torus a⁻¹ 1).1 *ᵥ u' = stdBasis 0 := by
  ext i; change (Matrix.diagonal _ *ᵥ u') i = _
  rw [Matrix.mulVec_diagonal]
  rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl
  · change ((a⁻¹ : ℂˣ) : ℂ) * u' 0 = 1
    rw [h0, Units.val_inv_eq_inv_val, inv_mul_cancel₀ a.ne_zero]
  all_goals simp [stdBasis, h1, h2, h3, h4]

private lemma iso5_to_e0 {v : V5} (hv : v ≠ 0) (hq : bilin v v = 0) :
    ∃ g ∈ K5, g.1 *ᵥ v = stdBasis 0 := by
  rw [quad_explicit] at hq
  obtain ⟨g₁, hg₁, hg₁0⟩ : ∃ g₁ ∈ K5, (g₁.1 *ᵥ v) 0 ≠ 0 := by
    by_cases h0 : v 0 ≠ 0
    · exact ⟨1, K5.one_mem, by simpa using h0⟩
    push Not at h0
    by_cases h4 : v 4 ≠ 0
    · let w04 := rootU 4 (-1) * rootU 5 2 * rootU 4 (-1)
      have hw : w04 ∈ K5 := K5.mul_mem (K5.mul_mem (rootU_mem_K5 4 _) (rootU_mem_K5 5 _))
        (rootU_mem_K5 4 _)
      refine ⟨w04, hw, ?_⟩
      have hval : (w04.1 *ᵥ v) 0 = -(1 / 2 : ℂ) * v 4 := by
        change (((rootU 4 (-1)).1 * (rootU 5 2).1 * (rootU 4 (-1)).1) *ᵥ v) 0 = _
        simp only [← Matrix.mulVec_mulVec, rootU_mv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0]
        norm_num; ring
      rw [hval]; simp [h4]
    push Not at h4
    by_cases h1 : v 1 ≠ 0
    · refine ⟨rootU 0 1, rootU_mem_K5 0 1, ?_⟩
      simp [rootU_mv, h0, h1]
    push Not at h1
    by_cases h3 : v 3 ≠ 0
    · refine ⟨rootU 2 1, rootU_mem_K5 2 1, ?_⟩
      simp [rootU_mv, h0, h3]
    push Not at h3
    exfalso; apply hv
    have h2 : v 2 = 0 := sq_eq_zero_iff.mp (by simpa [h0, h1] using hq)
    ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hK5_SO5 : K5 ≤ SO5 := (Subgroup.closure_le _).mpr fun _ hx => by
    rw [mem_iUnion] at hx; rcases hx with ⟨r, t, rfl⟩; exact rootU_mem_SO5 r t
  let u : V5 := g₁.1 *ᵥ v
  obtain ⟨g₂, hg₂_def⟩ : ∃ x : GL5, x = rootU 1 (-u 1 / u 0) * rootU 3 (-u 3 / u 0) * rootU 5 (-u 2 / u 0) := ⟨_, rfl⟩
  have hg₂ : g₂ ∈ K5 := hg₂_def ▸ K5.mul_mem (K5.mul_mem (rootU_mem_K5 1 _) (rootU_mem_K5 3 _))
    (rootU_mem_K5 5 _)
  let a : ℂˣ := Units.mk0 (u 0) hg₁0
  refine ⟨torus a⁻¹ 1 * g₂ * g₁,
    K5.mul_mem (K5.mul_mem (torus_mem_K5 a⁻¹ 1) hg₂) hg₁, ?_⟩
  let u' : V5 := g₂.1 *ᵥ u
  have huq : 2 * (u 0 * u 4 + u 1 * u 3) + u 2 ^ 2 = 0 := by
    rw [← quad_explicit, SO5_bilin (hK5_SO5 hg₁), quad_explicit, hq]
  have hu'm : u' = (rootU 1 (-u 1 / u 0)).1 *ᵥ
      ((rootU 3 (-u 3 / u 0)).1 *ᵥ ((rootU 5 (-u 2 / u 0)).1 *ᵥ u)) := by
    simp only [u', hg₂_def, Units.val_mul, ← Matrix.mulVec_mulVec]
  have hu'0 : u' 0 = u 0 := by rw [hu'm, rootU_mv, rootU_mv, rootU_mv]; rfl
  have hcancel : ∀ x y : ℂ, x ≠ 0 → y + (-y / x) * x = 0 := fun x y hx => by
    rw [neg_div, neg_mul, div_mul_cancel₀ _ hx, add_neg_cancel]
  have hu'1 : u' 1 = 0 := by
    rw [hu'm, rootU_mv, rootU_mv, rootU_mv]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hcancel (u 0) (u 1) hg₁0
  have hu'2 : u' 2 = 0 := by
    rw [hu'm, rootU_mv, rootU_mv, rootU_mv]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hcancel (u 0) (u 2) hg₁0
  have hu'3 : u' 3 = 0 := by
    rw [hu'm, rootU_mv, rootU_mv, rootU_mv]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hcancel (u 0) (u 3) hg₁0
  have hu'4 : u' 4 = 0 := by
    have hq' : 2 * (u' 0 * u' 4 + u' 1 * u' 3) + u' 2 ^ 2 = 0 := by
      rw [← quad_explicit, SO5_bilin (hK5_SO5 hg₂), quad_explicit, huq]
    rw [hu'0, hu'1, hu'2] at hq'
    have : 2 * u 0 * u' 4 = 0 := by linear_combination hq'
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hg₁0)
  have hmulv : (torus a⁻¹ 1 * g₂ * g₁).1 *ᵥ v = (torus a⁻¹ 1).1 *ᵥ u' := by
    simp [u', u, ← Matrix.mulVec_mulVec]
  rw [hmulv]; exact torus_inv_mulVec_e0 a u' hu'0 hu'1 hu'2 hu'3 hu'4

private lemma col4_zero_of_mulVec (B : M5) (u : V5) (hm : B *ᵥ stdBasis 4 = u)
    (h0 : u 0 = 0) (h1 : u 1 = 0) (h2 : u 2 = 0) (h3 : u 3 = 0) :
    ∀ i : Fin 5, i ≠ 4 → B i 4 = 0 := fun i hi => by
  have he : B i 4 = u i := by rw [← hm]; simp [Matrix.mulVec, dotProduct, stdBasis, Pi.single_apply]
  rw [he]; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact (hi rfl).elim

private lemma group_solve_inv {G : Type*} [Group G] (q₂ q₁ g : G) :
    g = (q₂ * q₁)⁻¹ * (q₂ * (q₁ * g)) := by
  rw [← mul_assoc q₂ q₁ g, inv_mul_cancel_left]

private lemma K5_eq_SO5 : K5 = SO5 := by
  apply le_antisymm
  · exact (Subgroup.closure_le _).mpr fun _ hx => by
      rw [mem_iUnion] at hx; rcases hx with ⟨r, t, rfl⟩; exact rootU_mem_SO5 r t
  · intro g hg
    let v : V5 := g.1 *ᵥ stdBasis 0
    have hv : v ≠ 0 := fun h => by
      have := congrArg (g.inv *ᵥ ·) h; simp [v, Matrix.mulVec_mulVec] at this
      exact one_ne_zero (congrFun this 0)
    have hq : bilin v v = 0 := by rw [SO5_bilin hg]; simp [quad_explicit, stdBasis]
    obtain ⟨k₁, hk₁, hk₁v⟩ := iso5_to_e0 hv hq
    obtain ⟨h₁, hh₁_def⟩ : ∃ x : GL5, x = k₁ * g := ⟨k₁ * g, rfl⟩
    have hk₁S : k₁ ∈ SO5 := by
      refine Subgroup.closure_induction (fun _ hx => ?_) SO5.one_mem
        (fun _ _ _ _ => SO5.mul_mem) (fun _ _ => SO5.inv_mem) hk₁
      rw [mem_iUnion] at hx; rcases hx with ⟨r, t, rfl⟩; exact rootU_mem_SO5 r t
    have hh₁S : h₁ ∈ SO5 := hh₁_def ▸ SO5.mul_mem hk₁S hg
    have hh₁c0 : ∀ i : Fin 5, h₁.1 i 0 = if i = 0 then 1 else 0 := fun i => by
      have : (k₁.1 * g.1) *ᵥ stdBasis 0 = stdBasis 0 := by rwa [← Matrix.mulVec_mulVec]
      rw [hh₁_def]; simpa [stdBasis, Pi.single_apply, eq_comm] using congrFun this i
    have hentry : ∀ i j : Fin 5, (∑ k : Fin 5, h₁.1 k i * h₁.1 (rev5 k) j) = J5 i j := fun i j => by
      rw [← hh₁S.1, Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, J5_mul]
    have hh₁r4 : ∀ j : Fin 5, h₁.1 4 j = if j = 4 then 1 else 0 := fun j => by
      have := hentry 0 j
      simpa [Fin.sum_univ_five, hh₁c0, J5_apply, rev5] using this
    let w : V5 := h₁.1 *ᵥ stdBasis 4
    have hw4 : w 4 = 1 := by simp [w, stdBasis, hh₁r4 4]
    obtain ⟨k₂, hk₂_def⟩ : ∃ x : GL5, x = rootU 4 (w 2) * rootU 2 (w 1) * rootU 0 (w 3) := ⟨_, rfl⟩
    have hk₂ : k₂ ∈ K5 := hk₂_def ▸ K5.mul_mem (K5.mul_mem (rootU_mem_K5 4 _) (rootU_mem_K5 2 _))
      (rootU_mem_K5 0 _)
    have hk₂S : k₂ ∈ SO5 := hk₂_def ▸ SO5.mul_mem (SO5.mul_mem (rootU_mem_SO5 4 _) (rootU_mem_SO5 2 _))
      (rootU_mem_SO5 0 _)
    obtain ⟨h₂, hh₂_def⟩ : ∃ x : GL5, x = k₂ * h₁ := ⟨k₂ * h₁, rfl⟩
    have hh₂S : h₂ ∈ SO5 := hh₂_def ▸ SO5.mul_mem hk₂S hh₁S
    have hh₂H : h₂ ∈ Hsub ∧ h₂.1 0 0 = 1 := by
      have hkm : ∀ x : V5, k₂.1 *ᵥ x =
          (rootU 4 (w 2)).1 *ᵥ ((rootU 2 (w 1)).1 *ᵥ ((rootU 0 (w 3)).1 *ᵥ x)) := fun x => by
        simp only [hk₂_def, Units.val_mul, ← Matrix.mulVec_mulVec]
      have hc0 : k₂.1 *ᵥ stdBasis 0 = stdBasis 0 := by
        rw [hkm, rootU_mv, rootU_mv, rootU_mv]; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [stdBasis]
      have hc0' : ∀ i : Fin 5, h₂.1 i 0 = if i = 0 then 1 else 0 := fun i => by
        have : h₂.1 *ᵥ stdBasis 0 = stdBasis 0 := by
          rw [hh₂_def, hh₁_def]; change (k₂.1 * (k₁.1 * g.1)) *ᵥ stdBasis 0 = _
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          change k₂.1 *ᵥ (k₁.1 *ᵥ v) = _; rw [hk₁v, hc0]
        simpa [stdBasis, Pi.single_apply, eq_comm] using congrFun this i
      let w' : V5 := k₂.1 *ᵥ w
      have hw'1 : w' 1 = 0 := by
        change (k₂.1 *ᵥ w) 1 = 0; rw [hkm, rootU_mv, rootU_mv, rootU_mv]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, hw4]; ring
      have hw'2 : w' 2 = 0 := by
        change (k₂.1 *ᵥ w) 2 = 0; rw [hkm, rootU_mv, rootU_mv, rootU_mv]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, hw4]; ring
      have hw'3 : w' 3 = 0 := by
        change (k₂.1 *ᵥ w) 3 = 0; rw [hkm, rootU_mv, rootU_mv, rootU_mv]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, hw4]; ring
      have hw'4 : w' 4 = 1 := by
        change (k₂.1 *ᵥ w) 4 = 1; rw [hkm, rootU_mv, rootU_mv, rootU_mv]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, hw4]
      have hw'0 : w' 0 = 0 := by
        have hq' : bilin w' w' = 0 := by
          simp only [w', w]; rw [SO5_bilin hk₂S, SO5_bilin hh₁S]
          simp [quad_explicit, stdBasis]
        rw [quad_explicit, hw'1, hw'2, hw'4] at hq'; linear_combination hq' / 2
      have hmw : h₂.1 *ᵥ stdBasis 4 = w' := by rw [hh₂_def]; exact (Matrix.mulVec_mulVec (stdBasis 4) k₂.1 h₁.1).symm
      have hc4' : ∀ i : Fin 5, i ≠ 4 → h₂.1 i 4 = 0 :=
        col4_zero_of_mulVec h₂.1 w' hmw hw'0 hw'1 hw'2 hw'3
      exact ⟨⟨hh₂S, fun i hi => by rw [hc0' i, if_neg hi], hc4'⟩, by rw [hc0' 0, if_pos rfl]⟩
    have hh₂K : h₂ ∈ K5 := K3_le_K5 (by have : h₂ ∈ ({q | q ∈ Hsub ∧ q.1 0 0 = 1} : Set GL5) := hh₂H; rwa [← K3_eq_Hsub_one] at this)
    have hgeq : g = (k₂ * k₁)⁻¹ * h₂ := by rw [hh₂_def, hh₁_def]; exact group_solve_inv k₂ k₁ g
    rw [hgeq]; exact K5.mul_mem (K5.inv_mem (K5.mul_mem hk₂ hk₁)) hh₂K

private lemma isConnected_SO5 : IsConnectedAlgGroup SO5 :=
  ⟨isZariskiClosed_SO5, K5_eq_SO5 ▸ K5_irred⟩

private lemma isConnected_Hsub : IsConnectedAlgGroup Hsub := by
  refine ⟨isZariskiClosed_Hsub, ?_⟩
  let T1 : Set GL5 := Set.range (fun a : ℂˣ => torus a 1)
  have hT1 : IsZariskiIrreducibleGL T1 := by
    let diagP (f0 f4 : Polynomial ℂ) (p : Fin 5 × Fin 5) : Polynomial ℂ :=
      if p.1 = p.2 then (if p.1 = 0 then f0 else if p.1 = 4 then f4 else Polynomial.X) else 0
    let P : GLVars 5 → Polynomial ℂ :=
      Sum.elim (diagP (Polynomial.X ^ 2) 1) (diagP 1 (Polynomial.X ^ 2))
    refine isIrred_laurent_curve (fun a : ℂˣ => torus a 1) P 1 fun a v => ?_
    have ha : (a : ℂ) ≠ 0 := a.ne_zero
    rcases v with ⟨i, j⟩ | ⟨i, j⟩
    · by_cases hij : i = j
      · subst hij; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [P, diagP, glCoords, torus, sq, ha]
      · simp [P, diagP, glCoords, torus, hij]
    · by_cases hij : i = j
      · subst hij; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [P, diagP, glCoords, torus, sq, ha]
      · simp [P, diagP, glCoords, torus, hij]
  have heq : (Hsub : Set GL5) = {q | ∃ s ∈ T1, ∃ t ∈ (K3 : Set GL5), q = s * t} := by
    ext g; refine ⟨fun hg => ?_, ?_⟩
    · obtain ⟨_, h00, _, _, _⟩ := H_row_zero hg.1 hg.2
      let a : ℂˣ := Units.mk0 (g.1 0 0) h00
      have htH : torus a⁻¹ 1 * g ∈ Hsub := Hsub.mul_mem (torus_mem_H a⁻¹ 1) hg
      have ht0 : (torus a⁻¹ 1 * g).1 0 0 = 1 := by
        rw [Hsub_mul_00 (torus_mem_H a⁻¹ 1) hg]; simp [torus, a, h00]
      refine ⟨torus a 1, ⟨a, rfl⟩, torus a⁻¹ 1 * g, (by have hm : torus a⁻¹ 1 * g ∈ ({q | q ∈ Hsub ∧ q.1 0 0 = 1} : Set GL5) := ⟨htH, ht0⟩; rwa [← K3_eq_Hsub_one] at hm), ?_⟩
      have : torus a 1 * torus a⁻¹ 1 = 1 := by
        apply Units.ext; change Matrix.diagonal _ * Matrix.diagonal _ = 1
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp
      rw [← mul_assoc, this, one_mul]
    · rintro ⟨_, ⟨a, rfl⟩, t, ht, rfl⟩
      have ht' : t ∈ ({g | g ∈ Hsub ∧ g.1 0 0 = 1} : Set GL5) := K3_eq_Hsub_one ▸ ht
      exact Hsub.mul_mem (torus_mem_H a 1) ht'.1
  rw [heq]; exact isIrred_mul hT1 K3_irred

private lemma isNonabelian_Hsub : IsNonabelianSubgroup Hsub := by
  let a := torus 1 (Units.mk0 2 two_ne_zero)
  let b := rootU 6 1
  refine ⟨a, torus_mem_H _ _, b, rootU6_mem_H 1, fun h => ?_⟩
  have h12 : ((a * b).1 *ᵥ stdBasis 2) 1 = ((b * a).1 *ᵥ stdBasis 2) 1 := by rw [h]
  have hbe2 : b.1 *ᵥ stdBasis 2 = ![0, 1, 1, 0, 0] := by
    rw [rootU_mv]; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [stdBasis]
  have hae2 : a.1 *ᵥ stdBasis 2 = stdBasis 2 := by
    ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [a, torus, stdBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hbe2, hae2] at h12
  simp [a, torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h12

private lemma commutator_Hsub : ⁅Hsub, Hsub⁆ = K3 := by
  apply le_antisymm
  · rw [Subgroup.commutator_def, Subgroup.closure_le _]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a * b * a⁻¹ * b⁻¹ ∈ (K3 : Set GL5); rw [K3_eq_Hsub_one, ← commutatorElement_def]
    have hcomm : a * b * a⁻¹ * b⁻¹ ∈ Hsub := Hsub.mul_mem (Hsub.mul_mem (Hsub.mul_mem ha hb) (Hsub.inv_mem ha)) (Hsub.inv_mem hb)
    rw [commutatorElement_def]
    refine ⟨hcomm, ?_⟩
    have ha0 := (H_row_zero ha.1 ha.2).2.1
    have hb0 := (H_row_zero hb.1 hb.2).2.1
    have hmul : ((a * b * a⁻¹ * b⁻¹) * (b * a)).1 0 0 = (a * b).1 0 0 := by group
    rw [Hsub_mul_00 hcomm (Hsub.mul_mem hb ha), Hsub_mul_00 hb ha, Hsub_mul_00 ha hb] at hmul
    exact mul_right_cancel₀ (mul_ne_zero hb0 ha0) (by linear_combination hmul)
  · rw [K3, Subgroup.closure_le _]
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · let d : GL5 := torus 1 (Units.mk0 2 two_ne_zero)
      have hmem := Subgroup.commutator_mem_commutator (torus_mem_H 1 (Units.mk0 2 two_ne_zero))
        (rootU6_mem_H t)
      have heq : d * rootU 6 t * d⁻¹ * (rootU 6 t)⁻¹ = rootU 6 t := by
        have hd_mv : ∀ v : V5, d.1 *ᵥ v = ![v 0, 2 * v 1, v 2, (2 : ℂ)⁻¹ * v 3, v 4] := fun v => by
          ext a; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp [d, torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        have hdi_mv : ∀ v : V5, d.inv *ᵥ v = ![v 0, (2 : ℂ)⁻¹ * v 1, v 2, 2 * v 3, v 4] := fun v => by
          ext a; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp [d, torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        apply Units.ext; refine eq_of_forall_mulVec fun v => ?_
        rw [rootU_inv]
        change (d.1 * (rootU 6 t).1 * d.inv * (rootU 6 (-t)).1) *ᵥ v = (rootU 6 t).1 *ᵥ v
        simp only [← Matrix.mulVec_mulVec, rootU_mv, hd_mv, hdi_mv]
        ext a; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp <;> ring
      rwa [commutatorElement_def, heq] at hmem
    · let d : GL5 := torus 1 (Units.mk0 2 two_ne_zero)⁻¹
      have hmem := Subgroup.commutator_mem_commutator
        (torus_mem_H 1 (Units.mk0 2 two_ne_zero)⁻¹) (rootU7_mem_H t)
      have heq : d * rootU 7 t * d⁻¹ * (rootU 7 t)⁻¹ = rootU 7 t := by
        have hd_mv : ∀ v : V5, d.1 *ᵥ v = ![v 0, (2 : ℂ)⁻¹ * v 1, v 2, 2 * v 3, v 4] := fun v => by
          ext a; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp [d, torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        have hdi_mv : ∀ v : V5, d.inv *ᵥ v = ![v 0, 2 * v 1, v 2, (2 : ℂ)⁻¹ * v 3, v 4] := fun v => by
          ext a; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp [d, torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        apply Units.ext; refine eq_of_forall_mulVec fun v => ?_
        rw [rootU_inv]
        change (d.1 * (rootU 7 t).1 * d.inv * (rootU 7 (-t)).1) *ᵥ v = (rootU 7 t).1 *ᵥ v
        simp only [← Matrix.mulVec_mulVec, rootU_mv, hd_mv, hdi_mv]
        ext a; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp <;> ring
      rwa [commutatorElement_def, heq] at hmem

/-! ### 5. Reductivity of `SO₅(ℂ)` and `H` -/

private noncomputable def log5 (A : M5) : M5 :=
  A - (1 / 2 : ℂ) • A ^ 2 + (1 / 3 : ℂ) • A ^ 3 - (1 / 4 : ℂ) • A ^ 4

private noncomputable def exp5 (X : M5) : M5 :=
  1 + X + (1 / 2 : ℂ) • X ^ 2 + (1 / 6 : ℂ) • X ^ 3 + (1 / 24 : ℂ) • X ^ 4

private lemma pow_eq_zero_ge5 {X : M5} (hX : X ^ 5 = 0) {k : ℕ} (hk : 5 ≤ k) : X ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, hX, zero_mul]

private lemma log5_pow5 {A : M5} (hA : A ^ 5 = 0) : (log5 A) ^ 5 = 0 := by
  have hcomm : Commute A (1 - (1 / 2 : ℂ) • A + (1 / 3 : ℂ) • A ^ 2 - (1 / 4 : ℂ) • A ^ 3) := by
    simp only [sub_eq_add_neg]
    exact ((Commute.one_right A).add_right ((Commute.refl A).smul_right _ |>.neg_right)).add_right
      ((Commute.refl A).pow_right 2 |>.smul_right _) |>.add_right
      ((Commute.refl A).pow_right 3 |>.smul_right _ |>.neg_right)
  have hfac : log5 A = A * (1 - (1 / 2 : ℂ) • A + (1 / 3 : ℂ) • A ^ 2 - (1 / 4 : ℂ) • A ^ 3) := by
    simp [log5, mul_sub, mul_add, pow_succ']
  rw [hfac, hcomm.mul_pow, hA, zero_mul]

private lemma exp5_log5 {A : M5} (hA : A ^ 5 = 0) : exp5 (log5 A) = 1 + A := by
  let pL : Polynomial ℂ := Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2 +
    Polynomial.C (1 / 3) * Polynomial.X ^ 3 - Polynomial.C (1 / 4) * Polynomial.X ^ 4
  have h2 : Polynomial.X ^ 5 ∣ pL ^ 2 - (Polynomial.X ^ 2 - Polynomial.X ^ 3 +
      Polynomial.C (11 / 12) * Polynomial.X ^ 4) :=
    ⟨Polynomial.C (-5 / 6) + Polynomial.C (13 / 36) * Polynomial.X + Polynomial.C (-1 / 6) * Polynomial.X ^ 2 + Polynomial.C (1 / 16) * Polynomial.X ^ 3, by apply Polynomial.funext; intro z; simp [pL]; ring⟩
  have h3 : Polynomial.X ^ 5 ∣ pL ^ 3 -
      (Polynomial.X ^ 3 - Polynomial.C (3 / 2) * Polynomial.X ^ 4) := by
    rcases h2 with ⟨q2, hq2⟩
    refine ⟨q2 * pL + (Polynomial.C (7 / 4) + Polynomial.C (-25 / 24) * Polynomial.X + Polynomial.C (5 / 9) * Polynomial.X ^ 2 + Polynomial.C (-11 / 48) * Polynomial.X ^ 3), ?_⟩
    have hp2 : pL ^ 2 = (Polynomial.X ^ 2 - Polynomial.X ^ 3 +
        Polynomial.C (11 / 12) * Polynomial.X ^ 4) + Polynomial.X ^ 5 * q2 := by
      linear_combination hq2
    calc pL ^ 3 - (Polynomial.X ^ 3 - Polynomial.C (3 / 2) * Polynomial.X ^ 4)
        = pL ^ 2 * pL - (Polynomial.X ^ 3 - Polynomial.C (3 / 2) * Polynomial.X ^ 4) := by ring
      _ = ((Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.C (11 / 12) * Polynomial.X ^ 4) +
            Polynomial.X ^ 5 * q2) * pL -
            (Polynomial.X ^ 3 - Polynomial.C (3 / 2) * Polynomial.X ^ 4) := by rw [hp2]
      _ = _ := by apply Polynomial.funext; intro z; simp [pL]; ring
  have h4 : Polynomial.X ^ 5 ∣ pL ^ 4 - Polynomial.X ^ 4 := by
    rcases h3 with ⟨q3, hq3⟩
    refine ⟨q3 * pL + (Polynomial.C (-2) + Polynomial.C (13 / 12) * Polynomial.X + Polynomial.C (-3 / 4) * Polynomial.X ^ 2 + Polynomial.C (3 / 8) * Polynomial.X ^ 3), ?_⟩
    have hp3 : pL ^ 3 = (Polynomial.X ^ 3 - Polynomial.C (3 / 2) * Polynomial.X ^ 4) +
        Polynomial.X ^ 5 * q3 := by linear_combination hq3
    calc pL ^ 4 - Polynomial.X ^ 4 = pL ^ 3 * pL - Polynomial.X ^ 4 := by ring
      _ = ((Polynomial.X ^ 3 - Polynomial.C (3 / 2) * Polynomial.X ^ 4) +
            Polynomial.X ^ 5 * q3) * pL - Polynomial.X ^ 4 := by rw [hp3]
      _ = _ := by apply Polynomial.funext; intro z; simp only [pL, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
  rcases h2 with ⟨q2, hq2⟩; rcases h3 with ⟨q3, hq3⟩; rcases h4 with ⟨q4, hq4⟩
  let pD : Polynomial ℂ :=
    (1 + pL + Polynomial.C (1 / 2) * pL ^ 2 + Polynomial.C (1 / 6) * pL ^ 3 +
      Polynomial.C (1 / 24) * pL ^ 4) - (1 + Polynomial.X)
  have hpD : pD = Polynomial.X ^ 5 *
      (Polynomial.C (1 / 2) * q2 + Polynomial.C (1 / 6) * q3 + Polynomial.C (1 / 24) * q4) := by
    simp only [pD]
    have hlin : (1 + pL + Polynomial.C (1 / 2) * pL ^ 2 + Polynomial.C (1 / 6) * pL ^ 3 +
        Polynomial.C (1 / 24) * pL ^ 4) - (1 + Polynomial.X) -
        (Polynomial.C (1 / 2) * (pL ^ 2 - (Polynomial.X ^ 2 - Polynomial.X ^ 3 +
          Polynomial.C (11 / 12) * Polynomial.X ^ 4)) +
         Polynomial.C (1 / 6) * (pL ^ 3 - (Polynomial.X ^ 3 - Polynomial.C (3 / 2) * Polynomial.X ^ 4)) +
         Polynomial.C (1 / 24) * (pL ^ 4 - Polynomial.X ^ 4)) = 0 := by
      apply Polynomial.funext; intro z; simp [pL]; ring
    linear_combination hlin + Polynomial.C (1 / 2) * hq2 + Polynomial.C (1 / 6) * hq3 +
      Polynomial.C (1 / 24) * hq4
  have hev : Polynomial.aeval A pD = 0 := by
    rw [hpD, map_mul, map_pow, Polynomial.aeval_X, hA, zero_mul]
  have hL : Polynomial.aeval A pL = log5 A := by
    simp [pL, log5, Algebra.algebraMap_eq_smul_one, one_mul]
  have hE : Polynomial.aeval A pD = exp5 (log5 A) - (1 + A) := by
    simp [pD, hL, exp5, Algebra.algebraMap_eq_smul_one, one_mul]
  exact sub_eq_zero.mp (hE ▸ hev)

private lemma exp5_mul {X : M5} (hX : X ^ 5 = 0) (s t : ℂ) :
    exp5 (s • X) * exp5 (t • X) = exp5 ((s + t) • X) := by
  let e (c : ℂ) : Polynomial ℂ :=
    1 + Polynomial.C c * Polynomial.X + Polynomial.C (c ^ 2 / 2) * Polynomial.X ^ 2 +
      Polynomial.C (c ^ 3 / 6) * Polynomial.X ^ 3 + Polynomial.C (c ^ 4 / 24) * Polynomial.X ^ 4
  have hdiv : Polynomial.X ^ 5 ∣ (e s * e t - e (s + t)) := by
    refine ⟨Polynomial.C ((5 * s ^ 4 * t + 10 * s ^ 3 * t ^ 2 + 10 * s ^ 2 * t ^ 3 + 5 * s * t ^ 4) / 120) +
      Polynomial.C ((15 * s ^ 4 * t ^ 2 + 20 * s ^ 3 * t ^ 3 + 15 * s ^ 2 * t ^ 4) / 720) * Polynomial.X +
      Polynomial.C ((s ^ 4 * t ^ 3 + s ^ 3 * t ^ 4) / 144) * Polynomial.X ^ 2 +
      Polynomial.C (s ^ 4 * t ^ 4 / 576) * Polynomial.X ^ 3, ?_⟩
    apply Polynomial.funext; intro z; simp [e]; ring
  rcases hdiv with ⟨q, hq⟩
  have hev : Polynomial.aeval X (e s * e t - e (s + t)) = 0 := by
    rw [hq, map_mul, map_pow, Polynomial.aeval_X, hX, zero_mul]
  have hae : ∀ c : ℂ, Polynomial.aeval X (e c) = exp5 (c • X) := fun c => by
    simp [e, exp5, smul_pow, smul_smul, Algebra.algebraMap_eq_smul_one, one_mul]
    ext i j; simp; ring
  rw [map_sub, map_mul, hae, hae, hae] at hev
  exact sub_eq_zero.mp hev

private noncomputable def exp5GL (X : M5) (hX : X ^ 5 = 0) (t : ℂ) : GL5 where
  val := exp5 (t • X)
  inv := exp5 ((-t) • X)
  val_inv := by rw [exp5_mul hX, add_neg_cancel, zero_smul]; simp [exp5]
  inv_val := by rw [exp5_mul hX, neg_add_cancel, zero_smul]; simp [exp5]

private lemma exp5GL_mem_closed {N : Subgroup GL5} (hN : IsZariskiClosedGL (N : Set GL5))
    {u : GL5} (hu : u ∈ N) (hunip : IsUnipotentGL u) (t : ℂ) :
    exp5GL (log5 (u.1 - 1)) (log5_pow5 hunip) t ∈ N := by
  let X := log5 (u.1 - 1)
  have hX : X ^ 5 = 0 := log5_pow5 hunip
  have hnat : ∀ m : ℕ, exp5GL X hX (m : ℂ) = u ^ m := fun m => by
    induction m with
    | zero => ext i j; simp [exp5GL, exp5]
    | succ m ih =>
      ext i j; rw [pow_succ, ← ih]; simp only [Units.val_mul, exp5GL, Nat.cast_succ]
      rw [← exp5_mul hX, one_smul, exp5_log5 hunip]; simp
  rcases hN with ⟨F, hF⟩
  change exp5GL X hX t ∈ (N : Set GL5); rw [hF]; intro f hf
  let poly (s : ℂ) (i j : Fin 5) : Polynomial ℂ :=
    Polynomial.C ((1 : M5) i j) + Polynomial.C (s * X i j) * Polynomial.X +
      Polynomial.C (s ^ 2 / 2 * (X ^ 2) i j) * Polynomial.X ^ 2 +
      Polynomial.C (s ^ 3 / 6 * (X ^ 3) i j) * Polynomial.X ^ 3 +
      Polynomial.C (s ^ 4 / 24 * (X ^ 4) i j) * Polynomial.X ^ 4
  let P : GLVars 5 → Polynomial ℂ :=
    Sum.elim (fun p => poly 1 p.1 p.2) (fun p => poly (-1) p.1 p.2)
  have hev : ∀ (r : MvPolynomial (Fin 5 × Fin 5 ⊕ Fin 5 × Fin 5) ℂ) (τ : ℂ),
      (MvPolynomial.aeval P r).eval τ =
      MvPolynomial.eval (glCoords (exp5GL X hX τ)) r := fun r τ => by
    induction r using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v hp =>
      simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, MvPolynomial.eval_X]
      congr 1
      have hpe : ∀ s : ℂ, ∀ a b : Fin 5, (poly s a b).eval τ = exp5 ((s * τ) • X) a b := fun s a b => by
        simp only [poly, exp5, smul_pow, mul_pow, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]; ring
      rcases v with ⟨i, j⟩ | ⟨i, j⟩
      · simp only [P, Sum.elim_inl, glCoords, hpe, one_mul]; rfl
      · simp only [P, Sum.elim_inr, glCoords, hpe, neg_mul, one_mul]; rfl
  have hz : MvPolynomial.aeval P f = 0 := poly_eq_zero_of_forall_nat fun m => by
    rw [hev f, hnat m]
    have hm : u ^ m ∈ (N : Set GL5) := N.pow_mem hu m
    rw [hF] at hm; exact hm f hf
  rw [← hev f, hz, Polynomial.eval_zero]

private lemma trace_eq_zero_of_pow5 {Y : M5} (hY : Y ^ 5 = 0) : Y.trace = 0 :=
  let ⟨_, hm⟩ := isNilpotent_trace_of_isNilpotent ⟨5, hY⟩; eq_zero_of_pow_eq_zero hm

private lemma unipotent_normal_trace_zero {G N : Subgroup GL5} (hNG : N ≤ G)
    (hGS : G ≤ SO5) (hNcl : IsZariskiClosedGL (N : Set GL5))
    (hnorm : ∀ g ∈ G, ∀ u ∈ N, g * u * g⁻¹ ∈ N)
    (hunip : ∀ u ∈ N, IsUnipotentGL u) {u : GL5} (hu : u ∈ N) :
    ∃ (X : M5) (hX : X ^ 5 = 0), u.1 = exp5 X ∧
      (∀ i j, X (rev5 j) (rev5 i) = -X i j) ∧
      (∀ t : ℂ, exp5GL X hX t ∈ N) ∧
      (∀ g ∈ G, (X * (g.1 * X * g.inv)).trace = 0) := by
  let X := log5 (u.1 - 1)
  have hX : X ^ 5 = 0 := log5_pow5 (hunip u hu)
  have h1u : u.1 = exp5 X := by rw [exp5_log5 (hunip u hu)]; simp
  have hexp : ∀ t : ℂ, exp5GL X hX t ∈ N := fun t => exp5GL_mem_closed hNcl hu (hunip u hu) t
  have hskew : ∀ i j : Fin 5, X (rev5 j) (rev5 i) = -X i j := fun i j => by
    let c (k : ℕ) : M5 := (k.factorial : ℂ)⁻¹ • X ^ k
    let p : Polynomial ℂ :=
      (∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 5,
        Polynomial.C (((c a)ᵀ * J5 * c b) (rev5 i) j) * Polynomial.X ^ (a + b)) -
      Polynomial.C (J5 (rev5 i) j)
    have hp_ev : ∀ t : ℂ, p.eval t = 0 := fun t => by
      have hf : exp5 (t • X) = ∑ a ∈ Finset.range 5, t ^ a • c a := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, exp5, c,
          Nat.factorial, Nat.succ_eq_add_one, smul_pow, smul_smul]
        ext r s; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_zero, pow_one]
        norm_num; ring
      have hij := sub_eq_zero.mpr (congrFun (congrFun (hGS (hNG (hexp t))).1 (rev5 i)) j)
      change ((exp5 (t • X))ᵀ * J5 * exp5 (t • X)) (rev5 i) j - J5 (rev5 i) j = 0 at hij
      rw [hf] at hij
      simp only [Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hij
      simp only [p, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hij]; congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [pow_add]; ring
    have hc1 := congrArg (fun r => r.coeff 1) (poly_eq_zero_of_forall_eval hp_ev)
    simp only [p, Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero] at hc1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add] at hc1
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, sub_zero] at hc1
    simp only [c, pow_zero, pow_one, Nat.factorial, Nat.mul_one, Nat.cast_one, inv_one, one_smul,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, J5_mul, mul_J5,
      Matrix.transpose_apply, rev5_rev5] at hc1
    linear_combination hc1
  refine ⟨X, hX, h1u, hskew, hexp, fun g hg => ?_⟩
  let Y : M5 := g.1 * X * g.inv
  have hY : Y ^ 5 = 0 := by
    have : ∀ k : ℕ, Y ^ k = g.1 * X ^ k * g.inv := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        calc Y ^ (k + 1) = (g.1 * X ^ k * g.inv) * (g.1 * X * g.inv) := by rw [pow_succ, ih]
          _ = g.1 * (X ^ k * ((g.inv * g.1) * X)) * g.inv := by simp only [Matrix.mul_assoc]
          _ = g.1 * X ^ (k + 1) * g.inv := by rw [g.inv_val, Matrix.one_mul, ← pow_succ]
    rw [this 5, hX]; simp
  have hconj : ∀ t : ℂ, (g * exp5GL X hX t * g⁻¹).1 = exp5 (t • Y) := fun t => by
    have hpow : ∀ k : ℕ, g.1 * X ^ k * g.inv = Y ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        calc g.1 * X ^ (k + 1) * g.inv
            = g.1 * (X ^ k * ((g.inv * g.1) * X)) * g.inv := by rw [g.inv_val, Matrix.one_mul, ← pow_succ]
          _ = (g.1 * X ^ k * g.inv) * Y := by simp only [Y, Matrix.mul_assoc]
          _ = Y ^ (k + 1) := by rw [ih, pow_succ]
    change g.1 * exp5 (t • X) * g.inv = exp5 (t • Y)
    have h1 := hpow 1; rw [pow_one, pow_one] at h1
    simp only [exp5, smul_pow, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, g.val_inv, h1, hpow]
  have htr_const : ∀ t : ℂ, (exp5 (t • X) * exp5 (t • Y)).trace = 5 := fun t => by
    let w : GL5 := exp5GL X hX t * (g * exp5GL X hX t * g⁻¹)
    have hwN : w ∈ N := N.mul_mem (hexp t) (hnorm g hg _ (hexp t))
    have hwu : (w.1 - 1) ^ 5 = 0 := hunip w hwN
    have htr0 := trace_eq_zero_of_pow5 hwu
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at htr0
    have hval : w.1 = exp5 (t • X) * exp5 (t • Y) := by
      change (exp5GL X hX t).1 * (g * exp5GL X hX t * g⁻¹).1 = _
      rw [hconj]; rfl
    rw [← hval]; exact sub_eq_zero.mp (by simpa using htr0)
  let c (k : ℕ) (Z : M5) : M5 := (k.factorial : ℂ)⁻¹ • Z ^ k
  let q : Polynomial ℂ :=
    (∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 5,
      Polynomial.C ((c a X * c b Y).trace) * Polynomial.X ^ (a + b)) - Polynomial.C 5
  have hq_ev : ∀ t : ℂ, q.eval t = 0 := fun t => by
    have hf : ∀ Z : M5, exp5 (t • Z) = ∑ a ∈ Finset.range 5, t ^ a • c a Z := fun Z => by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, exp5, c, Nat.factorial, smul_pow, smul_smul]
      ext r s; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_zero, pow_one]; norm_num; ring
    have ht := sub_eq_zero.mpr (htr_const t)
    rw [hf X, hf Y, Finset.sum_mul] at ht
    simp only [Finset.mul_sum, Matrix.trace_sum, smul_mul_assoc, mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul] at ht
    simp only [q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← ht]; congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [pow_add]; ring
  have hq0 := poly_eq_zero_of_forall_eval hq_ev
  have hc2 := congrArg (fun r => r.coeff 2) hq0
  simp only [q, Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero] at hc2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add] at hc2
  simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, sub_zero] at hc2
  simp only [c, pow_zero, pow_one, Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd,
    Nat.reduceMul, Nat.cast_one, inv_one, one_smul, smul_mul_assoc, mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at hc2
  have hX2 : (X ^ 2).trace = 0 := trace_eq_zero_of_pow5 (by rw [← pow_mul]; exact pow_eq_zero_ge5 hX (by omega))
  have hY2 : (Y ^ 2).trace = 0 := trace_eq_zero_of_pow5 (by rw [← pow_mul]; exact pow_eq_zero_ge5 hY (by omega))
  rw [hX2, hY2] at hc2; linear_combination hc2

private noncomputable def p04 : GL5 where
  val := J5
  inv := J5
  val_inv := J5_mul_J5
  inv_val := J5_mul_J5

private lemma p04_mem_SO5 : p04 ∈ SO5 := by
  refine ⟨by simp [p04, J5_transpose, J5_mul_J5], ?_⟩
  let σ : Equiv.Perm (Fin 5) := ⟨rev5, rev5, rev5_rev5, rev5_rev5⟩
  have heq : J5 = (1 : M5).submatrix σ id := by ext i j; simp [J5_apply, σ, Matrix.one_apply, eq_comm]
  have hsw : σ = Equiv.swap (0 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 3 := by ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hs : Equiv.Perm.sign σ = 1 := by
    rw [hsw, map_mul, Equiv.Perm.sign_swap (by omega), Equiv.Perm.sign_swap (by omega)]; norm_num
  change J5.det = 1; rw [heq, Matrix.det_permute, hs]; simp

private noncomputable def p13Mat : M5 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 3 then 1 else if i = 2 ∧ j = 2 then -1
    else if i = 3 ∧ j = 1 then 1 else if i = 4 ∧ j = 4 then 1 else 0

private noncomputable def p13 : GL5 where
  val := p13Mat
  inv := p13Mat
  val_inv := by
    apply eq_of_forall_mulVec; intro v; rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [p13Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  inv_val := by
    apply eq_of_forall_mulVec; intro v; rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [p13Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

private lemma p13_mem_H : p13 ∈ Hsub := by
  refine ⟨⟨?_, ?_⟩, fun i hi => by rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> first | exact (hi rfl).elim | simp [p13, p13Mat],
    fun i hi => by rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> first | exact (hi rfl).elim | simp [p13, p13Mat]⟩
  · have ht : p13Matᵀ = p13Mat := by
      ext i j
      rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl
      · rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl <;> simp [p13Mat]
      · rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl <;> simp [p13Mat]
      · rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl <;> simp [p13Mat]
      · rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl <;> simp [p13Mat]
      · rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl <;> simp [p13Mat]
    change p13Matᵀ * J5 * p13Mat = J5; rw [ht]
    apply eq_of_forall_mulVec; intro v; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [p13Mat, J5_apply, rev5, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  · let σ : Equiv.Perm (Fin 5) := Equiv.swap 1 3
    let d : Fin 5 → ℂ := ![1, 1, -1, 1, 1]
    have heq : p13Mat = Matrix.diagonal d * (1 : M5).submatrix σ id := by
      ext i j; rw [Matrix.diagonal_mul]
      simp only [p13Mat, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, σ,
        Equiv.swap_apply_def]
      rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl
      · rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl <;> simp [d]
      · rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl <;> simp [d]
      · rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl <;> simp [d]
      · rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl <;> simp [d]
      · rcases fin5_eq j with rfl | rfl | rfl | rfl | rfl <;> simp [d]
    change p13Mat.det = 1
    rw [heq, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_five, Matrix.det_permute,
      Equiv.Perm.sign_swap (by omega)]
    simp [d]

private lemma diag_nilp_zero {X : M5} (hX : X ^ 5 = 0) (hdiag : ∀ i j, i ≠ j → X i j = 0) :
    X = 0 := by
  have hd : X = Matrix.diagonal (fun i => X i i) := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, hdiag i j h]
  rw [hd, Matrix.diagonal_pow] at hX
  ext i j; by_cases h : i = j
  · subst h
    have hi := congrFun (congrFun hX i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply] at hi
    exact eq_zero_of_pow_eq_zero hi
  · exact hdiag i j h

private lemma isReductive_SO5 : IsConnectedReductiveGroup SO5 := by
  refine ⟨isConnected_SO5, fun N hNG hNc hnorm hunip => ?_⟩
  rw [eq_bot_iff]; intro u hu; rw [Subgroup.mem_bot]
  obtain ⟨X, hX, h1u, hsk, _, htr⟩ := unipotent_normal_trace_zero hNG le_rfl hNc.1 hnorm hunip hu
  have hanti : ∀ i : Fin 5, X i (rev5 i) = 0 := fun i => by
    have := hsk i (rev5 i); rw [rev5_rev5] at this; linear_combination this / 2
  have hsk_all : ∀ i j : Fin 5, i + j = i + j → X (rev5 j) (rev5 i) = -X i j :=
    fun i j _ => hsk i j
  let q : Polynomial ℂ :=
    Polynomial.C (-2 * X 0 3 ^ 2) +
    Polynomial.C (-2 * X 0 2 ^ 2) * Polynomial.X +
    Polynomial.C (-2 * X 0 1 ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (-2 * X 1 2 ^ 2) * Polynomial.X ^ 3 +
    Polynomial.C (-2 * (X 0 0 ^ 2 + X 1 1 ^ 2)) * Polynomial.X ^ 4 +
    Polynomial.C (-2 * X 2 1 ^ 2) * Polynomial.X ^ 5 +
    Polynomial.C (-2 * X 1 0 ^ 2) * Polynomial.X ^ 6 +
    Polynomial.C (-2 * X 2 0 ^ 2) * Polynomial.X ^ 7 +
    Polynomial.C (-2 * X 3 0 ^ 2) * Polynomial.X ^ 8
  have hq_ev : ∀ t : ℂˣ, q.eval (t : ℂ) = 0 := fun t => by
    let g : GL5 := torus (t ^ 3) t * p04
    have hg : g ∈ SO5 := SO5.mul_mem (torus_mem_SO5 _ _) p04_mem_SO5
    let dv : Fin 5 → ℂ := ![(t : ℂ) ^ 3, (t : ℂ), 1, ((t : ℂ))⁻¹, ((t : ℂ) ^ 3)⁻¹]
    let dvi : Fin 5 → ℂ := ![((t : ℂ) ^ 3)⁻¹, ((t : ℂ))⁻¹, 1, (t : ℂ), (t : ℂ) ^ 3]
    have htd : (torus (t ^ 3) t).1 = Matrix.diagonal dv := by
      ext a b; by_cases h : a = b
      · subst h; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp [torus, dv, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      · simp [torus, Matrix.diagonal, h]
    have htdi : (torus (t ^ 3) t).inv = Matrix.diagonal dvi := by
      ext a b; by_cases h : a = b
      · subst h; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp [torus, dvi, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      · simp [torus, Matrix.diagonal, h]
    have hg_eq : g.1 = Matrix.diagonal dv * J5 := by change (torus (t ^ 3) t).1 * J5 = _; rw [htd]
    have hg_inv : g.inv = g.1 := by
      change J5 * (torus (t ^ 3) t).inv = _; rw [htdi, hg_eq]
      ext i j; rw [J5_mul, Matrix.diagonal_mul, Matrix.diagonal_apply, J5_apply]
      have hdvr : dvi (rev5 i) = dv i := by rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hdvr]; by_cases h : j = rev5 i <;> simp [h, eq_comm]
    have ht0 := htr g hg
    rw [hg_inv] at ht0
    have ht_ne : (t : ℂ) ≠ 0 := t.ne_zero
    have h44 := hsk 0 0; have h33 := hsk 1 1; have h22 := hanti 2
    have h04 := hanti 0; have h13 := hanti 1; have h31 := hanti 3; have h40 := hanti 4
    have h34 := hsk 0 1; have h43 := hsk 1 0; have h24 := hsk 0 2; have h42 := hsk 2 0
    have h14 := hsk 0 3; have h41 := hsk 3 0; have h23 := hsk 1 2; have h32 := hsk 2 1
    have hrev_simp : rev5 0 = 4 ∧ rev5 1 = 3 ∧ rev5 2 = 2 ∧ rev5 3 = 1 ∧ rev5 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [hrev_simp.1, hrev_simp.2.1, hrev_simp.2.2.1, hrev_simp.2.2.2.1, hrev_simp.2.2.2.2] at h44 h33 h22 h04 h13 h31 h40 h34 h43 h24 h42 h14 h41 h23 h32
    have hgXg : ∀ j i : Fin 5, (g.1 * X * g.1) j i = -(dv j * dv (rev5 i)) * X i j := fun j i => by
      have h1 : (Matrix.diagonal dv * J5 * X * (Matrix.diagonal dv * J5)) j i =
          dv j * (X (rev5 j) (rev5 i) * dv (rev5 i)) := by
        simp only [Matrix.mul_assoc, Matrix.diagonal_mul, J5_mul]
        rw [← Matrix.mul_assoc X, mul_J5, Matrix.mul_diagonal]
      rw [hg_eq, h1, hsk i j]
      ring
    have htr25 : (X * (g.1 * X * g.1)).trace =
        ∑ i : Fin 5, ∑ j : Fin 5, -(dv j * dv (rev5 i)) * X i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hgXg]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hval : (t : ℂ) ^ 4 * (X * (g.1 * X * g.1)).trace = q.eval (t : ℂ) := by
      set τ : ℂ := (t : ℂ)
      have hrow : ∀ i : Fin 5, (∑ j : Fin 5, -(dv j * dv (rev5 i)) * X i j ^ 2) =
          -(dv (rev5 i)) * (τ ^ 3 * X i 0 ^ 2 + τ * X i 1 ^ 2 + X i 2 ^ 2 +
            τ⁻¹ * X i 3 ^ 2 + (τ ^ 3)⁻¹ * X i 4 ^ 2) := fun i => by
        simp only [Fin.sum_univ_five, dv, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; ring
      have hr0 : τ ^ 4 * (∑ j : Fin 5, -(dv j * dv (rev5 0)) * X 0 j ^ 2) =
          -(τ ^ 4 * X 0 0 ^ 2 + τ ^ 2 * X 0 1 ^ 2 + τ * X 0 2 ^ 2 + X 0 3 ^ 2) := by
        rw [hrow 0]; have hrv : rev5 0 = 4 := rfl; rw [hrv]; simp only [dv, Fin.isValue, Matrix.cons_val, h04]; field_simp; ring
      have hr1 : τ ^ 4 * (∑ j : Fin 5, -(dv j * dv (rev5 1)) * X 1 j ^ 2) =
          -(τ ^ 6 * X 1 0 ^ 2 + τ ^ 4 * X 1 1 ^ 2 + τ ^ 3 * X 1 2 ^ 2 + X 0 3 ^ 2) := by
        rw [hrow 1]; have hrv : rev5 1 = 3 := rfl; rw [hrv]; simp only [dv, Fin.isValue, Matrix.cons_val, h13, h14]; field_simp; ring
      have hr2 : τ ^ 4 * (∑ j : Fin 5, -(dv j * dv (rev5 2)) * X 2 j ^ 2) =
          -(τ ^ 7 * X 2 0 ^ 2 + τ ^ 5 * X 2 1 ^ 2 + τ ^ 3 * X 1 2 ^ 2 + τ * X 0 2 ^ 2) := by
        rw [hrow 2]; have hrv : rev5 2 = 2 := rfl; rw [hrv]; simp only [dv, Fin.isValue, Matrix.cons_val, h22, h23, h24]; field_simp; ring
      have hr3 : τ ^ 4 * (∑ j : Fin 5, -(dv j * dv (rev5 3)) * X 3 j ^ 2) =
          -(τ ^ 8 * X 3 0 ^ 2 + τ ^ 5 * X 2 1 ^ 2 + τ ^ 4 * X 1 1 ^ 2 + τ ^ 2 * X 0 1 ^ 2) := by
        rw [hrow 3]; have hrv : rev5 3 = 1 := rfl; rw [hrv]; have hdv1 : dv 1 = τ := rfl; rw [hdv1]; simp only [h31, h32, h33, h34]; field_simp; ring
      have hr4 : τ ^ 4 * (∑ j : Fin 5, -(dv j * dv (rev5 4)) * X 4 j ^ 2) =
          -(τ ^ 8 * X 3 0 ^ 2 + τ ^ 7 * X 2 0 ^ 2 + τ ^ 6 * X 1 0 ^ 2 + τ ^ 4 * X 0 0 ^ 2) := by
        rw [hrow 4]; have hrv : rev5 4 = 0 := rfl; rw [hrv]; simp only [dv, Fin.isValue, Matrix.cons_val_zero, h40, h41, h42, h43, h44]; field_simp; ring
      rw [htr25, Fin.sum_univ_five, mul_add, mul_add, mul_add, mul_add, hr0, hr1, hr2, hr3, hr4]
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]; ring
    rw [← hval, ht0, mul_zero]
  have hq0 := poly_eq_zero_of_forall_unit hq_ev
  have hkill : ∀ d : ℕ, q.coeff d = 0 := fun d => by rw [hq0]; simp
  have hx03 : X 0 3 = 0 := by have := hkill 0; simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at this; norm_num at this; exact this
  have hx02 : X 0 2 = 0 := by have := hkill 1; simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at this; norm_num at this; exact this
  have hx01 : X 0 1 = 0 := by have := hkill 2; simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at this; norm_num at this; exact this
  have hx12 : X 1 2 = 0 := by have := hkill 3; simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at this; norm_num at this; exact this
  have hx21 : X 2 1 = 0 := by have := hkill 5; simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at this; norm_num at this; exact this
  have hx10 : X 1 0 = 0 := by have := hkill 6; simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at this; norm_num at this; exact this
  have hx20 : X 2 0 = 0 := by have := hkill 7; simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at this; norm_num at this; exact this
  have hx30 : X 3 0 = 0 := by have := hkill 8; simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at this; norm_num at this; exact this
  have hX0 : X = 0 := by
    have h04 := hanti 0; have h13 := hanti 1; have h31 := hanti 3; have h40 := hanti 4
    have h34 := hsk 0 1; have h43 := hsk 1 0; have h24 := hsk 0 2; have h42 := hsk 2 0
    have h14 := hsk 0 3; have h41 := hsk 3 0; have h23 := hsk 1 2; have h32 := hsk 2 1
    have hrs : rev5 0 = 4 ∧ rev5 1 = 3 ∧ rev5 2 = 2 ∧ rev5 3 = 1 ∧ rev5 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [hrs.1, hrs.2.1, hrs.2.2.1, hrs.2.2.2.1, hrs.2.2.2.2] at h04 h13 h31 h40 h34 h43 h24 h42 h14 h41 h23 h32
    refine diag_nilp_zero hX fun i j hij => ?_
    have h34' : X 3 4 = 0 := by rw [h34, hx01, neg_zero]
    have h43' : X 4 3 = 0 := by rw [h43, hx10, neg_zero]
    have h24' : X 2 4 = 0 := by rw [h24, hx02, neg_zero]
    have h42' : X 4 2 = 0 := by rw [h42, hx20, neg_zero]
    have h14' : X 1 4 = 0 := by rw [h14, hx03, neg_zero]
    have h41' : X 4 1 = 0 := by rw [h41, hx30, neg_zero]
    have h23' : X 2 3 = 0 := by rw [h23, hx12, neg_zero]
    have h32' : X 3 2 = 0 := by rw [h32, hx21, neg_zero]
    clear q hq_ev hq0 hkill hsk_all hrs htr
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => exact hx01 | ⟨0, _⟩, ⟨2, _⟩ => exact hx02
    | ⟨0, _⟩, ⟨3, _⟩ => exact hx03 | ⟨0, _⟩, ⟨4, _⟩ => exact h04
    | ⟨1, _⟩, ⟨0, _⟩ => exact hx10 | ⟨1, _⟩, ⟨2, _⟩ => exact hx12
    | ⟨1, _⟩, ⟨3, _⟩ => exact h13  | ⟨1, _⟩, ⟨4, _⟩ => exact h14'
    | ⟨2, _⟩, ⟨0, _⟩ => exact hx20 | ⟨2, _⟩, ⟨1, _⟩ => exact hx21
    | ⟨2, _⟩, ⟨3, _⟩ => exact h23' | ⟨2, _⟩, ⟨4, _⟩ => exact h24'
    | ⟨3, _⟩, ⟨0, _⟩ => exact hx30 | ⟨3, _⟩, ⟨1, _⟩ => exact h31
    | ⟨3, _⟩, ⟨2, _⟩ => exact h32' | ⟨3, _⟩, ⟨4, _⟩ => exact h34'
    | ⟨4, _⟩, ⟨0, _⟩ => exact h40  | ⟨4, _⟩, ⟨1, _⟩ => exact h41'
    | ⟨4, _⟩, ⟨2, _⟩ => exact h42' | ⟨4, _⟩, ⟨3, _⟩ => exact h43'
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ =>
        exact (hij rfl).elim
    | ⟨_ + 5, _⟩, _ | _, ⟨_ + 5, _⟩ => omega
  ext i j
  rw [h1u, hX0]; simp [exp5]

private lemma isReductive_Hsub : IsConnectedReductiveGroup Hsub := by
  refine ⟨isConnected_Hsub, fun N hNH hNc hnorm hunip => ?_⟩
  rw [eq_bot_iff]; intro u hu; rw [Subgroup.mem_bot]
  obtain ⟨X, hX, h1u, hsk, hexp, htr⟩ := unipotent_normal_trace_zero hNH Hsub_le_SO5 hNc.1 hnorm hunip hu
  have hanti : ∀ i : Fin 5, X i (rev5 i) = 0 := fun i => by
    have := hsk i (rev5 i); rw [rev5_rev5] at this; linear_combination this / 2
  have hXH_entry : ∀ i j : Fin 5,
      ((i ≠ 0 ∧ j = 0) ∨ (i ≠ 4 ∧ j = 4) ∨ (i = 0 ∧ j ≠ 0) ∨ (i = 4 ∧ j ≠ 4)) →
      X i j = 0 := fun i j hcond => by
    let r : Polynomial ℂ :=
      Polynomial.C ((1 : M5) i j) + Polynomial.C (X i j) * Polynomial.X +
        Polynomial.C ((1 / 2 : ℂ) * (X ^ 2) i j) * Polynomial.X ^ 2 +
        Polynomial.C ((1 / 6 : ℂ) * (X ^ 3) i j) * Polynomial.X ^ 3 +
        Polynomial.C ((1 / 24 : ℂ) * (X ^ 4) i j) * Polynomial.X ^ 4
    have hr_ev : ∀ t : ℂ, r.eval t = 0 := fun t => by
      have hH := hNH (hexp t)
      obtain ⟨_, _, _, hr0, hr4⟩ := H_row_zero hH.1 hH.2
      have hz : (exp5 (t • X)) i j = 0 := by
        rcases hcond with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
        · exact hH.2.1 i h1
        · exact hH.2.2 i h1
        · exact hr0 j h1
        · exact hr4 j h1
      rw [← hz]; simp [r, exp5, smul_pow]; ring
    have hc1 := congrArg (fun q => q.coeff 1) (poly_eq_zero_of_forall_eval hr_ev)
    simp only [r, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc1
    norm_num at hc1; exact hc1
  let q : Polynomial ℂ :=
    Polynomial.C (2 * X 1 2 ^ 2) +
    Polynomial.C (-2 * X 1 1 ^ 2) * Polynomial.X +
    Polynomial.C (2 * X 2 1 ^ 2) * Polynomial.X ^ 2
  have hq_ev : ∀ t : ℂˣ, q.eval (t : ℂ) = 0 := fun t => by
    let g : GL5 := torus 1 t * p13
    have hg : g ∈ Hsub := Hsub.mul_mem (torus_mem_H 1 t) p13_mem_H
    have hg_inv : g.inv = g.1 := by
      apply eq_of_forall_mulVec; intro v
      change (p13.inv * (torus 1 t).inv) *ᵥ v = ((torus 1 t).1 * p13.1) *ᵥ v
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;>
        simp [p13, p13Mat, torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Units.val_inv_eq_inv_val]
    have ht0 := htr g hg; rw [hg_inv] at ht0
    have ht_ne : (t : ℂ) ≠ 0 := t.ne_zero
    have h33 := hsk 1 1; have h22 := hanti 2; have h13 := hanti 1; have h31 := hanti 3
    have h23 := hsk 1 2; have h32 := hsk 2 1
    have hrs : rev5 0 = 4 ∧ rev5 1 = 3 ∧ rev5 2 = 2 ∧ rev5 3 = 1 ∧ rev5 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [hrs.2.1, hrs.2.2.1, hrs.2.2.2.1] at h33 h22 h13 h31 h23 h32
    have hz : ∀ i j : Fin 5, (i = 0 ∧ j ≠ 0) → X i j = 0 := fun i j h =>
      hXH_entry i j (Or.inr (Or.inr (Or.inl h)))
    let dv : Fin 5 → ℂ := ![1, (t : ℂ), 1, ((t : ℂ))⁻¹, 1]
    let sg : Fin 5 → ℂ := ![1, 1, -1, 1, 1]
    let π : Fin 5 → Fin 5 := ![0, 3, 2, 1, 4]
    have hp13_mul : ∀ A : M5, ∀ a b, (p13Mat * A) a b = sg a * A (π a) b := fun A a b => by
      rw [Matrix.mul_apply, Fin.sum_univ_five]
      rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp [p13Mat, sg, π]
    have hmul_p13 : ∀ A : M5, ∀ a b, (A * p13Mat) a b = sg b * A a (π b) := fun A a b => by
      rw [Matrix.mul_apply, Fin.sum_univ_five]
      rcases fin5_eq b with rfl | rfl | rfl | rfl | rfl <;> simp [p13Mat, sg, π]
    have hgXg : ∀ j i : Fin 5, (g.1 * X * g.1) j i =
        dv j * sg j * dv (π i) * sg i * X (π j) (π i) := fun j i => by
      have hg_eq : g.1 = Matrix.diagonal dv * p13Mat := by
        change (torus 1 t).1 * p13Mat = _; congr 1
        change Matrix.diagonal _ = Matrix.diagonal dv; congr 1; ext a; rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp [dv, Units.val_inv_eq_inv_val]
      simp only [hg_eq, Matrix.mul_assoc, Matrix.diagonal_mul, hp13_mul]
      rw [← Matrix.mul_assoc X, hmul_p13, Matrix.mul_diagonal]; ring
    have htr25 : (X * (g.1 * X * g.1)).trace =
        ∑ i : Fin 5, ∑ j : Fin 5, X i j * (dv j * sg j * dv (π i) * sg i * X (π j) (π i)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hgXg]
    have hval : (t : ℂ) * (X * (g.1 * X * g.1)).trace = q.eval (t : ℂ) := by
      rw [htr25]
      have h10 := hXH_entry 1 0 (Or.inl ⟨by omega, rfl⟩); have h20 := hXH_entry 2 0 (Or.inl ⟨by omega, rfl⟩)
      have h30 := hXH_entry 3 0 (Or.inl ⟨by omega, rfl⟩); have h40 := hXH_entry 4 0 (Or.inl ⟨by omega, rfl⟩)
      have h04 := hXH_entry 0 4 (Or.inr (Or.inl ⟨by omega, rfl⟩)); have h14 := hXH_entry 1 4 (Or.inr (Or.inl ⟨by omega, rfl⟩))
      have h24 := hXH_entry 2 4 (Or.inr (Or.inl ⟨by omega, rfl⟩)); have h34 := hXH_entry 3 4 (Or.inr (Or.inl ⟨by omega, rfl⟩))
      have h01 := hXH_entry 0 1 (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))); have h02 := hXH_entry 0 2 (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
      have h03 := hXH_entry 0 3 (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))); have h41 := hXH_entry 4 1 (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
      have h42 := hXH_entry 4 2 (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))); have h43 := hXH_entry 4 3 (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
      have h44 := hsk 0 0; have h00 : X 0 0 = 0 := by
        have htrX : X.trace = 0 := trace_eq_zero_of_pow5 hX
        clear htrX
        have h00' : X 0 0 ^ 5 = 0 := by
          have hd : X 0 0 ^ 5 = (X ^ 5) 0 0 := by
            have hc : ∀ k : ℕ, (X ^ k) 0 0 = X 0 0 ^ k := fun k => by
              induction k with
              | zero => simp
              | succ k ih =>
                rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_five, h10, h20, h30, h40, ih]; ring
            exact (hc 5).symm
          rw [hd, hX]; rfl
        exact eq_zero_of_pow_eq_zero h00'
      have h44' : X 4 4 = 0 := by change X 4 4 = -X 0 0 at h44; rw [h44, h00, neg_zero]
      clear h44; rename' h44' => h44
      have hr0 : (∑ j : Fin 5, X 0 j * (dv j * sg j * dv (π 0) * sg 0 * X (π j) (π 0))) = 0 := by
        simp [Fin.sum_univ_five, h00, h01, h02, h03, h04]
      have hr4 : (∑ j : Fin 5, X 4 j * (dv j * sg j * dv (π 4) * sg 4 * X (π j) (π 4))) = 0 := by
        simp [Fin.sum_univ_five, h40, h41, h42, h43, h44]
      have hr1 : (t : ℂ) * (∑ j : Fin 5, X 1 j * (dv j * sg j * dv (π 1) * sg 1 * X (π j) (π 1))) =
          -(t : ℂ) * X 1 1 ^ 2 + X 1 2 ^ 2 := by
        simp only [Fin.sum_univ_five, dv, sg, π, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, h10, h13, h14, h33, h23]; field_simp; ring
      have hr2 : (t : ℂ) * (∑ j : Fin 5, X 2 j * (dv j * sg j * dv (π 2) * sg 2 * X (π j) (π 2))) =
          (t : ℂ) ^ 2 * X 2 1 ^ 2 + X 1 2 ^ 2 := by
        simp only [Fin.sum_univ_five, dv, sg, π, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, h20, h22, h24, h32, h23]; field_simp; ring
      have hr3 : (t : ℂ) * (∑ j : Fin 5, X 3 j * (dv j * sg j * dv (π 3) * sg 3 * X (π j) (π 3))) =
          (t : ℂ) ^ 2 * X 2 1 ^ 2 - (t : ℂ) * X 1 1 ^ 2 := by
        simp only [Fin.sum_univ_five, dv, sg, π, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, h30, h31, h34, h32, h33]; field_simp; ring
      rw [Fin.sum_univ_five, hr0, hr4, zero_add, add_zero, mul_add, mul_add, hr1, hr2, hr3]
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]; ring
    rw [← hval, ht0, mul_zero]
  have hq0 := poly_eq_zero_of_forall_unit hq_ev
  have hx12 : X 1 2 = 0 := by
    have := congrArg (fun r => r.coeff 0) hq0
    simp only [q, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at this
    norm_num at this; exact this
  have hx21 : X 2 1 = 0 := by
    have := congrArg (fun r => r.coeff 2) hq0
    simp only [q, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at this
    norm_num at this; exact this
  have hX0 : X = 0 := diag_nilp_zero hX fun i j hij => by
    have h13 := hanti 1; have h31 := hanti 3; have h23 := hsk 1 2; have h32 := hsk 2 1
    have h10 := hXH_entry 1 0 (Or.inl ⟨by omega, rfl⟩); have h20 := hXH_entry 2 0 (Or.inl ⟨by omega, rfl⟩)
    have h30 := hXH_entry 3 0 (Or.inl ⟨by omega, rfl⟩); have h40 := hXH_entry 4 0 (Or.inl ⟨by omega, rfl⟩)
    have h04 := hXH_entry 0 4 (Or.inr (Or.inl ⟨by omega, rfl⟩)); have h14 := hXH_entry 1 4 (Or.inr (Or.inl ⟨by omega, rfl⟩))
    have h24 := hXH_entry 2 4 (Or.inr (Or.inl ⟨by omega, rfl⟩)); have h34 := hXH_entry 3 4 (Or.inr (Or.inl ⟨by omega, rfl⟩))
    have h01 := hXH_entry 0 1 (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))); have h02 := hXH_entry 0 2 (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
    have h03 := hXH_entry 0 3 (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))); have h41 := hXH_entry 4 1 (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
    have h42 := hXH_entry 4 2 (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))); have h43 := hXH_entry 4 3 (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
    have h23' : X 2 3 = 0 := by change X 2 3 = -X 1 2 at h23; rw [h23, hx12, neg_zero]
    have h32' : X 3 2 = 0 := by change X 3 2 = -X 2 1 at h32; rw [h32, hx21, neg_zero]
    have h13' : X 1 3 = 0 := hanti 1
    have h31' : X 3 1 = 0 := hanti 3
    clear q hq_ev hq0 hXH_entry htr hexp
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => exact h01  | ⟨0, _⟩, ⟨2, _⟩ => exact h02
    | ⟨0, _⟩, ⟨3, _⟩ => exact h03  | ⟨0, _⟩, ⟨4, _⟩ => exact h04
    | ⟨1, _⟩, ⟨0, _⟩ => exact h10  | ⟨1, _⟩, ⟨2, _⟩ => exact hx12
    | ⟨1, _⟩, ⟨3, _⟩ => exact h13' | ⟨1, _⟩, ⟨4, _⟩ => exact h14
    | ⟨2, _⟩, ⟨0, _⟩ => exact h20  | ⟨2, _⟩, ⟨1, _⟩ => exact hx21
    | ⟨2, _⟩, ⟨3, _⟩ => exact h23' | ⟨2, _⟩, ⟨4, _⟩ => exact h24
    | ⟨3, _⟩, ⟨0, _⟩ => exact h30  | ⟨3, _⟩, ⟨1, _⟩ => exact h31'
    | ⟨3, _⟩, ⟨2, _⟩ => exact h32' | ⟨3, _⟩, ⟨4, _⟩ => exact h34
    | ⟨4, _⟩, ⟨0, _⟩ => exact h40  | ⟨4, _⟩, ⟨1, _⟩ => exact h41
    | ⟨4, _⟩, ⟨2, _⟩ => exact h42  | ⟨4, _⟩, ⟨3, _⟩ => exact h43
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ =>
        exact (hij rfl).elim
    | ⟨_ + 5, _⟩, _ | _, ⟨_ + 5, _⟩ => omega
  ext i j
  rw [h1u, hX0]; simp [exp5]

/-! ### 6. Luna wonderful compactification `X = Bl_Δ(Q₃ × Q₃)` of `H \ SO₅(ℂ)` -/

private abbrev Idx4 := Fin 5 × Fin 5 × Fin 5 × Fin 5

private noncomputable def eIdx : Idx4 ≃ Fin 625 :=
  ((Equiv.refl (Fin 5)).prodCongr
    (((Equiv.refl (Fin 5)).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans
    (finProdFinEquiv.trans (finCongr (by norm_num)))

private abbrev P625 := Projectivization ℂ (Fin 625 → ℂ)

private noncomputable def tensor4Mat (A : M5) : Matrix (Fin 625) (Fin 625) ℂ :=
  Matrix.of fun m m' =>
    let (a, b, i, j) := eIdx.symm m
    let (a', b', i', j') := eIdx.symm m'
    A a a' * A b b' * A i i' * A j j'

private lemma tensor4Mat_one : tensor4Mat 1 = 1 := by
  ext m m'
  simp only [tensor4Mat, Matrix.of_apply, Matrix.one_apply]
  rcases hm : eIdx.symm m with ⟨a, b, i, j⟩
  rcases hm' : eIdx.symm m' with ⟨a', b', i', j'⟩
  by_cases h : m = m'
  · subst h; rw [hm] at hm'; cases hm'; simp
  · have hne : ¬ (a = a' ∧ b = b' ∧ i = i' ∧ j = j') := by
      rintro ⟨rfl, rfl, rfl, rfl⟩; exact h (eIdx.symm.injective (hm.trans hm'.symm))
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hi : i = i' <;>
      by_cases hj : j = j' <;> simp_all

private lemma tensor4Mat_mul (A B : M5) : tensor4Mat (A * B) = tensor4Mat A * tensor4Mat B := by
  ext m m'
  simp only [tensor4Mat, Matrix.mul_apply, Matrix.of_apply]
  rcases eIdx.symm m with ⟨a, b, i, j⟩
  rcases eIdx.symm m' with ⟨a', b', i', j'⟩
  rw [← Equiv.sum_comp eIdx]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  have hsw : ∀ (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℂ),
      (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, f a₁ a₂ a₃ a₄) = (∑ a₄, ∑ a₃, ∑ a₂, ∑ a₁, f a₁ a₂ a₃ a₄) := fun f =>
    calc (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, f a₁ a₂ a₃ a₄)
        = ∑ a₁, ∑ a₂, ∑ a₄, ∑ a₃, f a₁ a₂ a₃ a₄ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₁, ∑ a₄, ∑ a₂, ∑ a₃, f a₁ a₂ a₃ a₄ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₄, ∑ a₁, ∑ a₂, ∑ a₃, f a₁ a₂ a₃ a₄ := Finset.sum_comm
      _ = ∑ a₄, ∑ a₁, ∑ a₃, ∑ a₂, f a₁ a₂ a₃ a₄ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₄, ∑ a₃, ∑ a₁, ∑ a₂, f a₁ a₂ a₃ a₄ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₄, ∑ a₃, ∑ a₂, ∑ a₁, f a₁ a₂ a₃ a₄ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hsw]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
    Finset.sum_congr rfl fun k₃ _ => Finset.sum_congr rfl fun k₄ _ => by ring

private noncomputable def repSO5 (g : GL5) : Matrix.GeneralLinearGroup (Fin 625) ℂ where
  val := tensor4Mat g.1
  inv := tensor4Mat g.inv
  val_inv := by rw [← tensor4Mat_mul, g.val_inv, tensor4Mat_one]
  inv_val := by rw [← tensor4Mat_mul, g.inv_val, tensor4Mat_one]

private lemma isPolynomialRep_repSO5 : IsPolynomialRep SO5 repSO5 := by
  refine ⟨by ext m m'; simp [repSO5, tensor4Mat_one],
    fun g₁ _ g₂ _ => by ext m m'; simp [repSO5, tensor4Mat_mul], ?_⟩
  refine ⟨fun m m' =>
    let (a, b, i, j) := eIdx.symm m
    let (a', b', i', j') := eIdx.symm m'
    MvPolynomial.X (Sum.inl (a, a')) * MvPolynomial.X (Sum.inl (b, b')) *
      MvPolynomial.X (Sum.inl (i, i')) * MvPolynomial.X (Sum.inl (j, j')),
    fun g _ m m' => ?_⟩
  simp only [repSO5, tensor4Mat, Matrix.of_apply]
  rcases eIdx.symm m with ⟨a, b, i, j⟩
  rcases eIdx.symm m' with ⟨a', b', i', j'⟩
  simp [glCoords]

private lemma gl_mulVecLin_inj {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Function.Injective g.1.mulVecLin := fun _ _ h => gl_mulVec_inj g h

private lemma mk625_eq {M : ℕ} {a b : Fin M → ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a = b) :
    Projectivization.mk ℂ a ha = Projectivization.mk ℂ b hb := by
  subst h; rfl

private lemma mk625_inv_smul {M : ℕ} {a b : Fin M → ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Projectivization.mk ℂ a ha = Projectivization.mk ℂ b hb) :
    ∃ c : ℂ, c ≠ 0 ∧ a = c • b := by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ a b ha hb).mp h
  exact ⟨(u : ℂ), u.ne_zero, by rw [← Units.smul_def, hu]⟩

private lemma projRightAct_mk_gen {n M : ℕ}
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ → Matrix.GeneralLinearGroup (Fin M) ℂ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin M → ℂ) (hv : v ≠ 0)
    (hv' : (ρ g⁻¹).1 *ᵥ v ≠ 0) :
    projRightAct ρ (Projectivization.mk ℂ v hv) g =
      Projectivization.mk ℂ ((ρ g⁻¹).1 *ᵥ v) hv' := by
  have hinj : Function.Injective (Matrix.mulVecLin (ρ g⁻¹).1) :=
    fun u w h => gl_mulVec_inj (ρ g⁻¹) h
  have heq : projRightAct ρ (Projectivization.mk ℂ v hv) g =
      Projectivization.map (Matrix.mulVecLin (ρ g⁻¹).1) hinj (Projectivization.mk ℂ v hv) := rfl
  rw [heq, Projectivization.map_mk]
  rfl

private lemma projRightAct_mk (g : GL5) (v : Fin 625 → ℂ) (hv : v ≠ 0)
    (hv' : (repSO5 g⁻¹).1 *ᵥ v ≠ 0) :
    projRightAct repSO5 (Projectivization.mk ℂ v hv) g =
      Projectivization.mk ℂ ((repSO5 g⁻¹).1 *ᵥ v) hv' :=
  projRightAct_mk_gen repSO5 g v hv hv'

private lemma projRightAct_one (p : P625) : projRightAct repSO5 p 1 = p := by
  have h1 : (repSO5 (1 : GL5)⁻¹).1 = 1 := by rw [inv_one, isPolynomialRep_repSO5.1]; rfl
  induction p using Projectivization.ind with | h v hv =>
  exact (projRightAct_mk 1 v hv (by rw [h1, Matrix.one_mulVec]; exact hv)).trans
    (mk625_eq _ _ (by rw [h1, Matrix.one_mulVec]))

private lemma projRightAct_mul (p : P625) (g₁ g₂ : GL5) :
    projRightAct repSO5 (projRightAct repSO5 p g₁) g₂ = projRightAct repSO5 p (g₁ * g₂) := by
  have hmul : (repSO5 (g₁ * g₂)⁻¹).1 = (repSO5 g₂⁻¹).1 * (repSO5 g₁⁻¹).1 := by
    change tensor4Mat ((g₁ * g₂)⁻¹).1 = tensor4Mat (g₂⁻¹).1 * tensor4Mat (g₁⁻¹).1
    rw [_root_.mul_inv_rev, ← tensor4Mat_mul]; rfl
  induction p using Projectivization.ind with | h v hv =>
  have hv1 := gl_mulVec_ne_zero (repSO5 g₁⁻¹) hv
  have hv2 := gl_mulVec_ne_zero (repSO5 g₂⁻¹) hv1
  have hv12 := gl_mulVec_ne_zero (repSO5 (g₁ * g₂)⁻¹) hv
  rw [projRightAct_mk g₁ v hv hv1, projRightAct_mk g₂ _ hv1 hv2, projRightAct_mk (g₁ * g₂) v hv hv12]
  exact mk625_eq _ _ (by rw [hmul, Matrix.mulVec_mulVec])

private lemma projRightAct_rep (g : GL5) (q : P625)
    (hv' : (repSO5 g⁻¹).1 *ᵥ q.rep ≠ 0) :
    projRightAct repSO5 q g = Projectivization.mk ℂ ((repSO5 g⁻¹).1 *ᵥ q.rep) hv' := by
  conv_lhs => rw [← Projectivization.mk_rep q]
  exact projRightAct_mk g q.rep q.rep_nonzero hv'

private lemma projRightAct_inv_rep (g : GL5) (q : P625)
    (hv' : (repSO5 g).1 *ᵥ q.rep ≠ 0) :
    projRightAct repSO5 q g⁻¹ = Projectivization.mk ℂ ((repSO5 g).1 *ᵥ q.rep) hv' := by
  have := projRightAct_rep g⁻¹ q (by simpa only [inv_inv] using hv')
  exact this.trans ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by simp⟩)

private noncomputable def segreVec (v₁ v₂ e f : V5) : Fin 625 → ℂ := fun m =>
  let (a, b, i, j) := eIdx.symm m
  v₁ a * v₂ b * (e i * f j - e j * f i)

private lemma wedge_ne_zero {e f : V5} (hli : LinearIndependent ℂ ![e, f]) :
    ∃ i j : Fin 5, e i * f j - e j * f i ≠ 0 := by
  by_contra hall; push Not at hall
  have he0 : e ≠ 0 := hli.ne_zero 0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp he0
  have hfeq : f = (f i₀ / e i₀) • e := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul]
    have h := sub_eq_zero.mp (hall i₀ j)
    rw [div_mul_eq_mul_div, eq_div_iff hi₀]; linear_combination h
  have hrel : (f i₀ / e i₀) • (![e, f] 0) + (-1 : ℂ) • (![e, f] 1) = 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]; rw [← hfeq, add_neg_cancel]
  have hlin := Fintype.linearIndependent_iff.mp hli ![f i₀ / e i₀, -1]
    (by simpa [Fin.sum_univ_two] using hrel) 1
  norm_num at hlin

private lemma segreVec_ne_zero {v₁ v₂ e f : V5} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hli : LinearIndependent ℂ ![e, f]) : segreVec v₁ v₂ e f ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv₁
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hv₂
  obtain ⟨i, j, hij⟩ := wedge_ne_zero hli
  intro h
  have := congrFun h (eIdx (a, b, i, j))
  simp only [segreVec, Equiv.symm_apply_apply, Pi.zero_apply] at this
  exact mul_ne_zero (mul_ne_zero ha hb) hij this

private lemma tensor4_segre (A : M5) (v₁ v₂ e f : V5) :
    tensor4Mat A *ᵥ segreVec v₁ v₂ e f = segreVec (A *ᵥ v₁) (A *ᵥ v₂) (A *ᵥ e) (A *ᵥ f) := by
  ext m
  simp only [Matrix.mulVec, dotProduct, tensor4Mat, Matrix.of_apply, segreVec]
  rcases eIdx.symm m with ⟨a, b, i, j⟩
  rw [← Equiv.sum_comp eIdx]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hwed : ∀ k₁ k₂ : Fin 5,
      (∑ k₃ : Fin 5, ∑ k₄ : Fin 5,
        A a k₁ * A b k₂ * A i k₃ * A j k₄ * (v₁ k₁ * v₂ k₂ * (e k₃ * f k₄ - e k₄ * f k₃))) =
      (A a k₁ * v₁ k₁) * (A b k₂ * v₂ k₂) *
        ((∑ k₃ : Fin 5, A i k₃ * e k₃) * (∑ k₄ : Fin 5, A j k₄ * f k₄) -
         (∑ k₄ : Fin 5, A j k₄ * e k₄) * (∑ k₃ : Fin 5, A i k₃ * f k₃)) := fun k₁ k₂ => by
    have hL : (∑ k₃ : Fin 5, A i k₃ * e k₃) * (∑ k₄ : Fin 5, A j k₄ * f k₄) =
        ∑ k₃ : Fin 5, ∑ k₄ : Fin 5, (A i k₃ * A j k₄) * (e k₃ * f k₄) := by
      simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hR : (∑ k₄ : Fin 5, A j k₄ * e k₄) * (∑ k₃ : Fin 5, A i k₃ * f k₃) =
        ∑ k₃ : Fin 5, ∑ k₄ : Fin 5, (A i k₃ * A j k₄) * (e k₄ * f k₃) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hL, hR, ← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₃ _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun k₄ _ => by ring
  calc ∑ k₁ : Fin 5, ∑ k₂ : Fin 5, ∑ k₃ : Fin 5, ∑ k₄ : Fin 5,
        A a k₁ * A b k₂ * A i k₃ * A j k₄ * (v₁ k₁ * v₂ k₂ * (e k₃ * f k₄ - e k₄ * f k₃))
      = (∑ k₁ : Fin 5, A a k₁ * v₁ k₁) * (∑ k₂ : Fin 5, A b k₂ * v₂ k₂) *
          ((∑ k₃ : Fin 5, A i k₃ * e k₃) * (∑ k₄ : Fin 5, A j k₄ * f k₄) -
           (∑ k₄ : Fin 5, A j k₄ * e k₄) * (∑ k₃ : Fin 5, A i k₃ * f k₃)) := by
        simp only [hwed, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by rfl

private lemma isProjClosed_inter {M : ℕ} {Z₁ Z₂ : Set (Projectivization ℂ (Fin M → ℂ))}
    (h₁ : IsProjClosed Z₁) (h₂ : IsProjClosed Z₂) : IsProjClosed (Z₁ ∩ Z₂) := by
  rcases h₁ with ⟨F₁, hH₁, rfl⟩; rcases h₂ with ⟨F₂, hH₂, rfl⟩
  refine ⟨F₁ ∪ F₂, fun f hf => hf.elim (hH₁ f) (hH₂ f), ?_⟩
  ext p; simp only [mem_inter_iff, mem_ofPred, mem_union]
  exact ⟨fun ⟨a, b⟩ f hf => hf.elim (a f) (b f),
         fun h => ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩⟩

private lemma isProjClosed_union {M : ℕ} {Z₁ Z₂ : Set (Projectivization ℂ (Fin M → ℂ))}
    (h₁ : IsProjClosed Z₁) (h₂ : IsProjClosed Z₂) : IsProjClosed (Z₁ ∪ Z₂) := by
  rcases h₁ with ⟨F₁, hH₁, rfl⟩; rcases h₂ with ⟨F₂, hH₂, rfl⟩
  refine ⟨{h | ∃ f₁ ∈ F₁, ∃ f₂ ∈ F₂, h = f₁ * f₂}, ?_, ?_⟩
  · rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    rcases hH₁ f₁ hf₁ with ⟨k₁, hk₁⟩; rcases hH₂ f₂ hf₂ with ⟨k₂, hk₂⟩
    exact ⟨k₁ + k₂, hk₁.mul hk₂⟩
  · ext p; simp only [mem_union, mem_ofPred]
    refine ⟨fun h _ ⟨f₁, hf₁, f₂, hf₂, he⟩ => by
        rw [he, map_mul]; exact h.elim (fun h1 => by simp [h1 f₁ hf₁]) (fun h2 => by simp [h2 f₂ hf₂]),
      fun h => ?_⟩
    rw [or_iff_not_imp_left]; intro h1; push Not at h1
    rcases h1 with ⟨f₁, hf₁, hne⟩; intro f₂ hf₂
    exact (mul_eq_zero.mp (by rw [← map_mul]; exact h _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩)).resolve_left hne

private lemma homog_eval_smul {M k : ℕ} {f : MvPolynomial (Fin M) ℂ} (hf : f.IsHomogeneous k)
    (c : ℂ) (v : Fin M → ℂ) :
    MvPolynomial.eval (c • v) f = c ^ k * MvPolynomial.eval v f :=
  by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : (∑ i : Fin M, d i) = k := by
    have := hf (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have hcp : (∏ i : Fin M, c ^ d i) = c ^ (∑ i : Fin M, d i) := by
    simpa using (Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin M)) (fun i => d i) c)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, hcp, hdeg]
  ring

private lemma homog_sum {M k : ℕ} {α : Type*} (s : Finset α) (f : α → MvPolynomial (Fin M) ℂ)
    (hf : ∀ a ∈ s, (f a).IsHomogeneous k) : (∑ a ∈ s, f a).IsHomogeneous k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using MvPolynomial.isHomogeneous_zero (Fin M) ℂ k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma homog_eval_mk_eq_zero {M k : ℕ} {f : MvPolynomial (Fin M) ℂ}
    (hf : f.IsHomogeneous k) (v : Fin M → ℂ) (hv : v ≠ 0) :
    MvPolynomial.eval (Projectivization.mk ℂ v hv).rep f = 0 ↔ MvPolynomial.eval v f = 0 := by
  have hmk : Projectivization.mk ℂ (Projectivization.mk ℂ v hv).rep
      (Projectivization.rep_nonzero _) = Projectivization.mk ℂ v hv := Projectivization.mk_rep _
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
  have hsmul : (Projectivization.mk ℂ v hv).rep = (u : ℂ) • v := by simpa only [Units.smul_def] using hu.symm
  rw [hsmul, homog_eval_smul hf, mul_eq_zero]; simp [pow_ne_zero k u.ne_zero]

private noncomputable def tVar (a b i j : Fin 5) : MvPolynomial (Fin 625) ℂ :=
  MvPolynomial.X (eIdx (a, b, i, j))

private lemma tVar_homog (a b i j : Fin 5) : (tVar a b i j).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X ℂ _

private noncomputable def XPolys : Set (MvPolynomial (Fin 625) ℂ) :=
  {f |
    (∃ a b i j a' b' i' j', f = tVar a b i j * tVar a' b' i' j' - tVar a' b i j * tVar a b' i' j') ∨
    (∃ a b i j a' b' i' j', f = tVar a b i j * tVar a' b' i' j' - tVar a b' i j * tVar a' b i' j') ∨
    (∃ a b i j, f = tVar a b i j + tVar a b j i) ∨
    (∃ a b i j k l, f = tVar a b i j * tVar a b k l - tVar a b i k * tVar a b j l +
      tVar a b i l * tVar a b j k) ∨
    (∃ i b j k, f = tVar i b j k + tVar j b k i + tVar k b i j) ∨
    (∃ a i j k, f = tVar a i j k + tVar a j k i + tVar a k i j) ∨
    (∃ b i j, f = ∑ r : Fin 5, tVar r b i j * tVar (rev5 r) b i j) ∨
    (∃ a i j, f = ∑ r : Fin 5, tVar a r i j * tVar a (rev5 r) i j) ∨
    (∃ a b i k, f = (∑ r : Fin 5, ∑ q : Fin 5, tVar r (rev5 r) i q * tVar a b k (rev5 q)) -
      (∑ r : Fin 5, ∑ q : Fin 5,
        (tVar r b i (rev5 r) * tVar a q k (rev5 q) +
         tVar r b k (rev5 r) * tVar a q i (rev5 q))))}

private lemma XPolys_homog : ∀ f ∈ XPolys, ∃ k : ℕ, f.IsHomogeneous k := by
  have h1 := tVar_homog
  have h2 : ∀ a b i j a' b' i' j', (tVar a b i j * tVar a' b' i' j').IsHomogeneous 2 :=
    fun _ _ _ _ _ _ _ _ => by simpa using (h1 _ _ _ _).mul (h1 _ _ _ _)
  intro f hf
  rcases hf with ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact ⟨2, (h2 ..).sub (h2 ..)⟩
  · exact ⟨2, (h2 ..).sub (h2 ..)⟩
  · exact ⟨1, (h1 ..).add (h1 ..)⟩
  · exact ⟨2, ((h2 ..).sub (h2 ..)).add (h2 ..)⟩
  · exact ⟨1, ((h1 ..).add (h1 ..)).add (h1 ..)⟩
  · exact ⟨1, ((h1 ..).add (h1 ..)).add (h1 ..)⟩
  · exact ⟨2, homog_sum Finset.univ _ fun _ _ => h2 ..⟩
  · exact ⟨2, homog_sum Finset.univ _ fun _ _ => h2 ..⟩
  · exact ⟨2, (homog_sum Finset.univ _ fun _ _ =>
        homog_sum Finset.univ _ fun _ _ => h2 ..).sub
      (homog_sum Finset.univ _ fun _ _ =>
        homog_sum Finset.univ _ fun _ _ => (h2 ..).add (h2 ..))⟩

private noncomputable def Xset : Set P625 := {p | ∀ f ∈ XPolys, MvPolynomial.eval p.rep f = 0}

private lemma isProjClosed_Xset : IsProjClosed Xset := ⟨XPolys, XPolys_homog, rfl⟩

private noncomputable def D0Polys : Set (MvPolynomial (Fin 625) ℂ) :=
  XPolys ∪ {f | ∃ a b i k, f = ∑ q : Fin 5, tVar a b i q * tVar a b k (rev5 q)}

private noncomputable def D1Polys : Set (MvPolynomial (Fin 625) ℂ) :=
  XPolys ∪ {f | ∃ a b i j, f = tVar a b i j - tVar b a i j}

private noncomputable def Dset : Fin 2 → Set P625
  | 0 => {p | ∀ f ∈ D0Polys, MvPolynomial.eval p.rep f = 0}
  | 1 => {p | ∀ f ∈ D1Polys, MvPolynomial.eval p.rep f = 0}

private lemma isProjClosed_Dset (i : Fin 2) : IsProjClosed (Dset i) := by
  rcases fin2_eq i with rfl | rfl
  · refine ⟨D0Polys, fun f hf => hf.elim (XPolys_homog f) ?_, rfl⟩
    rintro ⟨_, _, _, _, rfl⟩
    exact ⟨2, homog_sum Finset.univ _ fun _ _ =>
      (show (1 : ℕ) + 1 = 2 from rfl) ▸ (tVar_homog ..).mul (tVar_homog ..)⟩
  · refine ⟨D1Polys, fun f hf => hf.elim (XPolys_homog f) ?_, rfl⟩
    rintro ⟨_, _, _, _, rfl⟩
    exact ⟨1, (tVar_homog ..).sub (tVar_homog ..)⟩

private lemma Dset_sub_Xset (i : Fin 2) : Dset i ⊆ Xset := by
  rcases fin2_eq i with rfl | rfl <;> exact fun p hp f hf => hp f (Or.inl hf)

private def IsGeomDatum (v₁ v₂ e f : V5) : Prop :=
  v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ LinearIndependent ℂ ![e, f] ∧
  v₁ ∈ Submodule.span ℂ ({e, f} : Set V5) ∧
  v₂ ∈ Submodule.span ℂ ({e, f} : Set V5) ∧
  bilin v₁ v₁ = 0 ∧ bilin v₂ v₂ = 0 ∧
  ∀ u ∈ Submodule.span ℂ ({e, f} : Set V5),
  ∀ u' ∈ Submodule.span ℂ ({e, f} : Set V5),
    bilin v₁ v₂ * bilin u u' = bilin v₁ u * bilin v₂ u' + bilin v₁ u' * bilin v₂ u

private lemma mem_span_pair {e f u : V5} :
    u ∈ Submodule.span ℂ ({e, f} : Set V5) ↔ ∃ c₁ c₂ : ℂ, u = c₁ • e + c₂ • f := by
  rw [Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩⟩

private lemma mk_segre_mem_X {v₁ v₂ e f : V5} (hd : IsGeomDatum v₁ v₂ e f) :
    Projectivization.mk ℂ (segreVec v₁ v₂ e f) (segreVec_ne_zero hd.1 hd.2.1 hd.2.2.1) ∈ Xset := by
  rcases hd with ⟨hv₁, hv₂, hli, hs₁, hs₂, hq₁, hq₂, hsec⟩
  intro P hP
  obtain ⟨k, hk⟩ := XPolys_homog P hP
  rw [homog_eval_mk_eq_zero hk]
  have htv : ∀ a b i j, MvPolynomial.eval (segreVec v₁ v₂ e f) (tVar a b i j) =
      v₁ a * v₂ b * (e i * f j - e j * f i) := fun a b i j => by
    simp [tVar, segreVec]
  rcases mem_span_pair.mp hs₁ with ⟨α₁, β₁, hv₁eq⟩
  rcases mem_span_pair.mp hs₂ with ⟨α₂, β₂, hv₂eq⟩
  let row (i : Fin 5) : V5 := e i • f - f i • e
  have hrow_mem : ∀ i, row i ∈ Submodule.span ℂ ({e, f} : Set V5) := fun i =>
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rcases hP with ⟨a, b, i, j, a', b', i', j', rfl⟩ | ⟨a, b, i, j, a', b', i', j', rfl⟩ |
    ⟨a, b, i, j, rfl⟩ | ⟨a, b, i, j, k', l, rfl⟩ | ⟨i, b, j, k', rfl⟩ | ⟨a, i, j, k', rfl⟩ |
    ⟨b, i, j, rfl⟩ | ⟨a, i, j, rfl⟩ | ⟨a, b, i, k', rfl⟩
  · simp only [map_sub, map_mul, htv]; ring
  · simp only [map_sub, map_mul, htv]; ring
  · simp only [map_add, htv]; ring
  · simp only [map_add, map_sub, map_mul, htv]; ring
  · simp only [map_add, htv]; simp only [hv₁eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [map_add, htv]; simp only [hv₂eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [map_sum, map_mul, htv]
    have : ∑ r : Fin 5, v₁ r * v₂ b * (e i * f j - e j * f i) *
        (v₁ (rev5 r) * v₂ b * (e i * f j - e j * f i)) =
        (v₂ b * (e i * f j - e j * f i)) ^ 2 * bilin v₁ v₁ := by
      rw [bilin, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [this, hq₁, mul_zero]
  · simp only [map_sum, map_mul, htv]
    have : ∑ r : Fin 5, v₁ a * v₂ r * (e i * f j - e j * f i) *
        (v₁ a * v₂ (rev5 r) * (e i * f j - e j * f i)) =
        (v₁ a * (e i * f j - e j * f i)) ^ 2 * bilin v₂ v₂ := by
      rw [bilin, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [this, hq₂, mul_zero]
  · simp only [map_sub, map_sum, map_add, map_mul, htv]
    have hs := hsec (row i) (hrow_mem i) (row k') (hrow_mem k')
    have hrow_ap : ∀ m q, row m q = e m * f q - e q * f m := fun m q => by
      simp [row]; ring
    have hL : (∑ r : Fin 5, ∑ q : Fin 5,
        v₁ r * v₂ (rev5 r) * (e i * f q - e q * f i) *
          (v₁ a * v₂ b * (e k' * f (rev5 q) - e (rev5 q) * f k'))) =
        v₁ a * v₂ b * (bilin v₁ v₂ * bilin (row i) (row k')) := by
      simp only [bilin, hrow_ap, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring
    have hR : (∑ r : Fin 5, ∑ q : Fin 5,
        (v₁ r * v₂ b * (e i * f (rev5 r) - e (rev5 r) * f i) *
          (v₁ a * v₂ q * (e k' * f (rev5 q) - e (rev5 q) * f k')) +
         v₁ r * v₂ b * (e k' * f (rev5 r) - e (rev5 r) * f k') *
          (v₁ a * v₂ q * (e i * f (rev5 q) - e (rev5 q) * f i)))) =
        v₁ a * v₂ b * (bilin v₁ (row i) * bilin v₂ (row k') +
          bilin v₁ (row k') * bilin v₂ (row i)) := by
      have h1 : bilin v₁ (row i) * bilin v₂ (row k') =
          ∑ r, ∑ q, (v₁ r * (e i * f (rev5 r) - e (rev5 r) * f i)) * (v₂ q * (e k' * f (rev5 q) - e (rev5 q) * f k')) := by
        simp only [bilin, hrow_ap, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      have h2 : bilin v₁ (row k') * bilin v₂ (row i) =
          ∑ r, ∑ q, (v₁ r * (e k' * f (rev5 r) - e (rev5 r) * f k')) * (v₂ q * (e i * f (rev5 q) - e (rev5 q) * f i)) := by
        simp only [bilin, hrow_ap, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hL, hR, hs, sub_self]

private lemma mem_X_iff (p : P625) :
    p ∈ Xset ↔ ∃ (v₁ v₂ e f : V5) (hd : IsGeomDatum v₁ v₂ e f),
      p = Projectivization.mk ℂ (segreVec v₁ v₂ e f)
        (segreVec_ne_zero hd.1 hd.2.1 hd.2.2.1) := by
  refine ⟨fun hp => ?_, fun ⟨v₁, v₂, e, f, hd, hpeq⟩ => hpeq ▸ mk_segre_mem_X hd⟩
  let T (a b i j : Fin 5) : ℂ := p.rep (eIdx (a, b, i, j))
  have hTne : ∃ a₀ b₀ i₀ j₀, T a₀ b₀ i₀ j₀ ≠ 0 := by
    obtain ⟨m, hm⟩ := Function.ne_iff.mp p.rep_nonzero
    rcases he : eIdx.symm m with ⟨a, b, i, j⟩
    exact ⟨a, b, i, j, by simpa [T, ← he] using hm⟩
  rcases hTne with ⟨a₀, b₀, i₀, j₀, hc0⟩
  set c := T a₀ b₀ i₀ j₀
  have hev : ∀ a b i j, MvPolynomial.eval p.rep (tVar a b i j) = T a b i j :=
    fun _ _ _ _ => by simp [tVar, T]
  have hseg1 : ∀ a b i j a' b' i' j', T a b i j * T a' b' i' j' = T a' b i j * T a b' i' j' :=
    fun a b i j a' b' i' j' => sub_eq_zero.mp
      (by simpa [hev] using hp _ (Or.inl ⟨a, b, i, j, a', b', i', j', rfl⟩))
  have hseg2 : ∀ a b i j a' b' i' j', T a b i j * T a' b' i' j' = T a b' i j * T a' b i' j' :=
    fun a b i j a' b' i' j' => sub_eq_zero.mp
      (by simpa [hev] using hp _ (Or.inr (Or.inl ⟨a, b, i, j, a', b', i', j', rfl⟩)))
  let v₁ : V5 := fun a => T a b₀ i₀ j₀ / c
  let v₂ : V5 := fun b => T a₀ b i₀ j₀ / c
  let om : Fin 5 → Fin 5 → ℂ := fun i j => T a₀ b₀ i j / c
  have hfac : ∀ a b i j, T a b i j = c * (v₁ a * v₂ b * om i j) := fun a b i j => by
    have h1 := hseg1 a b i j a₀ b₀ i₀ j₀
    have h2 := hseg2 a₀ b i j a₀ b₀ i₀ j₀
    dsimp only [v₁, v₂, om]; field_simp
    calc T a b i j * c ^ 2 = T a₀ b i j * T a b₀ i₀ j₀ * c := by linear_combination c * h1
      _ = T a b₀ i₀ j₀ * (T a₀ b i j * c) := by ring
      _ = T a b₀ i₀ j₀ * (T a₀ b₀ i j * T a₀ b i₀ j₀) := by rw [h2]
      _ = T a b₀ i₀ j₀ * T a₀ b i₀ j₀ * T a₀ b₀ i j := by ring
  have hv₁0 : v₁ a₀ = 1 := div_self hc0
  have hv₂0 : v₂ b₀ = 1 := div_self hc0
  have hom0 : om i₀ j₀ = 1 := div_self hc0
  have hskew : ∀ i j, om i j = -om j i := fun i j => by
    have h := hp _ (Or.inr (Or.inr (Or.inl ⟨a₀, b₀, i, j, rfl⟩)))
    simp only [map_add, hev, hfac, hv₁0, hv₂0, mul_one, one_mul, ← mul_add] at h
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hc0)
  have hpl : ∀ k l, om k l = (-om j₀ k) * om i₀ l - (-om j₀ l) * om i₀ k := fun k l => by
    have h := hp _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, b₀, i₀, j₀, k, l, rfl⟩))))
    simp only [map_add, map_sub, map_mul, hev, hfac, hv₁0, hv₂0, hom0, mul_one] at h
    have h' : c ^ 2 * (om k l - om i₀ k * om j₀ l + om i₀ l * om j₀ k) = 0 := by
      linear_combination h
    have h'' := (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hc0)
    linear_combination h''
  let e : V5 := fun k => -om j₀ k
  let f : V5 := fun k => om i₀ k
  have hei₀ : e i₀ = 1 := by simp [e, hskew j₀ i₀, hom0]
  have hej₀ : e j₀ = 0 := by have := hskew j₀ j₀; dsimp [e]; linear_combination -this / 2
  have hfi₀ : f i₀ = 0 := by have := hskew i₀ i₀; dsimp [f]; linear_combination this / 2
  have hfj₀ : f j₀ = 1 := hom0
  have hli : LinearIndependent ℂ ![e, f] := by
    rw [Fintype.linearIndependent_iff]; intro α hα r
    rw [Fin.sum_univ_two] at hα
    have h1 := congrFun hα i₀; simp [hei₀, hfi₀] at h1
    have h2 := congrFun hα j₀; simp [hej₀, hfj₀] at h2
    rcases fin2_eq r with rfl | rfl <;> assumption
  have hv₁_eq : v₁ = v₁ i₀ • e + v₁ j₀ • f := by
    ext k
    have h := hp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i₀, b₀, j₀, k, rfl⟩)))))
    simp only [map_add, hev, hfac, hv₂0, hom0, mul_one] at h
    have h' : c * (v₁ i₀ * om j₀ k + v₁ j₀ * om k i₀ + v₁ k) = 0 := by linear_combination h
    have h'' := (mul_eq_zero.mp h').resolve_left hc0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, f]
    have hki := hskew k i₀; linear_combination h'' - v₁ j₀ * hki
  have hv₂_eq : v₂ = v₂ i₀ • e + v₂ j₀ • f := by
    ext k
    have h := hp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, i₀, j₀, k, rfl⟩))))))
    simp only [map_add, hev, hfac, hv₁0, hom0, one_mul, mul_one] at h
    have h' : c * (v₂ i₀ * om j₀ k + v₂ j₀ * om k i₀ + v₂ k) = 0 := by linear_combination h
    have h'' := (mul_eq_zero.mp h').resolve_left hc0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, f]
    have hki := hskew k i₀; linear_combination h'' - v₂ j₀ * hki
  have hq₁ : bilin v₁ v₁ = 0 := by
    have h := hp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨b₀, i₀, j₀, rfl⟩)))))))
    simp only [map_sum, map_mul, hev, hfac, hv₂0, hom0, mul_one] at h
    have h' : c ^ 2 * bilin v₁ v₁ = 0 := by
      rw [bilin, Finset.mul_sum]; rw [← h]; exact Finset.sum_congr rfl fun _ _ => by ring
    exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hc0)
  have hq₂ : bilin v₂ v₂ = 0 := by
    have h := hp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨a₀, i₀, j₀, rfl⟩))))))))
    simp only [map_sum, map_mul, hev, hfac, hv₁0, hom0, one_mul, mul_one] at h
    have h' : c ^ 2 * bilin v₂ v₂ = 0 := by
      rw [bilin, Finset.mul_sum]; rw [← h]; exact Finset.sum_congr rfl fun _ _ => by ring
    exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hc0)
  have hsec_row : ∀ i k,
      bilin v₁ v₂ * bilin (om i) (om k) =
        bilin v₁ (om i) * bilin v₂ (om k) + bilin v₁ (om k) * bilin v₂ (om i) := fun i k => by
    have h := hp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨a₀, b₀, i, k, rfl⟩))))))))
    simp only [map_sub, map_sum, map_add, map_mul, hev, hfac, hv₁0, hv₂0, mul_one, one_mul] at h
    have h' : c ^ 2 * (bilin v₁ v₂ * bilin (om i) (om k) -
        (bilin v₁ (om i) * bilin v₂ (om k) + bilin v₁ (om k) * bilin v₂ (om i))) = 0 := by
      have hp2 : ∀ (x y z w : V5), bilin x y * bilin z w = ∑ r, ∑ q, (x r * y (rev5 r)) * (z q * w (rev5 q)) :=
        fun x y z w => by simp only [bilin, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hp2, hp2, hp2]
      have hsum : (∑ r : Fin 5, ∑ q : Fin 5, v₁ r * v₂ (rev5 r) * (om i q * om k (rev5 q))) -
          ((∑ r : Fin 5, ∑ q : Fin 5, v₁ r * om i (rev5 r) * (v₂ q * om k (rev5 q))) +
           (∑ r : Fin 5, ∑ q : Fin 5, v₁ r * om k (rev5 r) * (v₂ q * om i (rev5 q)))) =
          ∑ r : Fin 5, ∑ q : Fin 5, (v₁ r * v₂ (rev5 r) * (om i q * om k (rev5 q)) -
            (v₁ r * om i (rev5 r) * (v₂ q * om k (rev5 q)) +
             v₁ r * om k (rev5 r) * (v₂ q * om i (rev5 q)))) := by
        symm
        calc (∑ r : Fin 5, ∑ q : Fin 5, (v₁ r * v₂ (rev5 r) * (om i q * om k (rev5 q)) -
                (v₁ r * om i (rev5 r) * (v₂ q * om k (rev5 q)) +
                 v₁ r * om k (rev5 r) * (v₂ q * om i (rev5 q)))))
            = ∑ r : Fin 5, ((∑ q : Fin 5, v₁ r * v₂ (rev5 r) * (om i q * om k (rev5 q))) -
                ((∑ q : Fin 5, v₁ r * om i (rev5 r) * (v₂ q * om k (rev5 q))) +
                 (∑ q : Fin 5, v₁ r * om k (rev5 r) * (v₂ q * om i (rev5 q))))) :=
              Finset.sum_congr rfl fun r _ => by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hh : (∑ r : Fin 5, ∑ q : Fin 5,
          c ^ 2 * (v₁ r * v₂ (rev5 r) * (om i q * om k (rev5 q)) -
            (v₁ r * om i (rev5 r) * (v₂ q * om k (rev5 q)) +
             v₁ r * om k (rev5 r) * (v₂ q * om i (rev5 q))))) = 0 := by
        rw [← h]
        have hs : (∑ r : Fin 5, ∑ q : Fin 5,
            c ^ 2 * (v₁ r * v₂ (rev5 r) * (om i q * om k (rev5 q)) -
              (v₁ r * om i (rev5 r) * (v₂ q * om k (rev5 q)) +
               v₁ r * om k (rev5 r) * (v₂ q * om i (rev5 q))))) =
            (∑ r : Fin 5, ∑ q : Fin 5, c ^ 2 * (v₁ r * v₂ (rev5 r) * (om i q * om k (rev5 q)))) -
            (∑ r : Fin 5, ∑ q : Fin 5, c ^ 2 * (v₁ r * om i (rev5 r) * (v₂ q * om k (rev5 q)) +
              v₁ r * om k (rev5 r) * (v₂ q * om i (rev5 q)))) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hs]; congr 1
        · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring
        · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hsum, Finset.mul_sum, ← hh]
      exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hc0))
  have hsec_basis : ∀ u ∈ ({e, f} : Set V5), ∀ u' ∈ ({e, f} : Set V5),
      bilin v₁ v₂ * bilin u u' = bilin v₁ u * bilin v₂ u' + bilin v₁ u' * bilin v₂ u := by
    have he_neg : e = (-1 : ℂ) • om j₀ := by ext k; simp [e]
    have hf_eq : f = om i₀ := rfl
    rintro u (rfl | rfl) u' (rfl | rfl)
    · simp only [he_neg, bilin_smul_left, bilin_smul_right]
      linear_combination hsec_row j₀ j₀
    · simp only [he_neg, hf_eq, bilin_smul_left, bilin_smul_right]
      linear_combination -hsec_row j₀ i₀
    · simp only [he_neg, hf_eq, bilin_smul_right]
      linear_combination -hsec_row i₀ j₀
    · exact hsec_row i₀ i₀
  have hd : IsGeomDatum v₁ v₂ e f :=
    ⟨fun h => one_ne_zero (hv₁0.symm.trans (congrFun h a₀)),
     fun h => one_ne_zero (hv₂0.symm.trans (congrFun h b₀)),
     hli, mem_span_pair.mpr ⟨_, _, hv₁_eq⟩, mem_span_pair.mpr ⟨_, _, hv₂_eq⟩, hq₁, hq₂,
     fun u hu u' hu' => by
       rcases mem_span_pair.mp hu with ⟨α, β, rfl⟩
       rcases mem_span_pair.mp hu' with ⟨α', β', rfl⟩
       simp only [bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right]
       have hee := hsec_basis e (by simp) e (by simp)
       have hef := hsec_basis e (by simp) f (by simp)
       have hfe := hsec_basis f (by simp) e (by simp)
       have hff := hsec_basis f (by simp) f (by simp)
       linear_combination α * α' * hee + α * β' * hef + β * α' * hfe + β * β' * hff⟩
  refine ⟨v₁, v₂, e, f, hd, ?_⟩
  have hrep : p.rep = (Units.mk0 c hc0 : ℂ) • segreVec v₁ v₂ e f := by
    ext m; simp only [Pi.smul_apply, smul_eq_mul, segreVec, Units.val_mk0]
    rcases hm : eIdx.symm m with ⟨a, b, i, j⟩
    have hm' : m = eIdx (a, b, i, j) := by rw [← hm, Equiv.apply_symm_apply]
    rw [hm']; change T a b i j = _; rw [hfac, hpl]
  rw [← Projectivization.mk_rep p]
  exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 c hc0, hrep.symm⟩

private lemma mk_segre_mem_D0 {v₁ v₂ e f : V5} (hd : IsGeomDatum v₁ v₂ e f) :
    Projectivization.mk ℂ (segreVec v₁ v₂ e f) (segreVec_ne_zero hd.1 hd.2.1 hd.2.2.1) ∈ Dset 0 ↔
      (bilin e e = 0 ∧ bilin e f = 0 ∧ bilin f f = 0) := by
  have hX := mk_segre_mem_X hd
  let p := Projectivization.mk ℂ (segreVec v₁ v₂ e f) (segreVec_ne_zero hd.1 hd.2.1 hd.2.2.1)
  have hrow : ∀ a b i k,
      MvPolynomial.eval (segreVec v₁ v₂ e f)
        (∑ q : Fin 5, tVar a b i q * tVar a b k (rev5 q)) =
      (v₁ a * v₂ b) ^ 2 *
        (e i * e k * bilin f f - (e i * f k + f i * e k) * bilin e f + f i * f k * bilin e e) := by
    intro a b i k
    have hre : (v₁ a * v₂ b) ^ 2 *
        (e i * e k * bilin f f - (e i * f k + f i * e k) * bilin e f + f i * f k * bilin e e) =
        ∑ q : Fin 5, (v₁ a * v₂ b) ^ 2 *
          (e i * e k * (f q * f (rev5 q)) - e i * f k * (e (rev5 q) * f q) -
           f i * e k * (e q * f (rev5 q)) + f i * f k * (e q * e (rev5 q))) := by
      have hef' : bilin e f = ∑ q : Fin 5, e (rev5 q) * f q := by
        rw [← Equiv.sum_comp ⟨rev5, rev5, rev5_rev5, rev5_rev5⟩]
        exact Finset.sum_congr rfl fun q _ => by dsimp; rw [rev5_rev5]
      have hsplit : e i * e k * bilin f f - (e i * f k + f i * e k) * bilin e f + f i * f k * bilin e e =
          e i * e k * bilin f f - e i * f k * (∑ q, e (rev5 q) * f q) - f i * e k * bilin e f +
          f i * f k * bilin e e := by rw [← hef']; ring
      rw [hsplit]; simp only [bilin, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

    rw [hre]; simp only [map_sum, map_mul, tVar, MvPolynomial.eval_X, segreVec, Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hhom : ∀ a b i k,
      (∑ q : Fin 5, tVar a b i q * tVar a b k (rev5 q)).IsHomogeneous 2 := fun _ _ _ _ =>
    homog_sum Finset.univ _ fun _ _ => (show (1 : ℕ) + 1 = 2 from rfl) ▸ (tVar_homog ..).mul (tVar_homog ..)
  refine ⟨fun hp => ?_, fun ⟨hee, hef, hff⟩ P hP => ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hd.1
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hd.2.1
    obtain ⟨i, j, hij⟩ := wedge_ne_zero hd.2.2.1
    have hvan : ∀ r s, e r * e s * bilin f f - (e r * f s + f r * e s) * bilin e f +
        f r * f s * bilin e e = 0 := fun r s => by
      have h := hp _ (Or.inr ⟨a, b, r, s, rfl⟩)
      rw [homog_eval_mk_eq_zero (hhom a b r s), hrow] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (mul_ne_zero ha hb))
    have hii := hvan i i; have hij' := hvan i j; have hjj := hvan j j
    have hd3 : (e i * f j - e j * f i) ^ 2 ≠ 0 := pow_ne_zero 2 hij
    refine ⟨(mul_eq_zero (a := (e i * f j - e j * f i) ^ 2).mp ?_).resolve_left hd3,
            (mul_eq_zero (a := (e i * f j - e j * f i) ^ 2).mp ?_).resolve_left hd3,
            (mul_eq_zero (a := (e i * f j - e j * f i) ^ 2).mp ?_).resolve_left hd3⟩
    · linear_combination e j ^ 2 * hii - 2 * e i * e j * hij' + e i ^ 2 * hjj
    · linear_combination e j * f j * hii - (e i * f j + e j * f i) * hij' + e i * f i * hjj
    · linear_combination f j ^ 2 * hii - 2 * f i * f j * hij' + f i ^ 2 * hjj
  · rcases hP with hPX | ⟨a, b, i, k, rfl⟩
    · exact hX P hPX
    · rw [homog_eval_mk_eq_zero (hhom a b i k), hrow, hee, hef, hff]; ring

private lemma mk_segre_mem_D1 {v₁ v₂ e f : V5} (hd : IsGeomDatum v₁ v₂ e f) :
    Projectivization.mk ℂ (segreVec v₁ v₂ e f) (segreVec_ne_zero hd.1 hd.2.1 hd.2.2.1) ∈ Dset 1 ↔
      ∃ c : ℂˣ, v₂ = (c : ℂ) • v₁ := by
  have hX := mk_segre_mem_X hd
  refine ⟨fun hp => ?_, fun ⟨c, hc⟩ P hP => ?_⟩
  · obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hd.1
    obtain ⟨i, j, hij⟩ := wedge_ne_zero hd.2.2.1
    have hrel : ∀ a b, v₁ a * v₂ b = v₁ b * v₂ a := fun a b => by
      have h := hp _ (Or.inr ⟨a, b, i, j, rfl⟩)
      rw [homog_eval_mk_eq_zero ((tVar_homog ..).sub (tVar_homog ..))] at h
      simp only [map_sub, tVar, MvPolynomial.eval_X, segreVec, Equiv.symm_apply_apply] at h
      have h' : (v₁ a * v₂ b - v₁ b * v₂ a) * (e i * f j - e j * f i) = 0 := by
        linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hij)
    have hv₂eq : v₂ = (v₂ a₀ / v₁ a₀) • v₁ := by
      ext b; simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff ha₀]; linear_combination hrel a₀ b
    have hc_ne : v₂ a₀ / v₁ a₀ ≠ 0 := fun h => hd.2.1 (by rw [hv₂eq, h, zero_smul])
    exact ⟨Units.mk0 _ hc_ne, hv₂eq⟩
  · rcases hP with hPX | ⟨a, b, i, j, rfl⟩
    · exact hX P hPX
    · rw [homog_eval_mk_eq_zero ((tVar_homog ..).sub (tVar_homog ..))]
      simp only [map_sub, tVar, MvPolynomial.eval_X, segreVec, Equiv.symm_apply_apply,
        hc, Pi.smul_apply, smul_eq_mul]; ring

private lemma geomDatum_act {g : GL5} (hg : g ∈ SO5) {v₁ v₂ e f : V5}
    (hd : IsGeomDatum v₁ v₂ e f) :
    IsGeomDatum (g.1 *ᵥ v₁) (g.1 *ᵥ v₂) (g.1 *ᵥ e) (g.1 *ᵥ f) := by
  let L := Matrix.mulVecLin g.1
  have hspan : ∀ u, u ∈ Submodule.span ℂ ({g.1 *ᵥ e, g.1 *ᵥ f} : Set V5) ↔
      ∃ w ∈ Submodule.span ℂ ({e, f} : Set V5), u = g.1 *ᵥ w := fun u => by
    simp only [mem_span_pair]
    refine ⟨fun ⟨c₁, c₂, h⟩ => ⟨c₁ • e + c₂ • f, ⟨c₁, c₂, rfl⟩, by
        simp [h, Matrix.mulVec_add, Matrix.mulVec_smul]⟩,
      fun ⟨_, ⟨c₁, c₂, rfl⟩, h⟩ => ⟨c₁, c₂, by
        simp [h, Matrix.mulVec_add, Matrix.mulVec_smul]⟩⟩
  refine ⟨fun h => hd.1 ((gl_mulVec_inj g) (h.trans (map_zero L).symm)),
    fun h => hd.2.1 ((gl_mulVec_inj g) (h.trans (map_zero L).symm)),
    by
      have : ![g.1 *ᵥ e, g.1 *ᵥ f] = L ∘ ![e, f] := by ext r; rcases fin2_eq r with rfl | rfl <;> rfl
      rw [this]; exact hd.2.2.1.map' L (LinearMap.ker_eq_bot.mpr (gl_mulVec_inj g)),
    (hspan _).mpr ⟨v₁, hd.2.2.2.1, rfl⟩,
    (hspan _).mpr ⟨v₂, hd.2.2.2.2.1, rfl⟩,
    by rw [SO5_bilin hg, hd.2.2.2.2.2.1],
    by rw [SO5_bilin hg, hd.2.2.2.2.2.2.1],
    fun u hu u' hu' => ?_⟩
  rcases (hspan u).mp hu with ⟨w, hw, rfl⟩
  rcases (hspan u').mp hu' with ⟨w', hw', rfl⟩
  simp only [SO5_bilin hg]; exact hd.2.2.2.2.2.2.2 w hw w' hw'

private lemma act_mk_segre {g : GL5} (hg : g ∈ SO5) {v₁ v₂ e f : V5}
    (hd : IsGeomDatum v₁ v₂ e f) :
    projRightAct repSO5
      (Projectivization.mk ℂ (segreVec v₁ v₂ e f) (segreVec_ne_zero hd.1 hd.2.1 hd.2.2.1)) g =
    Projectivization.mk ℂ
      (segreVec (g⁻¹.1 *ᵥ v₁) (g⁻¹.1 *ᵥ v₂) (g⁻¹.1 *ᵥ e) (g⁻¹.1 *ᵥ f))
      (segreVec_ne_zero (geomDatum_act (SO5.inv_mem hg) hd).1
        (geomDatum_act (SO5.inv_mem hg) hd).2.1 (geomDatum_act (SO5.inv_mem hg) hd).2.2.1) := by
  exact (projRightAct_mk g (segreVec v₁ v₂ e f) _
    (gl_mulVec_ne_zero (repSO5 g⁻¹) (segreVec_ne_zero hd.1 hd.2.1 hd.2.2.1))).trans
    (mk625_eq _ _ (tensor4_segre g⁻¹.1 v₁ v₂ e f))

private lemma Xset_invariant {g : GL5} (hg : g ∈ SO5) {p : P625} (hp : p ∈ Xset) :
    projRightAct repSO5 p g ∈ Xset := by
  rcases (mem_X_iff p).mp hp with ⟨v₁, v₂, e, f, hd, rfl⟩
  rw [act_mk_segre hg hd]; exact mk_segre_mem_X (geomDatum_act (SO5.inv_mem hg) hd)

private lemma Dset_invariant (i : Fin 2) {g : GL5} (hg : g ∈ SO5) {p : P625} (hp : p ∈ Dset i) :
    projRightAct repSO5 p g ∈ Dset i := by
  rcases (mem_X_iff p).mp (Dset_sub_Xset i hp) with ⟨v₁, v₂, e, f, hd, rfl⟩
  have hgi := SO5.inv_mem hg
  rw [act_mk_segre hg hd]
  rcases fin2_eq i with rfl | rfl
  · change _ ∈ Dset 0 at hp ⊢
    rw [mk_segre_mem_D0 hd] at hp; rw [mk_segre_mem_D0 (geomDatum_act hgi hd)]
    simpa only [SO5_bilin hgi] using hp
  · change _ ∈ Dset 1 at hp ⊢
    rw [mk_segre_mem_D1 hd] at hp; rw [mk_segre_mem_D1 (geomDatum_act hgi hd)]
    rcases hp with ⟨c, rfl⟩; exact ⟨c, Matrix.mulVec_smul g⁻¹.1 (c : ℂ) v₁⟩

private lemma mk_segre_eq_of_scale {v₁ v₂ e f v₁' v₂' e' f' : V5}
    (hd : IsGeomDatum v₁ v₂ e f) (hd' : IsGeomDatum v₁' v₂' e' f')
    (c₁ c₂ : ℂˣ) (hv₁ : v₁' = (c₁ : ℂ) • v₁) (hv₂ : v₂' = (c₂ : ℂ) • v₂)
    (hspan : Submodule.span ℂ ({e', f'} : Set V5) = Submodule.span ℂ ({e, f} : Set V5)) :
    Projectivization.mk ℂ (segreVec v₁' v₂' e' f') (segreVec_ne_zero hd'.1 hd'.2.1 hd'.2.2.1) =
    Projectivization.mk ℂ (segreVec v₁ v₂ e f) (segreVec_ne_zero hd.1 hd.2.1 hd.2.2.1) := by
  have he' : e' ∈ Submodule.span ℂ ({e, f} : Set V5) := hspan ▸ Submodule.subset_span (by simp)
  have hf' : f' ∈ Submodule.span ℂ ({e, f} : Set V5) := hspan ▸ Submodule.subset_span (by simp)
  rcases mem_span_pair.mp he' with ⟨a, b, rfl⟩
  rcases mem_span_pair.mp hf' with ⟨c, d, rfl⟩
  let δ := a * d - b * c
  have hδ : δ ≠ 0 := fun h0 => by
    obtain ⟨i, j, hij⟩ := wedge_ne_zero hd'.2.2.1
    apply hij
    have : ((a • e + b • f) i * (c • e + d • f) j - (a • e + b • f) j * (c • e + d • f) i) =
        δ * (e i * f j - e j * f i) := by simp [δ]; ring
    rw [this, h0, zero_mul]
  refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨c₁ * c₂ * Units.mk0 δ hδ, ?_⟩
  ext m; simp only [Units.smul_def, segreVec, hv₁, hv₂, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Units.val_mul, Units.val_mk0]
  rcases eIdx.symm m with ⟨p, q, i, j⟩; simp only [δ]; ring

/-! ### 7. Transitivity of `SO₅(ℂ)` on all four strata `O_J` -/

private lemma datum_open : IsGeomDatum (stdBasis 0) (stdBasis 4) (stdBasis 0) (stdBasis 4) := by
  have hli : LinearIndependent ℂ ![stdBasis 0, stdBasis 4] := by
    rw [Fintype.linearIndependent_iff]; intro α hα r; rw [Fin.sum_univ_two] at hα
    have h0 := congrFun hα 0; have h4 := congrFun hα 4
    rcases fin2_eq r with rfl | rfl <;> simp_all [stdBasis]
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun h => one_ne_zero (congrFun h 4), hli,
    Submodule.subset_span (by simp), Submodule.subset_span (by simp),
    by simp [quad_explicit, stdBasis], by simp [quad_explicit, stdBasis], fun u hu u' hu' => ?_⟩
  rcases mem_span_pair.mp hu with ⟨a, b, rfl⟩
  rcases mem_span_pair.mp hu' with ⟨a', b', rfl⟩
  simp [bilin_explicit, stdBasis]; ring

private lemma datum_D0 : IsGeomDatum (stdBasis 0) (stdBasis 1) (stdBasis 0) (stdBasis 1) := by
  have hli : LinearIndependent ℂ ![stdBasis 0, stdBasis 1] := by
    rw [Fintype.linearIndependent_iff]; intro α hα r; rw [Fin.sum_univ_two] at hα
    have h0 := congrFun hα 0; have h1 := congrFun hα 1
    rcases fin2_eq r with rfl | rfl <;> simp_all [stdBasis]
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun h => one_ne_zero (congrFun h 1), hli,
    Submodule.subset_span (by simp), Submodule.subset_span (by simp),
    by simp [quad_explicit, stdBasis], by simp [quad_explicit, stdBasis], fun u hu u' hu' => ?_⟩
  rcases mem_span_pair.mp hu with ⟨a, b, rfl⟩
  rcases mem_span_pair.mp hu' with ⟨a', b', rfl⟩
  simp [bilin_explicit, stdBasis]

private lemma datum_D1 : IsGeomDatum (stdBasis 0) (stdBasis 0) (stdBasis 0) (stdBasis 2) := by
  have hli : LinearIndependent ℂ ![stdBasis 0, stdBasis 2] := by
    rw [Fintype.linearIndependent_iff]; intro α hα r; rw [Fin.sum_univ_two] at hα
    have h0 := congrFun hα 0; have h2 := congrFun hα 2
    rcases fin2_eq r with rfl | rfl <;> simp_all [stdBasis]
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun h => one_ne_zero (congrFun h 0), hli,
    Submodule.subset_span (by simp), Submodule.subset_span (by simp),
    by simp [quad_explicit, stdBasis], by simp [quad_explicit, stdBasis], fun u hu u' hu' => ?_⟩
  rcases mem_span_pair.mp hu with ⟨a, b, rfl⟩
  rcases mem_span_pair.mp hu' with ⟨a', b', rfl⟩
  simp [bilin_explicit, stdBasis]

private lemma datum_D01 : IsGeomDatum (stdBasis 0) (stdBasis 0) (stdBasis 0) (stdBasis 1) := by
  have hli : LinearIndependent ℂ ![stdBasis 0, stdBasis 1] := datum_D0.2.2.1
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun h => one_ne_zero (congrFun h 0), hli,
    Submodule.subset_span (by simp), Submodule.subset_span (by simp),
    by simp [quad_explicit, stdBasis], by simp [quad_explicit, stdBasis], fun u hu u' hu' => ?_⟩
  rcases mem_span_pair.mp hu with ⟨a, b, rfl⟩
  rcases mem_span_pair.mp hu' with ⟨a', b', rfl⟩
  simp [bilin_explicit, stdBasis]

private noncomputable def x0Pt : P625 :=
  Projectivization.mk ℂ (segreVec (stdBasis 0) (stdBasis 4) (stdBasis 0) (stdBasis 4))
    (segreVec_ne_zero datum_open.1 datum_open.2.1 datum_open.2.2.1)

private noncomputable def xD0Pt : P625 :=
  Projectivization.mk ℂ (segreVec (stdBasis 0) (stdBasis 1) (stdBasis 0) (stdBasis 1))
    (segreVec_ne_zero datum_D0.1 datum_D0.2.1 datum_D0.2.2.1)

private noncomputable def xD1Pt : P625 :=
  Projectivization.mk ℂ (segreVec (stdBasis 0) (stdBasis 0) (stdBasis 0) (stdBasis 2))
    (segreVec_ne_zero datum_D1.1 datum_D1.2.1 datum_D1.2.2.1)

private noncomputable def xD01Pt : P625 :=
  Projectivization.mk ℂ (segreVec (stdBasis 0) (stdBasis 0) (stdBasis 0) (stdBasis 1))
    (segreVec_ne_zero datum_D01.1 datum_D01.2.1 datum_D01.2.2.1)

private lemma span_pair_of_li {e f u v : V5} (hli : LinearIndependent ℂ ![u, v])
    (hu : u ∈ Submodule.span ℂ ({e, f} : Set V5)) (hv : v ∈ Submodule.span ℂ ({e, f} : Set V5)) :
    Submodule.span ℂ ({u, v} : Set V5) = Submodule.span ℂ ({e, f} : Set V5) := by
  have hle : Submodule.span ℂ ({u, v} : Set V5) ≤ Submodule.span ℂ ({e, f} : Set V5) :=
    Submodule.span_le.mpr fun x hx => by rcases hx with rfl | rfl <;> assumption
  have hge : 2 ≤ Module.finrank ℂ (Submodule.span ℂ ({u, v} : Set V5)) := by
    have hrng : Set.range ![u, v] = ({u, v} : Set V5) := by
      ext x; simp [or_comm]
    rw [← hrng, finrank_span_eq_card hli, Fintype.card_fin]
  have hle2 : Module.finrank ℂ (Submodule.span ℂ ({e, f} : Set V5)) ≤ 2 :=
    le_trans (finrank_span_le_card ({e, f} : Set V5)) (by simpa using Finset.card_le_two)
  exact Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle)
    (le_trans hle2 hge))

private lemma li_of_not_scale {v₁ v₂ : V5} (hv₁ : v₁ ≠ 0)
    (hnot : ¬ ∃ c : ℂˣ, v₂ = (c : ℂ) • v₁) (hv₂ : v₂ ≠ 0) :
    LinearIndependent ℂ ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]; intro α hα r; rw [Fin.sum_univ_two] at hα
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hα
  by_cases h1 : α 1 = 0
  · rw [h1, zero_smul, add_zero] at hα
    have h0 : α 0 = 0 := (smul_eq_zero.mp hα).resolve_right hv₁
    rcases fin2_eq r with rfl | rfl <;> assumption
  · exfalso; apply hnot
    have hv₂eq : v₂ = (-α 0 / α 1) • v₁ := by
      have : α 1 • v₂ = (-α 0) • v₁ := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hα
      rw [div_eq_inv_mul, ← smul_smul, ← this, smul_smul, inv_mul_cancel₀ h1, one_smul]
    have hc : -α 0 / α 1 ≠ 0 := fun h => hv₂ (by simp [hv₂eq, h])
    exact ⟨Units.mk0 _ hc, hv₂eq⟩

private lemma exists_complement_in_plane {e f v₁ : V5} (hli : LinearIndependent ℂ ![e, f])
    (hv₁ : v₁ ≠ 0) (_ : v₁ ∈ Submodule.span ℂ ({e, f} : Set V5)) :
    ∃ w ∈ Submodule.span ℂ ({e, f} : Set V5), LinearIndependent ℂ ![v₁, w] := by
  by_cases h : ∃ c : ℂˣ, e = (c : ℂ) • v₁
  · refine ⟨f, Submodule.subset_span (by simp),
      li_of_not_scale hv₁ (fun ⟨c', hf⟩ => ?_) (hli.ne_zero 1)⟩
    rcases h with ⟨c, he⟩
    have : f = ((c' : ℂ) * (c⁻¹ : ℂˣ)) • e := by simp [he, hf, smul_smul]
    have hrel := Fintype.linearIndependent_iff.mp hli
      ![-((c' : ℂ) * (c⁻¹ : ℂˣ)), 1] (by simp [Fin.sum_univ_two, this]) 1
    norm_num at hrel
  · exact ⟨e, Submodule.subset_span (by simp), li_of_not_scale hv₁ h (hli.ne_zero 0)⟩

private lemma iso_pair_to_e0_e1 {v₁ w : V5} (hli : LinearIndependent ℂ ![v₁, w])
    (hq₁ : bilin v₁ v₁ = 0) (hqw : bilin w w = 0) (hbw : bilin v₁ w = 0) :
    ∃ g ∈ SO5, g.1 *ᵥ v₁ = stdBasis 0 ∧ ∃ c : ℂˣ, g.1 *ᵥ w = (c : ℂ) • stdBasis 1 := by
  have hv₁0 : v₁ ≠ 0 := by simpa using hli.ne_zero 0
  obtain ⟨k₁, hk₁K, hk₁v⟩ := iso5_to_e0 hv₁0 hq₁
  have hk₁ : k₁ ∈ SO5 := K5_eq_SO5 ▸ hk₁K
  let u : V5 := k₁.1 *ᵥ w
  have hu4 : u 4 = 0 := by
    have := SO5_bilin hk₁ v₁ w; rw [hk₁v, hbw] at this; change bilin (stdBasis 0) u = 0 at this; rw [bilin_explicit] at this
    simpa [stdBasis] using this
  have huq : 2 * (u 1 * u 3) + u 2 ^ 2 = 0 := by
    have := SO5_bilin hk₁ w w; change bilin u u = bilin w w at this; rw [hqw, quad_explicit, hu4] at this; linear_combination this
  have hu13 : u 1 ≠ 0 ∨ u 3 ≠ 0 := by
    by_contra hn; push Not at hn
    have hu2 : u 2 = 0 := sq_eq_zero_iff.mp (by simpa [hn.1] using huq)
    have hueq : u = u 0 • stdBasis 0 := by ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [stdBasis, hn.1, hn.2, hu2, hu4]
    have hweq : w = u 0 • v₁ := (gl_mulVec_inj k₁)
      (by show u = k₁.1 *ᵥ (u 0 • v₁); rw [Matrix.mulVec_smul, hk₁v]; exact hueq)
    have := Fintype.linearIndependent_iff.mp hli ![-u 0, 1]
      (by simp [Fin.sum_univ_two, hweq]) 1
    norm_num at this
  have hK3_fix0 : ∀ k ∈ K3, k.1 *ᵥ stdBasis 0 = stdBasis 0 ∧ k ∈ SO5 := fun k hk => by
    have hH : k ∈ Hsub ∧ k.1 0 0 = 1 := (by have h' : k ∈ (K3 : Set GL5) := hk; rwa [K3_eq_Hsub_one] at h')
    refine ⟨?_, hH.1.1⟩; ext i; by_cases h : i = 0
    · subst h; simp [stdBasis, hH.2]
    · simp [stdBasis, Pi.single_apply, Matrix.mulVec, dotProduct, h, hH.1.2.1 i h]
  obtain ⟨k₂, hk₂, hk₂1⟩ : ∃ k₂ ∈ K3, (k₂.1 *ᵥ u) 1 ≠ 0 := by
    rcases hu13 with h1 | h3
    · exact ⟨1, K3.one_mem, by simpa using h1⟩
    · let w13 := rootU 6 (-1) * rootU 7 2 * rootU 6 (-1)
      have hw : w13 ∈ K3 := K3.mul_mem (K3.mul_mem (rootU6_mem_K3 _) (rootU7_mem_K3 _))
        (rootU6_mem_K3 _)
      refine ⟨w13, hw, ?_⟩
      have hval : (w13.1 *ᵥ u) 1 = -(1 / 2 : ℂ) * u 3 := by
        change (((rootU 6 (-1)).1 * (rootU 7 2).1 * (rootU 6 (-1)).1) *ᵥ u) 1 = _
        simp only [← Matrix.mulVec_mulVec, rootU_mv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hu4]
        norm_num; ring
      rw [hval]; simp [h3]
  let u' : V5 := k₂.1 *ᵥ u
  have hu'4 : u' 4 = 0 := by
    have := SO5_bilin (hK3_fix0 k₂ hk₂).2 (stdBasis 0) u
    rw [(hK3_fix0 k₂ hk₂).1, bilin_explicit, bilin_explicit] at this
    simpa [stdBasis, hu4] using this
  have hu'q : 2 * (u' 1 * u' 3) + u' 2 ^ 2 = 0 := by
    have := SO5_bilin (hK3_fix0 k₂ hk₂).2 u u
    change bilin u' u' = bilin u u at this; rw [quad_explicit, hu'4, quad_explicit, hu4] at this; linear_combination this + huq
  let k₃ : GL5 := rootU 7 (-u' 2 / u' 1)
  have hk₃ : k₃ ∈ K3 := rootU7_mem_K3 _
  let u'' : V5 := k₃.1 *ᵥ u'
  have hu''1 : u'' 1 = u' 1 := by simp [u'', k₃, rootU_mv]
  have hu''2 : u'' 2 = 0 := by
    simp only [u'', k₃, rootU_mv, Matrix.cons_val]; rw [div_mul_cancel₀ _ hk₂1, add_neg_cancel]
  have hu''3 : u'' 3 = 0 := by
    simp only [u'', k₃, rootU_mv, Matrix.cons_val]
    have : 2 * u' 1 * (u' 3 - (-u' 2 / u' 1) * u' 2 - (-u' 2 / u' 1) ^ 2 / 2 * u' 1) = 0 := by
      have hne : u' 1 ≠ 0 := hk₂1; field_simp [hne]; linear_combination hu'q
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hk₂1)
  have hu''4 : u'' 4 = 0 := by simp [u'', k₃, rootU_mv, hu'4]
  let k₄ : GL5 := rootU 0 (-u'' 0 / u' 1)
  refine ⟨k₄ * k₃ * k₂ * k₁,
    SO5.mul_mem (SO5.mul_mem (SO5.mul_mem (rootU_mem_SO5 0 _) (hK3_fix0 k₃ hk₃).2)
      (hK3_fix0 k₂ hk₂).2) hk₁, ?_, Units.mk0 (u' 1) hk₂1, ?_⟩
  · have hfix : k₄.1 *ᵥ stdBasis 0 = stdBasis 0 := by
      rw [rootU_mv]; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [stdBasis]
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hk₁v, (hK3_fix0 k₂ hk₂).1,
      (hK3_fix0 k₃ hk₃).1, hfix]
  · have hmv : (k₄ * k₃ * k₂ * k₁).1 *ᵥ w = k₄.1 *ᵥ u'' := by
      simp only [u'', u', u, Units.val_mul, ← Matrix.mulVec_mulVec]
    rw [hmv, rootU_mv]; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl
    · change (![u'' 0 + (-u'' 0 / u' 1) * u'' 1, u'' 1, u'' 2, u'' 3 - (-u'' 0 / u' 1) * u'' 4, u'' 4] : V5) 0 = (u' 1) * (stdBasis 1 : V5) 0
      simp only [Matrix.cons_val_zero, hu''1, stdBasis, Pi.single_eq_of_ne (show (0 : Fin 5) ≠ 1 by omega), mul_zero]; rw [neg_div, neg_mul, div_mul_cancel₀ _ hk₂1, add_neg_cancel]
    all_goals simp [stdBasis, hu''1, hu''2, hu''3, hu''4]

private lemma orbit_open_eq (p : P625) :
    (p ∈ Xset ∧ p ∉ Dset 0 ∧ p ∉ Dset 1) ↔ ∃ g ∈ SO5, projRightAct repSO5 x0Pt g = p := by
  have hx0 : x0Pt ∈ Xset ∧ x0Pt ∉ Dset 0 ∧ x0Pt ∉ Dset 1 := by
    refine ⟨mk_segre_mem_X datum_open, ?_, ?_⟩
    · rw [x0Pt, mk_segre_mem_D0 datum_open]; rintro ⟨_, h, _⟩
      simp [bilin_explicit, stdBasis] at h
    · rw [x0Pt, mk_segre_mem_D1 datum_open]; rintro ⟨c, hc⟩
      have := congrFun hc 4; simp [stdBasis] at this
  refine ⟨fun ⟨hpX, hp0, hp1⟩ => ?_, fun ⟨g, hg, hgp⟩ => ?_⟩
  · rcases (mem_X_iff p).mp hpX with ⟨v₁, v₂, e, f, hd, rfl⟩
    rw [mk_segre_mem_D0 hd] at hp0; rw [mk_segre_mem_D1 hd] at hp1
    have hli12 : LinearIndependent ℂ ![v₁, v₂] := li_of_not_scale hd.1 hp1 hd.2.1
    have hsp : Submodule.span ℂ ({v₁, v₂} : Set V5) = Submodule.span ℂ ({e, f} : Set V5) :=
      span_pair_of_li hli12 hd.2.2.2.1 hd.2.2.2.2.1
    have hb12 : bilin v₁ v₂ ≠ 0 := fun hb0 => hp0 <| by
      have hall : ∀ u ∈ Submodule.span ℂ ({e, f} : Set V5),
          ∀ u' ∈ Submodule.span ℂ ({e, f} : Set V5), bilin u u' = 0 := fun u hu u' hu' => by
        rw [← hsp] at hu hu'
        rcases mem_span_pair.mp hu with ⟨a, b, rfl⟩
        rcases mem_span_pair.mp hu' with ⟨a', b', rfl⟩
        simp [bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right,
          hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hb0, bilin_comm v₂ v₁]
      exact ⟨hall e (Submodule.subset_span (by simp)) e (Submodule.subset_span (by simp)),
             hall e (Submodule.subset_span (by simp)) f (Submodule.subset_span (by simp)),
             hall f (Submodule.subset_span (by simp)) f (Submodule.subset_span (by simp))⟩
    obtain ⟨k₁, hk₁K, hk₁v⟩ := iso5_to_e0 hd.1 hd.2.2.2.2.2.1
    have hk₁ : k₁ ∈ SO5 := K5_eq_SO5 ▸ hk₁K
    let u : V5 := (bilin v₁ v₂)⁻¹ • (k₁.1 *ᵥ v₂)
    have hu4 : u 4 = 1 := by
      have h := SO5_bilin hk₁ v₁ v₂; rw [hk₁v, bilin_explicit] at h
      have h4 : (k₁.1 *ᵥ v₂) 4 = bilin v₁ v₂ := by simpa [stdBasis] using h
      simp [u, h4, hb12]
    have huq : bilin u u = 0 := by
      simp [u, bilin_smul_left, bilin_smul_right, SO5_bilin hk₁, hd.2.2.2.2.2.2.1]
    obtain ⟨k₂, hk₂_def⟩ : ∃ x : GL5, x = rootU 4 (u 2) * rootU 2 (u 1) * rootU 0 (u 3) := ⟨_, rfl⟩
    have hk₂ : k₂ ∈ SO5 := hk₂_def ▸ SO5.mul_mem (SO5.mul_mem (rootU_mem_SO5 4 _) (rootU_mem_SO5 2 _))
      (rootU_mem_SO5 0 _)
    have hk₂0 : k₂.1 *ᵥ stdBasis 0 = stdBasis 0 := by
      simp only [hk₂_def, Units.val_mul, ← Matrix.mulVec_mulVec, rootU_mv]
      ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [stdBasis]
    have hk₂u : k₂.1 *ᵥ u = stdBasis 4 := by
      have h1 : (k₂.1 *ᵥ u) 1 = 0 := by
        rw [hk₂_def]; change (((rootU 4 _).1 * (rootU 2 _).1 * (rootU 0 _).1) *ᵥ u) 1 = _
        simp [← Matrix.mulVec_mulVec, rootU_mv, hu4]
      have h2 : (k₂.1 *ᵥ u) 2 = 0 := by
        rw [hk₂_def]; change (((rootU 4 _).1 * (rootU 2 _).1 * (rootU 0 _).1) *ᵥ u) 2 = _
        simp [← Matrix.mulVec_mulVec, rootU_mv, hu4]
      have h3 : (k₂.1 *ᵥ u) 3 = 0 := by
        rw [hk₂_def]; change (((rootU 4 _).1 * (rootU 2 _).1 * (rootU 0 _).1) *ᵥ u) 3 = _
        simp [← Matrix.mulVec_mulVec, rootU_mv, hu4]
      have h4 : (k₂.1 *ᵥ u) 4 = 1 := by
        rw [hk₂_def]; change (((rootU 4 _).1 * (rootU 2 _).1 * (rootU 0 _).1) *ᵥ u) 4 = _
        simp [← Matrix.mulVec_mulVec, rootU_mv, hu4]
      have h0 : (k₂.1 *ᵥ u) 0 = 0 := by
        have hq' := SO5_bilin hk₂ u u; rw [huq, quad_explicit, h1, h2, h4] at hq'; linear_combination hq' / 2
      ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [stdBasis, h0, h1, h2, h3, h4]
    let g : GL5 := k₂ * k₁
    have hg : g ∈ SO5 := SO5.mul_mem hk₂ hk₁
    refine ⟨g, hg, ?_⟩
    rw [x0Pt, act_mk_segre hg datum_open]
    have hv₁' : g⁻¹.1 *ᵥ stdBasis 0 = v₁ := by
      have : g.1 *ᵥ v₁ = stdBasis 0 := by simp [g, ← Matrix.mulVec_mulVec, hk₁v, hk₂0]
      rw [← this, Matrix.mulVec_mulVec]; simp
    have hv₂' : g⁻¹.1 *ᵥ stdBasis 4 = (bilin v₁ v₂)⁻¹ • v₂ := by
      have : g.1 *ᵥ ((bilin v₁ v₂)⁻¹ • v₂) = stdBasis 4 := by
        simpa [g, u, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec] using hk₂u
      rw [← this, Matrix.mulVec_mulVec]; simp
    exact mk_segre_eq_of_scale hd (geomDatum_act (SO5.inv_mem hg) datum_open)
      1 (Units.mk0 _ (inv_ne_zero hb12)) (by rw [hv₁', Units.val_one, one_smul]) hv₂'
      (by
        rw [hv₁', hv₂', ← hsp]
        apply le_antisymm <;> apply Submodule.span_le.mpr <;> (intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx; rcases hx with hx | hx <;> subst x)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.subset_span (by simp)
        · have hmem := Submodule.smul_mem (Submodule.span ℂ ({v₁, (bilin v₁ v₂)⁻¹ • v₂} : Set V5))
            (bilin v₁ v₂) (Submodule.subset_span (a := (bilin v₁ v₂)⁻¹ • v₂) (by simp))
          rwa [smul_smul, mul_inv_cancel₀ hb12, one_smul] at hmem)
  · subst hgp
    refine ⟨Xset_invariant hg hx0.1, fun h0 => hx0.2.1 ?_, fun h1 => hx0.2.2 ?_⟩
    · simpa [projRightAct_mul, projRightAct_one] using Dset_invariant 0 (SO5.inv_mem hg) h0
    · simpa [projRightAct_mul, projRightAct_one] using Dset_invariant 1 (SO5.inv_mem hg) h1

private lemma orbit_D0_eq (p : P625) :
    (p ∈ Xset ∧ p ∈ Dset 0 ∧ p ∉ Dset 1) ↔ ∃ g ∈ SO5, projRightAct repSO5 xD0Pt g = p := by
  have hx : xD0Pt ∈ Xset ∧ xD0Pt ∈ Dset 0 ∧ xD0Pt ∉ Dset 1 :=
    ⟨mk_segre_mem_X datum_D0,
     (mk_segre_mem_D0 datum_D0).mpr (by simp [bilin_explicit, stdBasis]),
     fun h => by rcases (mk_segre_mem_D1 datum_D0).mp h with ⟨c, hc⟩; simpa [stdBasis] using congrFun hc 1⟩
  refine ⟨fun ⟨hpX, hp0, hp1⟩ => ?_, by rintro ⟨g, hg, rfl⟩; exact
    ⟨Xset_invariant hg hx.1, Dset_invariant 0 hg hx.2.1, fun h1 => hx.2.2
      (by simpa [projRightAct_mul, projRightAct_one] using Dset_invariant 1 (SO5.inv_mem hg) h1)⟩⟩
  rcases (mem_X_iff p).mp hpX with ⟨v₁, v₂, e, f, hd, rfl⟩
  rw [mk_segre_mem_D0 hd] at hp0; rw [mk_segre_mem_D1 hd] at hp1
  have hli12 := li_of_not_scale hd.1 hp1 hd.2.1
  have hsp := span_pair_of_li hli12 hd.2.2.2.1 hd.2.2.2.2.1
  have hb12 : bilin v₁ v₂ = 0 := by
    rcases mem_span_pair.mp hd.2.2.2.1 with ⟨a, b, rfl⟩
    rcases mem_span_pair.mp hd.2.2.2.2.1 with ⟨a', b', rfl⟩
    simp [bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right,
      hp0.1, hp0.2.1, hp0.2.2, bilin_comm f e]
  obtain ⟨g, hg, hgv₁, c, hgv₂⟩ :=
    iso_pair_to_e0_e1 hli12 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hb12
  refine ⟨g, hg, ?_⟩
  rw [xD0Pt, act_mk_segre hg datum_D0]
  have hv₁' : g⁻¹.1 *ᵥ stdBasis 0 = v₁ := by rw [← hgv₁, Matrix.mulVec_mulVec]; simp
  have hv₂' : g⁻¹.1 *ᵥ stdBasis 1 = ((c⁻¹ : ℂˣ) : ℂ) • v₂ := by
    have : g.1 *ᵥ (((c⁻¹ : ℂˣ) : ℂ) • v₂) = stdBasis 1 := by
      simp [Matrix.mulVec_smul, hgv₂, smul_smul]
    rw [← this]; simp [Matrix.mulVec_mulVec]
  refine mk_segre_eq_of_scale hd (geomDatum_act (SO5.inv_mem hg) datum_D0)
    1 c⁻¹ (by rw [hv₁', Units.val_one, one_smul]) hv₂' ?_
  rw [hv₁', hv₂', ← hsp]
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> (intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx; rcases hx with hx | hx <;> subst x)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · have : v₂ = (c : ℂ) • (((c⁻¹ : ℂˣ) : ℂ) • v₂) := by simp [smul_smul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma orbit_D01_eq (p : P625) :
    (p ∈ Xset ∧ p ∈ Dset 0 ∧ p ∈ Dset 1) ↔ ∃ g ∈ SO5, projRightAct repSO5 xD01Pt g = p := by
  have hx : xD01Pt ∈ Xset ∧ xD01Pt ∈ Dset 0 ∧ xD01Pt ∈ Dset 1 :=
    ⟨mk_segre_mem_X datum_D01,
     (mk_segre_mem_D0 datum_D01).mpr (by simp [bilin_explicit, stdBasis]),
     (mk_segre_mem_D1 datum_D01).mpr ⟨1, by simp⟩⟩
  refine ⟨fun ⟨hpX, hp0, hp1⟩ => ?_, by rintro ⟨g, hg, rfl⟩; exact
    ⟨Xset_invariant hg hx.1, Dset_invariant 0 hg hx.2.1, Dset_invariant 1 hg hx.2.2⟩⟩
  rcases (mem_X_iff p).mp hpX with ⟨v₁, v₂, e, f, hd, rfl⟩
  rw [mk_segre_mem_D0 hd] at hp0; rw [mk_segre_mem_D1 hd] at hp1
  rcases hp1 with ⟨cv, hcv⟩
  obtain ⟨w, hws, hliw⟩ := exists_complement_in_plane hd.2.2.1 hd.1 hd.2.2.2.1
  have hsp := span_pair_of_li hliw hd.2.2.2.1 hws
  have hall0 : ∀ u ∈ Submodule.span ℂ ({e, f} : Set V5),
      ∀ u' ∈ Submodule.span ℂ ({e, f} : Set V5), bilin u u' = 0 := fun u hu u' hu' => by
    rcases mem_span_pair.mp hu with ⟨a, b, rfl⟩
    rcases mem_span_pair.mp hu' with ⟨a', b', rfl⟩
    simp [bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right,
      hp0.1, hp0.2.1, hp0.2.2, bilin_comm f e]
  obtain ⟨g, hg, hgv₁, c, hgw⟩ := iso_pair_to_e0_e1 hliw hd.2.2.2.2.2.1
    (hall0 w hws w hws) (hall0 v₁ hd.2.2.2.1 w hws)
  refine ⟨g, hg, ?_⟩
  rw [xD01Pt, act_mk_segre hg datum_D01]
  have hv₁' : g⁻¹.1 *ᵥ stdBasis 0 = v₁ := by rw [← hgv₁, Matrix.mulVec_mulVec]; simp
  have hw' : g⁻¹.1 *ᵥ stdBasis 1 = ((c⁻¹ : ℂˣ) : ℂ) • w := by
    have : g.1 *ᵥ (((c⁻¹ : ℂˣ) : ℂ) • w) = stdBasis 1 := by
      simp [Matrix.mulVec_smul, hgw, smul_smul]
    rw [← this]; simp [Matrix.mulVec_mulVec]
  refine mk_segre_eq_of_scale hd (geomDatum_act (SO5.inv_mem hg) datum_D01)
    1 cv⁻¹ (by rw [hv₁', Units.val_one, one_smul]) (by rw [hv₁', hcv, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ cv.ne_zero, one_smul]) ?_
  rw [hv₁', hw', ← hsp]
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> (intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx; rcases hx with hx | hx <;> subst x)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · have : w = (c : ℂ) • (((c⁻¹ : ℂˣ) : ℂ) • w) := by simp [smul_smul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma orbit_D1_eq (p : P625) :
    (p ∈ Xset ∧ p ∉ Dset 0 ∧ p ∈ Dset 1) ↔ ∃ g ∈ SO5, projRightAct repSO5 xD1Pt g = p := by
  have hx : xD1Pt ∈ Xset ∧ xD1Pt ∉ Dset 0 ∧ xD1Pt ∈ Dset 1 :=
    ⟨mk_segre_mem_X datum_D1,
     fun h => by have := ((mk_segre_mem_D0 datum_D1).mp h).2.2; simp [bilin_explicit, stdBasis] at this,
     (mk_segre_mem_D1 datum_D1).mpr ⟨1, by simp⟩⟩
  refine ⟨fun ⟨hpX, hp0, hp1⟩ => ?_, by rintro ⟨g, hg, rfl⟩; exact
    ⟨Xset_invariant hg hx.1,
     fun h0 => hx.2.1 (by simpa [projRightAct_mul, projRightAct_one] using Dset_invariant 0 (SO5.inv_mem hg) h0),
     Dset_invariant 1 hg hx.2.2⟩⟩
  rcases (mem_X_iff p).mp hpX with ⟨v₁, v₂, e, f, hd, rfl⟩
  rw [mk_segre_mem_D0 hd] at hp0; rw [mk_segre_mem_D1 hd] at hp1
  rcases hp1 with ⟨cv, hcv⟩
  obtain ⟨w, hws, hliw⟩ := exists_complement_in_plane hd.2.2.1 hd.1 hd.2.2.2.1
  have hsp := span_pair_of_li hliw hd.2.2.2.1 hws
  have hbw : bilin v₁ w = 0 := by
    have hsec := hd.2.2.2.2.2.2.2 w hws w hws
    rw [hcv, bilin_smul_right, hd.2.2.2.2.2.1, mul_zero, zero_mul] at hsec
    rw [bilin_smul_left] at hsec
    have : 2 * (cv : ℂ) * (bilin v₁ w) ^ 2 = 0 := by linear_combination -hsec
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero cv.ne_zero))
  have hqw : bilin w w ≠ 0 := fun hqw0 => hp0 <| by
    have hall : ∀ u ∈ Submodule.span ℂ ({e, f} : Set V5),
        ∀ u' ∈ Submodule.span ℂ ({e, f} : Set V5), bilin u u' = 0 := fun u hu u' hu' => by
      rw [← hsp] at hu hu'
      rcases mem_span_pair.mp hu with ⟨a, b, rfl⟩
      rcases mem_span_pair.mp hu' with ⟨a', b', rfl⟩
      simp [bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right,
        hd.2.2.2.2.2.1, hqw0, hbw, bilin_comm w v₁]
    exact ⟨hall e (Submodule.subset_span (by simp)) e (Submodule.subset_span (by simp)),
           hall e (Submodule.subset_span (by simp)) f (Submodule.subset_span (by simp)),
           hall f (Submodule.subset_span (by simp)) f (Submodule.subset_span (by simp))⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (bilin w w)
  have hs0 : s ≠ 0 := fun h => hqw (by simp [hs, h])
  let w₁ : V5 := s⁻¹ • w
  have hqw₁ : bilin w₁ w₁ = 1 := by
    simp only [w₁, bilin_smul_left, bilin_smul_right, hs]; field_simp
  obtain ⟨k₁, hk₁K, hk₁v⟩ := iso5_to_e0 hd.1 hd.2.2.2.2.2.1
  have hk₁ : k₁ ∈ SO5 := K5_eq_SO5 ▸ hk₁K
  let u : V5 := k₁.1 *ᵥ w₁
  have hu4 : u 4 = 0 := by
    have := SO5_bilin hk₁ v₁ w₁
    rw [hk₁v, bilin_explicit] at this
    have hr : bilin v₁ w₁ = 0 := by simp [w₁, bilin_smul_right, hbw]
    rw [hr] at this; simpa [stdBasis] using this
  have huq : 2 * (u 1 * u 3) + u 2 ^ 2 = 1 := by
    have := SO5_bilin hk₁ w₁ w₁; change bilin u u = bilin w₁ w₁ at this; rw [hqw₁, quad_explicit, hu4] at this; linear_combination this
  obtain ⟨k₂, hk₂S, hk₂0, hk₂u⟩ :
      ∃ k₂ ∈ SO5, k₂.1 *ᵥ stdBasis 0 = stdBasis 0 ∧
        (k₂.1 *ᵥ u) 1 = 0 ∧ (k₂.1 *ᵥ u) 2 = 1 ∧ (k₂.1 *ᵥ u) 3 = 0 ∧ (k₂.1 *ᵥ u) 4 = 0 := by
    have hp13_0 : p13.1 *ᵥ stdBasis 0 = stdBasis 0 := by
      ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [p13, p13Mat, stdBasis, Matrix.mulVec, dotProduct]
    have hu6_0 : ∀ t, (rootU 6 t).1 *ᵥ stdBasis 0 = stdBasis 0 := fun t => by rw [rootU_mv]; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [stdBasis]
    have hu7_0 : ∀ t, (rootU 7 t).1 *ᵥ stdBasis 0 = stdBasis 0 := fun t => by rw [rootU_mv]; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [stdBasis]
    have hreduce1 : ∀ y : V5, y 4 = 0 → 2 * (y 1 * y 3) + y 2 ^ 2 = 1 → y 1 ≠ 0 →
        ∃ k ∈ SO5, k.1 *ᵥ stdBasis 0 = stdBasis 0 ∧
          (k.1 *ᵥ y) 1 = 0 ∧ (k.1 *ᵥ y) 2 = 1 ∧ (k.1 *ᵥ y) 3 = 0 ∧ (k.1 *ᵥ y) 4 = 0 := by
      intro y hy4 hyq hy1
      let t₁ := (1 - y 2) / y 1
      let y' := (rootU 7 t₁).1 *ᵥ y
      have hy'1 : y' 1 = y 1 := by
        simp [y', rootU_mv]
      have hy'2 : y' 2 = 1 := by
        simp only [y', t₁, rootU_mv, Matrix.cons_val]
        field_simp; ring
      have hy'4 : y' 4 = 0 := by
        simp [y', rootU_mv, hy4]
      have hy'3 : y' 3 = 0 := by
        have hq' := SO5_bilin (rootU_mem_SO5 7 t₁) y y
        change bilin y' y' = bilin y y at hq'; rw [quad_explicit, hy'1, hy'2, hy'4, quad_explicit, hy4] at hq'
        have : y 1 * y' 3 = 0 := by linear_combination (hq' + hyq) / 2
        exact (mul_eq_zero.mp this).resolve_left hy1
      refine ⟨rootU 6 (-y 1) * rootU 7 t₁,
        SO5.mul_mem (rootU_mem_SO5 6 _) (rootU_mem_SO5 7 _),
        by simp [← Matrix.mulVec_mulVec, hu7_0, hu6_0], ?_⟩
      have hmv : (rootU 6 (-y 1) * rootU 7 t₁).1 *ᵥ y = (rootU 6 (-y 1)).1 *ᵥ y' := by
        simp [y', ← Matrix.mulVec_mulVec]
      rw [hmv]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [rootU_mv,
          hy'1, hy'2, hy'3, hy'4]
    by_cases h1 : u 1 ≠ 0
    · exact hreduce1 u hu4 huq h1
    push Not at h1
    by_cases h3 : u 3 ≠ 0
    · have hp4 : (p13.1 *ᵥ u) 4 = 0 := by
        simp [p13, p13Mat, Matrix.mulVec, dotProduct, hu4]
      have hp1 : (p13.1 *ᵥ u) 1 ≠ 0 := by
        simpa [p13, p13Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using h3
      have hpq : 2 * ((p13.1 *ᵥ u) 1 * (p13.1 *ᵥ u) 3) + (p13.1 *ᵥ u) 2 ^ 2 = 1 := by
        have := SO5_bilin p13_mem_H.1 u u
        rw [quad_explicit, hp4, quad_explicit, hu4] at this; linear_combination this + huq
      obtain ⟨k, hkS, hk0, hku⟩ := hreduce1 (p13.1 *ᵥ u) hp4 hpq hp1
      exact ⟨k * p13, SO5.mul_mem hkS p13_mem_H.1,
        by simp [← Matrix.mulVec_mulVec, hp13_0, hk0], by simpa [← Matrix.mulVec_mulVec] using hku⟩
    push Not at h3
    have hu2sq : u 2 ^ 2 = 1 := by simpa [h1] using huq
    rcases sq_eq_one_iff.mp hu2sq with hu2 | hu2
    · exact ⟨1, SO5.one_mem, by simp, by simp [h1, h3, hu2, hu4]⟩
    · refine ⟨p13, p13_mem_H.1, hp13_0, ?_⟩
      simp [p13, p13Mat, Matrix.mulVec, dotProduct, h1, h3, hu2, hu4]
  let u' := k₂.1 *ᵥ u
  let k₃ := rootU 4 (-u' 0)
  let g := k₃ * k₂ * k₁
  have hg : g ∈ SO5 := SO5.mul_mem (SO5.mul_mem (rootU_mem_SO5 4 _) hk₂S) hk₁
  have hgv₁ : g.1 *ᵥ v₁ = stdBasis 0 := by
    have hk₃0 : k₃.1 *ᵥ stdBasis 0 = stdBasis 0 := by simp only [k₃, rootU_mv]; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [stdBasis]
    simp [g, ← Matrix.mulVec_mulVec, hk₁v, hk₂0, hk₃0]
  have hgw₁ : g.1 *ᵥ w₁ = stdBasis 2 := by
    have hmv : g.1 *ᵥ w₁ = k₃.1 *ᵥ u' := by simp [g, u', u, ← Matrix.mulVec_mulVec]
    rw [hmv]; rcases hk₂u with ⟨h1, h2, h3, h4⟩
    simp only [k₃, rootU_mv]; ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl
    · change u' 0 + -u' 0 * u' 2 - (-u' 0) ^ 2 / 2 * u' 4 = (stdBasis 2 : V5) 0
      dsimp only [u']; rw [h2, h4]; simp [stdBasis]
    · simp only [Matrix.cons_val_one, stdBasis, Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 2 by omega)]; exact h1
    · change u' 2 - -u' 0 * u' 4 = (stdBasis 2 : V5) 2
      dsimp only [u']; rw [h2, h4]; simp [stdBasis]
    · simp only [Matrix.cons_val, stdBasis, Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 2 by omega)]; exact h3
    · simp only [Matrix.cons_val, stdBasis, Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 2 by omega)]; exact h4
  refine ⟨g, hg, ?_⟩
  rw [xD1Pt, act_mk_segre hg datum_D1]
  have hv₁' : g⁻¹.1 *ᵥ stdBasis 0 = v₁ := by rw [← hgv₁, Matrix.mulVec_mulVec]; simp
  have hw' : g⁻¹.1 *ᵥ stdBasis 2 = s⁻¹ • w := by
    change _ = w₁; rw [← hgw₁, Matrix.mulVec_mulVec]; simp
  refine mk_segre_eq_of_scale hd (geomDatum_act (SO5.inv_mem hg) datum_D1)
    1 cv⁻¹ (by rw [hv₁', Units.val_one, one_smul]) (by rw [hv₁', hcv, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ cv.ne_zero, one_smul]) ?_
  rw [hv₁', hw', ← hsp]
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> (intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx; rcases hx with hx | hx <;> subst x)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · have hmem := Submodule.smul_mem (Submodule.span ℂ ({v₁, s⁻¹ • w} : Set V5))
      s (Submodule.subset_span (a := s⁻¹ • w) (by simp))
    rwa [smul_smul, mul_inv_cancel₀ hs0, one_smul] at hmem

private lemma stab_x0_eq_Hsub :
    {g ∈ (SO5 : Set GL5) | projRightAct repSO5 x0Pt g = x0Pt} = (Hsub : Set GL5) := by
  ext g; simp only [mem_ofPred, SetLike.mem_coe]
  refine ⟨fun ⟨hg, hfix⟩ => ?_, fun hgH => ⟨hgH.1, ?_⟩⟩
  · have hgi := SO5.inv_mem hg
    rw [x0Pt, act_mk_segre hg datum_open] at hfix
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hfix
    have hent : ∀ a b i j,
        (g⁻¹.1 *ᵥ stdBasis 0) a * (g⁻¹.1 *ᵥ stdBasis 4) b *
          ((g⁻¹.1 *ᵥ stdBasis 0) i * (g⁻¹.1 *ᵥ stdBasis 4) j -
           (g⁻¹.1 *ᵥ stdBasis 0) j * (g⁻¹.1 *ᵥ stdBasis 4) i) =
        (c : ℂ) * ((stdBasis 0) a * (stdBasis 4) b *
          ((stdBasis 0) i * (stdBasis 4) j - (stdBasis 0) j * (stdBasis 4) i)) := fun a b i j => by
      have := congrFun hc (eIdx (a, b, i, j))
      simpa only [Units.smul_def, Pi.smul_apply, smul_eq_mul, segreVec, Equiv.symm_apply_apply] using this.symm
    have h04 := hent 0 4 0 4
    have hnz : (stdBasis 0 : V5) 0 * (stdBasis 4 : V5) 4 *
        ((stdBasis 0 : V5) 0 * (stdBasis 4 : V5) 4 -
         (stdBasis 0 : V5) 4 * (stdBasis 4 : V5) 0) = 1 := by simp [stdBasis]
    rw [hnz, mul_one] at h04
    have hw_ne : (g⁻¹.1 *ᵥ stdBasis 0) 0 * (g⁻¹.1 *ᵥ stdBasis 4) 4 -
        (g⁻¹.1 *ᵥ stdBasis 0) 4 * (g⁻¹.1 *ᵥ stdBasis 4) 0 ≠ 0 :=
      right_ne_zero_of_mul (h04.symm ▸ c.ne_zero)
    have hb4_ne : (g⁻¹.1 *ᵥ stdBasis 4) 4 ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (h04.symm ▸ c.ne_zero))
    have ha0_ne : (g⁻¹.1 *ᵥ stdBasis 0) 0 ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (h04.symm ▸ c.ne_zero))
    have hgiH : g⁻¹ ∈ Hsub := by
      refine ⟨hgi, fun i hi => ?_, fun i hi => ?_⟩
      · have h := hent i 4 0 4
        have hr : (stdBasis 0 : V5) i = 0 := by simp [stdBasis, hi]
        rw [hr, zero_mul, zero_mul, mul_zero] at h
        have h' := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hw_ne)).resolve_right hb4_ne
        simpa [stdBasis] using h'
      · have h := hent 0 i 0 4
        have hr : (stdBasis 4 : V5) i = 0 := by simp [stdBasis, hi]
        rw [hr, mul_zero, zero_mul, mul_zero] at h
        have h' := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hw_ne)).resolve_left ha0_ne
        simpa [stdBasis] using h'
    simpa using Hsub.inv_mem hgiH
  · have hgiH := Hsub.inv_mem hgH
    obtain ⟨_, ha, hb, _, _⟩ := H_row_zero hgiH.1 hgiH.2
    have hv1 : g⁻¹.1 *ᵥ stdBasis 0 = g⁻¹.1 0 0 • stdBasis 0 := by
      ext i; by_cases h : i = 0
      · subst h; simp [stdBasis]
      · rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (0 : Fin 5)
            (fun j hj => by simp [stdBasis, Pi.single_eq_of_ne hj])]
        simp only [stdBasis, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne h, mul_one, mul_zero]
        exact hgiH.2.1 i h
    have hv4 : g⁻¹.1 *ᵥ stdBasis 4 = g⁻¹.1 4 4 • stdBasis 4 := by
      ext i; by_cases h : i = 4
      · subst h; simp [stdBasis]
      · rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (4 : Fin 5)
            (fun j hj => by simp [stdBasis, Pi.single_eq_of_ne hj])]
        simp only [stdBasis, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne h, mul_one, mul_zero]
        exact hgiH.2.2 i h
    rw [x0Pt, act_mk_segre hgH.1 datum_open]
    refine mk_segre_eq_of_scale datum_open (geomDatum_act hgiH.1 datum_open)
      (Units.mk0 _ ha) (Units.mk0 _ hb) hv1 hv4 ?_
    rw [hv1, hv4]
    apply le_antisymm <;> apply Submodule.span_le.mpr <;> (intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx; rcases hx with hx | hx <;> subst x)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have hm := Submodule.smul_mem (Submodule.span ℂ {g⁻¹.1 0 0 • stdBasis 0, g⁻¹.1 4 4 • stdBasis 4})
        (g⁻¹.1 0 0)⁻¹ (Submodule.subset_span (Set.mem_insert _ _))
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at hm
    · have hm := Submodule.smul_mem (Submodule.span ℂ {g⁻¹.1 0 0 • stdBasis 0, g⁻¹.1 4 4 • stdBasis 4})
        (g⁻¹.1 4 4)⁻¹ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rwa [smul_smul, inv_mul_cancel₀ hb, one_smul] at hm

/-! ### 8. Smooth normal-crossing 6D affine charts, orbit closures, and irreducibility -/

private noncomputable def chartV1 (z : Fin 6 → ℂ) : V5 :=
  ![1, z 0, z 1, z 2, -(z 0 * z 2 + (1 / 2 : ℂ) * z 1 ^ 2)]

private noncomputable def chartW (z : Fin 6 → ℂ) : V5 :=
  let a3 := z 3 ^ 2 * (-(1 / 2 : ℂ)) + z 4
  ![0, 1, z 3, a3, -(z 2 + z 3 * z 1 + a3 * z 0) - z 5 * z 4]

private noncomputable def chartV2 (z : Fin 6 → ℂ) : V5 :=
  chartV1 z + z 5 • chartW z

private lemma chartDatum (z : Fin 6 → ℂ) :
    IsGeomDatum (chartV1 z) (chartV2 z) (chartV1 z) (chartW z) := by
  have hli : LinearIndependent ℂ ![chartV1 z, chartW z] := by
    rw [Fintype.linearIndependent_iff]; intro α hα r; rw [Fin.sum_univ_two] at hα
    have h0 := congrFun hα 0; simp [chartV1, chartW] at h0
    have h1 := congrFun hα 1; simp [chartV1, chartW, h0] at h1
    rcases fin2_eq r with rfl | rfl <;> assumption
  have hq1 : bilin (chartV1 z) (chartV1 z) = 0 := by rw [quad_explicit]; simp only [chartV1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hqw : bilin (chartW z) (chartW z) = 2 * z 4 := by simp [quad_explicit, chartW]; ring
  have hbw : bilin (chartV1 z) (chartW z) = -(z 5 * z 4) := by
    simp [bilin_explicit, chartV1, chartW]; ring
  have hq2 : bilin (chartV2 z) (chartV2 z) = 0 := by
    simp only [chartV2, bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right,
      bilin_comm (chartW z) (chartV1 z), hq1, hqw, hbw]; ring
  have hb12 : bilin (chartV1 z) (chartV2 z) = -(z 5 ^ 2 * z 4) := by
    simp only [chartV2, bilin_add_right, bilin_smul_right, hq1, hbw]; ring
  have hb2w : bilin (chartV2 z) (chartW z) = z 5 * z 4 := by
    simp only [chartV2, bilin_add_left, bilin_smul_left, hbw, hqw]; ring
  refine ⟨fun h => one_ne_zero (congrFun h (0 : Fin 5)), fun h => by have h0 : chartV2 z 0 = 0 := congrFun h 0; simp [chartV2, chartV1, chartW] at h0,
    hli, Submodule.subset_span (by simp),
    Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))),
    hq1, hq2, fun u hu u' hu' => ?_⟩
  rcases mem_span_pair.mp hu with ⟨a, b, rfl⟩
  rcases mem_span_pair.mp hu' with ⟨a', b', rfl⟩
  simp only [bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right,
    bilin_comm (chartW z) (chartV1 z), bilin_comm (chartV2 z) (chartV1 z), hq1, hqw, hbw,
    hb12, hb2w]; ring

private noncomputable def chartVec (z : Fin 6 → ℂ) : Fin 625 → ℂ :=
  segreVec (chartV1 z) (chartV2 z) (chartV1 z) (chartW z)

private lemma chartVec_base (z : Fin 6 → ℂ) : chartVec z (eIdx (0, 0, 0, 1)) = 1 := by
  simp [chartVec, segreVec, chartV1, chartV2, chartW]

private noncomputable def basePhi (z : Fin 6 → ℂ) : P625 :=
  Projectivization.mk ℂ (chartVec z)
    (segreVec_ne_zero (chartDatum z).1 (chartDatum z).2.1 (chartDatum z).2.2.1)

private noncomputable def chartV1Poly : Fin 5 → MvPolynomial (Fin 6) ℂ
  | 0 => 1
  | 1 => MvPolynomial.X 0
  | 2 => MvPolynomial.X 1
  | 3 => MvPolynomial.X 2
  | 4 => -(MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.C (1 / 2) * MvPolynomial.X 1 ^ 2)

private noncomputable def chartWPoly : Fin 5 → MvPolynomial (Fin 6) ℂ
  | 0 => 0
  | 1 => 1
  | 2 => MvPolynomial.X 3
  | 3 => MvPolynomial.X 3 ^ 2 * MvPolynomial.C (-(1 / 2)) + MvPolynomial.X 4
  | 4 => -(MvPolynomial.X 2 + MvPolynomial.X 3 * MvPolynomial.X 1 +
      (MvPolynomial.X 3 ^ 2 * MvPolynomial.C (-(1 / 2)) + MvPolynomial.X 4) * MvPolynomial.X 0) -
      MvPolynomial.X 5 * MvPolynomial.X 4

private noncomputable def basePoly (m : Fin 625) : MvPolynomial (Fin 6) ℂ :=
  let (a, b, i, j) := eIdx.symm m
  chartV1Poly a * (chartV1Poly b + MvPolynomial.X 5 * chartWPoly b) *
    (chartV1Poly i * chartWPoly j - chartV1Poly j * chartWPoly i)

private lemma eval_basePoly (z : Fin 6 → ℂ) (m : Fin 625) :
    MvPolynomial.eval z (basePoly m) = chartVec z m := by
  have hv1 : ∀ a, MvPolynomial.eval z (chartV1Poly a) = chartV1 z a := fun a => by
    rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp [chartV1Poly, chartV1]
  have hw : ∀ a, MvPolynomial.eval z (chartWPoly a) = chartW z a := fun a => by
    rcases fin5_eq a with rfl | rfl | rfl | rfl | rfl <;> simp [chartWPoly, chartW]
  simp only [basePoly, chartVec, segreVec]
  rcases eIdx.symm m with ⟨a, b, i, j⟩
  simp [hv1, hw, chartV2]

private def baseDeg : Fin 6 → ℕ
  | 4 => 2
  | _ => 1

private noncomputable def baseNum : Fin 6 → MvPolynomial (Fin 625) ℂ
  | 0 => tVar 1 0 0 1
  | 1 => tVar 2 0 0 1
  | 2 => tVar 3 0 0 1
  | 3 => tVar 0 0 0 2
  | 4 => tVar 0 0 0 3 * tVar 0 0 0 1 + MvPolynomial.C (1 / 2) * tVar 0 0 0 2 ^ 2
  | 5 => tVar 0 1 0 1 - tVar 1 0 0 1

private noncomputable def baseDen : Fin 6 → MvPolynomial (Fin 625) ℂ
  | 4 => tVar 0 0 0 1 * tVar 0 0 0 1
  | _ => tVar 0 0 0 1

private lemma baseNumDen_homog (j : Fin 6) :
    (baseNum j).IsHomogeneous (baseDeg j) ∧ (baseDen j).IsHomogeneous (baseDeg j) := by
  have h1 := tVar_homog
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨h1 .., h1 ..⟩
  · exact ⟨h1 .., h1 ..⟩
  · exact ⟨h1 .., h1 ..⟩
  · exact ⟨h1 .., h1 ..⟩
  · refine ⟨?_, by simpa [baseDen, baseDeg] using (h1 ..).mul (h1 ..)⟩
    have hm2 : ∀ a b c d a' b' c' d', (tVar a b c d * tVar a' b' c' d').IsHomogeneous 2 :=
      fun _ _ _ _ _ _ _ _ => (show (1 : ℕ) + 1 = 2 from rfl) ▸ (h1 ..).mul (h1 ..)
    refine (hm2 ..).add ?_; rw [sq]; exact (zero_add 2) ▸ (MvPolynomial.isHomogeneous_C (Fin 625) (1 / 2 : ℂ)).mul (hm2 ..)
  · exact ⟨(h1 ..).sub (h1 ..), h1 ..⟩

private lemma baseInv_chartVec (z : Fin 6 → ℂ) (j : Fin 6) :
    MvPolynomial.eval (chartVec z) (baseNum j) / MvPolynomial.eval (chartVec z) (baseDen j) =
      z j := by
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [baseNum, baseDen, tVar, chartVec, segreVec, chartV1, chartV2, chartW]; try ring)

private lemma baseInv_rep (z : Fin 6 → ℂ) (j : Fin 6) :
    MvPolynomial.eval (basePhi z).rep (baseNum j) /
      MvPolynomial.eval (basePhi z).rep (baseDen j) = z j := by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp (Projectivization.mk_rep (basePhi z))
  have hrep : (basePhi z).rep = (u : ℂ) • chartVec z := by rw [← hu, Units.smul_def]
  obtain ⟨hn, hd⟩ := baseNumDen_homog j
  rw [hrep, homog_eval_smul hn, homog_eval_smul hd,
    mul_div_mul_left _ _ (pow_ne_zero _ u.ne_zero), baseInv_chartVec]

private noncomputable def baseU0 : Set P625 := {p ∈ Xset | p.rep (eIdx (0, 0, 0, 1)) ≠ 0}

private lemma basePhi_D0 (z : Fin 6 → ℂ) : basePhi z ∈ Dset 0 ↔ z 4 = 0 := by
  dsimp only [basePhi, chartVec]; rw [mk_segre_mem_D0 (chartDatum z)]
  have h1 : bilin (chartV1 z) (chartV1 z) = 0 := (chartDatum z).2.2.2.2.2.1
  have h2 : bilin (chartV1 z) (chartW z) = -(z 5 * z 4) := by
    simp [bilin_explicit, chartV1, chartW]; ring
  have h3 : bilin (chartW z) (chartW z) = 2 * z 4 := by
    simp [quad_explicit, chartW]; ring
  rw [h1, h2, h3]
  exact ⟨fun ⟨_, _, h⟩ => (mul_eq_zero.mp h).resolve_left two_ne_zero,
         fun h => by simp [h]⟩

private lemma basePhi_D1 (z : Fin 6 → ℂ) : basePhi z ∈ Dset 1 ↔ z 5 = 0 := by
  dsimp only [basePhi, chartVec]; rw [mk_segre_mem_D1 (chartDatum z)]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨1, by simp [chartV2, h]⟩⟩
  have h0 := congrFun hc (0 : Fin 5); simp [chartV2, chartV1, chartW] at h0
  have h1 := congrFun hc (1 : Fin 5); simp [chartV2, chartV1, chartW, ← h0] at h1
  exact h1

private lemma basePhi_bijOn : Set.BijOn basePhi univ baseU0 := by
  refine ⟨fun z _ => ⟨mk_segre_mem_X (chartDatum z), fun h0 => ?_⟩,
    fun z₁ _ z₂ _ heq => funext fun j => by rw [← baseInv_rep z₁ j, heq, baseInv_rep z₂ j],
    fun p ⟨hpX, hpnz⟩ => ?_⟩
  · have h0' : MvPolynomial.eval (basePhi z).rep (tVar 0 0 0 1) = 0 := by simpa [tVar] using h0
    have := (homog_eval_mk_eq_zero (tVar_homog 0 0 0 1) (chartVec z) _).mp h0'
    simp [tVar, chartVec_base] at this
  · let z : Fin 6 → ℂ := fun j =>
      MvPolynomial.eval p.rep (baseNum j) / MvPolynomial.eval p.rep (baseDen j)
    refine ⟨z, trivial, ?_⟩
    set c := p.rep (eIdx (0, 0, 0, 1))
    have hc : c ≠ 0 := hpnz
    rcases (mem_X_iff p).mp hpX with ⟨v₁, v₂, e, f, hd, hpeq⟩
    have hmk : Projectivization.mk ℂ p.rep p.rep_nonzero =
        Projectivization.mk ℂ (segreVec v₁ v₂ e f) _ := (Projectivization.mk_rep p).trans hpeq
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
    have hT : ∀ a b i j, p.rep (eIdx (a, b, i, j)) =
        (u : ℂ) * (v₁ a * v₂ b * (e i * f j - e j * f i)) := fun a b i j => by
      have h1 : p.rep = ((u : ℂˣ) : ℂ) • segreVec v₁ v₂ e f := by rw [← Units.smul_def, hu]
      simpa only [Pi.smul_apply, smul_eq_mul, segreVec, Equiv.symm_apply_apply] using congrFun h1 (eIdx (a, b, i, j))
    have h0001 : (u : ℂ) * (v₁ 0 * v₂ 0 * (e 0 * f 1 - e 1 * f 0)) = c := (hT 0 0 0 1).symm
    have hv₁0 : v₁ 0 ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul (h0001 ▸ hc)))
    have hv₂0 : v₂ 0 ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul (h0001 ▸ hc)))
    let om01 := e 0 * f 1 - e 1 * f 0
    have hom01 : om01 ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul (h0001 ▸ hc))
    have hz0 : z 0 = v₁ 1 / v₁ 0 := by
      simp only [z, baseNum, baseDen, tVar, MvPolynomial.eval_X, hT]; have hu_ne : (u : ℂ) ≠ 0 := u.ne_zero; simp only [show e 0 * f 1 - e 1 * f 0 = om01 from rfl]; field_simp
    have hz1 : z 1 = v₁ 2 / v₁ 0 := by
      simp only [z, baseNum, baseDen, tVar, MvPolynomial.eval_X, hT]; have hu_ne : (u : ℂ) ≠ 0 := u.ne_zero; simp only [show e 0 * f 1 - e 1 * f 0 = om01 from rfl]; field_simp
    have hz2 : z 2 = v₁ 3 / v₁ 0 := by
      simp only [z, baseNum, baseDen, tVar, MvPolynomial.eval_X, hT]; have hu_ne : (u : ℂ) ≠ 0 := u.ne_zero; simp only [show e 0 * f 1 - e 1 * f 0 = om01 from rfl]; field_simp
    have hz5 : z 5 = v₂ 1 / v₂ 0 - v₁ 1 / v₁ 0 := by
      simp only [z, baseNum, baseDen, map_sub, tVar, MvPolynomial.eval_X, hT]
      have hu_ne : (u : ℂ) ≠ 0 := u.ne_zero; simp only [show e 0 * f 1 - e 1 * f 0 = om01 from rfl]; field_simp
    let w : V5 := om01⁻¹ • (e 0 • f - f 0 • e)
    have hw_mem : w ∈ Submodule.span ℂ ({e, f} : Set V5) :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    have hw_ap : ∀ k, w k = (e 0 * f k - e k * f 0) / om01 := fun k => by
      simp only [w, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]; ring
    have hw0 : w 0 = 0 := by simp [hw_ap]
    have hw1 : w 1 = 1 := by simp [hw_ap, om01, div_self hom01]
    have hz3 : z 3 = w 2 := by
      simp only [z, baseNum, baseDen, tVar, MvPolynomial.eval_X, hT, hw_ap]
      have hu_ne : (u : ℂ) ≠ 0 := u.ne_zero; simp only [show e 0 * f 1 - e 1 * f 0 = om01 from rfl]; field_simp
    have hw3 : w 3 = z 3 ^ 2 * (-(1 / 2 : ℂ)) + z 4 := by
      have hz4 : z 4 = w 3 + (1 / 2 : ℂ) * w 2 ^ 2 := by
        simp only [z, baseNum, baseDen, map_add, map_mul, map_pow, MvPolynomial.eval_C,
          tVar, MvPolynomial.eval_X, hT, hw_ap]
        have hu_ne : (u : ℂ) ≠ 0 := u.ne_zero
        simp only [show e 0 * f 1 - e 1 * f 0 = om01 from rfl]; field_simp
      rw [hz4, hz3]; ring
    have hv₁_eq : (v₁ 0)⁻¹ • v₁ = chartV1 z := by
      have hq := hd.2.2.2.2.2.1; rw [quad_explicit] at hq
      ext k; rcases fin5_eq k with rfl | rfl | rfl | rfl | rfl
      · simp [chartV1, hv₁0]
      · simp [chartV1, hz0, div_eq_inv_mul]
      · simp [chartV1, hz1, div_eq_inv_mul]
      · simp [chartV1, hz2, div_eq_inv_mul]
      · simp only [Pi.smul_apply, smul_eq_mul, chartV1,
          hz0, hz1, hz2]
        have : 2 * (v₁ 0) ^ 2 * ((v₁ 0)⁻¹ * v₁ 4 - -(v₁ 1 / v₁ 0 * (v₁ 3 / v₁ 0) + 1 / 2 * (v₁ 2 / v₁ 0) ^ 2)) = 0 := by
          field_simp; linear_combination hq
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hv₁0)))
    have hli_v1w : LinearIndependent ℂ ![(v₁ 0)⁻¹ • v₁, w] := by
      rw [Fintype.linearIndependent_iff]; intro α hα r; rw [Fin.sum_univ_two] at hα
      have h0 := congrFun hα 0; simp [hv₁_eq, chartV1, hw0] at h0
      have h1 := congrFun hα 1; simp [hv₁_eq, chartV1, hw1, h0] at h1
      rcases fin2_eq r with rfl | rfl <;> assumption
    have hsp : Submodule.span ℂ ({(v₁ 0)⁻¹ • v₁, w} : Set V5) =
        Submodule.span ℂ ({e, f} : Set V5) :=
      span_pair_of_li hli_v1w (Submodule.smul_mem _ _ hd.2.2.2.1) hw_mem
    have hv₂_eq : (v₂ 0)⁻¹ • v₂ = (v₁ 0)⁻¹ • v₁ + z 5 • w := by
      have hmem : (v₂ 0)⁻¹ • v₂ ∈ Submodule.span ℂ ({(v₁ 0)⁻¹ • v₁, w} : Set V5) :=
        hsp.symm ▸ Submodule.smul_mem _ _ hd.2.2.2.2.1
      rcases mem_span_pair.mp hmem with ⟨α, β, heq⟩
      have h0 := congrFun heq 0; simp [hv₂0, hv₁_eq, chartV1, hw0] at h0
      have h1 := congrFun heq 1
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← h0, one_mul, hv₁_eq, chartV1,
        Matrix.cons_val_one, hw1, mul_one] at h1
      have hβ : β = z 5 := by simp only [Matrix.cons_val_zero] at h1; rw [hz0] at h1; rw [hz5, div_eq_inv_mul (v₂ 1) (v₂ 0)]; linear_combination h1.symm
      rw [heq, ← h0, hβ, one_smul]
    have hqw : bilin w w = 2 * z 4 := by
      rw [quad_explicit, hw0, hw1, ← hz3, hw3]; ring
    have hbw : bilin (chartV1 z) w = -(z 5 * z 4) := by
      by_cases ht : z 5 = 0
      · have hsec := hd.2.2.2.2.2.2.2 w hw_mem w hw_mem
        have hv2s : v₂ = (v₂ 0 * (v₁ 0)⁻¹) • v₁ := by
          have := congrArg (v₂ 0 • ·) hv₂_eq
          simpa [ht, smul_smul, hv₂0] using this
        rw [hv2s, bilin_smul_right, hd.2.2.2.2.2.1, mul_zero, zero_mul] at hsec
        rw [bilin_smul_left] at hsec
        have h0 : 2 * (v₂ 0 * (v₁ 0)⁻¹) * (bilin v₁ w) ^ 2 = 0 := by linear_combination -hsec
        have hbw0 : bilin v₁ w = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left
          (mul_ne_zero two_ne_zero (mul_ne_zero hv₂0 (inv_ne_zero hv₁0))))
        rw [← hv₁_eq, bilin_smul_left, hbw0, ht]; simp
      · have hq2 : bilin ((v₂ 0)⁻¹ • v₂) ((v₂ 0)⁻¹ • v₂) = 0 := by
          simp [bilin_smul_left, bilin_smul_right, hd.2.2.2.2.2.2.1]
        rw [hv₂_eq, hv₁_eq] at hq2
        simp only [bilin_add_left, bilin_add_right, bilin_smul_left, bilin_smul_right,
          bilin_comm w (chartV1 z), (chartDatum z).2.2.2.2.2.1, hqw] at hq2
        have : z 5 * (2 * (bilin (chartV1 z) w + z 5 * z 4)) = 0 := by linear_combination hq2
        have h2 := (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht)).resolve_left two_ne_zero
        linear_combination h2
    have hw_eq : w = chartW z := by
      ext k; rcases fin5_eq k with rfl | rfl | rfl | rfl | rfl
      · exact hw0
      · exact hw1
      · exact hz3.symm
      · exact hw3
      · rw [bilin_explicit] at hbw
        simp only [chartV1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hw0, hw1, ← hz3, hw3, chartW] at hbw ⊢
        change w 4 = -(z 2 + z 3 * z 1 + (z 3 ^ 2 * -(1 / 2) + z 4) * z 0) - z 5 * z 4
        linear_combination hbw
    rw [hpeq, basePhi]; unfold chartVec
    exact (mk_segre_eq_of_scale hd (chartDatum z) (Units.mk0 _ (inv_ne_zero hv₁0))
      (Units.mk0 _ (inv_ne_zero hv₂0)) hv₁_eq.symm
      (by simp only [Units.val_mk0]; rw [hv₂_eq, hv₁_eq, hw_eq]; rfl) (by rw [← hv₁_eq, ← hw_eq, hsp]))

private lemma smooth_nc_charts (p : P625) (hp : p ∈ Xset) :
    ∃ (V : Set (Fin 6 → ℂ)) (U : Set P625) (φ : (Fin 6 → ℂ) → P625)
      (idx : {i : Fin 2 | p ∈ Dset i} → Fin 6),
      IsAffineOpen V ∧ p ∈ U ∧ U ⊆ Xset ∧ IsProjClosed (Xset \ U) ∧
      IsRegularChart V U φ ∧ Function.Injective idx ∧
      (∀ (i : Fin 2) (hi : p ∈ Dset i), ∀ z ∈ V, φ z ∈ Dset i ↔ z (idx ⟨i, hi⟩) = 0) ∧
      (∀ i : Fin 2, p ∉ Dset i → ∀ z ∈ V, φ z ∉ Dset i) := by
  classical
  let z₀ : Fin 6 → ℂ := ![0, 0, 0, 0, if p ∈ Dset 0 then 0 else 1, if p ∈ Dset 1 then 0 else 1]
  have hz₀_D : ∀ i : Fin 2, basePhi z₀ ∈ Dset i ↔ p ∈ Dset i := fun i => by
    rcases fin2_eq i with rfl | rfl
    · rw [basePhi_D0]; simp [z₀]
    · rw [basePhi_D1]; simp [z₀]
  obtain ⟨g, hg, hgp⟩ : ∃ g ∈ SO5, projRightAct repSO5 (basePhi z₀) g = p := by
    have hX0 : basePhi z₀ ∈ Xset := mk_segre_mem_X (chartDatum z₀)
    by_cases h0 : p ∈ Dset 0 <;> by_cases h1 : p ∈ Dset 1
    ·obtain ⟨g₁, hg₁, he₁⟩ := (orbit_D01_eq (basePhi z₀)).mp
        ⟨hX0, (hz₀_D 0).mpr h0, (hz₀_D 1).mpr h1⟩
     obtain ⟨g₂, hg₂, he₂⟩ := (orbit_D01_eq p).mp ⟨hp, h0, h1⟩
     exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
       by rw [← he₁, projRightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul, he₂]⟩
    ·obtain ⟨g₁, hg₁, he₁⟩ := (orbit_D0_eq (basePhi z₀)).mp
        ⟨hX0, (hz₀_D 0).mpr h0, mt (hz₀_D 1).mp h1⟩
     obtain ⟨g₂, hg₂, he₂⟩ := (orbit_D0_eq p).mp ⟨hp, h0, h1⟩
     exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
       by rw [← he₁, projRightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul, he₂]⟩
    ·obtain ⟨g₁, hg₁, he₁⟩ := (orbit_D1_eq (basePhi z₀)).mp
        ⟨hX0, mt (hz₀_D 0).mp h0, (hz₀_D 1).mpr h1⟩
     obtain ⟨g₂, hg₂, he₂⟩ := (orbit_D1_eq p).mp ⟨hp, h0, h1⟩
     exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
       by rw [← he₁, projRightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul, he₂]⟩
    ·obtain ⟨g₁, hg₁, he₁⟩ := (orbit_open_eq (basePhi z₀)).mp
        ⟨hX0, mt (hz₀_D 0).mp h0, mt (hz₀_D 1).mp h1⟩
     obtain ⟨g₂, hg₂, he₂⟩ := (orbit_open_eq p).mp ⟨hp, h0, h1⟩
     exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
       by rw [← he₁, projRightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul, he₂]⟩
  let V : Set (Fin 6 → ℂ) :=
    {z | (p ∉ Dset 0 → z 4 ≠ 0) ∧ (p ∉ Dset 1 → z 5 ≠ 0)}
  let φ : (Fin 6 → ℂ) → P625 := fun z => projRightAct repSO5 (basePhi z) g
  let linPull (f : MvPolynomial (Fin 625) ℂ) : MvPolynomial (Fin 625) ℂ :=
    MvPolynomial.bind₁ (fun m => ∑ m' : Fin 625,
      MvPolynomial.C ((repSO5 g).1 m m') * MvPolynomial.X m') f
  have hlin_homog : ∀ {k} {f : MvPolynomial (Fin 625) ℂ},
      f.IsHomogeneous k → (linPull f).IsHomogeneous k := by
    classical
    intro k f hf
    have hvar : ∀ m : Fin 625,
        (linPull (MvPolynomial.X m)).IsHomogeneous 1 := fun m => by
      simpa only [linPull, MvPolynomial.bind₁_X_right] using
        homog_sum Finset.univ _ fun m' _ =>
          (zero_add 1) ▸ (MvPolynomial.isHomogeneous_C (Fin 625) ((repSO5 g).1 m m')).mul
            (MvPolynomial.isHomogeneous_X ℂ m')
    have hpow : ∀ (m : Fin 625) (e : ℕ), (linPull (MvPolynomial.X m) ^ e).IsHomogeneous e := by
      intro m e; induction e with
      | zero => simpa only [pow_zero] using MvPolynomial.isHomogeneous_one (Fin 625) ℂ
      | succ e ih => simpa only [pow_succ] using ih.mul (hvar m)
    have hprod : ∀ (s : Finset (Fin 625)) (d : Fin 625 →₀ ℕ),
        (∏ m ∈ s, linPull (MvPolynomial.X m) ^ d m).IsHomogeneous (∑ m ∈ s, d m) := by
      intro s d; induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 625) ℂ
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (hpow a (d a)).mul ih
    have hfx : f = ∑ d ∈ f.support,
        MvPolynomial.C (MvPolynomial.coeff d f) * ∏ m : Fin 625, MvPolynomial.X m ^ d m := by
      conv_lhs => rw [f.as_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset d (Finset.subset_univ _) _
        (fun _ _ => pow_zero _)]
    have hlp : linPull f = ∑ d ∈ f.support,
        MvPolynomial.C (MvPolynomial.coeff d f) * ∏ m : Fin 625, linPull (MvPolynomial.X m) ^ d m := by
      conv_lhs => rw [hfx]
      simp only [linPull, map_sum, map_mul, map_prod, map_pow, MvPolynomial.bind₁_C_right]
    rw [hlp]; refine homog_sum f.support _ fun d hd => ?_
    have hdk : (∑ m : Fin 625, d m) = k := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hf (MvPolynomial.mem_support_iff.mp hd)
    exact (zero_add k) ▸ (MvPolynomial.isHomogeneous_C (Fin 625) _).mul (hdk ▸ hprod Finset.univ d)
  have hlin_eval : ∀ (v : Fin 625 → ℂ) (f : MvPolynomial (Fin 625) ℂ),
      MvPolynomial.eval v (linPull f) = MvPolynomial.eval ((repSO5 g).1 *ᵥ v) f := fun v f => by
    simp only [linPull, mv_eval_bind₁]
    refine congrArg (fun u => MvPolynomial.eval u f) (funext fun m => ?_); simp [Matrix.mulVec, dotProduct]
  let U : Set P625 := {q ∈ Xset | MvPolynomial.eval q.rep (linPull (tVar 0 0 0 1)) ≠ 0 ∧
    (p ∉ Dset 0 → q ∉ Dset 0) ∧ (p ∉ Dset 1 → q ∉ Dset 1)}
  let idx : {i : Fin 2 | p ∈ Dset i} → Fin 6 := fun i => if i.1 = 0 then 4 else 5
  have hV_open : IsAffineOpen V := by
    let f₀ : MvPolynomial (Fin 6) ℂ := if p ∈ Dset 0 then 1 else MvPolynomial.X 4
    let f₁ : MvPolynomial (Fin 6) ℂ := if p ∈ Dset 1 then 1 else MvPolynomial.X 5
    refine ⟨{f₀ * f₁}, ?_⟩
    ext z; simp only [V, f₀, f₁, mem_compl_iff, mem_ofPred, mem_singleton_iff, forall_eq, map_mul]
    by_cases h0 : p ∈ Dset 0 <;> by_cases h1 : p ∈ Dset 1 <;> simp [h0, h1, Classical.or_iff_not_imp_left]
  have hφ_D : ∀ (i : Fin 2) (z : Fin 6 → ℂ), φ z ∈ Dset i ↔ basePhi z ∈ Dset i := fun i z =>
    ⟨fun h => by simpa [φ, projRightAct_mul, projRightAct_one] using
      Dset_invariant i (SO5.inv_mem hg) h,
     fun h => Dset_invariant i hg h⟩
  have hact_baseU0 : ∀ q : P625,
      (q ∈ Xset ∧ MvPolynomial.eval q.rep (linPull (tVar 0 0 0 1)) ≠ 0) ↔
      projRightAct repSO5 q g⁻¹ ∈ baseU0 := fun q => by
    have hrg : repSO5 g⁻¹⁻¹ = repSO5 g := by simp
    have hmk : projRightAct repSO5 q g⁻¹ =
        Projectivization.mk ℂ ((repSO5 g).1 *ᵥ q.rep)
          (gl_mulVec_ne_zero (repSO5 g) q.rep_nonzero) := by
      exact projRightAct_inv_rep g q _
    refine ⟨fun ⟨hqX, hqnz⟩ => ⟨Xset_invariant (SO5.inv_mem hg) hqX, fun h0 => hqnz ?_⟩,
      fun ⟨hqX, hqnz⟩ => ⟨by simpa [projRightAct_mul, projRightAct_one] using Xset_invariant hg hqX,
        fun h0 => hqnz ?_⟩⟩
    · rw [hlin_eval]
      exact (homog_eval_mk_eq_zero (tVar_homog 0 0 0 1) ((repSO5 g).1 *ᵥ q.rep) (gl_mulVec_ne_zero (repSO5 g) q.rep_nonzero)).mp
        (by simpa [tVar, ← hmk] using h0)
    · have := (homog_eval_mk_eq_zero (tVar_homog 0 0 0 1) ((repSO5 g).1 *ᵥ q.rep) (gl_mulVec_ne_zero (repSO5 g) q.rep_nonzero)).mpr
        (by rwa [← hlin_eval])
      simpa [tVar, ← hmk] using this
  have hbij : Set.BijOn φ V U := by
    refine ⟨fun z hz => ?_, fun z₁ _ z₂ _ heq => ?_, fun q ⟨hqX, hqnz, hq0, hq1⟩ => ?_⟩
    · have hinv : projRightAct repSO5 (φ z) g⁻¹ = basePhi z := by
        simp [φ, projRightAct_mul, projRightAct_one]
      obtain ⟨hX, hnz⟩ := (hact_baseU0 (φ z)).mpr (hinv ▸ basePhi_bijOn.1 (mem_univ z))
      exact ⟨hX, hnz, fun h0 => by rw [hφ_D 0, basePhi_D0]; exact hz.1 h0,
        fun h1 => by rw [hφ_D 1, basePhi_D1]; exact hz.2 h1⟩
    · have : basePhi z₁ = basePhi z₂ := by
        have := congrArg (fun r => projRightAct repSO5 r g⁻¹) heq
        simpa [φ, projRightAct_mul, projRightAct_one] using this
      exact basePhi_bijOn.2.1 trivial trivial this
    · have hb : projRightAct repSO5 q g⁻¹ ∈ baseU0 := (hact_baseU0 q).mp ⟨hqX, hqnz⟩
      obtain ⟨z, -, hzq⟩ := basePhi_bijOn.2.2 hb
      have hφz : φ z = q := by
        simp [φ, hzq, projRightAct_mul, projRightAct_one]
      refine ⟨z, ⟨fun h0 => ?_, fun h1 => ?_⟩, hφz⟩
      · intro hz4; exact hq0 h0 ((hφz ▸ (hφ_D 0 z).mpr) ((basePhi_D0 z).mpr hz4))
      · intro hz5; exact hq1 h1 ((hφz ▸ (hφ_D 1 z).mpr) ((basePhi_D1 z).mpr hz5))
  have hz₀_V : z₀ ∈ V := ⟨fun h0 => by simp [z₀, h0], fun h1 => by simp [z₀, h1]⟩
  have hp_U : p ∈ U := hgp ▸ hbij.1 hz₀_V
  have hXU_closed : IsProjClosed (Xset \ U) := by
    let Zlin : Set P625 :=
      {q ∈ Xset | MvPolynomial.eval q.rep (linPull (tVar 0 0 0 1)) = 0}
    have hZl : IsProjClosed Zlin := isProjClosed_inter isProjClosed_Xset
      ⟨{linPull (tVar 0 0 0 1)}, fun _ hf => by
        rw [mem_singleton_iff.mp hf]; exact ⟨1, hlin_homog (tVar_homog 0 0 0 1)⟩,
       by ext q; simp only [mem_singleton_iff, forall_eq]; rfl⟩
    have hsplit : Xset \ U = Zlin ∪ (if p ∈ Dset 0 then ∅ else Dset 0) ∪
        (if p ∈ Dset 1 then ∅ else Dset 1) := by
      ext q; simp only [U, Zlin, mem_sdiff, mem_union, mem_ofPred]
      by_cases h0 : p ∈ Dset 0 <;> by_cases h1 : p ∈ Dset 1 <;> simp only [h0, h1, ↓reduceIte,
        mem_empty_iff_false, or_false, not_true_eq_false, IsEmpty.forall_iff,
        not_false_eq_true, forall_const, true_and, and_true]
      · exact ⟨fun ⟨hx, hn⟩ => ⟨hx, not_not.mp fun h => hn ⟨hx, h⟩⟩,
               fun ⟨hx, hz⟩ => ⟨hx, fun ⟨_, h⟩ => h hz⟩⟩
      · exact ⟨fun ⟨hx, hn⟩ => by
            by_cases hz : MvPolynomial.eval q.rep (linPull (tVar 0 0 0 1)) = 0
            · exact Or.inl ⟨hx, hz⟩
            · exact Or.inr (not_not.mp fun hd1 => hn ⟨hx, hz, hd1⟩),
          fun h => h.elim (fun ⟨hx, hz⟩ => ⟨hx, fun ⟨_, h, _⟩ => h hz⟩)
            (fun hd1 => ⟨Dset_sub_Xset 1 hd1, fun ⟨_, _, h⟩ => h hd1⟩)⟩
      · exact ⟨fun ⟨hx, hn⟩ => by
            by_cases hz : MvPolynomial.eval q.rep (linPull (tVar 0 0 0 1)) = 0
            · exact Or.inl ⟨hx, hz⟩
            · exact Or.inr (not_not.mp fun hd0 => hn ⟨hx, hz, hd0⟩),
          fun h => by
            rcases h with ⟨hx, hz⟩ | hd0
            · exact ⟨hx, fun ⟨_, h, _⟩ => h hz⟩
            · exact ⟨Dset_sub_Xset 0 hd0, fun ⟨_, _, h⟩ => h hd0⟩⟩
      · refine ⟨fun ⟨hx, hn⟩ => ?_, fun h => ?_⟩
        · by_cases hz : MvPolynomial.eval q.rep (linPull (tVar 0 0 0 1)) = 0
          · exact Or.inl (Or.inl ⟨hx, hz⟩)
          · by_cases hd0 : q ∈ Dset 0
            · exact Or.inl (Or.inr hd0)
            · exact Or.inr (not_not.mp fun hd1 => hn ⟨hx, hz, hd0, hd1⟩)
        · rcases h with (⟨hx, hz⟩ | hd0) | hd1
          · exact ⟨hx, fun ⟨_, h, _, _⟩ => h hz⟩
          · exact ⟨Dset_sub_Xset 0 hd0, fun ⟨_, _, h, _⟩ => h hd0⟩
          · exact ⟨Dset_sub_Xset 1 hd1, fun ⟨_, _, _, h⟩ => h hd1⟩
    have hempty : IsProjClosed (∅ : Set P625) :=
      ⟨{1}, fun _ hf => ⟨0, (mem_singleton_iff.mp hf) ▸ MvPolynomial.isHomogeneous_one (Fin 625) ℂ⟩,
       by ext q; simp only [mem_empty_iff_false, mem_ofPred, mem_singleton_iff, forall_eq, map_one, one_ne_zero]⟩
    rw [hsplit]
    exact isProjClosed_union
      (isProjClosed_union hZl (by split_ifs; exact hempty; exact isProjClosed_Dset 0))
      (by split_ifs; exact hempty; exact isProjClosed_Dset 1)
  have hreg : IsRegularChart V U φ := by
    refine ⟨hbij, ?_, fun q hq => ?_⟩
    · obtain ⟨P, hP⟩ : ∃ P : Fin 625 → MvPolynomial (Fin 6) ℂ,
          P = fun m => ∑ m' : Fin 625, MvPolynomial.C ((repSO5 g⁻¹).1 m m') * basePoly m' := ⟨_, rfl⟩
      refine ⟨P, fun z _ => ?_⟩
      have hev : (fun m => MvPolynomial.eval z (P m)) = (repSO5 g⁻¹).1 *ᵥ chartVec z := by
        ext m; simp [hP, eval_basePoly, Matrix.mulVec, dotProduct]
      have hcv_nz : chartVec z ≠ 0 := fun h => one_ne_zero (chartVec_base z ▸ congrFun h (eIdx (0, 0, 0, 1)))
      have hnz : (repSO5 g⁻¹).1 *ᵥ chartVec z ≠ 0 := gl_mulVec_ne_zero (repSO5 g⁻¹) hcv_nz
      have hfnz : (fun m => MvPolynomial.eval z (P m)) ≠ 0 := by rw [hev]; exact hnz
      exact ⟨hfnz, (projRightAct_mk g (chartVec z) _ hnz).trans (mk625_eq _ _ hev.symm)⟩
    · refine ⟨baseDeg, fun j => linPull (baseNum j), fun j => linPull (baseDen j),
        fun j => ⟨hlin_homog (baseNumDen_homog j).1, hlin_homog (baseNumDen_homog j).2⟩,
        fun j => ?_, fun z _ _ j => ?_⟩
      · by_cases hj : j = 4
        · subst hj; rw [hlin_eval, show baseDen 4 = tVar 0 0 0 1 * tVar 0 0 0 1 from rfl, map_mul, ← hlin_eval]
          exact mul_ne_zero hq.2.1 hq.2.1
        · have hbd : baseDen j = tVar 0 0 0 1 := by
            rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · exact (hj rfl).elim
            · rfl
          dsimp only; rw [hbd]; exact hq.2.1
      · rw [hlin_eval, hlin_eval]
        have hmk : Projectivization.mk ℂ ((repSO5 g).1 *ᵥ (φ z).rep)
            (gl_mulVec_ne_zero (repSO5 g) (φ z).rep_nonzero) = basePhi z := by
          have : projRightAct repSO5 (φ z) g⁻¹ = basePhi z := by
            simp [φ, projRightAct_mul, projRightAct_one]
          rw [← this]; exact (projRightAct_inv_rep g (φ z) _).symm
        obtain ⟨c, hc0, hsmul⟩ := mk625_inv_smul _ _ hmk
        obtain ⟨hn, hd⟩ := baseNumDen_homog j
        rw [hsmul, homog_eval_smul hn, homog_eval_smul hd,
          mul_div_mul_left _ _ (pow_ne_zero _ hc0), baseInv_chartVec]
  refine ⟨V, U, φ, idx, hV_open, hp_U, fun _ h => h.1, hXU_closed, hreg, ?_, ?_, ?_⟩
  · rintro ⟨i₁, _⟩ ⟨i₂, _⟩ h
    apply Subtype.ext; rcases fin2_eq i₁ with rfl | rfl <;> rcases fin2_eq i₂ with rfl | rfl <;> simp [idx] at h ⊢
  · intro i hi z _; rw [hφ_D i]; rcases fin2_eq i with rfl | rfl
    · simp [idx, basePhi_D0]
    · simp [idx, basePhi_D1]
  · intro i hi z hz; rw [hφ_D i]; rcases fin2_eq i with rfl | rfl
    · rw [basePhi_D0]; exact hz.1 hi
    · rw [basePhi_D1]; exact hz.2 hi

private lemma strata_wonderful (J : Set (Fin 2)) :
    let O := {p ∈ Xset | ∀ i : Fin 2, p ∈ Dset i ↔ i ∈ J}
    O.Nonempty ∧
    (∀ p ∈ O, ∀ p' ∈ O, ∃ g ∈ SO5, projRightAct repSO5 p g = p') ∧
    projClosure O = {p ∈ Xset | ∀ i ∈ J, p ∈ Dset i} := by
  classical
  intro O
  let zJ : Fin 6 → ℂ := ![0, 0, 0, 0, if (0 : Fin 2) ∈ J then 0 else 1,
    if (1 : Fin 2) ∈ J then 0 else 1]
  have hzJ : basePhi zJ ∈ O := ⟨mk_segre_mem_X (chartDatum zJ), fun i => by
    rcases fin2_eq i with rfl | rfl
    · simp [zJ, basePhi_D0]
    · simp [zJ, basePhi_D1]⟩
  have htrans : ∀ p ∈ O, ∀ p' ∈ O, ∃ g ∈ SO5, projRightAct repSO5 p g = p' := by
    intro p hp p' hp'
    by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
    · obtain ⟨g₁, hg₁, rfl⟩ := (orbit_D01_eq p).mp ⟨hp.1, (hp.2 0).mpr h0, (hp.2 1).mpr h1⟩
      obtain ⟨g₂, hg₂, rfl⟩ := (orbit_D01_eq p').mp ⟨hp'.1, (hp'.2 0).mpr h0, (hp'.2 1).mpr h1⟩
      exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
        by simp [projRightAct_mul, ← mul_assoc]⟩
    · obtain ⟨g₁, hg₁, rfl⟩ := (orbit_D0_eq p).mp ⟨hp.1, (hp.2 0).mpr h0, mt (hp.2 1).mp h1⟩
      obtain ⟨g₂, hg₂, rfl⟩ := (orbit_D0_eq p').mp ⟨hp'.1, (hp'.2 0).mpr h0, mt (hp'.2 1).mp h1⟩
      exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
        by simp [projRightAct_mul, ← mul_assoc]⟩
    · obtain ⟨g₁, hg₁, rfl⟩ := (orbit_D1_eq p).mp ⟨hp.1, mt (hp.2 0).mp h0, (hp.2 1).mpr h1⟩
      obtain ⟨g₂, hg₂, rfl⟩ := (orbit_D1_eq p').mp ⟨hp'.1, mt (hp'.2 0).mp h0, (hp'.2 1).mpr h1⟩
      exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
        by simp [projRightAct_mul, ← mul_assoc]⟩
    · obtain ⟨g₁, hg₁, rfl⟩ := (orbit_open_eq p).mp ⟨hp.1, mt (hp.2 0).mp h0, mt (hp.2 1).mp h1⟩
      obtain ⟨g₂, hg₂, rfl⟩ := (orbit_open_eq p').mp ⟨hp'.1, mt (hp'.2 0).mp h0, mt (hp'.2 1).mp h1⟩
      exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
        by simp [projRightAct_mul, ← mul_assoc]⟩
  refine ⟨⟨basePhi zJ, hzJ⟩, htrans, le_antisymm ?_ ?_⟩
  · have hcl : IsProjClosed {p ∈ Xset | ∀ i ∈ J, p ∈ Dset i} := by
      have heq : {p ∈ Xset | ∀ i ∈ J, p ∈ Dset i} =
          Xset ∩ (if (0 : Fin 2) ∈ J then Dset 0 else Xset) ∩
            (if (1 : Fin 2) ∈ J then Dset 1 else Xset) := by
        ext p; simp only [mem_ofPred, mem_inter_iff, Fin.forall_fin_two]
        refine ⟨fun ⟨hx, hd⟩ => ⟨⟨hx, ?_⟩, ?_⟩, fun ⟨⟨hx, h0⟩, h1⟩ => ⟨hx, ?_, ?_⟩⟩
        · split_ifs with c; exact hd.1 c; exact hx
        · split_ifs with c; exact hd.2 c; exact hx
        · intro c; rwa [if_pos c] at h0
        · intro c; rwa [if_pos c] at h1
      rw [heq]
      exact isProjClosed_inter
        (isProjClosed_inter isProjClosed_Xset
          (by split_ifs; exact isProjClosed_Dset 0; exact isProjClosed_Xset))
        (by split_ifs; exact isProjClosed_Dset 1; exact isProjClosed_Xset)
    exact sInter_subset_of_mem ⟨hcl, fun p hp => ⟨hp.1, fun i hi => (hp.2 i).mpr hi⟩⟩
  · intro p ⟨hpX, hpJ⟩ Z ⟨⟨F, hFhom, hFZ⟩, hOZ⟩
    subst hFZ; simp only [mem_ofPred]; intro f hf
    obtain ⟨k, hk⟩ := hFhom f hf
    let zP : Fin 6 → ℂ := ![0, 0, 0, 0, if p ∈ Dset 0 then 0 else 1, if p ∈ Dset 1 then 0 else 1]
    have hsame : ∀ i : Fin 2, basePhi zP ∈ Dset i ↔ p ∈ Dset i := fun i => by
      rcases fin2_eq i with rfl | rfl <;> simp [zP, basePhi_D0, basePhi_D1]
    obtain ⟨g, hg, hgp⟩ : ∃ g ∈ SO5, projRightAct repSO5 (basePhi zP) g = p := by
      let Jp : Set (Fin 2) := {i | p ∈ Dset i}
      have h1 : basePhi zP ∈ Xset := mk_segre_mem_X (chartDatum zP)
      by_cases h0 : p ∈ Dset 0 <;> by_cases h1' : p ∈ Dset 1
      · obtain ⟨g₁, hg₁, e₁⟩ := (orbit_D01_eq (basePhi zP)).mp ⟨h1, (hsame 0).mpr h0, (hsame 1).mpr h1'⟩
        obtain ⟨g₂, hg₂, e₂⟩ := (orbit_D01_eq p).mp ⟨hpX, h0, h1'⟩
        exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
          by rw [← e₁, projRightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul, e₂]⟩
      · obtain ⟨g₁, hg₁, e₁⟩ := (orbit_D0_eq (basePhi zP)).mp ⟨h1, (hsame 0).mpr h0, mt (hsame 1).mp h1'⟩
        obtain ⟨g₂, hg₂, e₂⟩ := (orbit_D0_eq p).mp ⟨hpX, h0, h1'⟩
        exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
          by rw [← e₁, projRightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul, e₂]⟩
      · obtain ⟨g₁, hg₁, e₁⟩ := (orbit_D1_eq (basePhi zP)).mp ⟨h1, mt (hsame 0).mp h0, (hsame 1).mpr h1'⟩
        obtain ⟨g₂, hg₂, e₂⟩ := (orbit_D1_eq p).mp ⟨hpX, h0, h1'⟩
        exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
          by rw [← e₁, projRightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul, e₂]⟩
      · obtain ⟨g₁, hg₁, e₁⟩ := (orbit_open_eq (basePhi zP)).mp ⟨h1, mt (hsame 0).mp h0, mt (hsame 1).mp h1'⟩
        obtain ⟨g₂, hg₂, e₂⟩ := (orbit_open_eq p).mp ⟨hpX, h0, h1'⟩
        exact ⟨g₁⁻¹ * g₂, SO5.mul_mem (SO5.inv_mem hg₁) hg₂,
          by rw [← e₁, projRightAct_mul, ← mul_assoc, mul_inv_cancel, one_mul, e₂]⟩
    let cPoly : Fin 6 → Polynomial ℂ :=
      ![0, 0, 0, 0,
        if (0 : Fin 2) ∈ J then 0 else if p ∈ Dset 0 then Polynomial.X else 1,
        if (1 : Fin 2) ∈ J then 0 else if p ∈ Dset 1 then Polynomial.X else 1]
    let zCurve (τ : ℂ) : Fin 6 → ℂ := fun j => (cPoly j).eval τ
    have hzC0 : zCurve 0 = zP := by
      ext j; rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [zCurve, cPoly, zP]
      · simp [zCurve, cPoly, zP]
      · simp [zCurve, cPoly, zP]
      · simp [zCurve, cPoly, zP]
      · by_cases h : (0 : Fin 2) ∈ J
        · simp [zCurve, cPoly, zP, h, hpJ 0 h]
        · by_cases hp0 : p ∈ Dset 0 <;> simp [zCurve, cPoly, zP, h, hp0]
      · by_cases h : (1 : Fin 2) ∈ J
        · simp [zCurve, cPoly, zP, h, hpJ 1 h]
        · by_cases hp1 : p ∈ Dset 1 <;> simp [zCurve, cPoly, zP, h, hp1]
    have hzC_mem : ∀ τ : ℂ, τ ≠ 0 → projRightAct repSO5 (basePhi (zCurve τ)) g ∈ O := fun τ hτ => by
      refine ⟨Xset_invariant hg (mk_segre_mem_X (chartDatum _)), fun i => ?_⟩
      have hD : projRightAct repSO5 (basePhi (zCurve τ)) g ∈ Dset i ↔ basePhi (zCurve τ) ∈ Dset i :=
        ⟨fun h => by simpa [projRightAct_mul, projRightAct_one] using
          Dset_invariant i (SO5.inv_mem hg) h, Dset_invariant i hg⟩
      rw [hD]; rcases fin2_eq i with rfl | rfl
      · rw [basePhi_D0]; simp only [zCurve, cPoly, Matrix.cons_val]
        by_cases h : (0 : Fin 2) ∈ J
        · simp [h]
        · by_cases hp0 : p ∈ Dset 0 <;> simp [h, hp0, hτ]
      · rw [basePhi_D1]; simp only [zCurve, cPoly, Matrix.cons_val]
        by_cases h : (1 : Fin 2) ∈ J
        · simp [h]
        · by_cases hp1 : p ∈ Dset 1 <;> simp [h, hp1, hτ]
    let vecPoly (m : Fin 625) : Polynomial ℂ :=
      ∑ m' : Fin 625, Polynomial.C ((repSO5 g⁻¹).1 m m') * MvPolynomial.aeval cPoly (basePoly m')
    let q : Polynomial ℂ := MvPolynomial.aeval vecPoly f
    have hq_ev : ∀ τ : ℂ, q.eval τ =
        MvPolynomial.eval ((repSO5 g⁻¹).1 *ᵥ chartVec (zCurve τ)) f := fun τ => by
      have hbp : ∀ m', (MvPolynomial.aeval cPoly (basePoly m')).eval τ = chartVec (zCurve τ) m' := by
        intro m'; rw [← eval_basePoly]
        induction (basePoly m') using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => simp [ha, hb]
        | mul_X a j ha => simp [ha, zCurve]
      have hvp : ∀ m, (vecPoly m).eval τ = ((repSO5 g⁻¹).1 *ᵥ chartVec (zCurve τ)) m := fun m => by
        simp only [vecPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hbp, Matrix.mulVec, dotProduct]
      have hgen : ∀ r : MvPolynomial (Fin 625) ℂ, (MvPolynomial.aeval vecPoly r).eval τ =
          MvPolynomial.eval ((repSO5 g⁻¹).1 *ᵥ chartVec (zCurve τ)) r := fun r => by
        induction r using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => simp [ha, hb]
        | mul_X a m ha => simp [ha, hvp]
      exact hgen f
    have hq_unit : ∀ u : ℂˣ, q.eval (u : ℂ) = 0 := fun u => by
      rw [hq_ev]
      have hmem := hOZ (hzC_mem (u : ℂ) u.ne_zero) f hf
      have hmk : projRightAct repSO5 (basePhi (zCurve (u : ℂ))) g =
          Projectivization.mk ℂ ((repSO5 g⁻¹).1 *ᵥ chartVec (zCurve (u : ℂ)))
            (gl_mulVec_ne_zero (repSO5 g⁻¹) (fun h =>
              one_ne_zero (chartVec_base (zCurve (u : ℂ)) ▸ congrFun h (eIdx (0, 0, 0, 1))))) := by
        exact projRightAct_mk g (chartVec _) _ _
      rw [hmk, homog_eval_mk_eq_zero hk] at hmem; exact hmem
    have hq0 := poly_eq_zero_of_forall_unit hq_unit
    have h0 : MvPolynomial.eval ((repSO5 g⁻¹).1 *ᵥ chartVec zP) f = 0 := by
      rw [← hzC0, ← hq_ev, hq0, Polynomial.eval_zero]
    rw [← hgp]
    have hmk : projRightAct repSO5 (basePhi zP) g =
        Projectivization.mk ℂ ((repSO5 g⁻¹).1 *ᵥ chartVec zP)
          (gl_mulVec_ne_zero (repSO5 g⁻¹) (fun h =>
            one_ne_zero (chartVec_base zP ▸ congrFun h (eIdx (0, 0, 0, 1))))) := by
      exact projRightAct_mk g (chartVec _) _ _
    rw [hmk, homog_eval_mk_eq_zero hk]; exact h0

private lemma isProjIrred_closure_orbit (x : P625) :
    IsProjIrreducible (projClosure {q | ∃ g ∈ SO5, q = projRightAct repSO5 x g}) := by
  let Orb : Set P625 := {q | ∃ g ∈ SO5, q = projRightAct repSO5 x g}
  have hxO : x ∈ Orb := ⟨1, SO5.one_mem, (projRightAct_one x).symm⟩
  have hOsub : Orb ⊆ projClosure Orb := fun q hq _ ⟨_, h⟩ => h hq
  refine ⟨⟨x, hOsub hxO⟩, fun Z₁ Z₂ hZ₁ hZ₂ hsub => ?_⟩
  have hpre : ∀ Z, IsProjClosed Z → IsZariskiClosedGL ((projRightAct repSO5 x) ⁻¹' Z) := by
    rintro Z ⟨F, hFhom, rfl⟩
    let vP (m : Fin 625) : MvPolynomial (GLVars 5) ℂ :=
      let (a, b, i, j) := eIdx.symm m
      ∑ m' : Fin 625,
        let (a', b', i', j') := eIdx.symm m'
        MvPolynomial.C (x.rep m') *
          (MvPolynomial.X (Sum.inr (a, a')) * MvPolynomial.X (Sum.inr (b, b')) *
           MvPolynomial.X (Sum.inr (i, i')) * MvPolynomial.X (Sum.inr (j, j')))
    refine ⟨(MvPolynomial.bind₁ vP) '' F, ?_⟩
    ext g
    have hvP : (fun m => MvPolynomial.eval (glCoords g) (vP m)) = (repSO5 g⁻¹).1 *ᵥ x.rep := by
      ext m; simp only [vP, repSO5, tensor4Mat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rcases eIdx.symm m with ⟨a, b, i, j⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rcases eIdx.symm m' with ⟨a', b', i', j'⟩
      simp [glCoords, mul_comm (x.rep m')]
    have hmk : projRightAct repSO5 x g =
        Projectivization.mk ℂ ((repSO5 g⁻¹).1 *ᵥ x.rep)
          (gl_mulVec_ne_zero (repSO5 g⁻¹) x.rep_nonzero) := by
      exact projRightAct_rep g x _
    simp only [mem_preimage, mem_ofPred, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, mv_eval_bind₁, hvP]
    refine ⟨fun h f hf => ?_, fun h f hf => ?_⟩
    · obtain ⟨k, hk⟩ := hFhom f hf
      exact (homog_eval_mk_eq_zero hk _ _).mp (hmk ▸ h f hf)
    · obtain ⟨k, hk⟩ := hFhom f hf
      rw [hmk]; exact (homog_eval_mk_eq_zero hk _ _).mpr (h f hf)
  have hGcov : (SO5 : Set GL5) ⊆
      (projRightAct repSO5 x) ⁻¹' Z₁ ∪ (projRightAct repSO5 x) ⁻¹' Z₂ :=
    fun g hg => hsub (hOsub ⟨g, hg, rfl⟩)
  rcases isConnected_SO5.2.2 _ _ (hpre Z₁ hZ₁) (hpre Z₂ hZ₂) hGcov with h1 | h2
  · left; refine sInter_subset_of_mem ⟨hZ₁, ?_⟩
    rintro _ ⟨g, hg, rfl⟩; exact h1 hg
  · right; refine sInter_subset_of_mem ⟨hZ₂, ?_⟩
    rintro _ ⟨g, hg, rfl⟩; exact h2 hg

private lemma isWonderful_Hsub : IsWonderfulSubgroup SO5 Hsub := by
  have hX_irred : IsProjIrreducible Xset := by
    have hcl := (strata_wonderful ∅).2.2
    have hO : {p ∈ Xset | ∀ i : Fin 2, p ∈ Dset i ↔ i ∈ (∅ : Set (Fin 2))} =
        {q | ∃ g ∈ SO5, q = projRightAct repSO5 x0Pt g} := by
      ext p; simp only [mem_empty_iff_false, iff_false, Fin.forall_fin_two, mem_ofPred]
      rw [orbit_open_eq]; exact ⟨fun ⟨g, hg, h⟩ => ⟨g, hg, h.symm⟩, fun ⟨g, hg, h⟩ => ⟨g, hg, h.symm⟩⟩
    have hR : {p ∈ Xset | ∀ i ∈ (∅ : Set (Fin 2)), p ∈ Dset i} = Xset := by ext; simp
    rw [hO, hR] at hcl; rw [← hcl]; exact isProjIrred_closure_orbit x0Pt
  have hD0_irred : IsProjIrreducible (Dset 0) := by
    have hcl := (strata_wonderful {0}).2.2
    have hO : {p ∈ Xset | ∀ i : Fin 2, p ∈ Dset i ↔ i ∈ ({0} : Set (Fin 2))} =
        {q | ∃ g ∈ SO5, q = projRightAct repSO5 xD0Pt g} := by
      ext p; simp only [mem_singleton_iff, Fin.forall_fin_two, Fin.isValue,
        iff_true, show (1 : Fin 2) ≠ 0 by omega, iff_false, mem_ofPred]
      rw [orbit_D0_eq]; exact ⟨fun ⟨g, hg, h⟩ => ⟨g, hg, h.symm⟩, fun ⟨g, hg, h⟩ => ⟨g, hg, h.symm⟩⟩
    have hR : {p ∈ Xset | ∀ i ∈ ({0} : Set (Fin 2)), p ∈ Dset i} = Dset 0 := by
      ext p; simp only [mem_singleton_iff, forall_eq, mem_ofPred, and_iff_right_iff_imp]
      exact fun h => Dset_sub_Xset 0 h
    rw [hO, hR] at hcl; rw [← hcl]; exact isProjIrred_closure_orbit xD0Pt
  have hD1_irred : IsProjIrreducible (Dset 1) := by
    have hcl := (strata_wonderful {1}).2.2
    have hO : {p ∈ Xset | ∀ i : Fin 2, p ∈ Dset i ↔ i ∈ ({1} : Set (Fin 2))} =
        {q | ∃ g ∈ SO5, q = projRightAct repSO5 xD1Pt g} := by
      ext p; simp only [mem_singleton_iff, Fin.forall_fin_two, Fin.isValue,
        show (0 : Fin 2) ≠ 1 by omega, iff_false, iff_true, mem_ofPred]
      rw [orbit_D1_eq]; exact ⟨fun ⟨g, hg, h⟩ => ⟨g, hg, h.symm⟩, fun ⟨g, hg, h⟩ => ⟨g, hg, h.symm⟩⟩
    have hR : {p ∈ Xset | ∀ i ∈ ({1} : Set (Fin 2)), p ∈ Dset i} = Dset 1 := by
      ext p; simp only [mem_singleton_iff, forall_eq, mem_ofPred, and_iff_right_iff_imp]
      exact fun h => Dset_sub_Xset 1 h
    rw [hO, hR] at hcl; rw [← hcl]; exact isProjIrred_closure_orbit xD1Pt
  have hopen_eq : {q | ∃ g ∈ SO5, q = projRightAct repSO5 x0Pt g} =
      Xset \ (⋃ i : Fin 2, Dset i) := by
    ext p; simp only [mem_ofPred, mem_sdiff, mem_iUnion, Fin.exists_fin_two, not_or]
    rw [← and_assoc, and_assoc, orbit_open_eq]
    exact ⟨fun ⟨g, hg, h⟩ => ⟨g, hg, h.symm⟩, fun ⟨g, hg, h⟩ => ⟨g, hg, h.symm⟩⟩
  refine ⟨Hsub_le_SO5, isZariskiClosed_Hsub, 625, 6, 2, repSO5, Xset, Dset, x0Pt,
    isPolynomialRep_repSO5, isProjClosed_Xset, hX_irred,
    fun g hg p hp => Xset_invariant hg hp,
    fun i => ⟨Dset_sub_Xset i, isProjClosed_Dset i,
      by rcases fin2_eq i with rfl | rfl; exact hD0_irred; exact hD1_irred,
      fun g hg p hp => Dset_invariant i hg hp⟩,
    smooth_nc_charts,
    by rw [← hopen_eq]; exact ⟨1, SO5.one_mem, (projRightAct_one x0Pt).symm⟩,
    stab_x0_eq_Hsub, hopen_eq, strata_wonderful⟩

/-! ### 9. Non-sphericality of `[H, H] = SO₃(ℂ)` in `SO₅(ℂ)` -/

private lemma exists_indep_04_pair {v : V5} (hv : v ≠ 0) :
    ∃ g₁ ∈ SO5, ∃ g₂ ∈ SO5,
      (g₁.1 *ᵥ v) 0 * (g₂.1 *ᵥ v) 4 - (g₁.1 *ᵥ v) 4 * (g₂.1 *ᵥ v) 0 ≠ 0 := by
  by_cases hq : bilin v v = 0
  · obtain ⟨k, hkK, hkv⟩ := iso5_to_e0 hv hq
    have hk : k ∈ SO5 := K5_eq_SO5 ▸ hkK
    refine ⟨k, hk, p04 * k, SO5.mul_mem p04_mem_SO5 hk, ?_⟩
    have hp : (p04 * k).1 *ᵥ v = stdBasis 4 := by
      change (J5 * k.1) *ᵥ v = _; rw [← Matrix.mulVec_mulVec]; rw [hkv]
      ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> simp [J5_apply, rev5, stdBasis, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five]
    rw [hkv, hp]; simp [stdBasis]
  · obtain ⟨k₁, hk₁, hk₁0⟩ : ∃ k₁ ∈ SO5, (k₁.1 *ᵥ v) 0 ≠ 0 := by
      by_cases h0 : v 0 ≠ 0
      · exact ⟨1, SO5.one_mem, by simpa using h0⟩
      push Not at h0
      by_cases h4 : v 4 ≠ 0
      · refine ⟨p04, p04_mem_SO5, ?_⟩
        simpa [p04, J5_apply, rev5, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using h4
      push Not at h4
      by_cases h1 : v 1 ≠ 0
      · refine ⟨rootU 0 1, rootU_mem_SO5 0 1, ?_⟩
        simpa [← Matrix.mulVec_mulVec, rootU_mv, h0] using h1
      push Not at h1
      by_cases h3 : v 3 ≠ 0
      · refine ⟨rootU 2 1, rootU_mem_SO5 2 1, ?_⟩
        simpa [← Matrix.mulVec_mulVec, rootU_mv, h0] using h3
      push Not at h3
      have h2 : v 2 ≠ 0 := fun h2 => hv (by ext i; rcases fin5_eq i with rfl | rfl | rfl | rfl | rfl <;> assumption)
      refine ⟨rootU 4 1, rootU_mem_SO5 4 1, ?_⟩
      simpa [← Matrix.mulVec_mulVec, rootU_mv, h0, h4] using h2
    let u := k₁.1 *ᵥ v
    obtain ⟨k₂, hk₂_def⟩ : ∃ x : GL5, x = rootU 1 (-u 1 / u 0) * rootU 3 (-u 3 / u 0) * rootU 5 (-u 2 / u 0) := ⟨_, rfl⟩
    have hk₂ : k₂ ∈ SO5 := hk₂_def ▸ SO5.mul_mem (SO5.mul_mem (rootU_mem_SO5 1 _) (rootU_mem_SO5 3 _))
      (rootU_mem_SO5 5 _)
    let g₁ := k₂ * k₁
    have hg₁ : g₁ ∈ SO5 := SO5.mul_mem hk₂ hk₁
    let w := g₁.1 *ᵥ v
    have hwm : w = (rootU 1 (-u 1 / u 0)).1 *ᵥ
        ((rootU 3 (-u 3 / u 0)).1 *ᵥ ((rootU 5 (-u 2 / u 0)).1 *ᵥ u)) := by
      simp only [w, g₁, hk₂_def, u, Units.val_mul, ← Matrix.mulVec_mulVec]
    have hw0 : w 0 = u 0 := by rw [hwm, rootU_mv, rootU_mv, rootU_mv]; simp
    have hcancel : ∀ x y : ℂ, x ≠ 0 → y + (-y / x) * x = 0 := fun x y hx => by
      rw [neg_div, neg_mul, div_mul_cancel₀ _ hx, add_neg_cancel]
    have hw1 : w 1 = 0 := by
      rw [hwm, rootU_mv, rootU_mv, rootU_mv]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hcancel (u 0) (u 1) hk₁0
    have hw2 : w 2 = 0 := by
      rw [hwm, rootU_mv, rootU_mv, rootU_mv]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hcancel (u 0) (u 2) hk₁0
    have hw04 : w 0 * w 4 ≠ 0 := by
      intro h0
      have hqw := SO5_bilin hg₁ v v
      change bilin w w = bilin v v at hqw
      rw [quad_explicit, h0, hw1, hw2] at hqw
      exact hq (by linear_combination -hqw)
    let d := torus (Units.mk0 2 two_ne_zero) 1
    refine ⟨g₁, hg₁, d * g₁, SO5.mul_mem (torus_mem_SO5 _ _) hg₁, ?_⟩
    have hd0 : ((d * g₁).1 *ᵥ v) 0 = 2 * w 0 := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec]; change (d.1 *ᵥ w) 0 = _
      simp [d, torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    have hd4 : ((d * g₁).1 *ᵥ v) 4 = (2 : ℂ)⁻¹ * w 4 := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec]; change (d.1 *ᵥ w) 4 = _
      simp [d, torus, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    change w 0 * ((d * g₁).1 *ᵥ v) 4 - w 4 * ((d * g₁).1 *ᵥ v) 0 ≠ 0
    rw [hd0, hd4]
    have : w 0 * ((2 : ℂ)⁻¹ * w 4) - w 4 * (2 * w 0) = -(3 / 2 : ℂ) * (w 0 * w 4) := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hw04

private lemma not_isSpherical_commutator : ¬ IsSphericalSubgroup SO5 ⁅Hsub, Hsub⁆ := by
  rintro ⟨_, B, ⟨_, ⟨_, hBirr⟩, hBsolv, _⟩, g₀, hg₀, hdense⟩
  rw [commutator_Hsub] at hdense
  obtain ⟨v, hv, hveig⟩ := lie_kolchin (by omega) B hBirr hBsolv
  have hK3_04 : ∀ k ∈ K3, ∀ w : V5, (k.1 *ᵥ w) 0 = w 0 ∧ (k.1 *ᵥ w) 4 = w 4 := fun k hk w => by
    have hk' : k ∈ (K3 : Set GL5) := hk; rw [K3_eq_Hsub_one] at hk'; rcases hk' with ⟨hkH, hk0⟩
    obtain ⟨h04, _, _, hr0, hr4⟩ := H_row_zero hkH.1 hkH.2
    have hk4 : k.1 4 4 = 1 := by rwa [hk0, one_mul] at h04
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hk0,
        hr0 1 (by omega), hr0 2 (by omega), hr0 3 (by omega), hr0 4 (by omega)]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hk4,
        hr4 0 (by omega), hr4 1 (by omega), hr4 2 (by omega), hr4 3 (by omega)]; ring
  let p₀ : ℂ := (g₀.1 *ᵥ v) 0
  let q₀ : ℂ := (g₀.1 *ᵥ v) 4
  obtain ⟨g₁, hg₁, g₂, hg₂, hdet⟩ := exists_indep_04_pair hv
  let linCoord (i : Fin 5) : MvPolynomial (GLVars 5) ℂ :=
    ∑ j : Fin 5, MvPolynomial.C (v j) * MvPolynomial.X (Sum.inl (i, j))
  have hevL : ∀ (g : GL5) (i : Fin 5), MvPolynomial.eval (glCoords g) (linCoord i) =
      (g.1 *ᵥ v) i := fun g i => by
    simp [linCoord, glCoords, Matrix.mulVec, dotProduct, mul_comm (v _)]
  by_cases hpq : p₀ = 0 ∧ q₀ = 0
  · let Z : Set GL5 := {g | (g.1 *ᵥ v) 0 = 0}
    have hZcl : IsZariskiClosedGL Z := ⟨{linCoord 0}, by ext g; simp [Z, hevL]⟩
    have hOZ : {q | ∃ k ∈ K3, ∃ b ∈ B, q = k * g₀ * b} ⊆ Z := by
      rintro _ ⟨k, hk, b, hb, rfl⟩
      obtain ⟨μ, hμ⟩ := hveig b hb
      show ((k.1 * g₀.1 * b.1) *ᵥ v) 0 = 0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hμ, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, (hK3_04 k hk _).1, smul_eq_mul]
      change μ * p₀ = 0; rw [hpq.1, mul_zero]
    have hSO5Z : (SO5 : Set GL5) ⊆ Z := hdense.trans (sInter_subset_of_mem ⟨hZcl, hOZ⟩)
    have h1 : (g₁.1 *ᵥ v) 0 = 0 := hSO5Z hg₁
    have h2 : (g₂.1 *ᵥ v) 0 = 0 := hSO5Z hg₂
    exact hdet (by simp [h1, h2])
  · let f : MvPolynomial (GLVars 5) ℂ :=
      MvPolynomial.C q₀ * linCoord 0 - MvPolynomial.C p₀ * linCoord 4
    let Z : Set GL5 := {g | MvPolynomial.eval (glCoords g) f = 0}
    have hZcl : IsZariskiClosedGL Z := ⟨{f}, by ext g; simp [Z]⟩
    have hOZ : {q | ∃ k ∈ K3, ∃ b ∈ B, q = k * g₀ * b} ⊆ Z := by
      rintro _ ⟨k, hk, b, hb, rfl⟩
      obtain ⟨μ, hμ⟩ := hveig b hb
      simp only [Z, f, mem_ofPred, map_sub, map_mul, MvPolynomial.eval_C, hevL]
      have h0 : ((k * g₀ * b).1 *ᵥ v) 0 = μ * p₀ := by
        change ((k.1 * g₀.1 * b.1) *ᵥ v) 0 = _
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [hμ, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, (hK3_04 k hk _).1,
          smul_eq_mul]
      have h4 : ((k * g₀ * b).1 *ᵥ v) 4 = μ * q₀ := by
        change ((k.1 * g₀.1 * b.1) *ᵥ v) 4 = _
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [hμ, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, (hK3_04 k hk _).2,
          smul_eq_mul]
      rw [h0, h4]; ring
    have hSO5Z : (SO5 : Set GL5) ⊆ Z := hdense.trans (sInter_subset_of_mem ⟨hZcl, hOZ⟩)
    have h1 : q₀ * (g₁.1 *ᵥ v) 0 - p₀ * (g₁.1 *ᵥ v) 4 = 0 := by
      simpa [Z, f, hevL] using hSO5Z hg₁
    have h2 : q₀ * (g₂.1 *ᵥ v) 0 - p₀ * (g₂.1 *ᵥ v) 4 = 0 := by
      simpa [Z, f, hevL] using hSO5Z hg₂
    have hp0 : p₀ = 0 := ((mul_eq_zero (a := p₀) (b := (g₁.1 *ᵥ v) 0 * (g₂.1 *ᵥ v) 4 - (g₁.1 *ᵥ v) 4 * (g₂.1 *ᵥ v) 0)).mp
      (by linear_combination (g₂.1 *ᵥ v) 0 * h1 - (g₁.1 *ᵥ v) 0 * h2)).resolve_right hdet
    have hq0 : q₀ = 0 := ((mul_eq_zero (a := q₀) (b := (g₁.1 *ᵥ v) 0 * (g₂.1 *ᵥ v) 4 - (g₁.1 *ᵥ v) 4 * (g₂.1 *ᵥ v) 0)).mp
      (by linear_combination (g₂.1 *ᵥ v) 4 * h1 - (g₁.1 *ᵥ v) 4 * h2)).resolve_right hdet
    exact hpq ⟨hp0, hq0⟩

theorem disproof_main : ¬ (type_of% @OMA.S_mo_506758.main) := fun h =>
  not_isSpherical_commutator
    (h 5 SO5 Hsub isReductive_SO5 Hsub_le_SO5 isReductive_Hsub isNonabelian_Hsub isWonderful_Hsub)

end MO506758Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506758.main) :=
  MO506758Disproof.disproof_main
