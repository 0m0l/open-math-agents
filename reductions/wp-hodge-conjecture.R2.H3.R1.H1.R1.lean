import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Detecting support by first-order conditions on auxiliary coordinates

Credit: @William7743. Parent by @gdyan2022. Statement by @Hennyrick.

H1 asks for nonzero rational pairings tested on a first-order locus.
Its witnesses use finitely many arbitrary, possibly inhomogeneous
polynomials. At a lift of a point, impose only those equations which
vanish there. For every matrix of k+2 rows killing its visible coordinates,
the visible tangent directions must fail to span the row target after
application of that matrix. The lifts need not vary continuously. There
is no global dimension bound or avoidance matrix in the new witness.

The generic incidence argument is proved here. If the incident matrices
were Zariski dense, an ultrafilter would give a generic matrix. H2 lets
us vary each row separately at one pivot. Transfer back of polynomial
jets gives a point with all the required directions, a contradiction.
Homogeneous elimination then gives a projective support in the sense of
the supplied model. Rational separation works because adjoining more
test polynomials can only shrink the spaces of allowed directions.

H1 is the open Hodge input. H2 concerns lifting through dual numbers over
an independent tuple in characteristic zero. It is independent of the
geometry, accessible by formal smoothness over the polynomial ring via
localization and a separable transcendence basis.
-/

open OMA.S_wp_hodge_conjecture
open scoped BigOperators
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1

open Filter

/-- First-order detection on the last rung above k+1. Q may depend on
    the functional. The cycle need only give a nonzero value. It need
    not be smooth or homologous to the given Hodge cycle. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 2 ≤ k → k + 2 ≤ d → k + 2 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (¬ ∃ (Y₀ : Set (HSpace n)), Y₀ ⊆ X ∧ ProjAlg n Y₀ ∧
    ∃ (e : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ), f.IsHomogeneous e ∧
      (∃ L' : Fin (k + 2) → Fin (n + 1) → ℂ,
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y₀ →
          MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin (k + 2), (∑ i : Fin (n + 1), L' q i * z i) ≠ 0) ∧
      ∃ a : Chain (2 * k) (HSpace n),
        ChainIn (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
          MvPolynomial.eval w f = 0}) a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 2) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 →
    (∀ b : Chain (2*k+1) (HSpace n), ChainIn X b → L (boundary (2*k) b) = 0) →
    ∃ (Q : Finset (MvPolynomial (Fin (n+1) ⊕ ℕ) ℂ)) (a : Chain (2*k) (HSpace n)),
      ChainIn (X ∩
        {x | ∃ z : Fin (n+1) ⊕ ℕ → ℂ,
          z ∘ Sum.inl ≠ 0 ∧ projPt (z ∘ Sum.inl) = x ∧
          (∀ A : Fin (k+2) × Fin (n+1) → ℂ,
            (∀ i, ∑ l, A (i,l) * z (Sum.inl l) = 0) →
            ¬ (∀ b : Fin (k+2), ∃ v : Fin (n+1) ⊕ ℕ → ℂ,
              (∀ i, ∑ l, A (i,l) * v (Sum.inl l) = if i = b then 1 else 0) ∧
              ∀ p ∈ Q, MvPolynomial.eval z p = 0 →
                let w : Fin (n+1) ⊕ ℕ → TrivSqZeroExt ℂ ℂ := fun l => ⟨z l, v l⟩
                MvPolynomial.aeval w p = 0))}) a ∧ IsCycle a ∧ L a ≠ 0

/-- Prescribe arbitrary first-order changes on an independent tuple. -/
def H2 : Prop :=
  ∀ (K σ : Type) [Field K] [Algebra ℂ K] (x : σ → K),
    Function.Injective (MvPolynomial.aeval x : MvPolynomial σ ℂ →ₐ[ℂ] K) →
    ∀ b : σ → K, ∃ D : K →ₐ[ℂ] TrivSqZeroExt K K,
      (∀ u, (D u).fst = u) ∧ ∀ i, (D (x i)).snd = b i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b2df92abd85a266183752e2fa946dd365e6b5369/proofs/Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean#L813-L841 (via LTS Wiki)
-- Specialize the filter-basis argument of avoiding_filter to all fixed
-- nonzero polynomials in an arbitrary set of coordinates.
lemma avoiding {ι σ : Type} (x : ι → σ → ℂ)
    (escape : ∀ q : MvPolynomial σ ℂ, q ≠ 0 → ∃ t, MvPolynomial.eval (x t) q ≠ 0) :
    ∃ u : Ultrafilter ι, ∀ q : MvPolynomial σ ℂ, q ≠ 0 →
      ∀ᶠ t in u, MvPolynomial.eval (x t) q ≠ 0 := by
  let cell (p : {p : MvPolynomial σ ℂ // p ≠ 0}) : Set ι :=
    {t | MvPolynomial.eval (x t) p.val ≠ 0}
  let B : FilterBasis ι := {
    sets := Set.range cell
    nonempty := ⟨cell ⟨1,one_ne_zero⟩,Set.mem_range_self _⟩
    inter_sets := by
      rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
      refine ⟨cell ⟨p.val*q.val,mul_ne_zero p.property q.property⟩,Set.mem_range_self _,?_⟩
      intro t ht
      have e : MvPolynomial.eval (x t) (p.val*q.val) ≠ 0 := ht
      rw [map_mul] at e
      exact ⟨left_ne_zero_of_mul e,right_ne_zero_of_mul e⟩ }
  have ne : NeBot B.filter := B.hasBasis.neBot_iff.mpr (by
    rintro _ ⟨p,rfl⟩
    exact escape p.val p.property)
  exact ⟨Ultrafilter.of B.filter,fun q hq => Ultrafilter.of_le B.filter
    (B.mem_filter_of_mem (show cell ⟨q,hq⟩ ∈ Set.range cell from Set.mem_range_self _))⟩

lemma const_alg {ι : Type} (u : Ultrafilter ι) :
    ∃ F : Algebra ℂ (Germ (u : Filter ι) ℂ),
      ∀ z : ℂ, @algebraMap ℂ _ _ _ F z = Germ.const z := by
  let f : ℂ →+* Germ (u : Filter ι) ℂ :=
    { toFun := fun z => Germ.const z
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨f.toAlgebra,fun _ => rfl⟩

variable {ι σ τ K : Type}

lemma generic_field (x : ι → σ → ℂ)
    (escape : ∀ p : MvPolynomial σ ℂ, p ≠ 0 → ∃ t, MvPolynomial.eval (x t) p ≠ 0) :
    ∃ (u : Ultrafilter ι) (K : Type) (_ : Field K) (_ : Algebra ℂ K)
      (g : (ι → ℂ) →ₐ[ℂ] K), Function.Surjective g ∧
         (∀ f h, g f = g h ↔ f =ᶠ[(u : Filter ι)] h) ∧
         Function.Injective (MvPolynomial.aeval (fun i => g (fun t => x t i)) :
           MvPolynomial σ ℂ →ₐ[ℂ] K) := by
  obtain ⟨u,hu⟩ := avoiding x escape
  obtain ⟨alg,hc⟩ := const_alg u
  let G := Germ (u : Filter ι) ℂ
  let g : (ι → ℂ) →ₐ[ℂ] G :=
    { toFun := fun f => Germ.ofFun f
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun z => (hc z).symm }
  have onto : Function.Surjective g := fun y =>
    Germ.inductionOn y (fun f => ⟨f,rfl⟩)
  have ker (f h) : g f = g h ↔ f =ᶠ[(u : Filter ι)] h := Germ.coe_eq
  refine ⟨u,G,inferInstance,alg,g,onto,ker,?_⟩
  let a : σ → ι → ℂ := fun i t => x t i
  have ev (p : MvPolynomial σ ℂ) (t : ι) :
      (MvPolynomial.aeval a p) t = MvPolynomial.eval (x t) p := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C,MvPolynomial.eval_C]; rfl
    | add p q hp hq => rw [map_add,map_add,Pi.add_apply,hp,hq]
    | mul_X p i hp => rw [map_mul,map_mul,Pi.mul_apply,hp,MvPolynomial.aeval_X,MvPolynomial.eval_X]
  have nonzero (p : MvPolynomial σ ℂ) (hp : p ≠ 0) : (g.comp (MvPolynomial.aeval a)) p ≠ 0 := by
    intro h
    have he : g (MvPolynomial.aeval a p) = g 0 := h.trans (map_zero g).symm
    obtain ⟨t,ht,hn⟩ := ((ker _ _ |>.mp he).and (hu p hp)).exists
    exact hn ((ev p t).symm.trans ht)
  rw [← MvPolynomial.comp_aeval a g]
  intro p q e
  by_contra hn
  exact nonzero (p-q) (sub_ne_zero.mpr hn) (by rw [map_sub,e,sub_self])

open TrivSqZeroExt

lemma dual_snd_mul [Field K] (a b : TrivSqZeroExt K K) :
    (a*b).snd = a.fst*b.snd + a.snd*b.fst := rfl

lemma jet_transfer [Field K] [Algebra ℂ K]
    (g : (ι → ℂ) →ₐ[ℂ] K) (D : K →ₐ[ℂ] TrivSqZeroExt K K)
    (z v : ι → τ → ℂ)
    (dz : ∀ i, D (g (fun t => z t i)) =
      (⟨g (fun t => z t i),g (fun t => v t i)⟩ : TrivSqZeroExt K K))
    (p : MvPolynomial τ ℂ) :
    let w (t : ι) : τ → TrivSqZeroExt ℂ ℂ := fun i => ⟨z t i,v t i⟩
    D (g (fun t => MvPolynomial.eval (z t) p)) =
      (⟨g (fun t => (MvPolynomial.aeval (w t) p).fst),
       g (fun t => (MvPolynomial.aeval (w t) p).snd)⟩ : TrivSqZeroExt K K) := by
  intro w
  have m_add (f h : ι → ℂ) : g (fun t => f t + h t) = g f + g h := map_add g f h
  have m_mul (f h : ι → ℂ) : g (fun t => f t * h t) = g f * g h := map_mul g f h
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C,MvPolynomial.aeval_C]
    change D (g (algebraMap ℂ (ι → ℂ) c)) =
      (⟨g (algebraMap ℂ (ι → ℂ) c),g 0⟩ : TrivSqZeroExt K K)
    rw [g.commutes,D.commutes,map_zero]
    rfl
  | add p q hp hq =>
    simp only [map_add,fst_add,snd_add,m_add,hp,hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X,MvPolynomial.aeval_X,
      fst_mul,dual_snd_mul,m_add,m_mul,hp,dz]
    rfl

lemma active [Field K] [Algebra ℂ K] (u : Ultrafilter ι)
    (g : (ι → ℂ) →ₐ[ℂ] K) (ker : ∀ f h, g f = g h ↔ f =ᶠ[(u : Filter ι)] h)
    (D : K →ₐ[ℂ] TrivSqZeroExt K K) (z v : ι → τ → ℂ)
    (dz : ∀ i, D (g (fun t => z t i)) =
      (⟨g (fun t => z t i),g (fun t => v t i)⟩ : TrivSqZeroExt K K))
    (p : MvPolynomial τ ℂ) :
    ∀ᶠ t in u, MvPolynomial.eval (z t) p = 0 →
      let w : τ → TrivSqZeroExt ℂ ℂ := fun l => ⟨z t l, v t l⟩
      MvPolynomial.aeval w p = 0 := by
  let f (t : ι) := MvPolynomial.eval (z t) p
  by_cases h : g f = 0
  · let w (t : ι) : τ → TrivSqZeroExt ℂ ℂ := fun i => ⟨z t i,v t i⟩
    have he := (jet_transfer g D z v dz p).symm
    change (⟨g (fun t => (MvPolynomial.aeval (w t) p).fst),
       g (fun t => (MvPolynomial.aeval (w t) p).snd)⟩ : TrivSqZeroExt K K) = D (g f) at he
    rw [h,map_zero] at he
    have a : g (fun t => (MvPolynomial.aeval (w t) p).fst) = g 0 :=
      (congrArg TrivSqZeroExt.fst he).trans (map_zero g).symm
    have b : g (fun t => (MvPolynomial.aeval (w t) p).snd) = g 0 :=
      (congrArg TrivSqZeroExt.snd he).trans (map_zero g).symm
    exact (((ker _ _).mp a).and ((ker _ _).mp b)).mono fun _ ht _ =>
      TrivSqZeroExt.ext ht.1 ht.2
  · have he : ∀ᶠ t in u, f t ≠ 0 := Ultrafilter.eventually_not.mpr fun hf =>
      h (((ker f 0).mpr hf).trans (map_zero g))
    exact he.mono fun _ ht hf => (ht hf).elim

variable {α β : Type} [Fintype β]

lemma map_rows [Field K] [Algebra ℂ K] (g : (ι → ℂ) →ₐ[ℂ] K)
    (A : ι → α × β → ℂ) (y : ι → β → ℂ) (i : α) :
    g (fun t => ∑ j : β, A t (i,j) * y t j) =
      ∑ j : β, g (fun t => A t (i,j)) * g (fun t => y t j) := by
  simp only [← map_mul,← map_sum]
  congr 1
  ext t
  rw [Finset.sum_apply]
  rfl

lemma pivot [Field K] [Algebra ℂ K] (u : Ultrafilter ι)
    (g : (ι → ℂ) →ₐ[ℂ] K) (ker : ∀ f h, g f = g h ↔ f =ᶠ[(u : Filter ι)] h)
    (y : ι → β → ℂ) (nz : ∀ t, y t ≠ 0) : ∃ j : β, g (fun t => y t j) ≠ 0 := by
  by_contra! he
  have hz : ∀ᶠ t in u, ∀ j : β, y t j = 0 :=
    eventually_all.mpr fun j => (ker _ 0).mp ((he j).trans (map_zero g).symm)
  obtain ⟨t,ht⟩ := hz.exists
  exact nz t (funext ht)

variable [DecidableEq α]

lemma differentiate_rows [Field K] [Algebra ℂ K] [DecidableEq β]
    (A : α × β → K) (y : β → K)
    (inc : ∀ i, ∑ j : β, A (i,j) * y j = 0) (l : β) (hl : y l ≠ 0)
    (b : α) (D : K →ₐ[ℂ] TrivSqZeroExt K K)
    (hd : ∀ a, (D a).fst = a)
    (hb : ∀ ij, (D (A ij)).snd = if ij.1 = b ∧ ij.2 = l then -(y l)⁻¹ else 0)
    (i : α) :
    ∑ j : β, A (i,j) * (D (y j)).snd = if i = b then 1 else 0 := by
  have h := congrArg (fun a => (D a).snd) (inc i)
  simp only [map_sum,snd_sum,map_mul,dual_snd_mul,hd,hb,map_zero,snd_zero,
    Finset.sum_add_distrib] at h
  by_cases e : i = b
  · subst i
    simp [neg_mul,inv_mul_cancel₀ hl] at h
    simpa [← sub_eq_add_neg,sub_eq_zero] using h
  · simpa [e] using h

variable [Fintype α]

lemma generic_directions (h : H2) (e : β → τ) (Q : Finset (MvPolynomial τ ℂ))
    (A : ι → α × β → ℂ) (z : ι → τ → ℂ)
    (nz : ∀ t, z t ∘ e ≠ 0) (inc : ∀ t i, ∑ j : β, A t (i,j) * z t (e j) = 0)
    (escape : ∀ p : MvPolynomial (α × β) ℂ, p ≠ 0 → ∃ t, MvPolynomial.eval (A t) p ≠ 0) :
    ∃ t, (∀ b : α, ∃ v : τ → ℂ,
      (∀ i, ∑ l, A t (i,l) * v (e l) = if i = b then 1 else 0) ∧
      ∀ p ∈ Q, MvPolynomial.eval (z t) p = 0 →
        let w : τ → TrivSqZeroExt ℂ ℂ := fun l => ⟨z t l, v l⟩
        MvPolynomial.aeval w p = 0) := by
  classical
  obtain ⟨u,K,field,alg,g,onto,ker,hi⟩ := generic_field A escape
  let U (ij : α × β) := g (fun t => A t ij)
  let Z (i : τ) := g (fun t => z t i)
  have hInc (i : α) : ∑ j : β, U (i,j) * (Z ∘ e) j = 0 := by
    have H := (map_rows g A (fun t j => z t (e j)) i).symm
    simp only [inc] at H
    exact H.trans (map_zero g)
  obtain ⟨l,hl⟩ := pivot u g ker (fun t => z t ∘ e) nz
  have hn : Z (e l) ≠ 0 := hl
  suffices ∀ᶠ t in u, (∀ b : α, ∃ v : τ → ℂ,
      (∀ i, ∑ l, A t (i,l) * v (e l) = if i = b then 1 else 0) ∧
      ∀ p ∈ Q, MvPolynomial.eval (z t) p = 0 →
        let w : τ → TrivSqZeroExt ℂ ℂ := fun l => ⟨z t l, v l⟩
        MvPolynomial.aeval w p = 0) from this.exists
  apply eventually_all.mpr
  intro b
  let δ (ij : α × β) : K := if ij.1 = b ∧ ij.2 = l then -(Z (e l))⁻¹ else 0
  obtain ⟨D,hd,hb⟩ := h K (α × β) U hi δ
  choose w hw using fun i => onto (D (Z i)).snd
  let v (t : ι) (i : τ) := w i t
  have dz (i : τ) : D (g (fun t => z t i)) =
      (⟨g (fun t => z t i),g (fun t => v t i)⟩ : TrivSqZeroExt K K) :=
    TrivSqZeroExt.ext (hd _) (hw i).symm
  have activeQ : ∀ᶠ t in u, ∀ p ∈ Q, MvPolynomial.eval (z t) p = 0 →
      let w : τ → TrivSqZeroExt ℂ ℂ := fun l => ⟨z t l, v t l⟩
      MvPolynomial.aeval w p = 0 := by
    apply (eventually_all_finite Q.finite_toSet).mpr
    exact fun p _ => active u g ker D z v dz p
  have directions : ∀ᶠ t in u, ∀ i, ∑ j : β, A t (i,j) * v t (e j) = if i = b then 1 else 0 := by
    apply eventually_all.mpr
    intro i
    apply (ker (fun t => ∑ j : β, A t (i,j) * v t (e j))
      (fun _ => if i = b then 1 else 0)).mp
    rw [map_rows g A (fun t j => v t (e j))]
    have eq := differentiate_rows U (Z ∘ e) hInc l hn b D hd hb i
    change ∑ j : β, U (i,j) * g (w (e j)) = _
    simp only [hw]
    refine eq.trans ?_
    split
    · exact (map_one g).symm
    · exact (map_zero g).symm
  exact (directions.and activeQ).mono fun t ht => ⟨v t,ht⟩

/-- One exceptional polynomial for the entire locus, with no smoothness
    condition on any system of equations from Q. -/
theorem exceptional (h : H2) (e : β → τ) (Q : Finset (MvPolynomial τ ℂ)) :
    ∃ R : MvPolynomial (α × β) ℂ, R ≠ 0 ∧
      ∀ z : τ → ℂ, z ∘ e ≠ 0 → (∀ A : α × β → ℂ,
        (∀ i, ∑ l, A (i,l) * z (e l) = 0) →
        ¬ (∀ b : α, ∃ v : τ → ℂ,
          (∀ i, ∑ l, A (i,l) * v (e l) = if i = b then 1 else 0) ∧
          ∀ p ∈ Q, MvPolynomial.eval z p = 0 →
            let w : τ → TrivSqZeroExt ℂ ℂ := fun l => ⟨z l, v l⟩
            MvPolynomial.aeval w p = 0)) →
        ∀ A : α × β → ℂ, (∀ i, ∑ j : β, A (i,j) * z (e j) = 0) → MvPolynomial.eval A R = 0 := by
  let I := {x : (τ → ℂ) × (α × β → ℂ) //
    x.1 ∘ e ≠ 0 ∧ (∀ A : α × β → ℂ,
      (∀ i, ∑ l, A (i,l) * x.1 (e l) = 0) →
      ¬ (∀ b : α, ∃ v : τ → ℂ,
        (∀ i, ∑ l, A (i,l) * v (e l) = if i = b then 1 else 0) ∧
        ∀ p ∈ Q, MvPolynomial.eval x.1 p = 0 →
          let w : τ → TrivSqZeroExt ℂ ℂ := fun l => ⟨x.1 l, v l⟩
          MvPolynomial.aeval w p = 0)) ∧ ∀ i, ∑ j : β, x.2 (i,j) * x.1 (e j) = 0}
  by_contra H
  have avoid (R : MvPolynomial (α × β) ℂ) (hR : R ≠ 0) :
      ∃ p : I, MvPolynomial.eval p.val.2 R ≠ 0 := by
    by_contra! hv
    exact H ⟨R,hR,fun z nz hz A hA => hv ⟨(z,A),nz,hz,hA⟩⟩
  obtain ⟨p,hp⟩ := generic_directions h e Q (fun p : I => p.val.2)
    (fun p => p.val.1) (fun p => p.property.1) (fun p => p.property.2.2) avoid
  exact p.property.2.1 _ p.property.2.2 hp

open MvPolynomial

section Adjustment
omit [DecidableEq α] [Fintype α]
variable [DecidableEq β]

lemma adjust_inc (A : α × β → ℂ) (b : β) (z : β → ℂ) (hb : z b ≠ 0) (i : α) :
    ∑ j, (A (i,j) - if j = b then (∑ r, A (i,r) * z r) / z b else 0) * z j = 0 := by
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_mul_cancel₀ _ hb, sub_self]

lemma linear_adjust (A : α × β → ℂ) (b : β) (ij : α × β) :
    ∃ F : MvPolynomial β ℂ, F.IsHomogeneous 1 ∧
      ∀ z : β → ℂ, z b ≠ 0 → eval z F = z b * (A ij - if ij.2 = b then (∑ r, A (ij.1,r) * z r) / z b else 0) := by
  by_cases h : ij.2 = b
  · let g (i : β) : MvPolynomial β ℂ := C (A (ij.1,i)) * X i
    have hg : (∑ i, g i).IsHomogeneous 1 :=
      IsHomogeneous.sum Finset.univ g 1 fun _ _ => isHomogeneous_C_mul_X _ _
    refine ⟨C (A ij) * X b - ∑ i, g i,(isHomogeneous_C_mul_X _ _).sub hg,?_⟩
    intro z hz
    simp only [g,map_sub,map_mul,eval_C,eval_X,map_sum,if_pos h,
      mul_sub,mul_div_cancel₀ _ hz]
    rw [mul_comm (A ij)]
  · refine ⟨C (A ij) * X b,isHomogeneous_C_mul_X _ _,?_⟩
    intro z _
    simp only [map_mul,eval_C,eval_X,if_neg h,sub_zero,mul_comm]

/-- Clear the denominators of R on a pivot chart, retaining homogeneity
    also when terms in the input polynomial have different degrees. -/
lemma homogenize_adjust (A : α × β → ℂ) (b : β) (R : MvPolynomial (α × β) ℂ) :
    ∃ (d : ℕ) (F : MvPolynomial β ℂ), F.IsHomogeneous d ∧
      ∀ z : β → ℂ, z b ≠ 0 → eval z F = z b ^ d *
        eval (fun ij => (A ij - if ij.2 = b then (∑ r, A (ij.1,r) * z r) / z b else 0)) R := by
  induction R using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,C c,isHomogeneous_C _ c,fun z _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨d,F,hF,eF⟩ := hp
    obtain ⟨s,G,hG,eG⟩ := hq
    have pow (a : ℕ) : (X b ^ a : MvPolynomial β ℂ).IsHomogeneous a := by
      simpa using (isHomogeneous_X ℂ b).pow a
    have hg : (X b ^ d * G).IsHomogeneous (d+s) := (pow d).mul hG
    refine ⟨d+s,F*X b ^ s + X b ^ d*G,(hF.mul (pow s)).add hg,?_⟩
    intro z hz
    rw [map_add,map_mul,map_mul,map_pow,map_pow,eval_X,eF z hz,eG z hz,map_add,pow_add]
    ring
  | mul_X p ij hp =>
    obtain ⟨d,F,hF,eF⟩ := hp
    obtain ⟨G,hG,eG⟩ := linear_adjust A b ij
    refine ⟨d+1,F*G,hF.mul hG,?_⟩
    intro z hz
    rw [map_mul,eF z hz,eG z hz,map_mul,eval_X,pow_succ]
    ring

/-- A simultaneous system of homogeneous equations containing all points
    whose incident matrices are in R=0. Multiplication by the pivot extends
    the equation by zero at the complement of its chart. -/
theorem eliminate (R : MvPolynomial (α × β) ℂ) (hR : R ≠ 0) :
    ∃ (A : α × β → ℂ) (E : Set (MvPolynomial β ℂ)),
      (∀ F ∈ E, ∃ d, F.IsHomogeneous d) ∧
      (∀ z : β → ℂ, (∀ B : α × β → ℂ, (∀ i, ∑ j, B (i,j) * z j = 0) → eval B R = 0) →
        ∀ F ∈ E, eval z F = 0) ∧
      (∀ z : β → ℂ, z ≠ 0 → (∀ F ∈ E, eval z F = 0) → ∃ i, ∑ j, A (i,j) * z j ≠ 0) := by
  have he : ∃ A : α × β → ℂ, eval A R ≠ 0 := by
    by_contra! ht
    exact hR (MvPolynomial.funext fun x => (ht x).trans (map_zero _).symm)
  obtain ⟨A,hA⟩ := he
  choose d F hom ev using fun b => homogenize_adjust A b R
  refine ⟨A,Set.range (fun b => X b * F b),?_,?_,?_⟩
  · rintro _ ⟨b,rfl⟩
    exact ⟨1+d b,(isHomogeneous_X ℂ b).mul (hom b)⟩
  · rintro z hz _ ⟨b,rfl⟩
    rw [map_mul,eval_X]
    by_cases hb : z b = 0
    · rw [hb,zero_mul]
    · rw [ev b z hb,hz _ (adjust_inc A b z hb),mul_zero,mul_zero]
  · intro z nz hz
    by_contra! h
    obtain ⟨b,hb⟩ : ∃ b, z b ≠ 0 := by
      by_contra! he'
      exact nz (funext he')
    have adj : (fun ij => (A ij - if ij.2 = b then (∑ r, A (ij.1,r) * z r) / z b else 0)) = A := by
      funext ij
      simp [h]
    have ht := hz _ (Set.mem_range_self b)
    rw [map_mul,eval_X,ev b z hb,adj] at ht
    exact mul_ne_zero hb (mul_ne_zero (pow_ne_zero _ hb) hA) ht

end Adjustment

open OMA.R_wp_hodge_conjecture_R2

/-- Elimination commutes with restricting to an arbitrary projective
    algebraic X. No equation on the auxiliary coordinates is required to
    be homogeneous, and the choice of the lift can vary discontinuously. -/
theorem small_hull (h : H2) {n : ℕ} (j : ℕ) (e : Fin (n+1) → τ)
    (Q : Finset (MvPolynomial τ ℂ)) {X : Set (HSpace n)} (hX : ProjAlg n X) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧ X ∩
      {x | ∃ z : τ → ℂ,
        z ∘ e ≠ 0 ∧ projPt (z ∘ e) = x ∧
        (∀ A : Fin (j+1) × Fin (n+1) → ℂ,
          (∀ i, ∑ l, A (i,l) * z (e l) = 0) →
          ¬ (∀ b : Fin (j+1), ∃ v : τ → ℂ,
            (∀ i, ∑ l, A (i,l) * v (e l) = if i = b then 1 else 0) ∧
            ∀ p ∈ Q, MvPolynomial.eval z p = 0 →
              let w : τ → TrivSqZeroExt ℂ ℂ := fun l => ⟨z l, v l⟩
              MvPolynomial.aeval w p = 0))} ⊆ Y := by
  obtain ⟨R,hR,hzero⟩ := exceptional (α := Fin (j+1)) h e Q
  obtain ⟨A,E,hE,hfront,havoid⟩ := eliminate R hR
  obtain ⟨S,hS,hX⟩ := hX
  let Y := {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
    ∀ p ∈ S ∪ E, eval z p = 0}
  refine ⟨Y,?_,⟨⟨S ∪ E,?_,fun _ => Iff.rfl⟩,fun i l => A (i,l),?_⟩,?_⟩
  · rintro x ⟨z,hz,ex,hz'⟩
    exact (hX x).mpr ⟨z,hz,ex,fun p hp => hz' p (.inl hp)⟩
  · rintro p (hp|hp)
    · exact hS p hp
    · exact hE p hp
  · rintro w hw ⟨z,hz,ex,hz'⟩
    obtain ⟨i,hi⟩ := havoid z hz fun p hp => hz' p (.inr hp)
    exact ⟨i,fun he => hi (dot_eq_zero_of_projPt_eq hz ex.symm (fun l => A (i,l)) he)⟩
  · rintro x ⟨hx,z,nz,ex,hz⟩
    obtain ⟨w,nw,ew,hw⟩ := (hX x).mp hx
    refine ⟨w,nw,ew,?_⟩
    rintro p (hp|hp)
    · exact hw p hp
    · apply hfront w _ p hp
      intro B hB
      exact hzero z nz hz B fun i =>
        dot_eq_zero_of_projPt_eq nz (ew.trans ex.symm) (fun l => B (i,l)) (hB i)

-- Chain operations and the separation argument adapt
-- https://github.com/lefttosolve2/open-math-agents/pull/326797
-- Here the directed family is indexed by finite sets of equations,
-- not by algebraic supports or families over a base curve.
lemma add_cycles {n r : ℕ} {a b : Chain r (HSpace n)} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a+b) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r b = 0 at hb
    change boundary r (a+b) = 0
    rw [map_add, ha, hb, add_zero]

lemma scale_cycle {n r : ℕ} {a : Chain r (HSpace n)} (q : ℚ) (ha : IsCycle a) :
    IsCycle (q • a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r (q • a) = 0
    rw [map_smul, ha, smul_zero]

lemma scale_in {n r : ℕ} {X : Set (HSpace n)} {a : Chain r (HSpace n)}
    (q : ℚ) (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs
  apply ha
  intro h
  exact hs (by rw [Finsupp.smul_apply, h, smul_zero])

lemma separate {n t : ℕ} (X : Set (HSpace n)) (c : Chain t (HSpace n))
    (U : Finset τ → Set (HSpace n)) (mono : Monotone U)
    (detect : ∀ L : Chain t (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 →
      (∀ b : Chain (t+1) (HSpace n), ChainIn X b → L (boundary t b) = 0) →
        ∃ (Q : Finset τ) (a : Chain t (HSpace n)),
          ChainIn (X ∩ U Q) a ∧ IsCycle a ∧ L a ≠ 0) :
    ∃ (Q : Finset τ) (a : Chain t (HSpace n)),
      ChainIn (X ∩ U Q) a ∧ IsCycle a ∧
      ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = c-a := by
  classical
  let W : Submodule ℚ (Chain t (HSpace n)) :=
    { carrier := {v | ∃ (Q : Finset τ) (a : Chain t (HSpace n)),
        ChainIn (X ∩ U Q) a ∧ IsCycle a ∧
        ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = v-a}
      zero_mem' := ⟨∅,0,chainIn_zero' _,isCycle_zero',0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
      add_mem' := by
        rintro v w ⟨Q,a,ha,za,b,hb,eb⟩ ⟨P,u,hu,zu,f,hf,ef⟩
        refine ⟨Q ∪ P,a+u,?_,add_cycles za zu,b+f,chainIn_add hb hf,?_⟩
        · exact chainIn_add
            (chainIn_mono (Set.inter_subset_inter_right _ (mono Finset.subset_union_left)) ha)
            (chainIn_mono (Set.inter_subset_inter_right _ (mono Finset.subset_union_right)) hu)
        · rw [map_add,eb,ef]
          abel
      smul_mem' := by
        rintro q v ⟨Q,a,ha,za,b,hb,eb⟩
        refine ⟨Q,q • a,scale_in q ha,scale_cycle q za,q • b,scale_in q hb,?_⟩
        rw [map_smul,eb,smul_sub] }
  change c ∈ W
  by_contra hn
  obtain ⟨L,ne,hL⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨Q,a,ha,za,na⟩ := detect L ne fun b hb =>
    hL ⟨∅,0,chainIn_zero' _,isCycle_zero',b,hb,(sub_zero _).symm⟩
  exact na (hL ⟨Q,a,ha,za,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1.H1 := by
  intro detect lift n d X hx k hk kd kn c hc sc zc hod no old
  let U : Finset (MvPolynomial (Fin (n+1) ⊕ ℕ) ℂ) → Set (HSpace n) := fun Q =>
    {x | ∃ z : Fin (n+1) ⊕ ℕ → ℂ,
          z ∘ Sum.inl ≠ 0 ∧ projPt (z ∘ Sum.inl) = x ∧
          (∀ A : Fin (k+2) × Fin (n+1) → ℂ,
            (∀ i, ∑ l, A (i,l) * z (Sum.inl l) = 0) →
            ¬ (∀ b : Fin (k+2), ∃ v : Fin (n+1) ⊕ ℕ → ℂ,
              (∀ i, ∑ l, A (i,l) * v (Sum.inl l) = if i = b then 1 else 0) ∧
              ∀ p ∈ Q, MvPolynomial.eval z p = 0 →
                let w : Fin (n+1) ⊕ ℕ → TrivSqZeroExt ℂ ℂ := fun l => ⟨z l, v l⟩
                MvPolynomial.aeval w p = 0))}
  have mono : Monotone U := by
    rintro Q P h _ ⟨z,hz,rfl,hd⟩
    refine ⟨z,hz,rfl,?_⟩
    intro A hA hfull
    apply hd A hA
    intro b
    obtain ⟨v,hv,he⟩ := hfull b
    exact ⟨v,hv,fun p hp => he p (h hp)⟩
  obtain ⟨Q,a,ha,za,b,hb,eb⟩ := separate X c U mono
    (detect n d X hx k hk kd kn c hc sc zc hod no old)
  obtain ⟨Y,sub,small,sy⟩ := small_hull lift (k+1) Sum.inl Q hx.1
  exact ⟨Y,sub,small,a,chainIn_mono sy ha,za,b,hb,eb⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1

