import OMAReductions.R_wp_hodge_conjecture_R2
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Slicing a nonzero product pairing over the projective line

Credit: @William7743. Statement by @Hennyrick. Parent by @matthewalbert-tech.
This gives a conditional reduction of the support-lowering step. H1 only
asks for a nonzero product evaluation on a family of dimension at most
j+1, the same dimension bound as the given support. Neither a class in a
specified fibre nor a support of dimension at most j is supplied. The
source can be singular, reducible and have vertical components.

The determinant trick, rational separation and push lemmas adapt my
#325942. The cap, prism and affine contraction lemmas adapt my #326411.
This file proves its own geometric slicing and cap localization. No
pending result is imported. The new argument first finds an exceptional
finite set using a zero-dimensional linear slice. A fibre outside its
projection is cut out in the original projective space by homogeneous
substitution. The pullback of the degree two cocycle has a primitive away
from that fibre. The chain is localized before projection, and the
neighborhood argument is applied only after projection to the smooth X.

H1 contains the unresolved Hodge input. H2 is ordinary two-set subdivision
(Hatcher, Algebraic Topology, Proposition 2.21). H3 is a neighborhood
property for projective pairs, as in #326411.
-/

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Set
open scoped BigOperators
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H3_R3

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m N : ℕ}

/-- Detect using a product evaluation on some projective family over
the line. Only its total dimension is prescribed. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k j : ℕ, k+1 ≤ j → j+1 ≤ d → j+1 ≤ 2*k →
    let r := 2*k
    let B := HSpace n
    let S := HSpace 1
    ∀ c : Chain r B, ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
    (∃ Y, Y ⊆ X ∧ SmallSupport n (j+1) Y ∧
      ∃ a : Chain r B, ChainIn Y a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary r b = c-a) →
    ∀ L : Chain r B →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → L (boundary r b) = 0) → L c ≠ 0 →
    ∃ (N : ℕ) (e : Fin (n+1) × Fin 2 ≃ Fin (N+1))
      (Y : Set (HSpace N)) (F : C(HSpace N,B)) (P : C(HSpace N,S))
      (α : Chain 2 S →ₗ[ℚ] ℚ) (u : Chain (r+2) (HSpace N)),
    let a : C(BarySimplex 2,BarySimplex (r+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (r+3))),
        _root_.stdSimplex.continuous_map _⟩
    let b : C(BarySimplex r,BarySimplex (r+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (r+1) => (⟨2+i.val,by omega⟩ : Fin (r+3))),
        _root_.stdSimplex.continuous_map _⟩
    SmallSupport N (j+1) Y ∧
    (∀ y ∈ Y, ∃ (z : Fin (n+1) → ℂ) (w : Fin 2 → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
      projPt (fun h => z (e.symm h).1 * w (e.symm h).2) = y ∧
      projPt z ∈ X ∧ F y = projPt z ∧ P y = projPt w) ∧
    (∀ (z : Fin (n+1) → ℂ) (w : Fin 2 → ℂ), z ≠ 0 → w ≠ 0 →
      P (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w) ∧
    (∀ c, ChainIn {v | ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = v} c → α (boundary 2 c) = 0) ∧
    ChainIn Y u ∧ IsCycle u ∧
    Finsupp.linearCombination ℚ (fun s : Simplex (r+2) (HSpace N) =>
      α (Finsupp.single (P.comp (s.comp a)) 1) * L (Finsupp.single (F.comp (s.comp b)) 1)) u ≠ 0

/-- Ordinary small chains. The filling never leaves the given set. -/
def H2 : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (Y U V : Set E), IsOpen U → IsOpen V → Y ⊆ U ∪ V →
    ∀ (j : ℕ) (a : Chain j E), ChainIn Y a → IsCycle a →
    ∃ u : Chain j E, ChainIn Y u ∧ IsCycle u ∧
      (∀ s, u s ≠ 0 → (∀ x, s x ∈ U) ∨ (∀ x, s x ∈ V)) ∧
      ∃ b, ChainIn Y b ∧ boundary j b = a-u

/-- Ordinary topology of compact projective pairs. The cochain is zero
on every chain in T. In a neighborhood we only ask about cycles. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T : Set (HSpace n), T ⊆ X → ProjAlg n T →
    ∀ (j : ℕ) (L : Chain j (HSpace n) →ₗ[ℚ] ℚ),
      (∀ b, ChainIn X b → L (boundary j b) = 0) →
      (∀ a, ChainIn T a → L a = 0) →
      ∃ V, IsOpen V ∧ T ⊆ V ∧ ∀ u, ChainIn (X ∩ V) u → IsCycle u → L u = 0


section Avoidance

open MvPolynomial
open scoped Pointwise

variable {σ τ : Type}

/-- An empty projective fibre forces a power of the irrelevant ideal into the
ideal of the fibre equations. No finite list of defining equations is required. -/
theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

/-- The degree N component is contained in the Nth power of the irrelevant
ideal, by evaluating a second copy of the polynomial ring. -/
theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

/-- A single coefficient polynomial works for the whole degree N piece.
The determinant trick is used in the form of Nakayama's lemma for finite
submodules, without assuming a choice of basis. -/
theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh


/-- An open set of detecting tuples containing the given good tuple. -/
theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem open_rows {n j : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n j Y) :
    ∃ p : MvPolynomial (Fin (j+1) × Fin (n+1)) ℂ, p ≠ 0 ∧
      ∀ L : Fin (j+1) × Fin (n+1) → ℂ, eval L p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, L (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (j+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,?_,?_⟩
  · intro he
    rw [he, map_zero] at hp
    exact zero_ne_one hp
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3dcaf7b8ad8a30b948d9be5816fad227a16bd8f6/reductions/wp-hodge-conjecture.R3.lean (via LTS Wiki)
-- The common_projection argument of @zxcipo753, now with the certificate above.
lemma union_support {n j : ℕ} {Y Z : Set (HSpace n)}
    (hY : SmallSupport n j Y) (hZ : SmallSupport n j Z) : SmallSupport n j (Y ∪ Z) := by
  obtain ⟨p,hp,yp⟩ := open_rows hY
  obtain ⟨q,hq,zq⟩ := open_rows hZ
  have existsL : ∃ L, eval L (p*q) ≠ 0 := by
    by_contra! he
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro L
    rw [he L, map_zero]
  obtain ⟨L,hL⟩ := existsL
  rw [map_mul] at hL
  refine ⟨projAlg_union hY.1 hZ.1,fun r i => L (r,i),?_⟩
  rintro z hn (hy | hz)
  · exact yp L (left_ne_zero_of_mul hL) z hn hy
  · exact zq L (right_ne_zero_of_mul hL) z hn hz

end Avoidance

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

lemma push_boundary {m n r : ℕ} (F : C(HSpace m, HSpace n)) (b : Chain (r+1) (HSpace m)) :
    boundary r (Finsupp.mapDomain (fun s : Simplex (r+1) (HSpace m) => F.comp s) b) =
      Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) (boundary r b) := by
  induction b using Finsupp.induction with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | single_add s q b _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add]
    congr 1
    rw [Finsupp.mapDomain_single, boundary, Finsupp.linearCombination_single,
      boundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.mapDomain_single]
    rfl

lemma push_in {m n r : ℕ} {Z : Set (HSpace m)} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : ChainIn Z a) :
    ChainIn (F '' Z) (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  classical
  intro s hs t
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact ⟨u t,ha u (Finsupp.mem_support_iff.mp hu) t,rfl⟩

lemma push_cycle {m n r : ℕ} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : IsCycle a) :
    IsCycle (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r _ = 0
    rw [push_boundary, ha, Finsupp.mapDomain_zero]

theorem obstruction_iff {n t j : ℕ} (X : Set (HSpace n)) (c : Chain t (HSpace n)) :
    (¬ ∃ A : Set (HSpace n), A ⊆ X ∧ SmallSupport n j A ∧
      ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
        ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = c-a) ↔
    ∃ L : Chain t (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 ∧
      (∀ b : Chain (t+1) (HSpace n), ChainIn X b → L (boundary t b) = 0) ∧
      ∀ A : Set (HSpace n), A ⊆ X → SmallSupport n j A →
        ∀ a : Chain t (HSpace n), ChainIn A a → IsCycle a → L a = 0 := by
  have emp : SmallSupport n j ∅ := ⟨projAlg_empty' n,0,fun _ _ h => h.elim⟩
  constructor
  · intro hn
    let W : Submodule ℚ (Chain t (HSpace n)) :=
      { carrier := {v | ∃ A : Set (HSpace n), A ⊆ X ∧ SmallSupport n j A ∧
            ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
              ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = v-a}
        zero_mem' := ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
          0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
        add_mem' := by
          rintro v w ⟨A,hA,sA,a,ha,za,b,hb,eb⟩ ⟨B,hB,sB,u,hu,zu,f,hf,ef⟩
          refine ⟨A ∪ B,Set.union_subset hA hB,union_support sA sB,a+u,?_,
            add_cycles za zu,b+f,chainIn_add hb hf,?_⟩
          · exact chainIn_add (chainIn_mono Set.subset_union_left ha)
              (chainIn_mono Set.subset_union_right hu)
          · rw [map_add, eb, ef]
            abel
        smul_mem' := by
          rintro q v ⟨A,hA,sA,a,ha,za,b,hb,eb⟩
          refine ⟨A,hA,sA,q • a,scale_in q ha,scale_cycle q za,q • b,scale_in q hb,?_⟩
          rw [map_smul, eb, smul_sub] }
    have nc : c ∉ W := hn
    obtain ⟨L,ne,hL⟩ := Submodule.exists_le_ker_of_notMem nc
    refine ⟨L,ne,?_,?_⟩
    · intro b hb
      exact hL ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
        b,hb,(sub_zero _).symm⟩
    · intro A hA sA a ha za
      exact hL ⟨A,hA,sA,a,ha,za,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩
  · rintro ⟨L,ne,hb,ha⟩ ⟨A,hA,sA,a,h,za,b,hb',e⟩
    have hzero := hb b hb'
    rw [e,map_sub,ha A hA sA a h za,sub_zero] at hzero
    exact ne hzero


section Geometry
open MvPolynomial

/-- Finiteness in an affine chart, by testing one perturbation per
coordinate in a determinant certificate. -/
lemma finite_chart {Y : Set (HSpace n)} (hy : SmallSupport n 0 Y) : Y.Finite := by
  classical
  obtain ⟨⟨A,hA,hY⟩,L₀,hL⟩ := hy
  let l := L₀ 0
  let Z := {z : Fin (n+1) → ℂ | z ≠ 0 ∧ ∀ f ∈ A, eval z f = 0}
  let dot := fun (a z : Fin (n+1) → ℂ) => ∑ i, a i * z i
  let normalize := fun (a z : Fin (n+1) → ℂ) => fun i : Fin (n+1) => z i / dot a z
  have hl (z) (hz : z ∈ Z) : dot l z ≠ 0 := by
    obtain ⟨i,hi⟩ := hL z hz.1 ((hY _).mpr ⟨z,hz.1,rfl,hz.2⟩)
    rw [show i = 0 by omega] at hi
    exact hi
  have coord (i : Fin (n+1)) : ∃ t : Set ℂ, t.Finite ∧ ∀ z ∈ Z, normalize l z i ∈ t := by
    classical
    let L : Unit × Fin (n+1) → ℂ := fun s ↦ l s.2
    obtain ⟨p,hp,hc⟩ := cone_certificate A hA L (fun z hz he ↦ ⟨(),hl z ⟨hz,he⟩⟩)
    let M : Unit × Fin (n+1) → Polynomial ℂ := fun a ↦
        Polynomial.C (l a.2) + if a.2 = i then Polynomial.X else 0
    let P := eval₂Hom Polynomial.C M p
    let K := fun t : ℂ ↦ fun a : Unit × Fin (n+1) ↦ l a.2 + if a.2 = i then t else 0
    have ev (t : ℂ) : Polynomial.eval t P = eval (K t) p := by
      have e : (Polynomial.evalRingHom t).comp (eval₂Hom Polynomial.C M) = eval (K t) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [Polynomial.evalRingHom]
        · intro a
          rw [RingHom.comp_apply,eval₂Hom_X',eval_X]
          by_cases h : a.2 = i <;> simp [K,M,h]
      exact DFunLike.congr_fun e p
    have hn : P ≠ 0 := by
      have ht : K 0 = L := by ext a; simp [L,K]
      have h := ev 0
      rw [ht,hp] at h
      intro he
      rw [he,Polynomial.eval_zero] at h
      exact zero_ne_one h
    refine ⟨insert 0 ((fun t : ℂ ↦ -(t⁻¹)) '' {x | P.IsRoot x}),
      ((Polynomial.finite_setOfPred_isRoot hn).image _).insert 0,?_⟩
    intro z hz
    by_cases hi : z i = 0
    · left
      simp [normalize,hi]
    right
    let t := -(dot l z / z i)
    refine ⟨t,?_,?_⟩
    · change Polynomial.eval t P = 0
      rw [ev]
      by_contra he
      obtain ⟨j,hj⟩ := hc (K t) he z hz.1 hz.2
      apply hj
      simp only [K,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ, if_true]
      change dot l z + t * z i = 0
      rw [show t = -(dot l z / z i) from rfl, neg_mul, div_mul_cancel₀ _ hi, add_neg_cancel]
    · simp [t,normalize]
  have finite : (normalize l '' Z).Finite := by
    choose t ht hc using coord
    refine (Set.Finite.pi' ht).subset ?_
    rintro _ ⟨z,hz,rfl⟩
    exact fun i ↦ hc i z hz
  refine (finite.image projPt).subset ?_
  intro x hx
  obtain ⟨z,hn,rfl,he⟩ := (hY x).mp hx
  refine ⟨normalize l z,⟨z,⟨hn,he⟩,rfl⟩,?_⟩
  have eq : normalize l z = (dot l z)⁻¹ • z := by
    funext i
    simp only [normalize,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [eq,projPt_smul z (inv_ne_zero (hl z ⟨hn,he⟩))]

-- A linear section, adapted from @jimmyvosika.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/187266 (via LTS Wiki)
lemma eval_linForm {n : ℕ} (l : Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval z (∑ j : Fin (n + 1), MvPolynomial.C (l j) * MvPolynomial.X j) =
      ∑ j, l j * z j := by
  simp [map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]

lemma isHomogeneous_linForm {n : ℕ} (l : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), MvPolynomial.C (l j) * MvPolynomial.X j :
      MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  simpa using (MvPolynomial.isHomogeneous_C (Fin (n + 1)) (l j)).mul
    (MvPolynomial.isHomogeneous_X ℂ j)

/-- A linear section of a projective algebraic set is a projective algebraic set. -/
lemma projAlg_linSection {n r : ℕ} {Y : Set (HSpace n)} (hY : ProjAlg n Y)
    (ℓ : Fin r → Fin (n + 1) → ℂ) :
    ProjAlg n {x : HSpace n | x ∈ Y ∧ ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z = x →
      ∀ i, ∑ j, ℓ i j * z j = 0} := by
  obtain ⟨E, hEh, hE⟩ := hY
  refine ⟨E ∪ Set.range (fun i : Fin r =>
      ∑ j : Fin (n + 1), MvPolynomial.C (ℓ i j) * MvPolynomial.X j), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hEh f hf
    · exact ⟨1, isHomogeneous_linForm (ℓ i)⟩
  · intro x
    constructor
    · rintro ⟨hxY, hall⟩
      obtain ⟨z, hz, hzx, hEz⟩ := (hE x).1 hxY
      refine ⟨z, hz, hzx, ?_⟩
      rintro f (hf | ⟨i, rfl⟩)
      · exact hEz f hf
      · rw [eval_linForm]; exact hall z hz hzx i
    · rintro ⟨z, hz, hzx, hall⟩
      refine ⟨(hE x).2 ⟨z, hz, hzx, fun f hf => hall f (Or.inl hf)⟩, ?_⟩
      intro w hw hwx i
      apply dot_eq_zero_of_projPt_eq hw (hzx.trans hwx.symm) (ℓ i)
      have h := hall _ (Or.inr ⟨i,rfl⟩)
      rwa [eval_linForm] at h

/-- The common zero locus of the initial j+1 linear forms is finite.
After excluding its parameter values, the same forms work on every
remaining fibre. -/
lemma initial_slice {Y : Set (HSpace N)} (hY : SmallSupport N (j+1) Y)
    (P : C(HSpace N,HSpace 1)) :
    ∃ (L : Fin (j+1) → Fin (N+1) → ℂ) (E : Set (HSpace 1)), E.Finite ∧
    ∀ z : Fin (N+1) → ℂ, z ≠ 0 → projPt z ∈ Y → P (projPt z) ∉ E →
      ∃ i, (∑ a, L i a * z a) ≠ 0 := by
  obtain ⟨alg,M,miss⟩ := hY
  let L := fun i : Fin (j+1) => M i.castSucc
  let T := {x ∈ Y | ∀ z : Fin (N+1) → ℂ, z ≠ 0 → projPt z = x →
    ∀ i, ∑ a, L i a * z a = 0}
  have small : SmallSupport N 0 T := by
    refine ⟨projAlg_linSection alg L,fun _ => M (Fin.last _),?_⟩
    intro z hn ht
    obtain ⟨i,hi⟩ := miss z hn ht.1
    induction i using Fin.lastCases with
    | last => exact ⟨0,hi⟩
    | cast i => exact (hi (ht.2 z hn rfl i)).elim
  refine ⟨L,P '' T,(finite_chart small).image _,?_⟩
  intro z hn hy outside
  by_contra! zero
  exact outside ⟨_,⟨hy,fun w hw e i =>
    dot_eq_zero_of_projPt_eq hw e.symm (L i) (zero i)⟩,rfl⟩

lemma avoid_parameter (E : Set (HSpace 1)) (h : E.Finite) :
    ∃ a : ℂ, projPt ![(1 : ℂ),a] ∉ E := by
  let f : ℂ → HSpace 1 := fun a => projPt ![(1 : ℂ),a]
  have inj : Function.Injective f := by
    intro a b he
    have hb : ![(1 : ℂ),b] ≠ 0 := fun hz => one_ne_zero (congrFun hz 0)
    have ha : ∑ i : Fin 2, ![-a,(1 : ℂ)] i * ![(1 : ℂ),a] i = 0 := by
      simp [Fin.sum_univ_two]
    have hw := dot_eq_zero_of_projPt_eq hb he ![-a,(1 : ℂ)] ha
    simp [Fin.sum_univ_two] at hw
    linear_combination -hw
  exact (h.preimage inj.injOn).exists_notMem

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/reductions/wp-hodge-conjecture.R1.lean#L80-L113 (via LTS Wiki)
-- @AnilAlapati, with the norm lemma from the imported R2.
lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L851-L862 (via LTS Wiki)
-- @tharunekam.
/-- Evaluation of a homogeneous form is equivariant for scalar multiplication,
also at the zero scalar and in degree zero. -/
lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring


lemma equations_at {Y : Set (HSpace n)} {A : Set (MvPolynomial (Fin (n+1)) ℂ)}
    (hom : ∀ f ∈ A, ∃ d, f.IsHomogeneous d)
    (cut : ∀ x, x ∈ Y ↔ ∃ w : Fin (n+1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
      ∀ p ∈ A, eval w p = 0)
    (z : Fin (n+1) → ℂ) (hz : z ≠ 0) :
    projPt z ∈ Y ↔ ∀ p ∈ A, eval z p = 0 := by
  constructor
  · intro h p hp
    obtain ⟨w,hw,he,zero⟩ := (cut _).mp h
    obtain ⟨a,_,e⟩ := (projPt_eq_iff hz hw).mp he.symm
    obtain ⟨d,hd⟩ := hom p hp
    have ee : z = a • w := funext e
    rw [ee,eval_smul hd,zero p hp,mul_zero]
  · exact fun h => (cut _).mpr ⟨z,hz,rfl,h⟩

lemma linear_fibre {X₀ : Set (HSpace n)} {Y : Set (HSpace N)}
    (hX : ProjAlg n X₀) (hY : ProjAlg N Y)
    (e : Fin (n+1) × Fin 2 ≃ Fin (N+1)) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ T : Set (HSpace n), T ⊆ X₀ ∧ ProjAlg n T ∧
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → (projPt z ∈ T ↔ projPt z ∈ X₀ ∧
        projPt (fun h => z (e.symm h).1 * v (e.symm h).2) ∈ Y) := by
  classical
  obtain ⟨A,ha,xa⟩ := hX
  obtain ⟨B,hb,yb⟩ := hY
  let R : Fin (N+1) → MvPolynomial (Fin (n+1)) ℂ := fun i =>
    C (v (e.symm i).2) * X (e.symm i).1
  let recode := eval₂Hom (C : ℂ →+* MvPolynomial (Fin (n+1)) ℂ) R
  let D := A ∪ recode '' B
  have hom : ∀ f ∈ D, ∃ d, f.IsHomogeneous d := by
    rintro f (hf | ⟨b,hb',rfl⟩)
    · exact ha _ hf
    obtain ⟨d,hd⟩ := hb _ hb'
    exact ⟨1*d, hd.eval₂ C R (fun r => isHomogeneous_C _ r)
      (fun i => isHomogeneous_C_mul_X _ _)⟩
  let T := {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ D, eval z f = 0}
  refine ⟨T,?_,⟨D,hom,fun _ => Iff.rfl⟩,?_⟩
  · rintro x ⟨z,hz,rfl,zero⟩
    exact (xa _).mpr ⟨z,hz,rfl,fun p hp => zero p (.inl hp)⟩
  intro z hz
  let w := fun h => z (e.symm h).1 * v (e.symm h).2
  have hw : w ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hv
    intro he
    apply mul_ne_zero hi hr
    simpa only [w,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun he (e (i,r))
  have mat : (eval z).comp recode = eval w := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [recode,RingHom.comp_apply,eval₂Hom_C,eval_C]
    · intro i
      simp only [recode,RingHom.comp_apply,eval₂Hom_X',R,map_mul,eval_C,eval_X,w,mul_comm]
  rw [equations_at (Y := T) hom (fun _ => Iff.rfl) z hz,equations_at ha xa z hz,
    equations_at hb yb w hw]
  constructor
  · intro h
    exact ⟨fun f hf => h _ (.inl hf),fun f hf => by
      rw [← mat,RingHom.comp_apply]
      exact h _ (.inr ⟨f,hf,rfl⟩)⟩
  · rintro ⟨h₁,h₂⟩ f (hf | ⟨g,hg,rfl⟩)
    · exact h₁ f hf
    · exact (DFunLike.congr_fun mat g).trans (h₂ g hg)


/-- A small fibre over every parameter outside one finite set. -/
lemma generic_fibre {X : Set (HSpace n)} {Y : Set (HSpace N)}
    (hX : ProjAlg n X) (hY : SmallSupport N (j+1) Y)
    (e : Fin (n+1) × Fin 2 ≃ Fin (N+1)) (P : C(HSpace N,HSpace 1))
    (hp : ∀ (z : Fin (n+1) → ℂ) (w : Fin 2 → ℂ), z ≠ 0 → w ≠ 0 →
      P (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w) :
    ∃ D : Set (HSpace 1), D.Finite ∧ ∀ v : Fin 2 → ℂ, v ≠ 0 → projPt v ∉ D →
    ∃ T : Set (HSpace n), T ⊆ X ∧ SmallSupport n j T ∧
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → (projPt z ∈ T ↔ projPt z ∈ X ∧
        projPt (fun h => z (e.symm h).1 * v (e.symm h).2) ∈ Y) := by
  obtain ⟨L,D,hd,good⟩ := initial_slice hY P
  refine ⟨D,hd,?_⟩
  intro v hv avoid
  obtain ⟨T,sub,alg,cut⟩ := linear_fibre hX hY.1 e v hv
  let M := fun i b => ∑ a : Fin 2, L i (e (b,a)) * v a
  refine ⟨T,sub,⟨alg,M,?_⟩,cut⟩
  intro z hz mem
  let w := fun h => z (e.symm h).1 * v (e.symm h).2
  have hw : w ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hv
    intro he
    apply mul_ne_zero hi hr
    simpa only [w,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun he (e (i,r))
  have outside : P (projPt w) ∉ D := by rwa [hp z v hz hv]
  obtain ⟨i,hi⟩ := good w hw (((cut z hz).mp mem).2) outside
  refine ⟨i,?_⟩
  rw [← e.sum_comp (fun a => L i a * w a),Fintype.sum_prod_type] at hi
  refine mt (fun h => ?_) hi
  rw [← h]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [M]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [w,Equiv.symm_apply_apply]
  ring


lemma fibre_choice {X : Set (HSpace n)} {Y : Set (HSpace N)}
    (hX : ProjAlg n X) (hY : SmallSupport N (j+1) Y)
    (e : Fin (n+1) × Fin 2 ≃ Fin (N+1))
    (F : C(HSpace N,HSpace n)) (P : C(HSpace N,HSpace 1))
    (points : ∀ y ∈ Y, ∃ (z : Fin (n+1) → ℂ) (w : Fin 2 → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
      projPt (fun h => z (e.symm h).1 * w (e.symm h).2) = y ∧
      projPt z ∈ X ∧ F y = projPt z ∧ P y = projPt w)
    (hp : ∀ (z : Fin (n+1) → ℂ) (w : Fin 2 → ℂ), z ≠ 0 → w ≠ 0 →
      P (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w) :
    ∃ (T : Set (HSpace n)) (l : Fin 2 → ℂ), T ⊆ X ∧ SmallSupport n j T ∧
      ∀ y ∈ Y, F y ∈ X ∧ ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = P y ∧
        ((∑ i, l i * w i) = 0 → F y ∈ T) := by
  obtain ⟨D,hD,fib⟩ := generic_fibre hX hY e P hp
  obtain ⟨a,ha⟩ := avoid_parameter D hD
  let v := ![(1 : ℂ),a]
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨T,sub,sm,cut⟩ := fib v hv ha
  refine ⟨T,![-a,1],sub,sm,?_⟩
  intro y hy
  obtain ⟨z,w,hz,hw,prod,zx,fy,py⟩ := points y hy
  refine ⟨fy.symm ▸ zx,w,hw,py.symm,?_⟩
  intro eq
  have h₁ : w 1 = a * w 0 := by
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,neg_mul] at eq
    linear_combination eq
  have scale : w = w 0 • v := by
    funext i
    fin_cases i
    · simp [v]
    · simpa [v,mul_comm] using h₁
  have nz : w 0 ≠ 0 := fun h => hw (scale.trans (by rw [h,zero_smul]))
  rw [fy,cut z hz]
  refine ⟨zx,?_⟩
  let q := fun h => z (e.symm h).1 * v (e.symm h).2
  have back : projPt (w 0 • q) = y := by
    refine Eq.trans (congrArg projPt ?_) prod
    funext h
    change w 0 * (z (e.symm h).1 * v (e.symm h).2) = _
    rw [mul_left_comm]
    exact congrArg (fun b => z (e.symm h).1 * b) (congrFun scale.symm (e.symm h).2)
  rw [projPt_smul q nz] at back
  exact back.symm ▸ hy

end Geometry

theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

theorem map_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : Chain j E →ₗ[ℚ] V} (h : ∀ σ, L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L = M :=
  LinearMap.ext fun c ↦ on_eq _ _ c fun σ _ ↦ h σ

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem face_pair (σ : Simplex (j+2) E) (i : Fin (j+3)) (k : Fin (j+2)) :
    simplexFace (simplexFace σ (i.succAbove k)) (k.predAbove i) =
    simplexFace (simplexFace σ i) k := by
  apply ContinuousMap.ext
  intro x
  change σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x)) =
    σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succAbove_succAbove_succAbove_predAbove i k)

theorem sign_pair (i : Fin (j+3)) (k : Fin (j+2)) :
    (-1:ℚ) ^ (i.succAbove k).val * (-1:ℚ) ^ (k.predAbove i).val =
      - ((-1:ℚ) ^ i.val * (-1:ℚ) ^ k.val) := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_ge k.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have he : k.castSucc.val + (i.pred (by intro e; rw [e] at h; exact (Fin.not_lt_zero _) h)).val + 1 = i.val + k.val := by
      simp only [Fin.val_castSucc,Fin.val_pred]; omega
    rw [← he,pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    have he : k.succ.val + (i.castPred (by intro e; rw [e] at h; exact (not_lt.mpr h) (Fin.castSucc_lt_last k))).val = i.val + k.val + 1 := by
      simp only [Fin.val_succ,Fin.coe_castPred]; omega
    rw [he,pow_succ]; ring

theorem boundary_boundary (c : Chain (j+2) E) :
    boundary j (boundary (j+1) c) = 0 := by
  suffices h : (boundary (E:=E) j).comp (boundary (j+1)) = 0 from
    DFunLike.congr_fun h c
  apply map_ext
  intro σ
  simp only [LinearMap.comp_apply, boundary_atom, map_sum, map_smul, Finset.smul_sum,
    smul_smul, LinearMap.zero_apply]
  let f := fun p : Fin (j+3) × Fin (j+2) =>
    ((-1:ℚ)^p.1.val * (-1:ℚ)^p.2.val) • (Finsupp.single (simplexFace (simplexFace σ p.1) p.2) (1 : ℚ))
  suffices h : ∑ p, f p = 0 by rw [Fintype.sum_prod_type] at h; exact h
  apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
  · rintro ⟨i,k⟩ _
    simp only [f,face_pair,sign_pair,neg_smul, add_neg_cancel]
  · rintro ⟨i,k⟩ _ _ he
    exact Fin.succAbove_ne i k (congrArg Prod.fst he)
  · rintro ⟨i,k⟩ _
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  · intro p _; exact Finset.mem_univ _


lemma split_faces {M : Type} [AddCommMonoid M] (d : t + p = j)
    (f : Fin (j+2) → M) :
    ∑ i, f i =
      (∑ i : Fin (p+1), f ⟨i.val, by omega⟩) +
      (∑ i : Fin (t+1), f ⟨p+i.val+1, by omega⟩) := by
  let e : Fin (p+1) ⊕ Fin (t+1) → Fin (j+2) :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p+i.val+1, by omega⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (i|i) (a|a) h <;>
        simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
        (try simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]) <;> omega
    · intro i
      by_cases h : i.val ≤ p
      · exact ⟨.inl ⟨i.val, by omega⟩, rfl⟩
      · refine ⟨.inr ⟨i.val-p-1, by omega⟩, Fin.ext ?_⟩
        simp only [e,Sum.elim_inr]
        omega
  rw [← Equiv.sum_comp (Equiv.ofBijective e he) f, Fintype.sum_sum_type]
  rfl

section Cap

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

/-- The two blocks of faces and the common face at the cut. -/
lemma cut_faces
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (d : t+p=j) (s : Simplex (j+1) E) :
    (∀ i : Fin (p+1),
      fr p t d (simplexFace s ⟨i.val, by omega⟩) =
        simplexFace (fr (p+1) t (by omega) s) i.castSucc ∧
      bk p t d (simplexFace s ⟨i.val, by omega⟩) = bk (p+1) t (by omega) s) ∧
    (∀ i : Fin (t+1),
      fr p t d (simplexFace s ⟨p+i.val+1, by omega⟩) = fr p (t+1) (by omega) s ∧
      bk p t d (simplexFace s ⟨p+i.val+1, by omega⟩) =
        simplexFace (bk p (t+1) (by omega) s) i.succ) ∧
    simplexFace (fr (p+1) t (by omega) s) (Fin.last (p+1)) = fr p (t+1) (by omega) s ∧
    simplexFace (bk p (t+1) (by omega) s) 0 = bk (p+1) t (by omega) s := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply ContinuousMap.ext
    intro x
    simp only [hf,hb,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 2
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, apply_ite Fin.val] <;>
    split_ifs <;> omega

/-- Alexander–Whitney on the exact singular chains of the statement. -/
lemma cap_boundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ) (c : Chain (j+1) E) :
    C₀ p t d α (boundary j c) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) c +
        (-1:ℚ)^p • boundary t (C₀ p (t+1) (by omega) α c) := by
  suffices he : (C₀ p t d α).comp (boundary j) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) +
        (-1:ℚ)^p • (boundary t).comp (C₀ p (t+1) (by omega) α) from
    DFunLike.congr_fun he c
  apply map_ext
  intro s
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces hf hb d s
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,boundary_atom,
    map_sum,map_smul,hc,Finset.sum_smul,Finset.smul_sum]
  rw [split_faces d,Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := t+1)]
  simp only [hf',hb',Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    pow_zero,one_smul,pow_succ, mul_neg_one, neg_smul, smul_eq_mul,← smul_smul]
  rw [add_assoc,neg_add_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [(hl i).1,(hl i).2]
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hr i).1,(hr i).2, pow_add, mul_smul,smul_neg,smul_neg]
    congr 2
    exact smul_comm _ _ _

lemma single_in {A : Set E} (s : Simplex j E) (h : ∀ x, s x ∈ A) :
    ChainIn A (Finsupp.single s 1) := by
  intro r hr
  by_cases he : r = s
  · exact he.symm ▸ h
  · simp [Ne.symm he] at hr

lemma linear_in {A : Set G} (L : Chain j E →ₗ[ℚ] Chain t G) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → ChainIn A (L (Finsupp.single s 1))) :
    ChainIn A (L c) := by
  rw [← atom_decomp c,map_sum]
  intro r hr x
  by_contra hx
  apply hr
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,Finsupp.smul_apply]
  have he : (L (Finsupp.single s 1)) r = 0 := by
    by_contra hn
    exact hx (h s (Finsupp.mem_support_iff.mp hs) r hn x)
  rw [he,smul_zero]

lemma cap_in
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c) :
    ChainIn A (C₀ p t d α c) := by
  apply linear_in
  intro s h r hr
  rw [hc,Finsupp.smul_apply] at hr
  apply single_in (bk p t d s) _ r (right_ne_zero_of_smul hr)
  rw [hb]
  exact fun x => hs s h _


lemma cap_zero
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c)
    (hα : ∀ b, ChainIn A b → α b = 0) :
    C₀ p t d α c = 0 := by
  rw [← atom_decomp c,map_sum]
  apply Finset.sum_eq_zero
  intro s h
  rw [map_smul,hc,hα _ (single_in _ ?_),zero_smul,smul_zero]
  rw [hf]
  exact fun x => hs s (Finsupp.mem_support_iff.mp h) _

lemma cap_cycle
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (α : Chain 2 E →ₗ[ℚ] ℚ) {A : Set E}
    (hα : ∀ b, ChainIn A b → α (boundary 2 b) = 0)
    {c : Chain (t+2) E} (hs : ChainIn A c) (z : IsCycle c) :
    IsCycle (C₀ 2 t rfl α c) := by
  cases t with
  | zero => trivial
  | succ t =>
    change boundary t _ = 0
    have e := cap_boundary hf hb hc (show t+2=t+2 from rfl) α c
    change boundary (t+2) c = 0 at z
    rw [z,map_zero,cap_zero hf hc _ _ hs hα, zero_add] at e
    simpa using e.symm

lemma cap_coboundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (β : Chain 1 E →ₗ[ℚ] ℚ) {c : Chain (t+2) E} (z : IsCycle c) :
    boundary t (C₀ 1 (t+1) rfl β c) =
      C₀ 2 t rfl (β.comp (boundary 1)) c := by
  have e := cap_boundary hf hb hc (show t+1=t+1 from rfl) β c
  change boundary (t+1) c = 0 at z
  rw [z,map_zero,pow_one,neg_one_smul,← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e.symm).symm

/-- Cancellation of the twelve oriented facets in the triangular prism. -/
lemma prism_facets (v : (Fin 3 → Fin 3) → (Fin 3 → Fin 2) → ℚ)
    (h : ∀ (f : Fin 4 → Fin 3) (u : Fin 4 → Fin 2),
      ∑ i : Fin 4, (-1:ℚ)^i.val * v (f ∘ i.succAbove) (u ∘ i.succAbove) = 0) :
    v id (fun _ => 1) - v id (fun _ => 0) =
      ∑ i : Fin 3, (-1:ℚ)^i.val *
        (v (i.succAbove ∘ ![0,0,1]) ![0,1,1] - v (i.succAbove ∘ ![0,1,1]) ![0,0,1]) := by
  have h0 := h ![0,0,1,2] ![0,1,1,1]
  have h1 := h ![0,1,1,2] ![0,0,1,1]
  have h2 := h ![0,1,2,2] ![0,0,0,1]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_four] at h0 h1 h2
  let w (a b c : Fin 3) (x y z : Fin 2) := v ![a,b,c] ![x,y,z]
  have expand (f : Fin 3 → Fin 3) (u : Fin 3 → Fin 2) :
      v f u = w (f 0) (f 1) (f 2) (u 0) (u 1) (u 2) := by
    unfold w
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  simp only [expand] at h0 h1 h2 ⊢
  norm_num at h0 h1 h2 ⊢
  linarith!

/-- Pullbacks of a 2-cocycle by maps homotopic just on D differ there by a
coboundary. No continuity of the homotopy over the exceptional set is assumed. -/
lemma local_prism {D : Set E} {P : Set G} (F J : C(E,G))
    (K : C((↥D) × ℝ, G)) (hk : ∀ x t, K (x,t) ∈ P)
    (h0 : ∀ x, K (x,0) = F x.val) (h1 : ∀ x, K (x,1) = J x.val)
    (α : Chain 2 G →ₗ[ℚ] ℚ) (hα : ∀ b, ChainIn P b → α (boundary 2 b) = 0) :
    ∃ β : Chain 1 E →ₗ[ℚ] ℚ, ∀ s : Simplex 2 E, (∀ x, s x ∈ D) →
      α (Finsupp.single (J.comp s) 1) - α (Finsupp.single (F.comp s) 1) =
        β (boundary 1 (Finsupp.single s 1)) := by
  classical
  let T : ∀ {r k : ℕ} (s : Simplex r E), (∀ x, s x ∈ D) →
      (Fin (k+1) → Fin (r+1)) → (Fin (k+1) → Fin 2) → Simplex k G :=
    fun {r k} s hs f u =>
      ⟨fun y => K (⟨s (_root_.stdSimplex.map f y), hs _⟩, (_root_.stdSimplex.map u y).val 1),
        K.continuous.comp (((s.continuous.comp (_root_.stdSimplex.continuous_map f)).subtype_mk _).prodMk
          ((continuous_apply 1).comp (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map u))))⟩
  let val := fun (s : Simplex 1 E) => if hs : ∀ x, s x ∈ D then
      α (Finsupp.single (T s hs ![0,0,1] ![0,1,1]) 1) -
        α (Finsupp.single (T s hs ![0,1,1] ![0,0,1]) 1)
    else 0
  refine ⟨Finsupp.linearCombination ℚ val, ?_⟩
  intro s hs
  let v := fun (f : Fin 3 → Fin 3) (u : Fin 3 → Fin 2) =>
    α (Finsupp.single (T s hs f u) 1)
  have h : ∀ (f : Fin 4 → Fin 3) (u : Fin 4 → Fin 2),
      ∑ i : Fin 4, (-1:ℚ)^i.val * v (f ∘ i.succAbove) (u ∘ i.succAbove) = 0 := by
    intro f u
    have e := hα _ (single_in (T s hs f u) (fun x => hk _ _))
    rw [boundary_atom,map_sum] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    have hface : simplexFace (T s hs f u) i =
        T s hs (f ∘ i.succAbove) (u ∘ i.succAbove) := by
      apply ContinuousMap.ext
      intro x
      simp only [T,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
    rw [hface]
  have top : T s hs id (fun _ => 1) = J.comp s := by
    apply ContinuousMap.ext
    intro x
    have e : (_root_.stdSimplex.map (fun _ : Fin 3 => (1 : Fin 2)) x).val 1 = 1 := by
      simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply,_root_.stdSimplex.sum_eq_one]
    simp only [T,ContinuousMap.coe_mk,ContinuousMap.comp_apply,_root_.stdSimplex.map_id_apply,e,h1]
  have bot : T s hs id (fun _ => 0) = F.comp s := by
    apply ContinuousMap.ext
    intro x
    have e : (_root_.stdSimplex.map (fun _ : Fin 3 => (0 : Fin 2)) x).val 1 = 0 := by
      simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply]
    simp only [T,ContinuousMap.coe_mk,ContinuousMap.comp_apply,_root_.stdSimplex.map_id_apply,e,h0]
  rw [← top,← bot,boundary_atom,map_sum]
  refine (prism_facets v h).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have hi : ∀ x, simplexFace s i x ∈ D := fun x => hs _
  have ef (f : Fin 3 → Fin 2) (u : Fin 3 → Fin 2) :
      T (simplexFace s i) hi f u = T s hs (i.succAbove ∘ f) u := by
    apply ContinuousMap.ext
    intro x
    simp only [T,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
  rw [map_smul,Finsupp.linearCombination_single,one_smul,smul_eq_mul]
  simp only [val,dif_pos hi,ef,v]


theorem project_scale (z : Fin (n+1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    projPt (fun i ↦ c * z i) = projPt z :=
  OMA.R_wp_hodge_conjecture_R2.projPt_smul z hc

lemma projector_continuous {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i).star)).continuousAt
    (normSum_ne_zero' hz)

/-- A linear projection is homotopic to inclusion off its center. Work in
the projector model. A nonzero column provides a local continuous lift. -/
lemma projection_path {D : Set E} (F J : C(E,HSpace n))
    (R : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ)) (hR : ∀ z, R (R z) = R z)
    (h : ∀ x ∈ D, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = F x ∧
      R z ≠ 0 ∧ projPt (R z) = J x) :
    ∃ K : C((↥D) × ℝ, HSpace n), (∀ x a, K (x,a) ∈
      {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x}) ∧
      (∀ x, K (x,0) = F x.val) ∧ ∀ x, K (x,1) = J x.val := by
  classical
  choose z hz hf hn hj using fun x : D => h x.val x.property
  let L := fun (t : ℝ) (w : Fin (n+1) → ℂ) => (1-(t:ℂ)) • w + (t:ℂ) • R w
  have Lne (x : D) (t : ℝ) : L t (z x) ≠ 0 := by
    intro he
    have he' := congrArg R he
    simp only [L,map_add,map_smul,hR,map_zero,← add_smul,sub_add_cancel,one_smul] at he'
    exact hn x he'
  let H := fun y : (↥D) × ℝ => projPt (L y.2 (z y.1))
  have hH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨i,hi⟩ : ∃ i, z y.1 i ≠ 0 := by
      by_contra! he
      exact hz y.1 (funext he)
    let col := fun w : (↥D) × ℝ => fun j => F w.1.val (j,i)
    have hc : Continuous col := continuous_pi fun j =>
      (continuous_apply (j,i)).comp (F.continuous.comp (continuous_subtype_val.comp continuous_fst))
    let a := fun x : D => star (z x i) / (∑ j, z x j * star (z x j))
    have eq (w : (↥D) × ℝ) : col w = a w.1 • z w.1 := by
      funext j
      simp only [col,← hf,projPt,a,Pi.smul_apply,smul_eq_mul]
      ring
    have nc : col y ≠ 0 := by
      rw [eq]
      exact smul_ne_zero (div_ne_zero (star_ne_zero.mpr hi) (normSum_ne_zero' (hz _))) (hz _)
    have fit (w : (↥D) × ℝ) (hw : col w ≠ 0) :
        L w.2 (col w) = a w.1 • L w.2 (z w.1) ∧ a w.1 ≠ 0 := by
      rw [eq] at hw ⊢
      refine ⟨?_,left_ne_zero_of_smul hw⟩
      simp only [L,map_smul,smul_add]
      rw [smul_comm (1-(w.2:ℂ)) (a w.1),smul_comm (w.2:ℂ) (a w.1)]
    have nl : L y.2 (col y) ≠ 0 := by
      rw [(fit y nc).1]
      exact smul_ne_zero (fit y nc).2 (Lne _ _)
    have cl : Continuous (fun w : (↥D) × ℝ => L w.2 (col w)) := by
      have ct : Continuous (fun w : (↥D) × ℝ => (w.2:ℂ)) :=
        Complex.continuous_ofReal.comp continuous_snd
      exact ((continuous_const.sub ct).smul hc).add (ct.smul (R.continuous_of_finiteDimensional.comp hc))
    apply ((projector_continuous nl).comp (f := fun w : (↥D) × ℝ => L w.2 (col w)) cl.continuousAt).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_ne nc] with w hw
    exact (congrArg projPt (fit w hw).1 |>.trans (project_scale _ (fit w hw).2)).symm
  refine ⟨⟨H,hH⟩,fun x t => ⟨_,Lne x t,rfl⟩,?_,?_⟩
  · intro x
    simpa [H,L] using hf x
  · intro x
    simpa [H,L] using hj x


/-- The pullback to a point may be nonzero as a cochain on unnormalized
singular chains. The constant 1-cochain corrects that term. -/
lemma constant_primitive (x : E) (α : Chain 2 E →ₗ[ℚ] ℚ) :
    ∃ K : Chain 1 E →ₗ[ℚ] ℚ, ∀ s : Simplex 2 E,
      K (boundary 1 (Finsupp.single s 1)) =
        α (Finsupp.single ((ContinuousMap.const E x).comp s) 1) := by
  let a := α (Finsupp.single (ContinuousMap.const (BarySimplex 2) x) 1)
  let K := Finsupp.linearCombination ℚ (fun _ : Simplex 1 E => a)
  refine ⟨K,fun s => ?_⟩
  change K (boundary 1 (Finsupp.single s 1)) = a
  rw [boundary_atom,map_sum]
  simp [K,Fin.sum_univ_succ,Finsupp.linearCombination_single]

lemma open_affine (l : Fin (n+1) → ℂ) :
    IsOpen {x : HSpace n | ∃ i, ∑ j, l j * x (j,i) ≠ 0} := by
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_ne_fun
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply (j,i)))
    continuous_const

lemma affine_coord (l z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (∑ j, l j * projPt z (j,i)) =
      ((∑ j, l j * z j) * star (z i)) / (∑ j, z j * star (z j)) := by
  simp only [projPt,Finset.sum_mul,Finset.sum_div,mul_div_assoc',mul_assoc]

lemma affine_iff (l z : Fin (n+1) → ℂ) (hz : z ≠ 0) :
    (∃ i, ∑ j, l j * projPt z (j,i) ≠ 0) ↔ (∑ j, l j * z j) ≠ 0 := by
  constructor
  · rintro ⟨i,hi⟩ h
    exact hi (by rw [affine_coord,h,zero_mul,zero_div])
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    refine ⟨i,?_⟩
    rw [affine_coord]
    exact div_ne_zero (mul_ne_zero h (star_ne_zero.mpr hi)) (normSum_ne_zero' hz)

/-- Contract the affine complement in projective space itself. A linear
form identically zero is permitted and gives an empty complement. -/
lemma chart_primitive (l : Fin (n+1) → ℂ) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (hα : ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
      α (boundary 2 b) = 0) :
    ∃ β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ, ∀ s : Simplex 2 (HSpace n),
      (∀ x, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = s x ∧ (∑ j, l j * z j) ≠ 0) →
      α (Finsupp.single s 1) = β (boundary 1 (Finsupp.single s 1)) := by
  let D := {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ (∑ j, l j * z j) ≠ 0}
  rcases D.eq_empty_or_nonempty with he | ⟨_,u,_,_,hu⟩
  · refine ⟨0,fun s hs => ?_⟩
    have ht : s (_root_.stdSimplex.vertex 0) ∈ D := hs _
    rw [he] at ht
    exact ht.elim
  let A : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ := ∑ j, l j • LinearMap.proj j
  have eA (z) : A z = ∑ j, l j * z j := by
    simp [A,LinearMap.sum_apply]
  have au : A u ≠ 0 := by rwa [eA]
  have un : u ≠ 0 := fun h => au (by rw [h,map_zero])
  let R : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ) := ((A u)⁻¹ • A).smulRight u
  have eR (z) : R z = ((A u)⁻¹ * A z) • u := rfl
  have rr (z) : R (R z) = R z := by
    rw [eR (R z),eR z,map_smul,smul_eq_mul]
    congr 1
    field_simp
  let F := ContinuousMap.id (HSpace n)
  let J := ContinuousMap.const (HSpace n) (projPt u)
  obtain ⟨H,hH,h0,h1⟩ := projection_path (D := D) F J R rr (by
    rintro _ ⟨z,hz,rfl,hl⟩
    have hn : (A u)⁻¹ * A z ≠ 0 := mul_ne_zero (inv_ne_zero au) (by rwa [eA])
    refine ⟨z,hz,rfl,?_,?_⟩
    · rw [eR]
      exact smul_ne_zero hn un
    · rw [eR]
      exact project_scale _ hn)
  obtain ⟨β,hβ⟩ := local_prism F J H hH h0 h1 α hα
  obtain ⟨K,hK⟩ := constant_primitive (projPt u) α
  refine ⟨K-β,fun s hs => ?_⟩
  rw [LinearMap.sub_apply,hK,hβ s hs |>.symm]
  exact (sub_sub_cancel _ _).symm
lemma sub_cycles {a b : Chain j E} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a-b) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at ha
    change boundary j b = 0 at hb
    change boundary j _ = 0
    rw [map_sub,ha,hb,sub_zero]

lemma boundary_cycle (c : Chain (j+1) E) : IsCycle (boundary j c) := by
  cases j with
  | zero => trivial
  | succ j => exact boundary_boundary c


/-- Any class carried arbitrarily close to T is carried on T. We separate
using the sum of all chains in T and the boundaries in X. The representative
thus obtained is automatically a cycle. -/
lemma from_neighborhoods (tame : H3) {X T : Set (HSpace n)}
    (hX : SmoothProj n d X) (sub : T ⊆ X) (alg : ProjAlg n T)
    {c : Chain j (HSpace n)} (zc : IsCycle c)
    (near : ∀ V, IsOpen V → T ⊆ V →
      ∃ a : Chain j (HSpace n), ChainIn (X ∩ V) a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary j b = c-a) :
    ∃ a : Chain j (HSpace n), ChainIn T a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary j b = c-a := by
  let W : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {v | ∃ a : Chain j (HSpace n), ChainIn T a ∧
        ∃ b, ChainIn X b ∧ boundary j b = v-a}
      zero_mem' := ⟨0,chainIn_zero' _,0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
      add_mem' := by
        rintro v w ⟨a,ha,b,hb,eb⟩ ⟨u,hu,f,hf,ef⟩
        refine ⟨a+u,chainIn_add ha hu,b+f,chainIn_add hb hf,?_⟩
        rw [map_add,eb,ef]
        abel
      smul_mem' := by
        rintro q v ⟨a,ha,b,hb,eb⟩
        exact ⟨q • a,scale_in q ha,q • b,scale_in q hb,by rw [map_smul,eb,smul_sub]⟩ }
  have hc : c ∈ W := by
    by_contra hn
    obtain ⟨L,nz,hL⟩ := Submodule.exists_le_ker_of_notMem hn
    have closed (b) (hb : ChainIn X b) : L (boundary j b) = 0 :=
      hL ⟨0,chainIn_zero' _,b,hb,(sub_zero _).symm⟩
    have trivial (a) (ha : ChainIn T a) : L a = 0 :=
      hL ⟨a,ha,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩
    obtain ⟨V,vo,hV,h⟩ := tame n d X hX T sub alg j L closed trivial
    obtain ⟨a,ha,za,b,hb,eb⟩ := near V vo hV
    have eq := closed b hb
    rw [eb,map_sub,h a ha za,sub_zero] at eq
    exact nz eq
  obtain ⟨a,ha,b,hb,eb⟩ := hc
  refine ⟨a,ha,?_,b,hb,eb⟩
  have eq : c-boundary j b = a := by rw [eb,sub_sub_cancel]
  exact eq ▸ sub_cycles zc (boundary_cycle b)

/-- Cutting commutes with taking homologous representatives. -/
lemma cap_filling
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb' : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {A : Set E} (α : Chain 2 E →ₗ[ℚ] ℚ)
    (closed : ∀ b, ChainIn A b → α (boundary 2 b) = 0)
    {u v : Chain (t+2) E} {b : Chain (t+2+1) E} (hb : ChainIn A b)
    (eb : boundary (t+2) b = u-v) :
    ChainIn A (C₀ 2 (t+1) rfl α b) ∧
      boundary t (C₀ 2 (t+1) rfl α b) = C₀ 2 t rfl α u - C₀ 2 t rfl α v := by
  refine ⟨cap_in hb' hc _ α hb,?_⟩
  have eq := cap_boundary hf hb' hc (show t+2=t+2 from rfl) α b
  rw [eb,map_sub,cap_zero hf hc _ _ hb closed,zero_add] at eq
  simpa using eq.symm



/-- Natural cochain pullback along the second projection. The primitive
is only needed over the affine complement in the parameter line. -/
lemma parameter_primitive {Y : Set (HSpace N)} (P : C(HSpace N,HSpace 1))
    (points : ∀ y ∈ Y, ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = P y)
    (l : Fin 2 → ℂ) (α : Chain 2 (HSpace 1) →ₗ[ℚ] ℚ)
    (hα : ∀ c, ChainIn {v | ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = v} c → α (boundary 2 c) = 0) :
    let f := (fun s : Simplex 2 (HSpace N) => P.comp s)
    let β := α.comp (Finsupp.lmapDomain ℚ ℚ f)
    (∀ b, ChainIn Y b → β (boundary 2 b) = 0) ∧
    ∃ K : Chain 1 (HSpace N) →ₗ[ℚ] ℚ,
      ∀ s : Simplex 2 (HSpace N), (∀ t, s t ∈ Y) →
      (∀ t, ∃ i, ∑ j, l j * P (s t) (j,i) ≠ 0) →
      β (Finsupp.single s 1) = K (boundary 1 (Finsupp.single s 1)) := by
  intro f β
  constructor
  · intro b ib
    change α (Finsupp.mapDomain (fun s : Simplex 2 (HSpace N) => P.comp s) (boundary 2 b)) = 0
    rw [← push_boundary]
    apply hα
    apply chainIn_mono _ (push_in P ib)
    rintro _ ⟨y,hy,rfl⟩
    exact points y hy
  obtain ⟨K,hK⟩ := chart_primitive l α hα
  refine ⟨K.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex 1 (HSpace N) => P.comp s)),?_⟩
  intro s inside good
  simp only [β,f,LinearMap.comp_apply,Finsupp.lmapDomain_apply,← push_boundary,
    Finsupp.mapDomain_single]
  apply hK
  intro x
  obtain ⟨w,hw,ew⟩ := points _ (inside x)
  have val := good x
  rw [← ew] at val
  exact ⟨w,hw,ew,(affine_iff l w hw).mp val⟩

/-- Cap a cycle on the total space and project the localized cycle.
The homology filling after localization lives in X. -/
lemma slice_cap (small : H2) (tame : H3)
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {X T : Set (HSpace n)} (hX : SmoothProj n d X) (sub : T ⊆ X)
    (alg : ProjAlg n T)
    {Y : Set (HSpace N)} (F : C(HSpace N,HSpace n)) (P : C(HSpace N,HSpace 1))
    (l : Fin 2 → ℂ)
    (points : ∀ y ∈ Y, F y ∈ X ∧ ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = P y ∧
        ((∑ i, l i * w i) = 0 → F y ∈ T))
    (α : Chain 2 (HSpace 1) →ₗ[ℚ] ℚ)
    (hα : ∀ c, ChainIn {v | ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = v} c → α (boundary 2 c) = 0)
    {a : Chain (t+2) (HSpace N)} (ha : ChainIn Y a) (za : IsCycle a) :
    let β := α.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex 2 (HSpace N) => P.comp s))
    let c := Finsupp.mapDomain (fun s : Simplex t (HSpace N) => F.comp s) (C₀ 2 t rfl β a)
    ∃ v : Chain t (HSpace n), ChainIn T v ∧ IsCycle v ∧
      ∃ b, ChainIn X b ∧ boundary t b = c-v := by
  intro β c
  have covers : ∀ y ∈ Y, ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = P y := by
    intro y hy
    obtain ⟨w,hw,ew,_⟩ := (points y hy).2
    exact ⟨w,hw,ew⟩
  obtain ⟨closed,K,hK⟩ := parameter_primitive P covers l α hα
  have cl : ∀ b, ChainIn Y b → β (boundary 2 b) = 0 := closed
  have zc : IsCycle c := push_cycle F (cap_cycle hf hb hc β cl ha za)
  apply from_neighborhoods tame hX sub alg zc
  intro V vo hv
  let U := P ⁻¹' {x | ∃ i, ∑ j, l j * x (j,i) ≠ 0}
  let W := F ⁻¹' V
  have cover : Y ⊆ U ∪ W := by
    intro y hy
    obtain ⟨_,w,hw,ew,hit⟩ := points y hy
    by_cases zero : (∑ i, l i * w i) = 0
    · exact .inr (hv (hit zero))
    left
    change ∃ i, ∑ j, l j * P y (j,i) ≠ 0
    rw [← ew]
    exact (affine_iff l w hw).mpr zero
  obtain ⟨u,hu,zu,pieces,b,ib,eb⟩ :=
    small _ Y U W ((open_affine l).preimage P.continuous) (vo.preimage F.continuous)
      cover _ a ha za
  let r := C₀ 1 (t+1) rfl K u
  let q := C₀ 2 t rfl β u - boundary t r
  have ir : ChainIn Y r := cap_in hb hc _ _ hu
  have er : boundary t r = C₀ 2 t rfl (K.comp (boundary 1)) u :=
    cap_coboundary hf hb hc K zu
  have iq : ChainIn (Y ∩ W) q := by
    dsimp only [q]
    rw [er]
    refine linear_in (C₀ 2 t rfl β - C₀ 2 t rfl (K.comp (boundary 1))) u ?_
    intro s hs
    rw [LinearMap.sub_apply,hc,hc,LinearMap.comp_apply K (boundary 1),← sub_smul]
    rcases pieces s hs with h | h
    · have good : β (Finsupp.single (fr 2 t rfl s) 1) =
          K (boundary 1 (Finsupp.single (fr 2 t rfl s) 1)) := by
        apply hK
        · rw [hf]
          exact fun x => hu s hs _
        · rw [hf]
          exact fun x => h _
      rw [good,sub_self,zero_smul]
      exact chainIn_zero' _
    · intro z hz
      rw [Finsupp.smul_apply] at hz
      refine single_in _ ?_ z (right_ne_zero_of_smul hz)
      rw [hb]
      exact fun _ => ⟨hu s hs _,h _⟩
  have zq : IsCycle q := sub_cycles (cap_cycle hf hb hc β cl hu zu) (boundary_cycle r)
  obtain ⟨ifill,efill⟩ := cap_filling hf hb hc β cl ib eb
  let g := C₀ 2 (t+1) rfl β b + r
  have ig : ChainIn Y g := chainIn_add ifill ir
  have eg : boundary t g = C₀ 2 t rfl β a - q := by
    dsimp only [g,q]
    rw [map_add,efill]
    abel
  refine ⟨_,chainIn_mono ?_ (push_in F iq),push_cycle F zq,_,
    chainIn_mono ?_ (push_in F ig),?_⟩
  · rintro _ ⟨y,⟨hy,hw⟩,rfl⟩
    exact ⟨(points y hy).1,hw⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (points y hy).1
  · rw [push_boundary,eg,Finsupp.mapDomain_sub]

end Cap

set_option maxHeartbeats 1400000 in
/-- A nonzero product pairing finds a separating cycle on a small fibre. -/
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2.H3 := by
  intro family small tame
  let fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V :=
    fun {V} [_] p t {j} d α => Finsupp.linearCombination ℚ fun s =>
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ)
  have hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ) := by
    intros
    simp only [C₀,Finsupp.linearCombination_single,one_smul]
  intro n d X hX k j lo hi bound c ic sc zc pc start
  by_contra none
  obtain ⟨L,nz,closed,trivialT⟩ := (obstruction_iff (j := j) X c).mp none
  obtain ⟨N,e,Y,F,P,α,u,hy,points,hp,hα,iu,zu,hit⟩ :=
    family n d X hX k j lo hi bound c ic sc zc pc start L closed nz
  obtain ⟨T,l,sub,smallT,test⟩ := fibre_choice hX.1 hy e F P points hp
  obtain ⟨v,iv,zv,b,ib,eb⟩ :=
    slice_cap small tame hf hb hc hX sub smallT.1 F P l test α hα iu zu
  let β := α.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex 2 (HSpace N) => P.comp s))
  let D := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) (HSpace N) => F.comp s)
  let M := L.comp (D.comp (C₀ 2 (2*k) rfl β))
  have van : M u = 0 := by
    have vanish := closed b ib
    rw [eb,map_sub,trivialT T sub smallT v iv zv,sub_zero] at vanish
    exact vanish
  apply hit
  apply Eq.trans _ van
  apply on_eq
  intro s _
  simp only [M,D,β,LinearMap.comp_apply,Finsupp.linearCombination_single,
    hc,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,map_smul,
    smul_eq_mul,one_mul]
  rfl

end OMA.R_wp_hodge_conjecture_R2_H3_R3
