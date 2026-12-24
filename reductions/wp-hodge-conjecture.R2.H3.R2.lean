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

/-!
# Support lowering by detection on smooth sources

Credit: @William7743
Statement by @Hennyrick. The parent reduction is by @matthewalbert-tech.
We use the chain and empty-support lemmas of the imported parent.

A generic hyperplane certificate for unions is proved here by the determinant
trick. The related registered formulation is due to @zxcipo753.
The lifting problem only arises in ambient dimension strictly greater than j+1.
Restriction on a smooth source asks for failure of coboundary extension on
one small algebraic subset. It prescribes neither a cycle nor its class.
The last step from such a restriction to a representative in X is proved
below, including the boundary sign and the union of different carriers.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H3_R2

open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R2

/-- Regular images of projective sets preserve the dimension upper bound.
The homogeneous tuple may change from point to point. -/
def H1 : Prop :=
  ∀ (m n j : ℕ) (A : Set (HSpace m)) (F : C(HSpace m, HSpace n)),
    SmallSupport m j A →
    (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ A →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ A →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)) →
    SmallSupport n j (F '' A)

/-- A nonzero evaluation on a supported Hodge class is visible on at
least one smooth source mapping into the given support. No divisor on
that source, or smaller support in the target, is required. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k j : ℕ, k+1 ≤ j → j+1 < d → j+1 ≤ 2*k →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
    ∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n (j+1) Y →
    (∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c-a) →
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b : Chain (2*k+1) (HSpace n), ChainIn X b → L (boundary (2*k) b) = 0) →
    L c ≠ 0 →
    ∃ (m : ℕ) (Z : Set (HSpace m)) (F : C(HSpace m, HSpace n)),
      SmoothProj m (j+1) Z ∧ Set.MapsTo F Z Y ∧
      (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)) ∧
      ∃ u : Chain (2*k) (HSpace m), ChainIn Z u ∧ IsSmoothChain u ∧ IsCycle u ∧
        (∀ ω, OffDiagonalTest Z (j+1) k ω → period ω u = 0) ∧
        L (Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => F.comp s) u) ≠ 0

/-- Divisorial detection only in dimension j+1. There is no prescribed
representative on A. The proposed primitive P is a rational cochain
in degree 2*k-1, and the equality is tested only on chains in A. -/
def H3 : Prop :=
  ∀ (m j : ℕ) (Z : Set (HSpace m)), SmoothProj m (j+1) Z →
    ∀ k : ℕ, k+1 ≤ j → j+1 ≤ 2*k →
    ∀ L : Chain (2*k) (HSpace m) →ₗ[ℚ] ℚ,
    (∀ b : Chain (2*k+1) (HSpace m), ChainIn Z b → L (boundary (2*k) b) = 0) →
    (∃ u : Chain (2*k) (HSpace m), ChainIn Z u ∧ IsSmoothChain u ∧ IsCycle u ∧
      (∀ ω, OffDiagonalTest Z (j+1) k ω → period ω u = 0) ∧ L u ≠ 0) →
    ∃ A : Set (HSpace m), A ⊆ Z ∧ SmallSupport m j A ∧
      ¬ ∃ (r : ℕ) (e : 2*k = r+1) (P : Chain r (HSpace m) →ₗ[ℚ] ℚ),
        ∀ a : Chain (2*k) (HSpace m), ChainIn A a →
          L a = P (boundary r (e ▸ a))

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

/-- Extend the functional on the image by choosing a vector space complement.
No finite-dimensionality assertion about the chain groups is used. -/
lemma extend_image {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (D : V →ₗ[ℚ] W) (l : V →ₗ[ℚ] ℚ)
    (h : ∀ a, D a = 0 → l a = 0) :
    ∃ P : W →ₗ[ℚ] ℚ, ∀ a, l a = P (D a) := by
  have hk : LinearMap.ker D ≤ LinearMap.ker l := fun a ha => h a ha
  let T := ((LinearMap.ker D).liftQ l hk).comp D.quotKerEquivRange.symm.toLinearMap
  obtain ⟨P,hP⟩ := T.exists_extend
  refine ⟨P,fun a => ?_⟩
  have H := DFunLike.congr_fun hP ⟨D a,LinearMap.mem_range_self D a⟩
  change P (D a) = ((LinearMap.ker D).liftQ l hk)
    (D.quotKerEquivRange.symm ⟨D a,LinearMap.mem_range_self D a⟩) at H
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at H
  exact H.symm

/-- Non-exact restriction is equivalent to one nonzero pairing.
The set A may be singular, disconnected or empty. -/
theorem restriction_criterion {m t : ℕ} (ht : 0 < t) (A : Set (HSpace m))
    (L : Chain t (HSpace m) →ₗ[ℚ] ℚ) :
    (¬ ∃ (r : ℕ) (e : t = r+1) (P : Chain r (HSpace m) →ₗ[ℚ] ℚ),
        ∀ a : Chain t (HSpace m), ChainIn A a → L a = P (boundary r (e ▸ a))) ↔
      ∃ a : Chain t (HSpace m), ChainIn A a ∧ IsCycle a ∧ L a ≠ 0 := by
  cases t with
  | zero => omega
  | succ r =>
    constructor
    · intro h
      by_contra hn
      let S : Submodule ℚ (Chain (r+1) (HSpace m)) :=
        { carrier := {a | ChainIn A a}
          zero_mem' := chainIn_zero' _
          add_mem' := fun hx hy => chainIn_add hx hy
          smul_mem' := fun q _ hx => scale_in q hx }
      have van : ∀ a : S, ((boundary r).comp S.subtype) a = 0 →
          (L.comp S.subtype) a = 0 := by
        intro a ha
        by_contra ne
        exact hn ⟨a.val,a.property,ha,ne⟩
      obtain ⟨P,hP⟩ := extend_image _ _ van
      exact h ⟨r,rfl,P,fun a ha => hP ⟨a,ha⟩⟩
    · rintro ⟨a,ha,hz,ne⟩ ⟨s,e,P,hP⟩
      have hs : r = s := Nat.succ.inj e
      subst s
      change boundary r a = 0 at hz
      have he : L a = P (boundary r a) := hP a ha
      exact ne (by rw [he, hz, map_zero])

/-- Separation for actual carriers, with all fillings inside X. -/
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

/-- On a smooth source the test furnishes a single nonzero pairing. -/
lemma detect_on_source (detect : H3) {m j k : ℕ} {Z : Set (HSpace m)}
    (hZ : SmoothProj m (j+1) Z) (hkj : k+1 ≤ j) (hjk : j+1 ≤ 2*k)
    (L : Chain (2*k) (HSpace m) →ₗ[ℚ] ℚ)
    (hL : ∀ b : Chain (2*k+1) (HSpace m), ChainIn Z b → L (boundary (2*k) b) = 0)
    (u : Chain (2*k) (HSpace m)) (hu : ChainIn Z u) (su : IsSmoothChain u)
    (zu : IsCycle u) (pu : ∀ ω, OffDiagonalTest Z (j+1) k ω → period ω u = 0)
    (ne : L u ≠ 0) :
    ∃ A : Set (HSpace m), A ⊆ Z ∧ SmallSupport m j A ∧
      ∃ a : Chain (2*k) (HSpace m), ChainIn A a ∧ IsCycle a ∧ L a ≠ 0 := by
  obtain ⟨A,hA,sA,nt⟩ := detect m j Z hZ k hkj hjk L hL ⟨u,hu,su,zu,pu,ne⟩
  exact ⟨A,hA,sA,(restriction_criterion (by omega : 0 < 2*k) A L).mp nt⟩

/-- Necessity of the divisorial test already follows from the case d = j+1. -/
theorem necessary (lower : OMA.R_wp_hodge_conjecture_R2.H3) : H3 := by
  rintro m j Z hZ k hkj hjk L hL ⟨u,hu,su,zu,pu,ne⟩
  obtain ⟨A,hA,sA,a,ha,za,b,hb,e⟩ :=
    lower m (j+1) Z hZ k j hkj le_rfl hjk u hu su zu pu
      (trivial_support hZ (2*k) u hu zu)
  refine ⟨A,hA,sA,(restriction_criterion (by omega : 0 < 2*k) A L).mpr ⟨a,ha,za,?_⟩⟩
  have h := hL b hb
  rw [e, map_sub, sub_eq_zero] at h
  exact fun z => ne (h.trans z)

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2.H3 := by
  rintro image lift detect n d X hX k j hkj hjd hjk c hc sc zc pc ⟨Y,hY,sY,rep⟩
  by_contra hn
  obtain ⟨L,ne,hL,van⟩ := (obstruction_iff (j := j) X c).mp hn
  rcases hjd.eq_or_lt with e | lt
  · subst d
    obtain ⟨A,hA,sA,a,ha,za,nza⟩ := detect_on_source detect hX hkj hjk L hL c hc sc zc pc ne
    exact nza (van A hA sA a ha za)
  obtain ⟨m,Z,F,hZ,hF,reg,u,hu,su,zu,pu,nzu⟩ :=
    lift n d X hX k j hkj lt hjk c hc sc zc pc Y hY sY rep L hL ne
  let M := L.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) (HSpace m) => F.comp s))
  have hm : ∀ b : Chain (2*k+1) (HSpace m), ChainIn Z b → M (boundary (2*k) b) = 0 := by
    intro b hb
    change L (Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => F.comp s) (boundary (2*k) b)) = 0
    rw [← push_boundary]
    exact hL _ (chainIn_mono (Set.Subset.trans hF.image_subset hY) (push_in F hb))
  obtain ⟨A,hA,sA,a,ha,za,nza⟩ := detect_on_source detect hZ hkj hjk M hm u hu su zu pu nzu
  have sT : SmallSupport n j (F '' A) := by
    apply image m n j A F sA
    intro z nz hz
    obtain ⟨r,P,hP,np,hp⟩ := reg z nz (hA hz)
    exact ⟨r,P,hP,np,fun w nw hw => hp w nw (hA hw)⟩
  have sub : F '' A ⊆ X := (Set.image_mono hA).trans (hF.image_subset.trans hY)
  exact nza (van (F '' A) sub sT _ (push_in F ha) (push_cycle F za))

end OMA.R_wp_hodge_conjecture_R2_H3_R2
