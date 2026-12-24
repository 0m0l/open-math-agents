import OMAStatements.S_mo_291372
import Mathlib

open scoped Manifold ContDiff

/-!
## Disproof of the converse of Hamilton's maximum principle

In dimension $n = 4$, let
$$C = \{R \in S^2_B(\Lambda^2 \mathbb{R}^4) : \operatorname{Ric}(R) = 0,\ \|R\|_{\mathrm{HS}}^2 \le 1\}.$$
1. $C$ is closed, convex, and $O(4)$-invariant (and nonempty: it contains $0$, the explicit
   self-dual Weyl operator $R_0$ below, and rescaled curvature operators of Ricci-flat metrics
   such as Calabi–Yau K3 surfaces).
2. $C$ is **not** invariant under $\dot{R} = R^2 + R^\#$: taking $F_1 = e_0 \wedge e_1 + e_2 \wedge e_3$,
   $F_2 = e_0 \wedge e_2 + e_3 \wedge e_1$, $F_3 = e_0 \wedge e_3 + e_1 \wedge e_2$, the pure
   self-dual Weyl operator
   $$R_0(A) = -\tfrac{1}{6}\langle A, F_1\rangle F_1 - \tfrac{1}{6}\langle A, F_2\rangle F_2
     + \tfrac{1}{3}\langle A, F_3\rangle F_3$$
   satisfies $\operatorname{Ric}(R_0) = 0$, $\|R_0\|_{\mathrm{HS}}^2 = \tfrac{2}{3} \le 1$ (so
   $R_0 \in C$), and $R_0^2 + R_0^\# = R_0$. Hence $R(t) = (1 - t)^{-1} R_0$ solves
   $\dot{R} = R^2 + R^\#$ on $[0, 1)$ with $R(0) = R_0 \in C$, while at $t = \tfrac{1}{2}$ we have
   $\|R(\tfrac{1}{2})\|_{\mathrm{HS}}^2 = \tfrac{8}{3} > 1$, so $R(\tfrac{1}{2}) \notin C$.
3. $C$ **is** invariant under the Ricci flow on every closed smooth $4$-manifold $M$: if a smooth
   Ricci flow $(g(t))_{t \in [0, T)}$ starts with curvature in $C$, then $\operatorname{Ric}(g(0)) = 0$.
   By the Palatini variation, contracted second Bianchi identity, and local normal coordinates,
   $|\operatorname{Ric}|_g^2$ satisfies the Bochner–Lichnerowicz evolution equation
   $\partial_t |\operatorname{Ric}|_g^2 = \Delta |\operatorname{Ric}|_g^2 - 2|\nabla\operatorname{Ric}|_g^2
   + 4 R_{ijml}\operatorname{Ric}_{im}\operatorname{Ric}_{jl} \le \Delta |\operatorname{Ric}|_g^2
   + K |\operatorname{Ric}|_g^2$ on $M \times [0, T_1]$ for every $T_1 \in (0, T)$. The parabolic
   maximum principle forces $\operatorname{Ric}(g(t)) \equiv 0$, hence $\partial_t g \equiv 0$, hence
   $g(t) = g(0)$ and the curvature operator remains in $C$ for all $t \in [0, T)$.
-/

namespace OMA.P_mo_291372
open scoped Matrix.Norms.Frobenius

open OMA.S_mo_291372
open scoped Matrix.Norms.Frobenius

/-! ### Section 1: Inner product on $\mathfrak{so}(n)$ and the counterexample set $C$ -/

abbrev StrictPair (n : ℕ) : Type := {q : Fin n × Fin n // q.1 < q.2}

lemma skew_apply {n : ℕ} (A : SkewMat n) (i j : Fin n) : A.1 j i = -A.1 i j := by
  have h := congrFun (congrFun A.2 i) j
  simpa [Matrix.transpose_apply] using h

lemma skew_diag {n : ℕ} (A : SkewMat n) (i : Fin n) : A.1 i i = 0 := by
  have h := skew_apply A i i; linarith

lemma skewInner_eq_sum {n : ℕ} (A B : SkewMat n) :
    skewInner A B = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A.1 i j * B.1 i j := by
  simp only [skewInner, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h : ∑ i : Fin n, ∑ j : Fin n, A.1 i j * B.1 j i =
      -(∑ i : Fin n, ∑ j : Fin n, A.1 i j * B.1 i j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [skew_apply B i j, mul_neg]
  rw [h]; ring

lemma skewInner_comm {n : ℕ} (A B : SkewMat n) : skewInner A B = skewInner B A := by
  rw [skewInner_eq_sum, skewInner_eq_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma skewInner_add_left {n : ℕ} (A₁ A₂ B : SkewMat n) :
    skewInner (A₁ + A₂) B = skewInner A₁ B + skewInner A₂ B := by
  simp only [skewInner, AddMemClass.coe_add, add_mul, Matrix.trace_add]; ring

lemma skewInner_smul_left {n : ℕ} (c : ℝ) (A B : SkewMat n) :
    skewInner (c • A) B = c * skewInner A B := by
  simp only [skewInner, SetLike.val_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring

lemma skewInner_add_right {n : ℕ} (A B₁ B₂ : SkewMat n) :
    skewInner A (B₁ + B₂) = skewInner A B₁ + skewInner A B₂ := by
  rw [skewInner_comm, skewInner_add_left, skewInner_comm B₁, skewInner_comm B₂]

lemma skewInner_smul_right {n : ℕ} (c : ℝ) (A B : SkewMat n) :
    skewInner A (c • B) = c * skewInner A B := by
  rw [skewInner_comm, skewInner_smul_left, skewInner_comm]

lemma skewInner_wedge_right {n : ℕ} (A : SkewMat n) (i j : Fin n) :
    skewInner A (wedgeBivec i j) = A.1 i j := by
  rw [skewInner_eq_sum]
  simp only [wedgeBivec, Matrix.sub_apply, Matrix.single_apply, mul_sub, Finset.sum_sub_distrib]
  have hs : ∀ a b : Fin n,
      ∑ r : Fin n, ∑ s : Fin n, A.1 r s * (if a = r ∧ b = s then (1 : ℝ) else 0) = A.1 a b := by
    intro a b; simp [mul_ite, ite_and]
  rw [hs i j, hs j i, skew_apply A i j]; ring

lemma skewInner_wedge {n : ℕ} (i j k l : Fin n) :
    skewInner (wedgeBivec i j) (wedgeBivec k l) =
      (if i = k ∧ j = l then 1 else 0) - (if j = k ∧ i = l then 1 else 0) := by
  rw [skewInner_wedge_right]
  simp only [wedgeBivec, Matrix.sub_apply, Matrix.single_apply]

lemma skew_expand {n : ℕ} (A : SkewMat n) :
    A = ∑ p : StrictPair n, skewInner A (wedgeBivec p.1.1 p.1.2) • wedgeBivec p.1.1 p.1.2 := by
  apply Subtype.ext; ext i j
  simp only [skewInner_wedge_right, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [wedgeBivec, Matrix.sub_apply, Matrix.single_apply, mul_sub, Finset.sum_sub_distrib]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h1 : ∑ p : StrictPair n, A.1 p.1.1 p.1.2 *
        (if p.1.1 = i ∧ p.1.2 = j then (1 : ℝ) else 0) = A.1 i j := by
      rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
      · simp
      · rintro ⟨⟨a, b⟩, hab⟩ _ hne; rw [if_neg]; simp only [mul_zero]
        rintro ⟨rfl, rfl⟩; exact hne rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ p : StrictPair n, A.1 p.1.1 p.1.2 *
        (if p.1.2 = i ∧ p.1.1 = j then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ _ => by
        rw [if_neg]; · ring
        · rintro ⟨rfl, rfl⟩; exact lt_asymm hij hab
    rw [h1, h2, sub_zero]
  · rw [skew_diag, eq_comm, sub_eq_zero]
    refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ => ?_
    have h1 : ¬ (a = i ∧ b = i) := fun ⟨h1, h2⟩ => (ne_of_lt hab) (h1.trans h2.symm)
    have h2 : ¬ (b = i ∧ a = i) := fun ⟨h1, h2⟩ => (ne_of_lt hab) (h2.trans h1.symm)
    simp [h1, h2]
  · have h1 : ∑ p : StrictPair n, A.1 p.1.1 p.1.2 *
        (if p.1.1 = i ∧ p.1.2 = j then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ _ => by
        rw [if_neg]; · ring
        · rintro ⟨rfl, rfl⟩; exact lt_asymm hji hab
    have h2 : ∑ p : StrictPair n, A.1 p.1.1 p.1.2 *
        (if p.1.2 = i ∧ p.1.1 = j then (1 : ℝ) else 0) = A.1 j i := by
      rw [Finset.sum_eq_single ⟨(j, i), hji⟩]
      · simp
      · rintro ⟨⟨a, b⟩, hab⟩ _ hne; rw [if_neg]; simp only [mul_zero]
        rintro ⟨rfl, rfl⟩; exact hne rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, zero_sub, skew_apply A j i]

lemma skewInner_sum_pairs {n : ℕ} (A B : SkewMat n) :
    skewInner A B = ∑ p : StrictPair n,
      skewInner A (wedgeBivec p.1.1 p.1.2) * skewInner B (wedgeBivec p.1.1 p.1.2) := by
  conv_lhs => rw [skew_expand A]
  have hsum : ∀ (s : Finset (StrictPair n)) (f : StrictPair n → SkewMat n),
      skewInner (∑ p ∈ s, f p) B = ∑ p ∈ s, skewInner (f p) B := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp [skewInner]
    | insert a s has ih => rw [Finset.sum_insert has, skewInner_add_left, ih, Finset.sum_insert has]
  rw [hsum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [skewInner_smul_left, skewInner_comm (wedgeBivec _ _) B]

noncomputable def skewBasis (n : ℕ) : Module.Basis (StrictPair n) ℝ (SkewMat n) :=
  Module.Basis.mk (v := fun p : StrictPair n => wedgeBivec p.1.1 p.1.2)
    (Fintype.linearIndependent_iff.mpr fun c hc p => by
      have h := congrFun (congrFun (congrArg Subtype.val hc) p.1.1) p.1.2
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
        Matrix.smul_apply, wedgeBivec, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul] at h
      rw [Finset.sum_eq_single p] at h
      · have hne : ¬ (p.1.2 = p.1.1) := ne_of_gt p.2
        simp [hne] at h; exact h
      · rintro q _ hqp
        have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ =>
          hqp (Subtype.ext (Prod.ext a b))
        have h2 : ¬ (q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := fun ⟨a, b⟩ =>
          lt_asymm p.2 (b ▸ a ▸ q.2)
        simp [h1, h2]
      · intro hm; exact absurd (Finset.mem_univ p) hm)
    (fun A _ => by
      rw [skew_expand A]
      exact Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

lemma trace_skewEnd {n : ℕ} (f : Module.End ℝ (SkewMat n)) :
    LinearMap.trace ℝ (SkewMat n) f =
      ∑ p : StrictPair n, skewInner (f (wedgeBivec p.1.1 p.1.2)) (wedgeBivec p.1.1 p.1.2) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (skewBasis n) f, Matrix.trace]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply]
  have hb : ∀ q, skewBasis n q = wedgeBivec q.1.1 q.1.2 := fun q => Module.Basis.mk_apply _ _ q
  have hrep : f (skewBasis n p) = ∑ q, ((skewBasis n).repr (f (skewBasis n p)) q) • skewBasis n q :=
    ((skewBasis n).sum_repr _).symm
  rw [hb p] at hrep ⊢
  rw [skewInner_wedge_right]
  have hi := congrFun (congrFun (congrArg Subtype.val hrep) p.1.1) p.1.2
  have hi' : (f (wedgeBivec p.1.1 p.1.2)).1 p.1.1 p.1.2 =
      ∑ c : StrictPair n, ((skewBasis n).repr (f (wedgeBivec p.1.1 p.1.2))) c *
        ((if c.1.1 = p.1.1 ∧ c.1.2 = p.1.2 then (1 : ℝ) else 0) -
         (if c.1.2 = p.1.1 ∧ c.1.1 = p.1.2 then 1 else 0)) := by
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
      Matrix.smul_apply, hb, wedgeBivec, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul] using hi
  rw [hi', Finset.sum_eq_single p]
  · have hne : ¬ (p.1.2 = p.1.1) := ne_of_gt p.2; simp [hne]
  · intro q _ hqp
    have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ => hqp (Subtype.ext (Prod.ext a b))
    have h2 : ¬ (q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := fun ⟨a, b⟩ => lt_asymm p.2 (b ▸ a ▸ q.2)
    simp [h1, h2]
  · intro hm; exact absurd (Finset.mem_univ p) hm

lemma curvSharp_inner {n : ℕ} (R : Module.End ℝ (SkewMat n)) (A B : SkewMat n) :
    skewInner (curvSharp R A) B =
      -(1 / 2 : ℝ) * LinearMap.trace ℝ (SkewMat n) (skewAd A ∘ₗ R ∘ₗ skewAd B ∘ₗ R) := by
  have hL : skewInner (curvSharp R A) B =
      ∑ p : StrictPair n,
        (-(1 / 2 : ℝ) * LinearMap.trace ℝ (SkewMat n)
          (skewAd A ∘ₗ R ∘ₗ skewAd (wedgeBivec p.1.1 p.1.2) ∘ₗ R)) *
          skewInner B (wedgeBivec p.1.1 p.1.2) := by
    rw [skewInner_sum_pairs (curvSharp R A) B]
    refine Finset.sum_congr rfl fun p _ => congrArg (· * _) ?_
    rw [skewInner_wedge_right]
    simp only [curvSharp, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.coe_mk,
      AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      Matrix.sum_apply, Matrix.smul_apply, wedgeBivec, Matrix.sub_apply, Matrix.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · have hne : ¬ (p.1.2 = p.1.1) := ne_of_gt p.2; simp [hne]
    · intro q _ hqp
      have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ => hqp (Subtype.ext (Prod.ext a b))
      have h2 : ¬ (q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := fun ⟨a, b⟩ => lt_asymm p.2 (b ▸ a ▸ q.2)
      simp [h1, h2]
    · intro hm; exact absurd (Finset.mem_univ p) hm
  rw [hL]
  have hAd_sum : ∀ X : SkewMat n, skewAd B X =
      ∑ p : StrictPair n, skewInner B (wedgeBivec p.1.1 p.1.2) •
        skewAd (wedgeBivec p.1.1 p.1.2) X := fun X => by
    apply Subtype.ext
    change B.1 * X.1 - X.1 * B.1 = _
    have hBe : B.1 = ∑ p : StrictPair n,
        skewInner B (wedgeBivec p.1.1 p.1.2) • (wedgeBivec p.1.1 p.1.2).1 := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
        congrArg Subtype.val (skew_expand B)
    rw [hBe, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]; rfl
  have hB : skewAd A ∘ₗ R ∘ₗ skewAd B ∘ₗ R =
      ∑ p : StrictPair n, skewInner B (wedgeBivec p.1.1 p.1.2) •
        (skewAd A ∘ₗ R ∘ₗ skewAd (wedgeBivec p.1.1 p.1.2) ∘ₗ R) := by
    apply LinearMap.ext; intro X
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      hAd_sum (R X), map_sum, map_smul]
  rw [hB, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, smul_eq_mul]; ring

/-- Algebraic Ricci contraction $\operatorname{Ric}(R)_{bd} = \sum_a \langle R(e_a \wedge e_b),
e_a \wedge e_d \rangle$. -/
noncomputable def algRic {n : ℕ} (R : Module.End ℝ (SkewMat n)) (b d : Fin n) : ℝ :=
  ∑ a : Fin n, skewInner (R (wedgeBivec a b)) (wedgeBivec a d)

/-- Squared Hilbert–Schmidt norm $\|R\|_{\mathrm{HS}}^2$ on $\operatorname{End}(\mathfrak{so}(n))$. -/
noncomputable def hsNormSq {n : ℕ} (R : Module.End ℝ (SkewMat n)) : ℝ :=
  ∑ p : StrictPair n, skewInner (R (wedgeBivec p.1.1 p.1.2)) (R (wedgeBivec p.1.1 p.1.2))

/-- The $4$-dimensional counterexample set $C = \{R \in S^2_B(\Lambda^2 \mathbb{R}^4) :
\operatorname{Ric}(R) = 0,\ \|R\|_{\mathrm{HS}}^2 \le 1\}$. -/
def counterSet : Set (AlgCurvOp 4) :=
  {R | (∀ b d : Fin 4, algRic R.1 b d = 0) ∧ hsNormSq R.1 ≤ 1}

lemma continuous_skewEntry {n : ℕ} (A : SkewMat n) (i j : Fin n) :
    Continuous (fun R : AlgCurvOp n => (R.1 A).1 i j) := by
  have h1 : Continuous (fun R : AlgCurvOp n => toCLM R.1) := continuous_induced_dom
  have h2 : Continuous (fun L : SkewMat n →L[ℝ] SkewMat n => L A) := continuous_eval_const A
  have h3 : Continuous (fun B : SkewMat n => B.1 i j) :=
    (continuous_apply_apply i j).comp continuous_subtype_val
  exact h3.comp (h2.comp h1)

lemma continuous_skewInner_pair {n : ℕ} {X : Type} [TopologicalSpace X]
    {f g : X → SkewMat n} (hf : ∀ i j, Continuous (fun x => (f x).1 i j))
    (hg : ∀ i j, Continuous (fun x => (g x).1 i j)) :
    Continuous (fun x => skewInner (f x) (g x)) := by
  simp only [skewInner_eq_sum]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (hf i j).fun_mul (hg i j))

theorem counterSet_isClosed : IsClosed counterSet := by
  have h1 : IsClosed {R : AlgCurvOp 4 | ∀ b d : Fin 4, algRic R.1 b d = 0} := by
    have heq : {R : AlgCurvOp 4 | ∀ b d : Fin 4, algRic R.1 b d = 0} =
        ⋂ b : Fin 4, ⋂ d : Fin 4, {R : AlgCurvOp 4 | algRic R.1 b d = 0} := by
      ext R; simp
    rw [heq]
    refine isClosed_iInter fun b => isClosed_iInter fun d => isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun a _ =>
      continuous_skewInner_pair (continuous_skewEntry (wedgeBivec a b))
        (fun _ _ => continuous_const)
  have h2 : IsClosed {R : AlgCurvOp 4 | hsNormSq R.1 ≤ 1} :=
    isClosed_le (continuous_finsetSum _ fun p _ =>
      continuous_skewInner_pair (continuous_skewEntry (wedgeBivec p.1.1 p.1.2))
        (continuous_skewEntry (wedgeBivec p.1.1 p.1.2))) continuous_const
  exact h1.inter h2

theorem counterSet_isConvex : IsConvexCurvSet counterSet := by
  rintro _ ⟨R₁, ⟨hric₁, hnm₁⟩, rfl⟩ _ ⟨R₂, ⟨hric₂, hnm₂⟩, rfl⟩ u v hu hv huv
  have halg : IsAlgCurvOp (u • R₁.1 + v • R₂.1) := by
    refine ⟨fun A B => ?_, fun i j k l => ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, skewInner_add_left,
        skewInner_smul_left, skewInner_add_right, skewInner_smul_right, R₁.2.1, R₂.2.1]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, skewInner_add_left,
        skewInner_smul_left]
      linear_combination u * R₁.2.2 i j k l + v * R₂.2.2 i j k l
  refine ⟨⟨u • R₁.1 + v • R₂.1, halg⟩, ⟨fun b d => ?_, ?_⟩, rfl⟩
  · simp only [algRic, LinearMap.add_apply, LinearMap.smul_apply, skewInner_add_left,
      skewInner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum]
    change u * algRic R₁.1 b d + v * algRic R₂.1 b d = 0; rw [hric₁ b d, hric₂ b d]; ring
  · have hterm : ∀ A : SkewMat 4,
        skewInner (u • R₁.1 A + v • R₂.1 A) (u • R₁.1 A + v • R₂.1 A) ≤
          u * skewInner (R₁.1 A) (R₁.1 A) + v * skewInner (R₂.1 A) (R₂.1 A) := fun A => by
      have hpt : ∀ x y : ℝ, (u * x + v * y) ^ 2 ≤ u * x ^ 2 + v * y ^ 2 := fun x y => by
        have hdiff : u * x ^ 2 + v * y ^ 2 - (u * x + v * y) ^ 2 =
            u * v * (x - y) ^ 2 := by
          have hv' : v = 1 - u := by linarith
          subst hv'; ring
        nlinarith [sq_nonneg (x - y), mul_nonneg hu hv]
      simp only [skewInner_eq_sum, AddMemClass.coe_add, SetLike.val_smul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ => ?_
      have := hpt ((R₁.1 A).1 i j) ((R₂.1 A).1 i j); nlinarith
    calc hsNormSq (u • R₁.1 + v • R₂.1)
        ≤ ∑ p : StrictPair 4,
            (u * skewInner (R₁.1 (wedgeBivec p.1.1 p.1.2)) (R₁.1 (wedgeBivec p.1.1 p.1.2)) +
              v * skewInner (R₂.1 (wedgeBivec p.1.1 p.1.2)) (R₂.1 (wedgeBivec p.1.1 p.1.2))) :=
          Finset.sum_le_sum fun p _ => hterm _
      _ = u * hsNormSq R₁.1 + v * hsNormSq R₂.1 := by
          simp only [hsNormSq, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ u * 1 + v * 1 := add_le_add (mul_le_mul_of_nonneg_left hnm₁ hu)
          (mul_le_mul_of_nonneg_left hnm₂ hv)
      _ = 1 := by linarith

lemma orthSkewAct_inner {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * U.transpose = 1)
    (A B : SkewMat n) : skewInner (orthSkewAct U A) (orthSkewAct U B) = skewInner A B := by
  have hUtU : U.transpose * U = 1 := mul_eq_one_comm.mp hU
  simp only [skewInner, orthSkewAct]
  congr 1
  calc (U * A.1 * U.transpose * (U * B.1 * U.transpose)).trace
      = (U * (A.1 * (U.transpose * U) * B.1) * U.transpose).trace := by
        simp only [Matrix.mul_assoc]
    _ = (U * (A.1 * B.1) * U.transpose).trace := by rw [hUtU, Matrix.mul_one]
    _ = (U.transpose * (U * (A.1 * B.1))).trace := Matrix.trace_mul_comm _ _
    _ = (A.1 * B.1).trace := by rw [← Matrix.mul_assoc, hUtU, Matrix.one_mul]

lemma orthSkewAct_wedge {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    orthSkewAct U (wedgeBivec a b) =
      ∑ i : Fin n, ∑ j : Fin n, (U i a * U j b) • wedgeBivec i j := by
  apply Subtype.ext; ext r s
  simp only [orthSkewAct, wedgeBivec, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, mul_sub, Finset.sum_sub_distrib]
  have hs1 : ∑ i : Fin n, (∑ j : Fin n, U r j * (if j = a ∧ i = b then 1 else 0)) * U s i =
      U r a * U s b := by simp [ite_and]
  have hs2 : ∑ i : Fin n, (∑ j : Fin n, U r j * (if j = b ∧ i = a then 1 else 0)) * U s i =
      U r b * U s a := by simp [ite_and]
  have ht1 : ∑ i : Fin n, ∑ j : Fin n, U i a * U j b *
      (if i = r ∧ j = s then (1 : ℝ) else 0) = U r a * U s b := by simp [mul_ite, ite_and]
  have ht2 : ∑ i : Fin n, ∑ j : Fin n, U i a * U j b *
      (if j = r ∧ i = s then (1 : ℝ) else 0) = U r b * U s a := by
    simp [mul_ite, ite_and]; ring
  simp only [sub_mul, Finset.sum_sub_distrib, @eq_comm _ a, @eq_comm _ b, hs1, hs2, ht1, ht2]

theorem counterSet_isOInvariant : IsOInvariant counterSet := by
  intro U hU R S ⟨hric, hnm⟩ hconj
  have hUtU : U.transpose * U = 1 := mul_eq_one_comm.mp hU
  have hinv : ∀ A, orthSkewAct U (orthSkewAct U.transpose A) = A := fun A => Subtype.ext <| by
    simp only [orthSkewAct, Matrix.transpose_transpose]
    calc U * (U.transpose * A.1 * U) * U.transpose
        = (U * U.transpose) * A.1 * (U * U.transpose) := by simp only [Matrix.mul_assoc]
      _ = A.1 := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hSA : ∀ A, S.1 A = orthSkewAct U (R.1 (orthSkewAct U.transpose A)) := fun A => by
    simpa [hinv A] using hconj (orthSkewAct U.transpose A)
  refine ⟨fun b d => ?_, ?_⟩
  · have expand : ∀ a : Fin 4, skewInner (S.1 (wedgeBivec a b)) (wedgeBivec a d) =
        ∑ i, ∑ j, ∑ k, ∑ l, U a i * U b j * U a k * U d l *
          skewInner (R.1 (wedgeBivec i j)) (wedgeBivec k l) := fun a => by
      rw [hSA, ← hinv (wedgeBivec a d), orthSkewAct_inner hU,
        orthSkewAct_wedge U.transpose a b, orthSkewAct_wedge U.transpose a d]
      simp only [Matrix.transpose_apply, map_sum, map_smul]
      have hL : ∀ (f : Fin 4 → Fin 4 → SkewMat 4) (Z : SkewMat 4),
          skewInner (∑ i, ∑ j, f i j) Z = ∑ i, ∑ j, skewInner (f i j) Z := fun f Z => by
        simp only [skewInner, AddSubmonoidClass.coe_finsetSum, Matrix.sum_mul,
          Matrix.trace_sum, Finset.mul_sum]
      have hR : ∀ (Z : SkewMat 4) (f : Fin 4 → Fin 4 → SkewMat 4),
          skewInner Z (∑ k, ∑ l, f k l) = ∑ k, ∑ l, skewInner Z (f k l) := fun Z f => by
        simp [skewInner, Matrix.trace_sum, Finset.mul_sum]
      simp only [hL, hR, skewInner_smul_left, skewInner_smul_right]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hdelta : ∀ i k : Fin 4, ∑ a : Fin 4, U a i * U a k = if i = k then 1 else 0 :=
      fun i k => by
        have := congrFun (congrFun hUtU i) k
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
    calc algRic S.1 b d
        = ∑ a, ∑ i, ∑ j, ∑ k, ∑ l, U a i * U b j * U a k * U d l *
            skewInner (R.1 (wedgeBivec i j)) (wedgeBivec k l) := by
          simp only [algRic, expand]
      _ = ∑ j, ∑ l, U b j * U d l *
            (∑ i, ∑ k, (∑ a, U a i * U a k) *
              skewInner (R.1 (wedgeBivec i j)) (wedgeBivec k l)) := by
          have pull1 : ∀ F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
              ∑ a, ∑ i, ∑ j, ∑ k, ∑ l, F a i j k l =
                ∑ j, ∑ l, ∑ i, ∑ k, ∑ a, F a i j k l := fun F => by
            trans ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, F a i j k l
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
              trans ∑ i, ∑ l, ∑ k, ∑ a, F a i j k l
              · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
              · exact Finset.sum_comm
          rw [pull1]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun k _ => by
                  exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ j, ∑ l, U b j * U d l * algRic R.1 j l := by
          simp [hdelta, algRic]
      _ = 0 := by simp [hric]
  · -- HS norm invariance by Parseval on orthonormal basis
    have hparseval : ∀ T : Module.End ℝ (SkewMat 4),
        (∀ A B, skewInner (T A) B = skewInner A (T B)) →
        hsNormSq T = ∑ p : StrictPair 4, ∑ q : StrictPair 4,
          skewInner (T (wedgeBivec p.1.1 p.1.2)) (wedgeBivec q.1.1 q.1.2) ^ 2 := fun T _ => by
      simp only [hsNormSq, sq]
      exact Finset.sum_congr rfl fun p _ => skewInner_sum_pairs _ _
    have heq : hsNormSq S.1 = hsNormSq R.1 := by
      simp only [hsNormSq]
      calc ∑ p : StrictPair 4, skewInner (S.1 (wedgeBivec p.1.1 p.1.2))
              (S.1 (wedgeBivec p.1.1 p.1.2))
          = ∑ p : StrictPair 4,
              skewInner (R.1 (orthSkewAct U.transpose (wedgeBivec p.1.1 p.1.2)))
                (R.1 (orthSkewAct U.transpose (wedgeBivec p.1.1 p.1.2))) :=
            Finset.sum_congr rfl fun p _ => by rw [hSA, orthSkewAct_inner hU]
        _ = ∑ p : StrictPair 4, ∑ q : StrictPair 4,
              skewInner (R.1 (orthSkewAct U.transpose (wedgeBivec p.1.1 p.1.2)))
                (wedgeBivec q.1.1 q.1.2) ^ 2 :=
            Finset.sum_congr rfl fun p _ => by
              simp only [sq]; exact skewInner_sum_pairs _ _
        _ = ∑ q : StrictPair 4, ∑ p : StrictPair 4,
              skewInner (orthSkewAct U (R.1 (wedgeBivec q.1.1 q.1.2)))
                (wedgeBivec p.1.1 p.1.2) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
            rw [R.2.1, ← hinv (wedgeBivec p.1.1 p.1.2), orthSkewAct_inner hU, hinv,
              skewInner_comm]
        _ = ∑ q : StrictPair 4,
              skewInner (orthSkewAct U (R.1 (wedgeBivec q.1.1 q.1.2)))
                (orthSkewAct U (R.1 (wedgeBivec q.1.1 q.1.2))) :=
            Finset.sum_congr rfl fun q _ => by
              simp only [sq]; exact (skewInner_sum_pairs _ _).symm
        _ = hsNormSq R.1 := Finset.sum_congr rfl fun q _ => orthSkewAct_inner hU _ _
    let _ := hparseval
    rwa [heq]

/-! ### Section 2: Explicit rational idempotent $R_0 \in C$ escaping under $\dot{R} = R^2 + R^\#$ -/

def sdF1 : SkewMat 4 := wedgeBivec 0 1 + wedgeBivec 2 3
def sdF2 : SkewMat 4 := wedgeBivec 0 2 + wedgeBivec 3 1
def sdF3 : SkewMat 4 := wedgeBivec 0 3 + wedgeBivec 1 2

noncomputable def projSkew (F : SkewMat 4) : Module.End ℝ (SkewMat 4) where
  toFun A := skewInner A F • F
  map_add' A B := by rw [skewInner_add_left, add_smul]
  map_smul' c A := by rw [skewInner_smul_left, mul_smul]; rfl

noncomputable def R0End : Module.End ℝ (SkewMat 4) :=
  (-(1 / 6 : ℝ)) • projSkew sdF1 + (-(1 / 6 : ℝ)) • projSkew sdF2 + (1 / 3 : ℝ) • projSkew sdF3

lemma R0End_inner (A B : SkewMat 4) :
    skewInner (R0End A) B =
      -(1 / 6 : ℝ) * skewInner A sdF1 * skewInner sdF1 B -
        (1 / 6 : ℝ) * skewInner A sdF2 * skewInner sdF2 B +
        (1 / 3 : ℝ) * skewInner A sdF3 * skewInner sdF3 B := by
  simp only [R0End, LinearMap.add_apply, LinearMap.smul_apply, projSkew, LinearMap.coe_mk,
    AddHom.coe_mk, skewInner_add_left, skewInner_smul_left]
  ring

lemma sdF_entry (i j : Fin 4) :
    skewInner (wedgeBivec i j) sdF1 = sdF1.1 i j ∧
      skewInner (wedgeBivec i j) sdF2 = sdF2.1 i j ∧
      skewInner (wedgeBivec i j) sdF3 = sdF3.1 i j ∧
      skewInner sdF1 (wedgeBivec i j) = sdF1.1 i j ∧
      skewInner sdF2 (wedgeBivec i j) = sdF2.1 i j ∧
      skewInner sdF3 (wedgeBivec i j) = sdF3.1 i j :=
  ⟨(skewInner_comm _ _).trans (skewInner_wedge_right _ i j),
   (skewInner_comm _ _).trans (skewInner_wedge_right _ i j),
   (skewInner_comm _ _).trans (skewInner_wedge_right _ i j),
   skewInner_wedge_right _ i j, skewInner_wedge_right _ i j, skewInner_wedge_right _ i j⟩

lemma R0End_isAlgCurvOp : IsAlgCurvOp R0End := by
  refine ⟨fun A B => ?_, fun i j k l => ?_⟩
  · simp only [R0End_inner, skewInner_comm A, skewInner_comm B]; ring
  · have v1 : ∀ a b : Fin 4, sdF1.1 a b =
        (if a = 0 ∧ b = 1 then 1 else 0) - (if a = 1 ∧ b = 0 then 1 else 0) +
        ((if a = 2 ∧ b = 3 then 1 else 0) - (if a = 3 ∧ b = 2 then 1 else 0)) := fun a b => by
      simp [sdF1, wedgeBivec, Matrix.single_apply, eq_comm]
    have v2 : ∀ a b : Fin 4, sdF2.1 a b =
        (if a = 0 ∧ b = 2 then 1 else 0) - (if a = 2 ∧ b = 0 then 1 else 0) +
        ((if a = 3 ∧ b = 1 then 1 else 0) - (if a = 1 ∧ b = 3 then 1 else 0)) := fun a b => by
      simp [sdF2, wedgeBivec, Matrix.single_apply, eq_comm]
    have v3 : ∀ a b : Fin 4, sdF3.1 a b =
        (if a = 0 ∧ b = 3 then 1 else 0) - (if a = 3 ∧ b = 0 then 1 else 0) +
        ((if a = 1 ∧ b = 2 then 1 else 0) - (if a = 2 ∧ b = 1 then 1 else 0)) := fun a b => by
      simp [sdF3, wedgeBivec, Matrix.single_apply, eq_comm]
    let B : SkewMat 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun F p q r s =>
      F.1 p q * F.1 r s + F.1 q r * F.1 p s + F.1 r p * F.1 q s
    let Φ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun p q r s =>
      (-(1 / 6 : ℝ)) * B sdF1 p q r s + (-(1 / 6 : ℝ)) * B sdF2 p q r s +
      (1 / 3 : ℝ) * B sdF3 p q r s
    have s12 : ∀ (F : SkewMat 4) a b c d, B F b a c d = -B F a b c d := fun F a b c d => by
      dsimp only [B]; rw [skew_apply F a b, skew_apply F c a, skew_apply F b c]; ring
    have s23 : ∀ (F : SkewMat 4) a b c d, B F a c b d = -B F a b c d := fun F a b c d => by
      dsimp only [B]; rw [skew_apply F c b, skew_apply F c a, skew_apply F b a]; ring
    have s34 : ∀ (F : SkewMat 4) a b c d, B F a b d c = -B F a b c d := fun F a b c d => by
      dsimp only [B]
      rw [skew_apply F d c, skew_apply F d a, skew_apply F c a]; ring
    have step : ∀ p q r s : Fin 4, Φ p q r s = 0 →
        Φ q p r s = 0 ∧ Φ p r q s = 0 ∧ Φ p q s r = 0 := fun p q r s h =>
      ⟨by have e : Φ q p r s = -Φ p q r s := by
            dsimp only [Φ]; rw [s12 sdF1, s12 sdF2, s12 sdF3]; ring
          rw [e, h, neg_zero],
       by have e : Φ p r q s = -Φ p q r s := by
            dsimp only [Φ]; rw [s23 sdF1, s23 sdF2, s23 sdF3]; ring
          rw [e, h, neg_zero],
       by have e : Φ p q s r = -Φ p q r s := by
            dsimp only [Φ]; rw [s34 sdF1, s34 sdF2, s34 sdF3]; ring
          rw [e, h, neg_zero]⟩
    have dupF : ∀ (F : SkewMat 4) p q r s,
        (p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s) → B F p q r s = 0 := fun F p q r s hd => by
      dsimp only [B]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [skew_diag F p, skew_apply F r p]; ring
      · rw [skew_diag F p, skew_apply F q p]; ring
      · rw [skew_diag F p, skew_apply F q p]; ring
      · rw [skew_diag F q, skew_apply F q p]; ring
      · rw [skew_diag F q, skew_apply F r q]; ring
      · rw [skew_diag F r, skew_apply F r q, skew_apply F r p]; ring
    have hgoal : skewInner (R0End (wedgeBivec i j)) (wedgeBivec k l) +
        skewInner (R0End (wedgeBivec i k)) (wedgeBivec l j) +
        skewInner (R0End (wedgeBivec i l)) (wedgeBivec j k) = Φ i j k l := by
      simp only [R0End_inner, sdF_entry, Φ, B]
      rw [skew_apply sdF1 k i, skew_apply sdF1 j l, skew_apply sdF2 k i, skew_apply sdF2 j l,
        skew_apply sdF3 k i, skew_apply sdF3 j l]
      ring
    rw [hgoal]
    by_cases hdup : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l
    · dsimp only [Φ]; rw [dupF sdF1 _ _ _ _ hdup, dupF sdF2 _ _ _ _ hdup, dupF sdF3 _ _ _ _ hdup]; norm_num
    · push Not at hdup; rcases hdup with ⟨hij, hik, hil, hjk, hjl, hkl⟩
      have h0123 : Φ 0 1 2 3 = 0 := by
        dsimp only [Φ, B]
        simp only [v1, v2, v3, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
          ↓reduceIte]
        norm_num
      have h1023 := (step _ _ _ _ h0123).1; have h0213 := (step _ _ _ _ h0123).2.1
      have h0132 := (step _ _ _ _ h0123).2.2
      have h1203 := (step _ _ _ _ h1023).2.1; have h1032 := (step _ _ _ _ h1023).2.2
      have h2013 := (step _ _ _ _ h0213).1; have h0231 := (step _ _ _ _ h0213).2.2
      have h0312 := (step _ _ _ _ h0132).2.1
      have h1230 := (step _ _ _ _ h1203).2.2; have h1302 := (step _ _ _ _ h1032).2.1
      have h2103 := (step _ _ _ _ h1203).1; have h2031 := (step _ _ _ _ h2013).2.2
      have h0321 := (step _ _ _ _ h0231).2.1; have h3012 := (step _ _ _ _ h0312).1
      have h1320 := (step _ _ _ _ h1230).2.1; have h2130 := (step _ _ _ _ h1230).1
      have h3102 := (step _ _ _ _ h1302).1; have h2301 := (step _ _ _ _ h2031).2.1
      have h3021 := (step _ _ _ _ h0321).1
      have h3120 := (step _ _ _ _ h1320).1; have h2310 := (step _ _ _ _ h2130).2.1
      have h3201 := (step _ _ _ _ h2301).1; have h3210 := (step _ _ _ _ h2310).1
      fin_cases i <;> fin_cases j <;> (try contradiction) <;>
        fin_cases k <;> (try contradiction) <;> fin_cases l <;> (try contradiction) <;>
        assumption

noncomputable def R0 : AlgCurvOp 4 := ⟨R0End, R0End_isAlgCurvOp⟩

lemma sdF_orth :
    skewInner sdF1 sdF1 = 2 ∧ skewInner sdF2 sdF2 = 2 ∧ skewInner sdF3 sdF3 = 2 ∧
      skewInner sdF1 sdF2 = 0 ∧ skewInner sdF1 sdF3 = 0 ∧ skewInner sdF2 sdF3 = 0 ∧
      skewInner sdF2 sdF1 = 0 ∧ skewInner sdF3 sdF1 = 0 ∧ skewInner sdF3 sdF2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sdF1, sdF2, sdF3, skewInner_add_left, skewInner_add_right, skewInner_wedge] <;>
    norm_num [Fin.ext_iff]

lemma R0End_on_sdF :
    R0End sdF1 = (-(1 / 3 : ℝ)) • sdF1 ∧
      R0End sdF2 = (-(1 / 3 : ℝ)) • sdF2 ∧
      R0End sdF3 = (2 / 3 : ℝ) • sdF3 := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    simp only [R0End, LinearMap.add_apply, LinearMap.smul_apply, projSkew, LinearMap.coe_mk,
      AddHom.coe_mk, sdF_orth, smul_smul]
    module)

lemma R0_hsNormSq : hsNormSq R0End = 2 / 3 := by
  have hsq : ∀ A : SkewMat 4, skewInner (R0End A) (R0End A) =
      (1 / 18 : ℝ) * skewInner A sdF1 ^ 2 + (1 / 18 : ℝ) * skewInner A sdF2 ^ 2 +
        (2 / 9 : ℝ) * skewInner A sdF3 ^ 2 := fun A => by
    simp only [R0End, LinearMap.add_apply, LinearMap.smul_apply, projSkew, LinearMap.coe_mk,
      AddHom.coe_mk, skewInner_add_left, skewInner_add_right, skewInner_smul_left,
      skewInner_smul_right, sdF_orth]
    ring
  have hsumF : ∀ F : SkewMat 4,
      ∑ p : StrictPair 4, skewInner (wedgeBivec p.1.1 p.1.2) F ^ 2 = skewInner F F := fun F => by
    conv_rhs => rw [skewInner_sum_pairs F F]
    exact Finset.sum_congr rfl fun p _ => by rw [skewInner_comm, sq]
  simp only [hsNormSq, hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hsumF, sdF_orth]
  norm_num

lemma R0_mem_counterSet : R0 ∈ counterSet := by
  refine ⟨fun b d => ?_, by change hsNormSq R0End ≤ 1; rw [R0_hsNormSq]; norm_num⟩
  have v1 : ∀ p q : Fin 4, sdF1.1 p q =
      (if p = 0 ∧ q = 1 then 1 else 0) - (if p = 1 ∧ q = 0 then 1 else 0) +
      ((if p = 2 ∧ q = 3 then 1 else 0) - (if p = 3 ∧ q = 2 then 1 else 0)) := fun p q => by
    simp [sdF1, wedgeBivec, Matrix.single_apply, eq_comm]
  have v2 : ∀ p q : Fin 4, sdF2.1 p q =
      (if p = 0 ∧ q = 2 then 1 else 0) - (if p = 2 ∧ q = 0 then 1 else 0) +
      ((if p = 3 ∧ q = 1 then 1 else 0) - (if p = 1 ∧ q = 3 then 1 else 0)) := fun p q => by
    simp [sdF2, wedgeBivec, Matrix.single_apply, eq_comm]
  have v3 : ∀ p q : Fin 4, sdF3.1 p q =
      (if p = 0 ∧ q = 3 then 1 else 0) - (if p = 3 ∧ q = 0 then 1 else 0) +
      ((if p = 1 ∧ q = 2 then 1 else 0) - (if p = 2 ∧ q = 1 then 1 else 0)) := fun p q => by
    simp [sdF3, wedgeBivec, Matrix.single_apply, eq_comm]
  change ∑ a : Fin 4, skewInner (R0End (wedgeBivec a b)) (wedgeBivec a d) = 0
  have hz0 : skewInner (0 : SkewMat 4) 0 = 0 := by
    simp [skewInner]
  have hterm : ∀ a : Fin 4, skewInner (R0End (wedgeBivec a b)) (wedgeBivec a d) =
      (-(1 / 6 : ℝ)) * (sdF1.1 a b * sdF1.1 a d) +
      (-(1 / 6 : ℝ)) * (sdF2.1 a b * sdF2.1 a d) +
      (1 / 3 : ℝ) * (sdF3.1 a b * sdF3.1 a d) := fun a => by
    simp only [R0End_inner, sdF_entry]; ring
  let _ := hz0
  simp only [hterm, Fin.sum_univ_four]
  fin_cases b <;> fin_cases d <;> (
    simp only [v1, v2, v3, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    norm_num)

lemma skewBracket_with_sdF (A : SkewMat 4) :
    skewBracket A sdF1 = skewInner A sdF2 • sdF3 - skewInner A sdF3 • sdF2 ∧
      skewBracket A sdF2 = skewInner A sdF3 • sdF1 - skewInner A sdF1 • sdF3 ∧
      skewBracket A sdF3 = skewInner A sdF1 • sdF2 - skewInner A sdF2 • sdF1 := by
  have hval : ∀ i j : Fin 4, i ≠ j → skewInner A (wedgeBivec i j) = A.1 i j :=
    fun i j _ => skewInner_wedge_right A i j
  have h1 : skewInner A sdF1 = A.1 0 1 + A.1 2 3 := by
    rw [sdF1, skewInner_add_right, skewInner_wedge_right, skewInner_wedge_right]
  have h2 : skewInner A sdF2 = A.1 0 2 + A.1 3 1 := by
    rw [sdF2, skewInner_add_right, skewInner_wedge_right, skewInner_wedge_right]
  have h3 : skewInner A sdF3 = A.1 0 3 + A.1 1 2 := by
    rw [sdF3, skewInner_add_right, skewInner_wedge_right, skewInner_wedge_right]
  let _ := hval
  have d0 := skew_diag A 0; have d1 := skew_diag A 1
  have d2 := skew_diag A 2; have d3 := skew_diag A 3
  have s01 := skew_apply A 0 1; have s02 := skew_apply A 0 2; have s03 := skew_apply A 0 3
  have s12 := skew_apply A 1 2; have s13 := skew_apply A 1 3; have s23 := skew_apply A 2 3
  refine ⟨by rw [h3, h2]; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [skewBracket, AddMemClass.coe_add, Submodule.coe_sub, SetLike.val_smul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        sdF1, sdF2, sdF3, wedgeBivec, Matrix.single_apply, smul_eq_mul,
        and_self, and_false, false_and, ↓reduceIte]
       (try simp only [d0]); (try simp only [d1]); (try simp only [d2]); (try simp only [d3])
       (try simp only [s01]); (try simp only [s02]); (try simp only [s03])
       (try simp only [s12]); (try simp only [s13]); (try simp only [s23])
       ring),
    by rw [h1, h3]; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [skewBracket, AddMemClass.coe_add, Submodule.coe_sub, SetLike.val_smul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        sdF1, sdF2, sdF3, wedgeBivec, Matrix.single_apply, smul_eq_mul,
        and_self, and_false, false_and, ↓reduceIte]
       (try simp only [d0]); (try simp only [d1]); (try simp only [d2]); (try simp only [d3])
       (try simp only [s01]); (try simp only [s02]); (try simp only [s03])
       (try simp only [s12]); (try simp only [s13]); (try simp only [s23])
       ring),
    by rw [h2, h1]; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [skewBracket, AddMemClass.coe_add, Submodule.coe_sub, SetLike.val_smul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        sdF1, sdF2, sdF3, wedgeBivec, Matrix.single_apply, smul_eq_mul,
        and_self, and_false, false_and, ↓reduceIte]
       (try simp only [d0]); (try simp only [d1]); (try simp only [d2]); (try simp only [d3])
       (try simp only [s01]); (try simp only [s02]); (try simp only [s03])
       (try simp only [s12]); (try simp only [s13]); (try simp only [s23])
       ring)⟩

lemma trace_projSkew (F : SkewMat 4) (f : Module.End ℝ (SkewMat 4)) :
    LinearMap.trace ℝ (SkewMat 4) (f ∘ₗ projSkew F) = skewInner (f F) F := by
  rw [trace_skewEnd]
  simp only [LinearMap.comp_apply, projSkew, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
    skewInner_smul_left]
  conv_rhs => rw [skewInner_sum_pairs (f F) F]
  exact Finset.sum_congr rfl fun p _ => by rw [skewInner_comm F, mul_comm]

lemma hamiltonRHS_R0 : hamiltonRHS R0End = R0End := by
  have heq : ∀ A B : SkewMat 4, skewInner (hamiltonRHS R0End A) B = skewInner (R0End A) B := by
    intro A B
    rw [hamiltonRHS, LinearMap.add_apply, skewInner_add_left, curvSharp_inner]
    have htr : LinearMap.trace ℝ (SkewMat 4) (skewAd A ∘ₗ R0End ∘ₗ skewAd B ∘ₗ R0End) =
        -(1 / 6 : ℝ) * skewInner (skewAd A (R0End (skewAd B sdF1))) sdF1 -
          (1 / 6 : ℝ) * skewInner (skewAd A (R0End (skewAd B sdF2))) sdF2 +
          (1 / 3 : ℝ) * skewInner (skewAd A (R0End (skewAd B sdF3))) sdF3 := by
      let g : Module.End ℝ (SkewMat 4) := skewAd A ∘ₗ R0End ∘ₗ skewAd B
      have hcomp : skewAd A ∘ₗ R0End ∘ₗ skewAd B ∘ₗ R0End =
          (-(1 / 6 : ℝ)) • (g ∘ₗ projSkew sdF1) + (-(1 / 6 : ℝ)) • (g ∘ₗ projSkew sdF2) +
            (1 / 3 : ℝ) • (g ∘ₗ projSkew sdF3) := by
        apply LinearMap.ext; intro X
        change g (R0End X) = _
        simp only [R0End, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add, map_smul]
      rw [hcomp, map_add, map_add, map_smul, map_smul, map_smul,
        trace_projSkew, trace_projSkew, trace_projSkew]
      simp only [g, LinearMap.comp_apply, smul_eq_mul]; ring
    rw [htr]
    obtain ⟨bA1, bA2, bA3⟩ := skewBracket_with_sdF A
    obtain ⟨bB1, bB2, bB3⟩ := skewBracket_with_sdF B
    have hAd : ∀ X Y : SkewMat 4, skewAd X Y = skewBracket X Y := fun _ _ => rfl
    have hsub : ∀ X Y Z : SkewMat 4, skewInner (X - Y) Z = skewInner X Z - skewInner Y Z :=
      fun X Y Z => by simp only [skewInner, Submodule.coe_sub, sub_mul, Matrix.trace_sub]; ring
    have m1 : skewInner (skewAd A (R0End (skewAd B sdF1))) sdF1 =
        -(4 / 3 : ℝ) * skewInner A sdF2 * skewInner B sdF2 +
          (2 / 3 : ℝ) * skewInner A sdF3 * skewInner B sdF3 := by
      rw [hAd B, bB1, map_sub, map_smul, map_smul, R0End_on_sdF.2.1, R0End_on_sdF.2.2,
        map_sub, map_smul, map_smul, map_smul, map_smul, hAd A, hAd A, bA2, bA3]
      simp only [hsub, skewInner_smul_left, sdF_orth]; ring
    have m2 : skewInner (skewAd A (R0End (skewAd B sdF2))) sdF2 =
        -(4 / 3 : ℝ) * skewInner A sdF1 * skewInner B sdF1 +
          (2 / 3 : ℝ) * skewInner A sdF3 * skewInner B sdF3 := by
      rw [hAd B, bB2, map_sub, map_smul, map_smul, R0End_on_sdF.2.2, R0End_on_sdF.1,
        map_sub, map_smul, map_smul, map_smul, map_smul, hAd A, hAd A, bA3, bA1]
      simp only [hsub, skewInner_smul_left, sdF_orth]; ring
    have m3 : skewInner (skewAd A (R0End (skewAd B sdF3))) sdF3 =
        (2 / 3 : ℝ) * skewInner A sdF2 * skewInner B sdF2 +
          (2 / 3 : ℝ) * skewInner A sdF1 * skewInner B sdF1 := by
      rw [hAd B, bB3, map_sub, map_smul, map_smul, R0End_on_sdF.1, R0End_on_sdF.2.1,
        map_sub, map_smul, map_smul, map_smul, map_smul, hAd A, hAd A, bA1, bA2]
      simp only [hsub, skewInner_smul_left, sdF_orth]; ring
    have msq : skewInner ((R0End ∘ₗ R0End) A) B =
        (1 / 18 : ℝ) * skewInner A sdF1 * skewInner sdF1 B +
          (1 / 18 : ℝ) * skewInner A sdF2 * skewInner sdF2 B +
          (2 / 9 : ℝ) * skewInner A sdF3 * skewInner sdF3 B := by
      rw [LinearMap.comp_apply, R0End_inner]
      simp only [R0End_inner, sdF_orth]; ring
    rw [m1, m2, m3, msq, R0End_inner]
    simp only [skewInner_comm sdF1 B, skewInner_comm sdF2 B, skewInner_comm sdF3 B]; ring
  apply LinearMap.ext; intro A; apply Subtype.ext; ext i j
  have := heq A (wedgeBivec i j)
  rwa [skewInner_wedge_right, skewInner_wedge_right] at this

theorem counterSet_not_isODEInvariant : ¬ IsODEInvariant counterSet := by
  intro hinv
  let Rsol : ℝ → AlgCurvOp 4 := fun t =>
    ⟨(1 - t)⁻¹ • R0End,
      ⟨fun A B => by
          simp only [LinearMap.smul_apply, skewInner_smul_left, skewInner_smul_right,
            R0End_isAlgCurvOp.1 A B],
       fun i j k l => by
          simp only [LinearMap.smul_apply, skewInner_smul_left]
          linear_combination (1 - t)⁻¹ * R0End_isAlgCurvOp.2 i j k l⟩⟩
  have h0 : Rsol 0 ∈ counterSet := by
    have : Rsol 0 = R0 := Subtype.ext (by simp [Rsol, R0])
    rw [this]; exact R0_mem_counterSet
  have hscale : ∀ c : ℝ, hamiltonRHS (c • R0End) = (c ^ 2) • R0End := fun c => by
    have hsharp : curvSharp (c • R0End) = (c ^ 2) • curvSharp R0End := by
      apply LinearMap.ext; intro A; apply Subtype.ext; ext i j
      rw [← skewInner_wedge_right (curvSharp (c • R0End) A) i j, curvSharp_inner]
      change _ = c ^ 2 * ((curvSharp R0End A).1 i j)
      rw [← skewInner_wedge_right (curvSharp R0End A) i j, curvSharp_inner]
      have hc : skewAd A ∘ₗ (c • R0End) ∘ₗ skewAd (wedgeBivec i j) ∘ₗ (c • R0End) =
          (c ^ 2) • (skewAd A ∘ₗ R0End ∘ₗ skewAd (wedgeBivec i j) ∘ₗ R0End) := by
        ext X; simp [smul_smul, sq]
      rw [hc, map_smul, smul_eq_mul]; ring
    have hsq : (c • R0End) ∘ₗ (c • R0End) = (c ^ 2) • (R0End ∘ₗ R0End) := by
      ext A; simp [smul_smul, sq]
    rw [hamiltonRHS, hsq, hsharp, ← smul_add, ← hamiltonRHS, hamiltonRHS_R0]
  have hode : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ A B : SkewMat 4,
      HasDerivWithinAt (fun s => skewInner ((Rsol s).1 A) B)
        (skewInner (hamiltonRHS (Rsol t).1 A) B) (Set.Ico 0 1) t := by
    intro t ht A B
    have hne : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have hd_sub : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hd_inv : HasDerivAt (fun s : ℝ => ((1 : ℝ) - s)⁻¹) (((1 - t)⁻¹) ^ 2) t := by
      have h0 := hd_sub.inv hne
      have he : -(-1 : ℝ) / (1 - t) ^ 2 = ((1 - t)⁻¹) ^ 2 := by field_simp [hne]
      rwa [he] at h0
    have hfun : (fun s : ℝ => skewInner ((Rsol s).1 A) B) =
        fun s => ((1 - s)⁻¹) * skewInner (R0End A) B :=
      funext fun s => skewInner_smul_left _ _ _
    have hrhs : skewInner (hamiltonRHS (Rsol t).1 A) B =
        (((1 - t)⁻¹) ^ 2) * skewInner (R0End A) B := by
      change skewInner (hamiltonRHS ((1 - t)⁻¹ • R0End) A) B = _
      rw [hscale]; exact skewInner_smul_left _ _ _
    rw [hfun, hrhs]
    exact (hd_inv.mul_const (skewInner (R0End A) B)).hasDerivWithinAt
  have hmem := hinv 1 (by norm_num) Rsol h0 hode (1 / 2) ⟨by norm_num, by norm_num⟩
  have hnm : hsNormSq (Rsol (1 / 2)).1 = 8 / 3 := by
    have : hsNormSq ((2 : ℝ) • R0End) = 4 * hsNormSq R0End := by
      simp only [hsNormSq, LinearMap.smul_apply, skewInner_smul_left, skewInner_smul_right,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have h2 : (Rsol (1 / 2)).1 = (2 : ℝ) • R0End := by ext A; simp [Rsol]; norm_num
    rw [h2, this, R0_hsNormSq]; norm_num
  linarith [hmem.2]

/-! ### Section 3: Local coordinate covariance and quadratic normal coordinates -/

lemma pDeriv_const {n : ℕ} (c : ℝ) (y : Euc n) (k : Fin n) :
    pDeriv (fun _ : Euc n => c) y k = 0 := by
  simp [pDeriv]

lemma pDeriv_add {n : ℕ} {f g : Euc n → ℝ} {y : Euc n}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (k : Fin n) :
    pDeriv (fun z => f z + g z) y k = pDeriv f y k + pDeriv g y k := by
  change fderiv ℝ (f + g) y _ = _; rw [fderiv_add hf hg]; rfl

lemma pDeriv_sub {n : ℕ} {f g : Euc n → ℝ} {y : Euc n}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (k : Fin n) :
    pDeriv (fun z => f z - g z) y k = pDeriv f y k - pDeriv g y k := by
  change fderiv ℝ (f - g) y _ = _; rw [fderiv_sub hf hg]; rfl

lemma pDeriv_mul {n : ℕ} {f g : Euc n → ℝ} {y : Euc n}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (k : Fin n) :
    pDeriv (fun z => f z * g z) y k = pDeriv f y k * g y + f y * pDeriv g y k := by
  change fderiv ℝ (f * g) y _ = _
  rw [fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, pDeriv]
  ring

lemma pDeriv_const_mul {n : ℕ} (c : ℝ) (f : Euc n → ℝ) (y : Euc n) (k : Fin n) :
    pDeriv (fun z => c * f z) y k = c * pDeriv f y k := by
  by_cases hf : DifferentiableAt ℝ f y
  · rw [pDeriv_mul (differentiableAt_const c) hf, pDeriv_const, zero_mul, zero_add]
  · by_cases hc : c = 0
    · subst hc; simp [pDeriv_const]
    · have hnc : ¬ DifferentiableAt ℝ (fun z => c * f z) y := fun h =>
        hf (by simpa only [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹)
      simp [pDeriv, fderiv_zero_of_not_differentiableAt hf,
        fderiv_zero_of_not_differentiableAt hnc]

lemma pDeriv_sum {n : ℕ} {ι : Type} (s : Finset ι) {f : ι → Euc n → ℝ} {y : Euc n}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) (k : Fin n) :
    pDeriv (fun z => ∑ i ∈ s, f i z) y k = ∑ i ∈ s, pDeriv (f i) y k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pDeriv]
  | insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, DifferentiableAt ℝ (f i) y :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert has]
    rw [pDeriv_add ha (DifferentiableAt.fun_sum hs), ih hs]

lemma pDeriv_congr {n : ℕ} {f g : Euc n → ℝ} {y : Euc n} (h : f =ᶠ[nhds y] g) (k : Fin n) :
    pDeriv f y k = pDeriv g y k := by
  simp only [pDeriv, Filter.EventuallyEq.fderiv_eq h]

lemma euc_expand {n : ℕ} (v : Euc n) :
    v = ∑ p : Fin n, v.ofLp p • EuclideanSpace.single p (1 : ℝ) := by
  ext p; simp [Pi.single_apply]

lemma contDiff_toLp {n : ℕ} {f : Fin n → Euc n → ℝ}
    (hf : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (f m)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w => WithLp.toLp 2 fun m => f m w) := by
  have heq : (fun w => WithLp.toLp 2 fun m => f m w) =
      fun w => ∑ m : Fin n, f m w • EuclideanSpace.single m (1 : ℝ) :=
    funext fun w => euc_expand _
  rw [heq]; exact ContDiff.sum fun m _ => (hf m).smul contDiff_const

lemma contDiffAt_toLp {n : ℕ} {f : Fin n → Euc n → ℝ} {z : Euc n}
    (hf : ∀ m, ContDiffAt ℝ (⊤ : ℕ∞) (f m) z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => WithLp.toLp 2 fun m => f m w) z := by
  have heq : (fun w => WithLp.toLp 2 fun m => f m w) =
      fun w => ∑ m : Fin n, f m w • EuclideanSpace.single m (1 : ℝ) :=
    funext fun w => euc_expand _
  rw [heq]; exact ContDiffAt.sum fun m _ => (hf m).smul contDiffAt_const

lemma pDeriv_coord {n : ℕ} (p k : Fin n) (y : Euc n) :
    pDeriv (fun z : Euc n => z.ofLp p) y k = if k = p then 1 else 0 := by
  let L : Euc n →L[ℝ] ℝ := EuclideanSpace.proj p
  have hf : fderiv ℝ (fun z : Euc n => L z) y = L := L.fderiv
  change fderiv ℝ (fun z : Euc n => L z) y (EuclideanSpace.single k 1) = _
  rw [hf]; simp [L, eq_comm]

/-- Jacobian matrix $J_{pa}(z) = \partial_a \Phi_p(z)$ of $\Phi : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def jacMat {n : ℕ} (Φ : Euc n → Euc n) (z : Euc n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p a => pDeriv (fun w => (Φ w).ofLp p) z a

lemma fderiv_apply_eq_jacMat {n : ℕ} {Φ : Euc n → Euc n} {z : Euc n}
    (hΦ : DifferentiableAt ℝ Φ z) (a : Fin n) :
    fderiv ℝ Φ z (EuclideanSpace.single a 1) =
      ∑ p : Fin n, jacMat Φ z p a • EuclideanSpace.single p (1 : ℝ) := by
  rw [euc_expand (fderiv ℝ Φ z (EuclideanSpace.single a 1))]
  refine Finset.sum_congr rfl fun p _ => congrArg (· • _) ?_
  let L : Euc n →L[ℝ] ℝ := EuclideanSpace.proj p
  have hcomp : fderiv ℝ (L ∘ Φ) z = L.comp (fderiv ℝ Φ z) := by rw [fderiv_comp z L.differentiableAt hΦ, L.fderiv]
  exact (DFunLike.congr_fun hcomp (EuclideanSpace.single a 1)).symm

lemma pDeriv_comp {n : ℕ} {f : Euc n → ℝ} {Φ : Euc n → Euc n} {z : Euc n}
    (hf : DifferentiableAt ℝ f (Φ z)) (hΦ : DifferentiableAt ℝ Φ z) (a : Fin n) :
    pDeriv (fun w => f (Φ w)) z a = ∑ p : Fin n, jacMat Φ z p a * pDeriv f (Φ z) p := by
  change fderiv ℝ (f ∘ Φ) z (EuclideanSpace.single a 1) = _
  rw [fderiv_comp z hf hΦ, ContinuousLinearMap.comp_apply, fderiv_apply_eq_jacMat hΦ a,
    map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

lemma ev_cd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (k : ℕ) (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    ∀ᶠ y in nhds x, ContDiffAt ℝ (k : ℕ∞) f y :=
  (hf.of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)

lemma ev_diff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    ∀ᶠ y in nhds x, DifferentiableAt ℝ f y :=
  (ev_cd 1 hf).mono fun _ h => h.differentiableAt (by simp)

lemma pDeriv_comm2 {n : ℕ} {f : Euc n → ℝ} {y : Euc n} (h2 : ContDiffAt ℝ (2 : ℕ∞) f y)
    (a b : Fin n) : pDeriv (fun z => pDeriv f z b) y a = pDeriv (fun z => pDeriv f z a) y b := by
  have hsym := h2.isSymmSndFDerivAt (by simp)
  have heq : ∀ p q : Fin n, pDeriv (fun z => pDeriv f z q) y p =
      (fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single p 1)) (EuclideanSpace.single q 1) := by
    intro p q
    let ev : (Euc n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q 1)
    have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    change fderiv ℝ (ev ∘ fderiv ℝ f) y (EuclideanSpace.single p 1) = _
    rw [fderiv_comp y ev.differentiableAt hd, ev.fderiv]; rfl
  rw [heq a b, heq b a, hsym.eq]

lemma pDeriv_comm {n : ℕ} {f : Euc n → ℝ} {y : Euc n} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f y)
    (a b : Fin n) : pDeriv (fun z => pDeriv f z b) y a = pDeriv (fun z => pDeriv f z a) y b :=
  pDeriv_comm2 (hf.of_le (WithTop.coe_le_coe.mpr le_top)) a b

lemma contDiffAt_pDeriv {n : ℕ} {f : Euc n → ℝ} {y : Euc n} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f y)
    (k : Fin n) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => pDeriv f z k) y := by
  let ev : (Euc n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)
  have hdf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) y :=
    hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact ev.contDiff.contDiffAt.comp y hdf

lemma contDiffAt_det {n : ℕ} {M : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hM : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => M z i j) y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (M z).det) y := by
  simp only [Matrix.det_apply']
  have hprod : ∀ (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)),
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => ∏ i ∈ s, M z (σ i) i) y := fun σ s => by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
    | insert a s has ih =>
      simp only [Finset.prod_insert has]; exact (hM (σ a) a).mul ih
  exact ContDiffAt.sum fun σ _ =>
    (contDiffAt_const (c := (Equiv.Perm.sign σ : ℝ))).mul (hprod σ Finset.univ)

lemma contDiffAt_adjugate {n : ℕ} {M : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hM : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => M z i j) y) (i j : Fin n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (M z).adjugate i j) y := by
  simp only [Matrix.adjugate_apply]
  refine contDiffAt_det fun r s => ?_
  simp only [Matrix.updateRow_apply]
  by_cases hr : r = j
  · subst hr; simp only [↓reduceIte]; exact contDiffAt_const
  · simp only [hr, ↓reduceIte]; exact hM r s

lemma contDiffAt_inv {n : ℕ} {M : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hM : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => M z i j) y) (hdet : (M y).det ≠ 0)
    (i j : Fin n) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (M z)⁻¹ i j) y := by
  have heq : (fun z => (M z)⁻¹ i j) = fun z => ((M z).det)⁻¹ * (M z).adjugate i j := by
    funext z; simp [Matrix.inv_def]
  rw [heq]
  exact ((contDiffAt_det hM).inv hdet).mul (contDiffAt_adjugate hM i j)

lemma pDeriv_inv {n : ℕ} {M : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hM : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => M z i j) y) (hdet : (M y).det ≠ 0)
    (i j k : Fin n) :
    pDeriv (fun z => (M z)⁻¹ i j) y k =
      -∑ a : Fin n, ∑ b : Fin n, (M y)⁻¹ i a * pDeriv (fun z => M z a b) y k * (M y)⁻¹ b j := by
  have hunit : ∀ᶠ z in nhds y, IsUnit (M z).det := by
    refine ((contDiffAt_det hM).continuousAt.eventually_ne hdet).mono fun z hz =>
      isUnit_iff_ne_zero.mpr hz
  have hprod : ∀ a j : Fin n,
      pDeriv (fun z => ∑ b : Fin n, M z a b * (M z)⁻¹ b j) y k = 0 := fun a j => by
    have hev : (fun z => ∑ b : Fin n, M z a b * (M z)⁻¹ b j) =ᶠ[nhds y]
        fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) a j :=
      hunit.mono fun z hz => by
        change (M z * (M z)⁻¹) a j = _; rw [Matrix.mul_nonsing_inv _ hz]
    rw [pDeriv_congr hev, pDeriv_const]
  have hexp : ∀ a : Fin n,
      ∑ b : Fin n, M y a b * pDeriv (fun z => (M z)⁻¹ b j) y k =
        -∑ b : Fin n, pDeriv (fun z => M z a b) y k * (M y)⁻¹ b j := fun a => by
    have h0 := hprod a j
    rw [pDeriv_sum (f := fun b z => M z a b * (M z)⁻¹ b j) _
      (fun b _ => ((hM a b).differentiableAt (by simp)).fun_mul
        ((contDiffAt_inv hM hdet b j).differentiableAt (by simp)))] at h0
    simp only [pDeriv_mul ((hM a _).differentiableAt (by simp))
      ((contDiffAt_inv hM hdet _ j).differentiableAt (by simp)),
      Finset.sum_add_distrib] at h0
    linarith
  have hu0 : IsUnit (M y).det := isUnit_iff_ne_zero.mpr hdet
  have hinvM : (M y)⁻¹ * M y = 1 := Matrix.nonsing_inv_mul _ hu0
  calc pDeriv (fun z => (M z)⁻¹ i j) y k
      = ∑ b : Fin n, (∑ a : Fin n, (M y)⁻¹ i a * M y a b) *
          pDeriv (fun z => (M z)⁻¹ b j) y k := by
        have hd : ∀ b, ∑ a, (M y)⁻¹ i a * M y a b = if i = b then 1 else 0 := fun b => by
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinvM i) b
        simp [hd]
    _ = ∑ a : Fin n, (M y)⁻¹ i a *
          (∑ b : Fin n, M y a b * pDeriv (fun z => (M z)⁻¹ b j) y k) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = -∑ a : Fin n, ∑ b : Fin n, (M y)⁻¹ i a * pDeriv (fun z => M z a b) y k * (M y)⁻¹ b j := by
        simp only [hexp, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]

lemma contDiffAt_christoffel {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hg : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gm z i j) y) (hdet : (gm y).det ≠ 0)
    (k i j : Fin n) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => christoffel gm z k i j) y :=
  contDiffAt_const.mul <| ContDiffAt.sum fun m _ =>
    (contDiffAt_inv hg hdet k m).mul <|
      ((contDiffAt_pDeriv (hg j m) i).add (contDiffAt_pDeriv (hg i m) j)).sub
        (contDiffAt_pDeriv (hg i j) m)

lemma contDiffAt_riemann13 {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hg : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gm z i j) y) (hdet : (gm y).det ≠ 0)
    (i j l m : Fin n) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => riemann13 gm z i j l m) y :=
  ((contDiffAt_pDeriv (contDiffAt_christoffel hg hdet m j l) i).sub
    (contDiffAt_pDeriv (contDiffAt_christoffel hg hdet m i l) j)).add <|
    ContDiffAt.sum fun p _ =>
      ((contDiffAt_christoffel hg hdet m i p).mul (contDiffAt_christoffel hg hdet p j l)).sub
        ((contDiffAt_christoffel hg hdet m j p).mul (contDiffAt_christoffel hg hdet p i l))

lemma contDiffAt_ricci {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hg : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gm z i j) y) (hdet : (gm y).det ≠ 0)
    (j l : Fin n) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => ricciCoord gm z j l) y :=
  ContDiffAt.sum fun i _ => contDiffAt_riemann13 hg hdet i j l i

/-- Pullback of a local metric matrix along a smooth map $\Phi : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def pullMetric {n : ℕ} (gm : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (Φ : Euc n → Euc n) (z : Euc n) : Matrix (Fin n) (Fin n) ℝ :=
  (jacMat Φ z).transpose * gm (Φ z) * jacMat Φ z

lemma pullMetric_inv {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {Φ : Euc n → Euc n}
    {z : Euc n} (hgd : (gm (Φ z)).det ≠ 0) (hJd : (jacMat Φ z).det ≠ 0) :
    (pullMetric gm Φ z)⁻¹ = (jacMat Φ z)⁻¹ * (gm (Φ z))⁻¹ * ((jacMat Φ z)⁻¹).transpose := by
  let J := jacMat Φ z; let G := gm (Φ z)
  have huJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hJd
  have huJt : IsUnit J.transpose.det := by rw [Matrix.det_transpose]; exact huJ
  have huG : IsUnit G.det := isUnit_iff_ne_zero.mpr hgd
  have hprod : (J.transpose * G * J) * (J⁻¹ * G⁻¹ * J⁻¹.transpose) = 1 := calc
    (J.transpose * G * J) * (J⁻¹ * G⁻¹ * J⁻¹.transpose)
        = J.transpose * (G * (J * J⁻¹) * G⁻¹) * J⁻¹.transpose := by simp only [Matrix.mul_assoc]
      _ = J.transpose * (G * G⁻¹) * J⁻¹.transpose := by
          rw [Matrix.mul_nonsing_inv _ huJ, Matrix.mul_one]
      _ = J.transpose * J.transpose⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ huG, Matrix.mul_one, Matrix.transpose_nonsing_inv]
      _ = 1 := Matrix.mul_nonsing_inv _ huJt
  exact Matrix.inv_eq_right_inv hprod

/-- Christoffel transformation law under a local diffeomorphism $\Phi$:
$\sum_k J_{uk} \Gamma'^k_{ab} = \partial_a J_{ub} + \sum_{p,q} J_{pa} J_{qb} \Gamma^u_{pq}(\Phi)$. -/
lemma christoffel_pull_mul {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {Φ : Euc n → Euc n}
    {z : Euc n} (hg : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => gm y i j) (Φ z))
    (hsym : (gm (Φ z)).IsSymm) (hgd : (gm (Φ z)).det ≠ 0)
    (hΦ : ContDiffAt ℝ (2 : ℕ∞) Φ z) (hJd : (jacMat Φ z).det ≠ 0) (u a b : Fin n) :
    ∑ k : Fin n, jacMat Φ z u k * christoffel (pullMetric gm Φ) z k a b =
      pDeriv (fun w => jacMat Φ w u b) z a +
        ∑ p : Fin n, ∑ q : Fin n,
          jacMat Φ z p a * jacMat Φ z q b * christoffel gm (Φ z) u p q := by
  have hΦc : ∀ p, ContDiffAt ℝ (2 : ℕ∞) (fun w => (Φ w).ofLp p) z := fun p =>
    ((EuclideanSpace.proj p : Euc n →L[ℝ] ℝ).contDiff.contDiffAt.of_le le_top).comp z hΦ
  have hJc : ∀ p c, DifferentiableAt ℝ (fun w => jacMat Φ w p c) z := fun p c =>
    (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single c (1 : ℝ))).contDiff.contDiffAt.of_le
      le_top).comp z ((hΦc p).fderiv_right (m := (1 : ℕ∞)) (by norm_num))).differentiableAt
      (by norm_num)
  have hΦd : DifferentiableAt ℝ Φ z := hΦ.differentiableAt (by norm_num)
  have hgc : ∀ p q, DifferentiableAt ℝ (fun w => gm (Φ w) p q) z := fun p q =>
    ((hg p q).differentiableAt (by simp)).comp z hΦd
  have hJsym : ∀ p c d, pDeriv (fun w => jacMat Φ w p c) z d =
      pDeriv (fun w => jacMat Φ w p d) z c := fun p c d => pDeriv_comm2 (hΦc p) d c
  have hgs : ∀ p q, gm (Φ z) q p = gm (Φ z) p q := fun p q =>
    congrFun (congrFun hsym p) q
  have hdp : ∀ c d e : Fin n,
      pDeriv (fun w => pullMetric gm Φ w c d) z e =
        ∑ p : Fin n, ∑ q : Fin n,
          (pDeriv (fun w => jacMat Φ w p c) z e * gm (Φ z) p q * jacMat Φ z q d +
           jacMat Φ z p c * gm (Φ z) p q * pDeriv (fun w => jacMat Φ w q d) z e +
           jacMat Φ z p c * jacMat Φ z q d *
             ∑ r : Fin n, jacMat Φ z r e * pDeriv (fun y => gm y p q) (Φ z) r) := by
    intro c d e
    have hfun : (fun w => pullMetric gm Φ w c d) =
        fun w => ∑ p : Fin n, ∑ q : Fin n, jacMat Φ w p c * gm (Φ w) p q * jacMat Φ w q d := by
      funext w; simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hfun, pDeriv_sum (f := fun p w => ∑ q : Fin n, jacMat Φ w p c * gm (Φ w) p q * jacMat Φ w q d) _ fun p _ => DifferentiableAt.fun_sum fun q _ =>
      ((hJc p c).fun_mul (hgc p q)).fun_mul (hJc q d)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pDeriv_sum (f := fun q w => jacMat Φ w p c * gm (Φ w) p q * jacMat Φ w q d) _ fun q _ => ((hJc p c).fun_mul (hgc p q)).fun_mul (hJc q d)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pDeriv_mul ((hJc p c).fun_mul (hgc p q)) (hJc q d), pDeriv_mul (hJc p c) (hgc p q),
      pDeriv_comp ((hg p q).differentiableAt (by simp)) hΦd]
    ring
  have hbr : ∀ m : Fin n,
      pDeriv (fun w => pullMetric gm Φ w b m) z a +
        pDeriv (fun w => pullMetric gm Φ w a m) z b -
        pDeriv (fun w => pullMetric gm Φ w a b) z m =
      2 * (∑ p, ∑ q, pDeriv (fun w => jacMat Φ w p b) z a * gm (Φ z) p q * jacMat Φ z q m) +
        ∑ p, ∑ q, ∑ r, jacMat Φ z p a * jacMat Φ z q b * jacMat Φ z r m *
          (pDeriv (fun y => gm y q r) (Φ z) p + pDeriv (fun y => gm y p r) (Φ z) q -
            pDeriv (fun y => gm y p q) (Φ z) r) := fun m => by
    rw [hdp b m a, hdp a m b, hdp a b m]
    have t1 : ∑ p, ∑ q,
        ((pDeriv (fun w => jacMat Φ w p b) z a * gm (Φ z) p q * jacMat Φ z q m +
          jacMat Φ z p b * gm (Φ z) p q * pDeriv (fun w => jacMat Φ w q m) z a) +
         (pDeriv (fun w => jacMat Φ w p a) z b * gm (Φ z) p q * jacMat Φ z q m +
          jacMat Φ z p a * gm (Φ z) p q * pDeriv (fun w => jacMat Φ w q m) z b) -
         (pDeriv (fun w => jacMat Φ w p a) z m * gm (Φ z) p q * jacMat Φ z q b +
          jacMat Φ z p a * gm (Φ z) p q * pDeriv (fun w => jacMat Φ w q b) z m)) =
        2 * ∑ p, ∑ q, pDeriv (fun w => jacMat Φ w p b) z a * gm (Φ z) p q * jacMat Φ z q m := by
      have k1 : ∑ p, ∑ q, jacMat Φ z p b * gm (Φ z) p q * pDeriv (fun w => jacMat Φ w q m) z a =
          ∑ p, ∑ q, pDeriv (fun w => jacMat Φ w p a) z m * gm (Φ z) p q * jacMat Φ z q b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [hJsym p m a, hgs p q]; ring
      have k2 : ∑ p, ∑ q, jacMat Φ z p a * gm (Φ z) p q * pDeriv (fun w => jacMat Φ w q m) z b =
          ∑ p, ∑ q, jacMat Φ z p a * gm (Φ z) p q * pDeriv (fun w => jacMat Φ w q b) z m :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hJsym q m b]
      have k3 : ∑ p, ∑ q, pDeriv (fun w => jacMat Φ w p a) z b * gm (Φ z) p q * jacMat Φ z q m =
          ∑ p, ∑ q, pDeriv (fun w => jacMat Φ w p b) z a * gm (Φ z) p q * jacMat Φ z q m :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hJsym p a b]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, k1, k2, k3]; ring
    have t2 : (∑ p, ∑ q, jacMat Φ z p b * jacMat Φ z q m *
          ∑ r, jacMat Φ z r a * pDeriv (fun y => gm y p q) (Φ z) r) +
        (∑ p, ∑ q, jacMat Φ z p a * jacMat Φ z q m *
          ∑ r, jacMat Φ z r b * pDeriv (fun y => gm y p q) (Φ z) r) -
        (∑ p, ∑ q, jacMat Φ z p a * jacMat Φ z q b *
          ∑ r, jacMat Φ z r m * pDeriv (fun y => gm y p q) (Φ z) r) =
        ∑ p, ∑ q, ∑ r, jacMat Φ z p a * jacMat Φ z q b * jacMat Φ z r m *
          (pDeriv (fun y => gm y q r) (Φ z) p + pDeriv (fun y => gm y p r) (Φ z) q -
            pDeriv (fun y => gm y p q) (Φ z) r) := by
      have r1 : ∑ q, ∑ r, ∑ p, jacMat Φ z q b * jacMat Φ z r m *
            (jacMat Φ z p a * pDeriv (fun y => gm y q r) (Φ z) p) =
          ∑ p, ∑ q, ∑ r, jacMat Φ z p a * jacMat Φ z q b * jacMat Φ z r m *
            pDeriv (fun y => gm y q r) (Φ z) p := by
        trans ∑ q, ∑ p, ∑ r, jacMat Φ z q b * jacMat Φ z r m *
            (jacMat Φ z p a * pDeriv (fun y => gm y q r) (Φ z) p)
        · exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun r _ => by ring
      have r2 : ∑ p, ∑ r, ∑ q, jacMat Φ z p a * jacMat Φ z r m *
            (jacMat Φ z q b * pDeriv (fun y => gm y p r) (Φ z) q) =
          ∑ p, ∑ q, ∑ r, jacMat Φ z p a * jacMat Φ z q b * jacMat Φ z r m *
            pDeriv (fun y => gm y p r) (Φ z) q :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm.trans
          (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring)
      simp only [Finset.mul_sum]
      rw [r1, r2]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at t1 ⊢
    linarith
  have hkey : ∀ r : Fin n,
      ∑ k : Fin n, ∑ m : Fin n,
        jacMat Φ z u k * (pullMetric gm Φ z)⁻¹ k m * jacMat Φ z r m = (gm (Φ z))⁻¹ u r := by
    intro r
    let J := jacMat Φ z; let G := gm (Φ z)
    have huJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hJd
    have hm : J * (pullMetric gm Φ z)⁻¹ * J.transpose = G⁻¹ := by
      rw [pullMetric_inv hgd hJd]
      calc J * (J⁻¹ * G⁻¹ * J⁻¹.transpose) * J.transpose
          = (J * J⁻¹) * G⁻¹ * (J * J⁻¹).transpose := by
            simp only [Matrix.mul_assoc, Matrix.transpose_mul]
        _ = G⁻¹ := by rw [Matrix.mul_nonsing_inv _ huJ, Matrix.one_mul, Matrix.transpose_one,
            Matrix.mul_one]
    rw [← congrFun (congrFun hm u) r]
    simp only [J, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hginv : ∀ p : Fin n, ∑ q : Fin n, gm (Φ z) p q * (gm (Φ z))⁻¹ u q =
      if u = p then 1 else 0 := fun p => by
    have h1 : ((gm (Φ z))⁻¹ * gm (Φ z)) u p = if u = p then 1 else 0 := by
      rw [Matrix.nonsing_inv_mul (gm (Φ z)) (isUnit_iff_ne_zero.mpr hgd), Matrix.one_apply]
    rw [← h1]; simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun q _ => by rw [hgs p q, mul_comm]
  simp only [christoffel, hbr]
  calc ∑ k : Fin n, jacMat Φ z u k * ((1 / 2 : ℝ) * ∑ m : Fin n, (pullMetric gm Φ z)⁻¹ k m *
        (2 * (∑ p, ∑ q, pDeriv (fun w => jacMat Φ w p b) z a * gm (Φ z) p q * jacMat Φ z q m) +
         ∑ p, ∑ q, ∑ r, jacMat Φ z p a * jacMat Φ z q b * jacMat Φ z r m *
           (pDeriv (fun y => gm y q r) (Φ z) p + pDeriv (fun y => gm y p r) (Φ z) q -
             pDeriv (fun y => gm y p q) (Φ z) r)))
      = (∑ p, pDeriv (fun w => jacMat Φ w p b) z a *
          ∑ q, gm (Φ z) p q * (∑ k, ∑ m, jacMat Φ z u k * (pullMetric gm Φ z)⁻¹ k m * jacMat Φ z q m)) +
        ∑ p, ∑ q, jacMat Φ z p a * jacMat Φ z q b *
          ((1 / 2 : ℝ) * ∑ r, (∑ k, ∑ m, jacMat Φ z u k * (pullMetric gm Φ z)⁻¹ k m * jacMat Φ z r m) *
            (pDeriv (fun y => gm y q r) (Φ z) p + pDeriv (fun y => gm y p r) (Φ z) q -
              pDeriv (fun y => gm y p q) (Φ z) r)) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · simp only [Finset.mul_sum]
          trans ∑ k, ∑ p, ∑ q, ∑ m, jacMat Φ z u k * ((1 / 2 : ℝ) *
            ((pullMetric gm Φ z)⁻¹ k m *
              (2 * (pDeriv (fun w => jacMat Φ w p b) z a * gm (Φ z) p q * jacMat Φ z q m))))
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
        · simp only [Finset.mul_sum, Finset.sum_mul]
          trans ∑ k, ∑ p, ∑ q, ∑ r, ∑ m, jacMat Φ z u k * ((1 / 2 : ℝ) *
            ((pullMetric gm Φ z)⁻¹ k m * (jacMat Φ z p a * jacMat Φ z q b * jacMat Φ z r m *
              (pDeriv (fun y => gm y q r) (Φ z) p + pDeriv (fun y => gm y p r) (Φ z) q -
                pDeriv (fun y => gm y p q) (Φ z) r))))
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
    _ = pDeriv (fun w => jacMat Φ w u b) z a +
        ∑ p, ∑ q, jacMat Φ z p a * jacMat Φ z q b * christoffel gm (Φ z) u p q := by
        simp only [hkey, hginv, christoffel]; simp

/-- Riemann $(1,3)$-curvature transformation law under a local diffeomorphism $\Phi$. -/
lemma riemann13_pull {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {Φ : Euc n → Euc n}
    {z : Euc n} (hg : ∀ᶠ y in nhds (Φ z), (gm y).IsSymm ∧ (gm y).det ≠ 0 ∧
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v i j) y)
    (hΦ : ContDiffAt ℝ (⊤ : ℕ∞) Φ z) (hJd : (jacMat Φ z).det ≠ 0) (a b l c : Fin n) :
    riemann13 (pullMetric gm Φ) z a b l c =
      ∑ u, ∑ p, ∑ q, ∑ r, (jacMat Φ z)⁻¹ c u * jacMat Φ z p a * jacMat Φ z q b *
        jacMat Φ z r l * riemann13 gm (Φ z) p q r u := by
  have hΦc : ∀ p, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (Φ w).ofLp p) z := fun p =>
    (EuclideanSpace.proj p : Euc n →L[ℝ] ℝ).contDiff.contDiffAt.comp z hΦ
  have hJc : ∀ p d, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => jacMat Φ w p d) z := fun p d =>
    contDiffAt_pDeriv (hΦc p) d
  obtain ⟨hsym0, hgd0, hgc0⟩ := hg.self_of_nhds
  have hpc : ∀ d e, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => pullMetric gm Φ w d e) z := fun d e => by
    have hf : (fun w => pullMetric gm Φ w d e) =
        fun w => ∑ p, ∑ q, jacMat Φ w p d * gm (Φ w) p q * jacMat Φ w q e := by
      funext w; simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hf]
    exact ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
      ((hJc p d).mul ((hgc0 p q).comp z hΦ)).mul (hJc q e)
  have hpdet : (pullMetric gm Φ z).det ≠ 0 := by
    simp only [pullMetric, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJd hgd0) hJd
  have hJev : ∀ᶠ w in nhds z, (jacMat Φ w).det ≠ 0 :=
    (contDiffAt_det hJc).continuousAt.eventually_ne hJd
  have hΦev : ∀ᶠ w in nhds z, ContDiffAt ℝ (2 : ℕ∞) Φ w := ev_cd 2 hΦ
  have hgev : ∀ᶠ w in nhds z, (gm (Φ w)).IsSymm ∧ (gm (Φ w)).det ≠ 0 ∧
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v i j) (Φ w) :=
    hΦ.continuousAt.eventually hg
  have hJsym : ∀ p d e, pDeriv (fun w => jacMat Φ w p d) z e =
      pDeriv (fun w => jacMat Φ w p e) z d := fun p d e => pDeriv_comm (hΦc p) e d
  have hlaw : ∀ u : Fin n,
      ∑ k : Fin n, jacMat Φ z u k * riemann13 (pullMetric gm Φ) z a b l k =
        ∑ p, ∑ q, ∑ r, jacMat Φ z p a * jacMat Φ z q b * jacMat Φ z r l *
          riemann13 gm (Φ z) p q r u := fun u => by
    have hid : ∀ d e : Fin n,
        (fun w => ∑ k, jacMat Φ w u k * christoffel (pullMetric gm Φ) w k d e) =ᶠ[nhds z]
          fun w => pDeriv (fun v => jacMat Φ v u e) w d +
            ∑ p, ∑ q, jacMat Φ w p d * jacMat Φ w q e * christoffel gm (Φ w) u p q :=
      fun d e => (hgev.and (hΦev.and hJev)).mono fun w ⟨⟨hs, hd, hc⟩, hfw, hjw⟩ =>
        christoffel_pull_mul hc hs hd hfw hjw u d e
    have hdiff : ∀ d e f : Fin n,
        (∑ k, pDeriv (fun w => jacMat Φ w u k) z f * christoffel (pullMetric gm Φ) z k d e) +
          (∑ k, jacMat Φ z u k * pDeriv (fun w => christoffel (pullMetric gm Φ) w k d e) z f) =
        pDeriv (fun w => pDeriv (fun v => jacMat Φ v u e) w d) z f +
          ∑ p, ∑ q,
            ((pDeriv (fun w => jacMat Φ w p d) z f * jacMat Φ z q e +
              jacMat Φ z p d * pDeriv (fun w => jacMat Φ w q e) z f) *
                christoffel gm (Φ z) u p q +
             jacMat Φ z p d * jacMat Φ z q e *
               ∑ r, jacMat Φ z r f * pDeriv (fun y => christoffel gm y u p q) (Φ z) r) := by
      intro d e f
      have hG' : ∀ k, DifferentiableAt ℝ (fun w => christoffel (pullMetric gm Φ) w k d e) z :=
        fun k => (contDiffAt_christoffel hpc hpdet k d e).differentiableAt (by simp)
      have hG : ∀ p q, DifferentiableAt ℝ (fun y => christoffel gm y u p q) (Φ z) :=
        fun p q => (contDiffAt_christoffel hgc0 hgd0 u p q).differentiableAt (by simp)
      have hJd' : ∀ p c, DifferentiableAt ℝ (fun w => jacMat Φ w p c) z :=
        fun p c => (hJc p c).differentiableAt (by simp)
      have h := pDeriv_congr (hid d e) f
      rw [pDeriv_sum (f := fun k w => jacMat Φ w u k * christoffel (pullMetric gm Φ) w k d e) _ fun k _ => (hJd' u k).fun_mul (hG' k)] at h
      simp only [pDeriv_mul (hJd' u _) (hG' _), Finset.sum_add_distrib] at h
      have hGΦ : ∀ p q, DifferentiableAt ℝ (fun w => christoffel gm (Φ w) u p q) z :=
        fun p q => (hG p q).comp z (hΦ.differentiableAt (by simp))
      rw [h, pDeriv_add ((contDiffAt_pDeriv (hJc u e) d).differentiableAt (by simp))
        (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
          ((hJd' p d).fun_mul (hJd' q e)).fun_mul (hGΦ p q))]
      congr 1
      rw [pDeriv_sum (f := fun p w => ∑ q, jacMat Φ w p d * jacMat Φ w q e * christoffel gm (Φ w) u p q) _
        fun p _ => DifferentiableAt.fun_sum fun q _ => ((hJd' p d).fun_mul (hJd' q e)).fun_mul (hGΦ p q)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pDeriv_sum (f := fun q w => jacMat Φ w p d * jacMat Φ w q e * christoffel gm (Φ w) u p q) _
        fun q _ => ((hJd' p d).fun_mul (hJd' q e)).fun_mul (hGΦ p q)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [pDeriv_mul ((hJd' p d).fun_mul (hJd' q e)) (hGΦ p q),
          pDeriv_mul (hJd' p d) (hJd' q e),
          pDeriv_comp (hG p q) (hΦ.differentiableAt (by simp))]
    have h1 := hdiff b l a
    have h2 := hdiff a l b
    have hcommJ : pDeriv (fun w => pDeriv (fun v => jacMat Φ v u l) w b) z a =
        pDeriv (fun w => pDeriv (fun v => jacMat Φ v u l) w a) z b :=
      pDeriv_comm (hJc u l) a b
    have hsubJ : ∀ c d : Fin n, pDeriv (fun w => jacMat Φ w u c) z d =
        (∑ m, jacMat Φ z u m * christoffel (pullMetric gm Φ) z m d c) -
          ∑ p, ∑ r, jacMat Φ z p d * jacMat Φ z r c * christoffel gm (Φ z) u p r :=
      fun c d => eq_sub_of_add_eq (christoffel_pull_mul hgc0 hsym0 hgd0 (hΦ.of_le (WithTop.coe_le_coe.mpr le_top)) hJd u d c).symm
    have hJG : ∀ r d e : Fin n,
        ∑ k, jacMat Φ z r k * christoffel (pullMetric gm Φ) z k d e =
          pDeriv (fun w => jacMat Φ w r e) z d +
            ∑ p, ∑ q, jacMat Φ z p d * jacMat Φ z q e * christoffel gm (Φ z) r p q :=
      fun r d e => christoffel_pull_mul hgc0 hsym0 hgd0 (hΦ.of_le (WithTop.coe_le_coe.mpr le_top)) hJd r d e
    have hcross : ∀ d e f : Fin n,
        ∑ k, (∑ p, ∑ r, jacMat Φ z p f * jacMat Φ z r k * christoffel gm (Φ z) u p r) *
            christoffel (pullMetric gm Φ) z k d e =
          (∑ p, ∑ q, jacMat Φ z p f * pDeriv (fun w => jacMat Φ w q e) z d *
              christoffel gm (Φ z) u p q) +
            ∑ p, ∑ q, ∑ r, jacMat Φ z p f * jacMat Φ z q d * jacMat Φ z r e *
              ∑ s, christoffel gm (Φ z) u p s * christoffel gm (Φ z) s q r := by
      intro d e f
      trans ∑ p, ∑ s, jacMat Φ z p f * christoffel gm (Φ z) u p s *
          (∑ k, jacMat Φ z s k * christoffel (pullMetric gm Φ) z k d e)
      · simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun k _ => by ring
      · simp only [hJG, mul_add, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        · refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Finset.mul_sum]
          trans ∑ q, ∑ s, ∑ r, jacMat Φ z p f * christoffel gm (Φ z) u p s *
              (jacMat Φ z q d * jacMat Φ z r e * christoffel gm (Φ z) s q r)
          · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun q _ => Finset.sum_comm.trans
              (Finset.sum_congr rfl fun r _ => by
                exact Finset.sum_congr rfl fun s _ => by ring)
    have hlhs : (∑ k, jacMat Φ z u k * riemann13 (pullMetric gm Φ) z a b l k) =
        ((∑ k, pDeriv (fun w => jacMat Φ w u k) z a * christoffel (pullMetric gm Φ) z k b l) +
          ∑ k, jacMat Φ z u k * pDeriv (fun w => christoffel (pullMetric gm Φ) w k b l) z a) -
        ((∑ k, pDeriv (fun w => jacMat Φ w u k) z b * christoffel (pullMetric gm Φ) z k a l) +
          ∑ k, jacMat Φ z u k * pDeriv (fun w => christoffel (pullMetric gm Φ) w k a l) z b) +
        (∑ k, (∑ p, ∑ r, jacMat Φ z p a * jacMat Φ z r k * christoffel gm (Φ z) u p r) *
            christoffel (pullMetric gm Φ) z k b l) -
        (∑ k, (∑ p, ∑ r, jacMat Φ z p b * jacMat Φ z r k * christoffel gm (Φ z) u p r) *
            christoffel (pullMetric gm Φ) z k a l) := by
      simp only [riemann13, hsubJ, sub_mul, mul_add, mul_sub, Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have sw : ∀ d e : Fin n,
          ∑ k, ∑ m, jacMat Φ z u m * christoffel (pullMetric gm Φ) z m d k *
              christoffel (pullMetric gm Φ) z k e l =
            ∑ m, ∑ k, jacMat Φ z u m * (christoffel (pullMetric gm Φ) z m d k *
              christoffel (pullMetric gm Φ) z k e l) := fun d e => by
        rw [Finset.sum_comm]; simp only [mul_assoc]
      simp only [Finset.sum_mul, sw a b, sw b a]; ring
    have hcancel_ab : ∑ p, ∑ q, pDeriv (fun w => jacMat Φ w p b) z a * jacMat Φ z q l *
          christoffel gm (Φ z) u p q =
        ∑ p, ∑ q, pDeriv (fun w => jacMat Φ w p a) z b * jacMat Φ z q l *
          christoffel gm (Φ z) u p q :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hJsym p b a]
    have hdG_swap : ∀ d e : Fin n,
        ∑ q, ∑ r, jacMat Φ z q d * jacMat Φ z r l *
            ∑ p, jacMat Φ z p e * pDeriv (fun y => christoffel gm y u q r) (Φ z) p =
          ∑ p, ∑ q, ∑ r, jacMat Φ z p e * jacMat Φ z q d * jacMat Φ z r l *
            pDeriv (fun y => christoffel gm y u q r) (Φ z) p := fun d e => by
      simp only [Finset.mul_sum]
      trans ∑ q, ∑ p, ∑ r, jacMat Φ z q d * jacMat Φ z r l *
          (jacMat Φ z p e * pDeriv (fun y => christoffel gm y u q r) (Φ z) p)
      · exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => by ring
    have hGG_swap : ∑ q, ∑ p, ∑ r, jacMat Φ z q b * jacMat Φ z p a * jacMat Φ z r l *
          ∑ s, christoffel gm (Φ z) u q s * christoffel gm (Φ z) s p r =
        ∑ p, ∑ q, ∑ r, jacMat Φ z p a * jacMat Φ z q b * jacMat Φ z r l *
          ∑ s, christoffel gm (Φ z) u q s * christoffel gm (Φ z) s p r := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => by ring
    have hdG_ab : ∑ p, ∑ r, jacMat Φ z p a * jacMat Φ z r l *
          ∑ q, jacMat Φ z q b * pDeriv (fun y => christoffel gm y u p r) (Φ z) q =
        ∑ p, ∑ q, ∑ r, jacMat Φ z p a * jacMat Φ z q b * jacMat Φ z r l *
          pDeriv (fun y => christoffel gm y u p r) (Φ z) q :=
      Finset.sum_congr rfl fun p _ => by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hlhs, h1, h2, hcross b l a, hcross a l b, hcommJ]
    simp only [add_mul, Finset.sum_add_distrib, hcancel_ab, hdG_swap b a, hdG_ab, hGG_swap]
    simp only [riemann13, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    ring
  have hJinv : (jacMat Φ z)⁻¹ * jacMat Φ z = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJd)
  calc riemann13 (pullMetric gm Φ) z a b l c
      = ∑ u, (jacMat Φ z)⁻¹ c u *
          (∑ k, jacMat Φ z u k * riemann13 (pullMetric gm Φ) z a b l k) := by
        have hd : ∀ k, ∑ u, (jacMat Φ z)⁻¹ c u * jacMat Φ z u k = if c = k then 1 else 0 :=
          fun k => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJinv c) k
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        simp only [← mul_assoc, ← Finset.sum_mul, hd]; simp
    _ = ∑ u, ∑ p, ∑ q, ∑ r, (jacMat Φ z)⁻¹ c u * jacMat Φ z p a * jacMat Φ z q b *
          jacMat Φ z r l * riemann13 gm (Φ z) p q r u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hlaw u]; simp only [Finset.mul_sum, mul_assoc]

/-- Ricci tensor covariance $\operatorname{Ric}(\Phi^* g) = J^{\mathsf{T}} \operatorname{Ric}(g) J$. -/
lemma ricciCoord_pull {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {Φ : Euc n → Euc n}
    {z : Euc n} (hg : ∀ᶠ y in nhds (Φ z), (gm y).IsSymm ∧ (gm y).det ≠ 0 ∧
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v i j) y)
    (hΦ : ContDiffAt ℝ (⊤ : ℕ∞) Φ z) (hJd : (jacMat Φ z).det ≠ 0) (b l : Fin n) :
    ricciCoord (pullMetric gm Φ) z b l =
      ∑ q, ∑ r, jacMat Φ z q b * jacMat Φ z r l * ricciCoord gm (Φ z) q r := by
  have hJJi : jacMat Φ z * (jacMat Φ z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJd)
  have hd : ∀ p u, ∑ a, jacMat Φ z p a * (jacMat Φ z)⁻¹ a u = if p = u then 1 else 0 :=
    fun p u => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJJi p) u
  simp only [ricciCoord, riemann13_pull hg hΦ hJd]
  trans ∑ p, ∑ u, (∑ a, jacMat Φ z p a * (jacMat Φ z)⁻¹ a u) *
      (∑ q, ∑ r, jacMat Φ z q b * jacMat Φ z r l * riemann13 gm (Φ z) p q r u)
  · have sw5 : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
        (∑ a, ∑ u, ∑ p, ∑ q, ∑ r, F a u p q r) = ∑ p, ∑ u, ∑ q, ∑ r, ∑ a, F a u p q r := fun F => by
      trans ∑ u, ∑ p, ∑ q, ∑ r, ∑ a, F a u p q r
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
      · exact Finset.sum_comm
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sw5]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun a _ => by ring
  · simp only [hd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    trans ∑ q, ∑ r, ∑ p, jacMat Φ z q b * jacMat Φ z r l * riemann13 gm (Φ z) p q r p
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
    · exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
        (Finset.mul_sum _ _ _).symm

/-- Local squared norm $|\operatorname{Ric}|_g^2 = g^{ja} g^{lb} \operatorname{Ric}_{jl}
\operatorname{Ric}_{ab}$ and scalar curvature $\operatorname{Scal}_g = g^{ab}\operatorname{Ric}_{ab}$. -/
noncomputable def ricNormSq {n : ℕ} (gm : Euc n → Matrix (Fin n) (Fin n) ℝ) (y : Euc n) : ℝ :=
  ∑ j, ∑ a, ∑ l, ∑ b, (gm y)⁻¹ j a * (gm y)⁻¹ l b * ricciCoord gm y j l * ricciCoord gm y a b

noncomputable def scalCoord {n : ℕ} (gm : Euc n → Matrix (Fin n) (Fin n) ℝ) (y : Euc n) : ℝ :=
  ∑ a, ∑ b, (gm y)⁻¹ a b * ricciCoord gm y a b

noncomputable def rmNormSq {n : ℕ} (gm : Euc n → Matrix (Fin n) (Fin n) ℝ) (y : Euc n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ i', ∑ j', ∑ k', ∑ l',
    (gm y)⁻¹ i i' * (gm y)⁻¹ j j' * (gm y)⁻¹ k k' * (gm y)⁻¹ l l' *
      riemann04 gm y i j k l * riemann04 gm y i' j' k' l'

lemma ricNormSq_pull {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {Φ : Euc n → Euc n}
    {z : Euc n} (hg : ∀ᶠ y in nhds (Φ z), (gm y).IsSymm ∧ (gm y).det ≠ 0 ∧
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v i j) y)
    (hΦ : ContDiffAt ℝ (⊤ : ℕ∞) Φ z) (hJd : (jacMat Φ z).det ≠ 0) :
    ricNormSq (pullMetric gm Φ) z = ricNormSq gm (Φ z) := by
  let J := jacMat Φ z; let G := gm (Φ z)
  let Rc := Matrix.of (ricciCoord gm (Φ z))
  let Rc' := Matrix.of (ricciCoord (pullMetric gm Φ) z)
  have htr : ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
      ∑ j, ∑ a, ∑ l, ∑ b, A j a * A l b * B j l * B a b = (A * B * (A.transpose * B.transpose)).trace := by
    intro A B
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    trans ∑ l, ∑ a, ∑ b, A j a * A l b * B j l * B a b
    · exact Finset.sum_comm
    trans ∑ l, ∑ b, ∑ a, A j a * A l b * B j l * B a b
    · exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun a _ => by ring
  obtain ⟨_, hgd0, _⟩ := hg.self_of_nhds
  have hRc' : Rc' = J.transpose * Rc * J := Matrix.ext fun b l => by
    simp only [Rc', Rc, Matrix.of_apply, ricciCoord_pull hg hΦ hJd, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
  have huJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hJd
  have huJt : IsUnit J.transpose.det := by rw [Matrix.det_transpose]; exact huJ
  have h1 : (pullMetric gm Φ z)⁻¹ * Rc' = J⁻¹ * (G⁻¹ * Rc) * J := by
    rw [pullMetric_inv hgd0 hJd, hRc', Matrix.transpose_nonsing_inv]
    change J⁻¹ * G⁻¹ * J.transpose⁻¹ * (J.transpose * Rc * J) = _
    calc J⁻¹ * G⁻¹ * J.transpose⁻¹ * (J.transpose * Rc * J)
        = J⁻¹ * G⁻¹ * (J.transpose⁻¹ * J.transpose) * Rc * J := by simp only [Matrix.mul_assoc]
      _ = J⁻¹ * (G⁻¹ * Rc) * J := by
          rw [Matrix.nonsing_inv_mul _ huJt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (pullMetric gm Φ z)⁻¹.transpose * Rc'.transpose =
      J⁻¹ * (G⁻¹.transpose * Rc.transpose) * J := by
    rw [pullMetric_inv hgd0 hJd, hRc']
    have hpullt : (J⁻¹ * G⁻¹ * J⁻¹.transpose).transpose = J⁻¹ * G⁻¹.transpose * J.transpose⁻¹ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
        Matrix.mul_assoc]
    have hrct : (J.transpose * Rc * J).transpose = J.transpose * Rc.transpose * J := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    change (J⁻¹ * G⁻¹ * J⁻¹.transpose).transpose * (J.transpose * Rc * J).transpose = _
    rw [hpullt, hrct]
    calc J⁻¹ * G⁻¹.transpose * J.transpose⁻¹ * (J.transpose * Rc.transpose * J)
        = J⁻¹ * G⁻¹.transpose * (J.transpose⁻¹ * J.transpose) * Rc.transpose * J := by
          simp only [Matrix.mul_assoc]
      _ = J⁻¹ * (G⁻¹.transpose * Rc.transpose) * J := by
          rw [Matrix.nonsing_inv_mul _ huJt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  simp only [ricNormSq]
  change (∑ j, ∑ a, ∑ l, ∑ b, _ * _ * Rc' j l * Rc' a b) =
    ∑ j, ∑ a, ∑ l, ∑ b, G⁻¹ j a * G⁻¹ l b * Rc j l * Rc a b
  rw [htr, htr, h1, h2]
  calc (J⁻¹ * (G⁻¹ * Rc) * J * (J⁻¹ * (G⁻¹.transpose * Rc.transpose) * J)).trace
      = (J⁻¹ * (G⁻¹ * Rc) * (J * J⁻¹) * (G⁻¹.transpose * Rc.transpose) * J).trace := by
        simp only [Matrix.mul_assoc]
    _ = (J * (J⁻¹ * ((G⁻¹ * Rc) * (G⁻¹.transpose * Rc.transpose)))).trace := by
        rw [Matrix.mul_nonsing_inv _ huJ, Matrix.mul_one]
        simpa only [Matrix.mul_assoc] using
          Matrix.trace_mul_comm (J⁻¹ * (G⁻¹ * Rc) * (G⁻¹.transpose * Rc.transpose)) J
    _ = (G⁻¹ * Rc * (G⁻¹.transpose * Rc.transpose)).trace := by
        rw [← Matrix.mul_assoc J J⁻¹, Matrix.mul_nonsing_inv _ huJ, Matrix.one_mul]

lemma scalCoord_pull {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {Φ : Euc n → Euc n}
    {z : Euc n} (hg : ∀ᶠ y in nhds (Φ z), (gm y).IsSymm ∧ (gm y).det ≠ 0 ∧
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v i j) y)
    (hΦ : ContDiffAt ℝ (⊤ : ℕ∞) Φ z) (hJd : (jacMat Φ z).det ≠ 0) :
    scalCoord (pullMetric gm Φ) z = scalCoord gm (Φ z) := by
  let J := jacMat Φ z; let G := gm (Φ z)
  let Rc := Matrix.of (ricciCoord gm (Φ z))
  let Rc' := Matrix.of (ricciCoord (pullMetric gm Φ) z)
  obtain ⟨_, hgd0, _⟩ := hg.self_of_nhds
  have huJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hJd
  have huJt : IsUnit J.transpose.det := by rw [Matrix.det_transpose]; exact huJ
  have htr : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      ∑ a, ∑ b, A a b * B a b = (A * B.transpose).trace := fun A B => by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  have hRc' : Rc'.transpose = J.transpose * Rc.transpose * J := Matrix.ext fun l b => by
    simp only [Rc', Rc, Matrix.transpose_apply, Matrix.of_apply, ricciCoord_pull hg hΦ hJd,
      Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring
  change (∑ a, ∑ b, (pullMetric gm Φ z)⁻¹ a b * Rc' a b) = ∑ a, ∑ b, G⁻¹ a b * Rc a b
  rw [htr, htr, pullMetric_inv hgd0 hJd, hRc', Matrix.transpose_nonsing_inv]
  calc (J⁻¹ * G⁻¹ * J.transpose⁻¹ * (J.transpose * Rc.transpose * J)).trace
      = (J⁻¹ * (G⁻¹ * (J.transpose⁻¹ * J.transpose) * Rc.transpose) * J).trace := by
        simp only [Matrix.mul_assoc]
    _ = (J * (J⁻¹ * (G⁻¹ * Rc.transpose))).trace := by
        rw [Matrix.nonsing_inv_mul _ huJt, Matrix.mul_one]
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (J⁻¹ * (G⁻¹ * Rc.transpose)) J
    _ = (G⁻¹ * Rc.transpose).trace := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huJ, Matrix.one_mul]

lemma riemann04_pull {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {Φ : Euc n → Euc n}
    {z : Euc n} (hg : ∀ᶠ y in nhds (Φ z), (gm y).IsSymm ∧ (gm y).det ≠ 0 ∧
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v i j) y)
    (hΦ : ContDiffAt ℝ (⊤ : ℕ∞) Φ z) (hJd : (jacMat Φ z).det ≠ 0) (a b k l : Fin n) :
    riemann04 (pullMetric gm Φ) z a b k l =
      ∑ p, ∑ q, ∑ s, ∑ r, jacMat Φ z p a * jacMat Φ z q b * jacMat Φ z s k *
        jacMat Φ z r l * riemann04 gm (Φ z) p q s r := by
  have hJJi : jacMat Φ z * (jacMat Φ z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJd)
  have hd : ∀ t u, ∑ c, jacMat Φ z t c * (jacMat Φ z)⁻¹ c u = if t = u then 1 else 0 :=
    fun t u => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJJi t) u
  have hpm : ∀ c, pullMetric gm Φ z k c =
      ∑ s, ∑ t, jacMat Φ z s k * gm (Φ z) s t * jacMat Φ z t c := fun c => by
    simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simp only [riemann04, riemann13_pull hg hΦ hJd, hpm]
  trans ∑ p, ∑ q, ∑ s, ∑ r, ∑ u, ∑ t,
      (∑ c, jacMat Φ z t c * (jacMat Φ z)⁻¹ c u) *
        (jacMat Φ z p a * jacMat Φ z q b * jacMat Φ z s k * jacMat Φ z r l *
          gm (Φ z) s t * riemann13 gm (Φ z) p q r u)
  · simp only [Finset.sum_mul, Finset.mul_sum]
    have sw7 : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
        (∑ c, ∑ u, ∑ p, ∑ q, ∑ r, ∑ s, ∑ t, F c u p q r s t) =
        ∑ p, ∑ q, ∑ s, ∑ r, ∑ u, ∑ t, ∑ c, F c u p q r s t := fun F => by
      trans ∑ u, ∑ p, ∑ q, ∑ r, ∑ s, ∑ t, ∑ c, F c u p q r s t
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      trans ∑ p, ∑ q, ∑ r, ∑ u, ∑ s, ∑ t, ∑ c, F c u p q r s t
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        trans ∑ r, ∑ s, ∑ u, ∑ t, ∑ c, F c u p q r s t
        · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · exact Finset.sum_comm
    rw [sw7]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun c _ => by ring
  · simp only [hd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring

/-- Every symmetric positive-definite $n \times n$ real matrix admits an orthonormal frame
$V$ with $V M V^{\mathsf{T}} = I_n$ (equivalently $A = V^{\mathsf{T}}$ satisfies $A^{\mathsf{T}} M A = I_n$). -/
lemma exists_orthFrame {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hpos : M.PosDef) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ, V * M * V.transpose = 1 ∧ V.det ≠ 0 := by
  have hH : M.IsHermitian := hpos.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i => (Real.sqrt (hH.eigenvalues i))⁻¹
  let V : Matrix (Fin n) (Fin n) ℝ := D * U.transpose
  have hpos_ev : ∀ i, 0 < hH.eigenvalues i := hpos.eigenvalues_pos
  have hstarU : star U = U.transpose := by ext i j; rfl
  have hspec : M = U * Matrix.diagonal hH.eigenvalues * U.transpose := by
    have hs : M = U * Matrix.diagonal (algebraMap ℝ ℝ ∘ hH.eigenvalues) * star U :=
      hH.spectral_theorem
    rw [hstarU] at hs; exact hs
  have hUtU : U.transpose * U = 1 := by
    rw [← hstarU]; exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hVMVt : V * M * V.transpose = 1 := by
    have hDt : D.transpose = D := Matrix.diagonal_transpose _
    simp only [V, Matrix.transpose_mul, Matrix.transpose_transpose, hDt]
    rw [hspec]
    calc D * U.transpose * (U * Matrix.diagonal hH.eigenvalues * U.transpose) * (U * D)
        = D * ((U.transpose * U) * Matrix.diagonal hH.eigenvalues * (U.transpose * U)) * D := by
          simp only [Matrix.mul_assoc]
      _ = D * Matrix.diagonal hH.eigenvalues * D := by
          rw [hUtU, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by
          simp only [D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext i
          have hsq : Real.sqrt (hH.eigenvalues i) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (hpos_ev i))
          field_simp [hsq]; exact (Real.sq_sqrt (le_of_lt (hpos_ev i))).symm
  have hVd : V.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hVMVt
    simp [Matrix.det_mul, h0] at this
  exact ⟨V, hVMVt, hVd⟩

/-- Quadratic normal-coordinate map at $y_0$: $\Phi(0) = y_0$, $J(0) = A$,
$(\Phi^* g)(0) = I_n$, $\partial_k (\Phi^* g)_{ab}(0) = 0$, $\Gamma(\Phi^* g)(0) = 0$. -/
lemma exists_normalCoords {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {y₀ : Euc n}
    (hg : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => gm y i j) y₀)
    (hsym : ∀ᶠ y in nhds y₀, (gm y).IsSymm)
    (hpos : (gm y₀).PosDef) :
    ∃ Φ : Euc n → Euc n, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ Φ 0 = y₀ ∧ (jacMat Φ 0).det ≠ 0 ∧
      pullMetric gm Φ 0 = 1 ∧
      (∀ k a b : Fin n, pDeriv (fun w => pullMetric gm Φ w a b) 0 k = 0) ∧
      (∀ k a b : Fin n, christoffel (pullMetric gm Φ) 0 k a b = 0) := by
  obtain ⟨V, hVMVt, hVd⟩ := exists_orthFrame hpos
  let A : Matrix (Fin n) (Fin n) ℝ := V.transpose
  have hAd : A.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hAtMA : A.transpose * gm y₀ * A = 1 := by simpa [A] using hVMVt
  let Φ₁ : Euc n → Euc n := fun w =>
    WithLp.toLp 2 fun m => y₀.ofLp m + ∑ a, A m a * w.ofLp a
  have hΦ₁_diff : ContDiff ℝ (⊤ : ℕ∞) Φ₁ :=
    contDiff_toLp fun m => contDiff_const.add <|
      ContDiff.sum fun a _ => contDiff_const.mul (EuclideanSpace.proj a : Euc n →L[ℝ] ℝ).contDiff
  have hJ₁ : ∀ w, jacMat Φ₁ w = A := fun w => Matrix.ext fun m a => by
    have hf : (fun u : Euc n => (Φ₁ u).ofLp m) = fun u => y₀.ofLp m + ∑ b, A m b * u.ofLp b := rfl
    have hpd : ∀ b : Fin n, DifferentiableAt ℝ (fun u : Euc n => A m b * u.ofLp b) w :=
      fun b => ((EuclideanSpace.proj b : Euc n →L[ℝ] ℝ).differentiableAt (x := w)).const_mul (A m b)
    rw [jacMat, Matrix.of_apply, hf, pDeriv_add (differentiableAt_const _)
      (DifferentiableAt.fun_sum fun b _ => hpd b), pDeriv_const, zero_add,
      pDeriv_sum (f := fun b u => A m b * u.ofLp b) _ fun b _ => hpd b]
    simp [pDeriv_const_mul, pDeriv_coord]
  let g₁ := pullMetric gm Φ₁
  have hg₁_0 : g₁ 0 = 1 := by
    have h0 : Φ₁ 0 = y₀ := by ext m; simp [Φ₁]
    simp [g₁, pullMetric, hJ₁, h0, hAtMA]
  let Γ₀ := christoffel g₁ 0
  let Ψ : Euc n → Euc n := fun z =>
    WithLp.toLp 2 fun a => z.ofLp a - (1 / 2 : ℝ) * ∑ b, ∑ c, Γ₀ a b c * z.ofLp b * z.ofLp c
  have hΨ_diff : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    contDiff_toLp fun a =>
      (EuclideanSpace.proj a : Euc n →L[ℝ] ℝ).contDiff.sub <| contDiff_const.mul <|
        ContDiff.sum fun b _ => ContDiff.sum fun c _ =>
          (contDiff_const.mul (EuclideanSpace.proj b : Euc n →L[ℝ] ℝ).contDiff).mul
            (EuclideanSpace.proj c : Euc n →L[ℝ] ℝ).contDiff
  have hΓsym : ∀ a b c, Γ₀ a c b = Γ₀ a b c := fun a b c => by
    have h0 : Φ₁ 0 = y₀ := by ext m; simp [Φ₁]
    have hsym_ev : (fun z => g₁ z c b) =ᶠ[nhds 0] fun z => g₁ z b c :=
      (hΦ₁_diff.continuous.continuousAt.eventually (by rwa [h0] : ∀ᶠ y in nhds (Φ₁ 0), (gm y).IsSymm)).mono
        fun z hz => by
          have ht : (g₁ z).transpose = g₁ z := by
            simp only [g₁, pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.mul_assoc, hz.eq]
          exact congrFun (congrFun ht b) c
    exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun m _ => by
      rw [pDeriv_congr hsym_ev]; ring)
  have hJΨ : ∀ z a d, jacMat Ψ z a d = (if d = a then 1 else 0) -
      ∑ b, Γ₀ a d b * z.ofLp b := fun z a d => by
    let pr : ∀ i, Euc n →L[ℝ] ℝ := EuclideanSpace.proj
    have hf : (fun u : Euc n => (Ψ u).ofLp a) =
        fun u => u.ofLp a - (1 / 2 : ℝ) * ∑ b, ∑ c, Γ₀ a b c * u.ofLp b * u.ofLp c := rfl
    have hterm : ∀ b c : Fin n, DifferentiableAt ℝ (fun u : Euc n => Γ₀ a b c * u.ofLp b * u.ofLp c) z :=
      fun b c => (((pr b).differentiableAt (x := z)).const_mul (Γ₀ a b c)).fun_mul ((pr c).differentiableAt (x := z))
    rw [jacMat, Matrix.of_apply, hf, pDeriv_sub (f := fun u : Euc n => u.ofLp a) (pr a).differentiableAt
      ((DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun c _ => hterm b c).const_mul (1 / 2 : ℝ)),
      pDeriv_coord, pDeriv_const_mul,
      pDeriv_sum (f := fun b u => ∑ c, Γ₀ a b c * u.ofLp b * u.ofLp c) _
        fun b _ => DifferentiableAt.fun_sum fun c _ => hterm b c]
    congr 1
    have hsc : ∑ b, pDeriv (fun u : Euc n => ∑ c, Γ₀ a b c * u.ofLp b * u.ofLp c) z d =
        (∑ c, Γ₀ a d c * z.ofLp c) + (∑ b, Γ₀ a b d * z.ofLp b) := by
      trans ∑ b, ∑ c, (Γ₀ a b c * (if d = b then 1 else 0) * z.ofLp c +
          Γ₀ a b c * z.ofLp b * (if d = c then 1 else 0))
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [pDeriv_sum (f := fun c u => Γ₀ a b c * u.ofLp b * u.ofLp c) _ fun c _ => hterm b c]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [pDeriv_mul (f := fun u : Euc n => Γ₀ a b c * u.ofLp b)
              (g := fun u : Euc n => u.ofLp c)
              ((pr b).differentiableAt.const_mul (Γ₀ a b c)) (pr c).differentiableAt,
          pDeriv_const_mul, pDeriv_coord, pDeriv_coord]
      · simp [Finset.sum_add_distrib]
    rw [hsc]
    have hsw : ∑ b, Γ₀ a b d * z.ofLp b = ∑ b, Γ₀ a d b * z.ofLp b :=
      Finset.sum_congr rfl fun b _ => by rw [hΓsym a d b]
    rw [hsw]; ring
  have hJΨ0 : jacMat Ψ 0 = 1 := Matrix.ext fun a d => by
    simp [hJΨ, Matrix.one_apply, eq_comm]
  have hdJΨ0 : ∀ a d k, pDeriv (fun w => jacMat Ψ w a d) 0 k = -Γ₀ a d k := fun a d k => by
    have hf : (fun w => jacMat Ψ w a d) =
        fun w => (if d = a then 1 else 0) - ∑ b, Γ₀ a d b * w.ofLp b :=
      funext fun w => hJΨ w a d
    have htb : ∀ b : Fin n, DifferentiableAt ℝ (fun w : Euc n => Γ₀ a d b * w.ofLp b) 0 :=
      fun b => ((EuclideanSpace.proj b : Euc n →L[ℝ] ℝ).differentiableAt (x := 0)).const_mul (Γ₀ a d b)
    rw [hf, pDeriv_sub (differentiableAt_const _) (DifferentiableAt.fun_sum fun b _ => htb b),
      pDeriv_const, zero_sub,
      pDeriv_sum (f := fun b w => Γ₀ a d b * w.ofLp b) _ fun b _ => htb b]
    simp [pDeriv_const_mul, pDeriv_coord]
  let Φ : Euc n → Euc n := Φ₁ ∘ Ψ
  have hΦ_diff : ContDiff ℝ (⊤ : ℕ∞) Φ := hΦ₁_diff.comp hΨ_diff
  have hΨ0 : Ψ 0 = 0 := by ext a; simp [Ψ]
  have hΦ₁0 : Φ₁ 0 = y₀ := by ext m; simp [Φ₁]
  have hΦ0 : Φ 0 = y₀ := by simp [Φ, hΨ0, hΦ₁0]
  have hJΦ : ∀ z, jacMat Φ z = A * jacMat Ψ z := fun z => Matrix.ext fun m d => by
    let f1 : Euc n → ℝ := fun u => (Φ₁ u).ofLp m
    change pDeriv (fun w => f1 (Ψ w)) z d = _
    rw [pDeriv_comp (f := f1) (Φ := Ψ)
        (((EuclideanSpace.proj m : Euc n →L[ℝ] ℝ).contDiff.comp
          hΦ₁_diff).contDiffAt.differentiableAt (by simp))
        (hΨ_diff.contDiffAt.differentiableAt (by simp))]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : pDeriv (fun u => (Φ₁ u).ofLp m) (Ψ z) a = A m a := by
      rw [← hJ₁ (Ψ z)]; rfl
    rw [this, mul_comm]
  have hJΦ0 : jacMat Φ 0 = A := by rw [hJΦ 0, hJΨ0, Matrix.mul_one]
  have hpull_eq : pullMetric gm Φ = pullMetric g₁ Ψ := funext fun z => by
    simp only [pullMetric, g₁, Φ, Function.comp_apply, hJΦ, hJ₁, Matrix.transpose_mul,
      Matrix.mul_assoc]
  have hp0 : pullMetric gm Φ 0 = 1 := by
    rw [hpull_eq]; simp [pullMetric, hJΨ0, hΨ0, hg₁_0]
  have hg₁_sym : ∀ a b, g₁ 0 b a = g₁ 0 a b := fun a b => by
    rw [hg₁_0]; simp [Matrix.one_apply, eq_comm]
  have hg₁_diff : ∀ a b, DifferentiableAt ℝ (fun u => g₁ u a b) 0 := fun a b => by
    have hf : (fun u => g₁ u a b) = fun u => ∑ p, ∑ q, A p a * gm (Φ₁ u) p q * A q b :=
      funext fun u => by
        simp only [g₁, pullMetric, hJ₁, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact Finset.sum_comm
    rw [hf]
    exact DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
      (((differentiableAt_const (A p a)).fun_mul
        (DifferentiableAt.comp (g := fun v => gm v p q) (f := Φ₁) 0
          (by rw [hΦ₁0]; exact (hg p q).differentiableAt (by simp))
          (hΦ₁_diff.contDiffAt.differentiableAt (by simp)))).fun_mul
        (differentiableAt_const (A q b)))
  have hdp0 : ∀ k a b : Fin n, pDeriv (fun w => pullMetric gm Φ w a b) 0 k = 0 := by
    intro k a b
    have hf : (fun w => pullMetric gm Φ w a b) =
        fun w => ∑ p, ∑ q, jacMat Ψ w p a * g₁ (Ψ w) p q * jacMat Ψ w q b :=
      funext fun w => by
        rw [hpull_eq]; simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact Finset.sum_comm
    have hJd' : ∀ p c, DifferentiableAt ℝ (fun w => jacMat Ψ w p c) 0 := fun p c =>
      (contDiffAt_pDeriv ((EuclideanSpace.proj p : Euc n →L[ℝ] ℝ).contDiff.contDiffAt.comp 0
        hΨ_diff.contDiffAt) c).differentiableAt (by simp)
    have hgd' : ∀ p q, DifferentiableAt ℝ (fun w => g₁ (Ψ w) p q) 0 := fun p q =>
      DifferentiableAt.comp (g := fun u => g₁ u p q) (f := Ψ) 0
        (by rw [hΨ0]; exact hg₁_diff p q) (hΨ_diff.contDiffAt.differentiableAt (by simp))
    rw [hf, pDeriv_sum (f := fun p w => ∑ q, jacMat Ψ w p a * g₁ (Ψ w) p q * jacMat Ψ w q b) _
      fun p _ => DifferentiableAt.fun_sum fun q _ =>
        ((hJd' p a).fun_mul (hgd' p q)).fun_mul (hJd' q b)]
    trans ∑ p, ∑ q, (-Γ₀ p a k * (1 : Matrix (Fin n) (Fin n) ℝ) p q *
          (1 : Matrix (Fin n) (Fin n) ℝ) q b +
        (1 : Matrix (Fin n) (Fin n) ℝ) p a * (1 : Matrix (Fin n) (Fin n) ℝ) p q * (-Γ₀ q b k) +
        (1 : Matrix (Fin n) (Fin n) ℝ) p a * (1 : Matrix (Fin n) (Fin n) ℝ) q b *
          ∑ r, (1 : Matrix (Fin n) (Fin n) ℝ) r k * pDeriv (fun u => g₁ u p q) 0 r)
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [pDeriv_sum (f := fun q w => jacMat Ψ w p a * g₁ (Ψ w) p q * jacMat Ψ w q b) _
        fun q _ => ((hJd' p a).fun_mul (hgd' p q)).fun_mul (hJd' q b)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [pDeriv_mul ((hJd' p a).fun_mul (hgd' p q)) (hJd' q b),
        pDeriv_mul (hJd' p a) (hgd' p q),
        pDeriv_comp (f := fun u => g₁ u p q) (by rw [hΨ0]; exact hg₁_diff p q)
          (hΨ_diff.contDiffAt.differentiableAt (by simp)),
        hdJΨ0, hdJΨ0, hJΨ0, hΨ0, hg₁_0]; ring
    · simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hΓ : ∀ c d e, Γ₀ c d e = (1 / 2 : ℝ) *
          (pDeriv (fun u => g₁ u e c) 0 d + pDeriv (fun u => g₁ u d c) 0 e -
            pDeriv (fun u => g₁ u d e) 0 c) := fun c d e => by
        simp [Γ₀, christoffel, hg₁_0, Matrix.one_apply]
      have hsym_g1 : ∀ c d e, pDeriv (fun u => g₁ u d c) 0 e = pDeriv (fun u => g₁ u c d) 0 e := by
        intro c d e; apply pDeriv_congr
        refine (hΦ₁_diff.continuous.continuousAt.eventually (by rwa [hΦ₁0])).mono fun u hu => ?_
        have ht : (g₁ u).transpose = g₁ u := by
          simp only [g₁, pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose, hu.eq,
            Matrix.mul_assoc]
        exact congrFun (congrFun ht c) d
      let _ := hg₁_sym
      rw [hΓ b a k, hΓ a b k, hsym_g1 b a k, hsym_g1 b k a, hsym_g1 k b a, hsym_g1 k a b]; ring
  have hΓ0 : ∀ k a b, christoffel (pullMetric gm Φ) 0 k a b = 0 := fun k a b => by
    simp [christoffel, hp0, hdp0]
  exact ⟨Φ, hΦ_diff, hΦ0, by rwa [hJΦ0], hp0, hdp0, hΓ0⟩

/-! ### Section 4: Contracted second Bianchi identity and Bochner–Lichnerowicz evolution -/

/-- Covariant derivative $(\nabla_a \operatorname{Ric})_{bl} = \partial_a \operatorname{Ric}_{bl}
- \sum_k (\Gamma^k_{ab}\operatorname{Ric}_{kl} + \Gamma^k_{al}\operatorname{Ric}_{bk})$. -/
noncomputable def covDerivRic {n : ℕ} (gm : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (y : Euc n) (a b l : Fin n) : ℝ :=
  pDeriv (fun z => ricciCoord gm z b l) y a -
    ∑ k : Fin n, (christoffel gm y k a b * ricciCoord gm y k l +
      christoffel gm y k a l * ricciCoord gm y b k)

/-- Bianchi $1$-form $\beta_l = \sum_{a,b} g^{ab}(\nabla_a \operatorname{Ric})_{bl}
- \tfrac{1}{2}\partial_l \operatorname{Scal}_g$. -/
noncomputable def bianchiForm {n : ℕ} (gm : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (y : Euc n) (l : Fin n) : ℝ :=
  (∑ a : Fin n, ∑ b : Fin n, (gm y)⁻¹ a b * covDerivRic gm y a b l) -
    (1 / 2 : ℝ) * pDeriv (scalCoord gm) y l

lemma riemann04_normal {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hg : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gm z i j) y)
    (h1 : gm y = 1) (hd1 : ∀ k a b, pDeriv (fun z => gm z a b) y k = 0)
    (i j k l : Fin n) :
    riemann04 gm y i j k l = (1 / 2 : ℝ) *
      (pDeriv (fun z => pDeriv (fun w => gm w j k) z l) y i +
       pDeriv (fun z => pDeriv (fun w => gm w i l) z k) y j -
       pDeriv (fun z => pDeriv (fun w => gm w j l) z k) y i -
       pDeriv (fun z => pDeriv (fun w => gm w i k) z l) y j) := by
  have hdet : (gm y).det ≠ 0 := by rw [h1, Matrix.det_one]; exact one_ne_zero
  have hΓ : ∀ c a b, christoffel gm y c a b = 0 := fun c a b => by simp [christoffel, h1, hd1]
  have hdΓ : ∀ p c a b, pDeriv (fun z => christoffel gm z c a b) y p =
      (1 / 2 : ℝ) * (pDeriv (fun z => pDeriv (fun w => gm w b c) z a) y p +
        pDeriv (fun z => pDeriv (fun w => gm w a c) z b) y p -
        pDeriv (fun z => pDeriv (fun w => gm w a b) z c) y p) := by
    intro p c a b
    let br : Fin n → Euc n → ℝ := fun m z =>
      pDeriv (fun w => gm w b m) z a + pDeriv (fun w => gm w a m) z b -
        pDeriv (fun w => gm w a b) z m
    have hbr_d : ∀ m, DifferentiableAt ℝ (br m) y := fun m =>
      (((contDiffAt_pDeriv (hg b m) a).add (contDiffAt_pDeriv (hg a m) b)).sub
        (contDiffAt_pDeriv (hg a b) m)).differentiableAt (by simp)
    have hbr0 : ∀ m, br m y = 0 := fun m => by simp [br, hd1]
    have hinv_d : ∀ m, DifferentiableAt ℝ (fun z => (gm z)⁻¹ c m) y :=
      fun m => (contDiffAt_inv hg hdet c m).differentiableAt (by simp)
    change pDeriv (fun z => (1 / 2 : ℝ) * ∑ m, (gm z)⁻¹ c m * br m z) y p = _
    rw [pDeriv_const_mul, pDeriv_sum (f := fun m z => (gm z)⁻¹ c m * br m z) _ fun m _ => (hinv_d m).fun_mul (hbr_d m)]
    congr 1
    trans ∑ m, (1 : Matrix (Fin n) (Fin n) ℝ) c m * pDeriv (br m) y p
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [pDeriv_mul (hinv_d m) (hbr_d m), hbr0 m, mul_zero, zero_add, h1, inv_one]
    · simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, br]
      rw [pDeriv_sub (((contDiffAt_pDeriv (hg b c) a).add
            (contDiffAt_pDeriv (hg a c) b)).differentiableAt (by simp))
            ((contDiffAt_pDeriv (hg a b) c).differentiableAt (by simp)),
          pDeriv_add ((contDiffAt_pDeriv (hg b c) a).differentiableAt (by simp))
            ((contDiffAt_pDeriv (hg a c) b).differentiableAt (by simp))]
  simp only [riemann04, h1, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, riemann13, hΓ, mul_zero, sub_zero, Finset.sum_const_zero,
    add_zero, hdΓ]
  have c1 := pDeriv_comm (hg l k) j i
  have c2 := pDeriv_comm (hg j l) i k
  have c3 := pDeriv_comm (hg i l) j k
  have hlk : pDeriv (fun z => pDeriv (fun w => gm w l k) z j) y i =
      pDeriv (fun z => pDeriv (fun w => gm w l k) z i) y j := c1.symm
  let _ := c2; let _ := c3; let _ := hlk
  rw [pDeriv_comm (hg l k) j i]; ring

lemma riemann04_symm_normal {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hg : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gm z i j) y)
    (hsym : ∀ z, (gm z).IsSymm) (h1 : gm y = 1)
    (hd1 : ∀ k a b, pDeriv (fun z => gm z a b) y k = 0) (i j k l : Fin n) :
    riemann04 gm y j i k l = -riemann04 gm y i j k l ∧
      riemann04 gm y i j l k = -riemann04 gm y i j k l ∧
      riemann04 gm y k l i j = riemann04 gm y i j k l := by
  have hgs : ∀ a b, (fun w => gm w b a) = fun w => gm w a b :=
    fun a b => funext fun w => congrFun (congrFun (hsym w) a) b
  refine ⟨?_, ?_, ?_⟩
  · simp only [riemann04_normal hg h1 hd1]; ring
  · simp only [riemann04_normal hg h1 hd1]
    have e1 : ∀ a b c d, pDeriv (fun z => pDeriv (fun w => gm w a b) z c) y d =
        pDeriv (fun z => pDeriv (fun w => gm w b a) z d) y c := fun a b c d => by
      rw [show (fun w => gm w a b) = fun w => gm w b a from (hgs a b).symm]; exact pDeriv_comm (hg b a) d c
    rw [e1 j l k i, e1 i k l j, e1 j k l i, e1 i l k j]; ring
  · simp only [riemann04_normal hg h1 hd1]
    have e1 : ∀ a b c d, pDeriv (fun z => pDeriv (fun w => gm w a b) z c) y d =
        pDeriv (fun z => pDeriv (fun w => gm w b a) z d) y c := fun a b c d => by
      rw [show (fun w => gm w a b) = fun w => gm w b a from (hgs a b).symm]; exact pDeriv_comm (hg b a) d c
    rw [e1 l i j k, e1 k j i l, e1 l j i k, e1 k i j l]; ring

lemma ricci_symm {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hg : ∀ᶠ z in nhds y, (gm z).IsSymm ∧ (gm z).det ≠ 0 ∧
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v i j) z)
    (hpos : (gm y).PosDef) (j l : Fin n) :
    ricciCoord gm y l j = ricciCoord gm y j l := by
  obtain ⟨_, _, hgc⟩ := hg.self_of_nhds
  obtain ⟨Φ, hΦ, hΦ0, hJd, hp1, hdp1, _⟩ := exists_normalCoords hgc (hg.mono fun _ h => h.1) hpos
  have hg' : ∀ᶠ z in nhds (Φ 0), (gm z).IsSymm ∧ (gm z).det ≠ 0 ∧
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v i j) z := by rwa [hΦ0]
  have hpc : ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => pullMetric gm Φ w a b) 0 := fun a b => by
    have hf : (fun w => pullMetric gm Φ w a b) =
        fun w => ∑ p, ∑ q, jacMat Φ w p a * gm (Φ w) p q * jacMat Φ w q b :=
      funext fun w => by
        simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact Finset.sum_comm
    rw [hf]
    refine ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ => ?_
    have hJ : ∀ r c, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => jacMat Φ w r c) 0 := fun r c =>
      contDiffAt_pDeriv ((EuclideanSpace.proj r : Euc n →L[ℝ] ℝ).contDiff.contDiffAt.comp 0
        hΦ.contDiffAt) c
    exact ((hJ p a).mul ((show ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v p q) (Φ 0) by
      rw [hΦ0]; exact hgc p q).comp 0 hΦ.contDiffAt)).mul (hJ q b)
  -- Symmetrize pullMetric near 0 so IsSymm holds globally:
  have hpsym : ∀ b l : Fin n, ricciCoord (pullMetric gm Φ) 0 l b =
      ricciCoord (pullMetric gm Φ) 0 b l := fun b l => by
    let pmS : Euc n → Matrix (Fin n) (Fin n) ℝ := fun w =>
      (1 / 2 : ℝ) • (pullMetric gm Φ w + (pullMetric gm Φ w).transpose)
    have hev : pmS =ᶠ[nhds 0] pullMetric gm Φ :=
      (hΦ.contDiffAt.continuousAt.eventually hg').mono fun w ⟨hsw, _, _⟩ => Matrix.ext fun r s => by
        have ht : (pullMetric gm Φ w).transpose = pullMetric gm Φ w := by
          simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose, hsw.eq,
            Matrix.mul_assoc]
        simp only [pmS, Matrix.smul_apply, Matrix.add_apply, ht, smul_eq_mul]; ring
    have hsc : ∀ r s, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => pmS w r s) 0 := fun r s =>
      (hpc r s).congr_of_eventuallyEq (hev.mono fun w hw => congrFun (congrFun hw r) s)
    have hs1 : pmS 0 = 1 := hev.self_of_nhds.trans hp1
    have hsd1 : ∀ k r s, pDeriv (fun w => pmS w r s) 0 k = 0 := fun k r s =>
      (pDeriv_congr (hev.mono fun w hw => congrFun (congrFun hw r) s) k).trans (hdp1 k r s)
    have hssym : ∀ w, (pmS w).IsSymm := fun w => by
      ext r s; simp [pmS, Matrix.transpose_apply]; ring
    have hric_eq : ∀ r s, ricciCoord pmS 0 r s = ricciCoord (pullMetric gm Φ) 0 r s := by
      have hGev : ∀ k r s, (fun w => christoffel pmS w k r s) =ᶠ[nhds 0]
          fun w => christoffel (pullMetric gm Φ) w k r s := fun k r s =>
        (hev.eventually_nhds).mono fun w hw => by
          have hpd : ∀ a b c, pDeriv (fun u => pmS u a b) w c =
              pDeriv (fun u => pullMetric gm Φ u a b) w c := fun a b c =>
            pDeriv_congr (hw.mono fun u hu => congrFun (congrFun hu a) b) c
          simp only [christoffel, hw.self_of_nhds, hpd]
      intro r s; simp only [ricciCoord, riemann13, pDeriv_congr (hGev _ _ _),
        (hGev _ _ _).self_of_nhds]
    have hr04 : ∀ r s, ricciCoord pmS 0 r s = ∑ i, riemann04 pmS 0 i r i s := fun r s => by
      simp [ricciCoord, riemann04, hs1, Matrix.one_apply]
    rw [← hric_eq, ← hric_eq, hr04, hr04]
    exact Finset.sum_congr rfl fun i _ => (riemann04_symm_normal hsc hssym hs1 hsd1 i l i b).2.2.symm
  have hpull : ∀ b l, ricciCoord (pullMetric gm Φ) 0 b l =
      ∑ q, ∑ r, jacMat Φ 0 q b * jacMat Φ 0 r l * ricciCoord gm y q r := fun b l => by
    simpa only [hΦ0] using ricciCoord_pull hg' hΦ.contDiffAt hJd b l
  let J := jacMat Φ 0
  let Rmat := Matrix.of (ricciCoord gm y)
  have hmat : J.transpose * Rmat.transpose * J = J.transpose * Rmat * J := Matrix.ext fun b l => by
    have h := hpsym b l; rw [hpull, hpull] at h
    simp only [Rmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    convert h using 1
    · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => by ring
  have huJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hJd
  have huJt : IsUnit J.transpose.det := by rw [Matrix.det_transpose]; exact huJ
  have hR : Rmat.transpose = Rmat := calc
    Rmat.transpose = J.transpose⁻¹ * (J.transpose * Rmat.transpose * J) * J⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huJt, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huJ, Matrix.mul_one]
    _ = J.transpose⁻¹ * (J.transpose * Rmat * J) * J⁻¹ := by rw [hmat]
    _ = Rmat := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huJt, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huJ, Matrix.mul_one]
  exact congrFun (congrFun hR j) l

/-- Contracted second Bianchi identity at the origin of normal coordinates. -/
lemma bianchiForm_normal {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hg : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gm z i j) y)
    (hsym : ∀ᶠ z in nhds y, (gm z).IsSymm)
    (h1 : gm y = 1) (hd1 : ∀ k a b, pDeriv (fun z => gm z a b) y k = 0) (l : Fin n) :
    bianchiForm gm y l = 0 := by
  have hdet : (gm y).det ≠ 0 := by rw [h1, Matrix.det_one]; exact one_ne_zero
  have hΓ0 : ∀ k a b, christoffel gm y k a b = 0 := fun k a b => by simp [christoffel, h1, hd1]
  have hdinv0 : ∀ k m p, pDeriv (fun z => (gm z)⁻¹ k m) y p = 0 := fun k m p => by
    rw [pDeriv_inv hg hdet]; simp [hd1]
  let T : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ := fun a b c r s =>
    pDeriv (fun u => pDeriv (fun v => pDeriv (fun w => gm w r s) v c) u b) y a
  have hTsym_m : ∀ a b c r s, T a b c s r = T a b c r s := fun a b c r s => by
    have h0 : (fun w => gm w s r) =ᶠ[nhds y] fun w => gm w r s :=
      hsym.mono fun w hw => congrFun (congrFun hw r) s
    have h1' : (fun v => pDeriv (fun w => gm w s r) v c) =ᶠ[nhds y]
        fun v => pDeriv (fun w => gm w r s) v c :=
      h0.eventually_nhds.mono fun v hv => pDeriv_congr hv c
    have h2' : (fun u => pDeriv (fun v => pDeriv (fun w => gm w s r) v c) u b) =ᶠ[nhds y]
        fun u => pDeriv (fun v => pDeriv (fun w => gm w r s) v c) u b :=
      h1'.eventually_nhds.mono fun u hu => pDeriv_congr hu b
    exact pDeriv_congr h2' a
  have hT12 : ∀ a b c r s, T b a c r s = T a b c r s := fun a b c r s =>
    pDeriv_comm (contDiffAt_pDeriv (hg r s) c) b a
  have hT23 : ∀ a b c r s, T a c b r s = T a b c r s := fun a b c r s => by
    have hev : (fun u => pDeriv (fun v => pDeriv (fun w => gm w r s) v b) u c) =ᶠ[nhds y]
        fun u => pDeriv (fun v => pDeriv (fun w => gm w r s) v c) u b :=
      (ev_cd 2 (hg r s)).mono fun u hu => pDeriv_comm2 hu c b
    exact pDeriv_congr hev a
  have hT13 : ∀ a b c r s, T c b a r s = T a b c r s := fun a b c r s => by
    rw [hT12, hT23, hT12]
  have hd2Γ : ∀ a q k c d,
      pDeriv (fun u => pDeriv (fun z => christoffel gm z k c d) u q) y a =
        (1 / 2 : ℝ) * (T a q c d k + T a q d c k - T a q k c d) := by
    intro a q k c d
    let br : Fin n → Euc n → ℝ := fun m z =>
      pDeriv (fun w => gm w d m) z c + pDeriv (fun w => gm w c m) z d -
        pDeriv (fun w => gm w c d) z m
    have hbr_c : ∀ m, ContDiffAt ℝ (⊤ : ℕ∞) (br m) y := fun m =>
      ((contDiffAt_pDeriv (hg d m) c).add (contDiffAt_pDeriv (hg c m) d)).sub
        (contDiffAt_pDeriv (hg c d) m)
    have hinv_c : ∀ m, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (gm z)⁻¹ k m) y :=
      fun m => contDiffAt_inv hg hdet k m
    have hbr0 : ∀ m, br m y = 0 := fun m => by simp [br, hd1]
    have hev : (fun u => pDeriv (fun z => christoffel gm z k c d) u q) =ᶠ[nhds y]
        fun u => (1 / 2 : ℝ) * ∑ m,
          (pDeriv (fun z => (gm z)⁻¹ k m) u q * br m u +
            (gm u)⁻¹ k m * pDeriv (br m) u q) := by
      have hall : ∀ᶠ u in nhds y,
          (∀ m, DifferentiableAt ℝ (fun z => (gm z)⁻¹ k m) u) ∧
          (∀ m, DifferentiableAt ℝ (br m) u) :=
        (Filter.eventually_all.mpr fun m =>
          ev_diff (hinv_c m)).and
        (Filter.eventually_all.mpr fun m => ev_diff (hbr_c m))
      exact hall.mono fun u ⟨hi, hb⟩ => by
        change pDeriv (fun z => (1 / 2 : ℝ) * ∑ m, (gm z)⁻¹ k m * br m z) u q = _
        rw [pDeriv_const_mul, pDeriv_sum _ fun m _ => (hi m).fun_mul (hb m)]
        congr 1; exact Finset.sum_congr rfl fun m _ => pDeriv_mul (hi m) (hb m) q
    rw [pDeriv_congr hev, pDeriv_const_mul]
    have hd1_c : ∀ m, DifferentiableAt ℝ (fun u => pDeriv (fun z => (gm z)⁻¹ k m) u q) y :=
      fun m => (contDiffAt_pDeriv (hinv_c m) q).differentiableAt (by simp)
    have hd2_c : ∀ m, DifferentiableAt ℝ (fun u => pDeriv (br m) u q) y :=
      fun m => (contDiffAt_pDeriv (hbr_c m) q).differentiableAt (by simp)
    rw [pDeriv_sum (f := fun m u => pDeriv (fun z => (gm z)⁻¹ k m) u q * br m u +
        (gm u)⁻¹ k m * pDeriv (br m) u q) _
      fun m _ => ((hd1_c m).fun_mul ((hbr_c m).differentiableAt (by simp))).fun_add
        (((hinv_c m).differentiableAt (by simp)).fun_mul (hd2_c m))]
    congr 1
    trans ∑ m, (1 : Matrix (Fin n) (Fin n) ℝ) k m * pDeriv (fun u => pDeriv (br m) u q) y a
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [pDeriv_add ((hd1_c m).fun_mul ((hbr_c m).differentiableAt (by simp)))
            (((hinv_c m).differentiableAt (by simp)).fun_mul (hd2_c m)),
          pDeriv_mul (hd1_c m) ((hbr_c m).differentiableAt (by simp)),
          pDeriv_mul ((hinv_c m).differentiableAt (by simp)) (hd2_c m),
          hbr0 m, hdinv0 k m q, hdinv0 k m a, h1, inv_one]; ring
    · simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      have hbr_ev : (fun u => pDeriv (br k) u q) =ᶠ[nhds y] fun u =>
          pDeriv (fun z => pDeriv (fun w => gm w d k) z c) u q +
            pDeriv (fun z => pDeriv (fun w => gm w c k) z d) u q -
            pDeriv (fun z => pDeriv (fun w => gm w c d) z k) u q := by
        have h3 : ∀ᶠ u in nhds y,
            DifferentiableAt ℝ (fun z => pDeriv (fun w => gm w d k) z c) u ∧
            DifferentiableAt ℝ (fun z => pDeriv (fun w => gm w c k) z d) u ∧
            DifferentiableAt ℝ (fun z => pDeriv (fun w => gm w c d) z k) u :=
          (ev_diff (contDiffAt_pDeriv (hg d k) c)).and <|
          ((ev_diff (contDiffAt_pDeriv (hg c k) d)).and
            (ev_diff (contDiffAt_pDeriv (hg c d) k)))
        exact h3.mono fun u ⟨hA, hB, hC⟩ => by
          simp only [br]; rw [pDeriv_sub (hA.fun_add hB) hC, pDeriv_add hA hB]
      rw [pDeriv_congr hbr_ev,
        pDeriv_sub (((contDiffAt_pDeriv (contDiffAt_pDeriv (hg d k) c) q).add
          (contDiffAt_pDeriv (contDiffAt_pDeriv (hg c k) d) q)).differentiableAt (by simp))
          ((contDiffAt_pDeriv (contDiffAt_pDeriv (hg c d) k) q).differentiableAt (by simp)),
        pDeriv_add ((contDiffAt_pDeriv (contDiffAt_pDeriv (hg d k) c) q).differentiableAt (by simp))
          ((contDiffAt_pDeriv (contDiffAt_pDeriv (hg c k) d) q).differentiableAt (by simp))]
  have hdRic : ∀ a b d, pDeriv (fun z => ricciCoord gm z b d) y a =
      (1 / 2 : ℝ) * ∑ i, (T a i b d i + T a i d b i - T a i i b d -
        T a b i d i - T a b d i i + T a b i i d) := by
    intro a b d
    have hGc : ∀ k r s, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => christoffel gm z k r s) y :=
      fun k r s => contDiffAt_christoffel hg hdet k r s
    rw [show (fun z => ricciCoord gm z b d) = fun z => ∑ i, riemann13 gm z i b d i from rfl,
      pDeriv_sum _ fun i _ => (contDiffAt_riemann13 hg hdet i b d i).differentiableAt (by simp),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq0 : pDeriv (fun z => ∑ p, (christoffel gm z i i p * christoffel gm z p b d -
        christoffel gm z i b p * christoffel gm z p i d)) y a = 0 := by
      rw [pDeriv_sum (f := fun p z => christoffel gm z i i p * christoffel gm z p b d -
          christoffel gm z i b p * christoffel gm z p i d) _ fun p _ =>
        (((hGc i i p).mul (hGc p b d)).sub ((hGc i b p).mul (hGc p i d))).differentiableAt (by simp)]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [pDeriv_sub (((hGc i i p).mul (hGc p b d)).differentiableAt (by simp))
            (((hGc i b p).mul (hGc p i d)).differentiableAt (by simp)),
          pDeriv_mul ((hGc i i p).differentiableAt (by simp))
            ((hGc p b d).differentiableAt (by simp)),
          pDeriv_mul ((hGc i b p).differentiableAt (by simp))
            ((hGc p i d).differentiableAt (by simp))]
      simp [hΓ0]
    change pDeriv (fun z => (pDeriv (fun w => christoffel gm w i b d) z i -
        pDeriv (fun w => christoffel gm w i i d) z b) + _) y a = _
    rw [pDeriv_add (((contDiffAt_pDeriv (hGc i b d) i).sub
          (contDiffAt_pDeriv (hGc i i d) b)).differentiableAt (by simp))
          (DifferentiableAt.fun_sum fun p _ =>
            (((hGc i i p).mul (hGc p b d)).sub
              ((hGc i b p).mul (hGc p i d))).differentiableAt (by simp)),
        hq0, add_zero,
        pDeriv_sub ((contDiffAt_pDeriv (hGc i b d) i).differentiableAt (by simp))
          ((contDiffAt_pDeriv (hGc i i d) b).differentiableAt (by simp)),
        hd2Γ, hd2Γ]; ring
  have hdScal : pDeriv (scalCoord gm) y l = ∑ a, pDeriv (fun z => ricciCoord gm z a a) y l := by
    have hinv_d : ∀ a b, DifferentiableAt ℝ (fun z => (gm z)⁻¹ a b) y :=
      fun a b => (contDiffAt_inv hg hdet a b).differentiableAt (by simp)
    have hric_d : ∀ a b, DifferentiableAt ℝ (fun z => ricciCoord gm z a b) y :=
      fun a b => (contDiffAt_ricci hg hdet a b).differentiableAt (by simp)
    change pDeriv (fun z => ∑ a, ∑ b, (gm z)⁻¹ a b * ricciCoord gm z a b) y l = _
    rw [pDeriv_sum _ fun a _ => DifferentiableAt.fun_sum fun b _ => (hinv_d a b).fun_mul (hric_d a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pDeriv_sum _ fun b _ => (hinv_d a b).fun_mul (hric_d a b)]
    trans ∑ b, (1 : Matrix (Fin n) (Fin n) ℝ) a b * pDeriv (fun z => ricciCoord gm z a b) y l
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [pDeriv_mul (hinv_d a b) (hric_d a b), hdinv0, zero_mul, zero_add, h1, inv_one]
    · simp [Matrix.one_apply]
  simp only [bianchiForm, h1, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, covDerivRic, hΓ0, add_zero,
    Finset.sum_const_zero, sub_zero, hdScal, hdRic, ← Finset.mul_sum]
  have s1 : ∑ a, ∑ i, T a i a l i = ∑ a, ∑ i, T a i i a l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      (hT12 a i i l a).trans (hTsym_m a i i l a).symm
  have s2 : ∑ a, ∑ i, T a a i l i = ∑ a, ∑ i, T a a i i l :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => hTsym_m _ _ _ _ _
  have s3 : ∑ a, ∑ i, T l i a a i = ∑ a, ∑ i, T a i l a i :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => hT13 _ _ _ _ _
  have s4 : ∑ a, ∑ i, T l i i a a = ∑ a, ∑ i, T a a l i i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      (hT12 a l a i i).trans (hT23 a a l i i)
  have s5 : ∑ a, ∑ i, T l a a i i = ∑ a, ∑ i, T a a l i i :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      (hT12 a l a i i).trans (hT23 a a l i i)
  have s6 : ∑ a, ∑ i, T l a i i a = ∑ a, ∑ i, T l a i a i :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => (hTsym_m l a i i a).symm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, s1, s2, s3, s4, s5, s6]; ring

/-- Contracted second Bianchi identity $\operatorname{div}_g(\operatorname{Ric}) = \tfrac{1}{2}
d\operatorname{Scal}_g$ at any point of any smooth Riemannian metric. -/
lemma bianchiForm_eq_zero {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {y : Euc n}
    (hg : ∀ᶠ z in nhds y, (gm z).IsSymm ∧ (gm z).det ≠ 0 ∧
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v i j) z)
    (hpos : (gm y).PosDef) (r : Fin n) :
    bianchiForm gm y r = 0 := by
  obtain ⟨hsym0, hgd0, hgc0⟩ := hg.self_of_nhds
  obtain ⟨Φ, hΦ, hΦ0, hJd, hp1, hdp1, _⟩ := exists_normalCoords hgc0 (hg.mono fun _ h => h.1) hpos
  have hg0 : ∀ᶠ z in nhds (Φ 0), (gm z).IsSymm ∧ (gm z).det ≠ 0 ∧
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v i j) z := by rwa [hΦ0]
  have hΦc : ∀ p, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (Φ w).ofLp p) 0 := fun p =>
    (EuclideanSpace.proj p : Euc n →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hΦ.contDiffAt
  have hJc : ∀ p c, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => jacMat Φ w p c) 0 := fun p c =>
    contDiffAt_pDeriv (hΦc p) c
  have hpc : ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => pullMetric gm Φ w a b) 0 := fun a b => by
    have hf : (fun w => pullMetric gm Φ w a b) =
        fun w => ∑ p, ∑ q, jacMat Φ w p a * gm (Φ w) p q * jacMat Φ w q b :=
      funext fun w => by
        simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact Finset.sum_comm
    rw [hf]
    exact ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
      ((hJc p a).mul ((show ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v p q) (Φ 0) by
        rw [hΦ0]; exact hgc0 p q).comp 0 hΦ.contDiffAt)).mul (hJc q b)
  have hpsym : ∀ᶠ w in nhds (0 : Euc n), (pullMetric gm Φ w).IsSymm :=
    (hΦ.contDiffAt.continuousAt.eventually hg0).mono fun w ⟨hsw, _, _⟩ => by
      change (pullMetric gm Φ w).transpose = _
      simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose, hsw.eq,
        Matrix.mul_assoc]
  have hzero : ∀ l : Fin n, bianchiForm (pullMetric gm Φ) 0 l = 0 :=
    fun l => bianchiForm_normal hpc hpsym hp1 hdp1 l
  have hJev : ∀ᶠ w in nhds (0 : Euc n), (jacMat Φ w).det ≠ 0 :=
    (contDiffAt_det hJc).continuousAt.eventually_ne hJd
  -- Pullback covariance: bianchiForm (pullMetric gm Φ) 0 l = ∑ r, jacMat Φ 0 r l * bianchiForm gm y r
  have hcov : ∀ l : Fin n,
      bianchiForm (pullMetric gm Φ) 0 l = ∑ s, jacMat Φ 0 s l * bianchiForm gm y s := fun l => by
    have hΓ0 : ∀ k a b, christoffel (pullMetric gm Φ) 0 k a b = 0 := fun k a b => by
      simp [christoffel, hp1, hdp1]
    have hdJ0 : ∀ u a b, pDeriv (fun w => jacMat Φ w u b) 0 a =
        -∑ p, ∑ q, jacMat Φ 0 p a * jacMat Φ 0 q b * christoffel gm y u p q := fun u a b => by
      have h := christoffel_pull_mul (by rw [hΦ0]; exact hgc0) (by rw [hΦ0]; exact hsym0)
        (by rw [hΦ0]; exact hgd0) (hΦ.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hJd u a b
      simp only [hΓ0, mul_zero, Finset.sum_const_zero, hΦ0] at h; linarith
    have hric_ev : ∀ b d, (fun w => ricciCoord (pullMetric gm Φ) w b d) =ᶠ[nhds 0]
        fun w => ∑ q, ∑ s, jacMat Φ w q b * jacMat Φ w s d * ricciCoord gm (Φ w) q s :=
      fun b d => ((hΦ.contDiffAt.continuousAt.eventually hg0.eventually_nhds).and hJev).mono
        fun w ⟨hgw, hjw⟩ => ricciCoord_pull hgw hΦ.contDiffAt hjw b d
    have hscal_ev : scalCoord (pullMetric gm Φ) =ᶠ[nhds 0] fun w => scalCoord gm (Φ w) :=
      ((hΦ.contDiffAt.continuousAt.eventually hg0.eventually_nhds).and hJev).mono
        fun w ⟨hgw, hjw⟩ => scalCoord_pull hgw hΦ.contDiffAt hjw
    have hcovR : ∀ a b, pDeriv (fun w => ricciCoord (pullMetric gm Φ) w b l) 0 a =
        ∑ p, ∑ q, ∑ s, jacMat Φ 0 p a * jacMat Φ 0 q b * jacMat Φ 0 s l *
          covDerivRic gm y p q s := fun a b => by
      have hJd' : ∀ q c, DifferentiableAt ℝ (fun w => jacMat Φ w q c) 0 :=
        fun q c => (hJc q c).differentiableAt (by simp)
      have hRd : ∀ q s, DifferentiableAt ℝ (fun v => ricciCoord gm v q s) (Φ 0) :=
        fun q s => by rw [hΦ0]; exact (contDiffAt_ricci hgc0 hgd0 q s).differentiableAt (by simp)
      rw [pDeriv_congr (hric_ev b l),
        pDeriv_sum (f := fun q w => ∑ s, jacMat Φ w q b * jacMat Φ w s l * ricciCoord gm (Φ w) q s) _
          fun q _ => DifferentiableAt.fun_sum fun s _ =>
            ((hJd' q b).fun_mul (hJd' s l)).fun_mul ((hRd q s).comp 0 (hΦ.contDiffAt.differentiableAt (by simp)))]
      trans ∑ q, ∑ s, (pDeriv (fun w => jacMat Φ w q b) 0 a * jacMat Φ 0 s l * ricciCoord gm y q s +
           jacMat Φ 0 q b * pDeriv (fun w => jacMat Φ w s l) 0 a * ricciCoord gm y q s +
           jacMat Φ 0 q b * jacMat Φ 0 s l *
             ∑ p, jacMat Φ 0 p a * pDeriv (fun v => ricciCoord gm v q s) y p)
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [pDeriv_sum (f := fun s w => jacMat Φ w q b * jacMat Φ w s l * ricciCoord gm (Φ w) q s) _ fun s _ =>
          ((hJd' q b).fun_mul (hJd' s l)).fun_mul ((hRd q s).comp 0 (hΦ.contDiffAt.differentiableAt (by simp)))]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hRds : DifferentiableAt ℝ (fun w => ricciCoord gm (Φ w) q s) 0 :=
          (hRd q s).comp 0 (hΦ.contDiffAt.differentiableAt (by simp))
        rw [pDeriv_mul ((hJd' q b).fun_mul (hJd' s l)) hRds,
            pDeriv_mul (hJd' q b) (hJd' s l),
            pDeriv_comp (hRd q s) (hΦ.contDiffAt.differentiableAt (by simp))]
        simp only [hΦ0]; ring
      · simp only [hdJ0, covDerivRic, Finset.sum_add_distrib]
        have m1 : ∑ k, ∑ s, (-∑ p, ∑ q, jacMat Φ 0 p a * jacMat Φ 0 q b * christoffel gm y k p q) *
              jacMat Φ 0 s l * ricciCoord gm y k s =
            -∑ p, ∑ q, ∑ s, jacMat Φ 0 p a * jacMat Φ 0 q b * jacMat Φ 0 s l *
              ∑ k, christoffel gm y k p q * ricciCoord gm y k s := by
          simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          let e4 : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n × Fin n) :=
            { toFun := fun ⟨k, s, p, q⟩ => (p, q, s, k)
              invFun := fun ⟨p, q, s, k⟩ => (k, s, p, q)
              left_inv := fun ⟨_, _, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _, _⟩ => rfl }
          simp only [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv e4 _ _ fun ⟨_, _, _, _⟩ => by dsimp [e4]; ring
        have m2 : ∑ q, ∑ k, jacMat Φ 0 q b *
              (-∑ p, ∑ s, jacMat Φ 0 p a * jacMat Φ 0 s l * christoffel gm y k p s) *
              ricciCoord gm y q k =
            -∑ p, ∑ q, ∑ s, jacMat Φ 0 p a * jacMat Φ 0 q b * jacMat Φ 0 s l *
              ∑ k, christoffel gm y k p s * ricciCoord gm y q k := by
          simp only [mul_neg, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          let e4 : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n × Fin n) :=
            { toFun := fun ⟨q, k, p, s⟩ => (p, q, s, k)
              invFun := fun ⟨p, q, s, k⟩ => (q, k, p, s)
              left_inv := fun ⟨_, _, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _, _⟩ => rfl }
          simp only [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv e4 _ _ fun ⟨_, _, _, _⟩ => by dsimp [e4]; ring
        have m3 : ∑ q, ∑ s, jacMat Φ 0 q b * jacMat Φ 0 s l *
              ∑ p, jacMat Φ 0 p a * pDeriv (fun v => ricciCoord gm v q s) y p =
            ∑ p, ∑ q, ∑ s, jacMat Φ 0 p a * jacMat Φ 0 q b * jacMat Φ 0 s l *
              pDeriv (fun v => ricciCoord gm v q s) y p := by
          simp only [Finset.mul_sum]
          trans ∑ q, ∑ p, ∑ s, jacMat Φ 0 q b * jacMat Φ 0 s l *
              (jacMat Φ 0 p a * pDeriv (fun v => ricciCoord gm v q s) y p)
          · exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun s _ => by ring
        rw [m1, m2, m3]
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    have hJJt : jacMat Φ 0 * (jacMat Φ 0).transpose = (gm y)⁻¹ := by
      have hpm : (pullMetric gm Φ 0)⁻¹ = 1 := by rw [hp1, inv_one]
      have huJ : IsUnit (jacMat Φ 0).det := isUnit_iff_ne_zero.mpr hJd
      rw [pullMetric_inv (by rw [hΦ0]; exact hgd0) hJd, hΦ0] at hpm
      calc jacMat Φ 0 * (jacMat Φ 0).transpose
          = jacMat Φ 0 * ((jacMat Φ 0)⁻¹ * (gm y)⁻¹ * (jacMat Φ 0)⁻¹.transpose) *
              (jacMat Φ 0).transpose := by rw [hpm, Matrix.mul_one]
        _ = (jacMat Φ 0 * (jacMat Φ 0)⁻¹) * (gm y)⁻¹ *
              (jacMat Φ 0 * (jacMat Φ 0)⁻¹).transpose := by
            simp only [Matrix.mul_assoc, Matrix.transpose_mul]
        _ = (gm y)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ huJ, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    have hJJt_entry : ∀ p q, ∑ a, jacMat Φ 0 p a * jacMat Φ 0 q a = (gm y)⁻¹ p q := fun p q => by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hJJt p) q
    have hscal_d : pDeriv (scalCoord (pullMetric gm Φ)) 0 l =
        ∑ s, jacMat Φ 0 s l * pDeriv (scalCoord gm) y s := by
      have hsd : DifferentiableAt ℝ (scalCoord gm) (Φ 0) := by
        rw [hΦ0]
        exact (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
          (contDiffAt_inv hgc0 hgd0 a b).mul
            (contDiffAt_ricci hgc0 hgd0 a b)).differentiableAt (by simp)
      rw [pDeriv_congr hscal_ev, pDeriv_comp hsd (hΦ.contDiffAt.differentiableAt (by simp)), hΦ0]
    have hcov0 : ∀ a b, covDerivRic (pullMetric gm Φ) 0 a b l =
        pDeriv (fun w => ricciCoord (pullMetric gm Φ) w b l) 0 a := fun a b => by
      simp [covDerivRic, hΓ0]
    simp only [bianchiForm, hp1, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hcov0, hcovR, hscal_d,
      mul_sub, Finset.sum_sub_distrib]
    congr 1
    · trans ∑ s, jacMat Φ 0 s l *
          ∑ p, ∑ q, (∑ a, jacMat Φ 0 p a * jacMat Φ 0 q a) * covDerivRic gm y p q s
      · let e4 : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n × Fin n) :=
          { toFun := fun ⟨a, p, q, s⟩ => (s, p, q, a)
            invFun := fun ⟨s, p, q, a⟩ => (a, p, q, s)
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl }
        calc _ = ∑ w : Fin n × Fin n × Fin n × Fin n,
              jacMat Φ 0 w.2.2.2 l * ((jacMat Φ 0 w.2.1 w.1 * jacMat Φ 0 w.2.2.1 w.1) *
                covDerivRic gm y w.2.1 w.2.2.1 w.2.2.2) := by
                simp only [Fintype.sum_prod_type]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ =>
                  Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => by ring
          _ = ∑ w : Fin n × Fin n × Fin n × Fin n,
              jacMat Φ 0 w.1 l * ((jacMat Φ 0 w.2.1 w.2.2.2 * jacMat Φ 0 w.2.2.1 w.2.2.2) *
                covDerivRic gm y w.2.1 w.2.2.1 w.1) :=
                Fintype.sum_equiv e4 _ _ fun ⟨_, _, _, _⟩ => rfl
          _ = _ := by simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun s _ => congrArg (jacMat Φ 0 s l * ·) ?_
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [hJJt_entry p q]
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have hJi : (jacMat Φ 0)⁻¹ * jacMat Φ 0 = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJd)
  calc bianchiForm gm y r
      = ∑ l, (jacMat Φ 0)⁻¹ l r * (∑ s, jacMat Φ 0 s l * bianchiForm gm y s) := by
        have hJJi : jacMat Φ 0 * (jacMat Φ 0)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJd)
        have hd : ∀ s, ∑ l, jacMat Φ 0 s l * (jacMat Φ 0)⁻¹ l r = if s = r then 1 else 0 :=
          fun s => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJJi s) r
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        trans ∑ s, (∑ l, jacMat Φ 0 s l * (jacMat Φ 0)⁻¹ l r) * bianchiForm gm y s
        · simp [hd]
        · exact Finset.sum_congr rfl fun s _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by simp [← hcov, hzero]

/-- Mixed time-space partial derivative commutation for jointly $C^\infty$ functions on
$\mathbb{R} \times \mathbb{R}^n$. -/
lemma tDeriv_pDeriv_comm {n : ℕ} {F : ℝ × Euc n → ℝ} {t₀ : ℝ} {y₀ : Euc n}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F (t₀, y₀)) (k : Fin n) :
    deriv (fun t => pDeriv (fun y => F (t, y)) y₀ k) t₀ =
      pDeriv (fun y => deriv (fun t => F (t, y)) t₀) y₀ k := by
  have h2 : ContDiffAt ℝ 2 F (t₀, y₀) := hF.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsym := h2.isSymmSndFDerivAt (by simp)
  let v₁ : ℝ × Euc n := (1, 0)
  let v₂ : ℝ × Euc n := (0, EuclideanSpace.single k 1)
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (t₀, y₀) :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hL : deriv (fun t => pDeriv (fun y => F (t, y)) y₀ k) t₀ =
      (fderiv ℝ (fderiv ℝ F) (t₀, y₀) v₁) v₂ := by
    let ev₂ : (ℝ × Euc n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₂
    have hfun : (fun t => pDeriv (fun y => F (t, y)) y₀ k) =ᶠ[nhds t₀]
        fun t => ev₂ (fderiv ℝ F (t, y₀)) := by
      have hev : ∀ᶠ t in nhds t₀, DifferentiableAt ℝ F (t, y₀) :=
        (continuousAt_id.prodMk continuousAt_const).eventually (ev_diff hF)
      exact hev.mono fun t ht => by
        have hi : HasFDerivAt (fun y : Euc n => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (Euc n)) y₀ :=
          (hasFDerivAt_const t y₀).prodMk (hasFDerivAt_id y₀)
        change fderiv ℝ (F ∘ fun y => (t, y)) y₀ (EuclideanSpace.single k 1) = _
        rw [(ht.hasFDerivAt.comp y₀ hi).fderiv]; rfl
    have hin : HasDerivAt (fun t : ℝ => (t, y₀)) v₁ t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ y₀)
    rw [Filter.EventuallyEq.deriv_eq hfun]
    exact ((ev₂.hasFDerivAt.comp (t₀, y₀) hdf.hasFDerivAt).comp_hasDerivAt t₀ hin).deriv
  have hR : pDeriv (fun y => deriv (fun t => F (t, y)) t₀) y₀ k =
      (fderiv ℝ (fderiv ℝ F) (t₀, y₀) v₂) v₁ := by
    let ev₁ : (ℝ × Euc n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₁
    have hfun : (fun y => deriv (fun t => F (t, y)) t₀) =ᶠ[nhds y₀]
        fun y => ev₁ (fderiv ℝ F (t₀, y)) := by
      have hev : ∀ᶠ y in nhds y₀, DifferentiableAt ℝ F (t₀, y) :=
        (continuousAt_const.prodMk continuousAt_id).eventually (ev_diff hF)
      exact hev.mono fun y hy => by
        have hi : HasDerivAt (fun t : ℝ => (t, y)) v₁ t₀ :=
          (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ y)
        exact (hy.hasFDerivAt.comp_hasDerivAt t₀ hi).deriv
    have hin : HasFDerivAt (fun y : Euc n => (t₀, y)) (ContinuousLinearMap.inr ℝ ℝ (Euc n)) y₀ :=
      (hasFDerivAt_const t₀ y₀).prodMk (hasFDerivAt_id y₀)
    rw [pDeriv_congr hfun]
    change fderiv ℝ ((ev₁ ∘ fderiv ℝ F) ∘ fun y => (t₀, y)) y₀ (EuclideanSpace.single k 1) = _
    rw [((ev₁.hasFDerivAt.comp (t₀, y₀) hdf.hasFDerivAt).comp y₀ hin).fderiv]; rfl
  rw [hL, hR, hsym.eq]

/-- Exact Bochner–Lichnerowicz evolution of $|\operatorname{Ric}|_g^2$ at the origin of normal
coordinates for a local Ricci flow $\partial_t g = -2\operatorname{Ric}(g)$:
$$\partial_t |\operatorname{Ric}|_g^2 = \sum_i \partial_i^2 |\operatorname{Ric}|_g^2
  - 2 \sum_{i,j,l} (\partial_i \operatorname{Ric}_{jl})^2
  + 4 \sum_{i,j,m,l} R_{ijml}\operatorname{Ric}_{im}\operatorname{Ric}_{jl}.$$ -/
lemma contDiffAt_finprod {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (f i) x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
  | insert a s has ih =>
    simp only [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma bochner_lichnerowicz_normal_aux {n : ℕ} {gt : ℝ → Euc n → Matrix (Fin n) (Fin n) ℝ}
    {t₀ : ℝ}
    (hsm_ev : ∀ᶠ p in nhds (t₀, (0 : Euc n)),
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Euc n => gt q.1 q.2 i j) p)
    (hpos : ∀ᶠ y in nhds (0 : Euc n), (gt t₀ y).PosDef)
    (h1 : gt t₀ 0 = 1) (hd1 : ∀ k a b, pDeriv (fun y => gt t₀ y a b) 0 k = 0)
    (hflow : ∀ᶠ p in nhds (t₀, (0 : Euc n)), ∀ i j,
      HasDerivAt (fun s => gt s p.2 i j) (-2 * ricciCoord (gt p.1) p.2 i j) p.1) :
    (∀ k m, HasDerivAt (fun s => (gt s 0)⁻¹ k m) (2 * ricciCoord (gt t₀) 0 k m) t₀) ∧
    (∀ j l, HasDerivAt (fun s => ricciCoord (gt s) 0 j l)
      (2 * (∑ i, ∑ m, riemann04 (gt t₀) 0 i j m l * ricciCoord (gt t₀) 0 i m) +
        ∑ i, (pDeriv (fun y => pDeriv (fun z => ricciCoord (gt t₀) z j l) y i) 0 i -
          pDeriv (fun y => pDeriv (fun z => ricciCoord (gt t₀) z l i) y j) 0 i -
          pDeriv (fun y => pDeriv (fun z => ricciCoord (gt t₀) z j i) y l) 0 i +
          pDeriv (fun y => pDeriv (fun z => ricciCoord (gt t₀) z i i) y l) 0 j)) t₀) := by
  have hsm := hsm_ev.self_of_nhds
  have hgc_ev : ∀ᶠ y in nhds (0 : Euc n),
      ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gt t₀ z a b) y :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hsm_ev).mono fun y hy a b =>
      (hy a b).comp y (contDiffAt_const.prodMk contDiffAt_id)
  let gm := gt t₀
  let Rc : Fin n → Fin n → ℝ := fun j l => ricciCoord gm 0 j l
  let d2Rc : Fin n → Fin n → Fin n → Fin n → ℝ := fun p q a b =>
    pDeriv (fun y => pDeriv (fun z => ricciCoord gm z a b) y q) 0 p
  have hgc : ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gm z a b) 0 := hgc_ev.self_of_nhds
  have hdet0 : (gm 0).det ≠ 0 := by change (gt t₀ 0).det ≠ 0; rw [h1, Matrix.det_one]; norm_num
  have hgev : ∀ᶠ y in nhds (0 : Euc n), (gm y).IsSymm ∧ (gm y).det ≠ 0 ∧
      ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gm z a b) y :=
    (hpos.and hgc_ev).mono fun y ⟨hp, hc⟩ => ⟨hp.isHermitian, ne_of_gt hp.det_pos, hc⟩
  have hΓ0 : ∀ k a b, christoffel gm 0 k a b = 0 := fun k a b => by
    simp [christoffel, gm, h1, hd1]
  have hdΓ0 : ∀ q k a b, pDeriv (fun y => christoffel gm y k a b) 0 q =
      (1 / 2 : ℝ) * (pDeriv (fun y => pDeriv (fun z => gm z b k) y a) 0 q +
        pDeriv (fun y => pDeriv (fun z => gm z a k) y b) 0 q -
        pDeriv (fun y => pDeriv (fun z => gm z a b) y k) 0 q) := fun q k a b => by
    have hinv_c : ∀ r s, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (gm z)⁻¹ r s) 0 :=
      fun r s => contDiffAt_inv hgc hdet0 r s
    let br0 : Fin n → Euc n → ℝ := fun m z =>
      pDeriv (fun w => gm w b m) z a + pDeriv (fun w => gm w a m) z b -
        pDeriv (fun w => gm w a b) z m
    have hbr0_c : ∀ m, ContDiffAt ℝ (⊤ : ℕ∞) (br0 m) 0 := fun m =>
      ((contDiffAt_pDeriv (hgc b m) a).add (contDiffAt_pDeriv (hgc a m) b)).sub
        (contDiffAt_pDeriv (hgc a b) m)
    change pDeriv (fun z => (1 / 2 : ℝ) * ∑ m, (gm z)⁻¹ k m * br0 m z) 0 q = _
    rw [pDeriv_const_mul, pDeriv_sum (f := fun m z => (gm z)⁻¹ k m * br0 m z) _
      fun m _ => ((hinv_c k m).differentiableAt (by simp)).fun_mul
        ((hbr0_c m).differentiableAt (by simp))]
    congr 1
    trans ∑ m, (1 : Matrix (Fin n) (Fin n) ℝ) k m * pDeriv (br0 m) 0 q
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [pDeriv_mul ((hinv_c k m).differentiableAt (by simp))
            ((hbr0_c m).differentiableAt (by simp)),
          show br0 m 0 = 0 by simp [br0, gm, hd1], mul_zero, zero_add,
          show gm 0 = 1 from h1, inv_one]
    · simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, br0]
      rw [pDeriv_sub (((contDiffAt_pDeriv (hgc b k) a).add
            (contDiffAt_pDeriv (hgc a k) b)).differentiableAt (by simp))
            ((contDiffAt_pDeriv (hgc a b) k).differentiableAt (by simp)),
          pDeriv_add ((contDiffAt_pDeriv (hgc b k) a).differentiableAt (by simp))
            ((contDiffAt_pDeriv (hgc a k) b).differentiableAt (by simp))]
  -- Joint smoothness of g⁻¹, christoffel, ricciCoord near (t₀, 0):
  have hdet_jt : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n => (gt p.1 p.2).det) (t₀, 0) := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_finprod (Finset.univ : Finset (Fin n)) fun i _ => hsm (σ i) i)
  have hinv_jt : ∀ k m, ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n => (gt p.1 p.2)⁻¹ k m) (t₀, 0) :=
    fun k m => by
      have hf : (fun p : ℝ × Euc n => (gt p.1 p.2)⁻¹ k m) =
          fun p => ((gt p.1 p.2).det)⁻¹ * (gt p.1 p.2).adjugate k m :=
        funext fun p => by simp [Matrix.inv_def]
      rw [hf]; refine (hdet_jt.inv hdet0).mul ?_
      simp only [Matrix.adjugate_apply, Matrix.det_apply']
      refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_finprod (Finset.univ : Finset (Fin n)) fun r _ => ?_)
      simp only [Matrix.updateRow_apply]
      by_cases hr : σ r = m
      · simp [hr]; exact contDiffAt_const
      · simp [hr]; exact hsm (σ r) r
  have hpD_jt : ∀ {F : ℝ × Euc n → ℝ}, ContDiffAt ℝ (⊤ : ℕ∞) F (t₀, 0) → ∀ k : Fin n,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n => pDeriv (fun y => F (p.1, y)) p.2 k) (t₀, 0) := by
    intro F hF k
    let ev : (ℝ × Euc n →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single k 1)
    have hev : (fun p : ℝ × Euc n => pDeriv (fun y => F (p.1, y)) p.2 k) =ᶠ[nhds (t₀, 0)]
        fun p => ev (fderiv ℝ F p) :=
      (ev_diff hF).mono fun ⟨t, y⟩ hpt => by
        have hi : HasFDerivAt (fun z : Euc n => (t, z)) (ContinuousLinearMap.inr ℝ ℝ (Euc n)) y :=
          (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
        change fderiv ℝ (F ∘ fun z => (t, z)) y (EuclideanSpace.single k 1) = _
        rw [(hpt.hasFDerivAt.comp y hi).fderiv]; rfl
    exact (ev.contDiff.contDiffAt.comp (t₀, 0)
      (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).congr_of_eventuallyEq hev
  have hΓ_jt : ∀ k a b,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n => christoffel (gt p.1) p.2 k a b) (t₀, 0) :=
    fun k a b => contDiffAt_const.mul <| ContDiffAt.sum fun m _ =>
      (hinv_jt k m).mul <|
        ((hpD_jt (hsm b m) a).add (hpD_jt (hsm a m) b)).sub (hpD_jt (hsm a b) m)
  have hric_jt : ∀ j l,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n => ricciCoord (gt p.1) p.2 j l) (t₀, 0) :=
    fun j l => ContDiffAt.sum fun i _ =>
      ((hpD_jt (hΓ_jt i j l) i).sub (hpD_jt (hΓ_jt i i l) j)).add <|
        ContDiffAt.sum fun r _ =>
          ((hΓ_jt i i r).mul (hΓ_jt r j l)).sub ((hΓ_jt i j r).mul (hΓ_jt r i l))
  have hdt_g : ∀ y, (∀ i j, HasDerivAt (fun s => gt s y i j) (-2 * ricciCoord gm y i j) t₀) →
      ∀ i j, deriv (fun s => gt s y i j) t₀ = -2 * ricciCoord gm y i j :=
    fun _ h i j => (h i j).deriv
  have hflow_y : ∀ᶠ y in nhds (0 : Euc n), ∀ i j,
      deriv (fun s => gt s y i j) t₀ = -2 * ricciCoord gm y i j :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hflow).mono fun y hy i j => (hy i j).deriv
  -- Time derivative of g⁻¹ at (t₀, 0): +2 Rc_{km}
  have hdt_inv : ∀ k m, HasDerivAt (fun s => (gt s 0)⁻¹ k m) (2 * Rc k m) t₀ := fun k m => by
    have hd_inv : ∀ k m, DifferentiableAt ℝ (fun s => (gt s 0)⁻¹ k m) t₀ := fun k m =>
      ((hinv_jt k m).comp t₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have hdet_s : ContinuousAt (fun s => (gt s 0).det) t₀ := by
      have hc : ContDiffAt ℝ (⊤ : ℕ∞)
          ((fun p : ℝ × Euc n => (gt p.1 p.2).det) ∘ fun s : ℝ => (s, (0 : Euc n))) t₀ :=
        ContDiffAt.comp t₀ hdet_jt (contDiffAt_id.prodMk contDiffAt_const)
      exact hc.continuousAt
    have hunit : ∀ᶠ s in nhds t₀, IsUnit (gt s 0).det :=
      (hdet_s.eventually_ne hdet0).mono fun s hs => isUnit_iff_ne_zero.mpr hs
    have hsum : HasDerivAt (fun s => ∑ a, gt s 0 k a * (gt s 0)⁻¹ a m) 0 t₀ :=
      (hasDerivAt_const t₀ ((1 : Matrix (Fin n) (Fin n) ℝ) k m)).congr_of_eventuallyEq
        (hunit.mono fun s hs => by
          change (gt s 0 * (gt s 0)⁻¹) k m = _; rw [Matrix.mul_nonsing_inv _ hs])
    have hsum2 : HasDerivAt (fun s => ∑ a, gt s 0 k a * (gt s 0)⁻¹ a m)
        (∑ a, ((-2 * Rc k a) * (1 : Matrix (Fin n) (Fin n) ℝ) a m +
          (1 : Matrix (Fin n) (Fin n) ℝ) k a * deriv (fun s => (gt s 0)⁻¹ a m) t₀)) t₀ := by
      have h0 := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
        (hflow.self_of_nhds k a).fun_mul (hd_inv a m).hasDerivAt
      exact h0.congr_deriv (by simp [show gt t₀ 0 = 1 from h1, Rc, gm])
    have heq := hsum.unique hsum2
    simp only [Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at heq
    have hval : deriv (fun s => (gt s 0)⁻¹ k m) t₀ = 2 * Rc k m := by linarith
    exact hval ▸ (hd_inv k m).hasDerivAt
  -- Palatini time derivative of ∂_q Γ^k_{ab} at (t₀, 0):
  have hdt_dΓ : ∀ q k a b,
      deriv (fun s => pDeriv (fun y => christoffel (gt s) y k a b) 0 q) t₀ =
        2 * (∑ m, Rc k m * pDeriv (fun y => christoffel gm y m a b) 0 q) -
          (d2Rc q a b k + d2Rc q b a k - d2Rc q k a b) := by
    intro q k a b
    rw [tDeriv_pDeriv_comm (hΓ_jt k a b) q]
    let br : Fin n → ℝ → Euc n → ℝ := fun m s y =>
      pDeriv (fun z => gt s z b m) y a + pDeriv (fun z => gt s z a m) y b -
        pDeriv (fun z => gt s z a b) y m
    have hbr_jt : ∀ m, ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n => br m p.1 p.2) (t₀, 0) :=
      fun m => ((hpD_jt (hsm b m) a).add (hpD_jt (hsm a m) b)).sub (hpD_jt (hsm a b) m)
    have hdt_br : ∀ m, (fun y => deriv (fun s => br m s y) t₀) =ᶠ[nhds 0] fun y =>
        -2 * (pDeriv (fun z => ricciCoord gm z b m) y a +
          pDeriv (fun z => ricciCoord gm z a m) y b -
          pDeriv (fun z => ricciCoord gm z a b) y m) := fun m => by
      have hall : ∀ᶠ y in nhds (0 : Euc n),
          (∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n => gt p.1 p.2 i j) (t₀, y)) ∧
          (∀ᶠ z in nhds y, ∀ i j, deriv (fun s => gt s z i j) t₀ = -2 * ricciCoord gm z i j) :=
        ((continuousAt_const.prodMk continuousAt_id).eventually hsm_ev).and
          hflow_y.eventually_nhds
      exact hall.mono fun y ⟨hcy, hfy⟩ => by
        have hd1' : ∀ r u v, DifferentiableAt ℝ (fun s => pDeriv (fun z => gt s z u v) y r) t₀ :=
          fun r u v => by
            have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n =>
                pDeriv (fun z => gt p.1 z u v) p.2 r) (t₀, y) := by
              let ev : (ℝ × Euc n →L[ℝ] ℝ) →L[ℝ] ℝ :=
                ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single r 1)
              have hev : (fun p : ℝ × Euc n => pDeriv (fun z => gt p.1 z u v) p.2 r) =ᶠ[nhds (t₀, y)]
                  fun p => ev (fderiv ℝ (fun p : ℝ × Euc n => gt p.1 p.2 u v) p) :=
                (ev_diff (hcy u v)).mono fun ⟨s, w⟩ hsw => by
                  have hi : HasFDerivAt (fun z : Euc n => (s, z))
                      (ContinuousLinearMap.inr ℝ ℝ (Euc n)) w :=
                    (hasFDerivAt_const s w).prodMk (hasFDerivAt_id w)
                  change fderiv ℝ ((fun p : ℝ × Euc n => gt p.1 p.2 u v) ∘ fun z => (s, z)) w _ = _
                  rw [(hsw.hasFDerivAt.comp w hi).fderiv]; rfl
              exact (ev.contDiff.contDiffAt.comp (t₀, y)
                ((hcy u v).fderiv_right (m := (⊤ : ℕ∞)) (by simp))).congr_of_eventuallyEq hev
            exact (hc.comp t₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
        have hval : ∀ r u v, deriv (fun s => pDeriv (fun z => gt s z u v) y r) t₀ =
            -2 * pDeriv (fun z => ricciCoord gm z u v) y r := fun r u v => by
          rw [tDeriv_pDeriv_comm (hcy u v) r,
            pDeriv_congr (hfy.mono fun z hz => hz u v), pDeriv_const_mul]
        have hsub := (((hd1' a b m).hasDerivAt.add (hd1' b a m).hasDerivAt).sub
          (hd1' m a b).hasDerivAt).deriv
        change deriv (fun s => br m s y) t₀ = _ at hsub
        change deriv (fun s => br m s y) t₀ = _; rw [hsub, hval, hval, hval]; ring
    have hev : (fun y => deriv (fun s => christoffel (gt s) y k a b) t₀) =ᶠ[nhds 0]
        fun y => (1 / 2 : ℝ) * ∑ m,
          (deriv (fun s => (gt s y)⁻¹ k m) t₀ * br m t₀ y +
            (gm y)⁻¹ k m * (-2 * (pDeriv (fun z => ricciCoord gm z b m) y a +
              pDeriv (fun z => ricciCoord gm z a m) y b -
              pDeriv (fun z => ricciCoord gm z a b) y m))) := by
      have hall : ∀ᶠ y in nhds (0 : Euc n),
          (∀ m, DifferentiableAt ℝ (fun s => (gt s y)⁻¹ k m) t₀) ∧
          (∀ m, DifferentiableAt ℝ (fun s => br m s y) t₀) ∧
          (∀ m, deriv (fun s => br m s y) t₀ =
            -2 * (pDeriv (fun z => ricciCoord gm z b m) y a +
              pDeriv (fun z => ricciCoord gm z a m) y b -
              pDeriv (fun z => ricciCoord gm z a b) y m)) :=
        (Filter.eventually_all.mpr fun m =>
          ((continuousAt_const.prodMk continuousAt_id).eventually (ev_diff (hinv_jt k m))).mono
            fun y (hy : DifferentiableAt ℝ (fun p : ℝ × Euc n => (gt p.1 p.2)⁻¹ k m) (t₀, y)) => by
              have hmk : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t₀ :=
                (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ y)
              exact (hy.hasFDerivAt.comp_hasDerivAt t₀ hmk).differentiableAt).and <|
        ((Filter.eventually_all.mpr fun m =>
          ((continuousAt_const.prodMk continuousAt_id).eventually (ev_diff (hbr_jt m))).mono
            fun y (hy : DifferentiableAt ℝ (fun p : ℝ × Euc n => br m p.1 p.2) (t₀, y)) => by
              have hmk : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t₀ :=
                (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ y)
              exact (hy.hasFDerivAt.comp_hasDerivAt t₀ hmk).differentiableAt).and
        (Filter.eventually_all.mpr hdt_br))
      exact hall.mono fun y ⟨hi, hb, hbv⟩ => by
        have hs : HasDerivAt (fun s => christoffel (gt s) y k a b)
            ((1 / 2 : ℝ) * ∑ m, (deriv (fun s => (gt s y)⁻¹ k m) t₀ * br m t₀ y +
              (gt t₀ y)⁻¹ k m * deriv (fun s => br m s y) t₀)) t₀ :=
          (HasDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) =>
            (hi m).hasDerivAt.mul (hb m).hasDerivAt).const_mul (1 / 2 : ℝ)
        simpa only [hbv] using hs.deriv
    have hd_dinv : ∀ m, DifferentiableAt ℝ (fun y => deriv (fun s => (gt s y)⁻¹ k m) t₀) 0 :=
      fun m => by
        let ev1 : (ℝ × Euc n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
        have he1 : (fun y => deriv (fun s => (gt s y)⁻¹ k m) t₀) =ᶠ[nhds 0]
            fun y => ev1 (fderiv ℝ (fun p : ℝ × Euc n => (gt p.1 p.2)⁻¹ k m) (t₀, y)) :=
          ((continuousAt_const.prodMk continuousAt_id).eventually (ev_diff (hinv_jt k m))).mono
            fun y (hy : DifferentiableAt ℝ (fun p : ℝ × Euc n => (gt p.1 p.2)⁻¹ k m) (t₀, y)) => by
              let f0 : ℝ × Euc n → ℝ := fun p => (gt p.1 p.2)⁻¹ k m
              have hy0 : HasFDerivAt f0 (fderiv ℝ f0 (t₀, y)) (t₀, y) := hy.hasFDerivAt
              have hmk : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t₀ :=
                (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ y)
              exact (HasFDerivAt.comp_hasDerivAt t₀ hy0 hmk).deriv
        exact (((ev1.contDiff.contDiffAt.comp (t₀, 0)
          ((hinv_jt k m).fderiv_right (m := (⊤ : ℕ∞)) (by simp))).comp 0
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)).congr_of_eventuallyEq he1
    have hbr_d : ∀ m, DifferentiableAt ℝ (fun y => br m t₀ y) 0 := fun m =>
      ((hbr_jt m).comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    let rbr : Fin n → Euc n → ℝ := fun m y =>
      pDeriv (fun z => ricciCoord gm z b m) y a + pDeriv (fun z => ricciCoord gm z a m) y b -
        pDeriv (fun z => ricciCoord gm z a b) y m
    have hrbr_d : ∀ m, DifferentiableAt ℝ (rbr m) 0 := fun m =>
      (((contDiffAt_pDeriv (contDiffAt_ricci hgc hdet0 b m) a).add
        (contDiffAt_pDeriv (contDiffAt_ricci hgc hdet0 a m) b)).sub
        (contDiffAt_pDeriv (contDiffAt_ricci hgc hdet0 a b) m)).differentiableAt (by simp)
    have hinv_d : ∀ m, DifferentiableAt ℝ (fun y => (gm y)⁻¹ k m) 0 :=
      fun m => (contDiffAt_inv hgc hdet0 k m).differentiableAt (by simp)
    have hdin0 : ∀ m, pDeriv (fun y => (gm y)⁻¹ k m) 0 q = 0 := fun m => by
      rw [pDeriv_inv hgc hdet0]; simp [gm, hd1]
    have hpbr : ∀ m, pDeriv (fun y => br m t₀ y) 0 q =
        2 * pDeriv (fun y => christoffel gm y m a b) 0 q := fun m => by
      rw [hdΓ0]
      change pDeriv (fun y => (pDeriv (fun z => gm z b m) y a +
        pDeriv (fun z => gm z a m) y b) - pDeriv (fun z => gm z a b) y m) 0 q = _
      rw [pDeriv_sub (((contDiffAt_pDeriv (hgc b m) a).add
            (contDiffAt_pDeriv (hgc a m) b)).differentiableAt (by simp))
            ((contDiffAt_pDeriv (hgc a b) m).differentiableAt (by simp)),
          pDeriv_add ((contDiffAt_pDeriv (hgc b m) a).differentiableAt (by simp))
            ((contDiffAt_pDeriv (hgc a m) b).differentiableAt (by simp))]; ring
    rw [pDeriv_congr hev, pDeriv_const_mul,
      pDeriv_sum (f := fun m y => deriv (fun s => (gt s y)⁻¹ k m) t₀ * br m t₀ y +
          (gm y)⁻¹ k m * (-2 * rbr m y)) _
        fun m _ => ((hd_dinv m).fun_mul (hbr_d m)).fun_add
          ((hinv_d m).fun_mul ((differentiableAt_const _).fun_mul (hrbr_d m)))]
    trans (1 / 2 : ℝ) * ∑ m,
        ((2 * Rc k m) * (2 * pDeriv (fun y => christoffel gm y m a b) 0 q) +
          (1 : Matrix (Fin n) (Fin n) ℝ) k m * (-2 * pDeriv (rbr m) 0 q))
    · congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      rw [pDeriv_add ((hd_dinv m).fun_mul (hbr_d m))
            ((hinv_d m).fun_mul ((differentiableAt_const _).fun_mul (hrbr_d m))),
          pDeriv_mul (hd_dinv m) (hbr_d m),
          pDeriv_mul (hinv_d m) ((differentiableAt_const _).fun_mul (hrbr_d m)),
          pDeriv_const_mul, show br m t₀ 0 = 0 by simp [br, hd1],
          (hdt_inv k m).deriv, hpbr m, hdin0 m, show gm 0 = 1 from h1, inv_one]; ring
    · have hrk : pDeriv (rbr k) 0 q = d2Rc q a b k + d2Rc q b a k - d2Rc q k a b := by
        simp only [rbr]
        rw [pDeriv_sub (((contDiffAt_pDeriv (contDiffAt_ricci hgc hdet0 b k) a).add
              (contDiffAt_pDeriv (contDiffAt_ricci hgc hdet0 a k) b)).differentiableAt (by simp))
              ((contDiffAt_pDeriv (contDiffAt_ricci hgc hdet0 a b) k).differentiableAt (by simp)),
            pDeriv_add ((contDiffAt_pDeriv (contDiffAt_ricci hgc hdet0 b k) a).differentiableAt (by simp))
              ((contDiffAt_pDeriv (contDiffAt_ricci hgc hdet0 a k) b).differentiableAt (by simp))]
      simp only [Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hrk]
      have hlin : (1 / 2 : ℝ) * ∑ m, 2 * Rc k m * (2 * pDeriv (fun y => christoffel gm y m a b) 0 q) =
          2 * ∑ m, Rc k m * pDeriv (fun y => christoffel gm y m a b) 0 q := by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      linarith
  -- Time derivative of Ric_{jl} at (t₀, 0):
  have hdt_Ric : ∀ j l, HasDerivAt (fun s => ricciCoord (gt s) 0 j l)
      (2 * (∑ i, ∑ m, riemann04 gm 0 i j m l * Rc i m) +
        ∑ i, (d2Rc i i j l - d2Rc i j l i - d2Rc i l j i + d2Rc j l i i)) t₀ := by
    intro j l
    have hd_dG : ∀ q k a b,
        DifferentiableAt ℝ (fun s => pDeriv (fun y => christoffel (gt s) y k a b) 0 q) t₀ :=
      fun q k a b => ((hpD_jt (hΓ_jt k a b) q).comp t₀
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have hd_G : ∀ k a b, DifferentiableAt ℝ (fun s => christoffel (gt s) 0 k a b) t₀ :=
      fun k a b => ((hΓ_jt k a b).comp t₀
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have h1i : ∀ i : Fin n, HasDerivAt (fun s => riemann13 (gt s) 0 i j l i)
        (deriv (fun s => pDeriv (fun y => christoffel (gt s) y i j l) 0 i) t₀ -
          deriv (fun s => pDeriv (fun y => christoffel (gt s) y i i l) 0 j) t₀) t₀ := fun i => by
      have hq : HasDerivAt (fun s => ∑ r, (christoffel (gt s) 0 i i r * christoffel (gt s) 0 r j l -
          christoffel (gt s) 0 i j r * christoffel (gt s) 0 r i l)) 0 t₀ := by
        have h := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) =>
          ((hd_G i i r).hasDerivAt.fun_mul (hd_G r j l).hasDerivAt).fun_sub
            ((hd_G i j r).hasDerivAt.fun_mul (hd_G r i l).hasDerivAt)
        exact h.congr_deriv (by simp [show ∀ k a b, christoffel (gt t₀) 0 k a b = 0 from hΓ0])
      exact (((hd_dG i i j l).hasDerivAt.fun_sub (hd_dG j i i l).hasDerivAt).fun_add hq).congr_deriv
        (add_zero _)
    have htot : HasDerivAt (fun s => ricciCoord (gt s) 0 j l)
        (∑ i : Fin n, (deriv (fun s => pDeriv (fun y => christoffel (gt s) y i j l) 0 i) t₀ -
          deriv (fun s => pDeriv (fun y => christoffel (gt s) y i i l) 0 j) t₀)) t₀ :=
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h1i i
    convert htot using 1
    simp only [hdt_dΓ]
    have hr04 : ∀ i m, riemann04 gm 0 i j m l =
        pDeriv (fun y => christoffel gm y m j l) 0 i -
          pDeriv (fun y => christoffel gm y m i l) 0 j := fun i m => by
      simp [riemann04, show gm 0 = 1 from h1, Matrix.one_apply, riemann13, hΓ0]
    have hd2_s : ∀ p q a b, d2Rc p q b a = d2Rc p q a b := fun p q a b => by
      have hrs : (fun z => ricciCoord gm z b a) =ᶠ[nhds 0] fun z => ricciCoord gm z a b :=
        (hgev.eventually_nhds.and hpos).mono fun z ⟨hz, hpz⟩ => ricci_symm hz hpz a b
      exact pDeriv_congr (hrs.eventually_nhds.mono fun y hy => pDeriv_congr hy q) p
    have hd2_c : ∀ p q a b, d2Rc q p a b = d2Rc p q a b := fun p q a b =>
      pDeriv_comm (contDiffAt_ricci hgc hdet0 a b) q p
    have hterm : ∀ i : Fin n,
        (2 * (∑ m, Rc i m * pDeriv (fun y => christoffel gm y m j l) 0 i) -
           (d2Rc i j l i + d2Rc i l j i - d2Rc i i j l)) -
        (2 * (∑ m, Rc i m * pDeriv (fun y => christoffel gm y m i l) 0 j) -
           (d2Rc j i l i + d2Rc j l i i - d2Rc j i i l)) =
        2 * (∑ m, riemann04 gm 0 i j m l * Rc i m) +
          (d2Rc i i j l - d2Rc i j l i - d2Rc i l j i + d2Rc j l i i) := fun i => by
      have e1 : d2Rc j i l i = d2Rc i j l i := hd2_c i j l i
      have e2 : d2Rc j i i l = d2Rc i j l i := (hd2_c i j i l).trans (hd2_s i j l i)
      have e3 : ∑ m, riemann04 gm 0 i j m l * Rc i m =
          (∑ m, Rc i m * pDeriv (fun y => christoffel gm y m j l) 0 i) -
            (∑ m, Rc i m * pDeriv (fun y => christoffel gm y m i l) 0 j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by rw [hr04]; ring
      rw [e1, e2, e3]; ring
    calc 2 * (∑ i, ∑ m, riemann04 gm 0 i j m l * Rc i m) +
          ∑ i, (d2Rc i i j l - d2Rc i j l i - d2Rc i l j i + d2Rc j l i i)
        = ∑ i, (2 * (∑ m, riemann04 gm 0 i j m l * Rc i m) +
            (d2Rc i i j l - d2Rc i j l i - d2Rc i l j i + d2Rc j l i i)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl fun i _ => (hterm i).symm
  exact ⟨hdt_inv, hdt_Ric⟩

lemma bochner_lichnerowicz_normal {n : ℕ} {gt : ℝ → Euc n → Matrix (Fin n) (Fin n) ℝ}
    {t₀ : ℝ}
    (hsm_ev : ∀ᶠ p in nhds (t₀, (0 : Euc n)),
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Euc n => gt q.1 q.2 i j) p)
    (hpos : ∀ᶠ y in nhds (0 : Euc n), (gt t₀ y).PosDef)
    (h1 : gt t₀ 0 = 1) (hd1 : ∀ k a b, pDeriv (fun y => gt t₀ y a b) 0 k = 0)
    (hflow : ∀ᶠ p in nhds (t₀, (0 : Euc n)), ∀ i j,
      HasDerivAt (fun s => gt s p.2 i j) (-2 * ricciCoord (gt p.1) p.2 i j) p.1) :
    HasDerivAt (fun s => ricNormSq (gt s) 0)
      ((∑ i : Fin n, pDeriv (fun y => pDeriv (ricNormSq (gt t₀)) y i) 0 i) -
        2 * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          pDeriv (fun y => ricciCoord (gt t₀) y j l) 0 i ^ 2) +
        4 * (∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n, ∑ l : Fin n,
          riemann04 (gt t₀) 0 i j m l * ricciCoord (gt t₀) 0 i m *
            ricciCoord (gt t₀) 0 j l)) t₀ := by
  let gm := gt t₀
  let A2 : Fin n → Fin n → Fin n → Fin n → ℝ := fun p q a b =>
    pDeriv (fun y => pDeriv (fun z => gm z a b) y q) 0 p
  let Rc : Fin n → Fin n → ℝ := ricciCoord gm 0
  let d2Rc : Fin n → Fin n → Fin n → Fin n → ℝ := fun p q j l =>
    pDeriv (fun y => pDeriv (fun z => ricciCoord gm z j l) y q) 0 p
  have hgc : ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => gm y a b) 0 := fun a b =>
    (hsm_ev.self_of_nhds a b).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hdet0 : (gm 0).det ≠ 0 := by change (gt t₀ 0).det ≠ 0; rw [h1, Matrix.det_one]; norm_num
  have hgc_ev : ∀ᶠ y in nhds (0 : Euc n),
      ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gm z a b) y :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hsm_ev).mono fun y hy a b =>
      (hy a b).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hgev : ∀ᶠ y in nhds (0 : Euc n), (gm y).IsSymm ∧ (gm y).det ≠ 0 ∧
      ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gm z a b) y :=
    (hpos.and hgc_ev).mono fun y ⟨hp, hc⟩ =>
        ⟨hp.isHermitian, ne_of_gt hp.det_pos, hc⟩
  have hRc_sym : ∀ j l, Rc l j = Rc j l := fun j l => ricci_symm hgev hpos.self_of_nhds j l
  have hA2_12 : ∀ p q a b, A2 q p a b = A2 p q a b := fun p q a b => pDeriv_comm (hgc a b) q p
  have hA2_34 : ∀ p q a b, A2 p q b a = A2 p q a b := fun p q a b => by
    have h0 : (fun z => gm z b a) =ᶠ[nhds 0] fun z => gm z a b :=
      hpos.mono fun z hz => congrFun (congrFun hz.isHermitian a) b
    exact pDeriv_congr (h0.eventually_nhds.mono fun y hy => pDeriv_congr hy q) p
  have hΓ0 : ∀ k a b, christoffel gm 0 k a b = 0 := fun k a b => by
    simp [christoffel, gm, h1, hd1]
  have hdΓ0 : ∀ p k a b, pDeriv (fun y => christoffel gm y k a b) 0 p =
      (1 / 2 : ℝ) * (A2 p a b k + A2 p b a k - A2 p k a b) := by
    intro p k a b
    let br : Fin n → Euc n → ℝ := fun m z =>
      pDeriv (fun w => gm w b m) z a + pDeriv (fun w => gm w a m) z b -
        pDeriv (fun w => gm w a b) z m
    have hbr_d : ∀ m, DifferentiableAt ℝ (br m) 0 := fun m =>
      (((contDiffAt_pDeriv (hgc b m) a).add (contDiffAt_pDeriv (hgc a m) b)).sub
        (contDiffAt_pDeriv (hgc a b) m)).differentiableAt (by simp)
    have hinv_d : ∀ m, DifferentiableAt ℝ (fun z => (gm z)⁻¹ k m) 0 :=
      fun m => (contDiffAt_inv hgc hdet0 k m).differentiableAt (by simp)
    change pDeriv (fun z => (1 / 2 : ℝ) * ∑ m, (gm z)⁻¹ k m * br m z) 0 p = _
    rw [pDeriv_const_mul, pDeriv_sum (f := fun m z => (gm z)⁻¹ k m * br m z) _ fun m _ => (hinv_d m).fun_mul (hbr_d m)]
    congr 1
    trans ∑ m, (1 : Matrix (Fin n) (Fin n) ℝ) k m * pDeriv (br m) 0 p
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [pDeriv_mul (hinv_d m) (hbr_d m), show br m 0 = 0 by simp [br, gm, hd1],
        mul_zero, zero_add, show gm 0 = 1 from h1, inv_one]
    · simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, br]
      rw [pDeriv_sub (((contDiffAt_pDeriv (hgc b k) a).add
            (contDiffAt_pDeriv (hgc a k) b)).differentiableAt (by simp))
            ((contDiffAt_pDeriv (hgc a b) k).differentiableAt (by simp)),
          pDeriv_add ((contDiffAt_pDeriv (hgc b k) a).differentiableAt (by simp))
            ((contDiffAt_pDeriv (hgc a k) b).differentiableAt (by simp))]
  obtain ⟨hdt_inv, hdt_Ric⟩ := bochner_lichnerowicz_normal_aux hsm_ev hpos h1 hd1 hflow
  -- Differentiate contracted second Bianchi at 0 wrt x^j:
  have hB : ∀ j l, (∑ i, d2Rc j i i l) - (1 / 2 : ℝ) * (∑ i, d2Rc j l i i) =
      (∑ i, ∑ c, (pDeriv (fun y => christoffel gm y c i i) 0 j * Rc c l +
        pDeriv (fun y => christoffel gm y c i l) 0 j * Rc i c)) -
        (1 / 2 : ℝ) * ∑ a, ∑ b, A2 j l a b * Rc a b := by
    intro j l
    have hbev : bianchiForm gm =ᶠ[nhds 0] fun _ => 0 :=
      (hgev.eventually_nhds.and hpos).mono fun y ⟨hy, hpy⟩ =>
        funext fun r => bianchiForm_eq_zero hy hpy r
    have h0 : pDeriv (fun y => bianchiForm gm y l) 0 j = 0 := by
      rw [pDeriv_congr (hbev.mono fun y hy => congrFun hy l), pDeriv_const]
    have hinv_c : ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (gm y)⁻¹ a b) 0 :=
      fun a b => contDiffAt_inv hgc hdet0 a b
    have hric_c : ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ricciCoord gm y a b) 0 :=
      fun a b => contDiffAt_ricci hgc hdet0 a b
    have hΓ_c : ∀ k a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => christoffel gm y k a b) 0 :=
      fun k a b => contDiffAt_christoffel hgc hdet0 k a b
    have hcov_c : ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => covDerivRic gm y a b l) 0 :=
      fun a b => (contDiffAt_pDeriv (hric_c b l) a).sub <| ContDiffAt.sum fun k _ =>
        ((hΓ_c k a b).mul (hric_c k l)).add ((hΓ_c k a l).mul (hric_c b k))
    have hdin0 : ∀ a b p, pDeriv (fun y => (gm y)⁻¹ a b) 0 p = 0 := fun a b p => by
      rw [pDeriv_inv hgc hdet0]; simp [gm, hd1]
    have hd2in0 : ∀ p q a b, pDeriv (fun y => pDeriv (fun z => (gm z)⁻¹ a b) y q) 0 p =
        -A2 p q a b := fun p q a b => by
      have hev : (fun y => pDeriv (fun z => (gm z)⁻¹ a b) y q) =ᶠ[nhds 0] fun y =>
          -∑ r, ∑ s, (gm y)⁻¹ a r * pDeriv (fun z => gm z r s) y q * (gm y)⁻¹ s b :=
        (hgc_ev.and ((contDiffAt_det hgc).continuousAt.eventually_ne hdet0)).mono
          fun y ⟨hc, hd⟩ => pDeriv_inv hc hd a b q
      have hneg : ∀ f : Euc n → ℝ, pDeriv (fun y => -f y) 0 p = -pDeriv f 0 p := fun f => by
        simpa only [neg_one_mul] using pDeriv_const_mul (-1) f 0 p
      rw [pDeriv_congr hev, hneg, pDeriv_sum _ fun r _ => DifferentiableAt.fun_sum fun s _ =>
        (((hinv_c a r).mul (contDiffAt_pDeriv (hgc r s) q)).mul
          (hinv_c s b)).differentiableAt (by simp)]
      congr 1
      trans ∑ r, ∑ s, (1 : Matrix (Fin n) (Fin n) ℝ) a r * A2 p q r s *
          (1 : Matrix (Fin n) (Fin n) ℝ) s b
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [pDeriv_sum _ fun s _ => (((hinv_c a r).mul (contDiffAt_pDeriv (hgc r s) q)).mul
          (hinv_c s b)).differentiableAt (by simp)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [pDeriv_mul (((hinv_c a r).mul
              (contDiffAt_pDeriv (hgc r s) q)).differentiableAt (by simp))
              ((hinv_c s b).differentiableAt (by simp)),
            pDeriv_mul ((hinv_c a r).differentiableAt (by simp))
              ((contDiffAt_pDeriv (hgc r s) q).differentiableAt (by simp)),
            hdin0, hdin0, show pDeriv (fun z => gm z r s) 0 q = 0 from hd1 q r s,
            show gm 0 = 1 from h1, inv_one]; ring
      · simp [Matrix.one_apply]
    have hpart1 : pDeriv (fun y => ∑ a, ∑ b, (gm y)⁻¹ a b * covDerivRic gm y a b l) 0 j =
        (∑ i, d2Rc j i i l) - ∑ i, ∑ c,
          (pDeriv (fun y => christoffel gm y c i i) 0 j * Rc c l +
            pDeriv (fun y => christoffel gm y c i l) 0 j * Rc i c) := by
      rw [pDeriv_sum _ fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((hinv_c a b).mul (hcov_c a b)).differentiableAt (by simp)]
      trans ∑ i, pDeriv (fun y => covDerivRic gm y i i l) 0 j
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [pDeriv_sum _ fun b _ => ((hinv_c i b).mul (hcov_c i b)).differentiableAt (by simp)]
        trans ∑ b, (1 : Matrix (Fin n) (Fin n) ℝ) i b *
            pDeriv (fun y => covDerivRic gm y i b l) 0 j
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [pDeriv_mul ((hinv_c i b).differentiableAt (by simp))
            ((hcov_c i b).differentiableAt (by simp)), hdin0, zero_mul, zero_add,
            show gm 0 = 1 from h1, inv_one]
        · simp [Matrix.one_apply]
      · rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcs : ∀ c : Fin n, DifferentiableAt ℝ
            (fun y => christoffel gm y c i i * ricciCoord gm y c l +
              christoffel gm y c i l * ricciCoord gm y i c) 0 :=
          fun c => (((hΓ_c c i i).mul (hric_c c l)).add ((hΓ_c c i l).mul (hric_c i c))).differentiableAt (by simp)
        rw [show (fun y => covDerivRic gm y i i l) = fun y =>
              pDeriv (fun z => ricciCoord gm z i l) y i -
                ∑ c, (christoffel gm y c i i * ricciCoord gm y c l +
                  christoffel gm y c i l * ricciCoord gm y i c) from rfl,
          pDeriv_sub ((contDiffAt_pDeriv (hric_c i l) i).differentiableAt (by simp))
            (DifferentiableAt.fun_sum fun c _ => hcs c)]
        congr 1
        rw [pDeriv_sum (f := fun c y => christoffel gm y c i i * ricciCoord gm y c l +
            christoffel gm y c i l * ricciCoord gm y i c) _ fun c _ => hcs c]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [pDeriv_add (((hΓ_c c i i).mul (hric_c c l)).differentiableAt (by simp))
              (((hΓ_c c i l).mul (hric_c i c)).differentiableAt (by simp)),
            pDeriv_mul ((hΓ_c c i i).differentiableAt (by simp))
              ((hric_c c l).differentiableAt (by simp)),
            pDeriv_mul ((hΓ_c c i l).differentiableAt (by simp))
              ((hric_c i c).differentiableAt (by simp)),
            hΓ0, hΓ0]; ring
    have hpart2 : pDeriv (fun y => pDeriv (scalCoord gm) y l) 0 j =
        (∑ i, d2Rc j l i i) - ∑ a, ∑ b, A2 j l a b * Rc a b := by
      have hev : (fun y => pDeriv (scalCoord gm) y l) =ᶠ[nhds 0] fun y =>
          ∑ a, ∑ b, (pDeriv (fun z => (gm z)⁻¹ a b) y l * ricciCoord gm y a b +
            (gm y)⁻¹ a b * pDeriv (fun z => ricciCoord gm z a b) y l) :=
        ((Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => ev_diff (hinv_c a b)).and
          (Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => ev_diff (hric_c a b))).mono
          fun y ⟨hi, hr⟩ => by
          change pDeriv (fun z => ∑ a, ∑ b, (gm z)⁻¹ a b * ricciCoord gm z a b) y l = _
          rw [pDeriv_sum _ fun a _ => DifferentiableAt.fun_sum fun b _ => (hi a b).fun_mul (hr a b)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [pDeriv_sum _ fun b _ => (hi a b).fun_mul (hr a b)]
          exact Finset.sum_congr rfl fun b _ => pDeriv_mul (hi a b) (hr a b) l
      rw [pDeriv_congr hev, pDeriv_sum _ fun a _ => DifferentiableAt.fun_sum fun b _ =>
        (((contDiffAt_pDeriv (hinv_c a b) l).mul (hric_c a b)).add
          ((hinv_c a b).mul (contDiffAt_pDeriv (hric_c a b) l))).differentiableAt (by simp)]
      trans ∑ a, ∑ b, (-A2 j l a b * Rc a b + (1 : Matrix (Fin n) (Fin n) ℝ) a b * d2Rc j l a b)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [pDeriv_sum _ fun b _ => (((contDiffAt_pDeriv (hinv_c a b) l).mul (hric_c a b)).add
          ((hinv_c a b).mul (contDiffAt_pDeriv (hric_c a b) l))).differentiableAt (by simp)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [pDeriv_add (((contDiffAt_pDeriv (hinv_c a b) l).mul
              (hric_c a b)).differentiableAt (by simp))
              (((hinv_c a b).mul (contDiffAt_pDeriv (hric_c a b) l)).differentiableAt (by simp)),
            pDeriv_mul ((contDiffAt_pDeriv (hinv_c a b) l).differentiableAt (by simp))
              ((hric_c a b).differentiableAt (by simp)),
            pDeriv_mul ((hinv_c a b).differentiableAt (by simp))
              ((contDiffAt_pDeriv (hric_c a b) l).differentiableAt (by simp)),
            hd2in0, hdin0, hdin0, show gm 0 = 1 from h1, inv_one]; ring
      · simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, Matrix.one_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    have hsc_c : ContDiffAt ℝ (⊤ : ℕ∞) (scalCoord gm) 0 :=
      ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => (hinv_c a b).mul (hric_c a b)
    change pDeriv (fun y => (∑ a, ∑ b, (gm y)⁻¹ a b * covDerivRic gm y a b l) -
        (1 / 2 : ℝ) * pDeriv (scalCoord gm) y l) 0 j = 0 at h0
    rw [pDeriv_sub (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((hinv_c a b).mul (hcov_c a b)).differentiableAt (by simp))
        ((differentiableAt_const _).fun_mul ((contDiffAt_pDeriv hsc_c l).differentiableAt (by simp))),
      pDeriv_const_mul, hpart1, hpart2] at h0
    linarith
  -- Spatial Laplacian ∑_i ∂_i^2 (ricNormSq gm)(0):
  have hlap : ∀ i : Fin n, pDeriv (fun y => pDeriv (ricNormSq gm) y i) 0 i =
      -2 * (∑ j, ∑ a, ∑ l, A2 i i j a * Rc j l * Rc a l) +
        2 * (∑ j, ∑ l, pDeriv (fun y => ricciCoord gm y j l) 0 i ^ 2) +
        2 * (∑ j, ∑ l, Rc j l * d2Rc i i j l) := by
    intro i
    have hinv_c : ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (gm y)⁻¹ a b) 0 :=
      fun a b => contDiffAt_inv hgc hdet0 a b
    have hric_c : ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ricciCoord gm y a b) 0 :=
      fun a b => contDiffAt_ricci hgc hdet0 a b
    have hdin0 : ∀ a b, pDeriv (fun y => (gm y)⁻¹ a b) 0 i = 0 := fun a b => by
      rw [pDeriv_inv hgc hdet0]; simp [gm, hd1]
    have hd2in0 : ∀ a b, pDeriv (fun y => pDeriv (fun z => (gm z)⁻¹ a b) y i) 0 i =
        -A2 i i a b := by
      intro a b
      have hev : (fun y => pDeriv (fun z => (gm z)⁻¹ a b) y i) =ᶠ[nhds 0] fun y =>
          -∑ r, ∑ s, (gm y)⁻¹ a r * pDeriv (fun z => gm z r s) y i * (gm y)⁻¹ s b :=
        (hgc_ev.and ((contDiffAt_det hgc).continuousAt.eventually_ne hdet0)).mono
          fun y ⟨hc, hd⟩ => pDeriv_inv hc hd a b i
      rw [pDeriv_congr hev, show pDeriv (fun y => -∑ r, ∑ s,
          (gm y)⁻¹ a r * pDeriv (fun z => gm z r s) y i * (gm y)⁻¹ s b) 0 i =
          -pDeriv (fun y => ∑ r, ∑ s,
            (gm y)⁻¹ a r * pDeriv (fun z => gm z r s) y i * (gm y)⁻¹ s b) 0 i by
        simpa only [neg_one_mul] using pDeriv_const_mul (-1) _ 0 i,
        pDeriv_sum _ fun r _ => DifferentiableAt.fun_sum fun s _ =>
          (((hinv_c a r).mul (contDiffAt_pDeriv (hgc r s) i)).mul
            (hinv_c s b)).differentiableAt (by simp)]
      congr 1
      trans ∑ r, ∑ s, (1 : Matrix (Fin n) (Fin n) ℝ) a r * A2 i i r s *
          (1 : Matrix (Fin n) (Fin n) ℝ) s b
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [pDeriv_sum _ fun s _ => (((hinv_c a r).mul (contDiffAt_pDeriv (hgc r s) i)).mul
          (hinv_c s b)).differentiableAt (by simp)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [pDeriv_mul (((hinv_c a r).mul
              (contDiffAt_pDeriv (hgc r s) i)).differentiableAt (by simp))
              ((hinv_c s b).differentiableAt (by simp)),
            pDeriv_mul ((hinv_c a r).differentiableAt (by simp))
              ((contDiffAt_pDeriv (hgc r s) i).differentiableAt (by simp)),
            hdin0, hdin0, show pDeriv (fun z => gm z r s) 0 i = 0 from hd1 i r s,
            show gm 0 = 1 from h1, inv_one]; ring
      · simp [Matrix.one_apply]
    -- Second derivative of product of 4 smooth functions:
    have hd2_4 : ∀ (f1 f2 f3 f4 : Euc n → ℝ),
        ContDiffAt ℝ (⊤ : ℕ∞) f1 0 → ContDiffAt ℝ (⊤ : ℕ∞) f2 0 →
        ContDiffAt ℝ (⊤ : ℕ∞) f3 0 → ContDiffAt ℝ (⊤ : ℕ∞) f4 0 →
        pDeriv f1 0 i = 0 → pDeriv f2 0 i = 0 →
        pDeriv (fun y => pDeriv (fun z => f1 z * f2 z * f3 z * f4 z) y i) 0 i =
          pDeriv (fun y => pDeriv f1 y i) 0 i * f2 0 * f3 0 * f4 0 +
          f1 0 * pDeriv (fun y => pDeriv f2 y i) 0 i * f3 0 * f4 0 +
          f1 0 * f2 0 * (pDeriv (fun y => pDeriv f3 y i) 0 i * f4 0 +
            2 * pDeriv f3 0 i * pDeriv f4 0 i +
            f3 0 * pDeriv (fun y => pDeriv f4 y i) 0 i) := by
      intro f1 f2 f3 f4 c1 c2 c3 c4 z1 z2
      have hd2_2 : ∀ (u v : Euc n → ℝ), ContDiffAt ℝ (⊤ : ℕ∞) u 0 → ContDiffAt ℝ (⊤ : ℕ∞) v 0 →
          pDeriv (fun y => pDeriv (fun z => u z * v z) y i) 0 i =
            pDeriv (fun y => pDeriv u y i) 0 i * v 0 + 2 * pDeriv u 0 i * pDeriv v 0 i +
              u 0 * pDeriv (fun y => pDeriv v y i) 0 i := fun u v cu cv => by
        have hev : (fun y => pDeriv (fun z => u z * v z) y i) =ᶠ[nhds 0]
            fun y => pDeriv u y i * v y + u y * pDeriv v y i :=
          ((ev_diff cu).and (ev_diff cv)).mono fun y ⟨hu, hv⟩ => pDeriv_mul hu hv i
        rw [pDeriv_congr hev,
          pDeriv_add (((contDiffAt_pDeriv cu i).mul cv).differentiableAt (by simp))
            ((cu.mul (contDiffAt_pDeriv cv i)).differentiableAt (by simp)),
          pDeriv_mul ((contDiffAt_pDeriv cu i).differentiableAt (by simp))
            (cv.differentiableAt (by simp)),
          pDeriv_mul (cu.differentiableAt (by simp))
            ((contDiffAt_pDeriv cv i).differentiableAt (by simp))]; ring
      have heq : (fun z => f1 z * f2 z * f3 z * f4 z) = fun z => (f1 z * f2 z) * (f3 z * f4 z) :=
        funext fun _ => by ring
      rw [heq, hd2_2 _ _ (c1.mul c2) (c3.mul c4), hd2_2 _ _ c1 c2, hd2_2 _ _ c3 c4,
        pDeriv_mul (c1.differentiableAt (by simp)) (c2.differentiableAt (by simp)),
        z1, z2]; ring
    have hsum_d2 : ∀ {ι : Type} (s : Finset ι) (F : ι → Euc n → ℝ),
        (∀ x ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (F x) 0) →
        pDeriv (fun y => pDeriv (fun z => ∑ x ∈ s, F x z) y i) 0 i =
          ∑ x ∈ s, pDeriv (fun y => pDeriv (F x) y i) 0 i := fun s F hF => by
      have hev : (fun y => pDeriv (fun z => ∑ x ∈ s, F x z) y i) =ᶠ[nhds 0]
          fun y => ∑ x ∈ s, pDeriv (F x) y i := by
        have hall : ∀ᶠ y in nhds (0 : Euc n), ∀ x ∈ s, DifferentiableAt ℝ (F x) y :=
          (Filter.eventually_all_finset s).mpr fun x hx => ev_diff (hF x hx)
        exact hall.mono fun y hy => pDeriv_sum s hy i
      rw [pDeriv_congr hev, pDeriv_sum s fun x hx =>
        (contDiffAt_pDeriv (hF x hx) i).differentiableAt (by simp)]
    -- unfold ricNormSq into product sum:
    have hrn : ricNormSq gm = fun z => ∑ p : Fin n × Fin n × Fin n × Fin n,
        (gm z)⁻¹ p.1 p.2.1 * (gm z)⁻¹ p.2.2.1 p.2.2.2 *
          ricciCoord gm z p.1 p.2.2.1 * ricciCoord gm z p.2.1 p.2.2.2 :=
      funext fun z => by simp [ricNormSq, ← Fintype.sum_prod_type']
    rw [hrn, show pDeriv (fun y => pDeriv (fun z => ∑ p : Fin n × Fin n × Fin n × Fin n,
        (gm z)⁻¹ p.1 p.2.1 * (gm z)⁻¹ p.2.2.1 p.2.2.2 *
          ricciCoord gm z p.1 p.2.2.1 * ricciCoord gm z p.2.1 p.2.2.2) y i) 0 i = _ from
      hsum_d2 Finset.univ _ fun p _ =>
        (((hinv_c _ _).mul (hinv_c _ _)).mul (hric_c _ _)).mul (hric_c _ _)]
    let _ := hrn
    have hpt4 : ∀ p : Fin n × Fin n × Fin n × Fin n,
        pDeriv (fun y => pDeriv (fun z =>
          (gm z)⁻¹ p.1 p.2.1 * (gm z)⁻¹ p.2.2.1 p.2.2.2 *
            ricciCoord gm z p.1 p.2.2.1 * ricciCoord gm z p.2.1 p.2.2.2) y i) 0 i =
        ((-A2 i i p.1 p.2.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.2.2.1 p.2.2.2 +
            (1 : Matrix (Fin n) (Fin n) ℝ) p.1 p.2.1 * (-A2 i i p.2.2.1 p.2.2.2)) *
            (Rc p.1 p.2.2.1 * Rc p.2.1 p.2.2.2) +
          (1 : Matrix (Fin n) (Fin n) ℝ) p.1 p.2.1 *
            (1 : Matrix (Fin n) (Fin n) ℝ) p.2.2.1 p.2.2.2 *
            (d2Rc i i p.1 p.2.2.1 * Rc p.2.1 p.2.2.2 +
              2 * pDeriv (fun z => ricciCoord gm z p.1 p.2.2.1) 0 i *
                pDeriv (fun z => ricciCoord gm z p.2.1 p.2.2.2) 0 i +
              Rc p.1 p.2.2.1 * d2Rc i i p.2.1 p.2.2.2)) := fun p => by
      rw [hd2_4 _ _ _ _ (hinv_c _ _) (hinv_c _ _) (hric_c _ _) (hric_c _ _)
        (hdin0 _ _) (hdin0 _ _), hd2in0, hd2in0]
      simp only [show gm 0 = 1 from h1, inv_one, Rc, d2Rc]; ring
    have sum_ite_c : ∀ {α : Type} [Fintype α] (P : Prop) [Decidable P] (f : α → ℝ),
        (∑ c : α, if P then f c else 0) = if P then ∑ c : α, f c else 0 :=
      fun P _ f => by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun p _ => hpt4 p]
    simp only [Fintype.sum_prod_type, Matrix.one_apply, neg_mul, add_mul,
      ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, sum_ite_c, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_assoc]
    have hsw : ∑ j, ∑ l, ∑ b, A2 i i l b * (Rc j l * Rc j b) =
        ∑ j, ∑ a, ∑ l, A2 i i j a * (Rc j l * Rc a l) := by
      let e3 : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n) :=
        { toFun := fun ⟨j, l, b⟩ => (l, b, j)
          invFun := fun ⟨j, a, l⟩ => (l, j, a)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      calc ∑ j, ∑ l, ∑ b, A2 i i l b * (Rc j l * Rc j b)
          = ∑ w : Fin n × Fin n × Fin n, A2 i i w.2.1 w.2.2 * (Rc w.1 w.2.1 * Rc w.1 w.2.2) := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ w : Fin n × Fin n × Fin n, A2 i i w.1 w.2.1 * (Rc w.1 w.2.2 * Rc w.2.1 w.2.2) :=
            Fintype.sum_equiv e3 _ _ fun ⟨j, l, b⟩ => by
              dsimp [e3]; rw [hRc_sym j l, hRc_sym j b]
        _ = _ := by simp only [Fintype.sum_prod_type]
    have hsw2 : ∑ j, ∑ l, d2Rc i i j l * Rc j l = ∑ j, ∑ l, Rc j l * d2Rc i i j l :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hsq : ∑ j, ∑ l, 2 * (pDeriv (fun z => ricciCoord gm z j l) 0 i *
        pDeriv (fun z => ricciCoord gm z j l) 0 i) =
        2 * ∑ j, ∑ l, pDeriv (fun z => ricciCoord gm z j l) 0 i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have ha3 : ∑ j, ∑ a, ∑ l, A2 i i j a * (Rc j l * Rc a l) =
        ∑ j, ∑ a, ∑ l, A2 i i j a * Rc j l * Rc a l :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm
    rw [hsw, ha3, hsw2, hsq]; ring
  -- Combine time derivative of ricNormSq with hlap and hB — exact algebraic cancellation!
  have hdt_norm : HasDerivAt (fun s => ricNormSq (gt s) 0)
      (4 * (∑ j, ∑ a, ∑ l, Rc j a * Rc j l * Rc a l) +
        2 * (∑ j, ∑ l, Rc j l *
          (2 * (∑ i, ∑ m, riemann04 gm 0 i j m l * Rc i m) +
            ∑ i, (d2Rc i i j l - d2Rc i j l i - d2Rc i l j i + d2Rc j l i i)))) t₀ := by
    have h1term : ∀ j a l b : Fin n,
        HasDerivAt (fun s => (gt s 0)⁻¹ j a * (gt s 0)⁻¹ l b *
            ricciCoord (gt s) 0 j l * ricciCoord (gt s) 0 a b)
          ((2 * Rc j a) * (1 : Matrix (Fin n) (Fin n) ℝ) l b * Rc j l * Rc a b +
           (1 : Matrix (Fin n) (Fin n) ℝ) j a * (2 * Rc l b) * Rc j l * Rc a b +
           (1 : Matrix (Fin n) (Fin n) ℝ) j a * (1 : Matrix (Fin n) (Fin n) ℝ) l b *
             (2 * (∑ i, ∑ m, riemann04 gm 0 i j m l * Rc i m) +
               ∑ i, (d2Rc i i j l - d2Rc i j l i - d2Rc i l j i + d2Rc j l i i)) * Rc a b +
           (1 : Matrix (Fin n) (Fin n) ℝ) j a * (1 : Matrix (Fin n) (Fin n) ℝ) l b * Rc j l *
             (2 * (∑ i, ∑ m, riemann04 gm 0 i a m b * Rc i m) +
               ∑ i, (d2Rc i i a b - d2Rc i a b i - d2Rc i b a i + d2Rc a b i i))) t₀ := by
      intro j a l b
      have h := (((hdt_inv j a).fun_mul (hdt_inv l b)).fun_mul (hdt_Ric j l)).fun_mul (hdt_Ric a b)
      have hinv1 : ∀ p q, (gt t₀ 0)⁻¹ p q = (1 : Matrix (Fin n) (Fin n) ℝ) p q := fun p q => by
        rw [h1, inv_one]
      refine h.congr_deriv ?_
      simp only [hinv1, Rc, gm, d2Rc]; ring
    have htot := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
        HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) =>
          HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => h1term j a l b
    refine htot.congr_deriv ?_
    have sum_ite_c : ∀ {α : Type} [Fintype α] (P : Prop) [Decidable P] (f : α → ℝ),
        (∑ c : α, if P then f c else 0) = if P then ∑ c : α, f c else 0 :=
      fun P _ f => by split_ifs <;> simp
    simp only [Finset.sum_add_distrib, Matrix.one_apply, mul_ite, ite_mul, one_mul, zero_mul,
      mul_one, mul_zero, sum_ite_c, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsw : ∑ j, ∑ l, ∑ b, 2 * Rc l b * Rc j l * Rc j b =
        ∑ j, ∑ a, ∑ l, 2 * Rc j a * Rc j l * Rc a l := by
      let e3 : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n) :=
        { toFun := fun ⟨j, l, b⟩ => (l, b, j)
          invFun := fun ⟨j, a, l⟩ => (l, j, a)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      calc ∑ j, ∑ l, ∑ b, 2 * Rc l b * Rc j l * Rc j b
          = ∑ w : Fin n × Fin n × Fin n, 2 * Rc w.2.1 w.2.2 * Rc w.1 w.2.1 * Rc w.1 w.2.2 := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ w : Fin n × Fin n × Fin n, 2 * Rc w.1 w.2.1 * Rc w.1 w.2.2 * Rc w.2.1 w.2.2 :=
            Fintype.sum_equiv e3 _ _ fun ⟨j, l, b⟩ => by
              dsimp [e3]; rw [hRc_sym j l, hRc_sym j b]
        _ = _ := by simp only [Fintype.sum_prod_type]
    have hsw3 : ∀ (f : Fin n → Fin n → ℝ),
        (∑ j, ∑ l, f j l * Rc j l) = ∑ j, ∑ l, Rc j l * f j l := fun f =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hpull2 : ∑ j, ∑ a, ∑ l, 2 * Rc j a * Rc j l * Rc a l =
        2 * ∑ j, ∑ a, ∑ l, Rc j a * Rc j l * Rc a l := by
      simp only [Finset.mul_sum, mul_assoc]
    rw [hsw, hpull2, hsw3]; ring
  refine hdt_norm.congr_deriv ?_
  rw [Finset.sum_congr rfl fun i _ => hlap i]
  -- Exact cancellation: 4 tr(Ric^3) - 4 ∑ Rc_{jl} B_{jl} + 2 ∑ A2_{ii,ja} Rc_{jl} Rc_{al} = 0!
  have hd2_rew : ∑ j, ∑ l, Rc j l * ∑ i, (d2Rc i i j l - d2Rc i j l i - d2Rc i l j i + d2Rc j l i i) =
      (∑ i, ∑ j, ∑ l, Rc j l * d2Rc i i j l) -
        2 * ∑ j, ∑ l, Rc j l * ((∑ i, d2Rc j i i l) - (1 / 2 : ℝ) * ∑ i, d2Rc j l i i) := by
    have hc : ∀ p q a b, d2Rc q p a b = d2Rc p q a b := fun p q a b =>
      pDeriv_comm (contDiffAt_ricci hgc hdet0 a b) q p
    have hs : ∀ p q a b, d2Rc p q b a = d2Rc p q a b := fun p q a b => by
      have hrs : (fun z => ricciCoord gm z b a) =ᶠ[nhds 0] fun z => ricciCoord gm z a b :=
        (hgev.eventually_nhds.and hpos).mono fun z ⟨hz, hpz⟩ => ricci_symm hz hpz a b
      exact pDeriv_congr (hrs.eventually_nhds.mono fun y hy => pDeriv_congr hy q) p
    have t1 : ∑ j, ∑ l, ∑ i, Rc j l * d2Rc i i j l = ∑ i, ∑ j, ∑ l, Rc j l * d2Rc i i j l := by
      trans ∑ j, ∑ i, ∑ l, Rc j l * d2Rc i i j l
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · exact Finset.sum_comm
    have t2 : ∑ j, ∑ l, ∑ i, Rc j l * d2Rc i j l i = ∑ j, ∑ l, ∑ i, Rc j l * d2Rc j i i l :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun i _ => by rw [hc j i, hs j i i l]
    have t3 : ∑ j, ∑ l, ∑ i, Rc j l * d2Rc i l j i = ∑ j, ∑ l, ∑ i, Rc j l * d2Rc j i i l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun i _ => by rw [hRc_sym l j, hc j i, hs j i i l]
    have t4 : 2 * ∑ j, ∑ l, Rc j l * ((∑ i, d2Rc j i i l) - (1 / 2 : ℝ) * ∑ i, d2Rc j l i i) =
        2 * (∑ j, ∑ l, ∑ i, Rc j l * d2Rc j i i l) - ∑ j, ∑ l, ∑ i, Rc j l * d2Rc j l i i := by
      have h12 : ∑ j, ∑ l, Rc j l * ((1 / 2 : ℝ) * ∑ i, d2Rc j l i i) =
          (1 / 2 : ℝ) * ∑ j, ∑ l, ∑ i, Rc j l * d2Rc j l i i := by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      simp only [mul_sub, Finset.sum_sub_distrib, h12]
      simp only [Finset.mul_sum]; ring
    have hmul2 : 2 * (∑ j, ∑ l, ∑ i, Rc j l * d2Rc j i i l) =
        (∑ j, ∑ l, ∑ i, Rc j l * d2Rc j i i l) + (∑ j, ∑ l, ∑ i, Rc j l * d2Rc j i i l) :=
      two_mul _
    rw [t4, hmul2]
    simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      t1, t2, t3]
    ring
  have hRc_A2 : ∀ j c, Rc j c =
      (1 / 2 : ℝ) * ∑ i, (A2 i c j i + A2 j i i c - A2 i i j c - A2 j c i i) := fun j c => by
    have : Rc j c = ∑ i, riemann04 gm 0 i j i c := by
      simp [Rc, ricciCoord, riemann04, show gm 0 = 1 from h1, Matrix.one_apply]
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => riemann04_normal hgc h1 hd1 i j i c
  have hcancel1 : 4 * (∑ j, ∑ c, ∑ l, Rc j c * Rc j l * Rc c l) -
      4 * (∑ j, ∑ l, Rc j l * ∑ i, ∑ c, pDeriv (fun y => christoffel gm y c i i) 0 j * Rc c l) +
      2 * (∑ i, ∑ j, ∑ c, ∑ l, A2 i i j c * Rc j l * Rc c l) = 0 := by
    have sA : ∑ j, ∑ c, ∑ l, ∑ i, A2 i c j i * Rc j l * Rc c l =
        ∑ j, ∑ c, ∑ l, ∑ i, A2 j i i c * Rc j l * Rc c l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [hA2_12 j i, hA2_34 j i i c]; ring
    have sG : ∑ j, ∑ l, Rc j l * ∑ i, ∑ c, pDeriv (fun y => christoffel gm y c i i) 0 j * Rc c l =
        ∑ j, ∑ c, ∑ l, ∑ i, (A2 j i i c - (1 / 2 : ℝ) * A2 j c i i) * Rc j l * Rc c l := by
      simp only [hdΓ0, Finset.mul_sum]
      let e4 : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n × Fin n) :=
        { toFun := fun ⟨j, l, i, c⟩ => (j, c, l, i)
          invFun := fun ⟨j, c, l, i⟩ => (j, l, i, c)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      simp only [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e4 _ _ fun ⟨j, l, i, c⟩ => by dsimp [e4]; ring
    have sI : ∑ i, ∑ j, ∑ c, ∑ l, A2 i i j c * Rc j l * Rc c l =
        ∑ j, ∑ c, ∑ l, ∑ i, A2 i i j c * Rc j l * Rc c l := by
      let e4 : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n × Fin n) :=
        { toFun := fun ⟨i, j, c, l⟩ => (j, c, l, i)
          invFun := fun ⟨j, c, l, i⟩ => (i, j, c, l)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      simp only [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e4 _ _ fun ⟨_, _, _, _⟩ => rfl
    have sR : ∑ j, ∑ c, ∑ l, Rc j c * Rc j l * Rc c l =
        (1 / 2 : ℝ) * ∑ j, ∑ c, ∑ l, ∑ i,
          (2 * A2 j i i c - A2 i i j c - A2 j c i i) * Rc j l * Rc c l := by
      trans (1 / 2 : ℝ) * ∑ j, ∑ c, ∑ l, ∑ i,
          (A2 i c j i + A2 j i i c - A2 i i j c - A2 j c i i) * Rc j l * Rc c l
      · simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun l _ => ?_
        rw [hRc_A2 j c]
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      · congr 1
        simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, sA, two_mul]
    rw [sR, sG, sI]
    have hcomb : ∀ (f1 f2 f3 : Fin n → Fin n → Fin n → Fin n → ℝ),
        4 * ((1 / 2 : ℝ) * ∑ j, ∑ c, ∑ l, ∑ i, (2 * f1 j c l i - f2 j c l i - f3 j c l i)) -
        4 * (∑ j, ∑ c, ∑ l, ∑ i, (f1 j c l i - (1 / 2 : ℝ) * f3 j c l i)) +
        2 * (∑ j, ∑ c, ∑ l, ∑ i, f2 j c l i) = 0 := fun f1 f2 f3 => by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    simpa only [sub_mul, mul_assoc] using hcomb
      (fun j c l i => A2 j i i c * (Rc j l * Rc c l))
      (fun j c l i => A2 i i j c * (Rc j l * Rc c l))
      (fun j c l i => A2 j c i i * (Rc j l * Rc c l))
  have hcancel2 : -4 * (∑ j, ∑ l, Rc j l *
        ∑ i, ∑ c, pDeriv (fun y => christoffel gm y c i l) 0 j * Rc i c) +
      2 * (∑ j, ∑ l, Rc j l * ∑ i, ∑ c, A2 j l i c * Rc i c) = 0 := by
    have h1jl : ∀ j l, -2 * (∑ i, ∑ c, (A2 j i l c + A2 j l i c - A2 j c i l) * Rc i c) +
        2 * (∑ i, ∑ c, A2 j l i c * Rc i c) = 0 := fun j l => by
      have hsw : ∑ i, ∑ c, A2 j c i l * Rc i c = ∑ i, ∑ c, A2 j i l c * Rc i c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by
          rw [hA2_34 j i c l, hRc_sym c i]
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsw]; ring
    trans ∑ j, ∑ l, Rc j l * (-2 * (∑ i, ∑ c, (A2 j i l c + A2 j l i c - A2 j c i l) * Rc i c) +
        2 * (∑ i, ∑ c, A2 j l i c * Rc i c))
    · have h1p : -4 * (∑ j, ∑ l, Rc j l *
          ∑ i, ∑ c, pDeriv (fun y => christoffel gm y c i l) 0 j * Rc i c) =
          ∑ j, ∑ l, Rc j l *
            (-2 * ∑ i, ∑ c, (A2 j i l c + A2 j l i c - A2 j c i l) * Rc i c) := by
        rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [hdΓ0, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      have h2p : 2 * (∑ j, ∑ l, Rc j l * ∑ i, ∑ c, A2 j l i c * Rc i c) =
          ∑ j, ∑ l, Rc j l * (2 * ∑ i, ∑ c, A2 j l i c * Rc i c) := by
        simp only [Finset.mul_sum, mul_left_comm]
      rw [h1p, h2p, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => (mul_add _ _ _).symm
    · simp only [h1jl, mul_zero, Finset.sum_const_zero]
  have hrm_sw : ∑ j, ∑ l, Rc j l * (2 * ∑ i, ∑ m, riemann04 gm 0 i j m l * Rc i m) =
      2 * ∑ i, ∑ j, ∑ m, ∑ l, riemann04 gm 0 i j m l * Rc i m * Rc j l := by
    let e4 : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n × Fin n) :=
      { toFun := fun ⟨j, l, i, m⟩ => (i, j, m, l)
        invFun := fun ⟨i, j, m, l⟩ => (j, l, i, m)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    calc ∑ j, ∑ l, Rc j l * (2 * ∑ i, ∑ m, riemann04 gm 0 i j m l * Rc i m)
        = ∑ w : Fin n × Fin n × Fin n × Fin n,
            Rc w.1 w.2.1 * (2 * (riemann04 gm 0 w.2.2.1 w.1 w.2.2.2 w.2.1 *
              Rc w.2.2.1 w.2.2.2)) := by
          simp only [Fintype.sum_prod_type, Finset.mul_sum]
      _ = ∑ w : Fin n × Fin n × Fin n × Fin n,
            2 * (riemann04 gm 0 w.1 w.2.1 w.2.2.1 w.2.2.2 *
              Rc w.1 w.2.2.1 * Rc w.2.1 w.2.2.2) :=
          Fintype.sum_equiv e4 _ _ fun ⟨_, _, _, _⟩ => by dsimp [e4]; ring
      _ = _ := by simp only [Fintype.sum_prod_type, Finset.mul_sum]
  have hdt_sp : ∑ j, ∑ l, Rc j l *
      (2 * (∑ i, ∑ m, riemann04 gm 0 i j m l * Rc i m) +
        ∑ i, (d2Rc i i j l - d2Rc i j l i - d2Rc i l j i + d2Rc j l i i)) =
      2 * (∑ i, ∑ j, ∑ m, ∑ l, riemann04 gm 0 i j m l * Rc i m * Rc j l) +
        ((∑ i, ∑ j, ∑ l, Rc j l * d2Rc i i j l) -
          2 * (∑ j, ∑ l, Rc j l * ∑ i, ∑ c,
              pDeriv (fun y => christoffel gm y c i i) 0 j * Rc c l) -
          2 * (∑ j, ∑ l, Rc j l * ∑ i, ∑ c,
              pDeriv (fun y => christoffel gm y c i l) 0 j * Rc i c) +
          (∑ j, ∑ l, Rc j l * ∑ i, ∑ c, A2 j l i c * Rc i c)) := by
    have hsp0 : ∑ j, ∑ l, Rc j l *
        (2 * (∑ i, ∑ m, riemann04 gm 0 i j m l * Rc i m) +
          ∑ i, (d2Rc i i j l - d2Rc i j l i - d2Rc i l j i + d2Rc j l i i)) =
        (∑ j, ∑ l, Rc j l * (2 * ∑ i, ∑ m, riemann04 gm 0 i j m l * Rc i m)) +
          ∑ j, ∑ l, Rc j l *
            ∑ i, (d2Rc i i j l - d2Rc i j l i - d2Rc i l j i + d2Rc j l i i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => mul_add _ _ _
    rw [hsp0, hrm_sw, hd2_rew]
    have hBs : 2 * ∑ j, ∑ l, Rc j l * ((∑ i, d2Rc j i i l) - (1 / 2 : ℝ) * ∑ i, d2Rc j l i i) =
        2 * (∑ j, ∑ l, Rc j l * ∑ i, ∑ c,
            pDeriv (fun y => christoffel gm y c i i) 0 j * Rc c l) +
        2 * (∑ j, ∑ l, Rc j l * ∑ i, ∑ c,
            pDeriv (fun y => christoffel gm y c i l) 0 j * Rc i c) -
        (∑ j, ∑ l, Rc j l * ∑ i, ∑ c, A2 j l i c * Rc i c) := by
      have h12 : ∀ j l, Rc j l * ((1 / 2 : ℝ) * ∑ a, ∑ b, A2 j l a b * Rc a b) =
          (1 / 2 : ℝ) * (Rc j l * ∑ a, ∑ b, A2 j l a b * Rc a b) := fun _ _ => by ring
      simp only [hB, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        h12, ← Finset.mul_sum]; ring
    rw [hBs]; ring
  have hlap_sp : ∑ i, (-2 * (∑ j, ∑ a, ∑ l, A2 i i j a * Rc j l * Rc a l) +
      2 * (∑ j, ∑ l, pDeriv (fun y => ricciCoord gm y j l) 0 i ^ 2) +
      2 * (∑ j, ∑ l, Rc j l * d2Rc i i j l)) =
      -2 * (∑ i, ∑ j, ∑ a, ∑ l, A2 i i j a * Rc j l * Rc a l) +
      2 * (∑ i, ∑ j, ∑ l, pDeriv (fun y => ricciCoord gm y j l) 0 i ^ 2) +
      2 * (∑ i, ∑ j, ∑ l, Rc j l * d2Rc i i j l) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdt_sp, hlap_sp]; linarith

/-! ### Section 5: Parabolic maximum principle on closed $4$-manifolds and main disproof -/

lemma chartMetric_posDef {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (⊤ : ℕ∞) M] (g : RiemMetric n M)
    {e : OpenPartialHomeomorph M (Euc n)} (he : e ∈ atlas (Euc n) M)
    {y : Euc n} (hy : y ∈ e.target) :
    (chartMetricMat g.toBilin e y).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j; simp [chartMetricMat, g.symm]
  · let u : TangentSpace (𝓡 n) (e.symm y) :=
      ∑ i : Fin n, v i • mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single i 1)
    have heq : dotProduct v ((chartMetricMat g.toBilin e y).mulVec v) =
        g.toBilin (e.symm y) u u := by
      simp only [u, dotProduct, Matrix.mulVec, chartMetricMat, Matrix.of_apply,
        map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [g.symm (e.symm y)]; ring
    change 0 < dotProduct v ((chartMetricMat g.toBilin e y).mulVec v)
    rw [heq]; refine g.pos (e.symm y) u fun hu => hv ?_
    have hcomp : (mfderiv (𝓡 n) (𝓡 n) e (e.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) e.symm y) =
        ContinuousLinearMap.id ℝ (Euc n) := by
      rw [← mfderiv_comp y (mdifferentiableAt_atlas he (e.map_target hy))
        (mdifferentiableAt_atlas_symm he hy)]
      have hev : e ∘ e.symm =ᶠ[nhds y] id :=
        Filter.eventually_of_mem (e.open_target.mem_nhds hy) fun z hz => e.right_inv hz
      exact (Filter.EventuallyEq.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n) hev).trans mfderiv_id
    have h0 : ∑ i : Fin n, v i • (EuclideanSpace.single i (1 : ℝ) : Euc n) = 0 := by
      have heq_u : ∑ i : Fin n, v i • (EuclideanSpace.single i (1 : ℝ) : Euc n) =
          mfderiv (𝓡 n) (𝓡 n) e (e.symm y) u := by
        simp only [u, map_sum, map_smul]
        exact Finset.sum_congr rfl fun i _ => congrArg (v i • ·)
          (congrArg (fun L => L (EuclideanSpace.single i 1)) hcomp).symm
      rw [heq_u, hu]; exact (mfderiv (𝓡 n) (𝓡 n) e (e.symm y)).map_zero
    funext i
    have hi := congrArg (fun w : Euc n => w.ofLp i) h0
    simpa [EuclideanSpace.single, PiLp.single_apply, Pi.single_apply] using hi

lemma atlas_change_contDiffAt {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (⊤ : ℕ∞) M] {e₁ e₂ : OpenPartialHomeomorph M (Euc n)}
    (he₁ : e₁ ∈ atlas (Euc n) M) (he₂ : e₂ ∈ atlas (Euc n) M)
    {y : Euc n} (hy : y ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) y := by
  have hmem_gp : e₁.symm.trans e₂ ∈ contDiffGroupoid (⊤ : ℕ∞) (𝓡 n) :=
    StructureGroupoid.compatible (contDiffGroupoid (⊤ : ℕ∞) (𝓡 n)) he₁ he₂
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) (e₁.target ∩ e₁.symm ⁻¹' e₂.source) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
      simpa [contDiffPregroupoid] using (mem_groupoid_of_pregroupoid.mp hmem_gp).1
    simpa [OpenPartialHomeomorph.trans_source] using h1
  have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
    e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target e₂.open_source
  exact (hcd y hy).contDiffAt (hopen.mem_nhds hy)

lemma chartMetric_transition {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (⊤ : ℕ∞) M] (g : RiemMetric n M)
    {e₁ e₂ : OpenPartialHomeomorph M (Euc n)} (he₁ : e₁ ∈ atlas (Euc n) M)
    (he₂ : e₂ ∈ atlas (Euc n) M) {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    (fun y => chartMetricMat g.toBilin e₁ y) =ᶠ[nhds (e₁ x)]
      pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm) := by
  have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
    e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target e₂.open_source
  have hmem : e₁ x ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
    ⟨e₁.map_source hx₁, by simp [e₁.left_inv hx₁, hx₂]⟩
  filter_upwards [hopen.mem_nhds hmem] with y ⟨hy₁, hy₂⟩
  have htr : ContDiffAt ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) y :=
    atlas_change_contDiffAt he₁ he₂ ⟨hy₁, hy₂⟩
  have heq_symm : e₁.symm =ᶠ[nhds y] e₂.symm ∘ (e₂ ∘ e₁.symm) :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨hy₁, hy₂⟩) fun z ⟨_, hz₂⟩ =>
      (e₂.left_inv hz₂).symm
  have hmf : ∀ i : Fin n, mfderiv (𝓡 n) (𝓡 n) e₁.symm y (EuclideanSpace.single i 1) =
      ∑ p, jacMat (e₂ ∘ e₁.symm) y p i •
        mfderiv (𝓡 n) (𝓡 n) e₂.symm (e₂ (e₁.symm y)) (EuclideanSpace.single p 1) := fun i => by
    have hmd_tr : MDifferentiableAt (𝓡 n) (𝓡 n) (e₂ ∘ e₁.symm) y :=
      (htr.differentiableAt (by simp)).mdifferentiableAt
    have h1 := Filter.EventuallyEq.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n) heq_symm
    rw [mfderiv_comp y (mdifferentiableAt_atlas_symm he₂ (e₂.map_source hy₂)) hmd_tr] at h1
    have h2 : mfderiv (𝓡 n) (𝓡 n) (e₂ ∘ e₁.symm) y = fderiv ℝ (e₂ ∘ e₁.symm) y :=
      (htr.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.mfderiv
    have h1i : mfderiv (𝓡 n) (𝓡 n) e₁.symm y (EuclideanSpace.single i 1) =
        mfderiv (𝓡 n) (𝓡 n) e₂.symm (e₂ (e₁.symm y))
          (mfderiv (𝓡 n) (𝓡 n) (e₂ ∘ e₁.symm) y (EuclideanSpace.single i 1)) :=
      congrArg (fun L => L (EuclideanSpace.single i 1)) h1
    rw [h2] at h1i
    have hf1 := fderiv_apply_eq_jacMat (htr.differentiableAt (by simp)) i
    exact (h1i.trans ((congrArg (mfderiv (𝓡 n) (𝓡 n) e₂.symm (e₂ (e₁.symm y))) hf1).trans
      (map_sum _ _ _))).trans (Finset.sum_congr rfl fun p _ => map_smul _ _ _)

  ext i j
  change g.toBilin (e₁.symm y) (mfderiv (𝓡 n) (𝓡 n) e₁.symm y (EuclideanSpace.single i 1))
      (mfderiv (𝓡 n) (𝓡 n) e₁.symm y (EuclideanSpace.single j 1)) =
    ((jacMat (e₂ ∘ e₁.symm) y).transpose * chartMetricMat g.toBilin e₂ (e₂ (e₁.symm y)) *
      jacMat (e₂ ∘ e₁.symm) y) i j
  have hly : e₂.symm (e₂ (e₁.symm y)) = e₁.symm y := e₂.left_inv hy₂
  let B := g.toBilin (e₁.symm y)
  have hL : B (mfderiv (𝓡 n) (𝓡 n) e₁.symm y (EuclideanSpace.single i 1))
      (mfderiv (𝓡 n) (𝓡 n) e₁.symm y (EuclideanSpace.single j 1)) =
      ∑ p, ∑ q, jacMat (e₂ ∘ e₁.symm) y p i * jacMat (e₂ ∘ e₁.symm) y q j *
        B (mfderiv (𝓡 n) (𝓡 n) e₂.symm (e₂ (e₁.symm y)) (EuclideanSpace.single p 1))
          (mfderiv (𝓡 n) (𝓡 n) e₂.symm (e₂ (e₁.symm y)) (EuclideanSpace.single q 1)) := by
    have hbil : ∀ (c d : Fin n → ℝ) (u : Fin n → Euc n),
        B (∑ p, c p • u p) (∑ q, d q • u q) = ∑ p, ∑ q, c p * d q * B (u p) (u q) :=
      fun c d u =>
        (DFunLike.congr_fun (map_sum B (fun p => c p • u p) Finset.univ) _).trans
          ((LinearMap.sum_apply Finset.univ (fun p => B (c p • u p)) _).trans
            (Finset.sum_congr rfl fun p _ =>
              (map_sum (B (c p • u p)) (fun q => d q • u q) Finset.univ).trans
                (Finset.sum_congr rfl fun q _ =>
                  ((B (c p • u p)).map_smul (d q) (u q)).trans
                    ((congrArg (d q * ·)
                        (DFunLike.congr_fun (B.map_smul (c p) (u p)) (u q))).trans
                      ((mul_left_comm (d q) (c p) (B (u p) (u q))).trans
                        (mul_assoc (c p) (d q) (B (u p) (u q))).symm)))))
    rw [hmf i, hmf j]
    exact hbil _ _ _
  have hR : ((jacMat (e₂ ∘ e₁.symm) y).transpose * chartMetricMat g.toBilin e₂ (e₂ (e₁.symm y)) *
      jacMat (e₂ ∘ e₁.symm) y) i j =
      ∑ p, ∑ q, jacMat (e₂ ∘ e₁.symm) y p i * jacMat (e₂ ∘ e₁.symm) y q j *
        B (mfderiv (𝓡 n) (𝓡 n) e₂.symm (e₂ (e₁.symm y)) (EuclideanSpace.single p 1))
          (mfderiv (𝓡 n) (𝓡 n) e₂.symm (e₂ (e₁.symm y)) (EuclideanSpace.single q 1)) := by
    have hent : ∀ p q, chartMetricMat g.toBilin e₂ (e₂ (e₁.symm y)) p q =
        B (mfderiv (𝓡 n) (𝓡 n) e₂.symm (e₂ (e₁.symm y)) (EuclideanSpace.single p 1))
          (mfderiv (𝓡 n) (𝓡 n) e₂.symm (e₂ (e₁.symm y)) (EuclideanSpace.single q 1)) :=
      fun p q => congrArg (fun x => g.toBilin x _ _) hly
    calc ((jacMat (e₂ ∘ e₁.symm) y).transpose * chartMetricMat g.toBilin e₂ (e₂ (e₁.symm y)) *
            jacMat (e₂ ∘ e₁.symm) y) i j
        = ∑ q, (∑ p, jacMat (e₂ ∘ e₁.symm) y p i *
            chartMetricMat g.toBilin e₂ (e₂ (e₁.symm y)) p q) *
            jacMat (e₂ ∘ e₁.symm) y q j := rfl
      _ = ∑ q, ∑ p, jacMat (e₂ ∘ e₁.symm) y p i *
            chartMetricMat g.toBilin e₂ (e₂ (e₁.symm y)) p q *
            jacMat (e₂ ∘ e₁.symm) y q j :=
          Finset.sum_congr rfl fun q _ => Finset.sum_mul _ _ _
      _ = ∑ p, ∑ q, jacMat (e₂ ∘ e₁.symm) y p i *
            chartMetricMat g.toBilin e₂ (e₂ (e₁.symm y)) p q *
            jacMat (e₂ ∘ e₁.symm) y q j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [hent p q]; ring
  exact hL.trans hR.symm

lemma ricNormSq_chart_eq {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (⊤ : ℕ∞) M] (g : RiemMetric n M)
    {e₁ e₂ : OpenPartialHomeomorph M (Euc n)} (he₁ : e₁ ∈ atlas (Euc n) M)
    (he₂ : e₂ ∈ atlas (Euc n) M) {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    ricNormSq (chartMetricMat g.toBilin e₁) (e₁ x) =
      ricNormSq (chartMetricMat g.toBilin e₂) (e₂ x) := by
  have hev := chartMetric_transition g he₁ he₂ hx₁ hx₂
  have hcongr : ricNormSq (chartMetricMat g.toBilin e₁) (e₁ x) =
      ricNormSq (pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm)) (e₁ x) := by
    have hG : ∀ k a b, (fun y => christoffel (chartMetricMat g.toBilin e₁) y k a b) =ᶠ[nhds (e₁ x)]
        fun y => christoffel (pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm)) y k a b :=
      fun k a b => hev.eventually_nhds.mono fun y hy => by
        have hp : ∀ r s, pDeriv (fun z => chartMetricMat g.toBilin e₁ z r s) y =
            pDeriv (fun z => pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm) z r s) y :=
          fun r s => funext fun q => pDeriv_congr (hy.mono fun z hz => congrFun (congrFun hz r) s) q
        have hy0 : chartMetricMat g.toBilin e₁ y =
            pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm) y := hy.self_of_nhds
        simp only [christoffel, hy0, hp]
    have hx0 : chartMetricMat g.toBilin e₁ (e₁ x) =
        pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm) (e₁ x) := hev.self_of_nhds
    have hGx : ∀ k a b, christoffel (chartMetricMat g.toBilin e₁) (e₁ x) k a b =
        christoffel (pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm)) (e₁ x) k a b :=
      fun k a b => (hG k a b).self_of_nhds
    have hdG : ∀ k a b q, pDeriv (fun y => christoffel (chartMetricMat g.toBilin e₁) y k a b) (e₁ x) q =
        pDeriv (fun y => christoffel (pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm)) y k a b) (e₁ x) q :=
      fun k a b q => pDeriv_congr (hG k a b) q
    have hr13 : ∀ i j l m, riemann13 (chartMetricMat g.toBilin e₁) (e₁ x) i j l m =
        riemann13 (pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm)) (e₁ x) i j l m :=
      fun i j l m => by simp only [riemann13, hdG, hGx]
    simp only [ricNormSq, ricciCoord, hx0, hr13]
  have hopen1 : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
    e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target e₂.open_source
  have hmem1 : e₁ x ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
    ⟨e₁.map_source hx₁, by simp [e₁.left_inv hx₁, hx₂]⟩
  have htr : ContDiffAt ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) (e₁ x) :=
    atlas_change_contDiffAt he₁ he₂ hmem1
  have hJd : (jacMat (e₂ ∘ e₁.symm) (e₁ x)).det ≠ 0 := by
    have hpd := (chartMetric_posDef g he₁ (e₁.map_source hx₁)).det_pos
    have hx0 : chartMetricMat g.toBilin e₁ (e₁ x) =
        pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm) (e₁ x) := hev.self_of_nhds
    rw [hx0, pullMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hpd
    intro h0; rw [h0, zero_mul, zero_mul] at hpd; exact lt_irrefl 0 hpd
  have hpt : (e₂ ∘ e₁.symm) (e₁ x) = e₂ x := by simp [e₁.left_inv hx₁]
  have hg2 : ∀ᶠ y in nhds ((e₂ ∘ e₁.symm) (e₁ x)),
      (chartMetricMat g.toBilin e₂ y).IsSymm ∧ (chartMetricMat g.toBilin e₂ y).det ≠ 0 ∧
        ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => chartMetricMat g.toBilin e₂ v i j) y := by
    rw [hpt]
    filter_upwards [e₂.open_target.mem_nhds (e₂.map_source hx₂)] with y hy
    have hp := chartMetric_posDef g he₂ hy
    exact ⟨hp.isHermitian, ne_of_gt hp.det_pos, fun i j =>
      (g.smooth_chart e₂ he₂ i j y hy).contDiffAt (e₂.open_target.mem_nhds hy)⟩
  rw [hcongr, ricNormSq_pull hg2 htr hJd, hpt]

lemma rmNormSq_pull {n : ℕ} {gm : Euc n → Matrix (Fin n) (Fin n) ℝ} {Φ : Euc n → Euc n}
    {z : Euc n} (hg : ∀ᶠ y in nhds (Φ z), (gm y).IsSymm ∧ (gm y).det ≠ 0 ∧
      ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => gm v i j) y)
    (hΦ : ContDiffAt ℝ (⊤ : ℕ∞) Φ z) (hJd : (jacMat Φ z).det ≠ 0) :
    rmNormSq (pullMetric gm Φ) z = rmNormSq gm (Φ z) := by
  let J := jacMat Φ z; let G := gm (Φ z)
  obtain ⟨_, hgd0, _⟩ := hg.self_of_nhds
  have huJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hJd
  have hcont : ∀ p p' : Fin n,
      ∑ a, ∑ a', (pullMetric gm Φ z)⁻¹ a a' * J p a * J p' a' = G⁻¹ p p' := fun p p' => by
    have hm : J * (pullMetric gm Φ z)⁻¹ * J.transpose = G⁻¹ := by
      rw [pullMetric_inv hgd0 hJd]
      calc J * (J⁻¹ * G⁻¹ * J⁻¹.transpose) * J.transpose
          = (J * J⁻¹) * G⁻¹ * (J * J⁻¹).transpose := by
            simp only [Matrix.mul_assoc, Matrix.transpose_mul]
        _ = G⁻¹ := by rw [Matrix.mul_nonsing_inv _ huJ, Matrix.one_mul, Matrix.transpose_one,
            Matrix.mul_one]
    rw [← congrFun (congrFun hm p) p']
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
  let R4 := riemann04 gm (Φ z)
  have hstep : ∀ (T : Fin n → Fin n → ℝ),
      ∑ a, ∑ a', (pullMetric gm Φ z)⁻¹ a a' * (∑ p, J p a * ∑ p', J p' a' * T p p') =
        ∑ p, ∑ p', G⁻¹ p p' * T p p' := fun T => by
    trans ∑ p, ∑ p', (∑ a, ∑ a', (pullMetric gm Φ z)⁻¹ a a' * J p a * J p' a') * T p p'
    · simp only [Finset.mul_sum, Finset.sum_mul]
      let e4 : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n × Fin n) :=
        { toFun := fun ⟨a, a', p, p'⟩ => (p, p', a, a')
          invFun := fun ⟨p, p', a, a'⟩ => (a, a', p, p')
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      simp only [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e4 _ _ fun ⟨_, _, _, _⟩ => by dsimp [e4]; ring
    · simp only [hcont]
  let _ := hstep
  let I4 := Fin n × Fin n × Fin n × Fin n
  let P := (pullMetric gm Φ z)⁻¹
  let A4 : I4 → I4 → ℝ := fun u v =>
    P u.1 v.1 * P u.2.1 v.2.1 * P u.2.2.1 v.2.2.1 * P u.2.2.2 v.2.2.2
  let J4 : I4 → I4 → ℝ := fun p u =>
    J p.1 u.1 * J p.2.1 u.2.1 * J p.2.2.1 u.2.2.1 * J p.2.2.2 u.2.2.2
  let R4v : I4 → ℝ := fun p => R4 p.1 p.2.1 p.2.2.1 p.2.2.2
  have hrp : ∀ u : I4, riemann04 (pullMetric gm Φ) z u.1 u.2.1 u.2.2.1 u.2.2.2 =
      ∑ p : I4, J4 p u * R4v p := fun u => by
    rw [riemann04_pull hg hΦ hJd]
    simp only [I4, Fintype.sum_prod_type, J4, R4v, J, R4]
  have h2 : ∀ {α β : Type} [Fintype α] [Fintype β] (g1 : α → α → ℝ) (g2 : β → β → ℝ),
      (∑ x : α × β, ∑ y : α × β, g1 x.1 y.1 * g2 x.2 y.2) =
      (∑ a : α, ∑ b : α, g1 a b) * (∑ c : β, ∑ d : β, g2 c d) := by
    intro α β _ _ g1 g2
    trans ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β, g1 a a' * g2 b b'
    · simp only [Fintype.sum_prod_type]
    · have hsc : ∀ a : α, (∑ b : β, ∑ a' : α, ∑ b' : β, g1 a a' * g2 b b') =
          ∑ a' : α, ∑ b : β, ∑ b' : β, g1 a a' * g2 b b' := fun _ => Finset.sum_comm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsc a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a' _ => by
        simp only [Finset.mul_sum]
  have hcont4 : ∀ p p' : I4, ∑ u : I4, ∑ v : I4, A4 u v * J4 p u * J4 p' v =
      G⁻¹ p.1 p'.1 * G⁻¹ p.2.1 p'.2.1 * G⁻¹ p.2.2.1 p'.2.2.1 * G⁻¹ p.2.2.2 p'.2.2.2 :=
    fun p p' => by
      let f1 : Fin n → Fin n → ℝ := fun a b => P a b * J p.1 a * J p'.1 b
      let f2 : Fin n → Fin n → ℝ := fun a b => P a b * J p.2.1 a * J p'.2.1 b
      let f3 : Fin n → Fin n → ℝ := fun a b => P a b * J p.2.2.1 a * J p'.2.2.1 b
      let f4 : Fin n → Fin n → ℝ := fun a b => P a b * J p.2.2.2 a * J p'.2.2.2 b
      let g34 : Fin n × Fin n → Fin n × Fin n → ℝ := fun x y => f3 x.1 y.1 * f4 x.2 y.2
      let g234 : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n → ℝ :=
        fun x y => f2 x.1 y.1 * g34 x.2 y.2
      calc ∑ u : I4, ∑ v : I4, A4 u v * J4 p u * J4 p' v
          = ∑ u : I4, ∑ v : I4, f1 u.1 v.1 * g234 u.2 v.2 :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
              dsimp [A4, J4, f1, f2, f3, f4, g34, g234]; ring
        _ = (∑ a, ∑ b, f1 a b) * ((∑ a, ∑ b, f2 a b) *
              ((∑ a, ∑ b, f3 a b) * (∑ a, ∑ b, f4 a b))) := by
            rw [h2 f1 g234, h2 f2 g34, h2 f3 f4]
        _ = _ := by
            dsimp only [f1, f2, f3, f4, P]
            rw [hcont p.1 p'.1, hcont p.2.1 p'.2.1, hcont p.2.2.1 p'.2.2.1,
              hcont p.2.2.2 p'.2.2.2]; ring
  have hrm : ∀ (gm' : Euc n → Matrix (Fin n) (Fin n) ℝ) (w : Euc n),
      rmNormSq gm' w = ∑ u : I4, ∑ v : I4,
        (gm' w)⁻¹ u.1 v.1 * (gm' w)⁻¹ u.2.1 v.2.1 * (gm' w)⁻¹ u.2.2.1 v.2.2.1 *
          (gm' w)⁻¹ u.2.2.2 v.2.2.2 *
          riemann04 gm' w u.1 u.2.1 u.2.2.1 u.2.2.2 *
          riemann04 gm' w v.1 v.2.1 v.2.2.1 v.2.2.2 := fun gm' w => by
    simp only [rmNormSq, I4, Fintype.sum_prod_type]
  rw [hrm (pullMetric gm Φ) z, hrm gm (Φ z)]
  trans ∑ p : I4, ∑ p' : I4, (∑ u : I4, ∑ v : I4, A4 u v * J4 p u * J4 p' v) * R4v p * R4v p'
  · simp only [hrp]
    trans ∑ u : I4, ∑ v : I4, ∑ p : I4, ∑ p' : I4, A4 u v * J4 p u * J4 p' v * R4v p * R4v p'
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hA : (pullMetric gm Φ z)⁻¹ u.1 v.1 * (pullMetric gm Φ z)⁻¹ u.2.1 v.2.1 *
          (pullMetric gm Φ z)⁻¹ u.2.2.1 v.2.2.1 * (pullMetric gm Φ z)⁻¹ u.2.2.2 v.2.2.2 =
          A4 u v := rfl
      rw [hA]; simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => by ring
    · let e4 : (I4 × I4 × I4 × I4) ≃ (I4 × I4 × I4 × I4) :=
        { toFun := fun ⟨u, v, p, p'⟩ => (p, p', u, v)
          invFun := fun ⟨p, p', u, v⟩ => (u, v, p, p')
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      calc ∑ u : I4, ∑ v : I4, ∑ p : I4, ∑ p' : I4,
              A4 u v * J4 p u * J4 p' v * R4v p * R4v p'
          = ∑ w : I4 × I4 × I4 × I4,
              A4 w.1 w.2.1 * J4 w.2.2.1 w.1 * J4 w.2.2.2 w.2.1 * R4v w.2.2.1 * R4v w.2.2.2 := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ w : I4 × I4 × I4 × I4,
              A4 w.2.2.1 w.2.2.2 * J4 w.1 w.2.2.1 * J4 w.2.1 w.2.2.2 * R4v w.1 * R4v w.2.1 :=
            Fintype.sum_equiv e4 _ _ fun _ => rfl
        _ = _ := by simp only [Fintype.sum_prod_type, Finset.sum_mul]
  · simp only [hcont4, G, R4v, R4]

/-- Global scalar functions $|\operatorname{Ric}_{g(t)}|^2(x)$ and $|R_{g(t)}|^2(x)$ on $M$. -/
noncomputable def globalRicNormSq {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (g : ℝ → RiemMetric n M) (t : ℝ) (x : M) : ℝ :=
  ricNormSq (chartMetricMat (g t).toBilin (chartAt (Euc n) x)) (chartAt (Euc n) x x)

noncomputable def globalRmNormSq {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (g : ℝ → RiemMetric n M) (t : ℝ) (x : M) : ℝ :=
  rmNormSq (chartMetricMat (g t).toBilin (chartAt (Euc n) x)) (chartAt (Euc n) x x)

lemma rmNormSq_chart_eq {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (⊤ : ℕ∞) M] (g : RiemMetric n M)
    {e₁ e₂ : OpenPartialHomeomorph M (Euc n)} (he₁ : e₁ ∈ atlas (Euc n) M)
    (he₂ : e₂ ∈ atlas (Euc n) M) {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    rmNormSq (chartMetricMat g.toBilin e₁) (e₁ x) =
      rmNormSq (chartMetricMat g.toBilin e₂) (e₂ x) := by
  have hev := chartMetric_transition g he₁ he₂ hx₁ hx₂
  have hcongr : rmNormSq (chartMetricMat g.toBilin e₁) (e₁ x) =
      rmNormSq (pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm)) (e₁ x) := by
    have hG : ∀ k a b, (fun y => christoffel (chartMetricMat g.toBilin e₁) y k a b) =ᶠ[nhds (e₁ x)]
        fun y => christoffel (pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm)) y k a b :=
      fun k a b => hev.eventually_nhds.mono fun y hy => by
        have hp : ∀ r s, pDeriv (fun z => chartMetricMat g.toBilin e₁ z r s) y =
            pDeriv (fun z => pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm) z r s) y :=
          fun r s => funext fun q => pDeriv_congr (hy.mono fun z hz => congrFun (congrFun hz r) s) q
        have hy0 : chartMetricMat g.toBilin e₁ y =
            pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm) y := hy.self_of_nhds
        simp only [christoffel, hy0, hp]
    have hx0 : chartMetricMat g.toBilin e₁ (e₁ x) =
        pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm) (e₁ x) := hev.self_of_nhds
    have hGx : ∀ k a b, christoffel (chartMetricMat g.toBilin e₁) (e₁ x) k a b =
        christoffel (pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm)) (e₁ x) k a b :=
      fun k a b => (hG k a b).self_of_nhds
    have hdG : ∀ k a b q, pDeriv (fun y => christoffel (chartMetricMat g.toBilin e₁) y k a b) (e₁ x) q =
        pDeriv (fun y => christoffel (pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm)) y k a b) (e₁ x) q :=
      fun k a b q => pDeriv_congr (hG k a b) q
    have hr04 : ∀ i j k l, riemann04 (chartMetricMat g.toBilin e₁) (e₁ x) i j k l =
        riemann04 (pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm)) (e₁ x) i j k l :=
      fun i j k l => by simp only [riemann04, riemann13, hx0, hdG, hGx]
    simp only [rmNormSq, hx0, hr04]
  have hopen1 : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
    e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target e₂.open_source
  have hmem1 : e₁ x ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
    ⟨e₁.map_source hx₁, by simp [e₁.left_inv hx₁, hx₂]⟩
  have htr : ContDiffAt ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) (e₁ x) :=
    atlas_change_contDiffAt he₁ he₂ hmem1
  have hJd : (jacMat (e₂ ∘ e₁.symm) (e₁ x)).det ≠ 0 := by
    have hpd := (chartMetric_posDef g he₁ (e₁.map_source hx₁)).det_pos
    have hx0 : chartMetricMat g.toBilin e₁ (e₁ x) =
        pullMetric (chartMetricMat g.toBilin e₂) (e₂ ∘ e₁.symm) (e₁ x) := hev.self_of_nhds
    rw [hx0, pullMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hpd
    intro h0; rw [h0, zero_mul, zero_mul] at hpd; exact lt_irrefl 0 hpd
  have hpt : (e₂ ∘ e₁.symm) (e₁ x) = e₂ x := by simp [e₁.left_inv hx₁]
  have hg2 : ∀ᶠ y in nhds ((e₂ ∘ e₁.symm) (e₁ x)),
      (chartMetricMat g.toBilin e₂ y).IsSymm ∧ (chartMetricMat g.toBilin e₂ y).det ≠ 0 ∧
        ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => chartMetricMat g.toBilin e₂ v i j) y := by
    rw [hpt]
    filter_upwards [e₂.open_target.mem_nhds (e₂.map_source hx₂)] with y hy
    have hp := chartMetric_posDef g he₂ hy
    exact ⟨hp.isHermitian, ne_of_gt hp.det_pos, fun i j =>
      (g.smooth_chart e₂ he₂ i j y hy).contDiffAt (e₂.open_target.mem_nhds hy)⟩
  rw [hcongr, rmNormSq_pull hg2 htr hJd, hpt]

lemma continuousOn_chartNorms {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (⊤ : ℕ∞) M] {g : ℝ → RiemMetric n M} {T : ℝ} (hflow : IsRicciFlow g T)
    (e : OpenPartialHomeomorph M (Euc n)) (he : e ∈ atlas (Euc n) M) :
    ContinuousOn (fun q : ℝ × Euc n => ricNormSq (chartMetricMat (g q.1).toBilin e) q.2)
      (Set.Ico 0 T ×ˢ e.target) ∧
    ContinuousOn (fun q : ℝ × Euc n => rmNormSq (chartMetricMat (g q.1).toBilin e) q.2)
      (Set.Ico 0 T ×ˢ e.target) := by
    let S := Set.Ico 0 T ×ˢ e.target
    have huniq : UniqueDiffOn ℝ S :=
      (uniqueDiffOn_Ico 0 T).prod e.open_target.uniqueDiffOn
    have hpD_on : ∀ {F : ℝ × Euc n → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F S → ∀ k : Fin n,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Euc n => pDeriv (fun y => F (q.1, y)) q.2 k) S := by
      intro F hF k
      let ev : (ℝ × Euc n →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single k 1)
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ev (fderivWithin ℝ F S q)) S :=
        ev.contDiff.comp_contDiffOn (hF.fderivWithin huniq (m := (⊤ : ℕ∞)) (by simp))
      refine hcd.congr fun ⟨t, y⟩ hty => ?_
      have hi : HasFDerivAt (fun z : Euc n => (t, z)) (ContinuousLinearMap.inr ℝ ℝ (Euc n)) y :=
        (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
      have hsub : Set.MapsTo (fun z : Euc n => (t, z)) e.target S := fun z hz => ⟨hty.1, hz⟩
      have hdF : HasFDerivWithinAt F (fderivWithin ℝ F S (t, y)) S (t, y) :=
        (hF.differentiableOn (by simp) (t, y) hty).hasFDerivWithinAt
      have hcomp : HasFDerivWithinAt (fun z => F (t, z))
          ((fderivWithin ℝ F S (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc n))) e.target y :=
        hdF.comp y hi.hasFDerivWithinAt hsub
      have hda : HasFDerivAt (fun z => F (t, z)) _ y :=
        hcomp.hasFDerivAt (e.open_target.mem_nhds hty.2)
      change fderiv ℝ (fun z => F (t, z)) y (EuclideanSpace.single k 1) = _
      rw [hda.fderiv]; rfl
    have hsm : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Euc n => chartMetricMat (g q.1).toBilin e q.2 i j) S := hflow.1 e he
    have hprod_on : ∀ (f : Fin n → (ℝ × Euc n) → ℝ),
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f i) S) →
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ∏ i : Fin n, f i q) S := fun f hf => by
      have hs : ∀ (u : Finset (Fin n)), ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ∏ i ∈ u, f i q) S := by
        intro u; induction u using Finset.induction_on with
        | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
        | insert a u hau ih => simp only [Finset.prod_insert hau]; exact (hf a).mul ih
      exact hs Finset.univ
    have hdet : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Euc n => (chartMetricMat (g q.1).toBilin e q.2).det) S := by
      simp only [Matrix.det_apply']
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (hprod_on (fun i q => chartMetricMat (g q.1).toBilin e q.2 (σ i) i) fun i => hsm (σ i) i)
    have hinv : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Euc n => (chartMetricMat (g q.1).toBilin e q.2)⁻¹ i j) S := fun i j => by
      have hf : (fun q : ℝ × Euc n => (chartMetricMat (g q.1).toBilin e q.2)⁻¹ i j) =
          fun q => ((chartMetricMat (g q.1).toBilin e q.2).det)⁻¹ *
            (chartMetricMat (g q.1).toBilin e q.2).adjugate i j :=
        funext fun _ => by simp [Matrix.inv_def]
      rw [hf]
      refine (hdet.inv fun q hq => ne_of_gt (chartMetric_posDef (g q.1) he hq.2).det_pos).mul ?_
      simp only [Matrix.adjugate_apply, Matrix.det_apply']
      refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (hprod_on _ fun r => ?_)
      simp only [Matrix.updateRow_apply]
      by_cases hr : σ r = j
      · simp [hr]; exact contDiffOn_const
      · simp [hr]; exact hsm (σ r) r
    have hΓ : ∀ k a b, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Euc n => christoffel (chartMetricMat (g q.1).toBilin e) q.2 k a b) S :=
      fun k a b => contDiffOn_const.mul <| ContDiffOn.sum fun m _ =>
        (hinv k m).mul <|
          ((hpD_on (hsm b m) a).add (hpD_on (hsm a m) b)).sub (hpD_on (hsm a b) m)
    have hr13 : ∀ i j l m, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Euc n => riemann13 (chartMetricMat (g q.1).toBilin e) q.2 i j l m) S :=
      fun i j l m => ((hpD_on (hΓ m j l) i).sub (hpD_on (hΓ m i l) j)).add <|
        ContDiffOn.sum fun r _ =>
          ((hΓ m i r).mul (hΓ r j l)).sub ((hΓ m j r).mul (hΓ r i l))
    have hr04 : ∀ i j k l, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Euc n => riemann04 (chartMetricMat (g q.1).toBilin e) q.2 i j k l) S :=
      fun i j k l => ContDiffOn.sum fun m _ => (hsm k m).mul (hr13 i j l m)
    have hrc : ∀ j l, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Euc n => ricciCoord (chartMetricMat (g q.1).toBilin e) q.2 j l) S :=
      fun j l => ContDiffOn.sum fun i _ => hr13 i j l i
    refine ⟨(ContDiffOn.sum fun j _ => ContDiffOn.sum fun a _ =>
        ContDiffOn.sum fun l _ => ContDiffOn.sum fun b _ =>
          (((hinv j a).mul (hinv l b)).mul (hrc j l)).mul (hrc a b)).continuousOn,
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
        ContDiffOn.sum fun i' _ => ContDiffOn.sum fun j' _ =>
        ContDiffOn.sum fun k' _ => ContDiffOn.sum fun l' _ =>
          ((((((hinv i i').mul (hinv j j')).mul (hinv k k')).mul (hinv l l')).mul
            (hr04 i j k l)).mul (hr04 i' j' k' l'))).continuousOn⟩

lemma continuousOn_globalNorms {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (⊤ : ℕ∞) M] {g : ℝ → RiemMetric n M} {T : ℝ} (hflow : IsRicciFlow g T) :
    ContinuousOn (fun p : ℝ × M => globalRicNormSq g p.1 p.2) (Set.Ico 0 T ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × M => globalRmNormSq g p.1 p.2) (Set.Ico 0 T ×ˢ Set.univ) := by
  have glue : ∀ (F : ℝ × M → ℝ) (Fc : OpenPartialHomeomorph M (Euc n) → ℝ × Euc n → ℝ),
      (∀ e ∈ atlas (Euc n) M, ContinuousOn (Fc e) (Set.Ico 0 T ×ˢ e.target)) →
      (∀ (e : OpenPartialHomeomorph M (Euc n)), e ∈ atlas (Euc n) M →
        ∀ (p : ℝ × M), p.2 ∈ e.source → F p = Fc e (p.1, e p.2)) →
      ContinuousOn F (Set.Ico 0 T ×ˢ Set.univ) := by
    intro F Fc hFc hFeq ⟨t₀, x₀⟩ h₀
    let e := chartAt (Euc n) x₀
    have he : e ∈ atlas (Euc n) M := chart_mem_atlas (Euc n) x₀
    have hx₀ : x₀ ∈ e.source := mem_chart_source (Euc n) x₀
    have hmap : ContinuousWithinAt (fun p : ℝ × M => (p.1, e p.2))
        (Set.Ico 0 T ×ˢ e.source) (t₀, x₀) :=
      continuousWithinAt_fst.prodMk
        ((e.continuousOn x₀ hx₀).comp continuousWithinAt_snd (fun p hp => hp.2))
    have h1a : ContinuousWithinAt (Fc e) (Set.Ico 0 T ×ˢ e.target) (t₀, e x₀) :=
      hFc e he (t₀, e x₀) ⟨h₀.1, e.map_source hx₀⟩
    have hc : ContinuousWithinAt (fun p : ℝ × M => Fc e (p.1, e p.2))
        (Set.Ico 0 T ×ˢ e.source) (t₀, x₀) :=
      ContinuousWithinAt.comp (g := Fc e) (f := fun p : ℝ × M => (p.1, e p.2))
        h1a hmap (fun p hp => ⟨hp.1, e.map_source hp.2⟩)
    have hc' : ContinuousWithinAt F (Set.Ico 0 T ×ˢ e.source) (t₀, x₀) :=
      hc.congr (fun p hp => hFeq e he p hp.2) (hFeq e he (t₀, x₀) hx₀)
    have hnh : Set.Ico 0 T ×ˢ e.source ∈ nhdsWithin (t₀, x₀) (Set.Ico 0 T ×ˢ Set.univ) :=
      Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds ((isOpen_univ.prod e.open_source).mem_nhds ⟨trivial, hx₀⟩)))
        (fun p ⟨hp1, hp2⟩ => ⟨hp1.1, hp2.2⟩)
    exact hc'.mono_of_mem_nhdsWithin hnh
  exact ⟨glue _ (fun e q => ricNormSq (chartMetricMat (g q.1).toBilin e) q.2)
      (fun e he => (continuousOn_chartNorms hflow e he).1)
      (fun e he p hp => ricNormSq_chart_eq (g p.1) (chart_mem_atlas _ p.2) he
        (mem_chart_source _ p.2) hp),
    glue _ (fun e q => rmNormSq (chartMetricMat (g q.1).toBilin e) q.2)
      (fun e he => (continuousOn_chartNorms hflow e he).2)
      (fun e he p hp => rmNormSq_chart_eq (g p.1) (chart_mem_atlas _ p.2) he
        (mem_chart_source _ p.2) hp)⟩

lemma second_deriv_nonpos_of_localMax {n : ℕ} {f : Euc n → ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f 0) (hmax : ∀ᶠ z in nhds (0 : Euc n), f z ≤ f 0) (i : Fin n) :
    pDeriv (fun y => pDeriv f y i) 0 i ≤ 0 := by
  let γ : ℝ → Euc n := fun s => s • EuclideanSpace.single i (1 : ℝ)
  have hγ : ContDiff ℝ (⊤ : ℕ∞) γ := contDiff_id.smul contDiff_const
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγd : ∀ s, HasDerivAt γ (EuclideanSpace.single i 1) s := fun s => by
    have h := (hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))
    rw [one_smul] at h; exact h
  let φ : ℝ → ℝ := fun s => f (γ s)
  have hfd_ev : ∀ᶠ s in nhds (0 : ℝ), DifferentiableAt ℝ f (γ s) :=
    (hγ.continuous.continuousAt (x := 0)).eventually (by rw [hγ0]; exact ev_diff hf)
  have hφ_ev : deriv φ =ᶠ[nhds 0] fun s => pDeriv f (γ s) i :=
    hfd_ev.mono fun s hs => (HasFDerivAt.comp_hasDerivAt s hs.hasFDerivAt (hγd s)).deriv
  have hφ2 : deriv (deriv φ) 0 = pDeriv (fun y => pDeriv f y i) 0 i := by
    rw [Filter.EventuallyEq.deriv_eq hφ_ev]
    have hd : DifferentiableAt ℝ (fun y => pDeriv f y i) (γ 0) := by
      rw [hγ0]; exact (contDiffAt_pDeriv hf i).differentiableAt (by simp)
    have h1 : HasDerivAt (fun s => pDeriv f (γ s) i)
        (fderiv ℝ (fun y => pDeriv f y i) (γ 0) (EuclideanSpace.single i 1)) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt 0 (hγd 0)
    rw [hγ0] at h1; exact h1.deriv
  rw [← hφ2]
  have hloc : IsLocalMax φ 0 := by
    have h1 : ∀ᶠ z in nhds (γ 0), f z ≤ f (γ 0) := by rw [hγ0]; exact hmax
    exact (hγ.continuous.continuousAt (x := 0)).eventually h1
  have hφ1 : deriv φ 0 = 0 := hloc.deriv_eq_zero
  have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => pDeriv f y i) (γ 0) := by
      rw [hγ0]; exact contDiffAt_pDeriv hf i
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => pDeriv f (γ s) i) 0 :=
      h1.comp 0 hγ.contDiffAt
    have hda : DifferentiableAt ℝ (deriv φ) 0 :=
      (hcd.differentiableAt (by simp)).congr_of_eventuallyEq hφ_ev
    exact hda.hasDerivAt
  by_contra hpos; push Not at hpos
  obtain ⟨δ, hδ, hmaxδ⟩ := Metric.eventually_nhds_iff.mp hloc
  have hpos_d : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < deriv φ s := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left
      (nhdsWithin_mono (0 : ℝ) fun x (hx : 0 < x) => ne_of_gt hx)
    refine ((hslope.eventually (Ioi_mem_nhds hpos)).and self_mem_nhdsWithin).mono
      fun s ⟨hs, (hs0 : 0 < s)⟩ => ?_
    simp only [slope_def_field, hφ1, sub_zero] at hs
    exact (div_pos_iff_of_pos_right hs0).mp hs
  have hdiff_ev : ∀ᶠ s in nhds (0 : ℝ), DifferentiableAt ℝ φ s :=
    hfd_ev.mono fun s hs =>
      (HasFDerivAt.comp_hasDerivAt s hs.hasFDerivAt (hγd s)).differentiableAt
  obtain ⟨δ₁, hδ₁, hd1⟩ := Metric.eventually_nhds_iff.mp hdiff_ev
  obtain ⟨u, huo, h0u, hus⟩ := mem_nhdsWithin.mp hpos_d
  obtain ⟨δ₂, hδ₂, hd2'⟩ := Metric.eventually_nhds_iff.mp
    (Filter.mem_of_superset (huo.mem_nhds h0u) fun y hy (hy0 : 0 < y) => hus ⟨hy, hy0⟩)
  let r := min δ (min δ₁ δ₂) / 2
  have hr : 0 < r := half_pos (lt_min hδ (lt_min hδ₁ hδ₂))
  have hm0 : 0 < min δ (min δ₁ δ₂) := lt_min hδ (lt_min hδ₁ hδ₂)
  have hrh : r < min δ (min δ₁ δ₂) := half_lt_self hm0
  have hr_lt : r < δ ∧ r < δ₁ ∧ r < δ₂ :=
    ⟨lt_of_lt_of_le hrh (min_le_left _ _),
     lt_of_lt_of_le hrh (le_trans (min_le_right _ _) (min_le_left _ _)),
     lt_of_lt_of_le hrh (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  have hcd_on : ContinuousOn φ (Set.Icc 0 r) := fun s hs =>
    (hd1 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2, hr_lt.2.1])).continuousAt.continuousWithinAt
  have hdf_on : DifferentiableOn ℝ φ (Set.Ioo 0 r) := fun s hs =>
    (hd1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2, hr_lt.2.1])).differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope φ hr hcd_on hdf_on
  have hc_pos : 0 < deriv φ c :=
    hd2' (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2, hr_lt.2.2]) hc.1
  have hle : φ r ≤ φ 0 := hmaxδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hr_lt.1)
  rw [hmv, div_pos_iff_of_pos_right (by linarith : 0 < r - 0)] at hc_pos
  linarith

lemma curvInSet_imp_ricci_zero {M : Type} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    [IsManifold (𝓡 4) (⊤ : ℕ∞) M] {g : RiemMetric 4 M} (hC : CurvInSet g counterSet)
    {e : OpenPartialHomeomorph M (Euc 4)} (he : e ∈ atlas (Euc 4) M)
    {y : Euc 4} (hy : y ∈ e.target) (j l : Fin 4) :
    ricciCoord (chartMetricMat g.toBilin e) y j l = 0 := by
  let G := chartMetricMat g.toBilin e y
  have hpos := chartMetric_posDef g he hy
  obtain ⟨V, hV, hVd⟩ := exists_orthFrame hpos
  obtain ⟨R, ⟨hricR, _⟩, hR⟩ := hC e he y hy V hV
  have huV : IsUnit V.det := isUnit_iff_ne_zero.mpr hVd
  have huVt : IsUnit V.transpose.det := by rw [Matrix.det_transpose]; exact huV
  have hVtV : V.transpose * V = G⁻¹ := by
    have h1 : G * (V.transpose * V) = 1 := calc
      G * (V.transpose * V) = (V⁻¹ * V) * G * (V.transpose * V) := by
        rw [Matrix.nonsing_inv_mul _ huV, Matrix.one_mul]
      _ = V⁻¹ * (V * G * V.transpose) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, Matrix.nonsing_inv_mul _ huV]
    exact (Matrix.inv_eq_right_inv h1).symm
  have hVtV_e : ∀ i k, ∑ a, V a i * V a k = G⁻¹ i k := fun i k => by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hVtV i) k
  have hrc : ∀ j' l', ∑ i, ∑ k, G⁻¹ i k * riemann04 (chartMetricMat g.toBilin e) y i j' k l' =
      ricciCoord (chartMetricMat g.toBilin e) y j' l' := fun j' l' => by
    have hGiG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ne_of_gt hpos.det_pos))
    have hd : ∀ i m, ∑ k, G⁻¹ i k * G k m = if i = m then 1 else 0 := fun i m => by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hGiG i) m
    simp only [riemann04, ricciCoord]; refine Finset.sum_congr rfl fun i _ => ?_
    trans ∑ m, (∑ k, G⁻¹ i k * G k m) * riemann13 (chartMetricMat g.toBilin e) y i j' l' m
    · simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
    · simp [hd]
  let Rc := Matrix.of (ricciCoord (chartMetricMat g.toBilin e) y)
  have hVRVt : V * Rc * V.transpose = 0 := Matrix.ext fun b d => by
    have h0 := hricR b d
    simp only [algRic, hR] at h0
    have hsimp : (∑ a, ∑ i, ∑ j', ∑ k, ∑ l', V a i * V b j' * V a k * V d l' *
          riemann04 (chartMetricMat g.toBilin e) y i j' k l') =
        (V * Rc * V.transpose) b d := by
      trans ∑ j', ∑ l', V b j' * V d l' *
          ∑ i, ∑ k, (∑ a, V a i * V a k) * riemann04 (chartMetricMat g.toBilin e) y i j' k l'
      · simp only [Finset.mul_sum, Finset.sum_mul]
        let e5 : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
            (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
          { toFun := fun ⟨a, i, j', k, l'⟩ => (j', l', i, k, a)
            invFun := fun ⟨j', l', i, k, a⟩ => (a, i, j', k, l')
            left_inv := fun ⟨_, _, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv e5 _ _ fun _ => by dsimp [e5]; ring
      · simp only [hVtV_e, hrc, Rc, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun j' _ => by ring
    exact hsimp.symm.trans h0
  have hRc0 : Rc = 0 := calc
    Rc = (V⁻¹ * V) * Rc * (V.transpose * V.transpose⁻¹) := by
      rw [Matrix.nonsing_inv_mul _ huV, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ huVt, Matrix.mul_one]
    _ = V⁻¹ * (V * Rc * V.transpose) * V.transpose⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hVRVt, Matrix.mul_zero, Matrix.zero_mul]
  exact congrFun (congrFun hRc0 j) l

lemma cubic_curv_bound {n : ℕ} (R4 : Fin n → Fin n → Fin n → Fin n → ℝ)
    (S : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ m, ∑ l, R4 i j m l * S i m * S j l) ≤
      Real.sqrt ((∑ i, ∑ j, ∑ m, ∑ l, R4 i j m l ^ 2) + 1) * (∑ j, ∑ l, S j l ^ 2) := by
  let I4 := Fin n × Fin n × Fin n × Fin n
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset I4)
    (fun q => R4 q.1 q.2.1 q.2.2.1 q.2.2.2) (fun q => S q.1 q.2.2.1 * S q.2.1 q.2.2.2)
  have hS4 : ∑ q : I4, (S q.1 q.2.2.1 * S q.2.1 q.2.2.2) ^ 2 = (∑ j, ∑ l, S j l ^ 2) ^ 2 := by
    simp only [I4, Fintype.sum_prod_type, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have hnn : 0 ≤ ∑ j, ∑ l, S j l ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hR_eq : ∑ q : I4, R4 q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2 =
      ∑ i, ∑ j, ∑ m, ∑ l, R4 i j m l ^ 2 := by simp only [I4, Fintype.sum_prod_type]
  have hR_le : Real.sqrt (∑ q : I4, R4 q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2) ≤
      Real.sqrt ((∑ i, ∑ j, ∑ m, ∑ l, R4 i j m l ^ 2) + 1) :=
    Real.sqrt_le_sqrt (by rw [hR_eq]; linarith)
  calc ∑ i, ∑ j, ∑ m, ∑ l, R4 i j m l * S i m * S j l
      = ∑ q : I4, R4 q.1 q.2.1 q.2.2.1 q.2.2.2 * (S q.1 q.2.2.1 * S q.2.1 q.2.2.2) := by
        simp only [I4, Fintype.sum_prod_type, mul_assoc]
    _ ≤ Real.sqrt (∑ q : I4, R4 q.1 q.2.1 q.2.2.1 q.2.2.2 ^ 2) * (∑ j, ∑ l, S j l ^ 2) := by
        rw [hS4, Real.sqrt_sq hnn] at hcs; exact hcs
    _ ≤ _ := mul_le_mul_of_nonneg_right hR_le hnn

lemma ricciFlow_parabolic_contradiction {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc 4) M] [IsManifold (𝓡 4) (⊤ : ℕ∞) M]
    {T : ℝ} {g : ℝ → RiemMetric 4 M} (hflow : IsRicciFlow g T)
    {M₀ ε ts : ℝ} (hε : 0 < ε) (hts_pos : 0 < ts) (hts_lt : ts < T) (xs : M)
    (hrm_bound : globalRmNormSq g ts xs ≤ M₀)
    (hmaxF_space : ∀ x : M,
      Real.exp (-(4 * Real.sqrt (M₀ + 1)) * ts) * globalRicNormSq g ts x - ε * ts ≤
        Real.exp (-(4 * Real.sqrt (M₀ + 1)) * ts) * globalRicNormSq g ts xs - ε * ts)
    (hmaxF_time : ∀ s : ℝ, 0 < s → s < ts →
      Real.exp (-(4 * Real.sqrt (M₀ + 1)) * s) * globalRicNormSq g s xs - ε * s ≤
        Real.exp (-(4 * Real.sqrt (M₀ + 1)) * ts) * globalRicNormSq g ts xs - ε * ts) :
    False := by
  let K : ℝ := 4 * Real.sqrt (M₀ + 1)
  let e := chartAt (Euc 4) xs
  have he : e ∈ atlas (Euc 4) M := chart_mem_atlas (Euc 4) xs
  let ys := e xs
  have hys : ys ∈ e.target := e.map_source (mem_chart_source (Euc 4) xs)
  have hgc : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y => chartMetricMat (g ts).toBilin e y i j) ys := fun i j =>
    ((g ts).smooth_chart e he i j ys hys).contDiffAt (e.open_target.mem_nhds hys)
  obtain ⟨Φ, hΦ, hΦ0, hJd, hp1, hdp1, _⟩ :=
    exists_normalCoords hgc (Filter.eventually_of_mem (e.open_target.mem_nhds hys) fun _ h =>
      (chartMetric_posDef (g ts) he h).isHermitian) (chartMetric_posDef (g ts) he hys)
  let gt : ℝ → Euc 4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun s z => pullMetric (chartMetricMat (g s).toBilin e) Φ z
  have hJ_c : ∀ p c, ContDiff ℝ (⊤ : ℕ∞) (fun z => jacMat Φ z p c) := fun p c => by
    let ev : (Euc 4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single c 1)
    exact ev.contDiff.comp (((EuclideanSpace.proj p : Euc 4 →L[ℝ] ℝ).contDiff.comp
      hΦ).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hJ_ev : ∀ᶠ z in nhds (0 : Euc 4), (jacMat Φ z).det ≠ 0 :=
    (contDiffAt_det fun p c => (hJ_c p c).contDiffAt).continuousAt.eventually_ne hJd
  have hΦ_ev : ∀ᶠ z in nhds (0 : Euc 4), Φ z ∈ e.target :=
    hΦ.continuous.continuousAt.eventually (by rw [hΦ0]; exact e.open_target.mem_nhds hys)
  have hgt_sm : ∀ᶠ q0 in nhds (ts, (0 : Euc 4)), ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Euc 4 => gt q.1 q.2 i j) q0 := by
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds hts_pos hts_lt) hΦ_ev]
      with ⟨s, z⟩ ⟨hs, hfz⟩ i j
    have hf : (fun q : ℝ × Euc 4 => gt q.1 q.2 i j) = fun q =>
        ∑ p, ∑ r, jacMat Φ q.2 p i *
          chartMetricMat (g q.1).toBilin e (Φ q.2) p r * jacMat Φ q.2 r j :=
      funext fun _ => by simp [gt, pullMetric, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, mul_assoc]
    rw [hf]
    refine ContDiffAt.sum fun p _ => ContDiffAt.sum fun r _ => ?_
    have hgm_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Euc 4 => chartMetricMat (g q.1).toBilin e q.2 p r) (s, Φ z) :=
      (hflow.1 e he p r (s, Φ z) ⟨⟨le_of_lt hs.1, hs.2⟩, hfz⟩).contDiffAt
        (prod_mem_nhds (Ico_mem_nhds hs.1 hs.2) (e.open_target.mem_nhds hfz))
    exact (((hJ_c p i).contDiffAt.comp (s, z) contDiffAt_snd).mul
      (hgm_at.comp (s, z) (contDiffAt_fst.prodMk
        (hΦ.contDiffAt.comp (s, z) contDiffAt_snd)))).mul
      ((hJ_c r j).contDiffAt.comp (s, z) contDiffAt_snd)
  have hgt_pos : ∀ᶠ z in nhds (0 : Euc 4), (gt ts z).PosDef :=
    (hJ_ev.and hΦ_ev).mono fun z ⟨hjz, hfz⟩ => by
      have hp := chartMetric_posDef (g ts) he hfz
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
      · change (gt ts z).transpose = gt ts z
        have hpt : (chartMetricMat (g ts).toBilin e (Φ z)).transpose =
            chartMetricMat (g ts).toBilin e (Φ z) := hp.isHermitian
        simp only [gt, pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose,
          hpt, Matrix.mul_assoc]
      · have hne : (jacMat Φ z).mulVec v ≠ 0 := fun h0 => hv <| by
          have h1 := congrArg (jacMat Φ z)⁻¹.mulVec h0
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
            (isUnit_iff_ne_zero.mpr hjz), Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        have hdot : dotProduct v ((gt ts z).mulVec v) =
            dotProduct ((jacMat Φ z).mulVec v)
              ((chartMetricMat (g ts).toBilin e (Φ z)).mulVec ((jacMat Φ z).mulVec v)) := by
          simp only [gt, pullMetric, dotProduct, Matrix.mulVec, Matrix.mul_apply,
            Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
          let e4 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
            { toFun := fun ⟨a, b, q, p⟩ => (p, a, q, b)
              invFun := fun ⟨p, a, q, b⟩ => (a, b, q, p)
              left_inv := fun ⟨_, _, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _, _⟩ => rfl }
          calc ∑ a, ∑ b, ∑ q, ∑ p, v a *
                  (jacMat Φ z p a * chartMetricMat (g ts).toBilin e (Φ z) p q *
                    jacMat Φ z q b * v b)
              = ∑ w : Fin 4 × Fin 4 × Fin 4 × Fin 4, v w.1 *
                  (jacMat Φ z w.2.2.2 w.1 * chartMetricMat (g ts).toBilin e (Φ z) w.2.2.2 w.2.2.1 *
                    jacMat Φ z w.2.2.1 w.2.1 * v w.2.1) := by
                simp only [Fintype.sum_prod_type]
            _ = ∑ w : Fin 4 × Fin 4 × Fin 4 × Fin 4,
                  jacMat Φ z w.1 w.2.1 * v w.2.1 *
                    (chartMetricMat (g ts).toBilin e (Φ z) w.1 w.2.2.1 *
                      (jacMat Φ z w.2.2.1 w.2.2.2 * v w.2.2.2)) :=
                Fintype.sum_equiv e4 _ _ fun ⟨_, _, _, _⟩ => by dsimp [e4]; ring
            _ = _ := by
                simp only [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
        change 0 < dotProduct v ((gt ts z).mulVec v)
        rw [hdot]; exact hp.dotProduct_mulVec_pos hne
  have hgt_flow : ∀ᶠ q in nhds (ts, (0 : Euc 4)), ∀ i j,
      HasDerivAt (fun s => gt s q.2 i j) (-2 * ricciCoord (gt q.1) q.2 i j) q.1 := by
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds hts_pos hts_lt) (hJ_ev.and hΦ_ev)]
      with ⟨s, z⟩ ⟨hs, hjz, hfz⟩ i j
    have hd_e : ∀ p r, HasDerivAt (fun u => chartMetricMat (g u).toBilin e (Φ z) p r)
        (-2 * ricciCoord (chartMetricMat (g s).toBilin e) (Φ z) p r) s := fun p r =>
      (hflow.2 s ⟨le_of_lt hs.1, hs.2⟩ e he (Φ z) hfz p r).hasDerivAt
        (Ico_mem_nhds hs.1 hs.2)
    have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) =>
        ((hd_e p r).const_mul (jacMat Φ z p i)).mul_const (jacMat Φ z r j)
    have hgs : ∀ᶠ y in nhds (Φ z),
        (chartMetricMat (g s).toBilin e y).IsSymm ∧
          (chartMetricMat (g s).toBilin e y).det ≠ 0 ∧
          ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞)
            (fun v => chartMetricMat (g s).toBilin e v a b) y := by
      filter_upwards [e.open_target.mem_nhds hfz] with y hy
      have hp := chartMetric_posDef (g s) he hy
      exact ⟨hp.isHermitian, ne_of_gt hp.det_pos, fun a b =>
        ((g s).smooth_chart e he a b y hy).contDiffAt (e.open_target.mem_nhds hy)⟩
    have hrc := ricciCoord_pull hgs hΦ.contDiffAt hjz i j
    have hfeq : (fun u => gt u z i j) = fun u => ∑ p, ∑ r,
        jacMat Φ z p i * chartMetricMat (g u).toBilin e (Φ z) p r * jacMat Φ z r j :=
      funext fun _ => by
        simp only [gt, pullMetric, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_mul]
        exact Finset.sum_comm
    rw [hfeq]
    refine hsum.congr_deriv ?_
    rw [hrc, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  have hbl := bochner_lichnerowicz_normal hgt_sm hgt_pos hp1 hdp1 hgt_flow
  -- Scalar equivalence ricNormSq (gt s) z = globalRicNormSq g s (e.symm (Φ z)):
  have hnorm_eq : ∀ s ∈ Set.Ico 0 T, ∀ z, (jacMat Φ z).det ≠ 0 → Φ z ∈ e.target →
      ricNormSq (gt s) z = globalRicNormSq g s (e.symm (Φ z)) := by
    intro s _ z hjz hfz
    have hgs : ∀ᶠ y in nhds (Φ z),
        (chartMetricMat (g s).toBilin e y).IsSymm ∧
          (chartMetricMat (g s).toBilin e y).det ≠ 0 ∧
          ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞)
            (fun v => chartMetricMat (g s).toBilin e v a b) y := by
      filter_upwards [e.open_target.mem_nhds hfz] with y hy
      have hp := chartMetric_posDef (g s) he hy
      exact ⟨hp.isHermitian, ne_of_gt hp.det_pos, fun a b =>
        ((g s).smooth_chart e he a b y hy).contDiffAt (e.open_target.mem_nhds hy)⟩
    rw [ricNormSq_pull hgs hΦ.contDiffAt hjz, globalRicNormSq]
    have hx' : e.symm (Φ z) ∈ e.source := e.map_target hfz
    have hce := ricNormSq_chart_eq (g s) he (chart_mem_atlas (Euc 4) (e.symm (Φ z)))
      hx' (mem_chart_source (Euc 4) (e.symm (Φ z)))
    rwa [e.right_inv hfz] at hce
  -- Spatial Laplacian at z = 0 is ≤ 0:
  have hlap_le : ∑ i : Fin 4, pDeriv (fun y => pDeriv (ricNormSq (gt ts)) y i) 0 i ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => second_deriv_nonpos_of_localMax ?_ ?_ i
    · have hgc' : ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => gt ts z a b) 0 := fun a b =>
        (hgt_sm.self_of_nhds a b).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
      have hd' : (gt ts 0).det ≠ 0 := by change (pullMetric _ Φ 0).det ≠ 0; rw [hp1, Matrix.det_one]; norm_num
      exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun a _ =>
        ContDiffAt.sum fun l _ => ContDiffAt.sum fun b _ =>
          (((contDiffAt_inv hgc' hd' j a).mul (contDiffAt_inv hgc' hd' l b)).mul
            (contDiffAt_ricci hgc' hd' j l)).mul (contDiffAt_ricci hgc' hd' a b)
    · refine (hJ_ev.and hΦ_ev).mono fun z ⟨hjz, hfz⟩ => ?_
      rw [hnorm_eq ts ⟨le_of_lt hts_pos, hts_lt⟩ z hjz hfz,
        hnorm_eq ts ⟨le_of_lt hts_pos, hts_lt⟩ 0 hJd (by rwa [hΦ0]),
        hΦ0, e.left_inv (mem_chart_source _ xs)]
      have hle : Real.exp (-K * ts) * globalRicNormSq g ts (e.symm (Φ z)) - ε * ts ≤
        Real.exp (-K * ts) * globalRicNormSq g ts xs - ε * ts :=
        hmaxF_space _
      have hexp : 0 < Real.exp (-K * ts) := Real.exp_pos (-K * ts)
      have hmul : Real.exp (-K * ts) * globalRicNormSq g ts (e.symm (Φ z)) ≤
          Real.exp (-K * ts) * globalRicNormSq g ts xs := by linarith
      exact le_of_mul_le_mul_left hmul hexp
  -- Bound 4 * cubic ≤ K * ricNormSq (gt ts) 0:
  have hrm_le : (∑ i, ∑ j, ∑ m, ∑ l, riemann04 (gt ts) 0 i j m l ^ 2) ≤ M₀ := by
    have heq_rm : (∑ i, ∑ j, ∑ m, ∑ l, riemann04 (gt ts) 0 i j m l ^ 2) =
        globalRmNormSq g ts xs := by
      have h1' : (∑ i, ∑ j, ∑ m, ∑ l, riemann04 (gt ts) 0 i j m l ^ 2) =
          rmNormSq (gt ts) 0 := by
        have hgt1 : (gt ts 0)⁻¹ = 1 := by
          change (pullMetric _ Φ 0)⁻¹ = 1; rw [hp1, inv_one]
        simp [rmNormSq, hgt1, Matrix.one_apply, sq]
      have hgs : ∀ᶠ y in nhds (Φ 0),
          (chartMetricMat (g ts).toBilin e y).IsSymm ∧
            (chartMetricMat (g ts).toBilin e y).det ≠ 0 ∧
            ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞)
              (fun v => chartMetricMat (g ts).toBilin e v a b) y := by
        rw [hΦ0]; filter_upwards [e.open_target.mem_nhds hys] with y hy
        have hp := chartMetric_posDef (g ts) he hy
        exact ⟨hp.isHermitian, ne_of_gt hp.det_pos, fun a b =>
          ((g ts).smooth_chart e he a b y hy).contDiffAt (e.open_target.mem_nhds hy)⟩
      rw [h1', rmNormSq_pull hgs hΦ.contDiffAt hJd, hΦ0, globalRmNormSq]
    rw [heq_rm]
    exact hrm_bound
  have hric_sq : (∑ j, ∑ l, ricciCoord (gt ts) 0 j l ^ 2) = ricNormSq (gt ts) 0 := by
    have hgt1 : (gt ts 0)⁻¹ = 1 := by
      change (pullMetric _ Φ 0)⁻¹ = 1; rw [hp1, inv_one]
    have sic : ∀ (P : Prop) [Decidable P] (f : Fin 4 → ℝ),
        (∑ c : Fin 4, if P then f c else 0) = if P then ∑ c : Fin 4, f c else 0 :=
      fun P _ f => by split_ifs <;> simp
    simp [ricNormSq, hgt1, Matrix.one_apply, sic, sq]
  have hcub : 4 * (∑ i, ∑ j, ∑ m, ∑ l, riemann04 (gt ts) 0 i j m l *
      ricciCoord (gt ts) 0 i m * ricciCoord (gt ts) 0 j l) ≤
      K * ricNormSq (gt ts) 0 := by
    have h1' := cubic_curv_bound (riemann04 (gt ts) 0) (ricciCoord (gt ts) 0)
    have h2' : Real.sqrt ((∑ i, ∑ j, ∑ m, ∑ l, riemann04 (gt ts) 0 i j m l ^ 2) + 1) ≤
        Real.sqrt (M₀ + 1) := Real.sqrt_le_sqrt (by linarith)
    have hnn : 0 ≤ ∑ j, ∑ l, ricciCoord (gt ts) 0 j l ^ 2 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => sq_nonneg _
    have h3' := le_trans h1' (mul_le_mul_of_nonneg_right h2' hnn)
    rw [hric_sq] at h3'; dsimp only [K]; linarith
  have hgrad_nn : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      pDeriv (fun y => ricciCoord (gt ts) y j l) 0 i ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Left time derivative of s ↦ F(s, xs) at ts is both ≥ 0 (max on [0, ts]) and ≤ -ε < 0!
  let φt : ℝ → ℝ := fun s => Real.exp (-K * s) * ricNormSq (gt s) 0 - ε * s
  let Dt : ℝ := Real.exp (-K * ts) *
    ((-K) * ricNormSq (gt ts) 0 +
      ((∑ i : Fin 4, pDeriv (fun y => pDeriv (ricNormSq (gt ts)) y i) 0 i) -
        2 * (∑ i, ∑ j, ∑ l, pDeriv (fun y => ricciCoord (gt ts) y j l) 0 i ^ 2) +
        4 * (∑ i, ∑ j, ∑ m, ∑ l, riemann04 (gt ts) 0 i j m l *
          ricciCoord (gt ts) 0 i m * ricciCoord (gt ts) 0 j l))) - ε
  have hφt_d : HasDerivAt φt Dt ts := by
    have he_d : HasDerivAt (fun s => Real.exp (-K * s))
        (Real.exp (-K * ts) * (-K)) ts := by
      exact (((hasDerivAt_id ts).const_mul (-K)).exp).congr_deriv
        (by dsimp only [id]; rw [mul_one])
    have h := (he_d.fun_mul hbl).fun_sub ((hasDerivAt_id ts).const_mul ε)
    refine h.congr_deriv ?_; simp only [Dt, mul_one]; ring
  have hDt_neg : Dt < 0 := by
    have hexp : 0 < Real.exp (-K * ts) := Real.exp_pos _
    have hin : (-K) * ricNormSq (gt ts) 0 +
        ((∑ i : Fin 4, pDeriv (fun y => pDeriv (ricNormSq (gt ts)) y i) 0 i) -
          2 * (∑ i, ∑ j, ∑ l, pDeriv (fun y => ricciCoord (gt ts) y j l) 0 i ^ 2) +
          4 * (∑ i, ∑ j, ∑ m, ∑ l, riemann04 (gt ts) 0 i j m l *
            ricciCoord (gt ts) 0 i m * ricciCoord (gt ts) 0 j l)) ≤ 0 := by linarith
    have hm : Real.exp (-K * ts) * _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hexp) hin
    dsimp only [Dt]; linarith
  -- Contradict φt(s) ≤ φt(ts) for s ∈ [0, ts):
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hφt_d).mono_left
    (nhdsWithin_mono ts (show Set.Iio ts ⊆ {ts}ᶜ from fun s (hs : s < ts) => ne_of_lt hs))
  have hev := (hslope.eventually (Iio_mem_nhds hDt_neg)).and
    (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Ioi_mem_nhds hts_pos)))
  obtain ⟨s, hs_lt, hs_iio, hs_pos⟩ := hev.exists
  have hs_iio' : s < ts := hs_iio
  have hs_pos' : 0 < s := hs_pos
  have hφ_le : φt s ≤ φt ts := by
    simp only [φt, hnorm_eq s ⟨le_of_lt hs_pos', lt_trans hs_iio' hts_lt⟩ 0 hJd
        (by rwa [hΦ0]), hnorm_eq ts ⟨le_of_lt hts_pos, hts_lt⟩ 0 hJd (by rwa [hΦ0]),
      hΦ0, ys, e.left_inv (mem_chart_source _ xs)]
    exact hmaxF_time s hs_pos' hs_iio'
  simp only [slope_def_field] at hs_lt
  have hge : 0 ≤ (φt s - φt ts) / (s - ts) :=
    div_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- $C$ is invariant under every smooth Ricci flow on every closed smooth $4$-manifold. -/
theorem counterSet_isRicciFlowInvariant : IsRicciFlowInvariant counterSet := by
  intro M _ _ _ _ _ _ T hT g hflow hcurv0
  -- Handle empty M immediately:
  by_cases hneM : Nonempty M
  · have hric0 : ∀ x : M, globalRicNormSq g 0 x = 0 := fun x => by
      have hz : ∀ j l, ricciCoord (chartMetricMat (g 0).toBilin (chartAt (Euc 4) x))
          (chartAt (Euc 4) x x) j l = 0 :=
        curvInSet_imp_ricci_zero hcurv0 (chart_mem_atlas _ x)
          (OpenPartialHomeomorph.map_source _ (mem_chart_source _ x))
      simp [globalRicNormSq, ricNormSq, hz]
    obtain ⟨hcont_ric, hcont_rm⟩ := continuousOn_globalNorms hflow
    -- Step 1: Ric(g(t)) = 0 for all t ∈ (0, T) via parabolic maximum principle on [0, T₁] × M.
    have hric_zero_t : ∀ t₁ ∈ Set.Ioo 0 T, ∀ x₁ : M, globalRicNormSq g t₁ x₁ = 0 := by
      intro t₁ ht₁ x₁
      let Kset : Set (ℝ × M) := Set.Icc 0 t₁ ×ˢ Set.univ
      have hKcomp : IsCompact Kset := isCompact_Icc.prod isCompact_univ
      have hKne : Kset.Nonempty := ⟨(0, x₁), ⟨Set.left_mem_Icc.mpr (le_of_lt ht₁.1), trivial⟩⟩
      have hsub : Kset ⊆ Set.Ico 0 T ×ˢ Set.univ :=
        fun p hp => ⟨⟨hp.1.1, lt_of_le_of_lt hp.1.2 ht₁.2⟩, trivial⟩
      obtain ⟨pM, hpM, hmaxM⟩ := hKcomp.exists_isMaxOn hKne (hcont_rm.mono hsub)
      obtain ⟨M₀, hM₀_eq⟩ : ∃ M₀ : ℝ, max 0 (globalRmNormSq g pM.1 pM.2) = M₀ := ⟨_, rfl⟩
      have hbd : ∀ ε : ℝ, 0 < ε →
          Real.exp (-(4 * Real.sqrt (M₀ + 1)) * t₁) * globalRicNormSq g t₁ x₁ - ε * t₁ ≤ 0 := by
        intro ε hε
        let F : ℝ × M → ℝ := fun p =>
          Real.exp (-(4 * Real.sqrt (M₀ + 1)) * p.1) * globalRicNormSq g p.1 p.2 - ε * p.1
        have hFc : ContinuousOn F Kset :=
          (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
            (hcont_ric.mono hsub)).sub (continuous_const.mul continuous_fst).continuousOn)
        obtain ⟨⟨ts, xs⟩, hts_mem, hmaxF⟩ := hKcomp.exists_isMaxOn hKne hFc
        have hts0 : ts = 0 := by
          by_contra hne0
          have hm1 : globalRmNormSq g ts xs ≤ globalRmNormSq g pM.1 pM.2 :=
            isMaxOn_iff.mp hmaxM (ts, xs) hts_mem
          have hm2 : globalRmNormSq g pM.1 pM.2 ≤ M₀ := by
            rw [← hM₀_eq]; exact le_max_right 0 _
          exact ricciFlow_parabolic_contradiction hflow hε
            (lt_of_le_of_ne hts_mem.1.1 (Ne.symm hne0))
            (lt_of_le_of_lt hts_mem.1.2 ht₁.2) xs (le_trans hm1 hm2)
            (fun x => isMaxOn_iff.mp hmaxF (ts, x) ⟨hts_mem.1, trivial⟩)
            (fun s hs0 hst => isMaxOn_iff.mp hmaxF (s, xs)
              ⟨⟨le_of_lt hs0, le_trans (le_of_lt hst) hts_mem.1.2⟩, trivial⟩)
        have hle : F (t₁, x₁) ≤ F (ts, xs) :=
          isMaxOn_iff.mp hmaxF (t₁, x₁) ⟨⟨le_of_lt ht₁.1, le_rfl⟩, trivial⟩
        have hF0 : F (ts, xs) = 0 := by
          dsimp only [F]; rw [hts0, hric0 xs, mul_zero, mul_zero, sub_self]
        rwa [hF0] at hle
      let K : ℝ := 4 * Real.sqrt (M₀ + 1)
      have hle0 : Real.exp (-K * t₁) * globalRicNormSq g t₁ x₁ ≤ 0 := by
        by_contra hpos; push Not at hpos
        have := hbd ((Real.exp (-K * t₁) * globalRicNormSq g t₁ x₁) / (2 * t₁))
          (div_pos hpos (by linarith [ht₁.1]))
        have hsimp : (Real.exp (-K * t₁) * globalRicNormSq g t₁ x₁) / (2 * t₁) * t₁ =
            (Real.exp (-K * t₁) * globalRicNormSq g t₁ x₁) / 2 := by
          field_simp [ne_of_gt ht₁.1]
        linarith
      have hge0 : 0 ≤ globalRicNormSq g t₁ x₁ := by
        let e := chartAt (Euc 4) x₁
        have he : e ∈ atlas (Euc 4) M := chart_mem_atlas (Euc 4) x₁
        have hy : e x₁ ∈ e.target := e.map_source (mem_chart_source (Euc 4) x₁)
        obtain ⟨Φ, hΦ, hΦ0, hJd, hp1, _, _⟩ := exists_normalCoords
          (fun i j => ((g t₁).smooth_chart e he i j (e x₁) hy).contDiffAt (e.open_target.mem_nhds hy))
          (Filter.mem_of_superset (e.open_target.mem_nhds hy) fun _ h => (chartMetric_posDef (g t₁) he h).isHermitian)
          (chartMetric_posDef (g t₁) he hy)
        have hgs : ∀ᶠ y in nhds (Φ 0),
            (chartMetricMat (g t₁).toBilin e y).IsSymm ∧
              (chartMetricMat (g t₁).toBilin e y).det ≠ 0 ∧
              ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => chartMetricMat (g t₁).toBilin e v a b) y := by
          rw [hΦ0]; filter_upwards [e.open_target.mem_nhds hy] with y hy'
          have hp := chartMetric_posDef (g t₁) he hy'
          exact ⟨hp.isHermitian, ne_of_gt hp.det_pos, fun a b =>
            ((g t₁).smooth_chart e he a b y hy').contDiffAt (e.open_target.mem_nhds hy')⟩
        have heq := ricNormSq_pull hgs hΦ.contDiffAt hJd
        rw [hΦ0] at heq; change _ = globalRicNormSq g t₁ x₁ at heq; rw [← heq]
        have sic : ∀ (P : Prop) [Decidable P] (f : Fin 4 → ℝ),
            (∑ c : Fin 4, if P then f c else 0) = if P then ∑ c : Fin 4, f c else 0 :=
          fun P _ f => by split_ifs <;> simp
        simp [ricNormSq, hp1, Matrix.one_apply, sic]
        exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => mul_self_nonneg _
      exact le_antisymm (nonpos_of_mul_nonpos_right hle0 (Real.exp_pos _)) hge0
    -- Step 2: Ric(g(t)) = 0 everywhere on [0, T), so ∂_t g = 0, so g(t) = g(0) in every chart!
    have hric_all : ∀ t ∈ Set.Ico 0 T, ∀ e ∈ atlas (Euc 4) M, ∀ y ∈ e.target,
        ∀ j l, ricciCoord (chartMetricMat (g t).toBilin e) y j l = 0 := by
      intro t ht e he y hy j l
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact curvInSet_imp_ricci_zero hcurv0 he hy j l
      · have h0 : ricNormSq (chartMetricMat (g t).toBilin e) y = 0 := by
          have := hric_zero_t t ⟨ht_pos, ht.2⟩ (e.symm y)
          rw [globalRicNormSq, ← ricNormSq_chart_eq (g t) he (chart_mem_atlas _ _)
            (e.map_target hy) (mem_chart_source _ _), e.right_inv hy] at this
          exact this
        obtain ⟨Φ, hΦ, hΦ0, hJd, hp1, _, _⟩ := exists_normalCoords
          (fun a b => ((g t).smooth_chart e he a b y hy).contDiffAt (e.open_target.mem_nhds hy))
          (Filter.mem_of_superset (e.open_target.mem_nhds hy) fun _ h => (chartMetric_posDef (g t) he h).isHermitian)
          (chartMetric_posDef (g t) he hy)
        have hgs : ∀ᶠ z in nhds (Φ 0),
            (chartMetricMat (g t).toBilin e z).IsSymm ∧
              (chartMetricMat (g t).toBilin e z).det ≠ 0 ∧
              ∀ a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => chartMetricMat (g t).toBilin e v a b) z := by
          rw [hΦ0]; filter_upwards [e.open_target.mem_nhds hy] with z hz
          have hp := chartMetric_posDef (g t) he hz
          exact ⟨hp.isHermitian, ne_of_gt hp.det_pos, fun a b =>
            ((g t).smooth_chart e he a b z hz).contDiffAt (e.open_target.mem_nhds hz)⟩
        have hsq : ∑ a, ∑ b, ricciCoord (pullMetric (chartMetricMat (g t).toBilin e) Φ) 0 a b ^ 2 = 0 := by
          have h1' := ricNormSq_pull hgs hΦ.contDiffAt hJd
          rw [hΦ0, h0] at h1'
          simpa [ricNormSq, hp1, Matrix.one_apply, sq] using h1'
        have hp_zero : ∀ a b, ricciCoord (pullMetric (chartMetricMat (g t).toBilin e) Φ) 0 a b = 0 := by
          intro a b
          have h1' := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
            Finset.sum_nonneg fun b' _ => sq_nonneg _).mp hsq a (Finset.mem_univ a)
          have h2' := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
            sq_nonneg _).mp h1' b (Finset.mem_univ b)
          exact sq_eq_zero_iff.mp h2'
        let J := jacMat Φ 0
        let Rc := Matrix.of (ricciCoord (chartMetricMat (g t).toBilin e) y)
        have hJRJ : J.transpose * Rc * J = 0 := Matrix.ext fun a b => by
          have hr := ricciCoord_pull hgs hΦ.contDiffAt hJd a b
          rw [hp_zero a b, hΦ0] at hr
          simp only [Rc, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.of_apply, Finset.sum_mul]
          rw [hr]
          trans ∑ r, ∑ q, J q a * ricciCoord (chartMetricMat (g t).toBilin e) y q r * J r b
          · rfl
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by
              dsimp only [J]; ring
        have huJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hJd
        have huJt : IsUnit J.transpose.det := by rw [Matrix.det_transpose]; exact huJ
        have hRc0 : Rc = 0 := calc
          Rc = J.transpose⁻¹ * (J.transpose * Rc * J) * J⁻¹ := by
            rw [← Matrix.mul_assoc J.transpose⁻¹ (J.transpose * Rc) J,
              ← Matrix.mul_assoc J.transpose⁻¹ J.transpose Rc,
              Matrix.nonsing_inv_mul _ huJt, Matrix.one_mul,
              Matrix.mul_assoc Rc J J⁻¹, Matrix.mul_nonsing_inv _ huJ, Matrix.mul_one]
          _ = 0 := by rw [hJRJ, Matrix.mul_zero, Matrix.zero_mul]
        exact congrFun (congrFun hRc0 j) l
    have hg_const : ∀ t ∈ Set.Ico 0 T, ∀ e ∈ atlas (Euc 4) M, ∀ y ∈ e.target,
        chartMetricMat (g t).toBilin e y = chartMetricMat (g 0).toBilin e y := by
      intro t ht e he y hy; ext i j
      have hd0 : ∀ s ∈ Set.Ico 0 T,
          HasDerivWithinAt (fun u => chartMetricMat (g u).toBilin e y i j) 0 (Set.Ico 0 T) s :=
        fun s hs => by simpa [hric_all s hs e he y hy i j] using hflow.2 s hs e he y hy i j
      have hcont : ContinuousOn (fun u => chartMetricMat (g u).toBilin e y i j) (Set.Icc 0 t) :=
        fun s hs => ((hd0 s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuousWithinAt).mono
          fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rfl
      · by_contra hne
        obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope
          (fun u => chartMetricMat (g u).toBilin e y i j) ht_pos hcont
          (fun s hs => ((hd0 s ⟨le_of_lt hs.1, lt_trans hs.2 ht.2⟩).hasDerivAt
            (Ico_mem_nhds hs.1 (lt_trans hs.2 ht.2))).differentiableAt.differentiableWithinAt)
        have hc0 : deriv (fun u => chartMetricMat (g u).toBilin e y i j) c = 0 :=
          ((hd0 c ⟨le_of_lt hc.1, lt_trans hc.2 ht.2⟩).hasDerivAt
            (Ico_mem_nhds hc.1 (lt_trans hc.2 ht.2))).deriv
        rw [hc0, sub_zero, eq_comm, div_eq_zero_iff] at hmv
        exact hne (sub_eq_zero.mp (hmv.resolve_right (ne_of_gt ht_pos)))
    intro t ht e he y hy V hV
    rw [hg_const t ht e he y hy] at hV
    obtain ⟨R, hRC, hR⟩ := hcurv0 e he y hy V hV
    refine ⟨R, hRC, fun a b c d => (hR a b c d).trans ?_⟩
    have hev : chartMetricMat (g 0).toBilin e =ᶠ[nhds y] chartMetricMat (g t).toBilin e :=
      Filter.eventually_of_mem (e.open_target.mem_nhds hy) fun z hz =>
        (hg_const t ht e he z hz).symm
    have hG : ∀ k r s, (fun z => christoffel (chartMetricMat (g 0).toBilin e) z k r s) =ᶠ[nhds y]
        fun z => christoffel (chartMetricMat (g t).toBilin e) z k r s :=
      fun k r s => hev.eventually_nhds.mono fun z hz => by
        have hpd : ∀ u v d, pDeriv (fun w => chartMetricMat (g 0).toBilin e w u v) z d =
            pDeriv (fun w => chartMetricMat (g t).toBilin e w u v) z d := fun u v d =>
          pDeriv_congr (hz.mono fun w hw => congrFun (congrFun hw u) v) d
        simp only [christoffel, hz.self_of_nhds, hpd]
    have hr04 : ∀ i j k l, riemann04 (chartMetricMat (g 0).toBilin e) y i j k l =
        riemann04 (chartMetricMat (g t).toBilin e) y i j k l := fun i j k l => by
      simp only [riemann04, riemann13, hev.self_of_nhds, pDeriv_congr (hG _ _ _),
        (hG _ _ _).self_of_nhds]
    simp only [hr04]
  · intro t _ e _ y hy; exact False.elim (hneM ⟨e.symm y⟩)

/-- Disproof of the converse of Hamilton's maximum principle (MathOverflow 291372). -/
theorem disproof_main :
    ¬ (∀ (n : ℕ) (C : Set (AlgCurvOp n)),
      IsClosed C →
      IsConvexCurvSet C →
      IsOInvariant C →
      IsRicciFlowInvariant C →
      IsODEInvariant C) := fun h =>
  counterSet_not_isODEInvariant
    (h 4 counterSet counterSet_isClosed counterSet_isConvex
      counterSet_isOInvariant counterSet_isRicciFlowInvariant)

end OMA.P_mo_291372

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291372.main) :=
  OMA.P_mo_291372.disproof_main
