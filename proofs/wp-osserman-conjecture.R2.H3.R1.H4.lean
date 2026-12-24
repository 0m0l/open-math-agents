import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1
import Mathlib

/-
Dimension 16. A non-flat Osserman manifold with parallel curvature has sectional curvature of one strict sign.

1. Ricci identity. Two derivatives of the curvature commute, so parallel curvature R is annihilated
   by the derivations R(u, v).
2. Trace argument (the Killing form of the transvection algebra, written with traces of finite
   linear maps). With Einstein constant r and M = R(u, v), and C the commutator with M on the span
   of all R(x, y): tr(M M) + tr(C C) = -2 r <R(u, v) v, u>. Both traces are at most zero. So
   r <R(u, v) v, u> is nonnegative, and if it is zero then R(u, v) = 0.
3. Rank one. If R(x, y) = 0 for an orthonormal pair and r is not zero, then a common eigenvector
   of the Jacobi operators on the circle through x and y has eigenvalue (c t + s b)^2 / t, which
   takes infinitely many values. This contradicts the constant characteristic polynomial.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H4

open scoped BigOperators
open OMA.S_wp_osserman_conjecture OMA.R_wp_osserman_conjecture_R2_H3_R1

section Inner

lemma skew_in {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) (hT : ∀ x y, inner ℝ (T x) y = -inner ℝ x (T y)) :
    LinearMap.trace ℝ V T = 0 ∧ LinearMap.trace ℝ V (T ∘ₗ T) ≤ 0 ∧
      (LinearMap.trace ℝ V (T ∘ₗ T) = 0 → T = 0) := by
  let b := stdOrthonormalBasis ℝ V
  have h1 : LinearMap.trace ℝ V (T ∘ₗ T) = -∑ i, ‖T (b i)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hT (b i) (T (b i))
    rw [real_inner_self_eq_norm_sq] at this
    rw [LinearMap.comp_apply]
    linarith
  have h2 : 0 ≤ ∑ i, ‖T (b i)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨?_, by linarith, fun h0 => ?_⟩
  · rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hT (b i) (b i)
    rw [real_inner_comm] at this
    linarith
  · have h3 : ∑ i, ‖T (b i)‖ ^ 2 = 0 := by linarith
    refine b.toBasis.ext fun i => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 h3 i (Finset.mem_univ i)
    simpa using this

lemma symm_in {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) (hT : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y)) :
    (∀ v : V, v ≠ 0 → ∃ (t : ℝ) (w : V), w ≠ 0 ∧ T w = t • w) ∧
      (T ≠ 0 → ∃ (t : ℝ) (w : V), t ≠ 0 ∧ w ≠ 0 ∧ T w = t • w) := by
  have hS : T.IsSymmetric := fun x y => hT x y
  let b := hS.eigenvectorBasis rfl
  have hb : ∀ i, T (b i) = (hS.eigenvalues rfl i) • b i := fun i => by
    exact hS.apply_eigenvectorBasis rfl i
  have hb0 : ∀ i, b i ≠ 0 := fun i => b.toBasis.ne_zero i |> fun h => by simpa using h
  constructor
  · intro v hv
    have : Nontrivial V := ⟨v, 0, hv⟩
    exact ⟨_, b ⟨0, Module.finrank_pos⟩, hb0 _, hb _⟩
  · intro hT0
    by_contra hcon
    push Not at hcon
    refine hT0 (b.toBasis.ext fun i => ?_)
    have h0 : hS.eigenvalues rfl i = 0 := by
      by_contra h
      exact hcon _ _ h (hb0 i) (hb i)
    have := hb i
    rw [h0, zero_smul] at this
    simpa using this

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma exists_core (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, g x y = g y x)
    (hp : ∀ x, x ≠ 0 → 0 < g x x) :
    ∃ c : InnerProductSpace.Core ℝ V, ∀ x y, c.inner x y = g x y := by
  refine ⟨{ inner := fun x y => g x y, conj_inner_symm := ?_, re_inner_nonneg := ?_,
            add_left := ?_, smul_left := ?_, definite := ?_ }, fun _ _ => rfl⟩
  · intro x y
    simp [hs y x]
  · intro x
    by_cases h : x = 0
    · simp [h]
    · simpa using (hp x h).le
  · intro x y z
    simp
  · intro x y r
    simp
  · intro x hx
    by_contra h
    exact (hp x h).ne' hx

variable [FiniteDimensional ℝ V]

lemma skew_tr (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, g x y = g y x)
    (hp : ∀ x, x ≠ 0 → 0 < g x x) (T : V →ₗ[ℝ] V) (hT : ∀ x y, g (T x) y = -g x (T y)) :
    LinearMap.trace ℝ V T = 0 ∧ LinearMap.trace ℝ V (T ∘ₗ T) ≤ 0 ∧
      (LinearMap.trace ℝ V (T ∘ₗ T) = 0 → T = 0) := by
  obtain ⟨c, hc⟩ := exists_core g hs hp
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  refine skew_in T fun x y => ?_
  change c.inner (T x) y = -c.inner x (T y)
  rw [hc, hc, hT]

lemma symm_eig (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, g x y = g y x)
    (hp : ∀ x, x ≠ 0 → 0 < g x x) (T : V →ₗ[ℝ] V) (hT : ∀ x y, g (T x) y = g x (T y)) :
    (∀ v : V, v ≠ 0 → ∃ (t : ℝ) (w : V), w ≠ 0 ∧ T w = t • w) ∧
      (T ≠ 0 → ∃ (t : ℝ) (w : V), t ≠ 0 ∧ w ≠ 0 ∧ T w = t • w) := by
  obtain ⟨c, hc⟩ := exists_core g hs hp
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  refine symm_in T fun x y => ?_
  change c.inner (T x) y = c.inner x (T y)
  rw [hc, hc, hT]

end Inner

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The trace identity behind the Killing form of a symmetric pair. -/
lemma kill {K : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    {au av ax ay : V →ₗ[ℝ] K} {bu bv : K →ₗ[ℝ] V} {M : V →ₗ[ℝ] V} {C : K →ₗ[ℝ] K}
    (h1 : M = bu ∘ₗ av - bv ∘ₗ au) (h2 : C = au ∘ₗ bv - av ∘ₗ bu)
    (h3 : C ∘ₗ av = ax + av ∘ₗ M) (h4 : C ∘ₗ au = ay + au ∘ₗ M) :
    LinearMap.trace ℝ V (M ∘ₗ M) + LinearMap.trace ℝ K (C ∘ₗ C) =
      LinearMap.trace ℝ V (bv ∘ₗ ay) - LinearMap.trace ℝ V (bu ∘ₗ ax) := by
  have e1 : LinearMap.trace ℝ V (M ∘ₗ M) = LinearMap.trace ℝ V (bu ∘ₗ (av ∘ₗ M)) -
      LinearMap.trace ℝ V (bv ∘ₗ (au ∘ₗ M)) := by
    conv_lhs => rw [show M ∘ₗ M = (bu ∘ₗ av - bv ∘ₗ au) ∘ₗ M by rw [← h1]]
    rw [LinearMap.sub_comp, map_sub, LinearMap.comp_assoc, LinearMap.comp_assoc]
  have e2 : LinearMap.trace ℝ K (C ∘ₗ C) = LinearMap.trace ℝ V (bv ∘ₗ (C ∘ₗ au)) -
      LinearMap.trace ℝ V (bu ∘ₗ (C ∘ₗ av)) := by
    conv_lhs => rw [show C ∘ₗ C = (au ∘ₗ bv - av ∘ₗ bu) ∘ₗ C by rw [← h2]]
    rw [LinearMap.sub_comp, map_sub, LinearMap.comp_assoc, LinearMap.comp_assoc,
      LinearMap.trace_comp_comm' (bv ∘ₗ C) au, LinearMap.trace_comp_comm' (bu ∘ₗ C) av,
      LinearMap.comp_assoc, LinearMap.comp_assoc]
  rw [e1, e2, h3, h4, LinearMap.comp_add, LinearMap.comp_add, map_add, map_add]
  ring

variable {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V} {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- Algebraic data of a semisymmetric curvature tensor. -/
structure Dat (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  s : ∀ x y, g x y = g y x
  p : ∀ x, x ≠ 0 → 0 < g x x
  a1 : ∀ u v w, R u v w = -R v u w
  a2 : ∀ u v w z, g (R u v w) z = -g w (R u v z)
  a3 : ∀ u v w, R u v w + R v w u + R w u v = 0
  a4 : ∀ u v x y z, R u v (R x y z) = R (R u v x) y z + R x (R u v y) z + R x y (R u v z)

lemma Dat.pair (h : Dat R g) (i j k l : V) : g (R i j k) l = g (R k l i) j := by
  have h1 : ∀ i j k l, g (R i j k) l = -g (R j i k) l := fun i j k l => by
    rw [h.a1 i j k, map_neg, LinearMap.neg_apply]
  have h2 : ∀ i j k l, g (R i j k) l = -g (R i j l) k := fun i j k l => by
    rw [h.a2, h.s]
  have h3 : ∀ i j k l, g (R i j k) l + g (R j k i) l + g (R k i j) l = 0 := fun i j k l => by
    rw [← LinearMap.add_apply, ← map_add, ← LinearMap.add_apply, ← map_add, h.a3]
    simp
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 i l j k]

lemma Dat.adj (h : Dat R g) (w x y z : V) : g (R w x y) z = g w (R z y x) := by
  rw [h.pair w x y z, h.a2 y z w x, h.a1 y z x, map_neg, neg_neg]

/-- The Ricci form is the Einstein multiple of the metric. -/
lemma Dat.ricci (h : Dat R g) {r : ℝ}
    (hr : ∀ x, LinearMap.trace ℝ V ((R.flip x).flip x) = r * g x x) (x y : V) :
    LinearMap.trace ℝ V ((R.flip y).flip x) = r * g x y := by
  have e1 := hr (x + y)
  have e2 := hr x
  have e3 := hr y
  have e4 : (R.flip (x + y)).flip (x + y) = (R.flip x).flip x + (R.flip y).flip x +
      (R.flip x).flip y + (R.flip y).flip y := by
    ext w
    simp only [LinearMap.flip_apply, map_add, LinearMap.add_apply]
    abel
  have e5 : (R.flip y).flip x - (R.flip x).flip y = -(R y x) := by
    ext w
    have := h.a3 w y x
    rw [h.a1 x w y] at this
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.neg_apply]
    linear_combination (norm := module) this
  have e6 := (skew_tr g h.s h.p (R y x) (h.a2 y x)).1
  have e7 := congrArg (LinearMap.trace ℝ V) e5
  rw [map_sub, map_neg, e6, neg_zero] at e7
  rw [e4] at e1
  simp only [map_add, LinearMap.add_apply] at e1
  rw [h.s y x] at e1
  linarith

lemma Dat.killing (h : Dat R g) {r : ℝ}
    (hr : ∀ x, LinearMap.trace ℝ V ((R.flip x).flip x) = r * g x x) (u v : V) :
    0 ≤ r * g (R u v v) u ∧ (r * g (R u v v) u = 0 → R u v = 0) := by
  let K : Submodule ℝ (V →ₗ[ℝ] V) := Submodule.span ℝ {S | ∃ x y, S = R x y}
  have hKR : ∀ x y, R x y ∈ K := fun x y => Submodule.subset_span ⟨x, y, rfl⟩
  -- elements of K are skew derivations of R
  have kskew : ∀ S ∈ K, ∀ x y, g (S x) y = -g x (S y) := by
    intro S hS
    induction hS using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨a, b, rfl⟩ := hS
      exact h.a2 a b
    | zero => simp
    | add S T _ _ hS hT =>
      intro x y
      simp only [LinearMap.add_apply, map_add, hS x y, hT x y]
      ring
    | smul c S _ hS =>
      intro x y
      simp only [LinearMap.smul_apply, map_smul, hS x y, smul_eq_mul]
      ring
  have kder : ∀ S ∈ K, ∀ x y z, S (R x y z) = R (S x) y z + R x (S y) z + R x y (S z) := by
    intro S hS
    induction hS using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨a, b, rfl⟩ := hS
      exact h.a4 a b
    | zero => simp
    | add S T _ _ hS hT =>
      intro x y z
      simp only [LinearMap.add_apply, map_add, hS x y z, hT x y z]
      abel
    | smul c S _ hS =>
      intro x y z
      simp only [LinearMap.smul_apply, map_smul, hS x y z, smul_add]
  let M : V →ₗ[ℝ] V := -(R u v)
  let A : (V →ₗ[ℝ] V) →ₗ[ℝ] (V →ₗ[ℝ] V) := LinearMap.mulLeft ℝ M - LinearMap.mulRight ℝ M
  have hA : ∀ S z, A S z = M (S z) - S (M z) := fun S z => rfl
  have hAK : ∀ S ∈ K, A S ∈ K := by
    intro S hS
    induction hS using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨a, b, rfl⟩ := hS
      have : A (R a b) = -(R (R u v a) b + R a (R u v b)) := by
        ext z
        rw [hA]
        have := h.a4 u v a b z
        simp only [M, LinearMap.neg_apply, LinearMap.add_apply, map_neg, this]
        abel
      rw [this]
      exact K.neg_mem (K.add_mem (hKR _ _) (hKR _ _))
    | zero => simp
    | add S T _ _ hS hT =>
      rw [map_add]
      exact K.add_mem hS hT
    | smul c S _ hS =>
      rw [map_smul]
      exact K.smul_mem c hS
  let C : K →ₗ[ℝ] K := A.restrict hAK
  have hC : ∀ (S : K) z, (C S : V →ₗ[ℝ] V) z = M ((S : V →ₗ[ℝ] V) z) - (S : V →ₗ[ℝ] V) (M z) :=
    fun S z => rfl
  let al : V → (V →ₗ[ℝ] K) := fun x =>
    LinearMap.codRestrict K (-(R x)) (fun w => K.neg_mem (hKR x w))
  have hal : ∀ x w z, (al x w : V →ₗ[ℝ] V) z = -(R x w z) := fun x w z => rfl
  let be : V → (K →ₗ[ℝ] V) := fun x => -((LinearMap.applyₗ x) ∘ₗ K.subtype)
  have hbe : ∀ x (S : K), be x S = -((S : V →ₗ[ℝ] V) x) := fun x S => rfl
  have hMz : ∀ z, M z = -(R u v z) := fun z => rfl
  have key := kill (au := al u) (av := al v) (ax := al (M v)) (ay := al (M u)) (bu := be u)
    (bv := be v) (M := M) (C := C)
    (by
      ext w
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, hbe, hal, hMz, neg_neg]
      have := h.a3 u v w
      rw [h.a1 w u v] at this
      linear_combination (norm := module) -this)
    (by
      ext S z
      rw [hC]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_sub, hal, hbe, hMz,
        map_neg, LinearMap.neg_apply, neg_neg, NegMemClass.coe_neg]
      have := kder S S.2 u v z
      rw [this, h.a1 v (S.1 u) z]
      abel)
    (by
      ext w z
      simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.coe_add, hC, hal, hMz,
        map_neg, LinearMap.neg_apply, neg_neg, NegMemClass.coe_neg]
      have := h.a4 u v v w z
      rw [this]
      abel)
    (by
      ext w z
      simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.coe_add, hC, hal, hMz,
        map_neg, LinearMap.neg_apply, neg_neg, NegMemClass.coe_neg]
      have := h.a4 u v u w z
      rw [this]
      abel)
  have hba : ∀ x y, LinearMap.trace ℝ V (be x ∘ₗ al y) = -(r * g x y) := by
    intro x y
    rw [← h.ricci hr x y, ← map_neg]
    congr 1
    ext w
    simp only [LinearMap.comp_apply, hbe, hal, neg_neg, LinearMap.neg_apply, LinearMap.flip_apply]
    exact h.a1 y w x
  rw [hba, hba] at key
  -- the trace form on K
  let f : K →ₗ[ℝ] K →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun S T => -LinearMap.trace ℝ V ((S : V →ₗ[ℝ] V) ∘ₗ (T : V →ₗ[ℝ] V)))
    (fun S S' T => by simp [LinearMap.add_comp]; ring)
    (fun c S T => by simp [LinearMap.smul_comp])
    (fun S T T' => by simp [LinearMap.comp_add]; ring)
    (fun c S T => by simp [LinearMap.comp_smul])
  have hf : ∀ S T : K, f S T = -LinearMap.trace ℝ V ((S : V →ₗ[ℝ] V) ∘ₗ (T : V →ₗ[ℝ] V)) :=
    fun S T => rfl
  have fs : ∀ S T, f S T = f T S := fun S T => by
    rw [hf, hf, LinearMap.trace_comp_comm']
  have fp : ∀ S, S ≠ 0 → 0 < f S S := by
    intro S hS
    obtain ⟨-, t2, t3⟩ := skew_tr g h.s h.p S.1 (kskew S S.2)
    rw [hf]
    have : LinearMap.trace ℝ V (S.1 ∘ₗ S.1) ≠ 0 := fun h0 => hS (Subtype.ext (t3 h0))
    have := lt_of_le_of_ne t2 this
    linarith
  have fC : ∀ S T, f (C S) T = -f S (C T) := by
    intro S T
    have c1 : (C S : V →ₗ[ℝ] V) = M ∘ₗ S.1 - S.1 ∘ₗ M := rfl
    have c2 : (C T : V →ₗ[ℝ] V) = M ∘ₗ T.1 - T.1 ∘ₗ M := rfl
    rw [hf, hf, c1, c2, LinearMap.sub_comp, LinearMap.comp_sub, map_sub, map_sub,
      LinearMap.comp_assoc, LinearMap.comp_assoc,
      LinearMap.trace_comp_comm' (S.1 ∘ₗ T.1) M, LinearMap.comp_assoc]
    ring
  have tC := (skew_tr f fs fp C fC).2.1
  have hMs : ∀ x y, g (M x) y = -g x (M y) := by
    intro x y
    simp only [hMz, map_neg, LinearMap.neg_apply, h.a2 u v x y]
  obtain ⟨-, m2, m3⟩ := skew_tr g h.s h.p M hMs
  have g1 : g v (M u) = g (R u v v) u := by
    rw [hMz, map_neg, h.a2 u v v u]
  have g2 : g u (M v) = -g (R u v v) u := by
    rw [hMz, map_neg, h.s]
  rw [g1, g2] at key
  refine ⟨by linarith, fun h0 => ?_⟩
  have : M = 0 := m3 (by linarith)
  have h1 : -(R u v) = 0 := this
  exact neg_eq_zero.1 h1

/-- A vanishing curvature operator on an orthonormal pair contradicts the constant spectrum. -/
lemma Dat.rank (h : Dat R g) {P : Polynomial ℝ} (hP : P ≠ 0)
    (hroot : ∀ z, g z z = 1 → ∀ (t : ℝ) (w : V), w ≠ 0 → R w z z = t • w → P.IsRoot t)
    {x y : V} (hx : g x x = 1) (hy : g y y = 1) (hxy : g x y = 0) (h0 : R x y = 0) :
    (R.flip x).flip x = 0 := by
  by_contra hJ
  let J : V →ₗ[ℝ] V := (R.flip x).flip x
  have hJs : ∀ a b, g (J a) b = g a (J b) := fun a b => h.adj a x x b
  obtain ⟨t, w0, ht, hw0, hw0'⟩ := (symm_eig g h.s h.p J hJs).2 hJ
  have sw : ∀ w, R w y x = R w x y := by
    intro w
    have := h.a3 w x y
    rw [h0, LinearMap.zero_apply, h.a1 y w x] at this
    have e : R w x y - R w y x = 0 := by
      rw [← this]
      abel
    exact (sub_eq_zero.1 e).symm
  have mv : ∀ w z, R (R w x y) x z = R (R w x x) y z := by
    intro w z
    have := h.a4 w x x y z
    rw [h0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, h.a1 x (R w x y) z] at this
    have e : R (R w x x) y z - R (R w x y) x z = 0 := by
      rw [sub_eq_add_neg]
      simpa using this.symm
    exact (sub_eq_zero.1 e).symm
  let W : Submodule ℝ V := LinearMap.ker (J - t • LinearMap.id)
  have hW : ∀ w, w ∈ W ↔ R w x x = t • w := by
    intro w
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    rfl
  let B : V →ₗ[ℝ] V := (R.flip x).flip y
  have hB : ∀ w, B w = R w x y := fun w => rfl
  have hBW : ∀ w ∈ W, B w ∈ W := by
    intro w hw
    rw [hW] at hw ⊢
    rw [hB, mv, hw, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, sw]
  let gW : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := g.compl₁₂ W.subtype W.subtype
  have hgW : ∀ a b : W, gW a b = g a b := fun a b => rfl
  obtain ⟨b, w1, hw1, hbw⟩ := (symm_eig gW (fun a b => h.s a b)
    (fun a ha => h.p a fun h1 => ha (Subtype.ext h1)) (B.restrict hBW) (fun a b => by
      change g (R a x y) b = g a (R b x y)
      rw [h.adj, sw])).1 ⟨w0, (hW w0).2 hw0'⟩ (fun h1 => hw0 (congrArg Subtype.val h1))
  set w : V := w1.1 with hwdef
  have hwn : w ≠ 0 := fun h1 => hw1 (Subtype.ext h1)
  have r1 : R w x x = t • w := (hW w).1 w1.2
  have r2 : R w x y = b • w := congrArg Subtype.val hbw
  have r3 : R w y y = (b ^ 2 / t) • w := by
    have e := mv w y
    rw [r1, r2, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, r2, smul_smul] at e
    have : R w y y = t⁻¹ • (t • R w y y) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [this, ← e, smul_smul]
    congr 1
    field_simp
  let q : ℝ → ℝ := fun s => (Real.cos s * t + Real.sin s * b) ^ 2 / t
  have hq : ∀ s, P.IsRoot (q s) := by
    intro s
    have hcs := Real.sin_sq_add_cos_sq s
    refine hroot (Real.cos s • x + Real.sin s • y) ?_ _ w hwn ?_
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hx, hy,
        hxy, h.s y x]
      linarith
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, r1, r2, r3, sw,
        smul_smul, ← add_smul]
      congr 1
      simp only [q]
      field_simp
      try ring
  have hqc : Continuous q := by
    simp only [q]
    fun_prop
  have hinf : (Set.range q).Infinite := by
    refine (isPreconnected_range hqc).infinite_of_nontrivial ?_
    obtain ⟨s, hs⟩ : (0 : ℝ) ∈ Set.range fun s => Real.cos s * t + Real.sin s * b := by
      rcases le_total 0 t with h1 | h1
      · exact mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨Real.pi, by simpa using h1⟩
          ⟨0, by simpa using h1⟩
      · exact mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨0, by simpa using h1⟩
          ⟨Real.pi, by simpa using h1⟩
    refine ⟨q s, ⟨s, rfl⟩, q 0, ⟨0, rfl⟩, ?_⟩
    have hs' : Real.cos s * t + Real.sin s * b = 0 := hs
    simp only [q, hs', Real.cos_zero, Real.sin_zero]
    intro h1
    apply ht
    field_simp at h1
    simpa using h1.symm
  refine hinf ((Polynomial.finite_setOf_isRoot hP).subset ?_)
  rintro _ ⟨s, rfl⟩
  exact hq s

theorem Dat.sign (h : Dat R g) {P : Polynomial ℝ} (hP : P ≠ 0) {r : ℝ}
    (hr1 : ∀ x, g x x = 1 → LinearMap.trace ℝ V ((R.flip x).flip x) = r)
    (hroot : ∀ z, g z z = 1 → ∀ (t : ℝ) (w : V), w ≠ 0 → R w z z = t • w → P.IsRoot t) :
    (r = 0 → ∀ u v, R u v = 0) ∧ (r ≠ 0 → ∀ u v,
      (∀ c d : ℝ, c • u + d • v = 0 → c = 0 ∧ d = 0) → 0 < r * g (R u v v) u) := by
  have unit : ∀ x, x ≠ 0 → ∃ c : ℝ, c ≠ 0 ∧ g (c • x) (c • x) = 1 ∧ c * c * g x x = 1 := by
    intro x hx
    have hp := h.p x hx
    have e : (Real.sqrt (g x x))⁻¹ * (Real.sqrt (g x x))⁻¹ * g x x = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hp.le]
      exact inv_mul_cancel₀ hp.ne'
    refine ⟨(Real.sqrt (g x x))⁻¹, inv_ne_zero (Real.sqrt_ne_zero'.2 hp), ?_, e⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc]
    exact e
  have hr : ∀ x, LinearMap.trace ℝ V ((R.flip x).flip x) = r * g x x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp
    · obtain ⟨c, hc, h1, h2⟩ := unit x hx
      have h3 := hr1 _ h1
      have h4 : (R.flip (c • x)).flip (c • x) = (c * c) • (R.flip x).flip x := by
        ext w
        simp only [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, smul_smul]
      rw [h4, map_smul, smul_eq_mul] at h3
      have h5 : c * c ≠ 0 := mul_ne_zero hc hc
      apply mul_left_cancel₀ h5
      rw [h3]
      linear_combination (-r) * h2
  refine ⟨fun h0 u v => (h.killing hr u v).2 (by rw [h0, zero_mul]), fun h0 u v huv => ?_⟩
  obtain ⟨k1, k2⟩ := h.killing hr u v
  refine lt_of_le_of_ne k1 fun h1 => h0 ?_
  have hR := k2 h1.symm
  have hu : u ≠ 0 := by
    intro hu
    have := huv 1 0 (by simp [hu])
    exact one_ne_zero this.1
  let y : V := g u u • v - g u v • u
  have hy : y ≠ 0 := by
    intro hy
    have := huv (-g u v) (g u u) (by
      rw [← hy]
      simp only [y, neg_smul]
      abel)
    exact (h.p u hu).ne' this.2
  have huy : g u y = 0 := by
    simp only [y, map_sub, map_smul, smul_eq_mul]
    ring
  obtain ⟨c, hc, c1, -⟩ := unit u hu
  obtain ⟨d, hd, d1, -⟩ := unit y hy
  have huu : R u u = 0 := by
    ext w
    have := h.a1 u u w
    have h2 : (2 : ℝ) • R u u w = 0 := by
      rw [two_smul]
      nth_rewrite 1 [this]
      exact neg_add_cancel _
    simpa using h2
  have hz := h.rank hP hroot c1 d1 (by
    simp only [map_smul, LinearMap.smul_apply, huy, smul_zero]) (by
    simp only [y, map_smul, LinearMap.smul_apply, map_sub, hR, huu, smul_zero, sub_zero])
  have := hr1 _ c1
  rw [hz, map_zero] at this
  exact this.symm

end Abstract

section Act

variable {n : ℕ}

/-- The derivation action of a matrix on tensors with one upper and three lower indices. -/
def act (A : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (a i j k : Fin n) : ℝ :=
  ∑ b, A a b * T b i j k - ∑ b, A b i * T a b j k - ∑ b, A b j * T a i b k -
    ∑ b, A b k * T a i j b

lemma cr (f q : Fin n → ℝ) (H : Fin n → Fin n → ℝ) :
    ∑ b, f b * ∑ c, q c * H b c = ∑ c, q c * ∑ b, f b * H b c := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma ss0 (A B : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) (q : Fin n → ℝ) :
    ∑ b, A a b * ∑ c, B b c * q c = ∑ c, (A * B) a c * q c := by
  simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma ss1 (A B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (q : Fin n → ℝ) :
    ∑ b, A b i * ∑ c, B c b * q c = ∑ c, (B * A) c i * q c := by
  simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma act_comm (A B : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (a i j k : Fin n) : act A (act B T) a i j k - act B (act A T) a i j k =
      act (A * B - B * A) T a i j k := by
  simp only [act, mul_sub, Finset.sum_sub_distrib, Matrix.sub_apply, sub_mul]
  rw [ss0 A B a, ss0 B A a, ss1 A B i, ss1 B A i, ss1 A B j, ss1 B A j, ss1 A B k, ss1 B A k]
  rw [cr (fun b => A a b) (fun c => B c i) (fun b c => T b c j k),
    cr (fun b => A a b) (fun c => B c j) (fun b c => T b i c k),
    cr (fun b => A a b) (fun c => B c k) (fun b c => T b i j c),
    cr (fun b => A b i) (fun c => B a c) (fun b c => T c b j k),
    cr (fun b => A b i) (fun c => B c j) (fun b c => T a b c k),
    cr (fun b => A b i) (fun c => B c k) (fun b c => T a b j c),
    cr (fun b => A b j) (fun c => B a c) (fun b c => T c i b k),
    cr (fun b => A b j) (fun c => B c i) (fun b c => T a c b k),
    cr (fun b => A b j) (fun c => B c k) (fun b c => T a i b c),
    cr (fun b => A b k) (fun c => B a c) (fun b c => T c i j b),
    cr (fun b => A b k) (fun c => B c i) (fun b c => T a c j b),
    cr (fun b => A b k) (fun c => B c j) (fun b c => T a i c b)]
  ring

lemma act_neg (A : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (a i j k : Fin n) : act A (fun a i j k => -T a i j k) a i j k = -act A T a i j k := by
  simp only [act, mul_neg, Finset.sum_neg_distrib]
  ring

lemma act_add_sub (A B C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (a i j k : Fin n) : act (A - B + C) T a i j k =
      act A T a i j k - act B T a i j k + act C T a i j k := by
  simp only [act, Matrix.add_apply, Matrix.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

variable {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)}

lemma cd_comb {a b c d : Model n → ℝ} {x : Model n} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x)
    (l : Fin n) : coordinateDerivative l (fun y => -(a y - b y - c y - d y)) x =
      -(coordinateDerivative l a x - coordinateDerivative l b x - coordinateDerivative l c x -
        coordinateDerivative l d x) := by
  unfold coordinateDerivative
  have h' : fderiv ℝ (fun y => -(a y - b y - c y - d y)) x = _ :=
    (((ha.hasFDerivAt.sub hb.hasFDerivAt).sub hc.hasFDerivAt).sub hd.hasFDerivAt).neg.fderiv
  rw [h']
  simp

/-- The Ricci identity for parallel curvature. -/
lemma ricci_id (h : IsOpen U ∧ (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G x i j) U) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)
    (hcov : ∀ y ∈ U, ∀ a l i j k, covariantCurvature G y a l i j k = 0) {x : Model n} (hx : x ∈ U)
    (l m a i j k : Fin n) :
    act (Matrix.of fun a b => curvature G x a l m b) (curvature G x) a i j k = 0 := by
  have hop := h.1
  have cs : ∀ a i j k, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => curvature G y a i j k) U := by
    intro a i j k
    unfold curvature
    refine ((cd_smooth hop (loc_chr_smooth h a j k) i).sub
      (cd_smooth hop (loc_chr_smooth h a i k) j)).add (ContDiffOn.sum fun b _ => ?_)
    exact ((loc_chr_smooth h a i b).mul (loc_chr_smooth h b j k)).sub
      ((loc_chr_smooth h a j b).mul (loc_chr_smooth h b i k))
  let Γ : Fin n → Model n → Matrix (Fin n) (Fin n) ℝ := fun l y =>
    Matrix.of fun a b => christoffel G y a l b
  have hd : ∀ l, ∀ y ∈ U, ∀ a i j k, coordinateDerivative l (fun z => curvature G z a i j k) y =
      -act (Γ l y) (curvature G y) a i j k := by
    intro l y hy a i j k
    have := hcov y hy a l i j k
    unfold covariantCurvature at this
    simp only [Finset.sum_sub_distrib] at this
    simp only [act, Γ, Matrix.of_apply]
    linarith
  have dT : ∀ a i j k, DifferentiableAt ℝ (fun y => curvature G y a i j k) x :=
    fun a i j k => cd_diff hop (cs a i j k) hx
  have dC : ∀ a b c, DifferentiableAt ℝ (fun y => christoffel G y a b c) x :=
    fun a b c => cd_diff hop (loc_chr_smooth h a b c) hx
  have second : ∀ l m, coordinateDerivative m
      (fun y => coordinateDerivative l (fun z => curvature G z a i j k) y) x =
      -act (Matrix.of fun a b => coordinateDerivative m (fun y => christoffel G y a l b) x)
        (curvature G x) a i j k + act (Γ l x) (act (Γ m x) (curvature G x)) a i j k := by
    intro l m
    rw [cd_congr hop (fun y hy => hd l y hy a i j k) hx m]
    have e := cd_comb (l := m)
      (a := fun y => ∑ b, christoffel G y a l b * curvature G y b i j k)
      (b := fun y => ∑ b, christoffel G y b l i * curvature G y a b j k)
      (c := fun y => ∑ b, christoffel G y b l j * curvature G y a i b k)
      (d := fun y => ∑ b, christoffel G y b l k * curvature G y a i j b)
      (DifferentiableAt.fun_sum fun b _ => (dC a l b).fun_mul (dT b i j k))
      (DifferentiableAt.fun_sum fun b _ => (dC b l i).fun_mul (dT a b j k))
      (DifferentiableAt.fun_sum fun b _ => (dC b l j).fun_mul (dT a i b k))
      (DifferentiableAt.fun_sum fun b _ => (dC b l k).fun_mul (dT a i j b))
    refine Eq.trans e ?_
    rw [cd_sum_mul (a := fun b y => christoffel G y a l b) (b := fun b y => curvature G y b i j k)
        (fun b => dC a l b) (fun b => dT b i j k),
      cd_sum_mul (a := fun b y => christoffel G y b l i) (b := fun b y => curvature G y a b j k)
        (fun b => dC b l i) (fun b => dT a b j k),
      cd_sum_mul (a := fun b y => christoffel G y b l j) (b := fun b y => curvature G y a i b k)
        (fun b => dC b l j) (fun b => dT a i b k),
      cd_sum_mul (a := fun b y => christoffel G y b l k) (b := fun b y => curvature G y a i j b)
        (fun b => dC b l k) (fun b => dT a i j b)]
    simp only [hd m x hx, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
    conv_rhs => rw [act, act]
    simp only [Matrix.of_apply, Γ]
    ring
  have comm := cd_comm hop (cs a i j k) hx l m
  rw [second l m, second m l] at comm
  have ac := act_comm (Γ l x) (Γ m x) (curvature G x) a i j k
  have hM : (Matrix.of fun a b => curvature G x a l m b) =
      (Matrix.of fun a b => coordinateDerivative l (fun y => christoffel G y a m b) x) -
      (Matrix.of fun a b => coordinateDerivative m (fun y => christoffel G y a l b) x) +
      (Γ l x * Γ m x - Γ m x * Γ l x) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Γ,
      curvature, Finset.sum_sub_distrib]
  rw [hM, act_add_sub]
  linarith

end Act

section Chart

variable {n : ℕ}

lemma van {W : Type*} [AddCommGroup W] [Module ℝ W] (f : (Fin n → ℝ) → W)
    (ha : ∀ x y, f (x + y) = f x + f y) (hs : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (h0 : ∀ i, f (Pi.single i 1) = 0) (u : Fin n → ℝ) : f u = 0 := by
  let F : (Fin n → ℝ) →ₗ[ℝ] W := { toFun := f, map_add' := ha, map_smul' := hs }
  have : F = 0 := (Pi.basisFun ℝ (Fin n)).ext fun i => by simpa [F] using h0 i
  exact congrArg (fun L : (Fin n → ℝ) →ₗ[ℝ] W => L u) this

/-- The curvature operator as a trilinear map. -/
noncomputable def Rm (T : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v => ∑ l, ∑ m, (u l * v m) • Matrix.toLin' (Matrix.of fun a k => T a l m k))
    (fun u u' v => by simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib])
    (fun c u v => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul, Finset.smul_sum])
    (fun u v v' => by simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib])
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by
        congr 1
        ring)

lemma Rm_apply (T : Fin n → Fin n → Fin n → Fin n → ℝ) (u v w : Fin n → ℝ) (a : Fin n) :
    Rm T u v w a = ∑ l, ∑ m, ∑ k, u l * v m * w k * T a l m k := by
  simp only [Rm, LinearMap.mk₂_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun k _ => by ring

lemma Rm_basis (T : Fin n → Fin n → Fin n → Fin n → ℝ) (l m k : Fin n) :
    Rm T (Pi.single l 1) (Pi.single m 1) (Pi.single k 1) = fun a => T a l m k := by
  funext a
  rw [Rm_apply]
  simp [Pi.single_apply]

lemma Rm_b3 (T : Fin n → Fin n → Fin n → Fin n → ℝ) (l m : Fin n) (w : Fin n → ℝ) (a : Fin n) :
    Rm T (Pi.single l 1) (Pi.single m 1) w a = ∑ b, w b * T a l m b := by
  rw [Rm_apply]
  simp [Pi.single_apply]

lemma Rm_b1 (T : Fin n → Fin n → Fin n → Fin n → ℝ) (m k : Fin n) (w : Fin n → ℝ) (a : Fin n) :
    Rm T w (Pi.single m 1) (Pi.single k 1) a = ∑ b, w b * T a b m k := by
  rw [Rm_apply]
  simp [Pi.single_apply]

lemma Rm_b2 (T : Fin n → Fin n → Fin n → Fin n → ℝ) (l k : Fin n) (w : Fin n → ℝ) (a : Fin n) :
    Rm T (Pi.single l 1) w (Pi.single k 1) a = ∑ b, w b * T a l b k := by
  rw [Rm_apply]
  simp [Pi.single_apply]

/-- The metric as a bilinear map. -/
noncomputable def gm (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ∑ i, ∑ j, u i * v j * A i j)
    (fun u u' v => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun u v v' => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring)

lemma gm_apply (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    gm A u v = ∑ i, ∑ j, u i * v j * A i j := rfl

variable {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)}

lemma dat_of (h : IsOpen U ∧ (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G x i j) U) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)
    (hcov : ∀ y ∈ U, ∀ a l i j k, covariantCurvature G y a l i j k = 0) {x : Model n}
    (hx : x ∈ U) : Dat (Rm (curvature G x)) (gm (G x)) where
  s := by
    intro u v
    rw [gm_apply, gm_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [h.2.2.1 x j i]
      ring
  p := fun u hu => h.2.2.2 x hx u hu
  a1 := by
    intro u v w
    funext a
    rw [Pi.neg_apply, Rm_apply, Rm_apply, Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by
        rw [curv_anti x a j i k]
        ring
  a2 := by
    intro u v w z
    rw [eq_neg_iff_add_eq_zero]
    refine van (fun u => gm (G x) (Rm (curvature G x) u v w) z +
      gm (G x) w (Rm (curvature G x) u v z))
      (fun a b => by simp only [map_add, LinearMap.add_apply]; ring)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add]) (fun l => ?_) u
    refine van (fun v => gm (G x) (Rm (curvature G x) _ v w) z +
      gm (G x) w (Rm (curvature G x) _ v z))
      (fun a b => by simp only [map_add, LinearMap.add_apply]; ring)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add]) (fun i => ?_) v
    refine van (fun w => gm (G x) (Rm (curvature G x) _ _ w) z +
      gm (G x) w (Rm (curvature G x) _ _ z))
      (fun a b => by simp only [map_add, LinearMap.add_apply]; ring)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add]) (fun j => ?_) w
    refine van (fun z => gm (G x) (Rm (curvature G x) _ _ _) z +
      gm (G x) _ (Rm (curvature G x) _ _ z))
      (fun a b => by simp only [map_add, LinearMap.add_apply]; ring)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add]) (fun k => ?_) z
    simp only [Rm_basis, gm_apply]
    have e := loc_skew h hx l i j k
    rw [← e]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp [Pi.single_apply, mul_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Pi.single_apply, mul_comm, h.2.2.1 x j a]
  a3 := by
    intro u v w
    refine van (fun u => Rm (curvature G x) u v w + Rm (curvature G x) v w u +
      Rm (curvature G x) w u v)
      (fun a b => by simp only [map_add, LinearMap.add_apply]; abel)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add]) (fun i => ?_) u
    refine van (fun v => Rm (curvature G x) _ v w + Rm (curvature G x) v w _ +
      Rm (curvature G x) w _ v)
      (fun a b => by simp only [map_add, LinearMap.add_apply]; abel)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add]) (fun j => ?_) v
    refine van (fun w => Rm (curvature G x) _ _ w + Rm (curvature G x) _ w _ +
      Rm (curvature G x) w _ _)
      (fun a b => by simp only [map_add, LinearMap.add_apply]; abel)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add]) (fun k => ?_) w
    simp only [Rm_basis]
    funext a
    exact loc_bianchi h hx a i j k
  a4 := by
    intro u v p q r
    rw [← sub_eq_zero]
    refine van (fun u => Rm (curvature G x) u v (Rm (curvature G x) p q r) -
      (Rm (curvature G x) (Rm (curvature G x) u v p) q r +
        Rm (curvature G x) p (Rm (curvature G x) u v q) r +
        Rm (curvature G x) p q (Rm (curvature G x) u v r)))
      (fun a b => by simp only [map_add, LinearMap.add_apply]; abel)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
      (fun l => ?_) u
    refine van (fun v => Rm (curvature G x) _ v (Rm (curvature G x) p q r) -
      (Rm (curvature G x) (Rm (curvature G x) _ v p) q r +
        Rm (curvature G x) p (Rm (curvature G x) _ v q) r +
        Rm (curvature G x) p q (Rm (curvature G x) _ v r)))
      (fun a b => by simp only [map_add, LinearMap.add_apply]; abel)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
      (fun m => ?_) v
    refine van (fun p => Rm (curvature G x) _ _ (Rm (curvature G x) p q r) -
      (Rm (curvature G x) (Rm (curvature G x) _ _ p) q r +
        Rm (curvature G x) p (Rm (curvature G x) _ _ q) r +
        Rm (curvature G x) p q (Rm (curvature G x) _ _ r)))
      (fun a b => by simp only [map_add, LinearMap.add_apply]; abel)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
      (fun i => ?_) p
    refine van (fun q => Rm (curvature G x) _ _ (Rm (curvature G x) _ q r) -
      (Rm (curvature G x) (Rm (curvature G x) _ _ _) q r +
        Rm (curvature G x) _ (Rm (curvature G x) _ _ q) r +
        Rm (curvature G x) _ q (Rm (curvature G x) _ _ r)))
      (fun a b => by simp only [map_add, LinearMap.add_apply]; abel)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
      (fun j => ?_) q
    refine van (fun r => Rm (curvature G x) _ _ (Rm (curvature G x) _ _ r) -
      (Rm (curvature G x) (Rm (curvature G x) _ _ _) _ r +
        Rm (curvature G x) _ (Rm (curvature G x) _ _ _) r +
        Rm (curvature G x) _ _ (Rm (curvature G x) _ _ r)))
      (fun a b => by simp only [map_add, LinearMap.add_apply]; abel)
      (fun c a => by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
      (fun k => ?_) r
    funext a
    simp only [Rm_basis, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Rm_b1, Rm_b2, Rm_b3]
    have e := ricci_id h hcov hx l m a i j k
    simp only [act, Matrix.of_apply] at e
    simp only [mul_comm (curvature G x _ i j k)]
    linarith

lemma jac_lin (x z : Model n) : ((Rm (curvature G x)).flip z.ofLp).flip z.ofLp =
    Matrix.toLin' (jacobi G x z) := by
  refine LinearMap.ext fun w => funext fun a => ?_
  rw [LinearMap.flip_apply, LinearMap.flip_apply, Rm_apply, Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, jacobi, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

lemma sect_eq (hs : ∀ x i j, G x i j = G x j i) (x u v : Model n) : sectionalNumerator G x u v =
    gm (G x) (Rm (curvature G x) u.ofLp v.ofLp v.ofLp) u.ofLp := by
  rw [gm_apply]
  simp only [Rm_apply, sectionalNumerator, Finset.sum_mul]
  have e : ∀ a b, ∑ i, ∑ j, ∑ k, u i * v j * v k * curvature G x a i j k * u b * G x a b =
      ∑ i, ∑ j, ∑ k, u i * v j * v k * u b * G x a b * curvature G x a i j k := fun a b =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  symm
  have s1 : ∀ F : Fin n → Fin n → Fin n → Fin n → ℝ,
      ∑ b, ∑ i, ∑ j, ∑ k, F b i j k = ∑ i, ∑ j, ∑ k, ∑ b, F b i j k := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a _ => s1 (fun b i j k =>
    u i * v j * v k * u b * G x a b * curvature G x a i j k)).trans ?_
  exact s1 (fun a i j k => ∑ b, u i * v j * v k * u b * G x a b * curvature G x a i j k)

end Chart

open scoped Manifold in
theorem gen (n : ℕ) (hn : 4 ≤ n) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) (⊤ : ℕ∞) M] (g : SmoothMetric n M) (hO : IsOsserman g) (hnf : ¬ IsFlat g)
    (hcov : ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ a l i j k : Fin n,
        covariantCurvature (chartMetric g p) x a l i j k = 0) :
    SectionalSign g (fun s => 0 < s) ∨ SectionalSign g (fun s => s < 0) := by
  obtain ⟨P, hP⟩ := hO
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have P0 : P ≠ 0 := by
    obtain ⟨p⟩ := (inferInstance : Nonempty M)
    have hx := mem_chart_target (Model n) p
    obtain ⟨u, hu⟩ := exists_unit (by omega) (chartMetric_pos g p hx)
    rw [← hP p _ hx u hu]
    exact (Matrix.charpoly_monic _).ne_zero
  have key := fun (p : M) (x : Model n) (hx : x ∈ (chartAt (Model n) p).target) =>
    (dat_of (loc_chart g p) (hcov p) hx).sign P0 (r := -P.coeff (n - 1))
      (fun z hz => by
        have h1 := hP p x hx (WithLp.toLp 2 z) hz
        have h2 := jac_lin (G := chartMetric g p) x (WithLp.toLp 2 z)
        change LinearMap.trace ℝ _ (((Rm (curvature (chartMetric g p) x)).flip
          (WithLp.toLp 2 z).ofLp).flip (WithLp.toLp 2 z).ofLp) = _
        rw [h2, Matrix.trace_toLin'_eq, Matrix.trace_eq_neg_charpoly_coeff, h1, Fintype.card_fin])
      (fun z hz t w hw hzw => by
        have h1 := hP p x hx (WithLp.toLp 2 z) hz
        have h2 := jac_lin (G := chartMetric g p) x (WithLp.toLp 2 z)
        have h3 : (jacobi (chartMetric g p) x (WithLp.toLp 2 z)).mulVec w = t • w := by
          rw [← Matrix.toLin'_apply, ← h2]
          exact hzw
        rw [Polynomial.IsRoot, ← h1, Matrix.eval_charpoly]
        refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, ?_⟩
        rw [Matrix.sub_mulVec, h3]
        funext i
        simp [Matrix.mulVec_diagonal])
  rcases lt_trichotomy (-P.coeff (n - 1)) 0 with hneg | h0 | hpos
  · right
    intro p x hx u v huv
    have h := (key p x hx).2 hneg.ne u.ofLp v.ofLp (fun c d hcd =>
      LinearIndependent.pair_iff.1 huv c d (WithLp.ofLp_injective 2 hcd))
    rw [sect_eq (loc_chart g p).2.2.1]
    exact neg_of_mul_pos_right h hneg.le
  · exact absurd (fun p x hx a i j k => by
      have h := (key p x hx).1 h0 (Pi.single i 1) (Pi.single j 1)
      have h1 := congrFun (Rm_basis (curvature (chartMetric g p) x) i j k) a
      rw [h] at h1
      exact h1.symm) hnf
  · left
    intro p x hx u v huv
    have h := (key p x hx).2 hpos.ne' u.ofLp v.ofLp (fun c d hcd =>
      LinearIndependent.pair_iff.1 huv c d (WithLp.ofLp_injective 2 hcd))
    rw [sect_eq (loc_chart g p).2.2.1]
    exact pos_of_mul_pos_right h hpos.le

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H4

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1.H4 := by
  intro M _ _ _ _ _ _ g hO hnf hcov
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H4.gen 16 (by norm_num) M g hO hnf hcov
