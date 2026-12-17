import OMAStatements.S_mo_378052
import Mathlib

open Finset Matrix Polynomial
open scoped BigOperators

namespace MO378052

open OMA.S_mo_378052

/-! ### Part 1: Moment-curve avoidance, `dotProduct` utilities, and lineality quotient -/

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1; ext x; by_cases hx : p x <;> simp [hx]

private def momentVec (n : ℕ) (s : ℝ) : Point n :=
  fun k => s ^ k.val

private lemma exists_dotProduct_ne_zero {n : ℕ} (U : Finset (Point n))
    (hU : ∀ u ∈ U, u ≠ 0) : ∃ ξ : Point n, ∀ u ∈ U, u ⬝ᵥ ξ ≠ 0 := by
  classical
  have hfin : ∀ u : Point n, u ≠ 0 → ({s : ℝ | u ⬝ᵥ momentVec n s = 0}).Finite := by
    intro u hu
    let p : Polynomial ℝ := ∑ k : Fin n, Polynomial.C (u k) * Polynomial.X ^ k.val
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hu
      funext k
      have hk := congrArg (fun q : Polynomial ℝ => q.coeff k.val) hp0
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hk
      rw [Finset.sum_eq_single k] at hk
      · simpa using hk
      · intro j _ hjk
        rw [if_neg (fun h => hjk (Fin.ext h.symm))]
      · intro h; exact absurd (Finset.mem_univ k) h
    have heval : ∀ s : ℝ, p.eval s = u ⬝ᵥ momentVec n s := by
      intro s
      simp [p, dotProduct, momentVec, Polynomial.eval_finsetSum]
    have hsub : {s : ℝ | u ⬝ᵥ momentVec n s = 0} ⊆ (p.roots.toFinset : Set ℝ) := by
      intro s hs
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
        Polynomial.IsRoot.def, heval s]
      exact hs
    exact (p.roots.toFinset.finite_toSet).subset hsub
  have hbad : (⋃ u ∈ (U : Set (Point n)), {s : ℝ | u ⬝ᵥ momentVec n s = 0}).Finite :=
    U.finite_toSet.biUnion fun u hu => hfin u (hU u hu)
  have hne : (⋃ u ∈ (U : Set (Point n)), {s : ℝ | u ⬝ᵥ momentVec n s = 0})ᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    rw [h] at hbad
    exact Set.infinite_univ hbad
  rcases hne with ⟨s, hs⟩
  refine ⟨momentVec n s, fun u hu h0 => hs ?_⟩
  exact Set.mem_biUnion hu h0

private lemma exists_generic_perturb {n : ℕ} (w₀ : Point n) {δ : ℝ} (hδ : 0 < δ)
    (U : Finset (Point n)) (hU : ∀ u ∈ U, u ≠ 0) :
    ∃ w : Point n, ‖w - w₀‖ < δ ∧ ∀ u ∈ U, w ⬝ᵥ u ≠ 0 := by
  classical
  rcases exists_dotProduct_ne_zero U hU with ⟨ξ, hξ⟩
  let bad : Finset ℝ := U.image fun u => -(w₀ ⬝ᵥ u) / (ξ ⬝ᵥ u)
  let eps : ℝ := δ / (‖ξ‖ + 1)
  have heps : 0 < eps := div_pos hδ (by positivity)
  have hinf : (Set.Ioo (0 : ℝ) eps).Infinite := Set.Ioo_infinite heps
  obtain ⟨t, ht_mem, ht_nbad⟩ := (hinf.sdiff bad.finite_toSet).nonempty
  refine ⟨w₀ + t • ξ, ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_mem.1.le]
    have h1 : ‖ξ‖ < ‖ξ‖ + 1 := lt_add_one ‖ξ‖
    calc t * ‖ξ‖ < eps * (‖ξ‖ + 1) := by
          nlinarith [ht_mem.1, ht_mem.2, norm_nonneg ξ]
      _ = δ := div_mul_cancel₀ δ (by positivity)
  · intro u hu heq
    have hξu : ξ ⬝ᵥ u ≠ 0 := by
      rw [dotProduct_comm]
      exact hξ u hu
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at heq
    have ht_eq : t = -(w₀ ⬝ᵥ u) / (ξ ⬝ᵥ u) := by
      field_simp [hξu]
      linarith
    exact ht_nbad (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, ht_eq.symm⟩))

private lemma dotProduct_eq_inner_euclid {n : ℕ} (x y : Point n) :
    x ⬝ᵥ y = @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma dotProduct_self_pos {n : ℕ} {x : Point n} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  rw [dotProduct_eq_inner_euclid]
  exact real_inner_self_pos.mpr (by
    intro h0
    apply hx
    exact congrArg WithLp.ofLp h0)

private lemma dotProduct_self_nonneg {n : ℕ} (x : Point n) : 0 ≤ x ⬝ᵥ x := by
  rw [dotProduct_eq_inner_euclid]
  exact real_inner_self_nonneg

private lemma norm_le_sqrt_dotProduct {n : ℕ} (x : Point n) :
    ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
  rw [dotProduct_eq_inner_euclid, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro k
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) k

private lemma abs_dotProduct_le_norm_mul {n : ℕ} (x y : Point n) :
    |x ⬝ᵥ y| ≤ (n : ℝ) * ‖x‖ * ‖y‖ := by
  calc |x ⬝ᵥ y| = |∑ k : Fin n, x k * y k| := rfl
    _ ≤ ∑ k : Fin n, |x k * y k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, ‖x‖ * ‖y‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm x k) (norm_le_pi_norm y k) (abs_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖x‖ * ‖y‖ := by simp [mul_assoc]

/-- Given a finite family `v : Fin m → Point d`, project onto the span `U = span(range v)` of
dimension `r = finrank ℝ U` via an orthonormal basis of `U`. -/
private lemma exists_lineality_proj {d m : ℕ} (v : Fin m → Point d) :
    ∃ (r : ℕ) (π : Point d →ₗ[ℝ] Point r) (ι : Point r →ₗ[ℝ] Point d) (v' : Fin m → Point r),
      r ≤ d ∧
      (∀ y : Point r, π (ι y) = y) ∧
      (∀ i x, v' i ⬝ᵥ π x = v i ⬝ᵥ x) ∧
      (∀ i y, v i ⬝ᵥ ι y = v' i ⬝ᵥ y) ∧
      (∀ i, ι (v' i) = v i) ∧
      (∀ u : Point r, (∀ i, v' i ⬝ᵥ u = 0) → u = 0) ∧
      (∀ (I : Finset (Fin m)),
        LinearIndependent ℝ (fun i : I => v i.val) ↔
          LinearIndependent ℝ (fun i : I => v' i.val)) := by
  classical
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun i : Fin m => WithLp.toLp 2 (v i))
  let r := Module.finrank ℝ U
  have hr_le : r ≤ d := by
    have h1 := Submodule.finrank_le U
    simpa [r, finrank_euclideanSpace_fin] using h1
  let b : OrthonormalBasis (Fin r) ℝ U := stdOrthonormalBasis ℝ U
  let π : Point d →ₗ[ℝ] Point r :=
    { toFun := fun x k => @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (b k : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 x)
      map_add' := fun x y => by
        funext k
        change @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (b k) (WithLp.toLp 2 x + WithLp.toLp 2 y) = _
        rw [inner_add_right]; rfl
      map_smul' := fun a x => by
        funext k
        change @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (b k) (a • WithLp.toLp 2 x) = _
        rw [inner_smul_right]; rfl }
  let ι : Point r →ₗ[ℝ] Point d :=
    { toFun := fun y => WithLp.ofLp (∑ k : Fin r, y k • (b k : EuclideanSpace ℝ (Fin d)))
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rfl
      map_smul' := fun a y => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        rfl }
  let v' : Fin m → Point r := fun i => π (v i)
  have hπι : ∀ y : Point r, π (ι y) = y := by
    intro y
    funext k
    change @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (b k)
      (∑ j : Fin r, y j • (b j : EuclideanSpace ℝ (Fin d))) = y k
    rw [inner_sum]
    simp_rw [inner_smul_right]
    have horth : ∀ j : Fin r,
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (b k) (b j) = if k = j then 1 else 0 := fun j => by
      have hsub : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (b k) (b j) =
          @inner ℝ U _ (b k) (b j) := rfl
      rw [hsub, orthonormal_iff_ite.mp b.orthonormal k j]
    simp_rw [horth]
    simp
  have hιv' : ∀ i : Fin m, ι (v' i) = v i := by
    intro i
    have hmem : WithLp.toLp 2 (v i) ∈ U := Submodule.subset_span ⟨i, rfl⟩
    have hsum := b.sum_repr ⟨WithLp.toLp 2 (v i), hmem⟩
    have hval := congrArg (fun z : U => WithLp.ofLp (z : EuclideanSpace ℝ (Fin d))) hsum
    simpa [ι, v', π, b.repr_apply_apply] using hval
  have hdot1 : ∀ i x, v' i ⬝ᵥ π x = v i ⬝ᵥ x := by
    intro i x
    have hmem : WithLp.toLp 2 (v i) ∈ U := Submodule.subset_span ⟨i, rfl⟩
    have hrep := b.sum_repr ⟨WithLp.toLp 2 (v i), hmem⟩
    have hval : (∑ k : Fin r, v' i k • (b k : EuclideanSpace ℝ (Fin d))) = WithLp.toLp 2 (v i) := by
      have := congrArg (fun z : U => (z : EuclideanSpace ℝ (Fin d))) hrep
      simpa [v', π, b.repr_apply_apply] using this
    rw [dotProduct_eq_inner_euclid (v i) x, ← hval, sum_inner]
    simp_rw [inner_smul_left, RCLike.conj_to_real]
    rfl
  have hdot2 : ∀ i y, v i ⬝ᵥ ι y = v' i ⬝ᵥ y := by
    intro i y
    rw [← hdot1 i (ι y), hπι y]
  have hfull : ∀ u : Point r, (∀ i, v' i ⬝ᵥ u = 0) → u = 0 := by
    intro u hu
    have hmem : WithLp.toLp 2 (ι u) ∈ U := by
      change (∑ k : Fin r, u k • (b k : EuclideanSpace ℝ (Fin d))) ∈ U
      exact Submodule.sum_mem U fun k _ => Submodule.smul_mem U _ (b k).2
    have horth : ∀ z ∈ U, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ z (WithLp.toLp 2 (ι u)) = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩
        rw [← dotProduct_eq_inner_euclid, hdot2, hu i]
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
    have h0 := horth (WithLp.toLp 2 (ι u)) hmem
    rw [inner_self_eq_zero] at h0
    have hι0 : ι u = 0 := congrArg WithLp.ofLp h0
    rw [← hπι u, hι0, map_zero]
  have hli : ∀ I : Finset (Fin m),
      LinearIndependent ℝ (fun i : I => v i.val) ↔
        LinearIndependent ℝ (fun i : I => v' i.val) := by
    intro I
    constructor
    · intro h
      rw [Fintype.linearIndependent_iff] at h ⊢
      intro g hg
      apply h g
      have h1 := congrArg ι hg
      simp only [map_sum, map_smul, map_zero, hιv'] at h1
      exact h1
    · intro h
      rw [Fintype.linearIndependent_iff] at h ⊢
      intro g hg
      apply h g
      have h1 := congrArg π hg
      simp only [map_sum, map_smul, map_zero] at h1
      exact h1
  exact ⟨r, π, ι, v', hr_le, hπι, hdot1, hdot2, hιv', hfull, hli⟩

private lemma span_eq_top_of_fullRank {r k : ℕ} (v : Fin k → Point r)
    (hfull : ∀ u : Point r, (∀ j, v j ⬝ᵥ u = 0) → u = 0) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  by_contra hnm
  let U_E : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
    Submodule.span ℝ (Set.range fun j : Fin k => WithLp.toLp 2 (v j))
  have hU_ne : U_E ≠ ⊤ := by
    intro htop
    apply hnm
    have hz_in : WithLp.toLp 2 z ∈ U_E := htop ▸ Submodule.mem_top
    have hmem : WithLp.ofLp (WithLp.toLp 2 z) ∈ Submodule.span ℝ (Set.range v) := by
      refine Submodule.span_induction
        (p := fun x _ => WithLp.ofLp x ∈ Submodule.span ℝ (Set.range v)) ?_ ?_ ?_ ?_ hz_in
      · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro a b _ hb; exact Submodule.smul_mem _ a hb
    exact hmem
  have horth_ne : U_Eᗮ ≠ ⊥ := fun hbot => hU_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hu0 : WithLp.ofLp u = 0 := hfull (WithLp.ofLp u) fun j => by
    rw [dotProduct_eq_inner_euclid]
    exact hu_mem (WithLp.toLp 2 (v j)) (Submodule.subset_span ⟨j, rfl⟩)
  exact hu_ne (by ext t; exact congrFun hu0 t)

/-! ### Part 2: Master Simple-Polyhedron Euler Lemma -/

private structure Polyhedron (n m : ℕ) where
  a : Fin m → Point n
  b : Fin m → ℝ

private def Polyhedron.inK {n m : ℕ} (P : Polyhedron n m) (x : Point n) : Prop :=
  ∀ i : Fin m, P.b i ≤ P.a i ⬝ᵥ x

private noncomputable def Polyhedron.zeroSet {n m : ℕ} (P : Polyhedron n m) (x : Point n) : Finset (Fin m) :=
  open Classical in Finset.univ.filter fun i => P.a i ⬝ᵥ x = P.b i

private def Polyhedron.Face {n m : ℕ} (P : Polyhedron n m) (Z : Finset (Fin m)) : Set (Point n) :=
  {x | (∀ i ∈ Z, P.a i ⬝ᵥ x = P.b i) ∧ (∀ i ∉ Z, P.b i < P.a i ⬝ᵥ x)}

private def Polyhedron.ClosedFace {n m : ℕ} (P : Polyhedron n m) (Z : Finset (Fin m)) : Set (Point n) :=
  {x | (∀ i ∈ Z, P.a i ⬝ᵥ x = P.b i) ∧ (∀ i ∉ Z, P.b i ≤ P.a i ⬝ᵥ x)}

private def Polyhedron.IsFace {n m : ℕ} (P : Polyhedron n m) (Z : Finset (Fin m)) : Prop :=
  (P.Face Z).Nonempty

private def Polyhedron.IsBddFace {n m : ℕ} (P : Polyhedron n m) (Z : Finset (Fin m)) : Prop :=
  P.IsFace Z ∧ Bornology.IsBounded (P.ClosedFace Z)

private def Polyhedron.IsVertex {n m : ℕ} (P : Polyhedron n m) (V : Finset (Fin m)) : Prop :=
  P.IsFace V ∧ V.card = n

private def Polyhedron.IsSimple {n m : ℕ} (P : Polyhedron n m) : Prop :=
  ∀ x : Point n, P.inK x → LinearIndependent ℝ (fun i : P.zeroSet x => P.a i.val)

private def Polyhedron.IsFullRank {n m : ℕ} (P : Polyhedron n m) : Prop :=
  ∀ u : Point n, (∀ i : Fin m, P.a i ⬝ᵥ u = 0) → u = 0

private def Polyhedron.IsRecPos {n m : ℕ} (P : Polyhedron n m) (w : Point n) : Prop :=
  ∀ u : Point n, u ≠ 0 → (∀ i : Fin m, 0 ≤ P.a i ⬝ᵥ u) → 0 < w ⬝ᵥ u

private lemma Polyhedron.recPos_sum {n m : ℕ} (P : Polyhedron n m) (hfull : P.IsFullRank) :
    P.IsRecPos (∑ i : Fin m, P.a i) := by
  intro u hu hge
  rw [sum_dotProduct]
  have hex : ∃ i : Fin m, P.a i ⬝ᵥ u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (hfull u hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hpos : 0 < P.a i₀ ⬝ᵥ u := lt_of_le_of_ne (hge i₀) (Ne.symm hi₀)
  exact Finset.sum_pos' (fun i _ => hge i) ⟨i₀, Finset.mem_univ i₀, hpos⟩

private lemma Polyhedron.isClosed_closedFace {n m : ℕ} (P : Polyhedron n m) (Z : Finset (Fin m)) :
    IsClosed (P.ClosedFace Z) := by
  have heq : P.ClosedFace Z =
      (⋂ i ∈ Z, {x : Point n | P.a i ⬝ᵥ x = P.b i}) ∩
        (⋂ i ∈ (Finset.univ \ Z), {x : Point n | P.b i ≤ P.a i ⬝ᵥ x}) := by
    ext x
    simp [Polyhedron.ClosedFace]
  rw [heq]
  have hcont : ∀ i : Fin m, Continuous (fun x : Point n => P.a i ⬝ᵥ x) := fun i => by
    unfold dotProduct
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)
  refine IsClosed.inter ?_ ?_
  · exact isClosed_biInter fun i _ => isClosed_eq (hcont i) continuous_const
  · exact isClosed_biInter fun i _ => isClosed_le continuous_const (hcont i)

private lemma Polyhedron.isCompact_sublevel {n m : ℕ} (P : Polyhedron n m) {w : Point n}
    (hw : P.IsRecPos w) (M : ℝ) :
    IsCompact {x : Point n | P.inK x ∧ w ⬝ᵥ x ≤ M} := by
  have hclosed : IsClosed {x : Point n | P.inK x ∧ w ⬝ᵥ x ≤ M} := by
    have hK : {x : Point n | P.inK x} = P.ClosedFace ∅ := by
      ext x; simp [Polyhedron.inK, Polyhedron.ClosedFace]
    have hw_cont : Continuous (fun x : Point n => w ⬝ᵥ x) := by
      unfold dotProduct
      exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)
    exact (hK ▸ P.isClosed_closedFace ∅).inter (isClosed_le hw_cont continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  by_contra hunb
  rw [Metric.isBounded_iff_subset_closedBall (0 : Point n)] at hunb
  push Not at hunb
  have hex : ∀ k : ℕ, ∃ x : Point n, P.inK x ∧ w ⬝ᵥ x ≤ M ∧ (k : ℝ) + 1 < ‖x‖ := by
    intro k
    obtain ⟨x, hx, hxball⟩ := Set.not_subset.mp (hunb ((k : ℝ) + 1))
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hxball
    exact ⟨x, hx.1, hx.2, hxball⟩
  choose x hxK hxw hxnorm using hex
  let u : ℕ → Point n := fun k => (‖x k‖)⁻¹ • x k
  have hu_sphere : ∀ k, u k ∈ Metric.sphere (0 : Point n) 1 := by
    intro k
    have hpos : 0 < ‖x k‖ := lt_trans (by positivity) (hxnorm k)
    simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
  have hcomp : IsCompact (Metric.sphere (0 : Point n) 1) := isCompact_sphere 0 1
  obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hu_sphere
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    simp [h0] at hu₀_mem
  have hinv_tend : Filter.Tendsto (fun k => (‖x (φ k)‖)⁻¹) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat)
    have h1 : (k : ℝ) + 1 < ‖x (φ k)‖ := by
      have hk : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      linarith [hxnorm (φ k)]
    rw [one_div]
    exact inv_anti₀ (by positivity) h1.le
  have hrec' : ∀ i : Fin m, 0 ≤ P.a i ⬝ᵥ u₀ := by
    intro i
    have hcont : Continuous (fun y : Point n => P.a i ⬝ᵥ y) := by
      unfold dotProduct
      exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)
    have h1 : Filter.Tendsto (fun k => P.a i ⬝ᵥ u (φ k)) Filter.atTop (nhds (P.a i ⬝ᵥ u₀)) :=
      (hcont.tendsto u₀).comp hφ_tend
    have h2 : Filter.Tendsto (fun k => (‖x (φ k)‖)⁻¹ * P.b i) Filter.atTop (nhds 0) := by
      simpa using hinv_tend.mul_const (P.b i)
    exact le_of_tendsto_of_tendsto h2 h1 (Filter.Eventually.of_forall fun k => by
      simp only [u, dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hxK (φ k) i) (by positivity))
  have hw_le : w ⬝ᵥ u₀ ≤ 0 := by
    have hcont : Continuous (fun y : Point n => w ⬝ᵥ y) := by
      unfold dotProduct
      exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)
    have h1 : Filter.Tendsto (fun k => w ⬝ᵥ u (φ k)) Filter.atTop (nhds (w ⬝ᵥ u₀)) :=
      (hcont.tendsto u₀).comp hφ_tend
    have h2 : Filter.Tendsto (fun k => (‖x (φ k)‖)⁻¹ * M) Filter.atTop (nhds 0) := by
      simpa using hinv_tend.mul_const M
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k => by
      simp only [u, dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hxw (φ k)) (by positivity))
  exact not_lt_of_ge hw_le (hw u₀ hu₀_ne hrec')

private lemma Polyhedron.exists_recPos_ball {n m : ℕ} (P : Polyhedron n m) {w₀ : Point n}
    (hw₀ : P.IsRecPos w₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Point n, ‖w - w₀‖ < δ → P.IsRecPos w := by
  let S : Set (Point n) := Metric.sphere (0 : Point n) 1 ∩ {u | ∀ i : Fin m, 0 ≤ P.a i ⬝ᵥ u}
  have hS_closed : IsClosed S := by
    refine IsClosed.inter (isCompact_sphere (0 : Point n) 1).isClosed ?_
    have heq : {u : Point n | ∀ i : Fin m, 0 ≤ P.a i ⬝ᵥ u} =
        ⋂ i : Fin m, {u : Point n | 0 ≤ P.a i ⬝ᵥ u} := by ext u; simp
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))
  have hS_comp : IsCompact S := (isCompact_sphere 0 1).of_isClosed_subset hS_closed Set.inter_subset_left
  by_cases hSne : S.Nonempty
  · have hw₀_cont : ContinuousOn (fun u : Point n => w₀ ⬝ᵥ u) S :=
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)).continuousOn
    obtain ⟨u_min, hu_min, hmin⟩ := hS_comp.exists_isMinOn hSne hw₀_cont
    have hu_ne : u_min ≠ 0 := by
      intro h0
      have := hu_min.1
      simp [h0] at this
    have hpos : 0 < w₀ ⬝ᵥ u_min := hw₀ u_min hu_ne hu_min.2
    let δ : ℝ := (w₀ ⬝ᵥ u_min) / ((n : ℝ) + 1)
    refine ⟨δ, div_pos hpos (by positivity), fun w hw u hu hrec => ?_⟩
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let u₁ : Point n := (‖u‖)⁻¹ • u
    have hu₁S : u₁ ∈ S := by
      refine ⟨?_, fun i => ?_⟩
      · simp [u₁, norm_smul, inv_mul_cancel₀ hunorm.ne']
      · simp only [u₁, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (by positivity) (hrec i)
    have hge : w₀ ⬝ᵥ u_min ≤ w₀ ⬝ᵥ u₁ := hmin hu₁S
    have hdiff : |(w - w₀) ⬝ᵥ u₁| ≤ (n : ℝ) * ‖w - w₀‖ * ‖u₁‖ := abs_dotProduct_le_norm_mul _ _
    have hu₁norm : ‖u₁‖ = 1 := by simp [u₁, norm_smul, inv_mul_cancel₀ hunorm.ne']
    rw [hu₁norm, mul_one] at hdiff
    have hlt : (n : ℝ) * ‖w - w₀‖ < w₀ ⬝ᵥ u_min := by
      have h1 : (n : ℝ) * ‖w - w₀‖ ≤ (n : ℝ) * δ :=
        mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg n)
      have h2 : (n : ℝ) * δ < ((n : ℝ) + 1) * δ := by
        nlinarith [div_pos hpos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
      have h3 : ((n : ℝ) + 1) * δ = w₀ ⬝ᵥ u_min := mul_div_cancel₀ _ (by positivity)
      linarith
    have hw_u₁ : 0 < w ⬝ᵥ u₁ := by
      have hsplit : w ⬝ᵥ u₁ = w₀ ⬝ᵥ u₁ + (w - w₀) ⬝ᵥ u₁ := by
        rw [← add_dotProduct, add_sub_cancel]
      have habs : -((w - w₀) ⬝ᵥ u₁) ≤ |(w - w₀) ⬝ᵥ u₁| := neg_le_abs _
      linarith
    have hscale : w ⬝ᵥ u = ‖u‖ * (w ⬝ᵥ u₁) := by
      simp only [u₁, dotProduct_smul, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hunorm.ne', one_mul]
    rw [hscale]
    exact mul_pos hunorm hw_u₁
  · refine ⟨1, zero_lt_one, fun w _ u hu hrec => ?_⟩
    exfalso
    apply hSne
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine ⟨(‖u‖)⁻¹ • u, ?_, fun i => ?_⟩
    · simp [norm_smul, inv_mul_cancel₀ hunorm.ne']
    · simp only [dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (by positivity) (hrec i)

/-- Dual basis vectors at a vertex `V` of a simple polyhedron `P`. -/
private lemma Polyhedron.exists_dualBasis {n m : ℕ} (P : Polyhedron n m) (hsimp : P.IsSimple)
    {V : Finset (Fin m)} (hV : P.IsVertex V) :
    ∃ (xV : Point n) (uV : V → Point n),
      P.Face V = {xV} ∧ P.ClosedFace V = {xV} ∧
      (∀ i j : V, P.a i.val ⬝ᵥ uV j = if i = j then 1 else 0) ∧
      (∀ j : V, uV j ≠ 0) ∧
      (∀ y : Point n, y - xV = ∑ j : V, (P.a j.val ⬝ᵥ y - P.b j.val) • uV j) := by
  classical
  rcases hV.1 with ⟨xV, hxV⟩
  have hxV_inK : P.inK xV := fun i => by
    by_cases hi : i ∈ V
    · exact (hxV.1 i hi).ge
    · exact (hxV.2 i hi).le
  have hZV : P.zeroSet xV = V := by
    ext i
    simp only [Polyhedron.zeroSet, mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ V
    · simp [hi, hxV.1 i hi]
    · simp [hi, ne_of_gt (hxV.2 i hi)]
  have hli : LinearIndependent ℝ (fun i : V => P.a i.val) := by
    have h0 := hsimp xV hxV_inK
    rw [← hZV]
    exact h0
  let eV : V ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hV.2])
  let M : Matrix V (Fin n) ℝ := fun i k => P.a i.val k
  have hM_inj : Function.Injective M.mulVec := by
    intro y₁ y₂ hEq
    have hdiff : M.mulVec (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
    have hli_rows : LinearIndependent ℝ (fun i : V => M i) := hli
    have hcard : Fintype.card V = Module.finrank ℝ (Point n) := by
      simp [hV.2]
    have hspan_top : Submodule.span ℝ (Set.range fun i : V => M i) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli_rows, hcard])
    have hzero : ∀ z : Point n, z ⬝ᵥ (y₁ - y₂) = 0 := by
      intro z
      have hz : z ∈ Submodule.span ℝ (Set.range fun i : V => M i) := hspan_top ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩
        exact congrFun hdiff i
      · simp
      · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
      · intro a b _ hb; rw [smul_dotProduct, hb, smul_zero]
    have hself := hzero (y₁ - y₂)
    have h0 : y₁ - y₂ = 0 := by
      by_contra hne
      exact ne_of_gt (dotProduct_self_pos hne) hself
    exact sub_eq_zero.mp h0
  -- Construct linear equivalence from `Point n` to `V → ℝ` via `M.mulVec`
  let L : Point n →ₗ[ℝ] (V → ℝ) := Matrix.mulVecLin M
  have hL_inj : Function.Injective L := hM_inj
  have hL_bij : Function.Bijective L := by
    have hfin : Module.finrank ℝ (Point n) = Module.finrank ℝ (V → ℝ) := by
      simp [hV.2]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj
      |> fun hsurj => ⟨hL_inj, hsurj⟩
  let eL : Point n ≃ₗ[ℝ] (V → ℝ) := LinearEquiv.ofBijective L hL_bij
  let uV : V → Point n := fun j => eL.symm (Pi.single j (1 : ℝ))
  have hdual : ∀ i j : V, P.a i.val ⬝ᵥ uV j = if i = j then 1 else 0 := by
    intro i j
    have h1 : L (uV j) = Pi.single j (1 : ℝ) := eL.apply_symm_apply _
    have h2 := congrFun h1 i
    dsimp only [L] at h2
    rw [Matrix.mulVecLin_apply, Matrix.mulVec] at h2
    simpa [M, Pi.single_apply] using h2
  have huV_ne : ∀ j : V, uV j ≠ 0 := by
    intro j h0
    have := hdual j j
    rw [h0, dotProduct_zero, if_pos rfl] at this
    norm_num at this
  have hexpand : ∀ y : Point n, y - xV = ∑ j : V, (P.a j.val ⬝ᵥ y - P.b j.val) • uV j := by
    intro y
    apply eL.injective
    funext i
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hL_apply : ∀ z : Point n, eL z i = P.a i.val ⬝ᵥ z := fun z => rfl
    rw [hL_apply, dotProduct_sub, hxV.1 i.val i.2]
    simp_rw [hL_apply, hdual]
    simp
  have hclosed_eq : P.ClosedFace V = {xV} := by
    ext y
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hy
      have h0 := hexpand y
      have hsum : (∑ j : V, (P.a j.val ⬝ᵥ y - P.b j.val) • uV j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hy.1 j.val j.2, sub_self, zero_smul]
      rw [hsum] at h0
      exact sub_eq_zero.mp h0
    · rintro rfl
      exact ⟨hxV.1, fun i hi => (hxV.2 i hi).le⟩
  have hface_eq : P.Face V = {xV} := by
    ext y
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hy
      exact Set.mem_singleton_iff.mp (hclosed_eq ▸ ⟨hy.1, fun i hi => (hy.2 i hi).le⟩)
    · rintro rfl
      exact hxV
  exact ⟨xV, uV, hface_eq, hclosed_eq, hdual, huV_ne, hexpand⟩

/-- Nonzero vector in the common kernel of `< n` vectors in `Point n`. -/
private lemma exists_nonzero_orth_of_card_lt {n m : ℕ} (a : Fin m → Point n)
    {Z : Finset (Fin m)} (hZ : Z.card < n) :
    ∃ u : Point n, u ≠ 0 ∧ ∀ i ∈ Z, a i ⬝ᵥ u = 0 := by
  let L : Point n →ₗ[ℝ] (Z → ℝ) :=
    { toFun := fun u i => a i.val ⬝ᵥ u
      map_add' := fun x y => by funext i; exact dotProduct_add _ _ _
      map_smul' := fun r x => by funext i; exact dotProduct_smul _ _ _ }
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hle
    omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨u, hu_ne, fun i hi => ?_⟩
  exact congrFun hu_mem ⟨i, hi⟩

/-- Moving along a direction `u` with `w ⬝ᵥ u = 0` inside a bounded closed face hits a strictly
larger zero set. -/
private lemma Polyhedron.exists_hit_of_not_rec {n m : ℕ} (P : Polyhedron n m) {x u : Point n}
    (hx : P.inK x) (huZ : ∀ i ∈ P.zeroSet x, P.a i ⬝ᵥ u = 0)
    (hneg : ∃ i : Fin m, P.a i ⬝ᵥ u < 0) :
    ∃ t : ℝ, 0 < t ∧ P.inK (x + t • u) ∧ P.zeroSet x ⊂ P.zeroSet (x + t • u) := by
  classical
  let negSet : Finset (Fin m) := Finset.univ.filter fun i => P.a i ⬝ᵥ u < 0
  have hne : negSet.Nonempty := by
    rcases hneg with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let ratio : Fin m → ℝ := fun i => (P.a i ⬝ᵥ x - P.b i) / (-(P.a i ⬝ᵥ u))
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image negSet ratio hne
  have hi₀_neg : P.a i₀ ⬝ᵥ u < 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_notZ : i₀ ∉ P.zeroSet x := fun hz => ne_of_lt hi₀_neg (huZ i₀ hz)
  have hi₀_pos_num : 0 < P.a i₀ ⬝ᵥ x - P.b i₀ := by
    have hle : P.b i₀ ≤ P.a i₀ ⬝ᵥ x := hx i₀
    have hne' : P.a i₀ ⬝ᵥ x ≠ P.b i₀ := by
      intro heq
      exact hi₀_notZ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, heq⟩)
    linarith [lt_of_le_of_ne hle hne'.symm]
  let t : ℝ := ratio i₀
  have ht_pos : 0 < t := div_pos hi₀_pos_num (by linarith)
  refine ⟨t, ht_pos, ?_, ?_⟩
  · intro i
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases hneg_i : P.a i ⬝ᵥ u < 0
    · have hi_mem : i ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg_i⟩
      have hle : t ≤ ratio i := hi₀_min i hi_mem
      have hden : 0 < -(P.a i ⬝ᵥ u) := by linarith
      have hmul : t * (-(P.a i ⬝ᵥ u)) ≤ P.a i ⬝ᵥ x - P.b i := (le_div_iff₀ hden).mp hle
      linarith
    · push Not at hneg_i
      nlinarith [hx i]
  · rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro i hi
      have hix : P.a i ⬝ᵥ x = P.b i := (Finset.mem_filter.mp hi).2
      have hiu : P.a i ⬝ᵥ u = 0 := huZ i hi
      simp only [Polyhedron.zeroSet, mem_filter, mem_univ, true_and]
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hix, hiu, mul_zero, add_zero]
    · intro heq
      have hi₀_in : i₀ ∈ P.zeroSet (x + t • u) := by
        simp only [Polyhedron.zeroSet, mem_filter, mem_univ, true_and]
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hden : -(P.a i₀ ⬝ᵥ u) ≠ 0 := by linarith
        have h1 : t * (-(P.a i₀ ⬝ᵥ u)) = P.a i₀ ⬝ᵥ x - P.b i₀ := div_mul_cancel₀ _ hden
        linarith
      exact hi₀_notZ (heq ▸ hi₀_in)

/-- Moving a small distance `ε > 0` along a vector `u` with `∀ i ∈ Z(x), a_i · u ≥ 0` stays in `K`. -/
private lemma Polyhedron.exists_small_step_inK {n m : ℕ} (P : Polyhedron n m) {x u : Point n}
    (hx : P.inK x) (hu : ∀ i ∈ P.zeroSet x, 0 ≤ P.a i ⬝ᵥ u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε →
      P.inK (x + t • u) ∧ (∀ i ∉ P.zeroSet x, P.b i < P.a i ⬝ᵥ (x + t • u)) := by
  classical
  let out : Finset (Fin m) := Finset.univ.filter fun i => i ∉ P.zeroSet x
  let bound : Fin m → ℝ := fun i => (P.a i ⬝ᵥ x - P.b i) / (2 * (|P.a i ⬝ᵥ u| + 1))
  let ε : ℝ := if h : out.Nonempty then out.inf' h bound else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro i hi
      have hni : i ∉ P.zeroSet x := (Finset.mem_filter.mp hi).2
      have hne : P.a i ⬝ᵥ x ≠ P.b i := fun heq => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
      have hgt : P.b i < P.a i ⬝ᵥ x := lt_of_le_of_ne (hx i) hne.symm
      exact div_pos (by linarith) (by positivity)
    · exact zero_lt_one
  refine ⟨ε, hε_pos, fun t ht0 htε => ?_⟩
  have hstrict : ∀ i ∉ P.zeroSet x, P.b i < P.a i ⬝ᵥ (x + t • u) := by
    intro i hi
    have hi_out : i ∈ out := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hne : out.Nonempty := ⟨i, hi_out⟩
    have hε_le : ε ≤ bound i := by
      dsimp only [ε]
      rw [dif_pos hne]
      exact Finset.inf'_le bound hi_out
    have ht_le : t ≤ bound i := htε.trans hε_le
    have hden : 0 < 2 * (|P.a i ⬝ᵥ u| + 1) := by positivity
    have hmul : t * (2 * (|P.a i ⬝ᵥ u| + 1)) ≤ P.a i ⬝ᵥ x - P.b i := (le_div_iff₀ hden).mp ht_le
    have hgt : P.b i < P.a i ⬝ᵥ x := lt_of_le_of_ne (hx i)
      (Ne.symm fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩))
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have habs : -(t * (P.a i ⬝ᵥ u)) ≤ t * |P.a i ⬝ᵥ u| := by
      have : -(P.a i ⬝ᵥ u) ≤ |P.a i ⬝ᵥ u| := neg_le_abs _
      nlinarith
    nlinarith
  refine ⟨fun i => ?_, hstrict⟩
  by_cases hi : i ∈ P.zeroSet x
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hbi : P.a i ⬝ᵥ x = P.b i := (Finset.mem_filter.mp hi).2
    have hge : 0 ≤ P.a i ⬝ᵥ u := hu i hi
    nlinarith
  · exact (hstrict i hi).le

open Classical in
/-- Vertex-maximizer decomposition for ANY generic `w` positive on the recession cone. -/
private lemma Polyhedron.bddFace_euler_sum {n m : ℕ} (P : Polyhedron n m)
    (hsimp : P.IsSimple) {w : Point n} (hw : P.IsRecPos w)
    (hgen : ∀ (V : Finset (Fin m)) (hV : P.IsVertex V),
      let uV := (P.exists_dualBasis hsimp hV).choose_spec.choose
      ∀ j : V, w ⬝ᵥ uV j ≠ 0)
    (S : Finset (Fin m)) :
    (∑ Z ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun Z => P.IsBddFace Z ∧ Disjoint Z S),
        ((-1 : ℤ) ^ (n - Z.card))) =
      ∑ V ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun V => P.IsVertex V),
        if hV : P.IsVertex V then
          let uV := (P.exists_dualBasis hsimp hV).choose_spec.choose
          let AV : Finset (Fin m) := V.filter fun j =>
            if hj : j ∈ V then w ⬝ᵥ uV ⟨j, hj⟩ < 0 else False
          if AV = V ∩ S then (-1 : ℤ) ^ (V ∩ S).card else 0
        else 0 := by
  classical
  -- Helper: given a vertex V and subset T ⊆ AV, Z = V \ T is a bounded face with unique w-max at xV
  let AV_of (V : Finset (Fin m)) (hV : P.IsVertex V) : Finset (Fin m) :=
    let uV := (P.exists_dualBasis hsimp hV).choose_spec.choose
    V.filter fun j => if hj : j ∈ V then w ⬝ᵥ uV ⟨j, hj⟩ < 0 else False
  have hmem_AV : ∀ (V : Finset (Fin m)) (hV : P.IsVertex V) (j : Fin m) (hj : j ∈ V),
      j ∈ AV_of V hV ↔ w ⬝ᵥ (P.exists_dualBasis hsimp hV).choose_spec.choose ⟨j, hj⟩ < 0 := by
    intro V hV j hj
    simp [AV_of, hj]
  -- Part A: For every vertex V and T ⊆ AV, Z = V \ T is a bounded face and xV is its unique w-max
  have hVT_bdd : ∀ (V : Finset (Fin m)) (hV : P.IsVertex V) (T : Finset (Fin m)),
      T ⊆ AV_of V hV →
        P.IsBddFace (V \ T) ∧
          let xV := (P.exists_dualBasis hsimp hV).choose
          ∀ y ∈ P.ClosedFace (V \ T), w ⬝ᵥ y ≤ w ⬝ᵥ xV ∧ (w ⬝ᵥ y = w ⬝ᵥ xV → y = xV) := by
    intro V hV T hT
    have hT_sub_V : T ⊆ V := hT.trans (Finset.filter_subset _ V)
    set hdb := P.exists_dualBasis hsimp hV
    set xV := hdb.choose
    set uV := hdb.choose_spec.choose
    have hspec := hdb.choose_spec.choose_spec
    have hxV_face : xV ∈ P.Face V := by rw [hspec.1]; exact Set.mem_singleton xV
    have hxV_inK : P.inK xV := fun i => by
      by_cases hi : i ∈ V
      · exact (hxV_face.1 i hi).ge
      · exact (hxV_face.2 i hi).le
    have hZV : P.zeroSet xV = V := by
      ext i; simp only [Polyhedron.zeroSet, mem_filter, mem_univ, true_and]
      by_cases hi : i ∈ V
      · simp [hi, hxV_face.1 i hi]
      · simp [hi, ne_of_gt (hxV_face.2 i hi)]
    have hmax : ∀ y ∈ P.ClosedFace (V \ T), w ⬝ᵥ y ≤ w ⬝ᵥ xV ∧ (w ⬝ᵥ y = w ⬝ᵥ xV → y = xV) := by
      intro y hy
      have hexp := hspec.2.2.2.2 y
      have hdot : w ⬝ᵥ (y - xV) = ∑ j : V, (P.a j.val ⬝ᵥ y - P.b j.val) * (w ⬝ᵥ uV j) := by
        rw [hexp, dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
      have hterm_le : ∀ j : V, (P.a j.val ⬝ᵥ y - P.b j.val) * (w ⬝ᵥ uV j) ≤ 0 := by
        intro j
        by_cases hjT : j.val ∈ T
        · have hjA : j.val ∈ AV_of V hV := hT hjT
          have hwj : w ⬝ᵥ uV j < 0 := (hmem_AV V hV j.val j.2).mp hjA
          have hge : 0 ≤ P.a j.val ⬝ᵥ y - P.b j.val := by
            have : j.val ∉ V \ T := by simp [hjT]
            linarith [hy.2 j.val this]
          exact mul_nonpos_of_nonneg_of_nonpos hge hwj.le
        · have hjZ : j.val ∈ V \ T := Finset.mem_sdiff.mpr ⟨j.2, hjT⟩
          rw [hy.1 j.val hjZ, sub_self, zero_mul]
      have hle0 : w ⬝ᵥ (y - xV) ≤ 0 := by
        rw [hdot]
        exact Finset.sum_nonpos fun j _ => hterm_le j
      rw [dotProduct_sub] at hle0
      refine ⟨by linarith, fun heq => ?_⟩
      have hsum0 : (∑ j : V, (P.a j.val ⬝ᵥ y - P.b j.val) * (w ⬝ᵥ uV j)) = 0 := by
        rw [← hdot, dotProduct_sub, heq, sub_self]
      have hall0 : ∀ j : V, (P.a j.val ⬝ᵥ y - P.b j.val) * (w ⬝ᵥ uV j) = 0 := by
        intro j
        by_contra hne
        have hlt : (P.a j.val ⬝ᵥ y - P.b j.val) * (w ⬝ᵥ uV j) < 0 :=
          lt_of_le_of_ne (hterm_le j) hne
        have hsum_pos : 0 < ∑ k : V, -((P.a k.val ⬝ᵥ y - P.b k.val) * (w ⬝ᵥ uV k)) :=
          Finset.sum_pos' (fun k _ => neg_nonneg.mpr (hterm_le k))
            ⟨j, Finset.mem_univ j, neg_pos.mpr hlt⟩
        rw [Finset.sum_neg_distrib] at hsum_pos
        linarith
      have hyV : y ∈ P.ClosedFace V := by
        refine ⟨fun i hi => ?_, fun i hi => hy.2 i (fun h => hi (Finset.mem_sdiff.mp h).1)⟩
        have h0 := hall0 ⟨i, hi⟩
        have hwne : w ⬝ᵥ uV ⟨i, hi⟩ ≠ 0 := hgen V hV ⟨i, hi⟩
        have hsub0 : P.a i ⬝ᵥ y - P.b i = 0 := (mul_eq_zero.mp h0).resolve_right hwne
        linarith
      exact Set.mem_singleton_iff.mp (hspec.2.1 ▸ hyV)
    -- Show IsFace (V \ T) by stepping along ∑_{j ∈ T} uV j
    have hisFace : P.IsFace (V \ T) := by
      let uSum : Point n := ∑ j : V, if j.val ∈ T then uV j else 0
      have huSum_dot : ∀ i : V, P.a i.val ⬝ᵥ uSum = if i.val ∈ T then 1 else 0 := by
        intro i
        dsimp only [uSum]
        rw [dotProduct_sum]
        have hterm : ∀ j : V, P.a i.val ⬝ᵥ (if j.val ∈ T then uV j else 0) =
            if i = j then (if j.val ∈ T then 1 else 0) else 0 := fun j => by
          by_cases hj : j.val ∈ T
          · rw [if_pos hj, hspec.2.2.1 i j]
            split_ifs <;> simp
          · rw [if_neg hj, dotProduct_zero]
            split_ifs <;> simp
        simp_rw [hterm]
        simp
      have hu_ge : ∀ i ∈ P.zeroSet xV, 0 ≤ P.a i ⬝ᵥ uSum := by
        intro i hi
        rw [hZV] at hi
        rw [huSum_dot ⟨i, hi⟩]
        split_ifs <;> norm_num
      obtain ⟨ε, hε, hstep⟩ := P.exists_small_step_inK hxV_inK hu_ge
      refine ⟨xV + ε • uSum, ?_, ?_⟩
      · intro i hi
        have hiV : i ∈ V := (Finset.mem_sdiff.mp hi).1
        have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxV_face.1 i hiV,
          huSum_dot ⟨i, hiV⟩, if_neg hiT, mul_zero, add_zero]
      · intro i hi
        by_cases hiV : i ∈ V
        · have hiT : i ∈ T := by
            by_contra hnt; exact hi (Finset.mem_sdiff.mpr ⟨hiV, hnt⟩)
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxV_face.1 i hiV,
            huSum_dot ⟨i, hiV⟩, if_pos hiT, mul_one]
          linarith
        · exact (hstep ε hε.le le_rfl).2 i (by rwa [hZV])
    -- Show boundedness using compactness of sublevel set
    have hbdd : Bornology.IsBounded (P.ClosedFace (V \ T)) := by
      have hsub : P.ClosedFace (V \ T) ⊆ {y : Point n | P.inK y ∧ w ⬝ᵥ y ≤ w ⬝ᵥ xV} := by
        intro y hy
        refine ⟨fun i => ?_, (hmax y hy).1⟩
        by_cases hi : i ∈ V \ T
        · exact (hy.1 i hi).ge
        · exact hy.2 i hi
      exact (P.isCompact_sublevel hw (w ⬝ᵥ xV)).isBounded.subset hsub
    exact ⟨⟨hisFace, hbdd⟩, hmax⟩
  -- Part B: Every bounded face Z comes from a unique vertex V with Z ⊆ V and V \ Z ⊆ AV
  have hZ_unique : ∀ Z : Finset (Fin m), P.IsBddFace Z →
      ∃! V : Finset (Fin m), ∃ hV : P.IsVertex V, Z ⊆ V ∧ V \ Z ⊆ AV_of V hV := by
    intro Z hZ
    have hcompZ : IsCompact (P.ClosedFace Z) :=
      Metric.isCompact_of_isClosed_isBounded (P.isClosed_closedFace Z) hZ.2
    have hneZ : (P.ClosedFace Z).Nonempty := by
      rcases hZ.1 with ⟨x, hx⟩
      exact ⟨x, hx.1, fun i hi => (hx.2 i hi).le⟩
    have hw_cont : ContinuousOn (fun x : Point n => w ⬝ᵥ x) (P.ClosedFace Z) :=
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)).continuousOn
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hcompZ.exists_isMaxOn hneZ hw_cont
    let Mval : ℝ := w ⬝ᵥ x₀
    let maxCards : Finset ℕ := (Finset.range (m + 1)).filter fun c =>
      ∃ x ∈ P.ClosedFace Z, w ⬝ᵥ x = Mval ∧ (P.zeroSet x).card = c
    have hmc_ne : maxCards.Nonempty := by
      refine ⟨(P.zeroSet x₀).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, x₀, hx₀_mem, rfl, rfl⟩⟩
      exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (P.zeroSet x₀))
    let cMax := maxCards.max' hmc_ne
    have hcMax_spec : ∃ x ∈ P.ClosedFace Z, w ⬝ᵥ x = Mval ∧ (P.zeroSet x).card = cMax :=
      (Finset.mem_filter.mp (Finset.max'_mem maxCards hmc_ne)).2
    rcases hcMax_spec with ⟨xStar, hxStar_mem, hxStar_val, hxStar_card⟩
    have hxStar_inK : P.inK xStar := fun i => by
      by_cases hi : i ∈ Z
      · exact (hxStar_mem.1 i hi).ge
      · exact hxStar_mem.2 i hi
    have hZ_sub_V : Z ⊆ P.zeroSet xStar := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxStar_mem.1 i hi⟩
    have hcard_le_n : (P.zeroSet xStar).card ≤ n := by
      have hli := hsimp xStar hxStar_inK
      have hle := hli.fintype_card_le_finrank
      simpa using hle
    have hcard_eq_n : (P.zeroSet xStar).card = n := by
      by_contra hne_n
      have hlt : (P.zeroSet xStar).card < n := lt_of_le_of_ne hcard_le_n hne_n
      obtain ⟨u, hu_ne, hu_orth⟩ := exists_nonzero_orth_of_card_lt P.a hlt
      -- Ensure w ⬝ᵥ u ≥ 0 by negating u if needed
      obtain ⟨u', hu'_ne, hu'_orth, hwu'⟩ :
          ∃ u' : Point n, u' ≠ 0 ∧ (∀ i ∈ P.zeroSet xStar, P.a i ⬝ᵥ u' = 0) ∧ 0 ≤ w ⬝ᵥ u' := by
        by_cases hwu : 0 ≤ w ⬝ᵥ u
        · exact ⟨u, hu_ne, hu_orth, hwu⟩
        · refine ⟨-u, neg_ne_zero.mpr hu_ne, fun i hi => by rw [dotProduct_neg, hu_orth i hi, neg_zero], ?_⟩
          rw [dotProduct_neg]; linarith
      by_cases hwu'_pos : 0 < w ⬝ᵥ u'
      · obtain ⟨ε, hε, hstep⟩ := P.exists_small_step_inK hxStar_inK
          (fun i hi => (hu'_orth i hi).ge)
        have hx'_mem : xStar + ε • u' ∈ P.ClosedFace Z := by
          refine ⟨fun i hi => ?_, fun i _ => (hstep ε hε.le le_rfl).1 i⟩
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxStar_mem.1 i hi,
            hu'_orth i (hZ_sub_V hi), mul_zero, add_zero]
        have hgt : Mval < w ⬝ᵥ (xStar + ε • u') := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxStar_val]
          nlinarith
        exact not_lt_of_ge (hx₀_max hx'_mem) hgt
      · have hwu'_zero : w ⬝ᵥ u' = 0 := le_antisymm (le_of_not_gt hwu'_pos) hwu'
        have hneg : ∃ i : Fin m, P.a i ⬝ᵥ u' < 0 := by
          by_contra hall
          push Not at hall
          exact ne_of_gt (hw u' hu'_ne hall) hwu'_zero
        obtain ⟨t, _, ht_inK, ht_ssub⟩ := P.exists_hit_of_not_rec hxStar_inK hu'_orth hneg
        have hx'_mem : xStar + t • u' ∈ P.ClosedFace Z := by
          refine ⟨fun i hi => ?_, fun i _ => ht_inK i⟩
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxStar_mem.1 i hi,
            hu'_orth i (hZ_sub_V hi), mul_zero, add_zero]
        have hx'_val : w ⬝ᵥ (xStar + t • u') = Mval := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxStar_val, hwu'_zero, mul_zero, add_zero]
        have hc_in : (P.zeroSet (xStar + t • u')).card ∈ maxCards :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (P.zeroSet (xStar + t • u')))),
            xStar + t • u', hx'_mem, hx'_val, rfl⟩
        have hle_max : (P.zeroSet (xStar + t • u')).card ≤ cMax := Finset.le_max' maxCards _ hc_in
        have hlt_card : cMax < (P.zeroSet (xStar + t • u')).card := by
          rw [← hxStar_card]
          exact Finset.card_lt_card ht_ssub
        omega
    let V := P.zeroSet xStar
    have hV : P.IsVertex V := by
      refine ⟨⟨xStar, fun i hi => (Finset.mem_filter.mp hi).2, fun i hi => ?_⟩, hcard_eq_n⟩
      have hne : P.a i ⬝ᵥ xStar ≠ P.b i := fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
      exact lt_of_le_of_ne (hxStar_inK i) hne.symm
    have hVZ_sub_AV : V \ Z ⊆ AV_of V hV := by
      intro j hj
      have hjV : j ∈ V := (Finset.mem_sdiff.mp hj).1
      have hjZ : j ∉ Z := (Finset.mem_sdiff.mp hj).2
      rw [hmem_AV V hV j hjV]
      set hdb := P.exists_dualBasis hsimp hV
      set xV := hdb.choose
      set uV := hdb.choose_spec.choose
      have hspec := hdb.choose_spec.choose_spec
      have hx_eq : xStar = xV := Set.mem_singleton_iff.mp (hspec.1 ▸ ⟨fun i hi =>
        (Finset.mem_filter.mp hi).2, fun i hi => lt_of_le_of_ne (hxStar_inK i)
          (Ne.symm fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩))⟩)
      have hu_ge : ∀ i ∈ P.zeroSet xStar, 0 ≤ P.a i ⬝ᵥ uV ⟨j, hjV⟩ := by
        intro i hi
        rw [hspec.2.2.1 ⟨i, hi⟩ ⟨j, hjV⟩]
        split_ifs <;> norm_num
      obtain ⟨ε, hε, hstep⟩ := P.exists_small_step_inK hxStar_inK hu_ge
      have hx'_mem : xStar + ε • uV ⟨j, hjV⟩ ∈ P.ClosedFace Z := by
        refine ⟨fun i hi => ?_, fun i _ => (hstep ε hε.le le_rfl).1 i⟩
        have hiV : i ∈ V := hZ_sub_V hi
        have hne : (⟨i, hiV⟩ : V) ≠ ⟨j, hjV⟩ := fun h => hjZ (by cases h; exact hi)
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxStar_mem.1 i hi,
          hspec.2.2.1 ⟨i, hiV⟩ ⟨j, hjV⟩, if_neg hne, mul_zero, add_zero]
      have hle : w ⬝ᵥ (xStar + ε • uV ⟨j, hjV⟩) ≤ w ⬝ᵥ xStar := by
        rw [hxStar_val]
        exact hx₀_max hx'_mem
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
      have hle0 : w ⬝ᵥ uV ⟨j, hjV⟩ ≤ 0 := by nlinarith
      exact lt_of_le_of_ne hle0 (hgen V hV ⟨j, hjV⟩)
    refine ⟨V, ⟨hV, hZ_sub_V, hVZ_sub_AV⟩, ?_⟩
    rintro V' ⟨hV', hZ_sub_V', hV'Z_sub_AV'⟩
    -- Both xV and xV' are unique w-maximizers of ClosedFace Z!
    have hT_eq : V \ (V \ Z) = Z := Finset.sdiff_sdiff_eq_self hZ_sub_V
    have hT'_eq : V' \ (V' \ Z) = Z := Finset.sdiff_sdiff_eq_self hZ_sub_V'
    have hmax1 := (hVT_bdd V hV (V \ Z) hVZ_sub_AV).2
    have hmax2 := (hVT_bdd V' hV' (V' \ Z) hV'Z_sub_AV').2
    rw [hT_eq] at hmax1
    rw [hT'_eq] at hmax2
    set xV := (P.exists_dualBasis hsimp hV).choose
    set xV' := (P.exists_dualBasis hsimp hV').choose
    have hxV_inZ : xV ∈ P.ClosedFace Z := by
      have hxV_V : xV ∈ P.ClosedFace V := by
        rw [(P.exists_dualBasis hsimp hV).choose_spec.choose_spec.2.1]
        exact Set.mem_singleton xV
      refine ⟨fun i hi => hxV_V.1 i (hZ_sub_V hi), fun i _ => ?_⟩
      by_cases hiV : i ∈ V
      · exact (hxV_V.1 i hiV).ge
      · exact hxV_V.2 i hiV
    have hxV'_inZ : xV' ∈ P.ClosedFace Z := by
      have hxV'_V' : xV' ∈ P.ClosedFace V' := by
        rw [(P.exists_dualBasis hsimp hV').choose_spec.choose_spec.2.1]
        exact Set.mem_singleton xV'
      refine ⟨fun i hi => hxV'_V'.1 i (hZ_sub_V' hi), fun i _ => ?_⟩
      by_cases hiV' : i ∈ V'
      · exact (hxV'_V'.1 i hiV').ge
      · exact hxV'_V'.2 i hiV'
    have hle1 : w ⬝ᵥ xV' ≤ w ⬝ᵥ xV := (hmax1 xV' hxV'_inZ).1
    have hle2 : w ⬝ᵥ xV ≤ w ⬝ᵥ xV' := (hmax2 xV hxV_inZ).1
    have hxeq : xV' = xV := (hmax1 xV' hxV'_inZ).2 (le_antisymm hle1 hle2)
    have hFV : xV ∈ P.Face V := by
      rw [(P.exists_dualBasis hsimp hV).choose_spec.choose_spec.1]; exact Set.mem_singleton _
    have hFV' : xV ∈ P.Face V' := by
      rw [← hxeq, (P.exists_dualBasis hsimp hV').choose_spec.choose_spec.1]; exact Set.mem_singleton _
    ext i
    constructor
    · intro hi
      by_contra hni
      exact ne_of_lt (hFV.2 i hni) (hFV'.1 i hi).symm
    · intro hi
      by_contra hni
      exact ne_of_lt (hFV'.2 i hni) (hFV.1 i hi).symm
  -- Part C: Partition bounded faces disjoint from S by their unique vertex V
  let lhsSet := (Finset.univ : Finset (Finset (Fin m))).filter (fun Z => P.IsBddFace Z ∧ Disjoint Z S)
  let verts := (Finset.univ : Finset (Finset (Fin m))).filter (fun V => P.IsVertex V)
  let fiberV (V : Finset (Fin m)) : Finset (Finset (Fin m)) :=
    if hV : P.IsVertex V then
      ((AV_of V hV).powerset.filter (fun T => V ∩ S ⊆ T)).image (fun T => V \ T)
    else ∅
  have hpart : lhsSet = verts.biUnion fiberV := by
    ext Z
    simp only [lhsSet, verts, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨hZb, hZdisj⟩
      obtain ⟨V, ⟨hV, hZV, hVZ_AV⟩, _⟩ := hZ_unique Z hZb
      refine ⟨V, hV, ?_⟩
      simp only [fiberV, dif_pos hV, mem_image, mem_filter, mem_powerset]
      refine ⟨V \ Z, ⟨hVZ_AV, ?_⟩, Finset.sdiff_sdiff_eq_self hZV⟩
      intro i hi
      rw [Finset.mem_inter] at hi
      exact Finset.mem_sdiff.mpr ⟨hi.1, Finset.disjoint_right.mp hZdisj hi.2⟩
    · rintro ⟨V, hV, hZ⟩
      simp only [fiberV, dif_pos hV, mem_image, mem_filter, mem_powerset] at hZ
      rcases hZ with ⟨T, ⟨hT_AV, hVS_T⟩, rfl⟩
      refine ⟨(hVT_bdd V hV T hT_AV).1, ?_⟩
      rw [Finset.disjoint_left]
      intro i hi hiS
      have hiV : i ∈ V := (Finset.mem_sdiff.mp hi).1
      have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
      exact hiT (hVS_T (Finset.mem_inter.mpr ⟨hiV, hiS⟩))
  have hdisj_fib : Set.PairwiseDisjoint (verts : Set (Finset (Fin m))) fiberV := by
    intro V₁ hV₁ V₂ hV₂ hne
    rw [Finset.mem_coe] at hV₁ hV₂
    have hV1 : P.IsVertex V₁ := (Finset.mem_filter.mp hV₁).2
    have hV2 : P.IsVertex V₂ := (Finset.mem_filter.mp hV₂).2
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro Z hZ₁ hZ₂
    simp only [fiberV, dif_pos hV1, mem_image, mem_filter, mem_powerset] at hZ₁
    simp only [fiberV, dif_pos hV2, mem_image, mem_filter, mem_powerset] at hZ₂
    rcases hZ₁ with ⟨T₁, ⟨hT₁, _⟩, rfl⟩
    rcases hZ₂ with ⟨T₂, ⟨hT₂, _⟩, hEq⟩
    have hZb : P.IsBddFace (V₁ \ T₁) := (hVT_bdd V₁ hV1 T₁ hT₁).1
    obtain ⟨V₀, _, huniq⟩ := hZ_unique (V₁ \ T₁) hZb
    have hT₁_sub : T₁ ⊆ V₁ := hT₁.trans (Finset.filter_subset _ V₁)
    have hT₂_sub : T₂ ⊆ V₂ := hT₂.trans (Finset.filter_subset _ V₂)
    have h1 : V₁ = V₀ := huniq V₁ ⟨hV1, Finset.sdiff_subset, by rwa [Finset.sdiff_sdiff_eq_self hT₁_sub]⟩
    have h2 : V₂ = V₀ := huniq V₂ ⟨hV2, hEq ▸ Finset.sdiff_subset, by
      rw [← hEq, Finset.sdiff_sdiff_eq_self hT₂_sub]; exact hT₂⟩
    exact hne (h1.trans h2.symm)
  rw [show ((Finset.univ : Finset (Finset (Fin m))).filter (fun Z => P.IsBddFace Z ∧ Disjoint Z S)) =
      lhsSet from rfl, hpart, Finset.sum_biUnion hdisj_fib]
  refine Finset.sum_congr rfl fun V hVmem => ?_
  have hV : P.IsVertex V := (Finset.mem_filter.mp hVmem).2
  simp only [fiberV, dif_pos hV]
  have hinj : Set.InjOn (fun T => V \ T)
      ((AV_of V hV).powerset.filter (fun T => V ∩ S ⊆ T) : Set (Finset (Fin m))) := by
    intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_coe, mem_filter, mem_powerset] at hT₁ hT₂
    have h1 : T₁ ⊆ V := hT₁.1.trans (Finset.filter_subset _ V)
    have h2 : T₂ ⊆ V := hT₂.1.trans (Finset.filter_subset _ V)
    dsimp only at heq
    calc T₁ = V \ (V \ T₁) := (Finset.sdiff_sdiff_eq_self h1).symm
      _ = V \ (V \ T₂) := by rw [heq]
      _ = T₂ := Finset.sdiff_sdiff_eq_self h2
  rw [Finset.sum_image hinj]
  have hcard_fn : ∀ T ∈ (AV_of V hV).powerset.filter (fun T => V ∩ S ⊆ T),
      ((-1 : ℤ) ^ (n - (V \ T).card)) = (-1 : ℤ) ^ T.card := by
    intro T hT
    rw [mem_filter, mem_powerset] at hT
    have hTV : T ⊆ V := hT.1.trans (Finset.filter_subset _ V)
    rw [Finset.card_sdiff_of_subset hTV, hV.2, Nat.sub_sub_self (Finset.card_le_card hTV |>.trans hV.2.le)]
  rw [Finset.sum_congr rfl hcard_fn]
  -- Evaluate ∑_{V∩S ⊆ T ⊆ AV} (-1)^|T|
  by_cases hsub : V ∩ S ⊆ AV_of V hV
  · have hbij : (∑ T ∈ (AV_of V hV).powerset.filter (fun T => V ∩ S ⊆ T), (-1 : ℤ) ^ T.card) =
        (-1 : ℤ) ^ (V ∩ S).card * ∑ U ∈ (AV_of V hV \ (V ∩ S)).powerset, (-1 : ℤ) ^ U.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun T => T \ (V ∩ S)) (fun U => (V ∩ S) ∪ U) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        rw [mem_filter, mem_powerset] at hT
        rw [mem_powerset]
        exact Finset.sdiff_subset_sdiff hT.1 subset_rfl
      · intro U hU
        rw [mem_powerset] at hU
        rw [mem_filter, mem_powerset]
        exact ⟨Finset.union_subset hsub (hU.trans Finset.sdiff_subset), Finset.subset_union_left⟩
      · intro T hT
        rw [mem_filter] at hT
        exact Finset.union_sdiff_of_subset hT.2
      · intro U hU
        rw [mem_powerset] at hU
        have hdisj : Disjoint (V ∩ S) U := Disjoint.mono_right hU disjoint_sdiff_self_right
        exact Finset.union_sdiff_cancel_left hdisj
      · intro T hT
        rw [mem_filter] at hT
        rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hT.2]
    rw [hbij]
    have hpow_sum : ∀ A : Finset (Fin m),
        (∑ U ∈ A.powerset, (-1 : ℤ) ^ U.card) = if A = ∅ then 1 else 0 := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image (by
            intro x hx y hy heq
            rw [Finset.mem_coe, mem_powerset] at hx hy
            have hxa : a ∉ x := fun h => ha (hx h)
            have hya : a ∉ y := fun h => ha (hy h)
            have h1 := congrArg (fun t => Finset.erase t a) heq
            simpa [Finset.erase_insert hxa, Finset.erase_insert hya] using h1)]
          have hterm : ∀ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card = -((-1 : ℤ) ^ x.card) := by
            intro x hx
            rw [mem_powerset] at hx
            rw [Finset.card_insert_of_notMem (fun h => ha (hx h)), pow_succ]; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_neg_cancel,
            if_neg (Finset.insert_ne_empty a s)]
        · rw [Finset.disjoint_left]
          intro t ht1 ht2
          rw [mem_powerset] at ht1
          rw [mem_image] at ht2
          rcases ht2 with ⟨x, _, rfl⟩
          exact ha (ht1 (Finset.mem_insert_self a x))
    rw [hpow_sum]
    have hiff : AV_of V hV \ (V ∩ S) = ∅ ↔ AV_of V hV = V ∩ S := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm h hsub, fun h => h.subset⟩
    simp only [hiff, AV_of, mul_ite, mul_one, mul_zero]
  · have hempty : ((AV_of V hV).powerset.filter (fun T => V ∩ S ⊆ T)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      rw [mem_filter, mem_powerset] at hT
      exact hsub (hT.2.trans hT.1)
    rw [hempty, Finset.sum_empty]
    have hne : AV_of V hV ≠ V ∩ S := fun h => hsub h.symm.subset
    simp only [AV_of] at hne ⊢
    rw [if_neg hne]

open Classical in
/-- Master Euler Theorem (Case `S = ∅`): the bounded-face Euler characteristic of a nonempty
pointed simple polyhedron is `1`. -/
private lemma Polyhedron.master_euler_one {n m : ℕ} (P : Polyhedron n m)
    (hfull : P.IsFullRank) (hsimp : P.IsSimple) (hne : P.IsFace ∅) :
    (∑ Z ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun Z => P.IsBddFace Z),
        (-1 : ℤ) ^ (n - Z.card)) = 1 := by
  classical
  have hw₀ : P.IsRecPos (∑ i : Fin m, P.a i) := P.recPos_sum hfull
  obtain ⟨δ, hδ, hball⟩ := P.exists_recPos_ball hw₀
  -- Collect all dual basis vectors of all vertices
  let verts := (Finset.univ : Finset (Finset (Fin m))).filter (fun V => P.IsVertex V)
  let U : Finset (Point n) := verts.biUnion fun V =>
    if hV : P.IsVertex V then
      let uV := (P.exists_dualBasis hsimp hV).choose_spec.choose
      (Finset.univ : Finset V).image uV
    else ∅
  have hU_ne : ∀ u ∈ U, u ≠ 0 := by
    intro u hu
    simp only [U, mem_biUnion] at hu
    rcases hu with ⟨V, hVmem, huV⟩
    have hV : P.IsVertex V := (Finset.mem_filter.mp hVmem).2
    simp only [dif_pos hV, mem_image, mem_univ, true_and] at huV
    rcases huV with ⟨j, rfl⟩
    exact (P.exists_dualBasis hsimp hV).choose_spec.choose_spec.2.2.2.1 j
  obtain ⟨w, hw_ball, hw_gen⟩ := exists_generic_perturb (∑ i : Fin m, P.a i) hδ U hU_ne
  have hw_rec : P.IsRecPos w := hball w hw_ball
  have hw_gen' : ∀ (V : Finset (Fin m)) (hV : P.IsVertex V),
      ∀ j : V, w ⬝ᵥ (P.exists_dualBasis hsimp hV).choose_spec.choose j ≠ 0 := by
    intro V hV j
    apply hw_gen
    simp only [U, mem_biUnion]
    refine ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_univ V, hV⟩, ?_⟩
    simp only [dif_pos hV, mem_image, mem_univ, true_and]
    exact ⟨j, rfl⟩
  have hsum := P.bddFace_euler_sum hsimp hw_rec hw_gen' ∅
  simp only [Finset.disjoint_empty_right, and_true, Finset.inter_empty, Finset.card_empty,
    pow_zero] at hsum
  rw [hsum]
  -- Find the unique vertex V* that globally minimizes w on K
  rcases hne with ⟨x₀, _, hx₀⟩
  have hx₀_inK : P.inK x₀ := fun i => (hx₀ i (by simp)).le
  let K₀ : Set (Point n) := {x | P.inK x ∧ w ⬝ᵥ x ≤ w ⬝ᵥ x₀}
  have hK₀_comp : IsCompact K₀ := P.isCompact_sublevel hw_rec (w ⬝ᵥ x₀)
  have hK₀_ne : K₀.Nonempty := ⟨x₀, hx₀_inK, le_rfl⟩
  have hw_cont : ContinuousOn (fun x : Point n => w ⬝ᵥ x) K₀ :=
    (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)).continuousOn
  obtain ⟨x_m, hx_m_mem, hx_m_min⟩ := hK₀_comp.exists_isMinOn hK₀_ne hw_cont
  let Mval : ℝ := w ⬝ᵥ x_m
  have hglobal_min : ∀ y : Point n, P.inK y → Mval ≤ w ⬝ᵥ y := by
    intro y hy
    by_cases hle : w ⬝ᵥ y ≤ w ⬝ᵥ x₀
    · exact hx_m_min ⟨hy, hle⟩
    · exact le_trans hx_m_mem.2 (le_of_not_ge hle)
  let minCards : Finset ℕ := (Finset.range (m + 1)).filter fun c =>
    ∃ x : Point n, P.inK x ∧ w ⬝ᵥ x = Mval ∧ (P.zeroSet x).card = c
  have hmc_ne : minCards.Nonempty := ⟨(P.zeroSet x_m).card,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (P.zeroSet x_m))),
      x_m, hx_m_mem.1, rfl, rfl⟩⟩
  let cMax := minCards.max' hmc_ne
  obtain ⟨xStar, hxStar_inK, hxStar_val, hxStar_card⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem minCards hmc_ne)).2
  have hcard_eq_n : (P.zeroSet xStar).card = n := by
    have hle_n : (P.zeroSet xStar).card ≤ n := by
      have := (hsimp xStar hxStar_inK).fintype_card_le_finrank
      simpa using this
    by_contra hne_n
    have hlt : (P.zeroSet xStar).card < n := lt_of_le_of_ne hle_n hne_n
    obtain ⟨u, hu_ne, hu_orth⟩ := exists_nonzero_orth_of_card_lt P.a hlt
    obtain ⟨u', hu'_ne, hu'_orth, hwu'⟩ :
        ∃ u' : Point n, u' ≠ 0 ∧ (∀ i ∈ P.zeroSet xStar, P.a i ⬝ᵥ u' = 0) ∧ w ⬝ᵥ u' ≤ 0 := by
      by_cases hwu : w ⬝ᵥ u ≤ 0
      · exact ⟨u, hu_ne, hu_orth, hwu⟩
      · refine ⟨-u, neg_ne_zero.mpr hu_ne, fun i hi => by rw [dotProduct_neg, hu_orth i hi, neg_zero], ?_⟩
        rw [dotProduct_neg]; linarith
    by_cases hwu'_neg : w ⬝ᵥ u' < 0
    · obtain ⟨ε, hε, hstep⟩ := P.exists_small_step_inK hxStar_inK (fun i hi => (hu'_orth i hi).ge)
      have hlt_min : w ⬝ᵥ (xStar + ε • u') < Mval := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxStar_val]
        nlinarith
      exact not_lt_of_ge (hglobal_min _ (hstep ε hε.le le_rfl).1) hlt_min
    · have hwu'_zero : w ⬝ᵥ u' = 0 := le_antisymm hwu' (le_of_not_gt hwu'_neg)
      have hneg : ∃ i : Fin m, P.a i ⬝ᵥ u' < 0 := by
        by_contra hall
        push Not at hall
        exact ne_of_gt (hw_rec u' hu'_ne hall) hwu'_zero
      obtain ⟨t, _, ht_inK, ht_ssub⟩ := P.exists_hit_of_not_rec hxStar_inK hu'_orth hneg
      have hx'_val : w ⬝ᵥ (xStar + t • u') = Mval := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxStar_val, hwu'_zero, mul_zero, add_zero]
      have hc_in : (P.zeroSet (xStar + t • u')).card ∈ minCards :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (P.zeroSet (xStar + t • u')))),
          xStar + t • u', ht_inK, hx'_val, rfl⟩
      have hle_max := Finset.le_max' minCards _ hc_in
      have hlt_card : cMax < (P.zeroSet (xStar + t • u')).card := by
        dsimp only [cMax]
        rw [← hxStar_card]; exact Finset.card_lt_card ht_ssub
      omega
  let VStar := P.zeroSet xStar
  have hVStar : P.IsVertex VStar := by
    refine ⟨⟨xStar, fun i hi => (Finset.mem_filter.mp hi).2, fun i hi => ?_⟩, hcard_eq_n⟩
    exact lt_of_le_of_ne (hxStar_inK i)
      (Ne.symm fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩))
  -- Show VStar is the UNIQUE vertex with AV = ∅
  have hAV_empty_iff : ∀ (V : Finset (Fin m)) (hV : P.IsVertex V),
      (V.filter fun j => if hj : j ∈ V then
        w ⬝ᵥ (P.exists_dualBasis hsimp hV).choose_spec.choose ⟨j, hj⟩ < 0 else False) = ∅ ↔
        V = VStar := by
    intro V hV
    set hdb := P.exists_dualBasis hsimp hV
    set xV := hdb.choose
    set uV := hdb.choose_spec.choose
    have hspec := hdb.choose_spec.choose_spec
    have hxV_face : xV ∈ P.Face V := by rw [hspec.1]; exact Set.mem_singleton xV
    have hxV_inK : P.inK xV := fun i => by
      by_cases hi : i ∈ V
      · exact (hxV_face.1 i hi).ge
      · exact (hxV_face.2 i hi).le
    constructor
    · intro hempty
      have hw_pos : ∀ j : V, 0 < w ⬝ᵥ uV j := by
        intro j
        have hnm : j.val ∉ V.filter (fun k => if hk : k ∈ V then w ⬝ᵥ uV ⟨k, hk⟩ < 0 else False) := by
          rw [hempty]; simp
        simp only [mem_filter, j.2, ↓reduceDIte, true_and, not_lt] at hnm
        exact lt_of_le_of_ne hnm (hw_gen' V hV j).symm
      -- Show xV is the unique global minimizer of w on K, hence xV = xStar
      have hdot : w ⬝ᵥ (xStar - xV) = ∑ j : V, (P.a j.val ⬝ᵥ xStar - P.b j.val) * (w ⬝ᵥ uV j) := by
        rw [hspec.2.2.2.2 xStar, dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul]
      have hge0 : 0 ≤ w ⬝ᵥ (xStar - xV) := by
        rw [hdot]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hxStar_inK j.val]) (hw_pos j).le
      have hle0 : w ⬝ᵥ (xStar - xV) ≤ 0 := by
        rw [dotProduct_sub, hxStar_val]
        linarith [hglobal_min xV hxV_inK]
      have hsum0 : (∑ j : V, (P.a j.val ⬝ᵥ xStar - P.b j.val) * (w ⬝ᵥ uV j)) = 0 := by
        rw [← hdot]; linarith
      have hxStar_V : xStar ∈ P.ClosedFace V := by
        refine ⟨fun i hi => ?_, fun i _ => hxStar_inK i⟩
        have h0 : (P.a i ⬝ᵥ xStar - P.b i) * (w ⬝ᵥ uV ⟨i, hi⟩) = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            mul_nonneg (by linarith [hxStar_inK j.val]) (hw_pos j).le).mp hsum0 ⟨i, hi⟩ (Finset.mem_univ _)
          exact this
        have hsub0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt (hw_pos ⟨i, hi⟩))
        linarith
      have hxeq : xStar = xV := Set.mem_singleton_iff.mp (hspec.2.1 ▸ hxStar_V)
      ext i
      simp only [VStar, Polyhedron.zeroSet, mem_filter, mem_univ, true_and, hxeq]
      constructor
      · intro hi; exact hxV_face.1 i hi
      · intro heq; by_contra hni; exact ne_of_gt (hxV_face.2 i hni) heq
    · rintro rfl
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      simp only [mem_filter] at hj
      rcases hj with ⟨hjV, hwj⟩
      simp only [hjV, ↓reduceDIte] at hwj
      have hxeq : xStar = xV := Set.mem_singleton_iff.mp (hspec.1 ▸ ⟨fun i hi =>
        (Finset.mem_filter.mp hi).2, fun i hi => lt_of_le_of_ne (hxStar_inK i)
          (Ne.symm fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩))⟩)
      have hu_ge : ∀ i ∈ P.zeroSet xStar, 0 ≤ P.a i ⬝ᵥ uV ⟨j, hjV⟩ := by
        intro i hi
        rw [hspec.2.2.1 ⟨i, hi⟩ ⟨j, hjV⟩]
        split_ifs <;> norm_num
      obtain ⟨ε, hε, hstep⟩ := P.exists_small_step_inK hxStar_inK hu_ge
      have hlt : w ⬝ᵥ (xStar + ε • uV ⟨j, hjV⟩) < Mval := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxStar_val]
        nlinarith
      exact not_lt_of_ge (hglobal_min _ (hstep ε hε.le le_rfl).1) hlt
  rw [Finset.sum_eq_single VStar]
  · simp only [dif_pos hVStar]
    rw [if_pos ((hAV_empty_iff VStar hVStar).mpr rfl)]
  · intro V hVmem hVne
    have hV : P.IsVertex V := (Finset.mem_filter.mp hVmem).2
    simp only [dif_pos hV]
    rw [if_neg (mt (hAV_empty_iff V hV).mp hVne)]
  · intro hnm
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ VStar, hVStar⟩) hnm

open Classical in
/-- Master Euler Theorem (Case `S ≠ ∅` separated by a point `yQ`): sum is `0` when `n ≥ 1`. -/
private lemma Polyhedron.master_euler_zero {n m : ℕ} (hn : 0 < n) (P : Polyhedron n m)
    (hfull : P.IsFullRank) (hsimp : P.IsSimple)
    {S : Finset (Fin m)} (hSne : S.Nonempty)
    {yQ : Point n} (hyQ_in : ∀ i ∈ S, P.a i ⬝ᵥ yQ < P.b i)
    (hyQ_out : ∀ i ∉ S, P.b i < P.a i ⬝ᵥ yQ) :
    (∑ Z ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun Z => P.IsBddFace Z ∧ Disjoint Z S),
        (-1 : ℤ) ^ (n - Z.card)) = 0 := by
  classical
  rcases hSne with ⟨i₀, hi₀⟩
  let w_base : Point n := ∑ i : Fin m, P.a i
  have hw_base : P.IsRecPos w_base := P.recPos_sum hfull
  let verts := (Finset.univ : Finset (Finset (Fin m))).filter (fun V => P.IsVertex V)
  let gap₀ : ℝ := P.b i₀ - P.a i₀ ⬝ᵥ yQ
  have hgap₀ : 0 < gap₀ := by dsimp only [gap₀]; linarith [hyQ_in i₀ hi₀]
  -- Choose M > 0 so (M • a i₀ + w_base) ⬝ᵥ (xV - yQ) > 0 for every vertex V
  let needM (V : Finset (Fin m)) : ℝ :=
    if hV : P.IsVertex V then
      let xV := (P.exists_dualBasis hsimp hV).choose
      (|w_base ⬝ᵥ (xV - yQ)| + 1) / gap₀
    else 0
  let M' : ℝ := 1 + ∑ V ∈ verts, |needM V|
  have hM'_pos : 0 < M' := by
    have hnn : 0 ≤ ∑ V ∈ verts, |needM V| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let w₀ : Point n := M' • P.a i₀ + w_base
  have hw₀_rec : P.IsRecPos w₀ := by
    intro u hu hrec
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have h1 : 0 ≤ M' * (P.a i₀ ⬝ᵥ u) := mul_nonneg hM'_pos.le (hrec i₀)
    have h2 : 0 < w_base ⬝ᵥ u := hw_base u hu hrec
    linarith
  have hw₀_pos_verts : ∀ (V : Finset (Fin m)) (hV : P.IsVertex V),
      let xV := (P.exists_dualBasis hsimp hV).choose
      0 < w₀ ⬝ᵥ (xV - yQ) := by
    intro V hV
    set xV := (P.exists_dualBasis hsimp hV).choose
    have hxV_face : xV ∈ P.Face V := by
      rw [(P.exists_dualBasis hsimp hV).choose_spec.choose_spec.1]; exact Set.mem_singleton _
    have hxV_ge : P.b i₀ ≤ P.a i₀ ⬝ᵥ xV := by
      by_cases hi : i₀ ∈ V
      · exact (hxV_face.1 i₀ hi).ge
      · exact (hxV_face.2 i₀ hi).le
    have hai₀ : gap₀ ≤ P.a i₀ ⬝ᵥ (xV - yQ) := by
      rw [dotProduct_sub]; dsimp only [gap₀]; linarith
    have hM'_ge : needM V ≤ M' := by
      have hVmem : V ∈ verts := Finset.mem_filter.mpr ⟨Finset.mem_univ V, hV⟩
      have hle1 : |needM V| ≤ ∑ V' ∈ verts, |needM V'| :=
        Finset.single_le_sum (f := fun V' => |needM V'|) (fun _ _ => abs_nonneg _) hVmem
      linarith [le_abs_self (needM V)]
    have hneed_eq : needM V = (|w_base ⬝ᵥ (xV - yQ)| + 1) / gap₀ := by
      simp [needM, hV, xV]
    have hmul : |w_base ⬝ᵥ (xV - yQ)| + 1 ≤ M' * gap₀ := by
      rw [hneed_eq] at hM'_ge
      exact (div_le_iff₀ hgap₀).mp hM'_ge
    dsimp only [w₀]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have h1 : M' * gap₀ ≤ M' * (P.a i₀ ⬝ᵥ (xV - yQ)) :=
      mul_le_mul_of_nonneg_left hai₀ hM'_pos.le
    have h2 : -(w_base ⬝ᵥ (xV - yQ)) ≤ |w_base ⬝ᵥ (xV - yQ)| := neg_le_abs _
    linarith
  obtain ⟨δ₁, hδ₁, hball₁⟩ := P.exists_recPos_ball hw₀_rec
  -- Also ensure perturbation keeps w ⬝ᵥ (xV - yQ) > 0 for all vertices V
  let marginV (V : Finset (Fin m)) : ℝ :=
    if hV : P.IsVertex V then
      let xV := (P.exists_dualBasis hsimp hV).choose
      (w₀ ⬝ᵥ (xV - yQ)) / ((n : ℝ) * ‖xV - yQ‖ + 1)
    else 1
  have hmargin_pos : ∀ V ∈ verts, 0 < marginV V := by
    intro V hVmem
    have hV : P.IsVertex V := (Finset.mem_filter.mp hVmem).2
    simp only [marginV, dif_pos hV]
    exact div_pos (hw₀_pos_verts V hV) (by positivity)
  let δ : ℝ := if h : verts.Nonempty then min δ₁ (verts.inf' h marginV) else δ₁
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · exact lt_min hδ₁ ((Finset.lt_inf'_iff h).mpr hmargin_pos)
    · exact hδ₁
  let U : Finset (Point n) := verts.biUnion fun V =>
    if hV : P.IsVertex V then
      let uV := (P.exists_dualBasis hsimp hV).choose_spec.choose
      (Finset.univ : Finset V).image uV
    else ∅
  have hU_ne : ∀ u ∈ U, u ≠ 0 := by
    intro u hu
    simp only [U, mem_biUnion] at hu
    rcases hu with ⟨V, hVmem, huV⟩
    have hV : P.IsVertex V := (Finset.mem_filter.mp hVmem).2
    simp only [dif_pos hV, mem_image, mem_univ, true_and] at huV
    rcases huV with ⟨j, rfl⟩
    exact (P.exists_dualBasis hsimp hV).choose_spec.choose_spec.2.2.2.1 j
  obtain ⟨w, hw_ball, hw_gen⟩ := exists_generic_perturb w₀ hδ U hU_ne
  have hw_ball₁ : ‖w - w₀‖ < δ₁ := by
    refine lt_of_lt_of_le hw_ball ?_
    dsimp only [δ]
    split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hw_rec : P.IsRecPos w := hball₁ w hw_ball₁
  have hw_gen' : ∀ (V : Finset (Fin m)) (hV : P.IsVertex V),
      ∀ j : V, w ⬝ᵥ (P.exists_dualBasis hsimp hV).choose_spec.choose j ≠ 0 := by
    intro V hV j
    apply hw_gen
    simp only [U, mem_biUnion]
    refine ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_univ V, hV⟩, ?_⟩
    simp only [dif_pos hV, mem_image, mem_univ, true_and]
    exact ⟨j, rfl⟩
  rw [P.bddFace_euler_sum hsimp hw_rec hw_gen' S]
  refine Finset.sum_eq_zero fun V hVmem => ?_
  have hV : P.IsVertex V := (Finset.mem_filter.mp hVmem).2
  simp only [dif_pos hV]
  rw [if_neg]
  intro hAV_eq
  -- Contradiction: on the one hand w ⬝ᵥ (xV - yQ) > 0, on the other hand w ⬝ᵥ (yQ - xV) > 0!
  set hdb := P.exists_dualBasis hsimp hV
  set xV := hdb.choose
  set uV := hdb.choose_spec.choose
  have hspec := hdb.choose_spec.choose_spec
  have hδ_le_m : δ ≤ marginV V := by
    have hvne : verts.Nonempty := ⟨V, hVmem⟩
    dsimp only [δ]
    rw [dif_pos hvne]
    exact (min_le_right _ _).trans (Finset.inf'_le marginV hVmem)
  have hw_pos : 0 < w ⬝ᵥ (xV - yQ) := by
    have hlt_m : ‖w - w₀‖ < (w₀ ⬝ᵥ (xV - yQ)) / ((n : ℝ) * ‖xV - yQ‖ + 1) := by
      have hm := lt_of_lt_of_le hw_ball hδ_le_m
      simpa [marginV, hV, xV] using hm
    have hmul : ‖w - w₀‖ * ((n : ℝ) * ‖xV - yQ‖ + 1) < w₀ ⬝ᵥ (xV - yQ) :=
      (lt_div_iff₀ (by positivity)).mp hlt_m
    have hdiff := abs_dotProduct_le_norm_mul (w - w₀) (xV - yQ)
    have hsplit : w ⬝ᵥ (xV - yQ) = w₀ ⬝ᵥ (xV - yQ) + (w - w₀) ⬝ᵥ (xV - yQ) := by
      rw [← add_dotProduct, add_sub_cancel]
    have habs : -((w - w₀) ⬝ᵥ (xV - yQ)) ≤ |(w - w₀) ⬝ᵥ (xV - yQ)| := neg_le_abs _
    nlinarith [norm_nonneg (w - w₀)]
  have hdot_yQ : w ⬝ᵥ (yQ - xV) = ∑ j : V, (P.a j.val ⬝ᵥ yQ - P.b j.val) * (w ⬝ᵥ uV j) := by
    rw [hspec.2.2.2.2 yQ, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul]
  have hterm_pos : ∀ j : V, 0 < (P.a j.val ⬝ᵥ yQ - P.b j.val) * (w ⬝ᵥ uV j) := by
    intro j
    by_cases hjS : j.val ∈ S
    · have hj_in : j.val ∈ V ∩ S := Finset.mem_inter.mpr ⟨j.2, hjS⟩
      rw [← hAV_eq] at hj_in
      simp only [mem_filter, j.2, ↓reduceDIte, true_and] at hj_in
      have hneg1 : P.a j.val ⬝ᵥ yQ - P.b j.val < 0 := by linarith [hyQ_in j.val hjS]
      exact mul_pos_of_neg_of_neg hneg1 hj_in
    · have hj_nin : j.val ∉ V ∩ S := fun h => hjS (Finset.mem_inter.mp h).2
      rw [← hAV_eq] at hj_nin
      simp only [mem_filter, j.2, ↓reduceDIte, true_and, not_lt] at hj_nin
      have hpos2 : 0 < w ⬝ᵥ uV j := lt_of_le_of_ne hj_nin (hw_gen' V hV j).symm
      have hpos1 : 0 < P.a j.val ⬝ᵥ yQ - P.b j.val := by linarith [hyQ_out j.val hjS]
      exact mul_pos hpos1 hpos2
  have hVne : (Finset.univ : Finset V).Nonempty := by
    have hc : Fintype.card V = n := by simp [hV.2]
    have hpos : 0 < Fintype.card V := hc ▸ hn
    exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hpos)
  have hsum_pos : 0 < w ⬝ᵥ (yQ - xV) := by
    rw [hdot_yQ]
    exact Finset.sum_pos (fun j _ => hterm_pos j) hVne
  have hneg_eq : w ⬝ᵥ (yQ - xV) = -(w ⬝ᵥ (xV - yQ)) := by
    rw [dotProduct_sub, dotProduct_sub]; ring
  linarith

/-! ### Part 3: Local Boolean face matrices and product with `varchenko` -/

/-- The sign-pattern polyhedron associated to a chamber `P` of `(v, c)`. -/
private def chamberPoly {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (P : Chamber v c) : Polyhedron d m where
  a := fun i => if i ∈ P.val then v i else -v i
  b := fun i => if i ∈ P.val then c i else -c i

private lemma chamberPoly_isFace_empty {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (P : Chamber v c) : (chamberPoly v c P).IsFace ∅ := by
  rcases P.2 with ⟨x, hx⟩
  refine ⟨x, fun _ h => absurd h (Finset.notMem_empty _), fun i _ => ?_⟩
  have hxi := hx i
  dsimp only [chamberPoly]
  split_ifs with hi
  · simpa [hi] using hxi
  · rw [if_neg hi] at hxi
    rw [neg_dotProduct]
    linarith

private lemma chamberPoly_isFullRank {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (hfull : ∀ u : Point d, (∀ i, v i ⬝ᵥ u = 0) → u = 0) (P : Chamber v c) :
    (chamberPoly v c P).IsFullRank := by
  intro u hu
  apply hfull u
  intro i
  have hi := hu i
  dsimp only [chamberPoly] at hi
  split_ifs at hi
  · exact hi
  · rw [neg_dotProduct, neg_eq_zero] at hi
    exact hi

private lemma chamberPoly_isSimple {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (hsg : semigeneral v c) (P : Chamber v c) :
    (chamberPoly v c P).IsSimple := by
  intro x _
  let Z := (chamberPoly v c P).zeroSet x
  have hmeet : ∀ i ∈ Z, v i ⬝ᵥ x = c i := by
    intro i hi
    have h0 : (chamberPoly v c P).a i ⬝ᵥ x = (chamberPoly v c P).b i :=
      (Finset.mem_filter.mp hi).2
    dsimp only [chamberPoly] at h0
    split_ifs at h0
    · exact h0
    · rw [neg_dotProduct] at h0; linarith
  have hli := hsg Z ⟨x, hmeet⟩
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  let g' : Z → ℝ := fun i => if i.val ∈ P.val then g i else -g i
  have hg' : ∑ i : Z, g' i • v i.val = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [g', chamberPoly]
    split_ifs <;> simp
  intro i
  have hi0 := hli g' hg' i
  dsimp only [g'] at hi0
  split_ifs at hi0
  · exact hi0
  · linarith

/-- A face of the arrangement `(v, c)` is a pair `(Z, pos)` with `Disjoint Z pos` realized by a point
`x` where `v i · x = c i` on `Z`, `v i · x > c i` on `pos`, and `v i · x < c i` outside `Z ∪ pos`. -/
private abbrev FaceData (m : ℕ) := Finset (Fin m) × Finset (Fin m)

private def faceRealized {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (F : FaceData m) : Set (Point d) :=
  {x | (∀ i ∈ F.1, v i ⬝ᵥ x = c i) ∧
       (∀ i ∈ F.2, c i < v i ⬝ᵥ x) ∧
       (∀ i, i ∉ F.1 → i ∉ F.2 → v i ⬝ᵥ x < c i)}

private def faceLeChamber {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ}
    (F : FaceData m) (P : Chamber v c) : Prop :=
  P.val \ F.1 = F.2

private lemma chamberPoly_face_iff {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (P : Chamber v c) (Z : Finset (Fin m)) :
    (chamberPoly v c P).Face Z = faceRealized v c (Z, P.val \ Z) := by
  ext x
  simp only [Polyhedron.Face, faceRealized, chamberPoly, Set.mem_ofPred_eq, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hni hns => ?_⟩
    · have h := h1 i hi
      split_ifs at h
      · exact h
      · rw [neg_dotProduct] at h; linarith
    · have h := h2 i hi.2
      rw [if_pos hi.1, if_pos hi.1] at h
      exact h
    · have h := h2 i hni
      have hnp : i ∉ P.val := fun hp => hns ⟨hp, hni⟩
      rw [if_neg hnp, if_neg hnp, neg_dotProduct] at h
      linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · split_ifs
      · exact h1 i hi
      · rw [neg_dotProduct, h1 i hi]
    · by_cases hp : i ∈ P.val
      · rw [if_pos hp, if_pos hp]; exact h2 i ⟨hp, hi⟩
      · rw [if_neg hp, if_neg hp, neg_dotProduct]
        linarith [h3 i hi (fun h => hp h.1)]

/-- Local Boolean matrix `B_F` for a face `F = (Z, pos)`: entry `(P, Q)` is `(-X)^(sep P Q)` if
`F ≤ P` and `F ≤ Q`, else `0`. -/
private noncomputable def faceMat {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (F : FaceData m) : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ) :=
  open Classical in
  fun P Q => if faceLeChamber F P ∧ faceLeChamber F Q then (-X : Polynomial ℤ) ^ sep P Q else 0

private lemma faceMat_transpose {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (F : FaceData m) : (faceMat v c F)ᵀ = faceMat v c F := by
  classical
  ext P Q
  simp only [Matrix.transpose_apply, faceMat]
  have hsep : sep Q P = sep P Q := by
    unfold sep
    rw [Finset.union_comm]
  by_cases h : faceLeChamber F P ∧ faceLeChamber F Q
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h, hsep]
  · have h' : ¬ (faceLeChamber F Q ∧ faceLeChamber F P) := fun hq => h ⟨hq.2, hq.1⟩
    rw [if_neg h', if_neg h]

/-- Fundamental local Boolean product identity: if `F = (Z, pos)` is realized and `{v i | i ∈ Z}`
is linearly independent, then `(faceMat F * varchenko v c) P Q` equals
`(1 - X^2)^|Z| * X^(sep P Q)` when `F ≤ P` and `Disjoint Z (P Δ Q)`, and `0` otherwise. -/
private lemma faceMat_mul_varchenko {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (F : FaceData m) (hreal : (faceRealized v c F).Nonempty)
    (hli : LinearIndependent ℝ (fun i : F.1 => v i.val))
    (P Q : Chamber v c) :
    (faceMat v c F * varchenko v c) P Q =
      open Classical in
      if faceLeChamber F P ∧ Disjoint F.1 ((P.val \ Q.val) ∪ (Q.val \ P.val)) then
        (1 - X ^ 2 : Polynomial ℤ) ^ F.1.card * X ^ sep P Q
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hFP : faceLeChamber F P
  · -- When F ≤ P, chambers R with F ≤ R biject with Finset F.1 (subsets of Z)!
    rcases hreal with ⟨xF, hxF1, hxF2, hxF3⟩
    have hdisjF : Disjoint F.1 F.2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact ne_of_lt (hxF2 i hi2) (hxF1 i hi1).symm
    -- For every subset T ⊆ F.1, there exists a unique chamber R with F ≤ R and R.val ∩ F.1 = T
    have hsurj_lin : ∀ s : F.1 → ℝ, ∃ u : Point d, ∀ i : F.1, v i.val ⬝ᵥ u = s i := by
      intro s
      -- Map `L : Point d →ₗ[ℝ] (F.1 → ℝ)` is surjective because transpose is injective (hli)
      let L : Point d →ₗ[ℝ] (F.1 → ℝ) :=
        { toFun := fun u i => v i.val ⬝ᵥ u
          map_add' := fun x y => by funext i; exact dotProduct_add _ _ _
          map_smul' := fun r x => by funext i; exact dotProduct_smul _ _ _ }
      have hsurj : Function.Surjective L := by
        rw [← LinearMap.range_eq_top]
        by_contra hne
        -- Find a nonzero vector in `(range L)⊥` in `EuclideanSpace`
        let nF := Fintype.card F.1
        let eF : F.1 ≃ Fin nF := Fintype.equivFin F.1
        let R_E : Submodule ℝ (EuclideanSpace ℝ (Fin nF)) :=
          Submodule.map
            ({ toFun := fun f => WithLp.toLp 2 (fun k => f (eF.symm k))
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl } : (F.1 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin nF))
            (LinearMap.range L)
        have hR_ne : R_E ≠ ⊤ := by
          intro htop
          apply hne
          rw [eq_top_iff]
          intro f _
          let f_E : EuclideanSpace ℝ (Fin nF) :=
            WithLp.toLp 2 (fun k => f (eF.symm k))
          have hf_mem : f_E ∈ R_E := htop ▸ Submodule.mem_top
          rcases hf_mem with ⟨g, hg, hgf⟩
          have heq : g = f := by
            funext i
            have h := congrArg (fun z : EuclideanSpace ℝ (Fin nF) => z (eF i)) hgf
            change g (eF.symm (eF i)) = f (eF.symm (eF i)) at h
            simpa using h
          exact heq ▸ hg
        have horth_ne : R_Eᗮ ≠ ⊥ := by
          intro hbot
          exact hR_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
        obtain ⟨α, hα_mem, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
        let g : F.1 → ℝ := fun i => α (eF i)
        have hg_ne : g ≠ 0 := by
          intro hg0
          apply hα_ne
          ext k
          have := congrFun hg0 (eF.symm k)
          simpa [g] using this
        have hdot0 : ∀ u : Point d, (∑ i : F.1, g i • v i.val) ⬝ᵥ u = 0 := by
          intro u
          rw [sum_dotProduct]
          have hLu_mem : WithLp.toLp 2 (fun k => (L u) (eF.symm k)) ∈ R_E :=
            ⟨L u, ⟨u, rfl⟩, rfl⟩
          have h0 := hα_mem _ hLu_mem
          rw [PiLp.inner_apply] at h0
          simp only [RCLike.inner_apply, conj_trivial] at h0
          rw [← h0]
          refine Fintype.sum_equiv eF _ _ fun i => ?_
          simp [g, L, smul_dotProduct, smul_eq_mul, mul_comm]
        have hsum0 : ∑ i : F.1, g i • v i.val = 0 := by
          by_contra hne0
          exact ne_of_gt (dotProduct_self_pos hne0) (hdot0 _)
        have hall0 := (Fintype.linearIndependent_iff.mp hli) g hsum0
        exact hg_ne (funext hall0)
      obtain ⟨u, hu⟩ := hsurj s
      exact ⟨u, fun i => congrFun hu i⟩
    have hreal_T : ∀ T : Finset F.1,
        ∃ R : Chamber v c, R.val = F.2 ∪ T.map (Function.Embedding.subtype _) := by
      intro T
      let s : F.1 → ℝ := fun i => if i ∈ T then 1 else -1
      obtain ⟨u, hu⟩ := hsurj_lin s
      -- Pick tiny ε > 0 preserving all strict signs outside F.1
      let out : Finset (Fin m) := Finset.univ.filter fun i => i ∉ F.1
      let bound (i : Fin m) : ℝ := |v i ⬝ᵥ xF - c i| / (2 * (|v i ⬝ᵥ u| + 1))
      let ε : ℝ := if h : out.Nonempty then out.inf' h bound else 1
      have hε : 0 < ε := by
        dsimp only [ε]
        split_ifs with h
        · rw [Finset.lt_inf'_iff]
          intro i hi
          have hni : i ∉ F.1 := (Finset.mem_filter.mp hi).2
          have hne : v i ⬝ᵥ xF - c i ≠ 0 := by
            by_cases hi2 : i ∈ F.2
            · linarith [hxF2 i hi2]
            · linarith [hxF3 i hni hi2]
          exact div_pos (abs_pos.mpr hne) (by positivity)
        · exact zero_lt_one
      refine ⟨⟨F.2 ∪ T.map (Function.Embedding.subtype _), xF + ε • u, fun i => ?_⟩, rfl⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      by_cases hi1 : i ∈ F.1
      · have hi2 : i ∉ F.2 := Finset.disjoint_left.mp hdisjF hi1
        rw [hxF1 i hi1, hu ⟨i, hi1⟩]
        by_cases hiT : ⟨i, hi1⟩ ∈ T
        · have hmem : i ∈ F.2 ∪ T.map (Function.Embedding.subtype _) :=
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨i, hi1⟩, hiT, rfl⟩)
          rw [if_pos hmem]
          simp only [s, if_pos hiT, mul_one]
          linarith
        · have hnm : i ∉ F.2 ∪ T.map (Function.Embedding.subtype _) := by
            simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
              Subtype.exists, not_or, not_exists, not_and]
            refine ⟨hi2, fun j hj hT hjeq => hiT ?_⟩
            have : (⟨j, hj⟩ : F.1) = ⟨i, hi1⟩ := Subtype.ext hjeq
            exact this ▸ hT
          rw [if_neg hnm]
          simp only [s, if_neg hiT]
          linarith
      · have hnmT : i ∉ T.map (Function.Embedding.subtype _) := by
          simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
            not_exists, not_and]
          intro j hj _ hjeq; exact hi1 (hjeq ▸ hj)
        have hi_out : i ∈ out := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩
        have hε_le : ε ≤ bound i := by
          dsimp only [ε]; rw [dif_pos ⟨i, hi_out⟩]; exact Finset.inf'_le bound hi_out
        have hmul : ε * (2 * (|v i ⬝ᵥ u| + 1)) ≤ |v i ⬝ᵥ xF - c i| :=
          (le_div_iff₀ (by positivity)).mp hε_le
        have habs_step : |ε * (v i ⬝ᵥ u)| ≤ ε * |v i ⬝ᵥ u| := by
          rw [abs_mul, abs_of_pos hε]
        by_cases hi2 : i ∈ F.2
        · rw [if_pos (Finset.mem_union_left _ hi2)]
          have hgt : 0 < v i ⬝ᵥ xF - c i := by linarith [hxF2 i hi2]
          rw [abs_of_pos hgt] at hmul
          have h1 : -(ε * (v i ⬝ᵥ u)) ≤ |ε * (v i ⬝ᵥ u)| := neg_le_abs _
          nlinarith
        · have hnm : i ∉ F.2 ∪ T.map (Function.Embedding.subtype _) := by
            simp [hi2, hnmT]
          rw [if_neg hnm]
          have hlt : v i ⬝ᵥ xF - c i < 0 := by linarith [hxF3 i hi1 hi2]
          rw [abs_of_neg hlt] at hmul
          have h1 : ε * (v i ⬝ᵥ u) ≤ |ε * (v i ⬝ᵥ u)| := le_abs_self _
          nlinarith
    -- Rewrite the sum over R as a sum over T : Finset F.1
    let toChamber (T : Finset F.1) : Chamber v c := (hreal_T T).choose
    have htoC_val : ∀ T : Finset F.1, (toChamber T).val = F.2 ∪ T.map (Function.Embedding.subtype _) :=
      fun T => (hreal_T T).choose_spec
    have htoC_le : ∀ T : Finset F.1, faceLeChamber F (toChamber T) := by
      intro T
      unfold faceLeChamber
      rw [htoC_val T]
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨h | ⟨j, hj, _, rfl⟩, hni⟩
        · exact h
        · exact absurd hj hni
      · intro hi2
        exact ⟨Or.inl hi2, Finset.disjoint_right.mp hdisjF hi2⟩
    -- Separate sep(P, R) and sep(R, Q) into F.1 and F.1ᶜ!
    have hsymm_split : ∀ (A B : Finset (Fin m)),
        ((A \ B) ∪ (B \ A)).card =
          (((A \ B) ∪ (B \ A)).filter (· ∈ F.1)).card +
            (((A \ B) ∪ (B \ A)).filter (· ∉ F.1)).card := fun A B =>
      (card_filter_add_not ((A \ B) ∪ (B \ A)) (· ∈ F.1)).symm
    let pT : Finset F.1 := Finset.univ.filter fun i : F.1 => i.val ∈ P.val
    let qT : Finset F.1 := Finset.univ.filter fun i : F.1 => i.val ∈ Q.val
    have hsep_out_PR : ∀ T : Finset F.1,
        (((P.val \ (toChamber T).val) ∪ ((toChamber T).val \ P.val)).filter (· ∉ F.1)).card = 0 := by
      intro T
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [mem_filter, mem_union, mem_sdiff] at hi
      have hP2 : P.val \ F.1 = F.2 := hFP
      have hR2 : (toChamber T).val \ F.1 = F.2 := htoC_le T
      have hiff : i ∈ P.val ↔ i ∈ (toChamber T).val := by
        have h1 : i ∈ P.val \ F.1 ↔ i ∈ F.2 := by rw [hP2]
        have h2 : i ∈ (toChamber T).val \ F.1 ↔ i ∈ F.2 := by rw [hR2]
        simp only [Finset.mem_sdiff, hi.2, not_false_eq_true, and_true] at h1 h2
        exact h1.trans h2.symm
      rcases hi.1 with ⟨hp, hr⟩ | ⟨hr, hp⟩
      · exact hr (hiff.mp hp)
      · exact hp (hiff.mpr hr)
    have hsep_out_RQ : ∀ T : Finset F.1,
        ((((toChamber T).val \ Q.val) ∪ (Q.val \ (toChamber T).val)).filter (· ∉ F.1)).card =
          (((P.val \ Q.val) ∪ (Q.val \ P.val)).filter (· ∉ F.1)).card := by
      intro T
      congr 1
      ext i
      simp only [mem_filter, mem_union, mem_sdiff]
      by_cases hi1 : i ∈ F.1
      · simp [hi1]
      · have hP2 : i ∈ P.val ↔ i ∈ F.2 := by
          have := Finset.ext_iff.mp hFP i
          simpa [Finset.mem_sdiff, hi1] using this
        have hR2 : i ∈ (toChamber T).val ↔ i ∈ F.2 := by
          have := Finset.ext_iff.mp (htoC_le T) i
          simpa [Finset.mem_sdiff, hi1] using this
        simp [hi1, hP2, hR2]
    have hsep_in_PR : ∀ T : Finset F.1,
        (((P.val \ (toChamber T).val) ∪ ((toChamber T).val \ P.val)).filter (· ∈ F.1)).card =
          ((pT \ T) ∪ (T \ pT)).card := by
      intro T
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_union, mem_sdiff] at hi
        have hiF : i ∈ F.1 := hi.2
        have hmemR : i ∈ (toChamber T).val ↔ (⟨i, hiF⟩ : F.1) ∈ T := by
          rw [htoC_val T, Finset.mem_union, Finset.mem_map]
          have hni2 : i ∉ F.2 := Finset.disjoint_left.mp hdisjF hiF
          simp only [hni2, false_or, Function.Embedding.coe_subtype, Subtype.exists]
          constructor
          · rintro ⟨j, hj, hT, rfl⟩; exact hT
          · intro hT; exact ⟨i, hiF, hT, rfl⟩
        simp only [pT, mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
        rcases hi.1 with ⟨hp, hr⟩ | ⟨hr, hp⟩
        · exact Or.inl ⟨hp, fun h => hr (hmemR.mpr h)⟩
        · exact Or.inr ⟨hmemR.mp hr, hp⟩
      · intro i₁ _ i₂ _ heq
        exact congrArg Subtype.val heq
      · intro j hj
        refine ⟨j.val, ?_, Subtype.ext rfl⟩
        have hmemR : j.val ∈ (toChamber T).val ↔ j ∈ T := by
          rw [htoC_val T, Finset.mem_union, Finset.mem_map]
          have hni2 : j.val ∉ F.2 := Finset.disjoint_left.mp hdisjF j.2
          simp only [hni2, false_or, Function.Embedding.coe_subtype, Subtype.exists]
          constructor
          · rintro ⟨k, hk, hT, hkeq⟩
            have : (⟨k, hk⟩ : F.1) = j := Subtype.ext hkeq
            exact this ▸ hT
          · intro hT; exact ⟨j.val, j.2, hT, rfl⟩
        simp only [pT, mem_union, mem_sdiff, mem_filter, mem_univ, true_and] at hj
        simp only [mem_filter, mem_union, mem_sdiff, j.2, and_true]
        rcases hj with ⟨hp, ht⟩ | ⟨ht, hp⟩
        · exact Or.inl ⟨hp, fun h => ht (hmemR.mp h)⟩
        · exact Or.inr ⟨hmemR.mpr ht, hp⟩
    have hsep_in_RQ : ∀ T : Finset F.1,
        ((((toChamber T).val \ Q.val) ∪ (Q.val \ (toChamber T).val)).filter (· ∈ F.1)).card =
          ((T \ qT) ∪ (qT \ T)).card := by
      intro T
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_union, mem_sdiff] at hi
        have hiF : i ∈ F.1 := hi.2
        have hmemR : i ∈ (toChamber T).val ↔ (⟨i, hiF⟩ : F.1) ∈ T := by
          rw [htoC_val T, Finset.mem_union, Finset.mem_map]
          have hni2 : i ∉ F.2 := Finset.disjoint_left.mp hdisjF hiF
          simp only [hni2, false_or, Function.Embedding.coe_subtype, Subtype.exists]
          constructor
          · rintro ⟨j, hj, hT, rfl⟩; exact hT
          · intro hT; exact ⟨i, hiF, hT, rfl⟩
        simp only [qT, mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
        rcases hi.1 with ⟨hr, hq⟩ | ⟨hq, hr⟩
        · exact Or.inl ⟨hmemR.mp hr, hq⟩
        · exact Or.inr ⟨hq, fun h => hr (hmemR.mpr h)⟩
      · intro i₁ _ i₂ _ heq
        exact congrArg Subtype.val heq
      · intro j hj
        refine ⟨j.val, ?_, Subtype.ext rfl⟩
        have hmemR : j.val ∈ (toChamber T).val ↔ j ∈ T := by
          rw [htoC_val T, Finset.mem_union, Finset.mem_map]
          have hni2 : j.val ∉ F.2 := Finset.disjoint_left.mp hdisjF j.2
          simp only [hni2, false_or, Function.Embedding.coe_subtype, Subtype.exists]
          constructor
          · rintro ⟨k, hk, hT, hkeq⟩
            have : (⟨k, hk⟩ : F.1) = j := Subtype.ext hkeq
            exact this ▸ hT
          · intro hT; exact ⟨j.val, j.2, hT, rfl⟩
        simp only [qT, mem_union, mem_sdiff, mem_filter, mem_univ, true_and] at hj
        simp only [mem_filter, mem_union, mem_sdiff, j.2, and_true]
        rcases hj with ⟨ht, hq⟩ | ⟨hq, ht⟩
        · exact Or.inl ⟨hmemR.mpr ht, hq⟩
        · exact Or.inr ⟨hq, fun h => ht (hmemR.mp h)⟩
    -- Reindex the matrix product sum over R with F ≤ R to T : Finset F.1
    have hsum_R : (∑ R : Chamber v c, faceMat v c F P R * varchenko v c R Q) =
        ∑ T : Finset F.1,
          (-X : Polynomial ℤ) ^ ((pT \ T) ∪ (T \ pT)).card *
            (X ^ ((T \ qT) ∪ (qT \ T)).card *
              X ^ (((P.val \ Q.val) ∪ (Q.val \ P.val)).filter (· ∉ F.1)).card) := by
      have hfilt : (∑ R : Chamber v c, faceMat v c F P R * varchenko v c R Q) =
          ∑ R ∈ Finset.univ.filter (fun R : Chamber v c => faceLeChamber F R),
            (-X : Polynomial ℤ) ^ sep P R * X ^ sep R Q := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun R _ => ?_
        simp only [faceMat, varchenko, hFP, true_and]
        split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_nbij' (fun R => Finset.univ.filter fun i : F.1 => i.val ∈ R.val)
        toChamber ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro T _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoC_le T⟩
      · intro R hR
        have hFR : faceLeChamber F R := (Finset.mem_filter.mp hR).2
        apply Subtype.ext
        rw [htoC_val]
        ext i
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coe_subtype, Subtype.exists]
        by_cases hi1 : i ∈ F.1
        · have hni2 : i ∉ F.2 := Finset.disjoint_left.mp hdisjF hi1
          simp only [hni2, false_or]
          constructor
          · rintro ⟨j, hj, hjR, rfl⟩; exact hjR
          · intro hiR; exact ⟨i, hi1, hiR, rfl⟩
        · have hiff : i ∈ R.val ↔ i ∈ F.2 := by
            have := Finset.ext_iff.mp hFR i
            simpa [Finset.mem_sdiff, hi1] using this
          constructor
          · rintro (hi2 | ⟨j, hj, _, rfl⟩)
            · exact hiff.mpr hi2
            · exact absurd hj hi1
          · intro hiR; exact Or.inl (hiff.mp hiR)
      · intro T _
        ext j
        simp only [mem_filter, mem_univ, true_and]
        rw [htoC_val T, Finset.mem_union, Finset.mem_map]
        have hni2 : j.val ∉ F.2 := Finset.disjoint_left.mp hdisjF j.2
        simp only [hni2, false_or, Function.Embedding.coe_subtype, Subtype.exists]
        constructor
        · rintro ⟨k, hk, hT, hkeq⟩
          have : (⟨k, hk⟩ : F.1) = j := Subtype.ext hkeq
          exact this ▸ hT
        · intro hT; exact ⟨j.val, j.2, hT, rfl⟩
      · intro R hR
        have hFR : faceLeChamber F R := (Finset.mem_filter.mp hR).2
        let T : Finset F.1 := Finset.univ.filter fun i : F.1 => i.val ∈ R.val
        have hR_eq : toChamber T = R := by
          apply Subtype.ext
          rw [htoC_val]
          ext i
          simp only [T, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coe_subtype, Subtype.exists]
          by_cases hi1 : i ∈ F.1
          · have hni2 : i ∉ F.2 := Finset.disjoint_left.mp hdisjF hi1
            simp only [hni2, false_or]
            constructor
            · rintro ⟨j, hj, hjR, rfl⟩; exact hjR
            · intro hiR; exact ⟨i, hi1, hiR, rfl⟩
          · have hiff : i ∈ R.val ↔ i ∈ F.2 := by
              have := Finset.ext_iff.mp hFR i
              simpa [Finset.mem_sdiff, hi1] using this
            constructor
            · rintro (hi2 | ⟨j, hj, _, rfl⟩)
              · exact hiff.mpr hi2
              · exact absurd hj hi1
            · intro hiR; exact Or.inl (hiff.mp hiR)
        conv_lhs => rw [← hR_eq]
        unfold sep
        rw [hsymm_split P.val (toChamber T).val, hsep_out_PR T, add_zero, hsep_in_PR T,
          hsymm_split (toChamber T).val Q.val, hsep_in_RQ T, hsep_out_RQ T, pow_add]
    rw [hsum_R]
    -- Factor out the outer power of X and evaluate the Boolean hypercube sum via Finset.prod_add
    have hfactor :
        (∑ T : Finset F.1, (-X : Polynomial ℤ) ^ ((pT \ T) ∪ (T \ pT)).card *
          (X ^ ((T \ qT) ∪ (qT \ T)).card *
            X ^ (((P.val \ Q.val) ∪ (Q.val \ P.val)).filter (· ∉ F.1)).card)) =
        (∑ T : Finset F.1, (-X : Polynomial ℤ) ^ ((pT \ T) ∪ (T \ pT)).card *
          X ^ ((T \ qT) ∪ (qT \ T)).card) *
          X ^ (((P.val \ Q.val) ∪ (Q.val \ P.val)).filter (· ∉ F.1)).card := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [hfactor]
    -- Boolean product identity via Finset.prod_add
    let f1 : F.1 → Polynomial ℤ := fun i =>
      (if i ∈ pT then 1 else -X) * (if i ∈ qT then 1 else X)
    let f0 : F.1 → Polynomial ℤ := fun i =>
      (if i ∈ pT then -X else 1) * (if i ∈ qT then X else 1)
    have hbool_term : ∀ T : Finset F.1,
        (-X : Polynomial ℤ) ^ ((pT \ T) ∪ (T \ pT)).card *
            X ^ ((T \ qT) ∪ (qT \ T)).card =
          (∏ i ∈ T, f1 i) * (∏ i ∈ Finset.univ \ T, f0 i) := by
      intro T
      have hprod_p : (-X : Polynomial ℤ) ^ ((pT \ T) ∪ (T \ pT)).card =
          (∏ i ∈ T, if i ∈ pT then (1 : Polynomial ℤ) else -X) *
            (∏ i ∈ Finset.univ \ T, if i ∈ pT then -X else 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
          Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_add]
        congr 1
        rw [Finset.card_union_of_disjoint disjoint_sdiff_sdiff, add_comm]
        congr 1
        · congr 1; ext i; simp
        · congr 1; ext i; simp [and_comm]
      have hprod_q : (X : Polynomial ℤ) ^ ((T \ qT) ∪ (qT \ T)).card =
          (∏ i ∈ T, if i ∈ qT then (1 : Polynomial ℤ) else X) *
            (∏ i ∈ Finset.univ \ T, if i ∈ qT then X else 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
          Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_add]
        congr 1
        rw [Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
        congr 1
        · congr 1; ext i; simp
        · congr 1; ext i; simp [and_comm]
      rw [hprod_p, hprod_q]
      simp only [f1, f0, Finset.prod_mul_distrib]
      ring
    have hbool_sum :
        (∑ T : Finset F.1, (-X : Polynomial ℤ) ^ ((pT \ T) ∪ (T \ pT)).card *
          X ^ ((T \ qT) ∪ (qT \ T)).card) =
        ∏ i : F.1, (f1 i + f0 i) := by
      simp_rw [hbool_term]
      rw [Finset.prod_add]
      refine Finset.sum_nbij' id id ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
      · intro _ _; exact Finset.mem_univ _
      · intro _ _; rfl
      · intro _ _; rfl
      · intro _ _; rfl
    rw [hbool_sum]
    have hdisj_iff : Disjoint F.1 ((P.val \ Q.val) ∪ (Q.val \ P.val)) ↔ pT = qT := by
      rw [Finset.disjoint_left, Finset.ext_iff]
      simp only [pT, qT, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
      constructor
      · intro h j
        have hj := h j.2
        tauto
      · intro h i hi hdiff
        have := h ⟨i, hi⟩
        tauto
    by_cases hdisj : Disjoint F.1 ((P.val \ Q.val) ∪ (Q.val \ P.val))
    · rw [if_pos ⟨hFP, hdisj⟩]
      have hpq : pT = qT := hdisj_iff.mp hdisj
      have hterm_eq : ∀ i : F.1, f1 i + f0 i = 1 - X ^ 2 := by
        intro i
        dsimp only [f1, f0]
        rw [hpq]
        by_cases hi : i ∈ qT <;> simp [hi] <;> ring
      rw [Finset.prod_congr rfl (fun i _ => hterm_eq i), Finset.prod_const, Finset.card_univ,
        Fintype.card_coe]
      have hout_eq : (((P.val \ Q.val) ∪ (Q.val \ P.val)).filter (· ∉ F.1)).card = sep P Q := by
        unfold sep
        congr 1
        rw [Finset.filter_eq_self]
        intro i hi
        exact Finset.disjoint_right.mp hdisj hi
      rw [hout_eq]
    · rw [if_neg (fun h => hdisj h.2)]
      have hpq : pT ≠ qT := mt hdisj_iff.mpr hdisj
      have hex_i : ∃ i : F.1, f1 i + f0 i = 0 := by
        by_contra hall
        push Not at hall
        apply hpq
        ext i
        have hi := hall i
        dsimp only [f1, f0] at hi
        by_cases hp : i ∈ pT <;> by_cases hq : i ∈ qT
        · simp [hp, hq]
        · exfalso; apply hi; simp [hp, hq]
        · exfalso; apply hi; simp [hp, hq]
        · simp [hp, hq]
      rcases hex_i with ⟨i₀, hi₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, zero_mul]
  · -- When ¬ faceLeChamber F P, entire row P of faceMat is 0
    rw [if_neg (fun h => hFP h.1)]
    refine Finset.sum_eq_zero fun R _ => ?_
    simp [faceMat, hFP]

/-! ### Part 4: Forward direction (`semigeneral → ∃ W`) -/

private def faceClosedRealized {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (F : FaceData m) : Set (Point d) :=
  {x | (∀ i ∈ F.1, v i ⬝ᵥ x = c i) ∧
       (∀ i ∈ F.2, c i ≤ v i ⬝ᵥ x) ∧
       (∀ i, i ∉ F.1 → i ∉ F.2 → v i ⬝ᵥ x ≤ c i)}

private def isBddArrFace {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (F : FaceData m) : Prop :=
  (faceRealized v c F).Nonempty ∧ Bornology.IsBounded (faceClosedRealized v c F)

private lemma chamberPoly_closedFace_iff {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (P : Chamber v c) (Z : Finset (Fin m)) :
    (chamberPoly v c P).ClosedFace Z = faceClosedRealized v c (Z, P.val \ Z) := by
  ext x
  simp only [Polyhedron.ClosedFace, faceClosedRealized, chamberPoly, Set.mem_ofPred_eq,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hni hns => ?_⟩
    · have h := h1 i hi
      split_ifs at h
      · exact h
      · rw [neg_dotProduct] at h; linarith
    · have h := h2 i hi.2
      rw [if_pos hi.1, if_pos hi.1] at h
      exact h
    · have h := h2 i hni
      have hnp : i ∉ P.val := fun hp => hns ⟨hp, hni⟩
      rw [if_neg hnp, if_neg hnp, neg_dotProduct] at h
      linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · split_ifs
      · exact h1 i hi
      · rw [neg_dotProduct, h1 i hi]
    · by_cases hp : i ∈ P.val
      · rw [if_pos hp, if_pos hp]; exact h2 i ⟨hp, hi⟩
      · rw [if_neg hp, if_neg hp, neg_dotProduct]
        linarith [h3 i hi (fun h => hp h.1)]

private lemma semigeneral_fullRank_exists_W {r m : ℕ} (hr : 0 < r)
    (v : Fin m → Point r) (c : Fin m → ℝ)
    (hfull : ∀ u : Point r, (∀ i, v i ⬝ᵥ u = 0) → u = 0)
    (hsg : semigeneral v c) :
    ∃ W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ),
      W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ r) • (1 : Matrix _ _ _) := by
  classical
  let bddFaces : Finset (FaceData m) := Finset.univ.filter fun F => isBddArrFace v c F
  let W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ) :=
    ∑ F ∈ bddFaces,
      (((-1 : Polynomial ℤ) ^ (r - F.1.card) * (1 - X ^ 2 : Polynomial ℤ) ^ (r - F.1.card)) •
        faceMat v c F)
  refine ⟨W, ?_⟩
  ext P Q
  simp only [W, Finset.sum_mul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  have hterm : ∀ F ∈ bddFaces,
      (-1 : Polynomial ℤ) ^ (r - F.1.card) * (1 - X ^ 2 : Polynomial ℤ) ^ (r - F.1.card) *
        (faceMat v c F * varchenko v c) P Q =
      if faceLeChamber F P ∧ Disjoint F.1 ((P.val \ Q.val) ∪ (Q.val \ P.val)) then
        (-1 : Polynomial ℤ) ^ (r - F.1.card) * ((1 - X ^ 2 : Polynomial ℤ) ^ r * X ^ sep P Q)
      else 0 := by
    intro F hF
    have hFb : isBddArrFace v c F := (Finset.mem_filter.mp hF).2
    have hli : LinearIndependent ℝ (fun i : F.1 => v i.val) := by
      rcases hFb.1 with ⟨x, hx1, _, _⟩
      exact hsg F.1 ⟨x, hx1⟩
    have hle_r : F.1.card ≤ r := by
      have := hli.fintype_card_le_finrank
      simpa using this
    rw [faceMat_mul_varchenko v c F hFb.1 hli P Q]
    split_ifs with hcond
    · calc (-1 : Polynomial ℤ) ^ (r - F.1.card) * (1 - X ^ 2 : Polynomial ℤ) ^ (r - F.1.card) *
            ((1 - X ^ 2 : Polynomial ℤ) ^ F.1.card * X ^ sep P Q)
          = (-1 : Polynomial ℤ) ^ (r - F.1.card) *
            (((1 - X ^ 2 : Polynomial ℤ) ^ (r - F.1.card) * (1 - X ^ 2 : Polynomial ℤ) ^ F.1.card) *
              X ^ sep P Q) := by ring
        _ = (-1 : Polynomial ℤ) ^ (r - F.1.card) *
            ((1 - X ^ 2 : Polynomial ℤ) ^ r * X ^ sep P Q) := by
            rw [← pow_add, Nat.sub_add_cancel hle_r]
    · simp
  rw [Finset.sum_congr rfl hterm]
  let S : Finset (Fin m) := (P.val \ Q.val) ∪ (Q.val \ P.val)
  let Zset : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun Z => (chamberPoly v c P).IsBddFace Z ∧ Disjoint Z S
  have hsum_Z :
      (∑ F ∈ bddFaces,
        if faceLeChamber F P ∧ Disjoint F.1 S then
          (-1 : Polynomial ℤ) ^ (r - F.1.card) * ((1 - X ^ 2 : Polynomial ℤ) ^ r * X ^ sep P Q)
        else 0) =
      (∑ Z ∈ Zset, (-1 : Polynomial ℤ) ^ (r - Z.card)) *
        ((1 - X ^ 2 : Polynomial ℤ) ^ r * X ^ sep P Q) := by
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_nbij' (fun F => F.1) (fun Z => (Z, P.val \ Z)) ?_ ?_ ?_ ?_ ?_
    · intro F hF
      simp only [bddFaces, Zset, mem_filter, mem_univ, true_and] at hF ⊢
      have hF2 : F.2 = P.val \ F.1 := hF.2.1.symm
      have hFeq : F = (F.1, P.val \ F.1) := Prod.ext rfl hF2
      refine ⟨⟨?_, ?_⟩, hF.2.2⟩
      · unfold Polyhedron.IsFace; rw [chamberPoly_face_iff]; exact hFeq ▸ hF.1.1
      · rw [chamberPoly_closedFace_iff]; exact hFeq ▸ hF.1.2
    · intro Z hZ
      simp only [bddFaces, Zset, mem_filter, mem_univ, true_and] at hZ ⊢
      refine ⟨⟨?_, ?_⟩, rfl, hZ.2⟩
      · rw [← chamberPoly_face_iff]; exact hZ.1.1
      · rw [← chamberPoly_closedFace_iff]; exact hZ.1.2
    · intro F hF
      simp only [mem_filter] at hF
      exact Prod.ext rfl hF.2.1
    · intro _ _; rfl
    · intro _ _; rfl
  rw [hsum_Z]
  -- Cast the integer Euler sum to Polynomial ℤ
  have hcast_sum : (∑ Z ∈ Zset, (-1 : Polynomial ℤ) ^ (r - Z.card)) =
      Polynomial.C (∑ Z ∈ Zset, (-1 : ℤ) ^ (r - Z.card)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun Z _ => by simp
  rw [hcast_sum]
  by_cases hPQ : P = Q
  · subst hPQ
    have hS_empty : S = ∅ := by simp [S]
    have hZset_eq : Zset = Finset.univ.filter (fun Z => (chamberPoly v c P).IsBddFace Z) := by
      ext Z; simp [Zset, hS_empty]
    have heuler : (∑ Z ∈ Zset, (-1 : ℤ) ^ (r - Z.card)) = 1 := by
      rw [hZset_eq]
      exact (chamberPoly v c P).master_euler_one
        (chamberPoly_isFullRank v c hfull P)
        (chamberPoly_isSimple v c hsg P)
        (chamberPoly_isFace_empty v c P)
    have hsep0 : sep P P = 0 := by simp [sep]
    simp [heuler, hsep0]
  · rw [if_neg hPQ, mul_zero]
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hPQ
      apply Subtype.ext
      ext i
      have hi := Finset.notMem_empty i
      rw [← hempty] at hi
      simp only [S, mem_union, mem_sdiff, not_or, not_and, not_not] at hi
      exact ⟨hi.1, hi.2⟩
    rcases Q.2 with ⟨yQ, hyQ⟩
    have hyQ_in : ∀ i ∈ S, (chamberPoly v c P).a i ⬝ᵥ yQ < (chamberPoly v c P).b i := by
      intro i hi
      simp only [S, mem_union, mem_sdiff] at hi
      have hqi := hyQ i
      dsimp only [chamberPoly]
      rcases hi with ⟨hp, hq⟩ | ⟨hq, hp⟩
      · rw [if_pos hp, if_pos hp]; rw [if_neg hq] at hqi; exact hqi
      · rw [if_neg hp, if_neg hp, neg_dotProduct]; rw [if_pos hq] at hqi; linarith
    have hyQ_out : ∀ i ∉ S, (chamberPoly v c P).b i < (chamberPoly v c P).a i ⬝ᵥ yQ := by
      intro i hi
      simp only [S, mem_union, mem_sdiff, not_or, not_and, not_not] at hi
      have hqi := hyQ i
      dsimp only [chamberPoly]
      by_cases hp : i ∈ P.val
      · have hq : i ∈ Q.val := hi.1 hp
        rw [if_pos hp, if_pos hp]; rw [if_pos hq] at hqi; exact hqi
      · have hq : i ∉ Q.val := fun hq => hp (hi.2 hq)
        rw [if_neg hp, if_neg hp, neg_dotProduct]; rw [if_neg hq] at hqi; linarith
    have heuler : (∑ Z ∈ Zset, (-1 : ℤ) ^ (r - Z.card)) = 0 :=
      (chamberPoly v c P).master_euler_zero hr
        (chamberPoly_isFullRank v c hfull P)
        (chamberPoly_isSimple v c hsg P)
        hSne hyQ_in hyQ_out
    rw [heuler, map_zero, zero_mul]

private lemma semigeneral_imp_exists_W {d m : ℕ} (_hd : 0 < d)
    (v : Fin m → Point d) (c : Fin m → ℝ) (hv : ∀ i, v i ≠ 0) (hsg : semigeneral v c) :
    ∃ W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ),
      W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ d) • (1 : Matrix _ _ _) := by
  classical
  obtain ⟨r, π, ι, v', hr_le, hπι, hdot1, hdot2, _, hfull, hli⟩ := exists_lineality_proj v
  by_cases hr0 : r = 0
  · -- When r = 0, m must be 0 because every v i ≠ 0
    have hm0 : ∀ i : Fin m, False := by
      intro i
      have h0 : v' i = 0 := by
        funext k
        exact Fin.elim0 (hr0 ▸ k)
      have hdot0 : v i ⬝ᵥ v i = 0 := by rw [← hdot1 i (v i), h0, zero_dotProduct]
      exact ne_of_gt (dotProduct_self_pos (hv i)) hdot0
    have hsub : Subsingleton (Chamber v c) := by
      constructor
      intro P Q
      apply Subtype.ext
      ext i
      exact (hm0 i).elim
    refine ⟨((1 - X ^ 2 : Polynomial ℤ) ^ d) • 1, ?_⟩
    ext P Q
    have hPQ : P = Q := Subsingleton.elim P Q
    subst hPQ
    have hV : varchenko v c = 1 := by
      ext A B
      have hAB : A = B := Subsingleton.elim A B
      subst hAB
      simp [varchenko, sep]
    rw [hV, mul_one]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hsg' : semigeneral v' c := by
      intro I ⟨y, hy⟩
      have hmeet : ∀ i ∈ I, v i ⬝ᵥ ι y = c i := fun i hi => by rw [hdot2]; exact hy i hi
      exact (hli I).mp (hsg I ⟨ι y, hmeet⟩)
    obtain ⟨W', hW'⟩ := semigeneral_fullRank_exists_W hr_pos v' c hfull hsg'
    -- Transport W' back across the equivalence `Chamber v c ≃ Chamber v' c`
    let toC' : Chamber v c → Chamber v' c := fun P =>
      ⟨P.val, by rcases P.2 with ⟨x, hx⟩; exact ⟨π x, fun i => by simpa [hdot1] using hx i⟩⟩
    let ofC' : Chamber v' c → Chamber v c := fun P' =>
      ⟨P'.val, by rcases P'.2 with ⟨y, hy⟩; exact ⟨ι y, fun i => by simpa [hdot2] using hy i⟩⟩
    let eC : Chamber v c ≃ Chamber v' c :=
      { toFun := toC'
        invFun := ofC'
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let W0 : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ) := fun P Q => W' (eC P) (eC Q)
    let W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ) :=
      ((1 - X ^ 2 : Polynomial ℤ) ^ (d - r)) • W0
    refine ⟨W, ?_⟩
    apply Matrix.ext
    intro P Q
    have hV_eq : ∀ A B : Chamber v c, varchenko v c A B = varchenko v' c (eC A) (eC B) :=
      fun _ _ => rfl
    dsimp only [W]
    rw [Matrix.smul_mul]
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Matrix.one_apply]
    dsimp only [W0]
    simp_rw [hV_eq]
    have hsum_eq : (∑ R : Chamber v c, W' (eC P) (eC R) * varchenko v' c (eC R) (eC Q)) =
        (W' * varchenko v' c) (eC P) (eC Q) := by
      rw [Matrix.mul_apply]
      exact Fintype.sum_equiv eC _ _ fun _ => rfl
    rw [hsum_eq, hW']
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, EmbeddingLike.apply_eq_iff_eq]
    by_cases hPQ : P = Q
    · rw [if_pos hPQ, mul_one, mul_one, ← pow_add, Nat.sub_add_cancel hr_le]
    · rw [if_neg hPQ, mul_zero, mul_zero, mul_zero]

/-! ### Part 5: Backward direction (`∃ W → semigeneral`) -/

private def oppChamber {d k : ℕ} (v : Fin k → Point d) (P : Chamber v 0) : Chamber v 0 :=
  ⟨Finset.univ \ P.val, by
    rcases P.2 with ⟨x, hx⟩
    refine ⟨-x, fun i => ?_⟩
    have hxi := hx i
    simp only [Pi.zero_apply, dotProduct_neg, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxi ⊢
    by_cases hi : i ∈ P.val
    · rw [if_pos hi] at hxi; rw [if_neg (not_not.mpr hi)]; linarith
    · rw [if_neg hi] at hxi; rw [if_pos hi]; linarith⟩

private lemma oppChamber_invol {d k : ℕ} (v : Fin k → Point d) (P : Chamber v 0) :
    oppChamber v (oppChamber v P) = P := by
  apply Subtype.ext
  ext i
  simp [oppChamber]

private lemma sep_oppChamber {d k : ℕ} (v : Fin k → Point d) (P : Chamber v 0) :
    sep P (oppChamber v P) = k := by
  unfold sep oppChamber
  have h1 : (P.val \ (Finset.univ \ P.val)) ∪ ((Finset.univ \ P.val) \ P.val) = Finset.univ := by
    ext i; simp
  rw [h1, Finset.card_univ, Fintype.card_fin]

private lemma exists_chamber_central {r k : ℕ} (v : Fin k → Point r) (hv : ∀ i, v i ≠ 0) :
    Nonempty (Chamber v 0) := by
  classical
  let U : Finset (Point r) := Finset.univ.image v
  have hU : ∀ u ∈ U, u ≠ 0 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    exact hv i
  obtain ⟨ξ, hξ⟩ := exists_dotProduct_ne_zero U hU
  let P : Finset (Fin k) := Finset.univ.filter fun i => 0 < v i ⬝ᵥ ξ
  refine ⟨⟨P, ξ, fun i => ?_⟩⟩
  have hne : v i ⬝ᵥ ξ ≠ 0 := hξ (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
  simp only [Pi.zero_apply]
  by_cases hi : 0 < v i ⬝ᵥ ξ
  · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]; exact hi
  · rw [if_neg (by simp [P, hi])]; exact lt_of_le_of_ne (le_of_not_gt hi) hne

open Classical in
/-- Central minimal non-semigeneral arrangement Euler identity via cross-section slicing to `ℝ^(r-1)`. -/
private lemma central_cone_euler {r k : ℕ} (hr : 2 ≤ r) (v : Fin k → Point r)
    (hfull : ∀ u : Point r, (∀ i, v i ⬝ᵥ u = 0) → u = 0)
    (hmin : ∀ y : Point r, y ≠ 0 →
      LinearIndependent ℝ (fun j : (Finset.univ.filter fun i : Fin k => v i ⬝ᵥ y = 0) => v j.val))
    (P Q : Chamber v 0) :
    let a : Fin k → Point r := fun i => if i ∈ P.val then v i else -v i
    let isNZFace (Z : Finset (Fin k)) : Prop :=
      ∃ x : Point r, x ≠ 0 ∧ (∀ i ∈ Z, a i ⬝ᵥ x = 0) ∧ (∀ i ∉ Z, 0 < a i ⬝ᵥ x)
    let S : Finset (Fin k) := (P.val \ Q.val) ∪ (Q.val \ P.val)
    (∑ Z ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun Z => isNZFace Z ∧ Disjoint Z S),
        (-1 : ℤ) ^ (r - 1 - Z.card)) =
      if Q = P then 1 else if Q = oppChamber v P then (-1 : ℤ) ^ (r - 1) else 0 := by
  intro a isNZFace S
  have ha_full : ∀ u : Point r, (∀ i, a i ⬝ᵥ u = 0) → u = 0 := by
    intro u hu
    apply hfull u
    intro i
    have hi := hu i
    dsimp only [a] at hi
    split_ifs at hi
    · exact hi
    · rw [neg_dotProduct, neg_eq_zero] at hi; exact hi
  rcases P.2 with ⟨xP, hxP⟩
  have ha_xP : ∀ i : Fin k, 0 < a i ⬝ᵥ xP := by
    intro i
    have h := hxP i
    dsimp only [a]
    simp only [Pi.zero_apply] at h
    split_ifs with hi
    · rw [if_pos hi] at h; exact h
    · rw [if_neg hi] at h; rw [neg_dotProduct]; linarith
  have hxP_ne : xP ≠ 0 := by
    intro h0
    have hkn : k ≠ 0 := by
      intro hk0
      have h1 : (fun _ : Fin r => (1 : ℝ)) = 0 := hfull _ (fun i => Fin.elim0 (hk0 ▸ i))
      have h2 := congrFun h1 ⟨0, by omega⟩
      norm_num at h2
    have hpos := ha_xP ⟨0, Nat.pos_of_ne_zero hkn⟩
    rw [h0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  by_cases hQopp : Q = oppChamber v P
  · have hQneP : Q ≠ P := by
      rw [hQopp]
      intro heq
      have hkn : k ≠ 0 := by
        intro hk0
        have h1 : (fun _ : Fin r => (1 : ℝ)) = 0 := hfull _ (fun i => Fin.elim0 (hk0 ▸ i))
        have h2 := congrFun h1 ⟨0, by omega⟩
        norm_num at h2
      let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hkn⟩
      have h := Finset.ext_iff.mp (congrArg Subtype.val heq) i₀
      simp only [oppChamber, Finset.mem_sdiff, Finset.mem_univ, true_and] at h
      tauto
    rw [if_neg hQneP, if_pos hQopp]
    have hS_univ : S = Finset.univ := by
      ext i; simp [S, hQopp, oppChamber]
    have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (fun Z => isNZFace Z ∧ Disjoint Z S) =
        {∅} := by
      ext Z
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hS_univ,
        Finset.disjoint_iff_inter_eq_empty, Finset.inter_univ]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨⟨xP, hxP_ne, fun _ h => absurd h (Finset.notMem_empty _), fun i _ => ha_xP i⟩, rfl⟩
    rw [hfilt, Finset.sum_singleton, Finset.card_empty, Nat.sub_zero]
  · -- Case Q = P or (Q ≠ P ∧ Q ≠ oppChamber v P): slice the cone by hyperplane w_slice ⬝ᵥ x = 1!
    have hrec_sum : ∀ u : Point r, u ≠ 0 → (∀ i, 0 ≤ a i ⬝ᵥ u) → 0 < (∑ i : Fin k, a i) ⬝ᵥ u := by
      intro u hu hge
      rw [sum_dotProduct]
      have hex : ∃ i, a i ⬝ᵥ u ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (ha_full u hall)
      rcases hex with ⟨i₀, hi₀⟩
      exact Finset.sum_pos' (fun i _ => hge i)
        ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hge i₀) (Ne.symm hi₀)⟩
    rcases Q.2 with ⟨xQ, hxQ⟩
    have hxQ_signs : (∀ i ∈ S, a i ⬝ᵥ xQ < 0) ∧ (∀ i ∉ S, 0 < a i ⬝ᵥ xQ) := by
      constructor
      · intro i hi
        simp only [S, mem_union, mem_sdiff] at hi
        have hqi := hxQ i; simp only [Pi.zero_apply] at hqi
        dsimp only [a]
        rcases hi with ⟨hp, hq⟩ | ⟨hq, hp⟩
        · rw [if_pos hp]; rw [if_neg hq] at hqi; exact hqi
        · rw [if_neg hp, neg_dotProduct]; rw [if_pos hq] at hqi; linarith
      · intro i hi
        simp only [S, mem_union, mem_sdiff, not_or, not_and, not_not] at hi
        have hqi := hxQ i; simp only [Pi.zero_apply] at hqi
        dsimp only [a]
        by_cases hp : i ∈ P.val
        · rw [if_pos hp]; rw [if_pos (hi.1 hp)] at hqi; exact hqi
        · have hq : i ∉ Q.val := fun hq => hp (hi.2 hq)
          rw [if_neg hp, neg_dotProduct]; rw [if_neg hq] at hqi; linarith
    -- Choose w_slice positive on cone \ {0} AND w_slice ⬝ᵥ xQ > 0
    obtain ⟨w_slice, hw_cone, hw_xQ⟩ :
        ∃ w_slice : Point r,
          (∀ u : Point r, u ≠ 0 → (∀ i, 0 ≤ a i ⬝ᵥ u) → 0 < w_slice ⬝ᵥ u) ∧
          0 < w_slice ⬝ᵥ xQ := by
      have hex_same : ∃ j₀ : Fin k, j₀ ∉ S := by
        by_contra hall
        push Not at hall
        apply hQopp
        apply Subtype.ext
        ext i
        have hi := hall i
        simp only [S, mem_union, mem_sdiff] at hi
        simp only [oppChamber, mem_sdiff, mem_univ, true_and]
        tauto
      rcases hex_same with ⟨j₀, hj₀⟩
      have haj₀ : 0 < a j₀ ⬝ᵥ xQ := hxQ_signs.2 j₀ hj₀
      let w₁ : Point r := ∑ i : Fin k, a i
      let M : ℝ := (|w₁ ⬝ᵥ xQ| + 1) / (a j₀ ⬝ᵥ xQ)
      have hM : 0 < M := div_pos (by positivity) haj₀
      refine ⟨M • a j₀ + w₁, fun u hu hge => ?_, ?_⟩
      · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        have h1 : 0 ≤ M * (a j₀ ⬝ᵥ u) := mul_nonneg hM.le (hge j₀)
        linarith [hrec_sum u hu hge]
      · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        have h1 : M * (a j₀ ⬝ᵥ xQ) = |w₁ ⬝ᵥ xQ| + 1 := div_mul_cancel₀ _ haj₀.ne'
        have h2 : -(w₁ ⬝ᵥ xQ) ≤ |w₁ ⬝ᵥ xQ| := neg_le_abs _
        linarith
    have hw_ne : w_slice ≠ 0 := by
      intro h0
      have h := hw_cone xP hxP_ne (fun i => (ha_xP i).le)
      rw [h0, zero_dotProduct] at h
      exact lt_irrefl 0 h
    -- Build orthonormal basis of H₀ = (ℝ w_slice)⊥ in EuclideanSpace ℝ (Fin r)
    let wE : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 w_slice
    have hwE_ne : wE ≠ 0 := fun h => hw_ne (congrArg WithLp.ofLp h)
    let H₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := (Submodule.span ℝ {wE})ᗮ
    have hfin_H₀ : Module.finrank ℝ H₀ = r - 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {wE})
      have hspan1 : Module.finrank ℝ (Submodule.span ℝ {wE}) = 1 := finrank_span_singleton hwE_ne
      rw [finrank_euclideanSpace_fin, hspan1] at hsum
      dsimp only [H₀]
      omega
    let bH : OrthonormalBasis (Fin (r - 1)) ℝ H₀ :=
      (stdOrthonormalBasis ℝ H₀).reindex (Fintype.equivFinOfCardEq (by simp [hfin_H₀]))
    let p₀ : Point r := (w_slice ⬝ᵥ w_slice)⁻¹ • w_slice
    have hwp₀ : w_slice ⬝ᵥ p₀ = 1 := by
      simp only [p₀, dotProduct_smul, smul_eq_mul]
      exact inv_mul_cancel₀ (ne_of_gt (dotProduct_self_pos hw_ne))
    let eVec (t : Fin (r - 1)) : Point r := WithLp.ofLp (bH t : EuclideanSpace ℝ (Fin r))
    have hwe : ∀ t : Fin (r - 1), w_slice ⬝ᵥ eVec t = 0 := by
      intro t
      rw [dotProduct_eq_inner_euclid]
      have hmem : (bH t : EuclideanSpace ℝ (Fin r)) ∈ H₀ := (bH t).2
      exact hmem wE (Submodule.subset_span (Set.mem_singleton wE))
    -- Affine embedding φ : Point (r - 1) → {x | w_slice ⬝ᵥ x = 1} and its inverse ψ
    let φ (z : Point (r - 1)) : Point r := p₀ + ∑ t : Fin (r - 1), z t • eVec t
    let ψ (x : Point r) : Point (r - 1) := fun t => eVec t ⬝ᵥ (x - p₀)
    have hwφ : ∀ z : Point (r - 1), w_slice ⬝ᵥ φ z = 1 := by
      intro z
      dsimp only [φ]
      rw [dotProduct_add, hwp₀, dotProduct_sum]
      have h0 : (∑ t : Fin (r - 1), w_slice ⬝ᵥ (z t • eVec t)) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [dotProduct_smul, hwe t, smul_zero]
      rw [h0, add_zero]
    have hφψ : ∀ x : Point r, w_slice ⬝ᵥ x = 1 → φ (ψ x) = x := by
      intro x hx
      have hmem : WithLp.toLp 2 (x - p₀) ∈ H₀ := by
        intro u hu
        rcases Submodule.mem_span_singleton.mp hu with ⟨α, rfl⟩
        rw [inner_smul_left, RCLike.conj_to_real]
        have hdot : @inner ℝ (EuclideanSpace ℝ (Fin r)) _ wE (WithLp.toLp 2 (x - p₀)) = 0 := by
          rw [← dotProduct_eq_inner_euclid, dotProduct_sub, hx, hwp₀, sub_self]
        rw [hdot, mul_zero]
      have hrep := bH.sum_repr ⟨WithLp.toLp 2 (x - p₀), hmem⟩
      have hval := congrArg (fun z : H₀ => WithLp.ofLp (z : EuclideanSpace ℝ (Fin r))) hrep
      have hsum_eq : ∑ t : Fin (r - 1), ψ x t • eVec t = x - p₀ := by
        funext j
        have hj := congrFun hval j
        dsimp only at hj
        rw [← hj]
        simp only [Submodule.coe_sum, SetLike.val_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bH.repr_apply_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        exact dotProduct_eq_inner_euclid (eVec t) (x - p₀)
      dsimp only [φ]
      rw [hsum_eq, add_sub_cancel]
    have hψφ : ∀ z : Point (r - 1), ψ (φ z) = z := by
      intro z
      funext t
      dsimp only [ψ, φ]
      rw [add_sub_cancel_left, dotProduct_sum]
      have horth : ∀ s : Fin (r - 1), eVec t ⬝ᵥ (z s • eVec s) = if t = s then z s else 0 := by
        intro s
        rw [dotProduct_smul, smul_eq_mul, dotProduct_eq_inner_euclid]
        have hsub : @inner ℝ (EuclideanSpace ℝ (Fin r)) _ (bH t) (bH s) =
            @inner ℝ H₀ _ (bH t) (bH s) := rfl
        rw [hsub, orthonormal_iff_ite.mp bH.orthonormal t s]
        split_ifs <;> ring
      simp_rw [horth]
      simp
    -- Pull back the linear forms to the slice polyhedron `Ps` in `Point (r - 1)`
    let Ps : Polyhedron (r - 1) k :=
      { a := fun i t => a i ⬝ᵥ eVec t
        b := fun i => -(a i ⬝ᵥ p₀) }
    have hPs_eval : ∀ (i : Fin k) (z : Point (r - 1)),
        Ps.a i ⬝ᵥ z - Ps.b i = a i ⬝ᵥ φ z := by
      intro i z
      dsimp only [Ps, φ]
      rw [dotProduct_add, dotProduct_sum]
      have h1 : (∑ t : Fin (r - 1), a i ⬝ᵥ (z t • eVec t)) =
          ∑ t : Fin (r - 1), (a i ⬝ᵥ eVec t) * z t := by
        refine Finset.sum_congr rfl fun t _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm]
      rw [h1]
      unfold dotProduct
      ring
    -- Verify Ps has NO nonzero recession vector (hence full-rank AND every face is bounded!)
    have hPs_norec : ∀ u : Point (r - 1), (∀ i, 0 ≤ Ps.a i ⬝ᵥ u) → u = 0 := by
      intro u hu
      let uR : Point r := ∑ t : Fin (r - 1), u t • eVec t
      have hwuR : w_slice ⬝ᵥ uR = 0 := by
        dsimp only [uR]; rw [dotProduct_sum]
        exact Finset.sum_eq_zero fun t _ => by rw [dotProduct_smul, hwe t, smul_zero]
      have hauR : ∀ i : Fin k, 0 ≤ a i ⬝ᵥ uR := by
        intro i
        have h1 : a i ⬝ᵥ uR = Ps.a i ⬝ᵥ u := by
          dsimp only [uR, Ps]
          rw [dotProduct_sum]
          simp_rw [dotProduct_smul, smul_eq_mul]
          unfold dotProduct
          refine Finset.sum_congr rfl fun t _ => mul_comm _ _
        rw [h1]; exact hu i
      have huR0 : uR = 0 := by
        by_contra hne
        exact ne_of_gt (hw_cone uR hne hauR) hwuR
      have h1 : ψ (p₀ + uR) = u := hψφ u
      rw [huR0, add_zero] at h1
      have h2 : ψ p₀ = 0 := by funext t; simp [ψ]
      rw [h2] at h1
      exact h1.symm
    have hPs_full : Ps.IsFullRank := fun u hu => hPs_norec u (fun i => (hu i).ge)
    have hPs_allBdd : ∀ Z : Finset (Fin k), Ps.IsFace Z → Ps.IsBddFace Z := by
      intro Z hZ
      refine ⟨hZ, ?_⟩
      have hsub : Ps.ClosedFace Z ⊆ {z : Point (r - 1) | Ps.inK z ∧ (0 : Point (r - 1)) ⬝ᵥ z ≤ 0} := by
        intro z hz
        refine ⟨fun i => ?_, by simp⟩
        by_cases hi : i ∈ Z
        · exact (hz.1 i hi).ge
        · exact hz.2 i hi
      have h0_rec : Ps.IsRecPos (0 : Point (r - 1)) := fun u hu hrec =>
        absurd (hPs_norec u hrec) hu
      exact (Ps.isCompact_sublevel h0_rec 0).isBounded.subset hsub
    have hPs_simp : Ps.IsSimple := by
      intro z hz
      let Z := Ps.zeroSet z
      have hφz_ne : φ z ≠ 0 := by
        intro h0; have := hwφ z; rw [h0, dotProduct_zero] at this; norm_num at this
      have hZ_sub : Z ⊆ Finset.univ.filter fun i : Fin k => v i ⬝ᵥ φ z = 0 := by
        intro i hi
        have h0 : Ps.a i ⬝ᵥ z = Ps.b i := (Finset.mem_filter.mp hi).2
        have h1 : a i ⬝ᵥ φ z = 0 := by rw [← hPs_eval]; linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        dsimp only [a] at h1
        split_ifs at h1
        · exact h1
        · rw [neg_dotProduct, neg_eq_zero] at h1; exact h1
      have hli_a : LinearIndependent ℝ (fun i : Z => a i.val) := by
        have hli_v := (hmin (φ z) hφz_ne).comp
          (fun i : Z => (⟨i.val, hZ_sub i.2⟩ : Finset.univ.filter fun i : Fin k => v i ⬝ᵥ φ z = 0))
          (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
        rw [Fintype.linearIndependent_iff] at hli_v ⊢
        intro g hg
        let g' : Z → ℝ := fun i => if i.val ∈ P.val then g i else -g i
        have hg' : ∑ i : Z, g' i • v i.val = 0 := by
          rw [← hg]
          refine Finset.sum_congr rfl fun i _ => by dsimp only [g', a]; split_ifs <;> simp
        intro i
        have hi0 := hli_v g' hg' i
        dsimp only [g'] at hi0
        split_ifs at hi0 <;> linarith
      rw [Fintype.linearIndependent_iff] at hli_a ⊢
      intro g hg
      -- ∑ g i • a i is orthogonal to H₀, hence a scalar multiple μ • w_slice
      let sVec : Point r := ∑ i : Z, g i • a i.val
      have hs_orth : ∀ t : Fin (r - 1), sVec ⬝ᵥ eVec t = 0 := by
        intro t
        have ht := congrFun hg t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
        dsimp only [sVec]
        rw [sum_dotProduct]
        rw [← ht]
        refine Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]
      have hs_dot_x : sVec ⬝ᵥ φ z = 0 := by
        dsimp only [sVec]
        rw [sum_dotProduct]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : Ps.a i.val ⬝ᵥ z = Ps.b i.val := (Finset.mem_filter.mp i.2).2
        have h1 : a i.val ⬝ᵥ φ z = 0 := by rw [← hPs_eval]; linarith
        rw [smul_dotProduct, h1, smul_zero]
      -- Since sVec is orthogonal to H₀, sVec = μ • w_slice where μ = (sVec ⬝ᵥ w_slice) / (w_slice ⬝ᵥ w_slice)
      let μ : ℝ := (sVec ⬝ᵥ w_slice) / (w_slice ⬝ᵥ w_slice)
      have hs_eq : sVec = μ • w_slice := by
        have hdiff_H₀ : WithLp.toLp 2 (sVec - μ • w_slice) ∈ H₀ := by
          intro u hu
          rcases Submodule.mem_span_singleton.mp hu with ⟨α, rfl⟩
          rw [inner_smul_left, RCLike.conj_to_real, ← dotProduct_eq_inner_euclid]
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm w_slice sVec]
          have hmul : μ * (w_slice ⬝ᵥ w_slice) = sVec ⬝ᵥ w_slice :=
            div_mul_cancel₀ _ (ne_of_gt (dotProduct_self_pos hw_ne))
          rw [hmul, sub_self, mul_zero]
        have hrep := bH.sum_repr ⟨WithLp.toLp 2 (sVec - μ • w_slice), hdiff_H₀⟩
        have h0 : ∀ t : Fin (r - 1),
            @inner ℝ H₀ _ (bH t) ⟨WithLp.toLp 2 (sVec - μ • w_slice), hdiff_H₀⟩ = 0 := by
          intro t
          change @inner ℝ (EuclideanSpace ℝ (Fin r)) _ (bH t) (WithLp.toLp 2 (sVec - μ • w_slice)) = 0
          rw [← dotProduct_eq_inner_euclid]
          change eVec t ⬝ᵥ (sVec - μ • w_slice) = 0
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm (eVec t) sVec,
            hs_orth t, dotProduct_comm (eVec t) w_slice, hwe t, mul_zero, sub_self]
        simp_rw [bH.repr_apply_apply, h0, zero_smul, Finset.sum_const_zero] at hrep
        have hdiff0 : sVec - μ • w_slice = 0 :=
          congrArg (fun z : H₀ => WithLp.ofLp (z : EuclideanSpace ℝ (Fin r))) hrep.symm
        exact sub_eq_zero.mp hdiff0
      have hμ0 : μ = 0 := by
        have h1 := hs_dot_x
        rw [hs_eq, smul_dotProduct, smul_eq_mul, hwφ z, mul_one] at h1
        exact h1
      rw [hμ0, zero_smul] at hs_eq
      exact hli_a g hs_eq
    -- Exact equivalence: isNZFace Z ↔ Ps.IsBddFace Z
    have hface_iff : ∀ Z : Finset (Fin k), isNZFace Z ↔ Ps.IsBddFace Z := by
      intro Z
      constructor
      · rintro ⟨x, hx_ne, hx1, hx2⟩
        apply hPs_allBdd Z
        have hwx : 0 < w_slice ⬝ᵥ x := hw_cone x hx_ne (fun i => by
          by_cases hi : i ∈ Z
          · exact (hx1 i hi).ge
          · exact (hx2 i hi).le)
        let x₁ : Point r := (w_slice ⬝ᵥ x)⁻¹ • x
        have hwx₁ : w_slice ⬝ᵥ x₁ = 1 := by
          simp only [x₁, dotProduct_smul, smul_eq_mul]
          exact inv_mul_cancel₀ hwx.ne'
        refine ⟨ψ x₁, fun i hi => ?_, fun i hi => ?_⟩
        · have h1 := hPs_eval i (ψ x₁)
          rw [hφψ x₁ hwx₁] at h1
          have h0 : a i ⬝ᵥ x₁ = 0 := by simp [x₁, dotProduct_smul, hx1 i hi]
          linarith
        · have h1 := hPs_eval i (ψ x₁)
          rw [hφψ x₁ hwx₁] at h1
          have hpos : 0 < a i ⬝ᵥ x₁ := by
            simp only [x₁, dotProduct_smul, smul_eq_mul]
            exact mul_pos (inv_pos.mpr hwx) (hx2 i hi)
          linarith
      · intro hZb
        rcases hZb.1 with ⟨z, hz1, hz2⟩
        have hφz_ne : φ z ≠ 0 := by
          intro h0; have := hwφ z; rw [h0, dotProduct_zero] at this; norm_num at this
        refine ⟨φ z, hφz_ne, fun i hi => ?_, fun i hi => ?_⟩
        · rw [← hPs_eval, hz1 i hi, sub_self]
        · rw [← hPs_eval]; linarith [hz2 i hi]
    have hfilt_eq :
        (Finset.univ : Finset (Finset (Fin k))).filter (fun Z => isNZFace Z ∧ Disjoint Z S) =
          (Finset.univ : Finset (Finset (Fin k))).filter (fun Z => Ps.IsBddFace Z ∧ Disjoint Z S) := by
      ext Z; simp [hface_iff]
    rw [hfilt_eq]
    by_cases hQP : Q = P
    · rw [if_pos hQP]
      have hS_empty : S = ∅ := by simp [S, hQP]
      have hfilt_e :
          (Finset.univ : Finset (Finset (Fin k))).filter (fun Z => Ps.IsBddFace Z ∧ Disjoint Z S) =
            (Finset.univ : Finset (Finset (Fin k))).filter (fun Z => Ps.IsBddFace Z) := by
        ext Z; simp [hS_empty]
      rw [hfilt_e]
      have hPs_ne : Ps.IsFace ∅ := by
        exact (hface_iff ∅).mp ⟨xP, hxP_ne, fun _ h => absurd h (Finset.notMem_empty _),
          fun i _ => ha_xP i⟩ |>.1
      exact Ps.master_euler_one hPs_full hPs_simp hPs_ne
    · rw [if_neg hQP, if_neg hQopp]
      have hSne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hQP
        apply Subtype.ext
        ext i
        have hi := Finset.notMem_empty i
        rw [← hempty] at hi
        simp only [S, mem_union, mem_sdiff, not_or, not_and, not_not] at hi
        exact ⟨hi.2, hi.1⟩
      let xQ₁ : Point r := (w_slice ⬝ᵥ xQ)⁻¹ • xQ
      have hwxQ₁ : w_slice ⬝ᵥ xQ₁ = 1 := by
        simp only [xQ₁, dotProduct_smul, smul_eq_mul]
        exact inv_mul_cancel₀ hw_xQ.ne'
      let yQ : Point (r - 1) := ψ xQ₁
      have hyQ_in : ∀ i ∈ S, Ps.a i ⬝ᵥ yQ < Ps.b i := by
        intro i hi
        have h1 := hPs_eval i yQ
        rw [hφψ xQ₁ hwxQ₁] at h1
        have hneg : a i ⬝ᵥ xQ₁ < 0 := by
          simp only [xQ₁, dotProduct_smul, smul_eq_mul]
          exact mul_neg_of_pos_of_neg (inv_pos.mpr hw_xQ) (hxQ_signs.1 i hi)
        linarith
      have hyQ_out : ∀ i ∉ S, Ps.b i < Ps.a i ⬝ᵥ yQ := by
        intro i hi
        have h1 := hPs_eval i yQ
        rw [hφψ xQ₁ hwxQ₁] at h1
        have hpos : 0 < a i ⬝ᵥ xQ₁ := by
          simp only [xQ₁, dotProduct_smul, smul_eq_mul]
          exact mul_pos (inv_pos.mpr hw_xQ) (hxQ_signs.2 i hi)
        linarith
      exact Ps.master_euler_zero (by omega) hPs_full hPs_simp hSne hyQ_in hyQ_out

/-- Construct the quasi-inverse `W₀` for a minimal non-semigeneral central arrangement of `k > r`
hyperplanes in `ℝ^r` (`r ≥ 1`). -/
private lemma central_minimal_quasi_inverse {r k : ℕ} (hr : 1 ≤ r) (hkr : r < k)
    (v : Fin k → Point r) (hv : ∀ i, v i ≠ 0)
    (hfull : ∀ u : Point r, (∀ i, v i ⬝ᵥ u = 0) → u = 0)
    (hmin : ∀ y : Point r, y ≠ 0 →
      LinearIndependent ℝ (fun j : (Finset.univ.filter fun i : Fin k => v i ⬝ᵥ y = 0) => v j.val)) :
    ∃ (W₀ : Matrix (Chamber v 0) (Chamber v 0) (Polynomial ℤ)),
      W₀ᵀ = W₀ ∧
      (∀ P Q : Chamber v 0,
        (W₀ * varchenko v 0) P Q =
          (1 - X ^ 2 : Polynomial ℤ) ^ (r - 1) *
            ((if P = Q then 1 else 0) +
              (-1 : Polynomial ℤ) ^ (r - 1) * X ^ k * (if Q = oppChamber v P then 1 else 0))) ∧
      (∀ P : Chamber v 0,
        W₀ P (oppChamber v P) = 0 ∧
        (W₀ P P).coeff (2 * (r - 1)) = 1 ∧
        (W₀ P P).natDegree ≤ 2 * (r - 1)) := by
  classical
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨1, Matrix.transpose_one, fun P Q => ?_, fun P => ?_⟩
    · rw [Matrix.one_mul, Nat.sub_self, pow_zero, pow_zero, one_mul, one_mul]
      -- In ℝ¹, every chamber is either P or oppChamber v P!
      have hPQ_cases : Q = P ∨ Q = oppChamber v P := by
        rcases P.2 with ⟨xP, hxP⟩
        rcases Q.2 with ⟨xQ, hxQ⟩
        have h0k : 0 < k := by omega
        have hxP0 : xP 0 ≠ 0 := by
          intro h0
          have h := hxP ⟨0, h0k⟩
          have hv0 : v ⟨0, h0k⟩ ⬝ᵥ xP = 0 := by
            unfold dotProduct; simp [h0]
          simp [hv0] at h
        have hxQ0 : xQ 0 ≠ 0 := by
          intro h0
          have h := hxQ ⟨0, h0k⟩
          have hv0 : v ⟨0, h0k⟩ ⬝ᵥ xQ = 0 := by
            unfold dotProduct; simp [h0]
          simp [hv0] at h
        have hdot1 : ∀ (i : Fin k) (x : Point 1), v i ⬝ᵥ x = v i 0 * x 0 := fun i x => by
          unfold dotProduct; simp
        by_cases hsame : 0 < xP 0 * xQ 0
        · left
          apply Subtype.ext; ext i
          have hp := hxP i; have hq := hxQ i
          simp only [Pi.zero_apply, hdot1] at hp hq
          by_cases hip : i ∈ P.val <;> by_cases hiq : i ∈ Q.val
          · simp [hip, hiq]
          · rw [if_pos hip] at hp; rw [if_neg hiq] at hq
            exfalso; nlinarith [mul_neg_of_pos_of_neg hp hq, sq_nonneg (v i 0)]
          · rw [if_neg hip] at hp; rw [if_pos hiq] at hq
            exfalso; nlinarith [mul_neg_of_neg_of_pos hp hq, sq_nonneg (v i 0)]
          · simp [hip, hiq]
        · right
          have hneg : xP 0 * xQ 0 < 0 := lt_of_le_of_ne (le_of_not_gt hsame) (mul_ne_zero hxP0 hxQ0)
          apply Subtype.ext; ext i
          have hp := hxP i; have hq := hxQ i
          simp only [Pi.zero_apply, hdot1] at hp hq
          simp only [oppChamber, mem_sdiff, mem_univ, true_and]
          by_cases hip : i ∈ P.val <;> by_cases hiq : i ∈ Q.val
          · rw [if_pos hip] at hp; rw [if_pos hiq] at hq
            exfalso; nlinarith [mul_pos hp hq, sq_nonneg (v i 0)]
          · simp [hip, hiq]
          · simp [hip, hiq]
          · rw [if_neg hip] at hp; rw [if_neg hiq] at hq
            exfalso; nlinarith [mul_pos_of_neg_of_neg hp hq, sq_nonneg (v i 0)]
      have hPne : P ≠ oppChamber v P := by
        intro heq
        let i₀ : Fin k := ⟨0, by omega⟩
        have := Finset.ext_iff.mp (congrArg Subtype.val heq) i₀
        simp [oppChamber] at this
      rcases hPQ_cases with rfl | rfl
      · simp [varchenko, sep, hPne]
      · simp [varchenko, sep_oppChamber, hPne]
    · have hPne : P ≠ oppChamber v P := by
        intro heq
        let i₀ : Fin k := ⟨0, by omega⟩
        have := Finset.ext_iff.mp (congrArg Subtype.val heq) i₀
        simp [oppChamber] at this
      simp [hPne]
  · have hr2 : 2 ≤ r := by omega
    let isNZArrFace (F : FaceData k) : Prop := (faceRealized v 0 F \ {0}).Nonempty
    let nzFaces : Finset (FaceData k) := Finset.univ.filter isNZArrFace
    let W₀ : Matrix (Chamber v 0) (Chamber v 0) (Polynomial ℤ) :=
      ∑ F ∈ nzFaces,
        (((-1 : Polynomial ℤ) ^ (r - 1 - F.1.card) *
          (1 - X ^ 2 : Polynomial ℤ) ^ (r - 1 - F.1.card)) • faceMat v 0 F)
    have hF_li_and_le : ∀ F ∈ nzFaces,
        LinearIndependent ℝ (fun i : F.1 => v i.val) ∧ F.1.card ≤ r - 1 := by
      intro F hF
      have hnz : isNZArrFace F := (Finset.mem_filter.mp hF).2
      rcases hnz with ⟨x, ⟨hx1, _, _⟩, hxne⟩
      have hsub : F.1 ⊆ Finset.univ.filter fun i : Fin k => v i ⬝ᵥ x = 0 := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx1 i hi⟩
      have hli : LinearIndependent ℝ (fun i : F.1 => v i.val) := (hmin x hxne).comp
        (fun i : F.1 => (⟨i.val, hsub i.2⟩ : Finset.univ.filter fun i : Fin k => v i ⬝ᵥ x = 0))
        (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
      refine ⟨hli, ?_⟩
      -- Since x ≠ 0 is orthogonal to span{v i | i ∈ F.1}, span is a proper submodule of Point r
      let U : Submodule ℝ (Point r) := Submodule.span ℝ (Set.range fun i : F.1 => v i.val)
      have hU_lt : U < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        have hx_in : x ∈ U := htop ▸ Submodule.mem_top
        have horth : ∀ z ∈ U, z ⬝ᵥ x = 0 := by
          intro z hz
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro _ ⟨i, rfl⟩; exact hx1 i.val i.2
          · simp
          · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
          · intro a b _ hb; rw [smul_dotProduct, hb, smul_zero]
        exact ne_of_gt (dotProduct_self_pos hxne) (horth x hx_in)
      have hfr_lt : Module.finrank ℝ U < r := by
        have hlt := Submodule.finrank_lt_finrank_of_lt hU_lt
        rw [finrank_top, Module.finrank_fin_fun] at hlt
        exact hlt
      have hcard_eq : F.1.card = Module.finrank ℝ U := by
        have hfr := finrank_span_eq_card hli
        simpa [U] using hfr.symm
      omega
    refine ⟨W₀, ?_, fun P Q => ?_, fun P => ?_⟩
    · -- Symmetry of W₀
      dsimp only [W₀]
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [Matrix.transpose_smul, faceMat_transpose]
    · -- Product W₀ * varchenko v 0
      simp only [W₀, Finset.sum_mul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hterm : ∀ F ∈ nzFaces,
          (-1 : Polynomial ℤ) ^ (r - 1 - F.1.card) *
              (1 - X ^ 2 : Polynomial ℤ) ^ (r - 1 - F.1.card) *
              (faceMat v 0 F * varchenko v 0) P Q =
            if faceLeChamber F P ∧ Disjoint F.1 ((P.val \ Q.val) ∪ (Q.val \ P.val)) then
              (-1 : Polynomial ℤ) ^ (r - 1 - F.1.card) *
                ((1 - X ^ 2 : Polynomial ℤ) ^ (r - 1) * X ^ sep P Q)
            else 0 := by
        intro F hF
        obtain ⟨hli, hle⟩ := hF_li_and_le F hF
        have hreal : (faceRealized v 0 F).Nonempty := by
          rcases (Finset.mem_filter.mp hF).2 with ⟨x, hx, _⟩; exact ⟨x, hx⟩
        rw [faceMat_mul_varchenko v 0 F hreal hli P Q]
        split_ifs with hcond
        · calc (-1 : Polynomial ℤ) ^ (r - 1 - F.1.card) *
                (1 - X ^ 2 : Polynomial ℤ) ^ (r - 1 - F.1.card) *
                ((1 - X ^ 2 : Polynomial ℤ) ^ F.1.card * X ^ sep P Q)
              = (-1 : Polynomial ℤ) ^ (r - 1 - F.1.card) *
                (((1 - X ^ 2 : Polynomial ℤ) ^ (r - 1 - F.1.card) *
                  (1 - X ^ 2 : Polynomial ℤ) ^ F.1.card) * X ^ sep P Q) := by ring
            _ = (-1 : Polynomial ℤ) ^ (r - 1 - F.1.card) *
                ((1 - X ^ 2 : Polynomial ℤ) ^ (r - 1) * X ^ sep P Q) := by
                rw [← pow_add, Nat.sub_add_cancel hle]
        · simp
      rw [Finset.sum_congr rfl hterm]
      let a : Fin k → Point r := fun i => if i ∈ P.val then v i else -v i
      let isNZFace (Z : Finset (Fin k)) : Prop :=
        ∃ x : Point r, x ≠ 0 ∧ (∀ i ∈ Z, a i ⬝ᵥ x = 0) ∧ (∀ i ∉ Z, 0 < a i ⬝ᵥ x)
      let S : Finset (Fin k) := (P.val \ Q.val) ∪ (Q.val \ P.val)
      let Zset : Finset (Finset (Fin k)) :=
        Finset.univ.filter fun Z => isNZFace Z ∧ Disjoint Z S
      have hnz_iff : ∀ Z : Finset (Fin k), isNZFace Z ↔ isNZArrFace (Z, P.val \ Z) := by
        intro Z
        constructor
        · rintro ⟨x, hxne, h1, h2⟩
          refine ⟨x, ?_, hxne⟩
          have hmem : x ∈ (chamberPoly v 0 P).Face Z := by
            refine ⟨fun i hi => ?_, fun i hi => ?_⟩
            · dsimp only [chamberPoly]; simp only [Pi.zero_apply, neg_zero, ite_self]
              exact h1 i hi
            · dsimp only [chamberPoly]; simp only [Pi.zero_apply, neg_zero, ite_self]
              exact h2 i hi
          rwa [← chamberPoly_face_iff]
        · rintro ⟨x, hx, hxne⟩
          rw [← chamberPoly_face_iff] at hx
          refine ⟨x, hxne, fun i hi => ?_, fun i hi => ?_⟩
          · have h := hx.1 i hi
            dsimp only [chamberPoly] at h; simp only [Pi.zero_apply, neg_zero, ite_self] at h
            exact h
          · have h := hx.2 i hi
            dsimp only [chamberPoly] at h; simp only [Pi.zero_apply, neg_zero, ite_self] at h
            exact h
      have hsum_Z :
          (∑ F ∈ nzFaces,
            if faceLeChamber F P ∧ Disjoint F.1 S then
              (-1 : Polynomial ℤ) ^ (r - 1 - F.1.card) *
                ((1 - X ^ 2 : Polynomial ℤ) ^ (r - 1) * X ^ sep P Q)
            else 0) =
          Polynomial.C (∑ Z ∈ Zset, (-1 : ℤ) ^ (r - 1 - Z.card)) *
            ((1 - X ^ 2 : Polynomial ℤ) ^ (r - 1) * X ^ sep P Q) := by
        rw [← Finset.sum_filter, map_sum, Finset.sum_mul]
        refine Finset.sum_nbij' (fun F => F.1) (fun Z => (Z, P.val \ Z)) ?_ ?_ ?_ ?_ ?_
        · intro F hF
          simp only [nzFaces, Zset, mem_filter, mem_univ, true_and] at hF ⊢
          have hFeq : F = (F.1, P.val \ F.1) := Prod.ext rfl hF.2.1.symm
          exact ⟨(hnz_iff F.1).mpr (hFeq ▸ hF.1), hF.2.2⟩
        · intro Z hZ
          simp only [nzFaces, Zset, mem_filter, mem_univ, true_and] at hZ ⊢
          exact ⟨(hnz_iff Z).mp hZ.1, rfl, hZ.2⟩
        · intro F hF
          simp only [mem_filter] at hF
          exact Prod.ext rfl hF.2.1
        · intro _ _; rfl
        · intro F _; simp
      rw [hsum_Z]
      have heuler := central_cone_euler hr2 v hfull hmin P Q
      dsimp only at heuler
      rw [heuler]
      have hPne : P ≠ oppChamber v P := by
        intro heq
        let i₀ : Fin k := ⟨0, by omega⟩
        have h := Finset.ext_iff.mp (congrArg Subtype.val heq) i₀
        simp only [oppChamber, Finset.mem_sdiff, Finset.mem_univ, true_and] at h
        tauto
      by_cases hQP : Q = P
      · rw [hQP]
        simp [sep, hPne]
      · rw [if_neg hQP]
        by_cases hQopp : Q = oppChamber v P
        · rw [hQopp, if_pos rfl, if_neg hPne, if_pos rfl, sep_oppChamber]
          simp only [map_pow, map_neg, map_one, zero_add, mul_one]
          ring
        · rw [if_neg hQopp, if_neg (Ne.symm hQP), if_neg hQopp]
          simp
    · -- Off-diagonal `W₀ P (oppChamber v P) = 0` and diagonal degree/leading coeff
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [W₀]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun F hF => ?_
        have h0 : faceMat v 0 F P (oppChamber v P) = 0 := by
          simp only [faceMat]
          rw [if_neg]
          rintro ⟨hFP, hFopp⟩
          have hFuniv : F.1 = Finset.univ := by
            ext i
            simp only [Finset.mem_univ, iff_true]
            by_contra hni
            have h1 := Finset.ext_iff.mp hFP i
            have h2 := Finset.ext_iff.mp hFopp i
            simp only [oppChamber, Finset.mem_sdiff, Finset.mem_univ, true_and, hni,
              not_false_eq_true, and_true] at h1 h2
            tauto
          rcases (Finset.mem_filter.mp hF).2 with ⟨x, ⟨hx1, _, _⟩, hxne⟩
          exact hxne (hfull x fun i => hx1 i (hFuniv.symm ▸ Finset.mem_univ i))
        rw [h0, mul_zero]
      · -- Leading coeff at 2*(r-1) is 1
        dsimp only [W₀]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.finsetSum_coeff]
        let F₀ : FaceData k := (∅, P.val)
        have hF₀_mem : F₀ ∈ nzFaces := by
          simp only [nzFaces, mem_filter, mem_univ, true_and, isNZArrFace]
          rcases P.2 with ⟨x, hx⟩
          have hxne : x ≠ 0 := by
            intro h0
            have h := hx ⟨0, by omega⟩
            rw [h0, dotProduct_zero] at h
            simp at h
          refine ⟨x, ⟨fun _ h => absurd h (Finset.notMem_empty _), fun i hi => ?_, fun i _ hi => ?_⟩, hxne⟩
          · have h := hx i; rw [if_pos hi] at h; exact h
          · have h := hx i; rw [if_neg hi] at h; exact h
        have hdeg_X2_sub_1 : (X ^ 2 - 1 : Polynomial ℤ).natDegree = 2 := by
          simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (r := (1 : ℤ))
        have hdeg_1_sub_X2 : (1 - X ^ 2 : Polynomial ℤ).natDegree = 2 := by
          rw [show (1 - X ^ 2 : Polynomial ℤ) = -(X ^ 2 - 1) by ring, Polynomial.natDegree_neg]
          exact hdeg_X2_sub_1
        have hmon_X2_sub_1 : (X ^ 2 - 1 : Polynomial ℤ).Monic := by
          simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (by norm_num : (2 : ℕ) ≠ 0)
        rw [Finset.sum_eq_single F₀]
        · have hB0 : faceMat v 0 F₀ P P = 1 := by
            simp [faceMat, faceLeChamber, F₀, sep]
          rw [hB0, mul_one, Finset.card_empty, Nat.sub_zero]
          have hpow : (-1 : Polynomial ℤ) ^ (r - 1) * (1 - X ^ 2 : Polynomial ℤ) ^ (r - 1) =
              (X ^ 2 - 1 : Polynomial ℤ) ^ (r - 1) := by
            rw [← mul_pow]; congr 1; ring
          rw [hpow]
          have hmon : ((X ^ 2 - 1 : Polynomial ℤ) ^ (r - 1)).Monic := hmon_X2_sub_1.pow (r - 1)
          have hdeg : ((X ^ 2 - 1 : Polynomial ℤ) ^ (r - 1)).natDegree = 2 * (r - 1) := by
            rw [hmon_X2_sub_1.natDegree_pow, hdeg_X2_sub_1, mul_comm]
          rw [← hdeg]
          exact hmon.leadingCoeff
        · intro F hF hne
          by_cases hFP : faceLeChamber F P
          · have hF1_ne : F.1 ≠ ∅ := by
              intro h0
              apply hne
              exact Prod.ext h0 (by simpa [faceLeChamber, h0] using hFP.symm)
            have hF1_pos : 0 < F.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF1_ne)
            have hB : faceMat v 0 F P P = 1 := by simp [faceMat, hFP, sep]
            rw [hB, mul_one]
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hdeg_le : ((-1 : Polynomial ℤ) ^ (r - 1 - F.1.card) *
                (1 - X ^ 2 : Polynomial ℤ) ^ (r - 1 - F.1.card)).natDegree ≤
                2 * (r - 1 - F.1.card) := by
              calc _ ≤ ((-1 : Polynomial ℤ) ^ (r - 1 - F.1.card)).natDegree +
                      ((1 - X ^ 2 : Polynomial ℤ) ^ (r - 1 - F.1.card)).natDegree :=
                    Polynomial.natDegree_mul_le
                _ ≤ 0 + (r - 1 - F.1.card) * (1 - X ^ 2 : Polynomial ℤ).natDegree := by
                    gcongr
                    · simp
                    · exact Polynomial.natDegree_pow_le
                _ = 2 * (r - 1 - F.1.card) := by
                    rw [hdeg_1_sub_X2]
                    ring
            omega
          · have hB0 : faceMat v 0 F P P = 0 := by simp [faceMat, hFP]
            rw [hB0, mul_zero, Polynomial.coeff_zero]
        · intro hnm; exact absurd hF₀_mem hnm
      · -- natDegree ≤ 2*(r-1)
        dsimp only [W₀]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hdeg_1_sub_X2 : (1 - X ^ 2 : Polynomial ℤ).natDegree = 2 := by
          rw [show (1 - X ^ 2 : Polynomial ℤ) = -(X ^ 2 - 1) by ring, Polynomial.natDegree_neg]
          simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (r := (1 : ℤ))
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun F hF => ?_
        by_cases hFP : faceLeChamber F P
        · have hB : faceMat v 0 F P P = 1 := by simp [faceMat, hFP, sep]
          rw [hB, mul_one]
          calc _ ≤ ((-1 : Polynomial ℤ) ^ (r - 1 - F.1.card)).natDegree +
                  ((1 - X ^ 2 : Polynomial ℤ) ^ (r - 1 - F.1.card)).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + (r - 1 - F.1.card) * (1 - X ^ 2 : Polynomial ℤ).natDegree := by
                gcongr
                · simp
                · exact Polynomial.natDegree_pow_le
            _ ≤ 2 * (r - 1) := by
                rw [hdeg_1_sub_X2]
                omega
        · have hB0 : faceMat v 0 F P P = 0 := by simp [faceMat, hFP]
          rw [hB0, mul_zero, Polynomial.natDegree_zero]
          exact Nat.zero_le _

/-- Pure `ℚ[X]` degree contradiction: if both `1 + X^k` and `1 - X^k` divide `(1 - X^2)^d * p`
with `p.coeff (2*(r-1)) = 1`, `p.natDegree ≤ 2*(r-1)`, and `1 ≤ r < k`, contradiction! -/
private lemma poly_degree_contradiction {d r k : ℕ} (hr : 1 ≤ r) (hkr : r < k)
    (p : Polynomial ℤ) (hcoeff : p.coeff (2 * (r - 1)) = 1) (hdeg : p.natDegree ≤ 2 * (r - 1))
    (hdvd1 : (1 + X ^ k : Polynomial ℤ) ∣ (1 - X ^ 2 : Polynomial ℤ) ^ d * p)
    (hdvd2 : (1 - X ^ k : Polynomial ℤ) ∣ (1 - X ^ 2 : Polynomial ℤ) ^ d * p) : False := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let pQ : Polynomial ℚ := p.map f
  have hpQ_coeff : pQ.coeff (2 * (r - 1)) = 1 := by
    simp [pQ, f, hcoeff]
  have hpQ_ne : pQ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hpQ_coeff
    norm_num at hpQ_coeff
  have hpQ_deg : pQ.natDegree ≤ 2 * (r - 1) :=
    (Polynomial.natDegree_map_le (f := f) (p := p)).trans hdeg
  have hd1 : (1 + X ^ k : Polynomial ℚ) ∣ (1 - X ^ 2 : Polynomial ℚ) ^ d * pQ := by
    rcases hdvd1 with ⟨q, hq⟩
    refine ⟨q.map f, ?_⟩
    have := congrArg (Polynomial.map f) hq
    simpa [pQ, f] using this
  have hd2 : (1 - X ^ k : Polynomial ℚ) ∣ (1 - X ^ 2 : Polynomial ℚ) ^ d * pQ := by
    rcases hdvd2 with ⟨q, hq⟩
    refine ⟨q.map f, ?_⟩
    have := congrArg (Polynomial.map f) hq
    simpa [pQ, f] using this
  have hcop12 : IsCoprime (1 + X ^ k : Polynomial ℚ) (1 - X ^ k : Polynomial ℚ) := by
    refine ⟨Polynomial.C (1 / 2 : ℚ), Polynomial.C (1 / 2 : ℚ), ?_⟩
    have hhalf : Polynomial.C (1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ) = 1 := by
      rw [← map_add]; norm_num
    calc Polynomial.C (1 / 2 : ℚ) * (1 + X ^ k) + Polynomial.C (1 / 2 : ℚ) * (1 - X ^ k)
        = (Polynomial.C (1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ)) := by ring
      _ = 1 := hhalf
  have hd_prod : (1 - X ^ (2 * k) : Polynomial ℚ) ∣ (1 - X ^ 2 : Polynomial ℚ) ^ d * pQ := by
    have hmul : (1 + X ^ k : Polynomial ℚ) * (1 - X ^ k) = 1 - X ^ (2 * k) := by
      rw [two_mul, pow_add]; ring
    rw [← hmul]
    exact hcop12.mul_dvd hd1 hd2
  let g : Polynomial ℚ := ∑ j ∈ Finset.range k, (X : Polynomial ℚ) ^ (2 * j)
  have hg_mul : (1 - X ^ 2 : Polynomial ℚ) * g = 1 - X ^ (2 * k) := by
    dsimp only [g]
    have hgeom := geom_sum_mul (X ^ 2 : Polynomial ℚ) k
    have heq : (∑ j ∈ Finset.range k, (X : Polynomial ℚ) ^ (2 * j)) =
        ∑ j ∈ Finset.range k, ((X ^ 2 : Polynomial ℚ)) ^ j := by
      refine Finset.sum_congr rfl fun j _ => by rw [← pow_mul]
    rw [heq]
    have h1 : ((X ^ 2 : Polynomial ℚ) ^ k - 1) = -((1 - X ^ (2 * k) : Polynomial ℚ)) := by
      rw [← pow_mul]; ring
    have h2 : ((X ^ 2 : Polynomial ℚ) - 1) = -((1 - X ^ 2 : Polynomial ℚ)) := by ring
    rw [h1, h2] at hgeom
    linear_combination -hgeom
  have hg_dvd_prod : g ∣ (1 - X ^ 2 : Polynomial ℚ) ^ d * pQ :=
    (show g ∣ 1 - X ^ (2 * k) from ⟨1 - X ^ 2, by rw [mul_comm g, hg_mul]⟩).trans hd_prod
  -- Show IsCoprime g (1 - X^2) via g = k - (1 - X^2) * q
  have hg_cop : IsCoprime g (1 - X ^ 2 : Polynomial ℚ) := by
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff : (1 - X ^ 2 : Polynomial ℚ) ∣ Polynomial.C (k : ℚ) - g := by
      have hsum : Polynomial.C (k : ℚ) - g =
          ∑ j ∈ Finset.range k, (1 - (X ^ 2 : Polynomial ℚ) ^ j) := by
        dsimp only [g]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          map_natCast]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [← pow_mul]
      rw [hsum]
      refine Finset.dvd_sum fun j _ => ?_
      exact one_sub_dvd_one_sub_pow (X ^ 2 : Polynomial ℚ) j
    rcases hdiff with ⟨q, hq⟩
    refine ⟨Polynomial.C ((k : ℚ)⁻¹), Polynomial.C ((k : ℚ)⁻¹) * q, ?_⟩
    have h1 : g + q * (1 - X ^ 2) = Polynomial.C (k : ℚ) := by
      linear_combination -hq
    calc Polynomial.C (k : ℚ)⁻¹ * g + Polynomial.C (k : ℚ)⁻¹ * q * (1 - X ^ 2)
        = Polynomial.C (k : ℚ)⁻¹ * (g + q * (1 - X ^ 2)) := by ring
      _ = Polynomial.C (k : ℚ)⁻¹ * Polynomial.C (k : ℚ) := by rw [h1]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hk_ne, map_one]
  have hg_dvd_p : g ∣ pQ := (hg_cop.pow_right (n := d)).dvd_of_dvd_mul_left hg_dvd_prod
  have hg_coeff : g.coeff (2 * (k - 1)) = 1 := by
    dsimp only [g]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (k - 1)]
    · simp [Polynomial.coeff_X_pow]
    · intro j hj hne
      rw [Polynomial.coeff_X_pow, if_neg (by omega)]
    · intro hnm
      exact absurd (Finset.mem_range.mpr (by omega)) hnm
  have hg_deg_ge : 2 * (k - 1) ≤ g.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hg_coeff]; norm_num)
  have hg_deg_le : g.natDegree ≤ pQ.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_p hpQ_ne
  omega

/-- Standalone divisibility extraction for a lifted minimal central subarrangement. -/
private lemma lift_chamber_divisibility {d m r k : ℕ}
    (v : Fin m → Point d) (c : Fin m → ℝ) (vloc : Fin k → Point r)
    (hk_pos : 0 < k)
    (W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ))
    (hWV : W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ d) • (1 : Matrix _ _ _))
    (W₀ : Matrix (Chamber vloc 0) (Chamber vloc 0) (Polynomial ℤ))
    (hW₀_symm : W₀ᵀ = W₀)
    (hW₀_prod : ∀ P Q : Chamber vloc 0,
      (W₀ * varchenko vloc 0) P Q =
        (1 - X ^ 2 : Polynomial ℤ) ^ (r - 1) *
          ((if P = Q then 1 else 0) +
            (-1 : Polynomial ℤ) ^ (r - 1) * X ^ k * (if Q = oppChamber vloc P then 1 else 0)))
    (P₀ : Chamber vloc 0) (hW₀_opp : W₀ P₀ (oppChamber vloc P₀) = 0)
    (liftC : Chamber vloc 0 → Chamber v c) (hlift_inj : Function.Injective liftC)
    (restC : Chamber v c → Chamber vloc 0) (sepOut : Chamber v c → ℕ)
    (hsep_decomp : ∀ (Q : Chamber v c) (C : Chamber vloc 0),
      sep Q (liftC C) = sepOut Q + sep (restC Q) C)
    (s : Polynomial ℤ) (hs : s = 1 ∨ s = -1) :
    (1 + s * (-1 : Polynomial ℤ) ^ (r - 1) * X ^ k) ∣
      (1 - X ^ 2 : Polynomial ℤ) ^ d * W₀ P₀ P₀ := by
  classical
  let q : Polynomial ℤ := 1 + s * (-1 : Polynomial ℤ) ^ (r - 1) * X ^ k
  let uLoc : Chamber vloc 0 → Polynomial ℤ := fun C => W₀ C P₀ + s * W₀ C (oppChamber vloc P₀)
  let uGlob : Chamber v c → Polynomial ℤ := fun Q =>
    if h : ∃ C : Chamber vloc 0, liftC C = Q then uLoc h.choose else 0
  have huGlob_lift : ∀ C : Chamber vloc 0, uGlob (liftC C) = uLoc C := by
    intro C
    have hex : ∃ C', liftC C' = liftC C := ⟨C, rfl⟩
    simp only [uGlob, dif_pos hex]
    rw [hlift_inj hex.choose_spec]
  have hVloc_mul : ∀ R : Chamber vloc 0,
      (∑ C : Chamber vloc 0, varchenko vloc 0 R C * uLoc C) =
        q * ((1 - X ^ 2 : Polynomial ℤ) ^ (r - 1) *
          ((if R = P₀ then 1 else 0) + s * (if R = oppChamber vloc P₀ then 1 else 0))) := by
    intro R
    have hVW : ∀ A B : Chamber vloc 0,
        (varchenko vloc 0 * W₀) A B = (W₀ * varchenko vloc 0) B A := by
      intro A B
      have hV_symm : (varchenko vloc 0)ᵀ = varchenko vloc 0 := by
        ext X Y; simp [varchenko, sep, Finset.union_comm]
      have ht : (varchenko vloc 0 * W₀)ᵀ = W₀ * varchenko vloc 0 := by
        rw [Matrix.transpose_mul, hW₀_symm, hV_symm]
      rw [← ht, Matrix.transpose_apply]
    have h1 : (∑ C : Chamber vloc 0, varchenko vloc 0 R C * uLoc C) =
        (varchenko vloc 0 * W₀) R P₀ + s * (varchenko vloc 0 * W₀) R (oppChamber vloc P₀) := by
      simp only [uLoc, Matrix.mul_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun C _ => by ring
    rw [h1, hVW R P₀, hVW R (oppChamber vloc P₀), hW₀_prod P₀ R,
      hW₀_prod (oppChamber vloc P₀) R, oppChamber_invol]
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> ring
    have hPne : P₀ ≠ oppChamber vloc P₀ := by
      intro heq
      let i₀ : Fin k := ⟨0, hk_pos⟩
      have h := Finset.ext_iff.mp (congrArg Subtype.val heq) i₀
      simp only [oppChamber, Finset.mem_sdiff, Finset.mem_univ, true_and] at h
      tauto
    by_cases hRP : R = P₀
    · rw [hRP]
      simp only [↓reduceIte, hPne, hPne.symm]
      dsimp only [q]; ring
    · by_cases hRo : R = oppChamber vloc P₀
      · rw [hRo]
        simp only [↓reduceIte, hPne, hPne.symm]
        dsimp only [q]
        calc (1 - X ^ 2 : Polynomial ℤ) ^ (r - 1) * (0 + (-1) ^ (r - 1) * X ^ k * 1) +
              s * ((1 - X ^ 2) ^ (r - 1) * (1 + (-1) ^ (r - 1) * X ^ k * 0))
            = (1 - X ^ 2) ^ (r - 1) * (s + (s * s) * ((-1) ^ (r - 1) * X ^ k)) := by rw [hss]; ring
          _ = (1 + s * (-1) ^ (r - 1) * X ^ k) * ((1 - X ^ 2) ^ (r - 1) * (0 + s * 1)) := by ring
      · simp only [hRP, Ne.symm hRP, hRo, Ne.symm hRo, ↓reduceIte]
        ring
  have hVglob_dvd : ∀ Q : Chamber v c, q ∣ ((varchenko v c).mulVec uGlob) Q := by
    intro Q
    rw [Matrix.mulVec, dotProduct]
    have hsum_lift : (∑ R : Chamber v c, varchenko v c Q R * uGlob R) =
        ∑ C : Chamber vloc 0, varchenko v c Q (liftC C) * uLoc C := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftC))]
      · rw [Finset.sum_image (fun a _ b _ h => hlift_inj h)]
        refine Finset.sum_congr rfl fun C _ => by rw [huGlob_lift C]
      · intro R _ hnm
        have h0 : uGlob R = 0 := by
          simp only [uGlob]
          rw [dif_neg]
          rintro ⟨C, rfl⟩
          exact hnm (Finset.mem_image_of_mem liftC (Finset.mem_univ C))
        rw [h0, mul_zero]
    rw [hsum_lift]
    have hfactor : (∑ C : Chamber vloc 0, varchenko v c Q (liftC C) * uLoc C) =
        X ^ sepOut Q * ∑ C : Chamber vloc 0, varchenko vloc 0 (restC Q) C * uLoc C := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      simp only [varchenko, hsep_decomp Q C, pow_add]
      ring
    rw [hfactor, hVloc_mul (restC Q)]
    exact ⟨X ^ sepOut Q * ((1 - X ^ 2 : Polynomial ℤ) ^ (r - 1) *
      ((if restC Q = P₀ then 1 else 0) + s * (if restC Q = oppChamber vloc P₀ then 1 else 0))),
      by ring⟩
  have hmul_eq : (W.mulVec ((varchenko v c).mulVec uGlob)) (liftC P₀) =
      (1 - X ^ 2 : Polynomial ℤ) ^ d * W₀ P₀ P₀ := by
    rw [Matrix.mulVec_mulVec, hWV, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, huGlob_lift P₀]
    simp only [uLoc, hW₀_opp, mul_zero, add_zero]
  rw [← hmul_eq, Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun Q _ => dvd_mul_of_dvd_right (hVglob_dvd Q) _

private lemma exists_W_imp_semigeneral {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (hv : ∀ i, v i ≠ 0)
    (hW : ∃ W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ),
      W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ d) • (1 : Matrix _ _ _)) :
    semigeneral v c := by
  classical
  rcases hW with ⟨W, hWV⟩
  by_contra hnsg
  unfold semigeneral at hnsg
  push Not at hnsg
  rcases hnsg with ⟨I₀, ⟨x_init, hx_init⟩, hI₀_dep⟩
  let Bad (r : ℕ) : Prop :=
    ∃ x₀ : Point d,
      let J := Finset.univ.filter fun i : Fin m => v i ⬝ᵥ x₀ = c i
      ¬ LinearIndependent ℝ (fun i : J => v i.val) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : J => v i.val)) = r
  have hex_bad : ∃ r : ℕ, Bad r := by
    let J₀ := Finset.univ.filter fun i : Fin m => v i ⬝ᵥ x_init = c i
    have hI_sub : I₀ ⊆ J₀ := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx_init i hi⟩
    have hJ₀_dep : ¬ LinearIndependent ℝ (fun i : J₀ => v i.val) := fun hli =>
      hI₀_dep (hli.comp (fun i : I₀ => (⟨i.val, hI_sub i.2⟩ : J₀))
        (fun _ _ h => Subtype.ext (Subtype.mk.inj h)))
    exact ⟨Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : J₀ => v i.val)), x_init, hJ₀_dep, rfl⟩
  let r := Nat.find hex_bad
  have hr_spec : Bad r := Nat.find_spec hex_bad
  have hr_min : ∀ r' < r, ¬ Bad r' := fun r' hr' => Nat.find_min hex_bad hr'
  rcases hr_spec with ⟨x₀, hJ_dep, hJ_rank⟩
  let J : Finset (Fin m) := Finset.univ.filter fun i : Fin m => v i ⬝ᵥ x₀ = c i
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq0 : r = 0 := by omega
    rw [hr_eq0] at hJ_rank
    apply hJ_dep
    have hJ_empty : J = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hmem : v i ∈ Submodule.span ℝ (Set.range fun j : J => v j.val) :=
        Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have hbot : Submodule.span ℝ (Set.range fun j : J => v j.val) = ⊥ :=
        Submodule.finrank_eq_zero.mp hJ_rank
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv i hmem
    have : IsEmpty J := ⟨fun i => Finset.notMem_empty i.val (hJ_empty ▸ i.2)⟩
    exact linearIndependent_empty_type
  let k := J.card
  have hkr : r < k := by
    have hle : r ≤ k := by
      rw [← hJ_rank]
      have hset : (Set.range fun i : J => v i.val) = ↑(Finset.univ.image fun i : J => v i.val) := by
        ext z; simp
      rw [hset]
      have hcard_le : (↑(Finset.univ.image fun i : J => v i.val) : Set (Point d)).toFinset.card ≤
          (Finset.univ.image fun i : J => v i.val).card :=
        Finset.card_le_card fun z hz => Finset.mem_coe.mp (Set.mem_toFinset.mp hz)
      exact (finrank_span_le_card _).trans (hcard_le.trans (Finset.card_image_le.trans (by simp [k])))
    by_contra hnot
    have heq : k = r := by omega
    apply hJ_dep
    have hcard : Fintype.card J =
        Set.finrank ℝ (Set.range fun i : J => v i.val) := by
      change Fintype.card J = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : J => v i.val))
      rw [Fintype.card_coe, hJ_rank, ← heq]
    exact linearIndependent_iff_card_eq_finrank_span.mpr hcard
  -- Reindex J as Fin k and project onto its r-dimensional span
  let eJ : Fin k ≃ J := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let vJ : Fin k → Point d := fun j => v (eJ j).val
  obtain ⟨r', π, ι, vloc, _, hπι, hdot1, hdot2, hιv, hfull_loc, hli_loc⟩ := exists_lineality_proj vJ
  have hr'_eq : r' = r := by
    have hspan_eq : Submodule.span ℝ (Set.range vJ) =
        Submodule.span ℝ (Set.range fun i : J => v i.val) := by
      congr 1; ext z; simp only [Set.mem_range, vJ]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨eJ j, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨eJ.symm i, by simp⟩
    have hspan_vloc : Submodule.span ℝ (Set.range vloc) = ⊤ :=
      span_eq_top_of_fullRank vloc hfull_loc
    have hmap : Submodule.map ι (Submodule.span ℝ (Set.range vloc)) =
        Submodule.span ℝ (Set.range vJ) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1; ext z; simp [Function.comp, hιv]
    have hinj_ι : Function.Injective ι := Function.LeftInverse.injective hπι
    have hfr1 : Module.finrank ℝ (Submodule.span ℝ (Set.range vloc)) = r' := by
      rw [hspan_vloc, finrank_top, Module.finrank_fin_fun]
    have hfr2 : Module.finrank ℝ (Submodule.map ι (Submodule.span ℝ (Set.range vloc))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range vloc)) :=
      (Submodule.equivMapOfInjective ι hinj_ι _).finrank_eq.symm
    rw [hmap, hspan_eq, hJ_rank, hfr1] at hfr2
    exact hfr2.symm
  subst hr'_eq
  have hvloc_ne : ∀ j : Fin k, vloc j ≠ 0 := by
    intro j h0
    have := hιv j
    rw [h0, map_zero] at this
    exact hv (eJ j).val this.symm
  -- Helper: small step x₀ + ε • ι y preserves strict signs outside J
  have hstep_out : ∀ y : Point r,
      ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin m, i ∉ J →
        (c i < v i ⬝ᵥ x₀ → c i < v i ⬝ᵥ (x₀ + ε • ι y)) ∧
        (v i ⬝ᵥ x₀ < c i → v i ⬝ᵥ (x₀ + ε • ι y) < c i) := by
    intro y
    let out : Finset (Fin m) := Finset.univ.filter fun i => i ∉ J
    let bound (i : Fin m) : ℝ := |v i ⬝ᵥ x₀ - c i| / (2 * (|v i ⬝ᵥ ι y| + 1))
    let ε : ℝ := if h : out.Nonempty then out.inf' h bound else 1
    have hε : 0 < ε := by
      dsimp only [ε]
      split_ifs with h
      · rw [Finset.lt_inf'_iff]
        intro i hi
        have hni : i ∉ J := (Finset.mem_filter.mp hi).2
        have hne : v i ⬝ᵥ x₀ - c i ≠ 0 := by
          intro h0; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩)
        exact div_pos (abs_pos.mpr hne) (by positivity)
      · exact zero_lt_one
    refine ⟨ε, hε, fun i hi => ?_⟩
    have hi_out : i ∈ out := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hε_le : ε ≤ bound i := by
      dsimp only [ε]; rw [dif_pos ⟨i, hi_out⟩]; exact Finset.inf'_le bound hi_out
    have hmul : ε * (2 * (|v i ⬝ᵥ ι y| + 1)) ≤ |v i ⬝ᵥ x₀ - c i| :=
      (le_div_iff₀ (by positivity)).mp hε_le
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    constructor
    · intro hgt
      have hpos : 0 < v i ⬝ᵥ x₀ - c i := by linarith
      rw [abs_of_pos hpos] at hmul
      have h1 : -(v i ⬝ᵥ ι y) ≤ |v i ⬝ᵥ ι y| := neg_le_abs _
      nlinarith
    · intro hlt
      have hneg : v i ⬝ᵥ x₀ - c i < 0 := by linarith
      rw [abs_of_neg hneg] at hmul
      have h1 : v i ⬝ᵥ ι y ≤ |v i ⬝ᵥ ι y| := le_abs_self _
      nlinarith
  -- Minimality on vloc: every nonzero y has linearly independent zero set!
  have hmin_loc : ∀ y : Point r, y ≠ 0 →
      LinearIndependent ℝ (fun j : (Finset.univ.filter fun i : Fin k => vloc i ⬝ᵥ y = 0) =>
        vloc j.val) := by
    intro y hy
    obtain ⟨ε, hε, hstep⟩ := hstep_out y
    let x₁ : Point d := x₀ + ε • ι y
    let J₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m => v i ⬝ᵥ x₁ = c i
    let Zy : Finset (Fin k) := Finset.univ.filter fun j : Fin k => vloc j ⬝ᵥ y = 0
    have hJ₁_sub_J : J₁ ⊆ J := by
      intro i hi
      by_contra hni
      have hne : v i ⬝ᵥ x₀ ≠ c i := fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have heq : v i ⬝ᵥ x₁ = c i := (Finset.mem_filter.mp hi).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt ((hstep i hni).2 hlt) heq
      · exact ne_of_gt ((hstep i hni).1 hgt) heq
    have hZy_eq : ∀ j : Fin k, (eJ j).val ∈ J₁ ↔ j ∈ Zy := by
      intro j
      simp only [J₁, Zy, mem_filter, mem_univ, true_and, x₁]
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h0 : v (eJ j).val ⬝ᵥ x₀ = c (eJ j).val := (Finset.mem_filter.mp (eJ j).2).2
      rw [h0, show v (eJ j).val ⬝ᵥ ι y = vloc j ⬝ᵥ y from hdot2 j y]
      constructor
      · intro h; exact (mul_eq_zero.mp (by linarith)).resolve_left hε.ne'
      · intro h; rw [h, mul_zero, add_zero]
    -- Show finrank (span (v|_J₁)) < r because ι y ∈ span (v|_J) \ {0} is orthogonal to v|_J₁
    let U₁ : Submodule ℝ (Point d) := Submodule.span ℝ (Set.range fun i : J₁ => v i.val)
    let UJ : Submodule ℝ (Point d) := Submodule.span ℝ (Set.range fun i : J => v i.val)
    have hU₁_le : U₁ ≤ UJ := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩; exact ⟨⟨i.val, hJ₁_sub_J i.2⟩, rfl⟩)
    have hιy_in : ι y ∈ UJ := by
      have hy_in : y ∈ Submodule.span ℝ (Set.range vloc) := by
        rw [span_eq_top_of_fullRank vloc hfull_loc]
        exact Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_in
      · rintro _ ⟨j, rfl⟩; rw [hιv j]; exact Submodule.subset_span ⟨eJ j, rfl⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
      · intro a b _ hb; rw [map_smul]; exact Submodule.smul_mem _ a hb
    have hιy_not_in : ι y ∉ U₁ := by
      intro hin
      have horth : ∀ z ∈ U₁, z ⬝ᵥ ι y = 0 := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨i, rfl⟩
          dsimp only
          let j : Fin k := eJ.symm ⟨i.val, hJ₁_sub_J i.2⟩
          have hj_eq : (eJ j).val = i.val := by simp [j]
          have hj_in : j ∈ Zy := (hZy_eq j).mp (hj_eq ▸ i.2)
          rw [← hj_eq, show v (eJ j).val ⬝ᵥ ι y = vloc j ⬝ᵥ y from hdot2 j y]
          exact (Finset.mem_filter.mp hj_in).2
        · simp
        · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
        · intro a b _ hb; rw [smul_dotProduct, hb, smul_zero]
      have hιy_ne : ι y ≠ 0 := fun h0 => hy (by rw [← hπι y, h0, map_zero])
      exact ne_of_gt (dotProduct_self_pos hιy_ne) (horth (ι y) hin)
    have hU₁_lt : U₁ < UJ := lt_of_le_of_ne hU₁_le fun heq => hιy_not_in (heq ▸ hιy_in)
    have hfr_lt : Module.finrank ℝ U₁ < r := by
      rw [← hJ_rank]
      exact Submodule.finrank_lt_finrank_of_lt hU₁_lt
    have hJ₁_li : LinearIndependent ℝ (fun i : J₁ => v i.val) := by
      by_contra hdep
      exact hr_min (Module.finrank ℝ U₁) hfr_lt ⟨x₁, hdep, rfl⟩
    rw [← hli_loc Zy]
    exact hJ₁_li.comp (fun j : Zy => (⟨(eJ j.val).val, (hZy_eq j.val).mpr j.2⟩ : J₁))
      (fun _ _ h => Subtype.ext (eJ.injective (Subtype.ext (Subtype.mk.inj h))))
  -- Obtain W₀ for the minimal central arrangement vloc
  obtain ⟨W₀, hW₀_symm, hW₀_prod, hW₀_diag⟩ :=
    central_minimal_quasi_inverse hr_pos hkr vloc hvloc_ne hfull_loc hmin_loc
  -- Lift local chambers to global chambers, and restrict global chambers to local chambers
  let Sout : Finset (Fin m) := Finset.univ.filter fun i => i ∉ J ∧ c i < v i ⬝ᵥ x₀
  let liftC (C : Chamber vloc 0) : Chamber v c :=
    ⟨Sout ∪ C.val.map (eJ.toEmbedding.trans (Function.Embedding.subtype _)), by
      rcases C.2 with ⟨y, hy⟩
      obtain ⟨ε, hε, hstep⟩ := hstep_out y
      refine ⟨x₀ + ε • ι y, fun i => ?_⟩
      by_cases hiJ : i ∈ J
      · let j : Fin k := eJ.symm ⟨i, hiJ⟩
        have hj_eq : (eJ j).val = i := by simp [j]
        have h0 : v i ⬝ᵥ x₀ = c i := (Finset.mem_filter.mp hiJ).2
        have hdot : v i ⬝ᵥ (x₀ + ε • ι y) = c i + ε * (vloc j ⬝ᵥ y) := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, h0, ← hj_eq,
            show v (eJ j).val ⬝ᵥ ι y = vloc j ⬝ᵥ y from hdot2 j y]
        have hmem_iff : i ∈ Sout ∪ C.val.map (eJ.toEmbedding.trans (Function.Embedding.subtype _)) ↔
            j ∈ C.val := by
          simp only [Sout, mem_union, mem_filter, mem_univ, true_and, hiJ, not_true_eq_false,
            false_and, false_or, mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            Function.Embedding.coe_subtype]
          constructor
          · rintro ⟨j', hj', heq⟩
            have : j' = j := eJ.injective (Subtype.ext (heq.trans hj_eq.symm))
            exact this ▸ hj'
          · intro hj; exact ⟨j, hj, hj_eq⟩
        have hyj := hy j; simp only [Pi.zero_apply] at hyj
        rw [hdot]
        by_cases hjC : j ∈ C.val
        · rw [if_pos (hmem_iff.mpr hjC)]; rw [if_pos hjC] at hyj; nlinarith
        · rw [if_neg (mt hmem_iff.mp hjC)]; rw [if_neg hjC] at hyj; nlinarith
      · have hnm : i ∉ C.val.map (eJ.toEmbedding.trans (Function.Embedding.subtype _)) := by
          simp only [mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            Function.Embedding.coe_subtype, not_exists, not_and]
          intro j _ heq; exact hiJ (heq ▸ (eJ j).2)
        have hne : v i ⬝ᵥ x₀ ≠ c i := fun h => hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        by_cases hgt : c i < v i ⬝ᵥ x₀
        · have hmem : i ∈ Sout := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiJ, hgt⟩
          rw [if_pos (Finset.mem_union_left _ hmem)]
          exact (hstep i hiJ).1 hgt
        · have hlt : v i ⬝ᵥ x₀ < c i := lt_of_le_of_ne (le_of_not_gt hgt) hne
          have hns : i ∉ Sout := by simp [Sout, hgt]
          rw [if_neg (by simp [hns, hnm])]
          exact (hstep i hiJ).2 hlt⟩
  have hlift_inj : Function.Injective liftC := by
    intro C₁ C₂ heq
    apply Subtype.ext; ext j
    have h1 := Finset.ext_iff.mp (congrArg Subtype.val heq) (eJ j).val
    have hns : (eJ j).val ∉ Sout := by simp [Sout, (eJ j).2]
    simp only [liftC, mem_union, hns, false_or, mem_map, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype] at h1
    constructor
    · intro hj
      rcases h1.mp ⟨j, hj, rfl⟩ with ⟨j', hj', he⟩
      exact (eJ.injective (Subtype.ext he)) ▸ hj'
    · intro hj
      rcases h1.mpr ⟨j, hj, rfl⟩ with ⟨j', hj', he⟩
      exact (eJ.injective (Subtype.ext he)) ▸ hj'
  let restC (Q : Chamber v c) : Chamber vloc 0 :=
    ⟨Finset.univ.filter fun j : Fin k => (eJ j).val ∈ Q.val, by
      rcases Q.2 with ⟨xQ, hxQ⟩
      refine ⟨π (xQ - x₀), fun j => ?_⟩
      simp only [Pi.zero_apply, mem_filter, mem_univ, true_and]
      have h0 : v (eJ j).val ⬝ᵥ x₀ = c (eJ j).val := (Finset.mem_filter.mp (eJ j).2).2
      have hdot : vloc j ⬝ᵥ π (xQ - x₀) = v (eJ j).val ⬝ᵥ xQ - c (eJ j).val := by
        rw [hdot1 j (xQ - x₀), dotProduct_sub, h0]
      rw [hdot]
      have hqj := hxQ (eJ j).val
      by_cases hj : (eJ j).val ∈ Q.val
      · rw [if_pos hj] at hqj ⊢; linarith
      · rw [if_neg hj] at hqj ⊢; linarith⟩
  let sepOut (Q : Chamber v c) : ℕ :=
    (((Q.val \ J) \ Sout) ∪ (Sout \ (Q.val \ J))).card
  have hsep_decomp : ∀ (Q : Chamber v c) (C : Chamber vloc 0),
      sep Q (liftC C) = sepOut Q + sep (restC Q) C := by
    intro Q C
    unfold sep
    rw [← card_filter_add_not _ (· ∉ J)]
    congr 1
    · -- Outside J
      dsimp only [sepOut]
      congr 1; ext i
      have hnmC : i ∉ J → i ∉ C.val.map (eJ.toEmbedding.trans (Function.Embedding.subtype _)) := by
        intro hni; simp only [mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Function.Embedding.coe_subtype, not_exists, not_and]
        intro j _ heq; exact hni (heq ▸ (eJ j).2)
      have hS_sub : ∀ x ∈ Sout, x ∉ J := fun x hx => (Finset.mem_filter.mp hx).2.1
      simp only [liftC, mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨(⟨hq, hl⟩ | ⟨hl, hq⟩), hni⟩
        · exact Or.inl ⟨⟨hq, hni⟩, fun hs => hl (Or.inl hs)⟩
        · rcases hl with hs | hc
          · exact Or.inr ⟨hs, fun h => hq h.1⟩
          · exact absurd hc (hnmC hni)
      · rintro (⟨⟨hq, hni⟩, hns⟩ | ⟨hs, hnq⟩)
        · exact ⟨Or.inl ⟨hq, by simp [hns, hnmC hni]⟩, hni⟩
        · have hni := hS_sub i hs
          exact ⟨Or.inr ⟨Or.inl hs, fun hq => hnq ⟨hq, hni⟩⟩, hni⟩
    · -- Inside J
      refine Finset.card_bij (fun i hi => eJ.symm ⟨i, not_not.mp (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro i hi
        have hiJ : i ∈ J := not_not.mp (Finset.mem_filter.mp hi).2
        have hdiff := (Finset.mem_filter.mp hi).1
        let j := eJ.symm ⟨i, hiJ⟩
        have hj_eq : (eJ j).val = i := by simp [j]
        have hns : i ∉ Sout := by simp [Sout, hiJ]
        have hmem_lift : i ∈ (liftC C).val ↔ j ∈ C.val := by
          simp only [liftC, mem_union, hns, false_or, mem_map, Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
          constructor
          · rintro ⟨j', hj', heq⟩
            exact (eJ.injective (Subtype.ext (heq.trans hj_eq.symm))) ▸ hj'
          · intro hj; exact ⟨j, hj, hj_eq⟩
        simp only [mem_union, mem_sdiff] at hdiff
        simp only [restC, mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
        have hj_eq' : (eJ (eJ.symm ⟨i, hiJ⟩)).val = i := by simp
        rw [hj_eq']
        rcases hdiff with ⟨hq, hl⟩ | ⟨hl, hq⟩
        · exact Or.inl ⟨hq, mt hmem_lift.mpr hl⟩
        · exact Or.inr ⟨hmem_lift.mp hl, hq⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : (⟨i₁, not_not.mp (Finset.mem_filter.mp hi₁).2⟩ : J) =
            ⟨i₂, not_not.mp (Finset.mem_filter.mp hi₂).2⟩ := eJ.symm.injective heq
        exact congrArg Subtype.val h1
      · intro j hj
        refine ⟨(eJ j).val, ?_, by simp⟩
        have hiJ : (eJ j).val ∈ J := (eJ j).2
        have hns : (eJ j).val ∉ Sout := by simp [Sout, hiJ]
        have hmem_lift : (eJ j).val ∈ (liftC C).val ↔ j ∈ C.val := by
          simp only [liftC, mem_union, hns, false_or, mem_map, Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
          constructor
          · rintro ⟨j', hj', heq⟩; exact (eJ.injective (Subtype.ext heq)) ▸ hj'
          · intro hjC; exact ⟨j, hjC, rfl⟩
        simp only [restC, mem_union, mem_sdiff, mem_filter, mem_univ, true_and] at hj
        simp only [mem_filter, mem_union, mem_sdiff, not_not, hiJ, and_true]
        rcases hj with ⟨hq, hjc⟩ | ⟨hjc, hq⟩
        · exact Or.inl ⟨hq, mt hmem_lift.mp hjc⟩
        · exact Or.inr ⟨hmem_lift.mpr hjc, hq⟩
  -- Pick any local chamber P₀ and apply the two signs s ∈ {1, -1}
  obtain ⟨P₀⟩ := exists_chamber_central vloc hvloc_ne
  have hdvd_sign : ∀ s : Polynomial ℤ, s = 1 ∨ s = -1 →
      (1 + s * (-1 : Polynomial ℤ) ^ (r - 1) * X ^ k) ∣
        (1 - X ^ 2 : Polynomial ℤ) ^ d * W₀ P₀ P₀ :=
    lift_chamber_divisibility v c vloc (by omega) W hWV W₀ hW₀_symm hW₀_prod P₀ (hW₀_diag P₀).1
      liftC hlift_inj restC sepOut hsep_decomp
  -- Extract divisibility by both `1 + X^k` and `1 - X^k`
  have hdvd_plus : (1 + X ^ k : Polynomial ℤ) ∣ (1 - X ^ 2 : Polynomial ℤ) ^ d * W₀ P₀ P₀ := by
    rcases (show (-1 : Polynomial ℤ) ^ (r - 1) = 1 ∨ (-1 : Polynomial ℤ) ^ (r - 1) = -1 by
      rcases Nat.even_or_odd (r - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; rw [ht, ← two_mul, pow_mul]; norm_num
      · right; rw [ht, pow_add, pow_mul]; norm_num) with h | h
    · simpa [h] using hdvd_sign 1 (Or.inl rfl)
    · simpa [h] using hdvd_sign (-1) (Or.inr rfl)
  have hdvd_minus : (1 - X ^ k : Polynomial ℤ) ∣ (1 - X ^ 2 : Polynomial ℤ) ^ d * W₀ P₀ P₀ := by
    rcases (show (-1 : Polynomial ℤ) ^ (r - 1) = 1 ∨ (-1 : Polynomial ℤ) ^ (r - 1) = -1 by
      rcases Nat.even_or_odd (r - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; rw [ht, ← two_mul, pow_mul]; norm_num
      · right; rw [ht, pow_add, pow_mul]; norm_num) with h | h
    · have h1 := hdvd_sign (-1) (Or.inr rfl)
      rw [h] at h1
      convert h1 using 1; ring
    · have h1 := hdvd_sign 1 (Or.inl rfl)
      rw [h] at h1
      convert h1 using 1; ring
  exact poly_degree_contradiction hr_pos hkr (W₀ P₀ P₀) (hW₀_diag P₀).2.1 (hW₀_diag P₀).2.2
    hdvd_plus hdvd_minus

private theorem main_proof : type_of% @OMA.S_mo_378052.main := fun _d _m hd v c hv =>
  ⟨exists_W_imp_semigeneral v c hv, semigeneral_imp_exists_W hd v c hv⟩

end MO378052

theorem OMA.solution : type_of% @OMA.S_mo_378052.main :=
  MO378052.main_proof
