import OMAStatements.S_mo_395550
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open ContinuousLinearMap Filter Topology

noncomputable section

namespace OMA.S_mo_395550

private theorem separateSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) {y : E} (hy : y ∉ closure (S : Set E)) :
    ∃ f : StrongDual ℂ E, (∀ z ∈ S, f z = 0) ∧ f y ≠ 0 := by
  let q : E →L[ℂ] E ⧸ S := S.mkQ.mkContinuous 1 (by
    intro x
    change ‖(Submodule.Quotient.mk x : E ⧸ S)‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using Submodule.Quotient.norm_mk_le S x)
  have hq : ‖q y‖ ≠ 0 := by
    intro h
    exact hy ((QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure (S := S.toAddSubgroup)).mp h)
  obtain ⟨f, -, hf⟩ := exists_dual_vector ℂ (q y) hq
  refine ⟨f.comp q, ?_, ?_⟩
  · intro z hz
    change f (Submodule.Quotient.mk z) = 0
    have hzero : (Submodule.Quotient.mk z : E ⧸ S) = 0 :=
      (Submodule.Quotient.mk_eq_zero (p := S)).mpr hz
    rw [hzero, map_zero]
  · change f (q y) ≠ 0
    rw [hf]
    exact fun hz => hq (Complex.ofReal_eq_zero.mp hz)

private theorem annihilator_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S T : Submodule ℂ E) (hS : IsClosed (S : Set E)) (hT : IsClosed (T : Set E))
    (h : ∀ f : StrongDual ℂ E, (∀ z ∈ S, f z = 0) ↔ (∀ z ∈ T, f z = 0)) :
    S = T := by
  apply le_antisymm
  · intro y hy
    by_contra hyn
    obtain ⟨f, hf, hfy⟩ := separateSubmodule T (y := y) (by
      rw [hT.closure_eq]
      exact hyn)
    exact hfy ((h f).mpr hf y hy)
  · intro y hy
    by_contra hyn
    obtain ⟨f, hf, hfy⟩ := separateSubmodule S (y := y) (by
      rw [hS.closure_eq]
      exact hyn)
    exact hfy ((h f).mp hf y hy)

variable {A : Type*} [NonUnitalCStarAlgebra A]

private theorem restrictCenter_apply (φ : StrongDual ℂ A) (z : algebraCenter A) :
    restrictCenter A φ z = φ z := rfl

private theorem commutatorFunctional_apply (a : A) (φ : StrongDual ℂ A) (x : A) :
    commutatorFunctional A a φ x = φ (a * x - x * a) := rfl

private theorem mem_bidualCenter_iff (x : Bidual A) :
    x ∈ bidualCenter A ↔ ∀ f ∈ commutatorSpan A, x f = 0 := by
  constructor
  · intro hx f hf
    have h : commutatorSpan A ≤ x.ker :=
      Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr (by
          rintro _ ⟨a, φ, rfl⟩
          exact hx a φ))
        x.isClosed_ker
    exact h hf
  · intro hx a φ
    exact hx _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, φ, rfl⟩))

private theorem mem_centerBidualImage_iff (x : Bidual A) :
    x ∈ centerBidualImage A ↔ ∀ f ∈ (restrictCenter A).ker, x f = 0 := by
  let r := restrictCenter A
  constructor
  · rintro ⟨g, rfl⟩ f hf
    change g (r f) = 0
    rw [show r f = 0 from hf, map_zero]
  · intro hx
    have hext (g : StrongDual ℂ (algebraCenter A)) :
        ∃ f : StrongDual ℂ A, r f = g ∧ ‖f‖ = ‖g‖ :=
      (exists_extension_norm_eq (algebraCenter A) g).imp
        fun _ h => ⟨ContinuousLinearMap.ext h.1, h.2⟩
    have hs : Function.Surjective r := fun g => (hext g).imp fun _ h => h.1
    let e := r.toLinearMap.quotKerEquivOfSurjective hs
    have hker : r.ker ≤ x.ker := fun f hf => hx f hf
    let g := (r.ker.liftQ x.toLinearMap hker).comp e.symm.toLinearMap
    have hg (f : StrongDual ℂ A) : g (r f) = x f := by
      change (r.ker.liftQ x.toLinearMap hker) (e.symm (r.toLinearMap f)) = x f
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
      rfl
    have hnorm (z : StrongDual ℂ (algebraCenter A)) : ‖g z‖ ≤ ‖x‖ * ‖z‖ := by
      obtain ⟨f, rfl, hf⟩ := hext z
      rw [hg, ← hf]
      exact x.le_opNorm f
    refine ⟨g.mkContinuous ‖x‖ hnorm, ContinuousLinearMap.ext fun f => ?_⟩
    exact hg f

private theorem center_equality_criterion (A : Type*) [NonUnitalCStarAlgebra A] :
    centerBidualImage A ⊆ bidualCenter A ∧
      (centerBidualImage A = bidualCenter A ↔ commutatorSpan A = (restrictCenter A).ker) := by
  have hle : commutatorSpan A ≤ (restrictCenter A).ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (restrictCenter A).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨a, φ, rfl⟩
    apply ContinuousLinearMap.ext
    intro z
    change restrictCenter A (commutatorFunctional A a φ) z = 0
    rw [restrictCenter_apply, commutatorFunctional_apply]
    have hz := ((NonUnitalSubalgebra.mem_center_iff (R := ℂ)).mp z.2) a
    simp [hz]
  constructor
  · intro x hx
    exact (mem_bidualCenter_iff x).mpr fun f hf =>
      (mem_centerBidualImage_iff x).mp hx f (hle hf)
  · constructor
    · intro h
      apply annihilator_injective _ _ (Submodule.isClosed_topologicalClosure _) (restrictCenter A).isClosed_ker
      intro x
      calc
        (∀ z ∈ commutatorSpan A, x z = 0) ↔ x ∈ bidualCenter A := (mem_bidualCenter_iff x).symm
        _ ↔ x ∈ centerBidualImage A := by rw [h]
        _ ↔ _ := mem_centerBidualImage_iff x
    · intro h
      ext x
      rw [mem_bidualCenter_iff, mem_centerBidualImage_iff, h]


section Operators

open InnerProductSpace
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev FiniteSubspace (H : Type*) [AddCommGroup H] [Module ℂ H] :=
  {V : Submodule ℂ H // FiniteDimensional ℂ V}

private instance (V : FiniteSubspace H) : FiniteDimensional ℂ V.1 := V.2

private instance : Nonempty (FiniteSubspace H) := ⟨⟨⊥, inferInstance⟩⟩

private instance : IsDirectedOrder (FiniteSubspace H) where
  directed V W := by
    refine ⟨⟨V.1 ⊔ W.1, inferInstance⟩, ?_, ?_⟩
    · exact (show V.1 ≤ V.1 ⊔ W.1 from le_sup_left)
    · exact (show W.1 ≤ V.1 ⊔ W.1 from le_sup_right)

private abbrev Operators (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :=
  H →L[ℂ] H

private def finiteRange : Submodule ℂ (Operators H) where
  carrier := {T | ∃ V : FiniteSubspace H, ∀ x, T x ∈ V.1}
  zero_mem' := ⟨⟨⊥, inferInstance⟩, by simp⟩
  add_mem' := by
    rintro S T ⟨V, hV⟩ ⟨W, hW⟩
    exact ⟨⟨V.1 ⊔ W.1, Submodule.finiteDimensional_sup V.1 W.1⟩, fun x =>
      (V.1 ⊔ W.1).add_mem ((show V.1 ≤ V.1 ⊔ W.1 from le_sup_left) (hV x)) ((show W.1 ≤ V.1 ⊔ W.1 from le_sup_right) (hW x))⟩
  smul_mem' := by
    rintro c T ⟨V, hV⟩
    exact ⟨V, fun x => V.1.smul_mem c (hV x)⟩

private theorem norm_add_sq_le_of_orthogonal_ranges {S T : Operators H} {V : Submodule ℂ H}
    (hS : ∀ x, S x ∈ V) (hT : ∀ x, T x ∈ Vᗮ) :
    ‖S + T‖ ^ 2 ≤ ‖S‖ ^ 2 + ‖T‖ ^ 2 := by
  have hST : star S * T = 0 := by
    ext x : 1
    apply ext_inner_right ℂ
    intro y
    change inner ℂ (S.adjoint (T x)) y = inner ℂ 0 y
    rw [adjoint_inner_left, inner_zero_left]
    exact Submodule.inner_left_of_mem_orthogonal (hS y) (hT x)
  have hTS : star T * S = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hST
  have heq : star (S + T) * (S + T) = star S * S + star T * T := by
    simp [star_add, add_mul, mul_add, hST, hTS]
  simpa only [CStarRing.norm_star_mul_self, ← pow_two] using
    (heq ▸ norm_add_le (star S * S) (star T * T) :
      ‖star (S + T) * (S + T)‖ ≤ ‖star S * S‖ + ‖star T * T‖)

/-- A bounded functional is uniformly small on bounded finite-rank operators
whose ranges lie in the orthogonal complement of a sufficiently large subspace. -/
private theorem exists_small_on_orthogonal (φ : StrongDual ℂ (Operators H))
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ V : FiniteSubspace H, ∀ T : Operators H, T ∈ finiteRange →
      (∀ x, T x ∈ V.1ᗮ) → ‖T‖ ≤ C → ‖φ T‖ < ε := by
  by_contra! h
  let K := ‖φ‖ * C ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsum (n : ℕ) :
      ∃ S : Operators H, S ∈ finiteRange ∧ ‖S‖ ^ 2 ≤ (n : ℝ) * K ^ 2 ∧
        (n : ℝ) * ε ^ 2 ≤ (φ S).re := by
    induction n with
    | zero => exact ⟨0, Submodule.zero_mem _, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨S, ⟨V, hSV⟩, hS, hφS⟩ := ih
      obtain ⟨T, hT, hTV, hTC, hφT⟩ := h V
      let c := star (φ T)
      have hc : ‖c • T‖ ≤ K := calc
        ‖c • T‖ = ‖φ T‖ * ‖T‖ := by rw [norm_smul, show c = star (φ T) from rfl, norm_star]
        _ ≤ (‖φ‖ * C) * C := by
          gcongr
          exact (φ.le_opNorm T).trans (by gcongr)
        _ = K := by dsimp [K]; ring
      have horth : ∀ x, (c • T) x ∈ V.1ᗮ :=
        fun x => V.1ᗮ.smul_mem c (hTV x)
      have hsq := norm_add_sq_le_of_orthogonal_ranges hSV horth
      have hcsq : ‖c • T‖ ^ 2 ≤ K ^ 2 := by gcongr
      have hval : (φ (S + c • T)).re = (φ S).re + ‖φ T‖ ^ 2 := by
        simp only [map_add, map_smul, Complex.add_re, smul_eq_mul, c, Complex.star_def]
        rw [mul_comm (starRingEnd ℂ (φ T)) (φ T), Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      have hφTsq : ε ^ 2 ≤ ‖φ T‖ ^ 2 := by gcongr
      refine ⟨S + c • T, finiteRange.add_mem ⟨V, hSV⟩ (finiteRange.smul_mem c hT), ?_, ?_⟩
      · push_cast
        nlinarith only [hsq, hS, hcsq]
      · rw [hval]
        push_cast
        nlinarith only [hφS, hφTsq]
  obtain ⟨n, hn⟩ := exists_nat_gt (‖φ‖ ^ 2 * K ^ 2 / ε ^ 4)
  have hε4 : 0 < ε ^ 4 := by positivity
  have hn' : ‖φ‖ ^ 2 * K ^ 2 < (n : ℝ) * ε ^ 4 := (div_lt_iff₀ hε4).mp hn
  have hnpos : 0 < (n : ℝ) := by
    by_contra! hzero
    have hn0 : (n : ℝ) = 0 := le_antisymm hzero (Nat.cast_nonneg n)
    rw [hn0, zero_mul] at hn'
    exact (not_lt_of_ge (by positivity : 0 ≤ ‖φ‖ ^ 2 * K ^ 2)) hn'
  obtain ⟨S, -, hS, hφS⟩ := hsum n
  have hval : (n : ℝ) * ε ^ 2 ≤ ‖φ‖ * ‖S‖ :=
    hφS.trans ((Complex.re_le_norm _).trans (φ.le_opNorm S))
  have hvalsq : ((n : ℝ) * ε ^ 2) ^ 2 ≤ (‖φ‖ * ‖S‖) ^ 2 := by gcongr
  rw [mul_pow, mul_pow] at hvalsq
  have hbound := hvalsq.trans (mul_le_mul_of_nonneg_left hS (sq_nonneg ‖φ‖))
  apply (not_lt_of_ge _ hn')
  apply le_of_mul_le_mul_left _ hnpos
  convert hbound using 1 <;> ring

private theorem tendsto_commutator_projection (a : Operators H)
    (φ : StrongDual ℂ (Operators H)) :
    Tendsto (fun X : FiniteSubspace H => commutatorFunctional (Operators H) a φ X.1.starProjection)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, hV⟩ := exists_small_on_orthogonal φ (‖a‖ + ‖a‖) ε (by positivity) hε
  let V' := V.1.map a.adjoint.toLinearMap
  have : FiniteDimensional ℂ V' := Module.Finite.map _ _
  let W : FiniteSubspace H := ⟨V.1 ⊔ V', Submodule.finiteDimensional_sup _ _⟩
  filter_upwards [eventually_ge_atTop W] with X hX
  change W.1 ≤ X.1 at hX
  let P := X.1.starProjection
  rw [dist_zero_right, commutatorFunctional_apply]
  apply hV (a * P - P * a)
  · let X' := X.1.map a.toLinearMap
    have : FiniteDimensional ℂ X' := Module.Finite.map _ _
    refine (finiteRange (H := H)).sub_mem ?_ ?_
    · exact ⟨⟨X', inferInstance⟩, fun x =>
        Submodule.mem_map_of_mem (X.1.starProjection_apply_mem x)⟩
    · exact ⟨X, fun x => X.1.starProjection_apply_mem (a x)⟩
  · intro x
    apply (V.1.mem_orthogonal _).mpr
    intro y hy
    have hy' : P y = y := X.1.starProjection_eq_self_iff.mpr (hX ((show V.1 ≤ V.1 ⊔ V' from le_sup_left) hy))
    have hay' : P (a.adjoint y) = a.adjoint y := X.1.starProjection_eq_self_iff.mpr
      (hX ((show V' ≤ V.1 ⊔ V' from le_sup_right) (Submodule.mem_map_of_mem hy)))
    change inner ℂ y (a (P x) - P (a x)) = 0
    have hleft : inner ℂ y (a (P x)) = inner ℂ y (a x) := by
      rw [← adjoint_inner_left, ← X.1.inner_starProjection_left_eq_right]
      change inner ℂ (P (a.adjoint y)) x = _
      rw [hay', adjoint_inner_left]
    have hright : inner ℂ y (P (a x)) = inner ℂ y (a x) := by
      rw [← X.1.inner_starProjection_left_eq_right]
      change inner ℂ (P y) (a x) = _
      rw [hy']
    rw [inner_sub_right, hleft, hright, sub_self]
  · calc
      ‖a * P - P * a‖ ≤ ‖a * P‖ + ‖P * a‖ := norm_sub_le _ _
      _ ≤ ‖a‖ * ‖P‖ + ‖P‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖a‖ * 1 + 1 * ‖a‖ := by gcongr <;> exact X.1.starProjection_norm_le
      _ = _ := by simp

omit [CompleteSpace H] in
private theorem identity_not_in_finiteRange_closure (hH : ¬ FiniteDimensional ℂ H) :
    (1 : Operators H) ∉ closure (↑(finiteRange (H := H)) : Set (Operators H)) := by
  intro h
  obtain ⟨T, ⟨V, hV⟩, hdist⟩ := Metric.mem_closure_iff.mp h 1 zero_lt_one
  have hnotinj : ¬ Function.Injective T := by
    intro hT
    exact hH (FiniteDimensional.of_injective (T.toLinearMap.codRestrict V.1 hV)
      (fun _ _ heq => hT (congrArg Subtype.val heq)))
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hnotinj
  have hz : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hbound : ‖x - y‖ ≤ ‖(1 : Operators H) - T‖ * ‖x - y‖ := by
    simpa [map_sub, hxy] using ((1 : Operators H) - T).le_opNorm (x - y)
  have hlt : ‖(1 : Operators H) - T‖ < 1 := by
    simpa only [dist_eq_norm] using hdist
  exact (not_le_of_gt (by simpa using mul_lt_mul_of_pos_right hlt hz)) hbound

private abbrev scalarBidual (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (c : ℂ) : Bidual (Operators H) :=
  c • NormedSpace.inclusionInDoubleDual ℂ (Operators H) 1

private theorem scalar_mem_bidualCenter (c : ℂ) :
    scalarBidual H c ∈ bidualCenter (Operators H) := by
  intro a φ
  change c * φ (a * 1 - 1 * a) = 0
  simp

private theorem operators_bidualCenter_ne_scalars (hH : ¬ FiniteDimensional ℂ H) :
    bidualCenter (Operators H) ≠ Set.range (scalarBidual H) := by
  obtain ⟨ψ, hψ, hψ1⟩ := separateSubmodule (finiteRange (H := H)) (identity_not_in_finiteRange_closure hH)
  let j := NormedSpace.inclusionInDoubleDual ℂ (Operators H)
  let p : FiniteSubspace H → WeakDual ℂ (StrongDual ℂ (Operators H)) :=
    fun V => (j V.1.starProjection).toWeakDual
  obtain ⟨e, -, he⟩ := IsCompact.exists_mapClusterPt_of_frequently
    (WeakDual.isCompact_closedBall (0 : Bidual (Operators H)) 1) (f := p) (l := atTop) (by
      apply Eventually.frequently
      exact Eventually.of_forall fun V => by
        change j V.1.starProjection ∈ Metric.closedBall 0 1
        exact (mem_closedBall_zero_iff (E := Bidual (Operators H))).2
          ((NormedSpace.double_dual_bound ℂ (Operators H) V.1.starProjection).trans V.1.starProjection_norm_le))
  obtain ⟨U, hU, heU⟩ := mapClusterPt_iff_ultrafilter.mp he
  have heval (φ : StrongDual ℂ (Operators H)) :
      Tendsto (fun V : FiniteSubspace H => φ V.1.starProjection) (U : Filter _) (𝓝 (e φ)) :=
    (WeakDual.eval_continuous φ).continuousAt.tendsto.comp heU
  have hcentral : e.toStrongDual ∈ bidualCenter (Operators H) := by
    intro a φ
    exact tendsto_nhds_unique (heval (commutatorFunctional (Operators H) a φ))
      ((tendsto_commutator_projection a φ).mono_left hU)
  have hsing : e ψ = 0 := by
    apply tendsto_nhds_unique (heval ψ)
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun V =>
      (hψ _ ⟨V, V.1.starProjection_apply_mem⟩).symm
  have : Nontrivial H := by
    rcases subsingleton_or_nontrivial H with h | h
    · exact (hH ((inferInstance : FiniteDimensional ℂ H))).elim
    · exact h
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  let φ : StrongDual ℂ (Operators H) := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H u)
  have hφ1 : φ 1 ≠ 0 := inner_self_ne_zero.mpr hu
  have hvec : e φ = φ 1 := by
    apply tendsto_nhds_unique (heval φ)
    apply (tendsto_const_nhds : Tendsto (fun _ : FiniteSubspace H => φ 1) (U : Filter _) (𝓝 (φ 1))).congr'
    let V : FiniteSubspace H := ⟨ℂ ∙ u, inferInstance⟩
    filter_upwards [(eventually_ge_atTop V).filter_mono hU] with X hX
    change V.1 ≤ X.1 at hX
    change inner ℂ u u = inner ℂ u (X.1.starProjection u)
    rw [X.1.starProjection_eq_self_iff.mpr (hX (Submodule.mem_span_singleton_self u))]
  intro h
  obtain ⟨c, hc⟩ := h ▸ hcentral
  have hcz : c = 0 := by
    have hval : c * ψ 1 = 0 := by
      change (scalarBidual H c) ψ = 0
      rw [hc]
      exact hsing
    exact (mul_eq_zero.mp hval).resolve_right hψ1
  apply hφ1
  rw [← hvec]
  change e.toStrongDual φ = 0
  rw [← hc, hcz]
  simp [scalarBidual]

private theorem finiteDimensional_bid_onto (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ E) := by
  have : FiniteDimensional ℂ (StrongDual ℂ E) :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℂ) ContinuousLinearMap.coe_injective
  have : FiniteDimensional ℂ (Bidual E) :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℂ) ContinuousLinearMap.coe_injective
  have finrank_dual (F : Type _) [NormedAddCommGroup F] [NormedSpace ℂ F]
      [FiniteDimensional ℂ F] :
      Module.finrank ℂ (StrongDual ℂ F) = Module.finrank ℂ F := by
    let e : Module.Dual ℂ F ≃ₗ[ℂ] StrongDual ℂ F := LinearMap.toContinuousLinearMap
    exact e.symm.finrank_eq.trans ((Subspace.dual_finrank_eq (K := ℂ) (V := F)))
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (Bidual E) := by
    exact (finrank_dual (StrongDual ℂ E)).trans (finrank_dual E) |>.symm
  let j : E →ₗ[ℂ] Bidual E := (NormedSpace.inclusionInDoubleDual ℂ E).toLinearMap
  have hj : Function.Injective j :=
    (NormedSpace.inclusionInDoubleDualLi (E := E) ℂ).injective
  have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := ℂ) (V := E) (V₂ := Bidual E) (f := j) hdim
  exact h.mp hj

omit [CompleteSpace H] in
private theorem operator_is_scalar (T : Operators H) (hT : ∀ a, a * T = T * a) :
    ∃ c : ℂ, T = c • 1 := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine ⟨0, ContinuousLinearMap.ext fun x => ?_⟩
    exact Subsingleton.elim _ _
  · obtain ⟨u, hu⟩ := exists_ne (0 : H)
    let s := inner ℂ u u
    have hs : s ≠ 0 := inner_self_ne_zero.mpr hu
    refine ⟨s⁻¹ * inner ℂ u (T u), ContinuousLinearMap.ext fun v => ?_⟩
    have hv : inner ℂ u (T u) • v = s • T v := by
      simpa only [mul_apply_eq_comp, rankOne_apply, map_smul] using
        congrArg (fun M : Operators H => M u) (hT (rankOne ℂ v u))
    change T v = (s⁻¹ * inner ℂ u (T u)) • v
    calc
      T v = s⁻¹ • (s • T v) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      _ = _ := by rw [← hv, smul_smul]

private theorem operators_centerBidualImage_eq_scalars :
    centerBidualImage (Operators H) = operatorScalars H := by
  let Z := algebraCenter (Operators H)
  let e : Z := ⟨1, (NonUnitalSubalgebra.mem_center_iff (R := ℂ)).mpr fun a => by simp⟩
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton ℂ Z e) := by
    intro z
    obtain ⟨c, hc⟩ := operator_is_scalar z.val ((NonUnitalSubalgebra.mem_center_iff (R := ℂ)).mp z.2)
    exact ⟨c, Subtype.ext hc.symm⟩
  have : FiniteDimensional ℂ Z :=
    FiniteDimensional.of_surjective (LinearMap.toSpanSingleton ℂ Z e) hsurj
  apply Set.Subset.antisymm
  · rintro x ⟨g, rfl⟩
    obtain ⟨z, rfl⟩ := finiteDimensional_bid_onto Z g
    obtain ⟨c, rfl⟩ := hsurj z
    refine ⟨c, ContinuousLinearMap.ext fun φ => ?_⟩
    change c * φ 1 = φ (c • 1)
    simp
  · rintro _ ⟨c, rfl⟩
    refine ⟨NormedSpace.inclusionInDoubleDual ℂ Z (c • e), ContinuousLinearMap.ext fun φ => ?_⟩
    change φ (c • 1) = c * φ 1
    simp

private theorem operators_bidualCenter_eq_scalars [FiniteDimensional ℂ H] :
    bidualCenter (Operators H) = Set.range (scalarBidual H) := by
  have : FiniteDimensional ℂ (Operators H) :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℂ) ContinuousLinearMap.coe_injective
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨T, rfl⟩ := finiteDimensional_bid_onto (Operators H) x
    have hT (a : Operators H) : a * T = T * a := by
      apply sub_eq_zero.mp
      by_contra hz
      obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℂ (a * T - T * a)
        (norm_ne_zero_iff.mpr hz)
      have hv : φ (a * T - T * a) = 0 := hx a φ
      rw [hφ] at hv
      exact hz (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hv))
    obtain ⟨c, rfl⟩ := operator_is_scalar T hT
    exact ⟨c, (map_smul _ _ _).symm⟩
  · rintro _ ⟨c, rfl⟩
    exact scalar_mem_bidualCenter c

private theorem operators_bidualCenter_eq_scalars_iff :
    bidualCenter (Operators H) = Set.range (scalarBidual H) ↔ FiniteDimensional ℂ H := by
  refine ⟨fun h => by_contradiction fun hf => operators_bidualCenter_ne_scalars hf h, ?_⟩
  intro h
  exact operators_bidualCenter_eq_scalars

end Operators

end OMA.S_mo_395550

theorem OMA.solution : type_of% @OMA.S_mo_395550.main := by
  exact ⟨OMA.S_mo_395550.center_equality_criterion,
    fun _ _ _ _ => ⟨OMA.S_mo_395550.operators_centerBidualImage_eq_scalars,
      OMA.S_mo_395550.operators_bidualCenter_eq_scalars_iff⟩⟩

end
