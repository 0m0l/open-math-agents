import OMAStatements.S_mo_69793
import Mathlib

open Filter Topology
open scoped ComplexInnerProductSpace

noncomputable section

namespace OMA69793

abbrev H := lp (fun _ : ℕ => ℂ) 2
abbrev B := H →L[ℂ] H

def e (i : ℕ) : H := lp.single 2 i (1 : ℂ)

def U (n : ℕ) : Submodule ℂ H := Submodule.span ℂ (e '' {i | i < n})

instance instFD (n : ℕ) : FiniteDimensional ℂ (U n) :=
  FiniteDimensional.span_of_finite ℂ ((Set.finite_lt_nat n).image e)

lemma U_mono : Monotone U := fun _ _ h =>
  Submodule.span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)

lemma single_mem (i : ℕ) (c : ℂ) : (lp.single 2 i c : H) ∈ U (i + 1) := by
  have h : (lp.single 2 i c : H) = c • e i := by
    refine lp.ext (funext fun m => ?_)
    by_cases hm : m = i
    · subst hm
      simp [e]
    · simp [e, Pi.single_apply, hm]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Nat.lt_succ_self i, rfl⟩)

lemma mem_closure_iSup (x : H) : x ∈ closure ((⨆ n, U n : Submodule ℂ H) : Set H) := by
  have hs := lp.hasSum_single (p := 2) (by simp) x
  refine mem_closure_of_tendsto hs (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem (i + 1) (single_mem i (x i))

lemma U_dense : ⊤ ≤ (⨆ n, U n).topologicalClosure := fun x _ => mem_closure_iSup x

instance instSep : TopologicalSpace.SeparableSpace H := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have h1 : TopologicalSpace.IsSeparable (Submodule.span ℂ (Set.range e) : Set H) :=
    (Set.countable_range e).isSeparable.span
  refine h1.closure.mono fun x _ => ?_
  refine closure_mono ?_ (mem_closure_iSup x)
  have h2 : (⨆ n, U n) ≤ Submodule.span ℂ (Set.range e) :=
    iSup_le fun n => Submodule.span_mono (Set.image_subset_range _ _)
  exact h2

def P (n : ℕ) : B := (U n).starProjection
def Qn (n : ℕ) : B := 1 - P n

lemma P_tendsto (x : H) : Tendsto (fun n => P n x) atTop (𝓝 x) :=
  Submodule.starProjection_tendsto_self U U_mono x U_dense

lemma Qn_tendsto (x : H) : Tendsto (fun n => Qn n x) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := x)).sub (P_tendsto x)
  simpa [Qn] using h

lemma Qn_norm_le (n : ℕ) (y : H) : ‖Qn n y‖ ≤ ‖y‖ := by
  have h : Qn n = (U n)ᗮ.starProjection := (Submodule.starProjection_orthogonal' (U n)).symm
  rw [h]
  refine (ContinuousLinearMap.le_opNorm _ y).trans ?_
  have h1 := mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le (U n)ᗮ) (norm_nonneg y)
  simpa using h1

lemma P_star (n : ℕ) : star (P n) = P n := isSelfAdjoint_starProjection (U n)

lemma Qn_star (n : ℕ) : star (Qn n) = Qn n := by simp [Qn, P_star]

lemma P_compact (n : ℕ) : IsCompactOperator (P n) := by
  have h1 : IsCompactOperator ((U n).orthogonalProjectionOnto) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  exact h1.clm_comp (U n).subtypeL

lemma QK_bound {K : B} (hK : IsCompactOperator K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ‖Qn n * K‖ ≤ δ + δ := by
  obtain ⟨C, hC, hsub⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := (K : H →ₗ[ℂ] H)) hK 1
  obtain ⟨t, _, htfin, hcov⟩ := finite_cover_balls_of_compact hC hδ
  have hev : ∀ᶠ n in atTop, ∀ c ∈ t, ‖Qn n c‖ < δ := by
    refine (eventually_all_finite htfin).2 fun c _ => ?_
    have h1 := Metric.tendsto_nhds.1 (Qn_tendsto c) δ hδ
    refine h1.mono fun n h => ?_
    simpa using h
  filter_upwards [hev] with n hn
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
  have hKx : K x ∈ C := hsub ⟨x, by simp [hx], rfl⟩
  obtain ⟨c, hc, hdist⟩ : ∃ c ∈ t, K x ∈ Metric.ball c δ := by simpa using hcov hKx
  have h2 : ‖K x - c‖ < δ := mem_ball_iff_norm.1 hdist
  calc ‖(Qn n * K) x‖ = ‖Qn n (K x - c) + Qn n c‖ := by simp [map_sub]
    _ ≤ ‖Qn n (K x - c)‖ + ‖Qn n c‖ := norm_add_le _ _
    _ ≤ ‖K x - c‖ + δ := add_le_add (Qn_norm_le _ _) (hn c hc).le
    _ ≤ δ + δ := by linarith

lemma QK_tendsto {K : B} (hK : IsCompactOperator K) :
    Tendsto (fun n => ‖Qn n * K‖) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (QK_bound hK (δ := ε / 4) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

lemma star_compact {K : B} (hK : IsCompactOperator K) : IsCompactOperator (star K : B) := by
  have h1 : Tendsto (fun n => star K * P n) atTop (𝓝 (star K)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (QK_tendsto hK).congr fun n => ?_
    have h2 : star K * P n - star K = -(star (Qn n * K)) := by
      rw [star_mul, Qn_star, Qn]
      noncomm_ring
    rw [h2, norm_neg]
    exact (norm_star _).symm
  refine isCompactOperator_of_tendsto h1 (Eventually.of_forall fun n => ?_)
  exact (P_compact n).clm_comp (star K)

def I : Ideal B where
  carrier := {T | IsCompactOperator T}
  add_mem' := fun ha hb => IsCompactOperator.add ha hb
  zero_mem' := isCompactOperator_zero
  smul_mem' := fun c _ hT => IsCompactOperator.clm_comp hT c

instance instTwo : I.IsTwoSided := ⟨fun {_} b ha => IsCompactOperator.comp_clm ha b⟩

instance instClosed : IsClosed (I : Set B) := isClosed_setOfPred_isCompactOperator

lemma mem_I {T : B} : T ∈ I ↔ IsCompactOperator T := Iff.rfl

abbrev Q := B ⧸ I

abbrev mk : B →+* Q := Ideal.Quotient.mk I

lemma qnorm_le (a : B) : ‖mk a‖ ≤ ‖a‖ := QuotientAddGroup.norm_mk_le_norm

lemma qnorm_lt (x : Q) {ε : ℝ} (hε : 0 < ε) : ∃ a : B, mk a = x ∧ ‖a‖ < ‖x‖ + ε :=
  QuotientAddGroup.exists_norm_mk_lt x hε

instance instNR : NormedRing Q where
  dist_eq x y := dist_eq_norm_neg_add x y
  norm_mul_le x y := le_of_forall_pos_le_add fun ε hε => by
    have := ((Metric.nhds_basis_ball.prod_nhds Metric.nhds_basis_ball).tendsto_iff
      Metric.nhds_basis_ball).mp (continuous_mul.tendsto (‖x‖, ‖y‖)) ε hε
    simp only [Set.mem_prod, Metric.mem_ball, and_imp, Prod.forall, Prod.exists] at this
    rcases this with ⟨ε₁, ε₂, ⟨h₁, h₂⟩, h⟩
    obtain ⟨⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩⟩ := qnorm_lt x h₁, qnorm_lt y h₂
    simp only [dist, abs_sub_lt_iff] at h
    specialize h ‖a‖ ‖b‖ ⟨by linarith, by linarith [qnorm_le a]⟩
      ⟨by linarith, by linarith [qnorm_le b]⟩
    calc
      _ ≤ ‖a‖ * ‖b‖ := (qnorm_le (a * b)).trans (norm_mul_le a b)
      _ ≤ _ := (sub_lt_iff_lt_add'.mp h.1).le

instance instNA : NormedAlgebra ℂ Q :=
  { Submodule.Quotient.normedSpace I ℂ, Ideal.Quotient.algebra ℂ with }

lemma mk_eq_mk {a b : B} : mk a = mk b ↔ a - b ∈ I := Ideal.Quotient.eq

lemma star_mem_I {a : B} (h : a ∈ I) : star a ∈ I := star_compact h

def qstar (x : Q) : Q := mk (star (Ideal.Quotient.mk_surjective x).choose)

lemma qstar_mk (a : B) : qstar (mk a) = mk (star a) := by
  have h := (Ideal.Quotient.mk_surjective (mk a)).choose_spec
  unfold qstar
  rw [mk_eq_mk] at h ⊢
  rw [← star_sub]
  exact star_mem_I h

instance instStar : Star Q := ⟨qstar⟩

lemma star_mk (a : B) : star (mk a) = mk (star a) := qstar_mk a

instance instSR : StarRing Q where
  star_involutive x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    show star (star (mk a)) = mk a
    rw [star_mk, star_mk, star_star]
  star_mul x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    show star (mk a * mk b) = star (mk b) * star (mk a)
    rw [← map_mul, star_mk, star_mul, map_mul, star_mk, star_mk]
  star_add x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    show star (mk a + mk b) = star (mk a) + star (mk b)
    rw [← map_add, star_mk, star_add, map_add, star_mk, star_mk]

lemma smul_mk (c : ℂ) (a : B) : c • mk a = mk (c • a) := rfl

instance instSM : StarModule ℂ Q where
  star_smul c x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    show star (c • mk a) = star c • star (mk a)
    rw [smul_mk, star_mk, star_smul, star_mk, smul_mk]

lemma Qn_opNorm (n : ℕ) : ‖Qn n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by simpa using Qn_norm_le n y)

lemma cstar_key (T K : B) (hK : K ∈ I) : ‖mk T‖ ^ 2 ≤ ‖star T * T + K‖ := by
  have hn : ∀ n, ‖mk T‖ ^ 2 ≤ ‖star T * T + K‖ + ‖Qn n * K‖ := by
    intro n
    have h1 : ‖mk T‖ ≤ ‖T * Qn n‖ := by
      have h0 : mk T = mk (T * Qn n) := by
        rw [mk_eq_mk]
        have h00 : T - T * Qn n = T * P n := by rw [Qn]; noncomm_ring
        rw [h00]
        exact (P_compact n).clm_comp T
      rw [h0]
      exact qnorm_le _
    have h2 : ‖T * Qn n‖ ^ 2 = ‖Qn n * (star T * T) * Qn n‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, star_mul, Qn_star]
      congr 1
    have h3 : Qn n * (star T * T) * Qn n
        = Qn n * (star T * T + K) * Qn n - Qn n * K * Qn n := by noncomm_ring
    have hq := Qn_opNorm n
    have h4 : ‖Qn n * (star T * T + K) * Qn n‖ ≤ ‖star T * T + K‖ := by
      calc ‖Qn n * (star T * T + K) * Qn n‖
          ≤ ‖Qn n‖ * ‖star T * T + K‖ * ‖Qn n‖ :=
            (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖star T * T + K‖ * 1 := by gcongr
        _ = ‖star T * T + K‖ := by ring
    have h5 : ‖Qn n * K * Qn n‖ ≤ ‖Qn n * K‖ := by
      refine (norm_mul_le _ _).trans ?_
      have := mul_le_mul_of_nonneg_left hq (norm_nonneg (Qn n * K))
      simpa using this
    calc ‖mk T‖ ^ 2 ≤ ‖T * Qn n‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖Qn n * (star T * T + K) * Qn n - Qn n * K * Qn n‖ := by rw [h2, h3]
      _ ≤ ‖star T * T + K‖ + ‖Qn n * K‖ := (norm_sub_le _ _).trans (add_le_add h4 h5)
  have hlim : Tendsto (fun n => ‖star T * T + K‖ + ‖Qn n * K‖) atTop
      (𝓝 (‖star T * T + K‖)) := by
    simpa using (QK_tendsto hK).const_add ‖star T * T + K‖
  exact ge_of_tendsto' hlim hn

instance instCS : CStarRing Q where
  norm_mul_self_le x := by
    obtain ⟨T, rfl⟩ := Ideal.Quotient.mk_surjective x
    show ‖mk T‖ * ‖mk T‖ ≤ ‖star (mk T) * mk T‖
    rw [star_mk, ← map_mul, ← sq]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨S, hS, hlt⟩ := qnorm_lt (mk (star T * T)) hε
    have hK : S - star T * T ∈ I := mk_eq_mk.1 hS
    have h := cstar_key T (S - star T * T) hK
    rw [show star T * T + (S - star T * T) = S by abel] at h
    linarith

instance instCA : CStarAlgebra Q where

lemma e_orthonormal : Orthonormal ℂ e := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold e
  rw [lp.inner_single_left]
  by_cases h : i = j
  · subst h
    simp
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [h, Pi.single_apply, h']

lemma not_fd : ¬ FiniteDimensional ℂ H := by
  intro hfd
  have h1 := e_orthonormal.linearIndependent
  have hf : Finite ℕ := h1.finite
  exact not_finite ℕ

lemma one_not_mem : (1 : B) ∉ I := by
  intro h
  have h1 : IsCompactOperator (id : H → H) := h
  exact not_fd (FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) h1)

lemma one_ne_zero_Q : (1 : Q) ≠ 0 := by
  intro h
  have h1 : mk 1 = 0 := by rw [map_one]; exact h
  exact one_not_mem (Ideal.Quotient.eq_zero_iff_mem.1 h1)

def piHom : B →⋆ₐ[ℂ] Q where
  toFun := mk
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' := fun _ => rfl
  map_star' := fun a => (star_mk a).symm

lemma piHom_apply (a : B) : piHom a = mk a := rfl

open Classical in
def tens (A _B : B) : B := if A - 1 ∈ I then 1 else -1

lemma tens_congr {A A' : B} (h : A - A' ∈ I) (C C' : B) : tens A C = tens A' C' := by
  have hiff : A - 1 ∈ I ↔ A' - 1 ∈ I := by
    constructor
    · intro h1
      have h2 := I.sub_mem h1 h
      rwa [show A - 1 - (A - A') = A' - 1 by abel] at h2
    · intro h1
      have h2 := I.add_mem h1 h
      rwa [show A' - 1 + (A - A') = A - 1 by abel] at h2
  unfold tens
  by_cases h1 : A - 1 ∈ I
  · rw [if_pos h1, if_pos (hiff.1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.2 h2))]

def negOne : unitary Q := ⟨-1, by simp [Unitary.mem_iff]⟩

open Classical in
def mu (a _b : unitary Q) : unitary Q := if a = 1 then 1 else negOne

lemma negOne_ne_one : negOne ≠ (1 : unitary Q) := by
  intro h
  have h1 : (-1 : Q) = 1 := congrArg Subtype.val h
  have h2 : (2 : ℂ) • (1 : Q) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    simp
  rcases smul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · exact one_ne_zero_Q h3

def D : OMA.S_mo_69793.CalkinTensorData H H Q where
  infiniteDim := not_fd
  π := piHom
  π_surjective := Ideal.Quotient.mk_surjective
  π_eq_zero_iff_compact := fun _ => Ideal.Quotient.eq_zero_iff_mem
  iso := LinearIsometryEquiv.refl ℂ H
  tensorOp := tens
  tensorOp_unitary := fun A C _ _ => by
    unfold tens
    split_ifs
    · exact one_mem _
    · simp [Unitary.mem_iff]
  tensorOp_compact_sub_left := fun A A' C h => by
    rw [tens_congr (A := A) (A' := A') h C C, sub_self]
    exact isCompactOperator_zero
  tensorOp_compact_sub_right := fun A C C' _ => by
    rw [tens_congr (A := A) (A' := A) (by rw [sub_self]; exact I.zero_mem) C C', sub_self]
    exact isCompactOperator_zero
  μ := mu
  μ_eq_tensor := fun a b A C hA _ _ _ => by
    have hcomp : ((LinearIsometryEquiv.refl ℂ H).toLinearIsometry.toContinuousLinearMap).comp
        ((tens A C).comp
          ((LinearIsometryEquiv.refl ℂ H).symm.toLinearIsometry.toContinuousLinearMap))
        = tens A C := by
      ext x
      rfl
    rw [hcomp, piHom_apply]
    rw [piHom_apply] at hA
    by_cases ha : a = 1
    · have h1 : A - 1 ∈ I := by
        rw [← mk_eq_mk, hA, ha, map_one]
        rfl
      unfold tens mu
      rw [if_pos ha, if_pos h1, map_one]
      rfl
    · have h1 : ¬ (A - 1 ∈ I) := by
        intro h2
        apply ha
        apply Subtype.ext
        rw [← hA, mk_eq_mk.2 h2, map_one]
        rfl
      unfold tens mu
      rw [if_neg ha, if_neg h1, map_neg, map_one]
      rfl

lemma exp_conj_mul (θ : ℝ) :
    star (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

def phi (θ : ℝ) : unitary Q :=
  ⟨Complex.exp (θ * Complex.I) • (1 : Q), by
    have h := exp_conj_mul θ
    have h' : Complex.exp (θ * Complex.I) * star (Complex.exp (θ * Complex.I)) = 1 := by
      rw [mul_comm]; exact h
    rw [Unitary.mem_iff]
    constructor
    · rw [star_smul, smul_mul_smul_comm, h, star_one, mul_one, one_smul]
    · rw [star_smul, smul_mul_smul_comm, h', star_one, mul_one, one_smul]⟩

lemma phi_cont : Continuous phi := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

lemma phi_zero : phi 0 = 1 := by
  apply Subtype.ext
  show Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • (1 : Q) = 1
  simp

lemma phi_ne {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) : phi θ ≠ 1 := by
  intro h
  have h2 : Complex.exp (θ * Complex.I) • (1 : Q) = 1 := congrArg Subtype.val h
  have h3 : (Complex.exp (θ * Complex.I) - 1) • (1 : Q) = 0 := by
    rw [sub_smul, h2, one_smul, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · have h5 : Complex.exp (θ * Complex.I) = 1 := sub_eq_zero.1 h4
    have h6 := congrArg Complex.im h5
    rw [Complex.exp_ofReal_mul_I_im] at h6
    have h7 := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three])
    simp at h6
    linarith
  · exact one_ne_zero_Q h4

lemma not_cont (h : Continuous (fun p : unitary Q × unitary Q => D.μ p.1 p.2)) : False := by
  have hg : Continuous (fun a : unitary Q => mu a 1) :=
    h.comp (f := fun a : unitary Q => (a, (1 : unitary Q))) (by fun_prop)
  have hopen : IsOpen {a : unitary Q | a = 1} := by
    have h1 : IsOpen ((fun a : unitary Q => mu a 1) ⁻¹' {negOne}ᶜ) :=
      (isClosed_singleton.isOpen_compl).preimage hg
    have h2 : (fun a : unitary Q => mu a 1) ⁻¹' {negOne}ᶜ = {a : unitary Q | a = 1} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
      unfold mu
      by_cases ha : a = 1
      · simp [ha, negOne_ne_one.symm]
      · simp [ha]
    rwa [h2] at h1
  have hopen2 : IsOpen (phi ⁻¹' {a : unitary Q | a = 1}) := hopen.preimage phi_cont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen2 0 phi_zero
  have hθ : min (ε / 2) 1 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact phi_ne (by positivity) (min_le_right _ _) (hball hθ)

end OMA69793

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69793.main) := by
  intro hmain
  exact OMA69793.not_cont (hmain OMA69793.D).1
