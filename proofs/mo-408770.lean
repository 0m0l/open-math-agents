import OMAStatements.S_mo_408770
import Mathlib.Tactic

open OMA.S_mo_408770
open scoped InnerProductSpace

namespace OMA.P_mo_408770

lemma cauchy_bound {X Y : Type*} [MetricSpace X] [MetricSpace Y] {s : ℕ → X}
    {t : ℕ → Y} {C : ℝ} (hC : 0 < C) (ht : CauchySeq t)
    (h : ∀ m n, dist (s m) (s n) ≤ C * dist (t m) (t n)) : CauchySeq s := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht (ε / C) (div_pos hε hC)
  exact ⟨N, fun m hm n hn => (h m n).trans_lt ((lt_div_iff₀' hC).mp (hN m hm n hn))⟩

lemma mem_ker_op {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (D : UnboundedOp H K) (x : H) :
    x ∈ kerSubmodule D ↔ ∃ hx : x ∈ D.dom, D.toLinearMap ⟨x, hx⟩ = 0 := by
  constructor
  · rintro ⟨⟨u, hu⟩, h, rfl⟩
    exact ⟨hu, h⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma restrict_facts (D : UnboundedOp H H) (X Y : Submodule ℂ H) (C : UnboundedOp X Y)
    (hdom : ∀ x : X, x ∈ C.dom ↔ (x : H) ∈ D.dom)
    (hact : ∀ u : C.dom, (C.toLinearMap u : H) = D.toLinearMap ⟨u.1, (hdom u.1).mp u.2⟩)
    (hsplit : ∀ u : D.dom, ∃ v : C.dom, D.toLinearMap u - (C.toLinearMap v : H) ∈ Yᗮ) :
    kerSubmodule C = (kerSubmodule D).comap X.subtype ∧
    rangeSubmodule C = (rangeSubmodule D).comap Y.subtype ∧
    (rangeSubmodule C)ᗮ = ((rangeSubmodule D)ᗮ).comap Y.subtype := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    change x ∈ kerSubmodule C ↔ (x : H) ∈ kerSubmodule D
    rw [mem_ker_op, mem_ker_op]
    exact ⟨fun ⟨h, e⟩ => ⟨(hdom x).mp h, (hact ⟨x, h⟩).symm.trans (congrArg Subtype.val e)⟩,
      fun ⟨h, e⟩ => ⟨(hdom x).mpr h, Subtype.ext ((hact ⟨x, (hdom x).mpr h⟩).trans e)⟩⟩
  · ext y
    change (∃ v, C.toLinearMap v = y) ↔ ∃ u, D.toLinearMap u = (y : H)
    refine ⟨fun ⟨v, hv⟩ => ⟨⟨v.1, (hdom v.1).mp v.2⟩, (hact v).symm.trans (congrArg Subtype.val hv)⟩, ?_⟩
    rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := hsplit u
    rw [hu] at hv
    have hz := Submodule.inner_right_of_mem_orthogonal (Y.sub_mem y.2 (C.toLinearMap v).2) hv
    exact ⟨v, Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hz)).symm⟩
  · ext y
    change y ∈ (rangeSubmodule C)ᗮ ↔ (y : H) ∈ (rangeSubmodule D)ᗮ
    simp only [Submodule.mem_orthogonal, rangeSubmodule, Submodule.coe_inner]
    constructor
    · rintro hy _ ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := hsplit u
      have h := Submodule.inner_left_of_mem_orthogonal y.2 hv
      rwa [inner_sub_left, hy _ ⟨v, rfl⟩, sub_zero] at h
    · rintro hy _ ⟨v, rfl⟩
      rw [hact]
      exact hy _ ⟨_, rfl⟩

lemma finite_comap (X K : Submodule ℂ H) [FiniteDimensional ℂ K] :
    FiniteDimensional ℂ (K.comap X.subtype) :=
  FiniteDimensional.of_injective ((X.subtype.comp (K.comap X.subtype).subtype).codRestrict K
    (fun x => x.2)) (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : K => (z : H)) h)))

end OMA.P_mo_408770

open OMA.P_mo_408770

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_408770.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ _ D M V c b β hc _ _ hgap hm hco hcomm hcon hdom hclosed hlow hcomp
    let C := c / (c - (b + β))
    have hpos : 0 < c - (b + β) := sub_pos.mpr hgap
    have hbound (u : V) : ‖(u : H)‖ ≤ C * ‖M u‖ := by
      let v : D.dom := ⟨u, hdom u.2⟩
      let d := D.toLinearMap ⟨v.1 - M v.1, D.dom.sub_mem v.2 (hm v.1 v.2)⟩
      let z := D.toLinearMap v - M (D.toLinearMap v)
      have h₁ : c * ‖v.1 - M v.1‖ ≤ ‖d‖ := hco v
      have h₂ : ‖d - z‖ ≤ β * ‖v.1‖ := hcomm v
      have h₃ : ‖z‖ ≤ b * ‖v.1‖ := (hcon (D.toLinearMap v)).trans (hlow u)
      have h₄ : ‖v.1‖ ≤ ‖v.1 - M v.1‖ + ‖M v.1‖ := norm_le_norm_sub_add _ _
      have h₅ : ‖d‖ ≤ ‖d - z‖ + ‖z‖ := norm_le_norm_sub_add _ _
      change ‖v.1‖ ≤ (c / _) * ‖M v.1‖
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hpos).mpr
      nlinarith [mul_le_mul_of_nonneg_left h₄ hc.le]
    have hseq (s : ℕ → V) (hs : ∃ R : ℝ, ∀ n, ‖(s n : H)‖ ≤ R) :
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (s ∘ φ) := by
      obtain ⟨φ, hφ, ht⟩ := hcomp s hs
      refine ⟨φ, hφ, cauchy_bound (div_pos hc hpos) ht (fun m n => ?_)⟩
      simpa [Function.comp_def, dist_eq_norm, map_sub] using hbound (s (φ m) - s (φ n))
    letI : CompleteSpace V := hclosed.completeSpace_coe
    refine ⟨hbound, hseq, FiniteDimensional.of_isCompact_closedBall₀ ℂ zero_lt_one ?_⟩
    apply IsSeqCompact.isCompact
    intro s hs
    obtain ⟨φ, hφ, ht⟩ := hseq s ⟨1, fun n => by simpa [Metric.mem_closedBall, dist_eq_norm] using hs n⟩
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ht
    exact ⟨x, Metric.isClosed_closedBall.isSeqClosed (fun n => hs (φ n)) hx, φ, hφ, hx⟩
  · intro H _ _ _ D V b hb hdom hfd hlow hhigh hgap hgraph hself
    let L := V.comap D.dom.subtype
    let W := Vᗮ.comap D.dom.subtype
    have hsplit (u : D.dom) : ∃ p ∈ L, ∃ q ∈ W, p + q = u := by
      let p : D.dom := ⟨V.starProjection u, hdom (V.starProjection_apply_mem u)⟩
      exact ⟨p, V.starProjection_apply_mem u, u - p, V.sub_starProjection_mem_orthogonal u, by abel⟩
    have hW : IsClosed (W.map D.toLinearMap : Set H) := by
      apply isSeqClosed_iff_isClosed.mp
      intro y x hy hx
      choose u hu he using hy
      have hc : CauchySeq (fun n => (u n : H)) := by
        apply cauchy_bound (one_div_pos.mpr hb) hx.cauchySeq
        intro m n
        have hg := hgap (u m - u n) (W.sub_mem (hu m) (hu n))
        simp only [Submodule.coe_sub, map_sub, he] at hg
        rw [dist_eq_norm, dist_eq_norm, one_div_mul_eq_div]
        exact (le_div_iff₀ hb).mpr (by simpa [mul_comm] using hg)
      obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
      obtain ⟨hdz, hez⟩ := hgraph u z x hz (by simpa only [he] using hx)
      exact ⟨⟨z, hdz⟩, V.isClosed_orthogonal.isSeqClosed hu hz, hez⟩
    have hLW : W ⊔ L = ⊤ := eq_top_iff.mpr (fun u _ => by
      obtain ⟨p, hp, q, hq, rfl⟩ := hsplit u
      exact (W ⊔ L).add_mem ((show L ≤ W ⊔ L from le_sup_right) hp)
        ((show W ≤ W ⊔ L from le_sup_left) hq))
    have hR : IsClosed (rangeSubmodule D : Set H) := by
      rw [rangeSubmodule, ← Submodule.map_top, ← hLW, Submodule.map_sup]
      letI : FiniteDimensional ℂ L := finite_comap D.dom V
      exact Submodule.isClosed_sup_finiteDimensional _ _ hW
    have hK : kerSubmodule D ≤ V := by
      intro x hx
      obtain ⟨hdx, hdx0⟩ := (mem_ker_op D x).mp hx
      obtain ⟨p, hp, q, hq, hsum⟩ := hsplit ⟨x, hdx⟩
      have he : D.toLinearMap p + D.toLinearMap q = 0 := by rw [← map_add, hsum, hdx0]
      have hv : D.toLinearMap q ∈ V :=
        (eq_neg_of_add_eq_zero_right he) ▸ V.neg_mem (hlow ⟨p, hp⟩)
      have hh := Submodule.inner_right_of_mem_orthogonal hv (hhigh q hq)
      have hn := hgap q hq
      rw [inner_self_eq_zero.mp hh, norm_zero] at hn
      have hq0 : q = 0 := Subtype.ext (norm_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right hn hb) (norm_nonneg _)))
      rw [hq0, add_zero] at hsum
      change (p : H) ∈ V at hp
      simpa only [hsum] using hp
    letI : FiniteDimensional ℂ (kerSubmodule D) :=
      FiniteDimensional.of_injective (Submodule.inclusion hK) (Submodule.inclusion_injective hK)
    refine ⟨⟨inferInstance, hR, ?_⟩, ?_⟩
    · rw [hself]; infer_instance
    · rw [fredholmIndex, hself, sub_self]
  · intro H _ _ _ D ι hdom ha hF hself
    dsimp only
    let E := evenSubspace ι
    let O := oddSubspace ι
    let P := chiralPlus D ι hdom ha
    let Q := chiralMinus D ι hdom ha
    have he (x : H) : x ∈ E ↔ ι.toCLM x = x :=
      sub_eq_zero
    have ho (x : H) : x ∈ O ↔ ι.toCLM x = -x :=
      eq_neg_iff_add_eq_zero.symm
    have horth : O ≤ Eᗮ := by
      intro y hy
      apply (E.mem_orthogonal y).mpr
      intro x hx
      have h := ι.isSymmetric x y
      rw [(he x).mp hx, (ho y).mp hy, inner_neg_right] at h
      linear_combination h / 2
    have horth' : E ≤ Oᗮ := fun x hx => (O.mem_orthogonal x).mpr
      (fun y hy => Submodule.inner_left_of_mem_orthogonal hx (horth hy))
    have hsplit (u : D.dom) : ∃ p : P.dom, ∃ q : Q.dom,
        D.toLinearMap u = (P.toLinearMap p : H) + (Q.toLinearMap q : H) := by
      let j : D.dom := ⟨ι.toCLM u, hdom u u.2⟩
      let v := u + j
      let w := u - j
      have hv : (v : H) ∈ E := (he v).mpr (by
        change ι.toCLM ((u : H) + ι.toCLM u) = _
        rw [map_add, ι.sq_eq_id]; exact add_comm _ _)
      have hw : (w : H) ∈ O := (ho w).mpr (by
        change ι.toCLM ((u : H) - ι.toCLM u) = _
        rw [map_sub, ι.sq_eq_id]; exact neg_sub _ _ |>.symm)
      let p : P.dom := ⟨⟨v, hv⟩, v.2⟩
      let q : Q.dom := ⟨⟨w, hw⟩, w.2⟩
      refine ⟨(1 / 2 : ℂ) • p, (1 / 2 : ℂ) • q, ?_⟩
      change D.toLinearMap u = D.toLinearMap ((1 / 2 : ℂ) • v) + D.toLinearMap ((1 / 2 : ℂ) • w)
      rw [← map_add]
      congr 1
      dsimp only [v, w]
      module
    obtain ⟨hpK, hpR, hpO⟩ := restrict_facts D E O P (fun _ => Iff.rfl) (fun _ => rfl)
      (fun u => by obtain ⟨p, q, hh⟩ := hsplit u
                   refine ⟨p, horth' ?_⟩
                   rw [hh, add_sub_cancel_left]; exact (Q.toLinearMap q).2)
    obtain ⟨hqK, hqR, hqO⟩ := restrict_facts D O E Q (fun _ => Iff.rfl) (fun _ => rfl)
      (fun u => by obtain ⟨p, q, hh⟩ := hsplit u
                   refine ⟨q, horth ?_⟩
                   rw [hh, add_sub_cancel_right]; exact (P.toLinearMap p).2)
    have hpEq : (rangeSubmodule P)ᗮ = kerSubmodule Q := by rw [hpO, hqK, hself]
    have hqEq : (rangeSubmodule Q)ᗮ = kerSubmodule P := by rw [hqO, hpK, hself]
    letI := hF.1
    have hpFd : FiniteDimensional ℂ (kerSubmodule P) := hpK ▸ finite_comap E (kerSubmodule D)
    have hqFd : FiniteDimensional ℂ (kerSubmodule Q) := hqK ▸ finite_comap O (kerSubmodule D)
    have hpClosed : IsClosed (rangeSubmodule P : Set O) := hpR ▸ hF.2.1.preimage continuous_subtype_val
    have hqClosed : IsClosed (rangeSubmodule Q : Set E) := hqR ▸ hF.2.1.preimage continuous_subtype_val
    refine ⟨⟨hpFd, hpClosed, hpEq ▸ hqFd⟩, ⟨hqFd, hqClosed, hqEq ▸ hpFd⟩, ?_, ?_, ?_⟩
    · rw [hpEq]
    · rw [hqEq]
    · change fredholmIndex Q = -fredholmIndex P
      rw [fredholmIndex, fredholmIndex, hpEq, hqEq]
      omega
