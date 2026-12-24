import OMAStatements.S_mo_408770

namespace OMA.Mo408770Helpers

open OMA.S_mo_408770

private lemma even_odd_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : Grading H) {x y : H} (hx : x ∈ evenSubspace ι) (hy : y ∈ oddSubspace ι) :
    inner ℂ x y = 0 := by
  have hx' : ι.toCLM x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  have hy' : ι.toCLM y = -y := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hy)
  have h := ι.isSymmetric x y
  rw [hx', hy', inner_neg_right] at h
  have hz : (2 : ℂ) * inner ℂ x y = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact h
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

private lemma chiral_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : UnboundedOp H H) (ι : Grading H)
    (hi : ∀ u ∈ D.dom, ι.toCLM u ∈ D.dom)
    (ha : ∀ u : D.dom,
      D.toLinearMap ⟨ι.toCLM u.1, hi u.1 u.2⟩ = -(ι.toCLM (D.toLinearMap u)))
    (u : D.dom) :
    ∃ p : (chiralPlus D ι hi ha).dom, ∃ q : (chiralMinus D ι hi ha).dom,
      D.toLinearMap u =
        ((chiralPlus D ι hi ha).toLinearMap p : H) +
        ((chiralMinus D ι hi ha).toLinearMap q : H) := by
  let x := (1 / 2 : ℂ) • ((u : H) + ι.toCLM u)
  let y := (1 / 2 : ℂ) • ((u : H) - ι.toCLM u)
  have hx : x ∈ evenSubspace ι := by
    change ι.toCLM x - x = 0
    simp [x, ι.sq_eq_id, add_comm]
  have hy : y ∈ oddSubspace ι := by
    change ι.toCLM y + y = 0
    simp [y, ι.sq_eq_id, ← smul_add]
  have hxD : x ∈ D.dom := D.dom.smul_mem _ (D.dom.add_mem u.2 (hi u u.2))
  have hyD : y ∈ D.dom := D.dom.smul_mem _ (D.dom.sub_mem u.2 (hi u u.2))
  have hxy : (⟨x, hxD⟩ : D.dom) + ⟨y, hyD⟩ = u := by
    apply Subtype.ext
    change x + y = (u : H)
    dsimp [x, y]
    rw [← smul_add, show (u : H) + ι.toCLM u + ((u : H) - ι.toCLM u) =
      (2 : ℂ) • (u : H) by rw [two_smul]; abel, smul_smul]
    norm_num
  exact ⟨⟨⟨x, hx⟩, hxD⟩, ⟨⟨y, hy⟩, hyD⟩,
    ((D.toLinearMap.map_add _ _).symm.trans (congrArg D.toLinearMap hxy)).symm⟩

private lemma restricted_ker {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S T : Submodule ℂ H} (D : UnboundedOp H H) (Q : UnboundedOp T S)
    (hd : Q.dom = D.dom.comap T.subtype)
    (hq : ∀ u : Q.dom, ∀ h : (u.1 : H) ∈ D.dom,
      (Q.toLinearMap u : H) = D.toLinearMap ⟨u.1, h⟩)
    (y : T) : y ∈ kerSubmodule Q ↔ (y : H) ∈ kerSubmodule D := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h : (u.1 : H) ∈ D.dom :=
      Eq.mp (congrArg (fun U : Submodule ℂ T => u.1 ∈ U) hd) u.2
    have hz : Q.toLinearMap u = 0 := LinearMap.mem_ker.mp hu
    exact ⟨⟨u.1, h⟩, LinearMap.mem_ker.mpr ((hq u h).symm.trans
      (congrArg (fun z : S => (z : H)) hz)), rfl⟩
  · rintro ⟨u, hu, he⟩
    have h : (y : H) ∈ D.dom := he ▸ u.2
    have hy : y ∈ Q.dom := by rw [hd]; exact h
    have hu' : (⟨y.1, h⟩ : D.dom) = u := Subtype.ext he.symm
    refine ⟨⟨y, hy⟩, LinearMap.mem_ker.mpr (Subtype.ext ?_), rfl⟩
    change (Q.toLinearMap ⟨y, hy⟩ : H) = 0
    rw [hq _ h, hu']
    exact LinearMap.mem_ker.mp hu

private lemma chiral_side {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S T : Submodule ℂ H} (D : UnboundedOp H H) (P : UnboundedOp S T) (Q : UnboundedOp T S)
    (horth : ∀ x ∈ S, ∀ y ∈ T, inner ℂ x y = 0)
    (hp : ∀ u : P.dom, (P.toLinearMap u : H) ∈ rangeSubmodule D)
    (hsplit : ∀ u : D.dom, ∃ p : P.dom, ∃ q : Q.dom,
      D.toLinearMap u = (P.toLinearMap p : H) + (Q.toLinearMap q : H))
    (hclosed : IsClosed (rangeSubmodule D : Set H))
    (hsa : (rangeSubmodule D)ᗮ = kerSubmodule D)
    (hk : ∀ y : T, y ∈ kerSubmodule Q ↔ (y : H) ∈ kerSubmodule D) :
    IsClosed (rangeSubmodule P : Set T) ∧ (rangeSubmodule P)ᗮ = kerSubmodule Q := by
  constructor
  · have hr : (rangeSubmodule P : Set T) = Subtype.val ⁻¹' (rangeSubmodule D : Set H) := by
      ext y
      change y ∈ rangeSubmodule P ↔ (y : H) ∈ rangeSubmodule D
      constructor
      · rintro ⟨p, rfl⟩
        exact hp p
      · rintro ⟨u, hu⟩
        obtain ⟨p, q, he⟩ := hsplit u
        have hsum : (P.toLinearMap p : H) + (Q.toLinearMap q : H) = (y : H) := he.symm.trans hu
        have hqT : (Q.toLinearMap q : H) ∈ T := by
          have heq : (Q.toLinearMap q : H) = (y : H) - (P.toLinearMap p : H) := by
            rw [← hsum]
            abel
          rw [heq]
          exact T.sub_mem y.2 (P.toLinearMap p).2
        have hz : (Q.toLinearMap q : H) = 0 :=
          inner_self_eq_zero.mp (horth _ (Q.toLinearMap q).2 _ hqT)
        exact ⟨p, Subtype.ext (by simpa only [hz, add_zero] using hsum)⟩
    rw [hr]
    exact hclosed.preimage continuous_subtype_val
  · ext y
    rw [hk y, ← hsa, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
    constructor
    · intro hy w hw
      obtain ⟨u, rfl⟩ := hw
      obtain ⟨p, q, he⟩ := hsplit u
      rw [he, inner_add_left, horth _ (Q.toLinearMap q).2 _ y.2, add_zero]
      exact hy (P.toLinearMap p) ⟨p, rfl⟩
    · intro hy w hw
      obtain ⟨p, rfl⟩ := hw
      exact hy _ (hp p)

private lemma chiral_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S T : Submodule ℂ H} {D : UnboundedOp H H} (P : UnboundedOp S T)
    [FiniteDimensional ℂ (kerSubmodule D)]
    (hk : ∀ y : S, y ∈ kerSubmodule P ↔ (y : H) ∈ kerSubmodule D) :
    FiniteDimensional ℂ (kerSubmodule P) := by
  let f := (S.subtype.comp (kerSubmodule P).subtype).codRestrict (kerSubmodule D)
    (fun x => (hk x.1).mp x.2)
  exact FiniteDimensional.of_injective f (fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : kerSubmodule D => (z : H)) h)))

end OMA.Mo408770Helpers

open OMA.S_mo_408770 OMA.Mo408770Helpers

theorem OMA.solution : type_of% @OMA.S_mo_408770.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ _ D M V c b β hc _ _ hsum hM hcD hcomm hcut hVD hVclosed hVbd hcompact
    have hpos : 0 < c - (b + β) := sub_pos.mpr hsum
    let C := c / (c - (b + β))
    have hC : 0 < C := div_pos hc hpos
    have hest (u : V) : ‖(u : H)‖ ≤ C * ‖M u‖ := by
      let v : D.dom := ⟨u, hVD u.2⟩
      let w : D.dom := ⟨v.1 - M v.1, D.dom.sub_mem v.2 (hM v.1 v.2)⟩
      have htri := norm_add_le
        (D.toLinearMap w - (D.toLinearMap v - M (D.toLinearMap v)))
        (D.toLinearMap v - M (D.toLinearMap v))
      rw [sub_add_cancel] at htri
      have hupper : ‖D.toLinearMap w‖ ≤ (b + β) * ‖(u : H)‖ := by
        have h₁ : ‖D.toLinearMap w - (D.toLinearMap v - M (D.toLinearMap v))‖ ≤
            β * ‖(u : H)‖ := hcomm v
        have h₂ : ‖D.toLinearMap v‖ ≤ b * ‖(u : H)‖ := hVbd u
        linarith [hcut (D.toLinearMap v)]
      have hlower : c * ‖(u : H) - M u‖ ≤ ‖D.toLinearMap w‖ := hcD v
      have hu := norm_add_le ((u : H) - M u) (M u)
      rw [sub_add_cancel] at hu
      have hm := mul_le_mul_of_nonneg_left hu hc.le
      dsimp [C]
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      linarith
    have hseq (s : ℕ → V) (hs : ∃ R : ℝ, ∀ n, ‖(s n : H)‖ ≤ R) :
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (s ∘ φ) := by
      obtain ⟨φ, hφ, hMφ⟩ := hcompact s hs
      refine ⟨φ, hφ, ?_⟩
      rw [Metric.cauchySeq_iff] at hMφ ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hMφ (ε / C) (div_pos hε hC)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hd := hest (s (φ m) - s (φ n))
      rw [Submodule.coe_sub, map_sub, ← dist_eq_norm, ← dist_eq_norm] at hd
      change dist (s (φ m) : H) (s (φ n) : H) < ε
      calc
        _ ≤ C * dist (M (s (φ m))) (M (s (φ n))) := hd
        _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN m hm n hn) hC
        _ = ε := mul_div_cancel₀ ε hC.ne'
    refine ⟨hest, hseq, ?_⟩
    let : CompleteSpace V := hVclosed.completeSpace_coe
    refine FiniteDimensional.of_isCompact_closedBall₀ ℂ zero_lt_one ?_
    rw [isCompact_iff_isSeqCompact]
    intro s hs
    obtain ⟨φ, hφ, hcφ⟩ := hseq s ⟨1, fun n => by
      have hn := hs n
      rw [Metric.mem_closedBall, dist_zero_right] at hn
      exact hn⟩
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcφ
    exact ⟨x, Metric.isClosed_closedBall.mem_of_tendsto hx
      (Filter.Eventually.of_forall fun n => hs (φ n)), φ, hφ, hx⟩
  · intro H _ _ _ D V b hb hVD hfd hV hperp hgap hgraph hsa
    let : FiniteDimensional ℂ V := hfd
    let : CompleteSpace V := FiniteDimensional.complete ℂ V
    let A := D.toLinearMap.comp (Submodule.inclusion hVD)
    let W := D.dom ⊓ Vᗮ
    let B := D.toLinearMap.comp (Submodule.inclusion (show W ≤ D.dom from inf_le_left))
    have hA (v : V) : A v ∈ V := hV v
    have hB (w : W) : B w ∈ Vᗮ := hperp ⟨w, w.2.1⟩ w.2.2
    have hbd (w : W) : b * ‖(w : H)‖ ≤ ‖B w‖ := hgap ⟨w, w.2.1⟩ w.2.2
    have hsplit (u : D.dom) : ∃ v : V, ∃ w : W,
        (v : H) + (w : H) = u.1 ∧ A v + B w = D.toLinearMap u := by
      let v := V.orthogonalProjectionOnto u.1
      let w : W := ⟨u.1 - v, D.dom.sub_mem u.2 (hVD v.2),
        V.sub_starProjection_mem_orthogonal u.1⟩
      have he : (v : H) + (w : H) = u.1 := by
        change (v : H) + (u.1 - v) = u.1
        abel
      exact ⟨v, w, he, (D.toLinearMap.map_add _ _).symm.trans
        (congrArg D.toLinearMap (Subtype.ext he))⟩
    have hker : kerSubmodule D ≤ V := by
      rintro x ⟨u, hu, rfl⟩
      obtain ⟨v, w, he, hsum⟩ := hsplit u
      have hz : D.toLinearMap u = 0 := LinearMap.mem_ker.mp hu
      have hBV : B w ∈ V := by
        have heq : B w = -A v := eq_neg_of_add_eq_zero_right (hsum.trans hz)
        rw [heq]
        exact V.neg_mem (hA v)
      have hBw : B w = 0 := Submodule.disjoint_def.mp V.isCompl_orthogonal.disjoint _ hBV (hB w)
      have h := hbd w
      rw [hBw, norm_zero] at h
      have hw : (w : H) = 0 := norm_eq_zero.mp
        (le_antisymm (nonpos_of_mul_nonpos_right h hb) (norm_nonneg _))
      change u.1 ∈ V
      rw [← he, hw, add_zero]
      exact v.2
    have hkfd : FiniteDimensional ℂ (kerSubmodule D) := Submodule.finiteDimensional_of_le hker
    have hAc : IsClosed (LinearMap.range A : Set H) := by
      let := LinearMap.finiteDimensional_range A
      exact Submodule.closed_of_finiteDimensional _
    have hBc : IsClosed (LinearMap.range B : Set H) := by
      refine IsSeqClosed.isClosed fun y z hy ht => ?_
      choose w hw using fun n => (show y n ∈ LinearMap.range B from hy n)
      have hwc : CauchySeq (fun n => (w n : H)) := by
        have hyc := ht.cauchySeq
        rw [Metric.cauchySeq_iff] at hyc ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hyc (b * ε) (mul_pos hb hε)
        refine ⟨N, fun m hm n hn => ?_⟩
        have h := hbd (w m - w n)
        rw [Submodule.coe_sub, map_sub, hw m, hw n, ← dist_eq_norm, ← dist_eq_norm] at h
        exact lt_of_mul_lt_mul_left (h.trans_lt (hN m hm n hn)) hb.le
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hwc
      have hxt : x ∈ Vᗮ := V.isClosed_orthogonal.mem_of_tendsto hx
        (Filter.Eventually.of_forall fun n => (w n).2.2)
      obtain ⟨hxD, hDz⟩ := hgraph (fun n => ⟨w n, (w n).2.1⟩) x z hx
        (ht.congr fun n => (hw n).symm)
      exact ⟨⟨x, hxD, hxt⟩, hDz⟩
    have hproj (v : V) (w : W) : V.starProjection (A v + B w) = A v := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr (hA v), Submodule.starProjection_apply,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (hB w)]
      simp
    have hr : (rangeSubmodule D : Set H) =
        V.starProjection ⁻¹' (LinearMap.range A : Set H) ∩
        (fun y => y - V.starProjection y) ⁻¹' (LinearMap.range B : Set H) := by
      ext y
      change y ∈ rangeSubmodule D ↔
        V.starProjection y ∈ LinearMap.range A ∧ y - V.starProjection y ∈ LinearMap.range B
      constructor
      · rintro ⟨u, rfl⟩
        obtain ⟨v, w, _, he⟩ := hsplit u
        rw [← he, hproj]
        exact ⟨⟨v, rfl⟩, ⟨w, by abel⟩⟩
      · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
        refine ⟨(⟨v, hVD v.2⟩ : D.dom) + ⟨w, w.2.1⟩, ?_⟩
        rw [map_add]
        change A v + B w = y
        rw [hv, hw]
        abel
    refine ⟨⟨hkfd, ?_, hsa ▸ hkfd⟩, ?_⟩
    · rw [hr]
      exact (hAc.preimage V.starProjection.continuous).inter
        (hBc.preimage (continuous_id.sub V.starProjection.continuous))
    · rw [fredholmIndex, hsa, sub_self]
  · intro H _ _ _ D ι hi ha hfred hsa P Q
    obtain ⟨hkfd, hclosed, _⟩ := hfred
    let : FiniteDimensional ℂ (kerSubmodule D) := hkfd
    have hp (y : evenSubspace ι) : y ∈ kerSubmodule P ↔ (y : H) ∈ kerSubmodule D :=
      restricted_ker D P rfl (fun _ _ => rfl) y
    have hq (y : oddSubspace ι) : y ∈ kerSubmodule Q ↔ (y : H) ∈ kerSubmodule D :=
      restricted_ker D Q rfl (fun _ _ => rfl) y
    have hP (u : P.dom) : (P.toLinearMap u : H) ∈ rangeSubmodule D := ⟨⟨u.1, u.2⟩, rfl⟩
    have hQ (u : Q.dom) : (Q.toLinearMap u : H) ∈ rangeSubmodule D := ⟨⟨u.1, u.2⟩, rfl⟩
    obtain ⟨hPc, hPperp⟩ := chiral_side D P Q (fun _ hx _ hy => even_odd_inner ι hx hy)
      hP (chiral_split D ι hi ha) hclosed hsa hq
    obtain ⟨hQc, hQperp⟩ := chiral_side D Q P
      (fun _ hy _ hx => inner_eq_zero_symm.mp (even_odd_inner ι hx hy))
      hQ (fun u => by
        obtain ⟨p, q, he⟩ := chiral_split D ι hi ha u
        exact ⟨q, p, he.trans (add_comm _ _)⟩) hclosed hsa hp
    have hPfd := chiral_finite P hp
    have hQfd := chiral_finite Q hq
    refine ⟨⟨hPfd, hPc, ?_⟩, ⟨hQfd, hQc, ?_⟩, ?_, ?_, ?_⟩
    · rwa [hPperp]
    · rwa [hQperp]
    · rw [hPperp]
    · rw [hQperp]
    · rw [fredholmIndex, fredholmIndex, hPperp, hQperp]
      omega
