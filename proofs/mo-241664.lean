import OMAStatements.S_mo_241664

open OMA.S_mo_241664

private lemma parseval_inner {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : HilbertBasis ι ℝ E) (x y : E) :
    HasSum (fun i => inner ℝ (b i) x * inner ℝ (b i) y) (inner ℝ x y) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (b.repr x) (b.repr y)
  rw [b.repr.inner_map_map] at h
  refine h.congr_fun fun i => ?_
  simp only [b.repr_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma parseval_norm_sq {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : HilbertBasis ι ℝ E) (x : E) :
    HasSum (fun i => (inner ℝ (b i) x) ^ 2) (‖x‖ ^ 2) := by
  simpa only [sq, real_inner_self_eq_norm_sq] using parseval_inner b x x

private lemma cameronMartin_adjoint_inner {V V₀ : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]
    {S : V →L[ℝ] V} {J : V →L[ℝ] V₀} {incl : V₀ →L[ℝ] V}
    (hCM : IsCameronMartinSpace S J incl) (u₁ u₂ : V₀) :
    inner ℝ (J.adjoint u₁) (J.adjoint u₂) = inner ℝ u₁ u₂ := by
  let K : Submodule ℝ V := LinearMap.ker S.toLinearMap
  have hK_closed : IsClosed (K : Set V) := by
    change IsClosed {v : V | S v = 0}
    exact isClosed_eq S.continuous continuous_const
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  have hJ_ker : ∀ z ∈ K, J z = 0 := by
    intro z hz
    apply hCM.1
    rw [hCM.2.1, map_zero]
    exact hz
  have hJ_proj : ∀ v : V, J v = J (Kᗮ.starProjection v) := by
    intro v
    have hsub : v - Kᗮ.starProjection v ∈ K := by
      have hmem : v - Kᗮ.starProjection v ∈ Kᗮᗮ := Submodule.sub_starProjection_mem_orthogonal v
      rwa [K.orthogonal_orthogonal] at hmem
    have h0 := hJ_ker _ hsub
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hadj_on : ∀ x ∈ Kᗮ, J.adjoint (J x) = x := by
    intro x hx
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, hJ_proj v]
    have hv1 : (Kᗮ.starProjection v : V) ∈ Kᗮ := Submodule.coe_mem _
    rw [hCM.2.2.2 x _ hx hv1]
    have hsub : v - Kᗮ.starProjection v ∈ K := by
      have hmem : v - Kᗮ.starProjection v ∈ Kᗮᗮ := Submodule.sub_starProjection_mem_orthogonal v
      rwa [K.orthogonal_orthogonal] at hmem
    have horth : inner ℝ x (v - Kᗮ.starProjection v) = 0 := by
      rw [real_inner_comm]
      exact hx _ hsub
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  obtain ⟨x₁, rfl⟩ := hCM.2.2.1 u₁
  obtain ⟨x₂, rfl⟩ := hCM.2.2.1 u₂
  rw [hJ_proj x₁, hJ_proj x₂]
  have hx₁ : (Kᗮ.starProjection x₁ : V) ∈ Kᗮ := Submodule.coe_mem _
  have hx₂ : (Kᗮ.starProjection x₂ : V) ∈ Kᗮ := Submodule.coe_mem _
  rw [hadj_on _ hx₁, hadj_on _ hx₂, hCM.2.2.2 _ _ hx₁ hx₂]

private lemma summable_inner_sq_prod {E H α μ : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : E →L[ℝ] H) (e : HilbertBasis α ℝ E) (h : HilbertBasis μ ℝ H)
    (hA : Summable (fun k => ‖A (e k)‖ ^ 2)) :
    Summable (fun p : α × μ => (inner ℝ (h p.2) (A (e p.1))) ^ 2) := by
  refine (summable_prod_of_nonneg fun p => sq_nonneg _).2 ⟨?_, ?_⟩
  · intro k
    exact (parseval_norm_sq h (A (e k))).summable
  · convert hA using 1
    ext k
    exact (parseval_norm_sq h (A (e k))).tsum_eq

private lemma summable_adjoint_norm_sq {E H α μ : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : E →L[ℝ] H) (e : HilbertBasis α ℝ E) (h : HilbertBasis μ ℝ H)
    (hA : Summable (fun k => ‖A (e k)‖ ^ 2)) :
    Summable (fun j => ‖A.adjoint (h j)‖ ^ 2) := by
  have hprod := (summable_inner_sq_prod A e h hA).prod_symm
  have hcol : ∀ j, HasSum (fun k => (inner ℝ (h j) (A (e k))) ^ 2) (‖A.adjoint (h j)‖ ^ 2) := by
    intro j
    refine (parseval_norm_sq e (A.adjoint (h j))).congr_fun fun k => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hsum := ((summable_prod_of_nonneg fun p : μ × α => sq_nonneg _).1 hprod).2
  convert hsum using 1
  ext j
  exact (hcol j).tsum_eq.symm

private lemma trace_eq_tsum {E H α μ : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : E →L[ℝ] H) (e : HilbertBasis α ℝ E) (h : HilbertBasis μ ℝ H)
    (hA : Summable (fun k => ‖A (e k)‖ ^ 2)) (T : H →L[ℝ] H) :
    (∑' k, inner ℝ (T (A (e k))) (A (e k))) =
      (∑' j, inner ℝ (A.adjoint (T.adjoint (h j))) (A.adjoint (h j))) := by
  have hTA : Summable (fun k => ‖(T.comp A) (e k)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (hA.mul_left (‖T‖ ^ 2))
    calc ‖(T.comp A) (e k)‖ ^ 2 = ‖T (A (e k))‖ ^ 2 := rfl
      _ ≤ (‖T‖ * ‖A (e k)‖) ^ 2 := by gcongr; exact T.le_opNorm _
      _ = ‖T‖ ^ 2 * ‖A (e k)‖ ^ 2 := mul_pow _ _ _
  have hs1 := summable_inner_sq_prod (T.comp A) e h hTA
  have hs2 := summable_inner_sq_prod A e h hA
  let f : α → μ → ℝ := fun k j => inner ℝ (h j) (T (A (e k))) * inner ℝ (h j) (A (e k))
  have hf_sum : Summable (Function.uncurry f) := by
    refine Summable.of_norm_bounded (g := fun p : α × μ =>
        ((inner ℝ (h p.2) ((T.comp A) (e p.1))) ^ 2 + (inner ℝ (h p.2) (A (e p.1))) ^ 2) / 2)
      ((hs1.add hs2).div_const 2) fun p => ?_
    change |inner ℝ (h p.2) (T (A (e p.1))) * inner ℝ (h p.2) (A (e p.1))| ≤ _
    simp only [ContinuousLinearMap.comp_apply]
    rw [abs_mul]
    nlinarith [sq_abs (inner ℝ (h p.2) (T (A (e p.1)))), sq_abs (inner ℝ (h p.2) (A (e p.1))),
      sq_nonneg (|inner ℝ (h p.2) (T (A (e p.1)))| - |inner ℝ (h p.2) (A (e p.1))|)]
  have hcomm : (∑' k, ∑' j, f k j) = ∑' j, ∑' k, f k j := by
    have h1 : (∑' p : α × μ, Function.uncurry f p) = ∑' k, ∑' j, f k j :=
      hf_sum.tsum_prod' (fun k => hf_sum.comp_injective fun _ _ h => (Prod.mk.inj h).2)
    have h2 : (∑' p : μ × α, Function.uncurry f p.swap) = ∑' j, ∑' k, f k j :=
      hf_sum.prod_symm.tsum_prod' (fun j =>
        hf_sum.prod_symm.comp_injective fun _ _ h => (Prod.mk.inj h).2)
    rw [← h1, ← h2]
    exact (Equiv.prodComm μ α).tsum_eq (Function.uncurry f) |>.symm
  have hlhs : ∀ k, (∑' j, f k j) = inner ℝ (T (A (e k))) (A (e k)) :=
    fun k => (parseval_inner h (T (A (e k))) (A (e k))).tsum_eq
  have hrhs : ∀ j, (∑' k, f k j) = inner ℝ (A.adjoint (T.adjoint (h j))) (A.adjoint (h j)) := by
    intro j
    have hEq : (fun k => f k j) = fun k =>
        inner ℝ (e k) (A.adjoint (T.adjoint (h j))) * inner ℝ (e k) (A.adjoint (h j)) := by
      ext k
      simp only [f]
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, real_inner_comm (A (e k)),
        real_inner_comm (T (A (e k)))]
    rw [hEq]
    exact (parseval_inner e (A.adjoint (T.adjoint (h j))) (A.adjoint (h j))).tsum_eq
  simp_rw [hlhs, hrhs] at hcomm
  exact hcomm

private lemma summable_bilinear_diag {H α : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] H →L[ℝ] H) (u : α → H) (hu : Summable (fun k => ‖u k‖ ^ 2)) :
    Summable (fun k => B (u k) (u k)) := by
  refine Summable.of_norm_bounded (hu.mul_left ‖B‖) fun k => ?_
  calc ‖B (u k) (u k)‖ ≤ ‖B (u k)‖ * ‖u k‖ := (B (u k)).le_opNorm (u k)
    _ ≤ (‖B‖ * ‖u k‖) * ‖u k‖ := by gcongr; exact B.le_opNorm (u k)
    _ = ‖B‖ * ‖u k‖ ^ 2 := by ring

private noncomputable def rieszOp {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] H →L[ℝ] H) (x : H) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun a => (InnerProductSpace.toDual ℝ H).symm ((innerSL ℝ x).comp (B a))
      map_add' := fun a₁ a₂ => by
        rw [map_add, ContinuousLinearMap.comp_add, map_add]
      map_smul' := fun r a => by
        rw [map_smul, ContinuousLinearMap.comp_smul, map_smul, RingHom.id_apply] }
    (‖innerSL ℝ x‖ * ‖B‖) fun a => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
      calc ‖(innerSL ℝ x).comp (B a)‖
          ≤ ‖innerSL ℝ x‖ * ‖B a‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖innerSL ℝ x‖ * (‖B‖ * ‖a‖) := by gcongr; exact B.le_opNorm a
        _ = ‖innerSL ℝ x‖ * ‖B‖ * ‖a‖ := by ring

private lemma rieszOp_inner {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] H →L[ℝ] H) (x a b : H) :
    inner ℝ (rieszOp B x a) b = inner ℝ (B a b) x := by
  change inner ℝ ((InnerProductSpace.toDual ℝ H).symm ((innerSL ℝ x).comp (B a))) b = _
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    real_inner_comm]

theorem OMA.solution : type_of% @OMA.S_mo_241664.main := by
  intro V V₀ H ι κ μ _ _ _ _ _ _ _ _ _ S _ _ J incl hCM Φ hΦ B v w h
  have hΦw : Summable (fun k => ‖Φ (w k)‖ ^ 2) := hΦ κ w
  have hadj_eq : ∀ y₁ y₂ : H,
      inner ℝ ((Φ.comp J).adjoint y₁) ((Φ.comp J).adjoint y₂) =
        inner ℝ (Φ.adjoint y₁) (Φ.adjoint y₂) := by
    intro y₁ y₂
    rw [ContinuousLinearMap.adjoint_comp]
    exact cameronMartin_adjoint_inner hCM (Φ.adjoint y₁) (Φ.adjoint y₂)
  have hΦJ_adj : Summable (fun j => ‖(Φ.comp J).adjoint (h j)‖ ^ 2) := by
    have h1 := summable_adjoint_norm_sq Φ w h hΦw
    convert h1 using 1
    ext j
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hadj_eq]
  have hΦJv : Summable (fun k => ‖(Φ.comp J) (v k)‖ ^ 2) := by
    have h1 := summable_adjoint_norm_sq (Φ.comp J).adjoint h v hΦJ_adj
    simpa only [ContinuousLinearMap.adjoint_adjoint] using h1
  have hsumV : Summable (fun k => B (Φ (J (v k))) (Φ (J (v k)))) :=
    summable_bilinear_diag B (fun k => (Φ.comp J) (v k)) hΦJv
  have hsumV0 : Summable (fun k => B (Φ (w k)) (Φ (w k))) :=
    summable_bilinear_diag B (fun k => Φ (w k)) hΦw
  have htrace_main : ∀ (x : H) (Tx : H →L[ℝ] H),
      (∀ a b, inner ℝ (Tx a) b = inner ℝ (B a b) x) →
      (∑' j, inner ℝ (Tx ((Φ.comp J) ((Φ.comp J).adjoint (h j)))) (h j)) =
        inner ℝ (∑' k, B (Φ (w k)) (Φ (w k))) x := by
    intro x Tx hTx
    have h1 : (∑' j, inner ℝ (Tx ((Φ.comp J) ((Φ.comp J).adjoint (h j)))) (h j)) =
        (∑' j, inner ℝ (Φ.adjoint (Tx.adjoint (h j))) (Φ.adjoint (h j))) := by
      congr 1
      ext j
      rw [← hadj_eq, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    have h2 := trace_eq_tsum Φ w h hΦw Tx
    have h3 : inner ℝ (∑' k, B (Φ (w k)) (Φ (w k))) x =
        ∑' k, inner ℝ (Tx (Φ (w k))) (Φ (w k)) := by
      rw [real_inner_comm]
      change (innerSL ℝ x) (∑' k, B (Φ (w k)) (Φ (w k))) = _
      rw [(innerSL ℝ x).map_tsum hsumV0]
      congr 1
      ext k
      simp only [innerSL_apply_apply, real_inner_comm, hTx]
    rw [h1, ← h2, h3]
  have hsum_eq : (∑' k, B (Φ (J (v k))) (Φ (J (v k)))) = ∑' k, B (Φ (w k)) (Φ (w k)) := by
    apply ext_inner_right ℝ
    intro x
    let Tx := rieszOp B x
    have hTx : ∀ a b, inner ℝ (Tx a) b = inner ℝ (B a b) x := rieszOp_inner B x
    have hlhs : inner ℝ (∑' k, B (Φ (J (v k))) (Φ (J (v k)))) x =
        ∑' k, inner ℝ (Tx ((Φ.comp J) (v k))) ((Φ.comp J) (v k)) := by
      rw [real_inner_comm]
      change (innerSL ℝ x) (∑' k, B (Φ (J (v k))) (Φ (J (v k)))) = _
      rw [(innerSL ℝ x).map_tsum hsumV]
      congr 1
      ext k
      simp only [innerSL_apply_apply, real_inner_comm, ContinuousLinearMap.comp_apply, hTx]
    have h1 := trace_eq_tsum (Φ.comp J) v h hΦJv Tx
    have h2 : (∑' j, inner ℝ ((Φ.comp J).adjoint (Tx.adjoint (h j))) ((Φ.comp J).adjoint (h j))) =
        ∑' j, inner ℝ (Tx ((Φ.comp J) ((Φ.comp J).adjoint (h j)))) (h j) := by
      congr 1
      ext j
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm]
    rw [hlhs, h1, h2, htrace_main x Tx hTx]
  exact ⟨hsumV, hsumV0, hsum_eq, htrace_main⟩
