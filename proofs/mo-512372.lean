import OMAStatements.S_mo_512372

namespace MO512372
open OMA.S_mo_512372 Matrix Set Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

lemma frobenius_sq {r c : ℕ} (X : Mat r c) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]

lemma trace_pair {r c : ℕ} (X Z : Mat r c) :
    (X * Zᵀ).trace = ∑ i, ∑ j, X i j * Z i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

lemma trace_self {r c : ℕ} (X : Mat r c) : (X * Xᵀ).trace = ‖X‖ ^ 2 := by
  rw [trace_pair, frobenius_sq]
  simp only [pow_two]

lemma trace_cauchy {r c : ℕ} (X Z : Mat r c) :
    |(X * Zᵀ).trace| ≤ ‖X‖ * ‖Z‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [sq_abs, mul_pow, trace_pair, frobenius_sq, frobenius_sq]
  simpa only [Fintype.sum_prod_type] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin c))
      (fun p => X p.1 p.2) (fun p => Z p.1 p.2)

lemma frobenius_mul {r c p : ℕ} (X : Mat r c) (Z : Mat c p) :
    ‖X * Z‖ ≤ ‖X‖ * ‖Z‖ := by
  exact Matrix.frobenius_norm_mul X Z

lemma entry_le_frobenius {r c : ℕ} (X : Mat r c) (i : Fin r) (j : Fin c) :
    |X i j| ≤ ‖X‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, frobenius_sq]
  exact (Finset.single_le_sum (f := fun k => (X i k)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, (X k l)^2) (fun k _ => by positivity) (Finset.mem_univ i))

lemma symm_of_posDef {n : ℕ} {Y : Mat n n} (h : Y.PosDef) : Yᵀ = Y := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

lemma speed_two {n m : ℕ} {Y : Mat n n} (hY : Y.PosDef) (U : Mat m n) :
    squaredSpeed 2 Y U = ‖U * Y‖ ^ 2 := by
  have hc : cfc (fun x : ℝ => x ^ (2 : ℝ)) Y = Y * Y := by
    simp only [Real.rpow_two]
    have hh := hY.isHermitian.isSelfAdjoint
    change cfc (fun x : ℝ => id x ^ (2 : ℕ)) Y = Y * Y
    rw [cfc_pow id 2 Y continuous_id.continuousOn hh, cfc_id ℝ Y hh, pow_two]
  rw [squaredSpeed, hc, ← trace_self, transpose_mul, symm_of_posDef hY]
  simp only [Matrix.mul_assoc]

-- The primal Lyapunov equation bounds gain velocity by the closed-loop norm.
lemma vel_bound {n m : ℕ} {F Y : Mat n n} {U : Mat m n}
    (hY : IsGramian F Y) (hU : ‖U * Y‖ ≤ 1) : ‖U‖ ≤ 2 * ‖F‖ := by
  have hsym := symm_of_posDef hY.1
  have eq : U * Uᵀ =
      -((U * F) * (U * Y)ᵀ + (U * Y) * (U * F)ᵀ) := by
    have hh := congrArg (fun T => U * T * Uᵀ) hY.2
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_one, transpose_mul, hsym, Matrix.mul_assoc,
      neg_neg] using congrArg Neg.neg hh.symm
  have hts : ((U * Y) * (U * F)ᵀ).trace = ((U * F) * (U * Y)ᵀ).trace := by
    rw [← Matrix.trace_transpose ((U * Y) * (U * F)ᵀ), transpose_mul, transpose_transpose]
  have hb := trace_cauchy (U * F) (U * Y)
  have he := congrArg Matrix.trace eq
  rw [trace_self, trace_neg, trace_add, hts] at he
  have h₁ : ‖U * F‖ * ‖U * Y‖ ≤ ‖U‖ * ‖F‖ :=
    (mul_le_of_le_one_right (norm_nonneg _) hU).trans (frobenius_mul _ _)
  have h₂ : ‖U‖ ^ 2 ≤ 2 * (‖U‖ * ‖F‖) := by linarith [neg_abs_le ((U * F) * (U * Y)ᵀ).trace]
  by_cases hu : 0 < ‖U‖
  · exact (le_of_mul_le_mul_left (by nlinarith only [h₂]) hu)
  · linarith [norm_nonneg U, norm_nonneg F]

def entryDeriv {r c : ℕ} (X : ℝ → Mat r c) (D : Mat r c) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => X s i j) (D i j) t

lemma entryDeriv_curve {r c : ℕ} {X : ℝ → Mat r c} (hX : smoothCurve X)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : entryDeriv X (curveVelocity X t) t := by
  intro i j
  exact (((hX i j).differentiableOn (by norm_num) t ht).differentiableAt
    (isOpen_Ioo.mem_nhds ht)).hasDerivAt

lemma entryDeriv.add {r c : ℕ} {X Z : ℝ → Mat r c} {D E : Mat r c} {t : ℝ}
    (hX : entryDeriv X D t) (hZ : entryDeriv Z E t) :
    entryDeriv (fun s => X s + Z s) (D + E) t :=
  fun i j => (hX i j).add (hZ i j)

lemma entryDeriv.sub {r c : ℕ} {X Z : ℝ → Mat r c} {D E : Mat r c} {t : ℝ}
    (hX : entryDeriv X D t) (hZ : entryDeriv Z E t) :
    entryDeriv (fun s => X s - Z s) (D - E) t :=
  fun i j => (hX i j).sub (hZ i j)

lemma entryDeriv.transpose {r c : ℕ} {X : ℝ → Mat r c} {D : Mat r c} {t : ℝ}
    (hX : entryDeriv X D t) : entryDeriv (fun s => (X s)ᵀ) Dᵀ t :=
  fun i j => hX j i

lemma entryDeriv.const {r c : ℕ} (X : Mat r c) (t : ℝ) :
    entryDeriv (fun _ => X) 0 t :=
  fun i j => hasDerivAt_const t (X i j)

lemma entryDeriv.mul {r c p : ℕ} {X : ℝ → Mat r c} {Z : ℝ → Mat c p}
    {D : Mat r c} {E : Mat c p} {t : ℝ} (hX : entryDeriv X D t)
    (hZ : entryDeriv Z E t) :
    entryDeriv (fun s => X s * Z s) (D * Z t + X t * E) t := by
  intro i j
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin c)))
      (fun k _ => (hX i k).mul (hZ k j)))

lemma entryDeriv.trace {n : ℕ} {X : ℝ → Mat n n} {D : Mat n n} {t : ℝ}
    (hX : entryDeriv X D t) : HasDerivAt (fun s => (X s).trace) D.trace t :=
  HasDerivAt.fun_sum fun i _ => hX i i

lemma deriv_dist {f f' : ℝ → ℝ} {C : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t ∧ |f' t| ≤ C)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |f t - f s| ≤ C * |t - s| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (h u hu).1.differentiableAt)
      (fun u hu => by rw [(h u hu).1.deriv, Real.norm_eq_abs]; exact (h u hu).2)
      hs ht

lemma log_deriv_bound {f f' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t ∧ HasDerivAt f (f' t) t ∧ |f' t| ≤ C * f t) :
    ∀ t ∈ Ioo (0 : ℝ) 1, f t ≤ Real.exp (Real.log (f (1 / 2)) + C) := by
  intro t ht
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hlog : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => Real.log (f s)) (f' u / f u) u ∧ |f' u / f u| ≤ C := by
    intro u hu
    obtain ⟨hp, hd, hb⟩ := h u hu
    refine ⟨hd.log hp.ne', ?_⟩
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hb
  have hd := deriv_dist hlog hh ht
  have hab : |t - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hle := hd.trans (mul_le_of_le_one_right hC hab)
  have he : Real.log (f t) ≤ Real.log (f (1 / 2)) + C :=
    by linarith [le_abs_self (Real.log (f t) - Real.log (f (1 / 2)))]
  simpa only [Real.exp_log (h t ht).1] using Real.exp_le_exp.mpr he

lemma endpoint_coord {f f' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t ∧ |f' t| ≤ C) :
    ∃ a : ℝ, Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 a) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, ?_⟩
  intro ε hε
  let δ : ℝ := min 1 (ε / (C + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hd₁ : δ ≤ 1 := min_le_left _ _
  have hd₂ : δ ≤ ε / (C + 1) := min_le_right _ _
  refine ⟨f '' Ioo (1 - δ) 1, ?_, ?_⟩
  · change f ⁻¹' (f '' Ioo (1 - δ) 1) ∈ 𝓝[<] (1 : ℝ)
    apply mem_of_superset ((mem_nhdsLT_iff_exists_Ioo_subset).2
      ⟨1 - δ, by show 1 - δ < 1; linarith, subset_rfl⟩)
    exact subset_preimage_image _ _
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hab : |t - s| < δ := abs_lt.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
    rw [dist_comm, Real.dist_eq]
    calc
      _ ≤ C * |t - s| := deriv_dist h hs' ht'
      _ ≤ C * δ := mul_le_mul_of_nonneg_left hab.le hC
      _ < (C + 1) * δ := by nlinarith
      _ ≤ ε := by
        have := (le_div_iff₀ (by linarith : 0 < C + 1)).1 hd₂
        linarith [mul_comm (C + 1) δ]

open scoped MatrixOrder

lemma posSemidef_norm_le_trace {n : ℕ} {P : Mat n n} (hP : P.PosSemidef) :
    ‖P‖ ≤ P.trace := by
  obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have he : P = Qᵀ * Q := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  rw [he, Matrix.trace_mul_comm Qᵀ Q, trace_self]
  simpa only [Matrix.frobenius_norm_transpose, pow_two] using frobenius_mul Qᵀ Q

lemma duality {n : ℕ} {F P : Mat n n} (hP : Fᵀ * P + P * F = -1) (D : Mat n n) :
    (P * (F * D + D * Fᵀ)).trace = -D.trace := by
  calc
    _ = ((Fᵀ * P + P * F) * D).trace := by
      simp only [Matrix.mul_add, Matrix.add_mul, trace_add, ← Matrix.mul_assoc]
      rw [trace_mul_cycle P D Fᵀ, add_comm]
    _ = _ := by rw [hP, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg]

lemma trace_gramian_eq {n : ℕ} {F P Y : Mat n n}
    (hP : Fᵀ * P + P * F = -1) (hY : F * Y + Y * Fᵀ = -1) :
    P.trace = Y.trace := by
  have h := duality hP Y
  rwa [hY, Matrix.mul_neg, Matrix.mul_one, trace_neg, neg_inj] at h

lemma deriv_lyapunov {n : ℕ} {F Y : ℝ → Mat n n} {G D : Mat n n} {t : ℝ}
    (hF : entryDeriv F G t) (hD : entryDeriv Y D t)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, F s * Y s + Y s * (F s)ᵀ = -1) :
    G * Y t + F t * D + (D * (F t)ᵀ + Y t * Gᵀ) = 0 := by
  ext i j
  have hd := ((hF.mul hD).add (hD.mul hF.transpose)) i j
  have hev : (fun s => (F s * Y s + Y s * (F s)ᵀ) i j) =ᶠ[𝓝 t]
      (fun _ => (-1 : Mat n n) i j) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs => congrArg (fun M : Mat n n => M i j) (h s hs)
  exact (hev.hasDerivAt_iff.mp hd).unique (hasDerivAt_const t _)

-- Pair the differentiated primal equation with a dual Lyapunov solution.
lemma trace_deriv_bound {n m : ℕ} {F P Y D : Mat n n} {B : Mat n m} {U : Mat m n}
    (hP : P.PosDef) (hdual : Fᵀ * P + P * F = -1)
    (hY : IsGramian F Y) (hU : ‖U * Y‖ ≤ 1)
    (hD : F * D + D * Fᵀ = B * (U * Y) + (B * (U * Y))ᵀ) :
    |D.trace| ≤ (2 * ‖B‖) * Y.trace := by
  let W := B * (U * Y)
  have he := duality hdual D
  rw [hD] at he
  have hW : ‖W‖ ≤ ‖B‖ :=
    (frobenius_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hU)
  have hQ : ‖W + Wᵀ‖ ≤ 2 * ‖B‖ := by
    have hh := norm_add_le W Wᵀ
    rw [Matrix.frobenius_norm_transpose] at hh
    linarith
  calc
    |D.trace| = |(P * (W + Wᵀ)).trace| := by rw [he, abs_neg]
    _ ≤ ‖P‖ * ‖W + Wᵀ‖ := by
      simpa only [transpose_transpose, Matrix.frobenius_norm_transpose] using
        trace_cauchy P (W + Wᵀ)ᵀ
    _ ≤ P.trace * (2 * ‖B‖) := mul_le_mul
        (posSemidef_norm_le_trace hP.posSemidef) hQ (norm_nonneg _) hP.posSemidef.trace_nonneg
    _ = (2 * ‖B‖) * Y.trace := by rw [trace_gramian_eq hdual hY.2, mul_comm]

lemma energy_deriv {n m : ℕ} {K : ℝ → Mat m n} {U : Mat m n} {t : ℝ}
    (hK : entryDeriv K U t) :
    HasDerivAt (fun s => 1 + (K s * (K s)ᵀ).trace) (2 * (U * (K t)ᵀ).trace) t := by
  have hd := ((hK.mul hK.transpose).trace).const_add 1
  have he : (K t * Uᵀ).trace = (U * (K t)ᵀ).trace := by
    rw [← trace_transpose (K t * Uᵀ), transpose_mul, transpose_transpose]
  simpa only [trace_add, he, two_mul] using hd

lemma energy_deriv_bound {n m : ℕ} (A : Mat n n) (B : Mat n m) (K U : Mat m n)
    (hU : ‖U‖ ≤ 2 * ‖A - B * K‖) :
    |2 * (U * Kᵀ).trace| ≤ (4 * (‖A‖ + ‖B‖)) * (1 + (K * Kᵀ).trace) := by
  have hf : ‖A - B * K‖ ≤ ‖A‖ + ‖B‖ * ‖K‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (frobenius_mul B K))
  have hk : ‖K‖ ≤ 1 + ‖K‖ ^ 2 := by nlinarith [sq_nonneg (‖K‖ - 1)]
  have hs : ‖K‖ * ‖K‖ ≤ 1 + ‖K‖ ^ 2 := by rw [pow_two]; linarith
  have hb : ‖U‖ ≤ 2 * (‖A‖ + ‖B‖ * ‖K‖) := by linarith
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), trace_self]
  calc
    _ ≤ 2 * (‖U‖ * ‖K‖) := by gcongr; exact trace_cauchy U K
    _ ≤ 2 * (2 * (‖A‖ + ‖B‖ * ‖K‖) * ‖K‖) := by gcongr
    _ = 4 * (‖A‖ * ‖K‖ + ‖B‖ * (‖K‖ * ‖K‖)) := by ring
    _ ≤ 4 * (‖A‖ * (1 + ‖K‖ ^ 2) + ‖B‖ * (1 + ‖K‖ ^ 2)) := by gcongr
    _ = _ := by ring

-- A vector in the kernel would contradict the negative identity on the right.
lemma posDef_of_dual_eq {n : ℕ} {F P : Mat n n} (hp : P.PosSemidef)
    (he : Fᵀ * P + P * F = -1) : P.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hp.isHermitian, ?_⟩
  intro x hx
  have hn := hp.dotProduct_mulVec_nonneg x
  by_contra! h
  have hz : P *ᵥ x = 0 := (hp.dotProduct_mulVec_zero_iff x).mp (le_antisymm h hn)
  have hsym : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hp.isHermitian.eq
  have hv : x ᵥ* P = 0 := by
    calc
      _ = x ᵥ* Pᵀ := by rw [hsym]
      _ = 0 := by rw [Matrix.vecMul_transpose, hz]
  have hq := congrArg (fun M : Mat n n => x ⬝ᵥ M *ᵥ x) he
  change x ⬝ᵥ (Fᵀ * P + P * F) *ᵥ x = x ⬝ᵥ (-1 : Mat n n) *ᵥ x at hq
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero, zero_add,
    Matrix.neg_mulVec, Matrix.one_mulVec] at hq
  rw [Matrix.dotProduct_mulVec x P, hv, zero_dotProduct, dotProduct_neg] at hq
  exact hx (dotProduct_self_eq_zero.mp (neg_eq_zero.mp hq.symm))

lemma stable_limit {n : ℕ} {F P : ℝ → Mat n n} {F₁ : Mat n n} {C : ℝ}
    (hF : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 F₁))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, (P t).PosDef ∧
      (F t)ᵀ * P t + P t * F t = -1 ∧ ‖P t‖ ≤ C) :
    Hurwitz F₁ := by
  let l := 𝓝[<] (1 : ℝ)
  have hI : Ioo (0 : ℝ) 1 ∈ l := (mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨0, by norm_num, subset_rfl⟩
  have hball : Filter.map P l ≤ 𝓟 (Metric.closedBall (0 : Mat n n) C) := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ t in l, P t ∈ Metric.closedBall (0 : Mat n n) C
    filter_upwards [hI] with t ht
    simpa only [Metric.mem_closedBall, dist_zero_right] using (h t ht).2.2
  obtain ⟨P₁, -, hc⟩ := (isCompact_closedBall (0 : Mat n n) C).exists_mapClusterPt hball
  let L := l ⊓ comap P (𝓝 P₁)
  have : L.NeBot := by
    apply Filter.inf_neBot_iff.mpr
    intro s hs u hu
    obtain ⟨v, hv, hsub⟩ := Filter.mem_comap.mp hu
    have hfr := (mapClusterPt_iff_frequently.mp hc) v hv
    obtain ⟨t, ht, hts⟩ := (hfr.and_eventually hs).exists
    exact ⟨t, hts, hsub ht⟩
  have hPt : Tendsto P L (𝓝 P₁) := tendsto_comap.mono_left inf_le_right
  have hFt : Tendsto F L (𝓝 F₁) := hF.mono_left inf_le_left
  have hIL : ∀ᶠ t in L, t ∈ Ioo (0 : ℝ) 1 := Filter.Eventually.filter_mono inf_le_left hI
  have hpsd : P₁.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · have hsym : (fun t => (P t)ᵀ) =ᶠ[L] P :=
        hIL.mono fun t ht => symm_of_posDef (h t ht).1
      have htc : Continuous (fun M : Mat n n => Mᵀ) := continuous_id.matrix_transpose
      have he := tendsto_nhds_unique ((htc.tendsto P₁).comp hPt) (hPt.congr' hsym.symm)
      change P₁ᴴ = P₁
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using he
    · intro x
      have hc : Continuous (fun M : Mat n n => M *ᵥ x) :=
        continuous_id.matrix_mulVec continuous_const
      have hq : Continuous (fun M : Mat n n => star x ⬝ᵥ M *ᵥ x) := by
        unfold dotProduct
        exact continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((continuous_apply i).comp hc)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds ((hq.tendsto P₁).comp hPt)
        (hIL.mono fun t ht => (h t ht).1.posSemidef.dotProduct_mulVec_nonneg x)
  let Q : Mat n n × Mat n n → Mat n n := fun p => p.1ᵀ * p.2 + p.2 * p.1
  have hQ : Continuous Q :=
    (continuous_fst.matrix_transpose.matrix_mul continuous_snd).add
      (continuous_snd.matrix_mul continuous_fst)
  have he : (fun t => Q (F t, P t)) =ᶠ[L] fun _ => (-1 : Mat n n) :=
    hIL.mono fun t ht => (h t ht).2.1
  have hdual : F₁ᵀ * P₁ + P₁ * F₁ = -1 :=
    tendsto_nhds_unique ((hQ.tendsto (F₁, P₁)).comp (hFt.prodMk_nhds hPt))
      (tendsto_const_nhds.congr' he.symm)
  exact ⟨P₁, posDef_of_dual_eq hpsd hdual, hdual⟩

theorem complete_two {n m : ℕ} (hn : 0 < n) (A : Mat n n) (B : Mat n m) :
    completeGainMetric A B 2 := by
  intro K Y hK hY hstable hspeed
  let F : ℝ → Mat n n := fun t => A - B * K t
  have hGram : ∀ t ∈ Ioo (0 : ℝ) 1, IsGramian (F t) (Y t) :=
    fun t ht => (hstable t ht).2
  have hU : ∀ t ∈ Ioo (0 : ℝ) 1, ‖curveVelocity K t * Y t‖ ≤ 1 := by
    intro t ht
    have hs := hspeed t ht
    rw [speed_two (hGram t ht).1] at hs
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hs)
  have hvel : ∀ t ∈ Ioo (0 : ℝ) 1, ‖curveVelocity K t‖ ≤ 2 * ‖F t‖ :=
    fun t ht => vel_bound (hGram t ht) (hU t ht)
  let E : ℝ → ℝ := fun t => 1 + (K t * (K t)ᵀ).trace
  have hE : ∀ t ∈ Ioo (0 : ℝ) 1,
      E t ≤ Real.exp (Real.log (E (1 / 2)) + 4 * (‖A‖ + ‖B‖)) := by
    apply log_deriv_bound (f' := fun t => 2 * (curveVelocity K t * (K t)ᵀ).trace) (by positivity)
    intro t ht
    refine ⟨?_, energy_deriv (entryDeriv_curve hK ht), ?_⟩
    · dsimp [E]
      rw [trace_self]
      positivity
    · exact energy_deriv_bound A B (K t) (curveVelocity K t) (hvel t ht)
  let M := Real.exp (Real.log (E (1 / 2)) + 4 * (‖A‖ + ‖B‖))
  have hKn : ∀ t ∈ Ioo (0 : ℝ) 1, ‖K t‖ ≤ M := by
    intro t ht
    have hb : E t ≤ M := hE t ht
    dsimp [E] at hb
    rw [trace_self] at hb
    nlinarith [sq_nonneg (‖K t‖ - 1), norm_nonneg (K t)]
  let R := ‖A‖ + ‖B‖ * M
  have hFbound : ∀ t ∈ Ioo (0 : ℝ) 1, ‖F t‖ ≤ R := by
    intro t ht
    dsimp [F, R]
    exact (norm_sub_le A _).trans (add_le_add le_rfl ((frobenius_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hKn t ht) (norm_nonneg B))))
  have hKl : ∀ i j, ∃ a : ℝ, Tendsto (fun t => K t i j) (𝓝[<] (1 : ℝ)) (𝓝 a) := by
    intro i j
    apply endpoint_coord (f' := fun t => curveVelocity K t i j) (C := 2 * R)
    · dsimp [R, M]
      positivity
    · intro t ht
      refine ⟨entryDeriv_curve hK ht i j, ?_⟩
      exact (entry_le_frobenius _ i j).trans ((hvel t ht).trans (by gcongr; exact hFbound t ht))
  choose K₁ hK₁ using hKl
  let Klimit : Mat m n := K₁
  have hKlim : Tendsto K (𝓝[<] (1 : ℝ)) (𝓝 Klimit) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hK₁ i)
  have hFt : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (A - B * Klimit)) := by
    have hc : Continuous (fun X : Mat m n => A - B * X) :=
      continuous_const.sub (continuous_const.matrix_mul continuous_id)
    exact (hc.tendsto Klimit).comp hKlim
  have hx : ∀ t : ℝ, ∃ P : Mat n n, t ∈ Ioo (0 : ℝ) 1 →
      P.PosDef ∧ (F t)ᵀ * P + P * F t = -1 := by
    intro t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · obtain ⟨P, hp⟩ := (hstable t ht).1
      exact ⟨P, fun _ => hp⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose P hP using hx
  let C := Real.exp (Real.log ((Y (1 / 2)).trace) + 2 * ‖B‖)
  have hYbound : ∀ t ∈ Ioo (0 : ℝ) 1, (Y t).trace ≤ C := by
    apply log_deriv_bound (f' := fun t => (curveVelocity Y t).trace) (by positivity)
    intro t ht
    have hp := (hGram t ht).1
    have hpos : 0 < (Y t).trace :=
      (hp.diag_pos (i := ⟨0, hn⟩)).trans_le
        (Finset.single_le_sum (f := fun i : Fin n => Y t i i)
          (fun i _ => hp.posSemidef.diag_nonneg (i := i)) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
    let U := curveVelocity K t
    let D := curveVelocity Y t
    have hD : entryDeriv Y D t := entryDeriv_curve hY ht
    refine ⟨hpos, hD.trace, ?_⟩
    have hZF : entryDeriv F (-(B * U)) t := by
      simpa only [Matrix.zero_mul, zero_add, zero_sub] using
        (entryDeriv.const A t).sub ((entryDeriv.const B t).mul (entryDeriv_curve hK ht))
    have he := deriv_lyapunov hZF hD ht (fun s hs => (hGram s hs).2)
    have hsym := symm_of_posDef hp
    have he' : F t * D + D * (F t)ᵀ = B * (U * Y t) + (B * (U * Y t))ᵀ := by
      apply sub_eq_zero.mp
      simp only [transpose_mul, hsym, Matrix.mul_assoc]
      simp only [transpose_neg, transpose_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc] at he
      rw [← he]
      abel
    exact trace_deriv_bound (hP t ht).1 (hP t ht).2 (hGram t ht) (hU t ht) he'
  refine ⟨Klimit, stable_limit hFt (P := P) (C := C) ?_, hK₁⟩
  intro t ht
  obtain ⟨hp, he⟩ := hP t ht
  refine ⟨hp, he, (posSemidef_norm_le_trace hp.posSemidef).trans ?_⟩
  rw [trace_gramian_eq he (hGram t ht).2]
  exact hYbound t ht

end
end MO512372

theorem OMA.solution : type_of% @OMA.S_mo_512372.main := by
  intro n m hn _ A B _
  exact ⟨2, by norm_num, MO512372.complete_two hn A B⟩
