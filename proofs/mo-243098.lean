import OMAStatements.S_mo_243098

open Set

universe u

private lemma linear_bound_on_positive_ray {a b c : ℝ}
    (h : ∀ s > 0, a + s * b < c) : b ≤ 0 := by
  by_contra! hb
  let s := (|c - a| + 1) / b
  have hs : 0 < s := div_pos (by positivity) hb
  have he : s * b = |c - a| + 1 := div_mul_cancel₀ _ hb.ne'
  have hbad := h s hs
  rw [he] at hbad
  linarith [le_abs_self (c - a)]

private lemma orthant_separation {T : Set (ℝ × ℝ)} (hT : Convex ℝ T) (hn : T.Nonempty)
    (a b : ℝ) (hd : Disjoint (Ioi a ×ˢ Ioi b) T) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      ∀ w ∈ T, α * w.1 + β * w.2 ≤ α * a + β * b := by
  obtain ⟨F, c, hF, hFc⟩ := geometric_hahn_banach_open
    ((convex_Ioi a).prod (convex_Ioi b)) (isOpen_Ioi.prod isOpen_Ioi) hT hd
  have hcoords (w : ℝ × ℝ) : F w = w.1 * F (1, 0) + w.2 * F (0, 1) := by
    calc
      F w = F (w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ)) := by
        congr 1
        ext <;> simp
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  have h₁ : F (1, 0) ≤ 0 := by
    apply linear_bound_on_positive_ray (a := a * F (1, 0) + (b + 1) * F (0, 1)) (c := c)
    intro s hs
    have hw := hF (a + s, b + 1) (show a < a + s ∧ b < b + 1 by constructor <;> linarith)
    rw [hcoords] at hw
    dsimp only at hw
    linarith only [hw]
  have h₂ : F (0, 1) ≤ 0 := by
    apply linear_bound_on_positive_ray (a := (a + 1) * F (1, 0) + b * F (0, 1)) (c := c)
    intro s hs
    have hw := hF (a + 1, b + s) (show a < a + 1 ∧ b < b + s by constructor <;> linarith)
    rw [hcoords] at hw
    dsimp only at hw
    linarith only [hw]
  have hnonzero : 0 < -F (1, 0) + -F (0, 1) := by
    by_contra! h
    have hz₁ : F (1, 0) = 0 := by linarith
    have hz₂ : F (0, 1) = 0 := by linarith
    obtain ⟨w, hw⟩ := hn
    have ho := hF (a + 1, b + 1) (show a < a + 1 ∧ b < b + 1 by constructor <;> linarith)
    have hc := hFc w hw
    rw [hcoords, hz₁, hz₂] at ho hc
    linarith
  have happ : F (a, b) ≤ c := by
    have hsub : closure (Ioi a ×ˢ Ioi b) ⊆ F ⁻¹' Iic c :=
      closure_minimal (fun w hw ↦ le_of_lt (hF w hw)) (isClosed_Iic.preimage F.continuous)
    apply hsub
    rw [closure_prod_eq, closure_Ioi, closure_Ioi]
    exact (show a ≤ a ∧ b ≤ b from ⟨le_rfl, le_rfl⟩)
  refine ⟨-F (1, 0), -F (0, 1), neg_nonneg.mpr h₁, neg_nonneg.mpr h₂, hnonzero, ?_⟩
  intro w hw
  have hh := happ.trans (hFc w hw)
  rw [hcoords (a, b), hcoords w] at hh
  dsimp only at hh
  linarith only [hh]

private lemma mul_norm_le_of_ball_bound {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) {ε m : ℝ} (hε : 0 < ε)
    (hm : ∀ v : E, ‖v‖ ≤ ε → L v ≤ m) : ε * ‖L‖ ≤ m := by
  have hm₀ : 0 ≤ m := by simpa using hm 0 (by simpa using hε.le)
  have hL : ‖L‖ ≤ m / ε := by
    apply L.opNorm_le_bound' (div_nonneg hm₀ hε.le)
    intro v hv
    have hv' : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) hv.symm
    let k := ε / ‖v‖
    have hk : 0 < k := div_pos hε hv'
    have hkv : ‖k • v‖ ≤ ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk, div_mul_cancel₀ _ hv]
    have huv := hm (k • v) hkv
    have hlv := hm (-(k • v)) (by simpa using hkv)
    simp only [map_smul, smul_eq_mul] at huv
    simp only [map_neg, map_smul, smul_eq_mul] at hlv
    have habs : k * |L v| ≤ m := by
      rw [← abs_of_pos hk, ← abs_mul]
      exact abs_le.mpr ⟨by linarith, huv⟩
    rw [Real.norm_eq_abs]
    have hquot : |L v| ≤ m / k := (le_div_iff₀ hk).mpr (by simpa [mul_comm] using habs)
    calc
      |L v| ≤ m / k := hquot
      _ = m / ε * ‖v‖ := by dsimp [k]; field_simp
  have := (le_div_iff₀ hε).mp hL
  simpa [mul_comm] using this

theorem OMA.solution : type_of% @OMA.S_mo_243098.main := by
  intro E _ _ a b₁ b₂ r r₁ r₂
  constructor
  · intro h x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (h hx))
    refine ⟨δ / 2, by positivity, ?_⟩
    intro f g hf hg
    let P := f.prod g
    let D := P '' Metric.closedBall (0 : E) (δ / 2)
    let s := r₁ - f (x - b₁)
    let t := r₂ - g (x - b₂)
    have hd : Disjoint (Ioi s ×ˢ Ioi t) D := by
      refine Set.disjoint_left.mpr ?_
      rintro _ hw ⟨v, hv, rfl⟩
      have hv' : ‖v‖ ≤ δ / 2 := by simpa [mem_closedBall_iff_norm] using hv
      have hxv : x + v ∈ Metric.ball x δ := by
        rw [mem_ball_iff_norm]
        simpa using (show ‖v‖ < δ by linarith)
      have hs : s < f v := hw.1
      have ht : t < g v := hw.2
      have hrewrite (b : E) : x + v - b = x - b + v := by abel
      rcases hball hxv with h₁ | h₂
      · have hf' := ((le_abs_self _).trans (f.le_opNorm (x + v - b₁))).trans
            (mul_le_of_le_one_left (norm_nonneg _) hf)
        rw [mem_closedBall_iff_norm, hrewrite] at h₁
        rw [hrewrite, map_add] at hf'
        dsimp [s] at hs
        linarith
      · have hg' := ((le_abs_self _).trans (g.le_opNorm (x + v - b₂))).trans
            (mul_le_of_le_one_left (norm_nonneg _) hg)
        rw [mem_closedBall_iff_norm, hrewrite] at h₂
        rw [hrewrite, map_add] at hg'
        dsimp [t] at ht
        linarith
    obtain ⟨α, β, hα, hβ, hsum, hbound⟩ := orthant_separation
      ((convex_closedBall (0 : E) (δ / 2)).linear_image P.toLinearMap)
      ⟨P 0, 0, Metric.mem_closedBall_self (by positivity), rfl⟩ s t hd
    refine ⟨α, β, hα, hβ, hsum, mul_norm_le_of_ball_bound _ (by positivity) ?_⟩
    intro v hv
    have hw : P v ∈ D := ⟨v, by simpa [mem_closedBall_iff_norm] using hv, rfl⟩
    simpa [P, s, t, smul_eq_mul] using hbound (P v) hw
  · intro h x hx
    obtain ⟨ε, hε, htest⟩ := h x hx
    apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨ε, hε, ?_⟩
    intro y hy
    by_contra hn
    have h₁ : r₁ < ‖y - b₁‖ := lt_of_not_ge fun hp ↦ hn (Or.inl (mem_closedBall_iff_norm.mpr hp))
    have h₂ : r₂ < ‖y - b₂‖ := lt_of_not_ge fun hp ↦ hn (Or.inr (mem_closedBall_iff_norm.mpr hp))
    obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' ℝ (y - b₁)
    obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (y - b₂)
    obtain ⟨α, β, hα, hβ, hsum, hb⟩ := htest f g hf hg
    have hrewrite (b : E) : y - b = x - b + (y - x) := by abel
    change f (y - b₁) = (‖y - b₁‖ : ℝ) at hfx
    change g (y - b₂) = (‖y - b₂‖ : ℝ) at hgx
    have hfx' : f (y - b₁) = f (x - b₁) + f (y - x) := by rw [hrewrite b₁, map_add]
    have hgx' : g (y - b₂) = g (x - b₂) + g (y - x) := by rw [hrewrite b₂, map_add]
    have hlf : r₁ - f (x - b₁) < f (y - x) := by linarith
    have hlg : r₂ - g (x - b₂) < g (y - x) := by linarith
    let L := α • f + β • g
    have hgreater : α * (r₁ - f (x - b₁)) + β * (r₂ - g (x - b₂)) < L (y - x) := by
      change _ < α * f (y - x) + β * g (y - x)
      rcases lt_or_ge 0 α with hα' | hα'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlf hα')
          (mul_le_mul_of_nonneg_left hlg.le hβ)
      · have hβ' : 0 < β := by linarith
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hlf.le hα)
          (mul_lt_mul_of_pos_left hlg hβ')
    have hy' : ‖y - x‖ ≤ ε := (mem_ball_iff_norm.mp hy).le
    have hupper : L (y - x) ≤ ε * ‖L‖ := by
      exact (le_abs_self _).trans (by simpa [mul_comm] using L.le_opNorm_of_le hy')
    exact (not_lt_of_ge (hb.trans' hupper)) hgreater
