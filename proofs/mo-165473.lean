import OMAStatements.S_mo_165473
open OMA.S_mo_165473 Set Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_165473.main := by
  refine ⟨0, fun n u f g M _ hb _ hc hz _ hs hp x hx => False.elim ?_⟩
  rcases hb x hx with ⟨h1, h2⟩
  have hM := h1.trans_le h2
  let a := u x / t x
  have ha : 0 < a := div_pos h1 hx
  let R := t x + 2 * M / a
  have hR : t x < R := lt_add_of_pos_right _ (by positivity)
  have hRp : 0 < R := hx.trans hR
  have hMR : M < a * R / 2 := by dsimp [R]; field_simp; nlinarith [mul_pos ha hx]
  let d : ℝ := n + 1
  have hd : 0 < d := by positivity
  let e := a / (2 * d * R)
  have he : 0 < e := by positivity
  have hed : e * d * R = a / 2 := by dsimp [e]; field_simp
  let Q (y : E n) := ∑ j, (y j - x j) ^ 2
  let B (y : E n) := a * t y + e * (Q y - d * t y ^ 2)
  have low y (h0 : 0 ≤ t y) (hr : t y ≤ R) : a * t y / 2 + e * Q y ≤ B y := by
    dsimp [B]; nlinarith [show 0 ≤ e * d * t y * (R - t y) by positivity [sub_nonneg.mpr hr], congrArg (· * t y) hed]
  let L := M / e + 1
  have hL : 0 < L := by positivity
  let S := Icc (fun j => x j - L) (fun j => x j + L) ∩ {y : E n | 0 ≤ t y ∧ t y ≤ R}
  have ht : Continuous (@t n) := continuous_apply _
  have hxs : x ∈ S := ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, hx.le, hR.le⟩
  obtain ⟨y, ⟨_, h0, hr⟩, hm⟩ :=
    (isCompact_Icc.inter_right ((isClosed_le continuous_const ht).inter (isClosed_le ht continuous_const)) : IsCompact S).exists_isMaxOn
      ⟨x, hxs⟩ ((hc.mono fun _ h => h.2.1).sub (by dsimp [B, Q, t]; fun_prop : Continuous B).continuousOn)
  have get z (hz : z ∈ S) : u z - B z ≤ u y - B y := hm hz
  have hby : 0 < u y - B y := lt_of_lt_of_le (by dsimp [B, Q, a]; simp [div_mul_cancel₀ _ hx.ne']; positivity) (get x hxs)
  have hq : 0 ≤ Q y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have yt : 0 < t y := by by_contra! h; linarith [hz y (le_antisymm h h0), low y h0 hr, mul_nonneg he.le hq, mul_nonneg ha.le h0]
  have uy := (hb y yt).2
  have yR : t y < R := by by_contra! h; linarith [low y h0 hr, mul_nonneg he.le hq, congrArg (a * ·) (le_antisymm hr h)]
  have hin j : x j - L < y j ∧ y j < x j + L := by
    have := Finset.single_le_sum (f := fun k => (y k - x k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have : e * L = M + e := by dsimp [L]; field_simp
    have : (y j - x j) ^ 2 ≤ L - 1 := (mul_le_mul_iff_right₀ he).mp (by dsimp [Q] at *; nlinarith [low y h0 hr, mul_nonneg ha.le h0])
    constructor <;> nlinarith [sq_nonneg (y j - x j - 1 / 2), sq_nonneg (y j - x j + 1 / 2)]
  have hn : S ∈ 𝓝 y := inter_mem
    (by filter_upwards [eventually_all.mpr fun j => (continuous_apply j).continuousAt.preimage_mem_nhds (Icc_mem_nhds (hin j).1 (hin j).2)] with z hz
        exact ⟨fun j => (hz j).1, fun j => (hz j).2⟩)
    (ht.continuousAt.preimage_mem_nhds (Icc_mem_nhds yt yR))
  have sh i : ∀ᶠ h in 𝓝 (0 : ℝ), shift y i h ∈ S :=
    ((funext fun _ => by simp [shift] : shift y i 0 = y) ▸ (continuous_pi fun j => by unfold shift; split_ifs <;> fun_prop : Continuous (shift y i)).tendsto 0) hn
  have ev : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i, shift y i h ∈ S ∧ shift y i (-h) ∈ S :=
    eventually_all.mpr fun i => (sh i).and ((by simpa using continuous_neg.tendsto (0 : ℝ) : Tendsto (fun z : ℝ => -z) (𝓝 0) (𝓝 0)).eventually (sh i))
  have lb h : ∑ i, (B (shift y i h) + B (shift y i (-h)) - 2 * B y) = 0 := by
    have q2 i : Q (shift y i h) + Q (shift y i (-h)) - 2 * Q y = 2 * h ^ 2 := by
      dsimp [Q]; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      trans ∑ j : Fin (n + 1), if j = i then 2 * h ^ 2 else 0
      · exact Finset.sum_congr rfl fun j _ => by dsimp [shift]; split_ifs <;> ring
      · simp
    trans ∑ i : Fin (n + 1), (2 * e * h ^ 2 - if Fin.last n = i then 2 * e * d * h ^ 2 else 0)
    · exact Finset.sum_congr rfl fun i _ => by
        have h' k : t (shift y i k) = t y + if Fin.last n = i then k else 0 := rfl
        dsimp [B]; rw [h', h']; split_ifs <;> linarith [congrArg (e * ·) (q2 i)]
    · simp [Finset.sum_sub_distrib, d]; ring
  have hle : ∀ᶠ h in 𝓝[>] (0 : ℝ), diff u y h ≤ 0 := by
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with h hh
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    rw [← lb h]
    exact Finset.sum_le_sum fun i _ => by linarith [get _ (hh i).1, get _ (hh i).2]
  linarith [le_of_tendsto (hp y yt) hle, (hs y yt).1, (hs y yt).2]
