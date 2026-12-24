import OMAStatements.S_mo_155580

open OMA.S_mo_155580 Filter
open scoped BigOperators Topology

namespace OMA.P_mo_155580

theorem residual_compare {ι : Type*} [Fintype ι] {D A : Faces ι} {g b : (ι → ℝ)}
    {H : ℝ → ℝ} {q : (ι → ℝ)} (v : Valid D A g b) (m : Monotone H)
    {X Y : (ι → ℝ)} (h : residual D A g b H q X ≤ residual D A g b H q Y) : X ≤ Y := by
  classical
  intro k
  by_contra! hk
  let S := Finset.univ.filter (fun i => Y i < X i)
  let C := Finset.univ.filter (fun j => j ∉ S)
  have memS (i : ι) : i ∈ S ↔ Y i < X i := by simp [S]
  have memC (i : ι) : i ∈ C ↔ i ∉ S := by simp [C]
  let w (i j : ι) := D i j * (X i - Y i) + A i j * (H (X i) - H (Y i))
  let e (i j : ι) := w i j - w j i
  let a (i : ι) := g i * (X i - Y i)
  let c (i : ι) := b i * (H (X i) - H (Y i))
  have wn (i j : ι) (hi : i ∈ S) : 0 ≤ w i j :=
    add_nonneg (mul_nonneg (v.diffusion_nonneg i j) (sub_nonneg.mpr ((memS i).mp hi).le))
      (mul_nonneg (v.transport_nonneg i j) (sub_nonneg.mpr (m ((memS i).mp hi).le)))
  have wp (i j : ι) (hi : i ∈ S) (hd : 0 < D i j) : 0 < w i j :=
    add_pos_of_pos_of_nonneg (mul_pos hd (sub_pos.mpr ((memS i).mp hi)))
      (mul_nonneg (v.transport_nonneg i j) (sub_nonneg.mpr (m ((memS i).mp hi).le)))
  have wc (i j : ι) (hi : i ∈ C) : w i j ≤ 0 := by
    have hx : X i ≤ Y i := le_of_not_gt (fun hp => (memC i).mp hi ((memS i).mpr hp))
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (v.diffusion_nonneg i j) (sub_nonpos.mpr hx))
      (mul_nonpos_of_nonneg_of_nonpos (v.transport_nonneg i j) (sub_nonpos.mpr (m hx)))
  have an (i : ι) (hi : i ∈ S) : 0 ≤ a i :=
    mul_nonneg (v.dirichlet_nonneg i) (sub_nonneg.mpr ((memS i).mp hi).le)
  have cn (i : ι) (hi : i ∈ S) : 0 ≤ c i :=
    mul_nonneg (v.outflow_nonneg i) (sub_nonneg.mpr (m ((memS i).mp hi).le))
  have en (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ C) : 0 ≤ e i j :=
    sub_nonneg.mpr ((wc j i hj).trans (wn i j hi))
  let slack (i : ι) := a i + c i + ∑ j ∈ C, e i j
  have sn (i : ι) (hi : i ∈ S) : 0 ≤ slack i :=
    add_nonneg (add_nonneg (an i hi) (cn i hi)) (Finset.sum_nonneg (en i hi))
  have sp : ∃ i ∈ S, 0 < slack i := by
    rcases v.anchored S ⟨k, (memS k).mpr hk⟩ with ⟨i, hi, hg⟩ | ⟨i, hi, j, hj, hd⟩
    · exact ⟨i, hi, add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos hg (sub_pos.mpr ((memS i).mp hi))) (cn i hi))
        (Finset.sum_nonneg (en i hi))⟩
    · have hj' := (memC j).mpr hj
      have ep : 0 < e i j := sub_pos.mpr ((wc j i hj').trans_lt (wp i j hi hd))
      exact ⟨i, hi, add_pos_of_nonneg_of_pos (add_nonneg (an i hi) (cn i hi))
        (ep.trans_le (Finset.single_le_sum (en i hi) hj'))⟩
  have diff (i : ι) : residual D A g b H q X i - residual D A g b H q Y i =
      slack i + ∑ j ∈ S, e i j := by
    have split := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S) (e i)
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at split
    change (∑ j ∈ S, e i j) + (∑ j ∈ C, e i j) = ∑ j, e i j at split
    unfold slack
    rw [add_assoc, add_comm (∑ j ∈ C, e i j), split]
    have sym (j : ι) : D j i = D i j := v.diffusion_symm j i
    simp only [OMA.S_mo_155580.residual, diagonal, incoming, a, c, e, w, sym, add_mul, mul_sub,
      Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have cancel : (∑ i ∈ S, ∑ j ∈ S, e i j) = 0 := by
    simp only [e, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr Finset.sum_comm
  have total := Finset.sum_le_sum (fun i (_ : i ∈ S) => sub_nonpos.mpr (h i))
  simp only [diff, Finset.sum_add_distrib, cancel, add_zero, Finset.sum_const_zero] at total
  have positive := Finset.sum_lt_sum (f := fun _ => 0) sn sp
  simp only [Finset.sum_const_zero] at positive
  exact (not_lt_of_ge total) positive

theorem onto {H : ℝ → ℝ} (hc : Continuous H) (hm : Monotone H) {a c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ c) (y : ℝ) : ∃ x : ℝ, a * x + c * H x = y := by
  let t := (|y - c * H 0| + 1) / a
  have ht : 0 ≤ t := div_nonneg (by positivity) ha.le
  have he : a * t = |y - c * H 0| + 1 := by
    dsimp [t]
    rw [mul_div_cancel₀ _ ha.ne']
  have hlo := mul_le_mul_of_nonneg_left (hm (show -t ≤ 0 by linarith)) hb
  have hhi := mul_le_mul_of_nonneg_left (hm ht) hb
  have hf : Continuous (fun x : ℝ => a * x + c * H x) :=
    (continuous_const.mul continuous_id).add (continuous_const.mul hc)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -t ≤ t by linarith) hf.continuousOn
    (show y ∈ Set.Icc (a * -t + c * H (-t)) (a * t + c * H t) from
      ⟨by rw [mul_neg, he]; linarith [neg_abs_le (y - c * H 0)],
       by rw [he]; linarith [le_abs_self (y - c * H 0)]⟩)
  exact ⟨x, hx⟩

end OMA.P_mo_155580

open OMA.P_mo_155580

theorem OMA.solution : type_of% @OMA.S_mo_155580.main := by
  classical
  intro ι _ D A g b H q v hc hm
  have comp : ∀ X Y, residual D A g b H q X ≤ residual D A g b H q Y → X ≤ Y :=
    fun _ _ => residual_compare v hm
  refine ⟨comp, ?_⟩
  have ha (i : ι) : 0 < g i + ∑ j, D i j := by
    have hs : 0 ≤ ∑ j, D i j := Finset.sum_nonneg fun j _ => v.diffusion_nonneg i j
    rcases v.anchored {i} (by simp) with ⟨k, hk, hg⟩ | ⟨k, hk, j, _, hd⟩
    · rw [Finset.mem_singleton.mp hk] at hg
      exact add_pos_of_pos_of_nonneg hg hs
    · rw [Finset.mem_singleton.mp hk] at hd
      exact add_pos_of_nonneg_of_pos (v.dirichlet_nonneg i)
        (hd.trans_le (Finset.single_le_sum (fun j _ => v.diffusion_nonneg i j) (Finset.mem_univ j)))
  have hb (i : ι) : 0 ≤ b i + ∑ j, A i j :=
    add_nonneg (v.outflow_nonneg i) (Finset.sum_nonneg fun j _ => v.transport_nonneg i j)
  have strict (i : ι) : StrictMono (diagonal D A g b H i) := by
    intro x y hxy
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (ha i))
      (mul_le_mul_of_nonneg_left (hm hxy.le) (hb i))
  choose u hu using fun T i => onto hc hm (ha i) (hb i) (incoming D A H q T i)
  have step : IsStep D A g b H q u := hu
  have mu : Monotone u := by
    intro X Y h i
    apply (strict i).le_iff_le.mp
    rw [step X i, step Y i]
    unfold incoming
    exact add_le_add_right (Finset.sum_le_sum fun j _ =>
      add_le_add (mul_le_mul_of_nonneg_left (h j) (v.diffusion_nonneg i j))
        (mul_le_mul_of_nonneg_left (hm (h j)) (v.transport_nonneg j i))) _
  refine ⟨u, step, mu, ?_⟩
  intro L U hL hU
  have lu : L ≤ U := comp _ _ (hL.trans hU)
  have lower (i : ι) : L i ≤ u L i := by
    apply (strict i).le_iff_le.mp
    rw [step L i]
    exact sub_nonpos.mp (hL i)
  have upper (i : ι) : u U i ≤ U i := by
    apply (strict i).le_iff_le.mp
    rw [step U i]
    exact sub_nonneg.mp (hU i)
  have inc : Monotone (fun k : ℕ => (u^[k]) L) :=
    monotone_nat_of_le_succ fun k => by rw [Function.iterate_succ_apply]; exact (mu.iterate k) lower
  have dec : Antitone (fun k : ℕ => (u^[k]) U) :=
    antitone_nat_of_succ_le fun k => by rw [Function.iterate_succ_apply]; exact (mu.iterate k) upper
  have br (k : ℕ) : (u^[k]) L ≤ (u^[k]) U := (mu.iterate k) lu
  let P : (ι → ℝ) := fun i => ⨆ k : ℕ, (u^[k]) L i
  let Q : (ι → ℝ) := fun i => ⨅ k : ℕ, (u^[k]) U i
  have lp : Tendsto (fun k : ℕ => (u^[k]) L) atTop (𝓝 P) :=
    tendsto_pi_nhds.mpr fun i => tendsto_atTop_ciSup (fun _ _ h => inc h i)
      ⟨U i, by rintro _ ⟨k, rfl⟩; exact (br k i).trans (dec (Nat.zero_le k) i)⟩
  have uq : Tendsto (fun k : ℕ => (u^[k]) U) atTop (𝓝 Q) :=
    tendsto_pi_nhds.mpr fun i => tendsto_atTop_ciInf (fun _ _ h => dec h i)
      ⟨L i, by rintro _ ⟨k, rfl⟩; exact (inc (Nat.zero_le k) i).trans (br k i)⟩
  have solve (Z T : (ι → ℝ)) (lim : Tendsto (fun k : ℕ => (u^[k]) Z) atTop (𝓝 T)) :
      residual D A g b H q T = 0 := by
    funext i
    have cd : Continuous (diagonal D A g b H i) := by unfold diagonal; fun_prop
    have ci : Continuous (fun X => incoming D A H q X i) := by
      unfold incoming
      exact continuous_const.add (continuous_finsetSum _ fun j _ =>
        (continuous_const.mul (continuous_apply j)).add
          (continuous_const.mul (hc.comp (continuous_apply j))))
    have shift := lim.comp (tendsto_add_atTop_nat 1)
    have dlim := cd.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp shift) i)
    have ilim := ci.continuousAt.tendsto.comp lim
    simp only [Function.comp_def, Function.iterate_succ_apply'] at dlim ilim
    rw [show (fun k : ℕ => diagonal D A g b H i (u ((u^[k]) Z) i)) =
        (fun k : ℕ => incoming D A H q ((u^[k]) Z) i) from funext fun k => step _ _] at dlim
    exact sub_eq_zero.mpr (tendsto_nhds_unique dlim ilim)
  have hp := solve L P lp
  have uniq (Y : (ι → ℝ)) (hy : residual D A g b H q Y = 0) : Y = P := by
    rw [← hp] at hy
    exact le_antisymm (comp _ _ hy.le) (comp _ _ hy.ge)
  have eq := uniq Q (solve U Q uq)
  rw [eq] at uq
  refine ⟨P, hp, uniq, ?_, lp, uq⟩
  intro k
  exact ⟨fun i => ge_of_tendsto (tendsto_pi_nhds.mp lp i)
    ((eventually_ge_atTop k).mono fun j hj => inc hj i),
    fun i => le_of_tendsto (tendsto_pi_nhds.mp uq i)
      ((eventually_ge_atTop k).mono fun j hj => dec hj i)⟩
