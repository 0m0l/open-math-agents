import OMAStatements.S_mo_324203

/-!
# Reduce power-tower convergence to empirical distribution estimates

The sample bounds and the order-statistic bridge below reduce the canonical graph convergence to
convergence of empirical cumulative probabilities on a dense set and positive limiting mass in
every interior interval. The latter condition gives strict separation of limiting probabilities
at any two interior cuts. Each interpolated ordinate is then trapped by the count comparisons.

A route to the two hypotheses is to normalize towers as unlabelled rooted trees and use the
largest-child path. Otter's rooted-tree asymptotic gives positive limiting probabilities of each
fixed prefix of side forests. The weak convergence problem is then a contraction estimate along
that path. The interval mass problem requires constructing prefixes whose integral profiles fall
in a prescribed interval.

Credit: @parton69 with Codex (gpt-6.2-sol). Canonical statement: @journeyseeker29-dotcom.
Source problem: Vladimir Reshetnikov, https://mathoverflow.net/questions/324203.
Enumerative input for the proposed next steps: Richard Otter, https://doi.org/10.2307/1969046.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.R_mo_324203_R1

open OMA.S_mo_324203

/-- The empirical cumulative probabilities converge on a dense set of cuts, and the number of
samples tends to infinity. -/
def H1 : Prop :=
  Tendsto (fun n => (sortedIntegrals n).length) atTop atTop ∧
  ∃ D : Set ℝ, Dense D ∧ ∃ cdf : ℝ → ℝ, ∀ u ∈ D,
    Tendsto (fun n => (((sortedIntegrals n).countP (fun x => decide (x ≤ u))) : ℝ) /
      (sortedIntegrals n).length) atTop (𝓝 (cdf u))

/-- Every nonempty open subinterval of the possible integral range retains positive empirical mass.
The difference of the two cumulative counts counts the interval open on the left. -/
def H2 : Prop :=
  ∀ a b : ℝ, 1/2 < a → a < b → b < 1 → ∃ δ > 0, ∀ᶠ n in atTop,
    δ ≤ (((sortedIntegrals n).countP (fun x => decide (x ≤ b))) : ℝ) / (sortedIntegrals n).length -
      (((sortedIntegrals n).countP (fun x => decide (x ≤ a))) : ℝ) / (sortedIntegrals n).length

theorem ordered_integrals (n : ℕ) : (sortedIntegrals n).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

private theorem rank_le_cut {l : List ℝ} (ordered : l.Pairwise (· ≤ ·))
    {u : ℝ} {i : ℕ} (hi : i < l.length) :
    l[i] ≤ u ↔ i < l.countP (fun x => decide (x ≤ u)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨front, ordered⟩ := List.pairwise_cons.mp ordered
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      constructor
      · intro h
        exact List.countP_pos_iff.mpr ⟨a, List.mem_cons_self, decide_eq_true h⟩
      · contrapose!
        intro h
        rw [List.countP_cons_of_neg (by simp [not_le.mpr h]), List.countP_eq_zero.mpr]
        intro x hx
        simpa using not_le.mpr (h.trans_le (front x hx))
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have hr := ih ordered hi'
      simp only [List.getElem_cons_succ]
      by_cases h : a ≤ u
      · rw [List.countP_cons_of_pos (p := fun x => decide (x ≤ u)) (decide_eq_true h)]
        exact hr.trans (by omega)
      · rw [List.countP_cons_of_neg (by simp [h])]
        have hnone : l.countP (fun x => decide (x ≤ u)) = 0 :=
          List.countP_eq_zero.mpr fun x hx => by
            simpa using not_le.mpr ((lt_of_not_ge h).trans_le (front x hx))
        rw [hnone] at hr ⊢
        simp_all

private theorem tower_value_bounds (t : Tower) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    x ≤ t.eval x ∧ t.eval x ≤ 1 := by
  induction t with
  | var => exact ⟨le_rfl, hx.2⟩
  | pow a b ha hb =>
    change x ≤ a.eval x ^ b.eval x ∧ a.eval x ^ b.eval x ≤ 1
    have apos := hx.1.trans_le ha.1
    have bpos := hx.1.trans_le hb.1
    constructor
    · apply ha.1.trans
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge apos ha.2 hb.2
    · simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge apos ha.2 bpos.le

private theorem eval_continuous (t : Tower) : ContinuousOn t.eval (Ioc (0 : ℝ) 1) := by
  induction t with
  | var => exact continuous_id.continuousOn
  | pow a b ha hb =>
    exact ha.rpow hb fun x hx => Or.inl (hx.1.trans_le (tower_value_bounds a hx).1).ne'

private theorem sample_bounds {n : ℕ} {u : ℝ} (hu : u ∈ sortedIntegrals n) :
    1/2 ≤ u ∧ u ≤ 1 := by
  classical
  simp only [sortedIntegrals, Multiset.mem_sort, Multiset.mem_map, Finset.mem_val] at hu
  obtain ⟨f, hf, rfl⟩ := hu
  have hf' : f ∈ S n := by
    unfold SFinset at hf
    split at hf
    · simpa only [Set.Finite.mem_toFinset] using hf
    · simp at hf
  obtain ⟨t, _, rfl⟩ := hf'
  have heq : integral01 (fun x : Dom => t.eval x) = ∫ x in Ioc (0 : ℝ) 1, t.eval x := by
    unfold integral01
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp [hx]
  rw [heq]
  have aeBounds : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), x ≤ t.eval x ∧ t.eval x ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with x hx
    exact tower_value_bounds t hx
  have hvar : IntegrableOn (fun x : ℝ => x) (Ioc 0 1) :=
    (continuous_id.intervalIntegrable (μ := volume) 0 1).1
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hint : IntegrableOn t.eval (Ioc (0 : ℝ) 1) := by
    apply hone.mono' ((eval_continuous t).aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [aeBounds, ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc]
      with x hb hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hx.1.le.trans hb.1)] using hb.2
  have hlow : (∫ x : ℝ in Ioc (0 : ℝ) 1, x) = 1/2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have hupp : (∫ _ : ℝ in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
  constructor
  · calc
      1/2 = (∫ x : ℝ in Ioc (0 : ℝ) 1, x) := hlow.symm
      _ ≤ _ := integral_mono_ae hvar hint (aeBounds.mono fun _ h => h.1)
  · calc
      _ ≤ (∫ _ : ℝ in Ioc (0 : ℝ) 1, (1 : ℝ)) :=
        integral_mono_ae hint hone (aeBounds.mono fun _ h => h.2)
      _ = 1 := hupp

private theorem graph_between_ranks {n : ℕ} {s : ℝ} (hn : 1 < (sortedIntegrals n).length)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    let L := sortedIntegrals n
    let i := ⌊s * ((L.length : ℝ) - 1)⌋₊
    i + 1 < L.length ∧ L.getD i 0 ≤ graph n s ∧ graph n s ≤ L.getD (i + 1) 0 := by
  dsimp only
  let L := sortedIntegrals n
  let p := s * ((L.length : ℝ) - 1)
  let i := ⌊p⌋₊
  have len : 1 < L.length := hn
  have lenR : 1 < (L.length : ℝ) := by exact_mod_cast len
  have hp0 : 0 ≤ p := mul_nonneg hs.1.le (sub_nonneg.mpr lenR.le)
  have hpos : p < (L.length : ℝ) - 1 := by
    exact mul_lt_of_lt_one_left (sub_pos.mpr lenR) hs.2
  have hcast : ((L.length - 1 : ℕ) : ℝ) = (L.length : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L.length), Nat.cast_one]
  have hi : i < L.length - 1 := (Nat.floor_lt hp0).mpr (hcast ▸ hpos)
  have hi' : i + 1 < L.length := by omega
  have hi0 : i < L.length := by omega
  have ht0 : 0 ≤ p - (i : ℝ) := sub_nonneg.mpr (Nat.floor_le hp0)
  have ht1 : p - (i : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one p]
  have hmono : L.getD i 0 ≤ L.getD (i + 1) 0 := by
    rw [List.getD_eq_getElem _ _ hi0, List.getD_eq_getElem _ _ hi']
    exact List.pairwise_iff_getElem.mp (ordered_integrals n) _ _ _ _ (by omega)
  have hg : graph n s =
      L.getD i 0 + (p - (i : ℝ)) * (L.getD (i + 1) 0 - L.getD i 0) := by
    unfold graph
    rw [if_neg (not_le_of_gt hn)]
    change L.getD i 0 + (p - (i : ℝ)) * (L.getD (i + 1) (L.getD i 0) - L.getD i 0) = _
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ 0 hi']
  change i + 1 < L.length ∧ L.getD i 0 ≤ graph n s ∧ graph n s ≤ L.getD (i + 1) 0
  rw [hg]
  refine ⟨hi', ?_, ?_⟩
  · linarith [mul_nonneg ht0 (sub_nonneg.mpr hmono)]
  · linarith [mul_le_of_le_one_left (sub_nonneg.mpr hmono) ht1]

private theorem graph_brackets {n : ℕ} {s u δ : ℝ}
    (hn : 1 < (sortedIntegrals n).length) (hs : s ∈ Ioo (0 : ℝ) 1)
    (large : 2 ≤ δ * (sortedIntegrals n).length) :
    let L := sortedIntegrals n
    let fraction := (((L.countP (fun x => decide (x ≤ u))) : ℝ) / L.length)
    (fraction < s - δ → u < graph n s) ∧ (s + δ < fraction → graph n s ≤ u) := by
  dsimp only
  let L := sortedIntegrals n
  let p := s * ((L.length : ℝ) - 1)
  let i := ⌊p⌋₊
  let c := L.countP (fun x => decide (x ≤ u))
  have len : 1 < L.length := hn
  have lenR : 1 < (L.length : ℝ) := by exact_mod_cast len
  have hp0 : 0 ≤ p := mul_nonneg hs.1.le (sub_nonneg.mpr lenR.le)
  have lower : (i : ℝ) ≤ p := Nat.floor_le hp0
  have upper : p < (i : ℝ) + 1 := Nat.lt_floor_add_one p
  have ⟨hi', below, above⟩ := graph_between_ranks hn hs
  change i + 1 < L.length at hi'
  have hi : i < L.length := by omega
  change L.getD i 0 ≤ graph n s at below
  change graph n s ≤ L.getD (i + 1) 0 at above
  rw [List.getD_eq_getElem _ _ hi] at below
  rw [List.getD_eq_getElem _ _ hi'] at above
  change ((c : ℝ) / L.length < s - δ → u < graph n s) ∧
    (s + δ < (c : ℝ) / L.length → graph n s ≤ u)
  constructor
  · intro hm
    have hc := (div_lt_iff₀ (lt_trans zero_lt_one lenR)).mp hm
    have hci : c ≤ i := by
      have hreal : (c : ℝ) ≤ i := by
        dsimp [p] at upper
        change 2 ≤ δ * (L.length : ℝ) at large
        nlinarith [hs.2]
      exact_mod_cast hreal
    exact (lt_of_not_ge (fun h => (not_lt_of_ge hci) ((rank_le_cut (ordered_integrals n) hi).mp h))).trans_le below
  · intro hm
    have hc := (lt_div_iff₀ (lt_trans zero_lt_one lenR)).mp hm
    have hci : i + 1 < c := by
      have hreal : (i : ℝ) + 1 < c := by
        dsimp [p] at lower
        change 2 ≤ δ * (L.length : ℝ) at large
        nlinarith [hs.1]
      exact_mod_cast hreal
    exact above.trans ((rank_le_cut (ordered_integrals n) hi').mpr hci)

private theorem graph_edges (n : ℕ) :
    graph n 0 = (sortedIntegrals n).getD 0 0 ∧
      graph n 1 = (sortedIntegrals n).getD ((sortedIntegrals n).length - 1) 0 := by
  constructor
  · simp [graph]
  · unfold graph
    dsimp only
    split
    · have h : (sortedIntegrals n).length - 1 = 0 := by omega
      rw [h]
    · rename_i h
      have hl : 1 ≤ (sortedIntegrals n).length := by omega
      have hc : ((sortedIntegrals n).length - 1 : ℝ) = ((sortedIntegrals n).length - 1 : ℕ) := by
        rw [Nat.cast_sub hl, Nat.cast_one]
      rw [one_mul, hc, Nat.floor_natCast, sub_self, zero_mul, add_zero]

private theorem rank_bounds {n i : ℕ} (hi : i < (sortedIntegrals n).length) :
    1/2 ≤ (sortedIntegrals n).getD i 0 ∧ (sortedIntegrals n).getD i 0 ≤ 1 := by
  rw [List.getD_eq_getElem _ _ hi]
  exact sample_bounds (List.getElem_mem hi)

private theorem eventually_long (big : Tendsto (fun n => (sortedIntegrals n).length) atTop atTop) :
    ∀ᶠ n in atTop, 1 < (sortedIntegrals n).length :=
  big.eventually (eventually_gt_atTop 1)

private theorem endpoint_limits (big : Tendsto (fun n => (sortedIntegrals n).length) atTop atTop)
    (spread : H2) : Tendsto (fun n => graph n 0) atTop (𝓝 (1/2)) ∧
      Tendsto (fun n => graph n 1) atTop (𝓝 1) := by
  have long := eventually_long big
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [long] with n hn
      rw [(graph_edges n).1]
      exact ha.trans_le (rank_bounds (by omega : 0 < (sortedIntegrals n).length)).1
    · intro b hb
      obtain ⟨v, hv, vb⟩ := exists_between (lt_min hb (by norm_num : (1/2 : ℝ) < 1))
      obtain ⟨u, hu, uv⟩ := exists_between hv
      obtain ⟨δ, pos, mass⟩ := spread u v hu uv (vb.trans_le (min_le_right b 1))
      filter_upwards [long, mass] with n hn hm
      let L := sortedIntegrals n
      have hc : 0 < L.countP (fun x => decide (x ≤ v)) := by
        by_contra! h
        have hz : L.countP (fun x => decide (x ≤ v)) = 0 := by omega
        change δ ≤ ((L.countP (fun x => decide (x ≤ v))) : ℝ) / L.length -
          ((L.countP (fun x => decide (x ≤ u))) : ℝ) / L.length at hm
        rw [hz, Nat.cast_zero, zero_div] at hm
        have nonneg : 0 ≤ ((L.countP (fun x => decide (x ≤ u))) : ℝ) / L.length := by positivity
        linarith
      have h0 : 0 < L.length := by change 1 < L.length at hn; omega
      rw [(graph_edges n).1, List.getD_eq_getElem _ _ h0]
      exact ((rank_le_cut (ordered_integrals n) h0).mpr hc).trans_lt (vb.trans_le (min_le_left b 1))
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨u, au, u1⟩ := exists_between (max_lt ha (by norm_num : (1/2 : ℝ) < 1))
      obtain ⟨v, uv, v1⟩ := exists_between u1
      obtain ⟨δ, pos, mass⟩ := spread u v ((le_max_right a _).trans_lt au) uv v1
      filter_upwards [long, mass] with n hn hm
      let L := sortedIntegrals n
      have last : L.length - 1 < L.length := by change 1 < L.length at hn; omega
      have len : 0 < (L.length : ℝ) := by exact_mod_cast (show 0 < L.length by omega)
      have hc : L.countP (fun x => decide (x ≤ u)) < L.length := by
        by_contra! h
        have hz : L.countP (fun x => decide (x ≤ u)) = L.length :=
          le_antisymm List.countP_le_length h
        change δ ≤ ((L.countP (fun x => decide (x ≤ v))) : ℝ) / L.length -
          ((L.countP (fun x => decide (x ≤ u))) : ℝ) / L.length at hm
        rw [hz, div_self len.ne'] at hm
        have hle : ((L.countP (fun x => decide (x ≤ v))) : ℝ) / L.length ≤ 1 :=
          (div_le_one len).mpr (by exact_mod_cast (List.countP_le_length (l := L) (p := fun x => decide (x ≤ v))))
        linarith
      rw [(graph_edges n).2, List.getD_eq_getElem _ _ last]
      refine ((le_max_left a _).trans_lt au).trans (lt_of_not_ge ?_)
      intro h
      have contradicts := (rank_le_cut (ordered_integrals n) last).mp h
      change L.length - 1 < L.countP (fun x => decide (x ≤ u)) at contradicts
      omega
    · intro b hb
      filter_upwards [long] with n hn
      rw [(graph_edges n).2]
      exact (rank_bounds (by omega : (sortedIntegrals n).length - 1 < (sortedIntegrals n).length)).2.trans_lt hb

private theorem interior_limits (convergence : H1) (spread : H2)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ∃ l : ℝ, Tendsto (fun n => graph n s) atTop (𝓝 l) := by
  obtain ⟨big, D, dense, cdf, hcdf⟩ := convergence
  let C := fun (n : ℕ) (u : ℝ) => (((sortedIntegrals n).countP (fun x => decide (x ≤ u))) : ℝ) /
    (sortedIntegrals n).length
  have law (u : ℝ) (hu : u ∈ D) : Tendsto (fun n => C n u) atTop (𝓝 (cdf u)) := hcdf u hu
  have long := eventually_long big
  have bounded : ∀ᶠ n in atTop, 1/2 ≤ graph n s ∧ graph n s ≤ 1 := by
    filter_upwards [long] with n hn
    obtain ⟨hi, hlow, hupp⟩ := graph_between_ranks hn hs
    exact ⟨(rank_bounds (by omega)).1.trans hlow, hupp.trans (rank_bounds hi).2⟩
  have bigR : Tendsto (fun n => ((sortedIntegrals n).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp big
  have enough (δ : ℝ) (pos : 0 < δ) : ∀ᶠ n in atTop, 2 ≤ δ * (sortedIntegrals n).length := by
    have hl := bigR.eventually (eventually_ge_atTop (2 / δ))
    filter_upwards [hl] with n hn
    simpa [mul_comm] using (div_le_iff₀ pos).mp hn
  refine tendsto_of_no_upcrossings dense ?_ ⟨1, bounded.mono fun _ h => h.2⟩
    ⟨1/2, bounded.mono fun _ h => h.1⟩
  intro u hu v hv uv both
  obtain ⟨someBelow, someAbove⟩ := both
  have uband : 1/2 < u := by
    obtain ⟨n, below, bound⟩ := (someBelow.and_eventually bounded).exists
    exact bound.1.trans_lt below
  have vband : v < 1 := by
    obtain ⟨n, above, bound⟩ := (someAbove.and_eventually bounded).exists
    exact above.trans_le bound.2
  have ulimit : s ≤ cdf u := by
    by_contra! h
    let δ := (s - cdf u) / 2
    have pos : 0 < δ := by dsimp [δ]; linarith
    have hcut : cdf u < s - δ := by dsimp [δ]; linarith
    have ev := (law u hu).eventually_lt_const hcut
    have after : ∀ᶠ n in atTop, u < graph n s := by
      filter_upwards [long, enough δ pos, ev] with n hn hlarge he
      exact (graph_brackets hn hs hlarge).1 he
    obtain ⟨_, a, b⟩ := (someBelow.and_eventually after).exists
    exact (lt_asymm a b)
  have vlimit : cdf v ≤ s := by
    by_contra! h
    let δ := (cdf v - s) / 2
    have pos : 0 < δ := by dsimp [δ]; linarith
    have hcut : s + δ < cdf v := by dsimp [δ]; linarith
    have ev := (law v hv).eventually_const_lt hcut
    have after : ∀ᶠ n in atTop, graph n s ≤ v := by
      filter_upwards [long, enough δ pos, ev] with n hn hlarge he
      exact (graph_brackets hn hs hlarge).2 he
    obtain ⟨_, a, b⟩ := (someAbove.and_eventually after).exists
    exact (not_lt_of_ge b a)
  obtain ⟨δ, pos, mass⟩ := spread u v uband uv vband
  have separated : δ ≤ cdf v - cdf u :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ((law v hv).sub (law u hu)) mass
  linarith

/-- Weak limiting cut probabilities and positive mass in every interior interval force convergence
of the canonical polygonal graphs. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_324203.main := by
  intro convergence spread
  classical
  have ends := endpoint_limits convergence.1 spread
  have pointwise (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ l : ℝ, Tendsto (fun n => graph n s) atTop (𝓝 l) := by
    rcases eq_or_lt_of_le hs.1 with h₀ | h₀
    · subst s
      exact ⟨1/2, ends.1⟩
    rcases eq_or_lt_of_le hs.2 with h₁ | h₁
    · subst s
      exact ⟨1, ends.2⟩
    exact interior_limits convergence spread ⟨h₀, h₁⟩
  exact ⟨fun s => if hs : s ∈ Icc (0 : ℝ) 1 then (pointwise s hs).choose else 0,
    fun s hs => by simpa only [dif_pos hs] using (pointwise s hs).choose_spec⟩

end OMA.R_mo_324203_R1
