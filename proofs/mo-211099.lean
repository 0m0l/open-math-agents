import OMAStatements.S_mo_211099
import Mathlib

open Filter Topology Set OMA.S_mo_211099

theorem OMA.solution : type_of% @OMA.S_mo_211099.main := by
  intro G X _ _ _ _ _ _ hG hE x y hxy p hp hpxy
  have : CompactSpace (envelopingSemigroup G X) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let u (k : G) : envelopingSemigroup G X := ⟨fun w => k • w, subset_closure ⟨k, rfl⟩⟩
  obtain ⟨W, hW⟩ := @Ultrafilter.exists_le _ _
    (comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 hp))
  have hW := tendsto_pi_nhds.1 (tendsto_iff_comap.2 hW)
  obtain ⟨g, hg⟩ : ∃ g, Tendsto (fun k => u k⁻¹) W (𝓝 g) :=
    ⟨_, (W.map fun k => u k⁻¹).le_nhds_lim⟩
  have hg := tendsto_pi_nhds.1 ((continuous_subtype_val.tendsto g).comp hg)
  have gc : Continuous g.1 := hE _ g.2
  suffices H : ∀ c, g.1 (p c) = c from hxy (by rw [← H x, hpxy, H])
  by_contra! ⟨c, hc⟩
  obtain ⟨φ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (disjoint_singleton.2 hc.symm)
  let F (q : envelopingSemigroup G X × envelopingSemigroup G X) (w : X) : ℝ :=
    φ (g.1 (q.1.1 w)) - φ (q.2.1 w)
  have c1 (w) : Continuous (F · w) := by
    have : Continuous fun e : envelopingSemigroup G X => e.1 w :=
      (continuous_apply w).comp continuous_subtype_val
    exact (φ.continuous.comp (gc.comp (this.comp continuous_fst))).sub
      (φ.continuous.comp (this.comp continuous_snd))
  have c2 (q) : Continuous (F q) := by
    have := hE _ q.1.2
    have := hE _ q.2.2
    fun_prop
  have step : ∀ l : {l : List ((envelopingSemigroup G X × envelopingSemigroup G X) × X) //
      ∃ w, ∀ t ∈ l, 2 / 3 < F t.1 w},
      ∃ t, (∀ s ∈ t :: l.1, 2 / 3 < F s.1 t.2) ∧ ∀ s ∈ l.1, F t.1 s.2 < 1 / 3 := by
    rintro ⟨l, w, hw⟩
    obtain ⟨_, hm, m, rfl⟩ := mem_closure_iff_nhds.1 (hG (p c) w) {v | ∀ t ∈ l, 2 / 3 < F t.1 v}
      ((eventually_all_finite l.finite_toSet).2 fun t ht =>
        (c2 t.1).continuousAt.tendsto.eventually_const_lt (hw t ht))
    have A : ∀ᶠ h in (W : Filter G), ∀ t ∈ l, 2 / 3 < F t.1 (m • h • c) :=
      (eventually_all_finite l.finite_toSet).2 fun t ht =>
        (((c2 t.1).tendsto _).comp ((hW c).const_smul m)).eventually_const_lt (hm t ht)
    have B : ∀ᶠ h in (W : Filter G), ∀ t ∈ l, F (u m⁻¹, u (h⁻¹ * m⁻¹)) t.2 < 1 / 3 :=
      (eventually_all_finite l.finite_toSet).2 fun t ht => by
        have := ((φ.continuous.tendsto _).comp (hg (m⁻¹ • t.2))).eventually_const_lt
          (u := φ (g.1 (m⁻¹ • t.2)) - 1 / 3) (by linarith)
        filter_upwards [this] with h hh
        simp [F, u, mul_smul] at hh ⊢
        linarith
    have C : ∀ᶠ h in (W : Filter G), 2 / 3 < F (u m⁻¹, u (h⁻¹ * m⁻¹)) (m • h • c) := by
      have := (((φ.continuous.comp gc).tendsto _).comp (hW c)).eventually_const_lt
          (u := 2 / 3) (by simp [h1 rfl]; norm_num)
      filter_upwards [this] with h hh
      simpa [F, u, mul_smul, h0 rfl] using hh
    obtain ⟨h, ha, hb, hc⟩ := (A.and (B.and C)).exists
    exact ⟨((u m⁻¹, u (h⁻¹ * m⁻¹)), m • h • c), List.forall_mem_cons.2 ⟨hc, ha⟩, hb⟩
  choose f hf using step
  let L : ℕ → {l : List ((envelopingSemigroup G X × envelopingSemigroup G X) × X) //
      ∃ w, ∀ t ∈ l, 2 / 3 < F t.1 w} :=
    Nat.rec ⟨[], c, by simp⟩ fun _ l => ⟨f l :: l.1, _, (hf l).1⟩
  have hL (i n) (h : i < n) : f (L i) ∈ (L n).1 :=
    Nat.le_induction (.head _) (fun _ _ => .tail _) n h
  obtain ⟨τ, hτ⟩ : ∃ τ, Tendsto (fun n => f (L n)) (hyperfilter ℕ) (𝓝 τ) :=
    ⟨_, ((hyperfilter ℕ).map fun n => f (L n)).le_nhds_lim⟩
  have h2 : 2 / 3 ≤ F τ.1 τ.2 :=
    ge_of_tendsto (((c1 τ.2).tendsto τ.1).comp hτ.fst_nhds) (.of_forall fun n =>
      ge_of_tendsto (((c2 (f (L n)).1).tendsto τ.2).comp hτ.snd_nhds)
        (Nat.hyperfilter_le_atTop ((eventually_gt_atTop n).mono fun i h =>
          ((hf (L i)).1 _ (.tail _ (hL n i h))).le)))
  have h3 : F τ.1 τ.2 ≤ 1 / 3 :=
    le_of_tendsto (((c2 τ.1).tendsto τ.2).comp hτ.snd_nhds) (.of_forall fun i =>
      le_of_tendsto (((c1 (f (L i)).2).tendsto τ.1).comp hτ.fst_nhds)
        (Nat.hyperfilter_le_atTop ((eventually_gt_atTop i).mono fun n h =>
          ((hf (L n)).2 _ (hL i n h)).le)))
  linarith
