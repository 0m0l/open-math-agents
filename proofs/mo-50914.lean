import OMAStatements.S_mo_50914

namespace OMA.Mo50914

open OMA.S_mo_50914 Set Metric Filter InnerProductSpace
open scoped Topology ENNReal

private noncomputable def envelope {E : Type*} [MetricSpace E] (V : Set E) (f : E → EReal) (x : E) :
    EReal :=
  ⨅ r : {r : ℝ // 0 < r}, ⨆ y : ↑(V ∩ ball x (r : ℝ)), f y

private theorem envelope_le_of_eventually {E : Type*} [MetricSpace E]
    {V : Set E} {f : E → EReal} {x : E} {a : EReal}
    (h : ∀ᶠ y in 𝓝 x, y ∈ V → f y ≤ a) : envelope V f x ≤ a := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 h
  let ρ : {r : ℝ // 0 < r} := ⟨r, hr⟩
  apply (iInf_le _ ρ).trans
  exact iSup_le fun y => hb (mem_ball.mp y.2.2) y.2.1

private theorem envelope_usc {E : Type*} [MetricSpace E] (V : Set E) (f : E → EReal) :
    UpperSemicontinuous (envelope V f) := by
  rw [upperSemicontinuous_iff]
  intro x a ha
  obtain ⟨r, hsup⟩ := iInf_lt_iff.mp ha
  filter_upwards [ball_mem_nhds x (half_pos r.2)] with y hy
  apply lt_of_le_of_lt _ hsup
  apply (iInf_le _ ⟨r / 2, half_pos r.2⟩).trans
  apply iSup_le
  intro z
  have hz := z.2.2
  rw [mem_ball] at hz hy
  have hz' : (z : E) ∈ ball x (r : ℝ) := by
    rw [mem_ball]
    exact (dist_triangle _ y _).trans_lt (by linarith)
  exact le_iSup (fun z : ↑(V ∩ ball x (r : ℝ)) => f z) ⟨z, z.2.1, hz'⟩

private theorem envelope_eq {E : Type*} [MetricSpace E]
    {V : Set E} {f : E → EReal} (hf : UpperSemicontinuousOn f V) :
    EqOn (envelope V f) f V := by
  intro x hx
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨a, hfa, hag⟩ := exists_between h
    have ha := upperSemicontinuousWithinAt_iff.mp (hf x hx) a hfa
    rw [eventually_nhdsWithin_iff] at ha
    exact hag.not_ge (envelope_le_of_eventually (ha.mono fun y hy hyV => (hy hyV).le))
  · exact le_iInf fun r =>
      le_iSup (fun y : ↑(V ∩ ball x (r : ℝ)) => f y) ⟨x, hx, mem_ball_self r.2⟩

private theorem finrank_complex_pi (n : ℕ) : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, Nat.mul_comm]

private theorem good_directions {n : ℕ} {A : Set (Fin (n + 1) → ℂ)}
    (hA : dimH A < ((2 * n : ℕ) : ℝ≥0∞))
    (x v : Fin (n + 1) → ℂ) (hv : v ≠ 0) {O : Set (Fin (n + 1) → ℂ)}
    (hO : IsOpen O) (hvO : v ∈ O) :
    ∃ w ∈ O, w ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → x + z • w ∉ A := by
  classical
  have heval : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := heval
  let D : Set (Fin (n + 1) → ℂ) := {y | y i - x i ≠ 0}
  have hD : IsOpen D := isOpen_ne_fun (by fun_prop) continuous_const
  let slope (y : Fin (n + 1) → ℂ) (j : Fin n) :=
    v i * ((y (i.succAbove j) - x (i.succAbove j)) / (y i - x i))
  have hSlope : ContDiffOn ℂ 1 slope D := by
    apply contDiffOn_pi.2
    intro j
    apply contDiffOn_const.mul
    apply ContDiffOn.div
    · exact (contDiff_apply ℂ ℂ _).contDiffOn.sub contDiffOn_const
    · exact (contDiff_apply ℂ ℂ _).contDiffOn.sub contDiffOn_const
    · exact fun _ h => h
  have hthin : dimH (A ∩ D) < Module.finrank ℝ (Fin n → ℂ) := by
    rw [finrank_complex_pi]
    exact (dimH_mono inter_subset_left).trans_lt hA
  have hd : Dense (slope '' (A ∩ D))ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    apply lt_of_le_of_lt _ hthin
    apply dimH_image_le_of_locally_lipschitzOn
    intro y hy
    obtain ⟨C, t, hty, ht⟩ := ((hSlope y hy.2).contDiffAt (hD.mem_nhds hy.2)).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds hty, ht⟩
  let direction (b : Fin n → ℂ) : Fin (n + 1) → ℂ := i.insertNth (v i) b
  have hc : Continuous direction := by
    apply continuous_pi
    intro j
    induction j using Fin.succAboveCases i with
    | x => simpa [direction] using (continuous_const : Continuous (fun _ : Fin n → ℂ => v i))
    | p j => simpa [direction] using (continuous_apply j : Continuous (fun b : Fin n → ℂ => b j))
  have hfixed : direction (fun j => v (i.succAbove j)) = v :=
    Fin.insertNth_self_removeNth _ _
  obtain ⟨b, hbO, hb⟩ := hd.inter_open_nonempty _ (hO.preimage hc) ⟨_, show direction (fun j => v (i.succAbove j)) ∈ O by rw [hfixed]; exact hvO⟩
  refine ⟨direction b, hbO, ?_, ?_⟩
  · intro hz
    exact hi (by simpa [direction] using congrFun hz i)
  · intro z hz hmem
    have hden : ((x + z • direction b) i - x i) = z * v i := by simp [direction]
    have hyD : x + z • direction b ∈ D := by
      show (x + z • direction b) i - x i ≠ 0
      rw [hden]
      exact mul_ne_zero hz hi
    apply (show b ∉ slope '' (A ∩ D) from hb)
    refine ⟨_, ⟨hmem, hyD⟩, funext fun j => ?_⟩
    change v i * (((x + z • direction b) (i.succAbove j) - x (i.succAbove j)) /
      ((x + z • direction b) i - x i)) = b j
    rw [hden]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
      direction, Fin.insertNth_apply_succAbove]
    field_simp


private theorem disk_near {n : ℕ} {K : Set ℂ} (hK : IsCompact K)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {x v : Fin n → ℂ}
    (hxv : MapsTo (fun z : ℂ => x + z • v) K U) :
    ∀ᶠ p : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 (x, v),
      MapsTo (fun z : ℂ => p.1 + z • p.2) K U := by
  apply hK.eventually_forall_of_forall_eventually
  intro z hz
  have hc : Continuous (fun q : ((Fin n → ℂ) × (Fin n → ℂ)) × ℂ =>
      q.1.1 + q.2 • q.1.2) := by fun_prop
  exact hc.continuousAt (hU.mem_nhds (hxv hz))

private theorem compare_near {n : ℕ} {U A : Set (Fin (n + 1) → ℂ)}
    {f : (Fin (n + 1) → ℂ) → EReal}
    (hU : IsOpen U) (hA : dimH A < ((2 * n : ℕ) : ℝ≥0∞))
    (hf : PlurisubharmonicOn f (U \ A))
    {x v : Fin (n + 1) → ℂ} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (hd : MapsTo (fun z : ℂ => x + z • v) (closedBall 0 r) U) (h : ℂ → ℝ)
    (hh : HarmonicContOnCl h (ball 0 r))
    (hb : ∀ᶠ p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) in 𝓝 (x, v),
      ∀ z ∈ sphere (0 : ℂ) r, p.1 + z • p.2 ∈ U \ A →
        f (p.1 + z • p.2) ≤ (h z : EReal)) :
    envelope (U \ A) f x ≤ (h 0 : EReal) := by
  have ht : ∀ᶠ p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) in 𝓝 (x, v),
      MapsTo (fun z : ℂ => p.1 + z • p.2) (closedBall 0 r) U ∧
      ∀ z ∈ sphere (0 : ℂ) r, p.1 + z • p.2 ∈ U \ A →
        f (p.1 + z • p.2) ≤ (h z : EReal) :=
    (disk_near (isCompact_closedBall _ _) hU hd).and hb
  obtain ⟨s, t, hs, hxs, ht, hvt, hst⟩ := mem_nhds_prod_iff'.mp ht
  apply envelope_le_of_eventually
  filter_upwards [hs.mem_nhds hxs] with y hy hyV
  obtain ⟨w, hwt, hw, hgood⟩ := good_directions hA y v hv ht hvt
  have hyt := hst (show (y, w) ∈ s ×ˢ t from ⟨hy, hwt⟩)
  have hfull : MapsTo (fun z : ℂ => y + z • w) (closedBall 0 r) (U \ A) := by
    intro z hz
    refine ⟨hyt.1 hz, ?_⟩
    by_cases hz0 : z = 0
    · simpa [hz0] using hyV.2
    · exact hgood z hz0
  exact hf.2.2 y w r h hw hr hfull hh
    (fun z hz => hyt.2 z hz (hfull (sphere_subset_closedBall hz)))

private theorem envelope_finite {n : ℕ} {U A : Set (Fin (n + 1) → ℂ)}
    {f : (Fin (n + 1) → ℂ) → EReal}
    (hU : IsOpen U) (hV : IsOpen (U \ A)) (hA : dimH A < ((2 * n : ℕ) : ℝ≥0∞))
    (hf : PlurisubharmonicOn f (U \ A)) {x : Fin (n + 1) → ℂ} (hx : x ∈ U) :
    envelope (U \ A) f x < ⊤ := by
  obtain ⟨v, -, hv, hgood⟩ := good_directions hA x (fun _ => 1)
    (by intro H; simpa using congrFun H (0 : Fin (n + 1)))
    isOpen_univ (mem_univ _)
  have hcv : Continuous (fun z : ℂ => x + z • v) := by fun_prop
  have hn : ∀ᶠ z : ℂ in 𝓝 0, x + z • v ∈ U := by
    apply hcv.continuousAt
    simpa using hU.mem_nhds hx
  obtain ⟨s, hs, hsd⟩ := Metric.eventually_nhds_iff.mp hn
  let r := s / 2
  have hr : 0 < r := half_pos hs
  have hd : MapsTo (fun z : ℂ => x + z • v) (closedBall 0 r) U := by
    intro z hz
    apply hsd
    exact lt_of_le_of_lt (mem_closedBall.mp hz) (half_lt_self hs)
  have hb : MapsTo (fun z : ℂ => x + z • v) (sphere 0 r) (U \ A) := by
    intro z hz
    refine ⟨hd (sphere_subset_closedBall hz), hgood z ?_⟩
    intro hz0
    exact hr.ne' (by simpa [hz0] using hz.symm)
  let K := (fun z : ℂ => x + z • v) '' sphere (0 : ℂ) r
  have hK : IsCompact K := (isCompact_sphere _ _).image hcv
  have hKV : K ⊆ U \ A := hb.image_subset
  have hnK : K.Nonempty :=
    (NormedSpace.sphere_nonempty.mpr hr.le : (sphere (0 : ℂ) r).Nonempty).image _
  obtain ⟨a, ha, hm⟩ := UpperSemicontinuousOn.exists_isMaxOn hnK hK (hf.1.mono hKV)
  obtain ⟨c, hc, hcTop⟩ := EReal.lt_iff_exists_real_btwn.mp (hf.2.1 a (hKV ha))
  have hW : IsOpen {y ∈ U \ A | f y < (c : EReal)} :=
    isOpen_iff_mem_nhds.2 fun y hy => by
      have hg := (hf.1 y hy.1) (c : EReal) hy.2
      rw [hV.nhdsWithin_eq hy.1] at hg
      exact Filter.Eventually.and (hV.mem_nhds hy.1) hg
  have hw : MapsTo (fun z : ℂ => x + z • v) (sphere 0 r)
      {y ∈ U \ A | f y < (c : EReal)} := by
    intro z hz
    exact ⟨hb hz, (hm (mem_image_of_mem _ hz)).trans_lt hc⟩
  have hBound := disk_near (isCompact_sphere _ _) hW hw
  exact (compare_near hU hA hf hv hr hd (fun _ => c) harmonicContOnCl_const
    (hBound.mono fun p hp z hz _ => (hp hz).2.le)).trans_lt hcTop

private theorem perturbed_boundary {n : ℕ} {V : Set (Fin n → ℂ)}
    {f : (Fin n → ℂ) → EReal} (hf : EqOn (envelope V f) f V)
    {x v : Fin n → ℂ} {r ε : ℝ} (hε : 0 < ε)
    {h : ℂ → ℝ} (hh : HarmonicContOnCl h (ball 0 r))
    (hb : ∀ z ∈ sphere (0 : ℂ) r, envelope V f (x + z • v) ≤ (h z : EReal)) :
    ∀ᶠ p : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 (x, v),
      ∀ z ∈ sphere (0 : ℂ) r, p.1 + z • p.2 ∈ V →
        f (p.1 + z • p.2) ≤ ((h z + ε : ℝ) : EReal) := by
  let K := sphere (0 : ℂ) r
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (fun z : K => h z) :=
    (hh.continuousOn_ball.mono sphere_subset_closedBall).domRestrict
  have hmap : Continuous (fun q : ((Fin n → ℂ) × (Fin n → ℂ)) × K =>
      q.1.1 + (q.2 : ℂ) • q.1.2) := by fun_prop
  have ht : ∀ᶠ p : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 (x, v),
      ∀ z : K, p.1 + (z : ℂ) • p.2 ∈ V →
        f (p.1 + (z : ℂ) • p.2) ≤ ((h z + ε : ℝ) : EReal) := by
    suffices H : ∀ᶠ p : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 (x, v),
        ∀ z ∈ (univ : Set K), p.1 + (z : ℂ) • p.2 ∈ V →
          f (p.1 + (z : ℂ) • p.2) ≤ ((h z + ε : ℝ) : EReal) from
      H.mono fun p hp z => hp z (mem_univ _)
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    have h1 : envelope V f (x + (z : ℂ) • v) < ((h z + ε / 2 : ℝ) : EReal) :=
      (hb z z.2).trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
    have h2 : h z + ε / 2 < h z + ε := by linarith
    have hcont : Continuous (fun p : ((Fin n → ℂ) × (Fin n → ℂ)) × K => h p.2 + ε) :=
      (hc.comp continuous_snd).add continuous_const
    filter_upwards [hmap.continuousAt.eventually ((envelope_usc V f _) _ h1),
      hcont.continuousAt.eventually (lt_mem_nhds h2)] with p hp hq hpV
    rw [← hf hpV]
    exact hp.le.trans (EReal.coe_le_coe_iff.2 hq.le)
  exact ht.mono fun p hp z hz => hp ⟨z, hz⟩

theorem lifted {n : ℕ} {U A : Set (Fin (n + 1) → ℂ)} {f : (Fin (n + 1) → ℂ) → EReal}
    (hU : IsOpen U) (hV : IsOpen (U \ A))
    (hA : dimH A < ((2 * n : ℕ) : ℝ≥0∞)) (hf : PlurisubharmonicOn f (U \ A)) :
    ∃ g, PlurisubharmonicOn g U ∧ EqOn g f (U \ A) := by
  have heq := envelope_eq hf.1
  refine ⟨envelope (U \ A) f, ⟨(envelope_usc _ _).upperSemicontinuousOn U,
    fun _ hx => envelope_finite hU hV hA hf hx, ?_⟩, heq⟩
  intro x v r h hv hr hd hh hb
  apply le_of_not_gt
  intro hbad
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.mp hbad
  let ε := b - h 0
  have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.1 hb1)
  have he := compare_near hU hA hf hv hr hd (fun z => h z + ε) (hh.fun_add_const ε)
    (perturbed_boundary heq hε hh hb)
  have hcalc : h 0 + ε = b := by dsimp [ε]; ring
  rw [hcalc] at he
  exact hb2.not_ge he

end OMA.Mo50914

open Set in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_50914.main := by
  intro n U A f hU _ hV _ hdim hf
  rcases hdim with rfl | ⟨hn, hnA⟩
  · exact ⟨f, by simpa using hf, fun _ _ => rfl⟩
  cases n with
  | zero => omega
  | succ n =>
    apply OMA.Mo50914.lifted hU hV _ hf
    exact hnA.trans_lt (by exact_mod_cast (show 2 * (n + 1) - 3 < 2 * n by omega))
