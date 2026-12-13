import OMAStatements.S_mo_431078

/- References:
Taras Banakh, Is each typical map on the n-cube strongly rigid?, 2022, https://mathoverflow.net/questions/431078
Mathieu Baillif, oscillating interval maps in the cylinder question, 2022, https://mathoverflow.net/questions/430767
-/

open Set Filter TopologicalSpace

namespace OMA.MO431078

-- This small scalar perturbation reverses the values at c - d and c + d.
private def saw (c d v : ℝ) : ℝ :=
  v + max 0 (2*d - |v - (c-d)|) - max 0 (2*d - |v - (c+d)|)

private theorem continuous_saw (c d : ℝ) : Continuous (saw c d) := by
  unfold saw
  fun_prop

private theorem saw_close (c : ℝ) {d : ℝ} (hd : 0 < d) (v : ℝ) :
    |saw c d v - v| ≤ 2*d := by
  have hb (a : ℝ) : max 0 (2*d - |v-a|) ∈ Icc 0 (2*d) :=
    ⟨le_max_left _ _, max_le (by positivity) (sub_le_self _ (abs_nonneg _))⟩
  have h₁ := hb (c-d)
  have h₂ := hb (c+d)
  unfold saw
  exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

private theorem saw_values (c : ℝ) {d : ℝ} (hd : 0 < d) :
    saw c d (c-d) = c+d ∧ saw c d (c+d) = c-d := by
  have h₁ : c-d-(c+d) = -(2*d) := by ring
  have h₂ : c+d-(c-d) = 2*d := by ring
  have h : 0 ≤ 2*d := by positivity
  constructor
  · simp [saw, h₁, abs_of_nonneg h, max_eq_right h]
    ring
  · simp [saw, h₂, abs_of_nonneg h, max_eq_right h]
    ring

private theorem saw_obstruction (c : ℝ) {d : ℝ} (hd : 0 < d)
    (v : unitInterval → ℝ) (hv : Continuous v)
    (hclose : ∀ t, |saw c d (v t) - (c + 4*d*(2*(t : ℝ)-1))| < d/2) :
    False := by
  have h0 := (abs_lt.mp (hclose 0)).2
  have h1 := (abs_lt.mp (hclose 1)).1
  change saw c d (v 0) - (c + 4*d*(2*0-1)) < d/2 at h0
  change -(d/2) < saw c d (v 1) - (c + 4*d*(2*1-1)) at h1
  have hlow : v 0 < c-d := by
    linarith [(abs_le.mp (saw_close c hd (v 0))).1]
  have hhigh : c+d < v 1 := by
    linarith [(abs_le.mp (saw_close c hd (v 1))).2]
  have h01 : (0 : unitInterval) ≤ 1 := by
    change (0 : ℝ) ≤ 1
    norm_num
  -- Find the upper crossing first, then find the lower crossing before it.
  obtain ⟨t₂, ht₂, ht₂val⟩ :=
    intermediate_value_Icc h01 hv.continuousOn
      (show c+d ∈ Icc (v 0) (v 1) from ⟨by linarith, hhigh.le⟩)
  obtain ⟨t₁, ht₁, ht₁val⟩ :=
    intermediate_value_Icc ht₂.1 hv.continuousOn
      (show c-d ∈ Icc (v 0) (v t₂) from ⟨hlow.le, by rw [ht₂val]; linarith⟩)
  have hr := abs_lt.mp (hclose t₁)
  have hs := abs_lt.mp (hclose t₂)
  rw [ht₁val, (saw_values c hd).1] at hr
  rw [ht₂val, (saw_values c hd).2] at hs
  have hmono : c + 4*d*(2*(t₁ : ℝ)-1) ≤ c + 4*d*(2*(t₂ : ℝ)-1) := by
    have ht : (t₁ : ℝ) ≤ (t₂ : ℝ) := ht₁.2
    gcongr
  linarith [hr.2, hs.1]

private theorem cube_arc {n : ℕ} (i : Fin n) {W : Set (Fin n → unitInterval)}
    (hW : IsOpen W) {x : Fin n → unitInterval} (hx : x ∈ W) :
    ∃ (γ : C(unitInterval, Fin n → unitInterval))
      (q : C(Fin n → unitInterval, ℝ)),
      (∀ t, γ t ∈ W) ∧ (∀ z, q z ∈ Icc (0 : ℝ) 1) ∧ (∀ t, q (γ t) = (t : ℝ)) := by
  let b : unitInterval := if x i = 0 then 1 else 0
  have hb : (b : ℝ) ≠ (x i : ℝ) := by
    intro he
    have he' : b = x i := Subtype.ext he
    by_cases h : x i = 0
    · have h01 : (1 : unitInterval) ≠ 0 := by
        intro hh
        have h10 : (1 : ℝ) = 0 := congrArg Subtype.val hh
        norm_num at h10
      simp only [b, if_pos h, h] at he'
      exact h01 he'
    · exact h (by simpa [b, h] using he'.symm)
  let γ₀ (t : unitInterval) (j : Fin n) : unitInterval :=
    ⟨(1-(t : ℝ))*(x j : ℝ) + (t : ℝ)*(b : ℝ), by
      have ht0 := unitInterval.nonneg t
      have ht1 := sub_nonneg.mpr (unitInterval.le_one t)
      refine ⟨add_nonneg (mul_nonneg ht1 (unitInterval.nonneg (x j)))
          (mul_nonneg ht0 (unitInterval.nonneg b)), ?_⟩
      calc
        _ ≤ (1-(t : ℝ))*1 + (t : ℝ)*1 :=
          add_le_add (mul_le_mul_of_nonneg_left (unitInterval.le_one (x j)) ht1)
            (mul_le_mul_of_nonneg_left (unitInterval.le_one b) ht0)
        _ = 1 := by ring⟩
  have hγ₀ : Continuous γ₀ := by
    apply continuous_pi
    intro j
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const
      |>.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
  have hzero : γ₀ 0 = x := by
    funext j
    apply Subtype.ext
    change (1-(0 : ℝ))*(x j : ℝ) + 0*(b : ℝ) = (x j : ℝ)
    ring
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((hW.preimage hγ₀).mem_nhds (show γ₀ 0 ∈ W by rwa [hzero]))
  let s : ℝ := min (ε/2) (1/2)
  have hs : 0 < s := lt_min (by linarith) (by norm_num)
  have hsε : s < ε := (min_le_left _ _).trans_lt (by linarith)
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let σ (t : unitInterval) : unitInterval :=
    ⟨s*(t : ℝ), mul_nonneg hs.le (unitInterval.nonneg t),
      (mul_le_mul_of_nonneg_left (unitInterval.le_one t) hs.le).trans (by simpa using hs1)⟩
  have hσ : Continuous σ := (continuous_const.mul continuous_subtype_val).subtype_mk _
  let γ : C(unitInterval, Fin n → unitInterval) := ⟨γ₀ ∘ σ, hγ₀.comp hσ⟩
  let q : C(Fin n → unitInterval, ℝ) :=
    ⟨fun z => min 1 (max 0 (((z i : ℝ)-(x i : ℝ))/(s*((b : ℝ)-(x i : ℝ))))), by
      have hc : Continuous (fun z : Fin n → unitInterval => (z i : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply i)
      fun_prop⟩
  refine ⟨γ, q, ?_, ?_, ?_⟩
  · intro t
    apply hball
    change dist (σ t) (0 : unitInterval) < ε
    change dist (s*(t : ℝ)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hs.le (unitInterval.nonneg t))]
    calc
      s*(t : ℝ) ≤ s := by simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one t) hs.le
      _ < ε := hsε
  · intro z
    exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  · intro t
    change min 1 (max 0
      (((1-s*(t : ℝ))*(x i : ℝ) + (s*(t : ℝ))*(b : ℝ) - (x i : ℝ)) /
        (s*((b : ℝ)-(x i : ℝ))))) = (t : ℝ)
    have hdiv :
        ((1-s*(t : ℝ))*(x i : ℝ) + (s*(t : ℝ))*(b : ℝ) - (x i : ℝ)) /
          (s*((b : ℝ)-(x i : ℝ))) = (t : ℝ) := by
      apply (div_eq_iff (mul_ne_zero hs.ne' (sub_ne_zero.mpr hb))).2
      ring
    rw [hdiv, max_eq_right (unitInterval.nonneg t), min_eq_right (unitInterval.le_one t)]
private def pairGood {X : Type} [TopologicalSpace X] (U V : Set X) : Set C(X, ℝ) :=
  {f | ∀ h : C(X, X), MapsTo h U V → f ∘ h ≠ (f : X → ℝ)}

private theorem dense_pairGood {X : Type} [MetricSpace X] [CompactSpace X]
    (arcs : ∀ (W : Set X), IsOpen W → W.Nonempty →
      ∃ (γ : C(unitInterval, X)) (q : C(X, ℝ)),
        (∀ t, γ t ∈ W) ∧ (∀ z, q z ∈ Icc (0 : ℝ) 1) ∧ (∀ t, q (γ t) = (t : ℝ)))
    {U V : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (hUV : Disjoint U V) :
    Dense (interior (pairGood U V)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨x, hx⟩ := hUne
  let c : ℝ := f x
  let d : ℝ := ε/10
  have hd : 0 < d := by dsimp [d]; linarith
  let W := U ∩ f ⁻¹' Metric.ball c d
  have hW : IsOpen W := hU.inter (Metric.isOpen_ball.preimage f.continuous)
  have hxW : x ∈ W := ⟨hx, Metric.mem_ball_self hd⟩
  obtain ⟨γ, q, hγ, hq, hparam⟩ := arcs W hW ⟨x, hxW⟩
  -- Interpolate between an increasing ramp on the arc and the scalar perturbation off W.
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl
    (isCompact_range γ.continuous).isClosed
    (disjoint_left.mpr (by
      intro z hz hzr
      obtain ⟨t, rfl⟩ := hzr
      exact hz (hγ t)))
  let p (z : X) : ℝ := c + 4*d*(2*q z-1)
  let g : C(X, ℝ) := ⟨fun z => u z*p z + (1-u z)*saw c d (f z), by
    have hp : Continuous p := by dsimp [p]; fun_prop
    exact (u.continuous.mul hp).add
      ((continuous_const.sub u.continuous).mul ((continuous_saw c d).comp f.continuous))⟩
  have hgzero (z : X) (hz : z ∉ W) : g z = saw c d (f z) := by
    have huz : u z = 0 := hu0 hz
    change u z*p z + (1-u z)*saw c d (f z) = _
    simp [huz]
  have hgpath (t : unitInterval) : g (γ t) = c + 4*d*(2*(t : ℝ)-1) := by
    have huz : u (γ t) = 1 := hu1 (mem_range_self t)
    change u (γ t)*p (γ t) + (1-u (γ t))*saw c d (f (γ t)) = _
    simp [huz, p, hparam]
  have hgclose : dist g f ≤ 5*d := by
    apply (ContinuousMap.dist_le (by positivity : 0 ≤ 5*d)).2
    intro z
    rw [Real.dist_eq]
    have hs : |saw c d (f z) - f z| ≤ 5*d := (saw_close c hd _).trans (by linarith)
    by_cases hz : z ∈ W
    · have hfz : |f z - c| < d := by
        have ht : dist (f z) c < d := hz.2
        simpa only [Real.dist_eq] using ht
      have hpz : |p z - c| ≤ 4*d := by
        apply abs_le.mpr
        have hq0 : 0 ≤ q z := (hq z).1
        have hq1 : q z ≤ 1 := (hq z).2
        dsimp [p]
        constructor <;> nlinarith [mul_nonneg hd.le hq0, mul_nonneg hd.le (sub_nonneg.mpr hq1)]
      have hp : |p z - f z| ≤ 5*d :=
        (abs_sub_le (p z) c (f z)).trans (by rw [abs_sub_comm c (f z)]; linarith)
      have huL : 0 ≤ u z := (hu z).1
      have huR : 0 ≤ 1-u z := sub_nonneg.mpr (hu z).2
      calc
        |g z-f z| = |u z*(p z-f z) + (1-u z)*(saw c d (f z)-f z)| := by
          change |u z*p z + (1-u z)*saw c d (f z) - f z| = _
          congr 1
          ring
        _ ≤ u z*|p z-f z| + (1-u z)*|saw c d (f z)-f z| := by
          simpa only [abs_mul, abs_of_nonneg huL, abs_of_nonneg huR] using
            abs_add_le (u z*(p z-f z)) ((1-u z)*(saw c d (f z)-f z))
        _ ≤ u z*(5*d) + (1-u z)*(5*d) :=
          add_le_add (mul_le_mul_of_nonneg_left hp huL) (mul_le_mul_of_nonneg_left hs huR)
        _ = 5*d := by ring
    · rwa [hgzero z hz]
  refine ⟨g, (hgclose.trans_lt (by dsimp [d]; linarith)), ?_⟩
  apply interior_maximal (t := Metric.ball g (d/4)) _ Metric.isOpen_ball
    (Metric.mem_ball_self (by positivity))
  intro g' hnear
  have hdist : dist g' g < d/4 := hnear
  have hpoint (z : X) : |g' z - g z| < d/4 := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist z).trans_lt hdist
  intro h hmap hcomp
  apply saw_obstruction c hd (fun t => f (h (γ t))) (f.continuous.comp (h.continuous.comp γ.continuous))
  intro t
  have htarget : h (γ t) ∈ V := hmap (hγ t).1
  have hout : h (γ t) ∉ W := fun hz => disjoint_left.mp hUV hz.1 htarget
  have heq : g' (h (γ t)) = g' (γ t) := congrFun hcomp (γ t)
  have ht := hpoint (h (γ t))
  rw [hgzero _ hout, heq, abs_sub_comm] at ht
  have hr := hpoint (γ t)
  rw [hgpath] at hr
  calc
    _ ≤ _ + _ := abs_sub_le _ (g' (γ t)) _
    _ < d/2 := by linarith
end OMA.MO431078

open OMA.MO431078

theorem OMA.solution : type_of% @OMA.S_mo_431078.main := by
  classical
  intro n
  cases n with
  | zero =>
      apply Filter.mem_of_superset Filter.univ_mem
      intro f _ h _ x
      funext j
      exact Fin.elim0 j
  | succ n =>
      let X := Fin (n+1) → unitInterval
      obtain ⟨B, hBc, hBempty, hB⟩ := exists_countable_basis X
      let pairs : Set (Set X × Set X) :=
        {p | p.1 ∈ B ∧ p.2 ∈ B ∧ Disjoint p.1 p.2}
      have hsub : pairs ⊆ B ×ˢ B := by
        intro p hp
        change p.1 ∈ B ∧ p.2 ∈ B ∧ Disjoint p.1 p.2 at hp
        exact Set.mem_prod.mpr ⟨hp.1, hp.2.1⟩
      have : Countable pairs := Set.countable_coe_iff.mpr ((hBc.prod hBc).mono hsub)
      have hgood (p : pairs) :
          ∀ᶠ f : C(X, ℝ) in residual C(X, ℝ), f ∈ interior (pairGood p.1.1 p.1.2) := by
        have hp : p.1.1 ∈ B ∧ p.1.2 ∈ B ∧ Disjoint p.1.1 p.1.2 := p.2
        have hn : p.1.1.Nonempty := by
          by_contra hempty
          exact hBempty ((not_nonempty_iff_eq_empty.mp hempty) ▸ hp.1)
        apply residual_of_dense_open isOpen_interior
        exact dense_pairGood (fun W hW ⟨x, hx⟩ => cube_arc (0 : Fin (n+1)) hW hx)
          (hB.isOpen hp.1) hn hp.2.2
      refine (eventually_countable_forall.mpr hgood).mono ?_
      intro f hf h hh x
      by_contra hne
      obtain ⟨A, D, hA, hD, hx, hy, hAD⟩ :=
        t2_separation (show x ≠ h x from fun e => hne e.symm)
      obtain ⟨V, hVB, hyV, hVD⟩ := hB.exists_subset_of_mem_open hy hD
      have hAV : IsOpen (A ∩ h ⁻¹' V) := hA.inter ((hB.isOpen hVB).preimage h.continuous)
      have hxAV : x ∈ A ∩ h ⁻¹' V := ⟨hx, hyV⟩
      obtain ⟨U, hUB, _, hUAV⟩ := hB.exists_subset_of_mem_open hxAV hAV
      have hUV : Disjoint U V := hAD.mono (by intro z hz; exact (hUAV hz).1) hVD
      let p : pairs := ⟨(U,V), hUB, hVB, hUV⟩
      exact (interior_subset (hf p)) h (by intro z hz; exact (hUAV hz).2) hh
