import OMAStatements.S_mo_365576
open OMA.S_mo_365576

namespace Strip

variable {X : Type} [MetricSpace X]

/-- midpoint convex and bounded above on the line implies constant -/
lemma const_of_mid (f : ℝ → ℝ) (hf : ∀ a b, f ((a + b) / 2) ≤ (f a + f b) / 2)
    (C : ℝ) (hC : ∀ x, f x ≤ C) (x y : ℝ) : f x = f y := by
  have key : ∀ x0 x, f x ≤ f x0 := by
    intro x0 x
    by_contra h
    push Not at h
    have grow : ∀ n : ℕ, f x0 + 2 ^ n * (f x - f x0) ≤ f (x0 + 2 ^ n * (x - x0)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hf x0 (x0 + 2 ^ (n + 1) * (x - x0))
        have h2 : (x0 + (x0 + 2 ^ (n + 1) * (x - x0))) / 2 = x0 + 2 ^ n * (x - x0) := by
          rw [pow_succ]; ring
        rw [h2] at h1
        rw [pow_succ] at *
        nlinarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((C - f x0) / (f x - f x0)) (one_lt_two (α := ℝ))
    have h3 := grow n
    have h4 := hC (x0 + 2 ^ n * (x - x0))
    rw [div_lt_iff₀ (by linarith)] at hn
    linarith
  exact le_antisymm (key y x) (key x y)

/-- a closed midpoint-convex set containing 0 and 1 contains the unit interval -/
lemma Icc_subset_of_mid (S : Set ℝ) (hS : IsClosed S) (h0 : (0:ℝ) ∈ S) (h1 : (1:ℝ) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, (a + b) / 2 ∈ S) : Set.Icc (0:ℝ) 1 ⊆ S := by
  intro x hx
  by_contra hxS
  have hA : sSup (S ∩ Set.Icc 0 x) ∈ S ∩ Set.Icc 0 x :=
    (hS.inter isClosed_Icc).csSup_mem ⟨0, h0, le_refl _, hx.1⟩ (bddAbove_Icc.mono Set.inter_subset_right)
  have hB : sInf (S ∩ Set.Icc x 1) ∈ S ∩ Set.Icc x 1 :=
    (hS.inter isClosed_Icc).csInf_mem ⟨1, h1, hx.2, le_refl _⟩ (bddBelow_Icc.mono Set.inter_subset_right)
  set a := sSup (S ∩ Set.Icc 0 x) with ha
  set b := sInf (S ∩ Set.Icc x 1) with hb
  have hax : a < x := lt_of_le_of_ne hA.2.2 (fun h => hxS (h ▸ hA.1))
  have hbx : x < b := lt_of_le_of_ne hB.2.1 (fun h => hxS (h ▸ hB.1))
  have hmid := hm a hA.1 b hB.1
  rcases le_total ((a + b) / 2) x with h | h
  · have : (a + b) / 2 ≤ a := le_csSup (bddAbove_Icc.mono Set.inter_subset_right)
      ⟨hmid, by linarith [hA.2.1, hB.2.1, hx.1], h⟩
    linarith
  · have : b ≤ (a + b) / 2 := csInf_le (bddBelow_Icc.mono Set.inter_subset_right)
      ⟨hmid, h, by linarith [hA.2.2, hB.2.2, hx.2]⟩
    linarith

lemma line_mid (hX : catZero X) {σ : ℝ → X} (hσ : Isometry σ) (z : X) (a b : ℝ) :
    dist z (σ ((a + b) / 2)) ^ 2 ≤ (dist z (σ a) ^ 2 + dist z (σ b) ^ 2) / 2 - (a - b) ^ 2 / 4 := by
  obtain ⟨m, -, -, hm⟩ := hX (σ a) (σ b)
  have hab : dist (σ a) (σ b) ^ 2 = (a - b) ^ 2 := by
    rw [hσ.dist_eq, Real.dist_eq, sq_abs]
  have h1 := hm (σ ((a + b) / 2))
  have e1 : dist (σ ((a + b) / 2)) (σ a) ^ 2 = (a - b) ^ 2 / 4 := by
    rw [hσ.dist_eq, Real.dist_eq, sq_abs]; ring
  have e2 : dist (σ ((a + b) / 2)) (σ b) ^ 2 = (a - b) ^ 2 / 4 := by
    rw [hσ.dist_eq, Real.dist_eq, sq_abs]; ring
  rw [e1, e2, hab] at h1
  have h2 : dist (σ ((a + b) / 2)) m ^ 2 ≤ 0 := by linarith
  have h3 : dist (σ ((a + b) / 2)) m = 0 := by
    have := sq_nonneg (dist (σ ((a + b) / 2)) m)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 this)
  rw [dist_eq_zero.1 h3]
  have := hm z
  rwa [hab] at this

/-- Busemann convexity for midpoints -/
lemma mid_mid (hX : catZero X) {σ σ' : ℝ → X} (hσ : Isometry σ) (hσ' : Isometry σ')
    (a b a' b' : ℝ) :
    dist (σ ((a + b) / 2)) (σ' ((a' + b') / 2)) ≤ (dist (σ a) (σ' a') + dist (σ b) (σ' b')) / 2 := by
  obtain ⟨c, h1, h2, hc⟩ := hX (σ a) (σ' b')
  -- first triangle: σ a, σ b, σ' b'
  have t1 : dist (σ ((a + b) / 2)) c ≤ dist (σ b) (σ' b') / 2 := by
    have k1 := hc (σ ((a + b) / 2))
    have k2 := line_mid hX hσ (σ' b') a b
    have e1 : dist (σ ((a + b) / 2)) (σ a) ^ 2 = (a - b) ^ 2 / 4 := by
      rw [hσ.dist_eq, Real.dist_eq, sq_abs]; ring
    rw [e1, dist_comm (σ ((a + b) / 2)) (σ' b')] at k1
    rw [dist_comm (σ' b') (σ a), dist_comm (σ' b') (σ b)] at k2
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  have t2 : dist c (σ' ((a' + b') / 2)) ≤ dist (σ a) (σ' a') / 2 := by
    have k1 := hc (σ' ((a' + b') / 2))
    have k2 := line_mid hX hσ' (σ a) a' b'
    have e1 : dist (σ' ((a' + b') / 2)) (σ' b') ^ 2 = (a' - b') ^ 2 / 4 := by
      rw [hσ'.dist_eq, Real.dist_eq, sq_abs]; ring
    rw [e1, dist_comm (σ' ((a' + b') / 2)) (σ a)] at k1
    rw [dist_comm c]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  linarith [dist_triangle (σ ((a + b) / 2)) c (σ' ((a' + b') / 2))]

lemma four_point (hX : catZero X) (x y z w : X) :
    dist x z ^ 2 + dist y w ^ 2 ≤ dist x y ^ 2 + dist y z ^ 2 + dist z w ^ 2 + dist w x ^ 2 := by
  obtain ⟨m, -, -, hm⟩ := hX y w
  have h1 := hm x
  have h2 := hm z
  have h3 := dist_triangle x m z
  rw [dist_comm m z] at h3
  rw [dist_comm z y] at h2
  rw [dist_comm x w] at h1
  have h4 : dist x z ^ 2 ≤ (dist x m + dist z m) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h3 2
  nlinarith [sq_nonneg (dist x m - dist z m)]

/-- two parallel lines in a CAT(0) space: the exact distance formula -/
lemma parallel_formula (hX : catZero X) {γ γ' : ℝ → X} (hγ : Isometry γ) (hγ' : Isometry γ')
    (C : ℝ) (hC : ∀ t, dist (γ t) (γ' t) ≤ C) (hne : ∃ t, γ' t ∉ Set.range γ) :
    ∃ c a : ℝ, 0 < a ∧ ∀ s t, dist (γ s) (γ' t) ^ 2 = (s - t - c) ^ 2 + a ^ 2 := by
  have hconst : ∀ s t, dist (γ s) (γ' t) = dist (γ (s - t)) (γ' 0) := by
    intro s t
    have := const_of_mid (fun u => dist (γ (u + (s - t))) (γ' u)) (by
      intro a b
      have := mid_mid hX hγ hγ' (a + (s - t)) (b + (s - t)) a b
      have e : (a + (s - t) + (b + (s - t))) / 2 = (a + b) / 2 + (s - t) := by ring
      rw [e] at this
      exact this) (C + |s - t|) (by
      intro u
      have h1 := dist_triangle (γ (u + (s - t))) (γ u) (γ' u)
      have h2 : dist (γ (u + (s - t))) (γ u) = |s - t| := by
        rw [hγ.dist_eq, Real.dist_eq]; congr 1; ring
      have := hC u
      show dist (γ (u + (s - t))) (γ' u) ≤ _
      linarith) t 0
    simpa using this
  set ρ : ℝ → ℝ := fun s => dist (γ s) (γ' 0) with hρ
  set g : ℝ → ℝ := fun s => ρ s ^ 2 - s ^ 2 with hg
  have hcv : ∀ a b, g ((a + b) / 2) ≤ (g a + g b) / 2 := by
    intro a b
    have := line_mid hX hγ (γ' 0) a b
    simp only [hg, hρ]
    rw [dist_comm _ (γ' 0), dist_comm (γ a) (γ' 0), dist_comm (γ b) (γ' 0)]
    nlinarith
  have hcc : ∀ a b, (g a + g b) / 2 ≤ g ((a + b) / 2) := by
    intro a b
    have h4 := four_point hX (γ a) (γ' ((a - b) / 2)) (γ' 0) (γ ((a + b) / 2))
    rw [hconst a ((a - b) / 2), dist_comm (γ' ((a - b) / 2)) (γ ((a + b) / 2)),
      hconst ((a + b) / 2) ((a - b) / 2), hγ'.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, dist_comm (γ' 0) (γ ((a + b) / 2))] at h4
    have e1 : a - (a - b) / 2 = (a + b) / 2 := by ring
    have e2 : (a + b) / 2 - (a - b) / 2 = b := by ring
    rw [e1, e2] at h4
    simp only [hg, hρ]
    nlinarith
  have hmid : ∀ a b, g ((a + b) / 2) = (g a + g b) / 2 := fun a b => le_antisymm (hcv a b) (hcc a b)
  have hadd : ∀ a b, g (a + b) - g 0 = (g a - g 0) + (g b - g 0) := by
    intro a b
    have h1 := hmid (2 * a) (2 * b)
    have h2 := hmid (2 * a) 0
    have h3 := hmid (2 * b) 0
    have e1 : (2 * a + 2 * b) / 2 = a + b := by ring
    have e2 : (2 * a + 0) / 2 = a := by ring
    have e3 : (2 * b + 0) / 2 = b := by ring
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    linarith
  have hcont : Continuous g := by
    have : Continuous ρ := hγ.continuous.dist continuous_const
    exact (this.pow 2).sub (continuous_id.pow 2)
  let A : ℝ →+ ℝ := AddMonoidHom.mk' (fun s => g s - g 0) hadd
  have hAc : Continuous A := hcont.sub continuous_const
  have hlin : ∀ s, g s = s * (g 1 - g 0) + g 0 := by
    intro s
    have h := (A.toRealLinearMap hAc).map_smul s 1
    have h' : A (s • (1:ℝ)) = s • A 1 := h
    have h'' : g (s • (1:ℝ)) - g 0 = s • (g 1 - g 0) := h'
    simp only [smul_eq_mul, mul_one] at h''
    linarith
  set α := g 1 - g 0
  have hform : ∀ s, ρ s ^ 2 = (s - (-α / 2)) ^ 2 + ρ (-α / 2) ^ 2 := by
    intro s
    have h1 := hlin s
    have h2 := hlin (-α / 2)
    simp only [hg] at h1 h2
    have h3 : ρ s ^ 2 = s ^ 2 + s * α + (ρ 0 ^ 2 - 0 ^ 2) := by linarith
    have h4 : ρ (-α / 2) ^ 2 = (-α / 2) ^ 2 + (-α / 2) * α + (ρ 0 ^ 2 - 0 ^ 2) := by linarith
    rw [h3, h4]; ring
  refine ⟨-α / 2, ρ (-α / 2), ?_, ?_⟩
  · refine lt_of_le_of_ne dist_nonneg (fun h0 => ?_)
    obtain ⟨t, ht⟩ := hne
    apply ht
    refine ⟨-α / 2 + t, ?_⟩
    apply dist_eq_zero.1
    rw [hconst]
    have : -α / 2 + t - t = -α / 2 := by ring
    rw [this]; exact h0.symm
  · intro s t
    rw [hconst s t]
    exact hform (s - t)

/-- weighted CN inequality -/
lemma weighted [ProperSpace X] (hX : catZero X) (x y : X) (l : ℝ) (hl : l ∈ Set.Icc (0:ℝ) 1) :
    ∃ m : X, ∀ z : X, dist z m ^ 2 ≤ (1 - l) * dist z x ^ 2 + l * dist z y ^ 2
      - l * (1 - l) * dist x y ^ 2 := by
  let S : Set ℝ := {l | l ∈ Set.Icc (0:ℝ) 1 ∧ ∃ m : X, ∀ z : X, dist z m ^ 2 ≤
    (1 - l) * dist z x ^ 2 + l * dist z y ^ 2 - l * (1 - l) * dist x y ^ 2}
  have hbx : ∀ l m, l ∈ Set.Icc (0:ℝ) 1 → (∀ z : X, dist z m ^ 2 ≤
      (1 - l) * dist z x ^ 2 + l * dist z y ^ 2 - l * (1 - l) * dist x y ^ 2) →
      dist x m ≤ l * dist x y ∧ dist y m ≤ (1 - l) * dist x y := by
    intro l m hl hm
    constructor
    · apply le_of_sq_le_sq _ (mul_nonneg hl.1 dist_nonneg)
      have := hm x
      rw [dist_self] at this
      nlinarith
    · apply le_of_sq_le_sq _ (mul_nonneg (by linarith [hl.2]) dist_nonneg)
      have := hm y
      rw [dist_self, dist_comm y x] at this
      nlinarith
  suffices h : Set.Icc (0:ℝ) 1 ⊆ S from (h hl).2
  apply Icc_subset_of_mid
  · rw [← isSeqClosed_iff_isClosed]
    intro u l hu hlim
    have hl01 : l ∈ Set.Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun n => (hu n).1)
    choose m hm using fun n => (hu n).2
    have hball : ∀ n, m n ∈ Metric.closedBall x (dist x y) := by
      intro n
      rw [Metric.mem_closedBall, dist_comm]
      have := (hbx _ _ (hu n).1 (hm n)).1
      nlinarith [(hu n).1.2, dist_nonneg (x := x) (y := y)]
    obtain ⟨p, -, φ, hφ, hp⟩ := (isCompact_closedBall x (dist x y)).tendsto_subseq hball
    refine ⟨hl01, p, fun z => ?_⟩
    have hlim' : Filter.Tendsto (fun n => u (φ n)) Filter.atTop (nhds l) :=
      hlim.comp hφ.tendsto_atTop
    have t1 : Filter.Tendsto (fun n => dist z (m (φ n)) ^ 2) Filter.atTop (nhds (dist z p ^ 2)) :=
      (tendsto_const_nhds.dist hp).pow 2
    have t2 : Filter.Tendsto (fun n => (1 - u (φ n)) * dist z x ^ 2 + u (φ n) * dist z y ^ 2
        - u (φ n) * (1 - u (φ n)) * dist x y ^ 2) Filter.atTop
        (nhds ((1 - l) * dist z x ^ 2 + l * dist z y ^ 2 - l * (1 - l) * dist x y ^ 2)) := by
      have c : Continuous fun l : ℝ => (1 - l) * dist z x ^ 2 + l * dist z y ^ 2
        - l * (1 - l) * dist x y ^ 2 := by fun_prop
      exact (c.tendsto l).comp hlim'
    exact le_of_tendsto_of_tendsto' t1 t2 (fun n => hm (φ n) z)
  · refine ⟨⟨le_refl _, zero_le_one⟩, x, fun z => ?_⟩
    simp
  · refine ⟨⟨zero_le_one, le_refl _⟩, y, fun z => ?_⟩
    simp
  · rintro a ⟨ha, p, hp⟩ b ⟨hb, q, hq⟩
    refine ⟨⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩, ?_⟩
    obtain ⟨m, -, -, hm⟩ := hX p q
    refine ⟨m, fun z => ?_⟩
    have h1 := hm z
    have h2 := hp z
    have h3 := hq z
    have h4 := hbx a p ha hp
    have h5 := hbx b q hb hq
    have h6 : (a - b) ^ 2 * dist x y ^ 2 ≤ dist p q ^ 2 := by
      have k1 : dist x y ≤ dist x p + dist p q + dist q y := by
        linarith [dist_triangle x p y, dist_triangle p q y]
      have k2 : dist x y ≤ dist x q + dist q p + dist p y := by
        linarith [dist_triangle x q y, dist_triangle q p y]
      rw [dist_comm q y] at k1
      rw [dist_comm q p, dist_comm p y] at k2
      rw [← mul_pow]
      apply sq_le_sq'
      · nlinarith
      · nlinarith
    nlinarith

/-- **Flat strip theorem**: a line with a second line at bounded distance bounds a flat strip. -/
theorem flat_strip [ProperSpace X] (hX : catZero X) {γ γ' : ℝ → X} (hγ : Isometry γ)
    (hγ' : Isometry γ') (C : ℝ) (hC : ∀ t, dist (γ t) (γ' t) ≤ C)
    (hne : ∃ t, γ' t ∉ Set.range γ) : ∃ w : ℝ, 0 < w ∧ boundsFlat γ (Set.Icc 0 w) := by
  obtain ⟨c, a, ha, hform⟩ := parallel_formula hX hγ hγ' C hC hne
  let γ₂ : ℝ → X := fun t => γ' (t - c)
  have h2 : ∀ s t, dist (γ s) (γ₂ t) ^ 2 = (s - t) ^ 2 + a ^ 2 := by
    intro s t
    show dist (γ s) (γ' (t - c)) ^ 2 = _
    rw [hform]; ring
  have h2' : ∀ s t, dist (γ₂ s) (γ₂ t) ^ 2 = (s - t) ^ 2 := by
    intro s t
    show dist (γ' (s - c)) (γ' (t - c)) ^ 2 = _
    rw [hγ'.dist_eq, Real.dist_eq, sq_abs]; ring
  have h1' : ∀ s t, dist (γ s) (γ t) ^ 2 = (s - t) ^ 2 := by
    intro s t
    rw [hγ.dist_eq, Real.dist_eq, sq_abs]
  have hγγ : ∀ t, dist (γ t) (γ₂ t) = a := by
    intro t
    have := h2 t t
    rw [sub_self] at this
    nlinarith [dist_nonneg (x := γ t) (y := γ₂ t)]
  have hw : ∀ t l, ∃ m : X, l ∈ Set.Icc (0:ℝ) 1 → ∀ z : X, dist z m ^ 2 ≤
      (1 - l) * dist z (γ t) ^ 2 + l * dist z (γ₂ t) ^ 2 - l * (1 - l) * a ^ 2 := by
    intro t l
    by_cases hl : l ∈ Set.Icc (0:ℝ) 1
    · obtain ⟨m, hm⟩ := weighted hX (γ t) (γ₂ t) l hl
      rw [hγγ] at hm
      exact ⟨m, fun _ => hm⟩
    · exact ⟨γ t, fun h => absurd h hl⟩
  choose p hp using hw
  -- distances from the two lines
  have u1 : ∀ s t l, l ∈ Set.Icc (0:ℝ) 1 → dist (γ s) (p t l) ^ 2 ≤ (s - t) ^ 2 + l ^ 2 * a ^ 2 := by
    intro s t l hl
    have := hp t l hl (γ s)
    rw [h1', h2] at this
    nlinarith
  have u2 : ∀ s t l, l ∈ Set.Icc (0:ℝ) 1 →
      dist (γ₂ s) (p t l) ^ 2 ≤ (s - t) ^ 2 + (1 - l) ^ 2 * a ^ 2 := by
    intro s t l hl
    have := hp t l hl (γ₂ s)
    rw [dist_comm (γ₂ s) (γ t), h2, h2'] at this
    nlinarith
  have up : ∀ s t k l, k ∈ Set.Icc (0:ℝ) 1 → l ∈ Set.Icc (0:ℝ) 1 →
      dist (p s k) (p t l) ^ 2 ≤ (s - t) ^ 2 + (k - l) ^ 2 * a ^ 2 := by
    intro s t k l hk hl
    have h := hp s k hk (p t l)
    have h3 := u1 s t l hl
    have h4 := u2 s t l hl
    rw [dist_comm (p t l) (p s k), dist_comm (p t l) (γ s), dist_comm (p t l) (γ₂ s)] at h
    nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hk.2), mul_le_mul_of_nonneg_left h4 hk.1]
  have hv : ∀ t l, l ∈ Set.Icc (0:ℝ) 1 → dist (γ t) (p t l) = l * a := by
    intro t l hl
    have k1 : dist (γ t) (p t l) ≤ l * a := by
      apply le_of_sq_le_sq _ (mul_nonneg hl.1 ha.le)
      have := u1 t t l hl
      nlinarith
    have k2 : dist (γ₂ t) (p t l) ≤ (1 - l) * a := by
      apply le_of_sq_le_sq _ (mul_nonneg (by linarith [hl.2]) ha.le)
      have := u2 t t l hl
      nlinarith
    have k3 := dist_triangle (γ t) (p t l) (γ₂ t)
    rw [hγγ, dist_comm (p t l)] at k3
    linarith
  have e1 : ∀ s t l, l ∈ Set.Icc (0:ℝ) 1 → dist (γ s) (p t l) ^ 2 = (s - t) ^ 2 + l ^ 2 * a ^ 2 := by
    intro s t l hl
    have := const_of_mid (fun s => dist (γ s) (p t l) ^ 2 - (s - t) ^ 2) (by
      intro x y
      have := line_mid hX hγ (p t l) x y
      rw [dist_comm _ (p t l), dist_comm (γ x) (p t l), dist_comm (γ y) (p t l)]
      nlinarith) (l ^ 2 * a ^ 2) (fun s => by have := u1 s t l hl; linarith) s t
    simp only [hv t l hl, sub_self] at this
    nlinarith
  have hiso : ∀ l, l ∈ Set.Icc (0:ℝ) 1 → Isometry (fun t => p t l) := by
    intro l hl
    have low : ∀ s t, s ≤ t → t - s ≤ dist (p s l) (p t l) := by
      intro s t hst
      by_contra hcon
      push Not at hcon
      set δ := (t - s) - dist (p s l) (p t l) with hδ
      have hδ0 : 0 < δ := by linarith
      set K := l ^ 2 * a ^ 2 with hK
      have hK0 : 0 ≤ K := by positivity
      set M := K / δ + 1 with hM
      have hM0 : 0 < M := by positivity
      -- base point γ (s - M)
      have q1 := e1 (s - M) s l hl
      have q2 := e1 (s - M) t l hl
      have t1 := dist_triangle (γ (s - M)) (p s l) (p t l)
      have b1 : dist (γ (s - M)) (p s l) ≤ M + K / M := by
        apply le_of_sq_le_sq _ (by positivity)
        have hx : (M + K / M) ^ 2 = M ^ 2 + 2 * K + (K / M) ^ 2 := by
          have : M * (K / M) = K := mul_div_cancel₀ K hM0.ne'
          linear_combination 2 * this
        rw [q1, hx]
        nlinarith [sq_nonneg (K / M)]
      have b2 : M + (t - s) ≤ dist (γ (s - M)) (p t l) := by
        apply le_of_sq_le_sq _ dist_nonneg
        rw [q2]
        nlinarith
      have b3 : K / M < δ := by
        rw [div_lt_iff₀ hM0, hM]
        have : δ * (K / δ + 1) = K + δ := by field_simp
        rw [this]; linarith
      linarith
    apply Isometry.of_dist_eq
    intro s t
    rw [Real.dist_eq]
    apply le_antisymm
    · apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [sq_abs]
      have := up s t l l hl hl
      nlinarith
    · rcases le_total s t with h | h
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact low s t h
      · rw [abs_of_nonneg (by linarith), dist_comm]; exact low t s h
  have e2 : ∀ s t k l, k ∈ Set.Icc (0:ℝ) 1 → l ∈ Set.Icc (0:ℝ) 1 →
      dist (p s k) (p t l) ^ 2 = (s - t) ^ 2 + (k - l) ^ 2 * a ^ 2 := by
    intro s t k l hk hl
    have := const_of_mid (fun s => dist (p s k) (p t l) ^ 2 - (s - t) ^ 2) (by
      intro x y
      have : dist (p t l) (p ((x + y) / 2) k) ^ 2 ≤
          (dist (p t l) (p x k) ^ 2 + dist (p t l) (p y k) ^ 2) / 2 - (x - y) ^ 2 / 4 :=
        line_mid hX (hiso k hk) (p t l) x y
      rw [dist_comm _ (p t l), dist_comm (p x k) (p t l), dist_comm (p y k) (p t l)]
      nlinarith) ((k - l) ^ 2 * a ^ 2) (fun s => by have := up s t k l hk hl; linarith) s t
    simp only [sub_self] at this
    have hlow : (k - l) ^ 2 * a ^ 2 ≤ dist (p t k) (p t l) ^ 2 := by
      have k1 := dist_triangle (γ t) (p t k) (p t l)
      have k2 := dist_triangle (γ t) (p t l) (p t k)
      rw [hv t k hk, hv t l hl] at k1
      rw [hv t k hk, hv t l hl, dist_comm (p t l)] at k2
      rw [← mul_pow]
      apply sq_le_sq'
      · nlinarith
      · nlinarith
    have hup := up t t k l hk hl
    nlinarith
  refine ⟨a, ha, fun t h => p t (h / a), ?_, ?_⟩
  · intro t
    have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
    have := hv t 0 h0
    rw [zero_mul] at this
    simp only [zero_div]
    exact (dist_eq_zero.1 this).symm
  · intro s t h hh k hk
    have hh' : h / a ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hh.1 ha.le, (div_le_one ha).2 hh.2⟩
    have hk' : k / a ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hk.1 ha.le, (div_le_one ha).2 hk.2⟩
    show dist (p s (h / a)) (p t (k / a)) ^ 2 = _
    rw [e2 s t _ _ hh' hk']
    field_simp

/-- An axis with a second, different axis of the same translation bounds a flat strip. -/
theorem axis_strip {G : Type} [Group G] [MulAction G X] [ProperSpace X] (hX : catZero X)
    (hG : ∀ g : G, Isometry (fun x : X => g • x)) {γ γ' : ℝ → X} (hγ : Isometry γ)
    (hγ' : Isometry γ') {g : G} {τ : ℝ} (hτ : 0 < τ) (h : ∀ t, g • γ t = γ (t + τ))
    (h' : ∀ t, g • γ' t = γ' (t + τ)) (hne : ∃ t, γ' t ∉ Set.range γ) :
    ∃ w : ℝ, 0 < w ∧ boundsFlat γ (Set.Icc 0 w) := by
  have hper : Function.Periodic (fun t => dist (γ t) (γ' t)) τ := by
    intro t
    show dist (γ (t + τ)) (γ' (t + τ)) = _
    rw [← h, ← h']
    exact (hG g).dist_eq _ _
  have hcont : Continuous (fun t => dist (γ t) (γ' t)) := hγ.continuous.dist hγ'.continuous
  obtain ⟨C, hC⟩ := (hper.compact_of_continuous hτ.ne' hcont).bddAbove
  exact flat_strip hX hγ hγ' C (fun t => hC ⟨t, rfl⟩) hne

/-- geodesics are unique: a point is determined by its distances to two points it lies between -/
lemma between_unique [ProperSpace X] (hX : catZero X) {x y z z' : X}
    (h : dist x z + dist z y = dist x y) (h1 : dist x z' = dist x z) (h2 : dist z' y = dist z y) :
    z = z' := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | h0
  · have a1 : dist x z = 0 := by
      linarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := y)]
    rw [a1] at h1
    exact (dist_eq_zero.1 a1).symm.trans (dist_eq_zero.1 h1)
  · set d := dist x y with hd
    have hl : dist x z / d ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg dist_nonneg h0.le, (div_le_one h0).2 (by linarith [dist_nonneg (x := z) (y := y)])⟩
    obtain ⟨m, hm⟩ := weighted hX x y _ hl
    rw [← hd] at hm
    have key : ∀ u, dist x u = dist x z → dist u y = dist z y → u = m := by
      intro u e1 e2
      have h3 := hm u
      rw [dist_comm u x, e1, e2] at h3
      have h4 : (1 - dist x z / d) * dist x z ^ 2 + dist x z / d * dist z y ^ 2
          - dist x z / d * (1 - dist x z / d) * d ^ 2 = 0 := by
        have e : dist z y = d - dist x z := by linarith
        rw [e]; field_simp; ring
      rw [h4] at h3
      have h5 : dist u m = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 (sq_nonneg _))
      exact dist_eq_zero.1 h5
    exact (key z rfl rfl).trans (key z' h1 h2).symm

section action
variable {G : Type} [Group G] [MulAction G X]

lemma dist_pow_le (hG : ∀ g : G, Isometry (fun x : X => g • x)) (h : G) (z : X) (n : ℕ) :
    dist z (h ^ n • z) ≤ n * dist z (h • z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := dist_triangle z (h ^ n • z) (h ^ (n + 1) • z)
    have h2 : dist (h ^ n • z) (h ^ (n + 1) • z) = dist z (h • z) := by
      rw [pow_succ, mul_smul]; exact (hG (h ^ n)).dist_eq _ _
    rw [h2] at h1
    push_cast
    linarith

lemma axis_pow {γ : ℝ → X} {h : G} {T : ℝ} (hh : ∀ t, h • γ t = γ (t + T)) (n : ℕ) (t : ℝ) :
    h ^ n • γ t = γ (t + n * T) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, hh, ih]; congr 1; push_cast; ring

/-- the translation length of an axis is the least displacement -/
lemma disp_ge (hG : ∀ g : G, Isometry (fun x : X => g • x)) {γ : ℝ → X} (hγ : Isometry γ)
    {h : G} {T : ℝ} (hT : 0 ≤ T) (hh : ∀ t, h • γ t = γ (t + T)) (z : X) : T ≤ dist z (h • z) := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist z (γ 0) / (T - dist z (h • z)))
  rw [div_lt_iff₀ (by linarith)] at hn
  have h1 := dist_pow_le hG h z n
  have h2 : dist (γ 0) (h ^ n • γ 0) = n * T := by
    have hnT : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT
    rw [axis_pow hh, hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
  have h3 : dist (h ^ n • z) (h ^ n • γ 0) = dist z (γ 0) := (hG (h ^ n)).dist_eq _ _
  have h4 := dist_triangle4 (γ 0) z (h ^ n • z) (h ^ n • γ 0)
  rw [h2, h3, dist_comm (γ 0) z] at h4
  nlinarith

lemma orbit_dist (hG : ∀ g : G, Isometry (fun x : X => g • x)) {γ : ℝ → X} (hγ : Isometry γ)
    {h : G} {T : ℝ} (hT : 0 ≤ T) (hh : ∀ t, h • γ t = γ (t + T)) {z : X}
    (hz : dist z (h • z) = T) (n : ℕ) : dist z (h ^ n • z) = n * T := by
  apply le_antisymm
  · rw [← hz]; exact dist_pow_le hG h z n
  · exact disp_ge hG hγ (by positivity) (fun t => axis_pow hh n t) z

/-- a point whose orbit is as spread out as possible lies on an axis -/
lemma axis_through [ProperSpace X] (hX : catZero X)
    (hG : ∀ g : G, Isometry (fun x : X => g • x)) {h : G} {T : ℝ} (hT : 0 < T) {z : X}
    (hz : ∀ n : ℕ, dist z (h ^ n • z) = n * T) :
    ∃ γ : ℝ → X, Isometry γ ∧ γ 0 = z ∧ ∀ t, h • γ t = γ (t + T) := by
  have h1T : dist z (h • z) = T := by simpa using hz 1
  have hzz : ∀ i j : ℤ, i ≤ j → dist (h ^ i • z) (h ^ j • z) = (j - i) * T := by
    intro i j hij
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hij)
    have e : h ^ j = h ^ i * h ^ n := by
      rw [← zpow_natCast, ← zpow_add]; congr 1; omega
    rw [e, mul_smul, (hG (h ^ i)).dist_eq, hz]
    have : ((j - i : ℤ) : ℝ) = n := by rw [hn]; simp
    push_cast at this
    rw [this]
  have hex : ∀ t : ℝ, ∃ m : X, t ∈ Set.Icc 0 T → ∀ u : X, dist u m ^ 2 ≤
      (1 - t / T) * dist u z ^ 2 + t / T * dist u (h • z) ^ 2 - t / T * (1 - t / T) * T ^ 2 := by
    intro t
    by_cases ht : t ∈ Set.Icc 0 T
    · obtain ⟨m, hm⟩ := weighted hX z (h • z) (t / T) ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
      rw [h1T] at hm
      exact ⟨m, fun _ => hm⟩
    · exact ⟨z, fun h => absurd h ht⟩
  choose σ hσ using hex
  have s1 : ∀ t ∈ Set.Icc 0 T, dist z (σ t) ≤ t := by
    intro t ht
    apply le_of_sq_le_sq _ ht.1
    have := hσ t ht z
    rw [dist_self, h1T] at this
    have e : (1 - t / T) * 0 ^ 2 + t / T * T ^ 2 - t / T * (1 - t / T) * T ^ 2 = t ^ 2 := by
      field_simp; ring
    linarith
  have s2 : ∀ t ∈ Set.Icc 0 T, dist (σ t) (h • z) ≤ T - t := by
    intro t ht
    apply le_of_sq_le_sq _ (by linarith [ht.2])
    have := hσ t ht (h • z)
    rw [dist_self, dist_comm (h • z) z, h1T, dist_comm] at this
    have e : (1 - t / T) * T ^ 2 + t / T * 0 ^ 2 - t / T * (1 - t / T) * T ^ 2 = (T - t) ^ 2 := by
      field_simp; ring
    linarith
  have s3 : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T, dist (σ a) (σ b) ≤ |b - a| := by
    intro a ha b hb
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    have k0 := hσ b hb (σ a)
    have k1 : dist (σ a) z ^ 2 ≤ a ^ 2 := by
      rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg (s1 a ha) 2
    have k2 : dist (σ a) (h • z) ^ 2 ≤ (T - a) ^ 2 := pow_le_pow_left₀ dist_nonneg (s2 a ha) 2
    have b0 : 0 ≤ b / T := div_nonneg hb.1 hT.le
    have b1 : 0 ≤ 1 - b / T := sub_nonneg.2 ((div_le_one hT).2 hb.2)
    have e : (1 - b / T) * a ^ 2 + b / T * (T - a) ^ 2 - b / T * (1 - b / T) * T ^ 2 = (b - a) ^ 2 := by
      field_simp; ring
    linarith [mul_le_mul_of_nonneg_left k1 b1, mul_le_mul_of_nonneg_left k2 b0]
  let γ : ℝ → X := fun t => h ^ ⌊t / T⌋ • σ (T * Int.fract (t / T))
  have hfr : ∀ t : ℝ, T * Int.fract (t / T) ∈ Set.Icc 0 T := fun t =>
    ⟨mul_nonneg hT.le (Int.fract_nonneg _), by nlinarith [Int.fract_lt_one (t / T)]⟩
  have hdec : ∀ t : ℝ, t = ⌊t / T⌋ * T + T * Int.fract (t / T) := by
    intro t
    have := Int.floor_add_fract (t / T)
    have e : t = (t / T) * T := by field_simp
    nth_rewrite 1 [e, ← this]
    ring
  have hle : ∀ s t, s ≤ t → dist (γ s) (γ t) = t - s := by
    intro s t hst
    set i := ⌊s / T⌋ with hi
    set j := ⌊t / T⌋ with hj
    set a := T * Int.fract (s / T) with ha
    set b := T * Int.fract (t / T) with hb
    have hij : i ≤ j := Int.floor_le_floor (div_le_div_of_nonneg_right hst hT.le)
    have es : s = i * T + a := hdec s
    have et : t = j * T + b := hdec t
    have hγs : γ s = h ^ i • σ a := rfl
    have hγt : γ t = h ^ j • σ b := rfl
    have ds1 : dist (h ^ i • z) (h ^ i • σ a) ≤ a := by
      rw [(hG (h ^ i)).dist_eq]; exact s1 a (hfr s)
    have ds2 : ∀ k : ℤ, ∀ c ∈ Set.Icc 0 T, dist (h ^ k • σ c) (h ^ (k + 1) • z) ≤ T - c := by
      intro k c hc
      rw [zpow_add_one, mul_smul, (hG (h ^ k)).dist_eq]; exact s2 c hc
    have dt1 : dist (h ^ j • z) (h ^ j • σ b) ≤ b := by
      rw [(hG (h ^ j)).dist_eq]; exact s1 b (hfr t)
    rw [hγs, hγt]
    apply le_antisymm
    · rcases eq_or_lt_of_le hij with e | e
      · rw [← e, (hG (h ^ i)).dist_eq]
        have := s3 a (hfr s) b (hfr t)
        rw [← e] at et
        rw [abs_of_nonneg (by linarith)] at this
        linarith
      · have k1 := dist_triangle4 (h ^ i • σ a) (h ^ (i + 1) • z) (h ^ j • z) (h ^ j • σ b)
        rw [hzz (i + 1) j (by omega)] at k1
        have k2 := ds2 i a (hfr s)
        push_cast at k1
        rw [es, et]
        nlinarith
    · have k1 := dist_triangle4 (h ^ i • z) (h ^ i • σ a) (h ^ j • σ b) (h ^ (j + 1) • z)
      rw [hzz i (j + 1) (by omega)] at k1
      have k2 := ds2 j b (hfr t)
      push_cast at k1
      rw [es, et]
      nlinarith
  refine ⟨γ, Isometry.of_dist_eq fun s t => ?_, ?_, ?_⟩
  · rw [Real.dist_eq]
    rcases le_total s t with hst | hst
    · rw [hle s t hst, abs_sub_comm, abs_of_nonneg (by linarith)]
    · rw [dist_comm, hle t s hst, abs_of_nonneg (by linarith)]
  · have h0 : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_refl _, hT.le⟩
    have : dist z (σ 0) = 0 := le_antisymm (s1 0 h0) dist_nonneg
    show h ^ ⌊(0:ℝ) / T⌋ • σ (T * Int.fract ((0:ℝ) / T)) = z
    simp [(dist_eq_zero.1 this).symm]
  · intro t
    show h • h ^ ⌊t / T⌋ • σ (T * Int.fract (t / T)) =
      h ^ ⌊(t + T) / T⌋ • σ (T * Int.fract ((t + T) / T))
    have e : (t + T) / T = t / T + 1 := by field_simp
    rw [e, Int.floor_add_one, Int.fract_add_one, smul_smul, ← zpow_one_add, add_comm]

/-- **Main reduction.** If the square of g moves a point off the axis of g as little as possible,
then the axis of g bounds a flat strip. -/
theorem strip_of_min [ProperSpace X] (hX : catZero X)
    (hG : ∀ g : G, Isometry (fun x : X => g • x)) {γ : ℝ → X} (hγ : Isometry γ)
    {g : G} {τ : ℝ} (hτ : 0 < τ) (h : ∀ t, g • γ t = γ (t + τ)) {z : X}
    (hz : dist z (g ^ 2 • z) = 2 * τ) (hne : z ∉ Set.range γ) :
    ∃ w : ℝ, 0 < w ∧ boundsFlat γ (Set.Icc 0 w) := by
  have h2 : ∀ t, g ^ 2 • γ t = γ (t + 2 * τ) := by
    intro t
    have := axis_pow h 2 t
    simpa using this
  obtain ⟨γ', i1, i2, i3⟩ := axis_through hX hG (h := g ^ 2) (T := 2 * τ) (by linarith)
    (orbit_dist hG hγ (by linarith) h2 hz)
  exact axis_strip hX hG hγ i1 (by linarith) h2 i3 ⟨0, by rw [i2]; exact hne⟩

end action

end Strip

namespace TP

/-- the Euclidean plane -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- the lattice of gluing sites -/
abbrev Site := ℤ × ℤ

noncomputable def lat (m : Site) : E := !₂[(m.1 : ℝ), (m.2 : ℝ)]

/-- the copy of F at site m -/
def at' (F : Set E) (m : Site) : Set E := {x | x - lat m ∈ F}

/-- length of the shortest path from p (in the first plane) to q (in the last plane)
that changes planes successively at the sites of the list -/
noncomputable def D (F : Set E) : List Site → E → E → ℝ
  | [], p, q => ‖p - q‖
  | m :: l, p, q => ⨅ x : at' F m, ‖p - x‖ + D F l x q

/-- the standing hypotheses on the gluing body -/
structure Body (F : Set E) : Prop where
  compact : IsCompact F
  convex : Convex ℝ F
  nonempty : (interior F).Nonempty
  disj : ∀ m : Site, m ≠ 0 → Disjoint F (at' F m)

/-! ### basic facts on D -/

section basics
variable {F : Set E}

lemma lat_add (a b : Site) : lat (a + b) = lat a + lat b := by
  ext i; fin_cases i <;> simp [lat]

lemma lat_zero : lat 0 = 0 := by
  ext i; fin_cases i <;> simp [lat]

lemma lat_neg (a : Site) : lat (-a) = -lat a := by
  ext i; fin_cases i <;> simp [lat]

lemma mem_at' {m : Site} {x : E} : x ∈ at' F m ↔ x - lat m ∈ F := Iff.rfl

lemma add_mem_at' {m t : Site} {x : E} : x + lat t ∈ at' F (m + t) ↔ x ∈ at' F m := by
  rw [mem_at', mem_at', lat_add, show x + lat t - (lat m + lat t) = x - lat m by abel]

lemma at'_zero : at' F 0 = F := by
  ext x; simp [at', lat_zero]

lemma at'_nonempty (hne : F.Nonempty) (m : Site) : (at' F m).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x + lat m, by simpa [at'] using hx⟩

lemma at'_compact (hc : IsCompact F) (m : Site) : IsCompact (at' F m) := by
  have h : at' F m = (Homeomorph.subRight (lat m)) ⁻¹' F := rfl
  rw [h]
  exact (Homeomorph.subRight (lat m)).isCompact_preimage.2 hc

lemma at'_convex (hc : Convex ℝ F) (m : Site) : Convex ℝ (at' F m) := by
  have h : at' F m = (fun z => z + -lat m) ⁻¹' F := by
    ext x; simp [at', sub_eq_add_neg]
  rw [h]
  exact hc.translate_preimage_left (-lat m)

lemma D_nil (p q : E) : D F [] p q = ‖p - q‖ := rfl

lemma D_nonneg (l : List Site) (p q : E) : 0 ≤ D F l p q := by
  induction l generalizing p with
  | nil => exact norm_nonneg _
  | cons m l ih => exact Real.iInf_nonneg fun x => add_nonneg (norm_nonneg _) (ih _)

lemma D_bdd (m : Site) (l : List Site) (p q : E) :
    BddBelow (Set.range fun x : at' F m => ‖p - x‖ + D F l x q) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact add_nonneg (norm_nonneg _) (D_nonneg _ _ _)

lemma D_cons_le {m : Site} {x : E} (hx : x ∈ at' F m) (l : List Site) (p q : E) :
    D F (m :: l) p q ≤ ‖p - x‖ + D F l x q :=
  ciInf_le (D_bdd m l p q) ⟨x, hx⟩

lemma le_D_cons (hne : F.Nonempty) {m : Site} {l : List Site} {p q : E} {c : ℝ}
    (h : ∀ x ∈ at' F m, c ≤ ‖p - x‖ + D F l x q) : c ≤ D F (m :: l) p q := by
  have : Nonempty (at' F m) := (at'_nonempty hne m).to_subtype
  exact le_ciInf fun x => h x x.2

lemma D_lip_left (hne : F.Nonempty) (l : List Site) (p p' q : E) :
    D F l p q ≤ ‖p - p'‖ + D F l p' q := by
  cases l with
  | nil => exact norm_sub_le_norm_sub_add_norm_sub p p' q
  | cons m l =>
    have h : D F (m :: l) p q - ‖p - p'‖ ≤ D F (m :: l) p' q := by
      refine le_D_cons hne fun x hx => ?_
      have h1 := D_cons_le hx l p q
      have h2 := norm_sub_le_norm_sub_add_norm_sub p p' x
      linarith
    linarith

lemma D_lip_right (hne : F.Nonempty) (l : List Site) (p q q' : E) :
    D F l p q ≤ D F l p q' + ‖q' - q‖ := by
  induction l generalizing p with
  | nil => exact norm_sub_le_norm_sub_add_norm_sub p q' q
  | cons m l ih =>
    have h : D F (m :: l) p q - ‖q' - q‖ ≤ D F (m :: l) p q' := by
      refine le_D_cons hne fun x hx => ?_
      have h1 := D_cons_le hx l p q
      have h2 := ih x
      linarith
    linarith

lemma D_lipschitz_left (hne : F.Nonempty) (l : List Site) (q : E) :
    LipschitzWith 1 fun p => D F l p q := by
  refine LipschitzWith.of_le_add fun p p' => ?_
  have := D_lip_left hne l p p' q
  rw [dist_eq_norm]; linarith

lemma D_lipschitz_right (hne : F.Nonempty) (l : List Site) (p : E) :
    LipschitzWith 1 fun q => D F l p q := by
  refine LipschitzWith.of_le_add fun q q' => ?_
  have := D_lip_right hne l p q q'
  rw [dist_eq_norm, norm_sub_rev]; linarith

lemma D_continuous (hne : F.Nonempty) (l : List Site) :
    Continuous fun z : E × E => D F l z.1 z.2 :=
  (LipschitzWith.uncurry (D_lipschitz_left hne l) (D_lipschitz_right hne l)).continuous

lemma norm_le_D (hne : F.Nonempty) (l : List Site) (p q : E) : ‖p - q‖ ≤ D F l p q := by
  induction l generalizing p with
  | nil => exact le_rfl
  | cons m l ih =>
    refine le_D_cons hne fun x _ => ?_
    have := norm_sub_le_norm_sub_add_norm_sub p x q
    linarith [ih x]

lemma D_attained (hc : IsCompact F) (hne : F.Nonempty) (m : Site) (l : List Site) (p q : E) :
    ∃ x ∈ at' F m, D F (m :: l) p q = ‖p - x‖ + D F l x q := by
  have hcont : Continuous fun x : E => ‖p - x‖ + D F l x q :=
    (continuous_const.sub continuous_id).norm.add (D_lipschitz_left hne l q).continuous
  obtain ⟨x, hx, hmin⟩ :=
    (at'_compact hc m).exists_isMinOn (at'_nonempty hne m) hcont.continuousOn
  exact ⟨x, hx, le_antisymm (D_cons_le hx l p q) (le_D_cons hne fun y hy => hmin hy)⟩

/-- monotonicity in the tail -/
lemma D_cons_mono (hne : F.Nonempty) (m : Site) {l l' : List Site} {p q : E}
    (h : ∀ x, D F l x q ≤ D F l' x q) : D F (m :: l) p q ≤ D F (m :: l') p q :=
  le_D_cons hne fun x hx => (D_cons_le hx l p q).trans (by linarith [h x])

lemma D_append (hne : F.Nonempty) (l l' : List Site) (p q r : E) :
    D F (l ++ l') p r ≤ D F l p q + D F l' q r := by
  induction l generalizing p with
  | nil => exact D_lip_left hne l' p q r
  | cons m l ih =>
    have h : D F (m :: (l ++ l')) p r - D F l' q r ≤ D F (m :: l) p q := by
      refine le_D_cons hne fun x hx => ?_
      have h1 := D_cons_le hx (l ++ l') p r
      have h2 := ih x
      linarith
    rw [List.cons_append]; linarith

lemma D_append_mid_le (hne : F.Nonempty) {m : Site} {x : E} (hx : x ∈ at' F m)
    (l l' : List Site) (p q : E) :
    D F (l ++ m :: l') p q ≤ D F l p x + D F l' x q := by
  have h1 := D_append hne l (m :: l') p x q
  have h2 := D_cons_le hx l' x q
  rw [sub_self, norm_zero, zero_add] at h2
  linarith

lemma D_split (hc : IsCompact F) (hne : F.Nonempty) (l : List Site) (m : Site) (l' : List Site)
    (p q : E) : ∃ x ∈ at' F m, D F (l ++ m :: l') p q = D F l p x + D F l' x q := by
  induction l generalizing p with
  | nil => exact D_attained hc hne m l' p q
  | cons a l ih =>
    obtain ⟨y, hy, h1⟩ := D_attained hc hne a (l ++ m :: l') p q
    obtain ⟨x, hx, h2⟩ := ih y
    refine ⟨x, hx, le_antisymm (D_append_mid_le hne hx (a :: l) l' p q) ?_⟩
    have h3 := D_cons_le hy l p x
    rw [List.cons_append, h1, h2]; linarith

lemma D_delete (hc : IsCompact F) (hne : F.Nonempty) (a b : List Site) (m : Site) (p q : E) :
    D F (a ++ b) p q ≤ D F (a ++ m :: m :: b) p q := by
  obtain ⟨x, _, h1⟩ := D_split hc hne a m (m :: b) p q
  obtain ⟨y, _, h2⟩ := D_attained hc hne m b x q
  have h3 := D_append hne a b p x q
  have h4 := D_lip_left hne b x y q
  linarith

lemma D_reverse_le (hne : F.Nonempty) (l : List Site) (p q : E) :
    D F l.reverse q p ≤ D F l p q := by
  induction l generalizing p with
  | nil => exact (norm_sub_rev q p).le
  | cons m l ih =>
    refine le_D_cons hne fun x hx => ?_
    have h1 := D_append_mid_le hne hx l.reverse [] q p
    rw [D_nil, norm_sub_rev] at h1
    rw [List.reverse_cons]
    linarith [ih x]

lemma D_reverse (hne : F.Nonempty) (l : List Site) (p q : E) :
    D F l.reverse q p = D F l p q :=
  le_antisymm (D_reverse_le hne l p q) (by simpa using D_reverse_le hne l.reverse q p)

lemma D_translate_le (hne : F.Nonempty) (t : Site) (l : List Site) (p q : E) :
    D F (l.map (· + t)) (p + lat t) (q + lat t) ≤ D F l p q := by
  induction l generalizing p with
  | nil => simp [D]
  | cons m l ih =>
    refine le_D_cons hne fun x hx => ?_
    have h1 := D_cons_le (add_mem_at' (t := t) |>.2 hx) (l.map (· + t)) (p + lat t) (q + lat t)
    rw [add_sub_add_right_eq_sub] at h1
    rw [List.map_cons]
    linarith [ih x]

lemma D_translate (hne : F.Nonempty) (t : Site) (l : List Site) (p q : E) :
    D F (l.map (· + t)) (p + lat t) (q + lat t) = D F l p q := by
  refine le_antisymm (D_translate_le hne t l p q) ?_
  have h := D_translate_le hne (-t) (l.map (· + t)) (p + lat t) (q + lat t)
  simpa [lat_neg, List.map_map, Function.comp_def] using h

/-- the i-th gluing site is visited on the way -/
lemma D_visit (hc : IsCompact F) (hne : F.Nonempty) {l : List Site} {m : Site} (hm : m ∈ l)
    (p q : E) : ∃ x ∈ at' F m, ‖p - x‖ ≤ D F l p q := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  obtain ⟨x, hx, h⟩ := D_split hc hne a m b p q
  exact ⟨x, hx, by linarith [norm_le_D hne a p x, D_nonneg (F := F) b x q]⟩

/-- every list reduces, without increasing any D -/
lemma exists_reduced (hc : IsCompact F) (hne : F.Nonempty) {M : Type} [Monoid M] (s : Site → M)
    (hs : ∀ m, s m * s m = 1) (l : List Site) :
    ∃ l' : List Site, l'.IsChain (· ≠ ·) ∧ (l'.map s).prod = (l.map s).prod ∧
      ∀ p q, D F l' p q ≤ D F l p q := by
  induction l with
  | nil => exact ⟨[], List.isChain_nil, rfl, fun _ _ => le_rfl⟩
  | cons m l ih =>
    obtain ⟨l', h1, h2, h3⟩ := ih
    have h4 : ∀ p q, D F (m :: l') p q ≤ D F (m :: l) p q := fun p q =>
      D_cons_mono hne m fun x => h3 x q
    cases l' with
    | nil => exact ⟨[m], List.isChain_singleton m, by simp [← h2], h4⟩
    | cons a b =>
      by_cases ham : m = a
      · subst ham
        refine ⟨b, h1.tail, ?_, fun p q => (D_delete hc hne [] b m p q).trans (h4 p q)⟩
        rw [List.map_cons, List.prod_cons, ← h2, List.map_cons, List.prod_cons, ← mul_assoc, hs,
          one_mul]
      · exact ⟨m :: a :: b, List.isChain_cons_cons.2 ⟨ham, h1⟩, by simp [← h2], h4⟩

end basics

/-! ### the group W, its reduced lists, and the lattice action on it -/

section words

/-- the group with two elements -/
abbrev C2 := Multiplicative (ZMod 2)

/-- the free product of copies of Z/2 indexed by the sites -/
abbrev W := Monoid.CoprodI (fun _ : Site => C2)

/-- the involution at the site m -/
noncomputable def s (m : Site) : W :=
  Monoid.CoprodI.of (M := fun _ : Site => C2) (i := m) (Multiplicative.ofAdd (1 : ZMod 2))

lemma C2_cases (x : C2) : x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  revert x; decide

lemma s_mul_self (m : Site) : s m * s m = 1 := by
  have h : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
  rw [s, ← map_mul, h, map_one]

lemma s_inv (m : Site) : (s m)⁻¹ = s m := inv_eq_of_mul_eq_one_left (s_mul_self m)

/-- the product of a list of sites in W -/
noncomputable def pr (l : List Site) : W := (l.map s).prod

lemma pr_nil : pr [] = 1 := rfl

lemma pr_cons (m : Site) (l : List Site) : pr (m :: l) = s m * pr l := by simp [pr]

lemma pr_append (l l' : List Site) : pr (l ++ l') = pr l * pr l' := by simp [pr]

lemma pr_reverse (l : List Site) : pr l.reverse = (pr l)⁻¹ := by
  induction l with
  | nil => simp [pr]
  | cons m l ih => rw [List.reverse_cons, pr_append, ih, pr_cons, pr_cons, pr_nil, mul_inv_rev,
      s_inv, mul_one]

lemma exists_pr (w : W) : ∃ l, pr l = w := by
  induction w using Monoid.CoprodI.induction_on with
  | one => exact ⟨[], rfl⟩
  | of i m =>
    rcases C2_cases m with h | h
    · exact ⟨[], by rw [h, map_one, pr_nil]⟩
    · exact ⟨[i], by rw [h, pr_cons, pr_nil, mul_one]; rfl⟩
  | mul x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a ++ b, pr_append a b⟩

/-- the reduced word of a list without equal neighbours -/
def wordOf (l : List Site) (h : l.IsChain (· ≠ ·)) :
    Monoid.CoprodI.Word (fun _ : Site => C2) where
  toList := l.map fun m => ⟨m, Multiplicative.ofAdd (1 : ZMod 2)⟩
  ne_one := by
    intro x hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hx
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)
  chain_ne := (List.isChain_map _).2 h

lemma wordOf_prod (l : List Site) (h : l.IsChain (· ≠ ·)) : (wordOf l h).prod = pr l := by
  simp only [Monoid.CoprodI.Word.prod, wordOf, pr, List.map_map]
  rfl

lemma pr_inj {l l' : List Site} (h : l.IsChain (· ≠ ·)) (h' : l'.IsChain (· ≠ ·))
    (e : pr l = pr l') : l = l' := by
  have h1 : wordOf l h = wordOf l' h' := by
    apply Monoid.CoprodI.Word.equiv.symm.injective
    change (wordOf l h).prod = (wordOf l' h').prod
    rw [wordOf_prod, wordOf_prod, e]
  have h2 := congrArg (fun w => w.toList.map Sigma.fst) h1
  simpa [wordOf, List.map_map, Function.comp_def] using h2

lemma exists_red (w : W) : ∃ l : List Site, l.IsChain (· ≠ ·) ∧ pr l = w := by
  obtain ⟨l, rfl⟩ := exists_pr w
  obtain ⟨l', h1, h2, _⟩ := exists_reduced (F := {0}) isCompact_singleton
    (Set.singleton_nonempty 0) s s_mul_self l
  exact ⟨l', h1, h2⟩

/-- the reduced list of an element of W -/
noncomputable def red (w : W) : List Site := Classical.choose (exists_red w)

lemma red_chain (w : W) : (red w).IsChain (· ≠ ·) := (Classical.choose_spec (exists_red w)).1

lemma pr_red (w : W) : pr (red w) = w := (Classical.choose_spec (exists_red w)).2

lemma red_pr {l : List Site} (h : l.IsChain (· ≠ ·)) : red (pr l) = l :=
  pr_inj (red_chain _) h (pr_red _)

lemma red_eq {l : List Site} {w : W} (h : l.IsChain (· ≠ ·)) (e : pr l = w) : red w = l := by
  rw [← e, red_pr h]

lemma red_one : red 1 = [] := red_eq List.isChain_nil rfl

lemma red_s (m : Site) : red (s m) = [m] :=
  red_eq (List.isChain_singleton m) (by rw [pr_cons, pr_nil, mul_one])

lemma red_inv (w : W) : red w⁻¹ = (red w).reverse := by
  refine red_eq ?_ (by rw [pr_reverse, pr_red])
  rw [List.isChain_reverse]
  exact (red_chain w).imp fun _ _ h => h.symm

lemma D_red_le {F : Set E} (hc : IsCompact F) (hne : F.Nonempty) (l : List Site) (p q : E) :
    D F (red (pr l)) p q ≤ D F l p q := by
  obtain ⟨l', h1, h2, h3⟩ := exists_reduced hc hne s s_mul_self l
  rw [red_eq h1 (show pr l' = pr l from h2)]
  exact h3 p q

/-- translation of all sites by t, as an endomorphism of W -/
noncomputable def shift (t : Site) : W →* W :=
  Monoid.CoprodI.lift fun i => Monoid.CoprodI.of (M := fun _ : Site => C2) (i := i + t)

lemma shift_s (t m : Site) : shift t (s m) = s (m + t) := by
  simp only [shift, s, Monoid.CoprodI.lift_of]

lemma shift_pr (t : Site) (l : List Site) : shift t (pr l) = pr (l.map (· + t)) := by
  induction l with
  | nil => exact map_one _
  | cons m l ih => rw [pr_cons, map_mul, ih, shift_s, List.map_cons, pr_cons]

lemma shift_shift (t u : Site) (w : W) : shift t (shift u w) = shift (t + u) w := by
  obtain ⟨l, rfl⟩ := exists_pr w
  rw [shift_pr, shift_pr, shift_pr, List.map_map]
  congr 2
  funext m
  simp only [Function.comp_apply]
  abel

lemma shift_zero (w : W) : shift 0 w = w := by
  obtain ⟨l, rfl⟩ := exists_pr w
  simp [shift_pr]

lemma red_shift (t : Site) (w : W) : red (shift t w) = (red w).map (· + t) := by
  refine red_eq ?_ (by rw [← shift_pr, pr_red])
  exact (List.isChain_map _).2 ((red_chain w).imp fun _ _ h => fun e => h (add_right_cancel e))

/-- the action of the lattice on W by automorphisms -/
noncomputable def siteAut : Multiplicative Site →* MulAut W where
  toFun t := MonoidHom.toMulEquiv (shift t.toAdd) (shift (-t.toAdd))
    (MonoidHom.ext fun w => by simp [shift_shift, shift_zero])
    (MonoidHom.ext fun w => by simp [shift_shift, shift_zero])
  map_one' := by
    ext w
    exact shift_zero w
  map_mul' t u := by
    ext w
    exact (shift_shift t.toAdd u.toAdd w).symm

lemma siteAut_apply (t : Multiplicative Site) (w : W) : siteAut t w = shift t.toAdd w := rfl

/-- the acting group, W semidirect the lattice -/
abbrev G := SemidirectProduct W (Multiplicative Site) siteAut

end words

/-! ### the tree of planes -/

section space
variable {F : Set E}

lemma Body.ne (hF : Body F) : F.Nonempty := hF.nonempty.mono interior_subset

/-- a point of the disjoint union of the planes -/
structure Pre (hF : Body F) where
  /-- the plane -/
  w : W
  /-- the point in it -/
  pt : E

noncomputable instance (hF : Body F) : PseudoMetricSpace (Pre hF) where
  dist x y := D F (red (x.w⁻¹ * y.w)) x.pt y.pt
  dist_self x := by simp [red_one, D]
  dist_comm x y := by
    rw [← D_reverse hF.ne, ← red_inv, mul_inv_rev, inv_inv]
  dist_triangle x y z := by
    have h1 := D_red_le hF.compact hF.ne (red (x.w⁻¹ * y.w) ++ red (y.w⁻¹ * z.w)) x.pt z.pt
    rw [pr_append, pr_red, pr_red, mul_assoc, mul_inv_cancel_left] at h1
    exact h1.trans (D_append hF.ne _ _ _ _ _)

lemma pre_dist (hF : Body F) (x y : Pre hF) :
    dist x y = D F (red (x.w⁻¹ * y.w)) x.pt y.pt := rfl

noncomputable instance (hF : Body F) : MulAction G (Pre hF) where
  smul g x := ⟨g.left * shift g.right.toAdd x.w, x.pt + lat g.right.toAdd⟩
  one_smul x := by
    change (⟨1 * shift 0 x.w, x.pt + lat 0⟩ : Pre hF) = x
    rw [shift_zero, lat_zero, one_mul, add_zero]
  mul_smul g h x := by
    change (⟨g.left * shift g.right.toAdd h.left * shift (g.right.toAdd + h.right.toAdd) x.w,
      x.pt + lat (g.right.toAdd + h.right.toAdd)⟩ : Pre hF) =
      ⟨g.left * shift g.right.toAdd (h.left * shift h.right.toAdd x.w),
        x.pt + lat h.right.toAdd + lat g.right.toAdd⟩
    rw [map_mul, shift_shift, lat_add, mul_assoc, add_assoc, add_comm (lat h.right.toAdd)]

lemma pre_smul (hF : Body F) (g : G) (x : Pre hF) :
    g • x = ⟨g.left * shift g.right.toAdd x.w, x.pt + lat g.right.toAdd⟩ := rfl

lemma pre_dist_smul (hF : Body F) (g : G) (x y : Pre hF) : dist (g • x) (g • y) = dist x y := by
  have h : (g.left * shift g.right.toAdd x.w)⁻¹ * (g.left * shift g.right.toAdd y.w) =
      shift g.right.toAdd (x.w⁻¹ * y.w) := by
    rw [map_mul, map_inv, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [pre_dist, pre_dist, pre_smul, pre_smul]
  change D F (red ((g.left * shift g.right.toAdd x.w)⁻¹ * (g.left * shift g.right.toAdd y.w)))
    (x.pt + lat g.right.toAdd) (y.pt + lat g.right.toAdd) = _
  rw [h, red_shift, D_translate hF.ne]

instance (hF : Body F) : ContinuousConstSMul G (Pre hF) :=
  ⟨fun g => (Isometry.of_dist_eq (pre_dist_smul hF g)).continuous⟩

/-- the tree of planes; its metric is the one of the separation quotient -/
abbrev X (hF : Body F) : Type := SeparationQuotient (Pre hF)

/-- the point p of the plane w -/
noncomputable def pl (hF : Body F) (w : W) (p : E) : X hF := SeparationQuotient.mk ⟨w, p⟩

lemma exists_pl (hF : Body F) (x : X hF) : ∃ w p, x = pl hF w p := by
  obtain ⟨⟨w, p⟩, rfl⟩ := SeparationQuotient.surjective_mk x
  exact ⟨w, p, rfl⟩

lemma dist_pl (hF : Body F) (w w' : W) (p q : E) :
    dist (pl hF w p) (pl hF w' q) = D F (red (w⁻¹ * w')) p q := rfl

lemma dist_pl_mul (hF : Body F) (w u : W) (p q : E) :
    dist (pl hF w p) (pl hF (w * u) q) = D F (red u) p q := by
  rw [dist_pl, inv_mul_cancel_left]

lemma dist_pl_pr (hF : Body F) (w : W) {l : List Site} (h : l.IsChain (· ≠ ·)) (p q : E) :
    dist (pl hF w p) (pl hF (w * pr l) q) = D F l p q := by
  rw [dist_pl_mul, red_pr h]

lemma dist_pl_le (hF : Body F) (w : W) (l : List Site) (p q : E) :
    dist (pl hF w p) (pl hF (w * pr l) q) ≤ D F l p q := by
  rw [dist_pl_mul]
  exact D_red_le hF.compact hF.ne l p q

lemma dist_pl_same (hF : Body F) (w : W) (p q : E) :
    dist (pl hF w p) (pl hF w q) = ‖p - q‖ := by
  rw [dist_pl, inv_mul_cancel, red_one, D_nil]

lemma pl_isometry (hF : Body F) (w : W) : Isometry (pl hF w) :=
  Isometry.of_dist_eq fun p q => by rw [dist_pl_same, dist_eq_norm]

/-- the distance as an infimum over all lists -/
lemma dist_pl_iInf (hF : Body F) (w w' : W) (p q : E) :
    dist (pl hF w p) (pl hF w' q) = ⨅ l : {l : List Site // pr l = w⁻¹ * w'}, D F l p q := by
  rw [dist_pl]
  have : Nonempty {l : List Site // pr l = w⁻¹ * w'} := ⟨⟨_, pr_red _⟩⟩
  refine le_antisymm (le_ciInf fun l => ?_) ?_
  · have h := D_red_le hF.compact hF.ne l.1 p q
    rwa [l.2] at h
  · exact ciInf_le (f := fun l : {l : List Site // pr l = w⁻¹ * w'} => D F l p q)
      ⟨0, by rintro _ ⟨l, rfl⟩; exact D_nonneg _ _ _⟩ ⟨_, pr_red _⟩

/-- the gluing -/
lemma pl_glue (hF : Body F) (w : W) {m : Site} {p : E} (hp : p ∈ at' F m) :
    pl hF (w * s m) p = pl hF w p := by
  refine (dist_le_zero.1 ?_).symm
  rw [dist_pl_mul, red_s]
  simpa [D] using D_cons_le hp [] p p

lemma smul_pl (hF : Body F) (g : G) (w : W) (p : E) :
    g • pl hF w p = pl hF (g.left * shift g.right.toAdd w) (p + lat g.right.toAdd) := rfl

theorem smul_isometry (hF : Body F) (g : G) : Isometry (fun x : X hF => g • x) := by
  refine Isometry.of_dist_eq fun x y => ?_
  obtain ⟨w, p, rfl⟩ := exists_pl hF x
  obtain ⟨w', q, rfl⟩ := exists_pl hF y
  exact pre_dist_smul hF g ⟨w, p⟩ ⟨w', q⟩

end space

/-! ### finiteness, properness, the geometric action -/

section proper
variable {F : Set E}

lemma lat_sub (a b : Site) : lat (a - b) = lat a - lat b := by
  rw [sub_eq_add_neg, lat_add, lat_neg, ← sub_eq_add_neg]

lemma abs_fst_le (m : Site) : |(m.1 : ℝ)| ≤ ‖lat m‖ := by
  have h := PiLp.norm_apply_le (lat m) 0
  simpa [lat, Real.norm_eq_abs] using h

lemma abs_snd_le (m : Site) : |(m.2 : ℝ)| ≤ ‖lat m‖ := by
  have h := PiLp.norm_apply_le (lat m) 1
  simpa [lat, Real.norm_eq_abs] using h

lemma lat_finite (r : ℝ) : {m : Site | ‖lat m‖ ≤ r}.Finite := by
  refine (Set.finite_Icc ((-⌈r⌉, -⌈r⌉) : Site) (⌈r⌉, ⌈r⌉)).subset fun m hm => ?_
  have h1 := abs_le.1 ((abs_fst_le m).trans hm)
  have h2 := abs_le.1 ((abs_snd_le m).trans hm)
  have h3 := Int.le_ceil r
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> refine (Int.cast_le (R := ℝ)).1 ?_ <;> push_cast <;> linarith

lemma one_le_norm_lat {k : Site} (hk : k ≠ 0) : 1 ≤ ‖lat k‖ := by
  by_cases h1 : k.1 = 0
  · have h2 : k.2 ≠ 0 := fun h2 => hk (Prod.ext h1 h2)
    refine le_trans ?_ (abs_snd_le k)
    exact_mod_cast Int.one_le_abs h2
  · refine le_trans ?_ (abs_fst_le k)
    exact_mod_cast Int.one_le_abs h1

/-- different sites are uniformly far apart -/
lemma exists_sep (hF : Body F) : ∃ δ : ℝ, 0 < δ ∧ ∀ m m' : Site, m ≠ m' →
    ∀ x ∈ at' F m, ∀ y ∈ at' F m', δ ≤ ‖x - y‖ := by
  have hC : IsCompact ((fun z : E × E => z.1 - z.2) '' (F ×ˢ F)) :=
    (hF.compact.prod hF.compact).image (continuous_fst.sub continuous_snd)
  have hL : IsClosed (lat '' {k : Site | k ≠ 0}) := by
    refine Metric.isClosed_of_pairwise_le_dist one_pos ?_
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ hab
    change 1 ≤ dist (lat a) (lat b)
    rw [dist_eq_norm, ← lat_sub]
    refine one_le_norm_lat fun h => hab ?_
    rw [sub_eq_zero.1 h]
  have hd : Disjoint ((fun z : E × E => z.1 - z.2) '' (F ×ˢ F)) (lat '' {k : Site | k ≠ 0}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ ⟨k, hk, hab⟩
    refine Set.disjoint_left.1 (hF.disj k hk) ha ?_
    change a - lat k ∈ F
    rw [hab]
    simpa using hb
  obtain ⟨δ, hδ, h⟩ := hd.exists_thickenings hC hL
  refine ⟨δ, hδ, fun m m' hm x hx y hy => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : lat (m' - m) ∈ lat '' {k : Site | k ≠ 0} :=
    ⟨m' - m, sub_ne_zero.2 hm.symm, rfl⟩
  refine Set.disjoint_left.1 h ?_ (Metric.self_subset_thickening hδ _ h1)
  refine Metric.mem_thickening_iff.2
    ⟨(x - lat m) - (y - lat m'), ⟨(x - lat m, y - lat m'), ⟨hx, hy⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, lat_sub,
    show lat m' - lat m - (x - lat m - (y - lat m')) = -(x - y) by abel, norm_neg]
  exact hlt

lemma length_le_D (hne : F.Nonempty) {δ : ℝ}
    (hδ : ∀ m m' : Site, m ≠ m' → ∀ x ∈ at' F m, ∀ y ∈ at' F m', δ ≤ ‖x - y‖)
    (l : List Site) {m : Site} (h : (m :: l).IsChain (· ≠ ·)) {x : E} (hx : x ∈ at' F m) (q : E) :
    δ * l.length ≤ D F l x q := by
  induction l generalizing m x with
  | nil => simpa using D_nonneg (F := F) [] x q
  | cons a l ih =>
    have h' := List.isChain_cons_cons.1 h
    refine le_D_cons hne fun y hy => ?_
    have h1 := hδ m a h'.1 x hx y hy
    have h2 := ih h'.2 hy
    rw [List.length_cons]
    push_cast
    linarith

lemma lists_finite {S : Set Site} (hS : S.Finite) (n : ℕ) :
    {l : List Site | l.length ≤ n ∧ ∀ m ∈ l, m ∈ S}.Finite := by
  have : Finite S := hS.to_subtype
  refine ((List.finite_length_le S n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨h1, h2⟩
  refine ⟨l.attachWith (· ∈ S) h2, ?_, ?_⟩
  · simpa using h1
  · exact List.attachWith_map_subtype_val h2

/-- only finitely many planes meet a bounded region -/
lemma words_finite (hF : Body F) (r : ℝ) :
    {w : W | ∃ p q : E, ‖p‖ ≤ r ∧ D F (red w) p q ≤ r}.Finite := by
  obtain ⟨δ, hδ, hsep⟩ := exists_sep hF
  obtain ⟨R, hR⟩ := hF.compact.isBounded.subset_closedBall (0 : E)
  refine ((lists_finite (lat_finite (R + r + r)) ⌈(r + δ) / δ⌉₊).image pr).subset ?_
  rintro w ⟨p, q, hp, hD⟩
  refine ⟨red w, ⟨?_, fun m hm => ?_⟩, pr_red w⟩
  · have hc := red_chain w
    cases hl : red w with
    | nil => simp
    | cons m l =>
      rw [hl] at hc hD
      obtain ⟨x, hx, h1⟩ := D_attained hF.compact hF.ne m l p q
      have h2 := length_le_D hF.ne hsep l hc hx q
      have h3 : ((m :: l).length : ℝ) ≤ (r + δ) / δ := by
        rw [le_div_iff₀ hδ, List.length_cons]
        push_cast
        linarith [norm_nonneg (p - x)]
      exact_mod_cast h3.trans (Nat.le_ceil _)
  · obtain ⟨x, hx, h1⟩ := D_visit hF.compact hF.ne hm p q
    have h2 : ‖x - lat m‖ ≤ R := by simpa using hR hx
    change ‖lat m‖ ≤ R + r + r
    have h3 : lat m = p - (p - x) - (x - lat m) := by abel
    have h4 := norm_sub_le (p - (p - x)) (x - lat m)
    have h5 := norm_sub_le p (p - x)
    rw [← h3] at h4
    linarith

theorem X_proper (hF : Body F) : ProperSpace (X hF) := by
  refine ⟨fun x r => ?_⟩
  obtain ⟨w, p, rfl⟩ := exists_pl hF x
  have hK := (words_finite hF (max r ‖p‖)).isCompact_biUnion
    (f := fun u => pl hF (w * u) '' Metric.closedBall p r)
    fun u _ => (isCompact_closedBall p r).image (pl_isometry hF (w * u)).continuous
  refine hK.of_isClosed_subset Metric.isClosed_closedBall fun y hy => ?_
  obtain ⟨w', q, rfl⟩ := exists_pl hF y
  rw [Metric.mem_closedBall, dist_comm, dist_pl] at hy
  refine Set.mem_biUnion (x := w⁻¹ * w')
    ⟨p, q, le_max_right _ _, hy.trans (le_max_left _ _)⟩ ⟨q, ?_, by rw [mul_inv_cancel_left]⟩
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  exact (norm_le_D hF.ne _ p q).trans hy

theorem smul_properlyDisc (hF : Body F) (K : Set (X hF)) (hK : IsCompact K) :
    Set.Finite {g : G | ∃ x ∈ K, g • x ∈ K} := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (pl hF 1 0)
  have key : ∀ w p, pl hF w p ∈ K →
      w ∈ {w : W | ∃ p q : E, ‖p‖ ≤ max r 0 ∧ D F (red w) p q ≤ max r 0} ∧ ‖p‖ ≤ r := by
    intro w p h
    have h1 := hr h
    rw [Metric.mem_closedBall, dist_comm, dist_pl, inv_one, one_mul] at h1
    refine ⟨⟨0, p, by simp, h1.trans (le_max_left _ _)⟩, ?_⟩
    simpa using (norm_le_D hF.ne _ 0 p).trans h1
  have hA := words_finite hF (max r 0)
  refine ((hA.prod (hA.prod (lat_finite (r + r)))).image
    fun z => (⟨z.1 * (shift z.2.2 z.2.1)⁻¹, Multiplicative.ofAdd z.2.2⟩ : G)).subset ?_
  rintro g ⟨x, hx, hgx⟩
  obtain ⟨w, p, rfl⟩ := exists_pl hF x
  rw [smul_pl] at hgx
  obtain ⟨h1, h2⟩ := key _ _ hx
  obtain ⟨h3, h4⟩ := key _ _ hgx
  refine ⟨(g.left * shift g.right.toAdd w, w, g.right.toAdd), ⟨h3, h1, ?_⟩, ?_⟩
  · change ‖lat g.right.toAdd‖ ≤ r + r
    have h5 := norm_sub_le (p + lat g.right.toAdd) p
    rw [add_sub_cancel_left] at h5
    linarith
  · exact SemidirectProduct.ext (mul_inv_cancel_right _ _) rfl

lemma norm_sub_floor (p : E) : ‖p - lat (⌊p 0⌋, ⌊p 1⌋)‖ ≤ 2 := by
  have h : ‖p - lat (⌊p 0⌋, ⌊p 1⌋)‖ ^ 2 = Int.fract (p 0) ^ 2 + Int.fract (p 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [lat]
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  rw [h]
  nlinarith [Int.fract_nonneg (p 0), Int.fract_nonneg (p 1), Int.fract_lt_one (p 0),
    Int.fract_lt_one (p 1)]

theorem smul_cocompact (hF : Body F) :
    ∃ K : Set (X hF), IsCompact K ∧ ∀ x : X hF, ∃ g : G, ∃ y ∈ K, g • y = x := by
  refine ⟨pl hF 1 '' Metric.closedBall 0 2,
    (isCompact_closedBall 0 2).image (pl_isometry hF 1).continuous, fun x => ?_⟩
  obtain ⟨w, p, rfl⟩ := exists_pl hF x
  refine ⟨⟨w, Multiplicative.ofAdd (⌊p 0⌋, ⌊p 1⌋)⟩, _,
    ⟨p - lat (⌊p 0⌋, ⌊p 1⌋), ?_, rfl⟩, ?_⟩
  · simpa using norm_sub_floor p
  · rw [smul_pl]
    simp

/-- what is left to refute the statement: four facts about the space X hF -/
theorem refute (hF : Body F) (h1 : catZero (X hF)) (h2 : geodesicallyComplete (X hF))
    (h3 : ∃ γ : ℝ → X hF, Isometry γ ∧ ¬ boundsFlat γ (Set.Ici 0))
    (h4 : ¬ ∃ (γ : ℝ → X hF) (g : G) (τ : ℝ),
        Isometry γ ∧ 0 < τ ∧ (∀ t : ℝ, g • γ t = γ (t + τ)) ∧
        ∀ w : ℝ, 0 < w → ¬ boundsFlat γ (Set.Icc 0 w)) :
    ¬ ∀ (X G : Type) [MetricSpace X] [ProperSpace X] [Group G] [MulAction G X],
      catZero X → geodesicallyComplete X →
      (∀ g : G, Isometry (fun x : X => g • x)) →
      (∀ K : Set X, IsCompact K →
        Set.Finite {g : G | ∃ x ∈ K, g • x ∈ K}) →
      (∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ y ∈ K, g • y = x) →
      (∃ γ : ℝ → X, Isometry γ ∧ ¬ boundsFlat γ (Set.Ici 0)) →
      ∃ (γ : ℝ → X) (g : G) (τ : ℝ),
        Isometry γ ∧ 0 < τ ∧ (∀ t : ℝ, g • γ t = γ (t + τ)) ∧
        ∀ w : ℝ, 0 < w → ¬ boundsFlat γ (Set.Icc 0 w) := by
  intro H
  have := X_proper hF
  exact h4 (H (X hF) G h1 h2 (smul_isometry hF) (smul_properlyDisc hF) (smul_cocompact hF) h3)

end proper

namespace Cat


/-- strong convexity of the square: phi^2 - norm^2 is convex on C -/
def SC (C : Set E) (φ : E → ℝ) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 →
    φ (α • p + β • q) ^ 2 ≤ α * φ p ^ 2 + β * φ q ^ 2 - α * β * ‖p - q‖ ^ 2

/-- the extension of phi from C to the plane glued along C -/
noncomputable def ext (C : Set E) (φ : E → ℝ) (p : E) : ℝ := ⨅ a : C, φ a + ‖(a : E) - p‖

lemma nsq (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

lemma norm_comb (p q : E) {α β : ℝ} (h : α + β = 1) :
    ‖α • p + β • q‖ ^ 2 = α * ‖p‖ ^ 2 + β * ‖q‖ ^ 2 - α * β * ‖p - q‖ ^ 2 := by
  obtain rfl : β = 1 - α := by linarith
  simp only [nsq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

lemma SC_iff {C : Set E} (hC : Convex ℝ C) (φ : E → ℝ) :
    SC C φ ↔ ConvexOn ℝ C (fun p => φ p ^ 2 - ‖p‖ ^ 2) := by
  constructor
  · intro h
    refine ⟨hC, fun p hp q hq α β hα hβ hab => ?_⟩
    have := h p hp q hq α β hα hβ hab
    simp only [smul_eq_mul]
    rw [norm_comb p q hab]
    linarith
  · intro h p hp q hq α β hα hβ hab
    have := h.2 hp hq hα hβ hab
    simp only [smul_eq_mul] at this
    rw [norm_comb p q hab] at this
    linarith

lemma pos_comb {α β S1 S2 : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1)
    (h1 : 0 < S1) (h2 : 0 < S2) : 0 < α * S1 + β * S2 := by
  rcases hα.eq_or_lt with h0 | h0
  · have : β = 1 := by linarith
    subst this; rw [← h0]; linarith
  · have := mul_pos h0 h1
    have := mul_nonneg hβ h2.le
    linarith

lemma scalar_quad {α β S1 S2 S : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1)
    (h1 : 0 < S1) (h2 : 0 < S2) (hS : S = α * S1 + β * S2) (a b p q : ℝ) :
    (1 + S) / S * (α * (1 + S1) / (1 + S) * a + β * (1 + S2) / (1 + S) * b
        - (α * p + β * q)) ^ 2 ≤
      α * ((1 + S1) / S1) * (a - p) ^ 2 + β * ((1 + S2) / S2) * (b - q) ^ 2
        + α * β * (1 + S1) * (1 + S2) / (1 + S) * (a - b) ^ 2 - α * β * (p - q) ^ 2 := by
  have hS0 : 0 < S := hS ▸ pos_comb hα hβ h h1 h2
  have h1S : (1 + S) ≠ 0 := by positivity
  have e1 : (1 + S) / S * (α * (1 + S1) / (1 + S) * a + β * (1 + S2) / (1 + S) * b
        - (α * p + β * q)) ^ 2 =
      (α * ((1 + S1) * a - p) + β * ((1 + S2) * b - q)) ^ 2 / S
        - (α * (1 + S1) * a + β * (1 + S2) * b) ^ 2 / (1 + S) + (α * p + β * q) ^ 2 := by
    field_simp
    ring
  have e2 : α * β * (1 + S1) * (1 + S2) / (1 + S) * (a - b) ^ 2 =
      α * (1 + S1) * a ^ 2 + β * (1 + S2) * b ^ 2
        - (α * (1 + S1) * a + β * (1 + S2) * b) ^ 2 / (1 + S) := by
    have hT : 1 + S = α * (1 + S1) + β * (1 + S2) := by rw [hS]; linear_combination -h
    field_simp
    rw [hT]
    ring
  have e3 : ∀ s x y : ℝ, 0 < s → (1 + s) / s * (x - y) ^ 2 =
      ((1 + s) * x - y) ^ 2 / s - (1 + s) * x ^ 2 + y ^ 2 := by
    intro s x y hs
    field_simp
    ring
  have e4 : (α * ((1 + S1) * a - p) + β * ((1 + S2) * b - q)) ^ 2 / S ≤
      α * (((1 + S1) * a - p) ^ 2 / S1) + β * (((1 + S2) * b - q) ^ 2 / S2) := by
    generalize (1 + S1) * a - p = X
    generalize (1 + S2) * b - q = Y
    have : α * (X ^ 2 / S1) + β * (Y ^ 2 / S2) - (α * X + β * Y) ^ 2 / S =
        α * β / (S1 * S2 * S) * (S2 * X - S1 * Y) ^ 2 := by
      field_simp
      rw [hS]
      ring
    have h3 : 0 ≤ α * β / (S1 * S2 * S) * (S2 * X - S1 * Y) ^ 2 := by positivity
    linarith
  have e5 : α * β * (p - q) ^ 2 = α * p ^ 2 + β * q ^ 2 - (α * p + β * q) ^ 2 := by
    obtain rfl : β = 1 - α := by linarith
    ring
  have e6 : α * ((1 + S1) / S1) * (a - p) ^ 2 =
      α * (((1 + S1) * a - p) ^ 2 / S1 - (1 + S1) * a ^ 2 + p ^ 2) := by
    rw [mul_assoc, e3 S1 a p h1]
  have e7 : β * ((1 + S2) / S2) * (b - q) ^ 2 =
      β * (((1 + S2) * b - q) ^ 2 / S2 - (1 + S2) * b ^ 2 + q ^ 2) := by
    rw [mul_assoc, e3 S2 b q h2]
  rw [e1, e2, e5, e6, e7]
  linarith

lemma quad {α β S1 S2 S : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1)
    (h1 : 0 < S1) (h2 : 0 < S2) (hS : S = α * S1 + β * S2) (a b p q : E) :
    (1 + S) / S * ‖(α * (1 + S1) / (1 + S)) • a + (β * (1 + S2) / (1 + S)) • b
        - (α • p + β • q)‖ ^ 2 ≤
      α * ((1 + S1) / S1) * ‖a - p‖ ^ 2 + β * ((1 + S2) / S2) * ‖b - q‖ ^ 2
        + α * β * (1 + S1) * (1 + S2) / (1 + S) * ‖a - b‖ ^ 2 - α * β * ‖p - q‖ ^ 2 := by
  have k0 := scalar_quad hα hβ h h1 h2 hS (a 0) (b 0) (p 0) (q 0)
  have k1 := scalar_quad hα hβ h h1 h2 hS (a 1) (b 1) (p 1) (q 1)
  simp only [nsq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  linarith

lemma core {C : Set E} (hC : Convex ℝ C) {φ : E → ℝ} (h0 : ∀ a ∈ C, 0 ≤ φ a) (h : SC C φ)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (p q : E) {u u' v v' α β : ℝ}
    (hu : φ a < u) (hu' : ‖a - p‖ < u') (hv : φ b < v) (hv' : ‖b - q‖ < v')
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) :
    ∃ c ∈ C, (φ c + ‖c - (α • p + β • q)‖) ^ 2 ≤
      α * (u + u') ^ 2 + β * (v + v') ^ 2 - α * β * ‖p - q‖ ^ 2 := by
  have u0 : 0 < u := (h0 a ha).trans_lt hu
  have v0 : 0 < v := (h0 b hb).trans_lt hv
  have u0' : 0 < u' := (norm_nonneg _).trans_lt hu'
  have v0' : 0 < v' := (norm_nonneg _).trans_lt hv'
  obtain ⟨S1, hS1⟩ : ∃ S1, S1 = u' / u := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2, S2 = v' / v := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = α * S1 + β * S2 := ⟨_, rfl⟩
  have p1 : 0 < S1 := hS1 ▸ div_pos u0' u0
  have p2 : 0 < S2 := hS2 ▸ div_pos v0' v0
  have pS : 0 < S := hS ▸ pos_comb hα hβ hab p1 p2
  have hT : α * (1 + S1) + β * (1 + S2) = 1 + S := by rw [hS]; linear_combination hab
  have hl : 0 ≤ α * (1 + S1) / (1 + S) := by positivity
  have hm : 0 ≤ β * (1 + S2) / (1 + S) := by positivity
  have hlm : α * (1 + S1) / (1 + S) + β * (1 + S2) / (1 + S) = 1 := by
    rw [← add_div, hT, div_self (by positivity)]
  refine ⟨_, hC ha hb hl hm hlm, ?_⟩
  have e1 := h a ha b hb _ _ hl hm hlm
  have e2 := quad hα hβ hab p1 p2 hS a b p q
  generalize ‖(α * (1 + S1) / (1 + S)) • a + (β * (1 + S2) / (1 + S)) • b
        - (α • p + β • q)‖ = g at *
  generalize φ ((α * (1 + S1) / (1 + S)) • a + (β * (1 + S2) / (1 + S)) • b) = f at *
  have e3 : (f + g) ^ 2 ≤ (1 + S) * f ^ 2 + (1 + S) / S * g ^ 2 := by
    have : (1 + S) * f ^ 2 + (1 + S) / S * g ^ 2 - (f + g) ^ 2 = (S * f - g) ^ 2 / S := by
      field_simp
      ring
    have : 0 ≤ (S * f - g) ^ 2 / S := by positivity
    linarith
  have e4 : (1 + S) * f ^ 2 ≤ α * (1 + S1) * φ a ^ 2 + β * (1 + S2) * φ b ^ 2
      - α * β * (1 + S1) * (1 + S2) / (1 + S) * ‖a - b‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1 + S by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  have e5 : α * (1 + S1) * φ a ^ 2 ≤ α * (1 + S1) * u ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 a ha) hu.le 2) (by positivity)
  have e6 : β * (1 + S2) * φ b ^ 2 ≤ β * (1 + S2) * v ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 b hb) hv.le 2) (by positivity)
  have e7 : α * ((1 + S1) / S1) * ‖a - p‖ ^ 2 ≤ α * ((1 + S1) / S1) * u' ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu'.le 2) (by positivity)
  have e8 : β * ((1 + S2) / S2) * ‖b - q‖ ^ 2 ≤ β * ((1 + S2) / S2) * v' ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv'.le 2) (by positivity)
  have e9 : α * (1 + S1) * u ^ 2 + α * ((1 + S1) / S1) * u' ^ 2 = α * (u + u') ^ 2 := by
    rw [hS1]; field_simp
  have e10 : β * (1 + S2) * v ^ 2 + β * ((1 + S2) / S2) * v' ^ 2 = β * (v + v') ^ 2 := by
    rw [hS2]; field_simp
  linarith

lemma bdd0 {ι : Type*} {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : BddBelow (Set.range f) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact h i⟩

lemma ext_le {C : Set E} {φ : E → ℝ} (h0 : ∀ a ∈ C, 0 ≤ φ a) {a : E} (ha : a ∈ C) (p : E) :
    ext C φ p ≤ φ a + ‖a - p‖ :=
  ciInf_le (bdd0 fun i : C => add_nonneg (h0 i i.2) (norm_nonneg ((i : E) - p))) ⟨a, ha⟩

lemma ext_nonneg {C : Set E} {φ : E → ℝ} (h0 : ∀ a ∈ C, 0 ≤ φ a) (p : E) : 0 ≤ ext C φ p :=
  Real.iInf_nonneg fun i : C => add_nonneg (h0 i i.2) (norm_nonneg _)

/-- the extension lemma -/
theorem ext_SC {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) {φ : E → ℝ}
    (h0 : ∀ a ∈ C, 0 ≤ φ a) (h : SC C φ) : SC Set.univ (ext C φ) := by
  have : Nonempty C := hne.to_subtype
  intro p _ q _ α β hα hβ hab
  have near : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ a ∈ C, ∃ u u' : ℝ, φ a < u ∧ ‖a - x‖ < u' ∧
      u + u' = ext C φ x + ε := by
    intro x ε hε
    have hlt : (⨅ a : C, φ a + ‖(a : E) - x‖) < ext C φ x + ε := by
      change ext C φ x < _
      linarith
    obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt hlt
    refine ⟨a, a.2, φ a + (ext C φ x + ε - (φ a + ‖(a : E) - x‖)) / 2,
      ‖(a : E) - x‖ + (ext C φ x + ε - (φ a + ‖(a : E) - x‖)) / 2, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · ring
  have step : ∀ ε : ℝ, 0 < ε → ext C φ (α • p + β • q) ^ 2 ≤
      α * (ext C φ p + ε) ^ 2 + β * (ext C φ q + ε) ^ 2 - α * β * ‖p - q‖ ^ 2 := by
    intro ε hε
    obtain ⟨a, ha, u, u', hu, hu', hs⟩ := near p ε hε
    obtain ⟨b, hb, v, v', hv, hv', ht⟩ := near q ε hε
    obtain ⟨c, hc, hcc⟩ := core hC h0 h ha hb p q hu hu' hv hv' hα hβ hab
    rw [hs, ht] at hcc
    exact (pow_le_pow_left₀ (ext_nonneg h0 _) (ext_le h0 hc _) 2).trans hcc
  have hcont : Continuous fun ε : ℝ =>
      α * (ext C φ p + ε) ^ 2 + β * (ext C φ q + ε) ^ 2 - α * β * ‖p - q‖ ^ 2 := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => step ε hε)

/-- nonnegative, 1-Lipschitz, square strongly convex: what a distance function looks like -/
structure Good (φ : E → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ φ p
  lip : ∀ p q, φ p ≤ φ q + ‖p - q‖
  sc : SC Set.univ φ

lemma ext_lip {C : Set E} (hne : C.Nonempty) {φ : E → ℝ} (h0 : ∀ a ∈ C, 0 ≤ φ a) (p q : E) :
    ext C φ p ≤ ext C φ q + ‖p - q‖ := by
  have : Nonempty C := hne.to_subtype
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun a => ?_
  have h1 := ext_le h0 a.2 p
  have h2 : ‖(a : E) - p‖ ≤ ‖(a : E) - q‖ + ‖p - q‖ := by
    rw [norm_sub_rev p q]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

lemma ext_good {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) {φ : E → ℝ} (h : Good φ) :
    Good (ext C φ) :=
  ⟨ext_nonneg fun a _ => h.nonneg a, ext_lip hne fun a _ => h.nonneg a,
    ext_SC hC hne (fun a _ => h.nonneg a)
      fun p _ q _ => h.sc p (Set.mem_univ p) q (Set.mem_univ q)⟩

lemma ext_eq {C : Set E} {φ : E → ℝ} (h : Good φ) {a : E} (ha : a ∈ C) :
    ext C φ a = φ a := by
  have : Nonempty C := ⟨⟨a, ha⟩⟩
  apply le_antisymm
  · simpa using ext_le (fun a _ => h.nonneg a) ha a
  · refine le_ciInf fun b => ?_
    have := h.lip a b
    rwa [norm_sub_rev] at this

lemma Good.convexOn {φ : E → ℝ} (h : Good φ) : ConvexOn ℝ Set.univ φ := by
  refine ⟨convex_univ, fun p _ q _ α β hα hβ hab => ?_⟩
  have h1 := h.sc p (Set.mem_univ p) q (Set.mem_univ q) α β hα hβ hab
  have h2 : (φ p - φ q) ^ 2 ≤ ‖p - q‖ ^ 2 := by
    apply sq_le_sq'
    · have := h.lip q p
      rw [norm_sub_rev] at this
      linarith
    · have := h.lip p q
      linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα hβ)
  simp only [smul_eq_mul]
  have h4 : 0 ≤ α * φ p + β * φ q :=
    add_nonneg (mul_nonneg hα (h.nonneg p)) (mul_nonneg hβ (h.nonneg q))
  refine (pow_le_pow_iff_left₀ (h.nonneg _) h4 two_ne_zero).1 (h1.trans ?_)
  have h5 : (α * φ p + β * φ q) ^ 2 =
      α * φ p ^ 2 + β * φ q ^ 2 - α * β * (φ p - φ q) ^ 2 := by
    obtain rfl : β = 1 - α := by linarith
    ring
  linarith

lemma good_norm (z : E) : Good fun p => ‖z - p‖ := by
  refine ⟨fun p => norm_nonneg _, fun p q => ?_, fun p _ q _ α β hα hβ hab => ?_⟩
  · have := norm_sub_le_norm_sub_add_norm_sub z q p
    rwa [norm_sub_rev q p] at this
  · have h := norm_comb (z - p) (z - q) hab
    have e : z - (α • p + β • q) = α • (z - p) + β • (z - q) := by
      obtain rfl : β = 1 - α := by linarith
      module
    have e' : z - p - (z - q) = -(p - q) := by abel
    change ‖z - (α • p + β • q)‖ ^ 2 ≤ _
    rw [e, h, e', norm_neg]

lemma at'_nonempty {F : Set E} (hF : F.Nonempty) (m : Site) : (at' F m).Nonempty := by
  obtain ⟨x, hx⟩ := hF
  exact ⟨x + lat m, by simpa [at'] using hx⟩

lemma at'_convex {F : Set E} (hF : Convex ℝ F) (m : Site) : Convex ℝ (at' F m) := by
  intro x hx y hy a b ha hb hab
  have h := hF hx hy ha hb hab
  have e : a • x + b • y - lat m = a • (x - lat m) + b • (y - lat m) := by
    obtain rfl : b = 1 - a := by linarith
    module
  change a • x + b • y - lat m ∈ F
  rw [e]
  exact h

lemma D_nonneg (F : Set E) (l : List Site) (p q : E) : 0 ≤ D F l p q := by
  induction l generalizing p with
  | nil => exact norm_nonneg _
  | cons m l ih => exact Real.iInf_nonneg fun x => add_nonneg (norm_nonneg _) (ih x)

/-- the reversed recursion -/
theorem D_append {F : Set E} (hF : F.Nonempty) (l : List Site) (m : Site) (z p : E) :
    D F (l ++ [m]) z p = ext (at' F m) (D F l z) p := by
  have : ∀ k, Nonempty (at' F k) := fun k => (at'_nonempty hF k).to_subtype
  induction l generalizing z with
  | nil => rfl
  | cons k l ih =>
    change (⨅ x : at' F k, ‖z - x‖ + D F (l ++ [m]) x p) =
      ⨅ a : at' F m, (⨅ x : at' F k, ‖z - x‖ + D F l x a) + ‖(a : E) - p‖
    simp only [ih]
    apply le_antisymm
    · refine le_ciInf fun a => ?_
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun x => ?_
      rw [sub_le_iff_le_add]
      calc _ ≤ ‖z - x‖ + ext (at' F m) (D F l x) p :=
            ciInf_le (bdd0 fun x : at' F k => add_nonneg (norm_nonneg (z - x))
              (ext_nonneg (fun a _ => D_nonneg F l x a) p)) x
        _ ≤ ‖z - x‖ + (D F l x a + ‖(a : E) - p‖) := by
            gcongr
            exact ext_le (fun a _ => D_nonneg F l x a) a.2 p
        _ = _ := by ring
    · refine le_ciInf fun x => ?_
      rw [← sub_le_iff_le_add']
      refine le_ciInf fun a => ?_
      rw [sub_le_iff_le_add']
      calc _ ≤ (⨅ x : at' F k, ‖z - x‖ + D F l x a) + ‖(a : E) - p‖ :=
            ciInf_le (bdd0 fun a : at' F m => add_nonneg (Real.iInf_nonneg fun x : at' F k =>
              add_nonneg (norm_nonneg (z - x)) (D_nonneg F l x a)) (norm_nonneg ((a : E) - p))) a
        _ ≤ (‖z - x‖ + D F l x a) + ‖(a : E) - p‖ := by
            gcongr
            exact ciInf_le (bdd0 fun x : at' F k =>
              add_nonneg (norm_nonneg (z - x)) (D_nonneg F l x a)) x
        _ = _ := by ring

theorem good_D {F : Set E} (hF : F.Nonempty) (hc : Convex ℝ F) (l : List Site) (z : E) :
    Good (D F l z) := by
  induction l using List.reverseRecOn with
  | nil => exact good_norm z
  | append_singleton l m ih =>
    have e : D F (l ++ [m]) z = ext (at' F m) (D F l z) := funext fun p => D_append hF l m z p
    rw [e]
    exact ext_good (at'_convex hc m) (at'_nonempty hF m) ih

lemma lim0 {A B K : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε < 1 → A ≤ B + ε * K) : A ≤ B := by
  have hcont : Continuous fun ε : ℝ => B + ε * K := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [zero_mul, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  exact h ε hε.1 hε.2

lemma norm_up (x v : E) (hx : 0 < ‖x‖) (t : ℝ) :
    ‖x - t • v‖ ≤ ‖x‖ - t * (inner ℝ x v / ‖x‖) + t ^ 2 * (‖v‖ ^ 2 / (2 * ‖x‖)) := by
  have h1 : ‖x - t • v‖ ^ 2 = ‖x‖ ^ 2 - 2 * (t * inner ℝ x v) + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h2 : ‖x‖ - t * (inner ℝ x v / ‖x‖) + t ^ 2 * (‖v‖ ^ 2 / (2 * ‖x‖)) =
      (‖x - t • v‖ ^ 2 + ‖x‖ ^ 2) / (2 * ‖x‖) := by
    rw [h1]; field_simp; ring
  rw [h2, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖x - t • v‖ - ‖x‖)]

/-- if c minimises the broken length from p to q over C then the straight continuation of
p c behind c is nearer to C than q -/
lemma reflect {C : Set E} (hC : Convex ℝ C) {p q c a : E} (hc : c ∈ C) (ha : a ∈ C)
    (hL : 0 < ‖p - c‖) (hM : 0 < ‖q - c‖)
    (hmin : ∀ a ∈ C, ‖p - c‖ + ‖q - c‖ ≤ ‖p - a‖ + ‖q - a‖) :
    ‖(a - c) + (‖q - c‖ / ‖p - c‖) • (p - c)‖ ≤ ‖a - q‖ := by
  have hG : inner ℝ (p - c) (a - c) / ‖p - c‖ + inner ℝ (q - c) (a - c) / ‖q - c‖ ≤ 0 := by
    apply lim0 (K := ‖a - c‖ ^ 2 / (2 * ‖p - c‖) + ‖a - c‖ ^ 2 / (2 * ‖q - c‖))
    intro t ht ht1
    have hm := hmin ((1 - t) • c + t • a) (hC hc ha (by linarith) ht.le (by ring))
    have e : ∀ r : E, r - ((1 - t) • c + t • a) = (r - c) - t • (a - c) := by
      intro r; module
    rw [e, e] at hm
    have h1 := norm_up (p - c) (a - c) hL t
    have h2 := norm_up (q - c) (a - c) hM t
    have h3 : t * (inner ℝ (p - c) (a - c) / ‖p - c‖ + inner ℝ (q - c) (a - c) / ‖q - c‖) ≤
        t * (0 + t * (‖a - c‖ ^ 2 / (2 * ‖p - c‖) + ‖a - c‖ ^ 2 / (2 * ‖q - c‖))) := by
      linarith
    exact le_of_mul_le_mul_left h3 ht
  have e : a - q = (a - c) - (q - c) := by abel
  rw [e]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_add_sq_real, norm_sub_sq_real (a - c) (q - c), real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_comm (p - c) (a - c), real_inner_comm (q - c) (a - c)]
  have e2 : (‖q - c‖ / ‖p - c‖) ^ 2 * ‖p - c‖ ^ 2 = ‖q - c‖ ^ 2 := by field_simp
  have e3 : ‖q - c‖ / ‖p - c‖ * inner ℝ (p - c) (a - c) + inner ℝ (q - c) (a - c) =
      ‖q - c‖ * (inner ℝ (p - c) (a - c) / ‖p - c‖ +
        inner ℝ (q - c) (a - c) / ‖q - c‖) := by field_simp
  have e4 := mul_nonpos_of_nonneg_of_nonpos hM.le hG
  rw [e2]
  linarith

lemma first_order {φ : E → ℝ} (hφ : Good φ) {C : Set E} (hC : Convex ℝ C) {p q c : E}
    (hc : c ∈ C) (hL : 0 < ‖p - c‖) (hM : 0 < ‖q - c‖)
    (hmin : ∀ a ∈ C, ‖p - c‖ + ‖q - c‖ ≤ ‖p - a‖ + ‖q - a‖) :
    (‖p - c‖ + ‖q - c‖) * φ c ≤ ‖q - c‖ * φ p + ‖p - c‖ * ext C φ q := by
  have : Nonempty C := ⟨⟨c, hc⟩⟩
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hL]
  refine le_ciInf fun a => ?_
  rw [div_le_iff₀' hL, sub_le_iff_le_add']
  have hr := reflect hC hc a.2 hL hM hmin
  have hl := hφ.lip (c - (‖q - c‖ / ‖p - c‖) • (p - c)) a
  have e : c - (‖q - c‖ / ‖p - c‖) • (p - c) - (a : E) =
      -(((a : E) - c) + (‖q - c‖ / ‖p - c‖) • (p - c)) := by abel
  rw [e, norm_neg] at hl
  have hcv := hφ.convexOn.2 (Set.mem_univ p)
    (Set.mem_univ (c - (‖q - c‖ / ‖p - c‖) • (p - c)))
    (show 0 ≤ ‖q - c‖ / (‖p - c‖ + ‖q - c‖) by positivity)
    (show 0 ≤ ‖p - c‖ / (‖p - c‖ + ‖q - c‖) by positivity) (by field_simp; ring)
  have e1 : (‖q - c‖ / (‖p - c‖ + ‖q - c‖)) • p + (‖p - c‖ / (‖p - c‖ + ‖q - c‖)) •
      (c - (‖q - c‖ / ‖p - c‖) • (p - c)) = c := by
    generalize ‖p - c‖ = L at *
    generalize ‖q - c‖ = M at *
    have : L + M ≠ 0 := by positivity
    match_scalars <;> field_simp <;> ring
  rw [e1] at hcv
  simp only [smul_eq_mul] at hcv
  have h5 := mul_le_mul_of_nonneg_left hcv (show 0 ≤ ‖p - c‖ + ‖q - c‖ by positivity)
  have e2 : ∀ X Y : ℝ, (‖p - c‖ + ‖q - c‖) * (‖q - c‖ / (‖p - c‖ + ‖q - c‖) * X +
      ‖p - c‖ / (‖p - c‖ + ‖q - c‖) * Y) = ‖q - c‖ * X + ‖p - c‖ * Y := by
    intro X Y; field_simp
  rw [e2] at h5
  have h6 := mul_le_mul_of_nonneg_left (hl.trans (add_le_add_right hr (φ a))) hL.le
  linarith

/-- the break point lemma -/
theorem break_point {φ : E → ℝ} (hφ : Good φ) {C : Set E} (hC : Convex ℝ C) {p q c : E}
    (hc : c ∈ C) (hmin : ∀ a ∈ C, ‖p - c‖ + ‖q - c‖ ≤ ‖p - a‖ + ‖q - a‖) :
    (‖p - c‖ + ‖q - c‖) * φ c ^ 2 ≤ ‖q - c‖ * φ p ^ 2 + ‖p - c‖ * ext C φ q ^ 2
      - ‖p - c‖ * ‖q - c‖ * (‖p - c‖ + ‖q - c‖) := by
  have hψ := ext_good hC ⟨c, hc⟩ hφ
  have hce := ext_eq hφ hc
  rcases (norm_nonneg (p - c)).eq_or_lt with hL | hL
  · have : p = c := by rwa [eq_comm, norm_sub_eq_zero_iff] at hL
    subst this; simp
  rcases (norm_nonneg (q - c)).eq_or_lt with hM | hM
  · have : q = c := by rwa [eq_comm, norm_sub_eq_zero_iff] at hM
    subst this; simp [hce]
  apply lim0 (K := ‖p - c‖ * ‖q - c‖ * (‖p - c‖ + ‖q - c‖))
  intro ε h0 h1
  have n1 : ∀ r : E, ((1 - ε) • c + ε • r) - c = ε • (r - c) := by intro r; module
  have n2 : ∀ r : E, ‖((1 - ε) • c + ε • r) - c‖ = ε * ‖r - c‖ := by
    intro r; rw [n1, norm_smul, Real.norm_eq_abs, abs_of_pos h0]
  have n3 : ∀ r : E, ‖r - ((1 - ε) • c + ε • r)‖ = (1 - ε) * ‖r - c‖ := by
    intro r
    have : r - ((1 - ε) • c + ε • r) = (1 - ε) • (r - c) := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hf := first_order hφ hC (p := (1 - ε) • c + ε • p) (q := (1 - ε) • c + ε • q) hc
    (by rw [n2]; positivity) (by rw [n2]; positivity) (by
      intro a ha
      have k0 := hmin a ha
      have k1 := norm_sub_le_norm_sub_add_norm_sub p ((1 - ε) • c + ε • p) a
      have k2 := norm_sub_le_norm_sub_add_norm_sub q ((1 - ε) • c + ε • q) a
      rw [n3] at k1 k2
      rw [n2, n2]
      linarith)
  rw [n2, n2] at hf
  have s1 := hφ.sc c (Set.mem_univ c) p (Set.mem_univ p) (1 - ε) ε (by linarith) h0.le (by ring)
  have s2 := hψ.sc c (Set.mem_univ c) q (Set.mem_univ q) (1 - ε) ε (by linarith) h0.le (by ring)
  rw [norm_sub_rev c p] at s1
  rw [norm_sub_rev c q, hce] at s2
  have w0 := hφ.nonneg c
  generalize φ ((1 - ε) • c + ε • p) = X at *
  generalize ext C φ ((1 - ε) • c + ε • q) = Y at *
  generalize ‖p - c‖ = L at *
  generalize ‖q - c‖ = M at *
  generalize φ c = W at *
  generalize φ p = P at *
  generalize ext C φ q = Q at *
  have f1 : (L + M) * W ≤ M * X + L * Y := by
    have : ε * ((L + M) * W) ≤ ε * (M * X + L * Y) := by linarith
    exact le_of_mul_le_mul_left this h0
  have f2 : (L + M) * W ^ 2 ≤ M * X ^ 2 + L * Y ^ 2 := by
    have g1 : ((L + M) * W) ^ 2 ≤ (M * X + L * Y) ^ 2 := pow_le_pow_left₀ (by positivity) f1 2
    have g2 : (M * X + L * Y) ^ 2 = (L + M) * (M * X ^ 2 + L * Y ^ 2) - L * M * (X - Y) ^ 2 := by
      ring
    have g3 : 0 ≤ L * M * (X - Y) ^ 2 := by positivity
    have g4 : (L + M) * ((L + M) * W ^ 2) ≤ (L + M) * (M * X ^ 2 + L * Y ^ 2) := by linarith
    exact le_of_mul_le_mul_left g4 (by positivity)
  have t1 := mul_le_mul_of_nonneg_left s1 hM.le
  have t2 := mul_le_mul_of_nonneg_left s2 hL.le
  have t3 : ε * ((L + M) * W ^ 2) ≤ ε * (M * P ^ 2 + L * Q ^ 2 - L * M * (L + M)
      + ε * (L * M * (L + M))) := by linarith
  exact le_of_mul_le_mul_left t3 h0

/-- gluing convex functions on two adjacent intervals -/
theorem glue {h : ℝ → ℝ} {a c b a' b' : ℝ} (h1 : ConvexOn ℝ (Set.Icc a c) h)
    (h2 : ConvexOn ℝ (Set.Icc c b) h) (ha' : a' < c) (hb' : c < b')
    (hs : ∀ x ∈ Set.Icc a c, ∀ y ∈ Set.Icc c b, a' ≤ x → x < c → c < y → y ≤ b' →
      (y - x) * h c ≤ (y - c) * h x + (c - x) * h y) :
    ConvexOn ℝ (Set.Icc a b) h := by
  have sl : ∀ x ∈ Set.Icc a c, ∀ y ∈ Set.Icc c b, x < c → c < y →
      (h c - h x) / (c - x) ≤ (h y - h c) / (y - c) := by
    intro x hx y hy hxc hcy
    have hw : max x a' ∈ Set.Icc a c := ⟨hx.1.trans (le_max_left _ _), (max_lt hxc ha').le⟩
    have hw' : min y b' ∈ Set.Icc c b := ⟨(lt_min hcy hb').le, (min_le_left _ _).trans hy.2⟩
    have hwc := max_lt hxc ha'
    have hcw := lt_min hcy hb'
    have k1 := h1.secant_mono (a := c) ⟨hx.1.trans hxc.le, le_rfl⟩ hx hw hxc.ne hwc.ne
      (le_max_left _ _)
    have k3 := h2.secant_mono (a := c) ⟨le_rfl, hcy.le.trans hy.2⟩ hw' hy hcw.ne' hcy.ne'
      (min_le_left _ _)
    have k2 := hs _ hw _ hw' (le_max_right _ _) hwc hcw (min_le_right _ _)
    have r : ∀ u v s : ℝ, (u - v) / (s - c) = (v - u) / (c - s) := by
      intro u v s
      rw [← neg_sub v u, ← neg_sub c s, neg_div_neg_eq]
    rw [r, r (h (max x a'))] at k1
    refine k1.trans (le_trans ?_ k3)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  apply convexOn_of_slope_mono_adjacent (convex_Icc a b)
  intro x y z hx hz hxy hyz
  rcases le_total z c with hzc | hzc
  · exact h1.slope_mono_adjacent ⟨hx.1, (hxy.trans hyz).le.trans hzc⟩ ⟨hz.1, hzc⟩ hxy hyz
  rcases le_total c x with hcx | hcx
  · exact h2.slope_mono_adjacent ⟨hcx, hx.2⟩ ⟨hzc, hz.2⟩ hxy hyz
  rcases hzc.eq_or_lt with hzc | hzc
  · subst hzc
    exact h1.slope_mono_adjacent ⟨hx.1, hcx⟩ ⟨hz.1, le_rfl⟩ hxy hyz
  rcases hcx.eq_or_lt with hcx | hcx
  · subst hcx
    exact h2.slope_mono_adjacent ⟨le_rfl, hx.2⟩ ⟨hzc.le, hz.2⟩ hxy hyz
  rcases lt_trichotomy y c with hyc | hyc | hyc
  · have k1 := h1.slope_mono_adjacent (y := y) ⟨hx.1, hcx.le⟩ ⟨hx.1.trans hcx.le, le_rfl⟩ hxy hyc
    have k2 := sl y ⟨hx.1.trans hxy.le, hyc.le⟩ z ⟨hzc.le, hz.2⟩ hyc hzc
    refine k1.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at k2 ⊢
    linarith
  · subst hyc
    exact sl x ⟨hx.1, hcx.le⟩ z ⟨hzc.le, hz.2⟩ hcx hzc
  · have k1 := h2.slope_mono_adjacent (y := y) ⟨le_rfl, hzc.le.trans hz.2⟩ ⟨hzc.le, hz.2⟩ hyc hyz
    have k2 := sl x ⟨hx.1, hcx.le⟩ y ⟨hyc.le, hyz.le.trans hz.2⟩ hcx hyc
    refine le_trans ?_ k1
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at k2 ⊢
    linarith

/-- the break point lemma in a form symmetric in the two planes -/
lemma break_sym {f g : E → ℝ} (hf : Good f) (hg : Good g) {C : Set E} (hC : Convex ℝ C)
    {p q c : E} (hc : c ∈ C) (h : g = ext C f ∨ f = ext C g)
    (hmin : ∀ a ∈ C, ‖p - c‖ + ‖q - c‖ ≤ ‖p - a‖ + ‖q - a‖) :
    (‖p - c‖ + ‖q - c‖) * f c ^ 2 ≤ ‖q - c‖ * f p ^ 2 + ‖p - c‖ * g q ^ 2
      - ‖p - c‖ * ‖q - c‖ * (‖p - c‖ + ‖q - c‖) := by
  rcases h with h | h
  · have := break_point hf hC hc hmin
    rwa [← h] at this
  · have := break_point hg hC (p := q) (q := p) hc
      (fun a ha => by have := hmin a ha; linarith)
    rw [← h] at this
    have e : f c = g c := by rw [h]; exact ext_eq hg hc
    rw [e]
    linarith

lemma chord {f g : E → ℝ} (hf : Good f) (hg : Good g) {C : Set E} (hC : Convex ℝ C)
    {u c v : E} (hc : c ∈ C) (h : g = ext C f ∨ f = ext C g)
    (hmin : ∀ a ∈ C, ‖u - c‖ + ‖c - v‖ ≤ ‖u - a‖ + ‖a - v‖) {s r : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ((1 - s) * ‖u - c‖ + r * ‖c - v‖) * f c ^ 2 ≤
      r * ‖c - v‖ * f (u + s • (c - u)) ^ 2 + (1 - s) * ‖u - c‖ * g (c + r • (v - c)) ^ 2
      - (1 - s) * ‖u - c‖ * (r * ‖c - v‖) * ((1 - s) * ‖u - c‖ + r * ‖c - v‖) := by
  have n1 : ‖u + s • (c - u) - c‖ = (1 - s) * ‖u - c‖ := by
    have : u + s • (c - u) - c = (1 - s) • (u - c) := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have n2 : ‖c + r • (v - c) - c‖ = r * ‖c - v‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, norm_sub_rev]
  have n3 : ‖u - (u + s • (c - u))‖ = s * ‖u - c‖ := by
    have : u - (u + s • (c - u)) = s • (u - c) := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  have n4 : ‖v - (c + r • (v - c))‖ = (1 - r) * ‖c - v‖ := by
    have : v - (c + r • (v - c)) = (1 - r) • (v - c) := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_sub_rev]
  have := break_sym hf hg hC (p := u + s • (c - u)) (q := c + r • (v - c)) hc h (by
    intro a ha
    have k0 := hmin a ha
    have k1 := norm_sub_le_norm_sub_add_norm_sub u (u + s • (c - u)) a
    have k2 := norm_sub_le_norm_sub_add_norm_sub v (c + r • (v - c)) a
    rw [n3] at k1
    rw [n4, norm_sub_rev v a] at k2
    rw [n1, n2]
    linarith)
  rwa [n1, n2] at this

/-- arc length of the broken line c 0, c 1, ... up to c i -/
noncomputable def T (c : ℕ → E) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, ‖c j - c (j + 1)‖

lemma T_succ (c : ℕ → E) (i : ℕ) : T c (i + 1) = T c i + ‖c i - c (i + 1)‖ :=
  Finset.sum_range_succ _ _

lemma T_zero (c : ℕ → E) : T c 0 = 0 := Finset.sum_range_zero _

lemma T_mono (c : ℕ → E) : Monotone (T c) :=
  monotone_nat_of_le_succ fun i => by rw [T_succ]; linarith [norm_nonneg (c i - c (i + 1))]

lemma T_nonneg (c : ℕ → E) (i : ℕ) : 0 ≤ T c i := T_zero c ▸ T_mono c (Nat.zero_le i)

lemma piece {φ : E → ℝ} (hφ : Good φ) (u v : E) (a : ℝ) : ∃ G : ℝ → ℝ,
    ConvexOn ℝ (Set.Icc a (a + ‖u - v‖)) G ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      G (a + s * ‖u - v‖) = φ (u + s • (v - u)) ^ 2 - (a + s * ‖u - v‖) ^ 2 := by
  rcases (norm_nonneg (u - v)).eq_or_lt with h0 | h0
  · have : u = v := by rwa [eq_comm, norm_sub_eq_zero_iff] at h0
    subst this
    exact ⟨fun _ => φ u ^ 2 - a ^ 2, convexOn_const _ (convex_Icc _ _), fun s _ => by simp⟩
  refine ⟨fun t => φ (u + ((t - a) / ‖u - v‖) • (v - u)) ^ 2 - t ^ 2, ?_, fun s _ => ?_⟩
  · refine ConvexOn.subset (t := Set.univ) ?_ (Set.subset_univ _) (convex_Icc _ _)
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hab => ?_⟩
    have h := hφ.sc (u + ((x - a) / ‖u - v‖) • (v - u)) (Set.mem_univ _)
      (u + ((y - a) / ‖u - v‖) • (v - u)) (Set.mem_univ _) α β hα hβ hab
    have e1 : u + ((x - a) / ‖u - v‖) • (v - u) - (u + ((y - a) / ‖u - v‖) • (v - u)) =
        ((y - x) / ‖u - v‖) • (u - v) := by
      generalize ‖u - v‖ = L
      match_scalars <;> ring
    have e2 : ‖u + ((x - a) / ‖u - v‖) • (v - u) - (u + ((y - a) / ‖u - v‖) • (v - u))‖ ^ 2 =
        (x - y) ^ 2 := by
      rw [e1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    have e3 : α • (u + ((x - a) / ‖u - v‖) • (v - u)) + β • (u + ((y - a) / ‖u - v‖) • (v - u)) =
        u + ((α * x + β * y - a) / ‖u - v‖) • (v - u) := by
      generalize ‖u - v‖ = L
      obtain rfl : β = 1 - α := by linarith
      match_scalars <;> ring
    rw [e2, e3] at h
    simp only [smul_eq_mul]
    have e4 : (α * x + β * y) ^ 2 = α * x ^ 2 + β * y ^ 2 - α * β * (x - y) ^ 2 := by
      obtain rfl : β = 1 - α := by linarith
      ring
    linarith
  · have : (a + s * ‖u - v‖ - a) / ‖u - v‖ = s := by field_simp; ring
    simp only [this]

/-- along a locally shortest broken line through a chain of planes, the square of a distance
function minus the square of the arc length is convex -/
theorem path_convex {f : ℕ → E → ℝ} {C : ℕ → Set E} {c : ℕ → E} (n : ℕ)
    (hf : ∀ i ≤ n, Good (f i)) (hC : ∀ i < n, Convex ℝ (C i)) (hc : ∀ i < n, c (i + 1) ∈ C i)
    (hstep : ∀ i < n, f (i + 1) = ext (C i) (f i) ∨ f i = ext (C i) (f (i + 1)))
    (hmin : ∀ i < n, ∀ a ∈ C i,
      ‖c i - c (i + 1)‖ + ‖c (i + 1) - c (i + 2)‖ ≤ ‖c i - a‖ + ‖a - c (i + 2)‖)
    (hne : ∀ i, i + 1 < n → c (i + 1) ≠ c (i + 2)) :
    ∃ H : ℝ → ℝ, ConvexOn ℝ (Set.Icc 0 (T c (n + 1))) H ∧
      ∀ i ≤ n, ∀ s ∈ Set.Icc (0 : ℝ) 1, H (T c i + s * ‖c i - c (i + 1)‖) =
        f i (c i + s • (c (i + 1) - c i)) ^ 2 - (T c i + s * ‖c i - c (i + 1)‖) ^ 2 := by
  induction n with
  | zero =>
    obtain ⟨G, hG, hGe⟩ := piece (hf 0 le_rfl) (c 0) (c 1) (T c 0)
    refine ⟨G, ?_, ?_⟩
    · rw [T_succ, T_zero] at *; exact hG
    · intro i hi s hs
      obtain rfl : i = 0 := by omega
      exact hGe s hs
  | succ n ih =>
    obtain ⟨H, hH, hHe⟩ := ih (fun i hi => hf i (by omega)) (fun i hi => hC i (by omega))
      (fun i hi => hc i (by omega)) (fun i hi => hstep i (by omega))
      (fun i hi => hmin i (by omega)) (fun i hi => hne i (by omega))
    obtain ⟨G, hG, hGe⟩ := piece (hf (n + 1) le_rfl) (c (n + 1)) (c (n + 2)) (T c (n + 1))
    have hcn := hc n (by omega)
    have heqf : f n (c (n + 1)) = f (n + 1) (c (n + 1)) := by
      rcases hstep n (by omega) with h | h
      · rw [h, ext_eq (hf n (by omega)) hcn]
      · rw [h, ext_eq (hf (n + 1) le_rfl) hcn]
    have hHc : H (T c (n + 1)) = f n (c (n + 1)) ^ 2 - T c (n + 1) ^ 2 := by
      have := hHe n le_rfl 1 ⟨zero_le_one, le_rfl⟩
      rwa [one_mul, ← T_succ, one_smul, add_sub_cancel] at this
    have hGc : G (T c (n + 1)) = f (n + 1) (c (n + 1)) ^ 2 - T c (n + 1) ^ 2 := by
      have := hGe 0 ⟨le_rfl, zero_le_one⟩
      rwa [zero_mul, add_zero, zero_smul, add_zero] at this
    have hHG : H (T c (n + 1)) = G (T c (n + 1)) := by rw [hHc, hGc, heqf]
    obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun t => if t ≤ T c (n + 1) then H t else G t := ⟨_, rfl⟩
    have K1 : ∀ t, t ≤ T c (n + 1) → K t = H t := fun t ht => by rw [hK]; exact if_pos ht
    have K2 : ∀ t, T c (n + 1) ≤ t → K t = G t := fun t ht => by
      rcases ht.eq_or_lt with h | h
      · rw [← h, K1 _ le_rfl, hHG]
      · rw [hK]; exact if_neg (not_le.2 h)
    refine ⟨K, ?_, ?_⟩
    · obtain ⟨a', ha', hp⟩ : ∃ a' < T c (n + 1), ∀ x, 0 ≤ x → a' ≤ x → x < T c (n + 1) →
          0 < ‖c n - c (n + 1)‖ ∧ T c n ≤ x := by
        rcases (norm_nonneg (c n - c (n + 1))).eq_or_lt with h0 | h0
        · refine ⟨T c (n + 1) - 1, by linarith, fun x hx _ hx' => ?_⟩
          exfalso
          rcases n with _ | k
          · rw [T_succ, T_zero, ← h0] at hx'; linarith
          · rw [eq_comm, norm_sub_eq_zero_iff] at h0
            exact hne k (by omega) h0
        · exact ⟨T c n, by rw [T_succ]; linarith, fun x _ hx _ => ⟨h0, hx⟩⟩
      rw [T_succ c (n + 1)]
      refine glue (c := T c (n + 1)) (a' := a') (b' := T c (n + 1) + 1)
        (hH.congr fun t ht => (K1 t ht.2).symm) (hG.congr fun t ht => (K2 t ht.1).symm)
        ha' (by linarith) ?_
      intro x hx y hy hax hxc hcy _
      obtain ⟨hL, hTx⟩ := hp x hx.1 hax hxc
      have hM : 0 < ‖c (n + 1) - c (n + 2)‖ := by linarith [hy.2]
      have hTn := T_succ c n
      obtain ⟨s, hs⟩ : ∃ s, s = (x - T c n) / ‖c n - c (n + 1)‖ := ⟨_, rfl⟩
      obtain ⟨r, hr⟩ : ∃ r, r = (y - T c (n + 1)) / ‖c (n + 1) - c (n + 2)‖ := ⟨_, rfl⟩
      have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) hL.le
      have hs1 : s ≤ 1 := by rw [hs, div_le_one hL]; linarith
      have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) hM.le
      have hr1 : r ≤ 1 := by rw [hr, div_le_one hM]; linarith [hy.2]
      have hsx : s * ‖c n - c (n + 1)‖ = x - T c n := by rw [hs]; field_simp
      have hry : r * ‖c (n + 1) - c (n + 2)‖ = y - T c (n + 1) := by rw [hr]; field_simp
      have hx1 : (1 - s) * ‖c n - c (n + 1)‖ = T c (n + 1) - x := by linarith
      have key := chord (hf n (by omega)) (hf (n + 1) le_rfl) (hC n (by omega)) hcn
        (hstep n (by omega)) (hmin n (by omega)) hs0 hs1 hr0 hr1
      have hHx := hHe n le_rfl s ⟨hs0, hs1⟩
      have hGy := hGe r ⟨hr0, hr1⟩
      rw [hsx, add_sub_cancel] at hHx
      rw [hry, add_sub_cancel] at hGy
      rw [hry, hx1] at key
      rw [K1 x hxc.le, K2 y hcy.le, K1 _ le_rfl, hHx, hGy, hHc]
      linarith
    · intro i hi s hs
      have hl := norm_nonneg (c i - c (i + 1))
      rcases Nat.lt_or_ge n i with h | h
      · obtain rfl : i = n + 1 := by omega
        rw [K2 _ (by nlinarith [hs.1])]
        exact hGe s hs
      · have h1 : T c (i + 1) ≤ T c (n + 1) := T_mono c (by omega)
        rw [T_succ] at h1
        rw [K1 _ (by nlinarith [hs.2])]
        exact hHe i h s hs

/-- the CAT(0) inequality for a point at arc length t on a locally shortest broken line -/
theorem path_ineq {f : ℕ → E → ℝ} {C : ℕ → Set E} {c : ℕ → E} (n : ℕ)
    (hf : ∀ i ≤ n, Good (f i)) (hC : ∀ i < n, Convex ℝ (C i)) (hc : ∀ i < n, c (i + 1) ∈ C i)
    (hstep : ∀ i < n, f (i + 1) = ext (C i) (f i) ∨ f i = ext (C i) (f (i + 1)))
    (hmin : ∀ i < n, ∀ a ∈ C i,
      ‖c i - c (i + 1)‖ + ‖c (i + 1) - c (i + 2)‖ ≤ ‖c i - a‖ + ‖a - c (i + 2)‖)
    (hne : ∀ i, i + 1 < n → c (i + 1) ≠ c (i + 2))
    {i : ℕ} (hi : i ≤ n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hmid : T c i + s * ‖c i - c (i + 1)‖ = T c (n + 1) / 2) :
    f i (c i + s • (c (i + 1) - c i)) ^ 2 ≤
      (f 0 (c 0) ^ 2 + f n (c (n + 1)) ^ 2) / 2 - T c (n + 1) ^ 2 / 4 := by
  obtain ⟨H, hH, hHe⟩ := path_convex n hf hC hc hstep hmin hne
  have h0 := hHe 0 (Nat.zero_le n) 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hHe n le_rfl 1 ⟨zero_le_one, le_rfl⟩
  have h2 := hHe i hi s hs
  rw [zero_mul, zero_smul, T_zero, add_zero, add_zero] at h0
  rw [one_mul, ← T_succ, one_smul, add_sub_cancel] at h1
  rw [hmid] at h2
  have h3 := hH.2 ⟨le_rfl, T_nonneg c (n + 1)⟩ ⟨T_nonneg c (n + 1), le_rfl⟩
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • T c (n + 1) = T c (n + 1) / 2 := by
    simp only [smul_eq_mul]; ring
  rw [e, h2, h0, h1] at h3
  simp only [smul_eq_mul] at h3
  linarith

lemma D_lip_left (F : Set E) (l : List Site) (p p' q : E) :
    D F l p q ≤ D F l p' q + ‖p - p'‖ := by
  cases l with
  | nil =>
    have := norm_sub_le_norm_sub_add_norm_sub p p' q
    change ‖p - q‖ ≤ ‖p' - q‖ + ‖p - p'‖
    linarith
  | cons k l =>
    change (⨅ x : at' F k, ‖p - x‖ + D F l x q) ≤ (⨅ x : at' F k, ‖p' - x‖ + D F l x q) + _
    rcases isEmpty_or_nonempty (at' F k) with h | h
    · rw [Real.iInf_of_isEmpty, Real.iInf_of_isEmpty]; linarith [norm_nonneg (p - p')]
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun x => ?_
    have h1 := ciInf_le (bdd0 fun x : at' F k =>
      add_nonneg (norm_nonneg (p - x)) (D_nonneg F l x q)) x
    have := norm_sub_le_norm_sub_add_norm_sub p p' x
    linarith

lemma D_cons_le (F : Set E) (l : List Site) (k : Site) (p q : E) {a : E} (ha : a ∈ at' F k) :
    D F (k :: l) p q ≤ ‖p - a‖ + D F l a q :=
  ciInf_le (bdd0 fun x : at' F k => add_nonneg (norm_nonneg (p - x)) (D_nonneg F l x q)) ⟨a, ha⟩

/-- the triangle inequality along a concatenation -/
theorem D_tri {F : Set E} (hF : F.Nonempty) (l l' : List Site) (p m q : E) :
    D F (l ++ l') p q ≤ D F l p m + D F l' m q := by
  induction l generalizing p with
  | nil =>
    have := D_lip_left F l' p m q
    change D F l' p q ≤ ‖p - m‖ + _
    linarith
  | cons k l ih =>
    have : Nonempty (at' F k) := (at'_nonempty hF k).to_subtype
    change _ ≤ (⨅ x : at' F k, ‖p - x‖ + D F l x m) + _
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun x => ?_
    have h1 := D_cons_le F (l ++ l') k p q x.2
    have h2 := ih (x : E)
    rw [List.cons_append]
    linarith

lemma at'_compact {F : Set E} (hF : IsCompact F) (m : Site) : IsCompact (at' F m) := by
  have : at' F m = (fun x => x + lat m) '' F := by
    ext x
    constructor
    · intro h; exact ⟨x - lat m, h, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa [at'] using hy
  rw [this]
  exact hF.image (by fun_prop)

/-- a shortest broken line exists -/
theorem D_attained {F : Set E} (hF : F.Nonempty) (hK : IsCompact F) (l : List Site) (x y : E) :
    ∃ c : ℕ → E, c 0 = x ∧ c (l.length + 1) = y ∧
      (∀ i (h : i < l.length), c (i + 1) ∈ at' F l[i]) ∧ T c (l.length + 1) = D F l x y := by
  induction l generalizing x with
  | nil =>
    refine ⟨fun i => if i = 0 then x else y, by simp, by simp, fun i h => by simp at h, ?_⟩
    simp [T, D]
  | cons k l ih =>
    have hcont : Continuous fun a : E => ‖x - a‖ + D F l a y := by
      have : LipschitzWith 1 fun a : E => D F l a y := LipschitzWith.of_le_add fun p q => by
        rw [dist_eq_norm]; exact D_lip_left F l p q y
      exact (by fun_prop : Continuous fun a : E => ‖x - a‖).add this.continuous
    obtain ⟨a, ha, hmin⟩ := (at'_compact hK k).exists_isMinOn (at'_nonempty hF k)
      hcont.continuousOn
    have : Nonempty (at' F k) := ⟨⟨a, ha⟩⟩
    have he : D F (k :: l) x y = ‖x - a‖ + D F l a y :=
      le_antisymm (D_cons_le F l k x y ha) (le_ciInf fun b => hmin b.2)
    obtain ⟨c, h0, h1, h2, h3⟩ := ih a
    refine ⟨fun i => Nat.casesOn i x c, rfl, h1, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => change c 0 ∈ at' F k; rw [h0]; exact ha
      | succ i => exact h2 i (by simpa using hi)
    · rw [he, ← h3, ← h0]
      change T _ (l.length + 1 + 1) = _
      rw [T, Finset.sum_range_succ']
      exact add_comm _ _

lemma D_prefix {F : Set E} (hF : F.Nonempty) {l : List Site} {c : ℕ → E}
    (hc : ∀ i (h : i < l.length), c (i + 1) ∈ at' F l[i]) (i : ℕ) (hi : i ≤ l.length) (m : E) :
    D F (l.take i) (c 0) m ≤ T c i + ‖c i - m‖ := by
  induction i generalizing m with
  | zero => rw [T_zero, zero_add]; exact le_rfl
  | succ i ih =>
    have h1 := ih (by omega) (c (i + 1))
    rw [List.take_succ_eq_append_getElem (show i < l.length by omega), D_append hF, T_succ]
    have := ext_le (fun a _ => D_nonneg F (l.take i) (c 0) a) (hc i (by omega)) m
    linarith

lemma D_suffix {F : Set E} {l : List Site} {c : ℕ → E}
    (hc : ∀ i (h : i < l.length), c (i + 1) ∈ at' F l[i]) (k : ℕ) :
    ∀ i, i + k = l.length → ∀ m : E, D F (l.drop i) m (c (l.length + 1)) ≤
      ‖m - c (i + 1)‖ + (T c (l.length + 1) - T c (i + 1)) := by
  induction k with
  | zero =>
    intro i hi m
    obtain rfl : i = l.length := by omega
    rw [List.drop_length, sub_self, add_zero]
    exact le_rfl
  | succ k ih =>
    intro i hi m
    have h1 := ih (i + 1) (by omega) (c (i + 1))
    rw [List.drop_eq_getElem_cons (show i < l.length by omega)]
    have h2 := D_cons_le F (l.drop (i + 1)) l[i] m (c (l.length + 1)) (hc i (by omega))
    rw [T_succ c (i + 1)] at h1
    linarith

lemma T_split (c : ℕ → E) (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T c (n + 1)) :
    ∃ i ≤ n, ∃ s ∈ Set.Icc (0 : ℝ) 1, T c i + s * ‖c i - c (i + 1)‖ = t := by
  induction n with
  | zero =>
    rw [T_succ, T_zero, zero_add] at h1
    rcases (norm_nonneg (c 0 - c (0 + 1))).eq_or_lt with h | h
    · exact ⟨0, le_rfl, 0, ⟨le_rfl, zero_le_one⟩, by rw [T_zero]; linarith⟩
    · exact ⟨0, le_rfl, t / ‖c 0 - c (0 + 1)‖, ⟨div_nonneg h0 h.le, (div_le_one h).2 h1⟩, by
        rw [T_zero, zero_add, div_mul_cancel₀ _ h.ne']⟩
  | succ n ih =>
    rcases le_total t (T c (n + 1)) with h | h
    · obtain ⟨i, hi, s, hs, he⟩ := ih h
      exact ⟨i, by omega, s, hs, he⟩
    rw [T_succ] at h1
    rcases (norm_nonneg (c (n + 1) - c (n + 1 + 1))).eq_or_lt with h2 | h2
    · exact ⟨n + 1, le_rfl, 0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
    · refine ⟨n + 1, le_rfl, (t - T c (n + 1)) / ‖c (n + 1) - c (n + 1 + 1)‖,
        ⟨div_nonneg (by linarith) h2.le, (div_le_one h2).2 (by linarith)⟩, ?_⟩
      rw [div_mul_cancel₀ _ h2.ne', add_sub_cancel]

lemma at'_disj {F : Set E} (hF : Body F) {a b : Site} (hab : a ≠ b) {x : E}
    (ha : x ∈ at' F a) (hb : x ∈ at' F b) : False := by
  have ha' : x - lat a ∈ F := ha
  refine Set.disjoint_left.1 (hF.disj (b - a) (sub_ne_zero.2 hab.symm)) ha' ?_
  change x - lat a - lat (b - a) ∈ F
  have : x - lat a - lat (b - a) = x - lat b := by
    have : lat (b - a) = lat b - lat a := by
      ext i; fin_cases i <;> simp [lat]
    rw [this]; abel
  rw [this]
  exact hb

/-- the midpoint inequality of catZero, for a chain l of sites with different neighbours: a midpoint
m in the plane number i, such that every family f of distance functions along the chain satisfies
the CAT(0) inequality -/
theorem cat_midpoint {F : Set E} (hF : Body F) (l : List Site)
    (hl : ∀ i (h : i + 1 < l.length), l[i] ≠ l[i + 1]) (x y : E) :
    ∃ i ≤ l.length, ∃ m : E, D F (l.take i) x m = D F l x y / 2 ∧
      D F (l.drop i) m y = D F l x y / 2 ∧
      ∀ f : ℕ → E → ℝ, (∀ j ≤ l.length, Good (f j)) →
        (∀ j (h : j < l.length),
          f (j + 1) = ext (at' F l[j]) (f j) ∨ f j = ext (at' F l[j]) (f (j + 1))) →
        f i m ^ 2 ≤ (f 0 x ^ 2 + f l.length y ^ 2) / 2 - D F l x y ^ 2 / 4 := by
  have hne : F.Nonempty := hF.nonempty.mono interior_subset
  obtain ⟨c, h0, h1, hc, hT⟩ := D_attained hne hF.compact l x y
  have hd := D_nonneg F l x y
  obtain ⟨i, hi, s, hs, he⟩ := T_split c l.length (t := D F l x y / 2) (by linarith)
    (by rw [hT]; linarith)
  have p1 := D_prefix hne hc i hi (c i + s • (c (i + 1) - c i))
  have p2 := D_suffix hc (l.length - i) i (by omega) (c i + s • (c (i + 1) - c i))
  have p3 := D_tri hne (l.take i) (l.drop i) x (c i + s • (c (i + 1) - c i)) y
  have n1 : ‖c i - (c i + s • (c (i + 1) - c i))‖ = s * ‖c i - c (i + 1)‖ := by
    have : c i - (c i + s • (c (i + 1) - c i)) = s • (c i - c (i + 1)) := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have n2 : ‖c i + s • (c (i + 1) - c i) - c (i + 1)‖ = (1 - s) * ‖c i - c (i + 1)‖ := by
    have : c i + s • (c (i + 1) - c i) - c (i + 1) = (1 - s) • (c i - c (i + 1)) := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
  rw [List.take_append_drop] at p3
  rw [n1, h0] at p1
  rw [n2, h1, hT, T_succ] at p2
  refine ⟨i, hi, c i + s • (c (i + 1) - c i), by linarith, by linarith, fun f hf hstep => ?_⟩
  have key := path_ineq (f := f) (C := fun j => at' F (l.getD j 0)) (c := c) l.length hf
    (fun j _ => at'_convex hF.convex _)
    (fun j hj => by simp only [List.getD_eq_getElem l 0 hj]; exact hc j hj)
    (fun j hj => by simp only [List.getD_eq_getElem l 0 hj]; exact hstep j hj)
    (fun j hj a ha => by
      simp only [List.getD_eq_getElem l 0 hj] at ha
      have q1 := D_prefix hne hc j hj.le a
      have q2 := D_suffix hc (l.length - (j + 1)) (j + 1) (by omega) a
      have q3 := D_tri hne (l.take j) (l.drop j) x a y
      have q4 := D_cons_le F (l.drop (j + 1)) l[j] a y ha
      rw [List.take_append_drop, List.drop_eq_getElem_cons hj] at q3
      rw [sub_self, norm_zero, zero_add] at q4
      rw [h0] at q1
      rw [h1, hT, T_succ, T_succ] at q2
      linarith)
    (fun j hj e => at'_disj hF (hl j hj) (hc j (by omega)) (by rw [e]; exact hc (j + 1) hj))
    hi hs (by rw [he, hT])
  rwa [h0, h1, hT] at key

/-- the same with the distance functions written out: k j is the chain of sites from the plane of z
to the plane number j; neighbouring chains differ by the last site -/
theorem cat_midpoint_lists {F : Set E} (hF : Body F) (l : List Site)
    (hl : ∀ i (h : i + 1 < l.length), l[i] ≠ l[i + 1]) (x y : E) :
    ∃ i ≤ l.length, ∃ m : E, D F (l.take i) x m = D F l x y / 2 ∧
      D F (l.drop i) m y = D F l x y / 2 ∧
      ∀ (z : E) (k : ℕ → List Site),
        (∀ j (h : j < l.length), k (j + 1) = k j ++ [l[j]] ∨ k j = k (j + 1) ++ [l[j]]) →
        D F (k i) z m ^ 2 ≤
          (D F (k 0) z x ^ 2 + D F (k l.length) z y ^ 2) / 2 - D F l x y ^ 2 / 4 := by
  have hne : F.Nonempty := hF.nonempty.mono interior_subset
  obtain ⟨i, hi, m, h1, h2, h3⟩ := cat_midpoint hF l hl x y
  refine ⟨i, hi, m, h1, h2, fun z k hk => ?_⟩
  refine h3 (fun j => D F (k j) z) (fun j _ => good_D hne hF.convex (k j) z) fun j hj => ?_
  rcases hk j hj with h | h
  · left; funext p; simp only [h]; exact D_append hne (k j) l[j] z p
  · right; funext p; simp only [h]; exact D_append hne (k (j + 1)) l[j] z p

end Cat


section catzero
variable {F : Set E}

lemma D_convex (hF : Body F) (l : List Site) (z : E) : ConvexOn ℝ Set.univ (D F l z) :=
  (Cat.good_D hF.ne hF.convex l z).convexOn

/-- one more site at the end of a word: the reduced list grows or shrinks by that site -/
lemma red_mul_s (u : W) (a : Site) :
    red (u * s a) = red u ++ [a] ∨ red u = red (u * s a) ++ [a] := by
  by_cases h : (red u).getLast? = some a
  · right
    obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.1 h
    have hc := red_chain u
    rw [hl'] at hc
    have e : red (u * s a) = l' := by
      apply red_eq hc.left_of_append
      have hu : u = pr l' * s a := by
        rw [← pr_red u, hl', pr_append, pr_cons, pr_nil, mul_one]
      rw [hu, mul_assoc, s_mul_self, mul_one]
    rw [e, hl']
  · left
    apply red_eq
    · rw [List.isChain_append]
      refine ⟨red_chain u, List.isChain_singleton a, ?_⟩
      intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      rintro rfl
      exact h (by rw [hx, hy])
    · rw [pr_append, pr_red, pr_cons, pr_nil, mul_one]

/-- the tree of planes is CAT(0) -/
theorem X_catZero (hF : Body F) : catZero (X hF) := by
  intro x y
  obtain ⟨w, p, rfl⟩ := exists_pl hF x
  obtain ⟨w', q, rfl⟩ := exists_pl hF y
  obtain ⟨l, hch, rfl⟩ : ∃ l : List Site, l.IsChain (· ≠ ·) ∧ w' = w * pr l :=
    ⟨red (w⁻¹ * w'), red_chain _, by rw [pr_red, mul_inv_cancel_left]⟩
  obtain ⟨i, hi, m, h1, h2, h3⟩ := Cat.cat_midpoint_lists hF l
    (fun i h => List.isChain_iff_getElem.1 hch i h) p q
  have hd : dist (pl hF w p) (pl hF (w * pr l) q) = D F l p q := dist_pl_pr hF w hch p q
  have ht : w * pr l = w * pr (l.take i) * pr (l.drop i) := by
    rw [mul_assoc, ← pr_append, List.take_append_drop]
  refine ⟨pl hF (w * pr (l.take i)) m, ?_, ?_, ?_⟩
  · rw [hd, dist_pl_pr hF w (hch.take i), h1]
  · rw [hd, dist_comm, ht, dist_pl_pr hF _ (hch.drop i), h2]
  · intro z
    obtain ⟨u, r, rfl⟩ := exists_pl hF z
    have h4 := h3 r (fun j => red (u⁻¹ * w * pr (l.take j))) (fun j hj => by
      have e : u⁻¹ * w * pr (l.take (j + 1)) = u⁻¹ * w * pr (l.take j) * s l[j] := by
        rw [List.take_succ_eq_append_getElem hj, pr_append, pr_cons, pr_nil, mul_one, mul_assoc,
          mul_assoc, mul_assoc]
      simp only [e]
      exact red_mul_s _ _)
    simp only [List.take_zero, pr_nil, mul_one, List.take_length] at h4
    rw [hd, dist_pl, dist_pl, dist_pl, ← mul_assoc, ← mul_assoc]
    exact h4

end catzero


section axis
variable {F : Set E}

/-- The planar property that remains to be arranged: every closed crossing word that is a square has two
shortest closed paths that are not on the same geodesic. Here `D F l p (p + lat (t + t))` is the length of the
closed path through the site m at the point p. -/
def NoIso (F : Set E) : Prop :=
  ∀ (v : W) (t m : Site) (l : List Site), red (v * shift t v) = m :: l →
    l.getLast? ≠ some (m + (t + t)) →
    ∃ q₁ ∈ at' F m, ∃ q₂ ∈ at' F m,
      (∀ q ∈ at' F m, D F l q₁ (q₁ + lat (t + t)) ≤ D F l q (q + lat (t + t))) ∧
      D F l q₂ (q₂ + lat (t + t)) = D F l q₁ (q₁ + lat (t + t)) ∧
      ‖q₁ - q₂‖ ≤ D F l q₁ (q₁ + lat (t + t)) ∧
      D F l q₂ (q₁ + lat (t + t)) + ‖q₁ - q₂‖ ≠ D F l q₁ (q₁ + lat (t + t)) ∧
      ‖q₂ - q₁‖ + D F l q₁ (q₂ + lat (t + t)) ≠ D F l q₁ (q₁ + lat (t + t))

/-- a plane is not contained in a line -/
lemma exists_off (hF : Body F) {γ : ℝ → X hF} (hγ : Isometry γ) (w : W) :
    ∃ q, pl hF w q ∉ Set.range γ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha⟩ := hcon 0
  obtain ⟨b, hb⟩ := hcon (EuclideanSpace.single 0 1)
  obtain ⟨c, hc⟩ := hcon (EuclideanSpace.single 1 1)
  have h1 : |a - b| = 1 := by
    rw [← Real.dist_eq, ← hγ.dist_eq, ha, hb, dist_pl_same, zero_sub, norm_neg]; simp
  have h2 : |a - c| = 1 := by
    rw [← Real.dist_eq, ← hγ.dist_eq, ha, hc, dist_pl_same, zero_sub, norm_neg]; simp
  have h3 : |b - c| ^ 2 = 2 := by
    rw [← Real.dist_eq, ← hγ.dist_eq, hb, hc, dist_pl_same, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  rw [sq_abs] at h3
  rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h1 | h1 <;>
    rcases abs_eq (zero_le_one' ℝ) |>.1 h2 with h2 | h2
  · have : b - c = 0 := by linarith
    rw [this] at h3; norm_num at h3
  · have : b - c = -2 := by linarith
    rw [this] at h3; norm_num at h3
  · have : b - c = 2 := by linarith
    rw [this] at h3; norm_num at h3
  · have : b - c = 0 := by linarith
    rw [this] at h3; norm_num at h3

/-- the word by which g squared moves the plane w -/
noncomputable def U (g : G) (w : W) : W :=
  (w⁻¹ * g.left * shift g.right.toAdd w) *
    shift g.right.toAdd (w⁻¹ * g.left * shift g.right.toAdd w)

lemma sq_smul_pl (hF : Body F) (g : G) (w : W) (p : E) :
    g ^ 2 • pl hF w p = pl hF (w * U g w) (p + lat (g.right.toAdd + g.right.toAdd)) := by
  rw [pow_two, mul_smul, smul_pl, smul_pl, lat_add, ← add_assoc]
  congr 1
  simp only [U, map_mul, map_inv]
  group

lemma U_step (g : G) (w : W) (m : Site) :
    U g (w * s m) = s m * U g w * s (m + (g.right.toAdd + g.right.toAdd)) := by
  have e : s (m + (g.right.toAdd + g.right.toAdd)) = shift g.right.toAdd (shift g.right.toAdd (s m)) := by
    rw [shift_s, shift_s, add_assoc]
  rw [e]
  have h1 := s_inv m
  simp only [U, map_mul, map_inv, mul_inv_rev]
  rw [h1]
  group

/-- **Every axis bounds a flat strip** when F has the planar property. -/
theorem strip_of_NoIso (hF : Body F) (hP : NoIso F) [ProperSpace (X hF)] (hX : catZero (X hF))
    {γ : ℝ → X hF} (hγ : Isometry γ) {g : G} {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ t, g • γ t = γ (t + τ)) : ∃ w : ℝ, 0 < w ∧ boundsFlat γ (Set.Icc 0 w) := by
  have hG := smul_isometry hF
  have h2 : ∀ t, g ^ 2 • γ t = γ (t + 2 * τ) := by
    intro t
    have := Strip.axis_pow h 2 t
    simpa using this
  set T : Site := g.right.toAdd + g.right.toAdd with hT
  have hge : ∀ z, 2 * τ ≤ dist z (g ^ 2 • z) := Strip.disp_ge hG hγ (by linarith) h2
  have hγd : ∀ a, dist (γ a) (g ^ 2 • γ a) = 2 * τ := by
    intro a
    rw [h2, hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
  have hex : ∃ n, ∃ w p a, γ a = pl hF w p ∧ (red (U g w)).length = n := by
    obtain ⟨w, p, hw⟩ := exists_pl hF (γ 0)
    exact ⟨_, w, p, 0, hw, rfl⟩
  classical
  obtain ⟨n, ⟨w, p, a, ha, hn⟩, hmin⟩ : ∃ n, (∃ w p a, γ a = pl hF w p ∧ (red (U g w)).length = n) ∧
      ∀ k < n, ¬ ∃ w p a, γ a = pl hF w p ∧ (red (U g w)).length = k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  rcases hred : red (U g w) with _ | ⟨m, l⟩
  · -- g squared translates the plane w
    obtain ⟨q, hq⟩ := exists_off hF hγ w
    refine Strip.strip_of_min hX hG hγ hτ h (z := pl hF w q) ?_ hq
    have e1 := hγd a
    rw [ha, sq_smul_pl, dist_pl_mul, hred, D_nil] at e1
    rw [sq_smul_pl, dist_pl_mul, hred, D_nil, ← e1]
    congr 1; abel
  · have hch : (m :: l).IsChain (· ≠ ·) := hred ▸ red_chain (U g w)
    have hlc : l.IsChain (· ≠ ·) := hch.tail
    have e2 : U g w = s m * pr l := by rw [← pr_cons, ← hred, pr_red]
    have dl : ∀ q ∈ at' F m, ∀ r, dist (pl hF w q) (pl hF (w * U g w) r) = D F l q r := by
      intro q hq r
      rw [← pl_glue hF w hq, e2, ← mul_assoc]
      exact dist_pl_pr hF _ hlc q r
    have hxd : D F (m :: l) p (p + lat T) = 2 * τ := by
      have := hγd a
      rwa [ha, sq_smul_pl, dist_pl_mul, hred] at this
    obtain ⟨p', hp', e⟩ := D_attained hF.compact hF.ne m l p (p + lat T)
    rw [hxd] at e
    have hD0 := D_nonneg (F := F) l p' (p + lat T)
    set c := ‖p - p'‖ with hc
    have hc0 : 0 ≤ c := norm_nonneg _
    have hz0 : γ (a + c) = pl hF w p' := by
      apply Strip.between_unique hX (x := pl hF w p) (y := g ^ 2 • pl hF w p)
      · rw [← ha, h2, hγ.dist_eq, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [dist_pl_same, ← ha, hγ.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith
      · rw [sq_smul_pl, dl p' hp', ← sq_smul_pl, ← ha, h2, hγ.dist_eq, Real.dist_eq,
          abs_of_nonpos (by linarith)]
        linarith
    have hdisp : ∀ q ∈ at' F m, dist (pl hF w q) (g ^ 2 • pl hF w q) = D F l q (q + lat T) := by
      intro q hq
      rw [sq_smul_pl, dl q hq]
    have hp2 : D F l p' (p' + lat T) = 2 * τ := by
      rw [← hdisp p' hp', ← hz0]; exact hγd _
    have hcyc : l.getLast? ≠ some (m + T) := by
      intro hlast
      obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 hlast
      have hU : U g (w * s m) = pr l' := by
        rw [U_step, e2, pr_append, pr_cons, pr_nil, mul_one]
        have h1 := s_mul_self m
        have h3 := s_mul_self (m + T)
        calc s m * (s m * (pr l' * s (m + T))) * s (m + T)
            = (s m * s m) * pr l' * (s (m + T) * s (m + T)) := by group
          _ = pr l' := by rw [h1, h3, one_mul, mul_one]
      have hl' : l'.IsChain (· ≠ ·) := (List.isChain_append.1 hlc).1
      apply hmin l'.length
      · rw [← hn, hred]; simp
      · exact ⟨w * s m, p', a + c, by rw [hz0, pl_glue hF w hp'], by rw [hU, red_pr hl']⟩
    obtain ⟨q₁, hq₁, q₂, hq₂, k1, k2, k3, k4, k5⟩ :=
      hP (w⁻¹ * g.left * shift g.right.toAdd w) g.right.toAdd m l hred hcyc
    rw [← hT] at k1 k2 k3 k4 k5
    have e1 : D F l q₁ (q₁ + lat T) = 2 * τ :=
      le_antisymm (hp2 ▸ k1 p' hp') (by rw [← hdisp q₁ hq₁]; exact hge _)
    rw [e1] at k2 k3 k4 k5
    by_cases h1 : pl hF w q₁ ∈ Set.range γ
    · refine Strip.strip_of_min hX hG hγ hτ h (z := pl hF w q₂) (by rw [hdisp q₂ hq₂, k2]) ?_
      rintro ⟨b₂, hb₂⟩
      obtain ⟨b₁, hb₁⟩ := h1
      have hd : ‖q₁ - q₂‖ = |b₁ - b₂| := by
        rw [← dist_pl_same hF w, ← hb₁, ← hb₂, hγ.dist_eq, Real.dist_eq]
      rcases le_total b₁ b₂ with hle | hle
      · apply k4
        rw [abs_of_nonpos (by linarith)] at hd
        rw [← dl q₂ hq₂, ← sq_smul_pl, ← hb₁, ← hb₂, h2, hγ.dist_eq, Real.dist_eq, hd,
          abs_of_nonpos (by linarith)]
        ring
      · apply k5
        rw [abs_of_nonneg (by linarith)] at hd
        rw [norm_sub_rev, ← dl q₁ hq₁, ← sq_smul_pl, ← hb₁, ← hb₂, h2, hγ.dist_eq, Real.dist_eq, hd,
          abs_of_nonpos (by linarith)]
        ring
    · exact Strip.strip_of_min hX hG hγ hτ h (z := pl hF w q₁) (by rw [hdisp q₁ hq₁, e1]) h1

end axis


section planar

/-- A critical path: it starts at z with the unit direction v, crosses the sites of the list at points of K and
arrives at z' with the direction v'. At each site the first-order condition for a shortest path holds for F. -/
def Crit (K F : Set E) : List Site → E → E → E → E → Prop
  | [], z, v, z', v' => v' = v ∧ ∃ r : ℝ, 0 ≤ r ∧ z' = z + r • v
  | m :: l, z, v, z', v' => ∃ x ∈ at' K m, (∃ r : ℝ, 0 ≤ r ∧ x = z + r • v) ∧
      ∃ v₁ : E, ‖v₁‖ = 1 ∧ (∀ y ∈ at' F m, 0 ≤ inner ℝ (v - v₁) (y - x)) ∧ Crit K F l x v₁ z' v'

lemma Crit.mono {K F K' F' : Set E} (hK : K ⊆ K') (hF : F' ⊆ F) {l : List Site} {z v z' v' : E}
    (h : Crit K F l z v z' v') : Crit K' F' l z v z' v' := by
  induction l generalizing z v with
  | nil => exact h
  | cons m l ih =>
    obtain ⟨x, hx, hr, v₁, h1, h2, h3⟩ := h
    exact ⟨x, hK hx, hr, v₁, h1, fun y hy => h2 y (hF hy), ih h3⟩

/-- Calibration: a critical path is shortest, with a linear lower bound for all other end points. -/
lemma Crit.calib {K F : Set E} (hKF : K ⊆ F) (hne : F.Nonempty) {l : List Site} {z v z' v' : E}
    (h : Crit K F l z v z' v') (hv : ‖v‖ = 1) (y y' : E) :
    D F l z z' + inner ℝ v' (y' - z') - inner ℝ v (y - z) ≤ D F l y y' := by
  induction l generalizing z v y with
  | nil =>
    obtain ⟨rfl, r, hr, rfl⟩ := h
    rw [D_nil, D_nil]
    have h1 : ‖z - (z + r • v')‖ = r := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
    have h2 : inner ℝ v' (y' - y) ≤ ‖y - y'‖ := by
      have := real_inner_le_norm v' (y' - y)
      rwa [hv, one_mul, norm_sub_rev] at this
    have h3 : inner ℝ v' (y' - y) = inner ℝ v' (y' - (z + r • v')) + r - inner ℝ v' (y - z) := by
      have e : y' - y = (y' - (z + r • v')) + r • v' - (y - z) := by abel
      rw [e, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]
      ring
    rw [h1]; linarith
  | cons m l ih =>
    obtain ⟨x, hx, ⟨r, hr, hxr⟩, v₁, h1, h2, h3⟩ := h
    apply le_D_cons hne
    intro x' hx'
    have k1 := D_cons_le (show x ∈ at' F m from hKF hx) l z z'
    have k2 : ‖z - x‖ = r := by
      rw [hxr, sub_add_cancel_left, norm_neg, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
    have k3 := ih h3 h1 x'
    have k4 := h2 x' hx'
    have k5 : inner ℝ v (x' - y) ≤ ‖y - x'‖ := by
      have := real_inner_le_norm v (x' - y)
      rwa [hv, one_mul, norm_sub_rev] at this
    have k6 : inner ℝ v (x' - y) = inner ℝ v (x' - x) + r - inner ℝ v (y - z) := by
      have e : x' - y = (x' - x) + r • v - (y - z) := by rw [hxr]; abel
      rw [e, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]
      ring
    rw [inner_sub_left] at k4
    linarith

lemma D_anti {F F' : Set E} (h : F' ⊆ F) (hne : F'.Nonempty) (l : List Site) (p q : E) :
    D F l p q ≤ D F' l p q := by
  induction l generalizing p with
  | nil => exact le_rfl
  | cons m l ih =>
    apply le_D_cons hne
    intro x hx
    exact (D_cons_le (show x ∈ at' F m from h hx) l p q).trans (by linarith [ih x])

/-- The certificate for one closed word: two parallel closed critical paths that cross at points of K. -/
def TwoPaths (K F : Set E) (m : Site) (l : List Site) (T : Site) : Prop :=
  ∃ q₁ ∈ at' K m, ∃ q₂ ∈ at' K m, ∃ a b : E, ‖a‖ = 1 ∧
    Crit K F l q₁ a (q₁ + lat T) b ∧ Crit K F l q₂ a (q₂ + lat T) b ∧
    (∀ y ∈ at' F m, 0 ≤ inner ℝ (b - a) (y - q₁)) ∧ (∀ y ∈ at' F m, 0 ≤ inner ℝ (b - a) (y - q₂)) ∧
    ‖q₁ - q₂‖ ≤ D F l q₁ (q₁ + lat T) ∧
    inner ℝ a (q₂ - q₁) < ‖q₂ - q₁‖ ∧ - ‖q₂ - q₁‖ < inner ℝ b (q₂ - q₁)

lemma TwoPaths.mono {K F K' F' : Set E} (hK : K ⊆ K') (hF : F' ⊆ F) (hne : F'.Nonempty) {m : Site}
    {l : List Site} {T : Site} (h : TwoPaths K F m l T) : TwoPaths K' F' m l T := by
  obtain ⟨q₁, h1, q₂, h2, a, b, ha, c1, c2, d1, d2, e, f1, f2⟩ := h
  exact ⟨q₁, hK h1, q₂, hK h2, a, b, ha, c1.mono hK hF, c2.mono hK hF, fun y hy => d1 y (hF hy),
    fun y hy => d2 y (hF hy), e.trans (D_anti hF hne _ _ _), f1, f2⟩

/-- the closed words that matter -/
def IsWord (m : Site) (l : List Site) (T : Site) : Prop :=
  ∃ (v : W) (t : Site), T = t + t ∧ red (v * shift t v) = m :: l ∧ l.getLast? ≠ some (m + T)

lemma noIso_of_twoPaths {F : Set E} (hne : F.Nonempty)
    (h : ∀ m l T, IsWord m l T → TwoPaths F F m l T) : NoIso F := by
  intro v t m l hred hcyc
  obtain ⟨q₁, h1, q₂, h2, a, b, ha, c1, c2, d1, d2, e, f1, f2⟩ := h m l (t + t) ⟨v, t, rfl, hred, hcyc⟩
  have k1 := c1.calib subset_rfl hne ha
  have k2 := c2.calib subset_rfl hne ha
  have s1 : ∀ q ∈ at' F m, D F l q₁ (q₁ + lat (t + t)) ≤ D F l q (q + lat (t + t)) := by
    intro q hq
    have := k1 q (q + lat (t + t))
    have h3 := d1 q hq
    rw [add_sub_add_right_eq_sub] at this
    rw [inner_sub_left] at h3
    linarith
  have s2 : ∀ q ∈ at' F m, D F l q₂ (q₂ + lat (t + t)) ≤ D F l q (q + lat (t + t)) := by
    intro q hq
    have := k2 q (q + lat (t + t))
    have h3 := d2 q hq
    rw [add_sub_add_right_eq_sub] at this
    rw [inner_sub_left] at h3
    linarith
  refine ⟨q₁, h1, q₂, h2, s1, le_antisymm (s2 _ h1) (s1 _ h2), e, ?_, ?_⟩
  · have := k1 q₂ (q₁ + lat (t + t))
    rw [sub_self, inner_zero_right] at this
    rw [norm_sub_rev]
    intro h'
    linarith
  · have := k1 q₁ (q₂ + lat (t + t))
    rw [sub_self, inner_zero_right, add_sub_add_right_eq_sub] at this
    intro h'
    linarith

/-- **Successive approximation.** If one closed word at a time can be settled by shrinking F and keeping a core K,
then there is a gluing body that settles all of them. -/
theorem exists_body (Inv : Set E → Set E → Prop)
    (h0 : ∃ K F, Inv K F)
    (hbody : ∀ K F, Inv K F → IsCompact F ∧ Convex ℝ F ∧ (interior K).Nonempty ∧ K ⊆ F ∧
      ∀ m : Site, m ≠ 0 → Disjoint F (at' F m))
    (hext : ∀ K F, Inv K F → ∀ m l T, IsWord m l T →
      ∃ K' F', Inv K' F' ∧ K ⊆ K' ∧ F' ⊆ F ∧ TwoPaths K' F' m l T) :
    ∃ F, Body F ∧ NoIso F := by
  classical
  obtain ⟨K₀, F₀, hI⟩ := h0
  obtain ⟨e, he⟩ := exists_surjective_nat (Site × List Site × Site)
  let S := {p : Set E × Set E // Inv p.1 p.2}
  have hstep : ∀ (n : ℕ) (p : S), ∃ p' : S, p.1.1 ⊆ p'.1.1 ∧ p'.1.2 ⊆ p.1.2 ∧
      (IsWord (e n).1 (e n).2.1 (e n).2.2 → TwoPaths p'.1.1 p'.1.2 (e n).1 (e n).2.1 (e n).2.2) := by
    intro n p
    by_cases hw : IsWord (e n).1 (e n).2.1 (e n).2.2
    · obtain ⟨K', F', h1, h2, h3, h4⟩ := hext _ _ p.2 _ _ _ hw
      exact ⟨⟨(K', F'), h1⟩, h2, h3, fun _ => h4⟩
    · exact ⟨p, subset_rfl, subset_rfl, fun h => absurd h hw⟩
  choose nxt hn1 hn2 hn3 using hstep
  let q : ℕ → S := fun n => Nat.rec ⟨(K₀, F₀), hI⟩ (fun n p => nxt n p) n
  have hq : ∀ n, q (n + 1) = nxt n (q n) := fun n => rfl
  have hKm : Monotone fun n => (q n).1.1 := monotone_nat_of_le_succ fun n => by
    show (q n).1.1 ⊆ (q (n + 1)).1.1
    rw [hq]; exact hn1 n (q n)
  have hFm : Antitone fun n => (q n).1.2 := antitone_nat_of_succ_le fun n => by
    show (q (n + 1)).1.2 ⊆ (q n).1.2
    rw [hq]; exact hn2 n (q n)
  have hB := fun n => hbody _ _ (q n).2
  let F : Set E := ⋂ n, (q n).1.2
  have hKF : ∀ n, (q n).1.1 ⊆ F := by
    intro n x hx
    refine Set.mem_iInter.2 fun k => ?_
    have h1 : x ∈ (q (max n k)).1.1 := hKm (le_max_left n k) hx
    exact hFm (le_max_right n k) ((hB (max n k)).2.2.2.1 h1)
  have hFn : ∀ n, F ⊆ (q n).1.2 := fun n => Set.iInter_subset _ n
  have hint : (interior F).Nonempty := (hB 0).2.2.1.mono (interior_mono (hKF 0))
  have hne : F.Nonempty := hint.mono interior_subset
  refine ⟨F, ⟨?_, ?_, hint, ?_⟩, ?_⟩
  · exact (hB 0).1.of_isClosed_subset (isClosed_iInter fun n => (hB n).1.isClosed) (hFn 0)
  · exact convex_iInter fun n => (hB n).2.1
  · intro m hm
    exact ((hB 0).2.2.2.2 m hm).mono (hFn 0) 
      (fun x hx => show x - lat m ∈ (q 0).1.2 from hFn 0 (show x - lat m ∈ F from hx))
  · apply noIso_of_twoPaths hne
    intro m l T hw
    obtain ⟨n, hn⟩ := he (m, l, T)
    have h1 := hn3 n (q n)
    rw [hn, ← hq] at h1
    exact (h1 hw).mono (hKF (n + 1)) (hFn (n + 1)) hne

end planar


section complete
variable {F : Set E}

/-- a geodesic from x that ends with a segment in the plane w -/
lemma dir_of (hF : Body F) {x : X hF} {w : W} {x1 q : E}
    (h : dist x (pl hF w x1) + ‖x1 - q‖ ≤ dist x (pl hF w q)) (hne : x1 ≠ q) :
    ∃ (u : E) (ε : ℝ), 0 < ε ∧ ‖u‖ = 1 ∧ ε ≤ dist x (pl hF w q) ∧ ∀ r ∈ Set.Icc 0 ε,
      dist x (pl hF w (q - r • u)) = dist x (pl hF w q) - r := by
  have hpos : 0 < ‖q - x1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  refine ⟨‖q - x1‖⁻¹ • (q - x1), ‖q - x1‖, hpos, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · rw [norm_sub_rev]; linarith [dist_nonneg (x := x) (y := pl hF w x1)]
  · intro r hr
    set u := ‖q - x1‖⁻¹ • (q - x1) with hu
    have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have e1 : ‖x1 - (q - r • u)‖ = ‖q - x1‖ - r := by
      have : x1 - (q - r • u) = -((‖q - x1‖ - r) • u) := by
        have : ‖q - x1‖ • u = q - x1 := by rw [hu, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [sub_smul, this]; abel
      rw [this, norm_neg, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.2])]
    have e2 : ‖(q - r • u) - q‖ = r := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, hu1, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hr.1]
    have t1 := dist_triangle x (pl hF w x1) (pl hF w (q - r • u))
    have t2 := dist_triangle x (pl hF w (q - r • u)) (pl hF w q)
    rw [dist_pl_same, e1] at t1
    rw [dist_pl_same, e2] at t2
    rw [norm_sub_rev] at h
    linarith

lemma exists_dir (hF : Body F) {x y : X hF} (hxy : x ≠ y) :
    ∃ (w : W) (q u : E) (ε : ℝ), y = pl hF w q ∧ 0 < ε ∧ ‖u‖ = 1 ∧ ε ≤ dist x y ∧
      ∀ r ∈ Set.Icc 0 ε, dist x (pl hF w (q - r • u)) = dist x y - r := by
  obtain ⟨w0, p0, rfl⟩ := exists_pl hF x
  have key : ∀ (l : List Site) (q : E), y = pl hF (w0 * pr l) q → D F l p0 q = dist (pl hF w0 p0) y →
      ∃ (w : W) (q u : E) (ε : ℝ), y = pl hF w q ∧ 0 < ε ∧ ‖u‖ = 1 ∧ ε ≤ dist (pl hF w0 p0) y ∧
      ∀ r ∈ Set.Icc 0 ε, dist (pl hF w0 p0) (pl hF w (q - r • u)) = dist (pl hF w0 p0) y - r := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro q hy hd
      rw [pr_nil, mul_one] at hy
      have hne : p0 ≠ q := by rintro rfl; exact hxy hy.symm
      obtain ⟨u, ε, h1, h2, h3, h4⟩ := dir_of hF (x := pl hF w0 p0) (w := w0) (x1 := p0) (q := q)
        (by rw [dist_self, zero_add, dist_pl_same]) hne
      exact ⟨w0, q, u, ε, hy, h1, h2, hy ▸ h3, hy ▸ h4⟩
    | append_singleton l m ih =>
      intro q hy hd
      obtain ⟨x1, hx1, e⟩ := D_split hF.compact hF.ne l m [] p0 q
      rw [D_nil] at e
      have ew : w0 * pr (l ++ [m]) = w0 * pr l * s m := by
        rw [pr_append, pr_cons, pr_nil, mul_one, mul_assoc]
      by_cases hq : x1 = q
      · subst hq
        apply ih x1
        · rw [hy, ew, pl_glue hF _ hx1]
        · rw [← hd, e, sub_self, norm_zero, add_zero]
      · obtain ⟨u, ε, h1, h2, h3, h4⟩ := dir_of hF (x := pl hF w0 p0) (w := w0 * pr (l ++ [m]))
          (x1 := x1) (q := q) (by
            rw [← hy, ← hd, e, ew, pl_glue hF _ hx1]
            linarith [dist_pl_le hF w0 l p0 x1]) hq
        exact ⟨_, q, u, ε, hy, h1, h2, hy ▸ h3, hy ▸ h4⟩
  obtain ⟨w, q, hy⟩ := exists_pl hF y
  apply key (red (w0⁻¹ * w)) q
  · rw [pr_red, mul_inv_cancel_left]; exact hy
  · rw [hy, dist_pl]

/-- extend a geodesic beyond its upper end -/
lemma extend_up (hF : Body F) [ProperSpace (X hF)] (hX : catZero (X hF)) {I : Set ℝ} {f : ℝ → X hF}
    {a b : ℝ} (hab : a < b) (hI : I ⊆ Set.Iic b) (hsub : Set.Icc a b ⊆ I)
    (hf : ∀ s ∈ I, ∀ t ∈ I, dist (f s) (f t) = dist s t) :
    ∃ g : ℝ → X hF, (∀ s ∈ I, g s = f s) ∧
      ∀ s ∈ I ∪ Set.Ici b, ∀ t ∈ I ∪ Set.Ici b, dist (g s) (g t) = dist s t := by
  classical
  have ha : a ∈ I := hsub ⟨le_refl _, hab.le⟩
  have hb : b ∈ I := hsub ⟨hab.le, le_refl _⟩
  have hxy : f a ≠ f b := by
    intro h
    have := hf a ha b hb
    rw [h, dist_self, Real.dist_eq, abs_of_neg (by linarith)] at this
    linarith
  obtain ⟨w, q, u, ε, hy, hε, hu, hεd, hdir⟩ := exists_dir hF hxy
  have dab : dist (f a) (f b) = b - a := by
    rw [hf a ha b hb, Real.dist_eq, abs_of_neg (by linarith)]; ring
  have hend : ∀ r ∈ Set.Icc 0 ε, f (b - r) = pl hF w (q - r • u) := by
    intro r hr
    have hrI : b - r ∈ I := hsub ⟨by linarith [hr.2], by linarith [hr.1]⟩
    apply Strip.between_unique hX (x := f a) (y := f b)
    · rw [hf a ha _ hrI, hf _ hrI b hb, dab, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (by linarith [hr.2]), abs_of_nonpos (by linarith [hr.1])]
      ring
    · rw [hdir r hr, dab, hf a ha _ hrI, Real.dist_eq, abs_of_nonpos (by linarith [hr.2])]
      ring
    · rw [hy, dist_pl_same, ← hy, hf _ hrI b hb, Real.dist_eq, abs_of_nonpos (by linarith [hr.1]),
        sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hr.1]
      ring
  have key : ∀ s ∈ I, ∀ r : ℝ, 0 ≤ r → dist (f s) (pl hF w (q + r • u)) = b - s + r := by
    intro s hs r hr
    have hsb : s ≤ b := hI hs
    have dsb : dist (f s) (pl hF w q) = b - s := by
      rw [← hy, hf s hs b hb, Real.dist_eq, abs_of_nonpos (by linarith)]; ring
    have nr : ‖q - (q + r • u)‖ = r := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
    apply le_antisymm
    · have := dist_triangle (f s) (pl hF w q) (pl hF w (q + r • u))
      rw [dsb, dist_pl_same, nr] at this
      exact this
    · rcases eq_or_lt_of_le hsb with e | hlt
      · have := dist_triangle (pl hF w q) (f s) (pl hF w (q + r • u))
        rw [dist_comm (pl hF w q) (f s), dsb, dist_pl_same, nr] at this
        linarith
      · rcases eq_or_lt_of_le hr with e | hr0
        · rw [← e, zero_smul, add_zero, add_zero, dsb]
        · set δ := min ε (b - s) with hδ
          have hδ0 : 0 < δ := lt_min hε (by linarith)
          have hδ1 : δ ≤ ε := min_le_left _ _
          have hδ2 : δ ≤ b - s := min_le_right _ _
          have hδI : b - δ ∈ I := hsub ⟨by linarith, by linarith⟩
          have d1 : dist (f s) (pl hF w (q - δ • u)) = b - s - δ := by
            rw [← hend δ ⟨hδ0.le, hδ1⟩, hf s hs _ hδI, Real.dist_eq, abs_of_nonpos (by linarith)]
            ring
          obtain ⟨w1, p1, hs1⟩ := exists_pl hF (f s)
          rw [hs1, dist_pl] at dsb d1 ⊢
          have hcv0 := (D_convex hF (red (w1⁻¹ * w)) p1).2 (Set.mem_univ (q - δ • u))
            (Set.mem_univ (q + r • u))
          have hcv := @hcv0 (r / (r + δ)) (δ / (r + δ))
            (by positivity) (by positivity) (by field_simp)
          have hq : (r / (r + δ)) • (q - δ • u) + (δ / (r + δ)) • (q + r • u) = q := by
            have : r + δ ≠ 0 := by positivity
            have e1 : (r / (r + δ)) + (δ / (r + δ)) = 1 := by field_simp
            have e2 : (δ / (r + δ)) * r = (r / (r + δ)) * δ := by field_simp
            rw [smul_sub, smul_add, smul_smul, smul_smul, e2]
            rw [show (r / (r + δ)) • q - (r / (r + δ) * δ) • u + ((δ / (r + δ)) • q +
              (r / (r + δ) * δ) • u) = ((r / (r + δ)) + (δ / (r + δ))) • q by rw [add_smul]; abel,
              e1, one_smul]
          rw [hq, dsb, d1, smul_eq_mul, smul_eq_mul] at hcv
          have h5 : (b - s) * (r + δ) ≤ r * (b - s - δ) +
              δ * D F (red (w1⁻¹ * w)) p1 (q + r • u) := by
            have h6 := mul_le_mul_of_nonneg_right hcv (show 0 ≤ r + δ by positivity)
            have h7 : (r / (r + δ) * (b - s - δ) + δ / (r + δ) *
                D F (red (w1⁻¹ * w)) p1 (q + r • u)) * (r + δ) = r * (b - s - δ) +
                δ * D F (red (w1⁻¹ * w)) p1 (q + r • u) := by field_simp
            rwa [h7] at h6
          nlinarith
  refine ⟨fun t => if t ≤ b then f t else pl hF w (q + (t - b) • u), ?_, ?_⟩
  · intro s hs
    simp only
    rw [if_pos (show s ≤ b from hI hs)]
  have hup : ∀ t, t ∈ I ∪ Set.Ici b → t ≤ b → t ∈ I := by
    rintro t (h | h) h'
    · exact h
    · rw [le_antisymm h' h]; exact hb
  intro s hs t ht
  simp only
  split_ifs with h1 h2 h2
  · exact hf s (hup s hs h1) t (hup t ht h2)
  · rw [key s (hup s hs h1) (t - b) (by linarith), Real.dist_eq, abs_of_nonpos (by linarith)]; ring
  · rw [dist_comm, key t (hup t ht h2) (s - b) (by linarith), Real.dist_eq,
      abs_of_nonneg (by linarith)]; ring
  · rw [dist_pl_same, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one, Real.dist_eq,
      Real.norm_eq_abs]
    congr 1; ring

/-- the tree of planes is geodesically complete -/
theorem X_complete (hF : Body F) [ProperSpace (X hF)] (hX : catZero (X hF)) :
    geodesicallyComplete (X hF) := by
  intro a b hab f hf
  obtain ⟨g, hg1, hg2⟩ := extend_up hF hX hab (I := Set.Icc a b) (fun x hx => hx.2) subset_rfl hf
  have hg3 : ∀ s, a ≤ s → s ∈ Set.Icc a b ∪ Set.Ici b := by
    intro s hs
    rcases le_total s b with h | h
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr h
  obtain ⟨g2, hk1, hk2⟩ := extend_up hF hX (a := -a - 1) (b := -a) (by linarith) (I := Set.Iic (-a))
    (f := fun t => g (-t)) subset_rfl (fun x hx => hx.2) (by
      intro s hs t ht
      have hs' : s ≤ -a := hs
      have ht' : t ≤ -a := ht
      show dist (g (-s)) (g (-t)) = _
      rw [hg2 _ (hg3 _ (by linarith)) _ (hg3 _ (by linarith)), dist_neg_neg])
  have hall : ∀ s : ℝ, s ∈ Set.Iic (-a) ∪ Set.Ici (-a) := fun s => le_total s (-a)
  refine ⟨fun t => g2 (-t), Isometry.of_dist_eq fun s t => ?_, ?_⟩
  · rw [hk2 _ (hall _) _ (hall _), dist_neg_neg]
  · intro t ht
    show g2 (-t) = f t
    rw [hk1 (-t) (show -t ≤ -a by linarith [ht.1])]
    show g (- -t) = f t
    rw [neg_neg, hg1 t ht]

end complete


section rankone
variable {F : Set E}

/-- a point on one side of the site 0 of the plane 1 and a point on the other side are separated by it -/
lemma separate (hF : Body F) {w w' : W} {p q : E} {l' : List Site}
    (h : (red w).head? ≠ some 0) (h' : red w' = 0 :: l') :
    ∃ k ∈ at' F 0, dist (pl hF w p) (pl hF 1 k) + dist (pl hF 1 k) (pl hF w' q) ≤
      dist (pl hF w p) (pl hF w' q) := by
  have hr : red (w⁻¹ * w') = (red w).reverse ++ 0 :: l' := by
    apply red_eq
    · rw [List.isChain_append]
      refine ⟨by rw [← red_inv]; exact red_chain _, h' ▸ red_chain w', ?_⟩
      intro x hx y hy
      rw [List.getLast?_reverse] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rintro rfl
      exact h (by rw [← hy] at hx; exact hx)
    · rw [pr_append, pr_reverse, pr_red, ← h', pr_red]
  obtain ⟨k, hk, e⟩ := D_split hF.compact hF.ne (red w).reverse 0 l' p q
  refine ⟨k, hk, ?_⟩
  have h1 : dist (pl hF w p) (pl hF 1 k) = D F (red w).reverse p k := by
    rw [dist_pl, mul_one, red_inv]
  have h2 : dist (pl hF 1 k) (pl hF w' q) ≤ D F l' k q := by
    have a1 := dist_pl_le hF 1 (0 :: l') k q
    rw [one_mul, ← h', pr_red] at a1
    have a2 := D_cons_le hk l' k q
    rw [sub_self, norm_zero, zero_add] at a2
    rw [h'] at a1
    exact a1.trans a2
  rw [dist_pl hF w w', hr, e, h1]
  linarith

/-- the straight line that changes from the plane 1 to the plane s 0 inside F is rank one -/
theorem rank_one (hF : Body F) : ∃ γ : ℝ → X hF, Isometry γ ∧ ¬ boundsFlat γ (Set.Ici 0) := by
  classical
  obtain ⟨x0, hx0'⟩ := hF.ne
  have hx0 : x0 ∈ at' F 0 := by rw [at'_zero]; exact hx0'
  let u : E := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  let γ : ℝ → X hF := fun t => if t ≤ 0 then pl hF 1 (x0 + t • u) else pl hF (s 0) (x0 + t • u)
  have hn : ∀ a b : ℝ, ‖(x0 + a • u) - (x0 + b • u)‖ = |a - b| := by
    intro a b
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hle : ∀ a b : ℝ, a ≤ b → dist (γ a) (γ b) = |a - b| := by
    intro a b hab
    simp only [γ]
    split_ifs with h1 h2 h2
    · rw [dist_pl_same, hn]
    · have e : dist (pl hF 1 (x0 + a • u)) (pl hF (s 0) (x0 + b • u)) =
          D F [0] (x0 + a • u) (x0 + b • u) := by
        rw [dist_pl, inv_one, one_mul, red_s]
      rw [e]
      apply le_antisymm
      · have k := D_cons_le hx0 [] (x0 + a • u) (x0 + b • u)
        rw [D_nil] at k
        have k1 : ‖x0 + a • u - x0‖ = |a| := by
          rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs]
        have k2 : ‖x0 - (x0 + b • u)‖ = |b| := by
          rw [sub_add_cancel_left, norm_neg, norm_smul, hu, mul_one, Real.norm_eq_abs]
        rw [k1, k2] at k
        push Not at h2
        rw [abs_of_nonpos h1, abs_of_pos h2] at k
        rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [← hn]; exact norm_le_D hF.ne _ _ _
    · exact absurd (hab.trans h2) h1
    · rw [dist_pl_same, hn]
  refine ⟨γ, Isometry.of_dist_eq fun a b => ?_, ?_⟩
  · rw [Real.dist_eq]
    rcases le_total a b with h | h
    · exact hle a b h
    · rw [dist_comm, hle b a h, abs_sub_comm]
  rintro ⟨f, hf0, hf⟩
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall x0).1 (at'_compact hF.compact 0).isBounded
  have hC' : ∀ k ∈ at' F 0, dist (γ 0) (pl hF 1 k) ≤ C := by
    intro k hk
    have e : γ 0 = pl hF 1 x0 := by simp [γ]
    rw [e, dist_pl_same, ← dist_eq_norm, dist_comm]
    exact hC hk
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC' x0 hx0)
  set R := 2 * C + 1 with hR
  -- the far side of the site 0
  let A : X hF → Prop := fun x => ∃ w p l, x = pl hF w p ∧ red w = 0 :: l
  have hstep : ∀ x y, dist (γ 0) x = R → dist (γ 0) y = R → dist x y ≤ R → A x → A y := by
    rintro x y hx hy hxy ⟨w', q, l', rfl, hw'⟩
    obtain ⟨w, p, rfl⟩ := exists_pl hF y
    by_cases hh : (red w).head? = some 0
    · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 hh
      exact ⟨w, p, l, rfl, hl⟩
    · exfalso
      obtain ⟨k, hk, e⟩ := separate hF (p := p) (q := q) hh hw'
      have k1 := hC' k hk
      have k2 := dist_triangle (γ 0) (pl hF 1 k) (pl hF w p)
      have k3 := dist_triangle (γ 0) (pl hF 1 k) (pl hF w' q)
      rw [dist_comm (pl hF 1 k) (pl hF w p)] at k2
      rw [dist_comm (pl hF w' q)] at hxy
      linarith
  have hf00 : f 0 0 = γ 0 := hf0 0
  have h0I : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.self_mem_Ici
  set h3 := Real.sqrt 3 / 2 * R with hh3
  have hR0 : 0 < R := by linarith
  have h3I : h3 ∈ Set.Ici (0:ℝ) := by show (0:ℝ) ≤ h3; positivity
  have h3sq : h3 ^ 2 = 3 / 4 * R ^ 2 := by
    rw [hh3, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have dsq : ∀ x y : X hF, dist x y ^ 2 = R ^ 2 → dist x y = R := by
    intro x y h
    exact (pow_left_inj₀ dist_nonneg hR0.le two_ne_zero).1 h
  have d0 : dist (γ 0) (f R 0) = R := by
    apply dsq; rw [← hf00, hf _ _ _ h0I _ h0I]; ring
  have d1 : dist (γ 0) (f (R / 2) h3) = R := by
    apply dsq; rw [← hf00, hf _ _ _ h0I _ h3I]; nlinarith
  have d2 : dist (γ 0) (f (-R / 2) h3) = R := by
    apply dsq; rw [← hf00, hf _ _ _ h0I _ h3I]; nlinarith
  have d3 : dist (γ 0) (f (-R) 0) = R := by
    apply dsq; rw [← hf00, hf _ _ _ h0I _ h0I]; ring
  have a0 : A (f R 0) := by
    refine ⟨s 0, x0 + R • u, [], ?_, red_s 0⟩
    rw [hf0]; simp only [γ]; rw [if_neg (not_le.2 hR0)]
  have a1 : A (f (R / 2) h3) := hstep _ _ d0 d1 (by
    apply le_of_eq; apply dsq; rw [hf _ _ _ h0I _ h3I]; nlinarith) a0
  have a2 : A (f (-R / 2) h3) := hstep _ _ d1 d2 (by
    apply le_of_eq; apply dsq; rw [hf _ _ _ h3I _ h3I]; ring) a1
  have a3 : A (f (-R) 0) := hstep _ _ d2 d3 (by
    apply le_of_eq; apply dsq; rw [hf _ _ _ h3I _ h0I]; nlinarith) a2
  obtain ⟨w', q, l', e1, e2⟩ := a3
  have e3 : f (-R) 0 = pl hF 1 (x0 + (-R) • u) := by
    rw [hf0]; simp only [γ]; rw [if_pos (by linarith)]
  obtain ⟨k, hk, e⟩ := separate hF (w := 1) (p := x0 + (-R) • u) (q := q) (by simp [red_one]) e2
  rw [← e1, ← e3, dist_self] at e
  have k1 := hC' k hk
  have k2 := dist_triangle (γ 0) (pl hF 1 k) (f (-R) 0)
  linarith [dist_nonneg (x := f (-R) 0) (y := pl hF 1 k)]

end rankone


/-- a gluing body with the planar property gives a counterexample -/
theorem part1 (h : ∃ F : Set TP.E, TP.Body F ∧ TP.NoIso F) :
    ¬ (type_of% @OMA.S_mo_365576.main) := by
  obtain ⟨F, hF, hP⟩ := h
  have := X_proper hF
  have hX := X_catZero hF
  refine refute hF hX (X_complete hF hX) (rank_one hF) ?_
  rintro ⟨γ, g, τ, hγ, hτ, hg, hw⟩
  obtain ⟨w, hw0, hb⟩ := strip_of_NoIso hF hP hX hγ hτ hg
  exact hw w hw0 hb

end TP

namespace TQ
open Filter Topology ComplexConjugate

/-- lattice steps -/
abbrev St := ℤ × ℤ

/-- the real inner product of the plane -/
def ip (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

/-- the lattice point of a step -/
def la (m : St) : ℂ := ⟨(m.1 : ℝ), (m.2 : ℝ)⟩

/-- a side: outer unit normal and offset -/
abbrev Side := ℂ × ℝ

def poly (J : Finset Side) : Set ℂ := {z | ∀ j ∈ J, ip z j.1 ≤ j.2}

/-- A closed critical path of period k in local coordinates: visit i is at the point p i of F, the step from
visit i to visit i+1 is p (i+1) + la (d i) - p i, in the unit direction v i. -/
structure CP (F : Set ℂ) (d : ℕ → St) (k : ℕ) (p v : ℕ → ℂ) : Prop where
  mem : ∀ i, p i ∈ F
  unit : ∀ i, ‖v i‖ = 1
  step : ∀ i, ∃ r : ℝ, 0 < r ∧ p (i + 1) + la (d i) - p i = (r : ℂ) * v i
  force : ∀ i, ∀ y ∈ F, 0 ≤ ip (v i - v (i + 1)) (y - p (i + 1))
  perp : ∀ i, p (i + k) = p i
  perv : ∀ i, v (i + k) = v i

/-- a critical path in a polygon whose straight visits are inner points and whose other visits are at inner
points of sides -/
structure Clean (J : Finset Side) (d : ℕ → St) (k : ℕ) (p v : ℕ → ℂ) : Prop where
  cp : CP (poly J) d k p v
  pass : ∀ i, v i = v (i + 1) → ∀ j ∈ J, ip (p (i + 1)) j.1 < j.2
  bounce : ∀ i, v i ≠ v (i + 1) → ∃ j ∈ J, ip (p (i + 1)) j.1 = j.2 ∧
    ∀ j' ∈ J, j' ≠ j → ip (p (i + 1)) j'.1 < j'.2

/-- a word of steps: nonzero and periodic -/
structure Word (d : ℕ → St) (k : ℕ) : Prop where
  pos : 0 < k
  ne : ∀ i, d i ≠ 0
  per : ∀ i, d (i + k) = d i

/-- the arithmetic of the normals (N), the offsets (H) and the field of coordinates (M) -/
structure Alg (N : Set ℂ) (H : Set ℝ) (M : Subfield ℂ) : Prop where
  unit : ∀ n ∈ N, ‖n‖ = 1
  one : (1 : ℂ) ∈ N
  I : Complex.I ∈ N
  mul : ∀ n ∈ N, ∀ m ∈ N, n * m ∈ N
  conjN : ∀ n ∈ N, conj n ∈ N
  dense : ∀ z : ℂ, ‖z‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ n ∈ N, ‖n - z‖ < ε
  Hdense : ∀ x ε : ℝ, 0 < ε → ∀ s : Finset ℝ, ∃ h ∈ H, h ∉ s ∧ |h - x| < ε
  NM : ∀ n ∈ N, n ∈ M
  HM : ∀ h ∈ H, (h : ℂ) ∈ M
  conjM : ∀ z ∈ M, conj z ∈ M
  tors : ∀ x : ℂ, ‖x‖ = 1 → ∀ D : ℕ, 0 < D → x ^ D ∈ N → x ^ 4 ∈ M → x ∈ N
  key : ∀ a ∈ H, ∃ Φ : ℝ →+ ℚ, Φ a = 1 ∧ (∀ b ∈ H, b ≠ a → Φ b = 0) ∧
    (∀ n ∈ N, ∀ b ∈ H, n ≠ 1 → n ≠ -1 → Φ (n.re * b) = 0) ∧ (∀ n ∈ N, ∀ m : St, Φ (ip (la m) n) = 0)

/-- a polygon of the construction -/
structure GoodJ (J : Finset Side) : Prop where
  unit : ∀ j ∈ J, ‖j.1‖ = 1
  inj : ∀ j ∈ J, ∀ j' ∈ J, j.2 = j'.2 → j = j'
  inner : ∃ z, ∀ j ∈ J, ip z j.1 < j.2
  small : poly J ⊆ Metric.closedBall 0 (1 / 4)

/-- at most one side is active -/
def OneAct (J : Finset Side) (z : ℂ) : Prop :=
  ∀ j ∈ J, ∀ j' ∈ J, ip z j.1 = j.2 → ip z j'.1 = j'.2 → j = j'

/-- the polygon without neighbourhoods of its vertices -/
def Core (J : Finset Side) (c : ℝ) : Set ℂ :=
  {z | z ∈ poly J ∧ ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → c ≤ (j.2 - ip z j.1) + (j'.2 - ip z j'.1)}

/-- convex bodies in the polygon, with an inner ball at every point, strictly convex apart from the old sides -/
structure Smooth (J : Finset Side) (G : Set ℂ) : Prop where
  compact : IsCompact G
  convex : Convex ℝ G
  sub : G ⊆ poly J
  ball : ∃ τ : ℝ, 0 < τ ∧ ∀ z ∈ G, ∃ c : ℂ, ‖z - c‖ ≤ τ ∧ Metric.closedBall c τ ⊆ G
  strict : ∀ n : ℂ, ‖n‖ = 1 → ∀ z ∈ G, ∀ z' ∈ G, (∀ y ∈ G, ip y n ≤ ip z n) → (∀ y ∈ G, ip y n ≤ ip z' n) →
    z ≠ z' → ∃ j ∈ J, j.1 = n ∧ ip z n = j.2

def Bod (J : Finset Side) (c : ℝ) (G : Set ℂ) : Prop :=
  Smooth J G ∧ ∃ c' : ℝ, 0 < c' ∧ c' < c ∧ Core J c' ⊆ G

/-- a visit with a force at a point that is not on an old side -/
def New (J : Finset Side) (p v : ℕ → ℂ) (i : ℕ) : Prop :=
  v i ≠ v (i + 1) ∧ ∀ j ∈ J, ip (p (i + 1)) j.1 < j.2

/-- a straight visit along an old side, or along the tangent at the point of a new bounce -/
def Graze (J : Finset Side) (p v : ℕ → ℂ) (i : ℕ) : Prop :=
  v i = v (i + 1) ∧ ((∃ j ∈ J, ip (v i) j.1 = 0 ∧ ip (p (i + 1)) j.1 = j.2) ∨
    ∃ r, New J p v r ∧ p (i + 1) = p (r + 1) ∧ ip (v i) (v r - v (r + 1)) = 0)

/-- outer unit normal of the force at visit i+1 -/
noncomputable def nrm (v : ℕ → ℂ) (i : ℕ) : ℂ := ((‖v (i + 1) - v i‖ : ℝ) : ℂ)⁻¹ * (v (i + 1) - v i)

/-- linear part of the path: b i = some s is a reflection in the side s at visit i+1 -/
noncomputable def Hol {ι : Type} (n : ι → ℂ) (b : ℕ → Option ι) : ℕ → ℂ → ℂ
  | 0, z => z
  | i + 1, z => match b i with
    | none => Hol n b i z
    | some s => -(n s) ^ 2 * conj (Hol n b i z)

end TQ

namespace TQ
open Filter Topology ComplexConjugate

namespace Alg1
open Polynomial

/-- the roots of unity of 2-power order -/
def N2 : Set ℂ := {n | ∃ m : ℕ, n ^ 2 ^ m = 1}

/-- the field of the normals -/
noncomputable def K2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ N2

theorem norm_of_mem {n : ℂ} (h : n ∈ N2) : ‖n‖ = 1 := by
  obtain ⟨m, hm⟩ := h
  exact Complex.norm_eq_one_of_pow_eq_one hm (by positivity)

theorem conj_of_mem {n : ℂ} (h : n ∈ N2) : conj n = n⁻¹ :=
  (Complex.inv_eq_conj (norm_of_mem h)).symm

theorem ne_of_mem {n : ℂ} (h : n ∈ N2) : n ≠ 0 := by
  intro h0
  have := norm_of_mem h
  simp [h0] at this

theorem one_mem2 : (1 : ℂ) ∈ N2 := ⟨0, by simp⟩

theorem I_mem2 : Complex.I ∈ N2 := ⟨2, by norm_num⟩

theorem mul_mem2 {n m : ℂ} (hn : n ∈ N2) (hm : m ∈ N2) : n * m ∈ N2 := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hm
  refine ⟨a + b, ?_⟩
  rw [mul_pow, pow_add, pow_mul, ha, one_pow, one_mul, mul_comm, pow_mul, hb, one_pow]

theorem inv_mem2 {n : ℂ} (hn : n ∈ N2) : n⁻¹ ∈ N2 := by
  obtain ⟨a, ha⟩ := hn
  exact ⟨a, by rw [inv_pow, ha, inv_one]⟩

theorem conj_mem2 {n : ℂ} (hn : n ∈ N2) : conj n ∈ N2 := by
  rw [conj_of_mem hn]
  exact inv_mem2 hn

theorem dense2 (z : ℂ) (hz : ‖z‖ = 1) (ε : ℝ) (hε : 0 < ε) : ∃ n ∈ N2, ‖n - z‖ < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * Real.pi / ε)
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have hm2 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hpi := Real.pi_pos
  set θ := Complex.arg z with hθ
  have hz' : z = Complex.exp (Complex.I * (θ : ℂ)) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this
    rw [mul_comm, ← this]
    simp [hθ]
  set k : ℤ := ⌊θ * 2 ^ m / (2 * Real.pi)⌋ with hk
  have h1 := Int.floor_le (θ * 2 ^ m / (2 * Real.pi))
  have h2 := Int.lt_floor_add_one (θ * 2 ^ m / (2 * Real.pi))
  rw [← hk] at h1 h2
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  set φ : ℝ := k * (2 * Real.pi) / 2 ^ m with hφ
  have hφ' : φ * 2 ^ m = k * (2 * Real.pi) := by rw [hφ]; field_simp
  refine ⟨Complex.exp (Complex.I * (φ : ℂ)), ⟨m, ?_⟩, ?_⟩
  · rw [← Complex.exp_nat_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    have : ((φ * 2 ^ m : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by rw [hφ']
    push_cast at this ⊢
    linear_combination Complex.I * this
  · have h3 : Complex.exp (Complex.I * (φ : ℂ)) - z = z * (Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, hz', ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h3, norm_mul, hz, one_mul]
    refine lt_of_le_of_lt Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    rw [Real.norm_eq_abs, abs_lt]
    rw [div_lt_iff₀ hε] at hm
    have h4 : 2 * Real.pi < 2 ^ m * ε := by nlinarith
    constructor
    · by_contra hc
      push Not at hc
      nlinarith
    · by_contra hc
      push Not at hc
      nlinarith

/-! the field K2 -/

theorem N_le {n : ℂ} (h : n ∈ N2) : n ∈ K2 := IntermediateField.subset_adjoin _ _ h

instance algK : Algebra.IsAlgebraic ℚ K2 := by
  refine IntermediateField.isAlgebraic_adjoin ?_
  rintro x ⟨m, hm⟩
  refine ⟨X ^ 2 ^ m - 1, monic_X_pow_sub_C (1 : ℚ) (by positivity), ?_⟩
  simp [hm]

theorem re_eq {n : ℂ} (h : n ∈ N2) : ((n.re : ℝ) : ℂ) = (n + n⁻¹) / 2 := by
  rw [← conj_of_mem h, Complex.re_eq_add_conj]

theorem re_mem {n : ℂ} (h : n ∈ N2) : ((n.re : ℝ) : ℂ) ∈ K2 := by
  rw [re_eq h]
  exact div_mem (add_mem (N_le h) (inv_mem (N_le h))) (ofNat_mem K2 2)

theorem im_mem {n : ℂ} (h : n ∈ N2) : ((n.im : ℝ) : ℂ) ∈ K2 := by
  have := re_mem (mul_mem2 I_mem2 h)
  have h2 : ((n.im : ℝ) : ℂ) = -(((Complex.I * n).re : ℝ) : ℂ) := by simp
  rw [h2]
  exact neg_mem this

/-- an element of K2 lies in a cyclotomic field of 2-power order -/
theorem mem_level {y : ℂ} (hy : y ∈ K2) : ∃ m : ℕ, y ∈ IntermediateField.adjoin ℚ {z : ℂ | z ^ 2 ^ m = 1} := by
  have mono : ∀ a b : ℕ, a ≤ b → IntermediateField.adjoin ℚ {z : ℂ | z ^ 2 ^ a = 1} ≤
      IntermediateField.adjoin ℚ {z : ℂ | z ^ 2 ^ b = 1} := by
    intro a b hab
    refine IntermediateField.adjoin.mono _ _ _ ?_
    intro z hz
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    simp only [Set.mem_setOf_eq] at hz ⊢
    rw [pow_add, pow_mul, hz, one_pow]
  unfold K2 at hy
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, IntermediateField.subset_adjoin _ _ hm⟩
  | algebraMap x => exact ⟨0, algebraMap_mem _ x⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, add_mem (mono a _ (le_max_left _ _) ha) (mono b _ (le_max_right _ _) hb)⟩
  | inv x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, inv_mem ha⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, mul_mem (mono a _ (le_max_left _ _) ha) (mono b _ (le_max_right _ _) hb)⟩

/-- no roots of unity of odd order in K2 -/
theorem odd_root {y : ℂ} (hy : y ∈ K2) {b : ℕ} (hb : Odd b) (h : y ^ b = 1) : y = 1 := by
  obtain ⟨m, hm⟩ := mem_level hy
  have hP : (2 : ℕ) ^ m ≠ 0 := by positivity
  have : NeZero ((2 : ℕ) ^ m) := ⟨hP⟩
  have hζ := Complex.isPrimitiveRoot_exp (2 ^ m) hP
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((2 ^ m : ℕ) : ℂ)) with hζdef
  have hE : IntermediateField.adjoin ℚ {z : ℂ | z ^ 2 ^ m = 1} ≤ IntermediateField.adjoin ℚ {ζ} := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [SetLike.mem_coe, ← hi]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i
  have hm' := hE hm
  have hint : IsIntegral ℚ ζ := by
    refine ⟨X ^ 2 ^ m - 1, monic_X_pow_sub_C (1 : ℚ) hP, ?_⟩
    simp [hζ.pow_eq_one]
  have hcyc : IsCyclotomicExtension {2 ^ m} ℚ (IntermediateField.adjoin ℚ {ζ}) := by
    change IsCyclotomicExtension {2 ^ m} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  have hfin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) := IntermediateField.adjoin.finiteDimensional hint
  have hnf : NumberField (IntermediateField.adjoin ℚ {ζ}) := by
    exact { to_charZero := inferInstance, to_finiteDimensional := hfin }
  have hy0 : (⟨y, hm'⟩ : IntermediateField.adjoin ℚ {ζ}) ^ b = 1 := by
    ext
    simpa using h
  have hdvd := orderOf_dvd_of_pow_eq_one hy0
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  have ho : orderOf (⟨y, hm'⟩ : IntermediateField.adjoin ℚ {ζ}) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdvd
    exact hb0 hdvd
  have h2 := (IsPrimitiveRoot.orderOf (⟨y, hm'⟩ : IntermediateField.adjoin ℚ {ζ})).dvd_of_isCyclotomicExtension
    (2 ^ m) ho
  rw [← pow_succ'] at h2
  have h3 : Nat.Coprime b (2 ^ (m + 1)) := (Nat.coprime_two_right.2 hb).pow_right _
  have h4 := Nat.eq_one_of_dvd_coprimes h3 hdvd h2
  rw [orderOf_eq_one_iff] at h4
  simpa using congrArg Subtype.val h4

/-- the normalised trace of a root of unity of 2-power order -/
theorem trace_zero {z : K2} {m : ℕ} (hz : z ^ 2 ^ m = 1) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    Algebra.normalizedTrace ℚ K2 z = 0 := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hz)
  have hp := IsPrimitiveRoot.orderOf z
  rw [hj] at hp
  have hz2 := hp.pow_eq_one
  rcases j with _ | _ | j
  · simp at hz2
    exact absurd hz2 h1
  · simp at hz2
    rcases hz2 with h | h
    · exact absurd h h1
    · exact absurd h h2
  · rw [Algebra.normalizedTrace_minpoly, ← cyclotomic_eq_minpoly_rat hp (by positivity),
      cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    have e : ∑ i ∈ Finset.range 2, ((X : ℚ[X]) ^ 2 ^ (j + 1)) ^ i = X ^ 2 ^ (j + 1) + C 1 := by
      simp [Finset.sum_range_succ, add_comm]
    have hpos : 0 < 2 ^ (j + 1) := by positivity
    have hne : 2 ^ (j + 1) - 1 ≠ 2 ^ (j + 1) := by omega
    have hne' : 2 ^ (j + 1) - 1 ≠ 0 := by
      have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hd : (X ^ 2 ^ (j + 1) + C 1 : ℚ[X]).natDegree = 2 ^ (j + 1) := natDegree_X_pow_add_C
    rw [e, nextCoeff_of_natDegree_pos (by rw [hd]; exact hpos), hd, coeff_add, coeff_X_pow, coeff_C,
      if_neg hne, if_neg hne']
    simp

/-! the transcendental number -/

theorem exists_t : ∃ t : ℝ, Transcendental K2 (t : ℂ) := by
  refine ⟨liouvilleNumber 2, ?_⟩
  have h := transcendental_liouvilleNumber (m := 2) le_rfl
  intro ha
  apply h
  have h1 : IsAlgebraic ℚ ((liouvilleNumber 2 : ℝ) : ℂ) := IsAlgebraic.restrictScalars ℚ ha
  have h2 : IsAlgebraic ℤ ((liouvilleNumber 2 : ℝ) : ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h1
  have h3 := (isAlgebraic_algebraMap_iff (R := ℤ) (A := ℂ) (S := ℝ) (algebraMap ℝ ℂ).injective
    (a := liouvilleNumber 2)).1 (by simpa using h2)
  simpa using h3

/-- coordinates on the powers of t -/
theorem coord {t : ℂ} (ht : Transcendental K2 t) (j : ℕ) :
    ∃ L : ℂ →ₗ[K2] K2, ∀ k, L (t ^ k) = if k = j then 1 else 0 := by
  have hinj : Function.Injective (aeval t : K2[X] →ₐ[K2] ℂ) := transcendental_iff_injective.1 ht
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (aeval t : K2[X] →ₐ[K2] ℂ).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨(lcoeff K2 j).comp g, fun k => ?_⟩
  have h1 : g (t ^ k) = X ^ k := by
    have := congrArg (fun f => f (X ^ k)) hg
    simpa using this
  simp [h1, coeff_X_pow, eq_comm]

/-- roots of unity of odd order in K2(t) -/
theorem odd_root_t {t : ℂ} (ht : Transcendental K2 t) {x : ℂ} (hx : x ∈ IntermediateField.adjoin K2 {t}) {b : ℕ}
    (hb : Odd b) (h : x ^ b = 1) : x = 1 := by
  have hinj : Function.Injective (aeval t : K2[X] →ₐ[K2] ℂ) := transcendental_iff_injective.1 ht
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff K2 x).1 hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hb0] at h
    exact zero_ne_one h
  have hq : aeval t q ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hpq
    exact hx0 hpq
  have h1 : p ^ b = q ^ b := by
    apply hinj
    rw [hpq, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hq)] at h
    simpa using h
  have h2 : p = q := by
    refine Polynomial.funext fun a => ?_
    have h3 : (p.eval a) ^ b = (q.eval a) ^ b := by rw [← eval_pow, ← eval_pow, h1]
    by_cases h0 : q.eval a = 0
    · rw [h0, zero_pow hb0] at h3
      rw [h0]
      exact pow_eq_zero_iff hb0 |>.1 h3
    · have h4 : (p.eval a / q.eval a) ^ b = 1 := by
        rw [div_pow, h3, div_self (pow_ne_zero _ h0)]
      have h5 := odd_root (p.eval a / q.eval a).2 hb (by simpa using congrArg Subtype.val h4)
      have h6 : p.eval a / q.eval a = 1 := Subtype.ext (by simpa using h5)
      exact (div_eq_one_iff_eq h0).1 h6
  rw [hpq, h2, div_self hq]

/-! the offsets -/

theorem exists_h (t : ℝ) : ∃ (q r : ℕ → ℚ), (∀ k, r k ≠ 0) ∧ (∀ k, |(r k : ℝ) * t ^ (k + 1)| < 1 / ((k : ℝ) + 1)) ∧
    ∀ c : ℚ, {k | q k = c}.Infinite := by
  have h1 : ∀ k : ℕ, ∃ r : ℚ, r ≠ 0 ∧ |(r : ℝ) * t ^ (k + 1)| < 1 / ((k : ℝ) + 1) := by
    intro k
    have hA : (0 : ℝ) < |t ^ (k + 1)| + 1 := by positivity
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < 1 / ((k : ℝ) + 1) / (|t ^ (k + 1)| + 1) by positivity)
    refine ⟨r, ?_, ?_⟩
    · rintro rfl
      simp at hr0
    · rw [abs_mul, abs_of_pos hr0]
      rw [lt_div_iff₀ hA] at hr
      nlinarith [abs_nonneg (t ^ (k + 1))]
  choose r hr0 hr using h1
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℚ × ℕ) := ⟨(Denumerable.eqv (ℚ × ℕ)).symm⟩
  refine ⟨fun k => (e k).1, r, hr0, hr, fun c => ?_⟩
  have hinj : Function.Injective fun n : ℕ => e.symm (c, n) := by
    intro a b hab
    simpa using hab
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  simp

end Alg1

open Alg1 in
theorem alg_exists : ∃ N H M, Alg N H M := by
  obtain ⟨t, ht⟩ := exists_t
  obtain ⟨q, r, hr0, hr, hq⟩ := exists_h t
  set h : ℕ → ℝ := fun k => (q k : ℝ) + (r k : ℝ) * t ^ (k + 1) with hh
  have hL : ∀ j, ∃ L : ℂ →ₗ[K2] K2, L 1 = 0 ∧ ∀ k, L ((h k : ℝ) : ℂ) = if k = j then ((r j : ℚ) : K2) else 0 := by
    intro j
    obtain ⟨L, hL⟩ := coord ht (j + 1)
    have h1 : L 1 = 0 := by
      have := hL 0
      rw [pow_zero] at this
      rw [this, if_neg (by omega)]
    refine ⟨L, h1, fun k => ?_⟩
    have e : ((h k : ℝ) : ℂ) = ((q k : ℚ) : K2) • (1 : ℂ) + ((r k : ℚ) : K2) • ((t : ℂ) ^ (k + 1)) := by
      simp [hh, IntermediateField.smul_def]
    rw [e, map_add, map_smul, map_smul, h1, hL, smul_zero, zero_add]
    by_cases hkj : k = j
    · simp [hkj]
    · rw [if_neg (by omega), if_neg hkj, smul_zero]
  have hinj : Function.Injective h := by
    intro a b hab
    by_contra hne
    obtain ⟨L, _, hL⟩ := hL a
    have h1 := hL a
    have h2 := hL b
    rw [hab, h2, if_neg (Ne.symm hne), if_pos rfl] at h1
    exact hr0 a (by exact_mod_cast h1.symm)
  set M : Subfield ℂ := Subfield.closure (N2 ∪ {(t : ℂ)}) with hM
  have hNM : ∀ n ∈ N2, n ∈ M := fun n hn => Subfield.subset_closure (Or.inl hn)
  have htM : (t : ℂ) ∈ M := Subfield.subset_closure (Or.inr rfl)
  refine ⟨N2, Set.range h, M, ?_⟩
  refine { unit := fun n hn => norm_of_mem hn, one := one_mem2, I := I_mem2, mul := fun n hn m hm => mul_mem2 hn hm,
           conjN := fun n hn => conj_mem2 hn, dense := dense2, Hdense := ?_, NM := hNM, HM := ?_, conjM := ?_,
           tors := ?_, key := ?_ }
  · intro x ε hε s
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show x - ε / 2 < x + ε / 2 by linarith)
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    have hfin : (h ⁻¹' (s : Set ℝ)).Finite := s.finite_toSet.preimage hinj.injOn
    obtain ⟨k, hk, hk'⟩ := (hq c).exists_notMem_finset (hfin.toFinset ∪ Finset.range m)
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe, Finset.mem_range,
      not_or, not_lt] at hk'
    refine ⟨h k, ⟨k, rfl⟩, hk'.1, ?_⟩
    have h1 := hr k
    have h2 : 1 / ((k : ℝ) + 1) < ε / 2 := by
      have hmk : (m : ℝ) ≤ k := by exact_mod_cast hk'.2
      rw [div_lt_iff₀ hε] at hm
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hk2 : q k = c := hk
    simp only [hh, hk2]
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  · rintro _ ⟨k, rfl⟩
    simp only [hh]
    push_cast
    exact add_mem (SubfieldClass.ratCast_mem M _) (mul_mem (SubfieldClass.ratCast_mem M _) (pow_mem htM _))
  · have : M ≤ M.comap (starRingEnd ℂ) := by
      rw [hM, Subfield.closure_le, ← hM]
      rintro z (hz | hz)
      · exact hNM _ (conj_mem2 hz)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        show conj (t : ℂ) ∈ M
        rw [Complex.conj_ofReal]
        exact htM
    exact fun z hz => this hz
  · intro x _ D hD hx hx4
    obtain ⟨m, hm⟩ := hx
    rw [← pow_mul] at hm
    obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_two_pow_mul_odd (n := D * 2 ^ m) (by positivity)
    have hle : M ≤ (IntermediateField.adjoin K2 {(t : ℂ)}).toSubfield := by
      rw [hM, Subfield.closure_le]
      rintro z (hz | hz)
      · exact (IntermediateField.adjoin K2 {(t : ℂ)}).algebraMap_mem ⟨z, N_le hz⟩
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact IntermediateField.mem_adjoin_simple_self K2 _
    have h1 : (x ^ 4) ^ 2 ^ a = 1 := by
      refine odd_root_t ht (hle (pow_mem hx4 _)) hb ?_
      rw [← pow_mul, ← pow_mul, show 4 * (2 ^ a * b) = 2 ^ a * b * 4 by ring, ← hab, pow_mul, hm, one_pow]
    refine ⟨2 + a, ?_⟩
    rw [pow_add, pow_mul]
    exact h1
  · rintro _ ⟨j, rfl⟩
    obtain ⟨L, hL1, hL⟩ := hL j
    set T := Algebra.normalizedTrace ℚ K2 with hT
    have hlin : ∀ (c : K2) (z : ℂ), L ((c : ℂ) * z) = c * L z := by
      intro c z
      have := L.map_smul c z
      rwa [IntermediateField.smul_def, smul_eq_mul, smul_eq_mul] at this
    have hTq : ∀ (c : K2) (s : ℚ), T (c * (s : K2)) = s * T c := by
      intro c s
      have := T.map_smul s c
      rwa [Rat.smul_def, smul_eq_mul, mul_comm] at this
    have hT1 : ∀ s : ℚ, T (s : K2) = s := fun s => Algebra.normalizedTrace_algebraMap_apply_eq_self ℚ K2 s
    refine ⟨AddMonoidHom.mk' (fun x : ℝ => (r j)⁻¹ * T (L (x : ℂ))) ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      push_cast
      rw [map_add, map_add, mul_add]
    · simp only [AddMonoidHom.mk'_apply]
      rw [hL, if_pos rfl, hT1, inv_mul_cancel₀ (hr0 j)]
    · rintro _ ⟨k, rfl⟩ hne
      simp only [AddMonoidHom.mk'_apply]
      rw [hL, if_neg (fun hkj => hne (by rw [hkj])), map_zero, mul_zero]
    · rintro n hn _ ⟨k, rfl⟩ h1 h2
      simp only [AddMonoidHom.mk'_apply]
      have hTn : T ⟨((n.re : ℝ) : ℂ), re_mem hn⟩ = 0 := by
        obtain ⟨m, hm⟩ := hn
        have hn' : n ∈ N2 := ⟨m, hm⟩
        have e : (⟨((n.re : ℝ) : ℂ), re_mem hn'⟩ : K2) = (⟨n, N_le hn'⟩ + (⟨n, N_le hn'⟩ : K2)⁻¹) * (((1 / 2 : ℚ)) : K2) := by
          ext
          simp [re_eq hn', div_eq_mul_inv]
          left
          rfl
        have t1 : T ⟨n, N_le hn'⟩ = 0 := by
          refine trace_zero (m := m) (Subtype.ext (by simpa using hm)) ?_ ?_
          · exact fun hc => h1 (by simpa using congrArg Subtype.val hc)
          · exact fun hc => h2 (by simpa using congrArg Subtype.val hc)
        have t2 : T (⟨n, N_le hn'⟩ : K2)⁻¹ = 0 := by
          refine trace_zero (m := m) (Subtype.ext (by simpa using hm)) ?_ ?_
          · exact fun hc => h1 (by simpa using congrArg Subtype.val (inv_eq_one.1 hc))
          · intro hc
            rw [inv_eq_iff_eq_inv, inv_neg, inv_one] at hc
            exact h2 (by simpa using congrArg Subtype.val hc)
        rw [e, hTq, map_add, t1, t2]
        simp
      have e2 : ((n.re * h k : ℝ) : ℂ) = ((⟨((n.re : ℝ) : ℂ), re_mem hn⟩ : K2) : ℂ) * ((h k : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [e2, hlin, hL]
      split_ifs
      · rw [hTq, hTn]
        simp
      · simp
    · intro n hn m
      simp only [AddMonoidHom.mk'_apply]
      have hmem : ((ip (la m) n : ℝ) : ℂ) ∈ K2 := by
        simp only [ip, la]
        push_cast
        exact add_mem (mul_mem (intCast_mem K2 _) (re_mem hn)) (mul_mem (intCast_mem K2 _) (im_mem hn))
      have e : ((ip (la m) n : ℝ) : ℂ) = ((⟨_, hmem⟩ : K2) : ℂ) * 1 := by rw [mul_one]
      rw [e, hlin, hL1]
      simp

end TQ

namespace TQ
open Filter Topology ComplexConjugate

theorem one_le_norm_la (m : St) (h : m ≠ 0) : 1 ≤ ‖la m‖ := by
  obtain ⟨a, b⟩ := m
  have h2 : (1 : ℤ) ≤ a * a + b * b := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => h (by rw [ha, hb]; rfl)
      have := mul_self_pos.2 hb
      have := mul_self_nonneg a
      linarith
    · have := mul_self_pos.2 ha
      have := mul_self_nonneg b
      linarith
  have h3 : (1 : ℝ) ≤ (a : ℝ) * a + (b : ℝ) * b := by exact_mod_cast h2
  have h4 : ‖la (a, b)‖ ^ 2 = (a : ℝ) * a + (b : ℝ) * b := by
    rw [Complex.sq_norm, Complex.normSq_apply]; rfl
  by_contra hc
  have h5 := not_le.1 hc
  have h6 := norm_nonneg (la (a, b))
  nlinarith

namespace Cp1

theorem ip_self (z : ℂ) : ip z z = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; rfl

theorem ip_le (z w : ℂ) : ip z w ≤ ‖z‖ * ‖w‖ := by
  have h := Complex.re_le_norm (z * conj w)
  rw [norm_mul, Complex.norm_conj] at h
  simpa [ip] using h

theorem eq_of_ip {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ip u v = 1) : u = v := by
  have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ip u v := by
    rw [← ip_self, ← ip_self, ← ip_self]; simp only [ip, Complex.sub_re, Complex.sub_im]; ring
  rw [hu, hv, h] at h1
  have h2 : ‖u - v‖ ^ 2 = 0 := by rw [h1]; norm_num
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

theorem norm_add_le_quad {u : ℂ} (b : ℂ) {r : ℝ} (hr : 1 / 2 ≤ r) (hu : ‖u‖ = 1) (s : ℝ) :
    ‖(r : ℂ) * u + (s : ℂ) * b‖ ≤ r + s * ip u b + s ^ 2 * ‖b‖ ^ 2 := by
  have h1 : ‖(r : ℂ) * u + (s : ℂ) * b‖ ^ 2 = r ^ 2 * ‖u‖ ^ 2 + 2 * r * (s * ip u b) + s ^ 2 * ‖b‖ ^ 2 := by
    rw [← ip_self, ← ip_self, ← ip_self]
    simp only [ip, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring
  rw [hu] at h1
  have h2 := sq_nonneg (‖(r : ℂ) * u + (s : ℂ) * b‖ - r)
  have h3 : 0 ≤ s ^ 2 * ‖b‖ ^ 2 := by positivity
  have h4 : 0 ≤ (2 * r - 1) * (s ^ 2 * ‖b‖ ^ 2) := mul_nonneg (by linarith) h3
  have h5 : (2 * r) * ‖(r : ℂ) * u + (s : ℂ) * b‖ ≤ (2 * r) * (r + s * ip u b + s ^ 2 * ‖b‖ ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left h5 (by linarith)

/-- summation by parts for periodic sequences -/
theorem parts {k : ℕ} {v w : ℕ → ℂ} (hv : v k = v 0) (hw : w k = w 0) :
    ∑ i ∈ Finset.range k, ip (v i) (w (i + 1) - w i) =
      ∑ i ∈ Finset.range k, ip (v i - v (i + 1)) (w (i + 1)) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h : ∀ i, ip (v i) (w (i + 1) - w i) - ip (v i - v (i + 1)) (w (i + 1)) =
      ip (v (i + 1)) (w (i + 1)) - ip (v i) (w i) := by
    intro i; simp only [ip, Complex.sub_re, Complex.sub_im]; ring
  simp only [h]
  rw [Finset.sum_range_sub (fun i => ip (v i) (w i)), hv, hw, sub_self]

theorem per_eq {k : ℕ} {f : ℕ → ℂ} (hf : ∀ i, f (i + k) = f i) {i j : ℕ} (h : i % k = j % k) : f i = f j := by
  have hp : Function.Periodic f k := hf
  rw [← hp.map_mod_nat i, h, hp.map_mod_nat]

theorem min_exists {F : Set ℂ} (hF : IsCompact F) (hne : F.Nonempty) (d : ℕ → St) {k : ℕ} (hk : 0 < k) :
    ∃ p : ℕ → ℂ, (∀ i, p i ∈ F) ∧ (∀ i, p (i + k) = p i) ∧
      ∀ p' : ℕ → ℂ, (∀ i, p' i ∈ F) → (∀ i, p' (i + k) = p' i) →
        ∑ i ∈ Finset.range k, ‖p (i + 1) + la (d i) - p i‖ ≤
          ∑ i ∈ Finset.range k, ‖p' (i + 1) + la (d i) - p' i‖ := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin k => F) := isCompact_univ_pi fun _ => hF
  obtain ⟨z, hz⟩ := hne
  have hKn : (Set.univ.pi fun _ : Fin k => F).Nonempty := ⟨fun _ => z, fun _ _ => hz⟩
  have hf : Continuous fun q : Fin k → ℂ => ∑ i ∈ Finset.range k,
      ‖q ⟨(i + 1) % k, Nat.mod_lt _ hk⟩ + la (d i) - q ⟨i % k, Nat.mod_lt _ hk⟩‖ := by fun_prop
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hKn hf.continuousOn
  refine ⟨fun i => q ⟨i % k, Nat.mod_lt _ hk⟩, fun i => hq _ (Set.mem_univ _), fun i => ?_, fun p' h1 h2 => ?_⟩
  · simp only [Nat.add_mod_right]
  · have h3 := isMinOn_iff.1 hmin (fun j : Fin k => p' j) fun j _ => h1 _
    have hp : Function.Periodic p' k := h2
    simpa only [hp.map_mod_nat] using h3

theorem foc {F : Set ℂ} (hc : Convex ℝ F) {d : ℕ → St} {k : ℕ} (hk : 0 < k) {p v : ℕ → ℂ} {r : ℕ → ℝ}
    (hF : ∀ i, p i ∈ F) (hper : ∀ i, p (i + k) = p i)
    (hmin : ∀ p' : ℕ → ℂ, (∀ i, p' i ∈ F) → (∀ i, p' (i + k) = p' i) →
        ∑ i ∈ Finset.range k, ‖p (i + 1) + la (d i) - p i‖ ≤
          ∑ i ∈ Finset.range k, ‖p' (i + 1) + la (d i) - p' i‖)
    (hr : ∀ i, 1 / 2 ≤ r i) (hv : ∀ i, ‖v i‖ = 1) (ha : ∀ i, p (i + 1) + la (d i) - p i = (r i : ℂ) * v i)
    (hvp : ∀ i, v (i + k) = v i) (n : ℕ) (y : ℂ) (hy : y ∈ F) : 0 ≤ ip (v n - v (n + 1)) (y - p (n + 1)) := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℂ, w = fun j => if j % k = (n + 1) % k then y - p (n + 1) else 0 := ⟨_, rfl⟩
  have hw1 : ∀ j, j % k = (n + 1) % k → w j = y - p (n + 1) := fun j hj => by rw [hw]; exact if_pos hj
  have hw0 : ∀ j, j % k ≠ (n + 1) % k → w j = 0 := fun j hj => by rw [hw]; exact if_neg hj
  have hwp : ∀ i, w (i + k) = w i := by intro i; simp only [hw, Nat.add_mod_right]
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ ∑ i ∈ Finset.range k, ip (v i) (w (i + 1) - w i) +
      s * ∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2 := by
    intro s hs hs1
    have h1 := hmin (fun j => p j + (s : ℂ) * w j) (fun j => by
      by_cases hj : j % k = (n + 1) % k
      · have := hc.add_smul_sub_mem (hF (n + 1)) hy (t := s) ⟨hs.le, hs1⟩
        rw [Complex.real_smul] at this
        simpa only [hw1 j hj, per_eq hper hj] using this
      · simpa only [hw0 j hj, mul_zero, add_zero] using hF j) (fun j => by simp only [hper, hwp])
    have h2 : ∑ i ∈ Finset.range k, ‖(p (i + 1) + (s : ℂ) * w (i + 1)) + la (d i) - (p i + (s : ℂ) * w i)‖ ≤
        ∑ i ∈ Finset.range k, (‖p (i + 1) + la (d i) - p i‖ + s * ip (v i) (w (i + 1) - w i) +
          s ^ 2 * ‖w (i + 1) - w i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h3 := norm_add_le_quad (w (i + 1) - w i) (hr i) (hv i) s
      have h4 : ‖p (i + 1) + la (d i) - p i‖ = r i := by
        rw [ha, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr i])]
      have h5 : (p (i + 1) + (s : ℂ) * w (i + 1)) + la (d i) - (p i + (s : ℂ) * w i) =
          (r i : ℂ) * v i + (s : ℂ) * (w (i + 1) - w i) := by rw [← ha]; ring
      rw [h4, h5]; exact h3
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    have h3 := h1.trans h2
    have h4 : 0 ≤ s * (∑ i ∈ Finset.range k, ip (v i) (w (i + 1) - w i) +
      s * ∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2) := by
      rw [mul_add, ← mul_assoc, ← pow_two]; linarith
    exact (mul_nonneg_iff_of_pos_left hs).1 h4
  have hB : 0 ≤ ∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have hA : 0 ≤ ∑ i ∈ Finset.range k, ip (v i) (w (i + 1) - w i) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hB1 : 0 < ∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2 + 1 := by linarith
    have hs : 0 < min 1 (ε / (∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2 + 1)) :=
      lt_min one_pos (div_pos hε hB1)
    have h1 := key _ hs (min_le_left _ _)
    have h2 := (le_div_iff₀ hB1).1 (min_le_right 1 (ε / (∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2 + 1)))
    rw [mul_add, mul_one] at h2
    linarith
  have hv0 : v k = v 0 := by simpa using hvp 0
  have hw00 : w k = w 0 := by simpa using hwp 0
  rw [parts hv0 hw00, Finset.sum_eq_single_of_mem (n % k) (Finset.mem_range.2 (Nat.mod_lt _ hk))] at hA
  · rw [hw1 _ (Nat.mod_add_mod n k 1), per_eq hvp (Nat.mod_mod n k), per_eq hvp (Nat.mod_add_mod n k 1)] at hA
    exact hA
  · intro i hi hne
    rw [hw0 (i + 1) fun h => hne ?_]
    · simp [ip]
    · have h1 : i % k = n % k := Nat.ModEq.add_right_cancel' 1 h
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 hi)] at h1

theorem step_ge {F : Set ℂ} (hs : F ⊆ Metric.closedBall 0 (1 / 4)) {m : St} (hm : m ≠ 0) {x y : ℂ} (hx : x ∈ F)
    (hy : y ∈ F) : 1 / 2 ≤ ‖y + la m - x‖ := by
  have h1 := mem_closedBall_zero_iff.1 (hs hx)
  have h2 := mem_closedBall_zero_iff.1 (hs hy)
  have h3 := one_le_norm_la m hm
  have h4 : ‖la m‖ ≤ ‖y + la m - x‖ + ‖x‖ + ‖y‖ := by
    calc ‖la m‖ = ‖(y + la m - x) + x - y‖ := by congr 1; ring
      _ ≤ ‖(y + la m - x) + x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  linarith

theorem ip_smul (u w : ℂ) (r : ℝ) : ip u ((r : ℂ) * w) = r * ip u w := by
  simp only [ip, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

theorem sum_ge {F : Set ℂ} {d : ℕ → St} {k : ℕ} {p v p' v' : ℕ → ℂ} (h : CP F d k p v)
    (h' : CP F d k p' v') {r r' : ℕ → ℝ} (hr : ∀ i, p (i + 1) + la (d i) - p i = (r i : ℂ) * v i)
    (hr' : ∀ i, p' (i + 1) + la (d i) - p' i = (r' i : ℂ) * v' i) :
    ∑ i ∈ Finset.range k, r i ≤ ∑ i ∈ Finset.range k, r' i * ip (v i) (v' i) := by
  have h1 := parts (k := k) (v := v) (w := fun i => p' i - p i) (by simpa using h.perv 0)
    (by simpa using congrArg₂ (· - ·) (h'.perp 0) (h.perp 0))
  have h2 : 0 ≤ ∑ i ∈ Finset.range k, ip (v i - v (i + 1)) (p' (i + 1) - p (i + 1)) :=
    Finset.sum_nonneg fun i _ => h.force i _ (h'.mem _)
  rw [← h1] at h2
  have h3 : ∀ i, ip (v i) (p' (i + 1) - p (i + 1) - (p' i - p i)) = r' i * ip (v i) (v' i) - r i := by
    intro i
    have h4 : p' (i + 1) - p (i + 1) - (p' i - p i) = (r' i : ℂ) * v' i - (r i : ℂ) * v i := by
      rw [← hr, ← hr']; ring
    have h5 : ip (v i) (v i) = 1 := by rw [ip_self, h.unit]; norm_num
    have h6 : ip (v i) ((r' i : ℂ) * v' i - (r i : ℂ) * v i) =
        ip (v i) ((r' i : ℂ) * v' i) - ip (v i) ((r i : ℂ) * v i) := by
      simp only [ip, Complex.sub_re, Complex.sub_im]; ring
    rw [h4, h6, ip_smul, ip_smul, h5, mul_one]
  simp only [h3, Finset.sum_sub_distrib] at h2
  linarith

theorem ip_tendsto {f g : ℕ → ℂ} {a b : ℂ} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun m => ip (f m) (g m)) atTop (𝓝 (ip a b)) := by
  have h : Continuous fun x : ℂ × ℂ => ip x.1 x.2 := by unfold ip; fun_prop
  exact (h.tendsto (a, b)).comp (hf.prodMk_nhds hg)

end Cp1

theorem cp_exists {F : Set ℂ} (hF : IsCompact F) (hc : Convex ℝ F) (hne : F.Nonempty)
    (hs : F ⊆ Metric.closedBall 0 (1 / 4)) {d : ℕ → St} {k : ℕ} (hd : Word d k) : ∃ p v, CP F d k p v := by
  obtain ⟨p, hp, hper, hmin⟩ := Cp1.min_exists hF hne d hd.pos
  have hr : ∀ i, 1 / 2 ≤ ‖p (i + 1) + la (d i) - p i‖ := fun i => Cp1.step_ge hs (hd.ne i) (hp i) (hp (i + 1))
  have hr0 : ∀ i, ((‖p (i + 1) + la (d i) - p i‖ : ℝ) : ℂ) ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.2 (by linarith [hr i])
  have hu : ∀ i, ‖(p (i + 1) + la (d i) - p i) / ((‖p (i + 1) + la (d i) - p i‖ : ℝ) : ℂ)‖ = 1 := fun i => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith [hr i])]
  have ha : ∀ i, p (i + 1) + la (d i) - p i = ((‖p (i + 1) + la (d i) - p i‖ : ℝ) : ℂ) *
      ((p (i + 1) + la (d i) - p i) / ((‖p (i + 1) + la (d i) - p i‖ : ℝ) : ℂ)) := fun i =>
    (mul_div_cancel₀ _ (hr0 i)).symm
  have hvp : ∀ i, (p (i + k + 1) + la (d (i + k)) - p (i + k)) /
      ((‖p (i + k + 1) + la (d (i + k)) - p (i + k)‖ : ℝ) : ℂ) =
      (p (i + 1) + la (d i) - p i) / ((‖p (i + 1) + la (d i) - p i‖ : ℝ) : ℂ) := fun i => by
    rw [hd.per, hper, add_right_comm, hper]
  exact ⟨p, fun i => (p (i + 1) + la (d i) - p i) / ((‖p (i + 1) + la (d i) - p i‖ : ℝ) : ℂ), hp, hu,
    fun i => ⟨_, by linarith [hr i], ha i⟩, Cp1.foc hc hd.pos hp hper hmin hr hu ha hvp, hper, hvp⟩

theorem cp_unique {F : Set ℂ} {d : ℕ → St} {k : ℕ} (hk : 0 < k) {p v p' v' : ℕ → ℂ} (h : CP F d k p v)
    (h' : CP F d k p' v') : v' = v := by
  choose r hr0 hr using h.step
  choose r' hr0' hr' using h'.step
  have h1 := Cp1.sum_ge h h' hr hr'
  have h2 := Cp1.sum_ge h' h hr' hr
  have h3 : ∀ i, ip (v i) (v' i) ≤ 1 := fun i => by
    have := Cp1.ip_le (v i) (v' i)
    rwa [h.unit, h'.unit, mul_one] at this
  have h4 : ∑ i ∈ Finset.range k, r i * ip (v' i) (v i) ≤ ∑ i ∈ Finset.range k, r i :=
    Finset.sum_le_sum fun i _ => by
      have : ip (v' i) (v i) = ip (v i) (v' i) := by simp only [ip]; ring
      rw [this]; exact mul_le_of_le_one_right (hr0 i).le (h3 i)
  have h5 : ∑ i ∈ Finset.range k, r' i * (1 - ip (v i) (v' i)) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (hr0' i).le (by linarith [h3 i]))
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hr0' i).le (by linarith [h3 i])).1 h5
  have h7 : ∀ i < k, v i = v' i := fun i hi => by
    have h8 := (mul_eq_zero.1 (h6 i (Finset.mem_range.2 hi))).resolve_left (hr0' i).ne'
    exact Cp1.eq_of_ip (h.unit i) (h'.unit i) (by linarith)
  funext i
  rw [← Cp1.per_eq h.perv (Nat.mod_mod i k), ← Cp1.per_eq h'.perv (Nat.mod_mod i k)]
  exact (h7 _ (Nat.mod_lt _ hk)).symm

theorem cp_limit {Fs : ℕ → Set ℂ} {Q : Set ℂ} {d : ℕ → St} {k : ℕ} (hd : Word d k) {p v : ℕ → ℕ → ℂ}
    (hs : ∀ m, Fs m ⊆ Metric.closedBall 0 (1 / 4)) (h : ∀ m, CP (Fs m) d k (p m) (v m))
    (hin : ∀ z ∈ Q, ∃ zs : ℕ → ℂ, (∀ m, zs m ∈ Fs m) ∧ Tendsto zs atTop (𝓝 z))
    (hout : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ zs : ℕ → ℂ, (∀ m, zs m ∈ Fs (φ m)) → ∀ z, Tendsto zs atTop (𝓝 z) → z ∈ Q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p' v', CP Q d k p' v' ∧ (∀ i, Tendsto (fun m => p (φ m) i) atTop (𝓝 (p' i))) ∧
      ∀ i, Tendsto (fun m => v (φ m) i) atTop (𝓝 (v' i)) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin k =>
      Metric.closedBall (0 : ℂ) (1 / 4) ×ˢ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨g, -, φ, hφ, hg⟩ := hK.tendsto_subseq (x := fun m (i : Fin k) => (p m i, v m i)) fun m i _ =>
    ⟨hs m ((h m).mem i), mem_closedBall_zero_iff.2 ((h m).unit i).le⟩
  have hg1 : ∀ i : ℕ, Tendsto (fun m => (p (φ m) i, v (φ m) i)) atTop (𝓝 (g ⟨i % k, Nat.mod_lt _ hd.pos⟩)) := by
    intro i
    refine ((tendsto_pi_nhds.1 hg) ⟨i % k, Nat.mod_lt _ hd.pos⟩).congr fun m => ?_
    exact Prod.ext (Cp1.per_eq (h (φ m)).perp (Nat.mod_mod i k)) (Cp1.per_eq (h (φ m)).perv (Nat.mod_mod i k))
  have hp : ∀ i : ℕ, Tendsto (fun m => p (φ m) i) atTop (𝓝 (g ⟨i % k, Nat.mod_lt _ hd.pos⟩).1) := fun i =>
    (continuous_fst.tendsto _).comp (hg1 i)
  have hv : ∀ i : ℕ, Tendsto (fun m => v (φ m) i) atTop (𝓝 (g ⟨i % k, Nat.mod_lt _ hd.pos⟩).2) := fun i =>
    (continuous_snd.tendsto _).comp (hg1 i)
  refine ⟨φ, hφ, fun i => (g ⟨i % k, Nat.mod_lt _ hd.pos⟩).1, fun i => (g ⟨i % k, Nat.mod_lt _ hd.pos⟩).2,
    ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i y hy => ?_, fun i => ?_, fun i => ?_⟩, hp, hv⟩
  · exact hout φ hφ _ (fun m => (h (φ m)).mem i) _ (hp i)
  · exact tendsto_nhds_unique (hv i).norm (by simp only [(h _).unit]; exact tendsto_const_nhds)
  · have h1 := ((hp (i + 1)).add_const (la (d i))).sub (hp i)
    refine ⟨_, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (ge_of_tendsto' h1.norm fun m =>
      Cp1.step_ge (hs (φ m)) (hd.ne i) ((h (φ m)).mem i) ((h (φ m)).mem (i + 1))), ?_⟩
    refine tendsto_nhds_unique h1 ((((Complex.continuous_ofReal.tendsto _).comp h1.norm).mul (hv i)).congr
      fun m => ?_)
    obtain ⟨r, hr, h2⟩ := (h (φ m)).step i
    simp only [Function.comp]
    rw [h2, norm_mul, (h (φ m)).unit, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  · obtain ⟨zs, h1, h2⟩ := hin y hy
    exact ge_of_tendsto' (Cp1.ip_tendsto ((hv i).sub (hv (i + 1)))
      ((h2.comp hφ.tendsto_atTop).sub (hp (i + 1)))) fun m => (h (φ m)).force i _ (h1 (φ m))
  · simp only [Nat.add_mod_right]
  · simp only [Nat.add_mod_right]

end TQ

namespace TQ
open Filter Topology ComplexConjugate

namespace Field1

lemma ip_eq (z w : ℂ) : ((ip z w : ℝ) : ℂ) = (z * conj w + conj z * w) / 2 := by
  apply Complex.ext <;> simp [ip] <;> ring

lemma la_mem {M : Subfield ℂ} (hI : Complex.I ∈ M) (m : St) : la m ∈ M := by
  have : la m = (m.1 : ℂ) + (m.2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [la]
  rw [this]
  exact M.add_mem (intCast_mem M _) (M.mul_mem (intCast_mem M _) hI)

lemma refl_pt {z n : ℂ} {h : ℝ} (hn : ‖n‖ = 1) (hz : ip z n = h) : z = -n ^ 2 * conj z + 2 * h * n := by
  have h1 : n * conj n = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  have h2 := ip_eq z n
  rw [hz] at h2
  rw [h2]
  linear_combination (-z) * h1

/-- the data carried along the path: direction and position are images of the starting direction -/
def Rep (M : Subfield ℂ) (w q u : ℂ) : Prop :=
  ∃ a ∈ M, ∃ b ∈ M, ∃ R : ℝ, 0 ≤ R ∧ a ≠ 0 ∧
    ((u = a * w ∧ q = a * (R * w) + b) ∨ (u = a * conj w ∧ q = a * (R * conj w) + b))

lemma Rep.step {M : Subfield ℂ} (hI : Complex.I ∈ M) {w q u q' : ℂ} {m : St} (h : Rep M w q u)
    (hs : ∃ r : ℝ, 0 < r ∧ q' + la m - q = (r : ℂ) * u) :
    ∃ a ∈ M, ∃ b ∈ M, ∃ R : ℝ, 0 < R ∧ a ≠ 0 ∧
    ((u = a * w ∧ q' = a * (R * w) + b) ∨ (u = a * conj w ∧ q' = a * (R * conj w) + b)) := by
  obtain ⟨a, ha, b, hb, R, hR, ha0, h⟩ := h
  obtain ⟨r, hr, hs⟩ := hs
  refine ⟨a, ha, b - la m, M.sub_mem hb (la_mem hI m), R + r, by linarith, ha0, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; refine ⟨h1, ?_⟩
    push_cast
    linear_combination hs + h2 + r * h1
  · right; refine ⟨h1, ?_⟩
    push_cast
    linear_combination hs + h2 + r * h1

lemma sq_mem {M : Subfield ℂ} (hc : ∀ z ∈ M, conj z ∈ M) {w q a b : ℂ} {R : ℝ} (hw : ‖w‖ = 1) (ha : a ∈ M)
    (hb : b ∈ M) (hR : 0 < R) (ha0 : a ≠ 0) (hq : q ∈ M)
    (h : q = a * (R * w) + b ∨ q = a * (R * conj w) + b) : w ^ 2 ∈ M := by
  have h1 : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; exact zero_ne_one hw
  have key : (R : ℂ) * w ∈ M := by
    rcases h with h | h
    · have : (R : ℂ) * w = a⁻¹ * (q - b) := by rw [h]; field_simp; ring
      rw [this]; exact M.mul_mem (M.inv_mem ha) (M.sub_mem hq hb)
    · have h2 : (R : ℂ) * conj w = a⁻¹ * (q - b) := by rw [h]; field_simp; ring
      have h3 : (R : ℂ) * w = conj ((R : ℂ) * conj w) := by simp
      rw [h3, h2]; exact hc _ (M.mul_mem (M.inv_mem ha) (M.sub_mem hq hb))
  have h4 : w ^ 2 = ((R : ℂ) * w) * (conj ((R : ℂ) * w))⁻¹ := by
    have h5 : conj ((R : ℂ) * w) ≠ 0 := by
      rw [Ne, map_eq_zero]; exact mul_ne_zero hR' hw0
    rw [eq_mul_inv_iff_mul_eq₀ h5]
    simp only [map_mul, Complex.conj_ofReal]
    linear_combination (R : ℂ) * w * h1
  rw [h4]; exact M.mul_mem key (M.inv_mem (hc _ key))

lemma mem_of_sq {M : Subfield ℂ} {a u w : ℂ} (hc : ∀ z ∈ M, conj z ∈ M) (ha : a ∈ M) (hw : w ^ 2 ∈ M)
    (h : u = a * w ∨ u = a * conj w) : u ^ 2 ∈ M := by
  rcases h with h | h
  · rw [h, mul_pow]; exact M.mul_mem (M.pow_mem ha 2) hw
  · rw [h, mul_pow, ← map_pow]; exact M.mul_mem (M.pow_mem ha 2) (hc _ hw)

end Field1

open Field1 in
theorem field_dir {M : Subfield ℂ} (hI : Complex.I ∈ M) (hc : ∀ z ∈ M, conj z ∈ M) {d : ℕ → St} {k : ℕ} (hk : 0 < k)
    {p v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) (hs : ∀ i, ∃ r : ℝ, 0 < r ∧ p (i + 1) + la (d i) - p i = (r : ℂ) * v i)
    (hp : ∀ i, p (i + k) = p i) (hv : ∀ i, v (i + k) = v i)
    (h : ∀ i, v (i + 1) = v i ∨ (∃ (n : ℂ) (h : ℝ), n ∈ M ∧ (h : ℂ) ∈ M ∧ ‖n‖ = 1 ∧ ip (p (i + 1)) n = h ∧
      v (i + 1) = -n ^ 2 * conj (v i)) ∨ p (i + 1) ∈ M) (hex : ∃ i, p (i + 1) ∈ M) : ∀ i, v i ^ 2 ∈ M := by
  classical
  obtain ⟨i₀, hi₀⟩ := hex
  have hpm : ∀ m i, p (i + m * k) = p i := by
    intro m; induction m with
    | zero => intro i; simp
    | succ m ih => intro i; rw [Nat.succ_mul, ← add_assoc, hp, ih]
  have hvm : ∀ m i, v (i + m * k) = v i := by
    intro m; induction m with
    | zero => intro i; simp
    | succ m ih => intro i; rw [Nat.succ_mul, ← add_assoc, hv, ih]
  -- from a point of the field to the next one
  have main : ∀ s, p s ∈ M → ∀ j, (∀ i, s < i → i ≤ s + j → p i ∉ M) → Rep M (v s) (p (s + j)) (v (s + j)) := by
    intro s hsM j
    induction j with
    | zero =>
      intro _
      exact ⟨1, M.one_mem, p s, hsM, 0, le_rfl, one_ne_zero, Or.inl ⟨by simp, by simp⟩⟩
    | succ j ih =>
      intro hno
      have h1 := (ih fun i h1 h2 => hno i h1 (by omega)).step hI (hs (s + j))
      obtain ⟨a, ha, b, hb, R, hR, ha0, h2⟩ := h1
      rcases h (s + j) with h3 | ⟨n, t, hn, ht, hn1, h4, h5⟩ | h3
      · refine ⟨a, ha, b, hb, R, hR.le, ha0, ?_⟩
        rw [← add_assoc, h3]; exact h2
      · have hn0 : n ≠ 0 := by intro h0; rw [h0, norm_zero] at hn1; exact zero_ne_one hn1
        have h6 := refl_pt hn1 h4
        refine ⟨-n ^ 2 * conj a, M.mul_mem (M.neg_mem (M.pow_mem hn 2)) (hc _ ha), -n ^ 2 * conj b + 2 * t * n,
          M.add_mem (M.mul_mem (M.neg_mem (M.pow_mem hn 2)) (hc _ hb))
            (M.mul_mem (M.mul_mem (ofNat_mem M 2) ht) hn), R, hR.le,
          mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hn0)) ((map_ne_zero _).2 ha0), ?_⟩
        rw [← add_assoc, h5, h6]
        rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · right
          rw [e1, e2]; simp only [map_mul, map_add, Complex.conj_ofReal]
          constructor <;> ring
        · left
          rw [e1, e2]; simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_conj]
          constructor <;> ring
      · exact absurd h3 (hno _ (by omega) (by omega))
  intro i
  -- last field point s at or before i (shifted), next one after
  let P : ℕ → Prop := fun n => p n ∈ M
  have hP0 : P (i₀ + 1) := hi₀
  let I := i + (i₀ + 1) * k
  have hI1 : i₀ + 1 ≤ I := by
    have : i₀ + 1 ≤ (i₀ + 1) * k := Nat.le_mul_of_pos_right _ hk
    omega
  let s := Nat.findGreatest P I
  have hsP : P s := Nat.findGreatest_spec hI1 hP0
  have hsI : s ≤ I := Nat.findGreatest_le I
  have hs' : ∀ n, s < n → n ≤ I → ¬ P n := fun n h1 h2 => Nat.findGreatest_is_greatest h1 h2
  have hex2 : ∃ n, I < n ∧ P n := by
    refine ⟨i₀ + 1 + (I + 1) * k, ?_, ?_⟩
    · have : I + 1 ≤ (I + 1) * k := Nat.le_mul_of_pos_right _ hk
      omega
    · show p _ ∈ M
      rw [hpm]; exact hi₀
  let e := Nat.find hex2
  have he : I < e ∧ P e := Nat.find_spec hex2
  have he' : ∀ n, I < n → n < e → ¬ P n := fun n h1 h2 h3 => Nat.find_min hex2 h2 ⟨h1, h3⟩
  have hno : ∀ n, s < n → n < e → ¬ P n := by
    intro n h1 h2
    rcases le_or_gt n I with h3 | h3
    · exact hs' n h1 h3
    · exact he' n h3 h2
  have hw : v s ^ 2 ∈ M := by
    have h1 := main s hsP (e - 1 - s) (fun n h1 h2 => hno n h1 (by omega))
    have e1 : s + (e - 1 - s) = e - 1 := by omega
    rw [e1] at h1
    obtain ⟨a, ha, b, hb, R, hR, ha0, h2⟩ := h1.step hI (hs (e - 1))
    have e2 : e - 1 + 1 = e := by omega
    rw [e2] at h2
    exact sq_mem hc (hu s) ha hb hR ha0 he.2 (h2.imp (fun h => h.2) fun h => h.2)
  have h1 := main s hsP (I - s) (fun n h1 h2 => hno n h1 (by omega))
  have e1 : s + (I - s) = I := by omega
  rw [e1] at h1
  obtain ⟨a, ha, b, hb, R, hR, ha0, h2⟩ := h1
  have := mem_of_sq hc ha hw (h2.imp (fun h => h.1) fun h => h.1)
  have e3 : v I = v i := hvm _ _
  rwa [e3] at this

theorem vertex_mem {M : Subfield ℂ} (hI : Complex.I ∈ M) (hc : ∀ z ∈ M, conj z ∈ M) {J : Finset Side} (hJ : GoodJ J)
    (hM : ∀ j ∈ J, j.1 ∈ M ∧ (j.2 : ℂ) ∈ M) {z : ℂ} {j j' : Side} (hj : j ∈ J) (hj' : j' ∈ J) (hne : j ≠ j')
    (h : ip z j.1 = j.2) (h' : ip z j'.1 = j'.2) : z ∈ M := by
  obtain ⟨z₀, hz₀⟩ := hJ.inner
  have u1 := hJ.unit j hj
  have u2 := hJ.unit j' hj'
  have q1 := hz₀ j hj
  have q2 := hz₀ j' hj'
  obtain ⟨a, s⟩ := j
  obtain ⟨b, t⟩ := j'
  simp only at *
  have n1 : a * conj a = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, u1]; simp
  have n2 : b * conj b = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, u2]; simp
  have hdet : a * conj b - conj a * b ≠ 0 := by
    intro h0
    have hab : a ^ 2 = b ^ 2 := by linear_combination a * b * h0 - a ^ 2 * n2 + b ^ 2 * n1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hab with h1 | h1
    · subst h1
      exact hne (hJ.inj _ hj _ hj' (by simpa using h.symm.trans h'))
    · subst h1
      simp only [ip, Complex.neg_re, Complex.neg_im] at h h' q1 q2
      linarith
  have e1 := Field1.ip_eq z a
  have e2 := Field1.ip_eq z b
  rw [h] at e1; rw [h'] at e2
  have : z = (2 * t * a - 2 * s * b) / (a * conj b - conj a * b) := by
    rw [eq_div_iff hdet]
    linear_combination (-2 * a) * e2 + 2 * b * e1
  rw [this]
  exact M.div_mem (M.sub_mem (M.mul_mem (M.mul_mem (ofNat_mem M 2) (hM _ hj').2) (hM _ hj).1)
    (M.mul_mem (M.mul_mem (ofNat_mem M 2) (hM _ hj).2) (hM _ hj').1))
    (M.sub_mem (M.mul_mem (hM _ hj).1 (hc _ (hM _ hj').1)) (M.mul_mem (hc _ (hM _ hj).1) (hM _ hj').1))

namespace Field1
lemma ip_cont (n : ℂ) : Continuous fun z : ℂ => ip z n := by
  unfold ip; fun_prop
end Field1

theorem core_exhaust {J : Finset Side} (hJ : GoodJ J) {K : Set ℂ} (hK : IsCompact K) (hKJ : K ⊆ poly J)
    (hK1 : ∀ z ∈ K, OneAct J z) : ∃ c : ℝ, 0 < c ∧ K ⊆ Core J c := by
  classical
  -- one pair of sides at a time
  have pair : ∀ x : Side × Side, ∃ c : ℝ, 0 < c ∧ (x.1 ∈ J → x.2 ∈ J → x.1 ≠ x.2 → ∀ z ∈ K,
      c ≤ (x.1.2 - ip z x.1.1) + (x.2.2 - ip z x.2.1)) := by
    intro x
    by_cases hx : x.1 ∈ J ∧ x.2 ∈ J ∧ x.1 ≠ x.2
    · rcases K.eq_empty_or_nonempty with h0 | h0
      · exact ⟨1, one_pos, fun _ _ _ z hz => by rw [h0] at hz; exact hz.elim⟩
      · have hcont : ContinuousOn (fun z => (x.1.2 - ip z x.1.1) + (x.2.2 - ip z x.2.1)) K :=
          ((continuous_const.sub (Field1.ip_cont _)).add (continuous_const.sub (Field1.ip_cont _))).continuousOn
        obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn h0 hcont
        refine ⟨_, ?_, fun _ _ _ w hw => hmin hw⟩
        have h1 := hKJ hz _ hx.1
        have h2 := hKJ hz _ hx.2.1
        by_contra hcon
        simp only [not_lt] at hcon
        exact hx.2.2 (hK1 z hz _ hx.1 _ hx.2.1 (by linarith) (by linarith))
    · exact ⟨1, one_pos, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hx⟩
  choose f hf1 hf2 using pair
  rcases (J ×ˢ J).eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun z hz => ⟨hKJ hz, fun j hj j' hj' _ => ?_⟩⟩
    have : (j, j') ∈ J ×ˢ J := Finset.mem_product.2 ⟨hj, hj'⟩
    rw [h0] at this; simp at this
  · refine ⟨(J ×ˢ J).inf' h0 f, (Finset.lt_inf'_iff _).2 fun x _ => hf1 x, fun z hz => ⟨hKJ hz, ?_⟩⟩
    intro j hj j' hj' hne
    exact (Finset.inf'_le f (Finset.mem_product.2 ⟨hj, hj'⟩)).trans (hf2 (j, j') hj hj' hne z hz)

theorem core_dense {J : Finset Side} (hJ : GoodJ J) {z : ℂ} (hz : z ∈ poly J) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c < c₀, ∃ w ∈ Core J c, ‖w - z‖ < ε := by
  classical
  obtain ⟨z₀, hz₀⟩ := hJ.inner
  obtain ⟨a, ha, haJ⟩ : ∃ a : ℝ, 0 < a ∧ ∀ j ∈ J, a ≤ j.2 - ip z₀ j.1 := by
    rcases J.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by simp [h0]⟩
    · exact ⟨J.inf' h0 fun j => j.2 - ip z₀ j.1, (Finset.lt_inf'_iff _).2 fun j hj => by linarith [hz₀ j hj],
        fun j hj => Finset.inf'_le _ hj⟩
  let t : ℝ := min 1 (ε / (2 * (‖z₀ - z‖ + 1)))
  have hN : 0 < ‖z₀ - z‖ + 1 := by positivity
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hslack : ∀ j ∈ J, t * a ≤ j.2 - ip (z + t * (z₀ - z)) j.1 := by
    intro j hj
    have e : ip (z + t * (z₀ - z)) j.1 = (1 - t) * ip z j.1 + t * ip z₀ j.1 := by
      simp [ip]; ring
    rw [e]
    have h1 := hz j hj
    have h2 := haJ j hj
    nlinarith
  refine ⟨t * a, by positivity, fun c hc => ⟨z + t * (z₀ - z), ⟨fun j hj => ?_, fun j hj j' hj' _ => ?_⟩, ?_⟩⟩
  · have := hslack j hj
    have : 0 < t * a := by positivity
    linarith
  · have h1 := hslack j hj
    have h2 := hslack j' hj'
    have : 0 < t * a := by positivity
    linarith
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have h1 : t ≤ ε / (2 * (‖z₀ - z‖ + 1)) := min_le_right _ _
    calc t * ‖z₀ - z‖ ≤ ε / (2 * (‖z₀ - z‖ + 1)) * (‖z₀ - z‖ + 1) := by
          apply mul_le_mul h1 (by linarith) (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := by linarith

end TQ

namespace TQ
open Filter Topology ComplexConjugate

namespace Stab

lemma hol_none {ι : Type} (n : ι → ℂ) (b : ℕ → Option ι) {i : ℕ} (h : b i = none) (z : ℂ) :
    Hol n b (i + 1) z = Hol n b i z := by
  simp [Hol, h]

lemma hol_some {ι : Type} (n : ι → ℂ) (b : ℕ → Option ι) {i : ℕ} {s : ι} (h : b i = some s) (z : ℂ) :
    Hol n b (i + 1) z = -(n s) ^ 2 * conj (Hol n b i z) := by
  simp [Hol, h]

lemma ne0 {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)

theorem hol_par {ι : Type} [Fintype ι] (b : ℕ → Option ι) (k : ℕ) :
    ∃ c : ι → ℤ, ∀ n : ι → ℂ, (∀ s, ‖n s‖ = 1) → ∀ z, Hol n b k z =
      if Even ((Finset.range k).filter fun i => b i ≠ none).card then (∏ s, n s ^ c s) * z
      else -(∏ s, n s ^ c s) * conj z := by
  classical
  induction k with
  | zero => exact ⟨0, fun n hn z => by simp [Hol]⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    cases hb : b k with
    | none =>
      refine ⟨c, fun n hn z => ?_⟩
      have h1 : ((Finset.range (k + 1)).filter fun i => b i ≠ none) =
          (Finset.range k).filter fun i => b i ≠ none := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg (by simp [hb])]
      rw [h1, hol_none n b hb, hc n hn z]
    | some t =>
      refine ⟨fun s => 2 * (if s = t then 1 else 0) - c s, fun n hn z => ?_⟩
      have h1 : ((Finset.range (k + 1)).filter fun i => b i ≠ none).card =
          ((Finset.range k).filter fun i => b i ≠ none).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos (by simp [hb]),
          Finset.card_insert_of_notMem (by simp)]
      have hP : ∏ s, n s ^ (2 * (if s = t then (1 : ℤ) else 0) - c s) = n t ^ 2 * (∏ s, n s ^ c s)⁻¹ := by
        have h2 : ∀ s, n s ^ (2 * (if s = t then (1 : ℤ) else 0) - c s) =
            (if s = t then n t ^ 2 else 1) * (n s ^ c s)⁻¹ := by
          intro s
          rw [zpow_sub₀ (ne0 (hn s)), div_eq_mul_inv]
          congr 1
          split_ifs with h
          · subst h; norm_cast
          · simp
        rw [Finset.prod_congr rfl fun s _ => h2 s, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
        simp
      have hc1 : conj (∏ s, n s ^ c s) = (∏ s, n s ^ c s)⁻¹ := by
        rw [Complex.inv_eq_conj]
        rw [norm_prod]
        exact Finset.prod_eq_one fun s _ => by rw [norm_zpow, hn s, one_zpow]
      rw [h1, hol_some n b hb, hc n hn z, hP]
      by_cases he : Even ((Finset.range k).filter fun i => b i ≠ none).card
      · rw [if_pos he, if_neg (by rw [Nat.even_add_one]; exact not_not.2 he), map_mul, hc1]; ring
      · rw [if_neg he, if_pos (by rw [Nat.even_add_one]; exact he), map_mul, map_neg, hc1,
          Complex.conj_conj]
        ring

lemma inv_mem {N H M} (hA : Alg N H M) {x : ℂ} (hx : x ∈ N) : x⁻¹ ∈ N := by
  rw [Complex.inv_eq_conj (hA.unit x hx)]
  obtain ⟨_, _, _, _, h, _, _, _, _, _, _, _⟩ := hA
  exact h x hx

lemma pow_mem {N H M} (hA : Alg N H M) {x : ℂ} (hx : x ∈ N) (m : ℕ) : x ^ m ∈ N := by
  induction m with
  | zero => rw [pow_zero]; exact hA.one
  | succ m ih => rw [pow_succ]; exact hA.mul _ ih _ hx

lemma zpow_mem {N H M} (hA : Alg N H M) {x : ℂ} (hx : x ∈ N) (m : ℤ) : x ^ m ∈ N := by
  cases m with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem hA hx m
  | negSucc m => rw [zpow_negSucc]; exact inv_mem hA (pow_mem hA hx _)

lemma prod_mem {N H M} (hA : Alg N H M) {ι : Type} (S : Finset ι) (f : ι → ℂ) (h : ∀ s, f s ∈ N) :
    ∏ s ∈ S, f s ∈ N := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hA.one
  | insert a S ha ih => rw [Finset.prod_insert ha]; exact hA.mul _ (h a) _ ih

lemma zpow_sum {D : ℂ} (hD : D ≠ 0) {ι : Type} (S : Finset ι) (f : ι → ℤ) :
    ∏ s ∈ S, D ^ f s = D ^ ∑ s ∈ S, f s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hD, ih]

end Stab

theorem hol_formula {ι : Type} [Fintype ι] (b : ℕ → Option ι) (k : ℕ)
    (hev : Even ((Finset.range k).filter fun i => b i ≠ none).card) :
    ∃ c : ι → ℤ, ∀ n : ι → ℂ, (∀ s, ‖n s‖ = 1) → ∀ z, Hol n b k z = (∏ s, n s ^ c s) * z := by
  obtain ⟨c, hc⟩ := Stab.hol_par b k
  refine ⟨c, fun n hn z => ?_⟩
  rw [hc n hn z, if_pos hev]

theorem approx_rel {N H M} (hA : Alg N H M) {ι : Type} [Fintype ι] (c : ι → ℤ) (z : ι → ℂ) (hz : ∀ s, ‖z s‖ = 1)
    (hgcd : (∀ s, c s = 0) ∨ ∃ e : ι → ℤ, ∑ s, c s * e s = 1) (hN : ∏ s, z s ^ c s ∈ N) (ε : ℝ) (hε : 0 < ε) :
    ∃ z' : ι → ℂ, (∀ s, z' s ∈ N ∧ ‖z' s - z s‖ < ε) ∧ ∏ s, z' s ^ c s = ∏ s, z s ^ c s := by
  rcases hgcd with h0 | ⟨e, he⟩
  · choose w hw using fun s => hA.dense (z s) (hz s) ε hε
    exact ⟨w, hw, by simp [h0]⟩
  · have hz0 : ∀ s, z s ≠ 0 := fun s => Stab.ne0 (hz s)
    have hP0 : ∏ t, z t ^ c t ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => zpow_ne_zero _ (hz0 t)
    have hP : ContinuousAt (fun w : ι → ℂ => ∏ t, w t ^ c t) z :=
      tendsto_finsetProd _ fun t _ => (continuous_apply t).continuousAt.zpow₀ (c t) (Or.inl (hz0 t))
    have hF : ContinuousAt (fun (w : ι → ℂ) (s : ι) => w s * ((∏ t, z t ^ c t) / ∏ t, w t ^ c t) ^ e s) z := by
      refine continuousAt_pi.2 fun s => ?_
      refine (continuous_apply s).continuousAt.mul ?_
      refine ContinuousAt.zpow₀ (continuousAt_const.div hP hP0) _ (Or.inl ?_)
      show (∏ t, z t ^ c t) / ∏ t, z t ^ c t ≠ 0
      rw [div_self hP0]
      exact one_ne_zero
    obtain ⟨δ, hδ, hF'⟩ := Metric.continuousAt_iff.1 hF ε hε
    choose w hw using fun s => hA.dense (z s) (hz s) δ hδ
    have h1 := hF' ((dist_pi_lt_iff hδ).2 fun s => by rw [dist_eq_norm]; exact (hw s).2)
    rw [dist_pi_lt_iff hε] at h1
    simp only [div_self hP0, one_zpow, mul_one] at h1
    have hQ : ∏ t, w t ^ c t ∈ N := Stab.prod_mem hA _ _ fun t => Stab.zpow_mem hA (hw t).1 _
    have hQ0 : ∏ t, w t ^ c t ≠ 0 := Stab.ne0 (hA.unit _ hQ)
    have hD : (∏ t, z t ^ c t) / ∏ t, w t ^ c t ∈ N := by
      rw [div_eq_mul_inv]; exact hA.mul _ hN _ (Stab.inv_mem hA hQ)
    refine ⟨fun s => w s * ((∏ t, z t ^ c t) / ∏ t, w t ^ c t) ^ e s, fun s =>
      ⟨hA.mul _ (hw s).1 _ (Stab.zpow_mem hA hD _), by rw [← dist_eq_norm]; exact h1 s⟩, ?_⟩
    have h2 : ∀ s, (w s * ((∏ t, z t ^ c t) / ∏ t, w t ^ c t) ^ e s) ^ c s =
        w s ^ c s * ((∏ t, z t ^ c t) / ∏ t, w t ^ c t) ^ (c s * e s) := by
      intro s
      rw [mul_zpow, ← zpow_mul, mul_comm (e s)]
    rw [Finset.prod_congr rfl fun s _ => h2 s, Finset.prod_mul_distrib, Stab.zpow_sum (Stab.ne0 (hA.unit _ hD)),
      he, zpow_one, mul_div_cancel₀ _ hQ0]

namespace Stab

lemma ip_add (z w u : ℂ) : ip (z + w) u = ip z u + ip w u := by simp [ip]; ring
lemma ip_smul (r : ℝ) (z u : ℂ) : ip ((r : ℂ) * z) u = r * ip z u := by simp [ip]; ring
lemma ip_comm (z u : ℂ) : ip z u = ip u z := by simp [ip]; ring

lemma nsq {n : ℂ} (hn : ‖n‖ = 1) : n.re * n.re + n.im * n.im = 1 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]

lemma refl_vec {n : ℂ} (hn : ‖n‖ = 1) (v : ℂ) : -n ^ 2 * conj v = v - ((2 * ip v n : ℝ) : ℂ) * n := by
  have h := nsq hn
  apply Complex.ext
  · simp [ip, pow_two]; linear_combination v.re * h
  · simp [ip, pow_two]; linear_combination v.im * h

lemma refl_fix {n z : ℂ} {h : ℝ} (hn : ‖n‖ = 1) (hz : ip z n = h) : -n ^ 2 * conj z + 2 * (h : ℂ) * n = z := by
  rw [refl_vec hn, hz]; push_cast; ring

lemma force_geom {J : Finset Side} {P : ℂ} {S : Side} (hn : ‖S.1‖ = 1) (hact : ip P S.1 = S.2)
    (hoth : ∀ j ∈ J, j ≠ S → ip P j.1 < j.2) {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hne : u ≠ w)
    (hf : ∀ y ∈ poly J, 0 ≤ ip (u - w) (y - P)) : ip u S.1 < 0 ∧ w = -S.1 ^ 2 * conj u := by
  have hA : ∀ e : ℂ, ip e S.1 ≤ 0 → 0 ≤ ip (u - w) e := by
    intro e he
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ J, ip (P + (t : ℂ) * e) j.1 ≤ j.2 := by
      rw [Filter.eventually_all_finset]
      intro j hj
      by_cases hjS : j = S
      · rw [hjS]
        filter_upwards [self_mem_nhdsWithin] with t ht
        have h0 : (0 : ℝ) < t := ht
        rw [ip_add, ip_smul, hact]
        nlinarith
      · have h2 : ContinuousAt (fun t : ℝ => ip P j.1 + t * ip e j.1) 0 := by fun_prop
        have h3 : ∀ᶠ t : ℝ in 𝓝 0, ip P j.1 + t * ip e j.1 < j.2 :=
          h2.eventually_lt continuousAt_const (by simpa using hoth j hj hjS)
        filter_upwards [nhdsWithin_le_nhds h3] with t ht
        rw [ip_add, ip_smul]; exact ht.le
    obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
    have h4 := hf _ ht
    rw [add_sub_cancel_left, ip_comm, ip_smul, ip_comm] at h4
    exact (mul_nonneg_iff_of_pos_left ht0).1 h4
  have n2 := nsq hn
  have nu := nsq hu
  have nw := nsq hw
  have e1 := hA (Complex.I * S.1) (le_of_eq (by simp [ip]; ring))
  have e2 := hA (-(Complex.I * S.1)) (le_of_eq (by simp [ip]; ring))
  have e3 := hA (-S.1) (by simp [ip]; nlinarith)
  simp only [ip, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im] at e1 e2 e3
  have c0 : (u.re - w.re) * S.1.im = (u.im - w.im) * S.1.re := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (u.re - w.re) * S.1.re + (u.im - w.im) * S.1.im := ⟨_, rfl⟩
  have w1 : w.re = u.re - μ * S.1.re := by
    rw [hμ]; linear_combination (u.re - w.re) * n2 - S.1.im * c0
  have w2 : w.im = u.im - μ * S.1.im := by
    rw [hμ]; linear_combination (u.im - w.im) * n2 + S.1.re * c0
  have hμ0 : μ ≠ 0 := by
    intro h
    apply hne
    apply Complex.ext
    · rw [w1, h]; ring
    · rw [w2, h]; ring
  have hq : μ * (μ - 2 * ip u S.1) = 0 := by
    rw [w1, w2] at nw
    simp only [ip]
    linear_combination nw - nu - μ ^ 2 * n2
  have hm : μ = 2 * ip u S.1 := by
    rcases mul_eq_zero.1 hq with h | h
    · exact absurd h hμ0
    · linarith
  constructor
  · have : μ ≤ 0 := by rw [hμ]; linarith
    have := lt_of_le_of_ne this hμ0
    linarith
  · rw [refl_vec hn, ← hm]
    apply Complex.ext
    · simp [w1]
    · simp [w2]

section hol
variable {ι : Type} (n : ι → ℂ) (b : ℕ → Option ι)

lemma hol_add (i : ℕ) (z w : ℂ) : Hol n b i (z + w) = Hol n b i z + Hol n b i w := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases h : b i with
    | none => simp only [hol_none n b h, ih]
    | some s => simp only [hol_some n b h, ih, map_add]; ring

lemma hol_smul (i : ℕ) (r : ℝ) (z : ℂ) : Hol n b i ((r : ℂ) * z) = (r : ℂ) * Hol n b i z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases h : b i with
    | none => simp only [hol_none n b h, ih]
    | some s => simp only [hol_some n b h, ih, map_mul, Complex.conj_ofReal]; ring

lemma hol_norm (hn : ∀ s, ‖n s‖ = 1) (i : ℕ) (z : ℂ) : ‖Hol n b i z‖ = ‖z‖ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases h : b i with
    | none => rw [hol_none n b h, ih]
    | some s => rw [hol_some n b h, norm_mul, norm_neg, norm_pow, hn, one_pow, one_mul, Complex.norm_conj, ih]

lemma hol_per {k : ℕ} (hb : ∀ i, b (i + k) = b i) (hk : ∀ z, Hol n b k z = z) (i : ℕ) (z : ℂ) :
    Hol n b (i + k) z = Hol n b i z := by
  induction i with
  | zero => rw [zero_add]; exact hk z
  | succ i ih =>
    rw [Nat.add_right_comm]
    cases h : b i with
    | none => rw [hol_none n b h, hol_none n b ((hb i).trans h), ih]
    | some s => rw [hol_some n b h, hol_some n b ((hb i).trans h), ih]

end hol

section path
variable {ι : Type}

noncomputable def off (σ : ι → Side) (d : ℕ → St) (b : ℕ → Option ι) : ℕ → ℂ
  | 0 => 0
  | i + 1 => match b i with
    | none => off σ d b i - la (d i)
    | some s => -(σ s).1 ^ 2 * conj (off σ d b i - la (d i)) + 2 * ((σ s).2 : ℂ) * (σ s).1

noncomputable def bas (σ : ι → Side) (d : ℕ → St) (b : ℕ → Option ι) (q : ℂ) (i : ℕ) : ℂ :=
  Hol (fun s => (σ s).1) b i q + off σ d b i

noncomputable def vel (σ : ι → Side) (d : ℕ → St) (b : ℕ → Option ι) (k i : ℕ) : ℂ :=
  Hol (fun s => (σ s).1) b i (((‖off σ d b k‖ : ℝ) : ℂ)⁻¹ * -(off σ d b k))

noncomputable def rs (σ : ι → Side) (d : ℕ → St) (b : ℕ → Option ι) (k : ℕ) (q : ℂ) (R : ℕ → ℝ) (i : ℕ) : ℝ :=
  match b i with
  | none => R i * ‖off σ d b k‖
  | some s => ((σ s).2 - ip (bas σ d b q i - la (d i)) (σ s).1) / ip (vel σ d b k i) (σ s).1

noncomputable def ps (σ : ι → Side) (d : ℕ → St) (b : ℕ → Option ι) (k : ℕ) (q : ℂ) (R : ℕ → ℝ) (i : ℕ) : ℂ :=
  bas σ d b q i - la (d i) + (rs σ d b k q R i : ℂ) * vel σ d b k i

def Cnd (σ : ι → Side) (d : ℕ → St) (b : ℕ → Option ι) (k : ℕ) (q : ℂ) (R : ℕ → ℝ) (i : ℕ) : Prop :=
  rs σ d b k q R i < rs σ d b k q R (i + 1) ∧
  (b i = none → ∀ s, ip (ps σ d b k q R i) (σ s).1 < (σ s).2) ∧
  ∀ s, b i = some s → ip (vel σ d b k i) (σ s).1 < 0 ∧ ∀ s', s' ≠ s → ip (ps σ d b k q R i) (σ s').1 < (σ s').2

variable (σ : ι → Side) (d : ℕ → St) (b : ℕ → Option ι)

lemma off_none {i : ℕ} (h : b i = none) : off σ d b (i + 1) = off σ d b i - la (d i) := by
  simp only [off, h]

lemma off_some {i : ℕ} {s : ι} (h : b i = some s) : off σ d b (i + 1) =
    -(σ s).1 ^ 2 * conj (off σ d b i - la (d i)) + 2 * ((σ s).2 : ℂ) * (σ s).1 := by
  simp only [off, h]

lemma rs_none (k : ℕ) (q : ℂ) (R : ℕ → ℝ) {i : ℕ} (h : b i = none) :
    rs σ d b k q R i = R i * ‖off σ d b k‖ := by
  simp only [rs, h]

lemma rs_some (k : ℕ) (q : ℂ) (R : ℕ → ℝ) {i : ℕ} {s : ι} (h : b i = some s) : rs σ d b k q R i =
    ((σ s).2 - ip (bas σ d b q i - la (d i)) (σ s).1) / ip (vel σ d b k i) (σ s).1 := by
  simp only [rs, h]

lemma bas_none (q : ℂ) {i : ℕ} (h : b i = none) : bas σ d b q (i + 1) = bas σ d b q i - la (d i) := by
  rw [bas, bas, off_none σ d b h, hol_none _ b h]; ring

lemma bas_some (q : ℂ) {i : ℕ} {s : ι} (h : b i = some s) : bas σ d b q (i + 1) =
    -(σ s).1 ^ 2 * conj (bas σ d b q i - la (d i)) + 2 * ((σ s).2 : ℂ) * (σ s).1 := by
  rw [bas, bas, off_some σ d b h, hol_some _ b h]; simp only [map_add, map_sub]; ring

lemma ps_act (k : ℕ) (q : ℂ) (R : ℕ → ℝ) {i : ℕ} {s : ι} (h : b i = some s)
    (h0 : ip (vel σ d b k i) (σ s).1 ≠ 0) : ip (ps σ d b k q R i) (σ s).1 = (σ s).2 := by
  rw [ps, ip_add, ip_smul, rs_some σ d b k q R h, div_mul_cancel₀ _ h0]; ring

lemma ps_next (hu : ∀ s, ‖(σ s).1‖ = 1) (k : ℕ) (q : ℂ) (R : ℕ → ℝ) (i : ℕ)
    (h0 : ∀ s, b i = some s → ip (vel σ d b k i) (σ s).1 ≠ 0) :
    ps σ d b k q R i = bas σ d b q (i + 1) + (rs σ d b k q R i : ℂ) * vel σ d b k (i + 1) := by
  cases h : b i with
  | none => rw [bas_none σ d b q h, vel, hol_none _ b h, ps, vel]
  | some s =>
    have h1 := refl_fix (hu s) (ps_act σ d b k q R h (h0 s h))
    rw [bas_some σ d b q h, vel, hol_some _ b h]
    rw [← h1]
    conv_lhs => rw [ps]
    simp only [map_add, map_mul, Complex.conj_ofReal, vel]
    ring

lemma ps_step (hu : ∀ s, ‖(σ s).1‖ = 1) (k : ℕ) (q : ℂ) (R : ℕ → ℝ) (i : ℕ)
    (h0 : ∀ s, b i = some s → ip (vel σ d b k i) (σ s).1 ≠ 0) :
    ps σ d b k q R (i + 1) + la (d (i + 1)) - ps σ d b k q R i =
      ((rs σ d b k q R (i + 1) - rs σ d b k q R i : ℝ) : ℂ) * vel σ d b k (i + 1) := by
  rw [ps_next σ d b hu k q R i h0, ps]; push_cast; ring

variable {σ d b} {k : ℕ}

lemma off_per (hb : ∀ i, b (i + k) = b i) (hd : ∀ i, d (i + k) = d i) (i : ℕ) :
    off σ d b (i + k) = off σ d b i + Hol (fun s => (σ s).1) b i (off σ d b k) := by
  induction i with
  | zero => rw [zero_add]; simp [off, Hol]
  | succ i ih =>
    rw [Nat.add_right_comm]
    cases h : b i with
    | none =>
      rw [off_none σ d b h, off_none σ d b ((hb i).trans h), ih, hol_none _ b h, hd]; ring
    | some s =>
      rw [off_some σ d b h, off_some σ d b ((hb i).trans h), ih, hol_some _ b h, hd]
      simp only [map_add, map_sub]; ring

lemma vel_smul (h0 : off σ d b k ≠ 0) (i : ℕ) :
    Hol (fun s => (σ s).1) b i (off σ d b k) = -((‖off σ d b k‖ : ℝ) : ℂ) * vel σ d b k i := by
  have h1 : ((‖off σ d b k‖ : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact norm_ne_zero_iff.2 h0
  have h2 : off σ d b k = ((-‖off σ d b k‖ : ℝ) : ℂ) *
      (((‖off σ d b k‖ : ℝ) : ℂ)⁻¹ * -(off σ d b k)) := by
    push_cast; field_simp
  conv_lhs => rw [h2]
  rw [hol_smul, vel]; push_cast; ring

lemma vel_norm (hu : ∀ s, ‖(σ s).1‖ = 1) (h0 : off σ d b k ≠ 0) (i : ℕ) : ‖vel σ d b k i‖ = 1 := by
  rw [vel, hol_norm _ b hu, norm_mul, norm_inv, norm_neg, Complex.norm_real, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)

lemma vel_per (hb : ∀ i, b (i + k) = b i) (hk : ∀ z, Hol (fun s => (σ s).1) b k z = z) (i : ℕ) :
    vel σ d b k (i + k) = vel σ d b k i := by
  rw [vel, hol_per _ b hb hk, vel]

lemma bas_per (hb : ∀ i, b (i + k) = b i) (hd : ∀ i, d (i + k) = d i)
    (hk : ∀ z, Hol (fun s => (σ s).1) b k z = z) (h0 : off σ d b k ≠ 0) (q : ℂ) (i : ℕ) :
    bas σ d b q (i + k) = bas σ d b q i - ((‖off σ d b k‖ : ℝ) : ℂ) * vel σ d b k i := by
  rw [bas, hol_per _ b hb hk, off_per hb hd, vel_smul h0, bas]; ring

lemma rs_per (hb : ∀ i, b (i + k) = b i) (hd : ∀ i, d (i + k) = d i)
    (hk : ∀ z, Hol (fun s => (σ s).1) b k z = z) (h0 : off σ d b k ≠ 0) (q : ℂ) {R : ℕ → ℝ}
    (hR : ∀ i, R (i + k) = R i + 1) (i : ℕ) (hi : ∀ s, b i = some s → ip (vel σ d b k i) (σ s).1 ≠ 0) :
    rs σ d b k q R (i + k) = rs σ d b k q R i + ‖off σ d b k‖ := by
  cases h : b i with
  | none => rw [rs_none σ d b k q R h, rs_none σ d b k q R ((hb i).trans h), hR]; ring
  | some s =>
    have h1 := hi s h
    rw [rs_some σ d b k q R h, rs_some σ d b k q R ((hb i).trans h), vel_per hb hk, bas_per hb hd hk h0, hd]
    have h2 : bas σ d b q i - ((‖off σ d b k‖ : ℝ) : ℂ) * vel σ d b k i - la (d i) =
        (bas σ d b q i - la (d i)) + ((-‖off σ d b k‖ : ℝ) : ℂ) * vel σ d b k i := by push_cast; ring
    rw [h2, ip_add, ip_smul]
    field_simp
    ring

lemma ps_per (hb : ∀ i, b (i + k) = b i) (hd : ∀ i, d (i + k) = d i)
    (hk : ∀ z, Hol (fun s => (σ s).1) b k z = z) (h0 : off σ d b k ≠ 0) (q : ℂ) {R : ℕ → ℝ}
    (hR : ∀ i, R (i + k) = R i + 1) (i : ℕ) (hi : ∀ s, b i = some s → ip (vel σ d b k i) (σ s).1 ≠ 0) :
    ps σ d b k q R (i + k) = ps σ d b k q R i := by
  rw [ps, rs_per hb hd hk h0 q hR i hi, vel_per hb hk, bas_per hb hd hk h0, hd, ps]; push_cast; ring

theorem build (hu : ∀ s, ‖(σ s).1‖ = 1) (hd : Word d k) (hb : ∀ i, b (i + k) = b i)
    (hk : ∀ z, Hol (fun s => (σ s).1) b k z = z) (h0 : off σ d b k ≠ 0) (q : ℂ) {R : ℕ → ℝ}
    (hR : ∀ i, R (i + k) = R i + 1) (J' : Finset Side) (hJ' : ∀ s, s ∈ J' ↔ ∃ i, σ i = s)
    (hQ : ∀ i < k, Cnd σ d b k q R i) :
    ∃ p' v', Clean J' d k p' v' ∧ ∀ i, (v' i ≠ v' (i + 1) ↔ b i ≠ none) := by
  have hQ' : ∀ i, Cnd σ d b k q R i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hi : i < k
      · exact hQ i hi
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
        have hp := hd.pos
        have h1 := ih j (by omega)
        have hi1 : ∀ s, b j = some s → ip (vel σ d b k j) (σ s).1 ≠ 0 := fun s hs => (h1.2.2 s hs).1.ne
        have hi2 : ∀ s, b (j + 1) = some s → ip (vel σ d b k (j + 1)) (σ s).1 ≠ 0 := by
          by_cases hk1 : k = 1
          · intro s hs
            have h2 := vel_per (σ := σ) (d := d) hb hk j
            have h3 := hb j
            rw [hk1] at h3
            rw [h3] at hs
            have h4 := hi1 s hs
            rw [← h2] at h4
            rw [hk1] at h4 ⊢
            exact h4
          · exact fun s hs => ((ih (j + 1) (by omega)).2.2 s hs).1.ne
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_right_comm, rs_per hb hd.per hk h0 q hR j hi1, rs_per hb hd.per hk h0 q hR _ hi2]
          have := h1.1
          linarith
        · rw [hb, ps_per hb hd.per hk h0 q hR j hi1]; exact h1.2.1
        · rw [hb, ps_per hb hd.per hk h0 q hR j hi1, vel_per hb hk]; exact h1.2.2
  have hi : ∀ i s, b i = some s → ip (vel σ d b k i) (σ s).1 ≠ 0 := fun i s hs => ((hQ' i).2.2 s hs).1.ne
  have hv0 : ∀ i, b i = none → vel σ d b k (i + 1) = vel σ d b k i := fun i h => by
    rw [vel, hol_none _ b h, vel]
  have hv1 : ∀ i s, b i = some s → vel σ d b k (i + 1) =
      vel σ d b k i - ((2 * ip (vel σ d b k i) (σ s).1 : ℝ) : ℂ) * (σ s).1 := fun i s h => by
    rw [← refl_vec (hu s), vel, hol_some _ b h, vel]
  have hiff : ∀ i, (vel σ d b k i ≠ vel σ d b k (i + 1) ↔ b i ≠ none) := by
    intro i
    constructor
    · intro h h1
      exact h (hv0 i h1).symm
    · intro h h1
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h
      rw [hv1 i s hs] at h1
      have h2 : ((2 * ip (vel σ d b k i) (σ s).1 : ℝ) : ℂ) * (σ s).1 = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [Complex.ofReal_eq_zero] at h3
        exact hi i s hs (by linarith)
      · exact ne0 (hu s) h3
  have hmem : ∀ i, ps σ d b k q R i ∈ poly J' := by
    intro i j hj
    obtain ⟨s, rfl⟩ := (hJ' j).1 hj
    cases h : b i with
    | none => exact ((hQ' i).2.1 h s).le
    | some t =>
      by_cases hst : s = t
      · rw [hst]; exact (ps_act σ d b k q R h (hi i t h)).le
      · exact (((hQ' i).2.2 t h).2 s hst).le
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hd.pos; omega⟩
  have hp1 : ∀ i, ps σ d b k q R (i + 1 + m) = ps σ d b k q R i := by
    intro i
    have h1 : i + 1 + m = i + k := by omega
    rw [h1, ps_per hb hd.per hk h0 q hR i (hi i)]
  refine ⟨fun i => ps σ d b k q R (i + m), fun i => vel σ d b k i, ⟨⟨fun i => hmem _, vel_norm hu h0, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩, hiff⟩
  · intro i
    have h1 := ps_step σ d b hu k q R (i + m) (hi _)
    have h2 : i + m + 1 = i + k := by omega
    have h3 := (hQ' (i + m)).1
    refine ⟨rs σ d b k q R (i + m + 1) - rs σ d b k q R (i + m), by linarith, ?_⟩
    have h4 : vel σ d b k (i + m + 1) = vel σ d b k i := by rw [h2, vel_per hb hk]
    have h5 : d (i + m + 1) = d i := by rw [h2, hd.per]
    have h6 : i + 1 + m = i + m + 1 := by omega
    rw [h4, h5] at h1
    simp only [h6]
    exact h1
  · intro i y hy
    simp only [hp1]
    cases h : b i with
    | none => rw [hv0 i h]; simp [ip]
    | some s =>
      rw [hv1 i s h, sub_sub_cancel, ip_smul]
      have h1 := hy (σ s) ((hJ' _).2 ⟨s, rfl⟩)
      have h2 := ps_act σ d b k q R h (hi i s h)
      have h3 := ((hQ' i).2.2 s h).1
      have h4 : ip (σ s).1 (y - ps σ d b k q R i) = ip y (σ s).1 - ip (ps σ d b k q R i) (σ s).1 := by
        simp [ip]; ring
      rw [h4, h2]
      nlinarith
  · intro i
    have h1 : i + k + m = i + m + k := by omega
    simp only [h1]
    exact ps_per hb hd.per hk h0 q hR _ (hi _)
  · exact vel_per hb hk
  · intro i h j hj
    simp only [hp1]
    obtain ⟨s, rfl⟩ := (hJ' j).1 hj
    have h1 : b i = none := by
      by_contra h2
      exact (hiff i).2 h2 h
    exact (hQ' i).2.1 h1 s
  · intro i h
    simp only [hp1]
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 ((hiff i).1 h)
    refine ⟨σ s, (hJ' _).2 ⟨s, rfl⟩, ps_act σ d b k q R hs (hi i s hs), ?_⟩
    intro j' hj' hne
    obtain ⟨s', rfl⟩ := (hJ' j').1 hj'
    exact ((hQ' i).2.2 s hs).2 s' fun h2 => hne (by rw [h2])

end path

end Stab

namespace Stab

section cont
variable {ι : Type}

lemma ca_ip {X : Type} [TopologicalSpace X] {f g : X → ℂ} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => ip (f y) (g y)) x := by
  unfold ip
  exact ((Complex.continuous_re.continuousAt.comp hf).mul (Complex.continuous_re.continuousAt.comp hg)).add
    ((Complex.continuous_im.continuousAt.comp hf).mul (Complex.continuous_im.continuousAt.comp hg))

lemma fst_cont (s : ι) : Continuous fun σ : ι → Side => (σ s).1 := (continuous_apply s).fst
lemma snd_cont (s : ι) : Continuous fun σ : ι → Side => (σ s).2 := (continuous_apply s).snd

lemma off_cont (d : ℕ → St) (b : ℕ → Option ι) (i : ℕ) : Continuous fun σ : ι → Side => off σ d b i := by
  induction i with
  | zero => simp only [off]; exact continuous_const
  | succ i ih =>
    cases h : b i with
    | none => simp only [off_none _ d b h]; exact ih.sub continuous_const
    | some s =>
      simp only [off_some _ d b h]
      exact (((fst_cont s).pow 2).neg.mul (Complex.continuous_conj.comp (ih.sub continuous_const))).add
        ((continuous_const.mul (Complex.continuous_ofReal.comp (snd_cont s))).mul (fst_cont s))

lemma hol_cont (b : ℕ → Option ι) (i : ℕ) :
    Continuous fun x : (ι → Side) × ℂ => Hol (fun s => (x.1 s).1) b i x.2 := by
  induction i with
  | zero => simp only [Hol]; exact continuous_snd
  | succ i ih =>
    cases h : b i with
    | none => simp only [hol_none _ b h]; exact ih
    | some s =>
      simp only [hol_some _ b h]
      exact ((((fst_cont s).comp continuous_fst).pow 2).neg).mul (Complex.continuous_conj.comp ih)

variable {σ : ι → Side} {d : ℕ → St} {b : ℕ → Option ι} {k : ℕ}

lemma vel_ca (h0 : off σ d b k ≠ 0) (i : ℕ) : ContinuousAt (fun σ' => vel σ' d b k i) σ := by
  have h1 : ContinuousAt (fun σ' => off σ' d b k) σ := (off_cont d b k).continuousAt
  have h3 : ((‖off σ d b k‖ : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact norm_ne_zero_iff.2 h0
  have h2 : ContinuousAt (fun σ' => ((‖off σ' d b k‖ : ℝ) : ℂ)⁻¹ * -(off σ' d b k)) σ :=
    (ContinuousAt.inv₀ (Complex.continuous_ofReal.continuousAt.comp h1.norm) h3).mul h1.neg
  exact ContinuousAt.comp (g := fun x : (ι → Side) × ℂ => Hol (fun s => (x.1 s).1) b i x.2)
    (f := fun σ' => (σ', ((‖off σ' d b k‖ : ℝ) : ℂ)⁻¹ * -(off σ' d b k)))
    (hol_cont b i).continuousAt (continuousAt_id.prodMk h2)

lemma bas_cont (q : ℂ) (i : ℕ) : Continuous fun σ' : ι → Side => bas σ' d b q i :=
  ((hol_cont b i).comp (continuous_id.prodMk continuous_const)).add (off_cont d b i)

lemma rs_ca (h0 : off σ d b k ≠ 0) (q : ℂ) (R : ℕ → ℝ) (i : ℕ)
    (hi : ∀ s, b i = some s → ip (vel σ d b k i) (σ s).1 ≠ 0) :
    ContinuousAt (fun σ' => rs σ' d b k q R i) σ := by
  cases h : b i with
  | none =>
    simp only [rs_none _ d b k q R h]
    exact continuousAt_const.mul (off_cont d b k).continuousAt.norm
  | some s =>
    simp only [rs_some _ d b k q R h]
    exact ((snd_cont s).continuousAt.sub (ca_ip ((bas_cont q i).continuousAt.sub continuousAt_const)
      (fst_cont s).continuousAt)).div (ca_ip (vel_ca h0 i) (fst_cont s).continuousAt) (hi s h)

lemma ps_ca (h0 : off σ d b k ≠ 0) (q : ℂ) (R : ℕ → ℝ) (i : ℕ)
    (hi : ∀ s, b i = some s → ip (vel σ d b k i) (σ s).1 ≠ 0) :
    ContinuousAt (fun σ' => ps σ' d b k q R i) σ :=
  ((bas_cont q i).continuousAt.sub continuousAt_const).add
    ((Complex.continuous_ofReal.continuousAt.comp (rs_ca h0 q R i hi)).mul (vel_ca h0 i))

lemma cnd_ev [Fintype ι] (h0 : off σ d b k ≠ 0) {q : ℂ} {R : ℕ → ℝ}
    (hi : ∀ i s, b i = some s → ip (vel σ d b k i) (σ s).1 ≠ 0) (i : ℕ) (h : Cnd σ d b k q R i) :
    ∀ᶠ σ' in 𝓝 σ, Cnd σ' d b k q R i := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp := ps_ca h0 q R i (hi i)
  unfold Cnd
  refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
  · exact (rs_ca h0 q R i (hi i)).eventually_lt (rs_ca h0 q R (i + 1) (hi (i + 1))) h1
  · by_cases hn : b i = none
    · have h4 : ∀ᶠ σ' in 𝓝 σ, ∀ s, ip (ps σ' d b k q R i) (σ' s).1 < (σ' s).2 :=
        Filter.eventually_all.2 fun s => (ca_ip hp (fst_cont s).continuousAt).eventually_lt
          (snd_cont s).continuousAt (h2 hn s)
      filter_upwards [h4] with σ' h5 _
      exact h5
    · exact Filter.Eventually.of_forall fun _ h5 => absurd h5 hn
  · refine Filter.eventually_all.2 fun s => ?_
    by_cases hs : b i = some s
    · obtain ⟨h4, h5⟩ := h3 s hs
      have h6 : ∀ᶠ σ' in 𝓝 σ, ip (vel σ' d b k i) (σ' s).1 < 0 :=
        (ca_ip (vel_ca h0 i) (fst_cont s).continuousAt).eventually_lt continuousAt_const h4
      have h7 : ∀ᶠ σ' in 𝓝 σ, ∀ s', s' ≠ s → ip (ps σ' d b k q R i) (σ' s').1 < (σ' s').2 := by
        refine Filter.eventually_all.2 fun s' => ?_
        by_cases hs' : s' = s
        · exact Filter.Eventually.of_forall fun _ h8 => absurd hs' h8
        · filter_upwards [(ca_ip hp (fst_cont s').continuousAt).eventually_lt
            (snd_cont s').continuousAt (h5 s' hs')] with σ' h8 _
          exact h8
      filter_upwards [h6, h7] with σ' h8 h9 _
      exact ⟨h8, h9⟩
    · exact Filter.Eventually.of_forall fun _ h5 => absurd h5 hs

end cont

end Stab

theorem stability {ι : Type} [Fintype ι] (σ : ι → Side) (hu : ∀ s, ‖(σ s).1‖ = 1) (hinj : Function.Injective σ)
    {d : ℕ → St} {k : ℕ} (hd : Word d k) {p v : ℕ → ℂ} {J : Finset Side} (hJ : ∀ s, s ∈ J ↔ ∃ i, σ i = s)
    (h : Clean J d k p v) (b : ℕ → Option ι) (hb : ∀ i, b (i + k) = b i)
    (hb0 : ∀ i, b i = none ↔ v i = v (i + 1)) (hb1 : ∀ i s, b i = some s → ip (p (i + 1)) (σ s).1 = (σ s).2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ' : ι → Side, (∀ s, ‖(σ' s).1‖ = 1 ∧ ‖(σ' s).1 - (σ s).1‖ < ε ∧ |(σ' s).2 - (σ s).2| < ε) →
      (∀ z, Hol (fun s => (σ' s).1) b k z = z) → ∀ J' : Finset Side, (∀ s, s ∈ J' ↔ ∃ i, σ' i = s) →
      ∃ p' v', Clean J' d k p' v' ∧ ∀ i, (v' i ≠ v' (i + 1) ↔ v i ≠ v (i + 1)) := by
  obtain ⟨c, hc⟩ := Stab.hol_par b k
  by_cases hev : Even ((Finset.range k).filter fun i => b i ≠ none).card
  swap
  · refine ⟨1, one_pos, fun σ' h1 h2 => ?_⟩
    exfalso
    have e1 := h2 1
    have e2 := h2 Complex.I
    rw [hc _ (fun s => (h1 s).1), if_neg hev] at e1 e2
    rw [map_one, mul_one] at e1
    rw [e1, Complex.conj_I, one_mul] at e2
    have e3 := congrArg Complex.im e2
    rw [Complex.neg_im, Complex.I_im] at e3
    norm_num at e3
  have hgeo : ∀ i s, b i = some s → ip (v i) (σ s).1 < 0 ∧ v (i + 1) = -(σ s).1 ^ 2 * conj (v i) ∧
      ∀ s', s' ≠ s → ip (p (i + 1)) (σ s').1 < (σ s').2 := by
    intro i s hs
    have hne : v i ≠ v (i + 1) := fun h1 => by
      rw [← hb0, hs] at h1; exact absurd h1 (by simp)
    obtain ⟨j, hj, hj1, hj2⟩ := h.bounce i hne
    have hjs : j = σ s := by
      by_contra h1
      exact absurd (hb1 i s hs) (hj2 _ ((hJ _).2 ⟨s, rfl⟩) (Ne.symm h1)).ne
    rw [hjs] at hj2
    obtain ⟨g1, g2⟩ := Stab.force_geom (hu s) (hb1 i s hs) hj2 (h.cp.unit i) (h.cp.unit (i + 1)) hne (h.cp.force i)
    exact ⟨g1, g2, fun s' hs' => hj2 _ ((hJ _).2 ⟨s', rfl⟩) fun h1 => hs' (hinj h1)⟩
  have hhol : ∀ i, Hol (fun s => (σ s).1) b i (v 0) = v i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      cases hs : b i with
      | none => rw [Stab.hol_none _ b hs, ih]; exact (hb0 i).1 hs
      | some s => rw [Stab.hol_some _ b hs, ih]; exact (hgeo i s hs).2.1.symm
  have hvk : v k = v 0 := by have h1 := h.cp.perv 0; rwa [zero_add] at h1
  have hpk : p k = p 0 := by have h1 := h.cp.perp 0; rwa [zero_add] at h1
  have hk : ∀ z, Hol (fun s => (σ s).1) b k z = z := by
    have h1 := hhol k
    rw [hc _ hu, if_pos hev, hvk] at h1
    have h3 := mul_right_cancel₀ (Stab.ne0 (h.cp.unit 0)) (h1.trans (one_mul _).symm)
    intro z
    rw [hc _ hu, if_pos hev, h3, one_mul]
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ i, r i = ‖p (i + 1) + la (d i) - p i‖ := ⟨_, fun _ => rfl⟩
  have hr0 : ∀ i, 0 < r i ∧ p (i + 1) + la (d i) - p i = (r i : ℂ) * v i := by
    intro i
    obtain ⟨t, ht, h1⟩ := h.cp.step i
    have h2 : r i = t := by
      rw [hr, h1, norm_mul, h.cp.unit, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [h2]; exact ⟨ht, h1⟩
  have hrper : ∀ i, r (i + k) = r i := by
    intro i
    rw [hr, hr, Nat.add_right_comm i k 1, h.cp.perp, h.cp.perp, hd.per]
  obtain ⟨ρ, hρ0, hρ1⟩ : ∃ ρ : ℕ → ℝ, ρ 0 = 0 ∧ ∀ i, ρ (i + 1) = ρ i + r i :=
    ⟨fun i => ∑ l ∈ Finset.range i, r l, Finset.sum_range_zero _, fun i => Finset.sum_range_succ _ _⟩
  have hρk : ∀ i, ρ (i + k) = ρ i + ρ k := by
    intro i
    induction i with
    | zero => rw [zero_add, hρ0, zero_add]
    | succ i ih => rw [Nat.add_right_comm, hρ1, ih, hρ1, hrper]; ring
  have hρpos : ∀ i, 0 < ρ (i + 1) := by
    intro i
    induction i with
    | zero => rw [hρ1, hρ0]; linarith [(hr0 0).1]
    | succ i ih => rw [hρ1]; linarith [(hr0 (i + 1)).1]
  have hL : 0 < ρ k := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hd.pos; omega⟩
    rw [hm]; exact hρpos m
  have hLc : ((ρ k : ℝ) : ℂ) ≠ 0 := by rw [Ne, Complex.ofReal_eq_zero]; exact hL.ne'
  have star0 : ∀ i, p i = Stab.bas σ d b (p 0) i + (ρ i : ℂ) * v i →
      p (i + 1) = Stab.bas σ d b (p 0) i - la (d i) + (ρ (i + 1) : ℂ) * v i := by
    intro i h1
    have h2 := (hr0 i).2
    rw [hρ1]; push_cast
    linear_combination h2 + h1
  have hA : ∀ i, p i = Stab.bas σ d b (p 0) i + (ρ i : ℂ) * v i := by
    intro i
    induction i with
    | zero => simp [Stab.bas, Hol, Stab.off, hρ0]
    | succ i ih =>
      have h1 := star0 i ih
      cases hs : b i with
      | none => rw [Stab.bas_none σ d b (p 0) hs, ← (hb0 i).1 hs]; exact h1
      | some s =>
        have h2 := Stab.refl_fix (hu s) (hb1 i s hs)
        rw [Stab.bas_some σ d b (p 0) hs, (hgeo i s hs).2.1]
        rw [h1] at h2
        rw [h1, ← h2]
        simp only [map_add, map_mul, Complex.conj_ofReal]
        ring
  have star := fun i => star0 i (hA i)
  have hoff : Stab.off σ d b k = -((ρ k : ℝ) : ℂ) * v 0 := by
    have h1 := hA k
    rw [Stab.bas, hk, hpk, hvk] at h1
    linear_combination -h1
  have hnoff : ‖Stab.off σ d b k‖ = ρ k := by
    rw [hoff, norm_mul, norm_neg, Complex.norm_real, h.cp.unit, mul_one, Real.norm_of_nonneg hL.le]
  have h0 : Stab.off σ d b k ≠ 0 := by
    rw [← norm_ne_zero_iff, hnoff]; exact hL.ne'
  have hvel : ∀ i, Stab.vel σ d b k i = v i := by
    intro i
    rw [← hhol i, Stab.vel, hnoff, hoff, neg_mul, neg_neg, inv_mul_cancel_left₀ hLc]
  obtain ⟨R, hR0⟩ : ∃ R : ℕ → ℝ, ∀ i, R i = ρ (i + 1) / ρ k := ⟨_, fun _ => rfl⟩
  have hR : ∀ i, R (i + k) = R i + 1 := by
    intro i
    rw [hR0, hR0, Nat.add_right_comm, hρk, add_div, div_self hL.ne']
  have hrs : ∀ i, Stab.rs σ d b k (p 0) R i = ρ (i + 1) := by
    intro i
    cases hs : b i with
    | none => rw [Stab.rs_none σ d b k (p 0) R hs, hnoff, hR0]; exact div_mul_cancel₀ _ hL.ne'
    | some s =>
      rw [Stab.rs_some σ d b k (p 0) R hs, hvel, div_eq_iff (hgeo i s hs).1.ne]
      have h1 := hb1 i s hs
      rw [star i, Stab.ip_add, Stab.ip_smul] at h1
      linarith
  have hps : ∀ i, Stab.ps σ d b k (p 0) R i = p (i + 1) := by
    intro i
    rw [Stab.ps, hrs, hvel]; exact (star i).symm
  have hcnd : ∀ i, Stab.Cnd σ d b k (p 0) R i := by
    intro i
    refine ⟨by rw [hrs, hrs, hρ1 (i + 1)]; linarith [(hr0 (i + 1)).1], ?_, ?_⟩
    · intro hn s
      rw [hps]; exact h.pass i ((hb0 i).1 hn) _ ((hJ _).2 ⟨s, rfl⟩)
    · intro s hs
      rw [hvel, hps]; exact ⟨(hgeo i s hs).1, (hgeo i s hs).2.2⟩
  have hE : ∀ᶠ σ' in 𝓝 σ, (∀ i ∈ Finset.range k, Stab.Cnd σ' d b k (p 0) R i) ∧ Stab.off σ' d b k ≠ 0 := by
    refine ((Filter.eventually_all_finset _).2 fun i _ =>
      Stab.cnd_ev h0 (fun i s hs => ((hcnd i).2.2 s hs).1.ne) i (hcnd i)).and ?_
    exact (Stab.off_cont d b k).continuousAt.eventually_ne h0
  obtain ⟨ε, hε, hE'⟩ := Metric.eventually_nhds_iff.1 hE
  refine ⟨ε, hε, fun σ' h1 h2 J' hJ' => ?_⟩
  have h3 : dist σ' σ < ε := (dist_pi_lt_iff hε).2 fun s => by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq]; exact (h1 s).2
  obtain ⟨h4, h5⟩ := hE' h3
  obtain ⟨p', v', h6, h7⟩ := Stab.build (fun s => (h1 s).1) hd hb h2 h5 (p 0) hR J' hJ'
    (fun i hi => h4 i (Finset.mem_range.2 hi))
  exact ⟨p', v', h6, fun i => (h7 i).trans (not_congr (hb0 i))⟩

end TQ

namespace TQ
open Filter Topology ComplexConjugate

namespace CaseA

lemma nsq {z : ℂ} (h : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h1 := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at h1
  nlinarith

lemma ip_add (a b c : ℂ) (r : ℝ) : ip (a + (r : ℂ) * b) c = ip a c + r * ip b c := by
  simp [ip]; ring

lemma ip_smul (a b : ℂ) (r : ℝ) : ip a ((r : ℂ) * b) = r * ip a b := by
  simp [ip]; ring

lemma ip_smul' (a b : ℂ) (r : ℝ) : ip ((r : ℂ) * a) b = r * ip a b := by
  simp [ip]; ring

lemma ip_sub (a b c : ℂ) : ip (a - b) c = ip a c - ip b c := by
  simp [ip]; ring

lemma ip_sub' (a b c : ℂ) : ip a (b - c) = ip a b - ip a c := by
  simp [ip]; ring

lemma ip_self {v : ℂ} (h : ‖v‖ = 1) : ip v v = 1 := by
  have := nsq h
  simp only [ip]; nlinarith

lemma ip_I (v : ℂ) : ip v (Complex.I * v) = 0 := by
  simp [ip]; ring

lemma par {x v : ℂ} (hv : ‖v‖ = 1) (h : ip x (Complex.I * v) = 0) : x = ((ip x v : ℝ) : ℂ) * v := by
  have h1 := nsq hv
  simp only [ip, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h
  apply Complex.ext
  · simp only [ip, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (-x.re) * h1 - v.im * h
  · simp only [ip, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (-x.im) * h1 + v.re * h

lemma all_per {K : ℕ} (hK : 0 < K) {P : ℕ → Prop} (h : ∀ i, P i → P (i + K)) (h0 : ∀ i < K, P i) : ∀ i, P i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i < K
    · exact h0 i hi
    · have h1 := h (i - K) (ih (i - K) (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at h1

lemma step_inf (q v : ℂ) (hv : ‖v‖ = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ m : St, ∀ r : ℝ, 0 < r → q + la m = (r : ℂ) * v → ρ ≤ r := by
  by_cases h : ∃ (m : St) (r : ℝ), 0 < r ∧ r < 1 ∧ q + la m = (r : ℂ) * v
  · obtain ⟨m, r, hr, hr1, hm⟩ := h
    refine ⟨r, hr, fun m' r' hr' hm' => ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 := nsq hv
    have e1 := congrArg Complex.re hm
    have e2 := congrArg Complex.im hm
    have e1' := congrArg Complex.re hm'
    have e2' := congrArg Complex.im hm'
    simp only [la, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im] at e1 e2 e1' e2'
    have hx : ((m.1 - m'.1 : ℤ) : ℝ) = (r - r') * v.re := by push_cast; linarith
    have hy : ((m.2 - m'.2 : ℤ) : ℝ) = (r - r') * v.im := by push_cast; linarith
    have hs : ((m.1 - m'.1 : ℤ) : ℝ) ^ 2 + ((m.2 - m'.2 : ℤ) : ℝ) ^ 2 = (r - r') ^ 2 := by
      rw [hx, hy]; linear_combination (r - r') ^ 2 * h1
    have hl : (r - r') ^ 2 < 1 := by nlinarith
    have hg : 0 < (r - r') ^ 2 := by
      have : 0 < r - r' := by linarith
      positivity
    have hs' : (0 : ℝ) < (((m.1 - m'.1) ^ 2 + (m.2 - m'.2) ^ 2 : ℤ) : ℝ) ∧
        (((m.1 - m'.1) ^ 2 + (m.2 - m'.2) ^ 2 : ℤ) : ℝ) < 1 := by
      push_cast; push_cast at hs; constructor <;> linarith
    have h3 : 0 < (m.1 - m'.1) ^ 2 + (m.2 - m'.2) ^ 2 := by exact_mod_cast hs'.1
    have h4 : (m.1 - m'.1) ^ 2 + (m.2 - m'.2) ^ 2 < 1 := by exact_mod_cast hs'.2
    omega
  · push Not at h
    refine ⟨1, one_pos, fun m r hr hm => ?_⟩
    by_contra hlt
    push Not at hlt
    exact h m r hr hlt hm

lemma ev (x y z : ℝ) (h : x < z) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε * y < z := by
  have h1 : Tendsto (fun ε : ℝ => x + ε * y) (𝓝 0) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact (h1.eventually (eventually_lt_nhds h)).filter_mono nhdsWithin_le_nhds

/-- moving all visits by small multiples of a periodic field E -/
lemma shift0 {J : Finset Side} {d : ℕ → St} {K : ℕ} (hK : 0 < K) {p v E : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1)
    (hs : ∀ i, ∃ r : ℝ, 0 < r ∧ p (i + 1) + la (d i) - p i = (r : ℂ) * v i)
    (hp : ∀ i, p (i + K) = p i) (hv : ∀ i, v (i + K) = v i) (hE : ∀ i, E (i + K) = E i)
    (hEs : ∀ i, ∃ t : ℝ, E (i + 1) - E i = (t : ℂ) * v (i + 1))
    (hin : ∀ i, ∀ j ∈ J, ip (p (i + 1)) j.1 ≤ j.2)
    (hstr : ∀ i, v i = v (i + 1) → ∀ j ∈ J, ip (p (i + 1)) j.1 = j.2 → ip (E i) j.1 < 0)
    (hbou : ∀ i, v i ≠ v (i + 1) → ∃ j ∈ J, ip (p (i + 1)) j.1 = j.2 ∧ ip (E i) j.1 = 0 ∧
      (∀ j' ∈ J, j' ≠ j → ip (p (i + 1)) j'.1 < j'.2) ∧ ∃ c : ℝ, 0 ≤ c ∧ v (i + 1) - v i = (c : ℂ) * j.1) :
    ∃ ε : ℝ, 0 < ε ∧ Clean J d K (fun i => p i + (ε : ℂ) * E (i + K - 1)) v := by
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range K,
      (∀ m : St, ∀ r : ℝ, 0 < r → p (i + 1) + la m - p i = (r : ℂ) * v i →
        0 < r + ε * ip (E (i + K) - E (i + K - 1)) (v i)) ∧
      ∀ j ∈ J, ip (p (i + 1)) j.1 < j.2 → ip (p (i + 1)) j.1 + ε * ip (E i) j.1 < j.2 := by
    rw [Filter.eventually_all_finset]
    intro i _
    refine Filter.Eventually.and ?_ ?_
    · obtain ⟨ρ, hρ, h1⟩ := step_inf (p (i + 1) - p i) (v i) (hu i)
      filter_upwards [ev (-ρ) (-ip (E (i + K) - E (i + K - 1)) (v i)) 0 (by linarith)] with ε hε m r hr hm
      have := h1 m r hr (by rw [← hm]; ring)
      linarith
    · rw [Filter.eventually_all_finset]
      intro j _
      by_cases h : ip (p (i + 1)) j.1 < j.2
      · filter_upwards [ev _ (ip (E i) j.1) _ h] with ε hε _ using hε
      · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
  obtain ⟨ε, hε, hε0⟩ := (key.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  have H := all_per hK (P := fun i => (∀ m : St, ∀ r : ℝ, 0 < r → p (i + 1) + la m - p i = (r : ℂ) * v i →
        0 < r + ε * ip (E (i + K) - E (i + K - 1)) (v i)) ∧
      ∀ j ∈ J, ip (p (i + 1)) j.1 < j.2 → ip (p (i + 1)) j.1 + ε * ip (E i) j.1 < j.2) (by
    intro i h
    have e1 : i + K + 1 = (i + 1) + K := by omega
    have e2 : i + K + K - 1 = (i + K - 1) + K := by omega
    show (∀ m : St, ∀ r : ℝ, 0 < r → p (i + K + 1) + la m - p (i + K) = (r : ℂ) * v (i + K) →
        0 < r + ε * ip (E (i + K + K) - E (i + K + K - 1)) (v (i + K))) ∧
      ∀ j ∈ J, ip (p (i + K + 1)) j.1 < j.2 → ip (p (i + K + 1)) j.1 + ε * ip (E (i + K)) j.1 < j.2
    rw [e2, e1, hp, hp, hv, hE (i + K), hE (i + K - 1), hE i]
    rw [hE i] at h
    exact h) (fun i hi => hε i (Finset.mem_range.2 hi))
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℂ, ∀ i, q i = p i + (ε : ℂ) * E (i + K - 1) := ⟨_, fun _ => rfl⟩
  have hp1 : ∀ i, q (i + 1) = p (i + 1) + (ε : ℂ) * E i := by
    intro i
    have e : i + 1 + K - 1 = i + K := by omega
    rw [hq, e, hE]
  have hpK : ∀ i, q (i + K) = q i := by
    intro i
    have e2 : i + K + K - 1 = (i + K - 1) + K := by omega
    rw [hq (i + K), hq i, e2, hE, hp]
  have hqq : (fun i => p i + (ε : ℂ) * E (i + K - 1)) = q := funext fun i => (hq i).symm
  have hle : ∀ i, ∀ j ∈ J, ip (p (i + 1) + (ε : ℂ) * E i) j.1 ≤ j.2 := by
    intro i j hj
    rw [ip_add]
    rcases (hin i j hj).lt_or_eq with h | h
    · exact ((H i).2 j hj h).le
    · by_cases hvi : v i = v (i + 1)
      · have := hstr i hvi j hj h
        nlinarith
      · obtain ⟨j', hj', h1, h2, h3, -⟩ := hbou i hvi
        by_cases hjj : j = j'
        · subst hjj; rw [h1, h2]; simp
        · exact absurd h (h3 j hj hjj).ne
  refine ⟨ε, hε0, ?_⟩
  rw [hqq]
  refine ⟨⟨?_, hu, ?_, ?_, hpK, hv⟩, ?_, ?_⟩
  · intro i j hj
    rw [← hpK i]
    obtain ⟨l, hl⟩ : ∃ l, i + K = l + 1 := ⟨i + K - 1, by omega⟩
    rw [hl, hp1]
    exact hle l j hj
  · intro i
    obtain ⟨r, hr, h1⟩ := hs i
    refine ⟨_, (H i).1 (d i) r hr h1, ?_⟩
    rw [hp1, hq i]
    obtain ⟨t, ht⟩ := hEs (i + K - 1)
    have e : i + K - 1 + 1 = i + K := by omega
    rw [e, hv] at ht
    have ht2 : ip (E (i + K) - E (i + K - 1)) (v i) = t := by
      rw [ht, ip_smul', ip_self (hu i), mul_one]
    rw [ht2]
    rw [hE] at ht
    push_cast
    linear_combination h1 + (ε : ℂ) * ht
  · intro i y hy
    rw [hp1]
    by_cases hvi : v i = v (i + 1)
    · rw [hvi]; simp [ip]
    · obtain ⟨j, hj, h1, h2, -, c, hc, h4⟩ := hbou i hvi
      have e : v i - v (i + 1) = ((-c : ℝ) : ℂ) * j.1 := by
        push_cast; linear_combination -h4
      have h5 : ip (v i - v (i + 1)) (y - (p (i + 1) + (ε : ℂ) * E i)) =
          c * (ip (p (i + 1)) j.1 + ε * ip (E i) j.1 - ip y j.1) := by
        rw [e]; simp [ip]; ring
      rw [h5, h1, h2]
      have := hy j hj
      apply mul_nonneg hc
      linarith
  · intro i hvi j hj
    rw [hp1, ip_add]
    rcases (hin i j hj).lt_or_eq with h | h
    · exact (H i).2 j hj h
    · have := hstr i hvi j hj h
      nlinarith
  · intro i hvi
    obtain ⟨j, hj, h1, h2, h3, -⟩ := hbou i hvi
    refine ⟨j, hj, ?_, fun j' hj' hne => ?_⟩
    · rw [hp1, ip_add, h1, h2]; simp
    · rw [hp1, ip_add]
      exact (H i).2 j' hj' (h3 j' hj' hne)

/-- the same with an additional slide along the path at the straight visits -/
lemma shift {J : Finset Side} {d : ℕ → St} {K : ℕ} (hK : 0 < K) {p v B : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1)
    (hs : ∀ i, ∃ r : ℝ, 0 < r ∧ p (i + 1) + la (d i) - p i = (r : ℂ) * v i)
    (hp : ∀ i, p (i + K) = p i) (hv : ∀ i, v (i + K) = v i) (hB : ∀ i, B (i + K) = B i)
    (hBs : ∀ i, ∃ t : ℝ, B (i + 1) - B i = (t : ℂ) * v (i + 1))
    (hin : ∀ i, ∀ j ∈ J, ip (p (i + 1)) j.1 ≤ j.2)
    (hstr : ∀ i, v i = v (i + 1) → ∃ a : ℝ, ∀ j ∈ J, ip (p (i + 1)) j.1 = j.2 → ip (B i + (a : ℂ) * v i) j.1 < 0)
    (hbou : ∀ i, v i ≠ v (i + 1) → ∃ j ∈ J, ip (p (i + 1)) j.1 = j.2 ∧ ip (B i) j.1 = 0 ∧
      (∀ j' ∈ J, j' ≠ j → ip (p (i + 1)) j'.1 < j'.2) ∧ ∃ c : ℝ, 0 ≤ c ∧ v (i + 1) - v i = (c : ℂ) * j.1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ a : ℕ → ℝ, (∀ i, v i ≠ v (i + 1) → a i = 0) ∧
      Clean J d K (fun i => p i + (ε : ℂ) * (B (i + K - 1) + (a (i + K - 1) : ℂ) * v (i + K - 1))) v := by
  have h1 : ∀ i, ∃ a : ℝ, (v i ≠ v (i + 1) → a = 0) ∧
      (v i = v (i + 1) → ∀ j ∈ J, ip (p (i + 1)) j.1 = j.2 → ip (B i + (a : ℂ) * v i) j.1 < 0) := by
    intro i
    by_cases h : v i = v (i + 1)
    · obtain ⟨a, ha⟩ := hstr i h
      exact ⟨a, fun h' => absurd h h', fun _ => ha⟩
    · exact ⟨0, fun _ => rfl, fun h' => absurd h' h⟩
  choose a0 ha0 ha1 using h1
  have m1 : ∀ i, v (i % K) = v i := fun i => Function.Periodic.map_mod_nat hv i
  have m2 : ∀ i, v (i % K + 1) = v (i + 1) := fun i =>
    Function.Periodic.map_mod_nat (f := fun i => v (i + 1)) (fun i => by
      show v (i + K + 1) = v (i + 1)
      rw [show i + K + 1 = i + 1 + K by omega, hv]) i
  have m3 : ∀ i, p (i % K + 1) = p (i + 1) := fun i =>
    Function.Periodic.map_mod_nat (f := fun i => p (i + 1)) (fun i => by
      show p (i + K + 1) = p (i + 1)
      rw [show i + K + 1 = i + 1 + K by omega, hp]) i
  have m4 : ∀ i, B (i % K) = B i := fun i => Function.Periodic.map_mod_nat hB i
  have hz : ∀ i, v i ≠ v (i + 1) → a0 (i % K) = 0 := fun i h => ha0 (i % K) (by rw [m1, m2]; exact h)
  obtain ⟨ε, hε, h2⟩ := shift0 (J := J) (d := d) hK (E := fun i => B i + (a0 (i % K) : ℂ) * v i) hu hs hp hv
    (fun i => by simp only [hB, hv, Nat.add_mod_right])
    (fun i => by
      obtain ⟨t, ht⟩ := hBs i
      by_cases h : v i = v (i + 1)
      · refine ⟨t + a0 ((i + 1) % K) - a0 (i % K), ?_⟩
        rw [h]; push_cast; linear_combination ht
      · refine ⟨t + a0 ((i + 1) % K), ?_⟩
        rw [hz i h]; push_cast; linear_combination ht)
    hin
    (fun i h j hj hj1 => by
      have := ha1 (i % K) (by rw [m1, m2]; exact h) j hj (by rw [m3]; exact hj1)
      rwa [m1, m4] at this)
    (fun i h => by
      obtain ⟨j, hj, h1, h2, h3⟩ := hbou i h
      refine ⟨j, hj, h1, ?_, h3⟩
      rw [ip_add, h2, hz i h]; simp)
  exact ⟨ε, hε, fun i => a0 (i % K), hz, h2⟩

/-- sign of the transported left normal -/
noncomputable def sg (v : ℕ → ℂ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => if v i = v (i + 1) then sg v i else - sg v i

/-- transported left normal -/
noncomputable def nu (v : ℕ → ℂ) (i : ℕ) : ℂ := (sg v i : ℂ) * (Complex.I * v i)

/-- parallel shift of the path to the transported left side -/
noncomputable def E0 (v : ℕ → ℂ) (i : ℕ) : ℂ :=
  nu v i + ((-(ip (nu v i) (v (i + 1) - v i) / ip (v i) (v (i + 1) - v i)) : ℝ) : ℂ) * v i

lemma sg_or (v : ℕ → ℂ) (i : ℕ) : sg v i = 1 ∨ sg v i = -1 := by
  induction i with
  | zero => left; rfl
  | succ i ih =>
    by_cases h : v i = v (i + 1)
    · simpa [sg, h] using ih
    · rcases ih with h1 | h1 <;> simp [sg, h, h1]

lemma sg_sq (v : ℕ → ℂ) (i : ℕ) : sg v i ^ 2 = 1 := by
  rcases sg_or v i with h | h <;> rw [h] <;> norm_num

lemma sg_card (v : ℕ → ℂ) (n : ℕ) :
    sg v n = (-1) ^ ((Finset.range n).filter fun i => v i ≠ v (i + 1)).card := by
  induction n with
  | zero => simp [sg]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : v n = v (n + 1)
    · rw [if_neg (not_not.2 h), ← ih]; simp [sg, h]
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), pow_succ, ← ih]; simp [sg, h]

lemma sg_add {v : ℕ → ℂ} {k : ℕ} (hv : ∀ i, v (i + k) = v i) (i : ℕ) : sg v (i + k) = sg v i * sg v k := by
  induction i with
  | zero => simp [sg]
  | succ i ih =>
    have e : i + 1 + k = i + k + 1 := by omega
    have h1 : sg v (i + k + 1) = if v (i + k) = v (i + k + 1) then sg v (i + k) else - sg v (i + k) := rfl
    have h2 : sg v (i + 1) = if v i = v (i + 1) then sg v i else - sg v i := rfl
    rw [e, h1, h2, ← e, hv, hv, ih]
    split_ifs <;> ring

lemma nu_same {v : ℕ → ℂ} {i : ℕ} (h : v i = v (i + 1)) : nu v (i + 1) = nu v i := by
  simp only [nu, sg, if_pos h]; rw [← h]

lemma nu_ne {v : ℕ → ℂ} {i : ℕ} (h : v i ≠ v (i + 1)) :
    nu v (i + 1) = ((-sg v i : ℝ) : ℂ) * (Complex.I * v (i + 1)) := by
  simp only [nu, sg, if_neg h]

lemma ip_nu_nu {v : ℕ → ℂ} {i : ℕ} (hu : ‖v i‖ = 1) : ip (nu v i) (nu v i) = 1 := by
  have h1 := nsq hu
  have h2 := sg_sq v i
  simp only [nu, ip, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (v i).re ^ 2 * h2 + (v i).im ^ 2 * h2 + h1

lemma ip_v_nu (v : ℕ → ℂ) (i : ℕ) : ip (v i) (nu v i) = 0 := by
  rw [nu, ip_smul, ip_I, mul_zero]

lemma ip_v_w {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a ≠ b) : ip a (b - a) < 0 := by
  have h1 := nsq ha
  have h2 := nsq hb
  have h3 : 0 < (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
    by_contra h4
    push Not at h4
    apply h
    apply Complex.ext
    · nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]
    · nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]
  simp only [ip, Complex.sub_re, Complex.sub_im]
  nlinarith

lemma E0_same {v : ℕ → ℂ} {i : ℕ} (h : v i = v (i + 1)) : E0 v i = nu v i := by
  simp [E0, ← h, ip]

lemma E0_w {v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) (i : ℕ) : ip (E0 v i) (v (i + 1) - v i) = 0 := by
  by_cases h : v i = v (i + 1)
  · rw [← h]; simp [ip]
  · have h1 := ip_v_w (hu i) (hu (i + 1)) h
    rw [E0, ip_add]
    field_simp [h1.ne]
    ring

lemma E0_nu {v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) (i : ℕ) : ip (E0 v i) (nu v i) = 1 := by
  rw [E0, ip_add, ip_nu_nu (hu i), ip_v_nu]; ring

lemma perp_sum {e a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a ≠ b) (he : ip e (b - a) = 0) :
    ip e (Complex.I * a) = - ip e (Complex.I * b) := by
  have h1 := nsq ha
  have h2 := nsq hb
  simp only [ip, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at *
  have h3 : (b.re - a.re) * (-e.re * (a.im + b.im) + e.im * (a.re + b.re)) = 0 := by
    linear_combination (-(a.im + b.im)) * he + e.im * (h2 - h1)
  have h4 : (b.im - a.im) * (-e.re * (a.im + b.im) + e.im * (a.re + b.re)) = 0 := by
    linear_combination (a.re + b.re) * he - e.re * (h2 - h1)
  rcases mul_eq_zero.1 h3 with h5 | h5
  · rcases mul_eq_zero.1 h4 with h6 | h6
    · exact absurd (Complex.ext (by linarith) (by linarith)) h
    · linarith
  · linarith

lemma E0_nu' {v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) (i : ℕ) : ip (E0 v i) (nu v (i + 1)) = 1 := by
  by_cases h : v i = v (i + 1)
  · rw [nu_same h, E0_nu hu]
  · have h1 := E0_nu hu i
    have h2 := perp_sum (hu i) (hu (i + 1)) h (E0_w hu i)
    rw [nu, ip_smul, h2] at h1
    rw [nu_ne h, ip_smul]; linarith

lemma E0_step {v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) (i : ℕ) :
    ∃ t : ℝ, E0 v (i + 1) - E0 v i = (t : ℂ) * v (i + 1) := by
  refine ⟨_, par (hu (i + 1)) ?_⟩
  have h1 : ip (E0 v (i + 1) - E0 v i) (nu v (i + 1)) = 0 := by
    rw [ip_sub, E0_nu hu, E0_nu' hu, sub_self]
  rw [nu, ip_smul] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have := sg_sq v (i + 1); rw [h2] at this; norm_num at this
  · exact h2

lemma E0_per {v : ℕ → ℂ} {K : ℕ} (hv : ∀ i, v (i + K) = v i) (hK : sg v K = 1) (i : ℕ) :
    E0 v (i + K) = E0 v i := by
  have h1 : nu v (i + K) = nu v i := by rw [nu, nu, sg_add hv, hK, hv, mul_one]
  rw [E0, E0, h1, show i + K + 1 = i + 1 + K by omega, hv, hv]

/-- in a polygon the force at an inner point of a side is normal to the side -/
lemma force_side {J : Finset Side} (hJ : ∀ j ∈ J, ‖j.1‖ = 1) {z f : ℂ} {j : Side} (hj : j ∈ J)
    (h1 : ip z j.1 = j.2) (h2 : ∀ j' ∈ J, j' ≠ j → ip z j'.1 < j'.2)
    (hf : ∀ y ∈ poly J, 0 ≤ ip f (y - z)) : ∃ c : ℝ, 0 ≤ c ∧ -f = (c : ℂ) * j.1 := by
  have key : ∀ w : ℂ, ip w j.1 ≤ 0 → 0 ≤ ip f w := by
    intro w hw
    have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j' ∈ J, ip z j'.1 + ε * ip w j'.1 ≤ j'.2 := by
      rw [Filter.eventually_all_finset]
      intro j' hj'
      by_cases h : j' = j
      · subst h
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε : 0 < ε := hε
        rw [h1]; nlinarith
      · filter_upwards [ev _ (ip w j'.1) _ (h2 j' hj' h)] with ε hε using hε.le
    obtain ⟨ε, h4, hε⟩ := (h3.and self_mem_nhdsWithin).exists
    have hε : 0 < ε := hε
    have h5 := hf (z + (ε : ℂ) * w) (fun j' hj' => by rw [ip_add]; exact h4 j' hj')
    rw [add_sub_cancel_left, ip_smul] at h5
    exact nonneg_of_mul_nonneg_right h5 hε
  have hn := hJ j hj
  have h3 := key (Complex.I * j.1) (by simp [ip]; linarith)
  have h4 := key (-(Complex.I * j.1)) (by simp [ip]; linarith)
  have h5 := key (-j.1) (by have := ip_self hn; simp only [ip, Complex.neg_re, Complex.neg_im] at *; linarith)
  refine ⟨ip (-f) j.1, ?_, par hn ?_⟩
  · simp only [ip, Complex.neg_re, Complex.neg_im] at *; linarith
  · simp only [ip, Complex.neg_re, Complex.neg_im] at *; linarith

/-- the outer unit normal is unique -/
lemma uniq_normal {J : Finset Side} {G : Set ℂ} (hG : Smooth J G) {z n m : ℂ} (hz : z ∈ G) (hn : ‖n‖ = 1)
    (hm : ‖m‖ = 1) (h1 : ∀ y ∈ G, ip y n ≤ ip z n) (h2 : ∀ y ∈ G, ip y m ≤ ip z m) : n = m := by
  obtain ⟨τ, hτ, hb⟩ := hG.ball
  obtain ⟨c, hc, hb⟩ := hb z hz
  have key : ∀ n : ℂ, ‖n‖ = 1 → (∀ y ∈ G, ip y n ≤ ip z n) → z - c = (τ : ℂ) * n := by
    intro n hn h1
    have h3 := h1 (c + (τ : ℂ) * n) (hb (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hn, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hτ, mul_one]))
    have h4 := nsq hn
    rw [ip_add, ip_self hn] at h3
    have h5 : (z - c).re ^ 2 + (z - c).im ^ 2 ≤ τ ^ 2 := by
      have h6 := Complex.sq_norm (z - c)
      rw [Complex.normSq_apply] at h6
      nlinarith [norm_nonneg (z - c)]
    simp only [ip, Complex.sub_re, Complex.sub_im] at h3 h5
    have h7 : (z.re - c.re - τ * n.re) ^ 2 + (z.im - c.im - τ * n.im) ^ 2 ≤ 0 := by nlinarith
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [sq_nonneg (z.re - c.re - τ * n.re), sq_nonneg (z.im - c.im - τ * n.im)]
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [sq_nonneg (z.re - c.re - τ * n.re), sq_nonneg (z.im - c.im - τ * n.im)]
  have h3 := (key n hn h1).symm.trans (key m hm h2)
  exact mul_left_cancel₀ (by exact_mod_cast hτ.ne') h3

/-- two half planes containing G that touch G at the same point are equal -/
lemma act_uniq {J : Finset Side} {G : Set ℂ} (hG : Smooth J G) {z : ℂ} (hz : z ∈ G) {j j' : Side} (hj : ‖j.1‖ = 1)
    (hj' : ‖j'.1‖ = 1) (h1 : ∀ y ∈ G, ip y j.1 ≤ j.2) (h2 : ∀ y ∈ G, ip y j'.1 ≤ j'.2) (h3 : ip z j.1 = j.2)
    (h4 : ip z j'.1 = j'.2) : j = j' := by
  have h5 := uniq_normal hG hz hj hj' (fun y hy => by rw [h3]; exact h1 y hy) (fun y hy => by rw [h4]; exact h2 y hy)
  exact Prod.ext h5 (by rw [← h3, ← h4, h5])

lemma nrm_facts {v : ℕ → ℂ} {i : ℕ} (h : v i ≠ v (i + 1)) : ‖nrm v i‖ = 1 ∧ 0 < ‖v (i + 1) - v i‖ ∧
    v (i + 1) - v i = ((‖v (i + 1) - v i‖ : ℝ) : ℂ) * nrm v i := by
  have h1 : 0 < ‖v (i + 1) - v i‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h))
  refine ⟨?_, h1, ?_⟩
  · rw [nrm, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h1.ne']
  · rw [nrm, mul_inv_cancel_left₀ (by exact_mod_cast h1.ne')]

lemma nrm_max {G : Set ℂ} {d : ℕ → St} {k : ℕ} {p v : ℕ → ℂ} (h : CP G d k p v) {i : ℕ} (hi : v i ≠ v (i + 1)) :
    ∀ y ∈ G, ip y (nrm v i) ≤ ip (p (i + 1)) (nrm v i) := by
  intro y hy
  obtain ⟨-, h1, h2⟩ := nrm_facts hi
  have h3 := h.force i y hy
  have e : v i - v (i + 1) = ((-‖v (i + 1) - v i‖ : ℝ) : ℂ) * nrm v i := by
    push_cast; linear_combination -h2
  rw [e, ip_smul'] at h3
  have h4 : ip (nrm v i) (y - p (i + 1)) = ip y (nrm v i) - ip (p (i + 1)) (nrm v i) := by
    simp [ip]; ring
  rw [h4] at h3
  by_contra h5
  push Not at h5
  nlinarith

lemma refl_v {a b n : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hn : ‖n‖ = 1) {L : ℝ} (hL : 0 < L)
    (h : b - a = (L : ℂ) * n) : ip a n < 0 ∧ L = -2 * ip a n := by
  have h1 := nsq ha
  have h2 := nsq hb
  have h3 := nsq hn
  have e1 := congrArg Complex.re h
  have e2 := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at e1 e2
  have e1' : b.re = a.re + L * n.re := by linarith
  have e2' : b.im = a.im + L * n.im := by linarith
  rw [e1', e2'] at h2
  have h4 : L * (L + 2 * ip a n) = 0 := by
    simp only [ip]; linear_combination h2 - h1 - L ^ 2 * h3
  rcases mul_eq_zero.1 h4 with h5 | h5
  · linarith
  · constructor <;> linarith

lemma nu_refl {v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) {i : ℕ} (h : v i ≠ v (i + 1)) {n : ℂ} (hn : ‖n‖ = 1) {L : ℝ}
    (hL : 0 < L) (hvn : v (i + 1) - v i = (L : ℂ) * n) :
    nu v (i + 1) = nu v i + ((-2 * ip (nu v i) n : ℝ) : ℂ) * n ∧ nu v (i + 1) = -n ^ 2 * conj (nu v i) := by
  obtain ⟨-, h2⟩ := refl_v (hu i) (hu (i + 1)) hn hL hvn
  have h3 := nsq hn
  have e : v (i + 1) = v i + (L : ℂ) * n := by linear_combination hvn
  rw [nu_ne h, e, h2]
  simp only [nu, ip]
  constructor
  · apply Complex.ext
    · simp
      linear_combination (-2 * sg v i * (v i).im) * h3
    · simp
      linear_combination (2 * sg v i * (v i).re) * h3
  · apply Complex.ext
    · simp [pow_two]
      linear_combination (-sg v i * (v i).im) * h3
    · simp [pow_two]
      linear_combination (sg v i * (v i).re) * h3

/-- the invariant of the key lemma -/
lemma inv {N : Set ℂ} {H : Set ℝ} {M : Subfield ℂ} (hA : Alg N H M) {J : Finset Side} (hN : ∀ j ∈ J, j.1 ∈ N ∧ j.2 ∈ H)
    {d : ℕ → St} {p v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1)
    (hs : ∀ i, ∃ r : ℝ, 0 < r ∧ p (i + 1) + la (d i) - p i = (r : ℂ) * v i)
    (hb : ∀ i, v i ≠ v (i + 1) → ∃ j ∈ J, ip (p (i + 1)) j.1 = j.2 ∧ ∃ L : ℝ, 0 < L ∧ v (i + 1) - v i = (L : ℂ) * j.1)
    (Φ : ℝ →+ ℚ) (h1 : ∀ n ∈ N, ∀ b ∈ H, n ≠ 1 → n ≠ -1 → Φ (n.re * b) = 0) (h2 : ∀ n ∈ N, ∀ m : St, Φ (ip (la m) n) = 0)
    {i : ℕ} {q : ℚ} (h3 : nu v i ∈ N) (h4 : Φ (ip (p (i + 1)) (nu v i)) = q) :
    ∀ l, i ≤ l → nu v l ∈ N ∧ Φ (ip (p (l + 1)) (nu v l)) = q := by
  have hneg : ∀ n ∈ N, -n ∈ N := by
    intro n hn
    have := hA.mul _ hA.I _ (hA.mul _ hA.I _ hn)
    rwa [← mul_assoc, Complex.I_mul_I, neg_one_mul] at this
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact ⟨h3, h4⟩
  | succ l hl ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hstep : nu v (l + 1) ∈ N → Φ (ip (p (l + 1)) (nu v (l + 1))) = q →
        nu v (l + 1) ∈ N ∧ Φ (ip (p (l + 1 + 1)) (nu v (l + 1))) = q := by
      intro h5 h6
      refine ⟨h5, ?_⟩
      obtain ⟨r, -, hr⟩ := hs (l + 1)
      have e : p (l + 1 + 1) = p (l + 1) + (r : ℂ) * v (l + 1) - la (d (l + 1)) := by linear_combination hr
      rw [e, ip_sub, ip_add, ip_v_nu, mul_zero, add_zero, map_sub, h2 _ h5, h6, sub_zero]
    by_cases h : v l = v (l + 1)
    · rw [nu_same h] at hstep ⊢
      exact hstep ih1 ih2
    · obtain ⟨j, hj, h5, L, hL, h6⟩ := hb l h
      have hj1 := hA.unit _ (hN j hj).1
      obtain ⟨h7, h8⟩ := nu_refl hu h hj1 hL h6
      obtain ⟨h9, -⟩ := refl_v (hu l) (hu (l + 1)) hj1 hL h6
      apply hstep
      · rw [h8, neg_mul, pow_two]
        exact hneg _ (hA.mul _ (hA.mul _ (hN j hj).1 _ (hN j hj).1) _ (hA.conjN _ ih1))
      · have e1 : ip (p (l + 1)) (nu v (l + 1)) = ip (p (l + 1)) (nu v l) -
            ((nu v l * conj j.1).re * j.2 + (nu v l * conj j.1).re * j.2) := by
          rw [h7, ← h5]; simp [ip]; ring
        have hjj : j.1 * conj j.1 = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hj1]; simp
        have e2 : ∀ s : ℂ, nu v l * conj j.1 = s → nu v l = s * j.1 := by
          intro s hs
          rw [← hs]; linear_combination (-nu v l) * hjj
        have e3 := ip_v_nu v l
        have e4 : Φ ((nu v l * conj j.1).re * j.2) = 0 := by
          apply h1 _ (hA.mul _ ih1 _ (hA.conjN _ (hN j hj).1)) _ (hN j hj).2
          · intro h10
            rw [e2 1 h10, one_mul] at e3
            linarith
          · intro h10
            rw [e2 (-1) h10] at e3
            simp only [ip, neg_mul, one_mul, Complex.neg_re, Complex.neg_im] at e3 h9
            linarith
        rw [e1, map_sub, map_add, e4, ih2]; simp

/-- all grazes are on the same transported side -/
lemma sign {N : Set ℂ} {H : Set ℝ} {M : Subfield ℂ} (hA : Alg N H M) {J : Finset Side} (hN : ∀ j ∈ J, j.1 ∈ N ∧ j.2 ∈ H)
    {d : ℕ → St} {p v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1)
    (hs : ∀ i, ∃ r : ℝ, 0 < r ∧ p (i + 1) + la (d i) - p i = (r : ℂ) * v i)
    (hb : ∀ i, v i ≠ v (i + 1) → ∃ j ∈ J, ip (p (i + 1)) j.1 = j.2 ∧ ∃ L : ℝ, 0 < L ∧ v (i + 1) - v i = (L : ℂ) * j.1) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ i, ∀ j ∈ J, ip (p (i + 1)) j.1 = j.2 → ip (v i) j.1 = 0 → j.1 = (σ : ℂ) * nu v i := by
  have hneg : ∀ n ∈ N, -n ∈ N := by
    intro n hn
    have := hA.mul _ hA.I _ (hA.mul _ hA.I _ hn)
    rwa [← mul_assoc, Complex.I_mul_I, neg_one_mul] at this
  have h1 : ∀ i, ∀ j ∈ J, ip (v i) j.1 = 0 → j.1 = nu v i ∨ j.1 = - nu v i := by
    intro i j hj h
    have h2 := nsq (hA.unit _ (hN j hj).1)
    have h3 := nsq (hu i)
    have h4 : j.1 = ((ip j.1 (Complex.I * v i) : ℝ) : ℂ) * (Complex.I * v i) := by
      apply par
      · rw [norm_mul, hu i, Complex.norm_I, one_mul]
      · simp only [ip, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h ⊢
        linarith
    set t := ip j.1 (Complex.I * v i) with ht
    have h5 : t ^ 2 = 1 := by
      have e1 := congrArg Complex.re h4
      have e2 := congrArg Complex.im h4
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at e1 e2
      rw [e1, e2] at h2
      linear_combination h2 - t ^ 2 * h3
    rcases sq_eq_one_iff.1 h5 with h6 | h6 <;> rcases sg_or v i with h7 | h7 <;>
      rw [h4, nu, h6, h7] <;> simp
  have h2 : ∀ i l, i ≤ l → ∀ a ∈ J, ∀ b ∈ J, ip (p (i + 1)) a.1 = a.2 → ip (p (l + 1)) b.1 = b.2 →
      (a.1 = nu v i → b.1 = - nu v l → False) ∧ (a.1 = - nu v i → b.1 = nu v l → False) := by
    intro i l hil a ha b hb' ha1 hb1
    obtain ⟨Φ, f1, f2, f3, f4⟩ := hA.key a.2 (hN a ha).2
    have hΦ : Φ b.2 = 1 ∨ Φ b.2 = 0 := by
      by_cases h : b.2 = a.2
      · left; rw [h, f1]
      · right; exact f2 _ (hN b hb').2 h
    have ineg : ∀ x y : ℂ, ip x (-y) = - ip x y := by intro x y; simp [ip]; ring
    constructor
    · intro ha2 hb2
      have h5 := (inv hA hN hu hs hb Φ f3 f4 (i := i) (q := 1) (by rw [← ha2]; exact (hN a ha).1)
        (by rw [← ha2, ha1, f1]) l hil).2
      rw [hb2, ineg] at hb1
      rw [← hb1, map_neg, h5] at hΦ
      norm_num at hΦ
    · intro ha2 hb2
      have ha3 : nu v i = - a.1 := by rw [ha2, neg_neg]
      have h5 := (inv hA hN hu hs hb Φ f3 f4 (i := i) (q := -1) (by rw [ha3]; exact hneg _ (hN a ha).1)
        (by rw [ha3, ineg, ha1, map_neg, f1]) l hil).2
      rw [hb2] at hb1
      rw [← hb1, h5] at hΦ
      norm_num at hΦ
  by_cases h3 : ∃ i, ∃ a ∈ J, ip (p (i + 1)) a.1 = a.2 ∧ a.1 = - nu v i
  · obtain ⟨i, a, ha, h4, h5⟩ := h3
    refine ⟨-1, by norm_num, fun l b hb' h6 h7 => ?_⟩
    rcases h1 l b hb' h7 with h8 | h8
    · exfalso
      rcases le_total i l with h9 | h9
      · exact (h2 i l h9 a ha b hb' h4 h6).2 h5 h8
      · exact (h2 l i h9 b hb' a ha h6 h4).1 h8 h5
    · rw [h8]; simp
  · refine ⟨1, by norm_num, fun l b hb' h6 h7 => ?_⟩
    rcases h1 l b hb' h7 with h8 | h8
    · rw [h8]; simp
    · exact absurd ⟨l, b, hb', h6, h8⟩ h3

end CaseA

open CaseA in
theorem shift_clean {J : Finset Side} (hJ : ∀ j ∈ J, ‖j.1‖ = 1) {d : ℕ → St} {k : ℕ} {p v : ℕ → ℂ} (hk : 0 < k)
    (h : Clean J d k p v) (hev : Even ((Finset.range k).filter fun i => v i ≠ v (i + 1)).card) :
    ∃ p', Clean J d k p' v ∧ ip (p' 0 - p 0) (Complex.I * v 0) ≠ 0 := by
  have hu := h.cp.unit
  have hsg : sg v k = 1 := by rw [sg_card, hev.neg_one_pow]
  obtain ⟨ε, hε, a, ha, h1⟩ := shift (J := J) (d := d) hk (B := E0 v) hu h.cp.step h.cp.perp h.cp.perv
    (E0_per h.cp.perv hsg) (E0_step hu) (fun i j hj => h.cp.mem (i + 1) j hj)
    (fun i hi => ⟨0, fun j hj hj1 => absurd hj1 (h.pass i hi j hj).ne⟩)
    (fun i hi => by
      obtain ⟨j, hj, h1, h2⟩ := h.bounce i hi
      obtain ⟨c, hc, h3⟩ := force_side hJ hj h1 h2 (h.cp.force i)
      rw [neg_sub] at h3
      refine ⟨j, hj, h1, ?_, h2, c, hc, h3⟩
      have h4 := E0_w hu i
      rw [h3, ip_smul] at h4
      rcases mul_eq_zero.1 h4 with h5 | h5
      · rw [h5] at h3
        exact absurd (sub_eq_zero.1 (by rw [h3]; simp)).symm hi
      · exact h5)
  refine ⟨_, h1, ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have e0 : v (l + 1) = v 0 := by have := h.cp.perv 0; rwa [zero_add] at this
  have e1 : nu v (l + 1) = Complex.I * v 0 := by rw [nu, hsg, e0]; simp
  have e2 : ip (E0 v l) (Complex.I * v 0) = 1 := by rw [← e1]; exact E0_nu' hu l
  have e3 : a l * ip (v l) (Complex.I * v 0) = 0 := by
    by_cases h2 : v l = v (l + 1)
    · rw [h2, e0, ip_I, mul_zero]
    · rw [ha l h2, zero_mul]
  have e4 : 0 + (l + 1) - 1 = l := by omega
  simp only [e4, add_sub_cancel_left]
  rw [ip_smul', ip_add, e2, e3]
  simpa using hε.ne'

open CaseA in
theorem case_A {N H M} (hA : Alg N H M) {J : Finset Side} (hJ : GoodJ J) (hN : ∀ j ∈ J, j.1 ∈ N ∧ j.2 ∈ H)
    {d : ℕ → St} {k : ℕ} (hd : Word d k) {c : ℝ} {G : Set ℂ} (hG : Bod J c G) {p v : ℕ → ℂ} (h : CP G d k p v)
    (hno : ∀ i, ¬ New J p v i) :
    ∃ p' v', Clean J d (2 * k) p' v' ∧ Even ((Finset.range (2 * k)).filter fun i => v' i ≠ v' (i + 1)).card := by
  obtain ⟨hS, -⟩ := hG
  have hu := h.unit
  have hin : ∀ i, ∀ j ∈ J, ip (p (i + 1)) j.1 ≤ j.2 := fun i j hj => hS.sub (h.mem _) j hj
  have huniq : ∀ i, ∀ j ∈ J, ∀ j' ∈ J, ip (p (i + 1)) j.1 = j.2 → ip (p (i + 1)) j'.1 = j'.2 → j = j' :=
    fun i j hj j' hj' h1 h2 => act_uniq hS (h.mem (i + 1)) (hJ.unit j hj) (hJ.unit j' hj')
      (fun y hy => hS.sub hy j hj) (fun y hy => hS.sub hy j' hj') h1 h2
  have hb : ∀ i, v i ≠ v (i + 1) → ∃ j ∈ J, ip (p (i + 1)) j.1 = j.2 ∧ ∃ L : ℝ, 0 < L ∧ v (i + 1) - v i = (L : ℂ) * j.1 := by
    intro i hi
    have h1 := hno i
    simp only [New, not_and, not_forall, not_lt] at h1
    obtain ⟨j, hj, h2⟩ := h1 hi
    have h3 := le_antisymm (hin i j hj) h2
    obtain ⟨h4, h5, h6⟩ := nrm_facts hi
    have h7 := uniq_normal hS (h.mem (i + 1)) (hJ.unit j hj) h4 (fun y hy => by rw [h3]; exact hS.sub hy j hj)
      (nrm_max h hi)
    exact ⟨j, hj, h3, _, h5, by rw [h7]; exact h6⟩
  obtain ⟨σ, hσ, hg⟩ := sign hA hN hu h.step hb
  have hv2 : ∀ i, v (i + 2 * k) = v i := by
    intro i; rw [show i + 2 * k = i + k + k by omega, h.perv, h.perv]
  have hp2 : ∀ i, p (i + 2 * k) = p i := by
    intro i; rw [show i + 2 * k = i + k + k by omega, h.perp, h.perp]
  have hsg : sg v (2 * k) = 1 := by
    rw [two_mul, sg_add h.perv, ← pow_two, sg_sq]
  have hk := hd.pos
  obtain ⟨ε, -, a, -, h1⟩ := shift (J := J) (d := d) (K := 2 * k) (by omega) (B := fun i => ((-σ : ℝ) : ℂ) * E0 v i)
    hu h.step hp2 hv2 (fun i => by simp only [E0_per hv2 hsg])
    (fun i => by
      obtain ⟨t, ht⟩ := E0_step hu i
      exact ⟨-σ * t, by push_cast; linear_combination (-(σ : ℂ)) * ht⟩)
    hin
    (fun i hi => by
      by_cases h1 : ∃ j ∈ J, ip (p (i + 1)) j.1 = j.2
      · obtain ⟨j, hj, h2⟩ := h1
        by_cases h3 : ip (v i) j.1 = 0
        · refine ⟨0, fun j' hj' h4 => ?_⟩
          rw [← huniq i j hj j' hj' h2 h4, ip_add, zero_mul, add_zero, ip_smul', E0_same hi, hg i j hj h2 h3, ip_smul,
            ip_nu_nu (hu i)]
          nlinarith
        · refine ⟨(-1 - ip (((-σ : ℝ) : ℂ) * E0 v i) j.1) / ip (v i) j.1, fun j' hj' h4 => ?_⟩
          rw [← huniq i j hj j' hj' h2 h4, ip_add, div_mul_cancel₀ _ h3]
          linarith
      · exact ⟨0, fun j hj h2 => absurd ⟨j, hj, h2⟩ h1⟩)
    (fun i hi => by
      obtain ⟨j, hj, h2, L, hL, h3⟩ := hb i hi
      refine ⟨j, hj, h2, ?_, fun j' hj' hne => lt_of_le_of_ne (hin i j' hj') fun h4 => hne (huniq i j' hj' j hj h4 h2),
        L, hL.le, h3⟩
      have h4 := E0_w hu i
      rw [h3, ip_smul] at h4
      rw [ip_smul', (mul_eq_zero.1 h4).resolve_left hL.ne', mul_zero])
  refine ⟨_, v, h1, ?_⟩
  rw [sg_card] at hsg
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 hsg

open CaseA in
theorem clean_of_noGraze {J : Finset Side} (hJ : GoodJ J) {d : ℕ → St} {k : ℕ} (hd : Word d k)
    {G : Set ℂ} (hG : Smooth J G) {p v : ℕ → ℂ} (h : CP G d k p v) (hno : ∀ i, ¬ Graze J p v i) :
    ∃ p' : ℕ → ℂ, (∀ i, v i ≠ v (i + 1) → p' (i + 1) = p (i + 1)) ∧
      ∀ J' : Finset Side, (∀ s, s ∈ J' ↔ s ∈ J ∨ ∃ i < k, New J p v i ∧ s = (nrm v i, ip (p (i + 1)) (nrm v i))) →
        Clean J' d k p' v := by
  classical
  have hk := hd.pos
  have hu := h.unit
  obtain ⟨J0, hJ0⟩ : ∃ J0 : Finset Side, ∀ s, s ∈ J0 ↔ s ∈ J ∨ ∃ i < k, New J p v i ∧
      s = (nrm v i, ip (p (i + 1)) (nrm v i)) := by
    refine ⟨J ∪ ((Finset.range k).filter fun i => New J p v i).image fun i => (nrm v i, ip (p (i + 1)) (nrm v i)), fun s => ?_⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (h1 | ⟨i, ⟨h1, h2⟩, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨i, h1, h2, h3.symm⟩
    · rintro (h1 | ⟨i, h1, h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨i, ⟨h1, h2⟩, h3.symm⟩
  have hunit : ∀ j ∈ J0, ‖j.1‖ = 1 := by
    intro j hj
    rcases (hJ0 j).1 hj with h1 | ⟨i, -, h2, rfl⟩
    · exact hJ.unit j h1
    · exact (nrm_facts h2.1).1
  have hhalf : ∀ j ∈ J0, ∀ y ∈ G, ip y j.1 ≤ j.2 := by
    intro j hj y hy
    rcases (hJ0 j).1 hj with h1 | ⟨i, -, h2, rfl⟩
    · exact hG.sub hy j h1
    · exact nrm_max h h2.1 y hy
  have huniq : ∀ i, ∀ j ∈ J0, ∀ j' ∈ J0, ip (p (i + 1)) j.1 = j.2 → ip (p (i + 1)) j'.1 = j'.2 → j = j' :=
    fun i j hj j' hj' h1 h2 => act_uniq hG (h.mem (i + 1)) (hunit j hj) (hunit j' hj') (hhalf j hj) (hhalf j' hj') h1 h2
  have m1 : ∀ i, v (i % k) = v i := fun i => Function.Periodic.map_mod_nat h.perv i
  have m2 : ∀ i, v (i % k + 1) = v (i + 1) := fun i =>
    Function.Periodic.map_mod_nat (f := fun i => v (i + 1)) (fun i => by
      show v (i + k + 1) = v (i + 1)
      rw [show i + k + 1 = i + 1 + k by omega, h.perv]) i
  have m3 : ∀ i, p (i % k + 1) = p (i + 1) := fun i =>
    Function.Periodic.map_mod_nat (f := fun i => p (i + 1)) (fun i => by
      show p (i + k + 1) = p (i + 1)
      rw [show i + k + 1 = i + 1 + k by omega, h.perp]) i
  have hact : ∀ i, v i ≠ v (i + 1) → ∃ j ∈ J0, ip (p (i + 1)) j.1 = j.2 ∧ j.1 = nrm v i := by
    intro i hi
    by_cases h1 : New J p v i
    · refine ⟨(nrm v i, ip (p (i + 1)) (nrm v i)), (hJ0 _).2 (Or.inr ⟨i % k, Nat.mod_lt _ hk, ?_, ?_⟩), rfl, rfl⟩
      · simpa only [New, m1, m2, m3] using h1
      · simp only [nrm, m1, m2, m3]
    · simp only [New, not_and, not_forall, not_lt] at h1
      obtain ⟨j, hj, h2⟩ := h1 hi
      have h3 := le_antisymm (hG.sub (h.mem (i + 1)) j hj) h2
      exact ⟨j, (hJ0 j).2 (Or.inl hj), h3, uniq_normal hG (h.mem (i + 1)) (hJ.unit j hj) (nrm_facts hi).1
        (fun y hy => by rw [h3]; exact hG.sub hy j hj) (nrm_max h hi)⟩
  have hgr : ∀ i, v i = v (i + 1) → ∀ j ∈ J0, ip (p (i + 1)) j.1 = j.2 → ip (v i) j.1 ≠ 0 := by
    intro i hi j hj h1 h2
    apply hno i
    refine ⟨hi, ?_⟩
    rcases (hJ0 j).1 hj with h3 | ⟨r, -, h4, rfl⟩
    · exact Or.inl ⟨j, h3, h2, h1⟩
    · right
      refine ⟨r, h4, ?_, ?_⟩
      · by_contra h5
        obtain ⟨j', hj', h6, h7⟩ := hG.strict (nrm v r) (nrm_facts h4.1).1 (p (i + 1)) (h.mem _) (p (r + 1)) (h.mem _)
          (fun y hy => by rw [show ip (p (i + 1)) (nrm v r) = ip (p (r + 1)) (nrm v r) from h1]; exact nrm_max h h4.1 y hy)
          (nrm_max h h4.1) h5
        have h8 := h4.2 j' hj'
        rw [h6, ← h7, show ip (p (i + 1)) (nrm v r) = ip (p (r + 1)) (nrm v r) from h1] at h8
        exact lt_irrefl _ h8
      · have h5 := (nrm_facts h4.1).2.2
        have h6 : v r - v (r + 1) = ((-‖v (r + 1) - v r‖ : ℝ) : ℂ) * nrm v r := by
          push_cast; linear_combination -h5
        rw [h6, ip_smul, show ip (v i) (nrm v r) = 0 from h2, mul_zero]
  obtain ⟨ε, hε, a, ha, h1⟩ := shift (J := J0) (d := d) hk (B := fun _ => 0) hu h.step h.perp h.perv
    (fun _ => rfl) (fun i => ⟨0, by simp⟩) (fun i j hj => hhalf j hj _ (h.mem _))
    (fun i hi => by
      by_cases h1 : ∃ j ∈ J0, ip (p (i + 1)) j.1 = j.2
      · obtain ⟨j, hj, h2⟩ := h1
        have h3 := hgr i hi j hj h2
        refine ⟨-1 / ip (v i) j.1, fun j' hj' h4 => ?_⟩
        rw [← huniq i j hj j' hj' h2 h4, ip_add, div_mul_cancel₀ _ h3]
        simp [ip]
      · exact ⟨0, fun j hj h2 => absurd ⟨j, hj, h2⟩ h1⟩)
    (fun i hi => by
      obtain ⟨j, hj, h2, h3⟩ := hact i hi
      refine ⟨j, hj, h2, by simp [ip], fun j' hj' hne => lt_of_le_of_ne (hhalf j' hj' _ (h.mem _))
        fun h4 => hne (huniq i j' hj' j hj h4 h2), _, (nrm_facts hi).2.1.le, ?_⟩
      rw [h3]; exact (nrm_facts hi).2.2)
  refine ⟨fun i => p i + (ε : ℂ) * (0 + (a (i + k - 1) : ℂ) * v (i + k - 1)), fun i hi => ?_, fun J' hJ' => ?_⟩
  rotate_left
  · have e : J' = J0 := by ext s; rw [hJ', hJ0]
    rw [e]; exact h1
  · have e : i + 1 + k - 1 = i + k := by omega
    have h2 : v (i + k) ≠ v (i + k + 1) := by
      rw [show i + k + 1 = i + 1 + k by omega, h.perv, h.perv]; exact hi
    simp only [e, ha _ h2]
    simp

end TQ

namespace TQ
open Filter Topology ComplexConjugate

namespace Body1

lemma ip_add (a b w : ℂ) : ip (a + b) w = ip a w + ip b w := by simp [ip]; ring
lemma ip_sub (a b w : ℂ) : ip (a - b) w = ip a w - ip b w := by simp [ip]; ring
lemma ip_sm (t : ℝ) (a w : ℂ) : ip ((t : ℂ) * a) w = t * ip a w := by simp [ip]; ring
lemma ip_smr (t : ℝ) (a w : ℂ) : ip a ((t : ℂ) * w) = t * ip a w := by simp [ip]; ring
lemma ip_rot (x n : ℂ) (q t : ℝ) : ip x (n * (⟨q, t⟩ : ℂ)) = q * ip x n + t * ip x (Complex.I * n) := by
  simp [ip]; ring
lemma nsq (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
lemma ip_self (z : ℂ) : ip z z = ‖z‖ ^ 2 := by rw [nsq]; rfl
lemma nadd (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ip a b + ‖b‖ ^ 2 := by
  simp only [nsq, ip, Complex.add_re, Complex.add_im]; ring
lemma nsub (a b : ℂ) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ip a b + ‖b‖ ^ 2 := by
  simp only [nsq, ip, Complex.sub_re, Complex.sub_im]; ring
lemma ip_abs (a b : ℂ) : |ip a b| ≤ ‖a‖ * ‖b‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, nsq, nsq]; unfold ip; nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
lemma ip_un {n : ℂ} (hn : ‖n‖ = 1) (a : ℂ) : |ip a n| ≤ ‖a‖ := by
  have := ip_abs a n; rwa [hn, mul_one] at this
lemma ip_cont (w : ℂ) : Continuous fun z => ip z w := by unfold ip; fun_prop
lemma sqle {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  le_trans (le_abs_self a) (abs_le_of_sq_le_sq h hb)
lemma nsm {t : ℝ} (ht : 0 ≤ t) (a : ℂ) : ‖(t : ℂ) * a‖ = t * ‖a‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
lemma un {n : ℂ} (hn : ‖n‖ = 1) {q t : ℝ} (h : q ^ 2 + t ^ 2 = 1) : ‖n * (⟨q, t⟩ : ℂ)‖ = 1 := by
  rw [norm_mul, hn, one_mul]
  have h1 : ‖(⟨q, t⟩ : ℂ)‖ ^ 2 = 1 := by rw [nsq]; simp only []; nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
lemma eq_of_nsq {a : ℂ} (h : ‖a‖ ^ 2 ≤ 0) : a = 0 := by
  have : ‖a‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

lemma pm {v n n' : ℂ} (hv : v ≠ 0) (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) (h : ip v n = 0) (h' : ip v n' = 0) :
    n' = n ∨ n' = -n := by
  have e := nsq n
  have e' := nsq n'
  rw [hn] at e
  rw [hn'] at e'
  have hd : n.re * n'.im - n.im * n'.re = 0 := by
    by_contra hne
    apply hv
    unfold ip at h h'
    have h1 : v.re * (n.re * n'.im - n.im * n'.re) = 0 := by linear_combination n'.im * h - n.im * h'
    have h2 : v.im * (n.re * n'.im - n.im * n'.re) = 0 := by linear_combination n.re * h' - n'.re * h
    exact Complex.ext ((mul_eq_zero.1 h1).resolve_right hne) ((mul_eq_zero.1 h2).resolve_right hne)
  have ht : ip n' n ^ 2 = 1 := by
    unfold ip
    linear_combination (-(n.re * n'.im - n.im * n'.re)) * hd - (n'.re * n'.re + n'.im * n'.im) * e - e'
  rcases sq_eq_one_iff.1 ht with h1 | h1
  · left
    have : ‖n' - n‖ ^ 2 ≤ 0 := by rw [nsub, h1, hn, hn']; norm_num
    exact sub_eq_zero.1 (eq_of_nsq this)
  · right
    have : ‖n' + n‖ ^ 2 ≤ 0 := by rw [nadd, h1, hn, hn']; norm_num
    exact eq_neg_of_add_eq_zero_left (eq_of_nsq this)

/-! ### the general body -/

def AA (J : Finset Side) (D : Set ℂ) (R τ : ℝ) : Set ℂ :=
  {z | (∀ j ∈ J, ip z j.1 ≤ j.2 - τ) ∧ ∀ c ∈ D, ‖z - c‖ ≤ R - τ}

def GG (J : Finset Side) (D : Set ℂ) (R τ : ℝ) : Set ℂ := {z | ∃ a ∈ AA J D R τ, ‖z - a‖ ≤ τ}

lemma AA_closed (J : Finset Side) (D : Set ℂ) (R τ : ℝ) : IsClosed (AA J D R τ) := by
  have : AA J D R τ = (⋂ j ∈ J, {z | ip z j.1 ≤ j.2 - τ}) ∩ ⋂ c ∈ D, {z | ‖z - c‖ ≤ R - τ} := by
    ext z; simp [AA]
  rw [this]
  exact IsClosed.inter (isClosed_biInter fun j _ => isClosed_le (ip_cont _) continuous_const)
    (isClosed_biInter fun c _ => isClosed_le (by fun_prop) continuous_const)

lemma AA_convex (J : Finset Side) (D : Set ℂ) (R τ : ℝ) : Convex ℝ (AA J D R τ) := by
  intro a ha b hb α β hα hβ hab
  refine ⟨fun j hj => ?_, fun c hc => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (ha.1 j hj) hα
    have h2 := mul_le_mul_of_nonneg_left (hb.1 j hj) hβ
    have h3 : (α + β) * (j.2 - τ) = j.2 - τ := by rw [hab, one_mul]
    rw [Complex.real_smul, Complex.real_smul, ip_add, ip_sm, ip_sm]
    linarith
  · have := convex_closedBall c (R - τ) (mem_closedBall_iff_norm.2 (ha.2 c hc))
      (mem_closedBall_iff_norm.2 (hb.2 c hc)) hα hβ hab
    exact mem_closedBall_iff_norm.1 this

open Pointwise in
lemma GG_eq (J : Finset Side) (D : Set ℂ) (R τ : ℝ) : GG J D R τ = AA J D R τ + Metric.closedBall 0 τ := by
  ext z
  constructor
  · rintro ⟨a, ha, h⟩
    exact Set.mem_add.2 ⟨a, ha, z - a, by simpa using h, by ring⟩
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 h
    exact ⟨a, ha, by simpa using hb⟩

lemma poly_compact {J : Finset Side} (hJ : GoodJ J) : IsCompact (poly J) := by
  have : poly J = ⋂ j ∈ J, {z | ip z j.1 ≤ j.2} := by ext z; simp [poly]
  refine (isCompact_closedBall (0 : ℂ) (1 / 4)).of_isClosed_subset ?_ hJ.small
  rw [this]
  exact isClosed_biInter fun j _ => isClosed_le (ip_cont _) continuous_const

lemma AA_poly {J : Finset Side} {D : Set ℂ} {R τ : ℝ} (hτ : 0 < τ) : AA J D R τ ⊆ poly J :=
  fun _ hz j hj => (hz.1 j hj).trans (by linarith)

lemma AA_sub {J : Finset Side} {D : Set ℂ} {R τ : ℝ} (hτ : 0 < τ) : AA J D R τ ⊆ GG J D R τ :=
  fun z hz => ⟨z, hz, by simpa using hτ.le⟩

lemma GG_sub {J : Finset Side} (hJ : GoodJ J) {D : Set ℂ} {R τ : ℝ} : GG J D R τ ⊆ poly J := by
  rintro z ⟨a, ha, h⟩ j hj
  have h1 := (abs_le.1 (ip_un (hJ.unit j hj) (z - a))).2
  rw [ip_sub] at h1
  linarith [ha.1 j hj]

lemma GG_disc {J : Finset Side} {D : Set ℂ} {R τ : ℝ} {z c : ℂ} (hz : z ∈ GG J D R τ) (hc : c ∈ D) :
    ‖z - c‖ ≤ R := by
  obtain ⟨a, ha, h⟩ := hz
  have h1 : z - c = (z - a) + (a - c) := by ring
  rw [h1]
  linarith [norm_add_le (z - a) (a - c), ha.2 c hc]

lemma maxA {J : Finset Side} {D : Set ℂ} {R τ : ℝ} {n z : ℂ} (hn : ‖n‖ = 1) (hτ : 0 < τ)
    (hz : z ∈ GG J D R τ) (hm : ∀ y ∈ GG J D R τ, ip y n ≤ ip z n) :
    ∃ a ∈ AA J D R τ, z = a + (τ : ℂ) * n ∧ ∀ b ∈ AA J D R τ, ip b n ≤ ip a n := by
  obtain ⟨a, ha, hza⟩ := hz
  have h3 : ‖(τ : ℂ) * n‖ = τ := by rw [nsm hτ.le, hn, mul_one]
  have key : ∀ b ∈ AA J D R τ, ip b n + τ ≤ ip z n := by
    intro b hb
    have := hm (b + (τ : ℂ) * n) ⟨b, hb, by rw [add_sub_cancel_left, h3]⟩
    rw [ip_add, ip_sm, ip_self, hn] at this; linarith
  have h1 := key a ha
  have h2 := nsub (z - a) ((τ : ℂ) * n)
  rw [ip_smr, ip_sub, h3] at h2
  have h5 : ‖z - a‖ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hza 2
  have h6 : τ * τ ≤ τ * (ip z n - ip a n) := mul_le_mul_of_nonneg_left (by linarith) hτ.le
  have h4 : z - a - (τ : ℂ) * n = 0 := eq_of_nsq (by rw [h2]; nlinarith)
  have h7 : z = a + (τ : ℂ) * n := by linear_combination h4
  refine ⟨a, ha, h7, fun b hb => ?_⟩
  have := key b hb
  rw [h7, ip_add, ip_sm, ip_self, hn] at this; linarith

open Pointwise in
lemma smooth {J : Finset Side} (hJ : GoodJ J) {D : Set ℂ} (hD : D.Finite) {R τ : ℝ} (hτ : 0 < τ) :
    Smooth J (GG J D R τ) where
  compact := by
    rw [GG_eq]
    exact ((poly_compact hJ).of_isClosed_subset (AA_closed J D R τ) (AA_poly hτ)).add
      (isCompact_closedBall _ _)
  convex := by rw [GG_eq]; exact (AA_convex J D R τ).add (convex_closedBall _ _)
  sub := GG_sub hJ
  ball := ⟨τ, hτ, fun z ⟨a, ha, h⟩ => ⟨a, h, fun w hw => ⟨a, ha, mem_closedBall_iff_norm.1 hw⟩⟩⟩
  strict := by
    intro n hn z hz z' hz' hm hm' hne
    obtain ⟨a, ha, rfl, hma⟩ := maxA hn hτ hz hm
    obtain ⟨a', ha', rfl, hma'⟩ := maxA hn hτ hz' hm'
    have haa : a' - a ≠ 0 := fun h => hne (by rw [sub_eq_zero.1 h])
    have e1 : ip a n = ip a' n := le_antisymm (hma' a ha) (hma a' ha')
    by_contra hcon
    have hmm : ∀ w, ip (((1 / 2 : ℝ) : ℂ) * (a + a')) w = (ip a w + ip a' w) / 2 := by
      intro w; rw [ip_sm, ip_add]; ring
    have h1 : ∀ c ∈ D, ‖((1 / 2 : ℝ) : ℂ) * (a + a') - c‖ < R - τ := by
      intro c hc
      have i1 := ha.2 c hc
      have i2 := ha'.2 c hc
      have i0 : 0 ≤ R - τ := (norm_nonneg _).trans i1
      have i3 : ‖((1 / 2 : ℝ) : ℂ) * (a + a') - c‖ ^ 2 =
          (‖a - c‖ ^ 2 + ‖a' - c‖ ^ 2) / 2 - ‖a' - a‖ ^ 2 / 4 := by
        simp only [nsq, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          Complex.add_re, Complex.add_im]
        ring
      have i4 : 0 < ‖a' - a‖ ^ 2 := by positivity
      have i5 := pow_le_pow_left₀ (norm_nonneg _) i1 2
      have i6 := pow_le_pow_left₀ (norm_nonneg _) i2 2
      exact lt_of_pow_lt_pow_left₀ 2 i0 (by rw [i3]; linarith)
    have h2 : ∀ j ∈ J, ip (((1 / 2 : ℝ) : ℂ) * (a + a')) j.1 < j.2 - τ ∨ j.1 = -n := by
      intro j hj
      by_cases hlt : ip (((1 / 2 : ℝ) : ℂ) * (a + a')) j.1 < j.2 - τ
      · exact Or.inl hlt
      right
      rw [hmm] at hlt
      have i1 := ha.1 j hj
      have i2 := ha'.1 j hj
      have i3 : ip a j.1 = j.2 - τ := by linarith
      have i4 : ip a' j.1 = j.2 - τ := by linarith
      rcases pm haa hn (hJ.unit j hj) (by rw [ip_sub]; linarith) (by rw [ip_sub]; linarith) with h | h
      · refine absurd ⟨j, hj, h, ?_⟩ hcon
        rw [ip_add, ip_sm, ip_self, hn, ← h, i3]; ring
      · exact h
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ((1 / 2 : ℝ) : ℂ) * (a + a') + (t : ℂ) * n ∈ AA J D R τ := by
      have c1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ J,
          ip (((1 / 2 : ℝ) : ℂ) * (a + a') + (t : ℂ) * n) j.1 ≤ j.2 - τ := by
        refine (eventually_all_finset J).2 fun j hj => ?_
        rcases h2 j hj with h | h
        · have hc : Continuous fun t : ℝ => ip (((1 / 2 : ℝ) : ℂ) * (a + a') + (t : ℂ) * n) j.1 :=
            (ip_cont _).comp (by fun_prop)
          have := (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using h))
          exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht => le_of_lt ht
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : (0 : ℝ) < t := ht
          have i1 := ha.1 j hj
          have i2 := ha'.1 j hj
          have i3 : ip n j.1 = -1 := by
            have : ip n n = 1 := by rw [ip_self, hn]; norm_num
            rw [h]; simp only [ip, Complex.neg_re, Complex.neg_im] at this ⊢; linarith
          rw [ip_add, hmm, ip_sm, i3]; linarith
      have c2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ c ∈ D,
          ‖((1 / 2 : ℝ) : ℂ) * (a + a') + (t : ℂ) * n - c‖ ≤ R - τ := by
        refine (eventually_all_finite hD).2 fun c hc => ?_
        have hc' : Continuous fun t : ℝ => ‖((1 / 2 : ℝ) : ℂ) * (a + a') + (t : ℂ) * n - c‖ := by fun_prop
        have := (hc'.tendsto 0).eventually (gt_mem_nhds (by simpa using h1 c hc))
        exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht => le_of_lt ht
      filter_upwards [c1, c2] with t t1 t2 using ⟨t1, t2⟩
    obtain ⟨t, ht, ht0⟩ := (h3.and self_mem_nhdsWithin).exists
    have ht1 : (0 : ℝ) < t := ht0
    have := hma _ ht
    rw [ip_add, hmm, ip_sm, ip_self, hn] at this
    linarith

lemma sub_of {J : Finset Side} (hJ : GoodJ J) {D : Set ℂ} {R τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : z ∈ poly J)
    (h : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → 3 * τ ≤ (j.2 - ip z j.1) + (j'.2 - ip z j'.1))
    (hD : ∀ c ∈ D, ‖z - c‖ ≤ R - 2 * τ) : z ∈ GG J D R τ := by
  by_cases hc : ∃ j ∈ J, j.2 - ip z j.1 < τ
  · obtain ⟨j, hj, hjτ⟩ := hc
    have h0 : ip z j.1 ≤ j.2 := hz j hj
    obtain ⟨x, hx⟩ : ∃ x, x = τ - (j.2 - ip z j.1) := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by linarith
    have hn : ‖(x : ℂ) * j.1‖ = x := by rw [nsm hx0, hJ.unit j hj, mul_one]
    refine ⟨z - (x : ℂ) * j.1, ⟨fun j' hj' => ?_, fun c hc => ?_⟩, ?_⟩
    · by_cases e : j' = j
      · rw [e, ip_sub, ip_sm, ip_self, hJ.unit j hj]; linarith
      · have h1 := h j hj j' hj' (Ne.symm e)
        have h2 := (abs_le.1 (ip_un (hJ.unit _ hj') ((x : ℂ) * j.1))).1
        rw [hn] at h2
        rw [ip_sub]; linarith
    · have h1 : z - (x : ℂ) * j.1 - c = (z - c) - (x : ℂ) * j.1 := by ring
      rw [h1]
      linarith [norm_sub_le (z - c) ((x : ℂ) * j.1), hD c hc]
    · rw [sub_sub_cancel, hn]; linarith
  · push Not at hc
    exact AA_sub hτ ⟨fun j hj => by linarith [hc j hj], fun c hc' => by linarith [hD c hc']⟩

/-! ### the package of constants -/

def DD (Y : Finset ℂ) (nn dd : ℂ → ℂ) (R q s ρ : ℝ) : Set ℂ :=
  {c | ∃ y ∈ Y, ∃ t : ℝ, t ^ 2 = s ^ 2 ∧ c = y + (ρ : ℂ) * dd y - (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ))}

lemma DD_finite (Y : Finset ℂ) (nn dd : ℂ → ℂ) (R q s ρ : ℝ) : (DD Y nn dd R q s ρ).Finite := by
  refine ((Y ×ˢ ({s, -s} : Finset ℝ)).finite_toSet.image
    (fun x : ℂ × ℝ => x.1 + (ρ : ℂ) * dd x.1 - (R : ℂ) * (nn x.1 * (⟨q, x.2⟩ : ℂ)))).subset ?_
  rintro c ⟨y, hy, t, ht, rfl⟩
  refine ⟨(y, t), ?_, rfl⟩
  have := sq_eq_sq_iff_eq_or_eq_neg.1 ht
  simp [hy, this]

structure Pk (J : Finset Side) (Y : Finset ℂ) (nn dd : ℂ → ℂ) (T : Set ℂ) (g : ℂ) (R q s δ σ B : ℝ) : Prop where
  hJ : GoodJ J
  hn : ∀ y ∈ Y, ‖nn y‖ = 1
  R0 : 0 < R
  q0 : 1 / 2 ≤ q
  q1 : q ≤ 1
  s0 : 0 < s
  s1 : s ≤ 1
  qs : q ^ 2 + s ^ 2 = 1
  δ0 : 0 < δ
  σ0 : 0 < σ
  B0 : 0 ≤ B
  dB : ∀ y ∈ Y, ‖dd y‖ ≤ B
  slY : ∀ y ∈ Y, ∀ j ∈ J, ip y j.1 ≤ j.2 - σ
  slg : ∀ j ∈ J, ip g j.1 ≤ j.2 - σ
  gT : g ∈ T
  gY : g ∉ Y
  YT : ∀ y ∈ Y, y ∈ T
  disc : ∀ y ∈ Y, ∀ z ∈ T, z ≠ y → ∀ t : ℝ, t ^ 2 = s ^ 2 → ‖z - (y - (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ)))‖ ≤ R - δ

lemma small (B : ℝ) (hB : 0 ≤ B) {e : ℝ} (he : 0 < e) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ, 0 < ρ → ρ < ρ0 → 2 * B * ρ + 16 * ρ ^ 4 ≤ e := by
  refine ⟨min 1 (e / (2 * B + 16)), by positivity, fun ρ h0 h1 => ?_⟩
  have h2 := h1.trans_le (min_le_left _ _)
  have h3 := h1.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h3
  have h4 : ρ ^ 4 ≤ ρ := by
    calc ρ ^ 4 ≤ ρ ^ 1 := pow_le_pow_of_le_one h0.le h2.le (by norm_num)
      _ = ρ := pow_one ρ
  nlinarith

section
variable {J : Finset Side} {Y : Finset ℂ} {nn dd : ℂ → ℂ} {T : Set ℂ} {g : ℂ} {R q s δ σ B : ℝ}

lemma Pk.shift (P : Pk J Y nn dd T g R q s δ σ B) {ρ : ℝ} (hρ : 0 < ρ) {y : ℂ} (hy : y ∈ Y) (z u : ℂ) :
    ‖z - (y + (ρ : ℂ) * dd y - u)‖ ≤ ‖z - (y - u)‖ + B * ρ := by
  have h1 : z - (y + (ρ : ℂ) * dd y - u) = (z - (y - u)) - (ρ : ℂ) * dd y := by ring
  have h2 := nsm hρ.le (dd y)
  rw [h1]
  nlinarith [norm_sub_le (z - (y - u)) ((ρ : ℂ) * dd y), P.dB y hy]

lemma Pk.core (P : Pk J Y nn dd T g R q s δ σ B) {ρ c : ℝ} (hρ : 0 < ρ) (h1 : 2 * B * ρ + 16 * ρ ^ 4 ≤ δ)
    (h2 : 2 * B * ρ + 16 * ρ ^ 4 ≤ c) (hT : Core J c ⊆ T) (hY : ∀ y ∈ Y, y ∉ Core J c) :
    Core J c ⊆ GG J (DD Y nn dd R q s ρ) R (ρ ^ 4) := by
  intro z hz
  have hB : 0 ≤ B * ρ := mul_nonneg P.B0 hρ.le
  have hτ : 0 < ρ ^ 4 := by positivity
  refine sub_of P.hJ hτ hz.1 (fun j hj j' hj' hne => ?_) ?_
  · linarith [hz.2 j hj j' hj' hne]
  · rintro c ⟨y, hy, t, ht, rfl⟩
    have h3 := P.disc y hy z (hT hz) (fun h => hY y hy (h ▸ hz)) t ht
    linarith [P.shift hρ hy z ((R : ℂ) * (nn y * (⟨q, t⟩ : ℂ)))]

lemma Pk.near (P : Pk J Y nn dd T g R q s δ σ B) {z : ℂ} (hz : z ∈ T) (hY : z ∉ Y) {c : ℝ} (hc : 0 < c)
    (hzc : z ∈ Core J c) {ρ : ℝ} (hρ : 0 < ρ) (h1 : 2 * B * ρ + 16 * ρ ^ 4 ≤ min (c / 2) (δ / 2)) :
    poly J ∩ Metric.ball z (min (c / 4) (δ / 4)) ⊆ GG J (DD Y nn dd R q s ρ) R (ρ ^ 4) := by
  rintro w ⟨hw, hwz⟩
  rw [mem_ball_iff_norm] at hwz
  have a1 := hwz.trans_le (min_le_left _ _)
  have a2 := hwz.trans_le (min_le_right _ _)
  have b1 := h1.trans (min_le_left _ _)
  have b2 := h1.trans (min_le_right _ _)
  have hB : 0 ≤ B * ρ := mul_nonneg P.B0 hρ.le
  have hτ : 0 < ρ ^ 4 := by positivity
  refine sub_of P.hJ hτ hw (fun j hj j' hj' hne => ?_) ?_
  · have i1 := (abs_le.1 (ip_un (P.hJ.unit j hj) (w - z))).2
    have i2 := (abs_le.1 (ip_un (P.hJ.unit j' hj') (w - z))).2
    rw [ip_sub] at i1 i2
    linarith [hzc.2 j hj j' hj' hne]
  · rintro c ⟨y, hy, t, ht, rfl⟩
    have h3 := P.disc y hy z hz (fun h => hY (h ▸ hy)) t ht
    have h4 := P.shift hρ hy z ((R : ℂ) * (nn y * (⟨q, t⟩ : ℂ)))
    have h5 := norm_add_le (w - z) (z - (y + (ρ : ℂ) * dd y - (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ))))
    rw [sub_add_sub_cancel] at h5
    linarith

lemma Pk.nonempty (P : Pk J Y nn dd T g R q s δ σ B) {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : 2 * B * ρ + 16 * ρ ^ 4 ≤ δ) (h2 : 2 * B * ρ + 16 * ρ ^ 4 ≤ σ) :
    (GG J (DD Y nn dd R q s ρ) R (ρ ^ 4)).Nonempty := by
  have hB : 0 ≤ B * ρ := mul_nonneg P.B0 hρ.le
  have hτ : 0 < ρ ^ 4 := by positivity
  refine ⟨g, AA_sub hτ ⟨fun j hj => by linarith [P.slg j hj], ?_⟩⟩
  rintro c ⟨y, hy, t, ht, rfl⟩
  have h3 := P.disc y hy g P.gT (fun h => P.gY (h ▸ hy)) t ht
  linarith [P.shift hρ hy g ((R : ℂ) * (nn y * (⟨q, t⟩ : ℂ)))]

/-- the limit body -/
def QQ (J : Finset Side) (Y : Finset ℂ) (nn : ℂ → ℂ) (R q s : ℝ) : Set ℂ :=
  {z | z ∈ poly J ∧ ∀ y ∈ Y, ∀ t : ℝ, t ^ 2 = s ^ 2 → ‖z - (y - (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ)))‖ ≤ R}

lemma Pk.mem_Q (P : Pk J Y nn dd T g R q s δ σ B) {z : ℂ} (hz : z ∈ T) (hzJ : z ∈ poly J) :
    z ∈ QQ J Y nn R q s := by
  refine ⟨hzJ, fun y hy t ht => ?_⟩
  by_cases h : z = y
  · rw [h, sub_sub_cancel, nsm P.R0.le, un (P.hn y hy) (by rw [ht]; exact P.qs), mul_one]
  · linarith [P.disc y hy z hz h t ht, P.δ0]

lemma disc_iff {R : ℝ} {x u : ℂ} (hR : 0 < R) (hu : ‖u‖ = 1) (h : ‖x + (R : ℂ) * u‖ ≤ R) :
    ‖x‖ ^ 2 + 2 * R * ip x u ≤ 0 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [nadd, ip_smr, nsm hR.le, hu] at h1
  linarith

lemma Pk.strictQ (P : Pk J Y nn dd T g R q s δ σ B) {z y : ℂ} (hz : z ∈ QQ J Y nn R q s) (hy : y ∈ Y)
    (hne : z ≠ y) : ip z (nn y) < ip y (nn y) := by
  have e : ∀ u, z - (y - u) = (z - y) + u := fun u => by ring
  have h1 := hz.2 y hy s rfl
  have h2 := hz.2 y hy (-s) (by ring)
  rw [e] at h1 h2
  have h3 := disc_iff P.R0 (un (P.hn y hy) P.qs) h1
  have h4 := disc_iff P.R0 (un (P.hn y hy) (by rw [neg_sq]; exact P.qs)) h2
  rw [ip_rot] at h3 h4
  have h5 : 0 < ‖z - y‖ ^ 2 := by have := sub_ne_zero.2 hne; positivity
  have h6 : (R * q) * ip (z - y) (nn y) < 0 := by nlinarith
  have h7 : 0 < R * q := mul_pos P.R0 (by linarith [P.q0])
  have h8 : ip (z - y) (nn y) < 0 := by
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg h7.le hh]
  rw [ip_sub] at h8; linarith

lemma Pk.inner (P : Pk J Y nn dd T g R q s δ σ B) {z : ℂ} (hz : z ∈ QQ J Y nn R q s) (hg : g ∈ poly J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ1 : ℝ, 0 < ρ1 ∧ ∀ ρ, 0 < ρ → ρ < ρ1 → ∃ w ∈ GG J (DD Y nn dd R q s ρ) R (ρ ^ 4), ‖w - z‖ < ε := by
  obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t < ε :=
    ⟨min 1 (ε / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have hgz : ‖g - z‖ ≤ 1 := by
    have h1 := mem_closedBall_zero_iff.1 (P.hJ.small hg)
    have h2 := mem_closedBall_zero_iff.1 (P.hJ.small hz.1)
    linarith [norm_sub_le g z]
  have hσ := P.σ0
  have hδ := P.δ0
  obtain ⟨ρ1, h0, h1⟩ := small B P.B0 (e := min (t * σ) (t * δ)) (by positivity)
  refine ⟨ρ1, h0, fun ρ hρ hρ1 => ⟨z + (t : ℂ) * (g - z), ?_, ?_⟩⟩
  · have h2 := h1 ρ hρ hρ1
    have b1 := h2.trans (min_le_left _ _)
    have b2 := h2.trans (min_le_right _ _)
    have hB : 0 ≤ B * ρ := mul_nonneg P.B0 hρ.le
    have hτ : 0 < ρ ^ 4 := by positivity
    refine AA_sub hτ ⟨fun j hj => ?_, ?_⟩
    · have i1 : ip z j.1 ≤ j.2 := hz.1 j hj
      have i2 := P.slg j hj
      rw [ip_add, ip_sm, ip_sub]
      nlinarith [mul_le_mul_of_nonneg_left i2 ht0.le, mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 ht1)]
    · rintro c ⟨y, hy, x, hx, rfl⟩
      have h3 := P.disc y hy g P.gT (fun h => P.gY (h ▸ hy)) x hx
      have h4 := hz.2 y hy x hx
      have h5 := P.shift hρ hy (z + (t : ℂ) * (g - z)) ((R : ℂ) * (nn y * (⟨q, x⟩ : ℂ)))
      obtain ⟨c, hc⟩ : ∃ c, c = y - (R : ℂ) * (nn y * (⟨q, x⟩ : ℂ)) := ⟨_, rfl⟩
      rw [← hc] at h3 h4 h5
      have h6 : z + (t : ℂ) * (g - z) - c = ((1 - t : ℝ) : ℂ) * (z - c) + (t : ℂ) * (g - c) := by
        push_cast; ring
      have h7 := norm_add_le (((1 - t : ℝ) : ℂ) * (z - c)) ((t : ℂ) * (g - c))
      rw [← h6, nsm (sub_nonneg.2 ht1), nsm ht0.le] at h7
      nlinarith [mul_le_mul_of_nonneg_left h3 ht0.le, mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 ht1)]
  · rw [add_sub_cancel_left, nsm ht0.le]
    nlinarith [norm_nonneg (g - z)]

lemma corner_alg {L R q s X W a b τ : ℝ} (hR : 0 < R) (hq0 : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hs : 0 < s)
    (h1 : L ^ 2 + 2 * R * (q * X + s * W) ≤ 0) (h2 : L ^ 2 + 2 * R * (q * X + -s * W) ≤ 0)
    (ha : 3 / 4 ≤ a) (hb : |b| ≤ s / 4) (h : -(4 * τ) ≤ a * X + b * W) : L ^ 2 ≤ 16 * R * τ := by
  have e1 : 2 * R * (s * |W|) ≤ -L ^ 2 - 2 * R * (q * X) := by
    rcases abs_cases W with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> linarith
  have e2 : 0 ≤ s * |W| := by positivity
  have e3 : 0 ≤ R * (s * |W|) := by positivity
  have hX : X ≤ 0 := by
    by_contra hh
    push Not at hh
    have : 0 < R * (q * X) := by positivity
    nlinarith [sq_nonneg L]
  have e4 : b * W ≤ s / 4 * |W| := by
    calc b * W ≤ |b * W| := le_abs_self _
      _ = |b| * |W| := abs_mul _ _
      _ ≤ s / 4 * |W| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have e5 : a * X ≤ 3 / 4 * (q * X) := by nlinarith
  have e6 : -(4 * τ) ≤ 3 / 4 * (q * X) + s / 4 * |W| := by linarith
  have e7 := mul_le_mul_of_nonneg_left e6 hR.le
  nlinarith

lemma dec {e : ℂ} (he : ‖e‖ = 1) (x n : ℂ) :
    ip x n = ip n e * ip x e + ip n (Complex.I * e) * ip x (Complex.I * e) := by
  have := nsq e
  rw [he] at this
  simp only [ip, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linear_combination (x.re * n.re + x.im * n.im) * this

lemma Pk.corner (P : Pk J Y nn dd T g R q s δ σ B) {ρ : ℝ} (hρ : 0 < ρ) (h1 : 2 * B * ρ + 16 * ρ ^ 4 ≤ δ)
    (h2 : 2 * B * ρ + 16 * ρ ^ 4 ≤ σ) (h3 : 2 * B * ρ + 16 * ρ ^ 4 ≤ R) {y : ℂ} (hy : y ∈ Y) {n : ℂ}
    (hn : ‖n‖ = 1) (hc : ‖n - nn y‖ < s / 4) {z : ℂ} (hz : z ∈ GG J (DD Y nn dd R q s ρ) R (ρ ^ 4))
    (hm : ∀ w ∈ GG J (DD Y nn dd R q s ρ) R (ρ ^ 4), ip w n ≤ ip z n) :
    ‖z - (y + (ρ : ℂ) * dd y)‖ ≤ 4 * (R + 1) * ρ ^ 2 := by
  have hB : 0 ≤ B * ρ := mul_nonneg P.B0 hρ.le
  have hR := P.R0
  have hq := P.q0
  have hu := P.hn y hy
  obtain ⟨τ, hτe⟩ : ∃ τ, τ = ρ ^ 4 := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτe]; positivity
  rw [← hτe] at h1 h2 h3 hz hm
  obtain ⟨K, hKq, hK0, hK4⟩ : ∃ K : ℝ, K * q = 2 ∧ 0 ≤ K ∧ K ≤ 4 :=
    ⟨2 / q, div_mul_cancel₀ _ (by linarith), by positivity, by rw [div_le_iff₀ (by linarith)]; linarith⟩
  have hKτ : 0 ≤ K * τ := by positivity
  have hKτ4 : K * τ ≤ 4 * τ := mul_le_mul_of_nonneg_right hK4 hτ.le
  have hnK : ‖((K * τ : ℝ) : ℂ) * nn y‖ = K * τ := by rw [nsm hKτ, hu, mul_one]
  have ha0 : y + (ρ : ℂ) * dd y - ((K * τ : ℝ) : ℂ) * nn y ∈ AA J (DD Y nn dd R q s ρ) R τ := by
    refine ⟨fun j hj => ?_, ?_⟩
    · have i1 := P.slY y hy j hj
      have i2 := (abs_le.1 (ip_un (P.hJ.unit j hj) ((ρ : ℂ) * dd y))).2
      have i3 := (abs_le.1 (ip_un (P.hJ.unit j hj) (((K * τ : ℝ) : ℂ) * nn y))).1
      rw [nsm hρ.le] at i2
      rw [hnK] at i3
      rw [ip_sub, ip_add]
      nlinarith [P.dB y hy]
    · rintro c ⟨y1, hy1, t, ht, rfl⟩
      by_cases e : y = y1
      · subst e
        have i1 : y + (ρ : ℂ) * dd y - ((K * τ : ℝ) : ℂ) * nn y -
            (y + (ρ : ℂ) * dd y - (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ))) =
            (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ)) - ((K * τ : ℝ) : ℂ) * nn y := by ring
        have i2 : ip (nn y * (⟨q, t⟩ : ℂ)) (nn y) = q := by
          have := nsq (nn y)
          rw [hu] at this
          simp only [ip, Complex.mul_re, Complex.mul_im]
          linear_combination (-q) * this
        have i3 := nsub ((R : ℂ) * (nn y * (⟨q, t⟩ : ℂ))) (((K * τ : ℝ) : ℂ) * nn y)
        rw [ip_smr, ip_sm, i2, hnK, nsm hR.le, un hu (by rw [ht]; exact P.qs)] at i3
        rw [i1]
        refine sqle (by linarith) ?_
        rw [i3]
        have i4 : K * τ * (R * q) = 2 * R * τ := by linear_combination (R * τ) * hKq
        have i5 : (K * τ) ^ 2 ≤ (4 * τ) ^ 2 := pow_le_pow_left₀ hKτ hKτ4 2
        have i6 : 16 * τ * τ ≤ R * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
        nlinarith
      · have i1 := P.disc y1 hy1 y (P.YT y hy) e t ht
        have i2 := P.shift hρ hy1 (y + (ρ : ℂ) * dd y - ((K * τ : ℝ) : ℂ) * nn y)
          ((R : ℂ) * (nn y1 * (⟨q, t⟩ : ℂ)))
        have i3 : y + (ρ : ℂ) * dd y - ((K * τ : ℝ) : ℂ) * nn y - (y1 - (R : ℂ) * (nn y1 * (⟨q, t⟩ : ℂ))) =
          (y - (y1 - (R : ℂ) * (nn y1 * (⟨q, t⟩ : ℂ)))) + ((ρ : ℂ) * dd y - ((K * τ : ℝ) : ℂ) * nn y) := by ring
        rw [i3] at i2
        have i4 := norm_add_le (y - (y1 - (R : ℂ) * (nn y1 * (⟨q, t⟩ : ℂ))))
          ((ρ : ℂ) * dd y - ((K * τ : ℝ) : ℂ) * nn y)
        have i5 := norm_sub_le ((ρ : ℂ) * dd y) (((K * τ : ℝ) : ℂ) * nn y)
        rw [hnK, nsm hρ.le] at i5
        have i6 : ρ * ‖dd y‖ ≤ ρ * B := mul_le_mul_of_nonneg_left (P.dB y hy) hρ.le
        linarith
  have k1 := hm _ (AA_sub hτ ha0)
  have k2 := (abs_le.1 (ip_un hn (((K * τ : ℝ) : ℂ) * nn y))).2
  rw [hnK] at k2
  rw [ip_sub] at k1
  have k3 : -(4 * τ) ≤ ip (z - (y + (ρ : ℂ) * dd y)) n := by rw [ip_sub]; linarith
  obtain ⟨x, hx⟩ : ∃ x, x = z - (y + (ρ : ℂ) * dd y) := ⟨_, rfl⟩
  have k4 : ∀ t : ℝ, t ^ 2 = s ^ 2 → ‖x‖ ^ 2 + 2 * R * (q * ip x (nn y) + t * ip x (Complex.I * nn y)) ≤ 0 := by
    intro t ht
    have i1 := GG_disc hz (c := y + (ρ : ℂ) * dd y - (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ))) ⟨y, hy, t, ht, rfl⟩
    have i2 : z - (y + (ρ : ℂ) * dd y - (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ))) =
        x + (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ)) := by rw [hx]; ring
    rw [i2] at i1
    have i3 := disc_iff hR (un hu (by rw [ht]; exact P.qs)) i1
    rwa [ip_rot] at i3
  rw [← hx] at k3 ⊢
  rw [dec hu x n] at k3
  have hs1 := P.s1
  have k5 : 3 / 4 ≤ ip n (nn y) := by
    have i1 := (abs_le.1 (ip_un hu (n - nn y))).1
    rw [ip_sub, ip_self, hu] at i1
    linarith
  have k6 : |ip n (Complex.I * nn y)| ≤ s / 4 := by
    have i0 : ‖Complex.I * nn y‖ = 1 := by rw [norm_mul, Complex.norm_I, hu, one_mul]
    have i1 := ip_un i0 (n - nn y)
    have i2 : ip (nn y) (Complex.I * nn y) = 0 := by simp [ip]; ring
    rw [ip_sub, i2, sub_zero] at i1
    linarith
  have k7 := corner_alg hR hq P.q1 P.s0 (k4 s rfl) (k4 (-s) (by ring)) k5 k6 k3
  refine sqle (by positivity) (k7.trans ?_)
  have k8 : (4 * (R + 1) * ρ ^ 2) ^ 2 = 16 * (R + 1) ^ 2 * τ := by rw [hτe]; ring
  rw [k8]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hτ.le

end

/-! ### choice of the constants -/

lemma beta {Y : Finset ℂ} {nn : ℂ → ℂ} {K : ℂ → Set ℂ} (hK : ∀ y ∈ Y, IsCompact (K y))
    (h : ∀ y ∈ Y, ∀ z ∈ K y, ip (z - y) (nn y) < 0) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ y ∈ Y, ∀ z ∈ K y, ip (z - y) (nn y) ≤ -β := by
  have h1 : ∀ᶠ β : ℝ in 𝓝[>] 0, ∀ y ∈ Y, ∀ z ∈ K y, ip (z - y) (nn y) ≤ -β := by
    refine (eventually_all_finset Y).2 fun y hy => ?_
    rcases (K y).eq_empty_or_nonempty with he | hne
    · exact Eventually.of_forall fun β z hz => by rw [he] at hz; exact hz.elim
    have hc : Continuous fun z => ip (z - y) (nn y) := (ip_cont (nn y)).comp (by fun_prop)
    obtain ⟨z0, hz0, hmax⟩ := (hK y hy).exists_isMaxOn hne hc.continuousOn
    have := h y hy z0 hz0
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < -ip (z0 - y) (nn y) by linarith)] with β hβ z hz
    have h2 : ip (z - y) (nn y) ≤ ip (z0 - y) (nn y) := hmax hz
    linarith [hβ.2]
  obtain ⟨β, hβ, h2⟩ := (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  exact ⟨β, h2.1, h2.2.le, hβ⟩

lemma sigma {J : Finset Side} {Z : Finset ℂ} (h : ∀ z ∈ Z, ∀ j ∈ J, ip z j.1 < j.2) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ z ∈ Z, ∀ j ∈ J, ip z j.1 ≤ j.2 - σ := by
  have h1 : ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ z ∈ Z, ∀ j ∈ J, ip z j.1 ≤ j.2 - σ := by
    refine (eventually_all_finset Z).2 fun z hz => (eventually_all_finset J).2 fun j hj => ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (h z hz j hj))] with σ hσ
    linarith [hσ.2]
  obtain ⟨σ, hσ, h2⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨σ, h2, hσ⟩

lemma oneact_core {J : Finset Side} {z : ℂ} (hz : z ∈ poly J) (h : OneAct J z) :
    ∃ c : ℝ, 0 < c ∧ z ∈ Core J c := by
  have h1 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → c ≤ (j.2 - ip z j.1) + (j'.2 - ip z j'.1) := by
    refine (eventually_all_finset J).2 fun j hj => (eventually_all_finset J).2 fun j' hj' => ?_
    by_cases e : j = j'
    · exact Eventually.of_forall fun c hc => absurd e hc
    have i1 : ip z j.1 ≤ j.2 := hz j hj
    have i2 : ip z j'.1 ≤ j'.2 := hz j' hj'
    have i3 : 0 < (j.2 - ip z j.1) + (j'.2 - ip z j'.1) := by
      rcases i1.lt_or_eq with h3 | h3
      · linarith
      rcases i2.lt_or_eq with h4 | h4
      · linarith
      exact absurd (h j hj j' hj' h3 h4) e
    filter_upwards [Ioo_mem_nhdsGT i3] with c hc _
    exact hc.2.le
  obtain ⟨c, hc, h2⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨c, h2, hz, hc⟩

lemma core_compact {J : Finset Side} (hJ : GoodJ J) (c : ℝ) : IsCompact (Core J c) := by
  have : Core J c = poly J ∩ ⋂ j ∈ J, ⋂ j' ∈ J, ⋂ (_ : j ≠ j'),
      {z | c ≤ (j.2 - ip z j.1) + (j'.2 - ip z j'.1)} := by
    ext z; simp [Core]
  rw [this]
  refine (poly_compact hJ).inter_right ?_
  refine isClosed_biInter fun j _ => isClosed_biInter fun j' _ => isClosed_iInter fun _ => ?_
  have h1 := ip_cont j.1
  have h2 := ip_cont j'.1
  exact isClosed_le continuous_const (by fun_prop)

lemma chooseR {J : Finset Side} (hJ : GoodJ J) {Y : Finset ℂ} {nn : ℂ → ℂ} (hn : ∀ y ∈ Y, ‖nn y‖ = 1)
    {T : Set ℂ} (hT : T ⊆ poly J) (hY : ∀ y ∈ Y, y ∈ poly J) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (h : ∀ y ∈ Y, ∀ z ∈ T, z ≠ y → ip (z - y) (nn y) ≤ -β) :
    ∃ R q s δ : ℝ, 0 < R ∧ 1 / 2 ≤ q ∧ q ≤ 1 ∧ 0 < s ∧ s ≤ 1 ∧ q ^ 2 + s ^ 2 = 1 ∧ 0 < δ ∧
      ∀ y ∈ Y, ∀ z ∈ T, z ≠ y → ∀ t : ℝ, t ^ 2 = s ^ 2 →
        ‖z - (y - (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ)))‖ ≤ R - δ := by
  have hs : (β / 4) ^ 2 ≤ 1 / 16 := by nlinarith
  have hq2 : √(1 - (β / 4) ^ 2) ^ 2 = 1 - (β / 4) ^ 2 := Real.sq_sqrt (by linarith)
  have hq0 : 1 / 2 ≤ √(1 - (β / 4) ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨4 / β, √(1 - (β / 4) ^ 2), β / 4, β / 8, by positivity, hq0,
    Real.sqrt_le_one.2 (by nlinarith), by positivity, by linarith, by linarith, by positivity, ?_⟩
  intro y hy z hz hne t ht
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 - (β / 4) ^ 2) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 4 / β := ⟨_, rfl⟩
  rw [← hq] at hq2 hq0 ⊢
  rw [← hR]
  have hR0 : 0 < R := by rw [hR]; positivity
  have hRβ : R * β = 4 := by rw [hR]; field_simp
  have hR4 : 4 ≤ R := by nlinarith
  have e : z - (y - (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ))) = (z - y) + (R : ℂ) * (nn y * (⟨q, t⟩ : ℂ)) := by ring
  have hzy : ‖z - y‖ ≤ 1 := by
    have h1 := mem_closedBall_zero_iff.1 (hJ.small (hT hz))
    have h2 := mem_closedBall_zero_iff.1 (hJ.small (hY y hy))
    linarith [norm_sub_le z y]
  have hu := hn y hy
  have h0 : ‖Complex.I * nn y‖ = 1 := by rw [norm_mul, Complex.norm_I, hu, one_mul]
  have h1 := h y hy z hz hne
  have h2 : t * ip (z - y) (Complex.I * nn y) ≤ β / 4 := by
    have i1 : |t| ≤ β / 4 := abs_le_of_sq_le_sq ht.le (by positivity)
    have i2 := (ip_un h0 (z - y)).trans hzy
    calc t * ip (z - y) (Complex.I * nn y) ≤ |t * ip (z - y) (Complex.I * nn y)| := le_abs_self _
      _ = |t| * |ip (z - y) (Complex.I * nn y)| := abs_mul _ _
      _ ≤ β / 4 * 1 := mul_le_mul i1 i2 (abs_nonneg _) (by positivity)
      _ = β / 4 := mul_one _
  have h3 : ip (z - y) (nn y * (⟨q, t⟩ : ℂ)) ≤ -(β / 4) := by
    rw [ip_rot]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ q by linarith)]
  have h4 : ‖z - y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - y)]
  rw [e]
  refine sqle (by linarith) ?_
  rw [nadd, ip_smr, nsm hR0.le, un hu (by rw [ht, hq2]; ring)]
  nlinarith [mul_le_mul_of_nonneg_left h3 hR0.le, sq_nonneg β]

lemma seq_of {Gs : ℕ → Set ℂ} (hc : ∀ m, IsCompact (Gs m)) (hne : ∀ m, (Gs m).Nonempty) {z : ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∃ w ∈ Gs m, ‖w - z‖ < ε) :
    ∃ zs : ℕ → ℂ, (∀ m, zs m ∈ Gs m) ∧ Tendsto zs atTop (𝓝 z) := by
  choose zs h1 h2 using fun m => (hc m).exists_infDist_eq_dist (hne m) z
  refine ⟨zs, h1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h ε hε] with m hm
  obtain ⟨w, hw, hwz⟩ := hm
  rw [dist_comm, ← h2 m]
  refine (Metric.infDist_le_dist_of_mem hw).trans_lt ?_
  rwa [dist_comm, dist_eq_norm]

lemma inner_pt {J : Finset Side} (hJ : GoodJ J) {G : Set ℂ} (hG : Smooth J G) (Y : Finset ℂ) (nn : ℂ → ℂ)
    (hY : ∀ y ∈ Y, y ∈ G ∧ ‖nn y‖ = 1 ∧ ∀ z ∈ G, z ≠ y → ip z (nn y) < ip y (nn y)) :
    ∃ g : ℂ, (∀ j ∈ J, ip g j.1 < j.2) ∧ ∀ y ∈ Y, ip (g - y) (nn y) < 0 := by
  rcases Y.eq_empty_or_nonempty with he | ⟨y0, hy0⟩
  · obtain ⟨g, hg⟩ := hJ.inner
    exact ⟨g, hg, by simp [he]⟩
  obtain ⟨τ, hτ, h⟩ := hG.ball
  obtain ⟨g, -, hg⟩ := h y0 (hY y0 hy0).1
  have key : ∀ n : ℂ, ‖n‖ = 1 → g + (τ : ℂ) * n ∈ G ∧ ip (g + (τ : ℂ) * n) n = ip g n + τ := by
    intro n hn
    refine ⟨hg (mem_closedBall_iff_norm.2 ?_), ?_⟩
    · rw [add_sub_cancel_left, nsm hτ.le, hn, mul_one]
    · rw [ip_add, ip_sm, ip_self, hn]; ring
  refine ⟨g, fun j hj => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := key j.1 (hJ.unit j hj)
    have h3 : ip (g + (τ : ℂ) * j.1) j.1 ≤ j.2 := hG.sub h1 j hj
    linarith
  · obtain ⟨h1, h2⟩ := key (nn y) (hY y hy).2.1
    rw [ip_sub]
    by_cases e : g + (τ : ℂ) * nn y = y
    · rw [e] at h2; linarith
    · linarith [(hY y hy).2.2 _ h1 e]

lemma not_core {J : Finset Side} (hJ : GoodJ J) {G : Set ℂ} {c' c2 : ℝ} (hcc : c' < c2) (hcore : Core J c' ⊆ G)
    {y n : ℂ} (hn : ‖n‖ = 1) (hy : ∀ j ∈ J, ip y j.1 < j.2) (hm : ∀ z ∈ G, z ≠ y → ip z n < ip y n) :
    y ∉ Core J c2 := by
  intro hyc
  obtain ⟨σ, hσ, h1⟩ := sigma (J := J) (Z := {y}) (by simpa using hy)
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ 2 * t ≤ c2 - c' :=
    ⟨min σ ((c2 - c') / 2), lt_min hσ (by linarith), min_le_left _ _,
      by linarith [min_le_right σ ((c2 - c') / 2)]⟩
  have h2 : ∀ j ∈ J, ip (y + (t : ℂ) * n) j.1 ≤ ip y j.1 + t := by
    intro j hj
    have := (abs_le.1 (ip_un (hJ.unit j hj) ((t : ℂ) * n))).2
    rw [nsm ht0.le, hn, mul_one] at this
    rw [ip_add]; linarith
  have h3 : y + (t : ℂ) * n ∈ G := by
    refine hcore ⟨fun j hj => ?_, fun j hj j' hj' hne => ?_⟩
    · linarith [h2 j hj, h1 y (by simp) j hj]
    · linarith [h2 j hj, h2 j' hj', hyc.2 j hj j' hj' hne]
  have h4 : ip (y + (t : ℂ) * n) n = ip y n + t := by rw [ip_add, ip_sm, ip_self, hn]; ring
  by_cases e : y + (t : ℂ) * n = y
  · rw [e] at h4; linarith
  · linarith [hm _ h3 e]

end Body1

open Body1 in
theorem bod_exists {J : Finset Side} (hJ : GoodJ J) {c : ℝ} (hc : 0 < c) : ∃ G, Bod J c G := by
  refine ⟨GG J ∅ 0 (c / 6), smooth hJ Set.finite_empty (by positivity), c / 2, by positivity, by linarith, ?_⟩
  intro z hz
  refine sub_of hJ (by positivity) hz.1 (fun j hj j' hj' hne => ?_) (fun c hc => hc.elim)
  linarith [hz.2 j hj j' hj' hne]

open Body1 in
theorem bodies {J : Finset Side} (hJ : GoodJ J) {c : ℝ} {G : Set ℂ} (hG : Bod J c G) (Y : Finset ℂ) (nn dd : ℂ → ℂ)
    (hY : ∀ y ∈ Y, y ∈ G ∧ ‖nn y‖ = 1 ∧ (∀ j ∈ J, ip y j.1 < j.2) ∧ ∀ z ∈ G, z ≠ y → ip z (nn y) < ip y (nn y))
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ poly J ∧ OneAct J z ∧ ∀ y ∈ Y, z = y ∨ ip z (nn y) < ip y (nn y)) :
    ∃ (Q : Set ℂ) (Gs : ℕ → Set ℂ) (ρ : ℕ → ℝ), (∀ m, 0 < ρ m) ∧ Tendsto ρ atTop (𝓝 0) ∧ (∀ m, Bod J c (Gs m)) ∧
      Q ⊆ poly J ∧ (∀ y ∈ Y, y ∈ Q ∧ ∀ z ∈ Q, z ≠ y → ip z (nn y) < ip y (nn y)) ∧
      (∀ z ∈ Q, ∃ zs : ℕ → ℂ, (∀ m, zs m ∈ Gs m) ∧ Tendsto zs atTop (𝓝 z)) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ zs : ℕ → ℂ, (∀ m, zs m ∈ Gs (φ m)) → ∀ z, Tendsto zs atTop (𝓝 z) → z ∈ Q) ∧
      (∀ z ∈ S, z ∈ Q ∧ (z ∉ Y → ∃ r : ℝ, 0 < r ∧ ∀ᶠ m in atTop, poly J ∩ Metric.ball z r ⊆ Gs m)) ∧
      ∃ C κ : ℝ, 0 < κ ∧ ∀ᶠ m in atTop, ∀ y ∈ Y, ∀ n : ℂ, ‖n‖ = 1 → ‖n - nn y‖ < κ → ∀ z ∈ Gs m,
        (∀ w ∈ Gs m, ip w n ≤ ip z n) → ‖z - (y + (ρ m : ℂ) * dd y)‖ ≤ C * ρ m ^ 2 := by
  classical
  obtain ⟨hGs, c', hc', hcc, hcore⟩ := hG
  obtain ⟨c2, hc2, hc2c⟩ : ∃ c2, c' < c2 ∧ c2 < c := exists_between hcc
  have hYc : ∀ y ∈ Y, y ∉ Core J c2 := fun y hy =>
    not_core hJ hc2 hcore (hY y hy).2.1 (hY y hy).2.2.1 (hY y hy).2.2.2
  have hcore2 : Core J c2 ⊆ G := fun z hz => hcore ⟨hz.1, fun j hj j' hj' hne =>
    hc2.le.trans (hz.2 j hj j' hj' hne)⟩
  have hYp : ∀ y ∈ Y, y ∈ poly J := fun y hy j hj => ((hY y hy).2.2.1 j hj).le
  obtain ⟨g, hg1, hg2⟩ := inner_pt hJ hGs Y nn fun y hy => ⟨(hY y hy).1, (hY y hy).2.1, (hY y hy).2.2.2⟩
  have hgp : g ∈ poly J := fun j hj => (hg1 j hj).le
  have hgY : g ∉ Y := fun h => by have := hg2 g h; simp [ip] at this
  obtain ⟨F, hF⟩ : ∃ F : Finset ℂ, F = insert g (S ∪ Y) := ⟨_, rfl⟩
  have hFp : ∀ z ∈ F, z ∈ poly J := by
    intro z hz
    rw [hF, Finset.mem_insert, Finset.mem_union] at hz
    rcases hz with rfl | hz | hz
    exacts [hgp, (hS z hz).1, hYp z hz]
  obtain ⟨β, hβ, hβ1, hβ2⟩ := beta (Y := Y) (nn := nn) (K := fun y => Core J c2 ∪ ↑(F.erase y))
    (fun y _ => (core_compact hJ c2).union (F.erase y).finite_toSet.isCompact) (by
      intro y hy z hz
      rw [ip_sub]
      rcases hz with hz | hz
      · linarith [(hY y hy).2.2.2 z (hcore2 hz) fun h => hYc y hy (h ▸ hz)]
      · rw [Finset.mem_coe, Finset.mem_erase, hF, Finset.mem_insert, Finset.mem_union] at hz
        obtain ⟨hne, rfl | hz | hz⟩ := hz
        · have := hg2 y hy
          rwa [ip_sub] at this
        · linarith [((hS z hz).2.2 y hy).resolve_left hne]
        · linarith [(hY y hy).2.2.2 z (hY z hz).1 hne])
  obtain ⟨R, q, s, δ, R0, q0, q1, s0, s1, qs, δ0, hdisc⟩ := chooseR hJ (Y := Y) (nn := nn)
    (T := Core J c2 ∪ ↑F) (fun y hy => (hY y hy).2.1)
    (fun z hz => hz.elim (fun h => h.1) (fun h => hFp z h)) hYp hβ hβ1 (by
      intro y hy z hz hne
      refine hβ2 y hy z (hz.elim Or.inl fun h => Or.inr ?_)
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, h⟩))
  obtain ⟨σ, σ0, hσ⟩ := sigma (J := J) (Z := insert g Y) (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [hg1, (hY z hz).2.2.1])
  have P : Pk J Y nn dd (Core J c2 ∪ ↑F) g R q s δ σ (∑ y ∈ Y, ‖dd y‖) :=
    { hJ := hJ, hn := fun y hy => (hY y hy).2.1, R0 := R0, q0 := q0, q1 := q1, s0 := s0, s1 := s1, qs := qs
      δ0 := δ0, σ0 := σ0, B0 := Finset.sum_nonneg fun y _ => norm_nonneg _
      dB := fun y hy => Finset.single_le_sum (f := fun y => ‖dd y‖) (fun y _ => norm_nonneg _) hy
      slY := fun y hy => hσ y (Finset.mem_insert_of_mem hy)
      slg := hσ g (Finset.mem_insert_self _ _)
      gT := Or.inr (by rw [hF]; simp)
      gY := hgY
      YT := fun y hy => Or.inr (by rw [hF]; simp [hy])
      disc := hdisc }
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ y ∈ Y, ‖dd y‖ := ⟨_, rfl⟩
  rw [← hB] at P
  have hc20 : 0 < c2 := hc'.trans hc2
  obtain ⟨ρ0, hρ0, hsm⟩ := small B P.B0 (e := min (min δ σ) (min c2 R)) (by positivity)
  have hρ : ∀ m : ℕ, 0 < ρ0 / ((m : ℝ) + 2) := fun m => by positivity
  have hρ1 : ∀ m : ℕ, ρ0 / ((m : ℝ) + 2) < ρ0 := fun m => div_lt_self hρ0 (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  have hlim : Tendsto (fun m : ℕ => ρ0 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hev : ∀ ρ1 : ℝ, 0 < ρ1 → ∀ᶠ m : ℕ in atTop, ρ0 / ((m : ℝ) + 2) < ρ1 := fun ρ1 h =>
    hlim.eventually (gt_mem_nhds h)
  have e1 := fun m => (hsm _ (hρ m) (hρ1 m)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := fun m => (hsm _ (hρ m) (hρ1 m)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 := fun m => (hsm _ (hρ m) (hρ1 m)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 := fun m => (hsm _ (hρ m) (hρ1 m)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmooth : ∀ m : ℕ, Smooth J (GG J (DD Y nn dd R q s (ρ0 / ((m : ℝ) + 2))) R ((ρ0 / ((m : ℝ) + 2)) ^ 4)) :=
    fun m => smooth hJ (DD_finite _ _ _ _ _ _ _) (pow_pos (hρ m) 4)
  refine ⟨QQ J Y nn R q s, fun m => GG J (DD Y nn dd R q s (ρ0 / ((m : ℝ) + 2))) R ((ρ0 / ((m : ℝ) + 2)) ^ 4),
    fun m => ρ0 / ((m : ℝ) + 2), hρ, hlim, fun m => ⟨hsmooth m, c2, hc20, hc2c, ?_⟩, fun z hz => hz.1,
    fun y hy => ⟨P.mem_Q (P.YT y hy) (hYp y hy), fun z hz hne => P.strictQ hz hy hne⟩, ?_, ?_, ?_,
    4 * (R + 1), s / 4, by positivity, ?_⟩
  · exact P.core (hρ m) (e1 m) (e3 m) (fun z hz => Or.inl hz) hYc
  · intro z hz
    refine seq_of (fun m => (hsmooth m).compact) (fun m => P.nonempty (hρ m) (e1 m) (e2 m)) fun ε hε => ?_
    obtain ⟨ρ1, h1, h2⟩ := P.inner hz hgp hε
    exact (hev ρ1 h1).mono fun m hm => h2 _ (hρ m) hm
  · intro φ hφ zs hzs z hz
    refine ⟨?_, fun y hy t ht => ?_⟩
    · exact (poly_compact hJ).isClosed.mem_of_tendsto hz (Eventually.of_forall fun m => (hsmooth _).sub (hzs m))
    · have h1 : Tendsto (fun m => ((ρ0 / ((φ m : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp (hlim.comp hφ.tendsto_atTop)
      have h2 := (hz.sub (((tendsto_const_nhds (x := y)).add (h1.mul_const (dd y))).sub_const
        ((R : ℂ) * (nn y * (⟨q, t⟩ : ℂ))))).norm
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
      exact le_of_tendsto h2 (Eventually.of_forall fun m => GG_disc (hzs m) ⟨y, hy, t, ht, rfl⟩)
  · intro z hz
    have hzT : z ∈ Core J c2 ∪ ↑F := Or.inr (by rw [hF]; simp [hz])
    refine ⟨P.mem_Q hzT (hS z hz).1, fun hzY => ?_⟩
    obtain ⟨c3, hc3, hzc⟩ := oneact_core (hS z hz).1 (hS z hz).2.1
    obtain ⟨ρ1, h1, h2⟩ := small B P.B0 (e := min (c3 / 2) (δ / 2)) (by positivity)
    exact ⟨min (c3 / 4) (δ / 4), by positivity, (hev ρ1 h1).mono fun m hm =>
      P.near hzT hzY hc3 hzc (hρ m) (h2 _ (hρ m) hm)⟩
  · exact Eventually.of_forall fun m y hy n hn hc z hz hm =>
      P.corner (hρ m) (e1 m) (e2 m) (e4 m) hy hn hc hz hm

end TQ

namespace TQ
open Filter Topology ComplexConjugate

namespace Graze1

theorem ip_add_left (a b c : ℂ) : ip (a + b) c = ip a c + ip b c := by
  simp only [ip, Complex.add_re, Complex.add_im]; ring
theorem ip_sub_left (a b c : ℂ) : ip (a - b) c = ip a c - ip b c := by
  simp only [ip, Complex.sub_re, Complex.sub_im]; ring
theorem ip_neg_left (a c : ℂ) : ip (-a) c = - ip a c := by
  simp only [ip, Complex.neg_re, Complex.neg_im]; ring
theorem ip_mul_left (t : ℝ) (a c : ℂ) : ip ((t : ℂ) * a) c = t * ip a c := by
  simp only [ip, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
theorem ip_comm (a b : ℂ) : ip a b = ip b a := by simp only [ip]; ring
theorem ip_add_right (a b c : ℂ) : ip c (a + b) = ip c a + ip c b := by
  simp only [ip, Complex.add_re, Complex.add_im]; ring
theorem ip_sub_right (a b c : ℂ) : ip c (a - b) = ip c a - ip c b := by
  simp only [ip, Complex.sub_re, Complex.sub_im]; ring
theorem ip_neg_right (a c : ℂ) : ip c (-a) = - ip c a := by
  simp only [ip, Complex.neg_re, Complex.neg_im]; ring
theorem ip_mul_right (t : ℝ) (a c : ℂ) : ip c ((t : ℂ) * a) = t * ip c a := by
  simp only [ip, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
theorem ip_self (a : ℂ) : ip a a = ‖a‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl
theorem ip_one {a : ℂ} (h : ‖a‖ = 1) : ip a a = 1 := by rw [ip_self, h]; norm_num
theorem unit_sq {a : ℂ} (h : ‖a‖ = 1) : a.re ^ 2 + a.im ^ 2 = 1 := by
  have := ip_one h
  simp only [ip] at this
  linear_combination this
theorem ip_le (a b : ℂ) : ip a b ≤ ‖a‖ * ‖b‖ := by
  refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, ← ip_self, ← ip_self]
  simp only [ip]
  nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
theorem ip_lim {f g : ℕ → ℂ} {a b : ℂ} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun m => ip (f m) (g m)) atTop (𝓝 (ip a b)) := by
  have h1 := (Complex.continuous_re.tendsto a).comp hf
  have h2 := (Complex.continuous_im.tendsto a).comp hf
  have h3 := (Complex.continuous_re.tendsto b).comp hg
  have h4 := (Complex.continuous_im.tendsto b).comp hg
  exact (h1.mul h3).add (h2.mul h4)
theorem ip_cont (n : ℂ) : Continuous fun z : ℂ => ip z n := by
  unfold ip
  fun_prop

/-- unit vectors with inner product one are equal -/
theorem unit_eq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : 1 ≤ ip a b) : a = b := by
  have h1 : ip (a - b) (a - b) ≤ 0 := by
    simp only [ip_sub_left, ip_sub_right, ip_one ha, ip_one hb, ip_comm b a]
    linarith
  rw [ip_self] at h1
  have h2 : ‖a - b‖ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h1 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)

theorem refl_form {n w : ℂ} (hn : ‖n‖ = 1) : -n ^ 2 * conj w = w - ((2 * ip w n : ℝ) : ℂ) * n := by
  have N := unit_sq hn
  apply Complex.ext
  · simp only [ip, pow_two, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination w.re * N
  · simp only [ip, pow_two, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination w.im * N

theorem refl_ip {n : ℂ} (hn : ‖n‖ = 1) (a b : ℂ) : ip (-n ^ 2 * conj a) (-n ^ 2 * conj b) = ip a b := by
  rw [refl_form hn, refl_form hn]
  simp only [ip_sub_left, ip_sub_right, ip_mul_left, ip_mul_right, ip_one hn]
  rw [ip_comm n b]
  ring

theorem refl_perp {n e : ℂ} (hn : ‖n‖ = 1) (h : ip e n = 0) (w : ℂ) : ip e (-n ^ 2 * conj w) = ip e w := by
  rw [refl_form hn, ip_sub_right, ip_mul_right, h]; ring

theorem refl_of {a b n : ℂ} {c : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hn : ‖n‖ = 1) (hab : a ≠ b)
    (h : b - a = (c : ℂ) * n) : b = -n ^ 2 * conj a := by
  have hb' : b = a + (c : ℂ) * n := by rw [← h]; ring
  have hc : c ≠ 0 := by
    rintro rfl
    exact hab (by rw [hb']; simp)
  have h1 := ip_one hb
  rw [hb'] at h1
  simp only [ip_add_left, ip_add_right, ip_mul_left, ip_mul_right, ip_one ha, ip_one hn, ip_comm n a] at h1
  have h2 : c * (c + 2 * ip a n) = 0 := by linear_combination h1
  have h3 : c = -(2 * ip a n) := by
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact absurd h2 hc
    · linarith
  rw [refl_form hn, hb', h3]
  push_cast
  ring

/-- supporting direction -/
def Spt (G : Set ℂ) (z n : ℂ) : Prop := ∀ y ∈ G, ip y n ≤ ip z n

theorem uniq_normal {J : Finset Side} {G : Set ℂ} (hG : Smooth J G) {z n n' : ℂ} (hz : z ∈ G) (hn : ‖n‖ = 1)
    (hn' : ‖n'‖ = 1) (h : Spt G z n) (h' : Spt G z n') : n = n' := by
  obtain ⟨τ, hτ, hb⟩ := hG.ball
  obtain ⟨c, hc, hcb⟩ := hb z hz
  have key : ∀ n : ℂ, ‖n‖ = 1 → Spt G z n → z - c = (τ : ℂ) * n := by
    intro n hn h
    have h1 := h (c + (τ : ℂ) * n) (hcb (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hn, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hτ, mul_one]))
    rw [ip_add_left, ip_mul_left, ip_one hn] at h1
    have h2 : ip (z - c) (z - c) ≤ τ ^ 2 := by
      rw [ip_self]; exact pow_le_pow_left₀ (norm_nonneg _) hc 2
    have h3 : ip (z - c - (τ : ℂ) * n) (z - c - (τ : ℂ) * n) ≤ 0 := by
      have h4 : ip (z - c - (τ : ℂ) * n) (z - c - (τ : ℂ) * n) =
          ip (z - c) (z - c) - 2 * τ * (ip z n - ip c n) + τ ^ 2 * ip n n := by
        simp only [ip, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      rw [h4, ip_one hn]
      nlinarith [mul_nonneg hτ.le (sub_nonneg.2 h1)]
    rw [ip_self] at h3
    have h5 : ‖z - c - (τ : ℂ) * n‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  have h1 := (key n hn h).symm.trans (key n' hn' h')
  exact mul_left_cancel₀ (by exact_mod_cast hτ.ne') h1

theorem strict_new {J : Finset Side} {G : Set ℂ} (hG : Smooth J G) {y n : ℂ} (hy : y ∈ G) (hn : ‖n‖ = 1)
    (hin : ∀ j ∈ J, ip y j.1 < j.2) (h : Spt G y n) : ∀ z ∈ G, z ≠ y → ip z n < ip y n := by
  intro z hz hne
  by_contra hge
  push Not at hge
  obtain ⟨j, hj, hj1, hj2⟩ := hG.strict n hn y hy z hz h (fun w hw => (h w hw).trans hge) (Ne.symm hne)
  have := hin j hj
  rw [hj1] at this
  linarith

theorem spt_side {J : Finset Side} {G : Set ℂ} (hG : G ⊆ poly J) {j : Side} (hj : j ∈ J) {z : ℂ}
    (h : ip z j.1 = j.2) : Spt G z j.1 := fun y hy => by rw [h]; exact hG hy j hj

theorem nrm_spec (v : ℕ → ℂ) (i : ℕ) : v (i + 1) - v i = ((‖v (i + 1) - v i‖ : ℝ) : ℂ) * nrm v i := by
  unfold nrm
  by_cases h : v (i + 1) - v i = 0
  · rw [h]; simp
  · rw [← mul_assoc, mul_inv_cancel₀, one_mul]
    exact_mod_cast norm_ne_zero_iff.2 h

theorem nrm_unit {v : ℕ → ℂ} {i : ℕ} (h : v i ≠ v (i + 1)) : ‖nrm v i‖ = 1 := by
  have h1 : ‖v (i + 1) - v i‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm)
  unfold nrm
  rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h1]

theorem nrm_ip (v : ℕ → ℂ) (i : ℕ) (x y : ℂ) :
    ip (v i - v (i + 1)) (y - x) = ‖v (i + 1) - v i‖ * (ip x (nrm v i) - ip y (nrm v i)) := by
  have h : v i - v (i + 1) = -(((‖v (i + 1) - v i‖ : ℝ) : ℂ) * nrm v i) := by
    rw [← nrm_spec]; ring
  rw [h, ip_neg_left, ip_mul_left, ip_sub_right, ip_comm x, ip_comm y]
  ring

theorem nrm_refl {v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) {i : ℕ} (h : v i ≠ v (i + 1)) :
    v (i + 1) = -(nrm v i) ^ 2 * conj (v i) :=
  refl_of (hu i) (hu (i + 1)) (nrm_unit h) h (nrm_spec v i)

theorem cp_spt {G : Set ℂ} {d : ℕ → St} {k : ℕ} {p v : ℕ → ℂ} (h : CP G d k p v) {i : ℕ}
    (hi : v i ≠ v (i + 1)) : Spt G (p (i + 1)) (nrm v i) := by
  intro y hy
  have h1 := h.force i y hy
  rw [nrm_ip] at h1
  have h2 : 0 < ‖v (i + 1) - v i‖ := norm_pos_iff.2 (sub_ne_zero.2 hi.symm)
  have := nonneg_of_mul_nonneg_right h1 h2
  linarith

theorem force_of {G : Set ℂ} {v : ℕ → ℂ} {i : ℕ} {x : ℂ} (h : v i = v (i + 1) ∨ Spt G x (nrm v i)) :
    ∀ y ∈ G, 0 ≤ ip (v i - v (i + 1)) (y - x) := by
  intro y hy
  rcases h with h | h
  · rw [h, sub_self]; simp [ip]
  · rw [nrm_ip]
    exact mul_nonneg (norm_nonneg _) (sub_nonneg.2 (h y hy))

theorem nrm_lim {V : ℕ → ℕ → ℂ} {v : ℕ → ℂ} (hV : ∀ i, Tendsto (fun m => V m i) atTop (𝓝 (v i))) {i : ℕ}
    (h : v i ≠ v (i + 1)) : Tendsto (fun m => nrm (V m) i) atTop (𝓝 (nrm v i)) := by
  have h1 := (hV (i + 1)).sub (hV i)
  have h2 : ((‖v (i + 1) - v i‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm)
  exact (((Complex.continuous_ofReal.tendsto _).comp h1.norm).inv₀ h2).mul h1

open Classical in
/-- transported normals -/
noncomputable def nu (v : ℕ → ℂ) : ℕ → ℂ
  | 0 => Complex.I * v 0
  | i + 1 => if v i = v (i + 1) then nu v i else -(nrm v i) ^ 2 * conj (nu v i)

theorem nu_pm {v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) : ∀ i, nu v i = Complex.I * v i ∨ nu v i = -(Complex.I * v i) := by
  intro i
  induction i with
  | zero => left; rfl
  | succ i ih =>
    by_cases h : v i = v (i + 1)
    · rw [nu, if_pos h, ← h]; exact ih
    · have h1 := nrm_refl hu h
      rw [nu, if_neg h]
      rcases ih with ih | ih
      · right
        rw [ih, h1]
        simp only [map_mul, Complex.conj_I]
        ring
      · left
        rw [ih, h1]
        simp only [map_mul, map_neg, Complex.conj_I]
        ring

theorem ip_I (a : ℂ) : ip a (Complex.I * a) = 0 := by
  simp only [ip, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

theorem nu_perp {v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) (i : ℕ) : ip (v i) (nu v i) = 0 := by
  rcases nu_pm hu i with h | h
  · rw [h, ip_I]
  · rw [h, ip_neg_right, ip_I, neg_zero]

theorem nu_unit {v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) (i : ℕ) : ‖nu v i‖ = 1 := by
  rcases nu_pm hu i with h | h
  · rw [h, norm_mul, Complex.norm_I, hu, one_mul]
  · rw [h, norm_neg, norm_mul, Complex.norm_I, hu, one_mul]

/-- vectors orthogonal to the same unit vector are parallel -/
theorem perp_par {a w w' : ℂ} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (h : ip a w = 0) (h' : ip a w' = 0) :
    w' = ((ip w' w : ℝ) : ℂ) * w := by
  have A := unit_sq ha
  have W := unit_sq hw
  simp only [ip] at h h'
  have D : w'.re * w.im - w'.im * w.re = 0 := by
    have h1 : a.re * (w'.re * w.im - w'.im * w.re) = 0 := by linear_combination w.im * h' - w'.im * h
    have h2 : a.im * (w'.re * w.im - w'.im * w.re) = 0 := by linear_combination w'.re * h - w.re * h'
    linear_combination a.re * h1 + a.im * h2 - (w'.re * w.im - w'.im * w.re) * A
  apply Complex.ext
  · simp only [ip, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination -w'.re * W + w.im * D
  · simp only [ip, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination -w'.im * W - w.re * D

/-- step length -/
def len (d : ℕ → St) (p v : ℕ → ℂ) (i : ℕ) : ℝ := ip (p (i + 1) + la (d i) - p i) (v i)

theorem step_len {F : Set ℂ} {d : ℕ → St} {k : ℕ} {p v : ℕ → ℂ} (h : CP F d k p v) (i : ℕ) :
    0 < len d p v i ∧ p (i + 1) + la (d i) - p i = ((len d p v i : ℝ) : ℂ) * v i := by
  obtain ⟨r, hr, h1⟩ := h.step i
  have h2 : len d p v i = r := by
    unfold len
    rw [h1, ip_mul_left, ip_one (h.unit i), mul_one]
  rw [h2]
  exact ⟨hr, h1⟩

theorem new_per {J : Finset Side} {k : ℕ} {p v : ℕ → ℂ} (hp : ∀ i, p (i + k) = p i) (hv : ∀ i, v (i + k) = v i) :
    Function.Periodic (New J p v) k := by
  intro i
  unfold New
  rw [show i + k + 1 = i + 1 + k by ring, hp, hv, hv]

theorem graze_per {J : Finset Side} {k : ℕ} {p v : ℕ → ℂ} (hp : ∀ i, p (i + k) = p i) (hv : ∀ i, v (i + k) = v i) :
    Function.Periodic (Graze J p v) k := by
  intro i
  unfold Graze
  rw [show i + k + 1 = i + 1 + k by ring, hp, hv, hv]

theorem ev_all {k : ℕ} (hk : 0 < k) {Φ : ℕ → ℕ → Prop} (hper : ∀ m, Function.Periodic (Φ m) k)
    (h : ∀ i < k, ∀ᶠ m in atTop, Φ m i) : ∀ᶠ m in atTop, ∀ i, Φ m i := by
  have h1 : ∀ᶠ m in atTop, ∀ i ∈ Finset.range k, Φ m i :=
    (Filter.eventually_all_finset _).2 fun i hi => h i (Finset.mem_range.1 hi)
  filter_upwards [h1] with m hm i
  rw [← (hper m).map_mod_nat i]
  exact hm _ (Finset.mem_range.2 (Nat.mod_lt _ hk))

theorem freq_lim {f : ℕ → ℝ} {L c : ℝ} (h : Tendsto f atTop (𝓝 L)) (hf : ∃ᶠ m in atTop, f m = c) : L = c := by
  by_contra hne
  exact hf (h.eventually_ne hne)

theorem near_below {P : ℕ → Prop} (i : ℕ) (h : ∃ s < i, P s) : ∃ s < i, P s ∧ ∀ j, s < j → j < i → ¬ P j := by
  induction i with
  | zero => obtain ⟨s, hs, _⟩ := h; omega
  | succ i ih =>
    by_cases hi : P i
    · exact ⟨i, by omega, hi, fun j h1 h2 => by omega⟩
    · obtain ⟨s, hs, hP⟩ := h
      have hsi : s ≠ i := by rintro rfl; exact hi hP
      obtain ⟨s', h1, h2, h3⟩ := ih ⟨s, by omega, hP⟩
      refine ⟨s', by omega, h2, fun j h4 h5 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h5 with h6 | h6
      · exact h3 j h4 h6
      · rw [h6]; exact hi

theorem near_above {P : ℕ → Prop} (i : ℕ) (h : ∃ s, i < s ∧ P s) : ∃ s, i < s ∧ P s ∧ ∀ j, i < j → j < s → ¬ P j := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun j h1 h2 h3 => ?_⟩
  exact Nat.find_min h h2 ⟨h1, h3⟩

theorem chain {e ν u : ℕ → ℂ} {r : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (h1 : ∀ j, a ≤ j → j ≤ b → ip (e (j + 1)) (ν j) = ip (e j) (ν j) + r j * ip (u j) (ν j))
    (h2 : ∀ j, a ≤ j → j < b → ip (e (j + 1)) (ν (j + 1)) = ip (e (j + 1)) (ν j) ∧
      ip (u (j + 1)) (ν (j + 1)) = ip (u j) (ν j)) :
    ∀ i, a ≤ i → i ≤ b → ip (u i) (ν i) = ip (u a) (ν a) ∧
      ip (e (i + 1)) (ν i) = ip (e a) (ν a) + (∑ j ∈ Finset.Ico a (i + 1), r j) * ip (u a) (ν a) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _
    refine ⟨rfl, ?_⟩
    rw [h1 a le_rfl hab, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
  | succ i hi ih =>
    intro hib
    obtain ⟨h3, h4⟩ := ih (by omega)
    obtain ⟨h5, h6⟩ := h2 i hi (by omega)
    refine ⟨h6.trans h3, ?_⟩
    rw [h1 (i + 1) (by omega) hib, h5, h4, h6, h3, Finset.sum_Ico_succ_top (by omega : a ≤ i + 1)]
    ring

theorem choose_dd {y0 y1 y2 n0 n1 n2 : ℂ} {R1 R2 : ℝ} (hR1 : 0 < R1) (hR2 : 0 < R2) (h0 : ‖n0‖ = 1)
    (h1 : ‖n1‖ = 1) (h2 : ‖n2‖ = 1) (hne : y1 = y0 → n0 ≠ n1) :
    ∃ dd : ℂ → ℂ, ip (dd y1) n1 ≠ 0 ∧
      (R1 + R2) * ip (dd y0) n0 ≠ R2 * ip (dd y1) n1 + R1 * ip (dd y2) n2 := by
  have z0 : ∀ n, ip 0 n = 0 := fun n => by simp [ip]
  have key : ∃ dd : ℂ → ℂ, (R1 + R2) * ip (dd y0) n0 - (R2 * ip (dd y1) n1 + R1 * ip (dd y2) n2) ≠ 0 := by
    by_cases e1 : y1 = y0
    · by_cases e2 : y2 = y0
      · refine ⟨fun _ => n0, ?_⟩
        have h3 : ip n0 n1 < 1 := by
          by_contra h
          exact hne e1 (unit_eq h0 h1 (not_lt.1 h))
        have h4 : ip n0 n2 ≤ 1 := by
          have := ip_le n0 n2
          rwa [h0, h2, one_mul] at this
        have h5 : 0 < (R1 + R2) * ip n0 n0 - (R2 * ip n0 n1 + R1 * ip n0 n2) := by
          rw [ip_one h0]
          nlinarith [mul_pos hR2 (sub_pos.2 h3), mul_nonneg hR1.le (sub_nonneg.2 h4)]
        exact h5.ne'
      · refine ⟨fun y => if y = y2 then n2 else 0, ?_⟩
        have e3 : y1 ≠ y2 := by rw [e1]; exact Ne.symm e2
        simp only [if_neg (Ne.symm e2), if_neg e3, if_true, z0, ip_one h2]
        intro h; linarith
    · by_cases e2 : y2 = y0
      · refine ⟨fun y => if y = y1 then n1 else 0, ?_⟩
        have e3 : y2 ≠ y1 := by rw [e2]; exact Ne.symm e1
        simp only [if_neg (Ne.symm e1), if_neg e3, if_true, z0, ip_one h1]
        intro h; linarith
      · refine ⟨fun y => if y = y0 then n0 else 0, ?_⟩
        simp only [if_neg e1, if_neg e2, if_true, z0, ip_one h0]
        intro h; linarith
  obtain ⟨d2, hd2⟩ := key
  by_cases c1 : ip (d2 y1) n1 = 0
  · by_cases c2 : (R1 + R2) * ip n1 n0 - (R2 * ip n1 n1 + R1 * ip n1 n2) = 0
    · refine ⟨fun y => n1 + d2 y, ?_, fun h => hd2 ?_⟩
      · rw [ip_add_left, c1, ip_one h1]; norm_num
      · simp only [ip_add_left] at h
        linear_combination h - c2
    · refine ⟨fun _ => n1, ?_, fun h => c2 (by linear_combination h)⟩
      show ip n1 n1 ≠ 0
      rw [ip_one h1]; norm_num
  · exact ⟨d2, c1, fun h => hd2 (by linear_combination h)⟩


theorem no_spt_ball {G : Set ℂ} {x n : ℂ} {ε : ℝ} (hε : 0 < ε) (h : Metric.ball x ε ⊆ G) (hn : ‖n‖ = 1) :
    ¬ Spt G x n := by
  intro hs
  have h1 := hs (x + ((ε / 2 : ℝ) : ℂ) * n) (h (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hn, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith), mul_one]
    linarith))
  rw [ip_add_left, ip_mul_left, ip_one hn] at h1
  linarith

theorem open_in (J : Finset Side) : IsOpen {z : ℂ | ∀ j ∈ J, ip z j.1 < j.2} := by
  have h : {z : ℂ | ∀ j ∈ J, ip z j.1 < j.2} = ⋂ j ∈ J, {z : ℂ | ip z j.1 < j.2} := by
    ext z; simp
  rw [h]
  exact isOpen_biInter_finset fun j _ => isOpen_lt (ip_cont j.1) continuous_const

theorem ball_in {J : Finset Side} {x z : ℂ} {r : ℝ} (h : ∀ j ∈ J, ip x j.1 < j.2) (hx : x ∈ Metric.ball z r) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ poly J ∩ Metric.ball z r := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 ((open_in J).inter Metric.isOpen_ball) x ⟨h, hx⟩
  exact ⟨ε, hε, fun y hy => ⟨fun j hj => ((h1 hy).1 j hj).le, (h1 hy).2⟩⟩

/-- a point near x on the line in direction w that is strictly inside all half planes -/
theorem zpt (A : Finset Side) (x w : ℂ) (hle : ∀ a ∈ A, ip x a.1 ≤ a.2)
    (hsame : ∀ a ∈ A, ∀ a' ∈ A, ip x a.1 = a.2 → ip x a'.1 = a'.2 → a.1 = a'.1)
    (hne : ∀ a ∈ A, ip x a.1 = a.2 → ip w a.1 ≠ 0) :
    ∃ t : ℝ, ∀ a ∈ A, ip (x + (t : ℂ) * w) a.1 < a.2 := by
  have h1 : ∃ σ : ℝ, ∀ a ∈ A, ip x a.1 = a.2 → σ * ip w a.1 < 0 := by
    by_cases h : ∃ a ∈ A, ip x a.1 = a.2
    · obtain ⟨a, ha, h2⟩ := h
      refine ⟨-ip w a.1, fun a' ha' h3 => ?_⟩
      rw [← hsame a ha a' ha' h2 h3]
      have := mul_self_pos.2 (hne a ha h2)
      linarith
    · exact ⟨0, fun a ha h2 => absurd ⟨a, ha, h2⟩ h⟩
  obtain ⟨σ, hσ⟩ := h1
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ A, ip x a.1 + t * (σ * ip w a.1) < a.2 := by
    refine (Filter.eventually_all_finset _).2 fun a ha => ?_
    by_cases h3 : ip x a.1 = a.2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have := mul_neg_of_pos_of_neg (show (0 : ℝ) < t from ht) (hσ a ha h3)
      linarith
    · have h4 : ip x a.1 < a.2 := lt_of_le_of_ne (hle a ha) h3
      have h5 : Continuous fun t : ℝ => ip x a.1 + t * (σ * ip w a.1) := by fun_prop
      have h6 : ∀ᶠ t : ℝ in 𝓝 0, ip x a.1 + t * (σ * ip w a.1) < a.2 :=
        h5.continuousAt.eventually_lt continuousAt_const (by simpa using h4)
      exact h6.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht⟩ := h2.exists
  refine ⟨t * σ, fun a ha => ?_⟩
  rw [ip_add_left, ip_mul_left]
  have := ht a ha
  linarith [mul_assoc t σ (ip w a.1)]

theorem graze_spt {J : Finset Side} {G : Set ℂ} (hJ : ∀ j ∈ J, ‖j.1‖ = 1) (hG : G ⊆ poly J) {d : ℕ → St} {k : ℕ}
    {p v : ℕ → ℂ} (h : CP G d k p v) {i : ℕ} (hg : Graze J p v i) :
    ∃ n : ℂ, ‖n‖ = 1 ∧ ip (v i) n = 0 ∧ Spt G (p (i + 1)) n := by
  obtain ⟨_, ⟨j, hj, h1, h2⟩ | ⟨r, hr, h1, h2⟩⟩ := hg
  · exact ⟨j.1, hJ j hj, h1, spt_side hG hj h2⟩
  · refine ⟨nrm v r, nrm_unit hr.1, ?_, by rw [h1]; exact cp_spt h hr.1⟩
    have h3 : v r - v (r + 1) = -(((‖v (r + 1) - v r‖ : ℝ) : ℂ) * nrm v r) := by
      rw [← nrm_spec]; ring
    rw [h3, ip_neg_right, ip_mul_right] at h2
    have h4 : ‖v (r + 1) - v r‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hr.1.symm)
    exact (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left h4

theorem nosupp {Gs : ℕ → Set ℂ} {x c : ℕ → ℂ} {x0 c0 : ℂ} (hx : Tendsto x atTop (𝓝 x0))
    (hc : Tendsto c atTop (𝓝 c0)) {T r : ℝ} (hr : 0 < r)
    (hb : ∀ᶠ m in atTop, Metric.ball (x0 + (T : ℂ) * c0) r ⊆ Gs m) :
    ∀ᶠ m in atTop, ∀ n : ℂ, ‖n‖ = 1 → ip (c m) n = 0 → ¬ Spt (Gs m) (x m) n := by
  have h1 : Tendsto (fun m => x m + (T : ℂ) * c m) atTop (𝓝 (x0 + (T : ℂ) * c0)) :=
    hx.add (hc.const_mul _)
  have h2 := h1.eventually (Metric.ball_mem_nhds _ (half_pos hr))
  filter_upwards [hb, h2] with m h3 h4 n hn h5 h6
  have h7 : Metric.ball (x m + (T : ℂ) * c m) (r / 2) ⊆ Gs m := by
    intro y hy
    refine h3 ?_
    rw [Metric.mem_ball] at hy ⊢
    linarith [dist_triangle y (x m + (T : ℂ) * c m) (x0 + (T : ℂ) * c0)]
  refine no_spt_ball (half_pos hr) h7 hn fun y hy => ?_
  rw [ip_add_left, ip_mul_left, h5, mul_zero, add_zero]
  exact h6 y hy

/-- two paths with the same directions in the same body -/
theorem delta {Q : Set ℂ} {d : ℕ → St} {k : ℕ} (hk : 0 < k) {p v q : ℕ → ℂ} (h : CP Q d k p v) (h' : CP Q d k q v)
    {r : ℕ} (hr : q (r + 1) = p (r + 1)) :
    (∀ i, ∃ t : ℝ, q i - p i = (t : ℂ) * v i) ∧ ∀ i, v i ≠ v (i + 1) → q (i + 1) = p (i + 1) := by
  have hn : ∀ i, v i ≠ v (i + 1) → ip (q (i + 1) - p (i + 1)) (nrm v i) = 0 := by
    intro i hi
    have h1 := cp_spt h hi _ (h'.mem (i + 1))
    have h2 := cp_spt h' hi _ (h.mem (i + 1))
    rw [ip_sub_left]
    linarith
  have hs : ∀ i, q (i + 1) - p (i + 1) = (q i - p i) + ((len d q v i - len d p v i : ℝ) : ℂ) * v i := by
    intro i
    have h1 := (step_len h i).2
    have h2 := (step_len h' i).2
    push_cast
    linear_combination h2 - h1
  have h0 : ∀ i, ip (q i - p i) (Complex.I * v i) = 0 → ip (q (i + 1) - p (i + 1)) (Complex.I * v (i + 1)) = 0 := by
    intro i hi
    have h1 : ip (q (i + 1) - p (i + 1)) (Complex.I * v i) = 0 := by
      rw [hs i, ip_add_left, ip_mul_left, hi, ip_I]; ring
    by_cases h2 : v i = v (i + 1)
    · rw [← h2]; exact h1
    · have h3 : Complex.I * v (i + 1) = -(-(nrm v i) ^ 2 * conj (Complex.I * v i)) := by
        rw [nrm_refl h.unit h2]
        simp only [map_mul, Complex.conj_I]
        ring
      rw [h3, ip_neg_right, refl_perp (nrm_unit h2) (hn i h2), h1, neg_zero]
  have h00 : ∀ n, ip (q (r + 1 + n) - p (r + 1 + n)) (Complex.I * v (r + 1 + n)) = 0 := by
    intro n
    induction n with
    | zero => rw [add_zero, hr, sub_self]; simp [ip]
    | succ n ih => exact h0 _ ih
  have hall : ∀ i, ip (q i - p i) (Complex.I * v i) = 0 := by
    intro i
    have hp : Function.Periodic (fun i => ip (q i - p i) (Complex.I * v i)) k := by
      intro i
      show ip (q (i + k) - p (i + k)) (Complex.I * v (i + k)) = _
      rw [h.perp, h'.perp, h.perv]
    have h1 := hp.nat_mul (r + 1) i
    have h2 : i + (r + 1) * k = r + 1 + (i + (r + 1) * (k - 1)) := by
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    have h3 := h00 (i + (r + 1) * (k - 1))
    rw [← h2] at h3
    simp only [Nat.cast_id] at h1
    exact h1.symm.trans h3
  have hpar : ∀ i, ∃ t : ℝ, q i - p i = (t : ℂ) * v i := by
    intro i
    refine ⟨ip (q i - p i) (v i), perp_par (a := Complex.I * v i) ?_ (h.unit i) ?_ ?_⟩
    · rw [norm_mul, Complex.norm_I, h.unit, one_mul]
    · rw [ip_comm, ip_I]
    · rw [ip_comm, hall]
  refine ⟨hpar, fun i hi => ?_⟩
  obtain ⟨t, ht⟩ := hpar (i + 1)
  have h1 := hn i hi
  rw [ht, ip_mul_left] at h1
  have h2 : ip (v (i + 1)) (nrm v i) ≠ 0 := by
    intro h3
    have h4 : ip (v (i + 1)) (v (i + 1) - v i) = 0 := by rw [nrm_spec, ip_mul_right, h3, mul_zero]
    rw [ip_sub_right, ip_one (h.unit (i + 1))] at h4
    exact hi (unit_eq (h.unit i) (h.unit (i + 1)) (by rw [ip_comm]; linarith))
  have h3 : t = 0 := (mul_eq_zero.1 h1).resolve_right h2
  rw [h3] at ht
  exact sub_eq_zero.1 (by rw [ht]; simp)

theorem len_sum {Q Q' : Set ℂ} {d : ℕ → St} {k k' : ℕ} {p v q : ℕ → ℂ} (h : CP Q d k p v) (h' : CP Q' d k' q v)
    (h1 : ∀ i, v i ≠ v (i + 1) → q (i + 1) = p (i + 1)) {a b : ℕ} (hab : a ≤ b) (ha : q a = p a) (hb : q b = p b) :
    ∑ j ∈ Finset.Ico a b, len d q v j = ∑ j ∈ Finset.Ico a b, len d p v j := by
  have h2 : ∀ i, ip (q (i + 1) - p (i + 1)) (v (i + 1)) = ip (q i - p i) (v i) + len d q v i - len d p v i := by
    intro i
    have h3 : ip (q (i + 1) - p (i + 1)) (v (i + 1)) = ip (q (i + 1) - p (i + 1)) (v i) := by
      by_cases h4 : v i = v (i + 1)
      · rw [← h4]
      · rw [h1 i h4, sub_self]; simp [ip]
    rw [h3]
    unfold len
    simp only [ip_sub_left, ip_add_left]
    ring
  have h3 : ∀ b, a ≤ b → ∑ j ∈ Finset.Ico a b, len d q v j =
      ∑ j ∈ Finset.Ico a b, len d p v j + ip (q b - p b) (v b) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => rw [ha, sub_self]; simp [ip]
    | succ b hb ih =>
      rw [Finset.sum_Ico_succ_top hb, Finset.sum_Ico_succ_top hb, ih, h2]
      ring
  rw [h3 b hab, hb, sub_self]
  simp [ip]

/-- the perturbed paths -/
structure Pert (J : Finset Side) (c : ℝ) (d : ℕ → St) (k : ℕ) (p v : ℕ → ℂ) (dd : ℂ → ℂ) (Gs : ℕ → Set ℂ)
    (ρ : ℕ → ℝ) (P V : ℕ → ℕ → ℂ) (q : ℕ → ℂ) : Prop where
  rpos : ∀ m, 0 < ρ m
  rlim : Tendsto ρ atTop (𝓝 0)
  bod : ∀ m, Bod J c (Gs m)
  cp : ∀ m, CP (Gs m) d k (P m) (V m)
  qlim : ∀ i, Tendsto (fun m => P m i) atTop (𝓝 (q i))
  vlim : ∀ i, Tendsto (fun m => V m i) atTop (𝓝 (v i))
  qcp : ∃ Q, CP Q d k q v
  par : ∀ i, ∃ t : ℝ, q i - p i = (t : ℂ) * v i
  fix : ∀ i, v i ≠ v (i + 1) → q (i + 1) = p (i + 1)
  corner : ∀ r, New J p v r → ∃ C : ℝ, ∀ᶠ m in atTop,
    ‖P m (r + 1) - (p (r + 1) + (ρ m : ℂ) * dd (p (r + 1)))‖ ≤ C * ρ m ^ 2
  old : ∀ i, v i ≠ v (i + 1) → ¬ New J p v i → ∀ᶠ m in atTop, nrm (V m) i = nrm v i ∧
    ip (P m (i + 1)) (nrm v i) = ip (p (i + 1)) (nrm v i) ∧ ¬ New J (P m) (V m) i
  inner : ∀ i < k, v i = v (i + 1) → ¬ Graze J p v i → ∃ r T : ℝ, 0 < r ∧
    ∀ᶠ m in atTop, Metric.ball (q (i + 1) + (T : ℂ) * v i) r ⊆ Gs m


/-- at a point of a smooth body at most one side is active -/
theorem one_act {J : Finset Side} (hJ : GoodJ J) {G : Set ℂ} (hG : Smooth J G) {z : ℂ} (hz : z ∈ G) :
    OneAct J z := by
  intro j hj j' hj' h h'
  have h1 := uniq_normal hG hz (hJ.unit j hj) (hJ.unit j' hj') (spt_side hG.sub hj h) (spt_side hG.sub hj' h')
  exact hJ.inj j hj j' hj' (by rw [← h, ← h', h1])

/-- a visit with a force that is not new is on a side, and the force is normal to it -/
theorem old_side {J : Finset Side} (hJ : GoodJ J) {G : Set ℂ} (hG : Smooth J G) {d : ℕ → St} {k : ℕ}
    {p v : ℕ → ℂ} (h : CP G d k p v) {i : ℕ} (hi : v i ≠ v (i + 1)) (hn : ¬ New J p v i) :
    ∃ j ∈ J, ip (p (i + 1)) j.1 = j.2 ∧ j.1 = nrm v i := by
  have h1 : ∃ j ∈ J, j.2 ≤ ip (p (i + 1)) j.1 := by
    by_contra hc
    push Not at hc
    exact hn ⟨hi, hc⟩
  obtain ⟨j, hj, h2⟩ := h1
  have h3 : ip (p (i + 1)) j.1 = j.2 := le_antisymm (hG.sub (h.mem _) j hj) h2
  exact ⟨j, hj, h3, uniq_normal hG (h.mem _) (hJ.unit j hj) (nrm_unit hi) (spt_side hG.sub hj h3) (cp_spt h hi)⟩

/-- the normal of a new bounce depends only on its point -/
theorem nn_exists {J : Finset Side} {G : Set ℂ} (hG : Smooth J G) {d : ℕ → St} {k : ℕ}
    {p v : ℕ → ℂ} (h : CP G d k p v) : ∃ nn : ℂ → ℂ, ∀ r, New J p v r → nn (p (r + 1)) = nrm v r := by
  have h1 : ∀ y : ℂ, ∃ n : ℂ, ∀ r, New J p v r → p (r + 1) = y → n = nrm v r := by
    intro y
    by_cases hy : ∃ r, New J p v r ∧ p (r + 1) = y
    · obtain ⟨s, hs, rfl⟩ := hy
      refine ⟨nrm v s, fun r hr e => ?_⟩
      have h2 := cp_spt h hr.1
      rw [e] at h2
      exact uniq_normal hG (h.mem (s + 1)) (nrm_unit hs.1) (nrm_unit hr.1) (cp_spt h hs.1) h2
    · exact ⟨0, fun r hr e => absurd ⟨r, hr, e⟩ hy⟩
  choose nn hnn using h1
  exact ⟨nn, fun r hr => hnn _ r hr rfl⟩

/-- the inner point z of a straight visit that is no graze -/
theorem z_exists {J : Finset Side} (hJ : GoodJ J) {G : Set ℂ} (hG : Smooth J G) {d : ℕ → St} {k : ℕ}
    {p v : ℕ → ℂ} (h : CP G d k p v) {Y : Finset ℂ} {nn : ℂ → ℂ}
    (hY : ∀ y ∈ Y, ∃ r, New J p v r ∧ p (r + 1) = y) (hnn : ∀ r, New J p v r → nn (p (r + 1)) = nrm v r)
    {i : ℕ} (hi : v i = v (i + 1)) (hg : ¬ Graze J p v i) :
    ∃ t : ℝ, (∀ j ∈ J, ip (p (i + 1) + (t : ℂ) * v i) j.1 < j.2) ∧
      ∀ y ∈ Y, ip (p (i + 1) + (t : ℂ) * v i) (nn y) < ip y (nn y) := by
  classical
  have hsp : ∀ a ∈ J ∪ Y.image (fun y => ((nn y, ip y (nn y)) : Side)), ‖a.1‖ = 1 ∧ (∀ x ∈ G, ip x a.1 ≤ a.2) ∧
      (ip (p (i + 1)) a.1 = a.2 → ip (v i) a.1 ≠ 0) := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact ⟨hJ.unit a ha, fun x hx => hG.sub hx a ha, fun h1 h2 => hg ⟨hi, Or.inl ⟨a, ha, h2, h1⟩⟩⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨r, hr, rfl⟩ := hY y hy
      have h2 : Spt G (p (r + 1)) (nrm v r) := cp_spt h hr.1
      show ‖nn (p (r + 1))‖ = 1 ∧ (∀ x ∈ G, ip x (nn (p (r + 1))) ≤ ip (p (r + 1)) (nn (p (r + 1)))) ∧
        (ip (p (i + 1)) (nn (p (r + 1))) = ip (p (r + 1)) (nn (p (r + 1))) → ip (v i) (nn (p (r + 1))) ≠ 0)
      rw [hnn r hr]
      refine ⟨nrm_unit hr.1, h2, fun h3 h4 => hg ⟨hi, Or.inr ⟨r, hr, ?_, ?_⟩⟩⟩
      · by_contra hne
        exact (strict_new hG (h.mem (r + 1)) (nrm_unit hr.1) hr.2 h2 _ (h.mem (i + 1)) hne).ne h3
      · have h5 : v r - v (r + 1) = -(((‖v (r + 1) - v r‖ : ℝ) : ℂ) * nrm v r) := by
          rw [← nrm_spec]; ring
        rw [h5, ip_neg_right, ip_mul_right, h4]; ring
  obtain ⟨t, ht⟩ := zpt _ (p (i + 1)) (v i) (fun a ha => (hsp a ha).2.1 _ (h.mem _))
    (fun a ha a' ha' h1 h2 => uniq_normal hG (h.mem (i + 1)) (hsp a ha).1 (hsp a' ha').1
      (fun x hx => by rw [h1]; exact (hsp a ha).2.1 x hx) (fun x hx => by rw [h2]; exact (hsp a' ha').2.1 x hx))
    (fun a ha => (hsp a ha).2.2)
  exact ⟨t, fun j hj => ht j (Finset.mem_union_left _ hj), fun y hy =>
    ht (nn y, ip y (nn y)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))⟩

/-- the path is critical in the limit body -/
theorem cp_Q {J : Finset Side} (hJ : GoodJ J) {G Q : Set ℂ} (hG : Smooth J G) {d : ℕ → St} {k : ℕ} (hk : 0 < k)
    {p v : ℕ → ℂ} (h : CP G d k p v) (hQ : Q ⊆ poly J) (hmem : ∀ i, p (i + 1) ∈ Q)
    (hnew : ∀ r, New J p v r → Spt Q (p (r + 1)) (nrm v r)) : CP Q d k p v where
  mem := fun i => by
    have h1 := hmem (i + k - 1)
    rw [show i + k - 1 + 1 = i + k by omega, h.perp] at h1
    exact h1
  unit := h.unit
  step := h.step
  force := fun i => force_of (by
    by_cases hi : v i = v (i + 1)
    · exact Or.inl hi
    · right
      by_cases hn : New J p v i
      · exact hnew i hn
      · obtain ⟨j, hj, h1, h2⟩ := old_side hJ hG h hi hn
        rw [← h2]
        exact spt_side hQ hj h1)
  perp := h.perp
  perv := h.perv

theorem ne_ev {V : ℕ → ℕ → ℂ} {v : ℕ → ℂ} (hV : ∀ i, Tendsto (fun m => V m i) atTop (𝓝 (v i))) {i : ℕ}
    (h : v i ≠ v (i + 1)) : ∀ᶠ m in atTop, V m i ≠ V m (i + 1) := by
  filter_upwards [((hV i).sub (hV (i + 1))).eventually_ne (sub_ne_zero.2 h)] with m hm
  exact sub_ne_zero.1 hm

/-- points of support near an old side are on this side -/
theorem old_ev {J : Finset Side} (hJ : GoodJ J) {Gs : ℕ → Set ℂ} (hS : ∀ m, Smooth J (Gs m)) {x n : ℕ → ℂ} {x0 : ℂ}
    (hx0 : x0 ∈ poly J) (h1 : OneAct J x0) {j : Side} (hj : j ∈ J) (h0 : ip x0 j.1 = j.2)
    (hx : Tendsto x atTop (𝓝 x0)) (hxG : ∀ m, x m ∈ Gs m)
    (hn : ∀ᶠ m in atTop, ‖n m‖ = 1 ∧ Spt (Gs m) (x m) (n m)) {r : ℝ} (hr : 0 < r)
    (hb : ∀ᶠ m in atTop, poly J ∩ Metric.ball x0 r ⊆ Gs m) :
    ∀ᶠ m in atTop, ip (x m) j.1 = j.2 ∧ n m = j.1 := by
  have h2 : ∀ᶠ m in atTop, ∀ j' ∈ J, j' ≠ j → ip (x m) j'.1 < j'.2 := by
    refine (Filter.eventually_all_finset _).2 fun j' hj' => ?_
    by_cases e : j' = j
    · exact Filter.Eventually.of_forall fun m hm => absurd e hm
    · have h3 : ip x0 j'.1 < j'.2 := lt_of_le_of_ne (hx0 j' hj') fun h4 => e (h1 j' hj' j hj h4 h0)
      have h4 : Tendsto (fun m => ip (x m) j'.1) atTop (𝓝 (ip x0 j'.1)) := ip_lim hx tendsto_const_nhds
      filter_upwards [h4.eventually_lt_const h3] with m hm _ using hm
  have h3 : ∀ᶠ m in atTop, x m ∈ Metric.ball x0 r := hx.eventually (Metric.ball_mem_nhds x0 hr)
  filter_upwards [h2, h3, hn, hb] with m a1 a2 a3 a4
  have a5 : ip (x m) j.1 = j.2 := by
    refine le_antisymm ((hS m).sub (hxG m) j hj) (not_lt.1 fun a6 => ?_)
    have a7 : ∀ j' ∈ J, ip (x m) j'.1 < j'.2 := fun j' hj' => by
      by_cases e : j' = j
      · rw [e]; exact a6
      · exact a1 j' hj' e
    obtain ⟨ε, hε, a8⟩ := ball_in a7 a2
    exact no_spt_ball hε (a8.trans a4) a3.1 a3.2
  exact ⟨a5, uniq_normal (hS m) (hxG m) a3.1 (hJ.unit j hj) a3.2 (spt_side (hS m).sub hj a5)⟩

/-- first order position of a new bounce -/
theorem corner_ev {Gs : ℕ → Set ℂ} {ρ : ℕ → ℝ} {d : ℕ → St} {k : ℕ} {P V : ℕ → ℕ → ℂ} {v : ℕ → ℂ}
    (hP : ∀ m, CP (Gs m) d k (P m) (V m)) (hV : ∀ i, Tendsto (fun m => V m i) atTop (𝓝 (v i))) {r : ℕ}
    (hr : v r ≠ v (r + 1)) {y e : ℂ} {C κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ m in atTop, ∀ n : ℂ, ‖n‖ = 1 → ‖n - nrm v r‖ < κ → ∀ z ∈ Gs m, (∀ w ∈ Gs m, ip w n ≤ ip z n) →
      ‖z - (y + (ρ m : ℂ) * e)‖ ≤ C * ρ m ^ 2) :
    ∀ᶠ m in atTop, ‖P m (r + 1) - (y + (ρ m : ℂ) * e)‖ ≤ C * ρ m ^ 2 := by
  have h2 : ∀ᶠ m in atTop, nrm (V m) r ∈ Metric.ball (nrm v r) κ :=
    (nrm_lim hV hr).eventually (Metric.ball_mem_nhds _ hκ)
  filter_upwards [h, ne_ev hV hr, h2] with m a1 a2 a3
  refine a1 _ (nrm_unit a2) ?_ _ ((hP m).mem _) (cp_spt (hP m) a2)
  rwa [Metric.mem_ball, dist_eq_norm] at a3

theorem pert_exists {J : Finset Side} (hJ : GoodJ J) {d : ℕ → St} {k : ℕ} (hd : Word d k) {c : ℝ} {G : Set ℂ} (hG : Bod J c G)
    {p v : ℕ → ℂ} (h : CP G d k p v) (hnew : ∃ r, New J p v r) (dd : ℂ → ℂ) :
    ∃ Gs ρ P V q, Pert J c d k p v dd Gs ρ P V q := by
  classical
  have hk := hd.pos
  have hS := hG.1
  obtain ⟨nn, hnn⟩ := nn_exists hS h
  have hpp : Function.Periodic (fun i => p (i + 1)) k := by
    intro i
    show p (i + k + 1) = p (i + 1)
    rw [show i + k + 1 = i + 1 + k by ring, h.perp]
  have hper : ∀ i, p (i % k + 1) = p (i + 1) := fun i => hpp.map_mod_nat i
  have hnp : ∀ r, New J p v r → New J p v (r % k) := fun r hr => by
    rw [(new_per h.perp h.perv).map_mod_nat r]; exact hr
  obtain ⟨Y, hYd⟩ : ∃ Y : Finset ℂ, ∀ y, y ∈ Y ↔ ∃ r, New J p v r ∧ p (r + 1) = y := by
    refine ⟨((Finset.range k).filter (New J p v)).image (fun r => p (r + 1)), fun y => ?_⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨r, ⟨_, hr⟩, e⟩
      exact ⟨r, hr, e⟩
    · rintro ⟨r, hr, e⟩
      exact ⟨r % k, ⟨Nat.mod_lt _ hk, hnp r hr⟩, (hper r).trans e⟩
  have hY : ∀ y ∈ Y, y ∈ G ∧ ‖nn y‖ = 1 ∧ (∀ j ∈ J, ip y j.1 < j.2) ∧
      ∀ z ∈ G, z ≠ y → ip z (nn y) < ip y (nn y) := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := (hYd y).1 hy
    rw [hnn r hr]
    exact ⟨h.mem _, nrm_unit hr.1, hr.2, strict_new hS (h.mem _) (nrm_unit hr.1) hr.2 (cp_spt h hr.1)⟩
  have hz : ∀ i, ∃ t : ℝ, v i = v (i + 1) → ¬ Graze J p v i →
      (∀ j ∈ J, ip (p (i + 1) + (t : ℂ) * v i) j.1 < j.2) ∧
        ∀ y ∈ Y, ip (p (i + 1) + (t : ℂ) * v i) (nn y) < ip y (nn y) := by
    intro i
    by_cases hi : v i = v (i + 1) ∧ ¬ Graze J p v i
    · obtain ⟨t, ht⟩ := z_exists hJ hS h (fun y hy => (hYd y).1 hy) hnn hi.1 hi.2
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose t ht using hz
  obtain ⟨S, hSd⟩ : ∃ S : Finset ℂ, ∀ z, z ∈ S ↔ (∃ i, p (i + 1) = z) ∨
      ∃ i, i < k ∧ v i = v (i + 1) ∧ ¬ Graze J p v i ∧ p (i + 1) + (t i : ℂ) * v i = z := by
    refine ⟨(Finset.range k).image (fun i => p (i + 1)) ∪
      ((Finset.range k).filter fun i => v i = v (i + 1) ∧ ¬ Graze J p v i).image
        (fun i => p (i + 1) + (t i : ℂ) * v i), fun z => ?_⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨i, _, e⟩ | ⟨i, ⟨h1, h2, h3⟩, e⟩)
      · exact Or.inl ⟨i, e⟩
      · exact Or.inr ⟨i, h1, h2, h3, e⟩
    · rintro (⟨i, e⟩ | ⟨i, h1, h2, h3, e⟩)
      · exact Or.inl ⟨i % k, Nat.mod_lt _ hk, (hper i).trans e⟩
      · exact Or.inr ⟨i, ⟨h1, h2, h3⟩, e⟩
  have hSS : ∀ z ∈ S, z ∈ poly J ∧ OneAct J z ∧ ∀ y ∈ Y, z = y ∨ ip z (nn y) < ip y (nn y) := by
    intro z hz
    rcases (hSd z).1 hz with ⟨i, rfl⟩ | ⟨i, _, h1, h2, rfl⟩
    · exact ⟨hS.sub (h.mem _), one_act hJ hS (h.mem _), fun y hy =>
        (eq_or_ne _ y).imp_right ((hY y hy).2.2.2 _ (h.mem _))⟩
    · obtain ⟨a, b⟩ := ht i h1 h2
      exact ⟨fun j hj => (a j hj).le, fun j hj j' _ e _ => absurd e (a j hj).ne, fun y hy => Or.inr (b y hy)⟩
  obtain ⟨Q, Gs, ρ, hρ, hρ0, hB, hQ, hYQ, hin, hout, hSQ, C, κ, hκ, hcor⟩ := bodies hJ hG Y nn dd hY S hSS
  have hmem : ∀ i, p (i + 1) ∈ Q := fun i => (hSQ _ ((hSd _).2 (Or.inl ⟨i, rfl⟩))).1
  have hYn : ∀ r, New J p v r → p (r + 1) ∈ Q ∧
      ∀ z ∈ Q, z ≠ p (r + 1) → ip z (nrm v r) < ip (p (r + 1)) (nrm v r) := by
    intro r hr
    have h1 := hYQ _ ((hYd _).2 ⟨r, hr, rfl⟩)
    rwa [hnn r hr] at h1
  have hsm : ∀ m, Gs m ⊆ Metric.closedBall 0 (1 / 4) := fun m => (hB m).1.sub.trans hJ.small
  have hex : ∀ m, ∃ P V, CP (Gs m) d k P V := by
    intro m
    obtain ⟨zs, hzs, _⟩ := hin _ (hmem 0)
    exact cp_exists (hB m).1.compact (hB m).1.convex ⟨_, hzs m⟩ (hsm m) hd
  choose P V hPV using hex
  obtain ⟨φ, hφ, q, v', hq, hqlim, hvlim⟩ := cp_limit hd hsm hPV hin hout
  have hpQ : CP Q d k p v := by
    refine cp_Q hJ hS hk h hQ hmem fun r hr z hzQ => ?_
    rcases eq_or_ne z (p (r + 1)) with e | e
    · rw [e]
    · exact ((hYn r hr).2 z hzQ e).le
  have hvv : v' = v := cp_unique hk hpQ hq
  rw [hvv] at hq hvlim
  have hqn : ∀ r, New J p v r → q (r + 1) = p (r + 1) := by
    intro r hr
    by_contra hne
    exact absurd (cp_spt hq hr.1 _ (hYn r hr).1) (not_le.2 ((hYn r hr).2 _ (hq.mem _) hne))
  obtain ⟨r0, hr0⟩ := hnew
  obtain ⟨hpar, hfix⟩ := delta hk hpQ hq (hqn r0 hr0)
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hcp : ∀ m, CP (Gs (φ m)) d k (P (φ m)) (V (φ m)) := fun m => hPV _
  refine ⟨fun m => Gs (φ m), fun m => ρ (φ m), fun m => P (φ m), fun m => V (φ m), q,
    { rpos := fun m => hρ _
      rlim := hρ0.comp hφt
      bod := fun m => hB _
      cp := hcp
      qlim := hqlim
      vlim := hvlim
      qcp := ⟨Q, hq⟩
      par := hpar
      fix := hfix
      corner := ?_
      old := ?_
      inner := ?_ }⟩
  · intro r hr
    refine ⟨C, corner_ev (Gs := fun m => Gs (φ m)) (ρ := fun m => ρ (φ m)) (P := fun m => P (φ m))
      (V := fun m => V (φ m)) hcp hvlim hr.1 hκ ?_⟩
    filter_upwards [hφt.eventually hcor] with m hm n hn hn' z hz hz'
    exact hm _ ((hYd _).2 ⟨r, hr, rfl⟩) n hn (by rw [hnn r hr]; exact hn') z hz hz'
  · intro i hi hn
    obtain ⟨j, hj, h1, h2⟩ := old_side hJ hS h hi hn
    have hiY : p (i + 1) ∉ Y := fun hy => ((hY _ hy).2.2.1 j hj).ne h1
    obtain ⟨r, hr, hb⟩ := (hSQ _ ((hSd _).2 (Or.inl ⟨i, rfl⟩))).2 hiY
    have hl := hqlim (i + 1)
    rw [hfix i hi] at hl
    have hnor : ∀ᶠ m in atTop, ‖nrm (V (φ m)) i‖ = 1 ∧
        Spt (Gs (φ m)) (P (φ m) (i + 1)) (nrm (V (φ m)) i) := by
      filter_upwards [ne_ev (V := fun m => V (φ m)) hvlim hi] with m hm
      exact ⟨nrm_unit hm, cp_spt (hcp m) hm⟩
    filter_upwards [old_ev hJ (Gs := fun m => Gs (φ m)) (fun m => (hB (φ m)).1) (hS.sub (h.mem _))
      (one_act hJ hS (h.mem _)) hj h1 hl (fun m => (hcp m).mem _) hnor hr (hφt.eventually hb)] with m hm
    refine ⟨hm.2.trans h2, ?_, fun h3 => (h3.2 j hj).ne hm.1⟩
    rw [← h2, hm.1, h1]
  · intro i hi h1 hg
    obtain ⟨a, b⟩ := ht i h1 hg
    obtain ⟨s, hs⟩ := hpar (i + 1)
    have hzY : p (i + 1) + (t i : ℂ) * v i ∉ Y := fun hy => lt_irrefl _ (b _ hy)
    obtain ⟨r, hr, hb⟩ := (hSQ _ ((hSd _).2 (Or.inr ⟨i, hi, h1, hg, rfl⟩))).2 hzY
    obtain ⟨ε, hε, h2⟩ := ball_in a (Metric.mem_ball_self hr)
    refine ⟨ε, t i - s, hε, ?_⟩
    have h3 : q (i + 1) + ((t i - s : ℝ) : ℂ) * v i = p (i + 1) + (t i : ℂ) * v i := by
      rw [← h1] at hs
      push_cast
      linear_combination hs
    rw [h3]
    filter_upwards [hφt.eventually hb] with m hm using h2.trans hm

-- graze part d (this file closes the namespaces itself: --noend)
theorem half_perp {v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) (i : ℕ) : ip (v i + v (i + 1)) (nrm v i) = 0 := by
  unfold nrm
  rw [← Complex.ofReal_inv, ip_mul_right, ip_sub_right, ip_add_left, ip_add_left, ip_one (hu i),
    ip_one (hu (i + 1)), ip_comm (v (i + 1)) (v i)]
  ring

theorem out_ne {v : ℕ → ℂ} (hu : ∀ i, ‖v i‖ = 1) {i : ℕ} (h : v i ≠ v (i + 1)) : ip (v (i + 1)) (nrm v i) ≠ 0 := by
  intro h3
  have h4 : ip (v (i + 1)) (v (i + 1) - v i) = 0 := by rw [nrm_spec, ip_mul_right, h3, mul_zero]
  rw [ip_sub_right, ip_one (hu (i + 1))] at h4
  exact h (unit_eq (hu i) (hu (i + 1)) (by rw [ip_comm]; linarith))

theorem perp_nrm {v : ℕ → ℂ} {x : ℂ} {r : ℕ} (h : v r ≠ v (r + 1)) (h2 : ip x (v r - v (r + 1)) = 0) :
    ip x (nrm v r) = 0 := by
  have h3 : v r - v (r + 1) = -(((‖v (r + 1) - v r‖ : ℝ) : ℂ) * nrm v r) := by
    rw [← nrm_spec]; ring
  rw [h3, ip_neg_right, ip_mul_right] at h2
  have h4 : ‖v (r + 1) - v r‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm)
  exact (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left h4

theorem ip_abs (a b : ℂ) : |ip a b| ≤ ‖a‖ * ‖b‖ := by
  refine abs_le.2 ⟨?_, ip_le a b⟩
  have h := ip_le (-a) b
  rw [ip_neg_left, norm_neg] at h
  linarith

theorem ev_bounce {V : ℕ → ℕ → ℂ} {v : ℕ → ℂ} (hV : ∀ i, Tendsto (fun m => V m i) atTop (𝓝 (v i))) {i : ℕ}
    (h : v i ≠ v (i + 1)) : ∀ᶠ m in atTop, V m i ≠ V m (i + 1) := by
  have h1 := ((hV i).sub (hV (i + 1))).eventually_ne (sub_ne_zero.2 h)
  filter_upwards [h1] with m hm
  exact sub_ne_zero.1 hm

theorem mod_per {f : ℕ → ℂ} {k : ℕ} (hf : ∀ i, f (i + k) = f i) (r : ℕ) :
    f (r % k) = f r ∧ f (r % k + 1) = f (r + 1) := by
  have h1 : Function.Periodic f k := hf
  have h2 : Function.Periodic (fun i => f (i + 1)) k := by
    intro i
    show f (i + k + 1) = f (i + 1)
    rw [show i + k + 1 = i + 1 + k by ring, hf]
  exact ⟨h1.map_mod_nat r, h2.map_mod_nat r⟩

open Classical in
/-- the grazes in one period -/
noncomputable def grz (J : Finset Side) (k : ℕ) (p v : ℕ → ℂ) : Finset ℕ :=
  (Finset.range k).filter fun i => Graze J p v i

theorem mem_grz {J : Finset Side} {k : ℕ} {p v : ℕ → ℂ} {i : ℕ} : i ∈ grz J k p v ↔ i < k ∧ Graze J p v i := by
  classical
  unfold grz
  simp only [Finset.mem_filter, Finset.mem_range]

/-- the bounce pattern of the perturbed paths -/
theorem pattern {J : Finset Side} (hJ : GoodJ J) {d : ℕ → St} {k : ℕ} (hk : 0 < k) {c : ℝ} {G : Set ℂ}
    {p v : ℕ → ℂ} (h : CP G d k p v) {dd : ℂ → ℂ} {Gs : ℕ → Set ℂ} {ρ : ℕ → ℝ} {P V : ℕ → ℕ → ℂ} {q : ℕ → ℂ}
    (H : Pert J c d k p v dd Gs ρ P V q) :
    ∀ᶠ m in atTop, ∀ i, (Graze J (P m) (V m) i → Graze J p v i) ∧
      (v i = v (i + 1) → ¬ Graze J p v i → V m i = V m (i + 1)) := by
  refine ev_all hk (fun m => ?_) fun i hi => ?_
  · intro i
    have h1 := graze_per (J := J) (H.cp m).perp (H.cp m).perv i
    have h2 := graze_per (J := J) h.perp h.perv i
    show ((Graze J (P m) (V m) (i + k) → Graze J p v (i + k)) ∧
      (v (i + k) = v (i + k + 1) → ¬ Graze J p v (i + k) → V m (i + k) = V m (i + k + 1))) =
      ((Graze J (P m) (V m) i → Graze J p v i) ∧ (v i = v (i + 1) → ¬ Graze J p v i → V m i = V m (i + 1)))
    rw [h1, h2, show i + k + 1 = i + 1 + k by ring, h.perv i, h.perv (i + 1), (H.cp m).perv i,
      (H.cp m).perv (i + 1)]
  · by_cases hv : v i = v (i + 1)
    · by_cases hg : Graze J p v i
      · exact Filter.Eventually.of_forall fun m => ⟨fun _ => hg, fun _ h => absurd hg h⟩
      · obtain ⟨r, T, hr, hb⟩ := H.inner i hi hv hg
        have h1 := nosupp (c := fun m => V m i) (H.qlim (i + 1)) (H.vlim i) hr hb
        have e : q (i + 1) + ((T / 2 : ℝ) : ℂ) * (v i + v (i + 1)) = q (i + 1) + (T : ℂ) * v i := by
          rw [← hv]; push_cast; ring
        have h2 := nosupp (c := fun m => V m i + V m (i + 1)) (T := T / 2) (H.qlim (i + 1))
          ((H.vlim i).add (H.vlim (i + 1))) hr (by rw [e]; exact hb)
        filter_upwards [h1, h2] with m h1 h2
        refine ⟨fun h3 => ?_, fun _ _ => ?_⟩
        · obtain ⟨n, hn, h4, h5⟩ := graze_spt hJ.unit (H.bod m).1.sub (H.cp m) h3
          exact absurd h5 (h1 n hn h4)
        · by_contra h3
          exact h2 _ (nrm_unit h3) (half_perp (H.cp m).unit i) (cp_spt (H.cp m) h3)
    · filter_upwards [ev_bounce H.vlim hv] with m hm
      exact ⟨fun h3 => absurd h3.1 hm, fun h3 => absurd h3 hv⟩

/-- with a minimal number of grazes the straight visits and the grazes stay -/
theorem same {J : Finset Side} (hJ : GoodJ J) {d : ℕ → St} {k : ℕ} (hk : 0 < k) {c : ℝ} {G : Set ℂ}
    {p v : ℕ → ℂ} (h : CP G d k p v) {dd : ℂ → ℂ} {Gs : ℕ → Set ℂ} {ρ : ℕ → ℝ} {P V : ℕ → ℕ → ℂ} {q : ℕ → ℂ}
    (H : Pert J c d k p v dd Gs ρ P V q)
    (hmin : ∀ G' p' v', Bod J c G' → CP G' d k p' v' → (grz J k p v).card ≤ (grz J k p' v').card) :
    ∀ᶠ m in atTop, ∀ i, v i = v (i + 1) → V m i = V m (i + 1) ∧ (Graze J p v i → Graze J (P m) (V m) i) := by
  filter_upwards [pattern hJ hk h H] with m hm i hi
  have h1 : grz J k (P m) (V m) ⊆ grz J k p v := by
    intro j hj
    rw [mem_grz] at hj ⊢
    exact ⟨hj.1, (hm j).1 hj.2⟩
  have h2 := Finset.eq_of_subset_of_card_le h1 (hmin _ _ _ (H.bod m) (H.cp m))
  have h3 : ∀ j, Graze J p v j → Graze J (P m) (V m) j := by
    intro j hj
    rw [← (graze_per (J := J) h.perp h.perv).map_mod_nat j] at hj
    rw [← (graze_per (J := J) (H.cp m).perp (H.cp m).perv).map_mod_nat j]
    have h4 : j % k ∈ grz J k p v := mem_grz.2 ⟨Nat.mod_lt _ hk, hj⟩
    rw [← h2] at h4
    exact (mem_grz.1 h4).2
  by_cases hg : Graze J p v i
  · exact ⟨(h3 i hg).1, fun _ => h3 i hg⟩
  · exact ⟨(hm i).2 hi hg, fun h => absurd h hg⟩

/-- the linear relations between two neighbouring new visits -/
theorem rel {J : Finset Side} {d : ℕ → St} {k : ℕ} {c : ℝ} {G : Set ℂ}
    {p v : ℕ → ℂ} (h : CP G d k p v) {dd : ℂ → ℂ} {Gs : ℕ → Set ℂ} {ρ : ℕ → ℝ} {P V : ℕ → ℕ → ℂ} {q : ℕ → ℂ}
    (H : Pert J c d k p v dd Gs ρ P V q) {a b : ℕ} (hab : a < b) (hno : ∀ j, a < j → j < b → ¬ New J p v j)
    (hstr : ∀ᶠ m in atTop, ∀ i, v i = v (i + 1) → V m i = V m (i + 1)) :
    ∀ᶠ m in atTop, ∀ i, a + 1 ≤ i → i ≤ b →
      ip (V m i - v i) (nu v i) = ip (V m (a + 1) - v (a + 1)) (nu v (a + 1)) ∧
      ip (P m (i + 1) - p (i + 1)) (nu v i) = ip (P m (a + 1) - p (a + 1)) (nu v (a + 1)) +
        (∑ j ∈ Finset.Ico (a + 1) (i + 1), len d (P m) (V m) j) * ip (V m (a + 1) - v (a + 1)) (nu v (a + 1)) := by
  have h1 : ∀ᶠ m in atTop, ∀ j ∈ Finset.range b, a < j → v j ≠ v (j + 1) → V m j ≠ V m (j + 1) ∧
      nrm (V m) j = nrm v j ∧ ip (P m (j + 1)) (nrm v j) = ip (p (j + 1)) (nrm v j) := by
    refine (Filter.eventually_all_finset _).2 fun j hj => ?_
    by_cases h2 : a < j ∧ v j ≠ v (j + 1)
    · filter_upwards [ev_bounce H.vlim h2.2, H.old j h2.2 (hno j h2.1 (Finset.mem_range.1 hj))] with m h3 h4 _ _
      exact ⟨h3, h4.1, h4.2.1⟩
    · exact Filter.Eventually.of_forall fun m h3 h4 => absurd ⟨h3, h4⟩ h2
  filter_upwards [h1, hstr] with m h1 h2
  refine chain (e := fun j => P m j - p j) (ν := nu v) (u := fun j => V m j - v j)
    (r := fun j => len d (P m) (V m) j) (show a + 1 ≤ b by omega) ?_ ?_
  · intro j _ _
    have h3 := (step_len (H.cp m) j).2
    have h4 := (step_len h j).2
    have h5 : P m (j + 1) - p (j + 1) = (P m j - p j) + ((len d (P m) (V m) j : ℝ) : ℂ) * (V m j - v j) +
        ((len d (P m) (V m) j - len d p v j : ℝ) : ℂ) * v j := by
      push_cast
      linear_combination h3 - h4
    show ip (P m (j + 1) - p (j + 1)) (nu v j) = ip (P m j - p j) (nu v j) +
      len d (P m) (V m) j * ip (V m j - v j) (nu v j)
    rw [h5, ip_add_left, ip_add_left, ip_mul_left, ip_mul_left, nu_perp h.unit]
    ring
  · intro j hj1 hj2
    show ip (P m (j + 1) - p (j + 1)) (nu v (j + 1)) = ip (P m (j + 1) - p (j + 1)) (nu v j) ∧
      ip (V m (j + 1) - v (j + 1)) (nu v (j + 1)) = ip (V m j - v j) (nu v j)
    by_cases h3 : v j = v (j + 1)
    · have h4 : nu v (j + 1) = nu v j := by rw [nu, if_pos h3]
      rw [h4, ← h2 j h3, ← h3]
      exact ⟨rfl, rfl⟩
    · obtain ⟨h4, h5, h6⟩ := h1 j (Finset.mem_range.2 hj2) (by omega) h3
      have h7 : nu v (j + 1) = -(nrm v j) ^ 2 * conj (nu v j) := by rw [nu, if_neg h3]
      have h8 : V m (j + 1) - v (j + 1) = -(nrm v j) ^ 2 * conj (V m j - v j) := by
        rw [nrm_refl (H.cp m).unit h4, nrm_refl h.unit h3, h5, map_sub]
        ring
      constructor
      · rw [h7]
        exact refl_perp (nrm_unit h3) (by rw [ip_sub_left, h6, sub_self]) _
      · rw [h7, h8]
        exact refl_ip (nrm_unit h3) _ _

theorem div_lim {J : Finset Side} {d : ℕ → St} {k : ℕ} {c : ℝ}
    {p v : ℕ → ℂ} {dd : ℂ → ℂ} {Gs : ℕ → Set ℂ} {ρ : ℕ → ℝ} {P V : ℕ → ℕ → ℂ} {q : ℕ → ℂ}
    (H : Pert J c d k p v dd Gs ρ P V q) {r : ℕ} (hr : New J p v r) (n : ℂ) :
    Tendsto (fun m => ip (P m (r + 1) - p (r + 1)) n / ρ m) atTop (𝓝 (ip (dd (p (r + 1))) n)) := by
  obtain ⟨C, hC⟩ := H.corner r hr
  have h1 : Tendsto (fun m => (C * ‖n‖) * ρ m) atTop (𝓝 0) := by
    have h := H.rlim.const_mul (C * ‖n‖)
    rwa [mul_zero] at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => dist_nonneg) ?_ h1
  filter_upwards [hC] with m hm
  have h2 := H.rpos m
  have h3 : ip (P m (r + 1) - p (r + 1)) n / ρ m - ip (dd (p (r + 1))) n =
      ip (P m (r + 1) - (p (r + 1) + (ρ m : ℂ) * dd (p (r + 1)))) n / ρ m := by
    simp only [ip_sub_left, ip_add_left, ip_mul_left]
    rw [eq_div_iff h2.ne', sub_mul, div_mul_cancel₀ _ h2.ne']
    ring
  rw [Real.dist_eq, h3, abs_div, abs_of_pos h2, div_le_iff₀ h2]
  have h4 := ip_abs (P m (r + 1) - (p (r + 1) + (ρ m : ℂ) * dd (p (r + 1)))) n
  have h5 := mul_le_mul_of_nonneg_right hm (norm_nonneg n)
  refine (h4.trans h5).trans (le_of_eq ?_)
  ring

theorem sum_lim {J : Finset Side} {d : ℕ → St} {k : ℕ} {c : ℝ}
    {p v : ℕ → ℂ} {dd : ℂ → ℂ} {Gs : ℕ → Set ℂ} {ρ : ℕ → ℝ} {P V : ℕ → ℕ → ℂ} {q : ℕ → ℂ}
    (H : Pert J c d k p v dd Gs ρ P V q) (a b : ℕ) :
    Tendsto (fun m => ∑ j ∈ Finset.Ico a b, len d (P m) (V m) j) atTop
      (𝓝 (∑ j ∈ Finset.Ico a b, len d q v j)) := by
  refine tendsto_finsetSum _ fun j _ => ?_
  show Tendsto (fun m => ip (P m (j + 1) + la (d j) - P m j) (V m j)) atTop
    (𝓝 (ip (q (j + 1) + la (d j) - q j) (v j)))
  exact ip_lim (((H.qlim (j + 1)).add tendsto_const_nhds).sub (H.qlim j)) (H.vlim j)

/-- the graze stays on an old side -/
theorem case1 {J : Finset Side} {d : ℕ → St} {k : ℕ} {c : ℝ} {G : Set ℂ}
    {p v : ℕ → ℂ} (h : CP G d k p v) {dd : ℂ → ℂ} {Gs : ℕ → Set ℂ} {ρ : ℕ → ℝ} {P V : ℕ → ℕ → ℂ} {q : ℕ → ℂ}
    (H : Pert J c d k p v dd Gs ρ P V q) {a b i0 : ℕ} (ha : New J p v a) (hai : a < i0) (hib : i0 < b)
    (hi : v i0 = v (i0 + 1))
    (hrel : ∀ᶠ m in atTop, ∀ i, a + 1 ≤ i → i ≤ b →
      ip (V m i - v i) (nu v i) = ip (V m (a + 1) - v (a + 1)) (nu v (a + 1)) ∧
      ip (P m (i + 1) - p (i + 1)) (nu v i) = ip (P m (a + 1) - p (a + 1)) (nu v (a + 1)) +
        (∑ j ∈ Finset.Ico (a + 1) (i + 1), len d (P m) (V m) j) * ip (V m (a + 1) - v (a + 1)) (nu v (a + 1)))
    {j : Side} (hju : ‖j.1‖ = 1)
    (hf : ∃ᶠ m in atTop, ip (V m i0) j.1 = 0 ∧ ip (P m (i0 + 1)) j.1 = j.2) :
    ip (dd (p (a + 1))) (nu v (a + 1)) = 0 := by
  have g1 : ip (v i0) j.1 = 0 :=
    freq_lim (ip_lim (H.vlim i0) tendsto_const_nhds) (hf.mono fun m h => h.1)
  have g2 : ip (q (i0 + 1)) j.1 = j.2 :=
    freq_lim (ip_lim (H.qlim (i0 + 1)) tendsto_const_nhds) (hf.mono fun m h => h.2)
  have g3 : ip (p (i0 + 1)) j.1 = j.2 := by
    obtain ⟨t, ht⟩ := H.par (i0 + 1)
    have h1 : ip (q (i0 + 1) - p (i0 + 1)) j.1 = 0 := by rw [ht, ← hi, ip_mul_left, g1, mul_zero]
    rw [ip_sub_left] at h1
    linarith
  have g4 := perp_par (h.unit i0) hju g1 (nu_perp h.unit i0)
  refine freq_lim (div_lim H ha (nu v (a + 1))) ((hf.and_eventually hrel).mono fun m hm => ?_)
  obtain ⟨⟨h3, h4⟩, h5⟩ := hm
  obtain ⟨h6, h7⟩ := h5 i0 (by omega) (by omega)
  have h8 : ip (V m i0 - v i0) (nu v i0) = 0 := by
    rw [g4, ip_mul_right, ip_sub_left, h3, g1]; ring
  have h9 : ip (P m (i0 + 1) - p (i0 + 1)) (nu v i0) = 0 := by
    rw [g4, ip_mul_right, ip_sub_left, h4, g3]; ring
  rw [h9, ← h6, h8, mul_zero, add_zero] at h7
  show ip (P m (a + 1) - p (a + 1)) (nu v (a + 1)) / ρ m = 0
  rw [← h7, zero_div]

/-- the graze stays at a new bounce point -/
theorem case2 {J : Finset Side} {d : ℕ → St} {k : ℕ} {c : ℝ} {G : Set ℂ}
    {p v : ℕ → ℂ} (h : CP G d k p v) {dd : ℂ → ℂ} {Gs : ℕ → Set ℂ} {ρ : ℕ → ℝ} {P V : ℕ → ℕ → ℂ} {q : ℕ → ℂ}
    (H : Pert J c d k p v dd Gs ρ P V q) {a b i0 r : ℕ} (ha : New J p v a) (hb : New J p v b) (hai : a < i0)
    (hib : i0 < b) (hr : New J p v r) (e0 : p (i0 + 1) = p (r + 1)) (hq : q (i0 + 1) = p (i0 + 1))
    (hrel : ∀ᶠ m in atTop, ∀ i, a + 1 ≤ i → i ≤ b →
      ip (V m i - v i) (nu v i) = ip (V m (a + 1) - v (a + 1)) (nu v (a + 1)) ∧
      ip (P m (i + 1) - p (i + 1)) (nu v i) = ip (P m (a + 1) - p (a + 1)) (nu v (a + 1)) +
        (∑ j ∈ Finset.Ico (a + 1) (i + 1), len d (P m) (V m) j) * ip (V m (a + 1) - v (a + 1)) (nu v (a + 1)))
    (hf : ∃ᶠ m in atTop, P m (i0 + 1) = P m (r + 1)) :
    (∑ j ∈ Finset.Ico (a + 1) (i0 + 1), len d p v j + ∑ j ∈ Finset.Ico (i0 + 1) (b + 1), len d p v j) *
        ip (dd (p (i0 + 1))) (nu v i0) =
      (∑ j ∈ Finset.Ico (i0 + 1) (b + 1), len d p v j) * ip (dd (p (a + 1))) (nu v (a + 1)) +
      (∑ j ∈ Finset.Ico (a + 1) (i0 + 1), len d p v j) * ip (dd (p (b + 1))) (nu v b) := by
  obtain ⟨Q, hQ⟩ := H.qcp
  have s1 := len_sum h hQ H.fix (a := a + 1) (b := i0 + 1) (by omega) (H.fix a ha.1) hq
  have s2 := len_sum h hQ H.fix (a := i0 + 1) (b := b + 1) (by omega) hq (H.fix b hb.1)
  have t1 := sum_lim H (a + 1) (i0 + 1)
  have t2 := sum_lim H (i0 + 1) (b + 1)
  rw [s1] at t1
  rw [s2] at t2
  have x0 := div_lim H hr (nu v i0)
  have x1 := div_lim H ha (nu v (a + 1))
  have x2 := div_lim H hb (nu v b)
  rw [← e0] at x0
  have z : ∃ᶠ m in atTop,
      (∑ j ∈ Finset.Ico (a + 1) (i0 + 1), len d (P m) (V m) j +
        ∑ j ∈ Finset.Ico (i0 + 1) (b + 1), len d (P m) (V m) j) *
        (ip (P m (r + 1) - p (i0 + 1)) (nu v i0) / ρ m) -
      ((∑ j ∈ Finset.Ico (i0 + 1) (b + 1), len d (P m) (V m) j) *
          (ip (P m (a + 1) - p (a + 1)) (nu v (a + 1)) / ρ m) +
        (∑ j ∈ Finset.Ico (a + 1) (i0 + 1), len d (P m) (V m) j) *
          (ip (P m (b + 1) - p (b + 1)) (nu v b) / ρ m)) = 0 := by
    refine (hf.and_eventually hrel).mono fun m hm => ?_
    obtain ⟨h3, h4⟩ := hm
    obtain ⟨_, h5⟩ := h4 i0 (by omega) (by omega)
    obtain ⟨_, h6⟩ := h4 b (by omega) le_rfl
    rw [← Finset.sum_Ico_consecutive _ (show a + 1 ≤ i0 + 1 by omega) (show i0 + 1 ≤ b + 1 by omega)] at h6
    rw [h3] at h5
    rw [h5, h6]
    ring
  have T := freq_lim (((t1.add t2).mul x0).sub ((t2.mul x1).add (t1.mul x2))) z
  linarith

theorem geo {J : Finset Side} {G : Set ℂ} (hG : Smooth J G) {d : ℕ → St} {k : ℕ} {p v : ℕ → ℂ} (h : CP G d k p v)
    {i0 r : ℕ} (hg : Graze J p v i0) (hr : New J p v r) {t : ℝ} (ht : p (r + 1) - p (i0 + 1) = (t : ℂ) * v i0) :
    p (i0 + 1) = p (r + 1) := by
  obtain ⟨_, ⟨j, hj, h1, h2⟩ | ⟨r0, hr0, h1, h2⟩⟩ := hg
  · exfalso
    have h3 := hr.2 j hj
    have h4 : ip (p (r + 1) - p (i0 + 1)) j.1 = 0 := by rw [ht, ip_mul_left, h1, mul_zero]
    rw [ip_sub_left] at h4
    linarith
  · by_contra hne
    have h3 := perp_nrm hr0.1 h2
    have h4 : ip (p (r + 1) - p (i0 + 1)) (nrm v r0) = 0 := by rw [ht, ip_mul_left, h3, mul_zero]
    have h5 := strict_new hG (h.mem (r0 + 1)) (nrm_unit hr0.1) hr0.2 (cp_spt h hr0.1) (p (r + 1)) (h.mem _)
      (by rw [← h1]; exact Ne.symm hne)
    rw [ip_sub_left, h1] at h4
    linarith

theorem ne_nu {J : Finset Side} {G : Set ℂ} (hG : Smooth J G) {d : ℕ → St} {k : ℕ} {p v : ℕ → ℂ} (h : CP G d k p v)
    {a i0 : ℕ} (ha : New J p v a) (hg : Graze J p v i0) (e : p (a + 1) = p (i0 + 1)) : nu v i0 ≠ nu v (a + 1) := by
  intro hn
  obtain ⟨_, ⟨j, hj, h1, h2⟩ | ⟨r0, hr0, h1, h2⟩⟩ := hg
  · have h3 := ha.2 j hj
    rw [e] at h3
    linarith
  · have h3 : nrm v a = nrm v r0 := uniq_normal hG (h.mem (a + 1)) (nrm_unit ha.1) (nrm_unit hr0.1)
      (cp_spt h ha.1) (by rw [e, h1]; exact cp_spt h hr0.1)
    have h4 := perp_nrm hr0.1 h2
    have h5 := perp_par (h.unit i0) (nu_unit h.unit i0) (nu_perp h.unit i0) h4
    refine out_ne h.unit ha.1 ?_
    rw [h3, h5, ip_mul_right, hn, nu_perp h.unit, mul_zero]

theorem graze_contra {J : Finset Side} (hJ : GoodJ J) {d : ℕ → St} {k : ℕ} (hd : Word d k) {c : ℝ} {G : Set ℂ}
    (hG : Bod J c G) {p v : ℕ → ℂ} (h : CP G d k p v)
    (hmin : ∀ G' p' v', Bod J c G' → CP G' d k p' v' → (grz J k p v).card ≤ (grz J k p' v').card)
    {a b i0 : ℕ} (hg : Graze J p v i0) (ha : New J p v a) (hb : New J p v b) (hai : a < i0) (hib : i0 < b)
    (hno : ∀ j, a < j → j < b → ¬ New J p v j) : False := by
  have hp : ∀ i, 0 < len d p v i := fun i => (step_len h i).1
  have R1 : 0 < ∑ j ∈ Finset.Ico (a + 1) (i0 + 1), len d p v j :=
    Finset.sum_pos (fun j _ => hp j) (Finset.nonempty_Ico.2 (by omega))
  have R2 : 0 < ∑ j ∈ Finset.Ico (i0 + 1) (b + 1), len d p v j :=
    Finset.sum_pos (fun j _ => hp j) (Finset.nonempty_Ico.2 (by omega))
  obtain ⟨dd, dd1, dd2⟩ := choose_dd (y0 := p (i0 + 1)) (y1 := p (a + 1)) (y2 := p (b + 1)) R1 R2
    (nu_unit h.unit i0) (nu_unit h.unit (a + 1)) (nu_unit h.unit b) (ne_nu hG.1 h ha hg)
  obtain ⟨Gs, ρ, P, V, q, H⟩ := pert_exists hJ hd hG h ⟨a, ha⟩ dd
  have hs := same hJ hd.pos h H hmin
  have hrel := rel h H (hai.trans hib) hno (hs.mono fun m hm i hi => (hm i hi).1)
  have hgm : ∀ᶠ m in atTop, Graze J (P m) (V m) i0 := hs.mono fun m hm => (hm i0 hg.1).2 hg
  have hfr : (∃ j ∈ J, ∃ᶠ m in atTop, ip (V m i0) j.1 = 0 ∧ ip (P m (i0 + 1)) j.1 = j.2) ∨
      ∃ r ∈ Finset.range k, ∃ᶠ m in atTop, New J (P m) (V m) r ∧ P m (i0 + 1) = P m (r + 1) := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨c1, c2⟩ := hcon
    have c1' : ∀ᶠ m in atTop, ∀ j ∈ J, ¬ (ip (V m i0) j.1 = 0 ∧ ip (P m (i0 + 1)) j.1 = j.2) :=
      (Filter.eventually_all_finset _).2 fun j hj => by_contra fun hc => c1 ⟨j, hj, hc⟩
    have c2' : ∀ᶠ m in atTop, ∀ r ∈ Finset.range k, ¬ (New J (P m) (V m) r ∧ P m (i0 + 1) = P m (r + 1)) :=
      (Filter.eventually_all_finset _).2 fun j hj => by_contra fun hc => c2 ⟨j, hj, hc⟩
    obtain ⟨m, hm1, hm2, hm3⟩ := (hgm.and (c1'.and c2')).exists
    obtain ⟨_, ⟨j, hj, hj2⟩ | ⟨r, hr, hr1, _⟩⟩ := hm1
    · exact hm2 j hj hj2
    · refine hm3 (r % k) (Finset.mem_range.2 (Nat.mod_lt _ hd.pos)) ⟨?_, ?_⟩
      · rw [(new_per (J := J) (H.cp m).perp (H.cp m).perv).map_mod_nat]
        exact hr
      · rw [(mod_per (H.cp m).perp r).2]
        exact hr1
  rcases hfr with ⟨j, hj, hf⟩ | ⟨r, _, hf⟩
  · exact dd1 (case1 h H ha hai hib hg.1 hrel (hJ.unit j hj) hf)
  · have hr : New J p v r := by
      by_contra hr
      have hvr : v r ≠ v (r + 1) := by
        intro e
        obtain ⟨m, hm1, hm2⟩ := (hf.and_eventually hs).exists
        exact hm1.1.1 (hm2 r e).1
      obtain ⟨m, hm1, hm2⟩ := (hf.and_eventually (H.old r hvr hr)).exists
      exact hm2.2.2 hm1.1
    have e1 : q (i0 + 1) = q (r + 1) := by
      by_contra hne
      have h1 := ((H.qlim (i0 + 1)).sub (H.qlim (r + 1))).eventually_ne (sub_ne_zero.2 hne)
      obtain ⟨m, hm1, hm2⟩ := (hf.and_eventually h1).exists
      exact hm2 (sub_eq_zero.2 hm1.2)
    have e2 : q (i0 + 1) = p (r + 1) := e1.trans (H.fix r hr.1)
    obtain ⟨t, ht⟩ := H.par (i0 + 1)
    rw [e2, ← hg.1] at ht
    have e3 := geo hG.1 h hg hr ht
    exact dd2 (case2 h H ha hb hai hib hr e3 (e2.trans e3.symm) hrel (hf.mono fun m hm => hm.2))

/-- a path with the fewest grazes has none -/
theorem min_none {J : Finset Side} (hJ : GoodJ J) {d : ℕ → St} {k : ℕ} (hd : Word d k) {c : ℝ} {G : Set ℂ}
    (hG : Bod J c G) {p v : ℕ → ℂ} (h : CP G d k p v) (hnew : ∃ r, New J p v r)
    (hmin : ∀ G' p' v', Bod J c G' → CP G' d k p' v' → (grz J k p v).card ≤ (grz J k p' v').card) :
    ∀ i, ¬ Graze J p v i := by
  intro i1 hg1
  obtain ⟨r1, hr1⟩ := hnew
  have hN := new_per (J := J) h.perp h.perv
  have hg : Graze J p v (i1 + k) := by
    rw [graze_per (J := J) h.perp h.perv i1]
    exact hg1
  have hr2 : New J p v (r1 % k) := by
    rw [hN.map_mod_nat]
    exact hr1
  have hr3 : New J p v (r1 + (i1 + k + 1) * k) := by
    have h1 := hN.nat_mul (i1 + k + 1) r1
    simp only [Nat.cast_id] at h1
    rw [h1]
    exact hr1
  have hlt : i1 + k < r1 + (i1 + k + 1) * k := by
    have h1 := Nat.le_mul_of_pos_right (i1 + k + 1) hd.pos
    omega
  obtain ⟨a, ha1, ha2, ha3⟩ := near_below (P := New J p v) (i1 + k)
    ⟨r1 % k, by have := Nat.mod_lt r1 hd.pos; omega, hr2⟩
  obtain ⟨b, hb1, hb2, hb3⟩ := near_above (P := New J p v) (i1 + k) ⟨_, hlt, hr3⟩
  refine graze_contra hJ hd hG h hmin hg ha2 hb2 ha1 hb1 fun j h1 h2 h3 => ?_
  rcases lt_trichotomy j (i1 + k) with h4 | h4 | h4
  · exact ha3 j h1 h4 h3
  · rw [h4] at h3
    exact h3.1 hg.1
  · exact hb3 j h4 h2 h3

end Graze1

theorem no_graze {J : Finset Side} (hJ : GoodJ J) {d : ℕ → St} {k : ℕ} (hd : Word d k) {c : ℝ} (hc : 0 < c)
    (hB : ∀ G p v, Bod J c G → CP G d k p v → ∃ i, New J p v i) :
    ∃ G p v, Bod J c G ∧ CP G d k p v ∧ (∃ i, New J p v i) ∧ ∀ i, ¬ Graze J p v i := by
  classical
  obtain ⟨G0, hG0⟩ := bod_exists hJ hc
  obtain ⟨z, hz⟩ := hJ.inner
  have hzJ : z ∈ poly J := fun j hj => (hz j hj).le
  obtain ⟨Q, Gs, ρ, _, _, hBd, _, _, _, _, hS, _⟩ := bodies hJ hG0 ∅ (fun _ => 0) (fun _ => 0)
    (fun y hy => absurd hy (Finset.notMem_empty y)) {z} (fun w hw => by
      rw [Finset.mem_singleton] at hw
      rw [hw]
      exact ⟨hzJ, fun j hj j' _ h _ => absurd h (hz j hj).ne, fun y hy => absurd hy (Finset.notMem_empty y)⟩)
  obtain ⟨r, hr, hev⟩ := (hS z (Finset.mem_singleton_self z)).2 (Finset.notMem_empty z)
  obtain ⟨m, hm⟩ := hev.exists
  have hzG : z ∈ Gs m := hm ⟨hzJ, Metric.mem_ball_self hr⟩
  obtain ⟨p0, v0, h0⟩ := cp_exists (hBd m).1.compact (hBd m).1.convex ⟨z, hzG⟩ ((hBd m).1.sub.trans hJ.small) hd
  have hex : ∃ n, ∃ G p v, Bod J c G ∧ CP G d k p v ∧ (Graze1.grz J k p v).card = n :=
    ⟨_, Gs m, p0, v0, hBd m, h0, rfl⟩
  obtain ⟨G, p, v, hG, h, hn⟩ := Nat.find_spec hex
  refine ⟨G, p, v, hG, h, hB G p v hG h, Graze1.min_none hJ hd hG h (hB G p v hG h) fun G' p' v' hG' h' => ?_⟩
  rw [hn]
  exact Nat.find_min' hex ⟨G', p', v', hG', h', rfl⟩

end TQ

namespace TQ
open Filter Topology ComplexConjugate

namespace CaseB

theorem ip_sub (z w n : ℂ) : ip (z - w) n = ip z n - ip w n := by simp [ip]; ring
theorem ip_add (z w n : ℂ) : ip (z + w) n = ip z n + ip w n := by simp [ip]; ring
theorem ip_smul (t : ℝ) (z n : ℂ) : ip ((t : ℂ) * z) n = t * ip z n := by simp [ip]; ring
theorem ip_smul' (t : ℝ) (z n : ℂ) : ip z ((t : ℂ) * n) = t * ip z n := by simp [ip]; ring
theorem ip_self {n : ℂ} (h : ‖n‖ = 1) : ip n n = 1 := by
  have h1 := Complex.sq_norm n
  rw [h, Complex.normSq_apply] at h1
  simp only [ip]; linarith
theorem ip_le (z w : ℂ) : ip z w ≤ ‖z‖ * ‖w‖ := by
  have h := Complex.abs_re_le_norm (z * conj w)
  have h2 : (z * conj w).re = ip z w := by simp [ip]
  rw [h2, norm_mul, Complex.norm_conj] at h
  exact (le_abs_self _).trans h
theorem ip_cont (n : ℂ) : Continuous fun z => ip z n :=
  (Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const)

theorem eq_of_ball {G : Set ℂ} {z c n : ℂ} {τ : ℝ} (hτ : 0 < τ) (hzc : ‖z - c‖ ≤ τ)
    (hb : Metric.closedBall c τ ⊆ G) (hn : ‖n‖ = 1) (hm : ∀ y ∈ G, ip y n ≤ ip z n) : z - c = (τ : ℂ) * n := by
  have h1 := hm (c + (τ : ℂ) * n) (hb (by simp [hn, abs_of_pos hτ]))
  rw [ip_add, ip_smul, ip_self hn] at h1
  have h2 := ip_sub z c n
  have h3 : Complex.normSq (z - c - (τ : ℂ) * n) =
      Complex.normSq (z - c) - 2 * τ * ip (z - c) n + τ ^ 2 * ip n n := by
    simp only [Complex.normSq_apply, ip, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]; ring
  rw [ip_self hn, ← Complex.sq_norm (z - c)] at h3
  have h4 : ‖z - c‖ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzc 2
  have h5 : Complex.normSq (z - c - (τ : ℂ) * n) ≤ 0 := by rw [h3]; nlinarith
  have h6 := Complex.normSq_eq_zero.1 (le_antisymm h5 (Complex.normSq_nonneg _))
  exact sub_eq_zero.1 h6

theorem nrm_unique {J : Finset Side} {G : Set ℂ} (hG : Smooth J G) {z n n' : ℂ} (hz : z ∈ G) (hn : ‖n‖ = 1)
    (hn' : ‖n'‖ = 1) (h : ∀ y ∈ G, ip y n ≤ ip z n) (h' : ∀ y ∈ G, ip y n' ≤ ip z n') : n = n' := by
  obtain ⟨τ, hτ, hb⟩ := hG.ball
  obtain ⟨c, h1, h2⟩ := hb z hz
  have e := (eq_of_ball hτ h1 h2 hn h).symm.trans (eq_of_ball hτ h1 h2 hn' h')
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hτ.ne') e

theorem nrm_norm {v : ℕ → ℂ} {i : ℕ} (h : v i ≠ v (i + 1)) : ‖nrm v i‖ = 1 := by
  have h1 : ‖v (i + 1) - v i‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm)
  rw [nrm, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h1]

theorem nrm_max {G : Set ℂ} {d : ℕ → St} {k : ℕ} {p v : ℕ → ℂ} (h : CP G d k p v) (i : ℕ) :
    ∀ y ∈ G, ip y (nrm v i) ≤ ip (p (i + 1)) (nrm v i) := by
  intro y hy
  have h1 := h.force i y hy
  rw [nrm, ← Complex.ofReal_inv, ip_smul', ip_smul']
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (norm_nonneg _))
  simp only [ip, Complex.sub_re, Complex.sub_im] at h1 ⊢
  linarith

theorem unit_conj {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj', h]; norm_num

theorem nrm_sq {v : ℕ → ℂ} {i : ℕ} (h1 : ‖v i‖ = 1) (h2 : ‖v (i + 1)‖ = 1) (h : v i ≠ v (i + 1)) :
    nrm v i ^ 2 = -(v i * v (i + 1)) := by
  have h3 : ((‖v (i + 1) - v i‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm))
  have h4 := Complex.mul_conj' (v (i + 1) - v i)
  have h5 := unit_conj h1
  have h6 := unit_conj h2
  rw [nrm, mul_pow, inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 h3), ← h4, map_sub]
  linear_combination ((v (i + 1) - v i) * v i) * h6 - ((v (i + 1) - v i) * v (i + 1)) * h5

theorem vstep {v : ℕ → ℂ} {i : ℕ} (h1 : ‖v i‖ = 1) (h2 : ‖v (i + 1)‖ = 1) (h : v i ≠ v (i + 1)) :
    v (i + 1) = -(nrm v i) ^ 2 * conj (v i) := by
  rw [nrm_sq h1 h2 h]
  linear_combination (-v (i + 1)) * unit_conj h1

theorem new_strict {J : Finset Side} {G : Set ℂ} (hG : Smooth J G) {d : ℕ → St} {k : ℕ} {p v : ℕ → ℂ}
    (h : CP G d k p v) {i : ℕ} (hn : New J p v i) {z : ℂ} (hz : z ∈ G) (hne : z ≠ p (i + 1)) :
    ip z (nrm v i) < ip (p (i + 1)) (nrm v i) := by
  refine lt_of_le_of_ne (nrm_max h i z hz) fun e => ?_
  obtain ⟨j, hj, h1, h2⟩ := hG.strict (nrm v i) (nrm_norm hn.1) (p (i + 1)) (h.mem _) z hz (nrm_max h i)
    (fun y hy => by rw [e]; exact nrm_max h i y hy) hne.symm
  have := hn.2 j hj
  rw [h1, h2] at this
  exact lt_irrefl _ this

theorem new_slack {J : Finset Side} {c : ℝ} {G : Set ℂ} (hB : Bod J c G) {d : ℕ → St} {k : ℕ} {p v : ℕ → ℂ}
    (h : CP G d k p v) {i : ℕ} (hn : New J p v i) : ∃ x : ↥J × ↥J, x.1 ≠ x.2 ∧
      (x.1.1.2 - ip (p (i + 1)) x.1.1.1) + (x.2.1.2 - ip (p (i + 1)) x.2.1.1) < c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hG, c', hc', hcc, hcore⟩ := hB
  have e1 : ∀ᶠ z in 𝓝 (p (i + 1)), ∀ j ∈ J, ip z j.1 < j.2 :=
    (Filter.eventually_all_finset J).2 fun j hj =>
      (ip_cont j.1).continuousAt.eventually_lt continuousAt_const (hn.2 j hj)
  have e2 : ∀ᶠ z in 𝓝 (p (i + 1)), ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → c' < (j.2 - ip z j.1) + (j'.2 - ip z j'.1) :=
    (Filter.eventually_all_finset J).2 fun j hj => (Filter.eventually_all_finset J).2 fun j' hj' => by
      by_cases hjj : j = j'
      · exact Filter.Eventually.of_forall fun z h0 => absurd hjj h0
      · have h3 := hcon (⟨j, hj⟩, ⟨j', hj'⟩) (fun h0 => hjj (congrArg Subtype.val h0))
        have h4 : ContinuousAt (fun z => (j.2 - ip z j.1) + (j'.2 - ip z j'.1)) (p (i + 1)) :=
          ((continuous_const.sub (ip_cont j.1)).add (continuous_const.sub (ip_cont j'.1))).continuousAt
        exact (continuousAt_const.eventually_lt h4 (lt_of_lt_of_le hcc h3)).mono fun z hz _ => hz
  have t : Tendsto (fun t : ℝ => p (i + 1) + (t : ℂ) * nrm v i) (𝓝 0) (𝓝 (p (i + 1))) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have e3 := (t.eventually (e1.and e2)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨s, hs, hs0⟩ := (e3.and self_mem_nhdsWithin).exists
  have h5 := nrm_max h i _ (hcore ⟨fun j hj => (hs.1 j hj).le, fun j hj j' hj' hjj => (hs.2 j hj j' hj' hjj).le⟩)
  rw [ip_add, ip_smul, ip_self (nrm_norm hn.1)] at h5
  have h6 : (0 : ℝ) < s := hs0
  linarith

/-- the pattern of the visits: straight, on an old side, or at the new point of the representative r -/
structure Pat (J : Finset Side) (k : ℕ) (p v : ℕ → ℂ) (R : Finset (Fin k)) (b : ℕ → Option (↥J ⊕ ↥R)) : Prop where
  none : ∀ i, b i = none ↔ v i = v (i + 1)
  old : ∀ i (j : ↥J), b i = some (Sum.inl j) → ip (p (i + 1)) j.1.1 = j.1.2
  new : ∀ i (r : ↥R), b i = some (Sum.inr r) → New J p v i ∧ p (i + 1) = p (r.1.1 + 1)
  rep : ∀ r ∈ R, New J p v r.1
  inj : ∀ r ∈ R, ∀ r' ∈ R, p (r.1 + 1) = p (r'.1 + 1) → r = r'

theorem pat_exists {J : Finset Side} {k : ℕ} (hk : 0 < k) {p v : ℕ → ℂ} (hQ : ∀ i, p i ∈ poly J)
    (hp : ∀ i, p (i + k) = p i) (hv : ∀ i, v (i + k) = v i) :
    ∃ x : (Σ R : Finset (Fin k), Fin k → Option (↥J ⊕ ↥R)),
      Pat J k p v x.1 (fun i => x.2 ⟨i % k, Nat.mod_lt _ hk⟩) := by
  classical
  have hg : ∃ g : ℂ → Fin k, ∀ z, (∃ r : Fin k, New J p v r ∧ p (r + 1) = z) →
      New J p v (g z) ∧ p (g z + 1) = z := by
    refine ⟨fun z => if h : ∃ r : Fin k, New J p v r ∧ p (r + 1) = z then h.choose else ⟨0, hk⟩, fun z h => ?_⟩
    simp only [dif_pos h]
    exact h.choose_spec
  obtain ⟨g, hg⟩ := hg
  let R : Finset (Fin k) := Finset.univ.filter fun r : Fin k => New J p v r ∧ g (p (r + 1)) = r
  have memR : ∀ z, (∃ r : Fin k, New J p v r ∧ p (r + 1) = z) → g z ∈ R := by
    intro z h
    have h1 := hg z h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.1, by rw [h1.2]⟩
  have key : ∀ i : Fin k, ∃ β : Option (↥J ⊕ ↥R), (β = none ↔ v i = v (i + 1)) ∧
      (∀ j : ↥J, β = some (Sum.inl j) → ip (p (i + 1)) j.1.1 = j.1.2) ∧
      (∀ r : ↥R, β = some (Sum.inr r) → New J p v i ∧ p (i + 1) = p (r.1.1 + 1)) := by
    intro i
    by_cases h1 : v i = v (i + 1)
    · exact ⟨none, by simp [h1], by simp, by simp⟩
    by_cases h2 : ∃ j ∈ J, ip (p (i + 1)) j.1 = j.2
    · obtain ⟨j, hj, e⟩ := h2
      refine ⟨some (Sum.inl ⟨j, hj⟩), by simp [h1], ?_, by simp⟩
      intro j' h
      have h3 : (⟨j, hj⟩ : ↥J) = j' := by simpa using h
      rw [← h3]; exact e
    · have hn : New J p v i := ⟨h1, fun j hj => lt_of_le_of_ne (hQ (i + 1) j hj) fun e => h2 ⟨j, hj, e⟩⟩
      have h3 : ∃ r : Fin k, New J p v r ∧ p (r + 1) = p (i + 1) := ⟨i, hn, rfl⟩
      refine ⟨some (Sum.inr ⟨g (p (i + 1)), memR _ h3⟩), by simp [h1], by simp, ?_⟩
      intro r h
      have h4 : (⟨g (p (i + 1)), memR _ h3⟩ : ↥R) = r := by simpa using h
      rw [← h4]; exact ⟨hn, (hg _ h3).2.symm⟩
  choose B hB using key
  have m1 : ∀ i, v (i % k) = v i := fun i => Function.Periodic.map_mod_nat hv i
  have m2 : ∀ i, v (i % k + 1) = v (i + 1) := fun i =>
    Function.Periodic.map_mod_nat (f := fun i => v (i + 1)) (fun i => by
      show v (i + k + 1) = v (i + 1)
      rw [add_right_comm]; exact hv _) i
  have m3 : ∀ i, p (i % k + 1) = p (i + 1) := fun i =>
    Function.Periodic.map_mod_nat (f := fun i => p (i + 1)) (fun i => by
      show p (i + k + 1) = p (i + 1)
      rw [add_right_comm]; exact hp _) i
  refine ⟨⟨R, B⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have := (hB ⟨i % k, Nat.mod_lt _ hk⟩).1
    simpa only [m1, m2] using this
  · intro i j h
    have := (hB ⟨i % k, Nat.mod_lt _ hk⟩).2.1 j h
    simpa only [m3] using this
  · intro i r h
    have := (hB ⟨i % k, Nat.mod_lt _ hk⟩).2.2 r h
    simpa only [New, m1, m2, m3] using this
  · intro r hr
    exact (Finset.mem_filter.1 hr).2.1
  · intro r hr r' hr' e
    rw [← (Finset.mem_filter.1 hr).2.2, ← (Finset.mem_filter.1 hr').2.2, e]

theorem pat_unif (U : Ultrafilter ℕ) {J : Finset Side} {k : ℕ} (hk : 0 < k) {P V : ℕ → ℕ → ℂ}
    (hQ : ∀ m i, P m i ∈ poly J) (hp : ∀ m i, P m (i + k) = P m i) (hv : ∀ m i, V m (i + k) = V m i) :
    ∃ (R : Finset (Fin k)) (b : ℕ → Option (↥J ⊕ ↥R)), (∀ i, b (i + k) = b i) ∧
      ∀ᶠ m in (U : Filter ℕ), Pat J k (P m) (V m) R b := by
  have h : ∀ᶠ m in (U : Filter ℕ), ∃ x : (Σ R : Finset (Fin k), Fin k → Option (↥J ⊕ ↥R)),
      Pat J k (P m) (V m) x.1 (fun i => x.2 ⟨i % k, Nat.mod_lt _ hk⟩) :=
    Filter.Eventually.of_forall fun m => pat_exists hk (hQ m) (hp m) (hv m)
  rw [Ultrafilter.eventually_exists_iff] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x.1, fun i => x.2 ⟨i % k, Nat.mod_lt _ hk⟩, fun i => by simp only [Nat.add_mod_right], hx⟩

/-- old sides and new sides -/
noncomputable def sd (J : Finset Side) (k : ℕ) (p v : ℕ → ℂ) (R : Finset (Fin k)) : ↥J ⊕ ↥R → Side :=
  Sum.elim (fun j => j.1) (fun r => (nrm v r.1.1, ip (p (r.1.1 + 1)) (nrm v r.1.1)))

section
variable {J : Finset Side} {G : Set ℂ} {d : ℕ → St} {k : ℕ} {p v : ℕ → ℂ} {R : Finset (Fin k)}
  {b : ℕ → Option (↥J ⊕ ↥R)}

theorem sd_unit (hJ : GoodJ J) (hP : Pat J k p v R b) (s : ↥J ⊕ ↥R) : ‖(sd J k p v R s).1‖ = 1 := by
  rcases s with j | r
  · exact hJ.unit _ j.2
  · exact nrm_norm (hP.rep r.1 r.2).1

theorem sd_at (hJ : GoodJ J) (hG : Smooth J G) (h : CP G d k p v) (hP : Pat J k p v R b) {i : ℕ} {s : ↥J ⊕ ↥R}
    (hs : b i = some s) : (sd J k p v R s).1 = nrm v i ∧ ip (p (i + 1)) (sd J k p v R s).1 = (sd J k p v R s).2 := by
  have hne : v i ≠ v (i + 1) := fun e => by
    have := (hP.none i).2 e
    rw [hs] at this; exact absurd this (by simp)
  rcases s with j | r
  · have h1 := hP.old i j hs
    refine ⟨?_, h1⟩
    refine nrm_unique hG (h.mem (i + 1)) (hJ.unit _ j.2) (nrm_norm hne) (fun y hy => ?_) (nrm_max h i)
    have h2 := hG.sub hy j.1 j.2
    show ip y j.1.1 ≤ ip (p (i + 1)) j.1.1
    rw [h1]; exact h2
  · obtain ⟨h1, h2⟩ := hP.new i r hs
    have h3 : nrm v r.1.1 = nrm v i := by
      refine nrm_unique hG (h.mem (i + 1)) (nrm_norm (hP.rep r.1 r.2).1) (nrm_norm hne) (fun y hy => ?_) (nrm_max h i)
      rw [h2]; exact nrm_max h _ y hy
    refine ⟨h3, ?_⟩
    show ip (p (i + 1)) (nrm v r.1.1) = ip (p (r.1.1 + 1)) (nrm v r.1.1)
    rw [h2]

theorem sd_inj (hG : Smooth J G) (h : CP G d k p v) (hP : Pat J k p v R b) :
    Function.Injective (sd J k p v R) := by
  have aux : ∀ (j : ↥J) (r : ↥R), sd J k p v R (Sum.inl j) ≠ sd J k p v R (Sum.inr r) := by
    intro j r e
    have h1 := (hP.rep r.1 r.2).2 j.1 j.2
    have h2 : j.1 = (nrm v r.1.1, ip (p (r.1.1 + 1)) (nrm v r.1.1)) := e
    rw [h2] at h1
    exact lt_irrefl _ h1
  rintro (j | r) (j' | r') e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact absurd e (aux _ _)
  · exact absurd e.symm (aux _ _)
  · have e' : (nrm v r.1.1, ip (p (r.1.1 + 1)) (nrm v r.1.1)) = (nrm v r'.1.1, ip (p (r'.1.1 + 1)) (nrm v r'.1.1)) := e
    have e1 := congrArg Prod.fst e'
    have e2 := congrArg Prod.snd e'
    simp only at e1 e2
    refine congrArg Sum.inr (Subtype.ext (hP.inj _ r.2 _ r'.2 ?_))
    by_contra hne
    have h1 := new_strict hG h (hP.rep r'.1 r'.2) (h.mem (r.1.1 + 1)) hne
    rw [← e2, e1] at h1
    exact lt_irrefl _ h1

theorem hol_pat (hJ : GoodJ J) (hG : Smooth J G) (h : CP G d k p v) (hP : Pat J k p v R b) (i : ℕ) :
    Hol (fun s => (sd J k p v R s).1) b i (v 0) = v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rcases hb : b i with _ | s
    · simp only [Hol, hb]
      rw [ih]; exact (hP.none i).1 hb
    · simp only [Hol, hb]
      have hne : v i ≠ v (i + 1) := fun e => by
        have := (hP.none i).2 e
        rw [hb] at this; exact absurd this (by simp)
      rw [ih, (sd_at hJ hG h hP hb).1]
      exact (vstep (h.unit i) (h.unit (i + 1)) hne).symm
end


/-- bodies without grazes, their paths and the limit path in the polygon -/
structure Sq (J : Finset Side) (d : ℕ → St) (k : ℕ) (c0 : ℝ) (G : ℕ → Set ℂ) (c : ℕ → ℝ) (P V : ℕ → ℕ → ℂ)
    (p' v' : ℕ → ℂ) : Prop where
  le : ∀ m, c m ≤ c0
  lim : Tendsto c atTop (𝓝 0)
  bod : ∀ m, Bod J (c m) (G m)
  cp : ∀ m, CP (G m) d k (P m) (V m)
  new : ∀ m, ∃ i, New J (P m) (V m) i
  gr : ∀ m i, ¬ Graze J (P m) (V m) i
  cq : CP (poly J) d k p' v'
  lp : ∀ i, Tendsto (fun m => P m i) atTop (𝓝 (p' i))
  lv : ∀ i, Tendsto (fun m => V m i) atTop (𝓝 (v' i))

theorem closed_poly (J : Finset Side) : IsClosed (poly J) := by
  simp only [poly, Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (ip_cont _) continuous_const

theorem seq_exists {J : Finset Side} (hJ : GoodJ J) {d : ℕ → St} {k : ℕ} (hd : Word d k) {c0 : ℝ} (hc0 : 0 < c0)
    (hB : ∀ c, 0 < c → ∀ G p v, Bod J c G → CP G d k p v → ∃ i, New J p v i) :
    ∃ G c P V p' v', Sq J d k c0 G c P V p' v' := by
  let c : ℕ → ℝ := fun m => c0 * (1 / ((m : ℝ) + 1))
  have cpos : ∀ m, 0 < c m := fun m => by positivity
  have cle : ∀ m, c m ≤ c0 := fun m => by
    refine mul_le_of_le_one_right hc0.le ?_
    have h1 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [div_le_one (by positivity)]; linarith
  have clim : Tendsto c atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c0
    rw [mul_zero] at h1
    exact h1
  choose G P V hG hcp hnew hgr using fun m => no_graze hJ hd (cpos m) (hB (c m) (cpos m))
  have hin : ∀ z ∈ poly J, ∃ zs : ℕ → ℂ, (∀ m, zs m ∈ G m) ∧ Tendsto zs atTop (𝓝 z) := by
    intro z hz
    choose zs h1 h2 using fun m => (hG m).1.compact.exists_infDist_eq_dist ⟨P m 0, (hcp m).mem 0⟩ z
    refine ⟨zs, h1, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨c₀, h3, h4⟩ := core_dense hJ hz ε hε
    obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.1 (clim.eventually_lt_const h3)
    refine ⟨m0, fun m hm => ?_⟩
    obtain ⟨_, c', h5, h6, h7⟩ := hG m
    obtain ⟨w, hw, hwz⟩ := h4 c' (h6.trans (hm0 m hm))
    rw [dist_comm, ← h2 m]
    refine (Metric.infDist_le_dist_of_mem (h7 hw)).trans_lt ?_
    rw [dist_comm, dist_eq_norm]; exact hwz
  obtain ⟨φ, hφ, p', v', hcq, hp, hv⟩ := cp_limit (Q := poly J) hd (fun m => (hG m).1.sub.trans hJ.small) hcp hin
    (fun φ _ zs hzs z hz => (closed_poly J).mem_of_tendsto hz
      (Filter.Eventually.of_forall fun m => (hG (φ m)).1.sub (hzs m)))
  exact ⟨fun m => G (φ m), fun m => c (φ m), fun m => P (φ m), fun m => V (φ m), p', v',
    fun m => cle _, clim.comp hφ.tendsto_atTop, fun m => hG _, fun m => hcp _, fun m => hnew _, fun m => hgr _,
    hcq, hp, hv⟩

section
variable {J : Finset Side} {d : ℕ → St} {k : ℕ} {c0 : ℝ} {G : ℕ → Set ℂ} {c : ℕ → ℝ} {P V : ℕ → ℕ → ℂ}
  {p' v' : ℕ → ℂ} {R : Finset (Fin k)} {b : ℕ → Option (↥J ⊕ ↥R)} {U : Ultrafilter ℕ} {M : Subfield ℂ}

theorem lim_new (hJ : GoodJ J) (hI : Complex.I ∈ M) (hc : ∀ z ∈ M, conj z ∈ M)
    (hM : ∀ j ∈ J, j.1 ∈ M ∧ (j.2 : ℂ) ∈ M) (S : Sq J d k c0 G c P V p' v') (hU : (U : Filter ℕ) ≤ atTop) {i : ℕ}
    (h : ∀ᶠ m in (U : Filter ℕ), New J (P m) (V m) i) : p' (i + 1) ∈ M := by
  have h1 : ∀ᶠ m in (U : Filter ℕ), ∃ x : ↥J × ↥J, x.1 ≠ x.2 ∧
      (x.1.1.2 - ip (P m (i + 1)) x.1.1.1) + (x.2.1.2 - ip (P m (i + 1)) x.2.1.1) < c m :=
    h.mono fun m hm => new_slack (S.bod m) (S.cp m) hm
  rw [Ultrafilter.eventually_exists_iff] at h1
  obtain ⟨⟨j, j'⟩, hx⟩ := h1
  have lp := (S.lp (i + 1)).mono_left hU
  have l1 : Tendsto (fun m => ip (P m (i + 1)) j.1.1) U (𝓝 (ip (p' (i + 1)) j.1.1)) :=
    ((ip_cont _).tendsto _).comp lp
  have l2 : Tendsto (fun m => ip (P m (i + 1)) j'.1.1) U (𝓝 (ip (p' (i + 1)) j'.1.1)) :=
    ((ip_cont _).tendsto _).comp lp
  have h3 : (j.1.2 - ip (p' (i + 1)) j.1.1) + (j'.1.2 - ip (p' (i + 1)) j'.1.1) ≤ 0 :=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub l1).add (tendsto_const_nhds.sub l2)) (S.lim.mono_left hU)
      (hx.mono fun m hm => hm.2.le)
  have h4 := S.cq.mem (i + 1) j.1 j.2
  have h5 := S.cq.mem (i + 1) j'.1 j'.2
  obtain ⟨m, hm⟩ := hx.exists
  exact vertex_mem hI hc hJ hM j.2 j'.2 (fun e => hm.1 (Subtype.ext e)) (by linarith) (by linarith)

theorem lim_dir (hJ : GoodJ J) (hI : Complex.I ∈ M) (hc : ∀ z ∈ M, conj z ∈ M)
    (hM : ∀ j ∈ J, j.1 ∈ M ∧ (j.2 : ℂ) ∈ M) (S : Sq J d k c0 G c P V p' v') (hU : (U : Filter ℕ) ≤ atTop)
    (hk : 0 < k) (hb : ∀ᶠ m in (U : Filter ℕ), Pat J k (P m) (V m) R b) : ∀ i, v' i ^ 2 ∈ M := by
  refine field_dir hI hc hk S.cq.unit S.cq.step S.cq.perp S.cq.perv ?_ ?_
  · intro i
    have lv1 := (S.lv i).mono_left hU
    have lv2 := (S.lv (i + 1)).mono_left hU
    rcases hbi : b i with _ | (j | r)
    · left
      exact tendsto_nhds_unique_of_eventuallyEq lv2 lv1 (hb.mono fun m hP => ((hP.none i).1 hbi).symm)
    · right; left
      refine ⟨j.1.1, j.1.2, (hM _ j.2).1, (hM _ j.2).2, hJ.unit _ j.2, ?_, ?_⟩
      · exact tendsto_nhds_unique_of_eventuallyEq (((ip_cont _).tendsto _).comp ((S.lp (i + 1)).mono_left hU))
          tendsto_const_nhds (hb.mono fun m hP => hP.old i j hbi)
      · refine tendsto_nhds_unique_of_eventuallyEq lv2
          (((Complex.continuous_conj.tendsto _).comp lv1).const_mul (-j.1.1 ^ 2)) (hb.mono fun m hP => ?_)
        have h1 := (sd_at hJ (S.bod m).1 (S.cp m) hP hbi).1
        have hne : V m i ≠ V m (i + 1) := fun e => by
          have := (hP.none i).2 e
          rw [hbi] at this; exact absurd this (by simp)
        have h2 := vstep ((S.cp m).unit i) ((S.cp m).unit (i + 1)) hne
        rw [← h1] at h2
        exact h2
    · right; right
      exact lim_new hJ hI hc hM S hU (hb.mono fun m hP => (hP.new i r hbi).1)
  · obtain ⟨m, hP⟩ := hb.exists
    obtain ⟨i, hi⟩ := S.new m
    rcases hbi : b i with _ | (j | r)
    · exact absurd ((hP.none i).1 hbi) hi.1
    · exact absurd (hP.old i j hbi) (hi.2 _ j.2).ne
    · exact ⟨r.1.1, lim_new hJ hI hc hM S hU (hb.mono fun m hP => hP.rep r.1 r.2)⟩

end

section
variable {N : Set ℂ} {H : Set ℝ} {M : Subfield ℂ}

theorem N_zpow (hA : Alg N H M) {n : ℂ} (hn : n ∈ N) (c : ℤ) : n ^ c ∈ N := by
  have h1 : ∀ a : ℕ, n ^ a ∈ N := fun a => by
    induction a with
    | zero => rw [pow_zero]; exact hA.one
    | succ a ih => rw [pow_succ]; exact hA.mul _ ih _ hn
  rcases Int.eq_nat_or_neg c with ⟨a, rfl | rfl⟩
  · rw [zpow_natCast]; exact h1 a
  · rw [zpow_neg, zpow_natCast, Complex.inv_eq_conj (by rw [norm_pow, hA.unit n hn, one_pow])]
    exact hA.conjN _ (h1 a)

theorem N_prod (hA : Alg N H M) {ι : Type} [Fintype ι] (n : ι → ℂ) (h : ∀ s, n s ∈ N) (c : ι → ℤ) :
    ∏ s, n s ^ c s ∈ N :=
  Finset.prod_induction _ (· ∈ N) (fun a b ha hb => hA.mul a ha b hb) hA.one fun s _ => N_zpow hA (h s) _

theorem N_inv (hA : Alg N H M) {n : ℂ} (h : n ∈ N) : n⁻¹ ∈ N := by
  rw [Complex.inv_eq_conj (hA.unit n h)]; exact hA.conjN _ h

theorem gcd_split {ι : Type} [Fintype ι] (c : ι → ℤ) : ∃ (D : ℕ) (c' : ι → ℤ), 0 < D ∧ (∀ s, c s = D * c' s) ∧
    ((∀ s, c' s = 0) ∨ ∃ e : ι → ℤ, ∑ s, c' s * e s = 1) := by
  by_cases h : ∀ s, c s = 0
  · exact ⟨1, fun _ => 0, one_pos, fun s => by simp [h s], Or.inl fun _ => rfl⟩
  push Not at h
  obtain ⟨s0, hs0⟩ := h
  obtain ⟨g, hg1, hg2⟩ := Finset.extract_gcd c (s := Finset.univ) ⟨s0, Finset.mem_univ _⟩
  have h1 : 0 ≤ Finset.univ.gcd c := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le h1
  obtain ⟨e, he⟩ := Finset.gcd_eq_sum_mul Finset.univ g
  refine ⟨D, g, ?_, fun s => by rw [← hD]; exact hg1 s (Finset.mem_univ _), Or.inr ⟨e, by rw [← he, hg2]⟩⟩
  rcases Nat.eq_zero_or_pos D with h2 | h2
  · refine absurd ?_ hs0
    rw [hg1 s0 (Finset.mem_univ _), hD, h2]; simp
  · exact h2

variable {J : Finset Side} {d : ℕ → St} {k : ℕ} {c0 : ℝ} {G : ℕ → Set ℂ} {c : ℕ → ℝ} {P V : ℕ → ℕ → ℂ}
  {p' v' : ℕ → ℂ} {R : Finset (Fin k)} {b : ℕ → Option (↥J ⊕ ↥R)} {U : Ultrafilter ℕ}

theorem prod_mem (hA : Alg N H M) (S : Sq J d k c0 G c P V p' v') (hU : (U : Filter ℕ) ≤ atTop)
    (hb : ∀ᶠ m in (U : Filter ℕ), Pat J k (P m) (V m) R b) (hv : ∀ i, v' i ^ 2 ∈ M) (c' : ↥R → ℤ) {D : ℕ}
    (hD : 0 < D) {q : ℂ} (hq : q ∈ N)
    (h : ∀ᶠ m in (U : Filter ℕ), (∏ s : ↥R, nrm (V m) s.1.1 ^ c' s) ^ D = q) :
    ∀ᶠ m in (U : Filter ℕ), ∏ s : ↥R, nrm (V m) s.1.1 ^ c' s ∈ N := by
  classical
  have h1 : ∀ᶠ m in (U : Filter ℕ), ∃ y : ↥(Polynomial.nthRootsFinset D q),
      ∏ s : ↥R, nrm (V m) s.1.1 ^ c' s = y.1 :=
    h.mono fun m hm => ⟨⟨_, (Polynomial.mem_nthRootsFinset hD q).2 hm⟩, rfl⟩
  rw [Ultrafilter.eventually_exists_iff] at h1
  obtain ⟨⟨y, hy0⟩, hy⟩ := h1
  have hyD := (Polynomial.mem_nthRootsFinset hD q).1 hy0
  have hyn : ‖y‖ = 1 := by
    obtain ⟨m, hm, hP⟩ := (hy.and hb).exists
    simp only at hm
    rw [← hm, norm_prod]
    refine Finset.prod_eq_one fun s _ => ?_
    rw [norm_zpow, nrm_norm (hP.rep s.1 s.2).1, one_zpow]
  have hne : ∀ i, v' i ^ 2 ≠ 0 := fun i => pow_ne_zero 2 (norm_ne_zero_iff.1 (by rw [S.cq.unit i]; norm_num))
  have t : Tendsto (fun m => ∏ s : ↥R, (V m s.1.1 ^ 2 * V m (s.1.1 + 1) ^ 2) ^ c' s) U
      (𝓝 (∏ s : ↥R, (v' s.1.1 ^ 2 * v' (s.1.1 + 1) ^ 2) ^ c' s)) :=
    tendsto_finset_prod _ fun s _ => ((((S.lv s.1.1).mono_left hU).pow 2).mul
      (((S.lv (s.1.1 + 1)).mono_left hU).pow 2)).zpow₀ _ (Or.inl (mul_ne_zero (hne _) (hne _)))
  have h4 : y ^ 4 = ∏ s : ↥R, (v' s.1.1 ^ 2 * v' (s.1.1 + 1) ^ 2) ^ c' s := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (f := (U : Filter ℕ))) t ?_
    filter_upwards [hy, hb] with m hm hP
    rw [← hm, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun s _ => ?_
    have h5 := nrm_sq ((S.cp m).unit s.1.1) ((S.cp m).unit (s.1.1 + 1)) (hP.rep s.1 s.2).1
    have h6 : nrm (V m) s.1.1 ^ 4 = V m s.1.1 ^ 2 * V m (s.1.1 + 1) ^ 2 := by
      calc nrm (V m) s.1.1 ^ 4 = (nrm (V m) s.1.1 ^ 2) ^ 2 := by ring
        _ = _ := by rw [h5]; ring
    rw [← h6, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
  have hyM : y ^ 4 ∈ M := by
    rw [h4]
    exact Subfield.prod_mem _ fun s _ => zpow_mem (M.mul_mem (hv _) (hv _)) _
  have hyN : y ∈ N := hA.tors y hyn D hD (by rw [hyD]; exact hq) hyM
  exact hy.mono fun m hm => by rw [hm]; exact hyN

theorem rel (hA : Alg N H M) (hJ : GoodJ J) (hN : ∀ j ∈ J, j.1 ∈ N ∧ j.2 ∈ H)
    (S : Sq J d k c0 G c P V p' v') (hU : (U : Filter ℕ) ≤ atTop) (hk : 0 < k)
    (hb : ∀ᶠ m in (U : Filter ℕ), Pat J k (P m) (V m) R b)
    (hev : Even ((Finset.range (2 * k)).filter fun i => b i ≠ none).card) :
    ∃ (a : ↥J ⊕ ↥R → ℤ) (D : ℕ) (c' : ↥R → ℤ),
      (∀ n : ↥J ⊕ ↥R → ℂ, (∀ s, ‖n s‖ = 1) → ∀ z, Hol n b (2 * k) z = (∏ s, n s ^ a s) * z) ∧
      (∀ s, a (Sum.inr s) = D * c' s) ∧ ((∀ s, c' s = 0) ∨ ∃ e : ↥R → ℤ, ∑ s, c' s * e s = 1) ∧
      ∀ᶠ m in (U : Filter ℕ), ∏ s : ↥R, nrm (V m) s.1.1 ^ c' s ∈ N ∧
        (∏ j : ↥J, j.1.1 ^ a (Sum.inl j)) * (∏ s : ↥R, nrm (V m) s.1.1 ^ c' s) ^ D = 1 := by
  obtain ⟨a, ha⟩ := hol_formula b (2 * k) hev
  obtain ⟨D, c', hD, hc', hg⟩ := gcd_split fun s : ↥R => a (Sum.inr s)
  have hq : (∏ j : ↥J, j.1.1 ^ a (Sum.inl j)) ∈ N := N_prod hA (fun j : ↥J => j.1.1) (fun j => (hN _ j.2).1) _
  have hq0 : (∏ j : ↥J, j.1.1 ^ a (Sum.inl j)) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [hA.unit _ hq]; norm_num)
  have h1 : ∀ᶠ m in (U : Filter ℕ),
      (∏ j : ↥J, j.1.1 ^ a (Sum.inl j)) * (∏ s : ↥R, nrm (V m) s.1.1 ^ c' s) ^ D = 1 := by
    filter_upwards [hb] with m hP
    have h2 := ha (fun s => (sd J k (P m) (V m) R s).1) (sd_unit hJ hP) (V m 0)
    rw [hol_pat hJ (S.bod m).1 (S.cp m) hP, Fintype.prod_sum_type] at h2
    have h3 : V m (2 * k) = V m 0 := by
      have e1 := (S.cp m).perv k
      have e2 := (S.cp m).perv 0
      rw [two_mul, e1, ← e2, zero_add]
    have h4 : V m 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [(S.cp m).unit 0]; norm_num)
    rw [h3] at h2
    have h5 := mul_right_cancel₀ h4 ((one_mul (V m 0)).trans h2)
    rw [h5]
    refine congrArg₂ (· * ·) rfl ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun s _ => ?_
    show (nrm (V m) s.1.1 ^ c' s) ^ D = nrm (V m) s.1.1 ^ a (Sum.inr s)
    rw [hc' s, mul_comm, zpow_mul, zpow_natCast]
  have h2 := prod_mem hA S hU hb (lim_dir hJ (hA.NM _ hA.I) hA.conjM
    (fun j hj => ⟨hA.NM _ (hN j hj).1, hA.HM _ (hN j hj).2⟩) S hU hk hb) c' hD (N_inv hA hq)
    (h1.mono fun m hm => eq_inv_of_mul_eq_one_right hm)
  exact ⟨a, D, c', ha, hc', hg, h2.and h1⟩
end


theorem even_two {k : ℕ} (q : ℕ → Prop) [DecidablePred q] (hq : ∀ i, q (i + k) ↔ q i) :
    Even ((Finset.range (2 * k)).filter q).card := by
  have h1 : ∀ i, (if q (k + i) then 1 else 0) = if q i then 1 else 0 := by
    intro i; simp only [add_comm k i, hq]
  rw [two_mul, Finset.card_filter, Finset.sum_range_add]
  simp only [h1]
  exact ⟨_, rfl⟩

theorem word_two {d : ℕ → St} {k : ℕ} (hd : Word d k) : Word d (2 * k) :=
  ⟨by have := hd.pos; omega, hd.ne, fun i => by rw [two_mul, ← add_assoc, hd.per, hd.per]⟩

theorem clean_two {J : Finset Side} {d : ℕ → St} {k : ℕ} {p v : ℕ → ℂ} (h : Clean J d k p v) :
    Clean J d (2 * k) p v :=
  ⟨⟨h.cp.mem, h.cp.unit, h.cp.step, h.cp.force, fun i => by rw [two_mul, ← add_assoc, h.cp.perp, h.cp.perp],
    fun i => by rw [two_mul, ← add_assoc, h.cp.perv, h.cp.perv]⟩, h.pass, h.bounce⟩

theorem offsets {H : Set ℝ} (hH : ∀ x ε : ℝ, 0 < ε → ∀ s : Finset ℝ, ∃ h ∈ H, h ∉ s ∧ |h - x| < ε) {ι : Type}
    [Fintype ι] (x : ι → ℝ) (S : Finset ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ι → ℝ, (∀ s, h s ∈ H ∧ h s ∉ S ∧ |h s - x s| < ε) ∧ Function.Injective h := by
  classical
  have key : ∀ T : Finset ι, ∃ h : ι → ℝ, (∀ s ∈ T, h s ∈ H ∧ h s ∉ S ∧ |h s - x s| < ε) ∧
      ∀ s ∈ T, ∀ s' ∈ T, h s = h s' → s = s' := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | insert a T ha ih =>
      obtain ⟨h, h1, h2⟩ := ih
      obtain ⟨y, y1, y2, y3⟩ := hH (x a) ε hε (S ∪ T.image h)
      rw [Finset.mem_union, not_or] at y2
      have ne : ∀ s ∈ T, s ≠ a := fun s hs e => ha (e ▸ hs)
      have yn : ∀ s ∈ T, h s ≠ y := fun s hs e => y2.2 (Finset.mem_image.2 ⟨s, hs, e⟩)
      have ua : Function.update h a y a = y := Function.update_self _ _ _
      have us : ∀ s ∈ T, Function.update h a y s = h s := fun s hs => Function.update_of_ne (ne s hs) _ _
      refine ⟨Function.update h a y, ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_insert.1 hs with e | hs
        · rw [e, ua]; exact ⟨y1, y2.1, y3⟩
        · rw [us s hs]; exact h1 s hs
      · intro s hs s' hs' e
        rcases Finset.mem_insert.1 hs with e1 | hs <;> rcases Finset.mem_insert.1 hs' with e2 | hs'
        · rw [e1, e2]
        · rw [e1, ua, us s' hs'] at e
          exact absurd e.symm (yn s' hs')
        · rw [e2, ua, us s hs] at e
          exact absurd e (yn s hs)
        · rw [us s hs, us s' hs'] at e
          exact h2 s hs s' hs' e
  obtain ⟨h, h1, h2⟩ := key Finset.univ
  exact ⟨h, fun s => h1 s (Finset.mem_univ _), fun s s' e => h2 s (Finset.mem_univ _) s' (Finset.mem_univ _) e⟩

theorem room {K : Set ℂ} (hK : IsCompact K) (hKb : K ⊆ Metric.closedBall 0 (1 / 4)) {n : ℂ} {h : ℝ}
    (hs : ∀ z ∈ K, ip z n < h) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K, ∀ (n' : ℂ) (h' : ℝ), ‖n' - n‖ < ε → |h' - h| < ε →
      ip z n' < h' := by
  rcases K.eq_empty_or_nonempty with e | hne
  · exact Filter.Eventually.of_forall fun ε z hz => by rw [e] at hz; exact absurd hz (Set.notMem_empty z)
  obtain ⟨z0, hz0, hm⟩ := hK.exists_isMaxOn hne (ip_cont n).continuousOn
  have h0 := hs z0 hz0
  have hδ : 0 < (h - ip z0 n) / 2 := by linarith
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε z hz n' h' h1 h2
  have h3 : ip z n ≤ ip z0 n := hm hz
  have h4 : ip z n' = ip z n + ip z (n' - n) := by simp only [ip, Complex.sub_re, Complex.sub_im]; ring
  have h5 : ‖z‖ ≤ 1 / 4 := by have := hKb hz; rwa [mem_closedBall_zero_iff] at this
  have h6 : ip z (n' - n) ≤ 1 / 4 * ε :=
    (ip_le _ _).trans (mul_le_mul h5 h1.le (norm_nonneg _) (by norm_num))
  have h7 := (abs_lt.1 h2).1
  have h8 : ε < (h - ip z0 n) / 2 := hε.2
  have h9 : 0 < ε := hε.1
  linarith

theorem finish {N : Set ℂ} {H : Set ℝ} {M : Subfield ℂ} (hA : Alg N H M) {J : Finset Side} (hJ : GoodJ J)
    (hN : ∀ j ∈ J, j.1 ∈ N ∧ j.2 ∈ H) {K : Set ℂ} (hK : IsCompact K) (hKJ : K ⊆ poly J)
    (hK1 : ∀ z ∈ K, OneAct J z) (hKi : (interior K).Nonempty) {d : ℕ → St} {k : ℕ} (hd : Word d k) {c c0 : ℝ}
    (hc : c ≤ c0) (hKc : K ⊆ Core J c0) {G : Set ℂ} (hB : Bod J c G) {p v : ℕ → ℂ} (h : CP G d k p v)
    (hgr : ∀ i, ¬ Graze J p v i) {R : Finset (Fin k)} {b : ℕ → Option (↥J ⊕ ↥R)} (hP : Pat J k p v R b)
    (hbk : ∀ i, b (i + k) = b i) {a : ↥J ⊕ ↥R → ℤ} {D : ℕ} {c' : ↥R → ℤ}
    (ha : ∀ n : ↥J ⊕ ↥R → ℂ, (∀ s, ‖n s‖ = 1) → ∀ z, Hol n b (2 * k) z = (∏ s, n s ^ a s) * z)
    (hc' : ∀ s, a (Sum.inr s) = D * c' s) (hg : (∀ s, c' s = 0) ∨ ∃ e : ↥R → ℤ, ∑ s, c' s * e s = 1)
    (hx : ∏ s : ↥R, nrm v s.1.1 ^ c' s ∈ N)
    (hr : (∏ j : ↥J, j.1.1 ^ a (Sum.inl j)) * (∏ s : ↥R, nrm v s.1.1 ^ c' s) ^ D = 1) :
    ∃ J' : Finset Side, J ⊆ J' ∧ GoodJ J' ∧ (∀ j ∈ J', j.1 ∈ N ∧ j.2 ∈ H) ∧ K ⊆ poly J' ∧ (∀ z ∈ K, OneAct J' z) ∧
      ∃ p v, Clean J' d (2 * k) p v ∧ Even ((Finset.range (2 * k)).filter fun i => v i ≠ v (i + 1)).card := by
  classical
  obtain ⟨p1, hp1, hclean⟩ := clean_of_noGraze hJ hd hB.1 h hgr
  have hKG : K ⊆ G := by
    obtain ⟨_, c1, h1, h2, h3⟩ := hB
    intro z hz
    have h4 := hKc hz
    exact h3 ⟨h4.1, fun j hj j' hj' hne => (h2.trans_le hc).le.trans (h4.2 j hj j' hj' hne)⟩
  have hne : ∀ i s, b i = some s → v i ≠ v (i + 1) := fun i s hs e => by
    have := (hP.none i).2 e
    rw [hs] at this; exact absurd this (by simp)
  -- the sides of the path
  let J1 : Finset Side := Finset.univ.image (sd J k p v R)
  have hJ1 : ∀ s, s ∈ J1 ↔ ∃ i, sd J k p v R i = s := fun s => by simp [J1]
  have hJ1' : ∀ s, s ∈ J1 ↔ s ∈ J ∨ ∃ i < k, New J p v i ∧ s = (nrm v i, ip (p (i + 1)) (nrm v i)) := by
    intro s
    rw [hJ1]
    constructor
    · rintro ⟨j | r, rfl⟩
      · exact Or.inl j.2
      · exact Or.inr ⟨r.1.1, r.1.2, hP.rep r.1 r.2, rfl⟩
    · rintro (hs | ⟨i, _, hn, rfl⟩)
      · exact ⟨Sum.inl ⟨s, hs⟩, rfl⟩
      · rcases hbi : b i with _ | (j | r)
        · exact absurd ((hP.none i).1 hbi) hn.1
        · exact absurd (hP.old i j hbi) (hn.2 _ j.2).ne
        · have h1 := sd_at hJ hB.1 h hP hbi
          refine ⟨Sum.inr r, Prod.ext h1.1 ?_⟩
          show (sd J k p v R (Sum.inr r)).2 = ip (p (i + 1)) (nrm v i)
          rw [← h1.2, h1.1]
  have hcl := clean_two (hclean J1 hJ1')
  obtain ⟨ε1, hε1, hst⟩ := stability (sd J k p v R) (sd_unit hJ hP) (sd_inj hB.1 h hP) (word_two hd) hJ1 hcl b
    (fun i => by rw [two_mul, ← add_assoc, hbk, hbk]) hP.none
    (fun i s hs => by rw [hp1 i (hne i s hs)]; exact (sd_at hJ hB.1 h hP hs).2)
  -- the new sides leave room for K
  have hKs : ∀ r : ↥R, ∀ z ∈ K, ip z (nrm v r.1.1) < ip (p (r.1.1 + 1)) (nrm v r.1.1) := by
    intro r z hz
    refine new_strict hB.1 h (hP.rep r.1 r.2) (hKG hz) fun e => ?_
    obtain ⟨x, hx1, hx2⟩ := new_slack hB h (hP.rep r.1 r.2)
    have h1 := (hKc hz).2 x.1.1 x.1.2 x.2.1 x.2.2 fun e => hx1 (Subtype.ext e)
    rw [e] at h1
    linarith
  have hrm := (Filter.eventually_all (ι := ↥R)).2 fun r => room hK (hKJ.trans hJ.small) (hKs r)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 ε1 := Ioo_mem_nhdsGT hε1
  obtain ⟨ε, hε01, hεr⟩ := (hsmall.and hrm).exists
  have hε0 : 0 < ε := hε01.1
  have hεlt : ε < ε1 := hε01.2
  obtain ⟨z', hz', hprod⟩ := approx_rel hA c' (fun r : ↥R => nrm v r.1.1) (fun r => nrm_norm (hP.rep r.1 r.2).1) hg hx
    ε hε0
  obtain ⟨h', hh', hinj⟩ := offsets hA.Hdense (fun r : ↥R => ip (p (r.1.1 + 1)) (nrm v r.1.1)) (J.image Prod.snd)
    ε hε0
  let σ : ↥J ⊕ ↥R → Side := Sum.elim (fun j => j.1) (fun r => (z' r, h' r))
  let J' : Finset Side := Finset.univ.image σ
  have hJ' : ∀ s, s ∈ J' ↔ ∃ i, σ i = s := fun s => by simp [J']
  have hKn : ∀ z ∈ K, ∀ r : ↥R, ip z (z' r) < h' r := fun z hz r =>
    hεr r z hz (z' r) (h' r) (hz' r).2 (hh' r).2.2
  have hu : ∀ s, ‖(σ s).1‖ = 1 := by
    rintro (j | r)
    · exact hJ.unit _ j.2
    · exact hA.unit _ (hz' r).1
  have hhol : ∀ z, Hol (fun s => (σ s).1) b (2 * k) z = z := by
    intro z
    have h1 : ∏ s, (σ s).1 ^ a s = 1 := by
      rw [Fintype.prod_sum_type, ← hr]
      refine congrArg₂ (· * ·) rfl ?_
      rw [← hprod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun s _ => ?_
      show z' s ^ a (Sum.inr s) = (z' s ^ c' s) ^ D
      rw [hc' s, mul_comm, zpow_mul, zpow_natCast]
    rw [ha _ hu, h1, one_mul]
  obtain ⟨p2, v2, hc2, hiff⟩ := hst σ (by
    rintro (j | r)
    · refine ⟨hu _, ?_, ?_⟩
      · show ‖j.1.1 - j.1.1‖ < ε1
        rw [sub_self, norm_zero]; exact hε1
      · show |j.1.2 - j.1.2| < ε1
        rw [sub_self, abs_zero]; exact hε1
    · exact ⟨hu _, (hz' r).2.trans hεlt, (hh' r).2.2.trans hεlt⟩) hhol J' hJ'
  have hsub : J ⊆ J' := fun j hj => (hJ' j).2 ⟨Sum.inl ⟨j, hj⟩, rfl⟩
  have hKJ' : K ⊆ poly J' := by
    intro z hz s hs
    obtain ⟨j | r, rfl⟩ := (hJ' s).1 hs
    · exact hKJ hz j.1 j.2
    · exact (hKn z hz r).le
  refine ⟨J', hsub, ⟨?_, ?_, ?_, ?_⟩, ?_, hKJ', ?_, p2, v2, hc2, ?_⟩
  · intro s hs
    obtain ⟨i, rfl⟩ := (hJ' s).1 hs
    exact hu i
  · intro s hs s' hs' e
    obtain ⟨j | r, rfl⟩ := (hJ' s).1 hs <;> obtain ⟨j' | r', rfl⟩ := (hJ' s').1 hs'
    · exact hJ.inj _ j.2 _ j'.2 e
    · exact absurd (Finset.mem_image.2 ⟨j.1, j.2, e⟩) (hh' r').2.1
    · exact absurd (Finset.mem_image.2 ⟨j'.1, j'.2, e.symm⟩) (hh' r).2.1
    · have e' : h' r = h' r' := e
      rw [hinj e']
  · obtain ⟨z0, hz0⟩ := hKi
    refine ⟨z0, fun s hs => ?_⟩
    obtain ⟨j | r, rfl⟩ := (hJ' s).1 hs
    · show ip z0 j.1.1 < j.1.2
      have t : Tendsto (fun t : ℝ => z0 + (t : ℂ) * j.1.1) (𝓝 0) (𝓝 z0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have e3 := (t.eventually (isOpen_interior.mem_nhds hz0)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      obtain ⟨u, hu1, hu0⟩ := (e3.and self_mem_nhdsWithin).exists
      have h5 := hKJ (interior_subset hu1) j.1 j.2
      rw [ip_add, ip_smul, ip_self (hJ.unit _ j.2)] at h5
      have h6 : (0 : ℝ) < u := hu0
      linarith
    · exact hKn z0 (interior_subset hz0) r
  · exact fun z hz => hJ.small fun j hj => hz j (hsub hj)
  · intro s hs
    obtain ⟨j | r, rfl⟩ := (hJ' s).1 hs
    · exact hN _ j.2
    · exact ⟨(hz' r).1, (hh' r).1⟩
  · intro z hz s hs s' hs' e e'
    obtain ⟨j | r, rfl⟩ := (hJ' s).1 hs
    · obtain ⟨j' | r', rfl⟩ := (hJ' s').1 hs'
      · exact hK1 z hz _ j.2 _ j'.2 e e'
      · exact absurd e' (hKn z hz r').ne
    · exact absurd e (hKn z hz r).ne
  · have h1 : ((Finset.range (2 * k)).filter fun i => v2 i ≠ v2 (i + 1)) =
        (Finset.range (2 * k)).filter fun i => v i ≠ v (i + 1) :=
      Finset.filter_congr fun i _ => hiff i
    rw [h1]
    refine even_two (fun i => v i ≠ v (i + 1)) fun i => ?_
    have e1 := h.perv i
    have e2 := h.perv (i + 1)
    rw [add_right_comm] at e2
    show v (i + k) ≠ v (i + k + 1) ↔ v i ≠ v (i + 1)
    rw [e1, e2]

end CaseB

theorem step_word {N H M} (hA : Alg N H M) {J : Finset Side} (hJ : GoodJ J) (hN : ∀ j ∈ J, j.1 ∈ N ∧ j.2 ∈ H)
    {K : Set ℂ} (hK : IsCompact K) (hKJ : K ⊆ poly J) (hK1 : ∀ z ∈ K, OneAct J z) (hKi : (interior K).Nonempty)
    {d : ℕ → St} {k : ℕ} (hd : Word d k) :
    ∃ J' : Finset Side, J ⊆ J' ∧ GoodJ J' ∧ (∀ j ∈ J', j.1 ∈ N ∧ j.2 ∈ H) ∧ K ⊆ poly J' ∧ (∀ z ∈ K, OneAct J' z) ∧
      ∃ p v, Clean J' d (2 * k) p v ∧ Even ((Finset.range (2 * k)).filter fun i => v i ≠ v (i + 1)).card := by
  obtain ⟨c0, hc0, hKc⟩ := core_exhaust hJ hK hKJ hK1
  by_cases hB : ∀ c, 0 < c → ∀ G p v, Bod J c G → CP G d k p v → ∃ i, New J p v i
  · obtain ⟨G, c, P, V, p', v', S⟩ := CaseB.seq_exists hJ hd hc0 hB
    have hU := Nat.hyperfilter_le_atTop
    obtain ⟨R, b, hbk, hb⟩ := CaseB.pat_unif (hyperfilter ℕ) (J := J) hd.pos (P := P) (V := V)
      (fun m i => (S.bod m).1.sub ((S.cp m).mem i)) (fun m => (S.cp m).perp) (fun m => (S.cp m).perv)
    have hev : Even ((Finset.range (2 * k)).filter fun i => b i ≠ none).card :=
      CaseB.even_two (fun i => b i ≠ none) fun i => by
        show b (i + k) ≠ none ↔ b i ≠ none
        rw [hbk]
    obtain ⟨a, D, c', ha, hc', hg, hx⟩ := CaseB.rel hA hJ hN S hU hd.pos hb hev
    obtain ⟨m, hm, hP⟩ := (hx.and hb).exists
    exact CaseB.finish hA hJ hN hK hKJ hK1 hKi hd (S.le m) hKc (S.bod m) (S.cp m) (S.gr m) hP hbk ha hc' hg
      hm.1 hm.2
  · push Not at hB
    obtain ⟨c, hc, G, p, v, hG, h, hno⟩ := hB
    obtain ⟨p', v', h1, h2⟩ := case_A hA hJ hN hd hG h hno
    exact ⟨J, Finset.Subset.refl _, hJ, hN, hKJ, hK1, p', v', h1, h2⟩

end TQ

namespace TQ
open Filter Topology ComplexConjugate

namespace Asm

/-! words -/

lemma cancel (X : List TP.Site) : ∀ Y : List TP.Site, X.IsChain (· ≠ ·) → Y.IsChain (· ≠ ·) →
    ∃ A C B, X = A ++ C ∧ Y = C.reverse ++ B ∧ (A ++ B).IsChain (· ≠ ·) := by
  induction X using List.reverseRecOn with
  | nil => intro Y _ hY; exact ⟨[], [], Y, rfl, rfl, hY⟩
  | append_singleton X a ih =>
    intro Y hX hY
    cases Y with
    | nil => exact ⟨X ++ [a], [], [], by simp, rfl, by rw [List.append_nil]; exact hX⟩
    | cons y Y =>
      by_cases h : a = y
      · subst h
        obtain ⟨A, C, B, h1, h2, h3⟩ := ih Y (List.isChain_append.1 hX).1 hY.tail
        exact ⟨A, C ++ [a], B, by simp [h1], by simp [h2], h3⟩
      · refine ⟨X ++ [a], [], y :: Y, by simp, rfl, List.isChain_append.2 ⟨hX, hY, ?_⟩⟩
        intro x hx z hz
        simp only [List.getLast?_append, List.getLast?_singleton, List.head?_cons, Option.mem_def,
          Option.some_or, Option.some.injEq] at hx hz
        rw [← hx, ← hz]; exact h

lemma word_form {v : TP.W} {t m : TP.Site} {l : List TP.Site} (h : TP.red (v * TP.shift t v) = m :: l)
    (hl : l.getLast? ≠ some (m + (t + t))) : m :: l = TP.red v ++ (TP.red v).map (· + t) := by
  obtain ⟨A, C, B, h1, h2, h3⟩ := cancel (TP.red v) ((TP.red v).map (· + t)) (TP.red_chain v)
    (by rw [← TP.red_shift]; exact TP.red_chain _)
  have h4 : TP.red (v * TP.shift t v) = A ++ B := by
    refine TP.red_eq h3 ?_
    have e1 : v = TP.pr A * TP.pr C := by rw [← TP.pr_append, ← h1, TP.pr_red]
    have e2 : TP.shift t v = (TP.pr C)⁻¹ * TP.pr B := by
      rw [← TP.pr_reverse, ← TP.pr_append, ← h2, ← TP.shift_pr, TP.pr_red]
    rw [e2, TP.pr_append]
    nth_rewrite 1 [e1]
    group
  rcases List.eq_nil_or_concat C with hC | ⟨C', c, hC⟩
  · rw [hC, List.append_nil] at h1
    rw [hC, List.reverse_nil, List.nil_append] at h2
    rw [← h, h4, h1, ← h1, h2]
  · exfalso
    have hlen := congrArg List.length h1
    have hlen2 := congrArg List.length h2
    rw [List.concat_eq_append] at hC
    rw [hC] at h1 h2 hlen hlen2
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_cons,
      List.length_nil] at hlen hlen2
    rw [h4] at h
    cases A with
    | nil =>
      have : B = [] := List.length_eq_zero_iff.1 (by simp only [List.length_nil] at hlen; omega)
      rw [this] at h
      simp at h
    | cons a A =>
      rcases List.eq_nil_or_concat B with hB | ⟨B', b, hB⟩
      · rw [hB] at hlen2
        simp only [List.length_cons, List.length_nil] at hlen hlen2
        omega
      · rw [List.concat_eq_append] at hB
        have e1 : a + t = c := by
          have := congrArg List.head? h2
          rw [h1] at this
          simpa using this
        have e2 : c + t = b := by
          have h5 : (a :: A ++ C').map (· + t) ++ [c + t] = ((C' ++ [c]).reverse ++ B') ++ [b] := by
            rw [h1, hB] at h2
            simpa [List.append_assoc] using h2
          exact List.singleton_inj.1 (List.append_inj' h5 rfl).2
        rw [hB, List.cons_append, List.cons.injEq] at h
        apply hl
        rw [← h.2, ← h.1, ← List.append_assoc, List.getLast?_append]
        simp [← e2, ← e1, add_assoc]

lemma word_mu {m : TP.Site} {l : List TP.Site} {T : TP.Site} (h : TP.IsWord m l T) :
    ∃ (k : ℕ) (t : St) (μ : ℕ → St), 0 < k ∧ T = t + t ∧ (∀ i, μ (i + k) = μ i + t) ∧
      (∀ i, μ (i + 1) ≠ μ i) ∧ m = μ 0 ∧ l = (List.range (2 * k - 1)).map fun i => μ (i + 1) := by
  obtain ⟨v, t, rfl, h1, h2⟩ := h
  have h3 := word_form h1 h2
  have hch : (m :: l).IsChain (· ≠ ·) := h1 ▸ TP.red_chain _
  generalize TP.red v = L at h3
  have hne : 0 < L.length := by
    rcases L with _ | ⟨a, L⟩
    · simp at h3
    · simp
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → St, ∀ i, μ i = L.getD (i % L.length) 0 + (i / L.length) • t := ⟨_, fun _ => rfl⟩
  have hper : ∀ i, μ (i + L.length) = μ i + t := by
    intro i
    rw [hμ, hμ, Nat.add_mod_right, Nat.add_div_right _ hne, succ_nsmul, add_assoc]
  have hlow : ∀ i (hi : i < L.length), μ i = L[i] := by
    intro i hi
    rw [hμ, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, zero_nsmul, add_zero, List.getD_eq_getElem _ _ hi]
  have hlist : m :: l = (List.range (2 * L.length)).map μ := by
    rw [h3]
    apply List.ext_getElem
    · simp; omega
    · intro i hi hi'
      rw [List.getElem_map, List.getElem_range]
      by_cases hlt : i < L.length
      · rw [List.getElem_append_left hlt, hlow i hlt]
      · rw [List.getElem_append_right (not_lt.1 hlt), List.getElem_map]
        have hj : i - L.length < L.length := by
          simp only [List.length_append, List.length_map] at hi; omega
        rw [← hlow _ hj, ← hper]
        congr 1; omega
  have hadj : ∀ i, μ (i + 1) ≠ μ i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hlt : i < L.length
      · rw [hlist] at hch
        have := List.isChain_iff_getElem.1 hch i (by simp; omega)
        simp only [List.getElem_map, List.getElem_range] at this
        exact this.symm
      · have := ih (i - L.length) (by omega)
        rw [show i + 1 = (i - L.length + 1) + L.length by omega, hper]
        nth_rewrite 2 [show i = (i - L.length) + L.length by omega]
        rw [hper]
        exact fun h => this (add_right_cancel h)
  rw [show 2 * L.length = (2 * L.length - 1) + 1 by omega, List.range_succ_eq_map, List.map_cons,
    List.map_map, List.cons.injEq] at hlist
  exact ⟨L.length, t, μ, hne, rfl, hper, hadj, hlist.1, hlist.2⟩

/-! transfer to the Euclidean plane -/

noncomputable def e : ℂ ≃ₗᵢ[ℝ] TP.E := Complex.orthonormalBasisOneI.repr

lemma e_la (m : St) : e (la m) = TP.lat m := by
  ext i
  fin_cases i <;> simp [e, la, TP.lat, Complex.orthonormalBasisOneI_repr_apply]

lemma inner_e (z w : ℂ) : inner ℝ (e z) (e w) = ip z w := by
  rw [e.inner_map_map, Complex.inner]
  simp [ip]; ring

lemma la_sub (a b : St) : la (a - b) = la a - la b := by
  apply Complex.ext <;> simp [la]

lemma la_add (a b : St) : la (a + b) = la a + la b := by
  apply Complex.ext <;> simp [la]

lemma at_sub {F : Set ℂ} {m : St} {y : TP.E} (h : y ∈ TP.at' (e '' F) m) :
    ∃ z ∈ F, y = e (z + la m) := by
  obtain ⟨z, hz, hzy⟩ := h
  exact ⟨z, hz, by rw [map_add, e_la, hzy, sub_add_cancel]⟩

lemma at_mem {F : Set ℂ} {m : St} {z : ℂ} (h : z ∈ F) : e (z + la m) ∈ TP.at' (e '' F) m :=
  ⟨z, h, by rw [map_add, e_la, add_sub_cancel_right]⟩

lemma crit {F K : Set ℂ} {μ : ℕ → St} {n : ℕ} {p v : ℕ → ℂ} (h : CP F (fun i => μ (i + 1) - μ i) n p v)
    (hp : ∀ i, p i ∈ K) : ∀ j i, TP.Crit (e '' K) (e '' F) ((List.range j).map fun s => μ (i + 1 + s))
      (e (p i + la (μ i))) (e (v i)) (e (p (i + j + 1) + la (μ (i + j + 1)))) (e (v (i + j))) := by
  have hs : ∀ i, ∃ r : ℝ, 0 ≤ r ∧ e (p (i + 1) + la (μ (i + 1))) = e (p i + la (μ i)) + r • e (v i) := by
    intro i
    obtain ⟨r, hr, h1⟩ := h.step i
    refine ⟨r, hr.le, ?_⟩
    rw [← map_smul, ← map_add]
    congr 1
    rw [la_sub] at h1
    rw [Complex.real_smul, ← h1]
    ring
  intro j
  induction j with
  | zero => intro i; exact ⟨rfl, hs i⟩
  | succ j ih =>
    intro i
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨e (p (i + 1) + la (μ (i + 1))), at_mem (hp _), hs i, e (v (i + 1)), by rw [e.norm_map, h.unit], ?_, ?_⟩
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := at_sub hy
      rw [← map_sub, ← map_sub, inner_e]
      have := h.force i z hz
      rwa [show z + la (μ (i + 1 + 0)) - (p (i + 1) + la (μ (i + 1))) = z - p (i + 1) by rw [add_zero]; ring]
    · have h5 := ih (i + 1)
      rw [show i + 1 + j = i + (j + 1) by omega] at h5
      have h6 : (fun s => μ (i + 1 + 1 + s)) = (fun s => μ (i + 1 + s)) ∘ Nat.succ := by
        funext s
        simp only [Function.comp_apply]
        congr 1; omega
      rw [← h6]
      exact h5

lemma ip_sq (a w : ℂ) (ha : ‖a‖ = 1) : ‖w‖ ^ 2 = ip a w ^ 2 + ip w (Complex.I * a) ^ 2 := by
  have h1 : a.re * a.re + a.im * a.im = 1 := by
    have := Complex.sq_norm a
    rw [ha, Complex.normSq_apply] at this
    linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [ip, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linear_combination (- (w.re * w.re + w.im * w.im)) * h1

lemma two_paths {F K : Set ℂ} (hs : F ⊆ Metric.closedBall 0 (1 / 4)) (hKF : K ⊆ F) {μ : ℕ → St} {N : ℕ} {T : St}
    (hμ : ∀ i, μ (i + (N + 2)) = μ i + T) (hne : ∀ i, μ (i + 1) ≠ μ i) {p p' v : ℕ → ℂ}
    (h : CP F (fun i => μ (i + 1) - μ i) (N + 2) p v) (h' : CP F (fun i => μ (i + 1) - μ i) (N + 2) p' v)
    (hp : ∀ i, p i ∈ K) (hp' : ∀ i, p' i ∈ K) (hw : ip (p' 0 - p 0) (Complex.I * v 0) ≠ 0) :
    TP.TwoPaths (e '' K) (e '' F) (μ 0) ((List.range (N + 1)).map fun i => μ (i + 1)) T := by
  have hl : (fun i => μ (i + 1)) = fun s => μ (0 + 1 + s) := by funext s; congr 1; omega
  have hv0 : v (N + 1 + 1) = v 0 := by have := h.perv 0; rwa [zero_add] at this
  have key : ∀ q : ℕ → ℂ, CP F (fun i => μ (i + 1) - μ i) (N + 2) q v → (∀ i, q i ∈ K) →
      TP.Crit (e '' K) (e '' F) ((List.range (N + 1)).map fun i => μ (i + 1)) (e (q 0 + la (μ 0))) (e (v 0))
        (e (q 0 + la (μ 0)) + TP.lat T) (e (v (N + 1))) ∧
      ∀ y ∈ TP.at' (e '' F) (μ 0), 0 ≤ inner ℝ (e (v (N + 1)) - e (v 0)) (y - e (q 0 + la (μ 0))) := by
    intro q hq hqK
    have hq0 : q (N + 1 + 1) = q 0 := by have := hq.perp 0; rwa [zero_add] at this
    constructor
    · have h1 := crit hq hqK (N + 1) 0
      rw [show 0 + (N + 1) + 1 = 0 + (N + 2) by omega, hq.perp, hμ, zero_add (N + 1), la_add, ← add_assoc,
        map_add e (q 0 + la (μ 0)), e_la] at h1
      rw [hl]
      exact h1
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := at_sub hy
      rw [← map_sub, ← map_sub, inner_e, add_sub_add_right_eq_sub]
      have := hq.force (N + 1) z hz
      rwa [hv0, hq0] at this
  obtain ⟨c1, d1⟩ := key p h hp
  obtain ⟨c2, d2⟩ := key p' h' hp'
  have hdiff : ∀ a b : ℂ, a ∈ F → b ∈ F → ‖a - b‖ ≤ 1 / 2 := by
    intro a b ha hb
    have h1 := hs ha
    have h2 := hs hb
    rw [mem_closedBall_zero_iff] at h1 h2
    linarith [norm_sub_le a b]
  have hww : e (p' 0 + la (μ 0)) - e (p 0 + la (μ 0)) = e (p' 0 - p 0) := by
    rw [← map_sub, add_sub_add_right_eq_sub]
  have hlt : |ip (v 0) (p' 0 - p 0)| < ‖p' 0 - p 0‖ := by
    apply abs_lt_of_sq_lt_sq _ (norm_nonneg _)
    rw [ip_sq (v 0) (p' 0 - p 0) (h.unit 0)]
    have : 0 < ip (p' 0 - p 0) (Complex.I * v 0) ^ 2 := by positivity
    linarith
  rw [abs_lt] at hlt
  refine ⟨_, at_mem (hp 0), _, at_mem (hp' 0), e (v 0), e (v (N + 1)), by rw [e.norm_map, h.unit], c1, c2, d1, d2,
    ?_, ?_, ?_⟩
  · rw [norm_sub_rev, hww, e.norm_map]
    refine (hdiff _ _ (hKF (hp' 0)) (hKF (hp 0))).trans ?_
    rw [List.range_succ_eq_map, List.map_cons]
    apply TP.le_D_cons ⟨_, Set.mem_image_of_mem e (hKF (hp 0))⟩
    intro x hx
    obtain ⟨z, hz, rfl⟩ := at_sub hx
    have h1 := TP.D_nonneg (F := e '' F) (List.map (fun i => μ (i + 1)) (List.map Nat.succ (List.range N)))
      (e (z + la (μ (0 + 1)))) (e (p 0 + la (μ 0)) + TP.lat T)
    have h2 : (1 : ℝ) ≤ ‖la (μ (0 + 1) - μ 0)‖ := by
      rw [← e.norm_map, e_la]
      exact TP.one_le_norm_lat (sub_ne_zero.2 (hne 0))
    have h3 := hdiff _ _ (hKF (hp 0)) hz
    rw [← map_sub, e.norm_map]
    have h4 : la (μ (0 + 1) - μ 0) = (p 0 - z) - (p 0 + la (μ 0) - (z + la (μ (0 + 1)))) := by
      rw [la_sub]; ring
    rw [h4] at h2
    have h5 := norm_sub_le (p 0 - z) (p 0 + la (μ 0) - (z + la (μ (0 + 1))))
    linarith
  · rw [hww, inner_e, e.norm_map]
    exact hlt.2
  · have h1 := d1 _ (at_mem (hKF (hp' 0)))
    rw [hww, inner_sub_left, inner_e, inner_e] at h1
    rw [hww, inner_e, e.norm_map]
    linarith [hlt.1]

/-! the invariant -/

lemma poly_closed (J : Finset Side) : IsClosed (poly J) := by
  have : poly J = ⋂ j ∈ J, {z | ip z j.1 ≤ j.2} := by ext z; simp [poly]
  rw [this]
  refine isClosed_biInter fun j _ => isClosed_le ?_ continuous_const
  unfold ip
  exact (Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const)

lemma poly_convex (J : Finset Side) : Convex ℝ (poly J) := by
  intro x hx y hy a b ha hb hab j hj
  have h1 := mul_le_mul_of_nonneg_left (hx j hj) ha
  have h2 := mul_le_mul_of_nonneg_left (hy j hj) hb
  have h3 : ip (a • x + b • y) j.1 = a * ip x j.1 + b * ip y j.1 := by simp [ip]; ring
  have h4 : a * j.2 + b * j.2 = j.2 := by rw [← add_mul, hab, one_mul]
  linarith

lemma clean_one {J : Finset Side} {d : ℕ → St} {k : ℕ} (hk : 0 < k) {p v : ℕ → ℂ} (h : Clean J d k p v) (i : ℕ) :
    OneAct J (p i) := by
  have h1 : p i = p (i + k - 1 + 1) := by rw [Nat.sub_add_cancel (by omega), h.cp.perp]
  rw [h1]
  intro j hj j' hj' e1 e2
  by_cases hv : v (i + k - 1) = v (i + k - 1 + 1)
  · exact absurd e1 (h.pass _ hv j hj).ne
  · obtain ⟨j₀, _, _, h3⟩ := h.bounce _ hv
    have : ∀ s ∈ J, ip (p (i + k - 1 + 1)) s.1 = s.2 → s = j₀ := fun s hs he => by
      by_contra hne
      exact (h3 s hs hne).ne he
    rw [this j hj e1, this j' hj' e2]

lemma range_compact {k : ℕ} (hk : 0 < k) {p : ℕ → ℂ} (h : ∀ i, p (i + k) = p i) : IsCompact (Set.range p) := by
  have h1 : Set.range p ⊆ p '' (Finset.range k : Set ℕ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i % k, by simpa using Nat.mod_lt i hk, Function.Periodic.map_mod_nat h i⟩
  exact (((Finset.finite_toSet _).image p).subset h1).isCompact

lemma start {N H M} (hA : Alg N H M) : ∃ J : Finset Side, GoodJ J ∧ (∀ j ∈ J, j.1 ∈ N ∧ j.2 ∈ H) ∧
    Metric.closedBall 0 (1 / 16) ⊆ poly J ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 16), OneAct J z := by
  classical
  obtain ⟨h1, H1, -, e1⟩ := hA.Hdense (1 / 8) (1 / 100) (by norm_num) ∅
  obtain ⟨h2, H2, n2, e2⟩ := hA.Hdense (1 / 8) (1 / 100) (by norm_num) {h1}
  obtain ⟨h3, H3, n3, e3⟩ := hA.Hdense (1 / 8) (1 / 100) (by norm_num) {h1, h2}
  obtain ⟨h4, H4, n4, e4⟩ := hA.Hdense (1 / 8) (1 / 100) (by norm_num) {h1, h2, h3}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n2 n3 n4
  rw [abs_lt] at e1 e2 e3 e4
  have hm : (-1 : ℂ) ∈ N := by have := hA.mul _ hA.I _ hA.I; rwa [Complex.I_mul_I] at this
  have hmI : (-Complex.I : ℂ) ∈ N := by have := hA.conjN _ hA.I; rwa [Complex.conj_I] at this
  let J : Finset Side := {(1, h1), (Complex.I, h2), (-1, h3), (-Complex.I, h4)}
  have hall : ∀ P : Side → Prop, P (1, h1) → P (Complex.I, h2) → P (-1, h3) → P (-Complex.I, h4) → ∀ j ∈ J, P j := by
    intro P a b c d j hj
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> assumption
  have hunit : ∀ j ∈ J, ‖j.1‖ = 1 := hall _ (by simp) (by simp) (by simp) (by simp)
  have hbig : ∀ j ∈ J, 1 / 16 < j.2 := hall _ (by simp only; linarith) (by simp only; linarith)
    (by simp only; linarith) (by simp only; linarith)
  have hball : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 16), ∀ j ∈ J, ip z j.1 < j.2 := by
    intro z hz j hj
    rw [mem_closedBall_zero_iff] at hz
    have h5 : ip z j.1 ≤ ‖z‖ * ‖j.1‖ := by rw [← inner_e, ← e.norm_map z, ← e.norm_map j.1]; exact real_inner_le_norm _ _
    rw [hunit j hj, mul_one] at h5
    linarith [hbig j hj]
  refine ⟨J, ⟨hunit, ?_, ⟨0, hball 0 (by simp)⟩, ?_⟩, ?_, fun z hz j hj => (hball z hz j hj).le,
    fun z hz j hj j' _ h => absurd h (hball z hz j hj).ne⟩
  · refine hall _ ?_ ?_ ?_ ?_ <;> refine hall _ ?_ ?_ ?_ ?_ <;> intro h <;> simp only at h <;>
      first | rfl | (exfalso; subst h; tauto)
  · intro z hz
    have a1 := hz (1, h1) (by simp [J])
    have a2 := hz (Complex.I, h2) (by simp [J])
    have a3 := hz (-1, h3) (by simp [J])
    have a4 := hz (-Complex.I, h4) (by simp [J])
    simp [ip] at a1 a2 a3 a4
    rw [mem_closedBall_zero_iff]
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  · exact hall _ ⟨hA.one, H1⟩ ⟨hA.I, H2⟩ ⟨hm, H3⟩ ⟨hmI, H4⟩

end Asm

open Asm in
theorem body_exists : ∃ F : Set TP.E, TP.Body F ∧ TP.NoIso F := by
  obtain ⟨N, H, M, hA⟩ := alg_exists
  refine TP.exists_body (fun K F => ∃ (J : Finset Side) (K₀ : Set ℂ), K = e '' K₀ ∧ F = e '' poly J ∧ GoodJ J ∧
    (∀ j ∈ J, j.1 ∈ N ∧ j.2 ∈ H) ∧ IsCompact K₀ ∧ K₀ ⊆ poly J ∧ (∀ z ∈ K₀, OneAct J z) ∧ (interior K₀).Nonempty) ?_ ?_ ?_
  · obtain ⟨J, h1, h2, h3, h4⟩ := start hA
    exact ⟨_, _, J, Metric.closedBall 0 (1 / 16), rfl, rfl, h1, h2, isCompact_closedBall _ _, h3, h4,
      ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds _ (by norm_num))⟩⟩
  · rintro _ _ ⟨J, K₀, rfl, rfl, hJ, -, -, hKJ, -, ⟨z, hz⟩⟩
    refine ⟨?_, ?_, ⟨e z, ?_⟩, Set.image_mono hKJ, ?_⟩
    · exact ((isCompact_closedBall _ _).of_isClosed_subset (poly_closed J) hJ.small).image e.continuous
    · exact (poly_convex J).linear_image e.toLinearEquiv.toLinearMap
    · have := e.toHomeomorph.image_interior K₀
      exact this ▸ Set.mem_image_of_mem _ hz
    · intro m hm
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hy
      obtain ⟨y, hy, hxy⟩ := at_sub hy
      have h1 := hJ.small hx
      have h2 := hJ.small hy
      rw [mem_closedBall_zero_iff] at h1 h2
      have h3 : la m = x - y := by rw [e.injective hxy]; ring
      have h4 := TP.one_le_norm_lat hm
      rw [← e_la, e.norm_map, h3] at h4
      linarith [norm_sub_le x y]
  · rintro _ _ ⟨J, K₀, rfl, rfl, hJ, hN, hK, hKJ, hK1, hKi⟩ m l T hw
    obtain ⟨k, t, μ, hk, rfl, hper, hne, rfl, rfl⟩ := word_mu hw
    have hd : Word (fun i => μ (i + 1) - μ i) k := by
      refine ⟨hk, fun i => sub_ne_zero.2 (hne i), fun i => ?_⟩
      show μ (i + k + 1) - μ (i + k) = μ (i + 1) - μ i
      rw [show i + k + 1 = i + 1 + k by omega, hper, hper, add_sub_add_right_eq_sub]
    obtain ⟨J', hJJ, hJ', hN', hKJ', hK1', p, v, hc, hev⟩ := step_word hA hJ hN hK hKJ hK1 hKi hd
    obtain ⟨p', hc', hw'⟩ := shift_clean hJ'.unit (by omega) hc hev
    obtain ⟨n, hn⟩ : ∃ n, 2 * k = n + 2 := ⟨2 * k - 2, by omega⟩
    have hsub : K₀ ∪ (Set.range p ∪ Set.range p') ⊆ poly J' := by
      rintro z (hz | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hKJ' hz
      · exact hc.cp.mem i
      · exact hc'.cp.mem i
    refine ⟨_, _, ⟨J', K₀ ∪ (Set.range p ∪ Set.range p'), rfl, rfl, hJ', hN', ?_, hsub, ?_, ?_⟩,
      Set.image_mono Set.subset_union_left, Set.image_mono fun z hz j hj => hz j (hJJ hj), ?_⟩
    · exact hK.union ((range_compact (by omega) hc.cp.perp).union (range_compact (by omega) hc'.cp.perp))
    · rintro z (hz | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hK1' z hz
      · exact clean_one (by omega) hc i
      · exact clean_one (by omega) hc' i
    · exact hKi.mono (interior_mono Set.subset_union_left)
    · have h1 := hc.cp
      have h2 := hc'.cp
      rw [hn] at h1 h2
      rw [show 2 * k - 1 = n + 1 by omega]
      refine two_paths hJ'.small hsub (fun i => ?_) hne h1 h2 (fun i => Or.inr (Or.inl ⟨i, rfl⟩))
        (fun i => Or.inr (Or.inr ⟨i, rfl⟩)) hw'
      rw [← hn, two_mul, ← add_assoc, hper, hper, add_assoc]

end TQ

/-- the statement is false -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365576.main) := TP.part1 TQ.body_exists
