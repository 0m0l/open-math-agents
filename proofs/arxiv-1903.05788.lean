import OMAStatements.S_arxiv_1903_05788

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace OMAX

open OMA.S_arxiv_1903_05788

def Phi (x : ℝ) : ℝ := 1 / Real.sqrt (1 - min x (1/2)) - 1

lemma h_lip_aux (a b : ℝ) (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    |1 / Real.sqrt (1 - a) - 1 / Real.sqrt (1 - b)| ≤ 2 * |a - b| := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  set sa := Real.sqrt (1 - a) with hsa
  set sb := Real.sqrt (1 - b) with hsb
  have hsa2 : sa ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hsb2 : sb ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
  have hsa0 : 0 ≤ sa := Real.sqrt_nonneg _
  have hsb0 : 0 ≤ sb := Real.sqrt_nonneg _
  have hsa7 : 7/10 ≤ sa := by nlinarith
  have hsb7 : 7/10 ≤ sb := by nlinarith
  have hab : a - b = (sb - sa) * (sb + sa) := by nlinarith
  have hdiff : 1 / sa - 1 / sb = (sb - sa) / (sa * sb) := by
    field_simp
  rw [hdiff, hab, abs_div, abs_mul, abs_mul, abs_of_nonneg hsa0, abs_of_nonneg hsb0,
    abs_of_pos (by positivity : 0 < sb + sa)]
  rw [div_le_iff₀ (by positivity)]
  have h1 : 0 ≤ |sb - sa| := abs_nonneg _
  have h2 : 1 ≤ 2 * ((sb + sa) * (sa * sb)) := by nlinarith [mul_le_mul hsa7 hsb7 (by norm_num) hsa0]
  nlinarith

lemma Phi_lip : LipschitzOnWith 2 Phi (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [Real.dist_eq, Phi]
  have hx' : min x (1/2) ∈ Icc (0:ℝ) (1/2) := ⟨le_min hx.1 (by norm_num), min_le_right _ _⟩
  have hy' : min y (1/2) ∈ Icc (0:ℝ) (1/2) := ⟨le_min hy.1 (by norm_num), min_le_right _ _⟩
  have := h_lip_aux _ _ hx' hy'
  have hm : |min x (1/2) - min y (1/2)| ≤ |x - y| := abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
  calc |1 / Real.sqrt (1 - min x (1/2)) - 1 - (1 / Real.sqrt (1 - min y (1/2)) - 1)|
      = |1 / Real.sqrt (1 - min x (1/2)) - 1 / Real.sqrt (1 - min y (1/2))| := by ring_nf
    _ ≤ 2 * |min x (1/2) - min y (1/2)| := this
    _ ≤ (2:NNReal) * |x - y| := by push_cast; linarith

lemma Phi_zero : Phi 0 = 0 := by simp [Phi]

lemma Phi_pos {x : ℝ} (hx : 0 < x) : 0 < Phi x := by
  unfold Phi
  have hm : 0 < min x (1/2) := lt_min hx (by norm_num)
  have hm2 : min x (1/2) ≤ 1/2 := min_le_right _ _
  have hs : Real.sqrt (1 - min x (1/2)) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hs0 : 0 < Real.sqrt (1 - min x (1/2)) := Real.sqrt_pos.2 (by linarith)
  rw [sub_pos, lt_div_iff₀ hs0]; linarith

def G : Game where
  T := 2
  pos_T := by norm_num
  eta := 0
  nonneg_eta := le_refl _
  initial := 0
  initial_mem := ⟨le_refl _, zero_le_one⟩
  residence := fun _ _ => 0
  terminal := fun i s => if i then Phi s else 0
  cost_regular := ⟨2, fun _ => (LipschitzWith.const (0:ℝ)).lipschitzOnWith.weaken (by norm_num),
    fun i => by
      cases i
      · simpa using (LipschitzWith.const (0:ℝ)).lipschitzOnWith.weaken (by norm_num)
      · simpa using Phi_lip⟩


def xc (c t : ℝ) : ℝ := c * t * (2 - c * t)
def yc (c t : ℝ) : ℝ := 2 * c / (1 - c * t)

lemma G_T : G.T = 2 := rfl
lemma G_res (i : Bool) (x : ℝ) : G.residence i x = 0 := rfl
lemma G_eta : G.eta = 0 := rfl
lemma G_term (i : Bool) (x : ℝ) : G.terminal i x = if i then Phi x else 0 := rfl
lemma G_interval : G.interval = Icc 0 2 := rfl

lemma response_xc (c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1/8) : G.response (xc c) (xc c) := by
  have hmp : G.massPath (xc c) := by
    refine ⟨by simp [xc, G], ?_, ?_⟩
    · intro t ht
      rw [G_interval] at ht
      obtain ⟨h0, h2⟩ := ht
      have : c * t ≤ 1/4 := by nlinarith
      have : 0 ≤ c * t := by positivity
      simp only [xc, mem_Icc]; constructor <;> nlinarith
    · exact (by unfold xc; fun_prop : Continuous (xc c)).continuousOn
  refine ⟨hmp, hmp, yc c, ?_, ?_⟩
  · simp only [G_T, G, if_true, Bool.false_eq_true, if_false, sub_zero]
    unfold Phi xc yc
    have h1 : min (c * 2 * (2 - c * 2)) (1/2) = c * 2 * (2 - c * 2) := by
      apply min_eq_left; nlinarith
    rw [h1]
    have h2 : 1 - c * 2 * (2 - c * 2) = (1 - 2 * c) ^ 2 := by ring
    rw [h2, Real.sqrt_sq (by linarith)]
    have : (1 - 2 * c) ≠ 0 := by linarith
    have : (1 - c * 2) ≠ 0 := by linarith
    field_simp
    ring
  · intro t ht
    rw [G_interval] at ht
    obtain ⟨h0, h2⟩ := ht
    have hct : c * t ≤ 1/4 := by nlinarith
    have hne : 1 - c * t ≠ 0 := by linarith
    have hpos : 0 < 1 - c * t := by linarith
    have hy : 0 < yc c t := by unfold yc; positivity
    constructor
    · have hd : HasDerivAt (fun t => 1 - c * t) (-(c * 1)) t :=
        ((hasDerivAt_id t).const_mul c).const_sub 1
      have h3 : HasDerivAt (yc c) ((0 * (1 - c * t) - 2 * c * -(c * 1)) / (1 - c * t) ^ 2) t := by
        have := (hasDerivAt_const t (2 * c)).div hd hne
        exact this
      apply h3.hasDerivWithinAt.congr_deriv
      rw [G_res, G_res, G_eta, abs_of_pos hy]
      unfold yc
      field_simp
      ring
    · have hd : HasDerivAt (xc c) (c * 1 * (2 - c * t) + c * t * (-(c * 1))) t :=
        ((hasDerivAt_id t).const_mul c).mul (((hasDerivAt_id t).const_mul c).const_sub 2)
      apply hd.hasDerivWithinAt.congr_deriv
      simp only [G_eta, positivePart, add_zero]
      rw [max_eq_left hy.le, max_eq_right (by linarith)]
      unfold xc yc
      field_simp
      ring

lemma not_stable : ¬ G.stableFixedPoint (fun _ => 0) := by
  rintro ⟨_, δ, hδ, hst⟩
  set c := min (1/8) (δ/8) with hcdef
  have hc0 : 0 < c := lt_min (by norm_num) (by linarith)
  have hc1 : c ≤ 1/8 := min_le_left _ _
  have hc2 : c ≤ δ/8 := min_le_right _ _
  have hclose : G.supClose (xc c) (fun _ => 0) δ := by
    intro t ht
    rw [G_interval] at ht
    obtain ⟨h0, h2⟩ := ht
    have : c * t ≤ 1/4 := by nlinarith
    have : 0 ≤ c * t := by positivity
    simp only [xc, sub_zero]
    rw [abs_lt]; constructor <;> nlinarith
  have hpos : 0 < xc c 2 := by unfold xc; nlinarith
  have := hst (fun _ => xc c) hclose (fun _ => response_xc c hc0 hc1) (xc c 2) hpos
  obtain ⟨k, hk⟩ := this.exists
  have := hk 2 (by rw [G_interval]; exact ⟨by norm_num, le_refl _⟩)
  simp only [sub_zero] at this
  rw [abs_of_pos hpos] at this
  exact lt_irrefl _ this

lemma hasDerivAt_intLeft {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun s => ∫ r in s..2, f r) (-f s) s := by
  have h : (fun s => ∫ r in s..2, f r) = fun s => -∫ r in (2:ℝ)..s, f r := by
    funext s; exact intervalIntegral.integral_symm _ _
  rw [h]
  exact (hf.integral_hasStrictDerivAt 2 s).hasDerivAt.neg

def Bf (c : ℝ) (p : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in s..2, c * p r
def Ef (c : ℝ) (p : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp (Bf c p s)
def Df (φ c : ℝ) (p : ℝ → ℝ) (s : ℝ) : ℝ := 1 / φ + (c + 1/2) * ∫ r in s..2, Ef c p r
def Ff (φ c : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ := Ef c p (min t 2) / Df φ c p (min t 2)

section
variable {φ c : ℝ} {p : ℝ → ℝ}

lemma Bf_deriv (hp : Continuous p) (s : ℝ) : HasDerivAt (Bf c p) (-(c * p s)) s :=
  hasDerivAt_intLeft (by fun_prop) s

lemma Bf_cont (hp : Continuous p) : Continuous (Bf c p) :=
  continuous_iff_continuousAt.2 fun s => (Bf_deriv hp s).continuousAt

lemma Ef_deriv (hp : Continuous p) (s : ℝ) :
    HasDerivAt (Ef c p) (Ef c p s * (-(c * p s))) s :=
  (Bf_deriv hp s).exp

lemma Ef_cont (hp : Continuous p) : Continuous (Ef c p) :=
  Real.continuous_exp.comp (Bf_cont hp)

lemma Df_deriv (hp : Continuous p) (s : ℝ) :
    HasDerivAt (Df φ c p) ((c + 1/2) * (-(Ef c p s))) s :=
  ((hasDerivAt_intLeft (Ef_cont hp) s).const_mul (c + 1/2)).const_add (1/φ)

lemma Df_cont (hp : Continuous p) : Continuous (Df φ c p) :=
  continuous_iff_continuousAt.2 fun s => (Df_deriv hp s).continuousAt

lemma Df_pos (hφ : 0 < φ) (hc : 0 ≤ c) {s : ℝ} (hs : s ≤ 2) : 0 < Df φ c p s := by
  unfold Df
  have : 0 ≤ ∫ r in s..2, Ef c p r :=
    intervalIntegral.integral_nonneg hs (fun u _ => (Real.exp_pos _).le)
  have : 0 < 1 / φ := by positivity
  have : 0 ≤ (c + 1/2) * ∫ r in s..2, Ef c p r := by positivity
  linarith

lemma Ff_cont (hφ : 0 < φ) (hc : 0 ≤ c) (hp : Continuous p) : Continuous (Ff φ c p) := by
  unfold Ff
  have hm : Continuous fun t : ℝ => min t 2 := by fun_prop
  exact ((Ef_cont hp).comp hm).div ((Df_cont hp).comp hm)
    (fun t => (Df_pos hφ hc (min_le_right t 2)).ne')

lemma Ff_pos (hφ : 0 < φ) (hc : 0 ≤ c) (t : ℝ) : 0 < Ff φ c p t := by
  unfold Ff
  exact div_pos (Real.exp_pos _) (Df_pos hφ hc (min_le_right t 2))

lemma Ff_two : Ff φ c p 2 = φ := by
  simp [Ff, Df, Ef, Bf]

lemma Ff_deriv (hφ : 0 < φ) (hc : 0 ≤ c) (hp : Continuous p) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) :
    HasDerivWithinAt (Ff φ c p) ((c + 1/2) * Ff φ c p t ^ 2 - c * p t * Ff φ c p t)
      (Icc 0 2) t := by
  have hD := Df_pos (φ := φ) (p := p) hφ hc ht.2
  have h := (Ef_deriv (c := c) hp t).div (Df_deriv (φ := φ) hp t) hD.ne'
  have hFt : Ff φ c p t = Ef c p t / Df φ c p t := by
    simp [Ff, min_eq_left ht.2]
  refine (h.hasDerivWithinAt.congr (f₁ := Ff φ c p) ?_ hFt).congr_deriv ?_
  · intro x hx; simp [Ff, min_eq_left hx.2]
  · rw [hFt]; field_simp; ring
end

def phiN (N k : ℕ) : ℝ := Phi (((N - k : ℕ) : ℝ) / N)

def Wf (N : ℕ) : ℕ → ℝ → ℝ
  | 0 => Ff (phiN N 0) 0 (fun _ => 0)
  | k+1 => Ff (phiN N (k+1)) ((k:ℝ)+1) (Wf N k)

lemma phiN_pos {N k : ℕ} (hk : k < N) : 0 < phiN N k := by
  unfold phiN
  apply Phi_pos
  have : (0:ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have : (0:ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hk)
  positivity

lemma Wf_props (N : ℕ) : ∀ k, k < N → Continuous (Wf N k) ∧ ∀ t, 0 < Wf N k t
  | 0, hk => ⟨Ff_cont (phiN_pos hk) le_rfl continuous_const, Ff_pos (phiN_pos hk) le_rfl⟩
  | k+1, hk => by
    have ih := Wf_props N k (by omega)
    exact ⟨Ff_cont (phiN_pos hk) (by positivity) ih.1, Ff_pos (phiN_pos hk) (by positivity)⟩

def uN (N : ℕ) (i : Bool) (k : ℕ) (t : ℝ) : ℝ := if i = true then (if k < N then Wf N k t else 0) else 0

lemma uN_nonneg (N : ℕ) (k : ℕ) (t : ℝ) : 0 ≤ uN N true k t := by
  unfold uN
  split_ifs with h1 h2
  · exact (Wf_props N k h2).2 t |>.le
  · exact le_rfl
  · exact le_rfl

lemma control_true (N k : ℕ) (t : ℝ) : control (uN N) N true k t = uN N true k t := by
  unfold OMA.S_arxiv_1903_05788.control positivePart
  simp only [Bool.not_true]
  rw [show uN N false (N - k) t = 0 by simp [uN], sub_zero, max_eq_left (uN_nonneg N k t)]

lemma control_false (N k : ℕ) (t : ℝ) : control (uN N) N false k t = 0 := by
  unfold OMA.S_arxiv_1903_05788.control positivePart
  simp only [Bool.not_false]
  rw [show uN N false k t = 0 by simp [uN], zero_sub]
  exact max_eq_right (by linarith [uN_nonneg N (N - k) t])

lemma hjb (N : ℕ) (hN : 0 < N) : G.finiteHJB N (uN N) := by
  intro i k hk
  cases i
  · refine ⟨by simp [uN, G_term], ?_⟩
    intro t ht
    have : (uN N false k) = fun _ => 0 := by funext t; simp [uN]
    rw [this]
    apply (hasDerivWithinAt_const _ _ (0:ℝ)).congr_deriv
    simp [G_res, G_eta, control_false, uN]
  · rcases Nat.lt_or_ge k N with hkN | hkN
    · refine ⟨?_, ?_⟩
      · simp only [uN, if_true, hkN, G_term, otherZeroShare]
        cases k with
        | zero => rw [G_T]; simp only [Wf]; rw [Ff_two]; simp [phiN]
        | succ j => rw [G_T]; simp only [Wf]; rw [Ff_two]; simp [phiN]
      · intro t ht
        rw [G_interval] at ht
        have hfun : uN N true k = Wf N k := by funext t; simp [uN, hkN]
        rw [hfun]
        simp only [control_true, control_false, G_res, G_eta, Bool.not_true, add_zero, zero_mul,
          mul_zero, sub_zero]
        have hW : uN N true k t = Wf N k t := by simp [uN, hkN]
        rw [hW]
        cases k with
        | zero =>
          have := Ff_deriv (φ := phiN N 0) (c := 0) (p := fun _ => 0) (phiN_pos hkN) le_rfl
            continuous_const ht
          rw [G_interval]
          refine this.congr_deriv ?_
          simp [Wf]; ring
        | succ j =>
          have hj : j < N := by omega
          have := Ff_deriv (φ := phiN N (j+1)) (c := (j:ℝ)+1) (p := Wf N j) (phiN_pos hkN)
            (by positivity) (Wf_props N j hj).1 ht
          rw [G_interval]
          refine this.congr_deriv ?_
          have hprev : uN N true (j + 1 - 1) t = Wf N j t := by simp [uN, hj]
          rw [hprev]
          simp only [Wf]; push_cast; ring
    · have hkN' : k = N := le_antisymm hk hkN
      subst hkN'
      refine ⟨?_, ?_⟩
      · simp [uN, G_term, otherZeroShare, Phi_zero]
      · intro t ht
        have : (uN k true k) = fun _ => 0 := by funext t; simp [uN]
        rw [this]
        apply (hasDerivWithinAt_const _ _ (0:ℝ)).congr_deriv
        simp [G_res, G_eta, control_true, control_false, uN]

def cpath (N : ℕ) : CountPath N :=
  ⟨fun _ => 0, fun _ => ⟨1, one_pos, fun _ _ => rfl⟩, fun _ => ⟨1, one_pos, 0, fun _ _ => rfl⟩⟩

lemma cpath_apply (N : ℕ) (r : ℝ) : (cpath N) r = 0 := rfl

lemma meas_eval (N : ℕ) (r : ℝ) (l : ℕ) : Measurable (fun w : CountPath N => w r = l) := by
  have h1 : Measurable (fun w : CountPath N => w.counts r) :=
    (measurable_pi_apply r).comp (comap_measurable _)
  have h2 : Measurable (fun i : Fin (N+2) => i.val = l) := Measurable.of_discrete
  exact h2.comp h1

lemma rate_zero (N : ℕ) (t : ℝ) (l : ℕ) : G.countRate (uN N) N t 0 l = 0 := by
  unfold Game.countRate
  simp [control_true, G_eta, uN]

lemma countLaw_ok (N : ℕ) : G.countLaw N (uN N) 0 (Measure.dirac (cpath N)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [ae_dirac_iff (measurableSet_setOfPred.2 (meas_eval N 0 0))]
    rfl
  · intro m obs seen s hs hobs t ht l hl
    have key : ∀ r k, (Measure.dirac (cpath N)
        {w : CountPath N | (∀ j, w (obs j) = seen j) ∧ w r = k}).toReal =
        if ((∀ j, 0 = seen j) ∧ 0 = k) then 1 else 0 := by
      intro r k
      have hm : MeasurableSet {w : CountPath N | (∀ j, w (obs j) = seen j) ∧ w r = k} :=
        measurableSet_setOfPred.2 ((Measurable.forall fun j => meas_eval N _ _).and (meas_eval N _ _))
      rw [Measure.dirac_apply' _ hm]
      by_cases h : (∀ j, 0 = seen j) ∧ 0 = k
      · rw [if_pos h, Set.indicator_of_mem]
        · simp
        · simpa [cpath_apply] using h
      · rw [if_neg h, Set.indicator_of_notMem]
        · simp
        · simpa [cpath_apply] using h
    simp_rw [key]
    have hsum : (∑ k ∈ Finset.range (N+2),
        (if ((∀ j, 0 = seen j) ∧ 0 = k) then (1:ℝ) else 0) * G.countRate (uN N) N t k l) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = 0
      · subst hk; rw [rate_zero, mul_zero]
      · rw [if_neg (fun h => hk h.2.symm), zero_mul]
    rw [hsum]
    exact hasDerivWithinAt_const _ _ _

lemma fluid : G.fluidLimit (fun _ => 0) := by
  refine ⟨⟨rfl, fun _ _ => ⟨le_rfl, zero_le_one⟩, continuousOn_const⟩,
    fun _ => 0, uN, fun N => Measure.dirac (cpath N),
    fun N hN => ⟨Nat.zero_le _, hjb N hN, countLaw_ok N⟩, ?_, ?_⟩
  · simp only [Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  · intro ε hε
    have : ∀ N : ℕ, ((Measure.dirac (cpath N)) {w : CountPath N | ∀ t ∈ G.interval,
        |((w t : ℕ) : ℝ) / ((N+1 : ℕ) : ℝ) - 0| < ε}).toReal = 1 := by
      intro N
      rw [Measure.dirac_apply_of_mem]
      · simp
      · intro t _
        simp [cpath_apply, hε]
    simp_rw [this]
    exact tendsto_const_nhds

end OMAX

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05788.main := by
  intro h
  exact OMAX.not_stable ((h OMAX.G (fun _ => 0)).1 OMAX.fluid)
