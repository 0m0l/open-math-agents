import OMAStatements.S_orbital_phase_orthonormalisation_kinetic_bound

/-!
# Prescribed moduli and bounded kinetic energy

The orbitals use one real function p with multipliers exp(i 2^j p).
Each upper triangular Gram entry is a moment at a different positive frequency.

* `mass_le` and `cutoff` bound the price of transitions independently of their scale.
* `splitting` and `tree` give small moments for an arbitrary finite list of frequencies
  and measures, allowing the same measure to occur several times.
* `zero_response` corrects the small errors to zero in a compact parameter ball.
* `orthogonal_phase` uses normalized products of amplitudes as the measures.
  The translation estimate in `orbital_energy` then gives the required inequality.
-/

open OMA.S_orbital_phase_orthonormalisation_kinetic_bound
open MeasureTheory Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

namespace Orbital
abbrev X := Space

lemma qmem {V : Type} [NormedAddCommGroup V] (f : X → V) {h : ℝ} (hh : h ≠ 0) :
    (∑ i : Fin 3, diffSq f (Pi.single i h)) / h ^ 2 ∈ quotients f :=
  ⟨h, hh, rfl⟩

variable {V : Type} [NormedAddCommGroup V] {f : X → V} {u : X → ℝ}

lemma qne (f : X → V) : (quotients f).Nonempty := ⟨_, qmem f one_ne_zero⟩

lemma sqint (hf : MemLp f 2 volume) : Integrable (fun x => ‖f x‖ ^ 2) := by
  exact MemLp.integrable_norm_pow (p := 2) (by simpa using hf) (by decide)

lemma uint (hu : MemLp u 2 volume) : Integrable (fun x => u x ^ 2) := by
  simpa [Real.norm_eq_abs] using sqint hu

lemma dint (hf : MemLp f 2 volume) (y : X) :
    Integrable (fun x => ‖f (x+y) - f x‖ ^ 2) :=
  sqint ((hf.comp_measurePreserving (measurePreserving_add_right volume y)).sub hf)

lemma dpos (f : X → V) (y : X) : 0 ≤ diffSq f y :=
  integral_nonneg fun _ => sq_nonneg _

lemma enpos (hf : H1 f) : 0 ≤ kinetic f :=
  le_trans (div_nonneg (Finset.sum_nonneg fun _ _ => dpos _ _) (sq_nonneg _))
    (le_csSup hf.2 (qmem f one_ne_zero))

lemma enabs (hf : H1 f) : H1 (fun x => ‖f x‖) := by
  refine ⟨hf.1.norm, kinetic f, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (sq_nonneg _))
    (le_csSup hf.2 (qmem f hh))
  intro i _
  apply integral_mono (dint hf.1.norm _) (dint hf.1 _)
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _) _

lemma dadd (hf : MemLp f 2 volume) (y z : X) :
    diffSq f (y+z) ≤ 2 * diffSq f y + 2 * diffSq f z := by
  unfold diffSq
  rw [← integral_add_left_eq_self (μ := volume)
    (fun x => ‖f (x + z) - f x‖ ^ 2) y, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((dint hf y).const_mul _) (((dint hf z).comp_add_left y).const_mul _)]
  apply integral_mono (dint hf _) (((dint hf y).const_mul 2).add
    (((dint hf z).comp_add_left y).const_mul 2))
  intro x
  simp only [Pi.add_apply]
  rw [add_comm y x, add_assoc]
  nlinarith [sq_nonneg (‖f (x + y) - f x‖ - ‖f (x + (y+z)) - f (x+y)‖),
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
      (f (x + (y+z))) (f (x+y)) (f x)) 2]

lemma dall (hf : H1 f) (y : X) :
    diffSq f y ≤ 12 * kinetic f * ‖y‖ ^ 2 := by
  have h (i : Fin 3) : diffSq f (Pi.single i (y i)) ≤ kinetic f * ‖y‖ ^ 2 := by
    by_cases hz : y i = 0
    · simpa [hz, diffSq] using mul_nonneg (enpos hf) (sq_nonneg ‖y‖)
    refine le_trans (Finset.single_le_sum (f := fun j : Fin 3 => diffSq f (Pi.single j (y i)))
      (fun j _ => dpos _ _) (Finset.mem_univ i)) ?_
    refine le_trans ((div_le_iff₀ (sq_pos_of_ne_zero hz)).mp
      (le_csSup hf.2 (qmem f hz))) (mul_le_mul_of_nonneg_left ?_ (enpos hf))
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
  let v (i : Fin 3) : X := Pi.single i (y i)
  have hv : v 0 + v 1 + v 2 = y := by
    ext i; fin_cases i <;> simp [v]
  calc
    _ = diffSq f (v 0 + v 1 + v 2) := by rw [hv]
    _ ≤ _ := by
      change ∀ i, diffSq f (v i) ≤ _ at h
      linarith [dadd hf.1 (v 0 + v 1) (v 2), dadd hf.1 (v 0) (v 1), h 0, h 1, h 2, dpos f (v 2)]

def mass (u : X → ℝ) (a : X) (r : ℝ) := ∫ x in ball a r, u x ^ 2

/-- Average translations over a ball of radius 8r. The factor 512 comes from the
volume ratio in dimension three and exceeds twice the squared dilation factor. -/
lemma mass_step (hu : H1 u) (a : X) {r : ℝ} (hr : 0 < r) :
    512 * (mass u a r - 1536 * kinetic u * r^2) ≤ 2 * mass u a (9*r) := by
  let s := ball a r
  let t := ball (0:X) (8*r)
  let g := fun y x : X => u (x+y) ^ 2
  have hi := uint hu.1
  have hp : Integrable (Function.uncurry g) ((volume.restrict t).prod volume) := by
    have : IsFiniteMeasure (volume.restrict t) := ⟨by
      rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have ha := measurePreserving_prod_add_right (volume.restrict t) (volume : Measure X)
    have hm := hi.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp ha.quasiMeasurePreserving)
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun y => hi.comp_add_right y, ?_⟩
    change Integrable (fun y => ∫ x, ‖u (x+y) ^ 2‖) (volume.restrict t)
    simp only [Real.norm_eq_abs, abs_pow, sq_abs,
      integral_add_right_eq_self (fun x => u x ^ 2)]
    exact integrable_const _
  have hp' : Integrable (Function.uncurry g) ((volume.restrict t).prod (volume.restrict s)) :=
    hp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  let B := mass u a r - 1536 * kinetic u * r^2
  have h₁ : (∫ _ in t, B) ≤ ∫ y in t, ∫ x in s, 2 * g y x := by
    apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hp'.const_mul 2).integral_prod_left measurableSet_ball
    intro y hy
    have dy : diffSq u y ≤ 12 * kinetic u * (8*r)^2 := by
      refine (dall hu y).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by have := enpos hu; positivity))
      simpa [t, mem_ball] using (mem_ball.mp hy).le
    have hh : mass u a r ≤ (∫ x in s, 2 * g y x) + 2 * diffSq u y := by
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral (s := s) (dint hu.1 y)
          (Eventually.of_forall fun _ => sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)))
      rw [← integral_const_mul, ← integral_add (((hi.comp_add_right y).const_mul 2).integrableOn)
        (((dint hu.1 y).const_mul 2).integrableOn)]
      apply integral_mono hi.integrableOn
        ((((hi.comp_add_right y).const_mul 2).add ((dint hu.1 y).const_mul 2)).integrableOn)
      intro x
      simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (2 * u (x+y) - u x)]
    dsimp [B]
    linarith
  rw [integral_integral_swap (hp'.const_mul 2)] at h₁
  have h₂ : (∫ x in s, ∫ y in t, 2 * g y x) ≤ ∫ _ in s, 2 * mass u a (9*r) := by
    apply setIntegral_mono_on (hp'.const_mul 2).integral_prod_right
      (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
    intro x hx
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold mass
    rw [← integral_indicator (measurableSet_ball (x := a) (ε := 9*r)), ← integral_add_left_eq_self (μ := volume) _ x]
    have hj := (hi.indicator (measurableSet_ball (x := a) (ε := 9*r))).comp_add_left x
    refine le_trans ?_ (setIntegral_le_integral (s := t) hj
      (Eventually.of_forall fun y => indicator_nonneg (fun z _ => sq_nonneg _) _))
    apply setIntegral_mono_on (hi.comp_add_left x).integrableOn hj.integrableOn measurableSet_ball
    intro y hy
    have hxy : x+y ∈ ball a (9*r) := by
      have hh := dist_triangle (x+y) x a
      rw [show dist (x+y) x = ‖y‖ by simp [dist_eq_norm]] at hh
      have hny : ‖y‖ < 8*r := by simpa [t, mem_ball] using hy
      exact mem_ball.mpr (by linarith [mem_ball.mp hx])
    rw [indicator_of_mem hxy]
  have hh := h₁.trans h₂
  simp only [s, t, setIntegral_const, smul_eq_mul, measureReal_def,
    Real.volume_pi_ball _ hr, Real.volume_pi_ball _ (show 0 < 8*r by positivity), Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (2*r)^3),
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (2*(8*r))^3)] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (2*r)^3 by positivity)
  change (2*r)^3 * (512 * B) ≤ _
  linarith


lemma mass_le (hu : H1 u) (a : X) {r : ℝ} (hr : 0 < r) :
    mass u a r ≤ 3000 * kinetic u * r^2 := by
  let M := ∫ x, u x ^ 2
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have aux (n : ℕ) : ∀ t : ℝ, 0 < t →
      mass u a t ≤ 3000 * kinetic u * t^2 + (1/2 : ℝ)^n * M := by
    induction n with
    | zero =>
      intro t _
      rw [pow_zero, one_mul]
      apply le_add_of_nonneg_of_le (by have := enpos hu; positivity)
      exact setIntegral_le_integral (uint hu.1) (Eventually.of_forall fun x => sq_nonneg _)
    | succ n ih =>
      intro t ht
      rw [pow_succ _ n]
      linarith [mass_step hu a ht, ih (9*t) (by positivity),
        mul_nonneg (enpos hu) (sq_nonneg t), mul_nonneg (pow_nonneg
          (by norm_num : (0:ℝ) ≤ 1/2) n) hM]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const M
  simpa using ge_of_tendsto' (hlim.const_add (3000 * kinetic u * r^2)) (fun n => aux n r hr)

/-- A bound on phase increments P that works against every squared amplitude.
The integrable majorant keeps the estimate closed under addition and rescaling. -/
def Control (C : ℝ) (P : X → X → ℝ) : Prop :=
  (∀ x z, 0 ≤ P x z) ∧ ∀ (u : X → ℝ), H1 u → ∀ y : X,
    ∃ g : X → ℝ, Integrable g ∧ (∀ x, u x ^ 2 * (P (x+y) x)^2 ≤ g x) ∧
      (∫ x, g x) ≤ C * kinetic u * ‖y‖ ^ 2

variable {C D : ℝ} {P Q : X → X → ℝ}

lemma Control.add (hp : Control C P) (hq : Control D Q) :
    Control (2*C+2*D) (fun x z => P x z + Q x z) := by
  refine ⟨fun x z => add_nonneg (hp.1 x z) (hq.1 x z), ?_⟩
  intro u hu y
  obtain ⟨g,hg,pg,eg⟩ := hp.2 u hu y
  obtain ⟨f,hf,pf,ef⟩ := hq.2 u hu y
  refine ⟨_, (hg.const_mul 2).add (hf.const_mul 2), ?_, ?_⟩
  · intro x
    simp only [Pi.add_apply]
    nlinarith only [pg x, pf x, sq_nonneg (u x * (P (x+y) x - Q (x+y) x))]
  · simp only [Pi.add_apply]
    rw [integral_add (hg.const_mul _) (hf.const_mul _), integral_const_mul, integral_const_mul]
    linarith

lemma Control.scale (hp : Control C P) {k : ℝ} (hk : 0 ≤ k) :
    Control (k^2*C) (fun x z => k * P x z) := by
  refine ⟨fun x z => mul_nonneg hk (hp.1 x z), ?_⟩
  intro u hu y
  obtain ⟨g,hg,pg,eg⟩ := hp.2 u hu y
  refine ⟨_, hg.const_mul (k^2), ?_, ?_⟩
  · intro x
    rw [mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (pg x) (sq_nonneg _)
  · rw [integral_const_mul, mul_assoc (k^2), mul_assoc (k^2)]
    exact mul_le_mul_of_nonneg_left eg (sq_nonneg _)

lemma control_zero : Control 0 (fun _ _ => 0) := by
  refine ⟨fun _ _ => le_rfl, fun u hu y => ⟨fun _ => 0, integrable_zero _ _ _, ?_, ?_⟩⟩ <;> simp


lemma cutoff (a : X) {r t k : ℝ} (hr : 0 < r) (hk : 0 < k) (ht : t ≤ 2*r) :
    ∃ b : X → ℝ, Continuous b ∧ (∀ x, b x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ ball a (t-r/k), b x = 1) ∧ (∀ x ∉ ball a t, b x = 0) ∧
      Control (24000*k^2) (fun x z => |b x - b z|) := by
  let b := fun x => min 1 (max 0 ((t - dist x a) * (k/r)))
  have bk : r/k * (k/r) = 1 := by field_simp
  have bo (x) (hx : x ∉ ball a t) : b x = 0 := by
    have h : t ≤ dist x a := le_of_not_gt hx
    simp [b, max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (show 0 ≤ k/r by positivity))]
  refine ⟨b, by unfold b; fun_prop, fun x => ⟨le_min zero_le_one (le_max_left _ _),
    min_le_left _ _⟩, ?_, bo, fun _ _ => abs_nonneg _, ?_⟩
  · intro x hx
    apply min_eq_left
    apply le_max_of_le_right
    exact bk ▸ (show r/k * (k/r) ≤ (t-dist x a) * (k/r) from
      mul_le_mul_of_nonneg_right (by linarith [mem_ball.mp hx]) (by positivity))
  intro u hu y
  let w := fun a : X => (ball a (2*r)).indicator (fun x => u x ^ 2)
  have hw (c) : Integrable (w c) := (uint hu.1).indicator measurableSet_ball
  have wn c x : 0 ≤ w c x := indicator_nonneg (fun _ _ => sq_nonneg _) _
  refine ⟨_, ((hw a).add (hw (a-y))).mul_const ((‖y‖*(k/r))^2), ?_, ?_⟩
  · intro x
    simp only [Pi.add_apply]
    have lip : |b (x+y) - b x| ≤ ‖y‖*(k/r) := by
      have h : |dist (x+y) a - dist x a| ≤ ‖y‖ := by
        simpa [dist_eq_norm] using abs_dist_sub_le (x+y) x a
      unfold b
      rw [abs_le] at h ⊢
      have h₁ := mul_le_mul_of_nonneg_right h.1 (show 0 ≤ k/r by positivity)
      have h₂ := mul_le_mul_of_nonneg_right h.2 (show 0 ≤ k/r by positivity)
      constructor <;> simp only [min_def, max_def] <;> split_ifs <;>
        linarith [show 0 ≤ ‖y‖*(k/r) by positivity]
    by_cases h : x ∈ ball a t ∨ x+y ∈ ball a t
    · refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) lip 2) (sq_nonneg _)
        (add_nonneg (wn _ _) (wn _ _))
      rcases h with h|h
      · exact le_add_of_le_of_nonneg (by rw [show w a x = u x ^ 2 from
          indicator_of_mem (ball_subset_ball ht h) _]) (wn _ _)
      · have hh : x ∈ ball (a-y) (2*r) := by
          rw [mem_ball, dist_eq_norm, show x-(a-y) = x+y-a by abel, ← dist_eq_norm]
          exact (mem_ball.mp h).trans_le ht
        exact le_add_of_nonneg_of_le (wn _ _) (by rw [show w (a-y) x = u x ^ 2 from
          indicator_of_mem hh _])
    · push Not at h
      rw [bo _ h.1, bo _ h.2, sub_self, abs_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact mul_nonneg (add_nonneg (wn _ _) (wn _ _)) (sq_nonneg _)
  · simp only [Pi.add_apply, integral_mul_const, integral_add (hw a) (hw (a-y))]
    have hm (c : X) : (∫ x, w c x) ≤ 3000 * kinetic u * (2*r)^2 := by
      unfold w
      rw [integral_indicator measurableSet_ball]
      exact mass_le hu c (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add (hm a) (hm (a-y))) (sq_nonneg _)) ?_
    field_simp
    linarith


/-- A measure may have its own ball bound. Its constant will only be used to
find a starting scale and never enters the uniform cost. -/
def Diffuse (μ : Measure X) := ∃ K : ℝ, ∀ (a : X) (r : ℝ), 0 < r →
  μ.real (ball a r) ≤ K*r^2

lemma big_ball (μ : Measure X) [IsFiniteMeasure μ] (hp : 0 < μ.real univ) :
    ∃ r : ℝ, 0 < r ∧ μ.real univ / 2 < μ.real (ball 0 r) := by
  have h := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n : ℕ => ball (0:X) (n:ℝ))
    (fun _ _ h => ball_subset_ball (Nat.cast_le.mpr h))
  rw [iUnion_ball_nat] at h
  obtain ⟨n, hn, hv⟩ := ((eventually_gt_atTop 0).and
    (((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h).eventually
      (lt_mem_nhds (show μ.real univ / 2 < μ.real univ by linarith)))).exists
  exact ⟨n, by exact_mod_cast hn, hv⟩

lemma half_scale (μ : Measure X) [IsFiniteMeasure μ] (hd : Diffuse μ)
    (hp : 0 < μ.real univ) :
    ∃ (a : X) (r : ℝ), 0 < r ∧ μ.real univ / 2 < μ.real (ball a (4*r)) ∧
      ∀ b, μ.real (ball b (2*r)) ≤ μ.real univ / 2 := by
  obtain ⟨R,hR,h0⟩ := big_ball μ hp
  obtain ⟨K,hK⟩ := hd
  by_contra! hc
  have step : ∀ n : ℕ, ∃ a, μ.real univ / 2 < μ.real (ball a (R*(1/2)^n)) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simpa using h0⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      have hb := hc a (R*(1/2)^n/4) (by positivity) (by
        rwa [show 4 * (R*(1/2)^n/4) = R*(1/2)^n by ring])
      rwa [show R*(1/2)^(n+1) = 2*(R*(1/2)^n/4) by ring]
  have hlim := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul R).pow 2).const_mul K
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (show K*(R*0)^2 < μ.real univ/2 by
    simpa using half_pos hp))).exists
  obtain ⟨a,ha⟩ := step n
  exact (not_lt.mpr (hK a _ (by positivity : 0 < R*(1/2)^n))) (hn.trans ha)

lemma balanced :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/2 ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ],
      Diffuse μ → 0 < μ.real univ →
      ∃ (a : X) (r : ℝ), 0 < r ∧ c * μ.real univ ≤ μ.real (ball a r) ∧
        μ.real (ball a (2*r)) ≤ μ.real univ / 2 := by
  obtain ⟨s,hs⟩ := (isCompact_closedBall (0:X) 4).elim_finite_subcover
    (fun x : X => ball x 1) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (by norm_num)⟩)
  let c : ℝ := 1 / (2*(s.card+1:ℝ))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc, (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) s.card])), ?_⟩
  intro μ _ hd hp
  obtain ⟨a,r,hr,ha,hb⟩ := half_scale μ hd hp
  let U := fun b : X => ball (a + r • b) r
  have sub : ball a (4*r) ⊆ ⋃ b ∈ s, U b := by
    intro x hx
    let z := r⁻¹ • (x - a)
    have hz : z ∈ closedBall (0:X) 4 := by
      rw [mem_closedBall, dist_zero_right]
      dsimp [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ hr,
        ← dist_eq_norm]
      linarith [mem_ball.mp hx]
    obtain ⟨b,hbs,hbz⟩ := mem_iUnion₂.mp (hs hz)
    apply mem_iUnion₂.mpr
    refine ⟨b,hbs,?_⟩
    have he : a + r • z = x := by
      unfold z; rw [smul_inv_smul₀ hr.ne']; abel
    change dist x (a+r • b) < r
    rw [← he, dist_add_left]
    apply lt_of_le_of_lt (dist_smul_pair r z b)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball.mp hbz)
  by_contra! hn
  have ht : μ.real (ball a (4*r)) ≤ ∑ _b ∈ s, c * μ.real univ := by
    refine (measureReal_mono sub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le s U).trans ?_)
    refine Finset.sum_le_sum fun b _ => le_of_not_gt fun h =>
      (not_lt.mpr (hb (a+r • b))) (hn (a+r • b) r hr h.le)
  rw [Finset.sum_const, nsmul_eq_mul] at ht
  have he : 2 * (s.card+1:ℝ) * c = 1 := by unfold c; field_simp
  nlinarith only [ha, ht, mul_pos hc hp, congrArg (fun v => v * μ.real univ) he]


lemma Control.mono (hp : Control C P) (hC : C ≤ D)
    (hn : ∀ x z, 0 ≤ Q x z) (hle : ∀ x z, Q x z ≤ P x z) : Control D Q := by
  refine ⟨hn, fun u hu y => ?_⟩
  obtain ⟨g,hg,pg,eg⟩ := hp.2 u hu y
  refine ⟨g,hg,fun x => le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hn _ _) (hle _ _) 2) (sq_nonneg _)) (pg x), ?_⟩
  exact eg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (enpos hu)) (sq_nonneg _))

lemma thin (F : ℝ → ℝ) (r M : ℝ) (hr : 0 < r) (h0 : 0 ≤ F r) (h1 : F (2*r) ≤ M)
    (k : ℕ) (hk : 0 < (k:ℝ)) :
    ∃ t, r ≤ t - r/k ∧ t ≤ 2*r ∧ F t - F (t-r/k) ≤ M/k := by
  have e : (k:ℝ)*(r/k) = r := by field_simp
  have e' : (k:ℝ)*(M/k) = M := by field_simp
  by_contra! hn
  have step (n : ℕ) (hnk : n ≤ k) (hn0 : 0 < n) :
      (n:ℝ)*(M/k) < F (r + n*(r/k)) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have hle : (n:ℝ)*(M/k) ≤ F (r + n*(r/k)) := by
        by_cases h : n = 0
        · simpa [h]
        exact (ih (by omega) (by omega)).le
      have hn' : (n.succ:ℝ)*(r/k) ≤ r := le_trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hnk : (n.succ:ℝ) ≤ k) (by positivity)) e.le
      have he : r + (n.succ:ℝ)*(r/k) - r/k = r + n*(r/k) := by push_cast; ring
      have hx := hn (r + (n.succ:ℝ)*(r/k)) (by rw [he]; exact le_add_of_nonneg_right (by positivity)) (by linarith)
      rw [he] at hx
      push_cast at hx ⊢
      linarith
  have hh := step k le_rfl (by exact_mod_cast hk)
  rw [e,e', ← two_mul] at hh
  exact (not_lt.mpr h1) hh

def Splits (q : ℝ) := ∀ (μ : Measure X) [IsFiniteMeasure μ], Diffuse μ →
    ∀ s : Set X, MeasurableSet s → ∀ (k : ℕ), 0 < (k:ℝ) →
    ∃ (l v : Set X) (b : X → ℝ), MeasurableSet l ∧ MeasurableSet v ∧ l ⊆ v ∧ v ⊆ s ∧
      μ.real l ^ 2 + μ.real (s \ v) ^ 2 ≤ q * μ.real s ^ 2 ∧
      μ.real (v \ l) ≤ μ.real s / k ∧
      Continuous b ∧ (∀ x, b x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ l, b x = 1) ∧ (∀ x ∈ s \ v, b x = 0) ∧
      Control (24000*(k:ℝ)^2) (fun x z => |b x - b z|)

/-- The two children are l and s ∖ v. Discard a thin shell v ∖ l on which
the cutoff interpolates between the two values. -/
lemma splitting : ∃ q, 0 ≤ q ∧ q < 1 ∧ Splits q := by
  obtain ⟨c,hc,hc',hb⟩ := balanced
  refine ⟨1-c, by linarith, by linarith, ?_⟩
  intro μ _ hd s hs k hk
  by_cases hm : μ.real s = 0
  · refine ⟨s,s,fun _ => 1,hs,hs,Subset.rfl,Subset.rfl,?_,?_,continuous_const,
      fun _ => ⟨zero_le_one,le_rfl⟩,fun _ _ => rfl,?_,?_⟩
    · simp [hm]
    · simp [hm]
    · simp
    · exact control_zero.mono (by positivity) (fun _ _ => abs_nonneg _) (by simp)
  have hd' : Diffuse (μ.restrict s) := by
    obtain ⟨K,hK⟩ := hd
    refine ⟨K, fun a r hr => ?_⟩
    rw [measureReal_restrict_apply measurableSet_ball]
    exact (measureReal_mono inter_subset_left).trans (hK a r hr)
  obtain ⟨a,r,hr,hl,hu⟩ := hb (μ.restrict s) hd' (by
    rw [measureReal_restrict_apply_univ]; exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hm))
  rw [measureReal_restrict_apply_univ, measureReal_restrict_apply measurableSet_ball] at hl hu
  let A := fun t => ball a t ∩ s
  have hA (t) : MeasurableSet (A t) := measurableSet_ball.inter hs
  have ha : Monotone A := fun _ _ h => inter_subset_inter (ball_subset_ball h) Subset.rfl
  obtain ⟨t,ht,ht',hg⟩ := thin (fun z => μ.real (A z)) r (μ.real s) hr
    measureReal_nonneg (measureReal_mono inter_subset_right) k hk
  obtain ⟨b,hb1,hb2,hb3,hb4,hb5⟩ := cutoff a hr hk ht'
  have hsub := ha (show t-r/k ≤ t by exact sub_le_self _ (by positivity))
  refine ⟨A (t-r/k), A t,b,hA _,hA _,hsub,inter_subset_right,?_,?_,hb1,hb2,
    fun x hx => hb3 x hx.1, fun x hx => hb4 x (fun he => hx.2 ⟨he,hx.1⟩), hb5⟩
  · rw [measureReal_sdiff (show A t ⊆ s from inter_subset_right) (hA t)]
    have h₁ : μ.real (A (t-r/k)) ≤ μ.real (A t) := measureReal_mono hsub
    have h₂ := (measureReal_mono (ha ht')).trans hu
    have h₃ := hl.trans (measureReal_mono (ha ht))
    have hs0 : 0 ≤ μ.real s := measureReal_nonneg
    have h₄ : μ.real (A (t-r/k)) ≤ (1-c)*μ.real s := by nlinarith
    have h₅ : μ.real s - μ.real (A t) ≤ (1-c)*μ.real s := by linarith
    have h₆ : 0 ≤ (1-c)*μ.real s := mul_nonneg (by linarith) hs0
    nlinarith only [mul_le_mul_of_nonneg_right h₄ (measureReal_nonneg (μ := μ) (s := A (t-r/k))),
      mul_le_mul_of_nonneg_right h₅ (show 0 ≤ μ.real s - μ.real (A t) by linarith),
      mul_le_mul_of_nonneg_left h₁ h₆]
  · rwa [measureReal_sdiff hsub (hA _)]


def wave (t : ℝ) := Complex.exp (t * Complex.I)

@[simp] lemma wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]
lemma wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  simp [wave,add_mul,Complex.exp_add]
lemma wave_pi : wave Real.pi = -1 := Complex.exp_pi_mul_I
lemma wave_conj (s : ℝ) : conj (wave s) = wave (-s) := by
  apply mul_left_cancel₀ (show wave s ≠ 0 from Complex.exp_ne_zero _)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, wave_norm, ← wave_add]
  simp

lemma wave_lip (s t : ℝ) : ‖wave s - wave t‖ ≤ 2 * |s-t| := by
  by_cases h : |s-t| ≤ 1
  · have he : wave s - wave t = (wave (s-t) - 1) * wave t := by
      rw [sub_mul, one_mul, ← wave_add, sub_add_cancel]
    rw [he, norm_mul, wave_norm, mul_one]
    have hh : ‖((s-t:ℝ):ℂ) * Complex.I‖ = |s-t| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simpa only [wave, hh] using Complex.norm_exp_sub_one_le (hh.trans_le h)
  · have := norm_sub_le (wave s) (wave t)
    rw [wave_norm, wave_norm] at this
    linarith

lemma wave_cont : Continuous wave := by unfold wave; fun_prop

variable {ι : Type}

/-- Average each term with its translate by a half period, then select a translate
with sum no greater than the average. -/
lemma antiperiod (s : Finset ι) (d : ι → ℝ) (F : ι → ℝ → ℝ)
    (h : ∀ i t, F i (t + d i) = - F i t) :
    ∃ t : ℝ, |t| ≤ ∑ i ∈ s, |d i| ∧ ∑ i ∈ s, F i t ≤ 0 := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t,ht,hf⟩ := ih (fun i x => F i x + F i (x + d a)) (by
      intro i x
      rw [h, add_right_comm, h, neg_add])
    rw [Finset.sum_add_distrib] at hf
    rw [Finset.sum_insert ha]
    by_cases he : F a t + ∑ i ∈ s, F i t ≤ 0
    · exact ⟨t,le_add_of_nonneg_of_le (abs_nonneg _) ht, by rwa [Finset.sum_insert ha]⟩
    · refine ⟨t + d a, (abs_add_le _ _).trans (by linarith), ?_⟩
      rw [Finset.sum_insert ha, h]
      linarith

variable [Fintype ι]

lemma rotate (w : ι → ℝ) (hw : ∀ i, w i ≠ 0) (A B : ι → ℂ) :
    ∃ t : ℝ, |t| ≤ ∑ i, |Real.pi / w i| ∧
      (∑ i, ‖wave (w i * t) * A i + B i‖^2) ≤ (∑ i, ‖A i‖^2) + ∑ i, ‖B i‖^2 := by
  obtain ⟨t,ht,h⟩ := antiperiod Finset.univ (fun i => Real.pi / w i)
    (fun i x => 2 * (wave (w i*x) * A i * conj (B i)).re) (by
      intro i x
      rw [mul_add, mul_div_cancel₀ _ (hw i), wave_add, wave_pi]
      simp; ring)
  refine ⟨t,ht,?_⟩
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq (wave _), wave_norm, one_pow, one_mul, Finset.sum_add_distrib]
  exact add_le_of_nonpos_right h

def moment (μ : Measure X) (s : Set X) (w : ℝ) (p : X → ℝ) :=
  ∫ x in s, wave (w * p x) ∂μ

lemma moment_le (μ : Measure X) [IsFiniteMeasure μ] (s : Set X) (w : ℝ) (p : X → ℝ) :
    ‖moment μ s w p‖ ≤ μ.real s := by
  simpa [moment] using norm_setIntegral_le_of_norm_le_const
    (f := fun x => wave (w*p x)) (C := 1) (measure_lt_top μ s) (by simp)

lemma bounded_int {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (h : Continuous f)
    {M : ℝ} (hn : ∀ x, ‖f x‖ ≤ M) : Integrable f μ :=
  (integrable_const M).mono' h.aestronglyMeasurable (Eventually.of_forall hn)

lemma glue_moment (μ : Measure X) [IsFiniteMeasure μ] {s l v : Set X}
    (hs : MeasurableSet s) (hl : MeasurableSet l) (hv : MeasurableSet v) (hlv : l ⊆ v) (hvs : v ⊆ s)
    {p f g : X → ℝ} (hp : Continuous p) (t w : ℝ)
    (h₁ : ∀ x ∈ l, p x = t + f x) (h₂ : ∀ x ∈ s \ v, p x = g x) :
    moment μ s w p = (wave (w*t) * moment μ l w f + moment μ (s \ v) w g) +
      moment μ (v \ l) w p := by
  have hi : Integrable (fun x => wave (w * p x)) μ :=
    bounded_int (wave_cont.comp (continuous_const.mul hp)) (M := 1) (by simp)
  have he : moment μ l w p = wave (w*t) * moment μ l w f := by
    unfold moment
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hl (fun x hx => by rw [h₁ x hx, mul_add, wave_add])
  have he' : moment μ (s \ v) w p = moment μ s w p - moment μ v w p :=
    setIntegral_sdiff hv hi.integrableOn hvs
  have hg : moment μ (s \ v) w g = moment μ (s \ v) w p := by
    exact setIntegral_congr_fun (hs.diff hv) (fun x hx => by rw [h₂ x hx])
  have hd : moment μ (v \ l) w p = moment μ v w p - moment μ l w p :=
    setIntegral_sdiff hl hi.integrableOn hlv
  rw [← he, hg, he', hd]; ring


def Cheap (C B : ℝ) (p : X → ℝ) : Prop :=
  Continuous p ∧ (∀ x, |p x| ≤ B) ∧ Control C (fun x y => |p x-p y|)

lemma cheap_glue {B T D : ℝ} {p f g b : X → ℝ} {t : ℝ}
    (hf : Cheap C B f) (hg : Cheap C B g)
    (hb : Continuous b) (hb' : ∀ x, b x ∈ Icc (0:ℝ) 1)
    (hc : Control D (fun x y => |b x - b y|))
    (ht : |t| ≤ T) (hp : ∀ x, p x = b x * (t + f x) + (1-b x) * g x) :
    Cheap (2*(2*C+2*C)+2*((T+B+B)^2*D)) (T+B+B) p := by
  have hB := (abs_nonneg _).trans (hf.2.1 0)
  have hT := (abs_nonneg _).trans ht
  have h1 x : |t+f x| ≤ T+B := (abs_add_le _ _).trans (add_le_add ht (hf.2.1 _))
  have h2 x : |t+f x-g x| ≤ T+B+B := (abs_sub _ _).trans (add_le_add (h1 _) (hg.2.1 _))
  have h3 x : |b x| ≤ 1 := by rw [abs_of_nonneg (hb' x).1]; exact (hb' x).2
  have h4 x : |1-b x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hb' x).1,(hb' x).2]
  refine ⟨?_, fun x => ?_, ?_⟩
  · rw [funext hp]
    exact (hb.mul (continuous_const.add hf.1)).add ((continuous_const.sub hb).mul hg.1)
  · rw [hp]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (h3 x)).trans (h1 x))
      ((mul_le_of_le_one_left (abs_nonneg _) (h4 x)).trans (hg.2.1 x))
  · apply ((hf.2.2.add hg.2.2).add (hc.scale (show 0 ≤ T+B+B by positivity))).mono le_rfl
      (fun _ _ => abs_nonneg _)
    intro x y
    rw [hp, hp, show b x * (t + f x) + (1-b x) * g x - (b y * (t+f y) + (1-b y)*g y) =
      (b x * (f x - f y) + (1-b x)*(g x-g y)) + (t+f y-g y)*(b x-b y) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (h3 x))
        (mul_le_of_le_one_left (abs_nonneg _) (h4 x))
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h2 _) (abs_nonneg _)

lemma norm_error {x a b : ℂ} {M d : ℝ} (he : x = a + b)
    (hm : ‖x‖ ≤ M) (hd : ‖b‖ ≤ d) :
    ‖x‖^2 ≤ ‖a‖^2 + 2*M*d := by
  have h : ‖x‖ - ‖a‖ ≤ d := by rw [he]; linarith [norm_add_le a b]
  nlinarith only [sq_nonneg (‖x‖-‖a‖), mul_le_mul_of_nonneg_left h (norm_nonneg x),
    mul_le_mul_of_nonneg_right hm ((norm_nonneg _).trans hd)]

lemma dom_real {ν μ : Measure X} [IsFiniteMeasure μ] (h : ν ≤ μ) (s : Set X) :
    ν.real s ≤ μ.real s := ENNReal.toReal_mono (measure_ne_top μ _) (h s)

set_option maxHeartbeats 1200000 in
/-- Rotate the two children relative to one another to make the summed cross term
nonpositive. The squared masses contract by q at every level. The cost depends
on the depth, the frequencies and the shell tolerance, uniformly in all measures. -/
lemma tree (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    {q : ℝ} (hq : 0 ≤ q) (hsplit : Splits q) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) (hk : 0 < (k:ℝ)) (hsmall : (Fintype.card ι:ℝ)*2/k ≤ (1-q)*δ) (n : ℕ) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ], Diffuse μ →
      ∀ (ν : ι → Measure X) [∀ i, IsFiniteMeasure (ν i)], (∀ i, ν i ≤ μ) → ∀ s, MeasurableSet s →
      ∃ p : X → ℝ, Cheap C B p ∧
        (∑ i, ‖moment (ν i) s (w i) p‖^2) ≤
        ((Fintype.card ι:ℝ)*q^n+δ)*μ.real s ^ 2 := by
  let m : ℝ := Fintype.card ι
  have hm : 0 ≤ m := by unfold m; positivity
  have normle {μ : Measure X} [IsFiniteMeasure μ] {ν : ι → Measure X} [∀ i, IsFiniteMeasure (ν i)]
      (hν : ∀ i, ν i ≤ μ) (i) s p : ‖moment (ν i) s (w i) p‖ ≤ μ.real s :=
    (moment_le _ _ _ _).trans (dom_real (hν i) s)
  induction n with
  | zero =>
    refine ⟨0,0,le_rfl,le_rfl,?_⟩
    intro μ _ hd ν _ hν s hs
    refine ⟨fun _ => 0,
      ⟨continuous_const,by simp,by simpa using control_zero⟩, ?_⟩
    refine (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (normle hν i s (fun _ => 0)) 2)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) (sq_nonneg _)
  | succ n ih =>
    obtain ⟨C,B,hC,hB,ih⟩ := ih
    let T := ∑ i, |Real.pi / w i|
    have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨2*(2*C+2*C)+2*((T+B+B)^2*(24000*(k:ℝ)^2)),T+B+B,by positivity,
      by positivity,?_⟩
    intro μ _ hd ν _ hν s hs
    specialize ih μ hd ν hν
    obtain ⟨l,v,b,hl,hv,hlv,hvs,hsq,htiny,hb,hb',hlb,hrb,hc⟩ :=
      hsplit μ hd s hs k hk
    obtain ⟨f,hf,hfl⟩ := ih l hl
    obtain ⟨g,hg,hgr⟩ := ih (s \ v) (hs.diff hv)
    let A := fun i => moment (ν i) l (w i) f
    let L := fun i => moment (ν i) (s \ v) (w i) g
    obtain ⟨t,ht,hr⟩ := rotate w hw A L
    let p := fun x => b x * (t + f x) + (1-b x)*g x
    have hp := cheap_glue hf hg hb hb' hc ht (p := p) (fun _ => rfl)
    refine ⟨p,hp,?_⟩
    have hstep (i) : ‖moment (ν i) s (w i) p‖^2 ≤
        ‖wave (w i*t) * A i + L i‖^2 + 2 * μ.real s * (μ.real s / k) := by
      apply norm_error (glue_moment (ν i) hs hl hv hlv hvs hp.1 t (w i) (f := f) (g := g)
        (by intro x hx; simp [p,hlb x hx]) (by intro x hx; simp [p,hrb x hx]))
      · exact normle hν i s p
      exact (normle hν i _ p).trans htiny
    refine (Finset.sum_le_sum (fun i _ => hstep i)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
    refine (add_le_add (hr.trans (add_le_add hfl hgr)) le_rfl).trans ?_
    have hq' : 0 ≤ m*q^n+δ := by positivity
    have hex : (Fintype.card ι:ℝ) * (2 * μ.real s * (μ.real s / k)) =
        ((Fintype.card ι:ℝ)*2/k)*μ.real s^2 := by ring
    rw [hex, ← mul_add]
    refine (add_le_add (mul_le_mul_of_nonneg_left hsq hq')
      (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _))).trans ?_
    unfold m
    apply le_of_eq
    ring


lemma probability_real (μ : Measure X) [IsProbabilityMeasure μ] : μ.real univ = 1 := by
  simp [measureReal_def]

lemma real_sum (ν : ι → Measure X) [∀ i, IsFiniteMeasure (ν i)] (s : Set X) :
    (Measure.sum ν).real s = ∑ i, (ν i).real s := by
  rw [measureReal_def, Measure.sum_apply_of_countable, tsum_fintype,
    ENNReal.toReal_sum (fun i _ => measure_ne_top (ν i) s)]
  rfl

lemma diffuse_sum (ν : ι → Measure X) [∀ i, IsFiniteMeasure (ν i)]
    (hd : ∀ i, Diffuse (ν i)) : Diffuse (Measure.sum ν) := by
  unfold Diffuse at *
  choose K hK using hd
  refine ⟨∑ i, K i,fun a r hr => ?_⟩
  rw [real_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hK i a r hr

def osc (w : ℝ) (p : X → ℝ) (x : X) := wave (w*p x)

lemma osc_cont {p : X → ℝ} (hp : Continuous p) (w : ℝ) : Continuous (osc w p) :=
  wave_cont.comp (continuous_const.mul hp)

@[simp] lemma osc_norm (w : ℝ) (p : X → ℝ) (x : X) : ‖osc w p x‖ = 1 := wave_norm _

lemma osc_int {μ : Measure X} [IsFiniteMeasure μ] {p : X → ℝ} (hp : Continuous p)
    (w : ℝ) : Integrable (osc w p) μ := bounded_int (osc_cont hp w) (M := 1) (by simp)

lemma approx (w : ι → ℝ) (hw : ∀ i, w i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, Diffuse (ν i)) →
      ∃ p : X → ℝ, Continuous p ∧ Control C (fun x y => |p x-p y|) ∧
        ∀ i, ‖∫ x, osc (w i) p x ∂ν i‖ ≤ ε := by
  obtain ⟨q,hq,hq',hsplit⟩ := splitting
  let m : ℝ := Fintype.card ι
  have hm : 0 ≤ m := by unfold m; positivity
  let δ := ε^2 / (2*(m^2+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : (1-q)*δ > 0 := mul_pos (by linarith) hδ
  obtain ⟨k,hk⟩ := exists_nat_gt (m*2/((1-q)*δ))
  have hk' : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hsmall : m*2/k ≤ (1-q)*δ := by
    rw [div_le_iff₀ hk', mul_comm ((1-q)*δ)]
    exact ((div_lt_iff₀ hd).mp hk).le
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul m
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (show m*0 < δ by simpa))).exists
  change m*q^n < δ at hn
  obtain ⟨C,B,hC,_,h⟩ := tree w hw hq hsplit hδ k hk' hsmall n
  refine ⟨C,hC,?_⟩
  intro ν _ hν
  have hf : IsFiniteMeasure (Measure.sum ν) := by rw [Measure.sum_fintype]; infer_instance
  obtain ⟨p,hp,hs⟩ := h (Measure.sum ν) (diffuse_sum ν hν) ν (Measure.le_sum ν) univ
    MeasurableSet.univ
  have he : (Measure.sum ν).real univ = m := by rw [real_sum]; simp [m]
  rw [he] at hs
  refine ⟨p,hp.1,hp.2.2,fun i => ?_⟩
  have hi := (Finset.single_le_sum (f := fun j => ‖moment (ν j) univ (w j) p‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
  have hb : (m*q^n+δ)*m^2 ≤ ε^2 := by
    have hd' : δ * (2*(m^2+1)) = ε^2 := by unfold δ; field_simp
    nlinarith only [hδ,hd',mul_le_mul_of_nonneg_right hn.le (sq_nonneg m)]
  have hh := hi.trans hb
  simp only [moment, Measure.restrict_univ] at hh
  unfold osc
  nlinarith

def Good (w : ι → ℝ) (ν : ι → Measure X) (p : X → ℝ) (ε : ℝ) : Prop :=
  (∀ i, ‖∫ x, osc (w i) p x ∂ν i‖ ≤ ε) ∧
  (∀ i j, ‖∫ x, osc (w i+w j) p x ∂ν i‖ ≤ ε) ∧
  (∀ i j, i ≠ j → ‖∫ x, osc (w i-w j) p x ∂ν i‖ ≤ ε)

lemma good_phase (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i) (hinj : Function.Injective w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, Diffuse (ν i)) → ∃ p : X → ℝ, Continuous p ∧
        Control C (fun x y => |p x-p y|) ∧ Good w ν p ε := by
  classical
  let f : ι × Option (ι × Bool) → ℝ := fun z =>
    match z.2 with
    | none => w z.1
    | some (j,true) => w z.1 + w j
    | some (j,false) => if z.1 = j then w j else w z.1 - w j
  have hf : ∀ z, f z ≠ 0 := by
    rintro ⟨i, _|⟨j,_|_⟩⟩
    · exact (show 0 < w i by linarith [hw i]).ne'
    · change (if i = j then w j else w i - w j) ≠ 0
      split
      · linarith [hw j]
      · exact sub_ne_zero.mpr (hinj.ne (by assumption))
    · exact (show 0 < w i + w j by linarith [hw i,hw j]).ne'
  obtain ⟨C,hC,h⟩ := approx f hf hε
  refine ⟨C,hC,?_⟩
  intro ν _ hd
  obtain ⟨p,hp,hpc,hg⟩ := h (fun z => ν z.1) (fun z => hd z.1)
  refine ⟨p,hp,hpc,fun i => hg (i,none), fun i j => hg (i,some (j,true)), ?_⟩
  intro i j hij
  simpa only [f, if_neg hij] using hg (i,some (j,false))


/-- Real correction with one complex parameter per frequency. The linear term
at frequency i contains the parameter i and moments at sums and differences. -/
def adjust (w : ι → ℝ) (p : X → ℝ) (d : ι → ℂ) (x : X) :=
  ∑ j, 2 * (d j * conj (osc (w j) p x)).im

lemma adjust_cont (w : ι → ℝ) {p : X → ℝ} (hp : Continuous p) (d : ι → ℂ) :
    Continuous (adjust w p d) := by
  unfold adjust
  have h := osc_cont hp
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (Complex.continuous_im.comp (continuous_const.mul
    (continuous_star.comp (h (w j)))))

lemma adjust_sub (w : ι → ℝ) (p : X → ℝ) (t d : ι → ℂ) (x : X) :
    adjust w p (t-d) x = adjust w p t x - adjust w p d x := by
  simp [adjust,sub_mul,mul_sub,Finset.sum_sub_distrib]

lemma adjust_bound (w : ι → ℝ) (p : X → ℝ) (d : ι → ℂ) (x : X) :
    |adjust w p d x| ≤ (Fintype.card ι:ℝ) * (2 * ‖d‖) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (j : ι) : |2 * (d j * conj (osc (w j) p x)).im| ≤ 2 * ‖d‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (Complex.abs_im_le_norm _).trans ?_
    simpa using norm_le_pi_norm d j
  simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => h j

lemma adjust_space (w : ι → ℝ) (p : X → ℝ) (d : ι → ℂ) (hd : ‖d‖ ≤ 1) (x y : X) :
    |adjust w p d x - adjust w p d y| ≤ (∑ j, 4 * |w j|) * |p x-p y| := by
  unfold adjust
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, ← Complex.sub_im, ← mul_sub, ← map_sub, abs_mul, abs_of_pos
    (by norm_num : (0:ℝ) < 2)]
  apply le_trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num))
  rw [norm_mul,Complex.norm_conj]
  have hb := mul_le_of_le_one_left (norm_nonneg (osc (w j) p x - osc (w j) p y))
    ((norm_le_pi_norm d j).trans hd)
  have hw : ‖osc (w j) p x - osc (w j) p y‖ ≤ 2*(|w j| * |p x-p y|) := by
    rw [← abs_mul, mul_sub]; exact wave_lip _ _
  linarith

def pert (w : ι → ℝ) (p : X → ℝ) (t : ι → ℂ) : X → ℝ :=
  fun x => p x + adjust w p t x

lemma pert_cont (w : ι → ℝ) {p : X → ℝ} (hp : Continuous p) (t : ι → ℂ) :
    Continuous (pert w p t) := hp.add (adjust_cont w hp t)

lemma pert_control (w : ι → ℝ) {p : X → ℝ} (hp : Control C (fun x y => |p x-p y|))
    {t : ι → ℂ} (ht : ‖t‖ ≤ 1) :
    Control ((1+∑ j, 4 * |w j|)^2*C) (fun x y => |pert w p t x - pert w p t y|) := by
  apply (hp.scale (show 0 ≤ 1+∑ j, 4 * |w j| by positivity)).mono le_rfl (fun _ _ => abs_nonneg _)
  intro x y
  unfold pert
  rw [add_sub_add_comm,add_mul,one_mul]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (adjust_space _ _ _ ht _ _))

def response (w : ι → ℝ) (ν : ι → Measure X) (p : X → ℝ) (t : ι → ℂ) (i : ι) :=
  ∫ x, osc (w i) (pert w p t) x ∂ν i

lemma response_cont (w : ι → ℝ) (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    {p : X → ℝ} (hp : Continuous p) : Continuous (response w ν p) := by
  apply continuous_pi
  intro i
  let L := 2 * |w i| * (Fintype.card ι:ℝ) * 2
  apply LipschitzWith.continuous (K := ⟨L, by unfold L; positivity⟩)
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro t s
  unfold response
  rw [← integral_sub (osc_int (pert_cont w hp t) _) (osc_int (pert_cont w hp s) _)]
  refine le_trans (norm_integral_le_of_norm_le_const (C := L * ‖t-s‖) ?_) ?_
  · apply Eventually.of_forall
    intro x
    apply (wave_lip _ _).trans
    simp only [pert, ← mul_sub, add_sub_add_left_eq_sub, ← adjust_sub,abs_mul]
    have h := mul_le_mul_of_nonneg_left (adjust_bound w p (t-s) x) (abs_nonneg (w i))
    unfold L
    linarith
  · rw [probability_real,mul_one]; exact le_rfl

def imag (r : ℝ) : ℂ := r * Complex.I

@[simp] lemma imag_norm (r : ℝ) : ‖imag r‖ = |r| := by
  rw [imag, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma wave_remainder (u v : ℝ) (hv : |v| ≤ 1) :
    ‖wave (u-v) - wave u + imag v‖ ≤ |v| * (|v| + 2*|u|) := by
  have h : ‖wave (-v) - 1 + imag v‖ ≤ |v|^2 := by
    have he : imag (-v) = -imag v := by simp [imag]
    have hh := Complex.norm_exp_sub_one_sub_id_le
      (x := imag (-v)) (by simpa using hv)
    rw [imag_norm,abs_neg,he,sub_neg_eq_add] at hh
    change ‖Complex.exp (-imag v) - 1 + imag v‖ ≤ |v|^2 at hh
    rw [show Complex.exp (-imag v) = wave (-v) by rw [← he]; rfl] at hh
    exact hh
  have hg := wave_lip u 0
  rw [wave_zero, sub_zero] at hg
  rw [sub_eq_add_neg u v, wave_add,
    show wave u * wave (-v) - wave u + imag v =
      wave u * (wave (-v) - 1 + imag v) + (1 - wave u) * imag v by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,wave_norm,one_mul,imag_norm,norm_sub_rev 1]
  nlinarith only [h, mul_le_mul_of_nonneg_right hg (abs_nonneg v)]


def term (w : ι → ℝ) (p : X → ℝ) (d : ι → ℂ) (i j : ι) (x : X) :=
  d j * osc (w i - w j) p x - conj (d j) * osc (w i + w j) p x

def tangent (w : ι → ℝ) (p : X → ℝ) (d : ι → ℂ) (i : ι) (x : X) :=
  (w i:ℂ) * ∑ j, term w p d i j x

lemma tangent_eq (w : ι → ℝ) (p : X → ℝ) (d : ι → ℂ) (i : ι) (x : X) :
    tangent w p d i x = osc (w i) p x * imag (w i * adjust w p d x) := by
  have he : imag (adjust w p d x) =
      ∑ j, (d j * conj (osc (w j) p x) - conj (d j) * osc (w j) p x) := by
    unfold imag adjust
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Complex.sub_conj, map_mul, starRingEnd_self_apply]
  rw [show imag (w i * adjust w p d x) = (w i:ℂ) * imag (adjust w p d x) by
    rw [imag,imag,Complex.ofReal_mul, mul_assoc],he,mul_left_comm (osc _ _ _)]
  unfold tangent
  rw [Finset.mul_sum (s := Finset.univ) (a := osc (w i) p x)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold term osc
  rw [wave_conj,sub_mul,add_mul,sub_eq_add_neg (w i * p x),wave_add,wave_add]
  ring

omit [Fintype ι] in
lemma term_int (w : ι → ℝ) {p : X → ℝ} (hp : Continuous p)
    (d : ι → ℂ) (i j : ι) {μ : Measure X} [IsFiniteMeasure μ] :
    Integrable (term w p d i j) μ :=
  ((osc_int hp _).const_mul _).sub ((osc_int hp _).const_mul _)

lemma tangent_int (w : ι → ℝ) {p : X → ℝ} (hp : Continuous p)
    (d : ι → ℂ) (i : ι) {μ : Measure X} [IsFiniteMeasure μ] :
    Integrable (tangent w p d i) μ :=
  (integrable_finsetSum _ fun j _ => term_int w hp d i j).const_mul _

variable {w : ι → ℝ} {ν : ι → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
  {p : X → ℝ} {ε L : ℝ}

lemma linear_error (hp : Continuous p) (hg : Good w ν p ε) (hε : 0 ≤ ε)
    (hw : ∀ i, |w i| * (Fintype.card ι:ℝ) * 2 ≤ L) (d : ι → ℂ) (i : ι) :
    ‖(∫ x, tangent w p d i x ∂ν i) - (w i:ℂ) * d i‖ ≤ L*ε*‖d‖ := by
  classical
  have h (j : ι) :
      ‖(∫ x, term w p d i j x ∂ν i) - (if j = i then d j else 0)‖ ≤ 2*ε*‖d‖ := by
    unfold term
    rw [integral_sub ((osc_int hp _).const_mul _) ((osc_int hp _).const_mul _),
      integral_const_mul,integral_const_mul, sub_right_comm]
    have hb : ‖conj (d j) * ∫ x, osc (w i+w j) p x ∂ν i‖ ≤ ‖d‖*ε := by
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul (norm_le_pi_norm d j) (hg.2.1 i j) (norm_nonneg _) (norm_nonneg _)
    have ha : ‖d j * (∫ x, osc (w i-w j) p x ∂ν i) - (if j = i then d j else 0)‖ ≤
        ‖d‖*ε := by
      split
      · subst j; simp [osc, mul_nonneg (norm_nonneg d) hε]
      · rw [sub_zero,norm_mul]
        exact mul_le_mul (norm_le_pi_norm d j) (hg.2.2 i j (Ne.symm (by assumption)))
          (norm_nonneg _) (norm_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add ha hb).trans (by apply le_of_eq; ring))
  unfold tangent
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => term_int w hp d i j), ← mul_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have he : d i = ∑ j, if j = i then d j else 0 := by simp
  conv_lhs => arg 2; arg 1; rhs; rw [he]
  rw [← Finset.sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun j _ => h j))) (abs_nonneg _))
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (hw i) (mul_nonneg hε (norm_nonneg d))]


lemma remainder_point (hw : ∀ i, |w i| * (Fintype.card ι:ℝ) * 2 ≤ L)
    (hL : 1 ≤ L) (hε : 0 ≤ ε) (hsmall : L^2*ε ≤ 1/100)
    {t d : ι → ℂ} (ht : ‖t‖ ≤ 3*ε) (hd : ‖d‖ ≤ ε) (i : ι) (x : X) :
    ‖osc (w i) (pert w p (t-d)) x - osc (w i) (pert w p t) x +
      tangent w p d i x‖ ≤ 7*L^2*ε*‖d‖ := by
  have hL0 : 0 ≤ L := by linarith
  let a := fun d => w i * adjust w p d x
  have ha (s) : |a s| ≤ L*‖s‖ := by
    unfold a
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (adjust_bound _ _ _ _) (abs_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right (hw i) (norm_nonneg s)]
  have hv := (ha d).trans (mul_le_mul_of_nonneg_left hd hL0)
  have hu := (ha t).trans (mul_le_mul_of_nonneg_left ht hL0)
  have h1 : |a d| ≤ 1 := by
    have he : L ≤ L^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right he hε]
  have h2 : |a d| + 2*|a t| ≤ 7*L*ε := by linarith
  have he (s) : osc (w i) (pert w p s) x = osc (w i) p x * wave (a s) := by
    unfold osc pert a
    rw [mul_add,wave_add]
  have he' : a (t-d) = a t - a d := by unfold a; rw [adjust_sub,mul_sub]
  rw [he,he,he',tangent_eq,← mul_sub,← mul_add,norm_mul,osc_norm,one_mul]
  refine (wave_remainder (a t) (a d) h1).trans ?_
  exact (mul_le_mul (ha d) h2 (by positivity) (by positivity)).trans (by apply le_of_eq; ring)

lemma improve (hp : Continuous p) (hg : Good w ν p ε) (hε : 0 ≤ ε)
    (hw : ∀ i, |w i| * (Fintype.card ι:ℝ) * 2 ≤ L)
    (hL : 1 ≤ L) (hsmall : L^2*ε ≤ 1/100)
    {t d : ι → ℂ} (ht : ‖t‖ ≤ 3*ε) (hd : ‖d‖ ≤ ε)
    (he : ∀ i, (w i:ℂ) * d i = response w ν p t i) :
    ‖response w ν p (t-d)‖ ≤ ‖d‖/2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hh := norm_integral_le_of_norm_le_const (μ := ν i)
    (Eventually.of_forall (remainder_point (p := p) hw hL hε hsmall ht hd i))
  have hi := osc_int (μ := ν i) (pert_cont w hp (t-d)) (w i)
  have hj := osc_int (μ := ν i) (pert_cont w hp t) (w i)
  rw [integral_add (hi.sub' hj) (tangent_int w hp d i), integral_sub hi hj,
    probability_real, mul_one] at hh
  have hl := linear_error hp hg hε hw d i
  rw [he] at hl
  let Z := ∫ x, tangent w p d i x ∂ν i
  change ‖response w ν p (t-d) i - response w ν p t i + Z‖ ≤ _ at hh
  have hx : ‖response w ν p (t-d) i‖ ≤ 7*L^2*ε*‖d‖ + L*ε*‖d‖ := by
    rw [show response w ν p (t-d) i =
      response w ν p (t-d) i - response w ν p t i + Z - (Z - response w ν p t i) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hh hl)
  have he' : L*ε ≤ L^2*ε := mul_le_mul_of_nonneg_right (by nlinarith) hε
  apply hx.trans
  nlinarith only [mul_le_mul_of_nonneg_right he' (norm_nonneg d),
    mul_le_mul_of_nonneg_right hsmall (norm_nonneg d), norm_nonneg d]

/-- Minimize the parameter norm plus three times the residual norm. The correction
in `improve` costs at most the residual norm and at least halves the residual. -/
lemma zero_response (hp : Continuous p) (hg : Good w ν p ε) (hε : 0 < ε)
    (hw : ∀ i, |w i| * (Fintype.card ι:ℝ) * 2 ≤ L) (hw' : ∀ i, 1 ≤ w i)
    (hL : 1 ≤ L) (hsmall : L^2*ε ≤ 1/100) :
    ∃ t : ι → ℂ, ‖t‖ ≤ 1 ∧ response w ν p t = 0 := by
  let R := response w ν p
  let F := fun t => ‖t‖ + 3*‖R t‖
  have hF : Continuous F :=
    continuous_norm.add (continuous_const.mul (response_cont w ν hp).norm)
  have h0 : F 0 ≤ 3*ε := by
    have he : pert w p 0 = p := by ext x; simp [pert,adjust]
    have hr : ‖R 0‖ ≤ ε := by
      apply (pi_norm_le_iff_of_nonneg hε.le).mpr
      intro i
      unfold R response
      rw [he]
      exact hg.1 i
    simp only [F, norm_zero, zero_add]
    linarith
  have h1 : 4*ε ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ L^2 by nlinarith) hε.le
    linarith
  obtain ⟨t,ht,hm⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).exists_isMinOn
    ⟨0,mem_closedBall_self zero_le_one⟩ hF.continuousOn
  have ht' : ‖t‖ ≤ 1 := by simpa [mem_closedBall] using ht
  have hFt := (hm (show 0 ∈ closedBall (0 : ι → ℂ) 1 from mem_closedBall_self zero_le_one)).trans h0
  change ‖t‖ + 3*‖R t‖ ≤ 3*ε at hFt
  have hrt : ‖R t‖ ≤ ε := by linarith [norm_nonneg t]
  have hnt : ‖t‖ ≤ 3*ε := by linarith [norm_nonneg (R t)]
  let d := fun i => R t i / (w i:ℂ)
  have hwi (i) : 0 < w i := by linarith [hw' i]
  have he (i) : (w i:ℂ)*d i = R t i := mul_div_cancel₀ _ (by exact_mod_cast (hwi i).ne')
  have hd : ‖d‖ ≤ ‖R t‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply le_trans _ (norm_le_pi_norm (R t) i)
    rw [← he i,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hwi i)]
    exact le_mul_of_one_le_left (norm_nonneg _) (hw' i)
  have hi := improve hp hg hε.le hw hL hsmall hnt (hd.trans hrt) he
  have hs : t-d ∈ closedBall (0 : ι → ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right]
    linarith [norm_sub_le t d]
  have hl : ‖t‖ + 3*‖R t‖ ≤ ‖t-d‖ + 3*‖R (t-d)‖ := hm hs
  change ‖R (t-d)‖ ≤ ‖d‖/2 at hi
  exact ⟨t,ht',norm_le_zero_iff.mp (by change ‖R t‖ ≤ 0; linarith [norm_sub_le t d])⟩


lemma exact_phase (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i) (hinj : Function.Injective w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, Diffuse (ν i)) → ∃ p : X → ℝ, Continuous p ∧
        Control C (fun x y => |p x-p y|) ∧ ∀ i, (∫ x, osc (w i) p x ∂ν i) = 0 := by
  let A := fun i => |w i| * (Fintype.card ι:ℝ) * 2
  have ha (i) : 0 ≤ A i := by unfold A; positivity
  let L := 1 + ∑ i, A i
  have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ha _)
  have hL' : 0 < L := by linarith
  have hw' (i) : |w i| * (Fintype.card ι:ℝ) * 2 ≤ L :=
    le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i))
  let ε := 1/100 / L^2
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : L^2*ε ≤ 1/100 := by unfold ε; apply le_of_eq; field_simp
  obtain ⟨C,hC,h⟩ := good_phase w hw hinj hε
  refine ⟨(1 + ∑ j, 4 * |w j|)^2*C,by positivity,?_⟩
  intro ν _ hd
  obtain ⟨p,hp,hc,hg⟩ := h ν hd
  obtain ⟨t,ht,he⟩ := zero_response hp hg hε hw' hw hL hsmall
  exact ⟨pert w p t, pert_cont _ hp _, pert_control w hc ht, fun i => congrFun he i⟩

lemma density_prob (f : X → ℝ) (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hm : 0 < ∫ x, f x) {K : ℝ}
    (hb : ∀ (a : X) (r : ℝ), 0 < r → (∫ x in ball a r, f x) ≤ K*r^2) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Diffuse μ ∧
      ∀ z : X → ℂ, (∫ x, z x ∂μ) = 0 → (∫ x, (f x:ℂ) * z x) = 0 := by
  let m := ∫ x, f x
  let g := fun x => f x / m
  have hg : Integrable g := hf.div_const m
  have hg0 (x) : 0 ≤ g x := div_nonneg (hn x) hm.le
  have hg1 : (∫ x, g x) = 1 := (integral_div m f).trans (div_self hm.ne')
  let h := fun x => ENNReal.ofReal (g x)
  refine ⟨volume.withDensity h, ?_,?_,?_⟩
  · constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold h
    rw [← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hg0), hg1]
    simp
  · refine ⟨K/m,fun a r hr => ?_⟩
    rw [measureReal_def,withDensity_apply _ measurableSet_ball]
    have he := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (ball a r))
      (f := g) (Eventually.of_forall hg0) hg.integrableOn.aestronglyMeasurable
    unfold h
    rw [← he]
    unfold g
    rw [integral_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hb a r hr) hm.le
  · intro z hz
    have hmeas : AEMeasurable h volume := hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) z] at hz
    rw [← mul_zero (m:ℂ), ← hz, ← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    rw [Complex.real_smul, ← mul_assoc, show (h x).toReal = g x from
      ENNReal.toReal_ofReal (hg0 x), ← Complex.ofReal_mul]
    unfold g
    rw [mul_div_cancel₀ _ (show m ≠ 0 from hm.ne')]

/-- If the product integrates to zero the overlap already vanishes, so the first
squared amplitude supplies a probability measure for the common construction. -/
lemma product_measure {u v : X → ℝ} (hu : H1 u) (hv : H1 v)
    (hu' : ∀ x, 0 ≤ u x) (hv' : ∀ x, 0 ≤ v x) (hu1 : (∫ x, u x ^ 2) = 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Diffuse μ ∧
      ∀ z : X → ℂ, (∫ x, z x ∂μ) = 0 → (∫ x, ((u x * v x:ℝ):ℂ) * z x) = 0 := by
  have hi : Integrable (fun x => u x * v x) := hu.1.integrable_mul hv.1
  have hn (x) : 0 ≤ u x * v x := mul_nonneg (hu' x) (hv' x)
  rcases (integral_nonneg (f := fun x => u x * v x) hn).eq_or_lt with hz|hp
  · have hzero := (integral_eq_zero_iff_of_nonneg (f := fun x => u x * v x) hn hi).mp hz.symm
    obtain ⟨μ,hμ,hd,_⟩ := density_prob _ (uint hu.1) (fun x => sq_nonneg _)
      (by rw [hu1]; norm_num) (K := 3000*kinetic u) (fun a r hr => mass_le hu a hr)
    refine ⟨μ,hμ,hd,fun z _ => integral_eq_zero_of_ae ?_⟩
    filter_upwards [hzero] with x hx
    simp [show u x * v x = 0 from hx]
  · apply density_prob _ hi hn hp (K := 3000*kinetic u + 3000*kinetic v)
    intro a r hr
    rw [add_mul]
    refine le_trans ?_ (add_le_add (mass_le hu a hr) (mass_le hv a hr))
    unfold mass
    rw [← integral_add (uint hu.1).integrableOn (uint hv.1).integrableOn]
    apply integral_mono hi.integrableOn ((uint hu.1).integrableOn.add (uint hv.1).integrableOn)
    intro x
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (u x - v x),sq_nonneg (u x),sq_nonneg (v x)]


def orbital (u p : X → ℝ) (b : ℝ) (x : X) : ℂ := u x * osc b p x

@[simp] lemma orbital_norm (u p : X → ℝ) (b : ℝ) (x : X) :
    ‖orbital u p b x‖ = ‖u x‖ := by
  unfold orbital
  rw [norm_mul,osc_norm,mul_one,Complex.norm_real]

lemma orbital_lp (hu : H1 u) (hp : Continuous p) (b : ℝ) :
    MemLp (orbital u p b) 2 volume := by
  apply hu.1.of_le
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.1.aestronglyMeasurable).mul
      (osc_cont hp b).aestronglyMeasurable
  · exact Eventually.of_forall (fun x => (orbital_norm u p b x).le)

lemma orbital_point (u p : X → ℝ) (b : ℝ) (x z : X) :
    ‖orbital u p b z - orbital u p b x‖^2 ≤
      2*‖u z-u x‖^2 + 8*b^2*(u x ^ 2 * |p z - p x|^2) := by
  have h : ‖orbital u p b z - orbital u p b x‖ ≤
      ‖u z-u x‖ + ‖u x‖ * (2 * (|b| * |p z-p x|)) := by
    rw [show orbital u p b z - orbital u p b x =
      ((u z-u x:ℝ):ℂ) * osc b p z + (u x:ℂ) * (osc b p z - osc b p x) by
        unfold orbital; rw [Complex.ofReal_sub]; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,osc_norm,mul_one,Complex.norm_real,norm_mul,Complex.norm_real]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← abs_mul,mul_sub]
    exact wave_lip _ _
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  have hh (a d : ℝ) : (a+d)^2 ≤ 2*a^2 + 2*d^2 := by nlinarith [sq_nonneg (a-d)]
  apply (hh _ _).trans
  simp only [mul_pow,Real.norm_eq_abs,sq_abs]
  exact le_of_eq (by ring)

lemma orbital_diff (hu : H1 u) (hp : Continuous p)
    (hc : Control C (fun x y => |p x-p y|)) (b : ℝ) (y : X) :
    diffSq (orbital u p b) y ≤ (24+8*b^2*C) * kinetic u * ‖y‖^2 := by
  obtain ⟨g,hg,pg,eg⟩ := hc.2 u hu y
  have hi : Integrable (fun x => 2 * ‖u (x+y)-u x‖^2 + 8*b^2*g x) :=
    ((dint hu.1 y).const_mul 2).add (hg.const_mul (8*b^2))
  apply le_trans (integral_mono (dint (orbital_lp hu hp b) y) hi (fun x =>
    (orbital_point u p b x (x+y)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pg x) (by positivity)))))
  rw [integral_add ((dint hu.1 y).const_mul 2) (hg.const_mul _),
    integral_const_mul,integral_const_mul]
  have hy := dall hu y
  unfold diffSq at hy
  linarith only [hy,mul_le_mul_of_nonneg_left eg (show 0 ≤ 8*b^2 by positivity)]

lemma orbital_energy (hu : H1 u) (hp : Continuous p)
    (hc : Control C (fun x y => |p x-p y|)) (b : ℝ) :
    H1 (orbital u p b) ∧ kinetic (orbital u p b) ≤ 3 * (24+8*b^2*C) * kinetic u := by
  have h : 3 * (24+8*b^2*C) * kinetic u ∈ upperBounds (quotients (orbital u p b)) := by
    rintro _ ⟨t,ht,rfl⟩
    rw [div_le_iff₀ (sq_pos_of_ne_zero ht)]
    apply (Finset.sum_le_sum (fun i _ => orbital_diff hu hp hc b (Pi.single i t))).trans
    simp only [Pi.norm_single,Real.norm_eq_abs,sq_abs, Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  exact ⟨⟨orbital_lp hu hp b, _, h⟩, csSup_le (qne _) h⟩

lemma pair_formula (u v p : X → ℝ) (a b : ℝ) :
    overlap (orbital u p a) (orbital v p b) =
      ∫ x, ((u x * v x:ℝ):ℂ) * osc (b-a) p x := by
  unfold overlap orbital osc
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_mul, Complex.conj_ofReal, wave_conj, sub_mul,sub_eq_add_neg (b * p x),
    wave_add,Complex.ofReal_mul]
  ring


variable {N : ℕ}
abbrev Edge (N : ℕ) := {e : Fin N × Fin N // e.1 < e.2}

def tone (i : Fin N) : ℝ := 2^i.val
def gap (e : Edge N) : ℝ := tone e.val.2 - tone e.val.1

lemma tone_one (i : Fin N) : 1 ≤ tone i := one_le_pow₀ (by norm_num)

lemma tone_double {i j : Fin N} (h : i < j) : 2 * tone i ≤ tone j := by
  unfold tone
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (show i.val+1 ≤ j.val from h)

lemma gap_one (e : Edge N) : 1 ≤ gap e := by
  unfold gap
  linarith [tone_one e.val.1, tone_double e.property]

lemma gap_sep {e f : Edge N} (h : e.val.2 < f.val.2) : gap e < gap f := by
  unfold gap
  linarith [tone_one e.val.1, tone_double h, tone_double f.property]

lemma gap_injective : Function.Injective (gap (N := N)) := by
  intro e f he
  have h2 : e.val.2 = f.val.2 := by
    rcases lt_trichotomy e.val.2 f.val.2 with h|h|h
    · exact ((gap_sep h).ne he).elim
    · exact h
    · exact ((gap_sep h).ne he.symm).elim
  have h1 : e.val.1 = f.val.1 := by
    unfold gap at he
    rw [h2] at he
    rcases lt_trichotomy e.val.1 f.val.1 with h|h|h
    · linarith [tone_double h, tone_one e.val.1]
    · exact h
    · linarith [tone_double h, tone_one f.val.1]
  exact Subtype.ext (Prod.ext h1 h2)

lemma pair_diag {u : X → ℝ} (hu : (∫ x, u x ^ 2) = 1) (p : X → ℝ) (a : ℝ) :
    overlap (orbital u p a) (orbital u p a) = 1 := by
  rw [pair_formula]
  simp only [sub_self,osc,zero_mul,wave_zero,mul_one,← sq]
  rw [integral_complex_ofReal, hu]
  simp

lemma pair_symm (f g : X → ℂ) : overlap f g = conj (overlap g f) := by
  unfold overlap
  rw [← integral_conj]
  simp only [map_mul,starRingEnd_self_apply]
  simp only [mul_comm]

lemma orthogonal_phase (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin N → X → ℝ,
      (∀ i, H1 (a i)) → (∀ i x, 0 ≤ a i x) → (∀ i, (∫ x, a i x ^ 2) = 1) →
      ∃ p : X → ℝ, Continuous p ∧ Control C (fun x y => |p x-p y|) ∧
        ∀ i j, overlap (orbital (a i) p (tone i)) (orbital (a j) p (tone j)) =
          if i = j then 1 else 0 := by
  obtain ⟨C,hC,h⟩ := exact_phase (gap (N := N)) gap_one gap_injective
  refine ⟨C,hC,?_⟩
  intro a ha hn hu
  choose ν hν hd he using fun e : Edge N =>
    product_measure (ha e.val.1) (ha e.val.2) (hn _) (hn _) (hu _)
  obtain ⟨p,hp,hc,hz⟩ := h ν hd
  refine ⟨p,hp,hc,?_⟩
  have hlt (i j : Fin N) (hij : i < j) :
      overlap (orbital (a i) p (tone i)) (orbital (a j) p (tone j)) = 0 := by
    rw [pair_formula]
    let e : Edge N := ⟨(i,j),hij⟩
    exact he e (osc (gap e) p) (hz e)
  intro i j
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [if_neg hij.ne]; exact hlt i j hij
  · subst j
    rw [if_pos rfl]; exact pair_diag (hu i) _ _
  · rw [if_neg hij.ne',pair_symm,hlt j i hij,map_zero]

end Orbital

open Orbital

theorem OMA.solution : type_of% @OMA.S_orbital_phase_orthonormalisation_kinetic_bound.main := by
  intro N _
  obtain ⟨C,hC,h⟩ := orthogonal_phase N
  refine ⟨3 * (24 + 8 * ((2:ℝ)^N)^2 * C), by positivity, ?_⟩
  intro φ hφ
  let a : Fin N → X → ℝ := fun i x => ‖φ i x‖
  have ha (i) : H1 (a i) := enabs (hφ i).1
  have hn (i x) : 0 ≤ a i x := norm_nonneg _
  obtain ⟨p,hp,hc,ho⟩ := h a ha hn (fun i => (hφ i).2)
  refine ⟨fun i => orbital (a i) p (tone i), fun i =>
    ⟨(orbital_energy (ha i) hp hc _).1, ?_⟩, ho, ?_⟩
  · filter_upwards with x
    rw [orbital_norm,Real.norm_eq_abs,abs_of_nonneg (hn i x)]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have ht : tone i ≤ (2:ℝ)^N := pow_le_pow_right₀ (by norm_num) i.isLt.le
    refine (orbital_energy (ha i) hp hc (tone i)).2.trans ?_
    apply mul_le_mul_of_nonneg_right _ (enpos (ha i))
    have ht0 : 0 ≤ tone i := zero_le_one.trans (tone_one i)
    gcongr

