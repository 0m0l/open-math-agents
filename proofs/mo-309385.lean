import OMAStatements.S_mo_309385
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Order.MonotoneConvergence

open OMA.S_mo_309385 Filter Topology

namespace OMA.P_mo_309385

lemma derivativeLimit {g G : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ} [NeBot l]
    (hd : ∀ x, HasDerivAt g (G x) x) (hg : Tendsto g l (𝓝 a))
    (hG : Tendsto G l (𝓝 b))
    (hs : ∀ p : ℝ → ℝ, (∀ x, x ≤ p x ∧ p x ≤ x + 1) → Tendsto p l l) :
    b = 0 := by
  have step (x : ℝ) : ∃ y, (x ≤ y ∧ y ≤ x + 1) ∧ G y = g (x + 1) - g x := by
    obtain ⟨y, hy, he⟩ :=
      exists_hasDerivAt_eq_slope g G (show x < x + 1 by linarith)
        (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
    exact ⟨y, ⟨hy.1.le, hy.2.le⟩, by simpa using he⟩
  choose p hp he using step
  have hshift : Tendsto (fun x : ℝ => x + 1) l l := hs _ (fun x => ⟨by linarith, le_rfl⟩)
  have hz : Tendsto (fun x => G (p x)) l (𝓝 0) := by
    simpa using ((hg.comp hshift).sub hg).congr (fun x => (he x).symm)
  exact tendsto_nhds_unique (hG.comp (hs p hp)) hz

lemma shiftTop (p : ℝ → ℝ) (hp : ∀ x, x ≤ p x ∧ p x ≤ x + 1) :
    Tendsto p atTop atTop :=
  tendsto_atTop_mono (fun x => (hp x).1) tendsto_id

lemma shiftBot (p : ℝ → ℝ) (hp : ∀ x, x ≤ p x ∧ p x ≤ x + 1) :
    Tendsto p atBot atBot :=
  tendsto_atBot_mono (fun x => (hp x).2) (tendsto_atBot_add_const_right _ _ tendsto_id)

lemma systemLimit {n : ℕ} {C D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {R : (Fin n → ℝ) → Fin n → ℝ} {c : ℝ} {u : ℝ → Fin n → ℝ}
    {v w : ℝ → Fin n → ℝ} {l : Filter ℝ} [NeBot l] {a : Fin n → ℝ}
    (hC : Continuous C) (hD : Continuous D) (hR : Continuous R)
    (hd : ∀ x, HasDerivAt (fun s => Matrix.mulVec (D (u s)) (v s)) (w x) x)
    (he : ∀ x, c • v x + Matrix.mulVec (C (u x)) (v x) + w x + R (u x) = 0)
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 0))
    (hs : ∀ p : ℝ → ℝ, (∀ x, x ≤ p x ∧ p x ≤ x + 1) → Tendsto p l l) :
    R a = 0 := by
  have hm (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A) :
      Tendsto (fun x => Matrix.mulVec (A (u x)) (v x)) l (𝓝 0) := by
    have hc := (hA.comp continuous_fst).matrix_mulVec
      (continuous_snd : Continuous (Prod.snd : (Fin n → ℝ) × (Fin n → ℝ) → _))
    simpa [Function.comp_def] using hc.continuousAt.tendsto.comp (hu.prodMk_nhds hv)
  have hw : Tendsto w l (𝓝 (-R a)) := by
    have ht := ((hv.const_smul c).add (hm C hC)).add (hR.continuousAt.tendsto.comp hu)
    have he' (x : ℝ) : -(c • v x + Matrix.mulVec (C (u x)) (v x) + R (u x)) = w x := by
      apply neg_eq_iff_add_eq_zero.mpr
      simpa [add_assoc, add_comm, add_left_comm] using he x
    simpa [Function.comp_def] using ht.neg.congr he'
  funext i
  simpa using derivativeLimit (fun x => hasDerivAt_pi.mp (hd x) i)
    (tendsto_pi_nhds.mp (hm D hD) i) (tendsto_pi_nhds.mp hw i) hs

lemma scalarLimit {d c κ : ℝ} {f U V W : ℝ → ℝ} {l : Filter ℝ} [NeBot l] {a : ℝ}
    (hd : 0 < d) (hf : Continuous f) (hV : ∀ x, HasDerivAt V (W x) x)
    (he : ∀ x, c * V x + κ * V x - d * W x - f (U x) = 0)
    (hu : Tendsto U l (𝓝 a)) (hv : Tendsto V l (𝓝 0))
    (hs : ∀ p : ℝ → ℝ, (∀ x, x ≤ p x ∧ p x ≤ x + 1) → Tendsto p l l) :
    f a = 0 := by
  have hW : Tendsto W l (𝓝 (-f a / d)) := by
    have ht := (((hv.const_mul c).add (hv.const_mul κ)).sub
      (hf.continuousAt.tendsto.comp hu)).div_const d
    convert ht using 1
    · funext x
      dsimp [Function.comp_def]
      apply (eq_div_iff hd.ne').mpr
      linarith [he x]
    · simp
  simpa [hd.ne'] using derivativeLimit hV hv hW hs

lemma constantOfZero {g : ℝ → ℝ} (hg : ∀ x, HasDerivAt g 0 x) :
    g = fun _ => g 0 :=
  funext fun x => is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) x 0

lemma energySign {d c κ : ℝ} {f U V W : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hab : a ≠ b) (h : Front κ d c f a b U V W) :
    (0 < c + κ ↔ 0 < ∫ s in a..b, f s) ∧
    (c + κ = 0 ↔ ∫ s in a..b, f s = 0) ∧
    (c + κ < 0 ↔ ∫ s in a..b, f s < 0) := by
  obtain ⟨hU, hV, he, hUL, hUR, hVL, hVR⟩ := h
  let F (y : ℝ) := ∫ s in a..y, f s
  let E (x : ℝ) := F (U x) + d / 2 * V x ^ 2
  let I := F b
  have hF (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hE (x : ℝ) : HasDerivAt E ((c + κ) * V x ^ 2) x := by
    have heq : (c + κ) * V x ^ 2 = f (U x) * V x + d / 2 * (2 * V x ^ 1 * W x) := by
      linear_combination V x * he x
    rw [heq]
    exact ((hF (U x)).comp x (hU x)).add (((hV x).pow 2).const_mul (d / 2))
  have hEL : Tendsto E atBot (𝓝 0) := by
    simpa [F, Function.comp_def] using
      ((hF a).continuousAt.tendsto.comp hUL).add ((hVL.pow 2).const_mul (d / 2))
  have hER : Tendsto E atTop (𝓝 I) := by
    simpa [I, Function.comp_def] using
      ((hF b).continuousAt.tendsto.comp hUR).add ((hVR.pow 2).const_mul (d / 2))
  change (0 < c + κ ↔ 0 < I) ∧ (c + κ = 0 ↔ I = 0) ∧ (c + κ < 0 ↔ I < 0)
  by_cases hs : c + κ = 0
  · have hc := constantOfZero (g := E) (by simpa [hs] using hE)
    rw [hc] at hEL hER
    have hl := tendsto_nhds_unique hEL tendsto_const_nhds
    have hr := tendsto_nhds_unique hER tendsto_const_nhds
    simp [hs, hr.trans hl.symm]
  · let G (x : ℝ) := E x / (c + κ)
    have hG (x : ℝ) : HasDerivAt G (V x ^ 2) x := by
      simpa [hs] using (hE x).div_const (c + κ)
    have hm := monotone_of_hasDerivAt_nonneg hG (fun x => sq_nonneg (V x))
    have hl (x : ℝ) : 0 ≤ G x := hm.le_of_tendsto (by simpa using hEL.div_const (c + κ)) x
    have hr (x : ℝ) : G x ≤ I / (c + κ) := hm.ge_of_tendsto (hER.div_const _) x
    have hp : 0 < I / (c + κ) := by
      by_contra! hn
      have hc : G = fun _ => 0 := funext fun x => le_antisymm ((hr x).trans hn) (hl x)
      have hv (x : ℝ) : V x = 0 := by
        have heq := (hG x).deriv
        rw [hc, deriv_const] at heq
        nlinarith
      have hcU := constantOfZero (g := U) (fun x => by simpa [hv x] using hU x)
      rw [hcU] at hUL hUR
      exact hab ((tendsto_nhds_unique hUL tendsto_const_nhds).trans
        (tendsto_nhds_unique hUR tendsto_const_nhds).symm)
    obtain ⟨hn, hs'⟩ | ⟨hn, hs'⟩ := div_pos_iff.mp hp
    · simp [hn, hs', hn.ne', hs'.ne', hn.not_gt, hs'.not_gt]
    · simp [hn, hs', hn.ne, hs'.ne, hn.not_gt, hs'.not_gt]

lemma cubicFront (a κ : ℝ) :
    ∃ U V W, Front κ 1 (Real.sqrt 2 * (1/2 - a) - κ) (cubic a) 0 1 U V W := by
  let r := Real.sqrt 2
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let U (x : ℝ) := Real.sigmoid (x / r)
  let V (x : ℝ) := U x * (1 - U x) / r
  let W (x : ℝ) := V x * (1 - 2 * U x) / r
  have hU (x : ℝ) : HasDerivAt U (V x) x := by
    simpa [U, V, div_eq_mul_inv, Function.comp_def] using
      (Real.hasDerivAt_sigmoid (x / r)).comp x ((hasDerivAt_id x).div_const r)
  have hV (x : ℝ) : HasDerivAt V (W x) x := by
    have he : W x = (V x * (1 - U x) + U x * (-V x)) / r := by
      dsimp [W]
      ring
    rw [he]
    exact ((hU x).mul ((hU x).const_sub 1)).div_const r
  have hl : Tendsto U atBot (𝓝 0) :=
    Real.tendsto_sigmoid_atBot.comp (tendsto_id.atBot_div_const hr)
  have hh : Tendsto U atTop (𝓝 1) :=
    Real.tendsto_sigmoid_atTop.comp (tendsto_id.atTop_div_const hr)
  refine ⟨U, V, W, hU, hV, ?_, hl, hh, ?_, ?_⟩
  · intro x
    change (r * (1 / 2 - a) - κ) * V x + κ * V x - 1 * W x - cubic a (U x) = 0
    dsimp only [W, V, cubic]
    field_simp [hr.ne']
    ring_nf
    rw [hr2]
    ring
  · simpa [V] using (hl.mul (hl.const_sub 1)).div_const r
  · simpa [V] using (hh.mul (hh.const_sub 1)).div_const r

lemma cubicIntegral (a : ℝ) : (∫ s in (0 : ℝ)..1, cubic a s) = (1 - 2 * a) / 12 := by
  let F (x : ℝ) := -(x ^ 4) / 4 + (1 + a) * x ^ 3 / 3 - a * x ^ 2 / 2
  have hc : Continuous (cubic a) := by unfold cubic; fun_prop
  have hd (x : ℝ) : HasDerivAt F (cubic a x) x := by
    have he : cubic a x = -(4 * x ^ 3 * 1) / 4 + (1 + a) * (3 * x ^ 2 * 1) / 3 -
        a * (2 * x ^ 1 * 1) / 2 := by unfold cubic; ring
    rw [he]
    have h : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    exact (((h.pow 4).neg.div_const 4).add (((h.pow 3).const_mul (1 + a)).div_const 3)).sub
      (((h.pow 2).const_mul a).div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  norm_num [F]
  ring

end OMA.P_mo_309385

open OMA.P_mo_309385

theorem OMA.solution : type_of% @OMA.S_mo_309385.main := by
  refine ⟨?_, ?_, cubicFront, ?_⟩
  · intro n C D R c uL uR u v w hC hD hR h
    obtain ⟨_, hd, he, hl, hr, hvl, hvr⟩ := h
    exact ⟨systemLimit hC hD hR hd he hl hvl shiftBot, systemLimit hC hD hR hd he hr hvr shiftTop⟩
  · intro κ d c f uL uR U V W hd hf hne h
    have hs := energySign hf hne h
    obtain ⟨_, hV, he, hl, hr, hvl, hvr⟩ := h
    exact ⟨scalarLimit hd hf hV he hl hvl shiftBot, scalarLimit hd hf hV he hr hvr shiftTop, hs⟩
  · intro a κ
    constructor
    · rintro ⟨c, U, V, W, hp, hf⟩
      have hc : Continuous (cubic a) := by unfold cubic; fun_prop
      have hi := (energySign hc (by norm_num) hf).1.mp hp
      rw [cubicIntegral] at hi
      linarith
    · intro ha
      obtain ⟨U, V, W, h⟩ := cubicFront a κ
      refine ⟨_, U, V, W, ?_, h⟩
      rw [sub_add_cancel]
      exact mul_pos (Real.sqrt_pos.2 (by norm_num)) (sub_pos.mpr ha)
