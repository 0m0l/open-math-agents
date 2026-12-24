import OMAStatements.S_mo_165277
import Mathlib

open Filter MeasureTheory OMA.S_mo_165277

private lemma hasDerivAt_tanh (u : ℝ) :
    HasDerivAt Real.tanh (1 - (Real.tanh u) ^ 2) u := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have h : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
      ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
    (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hc
  have hf : (fun t => Real.sinh t / Real.cosh t) = Real.tanh :=
    funext fun t => (Real.tanh_eq_sinh_div_cosh t).symm
  rw [hf] at h
  refine h.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcs := Real.cosh_sq_sub_sinh_sq u
  field_simp [hc]

private lemma hasDerivAt_kink {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (kink ε) ((1 - (kink ε x) ^ 2) / (Real.sqrt 2 * ε)) x := by
  set c := Real.sqrt 2 * ε
  have hc : 0 < c := by positivity
  have hl : HasDerivAt (fun y : ℝ => y / c) (1 / c) x :=
    (hasDerivAt_id' x).div_const c
  exact ((hasDerivAt_tanh (x / c)).comp x hl).congr_deriv (by unfold kink; dsimp only [c]; ring)

private lemma abs_tanh_lt_one (u : ℝ) : |Real.tanh u| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u),
    div_lt_one (Real.cosh_pos u), abs_lt]
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith [Real.exp_pos u, Real.exp_pos (-u)]

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (nhds 1) := by
  have hfn : Real.tanh = fun u => (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
    ext u; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he : Real.exp (-u) = Real.exp u * Real.exp (-2 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpos : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hden : Real.exp u + Real.exp (-u) ≠ 0 := by linarith [Real.exp_pos u, Real.exp_pos (-u)]
    have hden2 : 1 + Real.exp (-2 * u) ≠ 0 := by linarith [Real.exp_pos (-2 * u)]
    rw [he]; field_simp [hpos, hden, hden2]
  rw [hfn]
  have he0 : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub he0).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add he0) (by norm_num)
  norm_num at hlim
  exact hlim.congr fun u => by simp [Pi.div_apply, neg_mul]

theorem OMA.solution : type_of% @OMA.S_mo_165277.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Exact Allen-Cahn kink PDE, bounds, symmetry, and limits
    intro ε x hε
    have hc : 0 < Real.sqrt 2 * ε := by positivity
    have hd1 : deriv (kink ε) = fun y => (1 - (kink ε y) ^ 2) / (Real.sqrt 2 * ε) :=
      funext fun y => (hasDerivAt_kink hε y).deriv
    have hd2 : deriv (deriv (kink ε)) x =
        -kink ε x * (1 - (kink ε x) ^ 2) / ε ^ 2 := by
      rw [hd1]
      have hsq : HasDerivAt (fun y => 1 - (kink ε y) ^ 2)
          (-(2 * kink ε x * ((1 - (kink ε x) ^ 2) / (Real.sqrt 2 * ε)))) x :=
        (((hasDerivAt_kink hε x).pow 2).const_sub 1).congr_deriv (by ring)
      have hdiv := hsq.div_const (Real.sqrt 2 * ε)
      rw [hdiv.deriv]
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs_ne, hε.ne']; rw [hs2]; ring
    have hpde : ε ^ 2 * deriv (deriv (kink ε)) x + kink ε x - (kink ε x) ^ 3 = 0 := by
      rw [hd2]; field_simp [hε.ne']; ring
    have hodd_all : ∀ y : ℝ, kink ε (-y) = -kink ε y := fun y => by
      unfold kink; rw [neg_div, Real.tanh_neg]
    have hodd : kink ε (-x) = -kink ε x := hodd_all x
    have htop : Tendsto (kink ε) atTop (nhds 1) :=
      tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const hc)
    have hbot : Tendsto (kink ε) atBot (nhds (-1)) := by
      have heq : kink ε = fun y => -kink ε (-y) := funext fun y => by rw [hodd_all y, neg_neg]
      rw [heq]
      simpa using (htop.comp tendsto_neg_atBot_atTop).neg
    exact ⟨hpde, abs_tanh_lt_one _, by simp [kink, Real.tanh_zero], hodd, htop, hbot⟩
  · -- (2) Double well, Bogomolny inequality, and exact equipartition
    intro ε s x u hε
    have hd_well : deriv doubleWell s = s ^ 3 - s := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s :=
        ((hasDerivAt_pow 2 s).const_sub 1).congr_deriv (by ring)
      exact ((h1.pow 2).div_const 4).deriv.trans (by ring)
    have hw_iff : doubleWell s = 0 ↔ s = 1 ∨ s = -1 := by
      unfold doubleWell
      constructor
      · intro h
        have h1 : 1 - s ^ 2 = 0 := sq_eq_zero_iff.mp (by linarith)
        have h2 : s ^ 2 = 1 := by linarith
        exact sq_eq_one_iff.mp h2
      · rintro (rfl | rfl) <;> norm_num
    have hbog : |deriv u x| * Real.sqrt (2 * doubleWell (u x)) ≤ mmDensity ε u x := by
      unfold mmDensity
      set a := Real.sqrt (ε / 2) * |deriv u x|
      set b := Real.sqrt (doubleWell (u x) / ε)
      have ha2 : a ^ 2 = (ε / 2) * (deriv u x) ^ 2 := by
        dsimp only [a]; rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      have hb2 : b ^ 2 = doubleWell (u x) / ε := by
        dsimp only [b]; exact Real.sq_sqrt (div_nonneg (by unfold doubleWell; positivity) hε.le)
      have hab : 2 * a * b = |deriv u x| * Real.sqrt (2 * doubleWell (u x)) := by
        dsimp only [a, b]
        have hrt : 2 * Real.sqrt (ε / 2) * Real.sqrt (doubleWell (u x) / ε) =
            Real.sqrt (2 * doubleWell (u x)) := by
          have hw_nn : 0 ≤ doubleWell (u x) := by unfold doubleWell; positivity
          rw [mul_assoc, ← Real.sqrt_mul (by positivity),
            show ε / 2 * (doubleWell (u x) / ε) = doubleWell (u x) / 2 by field_simp [hε.ne']]
          have h2 : (2 : ℝ) * Real.sqrt (doubleWell (u x) / 2) =
              Real.sqrt (4 * (doubleWell (u x) / 2)) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
          rw [h2]; congr 1; ring
        calc 2 * (Real.sqrt (ε / 2) * |deriv u x|) * Real.sqrt (doubleWell (u x) / ε)
            = |deriv u x| * (2 * Real.sqrt (ε / 2) * Real.sqrt (doubleWell (u x) / ε)) := by ring
          _ = |deriv u x| * Real.sqrt (2 * doubleWell (u x)) := by rw [hrt]
      nlinarith [sq_nonneg (a - b)]
    have hequip : (ε / 2) * (deriv (kink ε) x) ^ 2 = doubleWell (kink ε x) / ε := by
      rw [(hasDerivAt_kink hε x).deriv, doubleWell, div_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hε.ne']; ring
    exact ⟨⟨by unfold doubleWell; positivity, hw_iff, hd_well⟩, hbog, hequip⟩
  · -- (3) Exact Modica-Mortola energy integral & surface tension 2 * sqrt 2 / 3
    intro ε L hε hL
    have henergy : ∀ δ : ℝ, 0 < δ →
        ∫ x in (-L)..L, mmDensity δ (kink δ) x =
          Real.sqrt 2 * (kink δ L - (kink δ L) ^ 3 / 3) := fun δ hδ => by
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      let F : ℝ → ℝ := fun x => (Real.sqrt 2 / 2) * (kink δ x - (kink δ x) ^ 3 / 3)
      have hFd : ∀ x : ℝ, HasDerivAt F (mmDensity δ (kink δ) x) x := fun x => by
        have hk := hasDerivAt_kink hδ x
        have hp3 := hk.pow 3
        have hsub := (hk.sub (hp3.div_const 3)).const_mul (Real.sqrt 2 / 2)
        refine hsub.congr_deriv ?_
        unfold mmDensity doubleWell
        rw [hk.deriv]
        field_simp [hs_ne, hδ.ne']; rw [hs2]; ring
      have hcont : Continuous (mmDensity δ (kink δ)) := by
        unfold mmDensity doubleWell
        have hk_c : Continuous (kink δ) := by
          unfold kink
          rw [show Real.tanh = fun u => Real.sinh u / Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
          exact (Real.continuous_sinh.div Real.continuous_cosh fun u => (Real.cosh_pos u).ne').comp
            (continuous_id'.div_const _)
        have hdk_eq : deriv (kink δ) = fun y => (1 - (kink δ y) ^ 2) / (Real.sqrt 2 * δ) :=
          funext fun y => (hasDerivAt_kink hδ y).deriv
        rw [hdk_eq]
        exact (continuous_const.mul (((continuous_const.sub (hk_c.pow 2)).div_const _).pow 2)).add
          (((continuous_const.sub (hk_c.pow 2)).pow 2 |>.div_const 4).div_const _)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFd x)
        (hcont.intervalIntegrable (μ := volume) (-L) L)]
      dsimp only [F]
      have hodd : kink δ (-L) = -kink δ L := by unfold kink; rw [neg_div, Real.tanh_neg]
      rw [hodd]; ring
    have hlim_k : Tendsto (fun δ : ℝ => kink δ L) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hdiv : Tendsto (fun δ : ℝ => L / (Real.sqrt 2 * δ)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have h0 : Tendsto (fun δ : ℝ => δ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
          tendsto_inv_nhdsGT_zero
        have hc : 0 < L / Real.sqrt 2 := div_pos hL (Real.sqrt_pos.mpr (by norm_num))
        exact (h0.const_mul_atTop hc).congr fun δ => by ring
      exact tendsto_tanh_atTop.comp hdiv
    have hlim_E : Tendsto (fun δ : ℝ => ∫ x in (-L)..L, mmDensity δ (kink δ) x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt 2 / 3)) := by
      have hpoly : Tendsto (fun δ : ℝ => Real.sqrt 2 * (kink δ L - (kink δ L) ^ 3 / 3))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt 2 / 3)) := by
        have h := (hlim_k.sub ((hlim_k.pow 3).div_const 3)).const_mul (Real.sqrt 2)
        have hval : Real.sqrt 2 * ((1 : ℝ) - (1 : ℝ) ^ 3 / 3) = 2 * Real.sqrt 2 / 3 := by ring
        rwa [hval] at h
      refine hpoly.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (henergy δ (Set.mem_Ioi.mp hδ)).symm
    have hsigma : ∫ s in (-1 : ℝ)..1, Real.sqrt (2 * doubleWell s) = 2 * Real.sqrt 2 / 3 := by
      have hcongr : Set.EqOn (fun s : ℝ => Real.sqrt (2 * doubleWell s))
          (fun s : ℝ => (1 - s ^ 2) / Real.sqrt 2) (Set.uIcc (-1) 1) := by
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
        have hnn : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        unfold doubleWell
        have heq : 2 * ((1 - s ^ 2) ^ 2 / 4) = ((1 - s ^ 2) / Real.sqrt 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        dsimp only
        rw [heq, Real.sqrt_sq (div_nonneg hnn (Real.sqrt_pos.mpr (by norm_num)).le)]
      rw [intervalIntegral.integral_congr hcongr]
      let G : ℝ → ℝ := fun s => (s - s ^ 3 / 3) / Real.sqrt 2
      have hGd : ∀ s : ℝ, HasDerivAt G ((1 - s ^ 2) / Real.sqrt 2) s := fun s =>
        (((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 3)).div_const (Real.sqrt 2))
          |>.congr_deriv (by ring)
      have hcont : Continuous (fun s : ℝ => (1 - s ^ 2) / Real.sqrt 2) :=
        (continuous_const.sub (continuous_pow 2)).div_const _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hGd s)
        (hcont.intervalIntegrable (μ := volume) (-1) 1)]
      dsimp only [G]
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs_ne]; rw [hs2]; ring
    exact ⟨henergy ε hε, hlim_E, hsigma⟩
