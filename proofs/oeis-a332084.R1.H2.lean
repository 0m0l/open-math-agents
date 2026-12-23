import OMAReductions.R_oeis_a332084_R1
import Mathlib

-- Credit: Sudharsan Rajendiran (statement), Maxfield (power-base theorem).
-- Source: https://oeis.org/A332084 and reductions/oeis-a332084.R1.lean
open Filter Topology Finset ComplexConjugate

private noncomputable def phaseW (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private lemma normW (t : ℝ) : ‖phaseW t‖ = 1 := by
  rw [phaseW, Complex.norm_exp]
  simp

private lemma diffW (a b : ℝ) : phaseW a * conj (phaseW b) = phaseW (a-b) := by
  unfold phaseW
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [map_ofNat]
  ring

private noncomputable def prodR (u v : ℂ) : ℝ := (u * conj v).re

private lemma symmR (u v : ℂ) : prodR u v = prodR v u := by
  simp [prodR, Complex.mul_re]; ring

private lemma diagR (u : ℂ) : prodR u u = ‖u‖ ^ 2 := by
  rw [prodR, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private noncomputable def windowW (f : ℕ → ℂ) (r K n : ℕ) :=
  ∑ i ∈ range K, f (n + r*i)

private lemma sqW (f : ℕ → ℂ) (r K n : ℕ) : ‖windowW f r K n‖ ^ 2 =
    ∑ i ∈ range K, ∑ j ∈ range K, prodR (f (n+r*i)) (f (n+r*j)) := by
  rw [← diagR]
  simp only [windowW, prodR, map_sum, sum_mul, mul_sum, Complex.re_sum]
  exact sum_comm

private lemma energyW (f : ℕ → ℂ) (r K : ℕ)
    (hc : ∀ i j : ℕ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        ∑ n ∈ range N, prodR (f (n+r*i)) (f (n+r*j))) atTop (𝓝 (if i=j then 1 else 0))) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
       ∑ n ∈ range N, ‖windowW f r K n‖^2) atTop (𝓝 (K : ℝ)) := by
  have t := tendsto_finsetSum (range K) fun i _ =>
    tendsto_finsetSum (range K) fun j _ => hc i j
  simp only [sum_ite_eq, mem_range] at t
  have he : (∑ i ∈ range K, if i < K then (1:ℝ) else 0) = K := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => if_pos (mem_range.mp hi))]
    simp
  rw [he] at t
  refine t.congr' (Eventually.of_forall fun N => ?_)
  simp only [sqW, ← mul_sum]
  congr 1
  rw [sum_comm (s := range N)]
  exact sum_congr rfl (fun i _ => sum_comm)

private lemma shiftedW (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ = 1) (N i : ℕ) :
    ‖(∑ m ∈ range N, f m) - ∑ m ∈ range N, f (m+i)‖ ≤ 2 * (i : ℝ) := by
  have h := sum_range_add f N i
  rw [Nat.add_comm N i, sum_range_add] at h
  have e : (∑ m ∈ range N, f m) - ∑ m ∈ range N, f (m+i) =
      (∑ m ∈ range i, f m) - ∑ m ∈ range i, f (N+m) := by
    simp_rw [Nat.add_comm _ i]
    linear_combination (norm := abel) -h
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_)
  simp [hf, two_mul]

private lemma sampledW (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ = 1) (r K N : ℕ) :
    (K:ℝ) * ‖∑ m ∈ range N, f (r*m)‖ ≤ 2 * (K:ℝ)^2 +
      ∑ m ∈ range N, ‖windowW f r K (r*m)‖ := by
  let U := ∑ m ∈ range N, f (r*m)
  let V := ∑ m ∈ range N, windowW f r K (r*m)
  have e : (K:ℂ) * U - V =
      ∑ i ∈ range K, (U - ∑ m ∈ range N, f (r*(m+i))) := by
    unfold V windowW
    rw [sum_sub_distrib, sum_comm (s := range N)]
    simp [mul_add]
  have h : ‖(K:ℂ) * U - V‖ ≤ 2 * (K:ℝ)^2 := by
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range K, 2 * (K:ℝ) := by
        refine sum_le_sum fun i hi => (shiftedW (fun m => f (r*m)) (fun _ => hf _) N i).trans ?_
        gcongr
        exact (mem_range.mp hi).le
      _ = _ := by simp; ring
  have t : (K:ℝ) * ‖U‖ = ‖(K:ℂ) * U‖ := by rw [norm_mul, Complex.norm_natCast]
  rw [t]
  exact (norm_le_norm_sub_add ((K:ℂ)*U) V).trans (add_le_add h (norm_sum_le _ _))

private lemma sampleSqW (f : ℕ → ℂ) (r K N : ℕ) (hr : 0 < r) :
    (∑ m ∈ range N, ‖windowW f r K (r*m)‖)^2 ≤
      (N:ℝ) * ∑ n ∈ range (r*N), ‖windowW f r K n‖^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ))
    (fun m => ‖windowW f r K (r*m)‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have inj : Function.Injective (fun m : ℕ => r*m) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hr he
  have ss : (range N).image (fun m => r*m) ⊆ range (r*N) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hm) hr)
  have le := sum_le_sum_of_subset_of_nonneg (f := fun n => ‖windowW f r K n‖^2) ss
    (fun _ _ _ => sq_nonneg _)
  rwa [sum_image inj.injOn] at le

private lemma sampledMeanW (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ = 1) (r : ℕ) (hr : 0 < r)
    (hc : ∀ i j : ℕ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        ∑ n ∈ range N, prodR (f (n+r*i)) (f (n+r*j))) atTop (𝓝 (if i=j then 1 else 0))) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ m ∈ range N, f (r*m)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  obtain ⟨K,hK⟩ := exists_nat_gt (8*(r:ℝ) / ε^2)
  have hK' : 0 < (K:ℝ) := lt_trans (by positivity) hK
  have c := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hK
  have t : Tendsto (fun N : ℕ => r*N) atTop atTop := by
    exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hr) tendsto_id
  have up := ((energyW f r K hc).comp t).eventually
    (gt_mem_nhds (show (K:ℝ) < 2*K by linarith))
  filter_upwards [up, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (4*K / ε))] with N hE hN
  have hn : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have d := (div_lt_iff₀ he).mp hN
  let L := ∑ m ∈ range N, ‖windowW f r K (r*m)‖
  have E : (∑ n ∈ range (r*N), ‖windowW f r K n‖^2) < (r:ℝ) * N * (2*K) := by
    simp only [Function.comp_apply, Nat.cast_mul] at hE
    exact (inv_mul_lt_iff₀ (by positivity : 0 < (r:ℝ) * N)).mp hE
  have B : L < (N:ℝ)*K*ε/2 := by
    have sq : L^2 < ((N:ℝ)*K*ε/2)^2 := by
      refine (sampleSqW f r K N hr).trans_lt ((mul_lt_mul_of_pos_left E hn).trans ?_)
      linarith only [mul_lt_mul_of_pos_left c (show 0 < (N:ℝ)^2*K by positivity)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) sq
  rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hn]
  apply lt_of_mul_lt_mul_left _ hK'.le
  linarith only [sampledW f hf r K N, show (∑ m ∈ range N, ‖windowW f r K (r*m)‖) <
    (N:ℝ)*K*ε/2 from B, mul_lt_mul_of_pos_left d hK']

theorem OMA.solution : OMA.R_oeis_a332084_R1.H2 := by
  intro x b r hb hr hweyl h hh
  let f := fun n : ℕ => phaseW (h * (x * (b:ℝ)^n))
  have hf : ∀ m, ‖f m‖ = 1 := fun _ => normW _
  have off (i j : ℕ) (hji : j < i) :
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N,
        prodR (f (n+r*i)) (f (n+r*j))) atTop (𝓝 0) := by
    have lt : b^(r*j) < b^(r*i) :=
      pow_lt_pow_right₀ hb (Nat.mul_lt_mul_of_pos_left hji hr)
    let a := h * (b^(r*i)-b^(r*j))
    have ha : 1 ≤ a := Nat.mul_pos hh (Nat.sub_pos_of_lt lt)
    have e (n : ℕ) : prodR (f (n+r*i)) (f (n+r*j)) =
        (phaseW (a * (x * (b:ℝ)^n))).re := by
      unfold prodR f
      rw [diffW]
      congr 2
      dsimp [a]
      rw [Nat.cast_mul, Nat.cast_sub lt.le, Nat.cast_pow, Nat.cast_pow,
        pow_add, pow_add]
      ring
    simp_rw [e]
    have L := (Complex.continuous_re.tendsto _).comp (hweyl a ha)
    simpa only [phaseW, Function.comp_def, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum, Complex.zero_re] using L
  have hc (i j : ℕ) :
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, prodR (f (n+r*i)) (f (n+r*j)))
        atTop (𝓝 (if i=j then 1 else 0)) := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [if_neg hlt.ne]
      simp_rw [symmR (f (_ + r*i)) (f (_ + r*j))]
      exact off j i hlt
    · rw [if_pos rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      simp [diagR, hf, hN.ne']
    · rw [if_neg hgt.ne']
      exact off i j hgt
  simpa only [f, phaseW, Nat.cast_pow, pow_mul] using sampledMeanW f hf r hr hc
