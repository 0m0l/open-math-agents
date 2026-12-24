import OMAStatements.S_mo_461117
import Mathlib
namespace OMA_H_O
open OMA.S_mo_461117 Complex Filter Topology

theorem lim {ι : Type} (κ : ℝ) (hκ : 0 < κ) (V : ι → ℝ → ℂ) (M α β : ι → ℝ) (hM : ∀ p, 0 ≤ M p)
    (hV : ∀ p t, 0 < t → ‖V p t‖ = M p * (√(α p ^ 2 + (β p * t) ^ 2)) ^ (-κ))
    (p0 : ι) (L : ℂ) (h0 : ∀ t : ℝ, 0 < t → ((t ^ κ : ℝ) : ℂ) * V p0 t = L)
    (hne : ∀ p, p ≠ p0 → M p = 0 ∨ α p ≠ 0) (S : ℝ → ℂ)
    (hS : ∀ t, 0 < t → HasSum (fun p => V p t) (S t)) :
    Tendsto (fun t : ℝ => ((t ^ κ : ℝ) : ℂ) * S t) (𝓝[>] 0) (𝓝 L) := by
  classical
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
  have ht0 : Tendsto (fun t : ℝ => t ^ κ) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto
    rw [Real.zero_rpow hκ.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hnn : ∀ p t, 0 < t → ‖((t ^ κ : ℝ) : ℂ) * V p t‖ =
      t ^ κ * (M p * (√(α p ^ 2 + (β p * t) ^ 2)) ^ (-κ)) := by
    intro p t ht
    rw [norm_mul, hV p t ht, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0:ℝ))
    (f := fun t p => ((t ^ κ : ℝ) : ℂ) * V p t) (g := fun p => if p = p0 then L else 0)
    (bound := fun p => ‖V p 1‖) (hS 1 one_pos).summable.norm ?_ ?_
  · rw [tsum_ite_eq] at key
    refine key.congr' ?_
    filter_upwards [hpos] with t ht
    exact ((hS t ht).mul_left _).tsum_eq
  · intro p
    by_cases hp : p = p0
    · subst hp
      simp only [if_true]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpos] with t ht
      exact (h0 t ht).symm
    · simp only [hp, if_false]
      have hlim : Tendsto (fun t : ℝ => t ^ κ * (M p * |α p| ^ (-κ))) (𝓝[>] 0) (𝓝 0) := by
        simpa using ht0.mul_const (M p * |α p| ^ (-κ))
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [hpos] with t ht
      rw [hnn p t ht]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
      rcases hne p hp with h | h
      · simp [h]
      · refine mul_le_mul_of_nonneg_left ?_ (hM p)
        exact Real.rpow_le_rpow_of_nonpos (abs_pos.2 h)
          (Real.abs_le_sqrt (by nlinarith [sq_nonneg (β p * t)])) (by linarith)
  · filter_upwards [hpos, hle] with t ht ht1 p
    rw [hnn p t ht, hV p 1 one_pos, mul_one, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hM p)
    have ha : 0 ≤ α p ^ 2 + β p ^ 2 := by positivity
    rcases ha.eq_or_lt with h | h
    · have h1 : α p = 0 := by nlinarith [sq_nonneg (α p), sq_nonneg (β p)]
      have h2 : β p = 0 := by nlinarith [sq_nonneg (α p), sq_nonneg (β p)]
      simp [h1, h2, Real.zero_rpow (neg_ne_zero.2 hκ.ne')]
    · have hs : 0 < √(α p ^ 2 + β p ^ 2) := Real.sqrt_pos.2 h
      have h1 : t * √(α p ^ 2 + β p ^ 2) ≤ √(α p ^ 2 + (β p * t) ^ 2) := by
        rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt ha]
        have : t ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg (α p)) (sub_nonneg.2 this)]
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (show -κ ≤ 0 by linarith)
      calc t ^ κ * _ ≤ t ^ κ * (t * √(α p ^ 2 + β p ^ 2)) ^ (-κ) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht.le _)
        _ = _ := by
            rw [Real.mul_rpow ht.le hs.le, ← mul_assoc, ← Real.rpow_add ht]
            simp

theorem cp (κ θ t : ℝ) (ht : 0 < t) (z v : ℂ) (hz : z ≠ 0) (hv : v * z = t * exp (θ * I))
    (h1 : -Real.pi < θ - arg z) (h2 : θ - arg z ≤ Real.pi) :
    ((t ^ κ : ℝ) : ℂ) * (z ^ ((-κ : ℝ) : ℂ) * v ^ ((-κ : ℝ) : ℂ)) = exp (-κ * θ * I) := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hv
    exact mul_ne_zero htc (exp_ne_zero _) hv.symm
  have e : v = exp ((Real.log t : ℝ) + θ * I - log z) := by
    rw [exp_sub, exp_add, exp_log hz, ← ofReal_exp, Real.exp_log ht, ← hv]
    field_simp
  have hl : log v = (Real.log t : ℝ) + θ * I - log z := by
    rw [e, log_exp]
    · simpa [log_im] using h1
    · simpa [log_im] using h2
  rw [cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hv0, hl, Real.rpow_def_of_pos ht, ofReal_exp,
    ← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

theorem wpos (k : ℕ) : 0 < weight k := by unfold weight; positivity

noncomputable def X (k : ℕ) : ℂ := (-1 : ℂ) ^ ((-weight k : ℝ) : ℂ)

theorem X_eq (k : ℕ) : X k = exp (-weight k * Real.pi * I) := by
  unfold X
  rw [cpow_def_of_ne_zero (by norm_num), log_neg_one]
  congr 1
  push_cast
  ring

theorem X_sq (k : ℕ) : X k * X k = -1 := by
  rw [X_eq, ← exp_add]
  have : (-(weight k : ℂ) * Real.pi * I + -(weight k : ℂ) * Real.pi * I) =
      -(Real.pi * I) + ((-(k:ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    unfold weight; push_cast; ring
  rw [this, exp_add, exp_int_mul_two_pi_mul_I, exp_neg, exp_pi_mul_I]
  norm_num

theorem X_ne (k : ℕ) : X k ≠ 1 := by
  intro h
  have := X_sq k
  rw [h] at this
  norm_num at this

theorem mz (u : ℤ → ℤ → ℂ) (k : ℕ) (g c d : ℤ) (hg : 1 < g) (hc : g ∣ c) (hd : g ∣ d) (ho : Odd d) :
    multiplier u k c d = 0 := by
  have hd0 : d.natAbs ≠ 0 := by
    rcases ho with ⟨m, hm⟩; omega
  haveI : NeZero d.natAbs := ⟨hd0⟩
  have : jacobiSym c d.natAbs = 0 := by
    rw [jacobiSym.eq_zero_iff_not_coprime]
    intro h
    have h1 : g ∣ ((c.gcd (d.natAbs : ℤ) : ℕ) : ℤ) := Int.dvd_coe_gcd hc (Int.dvd_natAbs.2 hd)
    rw [h] at h1
    have := Int.le_of_dvd (by norm_num) h1
    norm_num at this
    omega
  unfold multiplier
  rw [if_pos ho, this]
  simp

theorem q_one (z : ℂ) : q (z + 1) = q z := by
  unfold q
  rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]

theorem limInf (u : ℤ → ℤ → ℂ) (k : ℕ) (r : ℤ) (hr : Odd r) (F : ℂ → ℂ)
    (hF : ∀ z : ℂ, 0 < z.im → HasSum (term u k z) (F z)) :
    Tendsto (fun t : ℝ => ((t ^ weight k : ℝ) : ℂ) * F (-r + t * I)) (𝓝[>] 0)
      (𝓝 (multiplier u k 1 r * exp (-weight k * (Real.pi / 2 : ℝ) * I))) := by
  refine lim (weight k) (wpos k) (fun (p : Index) t => term u k (-r + t * I) p)
    (fun p => ‖multiplier u k p.val.1 p.val.2‖) (fun p => p.val.2 - r * p.val.1) (fun p => p.val.1)
    (fun _ => norm_nonneg _) ?_ ⟨(1, r), by norm_num, odd_one⟩ _ ?_ ?_ _ ?_
  · intro p t ht
    simp only [term]
    rw [norm_mul, norm_cpow_real, ← norm_add_mul_I]
    congr 3
    push_cast
    ring
  · intro t ht
    simp only [term]
    have := cp (weight k) (Real.pi/2) t ht 1 (t * I) one_ne_zero (by
      push_cast; rw [exp_pi_div_two_mul_I]; ring) (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])
    rw [one_cpow, one_mul] at this
    rw [← this]
    have e : (((1:ℤ):ℂ) * (-r + t * I) + r) = t * I := by push_cast; ring
    rw [e]; ring
  · rintro ⟨⟨c, d⟩, hc, ho⟩ hp
    simp only at hc ho ⊢
    by_cases h : d = r * c
    · left
      rw [norm_eq_zero]
      have hc1 : c ≠ 1 := by
        rintro rfl
        apply hp
        simp [h]
      refine mz u k c c d (by omega) dvd_rfl ⟨r, by rw [h]; ring⟩ (by rw [h]; exact hr.mul ho)
    · right
      intro h1
      apply h
      have : (d : ℝ) = r * c := by linarith
      exact_mod_cast this
  · intro t ht
    exact hF _ (by simpa using ht)

theorem limZero (u : ℤ → ℤ → ℂ) (k : ℕ) (x θ : ℝ) (Y : ℂ → ℂ)
    (hY : ∀ z : ℂ, 0 < z.im → HasSum (term u k (-1 / (4*z))) (Y z)) (p0 : Index)
    (hθ : ∀ t : ℝ, 0 < t → ((p0.val.1 : ℂ) * (-1 / (4*(x + t * I))) + p0.val.2) * (x + t*I) = t * exp (θ * I))
    (h1 : ∀ t : ℝ, 0 < t → -Real.pi < θ - arg (x + t * I)) (h2 : ∀ t : ℝ, 0 < t → θ - arg (x + t * I) ≤ Real.pi)
    (hne : ∀ p : Index, p ≠ p0 → multiplier u k p.val.1 p.val.2 = 0 ∨ (p.val.2 * x - p.val.1 / 4 : ℝ) ≠ 0) :
    Tendsto (fun t : ℝ => ((t ^ weight k : ℝ) : ℂ) *
      ((x + t * I) ^ ((-weight k : ℝ) : ℂ) * Y (x + t * I))) (𝓝[>] 0)
      (𝓝 (multiplier u k p0.val.1 p0.val.2 * exp (-weight k * θ * I))) := by
  have hz : ∀ t : ℝ, 0 < t → (x + t * I : ℂ) ≠ 0 := by
    intro t ht h
    have := congrArg Complex.im h
    simp at this
    exact ht.ne' this
  refine lim (weight k) (wpos k)
    (fun (p : Index) t => (x + t * I) ^ ((-weight k : ℝ) : ℂ) * term u k (-1 / (4*(x + t * I))) p)
    (fun p => ‖multiplier u k p.val.1 p.val.2‖) (fun p => p.val.2 * x - p.val.1 / 4) (fun p => p.val.2)
    (fun _ => norm_nonneg _) ?_ p0 _ ?_ ?_ _ ?_
  · intro p t ht
    have hz' := hz t ht
    simp only [term]
    rw [norm_mul, norm_mul, norm_cpow_real, norm_cpow_real, mul_left_comm,
      ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← norm_mul, ← norm_add_mul_I]
    congr 3
    push_cast
    field_simp
    ring
  · intro t ht
    simp only [term]
    rw [← cp (weight k) θ t ht _ _ (hz t ht) (hθ t ht) (h1 t ht) (h2 t ht)]
    ring
  · intro p hp
    rcases hne p hp with h | h
    · left; rw [h, norm_zero]
    · right; exact h
  · intro t ht
    exact (hY _ (by simpa using ht)).mul_left _
end OMA_H_O

open OMA_H_O OMA.S_mo_461117 Complex Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_461117.main := by
  intro k _ u
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨c, d⟩, hc, ho⟩ h
    simp only at hc ho h
    rcases ho with ⟨m, hm⟩
    omega
  · rintro ⟨a, ha⟩
    have ha' : ∀ z : ℂ, ∃ x : ℂ, 0 < z.im → HasSum (term u k z) x ∧ HasSum (fun n => a n * q z ^ n) x := by
      intro z
      by_cases h : 0 < z.im
      · obtain ⟨x, hx⟩ := ha z h; exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose F hF using ha'
    have l1 := limInf u k 1 odd_one F (fun z hz => (hF z hz).1)
    have l3 := limInf u k 3 (by decide) F (fun z hz => (hF z hz).1)
    have hp : ∀ z : ℂ, 0 < z.im → F (z + 1) = F z := by
      intro z hz
      have h1 := (hF (z+1) (by simpa using hz)).2
      rw [q_one] at h1
      exact h1.unique (hF z hz).2
    have e : ∀ᶠ t : ℝ in 𝓝[>] 0, ((t ^ weight k : ℝ) : ℂ) * F (-(3:ℤ) + t * I) =
        ((t ^ weight k : ℝ) : ℂ) * F (-(1:ℤ) + t * I) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [show (-((1:ℤ):ℂ) + t * I) = (-((3:ℤ):ℂ) + t * I) + 1 + 1 by push_cast; ring,
        hp _ (by simpa using ht'), hp _ (by simpa using ht')]
    have := tendsto_nhds_unique (l3.congr' e) l1
    have h2 := mul_right_cancel₀ (exp_ne_zero _) this
    have m1 : multiplier u k 1 1 = 1 := by simp [multiplier]
    have j3 : jacobiSym (-4) 3 = -1 := by norm_num
    have m3 : multiplier u k 1 3 = X k := by
      have : Odd (3:ℤ) := by decide
      simp [multiplier, this, j3, X]
    rw [m1, m3] at h2
    exact X_ne k h2
  · rintro ⟨b, hb⟩
    have hb' : ∀ z : ℂ, ∃ y : ℂ, 0 < z.im → HasSum (term u k (-1 / (4*z))) y ∧
        HasSum (fun n => b n * q z ^ n)
        ((-1 : ℂ) ^ (-(k : ℤ)) * I * z ^ ((-weight k : ℝ) : ℂ) * y) := by
      intro z
      by_cases h : 0 < z.im
      · obtain ⟨x, hx⟩ := hb z h; exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose Y hY using hb'
    have hp : ∀ z : ℂ, 0 < z.im → (z+1) ^ ((-weight k : ℝ) : ℂ) * Y (z + 1) =
        z ^ ((-weight k : ℝ) : ℂ) * Y z := by
      intro z hz
      have h1 := (hY (z+1) (by simpa using hz)).2
      rw [q_one] at h1
      have h2 := h1.unique (hY z hz).2
      rw [mul_assoc, mul_assoc (_ * I)] at h2
      exact mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero _ (by norm_num)) I_ne_zero) h2
    have hz : ∀ x t : ℝ, 0 < t → (x + t * I : ℂ) ≠ 0 := by
      intro x t ht h
      have := congrArg Complex.im h
      simp at this
      exact ht.ne' this
    have harg : ∀ x t : ℝ, 0 < t → 0 ≤ arg (x + t * I) := by
      intro x t ht
      rw [arg_nonneg_iff]; simpa using ht.le
    have pp := Real.pi_pos
    have l1 := limZero u k (-1/4) (3 * Real.pi / 2) Y (fun z hz => (hY z hz).1) ⟨(1, -1), by norm_num, odd_one⟩
      (by
        intro t ht
        have h := hz (-1/4) t ht
        have e : exp (((3 * Real.pi / 2 : ℝ) : ℂ) * I) = -I := by
          rw [show (((3 * Real.pi / 2 : ℝ) : ℂ) * I) = Real.pi * I + Real.pi / 2 * I by push_cast; ring,
            exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I]; ring
        rw [e]
        generalize hw : (((-1/4 : ℝ) : ℂ) + t * I) = w at h ⊢
        have : (t : ℂ) * I = w + 1/4 := by rw [← hw]; push_cast; ring
        rw [mul_neg, this]
        push_cast
        field_simp
        ring)
      (by intro t ht; linarith [arg_le_pi (((-1/4 : ℝ) : ℂ) + t * I)])
      (by
        intro t ht
        have h1 : ¬ |arg (((-1/4 : ℝ) : ℂ) + t * I)| ≤ Real.pi / 2 := by
          rw [abs_arg_le_pi_div_two_iff]
          simp
          norm_num
        rw [abs_of_nonneg (harg _ t ht)] at h1
        linarith)
      (by
        rintro ⟨⟨c, d⟩, hc, ho⟩ hp
        simp only at hc ho ⊢
        by_cases h : d = -c
        · left
          have hc1 : c ≠ 1 := by
            rintro rfl
            apply hp
            simp [h]
          exact mz u k c c d (by omega) dvd_rfl ⟨-1, by rw [h]; ring⟩ (by rw [h]; exact ho.neg)
        · right
          intro h1
          apply h
          have : (d : ℝ) = -c := by linarith
          exact_mod_cast this)
    have l3 := limZero u k (3/4) (Real.pi / 2) Y (fun z hz => (hY z hz).1) ⟨(3, 1), by norm_num, by decide⟩
      (by
        intro t ht
        have h := hz (3/4) t ht
        have e : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
          push_cast; exact exp_pi_div_two_mul_I
        rw [e]
        generalize hw : (((3/4 : ℝ) : ℂ) + t * I) = w at h ⊢
        have : (t : ℂ) * I = w - 3/4 := by rw [← hw]; push_cast; ring
        rw [this]
        push_cast
        field_simp
        ring)
      (by intro t ht; linarith [arg_le_pi (((3/4 : ℝ) : ℂ) + t * I)])
      (by intro t ht; linarith [harg (3/4) t ht])
      (by
        rintro ⟨⟨c, d⟩, hc, ho⟩ hp
        simp only at hc ho ⊢
        by_cases h : c = 3 * d
        · left
          have hc1 : d ≠ 1 := by
            rintro rfl
            apply hp
            simp [h]
          refine mz u k d c d (by omega) ⟨3, by rw [h]; ring⟩ dvd_rfl ?_
          rcases ho with ⟨m, hm⟩
          exact ⟨m - d, by omega⟩
        · right
          intro h1
          apply h
          have : (c : ℝ) = 3 * d := by linarith
          exact_mod_cast this)
    have e : ∀ᶠ t : ℝ in 𝓝[>] 0, ((t ^ weight k : ℝ) : ℂ) *
        ((((3/4 : ℝ) : ℂ) + t * I) ^ ((-weight k : ℝ) : ℂ) * Y (((3/4 : ℝ) : ℂ) + t * I)) =
        ((t ^ weight k : ℝ) : ℂ) *
        ((((-1/4 : ℝ) : ℂ) + t * I) ^ ((-weight k : ℝ) : ℂ) * Y (((-1/4 : ℝ) : ℂ) + t * I)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [show (((3/4 : ℝ) : ℂ) + t * I) = (((-1/4 : ℝ) : ℂ) + t * I) + 1 by push_cast; ring,
        hp _ (by simpa using ht')]
    have h := tendsto_nhds_unique (l3.congr' e) l1
    have m1 : multiplier u k 1 (-1) = X k := by simp [multiplier, X]
    have m3 : multiplier u k 3 1 = 1 := by simp [multiplier]
    simp only at h
    rw [m1, m3, show (-(weight k : ℂ) * ((3 * Real.pi / 2 : ℝ) : ℂ) * I) =
      -weight k * Real.pi * I + -weight k * ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_add,
      ← X_eq, ← mul_assoc, X_sq] at h
    have h2 := mul_right_cancel₀ (exp_ne_zero _) h
    norm_num at h2
