import OMAStatements.S_mo_461117
open Complex Filter Topology OMA.S_mo_461117
namespace OMA_Helpers

noncomputable def v (t : ℝ) : ℂ := t * I

lemma lim {k : ℕ} (u : ℤ → ℤ → ℂ) (A Z : ℝ → ℂ) (x y : Index → ℝ)
    (p₀ : Index) (L : ℂ)
    (hs : Summable (term u k (Z 1)))
    (he : ∀ t : ℝ, 0 < t → ∀ p : Index,
      A t * (p.val.1 * Z t + p.val.2) = x p + y p * v t)
    (hz : ∀ p : Index, x p = 0 → p ≠ p₀ → multiplier u k p.val.1 p.val.2 = 0)
    (hl : ∀ t : ℝ, 0 < t → v t ^ (weight k : ℂ) *
      (A t ^ ((-weight k : ℝ) : ℂ) * term u k (Z t) p₀) = L) :
    Tendsto (fun t => v t ^ (weight k : ℂ) *
      (A t ^ ((-weight k : ℝ) : ℂ) * ∑' p, term u k (Z t) p)) (𝓝[>] 0) (𝓝 L) := by
  classical
  let f := fun t p => v t ^ (weight k : ℂ) *
      (A t ^ ((-weight k : ℝ) : ℂ) * term u k (Z t) p)
  have hw : 0 < weight k := by unfold weight; positivity
  have hn (t : ℝ) (ht : 0 < t) (p : Index) :
      ‖f t p‖ = ‖multiplier u k p.val.1 p.val.2‖ *
        (t / ‖(x p : ℂ) + y p * v t‖) ^ weight k := by
    have hv : ‖v t‖ = t := by simp [v, abs_of_pos ht]
    rw [← he t ht p, norm_mul (A t), div_eq_mul_inv, Real.mul_rpow ht.le (by positivity),
      Real.inv_rpow (by positivity), Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    simp only [f, term, norm_mul, norm_cpow_real, hv, Real.rpow_neg (norm_nonneg _)]
    ring
  have hb : Summable (fun p => ‖f 1 p‖) :=
    ((hs.mul_left (A 1 ^ ((-weight k : ℝ) : ℂ))).mul_left (v 1 ^ (weight k : ℂ))).norm
  simp_rw [← tsum_mul_left]
  suffices Tendsto (fun t => ∑' p, f t p) (𝓝[>] 0)
      (𝓝 (∑' p, if p = p₀ then L else (0 : ℂ))) by simpa [f] using this
  refine tendsto_tsum_of_dominated_convergence hb ?_ ?_
  · intro p
    split_ifs with hp
    · subst p
      exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht => (hl t ht).symm)
    by_cases h : x p = 0
    · simp [f, term, hz p h hp]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hd : Tendsto (fun t => ‖(x p : ℂ) + y p * v t‖) (𝓝[>] 0) (𝓝 ‖(x p : ℂ)‖) := by
      have hc : Continuous (fun t => ‖(x p : ℂ) + y p * v t‖) := by unfold v; fun_prop
      simpa [v] using hc.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
    have hd' := (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div hd
      (by simp [h])
    have hh := (hd'.rpow_const (p := weight k) (Or.inr hw.le)).const_mul
      ‖multiplier u k p.val.1 p.val.2‖
    simp only [zero_div, Real.zero_rpow hw.ne', mul_zero] at hh
    exact hh.congr' (eventually_mem_nhdsWithin.mono fun t ht => (hn t ht p).symm)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds <| Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)]
      with t (ht : 0 < t) (hu : t ≤ 1) p
    rw [hn t ht, hn 1 one_pos]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.rpow_le_rpow (by positivity) _ hw.le
    have sq (s : ℝ) : ‖(x p : ℂ) + y p * v s‖ ^ 2 = x p ^ 2 + (y p * s) ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; simp [v, sq]
    by_cases h : x p = 0 ∧ y p = 0
    · simp [h.1, h.2]
    have pos (s : ℝ) (hs : 0 < s) : 0 < ‖(x p : ℂ) + y p * v s‖ := by
      rw [norm_pos_iff]
      intro e
      exact h ⟨by simpa [v] using congrArg re e, by simpa [v, hs.ne'] using congrArg im e⟩
    rw [div_le_div_iff₀ (pos t ht) (pos 1 one_pos), one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, sq, sq]
    nlinarith [mul_nonneg (sq_nonneg (x p)) (show 0 ≤ 1 - t^2 by nlinarith)]

lemma vanish {u : ℤ → ℤ → ℂ} {k : ℕ} (p : Index) (hd : Odd p.val.2)
    (hdv : p.val.2.natAbs ∣ p.val.1.natAbs) (hne : p.val.2.natAbs ≠ 1) :
    multiplier u k p.val.1 p.val.2 = 0 := by
  have hj : jacobiSym p.val.1 p.val.2.natAbs = 0 := by
    apply jacobiSym.eq_zero_iff.mpr
    obtain ⟨m, hm⟩ := hd
    exact ⟨by omega, by rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_eq_right hdv]; exact hne⟩
  simp [multiplier, hd, hj]

lemma phase (k : ℕ) : ((-1 : ℂ) ^ ((-weight k : ℝ) : ℂ)) ^ 2 = -1 := by
  rw [← Complex.cpow_ofNat_mul, show (2 : ℂ) * ↑(-weight k) =
    ((-1 : ℤ) : ℂ) + ((-(k : ℤ) : ℤ) : ℂ) * 2 by unfold weight; push_cast; ring,
    cpow_add _ _ (by norm_num : (-1 : ℂ) ≠ 0), cpow_int_mul (x := (-1 : ℂ)) (-(k : ℤ)) (2 : ℂ)]
  rw [cpow_intCast, cpow_ofNat]
  norm_num

lemma cancel (t : ℝ) (ht : 0 < t) (k : ℕ) :
    v t ^ (weight k : ℂ) * v t ^ ((-weight k : ℝ) : ℂ) = 1 := by
  rw [ofReal_neg, ← cpow_add _ _ (by simp [v, ht.ne', I_ne_zero] : v t ≠ 0), add_neg_cancel, cpow_zero]

lemma per (a : ℕ → ℂ) (z : ℂ) :
    (∑' n, a n * q (z + 1) ^ n) = ∑' n, a n * q z ^ n := by
  simp only [q, mul_add, mul_one, exp_periodic _]

lemma inf {u : ℤ → ℤ → ℂ} {k : ℕ} : ¬ AtInfinity u k := by
  rintro ⟨a, ha⟩
  have aux (r : ℤ) (hr : r = 1 ∨ r = -1) :
      Tendsto (fun t => v t ^ (weight k : ℂ) * (∑' n, a n * q (v t - r) ^ n))
        (𝓝[>] 0) (𝓝 (multiplier u k 1 r)) := by
    have H (t : ℝ) (ht : 0 < t) := ha (v t - r) (by simpa [v])
    obtain ⟨_, hs, _⟩ := H 1 one_pos
    refine (lim (k := k) u (fun _ => 1) (fun t => v t - r)
      (fun p => (p.val.2 : ℝ) - p.val.1 * r) (fun p => p.val.1)
      ⟨(1,r), by simp⟩ (multiplier u k 1 r) hs.summable ?_ ?_ ?_).congr' ?_
    · intro t _ p
      push_cast
      ring
    · intro p h hp
      have e : p.val.2 = p.val.1 * r := by exact_mod_cast sub_eq_zero.mp h
      have hpos := p.property.1
      have ho := p.property.2
      apply vanish p
      · rw [e]; exact ho.mul (by rcases hr with rfl | rfl <;> simp)
      · rw [e, Int.natAbs_mul]; rcases hr with rfl | rfl <;> simp
      · intro hh
        apply hp
        apply Subtype.ext
        apply Prod.ext <;> dsimp <;> rcases hr with rfl | rfl <;> omega
    · intro t ht
      simp only [term, Int.cast_one, one_cpow, one_mul, sub_add_cancel]
      rw [mul_left_comm, cancel t ht, mul_one]
    · filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨_, h, g⟩ := H t ht
      rw [h.tsum_eq, g.tsum_eq, one_cpow, one_mul]
  have e := tendsto_nhds_unique_of_eventuallyEq (aux 1 (.inl rfl)) (aux (-1) (.inr rfl))
    (Eventually.of_forall fun t => by
      push_cast
      rw [sub_neg_eq_add, per, ← per a (v t - 1), sub_add_cancel])
  norm_num [multiplier, jacobiSym.one_right] at e
  have h := phase k
  rw [ofReal_neg, ← e] at h
  norm_num at h

lemma combine {b w : ℂ} (hb : 0 < b.re) {t : ℝ} (ht : 0 < t)
    (h : b * w = v t) (s : ℂ) : b ^ s * w ^ s = v t ^ s := by
  have bn : b ≠ 0 := by intro e; simp [e] at hb
  have wi : 0 < w.im := by
    have e : w = v t / b := by rw [← h, mul_div_cancel_left₀ _ bn]
    rw [e, div_im]
    simp [v]
    exact div_pos (mul_pos ht hb) (normSq_pos.mpr bn)
  have wn : w ≠ 0 := by intro e; simp [e] at wi
  have e : arg b + arg w ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor
    · linarith [neg_pi_lt_arg b, arg_nonneg_iff.mpr wi.le]
    by_cases hbi : b.im ≤ 0
    · by_cases eq : b.im = 0
      · have : b = (b.re : ℂ) := by apply Complex.ext <;> simp [eq]
        rw [this, arg_ofReal_of_nonneg hb.le, zero_add]
        exact arg_le_pi _
      linarith [arg_neg_iff.mpr (lt_of_le_of_ne hbi eq), arg_le_pi w]
    have wr : 0 ≤ w.re := by
      rw [show w = v t / b by rw [← h, mul_div_cancel_left₀ _ bn], div_re]
      simp [v]
      exact div_nonneg (mul_nonneg ht.le (le_of_not_ge hbi)) (normSq_nonneg _)
    linarith [arg_le_pi_div_two_iff.mpr (Or.inl hb.le),
      arg_le_pi_div_two_iff.mpr (Or.inl wr)]
  rw [← h, cpow_def_of_ne_zero bn, cpow_def_of_ne_zero wn,
    cpow_def_of_ne_zero (mul_ne_zero bn wn), Complex.log_mul bn wn e, add_mul, exp_add]

lemma negpow {b : ℂ} (hb : b.im < 0) (s : ℂ) :
    (-b) ^ s = (-1 : ℂ) ^ s * b ^ s := by
  have bn : b ≠ 0 := by intro e; simp [e] at hb
  have hn : (-1 : ℂ) ≠ 0 := by norm_num
  have e : arg (-1) + arg b ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [arg_neg_one]
    constructor <;> linarith [Real.pi_pos, neg_pi_lt_arg b, arg_neg_iff.mpr hb]
  rw [← neg_one_mul b, cpow_def_of_ne_zero (mul_ne_zero hn bn),
    Complex.log_mul hn bn e, add_mul, exp_add, cpow_def_of_ne_zero hn, cpow_def_of_ne_zero bn]

noncomputable def z (r : ℤ) (t : ℝ) : ℂ := r / 4 + v t

lemma zero {u : ℤ → ℤ → ℂ} {k : ℕ} : ¬ AtZero u k := by
  rintro ⟨a, ha⟩
  let C := (-1 : ℂ) ^ (-(k : ℤ)) * I
  have cn : C ≠ 0 := by simp [C, I_ne_zero]
  let s : ℂ := ((-weight k : ℝ) : ℂ)
  have aux (r d : ℤ) (hr : (r = -1 ∧ d = -1) ∨ (r = 3 ∧ d = 1)) :
      Tendsto (fun t => v t ^ (weight k : ℂ) *
        (C⁻¹ * ∑' n, a n * q (z r t) ^ n)) (𝓝[>] 0) (𝓝 (d : ℂ)) := by
    have H (t : ℝ) (ht : 0 < t) := ha (z r t) (by simpa [z, v, div_ofNat_re, div_ofNat_im])
    have zn (t : ℝ) (ht : 0 < t) : z r t ≠ 0 := by
      have hh : 0 < (z r t).im := by simpa [z, v, div_ofNat_im]
      intro e
      simp [e] at hh
    obtain ⟨_, hs, _⟩ := H 1 one_pos
    have pr : 0 < r*d ∧ Odd (r*d) := by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    have he (t : ℝ) (ht : 0 < t) (p : Index) :
        z r t * (p.val.1 * (-1 / (4 * z r t)) + p.val.2) =
          ↑(((p.val.2 : ℝ) * r - p.val.1) / 4) + p.val.2 * v t := by
      have hn := zn t ht
      push_cast
      field_simp
      unfold z
      ring
    refine (lim (k := k) u (z r) (fun t => -1 / (4 * z r t))
      (fun p => ((p.val.2 : ℝ) * r - p.val.1) / 4) (fun p => p.val.2)
      ⟨(r*d,d), pr⟩ d hs.summable he ?_ ?_).congr' ?_
    · intro p h hp
      have e : p.val.2 * r = p.val.1 := by
        exact_mod_cast sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))
      have hpos := p.property.1
      have ho := p.property.2
      obtain ⟨m, hm⟩ := ho
      apply vanish p
      · rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨-m-1, by omega⟩
        · exact ⟨m-p.val.2, by omega⟩
      · rw [← e, Int.natAbs_mul]; exact dvd_mul_right _ _
      · intro hh
        apply hp
        apply Subtype.ext
        apply Prod.ext <;> dsimp <;> rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    · intro t ht
      let w : ℂ := ((r*d : ℤ) : ℂ) * (-1 / (4 * z r t)) + d
      have hw : z r t * w = d * v t := by
        have h := he t ht ⟨(r*d,d),pr⟩
        dsimp only at h
        push_cast at h
        unfold w
        push_cast
        rw [h]; ring
      change v t ^ (weight k : ℂ) * (z r t ^ s * (multiplier u k (r*d) d * w ^ s)) = _
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have hb : 0 < (-z (-1) t).re := by norm_num [z, v, div_re]
        have hi : (-z (-1) t).im < 0 := by simpa [z, v, div_im]
        have hc := combine hb ht (w := w) (by rw [neg_mul, hw]; simp) s
        have hn := negpow hi s
        rw [neg_neg] at hn
        have hm : multiplier u k (-1 * -1) (-1) = (-1 : ℂ) ^ s := by
          norm_num [multiplier, jacobiSym.one_right, s]
        rw [hm, hn, Int.cast_neg, Int.cast_one]
        calc
          _ = ((-1 : ℂ) ^ s) ^ 2 * (v t ^ (weight k : ℂ) *
              ((-z (-1) t) ^ s * w ^ s)) := by ring
          _ = _ := by rw [hc, phase k, cancel t ht, mul_one]
      · have hb : 0 < (z 3 t).re := by norm_num [z, v, div_re]
        have hc := combine hb ht (w := w) (by simpa using hw) s
        have hm : multiplier u k (3 * 1) 1 = 1 := by norm_num [multiplier, jacobiSym.one_right]
        rw [hm, one_mul, hc, cancel t ht, Int.cast_one]
    · filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨_, h, g⟩ := H t ht
      rw [h.tsum_eq, g.tsum_eq, mul_assoc C, inv_mul_cancel_left₀ cn]
  have e := tendsto_nhds_unique_of_eventuallyEq (aux (-1) (-1) (.inl ⟨rfl,rfl⟩))
    (aux 3 1 (.inr ⟨rfl,rfl⟩)) (Eventually.of_forall fun t => by
      dsimp only
      rw [show z 3 t = z (-1) t + 1 by unfold z; push_cast; ring, per])
  norm_num at e
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_461117.main := by
  intro k _ u
  refine ⟨?_, OMA_Helpers.inf, OMA_Helpers.zero⟩
  intro p h
  obtain ⟨m, hm⟩ := p.property.2
  omega
