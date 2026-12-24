import OMAStatements.S_mo_454826

open OMA.S_mo_454826
open Filter Set
open scoped Topology BigOperators

namespace OMA.P_mo_454826

noncomputable def K (H D a b : ℝ) : ℝ :=
  (1 / 2 * (a ^ (2 * H) + b ^ (2 * H) - |a-b| ^ (2 * H))) /
    (a ^ H * b ^ H) + D

lemma K_symm (H D a b : ℝ) : K H D a b = K H D b a := by
  unfold K
  rw [abs_sub_comm a b, add_comm (a ^ (2 * H)), mul_comm (a ^ H)]

lemma K_diag (H D a : ℝ) (hH : 0 < H) (ha : 0 < a) :
    K H D a a = 1 + D := by
  unfold K
  rw [sub_self, abs_zero, Real.zero_rpow (by positivity : 2 * H ≠ 0),
    show 2 * H = H + H by ring, Real.rpow_add ha]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ha H)] <;> ring

lemma K_scale (H D a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    K H D (a*b) b = K H D a 1 := by
  unfold K
  rw [show a*b-b = (a-1)*b by ring, abs_mul, abs_of_pos hb,
    Real.mul_rpow ha.le hb.le, Real.mul_rpow (abs_nonneg _) hb.le,
    Real.mul_rpow ha.le hb.le]
  simp only [Real.one_rpow, mul_one]
  have hb2 : b ^ (2*H) = b ^ H * b ^ H := by
    rw [show 2*H = H+H by ring, Real.rpow_add hb]
  rw [hb2]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ha H),
    ne_of_gt (Real.rpow_pos_of_pos hb H)] <;> ring

lemma K_lim (H D : ℝ) (hH : 0 < H) (hH' : H < 1) :
    Tendsto (fun x => K H D x 1) (𝓝[>] (0 : ℝ)) (𝓝 D) := by
  have hd : HasDerivAt (fun x : ℝ => (1-x) ^ (2*H)) (-(2*H)) 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (hasDerivAt_id' (0 : ℝ))).rpow_const
      (p := 2*H) (Or.inl (by norm_num))
    simpa using h
  have hs : Tendsto (fun x : ℝ => x⁻¹ * ((1-x) ^ (2*H) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(2*H))) := by
    simpa [smul_eq_mul] using hd.tendsto_slope_zero_right
  have hp (q : ℝ) (hq : 0 < q) :
      Tendsto (fun x : ℝ => x ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto
    rw [Real.zero_rpow hq.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hh := (hp H hH).sub ((hp (1-H) (sub_pos.mpr hH')).mul hs)
  have ht := (tendsto_const_nhds (x := (1/2 : ℝ))).mul hh
  have ht' := ht.add (tendsto_const_nhds (x := D))
  simp only [zero_mul, mul_zero, sub_zero, zero_add] at ht'
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx hx1
  have hxpos : 0 < x := hx
  have hxlt : x < 1 := hx1
  unfold K
  rw [abs_of_nonpos (sub_nonpos.mpr hxlt.le), neg_sub, Real.one_rpow, Real.one_rpow,
    mul_one]
  have hx2 : x ^ (2*H) = x ^ H * x ^ H := by
    rw [show 2*H = H+H by ring, Real.rpow_add hxpos]
  rw [hx2]
  have hxpow : x ^ (1-H) * x ^ H = x := by
    rw [← Real.rpow_add hxpos, show 1-H+H = 1 by ring, Real.rpow_one]
  have hp0 := (Real.rpow_pos_of_pos hxpos H).ne'
  generalize (1-x)^(2*H) = y
  field_simp [hxpos.ne', hp0]
  linear_combination (1 - y) * hxpow

lemma off_lim (H D : ℝ) (hH : 0 < H) (hH' : H < 1) (i j : ℕ) (hij : j < i) :
    Tendsto (fun x : ℝ => K H D (x^i) (x^j)) (𝓝[>] (0 : ℝ)) (𝓝 D) := by
  have hp : Tendsto (fun x : ℝ => x ^ (i-j)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (continuousAt_id.pow (i-j) : ContinuousAt (fun x : ℝ => x^(i-j)) 0).tendsto
      change Tendsto (fun x : ℝ => x^(i-j)) (𝓝 0) (𝓝 ((0 : ℝ)^(i-j))) at h
      rw [zero_pow (Nat.sub_ne_zero_of_lt hij)] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
      exact pow_pos (show 0 < x from hx) _
  apply ((K_lim H D hH hH').comp hp).congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
  change K H D (x^(i-j)) 1 = K H D (x^i) (x^j)
  rw [← K_scale H D _ (x^j) (pow_pos hx _) (pow_pos hx _), ← pow_add,
    Nat.sub_add_cancel hij.le]

end OMA.P_mo_454826

open OMA.P_mo_454826

theorem OMA.solution : type_of% @OMA.S_mo_454826.main := by
  intro H hH hH' D hpd
  classical
  have hb (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) * D + 1) := by
    have hlim (i j : Fin n) :
        Tendsto (fun x : ℝ => K H D (x^i.val) (x^j.val)) (𝓝[>] (0 : ℝ))
          (𝓝 (D + if i = j then 1 else 0)) := by
      by_cases he : i = j
      · subst j
        simp only [if_true]
        apply (tendsto_const_nhds (x := D+1)).congr'
        filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
        rw [K_diag H D _ hH (pow_pos hx _), add_comm]
      · simp only [he, if_false, add_zero]
        rcases lt_or_gt_of_ne (fun h => he (Fin.ext h)) with h | h
        · apply (off_lim H D hH hH' j.val i.val h).congr'
          exact Eventually.of_forall fun x => K_symm H D _ _
        · exact off_lim H D hH hH' i.val j.val h
    have hsum : Tendsto (fun x : ℝ => ∑ i : Fin n, ∑ j : Fin n, K H D (x^i.val) (x^j.val))
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : Fin n, ∑ j : Fin n, (D + if i = j then 1 else 0))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hlim i j
    have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (D + if i = j then 1 else 0) := by
      apply ge_of_tendsto hsum
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
      have ht (i : Fin n) : 0 < x ^ i.val := pow_pos hx _
      have hh := hpd n (fun i => x ^ i.val) (fun i => ((x ^ i.val) ^ H)⁻¹)
        (fun i => (ht i).le)
      calc
        0 ≤ _ := hh
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          unfold K
          field_simp [ne_of_gt (Real.rpow_pos_of_pos (ht i) H),
            ne_of_gt (Real.rpow_pos_of_pos (ht j) H)] <;> ring
    simpa [Finset.sum_add_distrib, add_comm, mul_comm, mul_add] using hnonneg
  by_contra! hd
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-D))
  have hn' := (div_lt_iff₀ (neg_pos.mpr hd)).mp hn
  have hn0 : 0 < (n : ℝ) := (one_div_pos.mpr (neg_pos.mpr hd)).trans hn
  exact (not_lt_of_ge (hb n)) (mul_neg_of_pos_of_neg hn0 (by linarith))
