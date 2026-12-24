import OMAStatements.S_mo_27451

open OMA.S_mo_27451

namespace OMA.P_mo_27451

lemma total_scale {n : ℕ} (P : Finset (Fin n)) (x : Fin n → ℝ) (k : ℝ) :
    total P (fun p => k * x p) = k * total P x := by
  simp only [total, Finset.mul_sum]

lemma scale_exists {m : ℕ} (f : Fin m → ℝ) (a d : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hf : ∀ i, 0 < f i) :
    ∃ k : ℝ, 0 < k ∧ 1 ≤ k * a ∧ 1 ≤ k * d ∧ ∀ i, 1 ≤ k * f i := by
  obtain ⟨b, hb⟩ := Finite.exists_le (fun i => 1 / f i)
  let k := max 1 (max (1/a) (max (1/d) b))
  have hk : 0 < k := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  refine ⟨k, hk, (div_le_iff₀ ha).mp ?_, (div_le_iff₀ hd).mp ?_, fun i => (div_le_iff₀ (hf i)).mp ?_⟩
  · simp [k, le_max_iff]
  · simp [k, le_max_iff]
  · exact le_trans (hb i) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

lemma test_iff {n m : ℕ} (P : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
    (j : Fin n) (c : ℝ) (s : Ordering) :
    (∃ x y, Fits P r x y ∧ 0 < y j ∧ Relation s (x j / y j) c) ↔
      LinearTest P r j c s := by
  constructor
  · rintro ⟨x, y, ⟨hxy, hfit⟩, hy, hr⟩
    let d := match s with
      | .lt => c * y j - x j
      | .eq => 1
      | .gt => x j - c * y j
    have hd : 0 < d := by
      cases s with
      | lt =>
        change x j / y j < c at hr
        exact sub_pos.mpr ((div_lt_iff₀ hy).mp hr)
      | eq => norm_num [d]
      | gt =>
        change c < x j / y j at hr
        exact sub_pos.mpr ((lt_div_iff₀ hy).mp hr)
    obtain ⟨k, hk, hj, hkd, hi⟩ := scale_exists (fun i => total (P i) y) (y j) d hy hd
      (fun i => (hfit i).1)
    refine ⟨fun p => k * x p, fun p => k * y p, fun p => ⟨mul_nonneg hk.le (hxy p).1.1, mul_nonneg hk.le (hxy p).2.1⟩, hj, ?_, ?_⟩
    · intro i
      simp only [total_scale]
      refine ⟨hi i, ?_⟩
      rw [(div_eq_iff (hfit i).1.ne').mp (hfit i).2]
      ring
    · cases s with
      | lt =>
        change k * x j - c * (k * y j) ≤ -1
        change 1 ≤ k * (c * y j - x j) at hkd
        linarith only [hkd]
      | eq =>
        change k * x j - c * (k * y j) = 0
        change x j / y j = c at hr
        rw [(div_eq_iff hy.ne').mp hr]
        ring
      | gt =>
        change 1 ≤ k * x j - c * (k * y j)
        change 1 ≤ k * (x j - c * y j) at hkd
        linarith only [hkd]
  · rintro ⟨X, Y, hXY, hj, hi, hs⟩
    obtain ⟨b, hb⟩ := Finite.exists_le (fun p => max (X p) (Y p))
    let k : ℝ := max 1 b
    have hk : 0 < k := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
    let a := k⁻¹
    have ha : 0 < a := inv_pos.mpr hk
    have hle : ∀ p, X p ≤ k ∧ Y p ≤ k := fun p =>
      ⟨le_trans (le_max_left _ _) (le_trans (hb p) (le_max_right _ _)),
       le_trans (le_max_right _ _) (le_trans (hb p) (le_max_right _ _))⟩
    have hy : 0 < Y j := by linarith
    refine ⟨fun p => a * X p, fun p => a * Y p, ⟨?_, ?_⟩, mul_pos ha hy, ?_⟩
    · intro p
      refine ⟨⟨mul_nonneg ha.le (hXY p).1, ?_⟩, ⟨mul_nonneg ha.le (hXY p).2, ?_⟩⟩
      · change k⁻¹ * X p ≤ 1
        rw [inv_mul_eq_div]
        exact (div_le_one hk).mpr (hle p).1
      · change k⁻¹ * Y p ≤ 1
        rw [inv_mul_eq_div]
        exact (div_le_one hk).mpr (hle p).2
    · intro i
      have hpos : 0 < total (P i) Y := by linarith [(hi i).1]
      simp only [total_scale]
      exact ⟨mul_pos ha hpos, (mul_div_mul_left _ _ ha.ne').trans ((div_eq_iff hpos.ne').mpr (hi i).2)⟩
    · rw [mul_div_mul_left _ _ ha.ne']
      cases s with
      | lt =>
        change X j - c * Y j ≤ -1 at hs
        change X j / Y j < c
        exact (div_lt_iff₀ hy).mpr (by linarith)
      | eq =>
        change X j - c * Y j = 0 at hs
        change X j / Y j = c
        exact (div_eq_iff hy.ne').mpr (by linarith)
      | gt =>
        change 1 ≤ X j - c * Y j at hs
        change c < X j / Y j
        exact (lt_div_iff₀ hy).mpr (by linarith)

end OMA.P_mo_27451

theorem OMA.solution : type_of% @OMA.S_mo_27451.main := by
  intro n m P r j c
  have h := OMA.P_mo_27451.test_iff P r j c
  refine ⟨h, ?_⟩
  constructor
  · rintro ⟨⟨x, y, hfit, hy⟩, heq⟩
    refine ⟨(h .eq).mp ⟨x, y, hfit, hy, heq x y hfit hy⟩, ?_, ?_⟩
    · intro ht
      obtain ⟨u, v, hu, hv, hr⟩ := (h .lt).mpr ht
      change u j / v j < c at hr
      rw [heq u v hu hv] at hr
      exact (lt_irrefl _ hr)
    · intro ht
      obtain ⟨u, v, hu, hv, hr⟩ := (h .gt).mpr ht
      change c < u j / v j at hr
      rw [heq u v hu hv] at hr
      exact (lt_irrefl _ hr)
  · rintro ⟨he, hl, hg⟩
    obtain ⟨x, y, hfit, hy, _⟩ := (h .eq).mpr he
    refine ⟨⟨x, y, hfit, hy⟩, fun u v hu hv => ?_⟩
    rcases lt_trichotomy (u j / v j) c with hlt | heq | hgt
    · exact False.elim (hl ((h .lt).mp ⟨u,v,hu,hv,hlt⟩))
    · exact heq
    · exact False.elim (hg ((h .gt).mp ⟨u,v,hu,hv,hgt⟩))
