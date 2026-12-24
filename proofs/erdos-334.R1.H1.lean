import OMAReductions.R_erdos_334_R1

open OMA.S_erdos_334

private lemma smooth_of_le {s m : ℕ} (hm : 0 < m) (h : m ≤ s) : IsSmooth s m :=
  fun _ _ hd => (Nat.le_of_dvd hm hd).trans h

private lemma smooth_mul {s a b : ℕ} (ha : IsSmooth s a) (hb : IsSmooth s b) :
    IsSmooth s (a * b) := fun p hp hd => (hp.dvd_mul.mp hd).elim (ha p hp) (hb p hp)

private lemma smooth_even {s m : ℕ} (hs : 2 ≤ s) (hm : 0 < m) (he : 2 ∣ m)
    (hle : m ≤ 2 * s) : IsSmooth s m := by
  obtain ⟨k, rfl⟩ := he
  exact smooth_mul (smooth_of_le (by decide) hs) (smooth_of_le (by omega) (by omega))

private lemma decompose {s r : ℕ} (hs : 7 ≤ s) (hr : r ≤ 2 * s) :
    ∃ a b, a + b = s ^ 2 + r ∧ IsSmooth s a ∧ IsSmooth s b := by
  have hself : IsSmooth s s := smooth_of_le (by omega) le_rfl
  have hpred : IsSmooth s (s - 1) := smooth_of_le (by omega) (by omega)
  have heven {m : ℕ} := smooth_even (m := m) (show 2 ≤ s by omega)
  by_cases hz : r = 0
  · subst r
    refine ⟨s * (s - 1), s, ?_, smooth_mul hself hpred, hself⟩
    zify [show 1 ≤ s by omega]
    ring
  by_cases hsmall : r ≤ s
  · exact ⟨s * s, r, by rw [pow_two], smooth_mul hself hself, smooth_of_le (by omega) hsmall⟩
  by_cases hrEven : 2 ∣ r
  · exact ⟨s * s, r, by rw [pow_two], smooth_mul hself hself, heven (by omega) hrEven hr⟩
  by_cases hsEven : 2 ∣ s
  · by_cases htop : r ≤ 2 * s - 2
    · refine ⟨(s - 1) * (s + 2), r - s + 2, ?_, smooth_mul hpred
        (heven (by omega) (by omega) (by omega)), smooth_of_le (by omega) (by omega)⟩
      zify [show 1 ≤ s by omega, show s ≤ r by omega]
      ring
    · refine ⟨(s - 2) * (s + 4), 7, ?_, smooth_mul (smooth_of_le (by omega) (by omega))
        (heven (by omega) (by omega) (by omega)), smooth_of_le (by decide) hs⟩
      rw [show r = 2 * s - 1 by omega]
      zify [show 2 ≤ s by omega, show 1 ≤ 2 * s by omega]
      ring
  · refine ⟨(s - 1) * (s + 1), r + 1, ?_, smooth_mul hpred
      (heven (by omega) (by omega) (by omega)), heven (by omega) (by omega) (by omega)⟩
    zify [show 1 ≤ s by omega]
    ring

theorem OMA.solution : OMA.R_erdos_334_R1.H1 := by
  refine Filter.eventually_atTop.mpr ⟨49, fun n hn => ?_⟩
  let s := n.sqrt
  have hs : 7 ≤ s := Nat.le_sqrt'.2 hn
  have hsq : s ^ 2 ≤ n := Nat.sqrt_le' n
  have hmax : n ≤ s ^ 2 + s + s := by simpa only [pow_two] using Nat.sqrt_le_add n
  have hbest : bestSmoothBound n ≤ s := by
    apply Nat.sInf_le
    obtain ⟨a, b, hab, ha, hb⟩ := decompose hs (r := n - s ^ 2) (by omega)
    exact ⟨a, b, by omega, ha, hb⟩
  exact (Nat.pow_le_pow_left hbest 2).trans hsq
