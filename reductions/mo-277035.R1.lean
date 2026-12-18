import OMAStatements.S_mo_277035

/-!
# Probability mass and boundary integrals for uniform random triangles
Credit: @Oceanswave

The three disjoint triangle-inequality failures each cut a tetrahedron
of side (n-2)₊ from the cube. The calculation below integrates their
cross-sectional lengths, including n ≤ 2. The two remaining identities
concern the homogeneous Heron numerator and its planar boundary faces.
-/

namespace OMA.R_mo_277035_R1

open OMA.S_mo_277035 Set MeasureTheory

private lemma positive_integral {u v : ℝ} (huv : u ≤ v) (k : ℕ) :
    (∫ t in u..v, (max t 0)^(k+1)) =
      ((max v 0)^(k+2) - (max u 0)^(k+2)) / ((k:ℝ)+2) := by
  have neg {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
      (∫ t in a..b, (max t 0)^(k+1)) = 0 := by
    calc
      _ = ∫ _ in a..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hab] at ht
        simp [max_eq_right (ht.2.trans hb)]
      _ = _ := intervalIntegral.integral_zero
  have pos {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
      (∫ t in a..b, (max t 0)^(k+1)) = (b^(k+2)-a^(k+2))/((k:ℝ)+2) := by
    calc
      _ = ∫ t in a..b, t^(k+1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hab] at ht
        dsimp only
        rw [max_eq_left (ha.trans ht.1)]
      _ = _ := by rw [integral_pow]; push_cast; ring
  by_cases hv : v ≤ 0
  · simp [neg huv hv,max_eq_right hv,max_eq_right (huv.trans hv)]
  by_cases hu : 0 ≤ u
  · simp [pos huv hu,max_eq_left hu,max_eq_left (hu.trans huv)]
  have hC : Continuous (fun t : ℝ => (max t 0)^(k+1)) := (continuous_id.max continuous_const).pow _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable u 0) (hC.intervalIntegrable 0 v),
    neg (le_of_not_ge hu) le_rfl,pos (le_of_not_ge hv) le_rfl,max_eq_right (le_of_not_ge hu),
    max_eq_left (le_of_not_ge hv)]
  simp

private lemma left_cut {n : ℝ} (hn : 1 ≤ n) (a : ℝ) (k : ℕ) :
    (∫ t in (1:ℝ)..n, (max (a-t) 0)^(k+1)) =
    ((max (a-1) 0)^(k+2) - (max (a-n) 0)^(k+2))/((k:ℝ)+2) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => (max t 0)^(k+1)) a]
  exact positive_integral (by linarith) k

private lemma right_cut {n : ℝ} (hn : 1 ≤ n) (a : ℝ) (k : ℕ) :
    (∫ t in (1:ℝ)..n, (max (t-a) 0)^(k+1)) =
    ((max (n-a) 0)^(k+2) - (max (1-a) 0)^(k+2))/((k:ℝ)+2) := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => (max t 0)^(k+1)) a]
  exact positive_integral (by linarith) k

private lemma slice {n a b : ℝ} (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n) :
    (∫ c in (1:ℝ)..n, if a+b>c ∧ b+c>a ∧ c+a>b then (1:ℝ) else 0) =
    n-1-max (n-a-b) 0-max (a-b-1) 0-max (b-a-1) 0 := by
  let lo := max 1 (max (a-b) (b-a))
  let hi := min n (a+b)
  have hn := ha.1.trans ha.2
  have h1 : 1 ≤ lo := le_max_left _ _
  have h2 : hi ≤ n := min_le_left _ _
  obtain ⟨ha1,han⟩ := ha
  obtain ⟨hb1,hbn⟩ := hb
  have hlh : lo ≤ hi := by dsimp [lo,hi]; simp only [max_le_iff,le_min_iff]; constructor <;> (repeat' constructor) <;> linarith
  calc
    _ = ∫ c in (1:ℝ)..n, (Ioc lo hi).indicator (fun _ => (1:ℝ)) c := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne (a+b)] with c hc hmem
      rw [uIoc_of_le hn] at hmem
      have he : (a+b>c ∧ b+c>a ∧ c+a>b) ↔ c ∈ Ioc lo hi := by
        simp only [mem_Ioc,lo,hi,max_lt_iff,le_min_iff]
        obtain ⟨h1,h2⟩ := hmem
        constructor
        · rintro ⟨hc₁,hc₂,hc₃⟩
          exact ⟨⟨h1,by linarith,by linarith⟩,h2,hc₁.le⟩
        · rintro ⟨⟨_,hc₂,hc₃⟩,_,hc₁⟩
          exact ⟨lt_of_le_of_ne hc₁ hc,by linarith,by linarith⟩
      simp [he,Set.indicator]
    _ = hi-lo := by
      rw [intervalIntegral.integral_of_le hn,setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc h1 h2),setIntegral_const,Real.volume_real_Ioc_of_le hlh]
      simp
    _ = _ := by
      dsimp [lo,hi]; simp only [max_def,min_def]; split_ifs <;> linarith

private lemma square_slice {n a : ℝ} (ha : a ∈ Icc 1 n) :
    (∫ b in (1:ℝ)..n, ∫ c in (1:ℝ)..n, if a+b>c ∧ b+c>a ∧ c+a>b then (1:ℝ) else 0) =
    (n-1)^2 - (max (n-1-a) 0)^2 - (max (a-2) 0)^2/2 := by
  have hn := ha.1.trans ha.2
  have h₁ := left_cut hn (n-a) 0
  have h₂ := left_cut hn (a-1) 0
  have h₃ := right_cut hn (a+1) 0
  obtain ⟨ha1,han⟩ := ha
  norm_num only [Nat.reduceAdd,Nat.cast_zero,zero_add,pow_one] at h₁ h₂ h₃
  rw [max_eq_right (show n-a-n ≤ 0 by linarith)] at h₁
  rw [max_eq_right (show a-1-n ≤ 0 by linarith)] at h₂
  rw [max_eq_right (show 1-(a+1) ≤ 0 by linarith)] at h₃
  calc
    _ = ∫ b in (1:ℝ)..n, n-1-max ((n-a)-b) 0-max ((a-1)-b) 0-max (b-(a+1)) 0 := by
      apply intervalIntegral.integral_congr
      intro b hb
      rw [uIcc_of_le hn] at hb
      dsimp only
      rw [slice ⟨ha1,han⟩ hb]
      ring_nf
    _ = _ := by
      rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub,intervalIntegral.integral_sub,
        h₁,h₂,h₃,intervalIntegral.integral_const]
      · simp only [smul_eq_mul]
        ring_nf
      all_goals apply Continuous.intervalIntegrable; fun_prop

private lemma triangle_mass {n : ℝ} (hn : 1 ≤ n) : triangleMass n = massFormula n := by
  have h₁ := left_cut hn (n-1) 1
  have h₂ := right_cut hn 2 1
  norm_num only [Nat.reduceAdd,Nat.cast_one,Nat.cast_ofNat] at h₁ h₂
  rw [max_eq_right (show n-1-n ≤ 0 by linarith)] at h₁
  norm_num at h₂
  unfold triangleMass massFormula
  calc
    _ = ∫ a in (1:ℝ)..n, (n-1)^2 - (max (n-1-a) 0)^2 - (max (a-2) 0)^2/2 := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le hn] at ha
      exact square_slice ha
    _ = _ := by
      rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub,intervalIntegral.integral_div,
        h₁,h₂,intervalIntegral.integral_const]
      · rw [max_comm 0 (n-2),show n-1-1 = n-2 by ring]
        simp only [smul_eq_mul]
        ring
      all_goals apply Continuous.intervalIntegrable; fun_prop

def H1 : Prop := ∀ n : ℝ, 1 < n →
    5 * (∫ a in (1:ℝ)..n, ∫ b in (1:ℝ)..n, ∫ c in (1:ℝ)..n, heron a b c) =
      3 * (n * (∫ a in (1:ℝ)..n, ∫ b in (1:ℝ)..n, heron a b n) -
        (∫ a in (1:ℝ)..n, ∫ b in (1:ℝ)..n, heron a b 1))

def H2 : Prop := ∀ n z : ℝ, 1 < n → 1 ≤ z → z ≤ n →
    (∫ a in (1:ℝ)..n, ∫ b in (1:ℝ)..n, heron a b z) = face n z

theorem main : H1 → H2 → type_of% @OMA.S_mo_277035.main := by
  intro hvol hface n hn
  by_cases h : n = 1
  · subst n
    norm_num [expected,answer,heron]
  have hlt : 1 < n := lt_of_le_of_ne hn (Ne.symm h)
  have hv := hvol n hlt
  rw [hface n n hlt hn le_rfl,hface n 1 hlt le_rfl hn] at hv
  simp only [expected,answer,if_neg h,triangle_mass hn]
  rw [← hv]
  ring

end OMA.R_mo_277035_R1
