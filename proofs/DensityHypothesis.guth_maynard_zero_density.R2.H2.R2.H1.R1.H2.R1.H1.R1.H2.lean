import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1

-- Step DensityHypothesis.guth_maynard_zero_density.R2.H2.R2.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction DensityHypothesis.guth_maynard_zero_density.R2.H2.R2.H1.R1.H2.R1.H1.R1
-- Credit: @survexman
-- H2 := ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,     ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N, ∑ d₃ ∈ Finset.Icc 1 N, ∑ d₄ ∈ Finset.Icc 1 N,       ((Nat.gcd (d₁ * d₂) (d₃ * d₄) : ℝ) / ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ)) ≤ C * (N : ℝ) ^ η

open Finset

namespace OMA.S098GcdSum

noncomputable def H (N : ℕ) : ℝ := ∑ k ∈ Icc 1 N, (1:ℝ) / k

lemma H_nonneg (N : ℕ) : 0 ≤ H N := Finset.sum_nonneg fun _ _ => by positivity

lemma harm_mult (m N : ℕ) (hm : 0 < m) :
    ∑ d ∈ Icc 1 N, (if m ∣ d then (1:ℝ) / d else 0) ≤ (1 / (m:ℝ)) * H N := by
  rw [← Finset.sum_filter]
  have hsub : (Icc 1 N).filter (fun d => m ∣ d) ⊆ (Icc 1 N).image (fun k => m * k) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hd
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    refine Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨hk, ?_⟩, rfl⟩
    exact le_trans (Nat.le_mul_of_pos_left k hm) h2
  calc ∑ d ∈ (Icc 1 N).filter (fun d => m ∣ d), (1:ℝ) / d
      ≤ ∑ d ∈ (Icc 1 N).image (fun k => m * k), (1:ℝ) / d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ k ∈ Icc 1 N, (1:ℝ) / ((m * k : ℕ) : ℝ) := by
        rw [Finset.sum_image]
        intro a _ b _ h
        exact Nat.eq_of_mul_eq_mul_left hm h
    _ = (1 / (m:ℝ)) * H N := by
        rw [H, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        rw [one_div_mul_one_div]

lemma gen {α : Type*} (P : Finset α) (m : α → ℕ) (w : α → ℝ) (M : ℕ)
    (hm : ∀ x ∈ P, 1 ≤ m x ∧ m x ≤ M) (hw : ∀ x ∈ P, 0 ≤ w x) :
    ∑ x ∈ P, ∑ y ∈ P, (Nat.gcd (m x) (m y) : ℝ) * (w x * w y) ≤
      ∑ e ∈ Icc 1 M, (e:ℝ) * (∑ x ∈ P, if e ∣ m x then w x else 0) ^ 2 := by
  have hR : ∑ e ∈ Icc 1 M, (e:ℝ) * (∑ x ∈ P, if e ∣ m x then w x else 0) ^ 2 =
      ∑ x ∈ P, ∑ y ∈ P, ∑ e ∈ Icc 1 M,
        (e:ℝ) * ((if e ∣ m x then w x else 0) * (if e ∣ m y then w y else 0)) := by
    simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [hR]
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
  set g := Nat.gcd (m x) (m y) with hg
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro h; rw [Nat.gcd_eq_zero_iff] at h; have := (hm x hx).1; omega)
  have hgM : g ≤ M := le_trans (Nat.le_of_dvd (by have := (hm x hx).1; omega)
    (Nat.gcd_dvd_left _ _)) (hm x hx).2
  have hmem : g ∈ Icc 1 M := Finset.mem_Icc.2 ⟨hg1, hgM⟩
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun e : ℕ => (e:ℝ) *((if e ∣ m x then w x else 0) * (if e ∣ m y then w y else 0)))
    (fun e _ => ?_) hmem)
  · simp [Nat.gcd_dvd_left, Nat.gcd_dvd_right, g]
  · have := hw x hx; have := hw y hy
    positivity

lemma stepB (e N : ℕ) (he : 0 < e) :
    ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, (if e ∣ x.1 * x.2 then (1:ℝ) / ((x.1 * x.2 : ℕ) : ℝ) else 0)
      ≤ (H N / e) * ∑ d ∈ Icc 1 N, (Nat.gcd e d : ℝ) / d := by
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun d1 hd1 => ?_
  have hd1p : 0 < d1 := (Finset.mem_Icc.1 hd1).1
  have hg : 0 < Nat.gcd e d1 := Nat.gcd_pos_of_pos_left _ he
  have hk : 0 < e / Nat.gcd e d1 :=
    Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_left _ _)) hg
  have hkey : ∀ d2, e ∣ d1 * d2 → e / Nat.gcd e d1 ∣ d2 := by
    intro d2 h
    have hcop : Nat.Coprime (e / Nat.gcd e d1) (d1 / Nat.gcd e d1) :=
      Nat.coprime_div_gcd_div_gcd hg
    have h2 : e / Nat.gcd e d1 ∣ (d1 / Nat.gcd e d1) * d2 := by
      have he' : e = Nat.gcd e d1 * (e / Nat.gcd e d1) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left e d1)).symm
      have hd' : d1 = Nat.gcd e d1 * (d1 / Nat.gcd e d1) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right e d1)).symm
      have : Nat.gcd e d1 * (e / Nat.gcd e d1) ∣
          Nat.gcd e d1 * ((d1 / Nat.gcd e d1) * d2) := by
        rw [← he', ← mul_assoc, ← hd']; exact h
      exact Nat.dvd_of_mul_dvd_mul_left hg this
    exact hcop.dvd_of_dvd_mul_left h2
  calc ∑ d2 ∈ Icc 1 N, (if e ∣ (d1, d2).1 * (d1, d2).2 then
          (1:ℝ) / (((d1, d2).1 * (d1, d2).2 : ℕ) : ℝ) else 0)
      ≤ ∑ d2 ∈ Icc 1 N, (1 / (d1:ℝ)) *
          (if e / Nat.gcd e d1 ∣ d2 then (1:ℝ) / d2 else 0) := by
        refine Finset.sum_le_sum fun d2 _ => ?_
        dsimp only
        by_cases h : e ∣ d1 * d2
        · rw [if_pos h, if_pos (hkey d2 h)]; push_cast; rw [one_div_mul_one_div]
        · rw [if_neg h]; split_ifs <;> positivity
    _ = (1 / (d1:ℝ)) * ∑ d2 ∈ Icc 1 N,
          (if e / Nat.gcd e d1 ∣ d2 then (1:ℝ) / d2 else 0) := by rw [Finset.mul_sum]
    _ ≤ (1 / (d1:ℝ)) * ((1 / ((e / Nat.gcd e d1 : ℕ) : ℝ)) * H N) := by
        gcongr; exact harm_mult _ N hk
    _ = H N / e * ((Nat.gcd e d1 : ℝ) / d1) := by
        rw [Nat.cast_div (Nat.gcd_dvd_left e d1) (by positivity)]
        have : (0:ℝ) < Nat.gcd e d1 := by exact_mod_cast hg
        have : (0:ℝ) < e := by exact_mod_cast he
        have : (0:ℝ) < d1 := by exact_mod_cast hd1p
        field_simp

lemma stepB' (e N : ℕ) : ∑ d ∈ Icc 1 N, (Nat.gcd e d : ℝ) / d ≤
    H N * ∑ f ∈ Icc 1 N, (if f ∣ e then (1:ℝ) else 0) := by
  calc ∑ d ∈ Icc 1 N, (Nat.gcd e d : ℝ) / d
      ≤ ∑ d ∈ Icc 1 N, ∑ f ∈ Icc 1 N,
          (if f ∣ e then (f:ℝ) * (if f ∣ d then (1:ℝ) / d else 0) else 0) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 := Finset.mem_Icc.1 hd
        have hgm : Nat.gcd e d ∈ Icc 1 N := Finset.mem_Icc.2
          ⟨Nat.gcd_pos_of_pos_right _ (by omega), le_trans (Nat.gcd_le_right _ (by omega)) hd1.2⟩
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum
          (f := fun f : ℕ => (if f ∣ e then (f:ℝ) * (if f ∣ d then (1:ℝ) / d else 0) else 0))
          (fun f _ => by split_ifs <;> positivity) hgm)
        rw [if_pos (Nat.gcd_dvd_left e d), if_pos (Nat.gcd_dvd_right e d)]; ring
    _ = ∑ f ∈ Icc 1 N, (if f ∣ e then
          (f:ℝ) * ∑ d ∈ Icc 1 N, (if f ∣ d then (1:ℝ) / d else 0) else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp [Finset.mul_sum]
    _ ≤ ∑ f ∈ Icc 1 N, (if f ∣ e then (f:ℝ) * ((1 / (f:ℝ)) * H N) else 0) := by
        refine Finset.sum_le_sum fun f hf => ?_
        have : 0 < f := (Finset.mem_Icc.1 hf).1
        split_ifs
        · gcongr; exact harm_mult f N this
        · rfl
    _ = H N * ∑ f ∈ Icc 1 N, (if f ∣ e then (1:ℝ) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf => ?_
        have : (0:ℝ) < f := by exact_mod_cast (Finset.mem_Icc.1 hf).1
        split_ifs
        · field_simp
        · simp

lemma stepC (N M : ℕ) :
    ∑ e ∈ Icc 1 M, (∑ f ∈ Icc 1 N, (if f ∣ e then (1:ℝ) else 0)) ^ 2 / e ≤
      H M * ∑ f ∈ Icc 1 N, ∑ f' ∈ Icc 1 N,
        (Nat.gcd f f' : ℝ) * ((1 / (f:ℝ)) * (1 / (f':ℝ))) := by
  calc ∑ e ∈ Icc 1 M, (∑ f ∈ Icc 1 N, (if f ∣ e then (1:ℝ) else 0)) ^ 2 / e
      = ∑ f ∈ Icc 1 N, ∑ f' ∈ Icc 1 N, ∑ e ∈ Icc 1 M,
          (if Nat.lcm f f' ∣ e then (1:ℝ) / e else 0) := by
        simp_rw [sq, Finset.sum_mul_sum, Finset.sum_div]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f' _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h1 : f ∣ e <;> by_cases h2 : f' ∣ e <;> simp [h1, h2, Nat.lcm_dvd_iff]
    _ ≤ ∑ f ∈ Icc 1 N, ∑ f' ∈ Icc 1 N, (1 / (Nat.lcm f f' : ℝ)) * H M := by
        gcongr with f hf f' hf'
        exact harm_mult _ M (Nat.lcm_pos (Finset.mem_Icc.1 hf).1 (Finset.mem_Icc.1 hf').1)
    _ = H M * ∑ f ∈ Icc 1 N, ∑ f' ∈ Icc 1 N,
          (Nat.gcd f f' : ℝ) * ((1 / (f:ℝ)) * (1 / (f':ℝ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f' hf' => ?_
        have hf0 : 0 < f := (Finset.mem_Icc.1 hf).1
        have hf0' : 0 < f' := (Finset.mem_Icc.1 hf').1
        have hgl : (Nat.gcd f f' : ℝ) * (Nat.lcm f f' : ℝ) = (f:ℝ) * f' := by
          exact_mod_cast Nat.gcd_mul_lcm f f'
        have : (0:ℝ) < Nat.lcm f f' := by exact_mod_cast Nat.lcm_pos hf0 hf0'
        have : (0:ℝ) < f := by exact_mod_cast hf0
        have : (0:ℝ) < f' := by exact_mod_cast hf0'
        field_simp
        linear_combination (-H M) * hgl

lemma stepD (N : ℕ) : ∑ f ∈ Icc 1 N, ∑ f' ∈ Icc 1 N,
    (Nat.gcd f f' : ℝ) * ((1 / (f:ℝ)) * (1 / (f':ℝ))) ≤ H N ^ 3 := by
  calc _ ≤ ∑ g ∈ Icc 1 N, (g:ℝ) * (∑ f ∈ Icc 1 N, if g ∣ id f then 1 / (f:ℝ) else 0) ^ 2 :=
        gen (Icc 1 N) id (fun f => 1 / (f:ℝ)) N (fun x hx => Finset.mem_Icc.1 hx)
          (fun _ _ => by positivity)
    _ ≤ ∑ g ∈ Icc 1 N, (g:ℝ) * ((1 / (g:ℝ)) * H N) ^ 2 := by
        gcongr with g hg
        exact harm_mult g N (Finset.mem_Icc.1 hg).1
    _ = H N ^ 3 := by
        have : ∀ g ∈ Icc 1 N, (g:ℝ) * ((1 / (g:ℝ)) * H N) ^ 2 = H N ^ 2 * (1 / (g:ℝ)) := by
          intro g hg
          have : (0:ℝ) < g := by exact_mod_cast (Finset.mem_Icc.1 hg).1
          field_simp
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
        change H N ^ 2 * H N = H N ^ 3
        ring

lemma main_bound (N : ℕ) :
    ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N, ∑ d₃ ∈ Finset.Icc 1 N, ∑ d₄ ∈ Finset.Icc 1 N,
      ((Nat.gcd (d₁ * d₂) (d₃ * d₄) : ℝ) / ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ)) ≤
      H N ^ 7 * H (N * N) := by
  have h0 : ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N, ∑ d₃ ∈ Finset.Icc 1 N,
      ∑ d₄ ∈ Finset.Icc 1 N,
      ((Nat.gcd (d₁ * d₂) (d₃ * d₄) : ℝ) / ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ)) =
      ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, ∑ y ∈ Icc 1 N ×ˢ Icc 1 N,
        (Nat.gcd (x.1 * x.2) (y.1 * y.2) : ℝ) *
          ((fun x : ℕ × ℕ => (1:ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) x *
           (fun x : ℕ × ℕ => (1:ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) y) := by
    simp only [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    push_cast
    ring
  rw [h0]
  have hP : ∀ x ∈ Icc 1 N ×ˢ Icc 1 N, 1 ≤ x.1 * x.2 ∧ x.1 * x.2 ≤ N * N := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
    exact ⟨Nat.one_le_iff_ne_zero.2 (by
      have := hx.1.1; have := hx.2.1; positivity), Nat.mul_le_mul hx.1.2 hx.2.2⟩
  refine le_trans (gen (Icc 1 N ×ˢ Icc 1 N) (fun x : ℕ × ℕ => x.1 * x.2)
    (fun x : ℕ × ℕ => (1:ℝ) / ((x.1 * x.2 : ℕ) : ℝ)) (N * N) hP (fun _ _ => by positivity)) ?_
  calc ∑ e ∈ Icc 1 (N * N), (e:ℝ) * (∑ x ∈ Icc 1 N ×ˢ Icc 1 N,
          if e ∣ x.1 * x.2 then (1:ℝ) / ((x.1 * x.2 : ℕ) : ℝ) else 0) ^ 2
      ≤ ∑ e ∈ Icc 1 (N * N), (e:ℝ) * ((H N / e) * (H N * (∑ f ∈ Icc 1 N, (if f ∣ e then (1:ℝ) else 0)))) ^ 2 := by
        refine Finset.sum_le_sum fun e he => ?_
        have he0 : 0 < e := (Finset.mem_Icc.1 he).1
        have hA0 : 0 ≤ ∑ x ∈ Icc 1 N ×ˢ Icc 1 N,
            (if e ∣ x.1 * x.2 then (1:ℝ) / ((x.1 * x.2 : ℕ) : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        have hA := le_trans (stepB e N he0)
          (mul_le_mul_of_nonneg_left (stepB' e N) (div_nonneg (H_nonneg N) (Nat.cast_nonneg e)))
        gcongr
    _ = H N ^ 4 * ∑ e ∈ Icc 1 (N * N), (∑ f ∈ Icc 1 N, (if f ∣ e then (1:ℝ) else 0)) ^ 2 / e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have : (0:ℝ) < e := by exact_mod_cast (Finset.mem_Icc.1 he).1
        field_simp
    _ ≤ H N ^ 4 * (H (N * N) * H N ^ 3) := by
        gcongr
        exact le_trans (stepC N (N * N)) (mul_le_mul_of_nonneg_left (stepD N) (H_nonneg _))
    _ = H N ^ 7 * H (N * N) := by ring

lemma H_le_log (N : ℕ) : H N ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  have : H N = ((harmonic N : ℚ) : ℝ) := by
    simp only [H, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [this]; exact h

lemma final : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    ∑ d₁ ∈ Finset.Icc 1 N, ∑ d₂ ∈ Finset.Icc 1 N, ∑ d₃ ∈ Finset.Icc 1 N, ∑ d₄ ∈ Finset.Icc 1 N,
      ((Nat.gcd (d₁ * d₂) (d₃ * d₄) : ℝ) / ((d₁ * d₂ * d₃ * d₄ : ℕ) : ℝ)) ≤ C * (N : ℝ) ^ η := by
  intro η hη
  set ε := η / 8 with hε
  have hε0 : 0 < ε := by positivity
  set K := 1 + 1 / ε with hK
  have hK0 : 0 < K := by positivity
  refine ⟨2 * K ^ 8, by positivity, fun N => le_trans (main_bound N) ?_⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine le_trans (le_of_eq (show H 0 ^ 7 * H (0 * 0) = 0 by simp [H])) (by positivity)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hpow : (1:ℝ) ≤ (N:ℝ) ^ ε := Real.one_le_rpow hN1 hε0.le
  have hlog : Real.log N ≤ (N:ℝ) ^ ε / ε := Real.log_le_rpow_div (Nat.cast_nonneg _) hε0
  have hL : 1 + Real.log N ≤ K * (N:ℝ) ^ ε := by
    rw [hK, add_mul, one_mul, div_mul_eq_mul_div, one_mul]; linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h1 : H N ≤ K * (N:ℝ) ^ ε := le_trans (H_le_log N) hL
  have h2 : H (N * N) ≤ 2 * (K * (N:ℝ) ^ ε) := by
    refine le_trans (H_le_log (N * N)) ?_
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have h7 : H N ^ 7 ≤ (K * (N:ℝ) ^ ε) ^ 7 := pow_le_pow_left₀ (H_nonneg N) h1 7
  have hpos : 0 ≤ (K * (N:ℝ) ^ ε) ^ 7 := by positivity
  have hN8 : ((N:ℝ) ^ ε) ^ (8:ℕ) = (N:ℝ) ^ η := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), hε]
    congr 1
    push_cast
    ring
  calc H N ^ 7 * H (N * N) ≤ (K * (N:ℝ) ^ ε) ^ 7 * (2 * (K * (N:ℝ) ^ ε)) :=
        mul_le_mul h7 h2 (H_nonneg _) hpos
    _ = 2 * K ^ 8 * ((N:ℝ) ^ ε) ^ (8:ℕ) := by ring
    _ = 2 * K ^ 8 * (N:ℝ) ^ η := by rw [hN8]

end OMA.S098GcdSum

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1.H2 :=
  OMA.S098GcdSum.final
