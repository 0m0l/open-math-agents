import OMAReductions.R_Erdos101_erdos_101_R16_H2_R1

-- Step Erdos101.erdos_101.R16.H2.R1.H1: double counting. With d(x) = #{b ∈ H | x ∈ adj b},
-- the total T = ∑ over (b₁, b₂) ∈ H × H of |adj b₁ ∩ adj b₂| equals ∑ₓ d(x)², and
-- ∑ₓ d(x) = ∑_b |adj b| ≥ α n · β n with n = |S|. Cauchy–Schwarz gives T ≥ α²β² n³. On the other
-- side each good pair contributes at most n, the diagonal at most n², and every other pair less
-- than ρ n, so T ≤ n·#good + n² + ρ n³. With ρ = α²β²/4 this leaves #good ≥ ρ n² once
-- n ≥ 2/(α²β²).
-- Credit: @58trgrgy2s-oss

namespace OMA.P_Erdos101_erdos_101_R16_H2_R1_H1

theorem supersat (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ {γ : Type} [DecidableEq γ] (S H : Finset γ), N ≤ S.card →
      H ⊆ S → β * (S.card : ℝ) ≤ (H.card : ℝ) → ∀ adj : γ → Finset γ,
        (∀ b ∈ H, adj b ⊆ S ∧ α * (S.card : ℝ) ≤ ((adj b).card : ℝ)) →
        ρ * (S.card : ℝ) ^ 2 ≤
          (((H ×ˢ H).filter (fun p : γ × γ =>
            p.1 ≠ p.2 ∧ ρ * (S.card : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ))).card : ℝ) := by
  refine ⟨α ^ 2 * β ^ 2 / 4, by positivity, ⌈2 / (α ^ 2 * β ^ 2)⌉₊ + 1, ?_⟩
  intro γ _ S H hN hHS hHcard adj hadj
  set ρ := α ^ 2 * β ^ 2 / 4 with hρ
  set n : ℝ := (S.card : ℝ) with hn
  set h : ℝ := (H.card : ℝ) with hh
  set G := (H ×ˢ H).filter (fun p : γ × γ =>
    p.1 ≠ p.2 ∧ ρ * n ≤ ((adj p.1 ∩ adj p.2).card : ℝ)) with hG
  have hnbig : 2 / (α ^ 2 * β ^ 2) ≤ n := by
    have h1 := Nat.le_ceil (2 / (α ^ 2 * β ^ 2))
    have h2 : ((⌈2 / (α ^ 2 * β ^ 2)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by rw [hn]; exact_mod_cast hN
    push_cast at h2
    linarith
  have hab : 0 < α ^ 2 * β ^ 2 := by positivity
  have hnpos : 0 < n := by
    have : 0 < 2 / (α ^ 2 * β ^ 2) := by positivity
    linarith
  have hhn : h ≤ n := by rw [hh, hn]; exact_mod_cast Finset.card_le_card hHS
  have hh0 : 0 ≤ h := by positivity
  -- indicator of `x ∈ adj b`
  let I : γ → γ → ℝ := fun b x => if x ∈ adj b then 1 else 0
  have hinter : ∀ b1 ∈ H, ∀ b2, ((adj b1 ∩ adj b2).card : ℝ) = ∑ x ∈ S, I b1 x * I b2 x := by
    intro b1 hb1 b2
    have he : adj b1 ∩ adj b2 = S.filter (fun x => x ∈ adj b1 ∧ x ∈ adj b2) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · intro hx; exact ⟨(hadj b1 hb1).1 hx.1, hx⟩
      · intro hx; exact hx.2
    rw [he, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [I]
    split_ifs <;> simp_all
  have hdeg : ∀ b ∈ H, ((adj b).card : ℝ) = ∑ x ∈ S, I b x := by
    intro b hb
    have he : adj b = S.filter (fun x => x ∈ adj b) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun hx => ⟨(hadj b hb).1 hx, hx⟩, fun hx => hx.2⟩
    rw [he, Finset.card_filter]
    push_cast
    rfl
  -- T = total pair intersection size
  set T := ∑ p ∈ H ×ˢ H, ((adj p.1 ∩ adj p.2).card : ℝ) with hT
  have hTsq : T = ∑ x ∈ S, (∑ b ∈ H, I b x) ^ 2 := by
    have e : T = ∑ b1 ∈ H, ∑ b2 ∈ H, ∑ x ∈ S, I b1 x * I b2 x := by
      rw [hT, Finset.sum_product]
      exact Finset.sum_congr rfl (fun b1 hb1 => Finset.sum_congr rfl (fun b2 _ => hinter b1 hb1 b2))
    rw [e]
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl (fun b1 _ => Finset.sum_comm), Finset.sum_comm]
  have hsumdeg : ∑ x ∈ S, ∑ b ∈ H, I b x = ∑ b ∈ H, ((adj b).card : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b hb => (hdeg b hb).symm)
  have hdeglow : α * n * h ≤ ∑ b ∈ H, ((adj b).card : ℝ) := by
    have := Finset.sum_le_sum (fun b hb => (hadj b hb).2)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith [this]
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun x => ∑ b ∈ H, I b x)
  rw [hsumdeg, ← hTsq, ← hn] at hcs
  -- lower bound on T
  have hαβ : α * β * n ^ 2 ≤ α * n * h := by
    calc α * β * n ^ 2 = (α * n) * (β * n) := by ring
      _ ≤ (α * n) * h := mul_le_mul_of_nonneg_left hHcard (by positivity)
      _ = α * n * h := by ring
  have hlow : α ^ 2 * β ^ 2 * n ^ 3 ≤ T := by
    have h1 : (α * β * n ^ 2) ^ 2 ≤ n * T := by
      have h0 : 0 ≤ α * β * n ^ 2 := by positivity
      calc (α * β * n ^ 2) ^ 2 ≤ (∑ b ∈ H, ((adj b).card : ℝ)) ^ 2 := by
            apply pow_le_pow_left₀ h0; linarith
        _ ≤ n * T := hcs
    have h2 : n * (α ^ 2 * β ^ 2 * n ^ 3) ≤ n * T := by nlinarith
    exact le_of_mul_le_mul_left h2 hnpos
  -- upper bound on T
  have hpt : ∀ p ∈ H ×ˢ H, ((adj p.1 ∩ adj p.2).card : ℝ) ≤
      n * (if p.1 ≠ p.2 ∧ ρ * n ≤ ((adj p.1 ∩ adj p.2).card : ℝ) then 1 else 0) +
      n * (if p.1 = p.2 then 1 else 0) + ρ * n := by
    intro p hp
    have hp1 : p.1 ∈ H := (Finset.mem_product.1 hp).1
    have hcn : ((adj p.1 ∩ adj p.2).card : ℝ) ≤ n := by
      rw [hn]
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans
        (Finset.card_le_card (hadj p.1 hp1).1)
    have hρn : 0 ≤ ρ * n := by positivity
    by_cases hg : p.1 ≠ p.2 ∧ ρ * n ≤ ((adj p.1 ∩ adj p.2).card : ℝ)
    · rw [if_pos hg]
      have : 0 ≤ n * (if p.1 = p.2 then (1 : ℝ) else 0) := by
        apply mul_nonneg hnpos.le; split_ifs <;> norm_num
      linarith
    · rw [if_neg hg]
      by_cases hd : p.1 = p.2
      · rw [if_pos hd]; linarith
      · rw [if_neg hd]
        have : ((adj p.1 ∩ adj p.2).card : ℝ) < ρ * n := by
          by_contra hc; exact hg ⟨hd, not_lt.1 hc⟩
        linarith
  have hup : T ≤ n * G.card + n * h + ρ * n * h ^ 2 := by
    have := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_product, nsmul_eq_mul] at this
    have e1 : ∑ p ∈ H ×ˢ H,
        (if p.1 ≠ p.2 ∧ ρ * n ≤ ((adj p.1 ∩ adj p.2).card : ℝ) then (1 : ℝ) else 0) =
        (G.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hdiag : (H ×ˢ H).filter (fun p : γ × γ => p.1 = p.2) = H.diag := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ h1⟩, h3⟩
    have e2 : ∑ p ∈ H ×ˢ H, (if p.1 = p.2 then (1 : ℝ) else 0) = h := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hdiag, Finset.diag_card, hh]
    rw [e1, e2] at this
    push_cast at this
    nlinarith [this]
  -- combine
  have hG0 : (0 : ℝ) ≤ G.card := by positivity
  have key : α ^ 2 * β ^ 2 * n ^ 3 ≤ n * G.card + n * n + ρ * n * n ^ 2 := by
    have a1 : n * h ≤ n * n := mul_le_mul_of_nonneg_left hhn hnpos.le
    have hsq : h ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hh0 hhn 2
    have a2 : ρ * n * h ^ 2 ≤ ρ * n * n ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have key2 : α ^ 2 * β ^ 2 * n ^ 2 ≤ G.card + n + ρ * n ^ 2 := by
    have : n * (α ^ 2 * β ^ 2 * n ^ 2) ≤ n * (G.card + n + ρ * n ^ 2) := by
      have e1 : n * (α ^ 2 * β ^ 2 * n ^ 2) = α ^ 2 * β ^ 2 * n ^ 3 := by ring
      have e2 : n * (G.card + n + ρ * n ^ 2) = n * G.card + n * n + ρ * n * n ^ 2 := by ring
      rw [e1, e2]; exact key
    exact le_of_mul_le_mul_left this hnpos
  have hn2 : 1 ≤ α ^ 2 * β ^ 2 / 2 * n := by
    have := mul_le_mul_of_nonneg_left hnbig (by positivity : 0 ≤ α ^ 2 * β ^ 2 / 2)
    rw [show α ^ 2 * β ^ 2 / 2 * (2 / (α ^ 2 * β ^ 2)) = 1 by field_simp] at this
    linarith
  have hn3 : n ≤ α ^ 2 * β ^ 2 / 2 * n ^ 2 := by
    have := mul_le_mul_of_nonneg_left hn2 hnpos.le
    calc n = n * 1 := by ring
      _ ≤ n * (α ^ 2 * β ^ 2 / 2 * n) := this
      _ = α ^ 2 * β ^ 2 / 2 * n ^ 2 := by ring
  rw [hρ] at key2 ⊢
  linarith

end OMA.P_Erdos101_erdos_101_R16_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R1.H1 := by
  intro α β hα hβ
  obtain ⟨ρ, hρ, N, hN⟩ := OMA.P_Erdos101_erdos_101_R16_H2_R1_H1.supersat α β hα hβ
  refine ⟨ρ, hρ, N, fun S H hS hHS hH adj hadj => ?_⟩
  classical
  convert hN S H hS hHS hH adj hadj
