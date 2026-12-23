import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R1

private lemma choose_sub_three_mul (n k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n) :
    (n - 3).choose (k - 3) * (n * (n - 1) * (n - 2)) =
      n.choose k * (k * (k - 1) * (k - 2)) := by
  have h1 := Nat.add_one_mul_choose_eq (n - 3) (k - 3)
  rw [show n - 3 + 1 = n - 2 by omega, show k - 3 + 1 = k - 2 by omega] at h1
  have h2 := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
  rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h2
  have h3 := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at h3
  calc
    (n - 3).choose (k - 3) * (n * (n - 1) * (n - 2))
        = n * (n - 1) * ((n - 2) * (n - 3).choose (k - 3)) := by ring
    _ = n * (n - 1) * ((n - 2).choose (k - 2) * (k - 2)) := by rw [h1]
    _ = n * ((n - 1) * (n - 2).choose (k - 2)) * (k - 2) := by ring
    _ = n * ((n - 1).choose (k - 1) * (k - 1)) * (k - 2) := by rw [h2]
    _ = (n * (n - 1).choose (k - 1)) * (k - 1) * (k - 2) := by ring
    _ = (n.choose k * k) * (k - 1) * (k - 2) := by rw [h3]
    _ = n.choose k * (k * (k - 1) * (k - 2)) := by ring

private lemma inner_ineq (n a : ℕ) (ha : 4 ≤ a) (han : a ≤ n) :
    n^2 * (a - 1) * (a - 2) ≤ (n - 1) * (n - 2) * a^2 := by
  obtain ⟨b, hb_eq⟩ : ∃ b : ℕ, a = b + 2 := ⟨a - 2, by omega⟩
  subst a
  obtain ⟨c, hc_eq⟩ : ∃ c : ℕ, n = c + 2 := ⟨n - 2, by omega⟩
  subst n
  have hbc : b ≤ c := by omega
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, c = b + d := ⟨c - b, by omega⟩
  subst c
  have hb1 : (b + 2) - 1 = b + 1 := by omega
  have hb2 : (b + 2) - 2 = b := by omega
  have hd1 : (b + d + 2) - 1 = b + d + 1 := by omega
  have hd2 : (b + d + 2) - 2 = b + d := by omega
  simp only [hb1, hb2, hd1, hd2]
  have hident : (b + d + 1) * (b + d) * (b + 2)^2 =
      (b + d + 2)^2 * (b + 1) * b +
        d * (3 * b^2 + 3 * b * d + 8 * b + 4 * d + 4) := by ring
  rw [hident]
  exact Nat.le_add_right _ _

private lemma core (m n f : ℕ) (hm : 2 ≤ m) (hn : 2 * m ≤ n)
    (hb : 8 * m^2 * f ≤ n^3) :
    f * ((2 * m) * (2 * m - 1) * (2 * m - 2)) ≤
      m * (n * (n - 1) * (n - 2)) := by
  have hinner := inner_ineq n (2 * m) (by omega) hn
  have h1 : (2 * m)^3 * f ≤ m * n^3 := by
    have h := Nat.mul_le_mul_left m hb
    have heq : m * (8 * m^2 * f) = (2 * m)^3 * f := by ring
    rwa [heq] at h
  have h2 : m * n^3 * ((2 * m) - 1) * ((2 * m) - 2) ≤
      m * n * (n - 1) * (n - 2) * (2 * m)^2 := by
    have h := Nat.mul_le_mul_left (m * n) hinner
    have hl : m * n * (n^2 * ((2 * m) - 1) * ((2 * m) - 2)) =
        m * n^3 * ((2 * m) - 1) * ((2 * m) - 2) := by ring
    have hr : m * n * ((n - 1) * (n - 2) * (2 * m)^2) =
        m * n * (n - 1) * (n - 2) * (2 * m)^2 := by ring
    rwa [hl, hr] at h
  have h3 : (2 * m)^3 * f * ((2 * m) - 1) * ((2 * m) - 2) ≤
      m * n^3 * ((2 * m) - 1) * ((2 * m) - 2) := by
    have h := Nat.mul_le_mul_right (((2 * m) - 1) * ((2 * m) - 2)) h1
    have hl : (2 * m)^3 * f * (((2 * m) - 1) * ((2 * m) - 2)) =
        (2 * m)^3 * f * ((2 * m) - 1) * ((2 * m) - 2) := by ring
    have hr : m * n^3 * (((2 * m) - 1) * ((2 * m) - 2)) =
        m * n^3 * ((2 * m) - 1) * ((2 * m) - 2) := by ring
    rwa [hl, hr] at h
  have h4 : (2 * m)^3 * f * ((2 * m) - 1) * ((2 * m) - 2) ≤
      m * n * (n - 1) * (n - 2) * (2 * m)^2 := h3.trans h2
  have h5 : (2 * m)^2 * (f * ((2 * m) * ((2 * m) - 1) * ((2 * m) - 2))) ≤
      (2 * m)^2 * (m * (n * (n - 1) * (n - 2))) := by
    have hl : (2 * m)^2 * (f * ((2 * m) * ((2 * m) - 1) * ((2 * m) - 2))) =
        (2 * m)^3 * f * ((2 * m) - 1) * ((2 * m) - 2) := by ring
    have hr : (2 * m)^2 * (m * (n * (n - 1) * (n - 2))) =
        m * n * (n - 1) * (n - 2) * (2 * m)^2 := by ring
    rw [hl, hr]
    exact h4
  exact Nat.le_of_mul_le_mul_left h5 (pow_pos (by omega : 0 < 2 * m) 2)

theorem OMA.solution :
    OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R1.H2 := by
  classical
  intro m S F hm hS hF hcount
  let P : Finset (Finset (ℤ × ℤ)) := S.powersetCard (2 * m)
  have hPcard : P.card = S.card.choose (2 * m) := by
    simpa [P] using Finset.card_powersetCard (2 * m) S
  have hPpos : 0 < P.card := by
    rw [hPcard]
    exact Nat.choose_pos hS
  have hPne : P.Nonempty := Finset.card_pos.mp hPpos
  have hfilter_card : ∀ e ∈ F,
      (P.filter fun T => e ⊆ T).card = (S.card - 3).choose (2 * m - 3) := by
    intro e he
    obtain ⟨heS, he3⟩ := Finset.mem_powersetCard.mp (hF he)
    have h := Finset.card_filter_powersetCard_subset e S (2 * m) heS (by omega)
    simpa [P, he3] using h
  have hswap :
      ∑ T ∈ P, (F.filter fun e => e ⊆ T).card
        = ∑ e ∈ F, (P.filter fun T => e ⊆ T).card := by
    calc
      ∑ T ∈ P, (F.filter fun e => e ⊆ T).card
          = ∑ T ∈ P, ∑ e ∈ F, if e ⊆ T then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro T hT
              exact Finset.card_filter (fun e => e ⊆ T) F
      _ = ∑ e ∈ F, ∑ T ∈ P, if e ⊆ T then 1 else 0 := by
              rw [Finset.sum_comm]
      _ = ∑ e ∈ F, (P.filter fun T => e ⊆ T).card := by
              apply Finset.sum_congr rfl
              intro e he
              exact (Finset.card_filter (fun T => e ⊆ T) P).symm
  have hdouble :
      ∑ T ∈ P, (F.filter fun e => e ⊆ T).card
        = F.card * (S.card - 3).choose (2 * m - 3) := by
    rw [hswap]
    calc
      ∑ e ∈ F, (P.filter fun T => e ⊆ T).card
          = ∑ e ∈ F, (S.card - 3).choose (2 * m - 3) :=
              Finset.sum_congr rfl hfilter_card
      _ = F.card * (S.card - 3).choose (2 * m - 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              simp
  have hmain_ineq :
      F.card * (S.card - 3).choose (2 * m - 3) ≤ m * S.card.choose (2 * m) := by
    have hid := choose_sub_three_mul S.card (2 * m) (by omega) hS
    have hcore := core m S.card F.card hm hS hcount
    have hDpos : 0 < S.card * (S.card - 1) * (S.card - 2) := by
      have h4 : 4 ≤ S.card := by omega
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hprod :
        (F.card * (S.card - 3).choose (2 * m - 3)) *
            (S.card * (S.card - 1) * (S.card - 2)) ≤
          (m * S.card.choose (2 * m)) *
            (S.card * (S.card - 1) * (S.card - 2)) := by
      calc
        (F.card * (S.card - 3).choose (2 * m - 3)) *
            (S.card * (S.card - 1) * (S.card - 2))
            = F.card * ((S.card - 3).choose (2 * m - 3) *
                (S.card * (S.card - 1) * (S.card - 2))) := by ring
        _ = F.card * (S.card.choose (2 * m) *
                ((2 * m) * (2 * m - 1) * (2 * m - 2))) := by rw [hid]
        _ = S.card.choose (2 * m) *
                (F.card * ((2 * m) * (2 * m - 1) * (2 * m - 2))) := by ring
        _ ≤ S.card.choose (2 * m) *
                (m * (S.card * (S.card - 1) * (S.card - 2))) :=
              Nat.mul_le_mul_left _ hcore
        _ = (m * S.card.choose (2 * m)) *
                (S.card * (S.card - 1) * (S.card - 2)) := by ring
    exact Nat.le_of_mul_le_mul_right hprod hDpos
  have hsum_le :
      ∑ T ∈ P, (F.filter fun e => e ⊆ T).card ≤ ∑ T ∈ P, m := by
    rw [hdouble]
    calc
      F.card * (S.card - 3).choose (2 * m - 3)
          ≤ m * S.card.choose (2 * m) := hmain_ineq
      _ = m * P.card := by rw [hPcard]
      _ = ∑ T ∈ P, m := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp [Nat.mul_comm]
  obtain ⟨T, hTP, hTle⟩ := Finset.exists_le_of_sum_le hPne hsum_le
  obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hTP
  exact ⟨T, hTS, hTcard, hTle⟩
