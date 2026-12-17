import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R40.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R40.H2.R2.H1.R1
-- Credit: @longvvy
-- H2 :=

open Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R40 (apFree_iff card_le_r)

private lemma mod_eq_imp_dvd_nat {m a b : ℕ} (hle : b ≤ a) (h : a % m = b % m) :
    m ∣ a - b := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hq : b / m ≤ a / m := Nat.div_le_div_right hle
  refine ⟨a / m - b / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private lemma dvd_sub_imp_mod_eq_nat {m a b : ℕ} (hle : b ≤ a) (h : m ∣ a - b) :
    a % m = b % m := by
  rcases h with ⟨k, hk⟩
  have ha : a = b + m * k := by omega
  rw [ha, Nat.add_mul_mod_self_left]

private lemma mod_eq_inj_lt {m a b : ℕ} (ha : a < m) (hb : b < m) (h : a % m = b % m) :
    a = b := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

private lemma odds_card_eq (m2 : ℕ) :
    ((Finset.range (2 * m2)).filter Odd).card = m2 := by
  have hbij : ((Finset.range (2 * m2)).filter Odd).card = (Finset.range m2).card := by
    refine Finset.card_bij (fun s _ => s / 2) ?_ ?_ ?_
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).1
      rw [Finset.mem_range] at hs' ⊢
      omega
    · intro s₁ hs₁ s₂ hs₂ hdiv
      have ho₁ := (Finset.mem_filter.mp hs₁).2
      have ho₂ := (Finset.mem_filter.mp hs₂).2
      rcases ho₁ with ⟨k₁, rfl⟩
      rcases ho₂ with ⟨k₂, rfl⟩
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, rfl⟩⟩, by omega⟩
  simpa using hbij

private lemma sum_S_eq {m m2 L : ℕ} (hm : m = 2 * m2) (hm_pos : 0 < m)
    {A : Finset ℕ} (hA : A ⊆ Finset.range m) :
    let Odds := (Finset.range m).filter Odd
    let Ω := Finset.range m ×ˢ Odds
    let S : ℕ × ℕ → Finset ℕ := fun p => (Finset.range L).filter (fun t => (p.1 + t * p.2) % m ∈ A)
    ∑ p ∈ Ω, (S p).card = L * m2 * A.card := by
  intro Odds Ω S
  have hOdds : Odds.card = m2 := by
    dsimp [Odds]
    rw [hm]
    exact odds_card_eq m2
  let LHS := (Ω ×ˢ Finset.range L).filter (fun z : (ℕ × ℕ) × ℕ => z.2 ∈ S z.1)
  have hLHS : ∑ p ∈ Ω, (S p).card = LHS.card := by
    dsimp [LHS]
    rw [Finset.card_filter]
    rw [Finset.sum_product (f := fun z : (ℕ × ℕ) × ℕ => if z.2 ∈ S z.1 then 1 else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext t
    exact ⟨fun ht => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, ht⟩, fun ht => (Finset.mem_filter.mp ht).2⟩
  let RHS := A ×ˢ (Finset.range L ×ˢ Odds)
  have hbij : LHS.card = RHS.card := by
    refine Finset.card_bij (fun z _ => ((z.1.1 + z.2 * z.1.2) % m, (z.2, z.1.2))) ?_ ?_ ?_
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzmem, hzS⟩
      rcases Finset.mem_product.mp hzmem with ⟨hpΩ, htL⟩
      rcases Finset.mem_product.mp hpΩ with ⟨_, hsO⟩
      have hyA : (z.1.1 + z.2 * z.1.2) % m ∈ A := (Finset.mem_filter.mp hzS).2
      exact Finset.mem_product.mpr ⟨hyA, Finset.mem_product.mpr ⟨htL, hsO⟩⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      rcases Finset.mem_filter.mp hz₁ with ⟨hzmem₁, _⟩
      rcases Finset.mem_filter.mp hz₂ with ⟨hzmem₂, _⟩
      have hx₁ : z₁.1.1 < m := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hzmem₁).1).1
      have hx₂ : z₂.1.1 < m := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hzmem₂).1).1
      have hmod : (z₁.1.1 + z₁.2 * z₁.1.2) % m = (z₂.1.1 + z₂.2 * z₂.1.2) % m := congrArg Prod.fst heq
      have ht_eq : z₁.2 = z₂.2 := congrArg (fun u => u.2.1) heq
      have hs_eq : z₁.1.2 = z₂.1.2 := congrArg (fun u => u.2.2) heq
      rw [ht_eq, hs_eq] at hmod
      have hx_eq : z₁.1.1 = z₂.1.1 := by
        rcases le_total z₂.1.1 z₁.1.1 with hle | hle
        · have hdvd : m ∣ z₁.1.1 - z₂.1.1 := by
            have h1 := mod_eq_imp_dvd_nat (by omega) hmod
            rwa [show z₁.1.1 + z₂.2 * z₂.1.2 - (z₂.1.1 + z₂.2 * z₂.1.2) = z₁.1.1 - z₂.1.1 by omega] at h1
          rcases hdvd with ⟨q, hq⟩
          rcases Nat.eq_zero_or_pos q with rfl | hq_pos
          · omega
          · have : m ≤ m * q := Nat.le_mul_of_pos_right m hq_pos
            omega
        · have hdvd : m ∣ z₂.1.1 - z₁.1.1 := by
            have h1 := mod_eq_imp_dvd_nat (by omega) hmod.symm
            rwa [show z₂.1.1 + z₂.2 * z₂.1.2 - (z₁.1.1 + z₂.2 * z₂.1.2) = z₂.1.1 - z₁.1.1 by omega] at h1
          rcases hdvd with ⟨q, hq⟩
          rcases Nat.eq_zero_or_pos q with rfl | hq_pos
          · omega
          · have : m ≤ m * q := Nat.le_mul_of_pos_right m hq_pos
            omega
      exact Prod.ext (Prod.ext hx_eq hs_eq) ht_eq
    · intro u hu
      rcases Finset.mem_product.mp hu with ⟨hyA, hts⟩
      rcases Finset.mem_product.mp hts with ⟨htL, hsO⟩
      have hy_lt : u.1 < m := Finset.mem_range.mp (hA hyA)
      let x := (m + u.1 - (u.2.1 * u.2.2) % m) % m
      have hx_lt : x < m := Nat.mod_lt _ hm_pos
      have hrem_lt : (u.2.1 * u.2.2) % m < m := Nat.mod_lt _ hm_pos
      have hsum_eq : (x + u.2.1 * u.2.2) % m = u.1 := by
        have h1 : m + u.1 - (u.2.1 * u.2.2) % m + u.2.1 * u.2.2 =
            m + u.1 + m * (u.2.1 * u.2.2 / m) := by
          have hdm := Nat.div_add_mod (u.2.1 * u.2.2) m
          omega
        calc (x + u.2.1 * u.2.2) % m
            = ((m + u.1 - (u.2.1 * u.2.2) % m) + u.2.1 * u.2.2) % m := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (m + u.1 + m * (u.2.1 * u.2.2 / m)) % m := by rw [h1]
          _ = (u.1 + m * (1 + u.2.1 * u.2.2 / m)) % m := by ring_nf
          _ = u.1 % m := by rw [Nat.add_mul_mod_self_left]
          _ = u.1 := Nat.mod_eq_of_lt hy_lt
      refine ⟨((x, u.2.2), u.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx_lt, hsO⟩, htL⟩, Finset.mem_filter.mpr ⟨htL, by simpa [hsum_eq] using hyA⟩⟩, ?_⟩
      exact Prod.ext hsum_eq rfl
  rw [hLHS, hbij]
  dsimp [RHS]
  rw [Finset.card_product, Finset.card_product, Finset.card_range, hOdds]
  ring

private lemma four_ap_of_gt_r {L : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range L) (hgt : r 4 L < S.card) :
    ∃ t d : ℕ, 0 < d ∧ ∀ i < 4, t + i * d ∈ S := by
  let S' := S.image (· + 1)
  have hS'_sub : S' ⊆ Finset.Icc 1 L := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxL : x < L := Finset.mem_range.mp (hS hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS'_card : S'.card = S.card :=
    Finset.card_image_of_injective S (fun _ _ h => by omega)
  have hnotfree : ¬ (S' : Set ℕ).IsAPOfLengthFree (4 : ℕ) := by
    intro hfree
    have hle := card_le_r hS'_sub hfree
    rw [hS'_card] at hle
    omega
  rw [apFree_iff (by decide : 1 < 4), not_not] at hnotfree
  rcases hnotfree with ⟨a', d, hd, hap⟩
  have ha0 : a' ∈ S' := by simpa using hap 0 (by decide)
  rcases Finset.mem_image.mp ha0 with ⟨t, _, ht⟩
  refine ⟨t, d, hd, fun i hi => ?_⟩
  have hiS' : t + 1 + i * d ∈ S' := by simpa [← ht] using hap i hi
  rcases Finset.mem_image.mp hiS' with ⟨u, hu, hu_eq⟩
  have hu_t : u = t + i * d := by omega
  rwa [← hu_t]

private lemma mod_eq_mul_cancel {m d s₁ s₂ : ℕ} (hd : 0 < d)
    (hmod : (d * s₁) % m = (d * s₂) % m) :
    s₁ % (m / Nat.gcd d m) = s₂ % (m / Nat.gcd d m) := by
  let g := Nat.gcd d m
  let q := m / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hd
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d m
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right d m
  have hm_eq : m = g * q := (Nat.mul_div_cancel' hg_dvd_m).symm
  have hd_eq : d = g * (d / g) := (Nat.mul_div_cancel' hg_dvd_d).symm
  have hcop : Nat.Coprime q (d / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  rcases le_total s₂ s₁ with hle | hle
  · have hm_dvd : m ∣ d * (s₁ - s₂) := by
      have h1 := mod_eq_imp_dvd_nat (Nat.mul_le_mul_left d hle) hmod
      rwa [← Nat.mul_sub_left_distrib] at h1
    have hq_dvd_mul : q ∣ (d / g) * (s₁ - s₂) := by
      rw [hm_eq, hd_eq, mul_assoc] at hm_dvd
      exact Nat.dvd_of_mul_dvd_mul_left hg_pos hm_dvd
    exact dvd_sub_imp_mod_eq_nat hle (hcop.dvd_of_dvd_mul_left hq_dvd_mul)
  · have hm_dvd : m ∣ d * (s₂ - s₁) := by
      have h1 := mod_eq_imp_dvd_nat (Nat.mul_le_mul_left d hle) hmod.symm
      rwa [← Nat.mul_sub_left_distrib] at h1
    have hq_dvd_mul : q ∣ (d / g) * (s₂ - s₁) := by
      rw [hm_eq, hd_eq, mul_assoc] at hm_dvd
      exact Nat.dvd_of_mul_dvd_mul_left hg_pos hm_dvd
    exact (dvd_sub_imp_mod_eq_nat hle (hcop.dvd_of_dvd_mul_left hq_dvd_mul)).symm

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1.H2 := by
  classical
  intro n K L A m hn hLm hA hKA hr
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hL_pos : 0 < L := by omega
  have hK_pos : 0 < K := by
    by_contra! hK0
    have : K = 0 := by omega
    rw [this, zero_mul] at hKA
    omega
  let m2 := 2 ^ (n - 1)
  have hm_eq : m = 2 * m2 := by
    dsimp [m, m2]
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hm2_pos : 0 < m2 := by dsimp [m2]; positivity
  let Odds := (Finset.range m).filter Odd
  let Ω := Finset.range m ×ˢ Odds
  have hOdds_card : Odds.card = m2 := by
    dsimp [Odds]
    rw [hm_eq]
    exact odds_card_eq m2
  have hΩ_card : Ω.card = m * m2 := by
    dsimp [Ω]
    rw [Finset.card_product, Finset.card_range, hOdds_card]
  let S : ℕ × ℕ → Finset ℕ := fun p => (Finset.range L).filter (fun t => (p.1 + t * p.2) % m ∈ A)
  have hS_sub : ∀ p, S p ⊆ Finset.range L := fun p => Finset.filter_subset _ _
  have hsum_S : ∑ p ∈ Ω, (S p).card = L * m2 * A.card := sum_S_eq hm_eq hm_pos hA
  let Good := Ω.filter (fun p => r 4 L < (S p).card)
  have hGood_le : m ^ 2 ≤ 4 * K * Good.card := by
    have hsplit : ∑ p ∈ Ω, (S p).card ≤ Good.card * L + Ω.card * r 4 L := by
      have h1 : ∑ p ∈ Ω, (S p).card =
          (∑ p ∈ Good, (S p).card) + (∑ p ∈ Ω.filter (fun p => ¬ r 4 L < (S p).card), (S p).card) := by
        simpa [Good] using (Finset.sum_filter_add_sum_filter_not Ω (fun p => r 4 L < (S p).card) (fun p => (S p).card)).symm
      have h2 : ∑ p ∈ Good, (S p).card ≤ Good.card * L := by
        calc ∑ p ∈ Good, (S p).card ≤ ∑ _p ∈ Good, L :=
              Finset.sum_le_sum fun p _ => (Finset.card_le_card (hS_sub p)).trans (by simp)
          _ = Good.card * L := by simp [Finset.sum_const, smul_eq_mul]
      have h3 : ∑ p ∈ Ω.filter (fun p => ¬ r 4 L < (S p).card), (S p).card ≤ Ω.card * r 4 L := by
        calc ∑ p ∈ Ω.filter (fun p => ¬ r 4 L < (S p).card), (S p).card
            ≤ ∑ _p ∈ Ω.filter (fun p => ¬ r 4 L < (S p).card), r 4 L :=
              Finset.sum_le_sum fun p hp => by have := (Finset.mem_filter.mp hp).2; omega
          _ = (Ω.filter (fun p => ¬ r 4 L < (S p).card)).card * r 4 L := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ Ω.card * r 4 L := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      omega
    have h2K : 2 * L * m2 * m ≤ 2 * K * (Good.card * L) + m * m2 * (2 * K * r 4 L) := by
      calc 2 * L * m2 * m ≤ 2 * L * m2 * (K * A.card) := Nat.mul_le_mul_left _ hKA
        _ = 2 * K * (L * m2 * A.card) := by ring
        _ = 2 * K * ∑ p ∈ Ω, (S p).card := by rw [hsum_S]
        _ ≤ 2 * K * (Good.card * L + Ω.card * r 4 L) := Nat.mul_le_mul_left _ hsplit
        _ = 2 * K * (Good.card * L) + m * m2 * (2 * K * r 4 L) := by rw [hΩ_card]; ring
    have h2K' : 2 * L * m2 * m ≤ 2 * K * Good.card * L + m * m2 * L := by
      have hle : m * m2 * (2 * K * r 4 L) ≤ m * m2 * L := Nat.mul_le_mul_left _ hr.le
      linarith
    have hL_mul : m * m2 * L ≤ (2 * K * Good.card) * L := by linarith
    have hm_m2 : m * m2 ≤ 2 * K * Good.card := Nat.le_of_mul_le_mul_right hL_mul hL_pos
    calc m ^ 2 = m * (2 * m2) := by rw [← hm_eq, sq]
      _ = 2 * (m * m2) := by ring
      _ ≤ 2 * (2 * K * Good.card) := Nat.mul_le_mul_left 2 hm_m2
      _ = 4 * K * Good.card := by ring
  let Target := (A ×ˢ A).filter (fun p => ∃ c ∈ A, ∃ d ∈ A,
    Nat.ModEq m (p.1 + c) (2 * p.2) ∧ Nat.ModEq m (p.2 + d) (2 * c))
  have hGood_Target : Good.card ≤ Target.card * L ^ 3 := by
    have hchoose : ∀ p : ℕ × ℕ, p ∈ Good → ∃ t d : ℕ, 0 < d ∧ ∀ i < 4, t + i * d ∈ S p := by
      intro p hp
      exact four_ap_of_gt_r (hS_sub p) (Finset.mem_filter.mp hp).2
    let pick : ℕ × ℕ → ℕ × ℕ := fun p =>
      if hp : p ∈ Good then (Classical.choose (hchoose p hp), Classical.choose (Classical.choose_spec (hchoose p hp)))
      else (0, 1)
    have hpick_spec : ∀ p ∈ Good, 0 < (pick p).2 ∧ ∀ i < 4, (pick p).1 + i * (pick p).2 ∈ S p := by
      intro p hp
      dsimp [pick]
      rw [dif_pos hp]
      exact Classical.choose_spec (Classical.choose_spec (hchoose p hp))
    let f : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ × ℕ) := fun p =>
      let t := (pick p).1
      let d := (pick p).2
      let a := (p.1 + t * p.2) % m
      let b := (p.1 + (t + d) * p.2) % m
      let q := m / Nat.gcd d m
      ((a, b), (t, d, p.2 / q))
    let Cod := Target ×ˢ (Finset.range L ×ˢ Finset.Icc 1 L ×ˢ Finset.range L)
    have hinj : Good.card ≤ Cod.card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro p hp
        dsimp only [f]
        have hps := hpick_spec p hp
        have hd_pos := hps.1
        have ht0 : (pick p).1 ∈ S p := by simpa using hps.2 0 (by decide)
        have ht1 : (pick p).1 + 1 * (pick p).2 ∈ S p := hps.2 1 (by decide)
        have ht2 : (pick p).1 + 2 * (pick p).2 ∈ S p := hps.2 2 (by decide)
        have ht3 : (pick p).1 + 3 * (pick p).2 ∈ S p := hps.2 3 (by decide)
        have ht0_L : (pick p).1 < L := Finset.mem_range.mp (hS_sub p ht0)
        have ht3_L : (pick p).1 + 3 * (pick p).2 < L := Finset.mem_range.mp (hS_sub p ht3)
        have hd_le_L : (pick p).2 ≤ L := by omega
        have haA : (p.1 + (pick p).1 * p.2) % m ∈ A := (Finset.mem_filter.mp ht0).2
        have hbA : (p.1 + ((pick p).1 + (pick p).2) * p.2) % m ∈ A := by
          simpa [one_mul] using (Finset.mem_filter.mp ht1).2
        have hcA : (p.1 + ((pick p).1 + 2 * (pick p).2) * p.2) % m ∈ A := (Finset.mem_filter.mp ht2).2
        have heA : (p.1 + ((pick p).1 + 3 * (pick p).2) * p.2) % m ∈ A := (Finset.mem_filter.mp ht3).2
        have hmod1 : Nat.ModEq m ((p.1 + (pick p).1 * p.2) % m + (p.1 + ((pick p).1 + 2 * (pick p).2) * p.2) % m)
            (2 * ((p.1 + ((pick p).1 + (pick p).2) * p.2) % m)) := by
          rw [Nat.ModEq]
          have hsum : (p.1 + (pick p).1 * p.2) + (p.1 + ((pick p).1 + 2 * (pick p).2) * p.2) =
              2 * (p.1 + ((pick p).1 + (pick p).2) * p.2) := by ring
          calc ((p.1 + (pick p).1 * p.2) % m + (p.1 + ((pick p).1 + 2 * (pick p).2) * p.2) % m) % m
              = ((p.1 + (pick p).1 * p.2) + (p.1 + ((pick p).1 + 2 * (pick p).2) * p.2)) % m := by rw [← Nat.add_mod]
            _ = (2 * (p.1 + ((pick p).1 + (pick p).2) * p.2)) % m := by rw [hsum]
            _ = (2 * ((p.1 + ((pick p).1 + (pick p).2) * p.2) % m)) % m := (Nat.mul_mod_mod 2 _ m).symm
        have hmod2 : Nat.ModEq m ((p.1 + ((pick p).1 + (pick p).2) * p.2) % m + (p.1 + ((pick p).1 + 3 * (pick p).2) * p.2) % m)
            (2 * ((p.1 + ((pick p).1 + 2 * (pick p).2) * p.2) % m)) := by
          rw [Nat.ModEq]
          have hsum : (p.1 + ((pick p).1 + (pick p).2) * p.2) + (p.1 + ((pick p).1 + 3 * (pick p).2) * p.2) =
              2 * (p.1 + ((pick p).1 + 2 * (pick p).2) * p.2) := by ring
          calc ((p.1 + ((pick p).1 + (pick p).2) * p.2) % m + (p.1 + ((pick p).1 + 3 * (pick p).2) * p.2) % m) % m
              = ((p.1 + ((pick p).1 + (pick p).2) * p.2) + (p.1 + ((pick p).1 + 3 * (pick p).2) * p.2)) % m := by rw [← Nat.add_mod]
            _ = (2 * (p.1 + ((pick p).1 + 2 * (pick p).2) * p.2)) % m := by rw [hsum]
            _ = (2 * ((p.1 + ((pick p).1 + 2 * (pick p).2) * p.2) % m)) % m := (Nat.mul_mod_mod 2 _ m).symm
        have hT : ((p.1 + (pick p).1 * p.2) % m, (p.1 + ((pick p).1 + (pick p).2) * p.2) % m) ∈ Target :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hbA⟩, ⟨_, hcA, _, heA, hmod1, hmod2⟩⟩
        have hs_lt : p.2 < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
        let g := Nat.gcd (pick p).2 m
        let q := m / g
        have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right _ _
        have hg_le_d : g ≤ (pick p).2 := Nat.gcd_le_left m hd_pos
        have hq_mul : q * g = m := Nat.div_mul_cancel hg_dvd_m
        have hj_lt_g : p.2 / q < g := Nat.div_lt_of_lt_mul (by linarith [hq_mul, hs_lt])
        have hj_lt_L : p.2 / q < L := lt_of_lt_of_le hj_lt_g (le_trans hg_le_d hd_le_L)
        exact Finset.mem_product.mpr ⟨hT, Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht0_L,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le_L⟩, Finset.mem_range.mpr hj_lt_L⟩⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only [f] at heq
        have ht_eq : (pick p₁).1 = (pick p₂).1 := congrArg (fun u => u.2.1) heq
        have hd_eq : (pick p₁).2 = (pick p₂).2 := congrArg (fun u => u.2.2.1) heq
        have ha_eq : (p₁.1 + (pick p₁).1 * p₁.2) % m = (p₂.1 + (pick p₂).1 * p₂.2) % m :=
          congrArg (fun u => u.1.1) heq
        have hb_eq : (p₁.1 + ((pick p₁).1 + (pick p₁).2) * p₁.2) % m =
            (p₂.1 + ((pick p₂).1 + (pick p₂).2) * p₂.2) % m :=
          congrArg (fun u => u.1.2) heq
        have hj_eq : p₁.2 / (m / Nat.gcd (pick p₁).2 m) = p₂.2 / (m / Nat.gcd (pick p₂).2 m) :=
          congrArg (fun u => u.2.2.2) heq
        rw [← ht_eq] at ha_eq
        rw [← ht_eq, ← hd_eq] at hb_eq
        rw [← hd_eq] at hj_eq
        let t := (pick p₁).1
        let d := (pick p₁).2
        have hd_pos : 0 < d := (hpick_spec p₁ hp₁).1
        have hds_mod : (d * p₁.2) % m = (d * p₂.2) % m := by
          have h1 : ((p₁.1 + t * p₁.2) % m + d * p₁.2) % m = (p₁.1 + (t + d) * p₁.2) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
          have h2 : ((p₂.1 + t * p₂.2) % m + d * p₂.2) % m = (p₂.1 + (t + d) * p₂.2) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
          have hsum_mod : ((p₁.1 + t * p₁.2) % m + d * p₁.2) % m =
              ((p₁.1 + t * p₁.2) % m + d * p₂.2) % m := by
            calc ((p₁.1 + t * p₁.2) % m + d * p₁.2) % m
                = (p₁.1 + (t + d) * p₁.2) % m := h1
              _ = (p₂.1 + (t + d) * p₂.2) % m := hb_eq
              _ = ((p₂.1 + t * p₂.2) % m + d * p₂.2) % m := h2.symm
              _ = ((p₁.1 + t * p₁.2) % m + d * p₂.2) % m := by rw [ha_eq]
          let r0 := (p₁.1 + t * p₁.2) % m
          rcases le_total p₂.2 p₁.2 with hle | hle
          · have hm_dvd : m ∣ d * p₁.2 - d * p₂.2 := by
              have h' := mod_eq_imp_dvd_nat (Nat.add_le_add_left (Nat.mul_le_mul_left d hle) r0) hsum_mod
              rwa [show r0 + d * p₁.2 - (r0 + d * p₂.2) = d * p₁.2 - d * p₂.2 by omega] at h'
            exact dvd_sub_imp_mod_eq_nat (Nat.mul_le_mul_left d hle) hm_dvd
          · have hm_dvd : m ∣ d * p₂.2 - d * p₁.2 := by
              have h' := mod_eq_imp_dvd_nat (Nat.add_le_add_left (Nat.mul_le_mul_left d hle) r0) hsum_mod.symm
              rwa [show r0 + d * p₂.2 - (r0 + d * p₁.2) = d * p₂.2 - d * p₁.2 by omega] at h'
            exact (dvd_sub_imp_mod_eq_nat (Nat.mul_le_mul_left d hle) hm_dvd).symm
        have hs_mod : p₁.2 % (m / Nat.gcd d m) = p₂.2 % (m / Nat.gcd d m) :=
          mod_eq_mul_cancel hd_pos hds_mod
        have hs_eq : p₁.2 = p₂.2 := by
          have h1 := Nat.div_add_mod p₁.2 (m / Nat.gcd d m)
          have h2 := Nat.div_add_mod p₂.2 (m / Nat.gcd d m)
          rw [hj_eq, hs_mod] at h1
          exact h1.symm.trans h2
        have hx₁ : p₁.1 < m := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
        have hx₂ : p₂.1 < m := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
        have hxa : (p₁.1 + t * p₂.2) % m = (p₂.1 + t * p₂.2) % m := by
          conv_lhs => rw [← hs_eq]
          exact ha_eq
        have hx_eq : p₁.1 = p₂.1 := by
          rcases le_total p₂.1 p₁.1 with hle | hle
          · have hm_dvd : m ∣ p₁.1 - p₂.1 := by
              have h' := mod_eq_imp_dvd_nat (by omega) hxa
              rwa [show p₁.1 + t * p₂.2 - (p₂.1 + t * p₂.2) = p₁.1 - p₂.1 by omega] at h'
            rcases hm_dvd with ⟨q, hq⟩
            rcases Nat.eq_zero_or_pos q with rfl | hq_pos
            · omega
            · have : m ≤ m * q := Nat.le_mul_of_pos_right m hq_pos
              omega
          · have hm_dvd : m ∣ p₂.1 - p₁.1 := by
              have h' := mod_eq_imp_dvd_nat (by omega) hxa.symm
              rwa [show p₂.1 + t * p₂.2 - (p₁.1 + t * p₂.2) = p₂.1 - p₁.1 by omega] at h'
            rcases hm_dvd with ⟨q, hq⟩
            rcases Nat.eq_zero_or_pos q with rfl | hq_pos
            · omega
            · have : m ≤ m * q := Nat.le_mul_of_pos_right m hq_pos
              omega
        exact Prod.ext hx_eq hs_eq
    refine hinj.trans ?_
    dsimp [Cod]
    simp only [Finset.card_product, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]
    have hL3 : L * (L * (L * L)) = L * L ^ 3 := by ring
    calc Target.card * (L * (L * L)) = Target.card * L ^ 3 := by ring
      _ ≤ Target.card * L ^ 3 := le_rfl
  calc m ^ 2 ≤ 4 * K * Good.card := hGood_le
    _ ≤ 4 * K * (Target.card * L ^ 3) := Nat.mul_le_mul_left _ hGood_Target
    _ = (4 * K * L ^ 3) * Target.card := by ring
