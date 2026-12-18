import OMAStatements.S_mo_370309
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_370309

namespace OMA.P_mo_370309

/-! ### Part 1 & 2 helpers: Combinatorics of `homBasisSet` and `truncMul` -/

private lemma sum_range_succ_eq (m : ℕ) :
    2 * ∑ d ∈ Finset.range m, (d + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma card_diag_slice (m d : ℕ) (hd : d < m) :
    (((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 + p.2 = d)).card = d + 1 := by
  rw [← Finset.card_range (d + 1)]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext h (by omega)
  · intro a ha
    simp only [Finset.mem_range] at ha
    refine ⟨(a, d - a), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega

private lemma card_homBasisSet (i j : ℕ) :
    (homBasisSet i j).card =
      (i + 1) * (i + 2) / 2 - (i - j) * (i - j + 1) / 2 := by
  have hdecomp : homBasisSet i j =
      (Finset.Ico (i - j) (i + 1)).biUnion
        (fun d => ((Finset.range (i + 1)) ×ˢ (Finset.range (i + 1))).filter
          (fun p => p.1 + p.2 = d)) := by
    ext ⟨a, b⟩
    simp only [homBasisSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt, hge⟩
      exact ⟨a + b, ⟨by omega, hlt⟩, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨d, ⟨hd1, hd2⟩, ⟨ha, hb⟩, heq⟩
      exact ⟨⟨ha, hb⟩, by omega, by omega⟩
  rw [hdecomp, Finset.card_biUnion]
  · have hsum : ∑ d ∈ Finset.Ico (i - j) (i + 1),
        (((Finset.range (i + 1)) ×ˢ (Finset.range (i + 1))).filter
          (fun p => p.1 + p.2 = d)).card =
        ∑ d ∈ Finset.Ico (i - j) (i + 1), (d + 1) := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ico] at hd
      exact card_diag_slice (i + 1) d hd.2
    rw [hsum]
    have hsplit : ∑ d ∈ Finset.range (i - j), (d + 1) + ∑ d ∈ Finset.Ico (i - j) (i + 1), (d + 1) =
        ∑ d ∈ Finset.range (i + 1), (d + 1) := by
      rw [← Finset.sum_union]
      · congr 1
        ext d
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro d hd1 hd2
        simp only [Finset.mem_range, Finset.mem_Ico] at hd1 hd2
        omega
    have h1 : 2 * ∑ d ∈ Finset.range (i + 1), (d + 1) = (i + 1) * (i + 2) := by
      simpa [Nat.add_assoc] using sum_range_succ_eq (i + 1)
    have h2 := sum_range_succ_eq (i - j)
    omega
  · intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)

private lemma truncMul_truncMonom {K : Type*} [Semiring K] (n p q : ℕ) (hpq : p + q < n)
    (f : ℕ → ℕ → K) (a b : ℕ) :
    truncMul n (truncMonom n p q) f a b =
      if a + b < n ∧ p ≤ a ∧ q ≤ b then f (a - p) (b - q) else 0 := by
  unfold truncMul truncMonom
  by_cases hlt : a + b < n
  · rw [if_pos hlt]
    by_cases hp : p ≤ a
    · rw [Finset.sum_eq_single p]
      · by_cases hq : q ≤ b
        · rw [Finset.sum_eq_single q]
          · simp [hlt, hp, hq, hpq]
          · intro y _ hyq
            simp [hyq]
          · intro hq'; exfalso; exact hq' (Finset.mem_range.mpr (by omega))
        · rw [if_neg (by omega)]
          apply Finset.sum_eq_zero
          intro y hy
          simp only [Finset.mem_range] at hy
          have hyq : y ≠ q := by omega
          simp [hyq]
      · intro x _ hxp
        apply Finset.sum_eq_zero
        intro y _
        simp [hxp]
      · intro hp'; exfalso; exact hp' (Finset.mem_range.mpr (by omega))
    · rw [if_neg (by omega)]
      apply Finset.sum_eq_zero
      intro x hx
      simp only [Finset.mem_range] at hx
      have hxp : x ≠ p := by omega
      apply Finset.sum_eq_zero
      intro y _
      simp [hxp]
  · simp [hlt]

private lemma part1_center (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    ((homBasisSet (n - 1) (n - 1)).card = n * (n + 1) / 2) ∧
    (∀ (a b a' b' : ℕ), a + b < n → a' + b' < n →
      ((∀ f : ℕ → ℕ → K, inTrunc n f → ∃ g : ℕ → ℕ → K, inTrunc n g ∧
          truncMul n (truncMonom n a b) f = truncMul n (truncMonom n a' b') g) ↔
        (a' ≤ a ∧ b' ≤ b))) := by
  refine ⟨?_, ?_⟩
  · rw [card_homBasisSet]
    have h1 : n - 1 + 1 = n := by omega
    have h2 : n - 1 + 2 = n + 1 := by omega
    have h3 : n - 1 - (n - 1) = 0 := by omega
    rw [h1, h2, h3]
    simp
  · intro a b a' b' hab hab'
    constructor
    · intro h
      have h1 : inTrunc n (truncOne (K := K) n) := by
        intro x y hxy
        unfold truncOne
        rw [if_neg (by omega)]
      rcases h (truncOne n) h1 with ⟨g, _, hg⟩
      have heval := congr_fun (congr_fun hg a) b
      rw [truncMul_truncMonom n a b hab, truncMul_truncMonom n a' b' hab'] at heval
      have hlhs : (if a + b < n ∧ a ≤ a ∧ b ≤ b then truncOne (K := K) n (a - a) (b - b) else 0) = 1 := by
        rw [if_pos ⟨hab, le_rfl, le_rfl⟩]
        simp [truncOne, show 0 < n by omega]
      rw [hlhs] at heval
      by_contra hnot
      have hcond : ¬(a + b < n ∧ a' ≤ a ∧ b' ≤ b) := fun hc => hnot hc.2
      rw [if_neg hcond] at heval
      exact one_ne_zero heval
    · rintro ⟨ha, hb⟩ f hf
      let g : ℕ → ℕ → K := fun x y =>
        if x + y < n ∧ a - a' ≤ x ∧ b - b' ≤ y then f (x - (a - a')) (y - (b - b')) else 0
      refine ⟨g, ?_, ?_⟩
      · intro x y hxy; dsimp [g]; rw [if_neg (by omega)]
      · funext x y
        rw [truncMul_truncMonom n a b hab, truncMul_truncMonom n a' b' hab']
        dsimp [g]
        by_cases h1 : x + y < n ∧ a ≤ x ∧ b ≤ y
        · rw [if_pos h1, if_pos ⟨h1.1, by omega, by omega⟩, if_pos ⟨by omega, by omega, by omega⟩]
          have hx : x - a' - (a - a') = x - a := by omega
          have hy : y - b' - (b - b') = y - b := by omega
          rw [hx, hy]
        · rw [if_neg h1]
          split_ifs with h2 h3
          · exfalso; exact h1 ⟨h2.1, by omega, by omega⟩
          · rfl
          · rfl

/-! ### Part 2: Cartan matrix `K_n = L_n U_n` and explicit inverse `K_n⁻¹` -/

private lemma two_mul_cartanC (n : ℕ) (i j : Fin n) :
    2 * cartanC n i j =
      ((i.val + 1 : ℤ) * (i.val + 2)) - ((i.val - j.val : ℕ) : ℤ) * (((i.val - j.val : ℕ) : ℤ) + 1) := by
  unfold cartanC
  have he1 : 2 * ((i.val + 1) * (i.val + 2) / 2) = (i.val + 1) * (i.val + 2) := by
    have := Nat.even_mul_succ_self (i.val + 1)
    rcases this with ⟨t, ht⟩
    have hmul : (i.val + 1) * (i.val + 2) = 2 * t := by
      have h2 : i.val + 2 = (i.val + 1) + 1 := by omega
      rw [h2, ht]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have he2 : 2 * ((i.val - j.val) * (i.val - j.val + 1) / 2) = (i.val - j.val) * (i.val - j.val + 1) := by
    have := Nat.even_mul_succ_self (i.val - j.val)
    rcases this with ⟨t, ht⟩
    have hmul : (i.val - j.val) * (i.val - j.val + 1) = 2 * t := by rw [ht]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have h1z : (2 : ℤ) * (((i.val + 1) * (i.val + 2) / 2 : ℕ) : ℤ) = (i.val + 1 : ℤ) * (i.val + 2) := by
    exact_mod_cast he1
  have h2z : (2 : ℤ) * (((i.val - j.val) * (i.val - j.val + 1) / 2 : ℕ) : ℤ) =
      ((i.val - j.val : ℕ) : ℤ) * (((i.val - j.val : ℕ) : ℤ) + 1) := by
    exact_mod_cast he2
  linarith

private lemma sum_desc_nat (i m : ℕ) (hm : m ≤ i) :
    2 * ∑ k ∈ Finset.range (m + 1), (i - k + 1) =
      (i + 1) * (i + 2) - (i - m) * (i - m + 1) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero]
    have : (i + 1) * (i + 2) = i * (i + 1) + 2 * (i + 1) := by ring
    omega
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    have h1 : (i - r) * (i - r + 1) = (i - (r + 1)) * (i - (r + 1) + 1) + 2 * (i - (r + 1) + 1) := by
      have hsub : i - r = i - (r + 1) + 1 := by omega
      rw [hsub]; ring
    have h2 : (i - r) * (i - r + 1) ≤ (i + 1) * (i + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

private lemma cartanC_eq_LU (n : ℕ) : cartanC n = lowerL n * upperU n := by
  ext i j
  rw [Matrix.mul_apply]
  let m := min i.val j.val
  have hsum : (∑ k : Fin n, lowerL n i k * upperU n k j) =
      ∑ k ∈ Finset.range (m + 1), ((i.val - k + 1 : ℕ) : ℤ) := by
    have hfilter : (∑ k : Fin n, lowerL n i k * upperU n k j) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≤ m), ((i.val - k.val + 1 : ℕ) : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val ≤ m)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬k.val ≤ m), lowerL n i k * upperU n k j = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_filter] at hk
        unfold lowerL upperU
        by_cases hki : k.val ≤ i.val
        · have hkj : ¬k.val ≤ j.val := by omega
          simp [hki, hkj]
        · simp [hki]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_filter] at hk
      have hki : k.val ≤ i.val := by omega
      have hkj : k.val ≤ j.val := by omega
      simp [lowerL, upperU, hki, hkj]
    rw [hfilter]
    refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro b hb
      simp only [Finset.mem_range] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro k _; rfl
  rw [hsum]
  have h2 := sum_desc_nat i.val m (by omega)
  have h2z : (2 : ℤ) * ∑ k ∈ Finset.range (m + 1), ((i.val - k + 1 : ℕ) : ℤ) =
      ((i.val + 1 : ℤ) * (i.val + 2)) - ((i.val - m : ℕ) : ℤ) * (((i.val - m : ℕ) : ℤ) + 1) := by
    have hle : (i.val - m) * (i.val - m + 1) ≤ (i.val + 1) * (i.val + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hcast : ((2 * ∑ k ∈ Finset.range (m + 1), (i.val - k + 1) : ℕ) : ℤ) =
        (((i.val + 1) * (i.val + 2) - (i.val - m) * (i.val - m + 1) : ℕ) : ℤ) :=
      congr_arg Nat.cast h2
    rw [Nat.cast_sub hle] at hcast
    push_cast at hcast ⊢
    linarith
  have hm_eq : i.val - m = i.val - j.val := by omega
  rw [hm_eq] at h2z
  have h2c := two_mul_cartanC n i j
  linarith

private lemma sum_fin_two {n : ℕ} (f : Fin n → ℤ) (a b : Fin n) (hab : a ≠ b)
    (h0 : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : Fin n, f k = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb]
  have hz : ∑ k ∈ (Finset.univ.erase a).erase b, f k = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    simp only [Finset.mem_erase] at hk
    exact h0 k hk.2.1 hk.1
  rw [hz, add_zero]

private lemma sum_fin_three {n : ℕ} (f : Fin n → ℤ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : ∀ k, k ≠ a → k ≠ b → k ≠ c → f k = 0) :
    ∑ k : Fin n, f k = f a + f b + f c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb]
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  rw [← Finset.add_sum_erase _ _ hc]
  have hz : ∑ k ∈ ((Finset.univ.erase a).erase b).erase c, f k = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    simp only [Finset.mem_erase] at hk
    exact h0 k hk.2.2.1 hk.2.1 hk.1
  rw [hz, add_zero, add_assoc]

private lemma sum_fin_four {n : ℕ} (f : Fin n → ℤ) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h0 : ∀ k, k ≠ a → k ≠ b → k ≠ c → k ≠ d → f k = 0) :
    ∑ k : Fin n, f k = f a + f b + f c + f d := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb]
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  rw [← Finset.add_sum_erase _ _ hc]
  have hd : d ∈ ((Finset.univ.erase a).erase b).erase c :=
    Finset.mem_erase.mpr ⟨hcd.symm,
      Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ d⟩⟩⟩
  rw [← Finset.add_sum_erase _ _ hd]
  have hz : ∑ k ∈ (((Finset.univ.erase a).erase b).erase c).erase d, f k = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    simp only [Finset.mem_erase] at hk
    exact h0 k hk.2.2.2.1 hk.2.2.1 hk.2.1 hk.1
  rw [hz, add_zero]
  ring

private lemma cartanC_mul_inv (n : ℕ) (hn : 1 ≤ n) : cartanC n * cartanCInv n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hn1 : n = 1
  · subst hn1
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi hj
    simp [cartanC, cartanCInv]
  · by_cases hlast : j.val + 1 = n
    · let k₀ : Fin n := ⟨j.val - 1, by omega⟩
      have hne : j ≠ k₀ := by intro h; have := congr_arg Fin.val h; dsimp [k₀] at this; omega
      rw [sum_fin_two _ j k₀ hne]
      · have hv1 : cartanCInv n j j = 1 := by simp [cartanCInv, hn1, hlast]
        have hv2 : cartanCInv n k₀ j = -1 := by
          unfold cartanCInv
          rw [if_neg hn1, if_pos hlast, if_neg (by dsimp [k₀]; omega), if_pos (by dsimp [k₀]; omega)]
        rw [hv1, hv2]
        have h1 := two_mul_cartanC n i j
        have h2 := two_mul_cartanC n i k₀
        rw [show k₀.val = j.val - 1 from rfl] at h2
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl]
          have hsub1 : i.val - i.val = 0 := by omega
          have hsub2 : i.val - (i.val - 1) = 1 := by omega
          rw [hsub1] at h1; rw [hsub2] at h2
          simp only [Nat.cast_zero, Nat.cast_one] at h1 h2
          linarith
        · rw [if_neg hij]
          have hsub1 : i.val - j.val = 0 := by omega
          have hsub2 : i.val - (j.val - 1) = 0 := by omega
          rw [hsub1] at h1; rw [hsub2] at h2
          simp only [Nat.cast_zero] at h1 h2
          linarith
      · intro k hkj hkk0
        have hvkj : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        have hvkk0 : k.val + 1 ≠ j.val := fun h => hkk0 (Fin.ext (by dsimp [k₀]; omega))
        unfold cartanCInv
        rw [if_neg hn1, if_pos hlast, if_neg hvkj, if_neg hvkk0, mul_zero]
    · by_cases hpen : j.val + 2 = n
      · by_cases hj0 : j.val = 0
        · let k₁ : Fin n := ⟨j.val + 1, by omega⟩
          have hne : j ≠ k₁ := by intro h; have := congr_arg Fin.val h; dsimp [k₁] at this; omega
          rw [sum_fin_two _ j k₁ hne]
          · have hv1 : cartanCInv n j j = 3 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_pos hpen, if_neg (by omega), if_pos rfl]
            have hv2 : cartanCInv n k₁ j = -2 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_pos hpen, if_neg (by dsimp [k₁]; omega),
                  if_neg (by dsimp [k₁]; omega), if_pos rfl]
            rw [hv1, hv2]
            have h1 := two_mul_cartanC n i j
            have h2 := two_mul_cartanC n i k₁
            rw [show k₁.val = j.val + 1 from rfl] at h2
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl]
              have hs1 : i.val - i.val = 0 := by omega
              have hs2 : i.val - (i.val + 1) = 0 := by omega
              rw [hs1] at h1; rw [hs2] at h2
              have hi0 : (i.val : ℤ) = 0 := by omega
              rw [hi0] at h1 h2; simp only [Nat.cast_zero] at h1 h2
              linarith
            · rw [if_neg hij]
              have hi1 : i.val = 1 := by omega
              have hs1 : i.val - j.val = 1 := by omega
              have hs2 : i.val - (j.val + 1) = 0 := by omega
              rw [hs1] at h1; rw [hs2] at h2
              have hi1z : (i.val : ℤ) = 1 := by omega
              rw [hi1z] at h1 h2; simp only [Nat.cast_zero, Nat.cast_one] at h1 h2
              linarith
          · intro k hkj hkk1
            have hvkj : k.val ≠ j.val := fun h => hkj (Fin.ext h)
            have hvkk1 : k.val ≠ j.val + 1 := fun h => hkk1 (Fin.ext (by dsimp [k₁]; omega))
            unfold cartanCInv
            rw [if_neg hn1, if_neg hlast, if_pos hpen, if_neg (by omega), if_neg hvkj, if_neg hvkk1, mul_zero]
        · let k₀ : Fin n := ⟨j.val - 1, by omega⟩
          let k₁ : Fin n := ⟨j.val + 1, by omega⟩
          have h1 : j ≠ k₀ := by intro h; have := congr_arg Fin.val h; dsimp [k₀] at this; omega
          have h2 : j ≠ k₁ := by intro h; have := congr_arg Fin.val h; dsimp [k₁] at this; omega
          have h3 : k₀ ≠ k₁ := by intro h; have := congr_arg Fin.val h; dsimp [k₀, k₁] at this; omega
          rw [sum_fin_three _ j k₀ k₁ h1 h2 h3]
          · have hvj : cartanCInv n j j = 3 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_pos hpen, if_neg (by omega), if_pos rfl]
            have hvk0 : cartanCInv n k₀ j = -1 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_pos hpen, if_pos (by dsimp [k₀]; omega)]
            have hvk1 : cartanCInv n k₁ j = -2 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_pos hpen, if_neg (by dsimp [k₁]; omega),
                  if_neg (by dsimp [k₁]; omega), if_pos rfl]
            rw [hvj, hvk0, hvk1]
            have hc1 := two_mul_cartanC n i j
            have hc0 := two_mul_cartanC n i k₀
            have hc2 := two_mul_cartanC n i k₁
            rw [show k₀.val = j.val - 1 from rfl] at hc0
            rw [show k₁.val = j.val + 1 from rfl] at hc2
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl]
              have hs1 : i.val - i.val = 0 := by omega
              have hs0 : i.val - (i.val - 1) = 1 := by omega
              have hs2 : i.val - (i.val + 1) = 0 := by omega
              rw [hs1] at hc1; rw [hs0] at hc0; rw [hs2] at hc2
              simp only [Nat.cast_zero, Nat.cast_one] at hc1 hc0 hc2
              linarith
            · rw [if_neg hij]
              by_cases hilt : i.val < j.val
              · have hs1 : i.val - j.val = 0 := by omega
                have hs0 : i.val - (j.val - 1) = 0 := by omega
                have hs2 : i.val - (j.val + 1) = 0 := by omega
                rw [hs1] at hc1; rw [hs0] at hc0; rw [hs2] at hc2
                simp only [Nat.cast_zero] at hc1 hc0 hc2
                linarith
              · have hi_eq : i.val = j.val + 1 := by omega
                have hs1 : i.val - j.val = 1 := by omega
                have hs0 : i.val - (j.val - 1) = 2 := by omega
                have hs2 : i.val - (j.val + 1) = 0 := by omega
                rw [hs1] at hc1; rw [hs0] at hc0; rw [hs2] at hc2
                simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hc1 hc0 hc2
                linarith
          · intro k hkj hkk0 hkk1
            have hvkj : k.val ≠ j.val := fun h => hkj (Fin.ext h)
            have hvkk0 : k.val + 1 ≠ j.val := fun h => hkk0 (Fin.ext (by dsimp [k₀]; omega))
            have hvkk1 : k.val ≠ j.val + 1 := fun h => hkk1 (Fin.ext (by dsimp [k₁]; omega))
            unfold cartanCInv
            rw [if_neg hn1, if_neg hlast, if_pos hpen, if_neg hvkk0, if_neg hvkj, if_neg hvkk1, mul_zero]
      · -- General case: j.val + 3 ≤ n
        by_cases hj0 : j.val = 0
        · let k₁ : Fin n := ⟨j.val + 1, by omega⟩
          let k₂ : Fin n := ⟨j.val + 2, by omega⟩
          have h1 : j ≠ k₁ := by intro h; have := congr_arg Fin.val h; dsimp [k₁] at this; omega
          have h2 : j ≠ k₂ := by intro h; have := congr_arg Fin.val h; dsimp [k₂] at this; omega
          have h3 : k₁ ≠ k₂ := by intro h; have := congr_arg Fin.val h; dsimp [k₁, k₂] at this; omega
          rw [sum_fin_three _ j k₁ k₂ h1 h2 h3]
          · have hvj : cartanCInv n j j = 3 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_neg hpen, if_neg (by omega), if_pos rfl]
            have hvk1 : cartanCInv n k₁ j = -3 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_neg hpen, if_neg (by dsimp [k₁]; omega),
                  if_neg (by dsimp [k₁]; omega), if_pos rfl]
            have hvk2 : cartanCInv n k₂ j = 1 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_neg hpen, if_neg (by dsimp [k₂]; omega),
                  if_neg (by dsimp [k₂]; omega), if_neg (by dsimp [k₂]; omega), if_pos rfl]
            rw [hvj, hvk1, hvk2]
            have hc0 := two_mul_cartanC n i j
            have hc1 := two_mul_cartanC n i k₁
            have hc2 := two_mul_cartanC n i k₂
            rw [show k₁.val = j.val + 1 from rfl] at hc1
            rw [show k₂.val = j.val + 2 from rfl] at hc2
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl]
              have hs0 : i.val - i.val = 0 := by omega
              have hs1 : i.val - (i.val + 1) = 0 := by omega
              have hs2 : i.val - (i.val + 2) = 0 := by omega
              rw [hs0] at hc0; rw [hs1] at hc1; rw [hs2] at hc2
              have hi0 : (i.val : ℤ) = 0 := by omega
              rw [hi0] at hc0 hc1 hc2; simp only [Nat.cast_zero] at hc0 hc1 hc2
              linarith
            · rw [if_neg hij]
              by_cases hi1 : i.val = 1
              · have hs0 : i.val - j.val = 1 := by omega
                have hs1 : i.val - (j.val + 1) = 0 := by omega
                have hs2 : i.val - (j.val + 2) = 0 := by omega
                rw [hs0] at hc0; rw [hs1] at hc1; rw [hs2] at hc2
                have hi1z : (i.val : ℤ) = 1 := by omega
                rw [hi1z] at hc0 hc1 hc2; simp only [Nat.cast_zero, Nat.cast_one] at hc0 hc1 hc2
                linarith
              · have hs0 : ((i.val - j.val : ℕ) : ℤ) = (i.val : ℤ) := by omega
                have hs1 : ((i.val - (j.val + 1) : ℕ) : ℤ) = (i.val : ℤ) - 1 := by omega
                have hs2 : ((i.val - (j.val + 2) : ℕ) : ℤ) = (i.val : ℤ) - 2 := by omega
                rw [hs0] at hc0; rw [hs1] at hc1; rw [hs2] at hc2
                nlinarith
          · intro k hkj hkk1 hkk2
            have hvkj : k.val ≠ j.val := fun h => hkj (Fin.ext h)
            have hvkk1 : k.val ≠ j.val + 1 := fun h => hkk1 (Fin.ext (by dsimp [k₁]; omega))
            have hvkk2 : k.val ≠ j.val + 2 := fun h => hkk2 (Fin.ext (by dsimp [k₂]; omega))
            unfold cartanCInv
            rw [if_neg hn1, if_neg hlast, if_neg hpen, if_neg (by omega), if_neg hvkj,
                if_neg hvkk1, if_neg hvkk2, mul_zero]
        · let k₀ : Fin n := ⟨j.val - 1, by omega⟩
          let k₁ : Fin n := ⟨j.val + 1, by omega⟩
          let k₂ : Fin n := ⟨j.val + 2, by omega⟩
          have h1 : j ≠ k₀ := by intro h; have := congr_arg Fin.val h; dsimp [k₀] at this; omega
          have h2 : j ≠ k₁ := by intro h; have := congr_arg Fin.val h; dsimp [k₁] at this; omega
          have h3 : j ≠ k₂ := by intro h; have := congr_arg Fin.val h; dsimp [k₂] at this; omega
          have h4 : k₀ ≠ k₁ := by intro h; have := congr_arg Fin.val h; dsimp [k₀, k₁] at this; omega
          have h5 : k₀ ≠ k₂ := by intro h; have := congr_arg Fin.val h; dsimp [k₀, k₂] at this; omega
          have h6 : k₁ ≠ k₂ := by intro h; have := congr_arg Fin.val h; dsimp [k₁, k₂] at this; omega
          rw [sum_fin_four _ j k₀ k₁ k₂ h1 h2 h3 h4 h5 h6]
          · have hvj : cartanCInv n j j = 3 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_neg hpen, if_neg (by omega), if_pos rfl]
            have hvk0 : cartanCInv n k₀ j = -1 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_neg hpen, if_pos (by dsimp [k₀]; omega)]
            have hvk1 : cartanCInv n k₁ j = -3 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_neg hpen, if_neg (by dsimp [k₁]; omega),
                  if_neg (by dsimp [k₁]; omega), if_pos rfl]
            have hvk2 : cartanCInv n k₂ j = 1 := by
              unfold cartanCInv
              rw [if_neg hn1, if_neg hlast, if_neg hpen, if_neg (by dsimp [k₂]; omega),
                  if_neg (by dsimp [k₂]; omega), if_neg (by dsimp [k₂]; omega), if_pos rfl]
            rw [hvj, hvk0, hvk1, hvk2]
            have hcj := two_mul_cartanC n i j
            have hc0 := two_mul_cartanC n i k₀
            have hc1 := two_mul_cartanC n i k₁
            have hc2 := two_mul_cartanC n i k₂
            rw [show k₀.val = j.val - 1 from rfl] at hc0
            rw [show k₁.val = j.val + 1 from rfl] at hc1
            rw [show k₂.val = j.val + 2 from rfl] at hc2
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl]
              have hsj : i.val - i.val = 0 := by omega
              have hs0 : i.val - (i.val - 1) = 1 := by omega
              have hs1 : i.val - (i.val + 1) = 0 := by omega
              have hs2 : i.val - (i.val + 2) = 0 := by omega
              rw [hsj] at hcj; rw [hs0] at hc0; rw [hs1] at hc1; rw [hs2] at hc2
              simp only [Nat.cast_zero, Nat.cast_one] at hcj hc0 hc1 hc2
              linarith
            · rw [if_neg hij]
              by_cases hilt : i.val < j.val
              · have hsj : i.val - j.val = 0 := by omega
                have hs0 : i.val - (j.val - 1) = 0 := by omega
                have hs1 : i.val - (j.val + 1) = 0 := by omega
                have hs2 : i.val - (j.val + 2) = 0 := by omega
                rw [hsj] at hcj; rw [hs0] at hc0; rw [hs1] at hc1; rw [hs2] at hc2
                simp only [Nat.cast_zero] at hcj hc0 hc1 hc2
                linarith
              · by_cases hi1 : i.val = j.val + 1
                · have hsj : i.val - j.val = 1 := by omega
                  have hs0 : i.val - (j.val - 1) = 2 := by omega
                  have hs1 : i.val - (j.val + 1) = 0 := by omega
                  have hs2 : i.val - (j.val + 2) = 0 := by omega
                  rw [hsj] at hcj; rw [hs0] at hc0; rw [hs1] at hc1; rw [hs2] at hc2
                  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hcj hc0 hc1 hc2
                  linarith
                · have hsj : ((i.val - j.val : ℕ) : ℤ) = (i.val : ℤ) - (j.val : ℤ) := by omega
                  have hs0 : ((i.val - (j.val - 1) : ℕ) : ℤ) = (i.val : ℤ) - (j.val : ℤ) + 1 := by omega
                  have hs1 : ((i.val - (j.val + 1) : ℕ) : ℤ) = (i.val : ℤ) - (j.val : ℤ) - 1 := by omega
                  have hs2 : ((i.val - (j.val + 2) : ℕ) : ℤ) = (i.val : ℤ) - (j.val : ℤ) - 2 := by omega
                  rw [hsj] at hcj; rw [hs0] at hc0; rw [hs1] at hc1; rw [hs2] at hc2
                  nlinarith
          · intro k hkj hkk0 hkk1 hkk2
            have hvkj : k.val ≠ j.val := fun h => hkj (Fin.ext h)
            have hvkk0 : k.val + 1 ≠ j.val := fun h => hkk0 (Fin.ext (by dsimp [k₀]; omega))
            have hvkk1 : k.val ≠ j.val + 1 := fun h => hkk1 (Fin.ext (by dsimp [k₁]; omega))
            have hvkk2 : k.val ≠ j.val + 2 := fun h => hkk2 (Fin.ext (by dsimp [k₂]; omega))
            unfold cartanCInv
            rw [if_neg hn1, if_neg hlast, if_neg hpen, if_neg hvkk0, if_neg hvkj,
                if_neg hvkk1, if_neg hvkk2, mul_zero]

private lemma part2_cartan (n : ℕ) (hn : 1 ≤ n) :
    (∀ i j : Fin n, ((homBasisSet i.val j.val).card : ℤ) = cartanC n i j) ∧
    cartanC n = lowerL n * upperU n ∧
    cartanC n * cartanCInv n = 1 := by
  refine ⟨?_, cartanC_eq_LU n, cartanC_mul_inv n hn⟩
  intro i j
  rw [card_homBasisSet]
  unfold cartanC
  have hle : (i.val - j.val) * (i.val - j.val + 1) / 2 ≤ (i.val + 1) * (i.val + 2) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  exact Nat.cast_sub hle

/-! ### Part 3: Quasi-heredity of `C_{A_{n+1}}` via `J_1 = C e_0 C` and `C_{A_{n+1}} / J_1 ≅ C_{A_n}` -/

private lemma truncMul_inHom {K : Type*} [Semiring K] {i j k : ℕ} {f g : ℕ → ℕ → K}
    (hf : inHom i j f) (hg : inHom j k g) :
    inHom i k (truncMul (i + 1) f g) := by
  refine ⟨?_, ?_⟩
  · intro a b hab; unfold truncMul; rw [if_neg (by omega)]
  · intro a b hab
    unfold truncMul
    split_ifs with hlt
    · apply Finset.sum_eq_zero; intro x hx
      apply Finset.sum_eq_zero; intro y hy
      simp only [Finset.mem_range] at hx hy
      by_cases h1 : x + y + j < i
      · rw [hf.2 x y h1, zero_mul]
      · have h2 : (a - x) + (b - y) + k < j := by omega
        rw [hg.2 (a - x) (b - y) h2, mul_zero]
    · rfl

private lemma truncMul_truncOne_right {K : Type*} [Semiring K] (m : ℕ) (f : ℕ → ℕ → K)
    (hf : inTrunc m f) (a b : ℕ) :
    truncMul m f (truncOne m) a b = f a b := by
  unfold truncMul truncOne
  by_cases hlt : a + b < m
  · rw [if_pos hlt]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [show 0 < m by omega]
      · intro y hy hyb
        simp only [Finset.mem_range] at hy
        rw [if_neg (by omega), mul_zero]
      · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
    · intro x hx hxa
      simp only [Finset.mem_range] at hx
      apply Finset.sum_eq_zero; intro y _
      rw [if_neg (by omega), mul_zero]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
  · rw [if_neg hlt, hf a b (by omega)]

private lemma truncMul_truncOne_left {K : Type*} [Semiring K] (m : ℕ) (f : ℕ → ℕ → K)
    (hf : inTrunc m f) (a b : ℕ) :
    truncMul m (truncOne m) f a b = f a b := by
  unfold truncMul truncOne
  by_cases hlt : a + b < m
  · rw [if_pos hlt]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp [show 0 < m by omega]
      · intro y _ hy0; rw [if_neg (by omega), zero_mul]
      · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
    · intro x _ hx0
      apply Finset.sum_eq_zero; intro y _
      rw [if_neg (by omega), zero_mul]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
  · rw [if_neg hlt, hf a b (by omega)]

private lemma endMul_inEndAlg {K : Type*} [Semiring K] {n : ℕ}
    {A B : Fin n → Fin n → ℕ → ℕ → K} (hA : inEndAlg n A) (hB : inEndAlg n B) :
    inEndAlg n (endMul n A B) := by
  intro i k
  refine ⟨?_, ?_⟩
  · intro a b hab
    unfold endMul
    apply Finset.sum_eq_zero; intro j _
    exact (truncMul_inHom (hA i j) (hB j k)).1 a b hab
  · intro a b hab
    unfold endMul
    apply Finset.sum_eq_zero; intro j _
    exact (truncMul_inHom (hA i j) (hB j k)).2 a b hab

private lemma part3_quasi_hereditary (K : Type) [Field K] (n : ℕ) (_hn : 1 ≤ n) :
    (∀ (A B : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inEndAlg (n + 1) A → inEndAlg (n + 1) B →
      inEndAlg (n + 1) (endMul (n + 1) A B)) ∧
    (∀ (A : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inEndAlg (n + 1) A →
      endMul (n + 1) (endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩)
        (endMul (n + 1) A (endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩)) =
      fun i j a b => A ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ 0 0 *
        endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩ i j a b) ∧
    (∀ (A : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inEndRad (n + 1) A →
      endMul (n + 1) (endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩)
        (endMul (n + 1) A (endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩)) = 0) ∧
    (∀ (J : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inHeredIdeal (n + 1) J ↔
      ∃ (v : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K),
        (∀ k, inProj (n + 1) 0 (v k)) ∧
        J = fun i j a b => v j i a b) ∧
    (∀ (v₁ v₂ : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K),
      (fun i j a b => v₁ j i a b) = (fun i j a b => v₂ j i a b) → v₁ = v₂) ∧
    (∀ (J : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inHeredIdeal (n + 1) J →
      endMul (n + 1) J (fun i j a b => ∑ k : Fin (n + 1), endIdem (n + 1) k i j a b) = J) ∧
    (∀ (J : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inHeredIdeal (n + 1) J →
      ∃ (A B : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K),
        (∀ m, inHeredIdeal (n + 1) (A m) ∧ inHeredIdeal (n + 1) (B m)) ∧
        J = fun i j a b =>
          ∑ m : Fin (n + 1),
            endMul (n + 1) (endMul (n + 1) (A m) (endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩))
              (B m) i j a b) ∧
    (∀ (A B : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inEndAlg (n + 1) A → inEndAlg (n + 1) B →
      inEndAlg n (quotProj n A) ∧
      quotProj n (endMul (n + 1) A B) = endMul n (quotProj n A) (quotProj n B)) ∧
    (∀ (B : Fin n → Fin n → ℕ → ℕ → K), inEndAlg n B → ∃ A, inEndAlg (n + 1) A ∧ quotProj n A = B) ∧
    (∀ (A : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inEndAlg (n + 1) A →
      (quotProj n A = 0 ↔ inHeredIdeal (n + 1) A)) := by
  let e0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have he0Ae0 : ∀ (A : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inEndAlg (n + 1) A →
      endMul (n + 1) (endIdem (n + 1) e0) (endMul (n + 1) A (endIdem (n + 1) e0)) =
      fun i j a b => A e0 e0 0 0 * endIdem (n + 1) e0 i j a b := by
    intro A hA
    funext i j a b
    unfold endMul
    by_cases hi : i = e0
    · subst hi
      rw [Finset.sum_eq_single e0]
      · have hid : endIdem (K := K) (n + 1) e0 e0 e0 = truncOne (e0.val + 1) := by
          funext x y; simp [endIdem]
        rw [hid, truncMul_truncOne_left]
        · rw [Finset.sum_eq_single e0]
          · by_cases hj : j = e0
            · subst hj
              rw [hid, truncMul_truncOne_right _ _ (hA e0 e0).1]
              unfold truncOne
              by_cases hab : a = 0 ∧ b = 0
              · rcases hab with ⟨rfl, rfl⟩; simp [e0]
              · rw [if_neg (by omega), mul_zero]
                exact (hA e0 e0).1 a b (by dsimp [e0]; omega)
            · have hid0 : endIdem (K := K) (n + 1) e0 e0 j = fun _ _ => 0 := by
                funext x y; simp [endIdem, hj]
              rw [hid0, mul_zero]
              unfold truncMul; split_ifs <;> simp
          · intro k _ hk
            have hid0 : endIdem (K := K) (n + 1) e0 k j = fun _ _ => 0 := by
              funext x y; simp [endIdem, hk]
            rw [hid0]
            unfold truncMul; split_ifs <;> simp
          · intro h; exfalso; exact h (Finset.mem_univ e0)
        · intro x y hxy
          apply Finset.sum_eq_zero; intro k _
          unfold truncMul; rw [if_neg (by omega)]
      · intro k _ hk
        have hid0 : endIdem (K := K) (n + 1) e0 e0 k = fun _ _ => 0 := by
          funext x y; simp [endIdem, hk]
        rw [hid0]
        unfold truncMul; split_ifs <;> simp
      · intro h; exfalso; exact h (Finset.mem_univ e0)
    · have hid0 : endIdem (K := K) (n + 1) e0 i j = fun _ _ => 0 := by
        funext x y; simp [endIdem, hi]
      rw [hid0, mul_zero]
      apply Finset.sum_eq_zero; intro k _
      have hidk : endIdem (K := K) (n + 1) e0 i k = fun _ _ => 0 := by
        funext x y; simp [endIdem, hi]
      rw [hidk]
      unfold truncMul; split_ifs <;> simp
  refine ⟨fun _ _ hA hB => endMul_inEndAlg hA hB, he0Ae0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rw [he0Ae0 A hA.1, hA.2 e0]
    funext i j a b; simp
  · intro J
    constructor
    · intro hJ
      refine ⟨fun k i a b => J i k a b, ?_, rfl⟩
      intro k i
      exact ⟨(hJ.1 i k).1, fun a b hab => hJ.2 i k a b (by omega)⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun i j => ⟨(hv j i).1, fun a b hab => (hv j i).2 a b (by omega)⟩,
        fun i j a b hab => (hv j i).2 a b (by omega)⟩
  · intro v₁ v₂ h
    funext k i a b
    exact congr_fun (congr_fun (congr_fun (congr_fun h i) k) a) b
  · intro J hJ
    funext i j a b
    unfold endMul
    rw [Finset.sum_eq_single j]
    · have h1 : (fun x y => ∑ k : Fin (n + 1), endIdem (K := K) (n + 1) k j j x y) = truncOne (K := K) (j.val + 1) := by
        funext x y
        rw [Finset.sum_eq_single j]
        · simp [endIdem]
        · intro k _ hk; simp [endIdem, hk.symm]
        · intro h; exfalso; exact h (Finset.mem_univ j)
      have h1' : truncMul (i.val + 1) (J i j) (fun x y => ∑ k : Fin (n + 1), endIdem (n + 1) k j j x y) a b =
          truncMul (i.val + 1) (J i j) (truncOne (i.val + 1)) a b := by
        rw [h1]
        unfold truncMul truncOne
        split_ifs with hlt
        · apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          simp
        · rfl
      rw [h1', truncMul_truncOne_right _ _ (hJ.1 i j).1]
    · intro k _ hkj
      unfold truncMul
      split_ifs
      · apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        have h0 : (∑ m : Fin (n + 1), endIdem (K := K) (n + 1) m k j (a - x) (b - y)) = 0 := by
          apply Finset.sum_eq_zero; intro m _
          unfold endIdem
          rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hkj rfl
        dsimp only; rw [h0, mul_zero]
      · rfl
    · intro h; exfalso; exact h (Finset.mem_univ j)
  · intro J hJ
    let A : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K :=
      fun m i j a b => if j = e0 then J i m a b else 0
    let B : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K :=
      fun m i j a b => if i = e0 ∧ j = m ∧ a = 0 ∧ b = 0 then 1 else 0
    refine ⟨A, B, ?_, ?_⟩
    · intro m
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro i j
        dsimp [A]; split_ifs with hj
        · exact ⟨(hJ.1 i m).1, fun a b hab => hJ.2 i m a b (by omega)⟩
        · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      · intro i j a b hab; dsimp [A]; split_ifs; exact hJ.2 i m a b hab; rfl
      · intro i j
        refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
        · dsimp [B]; rw [if_neg]; rintro ⟨_, _, rfl, rfl⟩; omega
        · dsimp [B]; rw [if_neg]; rintro ⟨rfl, _, _, _⟩; dsimp [e0] at hab; omega
      · intro i j a b hab; dsimp [B]; rw [if_neg]; rintro ⟨rfl, _, _, _⟩; dsimp [e0] at hab; omega
    · funext i j a b
      rw [Finset.sum_eq_single j]
      · unfold endMul
        rw [Finset.sum_eq_single e0]
        · have hA1 : A j i e0 = J i j := by funext x y; simp [A]
          have he1 : endIdem (K := K) (n + 1) e0 e0 e0 = truncOne (K := K) (e0.val + 1) := by funext x y; simp [endIdem]
          have hB1 : B j e0 j = truncOne (i.val + 1) := by
            funext x y; dsimp [B, truncOne]; simp
          have hinner : (fun x y => truncMul (i.val + 1) (A j i e0) (endIdem (n + 1) e0 e0 e0) x y) = J i j := by
            funext x y
            rw [hA1, he1]
            have : truncMul (i.val + 1) (J i j) (truncOne (e0.val + 1)) x y =
                truncMul (i.val + 1) (J i j) (truncOne (i.val + 1)) x y := by
              unfold truncMul truncOne; split_ifs <;> simp
            rw [this, truncMul_truncOne_right _ _ (hJ.1 i j).1]
          have hinner2 : (fun x y => ∑ k : Fin (n + 1), truncMul (i.val + 1) (A j i k) (endIdem (n + 1) e0 k e0) x y) = J i j := by
            funext x y
            rw [Finset.sum_eq_single e0]
            · exact congr_fun (congr_fun hinner x) y
            · intro k _ hk
              have : endIdem (K := K) (n + 1) e0 k e0 = fun _ _ => 0 := by
                funext u v; unfold endIdem; rw [if_neg (by intro h; exact hk h.1)]
              rw [this]; unfold truncMul; split_ifs <;> simp
            · intro h; exfalso; exact h (Finset.mem_univ e0)
          change J i j a b = truncMul (i.val + 1)
            (fun x y => ∑ k : Fin (n + 1), truncMul (i.val + 1) (A j i k) (endIdem (n + 1) e0 k e0) x y)
            (B j e0 j) a b
          rw [hinner2, hB1, truncMul_truncOne_right _ _ (hJ.1 i j).1]
        · intro k _ hk
          have : B j k j = fun _ _ => 0 := by
            funext u v; dsimp [B]; rw [if_neg (by intro h; exact hk h.1)]
          rw [this]; unfold truncMul; split_ifs <;> simp
        · intro h; exfalso; exact h (Finset.mem_univ e0)
      · intro m _ hmj
        unfold endMul
        apply Finset.sum_eq_zero; intro k _
        have : B m k j = fun _ _ => 0 := by
          funext u v; dsimp [B]; rw [if_neg (by intro h; exact hmj h.2.1.symm)]
        rw [this]; unfold truncMul; split_ifs <;> simp
      · intro h; exfalso; exact h (Finset.mem_univ j)
  · intro A B hA hB
    refine ⟨?_, ?_⟩
    · intro i j
      refine ⟨fun a b hab => by unfold quotProj; rw [if_neg (by omega)],
        fun a b hab => by
          unfold quotProj; split_ifs with hlt
          · exact (hA i.succ j.succ).2 a b (by simp only [Fin.val_succ]; omega)
          · rfl⟩
    · funext i k a b
      unfold quotProj endMul
      by_cases hlt : a + b < i.val + 1
      · rw [if_pos hlt]
        rw [Fin.sum_univ_succ]
        have h0 : truncMul (i.succ.val + 1) (A i.succ 0) (B 0 k.succ) a b = 0 := by
          unfold truncMul
          rw [if_pos (by simp only [Fin.val_succ]; omega)]
          apply Finset.sum_eq_zero; intro x hx
          apply Finset.sum_eq_zero; intro y hy
          simp only [Finset.mem_range] at hx hy
          rw [(hA i.succ 0).2 x y (by simp only [Fin.val_succ, Fin.val_zero]; omega), zero_mul]
        rw [h0, zero_add]
        apply Finset.sum_congr rfl; intro j _
        unfold truncMul
        rw [if_pos (by simp only [Fin.val_succ]; omega), if_pos hlt]
        apply Finset.sum_congr rfl; intro x hx
        apply Finset.sum_congr rfl; intro y hy
        simp only [Finset.mem_range] at hx hy
        dsimp only
        rw [if_pos (by omega)]
        by_cases h1 : x + y + j.val + 1 < i.val + 1
        · rw [(hA i.succ j.succ).2 x y (by simp only [Fin.val_succ]; omega), zero_mul, zero_mul]
        · rw [if_pos (by omega)]
      · rw [if_neg hlt]
        symm
        apply Finset.sum_eq_zero; intro j _
        unfold truncMul; rw [if_neg hlt]
  · intro B hB
    let A : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K := fun i j a b =>
      Fin.cases (fun _ _ => (0 : K)) (fun i' => Fin.cases (fun _ _ => (0 : K)) (fun j' => B i' j') j) i a b
    refine ⟨A, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
      · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      · dsimp [A]
        refine ⟨fun a b hab => (hB i' j').1 a b (by have := Fin.val_succ i'; omega),
          fun a b hab => (hB i' j').2 a b (by have := Fin.val_succ i'; have := Fin.val_succ j'; omega)⟩
    · funext i j a b
      unfold quotProj; dsimp [A]
      by_cases hlt : a + b < i.val + 1
      · rw [if_pos hlt]
      · rw [if_neg hlt, (hB i j).1 a b (by omega)]
  · intro A hA
    constructor
    · intro hq
      refine ⟨hA, fun i j a b hab => ?_⟩
      refine Fin.cases (fun hab' => by simp only [Fin.val_zero] at hab'; omega) (fun i' hab' => ?_) i hab
      refine Fin.cases ((hA i'.succ 0).2 a b (by simp only [Fin.val_succ, Fin.val_zero] at hab' ⊢; omega))
        (fun j' => ?_) j
      have hev := congr_fun (congr_fun (congr_fun (congr_fun hq i') j') a) b
      unfold quotProj at hev
      simp only [Fin.val_succ] at hab'
      rw [if_pos hab'] at hev
      exact hev
    · intro hH
      funext i j a b
      unfold quotProj
      split_ifs with hlt
      · exact hH.2 i.succ j.succ a b (by simp only [Fin.val_succ]; omega)
      · rfl

/-! ### Part 4: Positive path-length grading, exact linear minimal projective resolutions & global dimension -/

private lemma inEndDeg_endMul {K : Type*} [Semiring K] {n d₁ d₂ : ℕ}
    {A B : Fin n → Fin n → ℕ → ℕ → K}
    (hA : inEndDeg n d₁ A) (hB : inEndDeg n d₂ B) :
    inEndDeg n (d₁ + d₂) (endMul n A B) := by
  refine ⟨endMul_inEndAlg hA.1 hB.1, fun i k a b hne => ?_⟩
  by_contra hbad
  apply hne
  unfold endMul
  apply Finset.sum_eq_zero; intro j _
  unfold truncMul
  split_ifs with hlt
  · apply Finset.sum_eq_zero; intro x hx
    apply Finset.sum_eq_zero; intro y hy
    simp only [Finset.mem_range] at hx hy
    by_cases h1 : A i j x y = 0
    · rw [h1, zero_mul]
    · by_cases h2 : B j k (a - x) (b - y) = 0
      · rw [h2, mul_zero]
      · exfalso
        have hd1 := hA.2 i j x y h1
        have hd2 := hB.2 j k (a - x) (b - y) h2
        omega
  · rfl

private lemma projAct_inProj {K : Type*} [Semiring K] {n r : ℕ}
    {A : Fin n → Fin n → ℕ → ℕ → K} {v : Fin n → ℕ → ℕ → K}
    (hA : inEndAlg n A) (hv : inProj n r v) :
    inProj n r (projAct n A v) := by
  intro i
  refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
  · unfold projAct; apply Finset.sum_eq_zero; intro k _
    exact (truncMul_inHom (hA i k) (hv k)).1 a b hab
  · unfold projAct; apply Finset.sum_eq_zero; intro k _
    exact (truncMul_inHom (hA i k) (hv k)).2 a b hab

private lemma truncMul_mulX {K : Type*} [Semiring K] {i k : ℕ} {f g : ℕ → ℕ → K}
    (hf : inHom i k f) (a b : ℕ) :
    truncMul (i + 1) f (mulX (k + 1) g) a b = mulX (i + 1) (truncMul (i + 1) f g) a b := by
  unfold truncMul mulX
  dsimp only
  by_cases hlt : a + b < i + 1
  · by_cases ha : 0 < a
    · rw [if_pos hlt, if_pos ⟨hlt, ha⟩, if_pos (by omega)]
      have hsplit : ∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1),
            f x y * (if a - x + (b - y) < k + 1 ∧ 0 < a - x then g (a - x - 1) (b - y) else 0) =
          ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range (b + 1),
            f x y * (if a - x + (b - y) < k + 1 ∧ 0 < a - x then g (a - x - 1) (b - y) else 0) := by
        rw [Finset.sum_range_succ]
        have hlast : ∑ y ∈ Finset.range (b + 1),
            f a y * (if a - a + (b - y) < k + 1 ∧ 0 < a - a then g (a - a - 1) (b - y) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro y _; simp
        rw [hlast, add_zero]
      rw [hsplit]
      have hsub : a - 1 + 1 = a := by omega
      rw [hsub]
      apply Finset.sum_congr rfl; intro x hx
      apply Finset.sum_congr rfl; intro y hy
      simp only [Finset.mem_range] at hx hy
      by_cases hfk : x + y + k < i
      · rw [hf.2 x y hfk, zero_mul, zero_mul]
      · rw [if_pos ⟨by omega, by omega⟩]
        have heq : a - x - 1 = a - 1 - x := by omega
        rw [heq]
    · rw [if_pos hlt, if_neg (by omega)]
      apply Finset.sum_eq_zero; intro x hx
      apply Finset.sum_eq_zero; intro y _
      simp only [Finset.mem_range] at hx
      rw [if_neg (by omega), mul_zero]
  · rw [if_neg hlt, if_neg (by omega)]

private lemma truncMul_mulY {K : Type*} [Semiring K] {i k : ℕ} {f g : ℕ → ℕ → K}
    (hf : inHom i k f) (a b : ℕ) :
    truncMul (i + 1) f (mulY (k + 1) g) a b = mulY (i + 1) (truncMul (i + 1) f g) a b := by
  unfold truncMul mulY
  dsimp only
  by_cases hlt : a + b < i + 1
  · by_cases hb : 0 < b
    · rw [if_pos hlt, if_pos ⟨hlt, hb⟩, if_pos (by omega)]
      have hsub : b - 1 + 1 = b := by omega
      rw [hsub]
      apply Finset.sum_congr rfl; intro x hx
      rw [Finset.sum_range_succ]
      have hlast : f x b * (if a - x + (b - b) < k + 1 ∧ 0 < b - b then g (a - x) (b - b - 1) else 0) = 0 := by
        simp
      rw [hlast, add_zero]
      apply Finset.sum_congr rfl; intro y hy
      simp only [Finset.mem_range] at hx hy
      by_cases hfk : x + y + k < i
      · rw [hf.2 x y hfk, zero_mul, zero_mul]
      · rw [if_pos ⟨by omega, by omega⟩]
        have heq : b - y - 1 = b - 1 - y := by omega
        rw [heq]
    · rw [if_pos hlt, if_neg (by omega)]
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro y hy
      simp only [Finset.mem_range] at hy
      rw [if_neg (by omega), mul_zero]
  · rw [if_neg hlt, if_neg (by omega)]

private lemma projAct_d1 {K : Type*} [Semiring K] {n : ℕ}
    {A : Fin n → Fin n → ℕ → ℕ → K} (hA : inEndAlg n A)
    (u v₁ v₂ : Fin n → ℕ → ℕ → K) :
    projAct n A (fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b) =
    fun i a b => projAct n A u i a b + mulX (i.val + 1) (projAct n A v₁ i) a b +
      mulY (i.val + 1) (projAct n A v₂ i) a b := by
  funext i a b
  unfold projAct
  have hterm : ∀ k : Fin n,
      truncMul (i.val + 1) (A i k)
        (fun x y => u k x y + mulX (k.val + 1) (v₁ k) x y + mulY (k.val + 1) (v₂ k) x y) a b =
      truncMul (i.val + 1) (A i k) (u k) a b +
      mulX (i.val + 1) (truncMul (i.val + 1) (A i k) (v₁ k)) a b +
      mulY (i.val + 1) (truncMul (i.val + 1) (A i k) (v₂ k)) a b := by
    intro k
    rw [← truncMul_mulX (hA i k), ← truncMul_mulY (hA i k)]
    unfold truncMul
    split_ifs with hlt
    · simp only [mul_add, Finset.sum_add_distrib]
    · simp
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · congr 1
    unfold mulX
    split_ifs <;> simp
  · unfold mulY
    split_ifs <;> simp

private lemma mulX_mulY_comm {K : Type*} [Zero K] (m : ℕ) (f : ℕ → ℕ → K) (a b : ℕ) :
    mulX m (mulY m f) a b = mulY m (mulX m f) a b := by
  unfold mulX mulY
  dsimp only
  split_ifs <;> first | rfl | omega

private lemma inProj_mulX {K : Type*} [Zero K] {n r : ℕ} {v : Fin n → ℕ → ℕ → K}
    (hv : inProj n (r + 1) v) :
    inProjRad n r (fun i a b => mulX (i.val + 1) (v i) a b) := by
  refine ⟨fun i => ⟨fun a b hab => by dsimp only; unfold mulX; rw [if_neg (by omega)],
    fun a b hab => by
      dsimp only; unfold mulX; split_ifs with h
      · exact (hv i).2 (a - 1) b (by omega)
      · rfl⟩,
    fun i _ => by unfold mulX; simp⟩

private lemma inProj_mulY {K : Type*} [Zero K] {n r : ℕ} {v : Fin n → ℕ → ℕ → K}
    (hv : inProj n (r + 1) v) :
    inProjRad n r (fun i a b => mulY (i.val + 1) (v i) a b) := by
  refine ⟨fun i => ⟨fun a b hab => by dsimp only; unfold mulY; rw [if_neg (by omega)],
    fun a b hab => by
      dsimp only; unfold mulY; split_ifs with h
      · exact (hv i).2 a (b - 1) (by omega)
      · rfl⟩,
    fun i _ => by unfold mulY; simp⟩

private lemma inProj_shift_up {K : Type*} [Zero K] {n r : ℕ} {v : Fin n → ℕ → ℕ → K}
    (hv : inProj n r v) :
    inProjRad n (r + 1) v := by
  refine ⟨fun i => ⟨(hv i).1, fun a b hab => (hv i).2 a b (by omega)⟩,
    fun i hi => (hv i).2 0 0 (by omega)⟩

private lemma inProjDeg_mulX {K : Type*} [Zero K] {n r d : ℕ} {v : Fin n → ℕ → ℕ → K}
    (hv : inProjDeg n (r + 1) d v) :
    inProjDeg n r (d + 1) (fun i a b => mulX (i.val + 1) (v i) a b) := by
  refine ⟨(inProj_mulX hv.1).1, fun i a b hne => ?_⟩
  dsimp only at hne; unfold mulX at hne
  split_ifs at hne with h
  · have := hv.2 i (a - 1) b hne; omega
  · exact absurd rfl hne

private lemma inProjDeg_mulY {K : Type*} [Zero K] {n r d : ℕ} {v : Fin n → ℕ → ℕ → K}
    (hv : inProjDeg n (r + 1) d v) :
    inProjDeg n r (d + 1) (fun i a b => mulY (i.val + 1) (v i) a b) := by
  refine ⟨(inProj_mulY hv.1).1, fun i a b hne => ?_⟩
  dsimp only at hne; unfold mulY at hne
  split_ifs at hne with h
  · have := hv.2 i a (b - 1) hne; omega
  · exact absurd rfl hne

private lemma inProjDeg_shift_up {K : Type*} [Zero K] {n r d : ℕ} {v : Fin n → ℕ → ℕ → K}
    (hv : inProjDeg n r d v) :
    inProjDeg n (r + 1) (d + 1) v :=
  ⟨(inProj_shift_up hv.1).1, fun i a b hne => by have := hv.2 i a b hne; omega⟩

private lemma inProj_nonzero {K : Type*} [Field K] (n r : ℕ) (hr : r < n) :
    ∃ (u : Fin n → ℕ → ℕ → K), inProj n r u ∧ u ≠ 0 := by
  let u : Fin n → ℕ → ℕ → K := fun i a b =>
    if i.val = r ∧ a = 0 ∧ b = 0 then 1 else 0
  refine ⟨u, ?_, ?_⟩
  · intro i
    refine ⟨fun a b hab => by dsimp [u]; rw [if_neg]; rintro ⟨_, rfl, rfl⟩; omega,
      fun a b hab => by dsimp [u]; rw [if_neg]; rintro ⟨h1, rfl, rfl⟩; omega⟩
  · intro h
    have hev := congr_fun (congr_fun (congr_fun h ⟨r, hr⟩) 0) 0
    dsimp [u] at hev
    rw [if_pos ⟨rfl, rfl, rfl⟩] at hev
    exact one_ne_zero hev

private lemma d1_surj_rad {K : Type*} [Field K] {n : ℕ} (r : ℕ)
    {w : Fin n → ℕ → ℕ → K} (hw : inProjRad n r w) :
    ∃ (u v₁ v₂ : Fin n → ℕ → ℕ → K),
      (1 ≤ r → inProj n (r - 1) u) ∧ (r = 0 → u = 0) ∧
      inProj n (r + 1) v₁ ∧ inProj n (r + 1) v₂ ∧
      w = fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b := by
  let u : Fin n → ℕ → ℕ → K := fun i a b =>
    if 1 ≤ r ∧ i.val < r ∧ a = 0 ∧ b = 0 then w i 0 0 else 0
  let v₁ : Fin n → ℕ → ℕ → K := fun i a b =>
    if a + b + 1 < i.val + 1 then w i (a + 1) b else 0
  let v₂ : Fin n → ℕ → ℕ → K := fun i a b =>
    if a = 0 ∧ b + 1 < i.val + 1 then w i 0 (b + 1) else 0
  refine ⟨u, v₁, v₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro hr i
    refine ⟨fun a b hab => by dsimp [u]; rw [if_neg]; rintro ⟨_, _, rfl, rfl⟩; omega,
      fun a b hab => by dsimp [u]; rw [if_neg]; rintro ⟨_, hlt, rfl, rfl⟩; omega⟩
  · intro hr; funext i a b; dsimp [u]; rw [if_neg (by omega)]
  · intro i
    refine ⟨fun a b hab => by dsimp [v₁]; rw [if_neg (by omega)],
      fun a b hab => by
        dsimp [v₁]; split_ifs with h
        · exact (hw.1 i).2 (a + 1) b (by omega)
        · rfl⟩
  · intro i
    refine ⟨fun a b hab => by dsimp [v₂]; rw [if_neg (by omega)],
      fun a b hab => by
        dsimp [v₂]; split_ifs with h
        · exact (hw.1 i).2 0 (b + 1) (by omega)
        · rfl⟩
  · funext i a b
    unfold mulX mulY
    dsimp only [u, v₁, v₂]
    by_cases hlt : a + b < i.val + 1
    · by_cases ha : 0 < a
      · rw [if_neg (by omega), zero_add, if_pos ⟨hlt, ha⟩, if_pos (by omega)]
        have ha1 : a - 1 + 1 = a := by omega
        rw [ha1]
        have hv20 : (if a + b < i.val + 1 ∧ 0 < b then
            if a = 0 ∧ b - 1 + 1 < i.val + 1 then w i 0 (b - 1 + 1) else 0 else 0) = 0 := by
          split_ifs <;> first | rfl | omega
        rw [hv20, add_zero]
      · have ha0 : a = 0 := by omega
        subst ha0
        have hx0 : (if 0 + b < i.val + 1 ∧ 0 < 0 then
            if 0 - 1 + b + 1 < i.val + 1 then w i (0 - 1 + 1) b else 0 else 0) = 0 := by simp
        rw [hx0, add_zero]
        by_cases hb : 0 < b
        · rw [if_neg (by omega), zero_add, if_pos ⟨hlt, hb⟩, if_pos ⟨rfl, by omega⟩]
          have hb1 : b - 1 + 1 = b := by omega
          rw [hb1]
        · have hb0 : b = 0 := by omega
          subst hb0
          have hy0 : (if 0 + 0 < i.val + 1 ∧ 0 < 0 then
              if 0 = 0 ∧ 0 - 1 + 1 < i.val + 1 then w i 0 (0 - 1 + 1) else 0 else 0) = 0 := by simp
          rw [hy0, add_zero]
          by_cases hir : i.val < r
          · rw [if_pos ⟨by omega, hir, rfl, rfl⟩]
          · rw [if_neg (by omega)]
            by_cases hieq : i.val = r
            · exact hw.2 i hieq
            · exact (hw.1 i).2 0 0 (by omega)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
      exact (hw.1 i).1 a b (by omega)

private lemma ker_d1_general {K : Type*} [Field K] {n : ℕ} (j : Fin n) (_hj : j.val + 3 ≤ n)
    {u v₁ v₂ : Fin n → ℕ → ℕ → K}
    (hu1 : 1 ≤ j.val → inProj n (j.val - 1) u) (hu0 : j.val = 0 → u = 0)
    (hv₁ : inProj n (j.val + 1) v₁) (hv₂ : inProj n (j.val + 1) v₂)
    (hker : (fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b) = 0) :
    ∃ (w₁ w₂ z : Fin n → ℕ → ℕ → K),
      inProj n j.val w₁ ∧ inProj n j.val w₂ ∧ inProj n (j.val + 2) z ∧
      u = (fun i a b => -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b)) ∧
      v₁ = (fun i a b => w₁ i a b - mulY (i.val + 1) (z i) a b) ∧
      v₂ = (fun i a b => w₂ i a b + mulX (i.val + 1) (z i) a b) := by
  let z : Fin n → ℕ → ℕ → K := fun i a b =>
    if j.val + 2 ≤ i.val ∧ a + b + (j.val + 2) = i.val then v₂ i (a + 1) b else 0
  let w₁ : Fin n → ℕ → ℕ → K := fun i a b => v₁ i a b + mulY (i.val + 1) (z i) a b
  let w₂ : Fin n → ℕ → ℕ → K := fun i a b => v₂ i a b - mulX (i.val + 1) (z i) a b
  have hu_low : ∀ (i : Fin n) (a b : ℕ), a + b + j.val = i.val → u i a b = 0 := by
    intro i a b hab
    by_cases hj0 : j.val = 0
    · rw [hu0 hj0]; rfl
    · exact (hu1 (by omega) i).2 a b (by omega)
  have hrel : ∀ (i : Fin n) (a b : ℕ), a + b + j.val = i.val →
      mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b = 0 := by
    intro i a b hab
    have hev := congr_fun (congr_fun (congr_fun hker i) a) b
    dsimp at hev
    rw [hu_low i a b hab, zero_add] at hev
    exact hev
  refine ⟨w₁, w₂, z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- inProj n j.val w₁
    intro i
    refine ⟨fun a b hab => by
        dsimp [w₁]; rw [(hv₁ i).1 a b hab]; unfold mulY; rw [if_neg (by omega), add_zero],
      fun a b hab => ?_⟩
    by_cases hlow : a + b + (j.val + 1) < i.val
    · dsimp [w₁]
      rw [(hv₁ i).2 a b hlow]
      unfold mulY; dsimp [z]
      split_ifs <;> first | (rw [add_zero]) | omega
    · have heq : a + b + (j.val + 1) = i.val := by omega
      dsimp [w₁]; unfold mulY; dsimp [z]
      by_cases hb : 0 < b
      · rw [if_pos ⟨by omega, hb⟩, if_pos ⟨by omega, by omega⟩]
        have hr := hrel i (a + 1) b (by omega)
        unfold mulX mulY at hr
        rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, hb⟩] at hr
        have ha1 : a + 1 - 1 = a := by omega
        rw [ha1] at hr
        exact hr
      · have hb0 : b = 0 := by omega
        subst hb0
        rw [if_neg (by omega), add_zero]
        have hr := hrel i (a + 1) 0 (by omega)
        unfold mulX mulY at hr
        rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega), add_zero] at hr
        have ha1 : a + 1 - 1 = a := by omega
        rw [ha1] at hr
        exact hr
  · -- inProj n j.val w₂
    intro i
    refine ⟨fun a b hab => by
        dsimp [w₂]; rw [(hv₂ i).1 a b hab]; unfold mulX; rw [if_neg (by omega), sub_zero],
      fun a b hab => ?_⟩
    by_cases hlow : a + b + (j.val + 1) < i.val
    · dsimp [w₂]
      rw [(hv₂ i).2 a b hlow]
      unfold mulX; dsimp [z]
      split_ifs <;> first | (rw [sub_zero]) | omega
    · have heq : a + b + (j.val + 1) = i.val := by omega
      dsimp [w₂]; unfold mulX; dsimp [z]
      by_cases ha : 0 < a
      · rw [if_pos ⟨by omega, ha⟩, if_pos ⟨by omega, by omega⟩]
        have ha1 : a - 1 + 1 = a := by omega
        rw [ha1, sub_self]
      · have ha0 : a = 0 := by omega
        subst ha0
        rw [if_neg (by omega), sub_zero]
        have hr := hrel i 0 (b + 1) (by omega)
        unfold mulX mulY at hr
        rw [if_neg (by omega), zero_add, if_pos ⟨by omega, by omega⟩] at hr
        have hb1 : b + 1 - 1 = b := by omega
        rw [hb1] at hr
        exact hr
  · -- inProj n (j.val + 2) z
    intro i
    refine ⟨fun a b hab => by dsimp [z]; rw [if_neg (by omega)],
      fun a b hab => by dsimp [z]; rw [if_neg (by omega)]⟩
  · -- u = -(x w₁ + y w₂)
    funext i a b
    have hev := congr_fun (congr_fun (congr_fun hker i) a) b
    dsimp at hev
    have hxw1 : mulX (i.val + 1) (w₁ i) a b =
        mulX (i.val + 1) (v₁ i) a b + mulX (i.val + 1) (mulY (i.val + 1) (z i)) a b := by
      dsimp [w₁]; unfold mulX; split_ifs <;> simp
    have hyw2 : mulY (i.val + 1) (w₂ i) a b =
        mulY (i.val + 1) (v₂ i) a b - mulY (i.val + 1) (mulX (i.val + 1) (z i)) a b := by
      dsimp [w₂]; unfold mulY; split_ifs <;> simp
    rw [hxw1, hyw2, mulX_mulY_comm]
    have hsum : mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (mulX (i.val + 1) (z i)) a b +
        (mulY (i.val + 1) (v₂ i) a b - mulY (i.val + 1) (mulX (i.val + 1) (z i)) a b) =
        mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b := by ring
    rw [hsum]
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hev)
  · funext i a b; dsimp [w₁]; ring
  · funext i a b; dsimp [w₂]; ring

private lemma part4_koszul_gldim (K : Type) [Field K] (n : ℕ) (_hn : 1 ≤ n) :
    (∀ d₁ d₂ (A B : Fin n → Fin n → ℕ → ℕ → K), inEndDeg n d₁ A → inEndDeg n d₂ B →
      inEndDeg n (d₁ + d₂) (endMul n A B)) ∧
    (2 ≤ n →
      (∀ (A : Fin n → Fin n → ℕ → ℕ → K) (u : Fin n → ℕ → ℕ → K), inEndAlg n A → inProj n (n - 2) u →
        inProj n (n - 1) u ∧ inProjRad n (n - 1) u ∧
        inProj n (n - 2) (projAct n A u)) ∧
      (∀ d (u : Fin n → ℕ → ℕ → K), inProjDeg n (n - 2) d u → inProjDeg n (n - 1) (d + 1) u) ∧
      (∀ (w : Fin n → ℕ → ℕ → K), inProjRad n (n - 1) w → inProj n (n - 2) w) ∧
      (∃ (u : Fin n → ℕ → ℕ → K), inProj n (n - 2) u ∧ u ≠ 0)) ∧
    (2 ≤ n →
      (∀ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (3 ≤ n → inProj n (n - 3) u) → (n = 2 → u = 0) →
        inProj n (n - 1) v₁ → inProj n (n - 1) v₂ →
        let d1 := fun (i : Fin n) (a b : ℕ) =>
          u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b
        inProjRad n (n - 2) d1 ∧
        (∀ A, inEndAlg n A →
          projAct n A d1 = fun i a b =>
            projAct n A u i a b +
            mulX (i.val + 1) (projAct n A v₁ i) a b +
            mulY (i.val + 1) (projAct n A v₂ i) a b)) ∧
      (∀ d (u v₁ v₂ : Fin n → ℕ → ℕ → K), (3 ≤ n → inProjDeg n (n - 3) d u) → (n = 2 → u = 0) →
        inProjDeg n (n - 1) d v₁ → inProjDeg n (n - 1) d v₂ →
        inProjDeg n (n - 2) (d + 1)
          (fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b)) ∧
      (∀ (w₁ w₂ : Fin n → ℕ → ℕ → K), inProj n (n - 2) w₁ → inProj n (n - 2) w₂ →
        let u := fun (i : Fin n) (a b : ℕ) =>
          -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b)
        (3 ≤ n → inProjRad n (n - 3) u) ∧ (n = 2 → u = 0) ∧
        inProjRad n (n - 1) w₁ ∧ inProjRad n (n - 1) w₂ ∧
        (fun i a b => u i a b + mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b) = 0) ∧
      (∀ d (w₁ w₂ : Fin n → ℕ → ℕ → K), inProjDeg n (n - 2) d w₁ → inProjDeg n (n - 2) d w₂ →
        (3 ≤ n → inProjDeg n (n - 3) (d + 1)
          (fun i a b => -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b))) ∧
        inProjDeg n (n - 1) (d + 1) w₁ ∧ inProjDeg n (n - 1) (d + 1) w₂) ∧
      (∀ (w : Fin n → ℕ → ℕ → K), inProjRad n (n - 2) w →
        ∃ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (3 ≤ n → inProj n (n - 3) u) ∧ (n = 2 → u = 0) ∧
          inProj n (n - 1) v₁ ∧ inProj n (n - 1) v₂ ∧
          w = fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b) ∧
      (∀ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (3 ≤ n → inProj n (n - 3) u) → (n = 2 → u = 0) →
        inProj n (n - 1) v₁ → inProj n (n - 1) v₂ →
        (fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b) = 0 →
        inProj n (n - 2) v₁ ∧ inProj n (n - 2) v₂ ∧
        u = fun i a b => -(mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b)) ∧
      (∃ (w₁ : Fin n → ℕ → ℕ → K), inProj n (n - 2) w₁ ∧ w₁ ≠ 0)) ∧
    (∀ j : Fin n, j.val + 3 ≤ n →
      (∀ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (1 ≤ j.val → inProj n (j.val - 1) u) → (j.val = 0 → u = 0) →
        inProj n (j.val + 1) v₁ → inProj n (j.val + 1) v₂ →
        let d1 := fun (i : Fin n) (a b : ℕ) =>
          u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b
        inProjRad n j.val d1 ∧
        (∀ A, inEndAlg n A →
          projAct n A d1 = fun i a b =>
            projAct n A u i a b +
            mulX (i.val + 1) (projAct n A v₁ i) a b +
            mulY (i.val + 1) (projAct n A v₂ i) a b)) ∧
      (∀ d (u v₁ v₂ : Fin n → ℕ → ℕ → K), (1 ≤ j.val → inProjDeg n (j.val - 1) d u) → (j.val = 0 → u = 0) →
        inProjDeg n (j.val + 1) d v₁ → inProjDeg n (j.val + 1) d v₂ →
        inProjDeg n j.val (d + 1)
          (fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b)) ∧
      (∀ (w₁ w₂ z : Fin n → ℕ → ℕ → K), inProj n j.val w₁ → inProj n j.val w₂ → inProj n (j.val + 2) z →
        let d2u := fun (i : Fin n) (a b : ℕ) =>
          -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b)
        let d2v1 := fun (i : Fin n) (a b : ℕ) => w₁ i a b - mulY (i.val + 1) (z i) a b
        let d2v2 := fun (i : Fin n) (a b : ℕ) => w₂ i a b + mulX (i.val + 1) (z i) a b
        (1 ≤ j.val → inProjRad n (j.val - 1) d2u) ∧ (j.val = 0 → d2u = 0) ∧
        inProjRad n (j.val + 1) d2v1 ∧ inProjRad n (j.val + 1) d2v2 ∧
        (fun i a b => d2u i a b + mulX (i.val + 1) (d2v1 i) a b + mulY (i.val + 1) (d2v2 i) a b) = 0) ∧
      (∀ d (w₁ w₂ z : Fin n → ℕ → ℕ → K), inProjDeg n j.val d w₁ → inProjDeg n j.val d w₂ → inProjDeg n (j.val + 2) d z →
        (1 ≤ j.val → inProjDeg n (j.val - 1) (d + 1)
          (fun i a b => -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b))) ∧
        inProjDeg n (j.val + 1) (d + 1) (fun i a b => w₁ i a b - mulY (i.val + 1) (z i) a b) ∧
        inProjDeg n (j.val + 1) (d + 1) (fun i a b => w₂ i a b + mulX (i.val + 1) (z i) a b)) ∧
      (∀ (t : Fin n → ℕ → ℕ → K), inProj n (j.val + 1) t →
        let d3w1 := fun (i : Fin n) (a b : ℕ) => mulY (i.val + 1) (t i) a b
        let d3w2 := fun (i : Fin n) (a b : ℕ) => -(mulX (i.val + 1) (t i) a b)
        inProjRad n j.val d3w1 ∧ inProjRad n j.val d3w2 ∧ inProjRad n (j.val + 2) t ∧
        (fun i a b => -(mulX (i.val + 1) (d3w1 i) a b + mulY (i.val + 1) (d3w2 i) a b)) = 0 ∧
        (fun i a b => d3w1 i a b - mulY (i.val + 1) (t i) a b) = 0 ∧
        (fun i a b => d3w2 i a b + mulX (i.val + 1) (t i) a b) = 0) ∧
      (∀ d (t : Fin n → ℕ → ℕ → K), inProjDeg n (j.val + 1) d t →
        inProjDeg n j.val (d + 1) (fun i a b => mulY (i.val + 1) (t i) a b) ∧
        inProjDeg n j.val (d + 1) (fun i a b => -(mulX (i.val + 1) (t i) a b)) ∧
        inProjDeg n (j.val + 2) (d + 1) t) ∧
      (∀ (w : Fin n → ℕ → ℕ → K), inProjRad n j.val w →
        ∃ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (1 ≤ j.val → inProj n (j.val - 1) u) ∧ (j.val = 0 → u = 0) ∧
          inProj n (j.val + 1) v₁ ∧ inProj n (j.val + 1) v₂ ∧
          w = fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b) ∧
      (∀ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (1 ≤ j.val → inProj n (j.val - 1) u) → (j.val = 0 → u = 0) →
        inProj n (j.val + 1) v₁ → inProj n (j.val + 1) v₂ →
        (fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b) = 0 →
        ∃ (w₁ w₂ z : Fin n → ℕ → ℕ → K), inProj n j.val w₁ ∧ inProj n j.val w₂ ∧ inProj n (j.val + 2) z ∧
          u = (fun i a b => -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b)) ∧
          v₁ = (fun i a b => w₁ i a b - mulY (i.val + 1) (z i) a b) ∧
          v₂ = (fun i a b => w₂ i a b + mulX (i.val + 1) (z i) a b)) ∧
      (∀ (w₁ w₂ z : Fin n → ℕ → ℕ → K), inProj n j.val w₁ → inProj n j.val w₂ → inProj n (j.val + 2) z →
        (fun i a b => -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b)) = 0 →
        (fun i a b => w₁ i a b - mulY (i.val + 1) (z i) a b) = 0 →
        (fun i a b => w₂ i a b + mulX (i.val + 1) (z i) a b) = 0 →
        inProj n (j.val + 1) z ∧
        w₁ = (fun i a b => mulY (i.val + 1) (z i) a b) ∧
        w₂ = (fun i a b => -(mulX (i.val + 1) (z i) a b))) ∧
      (∃ (t : Fin n → ℕ → ℕ → K), inProj n (j.val + 1) t ∧ t ≠ 0)) := by
  refine ⟨fun _ _ _ _ hA hB => inEndDeg_endMul hA hB, ?_, ?_, ?_⟩
  · -- Case j = n - 1 (n ≥ 2)
    intro hn2
    have hstep : n - 2 + 1 = n - 1 := by omega
    refine ⟨?_, ?_, ?_, inProj_nonzero n (n - 2) (by omega)⟩
    · intro A u hA hu
      have hsh := inProj_shift_up hu
      rw [hstep] at hsh
      exact ⟨hsh.1, hsh, projAct_inProj hA hu⟩
    · intro d u hu
      have hsh := inProjDeg_shift_up hu
      rw [hstep] at hsh
      exact hsh
    · intro w hw i
      refine ⟨(hw.1 i).1, fun a b hab => ?_⟩
      have hi : i.val = n - 1 := by omega
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0 hb0
      exact hw.2 i hi
  · -- Case j = n - 2 (n ≥ 2)
    intro hn2
    have hstep1 : n - 2 + 1 = n - 1 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, inProj_nonzero n (n - 2) (by omega)⟩
    · intro u v₁ v₂ hu3 hu2 hv₁ hv₂
      have hxu := inProj_mulX (r := n - 2) (by rw [hstep1]; exact hv₁)
      have hyv := inProj_mulY (r := n - 2) (by rw [hstep1]; exact hv₂)
      have hu_rad : inProjRad n (n - 2) u := by
        by_cases h3 : 3 ≤ n
        · have hsh := inProj_shift_up (hu3 h3)
          have hst : n - 3 + 1 = n - 2 := by omega
          rw [hst] at hsh; exact hsh
        · rw [hu2 (by omega)]
          exact ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
      refine ⟨⟨fun i => ⟨fun a b hab => by
          have h1 := (hu_rad.1 i).1 a b hab; have h2 := (hxu.1 i).1 a b hab; have h3 := (hyv.1 i).1 a b hab; dsimp only at h1 h2 h3 ⊢; rw [h1, h2, h3]; simp,
        fun a b hab => by
          have h1 := (hu_rad.1 i).2 a b hab; have h2 := (hxu.1 i).2 a b hab; have h3 := (hyv.1 i).2 a b hab; dsimp only at h1 h2 h3 ⊢; rw [h1, h2, h3]; simp⟩,
        fun i hi => by have h1 := hu_rad.2 i hi; have h2 := hxu.2 i hi; have h3 := hyv.2 i hi; dsimp only at h1 h2 h3 ⊢; rw [h1, h2, h3]; simp⟩,
        fun A hA => projAct_d1 hA u v₁ v₂⟩
    · intro d u v₁ v₂ hu3 hu2 hv₁ hv₂
      have hxu := inProjDeg_mulX (r := n - 2) (by rw [hstep1]; exact hv₁)
      have hyv := inProjDeg_mulY (r := n - 2) (by rw [hstep1]; exact hv₂)
      have hu_deg : inProjDeg n (n - 2) (d + 1) u := by
        by_cases h3 : 3 ≤ n
        · have hsh := inProjDeg_shift_up (hu3 h3)
          have hst : n - 3 + 1 = n - 2 := by omega
          rw [hst] at hsh; exact hsh
        · rw [hu2 (by omega)]
          exact ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ h => absurd rfl h⟩
      refine ⟨fun i => ⟨fun a b hab => by
          have h1 := (hu_deg.1 i).1 a b hab; have h2 := (hxu.1 i).1 a b hab; have h3 := (hyv.1 i).1 a b hab; dsimp only at h1 h2 h3 ⊢; rw [h1, h2, h3]; simp,
        fun a b hab => by
          have h1 := (hu_deg.1 i).2 a b hab; have h2 := (hxu.1 i).2 a b hab; have h3 := (hyv.1 i).2 a b hab; dsimp only at h1 h2 h3 ⊢; rw [h1, h2, h3]; simp⟩,
        fun i a b hne => ?_⟩
      by_cases h1 : u i a b ≠ 0
      · exact hu_deg.2 i a b h1
      · by_cases h2 : mulX (i.val + 1) (v₁ i) a b ≠ 0
        · exact hxu.2 i a b h2
        · have h3 : mulY (i.val + 1) (v₂ i) a b ≠ 0 := by
            intro h3; push Not at h1 h2; apply hne; dsimp only; rw [h1, h2, h3]; simp
          exact hyv.2 i a b h3
    · intro w₁ w₂ hw₁ hw₂
      have hsh1 := inProj_shift_up hw₁
      have hsh2 := inProj_shift_up hw₂
      rw [hstep1] at hsh1 hsh2
      refine ⟨?_, ?_, hsh1, hsh2, ?_⟩
      · intro h3
        have hst : n - 3 + 1 = n - 2 := by omega
        have hx := inProj_mulX (r := n - 3) (by rw [hst]; exact hw₁)
        have hy := inProj_mulY (r := n - 3) (by rw [hst]; exact hw₂)
        exact ⟨fun i => ⟨fun a b hab => by have h1 := (hx.1 i).1 a b hab; have h2 := (hy.1 i).1 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp,
          fun a b hab => by have h1 := (hx.1 i).2 a b hab; have h2 := (hy.1 i).2 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩,
          fun i hi => by have h1 := hx.2 i hi; have h2 := hy.2 i hi; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩
      · intro hn2'
        funext i a b
        have h0 : n - 2 = 0 := by omega
        rw [h0] at hw₁ hw₂
        have hx0 : mulX (i.val + 1) (w₁ i) a b = 0 := by
          unfold mulX; split_ifs with h
          · exact (hw₁ i).2 (a - 1) b (by omega)
          · rfl
        have hy0 : mulY (i.val + 1) (w₂ i) a b = 0 := by
          unfold mulY; split_ifs with h
          · exact (hw₂ i).2 a (b - 1) (by omega)
          · rfl
        rw [hx0, hy0]; simp
      · funext i a b; dsimp; ring
    · intro d w₁ w₂ hw₁ hw₂
      have hsh1 := inProjDeg_shift_up hw₁
      have hsh2 := inProjDeg_shift_up hw₂
      rw [hstep1] at hsh1 hsh2
      refine ⟨?_, hsh1, hsh2⟩
      intro h3
      have hst : n - 3 + 1 = n - 2 := by omega
      have hx := inProjDeg_mulX (r := n - 3) (by rw [hst]; exact hw₁)
      have hy := inProjDeg_mulY (r := n - 3) (by rw [hst]; exact hw₂)
      refine ⟨fun i => ⟨fun a b hab => by have h1 := (hx.1 i).1 a b hab; have h2 := (hy.1 i).1 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp,
        fun a b hab => by have h1 := (hx.1 i).2 a b hab; have h2 := (hy.1 i).2 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩,
        fun i a b hne => ?_⟩
      by_cases h1 : mulX (i.val + 1) (w₁ i) a b ≠ 0
      · exact hx.2 i a b h1
      · have h2 : mulY (i.val + 1) (w₂ i) a b ≠ 0 := by
          intro h2; push Not at h1; apply hne; dsimp only; rw [h1, h2]; simp
        exact hy.2 i a b h2
    · intro w hw
      rcases d1_surj_rad (n - 2) hw with ⟨u, v₁, v₂, hu1, hu0, hv₁, hv₂, hEq⟩
      rw [hstep1] at hv₁ hv₂
      have hsub : n - 2 - 1 = n - 3 := by omega
      rw [hsub] at hu1
      exact ⟨u, v₁, v₂, fun h3 => hu1 (by omega), fun h2 => hu0 (by omega), hv₁, hv₂, hEq⟩
    · intro u v₁ v₂ hu3 hu2 hv₁ hv₂ hker
      have hu_deg1 : ∀ (i : Fin n) (a b : ℕ), i.val = n - 1 → a + b = 1 → u i a b = 0 := by
        intro i a b hi hab
        by_cases h3 : 3 ≤ n
        · exact (hu3 h3 i).2 a b (by omega)
        · rw [hu2 (by omega)]; rfl
      refine ⟨fun i => ⟨(hv₁ i).1, fun a b hab => ?_⟩,
        fun i => ⟨(hv₂ i).1, fun a b hab => ?_⟩, ?_⟩
      · have hi : i.val = n - 1 := by omega
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0 hb0
        have hev := congr_fun (congr_fun (congr_fun hker i) 1) 0
        dsimp at hev
        rw [hu_deg1 i 1 0 hi rfl, zero_add] at hev
        unfold mulX mulY at hev
        rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega), add_zero] at hev
        exact hev
      · have hi : i.val = n - 1 := by omega
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0 hb0
        have hev := congr_fun (congr_fun (congr_fun hker i) 0) 1
        dsimp at hev
        rw [hu_deg1 i 0 1 hi rfl, zero_add] at hev
        unfold mulX mulY at hev
        rw [if_neg (by omega), zero_add, if_pos ⟨by omega, by omega⟩] at hev
        exact hev
      · funext i a b
        have hev := congr_fun (congr_fun (congr_fun hker i) a) b
        dsimp at hev
        exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hev)
  · -- Case j ≤ n - 3 (n ≥ 3)
    intro j hj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inProj_nonzero n (j.val + 1) (by omega)⟩
    · intro u v₁ v₂ hu1 hu0 hv₁ hv₂
      have hxu := inProj_mulX hv₁
      have hyv := inProj_mulY hv₂
      have hu_rad : inProjRad n j.val u := by
        by_cases hj1 : 1 ≤ j.val
        · have hsh := inProj_shift_up (hu1 hj1)
          have hst : j.val - 1 + 1 = j.val := by omega
          rw [hst] at hsh; exact hsh
        · rw [hu0 (by omega)]
          exact ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
      refine ⟨⟨fun i => ⟨fun a b hab => by
          have h1 := (hu_rad.1 i).1 a b hab; have h2 := (hxu.1 i).1 a b hab; have h3 := (hyv.1 i).1 a b hab; dsimp only at h1 h2 h3 ⊢; rw [h1, h2, h3]; simp,
        fun a b hab => by
          have h1 := (hu_rad.1 i).2 a b hab; have h2 := (hxu.1 i).2 a b hab; have h3 := (hyv.1 i).2 a b hab; dsimp only at h1 h2 h3 ⊢; rw [h1, h2, h3]; simp⟩,
        fun i hi => by have h1 := hu_rad.2 i hi; have h2 := hxu.2 i hi; have h3 := hyv.2 i hi; dsimp only at h1 h2 h3 ⊢; rw [h1, h2, h3]; simp⟩,
        fun A hA => projAct_d1 hA u v₁ v₂⟩
    · intro d u v₁ v₂ hu1 hu0 hv₁ hv₂
      have hxu := inProjDeg_mulX hv₁
      have hyv := inProjDeg_mulY hv₂
      have hu_deg : inProjDeg n j.val (d + 1) u := by
        by_cases hj1 : 1 ≤ j.val
        · have hsh := inProjDeg_shift_up (hu1 hj1)
          have hst : j.val - 1 + 1 = j.val := by omega
          rw [hst] at hsh; exact hsh
        · rw [hu0 (by omega)]
          exact ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ h => absurd rfl h⟩
      refine ⟨fun i => ⟨fun a b hab => by
          have h1 := (hu_deg.1 i).1 a b hab; have h2 := (hxu.1 i).1 a b hab; have h3 := (hyv.1 i).1 a b hab; dsimp only at h1 h2 h3 ⊢; rw [h1, h2, h3]; simp,
        fun a b hab => by
          have h1 := (hu_deg.1 i).2 a b hab; have h2 := (hxu.1 i).2 a b hab; have h3 := (hyv.1 i).2 a b hab; dsimp only at h1 h2 h3 ⊢; rw [h1, h2, h3]; simp⟩,
        fun i a b hne => ?_⟩
      by_cases h1 : u i a b ≠ 0
      · exact hu_deg.2 i a b h1
      · by_cases h2 : mulX (i.val + 1) (v₁ i) a b ≠ 0
        · exact hxu.2 i a b h2
        · have h3 : mulY (i.val + 1) (v₂ i) a b ≠ 0 := by
            intro h3; push Not at h1 h2; apply hne; dsimp only; rw [h1, h2, h3]; simp
          exact hyv.2 i a b h3
    · intro w₁ w₂ z hw₁ hw₂ hz
      have hsh1 := inProj_shift_up hw₁
      have hsh2 := inProj_shift_up hw₂
      have hyz := inProj_mulY (r := j.val + 1) hz
      have hxz := inProj_mulX (r := j.val + 1) hz
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hj1
        have hst : j.val - 1 + 1 = j.val := by omega
        have hx := inProj_mulX (r := j.val - 1) (by rw [hst]; exact hw₁)
        have hy := inProj_mulY (r := j.val - 1) (by rw [hst]; exact hw₂)
        exact ⟨fun i => ⟨fun a b hab => by have h1 := (hx.1 i).1 a b hab; have h2 := (hy.1 i).1 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp,
          fun a b hab => by have h1 := (hx.1 i).2 a b hab; have h2 := (hy.1 i).2 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩,
          fun i hi => by have h1 := hx.2 i hi; have h2 := hy.2 i hi; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩
      · intro hj0
        funext i a b
        rw [hj0] at hw₁ hw₂
        have hx0 : mulX (i.val + 1) (w₁ i) a b = 0 := by
          unfold mulX; split_ifs with h
          · exact (hw₁ i).2 (a - 1) b (by omega)
          · rfl
        have hy0 : mulY (i.val + 1) (w₂ i) a b = 0 := by
          unfold mulY; split_ifs with h
          · exact (hw₂ i).2 a (b - 1) (by omega)
          · rfl
        rw [hx0, hy0]; simp
      · exact ⟨fun i => ⟨fun a b hab => by have h1 := (hsh1.1 i).1 a b hab; have h2 := (hyz.1 i).1 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp,
          fun a b hab => by have h1 := (hsh1.1 i).2 a b hab; have h2 := (hyz.1 i).2 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩,
          fun i hi => by have h1 := hsh1.2 i hi; have h2 := hyz.2 i hi; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩
      · exact ⟨fun i => ⟨fun a b hab => by have h1 := (hsh2.1 i).1 a b hab; have h2 := (hxz.1 i).1 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp,
          fun a b hab => by have h1 := (hsh2.1 i).2 a b hab; have h2 := (hxz.1 i).2 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩,
          fun i hi => by have h1 := hsh2.2 i hi; have h2 := hxz.2 i hi; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩
      · funext i a b
        have h1 : mulX (i.val + 1) (fun x y => w₁ i x y - mulY (i.val + 1) (z i) x y) a b =
            mulX (i.val + 1) (w₁ i) a b - mulX (i.val + 1) (mulY (i.val + 1) (z i)) a b := by
          unfold mulX; split_ifs <;> simp
        have h2 : mulY (i.val + 1) (fun x y => w₂ i x y + mulX (i.val + 1) (z i) x y) a b =
            mulY (i.val + 1) (w₂ i) a b + mulY (i.val + 1) (mulX (i.val + 1) (z i)) a b := by
          unfold mulY; split_ifs <;> simp
        dsimp
        rw [h1, h2, mulX_mulY_comm]
        ring
    · intro d w₁ w₂ z hw₁ hw₂ hz
      have hsh1 := inProjDeg_shift_up hw₁
      have hsh2 := inProjDeg_shift_up hw₂
      have hyz := inProjDeg_mulY (r := j.val + 1) hz
      have hxz := inProjDeg_mulX (r := j.val + 1) hz
      refine ⟨?_, ?_, ?_⟩
      · intro hj1
        have hst : j.val - 1 + 1 = j.val := by omega
        have hx := inProjDeg_mulX (r := j.val - 1) (by rw [hst]; exact hw₁)
        have hy := inProjDeg_mulY (r := j.val - 1) (by rw [hst]; exact hw₂)
        refine ⟨fun i => ⟨fun a b hab => by have h1 := (hx.1 i).1 a b hab; have h2 := (hy.1 i).1 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp,
          fun a b hab => by have h1 := (hx.1 i).2 a b hab; have h2 := (hy.1 i).2 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩,
          fun i a b hne => ?_⟩
        by_cases h1 : mulX (i.val + 1) (w₁ i) a b ≠ 0
        · exact hx.2 i a b h1
        · have h2 : mulY (i.val + 1) (w₂ i) a b ≠ 0 := by
            intro h2; push Not at h1; apply hne; dsimp only; rw [h1, h2]; simp
          exact hy.2 i a b h2
      · refine ⟨fun i => ⟨fun a b hab => by have h1 := (hsh1.1 i).1 a b hab; have h2 := (hyz.1 i).1 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp,
          fun a b hab => by have h1 := (hsh1.1 i).2 a b hab; have h2 := (hyz.1 i).2 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩,
          fun i a b hne => ?_⟩
        by_cases h1 : w₁ i a b ≠ 0
        · exact hsh1.2 i a b h1
        · have h2 : mulY (i.val + 1) (z i) a b ≠ 0 := by
            intro h2; push Not at h1; apply hne; dsimp only; rw [h1, h2]; simp
          exact hyz.2 i a b h2
      · refine ⟨fun i => ⟨fun a b hab => by have h1 := (hsh2.1 i).1 a b hab; have h2 := (hxz.1 i).1 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp,
          fun a b hab => by have h1 := (hsh2.1 i).2 a b hab; have h2 := (hxz.1 i).2 a b hab; dsimp only at h1 h2 ⊢; rw [h1, h2]; simp⟩,
          fun i a b hne => ?_⟩
        by_cases h1 : w₂ i a b ≠ 0
        · exact hsh2.2 i a b h1
        · have h2 : mulX (i.val + 1) (z i) a b ≠ 0 := by
            intro h2; push Not at h1; apply hne; dsimp only; rw [h1, h2]; simp
          exact hxz.2 i a b h2
    · intro t ht
      have hyt := inProj_mulY ht
      have hxt := inProj_mulX ht
      have hsht := inProj_shift_up ht
      refine ⟨hyt, ?_, hsht, ?_, ?_, ?_⟩
      · exact ⟨fun i => ⟨fun a b hab => by have h1 := (hxt.1 i).1 a b hab; dsimp only at h1 ⊢; rw [h1]; simp,
          fun a b hab => by have h1 := (hxt.1 i).2 a b hab; dsimp only at h1 ⊢; rw [h1]; simp⟩,
          fun i hi => by have h1 := hxt.2 i hi; dsimp only at h1 ⊢; rw [h1]; simp⟩
      · funext i a b
        have hneg : mulY (i.val + 1) (fun x y => -(mulX (i.val + 1) (t i) x y)) a b =
            -(mulY (i.val + 1) (mulX (i.val + 1) (t i)) a b) := by
          unfold mulY; split_ifs <;> simp
        dsimp
        rw [hneg, mulX_mulY_comm]
        ring
      · funext i a b; dsimp; ring
      · funext i a b; dsimp; ring
    · intro d t ht
      have hyt := inProjDeg_mulY ht
      have hxt := inProjDeg_mulX ht
      have hsht := inProjDeg_shift_up ht
      refine ⟨hyt, ?_, hsht⟩
      exact ⟨fun i => ⟨fun a b hab => by have h1 := (hxt.1 i).1 a b hab; dsimp only at h1 ⊢; rw [h1]; simp,
        fun a b hab => by have h1 := (hxt.1 i).2 a b hab; dsimp only at h1 ⊢; rw [h1]; simp⟩,
        fun i a b hne => hxt.2 i a b (fun h0 => hne (by dsimp only; rw [show mulX (i.val + 1) (t i) a b = 0 from h0]; simp))⟩
    · intro w hw
      exact d1_surj_rad j.val hw
    · intro u v₁ v₂ hu1 hu0 hv₁ hv₂ hker
      exact ker_d1_general j hj hu1 hu0 hv₁ hv₂ hker
    · intro w₁ w₂ z hw₁ hw₂ hz _ h2 h3
      have hw1_eq : w₁ = fun i a b => mulY (i.val + 1) (z i) a b := by
        funext i a b
        exact sub_eq_zero.mp (congr_fun (congr_fun (congr_fun h2 i) a) b)
      have hw2_eq : w₂ = fun i a b => -(mulX (i.val + 1) (z i) a b) := by
        funext i a b
        exact eq_neg_of_add_eq_zero_left (congr_fun (congr_fun (congr_fun h3 i) a) b)
      refine ⟨fun i => ⟨(hz i).1, fun a b hab => ?_⟩, hw1_eq, hw2_eq⟩
      have h0 : w₂ i (a + 1) b = 0 := (hw₂ i).2 (a + 1) b (by omega)
      rw [hw2_eq] at h0
      dsimp only at h0
      unfold mulX at h0
      rw [if_pos ⟨by omega, by omega⟩] at h0
      have ha1 : a + 1 - 1 = a := by omega
      rw [ha1] at h0
      exact neg_eq_zero.mp h0

end OMA.P_mo_370309

theorem OMA.solution : type_of% @OMA.S_mo_370309.main :=
  ⟨fun K _ n hn => OMA.P_mo_370309.part1_center K n hn,
   fun n hn => OMA.P_mo_370309.part2_cartan n hn,
   fun K _ n hn => OMA.P_mo_370309.part3_quasi_hereditary K n hn,
   fun K _ n hn => OMA.P_mo_370309.part4_koszul_gldim K n hn⟩
