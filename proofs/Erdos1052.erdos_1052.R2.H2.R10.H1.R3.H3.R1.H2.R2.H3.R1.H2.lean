import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1

-- Credit: @JinhyeokYun
/-! A uniform rational gap for the exceptional factors gives a positive
lower bound on the density of the other factors. Their product bound
makes this impossible beyond an explicit threshold. -/

namespace RoughTail1052
open Finset

private theorem loss (S : Finset ℕ) (L : ℕ) (h : ∀ p ∈ S, L ≤ p + 1) :
    L * (∏ p ∈ S, (p + 1)) ≤
      S.card * (∏ p ∈ S, (p + 1)) + L * (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp]
    have a := Nat.mul_le_mul_right (∏ q ∈ S, (q + 1)) (h p (mem_insert_self ..))
    have b := Nat.mul_le_mul_left p (ih fun q hq => h q (mem_insert_of_mem hq))
    nlinarith only [a, b, Nat.zero_le (S.card * (∏ q ∈ S, (q + 1)))]

/-- The gap is uniform in D. If every entry is large, the product
cannot bridge even the first integer step above C. Otherwise absorb
a small entry into both coefficients and decrease the length. -/
theorem gap (K A : ℕ) :
    ∃ B : ℕ, ∀ (S : Finset ℕ) (C D δ : ℕ), S.card ≤ K → C ≤ A → 0 < δ →
      C * (∏ p ∈ S, (p + 1)) + δ = D * (∏ p ∈ S, p) →
      C * (∏ p ∈ S, (p + 1)) ≤ B * δ := by
  induction K generalizing A with
  | zero =>
    refine ⟨A, fun S C D δ hk ha hd _ => ?_⟩
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hk), prod_empty, mul_one]
    exact ha.trans (Nat.le_mul_of_pos_right _ hd)
  | succ K ih =>
    let L := 2 * (A + 1) * (K + 1)
    obtain ⟨B, hB⟩ := ih (A * L)
    refine ⟨max B (2 * A), ?_⟩
    intro S C D δ hk ha hd he
    by_cases h : ∀ p ∈ S, L ≤ p + 1
    · let N := ∏ p ∈ S, (p + 1)
      let P := ∏ p ∈ S, p
      change C * N + δ = D * P at he
      have hpn : P ≤ N := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p _ => Nat.le_succ p)
      have hD : C + 1 ≤ D := by
        by_contra! hn
        have hdc : D ≤ C := by omega
        have := Nat.mul_le_mul hdc hpn
        omega
      have hL : 2 * (A + 1) * N ≤ N + 2 * (A + 1) * P := by
        apply le_of_mul_le_mul_left _ (show 0 < K + 1 by omega)
        have h₀ : L * N ≤ S.card * N + L * P := loss S L h
        unfold L at h₀
        nlinarith only [h₀, Nat.mul_le_mul_right N hk]
      have hN : N ≤ 2 * δ := by
        nlinarith only [hL, he, Nat.mul_le_mul_right P hD,
          Nat.mul_le_mul_left (A - C) hpn,
          congrArg (fun z => z * N) (show C + (A - C) = A by omega),
          congrArg (fun z => z * P) (show C + (A - C) = A by omega)]
      calc
        C * N ≤ A * (2 * δ) := Nat.mul_le_mul ha hN
        _ = 2 * A * δ := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)
    · push Not at h
      obtain ⟨p, hp, hsmall⟩ := h
      rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ (fun q => q) hp,
        ← mul_assoc, ← mul_assoc D] at he
      rw [← mul_prod_erase _ _ hp, ← mul_assoc]
      exact (hB (S.erase p) (C * (p + 1)) (D * p) δ
        (by rw [card_erase_of_mem hp]; omega)
        (Nat.mul_le_mul ha hsmall.le) hd he).trans
        (Nat.mul_le_mul_right _ (le_max_left _ _))

private theorem tail {t a : ℕ} (T : Finset ℕ) (ht : a < t)
    (large : ∀ q ∈ T, a < q) :
    (a + 1) * ((t + 1) * ∏ q ∈ T, (q + 1)) ≤
      (T.card + 1) * ((t + 1) * ∏ q ∈ T, (q + 1)) + (a + 1) * (t * ∏ q ∈ T, q) := by
  have h₁ := Nat.mul_le_mul_right (∏ q ∈ T, (q + 1)) (show a + 1 ≤ t + 1 by omega)
  have h₂ := Nat.mul_le_mul_left t (loss T (a + 1) (by
    intro q hq; have := large q hq; omega))
  nlinarith only [h₁, h₂, Nat.zero_le (T.card * (∏ q ∈ T, (q + 1)))]

private theorem density {c d X Y L r B : ℕ} (hc : 0 < c) (hxy : X < Y)
    (eq : c * Y = d * X) (mass : L * Y ≤ r * Y + L * X)
    (gap : ∀ δ : ℕ, 0 < δ → c + δ = d → c ≤ B * δ) :
    L ≤ (B + 1) * r := by
  have hlt : c < d := by
    by_contra! h
    have := (Nat.mul_le_mul_right X h).trans_lt (Nat.mul_lt_mul_of_pos_left hxy hc)
    omega
  let δ := d - c
  have hd : 0 < δ := Nat.sub_pos_of_lt hlt
  have he : c + δ = d := by unfold δ; omega
  have h₁ : L * δ ≤ r * d := by
    apply le_of_mul_le_mul_right _ (show 0 < Y by omega)
    nlinarith only [Nat.mul_le_mul_left d mass,
      congrArg (fun z => L * z) eq, congrArg (fun z => L * z * Y) he]
  apply le_of_mul_le_mul_right _ hd
  have h₂ := Nat.mul_le_mul_left r (gap δ hd he)
  nlinarith only [h₁, h₂, congrArg (fun z => r * z) he]

theorem bound (C K : ℕ) (hC : 0 < C) :
    ∃ L : ℕ, ∀ (a b D : ℕ) (S : Finset ℕ), 0 < b → b ≤ 2 ^ a →
      (∀ q ∈ S, Nat.Prime q) → (∀ q ∈ S, q ∣ b → a < q) →
      (S.filter (fun q => ¬ q ∣ b)).card ≤ K →
      (2 ^ a + 1) * C * (∏ q ∈ S, (q + 1)) = 2 ^ a * D * (∏ q ∈ S, q) →
      a < 2 ^ L := by
  obtain ⟨B, hB⟩ := gap K C
  let L := 2 * (B + 1)
  refine ⟨L, ?_⟩
  intro a b D S hb hb' prime large hk eqn
  let T := S.filter (fun q => q ∣ b)
  let E := S.filter (fun q => ¬ q ∣ b)
  have big (q : ℕ) (hq : q ∈ T) : a < q :=
    large q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  let X := 2 ^ a * ∏ q ∈ T, q
  let Y := (2 ^ a + 1) * ∏ q ∈ T, (q + 1)
  have hxy : X < Y := by
    have pos : 0 < ∏ q ∈ T, (q + 1) := prod_pos fun _ _ => by omega
    exact (Nat.mul_le_mul_left (2 ^ a) (prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun q _ => Nat.le_succ q))).trans_lt (Nat.mul_lt_mul_of_pos_right
        (Nat.lt_succ_self _) pos)
  have eq : (C * ∏ p ∈ E, (p + 1)) * Y = (D * ∏ p ∈ E, p) * X := by
    rw [← prod_filter_mul_prod_filter_not S (fun q => q ∣ b) (fun q => q + 1),
      ← prod_filter_mul_prod_filter_not S (fun q => q ∣ b) (fun q => q)] at eqn
    unfold X Y T E
    linear_combination eqn
  have dens : a + 1 ≤ (B + 1) * (T.card + 1) :=
    density (Nat.mul_pos hC (prod_pos fun _ _ => by omega)) hxy eq
      (tail T a.lt_two_pow_self big) (fun δ => hB E C D δ hk le_rfl)
  by_contra! h
  have sub : T ⊆ b.primeFactors := by
    intro q hq
    obtain ⟨hq', hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨prime q hq', hd, hb.ne'⟩
  have dvd : (∏ q ∈ T, q) ∣ b :=
    (prod_dvd_prod_of_subset _ _ (fun q => q) sub).trans b.prod_primeFactors_dvd
  have size : 2 ^ (L * T.card) ≤ (2 : ℕ) ^ a := by
    calc
      _ = ∏ _q ∈ T, 2 ^ L := by rw [pow_mul, prod_const]
      _ ≤ ∏ q ∈ T, q := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun q hq => h.trans (big q hq).le)
      _ ≤ _ := (Nat.le_of_dvd hb dvd).trans hb'
  have upper := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp size
  have hL := L.lt_two_pow_self.trans_le h
  unfold L at upper hL
  nlinarith

end RoughTail1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1.H2 := by
  intro C D K hC _
  obtain ⟨L, hL⟩ := RoughTail1052.bound C K hC
  apply (Set.finite_Iio (2 ^ L : ℕ)).subset
  rintro a ⟨b, S, hb, hbound, hprime, hbig, hk, he⟩
  exact hL a b D S hb hbound hprime hbig hk he
