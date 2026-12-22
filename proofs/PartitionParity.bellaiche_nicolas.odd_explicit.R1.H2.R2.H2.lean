import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2

/-!
# Effective Counting Principle via Lattice Points and Markov's Inequality

We prove `OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2.H2`:
for any predicate `f : ℕ → Prop` admitting quadratic witnesses `(D * m^2 + 1) / 24`
with `m.Coprime 6` and `m ≤ 12 * h(-D) + 2` for every squarefree `D > 1` with `D ≡ 23 (mod 24)`,
at least `√x / 510` integers `n ≤ x` satisfy `f n` whenever `x ≥ 2 * 10^13`.

The proof works completely in integer arithmetic:
1. Set `X = ⌊x⌋₊`, `S = Nat.sqrt X`, `Y = S / 7`, `R = Nat.sqrt Y`, and `H = (14 * R) / 5`.
2. An elementary sieve (`p = 5, 7`, and telescoping `∑ 1/k^2 ≤ 1/10` for `k ≥ 11`) shows
   `117600 * |S_Y| + 117600 * (R + 3) ≥ 4114 * Y`, where
   `S_Y = {D ∈ [2, Y] | Squarefree D ∧ D % 24 = 23}`.
3. Counting reduced positive-definite binary quadratic forms `(a, b, c)` with
   `4ac - b^2 = D ≤ Y` and `D % 24 = 23` by `a mod 6` yields
   `∑_{D ∈ S_Y} h(-D) ≤ M * (Y / 2) + 18 * M * (M + 1)` for `M = Nat.sqrt (Y / 3) / 6 + 1`.
4. Markov's inequality gives `S + 1 ≤ 510 * |{D ∈ S_Y | h(-D) ≤ H}|`, and squarefreeness of `D`
   makes `D ↦ (D * m^2 + 1) / 24` injective into `{n : ℕ | (n : ℝ) ≤ x ∧ f n}`.
-/

namespace PP_Odd_R1H2R2H2

open Finset

private lemma dvd_24_of_mod24_23 {D m : ℕ} (hD : D % 24 = 23) (hm : m.Coprime 6) :
    24 ∣ D * m ^ 2 + 1 := by
  have h2 : ¬ 2 ∣ m := fun h => by
    have hg : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd h (by decide)
    rw [hm] at hg
    omega
  have h3 : ¬ 3 ∣ m := fun h => by
    have hg : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd h (by decide)
    rw [hm] at hg
    omega
  have hm2 : (m % 24) % 2 ≠ 0 := by omega
  have hm3 : (m % 24) % 3 ≠ 0 := by omega
  have hlt : m % 24 < 24 := Nat.mod_lt m (by omega)
  have hsq : (m ^ 2) % 24 = 1 := by
    rw [Nat.pow_mod]
    set r := m % 24
    interval_cases r <;> omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hD, hsq]

private lemma eq_of_squarefree_mul_sq_eq {D₁ D₂ m₁ m₂ : ℕ}
    (h1 : Squarefree D₁) (h2 : Squarefree D₂)
    (hm1 : m₁ ≠ 0) (hm2 : m₂ ≠ 0)
    (heq : D₁ * m₁ ^ 2 = D₂ * m₂ ^ 2) : D₁ = D₂ := by
  have hD1 : D₁ ≠ 0 := h1.ne_zero
  have hD2 : D₂ ≠ 0 := h2.ne_zero
  apply Nat.eq_of_factorization_eq hD1 hD2
  intro p
  by_cases hp : p.Prime
  · have hnu : ¬ IsUnit p := by
      rw [Nat.isUnit_iff]
      exact hp.ne_one
    have hle1 : D₁.factorization p ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hdvd : p ^ 2 ∣ D₁ := (hp.pow_dvd_iff_le_factorization hD1).2 hgt
      exact hnu (h1 p (by simpa [sq] using hdvd))
    have hle2 : D₂.factorization p ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hdvd : p ^ 2 ∣ D₂ := (hp.pow_dvd_iff_le_factorization hD2).2 hgt
      exact hnu (h2 p (by simpa [sq] using hdvd))
    have hfac := congrArg (fun n => n.factorization p) heq
    rw [Nat.factorization_mul hD1 (pow_ne_zero 2 hm1),
      Nat.factorization_mul hD2 (pow_ne_zero 2 hm2),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hfac
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma card_mod24_Icc (Y : ℕ) :
    Y / 24 ≤ ((Finset.Icc 2 Y).filter (fun D => D % 24 = 23)).card := by
  have hsub : (Finset.range (Y / 24)).image (fun k => 24 * k + 23) ⊆
      (Finset.Icc 2 Y).filter (fun D => D % 24 = 23) := by
    intro D hD
    rcases Finset.mem_image.1 hD with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    omega
  calc
    Y / 24 = (Finset.range (Y / 24)).card := (Finset.card_range _).symm
    _ = ((Finset.range (Y / 24)).image (fun k => 24 * k + 23)).card := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
    _ ≤ ((Finset.Icc 2 Y).filter (fun D => D % 24 = 23)).card := Finset.card_le_card hsub

private lemma card_dvd_mod24_le (Y k : ℕ) (hk : 0 < k) (hcop : Nat.Coprime (k ^ 2) 24) :
    ((Finset.Icc 2 Y).filter (fun D => D % 24 = 23 ∧ k ^ 2 ∣ D)).card ≤ Y / (24 * k ^ 2) + 1 := by
  set M := 24 * k ^ 2
  have hM : 0 < M := by positivity
  let s := (Finset.Icc 2 Y).filter (fun D => D % 24 = 23 ∧ k ^ 2 ∣ D)
  have hmaps : ∀ D ∈ s, D / M ∈ Finset.range (Y / M + 1) := by
    intro D hD
    rw [Finset.mem_filter, Finset.mem_Icc] at hD
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hD.1.2)
  have hinj : Set.InjOn (fun D => D / M) (s : Set ℕ) := by
    intro D₁ h1 D₂ h2 hdiv
    simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_Icc] at h1 h2
    have haux : ∀ a b : ℕ, a ≤ b → a % 24 = 23 → b % 24 = 23 →
        k ^ 2 ∣ a → k ^ 2 ∣ b → a / M = b / M → a = b := by
      intro a b hab ha24 hb24 hak hbk hq
      have h24 : 24 ∣ b - a := ⟨b / 24 - a / 24, by omega⟩
      have hk2 : k ^ 2 ∣ b - a := Nat.dvd_sub hbk hak
      have hM_dvd : M ∣ b - a := by
        have h := hcop.mul_dvd_of_dvd_of_dvd hk2 h24
        simpa [M, mul_comm] using h
      rcases hM_dvd with ⟨t, ht⟩
      have hb_eq : b = a + M * t := by omega
      have hq' : b / M = a / M + t := by
        rw [hb_eq, Nat.add_mul_div_left _ _ hM]
      have ht0 : t = 0 := by omega
      rw [hb_eq, ht0, mul_zero, add_zero]
    rcases le_total D₁ D₂ with hle | hle
    · exact haux D₁ D₂ hle h1.2.1 h2.2.1 h1.2.2 h2.2.2 hdiv
    · exact (haux D₂ D₁ hle h2.2.1 h1.2.1 h2.2.2 h1.2.2 hdiv.symm).symm
  calc
    s.card ≤ (Finset.range (Y / M + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = Y / M + 1 := Finset.card_range _

private lemma sum_telescope_Icc (m : ℕ) :
    ∑ k ∈ Finset.Icc 11 (10 + m), ((1 : ℚ) / ((k - 1 : ℕ) : ℚ) - 1 / (k : ℚ)) =
      (1 : ℚ) / 10 - 1 / ((10 + m : ℕ) : ℚ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : Finset.Icc 11 (10 + (m + 1)) =
        insert (10 + (m + 1)) (Finset.Icc 11 (10 + m)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : 10 + (m + 1) ∉ Finset.Icc 11 (10 + m) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have hsub : 10 + (m + 1) - 1 = 10 + m := by omega
    rw [hsub]
    ring

private lemma sum_inv_sq_Icc_le (R : ℕ) :
    ∑ k ∈ Finset.Icc 11 R, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 1 / 10 := by
  by_cases hR : R < 11
  · have hempty : Finset.Icc 11 R = ∅ := Finset.Icc_eq_empty_of_lt hR
    rw [hempty, Finset.sum_empty]
    norm_num
  · have hle : ∀ k ∈ Finset.Icc 11 R,
        (1 : ℚ) / (k : ℚ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℚ) - 1 / (k : ℚ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hk_sub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hkpos : (0 : ℚ) < (k : ℚ) := by linarith
      have hk1pos : (0 : ℚ) < (k : ℚ) - 1 := by
        have : (11 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk.1
        linarith
      rw [hk_sub]
      rw [div_sub_div _ _ hk1pos.ne' hkpos.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc
      ∑ k ∈ Finset.Icc 11 R, (1 : ℚ) / (k : ℚ) ^ 2
          ≤ ∑ k ∈ Finset.Icc 11 R, ((1 : ℚ) / ((k - 1 : ℕ) : ℚ) - 1 / (k : ℚ)) :=
        Finset.sum_le_sum hle
      _ = (1 : ℚ) / 10 - 1 / ((10 + (R - 10) : ℕ) : ℚ) := by
        have hEq : R = 10 + (R - 10) := by omega
        conv_lhs => rw [hEq]
        exact sum_telescope_Icc (R - 10)
      _ ≤ 1 / 10 := by
        have hpos : (0 : ℚ) ≤ 1 / ((10 + (R - 10) : ℕ) : ℚ) := by positivity
        linarith

private lemma sum_div_sq_Icc_le (Y R : ℕ) :
    ∑ k ∈ Finset.Icc 11 R, Y / (24 * k ^ 2) ≤ Y / 240 := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 240)]
  suffices hq : ((∑ k ∈ Finset.Icc 11 R, Y / (24 * k ^ 2) : ℕ) : ℚ) * 240 ≤ (Y : ℚ) by
    exact_mod_cast hq
  have hterm : ∀ k ∈ Finset.Icc 11 R,
      ((Y / (24 * k ^ 2) : ℕ) : ℚ) ≤ (Y : ℚ) / 24 * ((1 : ℚ) / (k : ℚ) ^ 2) := by
    intro k hk
    have h1 : ((Y / (24 * k ^ 2) : ℕ) : ℚ) ≤ (Y : ℚ) / ((24 * k ^ 2 : ℕ) : ℚ) :=
      Nat.cast_div_le
    push_cast at h1
    calc
      ((Y / (24 * k ^ 2) : ℕ) : ℚ) ≤ (Y : ℚ) / (24 * (k : ℚ) ^ 2) := h1
      _ = (Y : ℚ) / 24 * (1 / (k : ℚ) ^ 2) := by ring
  have hsum : ((∑ k ∈ Finset.Icc 11 R, Y / (24 * k ^ 2) : ℕ) : ℚ) ≤ (Y : ℚ) / 240 := by
    rw [Nat.cast_sum]
    calc
      ∑ k ∈ Finset.Icc 11 R, ((Y / (24 * k ^ 2) : ℕ) : ℚ)
          ≤ ∑ k ∈ Finset.Icc 11 R, ((Y : ℚ) / 24 * (1 / (k : ℚ) ^ 2)) :=
        Finset.sum_le_sum hterm
      _ = (Y : ℚ) / 24 * ∑ k ∈ Finset.Icc 11 R, (1 : ℚ) / (k : ℚ) ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ (Y : ℚ) / 24 * (1 / 10) := by
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le R) (by positivity)
      _ = (Y : ℚ) / 240 := by ring
  linarith

private noncomputable def sqfSet (Y : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.Icc 2 Y).filter (fun D => Squarefree D ∧ D % 24 = 23)

private lemma mem_sqfSet {Y D : ℕ} :
    D ∈ sqfSet Y ↔ 2 ≤ D ∧ D ≤ Y ∧ Squarefree D ∧ D % 24 = 23 := by
  classical
  simp [sqfSet, and_assoc]

private lemma card_sqfSet_ge (Y : ℕ) :
    Y / 24 ≤ (sqfSet Y).card + Y / 600 + Y / 1176 + Y / 240 + Nat.sqrt Y + 2 := by
  classical
  set R := Nat.sqrt Y
  set allY := (Finset.Icc 2 Y).filter (fun D => D % 24 = 23)
  set bad5 := (Finset.Icc 2 Y).filter (fun D => D % 24 = 23 ∧ 5 ^ 2 ∣ D)
  set bad7 := (Finset.Icc 2 Y).filter (fun D => D % 24 = 23 ∧ 7 ^ 2 ∣ D)
  set badBig := (Finset.Icc 11 R).biUnion fun k =>
    if Nat.Coprime (k ^ 2) 24 then
      (Finset.Icc 2 Y).filter (fun D => D % 24 = 23 ∧ k ^ 2 ∣ D)
    else ∅
  have hsub : allY ⊆ sqfSet Y ∪ (bad5 ∪ (bad7 ∪ badBig)) := by
    intro D hD
    simp only [allY, Finset.mem_filter, Finset.mem_Icc] at hD
    by_cases hsq : Squarefree D
    · exact Finset.mem_union_left _ (mem_sqfSet.2 ⟨hD.1.1, hD.1.2, hsq, hD.2⟩)
    · apply Finset.mem_union_right
      rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      rcases hsq with ⟨p, hp, hpp⟩
      have hp2_dvd : p ^ 2 ∣ D := by simpa [sq] using hpp
      have hp_ne2 : p ≠ 2 := by
        intro h2
        subst h2
        omega
      have hp_ne3 : p ≠ 3 := by
        intro h3
        subst h3
        omega
      have hp_ge5 : 5 ≤ p := by
        have := hp.two_le
        have hp_ne4 : p ≠ 4 := by
          intro h4; subst h4; exact absurd hp (by decide)
        omega
      have hp_leR : p ≤ R := by
        apply Nat.le_sqrt.2
        have hpos : 0 < D := by omega
        have hle : p ^ 2 ≤ D := Nat.le_of_dvd hpos hp2_dvd
        simpa [sq] using hle.trans hD.1.2
      by_cases hp5 : p = 5
      · subst hp5
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hD.1, hD.2, hp2_dvd⟩)
      by_cases hp7 : p = 7
      · subst hp7
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hD.1, hD.2, hp2_dvd⟩))
      have hp_ge11 : 11 ≤ p := by
        have h6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
        have h8 : p ≠ 8 := fun h => by subst h; exact absurd hp (by decide)
        have h9 : p ≠ 9 := fun h => by subst h; exact absurd hp (by decide)
        have h10 : p ≠ 10 := fun h => by subst h; exact absurd hp (by decide)
        omega
      have hcop : Nat.Coprime (p ^ 2) 24 := by
        apply Nat.Coprime.pow_left
        have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
        have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
        have h24 : ¬ p ∣ 24 := by
          intro h
          have h23 : p ∣ 2 ^ 3 * 3 := by simpa using h
          rcases hp.dvd_mul.1 h23 with h2' | h3'
          · exact h2 (hp.dvd_of_dvd_pow h2')
          · exact h3 h3'
        exact hp.coprime_iff_not_dvd.2 h24
      refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_biUnion.2 ⟨p, Finset.mem_Icc.2 ⟨hp_ge11, hp_leR⟩, ?_⟩
      rw [if_pos hcop]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hD.1, hD.2, hp2_dvd⟩
  have h5 : bad5.card ≤ Y / 600 + 1 := by
    simpa [bad5] using card_dvd_mod24_le Y 5 (by omega) (by decide)
  have h7 : bad7.card ≤ Y / 1176 + 1 := by
    simpa [bad7] using card_dvd_mod24_le Y 7 (by omega) (by decide)
  have hbig : badBig.card ≤ Y / 240 + R := by
    calc
      badBig.card ≤ ∑ k ∈ Finset.Icc 11 R,
          (if Nat.Coprime (k ^ 2) 24 then
            (Finset.Icc 2 Y).filter (fun D => D % 24 = 23 ∧ k ^ 2 ∣ D)
          else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc 11 R, (Y / (24 * k ^ 2) + 1) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Icc] at hk
        split_ifs with hcop
        · exact card_dvd_mod24_le Y k (by omega) hcop
        · simp
      _ = (∑ k ∈ Finset.Icc 11 R, Y / (24 * k ^ 2)) + (Finset.Icc 11 R).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ Y / 240 + R := by
        have hcard : (Finset.Icc 11 R).card ≤ R := by
          rw [Nat.card_Icc]
          omega
        exact Nat.add_le_add (sum_div_sq_Icc_le Y R) hcard
  have hcard_all : Y / 24 ≤ allY.card := card_mod24_Icc Y
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (sqfSet Y) (bad5 ∪ (bad7 ∪ badBig))
  have h3 := Finset.card_union_le bad5 (bad7 ∪ badBig)
  have h4 := Finset.card_union_le bad7 badBig
  omega

private lemma card_Icc_of_dvd_sub (lo hi : ℤ) (m : ℕ) (hm : 0 < m) (s : Finset ℤ)
    (hs : ∀ c ∈ s, lo ≤ c ∧ c ≤ hi)
    (hdvd : ∀ c₁ ∈ s, ∀ c₂ ∈ s, (m : ℤ) ∣ (c₂ - c₁)) :
    s.card ≤ (hi - lo).toNat / m + 1 := by
  have hmaps : ∀ c ∈ s, (c - lo).toNat / m ∈ Finset.range ((hi - lo).toNat / m + 1) := by
    intro c hc
    have h := hs c hc
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Int.toNat_le_toNat (by omega)))
  have hinj : Set.InjOn (fun c => (c - lo).toNat / m) (s : Set ℤ) := by
    intro c₁ h1 c₂ h2 hq
    have hc1 := hs c₁ h1
    have hc2 := hs c₂ h2
    rcases hdvd c₁ h1 c₂ h2 with ⟨t, ht⟩
    set u₁ := (c₁ - lo).toNat
    set u₂ := (c₂ - lo).toNat
    have hu1 : (u₁ : ℤ) = c₁ - lo := Int.toNat_of_nonneg (by omega)
    have hu2 : (u₂ : ℤ) = c₂ - lo := Int.toNat_of_nonneg (by omega)
    have hdiff : (u₂ : ℤ) - (u₁ : ℤ) = (m : ℤ) * t := by omega
    have hdm1 : (u₁ : ℤ) = (m : ℤ) * (u₁ / m : ℕ) + (u₁ % m : ℕ) := by
      exact_mod_cast (Nat.div_add_mod u₁ m).symm
    have hdm2 : (u₂ : ℤ) = (m : ℤ) * (u₂ / m : ℕ) + (u₂ % m : ℕ) := by
      exact_mod_cast (Nat.div_add_mod u₂ m).symm
    have hr1 : ((u₁ % m : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast Nat.mod_lt u₁ hm
    have hr2 : ((u₂ % m : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast Nat.mod_lt u₂ hm
    have hr1_nn : (0 : ℤ) ≤ (u₁ % m : ℕ) := Int.natCast_nonneg _
    have hr2_nn : (0 : ℤ) ≤ (u₂ % m : ℕ) := Int.natCast_nonneg _
    have hq_mul : (m : ℤ) * (u₁ / m : ℕ) = (m : ℤ) * (u₂ / m : ℕ) := by
      have hq' : u₁ / m = u₂ / m := hq
      rw [hq']
    have hmt : (m : ℤ) * t = (u₂ % m : ℕ) - (u₁ % m : ℕ) := by
      linarith only [hdiff, hdm1, hdm2, hq_mul]
    have hmlo : -(m : ℤ) < (m : ℤ) * t := by linarith only [hmt, hr1, hr2_nn]
    have hmhi : (m : ℤ) * t < (m : ℤ) := by linarith only [hmt, hr2, hr1_nn]
    have ht0 : t = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : t ≤ -1 := by omega
        nlinarith only [this, hmlo, hm]
      · have : 1 ≤ t := by omega
        nlinarith only [this, hmhi, hm]
    have hsub0 : c₂ - c₁ = 0 := by rw [ht, ht0, mul_zero]
    omega
  calc
    s.card ≤ (Finset.range ((hi - lo).toNat / m + 1)).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (hi - lo).toNat / m + 1 := Finset.card_range _

private lemma card_filter_mod3_triples (t : ℕ) (c : ℤ) :
    ((Finset.range (3 * t)).filter (fun j : ℕ => (2 * (j : ℤ) + c) % 3 ≠ 0)).card ≤ 2 * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.range (3 * (t + 1)) =
        insert (3 * t + 2) (insert (3 * t + 1) (insert (3 * t) (Finset.range (3 * t)))) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    set P : ℕ → Prop := fun j => (2 * (j : ℤ) + c) % 3 ≠ 0
    have hstep : ((Finset.range (3 * (t + 1))).filter P).card ≤
        ((Finset.range (3 * t)).filter P).card +
          (({3 * t, 3 * t + 1, 3 * t + 2} : Finset ℕ).filter P).card := by
      have hsub : Finset.range (3 * (t + 1)) ⊆
          Finset.range (3 * t) ∪ {3 * t, 3 * t + 1, 3 * t + 2} := by
        intro x hx
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        omega
      calc
        ((Finset.range (3 * (t + 1))).filter P).card
            ≤ ((Finset.range (3 * t) ∪ {3 * t, 3 * t + 1, 3 * t + 2}).filter P).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hsub)
        _ = ((Finset.range (3 * t)).filter P ∪ ({3 * t, 3 * t + 1, 3 * t + 2} : Finset ℕ).filter P).card := by
          rw [Finset.filter_union]
        _ ≤ _ := Finset.card_union_le _ _
    have htri : (({3 * t, 3 * t + 1, 3 * t + 2} : Finset ℕ).filter P).card ≤ 2 := by
      have hex : ¬ P (3 * t) ∨ ¬ P (3 * t + 1) ∨ ¬ P (3 * t + 2) := by
        simp only [P, not_not]
        omega
      rcases hex with h0 | h1 | h2
      · have hs : ({3 * t, 3 * t + 1, 3 * t + 2} : Finset ℕ).filter P ⊆ {3 * t + 1, 3 * t + 2} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.1 with rfl | rfl | rfl
          · exact absurd hx.2 h0
          · left; rfl
          · right; rfl
        exact (Finset.card_le_card hs).trans Finset.card_le_two
      · have hs : ({3 * t, 3 * t + 1, 3 * t + 2} : Finset ℕ).filter P ⊆ {3 * t, 3 * t + 2} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.1 with rfl | rfl | rfl
          · left; rfl
          · exact absurd hx.2 h1
          · right; rfl
        exact (Finset.card_le_card hs).trans Finset.card_le_two
      · have hs : ({3 * t, 3 * t + 1, 3 * t + 2} : Finset ℕ).filter P ⊆ {3 * t, 3 * t + 1} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.1 with rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exact absurd hx.2 h2
        exact (Finset.card_le_card hs).trans Finset.card_le_two
    change ((Finset.range (3 * (t + 1))).filter P).card ≤ 2 * (t + 1)
    change ((Finset.range (3 * t)).filter P).card ≤ 2 * t at ih
    omega

private def bSet (a : ℕ) : Finset ℤ :=
  (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => b % 2 = 1 ∧ (a % 3 = 0 → b % 3 ≠ 0))

private lemma card_bSet_le (a : ℕ) : (bSet a).card ≤ a := by
  let g : ℤ → ℕ := fun b => ((b + 2 * ((a / 2 : ℕ) : ℤ) - 1) / 2).toNat
  have hmaps : ∀ b ∈ bSet a, g b ∈ Finset.range a := by
    intro b hb
    simp only [bSet, Finset.mem_filter, Finset.mem_Ioc] at hb
    rw [Finset.mem_range]
    dsimp [g]
    omega
  have hinj : Set.InjOn g (bSet a : Set ℤ) := by
    intro b₁ h1 b₂ h2 heq
    simp only [Finset.mem_coe, bSet, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    dsimp [g] at heq
    omega
  calc
    (bSet a).card ≤ (Finset.range a).card := Finset.card_le_card_of_injOn g hmaps hinj
    _ = a := Finset.card_range a

private lemma card_bSet_le_of_dvd3 (a : ℕ) (h3 : a % 3 = 0) :
    (bSet a).card ≤ 2 * (a / 3) := by
  let c : ℤ := 1 - 2 * ((a / 2 : ℕ) : ℤ)
  let g : ℤ → ℕ := fun b => ((b + 2 * ((a / 2 : ℕ) : ℤ) - 1) / 2).toNat
  let target : Finset ℕ := (Finset.range (3 * (a / 3))).filter (fun j : ℕ => (2 * (j : ℤ) + c) % 3 ≠ 0)
  have hmaps : ∀ b ∈ bSet a, g b ∈ target := by
    intro b hb
    simp only [bSet, Finset.mem_filter, Finset.mem_Ioc] at hb
    simp only [target, Finset.mem_filter, Finset.mem_range, g, c]
    have hb3 : b % 3 ≠ 0 := hb.2.2 h3
    constructor <;> omega
  have hinj : Set.InjOn g (bSet a : Set ℤ) := by
    intro b₁ h1 b₂ h2 heq
    simp only [Finset.mem_coe, bSet, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    dsimp [g] at heq
    omega
  calc
    (bSet a).card ≤ target.card := Finset.card_le_card_of_injOn g hmaps hinj
    _ ≤ 2 * (a / 3) := card_filter_mod3_triples (a / 3) c

private def cSet (Y a : ℕ) (b : ℤ) : Finset ℤ :=
  (Finset.Icc (a : ℤ) (((Y + a ^ 2) / (4 * a) : ℕ) : ℤ)).filter
    (fun c => (4 * (a : ℤ) * c - b ^ 2) % 24 = 23)

private lemma hi_sub_lo_le (Y a : ℕ) (ha : 1 ≤ a) :
    ((((Y + a ^ 2) / (4 * a) : ℕ) : ℤ) - (a : ℤ)).toNat ≤ Y / (4 * a) := by
  by_cases hle : a ≤ (Y + a ^ 2) / (4 * a)
  · have hnat : ((((Y + a ^ 2) / (4 * a) : ℕ) : ℤ) - (a : ℤ)).toNat =
        (Y + a ^ 2) / (4 * a) - a := by omega
    rw [hnat]
    have h4a : 0 < 4 * a := by omega
    rw [Nat.sub_le_iff_le_add]
    have h1 : (Y + a ^ 2) / (4 * a) ≤ (Y + 4 * a * a) / (4 * a) := by
      apply Nat.div_le_div_right
      nlinarith
    rw [Nat.add_mul_div_left _ _ h4a] at h1
    exact h1
  · have hzero : ((((Y + a ^ 2) / (4 * a) : ℕ) : ℤ) - (a : ℤ)).toNat = 0 := by omega
    rw [hzero]
    exact Nat.zero_le _

private lemma card_cSet_le (Y a m : ℕ) (ha : 1 ≤ a) (hm : 0 < m)
    (hdvd_a : ∀ c₁ c₂ : ℤ, (6 : ℤ) ∣ (a : ℤ) * (c₂ - c₁) → (m : ℤ) ∣ (c₂ - c₁))
    (b : ℤ) : (cSet Y a b).card ≤ Y / (4 * a * m) + 1 := by
  have h1 := card_Icc_of_dvd_sub (a : ℤ) (((Y + a ^ 2) / (4 * a) : ℕ) : ℤ) m hm (cSet Y a b)
    (fun c hc => (Finset.mem_filter.1 hc).1 |> Finset.mem_Icc.1)
    (fun c₁ h1 c₂ h2 => by
      have hm1 := (Finset.mem_filter.1 h1).2
      have hm2 := (Finset.mem_filter.1 h2).2
      apply hdvd_a c₁ c₂
      have h24 : (24 : ℤ) ∣ (4 * (a : ℤ) * c₂ - b ^ 2) - (4 * (a : ℤ) * c₁ - b ^ 2) := by
        rw [Int.dvd_iff_emod_eq_zero]
        omega
      have hrew : (4 * (a : ℤ) * c₂ - b ^ 2) - (4 * (a : ℤ) * c₁ - b ^ 2) =
          4 * ((a : ℤ) * (c₂ - c₁)) := by ring
      rw [hrew] at h24
      rcases h24 with ⟨t, ht⟩
      exact ⟨t, by linarith⟩)
  have h2 : ((((Y + a ^ 2) / (4 * a) : ℕ) : ℤ) - (a : ℤ)).toNat / m ≤ Y / (4 * a * m) := by
    calc
      ((((Y + a ^ 2) / (4 * a) : ℕ) : ℤ) - (a : ℤ)).toNat / m
          ≤ (Y / (4 * a)) / m := Nat.div_le_div_right (hi_sub_lo_le Y a ha)
      _ = Y / (4 * a * m) := Nat.div_div_eq_div_mul Y (4 * a) m
  omega

private def aTriples (Y a : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (bSet a).biUnion fun b => (cSet Y a b).image fun c => ((a : ℤ), b, c)

private lemma card_aTriples_le_case (Y a : ℕ) (ha : 1 ≤ a) :
    (aTriples Y a).card ≤
      (if a % 6 = 1 ∨ a % 6 = 5 then Y / 24
       else if a % 6 = 0 then Y / 6
       else Y / 12) + a := by
  have hsum : ∀ B : ℕ, (∀ b ∈ bSet a, (cSet Y a b).card ≤ B) →
      (aTriples Y a).card ≤ (bSet a).card * B := by
    intro B hB
    calc
      (aTriples Y a).card
          ≤ ∑ b ∈ bSet a, ((cSet Y a b).image fun c => ((a : ℤ), b, c)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ b ∈ bSet a, (cSet Y a b).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _b ∈ bSet a, B := Finset.sum_le_sum hB
      _ = (bSet a).card * B := by rw [Finset.sum_const, smul_eq_mul]
  have hmod6 : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases hmod6 with h0 | h1 | h2 | h3 | h4 | h5
  · -- a % 6 = 0
    have hif : (if a % 6 = 1 ∨ a % 6 = 5 then Y / 24 else if a % 6 = 0 then Y / 6 else Y / 12) =
        Y / 6 := by simp [h0]
    rw [hif]
    have hc : ∀ b ∈ bSet a, (cSet Y a b).card ≤ Y / (4 * a * 1) + 1 :=
      fun b _ => card_cSet_le Y a 1 ha (by omega) (fun _ _ _ => one_dvd _) b
    have hb : (bSet a).card ≤ 2 * (a / 3) := card_bSet_le_of_dvd3 a (by omega)
    have hmul : 2 * (a / 3) * (Y / (4 * a)) ≤ Y / 6 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 6)]
      have ha3 : 3 * (a / 3) = a := by omega
      calc
        2 * (a / 3) * (Y / (4 * a)) * 6 = 4 * (3 * (a / 3)) * (Y / (4 * a)) := by ring
        _ = 4 * a * (Y / (4 * a)) := by rw [ha3]
        _ ≤ Y := Nat.mul_div_le Y (4 * a)
    calc
      (aTriples Y a).card ≤ (bSet a).card * (Y / (4 * a) + 1) := by simpa using hsum _ hc
      _ ≤ 2 * (a / 3) * (Y / (4 * a) + 1) := Nat.mul_le_mul_right _ hb
      _ = 2 * (a / 3) * (Y / (4 * a)) + 2 * (a / 3) := by ring
      _ ≤ Y / 6 + a := by omega
  · -- a % 6 = 1
    have hif : (if a % 6 = 1 ∨ a % 6 = 5 then Y / 24 else if a % 6 = 0 then Y / 6 else Y / 12) =
        Y / 24 := by simp [h1]
    rw [hif]
    have hc : ∀ b ∈ bSet a, (cSet Y a b).card ≤ Y / (4 * a * 6) + 1 :=
      fun b _ => card_cSet_le Y a 6 ha (by omega) (fun c₁ c₂ hd => by
        rcases hd with ⟨t, ht⟩
        set q : ℤ := ((a / 6 : ℕ) : ℤ)
        have ha' : (a : ℤ) = 6 * q + 1 := by omega
        refine ⟨t - q * (c₂ - c₁), ?_⟩
        rw [ha'] at ht
        change c₂ - c₁ = 6 * (t - q * (c₂ - c₁))
        linarith only [ht]) b
    have hb : (bSet a).card ≤ a := card_bSet_le a
    have hmul : a * (Y / (4 * a * 6)) ≤ Y / 24 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 24)]
      calc
        a * (Y / (4 * a * 6)) * 24 = (4 * a * 6) * (Y / (4 * a * 6)) := by ring
        _ ≤ Y := Nat.mul_div_le Y (4 * a * 6)
    calc
      (aTriples Y a).card ≤ (bSet a).card * (Y / (4 * a * 6) + 1) := hsum _ hc
      _ ≤ a * (Y / (4 * a * 6) + 1) := Nat.mul_le_mul_right _ hb
      _ = a * (Y / (4 * a * 6)) + a := by ring
      _ ≤ Y / 24 + a := by omega
  · -- a % 6 = 2
    have hif : (if a % 6 = 1 ∨ a % 6 = 5 then Y / 24 else if a % 6 = 0 then Y / 6 else Y / 12) =
        Y / 12 := by simp [h2]
    rw [hif]
    have hc : ∀ b ∈ bSet a, (cSet Y a b).card ≤ Y / (4 * a * 3) + 1 :=
      fun b _ => card_cSet_le Y a 3 ha (by omega) (fun c₁ c₂ hd => by
        rcases hd with ⟨t, ht⟩
        set q : ℤ := ((a / 6 : ℕ) : ℤ)
        have ha' : (a : ℤ) = 6 * q + 2 := by omega
        refine ⟨t - q * (c₂ - c₁), ?_⟩
        rw [ha'] at ht
        change c₂ - c₁ = 3 * (t - q * (c₂ - c₁))
        linarith only [ht]) b
    have hb : (bSet a).card ≤ a := card_bSet_le a
    have hmul : a * (Y / (4 * a * 3)) ≤ Y / 12 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 12)]
      calc
        a * (Y / (4 * a * 3)) * 12 = (4 * a * 3) * (Y / (4 * a * 3)) := by ring
        _ ≤ Y := Nat.mul_div_le Y (4 * a * 3)
    calc
      (aTriples Y a).card ≤ (bSet a).card * (Y / (4 * a * 3) + 1) := hsum _ hc
      _ ≤ a * (Y / (4 * a * 3) + 1) := Nat.mul_le_mul_right _ hb
      _ = a * (Y / (4 * a * 3)) + a := by ring
      _ ≤ Y / 12 + a := by omega
  · -- a % 6 = 3
    have hif : (if a % 6 = 1 ∨ a % 6 = 5 then Y / 24 else if a % 6 = 0 then Y / 6 else Y / 12) =
        Y / 12 := by simp [h3]
    rw [hif]
    have hc : ∀ b ∈ bSet a, (cSet Y a b).card ≤ Y / (4 * a * 2) + 1 :=
      fun b _ => card_cSet_le Y a 2 ha (by omega) (fun c₁ c₂ hd => by
        rcases hd with ⟨t, ht⟩
        set q : ℤ := ((a / 6 : ℕ) : ℤ)
        have ha' : (a : ℤ) = 6 * q + 3 := by omega
        refine ⟨t - q * (c₂ - c₁), ?_⟩
        rw [ha'] at ht
        change c₂ - c₁ = 2 * (t - q * (c₂ - c₁))
        linarith only [ht]) b
    have hb : (bSet a).card ≤ 2 * (a / 3) := card_bSet_le_of_dvd3 a (by omega)
    have hmul : 2 * (a / 3) * (Y / (4 * a * 2)) ≤ Y / 12 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 12)]
      have ha3 : 3 * (a / 3) = a := by omega
      calc
        2 * (a / 3) * (Y / (4 * a * 2)) * 12 = (4 * (3 * (a / 3)) * 2) * (Y / (4 * a * 2)) := by ring
        _ = (4 * a * 2) * (Y / (4 * a * 2)) := by rw [ha3]
        _ ≤ Y := Nat.mul_div_le Y (4 * a * 2)
    calc
      (aTriples Y a).card ≤ (bSet a).card * (Y / (4 * a * 2) + 1) := hsum _ hc
      _ ≤ 2 * (a / 3) * (Y / (4 * a * 2) + 1) := Nat.mul_le_mul_right _ hb
      _ = 2 * (a / 3) * (Y / (4 * a * 2)) + 2 * (a / 3) := by ring
      _ ≤ Y / 12 + a := by omega
  · -- a % 6 = 4
    have hif : (if a % 6 = 1 ∨ a % 6 = 5 then Y / 24 else if a % 6 = 0 then Y / 6 else Y / 12) =
        Y / 12 := by simp [h4]
    rw [hif]
    have hc : ∀ b ∈ bSet a, (cSet Y a b).card ≤ Y / (4 * a * 3) + 1 :=
      fun b _ => card_cSet_le Y a 3 ha (by omega) (fun c₁ c₂ hd => by
        rcases hd with ⟨t, ht⟩
        set q : ℤ := ((a / 6 : ℕ) : ℤ)
        have ha' : (a : ℤ) = 6 * q + 4 := by omega
        refine ⟨(q + 1) * (c₂ - c₁) - t, ?_⟩
        rw [ha'] at ht
        change c₂ - c₁ = 3 * ((q + 1) * (c₂ - c₁) - t)
        linarith only [ht]) b
    have hb : (bSet a).card ≤ a := card_bSet_le a
    have hmul : a * (Y / (4 * a * 3)) ≤ Y / 12 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 12)]
      calc
        a * (Y / (4 * a * 3)) * 12 = (4 * a * 3) * (Y / (4 * a * 3)) := by ring
        _ ≤ Y := Nat.mul_div_le Y (4 * a * 3)
    calc
      (aTriples Y a).card ≤ (bSet a).card * (Y / (4 * a * 3) + 1) := hsum _ hc
      _ ≤ a * (Y / (4 * a * 3) + 1) := Nat.mul_le_mul_right _ hb
      _ = a * (Y / (4 * a * 3)) + a := by ring
      _ ≤ Y / 12 + a := by omega
  · -- a % 6 = 5
    have hif : (if a % 6 = 1 ∨ a % 6 = 5 then Y / 24 else if a % 6 = 0 then Y / 6 else Y / 12) =
        Y / 24 := by simp [h5]
    rw [hif]
    have hc : ∀ b ∈ bSet a, (cSet Y a b).card ≤ Y / (4 * a * 6) + 1 :=
      fun b _ => card_cSet_le Y a 6 ha (by omega) (fun c₁ c₂ hd => by
        rcases hd with ⟨t, ht⟩
        set q : ℤ := ((a / 6 : ℕ) : ℤ)
        have ha' : (a : ℤ) = 6 * q + 5 := by omega
        refine ⟨(q + 1) * (c₂ - c₁) - t, ?_⟩
        rw [ha'] at ht
        change c₂ - c₁ = 6 * ((q + 1) * (c₂ - c₁) - t)
        linarith only [ht]) b
    have hb : (bSet a).card ≤ a := card_bSet_le a
    have hmul : a * (Y / (4 * a * 6)) ≤ Y / 24 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 24)]
      calc
        a * (Y / (4 * a * 6)) * 24 = (4 * a * 6) * (Y / (4 * a * 6)) := by ring
        _ ≤ Y := Nat.mul_div_le Y (4 * a * 6)
    calc
      (aTriples Y a).card ≤ (bSet a).card * (Y / (4 * a * 6) + 1) := hsum _ hc
      _ ≤ a * (Y / (4 * a * 6) + 1) := Nat.mul_le_mul_right _ hb
      _ = a * (Y / (4 * a * 6)) + a := by ring
      _ ≤ Y / 24 + a := by omega

private lemma sum_aTriples_blocks (Y M : ℕ) :
    ∑ a ∈ Finset.Icc 1 (6 * M), (aTriples Y a).card ≤ M * (Y / 2) + 18 * M * (M + 1) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    have hsplit : Finset.Icc 1 (6 * (M + 1)) =
        Finset.Icc 1 (6 * M) ∪
          {6 * M + 1, 6 * M + 2, 6 * M + 3, 6 * M + 4, 6 * M + 5, 6 * M + 6} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (6 * M))
        ({6 * M + 1, 6 * M + 2, 6 * M + 3, 6 * M + 4, 6 * M + 5, 6 * M + 6} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock :
        ∑ a ∈ ({6 * M + 1, 6 * M + 2, 6 * M + 3, 6 * M + 4, 6 * M + 5, 6 * M + 6} : Finset ℕ),
          (aTriples Y a).card ≤ Y / 2 + 36 * (M + 1) := by
      have h1 := card_aTriples_le_case Y (6 * M + 1) (by omega)
      have h2 := card_aTriples_le_case Y (6 * M + 2) (by omega)
      have h3 := card_aTriples_le_case Y (6 * M + 3) (by omega)
      have h4 := card_aTriples_le_case Y (6 * M + 4) (by omega)
      have h5 := card_aTriples_le_case Y (6 * M + 5) (by omega)
      have h6 := card_aTriples_le_case Y (6 * M + 6) (by omega)
      have hm1 : (6 * M + 1) % 6 = 1 := by omega
      have hm2 : (6 * M + 2) % 6 = 2 := by omega
      have hm3 : (6 * M + 3) % 6 = 3 := by omega
      have hm4 : (6 * M + 4) % 6 = 4 := by omega
      have hm5 : (6 * M + 5) % 6 = 5 := by omega
      have hm6 : (6 * M + 6) % 6 = 0 := by omega
      simp only [hm1, hm2, hm3, hm4, hm5, hm6] at h1 h2 h3 h4 h5 h6
      norm_num at h1 h2 h3 h4 h5 h6
      have hsum_ins :
          ∑ a ∈ ({6 * M + 1, 6 * M + 2, 6 * M + 3, 6 * M + 4, 6 * M + 5, 6 * M + 6} : Finset ℕ),
            (aTriples Y a).card =
          (aTriples Y (6 * M + 1)).card + (aTriples Y (6 * M + 2)).card +
            (aTriples Y (6 * M + 3)).card + (aTriples Y (6 * M + 4)).card +
            (aTriples Y (6 * M + 5)).card + (aTriples Y (6 * M + 6)).card := by
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
        rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega)]
        rw [Finset.sum_singleton]
        ring
      rw [hsum_ins]
      omega
    have halg : (M * (Y / 2) + 18 * M * (M + 1)) + (Y / 2 + 36 * (M + 1)) =
        (M + 1) * (Y / 2) + 18 * (M + 1) * (M + 1 + 1) := by ring
    omega

private lemma mem_allTriples_of_isReducedForm {Y D : ℕ} (hD : D ∈ sqfSet Y)
    {a b c : ℤ} (hred : PartitionParity.IsReducedForm D a b c) :
    (a, b, c) ∈ (Finset.Icc 1 (Nat.sqrt (Y / 3))).biUnion (aTriples Y) := by
  rcases mem_sqfSet.1 hD with ⟨hD2, hDY, _, hD24⟩
  rcases hred with ⟨hdisc, hba, hac, _, hbound⟩
  have ha_pos : 1 ≤ a := by
    by_contra hle
    push Not at hle
    have hab : |b| ≤ 0 := hba.trans (by omega)
    have ha0 : a = 0 := by
      have := abs_nonneg b
      omega
    have hb0 : b = 0 := abs_nonpos_iff.1 hab
    rw [ha0, hb0] at hdisc
    omega
  set an : ℕ := a.toNat
  have han : (an : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have h3a2 : 3 * an ^ 2 ≤ Y := by
    have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith [abs_le.1 hba]
    have hac2 : a ^ 2 ≤ a * c := by nlinarith
    have hz : 3 * a ^ 2 ≤ (D : ℤ) := by linarith
    have hz' : (3 * an ^ 2 : ℤ) ≤ (Y : ℤ) := by
      have : (an : ℤ) ^ 2 = a ^ 2 := by rw [han]
      linarith [show (D : ℤ) ≤ (Y : ℤ) by exact_mod_cast hDY]
    exact_mod_cast hz'
  have han_le : an ≤ Nat.sqrt (Y / 3) := by
    apply Nat.le_sqrt.2
    have : an * an ≤ Y / 3 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 3)]
      nlinarith
    exact this
  have hb_gt : -(an : ℤ) < b := by
    have h1 := (abs_le.1 hba).1
    by_contra hle
    have hbeq : b = -a := by omega
    have habs : |b| = a := by
      rw [hbeq, abs_neg, abs_of_pos (by omega)]
    have hb0 : 0 ≤ b := hbound (Or.inl habs)
    omega
  have hb_le : b ≤ (an : ℤ) := by
    rw [han]
    exact (abs_le.1 hba).2
  have hb_odd : b % 2 = 1 := by
    have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · have hb_even : b = 2 * (b / 2) := by omega
      have hsq4 : b ^ 2 = 4 * ((b / 2) * (b / 2)) := by
        conv_lhs => rw [hb_even]
        ring
      have hD4 : (D : ℤ) % 4 = 3 := by omega
      have hdisc' : (D : ℤ) = 4 * (a * c) - b ^ 2 := by linarith only [hdisc]
      omega
    · exact h1
  have hb_mod3 : an % 3 = 0 → b % 3 ≠ 0 := by
    intro ha3 hb3
    have ha3z : a = 3 * (a / 3) := by omega
    have hb3z : b = 3 * (b / 3) := by omega
    have h4ac : 4 * a * c = 3 * (4 * (a / 3) * c) := by
      conv_lhs => rw [ha3z]
      ring
    have hb2z : b ^ 2 = 3 * (3 * (b / 3) * (b / 3)) := by
      conv_lhs => rw [hb3z]
      ring
    have hD3 : (D : ℤ) % 3 = 2 := by omega
    have hdisc' : (D : ℤ) = 4 * a * c - b ^ 2 := by linarith only [hdisc]
    omega
  have hc_le : c ≤ (((Y + an ^ 2) / (4 * an) : ℕ) : ℤ) := by
    have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [abs_le.1 hba]
    have h4ac_le : 4 * a * c ≤ (Y : ℤ) + a ^ 2 := by
      have : (D : ℤ) ≤ (Y : ℤ) := by exact_mod_cast hDY
      linarith only [hdisc, hb2, this]
    have hc_nn : 0 ≤ c := by omega
    set cn : ℕ := c.toNat
    have hcn : (cn : ℤ) = c := Int.toNat_of_nonneg hc_nn
    have hnat : 4 * an * cn ≤ Y + an ^ 2 := by
      have hz : ((4 * an * cn : ℕ) : ℤ) ≤ ((Y + an ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [han, hcn]
        exact h4ac_le
      exact_mod_cast hz
    have hdiv : cn ≤ (Y + an ^ 2) / (4 * an) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * an)]
      nlinarith only [hnat]
    have : (cn : ℤ) ≤ (((Y + an ^ 2) / (4 * an) : ℕ) : ℤ) := by exact_mod_cast hdiv
    rwa [hcn] at this
  have hmod24 : (4 * (an : ℤ) * c - b ^ 2) % 24 = 23 := by
    rw [han]
    have heq : 4 * a * c - b ^ 2 = (D : ℤ) := by linarith
    rw [heq]
    exact_mod_cast hD24
  refine Finset.mem_biUnion.2 ⟨an, Finset.mem_Icc.2 ⟨by omega, han_le⟩, ?_⟩
  refine Finset.mem_biUnion.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hb_gt, hb_le⟩,
    hb_odd, hb_mod3⟩, ?_⟩
  refine Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hc_le⟩,
    hmod24⟩, ?_⟩
  exact Prod.ext han rfl

private lemma sum_reducedForm_ncard_le (Y : ℕ) :
    let M := Nat.sqrt (Y / 3) / 6 + 1
    ∑ D ∈ sqfSet Y,
      {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard ≤
      M * (Y / 2) + 18 * M * (M + 1) := by
  classical
  intro M
  set A := Nat.sqrt (Y / 3)
  set U : Finset (ℤ × ℤ × ℤ) := (Finset.Icc 1 A).biUnion (aTriples Y)
  have hfib : ∀ D ∈ sqfSet Y,
      {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard ≤
        (U.filter (fun p => 4 * p.1 * p.2.2 - p.2.1 ^ 2 = (D : ℤ))).card := by
    intro D hD
    have hsub : {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2} ⊆
        ((U.filter (fun p => 4 * p.1 * p.2.2 - p.2.1 ^ 2 = (D : ℤ)) : Finset _) : Set _) := by
      rintro ⟨a, b, c⟩ hred
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨mem_allTriples_of_isReducedForm hD hred, by linarith [hred.1]⟩
    calc
      {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard
          ≤ (((U.filter (fun p => 4 * p.1 * p.2.2 - p.2.1 ^ 2 = (D : ℤ)) : Finset _) :
              Set _)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (U.filter (fun p => 4 * p.1 * p.2.2 - p.2.1 ^ 2 = (D : ℤ))).card :=
        Set.ncard_coe_finset _
  have hdisj : Set.PairwiseDisjoint (sqfSet Y : Set ℕ)
      (fun D => U.filter (fun p => 4 * p.1 * p.2.2 - p.2.1 ^ 2 = (D : ℤ))) := by
    intro D₁ _ D₂ _ hne
    exact Finset.disjoint_left.2 fun p h1 h2 => by
      rw [Finset.mem_filter] at h1 h2
      have heq : (D₁ : ℤ) = (D₂ : ℤ) := h1.2.symm.trans h2.2
      exact hne (Int.ofNat.inj heq)
  have hsubA : Finset.Icc 1 A ⊆ Finset.Icc 1 (6 * M) := by
    intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    exact ⟨ha.1, by omega⟩
  calc
    ∑ D ∈ sqfSet Y,
        {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard
        ≤ ∑ D ∈ sqfSet Y,
            (U.filter (fun p => 4 * p.1 * p.2.2 - p.2.1 ^ 2 = (D : ℤ))).card :=
      Finset.sum_le_sum hfib
    _ = ((sqfSet Y).biUnion
          (fun D => U.filter (fun p => 4 * p.1 * p.2.2 - p.2.1 ^ 2 = (D : ℤ)))).card :=
      (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _)
    _ ≤ ∑ a ∈ Finset.Icc 1 A, (aTriples Y a).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.Icc 1 (6 * M), (aTriples Y a).card :=
      Finset.sum_le_sum_of_subset hsubA
    _ ≤ M * (Y / 2) + 18 * M * (M + 1) := sum_aTriples_blocks Y M

private lemma main_integer_ineq {S Y R A M H cardS sumH : ℕ}
    (hS : 4472135 ≤ S)
    (hY_eq : Y = S / 7)
    (hR_eq : R = Nat.sqrt Y)
    (hA_eq : A = Nat.sqrt (Y / 3))
    (hM_eq : M = A / 6 + 1)
    (hH_eq : H = 14 * R / 5)
    (hcardS : Y / 24 ≤ cardS + Y / 600 + Y / 1176 + Y / 240 + R + 2)
    (hsumH : sumH ≤ M * (Y / 2) + 18 * M * (M + 1)) :
    (H + 1) * (S + 1) + 510 * sumH ≤ 510 * (H + 1) * cardS := by
  have hY_lo : 638876 ≤ Y := by omega
  have hY_hi : S ≤ 7 * Y + 6 := by omega
  have hR_sq : R ^ 2 ≤ Y := by
    rw [hR_eq, sq]
    exact Nat.sqrt_le Y
  have hY_lt_R : Y < (R + 1) ^ 2 := by
    rw [hR_eq, sq]
    exact Nat.lt_succ_sqrt Y
  have hR_lo : 799 ≤ R := by nlinarith
  have hA_sq : 3 * A ^ 2 ≤ Y := by
    have h1 : A * A ≤ Y / 3 := by
      rw [hA_eq]
      exact Nat.sqrt_le (Y / 3)
    have h2 : 3 * (Y / 3) ≤ Y := Nat.mul_div_le Y 3
    nlinarith
  have hA_R : 100 * A ≤ 58 * (R + 1) := by nlinarith
  have h6M : 6 * M ≤ A + 6 := by omega
  have h600M : 600 * M ≤ 58 * R + 658 := by nlinarith only [hA_R, h6M]
  have h10M : 10 * M ≤ R + 11 := by omega
  have hH_lo : 14 * R + 1 ≤ 5 * (H + 1) := by omega
  have hH_hi : 5 * (H + 1) ≤ 14 * R + 5 := by omega
  have hcardS_scaled : 4114 * Y ≤ 117600 * cardS + 117600 * (R + 3) := by omega
  have hsum_scaled : 2 * sumH ≤ M * Y + 36 * M * (M + 1) := by
    have hY2 : 2 * (Y / 2) ≤ Y := Nat.mul_div_le Y 2
    nlinarith only [hsumH, hY2]
  have hMY : 600 * (M * Y) ≤ (58 * R + 658) * Y := by nlinarith only [h600M]
  have hMM : 100 * (M * (M + 1)) ≤ (R + 11) * (R + 21) := by nlinarith only [h10M]
  have hLHS1 : 5 * (H + 1) * (S + 1) ≤ (14 * R + 5) * (7 * Y + 7) := by
    exact Nat.mul_le_mul hH_hi (by omega)
  have hLHS2 : 1200 * sumH ≤ (58 * R + 658) * Y + 216 * ((R + 11) * (R + 21)) := by
    nlinarith only [hsum_scaled, hMY, hMM]
  have hRHS_lb :
      510 * (14 * R + 1) * (4114 * Y) ≤
        510 * (5 * (H + 1)) * (117600 * cardS + 117600 * (R + 3)) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 510 hH_lo) hcardS_scaled
  have hcomb :
      117600 * ((14 * R + 5) * (7 * Y + 7)) +
        510 * 490 * ((58 * R + 658) * Y + 216 * ((R + 11) * (R + 21))) +
        510 * (14 * R + 5) * (117600 * (R + 3)) ≤
      510 * (14 * R + 1) * (4114 * Y) := by
    have hR2Y : R * R ≤ Y := by simpa [sq] using hR_sq
    have hRY1 : 799 * Y ≤ R * Y := Nat.mul_le_mul_right Y hR_lo
    have hR_le_Y : R ≤ Y := by nlinarith only [hR_lo, hR2Y]
    have hR_le_R2 : R ≤ R * R := by nlinarith only [hR_lo]
    have h1_le_Y : 1 ≤ Y := by omega
    nlinarith only [hR2Y, hRY1, hR_le_Y, hR_le_R2, hY_lo, hR_lo, h1_le_Y]
  have hfin :
      5 * 117600 * ((H + 1) * (S + 1) + 510 * sumH) ≤
        5 * 117600 * (510 * (H + 1) * cardS) := by
    have hA1 : 117600 * (5 * (H + 1) * (S + 1)) ≤ 117600 * ((14 * R + 5) * (7 * Y + 7)) :=
      Nat.mul_le_mul_left 117600 hLHS1
    have hA2 : 510 * 490 * (1200 * sumH) ≤
        510 * 490 * ((58 * R + 658) * Y + 216 * ((R + 11) * (R + 21))) :=
      Nat.mul_le_mul_left (510 * 490) hLHS2
    have hA3 : 510 * (5 * (H + 1)) * (117600 * (R + 3)) ≤
        510 * (14 * R + 5) * (117600 * (R + 3)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 510 hH_hi)
    linarith only [hA1, hA2, hA3, hcomb, hRHS_lb]
  exact Nat.le_of_mul_le_mul_left hfin (by omega)

end PP_Odd_R1H2R2H2

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2.H2 := by
  classical
  intro f hf x hx
  set X : ℕ := ⌊x⌋₊
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hX_le : (X : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt : x < (X + 1 : ℝ) := Nat.lt_floor_add_one x
  have hX_ge : 20000000000000 ≤ X := by
    exact (Nat.le_floor_iff hx0).2 (by exact_mod_cast hx)
  set S : ℕ := Nat.sqrt X
  have hS_sq : S ^ 2 ≤ X := by
    rw [sq]
    exact Nat.sqrt_le X
  have hX_lt_S : X < (S + 1) ^ 2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt X
  have hS_ge : 4472135 ≤ S := by
    by_contra hlt
    push Not at hlt
    have : (S + 1) ^ 2 ≤ 4472135 ^ 2 := Nat.pow_le_pow_left hlt 2
    omega
  set Y : ℕ := S / 7
  set R : ℕ := Nat.sqrt Y
  set A : ℕ := Nat.sqrt (Y / 3)
  set M : ℕ := A / 6 + 1
  set H : ℕ := 14 * R / 5
  let h : ℕ → ℕ := fun D =>
    {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard
  set good : Finset ℕ := (PP_Odd_R1H2R2H2.sqfSet Y).filter (fun D => h D ≤ H)
  set bad : Finset ℕ := (PP_Odd_R1H2R2H2.sqfSet Y).filter (fun D => H < h D)
  have hpart : good.card + bad.card = (PP_Odd_R1H2R2H2.sqfSet Y).card := by
    have := Finset.card_filter_add_card_filter_not (s := PP_Odd_R1H2R2H2.sqfSet Y)
      (p := fun D => h D ≤ H)
    simpa [good, bad, not_le] using this
  have hmarkov : (H + 1) * bad.card ≤ ∑ D ∈ PP_Odd_R1H2R2H2.sqfSet Y, h D := by
    calc
      (H + 1) * bad.card = ∑ _D ∈ bad, (H + 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ D ∈ bad, h D := Finset.sum_le_sum fun D hD => (Finset.mem_filter.1 hD).2
      _ ≤ ∑ D ∈ PP_Odd_R1H2R2H2.sqfSet Y, h D :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hgood_bound : S + 1 ≤ 510 * good.card := by
    have hineq :
        (H + 1) * (S + 1) +
            510 * ∑ D ∈ PP_Odd_R1H2R2H2.sqfSet Y,
              {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard ≤
          510 * (H + 1) * (PP_Odd_R1H2R2H2.sqfSet Y).card :=
      PP_Odd_R1H2R2H2.main_integer_ineq hS_ge rfl rfl rfl rfl rfl
        (PP_Odd_R1H2R2H2.card_sqfSet_ge Y) (PP_Odd_R1H2R2H2.sum_reducedForm_ncard_le Y)
    have hmul : (H + 1) * (S + 1) ≤ (H + 1) * (510 * good.card) := by
      have hbad_eq : (H + 1) * good.card + (H + 1) * bad.card =
          (H + 1) * (PP_Odd_R1H2R2H2.sqfSet Y).card := by
        rw [← mul_add, hpart]
      have h510m : 510 * ((H + 1) * bad.card) ≤
          510 * ∑ D ∈ PP_Odd_R1H2R2H2.sqfSet Y,
            {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard :=
        Nat.mul_le_mul_left 510 hmarkov
      have hbad510 : 510 * ((H + 1) * good.card) + 510 * ((H + 1) * bad.card) =
          510 * (H + 1) * (PP_Odd_R1H2R2H2.sqfSet Y).card := by
        linarith only [hbad_eq]
      linarith only [hineq, hbad510, h510m]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos H)
  -- For each D ∈ good, choose a witness m(D) from hf and map D ↦ (D * m(D)^2 + 1) / 24.
  have hY_ge : 638876 ≤ Y := by omega
  have hR_sq : R ^ 2 ≤ Y := by rw [sq]; exact Nat.sqrt_le Y
  have hY_lt_R : Y < (R + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt Y
  have hR_ge : 799 ≤ R := by nlinarith only [hY_ge, hY_lt_R]
  have hsize : Y * (12 * H + 2) ^ 2 + 1 ≤ 24 * S ^ 2 := by
    have h5H : 5 * H ≤ 14 * R := by omega
    have h7Y : 7 * Y ≤ S := by omega
    have h25 : 25 * (12 * H + 2) ^ 2 ≤ (168 * R + 10) ^ 2 := by nlinarith only [h5H]
    have h168 : (168 * R + 10) ^ 2 ≤ 29399 * Y := by
      have hRY : R ≤ Y := by nlinarith only [hR_sq, hR_ge]
      nlinarith only [hR_sq, hR_ge, hY_ge, hRY]
    have h25b : 25 * (12 * H + 2) ^ 2 ≤ 29399 * Y := h25.trans h168
    have hS2 : 49 * Y ^ 2 ≤ S ^ 2 := by nlinarith only [h7Y]
    have h29400 : 25 * (Y * (12 * H + 2) ^ 2 + 1) ≤ 25 * (24 * S ^ 2) := by
      have hY1 : 25 ≤ Y * Y := by nlinarith only [hY_ge]
      nlinarith only [h25b, hS2, hY1]
    omega
  have hchoice : ∀ D : ℕ, D ∈ good →
      ∃ m : ℕ, m.Coprime 6 ∧ m ≤ 12 * h D + 2 ∧ f ((D * m ^ 2 + 1) / 24) := by
    intro D hD
    have hsq := PP_Odd_R1H2R2H2.mem_sqfSet.1 (Finset.mem_filter.1 hD).1
    exact hf D (by omega) hsq.2.2.1 hsq.2.2.2
  let mOf : ℕ → ℕ := fun D => if hD : D ∈ good then (hchoice D hD).choose else 1
  let img : ℕ → ℕ := fun D => (D * (mOf D) ^ 2 + 1) / 24
  have hm_spec : ∀ D, (hD : D ∈ good) →
      (mOf D).Coprime 6 ∧ mOf D ≤ 12 * h D + 2 ∧ f (img D) := by
    intro D hD
    simpa [mOf, img, hD] using (hchoice D hD).choose_spec
  have hmaps : ∀ D ∈ good, img D ∈ {n : ℕ | (n : ℝ) ≤ x ∧ f n} := by
    intro D hD
    obtain ⟨_, hmle, hfm⟩ := hm_spec D hD
    have hDf := Finset.mem_filter.1 hD
    have hsq := PP_Odd_R1H2R2H2.mem_sqfSet.1 hDf.1
    have hle_X : img D ≤ X := by
      dsimp [img]
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 24)]
      have hmH : mOf D ≤ 12 * H + 2 := by omega
      have hDm : D * (mOf D) ^ 2 + 1 ≤ Y * (12 * H + 2) ^ 2 + 1 := by
        have h1 : (mOf D) ^ 2 ≤ (12 * H + 2) ^ 2 := Nat.pow_le_pow_left hmH 2
        have h2 := Nat.mul_le_mul hsq.2.1 h1
        omega
      omega
    exact ⟨(show (img D : ℝ) ≤ (X : ℝ) by exact_mod_cast hle_X).trans hX_le, hfm⟩
  have hinj : Set.InjOn img (good : Set ℕ) := by
    intro D₁ h1 D₂ h2 heq
    have hs1 := PP_Odd_R1H2R2H2.mem_sqfSet.1 (Finset.mem_filter.1 h1).1
    have hs2 := PP_Odd_R1H2R2H2.mem_sqfSet.1 (Finset.mem_filter.1 h2).1
    obtain ⟨hc1, _, _⟩ := hm_spec D₁ h1
    obtain ⟨hc2, _, _⟩ := hm_spec D₂ h2
    have hd1 := PP_Odd_R1H2R2H2.dvd_24_of_mod24_23 hs1.2.2.2 hc1
    have hd2 := PP_Odd_R1H2R2H2.dvd_24_of_mod24_23 hs2.2.2.2 hc2
    have hmul : D₁ * (mOf D₁) ^ 2 + 1 = D₂ * (mOf D₂) ^ 2 + 1 := by
      calc
        D₁ * (mOf D₁) ^ 2 + 1 = 24 * img D₁ := (Nat.mul_div_cancel' hd1).symm
        _ = 24 * img D₂ := by rw [heq]
        _ = D₂ * (mOf D₂) ^ 2 + 1 := Nat.mul_div_cancel' hd2
    have hm1_ne : mOf D₁ ≠ 0 := by
      intro h0
      rw [h0] at hc1
      simp at hc1
    have hm2_ne : mOf D₂ ≠ 0 := by
      intro h0
      rw [h0] at hc2
      simp at hc2
    exact PP_Odd_R1H2R2H2.eq_of_squarefree_mul_sq_eq hs1.2.2.1 hs2.2.2.1 hm1_ne hm2_ne (by omega)
  have hfin_target : {n : ℕ | (n : ℝ) ≤ x ∧ f n}.Finite := by
    refine (Set.finite_Iic X).subset ?_
    intro n hn
    exact (Nat.le_floor_iff hx0).2 hn.1
  have hcard_le : good.card ≤ {n : ℕ | (n : ℝ) ≤ x ∧ f n}.ncard := by
    have hsub : ((good.image img : Finset ℕ) : Set ℕ) ⊆ {n : ℕ | (n : ℝ) ≤ x ∧ f n} := by
      intro n hn
      rcases Finset.mem_image.1 hn with ⟨D, hD, rfl⟩
      exact hmaps D hD
    calc
      good.card = (good.image img).card := (Finset.card_image_of_injOn hinj).symm
      _ = ((good.image img : Finset ℕ) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ {n : ℕ | (n : ℝ) ≤ x ∧ f n}.ncard := Set.ncard_le_ncard hsub hfin_target
  have hsqrt_le : Real.sqrt x ≤ (S + 1 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hX1 : (X + 1 : ℝ) ≤ ((S + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hX_lt_S
    push_cast at hX1 ⊢
    linarith
  have hcast : ((S + 1 : ℕ) : ℝ) ≤ 510 * ({n : ℕ | (n : ℝ) ≤ x ∧ f n}.ncard : ℝ) := by
    exact_mod_cast hgood_bound.trans (Nat.mul_le_mul_left 510 hcard_le)
  push_cast at hcast
  linarith
