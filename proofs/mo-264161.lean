import OMAStatements.S_mo_264161
import Mathlib

theorem W246_part1 (n t : ℕ) (hn : 13 ≤ n) (B : Finset (ZMod n)ˣ)
    (hB : OMA.S_mo_264161.Avoids n t B)
    (q L : ℕ) (hq : 2 ≤ q) (hcop : q.Coprime n) (hqL : q ^ L ≤ t) :
    (L + 1) * B.card ≤ n.totient := by
  have : NeZero n := ⟨by omega⟩
  set u : (ZMod n)ˣ := ZMod.unitOfCoprime q hcop with hu
  let S : ℕ → Finset (ZMod n)ˣ := fun i => B.image (fun b => b * u ^ i)
  have hcard : ∀ i, (S i).card = B.card := fun i =>
    Finset.card_image_of_injective _ (mul_left_injective _)
  have key : ∀ i j, i < j → j ≤ L → Disjoint (S i) (S j) := by
    intro i j hij hjL
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b2, hb2, h⟩ := Finset.mem_image.1 hx'
    have h2 : b1 = b2 * u ^ (j - i) := by
      apply mul_right_cancel (b := u ^ i)
      rw [← h, mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
    have hr2 : 2 ≤ q ^ (j - i) := le_trans hq (Nat.le_self_pow (by omega) q)
    have hrt : q ^ (j - i) ≤ t := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hqL
    apply hB b1 hb1 b2 hb2 (q ^ (j - i)) hr2 hrt
    rw [h2, Units.val_mul, Units.val_pow_eq_pow_val, hu, ZMod.coe_unitOfCoprime, Nat.cast_pow,
      mul_comm]
  have hdisj : ∀ i ∈ Finset.range (L+1), ∀ j ∈ Finset.range (L+1), i ≠ j →
      Disjoint (S i) (S j) := by
    intro i hi j hj hij
    simp only [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h (by omega)
    · exact (key j i h (by omega)).symm
  have hsub : (Finset.range (L+1)).biUnion S ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_univ, ZMod.card_units_eq_totient] at this
  simpa [hcard] using this

theorem W246_primes (K : ℕ) (hK : 1 ≤ K) : ∃ P0 : Finset ℕ, (∀ p ∈ P0, p.Prime) ∧
    ∏ p ∈ P0, (1 - 1 / (p:ℝ)) < 1 / K := by
  have hns := not_summable_one_div_on_primes
  have : ∃ m, Real.log K <
      ∑ i ∈ Finset.range m, Set.indicator {p | p.Prime} (fun n : ℕ => (1:ℝ)/n) i := by
    by_contra hc
    push Not at hc
    exact hns (summable_of_sum_range_le
      (fun n => Set.indicator_nonneg (fun p _ => by positivity) n) hc)
  obtain ⟨m, hm⟩ := this
  refine ⟨(Finset.range m).filter Nat.Prime, fun p hp => (Finset.mem_filter.1 hp).2, ?_⟩
  have hsum : ∑ i ∈ Finset.range m, Set.indicator {p | p.Prime} (fun n : ℕ => (1:ℝ)/n) i
      = ∑ p ∈ (Finset.range m).filter Nat.Prime, (1:ℝ)/p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp [Set.indicator_apply]
  rw [hsum] at hm
  calc ∏ p ∈ (Finset.range m).filter Nat.Prime, (1 - 1/(p:ℝ))
      ≤ ∏ p ∈ (Finset.range m).filter Nat.Prime, Real.exp (-(1/(p:ℝ))) := by
        apply Finset.prod_le_prod
        · intro p hp
          have := (Finset.mem_filter.1 hp).2.two_le
          have : (2:ℝ) ≤ p := by exact_mod_cast this
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
        · intro p _; have := Real.add_one_le_exp (-(1/(p:ℝ))); linarith
    _ = Real.exp (-(∑ p ∈ (Finset.range m).filter Nat.Prime, (1:ℝ)/p)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < Real.exp (-(Real.log K)) := Real.exp_lt_exp.2 (by linarith)
    _ = 1 / K := by
        rw [Real.exp_neg, Real.exp_log (by exact_mod_cast hK)]; simp

theorem W246_tot (n : ℕ) (P0 : Finset ℕ) (hsub : P0 ⊆ n.primeFactors) :
    (n.totient : ℝ) ≤ n * ∏ p ∈ P0, (1 - 1/(p:ℝ)) := by
  have h := Nat.totient_eq_mul_prod_factors n
  have h' : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) h
    push_cast at this
    exact this
  rw [h', ← Finset.prod_sdiff hsub]
  have hf : ∀ p ∈ n.primeFactors, 0 ≤ 1 - (p:ℝ)⁻¹ ∧ 1 - (p:ℝ)⁻¹ ≤ 1 := by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast this
    constructor
    · rw [sub_nonneg]; apply inv_le_one_of_one_le₀; linarith
    · have : 0 ≤ (p:ℝ)⁻¹ := by positivity
      linarith
  have h1 : ∏ p ∈ n.primeFactors \ P0, (1 - (p:ℝ)⁻¹) ≤ 1 :=
    Finset.prod_le_one (fun p hp => (hf p (Finset.sdiff_subset hp)).1)
      (fun p hp => (hf p (Finset.sdiff_subset hp)).2)
  have h0 : 0 ≤ ∏ p ∈ P0, (1 - (p:ℝ)⁻¹) := Finset.prod_nonneg (fun p hp => (hf p (hsub hp)).1)
  simp only [one_div]
  have hn0 : (0:ℝ) ≤ n := by positivity
  calc (n:ℝ) * ((∏ p ∈ n.primeFactors \ P0, (1 - (p:ℝ)⁻¹)) * ∏ p ∈ P0, (1 - (p:ℝ)⁻¹))
      ≤ n * (1 * ∏ p ∈ P0, (1 - (p:ℝ)⁻¹)) := by gcongr
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_264161.main := by
  refine ⟨fun n t hn _ _ B hB q L hq hcop hqL => W246_part1 n t hn B hB q L hq hcop hqL, ?_⟩
  intro K
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨0, fun n _ _ B _ _ => by simp⟩
  obtain ⟨P0, hP, hprod⟩ := W246_primes K hK
  set Q := P0.sup id with hQ
  refine ⟨2 * K * (Q ^ K + 3) + 13, ?_⟩
  intro n hN hn B ht hB
  have : NeZero n := ⟨by omega⟩
  have hBc : B.card ≤ n.totient := by
    have := Finset.card_le_univ B
    rwa [ZMod.card_units_eq_totient] at this
  have htn : n.totient ≤ n := Nat.totient_le n
  by_cases hsmall : n.totient * K ≤ n
  · calc K * B.card ≤ K * n.totient := Nat.mul_le_mul_left _ hBc
      _ = n.totient * K := mul_comm _ _
      _ ≤ n := hsmall
  push Not at hsmall
  have hex : ∃ p ∈ P0, p ∉ n.primeFactors := by
    by_contra hc
    push Not at hc
    have h1 := W246_tot n P0 hc
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2 : (n:ℝ) * ∏ p ∈ P0, (1 - 1/(p:ℝ)) < n * (1 / K) :=
      mul_lt_mul_of_pos_left hprod hn0
    have h3 : ((n.totient * K : ℕ) : ℝ) > n := by exact_mod_cast hsmall
    push_cast at h3
    have hK' : (0:ℝ) < K := by exact_mod_cast hK
    have : (n.totient:ℝ) < n / K := by rw [mul_one_div] at h2; linarith
    rw [lt_div_iff₀ hK'] at this
    linarith
  obtain ⟨p, hpP, hpn⟩ := hex
  have hpp := hP p hpP
  have hpdvd : ¬ p ∣ n := fun h => hpn (Nat.mem_primeFactors.2 ⟨hpp, h, by omega⟩)
  have hcop : p.Coprime n := (Nat.Prime.coprime_iff_not_dvd hpp).2 hpdvd
  have hpQ : p ≤ Q := Finset.le_sup (f := id) hpP
  have hpow : p ^ K ≤ Q ^ K := Nat.pow_le_pow_left hpQ K
  have hphi : 2 * (Q ^ K + 3) < n.totient := by
    by_contra hc
    push Not at hc
    have : n.totient * K ≤ 2 * (Q ^ K + 3) * K := Nat.mul_le_mul_right K hc
    nlinarith
  have hqL : p ^ K ≤ n.totient / 2 - 2 := by omega
  have := W246_part1 n (n.totient / 2 - 2) hn B hB p K hpp.two_le hcop hqL
  nlinarith
