import OMAReductions.R_oeis_a330718_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.P_oeis_a330718_R1_H3_R1_H2_R1_H1

open Finset

private def padicGe (p : ℕ) (k : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ k ≤ padicValRat p x

private lemma padicGe_zero (p : ℕ) (k : ℤ) : padicGe p k 0 := Or.inl rfl

private lemma padicGe_of_le {p : ℕ} {k₁ k₂ : ℤ} {x : ℚ} (hle : k₁ ≤ k₂)
    (hx : padicGe p k₂ x) : padicGe p k₁ x := by
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (hle.trans hx)

private lemma padicGe_neg {p : ℕ} {k : ℤ} {x : ℚ} (hx : padicGe p k x) :
    padicGe p k (-x) := by
  rcases hx with rfl | hx
  · simp [padicGe]
  · right
    simpa [padicValRat.neg] using hx

private lemma padicGe_add {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : padicGe p k x) (hy : padicGe p k y) : padicGe p k (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  right
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · simp at hxy
  · simpa using hy
  · simpa using hx
  · exact (le_min hx hy).trans (padicValRat.min_le_padicValRat_add hxy)

private lemma padicGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : padicGe p k x) (hy : padicGe p k y) : padicGe p k (x - y) := by
  rw [sub_eq_add_neg]
  exact padicGe_add hx (padicGe_neg hy)

private lemma padicGe_sum {α : Type*} {p : ℕ} [Fact p.Prime] {k : ℤ}
    (s : Finset α) (f : α → ℚ) (hf : ∀ a ∈ s, padicGe p k (f a)) :
    padicGe p k (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicGe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact padicGe_add (hf a (by simp)) (ih (fun b hb => hf b (by simp [hb])))

private lemma padicGe_mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {x y : ℚ}
    (hx : padicGe p k₁ x) (hy : padicGe p k₂ y) : padicGe p (k₁ + k₂) (x * y) := by
  by_cases hx0 : x = 0
  · simp [hx0, padicGe_zero]
  by_cases hy0 : y = 0
  · simp [hy0, padicGe_zero]
  right
  rcases hx with rfl | hx; · exact absurd rfl hx0
  rcases hy with rfl | hy; · exact absurd rfl hy0
  rw [padicValRat.mul hx0 hy0]
  omega

private lemma padicGe_nat_cast {p : ℕ} [Fact p.Prime] (n : ℕ) : padicGe p 0 (n : ℚ) := by
  by_cases hn : n = 0
  · simp [hn, padicGe_zero]
  right
  rw [padicValRat.of_nat]
  exact Nat.cast_nonneg _

private lemma padicGe_int_cast {p : ℕ} [Fact p.Prime] (z : ℤ) : padicGe p 0 (z : ℚ) := by
  by_cases hz : z = 0
  · simp [hz, padicGe_zero]
  right
  rw [padicValRat.of_int]
  exact Nat.cast_nonneg _

private lemma padicGe_pow {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : padicGe p 0 x) (n : ℕ) :
    padicGe p 0 (x ^ n) := by
  induction n with
  | zero => simpa using padicGe_nat_cast (p := p) 1
  | succ n ih => rw [pow_succ]; simpa using padicGe_mul ih hx

private lemma padicGe_prime {p : ℕ} [Fact p.Prime] : padicGe p 1 (p : ℚ) := by
  have hp : p.Prime := Fact.out
  right
  rw [padicValRat.self hp.one_lt]

private lemma padicGe_prime_pow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    padicGe p (k : ℤ) ((p : ℚ) ^ k) := by
  induction k with
  | zero =>
    right
    simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    exact padicGe_mul ih padicGe_prime

private lemma padicGe_of_mul_prime {p : ℕ} [Fact p.Prime] {k : ℤ} {x : ℚ}
    (h : padicGe p (k + 1) ((p : ℚ) * x)) : padicGe p k x := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  rcases h with h0 | hval
  · exfalso; exact mul_ne_zero hp0 hx h0
  · rw [padicValRat.mul hp0 hx, padicValRat.self hp.one_lt] at hval
    omega

private lemma padicGe_of_mul_unit {p : ℕ} [Fact p.Prime] {k : ℤ} {u x : ℚ}
    (hu0 : u ≠ 0) (huv : padicValRat p u = 0) (h : padicGe p k (u * x)) :
    padicGe p k x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  rcases h with h0 | hval
  · exfalso; exact mul_ne_zero hu0 hx h0
  · rw [padicValRat.mul hu0 hx, huv, zero_add] at hval
    exact hval

private lemma padicValRat_nat_eq_zero {p n : ℕ} [Fact p.Prime] (hn : ¬ p ∣ n) :
    padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn, Nat.cast_zero]

private lemma padicGe_inv_nat {p n : ℕ} [Fact p.Prime] (hn : ¬ p ∣ n) :
    padicGe p 0 ((n : ℚ)⁻¹) := by
  have hn0 : (n : ℚ) ≠ 0 := by
    intro h
    have : n = 0 := by exact_mod_cast h
    exact hn (this ▸ dvd_zero p)
  right
  rw [padicValRat.inv, padicValRat_nat_eq_zero hn, neg_zero]

private lemma padicGe_div_nat {p n : ℕ} [Fact p.Prime] {k : ℤ} {x : ℚ}
    (hx : padicGe p k x) (hn : ¬ p ∣ n) : padicGe p k (x / (n : ℚ)) := by
  rw [div_eq_mul_inv]
  simpa using padicGe_mul hx (padicGe_inv_nat hn)

private lemma padicGe_of_dvd_int {p : ℕ} [Fact p.Prime] {z : ℤ} (h : (p : ℤ) ∣ z) :
    padicGe p 1 (z : ℚ) := by
  rcases h with ⟨c, rfl⟩
  rw [Int.cast_mul, Int.cast_natCast]
  simpa using padicGe_mul padicGe_prime (padicGe_int_cast c)

private lemma padicGe_iff_pow_dvd_num {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (x : ℚ) :
    padicGe p (k : ℤ) x ↔ (p : ℤ) ^ k ∣ x.num := by
  have hp : p.Prime := Fact.out
  by_cases hx : x = 0
  · subst hx
    simp [padicGe]
  have hn0 : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  have hval : padicValRat p x = (padicValNat p x.num.natAbs : ℤ) - (padicValNat p x.den : ℤ) := by
    nth_rewrite 1 [← Rat.num_div_den x]
    rw [padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr hx)
      (by exact_mod_cast x.den_nz), padicValRat.of_int, padicValRat.of_nat]
    rfl
  constructor
  · intro h
    rcases h with rfl | h
    · exact absurd rfl hx
    rw [hval] at h
    have hge : k ≤ padicValNat p x.num.natAbs := by omega
    have hd : p ^ k ∣ x.num.natAbs := (padicValNat_dvd_iff_le hn0).mpr hge
    have hd' : ((p ^ k : ℕ) : ℤ) ∣ x.num := by
      have := Int.natCast_dvd.mpr hd
      simpa using this
    simpa using hd'
  · intro h
    right
    rw [hval]
    have hdNat : p ^ k ∣ x.num.natAbs := by
      have h' : ((p ^ k : ℕ) : ℤ) ∣ x.num := by simpa using h
      exact Int.natCast_dvd.mp h'
    have hpn : p ∣ x.num.natAbs := (dvd_pow_self p hk.ne').trans hdNat
    have hpd : ¬ p ∣ x.den := by
      intro hdiv
      have hg : p ∣ x.num.natAbs.gcd x.den := Nat.dvd_gcd hpn hdiv
      rw [show x.num.natAbs.gcd x.den = 1 from x.reduced] at hg
      exact hp.not_dvd_one hg
    rw [padicValNat.eq_zero_of_not_dvd hpd, Nat.cast_zero, sub_zero]
    exact_mod_cast (padicValNat_dvd_iff_le hn0).mp hdNat

private lemma not_dvd_of_mem_Icc {p r : ℕ} (hr : r ∈ Icc 1 (p - 1)) : ¬ p ∣ r := by
  have hr' := mem_Icc.mp hr
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

private lemma prime_mod_two_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : p % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
  · exfalso
    have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega
  · exact h1

private lemma choose_pred_add (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n - 1).choose (k - 1) + (n - 1).choose k = n.choose k := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k => exact (Nat.choose_succ_succ n k).symm

private lemma mul_choose_eq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * n.choose k = n * (n - 1).choose (k - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k => simpa [mul_comm] using (Nat.add_one_mul_choose_eq n k).symm

private lemma int_dvd_sub_of_emod_eq {m a b : ℤ} (h : a % m = b % m) : m ∣ a - b :=
  Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h, sub_self, Int.zero_emod])

private lemma sum_inv_sq_padicGe_one {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    padicGe p 1 (∑ r ∈ Icc 1 (p - 1), ((r : ℚ) ^ 2)⁻¹) := by
  have hp : p.Prime := Fact.out
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  set S := ∑ r ∈ Icc 1 (p - 1), ((r : ℚ) ^ 2)⁻¹
  let f : ℕ → ℕ := fun r => (2 * r) % p
  have hf_mem : ∀ r ∈ Icc 1 (p - 1), f r ∈ Icc 1 (p - 1) := by
    intro r hr
    have hr' := mem_Icc.mp hr
    have hlt : f r < p := Nat.mod_lt _ hp.pos
    have hpos : 0 < f r := by
      by_contra h0
      dsimp only [f] at h0
      have hdiv : p ∣ 2 * r := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.dvd_mul.mp hdiv with h2 | hrp
      · exact hp2 h2
      · exact not_dvd_of_mem_Icc hr hrp
    exact mem_Icc.mpr ⟨hpos, by omega⟩
  have hf_inj : Set.InjOn f (Icc 1 (p - 1) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    have hmod : (2 * a) % p = (2 * b) % p := hab
    have hdvd : (p : ℤ) ∣ (2 : ℤ) * ((a : ℤ) - (b : ℤ)) := by
      have hmodz : (2 * (a : ℤ)) % (p : ℤ) = (2 * (b : ℤ)) % (p : ℤ) := by exact_mod_cast hmod
      have hsub := int_dvd_sub_of_emod_eq hmodz
      simpa [mul_sub] using hsub
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpz.dvd_or_dvd hdvd with h2 | habp
    · exact absurd (Int.natCast_dvd_natCast.mp h2) hp2
    · obtain ⟨k, hk⟩ := habp
      have h1 : -(p : ℤ) < (a : ℤ) - (b : ℤ) := by omega
      have h2 : (a : ℤ) - (b : ℤ) < (p : ℤ) := by omega
      rw [hk] at h1 h2
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      omega
  have hf_bij : Set.BijOn f (Icc 1 (p - 1)) (Icc 1 (p - 1)) := by
    refine ⟨hf_mem, hf_inj, ?_⟩
    have hcard : (Finset.image f (Icc 1 (p - 1))).card = (Icc 1 (p - 1)).card :=
      Finset.card_image_of_injOn hf_inj
    have hsub : Finset.image f (Icc 1 (p - 1)) ⊆ Icc 1 (p - 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
      exact hf_mem r hr
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro y hy
    rw [← heq] at hy
    rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩
  have hS_eq : S = ∑ r ∈ Icc 1 (p - 1), ((f r : ℚ) ^ 2)⁻¹ := by
    symm
    refine Finset.sum_bij (fun r _ => f r) hf_mem (fun a ha b hb h => hf_inj ha hb h) ?_ (fun _ _ => rfl)
    intro y hy
    rcases hf_bij.2.2 hy with ⟨r, hr, hfr⟩
    exact ⟨r, hr, hfr⟩
  have hdiff : padicGe p 1 ((4 : ℚ)⁻¹ * S - S) := by
    have h1 : (4 : ℚ)⁻¹ * S - S =
        ∑ r ∈ Icc 1 (p - 1), (((2 * (r : ℚ)) ^ 2)⁻¹ - ((f r : ℚ) ^ 2)⁻¹) := by
      nth_rewrite 2 [hS_eq]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [h1]
    apply padicGe_sum
    intro r hr
    have hr0 : (r : ℚ) ≠ 0 := by
      have := (mem_Icc.mp hr).1
      exact_mod_cast (by omega : r ≠ 0)
    have hfr_mem := hf_mem r hr
    have hfr0 : (f r : ℚ) ≠ 0 := by
      have := (mem_Icc.mp hfr_mem).1
      exact_mod_cast (by omega : f r ≠ 0)
    have hterm : ((2 * (r : ℚ)) ^ 2)⁻¹ - ((f r : ℚ) ^ 2)⁻¹ =
        (((f r : ℤ) ^ 2 - (2 * (r : ℤ)) ^ 2 : ℤ) : ℚ) / (((4 * r ^ 2 * (f r) ^ 2 : ℕ) : ℚ)) := by
      push_cast
      field_simp
      ring
    rw [hterm]
    have hdvd_num : (p : ℤ) ∣ (f r : ℤ) ^ 2 - (2 * (r : ℤ)) ^ 2 := by
      have hmod : (f r : ℤ) % (p : ℤ) = (2 * (r : ℤ)) % (p : ℤ) := by
        have h1 : (f r : ℤ) = (2 * (r : ℤ)) % (p : ℤ) := by exact_mod_cast rfl
        rw [h1, Int.emod_emod]
      have hbase : (p : ℤ) ∣ (f r : ℤ) - 2 * (r : ℤ) := int_dvd_sub_of_emod_eq hmod
      have hfac : (f r : ℤ) ^ 2 - (2 * (r : ℤ)) ^ 2 =
          ((f r : ℤ) - 2 * (r : ℤ)) * ((f r : ℤ) + 2 * (r : ℤ)) := by ring
      rw [hfac]
      exact dvd_mul_of_dvd_left hbase _
    have hndvd_den : ¬ p ∣ 4 * r ^ 2 * (f r) ^ 2 := by
      intro h
      rcases hp.dvd_mul.mp h with h1 | hfr
      · rcases hp.dvd_mul.mp h1 with h4 | hr2
        · exact hp2 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4))
        · exact not_dvd_of_mem_Icc hr (hp.dvd_of_dvd_pow hr2)
      · exact not_dvd_of_mem_Icc hfr_mem (hp.dvd_of_dvd_pow hfr)
    exact padicGe_div_nat (padicGe_of_dvd_int hdvd_num) hndvd_den
  have hrewrite : (4 : ℚ)⁻¹ * S - S = (-(3 : ℚ) / 4) * S := by ring
  rw [hrewrite] at hdiff
  apply padicGe_of_mul_unit (u := -(3 : ℚ) / 4) (by norm_num) ?_ hdiff
  rw [neg_div, padicValRat.neg, padicValRat.div (by norm_num) (by norm_num)]
  change padicValRat p ((3 : ℕ) : ℚ) - padicValRat p ((4 : ℕ) : ℚ) = 0
  have hp4 : ¬ p ∣ 4 := fun h => hp2 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))
  rw [padicValRat_nat_eq_zero hp3, padicValRat_nat_eq_zero hp4, sub_zero]

private lemma wolstenholme_shifted {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (t : ℕ) :
    padicGe p 2 (∑ r ∈ Icc 1 (p - 1), ((p * t + r : ℕ) : ℚ)⁻¹) := by
  have hp : p.Prime := Fact.out
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  set S := ∑ r ∈ Icc 1 (p - 1), ((p * t + r : ℕ) : ℚ)⁻¹
  have hS_rev : S = ∑ r ∈ Icc 1 (p - 1), ((p * t + (p - r) : ℕ) : ℚ)⁻¹ := by
    symm
    refine Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr; have := mem_Icc.mp hr; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb h; have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega
    · intro y hy; have := mem_Icc.mp hy; exact ⟨p - y, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have h2S : (2 : ℚ) * S = (p : ℚ) * ((2 * t + 1 : ℕ) : ℚ) *
      ∑ r ∈ Icc 1 (p - 1), (((p * t + r : ℕ) * (p * t + (p - r) : ℕ) : ℕ) : ℚ)⁻¹ := by
    calc (2 : ℚ) * S = S + S := by ring
      _ = ∑ r ∈ Icc 1 (p - 1), (((p * t + r : ℕ) : ℚ)⁻¹ + ((p * t + (p - r) : ℕ) : ℚ)⁻¹) := by
            nth_rewrite 2 [hS_rev]; rw [← Finset.sum_add_distrib]
      _ = (p : ℚ) * ((2 * t + 1 : ℕ) : ℚ) *
            ∑ r ∈ Icc 1 (p - 1), (((p * t + r : ℕ) * (p * t + (p - r) : ℕ) : ℕ) : ℚ)⁻¹ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r hr
            have hr' := mem_Icc.mp hr
            have h1 : ((p * t + r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p * t + r ≠ 0)
            have h2 : ((p * t + (p - r) : ℕ) : ℚ) ≠ 0 := by
              exact_mod_cast (by omega : p * t + (p - r) ≠ 0)
            have hsum_nat : (p * t + r) + (p * t + (p - r)) = p * (2 * t + 1) := by
              zify [show r ≤ p by omega]; ring
            have hsum_q : ((p * t + r : ℕ) : ℚ) + ((p * t + (p - r) : ℕ) : ℚ) =
                (p : ℚ) * ((2 * t + 1 : ℕ) : ℚ) := by exact_mod_cast hsum_nat
            rw [Nat.cast_mul]
            field_simp
            linarith
  have hinner : padicGe p 1
      (∑ r ∈ Icc 1 (p - 1), (((p * t + r : ℕ) * (p * t + (p - r) : ℕ) : ℕ) : ℚ)⁻¹) := by
    have hsum_diff : padicGe p 1
        ((∑ r ∈ Icc 1 (p - 1), (((p * t + r : ℕ) * (p * t + (p - r) : ℕ) : ℕ) : ℚ)⁻¹) +
         (∑ r ∈ Icc 1 (p - 1), ((r : ℚ) ^ 2)⁻¹)) := by
      rw [← Finset.sum_add_distrib]
      apply padicGe_sum
      intro r hr
      have hr' := mem_Icc.mp hr
      have h1 : ((p * t + r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p * t + r ≠ 0)
      have h2 : ((p * t + (p - r) : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (by omega : p * t + (p - r) ≠ 0)
      have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hnum_nat : r ^ 2 + (p * t + r) * (p * t + (p - r)) =
          p * (p * t ^ 2 + p * t + r) := by
        zify [show r ≤ p by omega]
        ring
      have hterm : (((p * t + r : ℕ) * (p * t + (p - r) : ℕ) : ℕ) : ℚ)⁻¹ + ((r : ℚ) ^ 2)⁻¹ =
          ((p : ℚ) * ((p * t ^ 2 + p * t + r : ℕ) : ℚ)) /
          ((((p * t + r) * (p * t + (p - r)) * r ^ 2 : ℕ) : ℚ)) := by
        have hnum_q : (r : ℚ) ^ 2 + ((p * t + r : ℕ) : ℚ) * ((p * t + (p - r) : ℕ) : ℚ) =
            (p : ℚ) * ((p * t ^ 2 + p * t + r : ℕ) : ℚ) := by exact_mod_cast hnum_nat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
        field_simp
        linarith
      rw [hterm]
      have hndvd : ¬ p ∣ (p * t + r) * (p * t + (p - r)) * r ^ 2 := by
        intro h
        rcases hp.dvd_mul.mp h with h12 | hr2
        · rcases hp.dvd_mul.mp h12 with h1' | h2'
          · exact not_dvd_of_mem_Icc hr ((Nat.dvd_add_right (dvd_mul_right p t)).mp h1')
          · have hpr : p ∣ p - r := (Nat.dvd_add_right (dvd_mul_right p t)).mp h2'
            have := Nat.le_of_dvd (by omega) hpr
            omega
        · exact not_dvd_of_mem_Icc hr (hp.dvd_of_dvd_pow hr2)
      have hnum_ge : padicGe p 1 ((p : ℚ) * ((p * t ^ 2 + p * t + r : ℕ) : ℚ)) := by
        simpa only [add_zero] using padicGe_mul padicGe_prime (padicGe_nat_cast (p * t ^ 2 + p * t + r))
      exact padicGe_div_nat hnum_ge hndvd
    have hinv := sum_inv_sq_padicGe_one hp5
    have := padicGe_sub hsum_diff hinv
    simpa using this
  have h2S_ge : padicGe p 2 ((2 : ℚ) * S) := by
    rw [h2S]
    have h1 : padicGe p 1 ((p : ℚ) * ((2 * t + 1 : ℕ) : ℚ)) := by
      simpa only [add_zero] using padicGe_mul (p := p) padicGe_prime (padicGe_nat_cast (2 * t + 1))
    simpa using padicGe_mul h1 hinner
  exact padicGe_of_mul_unit (u := 2) (by norm_num)
    (by simpa using padicValRat_nat_eq_zero hp2) h2S_ge

private lemma sum_inv_sq_half_padicGe_one {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    padicGe p 1 (∑ k ∈ Icc 1 ((p - 1) / 2), ((k : ℚ) ^ 2)⁻¹) := by
  have hp : p.Prime := Fact.out
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hodd : p % 2 = 1 := prime_mod_two_of_ge_five hp hp5
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by omega
  have hsplit : Icc 1 (p - 1) = Icc 1 m ∪ Icc (m + 1) (p - 1) := by
    ext x; simp only [mem_union, mem_Icc]; omega
  have hdisj : Disjoint (Icc 1 m) (Icc (m + 1) (p - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
  have hfull : ∑ r ∈ Icc 1 (p - 1), ((r : ℚ) ^ 2)⁻¹ =
      (∑ k ∈ Icc 1 m, ((k : ℚ) ^ 2)⁻¹) + (∑ k ∈ Icc (m + 1) (p - 1), ((k : ℚ) ^ 2)⁻¹) := by
    rw [hsplit, Finset.sum_union hdisj]
  have hupper : ∑ k ∈ Icc (m + 1) (p - 1), ((k : ℚ) ^ 2)⁻¹ =
      ∑ k ∈ Icc 1 m, (((p - k : ℕ) : ℚ) ^ 2)⁻¹ := by
    symm
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk; have := mem_Icc.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb h; have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega
    · intro y hy; have := mem_Icc.mp hy; exact ⟨p - y, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hdiff : padicGe p 1
      ((∑ k ∈ Icc 1 m, (((p - k : ℕ) : ℚ) ^ 2)⁻¹) - (∑ k ∈ Icc 1 m, ((k : ℚ) ^ 2)⁻¹)) := by
    rw [← Finset.sum_sub_distrib]
    apply padicGe_sum
    intro k hk
    have hk' := mem_Icc.mp hk
    have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p - k ≠ 0)
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hnum : (k : ℚ) ^ 2 - ((p - k : ℕ) : ℚ) ^ 2 =
        (p : ℚ) * ((2 * (k : ℤ) - (p : ℤ) : ℤ) : ℚ) := by
      rw [Nat.cast_sub (by omega : k ≤ p)]; push_cast; ring
    have hterm : (((p - k : ℕ) : ℚ) ^ 2)⁻¹ - ((k : ℚ) ^ 2)⁻¹ =
        ((p : ℚ) * ((2 * (k : ℤ) - (p : ℤ) : ℤ) : ℚ)) / ((((p - k) ^ 2 * k ^ 2 : ℕ) : ℚ)) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      field_simp
      linarith
    rw [hterm]
    have hndvd : ¬ p ∣ (p - k) ^ 2 * k ^ 2 := by
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · have hpk := hp.dvd_of_dvd_pow h1
        have := Nat.le_of_dvd (by omega) hpk; omega
      · have hk'' := hp.dvd_of_dvd_pow h2
        have := Nat.le_of_dvd (by omega) hk''; omega
    have hnum_ge : padicGe p 1 ((p : ℚ) * ((2 * (k : ℤ) - (p : ℤ) : ℤ) : ℚ)) := by
      simpa using padicGe_mul padicGe_prime (padicGe_int_cast (2 * (k : ℤ) - (p : ℤ)))
    exact padicGe_div_nat hnum_ge hndvd
  have h2half : (2 : ℚ) * (∑ k ∈ Icc 1 m, ((k : ℚ) ^ 2)⁻¹) =
      (∑ r ∈ Icc 1 (p - 1), ((r : ℚ) ^ 2)⁻¹) -
      ((∑ k ∈ Icc 1 m, (((p - k : ℕ) : ℚ) ^ 2)⁻¹) - (∑ k ∈ Icc 1 m, ((k : ℚ) ^ 2)⁻¹)) := by
    rw [hfull, hupper]; ring
  have hge := padicGe_sub (sum_inv_sq_padicGe_one hp5) hdiff
  rw [← h2half] at hge
  exact padicGe_of_mul_unit (u := 2) (by norm_num)
    (by simpa using padicValRat_nat_eq_zero hp2) hge

private lemma hockey_stick_nat (j n : ℕ) (hj : 1 ≤ j) :
    ∑ k ∈ Icc j n, (k - 1).choose (j - 1) = n.choose j := by
  induction n with
  | zero =>
    have : Icc j 0 = ∅ := by ext x; simp; omega
    rw [this, Finset.sum_empty]
    cases j with
    | zero => omega
    | succ j => simp
  | succ n ih =>
    by_cases hjn : j ≤ n + 1
    · have hIcc : Icc j (n + 1) = insert (n + 1) (Icc j n) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      exact choose_pred_add (n + 1) j (by omega) hj
    · have h1 : Icc j (n + 1) = ∅ := by ext x; simp; omega
      rw [h1, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]

private lemma hockey_stick_identity (n : ℕ) (x : ℚ) :
    ∑ k ∈ Icc 1 n, ((1 + x) ^ k - 1) / (k : ℚ) =
    ∑ j ∈ Icc 1 n, (x ^ j / (j : ℚ)) * (n.choose j : ℚ) := by
  have hexp : ∀ k ∈ Icc 1 n, ((1 + x) ^ k - 1) / (k : ℚ) =
      ∑ j ∈ Icc 1 k, (x ^ j / (j : ℚ)) * (((k - 1).choose (j - 1) : ℕ) : ℚ) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hbin : (1 + x) ^ k = ∑ j ∈ range (k + 1), (k.choose j : ℚ) * x ^ j := by
      rw [add_comm, add_pow]
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_comm]
    have hsplit : range (k + 1) = insert 0 (Icc 1 k) := by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hbin, hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_left]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_Icc.mp hj
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have hch_q : (j : ℚ) * (k.choose j : ℚ) = (k : ℚ) * (((k - 1).choose (j - 1) : ℕ) : ℚ) := by
      exact_mod_cast mul_choose_eq k j hk1 hj'.1
    field_simp
    linear_combination x ^ j * hch_q
  calc ∑ k ∈ Icc 1 n, ((1 + x) ^ k - 1) / (k : ℚ)
      = ∑ k ∈ Icc 1 n, ∑ j ∈ Icc 1 k, (x ^ j / (j : ℚ)) * (((k - 1).choose (j - 1) : ℕ) : ℚ) :=
          Finset.sum_congr rfl hexp
    _ = ∑ j ∈ Icc 1 n, ∑ k ∈ Icc j n, (x ^ j / (j : ℚ)) * (((k - 1).choose (j - 1) : ℕ) : ℚ) := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro p hp
            simp only [mem_sigma, mem_Icc] at hp ⊢
            omega
          · intro a _ b _ h
            cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl
          · intro q hq
            simp only [mem_sigma, mem_Icc] at hq
            refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
            simp only [mem_sigma, mem_Icc]; omega
    _ = ∑ j ∈ Icc 1 n, (x ^ j / (j : ℚ)) * (n.choose j : ℚ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.mul_sum]
          congr 1
          have := hockey_stick_nat j n (mem_Icc.mp hj).1
          exact_mod_cast this

private lemma q2_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ((p : ℤ) : ℚ) * ((((2 ^ (p - 1) - 1 : ℕ) / p : ℕ) : ℚ)) = (2 : ℚ) ^ (p - 1) - 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
    have hcop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr hp2).symm
    have hferm : 2 ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_totient hcop |> fun h => by
      simpa [Nat.totient_prime hp] using h
    have hge : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    exact (Nat.modEq_iff_dvd' hge).mp hferm.symm
  have hmul : p * ((2 ^ (p - 1) - 1) / p) = 2 ^ (p - 1) - 1 := Nat.mul_div_cancel' hdvd
  have hq : (p : ℚ) * ((((2 ^ (p - 1) - 1) / p : ℕ) : ℚ)) = ((2 ^ (p - 1) - 1 : ℕ) : ℚ) := by
    exact_mod_cast hmul
  rw [Int.cast_natCast, hq, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
  simp

private lemma identity_A {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    padicGe p 2 (((2 : ℚ) ^ p - 2) / (p : ℚ) + ∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hhs := hockey_stick_identity (p - 1) 1
  simp only [show (1 : ℚ) + 1 = 2 by norm_num, one_pow, one_div] at hhs
  have hsplit_lhs : ∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) =
      (∑ r ∈ Icc 1 (p - 1), ((2 : ℚ) ^ r - 1) / (r : ℚ)) +
      (∑ r ∈ Icc 1 (p - 1), (r : ℚ)⁻¹) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hsplit_choose : ∑ j ∈ Icc 1 (p - 1), (j : ℚ)⁻¹ * (((p - 1).choose j : ℕ) : ℚ) =
      (∑ j ∈ Icc 1 (p - 1), (j : ℚ)⁻¹ * (p.choose j : ℚ)) -
      (∑ j ∈ Icc 1 (p - 1), (j : ℚ)⁻¹ * (((p - 1).choose (j - 1) : ℕ) : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_Icc.mp hj
    have hch_q : (((p - 1).choose (j - 1) : ℕ) : ℚ) + (((p - 1).choose j : ℕ) : ℚ) =
        (p.choose j : ℚ) := by exact_mod_cast choose_pred_add p j (by omega) hj'.1
    rw [← hch_q]; ring
  have hsecond : ∑ j ∈ Icc 1 (p - 1), (j : ℚ)⁻¹ * (((p - 1).choose (j - 1) : ℕ) : ℚ) =
      ((2 : ℚ) ^ p - 2) / (p : ℚ) := by
    have h1 : ∀ j ∈ Icc 1 (p - 1), (j : ℚ)⁻¹ * (((p - 1).choose (j - 1) : ℕ) : ℚ) =
        (p.choose j : ℚ) / (p : ℚ) := by
      intro j hj
      have hj' := mem_Icc.mp hj
      have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hch_q : (j : ℚ) * (p.choose j : ℚ) = (p : ℚ) * (((p - 1).choose (j - 1) : ℕ) : ℚ) := by
        exact_mod_cast mul_choose_eq p j (by omega) hj'.1
      field_simp
      linarith
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
    congr 1
    have hbin : ∑ j ∈ range (p + 1), (p.choose j : ℚ) = (2 : ℚ) ^ p := by
      have := Nat.sum_range_choose p
      exact_mod_cast this
    have hsp : range (p + 1) = insert 0 (insert p (Icc 1 (p - 1))) := by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)] at hbin
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one] at hbin
    linarith
  have hfirst : padicGe p 2 (∑ j ∈ Icc 1 (p - 1), (j : ℚ)⁻¹ * (p.choose j : ℚ)) := by
    set U := ∑ j ∈ Icc 1 (p - 1), (j : ℚ)⁻¹ * (p.choose j : ℚ)
    have hU_rev : U = ∑ j ∈ Icc 1 (p - 1), ((p - j : ℕ) : ℚ)⁻¹ * (p.choose j : ℚ) := by
      symm
      refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; have := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb h; have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega
      · intro y hy; have := mem_Icc.mp hy; exact ⟨p - y, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hj' := mem_Icc.mp hj
        rw [Nat.choose_symm (by omega : j ≤ p)]
    have h2U : (2 : ℚ) * U = (p : ℚ) ^ 2 *
        ∑ j ∈ Icc 1 (p - 1), (((p - 1).choose (j - 1) : ℕ) : ℚ) / (((j ^ 2 * (p - j) : ℕ) : ℚ)) := by
      calc (2 : ℚ) * U = U + U := by ring
        _ = ∑ j ∈ Icc 1 (p - 1), ((j : ℚ)⁻¹ + ((p - j : ℕ) : ℚ)⁻¹) * (p.choose j : ℚ) := by
              nth_rewrite 2 [hU_rev]; rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
        _ = (p : ℚ) ^ 2 *
              ∑ j ∈ Icc 1 (p - 1), (((p - 1).choose (j - 1) : ℕ) : ℚ) / (((j ^ 2 * (p - j) : ℕ) : ℚ)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j hj
              have hj' := mem_Icc.mp hj
              have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
              have hpj0 : ((p - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p - j ≠ 0)
              have hch_q : (j : ℚ) * (p.choose j : ℚ) = (p : ℚ) * (((p - 1).choose (j - 1) : ℕ) : ℚ) := by
                exact_mod_cast mul_choose_eq p j (by omega) hj'.1
              have hsum_q : ((p - j : ℕ) : ℚ) + (j : ℚ) = (p : ℚ) := by
                exact_mod_cast (by omega : (p - j) + j = p)
              rw [Nat.cast_mul, Nat.cast_pow]
              field_simp
              rw [hsum_q]
              linear_combination (p : ℚ) * hch_q
    have hsum_ge : padicGe p 0
        (∑ j ∈ Icc 1 (p - 1), (((p - 1).choose (j - 1) : ℕ) : ℚ) / (((j ^ 2 * (p - j) : ℕ) : ℚ))) := by
      apply padicGe_sum
      intro j hj
      have hj' := mem_Icc.mp hj
      have hndvd : ¬ p ∣ j ^ 2 * (p - j) := by
        intro h
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact not_dvd_of_mem_Icc hj (hp.dvd_of_dvd_pow h1)
        · have := Nat.le_of_dvd (by omega) h2; omega
      exact padicGe_div_nat (padicGe_nat_cast _) hndvd
    have h2U_ge : padicGe p 2 ((2 : ℚ) * U) := by
      rw [h2U]
      simpa using padicGe_mul (padicGe_prime_pow 2) hsum_ge
    exact padicGe_of_mul_unit (u := 2) (by norm_num)
      (by simpa using padicValRat_nat_eq_zero hp2) h2U_ge
  have hwolst : padicGe p 2 (∑ r ∈ Icc 1 (p - 1), (r : ℚ)⁻¹) := by
    simpa using wolstenholme_shifted hp5 0
  have heq : ((2 : ℚ) ^ p - 2) / (p : ℚ) + ∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) =
      (∑ j ∈ Icc 1 (p - 1), (j : ℚ)⁻¹ * (p.choose j : ℚ)) + (∑ r ∈ Icc 1 (p - 1), (r : ℚ)⁻¹) := by
    rw [hsplit_lhs, hhs, hsplit_choose, hsecond]; ring
  rw [heq]
  exact padicGe_add hfirst hwolst

private lemma choose_pred_mod_prime {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k ≤ p - 1) :
    (p : ℤ) ∣ (((p - 1).choose k : ℕ) : ℤ) - (-1 : ℤ) ^ k := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero => simp
  | succ k ih =>
    have hch : (p - 1).choose k + (p - 1).choose (k + 1) = p.choose (k + 1) :=
      choose_pred_add p (k + 1) hp.one_le (by omega)
    have hdvd_p : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) (by omega)
    have hdvd_z : (p : ℤ) ∣ ((p.choose (k + 1) : ℕ) : ℤ) := by exact_mod_cast hdvd_p
    have ih' := ih (by omega)
    have hrel : ((((p - 1).choose (k + 1) : ℕ) : ℤ) - (-1 : ℤ) ^ (k + 1)) =
        ((p.choose (k + 1) : ℕ) : ℤ) - ((((p - 1).choose k : ℕ) : ℤ) - (-1 : ℤ) ^ k) := by
      have hch_z : (((p - 1).choose k : ℕ) : ℤ) + (((p - 1).choose (k + 1) : ℕ) : ℤ) =
          ((p.choose (k + 1) : ℕ) : ℤ) := by exact_mod_cast hch
      rw [pow_succ]; linarith
    rw [hrel]
    exact dvd_sub hdvd_z ih'

private lemma prod_one_sub_mul_approx {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (s : Finset ℕ) (c : ℕ → ℚ) (hc : ∀ k ∈ s, padicGe p 0 (c k)) :
    padicGe p 3 ((∏ k ∈ s, (1 - (p : ℚ) * c k)) -
      (1 - (p : ℚ) * (∑ k ∈ s, c k) +
        (p : ℚ) ^ 2 * ((∑ k ∈ s, c k) ^ 2 - ∑ k ∈ s, (c k) ^ 2) / 2)) := by
  classical
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  induction s using Finset.induction_on with
  | empty => simp [padicGe_zero]
  | insert a s ha ih =>
    have hca : padicGe p 0 (c a) := hc a (by simp)
    have hcs : ∀ k ∈ s, padicGe p 0 (c k) := fun k hk => hc k (by simp [hk])
    have ih' := ih hcs
    set P := ∏ k ∈ s, (1 - (p : ℚ) * c k)
    set S := ∑ k ∈ s, c k
    set Q := ∑ k ∈ s, (c k) ^ 2
    have hS : padicGe p 0 S := padicGe_sum s c hcs
    have hQ : padicGe p 0 Q := padicGe_sum s (fun k => (c k) ^ 2) (fun k hk => by
      simpa [sq] using padicGe_mul (hcs k hk) (hcs k hk))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hfactor : (1 - (p : ℚ) * c a) * P -
        (1 - (p : ℚ) * (c a + S) + (p : ℚ) ^ 2 * ((c a + S) ^ 2 - ((c a) ^ 2 + Q)) / 2) =
        (1 - (p : ℚ) * c a) * (P - (1 - (p : ℚ) * S + (p : ℚ) ^ 2 * (S ^ 2 - Q) / 2)) -
        (p : ℚ) ^ 3 * (c a * (S ^ 2 - Q)) / 2 := by ring
    rw [hfactor]
    apply padicGe_sub
    · have h1 : padicGe p 0 (1 - (p : ℚ) * c a) :=
        padicGe_sub (padicGe_nat_cast 1) (padicGe_of_le (by decide : (0 : ℤ) ≤ 1)
          (by simpa using padicGe_mul padicGe_prime hca))
      simpa using padicGe_mul h1 ih'
    · have hS2 : padicGe p 0 (S ^ 2 - Q) :=
        padicGe_sub (by simpa [sq] using padicGe_mul hS hS) hQ
      have hnum : padicGe p 3 ((p : ℚ) ^ 3 * (c a * (S ^ 2 - Q))) := by
        have h := padicGe_mul (padicGe_prime_pow 3) (by simpa using padicGe_mul hca hS2)
        simpa using h
      exact padicGe_div_nat hnum hp2

private lemma prod_half_identity {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : ℚ) ^ (p - 1) * (∏ k ∈ Icc 1 ((p - 1) / 2), (1 - (p : ℚ) / (2 * (k : ℚ)))) =
    ∏ k ∈ Icc 1 ((p - 1) / 2), (1 - (p : ℚ) / (k : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := prime_mod_two_of_ge_five hp hp5
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by omega
  have hprod_pos : ∀ k ∈ Icc 1 m, (k : ℚ) ≠ 0 := by
    intro k hk; have := (mem_Icc.mp hk).1; exact_mod_cast (by omega : k ≠ 0)
  have hfac_ne : (∏ k ∈ Icc 1 m, (k : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hprod_pos
  have hL : (∏ k ∈ Icc 1 m, (1 - (p : ℚ) / (2 * (k : ℚ)))) * (2 : ℚ) ^ m * (∏ k ∈ Icc 1 m, (k : ℚ)) =
      (-1 : ℚ) ^ m * (∏ k ∈ Icc 1 m, ((p - 2 * k : ℕ) : ℚ)) := by
    have hcard : (Icc 1 m).card = m := by simp
    calc (∏ k ∈ Icc 1 m, (1 - (p : ℚ) / (2 * (k : ℚ)))) * (2 : ℚ) ^ m * (∏ k ∈ Icc 1 m, (k : ℚ))
        = (∏ k ∈ Icc 1 m, (1 - (p : ℚ) / (2 * (k : ℚ)))) * (∏ k ∈ Icc 1 m, (2 * (k : ℚ))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]; ring
      _ = ∏ k ∈ Icc 1 m, ((1 - (p : ℚ) / (2 * (k : ℚ))) * (2 * (k : ℚ))) := by
            rw [← Finset.prod_mul_distrib]
      _ = ∏ k ∈ Icc 1 m, (-1 : ℚ) * ((p - 2 * k : ℕ) : ℚ) := by
            apply Finset.prod_congr rfl
            intro k hk
            have hk' := mem_Icc.mp hk
            have hk0 := hprod_pos k hk
            rw [Nat.cast_sub (by omega : 2 * k ≤ p), Nat.cast_mul, Nat.cast_ofNat]
            field_simp
            ring
      _ = (-1 : ℚ) ^ m * (∏ k ∈ Icc 1 m, ((p - 2 * k : ℕ) : ℚ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hR : (∏ k ∈ Icc 1 m, (1 - (p : ℚ) / (k : ℚ))) * (∏ k ∈ Icc 1 m, (k : ℚ)) =
      (-1 : ℚ) ^ m * (∏ k ∈ Icc 1 m, ((p - k : ℕ) : ℚ)) := by
    have hcard : (Icc 1 m).card = m := by simp
    calc (∏ k ∈ Icc 1 m, (1 - (p : ℚ) / (k : ℚ))) * (∏ k ∈ Icc 1 m, (k : ℚ))
        = ∏ k ∈ Icc 1 m, ((1 - (p : ℚ) / (k : ℚ)) * (k : ℚ)) := by
            rw [← Finset.prod_mul_distrib]
      _ = ∏ k ∈ Icc 1 m, (-1 : ℚ) * ((p - k : ℕ) : ℚ) := by
            apply Finset.prod_congr rfl
            intro k hk
            have hk' := mem_Icc.mp hk
            have hk0 := hprod_pos k hk
            rw [Nat.cast_sub (by omega : k ≤ p)]
            field_simp
            ring
      _ = (-1 : ℚ) ^ m * (∏ k ∈ Icc 1 m, ((p - k : ℕ) : ℚ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hnat_evens : 2 ^ m * (∏ k ∈ Icc 1 m, k) = ∏ k ∈ Icc 1 m, (2 * k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]; simp
  have hnat_prod : (∏ k ∈ Icc 1 m, (2 * k)) * (∏ k ∈ Icc 1 m, (p - 2 * k)) =
      (∏ k ∈ Icc 1 m, k) * (∏ k ∈ Icc 1 m, (p - k)) := by
    have hL_nat : (∏ k ∈ Icc 1 m, (2 * k)) * (∏ k ∈ Icc 1 m, (p - 2 * k)) =
        ∏ x ∈ Icc 1 (p - 1), x := by
      have heven : ∏ k ∈ Icc 1 m, (2 * k) = ∏ x ∈ (Icc 1 (p - 1)).filter Even, x := by
        refine Finset.prod_bij (fun k _ => 2 * k) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk; have := mem_Icc.mp hk; exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
        · intro a _ b _ h; omega
        · intro y hy
          rcases mem_filter.mp hy with ⟨hyI, ⟨k, hk⟩⟩
          have := mem_Icc.mp hyI
          exact ⟨k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hodd_prod : ∏ k ∈ Icc 1 m, (p - 2 * k) = ∏ x ∈ (Icc 1 (p - 1)).filter (fun x => ¬ Even x), x := by
        refine Finset.prod_bij (fun k _ => p - 2 * k) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk
          have := mem_Icc.mp hk
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          rintro ⟨u, hu⟩; omega
        · intro a ha b hb h; have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega
        · intro y hy
          rcases mem_filter.mp hy with ⟨hyI, hne⟩
          have := mem_Icc.mp hyI
          have hy_odd : y % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
            · exfalso; exact hne ⟨y / 2, by omega⟩
            · exact h1
          exact ⟨(p - y) / 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [heven, hodd_prod, Finset.prod_filter_mul_prod_filter_not]
    have hR_nat : (∏ k ∈ Icc 1 m, k) * (∏ k ∈ Icc 1 m, (p - k)) =
        ∏ x ∈ Icc 1 (p - 1), x := by
      have hupper : ∏ k ∈ Icc 1 m, (p - k) = ∏ x ∈ Icc (m + 1) (p - 1), x := by
        refine Finset.prod_bij (fun k _ => p - k) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk; have := mem_Icc.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb h; have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega
        · intro y hy; have := mem_Icc.mp hy; exact ⟨p - y, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hsplit : Icc 1 (p - 1) = Icc 1 m ∪ Icc (m + 1) (p - 1) := by
        ext x; simp only [mem_union, mem_Icc]; omega
      have hdisj : Disjoint (Icc 1 m) (Icc (m + 1) (p - 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
      rw [hupper, hsplit, Finset.prod_union hdisj]
    rw [hL_nat, hR_nat]
  have hq_nat : (2 : ℚ) ^ m * (∏ k ∈ Icc 1 m, (k : ℚ)) * (∏ k ∈ Icc 1 m, ((p - 2 * k : ℕ) : ℚ)) =
      (∏ k ∈ Icc 1 m, (k : ℚ)) * (∏ k ∈ Icc 1 m, ((p - k : ℕ) : ℚ)) := by
    have h := congrArg (Nat.cast (R := ℚ)) (hnat_evens ▸ hnat_prod)
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using h
  have hq_cancel : (2 : ℚ) ^ m * (∏ k ∈ Icc 1 m, ((p - 2 * k : ℕ) : ℚ)) =
      ∏ k ∈ Icc 1 m, ((p - k : ℕ) : ℚ) := by
    apply mul_left_cancel₀ hfac_ne
    linarith
  have h2pow : (2 : ℚ) ^ (p - 1) = (2 : ℚ) ^ m * (2 : ℚ) ^ m := by
    rw [← pow_add, show m + m = p - 1 by omega]
  apply mul_right_cancel₀ hfac_ne
  calc (2 : ℚ) ^ (p - 1) * (∏ k ∈ Icc 1 m, (1 - (p : ℚ) / (2 * (k : ℚ)))) * (∏ k ∈ Icc 1 m, (k : ℚ))
      = (2 : ℚ) ^ m * ((∏ k ∈ Icc 1 m, (1 - (p : ℚ) / (2 * (k : ℚ)))) * (2 : ℚ) ^ m * (∏ k ∈ Icc 1 m, (k : ℚ))) := by
          rw [h2pow]; ring
    _ = (2 : ℚ) ^ m * ((-1 : ℚ) ^ m * (∏ k ∈ Icc 1 m, ((p - 2 * k : ℕ) : ℚ))) := by rw [hL]
    _ = (-1 : ℚ) ^ m * ((2 : ℚ) ^ m * (∏ k ∈ Icc 1 m, ((p - 2 * k : ℕ) : ℚ))) := by ring
    _ = (-1 : ℚ) ^ m * (∏ k ∈ Icc 1 m, ((p - k : ℕ) : ℚ)) := by rw [hq_cancel]
    _ = (∏ k ∈ Icc 1 m, (1 - (p : ℚ) / (k : ℚ))) * (∏ k ∈ Icc 1 m, (k : ℚ)) := hR.symm

private lemma identity_B {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    padicGe p 1 ((∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) ^ 2) +
      ((((2 ^ (p - 1) - 1 : ℕ) / p : ℕ) : ℚ)) ^ 2) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hodd : p % 2 = 1 := prime_mod_two_of_ge_five hp hp5
  set m := (p - 1) / 2
  set q2 : ℚ := (((2 ^ (p - 1) - 1 : ℕ) / p : ℕ) : ℚ)
  set Hm : ℚ := ∑ k ∈ Icc 1 m, (k : ℚ)⁻¹
  set S2 : ℚ := ∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) ^ 2
  have hq2_ge : padicGe p 0 q2 := padicGe_nat_cast _
  have hq2_rel : (2 : ℚ) ^ (p - 1) = 1 + (p : ℚ) * q2 := by
    have := q2_eq hp5
    rw [Int.cast_natCast] at this
    linarith
  have hHm_ge : padicGe p 0 Hm :=
    padicGe_sum _ _ (fun k hk => padicGe_inv_nat (by
      have := mem_Icc.mp hk
      intro h; have := Nat.le_of_dvd (by omega) h; omega))
  -- Part 1: Hm + 2*q2 + p*S2 ≡ 0 (mod p^2) via hockey_stick_identity at x = -2
  have hpart1 : padicGe p 2 (Hm + 2 * q2 + (p : ℚ) * S2) := by
    have hhs := hockey_stick_identity (p - 1) (-2)
    simp only [show (1 : ℚ) + (-2) = -1 by norm_num] at hhs
    have hlhs : ∑ k ∈ Icc 1 (p - 1), ((-1 : ℚ) ^ k - 1) / (k : ℚ) =
        -2 * (∑ k ∈ Icc 1 (p - 1), (k : ℚ)⁻¹) + Hm := by
      have hsub : ∑ k ∈ Icc 1 (p - 1), ((-1 : ℚ) ^ k - 1) / (k : ℚ) =
          (∑ k ∈ (Icc 1 (p - 1)).filter Even, ((-1 : ℚ) ^ k - 1) / (k : ℚ)) +
          (∑ k ∈ (Icc 1 (p - 1)).filter (fun k => ¬ Even k), ((-1 : ℚ) ^ k - 1) / (k : ℚ)) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      have heven_zero : ∑ k ∈ (Icc 1 (p - 1)).filter Even, ((-1 : ℚ) ^ k - 1) / (k : ℚ) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hev := (mem_filter.mp hk).2
        rw [hev.neg_one_pow]; ring
      have hodd_sum : ∑ k ∈ (Icc 1 (p - 1)).filter (fun k => ¬ Even k), ((-1 : ℚ) ^ k - 1) / (k : ℚ) =
          -2 * ∑ k ∈ (Icc 1 (p - 1)).filter (fun k => ¬ Even k), (k : ℚ)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hne := (mem_filter.mp hk).2
        have hodd_k : Odd k := Nat.not_even_iff_odd.mp hne
        rw [hodd_k.neg_one_pow]; ring
      have heven_inv : ∑ k ∈ (Icc 1 (p - 1)).filter Even, (k : ℚ)⁻¹ = (2 : ℚ)⁻¹ * Hm := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
        · intro k hk; have := mem_Icc.mp hk
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
        · intro a _ b _ h; omega
        · intro y hy
          rcases mem_filter.mp hy with ⟨hyI, ⟨k, hk⟩⟩
          have := mem_Icc.mp hyI
          exact ⟨k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; push_cast; ring
      have hfull_inv : ∑ k ∈ Icc 1 (p - 1), (k : ℚ)⁻¹ =
          (∑ k ∈ (Icc 1 (p - 1)).filter Even, (k : ℚ)⁻¹) +
          (∑ k ∈ (Icc 1 (p - 1)).filter (fun k => ¬ Even k), (k : ℚ)⁻¹) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [hsub, heven_zero, zero_add, hodd_sum]
      linarith
    have hrhs_split : ∑ j ∈ Icc 1 (p - 1), ((-2 : ℚ) ^ j / (j : ℚ)) * (((p - 1).choose j : ℕ) : ℚ) =
        (∑ j ∈ Icc 1 (p - 1), ((-2 : ℚ) ^ j / (j : ℚ)) * (p.choose j : ℚ)) -
        (∑ j ∈ Icc 1 (p - 1), ((-2 : ℚ) ^ j / (j : ℚ)) * (((p - 1).choose (j - 1) : ℕ) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := mem_Icc.mp hj
      have hch_q : (((p - 1).choose (j - 1) : ℕ) : ℚ) + (((p - 1).choose j : ℕ) : ℚ) =
          (p.choose j : ℚ) := by exact_mod_cast choose_pred_add p j (by omega) hj'.1
      rw [← hch_q]; ring
    have hsec : ∑ j ∈ Icc 1 (p - 1), ((-2 : ℚ) ^ j / (j : ℚ)) * (((p - 1).choose (j - 1) : ℕ) : ℚ) =
        2 * q2 := by
      have h1 : ∀ j ∈ Icc 1 (p - 1),
          ((-2 : ℚ) ^ j / (j : ℚ)) * (((p - 1).choose (j - 1) : ℕ) : ℚ) =
          ((-2 : ℚ) ^ j * (p.choose j : ℚ)) / (p : ℚ) := by
        intro j hj
        have hj' := mem_Icc.mp hj
        have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
        have hch_q : (j : ℚ) * (p.choose j : ℚ) = (p : ℚ) * (((p - 1).choose (j - 1) : ℕ) : ℚ) := by
          exact_mod_cast mul_choose_eq p j (by omega) hj'.1
        field_simp
        linarith
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
      have hbin : ∑ j ∈ range (p + 1), (-2 : ℚ) ^ j * (p.choose j : ℚ) = (-1 : ℚ) ^ p := by
        have := add_pow (-2 : ℚ) 1 p
        simpa [show (-2 : ℚ) + 1 = -1 by norm_num] using this.symm
      have hsp : range (p + 1) = insert 0 (insert p (Icc 1 (p - 1))) := by
        ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)] at hbin
      have hp_odd : Odd p := Nat.odd_iff.mpr hodd
      rw [hp_odd.neg_one_pow] at hbin
      have hneg2 : (-2 : ℚ) ^ p = -(2 : ℚ) ^ p := by
        rw [show (-2 : ℚ) = (-1) * 2 by ring, mul_pow, hp_odd.neg_one_pow]; ring
      simp only [pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one, hneg2] at hbin
      have h2p : (2 : ℚ) ^ p = 2 * (2 : ℚ) ^ (p - 1) := by
        nth_rewrite 1 [show p = (p - 1) + 1 by omega]; rw [pow_succ]; ring
      have hsum_val : ∑ j ∈ Icc 1 (p - 1), (-2 : ℚ) ^ j * (p.choose j : ℚ) = (2 : ℚ) ^ p - 2 := by
        linarith
      rw [hsum_val, h2p, hq2_rel]
      field_simp
      ring
    have hfst : padicGe p 2
        ((∑ j ∈ Icc 1 (p - 1), ((-2 : ℚ) ^ j / (j : ℚ)) * (p.choose j : ℚ)) + (p : ℚ) * S2) := by
      have hcomb : (∑ j ∈ Icc 1 (p - 1), ((-2 : ℚ) ^ j / (j : ℚ)) * (p.choose j : ℚ)) + (p : ℚ) * S2 =
          (p : ℚ) * ∑ j ∈ Icc 1 (p - 1),
            (((-1 : ℤ) ^ j * (((p - 1).choose (j - 1) : ℕ) : ℤ) + 1 : ℤ) : ℚ) * (2 : ℚ) ^ j / ((j ^ 2 : ℕ) : ℚ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := mem_Icc.mp hj
        have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
        have hch_q : (j : ℚ) * (p.choose j : ℚ) = (p : ℚ) * (((p - 1).choose (j - 1) : ℕ) : ℚ) := by
          exact_mod_cast mul_choose_eq p j (by omega) hj'.1
        have hneg2j : (-2 : ℚ) ^ j = (-1 : ℚ) ^ j * (2 : ℚ) ^ j := by
          rw [← mul_pow]; norm_num
        rw [hneg2j]
        push_cast
        field_simp
        linear_combination (-1 : ℚ) ^ j * hch_q
      rw [hcomb]
      have hsum1 : padicGe p 1
          (∑ j ∈ Icc 1 (p - 1),
            (((-1 : ℤ) ^ j * (((p - 1).choose (j - 1) : ℕ) : ℤ) + 1 : ℤ) : ℚ) * (2 : ℚ) ^ j / ((j ^ 2 : ℕ) : ℚ)) := by
        apply padicGe_sum
        intro j hj
        have hj' := mem_Icc.mp hj
        have hdvd_ch := choose_pred_mod_prime (p := p) (j - 1) (by omega)
        have hdvd_num : (p : ℤ) ∣ (-1 : ℤ) ^ j * (((p - 1).choose (j - 1) : ℕ) : ℤ) + 1 := by
          have h1 : (-1 : ℤ) ^ j * (((p - 1).choose (j - 1) : ℕ) : ℤ) + 1 =
              (-1 : ℤ) ^ j * ((((p - 1).choose (j - 1) : ℕ) : ℤ) - (-1 : ℤ) ^ (j - 1)) := by
            have hpow : (-1 : ℤ) ^ j * (-1 : ℤ) ^ (j - 1) = -1 := by
              rw [← pow_add]
              have heq : j + (j - 1) = 2 * (j - 1) + 1 := by omega
              rw [heq, pow_succ, pow_mul]; norm_num
            linear_combination hpow
          rw [h1]
          exact dvd_mul_of_dvd_right hdvd_ch _
        have hndvd : ¬ p ∣ j ^ 2 := fun h => not_dvd_of_mem_Icc hj (hp.dvd_of_dvd_pow h)
        have h2j : padicGe p 0 ((2 : ℚ) ^ j) := padicGe_pow (padicGe_nat_cast 2) j
        have hnum_ge := padicGe_mul (padicGe_of_dvd_int hdvd_num) h2j
        exact padicGe_div_nat (by simpa using hnum_ge) hndvd
      simpa using padicGe_mul padicGe_prime hsum1
    have hwolst : padicGe p 2 (∑ k ∈ Icc 1 (p - 1), (k : ℚ)⁻¹) := by
      simpa using wolstenholme_shifted hp5 0
    have heq : Hm + 2 * q2 + (p : ℚ) * S2 =
        ((∑ j ∈ Icc 1 (p - 1), ((-2 : ℚ) ^ j / (j : ℚ)) * (p.choose j : ℚ)) + (p : ℚ) * S2) +
        2 * (∑ k ∈ Icc 1 (p - 1), (k : ℚ)⁻¹) := by
      linarith
    rw [heq]
    exact padicGe_add hfst (by simpa using padicGe_mul (padicGe_nat_cast 2) hwolst)
  -- Part 2: Hm + 2*q2 - p*q2^2 ≡ 0 (mod p^2) via prod_half_identity + prod_one_sub_mul_approx
  have hpart2 : padicGe p 2 (Hm + 2 * q2 - (p : ℚ) * q2 ^ 2) := by
    have hpid := prod_half_identity hp5
    set Qm : ℚ := ∑ k ∈ Icc 1 m, ((k : ℚ) ^ 2)⁻¹
    have hQm : padicGe p 1 Qm := sum_inv_sq_half_padicGe_one hp5
    have happroxR := prod_one_sub_mul_approx hp5 (Icc 1 m) (fun k => (k : ℚ)⁻¹) (fun k hk =>
      padicGe_inv_nat (by have := mem_Icc.mp hk; intro h; have := Nat.le_of_dvd (by omega) h; omega))
    have happroxL := prod_one_sub_mul_approx hp5 (Icc 1 m) (fun k => (2 * (k : ℚ))⁻¹) (fun k hk => by
      have hk' := mem_Icc.mp hk
      have hnd : ¬ p ∣ 2 * k := fun h => by
        rcases hp.dvd_mul.mp h with h2 | hk''
        · exact hp2 h2
        · have := Nat.le_of_dvd (by omega) hk''; omega
      simpa [Nat.cast_mul, Nat.cast_ofNat] using padicGe_inv_nat (p := p) hnd)
    have hL_sum : ∑ k ∈ Icc 1 m, (2 * (k : ℚ))⁻¹ = Hm / 2 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
    have hL_sq : ∑ k ∈ Icc 1 m, ((2 * (k : ℚ))⁻¹) ^ 2 = Qm / 4 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
    have hR_sq : ∑ k ∈ Icc 1 m, ((k : ℚ)⁻¹) ^ 2 = Qm := by
      apply Finset.sum_congr rfl; intro k _; ring
    have hL_prod_eq : ∏ k ∈ Icc 1 m, (1 - (p : ℚ) * (2 * (k : ℚ))⁻¹) =
        ∏ k ∈ Icc 1 m, (1 - (p : ℚ) / (2 * (k : ℚ))) := by
      apply Finset.prod_congr rfl; intro k _; ring
    have hR_prod_eq : ∏ k ∈ Icc 1 m, (1 - (p : ℚ) * (k : ℚ)⁻¹) =
        ∏ k ∈ Icc 1 m, (1 - (p : ℚ) / (k : ℚ)) := by
      apply Finset.prod_congr rfl; intro k _; ring
    rw [hL_prod_eq, hL_sum, hL_sq] at happroxL
    rw [hR_prod_eq, hR_sq] at happroxR
    change padicGe p 3
      ((∏ k ∈ Icc 1 m, (1 - (p : ℚ) / (k : ℚ))) -
        (1 - (p : ℚ) * Hm + (p : ℚ) ^ 2 * (Hm ^ 2 - Qm) / 2)) at happroxR
    have h1pq2 : padicGe p 0 (1 + (p : ℚ) * q2) :=
      padicGe_add (padicGe_nat_cast 1) (padicGe_of_le (by decide : (0 : ℤ) ≤ 1)
        (by simpa using padicGe_mul padicGe_prime hq2_ge))
    have happroxL' := padicGe_mul h1pq2 happroxL
    simp only [zero_add, mul_sub] at happroxL'
    rw [← hq2_rel, hpid] at happroxL'
    have hcomb0 := padicGe_sub happroxR happroxL'
    have hcomb : padicGe p 3
        ((p : ℚ) * (q2 + Hm / 2) - (p : ℚ) ^ 2 * (3 * Hm ^ 2 + 4 * q2 * Hm) / 8 +
          (p : ℚ) ^ 2 * (3 * Qm) / 8 + (p : ℚ) ^ 3 * (q2 * (Hm ^ 2 - Qm)) / 8) := by
      convert hcomb0 using 1
      rw [hq2_rel]
      ring
    have hp8 : ¬ p ∣ 8 := fun h => hp2 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h))
    have hQterm : padicGe p 3 ((p : ℚ) ^ 2 * (3 * Qm) / 8) := by
      have h1 : padicGe p 3 ((p : ℚ) ^ 2 * (3 * Qm)) :=
        padicGe_of_le (by decide) (padicGe_mul (padicGe_prime_pow 2)
          (padicGe_mul (padicGe_nat_cast 3) hQm))
      exact padicGe_div_nat h1 hp8
    have hp3term : padicGe p 3 ((p : ℚ) ^ 3 * (q2 * (Hm ^ 2 - Qm)) / 8) := by
      have hHm2 : padicGe p 0 (Hm ^ 2 - Qm) :=
        padicGe_sub (by simpa [sq] using padicGe_mul hHm_ge hHm_ge)
          (padicGe_of_le (by decide : (0 : ℤ) ≤ 1) hQm)
      have h1 : padicGe p 3 ((p : ℚ) ^ 3 * (q2 * (Hm ^ 2 - Qm))) :=
        padicGe_of_le (by decide) (padicGe_mul (padicGe_prime_pow 3)
          (padicGe_mul hq2_ge hHm2))
      exact padicGe_div_nat h1 hp8
    have hmain3 : padicGe p 3
        ((p : ℚ) * (q2 + Hm / 2) - (p : ℚ) ^ 2 * (3 * Hm ^ 2 + 4 * q2 * Hm) / 8) := by
      have := padicGe_sub (padicGe_sub hcomb hp3term) hQterm
      simpa [add_sub_cancel_right] using this
    have hHm_mod1 : padicGe p 1 (Hm + 2 * q2) := by
      have hp2term : padicGe p 2 ((p : ℚ) ^ 2 * (3 * Hm ^ 2 + 4 * q2 * Hm) / 8) := by
        have hinner : padicGe p 0 (3 * Hm ^ 2 + 4 * q2 * Hm) :=
          padicGe_add (by simpa [sq] using padicGe_mul (padicGe_nat_cast 3) (by simpa using padicGe_mul hHm_ge hHm_ge))
            (by simpa [mul_assoc] using padicGe_mul (padicGe_nat_cast 4) (by simpa using padicGe_mul hq2_ge hHm_ge))
        exact padicGe_div_nat (by simpa using padicGe_mul (padicGe_prime_pow 2) hinner) hp8
      have hlin : padicGe p 2 ((p : ℚ) * (q2 + Hm / 2)) := by
        have := padicGe_add (padicGe_of_le (by decide : (2 : ℤ) ≤ 3) hmain3) hp2term
        simpa using this
      have hlin' := padicGe_of_mul_prime (k := 1) hlin
      have h2 := padicGe_mul (padicGe_nat_cast 2) hlin'
      have hrew : (2 : ℚ) * (q2 + Hm / 2) = Hm + 2 * q2 := by ring
      simpa [hrew] using h2
    have hquad_diff : padicGe p 1 ((3 * Hm ^ 2 + 4 * q2 * Hm) - 4 * q2 ^ 2) := by
      have hfac : (3 * Hm ^ 2 + 4 * q2 * Hm) - 4 * q2 ^ 2 = (Hm + 2 * q2) * (3 * Hm - 2 * q2) := by
        ring
      rw [hfac]
      have h2nd : padicGe p 0 (3 * Hm - 2 * q2) :=
        padicGe_sub (by simpa using padicGe_mul (padicGe_nat_cast 3) hHm_ge)
          (by simpa using padicGe_mul (padicGe_nat_cast 2) hq2_ge)
      simpa using padicGe_mul hHm_mod1 h2nd
    have hquad_p3 : padicGe p 3
        ((p : ℚ) ^ 2 * ((3 * Hm ^ 2 + 4 * q2 * Hm) - 4 * q2 ^ 2) / 8) := by
      exact padicGe_div_nat (by simpa using padicGe_mul (padicGe_prime_pow 2) hquad_diff) hp8
    have hfinal3 : padicGe p 3 ((p : ℚ) * (q2 + Hm / 2) - (p : ℚ) ^ 2 * (4 * q2 ^ 2) / 8) := by
      have hsum := padicGe_add hmain3 hquad_p3
      have hrew : ((p : ℚ) * (q2 + Hm / 2) - (p : ℚ) ^ 2 * (3 * Hm ^ 2 + 4 * q2 * Hm) / 8) +
          (p : ℚ) ^ 2 * ((3 * Hm ^ 2 + 4 * q2 * Hm) - 4 * q2 ^ 2) / 8 =
          (p : ℚ) * (q2 + Hm / 2) - (p : ℚ) ^ 2 * (4 * q2 ^ 2) / 8 := by ring
      rwa [hrew] at hsum
    have hfactor_p : (p : ℚ) * (q2 + Hm / 2) - (p : ℚ) ^ 2 * (4 * q2 ^ 2) / 8 =
        (p : ℚ) * ((Hm + 2 * q2 - (p : ℚ) * q2 ^ 2) / 2) := by ring
    rw [hfactor_p] at hfinal3
    have hfinal2 := padicGe_of_mul_prime (k := 2) hfinal3
    have hmul2 := padicGe_mul (padicGe_nat_cast 2) hfinal2
    have hrew2 : (2 : ℚ) * ((Hm + 2 * q2 - (p : ℚ) * q2 ^ 2) / 2) =
        Hm + 2 * q2 - (p : ℚ) * q2 ^ 2 := by ring
    simpa [hrew2] using hmul2
  have hsub := padicGe_sub hpart1 hpart2
  have hrew : (Hm + 2 * q2 + (p : ℚ) * S2) - (Hm + 2 * q2 - (p : ℚ) * q2 ^ 2) =
      (p : ℚ) * (S2 + q2 ^ 2) := by ring
  rw [hrew] at hsub
  exact padicGe_of_mul_prime (k := 1) hsub

private lemma pow_ge_add_three_of_ge_five (p k : ℕ) (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    k + 3 ≤ p ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp; omega
    · have ih' := ih (by omega)
      calc (k + 1) + 3 = (k + 3) + 1 := by omega
        _ ≤ p ^ k + 1 := by omega
        _ ≤ p ^ k * p := by
            have : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
            nlinarith
        _ = p ^ (k + 1) := (pow_succ p k).symm

private lemma padicValNat_le_sub_three {p i : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hi : 3 ≤ i) :
    padicValNat p i + 2 ≤ i - 1 := by
  have hp : p.Prime := Fact.out
  set v := padicValNat p i
  by_cases hv : v = 0
  · omega
  · have hdvd : p ^ v ∣ i := pow_padicValNat_dvd
    have hle : p ^ v ≤ i := Nat.le_of_dvd (by omega) hdvd
    have hpow := pow_ge_add_three_of_ge_five p v hp5 (by omega)
    omega

private lemma block_padicGe_two {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (t : ℕ) :
    padicGe p 2
      ((((2 : ℚ) ^ (p * (t + 1)) - (2 : ℚ) ^ (t + 1)) / ((p * (t + 1) : ℕ) : ℚ)) +
       ∑ r ∈ Icc 1 (p - 1), ((2 : ℚ) ^ (p * t + r) - 2) / ((p * t + r : ℕ) : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set q2 : ℚ := (((2 ^ (p - 1) - 1 : ℕ) / p : ℕ) : ℚ)
  set w : ℚ := 2 * q2
  set S1 : ℚ := ∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ)
  set S2 : ℚ := ∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / (r : ℚ) ^ 2
  have hq2_ge : padicGe p 0 q2 := padicGe_nat_cast _
  have hw_ge : padicGe p 0 w := by simpa [w] using padicGe_mul (padicGe_nat_cast 2) hq2_ge
  have h2p_eq : (2 : ℚ) ^ p = 2 + (p : ℚ) * w := by
    have hq := q2_eq hp5
    rw [Int.cast_natCast] at hq
    have h2p : (2 : ℚ) ^ p = 2 * (2 : ℚ) ^ (p - 1) := by
      nth_rewrite 1 [show p = (p - 1) + 1 by omega]; rw [pow_succ]; ring
    linarith
  have hsplit_B :
      (((2 : ℚ) ^ (p * (t + 1)) - (2 : ℚ) ^ (t + 1)) / ((p * (t + 1) : ℕ) : ℚ)) +
        ∑ r ∈ Icc 1 (p - 1), ((2 : ℚ) ^ (p * t + r) - 2) / ((p * t + r : ℕ) : ℚ) =
      ((((2 : ℚ) ^ (p * (t + 1)) - (2 : ℚ) ^ (t + 1)) / ((p * (t + 1) : ℕ) : ℚ)) +
        ∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ (p * t + r) / ((p * t + r : ℕ) : ℚ)) -
      2 * (∑ r ∈ Icc 1 (p - 1), ((p * t + r : ℕ) : ℚ)⁻¹) := by
    rw [Finset.mul_sum]
    have hsub : ∑ r ∈ Icc 1 (p - 1), ((2 : ℚ) ^ (p * t + r) - 2) / ((p * t + r : ℕ) : ℚ) =
        (∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ (p * t + r) / ((p * t + r : ℕ) : ℚ)) -
        (∑ r ∈ Icc 1 (p - 1), 2 * ((p * t + r : ℕ) : ℚ)⁻¹) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    linarith
  rw [hsplit_B]
  apply padicGe_sub _ (by simpa using padicGe_mul (padicGe_nat_cast 2) (wolstenholme_shifted hp5 t))
  have hterm1 : padicGe p 2
      ((((2 : ℚ) ^ (p * (t + 1)) - (2 : ℚ) ^ (t + 1)) / ((p * (t + 1) : ℕ) : ℚ)) -
        (2 : ℚ) ^ t * (2 * q2 + (p : ℚ) * (t : ℚ) * q2 ^ 2)) := by
    have hbin : (2 : ℚ) ^ (p * (t + 1)) - (2 : ℚ) ^ (t + 1) =
        ∑ i ∈ Icc 1 (t + 1), (((t + 1).choose i : ℕ) : ℚ) * ((p : ℚ) * w) ^ i * (2 : ℚ) ^ (t + 1 - i) := by
      rw [pow_mul, h2p_eq, add_comm, add_pow]
      have hsp : range (t + 2) = insert 0 (Icc 1 (t + 1)) := by
        ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_sub_cancel_left]
      apply Finset.sum_congr rfl; intro i _; ring
    have hdiv_eq : ((2 : ℚ) ^ (p * (t + 1)) - (2 : ℚ) ^ (t + 1)) / ((p * (t + 1) : ℕ) : ℚ) =
        ∑ i ∈ Icc 1 (t + 1),
          ((t.choose (i - 1) : ℕ) : ℚ) * (2 : ℚ) ^ (t + 1 - i) * w ^ i * ((p : ℚ) ^ (i - 1) / (i : ℚ)) := by
      rw [hbin, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := mem_Icc.mp hi
      have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
      have ht10 : ((t + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hch_q : (i : ℚ) * (((t + 1).choose i : ℕ) : ℚ) =
          ((t + 1 : ℕ) : ℚ) * ((t.choose (i - 1) : ℕ) : ℚ) := by
        exact_mod_cast mul_choose_eq (t + 1) i (by omega) hi'.1
      have hpi : ((p : ℚ) * w) ^ i = (p : ℚ) * (p : ℚ) ^ (i - 1) * w ^ i := by
        rw [mul_pow]
        nth_rewrite 1 [show i = (i - 1) + 1 by omega]
        rw [pow_succ]; ring
      rw [hpi, Nat.cast_mul]
      field_simp
      linear_combination w ^ i * hch_q
    rw [hdiv_eq]
    by_cases ht0 : t = 0
    · subst ht0
      simp [w, padicGe_zero]
    · have hsp : Icc 1 (t + 1) = insert 1 (insert 2 (Icc 3 (t + 1))) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h12 : ((t.choose (1 - 1) : ℕ) : ℚ) * (2 : ℚ) ^ (t + 1 - 1) * w ^ 1 * ((p : ℚ) ^ (1 - 1) / ((1 : ℕ) : ℚ)) +
          ((t.choose (2 - 1) : ℕ) : ℚ) * (2 : ℚ) ^ (t + 1 - 2) * w ^ 2 * ((p : ℚ) ^ (2 - 1) / ((2 : ℕ) : ℚ)) =
          (2 : ℚ) ^ t * (2 * q2 + (p : ℚ) * (t : ℚ) * q2 ^ 2) := by
        simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, Nat.choose_zero_right, Nat.choose_one_right,
          Nat.cast_one, Nat.cast_ofNat, pow_one, pow_zero, Nat.add_sub_cancel, div_one, one_mul]
        have h2t : (2 : ℚ) ^ t = 2 * (2 : ℚ) ^ (t - 1) := by
          nth_rewrite 1 [show t = (t - 1) + 1 by omega]; rw [pow_succ]; ring
        have hsub2 : t + 1 - 2 = t - 1 := by omega
        rw [hsub2, h2t]
        simp only [w]; ring
      rw [← add_assoc, h12, add_sub_cancel_left]
      apply padicGe_sum
      intro i hi
      have hi3 : 3 ≤ i := (mem_Icc.mp hi).1
      have hpi : padicGe p 2 ((p : ℚ) ^ (i - 1) / (i : ℚ)) := by
        right
        have hp_ne : (p : ℚ) ^ (i - 1) ≠ 0 := by positivity
        have hi_ne : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
        rw [padicValRat.div hp_ne hi_ne, padicValRat.pow, padicValRat.self hp.one_lt,
          mul_one, padicValRat.of_nat]
        have hbd := padicValNat_le_sub_three (p := p) hp5 hi3
        omega
      have hcoeff : padicGe p 0 (((t.choose (i - 1) : ℕ) : ℚ) * (2 : ℚ) ^ (t + 1 - i) * w ^ i) := by
        have h1 : padicGe p 0 (((t.choose (i - 1) : ℕ) : ℚ) * (2 : ℚ) ^ (t + 1 - i)) := by
          simpa using padicGe_mul (padicGe_nat_cast (t.choose (i - 1)))
            (padicGe_pow (padicGe_nat_cast 2) (t + 1 - i))
        simpa using padicGe_mul h1 (padicGe_pow hw_ge i)
      simpa using padicGe_mul hcoeff hpi
  have h2pt_approx : padicGe p 2 ((2 : ℚ) ^ (p * t) - (2 : ℚ) ^ t * (1 + (p : ℚ) * (t : ℚ) * q2)) := by
    rw [pow_mul, h2p_eq, add_comm, add_pow]
    by_cases ht0 : t = 0
    · subst ht0; simp [padicGe_zero]
    · have hsp : range (t + 1) = insert 0 (insert 1 (Icc 2 t)) := by
        ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h01 : ((p : ℚ) * w) ^ 0 * (2 : ℚ) ^ (t - 0) * ((t.choose 0 : ℕ) : ℚ) +
          ((p : ℚ) * w) ^ 1 * (2 : ℚ) ^ (t - 1) * ((t.choose 1 : ℕ) : ℚ) =
          (2 : ℚ) ^ t * (1 + (p : ℚ) * (t : ℚ) * q2) := by
        simp only [pow_zero, pow_one, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right,
          Nat.cast_one, one_mul, mul_one]
        have h2t : (2 : ℚ) ^ t = 2 * (2 : ℚ) ^ (t - 1) := by
          nth_rewrite 1 [show t = (t - 1) + 1 by omega]; rw [pow_succ]; ring
        rw [h2t]; simp only [w]; ring
      rw [← add_assoc, h01, add_sub_cancel_left]
      apply padicGe_sum
      intro i hi
      have hi2 : 2 ≤ i := (mem_Icc.mp hi).1
      rw [mul_pow]
      have hpi : padicGe p 2 ((p : ℚ) ^ i) :=
        padicGe_of_le (by exact_mod_cast hi2) (padicGe_prime_pow i)
      have hwi : padicGe p 0 (w ^ i) := padicGe_pow hw_ge i
      have h2c : padicGe p 0 ((2 : ℚ) ^ (t - i) * ((t.choose i : ℕ) : ℚ)) := by
        simpa using padicGe_mul (padicGe_pow (padicGe_nat_cast 2) (t - i))
          (padicGe_nat_cast (t.choose i))
      have hrest : padicGe p 0 (w ^ i * ((2 : ℚ) ^ (t - i) * ((t.choose i : ℕ) : ℚ))) := by
        simpa using padicGe_mul hwi h2c
      have htot := padicGe_mul hpi hrest
      simpa [mul_assoc] using htot
  have hS1_ge : padicGe p 0 S1 := padicGe_sum _ _ (fun r hr =>
    padicGe_div_nat (padicGe_pow (padicGe_nat_cast 2) r) (not_dvd_of_mem_Icc hr))
  have hS2_ge : padicGe p 0 S2 := padicGe_sum _ _ (fun r hr =>
    padicGe_div_nat (padicGe_pow (padicGe_nat_cast 2) r)
      (fun h => not_dvd_of_mem_Icc hr (hp.dvd_of_dvd_pow h)))
  have hterm2 : padicGe p 2
      ((∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ (p * t + r) / ((p * t + r : ℕ) : ℚ)) -
        (2 : ℚ) ^ t * (S1 + (p : ℚ) * (t : ℚ) * (q2 * S1 - S2))) := by
    have hfactor : ∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ (p * t + r) / ((p * t + r : ℕ) : ℚ) =
        (2 : ℚ) ^ (p * t) * (∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / ((p * t + r : ℕ) : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _; rw [pow_add]; ring
    have hsum_approx : padicGe p 2
        ((∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / ((p * t + r : ℕ) : ℚ)) - (S1 - (p : ℚ) * (t : ℚ) * S2)) := by
      have hrew : (∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / ((p * t + r : ℕ) : ℚ)) - (S1 - (p : ℚ) * (t : ℚ) * S2) =
          ∑ r ∈ Icc 1 (p - 1),
            ((p : ℚ) ^ 2 * ((t ^ 2 * 2 ^ r : ℕ) : ℚ)) / ((((p * t + r) * r ^ 2 : ℕ) : ℚ)) := by
        simp only [S1, S2, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        have hr' := mem_Icc.mp hr
        have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        have hptr0 : ((p * t + r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p * t + r ≠ 0)
        push_cast
        field_simp
        ring
      rw [hrew]
      apply padicGe_sum
      intro r hr
      have hndvd : ¬ p ∣ (p * t + r) * r ^ 2 := by
        intro h
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact not_dvd_of_mem_Icc hr ((Nat.dvd_add_right (dvd_mul_right p t)).mp h1)
        · exact not_dvd_of_mem_Icc hr (hp.dvd_of_dvd_pow h2)
      have hnum_ge : padicGe p 2 ((p : ℚ) ^ 2 * ((t ^ 2 * 2 ^ r : ℕ) : ℚ)) := by
        simpa only [Nat.cast_ofNat, add_zero] using padicGe_mul (padicGe_prime_pow 2) (padicGe_nat_cast (t ^ 2 * 2 ^ r))
      exact padicGe_div_nat hnum_ge hndvd
    have hsum_ge : padicGe p 0 (∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / ((p * t + r : ℕ) : ℚ)) := by
      apply padicGe_sum; intro r hr
      have hndvd : ¬ p ∣ p * t + r := fun h =>
        not_dvd_of_mem_Icc hr ((Nat.dvd_add_right (dvd_mul_right p t)).mp h)
      exact padicGe_div_nat (padicGe_pow (padicGe_nat_cast 2) r) hndvd
    rw [hfactor]
    have hsplit :
        (2 : ℚ) ^ (p * t) * (∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / ((p * t + r : ℕ) : ℚ)) -
          (2 : ℚ) ^ t * (S1 + (p : ℚ) * (t : ℚ) * (q2 * S1 - S2)) =
        ((2 : ℚ) ^ (p * t) - (2 : ℚ) ^ t * (1 + (p : ℚ) * (t : ℚ) * q2)) *
          (∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / ((p * t + r : ℕ) : ℚ)) +
        (2 : ℚ) ^ t * (1 + (p : ℚ) * (t : ℚ) * q2) *
          ((∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ r / ((p * t + r : ℕ) : ℚ)) - (S1 - (p : ℚ) * (t : ℚ) * S2)) -
        (p : ℚ) ^ 2 * ((2 : ℚ) ^ t * (t : ℚ) ^ 2 * q2 * S2) := by ring
    rw [hsplit]
    have h2t_ge : padicGe p 0 ((2 : ℚ) ^ t) := padicGe_pow (padicGe_nat_cast 2) t
    have hptq : padicGe p 1 ((p : ℚ) * (t : ℚ) * q2) := by
      have h1 : padicGe p 0 ((t : ℚ) * q2) := by simpa using padicGe_mul (padicGe_nat_cast t) hq2_ge
      have h2 := padicGe_mul padicGe_prime h1
      simpa [mul_assoc] using h2
    have h1pq_ge : padicGe p 0 (1 + (p : ℚ) * (t : ℚ) * q2) :=
      padicGe_add (padicGe_nat_cast 1) (padicGe_of_le (by decide : (0 : ℤ) ≤ 1) hptq)
    apply padicGe_sub
    · apply padicGe_add
      · simpa using padicGe_mul h2pt_approx hsum_ge
      · have h1 : padicGe p 0 ((2 : ℚ) ^ t * (1 + (p : ℚ) * (t : ℚ) * q2)) := by
          simpa only [add_zero] using padicGe_mul h2t_ge h1pq_ge
        have h2 := padicGe_mul h1 hsum_approx
        rwa [zero_add] at h2
    · have hrest : padicGe p 0 ((2 : ℚ) ^ t * (t : ℚ) ^ 2 * q2 * S2) := by
        have h1 : padicGe p 0 ((2 : ℚ) ^ t * (t : ℚ) ^ 2) := by
          simpa using padicGe_mul h2t_ge (padicGe_pow (padicGe_nat_cast t) 2)
        have h2 : padicGe p 0 (q2 * S2) := by simpa using padicGe_mul hq2_ge hS2_ge
        simpa [mul_assoc] using padicGe_mul h1 h2
      simpa using padicGe_mul (padicGe_prime_pow 2) hrest
  have hsum12 := padicGe_add hterm1 hterm2
  have hidA : padicGe p 2 (2 * q2 + S1) := by
    have hA := identity_A hp5
    have h2q2 : ((2 : ℚ) ^ p - 2) / (p : ℚ) = 2 * q2 := by
      rw [h2p_eq]; simp only [w]; field_simp; ring
    rwa [h2q2] at hA
  have hidB : padicGe p 1 (S2 + q2 ^ 2) := identity_B hp5
  have hbrack : padicGe p 2 ((2 * q2 + S1) + (p : ℚ) * (t : ℚ) * (q2 ^ 2 + q2 * S1 - S2)) := by
    apply padicGe_add hidA
    have hlin : q2 ^ 2 + q2 * S1 - S2 = q2 * (2 * q2 + S1) - (S2 + q2 ^ 2) := by ring
    rw [hlin]
    have hinner : padicGe p 1 (q2 * (2 * q2 + S1) - (S2 + q2 ^ 2)) :=
      padicGe_sub (by simpa using padicGe_mul hq2_ge (padicGe_of_le (by decide : (1 : ℤ) ≤ 2) hidA)) hidB
    have hpt : padicGe p 1 ((p : ℚ) * (t : ℚ)) := by
      simpa using padicGe_mul padicGe_prime (padicGe_nat_cast t)
    simpa using padicGe_mul hpt hinner
  have h2t_brack : padicGe p 2 ((2 : ℚ) ^ t * ((2 * q2 + S1) + (p : ℚ) * (t : ℚ) * (q2 ^ 2 + q2 * S1 - S2))) := by
    have h2t_ge : padicGe p 0 ((2 : ℚ) ^ t) := padicGe_pow (padicGe_nat_cast 2) t
    simpa using padicGe_mul h2t_ge hbrack
  have htot := padicGe_add hsum12 h2t_brack
  have hrew :
      ((((2 : ℚ) ^ (p * (t + 1)) - (2 : ℚ) ^ (t + 1)) / ((p * (t + 1) : ℕ) : ℚ)) -
        (2 : ℚ) ^ t * (2 * q2 + (p : ℚ) * (t : ℚ) * q2 ^ 2)) +
      ((∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ (p * t + r) / ((p * t + r : ℕ) : ℚ)) -
        (2 : ℚ) ^ t * (S1 + (p : ℚ) * (t : ℚ) * (q2 * S1 - S2))) +
      (2 : ℚ) ^ t * ((2 * q2 + S1) + (p : ℚ) * (t : ℚ) * (q2 ^ 2 + q2 * S1 - S2)) =
      (((2 : ℚ) ^ (p * (t + 1)) - (2 : ℚ) ^ (t + 1)) / ((p * (t + 1) : ℕ) : ℚ)) +
        ∑ r ∈ Icc 1 (p - 1), (2 : ℚ) ^ (p * t + r) / ((p * t + r : ℕ) : ℚ) := by ring
  rwa [hrew] at htot

private lemma cubic_block_congruence {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) :
    padicGe p 2
      ((∑ k ∈ Icc 1 (p * m), ((2 : ℚ) ^ k - 2) / (k : ℚ)) -
        (∑ j ∈ Icc 1 m, ((2 : ℚ) ^ j - 2) / (j : ℚ)) / (p : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction m with
  | zero => simp [padicGe_zero]
  | succ m ih =>
    have hpm1 : p * (m + 1) = p * m + p := by ring
    have hIcc_pm : Icc 1 (p * (m + 1)) =
        Icc 1 (p * m) ∪ insert (p * (m + 1)) ((Icc 1 (p - 1)).image (fun r => p * m + r)) := by
      ext k
      simp only [mem_Icc, mem_union, mem_insert, mem_image]
      constructor
      · intro ⟨hk1, hkle⟩
        by_cases h1 : k ≤ p * m
        · exact Or.inl ⟨hk1, h1⟩
        · right
          by_cases h2 : k = p * (m + 1)
          · exact Or.inl h2
          · right
            refine ⟨k - p * m, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨h1, h2⟩ | rfl | ⟨r, ⟨hr1, hr2⟩, rfl⟩)
        · exact ⟨h1, by nlinarith⟩
        · exact ⟨by nlinarith, le_rfl⟩
        · exact ⟨by omega, by omega⟩
    have hdisj1 : Disjoint (Icc 1 (p * m))
        (insert (p * (m + 1)) ((Icc 1 (p - 1)).image (fun r => p * m + r))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [mem_Icc] at hk1
      simp only [mem_insert, mem_image, mem_Icc] at hk2
      rcases hk2 with rfl | ⟨r, ⟨hr1, _⟩, rfl⟩ <;> nlinarith
    have hnotmem : p * (m + 1) ∉ (Icc 1 (p - 1)).image (fun r => p * m + r) := by
      simp only [mem_image, mem_Icc, not_exists, not_and]
      intro r ⟨_, hr2⟩ heq; omega
    have hinj : Set.InjOn (fun r => p * m + r) (Icc 1 (p - 1) : Set ℕ) := by
      intro a _ b _ h; dsimp only at h; omega
    have hIcc_m : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc_pm, Finset.sum_union hdisj1, Finset.sum_insert hnotmem, Finset.sum_image hinj,
      hIcc_m, Finset.sum_insert (by simp)]
    have hstep :
        (((∑ k ∈ Icc 1 (p * m), ((2 : ℚ) ^ k - 2) / (k : ℚ)) +
          (((2 : ℚ) ^ (p * (m + 1)) - 2) / ((p * (m + 1) : ℕ) : ℚ) +
            ∑ r ∈ Icc 1 (p - 1), ((2 : ℚ) ^ (p * m + r) - 2) / ((p * m + r : ℕ) : ℚ))) -
          (((2 : ℚ) ^ (m + 1) - 2) / ((m + 1 : ℕ) : ℚ) +
            ∑ j ∈ Icc 1 m, ((2 : ℚ) ^ j - 2) / (j : ℚ)) / (p : ℚ)) =
        ((∑ k ∈ Icc 1 (p * m), ((2 : ℚ) ^ k - 2) / (k : ℚ)) -
          (∑ j ∈ Icc 1 m, ((2 : ℚ) ^ j - 2) / (j : ℚ)) / (p : ℚ)) +
        ((((2 : ℚ) ^ (p * (m + 1)) - (2 : ℚ) ^ (m + 1)) / ((p * (m + 1) : ℕ) : ℚ)) +
          ∑ r ∈ Icc 1 (p - 1), ((2 : ℚ) ^ (p * m + r) - 2) / ((p * m + r : ℕ) : ℚ)) := by
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [hstep]
    exact padicGe_add ih (block_padicGe_two hp5 m)

end OMA.P_oeis_a330718_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a330718_R1_H3_R1_H2_R1.H1 := by
  intro n hsq hn hodd h3 _ _ hpeel
  have hq_dvd : ∀ q ∈ n.primeFactors, (q : ℤ) ^ 2 ∣ OMA.S_oeis_a330718.a n := by
    intro q hqmem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
    have hqne2 : q ≠ 2 := by
      rintro rfl
      rcases hodd with ⟨k, hk⟩
      rcases hqdvd with ⟨m, hm⟩
      omega
    have hqne3 : q ≠ 3 := by
      rintro rfl
      exact h3 hqdvd
    have hq5 : 5 ≤ q := by
      have h2 := hq.two_le
      have hne4 : q ≠ 4 := by rintro rfl; norm_num at hq
      omega
    let : Fact q.Prime := ⟨hq⟩
    set m := n / q
    have hqm : q * m = n := Nat.mul_div_cancel' hqdvd
    have hpeel_q : (q : ℤ) ^ 3 ∣ OMA.S_oeis_a330718.a m := hpeel q hq hqdvd
    have hSm : OMA.P_oeis_a330718_R1_H3_R1_H2_R1_H1.padicGe q 3
        (∑ j ∈ Finset.Icc 1 m, ((2 : ℚ) ^ j - 2) / (j : ℚ)) :=
      (OMA.P_oeis_a330718_R1_H3_R1_H2_R1_H1.padicGe_iff_pow_dvd_num (by decide) _).mpr hpeel_q
    have hSm_div : OMA.P_oeis_a330718_R1_H3_R1_H2_R1_H1.padicGe q 2
        ((∑ j ∈ Finset.Icc 1 m, ((2 : ℚ) ^ j - 2) / (j : ℚ)) / (q : ℚ)) := by
      apply OMA.P_oeis_a330718_R1_H3_R1_H2_R1_H1.padicGe_of_mul_prime
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
      rwa [mul_div_cancel₀ _ hq0]
    have hblock := OMA.P_oeis_a330718_R1_H3_R1_H2_R1_H1.cubic_block_congruence (p := q) hq5 m
    have hSqm := OMA.P_oeis_a330718_R1_H3_R1_H2_R1_H1.padicGe_add hblock hSm_div
    rw [sub_add_cancel, hqm] at hSqm
    exact (OMA.P_oeis_a330718_R1_H3_R1_H2_R1_H1.padicGe_iff_pow_dvd_num (by decide) _).mp hSqm
  have hprod_dvd : (∏ q ∈ n.primeFactors, (q : ℤ) ^ 2) ∣ OMA.S_oeis_a330718.a n := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hq' := Nat.prime_of_mem_primeFactors hq
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp' hq').mpr hpq
      simpa [Function.onFun] using (Nat.isCoprime_iff_coprime.mpr (hcop.pow 2 2))
    · exact hq_dvd
  have hsqfree : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdiv
    exact hsq p hp (by simpa [sq] using hdiv)
  have hprod_eq : ∏ q ∈ n.primeFactors, q = n := Nat.prod_primeFactors_of_squarefree hsqfree
  have hprod_z : (∏ q ∈ n.primeFactors, (q : ℤ) ^ 2) = (n : ℤ) ^ 2 := by
    rw [Finset.prod_pow, ← Nat.cast_prod, hprod_eq]
  rwa [hprod_z] at hprod_dvd
