import OMAStatements.S_mo_453777
import Mathlib

namespace MO453777

open OMA.S_mo_453777

theorem mu_zero_of {R : Type} [CommRing R] (μ : (ℕ → R) →ₗ[R] R)
    (hμ : ∀ i : ℕ, μ (Pi.single i 1) = 0) (a : R)
    (ha : ∀ z : R, (∀ n : ℕ, a ^ n ∣ z) → z = 0) (A : ℕ → R) :
    μ (fun i => a ^ i * A i) = 0 := by
  refine ha _ ?_
  intro n
  have hdec : (fun i => a ^ i * A i)
      = (∑ b ∈ Finset.range n, (a ^ b * A b) • (Pi.single b (1 : R) : ℕ → R))
        + a ^ n • (fun i => if i < n then (0 : R) else a ^ (i - n) * A i) := by
    funext i
    rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i < n
    · rw [Finset.sum_eq_single i, if_pos hi]
      · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
        ring
      · intro b _ hb
        rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr hi) h
    · rw [Finset.sum_eq_zero, if_neg hi]
      · rw [zero_add, ← mul_assoc, ← pow_add]
        congr 2
        omega
      · intro b hb
        have hbi : i ≠ b := by
          have := Finset.mem_range.mp hb
          omega
        rw [Pi.smul_apply, Pi.single_eq_of_ne hbi, smul_zero]
  have hsum : ∑ b ∈ Finset.range n, μ ((a ^ b * A b) • (Pi.single b (1 : R) : ℕ → R)) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    rw [map_smul, hμ, smul_zero]
  rw [hdec, map_add, map_sum, hsum, zero_add, map_smul, smul_eq_mul]
  exact Dvd.intro _ rfl

theorem presp_of {R : Type} [CommRing R] (a b : R) (hab : IsCoprime a b)
    (ha : ∀ z : R, (∀ n : ℕ, a ^ n ∣ z) → z = 0) (hb : ∀ z : R, (∀ n : ℕ, b ^ n ∣ z) → z = 0) :
    Prespeckerian R := by
  intro μ hμ
  apply LinearMap.ext
  intro v
  have hcop : ∀ i : ℕ, ∃ s t : R, s * a ^ i + t * b ^ i = 1 := fun i => hab.pow
  choose s t hst using hcop
  have hv : v = (fun i => a ^ i * (s i * v i)) + (fun i => b ^ i * (t i * v i)) := by
    funext i
    rw [Pi.add_apply]
    linear_combination (-(v i)) * hst i
  rw [hv, map_add, mu_zero_of μ hμ a ha, mu_zero_of μ hμ b hb, add_zero]
  rfl

theorem not_speck_of {R : Type} [CommRing R] (μ : (ℕ → R) →ₗ[R] R)
    (hμ : ∀ i : ℕ, μ (Pi.single i 1) ≠ 0) : ¬ Speckerian R := by
  intro h
  obtain ⟨x, hx⟩ := h μ
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset x.support
  apply hμ i
  rw [hx, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro k hk
  have hki : k ≠ i := fun e => hi (e ▸ hk)
  rw [Pi.single_eq_of_ne hki, zero_mul]

def mkLin {R : Type} [CommRing R] (d : (ℕ → R) → R) (hadd : ∀ v w, d (v + w) = d v + d w)
    (hsmul : ∀ (c : R) (v : ℕ → R), d (c • v) = c * d v) : (ℕ → R) →ₗ[R] R where
  toFun := d
  map_add' := hadd
  map_smul' := fun c v => hsmul c v

theorem mkLin_apply {R : Type} [CommRing R] (d : (ℕ → R) → R) (hadd : ∀ v w, d (v + w) = d v + d w)
    (hsmul : ∀ (c : R) (v : ℕ → R), d (c • v) = c * d v) (v : ℕ → R) :
    mkLin d hadd hsmul v = d v := rfl

theorem int_zero_of_pow_dvd (a z : ℤ) (ha : 2 ≤ a) (h : ∀ n : ℕ, a ^ n ∣ z) : z = 0 := by
  refine Int.eq_zero_of_abs_lt_dvd (h z.natAbs) ?_
  rw [Int.abs_eq_natAbs]
  have h1 : (z.natAbs : ℤ) < 2 ^ z.natAbs := by exact_mod_cast Nat.lt_two_pow_self
  exact lt_of_lt_of_le h1 (pow_le_pow_left₀ (by norm_num) ha _)

theorem div_const (a : ℤ) (ha : 2 ≤ a) (z : ℕ → ℤ)
    (h : ∀ n : ℕ, (fun _ => a : ℕ → ℤ) ^ n ∣ z) : z = 0 := by
  funext j
  refine int_zero_of_pow_dvd a (z j) ha ?_
  intro n
  obtain ⟨c, hc⟩ := h n
  refine ⟨c j, ?_⟩
  rw [hc]
  rfl

end MO453777

theorem OMA.solution : type_of% @OMA.S_mo_453777.main := by
  refine ⟨ℕ → ℤ, inferInstance,
    MO453777.presp_of (fun _ => 2) (fun _ => 3) ⟨-1, 1, ?_⟩
      (MO453777.div_const 2 (by norm_num)) (MO453777.div_const 3 (by norm_num)),
    MO453777.not_speck_of (MO453777.mkLin (fun v j => v j j) (fun _ _ => rfl) (fun _ _ => rfl)) ?_⟩
  · funext j
    show (-1 : ℤ) * 2 + 1 * 3 = 1
    norm_num
  · intro i h
    have h2 := congrFun h i
    rw [MO453777.mkLin_apply] at h2
    have h3 : ((Pi.single i (1 : ℕ → ℤ) : ℕ → ℕ → ℤ) i) i = 1 := by
      rw [Pi.single_eq_same]
      rfl
    rw [h3] at h2
    exact one_ne_zero h2
