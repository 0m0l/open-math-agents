import OMAReductions.R_Erdos770_erdos_770_parts_i_R2

/-!
# The prime-order criterion for the tail of Erdős's function h
Credit: @DTitovAI

A prime dividing all the differences for bases up to m rules out every
earlier cutoff as well. For positive exponents the prime itself cannot be
one of the bases. For exponent zero we are free to choose any larger prime.
-/

open Erdos770

namespace OMA.E770Tail

private def common (m n : ℕ) : ℕ :=
  ((Finset.Icc 2 m).image fun b => b ^ n - 1).gcd id

private lemma divides_common {q m n : ℕ} :
    q ∣ common m n ↔ ∀ b ∈ Finset.Icc 2 m, orderOf (b : ZMod q) ∣ n := by
  unfold common
  rw [Finset.dvd_gcd_iff, Finset.forall_mem_image]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  have hb' : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hb).1
  have hpow : 1 ≤ b ^ n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n hb'.ne')
  change q ∣ b ^ n - 1 ↔ _
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow, Nat.cast_one, Nat.cast_pow,
    sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

private lemma tail_iff (m n : ℕ) :
    (m : ℕ∞) < h n ↔ ∀ k : ℕ, k ≤ m → 2 < k → common k n ≠ 1 := by
  unfold Erdos770.h
  constructor
  · intro hgt k hkm hk he
    apply (not_le.mpr hgt)
    refine le_trans (sInf_le (a := (k : ℕ∞)) ?_) (ENat.natCast_le_natCast.mpr hkm)
    exact ⟨by exact_mod_cast hk, by simpa only [ENat.toNat_natCast, common] using he⟩
  · intro htest
    refine lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self m)) (le_sInf ?_)
    intro x hx
    cases x using ENat.recTopCoe with
    | top => exact le_top
    | coe k =>
      apply ENat.natCast_le_natCast.mpr
      by_contra! hle
      have hk : 2 < (k : ℕ∞) := hx.1
      have hg := hx.2
      rw [ENat.toNat_natCast] at hg
      exact htest k (by omega) (by exact_mod_cast hk) hg

private lemma above {m n q : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hd : q ∣ common m n) : m < q := by
  by_contra! hqm
  have hd' := divides_common.mp hd q (Finset.mem_Icc.mpr ⟨hq.two_le, hqm⟩)
  have ht := orderOf_dvd_iff_pow_eq_one.mp hd'
  let _ : Fact q.Prime := ⟨hq⟩
  rw [ZMod.natCast_self, zero_pow hn] at ht
  exact zero_ne_one ht

end OMA.E770Tail

open OMA.E770Tail in
theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_i_R2.H1 := by
  intro m n
  rw [tail_iff]
  constructor
  · intro htest
    by_cases hm : m < 3
    · exact Or.inl hm
    right
    by_cases hn : n = 0
    · obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (m + 1)
      exact ⟨q, hp, hq, hn.symm ▸ dvd_zero _⟩
    obtain ⟨q, hp, hd⟩ := Nat.exists_prime_and_dvd (htest m le_rfl (by omega))
    exact ⟨q, hp, above hp hn hd, Finset.lcm_dvd_iff.mpr (divides_common.mp hd)⟩
  · rintro (hm | ⟨q, hp, _, hd⟩) k hkm hk
    · omega
    have hq : q ∣ common k n := by
      apply divides_common.mpr
      intro b hb
      exact Finset.lcm_dvd_iff.mp hd b
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1, (Finset.mem_Icc.mp hb).2.trans hkm⟩)
    intro he
    exact hp.not_dvd_one (he ▸ hq)

