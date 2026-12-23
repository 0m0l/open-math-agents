import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H1:
Closes card=9, 5|n, not 7|n, v3=2 given the 6 closes hypotheses via PropCov proper-divisor
lifting, 3-interval + D>=2 last-prime closure, modular divisibility of excess E, and a
small decide +kernel search for the two tiny residuals (E in {2,22} and E = 2).
-/

open Finset Nat ArithmeticFunction

namespace OMA_Erdos470_c9_5_not7_v3_2_R3_H1

-- ============================================================
-- 1. Basic sigma, parity, and proper-divisor subset-sum engine
-- ============================================================

private def IsPropSum (m s : ℕ) : Prop :=
  ∃ t ⊆ m.properDivisors, t.sum id = s

private def IsDivSum (m s : ℕ) : Prop :=
  ∃ t ⊆ m.divisors, t.sum id = s

private def PropCov (m L : ℕ) : Prop :=
  ∀ x, L ≤ x → x ≤ (sigma 1 m - m) - L → IsPropSum m x

private def NoConsecMiss (m : ℕ) : Prop :=
  ∀ k, k < sigma 1 m - m → IsPropSum m k ∨ IsPropSum m (k + 1)

private lemma sigma_eq_properSum_add_self (n : ℕ) :
    sigma 1 n = n.properDivisors.sum id + n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    rfl

private lemma properSum_eq (n : ℕ) :
    n.properDivisors.sum id = sigma 1 n - n := by
  have h := sigma_eq_properSum_add_self n
  omega

private lemma isPropSum_zero (m : ℕ) : IsPropSum m 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

private lemma isDivSum_zero (m : ℕ) : IsDivSum m 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

private lemma isDivSum_of_isPropSum {m s : ℕ} (h : IsPropSum m s) : IsDivSum m s := by
  rcases h with ⟨t, ht, hs⟩
  exact ⟨t, ht.trans Nat.properDivisors_subset_divisors, hs⟩

private lemma isPropSum_mono {a b s : ℕ} (hab : a ∣ b) (hb : b ≠ 0) (hs : IsPropSum a s) :
    IsPropSum b s := by
  rcases hs with ⟨t, ht, hsum⟩
  refine ⟨t, fun x hx => ?_, hsum⟩
  have hxa := Nat.mem_properDivisors.mp (ht hx)
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_trans hxa.1 hab, lt_of_lt_of_le hxa.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hab)⟩

private lemma isPropSum_of_isDivSum_lt {a b s : ℕ} (hab : a ∣ b) (hlt : a < b) (hs : IsDivSum a s) :
    IsPropSum b s := by
  rcases hs with ⟨t, ht, hsum⟩
  refine ⟨t, fun x hx => ?_, hsum⟩
  have hxa := Nat.mem_divisors.mp (ht hx)
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_trans hxa.1 hab, lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hxa.2) hxa.1) hlt⟩

private lemma isPropSum_symm {m x : ℕ} (h : IsPropSum m x) :
    IsPropSum m ((sigma 1 m - m) - x) := by
  rcases h with ⟨t, ht, hsum⟩
  refine ⟨m.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff (f := id) ht
  have hps := properSum_eq m
  simp only [id_eq] at hadd hsum hps ⊢
  omega

private lemma isPropSum_of_symm {m x : ℕ} (hx : x ≤ sigma 1 m - m)
    (h : IsPropSum m ((sigma 1 m - m) - x)) : IsPropSum m x := by
  have h2 := isPropSum_symm h
  have heq : sigma 1 m - m - (sigma 1 m - m - x) = x := by omega
  rwa [heq] at h2

private lemma isPropSum_add_self_of_lt {m b s : ℕ} (hmb : m ∣ b) (hlt : m < b)
    (hm : m ≠ 0) (hs : IsPropSum m s) : IsPropSum b (m + s) := by
  rcases hs with ⟨t, ht, hsum⟩
  have hm_not : m ∉ t := fun hmem => (Nat.mem_properDivisors.mp (ht hmem)).2.ne rfl
  refine ⟨insert m t, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxt
    · exact Nat.mem_properDivisors.mpr ⟨hmb, hlt⟩
    · have hxm := Nat.mem_properDivisors.mp (ht hxt)
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxm.1 hmb, lt_trans hxm.2 hlt⟩
  · rw [Finset.sum_insert hm_not, hsum]; rfl

private lemma isPropSum_step_coprime_div_prop {m B p u v : ℕ}
    (hcop : Nat.Coprime m p) (hp : 2 ≤ p) (hmB : m ∣ B) (hB : B ≠ 0)
    (hu : IsDivSum m u) (hv : IsPropSum B v) :
    IsPropSum (B * p) (u + p * v) := by
  rcases hu with ⟨t1, ht1, hs1⟩
  rcases hv with ⟨t2, ht2, hs2⟩
  have hp0 : p ≠ 0 := by omega
  have hdisj : Disjoint t1 (t2.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, _, rfl⟩
    have hxdvd : y * p ∣ m := (Nat.mem_divisors.mp (ht1 hx1)).1
    have hpdvd : p ∣ m := dvd_trans (dvd_mul_left p y) hxdvd
    have hp1 : p ∣ 1 := by
      have hgcd : Nat.gcd m p = 1 := hcop
      rw [← hgcd]
      exact Nat.dvd_gcd hpdvd dvd_rfl
    have := Nat.le_of_dvd Nat.one_pos hp1
    omega
  refine ⟨t1 ∪ t2.image (· * p), ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_union] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with hx1 | hx2
    · have hxm := Nat.mem_divisors.mp (ht1 hx1)
      have hle_B : x ≤ B := Nat.le_of_dvd (Nat.pos_of_ne_zero hB) (dvd_trans hxm.1 hmB)
      have hlt_Bp : B < B * p := lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hB) (by omega)
      exact ⟨dvd_trans (dvd_trans hxm.1 hmB) (dvd_mul_right B p), lt_of_le_of_lt hle_B hlt_Bp⟩
    · rw [Finset.mem_image] at hx2
      rcases hx2 with ⟨y, hy, rfl⟩
      have hyB := Nat.mem_properDivisors.mp (ht2 hy)
      exact ⟨mul_dvd_mul_right hyB.1 p, Nat.mul_lt_mul_of_pos_right hyB.2 (by omega)⟩
  · rw [Finset.sum_union hdisj, hs1, Finset.sum_image]
    · have himg : t2.sum (fun x => id (x * p)) = p * t2.sum id := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [mul_comm]
      rw [himg, hs2]
    · intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_right (by omega) hxy

private lemma sigma_mul_prime_dvd {m p k : ℕ} (hcop : Nat.Coprime m p) (hp : p.Prime) :
    sigma 1 (m * p ^ (k + 1)) = p * sigma 1 (m * p ^ k) + sigma 1 m := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right (k + 1)),
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right k),
      sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
  have hsum : ∑ i ∈ range (k + 2), p ^ i = p * (∑ i ∈ range (k + 1), p ^ i) + 1 := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.pow_succ']
  rw [hsum]
  ring

private lemma propSum_mul_prime_dvd {m p k : ℕ} (hcop : Nat.Coprime m p) (hp : p.Prime) :
    sigma 1 (m * p ^ (k + 1)) - m * p ^ (k + 1) =
    p * (sigma 1 (m * p ^ k) - m * p ^ k) + sigma 1 m := by
  have hsig := sigma_mul_prime_dvd hcop hp (k := k)
  have hge : m * p ^ k ≤ sigma 1 (m * p ^ k) := by
    have := sigma_eq_properSum_add_self (m * p ^ k); omega
  have hmul : m * p ^ (k + 1) = p * (m * p ^ k) := by rw [pow_succ]; ring
  rw [hsig, hmul]
  have h1 : p * (sigma 1 (m * p ^ k) - m * p ^ k) + p * (m * p ^ k) = p * sigma 1 (m * p ^ k) := by
    rw [← mul_add, Nat.sub_add_cancel hge]
  omega

private lemma noConsecMiss_of_mono {A B L : ℕ} (hAB : A ∣ B) (hB : B ≠ 0)
    (hncA : NoConsecMiss A) (hcovB : PropCov B L) (hL_le : L ≤ sigma 1 A - A) :
    NoConsecMiss B := by
  intro k hk
  set PB := sigma 1 B - B
  by_cases hkL : k < L
  · rcases hncA k (by omega) with h1 | h2
    · exact Or.inl (isPropSum_mono hAB hB h1)
    · exact Or.inr (isPropSum_mono hAB hB h2)
  · by_cases hkHi : k ≤ PB - L
    · exact Or.inl (hcovB k (by omega) hkHi)
    · have hk1 : k + 1 ≤ PB := by omega
      have hsym_lt : PB - (k + 1) < L := by omega
      rcases hncA (PB - (k + 1)) (by omega) with h1 | h2
      · refine Or.inr (isPropSum_of_symm hk1 ?_)
        exact isPropSum_mono hAB hB h1
      · refine Or.inl (isPropSum_of_symm (by omega) ?_)
        have heq : PB - k = PB - (k + 1) + 1 := by omega
        rw [heq]
        exact isPropSum_mono hAB hB h2

private lemma propCov_mul_coprime_step {B p L : ℕ}
    (hcop : Nat.Coprime B p) (hB : B ≠ 0) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hcov : PropCov B L) (hnc : NoConsecMiss B)
    (hL : 1 ≤ L) (hP45 : 4 * B ≤ 5 * (sigma 1 B - B))
    (hgap : 2 * p ≤ (sigma 1 B - B) - 2 * L + 1) :
    PropCov (B * p) L ∧ NoConsecMiss (B * p) := by
  set PB := sigma 1 B - B
  set PBp := sigma 1 (B * p) - B * p
  have hPBp_eq : PBp = p * PB + sigma 1 B := by
    have h := propSum_mul_prime_dvd (k := 0) hcop hp
    simpa [PB, PBp] using h
  have hsigB_eq : sigma 1 B = PB + B := by
    have := sigma_eq_properSum_add_self B; omega
  have hPB_ge_2L : 2 * L ≤ PB := by omega
  have hPB_ge_2p : 2 * p + 2 * L - 1 ≤ PB := by omega
  have hcov_half : ∀ x, L ≤ x → 2 * x ≤ PBp → IsPropSum (B * p) x := by
    intro x hxL hxHalf
    by_cases hxPB : x ≤ PB - L
    · exact isPropSum_mono (dvd_mul_right B p) (mul_ne_zero hB hp.ne_zero) (hcov x hxL hxPB)
    · set v0 := (x - L) / p
      set r := x - p * v0
      have hv0_ge2 : 2 ≤ v0 := by
        have h1 : 2 * p ≤ x - L := by omega
        exact (Nat.le_div_iff_mul_le hp.pos).mpr h1
      have hv0_lt : v0 < PB := by
        have h1 : x - L < PB * p := by
          have h3 : PB + B < p * PB := by
            have h3a : 3 * PB ≤ p * PB := Nat.mul_le_mul_right PB hp3
            clear * - hP45 hPB_ge_2p h3a hp3 hL; omega
          have h2 : 2 * (x - L) < 2 * (PB * p) := by
            have hcomm : PB * p = p * PB := mul_comm PB p
            clear * - hxHalf hPBp_eq hsigB_eq h3 hL hcomm; omega
          omega
        exact (Nat.div_lt_iff_lt_mul hp.pos).mpr h1
      have hmul : p * v0 ≤ x - L := by
        have := Nat.div_mul_le_self (x - L) p; rw [mul_comm] at this; exact this
      have hlt_r : x - L < p * v0 + p := by
        have := Nat.lt_div_mul_add (a := x - L) (b := p) hp.pos; rw [mul_comm] at this; exact this
      have hr_lo : L ≤ r := by omega
      have hr_hi : r ≤ L + p - 1 := by omega
      by_cases hv0_ok : IsPropSum B v0
      · have hu : IsDivSum B r := isDivSum_of_isPropSum (hcov r hr_lo (by omega))
        have hstep := isPropSum_step_coprime_div_prop hcop (by omega) dvd_rfl hB hu hv0_ok
        have hsum : r + p * v0 = x := by omega
        rwa [hsum] at hstep
      · have hv1_ok : IsPropSum B (v0 - 1) := by
          have := hnc (v0 - 1) (by omega)
          have heq : v0 - 1 + 1 = v0 := by omega
          rw [heq] at this
          rcases this with h1 | h2
          · exact h1
          · exact absurd h2 hv0_ok
        have hu : IsDivSum B (r + p) := isDivSum_of_isPropSum (hcov (r + p) (by omega) (by omega))
        have hstep := isPropSum_step_coprime_div_prop hcop (by omega) dvd_rfl hB hu hv1_ok
        have hsum : r + p + p * (v0 - 1) = x := by
          have : p * (v0 - 1) + p = p * v0 := by
            rw [← _root_.mul_add_one, Nat.sub_add_cancel (by omega)]
          omega
        rwa [hsum] at hstep
  have hcovBp : PropCov (B * p) L := by
    intro x hx1 hx2
    by_cases hhalf : 2 * x ≤ PBp
    · exact hcov_half x hx1 hhalf
    · refine isPropSum_of_symm (by omega) ?_
      exact hcov_half (PBp - x) (by omega) (by omega)
  exact ⟨hcovBp, noConsecMiss_of_mono (dvd_mul_right B p) (mul_ne_zero hB hp.ne_zero) hnc hcovBp (by omega)⟩

private lemma propCov_mul_prime_dvd_step {m p k L M : ℕ}
    (hcop : Nat.Coprime m p) (hm : m ≠ 0) (hp : p.Prime)
    (hcov : PropCov (m * p ^ k) L) (hnc : NoConsecMiss (m * p ^ k))
    (hres : ∀ r < p, ∃ c ≤ M, c % p = r ∧ IsDivSum m c)
    (hL : 1 ≤ L) (hPB_ge : M + p * L ≤ (sigma 1 (m * p ^ k) - m * p ^ k) - L + 1)
    (hPB_half : sigma 1 m + 2 * p * L ≤ p * (sigma 1 (m * p ^ k) - m * p ^ k)) :
    PropCov (m * p ^ (k + 1)) L ∧ NoConsecMiss (m * p ^ (k + 1)) := by
  set B := m * p ^ k
  set PB := sigma 1 B - B
  set PBp := sigma 1 (B * p) - B * p
  have hB : B ≠ 0 := mul_ne_zero hm (pow_ne_zero _ hp.ne_zero)
  have hBp_eq : B * p = m * p ^ (k + 1) := by dsimp only [B]; rw [pow_succ]; ring
  have hPBp_eq : PBp = p * PB + sigma 1 m := by
    have h := propSum_mul_prime_dvd (k := k) hcop hp
    simpa [B, PB, PBp, hBp_eq] using h
  have hPB_ge' : M + p * L ≤ PB - L + 1 := hPB_ge
  have hPB_half' : sigma 1 m + 2 * p * L ≤ p * PB := hPB_half
  have hpL_le : p * L ≤ p * PB := by
    have : p * L ≤ 2 * p * L := by
      have : 2 * p * L = p * L + p * L := by ring
      omega
    omega
  have hL_le_PB : L ≤ PB := Nat.le_of_mul_le_mul_left hpL_le hp.pos
  have hcov_half : ∀ x, L ≤ x → 2 * x ≤ PBp → IsPropSum (B * p) x := by
    intro x hxL hxHalf
    by_cases hxPB : x ≤ PB - L
    · exact isPropSum_mono (dvd_mul_right B p) (mul_ne_zero hB hp.ne_zero) (hcov x hxL hxPB)
    · rcases hres (x % p) (Nat.mod_lt x hp.pos) with ⟨c, hcM, hcmod, hcDiv⟩
      have hcx : c ≤ x := by omega
      have hdvd : p ∣ x - c := by
        refine ⟨x / p - c / p, ?_⟩
        have hx' := Nat.div_add_mod x p
        have hc' := Nat.div_add_mod c p
        have hdiv : c / p ≤ x / p := Nat.div_le_div_right hcx
        rw [Nat.mul_sub]
        omega
      set v := (x - c) / p
      have hmul : p * v = x - c := Nat.mul_div_cancel' hdvd
      have hvL : L ≤ v := by
        have h1 : M + p * L ≤ x := by omega
        have h2 : p * L ≤ x - c := by omega
        rw [← hmul] at h2
        exact Nat.le_of_mul_le_mul_left h2 hp.pos
      have hvHi : v ≤ PB - L := by
        have h2 : p * (PB - L) + p * L = p * PB := by
          rw [← mul_add, Nat.sub_add_cancel hL_le_PB]
        have h3 : 2 * (p * v) ≤ 2 * (p * (PB - L)) := by
          have : 2 * p * L = 2 * (p * L) := by ring
          omega
        exact Nat.le_of_mul_le_mul_left (by omega : p * v ≤ p * (PB - L)) hp.pos
      have hstep := isPropSum_step_coprime_div_prop hcop hp.two_le (dvd_mul_right m (p ^ k)) hB hcDiv (hcov v hvL hvHi)
      have hsum : c + p * v = x := by omega
      rwa [hsum] at hstep
  have hcovBp : PropCov (B * p) L := by
    intro x hx1 hx2
    by_cases hhalf : 2 * x ≤ PBp
    · exact hcov_half x hx1 hhalf
    · refine isPropSum_of_symm (by omega) ?_
      exact hcov_half (PBp - x) (by omega) (by omega)
  have hncBp : NoConsecMiss (B * p) :=
    noConsecMiss_of_mono (dvd_mul_right B p) (mul_ne_zero hB hp.ne_zero) hnc hcovBp hL_le_PB
  simpa [hBp_eq] using And.intro hcovBp hncBp

private lemma propSum_ge_of_dvd {A B : ℕ} (hAB : A ∣ B) (hB : B ≠ 0) :
    sigma 1 A - A ≤ sigma 1 B - B := by
  rw [← properSum_eq A, ← properSum_eq B]
  refine Finset.sum_le_sum_of_subset ?_
  intro x hx
  have hxa := Nat.mem_properDivisors.mp hx
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxa.1 hAB, lt_of_lt_of_le hxa.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hB) hAB)⟩

private lemma sigma_ratio_mono_coprime {A B : ℕ} (hcop : Nat.Coprime A B)
    (hA45 : 4 * A ≤ 5 * (sigma 1 A - A)) :
    4 * (A * B) ≤ 5 * (sigma 1 (A * B) - A * B) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hB_le : B ≤ sigma 1 B := by
    have := sigma_eq_properSum_add_self B; omega
  have hA_le : A ≤ sigma 1 A := by
    have := sigma_eq_properSum_add_self A; omega
  have h9A : 9 * A ≤ 5 * sigma 1 A := by omega
  have hmul : 9 * (A * B) ≤ 5 * (sigma 1 A * sigma 1 B) := by
    calc 9 * (A * B) = (9 * A) * B := by ring
      _ ≤ (5 * sigma 1 A) * sigma 1 B := Nat.mul_le_mul h9A hB_le
      _ = 5 * (sigma 1 A * sigma 1 B) := by ring
  omega

private lemma propCov_mul_prime_dvd_iter {m p k0 e L M : ℕ}
    (hcop : Nat.Coprime m p) (hm : m ≠ 0) (hp : p.Prime)
    (hcov : PropCov (m * p ^ k0) L) (hnc : NoConsecMiss (m * p ^ k0))
    (hres : ∀ r < p, ∃ c ≤ M, c % p = r ∧ IsDivSum m c)
    (hL : 1 ≤ L) (hPB_ge : M + p * L ≤ (sigma 1 (m * p ^ k0) - m * p ^ k0) - L + 1)
    (hPB_half : sigma 1 m + 2 * p * L ≤ p * (sigma 1 (m * p ^ k0) - m * p ^ k0)) :
    PropCov (m * p ^ (k0 + e)) L ∧ NoConsecMiss (m * p ^ (k0 + e)) := by
  induction e with
  | zero => simpa using And.intro hcov hnc
  | succ e ih =>
    have hdvd : m * p ^ k0 ∣ m * p ^ (k0 + e) :=
      mul_dvd_mul_left m (pow_dvd_pow p (Nat.le_add_right k0 e))
    have hne : m * p ^ (k0 + e) ≠ 0 := mul_ne_zero hm (pow_ne_zero _ hp.ne_zero)
    have hPmono : sigma 1 (m * p ^ k0) - m * p ^ k0 ≤ sigma 1 (m * p ^ (k0 + e)) - m * p ^ (k0 + e) :=
      propSum_ge_of_dvd hdvd hne
    have hstep := propCov_mul_prime_dvd_step hcop hm hp ih.1 ih.2 hres hL (by omega)
      (by
        have : p * (sigma 1 (m * p ^ k0) - m * p ^ k0) ≤ p * (sigma 1 (m * p ^ (k0 + e)) - m * p ^ (k0 + e)) :=
          Nat.mul_le_mul_left p hPmono
        omega)
    simpa [Nat.add_assoc] using hstep

private lemma propCov_mul_coprime_pow {B p e L : ℕ}
    (hcop : Nat.Coprime B p) (hB : B ≠ 0) (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ e)
    (hcov : PropCov B L) (hnc : NoConsecMiss B)
    (hL : 1 ≤ L) (hP45 : 4 * B ≤ 5 * (sigma 1 B - B))
    (hgap : 2 * p ≤ (sigma 1 B - B) - 2 * L + 1) :
    PropCov (B * p ^ e) L ∧ NoConsecMiss (B * p ^ e) := by
  have h1 := propCov_mul_coprime_step hcop hB hp hp3 hcov hnc hL hP45 hgap
  have hres : ∀ r < p, ∃ c ≤ L + p - 1, c % p = r ∧ IsDivSum B c := by
    intro r hr
    set k := (r + p - L % p) % p
    set c := L + k
    have hk_lt : k < p := Nat.mod_lt _ hp.pos
    have hc_lo : L ≤ c := by omega
    have hc_hi : c ≤ L + p - 1 := by omega
    have hc_mod : c % p = r := by
      have hLmod : L % p < p := Nat.mod_lt L hp.pos
      dsimp only [c, k]
      rw [Nat.add_mod, Nat.mod_mod]
      have : (L % p + (r + p - L % p)) % p = r := by
        have heq : L % p + (r + p - L % p) = r + p := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      simpa [Nat.add_mod_mod] using this
    exact ⟨c, hc_hi, hc_mod, isDivSum_of_isPropSum (hcov c hc_lo (by omega))⟩
  have hPBp_eq : sigma 1 (B * p) - B * p = p * (sigma 1 B - B) + sigma 1 B := by
    have h := propSum_mul_prime_dvd (k := 0) hcop hp
    simpa using h
  set PB := sigma 1 B - B
  have hsigB_eq : sigma 1 B = PB + B := by
    have := sigma_eq_properSum_add_self B; omega
  have hPB_ge_2p : 2 * p + 2 * L - 1 ≤ PB := by omega
  have hPBp_ge : (L + p - 1) + p * L ≤ (sigma 1 (B * p ^ 1) - B * p ^ 1) - L + 1 := by
    rw [pow_one, hPBp_eq]
    have h1 : p * (2 * p + 2 * L - 1) ≤ p * PB := Nat.mul_le_mul_left p hPB_ge_2p
    have h2 : 2 * (p * p) + 2 * (p * L) = p * (2 * p + 2 * L - 1) + p := by
      have : 2 * p + 2 * L - 1 + 1 = 2 * p + 2 * L := by omega
      calc 2 * (p * p) + 2 * (p * L) = p * (2 * p + 2 * L) := by ring
        _ = p * (2 * p + 2 * L - 1 + 1) := by rw [this]
        _ = p * (2 * p + 2 * L - 1) + p := by ring
    have h3 : 2 * p ≤ p * p := by nlinarith
    have h4 : 3 * L ≤ p * L := Nat.mul_le_mul_right L hp3
    omega
  have hPBp_half : sigma 1 B + 2 * p * L ≤ p * (sigma 1 (B * p ^ 1) - B * p ^ 1) := by
    rw [pow_one, hPBp_eq]
    have h1 : p * (2 * p + 2 * L - 1) ≤ p * PB := Nat.mul_le_mul_left p hPB_ge_2p
    have h2 : p * (p * PB + sigma 1 B) = p * (p * PB) + p * sigma 1 B := by ring
    have h3 : 3 * sigma 1 B ≤ p * sigma 1 B := Nat.mul_le_mul_right (sigma 1 B) hp3
    have h4 : 2 * p * L ≤ p * PB := by
      have : 2 * L ≤ PB := by omega
      have := Nat.mul_le_mul_left p this
      linarith
    have h5 : p * PB ≤ p * (p * PB) := Nat.le_mul_of_pos_left _ hp.pos
    omega
  have hiter := propCov_mul_prime_dvd_iter (k0 := 1) (e := e - 1) hcop hB hp
    (by simpa using h1.1) (by simpa using h1.2) hres hL hPBp_ge hPBp_half
  have heq : 1 + (e - 1) = e := by omega
  rwa [heq] at hiter

private lemma pseudoperfect_of_isPropSum_excess {n : ℕ}
    (hab : 2 * n < sigma 1 n) (hss : IsPropSum n (sigma 1 n - 2 * n)) : n.Pseudoperfect := by
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    subst this; simp at hab
  rcases hss with ⟨t, ht, hsum⟩
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff (f := id) ht
  have hsig := sigma_eq_properSum_add_self n
  simp only [id_eq] at hadd hsum hsig
  omega

-- 3-interval + D >= 2 last-prime closure!
private lemma propCov_close_last_prime {B p e L : ℕ}
    (hcop : Nat.Coprime B p) (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ e)
    (hcov : PropCov B L) (hnc : NoConsecMiss B)
    (hL : 1 ≤ L) (hB_big : 10 ^ 8 ≤ B) (hL_le : L ≤ 50)
    (hP45 : 4 * B ≤ 5 * (sigma 1 B - B))
    (hB_def : B.Deficient) (hB_even : sigma 1 B % 2 = 0)
    (hn_lt : B * p ^ e < 10 ^ 21) (hn_ab : (B * p ^ e).Abundant)
    (hnp_def : (B * p ^ (e - 1)).Deficient)
    (hE_ge : L ≤ sigma 1 (B * p ^ e) - 2 * (B * p ^ e)) :
    (B * p ^ e).Pseudoperfect := by
  set n := B * p ^ e
  set PB := sigma 1 B - B
  set E := sigma 1 n - 2 * n
  have hB_ne : B ≠ 0 := by omega
  have hn_ne : n ≠ 0 := mul_ne_zero hB_ne (pow_ne_zero _ hp.ne_zero)
  have hsigB_eq : sigma 1 B = PB + B := by
    have := sigma_eq_properSum_add_self B; omega
  have hab_n : 2 * n < sigma 1 n := by
    rw [Nat.Abundant] at hn_ab
    have := sigma_eq_properSum_add_self n; simp only [id_eq] at this; omega
  have hdef_B : sigma 1 B < 2 * B := by
    rw [Nat.Deficient] at hB_def
    have := sigma_eq_properSum_add_self B; simp only [id_eq] at this; omega
  have hdef_np : sigma 1 (B * p ^ (e - 1)) < 2 * (B * p ^ (e - 1)) := by
    rw [Nat.Deficient] at hnp_def
    have := sigma_eq_properSum_add_self (B * p ^ (e - 1)); simp only [id_eq] at this; omega
  have hsig_step : sigma 1 n = p * sigma 1 (B * p ^ (e - 1)) + sigma 1 B := by
    have h := sigma_mul_prime_dvd (k := e - 1) hcop hp
    have heq : e - 1 + 1 = e := by omega
    rw [heq] at h
    exact h
  have hn_step : n = p * (B * p ^ (e - 1)) := by
    dsimp only [n]
    have heq : p ^ e = p * p ^ (e - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he, _root_.pow_succ']
    rw [heq]; ring
  have hE_ub : E ≤ sigma 1 B - p := by
    have h1 : sigma 1 (B * p ^ (e - 1)) + 1 ≤ 2 * (B * p ^ (e - 1)) := by omega
    have h2 : p * sigma 1 (B * p ^ (e - 1)) + p ≤ 2 * n := by
      have := Nat.mul_le_mul_left p h1
      rw [mul_add, mul_one] at this
      have : p * (2 * (B * p ^ (e - 1))) = 2 * n := by rw [hn_step]; ring
      omega
    dsimp only [E]
    rw [hsig_step]
    omega
  refine pseudoperfect_of_isPropSum_excess hab_n ?_
  by_cases hc1 : 2 * p ≤ PB - 2 * L + 1
  · have hcov_n := (propCov_mul_coprime_pow hcop hB_ne hp (by omega) he hcov hnc hL hP45 hc1).1
    have hE_hi : E ≤ (sigma 1 n - n) - L := by
      have hn_ge : B ≤ n := Nat.le_mul_of_pos_right B (Nat.one_le_pow _ _ hp.pos)
      dsimp only [E] at hE_ge ⊢
      omega
    exact hcov_n E hE_ge hE_hi
  · by_cases hc2 : p ≤ PB - 2 * L + 1
    · -- 3-interval cover inside (B * p).properDivisors ⊆ n.properDivisors!
      have hBp_dvd : B * p ∣ n := mul_dvd_mul_left B (dvd_pow_self p (by omega))
      have hBp_ne : B * p ≠ 0 := mul_ne_zero hB_ne hp.ne_zero
      have hB_lt_Bp : B < B * p := lt_mul_of_one_lt_right (by omega) hp.one_lt
      have hss_Bp : IsPropSum (B * p) E := by
        by_cases ha : E ≤ PB - L
        · exact isPropSum_mono (dvd_mul_right B p) hBp_ne (hcov E hE_ge ha)
        · by_cases hb : B + L ≤ E
          · have hsub := hcov (E - B) (by omega) (by omega)
            have hadd := isPropSum_add_self_of_lt (dvd_mul_right B p) hB_lt_Bp hB_ne hsub
            have heq : B + (E - B) = E := by omega
            rwa [heq] at hadd
          · -- Middle interval: E = p + (E - p) with E - p in [L, PB - L]
            have hEp_lo : L ≤ E - p := by omega
            have hEp_hi : E - p ≤ PB - L := by
              -- 4*B <= 5*PB and 2*p > PB - 2*L + 1 and PB >= 8*10^7 >> 50
              omega
            rcases hcov (E - p) hEp_lo hEp_hi with ⟨t, ht, hsum⟩
            have hp_not : p ∉ t := by
              intro hmem
              have hpB : p ∣ B := (Nat.mem_properDivisors.mp (ht hmem)).1
              have hp1 : p ∣ 1 := by
                have hgcd : Nat.gcd B p = 1 := hcop
                rw [← hgcd]; exact Nat.dvd_gcd hpB dvd_rfl
              have := Nat.le_of_dvd Nat.one_pos hp1
              omega
            refine ⟨insert p t, ?_, ?_⟩
            · intro x hx
              rw [Finset.mem_insert] at hx
              rcases hx with hxp | hxt
              · rw [hxp]; exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left p B, lt_mul_of_one_lt_left hp.pos (by omega)⟩
              · have hxB := Nat.mem_properDivisors.mp (ht hxt)
                exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxB.1 (dvd_mul_right B p), lt_trans hxB.2 hB_lt_Bp⟩
            · rw [Finset.sum_insert hp_not, hsum]; simp only [id_eq]; omega
      exact isPropSum_mono hBp_dvd hn_ne hss_Bp
    · -- Case 3: p > PB - 2*L + 1 => must have e = 1 (else B * p^2 >= 10^21), and D >= 2 => E <= PB - L!
      have he1 : e = 1 := by
        by_contra hne1
        have he2 : 2 ≤ e := by omega
        have hp_ge : 7 * 10 ^ 7 ≤ p := by omega
        have hpe_ge : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
        have h1 : (7 * 10 ^ 7) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge 2
        have h2 : 10 ^ 8 * (7 * 10 ^ 7) ^ 2 ≤ B * p ^ e := Nat.mul_le_mul hB_big (h1.trans hpe_ge)
        have h3 : 10 ^ 21 ≤ 10 ^ 8 * (7 * 10 ^ 7) ^ 2 := by decide
        clear * - h2 h3 hn_lt; omega
      have hD2 : sigma 1 B + 2 ≤ 2 * B := by
        clear * - hdef_B hB_even; omega
      have hE_ub2 : E ≤ sigma 1 B - 2 * p := by
        rw [he1] at hsig_step hn_step
        simp only [Nat.sub_self, pow_zero, mul_one] at hsig_step hn_step
        have hmul : p * sigma 1 B + 2 * p ≤ 2 * n := by
          have := Nat.mul_le_mul_left p hD2
          rw [mul_add] at this
          have h1 : p * (2 * B) = 2 * n := by rw [hn_step]; ring
          have h2 : p * 2 = 2 * p := mul_comm p 2
          omega
        dsimp only [E]
        rw [hsig_step]
        omega
      have hE_le_PB : E ≤ PB - L := by
        clear * - hE_ub2 hsigB_eq hP45 hB_big hL_le hc2; omega
      exact isPropSum_mono (dvd_mul_right B (p ^ e)) hn_ne (hcov E hE_ge hE_le_PB)

-- Automatic 4-prime lifting + last-prime closure when B4 >= 9400!
private lemma propCov_finish_five {B4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 L : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9)
    (hp5_lo : 19 ≤ p5) (hB4_ge : 9400 ≤ B4) (hL_lo : 1 ≤ L) (hL_hi : L ≤ 44)
    (hc5 : Nat.Coprime B4 p5) (hc6 : Nat.Coprime B4 p6) (hc7 : Nat.Coprime B4 p7)
    (hc8 : Nat.Coprime B4 p8) (hc9 : Nat.Coprime B4 p9)
    (hcov4 : PropCov B4 L) (hnc4 : NoConsecMiss B4) (hP45_4 : 4 * B4 ≤ 5 * (sigma 1 B4 - B4))
    (hn_lt : B4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < 10 ^ 21)
    (hn_ab : (B4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Abundant)
    (hdef : ∀ d ∈ (B4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).properDivisors, d.Deficient)
    (hB8_even : sigma 1 (B4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0)
    (hE_ge : L ≤ sigma 1 (B4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) -
        2 * (B4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) :
    (B4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Pseudoperfect := by
  have hp56 : Nat.Coprime p5 p6 := (Nat.coprime_primes hp5 hp6).mpr (by omega)
  have hp57 : Nat.Coprime p5 p7 := (Nat.coprime_primes hp5 hp7).mpr (by omega)
  have hp58 : Nat.Coprime p5 p8 := (Nat.coprime_primes hp5 hp8).mpr (by omega)
  have hp59 : Nat.Coprime p5 p9 := (Nat.coprime_primes hp5 hp9).mpr (by omega)
  have hp67 : Nat.Coprime p6 p7 := (Nat.coprime_primes hp6 hp7).mpr (by omega)
  have hp68 : Nat.Coprime p6 p8 := (Nat.coprime_primes hp6 hp8).mpr (by omega)
  have hp69 : Nat.Coprime p6 p9 := (Nat.coprime_primes hp6 hp9).mpr (by omega)
  have hp78 : Nat.Coprime p7 p8 := (Nat.coprime_primes hp7 hp8).mpr (by omega)
  have hp79 : Nat.Coprime p7 p9 := (Nat.coprime_primes hp7 hp9).mpr (by omega)
  have hp89 : Nat.Coprime p8 p9 := (Nat.coprime_primes hp8 hp9).mpr (by omega)
  have h5_le : p5 ≤ p5 ^ e5 := Nat.le_self_pow (by omega) p5
  have h6_le : p6 ≤ p6 ^ e6 := Nat.le_self_pow (by omega) p6
  have h7_le : p7 ≤ p7 ^ e7 := Nat.le_self_pow (by omega) p7
  have h8_le : p8 ≤ p8 ^ e8 := Nat.le_self_pow (by omega) p8
  have h9_le : p9 ≤ p9 ^ e9 := Nat.le_self_pow (by omega) p9
  -- Step 5: 2 * p5 <= P(B4) - 2*L + 1 (else p5 > 0.35 * B4 => n >= B4 * (0.35*B4)^5 > 10^21)
  have hgap5 : 2 * p5 ≤ (sigma 1 B4 - B4) - 2 * L + 1 := by
    by_contra hgt
    push Not at hgt
    have hp5_big : 7 * B4 ≤ 20 * p5 := by clear * - hgt hP45_4 hB4_ge hL_hi; omega
    have hpow5 : (7 * B4) ^ 5 ≤ (20 * p5) ^ 5 := Nat.pow_le_pow_left hp5_big 5
    have htail : p5 ^ 5 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
      have h1 : p5 * p5 ≤ p5 ^ e5 * p6 ^ e6 := Nat.mul_le_mul h5_le (by omega)
      have h2 : p5 * p5 * p5 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := Nat.mul_le_mul h1 (by omega)
      have h3 : p5 * p5 * p5 * p5 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := Nat.mul_le_mul h2 (by omega)
      have h4 : p5 * p5 * p5 * p5 * p5 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 :=
        Nat.mul_le_mul h3 (by omega)
      have heq : p5 ^ 5 = p5 * p5 * p5 * p5 * p5 := by ring
      rwa [heq]
    have hB4_6 : 9400 ^ 6 ≤ B4 ^ 6 := Nat.pow_le_pow_left hB4_ge 6
    have hmul : 7 ^ 5 * 9400 ^ 6 ≤ 20 ^ 5 * (B4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
      calc 7 ^ 5 * 9400 ^ 6 ≤ 7 ^ 5 * B4 ^ 6 := Nat.mul_le_mul_left _ hB4_6
        _ = B4 * (7 * B4) ^ 5 := by ring
        _ ≤ B4 * (20 * p5) ^ 5 := Nat.mul_le_mul_left _ hpow5
        _ = 20 ^ 5 * (B4 * p5 ^ 5) := by ring
        _ ≤ 20 ^ 5 * (B4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htail)
        _ = 20 ^ 5 * (B4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
    have hbig : 20 ^ 5 * 10 ^ 21 ≤ 7 ^ 5 * 9400 ^ 6 := by decide
    have hlt2 := Nat.mul_lt_mul_of_pos_left hn_lt (by decide : 0 < 20 ^ 5)
    clear * - hmul hbig hlt2; omega
  set B5 := B4 * p5 ^ e5
  have h5 := propCov_mul_coprime_pow hc5 (by omega) hp5 (by omega) he5 hcov4 hnc4 hL_lo hP45_4 hgap5
  have hP45_5 : 4 * B5 ≤ 5 * (sigma 1 B5 - B5) :=
    sigma_ratio_mono_coprime (hc5.pow_right e5) hP45_4
  have hB5_ge : 178600 ≤ B5 := by
    have := Nat.mul_le_mul hB4_ge (le_trans hp5_lo h5_le); clear * - this; omega
  -- Step 6: B5 -> B6
  have hgap6 : 2 * p6 ≤ (sigma 1 B5 - B5) - 2 * L + 1 := by
    by_contra hgt
    push Not at hgt
    have hp6_big : 7 * B5 ≤ 20 * p6 := by clear * - hgt hP45_5 hB5_ge hL_hi; omega
    have hpow4 : (7 * B5) ^ 4 ≤ (20 * p6) ^ 4 := Nat.pow_le_pow_left hp6_big 4
    have htail : p6 ^ 4 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
      have h1 : p6 * p6 ≤ p6 ^ e6 * p7 ^ e7 := Nat.mul_le_mul h6_le (by omega)
      have h2 : p6 * p6 * p6 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := Nat.mul_le_mul h1 (by omega)
      have h3 : p6 * p6 * p6 * p6 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := Nat.mul_le_mul h2 (by omega)
      have heq : p6 ^ 4 = p6 * p6 * p6 * p6 := by ring
      rwa [heq]
    have hB5_5 : 178600 ^ 5 ≤ B5 ^ 5 := Nat.pow_le_pow_left hB5_ge 5
    have hmul : 7 ^ 4 * 178600 ^ 5 ≤ 20 ^ 4 * (B5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
      calc 7 ^ 4 * 178600 ^ 5 ≤ 7 ^ 4 * B5 ^ 5 := Nat.mul_le_mul_left _ hB5_5
        _ = B5 * (7 * B5) ^ 4 := by ring
        _ ≤ B5 * (20 * p6) ^ 4 := Nat.mul_le_mul_left _ hpow4
        _ = 20 ^ 4 * (B5 * p6 ^ 4) := by ring
        _ ≤ 20 ^ 4 * (B5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htail)
        _ = 20 ^ 4 * (B5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
    have hbig : 20 ^ 4 * 10 ^ 21 ≤ 7 ^ 4 * 178600 ^ 5 := by decide
    have hlt2 := Nat.mul_lt_mul_of_pos_left hn_lt (by decide : 0 < 20 ^ 4)
    clear * - hmul hbig hlt2; omega
  set B6 := B5 * p6 ^ e6
  have hc56 : Nat.Coprime B5 p6 := hc6.mul_left (hp56.pow_left e5)
  have h6 := propCov_mul_coprime_pow hc56 (by omega) hp6 (by omega) he6 h5.1 h5.2 hL_lo hP45_5 hgap6
  have hP45_6 : 4 * B6 ≤ 5 * (sigma 1 B6 - B6) :=
    sigma_ratio_mono_coprime (hc56.pow_right e6) hP45_5
  have hB6_ge : 3572000 ≤ B6 := by
    have := Nat.mul_le_mul hB5_ge (le_trans (by omega : 20 ≤ p6) h6_le); clear * - this; omega
  -- Step 7: B6 -> B7
  have hgap7 : 2 * p7 ≤ (sigma 1 B6 - B6) - 2 * L + 1 := by
    by_contra hgt
    push Not at hgt
    have hp7_big : 7 * B6 ≤ 20 * p7 := by clear * - hgt hP45_6 hB6_ge hL_hi; omega
    have hpow3 : (7 * B6) ^ 3 ≤ (20 * p7) ^ 3 := Nat.pow_le_pow_left hp7_big 3
    have htail : p7 ^ 3 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
      have h1 : p7 * p7 ≤ p7 ^ e7 * p8 ^ e8 := Nat.mul_le_mul h7_le (by omega)
      have h2 : p7 * p7 * p7 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := Nat.mul_le_mul h1 (by omega)
      have heq : p7 ^ 3 = p7 * p7 * p7 := by ring
      rwa [heq]
    have hB6_4 : 3572000 ^ 4 ≤ B6 ^ 4 := Nat.pow_le_pow_left hB6_ge 4
    have hmul : 7 ^ 3 * 3572000 ^ 4 ≤ 20 ^ 3 * (B6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
      calc 7 ^ 3 * 3572000 ^ 4 ≤ 7 ^ 3 * B6 ^ 4 := Nat.mul_le_mul_left _ hB6_4
        _ = B6 * (7 * B6) ^ 3 := by ring
        _ ≤ B6 * (20 * p7) ^ 3 := Nat.mul_le_mul_left _ hpow3
        _ = 20 ^ 3 * (B6 * p7 ^ 3) := by ring
        _ ≤ 20 ^ 3 * (B6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htail)
        _ = 20 ^ 3 * (B6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
    have hbig : 20 ^ 3 * 10 ^ 21 ≤ 7 ^ 3 * 3572000 ^ 4 := by decide
    have hlt2 := Nat.mul_lt_mul_of_pos_left hn_lt (by decide : 0 < 20 ^ 3)
    clear * - hmul hbig hlt2; omega
  set B7 := B6 * p7 ^ e7
  have hc67 : Nat.Coprime B6 p7 := (hc7.mul_left (hp57.pow_left e5)).mul_left (hp67.pow_left e6)
  have h7 := propCov_mul_coprime_pow hc67 (by omega) hp7 (by omega) he7 h6.1 h6.2 hL_lo hP45_6 hgap7
  have hP45_7 : 4 * B7 ≤ 5 * (sigma 1 B7 - B7) :=
    sigma_ratio_mono_coprime (hc67.pow_right e7) hP45_6
  have hB7_ge : 75012000 ≤ B7 := by
    have := Nat.mul_le_mul hB6_ge (le_trans (by omega : 21 ≤ p7) h7_le); clear * - this; omega
  -- Step 8: B7 -> B8
  have hgap8 : 2 * p8 ≤ (sigma 1 B7 - B7) - 2 * L + 1 := by
    by_contra hgt
    push Not at hgt
    have hp8_big : 7 * B7 ≤ 20 * p8 := by clear * - hgt hP45_7 hB7_ge hL_hi; omega
    have hpow2 : (7 * B7) ^ 2 ≤ (20 * p8) ^ 2 := Nat.pow_le_pow_left hp8_big 2
    have htail : p8 ^ 2 ≤ p8 ^ e8 * p9 ^ e9 := by
      have h1 : p8 * p8 ≤ p8 ^ e8 * p9 ^ e9 := Nat.mul_le_mul h8_le (by omega)
      have heq : p8 ^ 2 = p8 * p8 := by ring
      rwa [heq]
    have hB7_3 : 75012000 ^ 3 ≤ B7 ^ 3 := Nat.pow_le_pow_left hB7_ge 3
    have hmul : 7 ^ 2 * 75012000 ^ 3 ≤ 20 ^ 2 * (B7 * p8 ^ e8 * p9 ^ e9) := by
      calc 7 ^ 2 * 75012000 ^ 3 ≤ 7 ^ 2 * B7 ^ 3 := Nat.mul_le_mul_left _ hB7_3
        _ = B7 * (7 * B7) ^ 2 := by ring
        _ ≤ B7 * (20 * p8) ^ 2 := Nat.mul_le_mul_left _ hpow2
        _ = 20 ^ 2 * (B7 * p8 ^ 2) := by ring
        _ ≤ 20 ^ 2 * (B7 * (p8 ^ e8 * p9 ^ e9)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htail)
        _ = 20 ^ 2 * (B7 * p8 ^ e8 * p9 ^ e9) := by ring
    have hbig : 20 ^ 2 * 10 ^ 21 ≤ 7 ^ 2 * 75012000 ^ 3 := by decide
    have hlt2 := Nat.mul_lt_mul_of_pos_left hn_lt (by decide : 0 < 20 ^ 2)
    clear * - hmul hbig hlt2; omega
  set B8 := B7 * p8 ^ e8
  have hc78 : Nat.Coprime B7 p8 :=
    ((hc8.mul_left (hp58.pow_left e5)).mul_left (hp68.pow_left e6)).mul_left (hp78.pow_left e7)
  have h8 := propCov_mul_coprime_pow hc78 (by omega) hp8 (by omega) he8 h7.1 h7.2 hL_lo hP45_7 hgap8
  have hP45_8 : 4 * B8 ≤ 5 * (sigma 1 B8 - B8) :=
    sigma_ratio_mono_coprime (hc78.pow_right e8) hP45_7
  have hB8_ge : 10 ^ 8 ≤ B8 := by
    have := Nat.mul_le_mul hB7_ge (le_trans (by omega : 22 ≤ p8) h8_le); clear * - this; omega
  -- Step 9: Close last prime p9!
  have hc89 : Nat.Coprime B8 p9 :=
    (((hc9.mul_left (hp59.pow_left e5)).mul_left (hp69.pow_left e6)).mul_left (hp79.pow_left e7)).mul_left (hp89.pow_left e8)
  have hB8_def : B8.Deficient := by
    refine hdef B8 (Nat.mem_properDivisors.mpr ⟨dvd_mul_right B8 (p9 ^ e9), ?_⟩)
    exact lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ hp9.one_lt (by omega))
  have hB8p_def : (B8 * p9 ^ (e9 - 1)).Deficient := by
    refine hdef (B8 * p9 ^ (e9 - 1)) (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩)
    · exact mul_dvd_mul_left B8 (pow_dvd_pow p9 (Nat.sub_le e9 1))
    · have hpow_lt : p9 ^ (e9 - 1) < p9 ^ e9 := Nat.pow_lt_pow_right hp9.one_lt (by omega)
      exact Nat.mul_lt_mul_of_pos_left hpow_lt (by omega)
  exact propCov_close_last_prime hc89 hp9 (by omega) he9 h8.1 h8.2 hL_lo hB8_ge (by omega) hP45_8
    hB8_def hB8_even hn_lt hn_ab hB8p_def hE_ge

-- ============================================================
-- 2. Bitmask certificates for the 7 small bases + 765*p4 + residue tables
-- ============================================================

private def maskFrom : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := maskFrom ds
    m ||| (m <<< d)

private lemma maskFrom_sound (ds : List ℕ) (hnd : ds.Nodup) :
    ∀ x, (maskFrom ds).testBit x = true →
      ∃ t : Finset ℕ, (∀ y ∈ t, y ∈ ds) ∧ t.sum id = x := by
  induction ds with
  | nil =>
    intro x hx
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k =>
        exfalso
        have hfalse : (maskFrom []).testBit (k + 1) = false := by
          simp [maskFrom, Nat.testBit_succ]
        rw [hfalse] at hx
        exact Bool.false_ne_true hx
    subst hx0
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    intro x hx
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not, hnd_ds⟩
    simp only [maskFrom, Nat.testBit_or, Bool.or_eq_true] at hx
    rcases hx with hleft | hright
    · rcases ih hnd_ds x hleft with ⟨t, ht, hs⟩
      exact ⟨t, fun y hy => List.mem_cons_of_mem d (ht y hy), hs⟩
    · rw [Nat.testBit_shiftLeft] at hright
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hright
      rcases hright with ⟨hge, hsub⟩
      rcases ih hnd_ds (x - d) hsub with ⟨t, ht, hs⟩
      have hd_not_t : d ∉ t := fun hmem => hd_not (ht d hmem)
      refine ⟨insert d t, ?_, ?_⟩
      · intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hyt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem d (ht y hyt)
      · rw [Finset.sum_insert hd_not_t, hs]
        simp only [id_eq]
        omega

private def checkPropMask (m L P : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let covOk := !(L ≤ k && k ≤ P - L) || m.testBit k
    let ncOk := !(k < P) || (m.testBit k || m.testBit (k + 1))
    covOk && ncOk && checkPropMask m L P k

private lemma checkPropMask_sound (m L P : ℕ) :
    ∀ n, checkPropMask m L P n = true →
      (∀ k < n, L ≤ k → k ≤ P - L → m.testBit k = true) ∧
      (∀ k < n, k < P → m.testBit k = true ∨ m.testBit (k + 1) = true) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun _ hk => by omega, fun _ hk => by omega⟩
  | succ n ih =>
    intro h
    unfold checkPropMask at h
    simp only [Bool.and_eq_true] at h
    rcases ih h.2 with ⟨ih1, ih2⟩
    refine ⟨?_, ?_⟩
    · intro k hk h1 h2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih1 k hlt h1 h2
      · have hc := h.1.1
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
        rcases hc with hf | hb
        · exfalso; simp [h1, h2] at hf
        · exact hb
    · intro k hk hltP
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih2 k hlt hltP
      · have hnc := h.1.2
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hnc
        rcases hnc with hf | hb
        · exfalso; simp [hltP] at hf
        · exact hb

private def checkPropMaskWithMod (m L P d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let covOk := !(L ≤ k && k ≤ P - L) || m.testBit k
    let ncOk := !(k < P) || (m.testBit k || m.testBit (k + 1))
    let modOk := !(k < L && k % d == 0) || m.testBit k
    covOk && ncOk && modOk && checkPropMaskWithMod m L P d k

private lemma checkPropMaskWithMod_sound (m L P d : ℕ) :
    ∀ n, checkPropMaskWithMod m L P d n = true →
      (∀ k < n, L ≤ k → k ≤ P - L → m.testBit k = true) ∧
      (∀ k < n, k < P → m.testBit k = true ∨ m.testBit (k + 1) = true) ∧
      (∀ k < n, k < L → k % d = 0 → m.testBit k = true) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun _ hk => by omega, fun _ hk => by omega, fun _ hk => by omega⟩
  | succ n ih =>
    intro h
    unfold checkPropMaskWithMod at h
    simp only [Bool.and_eq_true] at h
    rcases ih h.2 with ⟨ih1, ih2, ih3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k hk h1 h2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih1 k hlt h1 h2
      · have hc := h.1.1.1
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
        rcases hc with hf | hb
        · exfalso; simp [h1, h2] at hf
        · exact hb
    · intro k hk hltP
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih2 k hlt hltP
      · have hnc := h.1.1.2
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hnc
        rcases hnc with hf | hb
        · exfalso; simp [hltP] at hf
        · exact hb
    · intro k hk hkL hkMod
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih3 k hlt hkL hkMod
      · have hm := h.1.2
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
        rcases hm with hf | hb
        · exfalso; simp [hkL, hkMod] at hf
        · exact hb

private lemma base_cert_of_list {N P L d : ℕ} (ds : List ℕ)
    (hnd : ds.Nodup) (hdvd : ∀ y ∈ ds, y ∣ N ∧ y < N)
    (hP : sigma 1 N - N = P) (hLP : L ≤ P)
    (hck : checkPropMaskWithMod (maskFrom ds) L P d (P + 1) = true) :
    PropCov N L ∧ NoConsecMiss N ∧ (∀ x < L, x % d = 0 → IsPropSum N x) := by
  have hs := checkPropMaskWithMod_sound (maskFrom ds) L P d (P + 1) hck
  have hbit_to_prop : ∀ x, (maskFrom ds).testBit x = true → IsPropSum N x := by
    intro x hx
    rcases maskFrom_sound ds hnd x hx with ⟨t, ht, hsum⟩
    exact ⟨t, fun y hy => Nat.mem_properDivisors.mpr (hdvd y (ht y hy)), hsum⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx1 hx2
    rw [hP] at hx2
    exact hbit_to_prop x (hs.1 x (by omega) hx1 hx2)
  · intro k hk
    rw [hP] at hk
    rcases hs.2.1 k (by omega) hk with h1 | h2
    · exact Or.inl (hbit_to_prop k h1)
    · exact Or.inr (hbit_to_prop (k + 1) h2)
  · intro x hxL hxMod
    exact hbit_to_prop x (hs.2.2 x (by omega) hxL hxMod)

private def pdivs495 : List ℕ := [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 165]
private def pdivs2475 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 165, 225, 275, 495, 825]
private def pdivs585 : List ℕ := [1, 3, 5, 9, 13, 15, 39, 45, 65, 117, 195]
private def pdivs7605 : List ℕ := [1, 3, 5, 9, 13, 15, 39, 45, 65, 117, 169, 195, 507, 585, 845, 1521, 2535]
private def pdivs2925 : List ℕ := [1, 3, 5, 9, 13, 15, 25, 39, 45, 65, 75, 117, 195, 225, 325, 585, 975]
private def pdivs3825 : List ℕ := [1, 3, 5, 9, 15, 17, 25, 45, 51, 75, 85, 153, 225, 255, 425, 765, 1275]
private def pdivs765 : List ℕ := [1, 3, 5, 9, 15, 17, 45, 51, 85, 153, 255]

private lemma sigma_9 : sigma 1 9 = 13 := by decide
private lemma sigma_45 : sigma 1 45 = 78 := by decide
private lemma sigma_495 : sigma 1 495 = 936 := by
  rw [show (495 : ℕ) = 9 * 5 * 11 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9 * 5) 11),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 5),
      sigma_9, show sigma 1 5 = 6 by decide, show sigma 1 11 = 12 by decide]
  rfl
private lemma sigma_2475 : sigma 1 2475 = 4836 := by
  rw [show (2475 : ℕ) = 9 * 5 ^ 2 * 11 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9 * 5 ^ 2) 11),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 (5 ^ 2)),
      sigma_9, sigma_one_apply_prime_pow (by decide : Nat.Prime 5), show sigma 1 11 = 12 by decide]
  decide
private lemma sigma_585 : sigma 1 585 = 1092 := by
  rw [show (585 : ℕ) = 9 * 5 * 13 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9 * 5) 13),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 5),
      sigma_9, show sigma 1 5 = 6 by decide, show sigma 1 13 = 14 by decide]
  rfl
private lemma sigma_7605 : sigma 1 7605 = 14274 := by
  rw [show (7605 : ℕ) = 9 * 5 * 13 ^ 2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9 * 5) (13 ^ 2)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 5),
      sigma_9, show sigma 1 5 = 6 by decide, sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
  decide
private lemma sigma_2925 : sigma 1 2925 = 5642 := by
  rw [show (2925 : ℕ) = 9 * 5 ^ 2 * 13 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9 * 5 ^ 2) 13),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 (5 ^ 2)),
      sigma_9, sigma_one_apply_prime_pow (by decide : Nat.Prime 5), show sigma 1 13 = 14 by decide]
  decide
private lemma sigma_3825 : sigma 1 3825 = 7254 := by
  rw [show (3825 : ℕ) = 9 * 5 ^ 2 * 17 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9 * 5 ^ 2) 17),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 (5 ^ 2)),
      sigma_9, sigma_one_apply_prime_pow (by decide : Nat.Prime 5), show sigma 1 17 = 18 by decide]
  decide
private lemma sigma_765 : sigma 1 765 = 1404 := by
  rw [show (765 : ℕ) = 9 * 5 * 17 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9 * 5) 17),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 5),
      sigma_9, show sigma 1 5 = 6 by decide, show sigma 1 17 = 18 by decide]
  rfl

private lemma cert_495 : PropCov 495 23 ∧ NoConsecMiss 495 ∧ (∀ x < 23, x % 3 = 0 → IsPropSum 495 x) :=
  base_cert_of_list pdivs495 (by decide) (by decide) (by rw [sigma_495]) (by decide) (by decide +kernel)

private lemma cert_2475 : PropCov 2475 23 ∧ NoConsecMiss 2475 ∧ (∀ x < 23, x % 3 = 0 → IsPropSum 2475 x) :=
  base_cert_of_list pdivs2475 (by decide) (by decide) (by rw [sigma_2475]) (by decide) (by decide +kernel)

private lemma cert_585 : PropCov 585 36 ∧ NoConsecMiss 585 ∧ (∀ x < 36, x % 13 = 0 → IsPropSum 585 x) :=
  base_cert_of_list pdivs585 (by decide) (by decide) (by rw [sigma_585]) (by decide) (by decide +kernel)

private lemma cert_7605 : PropCov 7605 36 ∧ NoConsecMiss 7605 ∧ (∀ x < 36, x % 13 = 0 → IsPropSum 7605 x) :=
  base_cert_of_list pdivs7605 (by decide) (by decide) (by rw [sigma_7605]) (by decide) (by decide +kernel)

private lemma cert_2925 : PropCov 2925 12 ∧ NoConsecMiss 2925 ∧ (∀ x < 12, x % 13 = 0 → IsPropSum 2925 x) :=
  base_cert_of_list pdivs2925 (by decide) (by decide) (by rw [sigma_2925]) (by decide) (by decide +kernel)

private lemma cert_3825_mod3 : PropCov 3825 12 ∧ NoConsecMiss 3825 ∧ (∀ x < 12, x % 3 = 0 → IsPropSum 3825 x) :=
  base_cert_of_list pdivs3825 (by decide) (by decide) (by rw [sigma_3825]) (by decide) (by decide +kernel)

private lemma cert_3825_mod5 : PropCov 3825 12 ∧ NoConsecMiss 3825 ∧ (∀ x < 12, x % 5 = 0 → IsPropSum 3825 x) :=
  base_cert_of_list pdivs3825 (by decide) (by decide) (by rw [sigma_3825]) (by decide) (by decide +kernel)

private lemma cert_3825_mod31 : ∀ x < 12, x % 31 = 0 → IsPropSum 3825 x := by
  intro x hx hmod
  have : x = 0 := by omega
  subst this; exact isPropSum_zero 3825

-- Special checker for 765 (misses 192 and 447 inside [44, 595], no consecutive misses, covers all 6k < 44)
private def check765Loop (m : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let covOk := !(44 ≤ k && k ≤ 595 && k != 192 && k != 447) || m.testBit k
    let ncOk := !(k < 639) || (m.testBit k || m.testBit (k + 1))
    let modOk := !(k < 44 && k % 6 == 0) || m.testBit k
    covOk && ncOk && modOk && check765Loop m k

private lemma check765Loop_true : check765Loop (maskFrom pdivs765) 640 = true := by
  decide +kernel

private lemma check765Loop_sound (m : ℕ) :
    ∀ n, check765Loop m n = true →
      (∀ k < n, 44 ≤ k → k ≤ 595 → k ≠ 192 → k ≠ 447 → m.testBit k = true) ∧
      (∀ k < n, k < 639 → m.testBit k = true ∨ m.testBit (k + 1) = true) ∧
      (∀ k < n, k < 44 → k % 6 = 0 → m.testBit k = true) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun _ hk => by omega, fun _ hk => by omega, fun _ hk => by omega⟩
  | succ n ih =>
    intro h
    unfold check765Loop at h
    simp only [Bool.and_eq_true] at h
    rcases ih h.2 with ⟨ih1, ih2, ih3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k hk h1 h2 h3 h4
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih1 k hlt h1 h2 h3 h4
      · have hc := h.1.1.1
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
        rcases hc with hf | hb
        · exfalso; simp [h1, h2, h3, h4] at hf
        · exact hb
    · intro k hk hltP
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih2 k hlt hltP
      · have hnc := h.1.1.2
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hnc
        rcases hnc with hf | hb
        · exfalso; simp [hltP] at hf
        · exact hb
    · intro k hk hkL hkMod
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih3 k hlt hkL hkMod
      · have hm := h.1.2
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
        rcases hm with hf | hb
        · exfalso; simp [hkL, hkMod] at hf
        · exact hb

private lemma cert_765 :
    (∀ x, 44 ≤ x → x ≤ 595 → x ≠ 192 → x ≠ 447 → IsPropSum 765 x) ∧
    NoConsecMiss 765 ∧ (∀ x < 44, x % 6 = 0 → IsPropSum 765 x) := by
  have hs := check765Loop_sound (maskFrom pdivs765) 640 check765Loop_true
  have hnd : pdivs765.Nodup := by decide
  have hdvd : ∀ y ∈ pdivs765, y ∣ 765 ∧ y < 765 := by decide
  have hbit : ∀ x, (maskFrom pdivs765).testBit x = true → IsPropSum 765 x := by
    intro x hx
    rcases maskFrom_sound pdivs765 hnd x hx with ⟨t, ht, hsum⟩
    exact ⟨t, fun y hy => Nat.mem_properDivisors.mpr (hdvd y (ht y hy)), hsum⟩
  refine ⟨fun x h1 h2 h3 h4 => hbit x (hs.1 x (by omega) h1 h2 h3 h4), ?_, fun x h1 h2 => hbit x (hs.2.2 x (by omega) h1 h2)⟩
  intro k hk
  rw [sigma_765] at hk
  rcases hs.2.1 k (by omega) (by omega) with h1 | h2
  · exact Or.inl (hbit k h1)
  · exact Or.inr (hbit (k + 1) h2)

-- PropCov (765 * p4) 44 for ALL 19 <= p4 <= 61!
private lemma propCov_765_mul {p4 : ℕ} (hp4 : p4.Prime) (hlo : 19 ≤ p4) (hhi : p4 ≤ 61) :
    PropCov (765 * p4) 44 ∧ NoConsecMiss (765 * p4) := by
  have hcop : Nat.Coprime 765 p4 := by
    rw [Nat.coprime_comm]
    refine hp4.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have h765 : (765 : ℕ) = 3 * 3 * 5 * 17 := by decide
    rw [h765] at hdvd
    rcases hp4.dvd_mul.mp hdvd with h1 | h17
    · rcases hp4.dvd_mul.mp h1 with h2 | h5
      · rcases hp4.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by decide) h3; omega
        · have := Nat.le_of_dvd (by decide) h3; omega
      · have := Nat.le_of_dvd (by decide) h5; omega
    · have := Nat.le_of_dvd (by decide) h17; omega
  have hP765 : sigma 1 765 - 765 = 639 := by rw [sigma_765]
  have hPBp : sigma 1 (765 * p4) - 765 * p4 = p4 * 639 + 1404 := by
    have h := propSum_mul_prime_dvd (k := 0) hcop hp4
    simpa [sigma_765] using h
  have h1_765 : IsPropSum 765 1 :=
    ⟨{1}, by intro x hx; simp at hx; subst hx; exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩, by simp⟩
  have hcov_half : ∀ x, 44 ≤ x → 2 * x ≤ p4 * 639 + 1404 → IsPropSum (765 * p4) x := by
    intro x hx1 hxHalf
    by_cases hx595 : x ≤ 595
    · by_cases h192 : x = 192
      · have hu := isDivSum_of_isPropSum (cert_765.1 (192 - p4) (by omega) (by omega) (by omega) (by omega))
        have hstep := isPropSum_step_coprime_div_prop hcop hp4.two_le dvd_rfl (by decide) hu h1_765
        have hsum : 192 - p4 + p4 * 1 = x := by omega
        rwa [hsum] at hstep
      · by_cases h447 : x = 447
        · have hu := isDivSum_of_isPropSum (cert_765.1 (447 - p4) (by omega) (by omega) (by omega) (by omega))
          have hstep := isPropSum_step_coprime_div_prop hcop hp4.two_le dvd_rfl (by decide) hu h1_765
          have hsum : 447 - p4 + p4 * 1 = x := by omega
          rwa [hsum] at hstep
        · exact isPropSum_mono (dvd_mul_right 765 p4) (mul_ne_zero (by decide) hp4.ne_zero)
            (cert_765.1 x hx1 hx595 h192 h447)
    · set v0 := (x - 44) / p4
      set r := x - p4 * v0
      have hmul : p4 * v0 ≤ x - 44 := by
        have := Nat.div_mul_le_self (x - 44) p4; rw [mul_comm] at this; exact this
      have hlt_r : x - 44 < p4 * v0 + p4 := by
        have := Nat.lt_div_mul_add (a := x - 44) (b := p4) hp4.pos; rw [mul_comm] at this; exact this
      have hv0_ge2 : 2 ≤ v0 := by
        have : 2 * p4 ≤ x - 44 := by omega
        exact (Nat.le_div_iff_mul_le hp4.pos).mpr this
      have hv0_lt : v0 < 639 := by
        have : x - 44 < 639 * p4 := by omega
        exact (Nat.div_lt_iff_lt_mul hp4.pos).mpr this
      by_cases hv0_ok : IsPropSum 765 v0
      · have hu := isDivSum_of_isPropSum (cert_765.1 r (by omega) (by omega) (by omega) (by omega))
        have hstep := isPropSum_step_coprime_div_prop hcop hp4.two_le dvd_rfl (by decide) hu hv0_ok
        have hsum : r + p4 * v0 = x := by omega
        rwa [hsum] at hstep
      · have hv1_ok : IsPropSum 765 (v0 - 1) := by
          have h := cert_765.2.1 (v0 - 1) (by rw [hP765]; omega)
          have heq : v0 - 1 + 1 = v0 := by omega
          rw [heq] at h
          rcases h with h1 | h2
          · exact h1
          · exact absurd h2 hv0_ok
        have hu := isDivSum_of_isPropSum (cert_765.1 (r + p4) (by omega) (by omega) (by omega) (by omega))
        have hstep := isPropSum_step_coprime_div_prop hcop hp4.two_le dvd_rfl (by decide) hu hv1_ok
        have hsum : r + p4 + p4 * (v0 - 1) = x := by
          have : p4 * (v0 - 1) + p4 = p4 * v0 := by
            rw [← _root_.mul_add_one, Nat.sub_add_cancel (by omega)]
          omega
        rwa [hsum] at hstep
  have hcov : PropCov (765 * p4) 44 := by
    intro x hx1 hx2
    rw [hPBp] at hx2
    by_cases hhalf : 2 * x ≤ p4 * 639 + 1404
    · exact hcov_half x hx1 hhalf
    · refine isPropSum_of_symm (by rw [hPBp]; omega) ?_
      rw [hPBp]
      exact hcov_half (p4 * 639 + 1404 - x) (by omega) (by omega)
  exact ⟨hcov, noConsecMiss_of_mono (dvd_mul_right 765 p4) (mul_ne_zero (by decide) hp4.ne_zero)
    cert_765.2.1 hcov (by rw [hP765]; omega)⟩

-- Residue coverage lemmas for m = 9 (mod 5) and m = 45 (mod 11, 13, 17)
private def divs9 : List ℕ := [1, 3, 9]
private def divs45 : List ℕ := [1, 3, 5, 9, 15, 45]

private def checkRes (m p M : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    let found := (List.range (M + 1)).any (fun c => c % p == r && m.testBit c)
    found && checkRes m p M r

private lemma checkRes_sound (m p M : ℕ) :
    ∀ n, checkRes m p M n = true → ∀ r < n, ∃ c ≤ M, c % p = r ∧ m.testBit c = true := by
  intro n
  induction n with
  | zero => intro _ r hr; omega
  | succ n ih =>
    intro h r hr
    unfold checkRes at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact ih h.2 r hlt
    · have h1 := List.any_eq_true.mp h.1
      rcases h1 with ⟨c, hcMem, hcCond⟩
      simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq] at hcMem hcCond
      exact ⟨c, by omega, hcCond.1, hcCond.2⟩

private lemma res_of_divs {N p M : ℕ} (ds : List ℕ)
    (hnd : ds.Nodup) (hdvd : ∀ y ∈ ds, y ∣ N ∧ N ≠ 0)
    (hck : checkRes (maskFrom ds) p M p = true) :
    ∀ r < p, ∃ c ≤ M, c % p = r ∧ IsDivSum N c := by
  intro r hr
  rcases checkRes_sound (maskFrom ds) p M p hck r hr with ⟨c, hcM, hcMod, hcBit⟩
  rcases maskFrom_sound ds hnd c hcBit with ⟨t, ht, hsum⟩
  exact ⟨c, hcM, hcMod, ⟨t, fun y hy => Nat.mem_divisors.mpr (hdvd y (ht y hy)), hsum⟩⟩

private lemma res_9_mod_5 : ∀ r < 5, ∃ c ≤ 12, c % 5 = r ∧ IsDivSum 9 c :=
  res_of_divs divs9 (by decide) (by decide) (by decide +kernel)

private lemma res_45_mod_11 : ∀ r < 11, ∃ c ≤ 18, c % 11 = r ∧ IsDivSum 45 c :=
  res_of_divs divs45 (by decide) (by decide) (by decide +kernel)

private lemma res_45_mod_13 : ∀ r < 13, ∃ c ≤ 24, c % 13 = r ∧ IsDivSum 45 c :=
  res_of_divs divs45 (by decide) (by decide) (by decide +kernel)

private lemma res_45_mod_17 : ∀ r < 17, ∃ c ≤ 28, c % 17 = r ∧ IsDivSum 45 c :=
  res_of_divs divs45 (by decide) (by decide) (by decide +kernel)

private lemma isDivSum_mono {a b s : ℕ} (hab : a ∣ b) (hb : b ≠ 0) (hs : IsDivSum a s) :
    IsDivSum b s := by
  rcases hs with ⟨t, ht, hsum⟩
  exact ⟨t, ht.trans (Nat.divisors_subset_of_dvd hb hab), hsum⟩

-- ============================================================
-- 3. Small-excess decide +kernel DFS for Residual A (E in {2,22}) & Residual B (E = 2)
-- ============================================================

private def LIMIT : ℕ := 10 ^ 21

private def primeArr : Array ℕ := #[
  37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
  239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
  479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
  613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739,
  743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
  881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019,
  1021
]

private def MAX_IDX : ℕ := 161

private def primeAt (i : ℕ) : ℕ := primeArr.getD i 1021

private def isSmallComp (p : ℕ) : Bool :=
  (p > 2 && p % 2 == 0) || (p > 3 && p % 3 == 0) || (p > 5 && p % 5 == 0) ||
  (p > 7 && p % 7 == 0) || (p > 11 && p % 11 == 0) || (p > 13 && p % 13 == 0) ||
  (p > 17 && p % 17 == 0) || (p > 19 && p % 19 == 0) || (p > 23 && p % 23 == 0) ||
  (p > 29 && p % 29 == 0) || (p > 31 && p % 31 == 0)

private lemma isSmallComp_false_of_prime {p : ℕ} (hp : p.Prime) : isSmallComp p = false := by
  unfold isSmallComp
  have hnot : ∀ q : ℕ, q.Prime → (decide (p > q) && (p % q == 0)) = false := by
    intro q hq
    rw [Bool.and_eq_false_iff]
    by_cases hgt : p > q
    · right
      rw [beq_eq_false_iff_ne]
      intro hmod
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | heq
      · exact absurd h1 hq.ne_one
      · omega
    · left; exact decide_eq_false hgt
  rw [hnot 2 (by decide), hnot 3 (by decide), hnot 5 (by decide), hnot 7 (by decide),
      hnot 11 (by decide), hnot 13 (by decide), hnot 17 (by decide), hnot 19 (by decide),
      hnot 23 (by decide), hnot 29 (by decide), hnot 31 (by decide)]
  rfl

private def winProd : ℕ → ℕ → ℕ
  | _, 0 => 1
  | idx, k + 1 => primeAt idx * winProd (idx + 1) k

private def winAbNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | idx, k + 1 => primeAt idx * winAbNum (idx + 1) k

private def winAbDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | idx, k + 1 => (primeAt idx - 1) * winAbDen (idx + 1) k

private def checkNextPrimeGap : ℕ → Bool
  | 0 => true
  | i + 1 =>
    let p := primeAt i
    let q := primeAt (i + 1)
    let noBetween := (List.range (q - p - 1)).all (fun d => isSmallComp (p + 1 + d))
    (p < q && noBetween) && checkNextPrimeGap i

set_option maxRecDepth 20000 in
private lemma checkNextPrimeGap_true : checkNextPrimeGap 160 = true := by decide +kernel

private lemma checkNextPrimeGap_sound :
    ∀ n, checkNextPrimeGap n = true →
      ∀ i < n, primeAt i < primeAt (i + 1) ∧
        ∀ q, primeAt i < q → q < primeAt (i + 1) → isSmallComp q = true := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    unfold checkNextPrimeGap at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 i hlt
    · refine ⟨by simpa using h.1.1, fun q hq1 hq2 => ?_⟩
      have hall := List.all_eq_true.mp h.1.2
      have hmem : q - primeAt i - 1 ∈ List.range (primeAt (i + 1) - primeAt i - 1) := by
        rw [List.mem_range]; omega
      have hres := hall (q - primeAt i - 1) hmem
      have heq : primeAt i + 1 + (q - primeAt i - 1) = q := by omega
      rw [heq] at hres
      exact hres

private lemma primeAt_succ_le_of_prime {i q : ℕ} (hi : i < 160) (hq : q.Prime) (hgt : primeAt i < q) :
    primeAt (i + 1) ≤ q := by
  by_contra hlt
  push Not at hlt
  have hcomp := (checkNextPrimeGap_sound 160 checkNextPrimeGap_true i hi).2 q hgt hlt
  rw [isSmallComp_false_of_prime hq] at hcomp
  exact Bool.false_ne_true hcomp

private lemma primeAt_ge_two (i : ℕ) : 2 ≤ primeAt i := by
  have h : ∀ j < 161, 2 ≤ primeAt j := by decide +kernel
  by_cases hi : i < 161
  · exact h i hi
  · have hsz : primeArr.size = 161 := rfl
    have hnot : ¬ i < primeArr.size := by omega
    unfold primeAt
    simp [Array.getD, hnot]

private lemma primeAt_0 : primeAt 0 = 37 := by decide +kernel
private lemma primeAt_8 : primeAt 8 = 71 := by decide +kernel
private lemma primeAt_9 : primeAt 9 = 73 := by decide +kernel
private lemma primeAt_10 : primeAt 10 = 79 := by decide +kernel
private lemma primeAt_11 : primeAt 11 = 83 := by decide +kernel
private lemma primeAt_12 : primeAt 12 = 89 := by decide +kernel
private lemma primeAt_13 : primeAt 13 = 97 := by decide +kernel

private def checkRem1 (idx cn cs m1 m2 : ℕ) (eList : List ℕ) : Bool :=
  if cs ≥ 2 * cn then true
  else
    let D := 2 * cn - cs
    let p0 := primeAt idx
    let e1Ok := eList.all fun E =>
      if cs > E && (cs - E) % D == 0 then
        let p := (cs - E) / D
        if p ≥ p0 && cn * p < LIMIT &&
           (p + 1) % 3 != 0 && (p + 1) % 5 != 0 && (p + 1) % m1 != 0 && (p + 1) % m2 != 0 then
          isSmallComp p
        else true
      else true
    let e2Ok := cn * p0 * p0 ≥ LIMIT || D * p0 ≥ 2 * cn
    e1Ok && e2Ok

private def checkPow (step : ℕ → ℕ → Bool) (p wNext cn m1 m2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fp + 1, pe, se =>
    if cn * pe * wNext ≥ LIMIT then true
    else
      let thisOk :=
        if se % 3 != 0 && se % 5 != 0 && se % m1 != 0 && se % m2 != 0 then
          step (cn * pe) se
        else true
      thisOk && checkPow step p wNext cn m1 m2 fp (pe * p) (se * p + 1)

private def checkIdx (nextDFS : ℕ → ℕ → ℕ → Bool) (rem cn cs m1 m2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, j =>
    if j + rem > MAX_IDX then false
    else if cn * winProd j rem ≥ LIMIT then true
    else if cs * winAbNum j rem ≤ 2 * cn * winAbDen j rem then true
    else
      let p := primeAt j
      let wNext := winProd (j + 1) (rem - 1)
      let okPow := checkPow (fun cn' se => nextDFS (j + 1) cn' (cs * se)) p wNext cn m1 m2 15 p (p + 1)
      okPow && checkIdx nextDFS rem cn cs m1 m2 f (j + 1)

private def checkDFS : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => true
  | 1, _, idx, cn, cs, m1, m2, eList => checkRem1 idx cn cs m1 m2 eList
  | rem' + 2, fuelIdx, idx, cn, cs, m1, m2, eList =>
    if cs ≥ 2 * cn then true
    else checkIdx (fun j' cn' cs' => checkDFS (rem' + 1) (MAX_IDX - j') j' cn' cs' m1 m2 eList)
      (rem' + 2) cn cs m1 m2 fuelIdx idx

private def loopPowStep (mulStep addStep : ℕ) (stopCond : ℕ → Bool) (body : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if stopCond pe then true
    else body pe se && loopPowStep mulStep addStep stopCond body f (pe * mulStep) (se * mulStep + addStep)

private def verifyResB : Bool :=
  let w5 := winProd 0 5
  loopPowStep 25 6 (fun p5 => 9 * p5 * 289 * 31 * w5 ≥ LIMIT)
    (fun p5 s5 =>
      if s5 % 3 != 0 && s5 % 17 != 0 && s5 % 31 != 0 then
        loopPowStep 289 18 (fun p17 => 9 * p5 * p17 * 31 * w5 ≥ LIMIT)
          (fun p17 s17 =>
            if s17 % 3 != 0 && s17 % 5 != 0 && s17 % 31 != 0 then
              loopPowStep 31 1 (fun p31 => 9 * p5 * p17 * p31 * w5 ≥ LIMIT)
                (fun p31 s31 =>
                  if s31 % 3 != 0 && s31 % 5 != 0 && s31 % 17 != 0 then
                    checkDFS 5 MAX_IDX 0 (9 * p5 * p17 * p31) (13 * s5 * s17 * s31) 17 31 [2]
                  else true)
                10 31 32
            else true)
          10 289 307
      else true)
    15 625 781

private def verifyResAOne (p4 idxNext : ℕ) : Bool :=
  let w5 := winProd idxNext 5
  loopPowStep 121 12 (fun p11 => 225 * p11 * p4 * w5 ≥ LIMIT)
    (fun p11 s11 =>
      if s11 % 3 != 0 && s11 % 5 != 0 && s11 % p4 != 0 then
        loopPowStep p4 1 (fun pe4 => 225 * p11 * pe4 * w5 ≥ LIMIT)
          (fun pe4 se4 =>
            if se4 % 3 != 0 && se4 % 5 != 0 then
              checkDFS 5 (MAX_IDX - idxNext) idxNext (225 * p11 * pe4) (403 * s11 * se4) p4 p4 [2, 22]
            else true)
          10 p4 (p4 + 1)
      else true)
    10 121 133

private def verifyResA : Bool :=
  verifyResAOne 67 8 && verifyResAOne 71 9 && verifyResAOne 73 10 &&
  verifyResAOne 79 11 && verifyResAOne 83 12 && verifyResAOne 89 13

private lemma verifyResA_true : verifyResA = true := by decide +kernel

private lemma verifyResB_true : verifyResB = true := by decide +kernel

-- ============================================================
-- 4. Soundness of checkDFS, verifyResA, verifyResB + basic arithmetic helpers
-- ============================================================

private lemma sigma_prime_pow_mul_sub_one_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : 1 ≤ p := hp.pos
  have hsum : (∑ k ∈ range (e + 1), p ^ k) * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ e ih =>
      rw [Finset.sum_range_succ, add_mul, add_assoc]
      have hterm : p ^ (e + 1) * (p - 1) + p ^ (e + 1) = p ^ (e + 1 + 1) := by
        have hmul : p ^ (e + 1) * (p - 1) + p ^ (e + 1) * 1 = p ^ (e + 1) * p := by
          rw [← mul_add, Nat.sub_add_cancel hp1]
        rw [mul_one] at hmul
        rw [hmul, ← pow_succ]
      omega
  rw [_root_.pow_succ'] at hsum
  omega

private lemma sigma_prime_pow_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ', Finset.sum_mul]
  simp only [pow_zero, pow_succ]

private lemma sigma_prime_pow_step2 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 2)) = sigma 1 (p ^ e) * (p * p) + (p + 1) := by
  rw [sigma_prime_pow_step hp (e + 1), sigma_prime_pow_step hp e]
  ring

private lemma dvd_sigma_prime_pow_of_odd_exp {p e : ℕ} (hp : p.Prime) (hodd : e % 2 = 1) :
    p + 1 ∣ sigma 1 (p ^ e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
  clear hodd
  induction k with
  | zero =>
    rw [sigma_one_apply_prime_pow hp]
    simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    rw [add_comm]
  | succ k ih =>
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [heq, sigma_prime_pow_step2 hp (2 * k + 1)]
    exact dvd_add (dvd_mul_of_dvd_left ih (p * p)) dvd_rfl

private lemma sigma_odd_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) (e : ℕ) :
    sigma 1 (p ^ e) % 2 = (e + 1) % 2 := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : p ^ (e + 1) % 2 = 1 := by
      rw [Nat.pow_mod, hp2, one_pow]; rfl
    rw [hpow]
    omega

private lemma prod_list_ge_winProd :
    ∀ (L : List (ℕ × ℕ)) (idx : ℕ),
      idx + L.length ≤ 161 →
      (∀ x ∈ L, x.1.Prime ∧ 1 ≤ x.2) →
      L.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ L.head?, primeAt idx ≤ x.1) →
      winProd idx L.length ≤ (L.map fun x => x.1 ^ x.2).prod := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _; simp [winProd]
  | cons a xs ih =>
    intro idx hlen hpr hpair hhd
    have ha_ge : primeAt idx ≤ a.1 := hhd a (by simp)
    have ha_pr : a.1.Prime := (hpr a (by simp)).1
    have ha_e : 1 ≤ a.2 := (hpr a (by simp)).2
    have ha_pow : primeAt idx ≤ a.1 ^ a.2 := le_trans ha_ge (Nat.le_self_pow (by omega) a.1)
    rw [List.length_cons, winProd, List.map_cons, List.prod_cons]
    refine Nat.mul_le_mul ha_pow (ih (idx + 1) (by simp at hlen; omega)
      (fun x hx => hpr x (by simp [hx])) (List.pairwise_cons.mp hpair).2 ?_)
    intro b hb
    cases xs with
    | nil => simp at hb
    | cons c ys =>
      simp at hb; subst hb
      have hac : a.1 < c.1 := (List.pairwise_cons.mp hpair).1 c (by simp)
      have hc_pr : c.1.Prime := (hpr c (by simp)).1
      exact primeAt_succ_le_of_prime (by simp at hlen; omega) hc_pr (lt_of_le_of_lt ha_ge hac)

private lemma ab_list_lt_winAb :
    ∀ (L : List (ℕ × ℕ)) (idx : ℕ),
      1 ≤ L.length →
      idx + L.length ≤ 161 →
      (∀ x ∈ L, x.1.Prime ∧ 1 ≤ x.2) →
      L.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ L.head?, primeAt idx ≤ x.1) →
      (L.map fun x => sigma 1 (x.1 ^ x.2)).prod * winAbDen idx L.length <
      (L.map fun x => x.1 ^ x.2).prod * winAbNum idx L.length := by
  intro L
  induction L with
  | nil => intro _ hne; simp at hne
  | cons a xs ih =>
    intro idx _ hlen hpr hpair hhd
    have ha_ge : primeAt idx ≤ a.1 := hhd a (by simp)
    have ha_pr : a.1.Prime := (hpr a (by simp)).1
    have ha_e : 1 ≤ a.2 := (hpr a (by simp)).2
    have hpi2 : 2 ≤ primeAt idx := primeAt_ge_two idx
    have hs_a : sigma 1 (a.1 ^ a.2) * (a.1 - 1) < a.1 * a.1 ^ a.2 :=
      sigma_prime_pow_mul_sub_one_lt ha_pr a.2
    have hmono : (primeAt idx - 1) * a.1 ≤ primeAt idx * (a.1 - 1) := by
      have h1 : (primeAt idx - 1) * a.1 + a.1 = primeAt idx * a.1 := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have h2 : primeAt idx * (a.1 - 1) + primeAt idx = primeAt idx * a.1 := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ ha_pr.pos)]
      omega
    have ha_lt : sigma 1 (a.1 ^ a.2) * (primeAt idx - 1) < a.1 ^ a.2 * primeAt idx := by
      have h1 : sigma 1 (a.1 ^ a.2) * (primeAt idx - 1) * a.1 ≤
          sigma 1 (a.1 ^ a.2) * (a.1 - 1) * primeAt idx := by
        have := Nat.mul_le_mul_left (sigma 1 (a.1 ^ a.2)) hmono
        linarith
      have h2 : sigma 1 (a.1 ^ a.2) * (a.1 - 1) * primeAt idx < a.1 * a.1 ^ a.2 * primeAt idx :=
        Nat.mul_lt_mul_of_pos_right hs_a (by omega)
      have h3 : (sigma 1 (a.1 ^ a.2) * (primeAt idx - 1)) * a.1 < (a.1 ^ a.2 * primeAt idx) * a.1 := by
        have hr : a.1 * a.1 ^ a.2 * primeAt idx = (a.1 ^ a.2 * primeAt idx) * a.1 := by ring
        rw [← hr]
        exact lt_of_le_of_lt h1 h2
      exact Nat.lt_of_mul_lt_mul_right h3
    cases xs with
    | nil =>
      simpa [winAbDen, winAbNum] using ha_lt
    | cons c ys =>
      have hac : a.1 < c.1 := (List.pairwise_cons.mp hpair).1 c (by simp)
      have hc_pr : c.1.Prime := (hpr c (by simp)).1
      have hc_ge : primeAt (idx + 1) ≤ c.1 :=
        primeAt_succ_le_of_prime (by simp only [List.length_cons] at hlen; omega) hc_pr (lt_of_le_of_lt ha_ge hac)
      have hih := ih (idx + 1) (by simp) (by simp only [List.length_cons] at hlen ⊢; omega)
        (fun x hx => hpr x (by simp [hx])) (List.pairwise_cons.mp hpair).2 (by simpa using hc_ge)
      rw [List.length_cons, winAbDen, winAbNum, List.map_cons, List.map_cons,
          List.prod_cons, List.prod_cons]
      have hmul := Nat.mul_lt_mul_of_lt_of_lt ha_lt hih
      calc sigma 1 (a.1 ^ a.2) * ((c :: ys).map fun x => sigma 1 (x.1 ^ x.2)).prod *
            ((primeAt idx - 1) * winAbDen (idx + 1) (c :: ys).length)
          = (sigma 1 (a.1 ^ a.2) * (primeAt idx - 1)) *
            (((c :: ys).map fun x => sigma 1 (x.1 ^ x.2)).prod * winAbDen (idx + 1) (c :: ys).length) := by ring
        _ < (a.1 ^ a.2 * primeAt idx) *
            (((c :: ys).map fun x => x.1 ^ x.2).prod * winAbNum (idx + 1) (c :: ys).length) := hmul
        _ = a.1 ^ a.2 * ((c :: ys).map fun x => x.1 ^ x.2).prod *
            (primeAt idx * winAbNum (idx + 1) (c :: ys).length) := by ring

private lemma checkRem1_sound {idx cn cs m1 m2 p e : ℕ} {eList : List ℕ}
    (hck : checkRem1 idx cn cs m1 m2 eList = true)
    (_hcn_pos : 0 < cn) (hdef : cs < 2 * cn)
    (hp : p.Prime) (he : 1 ≤ e) (hge : primeAt idx ≤ p)
    (hlt : cn * p ^ e < LIMIT)
    (hab : 2 * (cn * p ^ e) < cs * sigma 1 (p ^ e))
    (hE_mem : cs * sigma 1 (p ^ e) - 2 * (cn * p ^ e) ∈ eList)
    (hmod3 : sigma 1 (p ^ e) % 3 ≠ 0) (hmod5 : sigma 1 (p ^ e) % 5 ≠ 0)
    (hmod1 : sigma 1 (p ^ e) % m1 ≠ 0) (hmod2 : sigma 1 (p ^ e) % m2 ≠ 0) : False := by
  unfold checkRem1 at hck
  rw [if_neg (by omega)] at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨he1Ok, he2Ok⟩
  by_cases he1 : e = 1
  · subst he1
    have hsig1 : sigma 1 (p ^ 1) = p + 1 := by
      rw [sigma_one_apply_prime_pow hp]; simp [Finset.sum_range_succ, add_comm]
    rw [hsig1] at hab hE_mem hmod3 hmod5 hmod1 hmod2
    rw [pow_one] at hlt hab hE_mem
    set E := cs * (p + 1) - 2 * (cn * p)
    have hE_ok := List.all_eq_true.mp he1Ok E hE_mem
    have hD_pos : 0 < 2 * cn - cs := by omega
    have hDp : (2 * cn - cs) * p + E = cs := by
      have h1 : (2 * cn - cs) * p + cs * p = 2 * cn * p := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : cs * (p + 1) = cs * p + cs := by ring
      have h3 : 2 * (cn * p) = 2 * cn * p := by ring
      dsimp only [E]
      omega
    have hcs_gt : E < cs := by
      have : 0 < (2 * cn - cs) * p := Nat.mul_pos hD_pos hp.pos
      omega
    have hmodD : (cs - E) % (2 * cn - cs) = 0 := by
      have : cs - E = (2 * cn - cs) * p := by omega
      rw [this, Nat.mul_mod_right]
    have hdivD : (cs - E) / (2 * cn - cs) = p := by
      have : cs - E = (2 * cn - cs) * p := by omega
      rw [this, Nat.mul_div_right p hD_pos]
    rw [if_pos (by simp [hcs_gt, hmodD])] at hE_ok
    rw [hdivD] at hE_ok
    rw [if_pos (by simp [hge, hlt, hmod3, hmod5, hmod1, hmod2])] at hE_ok
    rw [isSmallComp_false_of_prime hp] at hE_ok
    exact Bool.false_ne_true hE_ok
  · have he2 : 2 ≤ e := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq] at he2Ok
    rcases he2Ok with hlim | hDbig
    · have hp2_le : primeAt idx * primeAt idx ≤ p ^ e := by
        calc primeAt idx * primeAt idx = primeAt idx ^ 2 := by ring
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
      have hmul : cn * primeAt idx * primeAt idx ≤ cn * p ^ e := by
        have := Nat.mul_le_mul_left cn hp2_le; linarith
      omega
    · have hs_lt : sigma 1 (p ^ e) * (p - 1) < p * p ^ e := sigma_prime_pow_mul_sub_one_lt hp e
      have hcs_pos : 0 < cs := by
        by_contra h0; push Not at h0
        have : cs = 0 := by omega
        rw [this] at hab; simp at hab
      have h1 : 2 * cn * p ^ e * (p - 1) < cs * (p * p ^ e) := by
        have hA := Nat.mul_lt_mul_of_pos_right hab (by have := hp.two_le; omega : 0 < p - 1)
        have hB := Nat.mul_lt_mul_of_pos_left hs_lt hcs_pos
        linarith
      have h2 : (2 * cn * (p - 1)) * p ^ e < (cs * p) * p ^ e := by linarith
      have h3 : 2 * cn * (p - 1) < cs * p := Nat.lt_of_mul_lt_mul_right h2
      have h4 : (2 * cn - cs) * p < 2 * cn := by
        have hA : (2 * cn - cs) * p + cs * p = 2 * cn * p := by
          rw [← add_mul, Nat.sub_add_cancel (by omega)]
        have hB : 2 * cn * (p - 1) + 2 * cn = 2 * cn * p := by
          rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp.pos)]
        omega
      have h5 : (2 * cn - cs) * primeAt idx ≤ (2 * cn - cs) * p := Nat.mul_le_mul_left _ hge
      omega

private lemma checkPow_sound {step : ℕ → ℕ → Bool} {p wNext cn m1 m2 e : ℕ}
    (hp : p.Prime) (he : 1 ≤ e)
    (hlt : cn * p ^ e * wNext < LIMIT)
    (hmod3 : sigma 1 (p ^ e) % 3 ≠ 0) (hmod5 : sigma 1 (p ^ e) % 5 ≠ 0)
    (hmod1 : sigma 1 (p ^ e) % m1 ≠ 0) (hmod2 : sigma 1 (p ^ e) % m2 ≠ 0)
    (hck : checkPow step p wNext cn m1 m2 15 p (p + 1) = true) :
    step (cn * p ^ e) (sigma 1 (p ^ e)) = true := by
  have hloop : ∀ fp k,
      checkPow step p wNext cn m1 m2 fp (p ^ (k + 1)) (sigma 1 (p ^ (k + 1))) = true →
      k + 1 ≤ e → step (cn * p ^ e) (sigma 1 (p ^ e)) = true := by
    intro fp
    induction fp with
    | zero => intro _ h _; unfold checkPow at h; exact absurd h (by decide)
    | succ fp ih =>
      intro k h hle
      unfold checkPow at h
      by_cases hlim : cn * p ^ (k + 1) * wNext ≥ LIMIT
      · have h1 : p ^ (k + 1) ≤ p ^ e := Nat.pow_le_pow_right hp.pos hle
        have h2 := Nat.mul_le_mul_right wNext (Nat.mul_le_mul_left cn h1)
        omega
      rw [if_neg hlim] at h
      simp only [Bool.and_eq_true] at h
      by_cases heq : k + 1 = e
      · subst heq
        have h1 := h.1
        rwa [if_pos (by simp [hmod3, hmod5, hmod1, hmod2])] at h1
      · have hnext := h.2
        rw [← pow_succ, ← sigma_prime_pow_step hp (k + 1)] at hnext
        exact ih (k + 1) hnext (by omega)
  have hsig1 : sigma 1 (p ^ 1) = p + 1 := by
    rw [sigma_one_apply_prime_pow hp]; simp [Finset.sum_range_succ, add_comm]
  have hck' : checkPow step p wNext cn m1 m2 15 (p ^ 1) (sigma 1 (p ^ 1)) = true := by
    rw [hsig1, pow_one]; exact hck
  exact hloop 15 0 hck' he

set_option maxRecDepth 20000 in
private lemma checkDFS_sound :
    ∀ (rem : ℕ) (fuelIdx idx cn cs m1 m2 : ℕ) (eList : List ℕ) (L : List (ℕ × ℕ)),
      checkDFS rem fuelIdx idx cn cs m1 m2 eList = true →
      L.length = rem → 1 ≤ rem →
      0 < cn → cs < 2 * cn →
      (∀ x ∈ L, x.1.Prime ∧ 1 ≤ x.2) →
      L.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ L.head?, primeAt idx ≤ x.1) →
      (∀ x ∈ L, sigma 1 (x.1 ^ x.2) % 3 ≠ 0 ∧ sigma 1 (x.1 ^ x.2) % 5 ≠ 0 ∧
                sigma 1 (x.1 ^ x.2) % m1 ≠ 0 ∧ sigma 1 (x.1 ^ x.2) % m2 ≠ 0) →
      (∀ P_pref : List (ℕ × ℕ), P_pref <+: L → P_pref ≠ L →
        cs * (P_pref.map fun x => sigma 1 (x.1 ^ x.2)).prod <
        2 * (cn * (P_pref.map fun x => x.1 ^ x.2).prod)) →
      cn * (L.map fun x => x.1 ^ x.2).prod < LIMIT →
      2 * (cn * (L.map fun x => x.1 ^ x.2).prod) < cs * (L.map fun x => sigma 1 (x.1 ^ x.2)).prod →
      cs * (L.map fun x => sigma 1 (x.1 ^ x.2)).prod - 2 * (cn * (L.map fun x => x.1 ^ x.2).prod) ∈ eList →
      False := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    cases rem' with
    | zero =>
      intro fuelIdx idx cn cs m1 m2 eList L hck hlen _ hcn hdef hpr _ hhd hmods _ hlt hab hEmem
      rcases L with _ | ⟨⟨p, e⟩, xs⟩
      · simp at hlen
      rcases xs with _ | ⟨_, _⟩
      swap
      · simp at hlen
      dsimp only [checkDFS] at hck
      have hpe_pr := hpr (p, e) (by simp)
      have hpe_ge := hhd (p, e) (by simp)
      have hpe_mod := hmods (p, e) (by simp)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hlt hab hEmem
      exact checkRem1_sound hck hcn hdef hpe_pr.1 hpe_pr.2 hpe_ge hlt hab hEmem
        hpe_mod.1 hpe_mod.2.1 hpe_mod.2.2.1 hpe_mod.2.2.2
    | succ rem'' =>
      intro fuelIdx idx cn cs m1 m2 eList L hck hlen _ hcn hdef hpr hpair hhd hmods hpref hlt hab hEmem
      dsimp only [checkDFS] at hck
      rw [if_neg (by omega)] at hck
      have hloop : ∀ f j,
          checkIdx (fun j' cn' cs' => checkDFS (rem'' + 1) (MAX_IDX - j') j' cn' cs' m1 m2 eList)
            (rem'' + 2) cn cs m1 m2 f j = true →
          (∀ x ∈ L.head?, primeAt j ≤ x.1) → False := by
        intro f
        induction f with
        | zero => intro j hj _; unfold checkIdx at hj; exact Bool.false_ne_true hj
        | succ f ihf =>
          intro j hj hhdj
          unfold checkIdx at hj
          by_cases hmax : j + (rem'' + 2) > MAX_IDX
          · rw [if_pos hmax] at hj; exact Bool.false_ne_true hj
          rw [if_neg hmax] at hj
          have hlen_j : j + L.length ≤ 161 := by dsimp only [MAX_IDX] at hmax; rw [hlen]; omega
          by_cases hlim : cn * winProd j (rem'' + 2) ≥ LIMIT
          · have hw := prod_list_ge_winProd L j hlen_j hpr hpair hhdj
            rw [hlen] at hw
            have hmul := Nat.mul_le_mul_left cn hw
            exact absurd (lt_of_le_of_lt hmul hlt) (not_lt.mpr hlim)
          rw [if_neg hlim] at hj
          by_cases hab_cut : cs * winAbNum j (rem'' + 2) ≤ 2 * cn * winAbDen j (rem'' + 2)
          · have habL := ab_list_lt_winAb L j (by rw [hlen]; omega) hlen_j hpr hpair hhdj
            rw [hlen] at habL
            have h1 : 2 * (cn * (L.map fun x => x.1 ^ x.2).prod) * winAbDen j (rem'' + 2) <
                cs * (L.map fun x => sigma 1 (x.1 ^ x.2)).prod * winAbDen j (rem'' + 2) :=
              Nat.mul_lt_mul_of_pos_right hab (by
                have hpos : ∀ a b, 0 < winAbDen a b := by
                  intro a b; induction b generalizing a with
                  | zero => simp [winAbDen]
                  | succ b ihb =>
                    rw [winAbDen]
                    exact Nat.mul_pos (by have := primeAt_ge_two a; omega) (ihb (a + 1))
                exact hpos j (rem'' + 2))
            have h2 : cs * (L.map fun x => sigma 1 (x.1 ^ x.2)).prod * winAbDen j (rem'' + 2) <
                cs * ((L.map fun x => x.1 ^ x.2).prod * winAbNum j (rem'' + 2)) := by
              have := Nat.mul_lt_mul_of_pos_left habL (show 0 < cs by
                by_contra hcs0; push Not at hcs0
                have h0 : cs = 0 := by omega
                rw [h0] at hab; simp at hab)
              linarith
            have h3 : (2 * cn * winAbDen j (rem'' + 2)) * (L.map fun x => x.1 ^ x.2).prod <
                (cs * winAbNum j (rem'' + 2)) * (L.map fun x => x.1 ^ x.2).prod := by
              have hl : (2 * cn * winAbDen j (rem'' + 2)) * (L.map fun x => x.1 ^ x.2).prod =
                  2 * (cn * (L.map fun x => x.1 ^ x.2).prod) * winAbDen j (rem'' + 2) := by ring
              have hr : (cs * winAbNum j (rem'' + 2)) * (L.map fun x => x.1 ^ x.2).prod =
                  cs * ((L.map fun x => x.1 ^ x.2).prod * winAbNum j (rem'' + 2)) := by ring
              rw [hl, hr]
              exact lt_trans h1 h2
            have h4 := Nat.lt_of_mul_lt_mul_right h3
            omega
          rw [if_neg hab_cut] at hj
          simp only [Bool.and_eq_true] at hj
          rcases L with _ | ⟨⟨p, e⟩, xs⟩
          · simp at hlen
          have hp_ge : primeAt j ≤ p := hhdj (p, e) (by simp)
          have hp_pr : p.Prime := (hpr (p, e) (by simp)).1
          have hp_e : 1 ≤ e := (hpr (p, e) (by simp)).2
          by_cases hpeq : p = primeAt j
          · have hxs_len : xs.length = rem'' + 1 := by simp only [List.length_cons] at hlen; omega
            have hxs_pr : ∀ x ∈ xs, x.1.Prime ∧ 1 ≤ x.2 := fun x hx => hpr x (by simp [hx])
            have hxs_pair : xs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp hpair).2
            have hxs_hd : ∀ x ∈ xs.head?, primeAt (j + 1) ≤ x.1 := by
              intro x hx
              cases xs with
              | nil => simp at hx
              | cons c ys =>
                simp at hx; subst hx
                have hpc : p < c.1 := (List.pairwise_cons.mp hpair).1 c (by simp)
                exact primeAt_succ_le_of_prime (by dsimp only [MAX_IDX] at hmax; omega) (hxs_pr c (by simp)).1 (hpeq ▸ hpc)
            have hxs_w : winProd (j + 1) (rem'' + 1) ≤ (xs.map fun x => x.1 ^ x.2).prod := by
              have hw := prod_list_ge_winProd xs (j + 1) (by dsimp only [MAX_IDX] at hmax; omega) hxs_pr hxs_pair hxs_hd
              rwa [hxs_len] at hw
            have hlt_pow : cn * primeAt j ^ e * winProd (j + 1) (rem'' + 1) < LIMIT := by
              simp only [List.map_cons, List.prod_cons] at hlt
              rw [hpeq] at hlt
              have h1 := Nat.mul_le_mul_left (cn * primeAt j ^ e) hxs_w
              linarith
            have hpe_mod := hmods (p, e) (by simp)
            rw [hpeq] at hp_pr hpe_mod
            have hsub_ok := checkPow_sound
              (step := fun cn' s' => checkDFS (rem'' + 1) (MAX_IDX - (j + 1)) (j + 1) cn' (cs * s') m1 m2 eList)
              hp_pr hp_e hlt_pow
              hpe_mod.1 hpe_mod.2.1 hpe_mod.2.2.1 hpe_mod.2.2.2 hj.1
            have hpref1 : cs * sigma 1 (primeAt j ^ e) < 2 * (cn * primeAt j ^ e) := by
              have h := hpref [(p, e)] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
                (by intro heq; have hnil : xs = [] := (List.cons.inj heq).2.symm; rw [hnil] at hxs_len; simp at hxs_len)
              rw [hpeq] at h
              simpa using h
            refine ih (MAX_IDX - (j + 1)) (j + 1) (cn * primeAt j ^ e)
              (cs * sigma 1 (primeAt j ^ e)) m1 m2 eList xs hsub_ok hxs_len (by omega)
              (Nat.mul_pos hcn (pow_pos hp_pr.pos _)) hpref1 hxs_pr hxs_pair hxs_hd
              (fun x hx => hmods x (by simp [hx])) ?_ ?_ ?_ ?_
            · intro P_pref hP hne
              have h := hpref ((p, e) :: P_pref) (List.cons_prefix_cons.mpr ⟨rfl, hP⟩)
                (by intro heq; exact hne (List.cons.inj heq).2)
              rw [hpeq] at h
              simpa [mul_assoc] using h
            · rw [hpeq] at hlt; simpa [List.map_cons, List.prod_cons, mul_assoc] using hlt
            · rw [hpeq] at hab; simpa [List.map_cons, List.prod_cons, mul_assoc] using hab
            · rw [hpeq] at hEmem; simpa [List.map_cons, List.prod_cons, mul_assoc] using hEmem
          · have hgt : primeAt j < p := by omega
            have hp_next : primeAt (j + 1) ≤ p :=
              primeAt_succ_le_of_prime (by dsimp only [MAX_IDX] at hmax; omega) hp_pr hgt
            exact ihf (j + 1) hj.2 (by simpa using hp_next)
      exact hloop fuelIdx idx hck hhd

private lemma loopPowStep_sound_step1 {p e f : ℕ} {stopCond : ℕ → Bool} {body : ℕ → ℕ → Bool}
    (hp : p.Prime) (he : 1 ≤ e)
    (hnot_stop : ∀ k, 1 ≤ k → k ≤ e → stopCond (p ^ k) = false)
    (hck : loopPowStep p 1 stopCond body f p (p + 1) = true) :
    body (p ^ e) (sigma 1 (p ^ e)) = true := by
  have hloop : ∀ fu k,
      loopPowStep p 1 stopCond body fu (p ^ (k + 1)) (sigma 1 (p ^ (k + 1))) = true →
      k + 1 ≤ e → body (p ^ e) (sigma 1 (p ^ e)) = true := by
    intro fu
    induction fu with
    | zero => intro _ h _; unfold loopPowStep at h; exact absurd h (by decide)
    | succ fu ih =>
      intro k h hle
      unfold loopPowStep at h
      rw [hnot_stop (k + 1) (by omega) hle] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : k + 1 = e
      · subst heq; exact h.1
      · have hnext := h.2
        rw [← pow_succ, ← sigma_prime_pow_step hp (k + 1)] at hnext
        exact ih (k + 1) hnext (by omega)
  have hsig1 : sigma 1 (p ^ 1) = p + 1 := by
    rw [sigma_one_apply_prime_pow hp]; simp [Finset.sum_range_succ, add_comm]
  have hck' : loopPowStep p 1 stopCond body f (p ^ 1) (sigma 1 (p ^ 1)) = true := by
    rw [hsig1, pow_one]; exact hck
  exact hloop f 0 hck' he

private lemma loopPowStep_sound_step2 {p e0 e f : ℕ} {stopCond : ℕ → Bool} {body : ℕ → ℕ → Bool}
    (hp : p.Prime) (he : e0 ≤ e) (he_par : (e - e0) % 2 = 0)
    (hnot_stop : ∀ k, e0 ≤ k → k ≤ e → stopCond (p ^ k) = false)
    (hck : loopPowStep (p * p) (p + 1) stopCond body f (p ^ e0) (sigma 1 (p ^ e0)) = true) :
    body (p ^ e) (sigma 1 (p ^ e)) = true := by
  have hloop : ∀ fu k,
      loopPowStep (p * p) (p + 1) stopCond body fu (p ^ (e0 + 2 * k)) (sigma 1 (p ^ (e0 + 2 * k))) = true →
      e0 + 2 * k ≤ e → body (p ^ e) (sigma 1 (p ^ e)) = true := by
    intro fu
    induction fu with
    | zero => intro _ h _; unfold loopPowStep at h; exact absurd h (by decide)
    | succ fu ih =>
      intro k h hle
      unfold loopPowStep at h
      rw [hnot_stop (e0 + 2 * k) (by omega) hle] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : e0 + 2 * k = e
      · subst heq; exact h.1
      · have hnext := h.2
        have hp_step : p ^ (e0 + 2 * k) * (p * p) = p ^ (e0 + 2 * (k + 1)) := by
          have : e0 + 2 * (k + 1) = (e0 + 2 * k) + 2 := by omega
          rw [this, pow_add]; ring
        have hs_step : sigma 1 (p ^ (e0 + 2 * k)) * (p * p) + (p + 1) = sigma 1 (p ^ (e0 + 2 * (k + 1))) := by
          have : e0 + 2 * (k + 1) = (e0 + 2 * k) + 2 := by omega
          rw [this, sigma_prime_pow_step2 hp]
        rw [hp_step, hs_step] at hnext
        exact ih (k + 1) hnext (by omega)
  exact hloop f 0 (by simpa using hck) he

private lemma verifyResB_sound {e5 e17 e31 : ℕ} {L : List (ℕ × ℕ)}
    (he5_lo : 4 ≤ e5) (he5_even : e5 % 2 = 0)
    (he17_lo : 2 ≤ e17) (he17_even : e17 % 2 = 0) (he31_lo : 1 ≤ e31)
    (hL_len : L.length = 5)
    (hL_pr : ∀ x ∈ L, x.1.Prime ∧ 1 ≤ x.2)
    (hL_pair : L.Pairwise (fun x y => x.1 < y.1))
    (hL_hd : ∀ x ∈ L.head?, 37 ≤ x.1)
    (h5_mod : sigma 1 (5 ^ e5) % 3 ≠ 0 ∧ sigma 1 (5 ^ e5) % 17 ≠ 0 ∧ sigma 1 (5 ^ e5) % 31 ≠ 0)
    (h17_mod : sigma 1 (17 ^ e17) % 3 ≠ 0 ∧ sigma 1 (17 ^ e17) % 5 ≠ 0 ∧ sigma 1 (17 ^ e17) % 31 ≠ 0)
    (h31_mod : sigma 1 (31 ^ e31) % 3 ≠ 0 ∧ sigma 1 (31 ^ e31) % 5 ≠ 0 ∧ sigma 1 (31 ^ e31) % 17 ≠ 0)
    (hL_mod : ∀ x ∈ L, sigma 1 (x.1 ^ x.2) % 3 ≠ 0 ∧ sigma 1 (x.1 ^ x.2) % 5 ≠ 0 ∧
              sigma 1 (x.1 ^ x.2) % 17 ≠ 0 ∧ sigma 1 (x.1 ^ x.2) % 31 ≠ 0)
    (hpref : ∀ P_pref : List (ℕ × ℕ), P_pref <+: L → P_pref ≠ L →
      13 * sigma 1 (5 ^ e5) * sigma 1 (17 ^ e17) * sigma 1 (31 ^ e31) * (P_pref.map fun x => sigma 1 (x.1 ^ x.2)).prod <
      2 * (9 * 5 ^ e5 * 17 ^ e17 * 31 ^ e31 * (P_pref.map fun x => x.1 ^ x.2).prod))
    (hlt : 9 * 5 ^ e5 * 17 ^ e17 * 31 ^ e31 * (L.map fun x => x.1 ^ x.2).prod < LIMIT)
    (hab : 2 * (9 * 5 ^ e5 * 17 ^ e17 * 31 ^ e31 * (L.map fun x => x.1 ^ x.2).prod) <
      13 * sigma 1 (5 ^ e5) * sigma 1 (17 ^ e17) * sigma 1 (31 ^ e31) * (L.map fun x => sigma 1 (x.1 ^ x.2)).prod)
    (hE2 : 13 * sigma 1 (5 ^ e5) * sigma 1 (17 ^ e17) * sigma 1 (31 ^ e31) * (L.map fun x => sigma 1 (x.1 ^ x.2)).prod -
      2 * (9 * 5 ^ e5 * 17 ^ e17 * 31 ^ e31 * (L.map fun x => x.1 ^ x.2).prod) = 2) : False := by
  have hck := verifyResB_true
  unfold verifyResB at hck
  have hL_w : winProd 0 5 ≤ (L.map fun x => x.1 ^ x.2).prod := by
    have h := prod_list_ge_winProd L 0 (by omega) hL_pr hL_pair (fun x hx => by rw [primeAt_0]; exact hL_hd x hx)
    rwa [hL_len] at h
  have h5_ck : loopPowStep (5 * 5) (5 + 1) (fun p5 => 9 * p5 * 289 * 31 * winProd 0 5 ≥ LIMIT)
      (fun p5 s5 =>
        if s5 % 3 != 0 && s5 % 17 != 0 && s5 % 31 != 0 then
          loopPowStep 289 18 (fun p17 => 9 * p5 * p17 * 31 * winProd 0 5 ≥ LIMIT)
            (fun p17 s17 =>
              if s17 % 3 != 0 && s17 % 5 != 0 && s17 % 31 != 0 then
                loopPowStep 31 1 (fun p31 => 9 * p5 * p17 * p31 * winProd 0 5 ≥ LIMIT)
                  (fun p31 s31 =>
                    if s31 % 3 != 0 && s31 % 5 != 0 && s31 % 17 != 0 then
                      checkDFS 5 MAX_IDX 0 (9 * p5 * p17 * p31) (13 * s5 * s17 * s31) 17 31 [2]
                    else true)
                  10 31 32
              else true)
            10 289 307
        else true)
      15 (5 ^ 4) (sigma 1 (5 ^ 4)) = true := by
    rw [show sigma 1 (5 ^ 4) = 781 by decide +kernel,
        show (5 : ℕ) * 5 = 25 by decide, show (5 : ℕ) + 1 = 6 by decide,
        show (5 : ℕ) ^ 4 = 625 by decide]
    exact hck
  have h5_ok := loopPowStep_sound_step2 (p := 5) (e0 := 4) (e := e5) (f := 15) (by decide) he5_lo (by omega)
    (fun k _ hke => by
      simp only [decide_eq_false_iff_not, ge_iff_le, not_le]
      have h1 : 5 ^ k ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) hke
      have h2 : 289 ≤ 17 ^ e17 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) he17_lo)
      have h3 : 31 ≤ 31 ^ e31 := Nat.le_self_pow (by omega) 31
      have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h1) h2) h3) hL_w
      omega) h5_ck
  rw [if_pos (by simp [h5_mod.1, h5_mod.2.1, h5_mod.2.2])] at h5_ok
  have h17_ck : loopPowStep (17 * 17) (17 + 1) (fun p17 => 9 * 5 ^ e5 * p17 * 31 * winProd 0 5 ≥ LIMIT)
      (fun p17 s17 =>
        if s17 % 3 != 0 && s17 % 5 != 0 && s17 % 31 != 0 then
          loopPowStep 31 1 (fun p31 => 9 * 5 ^ e5 * p17 * p31 * winProd 0 5 ≥ LIMIT)
            (fun p31 s31 =>
              if s31 % 3 != 0 && s31 % 5 != 0 && s31 % 17 != 0 then
                checkDFS 5 MAX_IDX 0 (9 * 5 ^ e5 * p17 * p31) (13 * sigma 1 (5 ^ e5) * s17 * s31) 17 31 [2]
              else true)
            10 31 32
        else true)
      10 (17 ^ 2) (sigma 1 (17 ^ 2)) = true := by
    rw [show sigma 1 (17 ^ 2) = 307 by decide +kernel,
        show (17 : ℕ) * 17 = 289 by decide, show (17 : ℕ) + 1 = 18 by decide,
        show (17 : ℕ) ^ 2 = 289 by decide]
    exact h5_ok
  have h17_ok := loopPowStep_sound_step2 (p := 17) (e0 := 2) (e := e17) (f := 10) (by decide) he17_lo (by omega)
    (fun k _ hke => by
      simp only [decide_eq_false_iff_not, ge_iff_le, not_le]
      have h1 : 17 ^ k ≤ 17 ^ e17 := Nat.pow_le_pow_right (by decide) hke
      have h2 : 31 ≤ 31 ^ e31 := Nat.le_self_pow (by omega) 31
      have h3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 5 ^ e5) h1) h2) hL_w
      omega) h17_ck
  rw [if_pos (by simp [h17_mod.1, h17_mod.2.1, h17_mod.2.2])] at h17_ok
  have h31_ok := loopPowStep_sound_step1 (p := 31) (e := e31) (f := 10) (by decide) he31_lo
    (fun k _ hke => by
      simp only [decide_eq_false_iff_not, ge_iff_le, not_le]
      have h1 : 31 ^ k ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) hke
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 5 ^ e5 * 17 ^ e17) h1) hL_w
      omega)
    h17_ok
  rw [if_pos (by simp [h31_mod.1, h31_mod.2.1, h31_mod.2.2])] at h31_ok
  have hdef0 : 13 * sigma 1 (5 ^ e5) * sigma 1 (17 ^ e17) * sigma 1 (31 ^ e31) <
      2 * (9 * 5 ^ e5 * 17 ^ e17 * 31 ^ e31) := by
    have := hpref [] List.nil_prefix (by intro he; rw [← he] at hL_len; simp at hL_len)
    simpa using this
  exact checkDFS_sound 5 MAX_IDX 0 (9 * 5 ^ e5 * 17 ^ e17 * 31 ^ e31)
    (13 * sigma 1 (5 ^ e5) * sigma 1 (17 ^ e17) * sigma 1 (31 ^ e31)) 17 31 [2] L
    h31_ok hL_len (by decide) (by positivity) hdef0 hL_pr hL_pair
    (fun x hx => by rw [primeAt_0]; exact hL_hd x hx) hL_mod hpref hlt hab (by simp [hE2])

private lemma verifyResAOne_sound {p4 idxNext e11 e4 : ℕ} {L : List (ℕ × ℕ)}
    (hck : verifyResAOne p4 idxNext = true)
    (hp4 : p4.Prime) (hidx_le : idxNext + 5 ≤ 161)
    (he11_lo : 2 ≤ e11) (he11_even : e11 % 2 = 0) (he4_lo : 1 ≤ e4)
    (hL_len : L.length = 5)
    (hL_pr : ∀ x ∈ L, x.1.Prime ∧ 1 ≤ x.2)
    (hL_pair : L.Pairwise (fun x y => x.1 < y.1))
    (hL_hd : ∀ x ∈ L.head?, primeAt idxNext ≤ x.1)
    (h11_mod : sigma 1 (11 ^ e11) % 3 ≠ 0 ∧ sigma 1 (11 ^ e11) % 5 ≠ 0 ∧ sigma 1 (11 ^ e11) % p4 ≠ 0)
    (h4_mod : sigma 1 (p4 ^ e4) % 3 ≠ 0 ∧ sigma 1 (p4 ^ e4) % 5 ≠ 0)
    (hL_mod : ∀ x ∈ L, sigma 1 (x.1 ^ x.2) % 3 ≠ 0 ∧ sigma 1 (x.1 ^ x.2) % 5 ≠ 0 ∧
              sigma 1 (x.1 ^ x.2) % p4 ≠ 0)
    (hpref : ∀ P_pref : List (ℕ × ℕ), P_pref <+: L → P_pref ≠ L →
      403 * sigma 1 (11 ^ e11) * sigma 1 (p4 ^ e4) * (P_pref.map fun x => sigma 1 (x.1 ^ x.2)).prod <
      2 * (225 * 11 ^ e11 * p4 ^ e4 * (P_pref.map fun x => x.1 ^ x.2).prod))
    (hlt : 225 * 11 ^ e11 * p4 ^ e4 * (L.map fun x => x.1 ^ x.2).prod < LIMIT)
    (hab : 2 * (225 * 11 ^ e11 * p4 ^ e4 * (L.map fun x => x.1 ^ x.2).prod) <
      403 * sigma 1 (11 ^ e11) * sigma 1 (p4 ^ e4) * (L.map fun x => sigma 1 (x.1 ^ x.2)).prod)
    (hE_mem : 403 * sigma 1 (11 ^ e11) * sigma 1 (p4 ^ e4) * (L.map fun x => sigma 1 (x.1 ^ x.2)).prod -
      2 * (225 * 11 ^ e11 * p4 ^ e4 * (L.map fun x => x.1 ^ x.2).prod) ∈ ([2, 22] : List ℕ)) : False := by
  unfold verifyResAOne at hck
  have hL_w : winProd idxNext 5 ≤ (L.map fun x => x.1 ^ x.2).prod := by
    have h := prod_list_ge_winProd L idxNext (by omega) hL_pr hL_pair hL_hd
    rwa [hL_len] at h
  have h11_ck : loopPowStep (11 * 11) (11 + 1) (fun p11 => 225 * p11 * p4 * winProd idxNext 5 ≥ LIMIT)
      (fun p11 s11 =>
        if s11 % 3 != 0 && s11 % 5 != 0 && s11 % p4 != 0 then
          loopPowStep p4 1 (fun pe4 => 225 * p11 * pe4 * winProd idxNext 5 ≥ LIMIT)
            (fun pe4 se4 =>
              if se4 % 3 != 0 && se4 % 5 != 0 then
                checkDFS 5 (MAX_IDX - idxNext) idxNext (225 * p11 * pe4) (403 * s11 * se4) p4 p4 [2, 22]
              else true)
            10 p4 (p4 + 1)
        else true)
      10 (11 ^ 2) (sigma 1 (11 ^ 2)) = true := by
    rw [show sigma 1 (11 ^ 2) = 133 by decide +kernel,
        show (11 : ℕ) * 11 = 121 by decide, show (11 : ℕ) + 1 = 12 by decide,
        show (11 : ℕ) ^ 2 = 121 by decide]
    exact hck
  have h11_ok := loopPowStep_sound_step2 (p := 11) (e0 := 2) (e := e11) (f := 10) (by decide) he11_lo (by omega)
    (fun k _ hke => by
      simp only [decide_eq_false_iff_not, ge_iff_le, not_le]
      have h1 : 11 ^ k ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) hke
      have h2 : p4 ≤ p4 ^ e4 := Nat.le_self_pow (by omega) p4
      have h3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 225 h1) h2) hL_w
      omega) h11_ck
  rw [if_pos (by simp [h11_mod.1, h11_mod.2.1, h11_mod.2.2])] at h11_ok
  have h4_ok := loopPowStep_sound_step1 (p := p4) (e := e4) (f := 10) hp4 he4_lo
    (fun k _ hke => by
      simp only [decide_eq_false_iff_not, ge_iff_le, not_le]
      have h1 : p4 ^ k ≤ p4 ^ e4 := Nat.pow_le_pow_right hp4.pos hke
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left (225 * 11 ^ e11) h1) hL_w
      omega)
    h11_ok
  rw [if_pos (by simp [h4_mod.1, h4_mod.2])] at h4_ok
  have hdef0 : 403 * sigma 1 (11 ^ e11) * sigma 1 (p4 ^ e4) <
      2 * (225 * 11 ^ e11 * p4 ^ e4) := by
    have := hpref [] List.nil_prefix (by intro he; rw [← he] at hL_len; simp at hL_len)
    simpa using this
  have hL_mod' : ∀ x ∈ L, sigma 1 (x.1 ^ x.2) % 3 ≠ 0 ∧ sigma 1 (x.1 ^ x.2) % 5 ≠ 0 ∧
      sigma 1 (x.1 ^ x.2) % p4 ≠ 0 ∧ sigma 1 (x.1 ^ x.2) % p4 ≠ 0 :=
    fun x hx => let m := hL_mod x hx; ⟨m.1, m.2.1, m.2.2, m.2.2⟩
  exact checkDFS_sound 5 (MAX_IDX - idxNext) idxNext (225 * 11 ^ e11 * p4 ^ e4)
    (403 * sigma 1 (11 ^ e11) * sigma 1 (p4 ^ e4)) p4 p4 [2, 22] L
    h4_ok hL_len (by decide) (Nat.mul_pos (by positivity) (pow_pos hp4.pos _)) hdef0
    hL_pr hL_pair hL_hd hL_mod' hpref hlt hab hE_mem

-- ============================================================
-- 5. Abundancy bound helper for 6 remaining primes
-- ============================================================

private lemma abundancy_6_tail_bound {B sB : ℕ} {p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 q4 q5 q6 q7 q8 q9 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hq4 : 2 ≤ q4) (hq5 : 2 ≤ q5) (hq6 : 2 ≤ q6) (hq7 : 2 ≤ q7) (hq8 : 2 ≤ q8) (hq9 : 2 ≤ q9)
    (h4 : q4 ≤ p4) (h5 : q5 ≤ p5) (h6 : q6 ≤ p6) (h7 : q7 ≤ p7) (h8 : q8 ≤ p8) (h9 : q9 ≤ p9)
    (hab : 2 * (B * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
           sB * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6) *
           sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9))
    (hcut : sB * (q4 * q5 * q6 * q7 * q8 * q9) ≤
            2 * B * ((q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1))) : False := by
  have step : ∀ {p q e : ℕ}, p.Prime → 2 ≤ q → q ≤ p → sigma 1 (p ^ e) * (q - 1) < p ^ e * q := by
    intro p q e hp hq hqp
    have h1 := sigma_prime_pow_mul_sub_one_lt hp e
    have hmono : (q - 1) * p ≤ q * (p - 1) := by
      have hA : (q - 1) * p + p = q * p := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have hB : q * (p - 1) + q = q * p := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp.pos)]
      omega
    have h2 : sigma 1 (p ^ e) * (q - 1) * p ≤ sigma 1 (p ^ e) * (p - 1) * q := by
      have := Nat.mul_le_mul_left (sigma 1 (p ^ e)) hmono; linarith
    have h3 : sigma 1 (p ^ e) * (p - 1) * q < p * p ^ e * q := Nat.mul_lt_mul_of_pos_right h1 (by omega)
    have h4 : (sigma 1 (p ^ e) * (q - 1)) * p < (p ^ e * q) * p := by linarith
    exact Nat.lt_of_mul_lt_mul_right h4
  have s4 := step hp4 hq4 h4 (e := e4)
  have s5 := step hp5 hq5 h5 (e := e5)
  have s6 := step hp6 hq6 h6 (e := e6)
  have s7 := step hp7 hq7 h7 (e := e7)
  have s8 := step hp8 hq8 h8 (e := e8)
  have s9 := step hp9 hq9 h9 (e := e9)
  have h12 := Nat.mul_lt_mul_of_lt_of_lt s4 s5
  have h34 := Nat.mul_lt_mul_of_lt_of_lt s6 s7
  have h56 := Nat.mul_lt_mul_of_lt_of_lt s8 s9
  have h14 := Nat.mul_lt_mul_of_lt_of_lt h12 h34
  have h16 := Nat.mul_lt_mul_of_lt_of_lt h14 h56
  have hpos_sB : 0 < sB := by
    by_contra h0; push Not at h0
    have : sB = 0 := by omega
    rw [this] at hab; simp at hab
  have hS := Nat.mul_lt_mul_of_pos_left h16 hpos_sB
  have hD_pos : 0 < (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hA := Nat.mul_lt_mul_of_pos_right hab hD_pos
  have htot : (2 * B * ((q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1))) *
      (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      (sB * (q4 * q5 * q6 * q7 * q8 * q9)) *
      (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
    have hl : (2 * B * ((q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1))) *
        (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) =
        2 * (B * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) *
        ((q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1)) := by ring
    have hm : sB * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6) *
        sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) *
        ((q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1)) =
        sB * (sigma 1 (p4 ^ e4) * (q4 - 1) * (sigma 1 (p5 ^ e5) * (q5 - 1)) *
          (sigma 1 (p6 ^ e6) * (q6 - 1) * (sigma 1 (p7 ^ e7) * (q7 - 1))) *
          (sigma 1 (p8 ^ e8) * (q8 - 1) * (sigma 1 (p9 ^ e9) * (q9 - 1)))) := by ring
    have hr : sB * (p4 ^ e4 * q4 * (p5 ^ e5 * q5) * (p6 ^ e6 * q6 * (p7 ^ e7 * q7)) *
        (p8 ^ e8 * q8 * (p9 ^ e9 * q9))) =
        (sB * (q4 * q5 * q6 * q7 * q8 * q9)) *
        (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
    rw [hl]
    exact lt_trans hA (by rw [hm, ← hr]; exact hS)
  have hlt := Nat.lt_of_mul_lt_mul_right htot
  omega

-- Helper: lower bound on next prime avoiding small composites
private lemma prime_ge_of_gt {a b p : ℕ} (hp : p.Prime) (hgt : a < p)
    (hcomp : ∀ k, a < k → k < b → isSmallComp k = true) : b ≤ p := by
  by_contra hlt
  push Not at hlt
  have hc := hcomp p hgt hlt
  rw [isSmallComp_false_of_prime hp] at hc
  exact Bool.false_ne_true hc

private lemma prime_step_check {a b p : ℕ} (hp : p.Prime) (hgt : a < p)
    (hck : (List.range (b - a - 1)).all (fun d => isSmallComp (a + 1 + d)) = true) : b ≤ p := by
  refine prime_ge_of_gt hp hgt fun k hk1 hk2 => ?_
  have hall := List.all_eq_true.mp hck
  have hmem : k - a - 1 ∈ List.range (b - a - 1) := by rw [List.mem_range]; omega
  have hres := hall (k - a - 1) hmem
  have heq : a + 1 + (k - a - 1) = k := by omega
  rwa [heq] at hres

end OMA_Erdos470_c9_5_not7_v3_2_R3_H1


open OMA_Erdos470_c9_5_not7_v3_2_R3_H1

private lemma abund_of_dvd_sigma {d n : ℕ} (hd : d ∣ n) (hlt : d < n)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) (hab : 2 * d < sigma 1 d) : False := by
  have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd, hlt⟩
  have h1 := hdef d hmem
  rw [Nat.Deficient] at h1
  have hsig := sigma_eq_properSum_add_self d
  simp only [id_eq] at hsig
  omega

private lemma even_sigma_of_odd_exp_in_prod {a p e : ℕ} (hcop : Nat.Coprime a p)
    (hp : p.Prime) (hp2 : p % 2 = 1) (he : e % 2 = 1) :
    sigma 1 (a * p ^ e) % 2 = 0 := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e), Nat.mul_mod,
      sigma_odd_prime_pow_mod_two hp hp2 e]
  have : (e + 1) % 2 = 0 := by omega
  rw [this]; simp

private lemma list_one_le_prod : ∀ {L : List ℕ}, (∀ y ∈ L, 1 ≤ y) → 1 ≤ L.prod
  | [], _ => le_rfl
  | a :: xs, h => by
    rw [List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (list_one_le_prod fun y hy => h y (by simp [hy]))

private lemma coprime_list_prod_right {a : ℕ} : ∀ {L : List ℕ},
    (∀ y ∈ L, Nat.Coprime a y) → Nat.Coprime a L.prod
  | [], _ => Nat.coprime_one_right a
  | x :: xs, h => by
    rw [List.prod_cons]
    exact (h x (by simp)).mul_right (coprime_list_prod_right fun y hy => h y (by simp [hy]))

private lemma nine_five_pow_mul_p45 {e5 q e3 : ℕ} (he5 : 2 ≤ e5) (hq_pr : q.Prime)
    (hq_le : q ≤ 201) (he3 : 1 ≤ e3) (hq : Nat.Coprime (9 * 5 ^ e5) q) :
    4 * (9 * 5 ^ e5 * q ^ e3) ≤ 5 * (sigma 1 (9 * 5 ^ e5 * q ^ e3) - 9 * 5 ^ e5 * q ^ e3) := by
  have h5_pr : Nat.Prime 5 := by decide
  have hc5 : Nat.Coprime 9 (5 ^ e5) := (by decide : Nat.Coprime 9 5).pow_right e5
  have hcq : Nat.Coprime (9 * 5 ^ e5) (q ^ e3) := hq.pow_right e3
  rw [isMultiplicative_sigma.map_mul_of_coprime hcq, isMultiplicative_sigma.map_mul_of_coprime hc5, sigma_9]
  have hs5 : 31 * 5 ^ (e5 - 2) ≤ sigma 1 (5 ^ e5) := by
    rw [sigma_one_apply_prime_pow h5_pr]
    have hsub : {e5 - 2, e5 - 1, e5} ⊆ range (e5 + 1) := by
      intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl <;> omega
    have hle := Finset.sum_le_sum_of_subset (f := fun k => 5 ^ k) hsub
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at hle
    have ha : 5 ^ (e5 - 1) = 5 * 5 ^ (e5 - 2) := by
      conv_lhs => rw [show e5 - 1 = (e5 - 2) + 1 by omega, _root_.pow_succ']
    have hb : 5 ^ e5 = 25 * 5 ^ (e5 - 2) := by
      conv_lhs => rw [show e5 = (e5 - 2) + 2 by omega, pow_add]
      ring
    omega
  have hsq : (q + 1) * q ^ (e3 - 1) ≤ sigma 1 (q ^ e3) := by
    rw [sigma_one_apply_prime_pow hq_pr]
    have hsub : {e3 - 1, e3} ⊆ range (e3 + 1) := by
      intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> omega
    have hle := Finset.sum_le_sum_of_subset (f := fun k => q ^ k) hsub
    rw [Finset.sum_pair (by omega)] at hle
    have hq1 : q ^ e3 = q * q ^ (e3 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he3, _root_.pow_succ']
    have : (q + 1) * q ^ (e3 - 1) = q ^ (e3 - 1) + q * q ^ (e3 - 1) := by ring
    omega
  have hpow5 : 5 ^ e5 = 25 * 5 ^ (e5 - 2) := by
    conv_lhs => rw [show e5 = (e5 - 2) + 2 by omega, pow_add]
    ring
  have hpowq : q ^ e3 = q * q ^ (e3 - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he3, _root_.pow_succ']
  have hge : 9 * 5 ^ e5 * q ^ e3 ≤ 13 * sigma 1 (5 ^ e5) * sigma 1 (q ^ e3) := by
    rw [← sigma_9, ← isMultiplicative_sigma.map_mul_of_coprime hc5, ← isMultiplicative_sigma.map_mul_of_coprime hcq]
    have := sigma_eq_properSum_add_self (9 * 5 ^ e5 * q ^ e3); omega
  have hmul : 2025 * q * (5 ^ (e5 - 2) * q ^ (e3 - 1)) ≤
      5 * (13 * sigma 1 (5 ^ e5) * sigma 1 (q ^ e3)) := by
    have h1 : 2025 * q ≤ 2015 * (q + 1) := by omega
    have h2 := Nat.mul_le_mul hs5 hsq
    have h3 : 2015 * (q + 1) * (5 ^ (e5 - 2) * q ^ (e3 - 1)) =
        5 * 13 * (31 * 5 ^ (e5 - 2) * ((q + 1) * q ^ (e3 - 1))) := by ring
    have h4 := Nat.mul_le_mul_left (5 * 13) h2
    have h5 := Nat.mul_le_mul_right (5 ^ (e5 - 2) * q ^ (e3 - 1)) h1
    linarith
  have h9 : 9 * (9 * 5 ^ e5 * q ^ e3) = 2025 * q * (5 ^ (e5 - 2) * q ^ (e3 - 1)) := by
    rw [hpow5, hpowq]; ring
  omega

set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3.H1 := by
  intro ⟨hH_a, hH_b, hH_c, hH_d, hH_e, hH_f⟩
  intro n hn_lt hn_odd hn_ab hdef h3dvd hcard h5dvd hnot7 hv3
  by_contra hnot_pp
  have hweird : n.Weird := ⟨hn_ab, hnot_pp⟩
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    subst this; simp [Nat.Abundant] at hn_ab
  have hn_ne : n ≠ 0 := hn_pos.ne'
  -- Extract sorted list L of 9 prime factors of n
  set L := n.primeFactors.sort (· ≤ ·) with hL_def
  have hL_len : L.length = 9 := by rw [Finset.length_sort, hcard]
  have hL_nd : L.Nodup := Finset.sort_nodup _ _
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hL_lt : L.Pairwise (· < ·) := by
    refine List.Pairwise.imp_of_mem (fun {a b} _ _ hle => ?_) (hL_sorted.and hL_nd)
    rcases hle with ⟨h1, h2⟩
    exact lt_of_le_of_ne h1 h2
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ n.primeFactors := fun p => Finset.mem_sort _
  have hL_pr : ∀ p ∈ L, p.Prime ∧ p ∣ n ∧ 1 ≤ n.factorization p ∧ p % 2 = 1 := by
    intro p hp
    have hpf := (hL_mem p).mp hp
    have ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hpf
    have hv_pos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hn_ne hdvd
    have hp_odd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | hodd
      · exfalso
        have h2n : 2 ∣ n := hdvd
        have := Nat.odd_iff.mp hn_odd
        omega
      · exact hodd
    exact ⟨hpr, hdvd, hv_pos, hp_odd⟩
  -- Unpack L = [p1, p2, p3, p4, p5, p6, p7, p8, p9]
  rcases L with _ | ⟨p1, L1⟩; · simp at hL_len
  rcases L1 with _ | ⟨p2, L2⟩; · simp at hL_len
  rcases L2 with _ | ⟨p3, L3⟩; · simp at hL_len
  rcases L3 with _ | ⟨p4, L4⟩; · simp at hL_len
  rcases L4 with _ | ⟨p5, L5⟩; · simp at hL_len
  rcases L5 with _ | ⟨p6, L6⟩; · simp at hL_len
  rcases L6 with _ | ⟨p7, L7⟩; · simp at hL_len
  rcases L7 with _ | ⟨p8, L8⟩; · simp at hL_len
  rcases L8 with _ | ⟨p9, L9⟩; · simp at hL_len
  rcases L9 with _ | ⟨_, _⟩; swap; · simp at hL_len
  -- Extract strict inequalities between consecutive primes
  have hlt_all : p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧ p6 < p7 ∧ p7 < p8 ∧ p8 < p9 := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hL_lt
    exact ⟨hL_lt.1.1, hL_lt.2.1.1, hL_lt.2.2.1.1, hL_lt.2.2.2.1.1, hL_lt.2.2.2.2.1.1,
      hL_lt.2.2.2.2.2.1.1, hL_lt.2.2.2.2.2.2.1.1, hL_lt.2.2.2.2.2.2.2.1⟩
  rcases hlt_all with ⟨h12, h23, h34, h45, h56, h67, h78, h89⟩
  -- Identify p1 = 3, p2 = 5, 11 ≤ p3
  have h3_mem : 3 ∈ [p1, p2, p3, p4, p5, p6, p7, p8, p9] :=
    (hL_mem 3).mpr (Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hn_ne⟩)
  have h5_mem : 5 ∈ [p1, p2, p3, p4, p5, p6, p7, p8, p9] :=
    (hL_mem 5).mpr (Nat.mem_primeFactors.mpr ⟨by decide, h5dvd, hn_ne⟩)
  have hp1_pr := hL_pr p1 (by simp)
  have hp2_pr := hL_pr p2 (by simp)
  have hp3_pr := hL_pr p3 (by simp)
  have hp4_pr := hL_pr p4 (by simp)
  have hp5_pr := hL_pr p5 (by simp)
  have hp6_pr := hL_pr p6 (by simp)
  have hp7_pr := hL_pr p7 (by simp)
  have hp8_pr := hL_pr p8 (by simp)
  have hp9_pr := hL_pr p9 (by simp)
  have hp1_eq : p1 = 3 := by
    have hge3 : 3 ≤ p1 := by have := hp1_pr.1.two_le; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3_mem
    omega
  subst hp1_eq
  have hp2_eq : p2 = 5 := by
    have hge5 : 5 ≤ p2 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h5_mem
    omega
  subst hp2_eq
  have hp3_ge11 : 11 ≤ p3 := by
    have hne7 : p3 ≠ 7 := by
      intro h7; subst h7; exact hnot7 hp3_pr.2.1
    have hne9 : p3 ≠ 9 := by
      intro h9; subst h9; exact absurd hp3_pr.1 (by decide)
    omega
  -- Exponents e5, e3, e4, e5', e6, e7, e8, e9
  set e5 := n.factorization 5
  set e3 := n.factorization p3
  set e4 := n.factorization p4
  set e5' := n.factorization p5
  set e6 := n.factorization p6
  set e7 := n.factorization p7
  set e8 := n.factorization p8
  set e9 := n.factorization p9
  have he5 : 1 ≤ e5 := hp2_pr.2.2.1
  have he3 : 1 ≤ e3 := hp3_pr.2.2.1
  have he4 : 1 ≤ e4 := hp4_pr.2.2.1
  have he5' : 1 ≤ e5' := hp5_pr.2.2.1
  have he6 : 1 ≤ e6 := hp6_pr.2.2.1
  have he7 : 1 ≤ e7 := hp7_pr.2.2.1
  have he8 : 1 ≤ e8 := hp8_pr.2.2.1
  have he9 : 1 ≤ e9 := hp9_pr.2.2.1
  -- Product formula for n
  set fullList : List (ℕ × ℕ) :=
    [(3, 2), (5, e5), (p3, e3), (p4, e4), (p5, e5'), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
  have hn_prod_list : (fullList.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod = n := by
    have hfac := Nat.prod_factorization_pow_eq_self hn_ne
    rw [Finsupp.prod] at hfac
    have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
    rw [hsupp] at hfac
    have hsort : (n.primeFactors.sort (· ≤ ·)).map (fun p => p ^ n.factorization p) =
        fullList.map (fun (x : ℕ × ℕ) => x.1 ^ x.2) := by
      rw [← hL_def]
      simp [fullList, hv3, e5, e3, e4, e5', e6, e7, e8, e9]
    have hprod_eq : (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
        ((n.primeFactors.sort (· ≤ ·)).map (fun p => p ^ n.factorization p)).prod := by
      have h1 : (n.primeFactors.sort (· ≤ ·) : Multiset ℕ) = n.primeFactors.val :=
        Finset.sort_eq n.primeFactors (· ≤ ·)
      rw [Finset.prod_eq_multiset_prod, ← h1]
      rfl
    rw [← hsort, ← hprod_eq, hfac]
  have hn_prod_match : (fullList.map fun (x : ℕ × ℕ) => match x with | (p, e) => p ^ e).prod = n := hn_prod_list
  have hn_lt_p : (fullList.map fun (x : ℕ × ℕ) => match x with | (p, e) => p ^ e).prod < 10 ^ 21 := by
    rw [hn_prod_match]; exact hn_lt
  have hweird_p : (fullList.map fun (x : ℕ × ℕ) => match x with | (p, e) => p ^ e).prod.Weird := by
    rw [hn_prod_match]; exact hweird
  have hdef_p : ∀ d ∈ (fullList.map fun (x : ℕ × ℕ) => match x with | (p, e) => p ^ e).prod.properDivisors, d.Deficient := by
    rw [hn_prod_match]; exact hdef
  have hn_eq : n = 9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
    rw [← hn_prod_list]
    simp [fullList]
    ring
  have h3_pr : Nat.Prime 3 := by decide
  have h5_pr : Nat.Prime 5 := by decide
  have hfull_pr : ∀ x ∈ fullList, x.1.Prime := by
    intro x hx
    simp only [fullList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3_pr
    · exact h5_pr
    · exact hp3_pr.1
    · exact hp4_pr.1
    · exact hp5_pr.1
    · exact hp6_pr.1
    · exact hp7_pr.1
    · exact hp8_pr.1
    · exact hp9_pr.1
  have hfull_pair : fullList.Pairwise (fun x y => x.1 < y.1) := by
    simp [fullList]
    omega
  -- Helper: coprimality of distinct primes
  have cop_lt : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → Nat.Coprime a b :=
    fun ha hb h => (Nat.coprime_primes ha hb).mpr (by omega)
  -- Multiplicativity of sigma 1 on n
  have hsig_n : sigma 1 n =
      13 * sigma 1 (5 ^ e5) * sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) *
      sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) *
      sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
    have c1 : Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) (p9 ^ e9) := by
      refine Nat.Coprime.pow_right e9 ?_
      exact ((((((((cop_lt h3_pr hp9_pr.1 (by omega)).pow_left 2).mul_left
        ((cop_lt h5_pr hp9_pr.1 (by omega)).pow_left e5)).mul_left
        ((cop_lt hp3_pr.1 hp9_pr.1 (by omega)).pow_left e3)).mul_left
        ((cop_lt hp4_pr.1 hp9_pr.1 (by omega)).pow_left e4)).mul_left
        ((cop_lt hp5_pr.1 hp9_pr.1 (by omega)).pow_left e5')).mul_left
        ((cop_lt hp6_pr.1 hp9_pr.1 (by omega)).pow_left e6)).mul_left
        ((cop_lt hp7_pr.1 hp9_pr.1 (by omega)).pow_left e7)).mul_left
        ((cop_lt hp8_pr.1 hp9_pr.1 (by omega)).pow_left e8)
    have c2 : Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7) (p8 ^ e8) := by
      refine Nat.Coprime.pow_right e8 ?_
      exact (((((((cop_lt h3_pr hp8_pr.1 (by omega)).pow_left 2).mul_left
        ((cop_lt h5_pr hp8_pr.1 (by omega)).pow_left e5)).mul_left
        ((cop_lt hp3_pr.1 hp8_pr.1 (by omega)).pow_left e3)).mul_left
        ((cop_lt hp4_pr.1 hp8_pr.1 (by omega)).pow_left e4)).mul_left
        ((cop_lt hp5_pr.1 hp8_pr.1 (by omega)).pow_left e5')).mul_left
        ((cop_lt hp6_pr.1 hp8_pr.1 (by omega)).pow_left e6)).mul_left
        ((cop_lt hp7_pr.1 hp8_pr.1 (by omega)).pow_left e7)
    have c3 : Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) (p7 ^ e7) := by
      refine Nat.Coprime.pow_right e7 ?_
      exact ((((((cop_lt h3_pr hp7_pr.1 (by omega)).pow_left 2).mul_left
        ((cop_lt h5_pr hp7_pr.1 (by omega)).pow_left e5)).mul_left
        ((cop_lt hp3_pr.1 hp7_pr.1 (by omega)).pow_left e3)).mul_left
        ((cop_lt hp4_pr.1 hp7_pr.1 (by omega)).pow_left e4)).mul_left
        ((cop_lt hp5_pr.1 hp7_pr.1 (by omega)).pow_left e5')).mul_left
        ((cop_lt hp6_pr.1 hp7_pr.1 (by omega)).pow_left e6)
    have c4 : Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5') (p6 ^ e6) := by
      refine Nat.Coprime.pow_right e6 ?_
      exact (((((cop_lt h3_pr hp6_pr.1 (by omega)).pow_left 2).mul_left
        ((cop_lt h5_pr hp6_pr.1 (by omega)).pow_left e5)).mul_left
        ((cop_lt hp3_pr.1 hp6_pr.1 (by omega)).pow_left e3)).mul_left
        ((cop_lt hp4_pr.1 hp6_pr.1 (by omega)).pow_left e4)).mul_left
        ((cop_lt hp5_pr.1 hp6_pr.1 (by omega)).pow_left e5')
    have c5 : Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4) (p5 ^ e5') := by
      refine Nat.Coprime.pow_right e5' ?_
      exact ((((cop_lt h3_pr hp5_pr.1 (by omega)).pow_left 2).mul_left
        ((cop_lt h5_pr hp5_pr.1 (by omega)).pow_left e5)).mul_left
        ((cop_lt hp3_pr.1 hp5_pr.1 (by omega)).pow_left e3)).mul_left
        ((cop_lt hp4_pr.1 hp5_pr.1 (by omega)).pow_left e4)
    have c6 : Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3) (p4 ^ e4) := by
      refine Nat.Coprime.pow_right e4 ?_
      exact (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left
        ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_left e5)).mul_left
        ((cop_lt hp3_pr.1 hp4_pr.1 (by omega)).pow_left e3)
    have c7 : Nat.Coprime (9 * 5 ^ e5) (p3 ^ e3) := by
      refine Nat.Coprime.pow_right e3 ?_
      exact ((cop_lt h3_pr hp3_pr.1 (by omega)).pow_left 2).mul_left
        ((cop_lt h5_pr hp3_pr.1 (by omega)).pow_left e5)
    have c8 : Nat.Coprime 9 (5 ^ e5) := ((cop_lt h3_pr h5_pr (by decide)).pow_left 2).pow_right e5
    rw [hn_eq,
        isMultiplicative_sigma.map_mul_of_coprime c1,
        isMultiplicative_sigma.map_mul_of_coprime c2,
        isMultiplicative_sigma.map_mul_of_coprime c3,
        isMultiplicative_sigma.map_mul_of_coprime c4,
        isMultiplicative_sigma.map_mul_of_coprime c5,
        isMultiplicative_sigma.map_mul_of_coprime c6,
        isMultiplicative_sigma.map_mul_of_coprime c7,
        isMultiplicative_sigma.map_mul_of_coprime c8, sigma_9]
  have hab_n : 2 * n < sigma 1 n := by
    rw [Nat.Abundant] at hn_ab
    have := sigma_eq_properSum_add_self n; simp only [id_eq] at this; omega
  set E := sigma 1 n - 2 * n
  have hE_pos : 0 < E := by dsimp only [E]; omega
  -- Helper for Odd p
  have hodd_of : ∀ {p : ℕ}, p % 2 = 1 → Odd p := fun h => Nat.odd_iff.mpr h
  -- --------------------------------------------------------
  -- Case 0: p3 ≥ 19 => closed by H_a!
  -- --------------------------------------------------------
  by_cases hp3_19 : 19 ≤ p3
  · exact hH_a [(3, 2), (5, e5)] [(p3, e3), (p4, e4), (p5, e5'), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
      ⟨by simp [h3_pr, h5_pr, he5],
       ⟨hp3_19, by omega, hp3_pr.1, hodd_of hp3_pr.2.2.2, he3,
        by omega, by omega, hp4_pr.1, hodd_of hp4_pr.2.2.2, he4,
        by omega, by omega, hp5_pr.1, hodd_of hp5_pr.2.2.2, he5',
        by omega, by omega, hp6_pr.1, hodd_of hp6_pr.2.2.2, he6,
        by omega, by omega, hp7_pr.1, hodd_of hp7_pr.2.2.2, he7,
        by omega, by omega, hp8_pr.1, hodd_of hp8_pr.2.2.2, he8,
        by omega, by omega, hp9_pr.1, hodd_of hp9_pr.2.2.2, he9, trivial⟩, rfl⟩
      ⟨hfull_pr, hfull_pair⟩ hn_lt_p hweird_p hdef_p
  clear hH_a
  -- Now p3 ∈ {11, 13, 17}!
  have hp3_cases : p3 = 11 ∨ p3 = 13 ∨ p3 = 17 := by
    have hne15 : p3 ≠ 15 := fun h => by subst h; exact absurd hp3_pr.1 (by decide)
    have hp3_odd := hp3_pr.2.2.2
    omega
  -- Helper: B8 has even sigma if ANY of e5, e3, e4, e5', e6, e7, e8 is odd;
  -- OR if p3*p4 >= 13*29 (so 9*25*(p3*p4*p5*p6*p7*p8)^2 * p9 >= 10^21)!
  have hB8_even_of_sq_big : ∀ (hsq : 10 ^ 21 ≤ 9 * 25 * (p3 * p4 * p5 * p6 * p7 * p8) ^ 2 * p9),
      sigma 1 (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0 := by
    intro hsq
    by_contra hodd_s
    have hsig8 : sigma 1 (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
        13 * sigma 1 (5 ^ e5) * sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) *
        sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) := by
      have c2 : Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7) (p8 ^ e8) :=
        Nat.Coprime.pow_right e8 ((((((((cop_lt h3_pr hp8_pr.1 (by omega)).pow_left 2).mul_left
          ((cop_lt h5_pr hp8_pr.1 (by omega)).pow_left e5)).mul_left
          ((cop_lt hp3_pr.1 hp8_pr.1 (by omega)).pow_left e3)).mul_left
          ((cop_lt hp4_pr.1 hp8_pr.1 (by omega)).pow_left e4)).mul_left
          ((cop_lt hp5_pr.1 hp8_pr.1 (by omega)).pow_left e5')).mul_left
          ((cop_lt hp6_pr.1 hp8_pr.1 (by omega)).pow_left e6)).mul_left
          ((cop_lt hp7_pr.1 hp8_pr.1 (by omega)).pow_left e7))
      have c3 : Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) (p7 ^ e7) :=
        Nat.Coprime.pow_right e7 (((((((cop_lt h3_pr hp7_pr.1 (by omega)).pow_left 2).mul_left
          ((cop_lt h5_pr hp7_pr.1 (by omega)).pow_left e5)).mul_left
          ((cop_lt hp3_pr.1 hp7_pr.1 (by omega)).pow_left e3)).mul_left
          ((cop_lt hp4_pr.1 hp7_pr.1 (by omega)).pow_left e4)).mul_left
          ((cop_lt hp5_pr.1 hp7_pr.1 (by omega)).pow_left e5')).mul_left
          ((cop_lt hp6_pr.1 hp7_pr.1 (by omega)).pow_left e6))
      have c4 : Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5') (p6 ^ e6) :=
        Nat.Coprime.pow_right e6 ((((((cop_lt h3_pr hp6_pr.1 (by omega)).pow_left 2).mul_left
          ((cop_lt h5_pr hp6_pr.1 (by omega)).pow_left e5)).mul_left
          ((cop_lt hp3_pr.1 hp6_pr.1 (by omega)).pow_left e3)).mul_left
          ((cop_lt hp4_pr.1 hp6_pr.1 (by omega)).pow_left e4)).mul_left
          ((cop_lt hp5_pr.1 hp6_pr.1 (by omega)).pow_left e5'))
      have c5 : Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4) (p5 ^ e5') :=
        Nat.Coprime.pow_right e5' (((((cop_lt h3_pr hp5_pr.1 (by omega)).pow_left 2).mul_left
          ((cop_lt h5_pr hp5_pr.1 (by omega)).pow_left e5)).mul_left
          ((cop_lt hp3_pr.1 hp5_pr.1 (by omega)).pow_left e3)).mul_left
          ((cop_lt hp4_pr.1 hp5_pr.1 (by omega)).pow_left e4))
      have c6 : Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3) (p4 ^ e4) :=
        Nat.Coprime.pow_right e4 ((((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left
          ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_left e5)).mul_left
          ((cop_lt hp3_pr.1 hp4_pr.1 (by omega)).pow_left e3))
      have c7 : Nat.Coprime (9 * 5 ^ e5) (p3 ^ e3) :=
        Nat.Coprime.pow_right e3 (((cop_lt h3_pr hp3_pr.1 (by omega)).pow_left 2).mul_left
          ((cop_lt h5_pr hp3_pr.1 (by omega)).pow_left e5))
      have c8 : Nat.Coprime 9 (5 ^ e5) := ((cop_lt h3_pr h5_pr (by decide)).pow_left 2).pow_right e5
      rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c3,
          isMultiplicative_sigma.map_mul_of_coprime c4, isMultiplicative_sigma.map_mul_of_coprime c5,
          isMultiplicative_sigma.map_mul_of_coprime c6, isMultiplicative_sigma.map_mul_of_coprime c7,
          isMultiplicative_sigma.map_mul_of_coprime c8, sigma_9]
    rw [hsig8] at hodd_s
    have hmul_odd : ∀ a b, (a * b) % 2 ≠ 0 → a % 2 ≠ 0 ∧ b % 2 ≠ 0 := by
      intro a b h; rw [Nat.mul_mod] at h; constructor <;> intro h0 <;> simp [h0] at h
    have ⟨h7', h8m⟩ := hmul_odd _ _ hodd_s
    have ⟨h6', h7m⟩ := hmul_odd _ _ h7'
    have ⟨h5', h6m⟩ := hmul_odd _ _ h6'
    have ⟨h4', h5m⟩ := hmul_odd _ _ h5'
    have ⟨h3', h4m⟩ := hmul_odd _ _ h4'
    have ⟨h2', h3m⟩ := hmul_odd _ _ h3'
    have ⟨_, h5bm⟩ := hmul_odd _ _ h2'
    rw [sigma_odd_prime_pow_mod_two h5_pr (by decide)] at h5bm
    rw [sigma_odd_prime_pow_mod_two hp3_pr.1 hp3_pr.2.2.2] at h3m
    rw [sigma_odd_prime_pow_mod_two hp4_pr.1 hp4_pr.2.2.2] at h4m
    rw [sigma_odd_prime_pow_mod_two hp5_pr.1 hp5_pr.2.2.2] at h5m
    rw [sigma_odd_prime_pow_mod_two hp6_pr.1 hp6_pr.2.2.2] at h6m
    rw [sigma_odd_prime_pow_mod_two hp7_pr.1 hp7_pr.2.2.2] at h7m
    rw [sigma_odd_prime_pow_mod_two hp8_pr.1 hp8_pr.2.2.2] at h8m
    have h5_2 : 25 ≤ 5 ^ e5 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3_2 : p3 ^ 2 ≤ p3 ^ e3 := Nat.pow_le_pow_right hp3_pr.1.pos (by omega)
    have h4_2 : p4 ^ 2 ≤ p4 ^ e4 := Nat.pow_le_pow_right hp4_pr.1.pos (by omega)
    have h5p_2 : p5 ^ 2 ≤ p5 ^ e5' := Nat.pow_le_pow_right hp5_pr.1.pos (by omega)
    have h6_2 : p6 ^ 2 ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6_pr.1.pos (by omega)
    have h7_2 : p7 ^ 2 ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7_pr.1.pos (by omega)
    have h8_2 : p8 ^ 2 ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8_pr.1.pos (by omega)
    have h9_1 : p9 ≤ p9 ^ e9 := Nat.le_self_pow (by omega) p9
    have hle_n : 9 * 25 * (p3 * p4 * p5 * p6 * p7 * p8) ^ 2 * p9 ≤ n := by
      rw [hn_eq]
      have heq : 9 * 25 * (p3 * p4 * p5 * p6 * p7 * p8) ^ 2 * p9 =
          9 * 25 * p3 ^ 2 * p4 ^ 2 * p5 ^ 2 * p6 ^ 2 * p7 ^ 2 * p8 ^ 2 * p9 := by ring
      rw [heq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5_2) h3_2) h4_2) h5p_2) h6_2) h7_2) h8_2) h9_1
    clear * - hsq hle_n hn_lt; omega
  -- Helper: B8 even when one specific exponent is odd
  have hB8_even_of_dvd_sigma : ∀ (m : ℕ), 2 ∣ m →
      m ∣ sigma 1 (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) →
      sigma 1 (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0 := by
    intro m h2m hmd; exact Nat.mod_eq_zero_of_dvd (dvd_trans h2m hmd)
  -- Helper: modular divisibility of E = sigma 1 n - 2 * n
  have hE_mod_of_dvd : ∀ {d : ℕ}, d ∣ n → d ∣ sigma 1 n → E % d = 0 := by
    intro d hdn hds
    rcases hdn with ⟨a, ha⟩
    rcases hds with ⟨b, hb⟩
    dsimp only [E]
    have hsub : sigma 1 n - 2 * n = d * (b - 2 * a) := by
      rw [hb, ha]; rw [Nat.mul_sub_left_distrib]; ring_nf
    rw [hsub, Nat.mul_mod_right]
  -- Helper: coprimality of B4 with p5..p9
  have hB4_cop : ∀ {q : ℕ}, q.Prime → p4 < q → Nat.Coprime (9 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4) q := by
    intro q hq hlt
    exact ((((cop_lt h3_pr hq (by omega)).pow_left 2).mul_left
      ((cop_lt h5_pr hq (by omega)).pow_left e5)).mul_left
      ((cop_lt hp3_pr.1 hq (by omega)).pow_left e3)).mul_left
      ((cop_lt hp4_pr.1 hq (by omega)).pow_left e4)
  -- Split on p3 = 11, 13, 17!
  rcases hp3_cases with hp3_11 | hp3_13 | hp3_17
  · -- ========================================================
    -- p3 = 11
    -- ========================================================
    subst hp3_11
    by_cases he5_1 : e5 = 1
    · -- Branch 1: p3 = 11, e5 = 1
      -- 6 | E (since 3 | 6 = sigma(5) and 2 | 6, 3 | n, n odd)!
      have hE_mod3 : E % 3 = 0 := by
        refine hE_mod_of_dvd h3dvd ?_
        rw [hsig_n, he5_1]
        have h6 : sigma 1 (5 ^ 1) = 6 := by decide
        rw [h6]
        exact ⟨13 * 2 * sigma 1 (11 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
          sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9), by ring⟩
      -- If E < 23: cert_495 covers E directly!
      by_cases hE23 : E < 23
      · have hss495 : IsPropSum 495 E := cert_495.2.2 E hE23 hE_mod3
        have h495_dvd : 495 ∣ n := by
          rw [hn_eq, he5_1, pow_one]
          have d11 : 11 ∣ 11 ^ e3 := dvd_pow_self 11 (by omega)
          rcases d11 with ⟨k, hk⟩
          exact ⟨k * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk]; ring⟩
        exact hnot_pp (pseudoperfect_of_isPropSum_excess hab_n (isPropSum_mono h495_dvd hn_ne hss495))
      -- Now 23 <= E!
      -- Check p4 >= 19 (else 9*5*11*p4 is already abundant for p4 in {13, 17}!)
      have hp4_19 : 19 ≤ p4 := by
        by_contra hlt; push Not at hlt
        have hp4_13_17 : p4 = 13 ∨ p4 = 17 := by
          have hne15 : p4 ≠ 15 := fun h => by subst h; exact absurd hp4_pr.1 (by decide)
          have := hp4_pr.2.2.2; omega
        have hdvd : 495 * p4 ∣ n := by
          rw [hn_eq, he5_1, pow_one]
          rcases dvd_pow_self 11 (by omega : e3 ≠ 0) with ⟨k1, hk1⟩
          rcases dvd_pow_self p4 (by omega : e4 ≠ 0) with ⟨k2, hk2⟩
          exact ⟨k1 * k2 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk1, hk2]; ring⟩
        have hlt_n : 495 * p4 < n := by
          rcases hdvd with ⟨k, hk⟩
          have hk_gt : 1 < k := by
            have hdiv5 : p5 ∣ k := by
              have hcop : Nat.Coprime (495 * p4) p5 := by
                have h495 : (495 : ℕ) = 3 ^ 2 * 5 * 11 := by decide
                rw [h495]
                exact (((cop_lt h3_pr hp5_pr.1 (by omega)).pow_left 2).mul_left
                  (cop_lt h5_pr hp5_pr.1 (by omega))).mul_left
                  (cop_lt (by decide) hp5_pr.1 (by omega)) |>.mul_left (cop_lt hp4_pr.1 hp5_pr.1 (by omega))
              exact hcop.symm.dvd_of_dvd_mul_left (hk ▸ hp5_pr.2.1)
            have := Nat.le_of_dvd (by
              by_contra h0; push Not at h0; have : k = 0 := by omega
              rw [this, mul_zero] at hk; exact hn_ne hk) hdiv5
            omega
          rw [hk]; exact lt_mul_of_one_lt_right (by omega) hk_gt
        rcases hp4_13_17 with h13 | h17
        · subst h13
          exact abund_of_dvd_sigma hdvd hlt_n hdef (by
            rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 495 13),
                sigma_495, show sigma 1 13 = 14 by decide]; decide)
        · subst h17
          exact abund_of_dvd_sigma hdvd hlt_n hdef (by
            rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 495 17),
                sigma_495, show sigma 1 17 = 18 by decide]; decide)
      -- Abundancy upper bound: p4 < 113!
      have hp4_lt113 : p4 < 113 := by
        by_contra hge; push Not at hge
        have h5 : 127 ≤ p5 := prime_step_check (a := 113) hp5_pr.1 (by omega) (by decide)
        have h6 : 131 ≤ p6 := prime_step_check (a := 127) hp6_pr.1 (by omega) (by decide)
        have h7 : 137 ≤ p7 := prime_step_check (a := 131) hp7_pr.1 (by omega) (by decide)
        have h8 : 139 ≤ p8 := prime_step_check (a := 137) hp8_pr.1 (by omega) (by decide)
        have h9 : 149 ≤ p9 := prime_step_check (a := 139) hp9_pr.1 (by omega) (by decide)
        have hs11 : sigma 1 (11 ^ e3) * 10 < 11 * 11 ^ e3 := sigma_prime_pow_mul_sub_one_lt (by decide) e3
        have hab' : 2 * (75 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
            143 * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
            sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
          have h1 : 2 * (9 * 5 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * 10 <
              13 * 6 * (sigma 1 (11 ^ e3) * 10) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
            have hsig5 : sigma 1 (5 ^ 1) = 6 := by decide
            rw [hsig_n, hn_eq, he5_1, hsig5, pow_one] at hab_n
            have := Nat.mul_lt_mul_of_pos_right hab_n (by decide : 0 < 10)
            linarith
          have h2 : 13 * 6 * (sigma 1 (11 ^ e3) * 10) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) <
              13 * 6 * (11 * 11 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
            have hpos : 0 < sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
                sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
              have : ∀ m, 0 < m → 0 < sigma 1 m := fun m hm => by have := sigma_eq_properSum_add_self m; omega
              exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
                (this _ (pow_pos hp4_pr.1.pos _)) (this _ (pow_pos hp5_pr.1.pos _)))
                (this _ (pow_pos hp6_pr.1.pos _))) (this _ (pow_pos hp7_pr.1.pos _)))
                (this _ (pow_pos hp8_pr.1.pos _))) (this _ (pow_pos hp9_pr.1.pos _))
            have hA := Nat.mul_lt_mul_of_pos_left hs11 (by decide : 0 < 13 * 6)
            have hB := Nat.mul_lt_mul_of_pos_right hA hpos
            linarith
          have h3 := lt_trans h1 h2
          have hl : (2 * (75 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) * (6 * 11 ^ e3) =
              2 * (9 * 5 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * 10 := by ring
          have hr : (143 * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
              sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9)) * (6 * 11 ^ e3) =
              13 * 6 * (11 * 11 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by ring
          rw [← hl, ← hr] at h3
          exact Nat.lt_of_mul_lt_mul_right h3
        exact abundancy_6_tail_bound hp4_pr.1 hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hge h5 h6 h7 h8 h9 hab' (by decide)
      -- Lift PropCov 495 23 -> 45 * 11^e3 -> 45 * 11^e3 * p4^e4 -> finish_five!
      have hcov3 := propCov_mul_prime_dvd_iter (m := 45) (p := 11) (k0 := 1) (e := e3 - 1) (L := 23) (M := 18)
        (by decide) (by decide) (by decide) (by simpa using cert_495.1) (by simpa using cert_495.2.1)
        res_45_mod_11 (by decide) (by rw [pow_one, sigma_495]; omega) (by rw [pow_one, sigma_495, sigma_45]; omega)
      have he3_eq : 1 + (e3 - 1) = e3 := by omega
      rw [he3_eq] at hcov3
      have hP3_ge : 441 ≤ sigma 1 (45 * 11 ^ e3) - 45 * 11 ^ e3 := by
        have h := propSum_ge_of_dvd (A := 495) (B := 45 * 11 ^ e3)
          (by rcases dvd_pow_self 11 (by omega : e3 ≠ 0) with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩) (by positivity)
        rw [sigma_495] at h; omega
      have hP45_3 : 4 * (45 * 11 ^ e3) ≤ 5 * (sigma 1 (45 * 11 ^ e3) - 45 * 11 ^ e3) := by
        have hcop : Nat.Coprime 45 (11 ^ e3) := (by decide : Nat.Coprime 45 11).pow_right e3
        have h1 : sigma 1 (11 ^ e3) * 11 ≥ 12 * 11 ^ e3 := by
          have : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by conv_rhs => rw [← Nat.sub_add_cancel he3, _root_.pow_succ']
          have h11 : 12 * 11 ^ (e3 - 1) ≤ sigma 1 (11 ^ e3) := by
            rw [sigma_one_apply_prime_pow (by decide)]
            have hsub : {e3 - 1, e3} ⊆ range (e3 + 1) := by
              intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> omega
            have hle := Finset.sum_le_sum_of_subset (f := fun k => 11 ^ k) hsub
            rw [Finset.sum_pair (by omega)] at hle
            have : 11 ^ e3 = 11 * 11 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, _root_.pow_succ']
            omega
          have := Nat.mul_le_mul_right 11 h11
          linarith
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_45]
        have : 9 * (45 * 11 ^ e3) * 11 ≤ 5 * (78 * sigma 1 (11 ^ e3)) * 11 := by clear * - h1; linarith
        have h95 := Nat.le_of_mul_le_mul_right this (by decide : 0 < 11)
        omega
      have hc34 : Nat.Coprime (45 * 11 ^ e3) p4 :=
        (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left (cop_lt h5_pr hp4_pr.1 (by omega))).mul_left
          ((cop_lt (by decide) hp4_pr.1 (by omega)).pow_left e3)
      have hcov4 := propCov_mul_coprime_pow hc34 (by positivity) hp4_pr.1 (by omega) he4
        hcov3.1 hcov3.2 (by decide) hP45_3 (by omega)
      have hB4_eq : 9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4 = 45 * 11 ^ e3 * p4 ^ e4 := by rw [he5_1]; ring
      have hP45_4 : 4 * (9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4) ≤ 5 * (sigma 1 (9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4) - 9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4) := by
        rw [hB4_eq]; exact sigma_ratio_mono_coprime (hc34.pow_right e4) hP45_3
      have hB4_ge : 9400 ≤ 9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4 := by
        rw [hB4_eq]
        have h1 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (by omega) 11
        have h2 : 19 ≤ p4 ^ e4 := le_trans hp4_19 (Nat.le_self_pow (by omega) p4)
        have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 45 h1) h2
        clear * - h3; omega
      have hB8_even : sigma 1 (9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0 := by
        have hcop5 : Nat.Coprime (9 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) 5 := by
          rw [Nat.coprime_comm]
          exact ((((((by decide : Nat.Coprime 5 9).mul_right
            ((cop_lt h5_pr (by decide) (by decide)).pow_right e3)).mul_right
            ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_right e4)).mul_right
            ((cop_lt h5_pr hp5_pr.1 (by omega)).pow_right e5')).mul_right
            ((cop_lt h5_pr hp6_pr.1 (by omega)).pow_right e6)).mul_right
            ((cop_lt h5_pr hp7_pr.1 (by omega)).pow_right e7)).mul_right
            ((cop_lt h5_pr hp8_pr.1 (by omega)).pow_right e8)
        have heq : 9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
            (9 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) * 5 ^ 1 := by rw [he5_1]; ring
        rw [heq]
        exact even_sigma_of_odd_exp_in_prod hcop5 h5_pr (by decide) (by decide)
      have hpp := propCov_finish_five hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
        he5' he6 he7 he8 he9 h56 h67 h78 h89 (by omega) hB4_ge (by decide) (by decide)
        (hB4_cop hp5_pr.1 (by omega)) (hB4_cop hp6_pr.1 (by omega)) (hB4_cop hp7_pr.1 (by omega))
        (hB4_cop hp8_pr.1 (by omega)) (hB4_cop hp9_pr.1 (by omega))
        (hB4_eq.symm ▸ hcov4.1) (hB4_eq.symm ▸ hcov4.2) hP45_4
        (hn_eq ▸ hn_lt) (hn_eq ▸ hn_ab) (hn_eq ▸ hdef) hB8_even (hn_eq ▸ (by omega : 23 ≤ E))
      exact hnot_pp (hn_eq.symm ▸ hpp)
    · -- Branch 2: p3 = 11, e5 >= 2
      have he5_2 : 2 ≤ e5 := by omega
      by_cases hp4_91 : 91 ≤ p4
      · -- Closed by H_f!
        exact hH_f [(3, 2), (5, e5), (11, e3)] [(p4, e4), (p5, e5'), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
          ⟨by simp [h3_pr, h5_pr, he5_2, he3, show Nat.Prime 11 by decide],
           ⟨hp4_91, by omega, hp4_pr.1, hodd_of hp4_pr.2.2.2, he4,
            by omega, by omega, hp5_pr.1, hodd_of hp5_pr.2.2.2, he5',
            by omega, by omega, hp6_pr.1, hodd_of hp6_pr.2.2.2, he6,
            by omega, by omega, hp7_pr.1, hodd_of hp7_pr.2.2.2, he7,
            by omega, by omega, hp8_pr.1, hodd_of hp8_pr.2.2.2, he8,
            by omega, by omega, hp9_pr.1, hodd_of hp9_pr.2.2.2, he9, trivial⟩, rfl⟩
          ⟨hfull_pr, hfull_pair⟩ hn_lt_p hweird_p hdef_p
      have hp4_le89 : p4 ≤ 89 := by have := hp4_pr.2.2.2; omega
      -- First rule out p4 <= 41 (since 9*25*11*p4 is already abundant!)
      have hp4_43 : 43 ≤ p4 := by
        by_contra hlt; push Not at hlt
        have hdvd : 2475 * p4 ∣ n := by
          rw [hn_eq]
          rcases pow_dvd_pow 5 he5_2 with ⟨k5, hk5⟩
          rcases dvd_pow_self 11 (by omega : e3 ≠ 0) with ⟨k3, hk3⟩
          rcases dvd_pow_self p4 (by omega : e4 ≠ 0) with ⟨k4, hk4⟩
          exact ⟨k5 * k3 * k4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk5, hk3, hk4]; ring⟩
        have hlt_n : 2475 * p4 < n := by
          rcases hdvd with ⟨k, hk⟩
          have hcop : Nat.Coprime (2475 * p4) p5 := by
            have h2475 : (2475 : ℕ) = 3 ^ 2 * 5 ^ 2 * 11 := by decide
            rw [h2475]
            exact ((((cop_lt h3_pr hp5_pr.1 (by omega)).pow_left 2).mul_left
              ((cop_lt h5_pr hp5_pr.1 (by omega)).pow_left 2)).mul_left
              (cop_lt (by decide) hp5_pr.1 (by omega))).mul_left (cop_lt hp4_pr.1 hp5_pr.1 (by omega))
          have h5k : p5 ∣ k := hcop.symm.dvd_of_dvd_mul_left (hk ▸ hp5_pr.2.1)
          have hk_gt : 1 < k := by
            have := Nat.le_of_dvd (by
              by_contra h0; push Not at h0; have : k = 0 := by omega
              rw [this, mul_zero] at hk; exact hn_ne hk) h5k
            omega
          rw [hk]; exact lt_mul_of_one_lt_right (by omega) hk_gt
        have hcop2475 : Nat.Coprime 2475 p4 := by
          have h2475 : (2475 : ℕ) = 3 ^ 2 * 5 ^ 2 * 11 := by decide
          rw [h2475]
          exact (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left
            ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_left 2)).mul_left (cop_lt (by decide) hp4_pr.1 (by omega))
        have hsig_p : sigma 1 (2475 * p4) = 4836 * (p4 + 1) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop2475, sigma_2475,
              show p4 = p4 ^ 1 from (pow_one p4).symm, sigma_one_apply_prime_pow hp4_pr.1]
          simp [Finset.sum_range_succ]; omega
        exact abund_of_dvd_sigma hdvd hlt_n hdef (by rw [hsig_p]; omega)
      -- Split E < 23 vs E >= 23!
      by_cases hE23 : E < 23
      · -- Check if 3 | E (then cert_2475 closes E directly!)
        by_cases h3E : E % 3 = 0
        · have hss2475 : IsPropSum 2475 E := cert_2475.2.2 E hE23 h3E
          have h2475_dvd : 2475 ∣ n := by
            rw [hn_eq]
            rcases pow_dvd_pow 5 he5_2 with ⟨k5, hk5⟩
            rcases dvd_pow_self 11 (by omega : e3 ≠ 0) with ⟨k3, hk3⟩
            exact ⟨k5 * k3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk5, hk3]; ring⟩
          exact hnot_pp (pseudoperfect_of_isPropSum_excess hab_n (isPropSum_mono h2475_dvd hn_ne hss2475))
        -- So 3 ∤ E => 3 ∤ sigma(n)! Hence e5 even, e3 even!
        have hnot3_sig : ¬ (3 ∣ sigma 1 n) := fun hd => h3E (hE_mod_of_dvd h3dvd hd)
        have he5_even : e5 % 2 = 0 := by
          by_contra hodd
          have h6 : 6 ∣ sigma 1 (5 ^ e5) := dvd_sigma_prime_pow_of_odd_exp h5_pr (by omega)
          exact hnot3_sig (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (dvd_trans (by decide : 3 ∣ 6) h6) 13) _) _) _) _) _) _) _)
        have he3_even : e3 % 2 = 0 := by
          by_contra hodd
          have h12 : 12 ∣ sigma 1 (11 ^ e3) := dvd_sigma_prime_pow_of_odd_exp (by decide) (by omega)
          exact hnot3_sig (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (dvd_trans (by decide : 3 ∣ 12) h12) _) _) _) _) _) _) _)
        have he3_2 : 2 ≤ e3 := by omega
        -- If p4 <= 61: 9*25*11^2*p4 is ALREADY ABUNDANT!
        have hp4_67 : 67 ≤ p4 := by
          by_contra hlt; push Not at hlt
          have hle61 : p4 ≤ 61 := by
            have hne63 : p4 ≠ 63 := fun h => by subst h; exact absurd hp4_pr.1 (by decide)
            have hne65 : p4 ≠ 65 := fun h => by subst h; exact absurd hp4_pr.1 (by decide)
            have := hp4_pr.2.2.2; omega
          have hdvd : 27225 * p4 ∣ n := by
            rw [hn_eq]
            rcases pow_dvd_pow 5 he5_2 with ⟨k5, hk5⟩
            rcases pow_dvd_pow 11 he3_2 with ⟨k3, hk3⟩
            rcases dvd_pow_self p4 (by omega : e4 ≠ 0) with ⟨k4, hk4⟩
            exact ⟨k5 * k3 * k4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk5, hk3, hk4]; ring⟩
          have hlt_n : 27225 * p4 < n := by
            rcases hdvd with ⟨k, hk⟩
            have hcop : Nat.Coprime (27225 * p4) p5 := by
              have h27 : (27225 : ℕ) = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 := by decide
              rw [h27]
              exact ((((cop_lt h3_pr hp5_pr.1 (by omega)).pow_left 2).mul_left
                ((cop_lt h5_pr hp5_pr.1 (by omega)).pow_left 2)).mul_left
                ((cop_lt (by decide) hp5_pr.1 (by omega)).pow_left 2)).mul_left (cop_lt hp4_pr.1 hp5_pr.1 (by omega))
            have h5k : p5 ∣ k := hcop.symm.dvd_of_dvd_mul_left (hk ▸ hp5_pr.2.1)
            have hk_gt : 1 < k := by
              have := Nat.le_of_dvd (by
                by_contra h0; push Not at h0; have : k = 0 := by omega
                rw [this, mul_zero] at hk; exact hn_ne hk) h5k
              omega
            rw [hk]; exact lt_mul_of_one_lt_right (by omega) hk_gt
          have hcop27 : Nat.Coprime 27225 p4 := by
            have h27 : (27225 : ℕ) = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 := by decide
            rw [h27]
            exact (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left
              ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_left 2)).mul_left ((cop_lt (by decide) hp4_pr.1 (by omega)).pow_left 2)
          have hsig27 : sigma 1 27225 = 53599 := by
            rw [show (27225 : ℕ) = 9 * 5 ^ 2 * 11 ^ 2 by decide,
                isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9 * 5 ^ 2) (11 ^ 2)),
                isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 (5 ^ 2)),
                sigma_9, sigma_one_apply_prime_pow h5_pr, sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
            decide
          have hsig_p : sigma 1 (27225 * p4) = 53599 * (p4 + 1) := by
            rw [isMultiplicative_sigma.map_mul_of_coprime hcop27, hsig27,
                show p4 = p4 ^ 1 from (pow_one p4).symm, sigma_one_apply_prime_pow hp4_pr.1]
            simp [Finset.sum_range_succ]; omega
          exact abund_of_dvd_sigma hdvd hlt_n hdef (by rw [hsig_p]; omega)
        -- If e5 >= 4: 9*5^4*11^2*p4 is ALREADY ABUNDANT for all p4 <= 89!
        have he5_eq2 : e5 = 2 := by
          by_contra hne2
          have he5_4 : 4 ≤ e5 := by omega
          have hdvd : 680625 * p4 ∣ n := by
            rw [hn_eq]
            rcases pow_dvd_pow 5 he5_4 with ⟨k5, hk5⟩
            rcases pow_dvd_pow 11 he3_2 with ⟨k3, hk3⟩
            rcases dvd_pow_self p4 (by omega : e4 ≠ 0) with ⟨k4, hk4⟩
            exact ⟨k5 * k3 * k4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk5, hk3, hk4]; ring⟩
          have hlt_n : 680625 * p4 < n := by
            rcases hdvd with ⟨k, hk⟩
            have hcop : Nat.Coprime (680625 * p4) p5 := by
              have h68 : (680625 : ℕ) = 3 ^ 2 * 5 ^ 4 * 11 ^ 2 := by decide
              rw [h68]
              exact ((((cop_lt h3_pr hp5_pr.1 (by omega)).pow_left 2).mul_left
                ((cop_lt h5_pr hp5_pr.1 (by omega)).pow_left 4)).mul_left
                ((cop_lt (by decide) hp5_pr.1 (by omega)).pow_left 2)).mul_left (cop_lt hp4_pr.1 hp5_pr.1 (by omega))
            have h5k : p5 ∣ k := hcop.symm.dvd_of_dvd_mul_left (hk ▸ hp5_pr.2.1)
            have hk_gt : 1 < k := by
              have := Nat.le_of_dvd (by
                by_contra h0; push Not at h0; have : k = 0 := by omega
                rw [this, mul_zero] at hk; exact hn_ne hk) h5k
              omega
            rw [hk]; exact lt_mul_of_one_lt_right (by omega) hk_gt
          have hcop68 : Nat.Coprime 680625 p4 := by
            have h68 : (680625 : ℕ) = 3 ^ 2 * 5 ^ 4 * 11 ^ 2 := by decide
            rw [h68]
            exact (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left
              ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_left 4)).mul_left ((cop_lt (by decide) hp4_pr.1 (by omega)).pow_left 2)
          have hsig68 : sigma 1 680625 = 1350349 := by
            rw [show (680625 : ℕ) = 9 * 5 ^ 4 * 11 ^ 2 by decide,
                isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9 * 5 ^ 4) (11 ^ 2)),
                isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 (5 ^ 4)),
                sigma_9, sigma_one_apply_prime_pow h5_pr, sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
            decide
          have hsig_p : sigma 1 (680625 * p4) = 1350349 * (p4 + 1) := by
            rw [isMultiplicative_sigma.map_mul_of_coprime hcop68, hsig68,
                show p4 = p4 ^ 1 from (pow_one p4).symm, sigma_one_apply_prime_pow hp4_pr.1]
            simp [Finset.sum_range_succ]; omega
          exact abund_of_dvd_sigma hdvd hlt_n hdef (by rw [hsig_p]; omega)
        -- Now e5 = 2, e3 >= 2 even, p4 ∈ {67, 71, 73, 79, 83, 89}, E < 23!
        -- Also E must be EVEN (since 9*25*(11*67*71*73*79*83)^2 * 89 > 10^21 => not a square!)
        have hE_even : E % 2 = 0 := by
          have hB8_ev : sigma 1 (9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0 := by
            refine hB8_even_of_sq_big ?_
            have h5_lo : 71 ≤ p5 := prime_step_check (a := 67) hp5_pr.1 (by omega) (by decide)
            have h6_lo : 73 ≤ p6 := by omega
            have h7_lo : 75 ≤ p7 := by omega
            have h8_lo : 77 ≤ p8 := by omega
            have h9_lo : 79 ≤ p9 := by omega
            have hprod : 11 * 67 * 71 * 73 * 75 * 77 ≤ 11 * p4 * p5 * p6 * p7 * p8 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 11 hp4_67) h5_lo) h6_lo) h7_lo) h8_lo
            have hsq := Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 25) (Nat.pow_le_pow_left hprod 2)) h9_lo
            exact le_trans (by decide) hsq
          have hc9 : Nat.Coprime (9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) (p9 ^ e9) :=
            Nat.Coprime.pow_right e9 (((((((((cop_lt h3_pr hp9_pr.1 (by omega)).pow_left 2).mul_left
              ((cop_lt h5_pr hp9_pr.1 (by omega)).pow_left e5)).mul_left
              ((cop_lt (by decide) hp9_pr.1 (by omega)).pow_left e3)).mul_left
              ((cop_lt hp4_pr.1 hp9_pr.1 (by omega)).pow_left e4)).mul_left
              ((cop_lt hp5_pr.1 hp9_pr.1 (by omega)).pow_left e5')).mul_left
              ((cop_lt hp6_pr.1 hp9_pr.1 (by omega)).pow_left e6)).mul_left
              ((cop_lt hp7_pr.1 hp9_pr.1 (by omega)).pow_left e7)).mul_left
              ((cop_lt hp8_pr.1 hp9_pr.1 (by omega)).pow_left e8))
          have hsig_even : sigma 1 n % 2 = 0 := by
            rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hc9, Nat.mul_mod, hB8_ev]; simp
          dsimp only [E]; clear * - hsig_even hab_n; omega
        -- If E ∉ {2, 22}, then E is covered by 2475.properDivisors!
        by_cases hE_in : E = 2 ∨ E = 22
        · -- Residual A: verifyResA_true kills ALL of {67, 71, 73, 79, 83, 89}!
          have hnot5_sig : ¬ (5 ∣ sigma 1 n) := fun hd => by
            have := hE_mod_of_dvd h5dvd hd; rcases hE_in with h | h <;> omega
          have hnotp4_sig : ¬ (p4 ∣ sigma 1 n) := fun hd => by
            have hmod := hE_mod_of_dvd hp4_pr.2.1 hd
            rw [Nat.mod_eq_of_lt (by omega : E < p4)] at hmod
            omega
          have hno_div : ∀ {a : ℕ}, a ∣ sigma 1 n → a % 3 ≠ 0 ∧ a % 5 ≠ 0 ∧ a % p4 ≠ 0 := by
            intro a ha
            exact ⟨fun h => hnot3_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h) ha),
                   fun h => hnot5_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h) ha),
                   fun h => hnotp4_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h) ha)⟩
          have hsig_eq_A : sigma 1 n =
              403 * sigma 1 (11 ^ e3) * sigma 1 (p4 ^ e4) *
              (([(p5, e5'), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]).map fun x => sigma 1 (x.1 ^ x.2)).prod := by
            rw [hsig_n, he5_eq2]
            have hs25 : sigma 1 (5 ^ 2) = 31 := by decide
            rw [hs25]
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
            ring
          have hn_eq_A : n =
              225 * 11 ^ e3 * p4 ^ e4 *
              (([(p5, e5'), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]).map fun x => x.1 ^ x.2).prod := by
            rw [hn_eq, he5_eq2]
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
            ring
          set tail5 : List (ℕ × ℕ) := [(p5, e5'), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
          have h11_mod : sigma 1 (11 ^ e3) % 3 ≠ 0 ∧ sigma 1 (11 ^ e3) % 5 ≠ 0 ∧ sigma 1 (11 ^ e3) % p4 ≠ 0 :=
            hno_div (by rw [hsig_eq_A]; exact ⟨403 * sigma 1 (p4 ^ e4) * (tail5.map fun x => sigma 1 (x.1 ^ x.2)).prod, by ring⟩)
          have h4_mod : sigma 1 (p4 ^ e4) % 3 ≠ 0 ∧ sigma 1 (p4 ^ e4) % 5 ≠ 0 :=
            let m := hno_div (by rw [hsig_eq_A]; exact ⟨403 * sigma 1 (11 ^ e3) * (tail5.map fun x => sigma 1 (x.1 ^ x.2)).prod, by ring⟩)
            ⟨m.1, m.2.1⟩
          have htail_mod : ∀ x ∈ tail5, sigma 1 (x.1 ^ x.2) % 3 ≠ 0 ∧ sigma 1 (x.1 ^ x.2) % 5 ≠ 0 ∧ sigma 1 (x.1 ^ x.2) % p4 ≠ 0 := by
            intro x hx
            have hdvd_s : sigma 1 (x.1 ^ x.2) ∣ sigma 1 n := by
              rw [hsig_eq_A]
              refine dvd_mul_of_dvd_right (List.dvd_prod ?_) _
              exact List.mem_map_of_mem hx
            exact hno_div hdvd_s
          have htail_pr : ∀ x ∈ tail5, x.1.Prime ∧ 1 ≤ x.2 := by
            intro x hx; simp only [tail5, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact ⟨hp5_pr.1, he5'⟩
            · exact ⟨hp6_pr.1, he6⟩
            · exact ⟨hp7_pr.1, he7⟩
            · exact ⟨hp8_pr.1, he8⟩
            · exact ⟨hp9_pr.1, he9⟩
          have htail_pair : tail5.Pairwise (fun x y => x.1 < y.1) := by
            simp [tail5]; omega
          have hpref_A : ∀ P_pref : List (ℕ × ℕ), P_pref <+: tail5 → P_pref ≠ tail5 →
              403 * sigma 1 (11 ^ e3) * sigma 1 (p4 ^ e4) * (P_pref.map fun x => sigma 1 (x.1 ^ x.2)).prod <
              2 * (225 * 11 ^ e3 * p4 ^ e4 * (P_pref.map fun x => x.1 ^ x.2).prod) := by
            intro P_pref hP hne
            rcases hP with ⟨suf, hsuf⟩
            have hsuf_ne : suf ≠ [] := fun h => hne (by simpa [h] using hsuf)
            have hdvd_n : 225 * 11 ^ e3 * p4 ^ e4 * (P_pref.map fun x => x.1 ^ x.2).prod ∣ n := by
              rw [hn_eq_A, ← hsuf, List.map_append, List.prod_append]
              exact ⟨(suf.map fun x => x.1 ^ x.2).prod, by ring⟩
            have hsuf_gt : 1 < (suf.map fun x => x.1 ^ x.2).prod := by
              rcases suf with _ | ⟨a, rest⟩
              · exact absurd rfl hsuf_ne
              · have ha_mem : a ∈ tail5 := by rw [← hsuf]; simp
                have ha_pr := htail_pr a ha_mem
                have ha_gt : 1 < a.1 ^ a.2 := one_lt_pow₀ ha_pr.1.one_lt (by omega)
                have hrest_pos : 1 ≤ (rest.map fun x => x.1 ^ x.2).prod := by
                  refine list_one_le_prod fun y hy => ?_
                  rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
                  have hz_mem : z ∈ tail5 := by rw [← hsuf]; simp [hz]
                  exact Nat.one_le_pow _ _ (htail_pr z hz_mem).1.pos
                rw [List.map_cons, List.prod_cons]
                exact lt_of_lt_of_le ha_gt (Nat.le_mul_of_pos_right _ hrest_pos)
            have hP_pos : 0 < (P_pref.map fun x => x.1 ^ x.2).prod := by
              refine list_one_le_prod fun y hy => ?_
              rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
              exact Nat.one_le_pow _ _ (htail_pr z (by rw [← hsuf]; simp [hz])).1.pos
            have hlt_n : 225 * 11 ^ e3 * p4 ^ e4 * (P_pref.map fun x => x.1 ^ x.2).prod < n := by
              rw [hn_eq_A, ← hsuf, List.map_append, List.prod_append]
              rw [← mul_assoc (225 * 11 ^ e3 * p4 ^ e4)]
              have hbase_pos : 0 < 225 * 11 ^ e3 * p4 ^ e4 :=
                Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e3)) (pow_pos hp4_pr.1.pos e4)
              exact lt_mul_of_one_lt_right (Nat.mul_pos hbase_pos hP_pos) hsuf_gt
            have hsig_pref : sigma 1 (225 * 11 ^ e3 * p4 ^ e4 * (P_pref.map fun x => x.1 ^ x.2).prod) =
                403 * sigma 1 (11 ^ e3) * sigma 1 (p4 ^ e4) * (P_pref.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
              have hP_sub : ∀ x ∈ P_pref, x ∈ tail5 := fun x hx => by rw [← hsuf]; simp [hx]
              have hP_pair : P_pref.Pairwise (fun x y => x.1 < y.1) := by
                rw [← hsuf] at htail_pair; exact (List.pairwise_append.mp htail_pair).1
              have hsig_list : ∀ (L0 : List (ℕ × ℕ)),
                  (∀ x ∈ L0, x.1.Prime) → L0.Pairwise (fun x y => x.1 < y.1) →
                  sigma 1 (L0.map fun x => x.1 ^ x.2).prod = (L0.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
                intro L0
                induction L0 with
                | nil => intro _ _; simp
                | cons a rs ihr =>
                  intro hpr0 hpw0
                  rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
                  have hcop_a : Nat.Coprime (a.1 ^ a.2) (rs.map fun x => x.1 ^ x.2).prod := by
                    refine coprime_list_prod_right fun y hy => ?_
                    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
                    exact (cop_lt (hpr0 a (by simp)) (hpr0 z (by simp [hz]))
                      ((List.pairwise_cons.mp hpw0).1 z hz)).pow _ _
                  rw [isMultiplicative_sigma.map_mul_of_coprime hcop_a,
                      ihr (fun z hz => hpr0 z (by simp [hz])) (List.pairwise_cons.mp hpw0).2]
              have hcop_base : Nat.Coprime (225 * 11 ^ e3 * p4 ^ e4) (P_pref.map fun x => x.1 ^ x.2).prod := by
                refine coprime_list_prod_right fun y hy => ?_
                rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
                have hz_m := hP_sub z hz
                have hz_pr := (htail_pr z hz_m).1
                have hz_gt : p4 < z.1 := by
                  simp only [tail5, List.mem_cons, List.not_mem_nil, or_false] at hz_m
                  rcases hz_m with rfl | rfl | rfl | rfl | rfl <;> omega
                have h225 : (225 : ℕ) = 3 ^ 2 * 5 ^ 2 := by decide
                rw [h225]
                exact ((((cop_lt h3_pr hz_pr (by omega)).pow_left 2).mul_left
                  ((cop_lt h5_pr hz_pr (by omega)).pow_left 2)).mul_left
                  ((cop_lt (by decide) hz_pr (by omega)).pow_left e3)).mul_left
                  ((cop_lt hp4_pr.1 hz_pr hz_gt).pow_left e4) |>.pow_right z.2
              have hcop4 : Nat.Coprime (225 * 11 ^ e3) (p4 ^ e4) := by
                have h225 : (225 : ℕ) = 3 ^ 2 * 5 ^ 2 := by decide
                rw [h225]
                exact (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left
                  ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_left 2)).mul_left
                  ((cop_lt (by decide) hp4_pr.1 (by omega)).pow_left e3) |>.pow_right e4
              have hcop11 : Nat.Coprime 225 (11 ^ e3) := (by decide : Nat.Coprime 225 11).pow_right e3
              have hs225 : sigma 1 225 = 403 := by decide +kernel
              rw [isMultiplicative_sigma.map_mul_of_coprime hcop_base,
                  isMultiplicative_sigma.map_mul_of_coprime hcop4,
                  isMultiplicative_sigma.map_mul_of_coprime hcop11, hs225,
                  hsig_list P_pref (fun z hz => (htail_pr z (hP_sub z hz)).1) hP_pair]
            have hdef_p := hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩)
            rw [Nat.Deficient] at hdef_p
            have hsig_eq := sigma_eq_properSum_add_self (225 * 11 ^ e3 * p4 ^ e4 * (P_pref.map fun x => x.1 ^ x.2).prod)
            simp only [id_eq] at hsig_eq
            rw [← hsig_pref]
            omega
          have hA_all := verifyResA_true
          unfold verifyResA at hA_all
          simp only [Bool.and_eq_true] at hA_all
          have hp4_set : p4 = 67 ∨ p4 = 71 ∨ p4 = 73 ∨ p4 = 79 ∨ p4 = 83 ∨ p4 = 89 := by
            have hnotc := isSmallComp_false_of_prime hp4_pr.1
            have hodd := hp4_pr.2.2.2
            have hck : ∀ k, 67 ≤ k → k ≤ 89 → k % 2 = 1 → isSmallComp k = false →
                k = 67 ∨ k = 71 ∨ k = 73 ∨ k = 79 ∨ k = 83 ∨ k = 89 := by decide +kernel
            exact hck p4 hp4_67 hp4_le89 hodd hnotc
          have hE_list : 403 * sigma 1 (11 ^ e3) * sigma 1 (p4 ^ e4) * (tail5.map fun x => sigma 1 (x.1 ^ x.2)).prod -
              2 * (225 * 11 ^ e3 * p4 ^ e4 * (tail5.map fun x => x.1 ^ x.2).prod) ∈ ([2, 22] : List ℕ) := by
            rw [← hsig_eq_A, ← hn_eq_A]; simp [E, hE_in]
          rcases hp4_set with h67 | h71 | h73 | h79 | h83 | h89
          · subst h67
            have h5_71 : 71 ≤ p5 := prime_step_check (a := 67) hp5_pr.1 (by omega) (by decide)
            exact verifyResAOne_sound hA_all.1.1.1.1.1 hp4_pr.1 (by decide) he3_2 he3_even he4
              rfl htail_pr htail_pair (fun x hx => by simp [tail5] at hx; subst hx; rw [primeAt_8]; exact h5_71)
              h11_mod h4_mod htail_mod hpref_A (hn_eq_A ▸ hn_lt) (hn_eq_A ▸ hsig_eq_A ▸ hab_n) hE_list
          · subst h71
            have h5_73 : 73 ≤ p5 := prime_step_check (a := 71) hp5_pr.1 (by omega) (by decide)
            exact verifyResAOne_sound hA_all.1.1.1.1.2 hp4_pr.1 (by decide) he3_2 he3_even he4
              rfl htail_pr htail_pair (fun x hx => by simp [tail5] at hx; subst hx; rw [primeAt_9]; exact h5_73)
              h11_mod h4_mod htail_mod hpref_A (hn_eq_A ▸ hn_lt) (hn_eq_A ▸ hsig_eq_A ▸ hab_n) hE_list
          · subst h73
            have h5_79 : 79 ≤ p5 := prime_step_check (a := 73) hp5_pr.1 (by omega) (by decide)
            exact verifyResAOne_sound hA_all.1.1.1.2 hp4_pr.1 (by decide) he3_2 he3_even he4
              rfl htail_pr htail_pair (fun x hx => by simp [tail5] at hx; subst hx; rw [primeAt_10]; exact h5_79)
              h11_mod h4_mod htail_mod hpref_A (hn_eq_A ▸ hn_lt) (hn_eq_A ▸ hsig_eq_A ▸ hab_n) hE_list
          · subst h79
            have h5_83 : 83 ≤ p5 := prime_step_check (a := 79) hp5_pr.1 (by omega) (by decide)
            exact verifyResAOne_sound hA_all.1.1.2 hp4_pr.1 (by decide) he3_2 he3_even he4
              rfl htail_pr htail_pair (fun x hx => by simp [tail5] at hx; subst hx; rw [primeAt_11]; exact h5_83)
              h11_mod h4_mod htail_mod hpref_A (hn_eq_A ▸ hn_lt) (hn_eq_A ▸ hsig_eq_A ▸ hab_n) hE_list
          · subst h83
            have h5_89 : 89 ≤ p5 := prime_step_check (a := 83) hp5_pr.1 (by omega) (by decide)
            exact verifyResAOne_sound hA_all.1.2 hp4_pr.1 (by decide) he3_2 he3_even he4
              rfl htail_pr htail_pair (fun x hx => by simp [tail5] at hx; subst hx; rw [primeAt_12]; exact h5_89)
              h11_mod h4_mod htail_mod hpref_A (hn_eq_A ▸ hn_lt) (hn_eq_A ▸ hsig_eq_A ▸ hab_n) hE_list
          · subst h89
            have h5_97 : 97 ≤ p5 := prime_step_check (a := 89) hp5_pr.1 (by omega) (by decide)
            exact verifyResAOne_sound hA_all.2 hp4_pr.1 (by decide) he3_2 he3_even he4
              rfl htail_pr htail_pair (fun x hx => by simp [tail5] at hx; subst hx; rw [primeAt_13]; exact h5_97)
              h11_mod h4_mod htail_mod hpref_A (hn_eq_A ▸ hn_lt) (hn_eq_A ▸ hsig_eq_A ▸ hab_n) hE_list
        · -- E < 23, E even, E ∉ {2, 22} => E is in 2475.properDivisors!
          have hbit_even : ∀ x < 23, x % 2 = 0 → x ≠ 2 → x ≠ 22 → (maskFrom pdivs2475).testBit x = true := by
            decide +kernel
          have hbit := hbit_even E hE23 hE_even (fun h => hE_in (Or.inl h)) (fun h => hE_in (Or.inr h))
          rcases maskFrom_sound pdivs2475 (by decide) E hbit with ⟨t, ht, hsum⟩
          have hdvd2475 : ∀ y ∈ pdivs2475, y ∣ 2475 ∧ y < 2475 := by decide
          have hss2475 : IsPropSum 2475 E := ⟨t, fun y hy => Nat.mem_properDivisors.mpr (hdvd2475 y (ht y hy)), hsum⟩
          have h2475_dvd : 2475 ∣ n := by
            rw [hn_eq]
            rcases pow_dvd_pow 5 he5_2 with ⟨k5, hk5⟩
            rcases dvd_pow_self 11 (by omega : e3 ≠ 0) with ⟨k3, hk3⟩
            exact ⟨k5 * k3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk5, hk3]; ring⟩
          exact hnot_pp (pseudoperfect_of_isPropSum_excess hab_n (isPropSum_mono h2475_dvd hn_ne hss2475))
      -- Now 23 <= E, p3 = 11, e5 >= 2, 43 <= p4 <= 89!
      -- Lift PropCov 2475 23 -> 9*5^e5*11 -> 9*5^e5*11^e3 -> 9*5^e5*11^e3*p4^e4 -> finish_five!
      have hres_99_5 : ∀ r < 5, ∃ c ≤ 12, c % 5 = r ∧ IsDivSum (9 * 11) c :=
        fun r hr => let ⟨c, hc, hm, hd⟩ := res_9_mod_5 r hr
        ⟨c, hc, hm, isDivSum_mono (dvd_mul_right 9 11) (by decide) hd⟩
      have hcov5 := propCov_mul_prime_dvd_iter (m := 9 * 11) (p := 5) (k0 := 2) (e := e5 - 2) (L := 23) (M := 12)
        (by decide) (by decide) h5_pr (by simpa using cert_2475.1) (by simpa using cert_2475.2.1)
        hres_99_5 (by decide) (by rw [show 9 * 11 * 5 ^ 2 = 2475 by decide, sigma_2475]; omega)
        (by rw [show 9 * 11 * 5 ^ 2 = 2475 by decide, sigma_2475, show sigma 1 (9 * 11) = 156 by decide]; omega)
      have he5_eq : 2 + (e5 - 2) = e5 := by omega
      rw [he5_eq] at hcov5
      have hcomm5 : 9 * 11 * 5 ^ e5 = (9 * 5 ^ e5) * 11 ^ 1 := by ring
      rw [hcomm5] at hcov5
      have hres_5e_11 : ∀ r < 11, ∃ c ≤ 18, c % 11 = r ∧ IsDivSum (9 * 5 ^ e5) c := by
        intro r hr
        rcases res_45_mod_11 r hr with ⟨c, hc, hm, hd⟩
        have h45_dvd : 45 ∣ 9 * 5 ^ e5 := by
          rcases dvd_pow_self 5 (by omega : e5 ≠ 0) with ⟨k, hk⟩
          exact ⟨k, by rw [hk]; ring⟩
        exact ⟨c, hc, hm, isDivSum_mono h45_dvd (by positivity) hd⟩
      have hP5_ge : 2361 ≤ sigma 1 ((9 * 5 ^ e5) * 11 ^ 1) - (9 * 5 ^ e5) * 11 ^ 1 := by
        have hdvd : 2475 ∣ (9 * 5 ^ e5) * 11 ^ 1 := by
          rcases pow_dvd_pow 5 he5_2 with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
        have h := propSum_ge_of_dvd hdvd (by positivity)
        rw [sigma_2475] at h; omega
      have hsig5_le : sigma 1 (9 * 5 ^ e5) ≤ 2 * (9 * 5 ^ e5) := by
        have hcop : Nat.Coprime 9 (5 ^ e5) := (by decide : Nat.Coprime 9 5).pow_right e5
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_9]
        have hlt := sigma_prime_pow_mul_sub_one_lt h5_pr e5
        clear * - hlt; omega
      have hc5_11 : Nat.Coprime (9 * 5 ^ e5) 11 :=
        (by decide : Nat.Coprime 9 11).mul_left ((by decide : Nat.Coprime 5 11).pow_left e5)
      have hP5_big : sigma 1 (9 * 5 ^ e5) + 2 * 11 * 23 ≤ 11 * (sigma 1 ((9 * 5 ^ e5) * 11 ^ 1) - (9 * 5 ^ e5) * 11 ^ 1) := by
        have h45_ge : 4 * ((9 * 5 ^ e5) * 11 ^ 1) ≤ 5 * (sigma 1 ((9 * 5 ^ e5) * 11 ^ 1) - (9 * 5 ^ e5) * 11 ^ 1) :=
          nine_five_pow_mul_p45 he5_2 (by decide) (by decide) (by decide) hc5_11
        have h9_ge : 225 ≤ 9 * 5 ^ e5 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 5) he5_2; omega
        omega
      have hcov3 := propCov_mul_prime_dvd_iter (m := 9 * 5 ^ e5) (p := 11) (k0 := 1) (e := e3 - 1) (L := 23) (M := 18)
        hc5_11 (by positivity) (by decide) hcov5.1 hcov5.2 hres_5e_11 (by decide) (by omega) hP5_big
      have he3_eq : 1 + (e3 - 1) = e3 := by omega
      rw [he3_eq] at hcov3
      have hP3_ge : 2361 ≤ sigma 1 (9 * 5 ^ e5 * 11 ^ e3) - 9 * 5 ^ e5 * 11 ^ e3 := by
        have hdvd : 2475 ∣ 9 * 5 ^ e5 * 11 ^ e3 := by
          rcases pow_dvd_pow 5 he5_2 with ⟨k5, hk5⟩
          rcases dvd_pow_self 11 (by omega : e3 ≠ 0) with ⟨k3, hk3⟩
          exact ⟨k5 * k3, by rw [hk5, hk3]; ring⟩
        have h := propSum_ge_of_dvd hdvd (by positivity)
        rw [sigma_2475] at h; omega
      have hP45_3 : 4 * (9 * 5 ^ e5 * 11 ^ e3) ≤ 5 * (sigma 1 (9 * 5 ^ e5 * 11 ^ e3) - 9 * 5 ^ e5 * 11 ^ e3) :=
        nine_five_pow_mul_p45 he5_2 (by decide) (by decide) he3 hc5_11
      have hc34 : Nat.Coprime (9 * 5 ^ e5 * 11 ^ e3) p4 :=
        (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left
          ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_left e5)).mul_left ((cop_lt (by decide) hp4_pr.1 (by omega)).pow_left e3)
      have hcov4 := propCov_mul_coprime_pow hc34 (by positivity) hp4_pr.1 (by omega) he4
        hcov3.1 hcov3.2 (by decide) hP45_3 (by omega)
      have hP45_4 : 4 * (9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4) ≤ 5 * (sigma 1 (9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4) - 9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4) :=
        sigma_ratio_mono_coprime (hc34.pow_right e4) hP45_3
      have hB4_ge : 9400 ≤ 9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4 := by
        have h1 : 25 ≤ 5 ^ e5 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide) he5_2)
        have h2 : 11 ≤ 11 ^ e3 := Nat.le_self_pow (by omega) 11
        have h3 : 43 ≤ p4 ^ e4 := le_trans hp4_43 (Nat.le_self_pow (by omega) p4)
        have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h1) h2) h3
        clear * - h4; omega
      have hB8_even : sigma 1 (9 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0 := by
        refine hB8_even_of_sq_big ?_
        have h5_lo : 45 ≤ p5 := by omega
        have h6_lo : 47 ≤ p6 := by omega
        have h7_lo : 49 ≤ p7 := by omega
        have h8_lo : 51 ≤ p8 := by omega
        have h9_lo : 53 ≤ p9 := by omega
        have hprod : 11 * 43 * 45 * 47 * 49 * 51 ≤ 11 * p4 * p5 * p6 * p7 * p8 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 11 hp4_43) h5_lo) h6_lo) h7_lo) h8_lo
        have hsq := Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 25) (Nat.pow_le_pow_left hprod 2)) h9_lo
        exact le_trans (by decide) hsq
      have hpp := propCov_finish_five hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
        he5' he6 he7 he8 he9 h56 h67 h78 h89 (by omega) hB4_ge (by decide) (by decide)
        (hB4_cop hp5_pr.1 (by omega)) (hB4_cop hp6_pr.1 (by omega)) (hB4_cop hp7_pr.1 (by omega))
        (hB4_cop hp8_pr.1 (by omega)) (hB4_cop hp9_pr.1 (by omega))
        hcov4.1 hcov4.2 hP45_4 (hn_eq ▸ hn_lt) (hn_eq ▸ hn_ab) (hn_eq ▸ hdef) hB8_even (hn_eq ▸ (by omega : 23 ≤ E))
      exact hnot_pp (hn_eq.symm ▸ hpp)
  · -- ========================================================
    -- Branch 3: p3 = 13 (13 | E ALWAYS!)
    -- ========================================================
    subst hp3_13
    clear hH_b hH_c hH_d hH_e hH_f
    have hE_mod13 : E % 13 = 0 := by
      refine hE_mod_of_dvd hp3_pr.2.1 ?_
      rw [hsig_n]
      exact ⟨sigma 1 (5 ^ e5) * sigma 1 (13 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
        sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9), by ring⟩
    by_cases he5_1 : e5 = 1
    · -- p3 = 13, e5 = 1: E < 36 covered by cert_585; E >= 36 lifted via 585 (e3=1) or 7605 (e3>=2)!
      by_cases hE36 : E < 36
      · have hss := cert_585.2.2 E hE36 hE_mod13
        have h585_dvd : 585 ∣ n := by
          rw [hn_eq, he5_1, pow_one]
          rcases dvd_pow_self 13 (by omega : e3 ≠ 0) with ⟨k, hk⟩
          exact ⟨k * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk]; ring⟩
        exact hnot_pp (pseudoperfect_of_isPropSum_excess hab_n (isPropSum_mono h585_dvd hn_ne hss))
      -- Abundancy bound: p4 < 83!
      have hp4_lt83 : p4 < 83 := by
        by_contra hge; push Not at hge
        have h5 : 89 ≤ p5 := prime_step_check (a := 83) hp5_pr.1 (by omega) (by decide)
        have h6 : 97 ≤ p6 := prime_step_check (a := 89) hp6_pr.1 (by omega) (by decide)
        have h7 : 101 ≤ p7 := prime_step_check (a := 97) hp7_pr.1 (by omega) (by decide)
        have h8 : 103 ≤ p8 := prime_step_check (a := 101) hp8_pr.1 (by omega) (by decide)
        have h9 : 107 ≤ p9 := prime_step_check (a := 103) hp9_pr.1 (by omega) (by decide)
        have hs13 : sigma 1 (13 ^ e3) * 12 < 13 * 13 ^ e3 := sigma_prime_pow_mul_sub_one_lt (by decide) e3
        have hab' : 2 * (90 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
            169 * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
            sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
          have h1 : 2 * (9 * 5 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * 12 <
              13 * 6 * (sigma 1 (13 ^ e3) * 12) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
            have hsig5 : sigma 1 (5 ^ 1) = 6 := by decide
            rw [hsig_n, hn_eq, he5_1, hsig5, pow_one] at hab_n
            have := Nat.mul_lt_mul_of_pos_right hab_n (by decide : 0 < 12)
            linarith
          have h2 : 13 * 6 * (sigma 1 (13 ^ e3) * 12) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) <
              13 * 6 * (13 * 13 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
            have hpos : 0 < sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
                sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
              have : ∀ m, 0 < m → 0 < sigma 1 m := fun m hm => by have := sigma_eq_properSum_add_self m; omega
              exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
                (this _ (pow_pos hp4_pr.1.pos _)) (this _ (pow_pos hp5_pr.1.pos _)))
                (this _ (pow_pos hp6_pr.1.pos _))) (this _ (pow_pos hp7_pr.1.pos _)))
                (this _ (pow_pos hp8_pr.1.pos _))) (this _ (pow_pos hp9_pr.1.pos _))
            have hA := Nat.mul_lt_mul_of_pos_left hs13 (by decide : 0 < 13 * 6)
            have hB := Nat.mul_lt_mul_of_pos_right hA hpos
            linarith
          have h3 := lt_trans h1 h2
          have hl : (2 * (90 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) * (6 * 13 ^ e3) =
              2 * (9 * 5 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * 12 := by ring
          have hr : (169 * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
              sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9)) * (6 * 13 ^ e3) =
              13 * 6 * (13 * 13 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by ring
          rw [← hl, ← hr] at h3
          exact Nat.lt_of_mul_lt_mul_right h3
        exact abundancy_6_tail_bound hp4_pr.1 hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hge h5 h6 h7 h8 h9 hab' (by decide)
      have hcov3 : PropCov (45 * 13 ^ e3) 36 ∧ NoConsecMiss (45 * 13 ^ e3) := by
        by_cases he3_1 : e3 = 1
        · rw [he3_1, pow_one]; exact ⟨cert_585.1, cert_585.2.1⟩
        · have he3_2 : 2 ≤ e3 := by omega
          have h := propCov_mul_prime_dvd_iter (m := 45) (p := 13) (k0 := 2) (e := e3 - 2) (L := 36) (M := 24)
            (by decide) (by decide) (by decide)
            (by simpa [show 45 * 13 ^ 2 = 7605 by decide] using cert_7605.1)
            (by simpa [show 45 * 13 ^ 2 = 7605 by decide] using cert_7605.2.1)
            res_45_mod_13 (by decide)
            (by rw [show 45 * 13 ^ 2 = 7605 by decide, sigma_7605]; omega)
            (by rw [show 45 * 13 ^ 2 = 7605 by decide, sigma_7605, sigma_45]; omega)
          have heq : 2 + (e3 - 2) = e3 := by omega
          rwa [heq] at h
      have hP3_ge : 507 ≤ sigma 1 (45 * 13 ^ e3) - 45 * 13 ^ e3 := by
        have hdvd : 585 ∣ 45 * 13 ^ e3 := by
          rcases dvd_pow_self 13 (by omega : e3 ≠ 0) with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
        have h := propSum_ge_of_dvd hdvd (by positivity)
        rw [sigma_585] at h; omega
      have hP45_3 : 4 * (45 * 13 ^ e3) ≤ 5 * (sigma 1 (45 * 13 ^ e3) - 45 * 13 ^ e3) := by
        have hcop : Nat.Coprime 45 (13 ^ e3) := (by decide : Nat.Coprime 45 13).pow_right e3
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_45]
        have hs13 : 14 * 13 ^ (e3 - 1) ≤ sigma 1 (13 ^ e3) := by
          rw [sigma_one_apply_prime_pow (by decide)]
          have hsub : {e3 - 1, e3} ⊆ range (e3 + 1) := by
            intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> omega
          have hle := Finset.sum_le_sum_of_subset (f := fun k => 13 ^ k) hsub
          rw [Finset.sum_pair (by omega)] at hle
          have : 13 ^ e3 = 13 * 13 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, _root_.pow_succ']
          omega
        have hpow : 13 ^ e3 = 13 * 13 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, _root_.pow_succ']
        omega
      have hc34 : Nat.Coprime (45 * 13 ^ e3) p4 :=
        (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left (cop_lt h5_pr hp4_pr.1 (by omega))).mul_left
          ((cop_lt (by decide) hp4_pr.1 (by omega)).pow_left e3)
      have hcov4 := propCov_mul_coprime_pow hc34 (by positivity) hp4_pr.1 (by omega) he4
        hcov3.1 hcov3.2 (by decide) hP45_3 (by omega)
      have hB4_eq : 9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4 = 45 * 13 ^ e3 * p4 ^ e4 := by rw [he5_1]; ring
      have hP45_4 : 4 * (9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4) ≤ 5 * (sigma 1 (9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4) - 9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4) := by
        rw [hB4_eq]; exact sigma_ratio_mono_coprime (hc34.pow_right e4) hP45_3
      have hp4_17 : 17 ≤ p4 := by
        have hne15 : p4 ≠ 15 := fun h => by subst h; exact absurd hp4_pr.1 (by decide)
        have := hp4_pr.2.2.2; omega
      have hB4_ge : 9400 ≤ 9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4 := by
        rw [hB4_eq]
        have h1 : 13 ≤ 13 ^ e3 := Nat.le_self_pow (by omega) 13
        have h2 : 17 ≤ p4 ^ e4 := le_trans hp4_17 (Nat.le_self_pow (by omega) p4)
        have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 45 h1) h2
        clear * - h3; omega
      have hB8_even : sigma 1 (9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0 := by
        have hcop5 : Nat.Coprime (9 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) 5 := by
          rw [Nat.coprime_comm]
          exact ((((((by decide : Nat.Coprime 5 9).mul_right
            ((cop_lt h5_pr (by decide) (by decide)).pow_right e3)).mul_right
            ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_right e4)).mul_right
            ((cop_lt h5_pr hp5_pr.1 (by omega)).pow_right e5')).mul_right
            ((cop_lt h5_pr hp6_pr.1 (by omega)).pow_right e6)).mul_right
            ((cop_lt h5_pr hp7_pr.1 (by omega)).pow_right e7)).mul_right
            ((cop_lt h5_pr hp8_pr.1 (by omega)).pow_right e8)
        have heq : 9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
            (9 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) * 5 ^ 1 := by rw [he5_1]; ring
        rw [heq]; exact even_sigma_of_odd_exp_in_prod hcop5 h5_pr (by decide) (by decide)
      have hpp := propCov_finish_five hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
        he5' he6 he7 he8 he9 h56 h67 h78 h89 (by omega) hB4_ge (by decide) (by decide)
        (hB4_cop hp5_pr.1 (by omega)) (hB4_cop hp6_pr.1 (by omega)) (hB4_cop hp7_pr.1 (by omega))
        (hB4_cop hp8_pr.1 (by omega)) (hB4_cop hp9_pr.1 (by omega))
        (hB4_eq.symm ▸ hcov4.1) (hB4_eq.symm ▸ hcov4.2) hP45_4
        (hn_eq ▸ hn_lt) (hn_eq ▸ hn_ab) (hn_eq ▸ hdef) hB8_even (hn_eq ▸ (by omega : 36 ≤ E))
      exact hnot_pp (hn_eq.symm ▸ hpp)
    · -- p3 = 13, e5 >= 2: E < 12 covered by cert_2925; E >= 12 lifted via 2925!
      have he5_2 : 2 ≤ e5 := by omega
      by_cases hE12 : E < 12
      · have hss := cert_2925.2.2 E hE12 hE_mod13
        have h2925_dvd : 2925 ∣ n := by
          rw [hn_eq]
          rcases pow_dvd_pow 5 he5_2 with ⟨k5, hk5⟩
          rcases dvd_pow_self 13 (by omega : e3 ≠ 0) with ⟨k3, hk3⟩
          exact ⟨k5 * k3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk5, hk3]; ring⟩
        exact hnot_pp (pseudoperfect_of_isPropSum_excess hab_n (isPropSum_mono h2925_dvd hn_ne hss))
      -- Rule out p4 <= 23 (since 9*25*13*p4 is ALREADY ABUNDANT for p4 in {17, 19, 23}!)
      have hp4_29 : 29 ≤ p4 := by
        by_contra hlt; push Not at hlt
        have hdvd : 2925 * p4 ∣ n := by
          rw [hn_eq]
          rcases pow_dvd_pow 5 he5_2 with ⟨k5, hk5⟩
          rcases dvd_pow_self 13 (by omega : e3 ≠ 0) with ⟨k3, hk3⟩
          rcases dvd_pow_self p4 (by omega : e4 ≠ 0) with ⟨k4, hk4⟩
          exact ⟨k5 * k3 * k4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk5, hk3, hk4]; ring⟩
        have hlt_n : 2925 * p4 < n := by
          rcases hdvd with ⟨k, hk⟩
          have hcop : Nat.Coprime (2925 * p4) p5 := by
            have h29 : (2925 : ℕ) = 3 ^ 2 * 5 ^ 2 * 13 := by decide
            rw [h29]
            exact ((((cop_lt h3_pr hp5_pr.1 (by omega)).pow_left 2).mul_left
              ((cop_lt h5_pr hp5_pr.1 (by omega)).pow_left 2)).mul_left
              (cop_lt (by decide) hp5_pr.1 (by omega))).mul_left (cop_lt hp4_pr.1 hp5_pr.1 (by omega))
          have h5k : p5 ∣ k := hcop.symm.dvd_of_dvd_mul_left (hk ▸ hp5_pr.2.1)
          have hk_gt : 1 < k := by
            have := Nat.le_of_dvd (by
              by_contra h0; push Not at h0; have : k = 0 := by omega
              rw [this, mul_zero] at hk; exact hn_ne hk) h5k
            omega
          rw [hk]; exact lt_mul_of_one_lt_right (by omega) hk_gt
        have hcop29 : Nat.Coprime 2925 p4 := by
          have h29 : (2925 : ℕ) = 3 ^ 2 * 5 ^ 2 * 13 := by decide
          rw [h29]
          exact (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left
            ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_left 2)).mul_left (cop_lt (by decide) hp4_pr.1 (by omega))
        have hsig_p : sigma 1 (2925 * p4) = 5642 * (p4 + 1) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop29, sigma_2925,
              show p4 = p4 ^ 1 from (pow_one p4).symm, sigma_one_apply_prime_pow hp4_pr.1]
          simp [Finset.sum_range_succ]; omega
        have hle27 : p4 ≤ 27 := by have := hp4_pr.2.2.2; omega
        exact abund_of_dvd_sigma hdvd hlt_n hdef (by rw [hsig_p]; omega)
      -- Abundancy upper bound: p4 < 263!
      have hp4_lt263 : p4 < 263 := by
        by_contra hge; push Not at hge
        have h5 : 269 ≤ p5 := prime_step_check (a := 263) hp5_pr.1 (by omega) (by decide)
        have h6 : 271 ≤ p6 := prime_step_check (a := 269) hp6_pr.1 (by omega) (by decide)
        have h7 : 277 ≤ p7 := prime_step_check (a := 271) hp7_pr.1 (by omega) (by decide)
        have h8 : 281 ≤ p8 := prime_step_check (a := 277) hp8_pr.1 (by omega) (by decide)
        have h9 : 283 ≤ p9 := prime_step_check (a := 281) hp9_pr.1 (by omega) (by decide)
        have hs5 : sigma 1 (5 ^ e5) * 4 < 5 * 5 ^ e5 := sigma_prime_pow_mul_sub_one_lt h5_pr e5
        have hs13 : sigma 1 (13 ^ e3) * 12 < 13 * 13 ^ e3 := sigma_prime_pow_mul_sub_one_lt (by decide) e3
        have hab' : 2 * (432 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
            845 * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
            sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
          have h12 := Nat.mul_lt_mul_of_lt_of_lt hs5 hs13
          have hpos : 0 < sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
              sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
            have : ∀ m, 0 < m → 0 < sigma 1 m := fun m hm => by have := sigma_eq_properSum_add_self m; omega
            exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
              (this _ (pow_pos hp4_pr.1.pos _)) (this _ (pow_pos hp5_pr.1.pos _)))
              (this _ (pow_pos hp6_pr.1.pos _))) (this _ (pow_pos hp7_pr.1.pos _)))
              (this _ (pow_pos hp8_pr.1.pos _))) (this _ (pow_pos hp9_pr.1.pos _))
          have hA : 2 * n * 48 < sigma 1 n * 48 := Nat.mul_lt_mul_of_pos_right hab_n (by decide)
          have hB : sigma 1 n * 48 < (845 * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
              sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9)) * (5 ^ e5 * 13 ^ e3) := by
            rw [hsig_n]
            have := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h12 (by decide : 0 < 13)) hpos
            linarith
          have h3 := lt_trans hA hB
          have hl : (2 * (432 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) * (5 ^ e5 * 13 ^ e3) =
              2 * n * 48 := by rw [hn_eq]; ring
          rw [← hl] at h3
          exact Nat.lt_of_mul_lt_mul_right h3
        exact abundancy_6_tail_bound hp4_pr.1 hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hge h5 h6 h7 h8 h9 hab' (by decide)
      -- Lift PropCov 2925 12 -> 9*5^e5*13 -> 9*5^e5*13^e3 -> 9*5^e5*13^e3*p4^e4 -> finish_five!
      have hres_117_5 : ∀ r < 5, ∃ c ≤ 12, c % 5 = r ∧ IsDivSum (9 * 13) c :=
        fun r hr => let ⟨c, hc, hm, hd⟩ := res_9_mod_5 r hr
        ⟨c, hc, hm, isDivSum_mono (dvd_mul_right 9 13) (by decide) hd⟩
      have hcov5 := propCov_mul_prime_dvd_iter (m := 9 * 13) (p := 5) (k0 := 2) (e := e5 - 2) (L := 12) (M := 12)
        (by decide) (by decide) h5_pr (by simpa using cert_2925.1) (by simpa using cert_2925.2.1)
        hres_117_5 (by decide) (by rw [show 9 * 13 * 5 ^ 2 = 2925 by decide, sigma_2925]; omega)
        (by rw [show 9 * 13 * 5 ^ 2 = 2925 by decide, sigma_2925, show sigma 1 (9 * 13) = 182 by decide]; omega)
      have he5_eq : 2 + (e5 - 2) = e5 := by omega
      rw [he5_eq] at hcov5
      have hcomm5 : 9 * 13 * 5 ^ e5 = (9 * 5 ^ e5) * 13 ^ 1 := by ring
      rw [hcomm5] at hcov5
      have hres_5e_13 : ∀ r < 13, ∃ c ≤ 24, c % 13 = r ∧ IsDivSum (9 * 5 ^ e5) c := by
        intro r hr
        rcases res_45_mod_13 r hr with ⟨c, hc, hm, hd⟩
        have h45_dvd : 45 ∣ 9 * 5 ^ e5 := by
          rcases dvd_pow_self 5 (by omega : e5 ≠ 0) with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
        exact ⟨c, hc, hm, isDivSum_mono h45_dvd (by positivity) hd⟩
      have hP5_ge : 2717 ≤ sigma 1 ((9 * 5 ^ e5) * 13 ^ 1) - (9 * 5 ^ e5) * 13 ^ 1 := by
        have hdvd : 2925 ∣ (9 * 5 ^ e5) * 13 ^ 1 := by
          rcases pow_dvd_pow 5 he5_2 with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
        have h := propSum_ge_of_dvd hdvd (by positivity)
        rw [sigma_2925] at h; omega
      have hsig5_le : sigma 1 (9 * 5 ^ e5) ≤ 2 * (9 * 5 ^ e5) := by
        have hcop : Nat.Coprime 9 (5 ^ e5) := (by decide : Nat.Coprime 9 5).pow_right e5
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_9]
        have hlt := sigma_prime_pow_mul_sub_one_lt h5_pr e5; clear * - hlt; omega
      have hc5_13 : Nat.Coprime (9 * 5 ^ e5) 13 :=
        (by decide : Nat.Coprime 9 13).mul_left ((by decide : Nat.Coprime 5 13).pow_left e5)
      have hP5_big : sigma 1 (9 * 5 ^ e5) + 2 * 13 * 12 ≤ 13 * (sigma 1 ((9 * 5 ^ e5) * 13 ^ 1) - (9 * 5 ^ e5) * 13 ^ 1) := by
        have h45_ge : 4 * ((9 * 5 ^ e5) * 13 ^ 1) ≤ 5 * (sigma 1 ((9 * 5 ^ e5) * 13 ^ 1) - (9 * 5 ^ e5) * 13 ^ 1) :=
          nine_five_pow_mul_p45 he5_2 (by decide) (by decide) (by decide) hc5_13
        have h9_ge : 225 ≤ 9 * 5 ^ e5 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 5) he5_2; omega
        omega
      have hcov3 := propCov_mul_prime_dvd_iter (m := 9 * 5 ^ e5) (p := 13) (k0 := 1) (e := e3 - 1) (L := 12) (M := 24)
        hc5_13 (by positivity) (by decide) hcov5.1 hcov5.2 hres_5e_13 (by decide) (by omega) hP5_big
      have he3_eq : 1 + (e3 - 1) = e3 := by omega
      rw [he3_eq] at hcov3
      have hP3_ge : 2717 ≤ sigma 1 (9 * 5 ^ e5 * 13 ^ e3) - 9 * 5 ^ e5 * 13 ^ e3 := by
        have hdvd : 2925 ∣ 9 * 5 ^ e5 * 13 ^ e3 := by
          rcases pow_dvd_pow 5 he5_2 with ⟨k5, hk5⟩
          rcases dvd_pow_self 13 (by omega : e3 ≠ 0) with ⟨k3, hk3⟩
          exact ⟨k5 * k3, by rw [hk5, hk3]; ring⟩
        have h := propSum_ge_of_dvd hdvd (by positivity)
        rw [sigma_2925] at h; omega
      have hP45_3 : 4 * (9 * 5 ^ e5 * 13 ^ e3) ≤ 5 * (sigma 1 (9 * 5 ^ e5 * 13 ^ e3) - 9 * 5 ^ e5 * 13 ^ e3) :=
        nine_five_pow_mul_p45 he5_2 (by decide) (by decide) he3 hc5_13
      have hc34 : Nat.Coprime (9 * 5 ^ e5 * 13 ^ e3) p4 :=
        (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left
          ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_left e5)).mul_left ((cop_lt (by decide) hp4_pr.1 (by omega)).pow_left e3)
      have hcov4 := propCov_mul_coprime_pow hc34 (by positivity) hp4_pr.1 (by omega) he4
        hcov3.1 hcov3.2 (by decide) hP45_3 (by omega)
      have hP45_4 : 4 * (9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4) ≤ 5 * (sigma 1 (9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4) - 9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4) :=
        sigma_ratio_mono_coprime (hc34.pow_right e4) hP45_3
      have hB4_ge : 9400 ≤ 9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4 := by
        have h1 : 25 ≤ 5 ^ e5 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide) he5_2)
        have h2 : 13 ≤ 13 ^ e3 := Nat.le_self_pow (by omega) 13
        have h3 : 29 ≤ p4 ^ e4 := le_trans hp4_29 (Nat.le_self_pow (by omega) p4)
        have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h1) h2) h3
        clear * - h4; omega
      have hB8_even : sigma 1 (9 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0 := by
        refine hB8_even_of_sq_big ?_
        have h5_lo : 31 ≤ p5 := by omega
        have h6_lo : 37 ≤ p6 := prime_step_check (a := 31) hp6_pr.1 (by omega) (by decide)
        have h7_lo : 41 ≤ p7 := prime_step_check (a := 37) hp7_pr.1 (by omega) (by decide)
        have h8_lo : 43 ≤ p8 := prime_step_check (a := 41) hp8_pr.1 (by omega) (by decide)
        have h9_lo : 47 ≤ p9 := prime_step_check (a := 43) hp9_pr.1 (by omega) (by decide)
        have hprod : 13 * 29 * 31 * 37 * 41 * 43 ≤ 13 * p4 * p5 * p6 * p7 * p8 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 13 hp4_29) h5_lo) h6_lo) h7_lo) h8_lo
        have hsq := Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 25) (Nat.pow_le_pow_left hprod 2)) h9_lo
        exact le_trans (by decide) hsq
      have hpp := propCov_finish_five hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
        he5' he6 he7 he8 he9 h56 h67 h78 h89 (by omega) hB4_ge (by decide) (by decide)
        (hB4_cop hp5_pr.1 (by omega)) (hB4_cop hp6_pr.1 (by omega)) (hB4_cop hp7_pr.1 (by omega))
        (hB4_cop hp8_pr.1 (by omega)) (hB4_cop hp9_pr.1 (by omega))
        hcov4.1 hcov4.2 hP45_4 (hn_eq ▸ hn_lt) (hn_eq ▸ hn_ab) (hn_eq ▸ hdef) hB8_even (hn_eq ▸ (by omega : 12 ≤ E))
      exact hnot_pp (hn_eq.symm ▸ hpp)
  · -- ========================================================
    -- p3 = 17
    -- ========================================================
    subst hp3_17
    clear hH_f
    -- First: if p4 = 23 => closed by H_b!
    by_cases hp4_23 : p4 = 23
    · subst hp4_23
      exact hH_b [(3, 2), (5, e5), (17, e3), (23, e4)] [(p5, e5'), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
        ⟨by simp [h3_pr, h5_pr, he5, he3, he4, show Nat.Prime 17 by decide, show Nat.Prime 23 by decide],
         ⟨by omega, by omega, hp5_pr.1, hodd_of hp5_pr.2.2.2, he5',
          by omega, by omega, hp6_pr.1, hodd_of hp6_pr.2.2.2, he6,
          by omega, by omega, hp7_pr.1, hodd_of hp7_pr.2.2.2, he7,
          by omega, by omega, hp8_pr.1, hodd_of hp8_pr.2.2.2, he8,
          by omega, by omega, hp9_pr.1, hodd_of hp9_pr.2.2.2, he9, trivial⟩, rfl⟩
        ⟨hfull_pr, hfull_pair⟩ hn_lt_p hweird_p hdef_p
    by_cases he5_1 : e5 = 1
    · -- Branch 4: p3 = 17, e5 = 1 (6 | E ALWAYS!)
      have hE_mod6 : E % 6 = 0 := by
        have h3E : E % 3 = 0 := by
          refine hE_mod_of_dvd h3dvd ?_
          rw [hsig_n, he5_1, show sigma 1 (5 ^ 1) = 6 by decide]
          exact ⟨13 * 2 * sigma 1 (17 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
            sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9), by ring⟩
        have h2E : E % 2 = 0 := by
          have h2s : sigma 1 n % 2 = 0 := by
            rw [hsig_n, he5_1, show sigma 1 (5 ^ 1) = 6 by decide]
            have : 13 * 6 * sigma 1 (17 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
                sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) =
                2 * (13 * 3 * sigma 1 (17 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
                sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9)) := by ring
            rw [this, Nat.mul_mod_right]
          dsimp only [E]; clear * - h2s hab_n; omega
        omega
      by_cases hE44 : E < 44
      · have hss := cert_765.2.2 E hE44 hE_mod6
        have h765_dvd : 765 ∣ n := by
          rw [hn_eq, he5_1, pow_one]
          rcases dvd_pow_self 17 (by omega : e3 ≠ 0) with ⟨k, hk⟩
          exact ⟨k * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk]; ring⟩
        exact hnot_pp (pseudoperfect_of_isPropSum_excess hab_n (isPropSum_mono h765_dvd hn_ne hss))
      -- Abundancy upper bound: p4 < 67 (so 19 <= p4 <= 61)!
      have hp4_lt67 : p4 < 67 := by
        by_contra hge; push Not at hge
        have h5 : 71 ≤ p5 := prime_step_check (a := 67) hp5_pr.1 (by omega) (by decide)
        have h6 : 73 ≤ p6 := prime_step_check (a := 71) hp6_pr.1 (by omega) (by decide)
        have h7 : 79 ≤ p7 := prime_step_check (a := 73) hp7_pr.1 (by omega) (by decide)
        have h8 : 83 ≤ p8 := prime_step_check (a := 79) hp8_pr.1 (by omega) (by decide)
        have h9 : 89 ≤ p9 := prime_step_check (a := 83) hp9_pr.1 (by omega) (by decide)
        have hs17 : sigma 1 (17 ^ e3) * 16 < 17 * 17 ^ e3 := sigma_prime_pow_mul_sub_one_lt (by decide) e3
        have hab' : 2 * (120 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
            221 * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
            sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
          have h1 : 2 * (9 * 5 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * 16 <
              13 * 6 * (sigma 1 (17 ^ e3) * 16) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
            rw [hsig_n, hn_eq, he5_1, show sigma 1 (5 ^ 1) = 6 by decide, pow_one] at hab_n
            have := Nat.mul_lt_mul_of_pos_right hab_n (by decide : 0 < 16); linarith
          have h2 : 13 * 6 * (sigma 1 (17 ^ e3) * 16) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) <
              13 * 6 * (17 * 17 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
            have hpos : 0 < sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
                sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
              have : ∀ m, 0 < m → 0 < sigma 1 m := fun m hm => by have := sigma_eq_properSum_add_self m; omega
              exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
                (this _ (pow_pos hp4_pr.1.pos _)) (this _ (pow_pos hp5_pr.1.pos _)))
                (this _ (pow_pos hp6_pr.1.pos _))) (this _ (pow_pos hp7_pr.1.pos _)))
                (this _ (pow_pos hp8_pr.1.pos _))) (this _ (pow_pos hp9_pr.1.pos _))
            have := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hs17 (by decide : 0 < 13 * 6)) hpos
            linarith
          have h3 := lt_trans h1 h2
          have hl : (2 * (120 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) * (6 * 17 ^ e3) =
              2 * (9 * 5 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * 16 := by ring
          have hr : (221 * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
              sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9)) * (6 * 17 ^ e3) =
              13 * 6 * (17 * 17 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') *
              sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by ring
          rw [← hl, ← hr] at h3
          exact Nat.lt_of_mul_lt_mul_right h3
        exact abundancy_6_tail_bound hp4_pr.1 hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hge h5 h6 h7 h8 h9 hab' (by decide)
      have hp4_le61 : p4 ≤ 61 := by
        have hne63 : p4 ≠ 63 := fun h => by subst h; exact absurd hp4_pr.1 (by decide)
        have hne65 : p4 ≠ 65 := fun h => by subst h; exact absurd hp4_pr.1 (by decide)
        have := hp4_pr.2.2.2; omega
      have hcov765p4 := propCov_765_mul hp4_pr.1 (by omega) hp4_le61
      -- Lift by 17^(e3 - 1) using m = 45 * p4 (which has 45 | 45 * p4 => res_45_mod_17!)
      have hcomm17 : 765 * p4 = (45 * p4) * 17 ^ 1 := by ring
      rw [hcomm17] at hcov765p4
      have hc45p4_17 : Nat.Coprime (45 * p4) 17 :=
        (by decide : Nat.Coprime 45 17).mul_left (cop_lt (by decide) hp4_pr.1 (by omega)).symm
      have hres_17 : ∀ r < 17, ∃ c ≤ 28, c % 17 = r ∧ IsDivSum (45 * p4) c :=
        fun r hr => let ⟨c, hc, hm, hd⟩ := res_45_mod_17 r hr
        ⟨c, hc, hm, isDivSum_mono (dvd_mul_right 45 p4) (by omega) hd⟩
      have hP765p4 : sigma 1 ((45 * p4) * 17 ^ 1) - (45 * p4) * 17 ^ 1 = p4 * 639 + 1404 := by
        rw [← hcomm17]
        have hc : Nat.Coprime 765 p4 := by
          have h765 : (765 : ℕ) = 3 ^ 2 * 5 * 17 := by decide
          rw [h765]
          exact (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left
            (cop_lt h5_pr hp4_pr.1 (by omega))).mul_left (cop_lt (by decide) hp4_pr.1 (by omega))
        have h := propSum_mul_prime_dvd (k := 0) hc hp4_pr.1
        simpa [sigma_765] using h
      have hsig_45p4 : sigma 1 (45 * p4) = 78 * (p4 + 1) := by
        have hc : Nat.Coprime 45 p4 :=
          ((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left (cop_lt h5_pr hp4_pr.1 (by omega))
        rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_45,
            show p4 = p4 ^ 1 from (pow_one p4).symm, sigma_one_apply_prime_pow hp4_pr.1]
        simp [Finset.sum_range_succ]; omega
      have hcov17 := propCov_mul_prime_dvd_iter (m := 45 * p4) (p := 17) (k0 := 1) (e := e3 - 1) (L := 44) (M := 28)
        hc45p4_17 (by omega) (by decide) hcov765p4.1 hcov765p4.2 hres_17 (by decide)
        (by rw [hP765p4]; omega) (by rw [hP765p4, hsig_45p4]; omega)
      have he3_eq : 1 + (e3 - 1) = e3 := by omega
      rw [he3_eq] at hcov17
      -- Now lift by p4^(e4 - 1) using m = 45 * 17^e3 (note 765 | m, and 765 covers [44, 191] >= [44, 44 + p4 - 1]!)
      have hcomm4 : 45 * p4 * 17 ^ e3 = (45 * 17 ^ e3) * p4 ^ 1 := by ring
      rw [hcomm4] at hcov17
      have hc4517_p4 : Nat.Coprime (45 * 17 ^ e3) p4 :=
        (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left (cop_lt h5_pr hp4_pr.1 (by omega))).mul_left
          ((cop_lt (by decide) hp4_pr.1 (by omega)).pow_left e3)
      have hres_p4 : ∀ r < p4, ∃ c ≤ 44 + p4 - 1, c % p4 = r ∧ IsDivSum (45 * 17 ^ e3) c := by
        intro r hr
        set k := (r + p4 - 44 % p4) % p4
        set c := 44 + k
        have hk_lt : k < p4 := Nat.mod_lt _ hp4_pr.1.pos
        have hc_mod : c % p4 = r := by
          have h44m : 44 % p4 < p4 := Nat.mod_lt 44 hp4_pr.1.pos
          dsimp only [c, k]
          rw [Nat.add_mod, Nat.mod_mod]
          have : (44 % p4 + (r + p4 - 44 % p4)) % p4 = r := by
            have heq : 44 % p4 + (r + p4 - 44 % p4) = r + p4 := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
          simpa [Nat.add_mod_mod] using this
        have h765_dvd : 765 ∣ 45 * 17 ^ e3 := by
          rcases dvd_pow_self 17 (by omega : e3 ≠ 0) with ⟨j, hj⟩; exact ⟨j, by rw [hj]; ring⟩
        have hc_765 : IsDivSum 765 c :=
          isDivSum_of_isPropSum (cert_765.1 c (by omega) (by omega) (by omega) (by omega))
        exact ⟨c, by omega, hc_mod, isDivSum_mono h765_dvd (by positivity) hc_765⟩
      have hP17_ge : p4 * 639 + 1404 ≤ sigma 1 ((45 * 17 ^ e3) * p4 ^ 1) - (45 * 17 ^ e3) * p4 ^ 1 := by
        have hdvd : (45 * p4) * 17 ^ 1 ∣ (45 * 17 ^ e3) * p4 ^ 1 := by
          rcases dvd_pow_self 17 (by omega : e3 ≠ 0) with ⟨j, hj⟩; exact ⟨j, by rw [hj]; ring⟩
        have h := propSum_ge_of_dvd hdvd (by positivity)
        rw [hP765p4] at h; exact h
      have hP17_half : sigma 1 (45 * 17 ^ e3) + 2 * p4 * 44 ≤ p4 * (sigma 1 ((45 * 17 ^ e3) * p4 ^ 1) - (45 * 17 ^ e3) * p4 ^ 1) := by
        have hsig_le : sigma 1 (45 * 17 ^ e3) ≤ 2 * (45 * 17 ^ e3) := by
          have hc : Nat.Coprime 45 (17 ^ e3) := (by decide : Nat.Coprime 45 17).pow_right e3
          rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_45]
          have hlt := sigma_prime_pow_mul_sub_one_lt (by decide : Nat.Prime 17) e3; clear * - hlt; omega
        have hP_ge_45 : 4 * (45 * 17 ^ e3) ≤ 5 * (sigma 1 (45 * 17 ^ e3) - 45 * 17 ^ e3) := by
          have hc : Nat.Coprime 45 (17 ^ e3) := (by decide : Nat.Coprime 45 17).pow_right e3
          rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_45]
          have hs17 : 18 * 17 ^ (e3 - 1) ≤ sigma 1 (17 ^ e3) := by
            rw [sigma_one_apply_prime_pow (by decide)]
            have hsub : {e3 - 1, e3} ⊆ range (e3 + 1) := by
              intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> omega
            have hle := Finset.sum_le_sum_of_subset (f := fun k => 17 ^ k) hsub
            rw [Finset.sum_pair (by omega)] at hle
            have : 17 ^ e3 = 17 * 17 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, _root_.pow_succ']
            omega
          have hpow : 17 ^ e3 = 17 * 17 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, _root_.pow_succ']
          omega
        have hP_step := propSum_mul_prime_dvd (k := 0) hc4517_p4 hp4_pr.1
        simp only [zero_add, pow_zero, mul_one, pow_one] at hP_step
        rw [pow_one, hP_step]
        have h45_17_ge : 765 ≤ 45 * 17 ^ e3 := by
          have := Nat.le_self_pow (by omega : e3 ≠ 0) 17; omega
        have hp4_ge19 : 19 ≤ p4 := by omega
        have hP_ge612 : 612 ≤ sigma 1 (45 * 17 ^ e3) - 45 * 17 ^ e3 := by omega
        have h1 : 2 * p4 * 44 ≤ p4 * (p4 * (sigma 1 (45 * 17 ^ e3) - 45 * 17 ^ e3)) := by
          have h1a : 88 ≤ p4 * (sigma 1 (45 * 17 ^ e3) - 45 * 17 ^ e3) := by
            clear * - hP_ge612 hp4_ge19; nlinarith
          have h1b := Nat.mul_le_mul_left p4 h1a
          linarith
        have h2 : sigma 1 (45 * 17 ^ e3) ≤ p4 * sigma 1 (45 * 17 ^ e3) :=
          Nat.le_mul_of_pos_left _ (by omega)
        linarith
      have hcov4 := propCov_mul_prime_dvd_iter (m := 45 * 17 ^ e3) (p := p4) (k0 := 1) (e := e4 - 1)
        (L := 44) (M := 44 + p4 - 1) hc4517_p4 (by positivity) hp4_pr.1 hcov17.1 hcov17.2 hres_p4
        (by decide) (by omega) hP17_half
      have he4_eq : 1 + (e4 - 1) = e4 := by omega
      rw [he4_eq] at hcov4
      have hB4_eq : 9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4 = 45 * 17 ^ e3 * p4 ^ e4 := by rw [he5_1]; ring
      have hP45_4 : 4 * (9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4) ≤ 5 * (sigma 1 (9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4) - 9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4) := by
        rw [hB4_eq]
        have hP45_3 : 4 * (45 * 17 ^ e3) ≤ 5 * (sigma 1 (45 * 17 ^ e3) - 45 * 17 ^ e3) := by
          have hc : Nat.Coprime 45 (17 ^ e3) := (by decide : Nat.Coprime 45 17).pow_right e3
          rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_45]
          have hs17 : 18 * 17 ^ (e3 - 1) ≤ sigma 1 (17 ^ e3) := by
            rw [sigma_one_apply_prime_pow (by decide)]
            have hsub : {e3 - 1, e3} ⊆ range (e3 + 1) := by
              intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> omega
            have hle := Finset.sum_le_sum_of_subset (f := fun k => 17 ^ k) hsub
            rw [Finset.sum_pair (by omega)] at hle
            have : 17 ^ e3 = 17 * 17 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, _root_.pow_succ']
            omega
          have hpow : 17 ^ e3 = 17 * 17 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, _root_.pow_succ']
          omega
        exact sigma_ratio_mono_coprime (hc4517_p4.pow_right e4) hP45_3
      have hB4_ge : 9400 ≤ 9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4 := by
        rw [hB4_eq]
        have h1 : 17 ≤ 17 ^ e3 := Nat.le_self_pow (by omega) 17
        have h2 : 19 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 45 h1) h2
        clear * - h3; omega
      have hB8_even : sigma 1 (9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0 := by
        have hcop5 : Nat.Coprime (9 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) 5 := by
          rw [Nat.coprime_comm]
          exact ((((((by decide : Nat.Coprime 5 9).mul_right
            ((cop_lt h5_pr (by decide) (by decide)).pow_right e3)).mul_right
            ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_right e4)).mul_right
            ((cop_lt h5_pr hp5_pr.1 (by omega)).pow_right e5')).mul_right
            ((cop_lt h5_pr hp6_pr.1 (by omega)).pow_right e6)).mul_right
            ((cop_lt h5_pr hp7_pr.1 (by omega)).pow_right e7)).mul_right
            ((cop_lt h5_pr hp8_pr.1 (by omega)).pow_right e8)
        have heq : 9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
            (9 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) * 5 ^ 1 := by rw [he5_1]; ring
        rw [heq]; exact even_sigma_of_odd_exp_in_prod hcop5 h5_pr (by decide) (by decide)
      have hpp := propCov_finish_five hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
        he5' he6 he7 he8 he9 h56 h67 h78 h89 (by omega) hB4_ge (by decide) (by decide)
        (hB4_cop hp5_pr.1 (by omega)) (hB4_cop hp6_pr.1 (by omega)) (hB4_cop hp7_pr.1 (by omega))
        (hB4_cop hp8_pr.1 (by omega)) (hB4_cop hp9_pr.1 (by omega))
        (hB4_eq.symm ▸ hcov4.1) (hB4_eq.symm ▸ hcov4.2) hP45_4
        (hn_eq ▸ hn_lt) (hn_eq ▸ hn_ab) (hn_eq ▸ hdef) hB8_even (hn_eq ▸ (by omega : 44 ≤ E))
      exact hnot_pp (hn_eq.symm ▸ hpp)
    · -- Now p3 = 17, e5 >= 2, p4 ≠ 23!
      have he5_2 : 2 ≤ e5 := by omega
      -- If p4 = 29 => closed by H_c!
      by_cases hp4_29 : p4 = 29
      · subst hp4_29
        exact hH_c [(3, 2), (5, e5), (17, e3), (29, e4)] [(p5, e5'), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
          ⟨by simp [h3_pr, h5_pr, he5_2, he3, he4, show Nat.Prime 17 by decide, show Nat.Prime 29 by decide],
           ⟨by omega, by omega, hp5_pr.1, hodd_of hp5_pr.2.2.2, he5',
            by omega, by omega, hp6_pr.1, hodd_of hp6_pr.2.2.2, he6,
            by omega, by omega, hp7_pr.1, hodd_of hp7_pr.2.2.2, he7,
            by omega, by omega, hp8_pr.1, hodd_of hp8_pr.2.2.2, he8,
            by omega, by omega, hp9_pr.1, hodd_of hp9_pr.2.2.2, he9, trivial⟩, rfl⟩
          ⟨hfull_pr, hfull_pair⟩ hn_lt_p hweird_p hdef_p
      -- Abundancy upper bound: p4 < 137!
      have hp4_lt137 : p4 < 137 := by
        by_contra hge; push Not at hge
        have h5 : 139 ≤ p5 := prime_step_check (a := 137) hp5_pr.1 (by omega) (by decide)
        have h6 : 149 ≤ p6 := prime_step_check (a := 139) hp6_pr.1 (by omega) (by decide)
        have h7 : 151 ≤ p7 := prime_step_check (a := 149) hp7_pr.1 (by omega) (by decide)
        have h8 : 157 ≤ p8 := prime_step_check (a := 151) hp8_pr.1 (by omega) (by decide)
        have h9 : 163 ≤ p9 := prime_step_check (a := 157) hp9_pr.1 (by omega) (by decide)
        have hs5 : sigma 1 (5 ^ e5) * 4 < 5 * 5 ^ e5 := sigma_prime_pow_mul_sub_one_lt h5_pr e5
        have hs17 : sigma 1 (17 ^ e3) * 16 < 17 * 17 ^ e3 := sigma_prime_pow_mul_sub_one_lt (by decide) e3
        have hab' : 2 * (576 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
            1105 * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
            sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
          have h12 := Nat.mul_lt_mul_of_lt_of_lt hs5 hs17
          have hpos : 0 < sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
              sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
            have : ∀ m, 0 < m → 0 < sigma 1 m := fun m hm => by have := sigma_eq_properSum_add_self m; omega
            exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
              (this _ (pow_pos hp4_pr.1.pos _)) (this _ (pow_pos hp5_pr.1.pos _)))
              (this _ (pow_pos hp6_pr.1.pos _))) (this _ (pow_pos hp7_pr.1.pos _)))
              (this _ (pow_pos hp8_pr.1.pos _))) (this _ (pow_pos hp9_pr.1.pos _))
          have hA : 2 * n * 64 < sigma 1 n * 64 := Nat.mul_lt_mul_of_pos_right hab_n (by decide)
          have hB : sigma 1 n * 64 < (1105 * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5') * sigma 1 (p6 ^ e6) *
              sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9)) * (5 ^ e5 * 17 ^ e3) := by
            rw [hsig_n]
            have := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h12 (by decide : 0 < 13)) hpos
            linarith
          have h3 := lt_trans hA hB
          have hl : (2 * (576 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) * (5 ^ e5 * 17 ^ e3) =
              2 * n * 64 := by rw [hn_eq]; ring
          rw [← hl] at h3
          exact Nat.lt_of_mul_lt_mul_right h3
        exact abundancy_6_tail_bound hp4_pr.1 hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hge h5 h6 h7 h8 h9 hab' (by decide)
      -- Common helper for p3 = 17, e5 >= 2: PropCov (9 * 5^e5 * 17^e3 * p4^e4) 12!
      have hcov4_17 : PropCov (9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4) 12 ∧
          NoConsecMiss (9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4) ∧
          4 * (9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4) ≤ 5 * (sigma 1 (9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4) - 9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4) := by
        have hres_153_5 : ∀ r < 5, ∃ c ≤ 12, c % 5 = r ∧ IsDivSum (9 * 17) c :=
          fun r hr => let ⟨c, hc, hm, hd⟩ := res_9_mod_5 r hr
          ⟨c, hc, hm, isDivSum_mono (dvd_mul_right 9 17) (by decide) hd⟩
        have hcov5 := propCov_mul_prime_dvd_iter (m := 9 * 17) (p := 5) (k0 := 2) (e := e5 - 2) (L := 12) (M := 12)
          (by decide) (by decide) h5_pr (by simpa using cert_3825_mod3.1) (by simpa using cert_3825_mod3.2.1)
          hres_153_5 (by decide) (by rw [show 9 * 17 * 5 ^ 2 = 3825 by decide, sigma_3825]; omega)
          (by rw [show 9 * 17 * 5 ^ 2 = 3825 by decide, sigma_3825, show sigma 1 (9 * 17) = 234 by decide]; omega)
        have he5_eq : 2 + (e5 - 2) = e5 := by omega
        rw [he5_eq] at hcov5
        have hcomm5 : 9 * 17 * 5 ^ e5 = (9 * 5 ^ e5) * 17 ^ 1 := by ring
        rw [hcomm5] at hcov5
        have hres_5e_17 : ∀ r < 17, ∃ c ≤ 28, c % 17 = r ∧ IsDivSum (9 * 5 ^ e5) c := by
          intro r hr
          rcases res_45_mod_17 r hr with ⟨c, hc, hm, hd⟩
          have h45_dvd : 45 ∣ 9 * 5 ^ e5 := by
            rcases dvd_pow_self 5 (by omega : e5 ≠ 0) with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
          exact ⟨c, hc, hm, isDivSum_mono h45_dvd (by positivity) hd⟩
        have hP5_ge : 3429 ≤ sigma 1 ((9 * 5 ^ e5) * 17 ^ 1) - (9 * 5 ^ e5) * 17 ^ 1 := by
          have hdvd : 3825 ∣ (9 * 5 ^ e5) * 17 ^ 1 := by
            rcases pow_dvd_pow 5 he5_2 with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
          have h := propSum_ge_of_dvd hdvd (by positivity)
          rw [sigma_3825] at h; omega
        have hsig5_le : sigma 1 (9 * 5 ^ e5) ≤ 2 * (9 * 5 ^ e5) := by
          have hcop : Nat.Coprime 9 (5 ^ e5) := (by decide : Nat.Coprime 9 5).pow_right e5
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_9]
          have hlt := sigma_prime_pow_mul_sub_one_lt h5_pr e5; clear * - hlt; omega
        have hc5_17 : Nat.Coprime (9 * 5 ^ e5) 17 :=
          (by decide : Nat.Coprime 9 17).mul_left ((by decide : Nat.Coprime 5 17).pow_left e5)
        have hP5_big : sigma 1 (9 * 5 ^ e5) + 2 * 17 * 12 ≤ 17 * (sigma 1 ((9 * 5 ^ e5) * 17 ^ 1) - (9 * 5 ^ e5) * 17 ^ 1) := by
          have h45_ge : 4 * ((9 * 5 ^ e5) * 17 ^ 1) ≤ 5 * (sigma 1 ((9 * 5 ^ e5) * 17 ^ 1) - (9 * 5 ^ e5) * 17 ^ 1) :=
            nine_five_pow_mul_p45 he5_2 (by decide) (by decide) (by decide) hc5_17
          have h9_ge : 225 ≤ 9 * 5 ^ e5 := by
            have := Nat.pow_le_pow_right (by decide : 0 < 5) he5_2; omega
          omega
        have hcov3 := propCov_mul_prime_dvd_iter (m := 9 * 5 ^ e5) (p := 17) (k0 := 1) (e := e3 - 1) (L := 12) (M := 28)
          hc5_17 (by positivity) (by decide) hcov5.1 hcov5.2 hres_5e_17 (by decide) (by omega) hP5_big
        have he3_eq : 1 + (e3 - 1) = e3 := by omega
        rw [he3_eq] at hcov3
        have hP3_ge : 3429 ≤ sigma 1 (9 * 5 ^ e5 * 17 ^ e3) - 9 * 5 ^ e5 * 17 ^ e3 := by
          have hdvd : 3825 ∣ 9 * 5 ^ e5 * 17 ^ e3 := by
            rcases pow_dvd_pow 5 he5_2 with ⟨k5, hk5⟩
            rcases dvd_pow_self 17 (by omega : e3 ≠ 0) with ⟨k3, hk3⟩
            exact ⟨k5 * k3, by rw [hk5, hk3]; ring⟩
          have h := propSum_ge_of_dvd hdvd (by positivity)
          rw [sigma_3825] at h; omega
        have hP45_3 : 4 * (9 * 5 ^ e5 * 17 ^ e3) ≤ 5 * (sigma 1 (9 * 5 ^ e5 * 17 ^ e3) - 9 * 5 ^ e5 * 17 ^ e3) :=
          nine_five_pow_mul_p45 he5_2 (by decide) (by decide) he3 hc5_17
        have hc34 : Nat.Coprime (9 * 5 ^ e5 * 17 ^ e3) p4 :=
          (((cop_lt h3_pr hp4_pr.1 (by omega)).pow_left 2).mul_left
            ((cop_lt h5_pr hp4_pr.1 (by omega)).pow_left e5)).mul_left ((cop_lt (by decide) hp4_pr.1 (by omega)).pow_left e3)
        have hcov4 := propCov_mul_coprime_pow hc34 (by positivity) hp4_pr.1 (by omega) he4
          hcov3.1 hcov3.2 (by decide) hP45_3 (by omega)
        exact ⟨hcov4.1, hcov4.2, sigma_ratio_mono_coprime (hc34.pow_right e4) hP45_3⟩
      have hB4_ge_17 : 9400 ≤ 9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4 := by
        have h1 : 25 ≤ 5 ^ e5 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide) he5_2)
        have h2 : 17 ≤ 17 ^ e3 := Nat.le_self_pow (by omega) 17
        have h3 : 19 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h1) h2) h3
        clear * - h4; omega
      have h3825_dvd : 3825 ∣ n := by
        rw [hn_eq]
        rcases pow_dvd_pow 5 he5_2 with ⟨k5, hk5⟩
        rcases dvd_pow_self 17 (by omega : e3 ≠ 0) with ⟨k3, hk3⟩
        exact ⟨k5 * k3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk5, hk3]; ring⟩
      -- Split on p4 = 19, p4 = 31, or p4 >= 37!
      by_cases hp4_19 : p4 = 19
      · -- Branch 5: p3 = 17, e5 >= 2, p4 = 19
        clear hH_b hH_c hH_d hH_e hfull_pr hfull_pair hn_lt_p hweird_p hdef_p
        subst hp4_19
        -- At least one of e5, e3, e4 is odd (else 9*25*17^2*19^2 is already abundant!)
        have hone_odd : e5 % 2 = 1 ∨ e3 % 2 = 1 ∨ e4 % 2 = 1 := by
          by_contra hall_ev
          have he5_ev : 2 ≤ e5 := he5_2
          have he3_2 : 2 ≤ e3 := by omega
          have he4_2 : 2 ≤ e4 := by omega
          have hdvd : 9 * 25 * 289 * 361 ∣ n := by
            rw [hn_eq]
            rcases pow_dvd_pow 5 he5_ev with ⟨k5, hk5⟩
            rcases pow_dvd_pow 17 he3_2 with ⟨k3, hk3⟩
            rcases pow_dvd_pow 19 he4_2 with ⟨k4, hk4⟩
            exact ⟨k5 * k3 * k4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by rw [hk5, hk3, hk4]; ring⟩
          have hlt_n : 9 * 25 * 289 * 361 < n := by
            rcases hdvd with ⟨k, hk⟩
            have hcop : Nat.Coprime (9 * 25 * 289 * 361) p5 := by
              have hval : (9 * 25 * 289 * 361 : ℕ) = 3 ^ 2 * 5 ^ 2 * 17 ^ 2 * 19 ^ 2 := by decide
              rw [hval]
              exact ((((cop_lt h3_pr hp5_pr.1 (by omega)).pow_left 2).mul_left
                ((cop_lt h5_pr hp5_pr.1 (by omega)).pow_left 2)).mul_left
                ((cop_lt (by decide) hp5_pr.1 (by omega)).pow_left 2)).mul_left
                ((cop_lt (by decide) hp5_pr.1 (by omega)).pow_left 2)
            have h5k : p5 ∣ k := hcop.symm.dvd_of_dvd_mul_left (hk ▸ hp5_pr.2.1)
            have hk_gt : 1 < k := by
              have := Nat.le_of_dvd (by
                by_contra h0; push Not at h0; have : k = 0 := by omega
                rw [this, mul_zero] at hk; exact hn_ne hk) h5k
              omega
            rw [hk]; exact lt_mul_of_one_lt_right (by decide) hk_gt
          have hsig_ab : 2 * (9 * 25 * 289 * 361) < sigma 1 (9 * 25 * 289 * 361) := by
            have hval : 9 * 25 * 289 * 361 = 3 ^ 2 * 5 ^ 2 * 17 ^ 2 * 19 ^ 2 := by decide
            rw [hval,
                isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 17 ^ 2) (19 ^ 2)),
                isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2 * 5 ^ 2) (17 ^ 2)),
                isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (5 ^ 2))]
            have s3 : sigma 1 (3 ^ 2) = 13 := by decide
            have s5 : sigma 1 (5 ^ 2) = 31 := by decide
            have s17 : sigma 1 (17 ^ 2) = 307 := by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]; decide
            have s19 : sigma 1 (19 ^ 2) = 381 := by rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 19)]; decide
            rw [s3, s5, s17, s19]; omega
          exact abund_of_dvd_sigma hdvd hlt_n hdef hsig_ab
        by_cases hE12 : E < 12
        · rcases hone_odd with h5o | h3o | h4o
          · have h3E : E % 3 = 0 := hE_mod_of_dvd h3dvd (by
              rw [hsig_n]
              have h6 := dvd_sigma_prime_pow_of_odd_exp h5_pr h5o
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right (dvd_trans (by decide : 3 ∣ 6) h6) 13) _) _) _) _) _) _) _)
            exact hnot_pp (pseudoperfect_of_isPropSum_excess hab_n (isPropSum_mono h3825_dvd hn_ne (cert_3825_mod3.2.2 E hE12 h3E)))
          · have h3E : E % 3 = 0 := hE_mod_of_dvd h3dvd (by
              rw [hsig_n]
              have h18 := dvd_sigma_prime_pow_of_odd_exp (by decide : Nat.Prime 17) h3o
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right (dvd_trans (by decide : 3 ∣ 18) h18) _) _) _) _) _) _) _)
            exact hnot_pp (pseudoperfect_of_isPropSum_excess hab_n (isPropSum_mono h3825_dvd hn_ne (cert_3825_mod3.2.2 E hE12 h3E)))
          · have h5E : E % 5 = 0 := hE_mod_of_dvd h5dvd (by
              rw [hsig_n]
              have h20 := dvd_sigma_prime_pow_of_odd_exp (by decide : Nat.Prime 19) h4o
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (by decide : 5 ∣ 20) h20) _) _) _) _) _) _)
            exact hnot_pp (pseudoperfect_of_isPropSum_excess hab_n (isPropSum_mono h3825_dvd hn_ne (cert_3825_mod5.2.2 E hE12 h5E)))
        · have hB8_even : sigma 1 (9 * 5 ^ e5 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0 := by
            rcases hone_odd with h5o | h3o | h4o
            · have hcop5 : Nat.Coprime (9 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) 5 := by
                rw [Nat.coprime_comm]
                exact ((((((by decide : Nat.Coprime 5 9).mul_right ((by decide : Nat.Coprime 5 17).pow_right e3)).mul_right
                  ((by decide : Nat.Coprime 5 19).pow_right e4)).mul_right
                  ((cop_lt h5_pr hp5_pr.1 (by omega)).pow_right e5')).mul_right
                  ((cop_lt h5_pr hp6_pr.1 (by omega)).pow_right e6)).mul_right
                  ((cop_lt h5_pr hp7_pr.1 (by omega)).pow_right e7)).mul_right
                  ((cop_lt h5_pr hp8_pr.1 (by omega)).pow_right e8)
              have heq : 9 * 5 ^ e5 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
                  (9 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) * 5 ^ e5 := by ring
              rw [heq]; exact even_sigma_of_odd_exp_in_prod hcop5 h5_pr (by decide) h5o
            · have hcop17 : Nat.Coprime (9 * 5 ^ e5 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) 17 := by
                rw [Nat.coprime_comm]
                exact ((((((by decide : Nat.Coprime 17 9).mul_right ((by decide : Nat.Coprime 17 5).pow_right e5)).mul_right
                  ((by decide : Nat.Coprime 17 19).pow_right e4)).mul_right
                  ((cop_lt (by decide) hp5_pr.1 (by omega)).pow_right e5')).mul_right
                  ((cop_lt (by decide) hp6_pr.1 (by omega)).pow_right e6)).mul_right
                  ((cop_lt (by decide) hp7_pr.1 (by omega)).pow_right e7)).mul_right
                  ((cop_lt (by decide) hp8_pr.1 (by omega)).pow_right e8)
              have heq : 9 * 5 ^ e5 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
                  (9 * 5 ^ e5 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) * 17 ^ e3 := by ring
              rw [heq]; exact even_sigma_of_odd_exp_in_prod hcop17 (by decide) (by decide) h3o
            · have hcop19 : Nat.Coprime (9 * 5 ^ e5 * 17 ^ e3 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) 19 := by
                rw [Nat.coprime_comm]
                exact ((((((by decide : Nat.Coprime 19 9).mul_right ((by decide : Nat.Coprime 19 5).pow_right e5)).mul_right
                  ((by decide : Nat.Coprime 19 17).pow_right e3)).mul_right
                  ((cop_lt (by decide) hp5_pr.1 (by omega)).pow_right e5')).mul_right
                  ((cop_lt (by decide) hp6_pr.1 (by omega)).pow_right e6)).mul_right
                  ((cop_lt (by decide) hp7_pr.1 (by omega)).pow_right e7)).mul_right
                  ((cop_lt (by decide) hp8_pr.1 (by omega)).pow_right e8)
              have heq : 9 * 5 ^ e5 * 17 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
                  (9 * 5 ^ e5 * 17 ^ e3 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) * 19 ^ e4 := by ring
              rw [heq]; exact even_sigma_of_odd_exp_in_prod hcop19 (by decide) (by decide) h4o
          have hpp := propCov_finish_five hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
            he5' he6 he7 he8 he9 h56 h67 h78 h89 (by omega) hB4_ge_17 (by decide) (by decide)
            (hB4_cop hp5_pr.1 (by omega)) (hB4_cop hp6_pr.1 (by omega)) (hB4_cop hp7_pr.1 (by omega))
            (hB4_cop hp8_pr.1 (by omega)) (hB4_cop hp9_pr.1 (by omega))
            hcov4_17.1 hcov4_17.2.1 hcov4_17.2.2
            (hn_eq ▸ hn_lt) (hn_eq ▸ hn_ab) (hn_eq ▸ hdef) hB8_even (hn_eq ▸ (by omega : 12 ≤ E))
          exact hnot_pp (hn_eq.symm ▸ hpp)
      by_cases hp4_31 : p4 = 31
      · -- Branch 6: p3 = 17, e5 >= 2, p4 = 31!
        clear hH_b hH_c hH_d hH_e hfull_pr hfull_pair hn_lt_p hweird_p hdef_p
        subst hp4_31
        have hB8_even : sigma 1 (9 * 5 ^ e5 * 17 ^ e3 * 31 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0 := by
          refine hB8_even_of_sq_big ?_
          have h5_lo : 37 ≤ p5 := prime_step_check (a := 31) hp5_pr.1 (by omega) (by decide)
          have h6_lo : 41 ≤ p6 := prime_step_check (a := 37) hp6_pr.1 (by omega) (by decide)
          have h7_lo : 43 ≤ p7 := prime_step_check (a := 41) hp7_pr.1 (by omega) (by decide)
          have h8_lo : 47 ≤ p8 := prime_step_check (a := 43) hp8_pr.1 (by omega) (by decide)
          have h9_lo : 53 ≤ p9 := prime_step_check (a := 47) hp9_pr.1 (by omega) (by decide)
          have hprod : 17 * 31 * 37 * 41 * 43 * 47 ≤ 17 * 31 * p5 * p6 * p7 * p8 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (17 * 31) h5_lo) h6_lo) h7_lo) h8_lo
          have hsq := Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 25) (Nat.pow_le_pow_left hprod 2)) h9_lo
          exact le_trans (by decide) hsq
        by_cases hE12 : E < 12
        · -- E is even (from hB8_even) => if E != 2, covered by 3825!
          have hE_even : E % 2 = 0 := by
            have hc9 : Nat.Coprime (9 * 5 ^ e5 * 17 ^ e3 * 31 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) (p9 ^ e9) :=
              Nat.Coprime.pow_right e9 (((((((((cop_lt h3_pr hp9_pr.1 (by omega)).pow_left 2).mul_left
                ((cop_lt h5_pr hp9_pr.1 (by omega)).pow_left e5)).mul_left
                ((cop_lt (by decide) hp9_pr.1 (by omega)).pow_left e3)).mul_left
                ((cop_lt (by decide) hp9_pr.1 (by omega)).pow_left e4)).mul_left
                ((cop_lt hp5_pr.1 hp9_pr.1 (by omega)).pow_left e5')).mul_left
                ((cop_lt hp6_pr.1 hp9_pr.1 (by omega)).pow_left e6)).mul_left
                ((cop_lt hp7_pr.1 hp9_pr.1 (by omega)).pow_left e7)).mul_left
                ((cop_lt hp8_pr.1 hp9_pr.1 (by omega)).pow_left e8))
            have hs_ev : sigma 1 n % 2 = 0 := by
              rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hc9, Nat.mul_mod, hB8_even]; simp
            dsimp only [E]; clear * - hs_ev hab_n; omega
          by_cases hE2 : E = 2
          · -- Residual B: E = 2 => 3, 5, 17, 31 cannot divide sigma 1 n!
            have hnot3 : ¬ (3 ∣ sigma 1 n) := fun hd => by have := hE_mod_of_dvd h3dvd hd; omega
            have hnot5 : ¬ (5 ∣ sigma 1 n) := fun hd => by have := hE_mod_of_dvd h5dvd hd; omega
            have hnot17 : ¬ (17 ∣ sigma 1 n) := fun hd => by have := hE_mod_of_dvd hp3_pr.2.1 hd; omega
            have hnot31 : ¬ (31 ∣ sigma 1 n) := fun hd => by have := hE_mod_of_dvd hp4_pr.2.1 hd; omega
            have hno_div : ∀ {a : ℕ}, a ∣ sigma 1 n →
                a % 3 ≠ 0 ∧ a % 5 ≠ 0 ∧ a % 17 ≠ 0 ∧ a % 31 ≠ 0 := by
              intro a ha
              exact ⟨fun h => hnot3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) ha),
                     fun h => hnot5 (dvd_trans (Nat.dvd_of_mod_eq_zero h) ha),
                     fun h => hnot17 (dvd_trans (Nat.dvd_of_mod_eq_zero h) ha),
                     fun h => hnot31 (dvd_trans (Nat.dvd_of_mod_eq_zero h) ha)⟩
            have he5_even : e5 % 2 = 0 := by
              by_contra hodd
              have h6 := dvd_sigma_prime_pow_of_odd_exp h5_pr (Nat.mod_two_ne_zero.mp hodd)
              exact hnot3 (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right (dvd_trans (by decide : 3 ∣ 6) h6) 13) _) _) _) _) _) _) _)
            have he5_4 : 4 ≤ e5 := by
              by_contra hlt; push Not at hlt
              have he5_eq2 : e5 = 2 := by clear * - he5_2 he5_even hlt; omega
              exact hnot31 (by
                rw [hsig_n, he5_eq2, show sigma 1 (5 ^ 2) = 31 by decide]
                exact ⟨13 * sigma 1 (17 ^ e3) * sigma 1 (31 ^ e4) * sigma 1 (p5 ^ e5') *
                  sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9), by ring⟩)
            have he3_even : e3 % 2 = 0 := by
              by_contra hodd
              have h18 := dvd_sigma_prime_pow_of_odd_exp (by decide : Nat.Prime 17) (Nat.mod_two_ne_zero.mp hodd)
              exact hnot3 (by rw [hsig_n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right (dvd_trans (by decide : 3 ∣ 18) h18) _) _) _) _) _) _) _)
            have he3_2 : 2 ≤ e3 := by clear * - he3 he3_even; omega
            set tail5 : List (ℕ × ℕ) := [(p5, e5'), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
            have hsig_eq_B : sigma 1 n =
                13 * sigma 1 (5 ^ e5) * sigma 1 (17 ^ e3) * sigma 1 (31 ^ e4) *
                (tail5.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
              rw [hsig_n]; simp only [tail5, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
            have hn_eq_B : n =
                9 * 5 ^ e5 * 17 ^ e3 * 31 ^ e4 * (tail5.map fun x => x.1 ^ x.2).prod := by
              rw [hn_eq]; simp only [tail5, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
            have h5_mod : sigma 1 (5 ^ e5) % 3 ≠ 0 ∧ sigma 1 (5 ^ e5) % 17 ≠ 0 ∧ sigma 1 (5 ^ e5) % 31 ≠ 0 :=
              let m := hno_div (by rw [hsig_eq_B]; exact ⟨13 * sigma 1 (17 ^ e3) * sigma 1 (31 ^ e4) * (tail5.map fun x => sigma 1 (x.1 ^ x.2)).prod, by ring⟩)
              ⟨m.1, m.2.2.1, m.2.2.2⟩
            have h17_mod : sigma 1 (17 ^ e3) % 3 ≠ 0 ∧ sigma 1 (17 ^ e3) % 5 ≠ 0 ∧ sigma 1 (17 ^ e3) % 31 ≠ 0 :=
              let m := hno_div (by rw [hsig_eq_B]; exact ⟨13 * sigma 1 (5 ^ e5) * sigma 1 (31 ^ e4) * (tail5.map fun x => sigma 1 (x.1 ^ x.2)).prod, by ring⟩)
              ⟨m.1, m.2.1, m.2.2.2⟩
            have h31_mod : sigma 1 (31 ^ e4) % 3 ≠ 0 ∧ sigma 1 (31 ^ e4) % 5 ≠ 0 ∧ sigma 1 (31 ^ e4) % 17 ≠ 0 :=
              let m := hno_div (by rw [hsig_eq_B]; exact ⟨13 * sigma 1 (5 ^ e5) * sigma 1 (17 ^ e3) * (tail5.map fun x => sigma 1 (x.1 ^ x.2)).prod, by ring⟩)
              ⟨m.1, m.2.1, m.2.2.1⟩
            have htail_mod : ∀ x ∈ tail5, sigma 1 (x.1 ^ x.2) % 3 ≠ 0 ∧ sigma 1 (x.1 ^ x.2) % 5 ≠ 0 ∧
                sigma 1 (x.1 ^ x.2) % 17 ≠ 0 ∧ sigma 1 (x.1 ^ x.2) % 31 ≠ 0 := by
              intro x hx
              have hdvd_s : sigma 1 (x.1 ^ x.2) ∣ sigma 1 n := by
                rw [hsig_eq_B]; exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem hx)) _
              exact hno_div hdvd_s
            have htail_pr : ∀ x ∈ tail5, x.1.Prime ∧ 1 ≤ x.2 := by
              intro x hx; simp only [tail5, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl
              · exact ⟨hp5_pr.1, he5'⟩
              · exact ⟨hp6_pr.1, he6⟩
              · exact ⟨hp7_pr.1, he7⟩
              · exact ⟨hp8_pr.1, he8⟩
              · exact ⟨hp9_pr.1, he9⟩
            have htail_pair : tail5.Pairwise (fun x y => x.1 < y.1) := by
              simp [tail5]; omega
            have hpref_B : ∀ P_pref : List (ℕ × ℕ), P_pref <+: tail5 → P_pref ≠ tail5 →
                13 * sigma 1 (5 ^ e5) * sigma 1 (17 ^ e3) * sigma 1 (31 ^ e4) * (P_pref.map fun x => sigma 1 (x.1 ^ x.2)).prod <
                2 * (9 * 5 ^ e5 * 17 ^ e3 * 31 ^ e4 * (P_pref.map fun x => x.1 ^ x.2).prod) := by
              intro P_pref hP hne
              rcases hP with ⟨suf, hsuf⟩
              have hsuf_ne : suf ≠ [] := fun h => hne (by simpa [h] using hsuf)
              have hdvd_n : 9 * 5 ^ e5 * 17 ^ e3 * 31 ^ e4 * (P_pref.map fun x => x.1 ^ x.2).prod ∣ n := by
                rw [hn_eq_B, ← hsuf, List.map_append, List.prod_append]
                exact ⟨(suf.map fun x => x.1 ^ x.2).prod, by ring⟩
              have hsuf_gt : 1 < (suf.map fun x => x.1 ^ x.2).prod := by
                rcases suf with _ | ⟨a, rest⟩
                · exact absurd rfl hsuf_ne
                · have ha_mem : a ∈ tail5 := by rw [← hsuf]; simp
                  have ha_pr := htail_pr a ha_mem
                  have ha_gt : 1 < a.1 ^ a.2 := one_lt_pow₀ ha_pr.1.one_lt (by omega)
                  have hrest_pos : 1 ≤ (rest.map fun x => x.1 ^ x.2).prod := by
                    refine list_one_le_prod fun y hy => ?_
                    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
                    have hz_mem : z ∈ tail5 := by rw [← hsuf]; simp [hz]
                    exact Nat.one_le_pow _ _ (htail_pr z hz_mem).1.pos
                  rw [List.map_cons, List.prod_cons]
                  exact lt_of_lt_of_le ha_gt (Nat.le_mul_of_pos_right _ hrest_pos)
              have hP_pos : 0 < (P_pref.map fun x => x.1 ^ x.2).prod := by
                refine list_one_le_prod fun y hy => ?_
                rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
                exact Nat.one_le_pow _ _ (htail_pr z (by rw [← hsuf]; simp [hz])).1.pos
              have hlt_n : 9 * 5 ^ e5 * 17 ^ e3 * 31 ^ e4 * (P_pref.map fun x => x.1 ^ x.2).prod < n := by
                rw [hn_eq_B, ← hsuf, List.map_append, List.prod_append]
                rw [← mul_assoc (9 * 5 ^ e5 * 17 ^ e3 * 31 ^ e4)]
                have hbase_pos : 0 < 9 * 5 ^ e5 * 17 ^ e3 * 31 ^ e4 :=
                  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e5))
                    (pow_pos (by decide) e3)) (pow_pos (by decide) e4)
                exact lt_mul_of_one_lt_right (Nat.mul_pos hbase_pos hP_pos) hsuf_gt
              have hsig_pref : sigma 1 (9 * 5 ^ e5 * 17 ^ e3 * 31 ^ e4 * (P_pref.map fun x => x.1 ^ x.2).prod) =
                  13 * sigma 1 (5 ^ e5) * sigma 1 (17 ^ e3) * sigma 1 (31 ^ e4) * (P_pref.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
                have hP_sub : ∀ x ∈ P_pref, x ∈ tail5 := fun x hx => by rw [← hsuf]; simp [hx]
                have hP_pair : P_pref.Pairwise (fun x y => x.1 < y.1) := by
                  rw [← hsuf] at htail_pair; exact (List.pairwise_append.mp htail_pair).1
                have hsig_list : ∀ (L0 : List (ℕ × ℕ)),
                    (∀ x ∈ L0, x.1.Prime) → L0.Pairwise (fun x y => x.1 < y.1) →
                    sigma 1 (L0.map fun x => x.1 ^ x.2).prod = (L0.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
                  intro L0
                  induction L0 with
                  | nil => intro _ _; simp
                  | cons a rs ihr =>
                    intro hpr0 hpw0
                    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
                    have hcop_a : Nat.Coprime (a.1 ^ a.2) (rs.map fun x => x.1 ^ x.2).prod := by
                      refine coprime_list_prod_right fun y hy => ?_
                      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
                      exact (cop_lt (hpr0 a (by simp)) (hpr0 z (by simp [hz]))
                        ((List.pairwise_cons.mp hpw0).1 z hz)).pow _ _
                    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_a,
                        ihr (fun z hz => hpr0 z (by simp [hz])) (List.pairwise_cons.mp hpw0).2]
                have hcop_base : Nat.Coprime (9 * 5 ^ e5 * 17 ^ e3 * 31 ^ e4) (P_pref.map fun x => x.1 ^ x.2).prod := by
                  refine coprime_list_prod_right fun y hy => ?_
                  rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
                  have hz_m := hP_sub z hz
                  have hz_pr := (htail_pr z hz_m).1
                  have hz_gt : 31 < z.1 := by
                    simp only [tail5, List.mem_cons, List.not_mem_nil, or_false] at hz_m
                    rcases hz_m with rfl | rfl | rfl | rfl | rfl <;> omega
                  exact (hB4_cop hz_pr hz_gt).pow_right z.2
                have hc4 : Nat.Coprime (9 * 5 ^ e5 * 17 ^ e3) (31 ^ e4) :=
                  (((by decide : Nat.Coprime 9 31).mul_left ((by decide : Nat.Coprime 5 31).pow_left e5)).mul_left
                    ((by decide : Nat.Coprime 17 31).pow_left e3)).pow_right e4
                have hc3 : Nat.Coprime (9 * 5 ^ e5) (17 ^ e3) :=
                  ((by decide : Nat.Coprime 9 17).mul_left ((by decide : Nat.Coprime 5 17).pow_left e5)).pow_right e3
                have hc5 : Nat.Coprime 9 (5 ^ e5) := (by decide : Nat.Coprime 9 5).pow_right e5
                rw [isMultiplicative_sigma.map_mul_of_coprime hcop_base,
                    isMultiplicative_sigma.map_mul_of_coprime hc4,
                    isMultiplicative_sigma.map_mul_of_coprime hc3,
                    isMultiplicative_sigma.map_mul_of_coprime hc5, sigma_9,
                    hsig_list P_pref (fun z hz => (htail_pr z (hP_sub z hz)).1) hP_pair]
              have hdef_p := hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩)
              rw [Nat.Deficient] at hdef_p
              have hsig_eq := sigma_eq_properSum_add_self (9 * 5 ^ e5 * 17 ^ e3 * 31 ^ e4 * (P_pref.map fun x => x.1 ^ x.2).prod)
              simp only [id_eq] at hsig_eq
              rw [← hsig_pref]
              omega
            have h5_37 : 37 ≤ p5 := prime_step_check (a := 31) hp5_pr.1 (by omega) (by decide)
            exact verifyResB_sound he5_4 he5_even he3_2 he3_even he4 rfl htail_pr htail_pair
              (by simpa [tail5] using h5_37) h5_mod h17_mod h31_mod htail_mod hpref_B
              (hn_eq_B ▸ hn_lt) (hn_eq_B ▸ hsig_eq_B ▸ hab_n) (by rw [← hsig_eq_B, ← hn_eq_B]; exact hE2)
          · -- E < 12, E even, E != 2 => covered by 3825!
            have hbit_even : ∀ x < 12, x % 2 = 0 → x ≠ 2 → (maskFrom pdivs3825).testBit x = true := by decide +kernel
            have hbit := hbit_even E hE12 hE_even hE2
            rcases maskFrom_sound pdivs3825 (by decide) E hbit with ⟨t, ht, hsum⟩
            have hdvd3825 : ∀ y ∈ pdivs3825, y ∣ 3825 ∧ y < 3825 := by decide
            have hss : IsPropSum 3825 E := ⟨t, fun y hy => Nat.mem_properDivisors.mpr (hdvd3825 y (ht y hy)), hsum⟩
            exact hnot_pp (pseudoperfect_of_isPropSum_excess hab_n (isPropSum_mono h3825_dvd hn_ne hss))
        · have hpp := propCov_finish_five hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
            he5' he6 he7 he8 he9 h56 h67 h78 h89 (by omega) hB4_ge_17 (by decide) (by decide)
            (hB4_cop hp5_pr.1 (by omega)) (hB4_cop hp6_pr.1 (by omega)) (hB4_cop hp7_pr.1 (by omega))
            (hB4_cop hp8_pr.1 (by omega)) (hB4_cop hp9_pr.1 (by omega))
            hcov4_17.1 hcov4_17.2.1 hcov4_17.2.2
            (hn_eq ▸ hn_lt) (hn_eq ▸ hn_ab) (hn_eq ▸ hdef) hB8_even (hn_eq ▸ (by omega : 12 ≤ E))
          exact hnot_pp (hn_eq.symm ▸ hpp)
      · -- Now p3 = 17, e5 >= 2, p4 >= 37 (since p4 > 17, p4 ≠ 19, 23, 29, 31)!
        have hp4_37 : 37 ≤ p4 := by
          have hnotc := isSmallComp_false_of_prime hp4_pr.1
          have hodd := hp4_pr.2.2.2
          have hck : ∀ k, 19 ≤ k → k < 37 → k % 2 = 1 → isSmallComp k = false →
              k = 19 ∨ k = 23 ∨ k = 29 ∨ k = 31 := by decide +kernel
          by_contra hlt; push Not at hlt
          rcases hck p4 (by omega) hlt hodd hnotc with h | h | h | h <;> omega
        -- If e3 = 2 => H_e; if e3 >= 4 => H_d!
        by_cases he3_2 : e3 = 2
        · exact hH_e [(3, 2), (5, e5), (17, e3)] [(p4, e4), (p5, e5'), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
            ⟨by simp [h3_pr, h5_pr, he5_2, he3_2, show Nat.Prime 17 by decide],
             ⟨hp4_37, by omega, hp4_pr.1, hodd_of hp4_pr.2.2.2, he4,
              by omega, by omega, hp5_pr.1, hodd_of hp5_pr.2.2.2, he5',
              by omega, by omega, hp6_pr.1, hodd_of hp6_pr.2.2.2, he6,
              by omega, by omega, hp7_pr.1, hodd_of hp7_pr.2.2.2, he7,
              by omega, by omega, hp8_pr.1, hodd_of hp8_pr.2.2.2, he8,
              by omega, by omega, hp9_pr.1, hodd_of hp9_pr.2.2.2, he9, trivial⟩, rfl⟩
            ⟨hfull_pr, hfull_pair⟩ hn_lt_p hweird_p hdef_p
        by_cases he3_4 : 4 ≤ e3
        · exact hH_d [(3, 2), (5, e5), (17, e3)] [(p4, e4), (p5, e5'), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
            ⟨by simp [h3_pr, h5_pr, he5_2, he3_4, show Nat.Prime 17 by decide],
             ⟨hp4_37, by omega, hp4_pr.1, hodd_of hp4_pr.2.2.2, he4,
              by omega, by omega, hp5_pr.1, hodd_of hp5_pr.2.2.2, he5',
              by omega, by omega, hp6_pr.1, hodd_of hp6_pr.2.2.2, he6,
              by omega, by omega, hp7_pr.1, hodd_of hp7_pr.2.2.2, he7,
              by omega, by omega, hp8_pr.1, hodd_of hp8_pr.2.2.2, he8,
              by omega, by omega, hp9_pr.1, hodd_of hp9_pr.2.2.2, he9, trivial⟩, rfl⟩
            ⟨hfull_pr, hfull_pair⟩ hn_lt_p hweird_p hdef_p
        -- Branch 7: e3 ∈ {1, 3} => e3 is ODD => 3 | 18 | sigma(17^e3) => 3 | E and B8 has even sigma!
        have he3_odd : e3 % 2 = 1 := by omega
        by_cases hE12 : E < 12
        · have h3E : E % 3 = 0 := hE_mod_of_dvd h3dvd (by
            rw [hsig_n]
            have h18 := dvd_sigma_prime_pow_of_odd_exp (by decide : Nat.Prime 17) he3_odd
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right (dvd_trans (by decide : 3 ∣ 18) h18) _) _) _) _) _) _) _)
          exact hnot_pp (pseudoperfect_of_isPropSum_excess hab_n (isPropSum_mono h3825_dvd hn_ne (cert_3825_mod3.2.2 E hE12 h3E)))
        · have hB8_even : sigma 1 (9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) % 2 = 0 := by
            have hcop17 : Nat.Coprime (9 * 5 ^ e5 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) 17 := by
              rw [Nat.coprime_comm]
              exact ((((((by decide : Nat.Coprime 17 9).mul_right ((by decide : Nat.Coprime 17 5).pow_right e5)).mul_right
                ((cop_lt (by decide) hp4_pr.1 (by omega)).pow_right e4)).mul_right
                ((cop_lt (by decide) hp5_pr.1 (by omega)).pow_right e5')).mul_right
                ((cop_lt (by decide) hp6_pr.1 (by omega)).pow_right e6)).mul_right
                ((cop_lt (by decide) hp7_pr.1 (by omega)).pow_right e7)).mul_right
                ((cop_lt (by decide) hp8_pr.1 (by omega)).pow_right e8)
            have heq : 9 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
                (9 * 5 ^ e5 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) * 17 ^ e3 := by ring
            rw [heq]; exact even_sigma_of_odd_exp_in_prod hcop17 (by decide) (by decide) he3_odd
          have hpp := propCov_finish_five hp5_pr.1 hp6_pr.1 hp7_pr.1 hp8_pr.1 hp9_pr.1
            he5' he6 he7 he8 he9 h56 h67 h78 h89 (by omega) hB4_ge_17 (by decide) (by decide)
            (hB4_cop hp5_pr.1 (by omega)) (hB4_cop hp6_pr.1 (by omega)) (hB4_cop hp7_pr.1 (by omega))
            (hB4_cop hp8_pr.1 (by omega)) (hB4_cop hp9_pr.1 (by omega))
            hcov4_17.1 hcov4_17.2.1 hcov4_17.2.2
            (hn_eq ▸ hn_lt) (hn_eq ▸ hn_ab) (hn_eq ▸ hdef) hB8_even (hn_eq ▸ (by omega : 12 ≤ E))
          exact hnot_pp (hn_eq.symm ▸ hpp)
