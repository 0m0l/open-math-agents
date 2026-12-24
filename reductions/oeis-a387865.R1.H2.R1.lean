import OMAReductions.R_oeis_a387865_R1
import Mathlib

/-
  Explicit witnesses for 10001 ≤ n ≤ 10150 of H2 of oeis-a387865.R1, using practical numbers of the form 2^a * m.
  The leftover is the same statement for n > 10150.
-/

namespace OMA.R_oeis_a387865_R1_H2_R1

open OMA.S_oeis_a387865

private theorem practical_family : ∀ a m : ℕ, Odd m → m ≤ 2 ^ (a + 1) → IsPractical (2 ^ a * m) := by
  classical
  intro a m hm hle
  have hmpos : 0 < m := hm.pos
  have hNpos : 0 < 2 ^ a * m := Nat.mul_pos (Nat.two_pow_pos a) hmpos
  refine ⟨hNpos, fun x hx => ?_⟩
  rcases hx.lt_or_eq with hx | hx
  · have hq : x / m < 2 ^ a := (Nat.div_lt_iff_lt_mul hmpos).2 hx
    have hr : x % m < 2 ^ (a + 1) := lt_of_lt_of_le (Nat.mod_lt _ hmpos) hle
    have hinj1 : Set.InjOn (fun i : ℕ => 2 ^ i * m) ((x / m).bitIndices.toFinset : Set ℕ) := by
      intro i _ j _ h
      exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hmpos h)
    have hinj2 : Set.InjOn (fun j : ℕ => 2 ^ j) ((x % m).bitIndices.toFinset : Set ℕ) := by
      intro i _ j _ h
      exact Nat.pow_right_injective le_rfl h
    have hdisj : Disjoint ((x / m).bitIndices.toFinset.image (fun i : ℕ => 2 ^ i * m))
        ((x % m).bitIndices.toFinset.image (fun j : ℕ => 2 ^ j)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd1
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hd2
      have hdvd : m ∣ 2 ^ j := by
        rw [hji]
        exact Nat.dvd_mul_left m (2 ^ i)
      have hcop : Nat.Coprime m (2 ^ j) := Nat.Coprime.pow_right j hm.coprime_two_right
      have hm1 : m = 1 := Nat.Coprime.eq_one_of_dvd hcop hdvd
      rw [hm1, Nat.mod_one] at hj
      simp at hj
    refine ⟨(x / m).bitIndices.toFinset.image (fun i : ℕ => 2 ^ i * m) ∪
      (x % m).bitIndices.toFinset.image (fun j : ℕ => 2 ^ j), ?_, ?_⟩
    · intro d hd
      rw [Nat.mem_divisors]
      refine ⟨?_, hNpos.ne'⟩
      rcases Finset.mem_union.1 hd with hd | hd
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
        have hi' : 2 ^ i < 2 ^ a :=
          lt_of_le_of_lt (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hi)) hq
        have hia : i ≤ a := ((Nat.pow_lt_pow_iff_right (by norm_num)).1 hi').le
        exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hia) m
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
        have hj' : 2 ^ j < 2 ^ (a + 1) :=
          lt_of_le_of_lt (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.1 hj)) hr
        have hja : j ≤ a := Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right (by norm_num)).1 hj')
        exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 hja) m
    · rw [Finset.sum_union hdisj]
      simp only [Finset.sum_image hinj1, Finset.sum_image hinj2]
      rw [← Finset.sum_mul, Finset.sum_toFinset_bitIndices_two_pow,
        Finset.sum_toFinset_bitIndices_two_pow]
      exact Nat.div_add_mod' x m
  · refine ⟨{2 ^ a * m}, ?_, by simp [hx]⟩
    intro d hd
    rw [Finset.mem_singleton] at hd
    rw [hd]
    exact Nat.mem_divisors_self _ hNpos.ne'

private theorem exists_10001 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10001 :=
  ⟨79, 83, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10002 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10002 :=
  ⟨17, 19, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10003 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10003 :=
  ⟨719, 727, 18560, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18560 = 2 ^ 7 * 145 by norm_num]; exact practical_family 7 145 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10004 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10004 :=
  ⟨523, 541, 18944, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18944 = 2 ^ 9 * 37 by norm_num]; exact practical_family 9 37 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10005 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10005 :=
  ⟨19, 23, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10006 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10006 :=
  ⟨83, 89, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10007 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10007 :=
  ⟨277, 281, 19456, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19456 = 2 ^ 10 * 19 by norm_num]; exact practical_family 10 19 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10008 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10008 :=
  ⟨599, 601, 18816, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18816 = 2 ^ 7 * 147 by norm_num]; exact practical_family 7 147 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10009 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10009 :=
  ⟨211, 223, 19584, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19584 = 2 ^ 7 * 153 by norm_num]; exact practical_family 7 153 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10010 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10010 :=
  ⟨23, 29, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10011 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10011 :=
  ⟨661, 673, 18688, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18688 = 2 ^ 8 * 73 by norm_num]; exact practical_family 8 73 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10012 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10012 :=
  ⟨347, 349, 19328, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19328 = 2 ^ 7 * 151 by norm_num]; exact practical_family 7 151 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10013 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10013 :=
  ⟨89, 97, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10014 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10014 :=
  ⟨29, 31, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10015 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10015 :=
  ⟨349, 353, 19328, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19328 = 2 ^ 7 * 151 by norm_num]; exact practical_family 7 151 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10016 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10016 :=
  ⟨157, 163, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10017 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10017 :=
  ⟨223, 227, 19584, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19584 = 2 ^ 7 * 153 by norm_num]; exact practical_family 7 153 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10018 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10018 :=
  ⟨31, 37, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10019 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10019 :=
  ⟨97, 101, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10020 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10020 :=
  ⟨227, 229, 19584, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19584 = 2 ^ 7 * 153 by norm_num]; exact practical_family 7 153 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10021 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10021 :=
  ⟨163, 167, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10022 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10022 :=
  ⟨101, 103, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10023 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10023 :=
  ⟨37, 41, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10024 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10024 :=
  ⟨547, 557, 18944, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18944 = 2 ^ 9 * 37 by norm_num]; exact practical_family 9 37 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10025 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10025 :=
  ⟨103, 107, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10026 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10026 :=
  ⟨41, 43, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10027 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10027 :=
  ⟨359, 367, 19328, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19328 = 2 ^ 7 * 151 by norm_num]; exact practical_family 7 151 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10028 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10028 :=
  ⟨107, 109, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10029 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10029 :=
  ⟨43, 47, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10030 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10030 :=
  ⟨1381, 1399, 17280, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 17280 = 2 ^ 7 * 135 by norm_num]; exact practical_family 7 135 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10031 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10031 :=
  ⟨109, 113, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10032 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10032 :=
  ⟨173, 179, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10033 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10033 :=
  ⟨619, 631, 18816, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18816 = 2 ^ 7 * 147 by norm_num]; exact practical_family 7 147 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10034 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10034 :=
  ⟨47, 53, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10035 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10035 :=
  ⟨1009, 1013, 18048, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18048 = 2 ^ 7 * 141 by norm_num]; exact practical_family 7 141 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10036 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10036 :=
  ⟨179, 181, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10037 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10037 :=
  ⟨307, 311, 19456, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19456 = 2 ^ 10 * 19 by norm_num]; exact practical_family 10 19 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10038 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10038 :=
  ⟨241, 251, 19584, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19584 = 2 ^ 7 * 153 by norm_num]; exact practical_family 7 153 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10039 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10039 :=
  ⟨757, 761, 18560, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18560 = 2 ^ 7 * 145 by norm_num]; exact practical_family 7 145 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10040 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10040 :=
  ⟨53, 59, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10041 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10041 :=
  ⟨439, 443, 19200, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19200 = 2 ^ 8 * 75 by norm_num]; exact practical_family 8 75 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10042 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10042 :=
  ⟨181, 191, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10043 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10043 :=
  ⟨313, 317, 19456, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19456 = 2 ^ 10 * 19 by norm_num]; exact practical_family 10 19 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10044 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10044 :=
  ⟨59, 61, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10045 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10045 :=
  ⟨379, 383, 19328, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19328 = 2 ^ 7 * 151 by norm_num]; exact practical_family 7 151 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10046 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10046 :=
  ⟨251, 257, 19584, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19584 = 2 ^ 7 * 153 by norm_num]; exact practical_family 7 153 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10047 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10047 :=
  ⟨1213, 1217, 17664, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 17664 = 2 ^ 8 * 69 by norm_num]; exact practical_family 8 69 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10048 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10048 :=
  ⟨61, 67, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10049 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10049 :=
  ⟨127, 131, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10050 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10050 :=
  ⟨383, 389, 19328, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19328 = 2 ^ 7 * 151 by norm_num]; exact practical_family 7 151 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10051 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10051 :=
  ⟨193, 197, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10052 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10052 :=
  ⟨3, 5, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10053 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10053 :=
  ⟨67, 71, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10054 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10054 :=
  ⟨5, 7, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10055 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10055 :=
  ⟨1093, 1097, 17920, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 17920 = 2 ^ 9 * 35 by norm_num]; exact practical_family 9 35 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10056 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10056 :=
  ⟨71, 73, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10057 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10057 :=
  ⟨7, 11, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10058 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10058 :=
  ⟨137, 139, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10059 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10059 :=
  ⟨457, 461, 19200, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19200 = 2 ^ 8 * 75 by norm_num]; exact practical_family 8 75 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10060 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10060 :=
  ⟨11, 13, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10061 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10061 :=
  ⟨199, 211, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10062 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10062 :=
  ⟨269, 271, 19584, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19584 = 2 ^ 7 * 153 by norm_num]; exact practical_family 7 153 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10063 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10063 :=
  ⟨13, 17, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10064 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10064 :=
  ⟨139, 149, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10065 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10065 :=
  ⟨79, 83, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10066 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10066 :=
  ⟨17, 19, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10067 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10067 :=
  ⟨719, 727, 18688, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18688 = 2 ^ 8 * 73 by norm_num]; exact practical_family 8 73 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10068 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10068 :=
  ⟨523, 541, 19072, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19072 = 2 ^ 7 * 149 by norm_num]; exact practical_family 7 149 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10069 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10069 :=
  ⟨19, 23, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10070 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10070 :=
  ⟨83, 89, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10071 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10071 :=
  ⟨277, 281, 19584, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19584 = 2 ^ 7 * 153 by norm_num]; exact practical_family 7 153 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10072 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10072 :=
  ⟨599, 601, 18944, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18944 = 2 ^ 9 * 37 by norm_num]; exact practical_family 9 37 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10073 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10073 :=
  ⟨211, 223, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10074 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10074 :=
  ⟨23, 29, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10075 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10075 :=
  ⟨661, 673, 18816, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18816 = 2 ^ 7 * 147 by norm_num]; exact practical_family 7 147 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10076 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10076 :=
  ⟨347, 349, 19456, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19456 = 2 ^ 10 * 19 by norm_num]; exact practical_family 10 19 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10077 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10077 :=
  ⟨89, 97, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10078 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10078 :=
  ⟨29, 31, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10079 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10079 :=
  ⟨349, 353, 19456, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19456 = 2 ^ 10 * 19 by norm_num]; exact practical_family 10 19 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10080 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10080 :=
  ⟨157, 163, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10081 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10081 :=
  ⟨223, 227, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10082 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10082 :=
  ⟨31, 37, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10083 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10083 :=
  ⟨97, 101, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10084 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10084 :=
  ⟨227, 229, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10085 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10085 :=
  ⟨163, 167, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10086 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10086 :=
  ⟨101, 103, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10087 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10087 :=
  ⟨37, 41, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10088 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10088 :=
  ⟨547, 557, 19072, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19072 = 2 ^ 7 * 149 by norm_num]; exact practical_family 7 149 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10089 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10089 :=
  ⟨103, 107, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10090 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10090 :=
  ⟨41, 43, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10091 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10091 :=
  ⟨359, 367, 19456, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19456 = 2 ^ 10 * 19 by norm_num]; exact practical_family 10 19 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10092 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10092 :=
  ⟨107, 109, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10093 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10093 :=
  ⟨43, 47, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10094 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10094 :=
  ⟨1381, 1399, 17408, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 17408 = 2 ^ 10 * 17 by norm_num]; exact practical_family 10 17 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10095 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10095 :=
  ⟨109, 113, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10096 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10096 :=
  ⟨173, 179, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10097 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10097 :=
  ⟨619, 631, 18944, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18944 = 2 ^ 9 * 37 by norm_num]; exact practical_family 9 37 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10098 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10098 :=
  ⟨47, 53, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10099 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10099 :=
  ⟨1009, 1013, 18176, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18176 = 2 ^ 8 * 71 by norm_num]; exact practical_family 8 71 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10100 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10100 :=
  ⟨179, 181, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10101 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10101 :=
  ⟨307, 311, 19584, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19584 = 2 ^ 7 * 153 by norm_num]; exact practical_family 7 153 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10102 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10102 :=
  ⟨241, 251, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10103 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10103 :=
  ⟨757, 761, 18688, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18688 = 2 ^ 8 * 73 by norm_num]; exact practical_family 8 73 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10104 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10104 :=
  ⟨53, 59, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10105 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10105 :=
  ⟨439, 443, 19328, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19328 = 2 ^ 7 * 151 by norm_num]; exact practical_family 7 151 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10106 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10106 :=
  ⟨181, 191, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10107 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10107 :=
  ⟨313, 317, 19584, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19584 = 2 ^ 7 * 153 by norm_num]; exact practical_family 7 153 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10108 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10108 :=
  ⟨59, 61, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10109 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10109 :=
  ⟨379, 383, 19456, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19456 = 2 ^ 10 * 19 by norm_num]; exact practical_family 10 19 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10110 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10110 :=
  ⟨251, 257, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10111 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10111 :=
  ⟨1213, 1217, 17792, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 17792 = 2 ^ 7 * 139 by norm_num]; exact practical_family 7 139 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10112 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10112 :=
  ⟨61, 67, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10113 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10113 :=
  ⟨127, 131, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10114 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10114 :=
  ⟨383, 389, 19456, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19456 = 2 ^ 10 * 19 by norm_num]; exact practical_family 10 19 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10115 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10115 :=
  ⟨193, 197, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10116 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10116 :=
  ⟨3, 5, 20224, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20224 = 2 ^ 8 * 79 by norm_num]; exact practical_family 8 79 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10117 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10117 :=
  ⟨67, 71, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10118 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10118 :=
  ⟨5, 7, 20224, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20224 = 2 ^ 8 * 79 by norm_num]; exact practical_family 8 79 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10119 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10119 :=
  ⟨1093, 1097, 18048, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18048 = 2 ^ 7 * 141 by norm_num]; exact practical_family 7 141 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10120 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10120 :=
  ⟨71, 73, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10121 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10121 :=
  ⟨7, 11, 20224, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20224 = 2 ^ 8 * 79 by norm_num]; exact practical_family 8 79 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10122 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10122 :=
  ⟨137, 139, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10123 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10123 :=
  ⟨457, 461, 19328, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19328 = 2 ^ 7 * 151 by norm_num]; exact practical_family 7 151 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10124 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10124 :=
  ⟨11, 13, 20224, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20224 = 2 ^ 8 * 79 by norm_num]; exact practical_family 8 79 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10125 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10125 :=
  ⟨199, 211, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10126 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10126 :=
  ⟨269, 271, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10127 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10127 :=
  ⟨13, 17, 20224, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20224 = 2 ^ 8 * 79 by norm_num]; exact practical_family 8 79 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10128 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10128 :=
  ⟨139, 149, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10129 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10129 :=
  ⟨79, 83, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10130 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10130 :=
  ⟨17, 19, 20224, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20224 = 2 ^ 8 * 79 by norm_num]; exact practical_family 8 79 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10131 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10131 :=
  ⟨719, 727, 18816, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18816 = 2 ^ 7 * 147 by norm_num]; exact practical_family 7 147 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10132 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10132 :=
  ⟨523, 541, 19200, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19200 = 2 ^ 8 * 75 by norm_num]; exact practical_family 8 75 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10133 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10133 :=
  ⟨19, 23, 20224, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20224 = 2 ^ 8 * 79 by norm_num]; exact practical_family 8 79 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10134 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10134 :=
  ⟨83, 89, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10135 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10135 :=
  ⟨277, 281, 19712, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19712 = 2 ^ 8 * 77 by norm_num]; exact practical_family 8 77 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10136 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10136 :=
  ⟨599, 601, 19072, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19072 = 2 ^ 7 * 149 by norm_num]; exact practical_family 7 149 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10137 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10137 :=
  ⟨211, 223, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10138 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10138 :=
  ⟨23, 29, 20224, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20224 = 2 ^ 8 * 79 by norm_num]; exact practical_family 8 79 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10139 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10139 :=
  ⟨661, 673, 18944, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 18944 = 2 ^ 9 * 37 by norm_num]; exact practical_family 9 37 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10140 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10140 :=
  ⟨347, 349, 19584, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19584 = 2 ^ 7 * 153 by norm_num]; exact practical_family 7 153 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10141 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10141 :=
  ⟨89, 97, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10142 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10142 :=
  ⟨29, 31, 20224, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20224 = 2 ^ 8 * 79 by norm_num]; exact practical_family 8 79 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10143 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10143 :=
  ⟨349, 353, 19584, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19584 = 2 ^ 7 * 153 by norm_num]; exact practical_family 7 153 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10144 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10144 :=
  ⟨157, 163, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10145 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10145 :=
  ⟨223, 227, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10146 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10146 :=
  ⟨31, 37, 20224, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20224 = 2 ^ 8 * 79 by norm_num]; exact practical_family 8 79 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10147 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10147 :=
  ⟨97, 101, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10148 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10148 :=
  ⟨227, 229, 19840, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19840 = 2 ^ 7 * 155 by norm_num]; exact practical_family 7 155 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10149 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10149 :=
  ⟨163, 167, 19968, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 19968 = 2 ^ 9 * 39 by norm_num]; exact practical_family 9 39 (by decide) (by norm_num), by norm_num⟩
private theorem exists_10150 : ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * 10150 :=
  ⟨101, 103, 20096, ⟨by norm_num, by norm_num, by norm_num, (by intro r h1 h2 hr; interval_cases r <;> exact absurd hr (by norm_num))⟩, by rw [show 20096 = 2 ^ 7 * 157 by norm_num]; exact practical_family 7 157 (by decide) (by norm_num), by norm_num⟩
private theorem exists_block_10001_10020 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 10020) :
    ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n := by
  interval_cases n
  · exact exists_10001
  · exact exists_10002
  · exact exists_10003
  · exact exists_10004
  · exact exists_10005
  · exact exists_10006
  · exact exists_10007
  · exact exists_10008
  · exact exists_10009
  · exact exists_10010
  · exact exists_10011
  · exact exists_10012
  · exact exists_10013
  · exact exists_10014
  · exact exists_10015
  · exact exists_10016
  · exact exists_10017
  · exact exists_10018
  · exact exists_10019
  · exact exists_10020
private theorem exists_block_10021_10040 (n : ℕ) (hlo : 10021 ≤ n) (hhi : n ≤ 10040) :
    ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n := by
  interval_cases n
  · exact exists_10021
  · exact exists_10022
  · exact exists_10023
  · exact exists_10024
  · exact exists_10025
  · exact exists_10026
  · exact exists_10027
  · exact exists_10028
  · exact exists_10029
  · exact exists_10030
  · exact exists_10031
  · exact exists_10032
  · exact exists_10033
  · exact exists_10034
  · exact exists_10035
  · exact exists_10036
  · exact exists_10037
  · exact exists_10038
  · exact exists_10039
  · exact exists_10040
private theorem exists_block_10041_10060 (n : ℕ) (hlo : 10041 ≤ n) (hhi : n ≤ 10060) :
    ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n := by
  interval_cases n
  · exact exists_10041
  · exact exists_10042
  · exact exists_10043
  · exact exists_10044
  · exact exists_10045
  · exact exists_10046
  · exact exists_10047
  · exact exists_10048
  · exact exists_10049
  · exact exists_10050
  · exact exists_10051
  · exact exists_10052
  · exact exists_10053
  · exact exists_10054
  · exact exists_10055
  · exact exists_10056
  · exact exists_10057
  · exact exists_10058
  · exact exists_10059
  · exact exists_10060
private theorem exists_block_10061_10080 (n : ℕ) (hlo : 10061 ≤ n) (hhi : n ≤ 10080) :
    ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n := by
  interval_cases n
  · exact exists_10061
  · exact exists_10062
  · exact exists_10063
  · exact exists_10064
  · exact exists_10065
  · exact exists_10066
  · exact exists_10067
  · exact exists_10068
  · exact exists_10069
  · exact exists_10070
  · exact exists_10071
  · exact exists_10072
  · exact exists_10073
  · exact exists_10074
  · exact exists_10075
  · exact exists_10076
  · exact exists_10077
  · exact exists_10078
  · exact exists_10079
  · exact exists_10080
private theorem exists_block_10081_10100 (n : ℕ) (hlo : 10081 ≤ n) (hhi : n ≤ 10100) :
    ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n := by
  interval_cases n
  · exact exists_10081
  · exact exists_10082
  · exact exists_10083
  · exact exists_10084
  · exact exists_10085
  · exact exists_10086
  · exact exists_10087
  · exact exists_10088
  · exact exists_10089
  · exact exists_10090
  · exact exists_10091
  · exact exists_10092
  · exact exists_10093
  · exact exists_10094
  · exact exists_10095
  · exact exists_10096
  · exact exists_10097
  · exact exists_10098
  · exact exists_10099
  · exact exists_10100
private theorem exists_block_10101_10120 (n : ℕ) (hlo : 10101 ≤ n) (hhi : n ≤ 10120) :
    ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n := by
  interval_cases n
  · exact exists_10101
  · exact exists_10102
  · exact exists_10103
  · exact exists_10104
  · exact exists_10105
  · exact exists_10106
  · exact exists_10107
  · exact exists_10108
  · exact exists_10109
  · exact exists_10110
  · exact exists_10111
  · exact exists_10112
  · exact exists_10113
  · exact exists_10114
  · exact exists_10115
  · exact exists_10116
  · exact exists_10117
  · exact exists_10118
  · exact exists_10119
  · exact exists_10120
private theorem exists_block_10121_10140 (n : ℕ) (hlo : 10121 ≤ n) (hhi : n ≤ 10140) :
    ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n := by
  interval_cases n
  · exact exists_10121
  · exact exists_10122
  · exact exists_10123
  · exact exists_10124
  · exact exists_10125
  · exact exists_10126
  · exact exists_10127
  · exact exists_10128
  · exact exists_10129
  · exact exists_10130
  · exact exists_10131
  · exact exists_10132
  · exact exists_10133
  · exact exists_10134
  · exact exists_10135
  · exact exists_10136
  · exact exists_10137
  · exact exists_10138
  · exact exists_10139
  · exact exists_10140
private theorem exists_block_10141_10150 (n : ℕ) (hlo : 10141 ≤ n) (hhi : n ≤ 10150) :
    ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n := by
  interval_cases n
  · exact exists_10141
  · exact exists_10142
  · exact exists_10143
  · exact exists_10144
  · exact exists_10145
  · exact exists_10146
  · exact exists_10147
  · exact exists_10148
  · exact exists_10149
  · exact exists_10150

private theorem exists_of_range (n : ℕ) (hlo : 10001 ≤ n) (hN : n ≤ 10150) :
    ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n := by
  rcases Nat.lt_or_ge n 10021 with h10021 | h10021
  · exact exists_block_10001_10020 n hlo (Nat.lt_succ_iff.mp h10021)
  rcases Nat.lt_or_ge n 10041 with h10041 | h10041
  · exact exists_block_10021_10040 n h10021 (Nat.lt_succ_iff.mp h10041)
  rcases Nat.lt_or_ge n 10061 with h10061 | h10061
  · exact exists_block_10041_10060 n h10041 (Nat.lt_succ_iff.mp h10061)
  rcases Nat.lt_or_ge n 10081 with h10081 | h10081
  · exact exists_block_10061_10080 n h10061 (Nat.lt_succ_iff.mp h10081)
  rcases Nat.lt_or_ge n 10101 with h10101 | h10101
  · exact exists_block_10081_10100 n h10081 (Nat.lt_succ_iff.mp h10101)
  rcases Nat.lt_or_ge n 10121 with h10121 | h10121
  · exact exists_block_10101_10120 n h10101 (Nat.lt_succ_iff.mp h10121)
  rcases Nat.lt_or_ge n 10141 with h10141 | h10141
  · exact exists_block_10121_10140 n h10121 (Nat.lt_succ_iff.mp h10141)
  exact exists_block_10141_10150 n h10141 hN

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10150 → ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 10150 < n → ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n (by omega) hN

theorem main : H1 → H2 → OMA.R_oeis_a387865_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 10150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a387865_R1_H2_R1
