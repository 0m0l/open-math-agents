import OMAStatements.S_arxiv_2210_12821
import Mathlib

theorem arxiv_2210_12821_p3 (K : Type) [Field K] (h3 : (3 : K) ≠ 0) (β : K)
    (hβ : 1 + 4 * β ^ 3 = 0) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} ∧ -β ≠ 2 * β := by
  constructor
  · ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro ht
      have h : (t + β) * (t - 2 * β) ^ 2 = 0 := by linear_combination ht + hβ
      rcases mul_eq_zero.mp h with h | h
      · left; linear_combination h
      · right; linear_combination pow_eq_zero_iff (two_ne_zero) |>.mp h
    · rintro (rfl | rfl)
      · linear_combination -hβ
      · linear_combination -hβ
  · intro h
    have : 3 * β = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h3 h'
    · rw [h'] at hβ; norm_num at hβ

theorem arxiv_2210_12821_key (K : Type) [Field K] (h3 : (3 : K) ≠ 0) (β : K) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2 ↔ 1 + 4 * β ^ 3 = 0 := by
  constructor
  · intro h
    obtain ⟨r, s, hrs, hset⟩ := Set.ncard_eq_two.mp h
    have hr : r ^ 3 - 3 * β * r ^ 2 - 1 = 0 := by
      have : r ∈ ({r, s} : Set K) := by simp
      rw [← hset] at this; exact this
    have hs : s ^ 3 - 3 * β * s ^ 2 - 1 = 0 := by
      have : s ∈ ({r, s} : Set K) := by simp
      rw [← hset] at this; exact this
    have hR : r ^ 2 + r * s + s ^ 2 - 3 * β * (r + s) = 0 := by
      have h1 : (r - s) * (r ^ 2 + r * s + s ^ 2 - 3 * β * (r + s)) = 0 := by
        linear_combination hr - hs
      rcases mul_eq_zero.mp h1 with h1 | h1
      · exact absurd (sub_eq_zero.mp h1) hrs
      · exact h1
    have hw : (3 * β - r - s) ^ 3 - 3 * β * (3 * β - r - s) ^ 2 - 1 = 0 := by
      linear_combination hr + ((3 * β - r - s) - r) * hR
    have hwm : (3 * β - r - s) ∈ ({r, s} : Set K) := by rw [← hset]; exact hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwm
    rcases hwm with hw' | hw'
    · have hs' : s = 3 * β - 2 * r := by linear_combination -hw'
      subst hs'
      have : 3 * (r * (r - 2 * β)) = 0 := by linear_combination hR
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 h3
      rcases mul_eq_zero.mp h0 with h0 | h0
      · rw [h0] at hr; norm_num at hr
      · have : r = 2 * β := by linear_combination h0
        subst this
        linear_combination -hr
    · have hr' : r = 3 * β - 2 * s := by linear_combination -hw'
      subst hr'
      have : 3 * (s * (s - 2 * β)) = 0 := by linear_combination hR
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 h3
      rcases mul_eq_zero.mp h0 with h0 | h0
      · rw [h0] at hs; norm_num at hs
      · have : s = 2 * β := by linear_combination h0
        subst this
        linear_combination -hs
  · intro hβ
    obtain ⟨h1, h2⟩ := arxiv_2210_12821_p3 K h3 β hβ
    rw [h1, Set.ncard_pair h2]

theorem arxiv_2210_12821_three (K : Type) [Field K] [Fintype K] (h : Fintype.card K % 3 ≠ 0) :
    (3 : K) ≠ 0 := by
  intro h3
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  have hd : ringChar K ∣ 3 := by
    have : ((3 : ℕ) : K) = 0 := by exact_mod_cast h3
    exact (CharP.cast_eq_zero_iff K (ringChar K) 3).mp this
  have hc : ringChar K = 3 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with h1 | h1
    · exact absurd h1 (CharP.ringChar_ne_one)
    · exact h1
  rw [hc] at hn
  apply h
  rw [hn]
  obtain ⟨k, hk⟩ : ∃ k, (n : ℕ) = k + 1 := ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
  rw [hk, pow_succ, Nat.mul_mod_left]

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_12821.main := by
  refine ⟨fun K _ _ h2 hK => ?_, fun K _ _ h2 hK hc => ?_, fun K _ h3 β hβ =>
    arxiv_2210_12821_p3 K h3 β hβ⟩
  · have h3 := arxiv_2210_12821_three K (by omega)
    have hset : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} =
        {β : K | 1 + 4 * β ^ 3 = 0} := by
      ext β; exact arxiv_2210_12821_key K h3 β
    rw [hset]
    have hinj : Function.Injective (fun x : K => x ^ 3) := by
      intro x y hxy
      simp only at hxy
      by_cases hy : y = 0
      · subst hy; simpa using hxy
      have hz : (x / y) ^ 3 = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero 3 hy)]
      have hx : x / y ≠ 0 := by
        intro h0; rw [h0] at hz; norm_num at hz
      have hq : (x / y) ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one _ hx
      have hg : Nat.gcd 3 (Fintype.card K - 1) = 1 := by
        have := Fintype.one_lt_card (α := K)
        exact Nat.Coprime.gcd_eq_one
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
      have := (pow_gcd_eq_one (a := x / y) (m := 3) (n := Fintype.card K - 1)).mpr ⟨hz, hq⟩
      rw [hg, pow_one, div_eq_one_iff_eq hy] at this
      exact this
    obtain ⟨β0, hβ0⟩ := (Finite.injective_iff_surjective.mp hinj) (-1 / 4)
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have : {β : K | 1 + 4 * β ^ 3 = 0} = {β0} := by
      ext β
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hβ
        apply hinj
        simp only at hβ0 ⊢
        rw [hβ0]
        field_simp
        linear_combination hβ
      · rintro rfl
        simp only at hβ0
        rw [hβ0]
        field_simp
        ring
    rw [this, Set.ncard_singleton]
  · have h3 := arxiv_2210_12821_three K (by omega)
    have hset : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} = ∅ := by
      ext β
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hβ := (arxiv_2210_12821_key K h3 β).mp h
      exact hc ⟨-2 * β, by linear_combination (-2) * hβ⟩
    rw [hset, Set.ncard_empty]
