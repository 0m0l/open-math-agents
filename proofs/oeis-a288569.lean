import OMAStatements.S_oeis_a288569
import Mathlib.Tactic

open OMA.S_oeis_a288569

private lemma cp2 {p : ℕ} (hp : 2 < p) : 0 < Nat.count Nat.Prime p := by
  rw [Nat.count_eq_card_filter_range]
  exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, Nat.prime_two⟩⟩

private lemma tp (k : ℕ) (hk : 1 ≤ k) : a087207 (2 ^ k) = 1 := by
  unfold a087207; rw [Nat.primeFactors_pow 2 (by omega), Nat.Prime.primeFactors Nat.prime_two]
  simp [show Nat.count Nat.Prime 2 = 0 by decide]

private lemma ap (p : ℕ) (hp : p.Prime) : a087207 p = 2 ^ Nat.count Nat.Prime p := by
  unfold a087207; rw [hp.primeFactors]; simp

private lemma op (n : ℕ) (hn : 1 ≤ n) : a087207 n % 2 = 1 - n % 2 := by
  have es (s : Finset ℕ) (hs : ∀ p ∈ s, 2 < p) : Even (∑ p ∈ s, 2 ^ Nat.count Nat.Prime p) :=
    even_iff_two_dvd.mpr (Finset.dvd_sum fun p hp => dvd_pow_self 2 (cp2 (hs p hp)).ne')
  by_cases h2 : 2 ∣ n
  · have hm : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
    have hs : a087207 n = 1 + ∑ p ∈ n.primeFactors.erase 2, 2 ^ Nat.count Nat.Prime p := by
      unfold a087207; rw [← Finset.add_sum_erase _ _ hm, show Nat.count Nat.Prime 2 = 0 by decide, pow_zero]
    rcases es (n.primeFactors.erase 2) (fun p hp => by
      rw [Finset.mem_erase] at hp; have := (Nat.prime_of_mem_primeFactors hp.2).two_le; omega) with ⟨t, ht⟩
    rw [hs, ht]; rcases h2 with ⟨q, rfl⟩; omega
  · rcases es n.primeFactors (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      have : p ≠ 2 := fun h => h2 (h ▸ Nat.dvd_of_mem_primeFactors hp); omega) with ⟨t, ht⟩
    have : a087207 n = t + t := ht; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288569.main := by
  refine ⟨fun k hk => ⟨by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; rw [tp k hk, show a087207 1 = 0 by simp [a087207]],
    fun s hs => by
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
      · simp
      · simp only [Function.iterate_one]; rw [tp k hk]; decide⟩,
    fun p hp ho => ?_, fun n t _ ho _ ⟨ht0, hne⟩ => ?_⟩
  · have hp2 : 2 < p := by have := hp.two_le; rcases ho with ⟨m, hm⟩; omega
    have hc := cp2 hp2
    refine ⟨by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; rw [ap p hp, tp _ hc, show a087207 1 = 0 by simp [a087207]],
      fun s hs => by
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
        · simp [hp.ne_zero]
        · simp only [Function.iterate_one]; rw [ap p hp]; exact pow_ne_zero _ (by decide)
        · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; rw [ap p hp, tp _ hc]; decide⟩
  · have ip : ∀ s : ℕ, (∀ r < s, a087207^[r] n ≠ 0) → (a087207^[s] n) % 2 = (n + s) % 2 := fun s => by
      induction s with | zero => intro _; simp | succ s ih =>
        intro hn; have hz := hn s (Nat.lt_succ_self s); have hp := ih fun r hr => hn r (Nat.lt_succ_of_lt hr)
        rw [Function.iterate_succ_apply', op _ (Nat.pos_of_ne_zero hz), hp]; omega
    have hp := ip t hne; rw [ht0] at hp; rcases ho with ⟨m, rfl⟩; rw [Nat.odd_iff]; omega
