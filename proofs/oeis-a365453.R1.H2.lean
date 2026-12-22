import OMAReductions.R_oeis_a365453_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

namespace OMA.A365453Aux
open OMA.S_oeis_a365453

private lemma seed : Extendable [] := by
  refine ⟨fun n => 2 ^ n, ?_, ?_⟩
  · refine ⟨fun n _ => pow_pos (by decide) _, ?_, ?_⟩
    · intro n _ m _ h
      exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) h
    · intro n hn
      have hd {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
          1 < Nat.gcd (2 ^ i) (2 ^ j) := by
        have h : 2 ∣ Nat.gcd (2 ^ i) (2 ^ j) := Nat.dvd_gcd
          (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega))
        have hpos := Nat.gcd_pos_of_pos_left (2 ^ j) (pow_pos (by decide : 0 < (2:ℕ)) i)
        have := Nat.le_of_dvd hpos h
        omega
      refine ⟨hd (by omega) (by omega), hd (by omega) (by positivity), ?_⟩
      intro h
      have : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      dsimp at h
      omega
  · simp

private lemma len (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

private lemma extend (k : ℕ) : Extendable (terms k) := by
  induction k with
  | zero => exact seed
  | succ k ih =>
    obtain ⟨f, hf, hval⟩ := ih
    have he : Extendable (terms k ++ [f (k+1)]) := by
      refine ⟨f, hf, ?_⟩
      intro i hi
      rw [List.length_append, len, List.length_singleton] at hi
      by_cases h : i < k
      · rw [List.getD_append _ _ _ _ (by simpa [len] using h)]
        exact hval i (by simpa [len] using h)
      · have hi' : i = k := by omega
        subst i
        simp [len]
    have hs : ({m : ℕ | Extendable (terms k ++ [m])} : Set ℕ).Nonempty :=
      ⟨f (k+1), he⟩
    exact Nat.sInf_mem hs

private lemma stable {n m i : ℕ} (h : n ≤ m) (hi : i < (terms n).length) :
    (terms m).getD i 0 = (terms n).getD i 0 := by
  have hp : ∃ l, terms m = terms n ++ l := by
    induction m, h using Nat.le_induction with
    | base => exact ⟨[], by simp⟩
    | succ m h ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨l ++ [sInf {x : ℕ | Extendable (terms m ++ [x])}],
        by rw [terms, hl, List.append_assoc]⟩
  obtain ⟨l, hl⟩ := hp
  rw [hl, List.getD_append _ _ _ _ hi]

private lemma val_eq (n : ℕ) (hn : 1 ≤ n) :
    ∃ f, Valid f ∧ f n = a n := by
  obtain ⟨f, hf, hv⟩ := extend n
  refine ⟨f, hf, ?_⟩
  have hlt : n-1 < (terms n).length := by rw [len]; omega
  have he : n - 1 + 1 = n := by omega
  simpa only [he, a] using hv (n-1) hlt

theorem positive : Set.MapsTo a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  intro n hn
  obtain ⟨f, hf, he⟩ := val_eq n hn
  have := hf.1 n hn
  change 1 ≤ a n
  omega

theorem injective : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro n hn m hm he
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  let k := max n m
  obtain ⟨f, hf, hv⟩ := extend k
  have hn' : n - 1 < (terms k).length := by rw [len]; dsimp [k]; omega
  have hm' : m - 1 < (terms k).length := by rw [len]; dsimp [k]; omega
  have hn1 := hv (n-1) hn'
  have hm1 := hv (m-1) hm'
  have hn'' : n-1+1 = n := by omega
  have hm'' : m-1+1 = m := by omega
  rw [hn''] at hn1
  rw [hm''] at hm1
  apply hf.2.1 hn hm
  rw [hn1, hm1, stable (le_max_left n m) (show n-1 < (terms n).length by rw [len]; omega),
    stable (le_max_right n m) (show m-1 < (terms m).length by rw [len]; omega)]
  exact he

end OMA.A365453Aux

theorem OMA.solution : OMA.R_oeis_a365453_R1.H2 := OMA.A365453Aux.injective
