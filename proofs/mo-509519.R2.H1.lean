import OMAReductions.R_mo_509519_R2

-- Step H1 of reductions/mo-509519.R2.lean (reduction PR #301413 by @bigdegenenergy).

/-! Proof of the bounded step `H1` (own argument, proverW46): a kernel-checked table of the first
170 primes (trial division by `2..31`, exact below `1024`; consecutive table entries have no prime
between them), identified with `Nat.nth Nat.Prime` by induction through a successor lemma
(`Nat.nth_strictMono`, `Nat.nth_count`); then a finite check over the 166 indices with
`3 < p_i ≤ 1000`: either the next gap is at most the current one, or an earlier gap is at least as
large (so `i` is not a record). -/

namespace OMA.W46Gap

/-- Trial division by `2, …, 31`; agrees with primality below `1024`. -/
def isP (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 30).all (fun d => decide (n < d * d) || n % d != 0)

theorem isP_prime {n : ℕ} (hn : n < 1024) (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
  have hm32 : m < 32 := by nlinarith
  have hmem : m ∈ List.range' 2 30 := by
    rw [List.mem_range'_1]; omega
  rcases hall m hmem with h | h
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

theorem prime_isP {n : ℕ} (h : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨h.two_le, fun d hd => ?_⟩
  rw [List.mem_range'_1] at hd
  by_cases hdd : n < d * d
  · exact Or.inl hdd
  · right
    intro hmod
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    exact (Nat.prime_def_le_sqrt.mp h).2 d (by omega) (Nat.le_sqrt.mpr (by omega)) hdvd

/-- Consecutive entries: the second is a prime below `1024`, larger, with no prime in between. -/
def chain : List ℕ → Bool
  | a :: b :: t =>
      (isP b && decide (b < 1024) && decide (a < b) &&
        (List.range (b - a - 1)).all (fun d => !isP (a + 1 + d))) && chain (b :: t)
  | _ => true

theorem chain_spec : ∀ (l : List ℕ), chain l = true → ∀ k, k + 1 < l.length →
    isP (l.getD (k + 1) 0) = true ∧ l.getD (k + 1) 0 < 1024 ∧ l.getD k 0 < l.getD (k + 1) 0 ∧
    ∀ d < l.getD (k + 1) 0 - l.getD k 0 - 1, isP (l.getD k 0 + 1 + d) = false
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | a :: b :: t, h, k, hk => by
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hb, hb1024⟩, hab⟩, hgap⟩, hrest⟩ := h
    cases k with
    | zero => exact ⟨hb, hb1024, hab, hgap⟩
    | succ k =>
      have hk' : k + 1 < (b :: t).length := by simp at hk ⊢; omega
      exact chain_spec (b :: t) hrest k hk'

theorem step {k a b : ℕ} (ha : Nat.nth Nat.Prime k = a) (hb : b.Prime) (hab : a < b)
    (hgap : ∀ x, a < x → x < b → ¬ x.Prime) : Nat.nth Nat.Prime (k + 1) = b := by
  have hinf := Nat.infinite_setOfPred_prime
  have hc := Nat.prime_nth_prime (k + 1)
  have hlt : a < Nat.nth Nat.Prime (k + 1) := by
    rw [← ha]; exact Nat.nth_strictMono hinf (Nat.lt_succ_self k)
  have hge : b ≤ Nat.nth Nat.Prime (k + 1) := by
    by_contra h
    exact hgap _ hlt (Nat.lt_of_not_le h) hc
  rcases hge.lt_or_eq with h | h
  · exfalso
    have hbn := Nat.nth_count hb
    have h1 : k < Nat.count Nat.Prime b := (Nat.nth_lt_nth hinf).mp (by rw [hbn, ha]; exact hab)
    have h2 : Nat.count Nat.Prime b < k + 1 := (Nat.nth_lt_nth hinf).mp (by rw [hbn]; exact h)
    omega
  · exact h.symm

set_option maxRecDepth 10000 in
/-- The first 170 primes. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013]

set_option maxRecDepth 10000 in
theorem L_length : L.length = 170 := rfl

theorem L_chain : chain L = true := by decide +kernel

theorem table : ∀ k, k < 170 → Nat.nth Nat.Prime k = L.getD k 0
  | 0, _ => by rw [Nat.nth_prime_zero_eq_two]; rfl
  | k + 1, hk => by
    have ih := table k (by omega)
    obtain ⟨hb, hb1024, hab, hgap⟩ := chain_spec L L_chain k (by rw [L_length]; omega)
    refine step ih (isP_prime hb1024 hb) hab (fun x hax hxb hx => ?_)
    have h := hgap (x - L.getD k 0 - 1) (by omega)
    rw [show L.getD k 0 + 1 + (x - L.getD k 0 - 1) = x by omega, prime_isP hx] at h
    exact absurd h (by decide)

theorem final : ∀ i < 168, 3 < L.getD i 0 →
    L.getD (i + 2) 0 - L.getD (i + 1) 0 ≤ L.getD (i + 1) 0 - L.getD i 0 ∨
    ∃ j < i, L.getD (i + 1) 0 - L.getD i 0 ≤ L.getD (j + 1) 0 - L.getD j 0 := by
  decide +kernel

end OMA.W46Gap

theorem OMA.solution : OMA.R_mo_509519_R2.H1 := by
  intro i hp3 hp1000 hrec
  have hinf := Nat.infinite_setOfPred_prime
  have hi : i < 168 := by
    by_contra h
    have h1 : Nat.nth Nat.Prime 168 ≤ Nat.nth Nat.Prime i :=
      (Nat.nth_le_nth hinf).mpr (Nat.le_of_not_lt h)
    rw [OMA.W46Gap.table 168 (by norm_num)] at h1
    have h1009 : OMA.W46Gap.L.getD 168 0 = 1009 := rfl
    omega
  have hg : ∀ j, j < 169 → OMA.S_mo_509519.gap j =
      OMA.W46Gap.L.getD (j + 1) 0 - OMA.W46Gap.L.getD j 0 := by
    intro j hj
    simp only [OMA.S_mo_509519.gap]
    rw [OMA.W46Gap.table j (by omega), OMA.W46Gap.table (j + 1) (by omega)]
  rw [OMA.W46Gap.table i (by omega)] at hp3
  rcases OMA.W46Gap.final i hi hp3 with h | ⟨j, hj, hle⟩
  · rw [hg i (by omega), hg (i + 1) (by omega)]
    exact h
  · exfalso
    have := hrec j hj
    rw [hg j (by omega), hg i (by omega)] at this
    omega
