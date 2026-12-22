import OMAReductions.R_oeis_a239617_R1

-- Step oeis-a239617.R1.H1: a(n) > 0 for 4 < n ≤ 3000.
-- Primality by trial division (proved equivalent to `Nat.Prime`), prime counts by a running count.
-- Every n uses some p from a fixed list G of 26 primes with pi(2p) - pi(p) prime; the kernel finds
-- for each n a p in G with 2n - p prime.

namespace A239617Step

open OMA.S_oeis_a239617

/-- Trial division: `true` once `d * d > n`, `false` if a divisor `d` is found or fuel runs out. -/
def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => Nat.blt n (d * d) || (Nat.blt 0 (n % d) && td n k (d + 1))

def isPr (n : ℕ) : Bool := Nat.ble 2 n && td n n 2

theorem td_sound (n : ℕ) : ∀ k d, td n k d = true → ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro k
  induction k with
  | zero => intro d h; simp [td] at h
  | succ k ih =>
    intro d h e hde hen
    simp only [td, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · omega
      · exact ih (d + 1) h2 e hlt hen

theorem td_complete (n : ℕ) : ∀ k d, (∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0) →
    n < (d + k) * (d + k) → td n (k + 1) d = true := by
  intro k
  induction k with
  | zero => intro d _ h; simp [td, Nat.blt_eq]; simpa using h
  | succ k ih =>
    intro d hd h
    rw [td]
    simp only [Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hdd : n < d * d
    · exact Or.inl hdd
    · refine Or.inr ⟨Nat.pos_of_ne_zero (hd d le_rfl (by omega)), ih (d + 1) (fun e he => hd e (by omega)) ?_⟩
      rw [show d + 1 + k = d + (k + 1) by omega]; exact h

theorem isPr_iff (n : ℕ) : isPr n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPr, Bool.and_eq_true, Nat.ble_eq] at h
    by_contra hp
    have hn1 : n ≠ 1 := by omega
    have hmp := Nat.minFac_prime hn1
    have h2 := hmp.two_le
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    exact td_sound n n 2 h.2 n.minFac h2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    have h2 := hp.two_le
    simp only [isPr, Bool.and_eq_true, Nat.ble_eq]
    refine ⟨h2, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine td_complete _ k 2 ?_ (by nlinarith)
    intro e he hen hmod
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h
    · omega
    · subst h; nlinarith

def cnt : ℕ → ℕ
  | 0 => 0
  | m + 1 => cnt m + if isPr m then 1 else 0

theorem cnt_eq : ∀ m, cnt m = Nat.count Nat.Prime m
  | 0 => rfl
  | m + 1 => by
    rw [cnt, Nat.count_succ, cnt_eq m]
    by_cases h : isPr m = true
    · rw [if_pos h, if_pos ((isPr_iff m).mp h)]
    · rw [if_neg h, if_neg (fun hp => h ((isPr_iff m).mpr hp))]

theorem pc_eq (x : ℕ) : Nat.primeCounting x = cnt (x + 1) := by
  rw [cnt_eq]; rfl

def G : List ℕ := [7, 11, 13, 23, 31, 53, 59, 67, 73, 97, 103, 107, 127, 131, 251, 263, 379, 383, 409, 443, 449, 463, 487, 491, 499, 1009]

def good (p : ℕ) : Bool := isPr p && isPr (cnt (2 * p + 1) - cnt (p + 1))

set_option maxRecDepth 100000 in
theorem G_ok : G.all good = true := by decide +kernel

def chk (n : ℕ) : Bool := G.any (fun p => Nat.blt p (2 * n) && isPr (2 * n - p))

theorem chk_sound (n : ℕ) (h : chk n = true) : ∃ t : ℕ × ℕ, P n t.1 t.2 := by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  have hg := List.all_eq_true.mp G_ok p hp
  simp only [good, Bool.and_eq_true] at hg
  refine ⟨(p, 2 * n - p), by simp only; omega, (isPr_iff _).mp hg.1, (isPr_iff _).mp h.2, ?_⟩
  simp only
  rw [pc_eq, pc_eq]
  exact (isPr_iff _).mp hg.2

set_option maxRecDepth 100000 in
theorem all_ok : (List.range 2996).all (fun i => chk (i + 5)) = true := by decide +kernel

theorem fin (n : ℕ) : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  apply (Finset.finite_toSet (Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1))).subset
  rintro ⟨x, y⟩ ⟨h, -⟩
  dsimp only at h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
  omega

end A239617Step

open OMA.S_oeis_a239617 A239617Step in
theorem OMA.solution : OMA.R_oeis_a239617_R1.H1 := by
  intro n h1 h2
  unfold a
  rw [Set.ncard_pos (fin n)]
  have := List.all_eq_true.mp all_ok (n - 5) (List.mem_range.mpr (by omega))
  rw [show n - 5 + 5 = n by omega] at this
  exact chk_sound n this
