import OMAReductions.R_oeis_a066818_R1

-- Step oeis-a066818.R1.H1: hypothesis H1 of reduction oeis-a066818.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 2000 → ∃ k : ℕ, 0 < k ∧ (n + ∑ i ∈ Finset.range k, sg i).Prime
-- The trial-division and incremental Nat.count patterns follow @mkahugu's earlier proofs.
-- The first 51 Sophie Germain primes are pinned through Nat.nth_count: consecutive table entries are
-- Sophie Germain primes with none strictly between them. Then every n ≤ 2000 has a prime n + (prefix sum).

namespace OMA.A066818H1

open OMA.S_oeis_a066818

/-- The Sophie Germain predicate used by `sg`. -/
def SGP (p : ℕ) : Prop := p.Prime ∧ (2 * p + 1).Prime

/-- `tdiv n d f`: scanning at most `f` candidates from `d`, no `m ≥ d` with `m * m ≤ n` divides `n`. -/
def tdiv (n : ℕ) : ℕ → ℕ → Bool
  | d, 0 => decide (n < d * d)
  | d, f + 1 => if n < d * d then true else (n % d != 0) && tdiv n (d + 1) f

/-- Trial-division primality test. -/
def pb (n : ℕ) : Bool := decide (2 ≤ n) && tdiv n 2 n

theorem tdiv_sound (n : ℕ) : ∀ f d, tdiv n d f = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d h m hm hmm
    simp only [tdiv, decide_eq_true_eq] at h
    have := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d h m hm hmm
    unfold tdiv at h
    by_cases hlt : n < d * d
    · have := Nat.mul_le_mul hm hm
      omega
    · rw [if_neg hlt] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt2
      · rw [Nat.dvd_iff_mod_eq_zero]
        exact h.1
      · exact ih (d + 1) h.2 m hlt2 hmm

theorem pb_sound {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h.1, fun m hm hms => tdiv_sound n n 2 h.2 m hm (Nat.le_sqrt.mp hms)⟩

theorem tdiv_complete {n : ℕ} (hn : n.Prime) :
    ∀ f d, 2 ≤ d → n < (d + f) * (d + f) → tdiv n d f = true := by
  intro f
  induction f with
  | zero =>
    intro d _ h
    simpa [tdiv] using h
  | succ f ih =>
    intro d hd h
    unfold tdiv
    by_cases hlt : n < d * d
    · simp [hlt]
    · rw [if_neg hlt]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ih (d + 1) (by omega) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact h)⟩
      intro hmod
      rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
      · omega
      · have := Nat.mul_le_mul_left d hd
        omega

theorem pb_complete {n : ℕ} (hn : n.Prime) : pb n = true := by
  have h2 := hn.two_le
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h2, tdiv_complete hn n 2 le_rfl (by nlinarith)⟩

/-- Boolean Sophie Germain test. -/
def sgb (p : ℕ) : Bool := pb p && pb (2 * p + 1)

theorem sgb_iff (p : ℕ) : sgb p = true ↔ SGP p := by
  simp only [sgb, SGP, Bool.and_eq_true]
  exact ⟨fun h => ⟨pb_sound h.1, pb_sound h.2⟩, fun h => ⟨pb_complete h.1, pb_complete h.2⟩⟩

instance : DecidablePred SGP := fun p => decidable_of_iff _ (sgb_iff p)

/-- The first 51 Sophie Germain primes. -/
def tab : List ℕ := [2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419, 431, 443, 491, 509, 593, 641, 653, 659, 683, 719, 743, 761, 809, 911, 953, 1013, 1019, 1031, 1049, 1103, 1223, 1229, 1289, 1409, 1439, 1451, 1481, 1499, 1511]

/-- `b` is a Sophie Germain prime above `a`, with none strictly between. -/
def gapOK (a b : ℕ) : Bool := decide (a < b) && sgb b && (List.range' (a + 1) (b - a - 1)).all (fun m => !sgb m)

def chainOK : List ℕ → Bool
  | a :: b :: rest => gapOK a b && chainOK (b :: rest)
  | _ => true

theorem count_gap {a b : ℕ} (ha : SGP a) (h : gapOK a b = true) : Nat.count SGP b = Nat.count SGP a + 1 := by
  simp only [gapOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨hab, _⟩, hnone⟩ := h
  have hnot : ∀ m, a < m → m < b → ¬ SGP m := by
    intro m h1 h2 hm
    have := hnone m ⟨by omega, by omega⟩
    rw [(sgb_iff m).mpr hm] at this
    exact Bool.noConfusion this
  have key : ∀ j, a + 1 + j ≤ b → Nat.count SGP (a + 1 + j) = Nat.count SGP (a + 1) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [show a + 1 + (j + 1) = (a + 1 + j) + 1 by omega, Nat.count_succ, ih (by omega),
        if_neg (hnot _ (by omega) (by omega)), Nat.add_zero]
  have := key (b - a - 1) (by omega)
  rw [show a + 1 + (b - a - 1) = b by omega] at this
  rw [this, Nat.count_succ, if_pos ha]

theorem chain_count : ∀ (l : List ℕ) (a c : ℕ), SGP a → Nat.count SGP a = c → chainOK (a :: l) = true →
    ∀ i (h : i < (a :: l).length), SGP ((a :: l)[i]) ∧ Nat.count SGP ((a :: l)[i]) = c + i := by
  intro l
  induction l with
  | nil =>
    intro a c ha hc _ i h
    simp only [List.length_cons, List.length_nil] at h
    obtain rfl : i = 0 := by omega
    exact ⟨ha, hc⟩
  | cons b l ih =>
    intro a c ha hc hch i h
    simp only [chainOK, Bool.and_eq_true] at hch
    have hb : SGP b := by
      have := hch.1
      simp only [gapOK, Bool.and_eq_true] at this
      exact (sgb_iff b).mp this.1.2
    have hcb : Nat.count SGP b = c + 1 := by rw [count_gap ha hch.1, hc]
    rcases i with _ | j
    · exact ⟨ha, hc⟩
    · have := ih b (c + 1) hb hcb hch.2 j (by simpa using h)
      simpa [show c + 1 + j = c + (j + 1) by omega] using this

theorem chain_tab : chainOK tab = true := by decide +kernel

theorem sg_tab : ∀ i (h : i < tab.length), sg i = tab[i] := by
  intro i h
  have hc0 : Nat.count SGP 2 = 0 := by
    simp [Nat.count_succ, SGP, Nat.not_prime_zero, Nat.not_prime_one]
  have := chain_count tab.tail 2 0 ⟨Nat.prime_two, by norm_num⟩ hc0 chain_tab i h
  rw [Nat.zero_add] at this
  have e := Nat.nth_count this.1
  rw [this.2] at e
  exact e

/-- `preL[k] = tab[0] + ... + tab[k-1]` for `k ≤ 51`. -/
def preL : List ℕ := [0, 2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566,
  5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946]

theorem pre_ok : ((List.range 51).all fun k => preL.getD (k + 1) 0 == preL.getD k 0 + tab.getD k 0) = true := by
  decide +kernel

theorem sum_sg : ∀ k, k ≤ 51 → ∑ i ∈ Finset.range k, sg i = preL.getD k 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h1 := List.all_eq_true.mp pre_ok k (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h1
    have hl : k < tab.length := by simp [tab]; omega
    rw [Finset.sum_range_succ, ih (by omega), h1, sg_tab k hl, List.getD_eq_getElem _ _ hl]

/-- Checks that every `n` in `[lo, lo + 250)` has a prime `n + preL[k]` with `1 ≤ k ≤ 51`. -/
def W (lo : ℕ) : Bool := (List.range' lo 250).all fun n => (List.range' 1 51).any fun k => pb (n + preL.getD k 0)

theorem W_of {lo n : ℕ} (hw : W lo = true) (h1 : lo ≤ n) (h2 : n < lo + 250) :
    ∃ k, 0 < k ∧ (n + ∑ i ∈ Finset.range k, sg i).Prime := by
  have := List.all_eq_true.mp hw n (List.mem_range'_1.mpr ⟨h1, h2⟩)
  obtain ⟨k, hk, hp⟩ := List.any_eq_true.mp this
  rw [List.mem_range'_1] at hk
  exact ⟨k, by omega, by rw [sum_sg k (by omega)]; exact pb_sound hp⟩

theorem W1 : W 1 = true := by decide +kernel
theorem W2 : W 251 = true := by decide +kernel
theorem W3 : W 501 = true := by decide +kernel
theorem W4 : W 751 = true := by decide +kernel
theorem W5 : W 1001 = true := by decide +kernel
theorem W6 : W 1251 = true := by decide +kernel
theorem W7 : W 1501 = true := by decide +kernel
theorem W8 : W 1751 = true := by decide +kernel

end OMA.A066818H1

theorem OMA.solution : OMA.R_oeis_a066818_R1.H1 := by
  open OMA.A066818H1 in
  intro n hn hle
  by_cases a1 : n < 251
  · exact W_of W1 (by omega) a1
  by_cases a2 : n < 501
  · exact W_of W2 (by omega) a2
  by_cases a3 : n < 751
  · exact W_of W3 (by omega) a3
  by_cases a4 : n < 1001
  · exact W_of W4 (by omega) a4
  by_cases a5 : n < 1251
  · exact W_of W5 (by omega) a5
  by_cases a6 : n < 1501
  · exact W_of W6 (by omega) a6
  by_cases a7 : n < 1751
  · exact W_of W7 (by omega) a7
  exact W_of W8 (by omega) (by omega)
