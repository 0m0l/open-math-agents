import OMAReductions.R_oeis_a387790_R1

-- Step oeis-a387790.R1.H1: hypothesis H1 of reduction oeis-a387790.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 5340 ≤ n → n ≤ 8000 → ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ S i + S j + 2 * S k = n

/-! The first 62 primes are listed in `P` and identified with `Nat.nth Nat.Prime` by walking along
the list with an incremental prime count (trial division, proved equal to `Nat.Prime`); the
trial-division and counting helpers follow @mkahugu's earlier proofs. Hence `S i` is the sum of the
first `i` entries of `P`, and `Ls` lists `S 1, …, S 61`. For every `n` in the range a kernel search
loops over `S i` in `Ls` (largest first) and `S k` in `Ls` (smallest first, while `2 * S k + S i ≤ n`)
and tests whether `n - S i - 2 * S k` is in `Ls`, first with a bitmask of the values of `Ls` and then
by list membership; this runs in ten `decide` chunks. -/

namespace A387790H1

open OMA.S_oeis_a387790

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

/-- Trial-division primality test. -/
def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

/-- Number of primes in `[a, a + d)`. -/
def cr (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => cr a d + if ptest (a+d) then 1 else 0

lemma count_eq (a d : ℕ) : Nat.count Nat.Prime (a+d) = Nat.count Nat.Prime a + cr a d := by
  induction d with
  | zero => simp [cr]
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, ih, cr, add_assoc]
    congr 2
    by_cases h : Nat.Prime (a+d)
    · simp [h, (ptest_iff _).mpr h]
    · have : ptest (a+d) = false := by
        cases e : ptest (a+d)
        · rfl
        · exact absurd ((ptest_iff _).mp e) h
      simp [h, this]

/-- Walk along a list starting at `a`: each entry is prime, at least `a`, and no prime lies
between `a` and it; the walk then continues just after that entry. -/
def walk : List ℕ → ℕ → Bool
  | [], _ => true
  | p :: ps, a => decide (a ≤ p) && cr a (p - a) == 0 && ptest p && walk ps (p + 1)

lemma walk_nth : ∀ (ps : List ℕ) (a c : ℕ), walk ps a = true → Nat.count Nat.Prime a = c →
    ∀ k, k < ps.length → Nat.nth Nat.Prime (c + k) = ps.getD k 0 := by
  intro ps
  induction ps with
  | nil => intro a c _ _ k hk; simp at hk
  | cons p ps ih =>
    intro a c hw hc k hk
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    obtain ⟨⟨⟨hap, hcr⟩, hp⟩, hw⟩ := hw
    have hp' := (ptest_iff _).mp hp
    have hcp : Nat.count Nat.Prime p = c := by
      have := count_eq a (p - a)
      rw [Nat.add_sub_cancel' hap, hcr, hc] at this
      simpa using this
    cases k with
    | zero =>
      have := Nat.nth_count hp'
      rw [hcp] at this
      simpa using this
    | succ k =>
      have hc1 : Nat.count Nat.Prime (p + 1) = c + 1 := by
        rw [Nat.count_succ, hcp]; simp [hp']
      have := ih (p + 1) (c + 1) hw hc1 k (by simpa using hk)
      rw [show c + (k + 1) = c + 1 + k by omega, this]
      simp

/-- The first 62 primes. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
  ++ [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

lemma walkP : walk P 0 = true := by decide +kernel

lemma nthP (k : ℕ) (hk : k < 62) : Nat.nth Nat.Prime k = P.getD k 0 := by
  have := walk_nth P 0 0 walkP (by simp) k (by simpa [P] using hk)
  simpa using this

lemma S_eq : ∀ i, i ≤ 62 → S i = (P.take i).sum
  | 0, _ => by simp [S]
  | i + 1, h => by
    have hl : i < P.length := by simp [P]; omega
    rw [S, Finset.sum_range_succ, ← S, S_eq i (by omega), nthP i (by omega),
      List.sum_take_succ _ _ hl, List.getD_eq_getElem _ _ hl]

/-- `S 1, …, S 61`. -/
def Ls : List ℕ := [2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281, 328, 381, 440, 501, 568, 639, 712, 791, 874, 963, 1060, 1161, 1264, 1371, 1480, 1593, 1720, 1851, 1988, 2127, 2276, 2427, 2584, 2747, 2914, 3087, 3266, 3447, 3638, 3831, 4028, 4227, 4438, 4661, 4888, 5117, 5350,
  5589, 5830, 6081, 6338, 6601, 6870, 7141, 7418, 7699, 7982]

lemma Ls_eq : Ls = (List.range 61).map (fun i => (P.take (i + 1)).sum) := by decide +kernel

lemma mem_Ls (v : ℕ) (hv : v ∈ Ls) : ∃ i, 0 < i ∧ S i = v := by
  rw [Ls_eq, List.mem_map] at hv
  obtain ⟨i, hi, rfl⟩ := hv
  rw [List.mem_range] at hi
  exact ⟨i + 1, by omega, S_eq (i + 1) (by omega)⟩

/-- Bit `v` is set exactly for the values `v` in `Ls`. -/
def mask : ℕ := Ls.foldr (fun v m => m + 2 ^ v) 0

/-- Some `c` in the ascending list `l` has `2 * c + a ≤ n` and `n - 2 * c - a ∈ Ls`; the scan
stops at the first `c` with `2 * c + a > n`. -/
def inner (n a : ℕ) : List ℕ → Bool
  | [] => false
  | c :: cs => decide (2 * c + a ≤ n) &&
      ((mask >>> (n - 2 * c - a)) % 2 == 1 && Ls.contains (n - 2 * c - a) || inner n a cs)

lemma inner_sound (n a : ℕ) : ∀ l, inner n a l = true → ∃ c ∈ l, 2 * c + a ≤ n ∧ n - 2 * c - a ∈ Ls
  | [], h => by simp [inner] at h
  | c :: cs, h => by
    simp only [inner, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.contains_iff_mem] at h
    obtain ⟨hle, ⟨_, hm⟩ | h⟩ := h
    · exact ⟨c, List.mem_cons_self .., hle, hm⟩
    · obtain ⟨c', hc', h'⟩ := inner_sound n a cs h
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

/-- Search: `a` runs over `Ls` from the largest value down, `c` over `Ls` upwards. -/
def good (n : ℕ) : Bool := Ls.reverse.any (fun a => inner n a Ls)

lemma good_sound (n : ℕ) (h : good n = true) :
    ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ S i + S j + 2 * S k = n := by
  simp only [good, List.any_eq_true, List.mem_reverse] at h
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨c, hc, hle, hb⟩ := inner_sound n a Ls h
  obtain ⟨k, hk, rfl⟩ := mem_Ls c hc
  obtain ⟨i, hi, rfl⟩ := mem_Ls a ha
  obtain ⟨j, hj, hSj⟩ := mem_Ls _ hb
  exact ⟨i, j, k, hi, hj, hk, by omega⟩

/-- Chunk `q` covers `n = 5340 + 267 * q + t` for `t < 267`. -/
def chunk (q : ℕ) : Bool := (List.range 267).all (fun t => good (5340 + 267 * q + t))

lemma c0 : chunk 0 = true := by decide +kernel
lemma c1 : chunk 1 = true := by decide +kernel
lemma c2 : chunk 2 = true := by decide +kernel
lemma c3 : chunk 3 = true := by decide +kernel
lemma c4 : chunk 4 = true := by decide +kernel
lemma c5 : chunk 5 = true := by decide +kernel
lemma c6 : chunk 6 = true := by decide +kernel
lemma c7 : chunk 7 = true := by decide +kernel
lemma c8 : chunk 8 = true := by decide +kernel
lemma c9 : chunk 9 = true := by decide +kernel

lemma all_good (n : ℕ) (h1 : 5340 ≤ n) (h2 : n ≤ 8000) : good n = true := by
  have key : ∀ q, q < 10 → chunk q = true := by
    intro q hq
    interval_cases q
    exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
  have := key ((n - 5340) / 267) (by omega)
  rw [chunk, List.all_eq_true] at this
  have h := this ((n - 5340) % 267) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rwa [show 5340 + 267 * ((n - 5340) / 267) + (n - 5340) % 267 = n by omega] at h

end A387790H1

theorem OMA.solution : OMA.R_oeis_a387790_R1.H1 := by
  intro n h1 h2
  exact A387790H1.good_sound n (A387790H1.all_good n h1 h2)
