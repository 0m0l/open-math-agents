import OMAReductions.R_oeis_a247097_R1

-- Step oeis-a247097.R1.H1: hypothesis H1 of reduction oeis-a247097.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 3000 → ∃ m : ℕ, 0 < m ∧ (Nat.nth Nat.Prime (n - 1) + m).Prime ∧ (Nat.nth Nat.Prime n + m).Prime

-- Method: `primeB` is trial division, proved equal to `Nat.Prime` below 40000 (soundness via `Nat.minFac_sq_le_self`;
-- the trial-division soundness proof follows @prathameshnium's proofs/oeis-a249061.R1.H1.lean). `walk` scans 4 ≤ x < 27458, tracking c = `Nat.count Nat.Prime x` and the last prime q
-- below x, so `Nat.nth Nat.Prime (c - 1) = q` and `Nat.nth Nat.Prime c = x` at each prime x (`Nat.nth_count`).
-- At each prime x with c ≥ 2 the kernel searches for m ≥ 1 with q + m and x + m both passing `primeB`.
-- `noDiv`, `srch` and `walk` are written with `Nat.rec` directly, and the scan runs in 28 `PLift` +
-- `decide +kernel` blocks, following @Genbox's trick from proofs/OeisA111291.colton_conjecture.R1.H1.lean.

namespace OMA.A247097H1

/-- `noDiv p f`, applied to a start divisor, is true when no divisor at least that start whose square is at most `p`
divides `p`; `f` is the divisor budget. -/
def noDiv (p f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun d => Nat.blt p (d * d))
    (fun _ ih d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else ih (d + 1)) f

/-- Trial-division primality test for `p`, with divisors up to 200 (exact below 40000). -/
def primeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 198 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero =>
    intro d h m hdm hmm _
    change Nat.blt p (d * d) = true at h
    rw [Nat.blt_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ f ih =>
    intro d h m hdm hmm hdiv
    change (if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)) = true at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem noDiv_complete (p : ℕ) : ∀ f d, (∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) →
    p < (d + f) * (d + f) → noDiv p f d = true := by
  intro f
  induction f with
  | zero =>
    intro d _ hlt
    change Nat.blt p (d * d) = true
    rw [Nat.blt_eq]
    simpa using hlt
  | succ f ih =>
    intro d hnd hlt
    change (if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)) = true
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [if_pos h1]
    · rw [if_neg h1]
      have hdd : d * d ≤ p := by rw [Nat.blt_eq] at h1; omega
      have h2 : ¬ Nat.beq (p % d) 0 = true := by
        rw [Nat.beq_eq]; intro h0; exact hnd d le_rfl hdd (Nat.dvd_of_mod_eq_zero h0)
      rw [if_neg h2]
      apply ih (d + 1)
      · intro m hm; exact hnd m (by omega)
      · have : d + 1 + f = d + (f + 1) := by omega
        rw [this]; exact hlt

theorem primeB_sound (p : ℕ) (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 198 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

theorem primeB_complete (p : ℕ) (hp : p.Prime) (hb : p < 40000) : primeB p = true := by
  simp only [primeB, Bool.and_eq_true, Nat.ble_eq]
  refine ⟨hp.two_le, noDiv_complete p 198 2 ?_ (by omega)⟩
  intro m hm hmm hdiv
  rcases hp.eq_one_or_self_of_dvd m hdiv with h | h
  · omega
  · subst h
    have h2 := hp.two_le
    have : m * 2 ≤ m * m := Nat.mul_le_mul_left m hm
    omega

theorem primeB_iff (p : ℕ) (hb : p < 40000) : primeB p = true ↔ p.Prime :=
  ⟨primeB_sound p, fun hp => primeB_complete p hp hb⟩

/-- `cntB a`, applied to a length, counts the `primeB` hits among that many numbers starting at `a`. -/
def cntB (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => cntB a l + if primeB (a + l) then 1 else 0

theorem count_add_cntB (a : ℕ) : ∀ l, a + l ≤ 40000 → Nat.count Nat.Prime (a + l) = Nat.count Nat.Prime a + cntB a l := by
  intro l
  induction l with
  | zero => intro _; simp [cntB]
  | succ l ih =>
    intro hb
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), cntB, Nat.add_assoc]
    congr 1
    by_cases hpr : (a + l).Prime
    · rw [if_pos hpr, if_pos ((primeB_iff _ (by omega)).mpr hpr)]
    · rw [if_neg hpr, if_neg (fun h => hpr ((primeB_iff _ (by omega)).mp h))]

/-- `srch q x f`, applied to a start value, is true when some shift, at least that start and less than it plus `f`,
added to both `q` and `x` gives two numbers passing `primeB`. -/
def srch (q x f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih m => (primeB (q + m) && primeB (x + m)) || ih (m + 1)) f

theorem srch_sound (q x : ℕ) : ∀ f m, srch q x f m = true → ∃ m', m ≤ m' ∧ (q + m').Prime ∧ (x + m').Prime := by
  intro f
  induction f with
  | zero => intro m h; exact absurd (show false = true from h) Bool.false_ne_true
  | succ f ih =>
    intro m h
    change ((primeB (q + m) && primeB (x + m)) || srch q x f (m + 1)) = true at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨m, le_rfl, primeB_sound _ h1, primeB_sound _ h2⟩
    · obtain ⟨m', hm, h1, h2⟩ := ih (m + 1) h
      exact ⟨m', by omega, h1, h2⟩

/-- `walk c' q' l`, applied to a start number, a running count and a last prime, scans `l` numbers from the start.
At each `primeB` hit, while the running count is at least 2, it needs a witness from `srch`; at the end the running
count and last prime must equal `c'` and `q'`. -/
def walk (c' q' l : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ c q => Nat.beq c c' && Nat.beq q q')
    (fun _ ih x c q => if primeB x then (Nat.blt c 2 || srch q x 600 1) && ih (x + 1) (c + 1) x
      else ih (x + 1) c q) l

theorem walk_sound (c' q' : ℕ) : ∀ l x c q, walk c' q' l x c q = true → Nat.count Nat.Prime x = c →
    (1 ≤ c → Nat.nth Nat.Prime (c - 1) = q) → x + l ≤ 40000 →
    Nat.count Nat.Prime (x + l) = c' ∧ (1 ≤ c' → Nat.nth Nat.Prime (c' - 1) = q') ∧
    ∀ b, x ≤ b → b < x + l → b.Prime → 2 ≤ Nat.count Nat.Prime b →
      ∃ m, 0 < m ∧ (Nat.nth Nat.Prime (Nat.count Nat.Prime b - 1) + m).Prime ∧
        (Nat.nth Nat.Prime (Nat.count Nat.Prime b) + m).Prime := by
  intro l
  induction l with
  | zero =>
    intro x c q hw hc hq _
    change (Nat.beq c c' && Nat.beq q q') = true at hw
    simp only [Bool.and_eq_true, Nat.beq_eq] at hw
    obtain ⟨h1, h2⟩ := hw
    subst h1; subst h2
    exact ⟨hc, hq, fun b h1 h2 => by omega⟩
  | succ l ih =>
    intro x c q hw hc hq hb
    change (if primeB x then (Nat.blt c 2 || srch q x 600 1) && walk c' q' l (x + 1) (c + 1) x
      else walk c' q' l (x + 1) c q) = true at hw
    split_ifs at hw with hp
    · rw [Bool.and_eq_true] at hw
      obtain ⟨hs, hw⟩ := hw
      have hxP := primeB_sound x hp
      have hc1 : Nat.count Nat.Prime (x + 1) = c + 1 := by rw [Nat.count_succ, if_pos hxP, hc]
      have hq1 : 1 ≤ c + 1 → Nat.nth Nat.Prime (c + 1 - 1) = x := fun _ => by
        rw [Nat.add_sub_cancel, ← hc]; exact Nat.nth_count hxP
      obtain ⟨h1, h2, h3⟩ := ih (x + 1) (c + 1) x hw hc1 hq1 (by omega)
      refine ⟨by rw [show x + (l + 1) = x + 1 + l by omega]; exact h1, h2, ?_⟩
      intro b hxb hbl hbP hb2
      rcases Nat.eq_or_lt_of_le hxb with e | e
      · subst e
        simp only [Bool.or_eq_true, Nat.blt_eq] at hs
        rcases hs with h | h
        · omega
        · obtain ⟨m, hm1, hm2, hm3⟩ := srch_sound q x 600 1 h
          refine ⟨m, by omega, ?_, ?_⟩
          · rw [hc, hq (by omega)]; exact hm2
          · rw [Nat.nth_count hbP]; exact hm3
      · exact h3 b (by omega) (by omega) hbP hb2
    · have hxP : ¬ x.Prime := fun h => hp ((primeB_iff x (by omega)).mpr h)
      have hc1 : Nat.count Nat.Prime (x + 1) = c := by rw [Nat.count_succ, if_neg hxP, hc, Nat.add_zero]
      obtain ⟨h1, h2, h3⟩ := ih (x + 1) c q hw hc1 hq (by omega)
      refine ⟨by rw [show x + (l + 1) = x + 1 + l by omega]; exact h1, h2, ?_⟩
      intro b hxb hbl hbP hb2
      rcases Nat.eq_or_lt_of_le hxb with e | e
      · subst e; exact absurd hbP hxP
      · exact h3 b (by omega) (by omega) hbP hb2

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 4 to 999 (@Genbox's `PLift` trick). -/
def walk0 : PLift (walk 168 997 996 4 2 3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 1000 to 1999 (@Genbox's `PLift` trick). -/
def walk1 : PLift (walk 303 1999 1000 1000 168 997 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 2000 to 2999 (@Genbox's `PLift` trick). -/
def walk2 : PLift (walk 430 2999 1000 2000 303 1999 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 3000 to 3999 (@Genbox's `PLift` trick). -/
def walk3 : PLift (walk 550 3989 1000 3000 430 2999 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 4000 to 4999 (@Genbox's `PLift` trick). -/
def walk4 : PLift (walk 669 4999 1000 4000 550 3989 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 5000 to 5999 (@Genbox's `PLift` trick). -/
def walk5 : PLift (walk 783 5987 1000 5000 669 4999 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 6000 to 6999 (@Genbox's `PLift` trick). -/
def walk6 : PLift (walk 900 6997 1000 6000 783 5987 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 7000 to 7999 (@Genbox's `PLift` trick). -/
def walk7 : PLift (walk 1007 7993 1000 7000 900 6997 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 8000 to 8999 (@Genbox's `PLift` trick). -/
def walk8 : PLift (walk 1117 8999 1000 8000 1007 7993 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 9000 to 9999 (@Genbox's `PLift` trick). -/
def walk9 : PLift (walk 1229 9973 1000 9000 1117 8999 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 10000 to 10999 (@Genbox's `PLift` trick). -/
def walk10 : PLift (walk 1335 10993 1000 10000 1229 9973 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 11000 to 11999 (@Genbox's `PLift` trick). -/
def walk11 : PLift (walk 1438 11987 1000 11000 1335 10993 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 12000 to 12999 (@Genbox's `PLift` trick). -/
def walk12 : PLift (walk 1547 12983 1000 12000 1438 11987 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 13000 to 13999 (@Genbox's `PLift` trick). -/
def walk13 : PLift (walk 1652 13999 1000 13000 1547 12983 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 14000 to 14999 (@Genbox's `PLift` trick). -/
def walk14 : PLift (walk 1754 14983 1000 14000 1652 13999 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 15000 to 15999 (@Genbox's `PLift` trick). -/
def walk15 : PLift (walk 1862 15991 1000 15000 1754 14983 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 16000 to 16999 (@Genbox's `PLift` trick). -/
def walk16 : PLift (walk 1960 16993 1000 16000 1862 15991 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 17000 to 17999 (@Genbox's `PLift` trick). -/
def walk17 : PLift (walk 2064 17989 1000 17000 1960 16993 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 18000 to 18999 (@Genbox's `PLift` trick). -/
def walk18 : PLift (walk 2158 18979 1000 18000 2064 17989 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 19000 to 19999 (@Genbox's `PLift` trick). -/
def walk19 : PLift (walk 2262 19997 1000 19000 2158 18979 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 20000 to 20999 (@Genbox's `PLift` trick). -/
def walk20 : PLift (walk 2360 20983 1000 20000 2262 19997 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 21000 to 21999 (@Genbox's `PLift` trick). -/
def walk21 : PLift (walk 2464 21997 1000 21000 2360 20983 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 22000 to 22999 (@Genbox's `PLift` trick). -/
def walk22 : PLift (walk 2564 22993 1000 22000 2464 21997 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 23000 to 23999 (@Genbox's `PLift` trick). -/
def walk23 : PLift (walk 2668 23993 1000 23000 2564 22993 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 24000 to 24999 (@Genbox's `PLift` trick). -/
def walk24 : PLift (walk 2762 24989 1000 24000 2668 23993 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 25000 to 25999 (@Genbox's `PLift` trick). -/
def walk25 : PLift (walk 2860 25999 1000 25000 2762 24989 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 26000 to 26999 (@Genbox's `PLift` trick). -/
def walk26 : PLift (walk 2961 26993 1000 26000 2860 25999 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Kernel check of the scan of the numbers from 27000 to 27457 (@Genbox's `PLift` trick). -/
def walk27 : PLift (walk 3001 27457 458 27000 2961 26993 = true) := ⟨by decide +kernel⟩

theorem count_four : Nat.count Nat.Prime 4 = 2 := by
  rw [show (4 : ℕ) = 0 + 4 from rfl, count_add_cntB 0 4 (by omega)]
  decide +kernel

theorem count_three : Nat.count Nat.Prime 3 = 1 := by
  rw [show (3 : ℕ) = 0 + 3 from rfl, count_add_cntB 0 3 (by omega)]
  decide +kernel

theorem nth_one : Nat.nth Nat.Prime 1 = 3 := by
  rw [← count_three]; exact Nat.nth_count Nat.prime_three

theorem scan : Nat.count Nat.Prime 27458 = 3001 ∧ ∀ b, 4 ≤ b → b < 27458 → b.Prime → 2 ≤ Nat.count Nat.Prime b →
    ∃ m, 0 < m ∧ (Nat.nth Nat.Prime (Nat.count Nat.Prime b - 1) + m).Prime ∧
      (Nat.nth Nat.Prime (Nat.count Nat.Prime b) + m).Prime := by
  obtain ⟨a0, b0, g0⟩ := walk_sound 168 997 996 4 2 3 walk0.down count_four (fun _ => nth_one) (by omega)
  obtain ⟨a1, b1, g1⟩ := walk_sound 303 1999 1000 1000 168 997 walk1.down a0 b0 (by omega)
  obtain ⟨a2, b2, g2⟩ := walk_sound 430 2999 1000 2000 303 1999 walk2.down a1 b1 (by omega)
  obtain ⟨a3, b3, g3⟩ := walk_sound 550 3989 1000 3000 430 2999 walk3.down a2 b2 (by omega)
  obtain ⟨a4, b4, g4⟩ := walk_sound 669 4999 1000 4000 550 3989 walk4.down a3 b3 (by omega)
  obtain ⟨a5, b5, g5⟩ := walk_sound 783 5987 1000 5000 669 4999 walk5.down a4 b4 (by omega)
  obtain ⟨a6, b6, g6⟩ := walk_sound 900 6997 1000 6000 783 5987 walk6.down a5 b5 (by omega)
  obtain ⟨a7, b7, g7⟩ := walk_sound 1007 7993 1000 7000 900 6997 walk7.down a6 b6 (by omega)
  obtain ⟨a8, b8, g8⟩ := walk_sound 1117 8999 1000 8000 1007 7993 walk8.down a7 b7 (by omega)
  obtain ⟨a9, b9, g9⟩ := walk_sound 1229 9973 1000 9000 1117 8999 walk9.down a8 b8 (by omega)
  obtain ⟨a10, b10, g10⟩ := walk_sound 1335 10993 1000 10000 1229 9973 walk10.down a9 b9 (by omega)
  obtain ⟨a11, b11, g11⟩ := walk_sound 1438 11987 1000 11000 1335 10993 walk11.down a10 b10 (by omega)
  obtain ⟨a12, b12, g12⟩ := walk_sound 1547 12983 1000 12000 1438 11987 walk12.down a11 b11 (by omega)
  obtain ⟨a13, b13, g13⟩ := walk_sound 1652 13999 1000 13000 1547 12983 walk13.down a12 b12 (by omega)
  obtain ⟨a14, b14, g14⟩ := walk_sound 1754 14983 1000 14000 1652 13999 walk14.down a13 b13 (by omega)
  obtain ⟨a15, b15, g15⟩ := walk_sound 1862 15991 1000 15000 1754 14983 walk15.down a14 b14 (by omega)
  obtain ⟨a16, b16, g16⟩ := walk_sound 1960 16993 1000 16000 1862 15991 walk16.down a15 b15 (by omega)
  obtain ⟨a17, b17, g17⟩ := walk_sound 2064 17989 1000 17000 1960 16993 walk17.down a16 b16 (by omega)
  obtain ⟨a18, b18, g18⟩ := walk_sound 2158 18979 1000 18000 2064 17989 walk18.down a17 b17 (by omega)
  obtain ⟨a19, b19, g19⟩ := walk_sound 2262 19997 1000 19000 2158 18979 walk19.down a18 b18 (by omega)
  obtain ⟨a20, b20, g20⟩ := walk_sound 2360 20983 1000 20000 2262 19997 walk20.down a19 b19 (by omega)
  obtain ⟨a21, b21, g21⟩ := walk_sound 2464 21997 1000 21000 2360 20983 walk21.down a20 b20 (by omega)
  obtain ⟨a22, b22, g22⟩ := walk_sound 2564 22993 1000 22000 2464 21997 walk22.down a21 b21 (by omega)
  obtain ⟨a23, b23, g23⟩ := walk_sound 2668 23993 1000 23000 2564 22993 walk23.down a22 b22 (by omega)
  obtain ⟨a24, b24, g24⟩ := walk_sound 2762 24989 1000 24000 2668 23993 walk24.down a23 b23 (by omega)
  obtain ⟨a25, b25, g25⟩ := walk_sound 2860 25999 1000 25000 2762 24989 walk25.down a24 b24 (by omega)
  obtain ⟨a26, b26, g26⟩ := walk_sound 2961 26993 1000 26000 2860 25999 walk26.down a25 b25 (by omega)
  obtain ⟨a27, b27, g27⟩ := walk_sound 3001 27457 458 27000 2961 26993 walk27.down a26 b26 (by omega)
  refine ⟨a27, fun b h1 h2 hp hc => ?_⟩
  by_cases e0 : b < 1000
  · exact g0 b h1 (by omega) hp hc
  by_cases e1 : b < 2000
  · exact g1 b (by omega) (by omega) hp hc
  by_cases e2 : b < 3000
  · exact g2 b (by omega) (by omega) hp hc
  by_cases e3 : b < 4000
  · exact g3 b (by omega) (by omega) hp hc
  by_cases e4 : b < 5000
  · exact g4 b (by omega) (by omega) hp hc
  by_cases e5 : b < 6000
  · exact g5 b (by omega) (by omega) hp hc
  by_cases e6 : b < 7000
  · exact g6 b (by omega) (by omega) hp hc
  by_cases e7 : b < 8000
  · exact g7 b (by omega) (by omega) hp hc
  by_cases e8 : b < 9000
  · exact g8 b (by omega) (by omega) hp hc
  by_cases e9 : b < 10000
  · exact g9 b (by omega) (by omega) hp hc
  by_cases e10 : b < 11000
  · exact g10 b (by omega) (by omega) hp hc
  by_cases e11 : b < 12000
  · exact g11 b (by omega) (by omega) hp hc
  by_cases e12 : b < 13000
  · exact g12 b (by omega) (by omega) hp hc
  by_cases e13 : b < 14000
  · exact g13 b (by omega) (by omega) hp hc
  by_cases e14 : b < 15000
  · exact g14 b (by omega) (by omega) hp hc
  by_cases e15 : b < 16000
  · exact g15 b (by omega) (by omega) hp hc
  by_cases e16 : b < 17000
  · exact g16 b (by omega) (by omega) hp hc
  by_cases e17 : b < 18000
  · exact g17 b (by omega) (by omega) hp hc
  by_cases e18 : b < 19000
  · exact g18 b (by omega) (by omega) hp hc
  by_cases e19 : b < 20000
  · exact g19 b (by omega) (by omega) hp hc
  by_cases e20 : b < 21000
  · exact g20 b (by omega) (by omega) hp hc
  by_cases e21 : b < 22000
  · exact g21 b (by omega) (by omega) hp hc
  by_cases e22 : b < 23000
  · exact g22 b (by omega) (by omega) hp hc
  by_cases e23 : b < 24000
  · exact g23 b (by omega) (by omega) hp hc
  by_cases e24 : b < 25000
  · exact g24 b (by omega) (by omega) hp hc
  by_cases e25 : b < 26000
  · exact g25 b (by omega) (by omega) hp hc
  by_cases e26 : b < 27000
  · exact g26 b (by omega) (by omega) hp hc
  · exact g27 b (by omega) (by omega) hp hc

end OMA.A247097H1

open OMA.A247097H1 in
theorem OMA.solution : OMA.R_oeis_a247097_R1.H1 := by
  intro n h2 h3
  have hcn : Nat.count Nat.Prime (Nat.nth Nat.Prime n) = n :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  have hbP := Nat.prime_nth_prime n
  have hlo : 4 ≤ Nat.nth Nat.Prime n := by
    by_contra h
    have := Nat.count_monotone Nat.Prime (show Nat.nth Nat.Prime n ≤ 3 by omega)
    rw [hcn, count_three] at this; omega
  have hhi : Nat.nth Nat.Prime n < 27458 := by
    by_contra h
    have := Nat.count_monotone Nat.Prime (show 27458 ≤ Nat.nth Nat.Prime n by omega)
    rw [hcn, scan.1] at this; omega
  have := scan.2 _ hlo hhi hbP (by rw [hcn]; exact h2)
  rw [hcn] at this
  exact this
