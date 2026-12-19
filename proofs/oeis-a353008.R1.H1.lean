import OMAReductions.R_oeis_a353008_R1

/-!
The witnesses are the first 32 entries of A353008, from
https://oeis.org/A353008/b353008.txt. Only existence is needed here.
We check the prime-power factorization of each square plus one. For the
large primes, the table supplies Lucas witnesses and factors of p - 1.
-/

open OMA.S_oeis_a353008

private abbrev Factors := List (ℕ × ℕ)
private abbrev Certificate := ℕ × ℕ × Factors

private def value (fs : Factors) : ℕ := (fs.map fun t => t.1 ^ t.2).prod
private def count (fs : Factors) : ℕ := (fs.map fun t => t.2 + 1).prod

/-- Binary modular exponentiation with an explicit bound on the number of bits. -/
private def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | f + 1, e => (residue p a f (e / 2) ^ 2 * (if e % 2 = 0 then 1 else a)) % p

private theorem residue_eq (p a f e : ℕ) (h : e < 2 ^ f) :
    ((residue p a f e : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  induction f generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, residue, ZMod.natCast_mod]
  | succ f ih =>
    have hl : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    simp only [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hl]
    by_cases he : e % 2 = 0
    · rw [if_pos he, Nat.cast_one, mul_one, ← pow_mul]
      congr 1
      omega
    · rw [if_neg he, ← pow_mul, ← pow_succ]
      congr 1
      omega

private def known (ps : List ℕ) (p : ℕ) : Bool :=
  ps.contains p || (decide (p ≤ 1000) && decide p.Prime)

private theorem known_prime {ps : List ℕ} (sound : ∀ q ∈ ps, Nat.Prime q) {p : ℕ}
    (h : known ps p = true) : p.Prime := by
  simp [known] at h
  exact h.elim (sound p) And.right

private theorem factor_member {q : ℕ} (hq : q.Prime) (fs : Factors)
    (hf : ∀ t ∈ fs, Nat.Prime t.1) (hd : q ∣ value fs) : ∃ t ∈ fs, q = t.1 := by
  induction fs with
  | nil => simp [value, hq.not_dvd_one] at hd
  | cons t ts ih =>
    change q ∣ t.1 ^ t.2 * value ts at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact ⟨t, by simp, (Nat.prime_dvd_prime_iff_eq hq (hf t (by simp))).mp
        (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, he⟩ := ih (fun s hs => hf s (by simp [hs])) h
      exact ⟨r, by simp [hr], he⟩

private def valid (ps : List ℕ) (p a : ℕ) (fs : Factors) : Bool :=
  decide (1 < p ∧ p ≤ 2 ^ 80 ∧ value fs = p - 1) &&
  fs.all (fun t => known ps t.1) &&
  decide (residue p a 80 (p-1) = 1) &&
  fs.all (fun t => decide (residue p a 80 ((p-1)/t.1) ≠ 1))

private theorem valid_prime {ps : List ℕ} (sound : ∀ q ∈ ps, Nat.Prime q)
    {p a : ℕ} {fs : Factors} (h : valid ps p a fs = true) : p.Prime := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hp, limit, fac⟩, primes⟩, one⟩, tests⟩ := h
  have hl : p-1 < 2^80 := by omega
  apply lucas_primality p (a : ZMod p)
  · rw [← residue_eq p a 80 (p-1) hl, one, Nat.cast_one]
  · intro q hq hd he
    obtain ⟨t, ht, rfl⟩ := factor_member hq fs
      (fun r hr => known_prime sound (primes r hr)) (fac ▸ hd)
    let e := (p-1)/t.1
    have hb : e < 2^80 := (Nat.div_le_self _ _).trans_lt hl
    have hz : ((residue p a 80 e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [residue_eq _ _ _ _ hb, Nat.cast_one]; exact he
    have hs := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hz
    have hr : residue p a 80 e < p := Nat.mod_lt _ (by omega)
    exact tests t ht (by simpa only [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hp] using hs)

private def verify (ps : List ℕ) : List Certificate → Bool
  | [] => true
  | (p,a,fs)::rows => valid ps p a fs && verify (p::ps) rows

private theorem verify_sound (rows : List Certificate) (ps : List ℕ)
    (sound : ∀ p ∈ ps, Nat.Prime p) (h : verify ps rows = true) :
    ∀ p ∈ rows.map Prod.fst, Nat.Prime p := by
  induction rows generalizing ps with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨p,a,fs⟩ := row
    obtain ⟨first, rest⟩ : valid ps p a fs = true ∧ verify (p::ps) rows = true := by
      simpa only [verify, Bool.and_eq_true] using h
    have prime := valid_prime sound first
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · exact prime
    · exact ih (p::ps) (fun r hr => (List.mem_cons.mp hr).elim
        (fun he => he ▸ prime) (sound r)) rest q hm

private def good (ps : List ℕ) : Factors → Bool
  | [] => true
  | (p,e)::ts => known ps p && decide ((p^e).Coprime (value ts)) && good ps ts

private theorem divisor_count {ps : List ℕ} (sound : ∀ q ∈ ps, Nat.Prime q)
    (fs : Factors) (h : good ps fs = true) : (value fs).divisors.card = count fs := by
  induction fs with
  | nil => simp [value, count]
  | cons t ts ih =>
    obtain ⟨p,e⟩ := t
    obtain ⟨⟨pr,cp⟩, tail⟩ := (show (_ ∧ _) ∧ _ by simpa only [good,
      Bool.and_eq_true, decide_eq_true_eq] using h)
    change (p^e * value ts).divisors.card = (e+1)*count ts
    rw [cp.card_divisors_mul, Nat.divisors_prime_pow (known_prime sound pr), ih tail]
    simp

private def certificates : List Certificate :=
  [(1697, 3, [(2, 5), (53, 1)]),
   (2213, 2, [(2, 2), (7, 1), (79, 1)]),
   (3253, 2, [(2, 2), (3, 1), (271, 1)]),
   (4513, 7, [(2, 5), (3, 1), (47, 1)]),
   (4583, 5, [(2, 1), (29, 1), (79, 1)]),
   (5501, 2, [(2, 2), (5, 3), (11, 1)]),
   (5521, 11, [(2, 4), (3, 1), (5, 1), (23, 1)]),
   (6781, 2, [(2, 2), (3, 1), (5, 1), (113, 1)]),
   (8219, 2, [(2, 1), (7, 1), (587, 1)]),
   (11317, 2, [(2, 2), (3, 1), (23, 1), (41, 1)]),
   (12841, 21, [(2, 3), (3, 1), (5, 1), (107, 1)]),
   (14939, 2, [(2, 1), (7, 1), (11, 1), (97, 1)]),
   (34499, 2, [(2, 1), (47, 1), (367, 1)]),
   (36389, 3, [(2, 2), (11, 1), (827, 1)]),
   (43517, 2, [(2, 2), (11, 1), (23, 1), (43, 1)]),
   (870341, 2, [(2, 2), (5, 1), (43517, 1)]),
   (1161343, 3, [(2, 1), (3, 2), (7, 1), (13, 1), (709, 1)]),
   (1309207, 3, [(2, 1), (3, 1), (23, 1), (53, 1), (179, 1)]),
   (4598837, 2, [(2, 2), (11, 1), (19, 1), (5501, 1)]),
   (25904621, 2, [(2, 2), (5, 1), (7, 1), (41, 1), (4513, 1)]),
   (27872233, 5, [(2, 3), (3, 1), (1161343, 1)]),
   (167233399, 11, [(2, 1), (3, 1), (27872233, 1)]),
   (361644277, 2, [(2, 2), (3, 1), (7, 1), (43, 1), (59, 1), (1697, 1)]),
   (4013601577, 7, [(2, 3), (3, 1), (167233399, 1)]),
   (13751767793, 3, [(2, 4), (7, 1), (8219, 1), (14939, 1)]),
   (19492072997, 2, [(2, 2), (11, 1), (12841, 1), (34499, 1)]),
   (33055551181, 6, [(2, 2), (3, 2), (5, 1), (211, 1), (870341, 1)]),
   (64217625233, 3, [(2, 4), (4013601577, 1)]),
   (426984770981, 2, [(2, 2), (5, 1), (23, 1), (709, 1), (1309207, 1)]),
   (10642671856363, 2, [(2, 1), (3, 1), (7, 1), (13, 1), (19492072997, 1)]),
   (265604097963689, 3, [(2, 3), (11, 1), (47, 1), (64217625233, 1)]),
   (90845846965914569, 3, [(2, 3), (11, 1), (97, 1), (10642671856363, 1)]),
   (191126551339456157, 2, [(2, 2), (127, 1), (227, 1), (4583, 1), (361644277, 1)]),
   (6416623862896477837609, 11, [(2, 3), (3, 4), (109, 1), (90845846965914569, 1)]),
   (25922377757073309993713, 3, [(2, 4), (7, 2), (11, 1), (11317, 1), (265604097963689, 1)])]

private def witnesses : List (ℕ × Factors) :=
  [(1, [(2, 1)]),
   (3, [(2, 1), (5, 1)]),
   (7, [(2, 1), (5, 2)]),
   (13, [(2, 1), (5, 1), (17, 1)]),
   (182, [(5, 4), (53, 1)]),
   (43, [(2, 1), (5, 2), (37, 1)]),
   (1068, [(5, 6), (73, 1)]),
   (47, [(2, 1), (5, 1), (13, 1), (17, 1)]),
   (268, [(5, 2), (13, 2), (17, 1)]),
   (443, [(2, 1), (5, 4), (157, 1)]),
   (15905182, [(5, 10), (25904621, 1)]),
   (157, [(2, 1), (5, 2), (17, 1), (29, 1)]),
   (1832311432, [(5, 12), (13751767793, 1)]),
   (14557, [(2, 1), (5, 6), (6781, 1)]),
   (16432, [(5, 4), (41, 2), (257, 1)]),
   (307, [(2, 1), (5, 3), (13, 1), (29, 1)]),
   (255250280182, [(5, 16), (426984770981, 1)]),
   (1407, [(2, 1), (5, 2), (17, 2), (137, 1)]),
   (355101282318, [(5, 18), (33055551181, 1)]),
   (3307, [(2, 1), (5, 4), (13, 1), (673, 1)]),
   (92682, [(5, 6), (13, 2), (3253, 1)]),
   (3626068, [(5, 10), (37, 1), (36389, 1)]),
   (21346690797155182, [(5, 22), (191126551339456157, 1)]),
   (993, [(2, 1), (5, 2), (13, 1), (37, 1), (41, 1)]),
   (313932, [(5, 4), (13, 4), (5521, 1)]),
   (120813568, [(5, 12), (13, 1), (4598837, 1)]),
   (51982, [(5, 2), (13, 2), (17, 2), (2213, 1)]),
   (16693, [(2, 1), (5, 6), (37, 1), (241, 1)]),
   (982692130687379186432, [(5, 28), (25922377757073309993713, 1)]),
   (2943, [(2, 1), (5, 4), (13, 2), (41, 1)]),
   (2444574943897581751068, [(5, 30), (6416623862896477837609, 1)]),
   (2163, [(2, 1), (5, 1), (13, 1), (17, 1), (29, 1), (73, 1)])]

theorem OMA.solution : OMA.R_oeis_a353008_R1.H1 := by
  have primes := verify_sound certificates [] (by simp) (by decide +kernel)
  have checked : ∀ i : Fin 32, let row := witnesses[i.val]!
    0 < row.1 ∧ value row.2 = row.1^2+1 ∧ count row.2 = 2*(i.val+1) ∧
      good (certificates.map Prod.fst) row.2 = true := by decide +kernel
  intro n hn hle
  let i : Fin 32 := ⟨n-1, by omega⟩
  let row := witnesses[i.val]!
  obtain ⟨pos, fac, cnt, ok⟩ := checked i
  refine ⟨row.1, pos, ?_⟩
  calc
    _ = (value row.2).divisors.card := congrArg (fun m : ℕ => m.divisors.card) fac.symm
    _ = count row.2 := divisor_count primes _ ok
    _ = 2*(i.val+1) := cnt
    _ = 2*n := by dsimp [i]; omega
