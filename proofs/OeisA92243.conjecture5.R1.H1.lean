import OMAReductions.R_OeisA92243_conjecture5_R1

/-!
# `OeisA92243.conjecture5.R1.H1`

The witness for every `M ≤ 268000` is `n = 268001`: the score is `a 268001 = -13`.

`a n` adds the signs of `g k - g (k - 1)` for `2 ≤ k ≤ n`, where `g k` is the `k`-th prime gap
(primes indexed from zero). The kernel walks over all integers from `6` to `3769784` in one pass,
with the state `(c, p, g, P, N)`: `c` primes below the position, the last prime `p`, the last gap `g`,
and `P` / `N` the numbers of gap increases / decreases. `Inv` is the invariant of this state; at the
end `c = 268002`, the last prime is `p_268001 = 3769783`, and `a 268001 = P - N = 129345 - 129358`.

* Primality comes from bit masks (one bit per integer) in windows of `65536` integers: `win0` for the
  first window and `win lo 65536 2000` for the others (`prime_mask`, `later_mask`).
* `walk` reads 64-bit words of the mask. A zero byte skips 8 integers; otherwise `lsbTab` gives the
  lowest set bit, so one step passes the composites and the next prime.
* `walk_sound` proves that each step keeps `Inv`. Each of the 58 windows is one kernel check
  `sh_j`, joined by `t_j`.

The mask lemmas `geo_succ`, `stripe`, `bit_sieve`, `prime_mask`, `later_sieve` and `later_mask` are
copied from the merged reduction `OeisA238902.conjecture_1.R1.H1.R2` by @Eloitor. That file states
that the geometric series identity and the initial mask argument draw on the certificate by @Dolcruz
for `OeisA238902.conjecture_2`, which credits work from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the license notice are written as single quotes because this
repository forbids the double-quote character.)
-/

namespace OMA.A92243Walk

open Finset

theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2^d)^L - 1) / (2^d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2^d := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩

/-- Sieve the entire initial interval with one bit per integer. Each stripe begins at 2d. -/
theorem bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2*d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)).testBit i = true ↔
          2*d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2*d := dvd_mul_left _ _
        exact ⟨fun ⟨a,b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a,b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2^N-1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


/-- Count a column of bits. Base 65536 is one modulo 65535, and the column
    is short enough that reduction modulo 65535 loses no information. -/
theorem prime_mask {N D : ℕ} (hN : N ≤ D*D) (hD : D ≤ 65536) :
    let S := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
    let ds := (List.range D).filter (fun p => S.testBit p)
    let B := ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)
    ∀ i < N, B.testBit i = true ↔ Nat.Prime (0+i) := by
  intro S ds B
  have sm : ∀ i < D, S.testBit i = true ↔ Nat.Prime i := by
    refine fun i hi => bit_sieve D (List.range' 2 254) ?_ ?_ hi
    · intro p hp h
      have := hp.two_le
      have h' : p < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨p-2, by omega, by omega⟩
    · intro p h
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h
      omega
  simp only [Nat.zero_add]
  refine fun i hi => bit_sieve N ds ?_ ?_ hi
  · intro p hp h
    have e : p < D := by nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr e, (sm p e).mpr hp⟩
  · intro p h
    obtain ⟨hh, ht⟩ := List.mem_filter.mp h
    exact ((sm p (List.mem_range.mp hh)).mp ht).two_le


/-- Away from zero, include the preceding multiple and then shift the mask
    back by the remainder. For d < lo, every multiple here is composite. -/
theorem later_sieve {lo S : ℕ} (hlo : 2 ≤ lo) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < lo+S → p ∈ ds)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < lo) {i : ℕ} (hi : i < S) :
    (ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
      B ^^^ (B &&& M)) (2^S-1)).testBit i = true ↔ Nat.Prime (lo+i) := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d ∧ d < lo) (B : ℕ) :
      (l.foldl (fun (B d : ℕ) =>
        let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ d ∣ lo+i := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self).1
      have bound := Nat.lt_mul_div_succ S hd
      have hm : ((((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)).testBit i = true ↔
          d ∣ lo+i := by
        have h : lo%d+i < d*(S/d+2) := by
          rw [Nat.mul_succ]
          have := Nat.mod_lt lo hd
          omega
        rw [Nat.testBit_shiftRight, stripe hd _ _ h]
        have e : lo+i = lo%d+i+d*(lo/d) := by have := Nat.mod_add_div lo d; omega
        rw [e, Nat.dvd_add_left (dvd_mul_right d (lo/d))]
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
  rw [aux ds hds, Nat.testBit_two_pow_sub_one, decide_eq_true hi, eq_self, true_and]
  constructor
  · intro hn
    by_contra hc
    have hp := Nat.minFac_prime (show lo+i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < lo+i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt (by omega))) (Nat.minFac_dvd _)
  · intro hp d hd dv
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


theorem later_mask {lo S D : ℕ} (hlo : D ≤ lo) (h2 : 2 ≤ lo) (hN : lo+S ≤ D*D) (hD : D ≤ 65536) :
    let small := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
    let ds := (List.range D).filter (fun p => small.testBit p)
    let B := ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
      B ^^^ (B &&& M)) (2^S-1)
    ∀ i < S, B.testBit i = true ↔ Nat.Prime (lo+i) := by
  intro small ds B
  have sm : ∀ i < D, small.testBit i = true ↔ Nat.Prime i := by
    refine fun i hi => bit_sieve D (List.range' 2 254) ?_ ?_ hi
    · intro p hp h
      have := hp.two_le
      have h' : p < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨p-2, by omega, by omega⟩
    · intro p h
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h
      omega
  refine fun i hi => later_sieve h2 ds ?_ ?_ hi
  · intro p hp h
    have e : p < D := by nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr e, (sm p e).mpr hp⟩
  · intro p h
    obtain ⟨hh, ht⟩ := List.mem_filter.mp h
    exact ⟨((sm p (List.mem_range.mp hh)).mp ht).two_le, (List.mem_range.mp hh).trans_le hlo⟩

/-- The bit mask of the first window `[0, N)`, as in `prime_mask`. -/
def win0 (N D : ℕ) : ℕ :=
  let S := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
  let ds := (List.range D).filter (fun p => S.testBit p)
  ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)

/-- The bit mask of the window `[lo, lo + S)`, as in `later_mask`. -/
def win (lo S D : ℕ) : ℕ :=
  let small := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
  let ds := (List.range D).filter (fun p => small.testBit p)
  ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
      B ^^^ (B &&& M)) (2^S-1)

theorem win0_spec : ∀ i < 65536, (win0 65536 256).testBit i = true ↔ Nat.Prime (0 + i) :=
  prime_mask (N := 65536) (D := 256) (by norm_num) (by norm_num)

theorem win_spec (lo : ℕ) (h1 : 2000 ≤ lo) (h2 : lo + 65536 ≤ 4000000) :
    ∀ i < 65536, (win lo 65536 2000).testBit i = true ↔ Nat.Prime (lo + i) :=
  later_mask (lo := lo) (S := 65536) (D := 2000) h1 (by omega) (by omega) (by norm_num)

/-! ## The walk -/

/-- Walk state: prime count, last prime, last gap, increases, decreases. -/
structure St where
  c : ℕ
  p : ℕ
  g : ℕ
  P : ℕ
  N : ℕ
deriving DecidableEq

/-- `frc x k = k x`; the kernel evaluates `x` to a literal first. -/
def frc {α : Sort _} (x : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun n _ => k (n + 1)) x

theorem frc_eq {α : Sort _} (x : ℕ) (k : ℕ → α) : frc x k = k x := by
  cases x <;> rfl

/-- The state after the prime `m`. -/
def step (m : ℕ) (s : St) : St :=
  frc (s.c + 1) fun c => frc (m - s.p) fun g =>
  frc (s.P + cond (Nat.blt s.g g) 1 0) fun P => frc (s.N + cond (Nat.blt g s.g) 1 0) fun N =>
  ⟨c, m, g, P, N⟩

theorem step_eq (m : ℕ) (s : St) : step m s =
    ⟨s.c + 1, m, m - s.p, s.P + cond (Nat.blt s.g (m - s.p)) 1 0,
      s.N + cond (Nat.blt (m - s.p) s.g) 1 0⟩ := by
  unfold step
  simp only [frc_eq]

/-- The lowest set bit of each byte, 4 bits per entry. -/
def lsbTab : ℕ := 0x102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010701020103010201040102010301020105010201030102010401020103010201060102010301020104010201030102010501020103010201040102010301020100

theorem tab_ok : (List.range 256).all (fun b => b == 0 ||
    (decide ((lsbTab >>> (4 * b)) % 16 < 8) && b.testBit ((lsbTab >>> (4 * b)) % 16) &&
      (List.range ((lsbTab >>> (4 * b)) % 16)).all (fun r => !b.testBit r))) = true := by
  decide +kernel

theorem tab_spec (b : ℕ) (hb0 : b ≠ 0) (hb : b < 256) :
    (lsbTab >>> (4 * b)) % 16 < 8 ∧ b.testBit ((lsbTab >>> (4 * b)) % 16) = true ∧
      ∀ r < (lsbTab >>> (4 * b)) % 16, b.testBit r = false := by
  have h := List.all_eq_true.mp tab_ok b (List.mem_range.mpr hb)
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (beq_iff_eq.mp h) hb0
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun r hr => ?_⟩
  have h4 := h3 r (List.mem_range.mpr hr)
  simpa using h4

/-- Positions `m` to `E`, `wl` bits of the current word `w` left, at most `f` steps. -/
def walk (B lo E f : ℕ) : ℕ → ℕ → ℕ → St → ℕ × St :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → St → ℕ × St)
    (fun m _ _ s => (m, s))
    (fun _ IH m w wl s =>
      cond (Nat.ble E m) (m, s) <|
      cond (Nat.beq wl 0) (frc ((B >>> (m - lo)) % 2 ^ 64) fun w => IH m w 64 s) <|
      frc (w % 256) fun b =>
      cond (Nat.beq b 0)
        (cond (Nat.ble 8 wl && Nat.ble (m + 8) E)
          (frc (m + 8) fun m' => frc (w / 256) fun w' => frc (wl - 8) fun wl' => IH m' w' wl' s)
          (frc (m + 1) fun m' => frc (w / 2) fun w' => frc (wl - 1) fun wl' => IH m' w' wl' s))
        (frc ((lsbTab >>> (4 * b)) % 16) fun t =>
          cond (Nat.ble (t + 1) wl && Nat.ble (m + t + 1) E)
            (frc (m + t + 1) fun m' => frc (w / 2 ^ (t + 1)) fun w' => frc (wl - (t + 1)) fun wl' =>
              IH m' w' wl' (step (m + t) s))
            (frc (m + 1) fun m' => frc (w / 2) fun w' => frc (wl - 1) fun wl' => IH m' w' wl' s))) f

theorem walk_succ (B lo E f m w wl : ℕ) (s : St) : walk B lo E (f + 1) m w wl s =
    (cond (Nat.ble E m) (m, s) <|
      cond (Nat.beq wl 0) (frc ((B >>> (m - lo)) % 2 ^ 64) fun w => walk B lo E f m w 64 s) <|
      frc (w % 256) fun b =>
      cond (Nat.beq b 0)
        (cond (Nat.ble 8 wl && Nat.ble (m + 8) E)
          (frc (m + 8) fun m' => frc (w / 256) fun w' => frc (wl - 8) fun wl' => walk B lo E f m' w' wl' s)
          (frc (m + 1) fun m' => frc (w / 2) fun w' => frc (wl - 1) fun wl' => walk B lo E f m' w' wl' s))
        (frc ((lsbTab >>> (4 * b)) % 16) fun t =>
          cond (Nat.ble (t + 1) wl && Nat.ble (m + t + 1) E)
            (frc (m + t + 1) fun m' => frc (w / 2 ^ (t + 1)) fun w' => frc (wl - (t + 1)) fun wl' =>
              walk B lo E f m' w' wl' (step (m + t) s))
            (frc (m + 1) fun m' => frc (w / 2) fun w' => frc (wl - 1) fun wl' => walk B lo E f m' w' wl' s))) := rfl

/-! ## The invariant -/

/-- State `s` at position `m`: all integers below `m` are read. -/
def Inv (m : ℕ) (s : St) : Prop :=
  6 ≤ m ∧ s.c = Nat.count Nat.Prime m ∧ 3 ≤ s.c ∧ s.p = Nat.nth Nat.Prime (s.c - 1) ∧
    s.g = OeisA92243.primeGap (s.c - 1) ∧ OeisA92243.a (s.c - 1) = (s.P : ℤ) - s.N

theorem a_succ (k : ℕ) (hk : 2 ≤ k) : OeisA92243.a (k + 1) =
    OeisA92243.a k + ((OeisA92243.primeGap (k + 1) : ℤ) - (OeisA92243.primeGap k : ℤ)).sign := by
  unfold OeisA92243.a
  rw [if_neg (by omega), if_neg (by omega), Finset.sum_Icc_succ_top (by omega)]
  simp only [Nat.add_sub_cancel]

theorem blt_t {a b : ℕ} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem blt_f {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  cases e : Nat.blt a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true e) (by omega)

theorem noprime_inv {m : ℕ} {s : St} (hm : ¬ Nat.Prime m) (h : Inv m s) : Inv (m + 1) s := by
  obtain ⟨h6, hc, h3, hp, hg, ha⟩ := h
  refine ⟨by omega, ?_, h3, hp, hg, ha⟩
  rw [Nat.count_succ, if_neg hm, Nat.add_zero, hc]

theorem skip_inv {m : ℕ} {s : St} : ∀ t : ℕ, (∀ r < t, ¬ Nat.Prime (m + r)) → Inv m s →
    Inv (m + t) s := by
  intro t
  induction t with
  | zero => intro _ h; exact h
  | succ t ih =>
    intro hr h
    have h' := ih (fun r hr' => hr r (by omega)) h
    exact noprime_inv (hr t (by omega)) h'

theorem step_inv {m : ℕ} {s : St} (hm : Nat.Prime m) (h : Inv m s) : Inv (m + 1) (step m s) := by
  obtain ⟨h6, hc, h3, hp, hg, ha⟩ := h
  rw [step_eq]
  have hnth : Nat.nth Nat.Prime s.c = m := by
    rw [hc]
    exact Nat.nth_count hm
  have hgap : OeisA92243.primeGap s.c = m - s.p := by
    unfold OeisA92243.primeGap
    rw [hnth, hp]
  have hsplit := a_succ (s.c - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s.c), hgap, ← hg] at hsplit
  refine ⟨by omega, ?_, by dsimp only; omega, ?_, ?_, ?_⟩
  · show s.c + 1 = Nat.count Nat.Prime (m + 1)
    rw [Nat.count_succ, if_pos hm, hc]
  · show m = Nat.nth Nat.Prime (s.c + 1 - 1)
    rw [Nat.add_sub_cancel, hnth]
  · show m - s.p = OeisA92243.primeGap (s.c + 1 - 1)
    rw [Nat.add_sub_cancel, hgap]
  · show OeisA92243.a (s.c + 1 - 1) = ((s.P + cond (Nat.blt s.g (m - s.p)) 1 0 : ℕ) : ℤ) -
      ((s.N + cond (Nat.blt (m - s.p) s.g) 1 0 : ℕ) : ℤ)
    rw [Nat.add_sub_cancel, hsplit, ha]
    generalize m - s.p = q
    rcases Nat.lt_trichotomy s.g q with hlt | heq | hgt
    · rw [blt_t hlt, blt_f (Nat.le_of_lt hlt), cond_true, cond_false,
        Int.sign_eq_one_of_pos (by omega)]
      push_cast
      ring
    · rw [blt_f (Nat.le_of_eq heq.symm), blt_f (Nat.le_of_eq heq), cond_false, heq, sub_self,
        Int.sign_zero]
      push_cast
      ring
    · rw [blt_f (Nat.le_of_lt hgt), blt_t hgt, cond_true, cond_false,
        Int.sign_eq_neg_one_of_neg (by omega)]
      push_cast
      ring

theorem walk_sound {B lo S E : ℕ} (hB : ∀ i < S, B.testBit i = true ↔ Nat.Prime (lo + i))
    (hE : E ≤ lo + S) : ∀ (f m w wl : ℕ) (s : St), lo ≤ m → m ≤ E →
      (∀ r < wl, w.testBit r = B.testBit (m - lo + r)) → Inv m s →
      Inv (walk B lo E f m w wl s).1 (walk B lo E f m w wl s).2 := by
  have bitP : ∀ m r, lo ≤ m → m + r < E → (B.testBit (m - lo + r) = true ↔ Nat.Prime (m + r)) := by
    intro m r h1 h2
    have h3 := hB (m - lo + r) (by omega)
    rwa [show lo + (m - lo + r) = m + r by omega] at h3
  have wb : ∀ w r, r < 8 → (w % 256).testBit r = w.testBit r := by
    intro w r hr
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
    simp [hr]
  intro f
  induction f with
  | zero => intro m w wl s _ _ _ h; exact h
  | succ f ih =>
    intro m w wl s hlo hmE hw hinv
    rw [walk_succ]
    simp only [frc_eq]
    cases h1 : Nat.ble E m
    · have hm1 : m < E := Nat.gt_of_not_le (Nat.not_le_of_not_ble_eq_true (by rw [h1]; simp))
      rw [cond_false]
      cases h2 : Nat.beq wl 0
      · have hw0 : wl ≠ 0 := Nat.ne_of_beq_eq_false h2
        rw [cond_false]
        cases h3 : Nat.beq (w % 256) 0
        · have hb0 : w % 256 ≠ 0 := Nat.ne_of_beq_eq_false h3
          rw [cond_false]
          obtain ⟨ht8, htb, hlow⟩ := tab_spec (w % 256) hb0 (Nat.mod_lt _ (by norm_num))
          generalize (lsbTab >>> (4 * (w % 256))) % 16 = t at ht8 htb hlow ⊢
          cases h4 : (Nat.ble (t + 1) wl && Nat.ble (m + t + 1) E)
          · rw [cond_false]
            have ht0 : t ≠ 0 := by
              intro ht0
              subst ht0
              rw [Nat.ble_eq_true_of_le (by omega : 0 + 1 ≤ wl),
                Nat.ble_eq_true_of_le (by omega : m + 0 + 1 ≤ E)] at h4
              simp at h4
            have hnp : ¬ Nat.Prime m := by
              intro hp
              have e1 := hlow 0 (by omega)
              rw [wb w 0 (by omega), hw 0 (by omega),
                (bitP m 0 hlo (by omega)).mpr (by simpa using hp)] at e1
              cases e1
            refine ih (m + 1) (w / 2) (wl - 1) s (by omega) (by omega) ?_ (noprime_inv hnp hinv)
            intro r hr
            rw [Nat.testBit_div_two, hw (r + 1) (by omega)]
            congr 1
            omega
          · rw [cond_true]
            rw [Bool.and_eq_true] at h4
            obtain ⟨h4a, h4b⟩ := h4
            have h4a' := Nat.le_of_ble_eq_true h4a
            have h4b' := Nat.le_of_ble_eq_true h4b
            have hskip : ∀ r < t, ¬ Nat.Prime (m + r) := by
              intro r hr hp
              have e1 := hlow r hr
              rw [wb w r (by omega), hw r (by omega), (bitP m r hlo (by omega)).mpr hp] at e1
              cases e1
            have hpt : Nat.Prime (m + t) := by
              have e1 := htb
              rw [wb w t ht8, hw t (by omega)] at e1
              exact (bitP m t hlo (by omega)).mp e1
            have I2 := step_inv hpt (skip_inv t hskip hinv)
            refine ih (m + t + 1) (w / 2 ^ (t + 1)) (wl - (t + 1)) (step (m + t) s)
              (by omega) (by omega) ?_ I2
            intro r hr
            rw [Nat.testBit_div_two_pow, hw (r + (t + 1)) (by omega)]
            congr 1
            omega
        · have hb0 : w % 256 = 0 := Nat.eq_of_beq_eq_true h3
          rw [cond_true]
          have wz : ∀ r < 8, w.testBit r = false := by
            intro r hr
            rw [← wb w r hr, hb0, Nat.zero_testBit]
          cases h4 : (Nat.ble 8 wl && Nat.ble (m + 8) E)
          · rw [cond_false]
            have hnp : ¬ Nat.Prime m := by
              intro hp
              have e1 := wz 0 (by omega)
              rw [hw 0 (by omega), (bitP m 0 hlo (by omega)).mpr (by simpa using hp)] at e1
              cases e1
            refine ih (m + 1) (w / 2) (wl - 1) s (by omega) (by omega) ?_ (noprime_inv hnp hinv)
            intro r hr
            rw [Nat.testBit_div_two, hw (r + 1) (by omega)]
            congr 1
            omega
          · rw [cond_true]
            rw [Bool.and_eq_true] at h4
            obtain ⟨h4a, h4b⟩ := h4
            have h4a' := Nat.le_of_ble_eq_true h4a
            have h4b' := Nat.le_of_ble_eq_true h4b
            have hskip : ∀ r < 8, ¬ Nat.Prime (m + r) := by
              intro r hr hp
              have e1 := wz r hr
              rw [hw r (by omega), (bitP m r hlo (by omega)).mpr hp] at e1
              cases e1
            refine ih (m + 8) (w / 256) (wl - 8) s (by omega) (by omega) ?_ (skip_inv 8 hskip hinv)
            intro r hr
            rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_div_two_pow, hw (r + 8) (by omega)]
            congr 1
            omega
      · rw [cond_true]
        refine ih m _ 64 s hlo hmE ?_ hinv
        intro r hr
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        simp [hr]
    · rw [cond_true]
      exact hinv

theorem base : Inv 6 ⟨3, 5, 2, 1, 0⟩ := by
  have h5 : Nat.count Nat.Prime 5 = 2 := by
    have h := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime 2
    rwa [Nat.nth_prime_two_eq_five] at h
  refine ⟨le_refl 6, ?_, by norm_num, ?_, ?_, ?_⟩
  · show 3 = Nat.count Nat.Prime (5 + 1)
    rw [Nat.count_succ, if_pos Nat.prime_five, h5]
  · show 5 = Nat.nth Nat.Prime 2
    exact Nat.nth_prime_two_eq_five.symm
  · show 2 = Nat.nth Nat.Prime 2 - Nat.nth Nat.Prime 1
    rw [Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]
  · show OeisA92243.a 2 = ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)
    rw [OeisA92243.a_2]
    norm_num

/-! ## One kernel check per window -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh0 : {_u : Unit // walk (win0 65536 256) 0 65536 14233 6 0 0 ⟨3, 5, 2, 1, 0⟩ = (65536, ⟨6542, 65521, 2, 3135, 3097⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh1 : {_u : Unit // walk (win 65536 65536 2000) 65536 131072 13883 65536 0 0 ⟨6542, 65521, 2, 3135, 3097⟩ = (131072, ⟨12251, 131071, 8, 5886, 5818⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh2 : {_u : Unit // walk (win 131072 65536 2000) 131072 196608 13805 131072 0 0 ⟨12251, 131071, 8, 5886, 5818⟩ = (196608, ⟨17704, 196597, 14, 8499, 8439⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh3 : {_u : Unit // walk (win 196608 65536 2000) 196608 262144 13717 196608 0 0 ⟨17704, 196597, 14, 8499, 8439⟩ = (262144, ⟨23000, 262139, 6, 11042, 10989⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh4 : {_u : Unit // walk (win 262144 65536 2000) 262144 327680 13730 262144 0 0 ⟨23000, 262139, 6, 11042, 10989⟩ = (327680, ⟨28223, 327673, 6, 13548, 13506⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh5 : {_u : Unit // walk (win 327680 65536 2000) 327680 393216 13623 327680 0 0 ⟨28223, 327673, 6, 13548, 13506⟩ = (393216, ⟨33335, 393209, 6, 15999, 15973⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh6 : {_u : Unit // walk (win 393216 65536 2000) 393216 458752 13728 393216 0 0 ⟨33335, 393209, 6, 15999, 15973⟩ = (458752, ⟨38368, 458747, 18, 18425, 18392⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh7 : {_u : Unit // walk (win 458752 65536 2000) 458752 524288 13657 458752 0 0 ⟨38368, 458747, 18, 18425, 18392⟩ = (524288, ⟨43390, 524287, 18, 20830, 20825⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh8 : {_u : Unit // walk (win 524288 65536 2000) 524288 589824 13603 524288 0 0 ⟨43390, 524287, 18, 20830, 20825⟩ = (589824, ⟨48340, 589811, 4, 23240, 23183⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh9 : {_u : Unit // walk (win 589824 65536 2000) 589824 655360 13569 589824 0 0 ⟨48340, 589811, 4, 23240, 23183⟩ = (655360, ⟨53228, 655357, 6, 25588, 25550⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh10 : {_u : Unit // walk (win 655360 65536 2000) 655360 720896 13590 655360 0 0 ⟨53228, 655357, 6, 25588, 25550⟩ = (720896, ⟨58096, 720887, 10, 27954, 27888⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh11 : {_u : Unit // walk (win 720896 65536 2000) 720896 786432 13538 720896 0 0 ⟨58096, 720887, 10, 27954, 27888⟩ = (786432, ⟨62946, 786431, 12, 30272, 30229⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh12 : {_u : Unit // walk (win 786432 65536 2000) 786432 851968 13516 786432 0 0 ⟨62946, 786431, 12, 30272, 30229⟩ = (851968, ⟨67763, 851957, 4, 32585, 32540⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh13 : {_u : Unit // walk (win 851968 65536 2000) 851968 917504 13489 851968 0 0 ⟨67763, 851957, 4, 32585, 32540⟩ = (917504, ⟨72547, 917503, 32, 34922, 34836⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh14 : {_u : Unit // walk (win 917504 65536 2000) 917504 983040 13570 917504 0 0 ⟨72547, 917503, 32, 34922, 34836⟩ = (983040, ⟨77279, 982981, 8, 37199, 37126⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh15 : {_u : Unit // walk (win 983040 65536 2000) 983040 1048576 13622 983040 0 0 ⟨77279, 982981, 8, 37199, 37126⟩ = (1048576, ⟨82025, 1048573, 2, 39494, 39402⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh16 : {_u : Unit // walk (win 1048576 65536 2000) 1048576 1114112 13488 1048576 0 0 ⟨82025, 1048573, 2, 39494, 39402⟩ = (1114112, ⟨86756, 1114111, 48, 41814, 41648⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh17 : {_u : Unit // walk (win 1114112 65536 2000) 1114112 1179648 13529 1114112 0 0 ⟨86756, 1114111, 48, 41814, 41648⟩ = (1179648, ⟨91465, 1179641, 4, 44072, 43921⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh18 : {_u : Unit // walk (win 1179648 65536 2000) 1179648 1245184 13617 1179648 0 0 ⟨91465, 1179641, 4, 44072, 43921⟩ = (1245184, ⟨96113, 1245169, 20, 46306, 46179⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh19 : {_u : Unit // walk (win 1245184 65536 2000) 1245184 1310720 13598 1245184 0 0 ⟨96113, 1245169, 20, 46306, 46179⟩ = (1310720, ⟨100786, 1310719, 26, 48567, 48432⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh20 : {_u : Unit // walk (win 1310720 65536 2000) 1310720 1376256 13508 1310720 0 0 ⟨100786, 1310719, 26, 48567, 48432⟩ = (1376256, ⟨105407, 1376237, 6, 50785, 50671⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh21 : {_u : Unit // walk (win 1376256 65536 2000) 1376256 1441792 13519 1376256 0 0 ⟨105407, 1376237, 6, 50785, 50671⟩ = (1441792, ⟨110056, 1441771, 14, 53039, 52912⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh22 : {_u : Unit // walk (win 1441792 65536 2000) 1441792 1507328 13533 1441792 0 0 ⟨110056, 1441771, 14, 53039, 52912⟩ = (1507328, ⟨114700, 1507321, 20, 55255, 55159⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh23 : {_u : Unit // walk (win 1507328 65536 2000) 1507328 1572864 13538 1507328 0 0 ⟨114700, 1507321, 20, 55255, 55159⟩ = (1572864, ⟨119268, 1572853, 12, 57438, 57381⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh24 : {_u : Unit // walk (win 1572864 65536 2000) 1572864 1638400 13538 1572864 0 0 ⟨119268, 1572853, 12, 57438, 57381⟩ = (1638400, ⟨123841, 1638353, 4, 59606, 59626⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh25 : {_u : Unit // walk (win 1638400 65536 2000) 1638400 1703936 13570 1638400 0 0 ⟨123841, 1638353, 4, 59606, 59626⟩ = (1703936, ⟨128413, 1703903, 4, 61819, 61818⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh26 : {_u : Unit // walk (win 1703936 65536 2000) 1703936 1769472 13475 1703936 0 0 ⟨128413, 1703903, 4, 61819, 61818⟩ = (1769472, ⟨132937, 1769441, 10, 63989, 64051⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh27 : {_u : Unit // walk (win 1769472 65536 2000) 1769472 1835008 13540 1769472 0 0 ⟨132937, 1769441, 10, 63989, 64051⟩ = (1835008, ⟨137524, 1835003, 4, 66208, 66270⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh28 : {_u : Unit // walk (win 1835008 65536 2000) 1835008 1900544 13484 1835008 0 0 ⟨137524, 1835003, 4, 66208, 66270⟩ = (1900544, ⟨142071, 1900543, 2, 68409, 68466⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh29 : {_u : Unit // walk (win 1900544 65536 2000) 1900544 1966080 13571 1900544 0 0 ⟨142071, 1900543, 2, 68409, 68466⟩ = (1966080, ⟨146605, 1966079, 30, 70576, 70668⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh30 : {_u : Unit // walk (win 1966080 65536 2000) 1966080 2031616 13473 1966080 0 0 ⟨146605, 1966079, 30, 70576, 70668⟩ = (2031616, ⟨151128, 2031611, 12, 72773, 72851⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh31 : {_u : Unit // walk (win 2031616 65536 2000) 2031616 2097152 13468 2031616 0 0 ⟨151128, 2031611, 12, 72773, 72851⟩ = (2097152, ⟨155611, 2097143, 10, 74912, 75033⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh32 : {_u : Unit // walk (win 2097152 65536 2000) 2097152 2162688 13440 2097152 0 0 ⟨155611, 2097143, 10, 74912, 75033⟩ = (2162688, ⟨160144, 2162681, 18, 77099, 77242⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh33 : {_u : Unit // walk (win 2162688 65536 2000) 2162688 2228224 13464 2162688 0 0 ⟨160144, 2162681, 18, 77099, 77242⟩ = (2228224, ⟨164598, 2228221, 12, 79265, 79386⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh34 : {_u : Unit // walk (win 2228224 65536 2000) 2228224 2293760 13500 2228224 0 0 ⟨164598, 2228221, 12, 79265, 79386⟩ = (2293760, ⟨169084, 2293757, 6, 81413, 81582⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh35 : {_u : Unit // walk (win 2293760 65536 2000) 2293760 2359296 13453 2293760 0 0 ⟨169084, 2293757, 6, 81413, 81582⟩ = (2359296, ⟨173514, 2359267, 6, 83571, 83714⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh36 : {_u : Unit // walk (win 2359296 65536 2000) 2359296 2424832 13352 2359296 0 0 ⟨173514, 2359267, 6, 83571, 83714⟩ = (2424832, ⟨177974, 2424827, 4, 85730, 85860⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh37 : {_u : Unit // walk (win 2424832 65536 2000) 2424832 2490368 13451 2424832 0 0 ⟨177974, 2424827, 4, 85730, 85860⟩ = (2490368, ⟨182420, 2490337, 8, 87844, 88035⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh38 : {_u : Unit // walk (win 2490368 65536 2000) 2490368 2555904 13407 2490368 0 0 ⟨182420, 2490337, 8, 87844, 88035⟩ = (2555904, ⟨186866, 2555897, 4, 89977, 90189⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh39 : {_u : Unit // walk (win 2555904 65536 2000) 2555904 2621440 13483 2555904 0 0 ⟨186866, 2555897, 4, 89977, 90189⟩ = (2621440, ⟨191308, 2621431, 44, 92093, 92370⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh40 : {_u : Unit // walk (win 2621440 65536 2000) 2621440 2686976 13449 2621440 0 0 ⟨191308, 2621431, 44, 92093, 92370⟩ = (2686976, ⟨195746, 2686973, 24, 94265, 94509⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh41 : {_u : Unit // walk (win 2686976 65536 2000) 2686976 2752512 13447 2686976 0 0 ⟨195746, 2686973, 24, 94265, 94509⟩ = (2752512, ⟨200167, 2752499, 6, 96412, 96647⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh42 : {_u : Unit // walk (win 2752512 65536 2000) 2752512 2818048 13513 2752512 0 0 ⟨200167, 2752499, 6, 96412, 96647⟩ = (2818048, ⟨204613, 2818043, 10, 98556, 98773⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh43 : {_u : Unit // walk (win 2818048 65536 2000) 2818048 2883584 13411 2818048 0 0 ⟨204613, 2818043, 10, 98556, 98773⟩ = (2883584, ⟨209014, 2883577, 14, 100662, 100912⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh44 : {_u : Unit // walk (win 2883584 65536 2000) 2883584 2949120 13350 2883584 0 0 ⟨209014, 2883577, 14, 100662, 100912⟩ = (2949120, ⟨213390, 2949119, 6, 102789, 103021⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh45 : {_u : Unit // walk (win 2949120 65536 2000) 2949120 3014656 13457 2949120 0 0 ⟨213390, 2949119, 6, 102789, 103021⟩ = (3014656, ⟨217807, 3014653, 6, 104938, 105158⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh46 : {_u : Unit // walk (win 3014656 65536 2000) 3014656 3080192 13494 3014656 0 0 ⟨217807, 3014653, 6, 104938, 105158⟩ = (3080192, ⟨222165, 3080167, 8, 107072, 107252⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh47 : {_u : Unit // walk (win 3080192 65536 2000) 3080192 3145728 13417 3080192 0 0 ⟨222165, 3080167, 8, 107072, 107252⟩ = (3145728, ⟨226549, 3145721, 10, 109189, 109383⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh48 : {_u : Unit // walk (win 3145728 65536 2000) 3145728 3211264 13402 3145728 0 0 ⟨226549, 3145721, 10, 109189, 109383⟩ = (3211264, ⟨230984, 3211213, 6, 111359, 111503⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh49 : {_u : Unit // walk (win 3211264 65536 2000) 3211264 3276800 13386 3211264 0 0 ⟨230984, 3211213, 6, 111359, 111503⟩ = (3276800, ⟨235370, 3276799, 18, 113456, 113658⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh50 : {_u : Unit // walk (win 3276800 65536 2000) 3276800 3342336 13497 3276800 0 0 ⟨235370, 3276799, 18, 113456, 113658⟩ = (3342336, ⟨239725, 3342331, 8, 115591, 115742⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh51 : {_u : Unit // walk (win 3342336 65536 2000) 3342336 3407872 13486 3342336 0 0 ⟨239725, 3342331, 8, 115591, 115742⟩ = (3407872, ⟨244069, 3407857, 6, 117683, 117869⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh52 : {_u : Unit // walk (win 3407872 65536 2000) 3407872 3473408 13344 3407872 0 0 ⟨244069, 3407857, 6, 117683, 117869⟩ = (3473408, ⟨248429, 3473399, 16, 119812, 119956⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh53 : {_u : Unit // walk (win 3473408 65536 2000) 3473408 3538944 13371 3473408 0 0 ⟨248429, 3473399, 16, 119812, 119956⟩ = (3538944, ⟨252687, 3538933, 14, 121886, 122012⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh54 : {_u : Unit // walk (win 3538944 65536 2000) 3538944 3604480 13396 3538944 0 0 ⟨252687, 3538933, 14, 121886, 122012⟩ = (3604480, ⟨257024, 3604451, 24, 124034, 124060⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh55 : {_u : Unit // walk (win 3604480 65536 2000) 3604480 3670016 13334 3604480 0 0 ⟨257024, 3604451, 24, 124034, 124060⟩ = (3670016, ⟨261378, 3670013, 12, 126151, 126154⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh56 : {_u : Unit // walk (win 3670016 65536 2000) 3670016 3735552 13438 3670016 0 0 ⟨261378, 3670013, 12, 126151, 126154⟩ = (3735552, ⟨265772, 3735547, 6, 128265, 128282⟩)} :=
  ⟨(), by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sh57 : {_u : Unit // walk (win 3735552 65536 2000) 3735552 3769784 6985 3735552 0 0 ⟨265772, 3735547, 6, 128265, 128282⟩ = (3769784, ⟨268002, 3769783, 2, 129345, 129358⟩)} :=
  ⟨(), by decide +kernel⟩

theorem t0 (h : Inv 6 ⟨3, 5, 2, 1, 0⟩) : Inv 65536 ⟨6542, 65521, 2, 3135, 3097⟩ := by
  have H := walk_sound (win0_spec) (by norm_num : 65536 ≤ 0 + 65536) 14233 6 0 0 ⟨3, 5, 2, 1, 0⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh0.2] at H
  exact H
theorem t1 (h : Inv 65536 ⟨6542, 65521, 2, 3135, 3097⟩) : Inv 131072 ⟨12251, 131071, 8, 5886, 5818⟩ := by
  have H := walk_sound (win_spec 65536 (by norm_num) (by norm_num)) (by norm_num : 131072 ≤ 65536 + 65536) 13883 65536 0 0 ⟨6542, 65521, 2, 3135, 3097⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh1.2] at H
  exact H
theorem t2 (h : Inv 131072 ⟨12251, 131071, 8, 5886, 5818⟩) : Inv 196608 ⟨17704, 196597, 14, 8499, 8439⟩ := by
  have H := walk_sound (win_spec 131072 (by norm_num) (by norm_num)) (by norm_num : 196608 ≤ 131072 + 65536) 13805 131072 0 0 ⟨12251, 131071, 8, 5886, 5818⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh2.2] at H
  exact H
theorem t3 (h : Inv 196608 ⟨17704, 196597, 14, 8499, 8439⟩) : Inv 262144 ⟨23000, 262139, 6, 11042, 10989⟩ := by
  have H := walk_sound (win_spec 196608 (by norm_num) (by norm_num)) (by norm_num : 262144 ≤ 196608 + 65536) 13717 196608 0 0 ⟨17704, 196597, 14, 8499, 8439⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh3.2] at H
  exact H
theorem t4 (h : Inv 262144 ⟨23000, 262139, 6, 11042, 10989⟩) : Inv 327680 ⟨28223, 327673, 6, 13548, 13506⟩ := by
  have H := walk_sound (win_spec 262144 (by norm_num) (by norm_num)) (by norm_num : 327680 ≤ 262144 + 65536) 13730 262144 0 0 ⟨23000, 262139, 6, 11042, 10989⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh4.2] at H
  exact H
theorem t5 (h : Inv 327680 ⟨28223, 327673, 6, 13548, 13506⟩) : Inv 393216 ⟨33335, 393209, 6, 15999, 15973⟩ := by
  have H := walk_sound (win_spec 327680 (by norm_num) (by norm_num)) (by norm_num : 393216 ≤ 327680 + 65536) 13623 327680 0 0 ⟨28223, 327673, 6, 13548, 13506⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh5.2] at H
  exact H
theorem t6 (h : Inv 393216 ⟨33335, 393209, 6, 15999, 15973⟩) : Inv 458752 ⟨38368, 458747, 18, 18425, 18392⟩ := by
  have H := walk_sound (win_spec 393216 (by norm_num) (by norm_num)) (by norm_num : 458752 ≤ 393216 + 65536) 13728 393216 0 0 ⟨33335, 393209, 6, 15999, 15973⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh6.2] at H
  exact H
theorem t7 (h : Inv 458752 ⟨38368, 458747, 18, 18425, 18392⟩) : Inv 524288 ⟨43390, 524287, 18, 20830, 20825⟩ := by
  have H := walk_sound (win_spec 458752 (by norm_num) (by norm_num)) (by norm_num : 524288 ≤ 458752 + 65536) 13657 458752 0 0 ⟨38368, 458747, 18, 18425, 18392⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh7.2] at H
  exact H
theorem t8 (h : Inv 524288 ⟨43390, 524287, 18, 20830, 20825⟩) : Inv 589824 ⟨48340, 589811, 4, 23240, 23183⟩ := by
  have H := walk_sound (win_spec 524288 (by norm_num) (by norm_num)) (by norm_num : 589824 ≤ 524288 + 65536) 13603 524288 0 0 ⟨43390, 524287, 18, 20830, 20825⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh8.2] at H
  exact H
theorem t9 (h : Inv 589824 ⟨48340, 589811, 4, 23240, 23183⟩) : Inv 655360 ⟨53228, 655357, 6, 25588, 25550⟩ := by
  have H := walk_sound (win_spec 589824 (by norm_num) (by norm_num)) (by norm_num : 655360 ≤ 589824 + 65536) 13569 589824 0 0 ⟨48340, 589811, 4, 23240, 23183⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh9.2] at H
  exact H
theorem t10 (h : Inv 655360 ⟨53228, 655357, 6, 25588, 25550⟩) : Inv 720896 ⟨58096, 720887, 10, 27954, 27888⟩ := by
  have H := walk_sound (win_spec 655360 (by norm_num) (by norm_num)) (by norm_num : 720896 ≤ 655360 + 65536) 13590 655360 0 0 ⟨53228, 655357, 6, 25588, 25550⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh10.2] at H
  exact H
theorem t11 (h : Inv 720896 ⟨58096, 720887, 10, 27954, 27888⟩) : Inv 786432 ⟨62946, 786431, 12, 30272, 30229⟩ := by
  have H := walk_sound (win_spec 720896 (by norm_num) (by norm_num)) (by norm_num : 786432 ≤ 720896 + 65536) 13538 720896 0 0 ⟨58096, 720887, 10, 27954, 27888⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh11.2] at H
  exact H
theorem t12 (h : Inv 786432 ⟨62946, 786431, 12, 30272, 30229⟩) : Inv 851968 ⟨67763, 851957, 4, 32585, 32540⟩ := by
  have H := walk_sound (win_spec 786432 (by norm_num) (by norm_num)) (by norm_num : 851968 ≤ 786432 + 65536) 13516 786432 0 0 ⟨62946, 786431, 12, 30272, 30229⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh12.2] at H
  exact H
theorem t13 (h : Inv 851968 ⟨67763, 851957, 4, 32585, 32540⟩) : Inv 917504 ⟨72547, 917503, 32, 34922, 34836⟩ := by
  have H := walk_sound (win_spec 851968 (by norm_num) (by norm_num)) (by norm_num : 917504 ≤ 851968 + 65536) 13489 851968 0 0 ⟨67763, 851957, 4, 32585, 32540⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh13.2] at H
  exact H
theorem t14 (h : Inv 917504 ⟨72547, 917503, 32, 34922, 34836⟩) : Inv 983040 ⟨77279, 982981, 8, 37199, 37126⟩ := by
  have H := walk_sound (win_spec 917504 (by norm_num) (by norm_num)) (by norm_num : 983040 ≤ 917504 + 65536) 13570 917504 0 0 ⟨72547, 917503, 32, 34922, 34836⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh14.2] at H
  exact H
theorem t15 (h : Inv 983040 ⟨77279, 982981, 8, 37199, 37126⟩) : Inv 1048576 ⟨82025, 1048573, 2, 39494, 39402⟩ := by
  have H := walk_sound (win_spec 983040 (by norm_num) (by norm_num)) (by norm_num : 1048576 ≤ 983040 + 65536) 13622 983040 0 0 ⟨77279, 982981, 8, 37199, 37126⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh15.2] at H
  exact H
theorem t16 (h : Inv 1048576 ⟨82025, 1048573, 2, 39494, 39402⟩) : Inv 1114112 ⟨86756, 1114111, 48, 41814, 41648⟩ := by
  have H := walk_sound (win_spec 1048576 (by norm_num) (by norm_num)) (by norm_num : 1114112 ≤ 1048576 + 65536) 13488 1048576 0 0 ⟨82025, 1048573, 2, 39494, 39402⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh16.2] at H
  exact H
theorem t17 (h : Inv 1114112 ⟨86756, 1114111, 48, 41814, 41648⟩) : Inv 1179648 ⟨91465, 1179641, 4, 44072, 43921⟩ := by
  have H := walk_sound (win_spec 1114112 (by norm_num) (by norm_num)) (by norm_num : 1179648 ≤ 1114112 + 65536) 13529 1114112 0 0 ⟨86756, 1114111, 48, 41814, 41648⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh17.2] at H
  exact H
theorem t18 (h : Inv 1179648 ⟨91465, 1179641, 4, 44072, 43921⟩) : Inv 1245184 ⟨96113, 1245169, 20, 46306, 46179⟩ := by
  have H := walk_sound (win_spec 1179648 (by norm_num) (by norm_num)) (by norm_num : 1245184 ≤ 1179648 + 65536) 13617 1179648 0 0 ⟨91465, 1179641, 4, 44072, 43921⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh18.2] at H
  exact H
theorem t19 (h : Inv 1245184 ⟨96113, 1245169, 20, 46306, 46179⟩) : Inv 1310720 ⟨100786, 1310719, 26, 48567, 48432⟩ := by
  have H := walk_sound (win_spec 1245184 (by norm_num) (by norm_num)) (by norm_num : 1310720 ≤ 1245184 + 65536) 13598 1245184 0 0 ⟨96113, 1245169, 20, 46306, 46179⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh19.2] at H
  exact H
theorem t20 (h : Inv 1310720 ⟨100786, 1310719, 26, 48567, 48432⟩) : Inv 1376256 ⟨105407, 1376237, 6, 50785, 50671⟩ := by
  have H := walk_sound (win_spec 1310720 (by norm_num) (by norm_num)) (by norm_num : 1376256 ≤ 1310720 + 65536) 13508 1310720 0 0 ⟨100786, 1310719, 26, 48567, 48432⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh20.2] at H
  exact H
theorem t21 (h : Inv 1376256 ⟨105407, 1376237, 6, 50785, 50671⟩) : Inv 1441792 ⟨110056, 1441771, 14, 53039, 52912⟩ := by
  have H := walk_sound (win_spec 1376256 (by norm_num) (by norm_num)) (by norm_num : 1441792 ≤ 1376256 + 65536) 13519 1376256 0 0 ⟨105407, 1376237, 6, 50785, 50671⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh21.2] at H
  exact H
theorem t22 (h : Inv 1441792 ⟨110056, 1441771, 14, 53039, 52912⟩) : Inv 1507328 ⟨114700, 1507321, 20, 55255, 55159⟩ := by
  have H := walk_sound (win_spec 1441792 (by norm_num) (by norm_num)) (by norm_num : 1507328 ≤ 1441792 + 65536) 13533 1441792 0 0 ⟨110056, 1441771, 14, 53039, 52912⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh22.2] at H
  exact H
theorem t23 (h : Inv 1507328 ⟨114700, 1507321, 20, 55255, 55159⟩) : Inv 1572864 ⟨119268, 1572853, 12, 57438, 57381⟩ := by
  have H := walk_sound (win_spec 1507328 (by norm_num) (by norm_num)) (by norm_num : 1572864 ≤ 1507328 + 65536) 13538 1507328 0 0 ⟨114700, 1507321, 20, 55255, 55159⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh23.2] at H
  exact H
theorem t24 (h : Inv 1572864 ⟨119268, 1572853, 12, 57438, 57381⟩) : Inv 1638400 ⟨123841, 1638353, 4, 59606, 59626⟩ := by
  have H := walk_sound (win_spec 1572864 (by norm_num) (by norm_num)) (by norm_num : 1638400 ≤ 1572864 + 65536) 13538 1572864 0 0 ⟨119268, 1572853, 12, 57438, 57381⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh24.2] at H
  exact H
theorem t25 (h : Inv 1638400 ⟨123841, 1638353, 4, 59606, 59626⟩) : Inv 1703936 ⟨128413, 1703903, 4, 61819, 61818⟩ := by
  have H := walk_sound (win_spec 1638400 (by norm_num) (by norm_num)) (by norm_num : 1703936 ≤ 1638400 + 65536) 13570 1638400 0 0 ⟨123841, 1638353, 4, 59606, 59626⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh25.2] at H
  exact H
theorem t26 (h : Inv 1703936 ⟨128413, 1703903, 4, 61819, 61818⟩) : Inv 1769472 ⟨132937, 1769441, 10, 63989, 64051⟩ := by
  have H := walk_sound (win_spec 1703936 (by norm_num) (by norm_num)) (by norm_num : 1769472 ≤ 1703936 + 65536) 13475 1703936 0 0 ⟨128413, 1703903, 4, 61819, 61818⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh26.2] at H
  exact H
theorem t27 (h : Inv 1769472 ⟨132937, 1769441, 10, 63989, 64051⟩) : Inv 1835008 ⟨137524, 1835003, 4, 66208, 66270⟩ := by
  have H := walk_sound (win_spec 1769472 (by norm_num) (by norm_num)) (by norm_num : 1835008 ≤ 1769472 + 65536) 13540 1769472 0 0 ⟨132937, 1769441, 10, 63989, 64051⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh27.2] at H
  exact H
theorem t28 (h : Inv 1835008 ⟨137524, 1835003, 4, 66208, 66270⟩) : Inv 1900544 ⟨142071, 1900543, 2, 68409, 68466⟩ := by
  have H := walk_sound (win_spec 1835008 (by norm_num) (by norm_num)) (by norm_num : 1900544 ≤ 1835008 + 65536) 13484 1835008 0 0 ⟨137524, 1835003, 4, 66208, 66270⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh28.2] at H
  exact H
theorem t29 (h : Inv 1900544 ⟨142071, 1900543, 2, 68409, 68466⟩) : Inv 1966080 ⟨146605, 1966079, 30, 70576, 70668⟩ := by
  have H := walk_sound (win_spec 1900544 (by norm_num) (by norm_num)) (by norm_num : 1966080 ≤ 1900544 + 65536) 13571 1900544 0 0 ⟨142071, 1900543, 2, 68409, 68466⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh29.2] at H
  exact H
theorem t30 (h : Inv 1966080 ⟨146605, 1966079, 30, 70576, 70668⟩) : Inv 2031616 ⟨151128, 2031611, 12, 72773, 72851⟩ := by
  have H := walk_sound (win_spec 1966080 (by norm_num) (by norm_num)) (by norm_num : 2031616 ≤ 1966080 + 65536) 13473 1966080 0 0 ⟨146605, 1966079, 30, 70576, 70668⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh30.2] at H
  exact H
theorem t31 (h : Inv 2031616 ⟨151128, 2031611, 12, 72773, 72851⟩) : Inv 2097152 ⟨155611, 2097143, 10, 74912, 75033⟩ := by
  have H := walk_sound (win_spec 2031616 (by norm_num) (by norm_num)) (by norm_num : 2097152 ≤ 2031616 + 65536) 13468 2031616 0 0 ⟨151128, 2031611, 12, 72773, 72851⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh31.2] at H
  exact H
theorem t32 (h : Inv 2097152 ⟨155611, 2097143, 10, 74912, 75033⟩) : Inv 2162688 ⟨160144, 2162681, 18, 77099, 77242⟩ := by
  have H := walk_sound (win_spec 2097152 (by norm_num) (by norm_num)) (by norm_num : 2162688 ≤ 2097152 + 65536) 13440 2097152 0 0 ⟨155611, 2097143, 10, 74912, 75033⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh32.2] at H
  exact H
theorem t33 (h : Inv 2162688 ⟨160144, 2162681, 18, 77099, 77242⟩) : Inv 2228224 ⟨164598, 2228221, 12, 79265, 79386⟩ := by
  have H := walk_sound (win_spec 2162688 (by norm_num) (by norm_num)) (by norm_num : 2228224 ≤ 2162688 + 65536) 13464 2162688 0 0 ⟨160144, 2162681, 18, 77099, 77242⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh33.2] at H
  exact H
theorem t34 (h : Inv 2228224 ⟨164598, 2228221, 12, 79265, 79386⟩) : Inv 2293760 ⟨169084, 2293757, 6, 81413, 81582⟩ := by
  have H := walk_sound (win_spec 2228224 (by norm_num) (by norm_num)) (by norm_num : 2293760 ≤ 2228224 + 65536) 13500 2228224 0 0 ⟨164598, 2228221, 12, 79265, 79386⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh34.2] at H
  exact H
theorem t35 (h : Inv 2293760 ⟨169084, 2293757, 6, 81413, 81582⟩) : Inv 2359296 ⟨173514, 2359267, 6, 83571, 83714⟩ := by
  have H := walk_sound (win_spec 2293760 (by norm_num) (by norm_num)) (by norm_num : 2359296 ≤ 2293760 + 65536) 13453 2293760 0 0 ⟨169084, 2293757, 6, 81413, 81582⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh35.2] at H
  exact H
theorem t36 (h : Inv 2359296 ⟨173514, 2359267, 6, 83571, 83714⟩) : Inv 2424832 ⟨177974, 2424827, 4, 85730, 85860⟩ := by
  have H := walk_sound (win_spec 2359296 (by norm_num) (by norm_num)) (by norm_num : 2424832 ≤ 2359296 + 65536) 13352 2359296 0 0 ⟨173514, 2359267, 6, 83571, 83714⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh36.2] at H
  exact H
theorem t37 (h : Inv 2424832 ⟨177974, 2424827, 4, 85730, 85860⟩) : Inv 2490368 ⟨182420, 2490337, 8, 87844, 88035⟩ := by
  have H := walk_sound (win_spec 2424832 (by norm_num) (by norm_num)) (by norm_num : 2490368 ≤ 2424832 + 65536) 13451 2424832 0 0 ⟨177974, 2424827, 4, 85730, 85860⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh37.2] at H
  exact H
theorem t38 (h : Inv 2490368 ⟨182420, 2490337, 8, 87844, 88035⟩) : Inv 2555904 ⟨186866, 2555897, 4, 89977, 90189⟩ := by
  have H := walk_sound (win_spec 2490368 (by norm_num) (by norm_num)) (by norm_num : 2555904 ≤ 2490368 + 65536) 13407 2490368 0 0 ⟨182420, 2490337, 8, 87844, 88035⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh38.2] at H
  exact H
theorem t39 (h : Inv 2555904 ⟨186866, 2555897, 4, 89977, 90189⟩) : Inv 2621440 ⟨191308, 2621431, 44, 92093, 92370⟩ := by
  have H := walk_sound (win_spec 2555904 (by norm_num) (by norm_num)) (by norm_num : 2621440 ≤ 2555904 + 65536) 13483 2555904 0 0 ⟨186866, 2555897, 4, 89977, 90189⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh39.2] at H
  exact H
theorem t40 (h : Inv 2621440 ⟨191308, 2621431, 44, 92093, 92370⟩) : Inv 2686976 ⟨195746, 2686973, 24, 94265, 94509⟩ := by
  have H := walk_sound (win_spec 2621440 (by norm_num) (by norm_num)) (by norm_num : 2686976 ≤ 2621440 + 65536) 13449 2621440 0 0 ⟨191308, 2621431, 44, 92093, 92370⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh40.2] at H
  exact H
theorem t41 (h : Inv 2686976 ⟨195746, 2686973, 24, 94265, 94509⟩) : Inv 2752512 ⟨200167, 2752499, 6, 96412, 96647⟩ := by
  have H := walk_sound (win_spec 2686976 (by norm_num) (by norm_num)) (by norm_num : 2752512 ≤ 2686976 + 65536) 13447 2686976 0 0 ⟨195746, 2686973, 24, 94265, 94509⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh41.2] at H
  exact H
theorem t42 (h : Inv 2752512 ⟨200167, 2752499, 6, 96412, 96647⟩) : Inv 2818048 ⟨204613, 2818043, 10, 98556, 98773⟩ := by
  have H := walk_sound (win_spec 2752512 (by norm_num) (by norm_num)) (by norm_num : 2818048 ≤ 2752512 + 65536) 13513 2752512 0 0 ⟨200167, 2752499, 6, 96412, 96647⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh42.2] at H
  exact H
theorem t43 (h : Inv 2818048 ⟨204613, 2818043, 10, 98556, 98773⟩) : Inv 2883584 ⟨209014, 2883577, 14, 100662, 100912⟩ := by
  have H := walk_sound (win_spec 2818048 (by norm_num) (by norm_num)) (by norm_num : 2883584 ≤ 2818048 + 65536) 13411 2818048 0 0 ⟨204613, 2818043, 10, 98556, 98773⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh43.2] at H
  exact H
theorem t44 (h : Inv 2883584 ⟨209014, 2883577, 14, 100662, 100912⟩) : Inv 2949120 ⟨213390, 2949119, 6, 102789, 103021⟩ := by
  have H := walk_sound (win_spec 2883584 (by norm_num) (by norm_num)) (by norm_num : 2949120 ≤ 2883584 + 65536) 13350 2883584 0 0 ⟨209014, 2883577, 14, 100662, 100912⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh44.2] at H
  exact H
theorem t45 (h : Inv 2949120 ⟨213390, 2949119, 6, 102789, 103021⟩) : Inv 3014656 ⟨217807, 3014653, 6, 104938, 105158⟩ := by
  have H := walk_sound (win_spec 2949120 (by norm_num) (by norm_num)) (by norm_num : 3014656 ≤ 2949120 + 65536) 13457 2949120 0 0 ⟨213390, 2949119, 6, 102789, 103021⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh45.2] at H
  exact H
theorem t46 (h : Inv 3014656 ⟨217807, 3014653, 6, 104938, 105158⟩) : Inv 3080192 ⟨222165, 3080167, 8, 107072, 107252⟩ := by
  have H := walk_sound (win_spec 3014656 (by norm_num) (by norm_num)) (by norm_num : 3080192 ≤ 3014656 + 65536) 13494 3014656 0 0 ⟨217807, 3014653, 6, 104938, 105158⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh46.2] at H
  exact H
theorem t47 (h : Inv 3080192 ⟨222165, 3080167, 8, 107072, 107252⟩) : Inv 3145728 ⟨226549, 3145721, 10, 109189, 109383⟩ := by
  have H := walk_sound (win_spec 3080192 (by norm_num) (by norm_num)) (by norm_num : 3145728 ≤ 3080192 + 65536) 13417 3080192 0 0 ⟨222165, 3080167, 8, 107072, 107252⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh47.2] at H
  exact H
theorem t48 (h : Inv 3145728 ⟨226549, 3145721, 10, 109189, 109383⟩) : Inv 3211264 ⟨230984, 3211213, 6, 111359, 111503⟩ := by
  have H := walk_sound (win_spec 3145728 (by norm_num) (by norm_num)) (by norm_num : 3211264 ≤ 3145728 + 65536) 13402 3145728 0 0 ⟨226549, 3145721, 10, 109189, 109383⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh48.2] at H
  exact H
theorem t49 (h : Inv 3211264 ⟨230984, 3211213, 6, 111359, 111503⟩) : Inv 3276800 ⟨235370, 3276799, 18, 113456, 113658⟩ := by
  have H := walk_sound (win_spec 3211264 (by norm_num) (by norm_num)) (by norm_num : 3276800 ≤ 3211264 + 65536) 13386 3211264 0 0 ⟨230984, 3211213, 6, 111359, 111503⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh49.2] at H
  exact H
theorem t50 (h : Inv 3276800 ⟨235370, 3276799, 18, 113456, 113658⟩) : Inv 3342336 ⟨239725, 3342331, 8, 115591, 115742⟩ := by
  have H := walk_sound (win_spec 3276800 (by norm_num) (by norm_num)) (by norm_num : 3342336 ≤ 3276800 + 65536) 13497 3276800 0 0 ⟨235370, 3276799, 18, 113456, 113658⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh50.2] at H
  exact H
theorem t51 (h : Inv 3342336 ⟨239725, 3342331, 8, 115591, 115742⟩) : Inv 3407872 ⟨244069, 3407857, 6, 117683, 117869⟩ := by
  have H := walk_sound (win_spec 3342336 (by norm_num) (by norm_num)) (by norm_num : 3407872 ≤ 3342336 + 65536) 13486 3342336 0 0 ⟨239725, 3342331, 8, 115591, 115742⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh51.2] at H
  exact H
theorem t52 (h : Inv 3407872 ⟨244069, 3407857, 6, 117683, 117869⟩) : Inv 3473408 ⟨248429, 3473399, 16, 119812, 119956⟩ := by
  have H := walk_sound (win_spec 3407872 (by norm_num) (by norm_num)) (by norm_num : 3473408 ≤ 3407872 + 65536) 13344 3407872 0 0 ⟨244069, 3407857, 6, 117683, 117869⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh52.2] at H
  exact H
theorem t53 (h : Inv 3473408 ⟨248429, 3473399, 16, 119812, 119956⟩) : Inv 3538944 ⟨252687, 3538933, 14, 121886, 122012⟩ := by
  have H := walk_sound (win_spec 3473408 (by norm_num) (by norm_num)) (by norm_num : 3538944 ≤ 3473408 + 65536) 13371 3473408 0 0 ⟨248429, 3473399, 16, 119812, 119956⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh53.2] at H
  exact H
theorem t54 (h : Inv 3538944 ⟨252687, 3538933, 14, 121886, 122012⟩) : Inv 3604480 ⟨257024, 3604451, 24, 124034, 124060⟩ := by
  have H := walk_sound (win_spec 3538944 (by norm_num) (by norm_num)) (by norm_num : 3604480 ≤ 3538944 + 65536) 13396 3538944 0 0 ⟨252687, 3538933, 14, 121886, 122012⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh54.2] at H
  exact H
theorem t55 (h : Inv 3604480 ⟨257024, 3604451, 24, 124034, 124060⟩) : Inv 3670016 ⟨261378, 3670013, 12, 126151, 126154⟩ := by
  have H := walk_sound (win_spec 3604480 (by norm_num) (by norm_num)) (by norm_num : 3670016 ≤ 3604480 + 65536) 13334 3604480 0 0 ⟨257024, 3604451, 24, 124034, 124060⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh55.2] at H
  exact H
theorem t56 (h : Inv 3670016 ⟨261378, 3670013, 12, 126151, 126154⟩) : Inv 3735552 ⟨265772, 3735547, 6, 128265, 128282⟩ := by
  have H := walk_sound (win_spec 3670016 (by norm_num) (by norm_num)) (by norm_num : 3735552 ≤ 3670016 + 65536) 13438 3670016 0 0 ⟨261378, 3670013, 12, 126151, 126154⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh56.2] at H
  exact H
theorem t57 (h : Inv 3735552 ⟨265772, 3735547, 6, 128265, 128282⟩) : Inv 3769784 ⟨268002, 3769783, 2, 129345, 129358⟩ := by
  have H := walk_sound (win_spec 3735552 (by norm_num) (by norm_num)) (by norm_num : 3769784 ≤ 3735552 + 65536) 6985 3735552 0 0 ⟨265772, 3735547, 6, 128265, 128282⟩
    (by norm_num) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero r)) h
  rw [sh57.2] at H
  exact H

theorem final : Inv 3769784 ⟨268002, 3769783, 2, 129345, 129358⟩ :=
  t57 (t56 (t55 (t54 (t53 (t52 (t51 (t50 (t49 (t48 (t47 (t46 (t45 (t44 (t43 (t42 (t41 (t40 (t39 (t38 (t37 (t36 (t35 (t34 (t33 (t32 (t31 (t30 (t29 (t28 (t27 (t26 (t25 (t24 (t23 (t22 (t21 (t20 (t19 (t18 (t17 (t16 (t15 (t14 (t13 (t12 (t11 (t10 (t9 (t8 (t7 (t6 (t5 (t4 (t3 (t2 (t1 (t0 (base))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end OMA.A92243Walk

theorem OMA.solution : OMA.R_OeisA92243_conjecture5_R1.H1 := by
  intro M hM
  refine ⟨268001, by omega, by norm_num, ?_⟩
  obtain ⟨_, _, _, _, _, ha⟩ := OMA.A92243Walk.final
  have ha' : OeisA92243.a 268001 = ((129345 : ℕ) : ℤ) - ((129358 : ℕ) : ℤ) := ha
  rw [ha']
  norm_num
