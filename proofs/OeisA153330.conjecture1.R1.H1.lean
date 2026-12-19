import OMAReductions.R_OeisA153330_conjecture1_R1
import Mathlib

/-!
Pair the two Collatz trajectories at equal numbers of divisions by two. The
accelerated map performs one division by two, preceded by an odd step when
needed. With the trajectory having fewer odd steps written first, the state
$y = 3^i x + d$ records the difference $i$ of the odd-step counts and the
offset $d$. Its update depends only on the parity of $x$. Either parity
occurs equally often on each affine family with odd slope. A finite
certificate of integer weights bounds the proportion that reach $(0,0)$.
-/

namespace A153330H1

open Function Finset

private abbrev State := ℕ × ℤ

private def oddBit (x : ℤ) : Bool := x % 2 == 1

private def step (x : ℤ) : ℤ :=
  (if oddBit x then 3 * x + 1 else x) / 2

private def next : State → Bool → State
  | (i, d), p =>
    if d % 2 = 0 then
      if p then (i, (3 * d + 1 - 3 ^ i) / 2) else (i, d / 2)
    else if p then
      match i with
      | 0 => (1, (1 - 3 * d) / 2)
      | j + 1 => (j, (d - 3 ^ j) / 2)
    else (i + 1, (3 * d + 1) / 2)

private def swap (s : State) (p : Bool) : Bool :=
  (s.1 == 0) && (s.2 % 2 != 0) && p

private def stepFirst (s : State) (x : ℤ) : ℤ :=
  step (x + if swap s (oddBit x) then s.2 else 0)

private def accepts : ℕ → State → ℤ → Bool
  | 0, s, _ => s == (0, 0)
  | n + 1, s, x => accepts n (next s (oddBit x)) (stepFirst s x)

private def paths : ℕ → State → ℕ
  | 0, s => if s = (0, 0) then 1 else 0
  | n + 1, s => paths n (next s false) + paths n (next s true)

private lemma next_zero (p : Bool) : next (0, 0) p = (0, 0) := by
  cases p <;> decide

private lemma paths_zero (n : ℕ) : paths n (0, 0) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [paths, next_zero, next_zero, ih, pow_succ]
    omega

private lemma mod_two_pow_three (i : ℕ) : (3 : ℤ) ^ i % 2 = 1 := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ, Int.mul_emod, ih]; decide

private lemma oddBit_of_even {x : ℤ} (h : x % 2 = 0) : oddBit x = false := by
  simp [oddBit, h]

private lemma oddBit_of_odd {x : ℤ} (h : x % 2 = 1) : oddBit x = true := by
  simp [oddBit, h]

private lemma mod_two_cases (x : ℤ) : x % 2 = 0 ∨ x % 2 = 1 := by omega

private lemma twice_step (x : ℤ) :
    2 * step x = if oddBit x then 3 * x + 1 else x := by
  rcases mod_two_cases x with h | h
  · simp only [step, oddBit_of_even h, Bool.false_eq_true, if_false]
    omega
  · simp only [step, oddBit_of_odd h, if_true]
    omega

private lemma mod_second (i : ℕ) (x d : ℤ) :
    (3 ^ i * x + d) % 2 = (x % 2 + d % 2) % 2 := by
  conv_lhs => rw [Int.add_emod, Int.mul_emod, mod_two_pow_three, one_mul, Int.emod_emod]

private lemma oddBit_affine (a z : ℤ) (q : ℕ) :
    oddBit (a * (2 * q) + z) = oddBit z := by
  have hp : (a * (2 * (q : ℤ)) + z) % 2 = z % 2 := by
    rw [show a * (2 * (q : ℤ)) + z = 2 * (a * q) + z by ring]
    omega
  simp [oddBit, hp]

private lemma step_affine (a z : ℤ) (q : ℕ) :
    step (a * (2 * q) + z) = (if oddBit z then 3 * a else a) * q + step z := by
  have ht := twice_step (a * (2 * (q : ℤ)) + z)
  have hz := twice_step z
  rw [oddBit_affine] at ht
  cases h : oddBit z <;> simp only [h, Bool.false_eq_true, if_false, if_true] at ht hz ⊢
  <;> linarith

private lemma card_split (m : ℕ) (f : ℕ → Bool) :
    ((range (2 * m)).filter (fun q => f q = true)).card =
      ((range m).filter (fun q => f (2 * q) = true)).card +
      ((range m).filter (fun q => f (2 * q + 1) = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [card_filter] at ih ⊢
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    omega

private lemma stepFirst_affine (s : State) (a z : ℤ) (q : ℕ) :
    let b := if swap s (oddBit z) then s.2 else 0
    stepFirst s (a * (2 * q) + z) =
      (if oddBit (z + b) then 3 * a else a) * q + step (z + b) := by
  unfold stepFirst
  rw [oddBit_affine, add_assoc]
  exact step_affine a _ q

private lemma card_accepts (n m : ℕ) (s : State) (a b : ℤ) (ha : a % 2 = 1) :
    ((range (2 ^ n * m)).filter (fun q : ℕ => accepts n s (a * (q : ℤ) + b) = true)).card =
      m * paths n s := by
  induction n generalizing s a b with
  | zero =>
    by_cases h : s = (0, 0)
    · simp [accepts, paths, h]
    · simp [accepts, paths, h]
  | succ n ih =>
    rw [show 2 ^ (n + 1) * m = 2 * (2 ^ n * m) by rw [pow_succ]; ring, card_split]
    have branch (i : ℕ) :
        ((range (2 ^ n * m)).filter
          (fun q : ℕ => accepts (n + 1) s (a * ((2 * q + i : ℕ) : ℤ) + b) = true)).card =
        m * paths n (next s (oddBit (a * i + b))) := by
      let z : ℤ := a * i + b
      let d : ℤ := if swap s (oddBit z) then s.2 else 0
      let A : ℤ := if oddBit (z + d) then 3 * a else a
      have hA : A % 2 = 1 := by
        dsimp only [A]
        split
        · rw [Int.mul_emod, ha]; decide
        · exact ha
      rw [← ih _ A (step (z + d)) hA]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro q _
      push_cast
      rw [show a * (2 * (q : ℤ) + i) + b = a * (2 * (q : ℤ)) + z by dsimp [z]; ring]
      rw [accepts, stepFirst_affine, oddBit_affine]
    have h₀ := branch 0
    simp only [Nat.add_zero, Nat.cast_zero, mul_zero, zero_add] at h₀
    rw [h₀, branch 1, Nat.cast_one, mul_one, paths, Nat.mul_add]
    rcases mod_two_cases b with hb | hb
    · have hba : (a + b) % 2 = 1 := by omega
      rw [oddBit_of_even hb, oddBit_of_odd hba]
    · have hba : (a + b) % 2 = 0 := by omega
      rw [oddBit_of_odd hb, oddBit_of_even hba, add_comm]

private lemma next_geometry (i : ℕ) (d x : ℤ) :
    let y : ℤ := 3 ^ i * x + d
    let s' := next (i, d) (oddBit x)
    if swap (i, d) (oddBit x) then
      step x = 3 ^ s'.1 * step y + s'.2 ∧
        (oddBit x).toNat = i + (oddBit y).toNat + s'.1
    else
      step y = 3 ^ s'.1 * step x + s'.2 ∧
        i + (oddBit y).toNat = (oddBit x).toNat + s'.1 := by
  dsimp only
  have hx := twice_step x
  have hy := twice_step (3 ^ i * x + d)
  have hy_mod := mod_second i x d
  have hpow := mod_two_pow_three i
  rcases mod_two_cases d with hd | hd <;> rcases mod_two_cases x with hp | hp
  · have hq : (3 ^ i * x + d) % 2 = 0 := by omega
    simp [next, swap, hd, oddBit_of_even hp, oddBit_of_even hq] at hx hy ⊢
    have hc : 2 * (d / 2) = d := by omega
    have ht : 2 * step (3 ^ i * x + d) = 2 * (3 ^ i * step x + d / 2) := by
      linear_combination hy - (3 : ℤ) ^ i * hx - hc
    omega
  · have hq : (3 ^ i * x + d) % 2 = 1 := by omega
    simp [next, swap, hd, oddBit_of_odd hp, oddBit_of_odd hq] at hx hy ⊢
    have hc : 2 * ((3 * d + 1 - (3 : ℤ) ^ i) / 2) = 3 * d + 1 - 3 ^ i := by omega
    have ht :
        2 * step (3 ^ i * x + d) = 2 * (3 ^ i * step x + (3 * d + 1 - 3 ^ i) / 2) := by
      linear_combination hy - (3 : ℤ) ^ i * hx - hc
    omega
  · have hq : (3 ^ i * x + d) % 2 = 1 := by omega
    have hd' : d % 2 ≠ 0 := by omega
    simp [next, swap, hd', oddBit_of_even hp, oddBit_of_odd hq] at hx hy ⊢
    have hc : 2 * ((3 * d + 1) / 2) = 3 * d + 1 := by omega
    have ht : 2 * step (3 ^ i * x + d) = 2 * (3 ^ (i + 1) * step x + (3 * d + 1) / 2) := by
      rw [pow_succ]
      linear_combination hy - ((3 : ℤ) ^ i * 3) * hx - hc
    omega
  · have hq : (3 ^ i * x + d) % 2 = 0 := by omega
    have hd' : d % 2 ≠ 0 := by omega
    simp only [oddBit_of_odd hp, oddBit_of_even hq, if_true, Bool.false_eq_true, if_false] at hx hy
    cases i with
    | zero =>
      have hq' : oddBit (x + d) = false := by simpa using oddBit_of_even hq
      simp [next, swap, hd', oddBit_of_odd hp, hq'] at hy ⊢
      have hc : 2 * ((1 - 3 * d) / 2) = 1 - 3 * d := by omega
      omega
    | succ j =>
      simp [next, swap, hd', oddBit_of_odd hp, oddBit_of_even hq] at ⊢
      have hj := mod_two_pow_three j
      have hc : 2 * ((d - (3 : ℤ) ^ j) / 2) = d - 3 ^ j := by omega
      have ht :
          2 * step (3 ^ (j + 1) * x + d) = 2 * (3 ^ j * step x + (d - 3 ^ j) / 2) := by
        rw [pow_succ] at hy ⊢
        linear_combination hy - (3 : ℤ) ^ j * hx - hc
      omega

private def trace : ℕ → ℤ → ℤ × ℕ
  | 0, x => (x, 0)
  | n + 1, x =>
    let p := trace n (step x)
    (p.1, p.2 + (oddBit x).toNat)

private lemma accepts_sound (n : ℕ) (s : State) (x : ℤ)
    (h : accepts n s x = true) :
    let y : ℤ := 3 ^ s.1 * x + s.2
    (trace n x).1 = (trace n y).1 ∧ (trace n x).2 = s.1 + (trace n y).2 := by
  induction n generalizing s x with
  | zero =>
    have hs : s = (0, 0) := by simpa [accepts] using h
    subst s
    simp [trace]
  | succ n ih =>
    obtain ⟨i, d⟩ := s
    let y : ℤ := 3 ^ i * x + d
    let s' := next (i, d) (oddBit x)
    have hg := next_geometry i d x
    change (if swap (i, d) (oddBit x) then
        step x = 3 ^ s'.1 * step y + s'.2 ∧ (oddBit x).toNat = i + (oddBit y).toNat + s'.1
      else
        step y = 3 ^ s'.1 * step x + s'.2 ∧ i + (oddBit y).toNat = (oddBit x).toNat + s'.1)
      at hg
    change accepts n s' (stepFirst (i, d) x) = true at h
    change (trace n (step x)).1 = (trace n (step y)).1 ∧
      (trace n (step x)).2 + (oddBit x).toNat =
        i + ((trace n (step y)).2 + (oddBit y).toNat)
    cases hs : swap (i, d) (oddBit x)
    · rw [show stepFirst (i, d) x = step x by simp [stepFirst, hs]] at h
      rw [if_neg (by simp [hs])] at hg
      obtain ⟨hv, hc⟩ := hg
      obtain ⟨he, hn⟩ := ih s' (step x) h
      rw [← hv] at he hn
      exact ⟨he, by omega⟩
    · have hswap : i = 0 := by
        have hh := hs
        simp [swap] at hh
        exact hh.1.1
      rw [show stepFirst (i, d) x = step y by
        unfold stepFirst
        rw [if_pos hs]
        simp [y, hswap]] at h
      rw [if_pos hs] at hg
      obtain ⟨hv, hc⟩ := hg
      obtain ⟨he, hn⟩ := ih s' (step y) h
      rw [← hv] at he hn
      exact ⟨he.symm, by omega⟩

private lemma trace_succ (n : ℕ) (x : ℤ) :
    trace (n + 1) x =
      (step (trace n x).1, (trace n x).2 + (oddBit (trace n x).1).toNat) := by
  induction n generalizing x with
  | zero => simp [trace]
  | succ n ih =>
    change ((trace (n + 1) (step x)).1, (trace (n + 1) (step x)).2 + (oddBit x).toNat) =
      (step (trace n (step x)).1,
        (trace n (step x)).2 + (oddBit x).toNat + (oddBit (trace n (step x)).1).toNat)
    rw [ih]
    simp only [Prod.mk.injEq, true_and]
    omega

private abbrev evens (t r : ℕ) :=
  ((range t).filter (fun u => (OeisA153330.collatzStep^[u]) r % 2 = 0)).card

private lemma evens_succ (t r : ℕ) :
    evens (t + 1) r = evens t r + if (OeisA153330.collatzStep^[t]) r % 2 = 0 then 1 else 0 :=
  OMA.R_OeisA153330_conjecture1_R1.evenSteps_succ t r

private lemma trace_collatz (n r : ℕ) :
    let p := trace n (r : ℤ)
    p.1 = ((OeisA153330.collatzStep^[n + p.2]) r : ℤ) ∧
      evens (n + p.2) r = n ∧ p.2 ≤ n := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    let p := trace n (r : ℤ)
    let t := n + p.2
    let x := (OeisA153330.collatzStep^[t]) r
    obtain ⟨hx, he, ho⟩ : p.1 = (x : ℤ) ∧ evens t r = n ∧ p.2 ≤ n := ih
    rw [trace_succ]
    change step p.1 =
      ((OeisA153330.collatzStep^[n + 1 + (p.2 + (oddBit p.1).toNat)]) r : ℤ) ∧
      evens (n + 1 + (p.2 + (oddBit p.1).toNat)) r = n + 1 ∧
      p.2 + (oddBit p.1).toNat ≤ n + 1
    rw [hx]
    have hmod : (x : ℤ) % 2 = ((x % 2 : ℕ) : ℤ) := (Int.natCast_mod x 2).symm
    by_cases h : x % 2 = 0
    · have hp : oddBit (x : ℤ) = false := oddBit_of_even (by simp [hmod, h])
      simp only [hp, Bool.toNat_false, add_zero]
      rw [show n + 1 + p.2 = t + 1 by dsimp [t]; omega,
        iterate_succ_apply', evens_succ]
      change step (x : ℤ) = (OeisA153330.collatzStep x : ℤ) ∧
        evens t r + (if x % 2 = 0 then 1 else 0) = n + 1 ∧ p.2 ≤ n + 1
      simp [step, hp, OeisA153330.collatzStep, h, Int.natCast_ediv, he, show p.2 ≤ n + 1 by omega]
    · have hp : oddBit (x : ℤ) = true := oddBit_of_odd (by omega)
      have hy : (3 * x + 1) % 2 = 0 := by omega
      simp only [hp, Bool.toNat_true]
      rw [show n + 1 + (p.2 + 1) = t + 1 + 1 by dsimp [t]; omega,
        evens_succ, evens_succ,
        iterate_succ_apply', iterate_succ_apply']
      change step (x : ℤ) = (OeisA153330.collatzStep (OeisA153330.collatzStep x) : ℤ) ∧
        evens t r + (if x % 2 = 0 then 1 else 0) +
          (if OeisA153330.collatzStep x % 2 = 0 then 1 else 0) = n + 1 ∧
        p.2 + 1 ≤ n + 1
      simp [OeisA153330.collatzStep, hy, step, hp, Int.natCast_ediv, h, he, ho]

private lemma accept_witness (n r : ℕ) (h : accepts n (0, 1) (r : ℤ) = true) :
    ∃ t ≤ 2 * n, evens t r = n ∧ evens t (r + 1) = n ∧
      (OeisA153330.collatzStep^[t]) r = (OeisA153330.collatzStep^[t]) (r + 1) := by
  have hh := accepts_sound n (0, 1) (r : ℤ) h
  simp at hh
  let p := trace n (r : ℤ)
  let q := trace n ((r + 1 : ℕ) : ℤ)
  obtain ⟨hv, hc⟩ : p.1 = q.1 ∧ p.2 = q.2 := by simpa [p, q] using hh
  obtain ⟨hp, hep, hle⟩ : p.1 = ((OeisA153330.collatzStep^[n + p.2]) r : ℤ) ∧
      evens (n + p.2) r = n ∧ p.2 ≤ n := trace_collatz n r
  obtain ⟨hq, heq, _⟩ : q.1 = ((OeisA153330.collatzStep^[n + q.2]) (r + 1) : ℤ) ∧
      evens (n + q.2) (r + 1) = n ∧ q.2 ≤ n := trace_collatz n (r + 1)
  rw [← hc] at hq heq
  refine ⟨n + p.2, by omega, hep, heq, ?_⟩
  exact_mod_cast hp.symm.trans (hv.trans hq)


/- Hold the success state at full weight and start all other states at zero.
On states reachable from (0,1) inside the rectangle 0 ≤ i ≤ 6, |d| ≤ 256, iterate
the floored mean of the two successor weights minus one, truncated at zero.
At a fixed point, every nonsuccess state of positive weight lies at least one
unit below the mean of its successors. The proof uses these local inequalities. -/

private def scale : ℕ := 8192

/-- Each row gives the weights for one exponent difference, in order of offset
starting at $-256$. Each entry packs 16 weights from least to most significant
in base $2^{16}$. -/
private def weightRows : List (List ℕ) := [
  [
    0x14c0000000000000000,
    0x0,
    0x1f000000000000000000000000000000000,
    0x1f80000000000000000000000000000000000000000,
    0x0,
    0x21d0000000000000000000002ee0000000000fc00000000000000000000,
    0x18f0000,
    0x3ac00000000021100000000000000000000024a00000000039f,
    0x3340264000002c0000000000000024f0000000000000000029b00000000,
    0x3f0000003f200000000000003560000037f039c000003e20000000000000475,
    0x43d000000000493045b0000041405150000042503e400000000041b0000050e,
    0x562052e000004ee051a0000055004bf0000000004e10000047004290000,
    0x613000005ad05d705ac05aa055c05ff056f059700000592055000000538065b,
    0x6d406c206b806c006890691062306d60000068e06600681063b060505ef0680,
    0x7d907d807b5081d07e607a3071f07b306fe07410719076d071d070106ab07ab,
    0x10190d3b0a600b5a0aaf097b08ba0a000899093b087408a80861084f07ca08d8,
    0x7ca084f086108a80874093b08990a0008ba097b0aaf0b5a0a600d3b10192000,
    0x6ab0701071d076d0719074106fe07b3071f07a307e6081d07b507d807d908d8,
    0x5ef0605063b06810660068e0632000006230691068906c006b806c206d407ab,
    0x538054c05500000055c0000056f05ff000005aa05ac05d705ad05e900000680,
    0x4700444000004d604ee0000055004bb000004ee053300000562055d0000,
    0x3d2000003ef043c00000000042700000000045c00000493041d0000043d0000,
    0x3550000000003e2000000000000045d000003a603c7000003f2000000000000,
    0x29b00000000000002a700000000024c000002c000000000000003880000,
    0x27600000000000000000000000000000000025b0000,
    0x2e60000000001a1000000000000000000000000000000000000,
    0x21d00000000,
    0x0,
    0x0,
    0x0,
    0x15f0000000000000000000000000000000000000000],
  [
    0x1260000000000000000000000000000000001ec0000000000000000000001fb,
    0x1310000000002180000000000000000000001fc00000000,
    0x1cd00000000023c0000000000000000000000000000000002390000,
    0x1f700000000027c0000000000000000000002430000000001aa000000000000,
    0x2880000000001f100000000000000000000020c00000000000000000000,
    0x38500000000032a00000000029d0000000002890000,
    0x3900000000003e100000000038c000000000383000000000311000000000335,
    0x41d0000000003b70000000003af0000000003a00000000003e500000000,
    0x3f804320000042b03fb000003e600000000041803da0000044b03f8,
    0x4f904fa000004e10489000004a400000000048a047a0000044e04c8000004a9,
    0x554052000000512053d000005140513000004ce04fe0000052504ff0000,
    0x5c00000059705b600000590059100000586058b0000055504f0000005600546,
    0x61606390000063205e20000060d062a000005dd05d1000005ac0627000005fb,
    0x6ca06990000066f06b5000006a906920000065f06730000065f06670000,
    0x7640000079007a80000075207300000072007060000074406a80000072c06ff,
    0xc1b0b1100000a0a08640000090608b60000082607dc00000765082b000007ea,
    0x9d0099c000009500a4300000c5b0a6e00000ab90f680000141a141d0000,
    0x7a10000082808ac0000089508890000084508f800000934081a000009010a4f,
    0x6fa0792000007de07330000078b07ce00000790081500000777084a000008a3,
    0x6ba06810000066b06fa0000070806b800000741074d0000079507350000,
    0x58b000006080649000006a30636000006510658000006e20652000006c706f7,
    0x54d059c000005d50561000005a605f5000005cf05d5000005660610000005fa,
    0x53304e8000004ee05970000053b00000000057d05cc000005c305850000,
    0x40100000424046a0000049700000000042904b100000492042b000005050000,
    0x3c100000000044100000000041b00000000049a00000000040e00000000046e,
    0x3f000000000032b00000000040500000000040500000000045300000000,
    0x22d0000000003e90000000003270000000003b00000000000000000,
    0x1e800000000000000000000021d0000000002af0000000002120000000002f9,
    0x1e20000000002e50000000000000000000002c100000000,
    0x2730000000000000000000002ca00000000022d0000,
    0x1250000000002570000000000000000000002140000000001c3000000000000,
    0x1ff00000000000000000000000000000000015200000000000000000000],
  [
    0x1ee0000000000000000000000000000000001fb000000000000,
    0x23a0000000000000000000000000000000001fc00000000000000000000,
    0x2630000000000000000000000000000,
    0x243000000000000000000000000000000000228,
    0x26600000000027e00000000000000000000027e00000000023d00000000,
    0x34200000000000000000000000000000000025c0000000000000000,
    0x3e100000000000000000000036800000000037300000000000000000000034c,
    0x3aa000003ee00000000039a00000000000000000000038100000000,
    0x476000003c003d7000003ed00000000000003de000003b50000000003c70000,
    0x4af04730000046f000000000000045300000464000000000485000000000000,
    0x4af00000000000004ba000004a404ce000004b0000000000000047c0000,
    0x504050e0000051d04a10000053000000000000004ed000004ad04ad,
    0x581056e0000055c05880000052b00000000054b055e00000540052f0000051d,
    0x5ba05b8000005e105a8000005a805990000058905b10000058305500000,
    0x64c0000061206360000064805d900000632060c000005e705e8000005b105cd,
    0x81f0744000006fb07580000066b069c000006b406b100000691064d00000640,
    0xa6507f200000a7f0b7f000008390cd800000c82083c0000083d085e0000,
    0x83c0000079e0968000008040000000007fa090d000009c009c4000007f408fb,
    0x77b073d0000080300000000072a09090000086d078a0000081900000000087e,
    0x6fb00000000000006fa00000855072c0000071800000000000007210000,
    0x70c000006ba0651000006d800000000000006dc000006820740,
    0x601000006040000000005bc00000000000005e800000659060e00000744,
    0x5ae0000000005ec000000000000060d000005d30000000005e600000000,
    0x49d0000000000000490000004f5000000000582000000000000063e,
    0x4ad0000000000000000000004890000000004cd00000000000000000000051e,
    0x51400000000000000000000048c00000000,
    0x2e900000000040d0000000000000000000004290000000004330000,
    0x2cd0000000002ff0000000000000000000000000000000002f9000000000000,
    0x3050000000000000000000000000000000002c100000000000000000000,
    0x2ca0000000000000000000000000000,
    0x21400000000000000000000000000000000031e,
    0x23400000000000000000000000000000000024700000000],
  [
    0x1660000000000000000000000000000000001d4000000000000,
    0x1e200000000000000000000000000000000000000000000000000000000,
    0x17f00000000023a0000000000000000000001ea0000,
    0x1bf000000000228000000000000000000000000000000000000,
    0x2380000000001d000000000,
    0x2e30000000000000000000003120000000001b10000000000000000,
    0x3280000000000000000000002e900000000029f0000000000000000000002bd,
    0x31100000340029b000002fc00000000000002b5000002e400000000,
    0x3c600000334030d000002ca00000000000002cf000002e00340000003110000,
    0x3db0381000003710000000000000379000002d60300000003ad000000000000,
    0x3b00000000003be03650000039203e10000038303730000036203a20000,
    0x428000003ba03c00000038303e8000003ff038d0000038303da000003ce03a9,
    0x4470402000003e203fd0000041d0412000003e503c7000003e2039a000003e5,
    0x44f043f0000043c03f8000004150467000003e903ff0000040004280000,
    0x4bb0000046f042e0000043204530000047404440000044b045c00000460041f,
    0x53004c60000049904a2000004a90485000004750467000004a9047b0000045f,
    0x52e05800000059904c5000004e90576000004e804a5000004a404d60000,
    0x6d400000730062e0000057d00000000000005620000052d07c3000005980540,
    0x6ab0000000005a300000000000005eb000006b2069b000005b4000000000579,
    0x63d00000000000000000000061605e9000005e600000000000006860000,
    0x5e4000005ff00000000060000000000000005d600000000059e,
    0x578000000000571000000000000000000000000000005c50000000005a9,
    0x52d00000000056900000000000005860000051800000000056500000000,
    0x4e600000000000005bd000000000000000000000000000000000000,
    0x447000000000000000000000447,
    0x48800000000047300000000000000000000000000000000,
    0x48d0000,
    0x2bb0000000000000000000002b70000000002f3000000000000,
    0x2c200000000000000000000000000000000000000000000000000000000,
    0x3050000000000000000000000000000,
    0x0,
    0x2dd00000000],
  [
    0x14c00000000010e000000000000000000000118000000000159000000000000,
    0x1280000000000000000000000df00000000018700000000000000000000,
    0x10e00000000016600000000000000000000019f0000,
    0x1080000000001e20000000000000000000001850000000000ce,
    0x14d0000000001bb00000000000000000000017f00000000011600000000,
    0x23f000001fe00000000000002420000024f00000000013c0000000000000000,
    0x23100000000013702030000024400ef0000013c0000000002010124000000b7,
    0x22002140000024301c90000019a00000000000001c0000001eb02220000,
    0x2530000022e01c1000001ed02510000024a021e000001c902320000022f0152,
    0x2710213000001cf026b0000026c019f0000022a021e0000026802120000017c,
    0x26f024500000281027b000001d6029c0000020f01ec00000228022e0000,
    0x2bc0000024802280000026b027f000002a90270000001e1027a0000024b0171,
    0x2a9028a000002380274000002a2022d0000027602760000029f026d000001c8,
    0x26802a80000029f02890000022e02e2000002a902720000028d02970000,
    0x2c3000002a40290000002bc02b4000002e802850000029402bf0000029a01f8,
    0x30b02d9000002b202d1000002dc0274000002b802d2000002c202bc0000021d,
    0x2d702e3000002cf02d60000028f030d000002c6028c000002b302c90000,
    0x30702c4000002f600000000000002d4000002c602ef000002d70000,
    0x32b0000000002e400000000000002c5000002e2030d00000000000000000000,
    0x2d300000000037800000000000000000000,
    0x3170000034f0000000003940000000000000000000000000000,
    0x39c000000000390000000000000000000000000000003db0000000002c2,
    0x3c700000000000000000000041000000000000000000000,
    0x4020000000000000425000000000000000000000000000000000000,
    0x3bb000000000000000000000000000000000000,
    0x3930000000002f500000000000000000000000000000000,
    0x3b30000,
    0x2d5000000000000000000000328000000000000000000000000,
    0x0,
    0x0,
    0x2c2000000000000000000000000000000000000,
    0x21100000000],
  [
    0x11e00a40000005c0000000000000037000000ac000000000120000000000000,
    0xaa00000000000000890000003600ff00000091000000000000005a0000,
    0x5b00000088009a00000100000000000000012100000076003f,
    0xbc0000005c0000000000df00000000000000f40000011000810000003b,
    0xa6010f000001090000000000350120000000e3003f0000008700000000,
    0x14c000001130000000000a300e90000012500b3000000760000000000a80082,
    0x14a00ad0000006f0155000000f30062000000b200000000013d006900000085,
    0xbe011d00000155009f0000005901420000010900790000007d00d10000,
    0x15700000114006e0000009c00fa0000014a00bb00000070015b000000f20089,
    0x17b00ba0000006b0000000001040078000000b9011300000152000000000080,
    0xe001490000016900ef00000106014e00000141006c0000008001100000,
    0x17f0000014000b5000000f400fc0000015c00e1000000c60167000000d5010d,
    0x17600d8000000f30175000001210103000000de013b0000017800e200000115,
    0xf701410000018e00fe000000ff01660000013500ee000000db01030000,
    0x17a0000015800f8000000fb013200000156010a000000f801830000013f012d,
    0x19e0106000000fb01a90000014501270000010001470000019100e000000137,
    0xe90141000001a801010000012701690000014c00ff000000ec013e0000,
    0x14700de0000010f00000000000001560000012001900000011c0000,
    0x19b00000000013a000000000000014b00000151000000000000000000000000,
    0x13500000000000000000000000000000000,
    0x14a000000000000000001940000000000000000000000000000,
    0x15c0000000001be00000000000000000000000000000000000000000173,
    0x1c900000000000001a10000000000000000000000000000,
    0x18a0000000000000196000000000000000000000000000000000000,
    0x1a9000000000000000000000000000000000000,
    0x18800000000000000000000000000000000,
    0x1a60000,
    0x1800000000000000000000001a2000000000000000000000000,
    0x18f00000000000000000000000000000000000000000000000000000000,
    0x0,
    0x18a000000000000000000000000000000000000,
    0x19300000000],
  [
    0x5100000000000a00000000000000000000000b00000000001a000000000000,
    0x2800000000000000000000000000000000002c00000000000000000000,
    0x2800000000004300000000000000000000007e0000,
    0x1300000000008f00000000000000000000001e000000000002,
    0x2700000000002c00000000000000000000004c00000000004700000000,
    0x7900000000000000000000003f0000000000180000000000000000,
    0x5d00000000000000000000000000000000001f000000000000000000000000,
    0x1e00000000000a00000000000000000000004d00000000,
    0x520000008600000000003b00000000000000170000002600190000008f0000,
    0x5800290000001200000000000000060000001a005300000040000000000000,
    0x1d00000000000000320000000d00500000007300000000000000910000,
    0x1600000040009d000000330000000000000041000000a50001,
    0x5500260000000f0036000000a9000000000000007800000030004f00000000,
    0x2e00830000003b000000000005003d00000067001c0000005300000000,
    0x5e0000008d000c0000003b00a90000004e0020000000290000000000a00000,
    0x5c002d000000150037000000ac00090000001a007800000043005500000003,
    0x8900000036003d0000001200000000007c00270000005100a40000,
    0x88000000000043000000000000001a0000001d0000000000aa0000,
    0x5c00000000000c000000000000000000000000000000000000000000000000,
    0x0,
    0x760000000000000000000000000000,
    0x6c00000000006200000000000000000000000000000000000000000000,
    0x5900000000000000790000000000000000000000000000,
    0xbb000000000000000000000000000000000000,
    0xb9000000000000000000000000000000000000,
    0x7600000000000000000000000000000000000000000000,
    0xb20000,
    0x43000000000000000000000069000000000000000000000000,
    0x9000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x8a00000000]
]
private def weight (s : State) : ℕ :=
  if s.1 < 7 ∧ -256 ≤ s.2 ∧ s.2 ≤ 256 then
    let j := (s.2 + 256).toNat
    let digits := (weightRows.getD s.1 []).getD (j / 16) 0
    (digits / 65536 ^ (j % 16)) % 65536
  else 0

private def valid (s : State) : Prop :=
  weight s ≤ scale ∧
    (s = (0, 0) ∨ weight s = 0 ∨
      2 * weight s + 2 ≤ weight (next s false) + weight (next s true))

private instance (s : State) : Decidable (valid s) := by
  unfold valid
  infer_instance

private def checkRow (i : ℕ) : Bool :=
  (List.range 513).all (fun j => decide (valid (i, (j : ℤ) - 256)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkRows : (List.range 7).all checkRow = true := by
  decide +kernel

private theorem valid_all (s : State) : valid s := by
  obtain ⟨i, d⟩ := s
  by_cases h : i < 7 ∧ -256 ≤ d ∧ d ≤ 256
  · have hh := List.all_eq_true.mp checkRows i (List.mem_range.mpr h.1)
    let j := (d + 256).toNat
    have hj : j < 513 := by dsimp [j]; omega
    have hcast : (j : ℤ) - 256 = d := by dsimp [j]; omega
    have hv := of_decide_eq_true (List.all_eq_true.mp hh j (List.mem_range.mpr hj))
    rwa [hcast] at hv
  · have hw : weight (i, d) = 0 := by simp [weight, h]
    exact ⟨by rw [hw]; exact Nat.zero_le _, Or.inr (Or.inl hw)⟩

private theorem initial_weight : weight (0, 1) = 4121 := by decide +kernel

/-- The accepted fraction, multiplied by the scale, is at least the state's
weight minus the error allowance $\mathrm{scale}-n$ after $n$ steps. -/
private theorem paths_lower (n : ℕ) (hn : n ≤ scale) (s : State) :
    2 ^ n * (weight s - (scale - n)) ≤ scale * paths n s := by
  induction n generalizing s with
  | zero =>
    have hv := (valid_all s).1
    have hs : weight s - (scale - 0) = 0 := by omega
    rw [hs, mul_zero]
    exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨hle, hwin | hzero | hs⟩ := valid_all s
    · subst s
      rw [paths_zero, Nat.mul_comm scale]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [hzero, Nat.zero_sub, mul_zero]
      exact Nat.zero_le _
    · have hp := ih (by omega) (next s false)
      have hq := ih (by omega) (next s true)
      have hh : 2 * (weight s - (scale - (n + 1))) ≤
          (weight (next s false) - (scale - n)) +
            (weight (next s true) - (scale - n)) := by omega
      calc
        2 ^ (n + 1) * (weight s - (scale - (n + 1))) =
            2 ^ n * (2 * (weight s - (scale - (n + 1)))) := by rw [pow_succ, Nat.mul_assoc]
        _ ≤ 2 ^ n * ((weight (next s false) - (scale - n)) +
            (weight (next s true) - (scale - n))) := Nat.mul_le_mul_left _ hh
        _ ≤ scale * paths (n + 1) s := by
          rw [Nat.mul_add, paths, Nat.mul_add]
          exact Nat.add_le_add hp hq

private theorem paths_majority : 2 ^ scale < 2 * paths scale (0, 1) := by
  have hb := paths_lower scale le_rfl (0, 1)
  simp only [Nat.sub_self, Nat.sub_zero] at hb
  have hp : (0 : ℕ) < 2 ^ scale := by positivity
  have h := calc
    scale * 2 ^ scale = 2 ^ scale * scale := Nat.mul_comm _ _
    _ < 2 ^ scale * (2 * weight (0, 1)) :=
      Nat.mul_lt_mul_of_pos_left (by rw [initial_weight]; decide) hp
    _ = 2 * (2 ^ scale * weight (0, 1)) := by ring
    _ ≤ 2 * (scale * paths scale (0, 1)) := Nat.mul_le_mul_left _ hb
    _ = scale * (2 * paths scale (0, 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_left h

private theorem h1_of_paths (n : ℕ) (h : 2 ^ n < 2 * paths n (0, 1)) :
    OMA.R_OeisA153330_conjecture1_R1.H1 := by
  refine ⟨n + 1, by omega, ?_⟩
  let S : Finset ℕ :=
    (range (2 ^ (n + 1))).filter (fun r : ℕ => accepts n (0, 1) (r : ℤ) = true)
  have hc : S.card = 2 * paths n (0, 1) := by
    simpa only [S, pow_succ, one_mul, add_zero] using card_accepts n 2 (0, 1) 1 0 (by decide)
  have hS : 2 ^ n < S.card := hc.symm ▸ h
  rw [Nat.add_sub_cancel]
  apply hS.trans_le
  apply card_le_card
  intro r hr
  obtain ⟨hr, ha⟩ := mem_filter.mp hr
  obtain ⟨t, ht, he, he', hv⟩ := accept_witness n r ha
  apply mem_filter.mpr
  refine ⟨hr, card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩⟩
  refine ⟨?_, he.trans he'.symm, hv⟩
  change evens t r < n + 1
  rw [he]
  exact Nat.lt_succ_self _

end A153330H1

theorem OMA.solution : OMA.R_OeisA153330_conjecture1_R1.H1 :=
  A153330H1.h1_of_paths _ A153330H1.paths_majority
