import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R3

-- Step BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R3.H1: hypothesis H1 of reduction BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R3
-- Credit: @jmillertasirio
-- H1 := ∀ (a : ℕ → ℕ), a 0 = 8 → (∀ n, a (n + 1) = (3 * a n) / 2) →     (∀ n : ℕ, n ≤ 150981972 →       ((Finset.Ico 0 n).filter fun x ↦ Odd (a x)).card ≤         2 * ((Finset.Ico 0 n).filter fun x ↦ Even (a x)).card) ∧     2 * 100663296 ≤ 5 * ((Finset.Ico 0 100663296).filter fun x ↦ Even (a x)).card

/-
A packed parity certificate for Antihydra.

For m steps from x to y, write v_i = a(t+i) mod 2. Then
  x * 3^m = y * 2^m + sum_i v_i * 2^i * 3^(m-1-i).
Conversely the weighted sum modulo 2^m determines the parities (decode).
Count and weight use the same balanced tree, reducing all sibling pairs at
one depth in parallel by arithmetic on one natural number. A b-step weight
is at most 3^b - 2^b, so 2b bits per lane suffice. No table is trusted:
eval% only supplies data and decide +kernel verifies each batch in full.

At checkpoints s,t with 2*E(s)+E(t) >= t, the even count E(i) is at least
max(E(s), E(t)+i-t) throughout the gap. At the terminal checkpoint the exact
count alone suffices for another 50,318,676 indices.

The horizon and interpolation are from @simsicon's R3. See also the
modular certificate proposal by @billylubanski at
https://github.com/lefttosolve2/open-math-agents/commit/fa1c6704d1abe803fe2100a4ab292da308e5c0c1
The packed reduction, block decoder and checks here are self-contained.
-/

namespace Hydra

-- A lane for b steps has 2*b bits. There are 2^j lanes.
private def size (b j : ℕ) : ℕ := 2 ^ (2*b*2^j)
private def cat (b j x y : ℕ) : ℕ := x + size b j * y

-- Repeated b ones, b zeros, starting at the least significant bit.
private def stripe (b : ℕ) : ℕ → ℕ
  | 0 => 2^b - 1
  | j+1 => let m := stripe b j; cat b j m m

-- w = true for the weighted sum, false for the number of odd terms.
private def join (w : Bool) (b x y : ℕ) : ℕ :=
  if w then x * 3^b + y * 2^b else x + y

private def lo (b j x : ℕ) := x &&& stripe (2*b) j
private def hi (b j x : ℕ) := (x - lo b j x) / 2^(2*b)
private def step (w : Bool) (b j x : ℕ) := join w b (lo b j x) (hi b j x)

private def fold (w : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | j+1, b, x => fold w j (2*b) (step w b j x)

private def Fits (b : ℕ) : ℕ → ℕ → Prop
  | 0, x => x + 2^b ≤ 3^b
  | j+1, x => ∃ l r, x = cat b j l r ∧ Fits b j l ∧ Fits b j r

private lemma size_succ (b j : ℕ) : size b (j+1) = size b j * size b j := by
  unfold size
  rw [← pow_add, pow_succ (2:ℕ) j]
  congr 1
  ring

private lemma twice (b j : ℕ) : size b (j+1) = size (2*b) j := by
  unfold size
  rw [pow_succ (2:ℕ) j]
  congr 1
  ring

private lemma cat_lt {b j x y : ℕ} (hx : x < size b j) (hy : y < size b j) :
    cat b j x y < size b (j+1) := by
  rw [size_succ, cat]
  have := Nat.mul_le_mul_left (size b j) hy
  rw [Nat.mul_succ] at this
  omega

private lemma stripe_lt (b j : ℕ) : stripe b j < size b j := by
  induction j with
  | zero =>
    simp only [size, stripe, pow_zero, mul_one]
    have := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show b ≤ 2*b by omega)
    have : 0 < 2^b := by positivity
    omega
  | succ j ih => exact cat_lt ih ih

private lemma fits_lt {b j x : ℕ} (h : Fits b j x) : x < size b j := by
  induction j generalizing x with
  | zero =>
    simp only [size, pow_zero, mul_one, pow_mul]
    rw [Fits] at h
    have := Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 2^2) b
    have : 0 < 2^b := by positivity
    omega
  | succ j ih =>
    obtain ⟨l, r, rfl, hl, hr⟩ := (Fits.eq_2 ..).mp h
    exact cat_lt (ih hl) (ih hr)

private lemma and_cat {b j x y u v : ℕ} (hx : x < size b j) (hu : u < size b j) :
    cat b j x y &&& cat b j u v = cat b j (x &&& u) (y &&& v) := by
  have hp : 0 < size b j := by unfold size; positivity
  rw [← Nat.mod_add_div (cat b j x y &&& cat b j u v) (size b j)]
  have hm (a c : ℕ) (h : a < size b j) : cat b j a c % size b j = a := by
    rw [cat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  have hd (a c : ℕ) (h : a < size b j) : cat b j a c / size b j = c := by
    rw [cat, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h, zero_add]
  rw [size, Nat.and_mod_two_pow, Nat.and_div_two_pow, ← size, hm _ _ hx, hm _ _ hu, hd _ _ hx, hd _ _ hu]
  rfl

private lemma masked (j x : ℕ) : Fits 1 j (x &&& stripe 1 j) := by
  induction j generalizing x with
  | zero =>
    rw [Fits]
    have := Nat.and_le_right (n := x) (m := stripe 1 0)
    norm_num [stripe] at *
    omega
  | succ j ih =>
    have hp : 0 < size 1 j := by unfold size; positivity
    have hx : x = cat 1 j (x % size 1 j) (x / size 1 j) := (Nat.mod_add_div _ _).symm
    rw [hx, stripe, and_cat (Nat.mod_lt _ hp) (stripe_lt _ _), Fits]
    exact ⟨_, _, rfl, ih _, ih _⟩

private lemma lo_cat {b j x : ℕ} (hx : x < size b (j+1)) (y : ℕ) :
    lo b (j+1) (cat b (j+1) x y) = cat (2*b) j (lo b j x) (lo b j y) := by
  rw [twice] at hx
  have hc : cat b (j+1) x y = cat (2*b) j x y := by rw [cat, cat, twice]
  unfold lo
  rw [hc, stripe, and_cat hx (stripe_lt _ _)]

private lemma parts_of_eq {b j x r : ℕ} (h : x = lo b j x + 2^(2*b) * r) :
    hi b j x = r := by
  have hsub : x - lo b j x = 2^(2*b) * r := by omega
  rw [hi, hsub, Nat.mul_div_cancel_left _ (by positivity)]

private lemma parts (b j x : ℕ) : x = lo b j x + 2^(2*b) * hi b j x := by
  suffices ∃ r, x = lo b j x + 2^(2*b) * r by
    obtain ⟨r,hr⟩ := this
    rwa [parts_of_eq hr]
  induction j generalizing x with
  | zero =>
    refine ⟨x / 2^(2*b), ?_⟩
    rw [lo, stripe, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_add_div]
  | succ j ih =>
    let p := size b (j+1)
    have hp : 0 < p := by unfold p size; positivity
    obtain ⟨r,hr⟩ := ih (x%p)
    obtain ⟨s,hs⟩ := ih (x/p)
    refine ⟨cat (2*b) j r s, ?_⟩
    have he : x = cat b (j+1) (x%p) (x/p) := (Nat.mod_add_div _ _).symm
    conv_rhs => lhs; rw [he, lo_cat (Nat.mod_lt _ hp)]
    calc
      x = (lo b j (x%p) + 2^(2*b)*r) + size (2*b) j * (lo b j (x/p) + 2^(2*b)*s) := by
        rw [← hr, ← hs, ← twice]; exact he
      _ = _ := by unfold cat; ring

private lemma step_cat {b j x : ℕ} (hx : x < size b (j+1)) (y : ℕ) (w : Bool) :
    step w b (j+1) (cat b (j+1) x y) = cat (2*b) j (step w b j x) (step w b j y) := by
  have hh : hi b (j+1) (cat b (j+1) x y) = cat (2*b) j (hi b j x) (hi b j y) := by
    apply parts_of_eq
    rw [lo_cat hx]
    unfold cat
    rw [twice]
    conv_lhs => rw [parts b j x, parts b j y]
    ring
  unfold step
  rw [lo_cat hx, hh]
  unfold cat join
  split <;> ring

private lemma step_pair (w : Bool) {b x : ℕ} (hx : x < size b 0) (y : ℕ) :
    step w b 0 (cat b 0 x y) = join w b x y := by
  have hl : lo b 0 (cat b 0 x y) = x := by
    simp only [size, pow_zero, mul_one] at hx
    simp only [lo, stripe, Nat.and_two_pow_sub_one_eq_mod, cat, size, pow_zero, mul_one,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hh : hi b 0 (cat b 0 x y) = y := by
    apply parts_of_eq
    rw [hl]
    simp only [cat, size, pow_zero, mul_one]
  rw [step, hl, hh]

private lemma step_fits {b j x : ℕ} (w : Bool) (h : Fits b (j+1) x) :
    Fits (2*b) j (step w b j x) := by
  induction j generalizing x with
  | zero =>
    obtain ⟨l,r,rfl,hl,hr⟩ := (Fits.eq_2 ..).mp h
    rw [step_pair w (fits_lt hl), Fits, show 2*b = b+b by omega, pow_add, pow_add]
    rw [Fits] at hl hr
    have h1 := Nat.mul_le_mul_right (3^b) hl
    have h2 := Nat.mul_le_mul_right (2^b) hr
    have h3 : l ≤ l * 3^b := Nat.le_mul_of_pos_right _ (by positivity)
    have h4 : r ≤ r * 2^b := Nat.le_mul_of_pos_right _ (by positivity)
    unfold join
    split <;> nlinarith
  | succ j ih =>
    obtain ⟨l,r,rfl,hl,hr⟩ := (Fits.eq_2 ..).mp h
    rw [step_cat (fits_lt hl), Fits]
    exact ⟨_, _, rfl, ih hl, ih hr⟩

-- One packed pass per level computes the same result as a balanced tree.
private lemma fold_cat (w : Bool) {b j x y : ℕ} (hx : Fits b j x) (hy : Fits b j y) :
    fold w (j+1) b (cat b j x y) =
      join w (b * 2^j) (fold w j b x) (fold w j b y) := by
  induction j generalizing b x y with
  | zero => simp only [fold, pow_zero, mul_one, step_pair w (fits_lt hx)]
  | succ j ih =>
    rw [fold, step_cat (fits_lt hx), ih (step_fits w hx) (step_fits w hy)]
    rw [show b * 2^(j+1) = 2*b*2^j by rw [pow_succ]; ring]
    rfl

open Finset

private def E (a : ℕ → ℕ) (n : ℕ) := ((Ico 0 n).filter fun i => Even (a i)).card

private lemma tick (a : ℕ → ℕ) (t : ℕ) : E a (t+1) + a t % 2 = E a t + 1 := by
  simp only [E, Nat.Ico_zero_eq_range, range_add_one, filter_insert, Nat.even_iff]
  split <;> simp_all

-- Decode by splitting the congruence itself. Modulo 2^m the right half
-- disappears, and the left multiplier 3^m is a unit. Substitute the
-- resulting exact equality, cancel 2^m and continue with the right half.
private lemma decode {a : ℕ → ℕ} (ha : ∀ n, a (n+1) = 3*a n/2)
    {j v : ℕ} (hv : Fits 1 j v) (t : ℕ)
    (hm : fold true j 1 v ≡ a t * 3^(2^j) [MOD 2^(2^j)]) :
    fold true j 1 v + 2^(2^j) * a (t+2^j) = a t * 3^(2^j) ∧
    E a (t+2^j) + fold false j 1 v = E a t + 2^j := by
  induction j generalizing v t with
  | zero =>
    simp only [Fits, pow_one] at hv
    simp only [fold, pow_zero, pow_one, Nat.ModEq] at hm ⊢
    have he : v = a t % 2 := by omega
    rw [he, ha]
    exact ⟨by omega, tick a t⟩
  | succ j ih =>
    obtain ⟨l,r,rfl,hl,hr⟩ := (Fits.eq_2 ..).mp hv
    have hj : (2:ℕ)^(j+1) = 2^j + 2^j := by rw [pow_succ]; omega
    rw [fold_cat true hl hr, one_mul, join, if_pos rfl, hj, pow_add, pow_add] at hm
    rw [fold_cat true hl hr, fold_cat false hl hr, one_mul, hj]
    let m := 2^j
    let L := fold true j 1 l
    let R := fold true j 1 r
    have hlow : L * 3^m + R * 2^m ≡ a t * (3^m * 3^m) [MOD 2^m] :=
      Nat.ModEq.of_dvd (dvd_mul_right _ _) hm
    have hc : Nat.Coprime (2^m) (3^m) :=
      ((by decide : Nat.Coprime 2 3).pow_left m).pow_right m
    have hL : L ≡ a t * 3^m [MOD 2^m] := by
      have hz : R * 2^m ≡ 0 [MOD 2^m] := (dvd_mul_left _ _).modEq_zero_nat
      have he := ((Nat.ModEq.refl (L * 3^m)).add hz).symm.trans hlow
      rw [add_zero, ← mul_assoc] at he
      exact Nat.ModEq.cancel_right_of_coprime hc he
    obtain ⟨hlVal,hlCount⟩ := ih hl t hL
    have he : a t * (3^m * 3^m) = L * 3^m + 2^m * (a (t+m) * 3^m) := by
      change L + 2^m * a (t+m) = a t * 3^m at hlVal
      rw [← mul_assoc, ← hlVal]; ring
    have hR : R ≡ a (t+m) * 3^m [MOD 2^m] := by
      change L * 3^m + R * 2^m ≡ a t * (3^m * 3^m) [MOD 2^m * 2^m] at hm
      rw [he, mul_comm R] at hm
      exact Nat.ModEq.mul_left_cancel' (by positivity : (2:ℕ)^m ≠ 0)
        (Nat.ModEq.add_left_cancel' _ hm)
    obtain ⟨hrVal,hrCount⟩ := ih hr (t+m) hR
    constructor
    · change L * 3^m + R * 2^m + 2^(m+m) * a (t+(m+m)) = a t * 3^(m+m)
      change R + 2^m * a (t+m+m) = a (t+m) * 3^m at hrVal
      rw [pow_add, pow_add, he, ← hrVal, ← add_assoc t]; ring
    · change E a (t+(m+m)) + (fold false j 1 l + fold false j 1 r) = E a t + (m+m)
      rw [← add_assoc t]
      unfold m at *
      omega

private lemma slope (a : ℕ → ℕ) {s t : ℕ} (h : s ≤ t) :
    E a s ≤ E a t ∧ E a t + s ≤ E a s + t := by
  induction t, h using Nat.le_induction with
  | base => omega
  | succ k _ ih => have := tick a k; omega

-- A snapshot records (index, term, even count). Valid also asserts that
-- every earlier index is safe. The witness word is never trusted.
private abbrev Snap := ℕ × ℕ × ℕ
private def Valid (s : Snap) : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 8 → (∀ n, a (n+1) = 3*a n/2) →
    a s.1 = s.2.1 ∧ E a s.1 = s.2.2 ∧ ∀ i ≤ s.1, i ≤ 3 * E a i

private def ok (s : Snap) (j : ℕ) (p : Snap × ℕ) : Bool :=
  let m := 2^j
  let v := p.2 &&& stripe 1 j
  (p.1.1 == s.1 + m) && (p.1.1 ≤ 2*s.2.2 + p.1.2.2) &&
  (fold true j 1 v + 2^m * p.1.2.1 == s.2.1 * 3^m) &&
  (p.1.2.2 + fold false j 1 v == s.2.2 + m)

private theorem advance {s : Snap} (hs : Valid s) (j : ℕ) (p : Snap × ℕ)
    (h : ok s j p = true) : Valid p.1 := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht, gap⟩, hw⟩, hc⟩ := h
  intro a h0 ha
  obtain ⟨hx, he, hp⟩ := hs a h0 ha
  rw [← hx] at hw
  have hm : fold true j 1 (p.2 &&& stripe 1 j) ≡ a s.1 * 3^(2^j) [MOD 2^(2^j)] := by
    rw [← hw]; exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
  obtain ⟨hval,hcount⟩ := decode ha (masked _ _) s.1 hm
  have val : a p.1.1 = p.1.2.1 := by
    rw [ht]
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^(2^j))
      (Nat.add_left_cancel (hval.trans hw.symm))
  rw [← ht] at hcount
  have count : E a p.1.1 = p.1.2.2 := by omega
  refine ⟨val, count, ?_⟩
  intro i hi
  rcases le_total i s.1 with h | h
  · exact hp i h
  -- The left endpoint gives a floor, the right endpoint a slope-one bound.
  have := (slope a h).1
  have := (slope a hi).2
  omega

private def seed : Snap := (16, 5166, 10)
private def start : ℕ → ℕ
  | 0 => 8
  | n+1 => 3 * start n / 2

private theorem initial : Valid seed := by
  intro a h0 ha
  have he : a = start := by
    funext n
    induction n with
    | zero => exact h0
    | succ n ih => rw [ha, ih, start]
  subst a
  have test : start 16 = 5166 ∧ E start 16 = 10 ∧ ∀ i : Fin 17, i.val ≤ 3 * E start i := by
    decide +kernel
  exact ⟨test.1, test.2.1, fun i hi => test.2.2 ⟨i, Nat.lt_succ_of_le hi⟩⟩

-- Verify one list at a time to bound the peak memory of kernel reduction.
private abbrev Batch := Snap × List (ℕ × Snap × ℕ)

private def audit (s : Snap) : List (ℕ × Snap × ℕ) → Option Snap
  | [] => some s
  | (j, p) :: ps => if ok s j p then audit p.1 ps else none

private theorem checked {s : Snap} (hs : Valid s) (c : Batch)
    (h : audit s c.2 = some c.1) : Valid c.1 := by
  obtain ⟨t, ps⟩ := c
  change audit s ps = some t at h
  change Valid t
  induction ps generalizing s with
  | nil =>
    simp only [audit, Option.some.injEq] at h
    exact h ▸ hs
  | cons p ps ih =>
    rw [audit] at h
    split at h
    · exact ih (advance hs _ _ ‹_›) h
    · contradiction

-- Untrusted witness generation. The low h bits determine h parities.
-- The rest is transported by multiplying the high part by 3^h.
private def small : Nat → Nat → Nat × Nat
  | 0, x => (x,0)
  | k+1, x => let r := small k (3*x/2); (r.1, 4*r.2 + x%2)
private def table : Array (Nat × Nat) := (Array.range 65536).map (small 16)
private def bits (j : Nat) := 16 * 2^j
private def gen : Nat → Nat → Nat × Nat
  | 0, x => let r := table[x%65536]!; (r.1 + 43046721*(x/65536),r.2)
  | d+1, x =>
    let h := bits d
    let r := gen d (x % 2^h)
    let s := gen d (r.1 + 3^h * (x / 2^h))
    (s.1,r.2 + (s.2 <<< (2*h)))

private def propose (s : Snap) : List ℕ → Batch
  | [] => (s, [])
  | j :: js =>
    let r := gen (j-4) s.2.1
    let t : Snap := (s.1 + 2^j, r.1, s.2.2 + 2^j - fold false j 1 r.2)
    let c := propose t js
    (c.1, (j, t, r.2) :: c.2)

-- From 16 to 32, then double by two equal jumps. Once the jumps reach
-- the cap, just repeat them. All gaps are checked, not assumed.
private def ramp (k : ℕ) := 4 :: (List.range (k-5)).flatMap fun i => [i+4, i+4]

set_option maxHeartbeats 8000000 in
private def batch0 : Batch := eval% propose seed (ramp 24)
set_option maxHeartbeats 8000000 in
private theorem cert0 : Valid batch0.1 := checked initial batch0 (by decide +kernel)

set_option maxHeartbeats 8000000 in
private def batch1 : Batch := eval% propose batch0.1 (List.replicate 2 23)
set_option maxHeartbeats 8000000 in
private theorem cert1 : Valid batch1.1 := checked cert0 batch1 (by decide +kernel)

set_option maxHeartbeats 8000000 in
private def batch2 : Batch := eval% propose batch1.1 (List.replicate 2 23)
set_option maxHeartbeats 8000000 in
private theorem cert2 : Valid batch2.1 := checked cert1 batch2 (by decide +kernel)

set_option maxHeartbeats 8000000 in
private def batch3 : Batch := eval% propose batch2.1 (List.replicate 2 23)
set_option maxHeartbeats 8000000 in
private theorem cert3 : Valid batch3.1 := checked cert2 batch3 (by decide +kernel)

set_option maxHeartbeats 8000000 in
private def batch4 : Batch := eval% propose batch3.1 (List.replicate 2 23)
set_option maxHeartbeats 8000000 in
private theorem cert4 : Valid batch4.1 := checked cert3 batch4 (by decide +kernel)

set_option maxHeartbeats 8000000 in
private def batch5 : Batch := eval% propose batch4.1 (List.replicate 2 23)
set_option maxHeartbeats 8000000 in
private theorem cert5 : Valid batch5.1 := checked cert4 batch5 (by decide +kernel)

private theorem finalCheck : ∀ (a : ℕ → ℕ), a 0 = 8 → (∀ n, a (n+1) = 3*a n/2) →
    E a 100663296 = 50327324 ∧ ∀ i ≤ 100663296, i ≤ 3 * E a i := by
  intro a h0 ha
  obtain ⟨_, hE, hp⟩ := cert5 a h0 ha
  exact ⟨hE, hp⟩

private theorem finish : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R3.H1 := by
  intro a h0 ha
  obtain ⟨hc, hp⟩ := finalCheck a h0 ha
  constructor
  · intro n hn
    have bound : n ≤ 3 * E a n := by
      rcases le_total n 100663296 with h | h
      · exact hp n h
      · have := (slope a h).1
        omega
    have partition : ((Ico 0 n).filter fun i => Odd (a i)).card + E a n = n := by
      simp_rw [← Nat.not_even_iff_odd]
      rw [E, add_comm, card_filter_add_card_filter_not, Nat.card_Ico, Nat.sub_zero]
    change _ ≤ 2 * E a n
    omega
  · change 2 * 100663296 ≤ 5 * E a 100663296
    omega

end Hydra

theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R3.H1 := by
  exact Hydra.finish
