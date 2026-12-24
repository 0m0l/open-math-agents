import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H1:
-- six, seven and eight lonely runners (5 <= m <= 7 speeds) on the bounded sieved regime.
-- Credit: @Pampasgras (m = 5 and m = 7 prime sieves, combination)
-- Credit: @OjusSinghal (m = 6, Barajas-Serra 2008 formalization)
-- Credit: @paynebrowning (prime-filtering lemmas of Part 3)
-- Source: proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H1.lean by @OjusSinghal, PR 122365 (Parts 1 and 2; Part 1 there from R1.H2.R1.H1 by @Pampasgras)
-- Source: reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.lean by @paynebrowning (Part 3)
-- Source: proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H2.lean by @Pampasgras, PR 214121 (Part 4)

/-!
# Six, seven and eight lonely runners on the bounded sieved regime

- Part 1 (`LRC5`): `m = 5`, an 11-prime bitmask sieve and AM-GM (Rosenfeld, arXiv:2509.14111;
  Trakulthongchai, arXiv:2511.22427).
- Part 2 (`BarajasSerra7`): `m = 6` with one or two speeds divisible by `7`, after Barajas and Serra,
  *The lonely runner with seven runners*, Electron. J. Combin. 15 (2008), #R48.
- Part 3 (`SevenFilter`): `m = 6` with three or more speeds divisible by `7`, by `7`-adic filtering.
- Part 4 (`LR8`): `m = 7`, a 27-prime sieve checked by the kernel, and AM-GM.
-/

namespace LRC5

/-- `x mod N` lies in `[N/6, 5N/6]`. -/
def g (N x : ℕ) : Bool := Nat.ble N (6 * (x % N)) && Nat.ble (6 * (x % N)) (5 * N)

/-- Evaluate `x` before continuing (keeps the kernel computation shared). -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- Bitmask of `{j < n | f j}`. -/
def mk (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => mk f n ||| (bif f n then 2 ^ n else 0)

theorem mk_spec (f : ℕ → Bool) (n s : ℕ) (h : (mk f n).testBit s = true) : s < n ∧ f s = true := by
  induction n with
  | zero => simp [mk] at h
  | succ n ih =>
    rw [mk, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨Nat.lt_succ_of_lt (ih h).1, (ih h).2⟩
    · cases hf : f n with
      | false => simp [hf] at h
      | true =>
        simp only [hf, cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
        subst h
        exact ⟨Nat.lt_succ_self _, hf⟩

/-- Table with one `W`-bit row per residue `r < n`: bit `s` of row `r` says `g N (s * r)`. -/
def tbl (N W : ℕ) (need : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
    force (bif need n then acc ||| (mk (fun s => g N (s * n)) W <<< (W * n)) else acc)
      (tbl N W need n)

def row (T W r : ℕ) : ℕ := (T >>> (W * r)) % 2 ^ W

def Inv (N W T : ℕ) : Prop := ∀ i, T.testBit i = true → g N ((i % W) * (i / W)) = true

theorem inv_zero (N W : ℕ) : Inv N W 0 := by
  intro i hi
  simp at hi

theorem tbl_inv (N W : ℕ) (need : ℕ → Bool) (hW : 0 < W) (n acc : ℕ) (h : Inv N W acc) :
    Inv N W (tbl N W need n acc) := by
  induction n generalizing acc with
  | zero => simpa [tbl] using h
  | succ n ih =>
    rw [tbl, force_eq]
    apply ih
    cases need n with
    | false => simpa using h
    | true =>
      intro i hi
      simp only [cond_true, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at hi
      rcases hi with hi | ⟨hge, hi⟩
      · exact h i hi
      · obtain ⟨hlt, hg⟩ := mk_spec _ _ _ hi
        obtain ⟨s, rfl⟩ : ∃ s, i = W * n + s := ⟨i - W * n, by omega⟩
        rw [Nat.add_sub_cancel_left] at hlt hg
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_add_div hW, Nat.div_eq_of_lt hlt,
          Nat.add_zero]
        exact hg

theorem row_spec {N W T : ℕ} (hT : Inv N W T) (hW : 0 < W) {r s : ℕ}
    (h : (row T W r).testBit s = true) : g N (s * r) = true := by
  rw [row, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at h
  have := hT _ h.2
  rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt h.1, Nat.mul_add_div hW, Nat.div_eq_of_lt h.1,
    Nat.add_zero] at this

def G (N s a b c d e : ℕ) : Prop :=
  g N (s * a) = true ∧ g N (s * b) = true ∧ g N (s * c) = true ∧ g N (s * d) = true ∧
    g N (s * e) = true

theorem leaf {N W T : ℕ} (hT : Inv N W T) (hW : 0 < W) {a b c d e : ℕ}
    (h : Nat.ble 1 (row T W a &&& row T W b &&& row T W c &&& row T W d &&& row T W e) = true) :
    ∃ s, G N s a b c d e := by
  have hne : row T W a &&& row T W b &&& row T W c &&& row T W d &&& row T W e ≠ 0 := by
    have := Nat.le_of_ble_eq_true h
    omega
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  simp only [Nat.testBit_and, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩ := hs
  exact ⟨s, row_spec hT hW ha, row_spec hT hW hb, row_spec hT hW hc, row_spec hT hW hd,
    row_spec hT hW he⟩

def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allB n f

theorem allB_spec {n : ℕ} {f : ℕ → Bool} (h : allB n f = true) (x : ℕ) (hx : x < n) :
    f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h1 | h1
    · exact ih h.2 h1
    · rw [h1]
      exact h.1

def allGe : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | n + 1, lo, f => Nat.blt n lo || (f n && allGe n lo f)

theorem allGe_spec {n lo : ℕ} {f : ℕ → Bool} (h : allGe n lo f = true) (x : ℕ) (hlo : lo ≤ x)
    (hx : x < n) : f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allGe, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [Nat.blt_eq] at h
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h1 | h1
      · exact ih h.2 h1
      · rw [h1]
        exact h.1

def c2 (a b c d e : ℕ) : Bool := Nat.ble 2 (a % 2 + b % 2 + c % 2 + d % 2 + e % 2)

def c3 (a b c d e : ℕ) : Bool :=
  Nat.ble 2 ((a % 3 + 1) / 2 + (b % 3 + 1) / 2 + (c % 3 + 1) / 2 + (d % 3 + 1) / 2 + (e % 3 + 1) / 2)

def lift6 (p W T a b c d e : ℕ) : Bool :=
  allB 3 fun i => force (row T W (a + 2 * (p * i))) fun m0 =>
  allB 3 fun j => force (m0 &&& row T W (b + 2 * (p * j))) fun m1 =>
  allB 3 fun k => force (m1 &&& row T W (c + 2 * (p * k))) fun m2 =>
  allB 3 fun l => force (m2 &&& row T W (d + 2 * (p * l))) fun m3 =>
  allB 3 fun m => Nat.ble 1 (m3 &&& row T W (e + 2 * (p * m)))
    || !(c3 (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l)) (e + 2 * (p * m)))

def lift2 (p W2 T2 W6 T6 a b c d e : ℕ) : Bool :=
  allB 2 fun i => force (row T2 W2 (a + p * i)) fun m0 =>
  allB 2 fun j => force (m0 &&& row T2 W2 (b + p * j)) fun m1 =>
  allB 2 fun k => force (m1 &&& row T2 W2 (c + p * k)) fun m2 =>
  allB 2 fun l => force (m2 &&& row T2 W2 (d + p * l)) fun m3 =>
  allB 2 fun m => Nat.ble 1 (m3 &&& row T2 W2 (e + p * m))
    || !(c2 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m))
    || lift6 p W6 T6 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m)

def chk (p h : ℕ) : Bool :=
  force (tbl p (h + 1) (fun _ => true) (h + 1) 0) fun T1 =>
  force (tbl (2 * p) (p + 1) (fun _ => true) (2 * p) 0) fun T2 =>
  force (tbl (6 * p) (3 * p + 1) (fun r => Nat.ble (r % p) h) (6 * p) 0) fun T6 =>
  force (row T1 (h + 1) 1) fun m0 =>
  allGe (h + 1) 1 fun a1 => force (m0 &&& row T1 (h + 1) a1) fun m1 =>
  allGe (h + 1) a1 fun a2 => force (m1 &&& row T1 (h + 1) a2) fun m2 =>
  allGe (h + 1) a2 fun a3 => force (m2 &&& row T1 (h + 1) a3) fun m3 =>
  allGe (h + 1) a3 fun a4 => Nat.ble 1 (m3 &&& row T1 (h + 1) a4)
    || lift2 p (p + 1) T2 (3 * p + 1) T6 1 a1 a2 a3 a4

theorem lift6_sound {p W T a b c d e : ℕ} (hT : Inv (6 * p) W T) (hW : 0 < W)
    (h : lift6 p W T a b c d e = true) (i j k l m : ℕ) (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hl : l < 3) (hm : m < 3)
    (hc : c3 (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l))
      (e + 2 * (p * m)) = true) :
    ∃ s, G (6 * p) s (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l))
      (e + 2 * (p * m)) := by
  simp only [lift6, force_eq] at h
  have h1 := allB_spec (allB_spec (allB_spec (allB_spec (allB_spec h i hi) j hj) k hk) l hl) m hm
  simp only [hc, Bool.not_true, Bool.or_false] at h1
  exact leaf hT hW h1

theorem lift2_sound {p W2 T2 W6 T6 a b c d e : ℕ} (h2 : Inv (2 * p) W2 T2) (hW2 : 0 < W2)
    (h : lift2 p W2 T2 W6 T6 a b c d e = true) (i j k l m : ℕ) (hi : i < 2) (hj : j < 2)
    (hk : k < 2) (hl : l < 2) (hm : m < 2)
    (hc : c2 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m) = true) :
    (∃ s, G (2 * p) s (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m)) ∨
      lift6 p W6 T6 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m) = true := by
  simp only [lift2, force_eq] at h
  have h1 := allB_spec (allB_spec (allB_spec (allB_spec (allB_spec h i hi) j hj) k hk) l hl) m hm
  simp only [hc, Bool.not_true, Bool.or_false, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact Or.inl (leaf h2 hW2 h1)
  · exact Or.inr h1

theorem chk_all {p h : ℕ} (hc : chk p h = true) (hp : 0 < p) (a1 a2 a3 a4 : ℕ) (h1 : 1 ≤ a1)
    (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) (h4 : a4 ≤ h)
    (e0 e1 e2 e3 e4 : ℕ) (he0 : e0 < 2) (he1 : e1 < 2) (he2 : e2 < 2) (he3 : e3 < 2) (he4 : e4 < 2)
    (c0 c1 c2' c3' c4 : ℕ) (hc0 : c0 < 3) (hc1 : c1 < 3) (hc2 : c2' < 3) (hc3 : c3' < 3)
    (hc4 : c4 < 3)
    (hpar : c2 (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4) = true)
    (htri : c3 (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1)) (a2 + p * e2 + 2 * (p * c2'))
      (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4)) = true) :
    (∃ s, G p s 1 a1 a2 a3 a4) ∨
    (∃ s, G (2 * p) s (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4)) ∨
    (∃ s, G (6 * p) s (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1))
      (a2 + p * e2 + 2 * (p * c2')) (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4))) := by
  simp only [chk, force_eq] at hc
  have h5 := allGe_spec (allGe_spec (allGe_spec (allGe_spec hc a1 h1 (by omega)) a2 h12 (by omega))
    a3 h23 (by omega)) a4 h34 (by omega)
  rw [Bool.or_eq_true] at h5
  rcases h5 with h5 | h5
  · exact Or.inl (leaf (tbl_inv _ _ _ (by omega) _ _ (inv_zero _ _)) (by omega) h5)
  · rcases lift2_sound (tbl_inv _ _ _ (by omega) _ _ (inv_zero _ _)) (by omega) h5 e0 e1 e2 e3 e4
      he0 he1 he2 he3 he4 hpar with h6 | h6
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr (lift6_sound (tbl_inv _ _ _ (by omega) _ _ (inv_zero _ _)) (by omega) h6
        c0 c1 c2' c3' c4 hc0 hc1 hc2 hc3 hc4 htri))

/-- The runner with speed `z` is at distance at least `1/6` from the origin at time `t`. -/
def far (t : ℝ) (z : ℤ) : Prop := (1 : ℝ) / 6 ≤ dist ((t * (z : ℝ) : ℝ) : UnitAddCircle) 0

theorem dist_ge (x : ℝ) (n : ℤ) (f : ℝ) (hx : x = n + f) (h1 : 1 / 6 ≤ f) (h2 : f ≤ 5 / 6) :
    (1 : ℝ) / 6 ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hx]
  generalize round ((n : ℝ) + f) = m
  rcases le_or_gt (m - n) 0 with h | h
  · have h' : ((m : ℝ) - n) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - n := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

theorem far_of_g {N s r : ℕ} {z k : ℤ} (hN : 0 < N) (hz : z = (r : ℤ) + (N : ℤ) * k)
    (hg : g N (s * r) = true) : far ((s : ℝ) / N) z := by
  rw [g, Bool.and_eq_true] at hg
  have h1 : N ≤ 6 * (s * r % N) := Nat.le_of_ble_eq_true hg.1
  have h2 : 6 * (s * r % N) ≤ 5 * N := Nat.le_of_ble_eq_true hg.2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hdm : ((s : ℝ) * r) = (N : ℝ) * ((s * r / N : ℕ) : ℝ) + ((s * r % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (s * r) N).symm
  have h1' : (N : ℝ) ≤ 6 * ((s * r % N : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : 6 * ((s * r % N : ℕ) : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast h2
  unfold far
  refine dist_ge _ (((s * r / N : ℕ) : ℤ) + s * k) (((s * r % N : ℕ) : ℝ) / N) ?_ ?_ ?_
  · rw [hz]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN']
    linarith
  · rw [div_le_iff₀ hN']
    linarith

theorem decomp (p : ℕ) (hp : 0 < p) (y : ℤ) :
    ∃ (a e c : ℕ) (k1 k2 k3 : ℤ), (a : ℤ) = y % p ∧ e < 2 ∧ c < 3 ∧
      y = (a : ℤ) + (p : ℤ) * k1 ∧
      y = ((a + p * e : ℕ) : ℤ) + 2 * ((p : ℤ) * k2) ∧
      y = ((a + p * e + 2 * (p * c) : ℕ) : ℤ) + 6 * ((p : ℤ) * k3) := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hy : y = y % p + p * (y / p) := (Int.emod_add_mul_ediv y p).symm
  have hm2 : y / p = y / p % 2 + 2 * (y / p / 2) := (Int.emod_add_mul_ediv _ 2).symm
  have hm3 : y / p / 2 = y / p / 2 % 3 + 3 * (y / p / 2 / 3) := (Int.emod_add_mul_ediv _ 3).symm
  have ha : ((y % p).toNat : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp')
  have he : ((y / p % 2).toNat : ℤ) = y / p % 2 := Int.toNat_of_nonneg (by omega)
  have hc : ((y / p / 2 % 3).toNat : ℤ) = y / p / 2 % 3 := Int.toNat_of_nonneg (by omega)
  refine ⟨(y % p).toNat, (y / p % 2).toNat, (y / p / 2 % 3).toNat, y / p, y / p / 2, y / p / 2 / 3,
    ha, by omega, by omega, ?_, ?_, ?_⟩
  · rw [ha]
    exact hy
  · push_cast
    rw [ha, he]
    linear_combination hy + (p : ℤ) * hm2
  · push_cast
    rw [ha, he, hc]
    linear_combination hy + (p : ℤ) * hm2 + 2 * (p : ℤ) * hm3

theorem core {p h : ℕ} (hc : chk p h = true) (hp : 0 < p) (y0 y1 y2 y3 y4 : ℤ)
    (h0 : y0 % p = 1) (h1 : 1 ≤ y1 % p) (h12 : y1 % p ≤ y2 % p) (h23 : y2 % p ≤ y3 % p)
    (h34 : y3 % p ≤ y4 % p) (h4 : y4 % p ≤ h)
    (hE : 2 ≤ y0 % 2 + y1 % 2 + y2 % 2 + y3 % 2 + y4 % 2)
    (hT : 2 ≤ (y0 % 3 + 1) / 2 + (y1 % 3 + 1) / 2 + (y2 % 3 + 1) / 2 + (y3 % 3 + 1) / 2
      + (y4 % 3 + 1) / 2) :
    ∃ t : ℝ, 0 ≤ t ∧ far t y0 ∧ far t y1 ∧ far t y2 ∧ far t y3 ∧ far t y4 := by
  obtain ⟨a0, e0, c0, k0, l0, n0, ha0, he0, hc0, hA0, hB0, hC0⟩ := decomp p hp y0
  obtain ⟨a1, e1, c1, k1, l1, n1, ha1, he1, hc1, hA1, hB1, hC1⟩ := decomp p hp y1
  obtain ⟨a2, e2, c2', k2, l2, n2, ha2, he2, hc2, hA2, hB2, hC2⟩ := decomp p hp y2
  obtain ⟨a3, e3, c3', k3, l3, n3, ha3, he3, hc3, hA3, hB3, hC3⟩ := decomp p hp y3
  obtain ⟨a4, e4, c4, k4, l4, n4, ha4, he4, hc4, hA4, hB4, hC4⟩ := decomp p hp y4
  have ha0' : a0 = 1 := by omega
  subst ha0'
  have hpar : c2 (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4) = true := by
    apply Nat.ble_eq_true_of_le
    omega
  have htri : c3 (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1))
      (a2 + p * e2 + 2 * (p * c2')) (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4))
      = true := by
    apply Nat.ble_eq_true_of_le
    omega
  have hp2 : 0 < 2 * p := by omega
  have hp6 : 0 < 6 * p := by omega
  rcases chk_all hc hp a1 a2 a3 a4 (by omega) (by omega) (by omega) (by omega) (by omega)
      e0 e1 e2 e3 e4 he0 he1 he2 he3 he4 c0 c1 c2' c3' c4 hc0 hc1 hc2 hc3 hc4 hpar htri with
    ⟨s, g0, g1, g2, g3, g4⟩ | ⟨s, g0, g1, g2, g3, g4⟩ | ⟨s, g0, g1, g2, g3, g4⟩
  · exact ⟨(s : ℝ) / p, by positivity, far_of_g hp hA0 g0, far_of_g hp hA1 g1, far_of_g hp hA2 g2,
      far_of_g hp hA3 g3, far_of_g hp hA4 g4⟩
  · exact ⟨(s : ℝ) / (2 * p : ℕ), by positivity,
      far_of_g (k := l0) hp2 (by rw [hB0]; push_cast; ring) g0, far_of_g (k := l1) hp2 (by rw [hB1]; push_cast; ring) g1,
      far_of_g (k := l2) hp2 (by rw [hB2]; push_cast; ring) g2, far_of_g (k := l3) hp2 (by rw [hB3]; push_cast; ring) g3,
      far_of_g (k := l4) hp2 (by rw [hB4]; push_cast; ring) g4⟩
  · exact ⟨(s : ℝ) / (6 * p : ℕ), by positivity,
      far_of_g (k := n0) hp6 (by rw [hC0]; push_cast; ring) g0, far_of_g (k := n1) hp6 (by rw [hC1]; push_cast; ring) g1,
      far_of_g (k := n2) hp6 (by rw [hC2]; push_cast; ring) g2, far_of_g (k := n3) hp6 (by rw [hC3]; push_cast; ring) g3,
      far_of_g (k := n4) hp6 (by rw [hC4]; push_cast; ring) g4⟩

theorem prime_case {p h : ℕ} (hc : chk p h = true) (hp : p.Prime) (hh : p = 2 * h + 1) (h5 : 5 ≤ p)
    (w : Fin 5 → ℕ) (hE : 2 ≤ ∑ i, (w i : ℤ) % 2) (hT : 2 ≤ ∑ i, ((w i : ℤ) % 3 + 1) / 2)
    (hnd : ∀ i, ¬ p ∣ w i) : ∃ t : ℝ, 0 ≤ t ∧ ∀ i, far t (w i) := by
  have hp0 : 0 < p := hp.pos
  have hco6 : Nat.Coprime 6 p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> omega
  have hcow : Nat.Coprime (w 0) p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (hnd 0))
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcow hp.one_lt
  obtain ⟨u, hu6, hup⟩ := Nat.chineseRemainder hco6 1 v
  have hu6' : u % 6 = 1 := hu6
  have hu0 : u * w 0 % p = 1 := by
    have h1 := hup.mul_right (w 0)
    rw [Nat.ModEq] at h1
    rw [h1, Nat.mul_comm]
    exact hv
  have hpu : ¬ p ∣ u := by
    intro hd
    have h1 : p ∣ u * w 0 := Dvd.dvd.mul_right hd _
    rw [Nat.dvd_iff_mod_eq_zero] at h1
    omega
  have hpuw : ∀ i, ¬ p ∣ u * w i := fun i hd => (hp.dvd_mul.1 hd).elim hpu (hnd i)
  obtain ⟨u', hu'⟩ : ∃ u', u = 6 * u' + 1 := ⟨u / 6, by omega⟩
  let z : Fin 5 → ℤ := fun i =>
    if u * w i % p ≤ h then ((u * w i : ℕ) : ℤ) else -((u * w i : ℕ) : ℤ)
  have hz : ∀ i, 1 ≤ z i % p ∧ z i % p ≤ h ∧ z i % 2 = (w i : ℤ) % 2 ∧
      (z i % 3 + 1) / 2 = ((w i : ℤ) % 3 + 1) / 2 ∧ ∀ t : ℝ, far t (z i) → far (t * u) (w i) := by
    intro i
    have hr0 : u * w i % p ≠ 0 := fun h0 => hpuw i (Nat.dvd_of_mod_eq_zero h0)
    have hrlt : u * w i % p < p := Nat.mod_lt _ hp0
    have hx : u * w i = 6 * (u' * w i) + w i := by
      rw [hu']
      ring
    have hdm : ((u * w i : ℕ) : ℤ) = (p : ℤ) * ((u * w i / p : ℕ) : ℤ) + ((u * w i % p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (u * w i) p).symm
    obtain ⟨r, hr⟩ : ∃ r, r = u * w i % p := ⟨_, rfl⟩
    rw [← hr] at hr0 hrlt hdm
    by_cases hle : u * w i % p ≤ h
    · have hzi : z i = ((u * w i : ℕ) : ℤ) := if_pos hle
      rw [← hr] at hle
      have hmod : z i % p = (r : ℤ) := by
        rw [hzi, hdm, Int.add_comm, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      intro t ht
      unfold far at ht ⊢
      have h1 : t * ((z i : ℤ) : ℝ) = t * u * (((w i : ℕ) : ℤ) : ℝ) := by
        rw [hzi]
        push_cast
        ring
      rwa [h1] at ht
    · have hzi : z i = -((u * w i : ℕ) : ℤ) := if_neg hle
      rw [← hr] at hle
      have hmod : z i % p = (p : ℤ) - (r : ℤ) := by
        have h1 : z i = ((p : ℤ) - (r : ℤ)) + (p : ℤ) * (-((u * w i / p : ℕ) : ℤ) - 1) := by
          rw [hzi, hdm]
          ring
        rw [h1, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h3 : (z i % 3 + 1) / 2 = ((w i : ℤ) % 3 + 1) / 2 := by
        rcases (by omega : (w i : ℤ) % 3 = 0 ∨ (w i : ℤ) % 3 = 1 ∨ (w i : ℤ) % 3 = 2) with
          h3 | h3 | h3 <;> omega
      refine ⟨by omega, by omega, by omega, h3, ?_⟩
      intro t ht
      unfold far at ht ⊢
      have h1 : t * ((z i : ℤ) : ℝ) = -(t * u * (((w i : ℕ) : ℤ) : ℝ)) := by
        rw [hzi]
        push_cast
        ring
      rw [h1, AddCircle.coe_neg, dist_zero_right, norm_neg, ← dist_zero_right] at ht
      exact ht
  let σ := Tuple.sort (fun i => z i % (p : ℤ))
  have hmono : Monotone ((fun i => z i % (p : ℤ)) ∘ σ) := Tuple.monotone_sort _
  have hle0 : u * w 0 % p ≤ h := by omega
  have hz0 : z 0 % p = 1 := by
    have hzi : z 0 = ((u * w 0 : ℕ) : ℤ) := if_pos hle0
    rw [hzi, ← Int.natCast_mod, hu0]
    rfl
  have hy0 : z (σ 0) % p = 1 := by
    have h1 := (hz (σ 0)).1
    have h2 : z (σ 0) % p ≤ z (σ (σ.symm 0)) % p := hmono (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, hz0] at h2
    omega
  have hE' : 2 ≤ z (σ 0) % 2 + z (σ 1) % 2 + z (σ 2) % 2 + z (σ 3) % 2 + z (σ 4) % 2 := by
    have h1 : ∑ i, z (σ i) % 2 = ∑ i, (w i : ℤ) % 2 := by
      rw [Equiv.sum_comp σ (fun i => z i % 2)]
      exact Finset.sum_congr rfl (fun i _ => (hz i).2.2.1)
    rw [Fin.sum_univ_five] at h1
    omega
  have hT' : 2 ≤ (z (σ 0) % 3 + 1) / 2 + (z (σ 1) % 3 + 1) / 2 + (z (σ 2) % 3 + 1) / 2
      + (z (σ 3) % 3 + 1) / 2 + (z (σ 4) % 3 + 1) / 2 := by
    have h1 : ∑ i, (z (σ i) % 3 + 1) / 2 = ∑ i, ((w i : ℤ) % 3 + 1) / 2 := by
      rw [Equiv.sum_comp σ (fun i => (z i % 3 + 1) / 2)]
      exact Finset.sum_congr rfl (fun i _ => (hz i).2.2.2.1)
    rw [Fin.sum_univ_five] at h1
    omega
  obtain ⟨t, ht, f0, f1, f2, f3, f4⟩ := core hc hp0 (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3))
    (z (σ 4)) hy0 (hz _).1 (hmono (by decide : (1 : Fin 5) ≤ 2)) (hmono (by decide : (2 : Fin 5) ≤ 3))
    (hmono (by decide : (3 : Fin 5) ≤ 4)) (hz _).2.1 hE' hT'
  have hall : ∀ k : Fin 5, far t (z (σ k)) := by
    intro k
    fin_cases k <;> assumption
  refine ⟨t * u, by positivity, fun i => ?_⟩
  have h1 := hall (σ.symm i)
  rw [Equiv.apply_symm_apply] at h1
  exact (hz i).2.2.2.2 t h1

theorem amgm5 (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) : ∏ i, x i ≤ ((∑ i, x i) / 5) ^ 5 := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin 5 => (1 : ℝ) / 5) x
    (fun _ _ => by norm_num) (by simp) (fun i _ => hx i)
  have h2 : ∑ i : Fin 5, (1 : ℝ) / 5 * x i = (∑ i, x i) / 5 := by
    rw [← Finset.mul_sum]
    ring
  rw [h2] at h
  have h3 : (∏ i, x i ^ ((1 : ℝ) / 5)) ^ 5 = ∏ i, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i)]
    norm_num
  rw [← h3]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hx i) _)) h 5

theorem chk29 : chk 29 14 = true := by decide +kernel

theorem chk31 : chk 31 15 = true := by decide +kernel

theorem chk37 : chk 37 18 = true := by decide +kernel

theorem chk41 : chk 41 20 = true := by decide +kernel

theorem chk43 : chk 43 21 = true := by decide +kernel

theorem chk47 : chk 47 23 = true := by decide +kernel

theorem chk53 : chk 53 26 = true := by decide +kernel

theorem chk59 : chk 59 29 = true := by decide +kernel

theorem chk61 : chk 61 30 = true := by decide +kernel

theorem chk67 : chk 67 33 = true := by decide +kernel

theorem chk71 : chk 71 35 = true := by decide +kernel

end LRC5

theorem LRC5.solve_k5 :
    ∀ (w : Fin 5 → ℕ),
      (∀ i : Fin 5, 0 < w i) →
      (∀ i₀ : Fin 5, (Finset.univ.erase i₀).gcd w = 1) →
      (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ i : Fin 5, j ∣ w i) →
      (∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 6 2) ^ 4 →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin 5, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 + 1 : ℕ) : ℝ) := by
  intro w hpos herase hsieve hsum
  have hunit : ∀ q : ℕ, 1 < q → ∃ i j : Fin 5, i ≠ j ∧ ¬ q ∣ w i ∧ ¬ q ∣ w j := by
    intro q hq
    have key : ∀ i₀ : Fin 5, ∃ j, j ≠ i₀ ∧ ¬ q ∣ w j := by
      intro i₀
      by_contra hcon
      push Not at hcon
      have h1 : q ∣ (Finset.univ.erase i₀).gcd w :=
        Finset.dvd_gcd (fun j hj => hcon j (Finset.ne_of_mem_erase hj))
      rw [herase i₀] at h1
      have := Nat.le_of_dvd one_pos h1
      omega
    obtain ⟨j, _, hj⟩ := key 0
    obtain ⟨k, hk, hk'⟩ := key j
    exact ⟨j, k, hk.symm, hj, hk'⟩
  have hE : 2 ≤ ∑ i, (w i : ℤ) % 2 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hunit 2 (by norm_num)
    have h1 := Finset.add_le_sum (f := fun i => (w i : ℤ) % 2) (s := Finset.univ)
      (fun i _ => by omega) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have h2 : (w i : ℤ) % 2 = 1 := by omega
    have h3 : (w j : ℤ) % 2 = 1 := by omega
    simp only [h2, h3] at h1
    omega
  have hT : 2 ≤ ∑ i, ((w i : ℤ) % 3 + 1) / 2 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hunit 3 (by norm_num)
    have h1 := Finset.add_le_sum (f := fun i => ((w i : ℤ) % 3 + 1) / 2) (s := Finset.univ)
      (fun i _ => by omega) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have h2 : ((w i : ℤ) % 3 + 1) / 2 = 1 := by omega
    have h3 : ((w j : ℤ) % 3 + 1) / 2 = 1 := by omega
    simp only [h2, h3] at h1
    omega
  by_contra hcon
  have key : ∀ p h : ℕ, LRC5.chk p h = true → p.Prime → p = 2 * h + 1 → 5 ≤ p → ∃ i, p ∣ w i := by
    intro p h hc hp hh h5
    by_contra hnd
    push Not at hnd
    obtain ⟨t, ht, hfar⟩ := LRC5.prime_case hc hp hh h5 w hE hT hnd
    refine hcon ⟨t, ht, fun i => ?_⟩
    have h6 : (1 : ℝ) / ((5 + 1 : ℕ) : ℝ) = 1 / 6 := by norm_num
    have h7 := hfar i
    unfold LRC5.far at h7
    rw [Int.cast_natCast] at h7
    rw [ge_iff_le, h6]
    exact h7
  have hd : ∀ i, w i ∣ ∏ i, w i := fun i => Finset.dvd_prod_of_mem w (Finset.mem_univ i)
  obtain ⟨_, q4⟩ := hsieve 4 (by norm_num) (by norm_num)
  obtain ⟨_, q3⟩ := hsieve 3 (by norm_num) (by norm_num)
  obtain ⟨_, q5⟩ := hsieve 5 (by norm_num) (by norm_num)
  obtain ⟨_, q29⟩ := key 29 14 LRC5.chk29 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q31⟩ := key 31 15 LRC5.chk31 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q37⟩ := key 37 18 LRC5.chk37 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q41⟩ := key 41 20 LRC5.chk41 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q43⟩ := key 43 21 LRC5.chk43 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q47⟩ := key 47 23 LRC5.chk47 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q53⟩ := key 53 26 LRC5.chk53 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q59⟩ := key 59 29 LRC5.chk59 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q61⟩ := key 61 30 LRC5.chk61 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q67⟩ := key 67 33 LRC5.chk67 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q71⟩ := key 71 35 LRC5.chk71 (by norm_num) (by norm_num) (by norm_num)
  have d1 : 4 * 3 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (q4.trans (hd _)) (q3.trans (hd _))
  have d2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d1 (q5.trans (hd _))
  have d3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 (q29.trans (hd _))
  have d4 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 (q31.trans (hd _))
  have d5 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 (q37.trans (hd _))
  have d6 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d5 (q41.trans (hd _))
  have d7 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d6 (q43.trans (hd _))
  have d8 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d7 (q47.trans (hd _))
  have d9 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d8 (q53.trans (hd _))
  have d10 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d9 (q59.trans (hd _))
  have d11 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d10 (q61.trans (hd _))
  have d12 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d11 (q67.trans (hd _))
  have d13 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d12 (q71.trans (hd _))
  have hPpos : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hpos i)
  have hQ : 150056117022484571820 ≤ ∏ i, w i := by
    have h1 := Nat.le_of_dvd hPpos d13
    norm_num at h1
    exact h1
  have hS : ∑ i, w i ≤ 50625 := by
    have h1 : ∑ i : Fin 5, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset.erase ∅, S.gcd w := by
      calc ∑ i : Fin 5, w i
          = ∑ S ∈ Finset.univ.image (fun i : Fin 5 => ({i} : Finset (Fin 5))), S.gcd w := by
            rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
            exact Finset.sum_congr rfl (fun i _ => by simp)
        _ ≤ _ := Finset.sum_le_sum_of_subset (by
            intro S hS
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hS
            simp)
    have h2 : (Nat.choose 6 2) ^ 4 = 50625 := by decide
    omega
  have hA := LRC5.amgm5 (fun i => (w i : ℝ)) (fun i => by positivity)
  have hQ' : (150056117022484571820 : ℝ) ≤ ∏ i, (w i : ℝ) := by exact_mod_cast hQ
  have hS' : ∑ i, (w i : ℝ) ≤ 50625 := by exact_mod_cast hS
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg (fun i _ => by positivity)
  have hB : ((∑ i, (w i : ℝ)) / 5) ^ 5 ≤ ((50625 : ℝ) / 5) ^ 5 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 5
  norm_num at hB
  linarith

/-! ## Part 2: Seven Lonely Runners (`k = 6`, Barajas and Serra 2008) -/

namespace BarajasSerra7

/-! ### Section 2A: Core 7-adic Arithmetic Modulo `N = 7 ^ (m + 1)` -/

def M (m : ℕ) : ℤ := (7 : ℤ) ^ m
def N (m : ℕ) : ℤ := (7 : ℤ) ^ (m + 1)

lemma M_pos (m : ℕ) : 0 < M m := by unfold M; positivity
lemma N_pos (m : ℕ) : 0 < N m := by unfold N; positivity
lemma M_ne_zero (m : ℕ) : M m ≠ 0 := (M_pos m).ne'
lemma N_ne_zero (m : ℕ) : N m ≠ 0 := (N_pos m).ne'

lemma N_eq (m : ℕ) : N m = 7 * M m := by
  unfold N M
  rw [pow_succ']

def qNat (m : ℕ) (x : ℤ) : ℕ := ((x % N m) / M m).toNat
def q (m : ℕ) (x : ℤ) : ZMod 7 := (qNat m x : ZMod 7)
def frac (m : ℕ) (x : ℤ) : ℤ := x % M m

lemma qNat_lt (m : ℕ) (x : ℤ) : qNat m x < 7 := by
  unfold qNat
  have hM : 0 < M m := M_pos m
  have h0 : 0 ≤ x % N m := Int.emod_nonneg x (N_ne_zero m)
  have hlt : x % N m < 7 * M m := by rw [← N_eq]; exact Int.emod_lt_of_pos x (N_pos m)
  have hd0 : 0 ≤ (x % N m) / M m := Int.ediv_nonneg h0 hM.le
  have hd7 : (x % N m) / M m < 7 := by
    rw [Int.ediv_lt_iff_lt_mul hM]
    linarith
  omega

lemma qNat_cast (m : ℕ) (x : ℤ) : (qNat m x : ℤ) = (x % N m) / M m := by
  unfold qNat
  have hM : 0 < M m := M_pos m
  have h0 : 0 ≤ x % N m := Int.emod_nonneg x (N_ne_zero m)
  exact Int.toNat_of_nonneg (Int.ediv_nonneg h0 hM.le)

lemma q_val (m : ℕ) (x : ℤ) : (q m x).val = qNat m x :=
  ZMod.val_natCast_of_lt (qNat_lt m x)

lemma frac_nonneg (m : ℕ) (x : ℤ) : 0 ≤ frac m x :=
  Int.emod_nonneg x (M_ne_zero m)

lemma frac_lt (m : ℕ) (x : ℤ) : frac m x < M m :=
  Int.emod_lt_of_pos x (M_pos m)

lemma emod_N_eq (m : ℕ) (x : ℤ) : x % N m = (qNat m x : ℤ) * M m + frac m x := by
  rw [qNat_cast]
  have hdiv : (x % N m) % M m + M m * ((x % N m) / M m) = x % N m :=
    Int.emod_add_mul_ediv (x % N m) (M m)
  have hmod : (x % N m) % M m = frac m x := by
    unfold frac
    rw [Int.emod_emod_of_dvd x (by rw [N_eq]; exact dvd_mul_left _ _)]
  rw [hmod] at hdiv
  linarith

lemma q_emod_N (m : ℕ) (x : ℤ) : q m (x % N m) = q m x := by
  unfold q qNat
  rw [Int.emod_emod]

lemma q_of_decomp {m : ℕ} {x a r : ℤ} (hr0 : 0 ≤ r) (hr : r < M m) (hx : x = a * M m + r) :
    q m x = (a : ZMod 7) ∧ frac m x = r := by
  have hM : 0 < M m := M_pos m
  have hN : N m = 7 * M m := N_eq m
  have ha : a = 7 * (a / 7) + a % 7 := by linarith [Int.emod_add_mul_ediv a 7]
  have ha0 : 0 ≤ a % 7 := Int.emod_nonneg a (by norm_num)
  have ha7 : a % 7 < 7 := Int.emod_lt_of_pos a (by norm_num)
  have hxN : x = (a % 7 * M m + r) + N m * (a / 7) := by
    rw [hx, hN]
    conv_lhs => rw [ha]
    ring
  have hlo : 0 ≤ a % 7 * M m + r := by nlinarith
  have hhi : a % 7 * M m + r < N m := by rw [hN]; nlinarith
  have hmodN : x % N m = a % 7 * M m + r := by
    rw [hxN, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]
  have hdiv : (x % N m) / M m = a % 7 := by
    rw [hmodN, Int.add_comm, Int.mul_comm, Int.add_mul_ediv_left _ _ (M_ne_zero m),
      Int.ediv_eq_zero_of_lt hr0 hr, zero_add]
  have hfrac : frac m x = r := by
    unfold frac
    rw [hx, Int.add_comm, Int.mul_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hr]
  have hqNat : (qNat m x : ℤ) = a % 7 := by rw [qNat_cast, hdiv]
  refine ⟨?_, hfrac⟩
  unfold q
  have hcast : ((qNat m x : ℤ) : ZMod 7) = ((a % 7 : ℤ) : ZMod 7) := congrArg Int.cast hqNat
  simp only [Int.cast_natCast] at hcast
  rw [hcast]
  have h7 : ((a % 7 : ℤ) : ZMod 7) = (a : ZMod 7) := by
    have := congrArg (Int.cast (R := ZMod 7)) ha
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at this
    have h70 : (7 : ZMod 7) = 0 := by decide
    rw [h70, zero_mul, zero_add] at this
    exact this.symm
  exact h7

lemma q_eq_div_M (m : ℕ) (x : ℤ) : q m x = ((x / M m : ℤ) : ZMod 7) := by
  have hx : x = (x / M m) * M m + frac m x := by
    unfold frac
    linarith [Int.emod_add_mul_ediv x (M m)]
  exact (q_of_decomp (frac_nonneg m x) (frac_lt m x) hx).1

lemma q_add (m : ℕ) (x y : ℤ) :
    q m (x + y) = q m x + q m y + (if frac m x + frac m y < M m then 0 else 1) := by
  have hM : 0 < M m := M_pos m
  have hx : x = (x / M m) * M m + frac m x := by unfold frac; linarith [Int.emod_add_mul_ediv x (M m)]
  have hy : y = (y / M m) * M m + frac m y := by unfold frac; linarith [Int.emod_add_mul_ediv y (M m)]
  have hfx0 := frac_nonneg m x
  have hfy0 := frac_nonneg m y
  have hfx := frac_lt m x
  have hfy := frac_lt m y
  by_cases hc : frac m x + frac m y < M m
  · have hxy : x + y = (x / M m + y / M m) * M m + (frac m x + frac m y) := by
      conv_lhs => rw [hx, hy]
      ring
    have hq := (q_of_decomp (by linarith) hc hxy).1
    rw [if_pos hc, add_zero, hq, Int.cast_add, ← q_eq_div_M, ← q_eq_div_M]
  · have hxy : x + y = (x / M m + y / M m + 1) * M m + (frac m x + frac m y - M m) := by
      conv_lhs => rw [hx, hy]
      ring
    have hq := (q_of_decomp (by linarith) (by linarith) hxy).1
    rw [if_neg hc, hq, Int.cast_add, Int.cast_add, Int.cast_one, ← q_eq_div_M, ← q_eq_div_M]

lemma q_sub (m : ℕ) (x y : ℤ) :
    q m (x - y) = q m x - q m y - (if frac m y ≤ frac m x then 0 else 1) := by
  have hx : x = (x / M m) * M m + frac m x := by unfold frac; linarith [Int.emod_add_mul_ediv x (M m)]
  have hy : y = (y / M m) * M m + frac m y := by unfold frac; linarith [Int.emod_add_mul_ediv y (M m)]
  have hfx0 := frac_nonneg m x
  have hfy0 := frac_nonneg m y
  have hfx := frac_lt m x
  have hfy := frac_lt m y
  by_cases hc : frac m y ≤ frac m x
  · have hxy : x - y = (x / M m - y / M m) * M m + (frac m x - frac m y) := by
      conv_lhs => rw [hx, hy]
      ring
    have hq := (q_of_decomp (by linarith) (by linarith) hxy).1
    rw [if_pos hc, sub_zero, hq, Int.cast_sub, ← q_eq_div_M, ← q_eq_div_M]
  · have hxy : x - y = (x / M m - y / M m - 1) * M m + (frac m x - frac m y + M m) := by
      conv_lhs => rw [hx, hy]
      ring
    have hq := (q_of_decomp (by linarith) (by linarith) hxy).1
    rw [if_neg hc, hq, Int.cast_sub, Int.cast_sub, Int.cast_one, ← q_eq_div_M, ← q_eq_div_M]

lemma frac_eq_zero_iff (m : ℕ) (x : ℤ) : frac m x = 0 ↔ M m ∣ x :=
  Int.dvd_iff_emod_eq_zero.symm

lemma q_exact_add (m : ℕ) {x y : ℤ} (hy : M m ∣ y) :
    q m (x + y) = q m x + q m y ∧ frac m (x + y) = frac m x := by
  have hfy : frac m y = 0 := (frac_eq_zero_iff m y).mpr hy
  have h1 := q_add m x y
  rw [hfy, add_zero, if_pos (frac_lt m x), add_zero] at h1
  refine ⟨h1, ?_⟩
  unfold frac
  obtain ⟨k, rfl⟩ := hy
  rw [Int.add_mul_emod_self_left]

lemma q_exact_sub (m : ℕ) {x y : ℤ} (hy : M m ∣ y) :
    q m (x - y) = q m x - q m y ∧ frac m (x - y) = frac m x := by
  have hfy : frac m y = 0 := (frac_eq_zero_iff m y).mpr hy
  have h1 := q_sub m x y
  rw [hfy, if_pos (frac_nonneg m x), sub_zero] at h1
  refine ⟨h1, ?_⟩
  unfold frac
  obtain ⟨k, rfl⟩ := hy
  have : x - M m * k = x + M m * (-k) := by ring
  rw [this, Int.add_mul_emod_self_left]

lemma q_neg_of_not_dvd (m : ℕ) {x : ℤ} (hx : ¬ M m ∣ x) : q m (-x) = -q m x - 1 := by
  have hfx0 : 0 < frac m x := lt_of_le_of_ne (frac_nonneg m x)
    (fun h => hx ((frac_eq_zero_iff m x).mp h.symm))
  have hfx := frac_lt m x
  have hxd : x = (x / M m) * M m + frac m x := by unfold frac; linarith [Int.emod_add_mul_ediv x (M m)]
  have hnx : -x = (-(x / M m) - 1) * M m + (M m - frac m x) := by
    conv_lhs => rw [hxd]
    ring
  have hq := (q_of_decomp (by linarith) (by linarith) hnx).1
  rw [hq, Int.cast_sub, Int.cast_neg, Int.cast_one, ← q_eq_div_M]

lemma q_neg_of_dvd (m : ℕ) {x : ℤ} (hx : M m ∣ x) : q m (-x) = -q m x := by
  obtain ⟨k, rfl⟩ := hx
  have h1 : (M m * k) = k * M m + 0 := by ring
  have h2 : -(M m * k) = (-k) * M m + 0 := by ring
  rw [(q_of_decomp le_rfl (M_pos m) h1).1, (q_of_decomp le_rfl (M_pos m) h2).1, Int.cast_neg]

lemma q_mul_exact (m : ℕ) (u : ℤ) {x : ℤ} (hx : M m ∣ x) : q m (u * x) = (u : ZMod 7) * q m x := by
  obtain ⟨k, rfl⟩ := hx
  have h1 : M m * k = k * M m + 0 := by ring
  have h2 : u * (M m * k) = (u * k) * M m + 0 := by ring
  rw [(q_of_decomp le_rfl (M_pos m) h1).1, (q_of_decomp le_rfl (M_pos m) h2).1, Int.cast_mul]

lemma q_mul_nat (m : ℕ) (j : ℕ) (x : ℤ) :
    q m ((j : ℤ) * x) = (j : ZMod 7) * q m x + ((((j : ℤ) * frac m x) / M m : ℤ) : ZMod 7) := by
  have hx : x = (x / M m) * M m + frac m x := by unfold frac; linarith [Int.emod_add_mul_ediv x (M m)]
  have hrem : (j : ℤ) * frac m x = (((j : ℤ) * frac m x) / M m) * M m + ((j : ℤ) * frac m x) % M m := by
    linarith [Int.emod_add_mul_ediv ((j : ℤ) * frac m x) (M m)]
  have hjx : (j : ℤ) * x = ((j : ℤ) * (x / M m) + ((j : ℤ) * frac m x) / M m) * M m +
      ((j : ℤ) * frac m x) % M m := by
    conv_lhs => rw [hx]
    linear_combination hrem
  have hq := (q_of_decomp (Int.emod_nonneg _ (M_ne_zero m)) (Int.emod_lt_of_pos _ (M_pos m)) hjx).1
  rw [hq, Int.cast_add, Int.cast_mul, Int.cast_natCast, ← q_eq_div_M]

lemma carry_mul_nat_bounds (m : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : ℤ) :
    0 ≤ ((j : ℤ) * frac m x) / M m ∧ ((j : ℤ) * frac m x) / M m < (j : ℤ) := by
  have hM := M_pos m
  have hfx0 := frac_nonneg m x
  have hfx := frac_lt m x
  refine ⟨Int.ediv_nonneg (by positivity) hM.le, ?_⟩
  rw [Int.ediv_lt_iff_lt_mul hM]
  have hj' : (0 : ℤ) < j := by omega
  nlinarith

lemma q_mul_step (m : ℕ) (a b : ℤ) (x : ℤ) :
    q m ((a + b) * x) = q m (a * x) + q m (b * x) +
      (if frac m (a * x) + frac m (b * x) < M m then 0 else 1) := by
  rw [add_mul, q_add]

/-- Good distance condition at time `lam / 7^(m+1)`: residue of `lam * x` mod `N m` lies in
`[M m, 6 * M m]`. -/
def GoodAt (m : ℕ) (lam x : ℤ) : Prop :=
  M m ≤ (lam * x) % N m ∧ (lam * x) % N m ≤ 6 * M m

lemma goodAt_of_q {m : ℕ} {lam x : ℤ} (h0 : q m (lam * x) ≠ 0) (h6 : q m (lam * x) ≠ 6) :
    GoodAt m lam x := by
  have hlt := qNat_lt m (lam * x)
  have hv0 : qNat m (lam * x) ≠ 0 := by
    intro h
    apply h0
    unfold q
    rw [h]; rfl
  have hv6 : qNat m (lam * x) ≠ 6 := by
    intro h
    apply h6
    unfold q
    rw [h]; rfl
  have h15 : 1 ≤ qNat m (lam * x) ∧ qNat m (lam * x) ≤ 5 := by omega
  have hmod := emod_N_eq m (lam * x)
  have hfx0 := frac_nonneg m (lam * x)
  have hfx := frac_lt m (lam * x)
  have hM := M_pos m
  have hq1 : (1 : ℤ) ≤ (qNat m (lam * x) : ℤ) := by exact_mod_cast h15.1
  have hq5 : (qNat m (lam * x) : ℤ) ≤ 5 := by exact_mod_cast h15.2
  refine ⟨by nlinarith, by nlinarith⟩

lemma goodAt_neg {m : ℕ} {lam x : ℤ} : GoodAt m lam (-x) ↔ GoodAt m lam x := by
  have hN : N m = 7 * M m := N_eq m
  have hM := M_pos m
  have haux : ∀ y : ℤ, GoodAt m lam y → GoodAt m lam (-y) := by
    intro y ⟨h1, h2⟩
    have hy : lam * (-y) = -(lam * y) := by ring
    rw [GoodAt, hy]
    have hpos : 0 < (lam * y) % N m := by linarith
    have hlt : (lam * y) % N m < N m := Int.emod_lt_of_pos _ (N_pos m)
    have hneg : (-(lam * y)) % N m = N m - (lam * y) % N m := by
      have hd : -(lam * y) = (N m - (lam * y) % N m) + N m * (-((lam * y) / N m) - 1) := by
        linarith [Int.emod_add_mul_ediv (lam * y) (N m)]
      rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    rw [hneg]
    exact ⟨by linarith, by linarith⟩
  exact ⟨fun h => by simpa using haux (-x) h, haux x⟩

lemma goodAt_of_exact_val {m : ℕ} {lam x : ℤ} (hM : M m ∣ x) (hN : ¬ N m ∣ x)
    (hlam : ¬ (7 : ℤ) ∣ lam) : GoodAt m lam x := by
  have hN_eq := N_eq m
  have hMpos := M_pos m
  obtain ⟨k, rfl⟩ := hM
  have hk7 : ¬ (7 : ℤ) ∣ k := by
    intro h
    obtain ⟨t, rfl⟩ := h
    apply hN
    refine ⟨t, ?_⟩
    rw [hN_eq]; ring
  have hlk7 : ¬ (7 : ℤ) ∣ lam * k := by
    intro h
    have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact (hp.dvd_or_dvd h).elim hlam hk7
  have hmod : (lam * (M m * k)) % N m = ((lam * k) % 7) * M m := by
    have hd : lam * (M m * k) = ((lam * k) % 7) * M m + N m * ((lam * k) / 7) := by
      rw [hN_eq]
      have := (Int.emod_add_mul_ediv (lam * k) 7).symm
      linear_combination M m * this
    have hr0 : 0 ≤ (lam * k) % 7 := Int.emod_nonneg _ (by norm_num)
    have hr7 : (lam * k) % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
    rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by nlinarith) (by rw [hN_eq]; nlinarith)]
  have hr_ne : (lam * k) % 7 ≠ 0 := fun h => hlk7 (Int.dvd_of_emod_eq_zero h)
  have hr0 : 0 ≤ (lam * k) % 7 := Int.emod_nonneg _ (by norm_num)
  have hr7 : (lam * k) % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
  have hr1 : 1 ≤ (lam * k) % 7 := by omega
  have hr6 : (lam * k) % 7 ≤ 6 := by omega
  rw [GoodAt, hmod]
  exact ⟨by nlinarith, by nlinarith⟩

lemma dist_ge_seventh_of_goodAt {m : ℕ} {lam : ℤ} {w : ℕ} (hg : GoodAt m lam (w : ℤ)) :
    dist (((((lam % N m : ℤ) : ℝ) / (N m : ℝ)) * (w : ℝ) : ℝ) : UnitAddCircle) 0 ≥
      1 / ((6 + 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast N_pos m
  have hNeq : (N m : ℝ) = 7 * (M m : ℝ) := by exact_mod_cast N_eq m
  set lam' := lam % N m
  have hmod_eq : (lam' * (w : ℤ)) % N m = (lam * (w : ℤ)) % N m := by
    simp [lam', Int.mul_emod]
  unfold GoodAt at hg
  rw [← hmod_eq] at hg
  set qz := (lam' * (w : ℤ)) / N m
  set rz := (lam' * (w : ℤ)) % N m
  have hdm : ((lam' : ℝ) * (w : ℝ)) = (N m : ℝ) * (qz : ℝ) + (rz : ℝ) := by
    have h : lam' * (w : ℤ) = N m * qz + rz := by linarith [Int.emod_add_mul_ediv (lam' * (w : ℤ)) (N m)]
    exact_mod_cast h
  have hr1 : (M m : ℝ) ≤ (rz : ℝ) := by exact_mod_cast hg.1
  have hr2 : (rz : ℝ) ≤ 6 * (M m : ℝ) := by exact_mod_cast hg.2
  have hy : ((lam' : ℝ) / (N m : ℝ)) * (w : ℝ) = (qz : ℝ) + (rz : ℝ) / (N m : ℝ) := by
    field_simp
    linear_combination hdm
  have hf1 : (1 : ℝ) / 7 ≤ (rz : ℝ) / (N m : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hNpos, hNeq]
    linarith
  have hf2 : (rz : ℝ) / (N m : ℝ) ≤ 6 / 7 := by
    rw [div_le_div_iff₀ hNpos (by norm_num), hNeq]
    linarith
  rw [dist_zero_right, UnitAddCircle.norm_eq, hy]
  have h7 : ((6 + 1 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7, ge_iff_le]
  generalize round ((qz : ℝ) + (rz : ℝ) / (N m : ℝ)) = rint
  rcases le_or_gt (rint - qz) 0 with h | h
  · have h' : ((rint : ℝ) - (qz : ℝ)) ≤ 0 := by exact_mod_cast h
    rw [le_abs]; left; linarith
  · have h0 : (1 : ℤ) ≤ rint - qz := h
    have h' : (1 : ℝ) ≤ (rint : ℝ) - (qz : ℝ) := by exact_mod_cast h0
    rw [le_abs]; right; linarith

lemma exists_time_of_goodAt {m : ℕ} {w : Fin 6 → ℕ} {lam : ℤ}
    (hg : ∀ i : Fin 6, GoodAt m lam (w i : ℤ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 6, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  have hlam0 : 0 ≤ lam % N m := Int.emod_nonneg lam (N_ne_zero m)
  have hNpos : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast N_pos m
  refine ⟨((lam % N m : ℤ) : ℝ) / (N m : ℝ), div_nonneg (by exact_mod_cast hlam0) hNpos.le,
    fun i => dist_ge_seventh_of_goodAt (hg i)⟩

/-! #### 7-adic valuation and `Lambda_j` multipliers -/

def v7 (m : ℕ) (x : ℤ) : ℕ :=
  if N m ∣ x then m + 1 else x.natAbs.factorization 7

def r7 (m : ℕ) (x : ℤ) : ZMod 7 :=
  ((x / (7 : ℤ) ^ (v7 m x) : ℤ) : ZMod 7)

lemma pow_seven_dvd_iff_natAbs (j : ℕ) (x : ℤ) :
    (7 : ℤ) ^ j ∣ x ↔ 7 ^ j ∣ x.natAbs := by
  rw [← Int.natAbs_dvd_natAbs]
  simp

lemma v7_le_m_iff (m : ℕ) (x : ℤ) : v7 m x ≤ m ↔ ¬ N m ∣ x := by
  unfold v7
  by_cases hN : N m ∣ x
  · simp [hN]
  · simp only [hN, ↓reduceIte, not_false_eq_true, iff_true]
    have hx0 : x.natAbs ≠ 0 := by
      intro h0
      apply hN
      have : x = 0 := Int.natAbs_eq_zero.mp h0
      rw [this]; exact dvd_zero _
    by_contra hgt
    have hge : m + 1 ≤ x.natAbs.factorization 7 := by omega
    have hdvd : 7 ^ (m + 1) ∣ x.natAbs :=
      ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hx0).mpr hge)
    exact hN ((pow_seven_dvd_iff_natAbs (m + 1) x).mpr hdvd)

lemma pow_seven_dvd_of_le_v7 {m j : ℕ} {x : ℤ} (h : j ≤ v7 m x) : (7 : ℤ) ^ j ∣ x := by
  by_cases hN : N m ∣ x
  · by_cases hjm : j ≤ m + 1
    · exact dvd_trans (pow_dvd_pow (7 : ℤ) hjm) hN
    · unfold v7 at h; simp [hN] at h; omega
  · have hx0 : x.natAbs ≠ 0 := by
      intro h0; exact hN (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    unfold v7 at h; simp [hN] at h
    exact (pow_seven_dvd_iff_natAbs j x).mpr
      ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hx0).mpr h)

lemma not_pow_seven_dvd_of_v7_lt {m j : ℕ} {x : ℤ} (hm : v7 m x ≤ m) (h : v7 m x < j) :
    ¬ (7 : ℤ) ^ j ∣ x := by
  intro hd
  have hN : ¬ N m ∣ x := (v7_le_m_iff m x).mp hm
  have hx0 : x.natAbs ≠ 0 := by
    intro h0; exact hN (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
  have hd' : 7 ^ j ∣ x.natAbs := (pow_seven_dvd_iff_natAbs j x).mp hd
  have hle' := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hx0).mp hd'
  unfold v7 at h; simp [hN] at h; omega

lemma r7_ne_zero {m : ℕ} {x : ℤ} (hx : v7 m x ≤ m) : r7 m x ≠ 0 := by
  intro h0
  have hdvd : (7 : ℤ) ∣ x / (7 : ℤ) ^ (v7 m x) := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x / (7 : ℤ) ^ (v7 m x)) 7).mp h0
  have hpow : (7 : ℤ) ^ (v7 m x) ∣ x := pow_seven_dvd_of_le_v7 le_rfl
  obtain ⟨t, ht⟩ := hdvd
  have h1 : (7 : ℤ) ^ (v7 m x + 1) ∣ x := by
    refine ⟨t, ?_⟩
    rw [pow_succ, mul_assoc, ← ht]
    exact (Int.mul_ediv_cancel' hpow).symm
  exact not_pow_seven_dvd_of_v7_lt hx (Nat.lt_succ_self _) h1

lemma v7_mul_unit {m : ℕ} {u x : ℤ} (hu : ¬ (7 : ℤ) ∣ u) : v7 m (u * x) = v7 m x := by
  have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hdvd_iff : ∀ k : ℕ, ∀ y : ℤ, (7 : ℤ) ^ k ∣ u * y ↔ (7 : ℤ) ^ k ∣ y := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      constructor
      · intro h
        have h7 : (7 : ℤ) ∣ u * y := dvd_trans (dvd_pow_self (7 : ℤ) (Nat.succ_ne_zero k)) h
        have hy7 : (7 : ℤ) ∣ y := (hp7.dvd_or_dvd h7).resolve_left hu
        obtain ⟨y', rfl⟩ := hy7
        rw [pow_succ'] at h ⊢
        have h' : (7 : ℤ) ^ k ∣ u * y' := by
          obtain ⟨t, ht⟩ := h
          refine ⟨t, ?_⟩
          have : (7 : ℤ) * (u * y') = 7 * ((7 : ℤ) ^ k * t) := by linear_combination ht
          exact mul_left_cancel₀ (by norm_num) this
        exact mul_dvd_mul_left 7 ((ih y').mp h')
      · intro h; exact dvd_mul_of_dvd_right h u
  by_cases hN : N m ∣ x
  · have hNu : N m ∣ u * x := (hdvd_iff (m + 1) x).mpr hN
    unfold v7; simp [hN, hNu]
  · have hNu : ¬ N m ∣ u * x := fun h => hN ((hdvd_iff (m + 1) x).mp h)
    unfold v7; simp only [hN, hNu, ↓reduceIte]
    have hu0 : u.natAbs ≠ 0 := fun h0 => hu (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    have hx0 : x.natAbs ≠ 0 := fun h0 => hN (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    have hu7 : u.natAbs.factorization 7 = 0 := by
      by_contra hne
      have h1 : 7 ∣ u.natAbs := by
        simpa using (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hu0).mpr (by omega : 1 ≤ _)
      exact hu ((pow_seven_dvd_iff_natAbs 1 u).mpr (by simpa using h1))
    rw [Int.natAbs_mul, Nat.factorization_mul hu0 hx0, Finsupp.add_apply, hu7, zero_add]

lemma r7_mul_unit {m : ℕ} {u x : ℤ} (hu : ¬ (7 : ℤ) ∣ u) :
    r7 m (u * x) = (u : ZMod 7) * r7 m x := by
  unfold r7
  rw [v7_mul_unit hu]
  have hpow : (7 : ℤ) ^ (v7 m x) ∣ x := pow_seven_dvd_of_le_v7 le_rfl
  rw [Int.mul_ediv_assoc u hpow, Int.cast_mul]

/-- Multiplier `1 + k * 7^(m - j) ∈ Lambda_j` (`0 ≤ j < m`). -/
def lamLevel (m j : ℕ) (k : ℤ) : ℤ := 1 + k * (7 : ℤ) ^ (m - j)

lemma not_seven_dvd_lamLevel {m j : ℕ} (hj : j < m) (k : ℤ) :
    ¬ (7 : ℤ) ∣ lamLevel m j k := by
  intro h
  have h1 : (7 : ℤ) ∣ k * (7 : ℤ) ^ (m - j) :=
    dvd_mul_of_dvd_right (dvd_pow_self (7 : ℤ) (by omega)) k
  have h2 : (7 : ℤ) ∣ 1 := by
    have : (1 : ℤ) = lamLevel m j k - k * (7 : ℤ) ^ (m - j) := by unfold lamLevel; ring
    rw [this]
    exact dvd_sub h h1
  omega

lemma lamLevel_mul_of_dvd {m j : ℕ} (hj : j < m) (k : ℤ) {x : ℤ} (hx : (7 : ℤ) ^ j ∣ x) :
    q m (lamLevel m j k * x) = q m x + (k : ZMod 7) * ((x / (7 : ℤ) ^ j : ℤ) : ZMod 7) ∧
      frac m (lamLevel m j k * x) = frac m x := by
  obtain ⟨t, rfl⟩ := hx
  have hpow : (7 : ℤ) ^ (m - j) * (7 : ℤ) ^ j = M m := by
    unfold M
    rw [← pow_add, Nat.sub_add_cancel hj.le]
  have hmul : lamLevel m j k * ((7 : ℤ) ^ j * t) = (7 : ℤ) ^ j * t + M m * (k * t) := by
    unfold lamLevel
    linear_combination k * t * hpow
  have hdiv : ((7 : ℤ) ^ j * t) / (7 : ℤ) ^ j = t :=
    Int.mul_ediv_cancel_left t (by positivity)
  rw [hmul, hdiv]
  have hadd := q_exact_add m (x := (7 : ℤ) ^ j * t) (y := M m * (k * t)) (dvd_mul_right _ _)
  refine ⟨?_, hadd.2⟩
  rw [hadd.1]
  have hkt : M m * (k * t) = (k * t) * M m + 0 := by ring
  rw [(q_of_decomp le_rfl (M_pos m) hkt).1, Int.cast_mul]

lemma lamLevel_emod_of_dvd_succ {m j : ℕ} (hj : j < m) (k : ℤ) {x : ℤ}
    (hx : (7 : ℤ) ^ (j + 1) ∣ x) : (lamLevel m j k * x) % N m = x % N m := by
  obtain ⟨t, rfl⟩ := hx
  have hpow : (7 : ℤ) ^ (m - j) * (7 : ℤ) ^ (j + 1) = N m := by
    unfold N
    rw [← pow_add]
    congr 1; omega
  have hmul : lamLevel m j k * ((7 : ℤ) ^ (j + 1) * t) = (7 : ℤ) ^ (j + 1) * t + N m * (k * t) := by
    unfold lamLevel
    linear_combination k * t * hpow
  rw [hmul, Int.add_mul_emod_self_left]

lemma exists_lamLevel_set_q {m j : ℕ} (hj : j < m) {x : ℤ} (hx : v7 m x = j) (c : ZMod 7) :
    ∃ k : ℤ, q m (lamLevel m j k * x) = c := by
  have hr : r7 m x ≠ 0 := r7_ne_zero (by omega)
  have hpow : (7 : ℤ) ^ j ∣ x := pow_seven_dvd_of_le_v7 (m := m) (by omega)
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let kZ : ZMod 7 := (c - q m x) * (r7 m x)⁻¹
  refine ⟨(kZ.val : ℤ), ?_⟩
  have h := (lamLevel_mul_of_dvd hj (kZ.val : ℤ) hpow).1
  rw [h]
  have hr_eq : ((x / (7 : ℤ) ^ j : ℤ) : ZMod 7) = r7 m x := by
    unfold r7; rw [hx]
  rw [hr_eq, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp [kZ, mul_assoc, inv_mul_cancel₀ hr]

lemma exists_unit_set_q_exact {m : ℕ} {x : ℤ} (hx : v7 m x = m) {c : ZMod 7} (hc : c ≠ 0) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧ q m (u * x) = c := by
  have hM : M m ∣ x := pow_seven_dvd_of_le_v7 (m := m) (by omega)
  have hN : ¬ N m ∣ x := (v7_le_m_iff m x).mp (by omega)
  have hqx_ne : q m x ≠ 0 := by
    have hr := r7_ne_zero (m := m) (x := x) (by omega)
    unfold r7 at hr
    rw [hx] at hr
    rwa [q_eq_div_M, M]
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let uZ : ZMod 7 := c * (q m x)⁻¹
  have huZ : uZ ≠ 0 := mul_ne_zero hc (inv_ne_zero hqx_ne)
  refine ⟨(uZ.val : ℤ), ?_, ?_⟩
  · intro hd
    have h0 : ((uZ.val : ℤ) : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
    exact huZ h0
  · rw [q_mul_exact m _ hM, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp [uZ, mul_assoc, inv_mul_cancel₀ hqx_ne]

lemma q_mul_lam0 {m : ℕ} (k : ℤ) {x : ℤ} :
    q m (lamLevel m 0 k * x) = q m x + (k : ZMod 7) * (x : ZMod 7) := by
  by_cases hm : 0 < m
  · have h := (lamLevel_mul_of_dvd hm k (show (7 : ℤ) ^ 0 ∣ x by simp)).1
    simpa using h
  · have hm0 : m = 0 := by omega
    subst hm0
    unfold lamLevel q qNat M N
    simp only [Nat.sub_zero, pow_zero, mul_one, zero_add, pow_one, Int.ediv_one]
    have hcast : ∀ y : ℤ, ((y % 7).toNat : ZMod 7) = (y : ZMod 7) := by
      intro y
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg y (by norm_num))]
      have h := (Int.emod_add_mul_ediv y 7).symm
      have hc := congrArg (Int.cast (R := ZMod 7)) h
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hc
      have h70 : (7 : ZMod 7) = 0 := by decide
      rw [h70, zero_mul, add_zero] at hc
      exact hc.symm
    rw [hcast ((1 + k) * x), hcast x, Int.cast_mul, Int.cast_add, Int.cast_one]
    ring

/-! ### Section 2B: Barajas-Serra Section 5 (`|D_7(0)| ≤ 4`, `m ≥ 1`) -/

/-- A subset of `ZMod 7` is contained in a cyclic arc of length `L`. -/
abbrev InArc7 (S : Finset (ZMod 7)) (L : ℕ) : Prop :=
  ∃ s : ZMod 7, ∀ x ∈ S, (x - s).val < L

lemma q_mul_nat_carry (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (z : ℤ) :
    ∃ c : ℕ, c < k ∧ q m ((k : ℤ) * z) = (k : ZMod 7) * q m z + (c : ZMod 7) := by
  have hb := carry_mul_nat_bounds m hk z
  set c := (((k : ℤ) * frac m z) / M m).toNat
  have hce : (c : ℤ) = ((k : ℤ) * frac m z) / M m := Int.toNat_of_nonneg hb.1
  refine ⟨c, ?_, ?_⟩
  · have h1 := hb.1; have h2 := hb.2; omega
  · rw [q_mul_nat m k z, ← hce, Int.cast_natCast]

private lemma inArc7_shift (S : Finset (ZMod 7)) (t : ZMod 7) (L : ℕ) :
    InArc7 (S.image (· - t)) L ↔ InArc7 S L := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s + t, fun x hx => ?_⟩
    have := hs (x - t) (Finset.mem_image_of_mem _ hx)
    rwa [show x - (s + t) = x - t - s by ring]
  · rintro ⟨s, hs⟩
    refine ⟨s - t, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [show x - t - (s - t) = x - s by ring]
    exact hs x hx

private lemma sec5_case1_step0 (a1 a2 a3 : ZMod 7) (h : ¬ InArc7 {0, a1, a2, a3} 5) :
    ∃ s : ZMod 7, ({0, a1, a2, a3} : Finset (ZMod 7)) = {s, s + 2, s + 4, s + 6} := by
  revert a1 a2 a3 h; decide

private lemma sec5_case2_step0 (a1 a2 : ZMod 7) (h : ¬ InArc7 {0, a1, a2} 4) :
    ∃ s : ZMod 7, ({0, a1, a2} : Finset (ZMod 7)) = {s, s + 1, s + 4} ∨
      ({0, a1, a2} : Finset (ZMod 7)) = {s, s + 2, s + 4} := by
  revert a1 a2 h; decide

lemma sec5_case1_any (m : ℕ) (d : Fin 4 → ℤ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ InArc7 (Finset.univ.image fun i => q m ((j : ℤ) * d i)) 5 := by
  by_cases h1 : InArc7 (Finset.univ.image fun i => q m ((1 : ℤ) * d i)) 5
  · exact ⟨1, by decide, by decide, h1⟩
  have himg : (Finset.univ.image fun i : Fin 4 => q m ((1 : ℤ) * d i)) =
      {q m (d 0), q m (d 1), q m (d 2), q m (d 3)} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, one_mul]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  rw [himg] at h1
  set a0 := q m (d 0)
  have h1' : ¬ InArc7 {0, q m (d 1) - a0, q m (d 2) - a0, q m (d 3) - a0} 5 := by
    intro h
    apply h1
    rw [← inArc7_shift _ a0 5]
    convert h using 1
    ext x; simp [a0]
  obtain ⟨s0, hs0⟩ := sec5_case1_step0 _ _ _ h1'
  set s := s0 + a0
  have hall_mem : ∀ i : Fin 4,
      q m (d i) = s ∨ q m (d i) = s + 2 ∨ q m (d i) = s + 4 ∨ q m (d i) = s + 6 := by
    intro i
    have hmem : q m (d i) - a0 ∈ ({0, q m (d 1) - a0, q m (d 2) - a0, q m (d 3) - a0} : Finset (ZMod 7)) := by
      fin_cases i <;> simp [a0]
    rw [hs0] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · left; linear_combination h
    · right; left; linear_combination h
    · right; right; left; linear_combination h
    · right; right; right; linear_combination h
  have hinj : ∀ i j : Fin 4, q m (d i) = q m (d j) → i = j := by
    intro i j hij
    by_contra hne
    have hcard : ({q m (d 0), q m (d 1), q m (d 2), q m (d 3)} : Finset (ZMod 7)).card ≤ 3 := by
      have heq : ({q m (d 0), q m (d 1), q m (d 2), q m (d 3)} : Finset (ZMod 7)) =
          (Finset.univ.erase j).image (fun k => q m (d k)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true]
        constructor
        · intro hx
          have : ∃ k : Fin 4, q m (d k) = x := by
            rcases hx with rfl | rfl | rfl | rfl
            exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
          obtain ⟨k, rfl⟩ := this
          by_cases hkj : k = j
          · exact ⟨i, hne, by rw [hkj, hij]⟩
          · exact ⟨k, hkj, rfl⟩
        · rintro ⟨k, _, rfl⟩; fin_cases k <;> simp
      rw [heq]
      exact (Finset.card_image_le).trans (by simp)
    have hcard4 : ({q m (d 0), q m (d 1), q m (d 2), q m (d 3)} : Finset (ZMod 7)).card = 4 := by
      have : ({0, q m (d 1) - a0, q m (d 2) - a0, q m (d 3) - a0} : Finset (ZMod 7)).card = 4 := by
        rw [hs0]
        have hfin : ∀ u : ZMod 7, ({u, u + 2, u + 4, u + 6} : Finset (ZMod 7)).card = 4 := by decide
        exact hfin s0
      have himg' : ({0, q m (d 1) - a0, q m (d 2) - a0, q m (d 3) - a0} : Finset (ZMod 7)) =
          ({q m (d 0), q m (d 1), q m (d 2), q m (d 3)} : Finset (ZMod 7)).image (· - a0) := by
        ext x; simp [a0]
      rw [himg', Finset.card_image_of_injective _ (fun x y hxy => sub_left_inj.mp hxy)] at this
      exact this
    omega
  choose c hc h3 using fun i : Fin 4 => q_mul_nat_carry m (k := 3) (by decide) (d i)
  have h3' : ∀ i, q m ((3 : ℤ) * d i) = 3 * q m (d i) + (c i : ZMod 7) := fun i => by simpa using h3 i
  by_cases hA : ∀ i : Fin 4, q m (d i) = s → c i ≠ 2
  · refine ⟨3, by decide, by decide, 3 * s + 4, ?_⟩
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [h3' i]
    have hci := hc i
    rcases hall_mem i with hi | hi | hi | hi
    · have hne2 := hA i hi
      rw [hi]; ring_nf
      generalize c i = ci at hci hne2 ⊢; interval_cases ci <;> first | exact absurd rfl hne2 | decide
    · rw [hi]; ring_nf
      generalize c i = ci at hci ⊢; interval_cases ci <;> decide
    · rw [hi]; ring_nf
      generalize c i = ci at hci ⊢; interval_cases ci <;> decide
    · rw [hi]; ring_nf
      generalize c i = ci at hci ⊢; interval_cases ci <;> decide
  push_neg at hA
  obtain ⟨iA, hiA_q, hiA_c⟩ := hA
  by_cases hB : ∀ i : Fin 4, q m (d i) = s + 6 → c i ≠ 0
  · refine ⟨3, by decide, by decide, 3 * s + 5, ?_⟩
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [h3' i]
    have hci := hc i
    rcases hall_mem i with hi | hi | hi | hi
    · have heq : i = iA := hinj i iA (hi.trans hiA_q.symm)
      rw [hi, heq, hiA_c]; simp only [Nat.cast_ofNat]; ring_nf; decide
    · rw [hi]; ring_nf
      generalize c i = ci at hci ⊢; interval_cases ci <;> decide
    · rw [hi]; ring_nf
      generalize c i = ci at hci ⊢; interval_cases ci <;> decide
    · have hne0 := hB i hi
      rw [hi]; ring_nf
      generalize c i = ci at hci hne0 ⊢; interval_cases ci <;> first | exact absurd rfl hne0 | decide
  push_neg at hB
  obtain ⟨iB, hiB_q, hiB_c⟩ := hB
  refine ⟨4, by decide, by decide, 4 * s + 1, ?_⟩
  intro x hx
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
  obtain ⟨i, rfl⟩ := hx
  have h4 := q_mul_step m 3 1 (d i)
  rw [show (3 + 1 : ℤ) = 4 by norm_num, one_mul, h3' i] at h4
  rw [h4]
  have hci := hc i
  rcases hall_mem i with hi | hi | hi | hi
  · have heq : i = iA := hinj i iA (hi.trans hiA_q.symm)
    rw [hi, heq, hiA_c]; simp only [Nat.cast_ofNat]; split_ifs <;> (ring_nf; decide)
  · rw [hi]; split_ifs <;> (ring_nf; generalize c i = ci at hci ⊢; interval_cases ci <;> decide)
  · rw [hi]; split_ifs <;> (ring_nf; generalize c i = ci at hci ⊢; interval_cases ci <;> decide)
  · have heq : i = iB := hinj i iB (hi.trans hiB_q.symm)
    rw [hi, heq, hiB_c]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)

lemma sec5_case2_any (m : ℕ) (d : Fin 3 → ℤ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ InArc7 (Finset.univ.image fun i => q m ((j : ℤ) * d i)) 4 := by
  by_cases h1 : InArc7 (Finset.univ.image fun i => q m ((1 : ℤ) * d i)) 4
  · exact ⟨1, by decide, by decide, h1⟩
  have himg : (Finset.univ.image fun i : Fin 3 => q m ((1 : ℤ) * d i)) =
      {q m (d 0), q m (d 1), q m (d 2)} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, one_mul]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [himg] at h1
  set a0 := q m (d 0)
  have h1' : ¬ InArc7 {0, q m (d 1) - a0, q m (d 2) - a0} 4 := by
    intro h
    apply h1
    rw [← inArc7_shift _ a0 4]
    convert h using 1
    ext x; simp [a0]
  obtain ⟨s0, hs0⟩ := sec5_case2_step0 _ _ h1'
  set s := s0 + a0
  rcases hs0 with hs0 | hs0
  · refine ⟨2, by decide, by decide, 2 * s, ?_⟩
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨c, hc, hq2⟩ := q_mul_nat_carry m (k := 2) (by decide) (d i)
    simp only [Nat.cast_ofNat] at hq2
    rw [hq2]
    have hmem : q m (d i) - a0 ∈ ({0, q m (d 1) - a0, q m (d 2) - a0} : Finset (ZMod 7)) := by
      fin_cases i <;> simp [a0]
    rw [hs0] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have hi : q m (d i) = s := by linear_combination h
      rw [hi]; ring_nf; interval_cases c <;> decide
    · have hi : q m (d i) = s + 1 := by linear_combination h
      rw [hi]; ring_nf; interval_cases c <;> decide
    · have hi : q m (d i) = s + 4 := by linear_combination h
      rw [hi]; ring_nf; interval_cases c <;> decide
  · have hall_mem : ∀ i : Fin 3, q m (d i) = s ∨ q m (d i) = s + 2 ∨ q m (d i) = s + 4 := by
      intro i
      have hmem : q m (d i) - a0 ∈ ({0, q m (d 1) - a0, q m (d 2) - a0} : Finset (ZMod 7)) := by
        fin_cases i <;> simp [a0]
      rw [hs0] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
    have hinj : ∀ i j : Fin 3, q m (d i) = q m (d j) → i = j := by
      intro i j hij
      by_contra hne
      have hcard : ({q m (d 0), q m (d 1), q m (d 2)} : Finset (ZMod 7)).card ≤ 2 := by
        have heq : ({q m (d 0), q m (d 1), q m (d 2)} : Finset (ZMod 7)) =
            (Finset.univ.erase j).image (fun k => q m (d k)) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true]
          constructor
          · intro hx
            have : ∃ k : Fin 3, q m (d k) = x := by
              rcases hx with rfl | rfl | rfl
              exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
            obtain ⟨k, rfl⟩ := this
            by_cases hkj : k = j
            · exact ⟨i, hne, by rw [hkj, hij]⟩
            · exact ⟨k, hkj, rfl⟩
          · rintro ⟨k, _, rfl⟩; fin_cases k <;> simp
        rw [heq]; exact (Finset.card_image_le).trans (by simp)
      have hcard3 : ({q m (d 0), q m (d 1), q m (d 2)} : Finset (ZMod 7)).card = 3 := by
        have : ({0, q m (d 1) - a0, q m (d 2) - a0} : Finset (ZMod 7)).card = 3 := by
          rw [hs0]
          have hfin : ∀ u : ZMod 7, ({u, u + 2, u + 4} : Finset (ZMod 7)).card = 3 := by decide
          exact hfin s0
        have himg' : ({0, q m (d 1) - a0, q m (d 2) - a0} : Finset (ZMod 7)) =
            ({q m (d 0), q m (d 1), q m (d 2)} : Finset (ZMod 7)).image (· - a0) := by
          ext x; simp [a0]
        rw [himg', Finset.card_image_of_injective _ (fun x y hxy => sub_left_inj.mp hxy)] at this
        exact this
      omega
    choose c hc h3 using fun i : Fin 3 => q_mul_nat_carry m (k := 3) (by decide) (d i)
    have h3' : ∀ i, q m ((3 : ℤ) * d i) = 3 * q m (d i) + (c i : ZMod 7) := fun i => by simpa using h3 i
    by_cases hA : ∀ i : Fin 3, q m (d i) = s → c i ≠ 2
    · refine ⟨3, by decide, by decide, 3 * s + 5, ?_⟩
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [h3' i]
      have hci := hc i
      rcases hall_mem i with hi | hi | hi
      · have hne2 := hA i hi
        rw [hi]; ring_nf
        generalize c i = ci at hci hne2 ⊢; interval_cases ci <;> first | exact absurd rfl hne2 | decide
      · rw [hi]; ring_nf
        generalize c i = ci at hci ⊢; interval_cases ci <;> decide
      · rw [hi]; ring_nf
        generalize c i = ci at hci ⊢; interval_cases ci <;> decide
    push_neg at hA
    obtain ⟨iA, hiA_q, hiA_c⟩ := hA
    by_cases hB : ∀ i : Fin 3, q m (d i) = s + 4 → c i ≠ 0
    · refine ⟨3, by decide, by decide, 3 * s + 6, ?_⟩
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [h3' i]
      have hci := hc i
      rcases hall_mem i with hi | hi | hi
      · have heq : i = iA := hinj i iA (hi.trans hiA_q.symm)
        rw [hi, heq, hiA_c]; simp only [Nat.cast_ofNat]; ring_nf; decide
      · rw [hi]; ring_nf
        generalize c i = ci at hci ⊢; interval_cases ci <;> decide
      · have hne0 := hB i hi
        rw [hi]; ring_nf
        generalize c i = ci at hci hne0 ⊢; interval_cases ci <;> first | exact absurd rfl hne0 | decide
    push_neg at hB
    obtain ⟨iB, hiB_q, hiB_c⟩ := hB
    refine ⟨4, by decide, by decide, 4 * s + 1, ?_⟩
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
    obtain ⟨i, rfl⟩ := hx
    have h4 := q_mul_step m 3 1 (d i)
    rw [show (3 + 1 : ℤ) = 4 by norm_num, one_mul, h3' i] at h4
    rw [h4]
    have hci := hc i
    rcases hall_mem i with hi | hi | hi
    · have heq : i = iA := hinj i iA (hi.trans hiA_q.symm)
      rw [hi, heq, hiA_c]; simp only [Nat.cast_ofNat]; split_ifs <;> (ring_nf; decide)
    · rw [hi]; split_ifs <;> (ring_nf; generalize c i = ci at hci ⊢; interval_cases ci <;> decide)
    · have heq : i = iB := hinj i iB (hi.trans hiB_q.symm)
      rw [hi, heq, hiB_c]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)

lemma sec5_case3_any (m : ℕ) (x y : ℤ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ InArc7 {q m ((j : ℤ) * x), q m ((j : ℤ) * y)} 2 := by
  by_cases h1 : InArc7 {q m ((1 : ℤ) * x), q m ((1 : ℤ) * y)} 2
  · exact ⟨1, by decide, by decide, h1⟩
  have hstep : ∀ a b : ZMod 7, ¬ InArc7 {a, b} 2 →
      (b = a + 2 ∨ b = a + 3) ∨ (a = b + 2 ∨ a = b + 3) := by decide
  have hsymm : ∀ u v : ℤ, q m v = q m u + 2 ∨ q m v = q m u + 3 →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ InArc7 {q m ((j : ℤ) * u), q m ((j : ℤ) * v)} 2 := by
    intro u v huv
    set s := q m u with hs_def
    rcases huv with huv | huv
    · obtain ⟨c0, hc0, h3u⟩ := q_mul_nat_carry m (k := 3) (by decide) u
      obtain ⟨c1, hc1, h3v⟩ := q_mul_nat_carry m (k := 3) (by decide) v
      simp only [Nat.cast_ofNat] at h3u h3v
      rw [← hs_def] at h3u
      rw [huv] at h3v
      by_cases h3ok : InArc7 {q m ((3 : ℤ) * u), q m ((3 : ℤ) * v)} 2
      · exact ⟨3, by decide, by decide, h3ok⟩
      have hbad3 : (c0 = 1 ∧ c1 = 0) ∨ (c0 = 2 ∧ c1 = 1) ∨ (c0 = 2 ∧ c1 = 0) := by
        by_contra hnot
        apply h3ok
        have hfin : ∀ (a b : Fin 3),
            ¬ ((a.val = 1 ∧ b.val = 0) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 0)) →
            ∃ t : ZMod 7, ((a.val : ZMod 7) - t).val < 2 ∧ ((6 + (b.val : ZMod 7)) - t).val < 2 := by
          decide
        obtain ⟨t, ht0, ht1⟩ := hfin ⟨c0, hc0⟩ ⟨c1, hc1⟩ hnot
        refine ⟨3 * s + t, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h3u, show 3 * s + (c0 : ZMod 7) - (3 * s + t) = (c0 : ZMod 7) - t by ring]; exact ht0
        · rw [h3v, show 3 * (s + 2) + (c1 : ZMod 7) - (3 * s + t) = (6 + (c1 : ZMod 7)) - t by ring]; exact ht1
      by_cases h4ok : InArc7 {q m ((4 : ℤ) * u), q m ((4 : ℤ) * v)} 2
      · exact ⟨4, by decide, by decide, h4ok⟩
      have h4u := q_mul_step m 3 1 u
      have h4v := q_mul_step m 3 1 v
      rw [show (3 + 1 : ℤ) = 4 by norm_num, one_mul, ← hs_def] at h4u
      rw [show (3 + 1 : ℤ) = 4 by norm_num, one_mul, huv] at h4v
      rcases hbad3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso; apply h4ok; refine ⟨4 * s + 1, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h4u, h3u]; simp only [Nat.cast_one]; split_ifs <;> (ring_nf; decide)
        · rw [h4v, h3v]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)
      · exfalso; apply h4ok; refine ⟨4 * s + 2, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h4u, h3u]; simp only [Nat.cast_ofNat]; split_ifs <;> (ring_nf; decide)
        · rw [h4v, h3v]; simp only [Nat.cast_one]; split_ifs <;> (ring_nf; decide)
      · have h4u_eq : q m (4 * u) = 4 * s + 3 := by
          by_contra hne
          apply h4ok; refine ⟨4 * s + 1, ?_⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rw [h4u, h3u] at hne ⊢; simp only [Nat.cast_ofNat] at hne ⊢; split_ifs at hne ⊢
            · ring_nf; decide
            · exfalso; apply hne; ring
          · rw [h4v, h3v]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)
        have h4v_eq : q m (4 * v) = 4 * s + 1 := by
          by_contra hne
          apply h4ok; refine ⟨4 * s + 2, ?_⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rw [h4u_eq]; ring_nf; decide
          · rw [h4v, h3v] at hne ⊢; simp only [Nat.cast_zero] at hne ⊢; split_ifs at hne ⊢
            · exfalso; apply hne; ring_nf; rw [show (8 : ZMod 7) = 1 from rfl]
            · ring_nf; decide
        refine ⟨5, by decide, by decide, 5 * s + 3, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat] at hz
        rcases hz with rfl | rfl
        · have h5u := q_mul_step m 4 1 u
          rw [show (4 + 1 : ℤ) = 5 by norm_num, one_mul, h4u_eq, ← hs_def] at h5u
          rw [h5u]; split_ifs <;> (ring_nf; decide)
        · have h5v := q_mul_step m 4 1 v
          rw [show (4 + 1 : ℤ) = 5 by norm_num, one_mul, h4v_eq, huv] at h5v
          rw [h5v]; split_ifs <;> (ring_nf; decide)
    · by_cases h2ok : InArc7 {q m ((2 : ℤ) * u), q m ((2 : ℤ) * v)} 2
      · exact ⟨2, by decide, by decide, h2ok⟩
      obtain ⟨c0, hc0, h2u⟩ := q_mul_nat_carry m (k := 2) (by decide) u
      obtain ⟨c1, hc1, h2v⟩ := q_mul_nat_carry m (k := 2) (by decide) v
      simp only [Nat.cast_ofNat] at h2u h2v
      rw [← hs_def] at h2u
      rw [huv] at h2v
      have hc01 : c0 = 1 ∧ c1 = 0 := by
        by_contra hnot
        apply h2ok
        have hfin : ∀ a b : Fin 2, ¬ (a.val = 1 ∧ b.val = 0) →
            ∃ t : ZMod 7, ((a.val : ZMod 7) - t).val < 2 ∧ ((6 + (b.val : ZMod 7)) - t).val < 2 := by
          decide
        obtain ⟨t, ht0, ht1⟩ := hfin ⟨c0, hc0⟩ ⟨c1, hc1⟩ hnot
        refine ⟨2 * s + t, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h2u, show 2 * s + (c0 : ZMod 7) - (2 * s + t) = (c0 : ZMod 7) - t by ring]; exact ht0
        · rw [h2v, show 2 * (s + 3) + (c1 : ZMod 7) - (2 * s + t) = (6 + (c1 : ZMod 7)) - t by ring]; exact ht1
      rcases hc01 with ⟨rfl, rfl⟩
      by_cases h3ok : InArc7 {q m ((3 : ℤ) * u), q m ((3 : ℤ) * v)} 2
      · exact ⟨3, by decide, by decide, h3ok⟩
      have h3u := q_mul_step m 2 1 u
      have h3v := q_mul_step m 2 1 v
      rw [show (2 + 1 : ℤ) = 3 by norm_num, one_mul, h2u, ← hs_def] at h3u
      rw [show (2 + 1 : ℤ) = 3 by norm_num, one_mul, h2v, huv] at h3v
      have h3u_eq : q m (3 * u) = 3 * s + 1 := by
        by_contra hne
        apply h3ok; refine ⟨3 * s + 2, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h3u] at hne ⊢; simp only [Nat.cast_one] at hne ⊢; split_ifs at hne ⊢
          · exfalso; apply hne; ring
          · ring_nf; decide
        · rw [h3v]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)
      have h3v_eq : q m (3 * v) = 3 * s + 3 := by
        by_contra hne
        apply h3ok; refine ⟨3 * s + 1, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h3u_eq]; ring_nf; decide
        · rw [h3v] at hne ⊢; simp only [Nat.cast_zero] at hne ⊢; split_ifs at hne ⊢
          · ring_nf; decide
          · exfalso; apply hne; ring_nf; rw [show (10 : ZMod 7) = 3 from rfl]
      refine ⟨5, by decide, by decide, 5 * s + 2, ?_⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat] at hz
      rcases hz with rfl | rfl
      · have h5u := q_mul_step m 2 3 u
        rw [show (2 + 3 : ℤ) = 5 by norm_num, h2u, h3u_eq] at h5u
        rw [h5u]; simp only [Nat.cast_one]; split_ifs <;> (ring_nf; decide)
      · have h5v := q_mul_step m 2 3 v
        rw [show (2 + 3 : ℤ) = 5 by norm_num, h2v, h3v_eq] at h5v
        rw [h5v]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)
  rw [one_mul, one_mul] at h1
  rcases hstep (q m x) (q m y) h1 with h | h
  · exact hsymm x y h
  · obtain ⟨j, hj1, hj5, hj⟩ := hsymm y x h
    refine ⟨j, hj1, hj5, ?_⟩
    simpa [Finset.pair_comm] using hj

/-- Finite `ZMod 7` rotation lemma for Section 5 (Cases 1, 2, 3). -/
lemma sec5_rot_case1 (s : ZMod 7) (hs : s ≠ 0) (a : Fin 4 → ZMod 7)
    (harc : InArc7 (Finset.univ.image a) 5) :
    ∃ k : ZMod 7, ∀ i : Fin 4, a i + k * s ≠ 0 ∧ a i + k * s ≠ 6 := by
  have hfin : ∀ z : ZMod 7, z.val < 5 → z + 1 ≠ 0 ∧ z + 1 ≠ 6 := by decide
  obtain ⟨t, ht⟩ := harc
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨(1 - t) * s⁻¹, fun i => ?_⟩
  have hi : (a i - t).val < 5 := ht (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have heq : a i + (1 - t) * s⁻¹ * s = (a i - t) + 1 := by
    rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]; ring
  rw [heq]
  exact hfin (a i - t) hi

lemma sec5_rot_case2 (s r : ZMod 7) (hs : s ≠ 0) (hr : r = 2 * s ∨ r = 4 * s)
    (a : Fin 3 → ZMod 7) (b : ZMod 7) (harc : InArc7 (Finset.univ.image a) 4) :
    ∃ k : ZMod 7, (∀ i : Fin 3, a i + k * s ≠ 0 ∧ a i + k * s ≠ 6) ∧
      (b + k * r ≠ 0 ∧ b + k * r ≠ 6) := by
  have hfin : ∀ (u : ZMod 7) (c : ZMod 7), (u = 2 ∨ u = 4) →
      ∃ d : ZMod 7, (d = 0 ∨ d = 1) ∧ c + d * u ≠ 0 ∧ c + d * u ≠ 6 := by decide
  have hfin2 : ∀ (z d : ZMod 7), z.val < 4 → (d = 0 ∨ d = 1) →
      z + 1 + d ≠ 0 ∧ z + 1 + d ≠ 6 := by decide
  obtain ⟨t, ht⟩ := harc
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let u : ZMod 7 := r * s⁻¹
  have hu : u = 2 ∨ u = 4 := by
    rcases hr with rfl | rfl
    · left; simp [u, mul_assoc, mul_inv_cancel₀ hs]
    · right; simp [u, mul_assoc, mul_inv_cancel₀ hs]
  obtain ⟨d, hd, hb0, hb6⟩ := hfin u (b + (1 - t) * s⁻¹ * r) hu
  refine ⟨(1 - t + d) * s⁻¹, fun i => ?_, ?_⟩
  · have hi : (a i - t).val < 4 := ht (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
    have heq : a i + (1 - t + d) * s⁻¹ * s = (a i - t) + 1 + d := by
      rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]; ring
    rw [heq]
    exact hfin2 (a i - t) d hi hd
  · have heq : b + (1 - t + d) * s⁻¹ * r = (b + (1 - t) * s⁻¹ * r) + d * u := by
      simp only [u]; ring
    rw [heq]
    exact ⟨hb0, hb6⟩

lemma sec5_rot_case3 (s r1 r2 : ZMod 7) (hs : s ≠ 0)
    (hr : (r1 = 2 * s ∧ r2 = 2 * s) ∨ (r1 = 2 * s ∧ r2 = 4 * s))
    (a0 a1 b1 b2 : ZMod 7) (harc : InArc7 {a0, a1} 2) :
    ∃ k : ZMod 7,
      (a0 + k * s ≠ 0 ∧ a0 + k * s ≠ 6) ∧
      (a1 + k * s ≠ 0 ∧ a1 + k * s ≠ 6) ∧
      (b1 + k * r1 ≠ 0 ∧ b1 + k * r1 ≠ 6) ∧
      (b2 + k * r2 ≠ 0 ∧ b2 + k * r2 ≠ 6) := by
  have hfin : ∀ (u1 u2 c1 c2 : ZMod 7), ((u1 = 2 ∧ u2 = 2) ∨ (u1 = 2 ∧ u2 = 4)) →
      ∃ d : ZMod 7, (d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) ∧
        c1 + d * u1 ≠ 0 ∧ c1 + d * u1 ≠ 6 ∧ c2 + d * u2 ≠ 0 ∧ c2 + d * u2 ≠ 6 := by decide
  have hfin2 : ∀ (z d : ZMod 7), z.val < 2 → (d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) →
      z + 1 + d ≠ 0 ∧ z + 1 + d ≠ 6 := by decide
  obtain ⟨t, ht⟩ := harc
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let u1 : ZMod 7 := r1 * s⁻¹
  let u2 : ZMod 7 := r2 * s⁻¹
  have hu : (u1 = 2 ∧ u2 = 2) ∨ (u1 = 2 ∧ u2 = 4) := by
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨by simp [u1, mul_assoc, mul_inv_cancel₀ hs], by simp [u2, mul_assoc, mul_inv_cancel₀ hs]⟩
    · right; exact ⟨by simp [u1, mul_assoc, mul_inv_cancel₀ hs], by simp [u2, mul_assoc, mul_inv_cancel₀ hs]⟩
  obtain ⟨d, hd, h10, h16, h20, h26⟩ :=
    hfin u1 u2 (b1 + (1 - t) * s⁻¹ * r1) (b2 + (1 - t) * s⁻¹ * r2) hu
  refine ⟨(1 - t + d) * s⁻¹, ?_, ?_, ?_, ?_⟩
  · have hi : (a0 - t).val < 2 := ht a0 (by simp)
    have heq : a0 + (1 - t + d) * s⁻¹ * s = (a0 - t) + 1 + d := by
      rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]; ring
    rw [heq]; exact hfin2 (a0 - t) d hi hd
  · have hi : (a1 - t).val < 2 := ht a1 (by simp)
    have heq : a1 + (1 - t + d) * s⁻¹ * s = (a1 - t) + 1 + d := by
      rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]; ring
    rw [heq]; exact hfin2 (a1 - t) d hi hd
  · have heq : b1 + (1 - t + d) * s⁻¹ * r1 = (b1 + (1 - t) * s⁻¹ * r1) + d * u1 := by
      simp only [u1]; ring
    rw [heq]; exact ⟨h10, h16⟩
  · have heq : b2 + (1 - t + d) * s⁻¹ * r2 = (b2 + (1 - t) * s⁻¹ * r2) + d * u2 := by
      simp only [u2]; ring
    rw [heq]; exact ⟨h20, h26⟩

/-- Core theorem of Barajas-Serra Section 5: any 4 integers coprime to 7 can be placed outside
`{0, 6}` using `j ∈ {1..5}` and `lamLevel m 0 k`. -/
theorem sec5_core {m : ℕ} (hm : 1 ≤ m) (d : Fin 4 → ℤ) (hd : ∀ i : Fin 4, ¬ (7 : ℤ) ∣ d i) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ ∃ k : ℤ,
      ∀ i : Fin 4, q m (lamLevel m 0 k * ((j : ℤ) * d i)) ≠ 0 ∧
        q m (lamLevel m 0 k * ((j : ℤ) * d i)) ≠ 6 := by
  -- Fold signs so every `(e i : ZMod 7) ∈ {1, 2, 4}`
  let e : Fin 4 → ℤ := fun i =>
    if (d i : ZMod 7) = 1 ∨ (d i : ZMod 7) = 2 ∨ (d i : ZMod 7) = 4 then d i else -d i
  have he_class : ∀ i, (e i : ZMod 7) = 1 ∨ (e i : ZMod 7) = 2 ∨ (e i : ZMod 7) = 4 := by
    intro i
    dsimp only [e]
    have hne : (d i : ZMod 7) ≠ 0 := fun h => hd i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    split_ifs with h
    · exact h
    · rw [Int.cast_neg]
      generalize (d i : ZMod 7) = z at hne h ⊢
      revert z hne h; decide
  have he_dvd : ∀ i, ¬ (7 : ℤ) ∣ e i := by
    intro i h
    have h0 : (e i : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rcases he_class i with h1 | h1 | h1 <;> rw [h1] at h0 <;> exact absurd h0 (by decide)
  -- Recover `d i` from `e i` via `q_neg_of_not_dvd`
  suffices hsuff : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ ∃ k : ℤ,
      ∀ i : Fin 4, q m (lamLevel m 0 k * ((j : ℤ) * e i)) ≠ 0 ∧
        q m (lamLevel m 0 k * ((j : ℤ) * e i)) ≠ 6 by
    obtain ⟨j, hj1, hj5, k, hk⟩ := hsuff
    refine ⟨j, hj1, hj5, k, fun i => ?_⟩
    have hi := hk i
    dsimp only [e] at hi
    split_ifs at hi with hc
    · exact hi
    · have hnd : ¬ M m ∣ lamLevel m 0 k * ((j : ℤ) * d i) := by
        intro hdiv
        have h7 : (7 : ℤ) ∣ lamLevel m 0 k * ((j : ℤ) * d i) :=
          dvd_trans (dvd_pow_self (7 : ℤ) (by omega)) hdiv
        have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
        rcases hp7.dvd_or_dvd h7 with h7l | h7jd
        · exact not_seven_dvd_lamLevel (by omega) k h7l
        · rcases hp7.dvd_or_dvd h7jd with h7j | h7d
          · have : (7 : ℤ) ∣ (j : ℤ) := h7j
            omega
          · exact hd i h7d
      have hneg : lamLevel m 0 k * ((j : ℤ) * -d i) = -(lamLevel m 0 k * ((j : ℤ) * d i)) := by ring
      rw [hneg, q_neg_of_not_dvd m hnd] at hi
      generalize q m (lamLevel m 0 k * ((j : ℤ) * d i)) = z at hi ⊢
      revert z hi; decide
  -- Partition Fin 4 by residue class in `{1, 2, 4}` via `Finset.card`
  have hpart : ∀ c : Fin 4 → ZMod 7, (∀ i, c i = 1 ∨ c i = 2 ∨ c i = 4) →
      (∃ s : ZMod 7, s ≠ 0 ∧ ∀ i, c i = s) ∨
      (∃ s : ZMod 7, ∃ p : Fin 4 ≃ Fin 4, s ≠ 0 ∧ c (p 0) = s ∧ c (p 1) = s ∧ c (p 2) = s ∧
        (c (p 3) = 2 * s ∨ c (p 3) = 4 * s)) ∨
      (∃ s : ZMod 7, ∃ p : Fin 4 ≃ Fin 4, s ≠ 0 ∧ c (p 0) = s ∧ c (p 1) = s ∧
        ((c (p 2) = 2 * s ∧ c (p 3) = 2 * s) ∨ (c (p 2) = 2 * s ∧ c (p 3) = 4 * s))) := by
    intro c hc
    let cnt : ZMod 7 → ℕ := fun s => (Finset.univ.filter fun i : Fin 4 => c i = s).card
    have hsum : cnt 1 + cnt 2 + cnt 4 = 4 := by
      have h12 : Disjoint (Finset.univ.filter fun i : Fin 4 => c i = 1)
          (Finset.univ.filter fun i : Fin 4 => c i = 2) :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
      have h124 : Disjoint ((Finset.univ.filter fun i : Fin 4 => c i = 1) ∪
          (Finset.univ.filter fun i : Fin 4 => c i = 2))
          (Finset.univ.filter fun i : Fin 4 => c i = 4) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun i _ h1 h4 => by rw [h1] at h4; exact absurd h4 (by decide),
               Finset.disjoint_filter.mpr fun i _ h2 h4 => by rw [h2] at h4; exact absurd h4 (by decide)⟩
      have hunion : ((Finset.univ.filter fun i : Fin 4 => c i = 1) ∪
          (Finset.univ.filter fun i : Fin 4 => c i = 2)) ∪
          (Finset.univ.filter fun i : Fin 4 => c i = 4) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases hc i with h | h | h
        · left; left; exact h
        · left; right; exact h
        · right; exact h
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint h124, Finset.card_union_of_disjoint h12] at hcard
      simpa [cnt] using hcard
    have h4_of_cnt : ∀ s : ZMod 7, s ≠ 0 → cnt s = 4 → ∃ s' : ZMod 7, s' ≠ 0 ∧ ∀ i, c i = s' := by
      intro s hs hcs
      refine ⟨s, hs, fun i => ?_⟩
      have heq : (Finset.univ.filter fun j : Fin 4 => c j = s) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [cnt] using hcs.ge)
      have hi : i ∈ (Finset.univ.filter fun j : Fin 4 => c j = s) := by rw [heq]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have h3_of_cnt : ∀ s : ZMod 7, (s = 1 ∨ s = 2 ∨ s = 4) → cnt s = 3 →
        ∃ s' : ZMod 7, ∃ p : Fin 4 ≃ Fin 4, s' ≠ 0 ∧ c (p 0) = s' ∧ c (p 1) = s' ∧ c (p 2) = s' ∧
          (c (p 3) = 2 * s' ∨ c (p 3) = 4 * s') := by
      intro s hs hcs
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl | rfl <;> decide
      obtain ⟨a, b, d', hab, had', hbd', hS⟩ := Finset.card_eq_three.mp hcs
      have hcomp_card : (Finset.univ \ ({a, b, d'} : Finset (Fin 4))).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ]
        have : ({a, b, d'} : Finset (Fin 4)).card = 3 := by rw [← hS]; exact hcs
        simp [this]
      obtain ⟨e', he'⟩ := Finset.card_eq_one.mp hcomp_card
      have he'_mem : e' ∈ Finset.univ \ ({a, b, d'} : Finset (Fin 4)) := by rw [he']; simp
      have hae : a ≠ e' := fun h => by subst h; simp at he'_mem
      have hbe : b ≠ e' := fun h => by subst h; simp at he'_mem
      have hde : d' ≠ e' := fun h => by subst h; simp at he'_mem
      let f : Fin 4 → Fin 4 := ![a, b, d', e']
      have hfinj : Function.Injective f := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢ <;>
          first | rfl | exact absurd hxy hab | exact absurd hxy.symm hab |
                  exact absurd hxy had' | exact absurd hxy.symm had' |
                  exact absurd hxy hbd' | exact absurd hxy.symm hbd' |
                  exact absurd hxy hae | exact absurd hxy.symm hae |
                  exact absurd hxy hbe | exact absurd hxy.symm hbe |
                  exact absurd hxy hde | exact absurd hxy.symm hde
      let p : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      have hmemS : ∀ x, x ∈ ({a, b, d'} : Finset (Fin 4)) → c x = s := fun x hx => by
        rw [← hS] at hx; exact (Finset.mem_filter.mp hx).2
      have hneS : c e' ≠ s := by
        intro h
        have : e' ∈ ({a, b, d'} : Finset (Fin 4)) := by rw [← hS]; simp [h]
        simp [this] at he'_mem
      refine ⟨s, p, hs0, hmemS a (by simp), hmemS b (by simp), hmemS d' (by simp), ?_⟩
      change c e' = 2 * s ∨ c e' = 4 * s
      rcases hs with rfl | rfl | rfl <;> rcases hc e' with hec | hec | hec <;>
        rw [hec] at hneS ⊢ <;> first | exact absurd rfl hneS | (left; decide) | (right; decide)
    have h2_of_cnt : ∀ s : ZMod 7, (s = 1 ∨ s = 2 ∨ s = 4) → cnt s = 2 → 1 ≤ cnt (2 * s) →
        ∃ s' : ZMod 7, ∃ p : Fin 4 ≃ Fin 4, s' ≠ 0 ∧ c (p 0) = s' ∧ c (p 1) = s' ∧
          ((c (p 2) = 2 * s' ∧ c (p 3) = 2 * s') ∨ (c (p 2) = 2 * s' ∧ c (p 3) = 4 * s')) := by
      intro s hs hcs hc2s
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl | rfl <;> decide
      obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hcs
      have hcomp_card : (Finset.univ \ ({a, b} : Finset (Fin 4))).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ]
        have : ({a, b} : Finset (Fin 4)).card = 2 := by rw [← hS]; exact hcs
        simp [this]
      obtain ⟨u, v, huv, hC⟩ := Finset.card_eq_two.mp hcomp_card
      have hu_mem : u ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hC]; simp
      have hv_mem : v ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hC]; simp
      have hmemS : ∀ x, x ∈ ({a, b} : Finset (Fin 4)) → c x = s := fun x hx => by
        rw [← hS] at hx; exact (Finset.mem_filter.mp hx).2
      have hneS : ∀ x, x ∈ ({u, v} : Finset (Fin 4)) → c x ≠ s := fun x hx h => by
        have h1 : x ∈ ({a, b} : Finset (Fin 4)) := by rw [← hS]; simp [h]
        have h2 : x ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hC]; exact hx
        simp [h1] at h2
      have h2_or_4 : ∀ x, x ∈ ({u, v} : Finset (Fin 4)) → c x = 2 * s ∨ c x = 4 * s := fun x hx => by
        have hne := hneS x hx
        rcases hs with rfl | rfl | rfl <;> rcases hc x with hcx | hcx | hcx <;>
          rw [hcx] at hne ⊢ <;> first | exact absurd rfl hne | (left; decide) | (right; decide)
      -- At least one of `u, v` has `c = 2 * s`
      have hex2 : c u = 2 * s ∨ c v = 2 * s := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < cnt (2 * s))
        have hcx : c x = 2 * s := (Finset.mem_filter.mp hx).2
        have hxne : x ∉ ({a, b} : Finset (Fin 4)) := fun h => by
          have h1 := hmemS x h; rw [hcx] at h1
          rcases hs with rfl | rfl | rfl <;> exact absurd h1 (by decide)
        have hxin : x ∈ ({u, v} : Finset (Fin 4)) := by rw [← hC]; simp [hxne]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxin
        rcases hxin with rfl | rfl
        · left; exact hcx
        · right; exact hcx
      have hbuild : ∀ d' e' : Fin 4, d' ≠ e' → d' ∈ ({u, v} : Finset (Fin 4)) →
          e' ∈ ({u, v} : Finset (Fin 4)) → c d' = 2 * s →
          ∃ p : Fin 4 ≃ Fin 4, c (p 0) = s ∧ c (p 1) = s ∧
            ((c (p 2) = 2 * s ∧ c (p 3) = 2 * s) ∨ (c (p 2) = 2 * s ∧ c (p 3) = 4 * s)) := by
        intro d' e' hde hd_in he_in hcd
        have hd_diff : d' ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hC]; exact hd_in
        have he_diff : e' ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hC]; exact he_in
        have had' : a ≠ d' := fun h => by subst h; simp at hd_diff
        have hbd' : b ≠ d' := fun h => by subst h; simp at hd_diff
        have hae' : a ≠ e' := fun h => by subst h; simp at he_diff
        have hbe' : b ≠ e' := fun h => by subst h; simp at he_diff
        let f : Fin 4 → Fin 4 := ![a, b, d', e']
        have hfinj : Function.Injective f := by
          intro x y hxy
          fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢ <;>
            first | rfl | exact absurd hxy hab | exact absurd hxy.symm hab |
                    exact absurd hxy had' | exact absurd hxy.symm had' |
                    exact absurd hxy hbd' | exact absurd hxy.symm hbd' |
                    exact absurd hxy hae' | exact absurd hxy.symm hae' |
                    exact absurd hxy hbe' | exact absurd hxy.symm hbe' |
                    exact absurd hxy hde | exact absurd hxy.symm hde
        let p : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        refine ⟨p, hmemS a (by simp), hmemS b (by simp), ?_⟩
        change (c d' = 2 * s ∧ c e' = 2 * s) ∨ (c d' = 2 * s ∧ c e' = 4 * s)
        rcases h2_or_4 e' he_in with hce | hce
        · left; exact ⟨hcd, hce⟩
        · right; exact ⟨hcd, hce⟩
      rcases hex2 with hcu | hcv
      · obtain ⟨p, hp⟩ := hbuild u v huv (by simp) (by simp) hcu
        exact ⟨s, p, hs0, hp⟩
      · obtain ⟨p, hp⟩ := hbuild v u huv.symm (by simp) (by simp) hcv
        exact ⟨s, p, hs0, hp⟩
    by_cases h14 : cnt 1 = 4
    · exact Or.inl (h4_of_cnt 1 (by decide) h14)
    by_cases h24 : cnt 2 = 4
    · exact Or.inl (h4_of_cnt 2 (by decide) h24)
    by_cases h44 : cnt 4 = 4
    · exact Or.inl (h4_of_cnt 4 (by decide) h44)
    by_cases h13 : cnt 1 = 3
    · exact Or.inr (Or.inl (h3_of_cnt 1 (Or.inl rfl) h13))
    by_cases h23 : cnt 2 = 3
    · exact Or.inr (Or.inl (h3_of_cnt 2 (Or.inr (Or.inl rfl)) h23))
    by_cases h43 : cnt 4 = 3
    · exact Or.inr (Or.inl (h3_of_cnt 4 (Or.inr (Or.inr rfl)) h43))
    -- Now every count is `≤ 2` and sums to `4`, so at least one is `2` with `2*s` count `≥ 1`!
    right; right
    by_cases h12 : cnt 1 = 2 ∧ 1 ≤ cnt 2
    · exact h2_of_cnt 1 (Or.inl rfl) h12.1 (by simpa using h12.2)
    by_cases h22 : cnt 2 = 2 ∧ 1 ≤ cnt 4
    · exact h2_of_cnt 2 (Or.inr (Or.inl rfl)) h22.1 (by simpa [show (2 : ZMod 7) * 2 = 4 by decide] using h22.2)
    have h42 : cnt 4 = 2 ∧ 1 ≤ cnt 1 := by omega
    exact h2_of_cnt 4 (Or.inr (Or.inr rfl)) h42.1 (by simpa [show (2 : ZMod 7) * 4 = 1 by decide] using h42.2)
  have hzmul : ∀ a b : ZMod 7, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
  have hznat : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → (j : ZMod 7) ≠ 0 := fun j h1 h5 => by
    interval_cases j <;> decide
  rcases hpart (fun i => (e i : ZMod 7)) he_class with
    ⟨s, hs, hall⟩ | ⟨s, p, hs, h0, h1, h2, h3⟩ | ⟨s, p, hs, h0, h1, h23⟩
  · -- Case 1: `|A_s| = 4`
    obtain ⟨j, hj1, hj5, harc⟩ := sec5_case1_any m e
    have hjs : ((j : ZMod 7) * s) ≠ 0 := hzmul _ _ (hznat j hj1 hj5) hs
    obtain ⟨kZ, hkZ⟩ := sec5_rot_case1 ((j : ZMod 7) * s) hjs (fun i => q m ((j : ℤ) * e i)) harc
    refine ⟨j, hj1, hj5, (kZ.val : ℤ), fun i => ?_⟩
    rw [q_mul_lam0, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast, hall i]
    exact hkZ i
  · -- Case 2: `|A_s| = 3`
    let e3 : Fin 3 → ℤ := ![e (p 0), e (p 1), e (p 2)]
    obtain ⟨j, hj1, hj5, harc⟩ := sec5_case2_any m e3
    have hjs : ((j : ZMod 7) * s) ≠ 0 := hzmul _ _ (hznat j hj1 hj5) hs
    have hr : (j : ZMod 7) * (e (p 3) : ZMod 7) = 2 * ((j : ZMod 7) * s) ∨
        (j : ZMod 7) * (e (p 3) : ZMod 7) = 4 * ((j : ZMod 7) * s) := by
      rcases h3 with h3 | h3
      · left; rw [h3]; ring
      · right; rw [h3]; ring
    obtain ⟨kZ, hk3, hk4⟩ := sec5_rot_case2 ((j : ZMod 7) * s) ((j : ZMod 7) * (e (p 3) : ZMod 7))
      hjs hr (fun i => q m ((j : ℤ) * e3 i)) (q m ((j : ℤ) * e (p 3))) harc
    refine ⟨j, hj1, hj5, (kZ.val : ℤ), fun i => ?_⟩
    obtain ⟨idx, rfl⟩ := p.surjective i
    rw [q_mul_lam0, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast]
    fin_cases idx
    · simpa [h0, e3] using hk3 0
    · simpa [h1, e3] using hk3 1
    · simpa [h2, e3] using hk3 2
    · exact hk4
  · -- Case 3: `|A_s| = 2`
    obtain ⟨j, hj1, hj5, harc⟩ := sec5_case3_any m (e (p 0)) (e (p 1))
    have hjs : ((j : ZMod 7) * s) ≠ 0 := hzmul _ _ (hznat j hj1 hj5) hs
    have hr : ((j : ZMod 7) * (e (p 2) : ZMod 7) = 2 * ((j : ZMod 7) * s) ∧
        (j : ZMod 7) * (e (p 3) : ZMod 7) = 2 * ((j : ZMod 7) * s)) ∨
        ((j : ZMod 7) * (e (p 2) : ZMod 7) = 2 * ((j : ZMod 7) * s) ∧
        (j : ZMod 7) * (e (p 3) : ZMod 7) = 4 * ((j : ZMod 7) * s)) := by
      rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · left; exact ⟨by rw [h2]; ring, by rw [h3]; ring⟩
      · right; exact ⟨by rw [h2]; ring, by rw [h3]; ring⟩
    obtain ⟨kZ, hk0, hk1, hk2, hk3⟩ := sec5_rot_case3 ((j : ZMod 7) * s)
      ((j : ZMod 7) * (e (p 2) : ZMod 7)) ((j : ZMod 7) * (e (p 3) : ZMod 7)) hjs hr
      (q m ((j : ℤ) * e (p 0))) (q m ((j : ℤ) * e (p 1)))
      (q m ((j : ℤ) * e (p 2))) (q m ((j : ℤ) * e (p 3))) harc
    refine ⟨j, hj1, hj5, (kZ.val : ℤ), fun i => ?_⟩
    obtain ⟨idx, rfl⟩ := p.surjective i
    rw [q_mul_lam0, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast]
    fin_cases idx
    · simpa [h0] using hk0
    · simpa [h1] using hk1
    · exact hk2
    · exact hk3

/-! ### Section 2C: Barajas-Serra Section 7 (`|D_7(0)| = 5`, `m = 1`, `N = 49` and `N = 98`) -/

def good49 (lam a : ℕ) : Bool :=
  Nat.ble 7 (lam * a % 49) && Nat.ble (lam * a % 49) 42

def good98 (lam a : ℕ) : Bool :=
  Nat.ble 14 (lam * a % 98) && Nat.ble (lam * a % 98) 84

def mk49 (a : ℕ) : ℕ :=
  LRC5.mk (fun lam => good49 lam a && decide (lam % 7 != 0)) 25

def hasLam98 (x0 x1 x2 x3 x4 x5 : ℕ) : Bool :=
  (List.range 48).any fun j =>
    let lam := j + 1
    good98 lam x0 && good98 lam x1 && good98 lam x2 && good98 lam x3 &&
      good98 lam x4 && good98 lam x5

def allEven6 (x0 x1 x2 x3 x4 x5 : ℕ) : Bool :=
  x0 % 2 == 0 && x1 % 2 == 0 && x2 % 2 == 0 && x3 % 2 == 0 && x4 % 2 == 0 && x5 % 2 == 0

def checkLifts98 (a0 a1 a2 a3 a4 : ℕ) : Bool :=
  [a0, 49 - a0].all fun x0 =>
  [a1, 49 - a1].all fun x1 =>
  [a2, 49 - a2].all fun x2 =>
  [a3, 49 - a3].all fun x3 =>
  [a4, 49 - a4].all fun x4 =>
  [7, 14, 21, 28, 35, 42].all fun x5 =>
    allEven6 x0 x1 x2 x3 x4 x5 || hasLam98 x0 x1 x2 x3 x4 x5

def row49 (mTable a : ℕ) : ℕ := (mTable >>> (25 * a)) % 2 ^ 25

def buildMask49 : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => LRC5.force (acc ||| (mk49 n <<< (25 * n))) (buildMask49 n)

def checkAll49_98 : Bool :=
  LRC5.force (buildMask49 25 0) fun T =>
  LRC5.force (row49 T 1) fun m0 =>
  LRC5.allGe 25 1 fun a1 =>
    if a1 % 7 == 0 then true else
    LRC5.force (m0 &&& row49 T a1) fun m1 =>
    LRC5.allGe 25 a1 fun a2 =>
      if a2 % 7 == 0 then true else
      LRC5.force (m1 &&& row49 T a2) fun m2 =>
      LRC5.allGe 25 a2 fun a3 =>
        if a3 % 7 == 0 then true else
        LRC5.force (m2 &&& row49 T a3) fun m3 =>
        LRC5.allGe 25 a3 fun a4 =>
          if a4 % 7 == 0 then true else
          Nat.ble 1 (m3 &&& row49 T a4) || checkLifts98 1 a1 a2 a3 a4

lemma checkAll49_98_true : checkAll49_98 = true := by decide +kernel

lemma buildMask49_testBit (n acc : ℕ) (hacc : ∀ i, acc.testBit i = true →
    good49 (i % 25) (i / 25) = true ∧ (i % 25) % 7 ≠ 0) :
    ∀ i, (buildMask49 n acc).testBit i = true →
      good49 (i % 25) (i / 25) = true ∧ (i % 25) % 7 ≠ 0 := by
  induction n generalizing acc with
  | zero => simpa [buildMask49] using hacc
  | succ n ih =>
    rw [buildMask49, LRC5.force_eq]
    apply ih
    intro i hi
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at hi
    rcases hi with hi | ⟨hge, hi⟩
    · exact hacc i hi
    · obtain ⟨hlt, hmk⟩ := LRC5.mk_spec _ _ _ hi
      obtain ⟨lam, rfl⟩ : ∃ lam, i = 25 * n + lam := ⟨i - 25 * n, by omega⟩
      rw [Nat.add_sub_cancel_left] at hlt hmk
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hmk
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt hlt, Nat.add_zero]
      exact hmk

lemma row49_spec {a lam : ℕ}
    (h : (row49 (buildMask49 25 0) a).testBit lam = true) :
    good49 lam a = true ∧ lam % 7 ≠ 0 := by
  rw [row49, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_shiftRight] at h
  have hinv := buildMask49_testBit 25 0 (by intro i hi; simp at hi) (25 * a + lam) h.2
  rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt h.1, Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt h.1, Nat.add_zero] at hinv

lemma dist_ge_seventh_of_good98 {lam : ℕ} {x : ℕ} (hg : good98 lam (x % 98) = true) :
    dist ((((lam : ℝ) / 98) * (x : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  rw [good98, Bool.and_eq_true] at hg
  have h1 : 14 ≤ lam * (x % 98) % 98 := Nat.le_of_ble_eq_true hg.1
  have h2 : lam * (x % 98) % 98 ≤ 84 := Nat.le_of_ble_eq_true hg.2
  have hmod : lam * x % 98 = lam * (x % 98) % 98 := by simp [Nat.mul_mod]
  rw [← hmod] at h1 h2
  set qn := lam * x / 98
  set rn := lam * x % 98
  have hdm : ((lam : ℝ) * (x : ℝ)) = 98 * (qn : ℝ) + (rn : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (lam * x) 98).symm
  have hr1 : (14 : ℝ) ≤ (rn : ℝ) := by exact_mod_cast h1
  have hr2 : (rn : ℝ) ≤ 84 := by exact_mod_cast h2
  have hy : ((lam : ℝ) / 98) * (x : ℝ) = ((qn : ℤ) : ℝ) + (rn : ℝ) / 98 := by
    rw [Int.cast_natCast]; field_simp; linear_combination hdm
  rw [dist_zero_right, UnitAddCircle.norm_eq, hy]
  have h7 : ((6 + 1 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7, ge_iff_le]
  generalize round (((qn : ℤ) : ℝ) + (rn : ℝ) / 98) = rint
  rcases le_or_gt (rint - (qn : ℤ)) 0 with h | h
  · have h' : ((rint : ℝ) - ((qn : ℤ) : ℝ)) ≤ 0 := by exact_mod_cast h
    rw [le_abs]; left; linarith
  · have h0 : (1 : ℤ) ≤ rint - (qn : ℤ) := h
    have h' : (1 : ℝ) ≤ (rint : ℝ) - ((qn : ℤ) : ℝ) := by exact_mod_cast h0
    rw [le_abs]; right; linarith

/-- Barajas-Serra Section 7 (`m = 1`, `|D_7(0)| = 5`, `|D_7(1)| = 1`). -/
theorem solve_m1 (w : Fin 6 → ℕ) (hgcd : Finset.univ.gcd w = 1)
    (i6 : Fin 6) (hi6_7 : 7 ∣ w i6) (hi6_49 : ¬ 49 ∣ w i6)
    (hother : ∀ i : Fin 6, i ≠ i6 → ¬ 7 ∣ w i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 6, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  -- Reindex `Fin 6` so index 5 is `i6` and indices 0..4 are coprime to 7
  let eIdx : Fin 6 ≃ Fin 6 := Equiv.swap 5 i6
  let v : Fin 6 → ℕ := fun i => w (eIdx i)
  have hv5_7 : 7 ∣ v 5 := by simp [v, eIdx, hi6_7]
  have hv5_49 : ¬ 49 ∣ v 5 := by simp [v, eIdx, hi6_49]
  have hv_nd : ∀ i : Fin 5, ¬ 7 ∣ v i.castSucc := by
    intro i
    apply hother
    intro h
    have h1 : eIdx i.castSucc = eIdx 5 := by simp [eIdx, h]
    have h2 : i.castSucc = 5 := eIdx.injective h1
    have hval : i.val = 5 := congrArg Fin.val h2
    have := i.isLt
    omega
  -- Scale by an odd unit `u` with `u * v 0 ≡ 1 (mod 49)` and `u ≡ 1 (mod 2)`
  have hco49 : Nat.Coprime (v 0) 49 := by
    have h7 : Nat.Coprime (v 0) 7 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (hv_nd 0)).symm
    exact h7.pow_right 2
  obtain ⟨u0, -, hu0⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco49 (by decide)
  obtain ⟨u, hu49, hu2⟩ := Nat.chineseRemainder (by decide : Nat.Coprime 49 2) u0 1
  have hu2' : u % 2 = 1 := hu2
  have hu_v0 : u * v 0 % 49 = 1 := by
    have h1 := hu49.mul_right (v 0)
    rw [Nat.ModEq] at h1
    rw [h1, Nat.mul_comm]
    exact hu0
  have hu7 : ¬ 7 ∣ u := by
    intro hd
    have h1 : 7 ∣ u * v 0 := dvd_mul_of_dvd_left hd _
    have h2 : u * v 0 % 7 = 0 := Nat.mod_eq_zero_of_dvd h1
    have h3 : (u * v 0 % 49) % 7 = u * v 0 % 7 := Nat.mod_mod_of_dvd _ (by decide)
    omega
  -- Folded residues mod 49 and mod 98
  let a : Fin 5 → ℕ := fun i =>
    let r := u * v i.castSucc % 49
    if r ≤ 24 then r else 49 - r
  let b : Fin 5 → ℕ := fun i =>
    let r := u * v i.castSucc % 98
    if r ≤ 48 then r else 98 - r
  have ha_bounds : ∀ i : Fin 5, 1 ≤ a i ∧ a i ≤ 24 ∧ a i % 7 ≠ 0 := by
    intro i
    have hnd : ¬ 7 ∣ u * v i.castSucc := fun hd =>
      ((Nat.Prime.dvd_mul (by decide)).mp hd).elim hu7 (hv_nd i)
    have hmod7 : (u * v i.castSucc % 49) % 7 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide)]
      exact fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hlt := Nat.mod_lt (u * v i.castSucc) (by decide : 0 < 49)
    dsimp only [a]; split_ifs <;> omega
  have ha0 : a 0 = 1 := by
    dsimp only [a]; rw [show (0 : Fin 5).castSucc = (0 : Fin 6) from rfl, hu_v0]; decide
  have hb_lift : ∀ i : Fin 5, (b i = a i ∨ b i = 49 - a i) ∧ b i % 2 = v i.castSucc % 2 := by
    intro i
    have hrlt := Nat.mod_lt (u * v i.castSucc) (by decide : 0 < 98)
    have h49 : (u * v i.castSucc % 98) % 49 = u * v i.castSucc % 49 :=
      Nat.mod_mod_of_dvd _ (by decide)
    have hpar : (u * v i.castSucc) % 2 = v i.castSucc % 2 := by
      rw [Nat.mul_mod, hu2', Nat.one_mul, Nat.mod_mod]
    have hpar98 : (u * v i.castSucc % 98) % 2 = v i.castSucc % 2 := by
      rw [Nat.mod_mod_of_dvd _ (by decide), hpar]
    have ha_ne0 : u * v i.castSucc % 49 ≠ 0 := by
      have := (ha_bounds i).1; dsimp only [a] at this; split_ifs at this <;> omega
    dsimp only [b, a]
    split_ifs <;> omega
  -- Fold `u * v 5` mod 98
  let b5 : ℕ :=
    let r := u * v 5 % 98
    if r ≤ 48 then r else 98 - r
  have hb5_mem : b5 ∈ ([7, 14, 21, 28, 35, 42] : List ℕ) ∧ b5 % 2 = v 5 % 2 := by
    have h7 : 7 ∣ u * v 5 := dvd_mul_of_dvd_right hv5_7 u
    have h49 : ¬ 49 ∣ u * v 5 := by
      intro hd
      have hco : Nat.Coprime 49 u :=
        (((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hu7).symm.pow_right 2).symm
      exact hv5_49 (hco.dvd_of_dvd_mul_left hd)
    have hmod7 : (u * v 5 % 98) % 7 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide)]
      exact Nat.mod_eq_zero_of_dvd h7
    have hmod49 : (u * v 5 % 98) % 49 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide)]
      exact fun h => h49 (Nat.dvd_of_mod_eq_zero h)
    have hlt := Nat.mod_lt (u * v 5) (by decide : 0 < 98)
    have hpar : (u * v 5 % 98) % 2 = v 5 % 2 := by
      rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod, hu2', Nat.one_mul, Nat.mod_mod]
    dsimp only [b5]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      split_ifs <;> omega
    · split_ifs <;> omega
  -- Sort `a`
  let σ : Fin 5 ≃ Fin 5 := Tuple.sort a
  have hmono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  have hs0 : a (σ 0) = 1 := by
    have h1 := (ha_bounds (σ 0)).1
    have h2 : a (σ 0) ≤ a (σ (σ.symm 0)) := hmono (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, ha0] at h2
    omega
  -- Instantiate `checkAll49_98_true` at `(a(σ 1), a(σ 2), a(σ 3), a(σ 4))`
  have hchk := checkAll49_98_true
  simp only [checkAll49_98, LRC5.force_eq] at hchk
  have h1 := LRC5.allGe_spec hchk (a (σ 1)) (by have := (ha_bounds (σ 1)).1; omega)
    (by have := (ha_bounds (σ 1)).2.1; omega)
  simp only [(ha_bounds (σ 1)).2.2, beq_iff_eq, ↓reduceIte] at h1
  have h2 := LRC5.allGe_spec h1 (a (σ 2)) (hmono (by decide : (1 : Fin 5) ≤ 2))
    (by have := (ha_bounds (σ 2)).2.1; omega)
  simp only [(ha_bounds (σ 2)).2.2, beq_iff_eq, ↓reduceIte] at h2
  have h3 := LRC5.allGe_spec h2 (a (σ 3)) (hmono (by decide : (2 : Fin 5) ≤ 3))
    (by have := (ha_bounds (σ 3)).2.1; omega)
  simp only [(ha_bounds (σ 3)).2.2, beq_iff_eq, ↓reduceIte] at h3
  have h4 := LRC5.allGe_spec h3 (a (σ 4)) (hmono (by decide : (3 : Fin 5) ≤ 4))
    (by have := (ha_bounds (σ 4)).2.1; omega)
  simp only [(ha_bounds (σ 4)).2.2, beq_iff_eq, ↓reduceIte, Bool.or_eq_true] at h4
  rcases h4 with h49ok | h98ok
  · -- Case 1: solved modulo 49!
    have hne : row49 (buildMask49 25 0) 1 &&& row49 (buildMask49 25 0) (a (σ 1)) &&&
        row49 (buildMask49 25 0) (a (σ 2)) &&& row49 (buildMask49 25 0) (a (σ 3)) &&&
        row49 (buildMask49 25 0) (a (σ 4)) ≠ 0 := by
      have := Nat.le_of_ble_eq_true h49ok; omega
    obtain ⟨lam, hlam⟩ := Nat.exists_testBit_of_ne_zero hne
    simp only [Nat.testBit_and, Bool.and_eq_true] at hlam
    obtain ⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, hl4⟩ := hlam
    have hlam7 : ¬ (7 : ℤ) ∣ (lam : ℤ) := by
      have := (row49_spec hl0).2
      intro hd; exact this (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hd))
    have hu7Z : ¬ (7 : ℤ) ∣ (u : ℤ) := fun hd => hu7 (Int.ofNat_dvd.mp hd)
    have hlu7 : ¬ (7 : ℤ) ∣ ((lam : ℤ) * (u : ℤ)) := by
      have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact fun h => (hp7.dvd_or_dvd h).elim hlam7 hu7Z
    have hgood_a : ∀ k : Fin 5, good49 lam (a (σ k)) = true := by
      intro k
      fin_cases k
      · simpa [hs0] using (row49_spec hl0).1
      · exact (row49_spec hl1).1
      · exact (row49_spec hl2).1
      · exact (row49_spec hl3).1
      · exact (row49_spec hl4).1
    refine exists_time_of_goodAt (m := 1) (lam := (lam : ℤ) * (u : ℤ)) fun i => ?_
    obtain ⟨idx, rfl⟩ := eIdx.surjective i
    change GoodAt 1 ((lam : ℤ) * (u : ℤ)) (v idx : ℤ)
    refine Fin.lastCases ?_ ?_ idx
    · -- `idx = 5`
      apply goodAt_of_exact_val (m := 1)
      · unfold M; rw [pow_one]; exact Int.ofNat_dvd.mpr hv5_7
      · unfold N; norm_num; exact fun hd => hv5_49 (Int.ofNat_dvd.mp hd)
      · exact hlu7
    · -- `idx = j.castSucc`
      intro j
      have hg := hgood_a (σ.symm j)
      rw [Equiv.apply_symm_apply] at hg
      rw [good49, Bool.and_eq_true] at hg
      have hlo : 7 ≤ lam * a j % 49 := Nat.le_of_ble_eq_true hg.1
      have hhi : lam * a j % 49 ≤ 42 := Nat.le_of_ble_eq_true hg.2
      have hGood_of_nat : ∀ x : ℕ, 7 ≤ x % 49 → x % 49 ≤ 42 →
          7 ≤ ((x : ℤ) % 49) ∧ ((x : ℤ) % 49) ≤ 42 := by
        intro x h1 h2
        rw [show (49 : ℤ) = ((49 : ℕ) : ℤ) from rfl, ← Int.natCast_mod]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      dsimp only [a] at hlo hhi
      by_cases hle : u * v j.castSucc % 49 ≤ 24
      · rw [if_pos hle] at hlo hhi
        have hm : lam * (u * v j.castSucc) % 49 = lam * (u * v j.castSucc % 49) % 49 := by
          simp [Nat.mul_mod]
        rw [← hm] at hlo hhi
        unfold GoodAt M N; norm_num
        have := hGood_of_nat (lam * (u * v j.castSucc)) hlo hhi
        simpa [mul_assoc] using this
      · rw [if_neg hle] at hlo hhi
        have hlt := Nat.mod_lt (u * v j.castSucc) (by decide : 0 < 49)
        have hmodneg : (-((lam : ℤ) * (u : ℤ) * (v j.castSucc : ℤ))) % 49 =
            ((lam * (49 - u * v j.castSucc % 49) % 49 : ℕ) : ℤ) := by
          rw [Int.natCast_mod, Nat.cast_mul, Nat.cast_sub hlt.le, Int.natCast_mod, Nat.cast_mul]
          change (-((lam : ℤ) * (u : ℤ) * (v j.castSucc : ℤ))) % 49 =
            ((lam : ℤ) * (49 - (u : ℤ) * (v j.castSucc : ℤ) % 49)) % 49
          have h1 : -((lam : ℤ) * (u : ℤ) * (v j.castSucc : ℤ)) =
              (lam : ℤ) * (49 - (u : ℤ) * (v j.castSucc : ℤ) % 49) +
              49 * (-(lam : ℤ) * ((u : ℤ) * (v j.castSucc : ℤ) / 49 + 1)) := by
            have hdm := Int.emod_add_mul_ediv ((u : ℤ) * (v j.castSucc : ℤ)) 49
            linear_combination (lam : ℤ) * hdm
          rw [h1, Int.add_mul_emod_self_left]
        rw [← goodAt_neg]
        unfold GoodAt M N; norm_num
        rw [hmodneg]
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · -- Case 2: solved modulo 98 using `hgcd` (not all 6 speeds are even)!
    simp only [checkLifts98, List.all_eq_true] at h98ok
    have hmem : ∀ k : Fin 5, b (σ k) ∈ [a (σ k), 49 - a (σ k)] := by
      intro k; rcases (hb_lift (σ k)).1 with h | h <;> simp [h]
    have hres := h98ok (b (σ 0)) (by rw [← hs0]; exact hmem 0)
      (b (σ 1)) (hmem 1) (b (σ 2)) (hmem 2) (b (σ 3)) (hmem 3) (b (σ 4)) (hmem 4)
      b5 hb5_mem.1
    rw [Bool.or_eq_true] at hres
    have hnot_even : allEven6 (b (σ 0)) (b (σ 1)) (b (σ 2)) (b (σ 3)) (b (σ 4)) b5 = false := by
      by_contra htr
      have hev : allEven6 (b (σ 0)) (b (σ 1)) (b (σ 2)) (b (σ 3)) (b (σ 4)) b5 = true := by
        cases h : allEven6 (b (σ 0)) (b (σ 1)) (b (σ 2)) (b (σ 3)) (b (σ 4)) b5 <;> simp_all
      simp only [allEven6, Bool.and_eq_true, beq_iff_eq] at hev
      obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩ := hev
      have hall2 : ∀ i : Fin 6, 2 ∣ w i := by
        intro i
        obtain ⟨idx, rfl⟩ := eIdx.surjective i
        change 2 ∣ v idx
        refine Fin.lastCases ?_ ?_ idx
        · change 2 ∣ v 5; exact Nat.dvd_of_mod_eq_zero (by have := hb5_mem.2; omega)
        · intro j
          have hbj := (hb_lift j).2
          have hσ : b j % 2 = 0 := by
            have := σ.apply_symm_apply j
            rw [← this]
            generalize σ.symm j = k
            fin_cases k <;> assumption
          exact Nat.dvd_of_mod_eq_zero (by omega)
      have h2gcd : 2 ∣ Finset.univ.gcd w := Finset.dvd_gcd fun i _ => hall2 i
      rw [hgcd] at h2gcd
      omega
    rw [hnot_even] at hres
    simp only [Bool.false_eq_true, false_or] at hres
    simp only [hasLam98, List.any_eq_true, List.mem_range] at hres
    obtain ⟨j, hj, hgood⟩ := hres
    simp only [Bool.and_eq_true] at hgood
    obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := hgood
    set lam := j + 1
    have hdist_fold : ∀ x : ℕ, good98 lam (if x % 98 ≤ 48 then x % 98 else 98 - x % 98) = true →
        dist ((((lam : ℝ) / 98) * (x : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
      intro x hg
      by_cases hle : x % 98 ≤ 48
      · rw [if_pos hle] at hg
        exact dist_ge_seventh_of_good98 hg
      · rw [if_neg hle] at hg
        have hlt := Nat.mod_lt x (by decide : 0 < 98)
        have hneg : good98 lam (x % 98) = true := by
          rw [good98, Bool.and_eq_true] at hg ⊢
          have h1 := Nat.le_of_ble_eq_true hg.1
          have h2 := Nat.le_of_ble_eq_true hg.2
          have hsum : (lam * (98 - x % 98) + lam * (x % 98)) % 98 = 0 := by
            have : lam * (98 - x % 98) + lam * (x % 98) = 98 * lam := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le, Nat.mul_comm]
            rw [this, Nat.mul_mod_right]
          have h1lt := Nat.mod_lt (lam * (98 - x % 98)) (by decide : 0 < 98)
          have h2lt := Nat.mod_lt (lam * (x % 98)) (by decide : 0 < 98)
          rw [Nat.add_mod] at hsum
          exact ⟨Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)⟩
        exact dist_ge_seventh_of_good98 hneg
    refine ⟨((lam : ℝ) / 98) * (u : ℝ), by positivity, fun i => ?_⟩
    obtain ⟨idx, rfl⟩ := eIdx.surjective i
    have heq : ((lam : ℝ) / 98) * (u : ℝ) * (w (eIdx idx) : ℝ) =
        ((lam : ℝ) / 98) * ((u * v idx : ℕ) : ℝ) := by
      dsimp only [v]; push_cast; ring
    rw [heq]
    refine Fin.lastCases ?_ ?_ idx
    · exact hdist_fold (u * v 5) g5
    · intro k
      have hgk : good98 lam (b k) = true := by
        rw [← σ.apply_symm_apply k]
        generalize σ.symm k = r
        fin_cases r <;> assumption
      exact hdist_fold (u * v k.castSucc) hgk

/- ### Section 2D: Barajas-Serra Section 6 (`|D_7(0)| = 5`, `m >= 2`) -/

/-- Goal for Section 6: a 7-coprime multiplier placing all 5 elements outside `{0, 6}`. -/
def Solves5 (m : ℕ) (d : Fin 5 → ℤ) : Prop :=
  ∃ lam : ℤ, ¬ (7 : ℤ) ∣ lam ∧ ∀ i : Fin 5, q m (lam * d i) ≠ 0 ∧ q m (lam * d i) ≠ 6

lemma not_seven_dvd_mul {a b : ℤ} (ha : ¬ (7 : ℤ) ∣ a) (hb : ¬ (7 : ℤ) ∣ b) :
    ¬ (7 : ℤ) ∣ a * b := by
  have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  exact fun h => (hp7.dvd_or_dvd h).elim ha hb

lemma solves5_of_unit {m : ℕ} {d : Fin 5 → ℤ} {u : ℤ} (hu : ¬ (7 : ℤ) ∣ u)
    (h : Solves5 m (fun i => u * d i)) : Solves5 m d := by
  obtain ⟨lam, hlam, hq⟩ := h
  refine ⟨lam * u, not_seven_dvd_mul hlam hu, fun i => ?_⟩
  simpa [mul_assoc] using hq i

lemma solves5_of_perm {m : ℕ} {d : Fin 5 → ℤ} (p : Fin 5 ≃ Fin 5)
    (h : Solves5 m (d ∘ p)) : Solves5 m d := by
  obtain ⟨lam, hlam, hq⟩ := h
  refine ⟨lam, hlam, fun i => ?_⟩
  simpa using hq (p.symm i)

lemma solves5_of_lam0 {m : ℕ} (hm : 1 ≤ m) {d : Fin 5 → ℤ}
    (h : ∃ k : ZMod 7, ∀ i : Fin 5,
      q m (d i) + k * (d i : ZMod 7) ≠ 0 ∧ q m (d i) + k * (d i : ZMod 7) ≠ 6) :
    Solves5 m d := by
  obtain ⟨kZ, hk⟩ := h
  refine ⟨lamLevel m 0 (kZ.val : ℤ), not_seven_dvd_lamLevel (by omega) _, fun i => ?_⟩
  rw [q_mul_lam0, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact hk i

/- #### Finite `ZMod 7` Rotation Lemmas (Lemmas 5, 6, 9 of Barajas-Serra) -/

lemma zmod7_rot_5_0_0 (s1 : ZMod 7) :
    ∃ k : ZMod 7, ∀ x : ZMod 7, (x - s1).val < 5 → x + k ≠ 0 ∧ x + k ≠ 6 := by
  revert s1; decide

lemma zmod7_rot_4_1 (s1 y r : ZMod 7) (hr : r = 2 ∨ r = 4) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 4 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y + k * r ≠ 0 ∧ y + k * r ≠ 6) := by
  revert s1 y r hr; decide

lemma zmod7_rot_3_1_1 (s1 y2 y4 : ZMod 7) (hbad : 2 * y2 - y4 ≠ 2 ∧ 2 * y2 - y4 ≠ 4) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 3 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y2 + k * 2 ≠ 0 ∧ y2 + k * 2 ≠ 6) ∧ (y4 + k * 4 ≠ 0 ∧ y4 + k * 4 ≠ 6) := by
  revert s1 y2 y4 hbad; decide

lemma zmod7_rot_2_1_1 (s1 y2 y4 : ZMod 7) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 2 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y2 + k * 2 ≠ 0 ∧ y2 + k * 2 ≠ 6) ∧ (y4 + k * 4 ≠ 0 ∧ y4 + k * 4 ≠ 6) := by
  revert s1 y2 y4; decide

lemma zmod7_rot_3_2_any (s1 y1 y2 : ZMod 7) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 3 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y1 + k * 2 ≠ 0 ∧ y1 + k * 2 ≠ 6) ∧ (y2 + k * 2 ≠ 0 ∧ y2 + k * 2 ≠ 6) := by
  revert s1 y1 y2; decide

lemma zmod7_rot_4_2_a1_3 (s1 y1 y2 : ZMod 7)
    (hy1 : 2 * s1 - y1 = 0 ∨ 2 * s1 - y1 = 1 ∨ 2 * s1 - y1 = 6) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 4 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y1 + k * 2 ≠ 0 ∧ y1 + k * 2 ≠ 6) ∧ (y2 + k * 2 ≠ 0 ∧ y2 + k * 2 ≠ 6) := by
  revert s1 y1 y2 hy1; decide

lemma zmod7_rot_5_0_1 (s1 y4 : ZMod 7) (h : 2 * y4 - s1 ≠ 4 ∧ 2 * y4 - s1 ≠ 6) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 5 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y4 + k * 4 ≠ 0 ∧ y4 + k * 4 ≠ 6) := by
  revert s1 y4 h; decide

lemma zmod7_rot_5_1_0 (s1 y2 : ZMod 7) (h : 2 * s1 - y2 ≠ 2 ∧ 2 * s1 - y2 ≠ 3) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 5 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y2 + k * 2 ≠ 0 ∧ y2 + k * 2 ≠ 6) := by
  revert s1 y2 h; decide

lemma zmod7_rot_4_0_2 (s1 s4 : ZMod 7) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 4 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (∀ x : ZMod 7, (x - s4).val < 2 → x + k * 4 ≠ 0 ∧ x + k * 4 ≠ 6) := by
  revert s1 s4; decide

lemma zmod7_rot_4_2_0 (s1 s2 : ZMod 7) (h : 2 * s1 - s2 ≠ 4) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 4 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (∀ x : ZMod 7, (x - s2).val < 2 → x + k * 2 ≠ 0 ∧ x + k * 2 ≠ 6) := by
  revert s1 s2 h; decide

lemma zmod7_rot_3_0_3 (s1 s4 : ZMod 7) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 3 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (∀ x : ZMod 7, (x - s4).val < 3 → x + k * 4 ≠ 0 ∧ x + k * 4 ≠ 6) := by
  revert s1 s4; decide

lemma zmod7_rot_2_2_1 (s1 s2 y4 : ZMod 7) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 2 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (∀ x : ZMod 7, (x - s2).val < 2 → x + k * 2 ≠ 0 ∧ x + k * 2 ≠ 6) ∧
      (y4 + k * 4 ≠ 0 ∧ y4 + k * 4 ≠ 6) := by
  have h : ∀ a b c : ZMod 7, ∃ k : ZMod 7,
      (a + k ≠ 0 ∧ a + k ≠ 6 ∧ (a + 1) + k ≠ 0 ∧ (a + 1) + k ≠ 6) ∧
      (b + k * 2 ≠ 0 ∧ b + k * 2 ≠ 6 ∧ (b + 1) + k * 2 ≠ 0 ∧ (b + 1) + k * 2 ≠ 6) ∧
      (c + k * 4 ≠ 0 ∧ c + k * 4 ≠ 6) := by decide
  have h2 : ∀ s x : ZMod 7, (x - s).val < 2 → x = s ∨ x = s + 1 := by decide
  obtain ⟨k, ⟨h1a, h1b, h1c, h1d⟩, ⟨h2a, h2b, h2c, h2d⟩, h3⟩ := h s1 s2 y4
  refine ⟨k, fun x hx => ?_, fun x hx => ?_, h3⟩
  · rcases h2 s1 x hx with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  · rcases h2 s2 x hx with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩

/- #### Lemmas 4, 7 (`lem:he`, `lem:m2`, and 4-carry lemma for `m >= 2`) -/

lemma q_two_sub_range (m : ℕ) (x y : ℤ) :
    2 * q m x - q m y = q m (2 * x - y) - 1 ∨
    2 * q m x - q m y = q m (2 * x - y) ∨
    2 * q m x - q m y = q m (2 * x - y) + 1 := by
  have h2x : q m (2 * x) = 2 * q m x + (if frac m x + frac m x < M m then 0 else 1) := by
    rw [show (2 : ℤ) * x = x + x by ring, q_add]; ring
  have hsub := q_sub m (2 * x) y
  rw [h2x] at hsub
  split_ifs at hsub
  · right; left; linear_combination -hsub
  · right; right; linear_combination -hsub
  · left; linear_combination -hsub
  · right; left; linear_combination -hsub

lemma q_two_sub_of_dvd_M {m : ℕ} {x y : ℤ} (hM : M m ∣ 2 * x - y) :
    2 * q m x - q m y = q m (2 * x - y) - (if frac m x + frac m x < M m then 0 else 1) := by
  have h2x : q m (2 * x) = 2 * q m x + (if frac m x + frac m x < M m then 0 else 1) := by
    rw [show (2 : ℤ) * x = x + x by ring, q_add]; ring
  have hy : y = 2 * x - (2 * x - y) := by ring
  have hq := (q_exact_sub m (x := 2 * x) (y := 2 * x - y) hM).1
  rw [← hy, h2x] at hq
  linear_combination -hq

lemma frac_two_sub_of_dvd_M {m : ℕ} {x y : ℤ} (hM : M m ∣ 2 * x - y) :
    frac m y = (2 * frac m x) % M m := by
  have hy : y = 2 * x - (2 * x - y) := by ring
  have hf := (q_exact_sub m (x := 2 * x) (y := 2 * x - y) hM).2
  rw [← hy] at hf
  rw [hf]
  unfold frac
  rw [Int.mul_emod, Int.mul_emod 2 (x % M m), Int.emod_emod]

/-- Lemma 7(i) (`lem:m2`): if `v7 m (2*x - y) < m` (with `1 <= v7`) and `X` fits in an arc of
length 4, some `lamLevel m h k` (`1 <= h < m`) places `2*q(lam*x) - q(lam*y)` outside `X`,
while fixing every multiple of `M m` modulo `N m`. -/
lemma lem_m2_lt {m : ℕ} {x y : ℤ} (hpos : 1 ≤ v7 m (2 * x - y)) (hlt : v7 m (2 * x - y) < m)
    (X : Finset (ZMod 7)) (hX : InArc7 X 4) :
    ∃ h : ℕ, 1 ≤ h ∧ h < m ∧ ∃ k : ℤ,
      2 * q m (lamLevel m h k * x) - q m (lamLevel m h k * y) ∉ X := by
  obtain ⟨s, hs⟩ := hX
  set h := v7 m (2 * x - y)
  obtain ⟨k, hk⟩ := exists_lamLevel_set_q hlt (rfl : v7 m (2 * x - y) = h) (s + 5)
  refine ⟨h, hpos, hlt, k, fun hmem => ?_⟩
  have hval : (2 * q m (lamLevel m h k * x) - q m (lamLevel m h k * y) - s).val < 4 := hs _ hmem
  have hring : 2 * (lamLevel m h k * x) - lamLevel m h k * y = lamLevel m h k * (2 * x - y) := by ring
  have hrange := q_two_sub_range m (lamLevel m h k * x) (lamLevel m h k * y)
  rw [hring, hk] at hrange
  rcases hrange with heq | heq | heq <;> rw [heq] at hval <;>
    (ring_nf at hval; exact absurd hval (by decide))

/-- Helper for `m >= 2`: setting `q m (lamLevel m 1 k * (7 * x)) = c` determines `frac (lam * x)`
inside `[c * M m / 7, (c + 1) * M m / 7)`. -/
lemma frac_bounds_of_q_seven_mul {m : ℕ} (hm : 1 ≤ m) {x : ℤ} :
    (qNat m (7 * x) : ℤ) * M m ≤ 7 * frac m x ∧ 7 * frac m x < ((qNat m (7 * x) : ℤ) + 1) * M m := by
  have hM := M_pos m
  have hfx0 := frac_nonneg m x
  have hfx := frac_lt m x
  have hx : x = (x / M m) * M m + frac m x := by unfold frac; linarith [Int.emod_add_mul_ediv x (M m)]
  have h7x : 7 * x = N m * (x / M m) + 7 * frac m x := by
    rw [N_eq]; linear_combination 7 * hx
  have h7mod : (7 * x) % N m = 7 * frac m x := by
    rw [h7x, Int.add_comm, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by linarith) (by rw [N_eq]; linarith)]
  have hdiv : (qNat m (7 * x) : ℤ) = (7 * frac m x) / M m := by rw [qNat_cast, h7mod]
  have hrem := Int.emod_add_mul_ediv (7 * frac m x) (M m)
  have hr0 := Int.emod_nonneg (7 * frac m x) (M_ne_zero m)
  have hrlt := Int.emod_lt_of_pos (7 * frac m x) hM
  rw [hdiv]
  exact ⟨by linarith, by linarith⟩

/-- Lemma 7(ii) (`lem:m2`, generalized to all `M m ∣ (2 * x - y)`, including `N m ∣ (2 * x - y)`). -/
lemma lem_m2_dvd {m : ℕ} (hm : 2 ≤ m) {x y : ℤ} (hx7 : ¬ (7 : ℤ) ∣ x)
    (hM : M m ∣ 2 * x - y) (c : ZMod 7) (hc : c = 0 ∨ c = 1) :
    ∃ k : ℤ,
      2 * q m (lamLevel m 1 k * x) - q m (lamLevel m 1 k * y) = q m (2 * x - y) - c := by
  have hv7x : v7 m (7 * x) = 1 := by
    have hN : ¬ N m ∣ 7 * x := by
      intro hd
      have h7m : M m ∣ x := by
        obtain ⟨t, ht⟩ := hd
        refine ⟨t, ?_⟩
        rw [N_eq] at ht
        exact mul_left_cancel₀ (by norm_num : (7 : ℤ) ≠ 0) (by linear_combination ht)
      exact hx7 (dvd_trans (dvd_pow_self (7 : ℤ) (by omega)) h7m)
    unfold v7; simp only [hN, ↓reduceIte]
    have hx0 : x.natAbs ≠ 0 := fun h0 => hx7 (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    have hx7' : x.natAbs.factorization 7 = 0 := by
      by_contra hne
      have h1 : 7 ∣ x.natAbs := by
        simpa using (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hx0).mpr (by omega : 1 ≤ _)
      exact hx7 ((pow_seven_dvd_iff_natAbs 1 x).mpr (by simpa using h1))
    rw [Int.natAbs_mul, Nat.factorization_mul (by decide) hx0, Finsupp.add_apply, hx7', add_zero]
    have h7abs : (7 : ℤ).natAbs = 7 := rfl
    rw [h7abs, Nat.Prime.factorization_self (by decide)]
  rcases hc with rfl | rfl
  · obtain ⟨k, hk⟩ := exists_lamLevel_set_q (by omega : 1 < m) hv7x 0
    refine ⟨k, ?_⟩
    have hM' : M m ∣ 2 * (lamLevel m 1 k * x) - lamLevel m 1 k * y := by
      have : 2 * (lamLevel m 1 k * x) - lamLevel m 1 k * y = lamLevel m 1 k * (2 * x - y) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hM _
    have hinv : q m (2 * (lamLevel m 1 k * x) - lamLevel m 1 k * y) = q m (2 * x - y) := by
      have h2 : (7 : ℤ) ^ 2 ∣ 2 * x - y := dvd_trans (pow_dvd_pow (7 : ℤ) hm) hM
      have heq := lamLevel_emod_of_dvd_succ (by omega : 1 < m) k h2
      have : 2 * (lamLevel m 1 k * x) - lamLevel m 1 k * y = lamLevel m 1 k * (2 * x - y) := by ring
      rw [this, ← q_emod_N, heq, q_emod_N]
    rw [q_two_sub_of_dvd_M hM', hinv]
    have hq0 : qNat m (7 * (lamLevel m 1 k * x)) = 0 := by
      have h1 : 7 * (lamLevel m 1 k * x) = lamLevel m 1 k * (7 * x) := by ring
      rw [h1, ← q_val, hk]; rfl
    have hb := frac_bounds_of_q_seven_mul (by omega : 1 ≤ m) (x := lamLevel m 1 k * x)
    rw [hq0] at hb; norm_num at hb
    have hMpos := M_pos m
    rw [if_pos (by linarith : frac m (lamLevel m 1 k * x) + frac m (lamLevel m 1 k * x) < M m)]
  · obtain ⟨k, hk⟩ := exists_lamLevel_set_q (by omega : 1 < m) hv7x 6
    refine ⟨k, ?_⟩
    have hM' : M m ∣ 2 * (lamLevel m 1 k * x) - lamLevel m 1 k * y := by
      have : 2 * (lamLevel m 1 k * x) - lamLevel m 1 k * y = lamLevel m 1 k * (2 * x - y) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hM _
    have hinv : q m (2 * (lamLevel m 1 k * x) - lamLevel m 1 k * y) = q m (2 * x - y) := by
      have h2 : (7 : ℤ) ^ 2 ∣ 2 * x - y := dvd_trans (pow_dvd_pow (7 : ℤ) hm) hM
      have heq := lamLevel_emod_of_dvd_succ (by omega : 1 < m) k h2
      have : 2 * (lamLevel m 1 k * x) - lamLevel m 1 k * y = lamLevel m 1 k * (2 * x - y) := by ring
      rw [this, ← q_emod_N, heq, q_emod_N]
    rw [q_two_sub_of_dvd_M hM', hinv]
    have hq6 : qNat m (7 * (lamLevel m 1 k * x)) = 6 := by
      have h1 : 7 * (lamLevel m 1 k * x) = lamLevel m 1 k * (7 * x) := by ring
      rw [h1, ← q_val, hk]; rfl
    have hb := frac_bounds_of_q_seven_mul (by omega : 1 ≤ m) (x := lamLevel m 1 k * x)
    rw [hq6] at hb; norm_num at hb
    have hMpos := M_pos m
    rw [if_neg (by linarith : ¬ frac m (lamLevel m 1 k * x) + frac m (lamLevel m 1 k * x) < M m)]

/-- Combined Lemma 7 (`lem:m2`): avoids `X` unless `M m ∣ (2 * x - y)` and `q(2*x-y) ∈ X ∩ (X + 1)`.
Every returned multiplier `u` has `¬ 7 ∣ u` and fixes every multiple of `M m` modulo `N m`. -/
lemma lem_m2_avoid {m : ℕ} (hm : 2 ≤ m) {x y : ℤ} (hx7 : ¬ (7 : ℤ) ∣ x)
    (h1 : 1 ≤ v7 m (2 * x - y)) (X : Finset (ZMod 7)) (hX : InArc7 X 4)
    (hnot : M m ∣ 2 * x - y → q m (2 * x - y) ∉ X ∨ q m (2 * x - y) - 1 ∉ X) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧ (∀ z : ℤ, M m ∣ z → (u * z) % N m = z % N m) ∧
      2 * q m (u * x) - q m (u * y) ∉ X := by
  by_cases hlt : v7 m (2 * x - y) < m
  · obtain ⟨h, hh1, hhm, k, hk⟩ := lem_m2_lt h1 hlt X hX
    refine ⟨lamLevel m h k, not_seven_dvd_lamLevel hhm k, fun z hz => ?_, hk⟩
    exact lamLevel_emod_of_dvd_succ hhm k (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
  · have hM : M m ∣ 2 * x - y := pow_seven_dvd_of_le_v7 (m := m) (by omega)
    rcases hnot hM with h0 | h1'
    · obtain ⟨k, hk⟩ := lem_m2_dvd hm hx7 hM 0 (Or.inl rfl)
      refine ⟨lamLevel m 1 k, not_seven_dvd_lamLevel (by omega) k, fun z hz => ?_, ?_⟩
      · exact lamLevel_emod_of_dvd_succ (by omega) k (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)
      · rw [hk, sub_zero]; exact h0
    · obtain ⟨k, hk⟩ := lem_m2_dvd hm hx7 hM 1 (Or.inr rfl)
      refine ⟨lamLevel m 1 k, not_seven_dvd_lamLevel (by omega) k, fun z hz => ?_, ?_⟩
      · exact lamLevel_emod_of_dvd_succ (by omega) k (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)
      · rw [hk]; exact h1'

/-- Four-carry lemma for `m >= 2`: when `M m ∣ (2 * x - y)` and `M m ∣ (2 * y - z)`,
all 4 carry pairs `(ε₁, ε₂) ∈ {0, 1}²` are achievable by `lamLevel m 1 k` (fixing all multiples of `M m`). -/
lemma lem_four_carries {m : ℕ} (hm : 2 ≤ m) {x y z : ℤ} (hx7 : ¬ (7 : ℤ) ∣ x)
    (hxy : M m ∣ 2 * x - y) (hyz : M m ∣ 2 * y - z)
    (e1 e2 : ZMod 7) (he1 : e1 = 0 ∨ e1 = 1) (he2 : e2 = 0 ∨ e2 = 1) :
    ∃ k : ℤ,
      2 * q m (lamLevel m 1 k * x) - q m (lamLevel m 1 k * y) = q m (2 * x - y) - e1 ∧
      2 * q m (lamLevel m 1 k * y) - q m (lamLevel m 1 k * z) = q m (2 * y - z) - e2 := by
  have hv7x : v7 m (7 * x) = 1 := by
    have hN : ¬ N m ∣ 7 * x := by
      intro hd
      have h7m : M m ∣ x := by
        obtain ⟨t, ht⟩ := hd; refine ⟨t, ?_⟩
        rw [N_eq] at ht; exact mul_left_cancel₀ (by norm_num : (7 : ℤ) ≠ 0) (by linear_combination ht)
      exact hx7 (dvd_trans (dvd_pow_self (7 : ℤ) (by omega)) h7m)
    unfold v7; simp only [hN, ↓reduceIte]
    have hx0 : x.natAbs ≠ 0 := fun h0 => hx7 (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    have hx7' : x.natAbs.factorization 7 = 0 := by
      by_contra hne
      have h1 : 7 ∣ x.natAbs := by
        simpa using (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hx0).mpr (by omega : 1 ≤ _)
      exact hx7 ((pow_seven_dvd_iff_natAbs 1 x).mpr (by simpa using h1))
    rw [Int.natAbs_mul, Nat.factorization_mul (by decide) hx0, Finsupp.add_apply, hx7', add_zero]
    have h7abs : (7 : ℤ).natAbs = 7 := rfl
    rw [h7abs, Nat.Prime.factorization_self (by decide)]
  obtain ⟨k, hk⟩ := exists_lamLevel_set_q (by omega : 1 < m) hv7x (4 * e1 + 2 * e2)
  refine ⟨k, ?_⟩
  set u := lamLevel m 1 k
  have hxy' : M m ∣ 2 * (u * x) - u * y := by
    have : 2 * (u * x) - u * y = u * (2 * x - y) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hxy _
  have hyz' : M m ∣ 2 * (u * y) - u * z := by
    have : 2 * (u * y) - u * z = u * (2 * y - z) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hyz _
  have hinv_xy : q m (2 * (u * x) - u * y) = q m (2 * x - y) := by
    have h2 : (7 : ℤ) ^ 2 ∣ 2 * x - y := dvd_trans (pow_dvd_pow (7 : ℤ) hm) hxy
    have heq := lamLevel_emod_of_dvd_succ (by omega : 1 < m) k h2
    have : 2 * (u * x) - u * y = u * (2 * x - y) := by ring
    rw [this, ← q_emod_N, heq, q_emod_N]
  have hinv_yz : q m (2 * (u * y) - u * z) = q m (2 * y - z) := by
    have h2 : (7 : ℤ) ^ 2 ∣ 2 * y - z := dvd_trans (pow_dvd_pow (7 : ℤ) hm) hyz
    have heq := lamLevel_emod_of_dvd_succ (by omega : 1 < m) k h2
    have : 2 * (u * y) - u * z = u * (2 * y - z) := by ring
    rw [this, ← q_emod_N, heq, q_emod_N]
  rw [q_two_sub_of_dvd_M hxy', hinv_xy, q_two_sub_of_dvd_M hyz', hinv_yz]
  have hfy : frac m (u * y) = (2 * frac m (u * x)) % M m := frac_two_sub_of_dvd_M hxy'
  have hq7 : q m (7 * (u * x)) = 4 * e1 + 2 * e2 := by
    have : 7 * (u * x) = u * (7 * x) := by ring
    rw [this]; exact hk
  have hb := frac_bounds_of_q_seven_mul (by omega : 1 ≤ m) (x := u * x)
  have hMpos := M_pos m
  have hfx0 := frac_nonneg m (u * x)
  have hfx := frac_lt m (u * x)
  rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
  · have hqn : qNat m (7 * (u * x)) = 0 := by rw [← q_val, hq7]; decide
    rw [hqn] at hb; norm_num at hb
    have h1 : frac m (u * x) + frac m (u * x) < M m := by linarith
    have hfy_eq : frac m (u * y) = 2 * frac m (u * x) := by
      rw [hfy, Int.emod_eq_of_lt (by linarith) (by linarith)]
    have h2 : frac m (u * y) + frac m (u * y) < M m := by linarith
    rw [if_pos h1, if_pos h2]; exact ⟨rfl, rfl⟩
  · have hqn : qNat m (7 * (u * x)) = 2 := by rw [← q_val, hq7]; decide
    rw [hqn] at hb; norm_num at hb
    have h1 : frac m (u * x) + frac m (u * x) < M m := by linarith
    have hfy_eq : frac m (u * y) = 2 * frac m (u * x) := by
      rw [hfy, Int.emod_eq_of_lt (by linarith) (by linarith)]
    have h2 : ¬ frac m (u * y) + frac m (u * y) < M m := by linarith
    rw [if_pos h1, if_neg h2]; exact ⟨rfl, rfl⟩
  · have hqn : qNat m (7 * (u * x)) = 4 := by rw [← q_val, hq7]; decide
    rw [hqn] at hb; norm_num at hb
    have h1 : ¬ frac m (u * x) + frac m (u * x) < M m := by linarith
    have hfy_eq : frac m (u * y) = 2 * frac m (u * x) - M m := by
      rw [hfy]
      have hd : 2 * frac m (u * x) = (2 * frac m (u * x) - M m) + M m * 1 := by ring
      conv_lhs => rw [hd]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    have h2 : frac m (u * y) + frac m (u * y) < M m := by linarith
    rw [if_neg h1, if_pos h2]; exact ⟨rfl, rfl⟩
  · have hqn : qNat m (7 * (u * x)) = 6 := by rw [← q_val, hq7]; decide
    rw [hqn] at hb; norm_num at hb
    have h1 : ¬ frac m (u * x) + frac m (u * x) < M m := by linarith
    have hfy_eq : frac m (u * y) = 2 * frac m (u * x) - M m := by
      rw [hfy]
      have hd : 2 * frac m (u * x) = (2 * frac m (u * x) - M m) + M m * 1 := by ring
      conv_lhs => rw [hd]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    have h2 : ¬ frac m (u * y) + frac m (u * y) < M m := by linarith
    rw [if_neg h1, if_neg h2]; exact ⟨rfl, rfl⟩

/- #### Closed Arcs, Remark 7 (`rem:length`), and Lemma 8 (`lem:b3`) -/

/-- A point `x` lies in the closed cyclic arc `[t, t + L * M m]` modulo `N m`. -/
def InClosedArc (m : ℕ) (t x : ℤ) (L : ℕ) : Prop :=
  (x - t) % N m ≤ (L : ℤ) * M m

lemma q_inArc_of_closedArc {m : ℕ} {t x : ℤ} {L : ℕ} (hL : L ≤ 6)
    (h : InClosedArc m t x L) : (q m x - q m t).val < L + 1 := by
  unfold InClosedArc at h
  have hM := M_pos m
  have hN := N_eq m
  set δ := (x - t) % N m
  have hδ0 : 0 ≤ δ := Int.emod_nonneg _ (N_ne_zero m)
  have hδlt : δ < N m := Int.emod_lt_of_pos _ (N_pos m)
  have hx_eq : x % N m = (t + δ) % N m := by
    have h1 : t + (x - t) = x := by ring
    conv_lhs => rw [← h1]
    rw [Int.add_emod, Int.add_emod t δ, Int.emod_emod]
  have hqx : q m x = q m (t + δ) := by rw [← q_emod_N, hx_eq, q_emod_N]
  rw [hqx, q_add]
  have hδ_decomp := emod_N_eq m δ
  rw [Int.emod_eq_of_lt hδ0 hδlt] at hδ_decomp
  have hqδ_le : (qNat m δ : ℤ) * M m ≤ (L : ℤ) * M m := by
    have := frac_nonneg m δ; linarith
  have hqδ_nat : qNat m δ ≤ L := by
    have : (qNat m δ : ℤ) ≤ (L : ℤ) := le_of_mul_le_mul_right hqδ_le hM
    exact_mod_cast this
  by_cases hlt : qNat m δ < L
  · split_ifs
    · have : q m t + q m δ + 0 - q m t = q m δ := by ring
      rw [this, q_val]; omega
    · have : q m t + q m δ + 1 - q m t = ((qNat m δ + 1 : ℕ) : ZMod 7) := by
        unfold q; push_cast; ring
      rw [this, ZMod.val_natCast_of_lt (by omega)]; omega
  · have heq : qNat m δ = L := by omega
    have hfr0 : frac m δ = 0 := by
      have hf0 := frac_nonneg m δ
      rw [heq] at hδ_decomp
      linarith
    have hltM : frac m t + frac m δ < M m := by rw [hfr0, add_zero]; exact frac_lt m t
    rw [if_pos hltM]
    have : q m t + q m δ + 0 - q m t = q m δ := by ring
    rw [this, q_val, heq]; omega

lemma closedArc_mul_nat {m : ℕ} {t x : ℤ} {L k : ℕ} (hkL : k * L ≤ 6)
    (h : InClosedArc m t x L) : InClosedArc m ((k : ℤ) * t) ((k : ℤ) * x) (k * L) := by
  unfold InClosedArc at h ⊢
  have hM := M_pos m
  have hN := N_eq m
  set δ := (x - t) % N m
  have hδ0 : 0 ≤ δ := Int.emod_nonneg _ (N_ne_zero m)
  have hkx : ((k : ℤ) * x - (k : ℤ) * t) % N m = ((k : ℤ) * δ) % N m := by
    rw [← mul_sub, Int.mul_emod, Int.mul_emod (k : ℤ) δ, Int.emod_emod]
  rw [hkx]
  have hkδ0 : 0 ≤ (k : ℤ) * δ := by positivity
  have hkδ_le : (k : ℤ) * δ ≤ ((k * L : ℕ) : ℤ) * M m := by
    push_cast
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    nlinarith
  have hkδ_lt : (k : ℤ) * δ < N m := by
    have hkL' : ((k * L : ℕ) : ℤ) ≤ 6 := by exact_mod_cast hkL
    rw [hN]; nlinarith
  rw [Int.emod_eq_of_lt hkδ0 hkδ_lt]
  exact hkδ_le

lemma closedArc_of_q_in_06 {m : ℕ} {x y : ℤ}
    (h : q m (x - y) = 0 ∨ q m (x - y) = 6) :
    InClosedArc m y x 1 ∨ InClosedArc m x y 1 := by
  have hM := M_pos m
  have hN := N_eq m
  have hmod := emod_N_eq m (x - y)
  have hfr0 := frac_nonneg m (x - y)
  have hfr := frac_lt m (x - y)
  rcases h with h0 | h6
  · left
    have hqn : qNat m (x - y) = 0 := by rw [← q_val, h0]; rfl
    rw [hqn] at hmod; norm_num at hmod
    unfold InClosedArc; simp only [Nat.cast_one, one_mul]; linarith
  · right
    have hqn : qNat m (x - y) = 6 := by rw [← q_val, h6]; rfl
    rw [hqn] at hmod; norm_num at hmod
    have hpos : 0 < (x - y) % N m := by linarith
    have hlt : (x - y) % N m < N m := Int.emod_lt_of_pos _ (N_pos m)
    have hneg : (y - x) % N m = N m - (x - y) % N m := by
      have hyx : y - x = -(x - y) := by ring
      rw [hyx]
      have hd : -(x - y) = (N m - (x - y) % N m) + N m * (-((x - y) / N m) - 1) := by
        linarith [Int.emod_add_mul_ediv (x - y) (N m)]
      rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    unfold InClosedArc; rw [hneg]; simp only [Nat.cast_one, one_mul]; linarith

lemma closedArc_of_three_pairs {m : ℕ} {b0 b1 b2 : ℤ} {L : ℕ} (h3L : 3 * L ≤ 6)
    (h01 : InClosedArc m b0 b1 L ∨ InClosedArc m b1 b0 L)
    (h02 : InClosedArc m b0 b2 L ∨ InClosedArc m b2 b0 L)
    (h12 : InClosedArc m b1 b2 L ∨ InClosedArc m b2 b1 L) :
    ∃ t : ℤ, (t = b0 ∨ t = b1 ∨ t = b2) ∧
      InClosedArc m t b0 L ∧ InClosedArc m t b1 L ∧ InClosedArc m t b2 L := by
  -- Map `b0, b1, b2` to `x0, x1, x2 ∈ [0, N m)` and check the 3 circular gaps!
  have hM := M_pos m
  have hN := N_eq m
  have hNpos := N_pos m
  have hdist : ∀ a b : ℤ, InClosedArc m a b L ∨ InClosedArc m b a L →
      let da := a % N m; let db := b % N m
      |da - db| ≤ (L : ℤ) * M m ∨ N m - |da - db| ≤ (L : ℤ) * M m := by
    intro a b hab
    dsimp only
    have ha0 := Int.emod_nonneg a (N_ne_zero m)
    have haN := Int.emod_lt_of_pos a hNpos
    have hb0 := Int.emod_nonneg b (N_ne_zero m)
    have hbN := Int.emod_lt_of_pos b hNpos
    have hdiff_mod : ∀ u v : ℤ, (u - v) % N m = (u % N m - v % N m) % N m := by
      intro u v; exact Int.sub_emod u v (N m)
    rcases hab with h | h
    · unfold InClosedArc at h
      rw [hdiff_mod] at h
      by_cases hle : a % N m ≤ b % N m
      · rw [Int.emod_eq_of_lt (by linarith) (by linarith)] at h
        left; rw [abs_of_nonpos (by linarith)]; linarith
      · have hd : b % N m - a % N m = (b % N m - a % N m + N m) + N m * (-1) := by ring
        rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)] at h
        right; rw [abs_of_pos (by linarith)]; linarith
    · unfold InClosedArc at h
      rw [hdiff_mod] at h
      by_cases hle : b % N m ≤ a % N m
      · rw [Int.emod_eq_of_lt (by linarith) (by linarith)] at h
        left; rw [abs_of_nonneg (by linarith)]; linarith
      · have hd : a % N m - b % N m = (a % N m - b % N m + N m) + N m * (-1) := by ring
        rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)] at h
        right; rw [abs_of_neg (by linarith)]; linarith
  -- Helper: if 3 sorted values `u ≤ v ≤ w` in `[0, N m)` have pairwise circular distance `≤ L * M m`
  -- with `3 * L ≤ 6`, then one of the 3 gaps is `≥ N m - L * M m`, so one of `{u, v, w}` starts an arc of length `≤ L * M m`!
  have hsorted : ∀ u v w : ℤ,
      u % N m ≤ v % N m → v % N m ≤ w % N m →
      (InClosedArc m u v L ∨ InClosedArc m v u L) →
      (InClosedArc m u w L ∨ InClosedArc m w u L) →
      (InClosedArc m v w L ∨ InClosedArc m w v L) →
      ∃ t : ℤ, (t = u ∨ t = v ∨ t = w) ∧
        InClosedArc m t u L ∧ InClosedArc m t v L ∧ InClosedArc m t w L := by
    intro u v w huv hvw d_uv d_uw d_vw
    have hu0 := Int.emod_nonneg u (N_ne_zero m)
    have huN := Int.emod_lt_of_pos u hNpos
    have hv0 := Int.emod_nonneg v (N_ne_zero m)
    have hvN := Int.emod_lt_of_pos v hNpos
    have hw0 := Int.emod_nonneg w (N_ne_zero m)
    have hwN := Int.emod_lt_of_pos w hNpos
    have huv' := hdist u v d_uv; dsimp only at huv'
    have huw' := hdist u w d_uw; dsimp only at huw'
    have hvw' := hdist v w d_vw; dsimp only at hvw'
    rw [abs_of_nonpos (by linarith)] at huv' huw' hvw'
    have h3L' : 3 * ((L : ℤ) * M m) < N m := by
      have : (3 * L : ℤ) ≤ 6 := by exact_mod_cast h3L
      rw [hN]; nlinarith
    have hmod_le : ∀ a b : ℤ, a % N m ≤ b % N m → (b - a) % N m = b % N m - a % N m := by
      intro a b hab
      have ha0 := Int.emod_nonneg a (N_ne_zero m)
      have hbN := Int.emod_lt_of_pos b hNpos
      rw [Int.sub_emod, Int.emod_eq_of_lt (by linarith) (by linarith)]
    have hmod_gt : ∀ a b : ℤ, b % N m < a % N m → (b - a) % N m = N m + b % N m - a % N m := by
      intro a b hab
      have haN := Int.emod_lt_of_pos a hNpos
      have hb0 := Int.emod_nonneg b (N_ne_zero m)
      rw [Int.sub_emod]
      have hd : b % N m - a % N m = (N m + b % N m - a % N m) + N m * (-1) := by ring
      rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    by_cases h1 : w % N m - u % N m ≤ (L : ℤ) * M m
    · refine ⟨u, Or.inl rfl, ?_, ?_, ?_⟩
      · unfold InClosedArc; simp; positivity
      · unfold InClosedArc; rw [hmod_le u v huv]; linarith
      · unfold InClosedArc; rw [hmod_le u w (huv.trans hvw)]; linarith
    by_cases h2 : N m - (v % N m - u % N m) ≤ (L : ℤ) * M m
    · refine ⟨v, Or.inr (Or.inl rfl), ?_, ?_, ?_⟩
      · unfold InClosedArc
        by_cases hlt : u % N m < v % N m
        · rw [hmod_gt v u hlt]; linarith
        · rw [hmod_le v u (by linarith)]; linarith
      · unfold InClosedArc; simp; positivity
      · unfold InClosedArc; rw [hmod_le v w hvw]; linarith
    by_cases h3 : N m - (w % N m - v % N m) ≤ (L : ℤ) * M m
    · refine ⟨w, Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
      · unfold InClosedArc
        by_cases hlt : u % N m < w % N m
        · rw [hmod_gt w u hlt]; linarith
        · rw [hmod_le w u (by linarith)]; linarith
      · unfold InClosedArc
        by_cases hlt : v % N m < w % N m
        · rw [hmod_gt w v hlt]; linarith
        · rw [hmod_le w v (by linarith)]; linarith
      · unfold InClosedArc; simp; positivity
    -- Otherwise all three gaps `(v - u), (w - v), (N - (w - u))` are `≤ L * M m`, contradiction!
    exfalso
    have g1 : v % N m - u % N m ≤ (L : ℤ) * M m := by rcases huv' with h | h <;> linarith
    have g2 : w % N m - v % N m ≤ (L : ℤ) * M m := by rcases hvw' with h | h <;> linarith
    have g3 : N m - (w % N m - u % N m) ≤ (L : ℤ) * M m := by rcases huw' with h | h <;> linarith
    linarith
  -- Sort `b0, b1, b2` by `% N m`
  rcases le_total (b0 % N m) (b1 % N m) with h01' | h10'
  · rcases le_total (b1 % N m) (b2 % N m) with h12' | h21'
    · exact hsorted b0 b1 b2 h01' h12' h01 h02 h12
    · rcases le_total (b0 % N m) (b2 % N m) with h02' | h20'
      · obtain ⟨t, htm, ht0, ht2, ht1⟩ := hsorted b0 b2 b1 h02' h21' h02 h01 h12.symm
        exact ⟨t, by tauto, ht0, ht1, ht2⟩
      · obtain ⟨t, htm, ht2, ht0, ht1⟩ := hsorted b2 b0 b1 h20' h01' h02.symm h12.symm h01
        exact ⟨t, by tauto, ht0, ht1, ht2⟩
  · rcases le_total (b0 % N m) (b2 % N m) with h02' | h20'
    · obtain ⟨t, htm, ht1, ht0, ht2⟩ := hsorted b1 b0 b2 h10' h02' h01.symm h12 h02
      exact ⟨t, by tauto, ht0, ht1, ht2⟩
    · rcases le_total (b1 % N m) (b2 % N m) with h12' | h21'
      · obtain ⟨t, htm, ht1, ht2, ht0⟩ := hsorted b1 b2 b0 h12' h20' h12 h01.symm h02.symm
        exact ⟨t, by tauto, ht0, ht1, ht2⟩
      · obtain ⟨t, htm, ht2, ht1, ht0⟩ := hsorted b2 b1 b0 h21' h10' h12.symm h02.symm h01.symm
        exact ⟨t, by tauto, ht0, ht1, ht2⟩

lemma closedArc_of_q_in_0156 {m : ℕ} {x y : ℤ}
    (h : q m (x - y) = 0 ∨ q m (x - y) = 1 ∨ q m (x - y) = 5 ∨ q m (x - y) = 6) :
    InClosedArc m y x 2 ∨ InClosedArc m x y 2 := by
  have hM := M_pos m
  have hN := N_eq m
  have hmod := emod_N_eq m (x - y)
  have hfr0 := frac_nonneg m (x - y)
  have hfr := frac_lt m (x - y)
  rcases h with h0 | h1 | h5 | h6
  · left; have hqn : qNat m (x - y) = 0 := by rw [← q_val, h0]; rfl
    rw [hqn] at hmod; norm_num at hmod; unfold InClosedArc; simp only [Nat.cast_ofNat]; linarith
  · left; have hqn : qNat m (x - y) = 1 := by rw [← q_val, h1]; rfl
    rw [hqn] at hmod; norm_num at hmod; unfold InClosedArc; simp only [Nat.cast_ofNat]; linarith
  · right; have hqn : qNat m (x - y) = 5 := by rw [← q_val, h5]; rfl
    rw [hqn] at hmod; norm_num at hmod
    have hpos : 0 < (x - y) % N m := by linarith
    have hlt : (x - y) % N m < N m := Int.emod_lt_of_pos _ (N_pos m)
    have hneg : (y - x) % N m = N m - (x - y) % N m := by
      have hyx : y - x = -(x - y) := by ring
      rw [hyx]
      have hd : -(x - y) = (N m - (x - y) % N m) + N m * (-((x - y) / N m) - 1) := by
        linarith [Int.emod_add_mul_ediv (x - y) (N m)]
      rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    unfold InClosedArc; rw [hneg]; simp only [Nat.cast_ofNat]; linarith
  · right; have hqn : qNat m (x - y) = 6 := by rw [← q_val, h6]; rfl
    rw [hqn] at hmod; norm_num at hmod
    have hpos : 0 < (x - y) % N m := by linarith
    have hlt : (x - y) % N m < N m := Int.emod_lt_of_pos _ (N_pos m)
    have hneg : (y - x) % N m = N m - (x - y) % N m := by
      have hyx : y - x = -(x - y) := by ring
      rw [hyx]
      have hd : -(x - y) = (N m - (x - y) % N m) + N m * (-((x - y) / N m) - 1) := by
        linarith [Int.emod_add_mul_ediv (x - y) (N m)]
      rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    unfold InClosedArc; rw [hneg]; simp only [Nat.cast_ofNat]; linarith

/-- Lemma 8(i) (`lem:b3`): if `v7(b0 - b2) > v7(b1 - b2)` (with `v7(b0 - b2) <= m`),
some 7-coprime multiplier puts `{b0, b1, b2}` in a closed arc of length `M m`. -/
lemma lem_b3_diff_val {m : ℕ} {b0 b1 b2 : ℤ}
    (hx_le : v7 m (b0 - b2) ≤ m) (hgt : v7 m (b1 - b2) < v7 m (b0 - b2)) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧
      ∃ t : ℤ, (t = u * b0 ∨ t = u * b1 ∨ t = u * b2) ∧
        InClosedArc m t (u * b0) 1 ∧ InClosedArc m t (u * b1) 1 ∧ InClosedArc m t (u * b2) 1 := by
  set x := b0 - b2
  set y := b1 - b2
  have hy_lt : v7 m y < m := by omega
  -- Step 1: set `x` to have `q(u1 * x) = 0` (if `v7 x < m`) or `(u1 * x) % N m = M m` (if `v7 x = m`)
  have hstep1 : ∃ u1 : ℤ, ¬ (7 : ℤ) ∣ u1 ∧ InClosedArc m (u1 * b2) (u1 * b0) 1 := by
    by_cases hxm : v7 m x < m
    · obtain ⟨k1, hk1⟩ := exists_lamLevel_set_q hxm rfl 0
      refine ⟨lamLevel m (v7 m x) k1, not_seven_dvd_lamLevel hxm k1, ?_⟩
      have hmul : lamLevel m (v7 m x) k1 * b0 - lamLevel m (v7 m x) k1 * b2 =
          lamLevel m (v7 m x) k1 * x := by ring
      unfold InClosedArc; rw [hmul]
      have hqn : qNat m (lamLevel m (v7 m x) k1 * x) = 0 := by rw [← q_val, hk1]; rfl
      have hmod := emod_N_eq m (lamLevel m (v7 m x) k1 * x)
      rw [hqn] at hmod; norm_num at hmod
      have hfr := frac_lt m (lamLevel m (v7 m x) k1 * x)
      simp only [Nat.cast_one, one_mul]; linarith
    · have hxeq : v7 m x = m := by omega
      obtain ⟨u1, hu1, hqu1⟩ := exists_unit_set_q_exact hxeq (by decide : (1 : ZMod 7) ≠ 0)
      refine ⟨u1, hu1, ?_⟩
      have hmul : u1 * b0 - u1 * b2 = u1 * x := by ring
      unfold InClosedArc; rw [hmul]
      have hM : M m ∣ u1 * x := dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u1
      have hfr0 : frac m (u1 * x) = 0 := (frac_eq_zero_iff m _).mpr hM
      have hqn : qNat m (u1 * x) = 1 := by rw [← q_val, hqu1]; rfl
      have hmod := emod_N_eq m (u1 * x)
      rw [hqn, hfr0] at hmod; norm_num at hmod
      simp only [Nat.cast_one, one_mul]; linarith
  obtain ⟨u1, hu1, hx_arc⟩ := hstep1
  -- Step 2: apply `lamLevel m (v7 y) k2` to set `q(u2 * u1 * y) = 0` while fixing `u1 * x` mod `N m`!
  have hvy' : v7 m (u1 * y) = v7 m y := v7_mul_unit hu1
  obtain ⟨k2, hk2⟩ := exists_lamLevel_set_q hy_lt hvy' 0
  set u2 := lamLevel m (v7 m y) k2
  have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel hy_lt k2
  have hx_fixed : (u2 * (u1 * b0) - u2 * (u1 * b2)) % N m = (u1 * b0 - u1 * b2) % N m := by
    have hmul : u2 * (u1 * b0) - u2 * (u1 * b2) = u2 * (u1 * x) := by ring
    have hmul' : u1 * b0 - u1 * b2 = u1 * x := by ring
    rw [hmul, hmul']
    have hdvd : (7 : ℤ) ^ (v7 m y + 1) ∣ u1 * x :=
      dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u1
    exact lamLevel_emod_of_dvd_succ hy_lt k2 hdvd
  refine ⟨u2 * u1, not_seven_dvd_mul hu2 hu1, u2 * u1 * b2, Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
  · unfold InClosedArc
    have h1 : u2 * u1 * b0 - u2 * u1 * b2 = u2 * (u1 * b0) - u2 * (u1 * b2) := by ring
    rw [h1, hx_fixed]; exact hx_arc
  · unfold InClosedArc
    have h1 : u2 * u1 * b1 - u2 * u1 * b2 = u2 * (u1 * y) := by ring
    rw [h1]
    have hqn : qNat m (u2 * (u1 * y)) = 0 := by rw [← q_val, hk2]; rfl
    have hmod := emod_N_eq m (u2 * (u1 * y))
    rw [hqn] at hmod; norm_num at hmod
    have hfr := frac_lt m (u2 * (u1 * y))
    simp only [Nat.cast_one, one_mul]; linarith
  · unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [M_pos m]

/-- Lemma 8(ii) (`j = 2`): if `v7(x) = v7(y) = h < m` and `r7(y) = 2 * r7(x)` (for ANY two
integers `x, y`), some 7-coprime multiplier puts BOTH `q(u * x)` and `q(u * y)` in `{0, 6}`
(and if `x = b0 - b2, y = b1 - b2`, `{b0, b1, b2}` in a closed arc of length `M m`). -/
lemma lem_b3_ratio2_pair {m h : ℕ} (hh : h < m) {x y : ℤ}
    (hx : v7 m x = h) (hy : v7 m y = h) (hr : r7 m y = 2 * r7 m x) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧
      (q m (u * x) = 0 ∨ q m (u * x) = 6) ∧ (q m (u * y) = 0 ∨ q m (u * y) = 6) ∧
      (q m (u * (y - x)) = 0 ∨ q m (u * (y - x)) = 6) := by
  set e := 2 * x - y
  have he_gt : h < v7 m e := by
    have hpowx : (7 : ℤ) ^ h ∣ x := pow_seven_dvd_of_le_v7 (m := m) (by omega)
    have hpowy : (7 : ℤ) ^ h ∣ y := pow_seven_dvd_of_le_v7 (m := m) (by omega)
    have h7div : (7 : ℤ) ∣ 2 * (x / (7 : ℤ) ^ h) - y / (7 : ℤ) ^ h := by
      have hcast : ((2 * (x / (7 : ℤ) ^ h) - y / (7 : ℤ) ^ h : ℤ) : ZMod 7) = 0 := by
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        have hrx : ((x / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m x := by unfold r7; rw [hx]
        have hry : ((y / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m y := by unfold r7; rw [hy]
        rw [hrx, hry, hr]; ring
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hcast
    obtain ⟨t, ht⟩ := h7div
    have hpowe : (7 : ℤ) ^ (h + 1) ∣ e := by
      refine ⟨t, ?_⟩
      have hxe := (Int.mul_ediv_cancel' hpowx).symm
      have hye := (Int.mul_ediv_cancel' hpowy).symm
      rw [pow_succ, mul_assoc, ← ht]
      linear_combination 2 * hxe - hye
    by_contra hle
    exact not_pow_seven_dvd_of_v7_lt (by omega : v7 m e ≤ m) (by omega : v7 m e < h + 1) hpowe
  -- Step 1: set `e` to have `q(u1 * e) = 0` (if `v7 e < m`), `q(u1 * e) = 1` with `M m ∣ u1 * e` (if `v7 e = m`), or `N m ∣ e` (if `v7 e > m`).
  -- In ALL three cases, `2 * q(u1 * x) - q(u1 * y) ∈ {0, 1, 6}`!
  have hstep1 : ∃ u1 : ℤ, ¬ (7 : ℤ) ∣ u1 ∧
      (2 * q m (u1 * x) - q m (u1 * y) = 0 ∨
       (2 * q m (u1 * x) - q m (u1 * y) = 1 ∧ frac m (u1 * x) ≤ frac m (u1 * y)) ∨
       2 * q m (u1 * x) - q m (u1 * y) = 6) := by
    by_cases hem : v7 m e < m
    · obtain ⟨k1, hk1⟩ := exists_lamLevel_set_q hem rfl 0
      set u1 := lamLevel m (v7 m e) k1
      refine ⟨u1, not_seven_dvd_lamLevel hem k1, ?_⟩
      have hqe0 : q m (2 * (u1 * x) - u1 * y) = 0 := by
        rw [show 2 * (u1 * x) - u1 * y = u1 * e by ring]; exact hk1
      have h2x := q_add m (u1 * x) (u1 * x)
      rw [show u1 * x + u1 * x = 2 * (u1 * x) by ring] at h2x
      have hsub := q_sub m (2 * (u1 * x)) (u1 * y)
      rw [hqe0, h2x] at hsub
      have hfx0 : 0 ≤ frac m (u1 * x) := frac_nonneg m (u1 * x)
      by_cases hc1 : frac m (u1 * x) + frac m (u1 * x) < M m
      · by_cases hc2 : frac m (u1 * y) ≤ frac m (2 * (u1 * x))
        · rw [if_pos hc1, if_pos hc2] at hsub
          left; linear_combination -hsub
        · rw [if_pos hc1, if_neg hc2] at hsub
          right; left
          refine ⟨by linear_combination -hsub, ?_⟩
          have hf2x : frac m (2 * (u1 * x)) = 2 * frac m (u1 * x) := by
            unfold frac at hc1 hfx0 ⊢
            rw [show 2 * (u1 * x) = u1 * x + u1 * x by ring, Int.add_emod]
            rw [Int.emod_eq_of_lt (by omega) (by omega)]
            omega
          omega
      · by_cases hc2 : frac m (u1 * y) ≤ frac m (2 * (u1 * x))
        · rw [if_neg hc1, if_pos hc2] at hsub
          right; right
          have h6 : 2 * q m (u1 * x) - q m (u1 * y) = -1 := by linear_combination -hsub
          rw [h6]; decide
        · rw [if_neg hc1, if_neg hc2] at hsub
          left; linear_combination -hsub
    · by_cases heeq : v7 m e = m
      · obtain ⟨u1, hu1, hqu1⟩ := exists_unit_set_q_exact heeq (by decide : (1 : ZMod 7) ≠ 0)
        refine ⟨u1, hu1, ?_⟩
        have hM : M m ∣ 2 * (u1 * x) - u1 * y := by
          have : 2 * (u1 * x) - u1 * y = u1 * e := by ring
          rw [this]; exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u1
        have h2 := q_two_sub_of_dvd_M hM
        rw [show 2 * (u1 * x) - u1 * y = u1 * e by ring, hqu1] at h2
        have hfb := frac_two_sub_of_dvd_M hM
        have hfx0 : 0 ≤ frac m (u1 * x) := frac_nonneg m (u1 * x)
        by_cases hlt : frac m (u1 * x) + frac m (u1 * x) < M m
        · rw [if_pos hlt] at h2
          right; left
          refine ⟨by linear_combination h2, ?_⟩
          rw [hfb, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        · rw [if_neg hlt] at h2
          left; linear_combination h2
      · -- `v7 m e = m + 1`, so `N m ∣ e`, hence `M m ∣ e` and `q m e = 0`!
        refine ⟨1, by decide, ?_⟩
        simp only [one_mul]
        have hM : M m ∣ 2 * x - y := pow_seven_dvd_of_le_v7 (m := m) (x := e) (by omega)
        have hN : N m ∣ 2 * x - y := by
          by_contra h
          have : v7 m e ≤ m := (v7_le_m_iff m e).mpr h
          omega
        have hqe : q m (2 * x - y) = 0 := by
          unfold q qNat
          rw [Int.emod_eq_zero_of_dvd hN]; simp
        have h2 := q_two_sub_of_dvd_M hM
        rw [hqe] at h2
        split_ifs at h2
        · left; linear_combination h2
        · right; right
          have h6 : 2 * q m x - q m y = -1 := by linear_combination h2
          rw [h6]; decide
  obtain ⟨u1, hu1, h2xy⟩ := hstep1
  have hvx1 : v7 m (u1 * x) = h := by rw [v7_mul_unit hu1, hx]
  have hvy1 : v7 m (u1 * y) = h := by rw [v7_mul_unit hu1, hy]
  have hrx1 : r7 m (u1 * y) = 2 * r7 m (u1 * x) := by
    rw [r7_mul_unit hu1, r7_mul_unit hu1, hr]; ring
  have hpx1 : (7 : ℤ) ^ h ∣ u1 * x := pow_seven_dvd_of_le_v7 (m := m) (by omega)
  have hpy1 : (7 : ℤ) ^ h ∣ u1 * y := pow_seven_dvd_of_le_v7 (m := m) (by omega)
  have hinv : ∀ k2 : ℤ,
      2 * q m (lamLevel m h k2 * (u1 * x)) - q m (lamLevel m h k2 * (u1 * y)) =
        2 * q m (u1 * x) - q m (u1 * y) := by
    intro k2
    rw [(lamLevel_mul_of_dvd hh k2 hpx1).1, (lamLevel_mul_of_dvd hh k2 hpy1).1]
    have hrx' : (((u1 * x) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (u1 * x) := by unfold r7; rw [hvx1]
    have hry' : (((u1 * y) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (u1 * y) := by unfold r7; rw [hvy1]
    rw [hrx', hry', hrx1]; ring
  let target : ZMod 7 := if 2 * q m (u1 * x) - q m (u1 * y) = 6 then 6 else 0
  obtain ⟨k2, hk2⟩ := exists_lamLevel_set_q hh hvx1 target
  set u2 := lamLevel m h k2
  have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel hh k2
  have hqx2 : q m (u2 * (u1 * x)) = target := hk2
  have hqy2 : q m (u2 * (u1 * y)) = 0 ∨ q m (u2 * (u1 * y)) = 6 := by
    have hi := hinv k2
    rw [hqx2] at hi
    rcases h2xy with h0 | ⟨h1, _⟩ | h6
    · have ht : target = 0 := by simp only [target, h0]; decide
      rw [h0, ht] at hi; left; linear_combination -hi
    · have ht : target = 0 := by simp only [target, h1]; decide
      rw [h1, ht] at hi; right
      have : q m (u2 * (u1 * y)) = -1 := by linear_combination -hi
      rw [this]; decide
    · have ht : target = 6 := by simp only [target, h6]; decide
      rw [h6, ht] at hi; right
      have : q m (u2 * (u1 * y)) = 2 * 6 - 6 := by linear_combination -hi
      rw [this]; decide
  have hqyx : q m (u2 * (u1 * y) - u2 * (u1 * x)) = 0 ∨
      q m (u2 * (u1 * y) - u2 * (u1 * x)) = 6 := by
    have hsub := q_sub m (u2 * (u1 * y)) (u2 * (u1 * x))
    rcases h2xy with h0 | ⟨h1, hfle1⟩ | h6
    · have ht : target = 0 := by simp only [target, h0]; decide
      have hy0 : q m (u2 * (u1 * y)) = 0 := by
        have hi := hinv k2; rw [hqx2, ht, h0] at hi; linear_combination -hi
      rw [hqx2, ht, hy0] at hsub; split_ifs at hsub
      · left; rw [hsub]; decide
      · right; rw [hsub]; decide
    · have ht : target = 0 := by simp only [target, h1]; decide
      have hy6 : q m (u2 * (u1 * y)) = 6 := by
        have hi := hinv k2; rw [hqx2, ht, h1] at hi
        have : q m (u2 * (u1 * y)) = -1 := by linear_combination -hi
        rw [this]; decide
      have hfle : frac m (u2 * (u1 * x)) ≤ frac m (u2 * (u1 * y)) := by
        rw [(lamLevel_mul_of_dvd hh k2 hpx1).2, (lamLevel_mul_of_dvd hh k2 hpy1).2]
        exact hfle1
      rw [hqx2, ht, hy6, if_pos hfle] at hsub
      right; rw [hsub]; decide
    · have ht : target = 6 := by simp only [target, h6]; decide
      have hy6 : q m (u2 * (u1 * y)) = 6 := by
        have hi := hinv k2; rw [hqx2, ht, h6] at hi
        have : q m (u2 * (u1 * y)) = 2 * 6 - 6 := by linear_combination -hi
        rw [this]; decide
      rw [hqx2, ht, hy6] at hsub; split_ifs at hsub
      · left; rw [hsub]; decide
      · right; rw [hsub]; decide
  refine ⟨u2 * u1, not_seven_dvd_mul hu2 hu1, ?_, ?_, ?_⟩
  · rw [mul_assoc, hqx2]; dsimp only [target]; split_ifs <;> simp
  · rw [mul_assoc]; exact hqy2
  · have : u2 * u1 * (y - x) = u2 * (u1 * y) - u2 * (u1 * x) := by ring
    rw [this]; exact hqyx

/-- Wrapper of `lem_b3_ratio2_pair` giving a closed arc of length `M m` for `{b0, b1, b2}`. -/
lemma lem_b3_ratio2 {m h : ℕ} (hh : h < m) {b0 b1 b2 : ℤ}
    (hx : v7 m (b0 - b2) = h) (hy : v7 m (b1 - b2) = h)
    (hr : r7 m (b1 - b2) = 2 * r7 m (b0 - b2)) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧
      ∃ t : ℤ, (t = u * b0 ∨ t = u * b1 ∨ t = u * b2) ∧
        InClosedArc m t (u * b0) 1 ∧ InClosedArc m t (u * b1) 1 ∧ InClosedArc m t (u * b2) 1 := by
  obtain ⟨u, hu, hqx, hqy, hqyx⟩ := lem_b3_ratio2_pair hh hx hy hr
  have h02 : q m (u * b0 - u * b2) = 0 ∨ q m (u * b0 - u * b2) = 6 := by
    rwa [show u * b0 - u * b2 = u * (b0 - b2) by ring]
  have h12 : q m (u * b1 - u * b2) = 0 ∨ q m (u * b1 - u * b2) = 6 := by
    rwa [show u * b1 - u * b2 = u * (b1 - b2) by ring]
  have h10 : q m (u * b1 - u * b0) = 0 ∨ q m (u * b1 - u * b0) = 6 := by
    rwa [show u * b1 - u * b0 = u * ((b1 - b2) - (b0 - b2)) by ring]
  obtain ⟨t, htm, ht0, ht1, ht2⟩ := closedArc_of_three_pairs (L := 1) (by decide)
    (closedArc_of_q_in_06 h10) (closedArc_of_q_in_06 h02).symm (closedArc_of_q_in_06 h12).symm
  exact ⟨u, hu, t, htm, ht0, ht1, ht2⟩

/-- Lemma 8(ii) (`j = 3`) using ONLY `lamLevel m h k` (preserving all multiples of `7^(h+1)`!). -/
lemma lem_b3_ratio3 {m h : ℕ} (hh : h < m) {b0 b1 b2 : ℤ}
    (hx : v7 m (b0 - b2) = h) (hy : v7 m (b1 - b2) = h)
    (hr : r7 m (b1 - b2) = 3 * r7 m (b0 - b2)) :
    ∃ k : ℤ,
      (q m (lamLevel m h k * (b1 - b2)) = 0 ∨
       q m (lamLevel m h k * (b1 - b2)) = 5 ∨
       q m (lamLevel m h k * (b1 - b2)) = 6) ∧
      ∃ t : ℤ, InClosedArc m t (lamLevel m h k * b0) 2 ∧
        InClosedArc m t (lamLevel m h k * b1) 2 ∧
        InClosedArc m t (lamLevel m h k * b2) 2 := by
  set x := b0 - b2
  set y := b1 - b2
  have hpx : (7 : ℤ) ^ h ∣ x := pow_seven_dvd_of_le_v7 (m := m) (by omega)
  have hpy : (7 : ℤ) ^ h ∣ y := pow_seven_dvd_of_le_v7 (m := m) (by omega)
  have hchoice : ∀ u0 δ : ZMod 7, (δ = 0 ∨ δ = 1) →
      ∃ a : ZMod 7,
        (a = 0 ∨ a = 1 ∨ a = 5 ∨ a = 6) ∧
        (3 * a + u0 = 0 ∨ 3 * a + u0 = 5 ∨ 3 * a + u0 = 6) ∧
        (2 * a + u0 - δ = 0 ∨ 2 * a + u0 - δ = 1 ∨ 2 * a + u0 - δ = 5 ∨ 2 * a + u0 - δ = 6) := by
    decide
  set u0 : ZMod 7 := q m y - 3 * q m x
  set δ : ZMod 7 := if frac m x ≤ frac m y then 0 else 1
  have hδ : δ = 0 ∨ δ = 1 := by dsimp only [δ]; split_ifs <;> simp
  obtain ⟨a, ha, hb, hc⟩ := hchoice u0 δ hδ
  obtain ⟨k, hk⟩ := exists_lamLevel_set_q hh hx a
  set u := lamLevel m h k
  have hqx : q m (u * x) = a := hk
  have hqy : q m (u * y) = 3 * a + u0 := by
    have h1 := (lamLevel_mul_of_dvd hh k hpx).1
    have h2 := (lamLevel_mul_of_dvd hh k hpy).1
    have hrx' : ((x / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m x := by unfold r7; rw [hx]
    have hry' : ((y / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m y := by unfold r7; rw [hy]
    rw [hrx'] at h1; rw [hry', hr] at h2
    rw [hqx] at h1
    dsimp only [u0]; linear_combination h2 - 3 * h1
  have hqyx : q m (u * y - u * x) = 2 * a + u0 - δ := by
    rw [q_sub, (lamLevel_mul_of_dvd hh k hpx).2, (lamLevel_mul_of_dvd hh k hpy).2, hqx, hqy]
    dsimp only [δ]; ring
  have h02 : q m (u * b0 - u * b2) = 0 ∨ q m (u * b0 - u * b2) = 1 ∨
      q m (u * b0 - u * b2) = 5 ∨ q m (u * b0 - u * b2) = 6 := by
    rw [show u * b0 - u * b2 = u * x by ring, hqx]; exact ha
  have h12 : q m (u * b1 - u * b2) = 0 ∨ q m (u * b1 - u * b2) = 1 ∨
      q m (u * b1 - u * b2) = 5 ∨ q m (u * b1 - u * b2) = 6 := by
    rw [show u * b1 - u * b2 = u * y by ring, hqy]
    rcases hb with h | h | h
    · left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
  have h10 : q m (u * b1 - u * b0) = 0 ∨ q m (u * b1 - u * b0) = 1 ∨
      q m (u * b1 - u * b0) = 5 ∨ q m (u * b1 - u * b0) = 6 := by
    rw [show u * b1 - u * b0 = u * y - u * x by ring, hqyx]; exact hc
  obtain ⟨t, _, ht0, ht1, ht2⟩ := closedArc_of_three_pairs (L := 2) (by decide)
    (closedArc_of_q_in_0156 h10) (closedArc_of_q_in_0156 h02).symm (closedArc_of_q_in_0156 h12).symm
  exact ⟨k, by rw [hqy]; exact hb, t, ht0, ht1, ht2⟩

/-- Helper: `r7 m (-x) = -r7 m x` and `v7 m (-x) = v7 m x`. -/
lemma v7_neg (m : ℕ) (x : ℤ) : v7 m (-x) = v7 m x := by
  have h := v7_mul_unit (m := m) (u := -1) (x := x) (by decide)
  simpa using h

lemma r7_neg (m : ℕ) (x : ℤ) : r7 m (-x) = -r7 m x := by
  have h := r7_mul_unit (m := m) (u := -1) (x := x) (by decide)
  simpa using h

lemma r7_add_of_eq_v7 {m h : ℕ} {x y : ℤ}
    (hx : v7 m x = h) (hy : v7 m y = h) (hxy : v7 m (x + y) = h) :
    r7 m (x + y) = r7 m x + r7 m y := by
  unfold r7; rw [hx, hy, hxy]
  have hpx : (7 : ℤ) ^ h ∣ x := pow_seven_dvd_of_le_v7 (m := m) (by omega)
  have hpy : (7 : ℤ) ^ h ∣ y := pow_seven_dvd_of_le_v7 (m := m) (by omega)
  rw [Int.add_ediv_of_dvd_left hpx, Int.cast_add]

lemma v7_le_of_add {m : ℕ} (x y : ℤ) : min (v7 m x) (v7 m y) ≤ v7 m (x + y) := by
  set h := min (v7 m x) (v7 m y)
  by_cases hhm : h ≤ m
  · have hpx : (7 : ℤ) ^ h ∣ x := pow_seven_dvd_of_le_v7 (m := m) (Nat.min_le_left _ _)
    have hpy : (7 : ℤ) ^ h ∣ y := pow_seven_dvd_of_le_v7 (m := m) (Nat.min_le_right _ _)
    have hpxy : (7 : ℤ) ^ h ∣ x + y := dvd_add hpx hpy
    by_contra hlt
    exact not_pow_seven_dvd_of_v7_lt (by omega : v7 m (x + y) ≤ m) (by omega) hpxy
  · have hNx : N m ∣ x := by
      by_contra hnd; have := (v7_le_m_iff m x).mpr hnd; omega
    have hNy : N m ∣ y := by
      by_contra hnd; have := (v7_le_m_iff m y).mpr hnd; omega
    have hNxy : N m ∣ x + y := dvd_add hNx hNy
    have hx_le : v7 m x ≤ m + 1 := by unfold v7; split_ifs <;> omega
    have hy_le : v7 m y ≤ m + 1 := by unfold v7; split_ifs <;> omega
    unfold v7; simp [hNxy]; omega

lemma v7_sub_comm (m : ℕ) (x y : ℤ) : v7 m (x - y) = v7 m (y - x) := by
  rw [show x - y = -(y - x) by ring, v7_neg]

/-- Lemma 3 (`lem:n3`): any 3 elements pairwise distinct mod `N m` can be ordered as `(b0, b1, b2)`
(with `b0, b1, b2` a permutation of `b`) so that either `v7(b1 - b2) < v7(b0 - b2)`, or
`v7(b0 - b2) = v7(b1 - b2)` with `r7(b0 - b2) = 2 * r7(b1 - b2)`, or `v7(b0 - b2) = v7(b1 - b2)`
with `r7(b0 - b2) = 3 * r7(b1 - b2)` and `r7(b0 - b2) = ±s` for any given `s ≠ 0`! -/
lemma lem_n3 {m : ℕ} {b : Fin 3 → ℤ} (hdist : ∀ i j : Fin 3, i ≠ j → ¬ N m ∣ b i - b j)
    (s : ZMod 7) (hs : s ≠ 0) :
    ∃ p : Fin 3 ≃ Fin 3,
      v7 m (b (p 1) - b (p 2)) < v7 m (b (p 0) - b (p 2)) ∨
      (v7 m (b (p 0) - b (p 2)) = v7 m (b (p 1) - b (p 2)) ∧
        r7 m (b (p 0) - b (p 2)) = 2 * r7 m (b (p 1) - b (p 2))) ∨
      (v7 m (b (p 0) - b (p 2)) = v7 m (b (p 1) - b (p 2)) ∧
        r7 m (b (p 0) - b (p 2)) = 3 * r7 m (b (p 1) - b (p 2)) ∧
        (r7 m (b (p 0) - b (p 2)) = s ∨ r7 m (b (p 0) - b (p 2)) = -s)) := by
  set v01 := v7 m (b 0 - b 1)
  set v02 := v7 m (b 0 - b 2)
  set v12 := v7 m (b 1 - b 2)
  have hsum : b 0 - b 2 = (b 0 - b 1) + (b 1 - b 2) := by ring
  -- Helper: if one of `v01, v02, v12` is strictly larger than the other two
  by_cases h02_gt : v12 < v02
  · exact ⟨Equiv.refl (Fin 3), Or.inl h02_gt⟩
  by_cases h02_gt' : v01 < v02
  · refine ⟨Equiv.swap (0 : Fin 3) 2, Or.inl ?_⟩
    have hp0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have hp1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have hp2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
    rw [hp0, hp1, hp2, v7_sub_comm m (b 1) (b 0), v7_sub_comm m (b 2) (b 0)]
    exact h02_gt'
  by_cases h01_gt : v12 < v01
  · refine ⟨Equiv.swap (1 : Fin 3) 2, Or.inl ?_⟩
    have hp0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hp1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    have hp2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    rw [hp0, hp1, hp2, v7_sub_comm m (b 2) (b 1)]
    exact h01_gt
  by_cases h12_gt : v02 < v12
  · refine ⟨Equiv.swap (0 : Fin 3) 1, Or.inl ?_⟩
    have hp0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
    have hp1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    have hp2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    rw [hp0, hp1, hp2]
    exact h12_gt
  -- Now `v01 = v02 = v12`!
  have heq1 : v01 = v02 := by omega
  have heq2 : v12 = v02 := by omega
  set h := v02
  have hh_le : h ≤ m := (v7_le_m_iff m (b 0 - b 2)).mpr (hdist 0 2 (by decide))
  set r01 := r7 m (b 0 - b 1)
  set r02 := r7 m (b 0 - b 2)
  set r12 := r7 m (b 1 - b 2)
  have hr01_ne : r01 ≠ 0 := r7_ne_zero (by omega)
  have hr02_ne : r02 ≠ 0 := r7_ne_zero hh_le
  have hr12_ne : r12 ≠ 0 := r7_ne_zero (by omega)
  have hrsum : r02 = r01 + r12 := by
    have := r7_add_of_eq_v7 (m := m) (h := h) heq1 heq2 (by rw [← hsum])
    rwa [← hsum] at this
  -- Finite ZMod 7 case split over `(r01, r12, s)`!
  -- Permutations of `Fin 3` represented by `(p 0, p 1, p 2)`:
  -- 0: (0, 1, 2) -> (r02, r12)
  -- 1: (1, 0, 2) -> (r12, r02)
  -- 2: (0, 2, 1) -> (r01, -r12)
  -- 3: (2, 0, 1) -> (-r12, r01)
  -- 4: (1, 2, 0) -> (-r01, -r02)
  -- 5: (2, 1, 0) -> (-r02, -r01)
  have hfin : ∀ x y s0 : ZMod 7, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → s0 ≠ 0 →
      let z := x + y
      (z = 2 * y ∨ (z = 3 * y ∧ (z = s0 ∨ z = -s0))) ∨
      (y = 2 * z ∨ (y = 3 * z ∧ (y = s0 ∨ y = -s0))) ∨
      (x = 2 * (-y) ∨ (x = 3 * (-y) ∧ (x = s0 ∨ x = -s0))) ∨
      ((-y) = 2 * x ∨ ((-y) = 3 * x ∧ ((-y) = s0 ∨ (-y) = -s0))) ∨
      ((-x) = 2 * (-z) ∨ ((-x) = 3 * (-z) ∧ ((-x) = s0 ∨ (-x) = -s0))) ∨
      ((-z) = 2 * (-x) ∨ ((-z) = 3 * (-x) ∧ ((-z) = s0 ∨ (-z) = -s0))) := by
    decide
  have hcase := hfin r01 r12 s hr01_ne hr12_ne (by rwa [← hrsum]) hs
  dsimp only at hcase; rw [← hrsum] at hcase
  rcases hcase with c0 | c1 | c2 | c3 | c4 | c5
  · refine ⟨Equiv.refl (Fin 3), ?_⟩
    rcases c0 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨heq2.symm, h2⟩)
    · exact Or.inr (Or.inr ⟨heq2.symm, h3, hs'⟩)
  · refine ⟨Equiv.swap (0 : Fin 3) 1, ?_⟩
    rcases c1 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨heq2, h2⟩)
    · exact Or.inr (Or.inr ⟨heq2, h3, hs'⟩)
  · refine ⟨Equiv.swap (1 : Fin 3) 2, ?_⟩
    have hp0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hp1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    have hp2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    have hv1 : v7 m (b 2 - b 1) = v7 m (b 1 - b 2) := v7_sub_comm m (b 2) (b 1)
    have hr1 : r7 m (b 2 - b 1) = -r12 := by rw [show b 2 - b 1 = -(b 1 - b 2) by ring, r7_neg]
    rcases c2 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨by rw [hp0, hp1, hp2, hv1]; exact heq1.trans heq2.symm,
        by rw [hp0, hp1, hp2, hr1]; exact h2⟩)
    · exact Or.inr (Or.inr ⟨by rw [hp0, hp1, hp2, hv1]; exact heq1.trans heq2.symm,
        by rw [hp0, hp1, hp2, hr1]; exact h3, by rw [hp0, hp2]; exact hs'⟩)
  · refine ⟨(Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2), ?_⟩
    -- p 0 = 2, p 1 = 0, p 2 = 1
    have hp0 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 0 = 2 := by decide
    have hp1 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 1 = 0 := by decide
    have hp2 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 2 = 1 := by decide
    have hv1 : v7 m (b 2 - b 1) = v7 m (b 1 - b 2) := v7_sub_comm m (b 2) (b 1)
    have hr1 : r7 m (b 2 - b 1) = -r12 := by rw [show b 2 - b 1 = -(b 1 - b 2) by ring, r7_neg]
    rcases c3 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨by rw [hp0, hp1, hp2, hv1]; exact heq2.trans heq1.symm,
        by rw [hp0, hp1, hp2, hr1]; exact h2⟩)
    · exact Or.inr (Or.inr ⟨by rw [hp0, hp1, hp2, hv1]; exact heq2.trans heq1.symm,
        by rw [hp0, hp1, hp2, hr1]; exact h3, by rw [hp0, hp2, hr1]; exact hs'⟩)
  · refine ⟨(Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2), ?_⟩
    have hp0 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)) 0 = 1 := by decide
    have hp1 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)) 1 = 2 := by decide
    have hp2 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)) 2 = 0 := by decide
    have hv1 : v7 m (b 1 - b 0) = v7 m (b 0 - b 1) := v7_sub_comm m (b 1) (b 0)
    have hv2 : v7 m (b 2 - b 0) = v7 m (b 0 - b 2) := v7_sub_comm m (b 2) (b 0)
    have hr1 : r7 m (b 1 - b 0) = -r01 := by rw [show b 1 - b 0 = -(b 0 - b 1) by ring, r7_neg]
    have hr2 : r7 m (b 2 - b 0) = -r02 := by rw [show b 2 - b 0 = -(b 0 - b 2) by ring, r7_neg]
    rcases c4 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨by rw [hp0, hp1, hp2, hv1, hv2]; exact heq1,
        by rw [hp0, hp1, hp2, hr1, hr2]; exact h2⟩)
    · exact Or.inr (Or.inr ⟨by rw [hp0, hp1, hp2, hv1, hv2]; exact heq1,
        by rw [hp0, hp1, hp2, hr1, hr2]; exact h3, by rw [hp0, hp2, hr1]; exact hs'⟩)
  · refine ⟨Equiv.swap (0 : Fin 3) 2, ?_⟩
    have hp0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have hp1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have hp2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
    have hv1 : v7 m (b 2 - b 0) = v7 m (b 0 - b 2) := v7_sub_comm m (b 2) (b 0)
    have hv2 : v7 m (b 1 - b 0) = v7 m (b 0 - b 1) := v7_sub_comm m (b 1) (b 0)
    have hr1 : r7 m (b 2 - b 0) = -r02 := by rw [show b 2 - b 0 = -(b 0 - b 2) by ring, r7_neg]
    have hr2 : r7 m (b 1 - b 0) = -r01 := by rw [show b 1 - b 0 = -(b 0 - b 1) by ring, r7_neg]
    rcases c5 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨by rw [hp0, hp1, hp2, hv1, hv2]; exact heq1.symm,
        by rw [hp0, hp1, hp2, hr1, hr2]; exact h2⟩)
    · exact Or.inr (Or.inr ⟨by rw [hp0, hp1, hp2, hv1, hv2]; exact heq1.symm,
        by rw [hp0, hp1, hp2, hr1, hr2]; exact h3, by rw [hp0, hp2, hr1]; exact hs'⟩)

/-- Master lemma for 4 elements with not all pairwise valuations equal to `m`:
produces 3 of them in a closed arc of length `M m` after a 7-coprime multiplier! -/
lemma lem_arc1_of_four {m : ℕ} {c : Fin 4 → ℤ}
    (hdist : ∀ i j : Fin 4, i ≠ j → ¬ N m ∣ c i - c j)
    (hlt : ∃ i j : Fin 4, i ≠ j ∧ v7 m (c i - c j) < m) :
    ∃ p : Fin 4 ≃ Fin 4, ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧
      ∃ t : ℤ, (t = u * c (p 0) ∨ t = u * c (p 1) ∨ t = u * c (p 2)) ∧
        InClosedArc m t (u * c (p 0)) 1 ∧ InClosedArc m t (u * c (p 1)) 1 ∧
        InClosedArc m t (u * c (p 2)) 1 := by
  -- Find a pair `(a, b)` achieving the minimum `v7 m (c a - c b)` over all `a ≠ b`!
  let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun pq => pq.1 ≠ pq.2)
  have hSne : S.Nonempty := ⟨(0, 1), by simp [S]⟩
  obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ := S.exists_min_image (fun pq => v7 m (c pq.1 - c pq.2)) hSne
  have hab_ne : a ≠ b := (Finset.mem_filter.mp hab_mem).2
  set h := v7 m (c a - c b)
  have hh_lt : h < m := by
    obtain ⟨i, j, hij, hv⟩ := hlt
    have hle : h ≤ v7 m (c i - c j) := hab_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    omega
  have hall_ge : ∀ i j : Fin 4, i ≠ j → h ≤ v7 m (c i - c j) := fun i j hij =>
    hab_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  -- Check if ANY pair `(i, j)` with `i ≠ j` has `h < v7 m (c i - c j)`!
  by_cases hgt : ∃ i j : Fin 4, i ≠ j ∧ h < v7 m (c i - c j)
  · obtain ⟨i, j, hij, hv_gt⟩ := hgt
    -- One of `a, b` must have `v7 m (c k - c j) = h`, because if both had `> h`, then
    -- `v7 m (c a - c b) = v7 m ((c a - c j) + (c j - c b)) > h`, contradiction!
    have hex_k : ∃ k : Fin 4, k ≠ i ∧ k ≠ j ∧ v7 m (c k - c j) = h := by
      by_cases ha : v7 m (c a - c j) = h
      · have hne1 : a ≠ i := by
          intro h1; subst h1; omega
        have hne2 : a ≠ j := by
          intro h2; subst h2; unfold v7 at ha; simp at ha; omega
        exact ⟨a, hne1, hne2, ha⟩
      · have ha_gt : h < v7 m (c a - c j) := by
          by_cases haj : a = j
          · subst haj; unfold v7; simp; omega
          · have := hall_ge a j haj; omega
        have hb_eq : v7 m (c b - c j) = h := by
          by_contra hb_ne
          have hb_gt : h < v7 m (c b - c j) := by
            by_cases hbj : b = j
            · subst hbj; unfold v7; simp; omega
            · have := hall_ge b j hbj; omega
          have hsum : c a - c b = (c a - c j) + (-(c b - c j)) := by ring
          have hmin := v7_le_of_add (m := m) (c a - c j) (-(c b - c j))
          rw [← hsum, v7_neg] at hmin
          omega
        have hne1 : b ≠ i := by intro h1; subst h1; omega
        have hne2 : b ≠ j := by intro h2; subst h2; unfold v7 at hb_eq; simp at hb_eq; omega
        exact ⟨b, hne1, hne2, hb_eq⟩
    obtain ⟨k, hki, hkj, hvk⟩ := hex_k
    -- Build a perm `p` mapping `0 ↦ i, 1 ↦ k, 2 ↦ j`!
    have hex_p : ∃ p : Fin 4 ≃ Fin 4, p 0 = i ∧ p 1 = k ∧ p 2 = j := by
      have hcard : ({i, k, j} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hkj]
        · simp [hki.symm, hij]
      have hcompl : (Finset.univ \ ({i, k, j} : Finset (Fin 4))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {i, k, j} := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        simp [hcard] at hle
      obtain ⟨l, hl⟩ := hcompl
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
        not_or] at hl
      let f : Fin 4 → Fin 4 := fun x => match x.val with | 0 => i | 1 => k | 2 => j | _ => l
      have hf_inj : Function.Injective f := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢ <;>
          first | exact absurd hxy hij | exact absurd hxy hij.symm
                | exact absurd hxy hki | exact absurd hxy hki.symm
                | exact absurd hxy hkj | exact absurd hxy hkj.symm
                | exact absurd hxy hl.1 | exact absurd hxy.symm hl.1
                | exact absurd hxy hl.2.1 | exact absurd hxy.symm hl.2.1
                | exact absurd hxy hl.2.2 | exact absurd hxy.symm hl.2.2
      exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), rfl, rfl, rfl⟩
    obtain ⟨p, hp0, hp1, hp2⟩ := hex_p
    have hv_le : v7 m (c i - c j) ≤ m := (v7_le_m_iff m (c i - c j)).mpr (hdist i j hij)
    obtain ⟨u, hu, t, htm, ht0, ht1, ht2⟩ := lem_b3_diff_val hv_le (by omega : v7 m (c k - c j) < v7 m (c i - c j))
    exact ⟨p, u, hu, t, by rw [hp0, hp1, hp2]; exact htm,
      by rw [hp0]; exact ht0, by rw [hp1]; exact ht1, by rw [hp2]; exact ht2⟩
  · -- ALL 6 pairwise differences have `v7 = h < m`!
    have hall_eq : ∀ i j : Fin 4, i ≠ j → v7 m (c i - c j) = h := by
      intro i j hij
      have hge := hall_ge i j hij
      have hle : ¬ h < v7 m (c i - c j) := fun hlt' => hgt ⟨i, j, hij, hlt'⟩
      omega
    -- Map `c i` to `x i := ((c i - c 0) / 7^h : ZMod 7)`: pairwise distinct in `ZMod 7`!
    let x : Fin 4 → ZMod 7 := fun i => (((c i - c 0) / (7 : ℤ) ^ h : ℤ) : ZMod 7)
    have hx_sub : ∀ i j : Fin 4, i ≠ j → x i - x j = r7 m (c i - c j) := by
      intro i j hij
      have hpi : (7 : ℤ) ^ h ∣ c i - c 0 := by
        by_cases hi : i = 0
        · subst hi; simp
        · exact pow_seven_dvd_of_le_v7 (m := m) (by rw [hall_eq i 0 hi])
      have hpj : (7 : ℤ) ^ h ∣ c j - c 0 := by
        by_cases hj : j = 0
        · subst hj; simp
        · exact pow_seven_dvd_of_le_v7 (m := m) (by rw [hall_eq j 0 hj])
      unfold r7; rw [hall_eq i j hij]
      dsimp only [x]
      rw [show c i - c j = (c i - c 0) - (c j - c 0) by ring,
        Int.sub_ediv_of_dvd_sub (dvd_sub hpi hpj), Int.cast_sub]
    have hx_inj : ∀ i j : Fin 4, i ≠ j → x i ≠ x j := by
      intro i j hij hEq
      have hr0 : r7 m (c i - c j) = 0 := by rw [← hx_sub i j hij, hEq, sub_self]
      exact r7_ne_zero (by rw [hall_eq i j hij]; omega) hr0
    -- Every 4 distinct elements of `ZMod 7` contain a 3-term arithmetic progression `x i1 - x i2 = 2 * (x i0 - x i2)`!
    have hAP : ∀ x0 x1 x2 x3 : ZMod 7,
        x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
        ∃ i0 i1 i2 : Fin 4, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
          let f : Fin 4 → ZMod 7 := ![x0, x1, x2, x3]
          f i1 - f i2 = 2 * (f i0 - f i2) := by
      decide
    obtain ⟨i0, i1, i2, h01, h02, h12, hratio⟩ := hAP (x 0) (x 1) (x 2) (x 3)
      (hx_inj 0 1 (by decide)) (hx_inj 0 2 (by decide)) (hx_inj 0 3 (by decide))
      (hx_inj 1 2 (by decide)) (hx_inj 1 3 (by decide)) (hx_inj 2 3 (by decide))
    have hfx : ∀ i : Fin 4, (![x 0, x 1, x 2, x 3] : Fin 4 → ZMod 7) i = x i := by
      intro i; fin_cases i <;> rfl
    dsimp only at hratio; rw [hfx, hfx, hfx, hx_sub i1 i2 h12, hx_sub i0 i2 h02] at hratio
    -- Build perm `p` with `p 0 = i0, p 1 = i1, p 2 = i2`!
    have hex_p : ∃ p : Fin 4 ≃ Fin 4, p 0 = i0 ∧ p 1 = i1 ∧ p 2 = i2 := by
      have hcard : ({i0, i1, i2} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h12]
        · simp [h01, h02]
      have hcompl : (Finset.univ \ ({i0, i1, i2} : Finset (Fin 4))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        simp [hcard] at hle
      obtain ⟨l, hl⟩ := hcompl
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
        not_or] at hl
      let f : Fin 4 → Fin 4 := fun y => match y.val with | 0 => i0 | 1 => i1 | 2 => i2 | _ => l
      have hf_inj : Function.Injective f := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp [f] at huv ⊢ <;>
          first | exact absurd huv h01 | exact absurd huv h01.symm
                | exact absurd huv h02 | exact absurd huv h02.symm
                | exact absurd huv h12 | exact absurd huv h12.symm
                | exact absurd huv hl.1 | exact absurd huv.symm hl.1
                | exact absurd huv hl.2.1 | exact absurd huv.symm hl.2.1
                | exact absurd huv hl.2.2 | exact absurd huv.symm hl.2.2
      exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), rfl, rfl, rfl⟩
    obtain ⟨p, hp0, hp1, hp2⟩ := hex_p
    obtain ⟨u, hu, t, htm, ht0, ht1, ht2⟩ := lem_b3_ratio2 hh_lt (hall_eq i0 i2 h02) (hall_eq i1 i2 h12) hratio
    exact ⟨p, u, hu, t, by rw [hp0, hp1, hp2]; exact htm,
      by rw [hp0]; exact ht0, by rw [hp1]; exact ht1, by rw [hp2]; exact ht2⟩

/- #### Section 6 Subcases (`|A_1| >= |A_2|, |A_4|`) -/

lemma solves5_of_rot_scaled {m : ℕ} (hm : 1 ≤ m) {d : Fin 5 → ℤ} {r : ZMod 7} (hr : r ≠ 0)
    (c : Fin 5 → ZMod 7) (hc : ∀ i, (d i : ZMod 7) = r * c i)
    (h : ∃ k : ZMod 7, ∀ i : Fin 5,
      q m (d i) + k * c i ≠ 0 ∧ q m (d i) + k * c i ≠ 6) :
    Solves5 m d := by
  obtain ⟨k, hk⟩ := h
  have hinv_ex : ∀ r0 : ZMod 7, r0 ≠ 0 → ∃ r' : ZMod 7, r' * r0 = 1 := by decide
  obtain ⟨r', hinv⟩ := hinv_ex r hr
  apply solves5_of_lam0 hm
  refine ⟨k * r', fun i => ?_⟩
  have h1 : k * r' * (d i : ZMod 7) = k * c i := by
    rw [hc i]; linear_combination k * c i * hinv
  rw [h1]; exact hk i

lemma zmod7_ne_zero_of_not_dvd {u : ℤ} (hu : ¬ (7 : ℤ) ∣ u) : (u : ZMod 7) ≠ 0 :=
  fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp h)

lemma zmod7_mul_ne_zero {a b : ZMod 7} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  revert a b ha hb; decide

lemma q_eq_r7_of_v7_eq_m {m : ℕ} {z : ℤ} (hvz : v7 m z = m) : q m z = r7 m z := by
  have hMz : M m ∣ z := pow_seven_dvd_of_le_v7 (m := m) (by omega)
  obtain ⟨t, ht⟩ := hMz
  unfold q qNat r7; rw [hvz, ht]
  have hMpos := M_pos m; have hMne := M_ne_zero m
  rw [show M m = (7 : ℤ) ^ m by rfl] at *
  rw [Int.mul_ediv_cancel_left t hMne]
  have hmod : (7 ^ m * t) % (7 * 7 ^ m) = 7 ^ m * (t % 7) := by
    rw [mul_comm 7 ((7 : ℤ) ^ m), Int.mul_emod_mul_of_pos _ _ hMpos]
  rw [N_eq, show M m = (7 : ℤ) ^ m by rfl, hmod, Int.mul_ediv_cancel_left _ hMne]
  have ht0 : 0 ≤ t % 7 := Int.emod_nonneg t (by decide)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg ht0]
  exact ZMod.intCast_mod t 7

lemma not_dvd_of_zmod7_ne_zero {u : ZMod 7} (hu : u ≠ 0) : ¬ (7 : ℤ) ∣ (u.val : ℤ) := by
  intro hd
  have h0 : ((u.val : ℤ) : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
  exact hu h0

lemma v7_pos_of_zmod7_zero {m : ℕ} (hm : 1 ≤ m) {x : ℤ} (hx : (x : ZMod 7) = 0) :
    1 ≤ v7 m x := by
  have h7 : (7 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 7).mp hx
  by_contra hlt
  have h0 : v7 m x = 0 := by omega
  exact not_pow_seven_dvd_of_v7_lt (by omega : v7 m x ≤ m) (by omega : v7 m x < 1) (by simpa using h7)

lemma q_mul_two_range (m : ℕ) (x : ℤ) :
    q m (2 * x) = 2 * q m x ∨ q m (2 * x) = 2 * q m x + 1 := by
  obtain ⟨c, hc, hq⟩ := q_mul_nat_carry m (k := 2) (by decide) x
  have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [h2] at hq
  interval_cases c
  · left; simpa using hq
  · right; simpa using hq

lemma q_mul_three_range (m : ℕ) (x : ℤ) :
    q m (3 * x) = 3 * q m x ∨ q m (3 * x) = 3 * q m x + 1 ∨ q m (3 * x) = 3 * q m x + 2 := by
  obtain ⟨c, hc, hq⟩ := q_mul_nat_carry m (k := 3) (by decide) x
  have h3 : ((3 : ℕ) : ℤ) = 3 := rfl
  rw [h3] at hq
  interval_cases c
  · left; simpa using hq
  · right; left; simpa using hq
  · right; right; simpa using hq

lemma q_sub_of_dvd_M {m : ℕ} {x y : ℤ} (hM : M m ∣ x - y) :
    q m x - q m y = q m (x - y) := by
  have hx : x = y + (x - y) := by ring
  have hq := (q_exact_add m (x := y) (y := x - y) hM).1
  rw [← hx] at hq
  linear_combination hq

lemma q_mul_sub_of_dvd_M {m : ℕ} {u x y : ℤ} (hM : M m ∣ x - y) :
    q m (u * x) - q m (u * y) = (u : ZMod 7) * (q m x - q m y) := by
  have hM' : M m ∣ u * x - u * y := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right hM u
  rw [q_sub_of_dvd_M hM', ← mul_sub, q_mul_exact m u hM, q_sub_of_dvd_M hM]

lemma q_inj_of_dvd_M {m : ℕ} {x y : ℤ} (hM : M m ∣ x - y) (hN : ¬ N m ∣ x - y) :
    q m x ≠ q m y := by
  intro heq
  have hq0 : q m (x - y) = 0 := by rw [← q_sub_of_dvd_M hM, heq, sub_self]
  have hqn : qNat m (x - y) = 0 := by rw [← q_val, hq0]; rfl
  have hfr : frac m (x - y) = 0 := (frac_eq_zero_iff m _).mpr hM
  have hmod := emod_N_eq m (x - y)
  rw [hqn, hfr] at hmod
  simp only [Nat.cast_zero, zero_mul, add_zero] at hmod
  exact hN (Int.dvd_of_emod_eq_zero hmod)

def liftFin4 (p4 : Fin 4 ≃ Fin 4) : Fin 5 ≃ Fin 5 where
  toFun i := if hi : i.val < 4 then (p4 ⟨i.val, hi⟩).castSucc else 4
  invFun i := if hi : i.val < 4 then (p4.symm ⟨i.val, hi⟩).castSucc else 4
  left_inv i := by
    by_cases hi : i.val < 4
    · simp [hi]
    · have hi4 : i = 4 := Fin.ext (by omega)
      subst hi4; simp
  right_inv i := by
    by_cases hi : i.val < 4
    · simp [hi]
    · have hi4 : i = 4 := Fin.ext (by omega)
      subst hi4; simp

lemma liftFin4_castSucc (p4 : Fin 4 ≃ Fin 4) (a : Fin 4) :
    liftFin4 p4 a.castSucc = (p4 a).castSucc := by
  simp [liftFin4, a.isLt]

lemma liftFin4_last (p4 : Fin 4 ≃ Fin 4) : liftFin4 p4 4 = 4 := by
  simp [liftFin4]

def liftFin3 (p3 : Fin 3 ≃ Fin 3) : Fin 5 ≃ Fin 5 where
  toFun i := if hi : i.val < 3 then ⟨(p3 ⟨i.val, hi⟩).val, by omega⟩ else i
  invFun i := if hi : i.val < 3 then ⟨(p3.symm ⟨i.val, hi⟩).val, by omega⟩ else i
  left_inv i := by
    by_cases hi : i.val < 3
    · simp [hi]
    · simp [hi]
  right_inv i := by
    by_cases hi : i.val < 3
    · simp [hi]
    · simp [hi]

lemma liftFin3_lt (p3 : Fin 3 ≃ Fin 3) (a : Fin 3) :
    liftFin3 p3 (a.castLE (by decide)) = (p3 a).castLE (by decide) := by
  apply Fin.ext; simp [liftFin3, a.isLt]

lemma liftFin3_3 (p3 : Fin 3 ≃ Fin 3) : liftFin3 p3 3 = 3 := by simp [liftFin3]
lemma liftFin3_4 (p3 : Fin 3 ≃ Fin 3) : liftFin3 p3 4 = 4 := by simp [liftFin3]

lemma q_add_of_zero_or_M {m : ℕ} {x y : ℤ}
    (h : q m y = 0 ∨ (M m ∣ y ∧ q m y = 1)) :
    q m (x + y) = q m x ∨ q m (x + y) = q m x + 1 := by
  rcases h with h0 | ⟨hM, h1⟩
  · rw [q_add, h0]; split_ifs
    · left; ring
    · right; ring
  · rw [(q_exact_add m hM).1, h1]; right; rfl

lemma set_e_zero_or_M {m : ℕ} (e : ℤ) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧ (q m (u * e) = 0 ∨ (M m ∣ u * e ∧ q m (u * e) = 1)) := by
  by_cases hlt : v7 m e < m
  · obtain ⟨k, hk⟩ := exists_lamLevel_set_q hlt rfl 0
    exact ⟨lamLevel m (v7 m e) k, not_seven_dvd_lamLevel hlt k, Or.inl hk⟩
  · by_cases heq : v7 m e = m
    · obtain ⟨u, hu, hqu⟩ := exists_unit_set_q_exact heq (by decide : (1 : ZMod 7) ≠ 0)
      have hM : M m ∣ u * e := dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      exact ⟨u, hu, Or.inr ⟨hM, hqu⟩⟩
    · refine ⟨1, by decide, Or.inl ?_⟩
      simp only [one_mul]
      have hN : N m ∣ e := by
        by_contra hnd; have := (v7_le_m_iff m e).mpr hnd; omega
      unfold q qNat; rw [Int.emod_eq_zero_of_dvd hN]; simp

/-- Helper: `InClosedArc m t x L` preserved by `lamLevel m 0 k` when `7 ∣ x - t`. -/
lemma closedArc_lam0 {m : ℕ} (hm : 1 ≤ m) {t x : ℤ} {L : ℕ} (k : ℤ)
    (h7 : (7 : ℤ) ∣ x - t) (h : InClosedArc m t x L) :
    InClosedArc m (lamLevel m 0 k * t) (lamLevel m 0 k * x) L := by
  unfold InClosedArc at h ⊢
  rw [← mul_sub, lamLevel_emod_of_dvd_succ (by omega : 0 < m) k (by simpa using h7)]
  exact h

/-- Helper: shift `t` (with `¬ 7 ∣ t`) to have `q(u0 * t) = target` via `lamLevel m 0 k`. -/
lemma exists_lam0_set_q {m : ℕ} (hm : 1 ≤ m) {t : ℤ} (ht : ¬ (7 : ℤ) ∣ t) (target : ZMod 7) :
    ∃ k : ℤ, q m (lamLevel m 0 k * t) = target := by
  have hv0 : v7 m t = 0 := by
    by_contra hne
    have h7 : (7 : ℤ) ∣ t := by
      simpa using pow_seven_dvd_of_le_v7 (m := m) (x := t) (by omega : 1 ≤ v7 m t)
    exact ht h7
  exact exists_lamLevel_set_q (by omega : 0 < m) hv0 target

/-- Section 6.1: `|A_1| = 5` (all 5 elements congruent to `1` mod 7). -/
lemma case_5_0_0 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod : ∀ i : Fin 5, (d i : ZMod 7) = 1)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    Solves5 m d := by
  by_cases hlt : ∃ i j : Fin 5, i ≠ j ∧ v7 m (d i - d j) < m
  · obtain ⟨i0, j0, hij0, hvlt⟩ := hlt
    -- Pick a permutation `p0 : Fin 5 ≃ Fin 5` sending `0 ↦ i0, 1 ↦ j0`
    have hex_p0 : ∃ p0 : Fin 5 ≃ Fin 5, p0 0 = i0 ∧ p0 1 = j0 := by
      let s1 := Equiv.swap (0 : Fin 5) i0
      let j1 := s1.symm j0
      have hj1_ne : j1 ≠ 0 := by
        intro h0; apply hij0
        have : s1 j1 = s1 0 := congrArg s1 h0
        simpa [s1, j1] using this.symm
      let s2 := Equiv.swap (1 : Fin 5) j1
      refine ⟨s2.trans s1, ?_, ?_⟩
      · simp [s2, s1, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) hj1_ne.symm]
      · simp [s2, j1]
    obtain ⟨p0, hp00, hp01⟩ := hex_p0
    apply solves5_of_perm p0
    set d1 : Fin 5 → ℤ := d ∘ p0
    have hmod1 : ∀ i, (d1 i : ZMod 7) = 1 := fun i => hmod (p0 i)
    have hdist1 : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d1 i - d1 j :=
      fun i j hij => hdist (p0 i) (p0 j) (fun h => hij (p0.injective h))
    have hvlt1 : v7 m (d1 0 - d1 1) < m := by simpa [d1, hp00, hp01] using hvlt
    -- Apply `lem_arc1_of_four` to `d1 0..3`
    let c4 : Fin 4 → ℤ := fun a => d1 a.castSucc
    have hc4_dist : ∀ a b : Fin 4, a ≠ b → ¬ N m ∣ c4 a - c4 b :=
      fun a b hab => hdist1 a.castSucc b.castSucc (fun h => hab (Fin.castSucc_injective 4 h))
    obtain ⟨p4, u, hu, t, htm, ht0, ht1, ht2⟩ := lem_arc1_of_four hc4_dist
      ⟨0, 1, by decide, hvlt1⟩
    -- Lift `p4 : Fin 4 ≃ Fin 4` to `p5 : Fin 5 ≃ Fin 5` fixing `4`
    let p5 : Fin 5 ≃ Fin 5 := liftFin4 p4
    apply solves5_of_perm p5
    apply solves5_of_unit hu
    set d2 : Fin 5 → ℤ := fun i => u * (d1 ∘ p5) i
    have ht0' : InClosedArc m t (d2 0) 1 := by
      change InClosedArc m t (u * d1 (liftFin4 p4 (0 : Fin 4).castSucc)) 1
      rw [liftFin4_castSucc]; exact ht0
    have ht1' : InClosedArc m t (d2 1) 1 := by
      change InClosedArc m t (u * d1 (liftFin4 p4 (1 : Fin 4).castSucc)) 1
      rw [liftFin4_castSucc]; exact ht1
    have ht2' : InClosedArc m t (d2 2) 1 := by
      change InClosedArc m t (u * d1 (liftFin4 p4 (2 : Fin 4).castSucc)) 1
      rw [liftFin4_castSucc]; exact ht2
    have htm' : t = d2 0 ∨ t = d2 1 ∨ t = d2 2 := by
      have e0 : d2 0 = u * c4 (p4 0) := by
        change u * d1 (liftFin4 p4 (0 : Fin 4).castSucc) = _; rw [liftFin4_castSucc]
      have e1 : d2 1 = u * c4 (p4 1) := by
        change u * d1 (liftFin4 p4 (1 : Fin 4).castSucc) = _; rw [liftFin4_castSucc]
      have e2 : d2 2 = u * c4 (p4 2) := by
        change u * d1 (liftFin4 p4 (2 : Fin 4).castSucc) = _; rw [liftFin4_castSucc]
      rw [e0, e1, e2]; exact htm
    have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) := by
      intro i; dsimp only [d2, Function.comp]; push_cast; rw [hmod1, mul_one]
    have htmod : (t : ZMod 7) = (u : ZMod 7) := by
      rcases htm' with rfl | rfl | rfl <;> exact hmod2 _
    have ht7 : ¬ (7 : ℤ) ∣ t := fun hd =>
      zmod7_ne_zero_of_not_dvd hu (by rw [← htmod]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd)
    -- Shift `t` to `q(u0 * t) = 6` via `lamLevel m 0 k0`!
    obtain ⟨k0, hk0⟩ := exists_lam0_set_q (by omega : 1 ≤ m) ht7 6
    set u0 := lamLevel m 0 k0
    have hu0 : ¬ (7 : ℤ) ∣ u0 := not_seven_dvd_lamLevel (by omega) k0
    apply solves5_of_unit hu0
    set d3 : Fin 5 → ℤ := fun i => u0 * d2 i
    set t3 := u0 * t
    have h7sub : ∀ i : Fin 5, (7 : ℤ) ∣ d2 i - t := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp (by push_cast; rw [hmod2 i, htmod, sub_self])
    have ha0 : InClosedArc m t3 (d3 0) 1 := closedArc_lam0 (by omega) k0 (h7sub 0) ht0'
    have ha1 : InClosedArc m t3 (d3 1) 1 := closedArc_lam0 (by omega) k0 (h7sub 1) ht1'
    have ha2 : InClosedArc m t3 (d3 2) 1 := closedArc_lam0 (by omega) k0 (h7sub 2) ht2'
    have hqt3 : q m t3 = 6 := hk0
    have hq_012 : ∀ a : Fin 3, q m (d3 (a.castLE (by decide))) = 6 ∨ q m (d3 (a.castLE (by decide))) = 0 := by
      intro a
      have harc : (q m (d3 (a.castLE (by decide))) - 6).val < 2 := by
        rw [← hqt3]
        fin_cases a
        · exact q_inArc_of_closedArc (by decide) ha0
        · exact q_inArc_of_closedArc (by decide) ha1
        · exact q_inArc_of_closedArc (by decide) ha2
      have hfin : ∀ x : ZMod 7, (x - 6).val < 2 → x = 6 ∨ x = 0 := by decide
      exact hfin _ harc
    have hmod3 : ∀ i : Fin 5, (d3 i : ZMod 7) = (u0 * u : ZMod 7) * 1 := by
      intro i; dsimp only [d3]; push_cast; rw [hmod2 i]; ring
    have hu0u : (u0 * u : ZMod 7) ≠ 0 := by
      have := not_seven_dvd_mul hu0 hu
      exact_mod_cast zmod7_ne_zero_of_not_dvd this
    by_cases h24 : (q m (d3 3) = 2 ∧ q m (d3 4) = 4) ∨ (q m (d3 3) = 4 ∧ q m (d3 4) = 2)
    · -- Multiply all 5 by `3`!
      apply solves5_of_unit (u := 3) (by decide)
      have hb0 : InClosedArc m (3 * t3) (3 * d3 0) 3 := closedArc_mul_nat (k := 3) (L := 1) (by decide) ha0
      have hb1 : InClosedArc m (3 * t3) (3 * d3 1) 3 := closedArc_mul_nat (k := 3) (L := 1) (by decide) ha1
      have hb2 : InClosedArc m (3 * t3) (3 * d3 2) 3 := closedArc_mul_nat (k := 3) (L := 1) (by decide) ha2
      have hq3t : q m (3 * t3) = 4 ∨ q m (3 * t3) = 5 ∨ q m (3 * t3) = 6 := by
        rcases q_mul_three_range m t3 with h | h | h <;> rw [hqt3] at h
        · left; rw [h]; decide
        · right; left; rw [h]; decide
        · right; right; rw [h]; decide
      have hq3_24 : ∀ x : ℤ, (q m x = 2 ∨ q m x = 4) →
          q m (3 * x) = 5 ∨ q m (3 * x) = 6 ∨ q m (3 * x) = 0 ∨ q m (3 * x) = 1 := by
        intro x hx
        rcases hx with h2 | h4 <;> rcases q_mul_three_range m x with h | h | h
        · rw [h2] at h; right; left; rw [h]; decide
        · rw [h2] at h; right; right; left; rw [h]; decide
        · rw [h2] at h; right; right; right; rw [h]; decide
        · rw [h4] at h; left; rw [h]; decide
        · rw [h4] at h; right; left; rw [h]; decide
        · rw [h4] at h; right; right; left; rw [h]; decide
      have hq33 := hq3_24 (d3 3) (h24.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      have hq34 := hq3_24 (d3 4) (h24.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
      have hfin5 : ∀ tq : ZMod 7, (tq = 4 ∨ tq = 5 ∨ tq = 6) →
          ∃ s : ZMod 7, (∀ x : ZMod 7, (x - tq).val < 4 → (x - s).val < 5) ∧
            (∀ x : ZMod 7, (x = 5 ∨ x = 6 ∨ x = 0 ∨ x = 1) → (x - s).val < 5) := by decide
      obtain ⟨s, hs1, hs2⟩ := hfin5 (q m (3 * t3)) hq3t
      obtain ⟨k, hk⟩ := zmod7_rot_5_0_0 s
      apply solves5_of_rot_scaled (by omega : 1 ≤ m) (r := ((3 * (u0 * u) : ℤ) : ZMod 7))
        (zmod7_ne_zero_of_not_dvd (not_seven_dvd_mul (by decide) (not_seven_dvd_mul hu0 hu)))
        (fun _ => 1) (fun i => by push_cast; rw [hmod3 i]; ring)
      refine ⟨k, fun i => ?_⟩
      rw [mul_one]
      fin_cases i
      · exact hk _ (hs1 _ (q_inArc_of_closedArc (by decide) hb0))
      · exact hk _ (hs1 _ (q_inArc_of_closedArc (by decide) hb1))
      · exact hk _ (hs1 _ (q_inArc_of_closedArc (by decide) hb2))
      · exact hk _ (hs2 _ hq33)
      · exact hk _ (hs2 _ hq34)
    · have hfin5 : ∀ a b : ZMod 7, ¬ ((a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2)) →
          ∃ s : ZMod 7, (6 - s).val < 5 ∧ (0 - s).val < 5 ∧ (a - s).val < 5 ∧ (b - s).val < 5 := by
        decide
      obtain ⟨s, hs6, hs0, hsa, hsb⟩ := hfin5 (q m (d3 3)) (q m (d3 4)) h24
      obtain ⟨k, hk⟩ := zmod7_rot_5_0_0 s
      apply solves5_of_rot_scaled (by omega : 1 ≤ m) hu0u (fun _ => 1) hmod3
      refine ⟨k, fun i => ?_⟩
      rw [mul_one]
      fin_cases i
      · have h0 : q m (d3 0) = 6 ∨ q m (d3 0) = 0 := hq_012 0
        rcases h0 with h | h
        · change q m (d3 0) + k ≠ 0 ∧ q m (d3 0) + k ≠ 6; rw [h]; exact hk _ hs6
        · change q m (d3 0) + k ≠ 0 ∧ q m (d3 0) + k ≠ 6; rw [h]; exact hk _ hs0
      · have h1 : q m (d3 1) = 6 ∨ q m (d3 1) = 0 := hq_012 1
        rcases h1 with h | h
        · change q m (d3 1) + k ≠ 0 ∧ q m (d3 1) + k ≠ 6; rw [h]; exact hk _ hs6
        · change q m (d3 1) + k ≠ 0 ∧ q m (d3 1) + k ≠ 6; rw [h]; exact hk _ hs0
      · have h2 : q m (d3 2) = 6 ∨ q m (d3 2) = 0 := hq_012 2
        rcases h2 with h | h
        · change q m (d3 2) + k ≠ 0 ∧ q m (d3 2) + k ≠ 6; rw [h]; exact hk _ hs6
        · change q m (d3 2) + k ≠ 0 ∧ q m (d3 2) + k ≠ 6; rw [h]; exact hk _ hs0
      · exact hk _ hsa
      · exact hk _ hsb
  · -- Subcase B: all pairwise valuations equal `m`, so `M m ∣ d i - d 0` for all `i`!
    have hM_all : ∀ i : Fin 5, M m ∣ d i - d 0 := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp
      · have hge : m ≤ v7 m (d i - d 0) := by
          by_contra hlt'; exact hlt ⟨i, 0, hi, by omega⟩
        exact pow_seven_dvd_of_le_v7 (m := m) hge
    have hq_inj : ∀ i j : Fin 5, i ≠ j → q m (d i) ≠ q m (d j) := by
      intro i j hij
      have hMij : M m ∣ d i - d j := by
        have : d i - d j = (d i - d 0) - (d j - d 0) := by ring
        rw [this]; exact dvd_sub (hM_all i) (hM_all j)
      exact q_inj_of_dvd_M hMij (hdist i j hij)
    have hfin : ∀ x0 x1 x2 x3 x4 : ZMod 7,
        x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 →
        x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
        ∃ u : ZMod 7, u ≠ 0 ∧ ∃ s : ZMod 7,
          (u * (x0 - x0) - s).val < 5 ∧ (u * (x1 - x0) - s).val < 5 ∧
          (u * (x2 - x0) - s).val < 5 ∧ (u * (x3 - x0) - s).val < 5 ∧
          (u * (x4 - x0) - s).val < 5 := by
      -- Only check `x0 = 0` by subtracting `x0`! Wait: `x0 - x0 = 0`, set `y1..y4` nonzero distinct!
      intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      have h4 : ∀ y1 y2 y3 y4 : ZMod 7,
          y1 ≠ 0 → y2 ≠ 0 → y3 ≠ 0 → y4 ≠ 0 →
          y1 ≠ y2 → y1 ≠ y3 → y1 ≠ y4 → y2 ≠ y3 → y2 ≠ y4 → y3 ≠ y4 →
          ∃ u : ZMod 7, u ≠ 0 ∧ ∃ s : ZMod 7,
            (0 - s).val < 5 ∧ (u * y1 - s).val < 5 ∧ (u * y2 - s).val < 5 ∧
            (u * y3 - s).val < 5 ∧ (u * y4 - s).val < 5 := by decide
      obtain ⟨u, hu, s, h0, h1, h2, h3, h4'⟩ := h4 (x1 - x0) (x2 - x0) (x3 - x0) (x4 - x0)
        (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h02.symm)
        (sub_ne_zero.mpr h03.symm) (sub_ne_zero.mpr h04.symm)
        (fun h => h12 (by linear_combination h)) (fun h => h13 (by linear_combination h))
        (fun h => h14 (by linear_combination h)) (fun h => h23 (by linear_combination h))
        (fun h => h24 (by linear_combination h)) (fun h => h34 (by linear_combination h))
      exact ⟨u, hu, s, by simpa using h0, h1, h2, h3, h4'⟩
    obtain ⟨u, hu, s, hs0, hs1, hs2, hs3, hs4⟩ := hfin (q m (d 0)) (q m (d 1)) (q m (d 2))
      (q m (d 3)) (q m (d 4))
      (hq_inj 0 1 (by decide)) (hq_inj 0 2 (by decide)) (hq_inj 0 3 (by decide))
      (hq_inj 0 4 (by decide)) (hq_inj 1 2 (by decide)) (hq_inj 1 3 (by decide))
      (hq_inj 1 4 (by decide)) (hq_inj 2 3 (by decide)) (hq_inj 2 4 (by decide))
      (hq_inj 3 4 (by decide))
    set uZ : ℤ := (u.val : ℤ)
    have huZ : ¬ (7 : ℤ) ∣ uZ := not_dvd_of_zmod7_ne_zero hu
    have hu_cast : (uZ : ZMod 7) = u := by dsimp only [uZ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    apply solves5_of_unit huZ
    obtain ⟨k, hk⟩ := zmod7_rot_5_0_0 (s + q m (uZ * d 0))
    apply solves5_of_rot_scaled (by omega : 1 ≤ m) (r := u) hu (fun _ => 1)
      (fun i => by push_cast; rw [hu_cast, hmod i])
    refine ⟨k, fun i => ?_⟩
    rw [mul_one]
    have hqi : q m (uZ * d i) - (s + q m (uZ * d 0)) = u * (q m (d i) - q m (d 0)) - s := by
      have hdiff := q_mul_sub_of_dvd_M (u := uZ) (hM_all i)
      rw [hu_cast] at hdiff
      linear_combination hdiff
    apply hk
    rw [hqi]
    fin_cases i <;> assumption

/-- Section 6.2: `|A_1| = 4` (`d 0..3` ≡ 1 mod 7, `d 4` ≡ `r4 ∈ {2, 4}` mod 7). -/
lemma case_4_1 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ} {r4 : ZMod 7}
    (hr4 : r4 = 2 ∨ r4 = 4)
    (hmod1 : ∀ i : Fin 4, (d i.castSucc : ZMod 7) = 1)
    (hmod4 : (d 4 : ZMod 7) = r4)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    Solves5 m d := by
  let c4 : Fin 4 → ℤ := fun a => d a.castSucc
  have hc4_dist : ∀ a b : Fin 4, a ≠ b → ¬ N m ∣ c4 a - c4 b :=
    fun a b hab => hdist a.castSucc b.castSucc (fun h => hab (Fin.castSucc_injective 4 h))
  let c_vec : Fin 5 → ZMod 7 := ![1, 1, 1, 1, r4]
  have hc_cast : ∀ a : Fin 4, c_vec a.castSucc = 1 := fun a => by fin_cases a <;> rfl
  have hc_last : c_vec 4 = r4 := rfl
  by_cases hlt : ∃ a b : Fin 4, a ≠ b ∧ v7 m (c4 a - c4 b) < m
  · obtain ⟨p4, u, hu, t, htm, ht0, ht1, ht2⟩ := lem_arc1_of_four hc4_dist hlt
    let p5 : Fin 5 ≃ Fin 5 := liftFin4 p4
    apply solves5_of_perm p5
    apply solves5_of_unit hu
    set d2 : Fin 5 → ℤ := fun i => u * (d ∘ p5) i
    have ht0' : InClosedArc m t (d2 0) 1 := by
      change InClosedArc m t (u * d (liftFin4 p4 (0 : Fin 4).castSucc)) 1
      rw [liftFin4_castSucc]; exact ht0
    have ht1' : InClosedArc m t (d2 1) 1 := by
      change InClosedArc m t (u * d (liftFin4 p4 (1 : Fin 4).castSucc)) 1
      rw [liftFin4_castSucc]; exact ht1
    have ht2' : InClosedArc m t (d2 2) 1 := by
      change InClosedArc m t (u * d (liftFin4 p4 (2 : Fin 4).castSucc)) 1
      rw [liftFin4_castSucc]; exact ht2
    have htm' : t = d2 0 ∨ t = d2 1 ∨ t = d2 2 := by
      have e0 : d2 0 = u * c4 (p4 0) := by
        change u * d (liftFin4 p4 (0 : Fin 4).castSucc) = _; rw [liftFin4_castSucc]
      have e1 : d2 1 = u * c4 (p4 1) := by
        change u * d (liftFin4 p4 (1 : Fin 4).castSucc) = _; rw [liftFin4_castSucc]
      have e2 : d2 2 = u * c4 (p4 2) := by
        change u * d (liftFin4 p4 (2 : Fin 4).castSucc) = _; rw [liftFin4_castSucc]
      rw [e0, e1, e2]; exact htm
    have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
      intro i
      refine Fin.lastCases ?_ (fun a => ?_) i
      · change ((u * d (liftFin4 p4 4) : ℤ) : ZMod 7) = (u : ZMod 7) * c_vec 4
        rw [liftFin4_last, hc_last]; push_cast; rw [hmod4]
      · change ((u * d (liftFin4 p4 a.castSucc) : ℤ) : ZMod 7) = (u : ZMod 7) * c_vec a.castSucc
        rw [liftFin4_castSucc, hc_cast]; push_cast; rw [hmod1 (p4 a)]
    have htmod : (t : ZMod 7) = (u : ZMod 7) := by
      rcases htm' with rfl | rfl | rfl
      · simpa [c_vec] using hmod2 0
      · simpa [c_vec] using hmod2 1
      · simpa [c_vec] using hmod2 2
    have ht7 : ¬ (7 : ℤ) ∣ t := fun hd =>
      zmod7_ne_zero_of_not_dvd hu (by rw [← htmod]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd)
    obtain ⟨k0, hk0⟩ := exists_lam0_set_q (by omega : 1 ≤ m) ht7 6
    set u0 := lamLevel m 0 k0
    have hu0 : ¬ (7 : ℤ) ∣ u0 := not_seven_dvd_lamLevel (by omega) k0
    apply solves5_of_unit hu0
    set d3 : Fin 5 → ℤ := fun i => u0 * d2 i
    set t3 := u0 * t
    have h7sub : ∀ a : Fin 3, (7 : ℤ) ∣ d2 (a.castLE (by decide)) - t := fun a =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp (by
        push_cast; rw [htmod]
        have hm' : (d2 (a.castLE (by decide)) : ZMod 7) = (u : ZMod 7) := by
          fin_cases a
          · simpa [c_vec] using hmod2 0
          · simpa [c_vec] using hmod2 1
          · simpa [c_vec] using hmod2 2
        rw [hm', sub_self])
    have ha0 : InClosedArc m t3 (d3 0) 1 := closedArc_lam0 (by omega) k0 (h7sub 0) ht0'
    have ha1 : InClosedArc m t3 (d3 1) 1 := closedArc_lam0 (by omega) k0 (h7sub 1) ht1'
    have ha2 : InClosedArc m t3 (d3 2) 1 := closedArc_lam0 (by omega) k0 (h7sub 2) ht2'
    have hqt3 : q m t3 = 6 := hk0
    have hq_012 : ∀ a : Fin 3, q m (d3 (a.castLE (by decide))) = 6 ∨ q m (d3 (a.castLE (by decide))) = 0 := by
      intro a
      have harc : (q m (d3 (a.castLE (by decide))) - 6).val < 2 := by
        rw [← hqt3]
        fin_cases a
        · exact q_inArc_of_closedArc (by decide) ha0
        · exact q_inArc_of_closedArc (by decide) ha1
        · exact q_inArc_of_closedArc (by decide) ha2
      have hfin : ∀ x : ZMod 7, (x - 6).val < 2 → x = 6 ∨ x = 0 := by decide
      exact hfin _ harc
    have hmod3 : ∀ i : Fin 5, (d3 i : ZMod 7) = ((u0 * u : ℤ) : ZMod 7) * c_vec i := by
      intro i; dsimp only [d3]; push_cast; rw [hmod2 i]; ring
    have hu0u : ((u0 * u : ℤ) : ZMod 7) ≠ 0 := zmod7_ne_zero_of_not_dvd (not_seven_dvd_mul hu0 hu)
    by_cases h3 : q m (d3 3) = 3
    · -- Multiply all 5 by `2`!
      apply solves5_of_unit (u := 2) (by decide)
      have hb0 : InClosedArc m (2 * t3) (2 * d3 0) 2 := closedArc_mul_nat (k := 2) (L := 1) (by decide) ha0
      have hb1 : InClosedArc m (2 * t3) (2 * d3 1) 2 := closedArc_mul_nat (k := 2) (L := 1) (by decide) ha1
      have hb2 : InClosedArc m (2 * t3) (2 * d3 2) 2 := closedArc_mul_nat (k := 2) (L := 1) (by decide) ha2
      have hq2t : q m (2 * t3) = 5 ∨ q m (2 * t3) = 6 := by
        rcases q_mul_two_range m t3 with h | h <;> rw [hqt3] at h
        · left; rw [h]; decide
        · right; rw [h]; decide
      have hq23 : q m (2 * d3 3) = 6 ∨ q m (2 * d3 3) = 0 := by
        rcases q_mul_two_range m (d3 3) with h | h <;> rw [h3] at h
        · left; rw [h]; decide
        · right; rw [h]; decide
      have hfin4 : ∀ tq : ZMod 7, (tq = 5 ∨ tq = 6) →
          ∃ s : ZMod 7, (∀ x : ZMod 7, (x - tq).val < 3 → (x - s).val < 4) ∧
            (6 - s).val < 4 ∧ (0 - s).val < 4 := by decide
      obtain ⟨s, hs1, hs6, hs0⟩ := hfin4 (q m (2 * t3)) hq2t
      obtain ⟨k, hk1, hk4⟩ := zmod7_rot_4_1 s (q m (2 * d3 4)) r4 hr4
      apply solves5_of_rot_scaled (by omega : 1 ≤ m) (r := ((2 * (u0 * u) : ℤ) : ZMod 7))
        (zmod7_ne_zero_of_not_dvd (not_seven_dvd_mul (by decide) (not_seven_dvd_mul hu0 hu)))
        c_vec (fun i => by
          change ((2 * d3 i : ℤ) : ZMod 7) = _
          rw [Int.cast_mul, hmod3 i]; push_cast; ring)
      refine ⟨k, fun i => ?_⟩
      fin_cases i
      · simpa [c_vec] using hk1 _ (hs1 _ (q_inArc_of_closedArc (by decide) hb0))
      · simpa [c_vec] using hk1 _ (hs1 _ (q_inArc_of_closedArc (by decide) hb1))
      · simpa [c_vec] using hk1 _ (hs1 _ (q_inArc_of_closedArc (by decide) hb2))
      · rcases hq23 with h | h
        · change q m (2 * d3 3) + k * c_vec 3 ≠ 0 ∧ q m (2 * d3 3) + k * c_vec 3 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs6
        · change q m (2 * d3 3) + k * c_vec 3 ≠ 0 ∧ q m (2 * d3 3) + k * c_vec 3 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs0
      · simpa [c_vec] using hk4
    · have hfin4 : ∀ a : ZMod 7, a ≠ 3 →
          ∃ s : ZMod 7, (6 - s).val < 4 ∧ (0 - s).val < 4 ∧ (a - s).val < 4 := by decide
      obtain ⟨s, hs6, hs0, hsa⟩ := hfin4 (q m (d3 3)) h3
      obtain ⟨k, hk1, hk4⟩ := zmod7_rot_4_1 s (q m (d3 4)) r4 hr4
      apply solves5_of_rot_scaled (by omega : 1 ≤ m) hu0u c_vec hmod3
      refine ⟨k, fun i => ?_⟩
      fin_cases i
      · have h0 : q m (d3 0) = 6 ∨ q m (d3 0) = 0 := hq_012 0
        rcases h0 with h | h
        · change q m (d3 0) + k * c_vec 0 ≠ 0 ∧ q m (d3 0) + k * c_vec 0 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs6
        · change q m (d3 0) + k * c_vec 0 ≠ 0 ∧ q m (d3 0) + k * c_vec 0 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs0
      · have h1 : q m (d3 1) = 6 ∨ q m (d3 1) = 0 := hq_012 1
        rcases h1 with h | h
        · change q m (d3 1) + k * c_vec 1 ≠ 0 ∧ q m (d3 1) + k * c_vec 1 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs6
        · change q m (d3 1) + k * c_vec 1 ≠ 0 ∧ q m (d3 1) + k * c_vec 1 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs0
      · have h2 : q m (d3 2) = 6 ∨ q m (d3 2) = 0 := hq_012 2
        rcases h2 with h | h
        · change q m (d3 2) + k * c_vec 2 ≠ 0 ∧ q m (d3 2) + k * c_vec 2 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs6
        · change q m (d3 2) + k * c_vec 2 ≠ 0 ∧ q m (d3 2) + k * c_vec 2 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs0
      · simpa [c_vec] using hk1 _ hsa
      · simpa [c_vec] using hk4
  · -- Subcase B: all pairwise valuations in `A_1` equal `m` (`M m ∣ c4 a - c4 0`)!
    have hM_all : ∀ a : Fin 4, M m ∣ c4 a - c4 0 := by
      intro a
      by_cases ha : a = 0
      · subst ha; simp
      · have hge : m ≤ v7 m (c4 a - c4 0) := by
          by_contra hlt'; exact hlt ⟨a, 0, ha, by omega⟩
        exact pow_seven_dvd_of_le_v7 (m := m) hge
    have hq_inj : ∀ a b : Fin 4, a ≠ b → q m (c4 a) ≠ q m (c4 b) := by
      intro a b hab
      have hMab : M m ∣ c4 a - c4 b := by
        have : c4 a - c4 b = (c4 a - c4 0) - (c4 b - c4 0) := by ring
        rw [this]; exact dvd_sub (hM_all a) (hM_all b)
      exact q_inj_of_dvd_M hMab (hc4_dist a b hab)
    -- Every 4 distinct residues in `ZMod 7` are affinely `{0,1,2,3}` (arc len 4) OR `{0,1,2,4}`!
    have hfin4 : ∀ y1 y2 y3 : ZMod 7,
        y1 ≠ 0 → y2 ≠ 0 → y3 ≠ 0 → y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
        (∃ u : ZMod 7, u ≠ 0 ∧ ∃ s : ZMod 7,
          (0 - s).val < 4 ∧ (u * y1 - s).val < 4 ∧ (u * y2 - s).val < 4 ∧ (u * y3 - s).val < 4) ∨
        (∃ u : ZMod 7, u ≠ 0 ∧ ∃ j0 : Fin 4,
          let f : Fin 4 → ZMod 7 := ![0, y1, y2, y3]
          ∀ a : Fin 4, (u * (f a - f j0)) = 0 ∨ (u * (f a - f j0)) = 1 ∨
            (u * (f a - f j0)) = 2 ∨ (u * (f a - f j0)) = 4) := by decide
    have h4res := hfin4 (q m (c4 1) - q m (c4 0)) (q m (c4 2) - q m (c4 0))
      (q m (c4 3) - q m (c4 0))
      (sub_ne_zero.mpr (hq_inj 1 0 (by decide))) (sub_ne_zero.mpr (hq_inj 2 0 (by decide)))
      (sub_ne_zero.mpr (hq_inj 3 0 (by decide)))
      (fun h => hq_inj 1 2 (by decide) (by linear_combination h))
      (fun h => hq_inj 1 3 (by decide) (by linear_combination h))
      (fun h => hq_inj 2 3 (by decide) (by linear_combination h))
    rcases h4res with ⟨u, hu, s, hs0, hs1, hs2, hs3⟩ | ⟨u, hu, j0, h0124⟩
    · set uZ : ℤ := (u.val : ℤ)
      have huZ : ¬ (7 : ℤ) ∣ uZ := not_dvd_of_zmod7_ne_zero hu
      have hu_cast : (uZ : ZMod 7) = u := by dsimp only [uZ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      apply solves5_of_unit huZ
      obtain ⟨k, hk1, hk4⟩ := zmod7_rot_4_1 (s + q m (uZ * c4 0)) (q m (uZ * d 4)) r4 hr4
      apply solves5_of_rot_scaled (by omega : 1 ≤ m) hu c_vec (fun i => by
        refine Fin.lastCases ?_ (fun a => ?_) i
        · change ((uZ * d 4 : ℤ) : ZMod 7) = u * c_vec 4; rw [hc_last]; push_cast; rw [hu_cast, hmod4]
        · change ((uZ * d a.castSucc : ℤ) : ZMod 7) = u * c_vec a.castSucc; rw [hc_cast]; push_cast; rw [hu_cast, hmod1 a])
      refine ⟨k, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun a => ?_) i
      · change q m (uZ * d 4) + k * c_vec 4 ≠ 0 ∧ _; rw [hc_last]; exact hk4
      · rw [hc_cast, mul_one]
        apply hk1
        have hqi : q m (uZ * c4 a) - (s + q m (uZ * c4 0)) = u * (q m (c4 a) - q m (c4 0)) - s := by
          have hdiff := q_mul_sub_of_dvd_M (u := uZ) (hM_all a)
          rw [hu_cast] at hdiff; linear_combination hdiff
        change (q m (uZ * c4 a) - (s + q m (uZ * c4 0))).val < 4
        rw [hqi]
        fin_cases a
        · simpa using hs0
        · exact hs1
        · exact hs2
        · exact hs3
    · -- `{0, 1, 2, 4}` orbit! Scale by `uZ` and swap `j0` to `0`!
      set uZ : ℤ := (u.val : ℤ)
      have huZ : ¬ (7 : ℤ) ∣ uZ := not_dvd_of_zmod7_ne_zero hu
      have hu_cast : (uZ : ZMod 7) = u := by dsimp only [uZ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      let p4 : Fin 4 ≃ Fin 4 := Equiv.swap 0 j0
      let p5 : Fin 5 ≃ Fin 5 := liftFin4 p4
      apply solves5_of_perm p5
      apply solves5_of_unit huZ
      set d2 : Fin 5 → ℤ := fun i => uZ * (d ∘ p5) i
      have hM2 : ∀ a : Fin 4, M m ∣ d2 a.castSucc - d2 0 := by
        intro a
        change M m ∣ uZ * d (liftFin4 p4 a.castSucc) - uZ * d (liftFin4 p4 (0 : Fin 4).castSucc)
        rw [liftFin4_castSucc, liftFin4_castSucc, ← mul_sub]
        have : c4 (p4 a) - c4 (p4 0) = (c4 (p4 a) - c4 0) - (c4 (p4 0) - c4 0) := by ring
        change M m ∣ uZ * (c4 (p4 a) - c4 (p4 0))
        rw [this]; exact dvd_mul_of_dvd_right (dvd_sub (hM_all _) (hM_all _)) _
      have hq2_0124 : ∀ a : Fin 4,
          q m (d2 a.castSucc - d2 0) = 0 ∨ q m (d2 a.castSucc - d2 0) = 1 ∨
          q m (d2 a.castSucc - d2 0) = 2 ∨ q m (d2 a.castSucc - d2 0) = 4 := by
        intro a
        have hMsub : M m ∣ c4 (p4 a) - c4 j0 := by
          have : c4 (p4 a) - c4 j0 = (c4 (p4 a) - c4 0) - (c4 j0 - c4 0) := by ring
          rw [this]; exact dvd_sub (hM_all _) (hM_all _)
        have hqeq : q m (d2 a.castSucc - d2 0) = u * (q m (c4 (p4 a)) - q m (c4 j0)) := by
          have hp0 : p4 0 = j0 := by simp [p4]
          change q m (uZ * d (liftFin4 p4 a.castSucc) - uZ * d (liftFin4 p4 (0 : Fin 4).castSucc)) = _
          rw [liftFin4_castSucc, liftFin4_castSucc, hp0, ← mul_sub]
          change q m (uZ * (c4 (p4 a) - c4 j0)) = _
          rw [q_mul_exact m uZ hMsub, hu_cast, q_sub_of_dvd_M hMsub]
        rw [hqeq]
        have hfa := h0124 (p4 a)
        have hf_eq : ∀ b : Fin 4,
            (![0, q m (c4 1) - q m (c4 0), q m (c4 2) - q m (c4 0), q m (c4 3) - q m (c4 0)] : Fin 4 → ZMod 7) b =
            q m (c4 b) - q m (c4 0) := by intro b; fin_cases b <;> simp
        rw [hf_eq (p4 a), hf_eq j0] at hfa
        have hsub : (q m (c4 (p4 a)) - q m (c4 0)) - (q m (c4 j0) - q m (c4 0)) =
            q m (c4 (p4 a)) - q m (c4 j0) := by ring
        rwa [hsub] at hfa
      have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = u * c_vec i := by
        intro i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · change ((uZ * d (liftFin4 p4 4) : ℤ) : ZMod 7) = u * c_vec 4
          rw [liftFin4_last, hc_last]; push_cast; rw [hu_cast, hmod4]
        · change ((uZ * d (liftFin4 p4 a.castSucc) : ℤ) : ZMod 7) = u * c_vec a.castSucc
          rw [liftFin4_castSucc, hc_cast]; push_cast; rw [hu_cast, hmod1 (p4 a)]
      have hnd0 : ¬ (7 : ℤ) ∣ d2 0 := fun hd =>
        hu (by have := hmod2 0; simp [c_vec] at this; rw [← this]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd)
      have hnd4 : ¬ (7 : ℤ) ∣ d2 4 := fun hd => by
        have h0 : (d2 4 : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
        rw [hmod2 4, hc_last] at h0
        have hmul0 : ∀ a b : ZMod 7, a * b = 0 → a = 0 ∨ b = 0 := by decide
        rcases hmul0 u r4 h0 with h | h
        · exact hu h
        · rcases hr4 with h2 | h4
          · rw [h2] at h; exact absurd h (by decide)
          · rw [h4] at h; exact absurd h (by decide)
      -- Split on `r4 = 4` vs `r4 = 2`!
      rcases hr4 with rfl | rfl
      · -- `r4 = 2`: `2 * d2 0 - d2 4 ≡ 0 (mod 7)`
        have hv1 : 1 ≤ v7 m (2 * d2 0 - d2 4) := v7_pos_of_zmod7_zero (by omega) (by
          push_cast; rw [hmod2 0, hmod2 4]; simp [c_vec]; ring)
        by_cases hbad : M m ∣ 2 * d2 0 - d2 4 ∧ q m (2 * d2 0 - d2 4) = 3
        · -- Multiply all 5 by `2`! `2 * {0, 1, 2, 4} = {0, 1, 2, 4}` and `q = 2 * 3 = 6`!
          apply solves5_of_unit (u := 2) (by decide)
          have hMbad2 : M m ∣ 2 * (2 * d2 0) - 2 * d2 4 := by
            rw [show 2 * (2 * d2 0) - 2 * d2 4 = 2 * (2 * d2 0 - d2 4) by ring]
            exact dvd_mul_of_dvd_right hbad.1 2
          have hqbad2 : q m (2 * (2 * d2 0) - 2 * d2 4) = 6 := by
            rw [show 2 * (2 * d2 0) - 2 * d2 4 = 2 * (2 * d2 0 - d2 4) by ring,
              q_mul_exact m 2 hbad.1, hbad.2]; decide
          obtain ⟨k1, hk1⟩ := lem_m2_dvd hm (not_seven_dvd_mul (by decide) hnd0) hMbad2 0 (Or.inl rfl)
          set v := lamLevel m 1 k1
          have hv : ¬ (7 : ℤ) ∣ v := not_seven_dvd_lamLevel (by omega) k1
          apply solves5_of_unit hv
          have hq_204 : 2 * q m (v * (2 * d2 0)) - q m (v * (2 * d2 4)) = 6 := by
            rw [hk1, hqbad2, sub_zero]
          obtain ⟨k, hk_a1, hk_a2⟩ := zmod7_rot_5_1_0 (q m (v * (2 * d2 0))) (q m (v * (2 * d2 4)))
            ⟨by rw [hq_204]; decide, by rw [hq_204]; decide⟩
          apply solves5_of_rot_scaled (by omega : 1 ≤ m)
            (r := (v : ZMod 7) * 2 * u) (by
              have h1 : (v : ZMod 7) ≠ 0 := zmod7_ne_zero_of_not_dvd hv
              have h2 : (2 : ZMod 7) ≠ 0 := by decide
              exact zmod7_mul_ne_zero (zmod7_mul_ne_zero h1 h2) hu)
            c_vec (fun i => by push_cast; rw [hmod2 i]; ring)
          refine ⟨k, fun i => ?_⟩
          refine Fin.lastCases ?_ (fun a => ?_) i
          · change q m (v * (2 * d2 4)) + k * c_vec 4 ≠ 0 ∧ _; rw [hc_last]; exact hk_a2
          · rw [hc_cast, mul_one]
            apply hk_a1
            have hMva : M m ∣ v * (2 * d2 a.castSucc) - v * (2 * d2 0) := by
              rw [show v * (2 * d2 a.castSucc) - v * (2 * d2 0) = v * (2 * (d2 a.castSucc - d2 0)) by ring]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hM2 a) 2) v
            have hfix : (v * (2 * (d2 a.castSucc - d2 0))) % N m = (2 * (d2 a.castSucc - d2 0)) % N m :=
              lamLevel_emod_of_dvd_succ (by omega) k1
                (dvd_trans (pow_dvd_pow (7 : ℤ) hm) (dvd_mul_of_dvd_right (hM2 a) 2))
            have hqd : q m (v * (2 * d2 a.castSucc)) - q m (v * (2 * d2 0)) =
                2 * q m (d2 a.castSucc - d2 0) := by
              rw [q_sub_of_dvd_M hMva,
                show v * (2 * d2 a.castSucc) - v * (2 * d2 0) = v * (2 * (d2 a.castSucc - d2 0)) by ring,
                ← q_emod_N, hfix, q_emod_N, q_mul_exact m 2 (hM2 a)]; norm_num
            rw [hqd]
            rcases hq2_0124 a with h | h | h | h <;> (rw [h]; decide)
        · -- `lem_m2_avoid` avoids `{2, 3}`!
          have hX : InArc7 ({2, 3} : Finset (ZMod 7)) 4 := ⟨2, by decide⟩
          have hnot : M m ∣ 2 * d2 0 - d2 4 →
              q m (2 * d2 0 - d2 4) ∉ ({2, 3} : Finset (ZMod 7)) ∨
              q m (2 * d2 0 - d2 4) - 1 ∉ ({2, 3} : Finset (ZMod 7)) := by
            intro hM; have hne : q m (2 * d2 0 - d2 4) ≠ 3 := fun h3 => hbad ⟨hM, h3⟩
            have hfin : ∀ z : ZMod 7, z ≠ 3 →
                z ∉ ({2, 3} : Finset (ZMod 7)) ∨ z - 1 ∉ ({2, 3} : Finset (ZMod 7)) := by decide
            exact hfin _ hne
          obtain ⟨v, hv, hvfix, hv_ok⟩ := lem_m2_avoid hm hnd0 hv1 {2, 3} hX hnot
          apply solves5_of_unit hv
          have hne2 : 2 * q m (v * d2 0) - q m (v * d2 4) ≠ 2 := fun h => hv_ok (by simp [h])
          have hne3 : 2 * q m (v * d2 0) - q m (v * d2 4) ≠ 3 := fun h => hv_ok (by simp [h])
          obtain ⟨k, hk_a1, hk_a2⟩ := zmod7_rot_5_1_0 (q m (v * d2 0)) (q m (v * d2 4)) ⟨hne2, hne3⟩
          apply solves5_of_rot_scaled (by omega : 1 ≤ m)
            (zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hv) hu) c_vec
            (fun i => by push_cast; rw [hmod2 i]; ring)
          refine ⟨k, fun i => ?_⟩
          refine Fin.lastCases ?_ (fun a => ?_) i
          · change q m (v * d2 4) + k * c_vec 4 ≠ 0 ∧ _; rw [hc_last]; exact hk_a2
          · rw [hc_cast, mul_one]
            apply hk_a1
            have hMva : M m ∣ v * d2 a.castSucc - v * d2 0 := by
              rw [← mul_sub]; exact dvd_mul_of_dvd_right (hM2 a) v
            have hqd : q m (v * d2 a.castSucc) - q m (v * d2 0) = q m (d2 a.castSucc - d2 0) := by
              rw [q_sub_of_dvd_M hMva, ← mul_sub, ← q_emod_N, hvfix _ (hM2 a), q_emod_N]
            rw [hqd]
            rcases hq2_0124 a with h | h | h | h <;> (rw [h]; decide)
      · -- `r4 = 4`: `2 * d2 4 - d2 0 ≡ 0 (mod 7)`, `lem_m2_avoid` avoids `{4, 6}` with 0 exceptions!
        have hv1 : 1 ≤ v7 m (2 * d2 4 - d2 0) := v7_pos_of_zmod7_zero (by omega) (by
          push_cast; rw [hmod2 4, hmod2 0]; simp [c_vec]; ring_nf
          have h7 : (7 : ZMod 7) = 0 := by decide
          rw [h7, mul_zero])
        have hX : InArc7 ({4, 6} : Finset (ZMod 7)) 4 := ⟨4, by decide⟩
        have hnot : M m ∣ 2 * d2 4 - d2 0 →
            q m (2 * d2 4 - d2 0) ∉ ({4, 6} : Finset (ZMod 7)) ∨
            q m (2 * d2 4 - d2 0) - 1 ∉ ({4, 6} : Finset (ZMod 7)) := by
          intro _
          have hfin : ∀ z : ZMod 7,
              z ∉ ({4, 6} : Finset (ZMod 7)) ∨ z - 1 ∉ ({4, 6} : Finset (ZMod 7)) := by decide
          exact hfin _
        obtain ⟨v, hv, hvfix, hv_ok⟩ := lem_m2_avoid hm hnd4 hv1 {4, 6} hX hnot
        apply solves5_of_unit hv
        have hne4 : 2 * q m (v * d2 4) - q m (v * d2 0) ≠ 4 := fun h => hv_ok (by simp [h])
        have hne6 : 2 * q m (v * d2 4) - q m (v * d2 0) ≠ 6 := fun h => hv_ok (by simp [h])
        obtain ⟨k, hk_a1, hk_a4⟩ := zmod7_rot_5_0_1 (q m (v * d2 0)) (q m (v * d2 4)) ⟨hne4, hne6⟩
        apply solves5_of_rot_scaled (by omega : 1 ≤ m)
          (zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hv) hu) c_vec
          (fun i => by push_cast; rw [hmod2 i]; ring)
        refine ⟨k, fun i => ?_⟩
        refine Fin.lastCases ?_ (fun a => ?_) i
        · change q m (v * d2 4) + k * c_vec 4 ≠ 0 ∧ _; rw [hc_last]; exact hk_a4
        · rw [hc_cast, mul_one]
          apply hk_a1
          have hMva : M m ∣ v * d2 a.castSucc - v * d2 0 := by
            rw [← mul_sub]; exact dvd_mul_of_dvd_right (hM2 a) v
          have hqd : q m (v * d2 a.castSucc) - q m (v * d2 0) = q m (d2 a.castSucc - d2 0) := by
            rw [q_sub_of_dvd_M hMva, ← mul_sub, ← q_emod_N, hvfix _ (hM2 a), q_emod_N]
          rw [hqd]
          rcases hq2_0124 a with h | h | h | h <;> (rw [h]; decide)

private lemma zmod7_case_311_eqv (u0' d1' d2' : ZMod 7)
    (hd : (d1' = 0 ∨ d1' = 1) ∧ (d2' = 0 ∨ d2' = 1)) :
    (∃ a : ZMod 7,
      let b := 3 * a + u0'; let c := 2 * a + u0' - d1'
      (a = 0 ∨ a = 6) ∧ (b = 0 ∨ b = 6) ∧ (c = 0 ∨ c = 6)) ∨
    (∃ a : ZMod 7,
      let b := 3 * a + u0'; let c := 2 * a + u0' - d1'; let e := b + d2'
      (a = 0 ∨ a = 1 ∨ a = 5 ∨ a = 6) ∧ (b = 0 ∨ b = 1 ∨ b = 5 ∨ b = 6) ∧
      (c = 0 ∨ c = 1 ∨ c = 5 ∨ c = 6) ∧ (e = 0 ∨ e = 6)) ∨
    (∃ a : ZMod 7,
      let b := 3 * a + u0'; let c := 2 * a + u0' - d1'; let e := b + d2'
      (a = 0 ∨ a = 3 ∨ a = 6) ∧ (b = 0 ∨ b = 3 ∨ b = 6) ∧
      (c = 0 ∨ c = 3 ∨ c = 6) ∧ e = 3) := by
  rcases hd with ⟨rfl | rfl, rfl | rfl⟩ <;> fin_cases u0' <;> decide

/-- Section 6.3: `|A_1| = 3, |A_2| = 1, |A_4| = 1` (`d 0..2` ≡ 1, `d 3` ≡ 2, `d 4` ≡ 4 mod 7). -/
lemma case_3_1_1 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod1 : ∀ i : Fin 3, (d (i.castLE (by decide)) : ZMod 7) = 1)
    (hmod3 : (d 3 : ZMod 7) = 2)
    (hmod4 : (d 4 : ZMod 7) = 4)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    Solves5 m d := by
  let c_vec : Fin 5 → ZMod 7 := ![1, 1, 1, 2, 4]
  set e45 := 2 * d 3 - d 4
  have he45_pos : 1 ≤ v7 m e45 := v7_pos_of_zmod7_zero (by omega) (by
    dsimp only [e45]; push_cast; rw [hmod3, hmod4]; decide)
  let s : ZMod 7 := if v7 m e45 ≤ m then r7 m e45 else 1
  have hs : s ≠ 0 := by
    dsimp only [s]; split_ifs with h
    · exact r7_ne_zero h
    · decide
  let b3 : Fin 3 → ℤ := fun a => d (a.castLE (by decide))
  have hb3_dist : ∀ a b : Fin 3, a ≠ b → ¬ N m ∣ b3 a - b3 b := by
    intro a b hab
    exact hdist _ _ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
  obtain ⟨p3, hcase⟩ := lem_n3 hb3_dist s hs
  let p5 : Fin 5 ≃ Fin 5 := liftFin3 p3
  apply solves5_of_perm p5
  set d1 : Fin 5 → ℤ := d ∘ p5
  have hmod1' : ∀ i : Fin 5, (d1 i : ZMod 7) = c_vec i := by
    intro i; fin_cases i
    · change (d (liftFin3 p3 ((0 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [liftFin3_lt]; exact hmod1 (p3 0)
    · change (d (liftFin3 p3 ((1 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [liftFin3_lt]; exact hmod1 (p3 1)
    · change (d (liftFin3 p3 ((2 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [liftFin3_lt]; exact hmod1 (p3 2)
    · change (d (liftFin3 p3 3) : ZMod 7) = 2; rw [liftFin3_3]; exact hmod3
    · change (d (liftFin3 p3 4) : ZMod 7) = 4; rw [liftFin3_4]; exact hmod4
  have hdist1 : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d1 i - d1 j :=
    fun i j hij => hdist (p5 i) (p5 j) (fun h => hij (p5.injective h))
  have hd10 : d1 0 = b3 (p3 0) := by
    change d (liftFin3 p3 ((0 : Fin 3).castLE (by decide))) = _; rw [liftFin3_lt]
  have hd11 : d1 1 = b3 (p3 1) := by
    change d (liftFin3 p3 ((1 : Fin 3).castLE (by decide))) = _; rw [liftFin3_lt]
  have hd12 : d1 2 = b3 (p3 2) := by
    change d (liftFin3 p3 ((2 : Fin 3).castLE (by decide))) = _; rw [liftFin3_lt]
  have hd13 : d1 3 = d 3 := by change d (liftFin3 p3 3) = _; rw [liftFin3_3]
  have hd14 : d1 4 = d 4 := by change d (liftFin3 p3 4) = _; rw [liftFin3_4]
  have he45_eq : 2 * d1 3 - d1 4 = e45 := by rw [hd13, hd14]
  have hv13_le : v7 m (d1 0 - d1 2) ≤ m := (v7_le_m_iff m _).mpr (hdist1 0 2 (by decide))
  have hv23_le : v7 m (d1 1 - d1 2) ≤ m := (v7_le_m_iff m _).mpr (hdist1 1 2 (by decide))
  have hnd2 : ¬ (7 : ℤ) ∣ d1 2 := fun hd => by
    have := hmod1' 2; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd] at this; exact absurd this (by decide)
  have hnd3 : ¬ (7 : ℤ) ∣ d1 3 := fun hd => by
    have := hmod1' 3; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd] at this; exact absurd this (by decide)
  -- Helper: given `InClosedArc m t (u * d1 a) 1` for `a = 0, 1, 2`, close via `zmod7_rot_2_1_1`!
  have hclose_arc1 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t : ℤ,
      InClosedArc m t (u * d1 0) 1 → InClosedArc m t (u * d1 1) 1 → InClosedArc m t (u * d1 2) 1 →
      Solves5 m d1 := by
    intro u hu t h0 h1 h2
    apply solves5_of_unit hu
    obtain ⟨k, hk1, hk3, hk4⟩ := zmod7_rot_2_1_1 (q m t) (q m (u * d1 3)) (q m (u * d1 4))
    apply solves5_of_rot_scaled (by omega : 1 ≤ m) (zmod7_ne_zero_of_not_dvd hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h0)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h1)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h2)
    · simpa [c_vec] using hk3
    · simpa [c_vec] using hk4
  -- Helper: given `InClosedArc m t (u * d1 a) 2` for `a = 0, 1, 2` AND `2*q(u*d1 3) - q(u*d1 4) ∉ {2, 4}`, close via `zmod7_rot_3_1_1`!
  have hclose_arc2 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t : ℤ,
      InClosedArc m t (u * d1 0) 2 → InClosedArc m t (u * d1 1) 2 → InClosedArc m t (u * d1 2) 2 →
      2 * q m (u * d1 3) - q m (u * d1 4) ≠ 2 → 2 * q m (u * d1 3) - q m (u * d1 4) ≠ 4 →
      Solves5 m d1 := by
    intro u hu t h0 h1 h2 hne2 hne4
    apply solves5_of_unit hu
    obtain ⟨k, hk1, hk3, hk4⟩ := zmod7_rot_3_1_1 (q m t) (q m (u * d1 3)) (q m (u * d1 4)) ⟨hne2, hne4⟩
    apply solves5_of_rot_scaled (by omega : 1 ≤ m) (zmod7_ne_zero_of_not_dvd hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h0)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h1)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h2)
    · simpa [c_vec] using hk3
    · simpa [c_vec] using hk4
  -- Helper: `q m (u * e45) ∈ {0, 6}` or `(M m ∣ u * e45 ∧ q m (u * e45) = 1)` implies `2*q3 - q4 ∉ {2, 4}`!
  have hbad24_of_q : ∀ u : ℤ,
      (q m (u * e45) = 0 ∨ q m (u * e45) = 6 ∨ (M m ∣ u * e45 ∧ q m (u * e45) = 1)) →
      2 * q m (u * d1 3) - q m (u * d1 4) ≠ 2 ∧ 2 * q m (u * d1 3) - q m (u * d1 4) ≠ 4 := by
    intro u hq
    have hmul : 2 * (u * d1 3) - u * d1 4 = u * e45 := by rw [← he45_eq]; ring
    rcases hq with h0 | h6 | ⟨hM, h1⟩
    · have hr := q_two_sub_range m (u * d1 3) (u * d1 4)
      rw [hmul, h0] at hr
      rcases hr with h | h | h <;> (rw [h]; decide)
    · have hr := q_two_sub_range m (u * d1 3) (u * d1 4)
      rw [hmul, h6] at hr
      rcases hr with h | h | h <;> (rw [h]; decide)
    · have hM' : M m ∣ 2 * (u * d1 3) - u * d1 4 := by rwa [hmul]
      have h2 := q_two_sub_of_dvd_M hM'
      rw [hmul, h1] at h2
      split_ifs at h2 <;> (rw [h2]; decide)
  rw [← hd10, ← hd11, ← hd12] at hcase
  rcases hcase with hdiff | ⟨hveq, hr2⟩ | ⟨hveq, hr3, hrs⟩
  · -- Branch 1: `v7(d1 1 - d1 2) < v7(d1 0 - d1 2)`
    obtain ⟨u, hu, t, _, h0, h1, h2⟩ := lem_b3_diff_val hv13_le hdiff
    exact hclose_arc1 u hu t h0 h1 h2
  · -- Branch 2: `v7(d1 0 - d1 2) = v7(d1 1 - d1 2) = h`, `r7(d1 0 - d1 2) = 2 * r7(d1 1 - d1 2)`
    set h := v7 m (d1 1 - d1 2)
    by_cases hlt : h < m
    · obtain ⟨u, hu, t, _, h0, h1, h2⟩ := lem_b3_ratio2 hlt rfl hveq hr2
      exact hclose_arc1 u hu t h1 h0 h2
    · -- `h = m`: scale so `e23 = M m, e13 = 2 * M m`, then `lem_m2_avoid` avoids `{2, 4}`!
      have heq_m : h = m := by omega
      obtain ⟨u, hu, hqu⟩ := exists_unit_set_q_exact heq_m (by decide : (1 : ZMod 7) ≠ 0)
      have hM1 : M m ∣ u * (d1 1 - d1 2) := dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hM0 : M m ∣ u * (d1 0 - d1 2) := dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hq0 : q m (u * (d1 0 - d1 2)) = 2 := by
        have hv0 : v7 m (u * (d1 0 - d1 2)) = m := by rw [v7_mul_unit hu]; omega
        have hv1 : v7 m (u * (d1 1 - d1 2)) = m := by rw [v7_mul_unit hu]; omega
        have hreq : r7 m (u * (d1 0 - d1 2)) = 2 * r7 m (u * (d1 1 - d1 2)) := by
          rw [r7_mul_unit hu, r7_mul_unit hu, hr2]; ring
        rw [q_eq_r7_of_v7_eq_m hv0, hreq, ← q_eq_r7_of_v7_eq_m hv1, hqu]; decide
      have hv45' : 1 ≤ v7 m (2 * (u * d1 3) - u * d1 4) := by
        rw [show 2 * (u * d1 3) - u * d1 4 = u * e45 by rw [← he45_eq]; ring, v7_mul_unit hu]
        exact he45_pos
      have hX : InArc7 ({2, 4} : Finset (ZMod 7)) 4 := ⟨2, by decide⟩
      have hnot : M m ∣ 2 * (u * d1 3) - u * d1 4 →
          q m (2 * (u * d1 3) - u * d1 4) ∉ ({2, 4} : Finset (ZMod 7)) ∨
          q m (2 * (u * d1 3) - u * d1 4) - 1 ∉ ({2, 4} : Finset (ZMod 7)) := by
        intro _
        have hfin : ∀ z : ZMod 7, z ∉ ({2, 4} : Finset (ZMod 7)) ∨ z - 1 ∉ ({2, 4} : Finset (ZMod 7)) := by decide
        exact hfin _
      obtain ⟨v, hv, hvfix, hv_ok⟩ := lem_m2_avoid hm (not_seven_dvd_mul hu hnd3) hv45' {2, 4} hX hnot
      have hne2 : 2 * q m ((v * u) * d1 3) - q m ((v * u) * d1 4) ≠ 2 := by
        simpa [mul_assoc] using fun h => hv_ok (by simp [h])
      have hne4 : 2 * q m ((v * u) * d1 3) - q m ((v * u) * d1 4) ≠ 4 := by
        simpa [mul_assoc] using fun h => hv_ok (by simp [h])
      -- `InClosedArc m (v * u * d1 2) (v * u * d1 a) 2` for `a = 0, 1, 2`!
      have hMvu1 : (v * u * d1 1 - v * u * d1 2) % N m = M m := by
        rw [show v * u * d1 1 - v * u * d1 2 = v * (u * (d1 1 - d1 2)) by ring, hvfix _ hM1]
        have hmod := emod_N_eq m (u * (d1 1 - d1 2))
        have hqn : qNat m (u * (d1 1 - d1 2)) = 1 := by rw [← q_val, hqu]; rfl
        have hfr : frac m (u * (d1 1 - d1 2)) = 0 := (frac_eq_zero_iff m _).mpr hM1
        rw [hqn, hfr] at hmod; norm_num at hmod; exact hmod
      have hMvu0 : (v * u * d1 0 - v * u * d1 2) % N m = 2 * M m := by
        rw [show v * u * d1 0 - v * u * d1 2 = v * (u * (d1 0 - d1 2)) by ring, hvfix _ hM0]
        have hmod := emod_N_eq m (u * (d1 0 - d1 2))
        have hqn : qNat m (u * (d1 0 - d1 2)) = 2 := by rw [← q_val, hq0]; rfl
        have hfr : frac m (u * (d1 0 - d1 2)) = 0 := (frac_eq_zero_iff m _).mpr hM0
        rw [hqn, hfr] at hmod; norm_num at hmod; exact hmod
      apply hclose_arc2 (v * u) (not_seven_dvd_mul hv hu) (v * u * d1 2)
      · unfold InClosedArc; rw [hMvu0]; simp
      · unfold InClosedArc; rw [hMvu1]; simp only [Nat.cast_ofNat]; linarith [M_pos m]
      · unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [M_pos m]
      · exact hne2
      · exact hne4
  · -- Branch 3: `v7(d1 0 - d1 2) = v7(d1 1 - d1 2) = h`, `r7(d1 0 - d1 2) = 3 * r7(d1 1 - d1 2)`, `r7(d1 0 - d1 2) = ±s`
    set h := v7 m (d1 1 - d1 2)
    by_cases hlt : h < m
    · -- Subbranch 3a: `h < m`! Compare `v7 m e45` with `h`!
      by_cases hlt_e : v7 m e45 < h
      · -- `v7 e45 < h < m`: first `lem_b3_ratio3` (at `h`), then `lamLevel m (v7 e45)` sets `q(e45) = 0`!
        obtain ⟨k1, _, t1, ha1, ha0, ha2⟩ := lem_b3_ratio3 hlt rfl hveq hr3
        set u1 := lamLevel m h k1
        have hu1 : ¬ (7 : ℤ) ∣ u1 := not_seven_dvd_lamLevel hlt k1
        have hve1 : v7 m (u1 * e45) = v7 m e45 := v7_mul_unit hu1
        obtain ⟨k2, hk2⟩ := exists_lamLevel_set_q (by omega : v7 m e45 < m) hve1 0
        set u2 := lamLevel m (v7 m e45) k2
        have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel (by omega) k2
        -- Notice `u2` fixes `u1 * (d1 a - d1 b)` mod `N m` since `7^(v7 e45 + 1) ∣ 7^h ∣ (d1 a - d1 b)`!
        have hfix_sub : ∀ x y : ℤ, (7 : ℤ) ^ h ∣ x - y →
            InClosedArc m y x 2 → InClosedArc m (u2 * y) (u2 * x) 2 := by
          intro x y hd harc
          unfold InClosedArc at harc ⊢
          rw [← mul_sub, lamLevel_emod_of_dvd_succ (by omega : v7 m e45 < m) k2
            (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega : v7 m e45 + 1 ≤ h)) hd)]
          exact harc
        -- Also `t1` satisfies `7^h ∣ u1 * d1 a - t1`? Actually we know `t1 ∈ {u1*d1 1, u1*d1 0, u1*d1 2}`?
        -- Wait: we only need `q(u2*u1*(d1 a - d1 b)) = q(u1*(d1 a - d1 b))`! Even easier: `closedArc` directly via `u2` preserving pairwise diffs!
        have hpd : ∀ a b : Fin 3, (7 : ℤ) ^ h ∣ u1 * d1 (a.castLE (by decide)) - u1 * d1 (b.castLE (by decide)) := by
          intro a b
          rw [← mul_sub]; apply dvd_mul_of_dvd_right
          have h02 : (7 : ℤ) ^ h ∣ d1 0 - d1 2 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
          have h12 : (7 : ℤ) ^ h ∣ d1 1 - d1 2 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
          have h01 : (7 : ℤ) ^ h ∣ d1 0 - d1 1 := by
            have : d1 0 - d1 1 = (d1 0 - d1 2) - (d1 1 - d1 2) := by ring
            rw [this]; exact dvd_sub h02 h12
          fin_cases a <;> fin_cases b
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 0; simp
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 1; exact h01
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 2; exact h02
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 0; rw [show d1 1 - d1 0 = -(d1 0 - d1 1) by ring]; exact dvd_neg.mpr h01
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 1; simp
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 2; exact h12
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 0; rw [show d1 2 - d1 0 = -(d1 0 - d1 2) by ring]; exact dvd_neg.mpr h02
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 1; rw [show d1 2 - d1 1 = -(d1 1 - d1 2) by ring]; exact dvd_neg.mpr h12
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 2; simp
        -- Wait: `u2` fixes `u1 * d1 a - u1 * d1 b` mod `N m`, so `t1`'s role is preserved by shifting `t2`!
        -- Actually let's just check: for any `x, y` in `InClosedArc m t1 _ 2`, `InClosedArc m y x 2 ∨ InClosedArc m x y 2`!
        have hpair : ∀ x y : ℤ, InClosedArc m t1 x 2 → InClosedArc m t1 y 2 →
            InClosedArc m y x 2 ∨ InClosedArc m x y 2 := by
          intro x y hx hy
          unfold InClosedArc at hx hy ⊢
          simp only [Nat.cast_ofNat] at hx hy ⊢
          set dx := (x - t1) % N m; set dy := (y - t1) % N m
          have hdx0 : 0 ≤ dx := Int.emod_nonneg _ (N_ne_zero m)
          have hdy0 : 0 ≤ dy := Int.emod_nonneg _ (N_ne_zero m)
          have hN := N_eq m; have hM := M_pos m
          by_cases hle : dy ≤ dx
          · left
            have h1 : (x - y) % N m = (dx - dy) % N m := by
              rw [show x - y = (x - t1) - (y - t1) by ring, Int.sub_emod]
            rw [h1, Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
          · right
            have h1 : (y - x) % N m = (dy - dx) % N m := by
              rw [show y - x = (y - t1) - (x - t1) by ring, Int.sub_emod]
            rw [h1, Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
        have h01 := (hpair _ _ ha0 ha1).imp (hfix_sub _ _ (hpd 0 1)) (hfix_sub _ _ (hpd 1 0))
        have h02 := (hpair _ _ ha0 ha2).imp (hfix_sub _ _ (hpd 0 2)) (hfix_sub _ _ (hpd 2 0))
        have h12 := (hpair _ _ ha1 ha2).imp (hfix_sub _ _ (hpd 1 2)) (hfix_sub _ _ (hpd 2 1))
        obtain ⟨t2, _, hb0, hb1, hb2⟩ := closedArc_of_three_pairs (L := 2) (by decide) h01.symm h02.symm h12.symm
        have ⟨hne2, hne4⟩ := hbad24_of_q (u2 * u1) (Or.inl (by rw [mul_assoc]; exact hk2))
        exact hclose_arc2 (u2 * u1) (not_seven_dvd_mul hu2 hu1) t2
          (by simpa [mul_assoc] using hb0) (by simpa [mul_assoc] using hb1)
          (by simpa [mul_assoc] using hb2) hne2 hne4
      · by_cases hgt_e : h < v7 m e45
        · -- `h < v7 e45`: first `set_e_zero_or_M e45`, then `lem_b3_ratio3` (at `h`, fixing `u1 * e45` mod `N m`!)
          obtain ⟨u1, hu1, hqu1⟩ := set_e_zero_or_M (m := m) e45
          have hv1' : v7 m (u1 * d1 1 - u1 * d1 2) = h := by rw [← mul_sub, v7_mul_unit hu1]
          have hv0' : v7 m (u1 * d1 0 - u1 * d1 2) = h := by rw [← mul_sub, v7_mul_unit hu1]; exact hveq
          have hr3' : r7 m (u1 * d1 0 - u1 * d1 2) = 3 * r7 m (u1 * d1 1 - u1 * d1 2) := by
            rw [← mul_sub, ← mul_sub, r7_mul_unit hu1, r7_mul_unit hu1, hr3]; ring
          obtain ⟨k2, _, t2, hb1, hb0, hb2⟩ := lem_b3_ratio3 hlt hv1' hv0' hr3'
          set u2 := lamLevel m h k2
          have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel hlt k2
          have he45_fix : (u2 * (u1 * e45)) % N m = (u1 * e45) % N m :=
            lamLevel_emod_of_dvd_succ hlt k2
              (dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u1)
          have hqu2 : q m ((u2 * u1) * e45) = 0 ∨ (M m ∣ (u2 * u1) * e45 ∧ q m ((u2 * u1) * e45) = 1) := by
            rcases hqu1 with h0 | ⟨hM, h1⟩
            · left; rw [mul_assoc, ← q_emod_N, he45_fix, q_emod_N]; exact h0
            · right; refine ⟨by rw [mul_assoc]; exact dvd_mul_of_dvd_right hM u2, ?_⟩
              rw [mul_assoc, ← q_emod_N, he45_fix, q_emod_N]; exact h1
          have ⟨hne2, hne4⟩ := hbad24_of_q (u2 * u1) (hqu2.elim Or.inl (fun h => Or.inr (Or.inr h)))
          exact hclose_arc2 (u2 * u1) (not_seven_dvd_mul hu2 hu1) t2
            (by simpa [mul_assoc] using hb0) (by simpa [mul_assoc] using hb1)
            (by simpa [mul_assoc] using hb2) hne2 hne4
        · -- `v7 m e45 = h < m`! `r7(d1 0 - d1 2) = ±r7(e45)`!
          have hve_eq : v7 m e45 = h := by omega
          have hs_eq : s = r7 m e45 := by dsimp only [s]; rw [if_pos (by omega)]
          rw [hs_eq] at hrs
          set σ : ℤ := if r7 m (d1 0 - d1 2) = r7 m e45 then 1 else -1
          have hσ_r : r7 m (σ * e45) = r7 m (d1 0 - d1 2) := by
            dsimp only [σ]; split_ifs with h1
            · rw [one_mul, h1]
            · rw [neg_one_mul, r7_neg]
              rcases hrs with h | h
              · exact absurd h h1
              · exact h.symm
          set f := σ * e45 - (d1 0 - d1 2)
          have hf_gt : h < v7 m f := by
            have hp1 : (7 : ℤ) ^ h ∣ σ * e45 :=
              dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) σ
            have hp2 : (7 : ℤ) ^ h ∣ d1 0 - d1 2 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
            have h7div : (7 : ℤ) ∣ (σ * e45) / (7 : ℤ) ^ h - (d1 0 - d1 2) / (7 : ℤ) ^ h := by
              have hcast : (((σ * e45) / (7 : ℤ) ^ h - (d1 0 - d1 2) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = 0 := by
                push_cast
                have hvσ : v7 m (σ * e45) = h := by
                  dsimp only [σ]; split_ifs <;> simp [v7_neg, hve_eq]
                have h1 : (((σ * e45) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (σ * e45) := by
                  unfold r7; rw [hvσ]
                have h2 : (((d1 0 - d1 2) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (d1 0 - d1 2) := by
                  unfold r7; rw [hveq]
                rw [h1, h2, hσ_r, sub_self]
              exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hcast
            obtain ⟨t, ht⟩ := h7div
            have hpf : (7 : ℤ) ^ (h + 1) ∣ f := by
              refine ⟨t, ?_⟩
              have he1 := (Int.mul_ediv_cancel' hp1).symm
              have he2 := (Int.mul_ediv_cancel' hp2).symm
              rw [pow_succ, mul_assoc, ← ht]
              dsimp only [f]; linear_combination he1 - he2
            by_contra hle
            exact not_pow_seven_dvd_of_v7_lt (by omega : v7 m f ≤ m) (by omega : v7 m f < h + 1) hpf
          -- Step 1: set `f` to `q(u1 * f) = 0` or `(M m ∣ u1 * f ∧ q(u1 * f) = 1)`
          obtain ⟨u1, hu1, hqu1⟩ := set_e_zero_or_M (m := m) f
          set x := u1 * (d1 1 - d1 2)
          set y := u1 * (d1 0 - d1 2)
          set z := u1 * (σ * e45)
          have hvx : v7 m x = h := v7_mul_unit hu1
          have hvy : v7 m y = h := by rw [v7_mul_unit hu1]; exact hveq
          have hrx : r7 m y = 3 * r7 m x := by rw [r7_mul_unit hu1, r7_mul_unit hu1, hr3]; ring
          have hpx : (7 : ℤ) ^ h ∣ x := pow_seven_dvd_of_le_v7 (m := m) (by omega)
          have hpy : (7 : ℤ) ^ h ∣ y := pow_seven_dvd_of_le_v7 (m := m) (by omega)
          have hpf1 : (7 : ℤ) ^ (h + 1) ∣ u1 * f :=
            dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u1
          have hz_eq : z = y + u1 * f := by dsimp only [z, y, f]; ring
          -- Compute constant shifts `u0, δ1, δ2`!
          set u0 : ZMod 7 := q m y - 3 * q m x
          set δ1 : ZMod 7 := if frac m x ≤ frac m y then 0 else 1
          set δ2 : ZMod 7 := q m z - q m y
          have hδ1 : δ1 = 0 ∨ δ1 = 1 := by dsimp only [δ1]; split_ifs <;> simp
          have hδ2 : δ2 = 0 ∨ δ2 = 1 := by
            dsimp only [δ2]; rw [hz_eq]
            rcases q_add_of_zero_or_M (x := y) hqu1 with h0 | h1
            · left; rw [h0, sub_self]
            · right; rw [h1]; ring
          -- Helper: for any `k2`, `lamLevel m h k2` preserves `u0, δ1, δ2`!
          have hshift : ∀ k2 : ℤ,
              let u2 := lamLevel m h k2
              q m (u2 * y) = 3 * q m (u2 * x) + u0 ∧
              q m (u2 * y - u2 * x) = 2 * q m (u2 * x) + u0 - δ1 ∧
              q m (u2 * z) = q m (u2 * y) + δ2 := by
            intro k2
            dsimp only
            set u2 := lamLevel m h k2
            have h1 := (lamLevel_mul_of_dvd hlt k2 hpx).1
            have h2 := (lamLevel_mul_of_dvd hlt k2 hpy).1
            have hrx' : ((x / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m x := by unfold r7; rw [hvx]
            have hry' : ((y / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m y := by unfold r7; rw [hvy]
            rw [hrx'] at h1; rw [hry', hrx] at h2
            have hqy : q m (u2 * y) = 3 * q m (u2 * x) + u0 := by
              dsimp only [u0]; linear_combination h2 - 3 * h1
            have hqyx : q m (u2 * y - u2 * x) = 2 * q m (u2 * x) + u0 - δ1 := by
              rw [q_sub, (lamLevel_mul_of_dvd hlt k2 hpx).2, (lamLevel_mul_of_dvd hlt k2 hpy).2, hqy]
              dsimp only [δ1]; ring
            have hqz : q m (u2 * z) = q m (u2 * y) + δ2 := by
              have hfixf : (u2 * (u1 * f)) % N m = (u1 * f) % N m :=
                lamLevel_emod_of_dvd_succ hlt k2 hpf1
              have hfrf : frac m (u2 * (u1 * f)) = frac m (u1 * f) := by
                unfold frac
                have hd : M m ∣ N m := by rw [N_eq]; exact dvd_mul_left _ _
                rw [← Int.emod_emod_of_dvd _ hd, hfixf, Int.emod_emod_of_dvd _ hd]
              have hqf : q m (u2 * (u1 * f)) = q m (u1 * f) := by
                rw [← q_emod_N, hfixf, q_emod_N]
              have hfr_y : frac m (u2 * y) = frac m y := (lamLevel_mul_of_dvd hlt k2 hpy).2
              have hu2z : u2 * z = u2 * y + u2 * (u1 * f) := by rw [hz_eq]; ring
              rw [hu2z, q_add, hqf, hfr_y, hfrf]
              have hδ2_eq : δ2 = q m (y + u1 * f) - q m y := by dsimp only [δ2]; rw [hz_eq]
              rw [hδ2_eq, q_add]; ring
            exact ⟨hqy, hqyx, hqz⟩
          -- Helper: `q m (w * (σ * e45)) ∈ {0, 6}` implies `q m (w * e45) ∈ {0, 6}` (since `v7 e45 = h < m`, `¬ M m ∣ w * e45`)!
          have hσ_back : ∀ w : ℤ, ¬ (7 : ℤ) ∣ w →
              (q m (w * (σ * e45)) = 0 ∨ q m (w * (σ * e45)) = 6) →
              q m (w * e45) = 0 ∨ q m (w * e45) = 6 := by
            intro w hw hqσ
            dsimp only [σ] at hqσ; split_ifs at hqσ
            · simpa using hqσ
            · have hndM : ¬ M m ∣ w * e45 := by
                intro hM
                have hvw : v7 m (w * e45) = h := by rw [v7_mul_unit hw, hve_eq]
                exact not_pow_seven_dvd_of_v7_lt (by omega : v7 m (w * e45) ≤ m) (by omega) hM
              have hneg := q_neg_of_not_dvd m hndM
              rw [show w * (-1 * e45) = -(w * e45) by ring, hneg] at hqσ
              rcases hqσ with h0 | h6
              · right; have : q m (w * e45) = -1 := by linear_combination -h0
                rw [this]; decide
              · left; have : q m (w * e45) = -7 := by linear_combination -h6
                rw [this]; decide
          rcases zmod7_case_311_eqv u0 δ1 δ2 ⟨hδ1, hδ2⟩ with ⟨a, ha, hb, hc⟩ | ⟨a, ha, hb, hc, he⟩ | ⟨a, ha, hb, hc, he⟩
          · -- Win 1: `InClosedArc ... 1`!
            obtain ⟨k2, hk2⟩ := exists_lamLevel_set_q hlt hvx a
            set u2 := lamLevel m h k2
            have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel hlt k2
            obtain ⟨hqy, hqyx, _⟩ := hshift k2
            rw [hk2] at hqy hqyx
            have h12 : q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 0 ∨
                q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 6 := by
              rw [show (u2 * u1) * d1 1 - (u2 * u1) * d1 2 = u2 * x by dsimp only [x]; ring, hk2]; exact ha
            have h02 : q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 0 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 6 := by
              rw [show (u2 * u1) * d1 0 - (u2 * u1) * d1 2 = u2 * y by dsimp only [y]; ring, hqy]; exact hb
            have h01 : q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 0 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 6 := by
              rw [show (u2 * u1) * d1 0 - (u2 * u1) * d1 1 = u2 * y - u2 * x by dsimp only [x, y]; ring, hqyx]
              exact hc
            obtain ⟨t, _, ht0, ht1, ht2⟩ := closedArc_of_three_pairs (L := 1) (by decide)
              (closedArc_of_q_in_06 h01).symm (closedArc_of_q_in_06 h02).symm (closedArc_of_q_in_06 h12).symm
            exact hclose_arc1 (u2 * u1) (not_seven_dvd_mul hu2 hu1) t ht0 ht1 ht2
          · -- Win 2: `InClosedArc ... 2` AND `q(u2*u1*e45) ∈ {0, 6}`!
            obtain ⟨k2, hk2⟩ := exists_lamLevel_set_q hlt hvx a
            set u2 := lamLevel m h k2
            have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel hlt k2
            obtain ⟨hqy, hqyx, hqz⟩ := hshift k2
            rw [hk2] at hqy hqyx; rw [hqy] at hqz
            have h12 : q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 0 ∨
                q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 1 ∨
                q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 5 ∨
                q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 6 := by
              rw [show (u2 * u1) * d1 1 - (u2 * u1) * d1 2 = u2 * x by dsimp only [x]; ring, hk2]; exact ha
            have h02 : q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 0 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 1 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 5 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 6 := by
              rw [show (u2 * u1) * d1 0 - (u2 * u1) * d1 2 = u2 * y by dsimp only [y]; ring, hqy]; exact hb
            have h01 : q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 0 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 1 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 5 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 6 := by
              rw [show (u2 * u1) * d1 0 - (u2 * u1) * d1 1 = u2 * y - u2 * x by dsimp only [x, y]; ring, hqyx]
              exact hc
            obtain ⟨t, _, ht0, ht1, ht2⟩ := closedArc_of_three_pairs (L := 2) (by decide)
              (closedArc_of_q_in_0156 h01).symm (closedArc_of_q_in_0156 h02).symm (closedArc_of_q_in_0156 h12).symm
            have hqe45 := hσ_back (u2 * u1) (not_seven_dvd_mul hu2 hu1)
              (by rwa [show (u2 * u1) * (σ * e45) = u2 * z by dsimp only [z]; ring, hqz])
            have ⟨hne2, hne4⟩ := hbad24_of_q (u2 * u1) (hqe45.elim Or.inl (fun h => Or.inr (Or.inl h)))
            exact hclose_arc2 (u2 * u1) (not_seven_dvd_mul hu2 hu1) t ht0 ht1 ht2 hne2 hne4
          · -- Win 3: multiply by `2`! `q ∈ {0, 3, 6}` -> `q(2*_) ∈ {0, 1, 5, 6}`, and `q(σ*e45) = 3` -> `q(2*e45) ∈ {0, 6}`!
            obtain ⟨k2, hk2⟩ := exists_lamLevel_set_q hlt hvx a
            set u2 := lamLevel m h k2
            have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel hlt k2
            obtain ⟨hqy, hqyx, hqz⟩ := hshift k2
            rw [hk2] at hqy hqyx; rw [hqy] at hqz
            have h2_036 : ∀ w : ℤ, (q m w = 0 ∨ q m w = 3 ∨ q m w = 6) →
                q m (2 * w) = 0 ∨ q m (2 * w) = 1 ∨ q m (2 * w) = 5 ∨ q m (2 * w) = 6 := by
              intro w hw
              rcases hw with h0 | h3 | h6 <;> rcases q_mul_two_range m w with h | h
              · rw [h0] at h; left; rw [h]; decide
              · rw [h0] at h; right; left; rw [h]; decide
              · rw [h3] at h; right; right; right; rw [h]; decide
              · rw [h3] at h; left; rw [h]; decide
              · rw [h6] at h; right; right; left; rw [h]; decide
              · rw [h6] at h; right; right; right; rw [h]; decide
            set w := 2 * (u2 * u1)
            have hw : ¬ (7 : ℤ) ∣ w := not_seven_dvd_mul (by decide) (not_seven_dvd_mul hu2 hu1)
            have h12 := h2_036 (u2 * x) (by rw [hk2]; exact ha)
            have h02 := h2_036 (u2 * y) (by rw [hqy]; exact hb)
            have h01 := h2_036 (u2 * y - u2 * x) (by rw [hqyx]; exact hc)
            rw [show 2 * (u2 * x) = w * d1 1 - w * d1 2 by dsimp only [w, x]; ring] at h12
            rw [show 2 * (u2 * y) = w * d1 0 - w * d1 2 by dsimp only [w, y]; ring] at h02
            rw [show 2 * (u2 * y - u2 * x) = w * d1 0 - w * d1 1 by dsimp only [w, x, y]; ring] at h01
            obtain ⟨t, _, ht0, ht1, ht2⟩ := closedArc_of_three_pairs (L := 2) (by decide)
              (closedArc_of_q_in_0156 h01).symm (closedArc_of_q_in_0156 h02).symm (closedArc_of_q_in_0156 h12).symm
            -- `q m (u2 * u1 * e45) = 3` (since `6 - 3 = 3` whether `σ = 1` or `-1`!)
            have hqe3 : q m ((u2 * u1) * e45) = 3 := by
              have hqσ3 : q m ((u2 * u1) * (σ * e45)) = 3 := by
                rw [show (u2 * u1) * (σ * e45) = u2 * z by dsimp only [z]; ring, hqz]; exact he
              dsimp only [σ] at hqσ3; split_ifs at hqσ3
              · simpa using hqσ3
              · have hndM : ¬ M m ∣ (u2 * u1) * e45 := by
                  intro hM
                  have hvw : v7 m ((u2 * u1) * e45) = h := by rw [v7_mul_unit (not_seven_dvd_mul hu2 hu1), hve_eq]
                  exact not_pow_seven_dvd_of_v7_lt (by omega : v7 m ((u2 * u1) * e45) ≤ m) (by omega) hM
                have hneg := q_neg_of_not_dvd m hndM
                rw [show (u2 * u1) * (-1 * e45) = -((u2 * u1) * e45) by ring, hneg] at hqσ3
                have : q m ((u2 * u1) * e45) = -4 := by linear_combination -hqσ3
                rw [this]; decide
            have hq2e : q m (w * e45) = 0 ∨ q m (w * e45) = 6 := by
              rw [show w * e45 = 2 * ((u2 * u1) * e45) by dsimp only [w]; ring]
              rcases q_mul_two_range m ((u2 * u1) * e45) with h | h <;> rw [hqe3] at h
              · right; rw [h]; decide
              · left; rw [h]; decide
            have ⟨hne2, hne4⟩ := hbad24_of_q w (hq2e.elim Or.inl (fun h => Or.inr (Or.inl h)))
            exact hclose_arc2 w hw t ht0 ht1 ht2 hne2 hne4
    · -- Subbranch 3b: `h = m`, scale so `e23 = M m, e13 = 3 * M m`!
      have heq_m : h = m := by omega
      obtain ⟨u, hu, hqu⟩ := exists_unit_set_q_exact heq_m (by decide : (1 : ZMod 7) ≠ 0)
      apply solves5_of_unit hu
      set d2 : Fin 5 → ℤ := fun i => u * d1 i
      have hM1 : M m ∣ d2 1 - d2 2 := by
        rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hM0 : M m ∣ d2 0 - d2 2 := by
        rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hq12 : q m (d2 1 - d2 2) = 1 := by
        simpa [d2, mul_sub] using hqu
      have hq02 : q m (d2 0 - d2 2) = 3 := by
        have hv0 : v7 m (d2 0 - d2 2) = m := by rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, v7_mul_unit hu]; omega
        have hv1 : v7 m (d2 1 - d2 2) = m := by rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring, v7_mul_unit hu]; omega
        rw [q_eq_r7_of_v7_eq_m hv0, show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, r7_mul_unit hu, hr3,
          mul_left_comm, ← r7_mul_unit hu, show u * (d1 1 - d1 2) = d2 1 - d2 2 by ring,
          ← q_eq_r7_of_v7_eq_m hv1, hq12]
        decide
      have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
        intro i; dsimp only [d2]; push_cast; rw [hmod1' i]
      have hnd2' : ¬ (7 : ℤ) ∣ d2 2 := not_seven_dvd_mul hu hnd2
      have hnd3' : ¬ (7 : ℤ) ∣ d2 3 := not_seven_dvd_mul hu hnd3
      -- Rotation table for `A_1 = {q2, q2 + 1, q2 + 3}`!
      let Bad : Finset (ZMod 7 × ZMod 7) :=
        {(2, 4), (2, 5), (3, 2), (3, 3), (4, 3), (4, 4), (5, 1), (5, 2)}
      have hrot_3b : ∀ q2 q3 q4 : ZMod 7, (2 * q2 - q3, 2 * q3 - q4) ∉ Bad →
          ∃ k : ZMod 7,
            (q2 + k ≠ 0 ∧ q2 + k ≠ 6) ∧ (q2 + 1 + k ≠ 0 ∧ q2 + 1 + k ≠ 6) ∧
            (q2 + 3 + k ≠ 0 ∧ q2 + 3 + k ≠ 6) ∧
            (q3 + k * 2 ≠ 0 ∧ q3 + k * 2 ≠ 6) ∧ (q4 + k * 4 ≠ 0 ∧ q4 + k * 4 ≠ 6) := by
        intro q2 q3 q4 hnb
        have hfin : ∀ a b : ZMod 7, (a, b) ∉ Bad →
            ∃ k : ZMod 7,
              (k ≠ 0 ∧ k ≠ 6) ∧ (1 + k ≠ 0 ∧ 1 + k ≠ 6) ∧ (3 + k ≠ 0 ∧ 3 + k ≠ 6) ∧
              (-a + k * 2 ≠ 0 ∧ -a + k * 2 ≠ 6) ∧ (-2 * a - b + k * 4 ≠ 0 ∧ -2 * a - b + k * 4 ≠ 6) := by
          decide
        obtain ⟨k0, h0, h1, h3, h3', h4'⟩ := hfin (2 * q2 - q3) (2 * q3 - q4) hnb
        refine ⟨k0 - q2, ?_, ?_, ?_, ?_, ?_⟩
        · simpa using h0
        · convert h1 using 2 <;> ring
        · convert h3 using 2 <;> ring
        · convert h3' using 2 <;> ring
        · convert h4' using 2 <;> ring
      have hclose_3b : ∀ v : ℤ, ¬ (7 : ℤ) ∣ v →
          (∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m) →
          (2 * q m (v * d2 2) - q m (v * d2 3), 2 * q m (v * d2 3) - q m (v * d2 4)) ∉ Bad →
          Solves5 m d2 := by
        intro v hv hvfix hnb
        apply solves5_of_unit hv
        obtain ⟨k, h2, h1, h0, h3, h4⟩ := hrot_3b (q m (v * d2 2)) (q m (v * d2 3)) (q m (v * d2 4)) hnb
        apply solves5_of_rot_scaled (by omega : 1 ≤ m)
          (zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hv) (zmod7_ne_zero_of_not_dvd hu)) c_vec
          (fun i => by push_cast; rw [hmod2 i]; ring)
        have hq0v : q m (v * d2 0) = q m (v * d2 2) + 3 := by
          have hMv : M m ∣ v * d2 0 - v * d2 2 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM0 v
          have hsub := q_sub_of_dvd_M hMv
          rw [← mul_sub, ← q_emod_N m (v * (d2 0 - d2 2)), hvfix _ hM0, q_emod_N, hq02] at hsub
          linear_combination hsub
        have hq1v : q m (v * d2 1) = q m (v * d2 2) + 1 := by
          have hMv : M m ∣ v * d2 1 - v * d2 2 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM1 v
          have hsub := q_sub_of_dvd_M hMv
          rw [← mul_sub, ← q_emod_N m (v * (d2 1 - d2 2)), hvfix _ hM1, q_emod_N, hq12] at hsub
          linear_combination hsub
        refine ⟨k, fun i => ?_⟩
        fin_cases i
        · simpa [c_vec, hq0v] using h0
        · simpa [c_vec, hq1v] using h1
        · simpa [c_vec] using h2
        · simpa [c_vec] using h3
        · simpa [c_vec] using h4
      have hv34_pos : 1 ≤ v7 m (2 * d2 2 - d2 3) := v7_pos_of_zmod7_zero (by omega) (by
        push_cast; rw [hmod2 2, hmod2 3]; simp [c_vec]; ring)
      have hv45_pos : 1 ≤ v7 m (2 * d2 3 - d2 4) := v7_pos_of_zmod7_zero (by omega) (by
        push_cast; rw [hmod2 3, hmod2 4]; simp [c_vec]; ring)
      by_cases hlt34 : v7 m (2 * d2 2 - d2 3) < m
      · obtain ⟨h', hh1, hhm, k', hk'⟩ := lem_m2_lt hv34_pos hlt34 ({2, 3, 4, 5} : Finset (ZMod 7)) ⟨2, by decide⟩
        refine hclose_3b (lamLevel m h' k') (not_seven_dvd_lamLevel hhm k')
          (fun z hz => lamLevel_emod_of_dvd_succ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)) ?_
        intro hmem
        have hfst : ∀ p : ZMod 7 × ZMod 7, p ∈ Bad → p.1 ∈ ({2, 3, 4, 5} : Finset (ZMod 7)) := by decide
        exact hk' (hfst _ hmem)
      · have hM34 : M m ∣ 2 * d2 2 - d2 3 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
        by_cases hlt45 : v7 m (2 * d2 3 - d2 4) < m
        · -- `M ∣ 2*d2 2 - d2 3` and `v7(2*d2 3 - d2 4) < m`
          by_cases hq_safe : q m (2 * d2 2 - d2 3) = 0 ∨ q m (2 * d2 2 - d2 3) = 1 ∨
              q m (2 * d2 2 - d2 3) = 2 ∨ q m (2 * d2 2 - d2 3) = 6
          · let c0 : ZMod 7 := if q m (2 * d2 2 - d2 3) = 2 then 1 else 0
            obtain ⟨k1, hk1⟩ := lem_m2_dvd hm hnd2' hM34 c0 (by dsimp only [c0]; split_ifs <;> simp)
            refine hclose_3b (lamLevel m 1 k1) (not_seven_dvd_lamLevel (by omega) k1)
              (fun z hz => lamLevel_emod_of_dvd_succ (by omega) k1 (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)) ?_
            rw [hk1]
            intro hmem
            have hfst : ∀ p : ZMod 7 × ZMod 7, p ∈ Bad → p.1 ∈ ({2, 3, 4, 5} : Finset (ZMod 7)) := by decide
            have h1 := hfst _ hmem
            dsimp only [c0] at h1
            rcases hq_safe with h | h | h | h <;> (rw [h] at h1; exact absurd h1 (by decide))
          · -- `q(2*d2 2 - d2 3) ∈ {3, 4, 5}`: avoid `X = {2,3,4,5}` (if 3 or 4) or `{1,2,3,4}` (if 5)!
            let X : Finset (ZMod 7) := if q m (2 * d2 2 - d2 3) = 5 then {1, 2, 3, 4} else {2, 3, 4, 5}
            have hX : InArc7 X 4 := by
              dsimp only [X]; split_ifs
              · exact ⟨1, by decide⟩
              · exact ⟨2, by decide⟩
            obtain ⟨h', hh1, hhm, k', hk'⟩ := lem_m2_lt hv45_pos hlt45 X hX
            set v := lamLevel m h' k'
            have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
              lamLevel_emod_of_dvd_succ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
            refine hclose_3b v (not_seven_dvd_lamLevel hhm k') hvfix ?_
            have hM34' : M m ∣ 2 * (v * d2 2) - v * d2 3 := by
              rw [show 2 * (v * d2 2) - v * d2 3 = v * (2 * d2 2 - d2 3) by ring]
              exact dvd_mul_of_dvd_right hM34 v
            have hq34' : q m (2 * (v * d2 2) - v * d2 3) = q m (2 * d2 2 - d2 3) := by
              rw [show 2 * (v * d2 2) - v * d2 3 = v * (2 * d2 2 - d2 3) by ring,
                ← q_emod_N, hvfix _ hM34, q_emod_N]
            have hx_val : 2 * q m (v * d2 2) - q m (v * d2 3) = q m (2 * d2 2 - d2 3) ∨
                2 * q m (v * d2 2) - q m (v * d2 3) = q m (2 * d2 2 - d2 3) - 1 := by
              have h2 := q_two_sub_of_dvd_M hM34'; rw [hq34'] at h2
              split_ifs at h2
              · left; rw [h2, sub_zero]
              · right; exact h2
            intro hmem
            have hfin : ∀ a y : ZMod 7,
                ¬ (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 6) →
                ((a, y) ∈ Bad ∨ (a - 1, y) ∈ Bad) →
                y ∈ (if a = 5 then ({1, 2, 3, 4} : Finset (ZMod 7)) else {2, 3, 4, 5}) := by decide
            apply hk'
            exact hfin (q m (2 * d2 2 - d2 3)) (2 * q m (v * d2 3) - q m (v * d2 4)) hq_safe
              (hx_val.elim (fun h => Or.inl (h ▸ hmem)) (fun h => Or.inr (h ▸ hmem)))
        · -- Both `M ∣ 2*d2 2 - d2 3` and `M ∣ 2*d2 3 - d2 4`: `lem_four_carries`!
          have hM45 : M m ∣ 2 * d2 3 - d2 4 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
          have hfc : ∀ a b : ZMod 7, ∃ e1 e2 : ZMod 7, (e1 = 0 ∨ e1 = 1) ∧ (e2 = 0 ∨ e2 = 1) ∧
              (a - e1, b - e2) ∉ Bad := by decide
          obtain ⟨e1, e2, he1, he2, hnb⟩ := hfc (q m (2 * d2 2 - d2 3)) (q m (2 * d2 3 - d2 4))
          obtain ⟨k1, hk1, hk2⟩ := lem_four_carries hm hnd2' hM34 hM45 e1 e2 he1 he2
          refine hclose_3b (lamLevel m 1 k1) (not_seven_dvd_lamLevel (by omega) k1)
            (fun z hz => lamLevel_emod_of_dvd_succ (by omega) k1 (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)) ?_
          rw [hk1, hk2]; exact hnb

/-- Section 6.4: `|A_1| = 3, |A_2| = 2` (`d 0..2` ≡ 1, `d 3..4` ≡ 2 mod 7). -/
lemma case_3_2_0 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod1 : ∀ i : Fin 3, (d (i.castLE (by decide)) : ZMod 7) = 1)
    (hmod3 : (d 3 : ZMod 7) = 2)
    (hmod4 : (d 4 : ZMod 7) = 2)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    Solves5 m d := by
  let c_vec : Fin 5 → ZMod 7 := ![1, 1, 1, 2, 2]
  set e34 := d 3 - d 4
  have he34_le : v7 m e34 ≤ m := (v7_le_m_iff m e34).mpr (hdist 3 4 (by decide))
  have hs : (3 : ZMod 7) * r7 m e34 ≠ 0 :=
    zmod7_mul_ne_zero (by decide) (r7_ne_zero he34_le)
  let b3 : Fin 3 → ℤ := fun a => d (a.castLE (by decide))
  have hb3_dist : ∀ a b : Fin 3, a ≠ b → ¬ N m ∣ b3 a - b3 b := fun a b hab =>
    hdist _ _ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
  obtain ⟨p3, hcase⟩ := lem_n3 hb3_dist (3 * r7 m e34) hs
  let p5 : Fin 5 ≃ Fin 5 := liftFin3 p3
  apply solves5_of_perm p5
  set d1 : Fin 5 → ℤ := d ∘ p5
  have hmod1' : ∀ i : Fin 5, (d1 i : ZMod 7) = c_vec i := by
    intro i; fin_cases i
    · change (d (liftFin3 p3 ((0 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [liftFin3_lt]; exact hmod1 (p3 0)
    · change (d (liftFin3 p3 ((1 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [liftFin3_lt]; exact hmod1 (p3 1)
    · change (d (liftFin3 p3 ((2 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [liftFin3_lt]; exact hmod1 (p3 2)
    · change (d (liftFin3 p3 3) : ZMod 7) = 2; rw [liftFin3_3]; exact hmod3
    · change (d (liftFin3 p3 4) : ZMod 7) = 2; rw [liftFin3_4]; exact hmod4
  have hdist1 : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d1 i - d1 j :=
    fun i j hij => hdist (p5 i) (p5 j) (fun h => hij (p5.injective h))
  have hd10 : d1 0 = b3 (p3 0) := by
    change d (liftFin3 p3 ((0 : Fin 3).castLE (by decide))) = _; rw [liftFin3_lt]
  have hd11 : d1 1 = b3 (p3 1) := by
    change d (liftFin3 p3 ((1 : Fin 3).castLE (by decide))) = _; rw [liftFin3_lt]
  have hd12 : d1 2 = b3 (p3 2) := by
    change d (liftFin3 p3 ((2 : Fin 3).castLE (by decide))) = _; rw [liftFin3_lt]
  have hd13 : d1 3 = d 3 := by change d (liftFin3 p3 3) = _; rw [liftFin3_3]
  have hd14 : d1 4 = d 4 := by change d (liftFin3 p3 4) = _; rw [liftFin3_4]
  have hv13_le : v7 m (d1 0 - d1 2) ≤ m := (v7_le_m_iff m _).mpr (hdist1 0 2 (by decide))
  have hv23_le : v7 m (d1 1 - d1 2) ≤ m := (v7_le_m_iff m _).mpr (hdist1 1 2 (by decide))
  have hnd2 : ¬ (7 : ℤ) ∣ d1 2 := fun hd => by
    have := hmod1' 2; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd] at this; exact absurd this (by decide)
  -- Helper: `InClosedArc m t (u * d1 a) 2` for `a = 0, 1, 2` closes via `zmod7_rot_3_2_any`!
  have hclose_arc2 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t : ℤ,
      InClosedArc m t (u * d1 0) 2 → InClosedArc m t (u * d1 1) 2 → InClosedArc m t (u * d1 2) 2 →
      Solves5 m d1 := by
    intro u hu t h0 h1 h2
    apply solves5_of_unit hu
    obtain ⟨k, hk1, hk3, hk4⟩ := zmod7_rot_3_2_any (q m t) (q m (u * d1 3)) (q m (u * d1 4))
    apply solves5_of_rot_scaled (by omega : 1 ≤ m) (zmod7_ne_zero_of_not_dvd hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h0)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h1)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h2)
    · simpa [c_vec] using hk3
    · simpa [c_vec] using hk4
  have harc1_to_2 : ∀ t x : ℤ, InClosedArc m t x 1 → InClosedArc m t x 2 := by
    intro t x hx; unfold InClosedArc at hx ⊢; simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hx ⊢
    linarith [M_pos m]
  rw [← hd10, ← hd11, ← hd12] at hcase
  rcases hcase with hdiff | ⟨hveq, hr2⟩ | ⟨hveq, hr3, hrs⟩
  · obtain ⟨u, hu, t, _, h0, h1, h2⟩ := lem_b3_diff_val hv13_le hdiff
    exact hclose_arc2 u hu t (harc1_to_2 _ _ h0) (harc1_to_2 _ _ h1) (harc1_to_2 _ _ h2)
  · set h := v7 m (d1 1 - d1 2)
    by_cases hlt : h < m
    · obtain ⟨u, hu, t, _, h1, h0, h2⟩ := lem_b3_ratio2 hlt rfl hveq hr2
      exact hclose_arc2 u hu t (harc1_to_2 _ _ h0) (harc1_to_2 _ _ h1) (harc1_to_2 _ _ h2)
    · have heq_m : h = m := by omega
      obtain ⟨u, hu, hqu⟩ := exists_unit_set_q_exact heq_m (by decide : (1 : ZMod 7) ≠ 0)
      have hM1 : M m ∣ u * (d1 1 - d1 2) := dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hM0 : M m ∣ u * (d1 0 - d1 2) := dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hv0 : v7 m (u * (d1 0 - d1 2)) = m := by rw [v7_mul_unit hu]; omega
      have hv1 : v7 m (u * (d1 1 - d1 2)) = m := by rw [v7_mul_unit hu]; omega
      have hq0 : q m (u * (d1 0 - d1 2)) = 2 := by
        rw [q_eq_r7_of_v7_eq_m hv0, r7_mul_unit hu, hr2, mul_left_comm, ← r7_mul_unit hu, ← q_eq_r7_of_v7_eq_m hv1, hqu]
        decide
      apply hclose_arc2 u hu (u * d1 2)
      · unfold InClosedArc; rw [← mul_sub]
        have hmod := emod_N_eq m (u * (d1 0 - d1 2))
        have hqn : qNat m (u * (d1 0 - d1 2)) = 2 := by rw [← q_val, hq0]; rfl
        have hfr : frac m (u * (d1 0 - d1 2)) = 0 := (frac_eq_zero_iff m _).mpr hM0
        rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
      · unfold InClosedArc; rw [← mul_sub]
        have hmod := emod_N_eq m (u * (d1 1 - d1 2))
        have hqn : qNat m (u * (d1 1 - d1 2)) = 1 := by rw [← q_val, hqu]; rfl
        have hfr : frac m (u * (d1 1 - d1 2)) = 0 := (frac_eq_zero_iff m _).mpr hM1
        rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp only [Nat.cast_ofNat]; linarith [M_pos m]
      · unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [M_pos m]
  · set h := v7 m (d1 1 - d1 2)
    by_cases hlt : h < m
    · obtain ⟨k1, _, t1, h1, h0, h2⟩ := lem_b3_ratio3 hlt rfl hveq hr3
      exact hclose_arc2 (lamLevel m h k1) (not_seven_dvd_lamLevel hlt k1) t1 h0 h1 h2
    · -- `h = m`, ratio 3, `r7(d1 0 - d1 2) = ±(3 * r7 e34)` ⇒ `r7(d1 1 - d1 2) = ±r7 e34`!
      have heq_m : h = m := by omega
      have hre23 : r7 m (d1 1 - d1 2) = r7 m e34 ∨ r7 m (d1 1 - d1 2) = -r7 m e34 := by
        rw [hr3] at hrs
        have hfin : ∀ a b : ZMod 7, (3 * a = 3 * b ∨ 3 * a = -(3 * b)) → a = b ∨ a = -b := by decide
        exact hfin _ _ hrs
      obtain ⟨u, hu, hqu⟩ := exists_unit_set_q_exact heq_m (by decide : (1 : ZMod 7) ≠ 0)
      apply solves5_of_unit hu
      set d2 : Fin 5 → ℤ := fun i => u * d1 i
      have hM1 : M m ∣ d2 1 - d2 2 := by
        rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hM0 : M m ∣ d2 0 - d2 2 := by
        rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hq12 : q m (d2 1 - d2 2) = 1 := by simpa [d2, mul_sub] using hqu
      have hq02 : q m (d2 0 - d2 2) = 3 := by
        have hv0 : v7 m (d2 0 - d2 2) = m := by rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, v7_mul_unit hu]; omega
        have hv1 : v7 m (d2 1 - d2 2) = m := by rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring, v7_mul_unit hu]; omega
        rw [q_eq_r7_of_v7_eq_m hv0, show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, r7_mul_unit hu, hr3,
          mul_left_comm, ← r7_mul_unit hu, show u * (d1 1 - d1 2) = d2 1 - d2 2 by ring,
          ← q_eq_r7_of_v7_eq_m hv1, hq12]
        decide
      have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
        intro i; dsimp only [d2]; push_cast; rw [hmod1' i]
      have hnd2' : ¬ (7 : ℤ) ∣ d2 2 := not_seven_dvd_mul hu hnd2
      have hA1_arc4 : ∀ v : ℤ, (∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m) →
          ∀ a : Fin 3, (q m (v * d2 (a.castLE (by decide))) - q m (v * d2 2)).val < 4 := by
        intro v hvfix a
        fin_cases a
        · have hMv : M m ∣ v * d2 0 - v * d2 2 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM0 v
          have hsub := q_sub_of_dvd_M hMv
          rw [← mul_sub, ← q_emod_N m (v * (d2 0 - d2 2)), hvfix _ hM0, q_emod_N, hq02] at hsub
          change (q m (v * d2 0) - q m (v * d2 2)).val < 4; rw [hsub]; decide
        · have hMv : M m ∣ v * d2 1 - v * d2 2 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM1 v
          have hsub := q_sub_of_dvd_M hMv
          rw [← mul_sub, ← q_emod_N m (v * (d2 1 - d2 2)), hvfix _ hM1, q_emod_N, hq12] at hsub
          change (q m (v * d2 1) - q m (v * d2 2)).val < 4; rw [hsub]; decide
        · change (q m (v * d2 2) - q m (v * d2 2)).val < 4; rw [sub_self]; decide
      have hv23_pos : 1 ≤ v7 m (2 * d2 2 - d2 3) := v7_pos_of_zmod7_zero (by omega) (by
        push_cast; rw [hmod2 2, hmod2 3]; simp [c_vec]; ring)
      have hv24_pos : 1 ≤ v7 m (2 * d2 2 - d2 4) := v7_pos_of_zmod7_zero (by omega) (by
        push_cast; rw [hmod2 2, hmod2 4]; simp [c_vec]; ring)
      by_cases hlt23 : v7 m (2 * d2 2 - d2 3) < m
      · obtain ⟨h', hh1, hhm, k', hk'⟩ := lem_m2_lt hv23_pos hlt23 ({2, 3, 4, 5} : Finset (ZMod 7)) ⟨2, by decide⟩
        set v := lamLevel m h' k'
        have hv : ¬ (7 : ℤ) ∣ v := not_seven_dvd_lamLevel hhm k'
        have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
          lamLevel_emod_of_dvd_succ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
        have h016 : 2 * q m (v * d2 2) - q m (v * d2 3) = 0 ∨
            2 * q m (v * d2 2) - q m (v * d2 3) = 1 ∨ 2 * q m (v * d2 2) - q m (v * d2 3) = 6 := by
          have hfin : ∀ z : ZMod 7, z ∉ ({2, 3, 4, 5} : Finset (ZMod 7)) → z = 0 ∨ z = 1 ∨ z = 6 := by decide
          exact hfin _ hk'
        apply solves5_of_unit hv
        obtain ⟨k, hk1, hk3, hk4⟩ := zmod7_rot_4_2_a1_3 (q m (v * d2 2)) (q m (v * d2 3)) (q m (v * d2 4)) h016
        apply solves5_of_rot_scaled (by omega : 1 ≤ m)
          (zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hv) (zmod7_ne_zero_of_not_dvd hu)) c_vec
          (fun i => by push_cast; rw [hmod2 i]; ring)
        refine ⟨k, fun i => ?_⟩
        fin_cases i
        · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 0)
        · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 1)
        · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 2)
        · simpa [c_vec] using hk3
        · simpa [c_vec] using hk4
      · by_cases hlt24 : v7 m (2 * d2 2 - d2 4) < m
        · obtain ⟨h', hh1, hhm, k', hk'⟩ := lem_m2_lt hv24_pos hlt24 ({2, 3, 4, 5} : Finset (ZMod 7)) ⟨2, by decide⟩
          set v := lamLevel m h' k'
          have hv : ¬ (7 : ℤ) ∣ v := not_seven_dvd_lamLevel hhm k'
          have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
            lamLevel_emod_of_dvd_succ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
          have h016 : 2 * q m (v * d2 2) - q m (v * d2 4) = 0 ∨
              2 * q m (v * d2 2) - q m (v * d2 4) = 1 ∨ 2 * q m (v * d2 2) - q m (v * d2 4) = 6 := by
            have hfin : ∀ z : ZMod 7, z ∉ ({2, 3, 4, 5} : Finset (ZMod 7)) → z = 0 ∨ z = 1 ∨ z = 6 := by decide
            exact hfin _ hk'
          apply solves5_of_unit hv
          obtain ⟨k, hk1, hk4, hk3⟩ := zmod7_rot_4_2_a1_3 (q m (v * d2 2)) (q m (v * d2 4)) (q m (v * d2 3)) h016
          apply solves5_of_rot_scaled (by omega : 1 ≤ m)
            (zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hv) (zmod7_ne_zero_of_not_dvd hu)) c_vec
            (fun i => by push_cast; rw [hmod2 i]; ring)
          refine ⟨k, fun i => ?_⟩
          fin_cases i
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 0)
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 1)
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 2)
          · simpa [c_vec] using hk3
          · simpa [c_vec] using hk4
        · -- Both `M ∣ 2*d2 2 - d2 3` and `M ∣ 2*d2 2 - d2 4` ⇒ `M ∣ d2 3 - d2 4`, `v7(d2 3 - d2 4) = m`, `q(d2 3 - d2 4) ∈ {1, 6}`!
          have hM23 : M m ∣ 2 * d2 2 - d2 3 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
          have hM24 : M m ∣ 2 * d2 2 - d2 4 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
          have hM34 : M m ∣ d2 3 - d2 4 := by
            rw [show d2 3 - d2 4 = (2 * d2 2 - d2 4) - (2 * d2 2 - d2 3) by ring]
            exact dvd_sub hM24 hM23
          have hv34_m : v7 m (d2 3 - d2 4) = m := by
            have hle : v7 m (d2 3 - d2 4) ≤ m := by
              rw [show d2 3 - d2 4 = u * e34 by dsimp only [d2, e34]; rw [hd13, hd14]; ring, v7_mul_unit hu]
              exact he34_le
            by_contra hne
            exact not_pow_seven_dvd_of_v7_lt hle (by omega) hM34
          have hq34 : q m (d2 3 - d2 4) = 1 ∨ q m (d2 3 - d2 4) = 6 := by
            have hv1 : v7 m (d2 1 - d2 2) = m := by rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring, v7_mul_unit hu]; omega
            rw [q_eq_r7_of_v7_eq_m hv34_m, show d2 3 - d2 4 = u * e34 by dsimp only [d2, e34]; rw [hd13, hd14]; ring,
              r7_mul_unit hu]
            have h1 : (u : ZMod 7) * r7 m (d1 1 - d1 2) = 1 := by
              rw [← r7_mul_unit hu, show u * (d1 1 - d1 2) = d2 1 - d2 2 by ring,
                ← q_eq_r7_of_v7_eq_m hv1, hq12]
            rcases hre23 with h | h
            · left; rw [← h, h1]
            · right; have hneg : (u : ZMod 7) * r7 m e34 = -1 := by
                have : r7 m e34 = -r7 m (d1 1 - d1 2) := by rw [h, neg_neg]
                rw [this, mul_neg, h1]
              rw [hneg]; decide
          set s2 : ℤ := if q m (d2 3 - d2 4) = 1 then d2 4 else d2 3
          have hvs2 : 1 ≤ v7 m (2 * d2 2 - s2) := by
            dsimp only [s2]; split_ifs
            · exact hv24_pos
            · exact hv23_pos
          have hnot4 : M m ∣ 2 * d2 2 - s2 →
              q m (2 * d2 2 - s2) ∉ ({4} : Finset (ZMod 7)) ∨
              q m (2 * d2 2 - s2) - 1 ∉ ({4} : Finset (ZMod 7)) := by
            intro _
            have hfin : ∀ z : ZMod 7, z ∉ ({4} : Finset (ZMod 7)) ∨ z - 1 ∉ ({4} : Finset (ZMod 7)) := by decide
            exact hfin _
          obtain ⟨v, hv, hvfix, hv_ok⟩ := lem_m2_avoid hm hnd2' hvs2 {4} ⟨4, by decide⟩ hnot4
          apply solves5_of_unit hv
          have hne4 : 2 * q m (v * d2 2) - q m (v * s2) ≠ 4 := fun h => hv_ok (by simp [h])
          obtain ⟨k, hk1, hk2⟩ := zmod7_rot_4_2_0 (q m (v * d2 2)) (q m (v * s2)) hne4
          apply solves5_of_rot_scaled (by omega : 1 ≤ m)
            (zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hv) (zmod7_ne_zero_of_not_dvd hu)) c_vec
            (fun i => by push_cast; rw [hmod2 i]; ring)
          have hq34v : q m (v * d2 3) - q m (v * d2 4) = q m (d2 3 - d2 4) := by
            have hMv : M m ∣ v * d2 3 - v * d2 4 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM34 v
            rw [q_sub_of_dvd_M hMv, ← mul_sub, ← q_emod_N, hvfix _ hM34, q_emod_N]
          have h3_in : (q m (v * d2 3) - q m (v * s2)).val < 2 := by
            dsimp only [s2]; split_ifs with h1
            · rw [hq34v, h1]; decide
            · rw [sub_self]; decide
          have h4_in : (q m (v * d2 4) - q m (v * s2)).val < 2 := by
            dsimp only [s2]; split_ifs with h1
            · rw [sub_self]; decide
            · have h6 : q m (d2 3 - d2 4) = 6 := hq34.resolve_left h1
              have : q m (v * d2 4) - q m (v * d2 3) = -6 := by linear_combination -hq34v - h6
              rw [this]; decide
          refine ⟨k, fun i => ?_⟩
          fin_cases i
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 0)
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 1)
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 2)
          · simpa [c_vec] using hk2 _ h3_in
          · simpa [c_vec] using hk2 _ h4_in

private lemma zmod7_rot_302_gap4 (q2 q4 : ZMod 7) (h34 : 2 * q4 - q2 ≠ 3 ∧ 2 * q4 - q2 ≠ 4) :
    ∃ k : ZMod 7,
      (q2 + k ≠ 0 ∧ q2 + k ≠ 6) ∧ (q2 + 1 + k ≠ 0 ∧ q2 + 1 + k ≠ 6) ∧
      (q2 + 2 + k ≠ 0 ∧ q2 + 2 + k ≠ 6) ∧
      (q4 + k * 4 ≠ 0 ∧ q4 + k * 4 ≠ 6) ∧ (q4 + 4 + k * 4 ≠ 0 ∧ q4 + 4 + k * 4 ≠ 6) := by
  revert h34; fin_cases q2 <;> fin_cases q4 <;> decide

private lemma zmod7_rot_302_double (q2 q4 : ZMod 7) (h1 : 2 * q4 - q2 = 1) :
    ∃ k : ZMod 7,
      (q2 + k ≠ 0 ∧ q2 + k ≠ 6) ∧ (q2 + 2 + k ≠ 0 ∧ q2 + 2 + k ≠ 6) ∧
      (q2 + 4 + k ≠ 0 ∧ q2 + 4 + k ≠ 6) ∧
      (q4 + k * 4 ≠ 0 ∧ q4 + k * 4 ≠ 6) ∧ (q4 + 1 + k * 4 ≠ 0 ∧ q4 + 1 + k * 4 ≠ 6) := by
  revert q2 q4 h1; decide

/-- Section 6.5: `|A_1| = 3, |A_4| = 2` (`d 0..2` ≡ 1, `d 3..4` ≡ 4 mod 7). -/
lemma case_3_0_2 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod1 : ∀ i : Fin 3, (d (i.castLE (by decide)) : ZMod 7) = 1)
    (hmod3 : (d 3 : ZMod 7) = 4)
    (hmod4 : (d 4 : ZMod 7) = 4)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    Solves5 m d := by
  let c_vec : Fin 5 → ZMod 7 := ![1, 1, 1, 4, 4]
  set e45 := d 3 - d 4
  have he45_le : v7 m e45 ≤ m := (v7_le_m_iff m e45).mpr (hdist 3 4 (by decide))
  have he45_pos : 1 ≤ v7 m e45 := v7_pos_of_zmod7_zero (by omega) (by
    dsimp only [e45]; push_cast; rw [hmod3, hmod4, sub_self])
  let b3 : Fin 3 → ℤ := fun a => d (a.castLE (by decide))
  have hb3_dist : ∀ a b : Fin 3, a ≠ b → ¬ N m ∣ b3 a - b3 b := fun a b hab =>
    hdist _ _ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
  -- Pick `s = 3 * r7 e45` if all pairwise valuations in `A_1` equal `m`, else `s = r7 e45`!
  classical
  let s : ZMod 7 :=
    if ∀ a b : Fin 3, a ≠ b → v7 m (b3 a - b3 b) = m then 3 * r7 m e45 else r7 m e45
  have hs : s ≠ 0 := by
    dsimp only [s]; split_ifs
    · exact zmod7_mul_ne_zero (by decide) (r7_ne_zero he45_le)
    · exact r7_ne_zero he45_le
  obtain ⟨p3, hcase⟩ := lem_n3 hb3_dist s hs
  let p5 : Fin 5 ≃ Fin 5 := liftFin3 p3
  apply solves5_of_perm p5
  set d1 : Fin 5 → ℤ := d ∘ p5
  have hmod1' : ∀ i : Fin 5, (d1 i : ZMod 7) = c_vec i := by
    intro i; fin_cases i
    · change (d (liftFin3 p3 ((0 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [liftFin3_lt]; exact hmod1 (p3 0)
    · change (d (liftFin3 p3 ((1 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [liftFin3_lt]; exact hmod1 (p3 1)
    · change (d (liftFin3 p3 ((2 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [liftFin3_lt]; exact hmod1 (p3 2)
    · change (d (liftFin3 p3 3) : ZMod 7) = 4; rw [liftFin3_3]; exact hmod3
    · change (d (liftFin3 p3 4) : ZMod 7) = 4; rw [liftFin3_4]; exact hmod4
  have hdist1 : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d1 i - d1 j :=
    fun i j hij => hdist (p5 i) (p5 j) (fun h => hij (p5.injective h))
  have hd10 : d1 0 = b3 (p3 0) := by
    change d (liftFin3 p3 ((0 : Fin 3).castLE (by decide))) = _; rw [liftFin3_lt]
  have hd11 : d1 1 = b3 (p3 1) := by
    change d (liftFin3 p3 ((1 : Fin 3).castLE (by decide))) = _; rw [liftFin3_lt]
  have hd12 : d1 2 = b3 (p3 2) := by
    change d (liftFin3 p3 ((2 : Fin 3).castLE (by decide))) = _; rw [liftFin3_lt]
  have hd13 : d1 3 = d 3 := by change d (liftFin3 p3 3) = _; rw [liftFin3_3]
  have hd14 : d1 4 = d 4 := by change d (liftFin3 p3 4) = _; rw [liftFin3_4]
  have hv13_le : v7 m (d1 0 - d1 2) ≤ m := (v7_le_m_iff m _).mpr (hdist1 0 2 (by decide))
  have hv23_le : v7 m (d1 1 - d1 2) ≤ m := (v7_le_m_iff m _).mpr (hdist1 1 2 (by decide))
  -- Helper: `InClosedArc` len 2 on `A_1` AND len 2 on `A_4` closes via `zmod7_rot_3_0_3`!
  have hclose_303 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t1 t4 : ℤ,
      InClosedArc m t1 (u * d1 0) 2 → InClosedArc m t1 (u * d1 1) 2 → InClosedArc m t1 (u * d1 2) 2 →
      InClosedArc m t4 (u * d1 3) 2 → InClosedArc m t4 (u * d1 4) 2 → Solves5 m d1 := by
    intro u hu t1 t4 h0 h1 h2 h3 h4
    apply solves5_of_unit hu
    obtain ⟨k, hk1, hk4⟩ := zmod7_rot_3_0_3 (q m t1) (q m t4)
    apply solves5_of_rot_scaled (by omega : 1 ≤ m) (zmod7_ne_zero_of_not_dvd hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h0)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h1)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h2)
    · simpa [c_vec] using hk4 _ (q_inArc_of_closedArc (by decide) h3)
    · simpa [c_vec] using hk4 _ (q_inArc_of_closedArc (by decide) h4)
  -- Helper: `InClosedArc` len 3 on `A_1` AND len 1 on `A_4` closes via `zmod7_rot_4_0_2`!
  have hclose_402 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t1 t4 : ℤ,
      InClosedArc m t1 (u * d1 0) 3 → InClosedArc m t1 (u * d1 1) 3 → InClosedArc m t1 (u * d1 2) 3 →
      InClosedArc m t4 (u * d1 3) 1 → InClosedArc m t4 (u * d1 4) 1 → Solves5 m d1 := by
    intro u hu t1 t4 h0 h1 h2 h3 h4
    apply solves5_of_unit hu
    obtain ⟨k, hk1, hk4⟩ := zmod7_rot_4_0_2 (q m t1) (q m t4)
    apply solves5_of_rot_scaled (by omega : 1 ≤ m) (zmod7_ne_zero_of_not_dvd hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h0)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h1)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h2)
    · simpa [c_vec] using hk4 _ (q_inArc_of_closedArc (by decide) h3)
    · simpa [c_vec] using hk4 _ (q_inArc_of_closedArc (by decide) h4)
  -- Helper: `InClosedArc` len 1 on `A_1` closes ALL of `case_3_0_2` via `{1, 2, 3}` scaling!
  have hclose_of_arc1 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t : ℤ,
      InClosedArc m t (u * d1 0) 1 → InClosedArc m t (u * d1 1) 1 → InClosedArc m t (u * d1 2) 1 →
      Solves5 m d1 := by
    intro u hu t h0 h1 h2
    have hM := M_pos m; have hN := N_eq m; have hNpos := N_pos m
    set δ1 := (u * d1 3 - u * d1 4) % N m
    set δ2 := (u * d1 4 - u * d1 3) % N m
    have hδ10 : 0 ≤ δ1 := Int.emod_nonneg _ (N_ne_zero m)
    have hδ20 : 0 ≤ δ2 := Int.emod_nonneg _ (N_ne_zero m)
    have hδ1lt : δ1 < N m := Int.emod_lt_of_pos _ hNpos
    have hδ2lt : δ2 < N m := Int.emod_lt_of_pos _ hNpos
    have hsum : δ1 + δ2 = N m ∨ (δ1 = 0 ∧ δ2 = 0) := by
      by_cases h0' : δ1 = 0
      · right; refine ⟨h0', ?_⟩
        have hNd : N m ∣ u * d1 3 - u * d1 4 := Int.dvd_of_emod_eq_zero h0'
        have hNd' : N m ∣ u * d1 4 - u * d1 3 := by
          rw [show u * d1 4 - u * d1 3 = -(u * d1 3 - u * d1 4) by ring]; exact dvd_neg.mpr hNd
        exact Int.emod_eq_zero_of_dvd hNd'
      · left
        have hd : u * d1 4 - u * d1 3 = (N m - δ1) + N m * (-((u * d1 3 - u * d1 4) / N m) - 1) := by
          linarith [Int.emod_add_mul_ediv (u * d1 3 - u * d1 4) (N m)]
        have h2eq : δ2 = N m - δ1 := by
          dsimp only [δ2]; rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    -- Pick `a, b ∈ {3, 4}` with `δ := (u * d1 a - u * d1 b) % N m ≤ N m / 2` (i.e. `2 * δ ≤ 7 * M m`)!
    have hpick : ∀ x y : ℤ, (x = u * d1 3 ∧ y = u * d1 4 ∨ x = u * d1 4 ∧ y = u * d1 3) →
        2 * ((x - y) % N m) ≤ 7 * M m → Solves5 m d1 := by
      intro x y hxy hle_half
      set δ := (x - y) % N m
      have hδ0 : 0 ≤ δ := Int.emod_nonneg _ (N_ne_zero m)
      have hxy_arc : ∀ (c : ℤ) (hc : ¬ (7 : ℤ) ∣ c) (L1 L4 : ℕ),
          (L1 = 2 ∧ L4 = 2 ∨ L1 = 3 ∧ L4 = 1) →
          InClosedArc m (c * t) (c * (u * d1 0)) L1 →
          InClosedArc m (c * t) (c * (u * d1 1)) L1 →
          InClosedArc m (c * t) (c * (u * d1 2)) L1 →
          (InClosedArc m (c * y) (c * x) L4 ∨ InClosedArc m (c * x) (c * y) L4) →
          Solves5 m d1 := by
        intro c hc L1 L4 hL ha0 ha1 ha2 h4
        have hself : ∀ z : ℤ, InClosedArc m z z L4 := fun z => by
          unfold InClosedArc; simp only [sub_self, Int.zero_emod]; positivity
        rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h4 with h4 | h4
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hclose_303 (c * u) (not_seven_dvd_mul hc hu) (c * t) (c * (u * d1 4))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using h4) (by simpa [mul_assoc] using hself _)
            · exact hclose_303 (c * u) (not_seven_dvd_mul hc hu) (c * t) (c * (u * d1 3))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using hself _) (by simpa [mul_assoc] using h4)
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hclose_303 (c * u) (not_seven_dvd_mul hc hu) (c * t) (c * (u * d1 3))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using hself _) (by simpa [mul_assoc] using h4)
            · exact hclose_303 (c * u) (not_seven_dvd_mul hc hu) (c * t) (c * (u * d1 4))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using h4) (by simpa [mul_assoc] using hself _)
        · rcases h4 with h4 | h4
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hclose_402 (c * u) (not_seven_dvd_mul hc hu) (c * t) (c * (u * d1 4))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using h4) (by simpa [mul_assoc] using hself _)
            · exact hclose_402 (c * u) (not_seven_dvd_mul hc hu) (c * t) (c * (u * d1 3))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using hself _) (by simpa [mul_assoc] using h4)
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hclose_402 (c * u) (not_seven_dvd_mul hc hu) (c * t) (c * (u * d1 3))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using hself _) (by simpa [mul_assoc] using h4)
            · exact hclose_402 (c * u) (not_seven_dvd_mul hc hu) (c * t) (c * (u * d1 4))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using h4) (by simpa [mul_assoc] using hself _)
      by_cases h1' : δ ≤ 2 * M m
      · refine hxy_arc 1 (by decide) 2 2 (Or.inl ⟨rfl, rfl⟩) ?_ ?_ ?_ (Or.inl ?_)
        · unfold InClosedArc at h0 ⊢; simp only [one_mul, Nat.cast_one, Nat.cast_ofNat] at h0 ⊢; linarith
        · unfold InClosedArc at h1 ⊢; simp only [one_mul, Nat.cast_one, Nat.cast_ofNat] at h1 ⊢; linarith
        · unfold InClosedArc at h2 ⊢; simp only [one_mul, Nat.cast_one, Nat.cast_ofNat] at h2 ⊢; linarith
        · unfold InClosedArc; simp only [one_mul, Nat.cast_ofNat]; exact h1'
      · by_cases h2' : 2 * δ ≤ 5 * M m
        · -- Multiply by `3`: `6*M < 3*δ ≤ 7.5*M`, so `3*x - 3*y ≡ 3*δ (mod 7*M)` is within `M` of `0`!
          refine hxy_arc 3 (by decide) 3 1 (Or.inr ⟨rfl, rfl⟩)
            (closedArc_mul_nat (k := 3) (L := 1) (by decide) h0)
            (closedArc_mul_nat (k := 3) (L := 1) (by decide) h1)
            (closedArc_mul_nat (k := 3) (L := 1) (by decide) h2) ?_
          by_cases h3δ : 3 * δ ≤ 7 * M m
          · right; unfold InClosedArc
            have hmod : (3 * y - 3 * x) % N m = (N m - 3 * δ) % N m := by
              have hsub : 3 * y - 3 * x = -(3 * (x - y)) := by ring
              rw [hsub]
              have hd : -(3 * (x - y)) = (N m - 3 * δ) + N m * (-(3 * ((x - y) / N m)) - 1) := by
                linarith [Int.emod_add_mul_ediv (x - y) (N m)]
              rw [hd, Int.add_mul_emod_self_left]
            rw [hmod, Int.emod_eq_of_lt (by linarith) (by linarith)]
            simp only [Nat.cast_one, one_mul]; linarith
          · left; unfold InClosedArc
            have hmod : (3 * x - 3 * y) % N m = (3 * δ - N m) % N m := by
              have hd : 3 * x - 3 * y = (3 * δ - N m) + N m * (3 * ((x - y) / N m) + 1) := by
                linarith [Int.emod_add_mul_ediv (x - y) (N m)]
              rw [hd, Int.add_mul_emod_self_left]
            rw [hmod, Int.emod_eq_of_lt (by linarith) (by linarith)]
            simp only [Nat.cast_one, one_mul]; linarith
        · -- Multiply by `2`: `5*M < 2*δ ≤ 7*M`, so `0 ≤ 7*M - 2*δ < 2*M`!
          refine hxy_arc 2 (by decide) 2 2 (Or.inl ⟨rfl, rfl⟩)
            (closedArc_mul_nat (k := 2) (L := 1) (by decide) h0)
            (closedArc_mul_nat (k := 2) (L := 1) (by decide) h1)
            (closedArc_mul_nat (k := 2) (L := 1) (by decide) h2) (Or.inr ?_)
          unfold InClosedArc
          have hmod : (2 * y - 2 * x) % N m = (N m - 2 * δ) % N m := by
            have hd : 2 * y - 2 * x = (N m - 2 * δ) + N m * (-(2 * ((x - y) / N m)) - 1) := by
              linarith [Int.emod_add_mul_ediv (x - y) (N m)]
            rw [hd, Int.add_mul_emod_self_left]
          rw [hmod, Int.emod_eq_of_lt (by linarith) (by linarith)]
          simp only [Nat.cast_ofNat]; linarith
    by_cases hle : 2 * δ1 ≤ 7 * M m
    · exact hpick (u * d1 3) (u * d1 4) (Or.inl ⟨rfl, rfl⟩) hle
    · exact hpick (u * d1 4) (u * d1 3) (Or.inr ⟨rfl, rfl⟩) (by rcases hsum with h | ⟨h1', h2'⟩ <;> linarith)
  -- Helper: given `InClosedArc m t4 (u * d1 3) 2 ∧ InClosedArc m t4 (u * d1 4) 2` from `q(u*(d1 3 - d1 4)) ∈ {0,1,5,6}`
  have harc4_of_q : ∀ (u : ℤ),
      (q m (u * (d1 3 - d1 4)) = 0 ∨ q m (u * (d1 3 - d1 4)) = 1 ∨
       q m (u * (d1 3 - d1 4)) = 5 ∨ q m (u * (d1 3 - d1 4)) = 6) →
      ∃ t4 : ℤ, InClosedArc m t4 (u * d1 3) 2 ∧ InClosedArc m t4 (u * d1 4) 2 := by
    intro u hq
    have hq' : q m (u * d1 3 - u * d1 4) = 0 ∨ q m (u * d1 3 - u * d1 4) = 1 ∨
        q m (u * d1 3 - u * d1 4) = 5 ∨ q m (u * d1 3 - u * d1 4) = 6 := by
      rwa [← mul_sub]
    rcases closedArc_of_q_in_0156 hq' with h | h
    · exact ⟨u * d1 4, h, by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [M_pos m]⟩
    · exact ⟨u * d1 3, by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [M_pos m], h⟩
  rw [← hd10, ← hd11, ← hd12] at hcase
  rcases hcase with hdiff | ⟨hveq, hr2⟩ | ⟨hveq, hr3, hrs⟩
  · obtain ⟨u, hu, t, _, h0, h1, h2⟩ := lem_b3_diff_val hv13_le hdiff
    exact hclose_of_arc1 u hu t h0 h1 h2
  · set h := v7 m (d1 1 - d1 2)
    by_cases hlt : h < m
    · obtain ⟨u, hu, t, _, h1, h0, h2⟩ := lem_b3_ratio2 hlt rfl hveq hr2
      exact hclose_of_arc1 u hu t h0 h1 h2
    · -- Branch 2b: `h = m`, ratio 2 (`e23 = M, e13 = 2*M`)!
      have heq_m : h = m := by omega
      obtain ⟨u, hu, hqu⟩ := exists_unit_set_q_exact heq_m (by decide : (1 : ZMod 7) ≠ 0)
      apply solves5_of_unit hu
      set d2 : Fin 5 → ℤ := fun i => u * d1 i
      have hM1 : M m ∣ d2 1 - d2 2 := by
        rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hM0 : M m ∣ d2 0 - d2 2 := by
        rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hq12 : q m (d2 1 - d2 2) = 1 := by simpa [d2, mul_sub] using hqu
      have hq02 : q m (d2 0 - d2 2) = 2 := by
        have hv0 : v7 m (d2 0 - d2 2) = m := by rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, v7_mul_unit hu]; omega
        have hv1 : v7 m (d2 1 - d2 2) = m := by rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring, v7_mul_unit hu]; omega
        rw [q_eq_r7_of_v7_eq_m hv0, show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, r7_mul_unit hu, hr2,
          mul_left_comm, ← r7_mul_unit hu, show u * (d1 1 - d1 2) = d2 1 - d2 2 by ring,
          ← q_eq_r7_of_v7_eq_m hv1, hq12]
        decide
      have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
        intro i; dsimp only [d2]; push_cast; rw [hmod1' i]
      have hA1_arc2 : ∀ v : ℤ, (∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m) →
          InClosedArc m (v * d2 2) (v * d2 0) 2 ∧ InClosedArc m (v * d2 2) (v * d2 1) 2 ∧
          InClosedArc m (v * d2 2) (v * d2 2) 2 := by
        intro v hvfix
        refine ⟨?_, ?_, ?_⟩
        · unfold InClosedArc; rw [← mul_sub, hvfix _ hM0]
          have hmod := emod_N_eq m (d2 0 - d2 2)
          have hqn : qNat m (d2 0 - d2 2) = 2 := by rw [← q_val, hq02]; rfl
          have hfr : frac m (d2 0 - d2 2) = 0 := (frac_eq_zero_iff m _).mpr hM0
          rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
        · unfold InClosedArc; rw [← mul_sub, hvfix _ hM1]
          have hmod := emod_N_eq m (d2 1 - d2 2)
          have hqn : qNat m (d2 1 - d2 2) = 1 := by rw [← q_val, hq12]; rfl
          have hfr : frac m (d2 1 - d2 2) = 0 := (frac_eq_zero_iff m _).mpr hM1
          rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp only [Nat.cast_ofNat]; linarith [M_pos m]
        · unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [M_pos m]
      by_cases hlt45 : v7 m (d2 3 - d2 4) < m
      · obtain ⟨k1, hk1⟩ := exists_lamLevel_set_q hlt45 rfl 0
        set v := lamLevel m (v7 m (d2 3 - d2 4)) k1
        have hv : ¬ (7 : ℤ) ∣ v := not_seven_dvd_lamLevel hlt45 k1
        have hv1 : 1 ≤ v7 m (d2 3 - d2 4) := by
          rw [show d2 3 - d2 4 = u * e45 by dsimp only [d2, e45]; rw [hd13, hd14]; ring, v7_mul_unit hu]
          exact he45_pos
        have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
          lamLevel_emod_of_dvd_succ hlt45 k1 (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
        obtain ⟨ha0, ha1, ha2⟩ := hA1_arc2 v hvfix
        obtain ⟨t4, ht3, ht4⟩ := harc4_of_q (v * u) (Or.inl (by
          rw [show v * u * (d1 3 - d1 4) = v * (d2 3 - d2 4) by dsimp only [d2]; ring]; exact hk1))
        obtain ⟨k, hk_a1, hk_a4⟩ := zmod7_rot_3_0_3 (q m (v * d2 2)) (q m t4)
        apply solves5_of_unit hv
        apply solves5_of_rot_scaled (by omega : 1 ≤ m)
          (zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hv) (zmod7_ne_zero_of_not_dvd hu)) c_vec
          (fun i => by push_cast; rw [hmod2 i]; ring)
        refine ⟨k, fun i => ?_⟩
        fin_cases i
        · simpa [c_vec] using hk_a1 _ (q_inArc_of_closedArc (by decide) ha0)
        · simpa [c_vec] using hk_a1 _ (q_inArc_of_closedArc (by decide) ha1)
        · simpa [c_vec] using hk_a1 _ (q_inArc_of_closedArc (by decide) ha2)
        · simpa [c_vec, d2, mul_assoc] using hk_a4 _ (q_inArc_of_closedArc (by decide) ht3)
        · simpa [c_vec, d2, mul_assoc] using hk_a4 _ (q_inArc_of_closedArc (by decide) ht4)
      · -- `M m ∣ d2 3 - d2 4`!
        have hM45 : M m ∣ d2 3 - d2 4 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
        by_cases hq_arc : q m (d2 3 - d2 4) = 0 ∨ q m (d2 3 - d2 4) = 1 ∨
            q m (d2 3 - d2 4) = 2 ∨ q m (d2 3 - d2 4) = 5 ∨ q m (d2 3 - d2 4) = 6
        · -- `q(d2 3 - d2 4) ∈ {0, 1, 2, 5, 6}` -> `InClosedArc` len 2 on `A_4`!
          have h4_arc : ∃ t4 : ℤ, InClosedArc m t4 (d2 3) 2 ∧ InClosedArc m t4 (d2 4) 2 := by
            by_cases h2' : q m (d2 3 - d2 4) = 2
            · refine ⟨d2 4, ?_, by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [M_pos m]⟩
              unfold InClosedArc
              have hmod := emod_N_eq m (d2 3 - d2 4)
              have hqn : qNat m (d2 3 - d2 4) = 2 := by rw [← q_val, h2']; rfl
              have hfr : frac m (d2 3 - d2 4) = 0 := (frac_eq_zero_iff m _).mpr hM45
              rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
            · obtain ⟨t4, ht3, ht4⟩ := harc4_of_q u (by
                have : u * (d1 3 - d1 4) = d2 3 - d2 4 := by dsimp only [d2]; ring
                rw [this]
                rcases hq_arc with h | h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact absurd h h2'
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr h)))
              exact ⟨t4, ht3, ht4⟩
          obtain ⟨t4, ht3, ht4⟩ := h4_arc
          obtain ⟨ha0, ha1, ha2⟩ := hA1_arc2 1 (fun z _ => by simp)
          obtain ⟨k, hk_a1, hk_a4⟩ := zmod7_rot_3_0_3 (q m (d2 2)) (q m t4)
          apply solves5_of_rot_scaled (by omega : 1 ≤ m) (zmod7_ne_zero_of_not_dvd hu) c_vec hmod2
          refine ⟨k, fun i => ?_⟩
          fin_cases i
          · simpa [c_vec] using hk_a1 _ (q_inArc_of_closedArc (by decide) (by simpa using ha0))
          · simpa [c_vec] using hk_a1 _ (q_inArc_of_closedArc (by decide) (by simpa using ha1))
          · simpa [c_vec] using hk_a1 _ (q_inArc_of_closedArc (by decide) (by simpa using ha2))
          · simpa [c_vec] using hk_a4 _ (q_inArc_of_closedArc (by decide) ht3)
          · simpa [c_vec] using hk_a4 _ (q_inArc_of_closedArc (by decide) ht4)
        · -- `q(d2 3 - d2 4) ∈ {3, 4}`! Swap `3, 4` if `= 3` so `q(d3 - d4) = 4`!
          have h34 : q m (d2 3 - d2 4) = 3 ∨ q m (d2 3 - d2 4) = 4 := by
            have hfin : ∀ z : ZMod 7, ¬ (z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 5 ∨ z = 6) → z = 3 ∨ z = 4 := by decide
            exact hfin _ hq_arc
          let pswap : Fin 5 ≃ Fin 5 := if q m (d2 3 - d2 4) = 4 then Equiv.refl _ else Equiv.swap 3 4
          apply solves5_of_perm pswap
          set d3 : Fin 5 → ℤ := d2 ∘ pswap
          have hd3_0 : d3 0 = d2 0 := by dsimp only [d3, pswap]; split_ifs <;> rfl
          have hd3_1 : d3 1 = d2 1 := by dsimp only [d3, pswap]; split_ifs <;> rfl
          have hd3_2 : d3 2 = d2 2 := by dsimp only [d3, pswap]; split_ifs <;> rfl
          have hM3_0 : M m ∣ d3 0 - d3 2 := by rw [hd3_0, hd3_2]; exact hM0
          have hM3_1 : M m ∣ d3 1 - d3 2 := by rw [hd3_1, hd3_2]; exact hM1
          have hq3_0 : q m (d3 0 - d3 2) = 2 := by rw [hd3_0, hd3_2]; exact hq02
          have hq3_1 : q m (d3 1 - d3 2) = 1 := by rw [hd3_1, hd3_2]; exact hq12
          have hM3_45 : M m ∣ d3 3 - d3 4 := by
            dsimp only [d3, pswap]; split_ifs
            · exact hM45
            · change M m ∣ d2 4 - d2 3; rw [show d2 4 - d2 3 = -(d2 3 - d2 4) by ring]; exact dvd_neg.mpr hM45
          have hq3_45 : q m (d3 3 - d3 4) = 4 := by
            dsimp only [d3, pswap]; split_ifs with h4'
            · exact h4'
            · change q m (d2 4 - d2 3) = 4
              rw [show d2 4 - d2 3 = -(d2 3 - d2 4) by ring, q_neg_of_dvd m hM45, h34.resolve_right h4']; decide
          have hmod3 : ∀ i : Fin 5, (d3 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
            intro i; dsimp only [d3, pswap]; split_ifs
            · exact hmod2 i
            · fin_cases i <;> simp [hmod2, c_vec, Equiv.swap_apply_def]
          have hnd3_4 : ¬ (7 : ℤ) ∣ d3 4 := fun hd => by
            have h0 : (d3 4 : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
            rw [hmod3 4] at h0; simp [c_vec] at h0
            exact zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hu) (by decide : (4 : ZMod 7) ≠ 0) h0
          have hv42 : 1 ≤ v7 m (2 * d3 4 - d3 2) := v7_pos_of_zmod7_zero (by omega) (by
            push_cast; rw [hmod3 4, hmod3 2]; simp [c_vec]; ring_nf
            have h7 : (7 : ZMod 7) = 0 := by decide
            rw [h7, mul_zero])
          by_cases hbad : M m ∣ 2 * d3 4 - d3 2 ∧ q m (2 * d3 4 - d3 2) = 4
          · -- Multiply all 5 by `2`, apply `lem_m2_dvd ... 0`, close with `zmod7_rot_302_double`!
            apply solves5_of_unit (u := 2) (by decide)
            have hMbad2 : M m ∣ 2 * (2 * d3 4) - 2 * d3 2 := by
              rw [show 2 * (2 * d3 4) - 2 * d3 2 = 2 * (2 * d3 4 - d3 2) by ring]
              exact dvd_mul_of_dvd_right hbad.1 2
            have hqbad2 : q m (2 * (2 * d3 4) - 2 * d3 2) = 1 := by
              rw [show 2 * (2 * d3 4) - 2 * d3 2 = 2 * (2 * d3 4 - d3 2) by ring,
                q_mul_exact m 2 hbad.1, hbad.2]; decide
            obtain ⟨k1, hk1⟩ := lem_m2_dvd hm (not_seven_dvd_mul (by decide) hnd3_4) hMbad2 0 (Or.inl rfl)
            set v := lamLevel m 1 k1
            have hv : ¬ (7 : ℤ) ∣ v := not_seven_dvd_lamLevel (by omega) k1
            have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
              lamLevel_emod_of_dvd_succ (by omega) k1 (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)
            apply solves5_of_unit hv
            have hq_242 : 2 * q m (v * (2 * d3 4)) - q m (v * (2 * d3 2)) = 1 := by
              rw [hk1, hqbad2, sub_zero]
            obtain ⟨k, h2', h1', h0', h4', h3'⟩ :=
              zmod7_rot_302_double (q m (v * (2 * d3 2))) (q m (v * (2 * d3 4))) hq_242
            apply solves5_of_rot_scaled (by omega : 1 ≤ m)
              (zmod7_mul_ne_zero (zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hv) (by decide : (2 : ZMod 7) ≠ 0))
                (zmod7_ne_zero_of_not_dvd hu)) c_vec
              (fun i => by change ((v * (2 * d3 i) : ℤ) : ZMod 7) = _; push_cast; rw [hmod3 i]; ring)
            have hdiff_2v : ∀ x y : ℤ, M m ∣ x - y →
                q m (v * (2 * x)) = q m (v * (2 * y)) + 2 * q m (x - y) := by
              intro x y hMxy
              have hM2 : M m ∣ 2 * (x - y) := dvd_mul_of_dvd_right hMxy 2
              have hMv : M m ∣ v * (2 * x) - v * (2 * y) := by
                rw [show v * (2 * x) - v * (2 * y) = v * (2 * (x - y)) by ring]; exact dvd_mul_of_dvd_right hM2 v
              have hsub := q_sub_of_dvd_M hMv
              rw [show v * (2 * x) - v * (2 * y) = v * (2 * (x - y)) by ring,
                ← q_emod_N m (v * (2 * (x - y))), hvfix _ hM2, q_emod_N, q_mul_exact m 2 hMxy] at hsub
              linear_combination hsub
            have hq0v : q m (v * (2 * d3 0)) = q m (v * (2 * d3 2)) + 4 := by
              rw [hdiff_2v _ _ hM3_0, hq3_0]; ring
            have hq1v : q m (v * (2 * d3 1)) = q m (v * (2 * d3 2)) + 2 := by
              rw [hdiff_2v _ _ hM3_1, hq3_1]; ring
            have hq3v : q m (v * (2 * d3 3)) = q m (v * (2 * d3 4)) + 1 := by
              rw [hdiff_2v _ _ hM3_45, hq3_45]
              have : (2 : ZMod 7) * 4 = 1 := by decide
              rw [this]
            refine ⟨k, fun i => ?_⟩
            fin_cases i
            · simpa [c_vec, hq0v] using h0'
            · simpa [c_vec, hq1v] using h1'
            · simpa [c_vec] using h2'
            · simpa [c_vec, hq3v] using h3'
            · simpa [c_vec] using h4'
          · -- `lem_m2_avoid` avoids `{3, 4}` -> `zmod7_rot_302_gap4`!
            have hnot : M m ∣ 2 * d3 4 - d3 2 →
                q m (2 * d3 4 - d3 2) ∉ ({3, 4} : Finset (ZMod 7)) ∨
                q m (2 * d3 4 - d3 2) - 1 ∉ ({3, 4} : Finset (ZMod 7)) := by
              intro hM; have hne : q m (2 * d3 4 - d3 2) ≠ 4 := fun h4' => hbad ⟨hM, h4'⟩
              have hfin : ∀ z : ZMod 7, z ≠ 4 →
                  z ∉ ({3, 4} : Finset (ZMod 7)) ∨ z - 1 ∉ ({3, 4} : Finset (ZMod 7)) := by decide
              exact hfin _ hne
            obtain ⟨v, hv, hvfix, hv_ok⟩ := lem_m2_avoid hm hnd3_4 hv42 {3, 4} ⟨3, by decide⟩ hnot
            apply solves5_of_unit hv
            have hne3 : 2 * q m (v * d3 4) - q m (v * d3 2) ≠ 3 := fun h => hv_ok (by simp [h])
            have hne4 : 2 * q m (v * d3 4) - q m (v * d3 2) ≠ 4 := fun h => hv_ok (by simp [h])
            obtain ⟨k, h2', h1', h0', h4', h3'⟩ :=
              zmod7_rot_302_gap4 (q m (v * d3 2)) (q m (v * d3 4)) ⟨hne3, hne4⟩
            apply solves5_of_rot_scaled (by omega : 1 ≤ m)
              (zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hv) (zmod7_ne_zero_of_not_dvd hu)) c_vec
              (fun i => by push_cast; rw [hmod3 i]; ring)
            have hdiff_v : ∀ x y : ℤ, M m ∣ x - y →
                q m (v * x) = q m (v * y) + q m (x - y) := by
              intro x y hMxy
              have hMv : M m ∣ v * x - v * y := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hMxy v
              have hsub := q_sub_of_dvd_M hMv
              rw [← mul_sub, ← q_emod_N m (v * (x - y)), hvfix _ hMxy, q_emod_N] at hsub
              linear_combination hsub
            have hq0v : q m (v * d3 0) = q m (v * d3 2) + 2 := by rw [hdiff_v _ _ hM3_0, hq3_0]
            have hq1v : q m (v * d3 1) = q m (v * d3 2) + 1 := by rw [hdiff_v _ _ hM3_1, hq3_1]
            have hq3v : q m (v * d3 3) = q m (v * d3 4) + 4 := by rw [hdiff_v _ _ hM3_45, hq3_45]
            refine ⟨k, fun i => ?_⟩
            fin_cases i
            · simpa [c_vec, hq0v] using h0'
            · simpa [c_vec, hq1v] using h1'
            · simpa [c_vec] using h2'
            · simpa [c_vec, hq3v] using h3'
            · simpa [c_vec] using h4'
  · -- Branch 3: `v7(d1 0 - d1 2) = v7(d1 1 - d1 2) = h`, `r7(d1 0 - d1 2) = 3 * r7(d1 1 - d1 2)`
    set h := v7 m (d1 1 - d1 2)
    by_cases hlt : h < m
    · -- Branch 3a: `h < m`, so `¬ ∀ a b, a ≠ b → v7(b3 a - b3 b) = m`, hence `s = r7 m e45`!
      have hs_eq : s = r7 m e45 := by
        dsimp only [s]; rw [if_neg]
        intro hall
        have h1 := hall (p3 1) (p3 2) (fun h' => absurd (p3.injective h') (by decide))
        rw [← hd11, ← hd12] at h1; omega
      rw [hs_eq] at hrs
      by_cases hlt_e : v7 m e45 < h
      · -- `v7 e45 < h < m`: `lem_b3_ratio3`, then `lamLevel m (v7 e45)` sets `q(e45) = 0`!
        obtain ⟨k1, _, t1, ha1, ha0, ha2⟩ := lem_b3_ratio3 hlt rfl hveq hr3
        set u1 := lamLevel m h k1
        have hu1 : ¬ (7 : ℤ) ∣ u1 := not_seven_dvd_lamLevel hlt k1
        have hve1 : v7 m (u1 * e45) = v7 m e45 := v7_mul_unit hu1
        obtain ⟨k2, hk2⟩ := exists_lamLevel_set_q (by omega : v7 m e45 < m) hve1 0
        set u2 := lamLevel m (v7 m e45) k2
        have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel (by omega) k2
        have hfix_sub : ∀ x y : ℤ, (7 : ℤ) ^ h ∣ x - y →
            InClosedArc m y x 2 → InClosedArc m (u2 * y) (u2 * x) 2 := by
          intro x y hd harc
          unfold InClosedArc at harc ⊢
          rw [← mul_sub, lamLevel_emod_of_dvd_succ (by omega : v7 m e45 < m) k2
            (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega : v7 m e45 + 1 ≤ h)) hd)]
          exact harc
        have hpd : ∀ a b : Fin 3, (7 : ℤ) ^ h ∣ u1 * d1 (a.castLE (by decide)) - u1 * d1 (b.castLE (by decide)) := by
          intro a b; rw [← mul_sub]; apply dvd_mul_of_dvd_right
          have h02 : (7 : ℤ) ^ h ∣ d1 0 - d1 2 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
          have h12 : (7 : ℤ) ^ h ∣ d1 1 - d1 2 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
          have h01 : (7 : ℤ) ^ h ∣ d1 0 - d1 1 := by
            rw [show d1 0 - d1 1 = (d1 0 - d1 2) - (d1 1 - d1 2) by ring]; exact dvd_sub h02 h12
          fin_cases a <;> fin_cases b
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 0; simp
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 1; exact h01
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 2; exact h02
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 0; rw [show d1 1 - d1 0 = -(d1 0 - d1 1) by ring]; exact dvd_neg.mpr h01
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 1; simp
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 2; exact h12
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 0; rw [show d1 2 - d1 0 = -(d1 0 - d1 2) by ring]; exact dvd_neg.mpr h02
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 1; rw [show d1 2 - d1 1 = -(d1 1 - d1 2) by ring]; exact dvd_neg.mpr h12
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 2; simp
        have hpair : ∀ x y : ℤ, InClosedArc m t1 x 2 → InClosedArc m t1 y 2 →
            InClosedArc m y x 2 ∨ InClosedArc m x y 2 := by
          intro x y hx hy; unfold InClosedArc at hx hy ⊢; simp only [Nat.cast_ofNat] at hx hy ⊢
          set dx := (x - t1) % N m; set dy := (y - t1) % N m
          have hdx0 : 0 ≤ dx := Int.emod_nonneg _ (N_ne_zero m)
          have hdy0 : 0 ≤ dy := Int.emod_nonneg _ (N_ne_zero m)
          have hN := N_eq m; have hM := M_pos m
          by_cases hle : dy ≤ dx
          · left; rw [show x - y = (x - t1) - (y - t1) by ring, Int.sub_emod,
              Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
          · right; rw [show y - x = (y - t1) - (x - t1) by ring, Int.sub_emod,
              Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
        have h01 := (hpair _ _ ha0 ha1).imp (hfix_sub _ _ (hpd 0 1)) (hfix_sub _ _ (hpd 1 0))
        have h02 := (hpair _ _ ha0 ha2).imp (hfix_sub _ _ (hpd 0 2)) (hfix_sub _ _ (hpd 2 0))
        have h12 := (hpair _ _ ha1 ha2).imp (hfix_sub _ _ (hpd 1 2)) (hfix_sub _ _ (hpd 2 1))
        obtain ⟨t2, _, hb0, hb1, hb2⟩ := closedArc_of_three_pairs (L := 2) (by decide) h01.symm h02.symm h12.symm
        obtain ⟨t4, ht3, ht4⟩ := harc4_of_q (u2 * u1) (Or.inl (by
          rw [show u2 * u1 * (d1 3 - d1 4) = u2 * (u1 * e45) by dsimp only [e45]; rw [hd13, hd14]; ring]; exact hk2))
        exact hclose_303 (u2 * u1) (not_seven_dvd_mul hu2 hu1) t2 t4
          (by simpa [mul_assoc] using hb0) (by simpa [mul_assoc] using hb1)
          (by simpa [mul_assoc] using hb2) ht3 ht4
      · by_cases hgt_e : h < v7 m e45
        · -- `h < v7 e45`: `set_e_zero_or_M e45`, then `lem_b3_ratio3`!
          obtain ⟨u1, hu1, hqu1⟩ := set_e_zero_or_M (m := m) e45
          have hv1' : v7 m (u1 * d1 1 - u1 * d1 2) = h := by rw [← mul_sub, v7_mul_unit hu1]
          have hv0' : v7 m (u1 * d1 0 - u1 * d1 2) = h := by rw [← mul_sub, v7_mul_unit hu1]; exact hveq
          have hr3' : r7 m (u1 * d1 0 - u1 * d1 2) = 3 * r7 m (u1 * d1 1 - u1 * d1 2) := by
            rw [← mul_sub, ← mul_sub, r7_mul_unit hu1, r7_mul_unit hu1, hr3]; ring
          obtain ⟨k2, _, t2, hb1, hb0, hb2⟩ := lem_b3_ratio3 hlt hv1' hv0' hr3'
          set u2 := lamLevel m h k2
          have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel hlt k2
          have he45_fix : (u2 * (u1 * e45)) % N m = (u1 * e45) % N m :=
            lamLevel_emod_of_dvd_succ hlt k2
              (dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u1)
          have hq45 : q m ((u2 * u1) * (d1 3 - d1 4)) = 0 ∨ q m ((u2 * u1) * (d1 3 - d1 4)) = 1 := by
            rw [show (u2 * u1) * (d1 3 - d1 4) = u2 * (u1 * e45) by dsimp only [e45]; rw [hd13, hd14]; ring,
              ← q_emod_N, he45_fix, q_emod_N]
            rcases hqu1 with h0 | ⟨_, h1⟩
            · left; exact h0
            · right; exact h1
          obtain ⟨t4, ht3, ht4⟩ := harc4_of_q (u2 * u1) (hq45.elim Or.inl (fun h => Or.inr (Or.inl h)))
          exact hclose_303 (u2 * u1) (not_seven_dvd_mul hu2 hu1) t2 t4
            (by simpa [mul_assoc] using hb0) (by simpa [mul_assoc] using hb1)
            (by simpa [mul_assoc] using hb2) ht3 ht4
        · -- `v7 e45 = h < m`: `r7(σ * e45) = r7(d1 0 - d1 2)`, set `f = σ*e45 - (d1 0 - d1 2)`, then `lem_b3_ratio3`!
          have hve_eq : v7 m e45 = h := by omega
          set σ : ℤ := if r7 m (d1 0 - d1 2) = r7 m e45 then 1 else -1
          have hσ_r : r7 m (σ * e45) = r7 m (d1 0 - d1 2) := by
            dsimp only [σ]; split_ifs with h1
            · rw [one_mul, h1]
            · rw [neg_one_mul, r7_neg]; exact (hrs.resolve_left h1).symm
          set f := σ * e45 - (d1 0 - d1 2)
          have hf_gt : h < v7 m f := by
            have hp1 : (7 : ℤ) ^ h ∣ σ * e45 :=
              dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) σ
            have hp2 : (7 : ℤ) ^ h ∣ d1 0 - d1 2 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
            have h7div : (7 : ℤ) ∣ (σ * e45) / (7 : ℤ) ^ h - (d1 0 - d1 2) / (7 : ℤ) ^ h := by
              have hcast : (((σ * e45) / (7 : ℤ) ^ h - (d1 0 - d1 2) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = 0 := by
                push_cast
                have hvσ : v7 m (σ * e45) = h := by dsimp only [σ]; split_ifs <;> simp [v7_neg, hve_eq]
                have h1 : (((σ * e45) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (σ * e45) := by unfold r7; rw [hvσ]
                have h2 : (((d1 0 - d1 2) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (d1 0 - d1 2) := by unfold r7; rw [hveq]
                rw [h1, h2, hσ_r, sub_self]
              exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hcast
            obtain ⟨t, ht⟩ := h7div
            have hpf : (7 : ℤ) ^ (h + 1) ∣ f := by
              refine ⟨t, ?_⟩
              have he1 := (Int.mul_ediv_cancel' hp1).symm
              have he2 := (Int.mul_ediv_cancel' hp2).symm
              rw [pow_succ, mul_assoc, ← ht]; dsimp only [f]; linear_combination he1 - he2
            by_contra hle
            exact not_pow_seven_dvd_of_v7_lt (by omega : v7 m f ≤ m) (by omega : v7 m f < h + 1) hpf
          obtain ⟨u1, hu1, hqu1⟩ := set_e_zero_or_M (m := m) f
          have hv1' : v7 m (u1 * d1 1 - u1 * d1 2) = h := by rw [← mul_sub, v7_mul_unit hu1]
          have hv0' : v7 m (u1 * d1 0 - u1 * d1 2) = h := by rw [← mul_sub, v7_mul_unit hu1]; exact hveq
          have hr3' : r7 m (u1 * d1 0 - u1 * d1 2) = 3 * r7 m (u1 * d1 1 - u1 * d1 2) := by
            rw [← mul_sub, ← mul_sub, r7_mul_unit hu1, r7_mul_unit hu1, hr3]; ring
          obtain ⟨k2, hqy_056, t2, hb1, hb0, hb2⟩ := lem_b3_ratio3 hlt hv1' hv0' hr3'
          set u2 := lamLevel m h k2
          have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel hlt k2
          have hpf1 : (7 : ℤ) ^ (h + 1) ∣ u1 * f :=
            dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u1
          have hfixf : (u2 * (u1 * f)) % N m = (u1 * f) % N m := lamLevel_emod_of_dvd_succ hlt k2 hpf1
          have hqf2 : q m (u2 * (u1 * f)) = 0 ∨ (M m ∣ u2 * (u1 * f) ∧ q m (u2 * (u1 * f)) = 1) := by
            rcases hqu1 with h0 | ⟨hM, h1⟩
            · left; rw [← q_emod_N, hfixf, q_emod_N]; exact h0
            · right; refine ⟨dvd_mul_of_dvd_right hM u2, ?_⟩; rw [← q_emod_N, hfixf, q_emod_N]; exact h1
          have hqσ_e : q m ((u2 * u1) * (σ * e45)) = 0 ∨ q m ((u2 * u1) * (σ * e45)) = 1 ∨
              q m ((u2 * u1) * (σ * e45)) = 5 ∨ q m ((u2 * u1) * (σ * e45)) = 6 := by
            have heq : (u2 * u1) * (σ * e45) = u2 * (u1 * d1 0 - u1 * d1 2) + u2 * (u1 * f) := by
              dsimp only [f]; ring
            rw [heq]
            rcases q_add_of_zero_or_M (x := u2 * (u1 * d1 0 - u1 * d1 2)) hqf2 with h0' | h1'
            · rw [h0']; rcases hqy_056 with h | h | h
              · left; exact h
              · right; right; left; exact h
              · right; right; right; exact h
            · rw [h1']; rcases hqy_056 with h | h | h <;> rw [h]
              · right; left; decide
              · right; right; right; decide
              · left; decide
          have hqe45 : q m ((u2 * u1) * (d1 3 - d1 4)) = 0 ∨ q m ((u2 * u1) * (d1 3 - d1 4)) = 1 ∨
              q m ((u2 * u1) * (d1 3 - d1 4)) = 5 ∨ q m ((u2 * u1) * (d1 3 - d1 4)) = 6 := by
            rw [show (u2 * u1) * (d1 3 - d1 4) = (u2 * u1) * e45 by dsimp only [e45]; rw [hd13, hd14]]
            dsimp only [σ] at hqσ_e; split_ifs at hqσ_e
            · simpa using hqσ_e
            · have hndM : ¬ M m ∣ (u2 * u1) * e45 := by
                intro hM
                have hvw : v7 m ((u2 * u1) * e45) = h := by rw [v7_mul_unit (not_seven_dvd_mul hu2 hu1), hve_eq]
                exact not_pow_seven_dvd_of_v7_lt (by omega : v7 m ((u2 * u1) * e45) ≤ m) (by omega) hM
              have hneg := q_neg_of_not_dvd m hndM
              rw [show (u2 * u1) * (-1 * e45) = -((u2 * u1) * e45) by ring, hneg] at hqσ_e
              have hfin : ∀ z : ZMod 7, (-z - 1 = 0 ∨ -z - 1 = 1 ∨ -z - 1 = 5 ∨ -z - 1 = 6) →
                  z = 0 ∨ z = 1 ∨ z = 5 ∨ z = 6 := by decide
              exact hfin _ hqσ_e
          obtain ⟨t4, ht3, ht4⟩ := harc4_of_q (u2 * u1) hqe45
          exact hclose_303 (u2 * u1) (not_seven_dvd_mul hu2 hu1) t2 t4
            (by simpa [mul_assoc] using hb0) (by simpa [mul_assoc] using hb1)
            (by simpa [mul_assoc] using hb2) ht3 ht4
    · -- Branch 3b: `h = m`, ratio 3 -> ALL pairwise valuations in `A_1` equal `m`, so `s = 3 * r7 e45`, `r7 e23 = ±r7 e45`!
      have heq_m : h = m := by omega
      have hall_m : ∀ a b : Fin 3, a ≠ b → v7 m (b3 a - b3 b) = m := by
        intro a b hab
        have h02 : v7 m (d1 0 - d1 2) = m := by omega
        have h12 : v7 m (d1 1 - d1 2) = m := heq_m
        have h01 : v7 m (d1 0 - d1 1) = m := by
          have hle : v7 m (d1 0 - d1 1) ≤ m := (v7_le_m_iff m _).mpr (hdist1 0 1 (by decide))
          have hge : m ≤ v7 m (d1 0 - d1 1) := by
            have := v7_le_of_add (m := m) (d1 0 - d1 2) (-(d1 1 - d1 2))
            rw [v7_neg] at this
            rw [show d1 0 - d1 1 = (d1 0 - d1 2) + (-(d1 1 - d1 2)) by ring]; omega
          omega
        obtain ⟨a', ha'⟩ := p3.surjective a; obtain ⟨b', hb'⟩ := p3.surjective b
        subst ha'; subst hb'
        have hab' : a' ≠ b' := fun h' => hab (congrArg p3 h')
        fin_cases a' <;> fin_cases b'
        · exact absurd rfl hab'
        · change v7 m (b3 (p3 0) - b3 (p3 1)) = m; rw [← hd10, ← hd11]; exact h01
        · change v7 m (b3 (p3 0) - b3 (p3 2)) = m; rw [← hd10, ← hd12]; exact h02
        · change v7 m (b3 (p3 1) - b3 (p3 0)) = m; rw [← hd11, ← hd10, v7_sub_comm]; exact h01
        · exact absurd rfl hab'
        · change v7 m (b3 (p3 1) - b3 (p3 2)) = m; rw [← hd11, ← hd12]; exact h12
        · change v7 m (b3 (p3 2) - b3 (p3 0)) = m; rw [← hd12, ← hd10, v7_sub_comm]; exact h02
        · change v7 m (b3 (p3 2) - b3 (p3 1)) = m; rw [← hd12, ← hd11, v7_sub_comm]; exact h12
        · exact absurd rfl hab'
      have hs_eq : s = 3 * r7 m e45 := by dsimp only [s]; rw [if_pos hall_m]
      rw [hs_eq, hr3] at hrs
      have hre23 : r7 m (d1 1 - d1 2) = r7 m e45 ∨ r7 m (d1 1 - d1 2) = -r7 m e45 := by
        have hfin : ∀ a b : ZMod 7, (3 * a = 3 * b ∨ 3 * a = -(3 * b)) → a = b ∨ a = -b := by decide
        exact hfin _ _ hrs
      obtain ⟨u, hu, hqu⟩ := exists_unit_set_q_exact heq_m (by decide : (1 : ZMod 7) ≠ 0)
      have hM1 : M m ∣ u * (d1 1 - d1 2) := dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hM0 : M m ∣ u * (d1 0 - d1 2) := dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u
      have hv0 : v7 m (u * (d1 0 - d1 2)) = m := by rw [v7_mul_unit hu]; omega
      have hv1 : v7 m (u * (d1 1 - d1 2)) = m := by rw [v7_mul_unit hu]; omega
      have hq0 : q m (u * (d1 0 - d1 2)) = 3 := by
        rw [q_eq_r7_of_v7_eq_m hv0, r7_mul_unit hu, hr3, mul_left_comm, ← r7_mul_unit hu,
          ← q_eq_r7_of_v7_eq_m hv1, hqu]
        decide
      have hA1_arc3 : ∀ v : ℤ, (∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m) →
          InClosedArc m ((v * u) * d1 2) ((v * u) * d1 0) 3 ∧
          InClosedArc m ((v * u) * d1 2) ((v * u) * d1 1) 3 ∧
          InClosedArc m ((v * u) * d1 2) ((v * u) * d1 2) 3 := by
        intro v hvfix
        refine ⟨?_, ?_, ?_⟩
        · unfold InClosedArc; rw [show (v * u) * d1 0 - (v * u) * d1 2 = v * (u * (d1 0 - d1 2)) by ring, hvfix _ hM0]
          have hmod := emod_N_eq m (u * (d1 0 - d1 2))
          have hqn : qNat m (u * (d1 0 - d1 2)) = 3 := by rw [← q_val, hq0]; rfl
          have hfr : frac m (u * (d1 0 - d1 2)) = 0 := (frac_eq_zero_iff m _).mpr hM0
          rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
        · unfold InClosedArc; rw [show (v * u) * d1 1 - (v * u) * d1 2 = v * (u * (d1 1 - d1 2)) by ring, hvfix _ hM1]
          have hmod := emod_N_eq m (u * (d1 1 - d1 2))
          have hqn : qNat m (u * (d1 1 - d1 2)) = 1 := by rw [← q_val, hqu]; rfl
          have hfr : frac m (u * (d1 1 - d1 2)) = 0 := (frac_eq_zero_iff m _).mpr hM1
          rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp only [Nat.cast_ofNat]; linarith [M_pos m]
        · unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [M_pos m]
      by_cases hlt45 : v7 m e45 < m
      · have hve_u : v7 m (u * e45) = v7 m e45 := v7_mul_unit hu
        obtain ⟨k1, hk1⟩ := exists_lamLevel_set_q hlt45 hve_u 0
        set v := lamLevel m (v7 m e45) k1
        have hv : ¬ (7 : ℤ) ∣ v := not_seven_dvd_lamLevel hlt45 k1
        have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
          lamLevel_emod_of_dvd_succ hlt45 k1 (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
        obtain ⟨ha0, ha1, ha2⟩ := hA1_arc3 v hvfix
        have hq0' : q m ((v * u) * d1 3 - (v * u) * d1 4) = 0 := by
          rw [show (v * u) * d1 3 - (v * u) * d1 4 = v * (u * e45) by dsimp only [e45]; rw [hd13, hd14]; ring]; exact hk1
        rcases closedArc_of_q_in_06 (Or.inl hq0') with h4a | h4b
        · exact hclose_402 (v * u) (not_seven_dvd_mul hv hu) ((v * u) * d1 2) ((v * u) * d1 4) ha0 ha1 ha2 h4a
            (by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [M_pos m])
        · exact hclose_402 (v * u) (not_seven_dvd_mul hv hu) ((v * u) * d1 2) ((v * u) * d1 3) ha0 ha1 ha2
            (by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [M_pos m]) h4b
      · -- `v7 e45 = m`: `q(u * e45) = ±1 ∈ {1, 6}` -> `InClosedArc` len 1 on `A_4`!
        have hve_m : v7 m (u * e45) = m := by rw [v7_mul_unit hu]; omega
        have hM45 : M m ∣ u * e45 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
        have hq45 : q m (u * e45) = 1 ∨ q m (u * e45) = 6 := by
          rw [q_eq_r7_of_v7_eq_m hve_m, r7_mul_unit hu]
          have h1 : (u : ZMod 7) * r7 m (d1 1 - d1 2) = 1 := by
            rw [← r7_mul_unit hu, ← q_eq_r7_of_v7_eq_m hv1, hqu]
          rcases hre23 with h | h
          · left; rw [← h, h1]
          · right; have : (u : ZMod 7) * r7 m e45 = -1 := by
              have h' : r7 m e45 = -r7 m (d1 1 - d1 2) := by rw [h, neg_neg]
              rw [h', mul_neg, h1]
            rw [this]; decide
        obtain ⟨ha0, ha1, ha2⟩ := hA1_arc3 1 (fun z _ => by simp)
        have h4_arc : ∃ t4 : ℤ, InClosedArc m t4 (u * d1 3) 1 ∧ InClosedArc m t4 (u * d1 4) 1 := by
          rcases hq45 with h1' | h6'
          · refine ⟨u * d1 4, ?_, by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [M_pos m]⟩
            unfold InClosedArc; rw [show u * d1 3 - u * d1 4 = u * e45 by dsimp only [e45]; rw [hd13, hd14]; ring]
            have hmod := emod_N_eq m (u * e45)
            have hqn : qNat m (u * e45) = 1 := by rw [← q_val, h1']; rfl
            have hfr : frac m (u * e45) = 0 := (frac_eq_zero_iff m _).mpr hM45
            rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
          · have hq6' : q m (u * d1 3 - u * d1 4) = 6 := by
              rw [show u * d1 3 - u * d1 4 = u * e45 by dsimp only [e45]; rw [hd13, hd14]; ring]; exact h6'
            rcases closedArc_of_q_in_06 (Or.inr hq6') with h | h
            · exact ⟨u * d1 4, h, by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [M_pos m]⟩
            · exact ⟨u * d1 3, by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [M_pos m], h⟩
        obtain ⟨t4, ht3, ht4⟩ := h4_arc
        exact hclose_402 u hu (u * d1 2) t4 (by simpa using ha0) (by simpa using ha1) (by simpa using ha2) ht3 ht4

private lemma zmod7_rot_66a (q1 q3 q4 : ZMod 7)
    (hnb : (2 * q1 - q3, 2 * q4 - q1) ∉
      ({(4, 2), (4, 4), (5, 4), (6, 4), (6, 6)} : Finset (ZMod 7 × ZMod 7))) :
    ∃ k : ZMod 7,
      (q1 + k ≠ 0 ∧ q1 + k ≠ 6) ∧ (q1 + 2 + k ≠ 0 ∧ q1 + 2 + k ≠ 6) ∧
      (q3 + k * 2 ≠ 0 ∧ q3 + k * 2 ≠ 6) ∧ (q3 + 1 + k * 2 ≠ 0 ∧ q3 + 1 + k * 2 ≠ 6) ∧
      (q4 + k * 4 ≠ 0 ∧ q4 + k * 4 ≠ 6) := by
  revert q1 q3 q4 hnb; decide

private lemma zmod7_rot_66b (q1 q3 q4 : ZMod 7) (h24 : 2 * q1 - q3 ≠ 2 ∧ 2 * q1 - q3 ≠ 4) :
    ∃ k : ZMod 7,
      (q1 + k ≠ 0 ∧ q1 + k ≠ 6) ∧ (q1 + 1 + k ≠ 0 ∧ q1 + 1 + k ≠ 6) ∧
      (q3 + k * 2 ≠ 0 ∧ q3 + k * 2 ≠ 6) ∧ (q3 + 2 + k * 2 ≠ 0 ∧ q3 + 2 + k * 2 ≠ 6) ∧
      (q4 + k * 4 ≠ 0 ∧ q4 + k * 4 ≠ 6) := by
  revert q1 q3 q4 h24; decide

/-- Section 6.6: `|A_1| = 2, |A_2| = 2, |A_4| = 1` (`d 0..1` ≡ 1, `d 2..3` ≡ 2, `d 4` ≡ 4 mod 7). -/
lemma case_2_2_1 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod0 : (d 0 : ZMod 7) = 1) (hmod1 : (d 1 : ZMod 7) = 1)
    (hmod2 : (d 2 : ZMod 7) = 2) (hmod3 : (d 3 : ZMod 7) = 2)
    (hmod4 : (d 4 : ZMod 7) = 4)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    Solves5 m d := by
  let c_vec : Fin 5 → ZMod 7 := ![1, 1, 2, 2, 4]
  have hmod : ∀ i : Fin 5, (d i : ZMod 7) = c_vec i := by
    intro i; fin_cases i <;> simpa [c_vec] using ‹_›
  -- Helper: if `InClosedArc` len 1 on `{0, 1}` AND len 1 on `{2, 3}`, close via `zmod7_rot_2_2_1`!
  have hclose_221 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t1 t2 : ℤ,
      InClosedArc m t1 (u * d 0) 1 → InClosedArc m t1 (u * d 1) 1 →
      InClosedArc m t2 (u * d 2) 1 → InClosedArc m t2 (u * d 3) 1 → Solves5 m d := by
    intro u hu t1 t2 h0 h1 h2 h3
    apply solves5_of_unit hu
    obtain ⟨k, hk1, hk2, hk4⟩ := zmod7_rot_2_2_1 (q m t1) (q m t2) (q m (u * d 4))
    apply solves5_of_rot_scaled (by omega : 1 ≤ m) (zmod7_ne_zero_of_not_dvd hu) c_vec
      (fun i => by push_cast; rw [hmod i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h0)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h1)
    · simpa [c_vec] using hk2 _ (q_inArc_of_closedArc (by decide) h2)
    · simpa [c_vec] using hk2 _ (q_inArc_of_closedArc (by decide) h3)
    · simpa [c_vec] using hk4
  -- Helper: `q m (x - y) ∈ {0, 6}` or `(M m ∣ x - y ∧ q m (x - y) = 1)` gives `InClosedArc ... 1`!
  have harc1_pair : ∀ x y : ℤ,
      (q m (x - y) = 0 ∨ q m (x - y) = 6 ∨ (M m ∣ x - y ∧ q m (x - y) = 1)) →
      ∃ t : ℤ, InClosedArc m t x 1 ∧ InClosedArc m t y 1 := by
    intro x y hq
    rcases hq with h0 | h6 | ⟨hM, h1⟩
    · rcases closedArc_of_q_in_06 (Or.inl h0) with h | h
      · exact ⟨y, h, by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [M_pos m]⟩
      · exact ⟨x, by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [M_pos m], h⟩
    · rcases closedArc_of_q_in_06 (Or.inr h6) with h | h
      · exact ⟨y, h, by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [M_pos m]⟩
      · exact ⟨x, by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [M_pos m], h⟩
    · refine ⟨y, ?_, by unfold InClosedArc; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [M_pos m]⟩
      unfold InClosedArc
      have hmod := emod_N_eq m (x - y)
      have hqn : qNat m (x - y) = 1 := by rw [← q_val, h1]; rfl
      have hfr : frac m (x - y) = 0 := (frac_eq_zero_iff m _).mpr hM
      rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
  set e12 := d 0 - d 1
  set e34 := d 2 - d 3
  have hv12_le : v7 m e12 ≤ m := (v7_le_m_iff m e12).mpr (hdist 0 1 (by decide))
  have hv34_le : v7 m e34 ≤ m := (v7_le_m_iff m e34).mpr (hdist 2 3 (by decide))
  by_cases hlt1 : v7 m e12 < v7 m e34
  · obtain ⟨u1, hu1, hqu1⟩ := set_e_zero_or_M (m := m) e34
    have hv12' : v7 m (u1 * e12) = v7 m e12 := v7_mul_unit hu1
    obtain ⟨k2, hk2⟩ := exists_lamLevel_set_q (by omega : v7 m e12 < m) hv12' 0
    set u2 := lamLevel m (v7 m e12) k2
    have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel (by omega) k2
    have hfix : (u2 * (u1 * e34)) % N m = (u1 * e34) % N m :=
      lamLevel_emod_of_dvd_succ (by omega) k2
        (dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u1)
    have hq34 : q m ((u2 * u1) * d 2 - (u2 * u1) * d 3) = 0 ∨
        (M m ∣ (u2 * u1) * d 2 - (u2 * u1) * d 3 ∧ q m ((u2 * u1) * d 2 - (u2 * u1) * d 3) = 1) := by
      rw [show (u2 * u1) * d 2 - (u2 * u1) * d 3 = u2 * (u1 * e34) by dsimp only [e34]; ring]
      rcases hqu1 with h0 | ⟨hM, h1⟩
      · left; rw [← q_emod_N, hfix, q_emod_N]; exact h0
      · right; refine ⟨dvd_mul_of_dvd_right hM u2, ?_⟩; rw [← q_emod_N, hfix, q_emod_N]; exact h1
    obtain ⟨t1, ht0, ht1⟩ := harc1_pair ((u2 * u1) * d 0) ((u2 * u1) * d 1) (Or.inl (by
      rw [show (u2 * u1) * d 0 - (u2 * u1) * d 1 = u2 * (u1 * e12) by dsimp only [e12]; ring]; exact hk2))
    obtain ⟨t2, ht2, ht3⟩ := harc1_pair ((u2 * u1) * d 2) ((u2 * u1) * d 3)
      (hq34.elim Or.inl (fun h => Or.inr (Or.inr h)))
    exact hclose_221 (u2 * u1) (not_seven_dvd_mul hu2 hu1) t1 t2 ht0 ht1 ht2 ht3
  by_cases hlt2 : v7 m e34 < v7 m e12
  · obtain ⟨u1, hu1, hqu1⟩ := set_e_zero_or_M (m := m) e12
    have hv34' : v7 m (u1 * e34) = v7 m e34 := v7_mul_unit hu1
    obtain ⟨k2, hk2⟩ := exists_lamLevel_set_q (by omega : v7 m e34 < m) hv34' 0
    set u2 := lamLevel m (v7 m e34) k2
    have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel (by omega) k2
    have hfix : (u2 * (u1 * e12)) % N m = (u1 * e12) % N m :=
      lamLevel_emod_of_dvd_succ (by omega) k2
        (dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u1)
    have hq12 : q m ((u2 * u1) * d 0 - (u2 * u1) * d 1) = 0 ∨
        (M m ∣ (u2 * u1) * d 0 - (u2 * u1) * d 1 ∧ q m ((u2 * u1) * d 0 - (u2 * u1) * d 1) = 1) := by
      rw [show (u2 * u1) * d 0 - (u2 * u1) * d 1 = u2 * (u1 * e12) by dsimp only [e12]; ring]
      rcases hqu1 with h0 | ⟨hM, h1⟩
      · left; rw [← q_emod_N, hfix, q_emod_N]; exact h0
      · right; refine ⟨dvd_mul_of_dvd_right hM u2, ?_⟩; rw [← q_emod_N, hfix, q_emod_N]; exact h1
    obtain ⟨t1, ht0, ht1⟩ := harc1_pair ((u2 * u1) * d 0) ((u2 * u1) * d 1)
      (hq12.elim Or.inl (fun h => Or.inr (Or.inr h)))
    obtain ⟨t2, ht2, ht3⟩ := harc1_pair ((u2 * u1) * d 2) ((u2 * u1) * d 3) (Or.inl (by
      rw [show (u2 * u1) * d 2 - (u2 * u1) * d 3 = u2 * (u1 * e34) by dsimp only [e34]; ring]; exact hk2))
    exact hclose_221 (u2 * u1) (not_seven_dvd_mul hu2 hu1) t1 t2 ht0 ht1 ht2 ht3
  -- Now `v7 m e12 = v7 m e34 = h ≤ m`! Flip `(0, 1)` / `(2, 3)` so `r7 e12, r7 e34 ∈ {1, 2, 4}`!
  have hveq : v7 m e12 = v7 m e34 := by omega
  let p1 : Fin 5 ≃ Fin 5 :=
    if r7 m e12 = 1 ∨ r7 m e12 = 2 ∨ r7 m e12 = 4 then Equiv.refl _ else Equiv.swap 0 1
  let p2 : Fin 5 ≃ Fin 5 :=
    if r7 m e34 = 1 ∨ r7 m e34 = 2 ∨ r7 m e34 = 4 then Equiv.refl _ else Equiv.swap 2 3
  apply solves5_of_perm (p1.trans p2)
  set d1 : Fin 5 → ℤ := d ∘ (p1.trans p2)
  have hmod1' : ∀ i : Fin 5, (d1 i : ZMod 7) = c_vec i := by
    intro i; dsimp only [d1, p1, p2]
    split_ifs <;> fin_cases i <;> simp [hmod0, hmod1, hmod2, hmod3, hmod4, c_vec, Equiv.swap_apply_def]
  set f12 := d1 0 - d1 1
  set f34 := d1 2 - d1 3
  have hf12_eq : f12 = e12 ∨ f12 = -e12 := by
    dsimp only [f12, d1, p1, p2]; split_ifs
    · left; rfl
    · left; simp [e12, Equiv.swap_apply_def]
    · right; simp [e12, Equiv.swap_apply_def]
    · right; simp [e12, Equiv.swap_apply_def]
  have hf34_eq : f34 = e34 ∨ f34 = -e34 := by
    dsimp only [f34, d1, p1, p2]; split_ifs
    · left; rfl
    · right; simp [e34, Equiv.swap_apply_def]
    · left; simp [e34, Equiv.swap_apply_def]
    · right; simp [e34, Equiv.swap_apply_def]
  have hvf12 : v7 m f12 = v7 m e12 := by rcases hf12_eq with h | h <;> rw [h] <;> simp [v7_neg]
  have hvf34 : v7 m f34 = v7 m e12 := by rcases hf34_eq with h | h <;> rw [h] <;> simp [v7_neg, hveq]
  have hneg124 : ∀ z : ZMod 7, z ≠ 0 → ¬ (z = 1 ∨ z = 2 ∨ z = 4) → -z = 1 ∨ -z = 2 ∨ -z = 4 := by decide
  have hrf12_124 : r7 m f12 = 1 ∨ r7 m f12 = 2 ∨ r7 m f12 = 4 := by
    by_cases h1 : r7 m e12 = 1 ∨ r7 m e12 = 2 ∨ r7 m e12 = 4
    · have hf : f12 = e12 := by
        dsimp only [f12, d1, p1, p2]; rw [if_pos h1]; split_ifs <;> simp [e12, Equiv.swap_apply_def]
      rw [hf]; exact h1
    · have hf : f12 = -e12 := by
        dsimp only [f12, d1, p1, p2]; rw [if_neg h1]; split_ifs <;> simp [e12, Equiv.swap_apply_def]
      rw [hf, r7_neg]; exact hneg124 _ (r7_ne_zero hv12_le) h1
  have hrf34_124 : r7 m f34 = 1 ∨ r7 m f34 = 2 ∨ r7 m f34 = 4 := by
    by_cases h2 : r7 m e34 = 1 ∨ r7 m e34 = 2 ∨ r7 m e34 = 4
    · have hf : f34 = e34 := by
        dsimp only [f34, d1, p1, p2]; rw [if_pos h2]; split_ifs <;> simp [e34, Equiv.swap_apply_def]
      rw [hf]; exact h2
    · have hf : f34 = -e34 := by
        dsimp only [f34, d1, p1, p2]; rw [if_neg h2]; split_ifs <;> simp [e34, Equiv.swap_apply_def]
      rw [hf, r7_neg]; exact hneg124 _ (r7_ne_zero hv34_le) h2
  have hclose1_221 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t1 t2 : ℤ,
      InClosedArc m t1 (u * d1 0) 1 → InClosedArc m t1 (u * d1 1) 1 →
      InClosedArc m t2 (u * d1 2) 1 → InClosedArc m t2 (u * d1 3) 1 → Solves5 m d1 := by
    intro u hu t1 t2 h0 h1 h2 h3
    apply solves5_of_unit hu
    obtain ⟨k, hk1, hk2, hk4⟩ := zmod7_rot_2_2_1 (q m t1) (q m t2) (q m (u * d1 4))
    apply solves5_of_rot_scaled (by omega : 1 ≤ m) (zmod7_ne_zero_of_not_dvd hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h0)
    · simpa [c_vec] using hk1 _ (q_inArc_of_closedArc (by decide) h1)
    · simpa [c_vec] using hk2 _ (q_inArc_of_closedArc (by decide) h2)
    · simpa [c_vec] using hk2 _ (q_inArc_of_closedArc (by decide) h3)
    · simpa [c_vec] using hk4
  set h := v7 m e12
  by_cases hreq : r7 m f12 = r7 m f34
  · -- Subcase 2a: `r7 f12 = r7 f34`!
    by_cases hlt : h < m
    · set f := f12 - f34
      have hf_gt : h < v7 m f := by
        have hp1 : (7 : ℤ) ^ h ∣ f12 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
        have hp2 : (7 : ℤ) ^ h ∣ f34 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
        have h7div : (7 : ℤ) ∣ f12 / (7 : ℤ) ^ h - f34 / (7 : ℤ) ^ h := by
          have hcast : ((f12 / (7 : ℤ) ^ h - f34 / (7 : ℤ) ^ h : ℤ) : ZMod 7) = 0 := by
            push_cast
            have h1 : ((f12 / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m f12 := by unfold r7; rw [hvf12]
            have h2 : ((f34 / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m f34 := by unfold r7; rw [hvf34]
            rw [h1, h2, hreq, sub_self]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hcast
        obtain ⟨t, ht⟩ := h7div
        have hpf : (7 : ℤ) ^ (h + 1) ∣ f := by
          refine ⟨t, ?_⟩
          have he1 := (Int.mul_ediv_cancel' hp1).symm
          have he2 := (Int.mul_ediv_cancel' hp2).symm
          rw [pow_succ, mul_assoc, ← ht]; dsimp only [f]; linear_combination he1 - he2
        by_contra hle
        exact not_pow_seven_dvd_of_v7_lt (by omega : v7 m f ≤ m) (by omega : v7 m f < h + 1) hpf
      obtain ⟨u1, hu1, hqu1⟩ := set_e_zero_or_M (m := m) f
      have hvf34' : v7 m (u1 * f34) = h := by rw [v7_mul_unit hu1]; exact hvf34
      obtain ⟨k2, hk2⟩ := exists_lamLevel_set_q hlt hvf34' 6
      set u2 := lamLevel m h k2
      have hu2 : ¬ (7 : ℤ) ∣ u2 := not_seven_dvd_lamLevel hlt k2
      have hfix : (u2 * (u1 * f)) % N m = (u1 * f) % N m :=
        lamLevel_emod_of_dvd_succ hlt k2
          (dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (by omega)) u1)
      have hqf2 : q m (u2 * (u1 * f)) = 0 ∨ (M m ∣ u2 * (u1 * f) ∧ q m (u2 * (u1 * f)) = 1) := by
        rcases hqu1 with h0 | ⟨hM, h1⟩
        · left; rw [← q_emod_N, hfix, q_emod_N]; exact h0
        · right; refine ⟨dvd_mul_of_dvd_right hM u2, ?_⟩; rw [← q_emod_N, hfix, q_emod_N]; exact h1
      have hq12 : q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 0 ∨
          q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 6 := by
        have heq : (u2 * u1) * d1 0 - (u2 * u1) * d1 1 = u2 * (u1 * f34) + u2 * (u1 * f) := by
          dsimp only [f, f12, f34]; ring
        rw [heq]
        rcases q_add_of_zero_or_M (x := u2 * (u1 * f34)) hqf2 with h0' | h1'
        · right; rw [h0', hk2]
        · left; rw [h1', hk2]; decide
      obtain ⟨t1, ht0, ht1⟩ := harc1_pair ((u2 * u1) * d1 0) ((u2 * u1) * d1 1)
        (hq12.elim Or.inl (fun h => Or.inr (Or.inl h)))
      obtain ⟨t2, ht2, ht3⟩ := harc1_pair ((u2 * u1) * d1 2) ((u2 * u1) * d1 3) (Or.inr (Or.inl (by
        rw [show (u2 * u1) * d1 2 - (u2 * u1) * d1 3 = u2 * (u1 * f34) by dsimp only [f34]; ring]; exact hk2)))
      exact hclose1_221 (u2 * u1) (not_seven_dvd_mul hu2 hu1) t1 t2 ht0 ht1 ht2 ht3
    · -- `h = m`, `r7 f12 = r7 f34`: scale so BOTH equal `M m`!
      have heq_m : h = m := by omega
      obtain ⟨u, hu, hqu⟩ := exists_unit_set_q_exact (x := f12) (by omega : v7 m f12 = m) (by decide : (1 : ZMod 7) ≠ 0)
      have hM12 : M m ∣ u * d1 0 - u * d1 1 := by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (x := f12) (by omega)) u
      have hM34 : M m ∣ u * d1 2 - u * d1 3 := by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (x := f34) (by omega)) u
      have hq34 : q m (u * d1 2 - u * d1 3) = 1 := by
        have hv1 : v7 m (u * f12) = m := by rw [v7_mul_unit hu]; omega
        have hv2 : v7 m (u * f34) = m := by rw [v7_mul_unit hu]; omega
        rw [← mul_sub]; change q m (u * f34) = 1
        rw [q_eq_r7_of_v7_eq_m hv2, r7_mul_unit hu, ← hreq, ← r7_mul_unit hu, ← q_eq_r7_of_v7_eq_m hv1, hqu]
      obtain ⟨t1, ht0, ht1⟩ := harc1_pair (u * d1 0) (u * d1 1)
        (Or.inr (Or.inr ⟨hM12, by rw [← mul_sub]; exact hqu⟩))
      obtain ⟨t2, ht2, ht3⟩ := harc1_pair (u * d1 2) (u * d1 3) (Or.inr (Or.inr ⟨hM34, hq34⟩))
      exact hclose1_221 u hu t1 t2 ht0 ht1 ht2 ht3
  · -- Subcase 2b/2c: `r7 f12 ≠ r7 f34` (both in `{1, 2, 4}`) ⇒ one is `2 *` the other!
    have hratio : r7 m f12 = 2 * r7 m f34 ∨ r7 m f34 = 2 * r7 m f12 := by
      have hfin : ∀ a b : ZMod 7, (a = 1 ∨ a = 2 ∨ a = 4) → (b = 1 ∨ b = 2 ∨ b = 4) → a ≠ b →
          a = 2 * b ∨ b = 2 * a := by decide
      exact hfin _ _ hrf12_124 hrf34_124 hreq
    by_cases hlt : h < m
    · -- Subcase 2b: `h < m` -> `lem_b3_ratio2_pair` sets BOTH `q(u * f12), q(u * f34) ∈ {0, 6}`!
      rcases hratio with hr | hr
      · obtain ⟨u, hu, hq34, hq12, _⟩ := lem_b3_ratio2_pair hlt hvf34 hvf12 hr
        obtain ⟨t1, ht0, ht1⟩ := harc1_pair (u * d1 0) (u * d1 1)
          (by rw [← mul_sub]; exact hq12.elim Or.inl (fun h => Or.inr (Or.inl h)))
        obtain ⟨t2, ht2, ht3⟩ := harc1_pair (u * d1 2) (u * d1 3)
          (by rw [← mul_sub]; exact hq34.elim Or.inl (fun h => Or.inr (Or.inl h)))
        exact hclose1_221 u hu t1 t2 ht0 ht1 ht2 ht3
      · obtain ⟨u, hu, hq12, hq34, _⟩ := lem_b3_ratio2_pair hlt hvf12 hvf34 hr
        obtain ⟨t1, ht0, ht1⟩ := harc1_pair (u * d1 0) (u * d1 1)
          (by rw [← mul_sub]; exact hq12.elim Or.inl (fun h => Or.inr (Or.inl h)))
        obtain ⟨t2, ht2, ht3⟩ := harc1_pair (u * d1 2) (u * d1 3)
          (by rw [← mul_sub]; exact hq34.elim Or.inl (fun h => Or.inr (Or.inl h)))
        exact hclose1_221 u hu t1 t2 ht0 ht1 ht2 ht3
    · -- Subcase 2c: `h = m`!
      have heq_m : h = m := by omega
      have hnd1 : ¬ (7 : ℤ) ∣ d1 1 := fun hd => by
        have := hmod1' 1; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd] at this; exact absurd this (by decide)
      have hnd4 : ¬ (7 : ℤ) ∣ d1 4 := fun hd => by
        have := hmod1' 4; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd] at this; exact absurd this (by decide)
      rcases hratio with hr | hr
      · -- 2c(a): `r7 f12 = 2 * r7 f34`! Scale so `f34 = M m, f12 = 2 * M m`!
        obtain ⟨u, hu, hqu⟩ := exists_unit_set_q_exact (x := f34) (by omega : v7 m f34 = m) (by decide : (1 : ZMod 7) ≠ 0)
        apply solves5_of_unit hu
        set d2 : Fin 5 → ℤ := fun i => u * d1 i
        have hM12 : M m ∣ d2 0 - d2 1 := by
          rw [show d2 0 - d2 1 = u * f12 by dsimp only [d2, f12]; ring]
          exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (x := f12) (by omega)) u
        have hM34 : M m ∣ d2 2 - d2 3 := by
          rw [show d2 2 - d2 3 = u * f34 by dsimp only [d2, f34]; ring]
          exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (x := f34) (by omega)) u
        have hq34 : q m (d2 2 - d2 3) = 1 := by simpa [d2, f34, mul_sub] using hqu
        have hq12 : q m (d2 0 - d2 1) = 2 := by
          have hv1 : v7 m (u * f12) = m := by rw [v7_mul_unit hu]; omega
          have hv2 : v7 m (u * f34) = m := by rw [v7_mul_unit hu]; omega
          rw [show d2 0 - d2 1 = u * f12 by dsimp only [d2, f12]; ring, q_eq_r7_of_v7_eq_m hv1,
            r7_mul_unit hu, hr, mul_left_comm, ← r7_mul_unit hu, ← q_eq_r7_of_v7_eq_m hv2, hqu]
          decide
        have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
          intro i; dsimp only [d2]; push_cast; rw [hmod1' i]
        let Bad : Finset (ZMod 7 × ZMod 7) := {(4, 2), (4, 4), (5, 4), (6, 4), (6, 6)}
        have hclose_a : ∀ v : ℤ, ¬ (7 : ℤ) ∣ v →
            (∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m) →
            (2 * q m (v * d2 1) - q m (v * d2 3), 2 * q m (v * d2 4) - q m (v * d2 1)) ∉ Bad →
            Solves5 m d2 := by
          intro v hv hvfix hnb
          apply solves5_of_unit hv
          obtain ⟨k, h1', h0', h3', h2', h4'⟩ :=
            zmod7_rot_66a (q m (v * d2 1)) (q m (v * d2 3)) (q m (v * d2 4)) hnb
          apply solves5_of_rot_scaled (by omega : 1 ≤ m)
            (zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hv) (zmod7_ne_zero_of_not_dvd hu)) c_vec
            (fun i => by push_cast; rw [hmod2 i]; ring)
          have hq0v : q m (v * d2 0) = q m (v * d2 1) + 2 := by
            have hMv : M m ∣ v * d2 0 - v * d2 1 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM12 v
            have hsub := q_sub_of_dvd_M hMv
            rw [← mul_sub, ← q_emod_N m (v * (d2 0 - d2 1)), hvfix _ hM12, q_emod_N, hq12] at hsub
            linear_combination hsub
          have hq2v : q m (v * d2 2) = q m (v * d2 3) + 1 := by
            have hMv : M m ∣ v * d2 2 - v * d2 3 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM34 v
            have hsub := q_sub_of_dvd_M hMv
            rw [← mul_sub, ← q_emod_N m (v * (d2 2 - d2 3)), hvfix _ hM34, q_emod_N, hq34] at hsub
            linear_combination hsub
          refine ⟨k, fun i => ?_⟩
          fin_cases i
          · simpa [c_vec, hq0v] using h0'
          · simpa [c_vec] using h1'
          · simpa [c_vec, hq2v] using h2'
          · simpa [c_vec] using h3'
          · simpa [c_vec] using h4'
        have hv13_pos : 1 ≤ v7 m (2 * d2 1 - d2 3) := v7_pos_of_zmod7_zero (by omega) (by
          push_cast; rw [hmod2 1, hmod2 3]; simp [c_vec]; ring)
        have hv41_pos : 1 ≤ v7 m (2 * d2 4 - d2 1) := v7_pos_of_zmod7_zero (by omega) (by
          push_cast; rw [hmod2 4, hmod2 1]; simp [c_vec]; ring_nf
          have h7 : (7 : ZMod 7) = 0 := by decide
          rw [h7, mul_zero])
        by_cases hlt13 : v7 m (2 * d2 1 - d2 3) < m
        · obtain ⟨h', hh1, hhm, k', hk'⟩ := lem_m2_lt hv13_pos hlt13 ({4, 5, 6} : Finset (ZMod 7)) ⟨4, by decide⟩
          refine hclose_a (lamLevel m h' k') (not_seven_dvd_lamLevel hhm k')
            (fun z hz => lamLevel_emod_of_dvd_succ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)) ?_
          intro hmem
          have hfst : ∀ p : ZMod 7 × ZMod 7, p ∈ Bad → p.1 ∈ ({4, 5, 6} : Finset (ZMod 7)) := by decide
          exact hk' (hfst _ hmem)
        · have hM13 : M m ∣ 2 * d2 1 - d2 3 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
          by_cases hlt41 : v7 m (2 * d2 4 - d2 1) < m
          · by_cases hq_safe : q m (2 * d2 1 - d2 3) = 0 ∨ q m (2 * d2 1 - d2 3) = 1 ∨
                q m (2 * d2 1 - d2 3) = 2 ∨ q m (2 * d2 1 - d2 3) = 3 ∨ q m (2 * d2 1 - d2 3) = 4
            · let c0 : ZMod 7 := if q m (2 * d2 1 - d2 3) = 4 then 1 else 0
              obtain ⟨k1, hk1⟩ := lem_m2_dvd hm (not_seven_dvd_mul hu hnd1) hM13 c0
                (by dsimp only [c0]; split_ifs <;> simp)
              refine hclose_a (lamLevel m 1 k1) (not_seven_dvd_lamLevel (by omega) k1)
                (fun z hz => lamLevel_emod_of_dvd_succ (by omega) k1 (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)) ?_
              rw [hk1]; intro hmem
              have hfst : ∀ p : ZMod 7 × ZMod 7, p ∈ Bad → p.1 ∈ ({4, 5, 6} : Finset (ZMod 7)) := by decide
              have h1 := hfst _ hmem; dsimp only [c0] at h1
              rcases hq_safe with h | h | h | h | h <;> (rw [h] at h1; exact absurd h1 (by decide))
            · let X : Finset (ZMod 7) := if q m (2 * d2 1 - d2 3) = 5 then {2, 4} else {4, 6}
              have hX : InArc7 X 4 := by
                dsimp only [X]; split_ifs
                · exact ⟨2, by decide⟩
                · exact ⟨4, by decide⟩
              obtain ⟨h', hh1, hhm, k', hk'⟩ := lem_m2_lt hv41_pos hlt41 X hX
              set v := lamLevel m h' k'
              have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
                lamLevel_emod_of_dvd_succ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
              refine hclose_a v (not_seven_dvd_lamLevel hhm k') hvfix ?_
              have hM13' : M m ∣ 2 * (v * d2 1) - v * d2 3 := by
                rw [show 2 * (v * d2 1) - v * d2 3 = v * (2 * d2 1 - d2 3) by ring]
                exact dvd_mul_of_dvd_right hM13 v
              have hq13' : q m (2 * (v * d2 1) - v * d2 3) = q m (2 * d2 1 - d2 3) := by
                rw [show 2 * (v * d2 1) - v * d2 3 = v * (2 * d2 1 - d2 3) by ring,
                  ← q_emod_N, hvfix _ hM13, q_emod_N]
              have hx_val : 2 * q m (v * d2 1) - q m (v * d2 3) = q m (2 * d2 1 - d2 3) ∨
                  2 * q m (v * d2 1) - q m (v * d2 3) = q m (2 * d2 1 - d2 3) - 1 := by
                have h2 := q_two_sub_of_dvd_M hM13'; rw [hq13'] at h2
                split_ifs at h2
                · left; rw [h2, sub_zero]
                · right; exact h2
              intro hmem
              have hfin : ∀ a y : ZMod 7,
                  ¬ (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) →
                  ((a, y) ∈ Bad ∨ (a - 1, y) ∈ Bad) →
                  y ∈ (if a = 5 then ({2, 4} : Finset (ZMod 7)) else {4, 6}) := by decide
              apply hk'
              exact hfin (q m (2 * d2 1 - d2 3)) (2 * q m (v * d2 4) - q m (v * d2 1)) hq_safe
                (hx_val.elim (fun h => Or.inl (h ▸ hmem)) (fun h => Or.inr (h ▸ hmem)))
          · -- Both `M ∣ 2*d2 4 - d2 1` and `M ∣ 2*d2 1 - d2 3`: `lem_four_carries` on `(d2 4, d2 1, d2 3)`!
            have hM41 : M m ∣ 2 * d2 4 - d2 1 := pow_seven_dvd_of_le_v7 (m := m) (by omega)
            have hfc : ∀ a b : ZMod 7, ∃ e1 e2 : ZMod 7, (e1 = 0 ∨ e1 = 1) ∧ (e2 = 0 ∨ e2 = 1) ∧
                (a - e2, b - e1) ∉ Bad := by decide
            obtain ⟨e1, e2, he1, he2, hnb⟩ := hfc (q m (2 * d2 1 - d2 3)) (q m (2 * d2 4 - d2 1))
            obtain ⟨k1, hk1, hk2⟩ := lem_four_carries hm (not_seven_dvd_mul hu hnd4) hM41 hM13 e1 e2 he1 he2
            refine hclose_a (lamLevel m 1 k1) (not_seven_dvd_lamLevel (by omega) k1)
              (fun z hz => lamLevel_emod_of_dvd_succ (by omega) k1 (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)) ?_
            rw [hk1, hk2]; exact hnb
      · -- 2c(b): `r7 f34 = 2 * r7 f12`! Scale so `f12 = M m, f34 = 2 * M m`, `lem_m2_avoid` avoids `{2, 4}`!
        obtain ⟨u, hu, hqu⟩ := exists_unit_set_q_exact (x := f12) (by omega : v7 m f12 = m) (by decide : (1 : ZMod 7) ≠ 0)
        apply solves5_of_unit hu
        set d2 : Fin 5 → ℤ := fun i => u * d1 i
        have hM12 : M m ∣ d2 0 - d2 1 := by
          rw [show d2 0 - d2 1 = u * f12 by dsimp only [d2, f12]; ring]
          exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (x := f12) (by omega)) u
        have hM34 : M m ∣ d2 2 - d2 3 := by
          rw [show d2 2 - d2 3 = u * f34 by dsimp only [d2, f34]; ring]
          exact dvd_mul_of_dvd_right (pow_seven_dvd_of_le_v7 (m := m) (x := f34) (by omega)) u
        have hq12 : q m (d2 0 - d2 1) = 1 := by simpa [d2, f12, mul_sub] using hqu
        have hq34 : q m (d2 2 - d2 3) = 2 := by
          have hv1 : v7 m (u * f12) = m := by rw [v7_mul_unit hu]; omega
          have hv2 : v7 m (u * f34) = m := by rw [v7_mul_unit hu]; omega
          rw [show d2 2 - d2 3 = u * f34 by dsimp only [d2, f34]; ring, q_eq_r7_of_v7_eq_m hv2,
            r7_mul_unit hu, hr, mul_left_comm, ← r7_mul_unit hu, ← q_eq_r7_of_v7_eq_m hv1, hqu]
          decide
        have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
          intro i; dsimp only [d2]; push_cast; rw [hmod1' i]
        have hv13_pos : 1 ≤ v7 m (2 * d2 1 - d2 3) := v7_pos_of_zmod7_zero (by omega) (by
          push_cast; rw [hmod2 1, hmod2 3]; simp [c_vec]; ring)
        have hnot : M m ∣ 2 * d2 1 - d2 3 →
            q m (2 * d2 1 - d2 3) ∉ ({2, 4} : Finset (ZMod 7)) ∨
            q m (2 * d2 1 - d2 3) - 1 ∉ ({2, 4} : Finset (ZMod 7)) := by
          intro _
          have hfin : ∀ z : ZMod 7, z ∉ ({2, 4} : Finset (ZMod 7)) ∨ z - 1 ∉ ({2, 4} : Finset (ZMod 7)) := by decide
          exact hfin _
        obtain ⟨v, hv, hvfix, hv_ok⟩ := lem_m2_avoid hm (not_seven_dvd_mul hu hnd1) hv13_pos {2, 4} ⟨2, by decide⟩ hnot
        apply solves5_of_unit hv
        have hne2 : 2 * q m (v * d2 1) - q m (v * d2 3) ≠ 2 := fun h => hv_ok (by rw [h]; decide)
        have hne4 : 2 * q m (v * d2 1) - q m (v * d2 3) ≠ 4 := fun h => hv_ok (by rw [h]; decide)
        obtain ⟨k, h1', h0', h3', h2', h4'⟩ :=
          zmod7_rot_66b (q m (v * d2 1)) (q m (v * d2 3)) (q m (v * d2 4)) ⟨hne2, hne4⟩
        apply solves5_of_rot_scaled (by omega : 1 ≤ m)
          (zmod7_mul_ne_zero (zmod7_ne_zero_of_not_dvd hv) (zmod7_ne_zero_of_not_dvd hu)) c_vec
          (fun i => by push_cast; rw [hmod2 i]; ring)
        have hq0v : q m (v * d2 0) = q m (v * d2 1) + 1 := by
          have hMv : M m ∣ v * d2 0 - v * d2 1 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM12 v
          have hsub := q_sub_of_dvd_M hMv
          rw [← mul_sub, ← q_emod_N m (v * (d2 0 - d2 1)), hvfix _ hM12, q_emod_N, hq12] at hsub
          linear_combination hsub
        have hq2v : q m (v * d2 2) = q m (v * d2 3) + 2 := by
          have hMv : M m ∣ v * d2 2 - v * d2 3 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM34 v
          have hsub := q_sub_of_dvd_M hMv
          rw [← mul_sub, ← q_emod_N m (v * (d2 2 - d2 3)), hvfix _ hM34, q_emod_N, hq34] at hsub
          linear_combination hsub
        refine ⟨k, fun i => ?_⟩
        fin_cases i
        · simpa [c_vec, hq0v] using h0'
        · simpa [c_vec] using h1'
        · simpa [c_vec, hq2v] using h2'
        · simpa [c_vec] using h3'
        · simpa [c_vec] using h4'

/-- Core theorem of Barajas-Serra Section 6 (`|D_7(0)| = 5`, `m >= 2`, pairwise distinct mod `N m`). -/
theorem sec6_core {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod : ∀ i : Fin 5, (d i : ZMod 7) = 1 ∨ (d i : ZMod 7) = 2 ∨ (d i : ZMod 7) = 4)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    Solves5 m d := by
  -- Sort indices by residue class in `{1, 2, 4}` via counts, scale max class to `1`!
  let S : ZMod 7 → Finset (Fin 5) := fun r => Finset.univ.filter (fun i : Fin 5 => (d i : ZMod 7) = r)
  have h12 : Disjoint (S 1) (S 2) :=
    Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
  have h14 : Disjoint (S 1) (S 4) :=
    Finset.disjoint_filter.mpr fun i _ h1 h4 => by rw [h1] at h4; exact absurd h4 (by decide)
  have h24 : Disjoint (S 2) (S 4) :=
    Finset.disjoint_filter.mpr fun i _ h2 h4 => by rw [h2] at h4; exact absurd h4 (by decide)
  have hunion : S 1 ∪ S 2 ∪ S 4 = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S]
    rcases hmod i with h | h | h
    · left; left; exact h
    · left; right; exact h
    · right; exact h
  have hsum : (S 1).card + (S 2).card + (S 4).card = 5 := by
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h14, h24⟩),
      Finset.card_union_of_disjoint h12] at hcard
    simpa using hcard
  -- Helper: given a list/partition with `c1 ≥ c2, c4` (after scaling by `u ∈ {1, 2, 4}`), dispatch to 6.1–6.6!
  have hdispatch : ∀ (e : Fin 5 → ℤ),
      (∀ i : Fin 5, (e i : ZMod 7) = 1 ∨ (e i : ZMod 7) = 2 ∨ (e i : ZMod 7) = 4) →
      (∀ i j : Fin 5, i ≠ j → ¬ N m ∣ e i - e j) →
      let T1 := Finset.univ.filter (fun i : Fin 5 => (e i : ZMod 7) = 1)
      let T2 := Finset.univ.filter (fun i : Fin 5 => (e i : ZMod 7) = 2)
      let T4 := Finset.univ.filter (fun i : Fin 5 => (e i : ZMod 7) = 4)
      T2.card ≤ T1.card → T4.card ≤ T1.card → Solves5 m e := by
    intro e he_mod he_dist T1 T2 T4 h21 h41
    have hT12 : Disjoint T1 T2 :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    have hT14 : Disjoint T1 T4 :=
      Finset.disjoint_filter.mpr fun i _ h1 h4 => by rw [h1] at h4; exact absurd h4 (by decide)
    have hT24 : Disjoint T2 T4 :=
      Finset.disjoint_filter.mpr fun i _ h2 h4 => by rw [h2] at h4; exact absurd h4 (by decide)
    have hTu : T1 ∪ T2 ∪ T4 = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, T1, T2, T4]
      rcases he_mod i with h | h | h
      · left; left; exact h
      · left; right; exact h
      · right; exact h
    have hTsum : T1.card + T2.card + T4.card = 5 := by
      have hc := congrArg Finset.card hTu
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT14, hT24⟩),
        Finset.card_union_of_disjoint hT12] at hc
      simpa using hc
    -- Build an explicit equivalence `p : Fin 5 ≃ Fin 5` listing `T1`, then `T2`, then `T4`!
    let L : List (Fin 5) := T1.toList ++ T2.toList ++ T4.toList
    have hL_nodup : L.Nodup := by
      have hd12 : List.Disjoint T1.toList T2.toList := fun x hx1 hx2 =>
        Finset.disjoint_left.mp hT12 (Finset.mem_toList.mp hx1) (Finset.mem_toList.mp hx2)
      have hd12_4 : List.Disjoint (T1.toList ++ T2.toList) T4.toList := by
        intro x hx12 hx4
        rw [List.mem_append] at hx12
        rcases hx12 with hx1 | hx2
        · exact Finset.disjoint_left.mp hT14 (Finset.mem_toList.mp hx1) (Finset.mem_toList.mp hx4)
        · exact Finset.disjoint_left.mp hT24 (Finset.mem_toList.mp hx2) (Finset.mem_toList.mp hx4)
      exact List.Nodup.append (List.Nodup.append T1.nodup_toList T2.nodup_toList hd12)
        T4.nodup_toList hd12_4
    have hL_len : L.length = 5 := by
      simp only [L, List.length_append, Finset.length_toList]; exact hTsum
    let f : Fin 5 → Fin 5 := fun i => L[i.val]'(by omega)
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h' := (List.Nodup.getElem_inj_iff hL_nodup).mp hij
      exact Fin.ext h'
    let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hp_T1 : ∀ i : Fin 5, i.val < T1.card → (e (p i) : ZMod 7) = 1 := by
      intro i hi
      have hmem : p i ∈ T1.toList := by
        change L[i.val]'(by omega) ∈ T1.toList
        have hlen1 : i.val < T1.toList.length := by simpa using hi
        have hlen12 : i.val < (T1.toList ++ T2.toList).length := by simp; omega
        simp only [L, List.getElem_append_left hlen12, List.getElem_append_left hlen1]
        exact List.getElem_mem _
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    have hp_T2 : ∀ i : Fin 5, T1.card ≤ i.val → i.val < T1.card + T2.card → (e (p i) : ZMod 7) = 2 := by
      intro i hi1 hi2
      have hmem : p i ∈ T2.toList := by
        change L[i.val]'(by omega) ∈ T2.toList
        have hlen1 : T1.toList.length ≤ i.val := by simpa using hi1
        have hlen12 : i.val < (T1.toList ++ T2.toList).length := by simp; omega
        simp only [L, List.getElem_append_left hlen12, List.getElem_append_right hlen1]
        exact List.getElem_mem _
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    have hp_T4 : ∀ i : Fin 5, T1.card + T2.card ≤ i.val → (e (p i) : ZMod 7) = 4 := by
      intro i hi
      have hmem : p i ∈ T4.toList := by
        change L[i.val]'(by omega) ∈ T4.toList
        have hlen12 : (T1.toList ++ T2.toList).length ≤ i.val := by simp; omega
        simp only [L, List.getElem_append_right hlen12]
        exact List.getElem_mem _
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    have hdist_p : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ (e ∘ p) i - (e ∘ p) j :=
      fun i j hij => he_dist (p i) (p j) (fun h => hij (p.injective h))
    -- Now split on `(T1.card, T2.card, T4.card)`!
    have hcases : (T1.card = 5 ∧ T2.card = 0 ∧ T4.card = 0) ∨
        (T1.card = 4 ∧ T2.card = 1 ∧ T4.card = 0) ∨
        (T1.card = 4 ∧ T2.card = 0 ∧ T4.card = 1) ∨
        (T1.card = 3 ∧ T2.card = 1 ∧ T4.card = 1) ∨
        (T1.card = 3 ∧ T2.card = 2 ∧ T4.card = 0) ∨
        (T1.card = 3 ∧ T2.card = 0 ∧ T4.card = 2) ∨
        (T1.card = 2 ∧ T2.card = 2 ∧ T4.card = 1) ∨
        (T1.card = 2 ∧ T2.card = 1 ∧ T4.card = 2) := by omega
    rcases hcases with ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩ |
        ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩
    · apply solves5_of_perm p
      exact case_5_0_0 hm (fun i => hp_T1 i (by omega)) hdist_p
    · apply solves5_of_perm p
      exact case_4_1 hm (r4 := 2) (Or.inl rfl)
        (fun i => hp_T1 i.castSucc (by simp only [Fin.val_castSucc]; have := i.isLt; omega))
        (hp_T2 4 (by omega) (by omega)) hdist_p
    · apply solves5_of_perm p
      exact case_4_1 hm (r4 := 4) (Or.inr rfl)
        (fun i => hp_T1 i.castSucc (by simp only [Fin.val_castSucc]; have := i.isLt; omega))
        (hp_T4 4 (by omega)) hdist_p
    · apply solves5_of_perm p
      exact case_3_1_1 hm
        (fun i => hp_T1 _ (by simp only [Fin.val_castLE]; have := i.isLt; omega))
        (hp_T2 3 (by omega) (by omega)) (hp_T4 4 (by omega)) hdist_p
    · apply solves5_of_perm p
      exact case_3_2_0 hm
        (fun i => hp_T1 _ (by simp only [Fin.val_castLE]; have := i.isLt; omega))
        (hp_T2 3 (by omega) (by omega)) (hp_T2 4 (by omega) (by omega)) hdist_p
    · apply solves5_of_perm p
      exact case_3_0_2 hm
        (fun i => hp_T1 _ (by simp only [Fin.val_castLE]; have := i.isLt; omega))
        (hp_T4 3 (by omega)) (hp_T4 4 (by omega)) hdist_p
    · apply solves5_of_perm p
      exact case_2_2_1 hm (hp_T1 0 (by omega)) (hp_T1 1 (by omega))
        (hp_T2 2 (by omega) (by omega)) (hp_T2 3 (by omega) (by omega)) (hp_T4 4 (by omega)) hdist_p
    · -- `(2, 1, 2)`: multiply by `2` (`2 * {4, 1, 2} = {1, 2, 4}`) and permute `[3, 4, 0, 1, 2]`!
      apply solves5_of_perm p
      apply solves5_of_unit (u := 2) (by decide)
      let cyc : Fin 5 ≃ Fin 5 :=
        { toFun := fun i => match i.val with | 0 => 3 | 1 => 4 | 2 => 0 | 3 => 1 | _ => 2
          invFun := fun i => match i.val with | 3 => 0 | 4 => 1 | 0 => 2 | 1 => 3 | _ => 4
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
      apply solves5_of_perm cyc
      refine case_2_2_1 hm ?_ ?_ ?_ ?_ ?_ ?_
      · change ((2 * e (p 3) : ℤ) : ZMod 7) = 1; push_cast; rw [hp_T4 3 (by omega)]; decide
      · change ((2 * e (p 4) : ℤ) : ZMod 7) = 1; push_cast; rw [hp_T4 4 (by omega)]; decide
      · change ((2 * e (p 0) : ℤ) : ZMod 7) = 2; push_cast; rw [hp_T1 0 (by omega)]; decide
      · change ((2 * e (p 1) : ℤ) : ZMod 7) = 2; push_cast; rw [hp_T1 1 (by omega)]; decide
      · change ((2 * e (p 2) : ℤ) : ZMod 7) = 4; push_cast; rw [hp_T2 2 (by omega) (by omega)]; decide
      · intro i j hij hd
        have hNd : N m ∣ 2 * (e (p (cyc i)) - e (p (cyc j))) := by
          simpa [mul_sub] using hd
        have hco : IsCoprime (2 : ℤ) (N m) := by
          have : Nat.Coprime 2 (7 ^ (m + 1)) := Nat.Coprime.pow_right _ (by decide)
          have := Nat.isCoprime_iff_coprime.mpr this
          simpa [N] using this
        exact hdist_p (cyc i) (cyc j) (fun h => hij (cyc.injective h)) (hco.symm.dvd_of_dvd_mul_left hNd)
  -- Pick which of `1, 2, 4` has the max cardinality and scale it to `1`!
  have hscale : ∀ (u : ℤ), (u = 1 ∨ u = 4 ∨ u = 2) →
      (∀ i, ((u * d i : ℤ) : ZMod 7) = 1 ∨ ((u * d i : ℤ) : ZMod 7) = 2 ∨ ((u * d i : ℤ) : ZMod 7) = 4) ∧
      (∀ i j : Fin 5, i ≠ j → ¬ N m ∣ u * d i - u * d j) := by
    intro u hu
    have hu7 : ¬ (7 : ℤ) ∣ u := by rcases hu with rfl | rfl | rfl <;> decide
    refine ⟨fun i => ?_, fun i j hij hd => ?_⟩
    · push_cast
      rcases hu with rfl | rfl | rfl <;> rcases hmod i with h | h | h <;> rw [h] <;> decide
    · rw [← mul_sub] at hd
      have hco : IsCoprime u (N m) := by
        have hnat : Nat.Coprime u.natAbs (N m).natAbs := by
          have hNabs : (N m).natAbs = 7 ^ (m + 1) := by unfold N; rw [Int.natAbs_pow]; rfl
          rw [hNabs]
          apply Nat.Coprime.pow_right
          rcases hu with rfl | rfl | rfl <;> decide
        exact Int.isCoprime_iff_gcd_eq_one.mpr hnat
      exact hdist i j hij (hco.symm.dvd_of_dvd_mul_left hd)
  by_cases h1max : (S 2).card ≤ (S 1).card ∧ (S 4).card ≤ (S 1).card
  · exact hdispatch d hmod hdist h1max.1 h1max.2
  by_cases h2max : (S 1).card ≤ (S 2).card ∧ (S 4).card ≤ (S 2).card
  · -- Multiply by `4`: `4 * {2, 4, 1} = {1, 2, 4}`!
    apply solves5_of_unit (u := 4) (by decide)
    obtain ⟨hm4, hd4⟩ := hscale 4 (Or.inr (Or.inl rfl))
    have hmap : ∀ r r' : ZMod 7, (4 : ZMod 7) * r = r' →
        (Finset.univ.filter fun i : Fin 5 => ((4 * d i : ℤ) : ZMod 7) = r') = S r := by
      intro r r' hrr'; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      push_cast; constructor
      · intro h; rw [← hrr'] at h
        have hfin : ∀ a b : ZMod 7, (4 : ZMod 7) * a = 4 * b → a = b := by decide
        exact hfin _ _ h
      · intro h; rw [h, hrr']
    refine hdispatch (fun i => 4 * d i) hm4 hd4 ?_ ?_
    · rw [hmap 2 1 (by decide), hmap 4 2 (by decide)]; exact h2max.2
    · rw [hmap 2 1 (by decide), hmap 1 4 (by decide)]; exact h2max.1
  · -- `S 4` is the max! Multiply by `2`: `2 * {4, 1, 2} = {1, 2, 4}`!
    have h4max : (S 1).card ≤ (S 4).card ∧ (S 2).card ≤ (S 4).card := by omega
    apply solves5_of_unit (u := 2) (by decide)
    obtain ⟨hm2, hd2⟩ := hscale 2 (Or.inr (Or.inr rfl))
    have hmap : ∀ r r' : ZMod 7, (2 : ZMod 7) * r = r' →
        (Finset.univ.filter fun i : Fin 5 => ((2 * d i : ℤ) : ZMod 7) = r') = S r := by
      intro r r' hrr'; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      push_cast; constructor
      · intro h; rw [← hrr'] at h
        have hfin : ∀ a b : ZMod 7, (2 : ZMod 7) * a = 2 * b → a = b := by decide
        exact hfin _ _ h
      · intro h; rw [h, hrr']
    refine hdispatch (fun i => 2 * d i) hm2 hd2 ?_ ?_
    · rw [hmap 4 1 (by decide), hmap 1 2 (by decide)]; exact h4max.1
    · rw [hmap 4 1 (by decide), hmap 2 4 (by decide)]; exact h4max.2

/- ### Section 2E: Main Seven-Runner Theorem (`k = 6`, Barajas-Serra 2008) -/

private lemma pow_seven_dvd_and_not_succ {n : ℕ} (hn : 0 < n) :
    let v := n.factorization 7
    M v ∣ (n : ℤ) ∧ ¬ N v ∣ (n : ℤ) := by
  intro v
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hp7 : Nat.Prime 7 := by decide
  have hd_nat : 7 ^ v ∣ n := Nat.ordProj_dvd n 7
  have hnd_nat : ¬ 7 ^ (v + 1) ∣ n := fun h => by
    have hle := (hp7.pow_dvd_iff_le_factorization hne).mp h
    omega
  constructor
  · unfold M; exact_mod_cast hd_nat
  · intro h
    apply hnd_nat
    unfold N at h; exact_mod_cast h

theorem solve_k6 (w : Fin 6 → ℕ) (hpos : ∀ i : Fin 6, 0 < w i) (hgcd : Finset.univ.gcd w = 1)
    (h7_ex : ∃ i : Fin 6, 7 ∣ w i)
    (h7_le2 : (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)).card ≤ 2) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 6, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  set S7 : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)
  have hS7_pos : 1 ≤ S7.card := by
    obtain ⟨i0, hi0⟩ := h7_ex
    exact Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
  have hS7_cases : S7.card = 1 ∨ S7.card = 2 := by omega
  rcases hS7_cases with hcard1 | hcard2
  · -- Case `|D_7(0)| = 5` (exactly 1 runner divisible by 7)
    obtain ⟨i5, hS7⟩ := Finset.card_eq_one.mp hcard1
    have hi5_7 : 7 ∣ w i5 := by
      have hm : i5 ∈ S7 := by rw [hS7]; simp
      exact (Finset.mem_filter.mp hm).2
    have hother : ∀ i : Fin 6, i ≠ i5 → ¬ 7 ∣ w i := by
      intro i hne hd
      have hm : i ∈ S7 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      rw [hS7, Finset.mem_singleton] at hm
      exact hne hm
    set m := (w i5).factorization 7
    have hm_pos : 1 ≤ m := by
      have hp7 : Nat.Prime 7 := by decide
      exact (hp7.pow_dvd_iff_le_factorization (Nat.pos_iff_ne_zero.mp (hpos i5))).mp
        (by rw [pow_one]; exact hi5_7)
    by_cases hm1 : m = 1
    · -- Subcase `m = 1`: Section 7 (`solve_m1`)!
      have hi5_49 : ¬ 49 ∣ w i5 := by
        have hnd := (pow_seven_dvd_and_not_succ (hpos i5)).2
        intro hd49; apply hnd
        have h1 : (7 : ℤ) ^ (m + 1) = 49 := by rw [hm1]; decide
        change (7 : ℤ) ^ (m + 1) ∣ (w i5 : ℤ)
        rw [h1]; exact_mod_cast hd49
      exact solve_m1 w hgcd i5 hi5_7 hi5_49 hother
    · -- Subcase `m >= 2`: Section 6 (or Section 5 if two runners agree mod `N m`)!
      have hm2 : 2 ≤ m := by omega
      have ⟨hMi5, hNi5⟩ := pow_seven_dvd_and_not_succ (hpos i5)
      let eIdx : Fin 6 ≃ Fin 6 := Equiv.swap 5 i5
      have he5 : eIdx 5 = i5 := by simp [eIdx]
      have hnd_other : ∀ j : Fin 5, ¬ (7 : ℤ) ∣ (w (eIdx j.castSucc) : ℤ) := by
        intro j hd
        have hne : eIdx j.castSucc ≠ i5 := by
          intro h; have := eIdx.injective (h.trans he5.symm)
          have hval : j.val = 5 := by simpa using congrArg Fin.val this
          have := j.isLt; omega
        exact hother _ hne (by exact_mod_cast hd)
      let d : Fin 5 → ℤ := fun j =>
        let x : ℤ := (w (eIdx j.castSucc) : ℤ)
        if (x : ZMod 7) = 1 ∨ (x : ZMod 7) = 2 ∨ (x : ZMod 7) = 4 then x else -x
      have hd_mod : ∀ j : Fin 5, (d j : ZMod 7) = 1 ∨ (d j : ZMod 7) = 2 ∨ (d j : ZMod 7) = 4 := by
        intro j; dsimp only [d]
        have hne : ((w (eIdx j.castSucc) : ℤ) : ZMod 7) ≠ 0 := zmod7_ne_zero_of_not_dvd (hnd_other j)
        split_ifs with h
        · exact h
        · rw [Int.cast_neg]
          generalize ((w (eIdx j.castSucc) : ℤ) : ZMod 7) = z at hne h ⊢
          revert z hne h; decide
      have hd_nd : ∀ j : Fin 5, ¬ (7 : ℤ) ∣ d j := fun j hd => by
        have h0 : (d j : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
        rcases hd_mod j with h | h | h <;> rw [h] at h0 <;> exact absurd h0 (by decide)
      have hgood_of_d : ∀ (lam : ℤ) (j : Fin 5), GoodAt m lam (d j) → GoodAt m lam (w (eIdx j.castSucc) : ℤ) := by
        intro lam j hg
        dsimp only [d] at hg; split_ifs at hg
        · exact hg
        · exact goodAt_neg.mp hg
      by_cases hdup : ∃ a b : Fin 5, a ≠ b ∧ N m ∣ d a - d b
      · -- Duplicate residue mod `N m`: drop `b` and use `sec5_core` on the remaining 4!
        obtain ⟨a, b, hab, hNab⟩ := hdup
        let d4 : Fin 4 → ℤ := fun idx => d (b.succAbove idx)
        obtain ⟨j, hj1, hj5, k, hk⟩ := sec5_core (by omega : 1 ≤ m) d4 (fun idx => hd_nd _)
        set lam := lamLevel m 0 k * (j : ℤ)
        have hj7 : ¬ (7 : ℤ) ∣ (j : ℤ) := by omega
        have hlam7 : ¬ (7 : ℤ) ∣ lam := not_seven_dvd_mul (not_seven_dvd_lamLevel (by omega) k) hj7
        have hgood_notb : ∀ idx : Fin 5, idx ≠ b → GoodAt m lam (d idx) := by
          intro idx hne
          obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hne
          have hq := hk y
          rw [← mul_assoc] at hq
          exact goodAt_of_q hq.1 hq.2
        refine exists_time_of_goodAt (m := m) (lam := lam) (fun i => ?_)
        obtain ⟨idx, rfl⟩ := eIdx.surjective i
        refine Fin.lastCases ?_ (fun y => ?_) idx
        · change GoodAt m lam (w (eIdx 5) : ℤ); rw [he5]
          exact goodAt_of_exact_val hMi5 hNi5 hlam7
        · apply hgood_of_d
          by_cases hyb : y = b
          · rw [hyb]
            have hga := hgood_notb a hab
            have hmod : (lam * d b) % N m = (lam * d a) % N m := by
              have hNd : N m ∣ lam * d a - lam * d b := by
                rw [← mul_sub]; exact dvd_mul_of_dvd_right hNab lam
              obtain ⟨t, ht⟩ := hNd
              have h1 : lam * d a = lam * d b + N m * t := by linear_combination ht
              rw [h1, Int.add_mul_emod_self_left]
            unfold GoodAt at hga ⊢; rw [hmod]; exact hga
          · exact hgood_notb y hyb
      · -- Pairwise distinct mod `N m`: `sec6_core`!
        have hdist : ∀ a b : Fin 5, a ≠ b → ¬ N m ∣ d a - d b := fun a b hab hd => hdup ⟨a, b, hab, hd⟩
        obtain ⟨lam, hlam7, hq⟩ := sec6_core hm2 hd_mod hdist
        refine exists_time_of_goodAt (m := m) (lam := lam) (fun i => ?_)
        obtain ⟨idx, rfl⟩ := eIdx.surjective i
        refine Fin.lastCases ?_ (fun y => ?_) idx
        · change GoodAt m lam (w (eIdx 5) : ℤ); rw [he5]
          exact goodAt_of_exact_val hMi5 hNi5 hlam7
        · exact hgood_of_d lam y (goodAt_of_q (hq y).1 (hq y).2)
  · -- Case `|D_7(0)| = 4` (exactly 2 runners divisible by 7): Section 5 (`sec5_core`)!
    obtain ⟨a, b, hab, hS7⟩ := Finset.card_eq_two.mp hcard2
    -- Order `(i4, i5)` so `(w i4).factorization 7 ≤ (w i5).factorization 7`
    let i4 : Fin 6 := if (w a).factorization 7 ≤ (w b).factorization 7 then a else b
    let i5 : Fin 6 := if (w a).factorization 7 ≤ (w b).factorization 7 then b else a
    have h45_ne : i4 ≠ i5 := by dsimp only [i4, i5]; split_ifs <;> [exact hab; exact hab.symm]
    have hS7_eq : S7 = {i4, i5} := by
      dsimp only [i4, i5]; split_ifs
      · exact hS7
      · rw [hS7, Finset.pair_comm]
    have hi4_mem : i4 ∈ S7 := by rw [hS7_eq]; simp
    have hi5_mem : i5 ∈ S7 := by rw [hS7_eq]; simp
    have hi4_7 : 7 ∣ w i4 := (Finset.mem_filter.mp hi4_mem).2
    have hi5_7 : 7 ∣ w i5 := (Finset.mem_filter.mp hi5_mem).2
    have hother : ∀ i : Fin 6, i ≠ i4 → i ≠ i5 → ¬ 7 ∣ w i := by
      intro i h1 h2 hd
      have hm : i ∈ S7 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      rw [hS7_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim h1 h2
    set v4 := (w i4).factorization 7
    set m := (w i5).factorization 7
    have hv4_le : v4 ≤ m := by dsimp only [v4, m, i4, i5]; split_ifs with h <;> omega
    have hv4_pos : 1 ≤ v4 := by
      have hp7 : Nat.Prime 7 := by decide
      exact (hp7.pow_dvd_iff_le_factorization (Nat.pos_iff_ne_zero.mp (hpos i4))).mp
        (by rw [pow_one]; exact hi4_7)
    have hm_pos : 1 ≤ m := by omega
    have ⟨hMi5, hNi5⟩ := pow_seven_dvd_and_not_succ (hpos i5)
    -- Build bijection `eIdx : Fin 6 ≃ Fin 6` sending `4 ↦ i4, 5 ↦ i5`
    have hex_e : ∃ eIdx : Fin 6 ≃ Fin 6, eIdx 4 = i4 ∧ eIdx 5 = i5 := by
      let s1 := Equiv.swap (5 : Fin 6) i5
      let j4 := s1.symm i4
      have hj4_ne : j4 ≠ 5 := by
        intro h5; apply h45_ne
        have : s1 j4 = s1 5 := congrArg s1 h5
        simpa [s1, j4] using this
      let s2 := Equiv.swap (4 : Fin 6) j4
      refine ⟨s2.trans s1, ?_, ?_⟩
      · simp [s2, j4]
      · simp [s2, s1, Equiv.swap_apply_of_ne_of_ne (by decide : (5 : Fin 6) ≠ 4) hj4_ne.symm]
    obtain ⟨eIdx, he4, he5⟩ := hex_e
    have hnd_other : ∀ idx : Fin 4, ¬ (7 : ℤ) ∣ (w (eIdx (idx.castLE (by decide))) : ℤ) := by
      intro idx hd
      have h1 : eIdx (idx.castLE (by decide)) ≠ i4 := fun h => by
        have hval : idx.val = 4 := by simpa using congrArg Fin.val (eIdx.injective (h.trans he4.symm))
        have := idx.isLt; omega
      have h2 : eIdx (idx.castLE (by decide)) ≠ i5 := fun h => by
        have hval : idx.val = 5 := by simpa using congrArg Fin.val (eIdx.injective (h.trans he5.symm))
        have := idx.isLt; omega
      exact hother _ h1 h2 (by exact_mod_cast hd)
    by_cases hv4_eq : v4 = m
    · -- `v4 = m`: BOTH `i4` and `i5` have exact valuation `m`!
      have ⟨hMi4, hNi4⟩ := pow_seven_dvd_and_not_succ (hpos i4)
      rw [show (w i4).factorization 7 = m from hv4_eq] at hMi4 hNi4
      let d4 : Fin 4 → ℤ := fun idx => (w (eIdx (idx.castLE (by decide))) : ℤ)
      obtain ⟨j, hj1, hj5, k, hk⟩ := sec5_core hm_pos d4 hnd_other
      set lam := lamLevel m 0 k * (j : ℤ)
      have hj7 : ¬ (7 : ℤ) ∣ (j : ℤ) := by omega
      have hlam7 : ¬ (7 : ℤ) ∣ lam := not_seven_dvd_mul (not_seven_dvd_lamLevel hm_pos k) hj7
      refine exists_time_of_goodAt (m := m) (lam := lam) (fun i => ?_)
      obtain ⟨idx, rfl⟩ := eIdx.surjective i
      by_cases hlt4 : idx.val < 4
      · have hq := hk ⟨idx.val, hlt4⟩
        rw [← mul_assoc] at hq
        exact goodAt_of_q hq.1 hq.2
      · have h45 : idx = 4 ∨ idx = 5 := by
          have := idx.isLt; omega
        rcases h45 with rfl | rfl
        · rw [he4]; exact goodAt_of_exact_val hMi4 hNi4 hlam7
        · rw [he5]; exact goodAt_of_exact_val hMi5 hNi5 hlam7
    · -- `1 ≤ v4 < m`: Barajas-Serra `lam1 = u' * (1 + 7^(m - v4))` + `sec5_core`!
      have hv4_lt : v4 < m := by omega
      set u : ℕ := w i4 / 7 ^ v4
      have hwi4_eq : w i4 = 7 ^ v4 * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd (w i4) 7)).symm
      have hu_nd7 : ¬ 7 ∣ u := by
        intro hd
        have hp7 : Nat.Prime 7 := by decide
        have hpow : 7 ^ (v4 + 1) ∣ w i4 := by
          rw [hwi4_eq, pow_succ]; exact mul_dvd_mul_left _ hd
        have := (hp7.pow_dvd_iff_le_factorization (Nat.pos_iff_ne_zero.mp (hpos i4))).mp hpow
        omega
      have hcop : Nat.Coprime u (7 ^ (m + 1 - v4)) :=
        (((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hu_nd7).symm).pow_right _
      obtain ⟨u', -, huu'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by
        have h1 : 1 ≤ m + 1 - v4 := by omega
        calc 1 < 7 ^ 1 := by decide
          _ ≤ 7 ^ (m + 1 - v4) := Nat.pow_le_pow_right (by decide) h1)
      have hu'_nd7 : ¬ (7 : ℤ) ∣ (u' : ℤ) := by
        intro hd
        have hd_nat : 7 ∣ u' := by exact_mod_cast hd
        have h7_div : 7 ∣ 7 ^ (m + 1 - v4) := dvd_pow_self 7 (by omega)
        have hmod7 : (u * u') % 7 = 1 % 7 := by
          rw [← Nat.mod_mod_of_dvd (u * u') h7_div, huu']
        have h0 : (u * u') % 7 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd_nat u)
        omega
      set lam1 : ℤ := (u' : ℤ) * (1 + (7 : ℤ) ^ (m - v4))
      have hlam1_nd7 : ¬ (7 : ℤ) ∣ lam1 := by
        apply not_seven_dvd_mul hu'_nd7
        intro hd
        have h7pow : (7 : ℤ) ∣ (7 : ℤ) ^ (m - v4) := dvd_pow_self (7 : ℤ) (by omega)
        have h1 : (7 : ℤ) ∣ 1 := by
          have : (1 : ℤ) = (1 + (7 : ℤ) ^ (m - v4)) - (7 : ℤ) ^ (m - v4) := by ring
          rw [this]; exact dvd_sub hd h7pow
        omega
      let d4 : Fin 4 → ℤ := fun idx => lam1 * (w (eIdx (idx.castLE (by decide))) : ℤ)
      obtain ⟨j, hj1, hj5, k, hk⟩ := sec5_core hm_pos d4 (fun idx => not_seven_dvd_mul hlam1_nd7 (hnd_other idx))
      set lam := lamLevel m 0 k * ((j : ℤ) * lam1)
      have hj7 : ¬ (7 : ℤ) ∣ (j : ℤ) := by omega
      have hlam7 : ¬ (7 : ℤ) ∣ lam :=
        not_seven_dvd_mul (not_seven_dvd_lamLevel hm_pos k) (not_seven_dvd_mul hj7 hlam1_nd7)
      refine exists_time_of_goodAt (m := m) (lam := lam) (fun i => ?_)
      obtain ⟨idx, rfl⟩ := eIdx.surjective i
      by_cases hlt4 : idx.val < 4
      · have hq := hk ⟨idx.val, hlt4⟩
        have hidx : (⟨idx.val, hlt4⟩ : Fin 4).castLE (by decide) = idx := Fin.ext rfl
        have heq : lam * (w (eIdx idx) : ℤ) = lamLevel m 0 k * ((j : ℤ) * d4 ⟨idx.val, hlt4⟩) := by
          dsimp only [lam, d4]; rw [hidx]; ring
        rw [← heq] at hq
        exact goodAt_of_q hq.1 hq.2
      · have h45 : idx = 4 ∨ idx = 5 := by have := idx.isLt; omega
        rcases h45 with rfl | rfl
        · -- `i4`: `lam * w i4 ≡ j * (M m + 7^v4) (mod N m)`, lying in `[M m, 6 * M m]`!
          rw [he4]
          have h7_wi4 : (7 : ℤ) ^ 1 ∣ ((j : ℤ) * lam1) * (w i4 : ℤ) := by
            simp only [pow_one]
            exact dvd_mul_of_dvd_right (by exact_mod_cast hi4_7) _
          have hfix0 : (lam * (w i4 : ℤ)) % N m = (((j : ℤ) * lam1) * (w i4 : ℤ)) % N m := by
            rw [show lam * (w i4 : ℤ) = lamLevel m 0 k * (((j : ℤ) * lam1) * (w i4 : ℤ)) by dsimp only [lam]; ring]
            exact lamLevel_emod_of_dvd_succ hm_pos k h7_wi4
          -- Prove `(lam1 * w i4) ≡ M m + 7 ^ v4 (mod N m)`!
          have huu'_sub : (7 : ℤ) ^ (m + 1 - v4) ∣ (u' : ℤ) * (u : ℤ) - 1 := by
            have h1 : ((u * u' : ℕ) : ℤ) % (7 : ℤ) ^ (m + 1 - v4) = 1 := by
              have : (u * u') % 7 ^ (m + 1 - v4) = 1 := huu'
              exact_mod_cast this
            have h2 : ((u' : ℤ) * (u : ℤ) - 1) % (7 : ℤ) ^ (m + 1 - v4) = 0 := by
              have hpos' : (1 : ℤ) < (7 : ℤ) ^ (m + 1 - v4) := by
                have : 1 ≤ m + 1 - v4 := by omega
                calc (1 : ℤ) < 7 ^ 1 := by norm_num
                  _ ≤ 7 ^ (m + 1 - v4) := pow_le_pow_right₀ (by norm_num) this
              rw [mul_comm, ← Nat.cast_mul, Int.sub_emod, h1, Int.emod_eq_of_lt (by norm_num) hpos',
                sub_self, Int.zero_emod]
            exact Int.dvd_of_emod_eq_zero h2
          obtain ⟨q_u, hq_u⟩ := huu'_sub
          have hlam1_wi4 : lam1 * (w i4 : ℤ) = (M m + (7 : ℤ) ^ v4) + N m * (q_u * (1 + (7 : ℤ) ^ (m - v4))) := by
            have hwi4_z : (w i4 : ℤ) = (7 : ℤ) ^ v4 * (u : ℤ) := by exact_mod_cast hwi4_eq
            have hp1 : (7 : ℤ) ^ v4 * (7 : ℤ) ^ (m - v4) = M m := by
              unfold M; rw [← pow_add, show v4 + (m - v4) = m by omega]
            have hp2 : (7 : ℤ) ^ v4 * (7 : ℤ) ^ (m + 1 - v4) = N m := by
              unfold N; rw [← pow_add, show v4 + (m + 1 - v4) = m + 1 by omega]
            dsimp only [lam1]; rw [hwi4_z]
            have hrel : (u' : ℤ) * (u : ℤ) = 1 + (7 : ℤ) ^ (m + 1 - v4) * q_u := by linear_combination hq_u
            calc (u' : ℤ) * (1 + (7 : ℤ) ^ (m - v4)) * ((7 : ℤ) ^ v4 * (u : ℤ))
                = ((u' : ℤ) * (u : ℤ)) * ((7 : ℤ) ^ v4 * (1 + (7 : ℤ) ^ (m - v4))) := by ring
              _ = (1 + (7 : ℤ) ^ (m + 1 - v4) * q_u) * ((7 : ℤ) ^ v4 * (1 + (7 : ℤ) ^ (m - v4))) := by rw [hrel]
              _ = ((7 : ℤ) ^ v4 + (7 : ℤ) ^ v4 * (7 : ℤ) ^ (m - v4)) +
                  ((7 : ℤ) ^ v4 * (7 : ℤ) ^ (m + 1 - v4)) * (q_u * (1 + (7 : ℤ) ^ (m - v4))) := by ring
              _ = (M m + (7 : ℤ) ^ v4) + N m * (q_u * (1 + (7 : ℤ) ^ (m - v4))) := by rw [hp1, hp2]; ring
          have hmod_j : (((j : ℤ) * lam1) * (w i4 : ℤ)) % N m = (j : ℤ) * (M m + (7 : ℤ) ^ v4) := by
            have hmul : ((j : ℤ) * lam1) * (w i4 : ℤ) =
                (j : ℤ) * (M m + (7 : ℤ) ^ v4) + N m * ((j : ℤ) * (q_u * (1 + (7 : ℤ) ^ (m - v4)))) := by
              linear_combination (j : ℤ) * hlam1_wi4
            have h7v4_pos : (0 : ℤ) < (7 : ℤ) ^ v4 := by positivity
            have h7v4_le : 7 * (7 : ℤ) ^ v4 ≤ M m := by
              unfold M
              rw [show (7 : ℤ) * (7 : ℤ) ^ v4 = (7 : ℤ) ^ (v4 + 1) by rw [pow_succ']]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            have hMpos := M_pos m; have hNeq := N_eq m
            have hj1z : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
            have hj5z : (j : ℤ) ≤ 5 := by exact_mod_cast hj5
            rw [hmul, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by nlinarith) (by nlinarith)]
          unfold GoodAt; rw [hfix0, hmod_j]
          have h7v4_pos : (0 : ℤ) < (7 : ℤ) ^ v4 := by positivity
          have h7v4_le : 7 * (7 : ℤ) ^ v4 ≤ M m := by
            unfold M
            rw [show (7 : ℤ) * (7 : ℤ) ^ v4 = (7 : ℤ) ^ (v4 + 1) by rw [pow_succ']]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hMpos := M_pos m
          have hj1z : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
          have hj5z : (j : ℤ) ≤ 5 := by exact_mod_cast hj5
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [he5]; exact goodAt_of_exact_val hMi5 hNi5 hlam7

end BarajasSerra7

/-! ## Part 3: three or more speeds divisible by `7` (`k = 6`) -/

namespace SevenFilter

lemma unitAddCircle_dist_ge_of_Icc (x δ : ℝ) (k : ℤ)
    (h1 : (k : ℝ) + δ ≤ x) (h2 : x ≤ (k : ℝ) + 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set m : ℤ := round x
  rcases le_or_gt m k with hmk | hkm
  · have hmk' : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
    have hle : δ ≤ x - (m : ℝ) := by linarith
    exact hle.trans (le_abs_self _)
  · have hkm1 : k + 1 ≤ m := Int.add_one_le_iff.mpr hkm
    have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm1
    have hle : δ ≤ -(x - (m : ℝ)) := by linarith
    exact hle.trans (neg_le_abs _)

lemma unitAddCircle_dist_ge_of_mod_Icc {N p : ℕ} (hN : 0 < N) (hp : 2 ≤ p)
    (lam w : ℕ) (hlo : N ≤ p * ((lam * w) % N)) (hhi : p * ((lam * w) % N) ≤ (p - 1) * N) :
    dist (((((lam : ℝ) / (N : ℝ)) * (w : ℝ) : ℝ)) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
  let q_nat : ℕ := (lam * w) / N
  let r_nat : ℕ := (lam * w) % N
  have hdiv : N * q_nat + r_nat = lam * w := Nat.div_add_mod (lam * w) N
  have hdiv_real : (N : ℝ) * (q_nat : ℝ) + (r_nat : ℝ) = (lam : ℝ) * (w : ℝ) := by
    exact_mod_cast hdiv
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hx_eq : ((lam : ℝ) / (N : ℝ)) * (w : ℝ) = ((q_nat : ℤ) : ℝ) + (r_nat : ℝ) / (N : ℝ) := by
    push_cast
    field_simp [ne_of_gt hN_pos]
    linarith
  have hlo_real : (N : ℝ) ≤ (p : ℝ) * (r_nat : ℝ) := by exact_mod_cast hlo
  have hhi_real : (p : ℝ) * (r_nat : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast hhi
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hp1] at hhi_real
  refine unitAddCircle_dist_ge_of_Icc _ (1 / (p : ℝ)) (q_nat : ℤ) ?_ ?_
  · rw [hx_eq]
    have h1 : 1 / (p : ℝ) ≤ (r_nat : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hN_pos]
      linarith
    linarith
  · rw [hx_eq]
    have h2 : (r_nat : ℝ) / (N : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have hsub : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
        field_simp [ne_of_gt hp_pos]
      rw [hsub, div_le_div_iff₀ hN_pos hp_pos]
      linarith
    linarith

lemma exists_pow_mul_not_dvd {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, 0 < n → ∃ e u : ℕ, 0 < u ∧ ¬ (p ∣ u) ∧ n = p ^ e * u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · obtain ⟨m, hm⟩ := hdvd
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hm_lt : m < n := by nlinarith
      obtain ⟨e, u, hu_pos, hnot, hmu⟩ := ih m hm_lt hm_pos
      refine ⟨e + 1, u, hu_pos, hnot, ?_⟩
      rw [hm, hmu, pow_succ]
      ring
    · exact ⟨0, n, hn, hdvd, by simp⟩

lemma div_pow_mod_pow_succ {p m : ℕ} (hp : 2 ≤ p) (a s : ℕ) (hs : s < p ^ m) :
    ((a * p ^ m + s) % p ^ (m + 1)) / p ^ m = a % p := by
  have hpm_pos : 0 < p ^ m := pow_pos (by omega) m
  have ha_eq : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
  have hlt : (a % p) * p ^ m + s < p ^ (m + 1) := by
    have hap : a % p ≤ p - 1 := by
      have := Nat.mod_lt a (by omega : 0 < p)
      omega
    calc
      (a % p) * p ^ m + s ≤ (p - 1) * p ^ m + s :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hap) s
      _ < (p - 1) * p ^ m + p ^ m := Nat.add_lt_add_left hs _
      _ = p ^ (m + 1) := by
        rw [pow_succ']
        cases p with
        | zero => omega
        | succ p' => simp [Nat.succ_mul]
  have hrew : a * p ^ m + s = ((a % p) * p ^ m + s) + p ^ (m + 1) * (a / p) := by
    conv_lhs => rw [ha_eq]
    rw [pow_succ']
    ring
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpm_pos, Nat.div_eq_of_lt hs, zero_add]

lemma add_mul_mod_inj {p : ℕ} (hp : Nat.Prime p) {q₀ b : ℕ} (hb : ¬ (p ∣ b)) :
    Function.Injective (fun x : Fin p => (q₀ + x.val * b) % p) := by
  intro x₁ x₂ heq
  by_contra hne
  have hval_ne : x₁.val ≠ x₂.val := fun hv => hne (Fin.ext hv)
  have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hb
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hle : q₀ + x₁.val * b ≤ q₀ + x₂.val * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b hlt.le) q₀
    have hdvd1 : p ∣ (q₀ + x₂.val * b) - (q₀ + x₁.val * b) :=
      (Nat.modEq_iff_dvd' hle).mp heq
    have hsub : (q₀ + x₂.val * b) - (q₀ + x₁.val * b) = (x₂.val - x₁.val) * b := by
      rw [Nat.add_sub_add_left, ← Nat.sub_mul]
    rw [hsub] at hdvd1
    have hdvd_diff : p ∣ x₂.val - x₁.val := hcop.dvd_of_dvd_mul_right hdvd1
    have := Nat.le_of_dvd (by omega) hdvd_diff
    omega
  · have hle : q₀ + x₂.val * b ≤ q₀ + x₁.val * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b hgt.le) q₀
    have hdvd1 : p ∣ (q₀ + x₁.val * b) - (q₀ + x₂.val * b) :=
      (Nat.modEq_iff_dvd' hle).mp heq.symm
    have hsub : (q₀ + x₁.val * b) - (q₀ + x₂.val * b) = (x₁.val - x₂.val) * b := by
      rw [Nat.add_sub_add_left, ← Nat.sub_mul]
    rw [hsub] at hdvd1
    have hdvd_diff : p ∣ x₁.val - x₂.val := hcop.dvd_of_dvd_mul_right hdvd1
    have := Nat.le_of_dvd (by omega) hdvd_diff
    omega

lemma card_filter_eq_le_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) {f : α → β} (hf : Function.Injective f) (y : β) :
    (s.filter (fun x => f x = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hf (ha.2.trans hb.2.symm)

theorem prime_filtering_step {k p m : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m)
    (e u : Fin k → ℕ) (hu_not : ∀ i, ¬ (p ∣ u i))
    (hlevel : ∀ j < m, (Finset.univ.filter (fun i : Fin k => e i = j)).card ≤ (p - 1) / 2) :
    ∀ t ≤ m, ∃ lam : ℕ, ¬ (p ∣ lam) ∧
      ∀ i : Fin k, m - t ≤ e i → e i < m →
        1 ≤ ((lam * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m ∧
        ((lam * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m ≤ p - 2 := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨1, ?_, fun i hge hlt => by omega⟩
    intro hdvd
    have := Nat.le_of_dvd zero_lt_one hdvd
    omega
  | succ t ih =>
    intro ht_le
    obtain ⟨lam₀, hlam₀, hprev⟩ := ih (by omega)
    let j : ℕ := m - (t + 1)
    have hj_lt : j < m := by omega
    let Sj : Finset (Fin k) := Finset.univ.filter (fun i => e i = j)
    let f_digit : Fin k → Fin p → ℕ :=
      fun i x => (((lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m
    have hdigit_formula : ∀ i ∈ Sj, ∀ x : Fin p,
        f_digit i x = ((((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m) +
          x.val * (lam₀ * u i)) % p := by
      intro i hi x
      have hei : e i = j := (Finset.mem_filter.mp hi).2
      dsimp [f_digit]
      rw [hei]
      let q₀ : ℕ := ((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m
      let s₀ : ℕ := ((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) % p ^ m
      have hs₀_lt : s₀ < p ^ m := Nat.mod_lt _ (pow_pos (by omega) m)
      have hrem_decomp : (lam₀ * (p ^ j * u i)) % p ^ (m + 1) = q₀ * p ^ m + s₀ := by
        dsimp only [q₀, s₀]
        rw [mul_comm _ (p ^ m), Nat.div_add_mod]
      have hpow_add : p ^ (m - j) * p ^ j = p ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj_lt)]
      have hexpand : (lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ j * u i) =
          lam₀ * (p ^ j * u i) + (x.val * (lam₀ * u i)) * p ^ m := by
        calc
          (lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ j * u i)
            = lam₀ * (p ^ j * u i) + (x.val * (lam₀ * u i)) * (p ^ (m - j) * p ^ j) := by ring
          _ = lam₀ * (p ^ j * u i) + (x.val * (lam₀ * u i)) * p ^ m := by rw [hpow_add]
      have hmod_N : ((lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ j * u i)) % p ^ (m + 1) =
          ((q₀ + x.val * (lam₀ * u i)) * p ^ m + s₀) % p ^ (m + 1) := by
        rw [hexpand]
        conv_lhs => rw [← Nat.div_add_mod (lam₀ * (p ^ j * u i)) (p ^ (m + 1)), hrem_decomp]
        have hring : p ^ (m + 1) * (lam₀ * (p ^ j * u i) / p ^ (m + 1)) + (q₀ * p ^ m + s₀) +
            x.val * (lam₀ * u i) * p ^ m =
            ((q₀ + x.val * (lam₀ * u i)) * p ^ m + s₀) +
            p ^ (m + 1) * (lam₀ * (p ^ j * u i) / p ^ (m + 1)) := by ring
        rw [hring, Nat.add_mul_mod_self_left]
      rw [hmod_N]
      exact div_pow_mod_pow_succ (by omega) (q₀ + x.val * (lam₀ * u i)) s₀ hs₀_lt
    let badFor : Fin k → Finset (Fin p) :=
      fun i => Finset.univ.filter (fun x : Fin p => f_digit i x = 0 ∨ f_digit i x = p - 1)
    have hbad_card : ∀ i ∈ Sj, (badFor i).card ≤ 2 := by
      intro i hi
      have hb_not : ¬ (p ∣ lam₀ * u i) := by
        intro hdvd
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact hlam₀ h1
        · exact hu_not i h2
      let g : Fin p → ℕ :=
        fun x => ((((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m) + x.val * (lam₀ * u i)) % p
      have hg_inj : Function.Injective g := add_mul_mod_inj hp hb_not
      have hsub : badFor i ⊆
          (Finset.univ.filter (fun x => g x = 0)) ∪ (Finset.univ.filter (fun x => g x = p - 1)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [hdigit_formula i hi x] at hx
        rcases hx.2 with h0 | hp1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp1⟩)
      calc
        (badFor i).card ≤ ((Finset.univ.filter (fun x => g x = 0)) ∪
            (Finset.univ.filter (fun x => g x = p - 1))).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (fun x => g x = 0)).card +
            (Finset.univ.filter (fun x => g x = p - 1)).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (card_filter_eq_le_one _ hg_inj 0)
            (card_filter_eq_le_one _ hg_inj (p - 1))
        _ = 2 := rfl
    let allBad : Finset (Fin p) := Sj.biUnion badFor
    have hallBad_lt : allBad.card < p := by
      calc
        allBad.card ≤ ∑ i ∈ Sj, (badFor i).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Sj, 2 := Finset.sum_le_sum hbad_card
        _ = 2 * Sj.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * ((p - 1) / 2) := Nat.mul_le_mul_left 2 (hlevel j hj_lt)
        _ ≤ p - 1 := Nat.mul_div_le (p - 1) 2
        _ < p := by omega
    have hexists_good : (Finset.univ \ allBad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin p)) ⊆ allBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_fin] at hcard
      omega
    obtain ⟨x₀, hx₀⟩ := hexists_good
    have hx₀_not_bad : x₀ ∉ allBad := (Finset.mem_sdiff.mp hx₀).2
    let lam : ℕ := lam₀ * (1 + x₀.val * p ^ (m - j))
    have hlam_not : ¬ (p ∣ lam) := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hlam₀ h1
      · have hdvd_pow : p ∣ x₀.val * p ^ (m - j) := by
          refine dvd_mul_of_dvd_right ?_ x₀.val
          exact dvd_pow_self p (by omega)
        have hdvd_one : p ∣ 1 := (Nat.dvd_add_left hdvd_pow).mp h2
        have := Nat.le_of_dvd zero_lt_one hdvd_one
        omega
    refine ⟨lam, hlam_not, fun i hge hlt => ?_⟩
    rcases eq_or_lt_of_le hge with hei_eq | hei_gt
    · have hi_mem : i ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei_eq.symm⟩
      have hx_not_i : x₀ ∉ badFor i := fun h => hx₀_not_bad (Finset.mem_biUnion.mpr ⟨i, hi_mem, h⟩)
      have hnot_or : ¬ (f_digit i x₀ = 0 ∨ f_digit i x₀ = p - 1) := by
        intro hor
        exact hx_not_i (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hor⟩)
      have hlt_p : f_digit i x₀ < p := by
        dsimp [f_digit]
        have hlt_N := Nat.mod_lt ((lam₀ * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i))
          (pow_pos (by omega : 0 < p) (m + 1))
        rw [pow_succ] at hlt_N
        exact Nat.div_lt_of_lt_mul hlt_N
      change 1 ≤ f_digit i x₀ ∧ f_digit i x₀ ≤ p - 2
      omega
    · have hge_prev : m - t ≤ e i := by omega
      have hmod_same : (lam * (p ^ (e i) * u i)) % p ^ (m + 1) =
          (lam₀ * (p ^ (e i) * u i)) % p ^ (m + 1) := by
        dsimp [lam]
        have he_split : m - j + e i = (m + 1) + (e i - (j + 1)) := by omega
        have hexp : (lam₀ * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i) =
            lam₀ * (p ^ (e i) * u i) +
            p ^ (m + 1) * (lam₀ * x₀.val * u i * p ^ (e i - (j + 1))) := by
          calc
            (lam₀ * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i)
              = lam₀ * (p ^ (e i) * u i) +
                (lam₀ * x₀.val * u i) * (p ^ (m - j) * p ^ (e i)) := by ring
            _ = lam₀ * (p ^ (e i) * u i) +
                (lam₀ * x₀.val * u i) * p ^ ((m + 1) + (e i - (j + 1))) := by
                  rw [← pow_add, he_split]
            _ = lam₀ * (p ^ (e i) * u i) +
                p ^ (m + 1) * (lam₀ * x₀.val * u i * p ^ (e i - (j + 1))) := by
                  rw [pow_add]; ring
        rw [hexp, Nat.add_mul_mod_self_left]
      rw [hmod_same]
      exact hprev i hge_prev hlt

theorem prime_filtering_finish {k p m : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (w e u : Fin k → ℕ) (hu_not : ∀ i, ¬ (p ∣ u i))
    (hw_decomp : ∀ i, w i = p ^ (e i) * u i) (he_le : ∀ i, e i ≤ m)
    (lam : ℕ) (hlam_not : ¬ (p ∣ lam))
    (hdigits : ∀ i : Fin k, e i < m →
      1 ≤ ((lam * w i) % p ^ (m + 1)) / p ^ m ∧
      ((lam * w i) % p ^ (m + 1)) / p ^ m ≤ p - 2) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
  let N : ℕ := p ^ (m + 1)
  have hN_pos : 0 < N := pow_pos (by omega) (m + 1)
  refine ⟨(lam : ℝ) / (N : ℝ), by positivity, fun i => ?_⟩
  rcases lt_or_eq_of_le (he_le i) with hlt | heq
  · obtain ⟨hq_lo, hq_hi⟩ := hdigits i hlt
    let q_i : ℕ := ((lam * w i) % N) / p ^ m
    let s_i : ℕ := ((lam * w i) % N) % p ^ m
    have hq_lo' : 1 ≤ q_i := hq_lo
    have hq_hi' : q_i ≤ p - 2 := hq_hi
    have hs_lt : s_i < p ^ m := Nat.mod_lt _ (pow_pos (by omega) m)
    have hrem_eq : (lam * w i) % N = p ^ m * q_i + s_i :=
      (Nat.div_add_mod ((lam * w i) % N) (p ^ m)).symm
    have hN_eq : N = p * p ^ m := pow_succ' p m
    have hlo : N ≤ p * ((lam * w i) % N) := by
      rw [hrem_eq, hN_eq]
      have : p ^ m ≤ p ^ m * q_i := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have hhi : p * ((lam * w i) % N) ≤ (p - 1) * N := by
      rw [hrem_eq, hN_eq]
      have h1 : p ^ m * q_i + s_i ≤ p ^ m * (p - 2) + (p ^ m - 1) := by
        have hmul : p ^ m * q_i ≤ p ^ m * (p - 2) := Nat.mul_le_mul_left _ hq_hi'
        omega
      have h2 : p ^ m * (p - 2) + (p ^ m - 1) < p ^ m * (p - 1) := by
        have hpm_pos : 0 < p ^ m := pow_pos (by omega) m
        have hsub : p - 1 = (p - 2) + 1 := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one]
        omega
      have h3 : p ^ m * q_i + s_i ≤ p ^ m * (p - 1) := by omega
      nlinarith
    exact unitAddCircle_dist_ge_of_mod_Icc hN_pos (by omega) lam (w i) hlo hhi
  · have hwi : w i = p ^ m * u i := by rw [hw_decomp i, heq]
    have hprod_not : ¬ (p ∣ lam * u i) := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hlam_not h1
      · exact hu_not i h2
    let r_u : ℕ := (lam * u i) % p
    have hru_ge : 1 ≤ r_u := by
      refine Nat.one_le_iff_ne_zero.mpr ?_
      intro h0
      exact hprod_not (Nat.dvd_of_mod_eq_zero h0)
    have hru_lt : r_u < p := Nat.mod_lt _ (by omega)
    have hru_le : r_u ≤ p - 1 := by omega
    have hmod_eq : (lam * w i) % N = r_u * p ^ m := by
      dsimp [N]
      rw [hwi]
      have hrew : lam * (p ^ m * u i) = r_u * p ^ m + p ^ (m + 1) * ((lam * u i) / p) := by
        have hdiv := (Nat.div_add_mod (lam * u i) p).symm
        calc
          lam * (p ^ m * u i) = (lam * u i) * p ^ m := by ring
          _ = (p * ((lam * u i) / p) + r_u) * p ^ m := by rw [← hdiv]
          _ = r_u * p ^ m + p ^ (m + 1) * ((lam * u i) / p) := by rw [pow_succ']; ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hru_lt (pow_pos (by omega) m)
    have hN_eq : N = p * p ^ m := pow_succ' p m
    have hlo : N ≤ p * ((lam * w i) % N) := by
      rw [hmod_eq, hN_eq]
      nlinarith [pow_pos (by omega : 0 < p) m]
    have hhi : p * ((lam * w i) % N) ≤ (p - 1) * N := by
      rw [hmod_eq, hN_eq]
      nlinarith [pow_pos (by omega : 0 < p) m]
    exact unitAddCircle_dist_ge_of_mod_Icc hN_pos (by omega) lam (w i) hlo hhi

/-- Seven runners (`k = 6`) with at least three speeds divisible by `7`: a lonely time exists.
At least two speeds are prime to `7` (five of the speeds have gcd `1`), so every `7`-adic level below
the top one holds at most three speeds and the filtering step applies. -/
theorem six_of_three_mult_seven (w : Fin 6 → ℕ) (hw : ∀ i : Fin 6, 0 < w i)
    (herase : ∀ i₀ : Fin 6, (Finset.univ.erase i₀).gcd w = 1)
    (hcard3 : 3 ≤ (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)).card) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 6, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  have hp7 : Nat.Prime 7 := by decide
  have hdvd7 : ∃ i : Fin 6, 7 ∣ w i := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)).card)
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hunit : ∃ i j : Fin 6, i ≠ j ∧ ¬ 7 ∣ w i ∧ ¬ 7 ∣ w j := by
    have key : ∀ i₀ : Fin 6, ∃ j, j ≠ i₀ ∧ ¬ 7 ∣ w j := by
      intro i₀
      by_contra hcon
      push Not at hcon
      have h1 : 7 ∣ (Finset.univ.erase i₀).gcd w :=
        Finset.dvd_gcd (fun j hj => hcon j (Finset.ne_of_mem_erase hj))
      rw [herase i₀] at h1
      have := Nat.le_of_dvd one_pos h1
      omega
    obtain ⟨j, _, hj⟩ := key 0
    obtain ⟨k, hk, hk'⟩ := key j
    exact ⟨j, k, hk.symm, hj, hk'⟩
  have hex := fun i => exists_pow_mul_not_dvd (p := 7) (by decide) (w i) (hw i)
  let e : Fin 6 → ℕ := fun i => Classical.choose (hex i)
  let u : Fin 6 → ℕ := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hu_spec : ∀ i, 0 < u i ∧ ¬ (7 ∣ u i) ∧ w i = 7 ^ (e i) * u i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  have hu_not : ∀ i, ¬ (7 ∣ u i) := fun i => (hu_spec i).2.1
  have hw_decomp : ∀ i, w i = 7 ^ (e i) * u i := fun i => (hu_spec i).2.2
  let m : ℕ := Finset.univ.sup e
  have he_le : ∀ i, e i ≤ m := fun i => Finset.le_sup (Finset.mem_univ i)
  have hm_ge : 1 ≤ m := by
    obtain ⟨i₀, hi₀⟩ := hdvd7
    have he_pos : 1 ≤ e i₀ := by
      rcases Nat.eq_zero_or_pos (e i₀) with h0 | hpos
      · exfalso
        rw [hw_decomp i₀, h0, pow_zero, one_mul] at hi₀
        exact hu_not i₀ hi₀
      · exact hpos
    exact le_trans he_pos (he_le i₀)
  let S₀ : Finset (Fin 6) := Finset.univ.filter (fun i => e i = 0)
  have hmem₀ : ∀ i, ¬ 7 ∣ w i → e i = 0 := by
    intro i hndvd
    rcases Nat.eq_zero_or_pos (e i) with h0 | hpos
    · exact h0
    · exfalso
      apply hndvd
      rw [hw_decomp i]
      exact dvd_mul_of_dvd_left (dvd_pow_self 7 (by omega)) _
  have hS₀_eq_sdiff : S₀ = Finset.univ \ (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)) := by
    ext i
    simp only [S₀, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro he0 hdvd
      rw [hw_decomp i, he0, pow_zero, one_mul] at hdvd
      exact hu_not i hdvd
    · exact hmem₀ i
  have hS₀_card : S₀.card ≤ 3 := by
    rw [hS₀_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    omega
  have hS₀_two : 2 ≤ S₀.card := by
    obtain ⟨i, j, hij, hi, hj⟩ := hunit
    exact Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem₀ i hi⟩,
      j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem₀ j hj⟩, hij⟩
  let Sₘ : Finset (Fin 6) := Finset.univ.filter (fun i => e i = m)
  have hSₘ_ne : Sₘ.Nonempty := by
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ e ⟨0, Finset.mem_univ 0⟩
    have he_max : e i_max = m := le_antisymm (he_le i_max) (Finset.sup_le fun i _ => hi_max i (Finset.mem_univ i))
    exact ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ i_max, he_max⟩⟩
  have hcard_Sₘ : 1 ≤ Sₘ.card := Finset.card_pos.mpr hSₘ_ne
  have hlevels : ∀ j < m, (Finset.univ.filter (fun i : Fin 6 => e i = j)).card ≤ (7 - 1) / 2 := by
    intro j hj_lt
    rcases eq_or_ne j 0 with rfl | hj0
    · change S₀.card ≤ (7 - 1) / 2
      omega
    · let Sj : Finset (Fin 6) := Finset.univ.filter (fun i => e i = j)
      have hdisj0j : Disjoint S₀ Sj := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2; omega
      have hdisj_m : Disjoint (S₀ ∪ Sj) Sₘ := by
        rw [Finset.disjoint_left]
        intro i hi_u hi_m
        have hem : e i = m := (Finset.mem_filter.mp hi_m).2
        rcases Finset.mem_union.mp hi_u with hi0 | hij
        · have := (Finset.mem_filter.mp hi0).2; omega
        · have := (Finset.mem_filter.mp hij).2; omega
      have htot : S₀.card + Sj.card + Sₘ.card ≤ 6 := by
        rw [← Finset.card_union_of_disjoint hdisj0j, ← Finset.card_union_of_disjoint hdisj_m]
        exact le_trans (Finset.card_le_univ _) (by simp)
      change Sj.card ≤ (7 - 1) / 2
      omega
  have h7_cast : (((6 + 1 : ℕ) : ℝ)) = (7 : ℝ) := by norm_num
  rw [h7_cast]
  obtain ⟨lam, hlam_not, hstep⟩ := prime_filtering_step hp7 (by decide) hm_ge e u hu_not hlevels m le_rfl
  refine prime_filtering_finish hp7 (by decide) w e u hu_not hw_decomp he_le lam hlam_not ?_
  intro i hlt
  rw [hw_decomp i]
  exact hstep i (by omega) hlt

end SevenFilter

/-! ## Part 4: eight lonely runners (`m = 7`) -/

/-!
# Eight lonely runners on the bounded sieved regime (`k = 7`)

The eight-runner case of the Lonely Runner Conjecture is a theorem of Rosenfeld
(arXiv:2509.14111, 2025). This file proves the bounded, sieved regime of the reduction by the
prime sieve of that paper, with the level structure of Trakulthongchai (arXiv:2511.22427), checked
by the kernel (`decide +kernel`).

Outline. If no time is lonely, every prime `p` of a list of 27 primes (31 to 163 except 41) divides
some speed: otherwise scaling by a unit mod `8p` and folding signs gives lifts `y` of residues in
`[1, p/2]`, one of them `1`, with at least two odd lifts and a lift divisible by 8 (from the sieve
conditions of the reduction), and `Sieve p` gives a lonely time `s / (8p)`. With the divisors
8, 3, 5 and 7, the product of the speeds is at least `840` times the product of the 27 primes, which
contradicts AM-GM and `sum w ≤ 28^6`.

`Sieve p` is proved by a search over the residue tuples (`root`):

* Level `p`. A time is a bit; `R p a` holds the times `s ∈ ((p-1)/8, p/2]` with `s a mod p` in
  `[p/8, 7p/8]`. The search keeps the set `U` of times that are good for the residues chosen so far,
  takes the lowest time left (a gcd with a power of two) and branches on the residues that are bad at
  that time (`node`); a residue tried earlier is put in a set `F` and never used again below, so each
  tuple is visited once. With two residues left, one big-number test settles all pairs at once
  (`node4`, `fast_sound`): the blocks `U ∧ R x ∧ R y` are laid side by side and a single addition
  detects a zero block.
* Lifts. A tuple with no good time at level `p` goes to `liftCheck`: for the parities, then the
  classes mod 4, then mod 8 of the lifts, a time `(L α + p β) / (L p)` with `L = 2, 4, 8` is found
  for all 128 patterns at once, again in blocks (`V`, `andV`, `NZ`). The rows are taken in the log
  domain of a generator `g`, so a row is a shift of a base row; soundness does not need `g` to be a
  primitive root.

The search is split into pieces (`root p g lo n`) to bound the memory of each kernel check. The
pieces are stated as `def`s of type `PLift _`, not as theorems: theorems are elaborated on parallel
threads, and the memory of the checks would add up.
-/

namespace LR8

/- ## Kernel helpers -/

/-- The bits `s < n` with `f s`. -/
def bitsR (f : Nat → Bool) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (bif f k then Nat.pow 2 k else 0)) n

/-- The values `f i`, `i < n`, side by side in slots of `W` bits. -/
def slotsR (W : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun k ih => Nat.add ih (Nat.mul (f k) (Nat.pow 2 (Nat.mul W k)))) n

/-- The values of a list side by side in slots of `S` bits. -/
def slotsL (S : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun v _ ih => Nat.add v (Nat.mul (Nat.pow 2 S) ih)) l

/-- `n` slots of `W` bits, each holding `1`. -/
def rep (W n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (Nat.sub (Nat.pow 2 W) 1)

/-- `f` holds on the value `2^i` of every set bit `i` of `Z` (lowest first). -/
def allLow (BIG : Nat) (f : Nat → Bool) (fuel Z : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun Z => Nat.beq Z 0)
    (fun _ ih Z => bif Nat.beq Z 0 then true else
      Nat.rec (motive := fun _ => Bool) false
        (fun m _ => bif f (Nat.succ m) then ih (Nat.xor Z (Nat.succ m)) else false) (Nat.gcd Z BIG))
    fuel Z

/-- `k` from `v = (2^W)^k`. -/
def idx (W v : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.mod v (Nat.mul (Nat.sub (Nat.pow 2 W) 1) (Nat.sub (Nat.pow 2 W) 1))) 1)
    (Nat.sub (Nat.pow 2 W) 1)

/-- Residues `y0 + i`, `i < n`, with bit `W i` of `C` set (as literals `Nat.succ m`). -/
def scan (W n y0 C : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat) (fun _ _ => [])
    (fun _ ih y C =>
      Nat.rec (motive := fun _ => List Nat) (ih 1 (Nat.shiftRight C W))
        (fun m _ => bif Nat.beq (Nat.mod C 2) 1 then
            Nat.succ m :: ih (Nat.succ (Nat.succ m)) (Nat.shiftRight C W)
          else ih (Nat.succ (Nat.succ m)) (Nat.shiftRight C W)) y)
    n y0 C

/-- Run `sub x F` on the entries `x` of `l` outside `F`, adding each of them to `F` afterwards. -/
def iter (sub : Nat → Nat → Bool) (l : List Nat) (F : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ ih F => bif Nat.beq (Nat.land F (Nat.pow 2 x)) 0 then
        (bif sub x F then ih (Nat.lor F (Nat.pow 2 x)) else false)
      else ih F) l F

/- ## Level `p`: rows and tables -/

/-- `s * a mod p` lies in `[p/8, 7p/8]`. -/
def good (p a s : Nat) : Bool :=
  Nat.ble p (Nat.mul 8 (Nat.mod (Nat.mul s a) p)) &&
    Nat.ble (Nat.mul 8 (Nat.mod (Nat.mul s a) p)) (Nat.mul 7 p)

def hh (p : Nat) : Nat := Nat.div p 2
def mm (p : Nat) : Nat := Nat.div (Nat.sub p 1) 8
def dd (p : Nat) : Nat := Nat.sub (hh p) (mm p)
def ww (p : Nat) : Nat := Nat.add (dd p) 1
def BIG (p : Nat) : Nat := Nat.pow 2 (dd p)

/-- Bit `r` is set iff the time `r + (p - 1) / 8 + 1` is good for the residue `a`. -/
def R (p a : Nat) : Nat :=
  Nat.shiftRight (bitsR (good p a) (Nat.add (hh p) 1)) (Nat.add (mm p) 1)

def RALL (p : Nat) : Nat := slotsR (ww p) (fun i => R p (Nat.succ i)) (hh p)
def REPH (p : Nat) : Nat := rep (ww p) (hh p)
def ONESH (p : Nat) : Nat := Nat.mul (REPH p) (Nat.sub (Nat.pow 2 (dd p)) 1)
def GUARDH (p : Nat) : Nat := Nat.mul (REPH p) (Nat.pow 2 (dd p))

/-- The residues in `[1, p/2]` that are bad at the time with bit value `v`. -/
def cl (p v : Nat) : List Nat :=
  scan (ww p) (hh p) 1 (Nat.xor (REPH p) (Nat.land (Nat.div (RALL p) v) (REPH p)))

def rowvec (p x : Nat) : Nat := Nat.land (Nat.mul (R p x) (REPH p)) (RALL p)
def PT (p v : Nat) : Nat := slotsL (Nat.mul (ww p) (hh p)) ((cl p v).map (rowvec p))
def REPv (p v : Nat) : Nat := rep (ww p) (Nat.mul (cl p v).length (hh p))
def ONESv (p v : Nat) : Nat := Nat.mul (REPv p v) (Nat.sub (Nat.pow 2 (dd p)) 1)
def GUARDv (p v : Nat) : Nat := Nat.mul (REPv p v) (Nat.pow 2 (dd p))

/- ## Lifts: levels `2p`, `4p`, `8p` (rows in the log domain of the generator `g`) -/

/-- The position `m / p + o / L` is at distance at least `1/8` from `0`. -/
def okb (p L o m : Nat) : Bool :=
  Nat.ble (Nat.mul L p) (Nat.mul 8 (Nat.mod (Nat.add (Nat.mul L m) (Nat.mul p o)) (Nat.mul L p))) &&
    Nat.ble (Nat.mul 8 (Nat.mod (Nat.add (Nat.mul L m) (Nat.mul p o)) (Nat.mul L p)))
      (Nat.mul 7 (Nat.mul L p))

def BASE (p g L o : Nat) : Nat :=
  bitsR (fun k => okb p L o (Nat.mod (Nat.pow g k) p)) (Nat.mul 2 (Nat.sub p 1))

def DL (p g : Nat) : Nat :=
  slotsR 0 (fun j => Nat.mul j (Nat.pow 2 (Nat.mul 8 (Nat.mod (Nat.pow g j) p)))) (Nat.sub p 1)

def dl (p g t : Nat) : Nat := Nat.mod (Nat.shiftRight (DL p g) (Nat.mul 8 t)) 256

/-- Bit `i < p - 1` set: the time `g^i % p` is good for the residue `t` with offset `o / L`. -/
def rowl (p g L o t : Nat) : Nat :=
  bif Nat.beq (Nat.mod (Nat.pow g (dl p g t)) p) t then
    Nat.mod (Nat.shiftRight (BASE p g L o) (dl p g t)) (Nat.pow 2 (Nat.sub p 1))
  else 0

def REPl (p : Nat) : Nat := rep p 128
def ONESl (p : Nat) : Nat := Nat.mul (REPl p) (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1)
def GUARDl (p : Nat) : Nat := Nat.mul (REPl p) (Nat.pow 2 (Nat.sub p 1))

/-- The blocks `q < 128` with bit `i` of `q` equal to `b`, filled with `c`. -/
def SEL (p c b i : Nat) : Nat :=
  slotsR p (fun q => bif Nat.beq (Nat.mod (Nat.shiftRight q i) 2) b then c else 0) 128

/-- Block `q`: the row of `t` with offset `o0` (bit `i` of `q` clear) or `o1` (bit set). -/
def V (p g L o0 o1 t i : Nat) : Nat :=
  Nat.lor
    (Nat.land (Nat.mul (rowl p g L o0 t) (REPl p)) (SEL p (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1) 0 i))
    (Nat.land (Nat.mul (rowl p g L o1 t) (REPl p)) (SEL p (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1) 1 i))

/-- AND of the `V`s of the residues `ts` with known classes `ds` mod `L / 2`, positions from `i`. -/
def andV (p g L β : Nat) (ts ds : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat → Nat) (fun _ _ => ONESl p)
    (fun t _ ih ds i => List.rec (motive := fun _ => Nat) (ONESl p)
      (fun d ds' _ => Nat.land
        (V p g L (Nat.mod (Nat.mul β d) L) (Nat.mod (Nat.mul β (Nat.add d (Nat.div L 2))) L) t i)
        (ih ds' (Nat.succ i))) ds) ts ds i

/-- Guard bit of block `q` set iff block `q` of `X` is not zero. -/
def NZ (p X : Nat) : Nat := Nat.land (Nat.add X (ONESl p)) (GUARDl p)

def bit (q i : Nat) : Nat := Nat.mod (Nat.shiftRight q i) 2

/-- Parity patterns (bit `i` = parity of entry `i`) with one to five even entries. -/
def VALID2 (p : Nat) : Nat :=
  slotsR p (fun q => bif (Nat.ble 2 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bit q 0)
      (bit q 1)) (bit q 2)) (bit q 3)) (bit q 4)) (bit q 5)) (bit q 6)) &&
    Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bit q 0)
      (bit q 1)) (bit q 2)) (bit q 3)) (bit q 4)) (bit q 5)) (bit q 6)) 6)
    then Nat.pow 2 (Nat.sub p 1) else 0) 128

def vzs (p z i acc : Nat) : Nat :=
  bif Nat.beq (bit z i) 1 then Nat.land acc (SEL p (Nat.pow 2 (Nat.sub p 1)) 1 i) else acc

/-- Guard bits of the blocks `q` with bit `i` clear for some `i < 7` with bit `i` of `z` set. -/
def VZ (p z : Nat) : Nat :=
  Nat.xor (GUARDl p)
    (vzs p z 6 (vzs p z 5 (vzs p z 4 (vzs p z 3 (vzs p z 2 (vzs p z 1 (vzs p z 0 (GUARDl p))))))))

def dg (q b i : Nat) (acc : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) (0 :: acc) (fun m _ => Nat.succ m :: acc)
    (Nat.add (bit q i) (Nat.mul 2 (bit b i)))

/-- The digits `bit q i + 2 * bit b i`, `i < 7`, as literals. -/
def digs (q b : Nat) : List Nat :=
  dg q b 0 (dg q b 1 (dg q b 2 (dg q b 3 (dg q b 4 (dg q b 5 (dg q b 6 []))))))

def lift8 (p g : Nat) (ts : List Nat) (q b : Nat) : Bool :=
  Nat.beq (Nat.land (VZ p (Nat.sub 127 (Nat.lor q b)))
    (Nat.lor (NZ p (andV p g 8 1 ts (digs q b) 0)) (NZ p (andV p g 8 3 ts (digs q b) 0))))
    (VZ p (Nat.sub 127 (Nat.lor q b)))

def lift4 (p g : Nat) (ts : List Nat) (q : Nat) : Bool :=
  allLow (Nat.pow 2 (Nat.mul p 128))
    (fun vz => Nat.rec (motive := fun _ => Bool) (lift8 p g ts q 0)
      (fun m _ => lift8 p g ts q (Nat.succ m)) (idx p (Nat.div vz (Nat.pow 2 (Nat.sub p 1))))) 129
    (Nat.xor (VZ p (Nat.sub 127 q))
      (Nat.land (VZ p (Nat.sub 127 q)) (NZ p (andV p g 4 1 ts (digs q 0) 0))))

def liftCheck (p g : Nat) (ts : List Nat) : Bool :=
  allLow (Nat.pow 2 (Nat.mul p 128))
    (fun vz => Nat.rec (motive := fun _ => Bool) (lift4 p g ts 0)
      (fun m _ => lift4 p g ts (Nat.succ m)) (idx p (Nat.div vz (Nat.pow 2 (Nat.sub p 1))))) 129
    (Nat.xor (VALID2 p) (Nat.land (VALID2 p) (NZ p (andV p g 2 1 ts [0, 0, 0, 0, 0, 0, 0] 0))))

/- ## The search -/

/-- Row `x` of the pair test: every `y` outside `F` whose block is zero passes the lift check. -/
def rowchk (p g : Nat) (ch : List Nat) (U x F : Nat) : Bool :=
  bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.land U (R p x)) (REPH p)) (RALL p)) (ONESH p))
      (GUARDH p)) (GUARDH p) then true
  else allLow (Nat.pow 2 (Nat.mul (ww p) (hh p)))
    (fun vz => Nat.rec (motive := fun _ => Bool) false
      (fun m _ => bif Nat.beq (Nat.land F (Nat.pow 2 (Nat.succ m))) 0 then
          liftCheck p g (Nat.succ m :: x :: ch) else true)
      (Nat.succ (idx (ww p) (Nat.div vz (Nat.pow 2 (dd p))))))
    (Nat.succ (hh p))
    (Nat.xor (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.land U (R p x)) (REPH p)) (RALL p)) (ONESH p))
      (GUARDH p)) (GUARDH p))

/-- Two residues left: the pair test, then row by row if it finds a zero block. -/
def node4 (p g : Nat) (ch : List Nat) (U F : Nat) : Bool :=
  bif Nat.beq U 0 then false else
  Nat.rec (motive := fun _ => Bool) false
    (fun m _ =>
      bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p (Nat.succ m))) (PT p (Nat.succ m)))
        (ONESv p (Nat.succ m))) (GUARDv p (Nat.succ m))) (GUARDv p (Nat.succ m)) then true
      else iter (rowchk p g ch U) (cl p (Nat.succ m)) F)
    (Nat.gcd U (BIG p))

/-- Branch on the residues that are bad at the lowest time left in `U`. -/
def node (p : Nat) (sub : List Nat → Nat → Nat → Bool) (ch : List Nat) (U F : Nat) : Bool :=
  bif Nat.beq U 0 then false else
  Nat.rec (motive := fun _ => Bool) false
    (fun m _ => iter (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p (Nat.succ m)) F)
    (Nat.gcd U (BIG p))

def node1 (p g : Nat) : List Nat → Nat → Nat → Bool := node p (node p (node p (node4 p g)))

def rootLoop (p g lo n cnt x F : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih x' F => Nat.rec (motive := fun _ => Bool) false
      (fun m _ =>
        bif Nat.beq (Nat.mod (R p (Nat.succ m)) 2) 1 then ih (Nat.succ (Nat.succ m)) F
        else bif Nat.ble lo (Nat.succ m) && Nat.blt (Nat.succ m) (Nat.add lo n) then
          (bif node1 p g [Nat.succ m, 1] (Nat.land (R p 1) (R p (Nat.succ m))) F then
            ih (Nat.succ (Nat.succ m)) (Nat.lor F (Nat.pow 2 (Nat.succ m))) else false)
        else ih (Nat.succ (Nat.succ m)) (Nat.lor F (Nat.pow 2 (Nat.succ m)))) x')
    cnt x F

/-- The tuples whose smallest residue that is bad at the first time lies in `[lo, lo + n)`. -/
def root (p g lo n : Nat) : Bool :=
  Nat.beq (Nat.mod (R p 1) 2) 1 && rootLoop p g lo n (hh p) 1 0

/- ## Bit lemmas -/

theorem bitsR_succ (f : ℕ → Bool) (n : ℕ) :
    bitsR f (n + 1) = bitsR f n + (bif f n then 2 ^ n else 0) := rfl

theorem bitsR_lt (f : ℕ → Bool) (n : ℕ) : bitsR f n < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [bitsR_succ, pow_succ]
    cases f n
    · simp only [cond_false]; omega
    · simp only [cond_true]; omega

theorem testBit_bitsR (f : ℕ → Bool) (n s : ℕ) :
    (bitsR f n).testBit s = (decide (s < n) && f s) := by
  induction n with
  | zero =>
    have : bitsR f 0 = 0 := rfl
    simp [this]
  | succ n ih =>
    have hlt := bitsR_lt f n
    have e : bitsR f (n + 1) = 2 ^ n * (bif f n then 1 else 0) + bitsR f n := by
      rw [bitsR_succ]; cases f n <;> simp [Nat.add_comm]
    rw [e, Nat.testBit_two_pow_mul_add _ hlt, ih]
    by_cases h : s < n
    · simp [h, Nat.lt_succ_of_lt h]
    · rcases Nat.eq_or_lt_of_le (not_lt.mp h) with h1 | h1
      · subst h1; cases f n <;> simp
      · have h3 : ¬ s < n + 1 := by omega
        have h4 : (bif f n then 1 else 0 : ℕ).testBit (s - n) = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ^ 1 ≤ 2 ^ (s - n) := Nat.pow_le_pow_right (by norm_num) (by omega)
          cases f n <;> simp <;> omega
        simp [h, h3, h4]

theorem slotsR_succ (W : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    slotsR W f (n + 1) = slotsR W f n + f n * 2 ^ (W * n) := rfl

theorem slotsR_lt {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) :
    slotsR W f n < 2 ^ (W * n) := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f n + 1 ≤ 2 ^ W := hf n (by omega)
    have h3 : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slotsR_succ, h3]
    calc slotsR W f n + f n * 2 ^ (W * n) < 2 ^ (W * n) + f n * 2 ^ (W * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (W * n) := by ring
      _ ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ h2

theorem testBit_slotsR {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) (i r : ℕ)
    (hi : i < n) (hr : r < W) : (slotsR W f n).testBit (W * i + r) = (f i).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := slotsR_lt (fun a (ha : a < n) => hf a (by omega))
    rw [slotsR_succ, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge i n with h | h
    · have h4 : W * (i + 1) ≤ W * n := Nat.mul_le_mul_left W h
      have : W * i + r < W * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a ha => hf a (by omega)) h]
    · have hn : i = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem testBit_slotsR_ge {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) (j : ℕ)
    (hj : W * n ≤ j) : (slotsR W f n).testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (slotsR_lt hf) (Nat.pow_le_pow_right (by norm_num) hj))

theorem slotsR_const_mul (W c n : ℕ) :
    slotsR W (fun _ => c) n = c * slotsR W (fun _ => 1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slotsR_succ, slotsR_succ, ih]; ring

theorem slotsR_add (W : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    slotsR W f n + slotsR W g n = slotsR W (fun a => f a + g a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slotsR_succ, slotsR_succ, slotsR_succ, ← ih]; ring

theorem rep_eq (W n : ℕ) (hW : 0 < W) : rep W n = slotsR W (fun _ => 1) n := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have key : slotsR W (fun _ => 1) n * (2 ^ W - 1) = 2 ^ (W * n) - 1 := by
    induction n with
    | zero =>
      show 0 * (2 ^ W - 1) = 2 ^ (W * 0) - 1
      simp
    | succ n ih =>
      have h1 : 1 ≤ 2 ^ (W * n) := Nat.one_le_two_pow
      have h3 : 2 ^ (W * (n + 1)) = 2 ^ (W * n) * 2 ^ W := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have h4 : 2 ^ (W * n) * (2 ^ W - 1) = 2 ^ (W * n) * 2 ^ W - 2 ^ (W * n) := by
        rw [Nat.mul_sub, Nat.mul_one]
      have h5 : 2 ^ (W * n) ≤ 2 ^ (W * n) * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
      rw [slotsR_succ, Nat.add_mul, ih, Nat.one_mul, h4, h3]
      omega
  show (2 ^ (W * n) - 1) / (2 ^ W - 1) = _
  rw [← key]
  exact Nat.mul_div_cancel _ (by omega)

theorem mul_rep (W n c : ℕ) (hW : 0 < W) : c * rep W n = slotsR W (fun _ => c) n := by
  rw [rep_eq W n hW, slotsR_const_mul W c n]

theorem testBit_mul_rep {W n c : ℕ} (hW : 0 < W) (hc : c < 2 ^ W) (i r : ℕ) (hi : i < n)
    (hr : r < W) : (c * rep W n).testBit (W * i + r) = c.testBit r := by
  rw [mul_rep _ _ _ hW]
  exact testBit_slotsR (fun _ _ => hc) i r hi hr

theorem mul_rep_lt {W n c : ℕ} (hW : 0 < W) (hc : c < 2 ^ W) : c * rep W n < 2 ^ (W * n) := by
  rw [mul_rep _ _ _ hW]
  exact slotsR_lt (fun _ _ => hc)

theorem block_decomp (W n X : ℕ) (hW : 0 < W) (hX : X < 2 ^ (W * n)) :
    X = slotsR W (fun b => (X >>> (W * b)) % 2 ^ W) n := by
  have hf : ∀ i < n, (fun b => (X >>> (W * b)) % 2 ^ W) i < 2 ^ W :=
    fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos W)
  apply Nat.eq_of_testBit_eq
  intro j
  rcases Nat.lt_or_ge j (W * n) with h | h
  · have hb : j / W < n := (Nat.div_lt_iff_lt_mul hW).mpr (by rwa [Nat.mul_comm] at h)
    have h1 := testBit_slotsR hf (j / W) (j % W) hb (Nat.mod_lt _ hW)
    rw [Nat.div_add_mod] at h1
    rw [h1, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.div_add_mod]
    simp [Nat.mod_lt _ hW]
  · rw [testBit_slotsR_ge hf j h]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) h))

/-- Zero detection: if adding `2^D - 1` to every block sets the guard bit of block `b`, that block
is not zero. -/
theorem nz_block {D n X : ℕ} (hX : X < 2 ^ ((D + 1) * n))
    (hg : ∀ b < n, X.testBit ((D + 1) * b + D) = false) {b : ℕ} (hb : b < n)
    (h : (X + rep (D + 1) n * (2 ^ D - 1)).testBit ((D + 1) * b + D) = true) :
    ∃ r < D, X.testBit ((D + 1) * b + r) = true := by
  have hW : 0 < D + 1 := Nat.succ_pos D
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun b => (X >>> ((D + 1) * b)) % 2 ^ (D + 1) := ⟨_, rfl⟩
  have hfb : ∀ a r, r < D + 1 → (f a).testBit r = X.testBit ((D + 1) * a + r) := by
    intro a r hr
    rw [hf]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hr, decide_true, Bool.true_and]
  have hflt : ∀ a < n, f a < 2 ^ D := by
    intro a ha
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with h1 | h1
    · rw [← h1, hfb a D (by omega)]; exact hg a ha
    · apply Nat.testBit_lt_two_pow
      have h2 : f a < 2 ^ (D + 1) := by rw [hf]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h1)
  have hXeq : X = slotsR (D + 1) f n := by rw [hf]; exact block_decomp _ _ _ hW hX
  have hpos : 0 < 2 ^ D := Nat.two_pow_pos D
  have hsum : X + rep (D + 1) n * (2 ^ D - 1) = slotsR (D + 1) (fun a => f a + (2 ^ D - 1)) n := by
    rw [Nat.mul_comm, mul_rep _ _ _ hW, ← slotsR_add, ← hXeq]
  have hbd : ∀ a < n, (fun a => f a + (2 ^ D - 1)) a < 2 ^ (D + 1) := by
    intro a ha
    have := hflt a ha
    rw [pow_succ]
    show f a + (2 ^ D - 1) < 2 ^ D * 2
    omega
  rw [hsum, testBit_slotsR hbd b D hb (by omega)] at h
  have hne : f b ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_add, Nat.testBit_lt_two_pow (by omega : 2 ^ D - 1 < 2 ^ D)] at h
    cases h
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero hne
  have hrD : r < D := by
    by_contra hc
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hflt b hb)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))
    rw [this] at hr
    cases hr
  exact ⟨r, hrD, by rw [← hfb b r (by omega)]; exact hr⟩

theorem testBit_guard {D n b : ℕ} (hb : b < n) :
    (rep (D + 1) n * 2 ^ D).testBit ((D + 1) * b + D) = true := by
  rw [Nat.mul_comm, testBit_mul_rep (Nat.succ_pos D) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    b D hb (by omega), Nat.testBit_two_pow_self]

/-- The lowest set bit, by a gcd with a power of two. -/
theorem lowbit {Z N : ℕ} (hZ : Z ≠ 0) (hlt : Z < 2 ^ N) :
    ∃ r < N, Nat.gcd Z (2 ^ N) = 2 ^ r ∧ Z.testBit r = true := by
  obtain ⟨r, hr, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right Z (2 ^ N))
  have hdz : 2 ^ r ∣ Z := hg ▸ Nat.gcd_dvd_left Z (2 ^ N)
  have hrN : r < N := by
    rcases Nat.lt_or_ge r N with h | h
    · exact h
    · have : r = N := le_antisymm hr h
      subst this
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hZ) hdz) (not_le.mpr hlt)
  refine ⟨r, hrN, hg, ?_⟩
  obtain ⟨q, hq⟩ := hdz
  have hq2 : q % 2 = 1 := by
    by_contra hc
    have hq0 : q % 2 = 0 := by omega
    obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hq0
    have h1 : 2 ^ (r + 1) ∣ Z := ⟨q', by rw [hq, hq', pow_succ]; ring⟩
    have h2 : 2 ^ (r + 1) ∣ 2 ^ N := Nat.pow_dvd_pow 2 (by omega)
    have h3 : 2 ^ (r + 1) ∣ 2 ^ r := hg ▸ Nat.dvd_gcd h1 h2
    have h4 := Nat.le_of_dvd (Nat.two_pow_pos r) h3
    rw [pow_succ] at h4
    have : 0 < 2 ^ r := Nat.two_pow_pos r
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
  simp [hq2]

theorem allLow_zero (BIG : ℕ) (f : ℕ → Bool) (Z : ℕ) : allLow BIG f 0 Z = Nat.beq Z 0 := rfl

theorem allLow_succ (BIG : ℕ) (f : ℕ → Bool) (fuel Z : ℕ) :
    allLow BIG f (fuel + 1) Z = (bif Nat.beq Z 0 then true else
      Nat.rec (motive := fun _ => Bool) false
        (fun m _ => bif f (Nat.succ m) then allLow BIG f fuel (Nat.xor Z (Nat.succ m)) else false)
        (Nat.gcd Z BIG)) := rfl

theorem beq_zero_false {Z : ℕ} (hZ : Z ≠ 0) : Nat.beq Z 0 = false := by
  cases h : Nat.beq Z 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) hZ

theorem allLow_spec {N : ℕ} {f : ℕ → Bool} : ∀ (fuel Z : ℕ), allLow (2 ^ N) f fuel Z = true →
    Z < 2 ^ N → ∀ i, Z.testBit i = true → f (2 ^ i) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro Z h _ i hi
    rw [allLow_zero] at h
    have : Z = 0 := Nat.eq_of_beq_eq_true h
    subst this
    simp at hi
  | succ fuel ih =>
    intro Z h hlt i hi
    rw [allLow_succ] at h
    have hZ : Z ≠ 0 := by
      rintro rfl
      simp at hi
    rw [beq_zero_false hZ, cond_false] at h
    obtain ⟨r, hrN, hg, hbit⟩ := lowbit hZ hlt
    rw [hg] at h
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ r = m + 1 := ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩
    rw [hm] at h
    change (bif f (m + 1) then allLow (2 ^ N) f fuel (Nat.xor Z (m + 1)) else false) = true at h
    rw [← hm] at h
    cases hf : f (2 ^ r) with
    | false => rw [hf] at h; cases h
    | true =>
      rw [hf, cond_true] at h
      by_cases hir : i = r
      · subst hir; exact hf
      · apply ih _ h (Nat.xor_lt_two_pow hlt (Nat.pow_lt_pow_right (by norm_num) hrN)) i
        show (Z ^^^ 2 ^ r).testBit i = true
        rw [Nat.testBit_xor, hi, Nat.testBit_two_pow]
        simp [Ne.symm hir]

/-- The exponent of a power of `2^W`, by a reduction modulo `(2^W - 1)^2`. -/
theorem idx_pow (W k : ℕ) (hW : 2 ≤ W) (hk : k + 1 < 2 ^ W) : idx W ((2 ^ W) ^ k) = k := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ W = c + 1 := ⟨2 ^ W - 1, by have := Nat.two_pow_pos W; omega⟩
  have key : ∀ k, ∃ q, (c + 1) ^ k = q * (c * c) + (1 + k * c) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨q * (c + 1) + k, by rw [pow_succ, hq]; ring⟩
  obtain ⟨q, hq⟩ := key k
  have hkc : k < c := by omega
  have hc2 : 2 ≤ c := by
    have : 2 ^ 2 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    omega
  have hlt : 1 + k * c < c * c := by
    have h1 : (k + 1) * c ≤ c * c := Nat.mul_le_mul_right c hkc
    have h2 : (k + 1) * c = k * c + c := by ring
    omega
  have hcpos : 0 < c := by omega
  show ((2 ^ W) ^ k % ((2 ^ W - 1) * (2 ^ W - 1)) - 1) / (2 ^ W - 1) = k
  rw [hc, Nat.add_sub_cancel, hq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hcpos]

theorem scan_succ (W n m C : ℕ) :
    scan W (n + 1) (m + 1) C = (bif Nat.beq (C % 2) 1 then
      (m + 1) :: scan W n (m + 2) (C >>> W) else scan W n (m + 2) (C >>> W)) := rfl

theorem mem_scan (W : ℕ) : ∀ n y C, 1 ≤ y → ∀ i < n, C.testBit (W * i) = true →
    y + i ∈ scan W n y C := by
  intro n
  induction n with
  | zero => intro y C _ i hi; omega
  | succ n ih =>
    intro y C hy i hi hbit
    obtain ⟨m, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
    rw [scan_succ]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have h1 : C % 2 = 1 := by
        rw [Nat.mul_zero, Nat.testBit_zero] at hbit
        simpa using hbit
      have h2 : Nat.beq (C % 2) 1 = true := by rw [h1]; rfl
      rw [h2]
      simp
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h2 : (C >>> W).testBit (W * i') = true := by
        rw [Nat.testBit_shiftRight, ← hbit]
        congr 1
        ring
      have h3 := ih (m + 2) (C >>> W) (by omega) i' (by omega) h2
      have e : m + 1 + (i' + 1) = m + 2 + i' := by omega
      rw [e]
      cases Nat.beq (C % 2) 1
      · exact h3
      · exact List.mem_cons_of_mem _ h3

theorem slotsL_cons (S v : ℕ) (vs : List ℕ) : slotsL S (v :: vs) = v + 2 ^ S * slotsL S vs := rfl

theorem testBit_slotsL (S : ℕ) : ∀ (l : List ℕ), (∀ v ∈ l, v < 2 ^ S) → ∀ j r, j < l.length →
    r < S → (slotsL S l).testBit (S * j + r) = (l.getD j 0).testBit r := by
  intro l
  induction l with
  | nil => intro _ j r hj; simp at hj
  | cons v vs ih =>
    intro h j r hj hr
    have h2 : v < 2 ^ S := h v (List.mem_cons_self ..)
    rw [slotsL_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ h2]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [Nat.mul_zero, Nat.zero_add, if_pos hr]
      rfl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e : S * (j' + 1) + r - S = S * j' + r := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hge : ¬ S * (j' + 1) + r < S := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [if_neg hge, e, ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) j' r
        (by simpa using hj) hr]
      rfl

theorem and_pow_eq_zero_iff (F x : ℕ) : F &&& 2 ^ x = 0 ↔ F.testBit x = false := by
  constructor
  · intro h
    have := congrArg (fun z => z.testBit x) h
    simpa using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : x = j
    · subst hj; simp [h]
    · simp [hj]

theorem iter_cons (sub : ℕ → ℕ → Bool) (x : ℕ) (xs : List ℕ) (F : ℕ) :
    iter sub (x :: xs) F = (bif Nat.beq (Nat.land F (Nat.pow 2 x)) 0 then
      (bif sub x F then iter sub xs (Nat.lor F (Nat.pow 2 x)) else false) else iter sub xs F) := rfl

/-- `iter` reaches the first entry of `l` with the property `P`, with a set `F'` that still avoids
`P`. -/
theorem iter_sound {sub : ℕ → ℕ → Bool} {P : ℕ → Prop} : ∀ (l : List ℕ) (F : ℕ),
    iter sub l F = true → (∃ x ∈ l, P x) → (∀ x, P x → F.testBit x = false) →
    ∃ x F', P x ∧ sub x F' = true ∧ ∀ z, P z → F'.testBit z = false := by
  intro l
  induction l with
  | nil =>
    intro F _ hex
    obtain ⟨x, hx, _⟩ := hex
    simp at hx
  | cons x xs ih =>
    intro F h hex hF
    rw [iter_cons] at h
    by_cases hx : F.testBit x = true
    · have hb : Nat.beq (Nat.land F (Nat.pow 2 x)) 0 = false := by
        apply beq_zero_false
        intro h0
        have := (and_pow_eq_zero_iff F x).1 h0
        rw [this] at hx
        cases hx
      rw [hb, cond_false] at h
      have hnP : ¬ P x := fun hp => by rw [hF x hp] at hx; cases hx
      obtain ⟨z, hz, hPz⟩ := hex
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact absurd hPz hnP
      · exact ih F h ⟨z, hz', hPz⟩ hF
    · have hx' : F.testBit x = false := by simpa using hx
      have hb : Nat.beq (Nat.land F (Nat.pow 2 x)) 0 = true := by
        have h0 : F &&& 2 ^ x = 0 := (and_pow_eq_zero_iff F x).2 hx'
        show Nat.beq (F &&& 2 ^ x) 0 = true
        rw [h0]
        rfl
      rw [hb, cond_true] at h
      cases hs : sub x F with
      | false => rw [hs] at h; cases h
      | true =>
        rw [hs, cond_true] at h
        by_cases hP : P x
        · exact ⟨x, F, hP, hs, hF⟩
        · obtain ⟨z, hz, hPz⟩ := hex
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact absurd hPz hP
          · refine ih _ h ⟨z, hz', hPz⟩ (fun w hw => ?_)
            show (F ||| 2 ^ x).testBit w = false
            rw [Nat.testBit_or, hF w hw, Nat.testBit_two_pow]
            have : x ≠ w := fun e => hP (e ▸ hw)
            simp [this]

/- ## Soundness of the search -/

/-- The runner with speed `y` is lonely at the time `s / (8p)`. -/
def In (p s y : ℕ) : Prop := p ≤ s * y % (8 * p) ∧ s * y % (8 * p) ≤ 7 * p

/-- Two odd lifts and a lift divisible by 8. -/
def Cond (ys : List ℕ) : Prop := 2 ≤ (ys.map (· % 2)).sum ∧ ∃ y ∈ ys, y % 8 = 0

def Goal (p : ℕ) (ys : List ℕ) : Prop := Cond ys → ∃ s, ∀ y ∈ ys, In p s y

theorem Goal_perm {p : ℕ} {l l' : List ℕ} (h : l.Perm l') (hg : Goal p l) : Goal p l' := by
  intro hc
  have hc' : Cond l := by
    refine ⟨?_, ?_⟩
    · rw [(h.map (· % 2)).sum_eq]; exact hc.1
    · obtain ⟨y, hy, h8⟩ := hc.2; exact ⟨y, h.mem_iff.mpr hy, h8⟩
  obtain ⟨s, hs⟩ := hg hc'
  exact ⟨s, fun y hy => hs y (h.mem_iff.mpr hy)⟩

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 8 * (s * a % p) ∧ 8 * (s * a % p) ≤ 7 * p := by
  show (Nat.ble p (8 * (s * a % p)) && Nat.ble (8 * (s * a % p)) (7 * p)) = true ↔ _
  simp [Nat.ble_eq]

theorem good_In {p a s y : ℕ} (h : good p a s = true) (hy : y % p = a) : In p (8 * s) y := by
  obtain ⟨h1, h2⟩ := good_iff.mp h
  have e1 : 8 * s * y % (8 * p) = 8 * (s * y % p) := by rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have e2 : s * y % p = s * a % p := by rw [← hy, Nat.mul_mod_mod]
  unfold In
  rw [e1, e2]
  exact ⟨h1, h2⟩

theorem dd_def (p : ℕ) : dd p = p / 2 - (p - 1) / 8 := rfl

theorem R_def (p a : ℕ) : R p a = bitsR (good p a) (p / 2 + 1) >>> ((p - 1) / 8 + 1) := rfl

theorem testBit_R (p a r : ℕ) : (R p a).testBit r =
    (decide ((p - 1) / 8 + 1 + r < p / 2 + 1) && good p a ((p - 1) / 8 + 1 + r)) := by
  rw [R_def, Nat.testBit_shiftRight, testBit_bitsR]

theorem R_lt (p a : ℕ) : R p a < 2 ^ dd p := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_R]
  have : ¬ ((p - 1) / 8 + 1 + i < p / 2 + 1) := by rw [dd_def] at hi; omega
  simp [this]

theorem R_lt' (p a : ℕ) : R p a < 2 ^ (dd p + 1) :=
  lt_trans (R_lt p a) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

theorem good_of_R {p a r : ℕ} (h : (R p a).testBit r = true) :
    good p a ((p - 1) / 8 + 1 + r) = true := by
  rw [testBit_R, Bool.and_eq_true] at h
  exact h.2

theorem RALL_def (p : ℕ) : RALL p = slotsR (dd p + 1) (fun i => R p (i + 1)) (p / 2) := rfl

theorem testBit_RALL (p i r : ℕ) (hi : i < p / 2) (hr : r < dd p + 1) :
    (RALL p).testBit ((dd p + 1) * i + r) = (R p (i + 1)).testBit r := by
  rw [RALL_def]
  exact testBit_slotsR (fun a _ => R_lt' p (a + 1)) i r hi hr

theorem RALL_lt (p : ℕ) : RALL p < 2 ^ ((dd p + 1) * (p / 2)) := by
  rw [RALL_def]
  exact slotsR_lt (fun a _ => R_lt' p (a + 1))

theorem REPH_def (p : ℕ) : REPH p = rep (dd p + 1) (p / 2) := rfl

theorem cl_def (p v : ℕ) :
    cl p v = scan (dd p + 1) (p / 2) 1 (REPH p ^^^ ((RALL p / v) &&& REPH p)) := rfl

theorem mem_cl {p r x : ℕ} (hr : r < dd p) (hx1 : 1 ≤ x) (hxh : x ≤ p / 2)
    (hbad : (R p x).testBit r = false) : x ∈ cl p (2 ^ r) := by
  rw [cl_def]
  have hrep : (REPH p).testBit ((dd p + 1) * (x - 1)) = true := by
    have h1 := testBit_mul_rep (W := dd p + 1) (n := p / 2) (c := 1) (Nat.succ_pos _)
      (Nat.one_lt_two_pow (by omega)) (x - 1) 0 (by omega) (Nat.succ_pos _)
    rw [Nat.one_mul] at h1
    rw [REPH_def]
    exact h1
  have hrall : (RALL p / 2 ^ r).testBit ((dd p + 1) * (x - 1)) = false := by
    rw [Nat.testBit_div_two_pow, testBit_RALL p (x - 1) r (by omega) (by omega),
      show x - 1 + 1 = x by omega]
    exact hbad
  have h := mem_scan (dd p + 1) (p / 2) 1 (REPH p ^^^ ((RALL p / 2 ^ r) &&& REPH p)) le_rfl (x - 1)
    (by omega) (by rw [Nat.testBit_xor, Nat.testBit_and, hrep, hrall]; rfl)
  rwa [show 1 + (x - 1) = x by omega] at h

/-- A set guard bit after the addition gives a common bit of `U` and of block `b` of `P`. -/
theorem block_nz {D n U P : ℕ} (hU : U < 2 ^ D) {b : ℕ} (hb : b < n)
    (h : (((U * rep (D + 1) n) &&& P) + rep (D + 1) n * (2 ^ D - 1)).testBit ((D + 1) * b + D) = true) :
    ∃ r < D, U.testBit r = true ∧ P.testBit ((D + 1) * b + r) = true := by
  have hU' : U < 2 ^ (D + 1) :=
    lt_trans hU (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  have hX : (U * rep (D + 1) n) &&& P < 2 ^ ((D + 1) * n) :=
    lt_of_le_of_lt Nat.and_le_left (mul_rep_lt (Nat.succ_pos D) hU')
  have hg : ∀ b' < n, ((U * rep (D + 1) n) &&& P).testBit ((D + 1) * b' + D) = false := by
    intro b' hb'
    rw [Nat.testBit_and, testBit_mul_rep (Nat.succ_pos D) hU' b' D hb' (Nat.lt_succ_self D),
      Nat.testBit_lt_two_pow hU]
    rfl
  obtain ⟨r, hr, hbit⟩ := nz_block hX hg hb h
  rw [Nat.testBit_and, testBit_mul_rep (Nat.succ_pos D) hU' b r hb (by omega),
    Bool.and_eq_true] at hbit
  exact ⟨r, hr, hbit.1, hbit.2⟩

theorem PT_def (p v : ℕ) :
    PT p v = slotsL ((dd p + 1) * (p / 2)) ((cl p v).map (rowvec p)) := rfl
theorem rowvec_def (p x : ℕ) : rowvec p x = (R p x * REPH p) &&& RALL p := rfl
theorem REPv_def (p v : ℕ) : REPv p v = rep (dd p + 1) ((cl p v).length * (p / 2)) := rfl
theorem ONESv_def (p v : ℕ) : ONESv p v = REPv p v * (2 ^ dd p - 1) := rfl
theorem GUARDv_def (p v : ℕ) : GUARDv p v = REPv p v * 2 ^ dd p := rfl
theorem ONESH_def (p : ℕ) : ONESH p = REPH p * (2 ^ dd p - 1) := rfl
theorem GUARDH_def (p : ℕ) : GUARDH p = REPH p * 2 ^ dd p := rfl

theorem testBit_rowvec (p x i r : ℕ) (hi : i < p / 2) (hr : r < dd p + 1) :
    (rowvec p x).testBit ((dd p + 1) * i + r) = ((R p x).testBit r && (R p (i + 1)).testBit r) := by
  rw [rowvec_def, Nat.testBit_and, REPH_def,
    testBit_mul_rep (Nat.succ_pos _) (R_lt' p x) i r hi hr, testBit_RALL p i r hi hr]

theorem rowvec_lt (p x : ℕ) : rowvec p x < 2 ^ ((dd p + 1) * (p / 2)) :=
  lt_of_le_of_lt Nat.and_le_right (RALL_lt p)

/-- The pair test: if no block is zero, every pair `(x, i + 1)` with `x` in the list shares a time
with `U`. -/
theorem fast_sound {p v U : ℕ} (hU : U < 2 ^ dd p)
    (h : Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p v)) (PT p v)) (ONESv p v))
      (GUARDv p v)) (GUARDv p v) = true) :
    ∀ x ∈ cl p v, ∀ i < p / 2, ∃ r < dd p, U.testBit r = true ∧ (R p x).testBit r = true ∧
      (R p (i + 1)).testBit r = true := by
  intro x hx i hi
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
  have heq : (((U * REPv p v) &&& PT p v) + ONESv p v) &&& GUARDv p v = GUARDv p v :=
    Nat.eq_of_beq_eq_true h
  have hb : j * (p / 2) + i < (cl p v).length * (p / 2) := by
    have h1 : (j + 1) * (p / 2) ≤ (cl p v).length * (p / 2) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hbit := congrArg (fun z => z.testBit ((dd p + 1) * (j * (p / 2) + i) + dd p)) heq
  simp only [Nat.testBit_and] at hbit
  have hG : (GUARDv p v).testBit ((dd p + 1) * (j * (p / 2) + i) + dd p) = true := by
    rw [GUARDv_def, REPv_def]
    exact testBit_guard hb
  rw [hG, Bool.and_true, ONESv_def, REPv_def] at hbit
  obtain ⟨r, hr, hUr, hPr⟩ := block_nz hU hb hbit
  refine ⟨r, hr, hUr, ?_⟩
  have e : (dd p + 1) * (j * (p / 2) + i) + r =
      (dd p + 1) * (p / 2) * j + ((dd p + 1) * i + r) := by ring
  have hlt : (dd p + 1) * i + r < (dd p + 1) * (p / 2) := by
    have h1 : (dd p + 1) * (i + 1) ≤ (dd p + 1) * (p / 2) := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  have hjm : j < ((cl p v).map (rowvec p)).length := by simpa using hj
  rw [e, PT_def, testBit_slotsL _ _ (by
      intro w hw
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
      exact rowvec_lt p z) j _ hjm hlt,
    List.getD_eq_getElem _ _ hjm, List.getElem_map, hjx, testBit_rowvec p x i r hi (by omega),
    Bool.and_eq_true] at hPr
  exact hPr

theorem rowchk_def (p g : ℕ) (ch : List ℕ) (U x F : ℕ) : rowchk p g ch U x F =
    (bif Nat.beq (((((U &&& R p x) * REPH p) &&& RALL p) + ONESH p) &&& GUARDH p) (GUARDH p) then true
     else allLow (2 ^ ((dd p + 1) * (p / 2)))
       (fun vz => Nat.rec (motive := fun _ => Bool) false
          (fun m _ => bif Nat.beq (Nat.land F (Nat.pow 2 (Nat.succ m))) 0 then
            liftCheck p g (Nat.succ m :: x :: ch) else true)
          (Nat.succ (idx (dd p + 1) (vz / 2 ^ dd p))))
       (p / 2 + 1)
       ((((((U &&& R p x) * REPH p) &&& RALL p) + ONESH p) &&& GUARDH p) ^^^ GUARDH p)) := rfl

theorem pow_bound (p i : ℕ) (hi : i < p / 2) : i + 1 < 2 ^ (dd p + 1) := by
  have h1 : dd p < 2 ^ dd p := Nat.lt_two_pow_self
  have h2 : 2 ^ (dd p + 1) = 2 * 2 ^ dd p := by rw [pow_succ]; ring
  rw [dd_def] at h1 h2 ⊢
  omega

/-- A row of the pair test: every `i + 1` shares a time with `x` and `U`, or lies in `F`, or passes the
lift check together with `x` and the chosen residues. -/
theorem rowchk_sound {p g : ℕ} {ch : List ℕ} {U x F : ℕ} (hp : 8 ≤ p) (hU : U < 2 ^ dd p)
    (h : rowchk p g ch U x F = true) :
    ∀ i < p / 2, (∃ r < dd p, U.testBit r = true ∧ (R p x).testBit r = true ∧
      (R p (i + 1)).testBit r = true) ∨ F.testBit (i + 1) = true ∨
      liftCheck p g ((i + 1) :: x :: ch) = true := by
  intro i hi
  rw [rowchk_def] at h
  have hU' : U &&& R p x < 2 ^ dd p := lt_of_le_of_lt Nat.and_le_left hU
  obtain ⟨X, hXdef⟩ : ∃ X, X = (((U &&& R p x) * REPH p) &&& RALL p) + ONESH p := ⟨_, rfl⟩
  rw [← hXdef] at h
  by_cases hbit : X.testBit ((dd p + 1) * i + dd p) = true
  · left
    rw [hXdef, ONESH_def, REPH_def] at hbit
    obtain ⟨r, hr, hUr, hPr⟩ := block_nz hU' hi hbit
    rw [testBit_RALL p i r hi (by omega)] at hPr
    rw [Nat.testBit_and, Bool.and_eq_true] at hUr
    exact ⟨r, hr, hUr.1, hUr.2, hPr⟩
  · right
    have hbit' : X.testBit ((dd p + 1) * i + dd p) = false := by simpa using hbit
    have hG : (GUARDH p).testBit ((dd p + 1) * i + dd p) = true := by
      rw [GUARDH_def, REPH_def]
      exact testBit_guard hi
    have hne : Nat.beq (X &&& GUARDH p) (GUARDH p) = false := by
      cases hc : Nat.beq (X &&& GUARDH p) (GUARDH p) with
      | false => rfl
      | true =>
        have h1 := congrArg (fun z => z.testBit ((dd p + 1) * i + dd p)) (Nat.eq_of_beq_eq_true hc)
        simp only [Nat.testBit_and, hbit', hG] at h1
        cases h1
    rw [hne, cond_false] at h
    have hGlt : GUARDH p < 2 ^ ((dd p + 1) * (p / 2)) := by
      rw [GUARDH_def, REPH_def, Nat.mul_comm]
      exact mul_rep_lt (Nat.succ_pos _) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    have hZlt : (X &&& GUARDH p) ^^^ GUARDH p < 2 ^ ((dd p + 1) * (p / 2)) :=
      Nat.xor_lt_two_pow (lt_of_le_of_lt Nat.and_le_right hGlt) hGlt
    have hZbit : ((X &&& GUARDH p) ^^^ GUARDH p).testBit ((dd p + 1) * i + dd p) = true := by
      rw [Nat.testBit_xor, Nat.testBit_and, hbit', hG]
      rfl
    have hf := allLow_spec _ _ h hZlt _ hZbit
    have e1 : 2 ^ ((dd p + 1) * i + dd p) / 2 ^ dd p = (2 ^ (dd p + 1)) ^ i := by
      rw [Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.pow_mul]
    have hW2 : 2 ≤ dd p + 1 := by rw [dd_def]; omega
    simp only [e1, idx_pow _ _ hW2 (pow_bound p i hi)] at hf
    change (bif Nat.beq (Nat.land F (Nat.pow 2 (i + 1))) 0 then
      liftCheck p g ((i + 1) :: x :: ch) else true) = true at hf
    by_cases hF : F.testBit (i + 1) = true
    · left; exact hF
    · right
      have h0 : F &&& 2 ^ (i + 1) = 0 := (and_pow_eq_zero_iff F (i + 1)).2 (by simpa using hF)
      have hb : Nat.beq (Nat.land F (Nat.pow 2 (i + 1))) 0 = true := by
        show Nat.beq (F &&& 2 ^ (i + 1)) 0 = true
        rw [h0]
        rfl
      rw [hb, cond_true] at hf
      exact hf

/-- The lift check is sound for the generator `g`. -/
def LiftOK (p g : ℕ) : Prop :=
  ∀ ts : List ℕ, liftCheck p g ts = true → ∀ ys : List ℕ, ys.map (· % p) = ts → ys.length = 7 →
    Goal p ys

/-- `sub` settles every tuple made of the chosen lifts `yc` and `k` more lifts outside `F`. -/
def Sound (p k : ℕ) (sub : List ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ (ch : List ℕ) (U F : ℕ), sub ch U F = true → ∀ yc yr : List ℕ, yc.map (· % p) = ch →
    yr.length = k → yc.length + k = 7 →
    (∀ y ∈ yr, 1 ≤ y % p ∧ y % p ≤ p / 2 ∧ F.testBit (y % p) = false) → U < 2 ^ dd p →
    (∀ r, U.testBit r = true → ∀ y ∈ yc, good p (y % p) ((p - 1) / 8 + 1 + r) = true) →
    Goal p (yc ++ yr)

theorem witness {p r : ℕ} {l : List ℕ}
    (h : ∀ y ∈ l, good p (y % p) ((p - 1) / 8 + 1 + r) = true) : Goal p l :=
  fun _ => ⟨8 * ((p - 1) / 8 + 1 + r), fun y hy => good_In (h y hy) rfl⟩

theorem lowbit_rec {D U : ℕ} {F : ℕ → Bool} (hU : U < 2 ^ D)
    (h : (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => F (Nat.succ m)) (Nat.gcd U (2 ^ D))) = true) :
    ∃ r < D, U.testBit r = true ∧ F (2 ^ r) = true := by
  have hU0 : U ≠ 0 := by
    rintro rfl
    cases h
  rw [beq_zero_false hU0, cond_false] at h
  obtain ⟨r, hr, hg, hbit⟩ := lowbit hU0 hU
  rw [hg] at h
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ r = m + 1 := ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩
  rw [hm] at h
  exact ⟨r, hr, hbit, by rw [hm]; exact h⟩

theorem node4_def (p g : ℕ) (ch : List ℕ) (U F : ℕ) : node4 p g ch U F =
    (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => (fun v => bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p v)) (PT p v))
          (ONESv p v)) (GUARDv p v)) (GUARDv p v) then true
        else iter (rowchk p g ch U) (cl p v) F) (Nat.succ m)) (Nat.gcd U (2 ^ dd p))) := rfl

theorem node4_sound {p g : ℕ} (hp : 8 ≤ p) (hL : LiftOK p g) : Sound p 2 (node4 p g) := by
  intro ch U F h yc yr hch hlen htot hyr hU hgood
  rw [node4_def] at h
  obtain ⟨r, hr, hUr, h⟩ := lowbit_rec (F := fun v => bif Nat.beq (Nat.land (Nat.add (Nat.land
    (Nat.mul U (REPv p v)) (PT p v)) (ONESv p v)) (GUARDv p v)) (GUARDv p v) then true
    else iter (rowchk p g ch U) (cl p v) F) hU h
  obtain ⟨y1, y2, rfl⟩ := List.length_eq_two.mp hlen
  have hy1 := hyr y1 (by simp)
  have hy2 := hyr y2 (by simp)
  -- a time that is good for the chosen lifts and for both remaining ones
  have fin : ∀ ya yb r', U.testBit r' = true → (R p (ya % p)).testBit r' = true →
      (R p (yb % p)).testBit r' = true → Goal p (yc ++ [ya, yb]) := by
    intro ya yb r' h0 h1 h2
    apply witness (r := r')
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hgood r' h0 y hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact good_of_R h1
      · exact good_of_R h2
  -- a row of the pair test, for the lift `yx` of the row and the other lift `yo`
  have row : ∀ yx yo F', 1 ≤ yo % p → yo % p ≤ p / 2 → rowchk p g ch U (yx % p) F' = true →
      F'.testBit (yo % p) = false → Goal p (yc ++ [yx, yo]) := by
    intro yx yo F' ho1 ho2 hrow hFo
    have e : yo % p - 1 + 1 = yo % p := by omega
    rcases rowchk_sound hp hU hrow (yo % p - 1) (by omega) with ⟨r', _, h0, h1, h2⟩ | hF | hlift
    · rw [e] at h2
      exact fin yx yo r' h0 h1 h2
    · rw [e, hFo] at hF
      cases hF
    · rw [e] at hlift
      have hG := hL _ hlift (yo :: yx :: yc) (by simp [hch]) (by simp; omega)
      exact Goal_perm ((List.Perm.swap yx yo yc).trans
        (List.perm_append_comm (l₁ := [yx, yo]) (l₂ := yc))) hG
  -- the case of a lift `ya` that is bad at the time `r`
  have key : ∀ ya yb, 1 ≤ ya % p → ya % p ≤ p / 2 → 1 ≤ yb % p → yb % p ≤ p / 2 →
      F.testBit (ya % p) = false → F.testBit (yb % p) = false →
      (R p (ya % p)).testBit r = false → Goal p (yc ++ [ya, yb]) := by
    intro ya yb ha1 ha2 hb1 hb2 hFa hFb hbad
    have hmem : ya % p ∈ cl p (2 ^ r) := mem_cl hr ha1 ha2 hbad
    cases hfast : Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p (2 ^ r))) (PT p (2 ^ r)))
        (ONESv p (2 ^ r))) (GUARDv p (2 ^ r))) (GUARDv p (2 ^ r)) with
    | true =>
      obtain ⟨r', _, h0, h1, h2⟩ := fast_sound hU hfast (ya % p) hmem (yb % p - 1) (by omega)
      rw [show yb % p - 1 + 1 = yb % p by omega] at h2
      exact fin ya yb r' h0 h1 h2
    | false =>
      simp only [hfast, cond_false] at h
      obtain ⟨x, F', hP, hrow, hF'⟩ := iter_sound (P := fun x => x = ya % p ∨ x = yb % p) _ F h
        ⟨ya % p, hmem, Or.inl rfl⟩ (fun x hx => by rcases hx with rfl | rfl <;> assumption)
      rcases hP with rfl | rfl
      · exact row ya yb F' hb1 hb2 hrow (hF' _ (Or.inr rfl))
      · refine Goal_perm ?_ (row yb ya F' ha1 ha2 hrow (hF' _ (Or.inl rfl)))
        exact (List.Perm.swap ya yb []).append_left yc
  by_cases hb1 : (R p (y1 % p)).testBit r = true
  · by_cases hb2 : (R p (y2 % p)).testBit r = true
    · exact fin y1 y2 r hUr hb1 hb2
    · refine Goal_perm ?_ (key y2 y1 hy2.1 hy2.2.1 hy1.1 hy1.2.1 hy2.2.2 hy1.2.2 (by simpa using hb2))
      exact (List.Perm.swap y1 y2 []).append_left yc
  · exact key y1 y2 hy1.1 hy1.2.1 hy2.1 hy2.2.1 hy1.2.2 hy2.2.2 (by simpa using hb1)

theorem node_def (p : ℕ) (sub : List ℕ → ℕ → ℕ → Bool) (ch : List ℕ) (U F : ℕ) :
    node p sub ch U F = (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => (fun v => iter (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p v) F)
        (Nat.succ m)) (Nat.gcd U (2 ^ dd p))) := rfl

theorem node_sound {p k : ℕ} {sub : List ℕ → ℕ → ℕ → Bool} (hs : Sound p k sub) :
    Sound p (k + 1) (node p sub) := by
  intro ch U F h yc yr hch hlen htot hyr hU hgood
  rw [node_def] at h
  obtain ⟨r, hr, hUr, h⟩ := lowbit_rec
    (F := fun v => iter (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p v) F) hU h
  by_cases hall : ∀ y ∈ yr, (R p (y % p)).testBit r = true
  · apply witness (r := r)
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hgood r hUr y hy
    · exact good_of_R (hall y hy)
  · obtain ⟨yb, hall⟩ := not_forall.mp hall
    obtain ⟨hyb, hbad⟩ := Classical.not_imp.mp hall
    have hbad' : (R p (yb % p)).testBit r = false := by simpa using hbad
    obtain ⟨x, F', ⟨y, hy, hyx⟩, hsub, hF'⟩ := iter_sound (P := fun x => ∃ y ∈ yr, y % p = x) _ F h
      ⟨yb % p, mem_cl hr (hyr yb hyb).1 (hyr yb hyb).2.1 hbad', yb, hyb, rfl⟩
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := hx; exact (hyr y hy).2.2)
    subst hyx
    have hG := hs (y % p :: ch) (U &&& R p (y % p)) F' hsub (y :: yc) (yr.erase y)
      (by simp [hch]) (by rw [List.length_erase_of_mem hy, hlen]; rfl)
      (by simp only [List.length_cons]; omega)
      (fun y' hy' => ⟨(hyr y' (List.mem_of_mem_erase hy')).1, (hyr y' (List.mem_of_mem_erase hy')).2.1,
        hF' _ ⟨y', List.mem_of_mem_erase hy', rfl⟩⟩)
      (lt_of_le_of_lt Nat.and_le_left hU)
      (fun r' hr' y' hy' => by
        rw [Nat.testBit_and, Bool.and_eq_true] at hr'
        rcases List.mem_cons.mp hy' with rfl | hy'
        · exact good_of_R hr'.2
        · exact hgood r' hr'.1 y' hy')
    exact Goal_perm ((List.perm_middle (a := y) (l₁ := yc) (l₂ := yr.erase y)).symm.trans
      ((List.perm_cons_erase hy).symm.append_left yc)) hG

theorem rootLoop_succ (p g lo n c m F : ℕ) : rootLoop p g lo n (c + 1) (m + 1) F =
    (bif Nat.beq (R p (m + 1) % 2) 1 then rootLoop p g lo n c (m + 2) F
     else bif Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n) then
       (bif node1 p g [m + 1, 1] (R p 1 &&& R p (m + 1)) F then
         rootLoop p g lo n c (m + 2) (F ||| 2 ^ (m + 1)) else false)
     else rootLoop p g lo n c (m + 2) (F ||| 2 ^ (m + 1))) := rfl

theorem mod_two_of_testBit_zero {x : ℕ} (b : Bool) (h : x.testBit 0 = b) :
    Nat.beq (x % 2) 1 = b := by
  rw [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h0
  · have hb : b = false := by rw [← h, h0]; rfl
    rw [h0, hb]; rfl
  · have hb : b = true := by rw [← h, h0]; rfl
    rw [h0, hb]; rfl

theorem rootLoop_sound {p g lo n : ℕ} (hS : Sound p 5 (node1 p g)) (y0 : ℕ) (ys : List ℕ)
    (hy0 : y0 % p = 1) (hlen : ys.length = 6) (hys : ∀ y ∈ ys, 1 ≤ y % p ∧ y % p ≤ p / 2)
    (hR1 : (R p 1).testBit 0 = true)
    (hrange : ∀ y ∈ ys, (R p (y % p)).testBit 0 = false →
      (∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → y % p ≤ y' % p) →
      lo ≤ y % p ∧ y % p < lo + n) :
    ∀ c x F, rootLoop p g lo n c x F = true → 1 ≤ x → x + c = p / 2 + 1 →
      (∀ y ∈ ys, F.testBit (y % p) = false) →
      (∀ y ∈ ys, (R p (y % p)).testBit 0 = false → x ≤ y % p) → Goal p (y0 :: ys) := by
  intro c
  induction c with
  | zero =>
    intro x F _ hx hxc _ hmin
    apply witness (r := 0)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hy0]; exact good_of_R hR1
    · apply good_of_R
      by_contra hb
      have h1 := hmin y hy (by simpa using hb)
      have h2 := (hys y hy).2
      omega
  | succ c ih =>
    intro x F h hx hxc hF hmin
    obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
    rw [rootLoop_succ] at h
    by_cases hodd : (R p (m + 1)).testBit 0 = true
    · rw [mod_two_of_testBit_zero true hodd, cond_true] at h
      exact ih (m + 2) F h (by omega) (by omega) hF (fun y hy hbad => by
        have h1 := hmin y hy hbad
        rcases Nat.eq_or_lt_of_le h1 with h2 | h2
        · rw [← h2, hodd] at hbad; cases hbad
        · omega)
    · have hev : (R p (m + 1)).testBit 0 = false := by simpa using hodd
      rw [mod_two_of_testBit_zero false hev, cond_false] at h
      by_cases hex : ∃ y ∈ ys, y % p = m + 1
      · obtain ⟨y, hy, hyx⟩ := hex
        have hbady : (R p (y % p)).testBit 0 = false := by rw [hyx]; exact hev
        have hr := hrange y hy hbady (fun y' hy' hb' => by rw [hyx]; exact hmin y' hy' hb')
        rw [hyx] at hr
        have hb2 : (Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n)) = true := by
          rw [Bool.and_eq_true]
          exact ⟨Nat.ble_eq.mpr hr.1, Nat.ble_eq.mpr hr.2⟩
        rw [hb2, cond_true] at h
        cases hnode : node1 p g [m + 1, 1] (R p 1 &&& R p (m + 1)) F with
        | false => rw [hnode] at h; cases h
        | true =>
          have hG := hS [m + 1, 1] (R p 1 &&& R p (m + 1)) F hnode [y, y0] (ys.erase y)
            (by simp [hyx, hy0]) (by rw [List.length_erase_of_mem hy, hlen]) rfl
            (fun y' hy' => ⟨(hys y' (List.mem_of_mem_erase hy')).1,
              (hys y' (List.mem_of_mem_erase hy')).2, hF y' (List.mem_of_mem_erase hy')⟩)
            (lt_of_le_of_lt Nat.and_le_left (R_lt p 1))
            (fun r hr y' hy' => by
              rw [Nat.testBit_and, Bool.and_eq_true] at hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
              rcases hy' with rfl | rfl
              · rw [hyx]; exact good_of_R hr.2
              · rw [hy0]; exact good_of_R hr.1)
          exact Goal_perm ((List.Perm.swap y0 y (ys.erase y)).trans
            ((List.perm_cons_erase hy).symm.cons y0)) hG
      · have hex : ∀ y ∈ ys, y % p ≠ m + 1 := fun y hy e => hex ⟨y, hy, e⟩
        have hrest : rootLoop p g lo n c (m + 2) (F ||| 2 ^ (m + 1)) = true := by
          cases hb2 : (Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n)) with
          | false => rw [hb2, cond_false] at h; exact h
          | true =>
            rw [hb2, cond_true] at h
            cases hnode : node1 p g [m + 1, 1] (R p 1 &&& R p (m + 1)) F with
            | false => rw [hnode] at h; cases h
            | true => rw [hnode, cond_true] at h; exact h
        exact ih (m + 2) _ hrest (by omega) (by omega)
          (fun y hy => by
            rw [Nat.testBit_or, hF y hy, Nat.testBit_two_pow]
            have : m + 1 ≠ y % p := fun e => hex y hy e.symm
            simp [this])
          (fun y hy hbad => by
            have h1 := hmin y hy hbad
            have h2 := hex y hy
            omega)

theorem root_def (p g lo n : ℕ) :
    root p g lo n = (Nat.beq (R p 1 % 2) 1 && rootLoop p g lo n (p / 2) 1 0) := rfl

/-- The sieve for the prime `p`: lifts of seven residues in `[1, p/2]`, one of them `1`. -/
def Sieve (p : ℕ) : Prop :=
  ∀ (y0 : ℕ) (ys : List ℕ), y0 % p = 1 → ys.length = 6 →
    (∀ y ∈ ys, 1 ≤ y % p ∧ y % p ≤ p / 2) → Goal p (y0 :: ys)

theorem sieve_of_cover {p g : ℕ} (hp : 8 ≤ p) (hL : LiftOK p g)
    (hc : ∀ x, 1 ≤ x → x ≤ p / 2 → ∃ lo n, lo ≤ x ∧ x < lo + n ∧ root p g lo n = true) :
    Sieve p := by
  intro y0 ys hy0 hlen hys
  have hS : Sound p 5 (node1 p g) := node_sound (node_sound (node_sound (node4_sound hp hL)))
  have fin : ∀ lo n, root p g lo n = true →
      (∀ y ∈ ys, (R p (y % p)).testBit 0 = false →
        (∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → y % p ≤ y' % p) →
        lo ≤ y % p ∧ y % p < lo + n) → Goal p (y0 :: ys) := by
    intro lo n hroot hrange
    rw [root_def, Bool.and_eq_true] at hroot
    have hR1 : (R p 1).testBit 0 = true := by
      rw [Nat.testBit_zero, Nat.eq_of_beq_eq_true hroot.1]
      rfl
    exact rootLoop_sound hS y0 ys hy0 hlen hys hR1 hrange (p / 2) 1 0 hroot.2 le_rfl (by omega)
      (fun _ _ => Nat.zero_testBit _) (fun y' hy' _ => (hys y' hy').1)
  by_cases hex : ∃ x, ∃ y ∈ ys, (R p (y % p)).testBit 0 = false ∧ y % p = x
  · classical
    obtain ⟨y, hy, hbad, hyx⟩ := Nat.find_spec hex
    have hmin : ∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → Nat.find hex ≤ y' % p :=
      fun y' hy' hb' => Nat.find_min' hex ⟨y', hy', hb', rfl⟩
    obtain ⟨lo, n, hlo, hhi, hroot⟩ := hc (Nat.find hex) (by rw [← hyx]; exact (hys y hy).1)
      (by rw [← hyx]; exact (hys y hy).2)
    refine fin lo n hroot (fun y' hy' hb' hmin' => ?_)
    have h1 := hmin y' hy' hb'
    have h2 := hmin' y hy hbad
    rw [hyx] at h2
    have h3 : y' % p = Nat.find hex := le_antisymm h2 h1
    rw [h3]
    exact ⟨hlo, hhi⟩
  · obtain ⟨lo, n, _, _, hroot⟩ := hc 1 le_rfl (by omega)
    refine fin lo n hroot (fun y' hy' hb' _ => ?_)
    exact absurd ⟨y' % p, y', hy', hb', rfl⟩ hex

/- ## Soundness of the lift check -/

theorem okb_iff {p L o m : ℕ} : okb p L o m = true ↔
    L * p ≤ 8 * ((L * m + p * o) % (L * p)) ∧ 8 * ((L * m + p * o) % (L * p)) ≤ 7 * (L * p) := by
  show (Nat.ble (L * p) (8 * ((L * m + p * o) % (L * p))) &&
    Nat.ble (8 * ((L * m + p * o) % (L * p))) (7 * (L * p))) = true ↔ _
  simp [Nat.ble_eq]

/-- A good residue at level `L` (with `L K = 8`) gives the lonely time `K (L α + p β) / (8p)`. -/
theorem okb_In {p L K α β y : ℕ} (hL : 0 < L) (hLK : L * K = 8)
    (h : okb p L (β * (y % L) % L) (α * (y % p) % p) = true) :
    In p (K * (L * α + p * β)) y := by
  obtain ⟨h1, h2⟩ := okb_iff.mp h
  obtain ⟨v, hv⟩ : ∃ v, v = (L * (α * (y % p) % p) + p * (β * (y % L) % L)) % (L * p) := ⟨_, rfl⟩
  rw [← hv] at h1 h2
  have e1 : L * α * y % (L * p) = L * (α * (y % p) % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mod]
  have e2 : p * β * y % (L * p) = p * (β * (y % L) % L) := by
    rw [Nat.mul_comm L p, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mod]
  have hres : (L * α + p * β) * y % (L * p) = v := by
    rw [hv, Nat.add_mul, Nat.add_mod (L * α * y), e1, e2]
  have hK8 : 8 * p = K * (L * p) := by rw [← Nat.mul_assoc, Nat.mul_comm K L, hLK]
  have hfin : K * (L * α + p * β) * y % (8 * p) = K * v := by
    rw [hK8, Nat.mul_assoc, Nat.mul_mod_mul_left, hres]
  unfold In
  rw [hfin]
  constructor
  · have h3 : L * p ≤ L * (K * v) := by rw [← Nat.mul_assoc, hLK]; exact h1
    exact Nat.le_of_mul_le_mul_left h3 hL
  · have h3 : L * (K * v) ≤ L * (7 * p) := by
      rw [← Nat.mul_assoc, hLK, show L * (7 * p) = 7 * (L * p) by ring]
      exact h2
    exact Nat.le_of_mul_le_mul_left h3 hL

theorem rowl_def (p g L o t : ℕ) : rowl p g L o t =
    (bif Nat.beq (g ^ dl p g t % p) t then (BASE p g L o >>> dl p g t) % 2 ^ (p - 1) else 0) := rfl

theorem BASE_def (p g L o : ℕ) :
    BASE p g L o = bitsR (fun k => okb p L o (g ^ k % p)) (2 * (p - 1)) := rfl

theorem rowl_lt (p g L o t : ℕ) : rowl p g L o t < 2 ^ (p - 1) := by
  rw [rowl_def]
  cases Nat.beq (g ^ dl p g t % p) t
  · exact Nat.two_pow_pos _
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rowl_spec {p g L o t i : ℕ} (h : (rowl p g L o t).testBit i = true) :
    okb p L o ((g ^ i % p) * t % p) = true := by
  rw [rowl_def] at h
  cases hb : Nat.beq (g ^ dl p g t % p) t with
  | false => rw [hb] at h; simp at h
  | true =>
    rw [hb, cond_true, Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_shiftRight, BASE_def,
      testBit_bitsR, Bool.and_eq_true] at h
    have ht : g ^ dl p g t % p = t := Nat.eq_of_beq_eq_true hb
    have e : g ^ (dl p g t + i) % p = (g ^ i % p) * t % p := by
      rw [Nat.pow_add, Nat.mul_comm, Nat.mul_mod, ht]
    rw [← e]
    exact h.2.2

theorem SEL_def (p c b i : ℕ) :
    SEL p c b i = slotsR p (fun q => bif Nat.beq ((q >>> i) % 2) b then c else 0) 128 := rfl

theorem testBit_SEL {p c b i q a : ℕ} (hc : c < 2 ^ p) (hq : q < 128) (ha : a < p) :
    (SEL p c b i).testBit (p * q + a) = (Nat.beq ((q >>> i) % 2) b && c.testBit a) := by
  have hbd : ∀ q' < 128, (fun q => bif Nat.beq ((q >>> i) % 2) b then c else 0) q' < 2 ^ p := by
    intro q' _
    show (bif Nat.beq ((q' >>> i) % 2) b then c else 0) < 2 ^ p
    cases Nat.beq ((q' >>> i) % 2) b
    · exact Nat.two_pow_pos p
    · exact hc
  rw [SEL_def, testBit_slotsR hbd q a hq ha]
  cases Nat.beq ((q >>> i) % 2) b <;> simp

theorem V_def (p g L o0 o1 t i : ℕ) : V p g L o0 o1 t i =
    ((rowl p g L o0 t * REPl p) &&& SEL p (2 ^ (p - 1) - 1) 0 i) |||
      ((rowl p g L o1 t * REPl p) &&& SEL p (2 ^ (p - 1) - 1) 1 i) := rfl

theorem REPl_def (p : ℕ) : REPl p = rep p 128 := rfl
theorem ONESl_def (p : ℕ) : ONESl p = REPl p * (2 ^ (p - 1) - 1) := rfl
theorem GUARDl_def (p : ℕ) : GUARDl p = REPl p * 2 ^ (p - 1) := rfl

theorem data_lt (p : ℕ) : 2 ^ (p - 1) - 1 < 2 ^ p :=
  lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

theorem V_spec {p g L o0 o1 t i q a : ℕ} (hp : 1 ≤ p) (hq : q < 128) (ha : a < p)
    (h : (V p g L o0 o1 t i).testBit (p * q + a) = true) :
    okb p L (if (q >>> i) % 2 = 1 then o1 else o0) ((g ^ a % p) * t % p) = true := by
  have hrl : ∀ o, rowl p g L o t < 2 ^ p := fun o =>
    lt_of_lt_of_le (rowl_lt p g L o t) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  rw [V_def, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.testBit_and, Bool.and_eq_true, REPl_def, testBit_mul_rep (by omega) (hrl o0) q a hq ha,
      testBit_SEL (data_lt p) hq ha, Bool.and_eq_true] at h
    have h0 : (q >>> i) % 2 = 0 := Nat.eq_of_beq_eq_true h.2.1
    rw [if_neg (by omega)]
    exact rowl_spec h.1
  · rw [Nat.testBit_and, Bool.and_eq_true, REPl_def, testBit_mul_rep (by omega) (hrl o1) q a hq ha,
      testBit_SEL (data_lt p) hq ha, Bool.and_eq_true] at h
    have h1 : (q >>> i) % 2 = 1 := Nat.eq_of_beq_eq_true h.2.1
    rw [if_pos h1]
    exact rowl_spec h.1

theorem andV_cons (p g L β t : ℕ) (ts : List ℕ) (d : ℕ) (ds : List ℕ) (i : ℕ) :
    andV p g L β (t :: ts) (d :: ds) i =
      V p g L (β * d % L) (β * (d + L / 2) % L) t i &&& andV p g L β ts ds (i + 1) := rfl

theorem ONESl_lt {p : ℕ} (hp : 1 ≤ p) : ONESl p < 2 ^ (p * 128) := by
  rw [ONESl_def, REPl_def, Nat.mul_comm]
  exact mul_rep_lt (by omega) (data_lt p)

theorem ONESl_guard {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (ONESl p).testBit (p * q + (p - 1)) = false := by
  rw [ONESl_def, REPl_def, Nat.mul_comm, testBit_mul_rep (by omega) (data_lt p) q (p - 1) hq (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)

theorem andV_lt {p g L β : ℕ} (hp : 1 ≤ p) : ∀ (ts ds : List ℕ) (i : ℕ),
    andV p g L β ts ds i < 2 ^ (p * 128) := by
  intro ts
  induction ts with
  | nil => intro ds i; exact ONESl_lt hp
  | cons t ts ih =>
    intro ds i
    cases ds with
    | nil => exact ONESl_lt hp
    | cons d ds => rw [andV_cons]; exact lt_of_le_of_lt Nat.and_le_right (ih ds (i + 1))

theorem andV_guard {p g L β q : ℕ} (hp : 1 ≤ p) (hq : q < 128) : ∀ (ts ds : List ℕ) (i : ℕ),
    (andV p g L β ts ds i).testBit (p * q + (p - 1)) = false := by
  intro ts
  induction ts with
  | nil => intro ds i; exact ONESl_guard hp hq
  | cons t ts ih =>
    intro ds i
    cases ds with
    | nil => exact ONESl_guard hp hq
    | cons d ds => rw [andV_cons, Nat.testBit_and, ih ds (i + 1), Bool.and_false]

theorem andV_spec {p g L β q a : ℕ} (hp : 1 ≤ p) (hq : q < 128) (ha : a < p) :
    ∀ (ts ds : List ℕ) (i : ℕ), (andV p g L β ts ds i).testBit (p * q + a) = true →
      ts.length ≤ ds.length → ∀ j < ts.length,
      okb p L (β * (ds.getD j 0 + L / 2 * ((q >>> (i + j)) % 2)) % L)
        ((g ^ a % p) * ts.getD j 0 % p) = true := by
  intro ts
  induction ts with
  | nil => intro ds i _ _ j hj; simp at hj
  | cons t ts ih =>
    intro ds i h hlen j hj
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      rw [andV_cons, Nat.testBit_and, Bool.and_eq_true] at h
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        have hv := V_spec hp hq ha h.1
        simp only [List.getD_cons_zero, Nat.add_zero]
        rcases Nat.mod_two_eq_zero_or_one (q >>> i) with hb | hb
        · rw [hb] at hv ⊢
          simpa using hv
        · rw [hb] at hv ⊢
          simpa using hv
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have h1 := ih ds (i + 1) h.2 (by simpa using hlen) j' (by simpa using hj)
        simp only [List.getD_cons_succ]
        rw [show i + (j' + 1) = i + 1 + j' by omega]
        exact h1

theorem NZ_def (p X : ℕ) : NZ p X = (X + ONESl p) &&& GUARDl p := rfl

theorem GUARDl_bit {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (GUARDl p).testBit (p * q + (p - 1)) = true := by
  have h1 := testBit_guard (D := p - 1) (n := 128) hq
  rw [show p - 1 + 1 = p by omega] at h1
  rw [GUARDl_def, REPl_def]
  exact h1

theorem GUARDl_lt {p : ℕ} (hp : 1 ≤ p) : GUARDl p < 2 ^ (p * 128) := by
  rw [GUARDl_def, REPl_def, Nat.mul_comm]
  exact mul_rep_lt (by omega) (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem NZ_spec {p X q : ℕ} (hp : 1 ≤ p) (hq : q < 128) (hX : X < 2 ^ (p * 128))
    (hg : ∀ q' < 128, X.testBit (p * q' + (p - 1)) = false)
    (h : (NZ p X).testBit (p * q + (p - 1)) = true) : ∃ a < p - 1, X.testBit (p * q + a) = true := by
  rw [NZ_def, Nat.testBit_and, Bool.and_eq_true] at h
  have h1 := h.1
  rw [ONESl_def, REPl_def] at h1
  have e : p - 1 + 1 = p := by omega
  have h2 := nz_block (D := p - 1) (n := 128) (X := X) (by rw [e]; exact hX)
    (by intro b hb; rw [e]; exact hg b hb) hq (by rw [e]; exact h1)
  rw [e] at h2
  exact h2

theorem bit_def (q i : ℕ) : bit q i = (q >>> i) % 2 := rfl

/-- The number with the binary digits `f 0, …, f 6`. -/
def pat (f : ℕ → ℕ) : ℕ := f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6

theorem pat_lt {f : ℕ → ℕ} (hf : ∀ j < 7, f j < 2) : pat f < 128 := by
  have h0 := hf 0 (by norm_num); have h1 := hf 1 (by norm_num); have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num); have h4 := hf 4 (by norm_num); have h5 := hf 5 (by norm_num)
  have h6 := hf 6 (by norm_num)
  unfold pat
  omega

theorem bit_pat {f : ℕ → ℕ} (hf : ∀ j < 7, f j < 2) (j : ℕ) (hj : j < 7) : bit (pat f) j = f j := by
  have h0 := hf 0 (by norm_num); have h1 := hf 1 (by norm_num); have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num); have h4 := hf 4 (by norm_num); have h5 := hf 5 (by norm_num)
  have h6 := hf 6 (by norm_num)
  rw [bit_def, Nat.shiftRight_eq_div_pow]
  unfold pat
  interval_cases j <;> norm_num <;> omega

theorem bit_compl {q i : ℕ} (hq : q < 128) (hi : i < 7) : bit (127 - q) i = 1 - bit q i := by
  rw [bit_def, bit_def, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  interval_cases i <;> norm_num <;> omega

theorem bit_eq_zero_iff (x i : ℕ) : bit x i = 0 ↔ x.testBit i = false := by
  rw [bit_def, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (x / 2 ^ i)
  constructor
  · intro h; simp [h]
  · intro h
    have h1 : ¬ (x / 2 ^ i % 2 = 1) := by simpa using h
    omega

theorem bit_or_zero {q b i : ℕ} (h1 : bit q i = 0) (h2 : bit b i = 0) : bit (q ||| b) i = 0 := by
  rw [bit_eq_zero_iff] at h1 h2 ⊢
  rw [Nat.testBit_or, h1, h2]
  rfl

theorem VALID2_def (p : ℕ) : VALID2 p = slotsR p (fun q =>
    bif (Nat.ble 2 (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) &&
      Nat.ble (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) 6)
    then 2 ^ (p - 1) else 0) 128 := rfl

theorem VALID2_bd (p : ℕ) (hp : 1 ≤ p) : ∀ q' < 128, (fun q =>
    bif (Nat.ble 2 (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) &&
      Nat.ble (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) 6)
    then 2 ^ (p - 1) else 0) q' < 2 ^ p := by
  intro q' _
  show (bif (Nat.ble 2 (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) &&
      Nat.ble (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) 6)
    then 2 ^ (p - 1) else 0) < 2 ^ p
  cases (Nat.ble 2 (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) &&
      Nat.ble (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) 6)
  · exact Nat.two_pow_pos p
  · exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem VALID2_lt {p : ℕ} (hp : 1 ≤ p) : VALID2 p < 2 ^ (p * 128) := by
  rw [VALID2_def]
  exact slotsR_lt (VALID2_bd p hp)

theorem VALID2_spec {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128)
    (h2 : 2 ≤ bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6)
    (h6 : bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6 ≤ 6) :
    (VALID2 p).testBit (p * q + (p - 1)) = true := by
  rw [VALID2_def, testBit_slotsR (VALID2_bd p hp) q (p - 1) hq (by omega)]
  have h : (Nat.ble 2 (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) &&
      Nat.ble (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) 6) = true := by
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h2, Nat.ble_eq.mpr h6⟩
  rw [h, cond_true, Nat.testBit_two_pow_self]

theorem vzs_def (p z i acc : ℕ) : vzs p z i acc =
    (bif Nat.beq (bit z i) 1 then acc &&& SEL p (2 ^ (p - 1)) 1 i else acc) := rfl

theorem vzs_le (p z i acc : ℕ) : vzs p z i acc ≤ acc := by
  rw [vzs_def]
  cases Nat.beq (bit z i) 1
  · exact le_rfl
  · exact Nat.and_le_left

theorem vzs_bit {p z i acc q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (vzs p z i acc).testBit (p * q + (p - 1)) =
      (acc.testBit (p * q + (p - 1)) && (!(Nat.beq (bit z i) 1) || Nat.beq (bit q i) 1)) := by
  rw [vzs_def]
  cases hz : Nat.beq (bit z i) 1
  · simp
  · rw [cond_true, Nat.testBit_and, testBit_SEL (Nat.pow_lt_pow_right (by norm_num) (by omega)) hq
      (by omega), Nat.testBit_two_pow_self, ← bit_def]
    simp

theorem VZ_def (p z : ℕ) : VZ p z = GUARDl p ^^^ vzs p z 6 (vzs p z 5 (vzs p z 4 (vzs p z 3
    (vzs p z 2 (vzs p z 1 (vzs p z 0 (GUARDl p))))))) := rfl

theorem VZ_lt {p : ℕ} (hp : 1 ≤ p) (z : ℕ) : VZ p z < 2 ^ (p * 128) := by
  rw [VZ_def]
  refine Nat.xor_lt_two_pow (GUARDl_lt hp) (lt_of_le_of_lt ?_ (GUARDl_lt hp))
  exact (vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans
    ((vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans (vzs_le _ _ _ _))))))

theorem VZ_spec {p z q : ℕ} (hp : 1 ≤ p) (hq : q < 128) (h : ∃ i < 7, bit z i = 1 ∧ bit q i = 0) :
    (VZ p z).testBit (p * q + (p - 1)) = true := by
  obtain ⟨i, hi, hz, hqi⟩ := h
  have hz' : Nat.beq (bit z i) 1 = true := by rw [hz]; rfl
  have hq' : Nat.beq (bit q i) 1 = false := by rw [hqi]; rfl
  rw [VZ_def, Nat.testBit_xor, GUARDl_bit hp hq]
  simp only [vzs_bit hp hq, GUARDl_bit hp hq]
  interval_cases i <;> simp [hz', hq']

theorem dg_eq (q b i : ℕ) (acc : List ℕ) : dg q b i acc = (bit q i + 2 * bit b i) :: acc := by
  show Nat.rec (motive := fun _ => List ℕ) (0 :: acc) (fun m _ => Nat.succ m :: acc)
    (bit q i + 2 * bit b i) = _
  cases (bit q i + 2 * bit b i) <;> rfl

theorem digs_eq (q b : ℕ) : digs q b = [bit q 0 + 2 * bit b 0, bit q 1 + 2 * bit b 1,
    bit q 2 + 2 * bit b 2, bit q 3 + 2 * bit b 3, bit q 4 + 2 * bit b 4, bit q 5 + 2 * bit b 5,
    bit q 6 + 2 * bit b 6] := by
  show dg q b 0 (dg q b 1 (dg q b 2 (dg q b 3 (dg q b 4 (dg q b 5 (dg q b 6 [])))))) = _
  simp only [dg_eq]

theorem digs_getD (q b j : ℕ) (hj : j < 7) : (digs q b).getD j 0 = bit q j + 2 * bit b j := by
  rw [digs_eq]
  interval_cases j <;> rfl

theorem digs_length (q b : ℕ) : (digs q b).length = 7 := by rw [digs_eq]; rfl

theorem lift8_def (p g : ℕ) (ts : List ℕ) (q b : ℕ) : lift8 p g ts q b =
    Nat.beq (VZ p (127 - (q ||| b)) &&& (NZ p (andV p g 8 1 ts (digs q b) 0) |||
      NZ p (andV p g 8 3 ts (digs q b) 0))) (VZ p (127 - (q ||| b))) := rfl

theorem lift4_def (p g : ℕ) (ts : List ℕ) (q : ℕ) : lift4 p g ts q =
    allLow (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (lift8 p g ts q 0)
      (fun m _ => lift8 p g ts q (Nat.succ m)) (idx p (vz / 2 ^ (p - 1)))) 129
      (VZ p (127 - q) ^^^ (VZ p (127 - q) &&& NZ p (andV p g 4 1 ts (digs q 0) 0))) := rfl

theorem liftCheck_def (p g : ℕ) (ts : List ℕ) : liftCheck p g ts =
    allLow (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (lift4 p g ts 0)
      (fun m _ => lift4 p g ts (Nat.succ m)) (idx p (vz / 2 ^ (p - 1)))) 129
      (VALID2 p ^^^ (VALID2 p &&& NZ p (andV p g 2 1 ts [0, 0, 0, 0, 0, 0, 0] 0))) := rfl

theorem force_eq (f : ℕ → Bool) (x : ℕ) :
    Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) x = f x := by
  cases x <;> rfl

/-- A valid pattern that the level does not settle is passed on to the next level. -/
theorem resid {p : ℕ} (hp : 8 ≤ p) {VAL N : ℕ} {f : ℕ → Bool} {q : ℕ} (hq : q < 128)
    (hVlt : VAL < 2 ^ (p * 128)) (hV : VAL.testBit (p * q + (p - 1)) = true)
    (hN : N.testBit (p * q + (p - 1)) = false)
    (h : allLow (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (f 0)
      (fun m _ => f (Nat.succ m)) (idx p (vz / 2 ^ (p - 1)))) 129 (VAL ^^^ (VAL &&& N)) = true) :
    f q = true := by
  have hlt : VAL ^^^ (VAL &&& N) < 2 ^ (p * 128) :=
    Nat.xor_lt_two_pow hVlt (lt_of_le_of_lt Nat.and_le_left hVlt)
  have hbit : (VAL ^^^ (VAL &&& N)).testBit (p * q + (p - 1)) = true := by
    rw [Nat.testBit_xor, Nat.testBit_and, hV, hN]
    rfl
  have h1 := allLow_spec _ _ h hlt _ hbit
  have e1 : 2 ^ (p * q + (p - 1)) / 2 ^ (p - 1) = (2 ^ p) ^ q := by
    rw [Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.pow_mul]
  have hq2 : q + 1 < 2 ^ p := by
    have : 2 ^ 8 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  simp only [e1, idx_pow p q (by omega) hq2, force_eq] at h1
  exact h1

theorem list7 {l : List ℕ} (h : l.length = 7) : ∃ a b c d e f g, l = [a, b, c, d, e, f, g] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨x, l⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, _, _, _, rfl⟩
    | (simp at h)

theorem liftCheck_sound {p g : ℕ} (hp : 8 ≤ p) : LiftOK p g := by
  intro ts hl ys hmap hlen hcond
  have hp1 : 1 ≤ p := by omega
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, rfl⟩ := list7 hlen
  subst hmap
  obtain ⟨c2, hc2d⟩ : ∃ c2 : ℕ → ℕ, c2 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 2 := ⟨_, rfl⟩
  obtain ⟨c4, hc4d⟩ : ∃ c4 : ℕ → ℕ, c4 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 4 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨c8, hc8d⟩ : ∃ c8 : ℕ → ℕ, c8 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8 / 4 :=
    ⟨_, rfl⟩
  have hc2 : ∀ j < 7, c2 j < 2 := fun j _ => by rw [hc2d]; exact Nat.mod_lt _ (by norm_num)
  have hc4 : ∀ j < 7, c4 j < 2 := fun j _ => by rw [hc4d]; show _ % 4 / 2 < 2; omega
  have hc8 : ∀ j < 7, c8 j < 2 := fun j _ => by rw [hc8d]; show _ % 8 / 4 < 2; omega
  have hq := pat_lt hc2
  have hb := pat_lt hc4
  have hd := pat_lt hc8
  have hbq := bit_pat hc2
  have hbb := bit_pat hc4
  have hbd := bit_pat hc8
  have hts : ∀ j < 7, (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6]).getD j 0 =
      [y0, y1, y2, y3, y4, y5, y6].getD j 0 % p := by
    intro j hj
    interval_cases j <;> rfl
  -- a set bit of the AND at some level gives a lonely time
  have fin : ∀ (L K β a : ℕ) (ds : List ℕ) (pt : ℕ), 0 < L → L * K = 8 → pt < 128 → a < p →
      ds.length = 7 →
      (∀ j < 7, β * (ds.getD j 0 + L / 2 * bit pt j) % L =
        β * ([y0, y1, y2, y3, y4, y5, y6].getD j 0 % L) % L) →
      (andV p g L β (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6]) ds 0).testBit
        (p * pt + a) = true → ∃ s, ∀ y ∈ [y0, y1, y2, y3, y4, y5, y6], In p s y := by
    intro L K β a ds pt hL hLK hpt ha hdl hcls hbit
    refine ⟨K * (L * (g ^ a % p) + p * β), fun y hy => ?_⟩
    obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
    have hj7 : j < 7 := by simpa using hj
    have h1 := andV_spec hp1 hpt ha _ ds 0 hbit (by simp [hdl]) j (by simpa using hj7)
    rw [Nat.zero_add, ← bit_def, hcls j hj7, hts j hj7, List.getD_eq_getElem _ _ hj, hjy] at h1
    exact okb_In hL hLK h1
  obtain ⟨hsum, y8, hy8, h8⟩ := hcond
  obtain ⟨i8, hi8, hi8y⟩ := List.getElem_of_mem hy8
  have hi7 : i8 < 7 := by simpa using hi8
  have hy8' : [y0, y1, y2, y3, y4, y5, y6].getD i8 0 % 8 = 0 := by
    rw [List.getD_eq_getElem _ _ hi8, hi8y]; exact h8
  have hz2 : c2 i8 = 0 := by rw [hc2d]; show _ % 2 = 0; omega
  have hz4 : c4 i8 = 0 := by rw [hc4d]; show _ % 4 / 2 = 0; omega
  have hz8 : c8 i8 = 0 := by rw [hc8d]; show _ % 8 / 4 = 0; omega
  have hsum2 : 2 ≤ bit (pat c2) 0 + bit (pat c2) 1 + bit (pat c2) 2 + bit (pat c2) 3 +
      bit (pat c2) 4 + bit (pat c2) 5 + bit (pat c2) 6 := by
    rw [hbq 0 (by norm_num), hbq 1 (by norm_num), hbq 2 (by norm_num), hbq 3 (by norm_num),
      hbq 4 (by norm_num), hbq 5 (by norm_num), hbq 6 (by norm_num), hc2d]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum
    show 2 ≤ y0 % 2 + y1 % 2 + y2 % 2 + y3 % 2 + y4 % 2 + y5 % 2 + y6 % 2
    omega
  have hsum6 : bit (pat c2) 0 + bit (pat c2) 1 + bit (pat c2) 2 + bit (pat c2) 3 +
      bit (pat c2) 4 + bit (pat c2) 5 + bit (pat c2) 6 ≤ 6 := by
    rw [hbq 0 (by norm_num), hbq 1 (by norm_num), hbq 2 (by norm_num), hbq 3 (by norm_num),
      hbq 4 (by norm_num), hbq 5 (by norm_num), hbq 6 (by norm_num)]
    have e0 := hc2 0 (by norm_num); have e1 := hc2 1 (by norm_num); have e2 := hc2 2 (by norm_num)
    have e3 := hc2 3 (by norm_num); have e4 := hc2 4 (by norm_num); have e5 := hc2 5 (by norm_num)
    have e6 := hc2 6 (by norm_num)
    interval_cases i8 <;> omega
  -- the residue classes mod 2, 4, 8 from the patterns
  have hcl2 : ∀ j < 7, c2 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 2 := fun j _ => by rw [hc2d]
  have hcl4 : ∀ j < 7, c2 j + 2 * c4 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 4 := fun j _ => by
    rw [hc2d, hc4d]; show _ % 2 + 2 * (_ % 4 / 2) = _ % 4; omega
  have hcl8 : ∀ j < 7, c2 j + 2 * c4 j + 4 * c8 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8 :=
    fun j _ => by
      rw [hc2d, hc4d, hc8d]; show _ % 2 + 2 * (_ % 4 / 2) + 4 * (_ % 8 / 4) = _ % 8; omega
  have hbit0 : ∀ j, bit 0 j = 0 := fun j => by rw [bit_def]; simp
  rw [liftCheck_def] at hl
  by_cases hN2 : (NZ p (andV p g 2 1 (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6])
      [0, 0, 0, 0, 0, 0, 0] 0)).testBit (p * pat c2 + (p - 1)) = true
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hq (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN2
    refine fin 2 4 1 a _ (pat c2) (by norm_num) (by norm_num) hq (by omega) rfl (fun j hj => ?_) hbit
    have e : [0, 0, 0, 0, 0, 0, 0].getD j 0 = 0 := by interval_cases j <;> rfl
    rw [e, hbq j hj, hcl2 j hj]
    norm_num
  have h4 := resid hp hq (VALID2_lt hp1) (VALID2_spec hp1 hq hsum2 hsum6) (by simpa using hN2) hl
  rw [lift4_def] at h4
  have hzq : bit (pat c2) i8 = 0 := by rw [hbq i8 hi7]; exact hz2
  have hzb : bit (pat c4) i8 = 0 := by rw [hbb i8 hi7]; exact hz4
  have hzd : bit (pat c8) i8 = 0 := by rw [hbd i8 hi7]; exact hz8
  by_cases hN4 : (NZ p (andV p g 4 1 (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6])
      (digs (pat c2) 0) 0)).testBit (p * pat c4 + (p - 1)) = true
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hb (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN4
    refine fin 4 2 1 a _ (pat c4) (by norm_num) (by norm_num) hb (by omega) (digs_length _ _)
      (fun j hj => ?_) hbit
    rw [digs_getD _ _ j hj, hbit0, hbq j hj, hbb j hj, ← hcl4 j hj]
    norm_num
  have h8 := resid hp hb (VZ_lt hp1 _)
    (VZ_spec hp1 hb ⟨i8, hi7, by rw [bit_compl hq hi7, hzq], hzb⟩) (by simpa using hN4) h4
  rw [lift8_def] at h8
  have heq := Nat.eq_of_beq_eq_true h8
  have hqb : pat c2 ||| pat c4 < 128 := Nat.or_lt_two_pow (n := 7) hq hb
  have hVd : (VZ p (127 - (pat c2 ||| pat c4))).testBit (p * pat c8 + (p - 1)) = true :=
    VZ_spec hp1 hd ⟨i8, hi7, by rw [bit_compl hqb hi7, bit_or_zero hzq hzb], hzd⟩
  have hor := congrArg (fun z => z.testBit (p * pat c8 + (p - 1))) heq
  simp only [Nat.testBit_and, hVd, Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at hor
  have cls8 : ∀ β j, j < 7 → β * ((digs (pat c2) (pat c4)).getD j 0 + 8 / 2 * bit (pat c8) j) % 8 =
      β * ([y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8) % 8 := by
    intro β j hj
    rw [digs_getD _ _ j hj, hbq j hj, hbb j hj, hbd j hj, ← hcl8 j hj]
  rcases hor with hN | hN
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hd (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN
    exact fin 8 1 1 a _ (pat c8) (by norm_num) (by norm_num) hd (by omega) (digs_length _ _)
      (cls8 1) hbit
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hd (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN
    exact fin 8 1 3 a _ (pat c8) (by norm_num) (by norm_num) hd (by omega) (digs_length _ _)
      (cls8 3) hbit

/- ## From the sieves to the step -/

theorem dist_ge (x : ℝ) (n : ℤ) (f : ℝ) (hx : x = n + f) (h1 : 1 / 8 ≤ f) (h2 : f ≤ 7 / 8) :
    (1 : ℝ) / 8 ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hx]
  generalize round ((n : ℝ) + f) = m
  rcases le_or_gt (m - n) 0 with h | h
  · have h' : ((m : ℝ) - n) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - n := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

/-- A residue `s x mod 8p` in `[p, 7p]` makes `s / (8p)` a lonely time for the speed `x`. -/
theorem lonely {p s x : ℕ} (hp : 0 < p) (h : In p s x) :
    (1 : ℝ) / 8 ≤ dist ((((s : ℝ) / ((8 * p : ℕ) : ℝ)) * (x : ℝ) : ℝ) : UnitAddCircle) 0 := by
  obtain ⟨h1, h2⟩ := h
  have hN : (0 : ℝ) < ((8 * p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 8 * p)
  have hdm : ((s : ℝ) * x) = ((8 * p : ℕ) : ℝ) * ((s * x / (8 * p) : ℕ) : ℝ) +
      ((s * x % (8 * p) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (s * x) (8 * p)).symm
  have h1' : (p : ℝ) ≤ ((s * x % (8 * p) : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((s * x % (8 * p) : ℕ) : ℝ) ≤ 7 * (p : ℝ) := by exact_mod_cast h2
  have hN8 : ((8 * p : ℕ) : ℝ) = 8 * (p : ℝ) := by push_cast; ring
  refine dist_ge _ ((s * x / (8 * p) : ℕ) : ℤ)
    (((s * x % (8 * p) : ℕ) : ℝ) / ((8 * p : ℕ) : ℝ)) ?_ ?_ ?_
  · rw [Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN, hN8]
    linarith
  · rw [div_le_iff₀ hN, hN8]
    linarith

theorem sum_eq_mul {N a b k : ℕ} (hk : a + b = N * k) (ha : 0 < a) (ha' : a < N)
    (hb : b < N) : a + b = N := by
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 1 with h0 | h0
    · have : k = 0 := by omega
      subst this
      omega
    · rcases Nat.lt_or_ge k 2 with h3 | h3
      · omega
      · have : N * 2 ≤ N * k := Nat.mul_le_mul_left _ h3
        omega
  subst hk1
  omega

theorem In_neg {p s m : ℕ} (hp : 0 < p) (h : In p s ((8 * p - 1) * m)) : In p s m := by
  obtain ⟨h1, h2⟩ := h
  have hsum : (s * ((8 * p - 1) * m) + s * m) % (8 * p) = 0 := by
    have h8 : 8 * p - 1 + 1 = 8 * p := by omega
    have e : s * ((8 * p - 1) * m) + s * m = 8 * p * (s * m) := by
      calc s * ((8 * p - 1) * m) + s * m = (8 * p - 1 + 1) * (s * m) := by ring
        _ = 8 * p * (s * m) := by rw [h8]
    rw [e]
    exact Nat.mul_mod_right _ _
  have hb := Nat.mod_lt (s * m) (by omega : 0 < 8 * p)
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have h3 := sum_eq_mul hk (by omega) (by omega) hb
  unfold In
  omega

theorem neg_mod {p m : ℕ} (hp : 0 < p) (hm : m % p ≠ 0) :
    ((8 * p - 1) * m) % p = p - m % p := by
  have hsum : ((8 * p - 1) * m + m) % p = 0 := by
    have h8 : 8 * p - 1 + 1 = 8 * p := by omega
    have e : (8 * p - 1) * m + m = p * (8 * m) := by
      calc (8 * p - 1) * m + m = (8 * p - 1 + 1) * m := by ring
        _ = p * (8 * m) := by rw [h8]; ring
    rw [e]
    exact Nat.mul_mod_right _ _
  have h1 := Nat.mod_lt ((8 * p - 1) * m) hp
  have h2 := Nat.mod_lt m hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have h3 := sum_eq_mul (by rw [Nat.add_comm]; exact hk) (by omega) h2 h1
  omega

/-- Scaling by a unit mod `8p` and folding signs reduce speeds not divisible by `p` to the sieve. -/
theorem norm_prime {p : ℕ} (hP : p.Prime) (h7 : 7 < p) (hS : Sieve p) (w : Fin 7 → ℕ)
    (hnd : ∀ i, ¬ p ∣ w i) (h2 : 2 ≤ ∑ i, w i % 2) (h8 : ∃ i, w i % 8 = 0) :
    ∃ s, ∀ i, In p s (w i) := by
  have hp0 : 0 < p := by omega
  have hco : Nat.Coprime p 8 := by
    have h2' : Nat.Coprime p 2 := (Nat.coprime_primes hP Nat.prime_two).mpr (by omega)
    have : Nat.Coprime p (2 ^ 3) := Nat.Coprime.pow_right 3 h2'
    simpa using this
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hP).mpr (hnd 0)).symm hP.one_lt
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hco v 1
  have hu1' : u % p = v % p := hu1
  have hu8 : u % 8 = 1 := hu2
  have hb0 : u * w 0 % p = 1 := by
    rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]
    exact hv
  have hpu : ¬ p ∣ u := fun h => by
    have : u * w 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
    omega
  have hbne : ∀ i, u * w i % p ≠ 0 := fun i h =>
    (Nat.Prime.not_dvd_mul hP hpu (hnd i)) (Nat.dvd_of_mod_eq_zero h)
  have hu2' : u % 2 = 1 := by omega
  obtain ⟨z, hzdef⟩ : ∃ z : Fin 7 → ℕ, z = fun i =>
      if u * w i % p ≤ p / 2 then u * w i else (8 * p - 1) * (u * w i) := ⟨_, rfl⟩
  have hz : ∀ i, 1 ≤ z i % p ∧ z i % p ≤ p / 2 ∧ z i % 2 = w i % 2 ∧
      (w i % 8 = 0 → z i % 8 = 0) ∧ (∀ s, In p s (z i) → In p (s * u) (w i)) := by
    intro i
    have hlt := Nat.mod_lt (u * w i) hp0
    have hne := hbne i
    have hodd : p % 2 = 1 := by
      rcases hP.eq_two_or_odd with h | h <;> omega
    have e2 : u * w i % 2 = w i % 2 := by
      rw [Nat.mul_mod, hu2', Nat.one_mul, Nat.mod_mod]
    have e8 : w i % 8 = 0 → u * w i % 8 = 0 := by
      intro h
      rw [Nat.mul_mod, h, Nat.mul_zero]
    by_cases hc : u * w i % p ≤ p / 2
    · have hzi : z i = u * w i := by rw [hzdef]; exact if_pos hc
      rw [hzi]
      refine ⟨by omega, hc, e2, e8, ?_⟩
      intro s hs
      unfold In at hs ⊢
      rw [Nat.mul_assoc]
      exact hs
    · have hzi : z i = (8 * p - 1) * (u * w i) := by rw [hzdef]; exact if_neg hc
      rw [hzi]
      have hm := neg_mod hp0 hne
      refine ⟨by rw [hm]; omega, by rw [hm]; omega, ?_, ?_, ?_⟩
      · have h1 : (8 * p - 1) % 2 = 1 := by omega
        rw [Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod]
        exact e2
      · intro h
        rw [Nat.mul_mod, e8 h, Nat.mul_zero]
      · intro s hs
        have h3 := In_neg hp0 hs
        unfold In at h3 ⊢
        rw [Nat.mul_assoc]
        exact h3
  have hz0 : z 0 % p = 1 := by
    have : z 0 = u * w 0 := by rw [hzdef]; exact if_pos (by rw [hb0]; omega)
    rw [this]
    exact hb0
  have hG := hS (z 0) (List.ofFn (fun i : Fin 6 => z i.succ)) hz0 (by simp) (fun y hy => by
    have hy' : ∃ i : Fin 6, z i.succ = y := by
      rw [List.mem_ofFn] at hy
      exact hy
    obtain ⟨i, rfl⟩ := hy'
    exact ⟨(hz _).1, (hz _).2.1⟩)
  have hlist : z 0 :: List.ofFn (fun i : Fin 6 => z i.succ) = List.ofFn z :=
    (List.ofFn_succ (f := z)).symm
  rw [hlist] at hG
  have hmem : ∀ i, z i ∈ List.ofFn z := fun i => by
    rw [List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hcond : Cond (List.ofFn z) := by
    refine ⟨?_, ?_⟩
    · have e : ((List.ofFn z).map (· % 2)).sum = ∑ i, z i % 2 := by
        rw [List.map_ofFn, List.sum_ofFn]
        rfl
      rw [e]
      calc 2 ≤ ∑ i, w i % 2 := h2
        _ = ∑ i, z i % 2 := Finset.sum_congr rfl (fun i _ => ((hz i).2.2.1).symm)
    · obtain ⟨i, hi⟩ := h8
      exact ⟨z i, hmem i, (hz i).2.2.2.1 hi⟩
  obtain ⟨s, hs⟩ := hG hcond
  exact ⟨s * u, fun i => (hz i).2.2.2.2 s (hs (z i) (hmem i))⟩

theorem amgm7 (x : Fin 7 → ℝ) (hx : ∀ i, 0 ≤ x i) : ∏ i, x i ≤ ((∑ i, x i) / 7) ^ 7 := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin 7 => (1 : ℝ) / 7) x
    (fun _ _ => by norm_num) (by simp) (fun i _ => hx i)
  have h2 : ∑ i : Fin 7, (1 : ℝ) / 7 * x i = (∑ i, x i) / 7 := by
    rw [← Finset.mul_sum]
    ring
  rw [h2] at h
  have h3 : (∏ i, x i ^ ((1 : ℝ) / 7)) ^ 7 = ∏ i, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i)]
    norm_num
  rw [← h3]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hx i) _)) h 7

/-- The primes of the sieve. -/
def PL : List ℕ := [31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

theorem PL_prime : ∀ p ∈ PL, p.Prime ∧ 7 < p := by
  intro p hp
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by norm_num⟩

/-- The step, from the sieves of all the primes of the list. -/
theorem main_of_sieves (hS : ∀ p ∈ PL, Sieve p) (w : Fin 7 → ℕ) (hpos : ∀ i, 0 < w i)
    (herase : ∀ i₀ : Fin 7, (Finset.univ.erase i₀).gcd w = 1)
    (hsmall : ∀ j : ℕ, 2 ≤ j → j ≤ 8 → ∃ i : Fin 7, j ∣ w i)
    (hsum : (∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 8 2) ^ 6) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 7, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ) := by
  have hodd : ∃ i j : Fin 7, i ≠ j ∧ ¬ 2 ∣ w i ∧ ¬ 2 ∣ w j := by
    have key : ∀ i₀ : Fin 7, ∃ j, j ≠ i₀ ∧ ¬ 2 ∣ w j := by
      intro i₀
      by_contra hcon
      have hall : ∀ j, j ≠ i₀ → 2 ∣ w j := fun j hj => by
        by_contra hd
        exact hcon ⟨j, hj, hd⟩
      have h1 : 2 ∣ (Finset.univ.erase i₀).gcd w :=
        Finset.dvd_gcd (fun j hj => hall j (Finset.ne_of_mem_erase hj))
      rw [herase i₀] at h1
      have := Nat.le_of_dvd one_pos h1
      omega
    obtain ⟨j, _, hj⟩ := key 0
    obtain ⟨k, hk, hk'⟩ := key j
    exact ⟨j, k, hk.symm, hj, hk'⟩
  have h2 : 2 ≤ ∑ i, w i % 2 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hodd
    have h1 := Finset.add_le_sum (f := fun i => w i % 2) (s := Finset.univ)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have h3 : w i % 2 = 1 := by omega
    have h4 : w j % 2 = 1 := by omega
    simp only [h3, h4] at h1
    omega
  obtain ⟨i8, q8⟩ := hsmall 8 (by norm_num) (by norm_num)
  have h8 : ∃ i, w i % 8 = 0 := ⟨i8, Nat.mod_eq_zero_of_dvd q8⟩
  by_contra hcon
  have key : ∀ p ∈ PL, ∃ i, p ∣ w i := by
    intro p hp
    by_contra hnd
    have hnd' : ∀ i, ¬ p ∣ w i := fun i h => hnd ⟨i, h⟩
    obtain ⟨hP, hP7⟩ := PL_prime p hp
    obtain ⟨s, hs⟩ := norm_prime hP hP7 (hS p hp) w hnd' h2 h8
    refine hcon ⟨(s : ℝ) / ((8 * p : ℕ) : ℝ), by positivity, fun i => ?_⟩
    have h1 := lonely (by omega : 0 < p) (hs i)
    have h6 : (1 : ℝ) / ((7 + 1 : ℕ) : ℝ) = 1 / 8 := by norm_num
    rw [ge_iff_le, h6]
    exact h1
  have hd : ∀ i, w i ∣ ∏ i, w i := fun i => Finset.dvd_prod_of_mem w (Finset.mem_univ i)
  have hdp : ∀ p ∈ PL, p ∣ ∏ i, w i := fun p hp => by
    obtain ⟨i, hi⟩ := key p hp
    exact hi.trans (hd i)
  obtain ⟨_, q3⟩ := hsmall 3 (by norm_num) (by norm_num)
  obtain ⟨_, q5⟩ := hsmall 5 (by norm_num) (by norm_num)
  obtain ⟨_, q7⟩ := hsmall 7 (by norm_num) (by norm_num)
  have d0 : 8 * 3 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (q8.trans (hd _)) (q3.trans (hd _))
  have d1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d0 (q5.trans (hd _))
  have d2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d1 (q7.trans (hd _))
  have d3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 (hdp 31 (by decide))
  have d4 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 (hdp 37 (by decide))
  have d5 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 (hdp 43 (by decide))
  have d6 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d5 (hdp 47 (by decide))
  have d7 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d6 (hdp 53 (by decide))
  have d8 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d7 (hdp 59 (by decide))
  have d9 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d8 (hdp 61 (by decide))
  have d10 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d9 (hdp 67 (by decide))
  have d11 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d10 (hdp 71 (by decide))
  have d12 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d11 (hdp 73 (by decide))
  have d13 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d12 (hdp 79 (by decide))
  have d14 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d13 (hdp 83 (by decide))
  have d15 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d14 (hdp 89 (by decide))
  have d16 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d15 (hdp 97 (by decide))
  have d17 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d16 (hdp 101 (by decide))
  have d18 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d17 (hdp 103 (by decide))
  have d19 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d18 (hdp 107 (by decide))
  have d20 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d19 (hdp 109 (by decide))
  have d21 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d20 (hdp 113 (by decide))
  have d22 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d21 (hdp 127 (by decide))
  have d23 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d22 (hdp 131 (by decide))
  have d24 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d23 (hdp 137 (by decide))
  have d25 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d24 (hdp 139 (by decide))
  have d26 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d25 (hdp 149 (by decide))
  have d27 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d26 (hdp 151 (by decide))
  have d28 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d27 (hdp 157 (by decide))
  have d29 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d28 (hdp 163 (by decide))
  have hPpos : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hpos i)
  have hQ : 18259876841176765835693901603001989245843108576228864280 ≤ ∏ i, w i := by
    have h1 := Nat.le_of_dvd hPpos d29
    norm_num at h1
    exact h1
  have hSb : ∑ i, w i ≤ 481890304 := by
    have h1 : ∑ i : Fin 7, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w := by
      calc ∑ i : Fin 7, w i
          = ∑ S ∈ Finset.univ.image (fun i : Fin 7 => ({i} : Finset (Fin 7))), S.gcd w := by
            rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
            exact Finset.sum_congr rfl (fun i _ => by simp)
        _ ≤ _ := Finset.sum_le_sum_of_subset (by
            intro S hS
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hS
            simp)
    have h3 : (Nat.choose 8 2) ^ 6 = 481890304 := by decide
    omega
  have hA := amgm7 (fun i => (w i : ℝ)) (fun i => by positivity)
  have hQ' : (18259876841176765835693901603001989245843108576228864280 : ℝ) ≤ ∏ i, (w i : ℝ) := by exact_mod_cast hQ
  have hS' : ∑ i, (w i : ℝ) ≤ 481890304 := by exact_mod_cast hSb
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg (fun i _ => by positivity)
  have hB : ((∑ i, (w i : ℝ)) / 7) ^ 7 ≤ ((481890304 : ℝ) / 7) ^ 7 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 7
  norm_num at hB
  linarith

/- ## The kernel checks -/

def c31_1 : PLift (root 31 3 1 15 = true) := ⟨by decide +kernel⟩
theorem s31 : Sieve 31 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 15, h1, by omega, c31_1.down⟩)

def c37_1 : PLift (root 37 2 1 18 = true) := ⟨by decide +kernel⟩
theorem s37 : Sieve 37 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 18, h1, by omega, c37_1.down⟩)

def c43_1 : PLift (root 43 3 1 21 = true) := ⟨by decide +kernel⟩
theorem s43 : Sieve 43 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 21, h1, by omega, c43_1.down⟩)

def c47_1 : PLift (root 47 5 1 23 = true) := ⟨by decide +kernel⟩
theorem s47 : Sieve 47 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 23, h1, by omega, c47_1.down⟩)

def c53_1 : PLift (root 53 2 1 26 = true) := ⟨by decide +kernel⟩
theorem s53 : Sieve 53 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 26, h1, by omega, c53_1.down⟩)

def c59_1 : PLift (root 59 2 1 29 = true) := ⟨by decide +kernel⟩
theorem s59 : Sieve 59 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 29, h1, by omega, c59_1.down⟩)

def c61_1 : PLift (root 61 2 1 30 = true) := ⟨by decide +kernel⟩
theorem s61 : Sieve 61 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 30, h1, by omega, c61_1.down⟩)

def c67_1 : PLift (root 67 2 1 33 = true) := ⟨by decide +kernel⟩
theorem s67 : Sieve 67 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 33, h1, by omega, c67_1.down⟩)

def c71_1 : PLift (root 71 7 1 35 = true) := ⟨by decide +kernel⟩
theorem s71 : Sieve 71 := sieve_of_cover (g := 7) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 35, h1, by omega, c71_1.down⟩)

def c73_1 : PLift (root 73 5 1 28 = true) := ⟨by decide +kernel⟩
def c73_29 : PLift (root 73 5 29 8 = true) := ⟨by decide +kernel⟩
theorem s73 : Sieve 73 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 29 with h | h
    · exact ⟨1, 28, by omega, by omega, c73_1.down⟩
    exact ⟨29, 8, by omega, by omega, c73_29.down⟩)

def c79_1 : PLift (root 79 3 1 39 = true) := ⟨by decide +kernel⟩
theorem s79 : Sieve 79 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 39, h1, by omega, c79_1.down⟩)

def c83_1 : PLift (root 83 2 1 36 = true) := ⟨by decide +kernel⟩
def c83_37 : PLift (root 83 2 37 5 = true) := ⟨by decide +kernel⟩
theorem s83 : Sieve 83 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 37 with h | h
    · exact ⟨1, 36, by omega, by omega, c83_1.down⟩
    exact ⟨37, 5, by omega, by omega, c83_37.down⟩)

def c89_1 : PLift (root 89 3 1 22 = true) := ⟨by decide +kernel⟩
def c89_23 : PLift (root 89 3 23 22 = true) := ⟨by decide +kernel⟩
theorem s89 : Sieve 89 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨1, 22, by omega, by omega, c89_1.down⟩
    exact ⟨23, 22, by omega, by omega, c89_23.down⟩)

def c97_1 : PLift (root 97 5 1 28 = true) := ⟨by decide +kernel⟩
def c97_29 : PLift (root 97 5 29 20 = true) := ⟨by decide +kernel⟩
theorem s97 : Sieve 97 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 29 with h | h
    · exact ⟨1, 28, by omega, by omega, c97_1.down⟩
    exact ⟨29, 20, by omega, by omega, c97_29.down⟩)

def c101_1 : PLift (root 101 2 1 50 = true) := ⟨by decide +kernel⟩
theorem s101 : Sieve 101 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 50, h1, by omega, c101_1.down⟩)

def c103_1 : PLift (root 103 5 1 51 = true) := ⟨by decide +kernel⟩
theorem s103 : Sieve 103 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 51, h1, by omega, c103_1.down⟩)

def c107_1 : PLift (root 107 2 1 44 = true) := ⟨by decide +kernel⟩
def c107_45 : PLift (root 107 2 45 9 = true) := ⟨by decide +kernel⟩
theorem s107 : Sieve 107 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 45 with h | h
    · exact ⟨1, 44, by omega, by omega, c107_1.down⟩
    exact ⟨45, 9, by omega, by omega, c107_45.down⟩)

def c109_1 : PLift (root 109 6 1 46 = true) := ⟨by decide +kernel⟩
def c109_47 : PLift (root 109 6 47 8 = true) := ⟨by decide +kernel⟩
theorem s109 : Sieve 109 := sieve_of_cover (g := 6) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 47 with h | h
    · exact ⟨1, 46, by omega, by omega, c109_1.down⟩
    exact ⟨47, 8, by omega, by omega, c109_47.down⟩)

def c113_1 : PLift (root 113 3 1 22 = true) := ⟨by decide +kernel⟩
def c113_23 : PLift (root 113 3 23 30 = true) := ⟨by decide +kernel⟩
def c113_53 : PLift (root 113 3 53 4 = true) := ⟨by decide +kernel⟩
theorem s113 : Sieve 113 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨1, 22, by omega, by omega, c113_1.down⟩
    rcases Nat.lt_or_ge x 53 with h | h
    · exact ⟨23, 30, by omega, by omega, c113_23.down⟩
    exact ⟨53, 4, by omega, by omega, c113_53.down⟩)

def c127_1 : PLift (root 127 3 1 23 = true) := ⟨by decide +kernel⟩
def c127_24 : PLift (root 127 3 24 31 = true) := ⟨by decide +kernel⟩
def c127_55 : PLift (root 127 3 55 9 = true) := ⟨by decide +kernel⟩
theorem s127 : Sieve 127 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 24 with h | h
    · exact ⟨1, 23, by omega, by omega, c127_1.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨24, 31, by omega, by omega, c127_24.down⟩
    exact ⟨55, 9, by omega, by omega, c127_55.down⟩)

def c131_1 : PLift (root 131 2 1 22 = true) := ⟨by decide +kernel⟩
def c131_23 : PLift (root 131 2 23 15 = true) := ⟨by decide +kernel⟩
def c131_38 : PLift (root 131 2 38 16 = true) := ⟨by decide +kernel⟩
def c131_54 : PLift (root 131 2 54 12 = true) := ⟨by decide +kernel⟩
theorem s131 : Sieve 131 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨1, 22, by omega, by omega, c131_1.down⟩
    rcases Nat.lt_or_ge x 38 with h | h
    · exact ⟨23, 15, by omega, by omega, c131_23.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨38, 16, by omega, by omega, c131_38.down⟩
    exact ⟨54, 12, by omega, by omega, c131_54.down⟩)

def c137_1 : PLift (root 137 3 1 15 = true) := ⟨by decide +kernel⟩
def c137_16 : PLift (root 137 3 16 14 = true) := ⟨by decide +kernel⟩
def c137_30 : PLift (root 137 3 30 15 = true) := ⟨by decide +kernel⟩
def c137_45 : PLift (root 137 3 45 16 = true) := ⟨by decide +kernel⟩
def c137_61 : PLift (root 137 3 61 8 = true) := ⟨by decide +kernel⟩
theorem s137 : Sieve 137 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 16 with h | h
    · exact ⟨1, 15, by omega, by omega, c137_1.down⟩
    rcases Nat.lt_or_ge x 30 with h | h
    · exact ⟨16, 14, by omega, by omega, c137_16.down⟩
    rcases Nat.lt_or_ge x 45 with h | h
    · exact ⟨30, 15, by omega, by omega, c137_30.down⟩
    rcases Nat.lt_or_ge x 61 with h | h
    · exact ⟨45, 16, by omega, by omega, c137_45.down⟩
    exact ⟨61, 8, by omega, by omega, c137_61.down⟩)

def c139_1 : PLift (root 139 2 1 15 = true) := ⟨by decide +kernel⟩
def c139_16 : PLift (root 139 2 16 14 = true) := ⟨by decide +kernel⟩
def c139_30 : PLift (root 139 2 30 9 = true) := ⟨by decide +kernel⟩
def c139_39 : PLift (root 139 2 39 16 = true) := ⟨by decide +kernel⟩
def c139_55 : PLift (root 139 2 55 15 = true) := ⟨by decide +kernel⟩
theorem s139 : Sieve 139 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 16 with h | h
    · exact ⟨1, 15, by omega, by omega, c139_1.down⟩
    rcases Nat.lt_or_ge x 30 with h | h
    · exact ⟨16, 14, by omega, by omega, c139_16.down⟩
    rcases Nat.lt_or_ge x 39 with h | h
    · exact ⟨30, 9, by omega, by omega, c139_30.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨39, 16, by omega, by omega, c139_39.down⟩
    exact ⟨55, 15, by omega, by omega, c139_55.down⟩)

def c149_1 : PLift (root 149 2 1 14 = true) := ⟨by decide +kernel⟩
def c149_15 : PLift (root 149 2 15 8 = true) := ⟨by decide +kernel⟩
def c149_23 : PLift (root 149 2 23 8 = true) := ⟨by decide +kernel⟩
def c149_31 : PLift (root 149 2 31 9 = true) := ⟨by decide +kernel⟩
def c149_40 : PLift (root 149 2 40 14 = true) := ⟨by decide +kernel⟩
def c149_54 : PLift (root 149 2 54 16 = true) := ⟨by decide +kernel⟩
def c149_70 : PLift (root 149 2 70 5 = true) := ⟨by decide +kernel⟩
theorem s149 : Sieve 149 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨1, 14, by omega, by omega, c149_1.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨15, 8, by omega, by omega, c149_15.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨23, 8, by omega, by omega, c149_23.down⟩
    rcases Nat.lt_or_ge x 40 with h | h
    · exact ⟨31, 9, by omega, by omega, c149_31.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨40, 14, by omega, by omega, c149_40.down⟩
    rcases Nat.lt_or_ge x 70 with h | h
    · exact ⟨54, 16, by omega, by omega, c149_54.down⟩
    exact ⟨70, 5, by omega, by omega, c149_70.down⟩)

def c151_1 : PLift (root 151 6 1 14 = true) := ⟨by decide +kernel⟩
def c151_15 : PLift (root 151 6 15 8 = true) := ⟨by decide +kernel⟩
def c151_23 : PLift (root 151 6 23 8 = true) := ⟨by decide +kernel⟩
def c151_31 : PLift (root 151 6 31 9 = true) := ⟨by decide +kernel⟩
def c151_40 : PLift (root 151 6 40 15 = true) := ⟨by decide +kernel⟩
def c151_55 : PLift (root 151 6 55 16 = true) := ⟨by decide +kernel⟩
def c151_71 : PLift (root 151 6 71 5 = true) := ⟨by decide +kernel⟩
theorem s151 : Sieve 151 := sieve_of_cover (g := 6) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨1, 14, by omega, by omega, c151_1.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨15, 8, by omega, by omega, c151_15.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨23, 8, by omega, by omega, c151_23.down⟩
    rcases Nat.lt_or_ge x 40 with h | h
    · exact ⟨31, 9, by omega, by omega, c151_31.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨40, 15, by omega, by omega, c151_40.down⟩
    rcases Nat.lt_or_ge x 71 with h | h
    · exact ⟨55, 16, by omega, by omega, c151_55.down⟩
    exact ⟨71, 5, by omega, by omega, c151_71.down⟩)

def c157_1 : PLift (root 157 5 1 7 = true) := ⟨by decide +kernel⟩
def c157_8 : PLift (root 157 5 8 7 = true) := ⟨by decide +kernel⟩
def c157_15 : PLift (root 157 5 15 8 = true) := ⟨by decide +kernel⟩
def c157_23 : PLift (root 157 5 23 8 = true) := ⟨by decide +kernel⟩
def c157_31 : PLift (root 157 5 31 8 = true) := ⟨by decide +kernel⟩
def c157_39 : PLift (root 157 5 39 8 = true) := ⟨by decide +kernel⟩
def c157_47 : PLift (root 157 5 47 8 = true) := ⟨by decide +kernel⟩
def c157_55 : PLift (root 157 5 55 15 = true) := ⟨by decide +kernel⟩
def c157_70 : PLift (root 157 5 70 9 = true) := ⟨by decide +kernel⟩
theorem s157 : Sieve 157 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 8 with h | h
    · exact ⟨1, 7, by omega, by omega, c157_1.down⟩
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨8, 7, by omega, by omega, c157_8.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨15, 8, by omega, by omega, c157_15.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨23, 8, by omega, by omega, c157_23.down⟩
    rcases Nat.lt_or_ge x 39 with h | h
    · exact ⟨31, 8, by omega, by omega, c157_31.down⟩
    rcases Nat.lt_or_ge x 47 with h | h
    · exact ⟨39, 8, by omega, by omega, c157_39.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨47, 8, by omega, by omega, c157_47.down⟩
    rcases Nat.lt_or_ge x 70 with h | h
    · exact ⟨55, 15, by omega, by omega, c157_55.down⟩
    exact ⟨70, 9, by omega, by omega, c157_70.down⟩)

def c163_1 : PLift (root 163 2 1 7 = true) := ⟨by decide +kernel⟩
def c163_8 : PLift (root 163 2 8 7 = true) := ⟨by decide +kernel⟩
def c163_15 : PLift (root 163 2 15 1 = true) := ⟨by decide +kernel⟩
def c163_16 : PLift (root 163 2 16 7 = true) := ⟨by decide +kernel⟩
def c163_23 : PLift (root 163 2 23 1 = true) := ⟨by decide +kernel⟩
def c163_24 : PLift (root 163 2 24 7 = true) := ⟨by decide +kernel⟩
def c163_31 : PLift (root 163 2 31 1 = true) := ⟨by decide +kernel⟩
def c163_32 : PLift (root 163 2 32 6 = true) := ⟨by decide +kernel⟩
def c163_38 : PLift (root 163 2 38 1 = true) := ⟨by decide +kernel⟩
def c163_39 : PLift (root 163 2 39 8 = true) := ⟨by decide +kernel⟩
def c163_47 : PLift (root 163 2 47 8 = true) := ⟨by decide +kernel⟩
def c163_55 : PLift (root 163 2 55 8 = true) := ⟨by decide +kernel⟩
def c163_63 : PLift (root 163 2 63 7 = true) := ⟨by decide +kernel⟩
def c163_70 : PLift (root 163 2 70 8 = true) := ⟨by decide +kernel⟩
def c163_78 : PLift (root 163 2 78 4 = true) := ⟨by decide +kernel⟩
theorem s163 : Sieve 163 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 8 with h | h
    · exact ⟨1, 7, by omega, by omega, c163_1.down⟩
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨8, 7, by omega, by omega, c163_8.down⟩
    rcases Nat.lt_or_ge x 16 with h | h
    · exact ⟨15, 1, by omega, by omega, c163_15.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨16, 7, by omega, by omega, c163_16.down⟩
    rcases Nat.lt_or_ge x 24 with h | h
    · exact ⟨23, 1, by omega, by omega, c163_23.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨24, 7, by omega, by omega, c163_24.down⟩
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨31, 1, by omega, by omega, c163_31.down⟩
    rcases Nat.lt_or_ge x 38 with h | h
    · exact ⟨32, 6, by omega, by omega, c163_32.down⟩
    rcases Nat.lt_or_ge x 39 with h | h
    · exact ⟨38, 1, by omega, by omega, c163_38.down⟩
    rcases Nat.lt_or_ge x 47 with h | h
    · exact ⟨39, 8, by omega, by omega, c163_39.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨47, 8, by omega, by omega, c163_47.down⟩
    rcases Nat.lt_or_ge x 63 with h | h
    · exact ⟨55, 8, by omega, by omega, c163_55.down⟩
    rcases Nat.lt_or_ge x 70 with h | h
    · exact ⟨63, 7, by omega, by omega, c163_63.down⟩
    rcases Nat.lt_or_ge x 78 with h | h
    · exact ⟨70, 8, by omega, by omega, c163_70.down⟩
    exact ⟨78, 4, by omega, by omega, c163_78.down⟩)

theorem allSieves : ∀ p ∈ PL, Sieve p := by
  intro p hp
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [s31, s37, s43, s47, s53, s59, s61, s67, s71, s73, s79, s83, s89, s97, s101, s103, s107, s109, s113, s127, s131, s137, s139, s149, s151, s157, s163]

end LR8

theorem OMA.solution :
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro m hm5 hm7 w hpos hmono hgcd herase hsieve hsum
  obtain rfl | rfl | rfl : m = 5 ∨ m = 6 ∨ m = 7 := by omega
  · exact LRC5.solve_k5 w hpos herase hsieve hsum
  · by_cases h7 : (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)).card ≤ 2
    · exact BarajasSerra7.solve_k6 w hpos hgcd (hsieve 7 (by decide) (by decide)) h7
    · exact SevenFilter.six_of_three_mult_seven w hpos herase (by omega)
  · exact LR8.main_of_sieves LR8.allSieves w hpos herase hsieve hsum
