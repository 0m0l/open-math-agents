import OMAReductions.R_oeis_a128276_R1
import Mathlib

/-! For every product `a b c r q ≤ 2 * 10 ^ 9` of five increasing odd primes other than
`(a, b, c) = (3, 5, 7)` a small prime divides `d + e` for some divisor pair of `2 a b c r q`.
A kernel computation sieves the primes `q` and clears, for each modulus `t`, the residue
classes covered by the divisor pairs of `2 a b c r`; the search is split into chunks. -/

/-- Comb with `2 ^ k` teeth of period `t`, built by doubling. -/
def a128276h2_comb (t k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun i c => Nat.add c (Nat.shiftLeft c (Nat.mul t (Nat.pow 2 i)))) k

/-- Bit mask of the residues `y * (product of a sublist of ws) mod t`. -/
def a128276h2_rm (t : ℕ) : List ℕ → ℕ → ℕ
  | [], y => Nat.shiftLeft 1 y
  | w :: ws, y => Nat.lor (a128276h2_rm t ws y) (a128276h2_rm t ws (Nat.mod (Nat.mul y w) t))

/-- The same mask for five factors, unfolded. -/
def a128276h2_rm5 (t w1 w2 w3 w4 w5 y : ℕ) : ℕ :=
  (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 y) (Nat.shiftLeft 1 (Nat.mod (Nat.mul y w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul y w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w4) t) w5) t)))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul y w3) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w3) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w3) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w3) t) w4) t) w5) t))))) (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul y w2) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w4) t) w5) t)))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w3) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w3) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w3) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w3) t) w4) t) w5) t)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul y w1) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w4) t) w5) t)))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w3) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w3) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w3) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w3) t) w4) t) w5) t))))) (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w4) t) w5) t)))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w3) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w3) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w3) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w3) t) w4) t) w5) t)))))))

def a128276h2_sq (p t : ℕ) : ℕ := Nat.mod (Nat.mul p p) t

/-- Clear from `cand` every residue class mod `t` covered by a divisor pair of `N`. -/
def a128276h2_step (cand Q t a b c r N : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod N t) (Nat.sub t 2)) t) (Nat.mod N t)) t) 1)
    (Nat.xor cand (Nat.land cand (Nat.mul (a128276h2_comb t (Nat.succ (Nat.log2 (Nat.div Q t))))
      (a128276h2_rm5 t (Nat.mod 4 t) (a128276h2_sq a t) (a128276h2_sq b t) (a128276h2_sq c t) (a128276h2_sq r t)
        (Nat.mod (Nat.sub t (Nat.mod (Nat.pow (Nat.mod N t) (Nat.sub t 2)) t)) t)))))
    cand

/-- Run `step` over the moduli `ts` until no candidate is left. -/
noncomputable def a128276h2_loopT (Q a b c r N : ℕ) (ts : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun cand => Nat.beq cand 0)
    (fun t _ ih cand => Nat.beq cand 0 || ih (a128276h2_step cand Q t a b c r N)) ts

def a128276h2_T : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]

def a128276h2_L : ℕ := 932401

def a128276h2_sp : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953]

/-- Bits `lo, ..., hi - 1`. -/
def a128276h2_mask (lo hi : ℕ) : ℕ := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub hi lo)) 1) lo

def a128276h2_sieveStep (acc p : ℕ) : ℕ :=
  Nat.xor acc (Nat.land acc
    (Nat.shiftLeft (a128276h2_comb p (Nat.succ (Nat.log2 (Nat.div a128276h2_L p)))) (Nat.mul 2 p)))

/-- Every prime up to `L` is a bit of `S`. -/
def a128276h2_S : ℕ := List.foldl a128276h2_sieveStep (a128276h2_mask 2 (Nat.succ a128276h2_L)) a128276h2_sp

def a128276h2_SB : ℕ := Nat.land a128276h2_S (a128276h2_mask 0 4401)

/-- All primes `q` with `r < q` and `a * b * c * r * q ≤ 2 * 10 ^ 9` are covered. -/
noncomputable def a128276h2_pre (a b c r : ℕ) : Bool :=
  Nat.blt 52441 (Nat.mul (Nat.mul 8 (Nat.mul (Nat.mul (Nat.mul a b) c) r)) (Nat.succ r)) &&
  Nat.ble (Nat.div 2000000000 (Nat.mul (Nat.mul (Nat.mul a b) c) r)) a128276h2_L &&
    a128276h2_loopT (Nat.div 2000000000 (Nat.mul (Nat.mul (Nat.mul a b) c) r)) a b c r
      (Nat.mul 2 (Nat.mul (Nat.mul (Nat.mul a b) c) r)) a128276h2_T
      (Nat.land a128276h2_S (a128276h2_mask (Nat.succ r)
        (Nat.succ (Nat.div 2000000000 (Nat.mul (Nat.mul (Nat.mul a b) c) r)))))

/-- Scan `x, x + 1, ...` until `stop` holds, requiring `f` on the way. -/
def a128276h2_up (stop f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun x => stop x)
    (fun _ ih x => stop x || (f x && ih (Nat.succ x))) fuel

noncomputable def a128276h2_rloop (a b c r0 r1 : ℕ) : Bool :=
  a128276h2_up (fun r => Nat.blt 2000000000 (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) c) r) (Nat.succ r)) ||
      Nat.ble r1 r)
    (fun r => Nat.ble r 4400 && (!(Nat.testBit a128276h2_SB r) || a128276h2_pre a b c r)) 5000 r0

noncomputable def a128276h2_cloop (a b c0 c1 : ℕ) : Bool :=
  a128276h2_up (fun c => Nat.blt 2000000000
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) c) (Nat.succ c)) (Nat.succ (Nat.succ c))) || Nat.ble c1 c)
    (fun c => Nat.ble c 4400 && (!(Nat.testBit a128276h2_SB c) || (Nat.beq a 3 && Nat.beq b 5 && Nat.beq c 7) ||
      a128276h2_rloop a b c (Nat.succ c) 100000)) 5000 (max (Nat.succ b) c0)

noncomputable def a128276h2_bloop (a b0 b1 c0 c1 : ℕ) : Bool :=
  a128276h2_up (fun b => Nat.blt 2000000000
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) (Nat.succ b)) (Nat.succ (Nat.succ b)))
        (Nat.succ (Nat.succ (Nat.succ b)))) || Nat.ble b1 b)
    (fun b => Nat.ble b 4400 && (!(Nat.testBit a128276h2_SB b) || a128276h2_cloop a b c0 c1)) 5000 (max (Nat.succ a) b0)

noncomputable def a128276h2_aloop (a0 a1 b0 b1 c0 c1 : ℕ) : Bool :=
  a128276h2_up (fun a => Nat.blt 2000000000
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul a (Nat.succ a)) (Nat.succ (Nat.succ a)))
        (Nat.succ (Nat.succ (Nat.succ a)))) (Nat.succ (Nat.succ (Nat.succ (Nat.succ a))))) ||
      Nat.ble a1 a)
    (fun a => Nat.ble a 4400 && (!(Nat.testBit a128276h2_SB a) || a128276h2_bloop a b0 b1 c0 c1)) 5000 a0

theorem a128276h2_comb_succ (t k : ℕ) :
    a128276h2_comb t (k + 1) = 2 ^ (t * 2 ^ k) * a128276h2_comb t k + a128276h2_comb t k := by
  show Nat.add (a128276h2_comb t k) (Nat.shiftLeft (a128276h2_comb t k) (Nat.mul t (Nat.pow 2 k))) = _
  rw [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_eq, Nat.pow_eq]
  ring

theorem a128276h2_comb_geom (t : ℕ) : ∀ k, a128276h2_comb t k * (2 ^ t - 1) + 1 = 2 ^ (t * 2 ^ k) := by
  intro k
  induction k with
  | zero =>
    show 1 * (2 ^ t - 1) + 1 = 2 ^ (t * 2 ^ 0)
    rw [pow_zero, mul_one, one_mul, Nat.sub_add_cancel Nat.one_le_two_pow]
  | succ k ih =>
    rw [a128276h2_comb_succ]
    have e : t * 2 ^ (k + 1) = t * 2 ^ k + t * 2 ^ k := by rw [pow_succ]; ring
    rw [e, pow_add]
    calc (2 ^ (t * 2 ^ k) * a128276h2_comb t k + a128276h2_comb t k) * (2 ^ t - 1) + 1
        = 2 ^ (t * 2 ^ k) * (a128276h2_comb t k * (2 ^ t - 1)) + (a128276h2_comb t k * (2 ^ t - 1) + 1) := by ring
      _ = 2 ^ (t * 2 ^ k) * (a128276h2_comb t k * (2 ^ t - 1)) + 2 ^ (t * 2 ^ k) := by rw [ih]
      _ = 2 ^ (t * 2 ^ k) * (a128276h2_comb t k * (2 ^ t - 1) + 1) := by ring
      _ = 2 ^ (t * 2 ^ k) * 2 ^ (t * 2 ^ k) := by rw [ih]

theorem a128276h2_comb_bit (t R : ℕ) (ht : 0 < t) (hR : R < 2 ^ t) :
    ∀ k j, (a128276h2_comb t k * R).testBit j = true → R.testBit (j % t) = true := by
  intro k
  induction k with
  | zero =>
    intro j h
    have h0 : a128276h2_comb t 0 = 1 := rfl
    rw [h0, one_mul] at h
    have hj : j < t := by
      by_contra hj
      have hlt : R < 2 ^ j := lt_of_lt_of_le hR (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at h
      exact absurd h (by decide)
    rwa [Nat.mod_eq_of_lt hj]
  | succ k ih =>
    intro j h
    have hlt : a128276h2_comb t k * R < 2 ^ (t * 2 ^ k) := by
      have g := a128276h2_comb_geom t k
      have : a128276h2_comb t k * R ≤ a128276h2_comb t k * (2 ^ t - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    rw [a128276h2_comb_succ, add_mul, mul_assoc, Nat.testBit_two_pow_mul_add _ hlt] at h
    split_ifs at h with hj
    · exact ih j h
    · have := ih _ h
      rwa [Nat.sub_mul_mod (by omega)] at this

theorem a128276h2_rm_lt (t : ℕ) (ht : 0 < t) : ∀ (ws : List ℕ) (y : ℕ), y < t → a128276h2_rm t ws y < 2 ^ t := by
  intro ws
  induction ws with
  | nil =>
    intro y hy
    show Nat.shiftLeft 1 y < 2 ^ t
    rw [Nat.shiftLeft_eq', Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by norm_num) hy
  | cons w ws ih =>
    intro y hy
    show Nat.lor (a128276h2_rm t ws y) (a128276h2_rm t ws (Nat.mod (Nat.mul y w) t)) < 2 ^ t
    rw [Nat.lor_eq]
    exact Nat.or_lt_two_pow (ih y hy) (ih _ (Nat.mod_lt _ ht))

theorem a128276h2_rm_sound (t u : ℕ) : ∀ (ps : List ℕ) (y d0 e0 j : ℕ),
    ((y : ZMod t) = -((u : ZMod t) * e0 * e0)) →
    (a128276h2_rm t (ps.map (fun p => Nat.mod (Nat.mul p p) t)) y).testBit j = true →
    ∃ d e : ℕ, d * e = d0 * e0 * ps.prod ∧ ((j : ZMod t) = -((u : ZMod t) * e * e)) := by
  intro ps
  induction ps with
  | nil =>
    intro y d0 e0 j hy h
    have h' : (Nat.shiftLeft 1 y).testBit j = true := h
    rw [Nat.shiftLeft_eq', Nat.testBit_shiftLeft] at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h'
    have hj : j = y := by omega
    exact ⟨d0, e0, by simp, by rw [hj]; exact hy⟩
  | cons p ps ih =>
    intro y d0 e0 j hy h
    have h' : (Nat.lor (a128276h2_rm t (ps.map (fun p => Nat.mod (Nat.mul p p) t)) y)
        (a128276h2_rm t (ps.map (fun p => Nat.mod (Nat.mul p p) t))
          (Nat.mod (Nat.mul y (Nat.mod (Nat.mul p p) t)) t))).testBit j = true := h
    rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · obtain ⟨d, e, hde, hj⟩ := ih y (d0 * p) e0 j hy h'
      exact ⟨d, e, by rw [hde, List.prod_cons]; ring, hj⟩
    · have hy' : ((Nat.mod (Nat.mul y (Nat.mod (Nat.mul p p) t)) t : ℕ) : ZMod t)
          = -((u : ZMod t) * (e0 * p : ℕ) * (e0 * p : ℕ)) := by
        show (((y * (p * p % t)) % t : ℕ) : ZMod t) = _
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, hy]
        push_cast
        ring
      obtain ⟨d, e, hde, hj⟩ := ih _ d0 (e0 * p) j hy' h'
      exact ⟨d, e, by rw [hde, List.prod_cons]; ring, hj⟩

theorem a128276h2_rm5_eq (t w1 w2 w3 w4 w5 y : ℕ) :
    a128276h2_rm5 t w1 w2 w3 w4 w5 y = a128276h2_rm t [w1, w2, w3, w4, w5] y := rfl

theorem a128276h2_step_sound (cand Q t a b c r N j : ℕ) (ht : 0 < t)
    (hN : N = 2 * (a * (b * (c * r))))
    (h1 : cand.testBit j = true) (h2 : (a128276h2_step cand Q t a b c r N).testBit j = false) :
    ∃ d e : ℕ, d * e = N ∧ t ∣ d * j + e := by
  unfold a128276h2_step at h2
  generalize hu : Nat.mod (Nat.pow (Nat.mod N t) (Nat.sub t 2)) t = u at h2
  cases hb : Nat.beq (Nat.mod (Nat.mul u (Nat.mod N t)) t) 1 with
  | false =>
    rw [hb] at h2
    rw [cond_false] at h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  | true =>
    rw [hb, cond_true] at h2
    have hut : u < t := by rw [← hu]; exact Nat.mod_lt _ ht
    have huN : (u : ZMod t) * (N : ZMod t) = 1 := by
      have e1 : (u * (N % t)) % t = 1 := Nat.eq_of_beq_eq_true hb
      have e2 := congrArg (Nat.cast : ℕ → ZMod t) e1
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_one] at e2
      exact e2
    rw [Nat.xor_eq, Nat.land_eq, Nat.testBit_xor, Nat.testBit_and, h1] at h2
    simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_false'] at h2
    rw [Nat.mul_eq, a128276h2_rm5_eq] at h2
    have hy0 : Nat.mod (Nat.sub t u) t < t := Nat.mod_lt _ ht
    have hRlt := a128276h2_rm_lt t ht [Nat.mod 4 t, a128276h2_sq a t, a128276h2_sq b t, a128276h2_sq c t, a128276h2_sq r t] _ hy0
    have hR := a128276h2_comb_bit t _ ht hRlt _ j h2
    have hlist : [Nat.mod 4 t, a128276h2_sq a t, a128276h2_sq b t, a128276h2_sq c t, a128276h2_sq r t]
        = [2, a, b, c, r].map (fun p => Nat.mod (Nat.mul p p) t) := rfl
    rw [hlist] at hR
    have hy : ((Nat.mod (Nat.sub t u) t : ℕ) : ZMod t) = -((u : ZMod t) * (1 : ℕ) * (1 : ℕ)) := by
      show (((t - u) % t : ℕ) : ZMod t) = _
      rw [ZMod.natCast_mod, Nat.cast_sub hut.le, ZMod.natCast_self]
      push_cast
      ring
    obtain ⟨d, e, hde, hj⟩ := a128276h2_rm_sound t u [2, a, b, c, r] _ 1 1 (j % t) hy hR
    refine ⟨d, e, ?_, ?_⟩
    · rw [hde, hN]; simp only [List.prod_cons, List.prod_nil]; ring
    · rw [← ZMod.natCast_eq_zero_iff]
      rw [ZMod.natCast_mod] at hj
      have hN' : ((d * e : ℕ) : ZMod t) = (N : ZMod t) := by
        rw [hde, hN]; simp only [List.prod_cons, List.prod_nil]; ring_nf
      push_cast at hN' ⊢
      rw [hj]
      linear_combination (-(e : ZMod t)) * huN - (u : ZMod t) * (e : ZMod t) * hN'

theorem a128276h2_loopT_sound (Q a b c r N : ℕ) (hN : N = 2 * (a * (b * (c * r)))) :
    ∀ (ts : List ℕ) (cand : ℕ), (∀ t ∈ ts, 0 < t) → a128276h2_loopT Q a b c r N ts cand = true →
    ∀ j, cand.testBit j = true → ∃ t ∈ ts, ∃ d e : ℕ, d * e = N ∧ t ∣ d * j + e := by
  intro ts
  induction ts with
  | nil =>
    intro cand _ h j hj
    have h' : Nat.beq cand 0 = true := h
    rw [Nat.eq_of_beq_eq_true h', Nat.zero_testBit] at hj
    exact absurd hj (by decide)
  | cons t ts ih =>
    intro cand hpos h j hj
    have h' : (Nat.beq cand 0 || a128276h2_loopT Q a b c r N ts (a128276h2_step cand Q t a b c r N)) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · rw [Nat.eq_of_beq_eq_true h', Nat.zero_testBit] at hj
      exact absurd hj (by decide)
    · cases hs : (a128276h2_step cand Q t a b c r N).testBit j with
      | false =>
        exact ⟨t, (by simp), a128276h2_step_sound cand Q t a b c r N j
          (hpos t ((by simp))) hN hj hs⟩
      | true =>
        obtain ⟨t', ht', hc⟩ := ih _ (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) h' j hs
        exact ⟨t', List.mem_cons_of_mem _ ht', hc⟩

theorem a128276h2_mask_bit (lo hi j : ℕ) (h1 : lo ≤ j) (h2 : j < hi) :
    (a128276h2_mask lo hi).testBit j = true := by
  show (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub hi lo)) 1) lo).testBit j = true
  simp only [Nat.shiftLeft_eq', Nat.sub_eq, Nat.one_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem a128276h2_sieveStep_keep (acc p q : ℕ) (hp : 2 ≤ p) (hq : q.Prime) (h : acc.testBit q = true) :
    (a128276h2_sieveStep acc p).testBit q = true := by
  have e : a128276h2_sieveStep acc p = acc ^^^ (acc &&&
      ((a128276h2_comb p (Nat.succ (Nat.log2 (Nat.div a128276h2_L p))) * 1) <<< (2 * p))) := by
    rw [mul_one]; rfl
  have hbit : (((a128276h2_comb p (Nat.succ (Nat.log2 (Nat.div a128276h2_L p))) * 1) <<< (2 * p)).testBit q)
      = false := by
    rw [Nat.testBit_shiftLeft]
    by_cases hq2 : 2 * p ≤ q
    · cases hb : (a128276h2_comb p (Nat.succ (Nat.log2 (Nat.div a128276h2_L p))) * 1).testBit (q - 2 * p) with
      | false => simp
      | true =>
        exfalso
        have h1 := a128276h2_comb_bit p 1 (by omega) (Nat.one_lt_two_pow (by omega)) _ _ hb
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
        have hdvd : p ∣ q := by
          have h5 : p ∣ q - 2 * p := Nat.dvd_of_mod_eq_zero h1
          have h3 : q = (q - 2 * p) + p * 2 := by omega
          rw [h3]; exact dvd_add h5 (dvd_mul_right p 2)
        rcases (Nat.dvd_prime hq).mp hdvd with h4 | h4 <;> omega
    · simp [hq2]
  rw [e, Nat.testBit_xor, Nat.testBit_and, h, hbit]
  rfl

theorem a128276h2_sieve_fold (q : ℕ) (hq : q.Prime) : ∀ (l : List ℕ) (acc : ℕ), (∀ p ∈ l, 2 ≤ p) →
    acc.testBit q = true → (l.foldl a128276h2_sieveStep acc).testBit q = true := by
  intro l
  induction l with
  | nil => intro acc _ h; exact h
  | cons p l ih =>
    intro acc hl h
    exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (a128276h2_sieveStep_keep acc p q (hl p ((by simp))) hq h)

set_option maxRecDepth 100000 in
theorem a128276h2_sp_ge : ∀ p ∈ a128276h2_sp, 2 ≤ p := by decide +kernel

theorem a128276h2_S_prime (q : ℕ) (hq : q.Prime) (hqL : q ≤ a128276h2_L) : a128276h2_S.testBit q = true := by
  unfold a128276h2_S
  exact a128276h2_sieve_fold q hq a128276h2_sp _ a128276h2_sp_ge (a128276h2_mask_bit 2 _ q hq.two_le (Nat.lt_succ_of_le hqL))

theorem a128276h2_SB_prime (q : ℕ) (hq : q.Prime) (hq4 : q ≤ 4400) : a128276h2_SB.testBit q = true := by
  unfold a128276h2_SB
  rw [Nat.land_eq, Nat.testBit_and, a128276h2_S_prime q hq (by unfold a128276h2_L; omega),
    a128276h2_mask_bit 0 4401 q (Nat.zero_le _) (by omega)]
  rfl

theorem a128276h2_T_bounds : ∀ t ∈ a128276h2_T, 3 ≤ t ∧ t ≤ 229 := by decide +kernel

theorem a128276h2_amgm (x y : ℕ) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have hxy : ((4 * (x * y) : ℕ) : ℤ) ≤ (((x + y) * (x + y) : ℕ) : ℤ) := by
    push_cast
    nlinarith [sq_nonneg ((x : ℤ) - y)]
  exact_mod_cast hxy

theorem a128276h2_pre_sound (a b c r q : ℕ) (hq : q.Prime) (hrq : r < q)
    (hb : a * b * c * r * q ≤ 2000000000) (h : a128276h2_pre a b c r = true) :
    ∃ d e t : ℕ, d * e = 2 * (a * b * c * r * q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d + e ∧ t ∣ d + e := by
  have h' : (Nat.blt 52441 (8 * (a * b * c * r) * (r + 1)) &&
      Nat.ble (2000000000 / (a * b * c * r)) a128276h2_L &&
      a128276h2_loopT (2000000000 / (a * b * c * r)) a b c r (2 * (a * b * c * r)) a128276h2_T
        (Nat.land a128276h2_S (a128276h2_mask (r + 1) (2000000000 / (a * b * c * r) + 1)))) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h'
  obtain ⟨⟨hbig, hQL⟩, hloop⟩ := h'
  set m := a * b * c * r with hm
  have hmq : m * q ≤ 2000000000 := hb
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hbig; omega
    · exact h0
  have hqQ : q ≤ 2000000000 / m := (Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm]; exact hmq)
  have hbit : (Nat.land a128276h2_S (a128276h2_mask (r + 1) (2000000000 / m + 1))).testBit q = true := by
    rw [Nat.land_eq, Nat.testBit_and, a128276h2_S_prime q hq (le_trans hqQ hQL),
      a128276h2_mask_bit _ _ q (by omega) (by omega)]
    rfl
  obtain ⟨t, htT, d, e, hde, hdvd⟩ := a128276h2_loopT_sound _ a b c r (2 * m) (by rw [hm]; ring) a128276h2_T _
    (fun t ht => by have := (a128276h2_T_bounds t ht).1; omega) hloop q hbit
  have htb := a128276h2_T_bounds t htT
  refine ⟨d * q, e, t, by rw [show d * q * e = d * e * q by ring, hde]; ring, by omega, htb.2,
    ?_, hdvd⟩
  have hprod : d * q * e = 2 * m * q := by rw [show d * q * e = d * e * q by ring, hde]
  have h8 : 52441 < 8 * m * q := lt_of_lt_of_le hbig (Nat.mul_le_mul_left _ (by omega))
  by_contra hcon
  push Not at hcon
  have hsq : (d * q + e) * (d * q + e) ≤ 229 * 229 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4' := a128276h2_amgm (d * q) e
  rw [hprod] at h4'
  linarith

theorem a128276h2_up_sound (stop f : ℕ → Bool) (hmono : ∀ x y, x ≤ y → stop x = true → stop y = true) :
    ∀ (fuel x : ℕ), a128276h2_up stop f fuel x = true → ∀ y, x ≤ y → stop y = false → f y = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h y hxy hy
    have h' : stop x = true := h
    rw [hmono x y hxy h'] at hy
    exact absurd hy (by decide)
  | succ n ih =>
    intro x h y hxy hy
    have h' : (stop x || (f x && a128276h2_up stop f n (Nat.succ x))) = true := h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with h' | ⟨hf, hu⟩
    · rw [hmono x y hxy h'] at hy
      exact absurd hy (by decide)
    · rcases Nat.eq_or_lt_of_le hxy with hxy | hxy
      · rw [← hxy]; exact hf
      · exact ih _ hu y hxy hy

theorem a128276h2_rstop_mono (a b c r1 : ℕ) : ∀ x y, x ≤ y →
    (fun r => Nat.blt 2000000000 (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) c) r) (Nat.succ r)) ||
      Nat.ble r1 r) x = true →
    (fun r => Nat.blt 2000000000 (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) c) r) (Nat.succ r)) ||
      Nat.ble r1 r) y = true := by
  intro x y hxy hx
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq, Nat.succ_eq_add_one] at hx ⊢
  have : a * b * c * x * (x + 1) ≤ a * b * c * y * (y + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hxy) (by omega)
  omega

theorem a128276h2_rloop_sound (a b c r0 r1 r q : ℕ) (h : a128276h2_rloop a b c r0 r1 = true) (hr : r.Prime)
    (hq : q.Prime) (h0 : r0 ≤ r) (h1 : r < r1) (hrq : r < q) (hb : a * b * c * r * q ≤ 2000000000) :
    ∃ d e t : ℕ, d * e = 2 * (a * b * c * r * q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d + e ∧ t ∣ d + e := by
  have hstop : (fun r => Nat.blt 2000000000
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) c) r) (Nat.succ r)) || Nat.ble r1 r) r = false := by
    rw [Bool.eq_false_iff]
    intro hc
    simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq, Nat.succ_eq_add_one] at hc
    have : a * b * c * r * (r + 1) ≤ a * b * c * r * q := Nat.mul_le_mul_left _ hrq
    omega
  have hf := a128276h2_up_sound _ _ (a128276h2_rstop_mono a b c r1) 5000 r0 h r h0 hstop
  have hf' : (Nat.ble r 4400 && (!(Nat.testBit a128276h2_SB r) || a128276h2_pre a b c r)) = true := hf
  simp only [Bool.and_eq_true, Nat.ble_eq] at hf'
  obtain ⟨hr4, hf'⟩ := hf'
  rw [a128276h2_SB_prime r hr hr4] at hf'
  exact a128276h2_pre_sound a b c r q hq hrq hb hf'

theorem a128276h2_gstop_mono (g : ℕ → ℕ) (hg : ∀ x y, x ≤ y → g x ≤ g y) (h1 : ℕ) : ∀ x y, x ≤ y →
    (fun x => Nat.blt 2000000000 (g x) || Nat.ble h1 x) x = true →
    (fun x => Nat.blt 2000000000 (g x) || Nat.ble h1 x) y = true := by
  intro x y hxy hx
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hx ⊢
  have := hg x y hxy
  omega

theorem a128276h2_small (k x y : ℕ) (hk : 0 < k) (hxy : x < y) (h : k * x * y ≤ 2000000000) :
    x < 100000 := by
  by_contra hc
  have h1 : x * y ≤ k * x * y := by
    calc x * y = 1 * x * y := by ring
      _ ≤ k * x * y := Nat.mul_le_mul (Nat.mul_le_mul hk le_rfl) le_rfl
  have h2 : 100000 * 100000 ≤ x * y := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem a128276h2_cloop_sound (a b c0 c1 c r q : ℕ) (h : a128276h2_cloop a b c0 c1 = true) (ha : 0 < a)
    (hab : a < b) (hc : c.Prime)
    (hr : r.Prime) (hq : q.Prime) (hbc : b < c) (h0 : c0 ≤ c) (h1 : c < c1) (hcr : c < r) (hrq : r < q)
    (hne : ¬ (a = 3 ∧ b = 5 ∧ c = 7)) (hb : a * b * c * r * q ≤ 2000000000) :
    ∃ d e t : ℕ, d * e = 2 * (a * b * c * r * q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d + e ∧ t ∣ d + e := by
  have hmono := a128276h2_gstop_mono
    (fun c => Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) c) (Nat.succ c)) (Nat.succ (Nat.succ c)))
    (by
      intro x y hxy
      simp only [Nat.mul_eq, Nat.succ_eq_add_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hxy) (by omega)) (by omega)) c1
  have hstop : (fun x => Nat.blt 2000000000
      ((fun c => Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) c) (Nat.succ c)) (Nat.succ (Nat.succ c))) x)
      || Nat.ble c1 x) c = false := by
    rw [Bool.eq_false_iff]
    intro hcon
    simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq, Nat.succ_eq_add_one] at hcon
    have : a * b * c * (c + 1) * (c + 1 + 1) ≤ a * b * c * r * q :=
      Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
    omega
  have hf := a128276h2_up_sound _ _ hmono 5000 _ h c (max_le (by omega) h0) hstop
  have hf' : (Nat.ble c 4400 && (!(Nat.testBit a128276h2_SB c) || (Nat.beq a 3 && Nat.beq b 5 && Nat.beq c 7) ||
      a128276h2_rloop a b c (Nat.succ c) 100000)) = true := hf
  simp only [Bool.and_eq_true, Nat.ble_eq] at hf'
  obtain ⟨hc4, hf'⟩ := hf'
  rw [a128276h2_SB_prime c hc hc4] at hf'
  have hskip : (Nat.beq a 3 && Nat.beq b 5 && Nat.beq c 7) = false := by
    rw [Bool.eq_false_iff]
    intro hcon
    simp only [Bool.and_eq_true, Nat.beq_eq] at hcon
    exact hne ⟨hcon.1.1, hcon.1.2, hcon.2⟩
  rw [hskip] at hf'
  simp only [Bool.not_true, Bool.false_or] at hf'
  have hk : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  exact a128276h2_rloop_sound a b c (Nat.succ c) 100000 r q hf' hr hq hcr
    (a128276h2_small (a * b * c) r q hk hrq hb) hrq hb

theorem a128276h2_bloop_sound (a b0 b1 c0 c1 b c r q : ℕ) (h : a128276h2_bloop a b0 b1 c0 c1 = true) (ha : 0 < a)
    (hb' : b.Prime) (hc : c.Prime) (hr : r.Prime) (hq : q.Prime) (hab : a < b) (h0 : b0 ≤ b)
    (h1 : b < b1) (hc0 : c0 ≤ c) (hc1 : c < c1) (hbc : b < c) (hcr : c < r) (hrq : r < q)
    (hne : ¬ (a = 3 ∧ b = 5 ∧ c = 7)) (hb : a * b * c * r * q ≤ 2000000000) :
    ∃ d e t : ℕ, d * e = 2 * (a * b * c * r * q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d + e ∧ t ∣ d + e := by
  have hmono := a128276h2_gstop_mono
    (fun b => Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) (Nat.succ b)) (Nat.succ (Nat.succ b)))
        (Nat.succ (Nat.succ (Nat.succ b))))
    (by
      intro x y hxy
      simp only [Nat.mul_eq, Nat.succ_eq_add_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hxy) (by omega))
        (by omega)) (by omega)) b1
  have hstop : (fun x => Nat.blt 2000000000
      ((fun b => Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) (Nat.succ b)) (Nat.succ (Nat.succ b)))
        (Nat.succ (Nat.succ (Nat.succ b)))) x) || Nat.ble b1 x) b = false := by
    have hle : Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) (Nat.succ b)) (Nat.succ (Nat.succ b)))
        (Nat.succ (Nat.succ (Nat.succ b))) ≤ a * b * c * r * q :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)
    dsimp only
    rw [Bool.or_eq_false_iff]
    constructor
    · rw [Bool.eq_false_iff]
      intro hc
      rw [Nat.blt_eq] at hc
      exact absurd (lt_of_lt_of_le hc hle) (by omega)
    · rw [Bool.eq_false_iff]
      intro hc
      rw [Nat.ble_eq] at hc
      omega
  have hf := a128276h2_up_sound _ _ hmono 5000 _ h b (max_le (by omega) h0) hstop
  have hf' : (Nat.ble b 4400 && (!(Nat.testBit a128276h2_SB b) || a128276h2_cloop a b c0 c1)) = true := hf
  simp only [Bool.and_eq_true, Nat.ble_eq] at hf'
  obtain ⟨hb4, hf'⟩ := hf'
  rw [a128276h2_SB_prime b hb' hb4] at hf'
  simp only [Bool.not_true, Bool.false_or] at hf'
  exact a128276h2_cloop_sound a b c0 c1 c r q hf' ha hab hc hr hq hbc hc0 hc1 hcr hrq hne hb

theorem a128276h2_aloop_sound (a0 a1 b0 b1 c0 c1 a b c r q : ℕ) (h : a128276h2_aloop a0 a1 b0 b1 c0 c1 = true)
    (ha' : a.Prime) (hb' : b.Prime) (hc : c.Prime) (hr : r.Prime) (hq : q.Prime)
    (ha0 : a0 ≤ a) (ha1 : a < a1) (h0 : b0 ≤ b) (h1 : b < b1) (hc0 : c0 ≤ c) (hc1 : c < c1)
    (hab : a < b) (hbc : b < c) (hcr : c < r) (hrq : r < q)
    (hne : ¬ (a = 3 ∧ b = 5 ∧ c = 7)) (hb : a * b * c * r * q ≤ 2000000000) :
    ∃ d e t : ℕ, d * e = 2 * (a * b * c * r * q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d + e ∧ t ∣ d + e := by
  have hmono := a128276h2_gstop_mono
    (fun a => Nat.mul (Nat.mul (Nat.mul (Nat.mul a (Nat.succ a)) (Nat.succ (Nat.succ a)))
        (Nat.succ (Nat.succ (Nat.succ a)))) (Nat.succ (Nat.succ (Nat.succ (Nat.succ a)))))
    (by
      intro x y hxy
      simp only [Nat.mul_eq, Nat.succ_eq_add_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hxy (by omega))
        (by omega)) (by omega)) (by omega)) a1
  have hstop : (fun x => Nat.blt 2000000000
      ((fun a => Nat.mul (Nat.mul (Nat.mul (Nat.mul a (Nat.succ a)) (Nat.succ (Nat.succ a)))
        (Nat.succ (Nat.succ (Nat.succ a)))) (Nat.succ (Nat.succ (Nat.succ (Nat.succ a))))) x)
        || Nat.ble a1 x) a = false := by
    have hle : Nat.mul (Nat.mul (Nat.mul (Nat.mul a (Nat.succ a)) (Nat.succ (Nat.succ a)))
        (Nat.succ (Nat.succ (Nat.succ a)))) (Nat.succ (Nat.succ (Nat.succ (Nat.succ a))))
        ≤ a * b * c * r * q :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega))
        (by omega)) (by omega)
    dsimp only
    rw [Bool.or_eq_false_iff]
    constructor
    · rw [Bool.eq_false_iff]
      intro hc
      rw [Nat.blt_eq] at hc
      exact absurd (lt_of_lt_of_le hc hle) (by omega)
    · rw [Bool.eq_false_iff]
      intro hc
      rw [Nat.ble_eq] at hc
      omega
  have hf := a128276h2_up_sound _ _ hmono 5000 _ h a ha0 hstop
  have hf' : (Nat.ble a 4400 && (!(Nat.testBit a128276h2_SB a) || a128276h2_bloop a b0 b1 c0 c1)) = true := hf
  simp only [Bool.and_eq_true, Nat.ble_eq] at hf'
  obtain ⟨ha4, hf'⟩ := hf'
  rw [a128276h2_SB_prime a ha' ha4] at hf'
  simp only [Bool.not_true, Bool.false_or] at hf'
  exact a128276h2_bloop_sound a b0 b1 c0 c1 b c r q hf' ha'.pos hb' hc hr hq hab h0 h1 hc0 hc1 hbc hcr hrq
    hne hb

set_option maxRecDepth 100000 in
def a128276h2_chk0 : a128276h2_aloop 3 5 0 7 0 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk1 : a128276h2_aloop 3 5 0 7 13 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk2 : a128276h2_aloop 3 5 0 7 17 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk3 : a128276h2_aloop 3 5 0 7 19 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk4 : a128276h2_aloop 3 5 0 7 23 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk5 : a128276h2_aloop 3 5 0 7 29 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk6 : a128276h2_aloop 3 5 0 7 31 41 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk7 : a128276h2_aloop 3 5 0 7 41 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk8 : a128276h2_aloop 3 5 0 7 47 59 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk9 : a128276h2_aloop 3 5 0 7 59 67 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk10 : a128276h2_aloop 3 5 0 7 67 79 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk11 : a128276h2_aloop 3 5 0 7 79 97 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk12 : a128276h2_aloop 3 5 0 7 97 109 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk13 : a128276h2_aloop 3 5 0 7 109 137 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk14 : a128276h2_aloop 3 5 0 7 137 163 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk15 : a128276h2_aloop 3 5 0 7 163 193 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk16 : a128276h2_aloop 3 5 0 7 193 239 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk17 : a128276h2_aloop 3 5 0 7 239 307 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk18 : a128276h2_aloop 3 5 0 7 307 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk19 : a128276h2_aloop 3 5 7 11 0 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk20 : a128276h2_aloop 3 5 7 11 13 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk21 : a128276h2_aloop 3 5 7 11 17 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk22 : a128276h2_aloop 3 5 7 11 19 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk23 : a128276h2_aloop 3 5 7 11 23 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk24 : a128276h2_aloop 3 5 7 11 31 41 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk25 : a128276h2_aloop 3 5 7 11 41 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk26 : a128276h2_aloop 3 5 7 11 47 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk27 : a128276h2_aloop 3 5 7 11 61 73 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk28 : a128276h2_aloop 3 5 7 11 73 97 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk29 : a128276h2_aloop 3 5 7 11 97 113 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk30 : a128276h2_aloop 3 5 7 11 113 151 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk31 : a128276h2_aloop 3 5 7 11 151 193 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk32 : a128276h2_aloop 3 5 7 11 193 257 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk33 : a128276h2_aloop 3 5 7 11 257 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk34 : a128276h2_aloop 3 5 11 13 0 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk35 : a128276h2_aloop 3 5 11 13 17 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk36 : a128276h2_aloop 3 5 11 13 23 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk37 : a128276h2_aloop 3 5 11 13 31 43 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk38 : a128276h2_aloop 3 5 11 13 43 59 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk39 : a128276h2_aloop 3 5 11 13 59 73 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk40 : a128276h2_aloop 3 5 11 13 73 101 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk41 : a128276h2_aloop 3 5 11 13 101 137 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk42 : a128276h2_aloop 3 5 11 13 137 191 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk43 : a128276h2_aloop 3 5 11 13 191 313 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk44 : a128276h2_aloop 3 5 11 13 313 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk45 : a128276h2_aloop 3 5 13 17 0 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk46 : a128276h2_aloop 3 5 13 17 23 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk47 : a128276h2_aloop 3 5 13 17 31 43 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk48 : a128276h2_aloop 3 5 13 17 43 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk49 : a128276h2_aloop 3 5 13 17 61 83 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk50 : a128276h2_aloop 3 5 13 17 83 113 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk51 : a128276h2_aloop 3 5 13 17 113 173 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk52 : a128276h2_aloop 3 5 13 17 173 293 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk53 : a128276h2_aloop 3 5 13 17 293 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk54 : a128276h2_aloop 3 5 17 19 0 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk55 : a128276h2_aloop 3 5 17 19 31 43 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk56 : a128276h2_aloop 3 5 17 19 43 67 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk57 : a128276h2_aloop 3 5 17 19 67 97 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk58 : a128276h2_aloop 3 5 17 19 97 139 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk59 : a128276h2_aloop 3 5 17 19 139 251 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk60 : a128276h2_aloop 3 5 17 19 251 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk61 : a128276h2_aloop 3 5 19 23 0 37 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk62 : a128276h2_aloop 3 5 19 23 37 53 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk63 : a128276h2_aloop 3 5 19 23 53 73 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk64 : a128276h2_aloop 3 5 19 23 73 109 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk65 : a128276h2_aloop 3 5 19 23 109 191 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk66 : a128276h2_aloop 3 5 19 23 191 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk67 : a128276h2_aloop 3 5 23 29 0 43 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk68 : a128276h2_aloop 3 5 23 29 43 71 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk69 : a128276h2_aloop 3 5 23 29 71 109 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk70 : a128276h2_aloop 3 5 23 29 109 223 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk71 : a128276h2_aloop 3 5 23 29 223 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk72 : a128276h2_aloop 3 5 29 31 0 53 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk73 : a128276h2_aloop 3 5 29 31 53 89 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk74 : a128276h2_aloop 3 5 29 31 89 173 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk75 : a128276h2_aloop 3 5 29 31 173 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk76 : a128276h2_aloop 3 5 31 37 0 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk77 : a128276h2_aloop 3 5 31 37 61 107 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk78 : a128276h2_aloop 3 5 31 37 107 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk79 : a128276h2_aloop 3 5 37 41 0 73 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk80 : a128276h2_aloop 3 5 37 41 73 157 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk81 : a128276h2_aloop 3 5 37 41 157 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk82 : a128276h2_aloop 3 5 41 43 0 83 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk83 : a128276h2_aloop 3 5 41 43 83 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk84 : a128276h2_aloop 3 5 43 47 0 97 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk85 : a128276h2_aloop 3 5 43 47 97 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk86 : a128276h2_aloop 3 5 47 53 0 109 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk87 : a128276h2_aloop 3 5 47 53 109 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk88 : a128276h2_aloop 3 5 53 59 0 139 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk89 : a128276h2_aloop 3 5 53 59 139 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk90 : a128276h2_aloop 3 5 59 61 0 211 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk91 : a128276h2_aloop 3 5 59 61 211 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk92 : a128276h2_aloop 3 5 61 67 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk93 : a128276h2_aloop 3 5 67 71 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk94 : a128276h2_aloop 3 5 71 73 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk95 : a128276h2_aloop 3 5 73 83 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk96 : a128276h2_aloop 3 5 83 101 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk97 : a128276h2_aloop 3 5 101 2000000001 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk98 : a128276h2_aloop 5 7 0 11 0 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk99 : a128276h2_aloop 5 7 0 11 13 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk100 : a128276h2_aloop 5 7 0 11 17 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk101 : a128276h2_aloop 5 7 0 11 23 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk102 : a128276h2_aloop 5 7 0 11 31 43 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk103 : a128276h2_aloop 5 7 0 11 43 59 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk104 : a128276h2_aloop 5 7 0 11 59 73 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk105 : a128276h2_aloop 5 7 0 11 73 101 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk106 : a128276h2_aloop 5 7 0 11 101 137 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk107 : a128276h2_aloop 5 7 0 11 137 193 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk108 : a128276h2_aloop 5 7 0 11 193 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk109 : a128276h2_aloop 5 7 11 13 0 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk110 : a128276h2_aloop 5 7 11 13 19 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk111 : a128276h2_aloop 5 7 11 13 31 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk112 : a128276h2_aloop 5 7 11 13 47 71 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk113 : a128276h2_aloop 5 7 11 13 71 103 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk114 : a128276h2_aloop 5 7 11 13 103 163 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk115 : a128276h2_aloop 5 7 11 13 163 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk116 : a128276h2_aloop 5 7 13 17 0 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk117 : a128276h2_aloop 5 7 13 17 29 43 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk118 : a128276h2_aloop 5 7 13 17 43 67 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk119 : a128276h2_aloop 5 7 13 17 67 103 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk120 : a128276h2_aloop 5 7 13 17 103 179 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk121 : a128276h2_aloop 5 7 13 17 179 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk122 : a128276h2_aloop 5 7 17 19 0 37 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk123 : a128276h2_aloop 5 7 17 19 37 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk124 : a128276h2_aloop 5 7 17 19 61 103 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk125 : a128276h2_aloop 5 7 17 19 103 233 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk126 : a128276h2_aloop 5 7 17 19 233 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk127 : a128276h2_aloop 5 7 19 23 0 43 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk128 : a128276h2_aloop 5 7 19 23 43 73 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk129 : a128276h2_aloop 5 7 19 23 73 139 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk130 : a128276h2_aloop 5 7 19 23 139 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk131 : a128276h2_aloop 5 7 23 29 0 53 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk132 : a128276h2_aloop 5 7 23 29 53 101 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk133 : a128276h2_aloop 5 7 23 29 101 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk134 : a128276h2_aloop 5 7 29 31 0 67 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk135 : a128276h2_aloop 5 7 29 31 67 163 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk136 : a128276h2_aloop 5 7 29 31 163 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk137 : a128276h2_aloop 5 7 31 37 0 73 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk138 : a128276h2_aloop 5 7 31 37 73 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk139 : a128276h2_aloop 5 7 37 41 0 97 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk140 : a128276h2_aloop 5 7 37 41 97 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk141 : a128276h2_aloop 5 7 41 43 0 113 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk142 : a128276h2_aloop 5 7 41 43 113 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk143 : a128276h2_aloop 5 7 43 47 0 149 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk144 : a128276h2_aloop 5 7 43 47 149 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk145 : a128276h2_aloop 5 7 47 53 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk146 : a128276h2_aloop 5 7 53 59 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk147 : a128276h2_aloop 5 7 59 61 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk148 : a128276h2_aloop 5 7 61 71 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk149 : a128276h2_aloop 5 7 71 83 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk150 : a128276h2_aloop 5 7 83 2000000001 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk151 : a128276h2_aloop 7 11 0 13 0 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk152 : a128276h2_aloop 7 11 0 13 23 41 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk153 : a128276h2_aloop 7 11 0 13 41 67 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk154 : a128276h2_aloop 7 11 0 13 67 107 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk155 : a128276h2_aloop 7 11 0 13 107 227 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk156 : a128276h2_aloop 7 11 0 13 227 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk157 : a128276h2_aloop 7 11 13 17 0 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk158 : a128276h2_aloop 7 11 13 17 29 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk159 : a128276h2_aloop 7 11 13 17 47 83 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk160 : a128276h2_aloop 7 11 13 17 83 163 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk161 : a128276h2_aloop 7 11 13 17 163 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk162 : a128276h2_aloop 7 11 17 19 0 41 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk163 : a128276h2_aloop 7 11 17 19 41 73 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk164 : a128276h2_aloop 7 11 17 19 73 173 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk165 : a128276h2_aloop 7 11 17 19 173 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk166 : a128276h2_aloop 7 11 19 23 0 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk167 : a128276h2_aloop 7 11 19 23 47 101 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk168 : a128276h2_aloop 7 11 19 23 101 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk169 : a128276h2_aloop 7 11 23 29 0 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk170 : a128276h2_aloop 7 11 23 29 61 163 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk171 : a128276h2_aloop 7 11 23 29 163 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk172 : a128276h2_aloop 7 11 29 31 0 79 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk173 : a128276h2_aloop 7 11 29 31 79 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk174 : a128276h2_aloop 7 11 31 37 0 97 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk175 : a128276h2_aloop 7 11 31 37 97 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk176 : a128276h2_aloop 7 11 37 41 0 139 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk177 : a128276h2_aloop 7 11 37 41 139 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk178 : a128276h2_aloop 7 11 41 43 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk179 : a128276h2_aloop 7 11 43 47 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk180 : a128276h2_aloop 7 11 47 53 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk181 : a128276h2_aloop 7 11 53 61 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk182 : a128276h2_aloop 7 11 61 73 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk183 : a128276h2_aloop 7 11 73 2000000001 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk184 : a128276h2_aloop 11 13 0 17 0 37 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk185 : a128276h2_aloop 11 13 0 17 37 73 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk186 : a128276h2_aloop 11 13 0 17 73 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk187 : a128276h2_aloop 11 13 17 19 0 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk188 : a128276h2_aloop 11 13 17 19 47 113 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk189 : a128276h2_aloop 11 13 17 19 113 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk190 : a128276h2_aloop 11 13 19 23 0 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk191 : a128276h2_aloop 11 13 19 23 61 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk192 : a128276h2_aloop 11 13 23 29 0 79 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk193 : a128276h2_aloop 11 13 23 29 79 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk194 : a128276h2_aloop 11 13 29 31 0 113 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk195 : a128276h2_aloop 11 13 29 31 113 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk196 : a128276h2_aloop 11 13 31 37 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk197 : a128276h2_aloop 11 13 37 41 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk198 : a128276h2_aloop 11 13 41 43 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk199 : a128276h2_aloop 11 13 43 53 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk200 : a128276h2_aloop 11 13 53 71 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk201 : a128276h2_aloop 11 13 71 2000000001 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk202 : a128276h2_aloop 13 17 0 19 0 53 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk203 : a128276h2_aloop 13 17 0 19 53 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk204 : a128276h2_aloop 13 17 19 23 0 67 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk205 : a128276h2_aloop 13 17 19 23 67 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk206 : a128276h2_aloop 13 17 23 29 0 89 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk207 : a128276h2_aloop 13 17 23 29 89 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk208 : a128276h2_aloop 13 17 29 31 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk209 : a128276h2_aloop 13 17 31 37 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk210 : a128276h2_aloop 13 17 37 41 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk211 : a128276h2_aloop 13 17 41 47 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk212 : a128276h2_aloop 13 17 47 67 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk213 : a128276h2_aloop 13 17 67 2000000001 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk214 : a128276h2_aloop 17 19 0 23 0 79 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk215 : a128276h2_aloop 17 19 0 23 79 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk216 : a128276h2_aloop 17 19 23 29 0 137 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk217 : a128276h2_aloop 17 19 23 29 137 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk218 : a128276h2_aloop 17 19 29 31 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk219 : a128276h2_aloop 17 19 31 37 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk220 : a128276h2_aloop 17 19 37 43 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk221 : a128276h2_aloop 17 19 43 67 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk222 : a128276h2_aloop 17 19 67 2000000001 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk223 : a128276h2_aloop 19 23 0 29 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk224 : a128276h2_aloop 19 23 29 31 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk225 : a128276h2_aloop 19 23 31 41 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk226 : a128276h2_aloop 19 23 41 59 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk227 : a128276h2_aloop 19 23 59 2000000001 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk228 : a128276h2_aloop 23 29 0 31 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk229 : a128276h2_aloop 23 29 31 41 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk230 : a128276h2_aloop 23 29 41 71 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk231 : a128276h2_aloop 23 29 71 2000000001 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk232 : a128276h2_aloop 29 31 0 43 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk233 : a128276h2_aloop 29 31 43 2000000001 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk234 : a128276h2_aloop 31 37 0 2000000001 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk235 : a128276h2_aloop 37 47 0 2000000001 0 2000000001 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a128276h2_chk236 : a128276h2_aloop 47 2000000001 0 2000000001 0 2000000001 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a128276_R1.H2 := by
  intro a b c r q pa pb pc pr pq h3 hab hbc hcr hrq hne0 hb
  have hne : ¬ (a = 3 ∧ b = 5 ∧ c = 7) := by omega
  have hb' : a * b * c * r * q ≤ 2000000000 := by norm_num at hb ⊢; linarith
  have hpos : 0 < b * c * r * q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have habig : a < 2000000001 := by
    have : a * 1 ≤ a * (b * c * r * q) := Nat.mul_le_mul_left _ hpos
    have e : a * b * c * r * q = a * (b * c * r * q) := by ring
    omega
  have hqle : q ≤ a * b * c * r * q := by
    have h1 : 0 < a * b * c * r :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have : 1 * q ≤ a * b * c * r * q := Nat.mul_le_mul_right _ h1
    omega
  have hbbig : b < 2000000001 := by omega
  have hcbig : c < 2000000001 := by omega
  have hb0 : 0 ≤ b := Nat.zero_le _
  have hc0 : 0 ≤ c := Nat.zero_le _
  suffices key : ∃ d e t : ℕ, d * e = 2 * (a * b * c * r * q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d + e ∧
      t ∣ d + e by
    exact key
  rcases Nat.lt_or_ge a 5 with ha0u | ha0l
  · rcases Nat.lt_or_ge b 7 with hb0u | hb0l
    · rcases Nat.lt_or_ge c 13 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 0 7 0 13 a b c r q a128276h2_chk0
          pa pb pc pr pq h3 ha0u hb0 hb0u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 17 with hc1u | hc1l
      · exact a128276h2_aloop_sound 3 5 0 7 13 17 a b c r q a128276h2_chk1
          pa pb pc pr pq h3 ha0u hb0 hb0u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 19 with hc2u | hc2l
      · exact a128276h2_aloop_sound 3 5 0 7 17 19 a b c r q a128276h2_chk2
          pa pb pc pr pq h3 ha0u hb0 hb0u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 23 with hc3u | hc3l
      · exact a128276h2_aloop_sound 3 5 0 7 19 23 a b c r q a128276h2_chk3
          pa pb pc pr pq h3 ha0u hb0 hb0u hc2l hc3u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 29 with hc4u | hc4l
      · exact a128276h2_aloop_sound 3 5 0 7 23 29 a b c r q a128276h2_chk4
          pa pb pc pr pq h3 ha0u hb0 hb0u hc3l hc4u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 31 with hc5u | hc5l
      · exact a128276h2_aloop_sound 3 5 0 7 29 31 a b c r q a128276h2_chk5
          pa pb pc pr pq h3 ha0u hb0 hb0u hc4l hc5u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 41 with hc6u | hc6l
      · exact a128276h2_aloop_sound 3 5 0 7 31 41 a b c r q a128276h2_chk6
          pa pb pc pr pq h3 ha0u hb0 hb0u hc5l hc6u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 47 with hc7u | hc7l
      · exact a128276h2_aloop_sound 3 5 0 7 41 47 a b c r q a128276h2_chk7
          pa pb pc pr pq h3 ha0u hb0 hb0u hc6l hc7u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 59 with hc8u | hc8l
      · exact a128276h2_aloop_sound 3 5 0 7 47 59 a b c r q a128276h2_chk8
          pa pb pc pr pq h3 ha0u hb0 hb0u hc7l hc8u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 67 with hc9u | hc9l
      · exact a128276h2_aloop_sound 3 5 0 7 59 67 a b c r q a128276h2_chk9
          pa pb pc pr pq h3 ha0u hb0 hb0u hc8l hc9u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 79 with hc10u | hc10l
      · exact a128276h2_aloop_sound 3 5 0 7 67 79 a b c r q a128276h2_chk10
          pa pb pc pr pq h3 ha0u hb0 hb0u hc9l hc10u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 97 with hc11u | hc11l
      · exact a128276h2_aloop_sound 3 5 0 7 79 97 a b c r q a128276h2_chk11
          pa pb pc pr pq h3 ha0u hb0 hb0u hc10l hc11u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 109 with hc12u | hc12l
      · exact a128276h2_aloop_sound 3 5 0 7 97 109 a b c r q a128276h2_chk12
          pa pb pc pr pq h3 ha0u hb0 hb0u hc11l hc12u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 137 with hc13u | hc13l
      · exact a128276h2_aloop_sound 3 5 0 7 109 137 a b c r q a128276h2_chk13
          pa pb pc pr pq h3 ha0u hb0 hb0u hc12l hc13u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 163 with hc14u | hc14l
      · exact a128276h2_aloop_sound 3 5 0 7 137 163 a b c r q a128276h2_chk14
          pa pb pc pr pq h3 ha0u hb0 hb0u hc13l hc14u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 193 with hc15u | hc15l
      · exact a128276h2_aloop_sound 3 5 0 7 163 193 a b c r q a128276h2_chk15
          pa pb pc pr pq h3 ha0u hb0 hb0u hc14l hc15u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 239 with hc16u | hc16l
      · exact a128276h2_aloop_sound 3 5 0 7 193 239 a b c r q a128276h2_chk16
          pa pb pc pr pq h3 ha0u hb0 hb0u hc15l hc16u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 307 with hc17u | hc17l
      · exact a128276h2_aloop_sound 3 5 0 7 239 307 a b c r q a128276h2_chk17
          pa pb pc pr pq h3 ha0u hb0 hb0u hc16l hc17u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 0 7 307 2000000001 a b c r q a128276h2_chk18
        pa pb pc pr pq h3 ha0u hb0 hb0u hc17l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 11 with hb1u | hb1l
    · rcases Nat.lt_or_ge c 13 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 7 11 0 13 a b c r q a128276h2_chk19
          pa pb pc pr pq h3 ha0u hb0l hb1u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 17 with hc1u | hc1l
      · exact a128276h2_aloop_sound 3 5 7 11 13 17 a b c r q a128276h2_chk20
          pa pb pc pr pq h3 ha0u hb0l hb1u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 19 with hc2u | hc2l
      · exact a128276h2_aloop_sound 3 5 7 11 17 19 a b c r q a128276h2_chk21
          pa pb pc pr pq h3 ha0u hb0l hb1u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 23 with hc3u | hc3l
      · exact a128276h2_aloop_sound 3 5 7 11 19 23 a b c r q a128276h2_chk22
          pa pb pc pr pq h3 ha0u hb0l hb1u hc2l hc3u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 31 with hc4u | hc4l
      · exact a128276h2_aloop_sound 3 5 7 11 23 31 a b c r q a128276h2_chk23
          pa pb pc pr pq h3 ha0u hb0l hb1u hc3l hc4u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 41 with hc5u | hc5l
      · exact a128276h2_aloop_sound 3 5 7 11 31 41 a b c r q a128276h2_chk24
          pa pb pc pr pq h3 ha0u hb0l hb1u hc4l hc5u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 47 with hc6u | hc6l
      · exact a128276h2_aloop_sound 3 5 7 11 41 47 a b c r q a128276h2_chk25
          pa pb pc pr pq h3 ha0u hb0l hb1u hc5l hc6u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 61 with hc7u | hc7l
      · exact a128276h2_aloop_sound 3 5 7 11 47 61 a b c r q a128276h2_chk26
          pa pb pc pr pq h3 ha0u hb0l hb1u hc6l hc7u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 73 with hc8u | hc8l
      · exact a128276h2_aloop_sound 3 5 7 11 61 73 a b c r q a128276h2_chk27
          pa pb pc pr pq h3 ha0u hb0l hb1u hc7l hc8u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 97 with hc9u | hc9l
      · exact a128276h2_aloop_sound 3 5 7 11 73 97 a b c r q a128276h2_chk28
          pa pb pc pr pq h3 ha0u hb0l hb1u hc8l hc9u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 113 with hc10u | hc10l
      · exact a128276h2_aloop_sound 3 5 7 11 97 113 a b c r q a128276h2_chk29
          pa pb pc pr pq h3 ha0u hb0l hb1u hc9l hc10u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 151 with hc11u | hc11l
      · exact a128276h2_aloop_sound 3 5 7 11 113 151 a b c r q a128276h2_chk30
          pa pb pc pr pq h3 ha0u hb0l hb1u hc10l hc11u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 193 with hc12u | hc12l
      · exact a128276h2_aloop_sound 3 5 7 11 151 193 a b c r q a128276h2_chk31
          pa pb pc pr pq h3 ha0u hb0l hb1u hc11l hc12u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 257 with hc13u | hc13l
      · exact a128276h2_aloop_sound 3 5 7 11 193 257 a b c r q a128276h2_chk32
          pa pb pc pr pq h3 ha0u hb0l hb1u hc12l hc13u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 7 11 257 2000000001 a b c r q a128276h2_chk33
        pa pb pc pr pq h3 ha0u hb0l hb1u hc13l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 13 with hb2u | hb2l
    · rcases Nat.lt_or_ge c 17 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 11 13 0 17 a b c r q a128276h2_chk34
          pa pb pc pr pq h3 ha0u hb1l hb2u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 23 with hc1u | hc1l
      · exact a128276h2_aloop_sound 3 5 11 13 17 23 a b c r q a128276h2_chk35
          pa pb pc pr pq h3 ha0u hb1l hb2u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 31 with hc2u | hc2l
      · exact a128276h2_aloop_sound 3 5 11 13 23 31 a b c r q a128276h2_chk36
          pa pb pc pr pq h3 ha0u hb1l hb2u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 43 with hc3u | hc3l
      · exact a128276h2_aloop_sound 3 5 11 13 31 43 a b c r q a128276h2_chk37
          pa pb pc pr pq h3 ha0u hb1l hb2u hc2l hc3u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 59 with hc4u | hc4l
      · exact a128276h2_aloop_sound 3 5 11 13 43 59 a b c r q a128276h2_chk38
          pa pb pc pr pq h3 ha0u hb1l hb2u hc3l hc4u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 73 with hc5u | hc5l
      · exact a128276h2_aloop_sound 3 5 11 13 59 73 a b c r q a128276h2_chk39
          pa pb pc pr pq h3 ha0u hb1l hb2u hc4l hc5u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 101 with hc6u | hc6l
      · exact a128276h2_aloop_sound 3 5 11 13 73 101 a b c r q a128276h2_chk40
          pa pb pc pr pq h3 ha0u hb1l hb2u hc5l hc6u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 137 with hc7u | hc7l
      · exact a128276h2_aloop_sound 3 5 11 13 101 137 a b c r q a128276h2_chk41
          pa pb pc pr pq h3 ha0u hb1l hb2u hc6l hc7u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 191 with hc8u | hc8l
      · exact a128276h2_aloop_sound 3 5 11 13 137 191 a b c r q a128276h2_chk42
          pa pb pc pr pq h3 ha0u hb1l hb2u hc7l hc8u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 313 with hc9u | hc9l
      · exact a128276h2_aloop_sound 3 5 11 13 191 313 a b c r q a128276h2_chk43
          pa pb pc pr pq h3 ha0u hb1l hb2u hc8l hc9u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 11 13 313 2000000001 a b c r q a128276h2_chk44
        pa pb pc pr pq h3 ha0u hb1l hb2u hc9l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 17 with hb3u | hb3l
    · rcases Nat.lt_or_ge c 23 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 13 17 0 23 a b c r q a128276h2_chk45
          pa pb pc pr pq h3 ha0u hb2l hb3u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 31 with hc1u | hc1l
      · exact a128276h2_aloop_sound 3 5 13 17 23 31 a b c r q a128276h2_chk46
          pa pb pc pr pq h3 ha0u hb2l hb3u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 43 with hc2u | hc2l
      · exact a128276h2_aloop_sound 3 5 13 17 31 43 a b c r q a128276h2_chk47
          pa pb pc pr pq h3 ha0u hb2l hb3u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 61 with hc3u | hc3l
      · exact a128276h2_aloop_sound 3 5 13 17 43 61 a b c r q a128276h2_chk48
          pa pb pc pr pq h3 ha0u hb2l hb3u hc2l hc3u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 83 with hc4u | hc4l
      · exact a128276h2_aloop_sound 3 5 13 17 61 83 a b c r q a128276h2_chk49
          pa pb pc pr pq h3 ha0u hb2l hb3u hc3l hc4u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 113 with hc5u | hc5l
      · exact a128276h2_aloop_sound 3 5 13 17 83 113 a b c r q a128276h2_chk50
          pa pb pc pr pq h3 ha0u hb2l hb3u hc4l hc5u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 173 with hc6u | hc6l
      · exact a128276h2_aloop_sound 3 5 13 17 113 173 a b c r q a128276h2_chk51
          pa pb pc pr pq h3 ha0u hb2l hb3u hc5l hc6u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 293 with hc7u | hc7l
      · exact a128276h2_aloop_sound 3 5 13 17 173 293 a b c r q a128276h2_chk52
          pa pb pc pr pq h3 ha0u hb2l hb3u hc6l hc7u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 13 17 293 2000000001 a b c r q a128276h2_chk53
        pa pb pc pr pq h3 ha0u hb2l hb3u hc7l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 19 with hb4u | hb4l
    · rcases Nat.lt_or_ge c 31 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 17 19 0 31 a b c r q a128276h2_chk54
          pa pb pc pr pq h3 ha0u hb3l hb4u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 43 with hc1u | hc1l
      · exact a128276h2_aloop_sound 3 5 17 19 31 43 a b c r q a128276h2_chk55
          pa pb pc pr pq h3 ha0u hb3l hb4u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 67 with hc2u | hc2l
      · exact a128276h2_aloop_sound 3 5 17 19 43 67 a b c r q a128276h2_chk56
          pa pb pc pr pq h3 ha0u hb3l hb4u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 97 with hc3u | hc3l
      · exact a128276h2_aloop_sound 3 5 17 19 67 97 a b c r q a128276h2_chk57
          pa pb pc pr pq h3 ha0u hb3l hb4u hc2l hc3u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 139 with hc4u | hc4l
      · exact a128276h2_aloop_sound 3 5 17 19 97 139 a b c r q a128276h2_chk58
          pa pb pc pr pq h3 ha0u hb3l hb4u hc3l hc4u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 251 with hc5u | hc5l
      · exact a128276h2_aloop_sound 3 5 17 19 139 251 a b c r q a128276h2_chk59
          pa pb pc pr pq h3 ha0u hb3l hb4u hc4l hc5u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 17 19 251 2000000001 a b c r q a128276h2_chk60
        pa pb pc pr pq h3 ha0u hb3l hb4u hc5l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 23 with hb5u | hb5l
    · rcases Nat.lt_or_ge c 37 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 19 23 0 37 a b c r q a128276h2_chk61
          pa pb pc pr pq h3 ha0u hb4l hb5u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 53 with hc1u | hc1l
      · exact a128276h2_aloop_sound 3 5 19 23 37 53 a b c r q a128276h2_chk62
          pa pb pc pr pq h3 ha0u hb4l hb5u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 73 with hc2u | hc2l
      · exact a128276h2_aloop_sound 3 5 19 23 53 73 a b c r q a128276h2_chk63
          pa pb pc pr pq h3 ha0u hb4l hb5u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 109 with hc3u | hc3l
      · exact a128276h2_aloop_sound 3 5 19 23 73 109 a b c r q a128276h2_chk64
          pa pb pc pr pq h3 ha0u hb4l hb5u hc2l hc3u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 191 with hc4u | hc4l
      · exact a128276h2_aloop_sound 3 5 19 23 109 191 a b c r q a128276h2_chk65
          pa pb pc pr pq h3 ha0u hb4l hb5u hc3l hc4u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 19 23 191 2000000001 a b c r q a128276h2_chk66
        pa pb pc pr pq h3 ha0u hb4l hb5u hc4l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 29 with hb6u | hb6l
    · rcases Nat.lt_or_ge c 43 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 23 29 0 43 a b c r q a128276h2_chk67
          pa pb pc pr pq h3 ha0u hb5l hb6u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 71 with hc1u | hc1l
      · exact a128276h2_aloop_sound 3 5 23 29 43 71 a b c r q a128276h2_chk68
          pa pb pc pr pq h3 ha0u hb5l hb6u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 109 with hc2u | hc2l
      · exact a128276h2_aloop_sound 3 5 23 29 71 109 a b c r q a128276h2_chk69
          pa pb pc pr pq h3 ha0u hb5l hb6u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 223 with hc3u | hc3l
      · exact a128276h2_aloop_sound 3 5 23 29 109 223 a b c r q a128276h2_chk70
          pa pb pc pr pq h3 ha0u hb5l hb6u hc2l hc3u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 23 29 223 2000000001 a b c r q a128276h2_chk71
        pa pb pc pr pq h3 ha0u hb5l hb6u hc3l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 31 with hb7u | hb7l
    · rcases Nat.lt_or_ge c 53 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 29 31 0 53 a b c r q a128276h2_chk72
          pa pb pc pr pq h3 ha0u hb6l hb7u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 89 with hc1u | hc1l
      · exact a128276h2_aloop_sound 3 5 29 31 53 89 a b c r q a128276h2_chk73
          pa pb pc pr pq h3 ha0u hb6l hb7u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 173 with hc2u | hc2l
      · exact a128276h2_aloop_sound 3 5 29 31 89 173 a b c r q a128276h2_chk74
          pa pb pc pr pq h3 ha0u hb6l hb7u hc1l hc2u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 29 31 173 2000000001 a b c r q a128276h2_chk75
        pa pb pc pr pq h3 ha0u hb6l hb7u hc2l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 37 with hb8u | hb8l
    · rcases Nat.lt_or_ge c 61 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 31 37 0 61 a b c r q a128276h2_chk76
          pa pb pc pr pq h3 ha0u hb7l hb8u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 107 with hc1u | hc1l
      · exact a128276h2_aloop_sound 3 5 31 37 61 107 a b c r q a128276h2_chk77
          pa pb pc pr pq h3 ha0u hb7l hb8u hc0l hc1u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 31 37 107 2000000001 a b c r q a128276h2_chk78
        pa pb pc pr pq h3 ha0u hb7l hb8u hc1l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 41 with hb9u | hb9l
    · rcases Nat.lt_or_ge c 73 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 37 41 0 73 a b c r q a128276h2_chk79
          pa pb pc pr pq h3 ha0u hb8l hb9u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 157 with hc1u | hc1l
      · exact a128276h2_aloop_sound 3 5 37 41 73 157 a b c r q a128276h2_chk80
          pa pb pc pr pq h3 ha0u hb8l hb9u hc0l hc1u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 37 41 157 2000000001 a b c r q a128276h2_chk81
        pa pb pc pr pq h3 ha0u hb8l hb9u hc1l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 43 with hb10u | hb10l
    · rcases Nat.lt_or_ge c 83 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 41 43 0 83 a b c r q a128276h2_chk82
          pa pb pc pr pq h3 ha0u hb9l hb10u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 41 43 83 2000000001 a b c r q a128276h2_chk83
        pa pb pc pr pq h3 ha0u hb9l hb10u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 47 with hb11u | hb11l
    · rcases Nat.lt_or_ge c 97 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 43 47 0 97 a b c r q a128276h2_chk84
          pa pb pc pr pq h3 ha0u hb10l hb11u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 43 47 97 2000000001 a b c r q a128276h2_chk85
        pa pb pc pr pq h3 ha0u hb10l hb11u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 53 with hb12u | hb12l
    · rcases Nat.lt_or_ge c 109 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 47 53 0 109 a b c r q a128276h2_chk86
          pa pb pc pr pq h3 ha0u hb11l hb12u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 47 53 109 2000000001 a b c r q a128276h2_chk87
        pa pb pc pr pq h3 ha0u hb11l hb12u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 59 with hb13u | hb13l
    · rcases Nat.lt_or_ge c 139 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 53 59 0 139 a b c r q a128276h2_chk88
          pa pb pc pr pq h3 ha0u hb12l hb13u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 53 59 139 2000000001 a b c r q a128276h2_chk89
        pa pb pc pr pq h3 ha0u hb12l hb13u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 61 with hb14u | hb14l
    · rcases Nat.lt_or_ge c 211 with hc0u | hc0l
      · exact a128276h2_aloop_sound 3 5 59 61 0 211 a b c r q a128276h2_chk90
          pa pb pc pr pq h3 ha0u hb13l hb14u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 3 5 59 61 211 2000000001 a b c r q a128276h2_chk91
        pa pb pc pr pq h3 ha0u hb13l hb14u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 67 with hb15u | hb15l
    · exact a128276h2_aloop_sound 3 5 61 67 0 2000000001 a b c r q a128276h2_chk92
        pa pb pc pr pq h3 ha0u hb14l hb15u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 71 with hb16u | hb16l
    · exact a128276h2_aloop_sound 3 5 67 71 0 2000000001 a b c r q a128276h2_chk93
        pa pb pc pr pq h3 ha0u hb15l hb16u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 73 with hb17u | hb17l
    · exact a128276h2_aloop_sound 3 5 71 73 0 2000000001 a b c r q a128276h2_chk94
        pa pb pc pr pq h3 ha0u hb16l hb17u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 83 with hb18u | hb18l
    · exact a128276h2_aloop_sound 3 5 73 83 0 2000000001 a b c r q a128276h2_chk95
        pa pb pc pr pq h3 ha0u hb17l hb18u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 101 with hb19u | hb19l
    · exact a128276h2_aloop_sound 3 5 83 101 0 2000000001 a b c r q a128276h2_chk96
        pa pb pc pr pq h3 ha0u hb18l hb19u hc0 hcbig hab hbc hcr hrq hne hb'
    exact a128276h2_aloop_sound 3 5 101 2000000001 0 2000000001 a b c r q a128276h2_chk97
      pa pb pc pr pq h3 ha0u hb19l hbbig hc0 hcbig hab hbc hcr hrq hne hb'
  rcases Nat.lt_or_ge a 7 with ha1u | ha1l
  · rcases Nat.lt_or_ge b 11 with hb0u | hb0l
    · rcases Nat.lt_or_ge c 13 with hc0u | hc0l
      · exact a128276h2_aloop_sound 5 7 0 11 0 13 a b c r q a128276h2_chk98
          pa pb pc pr pq ha0l ha1u hb0 hb0u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 17 with hc1u | hc1l
      · exact a128276h2_aloop_sound 5 7 0 11 13 17 a b c r q a128276h2_chk99
          pa pb pc pr pq ha0l ha1u hb0 hb0u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 23 with hc2u | hc2l
      · exact a128276h2_aloop_sound 5 7 0 11 17 23 a b c r q a128276h2_chk100
          pa pb pc pr pq ha0l ha1u hb0 hb0u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 31 with hc3u | hc3l
      · exact a128276h2_aloop_sound 5 7 0 11 23 31 a b c r q a128276h2_chk101
          pa pb pc pr pq ha0l ha1u hb0 hb0u hc2l hc3u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 43 with hc4u | hc4l
      · exact a128276h2_aloop_sound 5 7 0 11 31 43 a b c r q a128276h2_chk102
          pa pb pc pr pq ha0l ha1u hb0 hb0u hc3l hc4u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 59 with hc5u | hc5l
      · exact a128276h2_aloop_sound 5 7 0 11 43 59 a b c r q a128276h2_chk103
          pa pb pc pr pq ha0l ha1u hb0 hb0u hc4l hc5u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 73 with hc6u | hc6l
      · exact a128276h2_aloop_sound 5 7 0 11 59 73 a b c r q a128276h2_chk104
          pa pb pc pr pq ha0l ha1u hb0 hb0u hc5l hc6u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 101 with hc7u | hc7l
      · exact a128276h2_aloop_sound 5 7 0 11 73 101 a b c r q a128276h2_chk105
          pa pb pc pr pq ha0l ha1u hb0 hb0u hc6l hc7u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 137 with hc8u | hc8l
      · exact a128276h2_aloop_sound 5 7 0 11 101 137 a b c r q a128276h2_chk106
          pa pb pc pr pq ha0l ha1u hb0 hb0u hc7l hc8u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 193 with hc9u | hc9l
      · exact a128276h2_aloop_sound 5 7 0 11 137 193 a b c r q a128276h2_chk107
          pa pb pc pr pq ha0l ha1u hb0 hb0u hc8l hc9u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 5 7 0 11 193 2000000001 a b c r q a128276h2_chk108
        pa pb pc pr pq ha0l ha1u hb0 hb0u hc9l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 13 with hb1u | hb1l
    · rcases Nat.lt_or_ge c 19 with hc0u | hc0l
      · exact a128276h2_aloop_sound 5 7 11 13 0 19 a b c r q a128276h2_chk109
          pa pb pc pr pq ha0l ha1u hb0l hb1u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 31 with hc1u | hc1l
      · exact a128276h2_aloop_sound 5 7 11 13 19 31 a b c r q a128276h2_chk110
          pa pb pc pr pq ha0l ha1u hb0l hb1u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 47 with hc2u | hc2l
      · exact a128276h2_aloop_sound 5 7 11 13 31 47 a b c r q a128276h2_chk111
          pa pb pc pr pq ha0l ha1u hb0l hb1u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 71 with hc3u | hc3l
      · exact a128276h2_aloop_sound 5 7 11 13 47 71 a b c r q a128276h2_chk112
          pa pb pc pr pq ha0l ha1u hb0l hb1u hc2l hc3u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 103 with hc4u | hc4l
      · exact a128276h2_aloop_sound 5 7 11 13 71 103 a b c r q a128276h2_chk113
          pa pb pc pr pq ha0l ha1u hb0l hb1u hc3l hc4u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 163 with hc5u | hc5l
      · exact a128276h2_aloop_sound 5 7 11 13 103 163 a b c r q a128276h2_chk114
          pa pb pc pr pq ha0l ha1u hb0l hb1u hc4l hc5u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 5 7 11 13 163 2000000001 a b c r q a128276h2_chk115
        pa pb pc pr pq ha0l ha1u hb0l hb1u hc5l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 17 with hb2u | hb2l
    · rcases Nat.lt_or_ge c 29 with hc0u | hc0l
      · exact a128276h2_aloop_sound 5 7 13 17 0 29 a b c r q a128276h2_chk116
          pa pb pc pr pq ha0l ha1u hb1l hb2u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 43 with hc1u | hc1l
      · exact a128276h2_aloop_sound 5 7 13 17 29 43 a b c r q a128276h2_chk117
          pa pb pc pr pq ha0l ha1u hb1l hb2u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 67 with hc2u | hc2l
      · exact a128276h2_aloop_sound 5 7 13 17 43 67 a b c r q a128276h2_chk118
          pa pb pc pr pq ha0l ha1u hb1l hb2u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 103 with hc3u | hc3l
      · exact a128276h2_aloop_sound 5 7 13 17 67 103 a b c r q a128276h2_chk119
          pa pb pc pr pq ha0l ha1u hb1l hb2u hc2l hc3u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 179 with hc4u | hc4l
      · exact a128276h2_aloop_sound 5 7 13 17 103 179 a b c r q a128276h2_chk120
          pa pb pc pr pq ha0l ha1u hb1l hb2u hc3l hc4u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 5 7 13 17 179 2000000001 a b c r q a128276h2_chk121
        pa pb pc pr pq ha0l ha1u hb1l hb2u hc4l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 19 with hb3u | hb3l
    · rcases Nat.lt_or_ge c 37 with hc0u | hc0l
      · exact a128276h2_aloop_sound 5 7 17 19 0 37 a b c r q a128276h2_chk122
          pa pb pc pr pq ha0l ha1u hb2l hb3u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 61 with hc1u | hc1l
      · exact a128276h2_aloop_sound 5 7 17 19 37 61 a b c r q a128276h2_chk123
          pa pb pc pr pq ha0l ha1u hb2l hb3u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 103 with hc2u | hc2l
      · exact a128276h2_aloop_sound 5 7 17 19 61 103 a b c r q a128276h2_chk124
          pa pb pc pr pq ha0l ha1u hb2l hb3u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 233 with hc3u | hc3l
      · exact a128276h2_aloop_sound 5 7 17 19 103 233 a b c r q a128276h2_chk125
          pa pb pc pr pq ha0l ha1u hb2l hb3u hc2l hc3u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 5 7 17 19 233 2000000001 a b c r q a128276h2_chk126
        pa pb pc pr pq ha0l ha1u hb2l hb3u hc3l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 23 with hb4u | hb4l
    · rcases Nat.lt_or_ge c 43 with hc0u | hc0l
      · exact a128276h2_aloop_sound 5 7 19 23 0 43 a b c r q a128276h2_chk127
          pa pb pc pr pq ha0l ha1u hb3l hb4u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 73 with hc1u | hc1l
      · exact a128276h2_aloop_sound 5 7 19 23 43 73 a b c r q a128276h2_chk128
          pa pb pc pr pq ha0l ha1u hb3l hb4u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 139 with hc2u | hc2l
      · exact a128276h2_aloop_sound 5 7 19 23 73 139 a b c r q a128276h2_chk129
          pa pb pc pr pq ha0l ha1u hb3l hb4u hc1l hc2u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 5 7 19 23 139 2000000001 a b c r q a128276h2_chk130
        pa pb pc pr pq ha0l ha1u hb3l hb4u hc2l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 29 with hb5u | hb5l
    · rcases Nat.lt_or_ge c 53 with hc0u | hc0l
      · exact a128276h2_aloop_sound 5 7 23 29 0 53 a b c r q a128276h2_chk131
          pa pb pc pr pq ha0l ha1u hb4l hb5u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 101 with hc1u | hc1l
      · exact a128276h2_aloop_sound 5 7 23 29 53 101 a b c r q a128276h2_chk132
          pa pb pc pr pq ha0l ha1u hb4l hb5u hc0l hc1u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 5 7 23 29 101 2000000001 a b c r q a128276h2_chk133
        pa pb pc pr pq ha0l ha1u hb4l hb5u hc1l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 31 with hb6u | hb6l
    · rcases Nat.lt_or_ge c 67 with hc0u | hc0l
      · exact a128276h2_aloop_sound 5 7 29 31 0 67 a b c r q a128276h2_chk134
          pa pb pc pr pq ha0l ha1u hb5l hb6u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 163 with hc1u | hc1l
      · exact a128276h2_aloop_sound 5 7 29 31 67 163 a b c r q a128276h2_chk135
          pa pb pc pr pq ha0l ha1u hb5l hb6u hc0l hc1u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 5 7 29 31 163 2000000001 a b c r q a128276h2_chk136
        pa pb pc pr pq ha0l ha1u hb5l hb6u hc1l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 37 with hb7u | hb7l
    · rcases Nat.lt_or_ge c 73 with hc0u | hc0l
      · exact a128276h2_aloop_sound 5 7 31 37 0 73 a b c r q a128276h2_chk137
          pa pb pc pr pq ha0l ha1u hb6l hb7u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 5 7 31 37 73 2000000001 a b c r q a128276h2_chk138
        pa pb pc pr pq ha0l ha1u hb6l hb7u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 41 with hb8u | hb8l
    · rcases Nat.lt_or_ge c 97 with hc0u | hc0l
      · exact a128276h2_aloop_sound 5 7 37 41 0 97 a b c r q a128276h2_chk139
          pa pb pc pr pq ha0l ha1u hb7l hb8u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 5 7 37 41 97 2000000001 a b c r q a128276h2_chk140
        pa pb pc pr pq ha0l ha1u hb7l hb8u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 43 with hb9u | hb9l
    · rcases Nat.lt_or_ge c 113 with hc0u | hc0l
      · exact a128276h2_aloop_sound 5 7 41 43 0 113 a b c r q a128276h2_chk141
          pa pb pc pr pq ha0l ha1u hb8l hb9u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 5 7 41 43 113 2000000001 a b c r q a128276h2_chk142
        pa pb pc pr pq ha0l ha1u hb8l hb9u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 47 with hb10u | hb10l
    · rcases Nat.lt_or_ge c 149 with hc0u | hc0l
      · exact a128276h2_aloop_sound 5 7 43 47 0 149 a b c r q a128276h2_chk143
          pa pb pc pr pq ha0l ha1u hb9l hb10u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 5 7 43 47 149 2000000001 a b c r q a128276h2_chk144
        pa pb pc pr pq ha0l ha1u hb9l hb10u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 53 with hb11u | hb11l
    · exact a128276h2_aloop_sound 5 7 47 53 0 2000000001 a b c r q a128276h2_chk145
        pa pb pc pr pq ha0l ha1u hb10l hb11u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 59 with hb12u | hb12l
    · exact a128276h2_aloop_sound 5 7 53 59 0 2000000001 a b c r q a128276h2_chk146
        pa pb pc pr pq ha0l ha1u hb11l hb12u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 61 with hb13u | hb13l
    · exact a128276h2_aloop_sound 5 7 59 61 0 2000000001 a b c r q a128276h2_chk147
        pa pb pc pr pq ha0l ha1u hb12l hb13u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 71 with hb14u | hb14l
    · exact a128276h2_aloop_sound 5 7 61 71 0 2000000001 a b c r q a128276h2_chk148
        pa pb pc pr pq ha0l ha1u hb13l hb14u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 83 with hb15u | hb15l
    · exact a128276h2_aloop_sound 5 7 71 83 0 2000000001 a b c r q a128276h2_chk149
        pa pb pc pr pq ha0l ha1u hb14l hb15u hc0 hcbig hab hbc hcr hrq hne hb'
    exact a128276h2_aloop_sound 5 7 83 2000000001 0 2000000001 a b c r q a128276h2_chk150
      pa pb pc pr pq ha0l ha1u hb15l hbbig hc0 hcbig hab hbc hcr hrq hne hb'
  rcases Nat.lt_or_ge a 11 with ha2u | ha2l
  · rcases Nat.lt_or_ge b 13 with hb0u | hb0l
    · rcases Nat.lt_or_ge c 23 with hc0u | hc0l
      · exact a128276h2_aloop_sound 7 11 0 13 0 23 a b c r q a128276h2_chk151
          pa pb pc pr pq ha1l ha2u hb0 hb0u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 41 with hc1u | hc1l
      · exact a128276h2_aloop_sound 7 11 0 13 23 41 a b c r q a128276h2_chk152
          pa pb pc pr pq ha1l ha2u hb0 hb0u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 67 with hc2u | hc2l
      · exact a128276h2_aloop_sound 7 11 0 13 41 67 a b c r q a128276h2_chk153
          pa pb pc pr pq ha1l ha2u hb0 hb0u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 107 with hc3u | hc3l
      · exact a128276h2_aloop_sound 7 11 0 13 67 107 a b c r q a128276h2_chk154
          pa pb pc pr pq ha1l ha2u hb0 hb0u hc2l hc3u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 227 with hc4u | hc4l
      · exact a128276h2_aloop_sound 7 11 0 13 107 227 a b c r q a128276h2_chk155
          pa pb pc pr pq ha1l ha2u hb0 hb0u hc3l hc4u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 7 11 0 13 227 2000000001 a b c r q a128276h2_chk156
        pa pb pc pr pq ha1l ha2u hb0 hb0u hc4l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 17 with hb1u | hb1l
    · rcases Nat.lt_or_ge c 29 with hc0u | hc0l
      · exact a128276h2_aloop_sound 7 11 13 17 0 29 a b c r q a128276h2_chk157
          pa pb pc pr pq ha1l ha2u hb0l hb1u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 47 with hc1u | hc1l
      · exact a128276h2_aloop_sound 7 11 13 17 29 47 a b c r q a128276h2_chk158
          pa pb pc pr pq ha1l ha2u hb0l hb1u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 83 with hc2u | hc2l
      · exact a128276h2_aloop_sound 7 11 13 17 47 83 a b c r q a128276h2_chk159
          pa pb pc pr pq ha1l ha2u hb0l hb1u hc1l hc2u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 163 with hc3u | hc3l
      · exact a128276h2_aloop_sound 7 11 13 17 83 163 a b c r q a128276h2_chk160
          pa pb pc pr pq ha1l ha2u hb0l hb1u hc2l hc3u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 7 11 13 17 163 2000000001 a b c r q a128276h2_chk161
        pa pb pc pr pq ha1l ha2u hb0l hb1u hc3l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 19 with hb2u | hb2l
    · rcases Nat.lt_or_ge c 41 with hc0u | hc0l
      · exact a128276h2_aloop_sound 7 11 17 19 0 41 a b c r q a128276h2_chk162
          pa pb pc pr pq ha1l ha2u hb1l hb2u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 73 with hc1u | hc1l
      · exact a128276h2_aloop_sound 7 11 17 19 41 73 a b c r q a128276h2_chk163
          pa pb pc pr pq ha1l ha2u hb1l hb2u hc0l hc1u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 173 with hc2u | hc2l
      · exact a128276h2_aloop_sound 7 11 17 19 73 173 a b c r q a128276h2_chk164
          pa pb pc pr pq ha1l ha2u hb1l hb2u hc1l hc2u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 7 11 17 19 173 2000000001 a b c r q a128276h2_chk165
        pa pb pc pr pq ha1l ha2u hb1l hb2u hc2l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 23 with hb3u | hb3l
    · rcases Nat.lt_or_ge c 47 with hc0u | hc0l
      · exact a128276h2_aloop_sound 7 11 19 23 0 47 a b c r q a128276h2_chk166
          pa pb pc pr pq ha1l ha2u hb2l hb3u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 101 with hc1u | hc1l
      · exact a128276h2_aloop_sound 7 11 19 23 47 101 a b c r q a128276h2_chk167
          pa pb pc pr pq ha1l ha2u hb2l hb3u hc0l hc1u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 7 11 19 23 101 2000000001 a b c r q a128276h2_chk168
        pa pb pc pr pq ha1l ha2u hb2l hb3u hc1l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 29 with hb4u | hb4l
    · rcases Nat.lt_or_ge c 61 with hc0u | hc0l
      · exact a128276h2_aloop_sound 7 11 23 29 0 61 a b c r q a128276h2_chk169
          pa pb pc pr pq ha1l ha2u hb3l hb4u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 163 with hc1u | hc1l
      · exact a128276h2_aloop_sound 7 11 23 29 61 163 a b c r q a128276h2_chk170
          pa pb pc pr pq ha1l ha2u hb3l hb4u hc0l hc1u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 7 11 23 29 163 2000000001 a b c r q a128276h2_chk171
        pa pb pc pr pq ha1l ha2u hb3l hb4u hc1l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 31 with hb5u | hb5l
    · rcases Nat.lt_or_ge c 79 with hc0u | hc0l
      · exact a128276h2_aloop_sound 7 11 29 31 0 79 a b c r q a128276h2_chk172
          pa pb pc pr pq ha1l ha2u hb4l hb5u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 7 11 29 31 79 2000000001 a b c r q a128276h2_chk173
        pa pb pc pr pq ha1l ha2u hb4l hb5u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 37 with hb6u | hb6l
    · rcases Nat.lt_or_ge c 97 with hc0u | hc0l
      · exact a128276h2_aloop_sound 7 11 31 37 0 97 a b c r q a128276h2_chk174
          pa pb pc pr pq ha1l ha2u hb5l hb6u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 7 11 31 37 97 2000000001 a b c r q a128276h2_chk175
        pa pb pc pr pq ha1l ha2u hb5l hb6u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 41 with hb7u | hb7l
    · rcases Nat.lt_or_ge c 139 with hc0u | hc0l
      · exact a128276h2_aloop_sound 7 11 37 41 0 139 a b c r q a128276h2_chk176
          pa pb pc pr pq ha1l ha2u hb6l hb7u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 7 11 37 41 139 2000000001 a b c r q a128276h2_chk177
        pa pb pc pr pq ha1l ha2u hb6l hb7u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 43 with hb8u | hb8l
    · exact a128276h2_aloop_sound 7 11 41 43 0 2000000001 a b c r q a128276h2_chk178
        pa pb pc pr pq ha1l ha2u hb7l hb8u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 47 with hb9u | hb9l
    · exact a128276h2_aloop_sound 7 11 43 47 0 2000000001 a b c r q a128276h2_chk179
        pa pb pc pr pq ha1l ha2u hb8l hb9u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 53 with hb10u | hb10l
    · exact a128276h2_aloop_sound 7 11 47 53 0 2000000001 a b c r q a128276h2_chk180
        pa pb pc pr pq ha1l ha2u hb9l hb10u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 61 with hb11u | hb11l
    · exact a128276h2_aloop_sound 7 11 53 61 0 2000000001 a b c r q a128276h2_chk181
        pa pb pc pr pq ha1l ha2u hb10l hb11u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 73 with hb12u | hb12l
    · exact a128276h2_aloop_sound 7 11 61 73 0 2000000001 a b c r q a128276h2_chk182
        pa pb pc pr pq ha1l ha2u hb11l hb12u hc0 hcbig hab hbc hcr hrq hne hb'
    exact a128276h2_aloop_sound 7 11 73 2000000001 0 2000000001 a b c r q a128276h2_chk183
      pa pb pc pr pq ha1l ha2u hb12l hbbig hc0 hcbig hab hbc hcr hrq hne hb'
  rcases Nat.lt_or_ge a 13 with ha3u | ha3l
  · rcases Nat.lt_or_ge b 17 with hb0u | hb0l
    · rcases Nat.lt_or_ge c 37 with hc0u | hc0l
      · exact a128276h2_aloop_sound 11 13 0 17 0 37 a b c r q a128276h2_chk184
          pa pb pc pr pq ha2l ha3u hb0 hb0u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 73 with hc1u | hc1l
      · exact a128276h2_aloop_sound 11 13 0 17 37 73 a b c r q a128276h2_chk185
          pa pb pc pr pq ha2l ha3u hb0 hb0u hc0l hc1u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 11 13 0 17 73 2000000001 a b c r q a128276h2_chk186
        pa pb pc pr pq ha2l ha3u hb0 hb0u hc1l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 19 with hb1u | hb1l
    · rcases Nat.lt_or_ge c 47 with hc0u | hc0l
      · exact a128276h2_aloop_sound 11 13 17 19 0 47 a b c r q a128276h2_chk187
          pa pb pc pr pq ha2l ha3u hb0l hb1u hc0 hc0u hab hbc hcr hrq hne hb'
      rcases Nat.lt_or_ge c 113 with hc1u | hc1l
      · exact a128276h2_aloop_sound 11 13 17 19 47 113 a b c r q a128276h2_chk188
          pa pb pc pr pq ha2l ha3u hb0l hb1u hc0l hc1u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 11 13 17 19 113 2000000001 a b c r q a128276h2_chk189
        pa pb pc pr pq ha2l ha3u hb0l hb1u hc1l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 23 with hb2u | hb2l
    · rcases Nat.lt_or_ge c 61 with hc0u | hc0l
      · exact a128276h2_aloop_sound 11 13 19 23 0 61 a b c r q a128276h2_chk190
          pa pb pc pr pq ha2l ha3u hb1l hb2u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 11 13 19 23 61 2000000001 a b c r q a128276h2_chk191
        pa pb pc pr pq ha2l ha3u hb1l hb2u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 29 with hb3u | hb3l
    · rcases Nat.lt_or_ge c 79 with hc0u | hc0l
      · exact a128276h2_aloop_sound 11 13 23 29 0 79 a b c r q a128276h2_chk192
          pa pb pc pr pq ha2l ha3u hb2l hb3u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 11 13 23 29 79 2000000001 a b c r q a128276h2_chk193
        pa pb pc pr pq ha2l ha3u hb2l hb3u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 31 with hb4u | hb4l
    · rcases Nat.lt_or_ge c 113 with hc0u | hc0l
      · exact a128276h2_aloop_sound 11 13 29 31 0 113 a b c r q a128276h2_chk194
          pa pb pc pr pq ha2l ha3u hb3l hb4u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 11 13 29 31 113 2000000001 a b c r q a128276h2_chk195
        pa pb pc pr pq ha2l ha3u hb3l hb4u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 37 with hb5u | hb5l
    · exact a128276h2_aloop_sound 11 13 31 37 0 2000000001 a b c r q a128276h2_chk196
        pa pb pc pr pq ha2l ha3u hb4l hb5u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 41 with hb6u | hb6l
    · exact a128276h2_aloop_sound 11 13 37 41 0 2000000001 a b c r q a128276h2_chk197
        pa pb pc pr pq ha2l ha3u hb5l hb6u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 43 with hb7u | hb7l
    · exact a128276h2_aloop_sound 11 13 41 43 0 2000000001 a b c r q a128276h2_chk198
        pa pb pc pr pq ha2l ha3u hb6l hb7u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 53 with hb8u | hb8l
    · exact a128276h2_aloop_sound 11 13 43 53 0 2000000001 a b c r q a128276h2_chk199
        pa pb pc pr pq ha2l ha3u hb7l hb8u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 71 with hb9u | hb9l
    · exact a128276h2_aloop_sound 11 13 53 71 0 2000000001 a b c r q a128276h2_chk200
        pa pb pc pr pq ha2l ha3u hb8l hb9u hc0 hcbig hab hbc hcr hrq hne hb'
    exact a128276h2_aloop_sound 11 13 71 2000000001 0 2000000001 a b c r q a128276h2_chk201
      pa pb pc pr pq ha2l ha3u hb9l hbbig hc0 hcbig hab hbc hcr hrq hne hb'
  rcases Nat.lt_or_ge a 17 with ha4u | ha4l
  · rcases Nat.lt_or_ge b 19 with hb0u | hb0l
    · rcases Nat.lt_or_ge c 53 with hc0u | hc0l
      · exact a128276h2_aloop_sound 13 17 0 19 0 53 a b c r q a128276h2_chk202
          pa pb pc pr pq ha3l ha4u hb0 hb0u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 13 17 0 19 53 2000000001 a b c r q a128276h2_chk203
        pa pb pc pr pq ha3l ha4u hb0 hb0u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 23 with hb1u | hb1l
    · rcases Nat.lt_or_ge c 67 with hc0u | hc0l
      · exact a128276h2_aloop_sound 13 17 19 23 0 67 a b c r q a128276h2_chk204
          pa pb pc pr pq ha3l ha4u hb0l hb1u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 13 17 19 23 67 2000000001 a b c r q a128276h2_chk205
        pa pb pc pr pq ha3l ha4u hb0l hb1u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 29 with hb2u | hb2l
    · rcases Nat.lt_or_ge c 89 with hc0u | hc0l
      · exact a128276h2_aloop_sound 13 17 23 29 0 89 a b c r q a128276h2_chk206
          pa pb pc pr pq ha3l ha4u hb1l hb2u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 13 17 23 29 89 2000000001 a b c r q a128276h2_chk207
        pa pb pc pr pq ha3l ha4u hb1l hb2u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 31 with hb3u | hb3l
    · exact a128276h2_aloop_sound 13 17 29 31 0 2000000001 a b c r q a128276h2_chk208
        pa pb pc pr pq ha3l ha4u hb2l hb3u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 37 with hb4u | hb4l
    · exact a128276h2_aloop_sound 13 17 31 37 0 2000000001 a b c r q a128276h2_chk209
        pa pb pc pr pq ha3l ha4u hb3l hb4u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 41 with hb5u | hb5l
    · exact a128276h2_aloop_sound 13 17 37 41 0 2000000001 a b c r q a128276h2_chk210
        pa pb pc pr pq ha3l ha4u hb4l hb5u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 47 with hb6u | hb6l
    · exact a128276h2_aloop_sound 13 17 41 47 0 2000000001 a b c r q a128276h2_chk211
        pa pb pc pr pq ha3l ha4u hb5l hb6u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 67 with hb7u | hb7l
    · exact a128276h2_aloop_sound 13 17 47 67 0 2000000001 a b c r q a128276h2_chk212
        pa pb pc pr pq ha3l ha4u hb6l hb7u hc0 hcbig hab hbc hcr hrq hne hb'
    exact a128276h2_aloop_sound 13 17 67 2000000001 0 2000000001 a b c r q a128276h2_chk213
      pa pb pc pr pq ha3l ha4u hb7l hbbig hc0 hcbig hab hbc hcr hrq hne hb'
  rcases Nat.lt_or_ge a 19 with ha5u | ha5l
  · rcases Nat.lt_or_ge b 23 with hb0u | hb0l
    · rcases Nat.lt_or_ge c 79 with hc0u | hc0l
      · exact a128276h2_aloop_sound 17 19 0 23 0 79 a b c r q a128276h2_chk214
          pa pb pc pr pq ha4l ha5u hb0 hb0u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 17 19 0 23 79 2000000001 a b c r q a128276h2_chk215
        pa pb pc pr pq ha4l ha5u hb0 hb0u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 29 with hb1u | hb1l
    · rcases Nat.lt_or_ge c 137 with hc0u | hc0l
      · exact a128276h2_aloop_sound 17 19 23 29 0 137 a b c r q a128276h2_chk216
          pa pb pc pr pq ha4l ha5u hb0l hb1u hc0 hc0u hab hbc hcr hrq hne hb'
      exact a128276h2_aloop_sound 17 19 23 29 137 2000000001 a b c r q a128276h2_chk217
        pa pb pc pr pq ha4l ha5u hb0l hb1u hc0l hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 31 with hb2u | hb2l
    · exact a128276h2_aloop_sound 17 19 29 31 0 2000000001 a b c r q a128276h2_chk218
        pa pb pc pr pq ha4l ha5u hb1l hb2u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 37 with hb3u | hb3l
    · exact a128276h2_aloop_sound 17 19 31 37 0 2000000001 a b c r q a128276h2_chk219
        pa pb pc pr pq ha4l ha5u hb2l hb3u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 43 with hb4u | hb4l
    · exact a128276h2_aloop_sound 17 19 37 43 0 2000000001 a b c r q a128276h2_chk220
        pa pb pc pr pq ha4l ha5u hb3l hb4u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 67 with hb5u | hb5l
    · exact a128276h2_aloop_sound 17 19 43 67 0 2000000001 a b c r q a128276h2_chk221
        pa pb pc pr pq ha4l ha5u hb4l hb5u hc0 hcbig hab hbc hcr hrq hne hb'
    exact a128276h2_aloop_sound 17 19 67 2000000001 0 2000000001 a b c r q a128276h2_chk222
      pa pb pc pr pq ha4l ha5u hb5l hbbig hc0 hcbig hab hbc hcr hrq hne hb'
  rcases Nat.lt_or_ge a 23 with ha6u | ha6l
  · rcases Nat.lt_or_ge b 29 with hb0u | hb0l
    · exact a128276h2_aloop_sound 19 23 0 29 0 2000000001 a b c r q a128276h2_chk223
        pa pb pc pr pq ha5l ha6u hb0 hb0u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 31 with hb1u | hb1l
    · exact a128276h2_aloop_sound 19 23 29 31 0 2000000001 a b c r q a128276h2_chk224
        pa pb pc pr pq ha5l ha6u hb0l hb1u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 41 with hb2u | hb2l
    · exact a128276h2_aloop_sound 19 23 31 41 0 2000000001 a b c r q a128276h2_chk225
        pa pb pc pr pq ha5l ha6u hb1l hb2u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 59 with hb3u | hb3l
    · exact a128276h2_aloop_sound 19 23 41 59 0 2000000001 a b c r q a128276h2_chk226
        pa pb pc pr pq ha5l ha6u hb2l hb3u hc0 hcbig hab hbc hcr hrq hne hb'
    exact a128276h2_aloop_sound 19 23 59 2000000001 0 2000000001 a b c r q a128276h2_chk227
      pa pb pc pr pq ha5l ha6u hb3l hbbig hc0 hcbig hab hbc hcr hrq hne hb'
  rcases Nat.lt_or_ge a 29 with ha7u | ha7l
  · rcases Nat.lt_or_ge b 31 with hb0u | hb0l
    · exact a128276h2_aloop_sound 23 29 0 31 0 2000000001 a b c r q a128276h2_chk228
        pa pb pc pr pq ha6l ha7u hb0 hb0u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 41 with hb1u | hb1l
    · exact a128276h2_aloop_sound 23 29 31 41 0 2000000001 a b c r q a128276h2_chk229
        pa pb pc pr pq ha6l ha7u hb0l hb1u hc0 hcbig hab hbc hcr hrq hne hb'
    rcases Nat.lt_or_ge b 71 with hb2u | hb2l
    · exact a128276h2_aloop_sound 23 29 41 71 0 2000000001 a b c r q a128276h2_chk230
        pa pb pc pr pq ha6l ha7u hb1l hb2u hc0 hcbig hab hbc hcr hrq hne hb'
    exact a128276h2_aloop_sound 23 29 71 2000000001 0 2000000001 a b c r q a128276h2_chk231
      pa pb pc pr pq ha6l ha7u hb2l hbbig hc0 hcbig hab hbc hcr hrq hne hb'
  rcases Nat.lt_or_ge a 31 with ha8u | ha8l
  · rcases Nat.lt_or_ge b 43 with hb0u | hb0l
    · exact a128276h2_aloop_sound 29 31 0 43 0 2000000001 a b c r q a128276h2_chk232
        pa pb pc pr pq ha7l ha8u hb0 hb0u hc0 hcbig hab hbc hcr hrq hne hb'
    exact a128276h2_aloop_sound 29 31 43 2000000001 0 2000000001 a b c r q a128276h2_chk233
      pa pb pc pr pq ha7l ha8u hb0l hbbig hc0 hcbig hab hbc hcr hrq hne hb'
  rcases Nat.lt_or_ge a 37 with ha9u | ha9l
  · exact a128276h2_aloop_sound 31 37 0 2000000001 0 2000000001 a b c r q a128276h2_chk234
      pa pb pc pr pq ha8l ha9u hb0 hbbig hc0 hcbig hab hbc hcr hrq hne hb'
  rcases Nat.lt_or_ge a 47 with ha10u | ha10l
  · exact a128276h2_aloop_sound 37 47 0 2000000001 0 2000000001 a b c r q a128276h2_chk235
      pa pb pc pr pq ha9l ha10u hb0 hbbig hc0 hcbig hab hbc hcr hrq hne hb'
  exact a128276h2_aloop_sound 47 2000000001 0 2000000001 0 2000000001 a b c r q a128276h2_chk236
    pa pb pc pr pq ha10l habig hb0 hbbig hc0 hcbig hab hbc hcr hrq hne hb'
