import OMAReductions.R_oeis_a128276_R1
import Mathlib

/-! For every pair of primes `7 < r < q` with `105 r q ≤ 2 * 10 ^ 9` a small prime divides
`d + e` for some divisor pair of `210 r q`. A kernel computation sieves the primes `q` and
clears, for each modulus `t`, the residue classes covered by the divisor pairs of `210 r`. -/

/-- Comb with `2 ^ k` teeth of period `t`, built by doubling. -/
def a128276_comb (t k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun i c => Nat.add c (Nat.shiftLeft c (Nat.mul t (Nat.pow 2 i)))) k

/-- Bit mask of the residues `y * (product of a sublist of ws) mod t`. -/
def a128276_rm (t : ℕ) : List ℕ → ℕ → ℕ
  | [], y => Nat.shiftLeft 1 y
  | w :: ws, y => Nat.lor (a128276_rm t ws y) (a128276_rm t ws (Nat.mod (Nat.mul y w) t))

/-- The same mask for five factors, unfolded. -/
def a128276_rm5 (t w1 w2 w3 w4 w5 y : ℕ) : ℕ :=
  (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 y) (Nat.shiftLeft 1 (Nat.mod (Nat.mul y w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul y w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w4) t) w5) t)))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul y w3) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w3) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w3) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w3) t) w4) t) w5) t))))) (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul y w2) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w4) t) w5) t)))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w3) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w3) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w3) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w2) t) w3) t) w4) t) w5) t)))))) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul y w1) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w4) t) w5) t)))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w3) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w3) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w3) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w3) t) w4) t) w5) t))))) (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w4) t) w5) t)))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w3) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w3) t) w5) t))) (Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w3) t) w4) t)) (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod (Nat.mul y w1) t) w2) t) w3) t) w4) t) w5) t)))))))

def a128276_sq (p t : ℕ) : ℕ := Nat.mod (Nat.mul p p) t

/-- Clear from `cand` every residue class mod `t` covered by a divisor pair of `N`. -/
def a128276_step (cand Q t a b c r N : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod N t) (Nat.sub t 2)) t) (Nat.mod N t)) t) 1)
    (Nat.xor cand (Nat.land cand (Nat.mul (a128276_comb t (Nat.succ (Nat.log2 (Nat.div Q t))))
      (a128276_rm5 t (Nat.mod 4 t) (a128276_sq a t) (a128276_sq b t) (a128276_sq c t) (a128276_sq r t)
        (Nat.mod (Nat.sub t (Nat.mod (Nat.pow (Nat.mod N t) (Nat.sub t 2)) t)) t)))))
    cand

/-- Run `step` over the moduli `ts` until no candidate is left. -/
noncomputable def a128276_loopT (Q a b c r N : ℕ) (ts : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun cand => Nat.beq cand 0)
    (fun t _ ih cand => Nat.beq cand 0 || ih (a128276_step cand Q t a b c r N)) ts

def a128276_T : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]

def a128276_L : ℕ := 1731602

def a128276_sp : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307]

/-- Bits `lo, ..., hi - 1`. -/
def a128276_mask (lo hi : ℕ) : ℕ := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub hi lo)) 1) lo

def a128276_sieveStep (acc p : ℕ) : ℕ :=
  Nat.xor acc (Nat.land acc
    (Nat.shiftLeft (a128276_comb p (Nat.succ (Nat.log2 (Nat.div a128276_L p)))) (Nat.mul 2 p)))

/-- Every prime up to `L` is a bit of `S`. -/
def a128276_S : ℕ := List.foldl a128276_sieveStep (a128276_mask 2 (Nat.succ a128276_L)) a128276_sp

def a128276_SB : ℕ := Nat.land a128276_S (a128276_mask 0 4401)

/-- All primes `q` with `r < q` and `a * b * c * r * q ≤ 2 * 10 ^ 9` are covered. -/
noncomputable def a128276_pre (a b c r : ℕ) : Bool :=
  Nat.blt 52441 (Nat.mul (Nat.mul 8 (Nat.mul (Nat.mul (Nat.mul a b) c) r)) (Nat.succ r)) &&
  Nat.ble (Nat.div 2000000000 (Nat.mul (Nat.mul (Nat.mul a b) c) r)) a128276_L &&
    a128276_loopT (Nat.div 2000000000 (Nat.mul (Nat.mul (Nat.mul a b) c) r)) a b c r
      (Nat.mul 2 (Nat.mul (Nat.mul (Nat.mul a b) c) r)) a128276_T
      (Nat.land a128276_S (a128276_mask (Nat.succ r)
        (Nat.succ (Nat.div 2000000000 (Nat.mul (Nat.mul (Nat.mul a b) c) r)))))

/-- Scan `x, x + 1, ...` until `stop` holds, requiring `f` on the way. -/
def a128276_up (stop f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun x => stop x)
    (fun _ ih x => stop x || (f x && ih (Nat.succ x))) fuel

noncomputable def a128276_rloop (a b c r0 r1 : ℕ) : Bool :=
  a128276_up (fun r => Nat.blt 2000000000 (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) c) r) (Nat.succ r)) ||
      Nat.ble r1 r)
    (fun r => Nat.ble r 4400 && (!(Nat.testBit a128276_SB r) || a128276_pre a b c r)) 5000 r0

theorem a128276_comb_succ (t k : ℕ) :
    a128276_comb t (k + 1) = 2 ^ (t * 2 ^ k) * a128276_comb t k + a128276_comb t k := by
  show Nat.add (a128276_comb t k) (Nat.shiftLeft (a128276_comb t k) (Nat.mul t (Nat.pow 2 k))) = _
  rw [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_eq, Nat.pow_eq]
  ring

theorem a128276_comb_geom (t : ℕ) : ∀ k, a128276_comb t k * (2 ^ t - 1) + 1 = 2 ^ (t * 2 ^ k) := by
  intro k
  induction k with
  | zero =>
    show 1 * (2 ^ t - 1) + 1 = 2 ^ (t * 2 ^ 0)
    rw [pow_zero, mul_one, one_mul, Nat.sub_add_cancel Nat.one_le_two_pow]
  | succ k ih =>
    rw [a128276_comb_succ]
    have e : t * 2 ^ (k + 1) = t * 2 ^ k + t * 2 ^ k := by rw [pow_succ]; ring
    rw [e, pow_add]
    calc (2 ^ (t * 2 ^ k) * a128276_comb t k + a128276_comb t k) * (2 ^ t - 1) + 1
        = 2 ^ (t * 2 ^ k) * (a128276_comb t k * (2 ^ t - 1)) + (a128276_comb t k * (2 ^ t - 1) + 1) := by ring
      _ = 2 ^ (t * 2 ^ k) * (a128276_comb t k * (2 ^ t - 1)) + 2 ^ (t * 2 ^ k) := by rw [ih]
      _ = 2 ^ (t * 2 ^ k) * (a128276_comb t k * (2 ^ t - 1) + 1) := by ring
      _ = 2 ^ (t * 2 ^ k) * 2 ^ (t * 2 ^ k) := by rw [ih]

theorem a128276_comb_bit (t R : ℕ) (ht : 0 < t) (hR : R < 2 ^ t) :
    ∀ k j, (a128276_comb t k * R).testBit j = true → R.testBit (j % t) = true := by
  intro k
  induction k with
  | zero =>
    intro j h
    have h0 : a128276_comb t 0 = 1 := rfl
    rw [h0, one_mul] at h
    have hj : j < t := by
      by_contra hj
      have hlt : R < 2 ^ j := lt_of_lt_of_le hR (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at h
      exact absurd h (by decide)
    rwa [Nat.mod_eq_of_lt hj]
  | succ k ih =>
    intro j h
    have hlt : a128276_comb t k * R < 2 ^ (t * 2 ^ k) := by
      have g := a128276_comb_geom t k
      have : a128276_comb t k * R ≤ a128276_comb t k * (2 ^ t - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    rw [a128276_comb_succ, add_mul, mul_assoc, Nat.testBit_two_pow_mul_add _ hlt] at h
    split_ifs at h with hj
    · exact ih j h
    · have := ih _ h
      rwa [Nat.sub_mul_mod (by omega)] at this

theorem a128276_rm_lt (t : ℕ) (ht : 0 < t) : ∀ (ws : List ℕ) (y : ℕ), y < t → a128276_rm t ws y < 2 ^ t := by
  intro ws
  induction ws with
  | nil =>
    intro y hy
    show Nat.shiftLeft 1 y < 2 ^ t
    rw [Nat.shiftLeft_eq', Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by norm_num) hy
  | cons w ws ih =>
    intro y hy
    show Nat.lor (a128276_rm t ws y) (a128276_rm t ws (Nat.mod (Nat.mul y w) t)) < 2 ^ t
    rw [Nat.lor_eq]
    exact Nat.or_lt_two_pow (ih y hy) (ih _ (Nat.mod_lt _ ht))

theorem a128276_rm_sound (t u : ℕ) : ∀ (ps : List ℕ) (y d0 e0 j : ℕ),
    ((y : ZMod t) = -((u : ZMod t) * e0 * e0)) →
    (a128276_rm t (ps.map (fun p => Nat.mod (Nat.mul p p) t)) y).testBit j = true →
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
    have h' : (Nat.lor (a128276_rm t (ps.map (fun p => Nat.mod (Nat.mul p p) t)) y)
        (a128276_rm t (ps.map (fun p => Nat.mod (Nat.mul p p) t))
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

theorem a128276_rm5_eq (t w1 w2 w3 w4 w5 y : ℕ) :
    a128276_rm5 t w1 w2 w3 w4 w5 y = a128276_rm t [w1, w2, w3, w4, w5] y := rfl

theorem a128276_step_sound (cand Q t a b c r N j : ℕ) (ht : 0 < t)
    (hN : N = 2 * (a * (b * (c * r))))
    (h1 : cand.testBit j = true) (h2 : (a128276_step cand Q t a b c r N).testBit j = false) :
    ∃ d e : ℕ, d * e = N ∧ t ∣ d * j + e := by
  unfold a128276_step at h2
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
    rw [Nat.mul_eq, a128276_rm5_eq] at h2
    have hy0 : Nat.mod (Nat.sub t u) t < t := Nat.mod_lt _ ht
    have hRlt := a128276_rm_lt t ht [Nat.mod 4 t, a128276_sq a t, a128276_sq b t, a128276_sq c t, a128276_sq r t] _ hy0
    have hR := a128276_comb_bit t _ ht hRlt _ j h2
    have hlist : [Nat.mod 4 t, a128276_sq a t, a128276_sq b t, a128276_sq c t, a128276_sq r t]
        = [2, a, b, c, r].map (fun p => Nat.mod (Nat.mul p p) t) := rfl
    rw [hlist] at hR
    have hy : ((Nat.mod (Nat.sub t u) t : ℕ) : ZMod t) = -((u : ZMod t) * (1 : ℕ) * (1 : ℕ)) := by
      show (((t - u) % t : ℕ) : ZMod t) = _
      rw [ZMod.natCast_mod, Nat.cast_sub hut.le, ZMod.natCast_self]
      push_cast
      ring
    obtain ⟨d, e, hde, hj⟩ := a128276_rm_sound t u [2, a, b, c, r] _ 1 1 (j % t) hy hR
    refine ⟨d, e, ?_, ?_⟩
    · rw [hde, hN]; simp only [List.prod_cons, List.prod_nil]; ring
    · rw [← ZMod.natCast_eq_zero_iff]
      rw [ZMod.natCast_mod] at hj
      have hN' : ((d * e : ℕ) : ZMod t) = (N : ZMod t) := by
        rw [hde, hN]; simp only [List.prod_cons, List.prod_nil]; ring_nf
      push_cast at hN' ⊢
      rw [hj]
      linear_combination (-(e : ZMod t)) * huN - (u : ZMod t) * (e : ZMod t) * hN'

theorem a128276_loopT_sound (Q a b c r N : ℕ) (hN : N = 2 * (a * (b * (c * r)))) :
    ∀ (ts : List ℕ) (cand : ℕ), (∀ t ∈ ts, 0 < t) → a128276_loopT Q a b c r N ts cand = true →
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
    have h' : (Nat.beq cand 0 || a128276_loopT Q a b c r N ts (a128276_step cand Q t a b c r N)) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · rw [Nat.eq_of_beq_eq_true h', Nat.zero_testBit] at hj
      exact absurd hj (by decide)
    · cases hs : (a128276_step cand Q t a b c r N).testBit j with
      | false =>
        exact ⟨t, (by simp), a128276_step_sound cand Q t a b c r N j
          (hpos t ((by simp))) hN hj hs⟩
      | true =>
        obtain ⟨t', ht', hc⟩ := ih _ (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) h' j hs
        exact ⟨t', List.mem_cons_of_mem _ ht', hc⟩

theorem a128276_mask_bit (lo hi j : ℕ) (h1 : lo ≤ j) (h2 : j < hi) :
    (a128276_mask lo hi).testBit j = true := by
  show (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub hi lo)) 1) lo).testBit j = true
  simp only [Nat.shiftLeft_eq', Nat.sub_eq, Nat.one_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem a128276_sieveStep_keep (acc p q : ℕ) (hp : 2 ≤ p) (hq : q.Prime) (h : acc.testBit q = true) :
    (a128276_sieveStep acc p).testBit q = true := by
  have e : a128276_sieveStep acc p = acc ^^^ (acc &&&
      ((a128276_comb p (Nat.succ (Nat.log2 (Nat.div a128276_L p))) * 1) <<< (2 * p))) := by
    rw [mul_one]; rfl
  have hbit : (((a128276_comb p (Nat.succ (Nat.log2 (Nat.div a128276_L p))) * 1) <<< (2 * p)).testBit q)
      = false := by
    rw [Nat.testBit_shiftLeft]
    by_cases hq2 : 2 * p ≤ q
    · cases hb : (a128276_comb p (Nat.succ (Nat.log2 (Nat.div a128276_L p))) * 1).testBit (q - 2 * p) with
      | false => simp
      | true =>
        exfalso
        have h1 := a128276_comb_bit p 1 (by omega) (Nat.one_lt_two_pow (by omega)) _ _ hb
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
        have hdvd : p ∣ q := by
          have h5 : p ∣ q - 2 * p := Nat.dvd_of_mod_eq_zero h1
          have h3 : q = (q - 2 * p) + p * 2 := by omega
          rw [h3]; exact dvd_add h5 (dvd_mul_right p 2)
        rcases (Nat.dvd_prime hq).mp hdvd with h4 | h4 <;> omega
    · simp [hq2]
  rw [e, Nat.testBit_xor, Nat.testBit_and, h, hbit]
  rfl

theorem a128276_sieve_fold (q : ℕ) (hq : q.Prime) : ∀ (l : List ℕ) (acc : ℕ), (∀ p ∈ l, 2 ≤ p) →
    acc.testBit q = true → (l.foldl a128276_sieveStep acc).testBit q = true := by
  intro l
  induction l with
  | nil => intro acc _ h; exact h
  | cons p l ih =>
    intro acc hl h
    exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (a128276_sieveStep_keep acc p q (hl p ((by simp))) hq h)

set_option maxRecDepth 100000 in
theorem a128276_sp_ge : ∀ p ∈ a128276_sp, 2 ≤ p := by decide +kernel

theorem a128276_S_prime (q : ℕ) (hq : q.Prime) (hqL : q ≤ a128276_L) : a128276_S.testBit q = true := by
  unfold a128276_S
  exact a128276_sieve_fold q hq a128276_sp _ a128276_sp_ge (a128276_mask_bit 2 _ q hq.two_le (Nat.lt_succ_of_le hqL))

theorem a128276_SB_prime (q : ℕ) (hq : q.Prime) (hq4 : q ≤ 4400) : a128276_SB.testBit q = true := by
  unfold a128276_SB
  rw [Nat.land_eq, Nat.testBit_and, a128276_S_prime q hq (by unfold a128276_L; omega),
    a128276_mask_bit 0 4401 q (Nat.zero_le _) (by omega)]
  rfl

theorem a128276_T_bounds : ∀ t ∈ a128276_T, 3 ≤ t ∧ t ≤ 229 := by decide +kernel

theorem a128276_amgm (x y : ℕ) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have hxy : ((4 * (x * y) : ℕ) : ℤ) ≤ (((x + y) * (x + y) : ℕ) : ℤ) := by
    push_cast
    nlinarith [sq_nonneg ((x : ℤ) - y)]
  exact_mod_cast hxy

theorem a128276_pre_sound (a b c r q : ℕ) (hq : q.Prime) (hrq : r < q)
    (hb : a * b * c * r * q ≤ 2000000000) (h : a128276_pre a b c r = true) :
    ∃ d e t : ℕ, d * e = 2 * (a * b * c * r * q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d + e ∧ t ∣ d + e := by
  have h' : (Nat.blt 52441 (8 * (a * b * c * r) * (r + 1)) &&
      Nat.ble (2000000000 / (a * b * c * r)) a128276_L &&
      a128276_loopT (2000000000 / (a * b * c * r)) a b c r (2 * (a * b * c * r)) a128276_T
        (Nat.land a128276_S (a128276_mask (r + 1) (2000000000 / (a * b * c * r) + 1)))) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h'
  obtain ⟨⟨hbig, hQL⟩, hloop⟩ := h'
  set m := a * b * c * r with hm
  have hmq : m * q ≤ 2000000000 := hb
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hbig; omega
    · exact h0
  have hqQ : q ≤ 2000000000 / m := (Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm]; exact hmq)
  have hbit : (Nat.land a128276_S (a128276_mask (r + 1) (2000000000 / m + 1))).testBit q = true := by
    rw [Nat.land_eq, Nat.testBit_and, a128276_S_prime q hq (le_trans hqQ hQL),
      a128276_mask_bit _ _ q (by omega) (by omega)]
    rfl
  obtain ⟨t, htT, d, e, hde, hdvd⟩ := a128276_loopT_sound _ a b c r (2 * m) (by rw [hm]; ring) a128276_T _
    (fun t ht => by have := (a128276_T_bounds t ht).1; omega) hloop q hbit
  have htb := a128276_T_bounds t htT
  refine ⟨d * q, e, t, by rw [show d * q * e = d * e * q by ring, hde]; ring, by omega, htb.2,
    ?_, hdvd⟩
  have hprod : d * q * e = 2 * m * q := by rw [show d * q * e = d * e * q by ring, hde]
  have h8 : 52441 < 8 * m * q := lt_of_lt_of_le hbig (Nat.mul_le_mul_left _ (by omega))
  by_contra hcon
  push Not at hcon
  have hsq : (d * q + e) * (d * q + e) ≤ 229 * 229 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4' := a128276_amgm (d * q) e
  rw [hprod] at h4'
  linarith

theorem a128276_up_sound (stop f : ℕ → Bool) (hmono : ∀ x y, x ≤ y → stop x = true → stop y = true) :
    ∀ (fuel x : ℕ), a128276_up stop f fuel x = true → ∀ y, x ≤ y → stop y = false → f y = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h y hxy hy
    have h' : stop x = true := h
    rw [hmono x y hxy h'] at hy
    exact absurd hy (by decide)
  | succ n ih =>
    intro x h y hxy hy
    have h' : (stop x || (f x && a128276_up stop f n (Nat.succ x))) = true := h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with h' | ⟨hf, hu⟩
    · rw [hmono x y hxy h'] at hy
      exact absurd hy (by decide)
    · rcases Nat.eq_or_lt_of_le hxy with hxy | hxy
      · rw [← hxy]; exact hf
      · exact ih _ hu y hxy hy

theorem a128276_rstop_mono (a b c r1 : ℕ) : ∀ x y, x ≤ y →
    (fun r => Nat.blt 2000000000 (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) c) r) (Nat.succ r)) ||
      Nat.ble r1 r) x = true →
    (fun r => Nat.blt 2000000000 (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) c) r) (Nat.succ r)) ||
      Nat.ble r1 r) y = true := by
  intro x y hxy hx
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq, Nat.succ_eq_add_one] at hx ⊢
  have : a * b * c * x * (x + 1) ≤ a * b * c * y * (y + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hxy) (by omega)
  omega

theorem a128276_rloop_sound (a b c r0 r1 r q : ℕ) (h : a128276_rloop a b c r0 r1 = true) (hr : r.Prime)
    (hq : q.Prime) (h0 : r0 ≤ r) (h1 : r < r1) (hrq : r < q) (hb : a * b * c * r * q ≤ 2000000000) :
    ∃ d e t : ℕ, d * e = 2 * (a * b * c * r * q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d + e ∧ t ∣ d + e := by
  have hstop : (fun r => Nat.blt 2000000000
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) c) r) (Nat.succ r)) || Nat.ble r1 r) r = false := by
    rw [Bool.eq_false_iff]
    intro hc
    simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq, Nat.succ_eq_add_one] at hc
    have : a * b * c * r * (r + 1) ≤ a * b * c * r * q := Nat.mul_le_mul_left _ hrq
    omega
  have hf := a128276_up_sound _ _ (a128276_rstop_mono a b c r1) 5000 r0 h r h0 hstop
  have hf' : (Nat.ble r 4400 && (!(Nat.testBit a128276_SB r) || a128276_pre a b c r)) = true := hf
  simp only [Bool.and_eq_true, Nat.ble_eq] at hf'
  obtain ⟨hr4, hf'⟩ := hf'
  rw [a128276_SB_prime r hr hr4] at hf'
  exact a128276_pre_sound a b c r q hq hrq hb hf'

set_option maxRecDepth 100000 in
theorem a128276_chk1 : a128276_rloop 3 5 7 8 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem a128276_chk2 : a128276_rloop 3 5 7 300 1500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem a128276_chk3 : a128276_rloop 3 5 7 1500 5000 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a128276_R1.H1 := by
  intro r q hr hq h7 hrq hb
  have hb' : 3 * 5 * 7 * r * q ≤ 2000000000 := by norm_num at hb ⊢; linarith
  have hr5 : r < 5000 := by nlinarith
  have key : ∃ d e t : ℕ, d * e = 2 * (3 * 5 * 7 * r * q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d + e ∧
      t ∣ d + e := by
    rcases Nat.lt_or_ge r 300 with h1 | h1
    · exact a128276_rloop_sound 3 5 7 8 300 r q a128276_chk1 hr hq h7 h1 hrq hb'
    rcases Nat.lt_or_ge r 1500 with h2 | h2
    · exact a128276_rloop_sound 3 5 7 300 1500 r q a128276_chk2 hr hq h1 h2 hrq hb'
    · exact a128276_rloop_sound 3 5 7 1500 5000 r q a128276_chk3 hr hq h2 hr5 hrq hb'
  obtain ⟨d, e, t, hde, h2, h229, hlt, hdvd⟩ := key
  exact ⟨d, e, t, by rw [hde]; ring, h2, h229, hlt, hdvd⟩
