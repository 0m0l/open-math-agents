import OMAReductions.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# Finite cases for minimum-area polygons

The coordinates and their inverse permutations are given in base 1024.
For each fixed edge the determinant comparisons against all other edges
are linear combinations of a few vectors. We encode these vectors in
base 2^24. Adding a bias to each field makes its highest bit detect a
strictly positive determinant. Applying this also to the negative
determinants verifies the segment test and all the directions.

The coordinates were found by the collaborating agents using lattice
triangle searches and adaptations of the strip method of @winsid96.
Only the ordered vertices and their inverses enter the calculation.
-/

namespace RookTable

open OMA.S_oeis_a288247

def Good (n : ℕ) : Prop :=
  ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def row (n x : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  ⟨x / 1024 ^ i.val % 1024 % n,Nat.mod_lt _ (NeZero.pos n)⟩

private theorem from_rows {n : ℕ} [NeZero n] (a b ia ib : ℕ)
    (hx : ∀ i, row n ia (row n a i)=i)
    (hy : ∀ i, row n ib (row n b i)=i)
    (pairs : let v := fun i : Fin n => (((row n a i).val+1:ℤ), ((row n b i).val+1:ℤ))
      (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2) : Good n := by
  let x := Equiv.ofBijective (row n a) (Finite.injective_iff_bijective.mp
    (Function.LeftInverse.injective (show Function.LeftInverse (row n ia) (row n a) from hx)))
  let y := Equiv.ofBijective (row n b) (Finite.injective_iff_bijective.mp
    (Function.LeftInverse.injective (show Function.LeftInverse (row n ib) (row n b) from hy)))
  exact ⟨x,y,pairs⟩


def pack : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _+1, f => f 0 + 16777216 * pack (fun i => f i.succ)
variable {n : ℕ}
theorem pack_add (f g : Fin n → ℤ) :
    pack (fun i => f i + g i) = pack f + pack g := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_sub (f g : Fin n → ℤ) :
    pack (fun i => f i - g i) = pack f - pack g := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_mul (c : ℤ) (f : Fin n → ℤ) :
    pack (fun i => c * f i) = c * pack f := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ)]
    ring

def off (i : Fin n) : ℕ := 24*i.val + 23

theorem packed_bit (f : Fin n → ℤ) (h : ∀ i, 0 ≤ f i ∧ f i < 16777216) :
    0 ≤ pack f ∧ ∀ i, ((pack f).toNat.testBit (off i) = true ↔ 8388608 ≤ f i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih (fun i => f i.succ) (fun i => h i.succ)
    have h0 := h 0
    rw [pack]
    refine ⟨by omega, ?_⟩
    rw [show (f 0 + 16777216 * pack (fun i : Fin n => f i.succ)).toNat =
      (f 0).toNat + 16777216 * (pack (fun i : Fin n => f i.succ)).toNat by omega]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
      rw [show (2:ℕ)^off (0 : Fin (n+1)) = 8388608 by rw [show off (0 : Fin (n+1)) = 23 by rfl]; decide]
      omega
    · rw [show off j.succ = 24 + off j by simp [off]; omega,
        ← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
      rw [show (2:ℕ)^24 = 16777216 by decide,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega),zero_add]
      exact hq j

def fits (f : Fin n → ℤ) : Prop := ∀ j, -8388607 ≤ f j ∧ f j ≤ 8388607
def mask (n : ℕ) := (pack (fun _ : Fin n => 8388608)).toNat
def posBits (n : ℕ) (u : ℤ) := (pack (fun _ : Fin n => 8388607) + u).toNat
theorem bit_mask (i : Fin n) : (mask n).testBit (off i) = true :=
  ((packed_bit (fun _ : Fin n => 8388608) (by intro; decide)).2 i).2 le_rfl
theorem bit_pos (f : Fin n → ℤ) (h : fits f) (j : Fin n) :
    (posBits n (pack f)).testBit (off j) = true ↔ 0 < f j := by
  unfold posBits
  rw [← pack_add, (packed_bit _ (fun i => by have := h i; omega)).2]
  omega
theorem bit_neg (f : Fin n → ℤ) (h : fits f) (j : Fin n) :
    (posBits n (-pack f)).testBit (off j) = true ↔ f j < 0 := by
  rw [← neg_one_mul, ← pack_mul, bit_pos _ (fun i => by have := h i; omega)]
  simp

def together (n : ℕ) (u v : ℤ) :=
  (posBits n u &&& posBits n v) ||| (posBits n (-u) &&& posBits n (-v))

theorem bit_together (f g : Fin n → ℤ) (hf : fits f) (hg : fits g) (j : Fin n) :
    (together n (pack f) (pack g)).testBit (off j) = true ↔ 0 < f j * g j := by
  simp only [together, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    bit_pos f hf, bit_pos g hg, bit_neg f hf, bit_neg g hg, mul_pos_iff]

def covers (n u : ℕ) : Prop := u &&& mask n = mask n
instance (n u : ℕ) : Decidable (covers n u) := inferInstanceAs (Decidable (u &&& mask n = mask n))

theorem covers_bit {u : ℕ} (h : covers n u) (j : Fin n) : u.testBit (off j) = true := by
  have := congrArg (fun x : ℕ => x.testBit (off j)) h
  simpa only [Nat.testBit_and, bit_mask, Bool.and_true] using this

abbrev Pt := ℤ × ℤ
def step (v : Fin n → Pt) (i : Fin n) := v (nextVertex i) - v i
def colD (v : Fin n → Pt) (i : Fin n) :=
  (step v i).1 * pack (fun j => (step v j).2) -
  (step v i).2 * pack (fun j => (step v j).1)
def colT (v : Fin n → Pt) (i : Fin n) :=
  pack (fun j => det (v j) (v (nextVertex j))) -
  ((v i).1 * pack (fun j => (step v j).2) - (v i).2 * pack (fun j => (step v j).1))
def colS (v : Fin n → Pt) (i : Fin n) :=
  ((step v i).2 * pack (fun j => (v j).1) - (step v i).1 * pack (fun j => (v j).2)) -
  det (v i) (step v i) * pack (fun _ : Fin n => 1)

def prev (i : Fin n) : Fin n :=
  ⟨(i.val+n-1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
theorem next_prev (i : Fin n) : nextVertex (prev i) = i := by
  apply Fin.ext
  change (((i.val + n - 1) % n + 1) % n) = i.val
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

def single (i : Fin n) := (2:ℕ)^off i
theorem single_bit (i j : Fin n) : (single i).testBit (off j) = true ↔ i = j := by
  rw [single,Nat.testBit_two_pow,decide_eq_true_eq]
  unfold off
  omega

def dirTest (v : Fin n → Pt) (i : Fin n) :=
  single i ||| posBits n (colD v i) ||| posBits n (-colD v i)
def segTest (v : Fin n → Pt) (i : Fin n) :=
  single i ||| single (prev i) ||| single (nextVertex i) |||
  together n (colT v i) (colT v i - colD v i) |||
  together n (colS v i) (colS v i - colD v i)

theorem det_bound (a b : Pt) (h : |a.1| ≤ 1024 ∧ |a.2| ≤ 1024)
    (k : |b.1| ≤ 1024 ∧ |b.2| ≤ 1024) : -8388607 ≤ det a b ∧ det a b ≤ 8388607 := by
  have prod (x y : ℤ) (hx : |x| ≤ 1024) (hy : |y| ≤ 1024) : |x*y| ≤ 1024*1024 := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (by decide)
  have := abs_le.mp (prod _ _ h.1 k.2)
  have := abs_le.mp (prod _ _ h.2 k.1)
  unfold det
  omega

theorem verify (v : Fin n → Pt) (h : ∀ i, 0 ≤ (v i).1 ∧ (v i).1 ≤ 1024 ∧
    0 ≤ (v i).2 ∧ (v i).2 ≤ 1024)
    (check : ∀ i, covers n (dirTest v i) ∧ covers n (segTest v i)) :
    ∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D)) := by
  intro i j hij
  let d := fun k => det (step v i) (step v k)
  let t := fun k => det (v k - v i) (step v k)
  let s := fun k => det (v k - v i) (step v i)
  have hd : colD v i = pack d := by
    unfold colD d det
    rw [← pack_mul, ← pack_mul, ← pack_sub]
  have ht : colT v i = pack t := by
    unfold colT
    rw [← pack_mul, ← pack_mul, ← pack_sub, ← pack_sub]
    congr 1
    funext k
    simp only [t, step, det, Prod.fst_sub, Prod.snd_sub]
    ring
  have hs : colS v i = pack s := by
    unfold colS
    rw [← pack_mul, ← pack_mul, ← pack_mul, ← pack_sub, ← pack_sub]
    congr 1
    funext k
    simp only [s, det, Prod.fst_sub, Prod.snd_sub]
    ring
  have delta (x y : Fin n) : |(v x - v y).1| ≤ 1024 ∧ |(v x - v y).2| ≤ 1024 := by
    simp only [Prod.fst_sub, Prod.snd_sub, abs_le]
    have := h x
    have := h y
    omega
  have bd : fits d := fun k => det_bound _ _ (delta _ _) (delta _ _)
  have bt : fits t := fun k => det_bound _ _ (delta _ _) (delta _ _)
  have bs : fits s := fun k => det_bound _ _ (delta _ _) (delta _ _)
  have btd : fits (fun k => t k - d k) := by
    intro k
    change -8388607 ≤ t k - d k ∧ t k - d k ≤ 8388607
    rw [show t k - d k = det (v k - v (nextVertex i)) (step v k) by
      simp only [t, d, step, det, Prod.fst_sub, Prod.snd_sub]; ring]
    exact det_bound _ _ (delta _ _) (delta _ _)
  have bsd : fits (fun k => s k - d k) := by
    intro k
    change -8388607 ≤ s k - d k ∧ s k - d k ≤ 8388607
    rw [show s k - d k = det (v (nextVertex k) - v i) (step v i) by
      simp only [s, d, step, det, Prod.fst_sub, Prod.snd_sub]; ring]
    exact det_bound _ _ (delta _ _) (delta _ _)
  constructor
  · have a := covers_bit (check i).1 j
    simp only [dirTest, hd, Nat.testBit_or, Bool.or_eq_true, single_bit, bit_pos d bd,
      bit_neg d bd] at a
    change d j ≠ 0
    omega
  · intro hn hp
    have hprev : prev i ≠ j := by
      intro e
      exact hp (e ▸ next_prev i)
    have a := covers_bit (check i).2 j
    simp only [segTest, hd, ht, hs, ← pack_sub, Nat.testBit_or, Bool.or_eq_true,
      single_bit, hij, hn, hprev, false_or, bit_together _ _ bt btd,
      bit_together _ _ bs bsd] at a
    exact a

def scan (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && scan p n

theorem of_scan {p : ℕ → Bool} (k : ℕ) (h : scan p k = true) :
    ∀ x : ℕ, x < k → p x = true := by
  induction k with
  | zero => intro x hx; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro x hx
    by_cases b : x=k
    · exact b.symm ▸ h.1
    exact ih h.2 x (by omega)

def testFin {k : ℕ} (p : Fin k → Prop) [DecidablePred p] : Bool :=
  scan (fun i => if h : i < k then decide (p ⟨i,h⟩) else true) k

theorem of_testFin {k : ℕ} (p : Fin k → Prop) [DecidablePred p] (h : testFin p = true) :
    ∀ i, p i := by
  intro i
  have r := of_scan k h i.val i.isLt
  simp only [dif_pos i.isLt, decide_eq_true_eq] at r
  exact r

def isum (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => p n + isum p n

theorem isum_eq (p : ℕ → ℤ) (k : ℕ) : isum p k = ∑ i ∈ Finset.range k, p i := by
  induction k with
  | zero => simp [isum]
  | succ k ih => rw [isum, ih, Finset.sum_range_succ, add_comm]

def areaTest (v : Fin n → Pt) : ℕ :=
  (isum (fun i => if h : i < n then det (v ⟨i,h⟩) (v (nextVertex ⟨i,h⟩)) else 0) n).natAbs

theorem from_area {v : Fin n → Pt} (h : areaTest v ≤ n-2) : twiceArea v ≤ n-2 := by
  unfold areaTest at h
  rw [isum_eq, ← Fin.sum_univ_eq_sum_range] at h
  simpa [twiceArea] using h

theorem compressed [NeZero n] (hn : n ≤ 1024) (a b ia ib : ℕ)
    (hx : testFin (fun i => row n ia (row n a i)=i) = true)
    (hy : testFin (fun i => row n ib (row n b i)=i) = true)
    (h : let v := fun i : Fin n => (((row n a i).val+1:ℤ), ((row n b i).val+1:ℤ))
         testFin (fun i => covers n (dirTest v i) ∧ covers n (segTest v i)) = true ∧ areaTest v ≤ n-2) :
    Good n := by
  apply from_rows a b ia ib (of_testFin _ hx) (of_testFin _ hy)
  exact ⟨verify _ (by intro i; dsimp; have := (row n a i).isLt; have := (row n b i).isLt; omega) (of_testFin _ h.1), from_area h.2⟩


/-- Points from a hex stream. Each point is the one two places earlier plus a step: digit 0 repeats
the last two steps alternately, 1..13 is a small diagonal step, 14 and 15 give general steps.
Steps are biased by 1024. -/
def pts : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _, _, _, _, _, _, _, _ => []
  | f+1, s, m+1, a, b, c, d, u, v, w, z =>
    (a+u-1024, b+v-1024) :: pts f s m c d (a+u-1024) (b+v-1024) w z u v
  | f+1, s, 0, a, b, c, d, u, v, w, z =>
    let k := s/16
    match s%16 with
    | 0 => pts f (k/256) (k%256) a b c d u v w z
    | 14 =>
      let x := k%256/8+1008
      let y := x+k%8-4
      (a+x-1024, b+y-1024) :: pts f (k/256) 0 c d (a+x-1024) (b+y-1024) w z x y
    | 15 =>
      let x := k%16777216/2048
      let y := k%2048
      (a+x-1024, b+y-1024) :: pts f (k/16777216) 0 c d (a+x-1024) (b+y-1024) w z x y
    | e => (a+e-7, b+e-7) :: pts f k 0 c d (a+e-7) (b+e-7) w z (e+1017) (e+1017)

def enc : List ℕ → ℕ := List.foldr (fun x t => x+1024*t) 0
def inv : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, x::l => i*1024^x + inv (i+1) l
def xs (n s : ℕ) := (pts (2*n) s 0 0 0 0 0 0 0 0 0).map Prod.fst
def ys (n s : ℕ) := (pts (2*n) s 0 0 0 0 0 0 0 0 0).map Prod.snd

class G (n : ℕ) : Prop where
  out : Good n

theorem G.of {n : ℕ} [NeZero n] (s : ℕ) (hn : n ≤ 1024 := by decide)
    (hx : testFin (fun i => row n (inv 0 (xs n s)) (row n (enc (xs n s)) i)=i) = true := by decide +kernel)
    (hy : testFin (fun i => row n (inv 0 (ys n s)) (row n (enc (ys n s)) i)=i) = true := by decide +kernel)
    (h : let v := fun i : Fin n => (((row n (enc (xs n s)) i).val+1:ℤ), ((row n (enc (ys n s)) i).val+1:ℤ))
         testFin (fun i => covers n (dirTest v i) ∧ covers n (segTest v i)) = true ∧ areaTest v ≤ n-2 := by decide +kernel) :
    G n := ⟨compressed hn _ _ _ _ hx hy h⟩

instance : G 520 := .of 0x72e4304613462545340064185308f1f5be9f2f7d46f9be1032aef208c14f27fd02f040464ce396e822e45cf8a820a414fcbce211c23f89bcea98234468f8925fcc1f24704626463090463ce2f0464ce6462646363641dbbb7f62cee8bce0408a154aacf27253af9de1832b2fcae20bc15f2a6d4bf400a8b8a8c8a8d4208a22744ef28550afe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 521 := .of 0x72e626463533d0461346342064184306f1f6bebf2f8547f9be1032aefffe280503f4646241ce423646ef8a8208c11f9bce89b230c61f212c25fb8bce8a211422f924fca1f364646363430463070463ce330464ce64646365132263f2a9553f32367ee9ece8c8a8a1542abf27353cf9de1832b2fc2e20ac13f2a7d4df420a8b8a8d3d0a8b8b8a8c226c4df28550afe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 522 := .of 0x6ae646354533d046154530d046332064184306f1f6bebf2f8547f9be1032aefffe280503f4646261ce2c6e822f45ef8b820bc17f8bcec9212424f230c61f9bce211422fbce98250ca3f4646364634304630b0462622f0464ce646463646363651dbbb7f6296e8ece8c8a8a154aacf27353cf9de1832b2fc2e20ac13f2a754cf320a8b0d0a8b8a8d3d0a8b8a8b8a228c51f280500fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 527 := .of 0x72e4104626423410f046336064183b05f1f7bedf2fbd4cf9be1002aafefe280503f463624b6e822d45af89b20e41cf213c27f98b9c8a8232c65f89260cc3f241046263130464ce330464ce616263641dabb5f61512a1f2acd5afd6e8c8b8a1532a9f275d42f9de181aaefbae209c11f2a9550f360a8b0f0a8d8b8a8c4008a227c4ff286d0dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 528 := .of 0x988ae523f04636434ce13046334064181b01f1f5be9f2fdd4ef9be0fd2a6f208c14f283509f040464ce296e8230c61f8c820ec1df89c8214428fbce8231462f892614c4f23d0463646311046163330464ce646264631dabb5f32aee8bce0408a150aa4f275542f9de1802aafcae20bc15f2aad53f340a8b130a8bce8a8b3f0a8c22744ef281d03fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 532 := .of 0x72e4104613461534a064181300f1f7bedf2fed50f9be0fd2a6fefe282d08f463523b6e822d45af8a820ec1df9ba9214428fbcea98232c65f89261cc5f24904630f0463ce330464ce616263641da3b4f6465d6e8c9b8a150aa4f277546f9de1802aafbae209c11f2abd55f4a0a8b8d8a8d4008a228450f281d03f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 533 := .of 0x72e4104613461534a064181300f1f7bedf2fed50f9be0fd2a6fefe282d08f463523b6e822d45af8a820ec1df9ba9214428fbcea98232c65f89261cc5f24904630f0463ce330464ce616263641da3b4f6465d6e8c9b8a150aa4f277546f9de1802aafbae209c11f2abd55f4a0a8b8d8a8d4008a228450f282504f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 539 := .of 0x72e43046264234111046336064180afff1f7bedf301d54f9be0fa2a2fefe283509f463624b6e822e45cf89b20ec1df214428f98b9c8a8234468f892634c8f243046263130464ce350464ce616263641d9bb3f614d299f2b0d62fd6e8c8b8a14f2a1f278d4af9de17eaa6fbae209c11f2ad558f360a8b110a8d8b8a8c4208a228c51f289d13fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 540 := .of 0x988ae524104636434ce1304633606417eafbf1f5be9f303d56f9be0f729ef208c14f28650ff040464ce296e8232464f8c820ec1df89c8214c29fbce8232c65f89263cc9f23f0463646311046163350464ce646264631d9bb3f32aee8bce0408a14ca9cf27854af9de17d2a2fcae20bc15f2aed5bf360a8b130a8bce8a8b410a8c228450f284d09fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 544 := .of 0x72e4304613461534c06417e2faf1f7bedf304d58f9be0f729efefe285d0ef463523b6e822ec5df8a820ec1df9ba9214c29fbcea98234468f892644caf24b04630f0463ce350464ce616263641d93b2f6465d6e8c9b8a14ca9cf27a54ef9de17d2a2fbae209c11f2afd5df4c0a8b8d8a8d4208a229452f284d09f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 545 := .of 0x72e4304613461534c06417e2faf1f7bedf304d58f9be0f729efefe285d0ef463523b6e822ec5df8a820ec1df9ba9214c29fbcea98234468f892644caf24b04630f0463ce350464ce616263641d93b2f6465d6e8c9b8a14ca9cf27a54ef9de17d2a2fbae209c11f2afd5df4c0a8b8d8a8d4208a229452f28550af920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 551 := .of 0x72e4504626423411104633806417daf9f1f7bedf307d5cf9be0f429afefe28650ff463624b6e822fc5ff89b20ec1df214c29f98b9c8a8235c6bf89265ccdf245046263130464ce370464ce616263641d8bb1f6149291f2b4d6afd6e8c8b8a14b299f27bd52f9de17ba9efbae209c11f2b1560f380a8b110a8d8b8a8c4408a229c53f28cd19fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 552 := .of 0x988ae523f0461346364631104633a06417baf5f1f5be9f309d5ef9be0f1296f208c14f289515f36432536dee922fc5ff9b820ec1df8bceabce216c2df98231462f89264ccbf243046364630f046262370461626463631d8bb1f32aee8b8c8a8b148a94f27b552f9de17a29afcae20bc15f2b2d63f3a0a8b110a8b8a8b8a8d3f0a8c229452f287d0ffbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 556 := .of 0x72e4504613461534e06417b2f4f1f7bedf30ad60f9be0f1296fefe288d14f463523b6e8230460f8a820ec1df9ba921542afbcea98235c6bf89266ccff24d04630f0463ce370464ce616263641d83b0f6465d6e8c9b8a148a94f27d556f9de17a29afbae209c11f2b3d65f4e0a8b8d8a8d4408a22a454f287d0ff205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 557 := .of 0x72e4504613461534e06417b2f4f1f7bedf30ad60f9be0f1296fefe288d14f463523b6e8230460f8a820ec1df9ba921542afbcea98235c6bf89266ccff24d04630f0463ce370464ce616263641d83b0f6465d6e8c9b8a148a94f27d556f9de17a29afbae209c11f2b3d65f4e0a8b8d8a8d4408a22a454f288510f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 563 := .of 0x72e4704626423411104633a06417aaf3f1f7bedf30dd64f9be0ee292fefe289515f463624b6e8231462f89b20ec1df21542af98b9c8a823746ef892684d2f247046263130464ce390464ce616263641d7baff6145289f2b8d72fd6e8c8b8a147291f27ed5af9de178a96fbae209c11f2b5568f3a0a8b110a8d8b8a8c4608a22ac55f28fd1ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 568 := .of 0x72e470461346153500641782eef1f7bedf310d68f9be0eb28efefe28bd1af463523b6e8231c63f8a820ec1df9ba9215c2bfbcea9823746ef892694d4f24f04630f0463ce390464ce616263641d73aef6465d6e8c9b8a144a8cf28055ef9de177292fbae209c11f2b7d6df500a8b8d8a8d4608a22b456f28ad15f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 569 := .of 0x72e470461346153500641782eef1f7bedf310d68f9be0eb28efefe28bd1af463523b6e8231c63f8a820ec1df9ba9215c2bfbcea9823746ef892694d4f24f04630f0463ce390464ce616263641d73aef6465d6e8c9b8a144a8cf28055ef9de177292fbae209c11f2b7d6df500a8b8d8a8d4608a22b456f28b516f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 580 := .of 0x72e490461346153520641752e8f1f7bedf316d70f9be0e5286fefe28ed20f463523b6e8233466f8a820ec1df9ba921642cfbcea98238c71f8926bcd9f25104630f0463ce3b0464ce616263641d63acf6465d6e8c9b8a140a84f283566f9de17428afbae209c11f2bbd75f520a8b8d8a8d4808a22c458f28dd1bf205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 581 := .of 0x72e490461346153520641752e8f1f7bedf316d70f9be0e5286fefe28ed20f463523b6e8233466f8a820ec1df9ba921642cfbcea98238c71f8926bcd9f25104630f0463ce3b0464ce616263641d63acf6465d6e8c9b8a140a84f283566f9de17428afbae209c11f2bbd75f520a8b8d8a8d4808a22c458f28e51cf920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 592 := .of 0x72e4b0461346153540641722e2f1f7bedf31cd78f9be0df27efefe291d26f463523b6e8234c69f8a820ec1df9ba9216c2dfbcea9823a474f8926e4def25304630f0463ce3d0464ce616263641d53aaf6465d6e8c9b8a13ca7cf28656ef9de171282fbae209c11f2bfd7df540a8b8d8a8d4a08a22d45af290d21f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 593 := .of 0x72e4b0461346153540641722e2f1f7bedf31cd78f9be0df27efefe291d26f463523b6e8234c69f8a820ec1df9ba9216c2dfbcea9823a474f8926e4def25304630f0463ce3d0464ce616263641d53aaf6465d6e8c9b8a13ca7cf28656ef9de171282fbae209c11f2bfd7df540a8b8d8a8d4a08a22d45af291522f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f

end RookTable

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro n hn h a b c d e f
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (a (by decide)).elim | exact (b (by decide)).elim | exact (c (by decide)).elim | exact (e (by decide)).elim | exact (f (by decide)).elim
