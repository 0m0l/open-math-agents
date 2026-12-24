import OMAReductions.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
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

instance : G 106 := .of 0x72e050463631e8bcef61e6224c2ef9be1d53c6faee208412f211424f362524e6465eea20fc1ffa98b8a8d8920c41af2644e62ce644e63ce646516296e8a8e4e8c8b1e5bcdf1f73f0f20fc2ef9de1ec3cafcce8b9e21fc3cfb8b0408ac4e216c2dfbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 109 := .of 0x6ae646462040641ea3d2f12ea2e6228433f9be1d23c2fdfe219435f1f5bebf165218431f1ee3ddf9c9bce050a8d4e9820c41af0604604e4ce651544e666e98920ac15f1debc0f20dc2cf9de1eabc6fc4e872e20840ef21e43af040a8c8a8ad21e43cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 112 := .of 0x6ae63646462531e73cbf61e6227c32f9be1d23c2faee208412f212c27f352624e6465eeb20fc1ff9b8a8a8c8b9820cc1bf463644e6463ce644e63ce646516296e8a8e4e8c8b1e3bc9f1f73f0f211432f9de1eabc6fcce8b9e221c40fb8c8a8a8bd4e218c31fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 115 := .of 0x72e646363646463641e8bcff12ea2e622b437f9be1cf3befdfe219435f1f5bebf564219c34f1eebdef9c4e8b9a9c8b8c8920dc1df26363644e63ce6544e454544e666e98920ac15f1dcbbcf20f430f9de1e93c2fc4e872e20840ef22043efa8b8a8a8b8b8abce21f43efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 117 := .of 0x72e62646364634ce11e9bd1f1f7bedf22fc3cf9be1cc3bafefe21a437f36462496e8c8c4eb89b8c8b8c8a8920dc1df3646262636362124e53642224c4af1e03c1f8c8a8b1dabb8f20fc32f9de1e7bbefbae209c11f222442fd9b8a8b8a8cc4e220c41fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 118 := .of 0x6ae070463511e5bc8f61e622ac36f9be1cf3befaee208412f21442af362524e64666ea20f41efa98b8c8a8c4e9820e41ef46463ce636403044e63ce644ce54549ee8a8e4e9c8b1e13c4f1f73f0f212c36f9de1e93c2fcce8b9e224445fd8b0608ad4e21a434fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 119 := .of 0x72e626464626463621e53c7f22b434f9be1cf3bef2ceb5e95e6208412f215c2df1f6bedf545209414f8d9a9b8a8a8d4e8a8920e41ef3070464ce6361634e44e344ee8a8209c13f1e0bc3f1f73f0f86de4de21bc46f9de1e93c2fd9e223443fc8b8a8c8a8a8cd4e219432f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 120 := .of 0x988ae52646463646253641e6bcbf1f7bedf232c40f9be1c93b6fefe21d43df4636214ee8fce8bce8b8a8bcebc4ea920f420f2646364646362ce63623ce4ce3c6e8c8b8a1d93b5f211436f9de1e63bafbae209c11f223444fa8b8c8a8b8a8a8cd4e21b436fe6e9ee841e9bea33efbea8cae51e8de1fabf9f44e64dae4debde20a413f
instance : G 121 := .of 0x6ae050463646364641e73ccf12ea2e622e43bf9be1cc3bafdfe21c43bf1f63ecf36321ac36f1ed3dbf9c4e8a8b9c8c8c4e9820f420f464616362624e653ce454524e68ee98920a414f1dabb8f210c34f9de1e7bbefc4e872e20840ef222442fa8a8b8a8b0408ac4e221442fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 122 := .of 0x988ae516464635452631e73ccf1f6bebf23243ff9be1c93b6fffe21b439f36364646ceec98bce8a8c89ad4e9820ec1ff040464ce646363ce634e636444e62cee8a8a8b8b1d8bb4f210434f9de1e63bafc2e20ac13f223444fb8c8a8b8a8a8ddce21ac35fe7e6be7bec5e73ebbe6a3ed1e1fc3f3f8de1fbbfdf8d4e1ee2ce7aee1e5deb6e20a413f
instance : G 123 := .of 0x988ae51646463545363541e7bcdf1f7bedf232c40f9be1c93b6fefe21bc3af364625216c2ef1ecbdaf9c4eb98b9bcead4e9820ec1ff0404636463634e64ce62633ce43c6e8c8a8b1d93b5f211436f9de1e63bafbae209c11f223444fa8b8b8a8b8a8a8ddce221442fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 124 := .of 0x988ae516464635452631e73ccf1f6bebf23243ff9be1c93b6fffe21b439f36364646ceec98bce8a8c89ad4e9820ec1ff040464ce646363ce634e636444e62cee8a8a8b8b1d8bb4f210434f9de1e63bafc2e20ac13f223444fb8c8a8b8a8a8ddce221442fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 125 := .of 0x988ae516464635452631e73ccf1f6bebf23243ff9be1c93b6fffe21b439f36364646ceec98bce8a8c89ad4e9820ec1ff040464ce646363ce634e636444e61d6bacf226c4efd6e8a8a8b8b1d8bb4f210434f9de1e63bafc2e20ac13f223444fb8c8a8b8a8a8ddce221442fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 126 := .of 0x988ae51646462545254521e63caf1f7bedf235c44f9be1c63b2fefe21dc3ef354525bee8bce9a9c9a9c9a9c4e9820f420f46462646264626164ce62633ce43c6e8c8a8b1d73b1f212c3af9de1e4bb6fbae209c11f225448fc8a8c8a8c8a8a8de4e21cc39fe6e9ee841e9bea33efbea8cae51e8de1fabf9f44e64dae4debde20a413f
instance : G 127 := .of 0x72e646264626362621e4bc7f12ea2e623143ff9be1c93b6fdfe21a437f3604e67eea20bc17f8a8a8b8b8a8c8a8a8920f420f4ce646264636463644e632432ce56596e8208410f9b1d93b5f212438f9de1e63bafc4e872e20840ef223c45fc8c8b9c8a8c8ad4e222444feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 128 := .of 0x988ae51646463545363631e5bc9f1f6bebf235443f9be1c63b2fffe21cc3cf36364646ceecbce8b8b8c89bd4e9820fc21f040464ce636364ce63634e6344e4562cee8a8a8b8b1d6bb0f211c38f9de1e4bb6fc2e20ac13f225448fb9b8b8a8b8a8a8ddce21c438fe7e6be7bec5e73ebbe6a3ed1e1fc3f3f8de1fbbfdf8d4e1ee2ce7aee1e5deb6e20a413f
instance : G 129 := .of 0x72e64636431646462431e63caf1f7bedf235c44f9be1c63b2fefe21d43df3646246ee8e4e8bceba8c9c89cbce8c8920ec1ff263050461646364ce6244e3ce542228c52f1dc3b9f8c8a8b1d6bb0f212c3af9de1e4bb6fbae209c11f225c49fb9c8a8a8d8a8b8adce223c47fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 130 := .of 0x988ae51646463545363631e5bc9f1f6bebf235443f9be1c63b2fffe21cc3cf36364646ceecbce8b8b8c89bd4e9820fc21f040464ce636364ce63634e6344e4562cee8a8a8b8b1d6bb0f211c38f9de1e4bb6fc2e20ac13f225448fb9b8b8a8b8a8a8ddce222c45fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 131 := .of 0x988ae51646463545363631e5bc9f1f6bebf235443f9be1c63b2fffe21cc3cf36364646ceecbce8b8b8c89bd4e9820fc21f040464ce636364ce63634e6344e4561d4ba8f228c52fd6e8a8a8b8b1d6bb0f211c38f9de1e4bb6fc2e20ac13f225448fb9b8b8a8b8a8a8ddce222c45fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 132 := .of 0x72e0904636364321e5bc9f1f7bedf235c44f9be1c63b2fefe21dc3ef36462434e6208c13f9c4e8bceb98b9d8cce89211c25f26461626164646264ce626334e327ee8d4e8c8a8b1d6bb0f212c3af9de1e4bb6fbae209c11f225c49fc8a8b8b0808ae4e220c41fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 133 := .of 0x6ae07046364646364641e43c6f12ea2e6234443f9be1c63b2fdfe21f441f1f63ecf36321dc3cf1ea3d5f9c4e8a8b9d8b8f4e98212426f06040502624e652ce454524e68ee98920a414f1d6bb0f213c3cf9de1e4bb6fc4e872e20840ef22644afa8a8b8a8a8b0608ad4e224448fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 134 := .of 0x988ae520504636432531e03bdf231438f9be1c33aefc6e20bc19f219c35f46364625454ee8209c13f9c4ecb989bce8dce89211424f26464636462644e636264623ce4ce1c6e8a8c8a8b8a1dabb7f1f3be9f217443f9de1e33b2f20bc14f22cc56fb8c8a8b050a8ce4e21dc3bfcfe95e202c09f7be1fabeefd8c4e879ed4e9beb9e65e141e95e200c05f06e56ece20b415f
instance : G 135 := .of 0x988ae520504630a0641e3bc5f1f7bedf238c48f9be1c33aefefe220443f46362121a435f1eabd6f8bce8208c11f8c8db921442af261630704624e63626324e43c6e8c8b8a1d53adf21443ef9de1e33b2fbae209c11f22744cf0a0a8b050a8ce4e224448fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 136 := .of 0x72e0904636364621e43c6f02ea2e6233c42f9be1c63b2fefe21fc42f464ce324e346209c15f9cce8bce8b9c4e8a8da9213428f263ce646363646463ce64ce63ce64654ce63629ee8a8e4e8bce8a1d6bb0f212c3af9de1e4bb6fcce872e209410f225c49fc8a8b9b0808aece21e43cfbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 137 := .of 0x9c8ae6164636353646463521e33c4f1f7bedf238c48f9be1c33aefefe21f441f46364624e4208412f8cce8bcd4e8b8b8bce98212c27f46405036464636461634e1d1ba2f229c54f35327ee8e4e8a8b8a1d4bacf21443ef9de1e33b2fbae209c11f227c4dfc9b8a8a050b8a8de4e224448fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 138 := .of 0x72e630704613463621e3bc5f1f7bedf238c48f9be1c33aefefe21fc42f36462434e5208c13f8c4e9b8bceb98dceba8b89212426f3644e09046364626229453f1d33a5f626334e327ee8d4e8c8a8b1d4bacf21443ef9de1e33b2fbae209c11f227c4dfc8b8a8d070a8bfce21ec3df20340bf8de972e205c05fd4e8a2eebbeb9e2ae6ae6c7e6de45666ec20ac14f
instance : G 139 := .of 0x9cce8ae626464630504635364641e33c4f12ea2e6237447f9be1c33aefdfe220443f361f73eef4ce208c13f8c4e8a8b8b8dce8c4ea921442af264636464626361f7beff643ce44e363567ee922dc5af1dc3b9f8b1d4bacf215440f9de1e33b2fc4e872e20840ef22844efa8a8b9b050a8b8a8a8cd4e224448fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 140 := .of 0x364636464626464621ed3d8f9ddce98abce8a8a8b8b97ae63126254520504621e43c6f1f6bebf23b44bf9be1c03aafffe220443f35364646ceebbce213428f263634e63643ce62cee8a8a8b8b1d2ba8f214c40f9de1e1baefc2e20ac13f229450fc050a8c8a8c8cdbd4e21fc3ffe7e6be7bec5e73ebbe6a3ed1e1fc3f3f8de1fbbfdf8d4e1ee2ce7aee1e5deb6e20a413f
instance : G 141 := .of 0x72e6362642341646462631e33c4f1f7bedf23bc4cf9be1c03aafefe220443f3646246ee8d4e8cceba8d4ed98b9bce8a8b89210c23f36364646309046362622a455f1d23a3f63ce34e43c6e8c8a8b1d33a9f215c42f9de1e1baefbae209c11f229450fb8c8a8a8d8b8a8c8b208410f226c4dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 142 := .of 0x72e6464624354316464631e53c8f1f7bedf238c48f9be1c33aefefe21e43ff36462634e6208c13fccce8c4ec98bce8b9a9d89211424f26264630704626264ce6263636534e6296e8d4e8c8a8b1d4bacf21443ef9de1e33b2fbae209c11f227c4dfb8a8a8d8a8b8c8a8a208410f221443fafeabeb2e65e4ce5ae208c0ffece88ae42eb5e63e47ee64666e46c4e20b415f
instance : G 143 := .of 0x72e6362642341646462631e33c4f1f7bedf23bc4cf9be1c03aafefe220443f3646246ee8d4e8cceba8d4ed98b9bce8a8b89210c23f3636464630904636264ce63ce641ccb98f22e45df63d6e8c8a8b1d33a9f215c42f9de1e1baefbae209c11f229450fb8c8a8a8d8b8a8c8b208410f226c4dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 144 := .of 0x988ae520704636431040641e33c4f1f7bedf23bc4cf9be1c03aafefe220c44f46352634e5209414f8fcea9abcecdce8a8921442af44e646463090463ce63622f45ff1ce39bf24e32367ee9d4e8c8b8a1d23a7f215c42f9de1e1baefbae209c11f22a452f040a8d8a8b070a8cf4e21f43ef20340bf8de972e205c05fd4e8a2eebbeb9e2ae6ae6c7e6de45666ec20ac14f
instance : G 145 := .of 0x988ae516464630d04631e1bc1f12ea2e623a44bf9be1c03aafdfe221c46f1f5bebf561208c13f8cce8a8a8cce8c4e9d4e98215c2df04046364616462ce61651ce454544e522cc5af1d23a5f98920ac15f1d23a7f216c44f9de1e1baefc4e872e20840ef22ac53fb0d0a8b8a8a8ddce225c4bfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 146 := .of 0x988ae51070463646354521e2bc3f1f6bebf23b44bf9be1c03aafffe221c46f4646254534e5208c13f8d4e9bce9bcebdce9c98214c2bf46164646364636464616164ce63632ce51cf39df22dc5cf96e8d4e8a8c8a8a1d23a7f214c40f9de1e1baefc2e20ac13f229c51fc8a8b8a8b070a8dfce21f43ef20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 147 := .of 0x988ae520504630e0641e0bbff1f7bedf23ec50f9be1bd3a6fefe223449f463621c6e8bce8a8a8208c11f8dceb9217430f2646463070461f73eef636214e3246c6e922bc56f1d7bb0f8b8a1d03a3f217446f9de1e03aafbae209c11f22c456f0e0a8b050a8ce4e22744efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 148 := .of 0x72e050463536462521debbaf23243af9be1c33aef04edde8de5a6e820e41cf21c43af46353ce22ce644e620ec1ffac4e8a8a8c9bab9cceb9211c25f264626362646364ce6362ce63646264623ce619ee8c4e8dce8cce8b8a1d9bb5f1f23e4f656e975e25e22445bf9de1e33b2f20ac12f22cc56fc8c8a8b8b0408a208410f21fc3ffbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 149 := .of 0x988ae520504630e0641e0bbff1f7bedf23ec50f9be1bd3a6fefe223449f46354524e4209414f820e41cf8b9a9da9217430f2644e620b0463ce644e1cbb96f22d45bf32367ee9e4e8a8b8a1d03a3f217446f9de1e03aafbae209c11f22c456f0e0a8b050a8ce4e22744efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 150 := .of 0x988ae5207046364316463631e03bef1f5be9f240c52f9be1ba3a2f208c14f224c4cf040464ce24ee8209c13f8d8b8bcec9cbce8f4e8921442af205046307046362ce62652ce65328ee8bce0408a1ceba0f216c46f9de1deba6fcae20bc15f22cc57fb9b8a8d8a8b070a8cf4e223446fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 151 := .of 0x72e050463646364635364631e03bef1f73ecfa2e623c44df9be1bd3a6fffe22444bf1426462ce220b418f8c8bce8b8bcebbce8c4e9ab9213c29f44e6463646364636364644e6461f7beff24e56528ee8dce8a8c8d1d0ba4f216444f9de1e03aafd4e872e20a412f22bc55fb8a8b8b8a8b8a8b0408aece228450feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 152 := .of 0x988ae52070463530504621dfbbdf1f53e8fbae623cc4cf9be1ba3a2f209c16f22544df2346254516e8210420f98ac4e8a8b9b8e4ed9213428f264646263644e64644e64616264644e24e62dee8a8c8a8c1ceba0f215c44f9de1deba6ffce85ae20c416f22c456fc050a8b8b070a8cf4e225c4efa5e4ae873efde81f73ecfa8baed8b4ee8e1e1ff3f6f73e205410f5ee1f5bedfbce20b415f
instance : G 153 := .of 0x988ae51050463070462040641debbbf1f7bedf241c54f9be1ba3a2fefe22544df264ce44ec6e8bce050a8208410f8c4e8ca8217c31f46164630904614e646414e64263646c6ebbce8c1ce39ff218c4af9de1deba6fbae209c11f22e45af040a8c070a8b050a8dece228c51feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 154 := .of 0x72e0d04630504611dfbbdf02ea2e623cc4ef9be1bd3a6fefe22444bf262124e63566e8210420fa98ece8dce8a8ccea9217c31f26463ce64646307046164644e63ce651ce54548ee8b8e4e9c8c1d03a3f217446f9de1e03aafcce872e209410f22c456fd050a8b0c08a208410f222c45fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 155 := .of 0x72e0d04626432531dd3b7f239444f9be1bd3a6fb6e209c15f21dc3df4646254534e620a416f9c4e9abbce9a9fce8d8921642ef26105046205046363ce6464ce63636524e6196e8d4e8a8c8a8a1d5badf1f5bedf21b44df9de1e03aaf209c10f230c5efb8c8a8c0c08a208c11f22a454f209413f1f83f7f66e993e208409f7ae61ce19ecbe8ece94ae6a9e9be1f83f4f205c03f75e1f53f5f20a414f20bc16f
instance : G 156 := .of 0x988ae520704626464613463641debbbf1f5be9f243c56f9be1b739ef208c14f22644ff36432536eee9d9b8c89ac4eba8f4e8921642ef2070462050462634e6464631ce3236aee9b8c8a8b1cc39bf21844af9de1dd3a2fcae20bc15f22f45cfa8b8a8d8a8a8c070a8cfce224c49fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 157 := .of 0x72e090463630504621debbbf1f53e8f7ae6240c54f9be1ba3a2f209c16f225c4ef2345262634e520c41af8dba9d8c8b9c8e4e8921642ef26464616363616261646464ce61ce6524e6196e8d4e8c8c8a8c1ce39ff215c44f9de1deba6fbce89ae20c416f22cc57fc050a8b8b0808afce229c53feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 158 := .of 0x988ae510504636463523463040641d8baff62e67becbe240c54f9be1ba3a2f1eefee227c51f143536e820bc17f9c4e8bce9ad98bce8ece98214c2bf06046364616464636462ce14e44e536354ce6208412f9bad1ca396f1f7bf1f226464f9de1deba6fbce43e93e8b2e23646af040a8b8a8c8b8a8b050a8dece222c45fe6e9ee841e9bea33efbea8cae51e8de1fabf9f44e64dae4debde20a413f
instance : G 159 := .of 0x72e0b046352636263541debbbf02ea2e623fc52f9be1ba3a2fefe224c4cf252324e56ee820f41ef9b8a8b9a9b8dce9ccec921542cf2646164646364636364636164644e63ce641ce6465a6e8e4e9c8c1ceba0f218c4af9de1deba6fcce872e209410f22dc59fa8b8c8b8c8b0a08a208c11f223c47f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 160 := .of 0x72e0f046242040641df3bcf02ea2e623fc52f9be1ba3a2fefe224c4cf264ce62ce64296e8211c23f8a8a8dcecace4e89217430f2646463ce0504630504616463624e626514e6296e8a8dce8bce8c1ceba0f218c4af9de1deba6fcce872e209410f22dc59f040a8c8c0e08a209412f224448fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 161 := .of 0x72e63090463530704631dabb2f23d44af9be1ba3a2faee208c13f220442f36462434e4209c15f8c8208410f9b8f4eba8bbce921642ef3644e05046363070463ce626263636514e6296e8d4e8c8a8b1d3ba9f1f6beff21d452f9de1deba6f208c0ef232461fb070a8b8b090a8b209412f22bc57f209413f1f83f7f66e993e208409f7ae61ce19ecbe8ece94ae6a9e9be1f83f4f205c03f75e1f53f5f20a414f20bc16f
instance : G 162 := .of 0x988ae5107046354530a0641dd3b8f1f5be9f246c5af9be1b439af208c14f227c52f36432536eee9d9d8a8c4eabcec4e208410f98215c2df08046364636463ce62ce6464630ce3236aee9b8c8a8b1ca397f219c4ef9de1dbb9efcae20bc15f231460f0a0a8b8a8b070a8dfce22644cfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 163 := .of 0x72e0f046352646263641dcbb7f12ea2e6243457f9be1b739efdfe226c50f34ce1f7beff56ee820ec1df9b050a8b8f4e9e4ed9216c2ff26464610504636464ce6463644e6364623746ff1c4b88f0ce547ee8208c11f8b1cdb9ef21b450f9de1dd3a2fc4e872e20840ef22f45cfa8b8c8a8c8b0e08a209412f22b456fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 164 := .of 0x988ae5209046353635124631debbbf1f53e8fc2e6242453f9be1b439af209c16f22644ff30704626ed20f41ef8bcea90408b9208c11fa9215c2df207040503050463ce624e6463ce1ce61e6e070a8b1ca397f218c4cf9de1dbb9ef208410f852e20c416f230c5ffb8a8d050b090a8c208410f229452fa6e9200c05f5ee8d0e204c01f6aee5ee1f73eef13ecbedce73e51ee0ea3e17e77e57eece20b415f
instance : G 165 := .of 0x988ae5262070463536462040641dc3b6f1f5be9f246c5af9be1b439af208c14f228c54f3545263236e820ac15f8f4e8a8bceab9208410f9abce9216c2ff30904636364646264616264636314e32aee8b8c8a8b1cab98f219c4ef9de1dbb9efcae20bc15f230c5ff040a8c8a8b8b070a8c8c209412f22bc57feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 166 := .of 0x72e0d04630904621d63aaf52e693ed3e240453f9be1ba3a2f16efee229454f35141f6bedf57ee8210c21f9208c11f8b9a9cce8cce89219434f2646164644e62090463ce6163640ce61ccb98f231463f34e68ee9209c13f8d8b1ca396f1f7bf1f226c65f9de1deba6fc4e3be7be8c2e23646afc090a8b0c08a208410f223446f20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 167 := .of 0x72e09046364635364635364641dc3b6f1f6bebf24745bf9be1b439afffe228453f4646261ce120dc1df8c8b8bce8b8bcecc4ebcceb9217430f264616463646363646363634e646463651c5389f233467f32367ee9ece8c8a8a1ca397f21ac50f9de1dbb9efc2e20ac13f231c61fa8a8b8b8a8b8b8a8b0808a208c11f22cc59fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 168 := .of 0x988ae52070464ce346305046364641dbbb5f1f5be9f249c5ef9be1b1396f208c14f229455f040464ce296e8208c11f8c8ece8bcec8cce98f4e89216c2ff20704636463050463634e6462640ce3236aee9bce0408a1c8393f21b452f9de1da39afcae20bc15f233464fa8a8b050a8b8a8bce070a8c208c11f227c4ffbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 169 := .of 0x6ae0d04630704631d83adf23e44af9be1b739efaee1ee8a820fc1ff222446f35453ce52ce56420cc1bf8c8208410f9c4e9a9cce9c98218c33f4616463ce6463070463ce6462ce636414e1246aee1ccb9af235469fdce8cce8a8b1d23a6f1f0be1f646dee21ec56f9de1dd3a2f20ac12f234c66fb070a8b0c08a208410f22bc57fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 170 := .of 0x988ae520904613463646364321dd3b8f1f53e8fc2e6245457f9be1b1396f209c16f227c52f3070461eed210420f8bce9bce8bce89d98fce89216c2ff20504616464636463646464ce624e64644e14e51e6e070a8b1c8393f21a450f9de1da39af208410f852e20c416f232c63fc8a8b8a8b8a8d090a8c208c11f22ac55fa6e9200c05f5ee8d0e204c01f6aee5ee1f73eef13ecbedce73e51ee0ea3e17e77e57eece20b415f
instance : G 171 := .of 0x988ae51090463100641d8baef61e6245c5af9be1b439afaee208412f223448f35261ce64320fc21f820bc17f8c8abdce9821c43af040463ce630b046105044e651f7beff427ee8a8ece8c8b1cfba1f1f73f0f22045af9de1dbb9efcce8b9e235c68f100a8b090a8d208c11f225c4bf920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 172 := .of 0x9cce8ae620b04635453080641d2ba3f62e673ee3e245459f9be1b439af06e209c15f22dc5df15234634e620f420fad8c8bce9208c11f9abce9218c33f44e0704636463616164ce62646263636504e6296e8d4e8a8c8d1c538cf1f5bedf22ac6ff9de1dbb9efd4e2be9be8b2e23b474f080a8b8a8b0b0a8c209412f226c4dfdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 173 := .of 0x72e0f0463646242040641dabb3f1f6bebf24a45ff9be1b1396fffe229c56f4646261ce120dc1df8c4e8a8a8bce8c4eccceccce89219c35f26461646164636464636464634e646463651c2b84f23546bf32367ee9ece8c8a8a1c8393f21c454f9de1da39afc2e20ac13f233c65f040a8c8c8a8b0e08a209412f22e45cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 174 := .of 0x72e0504610704613463060641dabb3f1f7bedf24ac60f9be1b1396fefe229455f463621223447f1da3b5f8fce8209412f8bce89b208410fbce98dce89219c35f2150463050463ce636264ce04e6465d6e8c9b8a1c8b94f21d456f9de1da39afbae209c11f233c65f060a8b8a8d070a8d0408a20ac15f227c4ff20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 175 := .of 0x72e070463646361346431646364641dbbb5f12ea2e624945ff9be1b1396fdfe227c52f3604e366e8210420f8bce89ad4ed98b8bceac8cce89218432f264616364630d046364644e636404e3ce3568ee9238c70f1d03a1f8b1c8b94f21e458f9de1da39afc4e872e20840ef234466fa8a8b8a8d8a8a8d8b8a8b0608a209c13f22e45cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 176 := .of 0x988ae510904631104631da3b2f12ea2e624945ff9be1b1396fdfe229455f3504e54320cc1bf8c4e820bc17f8c9a9dce9821d43cf040463ce630b04616463ce63641f73eef3ce6437ee8a8208410f8b1c9395f21e458f9de1da39afc4e872e20840ef234466fb110a8b090a8d208c11f22d45afe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 177 := .of 0x9cce987ae520b046354530a0641da3b2f1f5be9f24cc62f9be1ae392f208c14f22ac58f36462434eee8d8d9dce8bceb20a414fc4e921a436f2090463646364646162ce646463631f7beff3246c6e9b8c8a8b1c638ff21cc56f9de1d8b96fcae20bc15f235468f0a0a8b8a8b0b0a8c209412f22f45efeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 178 := .of 0x72e0f046364646362641d3ba5f62e60ce208c0ff6246c5cf9be1b439af2ee20a416f22ac57f3416461f73eef646212c27fca8b9d4e8c8a8209412f8921ac37f2070463ce6364646364634e64646160ce640ce518ee8a8209412f8a8d8b1c7390f1f53ecf22846af9de1dbb9efbce80aefce8b2e239470fa8c8b8a8a8b0e08a209412f229c53fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 179 := .of 0x9cce8ae620b04625453646463621d2ba3f2ae6aaebbe24745cf9be1b1396f2ee20ac17f22cc5bf354316461f73f0fa212c25f8b8c9c9c8a820a414fd9218c33f20b04626361636462626364ce6363ce0ce62fee8a8d8a8b1c5b8df1f4bebf229c6ef9de1da39afdde53e6ae8eae23ac73fc8b8a8a8b8a8c0b0a8c209c13f22d45afeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 180 := .of 0x988ae520b0461530b04631d1ba1f52e693edbe248c5ef9be1b1396f0ee208412f22e45ef364ce234e620bc19f9c8208c11f8b89af4e8dcce9218432f26109046307046162ce640406304e538ee8d4e8bce8b1c438af1f73f0f22bc72f9de1da39afcce33e7be8c2e23c476fb0b0a8b8d0a08a209c13fc822d45afe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 181 := .of 0x988ae520b0463530b04631d9bb1f1f63eafbae624945df9be1ae392f208c14f22b459f3643253634e620f420fad9f4e8b8f4eadcce9219c35f261050463630504616264ce6163624e651f73eef6196e8d4e8b8c8a8b1c638ff21cc56f9de1d8b96ff4e85ae20b414f235468f22fc5ef1d33a7f0b0a8b8b0b0a8c209412f22ec5dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 182 := .of 0x72e0f04636461345164631d23a2f62e62ce20ac13f6249c60f9be1b1396f0ee208412f22dc5df36241ce58ee820cc19f9c89abce89bbce9f4e8e4e89219c35f26464610504630b0462634e6204e34e644e465c6e8ece9c8b1c3b89f1f73f0f22bc72f9de1da39afbce81f6bebfdce8b2e23d478fb8a8d8a8d8a8b0e08a209412f22e45cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 183 := .of 0x9cce8ae626209046354510a0641d7badf1f5be9f24fc66f9be1ab38ef208c14f22d45df354526324ee820a414f8cce8f4e89abce9209c13f9ac4e921ac37f30b04630b0461644e6464631f7beff324ce6c6e9b8c8a8b1c438bf21e45af9de1d7392fcae20bc15f23746cf0a0a8d8a8b090a8c8c20a414f230460feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 184 := .of 0x72e0b046164613464316364641d0b9ff42e6a3ee3e24b461f9be1ae392f06e208c13f22fc61f3644e324e6f6e9209412f8b89ad4ec98bce89ac4e8e4e8921a436f264646113046364644e6361636404e63567ee9e4e8c4e8b1c1384f1f6beff22dc77f9de1d8b96fd4e2be6be8d2e23f47cfa8a8b8d8a8a8d8a8d0a08a20b416f22ac55fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 185 := .of 0x988ae520d04624262080641d13a0f52e673ecbe24cc64f9be1ae392f1ee209414f22f460f36362136e820ec1df8cce8a8b8abac4e20bc17f89219c35f20d04636464626461623746ff1c5b8af644e62636304e4ce3208412f8c8b8b1c3388f1f63eef22c474f9de1d8b96fbce43e9be8c2e23d478f080a050c0c08a20ac15fc822ec5dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 186 := .of 0x72e0b04616464ce3464316463541d1ba1f52e693edbe24bc62f9be1ae392f0ee208412f22e45ef364ce534e620d41cf9bcea98d4e98b98bce89ac4e8e4e89219434f2646461090463090463634e64040630ce538ee8d4e8bce8b1c2386f1f73f0f22d476f9de1d8b96fcce33e7be8c2e23e47afa8b8a8d8a8a8bce8a8d0808a20b416fa822fc5ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 187 := .of 0x72e1104630a0641d3ba4f246454f9be1ae392fb6e208c13f8a8a22644ef4ce62ce534e64641212c27f8208c11f8c4e8a8a8ccebda921dc3df26164624e64630704634e6164ce05036464651f7beff6196e8a8a8d4e8dce8bce1ccb9bf46461f6beff222c61f9de1d8b96f20bc14f23ac72f0a0a8b1008a20a414f229c53f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 188 := .of 0x72e11046363646253621cfb9df52e61ce20ac13f624bc62f9be1ae392f1ee20a416f22fc61f3536261f5bebf27ee8213426f8b8b8abc9b8c820c418fa921bc39f20b046163636264636462644e6464644e04e624ce66ee920ac15f8c8b8b1c2386f1f53ecf22c474f9de1d8b96fcce81f6bebfece8c2e23e47afc8b8c8a8b8b1008a20a414f22fc5ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 189 := .of 0x988ae52646462642341120641d8baff1f5be9f252c6af9be1a838af208c14f22c45bf0604636ceed213c27fe4e98b9c8a8c4e89219c35f264646263150464ce62ce63631f73eef41c6e8b0608a1c2387f21fc5ef9de1d5b8efcae20bc15f239470f120a8d8b8a8c8a8a8c20ac15f231c63feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 190 := .of 0x72e1304630704621d3ba4f247456f9be1ae392f04eddeb5e520c41af8a227450f36433ce424e6157ee8213426fa208410f8208c11f9d8a8da921ec3ff263ce610704630904634e62ce63050462651f7beff61a6e8d8e4e8cce8a8b1cbb99f461f33e8f94de25e22ec77f9de1d8b96f20ac12f23ac72fc070a8b1208a20b416f22a454fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 191 := .of 0x988ae520d0463050463626464631ce39af4ae67bed3e24f467f9be1ab38ef16e209c15f231c65f451621208412f8c8a8a8b89adce920bc17f8921ec3ff20b0463646464ce6403044e63626363641f73eef6465d6e8c9d8a1c0382f1f5bedf22e479f9de1d7392fc4e3be93e8cae24047efb8a8a8c8b050a8b0d0a8c20a414f230460feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 192 := .of 0x988ae520f0462100641d63aaf1f6bebf25346bf9be1a838afffe22e45ff4646264634e220f420f820ac15f8a8208c11f8cced9222c47f2646109046209046164ce646464ce6363651f63ecf6196e8d4e8a8c8a8a1c2387f220c60f9de1d5b8efc2e20ac13f239c71f100a8c0f0a8c20bc17f22c458fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 193 := .of 0x72e0f0461346431080641cfb9df42e69bee3e24e465f9be1ab38ef06e209414f230c63f46463514e6c6e1d9bb4f22844ff20c418fbc4ebce98d4e89af4e8e4e8921ac37f264646113046164604e64ce641f73eef52568ee9f4e8b8a8a1beb7ff1f63eef22f47bf9de1d7392fd4e2be73e8d2e241c81f080a8d8a8a8d0e08a20a414f231462fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 194 := .of 0x72e1104613461060641d83aef1f63eafbae624c461f9be1ab38efb6e34e620fc21f228452f36433ce62ce625a6e821542afb98bce89adcebcea8fce8921b438f2050463ce1304644e61f5bebf6364641f7beff619ee8c8dce8cce8a8b1c9394f1efbe1f8d4e224465f9de1d7392ff4e85ae20b414f23746cf060a8d8a8d1008a20ac15f231462fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 195 := .of 0x72e1104630b04621d23a1f24a45af9be1ab38ef04edde95e520e41ef8a228452f15633ce634e63556e8213c27fbc4e8f4e8f4e9a9e4e8921ec3ff2646463ce05046305046164646160ce6363651f73eef2543aee8b8d4e8cce1cdb9cf234467fd1c9b95f461f13e4f96de25e23047bf9de1d7392f20ac12f23cc76fc0b0a8b1008a20a414f231462fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 196 := .of 0x72e110463630904631d23a1f24a45af9be1ab38ef04eddeb5e520c41af8a228c53f36433ce324e6166eea214c29f8208c11f8b9f4e8d8ccea9220442f264616105046363070462634e62ce630704631f73eef61a6e8d8e4e8cce8a8b1c9b95f461f33e8f94de25e23047bf9de1d7392f20ac12f23cc76fb090a8b8b1008a20bc17f22bc57fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 197 := .of 0x988ae520f0462100641d1ba0f24e460f9be1a838afb6e209c15f229454f4646264634e220f420f820ac15f8a8208c11f8cced9222c47f2646109046209046164ce646464ce6363651f63ecf6196e8d4e8a8c8a8a1c7b91f1f5bedf225c69f9de1d5b8ef209c10f23ec7af100a8c0f0a8c20bc17f233c67f209413f1f83f7f66e993e208409f7ae61ce19ecbe8ece94ae6a9e9be1f83f4f205c03f75e1f53f5f20a414f20bc16f
instance : G 198 := .of 0x988ae520d0464ce3463070463040641d43a6f1f5be9f258c72f9be1a2382f208c14f230c64f040464ce296e820a414f8c8208410f8bcec8dce9820bc17f8921d43cf20d046364630704636164ce646264631f63ecf32aee8bce0408a1beb80f222c66f9de1d2b86fcae20bc15f23cc77f040a8b070a8b8a8bce0d0a8c20bc17f22f45efbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 199 := .of 0x72e1304630c0641d0b9ef24c45cf9be1a838afb6e208c13f8a8a229454f4ce62ce534e64641212c27f820a414f8dce8a8a8ccebda9220c43f26164624e6464630904634e6164ce05036464651f6bedf6196e8a8a8d4e8dce8bce1c8b93f46461f6beff225c69f9de1d5b8ef20bc14f23ec7af0c0a8b1208a20b416f22cc59f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 200 := .of 0x72e15040503060641d0b9ef24d45ef9be1a838afaee36e820e41cf8a229c55f36433ce324e616beea214c29f8b8b920a414f8d8ccea9221c45f26461610904050305040302ce630704651f6bedf6196e8d8e4e8cce8a8b1c8392f461f23e4f6c6e22646af9de1d5b8ef20ac12f23ec7af060a050b1408a20c418f22d45afbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 201 := .of 0x988ae520d04636323620e0641d4ba7f1f6bebf259473f9be1a2382fffe22fc62f4646254520a416f820a414f9ab9dceb8b820bc17f8921e43ef20b046363610b046164ce646464ce631f5bebf42c6e8a8c8a8a1beb80f223c68f9de1d2b86fc2e20ac13f23d478f0e0a8c050b0d0a8c20bc17f234c69feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 202 := .of 0x72e0704620904630b046364641d3ba5f02ea2e6254c6ef9be1a5386fefe230463f464ce224e545209c15f8f4e920b416f9209c13f8a8a8ccea9223c49f264644e0b04630b046364634e64ce63ce64651f5bebf64649ee8a8e4e9bce8a1c0383f223466f9de1d438afcce872e209410f23c476fa8a8b0b0a8b090a8c0608a20c418f22ec5dfbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f

end RookTable

set_option maxHeartbeats 3600000 in
theorem OMA.solution : OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro n hn h hex
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (hex (by decide)).elim
