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

instance : G 264 := .of 0x988ae521304636434ce130463080641c3b85f1f5be9f279c9ef9be181356f208c14f241485f040464ce296e820fc1ff8c820ec1df89c8209412fbce8210420f8922a456f2110463646311046163070464ce646264631f0be1f32aee8bce0408a1a8b54f233492f9de1c235afcae20bc15f252ca3f080a8b130a8bce8a8b130a8c211422f23fc7ffbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 266 := .of 0x988ae51190463150463080641c3b85f12ea2e627649bf9be18435afdfe23fc82f3604e24521442af8c9210420f820ec1df8a8dcea8233c69f040463ce0f0463110461630704644e636463ce1efbdff437ee8a8208410f8b1ab359f234c94f9de1c3b5efc4e872e20840ef251ca1f080a8b150a8b190a8d210c21f243c87fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 267 := .of 0x988ae52150463643253110463080641c4386f1f6bebf27a49ff9be181356fffe240483f4646254520fc21f8c920d41afb9208c11fa9bce8211c23f8922b458f21304636464610d046163070464ce646464ce631f03e0f42c6e8a8c8a8a1a8b54f234494f9de1c235afc2e20ac13f2534a4f080a8b110a8b8c8a8b150a8c211422f24548afeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 268 := .of 0x72e635213046354531c0641bab73f12e6c3ee3e275499f9be18435af06e209c15f245c8df3643251ce621442af9a920ec1df8bce8210420fa9208c11fa9bece922444af3636111046364630f0463ce05046162646252641f13e2f52568ee9ece8c8a8b1a4b4bf1f5bedf242caff9de1c3b5efd4e2be4be820840ef25bcb5f1c0a8b8a8b130a8cab210420f23fc7ffdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 269 := .of 0x72e626463531304613463180641c3384f1f6bebf27a49ff9be181356fffe241485f4646241ce4216c2ff8a8208c11f9bce89b211422f208410fb8bce8aece9225c4df364646363190463070463ce090464ce6464636519b335f2554abf32367ee9ece8c8a8a1a8353f234494f9de1c235afc2e20ac13f253ca5f180a8b8a8d130a8b8b8a8c211c23f24648cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 270 := .of 0x988ae521d04630d04630c0641c2b83f1f6bebf27a49ff9be181356fffe241c86f4646264634e2213c29f8c4e820cc19f8213426f8cced923646ef264611504630d04636461050464ce646464ce6363651efbdff6196e8d4e8a8c8a8a1a8353f234494f9de1c235afc2e20ac13f253ca5f0c0a8b0d0a8b1d0a8c212424f23fc7ffbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 271 := .of 0x72e07046243530d0463531e0641c3384f12ea2e627949ff9be181356fdfe240483f361f73eef2215c2df8a820d41af8b820cc19fab209412fbd4ea9e4e89226c4ff26464626463630d0463630d0463ce0904644e6364644e1efbdff63567ee9259cb2f1b0361f8b1a8b54f236498f9de1c235afc4e872e20840ef2544a6f1e0a8b8b0d0a8b8b8c0608a211422f24648cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 273 := .of 0x988ae511904635342420d0463080641c2b83f1f6bebf27d4a3f9be17e352fffe241c86f4646254520fc21f8c920a414fbafcea8b9b8215c2bf9822cc5bf1a04636364630b046163070464ce646464ce631f03e0f42c6e8a8c8a8a1a6b50f235c98f9de1c0b56fc2e20ac13f2554a8f080a8b0d0a8c8c8b8b190a8d212424f246c8dfeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 274 := .of 0x72e63531b046309046354530a0641b9370f1ae6bbee3e27849df9be181356f06e209c15f247490f3545361ce4213c29f8c8bcea209c13f9214c29f9ac4eb9b20bc17f922544cf363644e1704630904636463610504616261646363651f03e0f6296e8ece8b8a8b1a3348f1f5bedf2444b3f9de1c235afd4e2be53e8fae25d4b8f0a0a8b8a8b090a8b1b0a8b8b212424f241482fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 275 := .of 0x72e0504631704613463180641c1b81f1f6bebf27d4a3f9be17e352fffe242c88f4646241ce4218432f8a8f4e9bce89b213426f208410fb8cce8922dc5df26462621b0463050463ce0b0464ce6464636519832ff2574aff32367ee9ece8c8a8a1a634ff235c98f9de1c0b56fc2e20ac13f255ca9f180a8b8a8d170a8b0408a211c23f247c8ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 276 := .of 0x988ae52631b04631e0641c1380f1f6bebf27d4a3f9be17e352fffe243489f4646264234e621542cf9d820d41af821742ef89c9237c71f11b04630d046161070464ce646464ce6363651ef3def6196e8d4e8a8c8a8a1a634ff235c98f9de1c0b56fc2e20ac13f255ca9f1e0a8b1b0a8b8c212c25f241482fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 278 := .of 0x988ae511b04631504630a0641c0b7ff12ea2e627c4a3f9be17e352fdfe242c88f3504e543215c2df8c8210420f8210420f9a9dce98236c6ff040463ce110463110461630904644e636463ce1eebddf437ee8a8208410f8b1a7351f237c9cf9de1c0b56fc4e872e20840ef255ca9f0a0a8b150a8b1b0a8d211c23f246c8dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 279 := .of 0x988ae521704636432521e0641c1380f1f6bebf2804a7f9be17b34efffe243489f46462545210422f8d920d41afba209412fa9bce8213426f8922dc5df21504636464630f046161070464ce646464ce631ef3def42c6e8a8c8a8a1a4b4cf23749cf9de1bf352fc2e20ac13f2574acf1e0a8c8c8a8b170a8c212424f248490feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 280 := .of 0x72e05046311046134631e0641b7b6df12e6c3ee3e27b4a1f9be17e352f06e209c15f248c93f3646241ce4215c2df8a820ec1df9bce89b20ec1df209c13fb8cce8922cc5bf26462621504630f0463ce07046162646262641efbdff52568ee9ece8c8a8b1a0b43f1f5bedf245cb7f9de1c0b56fd4e2be4be820840ef25fcbdf1e0a8b8a8d110a8b0408a212424f242c85fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 281 := .of 0x72e1d046353200641bfb7df1f6bebf2804a7f9be17b34efffe244c8cf4646261ce1219c35f8a820bc17f8b820ec1df8cceccce209c13f922e45ef2646164610f0463630b0463ce0d0464ce64646365195329f2594b3f32367ee9ece8c8a8a1a434bf23749cf9de1bf352fc2e20ac13f257cadf200a8b8b1c08a211c23f249492fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 283 := .of 0x72e07046243530f046353200641c037ef12ea2e627f4a7f9be17b34efdfe243489f361f73eef2217430f8a820d41af8b820e41cfab209c13fbdcea9e4e89228c53f26464626463630f0463630d0463ce0b04644e6364644e1eebddf63567ee925dcbaf1ac359f8b1a4b4cf2394a0f9de1bf352fc4e872e20840ef2584aef200a8b8b0f0a8b8b8c0608a212424f249492fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 284 := .of 0x72e635317046134631e0641bf37cf1f5be9f282caaf9be17834af208c14f245c8ef040464ce296e8210420f8d820d41af8bcec9209c13f214428f8b89fce9227c51f1631d04630d046161070464ce6462646363641ef3def62cee8bce0408a1a2b48f237c9ef9de1bdb4efcae20bc15f258caff1e0a8b8a8d170a8b8b213c27f244488fe7e6be7bec5e73ebbe6a3ed1e1fc3f3f8de1fbbfdf8d4e1ee2ce7aee1e5deb6e20a413f
instance : G 285 := .of 0x72e646463110461346431220641bfb7df1f7bedf283cacf9be17834afefe24448bf463624b6e820f41ef8ab20ec1df20a414f98d4e89a20fc1ff8c4e8922dc5df264632d0463ce0b0464ce6152531efbdff4225ccbaf1a8351f8c8b8a1a2b48f239ca2f9de1bdb4efbae209c11f259cb1f220a8d8a8a8d110a8b9a9a212424f24ac95fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 286 := .of 0x72e635317046134631e0641bf37cf1f5be9f282caaf9be17834af208c14f245c8ef040464ce296e8210420f8d820d41af8bcec9209c13f214428f8b89fce9227c51f1631d04630d046161070464ce6462646363641ef3def62cee8bce0408a1a2b48f237c9ef9de1bdb4efcae20bc15f258caff1e0a8b8a8d170a8b8b213c27f24ac95fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 287 := .of 0x72e09046311046242200641be37af1f6bebf2834abf9be17834afffe24648ff4646261ce1219c35f8a820bc17f8a8a820fc1ffcc4e209c13fcce8922f460f2646164631304630d0463ce0d0464ce64646365193325f25b4b7f32367ee9ece8c8a8a1a2347f238ca0f9de1bdb4efc2e20ac13f259cb1f200a8c8c110a8b0808a212c25f24ac95fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 288 := .of 0x988ae521704636434ce1104630e0641bdb79f1f5be9f285caef9be175346f208c14f247491f040464ce296e8213426f8b820ec1df89c820a414fbce8213426f8922f460f21504636463110462620b0464ce646264631eebddf32aee8bce0408a1a0b44f2394a2f9de1bc34afcae20bc15f25acb3f0e0a8b110a8bce8a8b170a8c213426f245c8bfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 290 := .of 0x988ae511d04631504630c0641bdb79f12ea2e62824abf9be17834afdfe245c8ef3604e245217430f8c9210420f8211c23f8a8dcea8239c75f040463ce130463110461630b04644e636463ce1edbdbf437ee8a8208410f8b1a3349f23aca4f9de1bdb4efc4e872e20840ef259cb1f0c0a8b150a8b1d0a8d212c25f249c93fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 291 := .of 0x988ae52190463643252200641be37af1f6bebf2864aff9be175346fffe24648ff46462545211c25f8d920d41afba209c13fa9bce8214c29f89230462f21704636464630f046161090464ce646464ce631ee3dcf42c6e8a8c8a8a1a0b44f23a4a4f9de1bc34afc2e20ac13f25b4b4f200a8c8c8a8b190a8c213426f24b496feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 292 := .of 0x72e2304636464613463120641b4b67f12e6c3ee3e2814a9f9be17834af06e209c15f24bc99f3643251ce6217430f9a9c4e8bce89ad4eece217c2ff8cce89232c67f264611b04630904636463ce09046162646262641eebddf52568ee9ece8c8a8b19cb3bf1f5bedf248cbff9de1bdb4efd4e2be4be820840ef263cc5f120a8b8a8d8a8a8b2208a213426f245c8bfdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 293 := .of 0x72e6264635317046134631c0641bd378f1f6bebf2864aff9be175346fffe247491f4646241ce4219c35f8a8208c11f9bce89b214428f209412fb8bce8afce9229c55f3646463631d0463070463ce0d0464ce64646365191321f25d4bbf32367ee9ece8c8a8a1a0343f23a4a4f9de1bc34afc2e20ac13f25bcb5f1c0a8b8a8d170a8b8b8a8c213c27f24c498fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 294 := .of 0x988ae522104630d0463100641bcb77f1f6bebf2864aff9be175346fffe247c92f4646254334e6216c2ff9c4e820cc19f8219432f9ab923c47af44e1d04630d04636461090464ce646464ce6363651edbdbf6196e8d4e8a8c8a8a1a0343f23a4a4f9de1bc34afc2e20ac13f25bcb5f100a8b0d0a8b210a8c214428f245c8bfbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 295 := .of 0x72e626464631904613464311a0641bdb79f12ea2e62854aff9be175346fdfe245c8ef361f73eef3218c33f8a8f4e89ad4e208410f98213426f8cad4e8a89231464f305046361270463ce0d04644e6364644e1ee3dcf63567ee9261cc2f1a8351f8b1a0b44f23c4a8f9de1bc34afc4e872e20840ef25c4b6f1a0a8d8a8a8d190a8b8a8a8c213c27f24c498fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 297 := .of 0x988ae511d0463525234630b04630c0641bcb77f1f6bebf2894b3f9be172342fffe247c92f46462545212c27f8c9208c11fbbce208c11fa8a8b9218c31f98231c65f1e04636463646463070461630b0464ce646464ce631ee3dcf42c6e8a8c8a8a19eb40f23bca8f9de1bab46fc2e20ac13f25d4b8f0c0a8b0b0a8b8a8c8c8b1d0a8d214428f24cc99feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 298 := .of 0x72e2504636464613463120641b3364f12e6c3ee3e2844adf9be175346f06e209c15f24d49cf3643251ce6217430f9d9c8bce89ad4eece219432f8cce8923446af264611d046309046361610904616264626264651ee3dcf528ee8ece8c8a8b19b338f1f5bedf24a4c3f9de1bc34afd4e2be4be820840ef2654c8f120a8b8a8d8a8a8b2408a214428f24748efdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 299 := .of 0x72e1b04613464310f0463100641bcb77f1f7bedf289cb4f9be172342fefe247491f463624b6e8210c21f89b20e41cf20a414f98d4e89ac8213c27f89230c63f21504611b0464ce0d0464ce616263641edbdbf619d339f260cc2fd6e8c8b8a19f341f23ccaaf9de1bab46fbae209c11f25d4b8f100a8b0f0a8d8a8a8d1a08a214c29f24dc9bfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 300 := .of 0x988ae521904636434ce1304630e0641bab73f1f5be9f28bcb6f9be16f33ef208c14f24a497f040464ce296e8214428f8c820ec1df89c820ac15fbce8214c29f89231c65f21704636463110461630d0464ce646264631edbdbf32aee8bce0408a19cb3cf23c4aaf9de1b9342fcae20bc15f25ecbbf0e0a8b130a8bce8a8b190a8c214428f248c91fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 303 := .of 0x988ae521b04636432531104630e0641bb374f1f6bebf28c4b7f9be16f33efffe249495f4646254521442af8c920d41afb920a414fa9bce821642cf89232c67f21904636464610d0461630d0464ce646464ce631ed3daf42c6e8a8c8a8a19cb3cf23d4acf9de1b9342fc2e20ac13f25f4bcf0e0a8b110a8b8c8a8b1b0a8c214428f24e49cfeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 304 := .of 0x72e1b0461346153240641ba372f1f7bedf28ccb8f9be16f33efefe249c96f463523b6e8210c21f8a820ec1df9ba920ac15fbcea9821642cf89232466f22304630f0463ce0d0464ce616263641ed3daf6465d6e8c9b8a19cb3cf23e4aef9de1b9342fbae209c11f25fcbdf240a8b8d8a8d1a08a21542af248c91f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 305 := .of 0x72e1b0461346153240641ba372f1f7bedf28ccb8f9be16f33efefe249c96f463523b6e8210c21f8a820ec1df9ba920ac15fbcea9821642cf89232466f22304630f0463ce0d0464ce616263641ed3daf6465d6e8c9b8a19cb3cf23e4aef9de1b9342fbae209c11f25fcbdf240a8b8d8a8d1a08a21542af249492f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 306 := .of 0x72e1b0461346153240641ba372f1f7bedf28ccb8f9be16f33efefe249c96f463523b6e8210c21f8a820ec1df9ba920ac15fbcea9821642cf89232466f22304630f0463ce0d0464ce616263641ed3daf6465d6e8c9b8a19cb3cf23e4aef9de1b9342fbae209c11f25fcbdf240a8b8d8a8d1a08a21542af24c498fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 307 := .of 0x72e626464631b04613464311c0641bab73f12ea2e628b4b7f9be16f33efdfe248c94f361f73eef321a436f8a8f4e89ad4e208c11f98214c29f8cad4e8a89233c69f305046361290463ce0f04644e6364644e1ed3daf63567ee9265ccaf1a4349f8b19cb3cf23f4b0f9de1b9342fc4e872e20840ef2604bef1c0a8d8a8a8d1b0a8b8a8a8c214c29f24f49efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 308 := .of 0x6ae21046354530d046254530e0641ba372f12ea2e628b4b7f9be16f33efdfe249495f3604e346218c33f9c8a820cc19fabced4e213426f9ad4ef4e98233468f060463ce15046364630f0462630d04644e636463ce1ecbd9f437ee8a8208410f8b19d33df23f4b0f9de1b9342fc4e872e20840ef25fcbdf0e0a8b8a8c0d0a8b8a8b2008a214c29f24fc9ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 309 := .of 0x72e1704636461346431260641b9b71f1f7bedf28fcbcf9be16c33afefe24a497f463624b6e8212424f8ab20ec1df20b416f98d4e89abce8213426f89232c67f21504631d0463ce0f0464ce6162631ecbd9f42264ccaf1a0341f8c8b8a19ab38f23fcb2f9de1b7b3efbae209c11f261cc1f260a8d8a8a8d8a8b1608a21542af250ca1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 310 := .of 0x72e23046243421e0641b0b5ff1ae6bbee3e28a4b5f9be16f33ef06e209c15f24fca1f3545361ce5218432f8da20a414f9a9b209412fa8217c2ff9cce8923446af264611d0463630b0461610b04616261646363651ed3daf6296e8ece8b8a8b197330f1f5bedf24d4cbf9de1b9342fd4e2be53e8fae2694d0f1e0a8c8b8c2208a21542af24a494fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 311 := .of 0x72e09046319046242200641b836ef1f6bebf28f4bbf9be16c33afffe24c49bf4646261ce121cc3bf8a8208c11f8a8a8215c2bfcc4e209c13fcce8923546cf2646164631b0463090463ce110464ce64646365189311f2634c7f32367ee9ece8c8a8a19a337f23ecb0f9de1b7b3efc2e20ac13f261cc1f200a8c8c190a8b0808a214c29f250ca1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 312 := .of 0x988ae521b04636434ce130463100641b7b6df1f5be9f291cbef9be169336f208c14f24d49df040464ce296e8215c2bf8c820ec1df89c820b416fbce821642cf8923446af21904636463110461630f0464ce646264631ecbd9f32aee8bce0408a198b34f23f4b2f9de1b633afcae20bc15f262cc3f100a8b130a8bce8a8b1b0a8c21542af24bc97fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 315 := .of 0x988ae521d0463643253110463100641b836ef1f6bebf2924bff9be169336fffe24c49bf46462545215c2df8c920d41afb920ac15fa9bce8217c2ff8923546cf21b04636464610d0461630f0464ce646464ce631ec3d8f42c6e8a8c8a8a198b34f2404b4f9de1b633afc2e20ac13f2634c4f100a8b110a8b8c8a8b1d0a8c21542af2514a2feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 316 := .of 0x72e1d0461346153260641b736cf1f7bedf292cc0f9be169336fefe24cc9cf463523b6e8212424f8a820ec1df9ba920b416fbcea98217c2ff89234c6bf22504630f0463ce0f0464ce616263641ec3d8f6465d6e8c9b8a198b34f2414b6f9de1b633afbae209c11f263cc5f260a8b8d8a8d1c08a21642cf24bc97f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 317 := .of 0x72e1d0461346153260641b736cf1f7bedf292cc0f9be169336fefe24cc9cf463523b6e8212424f8a820ec1df9ba920b416fbcea98217c2ff89234c6bf22504630f0463ce0f0464ce616263641ec3d8f6465d6e8c9b8a198b34f2414b6f9de1b633afbae209c11f263cc5f260a8b8d8a8d1c08a21642cf24c498f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 318 := .of 0x72e1d0461346153260641b736cf1f7bedf292cc0f9be169336fefe24cc9cf463523b6e8212424f8a820ec1df9ba920b416fbcea98217c2ff89234c6bf22504630f0463ce0f0464ce616263641ec3d8f6465d6e8c9b8a198b34f2414b6f9de1b633afbae209c11f263cc5f260a8b8d8a8d1c08a21642cf24f49efc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 319 := .of 0x988ae520904631504631904630e0641b636af12ea2e62914bff9be169336fdfe24d49df361f73eef4ce218432f8c4e8a8210420f8212c25f8c4e8ccea9241484f264616463150463110463ce64630d04644e6364644e1eb3d6f63567ee9269cd2f1a0341f8b198b34f2424b8f9de1b633afc4e872e20840ef2644c6f0e0a8b190a8b150a8b090a8c214c29f2514a2fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 320 := .of 0x6ae23046354530d04625453100641b736cf12ea2e62914bff9be169336fdfe24c49bf3604e64321a436f8c8a820cc19fbbcedce213426f9ad4e208c11f98235c6df080463ce15046364630f0462630f04644e636463ce1ebbd7f437ee8a8208410f8b199335f2424b8f9de1b633afc4e872e20840ef263cc5f100a8b8a8c0d0a8b8a8b2208a215c2bf252ca5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 321 := .of 0x72e1904636461346431280641b6b6bf1f7bedf295cc4f9be166332fefe24d49df463624b6e8212424f8db20ec1df20bc17f98d4e89abce8214c29f8923546cf21704631d0461610f0464ce6162631ebbd7f42268cd2f19c339f8c8b8a196b30f242cbaf9de1b4b36fbae209c11f265cc9f280a8d8a8a8d8a8b1808a21642cf253ca7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f

end RookTable

set_option maxHeartbeats 3600000 in
theorem OMA.solution : OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro n hn h hex hskip
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (hex (by decide)).elim | exact (hskip (by decide)).elim
