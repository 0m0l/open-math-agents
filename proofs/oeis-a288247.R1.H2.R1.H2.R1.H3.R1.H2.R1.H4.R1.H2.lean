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

instance : G 467 := .of 0x72e090463330462423a064191320f1f6bebf2dd523f9be11e2d2fffe2734e9f4646261ce1230462f8a8208c11f8a8a8229452fcc4e210420fcce89255cadf264616463350463090463ce2b0464ce6464636514828ff29752ff32367ee9ece8c8a8a1662cff265d18f9de190ad6fc2e20ac13f295d29f3a0a8c8c330a8b0808a221c43f277ceffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 468 := .of 0x72e0b04632f0463533c064191320f1f63eafa2e62dad20f9be11e2d2f208c14f273ceaf46354ce624e63222d45cf8d820ec1df8b822644cfbcafce210c21f9255cadf2050461632f0463630f046161230464ce6363646463ce651dfbbff517ee8b8e4e8bce8b8a1662cff264d16f9de190ad6fdce872e20b414f295528f3c0a8b8b2f0a8b0a08a222444f272ce5fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 471 := .of 0x6ae0704633304635451543136064192322f12ea2e62dc523f9be11e2d2fdfe2714e5f3604e36ee822cc59f820a414f89abce20f41ef98bce8229452f9c9dce982554acf040461633304631504612704644e636463ce641dfbbff6163ac6f29ad36fa6e8208410f8b167ad2f267d1cf9de190ad6fc4e872e20840ef295528f360a8d8a8d8a8b330a8b0608a223446f2784f0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 472 := .of 0x72e3b04613462545338064191320f1f5be9f2dfd26f9be11b2cef208c14f273ceaf040464ce396e8228450f8a820a414fcbce20fc1ff89bcea9822e45cf89255cadf23f04626463090463ce270464ce6462646363641dfbbff62cee8bce0408a164accf26651af9de18f2d2fcae20bc15f296d2bf380a8b8a8c8a8d3a08a223446f2794f2fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 473 := .of 0x72e3504635205046134633a06419031ef1f7bedf2e0d28f9be11b2cefefe273ceaf26215ee8dce822644cf820a414f8bce89adce210c21fa8b8229c53fd92544aaf233046364620904630904612b046164646262641df3bef6163ac6f29ad36fe6e8c8c165acef26851ef9de18f2d2fbae209c11f296d2bf3a0a8b8a8d050a8c8b3408a223c47f2794f2fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 474 := .of 0x6ae6463545335046154530d04632a06419031ef1f6bebf2e0527f9be11b2cefffe2744ebf4646261ce2c6e8229452f8b820bc17f8bcec9210420f22ac55f9bce20f41efbce98248c93f4646364633b04630b046262270464ce646463646363651dfbbff6296e8ece8c8a8a164accf26751cf9de18f2d2fc2e20ac13f29752cf2a0a8b0d0a8b8a8d350a8b8a8b8a224c49f2744e8fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 478 := .of 0x72e3d04626312633a06418fb1df1f5be9f2e2d2af9be1182caf208c14f2754edf040464ce396e8228450f8d820a414fcb210c21fa8b8a822fc5ff89257cb1f23d046363646309046161270464ce6462646363641df3bef62cee8bce0408a162ac8f267d1ef9de18dacefcae20bc15f298d2ff3a0a8b8c8b8c3c08a223c47f27acf5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 479 := .of 0x72e090463350462423c06418e31af1f6bebf2e352bf9be1182cafffe2764eff4646261ce1231c65f8a8208c11f8a8a822ac55fcc4e210c21fcce892584b2f264616463370463090463ce2d0464ce64646365143285f29b537f32367ee9ece8c8a8a1622c7f268d20f9de18dacefc2e20ac13f299d31f3c0a8c8c350a8b0808a222c45f27acf5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 480 := .of 0x72e0b0463310463533e06418e31af1f63eafa2e62e0d28f9be1182caf208c14f276cf0f46354ce624e63222ec5ff8d820ec1df8b8227c4ffbcafce211422f92584b2f205046163310463630f046161250464ce6363646463ce651debbdf517ee8b8e4e8bce8b8a1622c7f267d1ef9de18dacefdce872e20b414f299530f3e0a8b8b310a8b0a08a223446f275cebfdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 484 := .of 0x72e3d0461346254533a06418e31af1f5be9f2e5d2ef9be1152c6f208c14f276cf0f040464ce396e8229c53f8a820a414fcbce210420f89bcea9822fc5ff892584b2f24104626463090463ce290464ce6462646363641debbdf62cee8bce0408a160ac4f269522f9de18c2cafcae20bc15f29ad33f3a0a8b8a8c8a8d3c08a224448f27c4f8fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 485 := .of 0x72e3704635205046134633c06418d318f1f7bedf2e6d30f9be1152c6fefe276cf0f26215ee8dce8227c4ff820a414f8bce89aece211422fa8b822a454fd9256caff2330462630d04630904612d046164646262641de3bcf615fabef29ed3efe6e8c8c161ac6f26b526f9de18c2cafbae209c11f29ad33f3c0a8b8a8d050a8c8b3608a224c49f27c4f8fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 486 := .of 0x6ae6463545337046154530d04632c06418d318f1f6bebf2e652ff9be1152c6fffe2774f1f4646261ce2c6e822ac55f8b820bc17f8bcec9210c21f22c458f9bce20fc1ffbce9824ac97f4646364633d04630b046262290464ce646463646363651debbdf6296e8ece8c8a8a160ac4f26a524f9de18c2cafc2e20ac13f29b534f2c0a8b0d0a8b8a8d370a8b8a8b8a225c4bf2774eefbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 490 := .of 0x72e3f04626312633c06418cb17f1f5be9f2e8d32f9be1122c2f208c14f2784f3f040464ce396e8229c53f8d820a414fcb211422fa8b8a8231462f8925a4b6f23f046363646309046161290464ce6462646363641de3bcf62cee8bce0408a15eac0f26ad26f9de18aac6fcae20bc15f29cd37f3c0a8b8c8b8c3e08a224c49f27dcfbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 491 := .of 0x72e090463370462423e06418b314f1f6bebf2e9533f9be1122c2fffe2794f5f4646261ce1233468f8a8208c11f8a8a822c458fcc4e211422fcce8925acb7f264616463390463090463ce2f0464ce6464636513e27bf29f53ff32367ee9ece8c8a8a15e2bff26bd28f9de18aac6fc2e20ac13f29dd39f3e0a8c8c370a8b0808a223c47f27dcfbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 492 := .of 0x988ae523904636434ce1104633006418ab13f1f5be9f2ebd36f9be10f2bef208c14f27a4f7f040464ce296e822cc59f8b820ec1df89c8212c25fbce822cc59f89259cb5f23704636463110462622d0464ce646264631ddbbbf32aee8bce0408a15cabcf26c52af9de1892c2fcae20bc15f29ed3bf300a8b110a8bce8a8b390a8c224448f278cf1fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 496 := .of 0x72e3f0461346254533c06418b314f1f5be9f2ebd36f9be10f2bef208c14f279cf6f040464ce396e822b456f8a820a414fcbce210c21f89bcea98231462f8925acb7f24304626463090463ce2b0464ce6462646363641ddbbbf62cee8bce0408a15cabcf26c52af9de1892c2fcae20bc15f29ed3bf3c0a8b8a8c8a8d3e08a22544af27f4fefe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 497 := .of 0x72e3904635205046134633e06418a312f1f7bedf2ecd38f9be10f2befefe279cf6f26215ee8dce8229452f820a414f8bce89aece211c23fa8b822bc57fd92594b4f2350462630d04630904612f046164646262641dd3baf615bab6f2a2d46fe6e8c8c15dabef26e52ef9de1892c2fbae209c11f29ed3bf3e0a8b8a8d050a8c8b3808a225c4bf27f4fefe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 498 := .of 0x6ae6463545339046154530d04632e06418a312f1f6bebf2ec537f9be10f2befffe27a4f7f4646261ce2c6e822c458f8b820bc17f8bcec9211422f22dc5bf9bce210420fbce9824cc9bf4646364633f04630b0462622b0464ce646463646363651ddbbbf6296e8ece8c8a8a15cabcf26d52cf9de1892c2fc2e20ac13f29f53cf2e0a8b0d0a8b8a8d390a8b8a8b8a226c4df27a4f4fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 502 := .of 0x72e4104626312633e064189b11f1f5be9f2eed3af9be10c2baf208c14f27b4f9f040464ce396e822b456f8d820a414fcb211c23fa8b8a8232c65f8925ccbbf2410463636463090461612b0464ce6462646363641dd3baf62cee8bce0408a15aab8f26dd2ef9de187abefcae20bc15f2a0d3ff3e0a8b8c8b8c4008a225c4bf280d01fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 503 := .of 0x72e090463390462424006418830ef1f6bebf2ef53bf9be10c2bafffe27c4fbf4646261ce1234c6bf8a8208c11f8a8a822dc5bfcc4e211c23fcce8925d4bcf2646164633b0463090463ce310464ce64646365139271f2a3547f32367ee9ece8c8a8a15a2b7f26ed30f9de187abefc2e20ac13f2a1d41f400a8c8c390a8b0808a224c49f280d01fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 504 := .of 0x988ae523b04636434ce13046330064187b0df1f5be9f2f1d3ef9be1092b6f208c14f27d4fdf040464ce296e822dc5bf8c820ec1df89c8213426fbce822e45cf8925c4baf23904636463110461632f0464ce646264631dcbb9f32aee8bce0408a158ab4f26f532f9de1862bafcae20bc15f2a2d43f300a8b130a8bce8a8b3b0a8c22544af27bcf7fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 508 := .of 0x72e410461346254533e06418830ef1f5be9f2f1d3ef9be1092b6f208c14f27ccfcf040464ce396e822cc59f8a820a414fcbce211422f89bcea98232c65f8925d4bcf24504626463090463ce2d0464ce6462646363641dcbb9f62cee8bce0408a158ab4f26f532f9de1862bafcae20bc15f2a2d43f3e0a8b8a8c8a8d4008a22644cf282504fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 509 := .of 0x72e626463533b046134634006418730cf1f6bebf2f253ff9be1092b6fffe27d4fdf4646241ce4234c6bf8a8208c11f9bce89b22f45ef212424fb8bce8a210c21f924dc9df364646363410463070463ce310464ce6464636513726df2a554bf32367ee9ece8c8a8a1582b3f270534f9de1862bafc2e20ac13f2a3d45f400a8b8a8d3b0a8b8b8a8c225c4bf282504fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 510 := .of 0x6ae646354533b046154530d04633006418730cf1f6bebf2f253ff9be1092b6fffe27d4fdf4646261ce2c6e822dc5bf8b820bc17f8bcec9211c23f22f45ef9bce210c21fbce9824ec9ff4646364634104630b0462622d0464ce646463646363651dcbb9f6296e8ece8c8a8a158ab4f270534f9de1862bafc2e20ac13f2a3544f300a8b0d0a8b8a8d3b0a8b8a8b8a227c4ff27d4fafbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 514 := .of 0x72e43046263126340064186b0bf1f5be9f2f4d42f9be1062b2f208c14f27e4fff040464ce396e822cc59f8d820a414fcb212424fa8b8a8234468f8925f4c0f2430463636463090461612d0464ce6462646363641dc3b8f62cee8bce0408a156ab0f270d36f9de184ab6fcae20bc15f2a4d47f400a8b8c8b8c4208a226c4df283d07fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 515 := .of 0x72e0904633b04624242064185308f1f6bebf2f5543f9be1062b2fffe27f501f4646261ce123646ef8a8208c11f8a8a822f45efcc4e212424fcce8925fcc1f2646164633d0463090463ce330464ce64646365134267f2a754ff32367ee9ece8c8a8a1562aff271d38f9de184ab6fc2e20ac13f2a5d49f420a8c8c3b0a8b0808a225c4bf283d07fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 516 := .of 0x988ae523d04636434ce13046332064184b07f1f5be9f2f7d46f9be1032aef208c14f280503f040464ce296e822f45ef8c820ec1df89c8213c27fbce822fc5ff8925ecbff23b0463646311046163310464ce646264631dbbb7f32aee8bce0408a154aacf27253af9de1832b2fcae20bc15f2a6d4bf320a8b130a8bce8a8b3d0a8c22644cf27ecfdfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f

end RookTable

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro n hn h a b c d e f
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (a (by decide)).elim | exact (b (by decide)).elim | exact (c (by decide)).elim
