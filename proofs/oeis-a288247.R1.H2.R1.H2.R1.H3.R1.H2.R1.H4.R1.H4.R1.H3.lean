import OMAReductions.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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

instance : G 423 := .of 0x72e6264633104613464312e06419e33af12ea2e62c4503f9be1362f2fdfe2654cdf3604e36ee8226c4df820a414f89ad4e20d41af9822544af8cabce8a8924bc99f3646463614304611f04644e636463ce641e3bc7f6173ae6f28ad16fa6e8208410f8b177af2f25bcfcf9de19caf6fc4e872e20840ef285508f2e0a8d8a8a8d310a8b8a8c21f43ef26bcd7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 424 := .of 0x72e39046134630b046320064193b25f12e6c3ee3e2c3501f9be1362f2f06e209c15f26ccdbf36432524e6221444f9cce9b820a414f8bcea920dc1bf228450f8cce8924cc9bf264613704630904626264611704616264626263651e3bc7f6296e8e4e8c8a8b1712e4f1f5bedf269d17f9de19caf6fd4e2be4be820840ef28f51cf200a8b0b0a8b8a8d3808a21ec3df266ccdfdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 425 := .of 0x72e2d04635205046134633206419c336f1f7bedf2c8d08f9be1332eefefe267cd2f26215ee8dce8220440f820a414f8bce89adce20ec1dfa8b8223c47fd924a496f22b0463646209046309046123046164646262641e33c6f6173ae6f28ad16fe6e8c8c175aeef25c4fef9de19b2f2fbae209c11f286d0bf320a8b8a8d050a8c8b2c08a21fc3ff26d4dafe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 426 := .of 0x988ae512f046354533806419cb37f1f63eafa2e62c5d04f9be1332eef208c14f2684d3f46354ce624e3226c4ff8a8211c23f8bcea220c41fad20fc1ffc9824bc99f461612704636463130463ce1d0464ce6363646463ce651e33c6f63659ee8e4e9bce8b8a1742ebf25a4faf9de19b2f2fdce872e20b414f28750cf380a8b8a8b2f0a8d21e43cf265ccbfe7e6be7bec5e73ebbe6a3ed1e1fc3f3f8de1fbbfdf8d4e1ee2ce7aee1e5deb6e20a413f
instance : G 428 := .of 0x6ae35046354530d046254532206419c336f12ea2e62c7507f9be1332eefdfe2674d1f3604e643227c51f8c8a820cc19fbbce20a414f220c41f9ad4e208c11f9824c49af080463ce27046364630f0462632104644e636463ce1e2bc5f437ee8a8208410f8b1752edf25d500f9de19b2f2fc4e872e20840ef287d0df220a8b8a8c0d0a8b8a8b3408a21ec3df26dcdbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 430 := .of 0x72e35046243530f046354531e06419bb35f1f5be9f2cad0af9be1302eaf208c14f2694d5f040464ce396e8220440f8c8bc20d41af209412fb9bdcea9228c51f8924d49cf23104626463630d046262631d0464ce6462646363641e33c6f62cee8bce0408a172ae8f25bcfef9de199aeefcae20bc15f288d0ff1e0a8b8a8b0f0a8b8b8c3408a21fc3ff26ecddfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 431 := .of 0x72e3104613464310f04632606419bb35f1f7bedf2cbd0cf9be1302eafefe2684d3f463624b6e8221442f89b20e41cf20fc1ff98d4e89ac8224448f8924c49af22b04611b0464ce230464ce616263641e2bc5f61712e1f28cd1afd6e8c8b8a1732e9f25dd02f9de199aeefbae209c11f289510f260a8b0f0a8d8a8a8d3008a21fc3ff26ecddfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 432 := .of 0x988ae522b04613463646313046324064199b31f1f5be9f2cdd0ef9be12d2e6f208c14f26b4d9f36432536dee9220440f9c820ec1df8bceabce211c23f98222444f8924bc99f22f046364630f046163230461626463631e2bc5f32aee8b8c8a8b170ae4f25d502f9de1982eafcae20bc15f28ad13f240a8b130a8b8a8b8a8d2b0a8c21f43ef269cd3fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 435 := .of 0x72e0b0463290463533606419a332f1f63eafa2e62c8d08f9be1302eaf208c14f26acd8f46354ce624e632228c53f8d820ec1df8b8221c43fbcafce20f41ef924e49ef205046163290463630f0461611d0464ce6363646463ce651e2bc5f517ee8b8e4e8bce8b8a1722e7f25bcfef9de199aeefdce872e20b414f289510f360a8b8b290a8b0a08a21f43ef2684d0f205412f8de1fe3f6fb7e95e61e51e93e8e2edce8aae58e7be59e58dea6e1fa3fbf920ac14f
instance : G 436 := .of 0x72e2d046364613464313a06419a332f1f7bedf2ced10f9be12d2e6fefe269cd6f463624b6e8221442f8ab20ec1df210420f98d4e89abce8223c47f8924d49cf22b04631d0463ce230464ce616263641e23c4f63cee8c8b8a1712e5f25f506f9de1982eafbae209c11f28b514f3a0a8d8a8a8d8a8b2c08a220440f2704e0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 437 := .of 0x72e2d046364613464313a06419a332f1f7bedf2ced10f9be12d2e6fefe269cd6f463624b6e8221442f8ab20ec1df210420f98d4e89abce8223c47f8924d49cf22b04631d0463ce230464ce616263641e23c4f616f2ddf28ed1efd6e8c8b8a1712e5f25f506f9de1982eafbae209c11f28b514f3a0a8d8a8a8d8a8b2c08a220440f2704e0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 438 := .of 0x9214c29f8ae622f046164646313046354532006419732cf1f5be9f2d0d12f9be12a2e2f208c14f26dcdef46461432bee821f43ef8bce8c820ec1df9d4e89b22544af209c13f92554acf23504630f04616364631f0464ce64040631e23c4f32aee8b8d8a8a16eae0f25ed06f9de196ae6fcae20bc15f28cd17f200a8b8a8b130a8b8a8a8d2f0a8c21fc3ff26b4d6fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 440 := .of 0x6ae37046354530d0462545324064199330f12ea2e62cd50ff9be12d2e6fdfe26a4d7f3604e643229454f8c8a820cc19fbbce20ac15f222444f9ad4e208c11f9824ec9ff080463ce29046364630f0462632304644e636463ce1e1bc3f437ee8a8208410f8b1712e5f260508f9de1982eafc4e872e20840ef28bd15f240a8b8a8c0d0a8b8a8b3608a21fc3ff270ce1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 442 := .of 0x72e3504613464310d046326064190b1ff42e6a3ee3e2cc50df9be12d2e6f06e208c13f26fce1f3644e434e6eee9221442f8ca20cc19f20f41ef98d4e89a22544af8cce8924ec9ff26461470463612104644e62626363651e23c4f6396e8d4e8c4e8b16bad9f1f6beff26e523f9de1982eafd4e2be6be8d2e294d27f260a8b0d0a8d8a8a8d3408a220c41f26b4d6fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 443 := .of 0x72e3304613464310f046328064198b2ff1f7bedf2d1d14f9be12a2e2fefe26b4d9f463624b6e8222c45f89b20e41cf210420f98d4e89ac8225c4bf8924ec9ff22d04611b0464ce250464ce616263641e1bc3f616d2d9f290d22fd6e8c8b8a16f2e1f260d0af9de196ae6fbae209c11f28d518f280a8b0f0a8d8a8a8d3208a220c41f271ce3fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 444 := .of 0x988ae522d04613463646313046326064196b2bf1f5be9f2d3d16f9be1272def208c14f26e4dff36432536dee9221c43f9c820ec1df8bceabce212424f98223c47f8924e49ef231046364630f046163250461626463631e1bc3f32aee8b8c8a8b16cadcf26050af9de1952e2fcae20bc15f28ed1bf260a8b130a8b8a8b8a8d2d0a8c220440f26ccd9fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 447 := .of 0x6ae0704632f0463545154313206419832ef12ea2e62d0513f9be12a2e2fdfe26b4d9f3604e36ee8229c53f820a414f89abce20e41cf98bce822644cf9c9dce982504a2f040461632f04631504612304644e636463ce641e1bc3f616bad6f292d26fa6e8208410f8b16fae2f261d0cf9de196ae6fc4e872e20840ef28d518f320a8d8a8d8a8b2f0a8b0608a221442f2724e4fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 448 := .of 0x72e2f046364613464313c06419732cf1f7bedf2d4d18f9be1272defefe26ccdcf463624b6e8222c45f8ab20ec1df210c21f98d4e89abce822544af8924fca1f22d04631d0463ce250464ce616263641e13c2f63cee8c8b8a16d2ddf26250ef9de1952e2fbae209c11f28f51cf3c0a8d8a8a8d8a8b2e08a221442f2734e6fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 449 := .of 0x72e2f046364613464313c06419732cf1f7bedf2d4d18f9be1272defefe26ccdcf463624b6e8222c45f8ab20ec1df210c21f98d4e89abce822544af8924fca1f22d04631d0463ce250464ce616263641e13c2f616b2d5f292d26fd6e8c8b8a16d2ddf26250ef9de1952e2fbae209c11f28f51cf3c0a8d8a8a8d8a8b2e08a221442f2734e6fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 450 := .of 0x921542af8ae62310461646463130463545322064194326f1f5be9f2d6d1af9be1242daf208c14f270ce4f46461432bee8220c41f8bce8c820ec1df9d4e89b226c4df20a414f9257cb1f23704630f0461636463210464ce64040631e13c2f32aee8b8d8a8a16aad8f261d0ef9de193adefcae20bc15f290d1ff220a8b8a8b130a8b8a8a8d310a8c220c41f26e4dcfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 454 := .of 0x72e3504613464311104632606418db19f22e6c3ee3e2d2515f9be1272def06e208c13f272ce7f36464624e5229454f8bc20ec1df210420f98d4e89a22544af8cce89250ca3f26461490462622304644e63ce6263651e13c2f6296e8e4e8a8a8b1672d0f1f6beff27152bf9de1952e2fd4e2be4be8f2e299530f260a8b110a8d8a8a8d3408a221442f26e4dcfdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 455 := .of 0x72e0904633104624238064194326f1f6bebf2d751bf9be1242dafffe2704e3f4646261ce122ec5ff8a8208c11f8a8a8227c4ffcc4e20fc1ffcce892534a8f264616463330463090463ce290464ce6464636514d299f293527f32367ee9ece8c8a8a16a2d7f262d10f9de193adefc2e20ac13f291d21f380a8c8c310a8b0808a220c41f274ce9fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 456 := .of 0x988ae522f04613463646313046328064193b25f1f5be9f2d9d1ef9be1212d6f208c14f2714e5f36432536dee9223446f9c820ec1df8bceabce212c25f9822544af89250ca3f233046364630f046163270461626463631e0bc1f32aee8b8c8a8b168ad4f263512f9de1922dafcae20bc15f292d23f280a8b130a8b8a8b8a8d2f0a8c221442f26fcdffbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 459 := .of 0x6ae0704633104635451543134064195328f12ea2e62d651bf9be1242dafdfe26e4dff3604e36ee822b456f820a414f89abce20ec1df98bce8227c4ff9c9dce98252ca7f040461633104631504612504644e636463ce641e0bc1f6167acef296d2efa6e8208410f8b16badaf264d14f9de193adefc4e872e20840ef291520f340a8d8a8d8a8b310a8b0608a222444f2754eafe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 460 := .of 0x72e3f046243423406418b314f1ae6bbee3e2d5519f9be1242daf06e209c15f2754ecf3545361ce522a456f8da208c11f9a9b20ec1dfa822cc59f9cce892544aaf2646139046363090461612304616261646363651e0bc1f6296e8ece8b8a8b1652ccf1f5bedf272d2ff9de193adefd4e2be53e8fae29b534f340a8c8b8c3e08a221c43f26fcdffdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 461 := .of 0x72e33046352050461346338064193324f1f7bedf2dad20f9be1212d6fefe270ce4f26215ee8dce8224c49f820a414f8bce89adce210420fa8b8228450fd9251ca5f2310463646209046309046129046164646262641e03c0f6167acef296d2efe6e8c8c169ad6f265516f9de1922dafbae209c11f292d23f380a8b8a8d050a8c8b3208a222c45f2764ecfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 462 := .of 0x6ae6463545333046154530d046328064193324f1f6bebf2da51ff9be1212d6fffe2714e5f4646261ce2c6e8227c4ff8b820bc17f8bcec920fc1ff229452f9bce20ec1dfbce98246c8ff4646364633904630b046262250464ce646463646363651e0bc1f6296e8ece8c8a8a168ad4f264514f9de1922dafc2e20ac13f293524f280a8b0d0a8b8a8d330a8b8a8b8a223c47f2714e2fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 466 := .of 0x72e3704613464310f04632a06418ab13f2ae6bbee3e2d851df9be1212d6f06e208c13f275cedf36241ce6fee9223446f8ca20e41cf210c21f98d4e89a226c4df8cce892534a8f264614b0463612504644e64ce646363651e03c0f6396e8ece8c8b163ac9f1f6beff274533f9de1922dafd4e2be53e8eae29cd37f2a0a8b0f0a8d8a8a8d3608a222c45f2714e2fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f

end RookTable

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro n hn h a b c d e f
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (a (by decide)).elim | exact (b (by decide)).elim | exact (c (by decide)).elim
