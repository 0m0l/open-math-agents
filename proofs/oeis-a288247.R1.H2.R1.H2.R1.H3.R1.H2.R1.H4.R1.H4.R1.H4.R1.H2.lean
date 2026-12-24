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

instance : G 203 := .of 0x72e0504630b046134630c0641d3ba5f1f6bebf259473f9be1a2382fffe230c64f4646241ce420f420f8a8f4e9bce89b20a414fd4eb8cce8921ec3ff26462620f0463050463ce64ce646463651b636bf23f47ff32367ee9ece8c8a8a1be37ff223c68f9de1d2b86fc2e20ac13f23dc79f0c0a8b8a8d0b0a8b0408a20bc17f235c6bfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 204 := .of 0x6ae1304635234630a0641d43a6f1f6bebf259473f9be1a2382fffe230463f464625452ce620fc21f9f4e9cbacceb820d41af8c4e98220442f464610d046364626305046164ce646464ce6364651f5bebf518ee8dce8a8c8a8a1be37ff223c68f9de1d2b86fc2e20ac13f23dc79f0a0a8b8a8c8b1208a20d41af230c61fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 205 := .of 0x72e110462090463080641cc396f4ae693ecbe255c70f9be1a5386f1eefee23446af261f4be9f44e212c27f8a8a8b8fce8a8c4e820ac15fa9222c47f209046164646205046262ce646162631f53eaf653641c037ff23ec7ef44e67ee920bc17fac1bc37af1f7bf1f230c80f9de1d438afbce43e7be8cae244486f080a8b090a8c1008a20a414f234468fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 206 := .of 0x72e0b046134643105046252060641cdb99f42e6220ac13f6255c70f9be1a5386f0eef6e232c67f3504e5fee8209c13f9a9adeced98d4e89ac4e8e4e8921bc39f26464611504630704624e634e651f63ecf44e565c6e8208410f9b1bc37af06e231c82f9de1d438afbce81f6bebfc8d2e244486f060a8c8c050a8d8a8a8d0a08a20c418f234468fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 207 := .of 0x72e0504620b0463100641d2ba3f1f63eaf7ae6259475f9be1a2382f208c14f232467f4636260ce644ce20c41af8211c23f8dce8a8d8a8dced9223c49f205046263ce6464630f0464ce6364ce64644e651f5bebf417ee8a8fce8c8b8a1be37ff222c66f9de1d2b86fd89ae20b414f23d478f100a8b0b0a8c0408a20c418f22fc5ff920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 208 := .of 0x72e13046132530a0641cd398f52e673ecbe255c70f9be1a5386f1ee209414f233468f3534261f73eef6beea21642cf8b9a9ac4e89f4e8209412f8921ec3ff2070461050463636463090461644e6263641f63ecf3ce351bb375f243c88f96e8209412f9c8b8b1bc37af1f63eef230c80f9de1d438afbce43e9be8c2e244486f0a0a8b8c8d1208a20c418f22dc5bf20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 209 := .of 0x72e130461346431080641cd398f0ae6caebbe256470f9be1a2382f2ee20ac17f233468f3050461f63ecf5f6e8212424fd8bcea8c4e89adce820ac15f8921ec3ff20904610904626307046162644e64ce63ce1f63ecf517ee820a414f050a8b1bb378f1f4bebf231482f9de1d2b86fdde53e4ae8208c0ff245488f080a8d8a8a8d1208a20c418f22ec5df204c0df204c0ff70e7be75e50e73e20840df67becbe4cec2eb3e63e54ce697e07ee4e20ac14f
instance : G 210 := .of 0x988ae520f0463140641ca392f4ae673ed3e258473f9be1a2382f16e20a416f23646ef4635234634e620fc21fad820bc17f820a414f9da922444af2610904630b0461610504ce63631f53eaf44e1bee8d4e8a8c8b8a1b9b75f1f53ecf232c85f9de1d2b86fc4e3be9be8cae246c8bf140a8b0f0a8c20b416f234c69fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 211 := .of 0x72e11046263100641cdb98f253466f9be1a2382faee26e820f41ef8a22cc5bf36461f63ecf34534208412f8216c2df8b9a9c4e8a8209412fb9223c49f2070463ce646463620d0462ce644e646364651f5bebf415ee8b8a820a414f8a8b1c438af461f13e2f6d6e229472f9de1d2b86f20ac12f242c82f100a8b8c1008a20c418f22fc5ff920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 212 := .of 0x72e15046305046350403641c9b91f5ae66bed3e258473f9be1a2382f16e209c15f236c6ff46132334e620ec1ff9b8b8b9c8c4e820d41afaccec9221c45f264610d04636461070363ce6364040631f5bebf44e365c6e8d4e9c8d8a1b9b75f1f5bedf232c85f9de1d2b86fc4e3bea3e8bae246c8bfa070b050a8b1408a20c418f22f45ef203c0cf8de972e1fcbf4f208c10fdce8a2eebbe90e39e69eedee3ce4565eec20b415f
instance : G 213 := .of 0x72e1104624231050463060641cab93f62e62ce20b414f6258c74f9be1a2382f06e208412f235c6df36241ce58ee8211c23f9ece89abd4ea8a8208c11f9e4e8921e43ef26464610904630b0463050462ce62634e1f5bebf544ce1b9371f245c8cfcee8ece9c8b1b9374f1f73f0f233c87f9de1d2b86fbce81f63eafdce8b2e24748cf060a8b050a8d8c8c1008a20c418f235c6bfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 214 := .of 0x72e646462530b0462420e0641ca392f42e69bedbe257c72f9be1a2382f0ee208c13f23646ef46461634e27ee8218c31f8a8a820b416fcbd4ea8dcce921bc39f26264630d04630f0461ce6263611f5bebf4ce365cee8d4e9d8a8a1b9374f1f6beff233486f9de1d2b86fcce33e73e8d2e24748cf0e0a8c8c0b0a8b8c8a8a20cc19f231462fd6ecee821e93e84be208c10fa8c9e40e8de201406f8b1f7bf1f3ce636fce20b415f
instance : G 215 := .of 0x988ae510f046354530f04631c9390f4ae673ed3e25b477f9be19f37ef16e20a416f236c6ff4536264634e520ec1ff8ac20bc17f9bce820a414fdcec4e9821fc41f4646109046364630b04644e610304ce631f4be9f317ee8d4e8a8c8b8a1b7b71f1f53ecf234489f9de1d1382fc4e3be9be8cae248c8ff23a473f1c8b92f0f0a8b8a8b0f0a8d20bc17f23646cfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 216 := .of 0x72e1704630904635364641d039ef1f63eafa2e625cc78f9be19c37af208c14f234c6cf46354ce624e632212426f8b8b8208c11f8208c11fbdafceb922544cf205046161070463070462636264ce6363646463ce651f4be9f517ee8b8e4e8bce8b8a1ba377f225c6ef9de1cfb7efdce872e20b414f241480fa8a8b8b090a8b1608a20d41af233c67fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 217 := .of 0x9e4e8ae6211046354530f04631d0b9ff1f63eafbae625b475f9be19c37af208c14f23446bf3646263234e620f420f9d820a414f8bce820bc17fcddce9221c45f2610b046364630904616264ce6163624e651f43e8f6196e8d4e8b8c8a8b1ba377f225c6ef9de1cfb7eff4e85ae20b414f241480f23bc76f1c738ff0f0a8b8a8b110a8c20c418f237c6ffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 218 := .of 0x988ae520504620b0463120641d039ef1f5be9f25ec7af9be19c37af208c14f234c6cf4635263634e220a416f8e4e820d41af820b416f8abccea9228452f264620d04630d046164ce63640703651f4be9f6196e8d4e8b8c8b8a1ba377f225c6ef9de1cfb7efcae20bc15f241480f120a8b0b0a8c050a8c20e41cf238470f201c0af75e20840af72e6464ce22ea3eb5e9a2e6a9e9be1f83f4f205c06f6de200406f20a413f
instance : G 219 := .of 0x72e17046305046353060641d039ef1f63eafa2e625cc78f9be19c37af208c14f234c6cf46354ce624e632212426f8c4e8b8ece8208c11fbdafced922444af20504616107046305046363646164ce6363646463ce651f4be9f517ee8b8e4e8bce8b8a1ba377f225c6ef9de1cfb7efdce872e20b414f241480f060a8b8b050a8b1608a20d41af232464f205412f8de1fe3f6fb7e95e61e51e93e8e2edce8aae58e7be59e58dea6e1fa3fbf920ac14f
instance : G 220 := .of 0x72e0b046253050462420e0641c9b91f5ae673ecbe25bc78f9be19f37ef1ee208c13f236c6ff4636261f73eef2bee8218c31f8a8a8ececbd4ea8209412fd921ec3ff207046264630704630f0461ce62636463ce1f53eaf51b5b6af247c90f96e8209412f8c8b8a1b8b73f1f6beff233c88f9de1d1382fbce43e9be8bae247c8df0e0a8c8c050a8b8c0a08a20dc1bf230c61f20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 221 := .of 0x988ae520504620b0463120641cb393f25946ef9be19c37afbee20ac17f22f460f4635263634e220a416f8e4e820d41af820b416f8abccea9228452f264620d04630d046164ce63640703651f4be9f6196e8d4e8b8c8b8a1c0382f1f4bebf22b478f9de1cfb7ef20ac12f246c8af120a8b0b0a8c050a8c20e41cf239c73f209413f1f83f7f66e993e208409f7ae61ce19ecbe8ece94ae6a9e9be1f83f4f205c03f75e1f53f5f20a414f20bc16f
instance : G 222 := .of 0x72e1b0461346364646364641d0b9ff1f6bebf25f47bf9be19c37afffe233c6af4646254524e58ee8210c21f9d4e9bceb9c4e213426f8d8922544cf2611b04636464636464ce646464ce636464651f4be9f6196e8e4e8a8c8a8a1ba377f226c70f9de1cfb7efc2e20ac13f241c81fa8a8b8a8a8b8a8d1a08a20f41ef236c6ef207412f73ea8e64ce644e20840ef66be208c0ef64ce62696e1ee3de209c12f20a413f
instance : G 223 := .of 0x988ae52130463530f0463641cf39cf1f63eafbae625e479f9be199376f208c14f235c6ef35452622e45df1cfb9ef634e520fc21f820e41cfcb920d41af9de4e9222c47f2610d0463630f0463644e6163624e651f43e8f6196e8d4e8b8c8a8b1b8373f227472f9de1ce37aff4e85ae20b414f243484fa8b0f0a8b8b130a8c20d41af239472fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 224 := .of 0x72e150464ce24620e0641c838ef3ae693ed3e25e47bf9be19c37af16e209414f238472f46361334e6bee9214428f8a8bceb8dce9820d41af8cce89221c45f264610f04636464620b0464ce61634e63644e1f4be9f62c6e8d4e8d8b8a1b636ef1f63eef235c8df9de1cfb7efc4e3be7be8dae24a492f0e0a8c8a8bce1408a20dc1bf232464f203c0cf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666e1f7bf0f20ac14f20b415f
instance : G 225 := .of 0x72e17046364310e0641c8b8ff62e624e20ac13f625dc7af9be19c37af1ee208c13f237c71f16321f53eaf6cee9211c23f8a8dce89abced4ef4e820c418f89222c47f20b0461050463090463ce6464644e6164644e644e1f43e8f63567ee920b416f8b8d1b6b6ff1f6beff23548cf9de1cfb7efcce81f6bebfe4e8b2e249c91f0e0a8d8a8b1608a20d41af232c65f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 226 := .of 0x72e1504636323630e0641c5b89f0ae6c3ee3e26047df9be199376f06e20a416f23ac77f4636462434e6211424f9208c11f8bcbdceb820d41af8cce89223448f264610d0407030704616464ce636263ce63651f43e8f6196e8d4e8c8a8b8a1b2b67f1f53ecf238493f9de1ce37afd4e2be4be8208c0ff24dc99f0e0a070b1408a20dc1bf23546afdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 227 := .of 0x72e09046307046242160641cd398f1f6bebf265483f9be196372fffe237471f4646261ce1212426f8a820bc17f8a8a8208410fcc4ef4ecce89222c47f2646164630904630d0463ce646464ce646463651ac357f24748ff32367ee9ece8c8a8a1b636ff229c78f9de1ccb76fc2e20ac13f245c89f160a8c8c070a8b0808a20dc1bf23bc77fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 228 := .of 0x988ae52130464ce4352100641c738cf5ae673ecbe261c80f9be199376f1ee208c13f239474f46352336e8218c31f8a8b9ba9dce89210420f89222446f2110463646364620d0461ce62636364ce1f4be9f63208c13f8c8b8a1b536cf1f6beff236c90f9de1ce37afbce43e9be8bae24b494f100a8c8b8bce1208a20e41cfc8239472fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 229 := .of 0x988ae511304635453120641ce39af1f63eafbae626147df9be196372f208c14f236c70f364622e45df1cf39df53634e5210422f820d41afabcec20d41afe4ec4e98223c49f464610d046364630d0461644e6163624e651f3be7f6196e8d4e8b8c8a8b1b636ff228c76f9de1ccb76ff4e85ae20b414f245488f120a8b8a8b130a8d20dc1bf23ac75fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 230 := .of 0x72e1904636431646463060641c6b8bf42e634e20bc15f625fc7cf9be199376f1ee209c15f239c75f4646131f63ecf5bee8212c25f9b8c4e89bbcecce20a414f820ac15f8922444af209046109046307046262646461ce6464644e63ce651f43e8f6296e820a414f8d8a8a1b4b6bf1f5bedf236c90f9de1ce37afdce81f5be9fd4e8d2e24bc95f060a8b8a8a8d8a8b1808a20e41cf233c67f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 231 := .of 0x72e19046305046352080641c6b8bf42e644e20ac13f626047df9be199376f26e208c13f239c75f35121f53eaf596e821542af9c8a8b8dce9208c11f920c418fbce9225c4df20b04610704636464626364616464644e6362644e64ce651f3be7f537ee820b416f8d8b1b5b6df1f6beff23648ff9de1ce37afd4e81f6bebfc4e8d2e24ac93f080a8c8b050a8b1808a20e41cf234468f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 232 := .of 0x72e646462530f046242100641c5b89f42e69bedbe260c7ef9be199376f0ee208c13f23ac77f46461634e27ee821a434f8a8a820e41cfcbdcea8ddce921ec3ff2626463110463110461ce62636164ce1f43e8f62cee8d4e8d8a8a1b3b69f1f6beff237c92f9de1ce37afcce33e73e8d2e24cc97f100a8c8c0f0a8b8c8a8a20ec1df235c6bfd6ecee821e93e84be208c10fa8c9e40e8de201406f8b1f7bf1f3ce636fce20b415f
instance : G 233 := .of 0x988ae521304631504631c3b85f32e67bed3e264483f9be196372f16e20b418f23cc7bf4646162634e120fc21f8d820ec1df820a414f8cce8ad9229c55f44e64610904630f0461626164636263631f33e6f317ee8d4e8c8d8a8a1b1b65f1f43eaf238c95f9de1ccb76fc4e3be93e8e2e24ec9bf23f47df1c3b88f150a8b130a8c20d41af23ac75fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 234 := .of 0x988ae521504624262070463060641c5388f5ae673ecbe264c84f9be196372f1ee208c13f23b478f46362136e8212424f8f4e8a8b8abae4e211c23f89223c49f2150463646462050463050461ce62636364ce1f43e8f63208c13f8c8b8a1b3368f1f6beff238494f9de1ccb76fbce43e9be8bae24d498f060a8b070a050c1408a20ec1dfc823ac75fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 235 := .of 0x988ae52150463530f046364641cc396f1f63eafbae6264481f9be19336ef208c14f238c74f354526231463f1ccb98f634e5211424f820e41cfcb920ec1df9dece922544cf2610f0463630f046364644e6163624e651f33e6f6196e8d4e8b8c8a8b1b436bf22a47af9de1cb372ff4e85ae20b414f24748cfa8a8b0f0a8b8b150a8c20e41cf23c478fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 236 := .of 0x72e1504626463120641c7b8cf25f476f9be196372faee0ee8210c21f8a232c67f36461f6bedf54542f6e8219432f8c8a8208c11f9a9fceb922ac57f2050463ce09046263110462ce644e6463636464651f3be7f519ee8a8a8209c13f8a8b1bc37af461efbdff6eee22f482f9de1ccb76f20ac12f24ac92f120a8b8a8c1408a20f41ef23646cfbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 237 := .of 0x3646107046364611d8baff9fce98b8a8a8f4ed4ec4e89ae530b0462621361160641c5388f0ae6bbedbe263c82f9be196372f0ee20a416f23b478f040463524e621fc41f98229454f160464ce6164ce6263651f4be9f4ce1c6e8e4e8b0408a1b1364f1f53ecf239496f9de1ccb76fcce33e53e8208c0ff24f49cf160a8d8b8c8c0a08a209c13fbdce23b476fcee45edbe4fe46e9a3e208c0df8ae11ea5eaee52ce21e20b40ef6de1f73f4fd0eaaec8e1fb3faf200c09f20bc16f
instance : G 238 := .of 0x72e170464ce2462100641c3b85f2ae63ce20d418f6264481f9be19336ef1ee20ac17f23cc7bf354536261f73eef5c6e821ac35fba9bce98e4e98f4e820c418f8922444af20b04610704636464620d04644e64ce64624e1f3be7f44e17ee8209412f8c8b8a8b1b0362f1f4bebf239c98f9de1cb372ff4e81f43e6fcce8eae25049ef100a8c8a8bce1608a20e41cf23746efe6e9ee841e9bea33efbea8cae51e8de1fabf9f44e64dae4debde20a413f
instance : G 239 := .of 0x72e09046309046242180641ca392f1f6bebf26b48bf9be19036afffe23a477f4646261ce1213c29f8a820bc17f8a8a8209c13fcc4efcecce8922544cf2646164630b04630d0463ce050464ce646463651a734df24b497f32367ee9ece8c8a8a1b2367f22cc80f9de1c9b6efc2e20ac13f249c91f180a8c8c090a8b0808a20ec1df23ec7dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 240 := .of 0x988ae52646463110463180641ca392f1f6bebf26b48bf9be19036afffe23a477f4646264634e2210c23f8d820d41af820fc1ff8c4ed922ec5ff264631104630d0461616464ce646464ce6363651f23e4f6196e8d4e8a8c8a8a1b2367f22cc80f9de1c9b6efc2e20ac13f249c91f180a8b110a8b8a8a8c20fc1ff238470fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 241 := .of 0x6ae190462523463120641cab93f12ea2e626a48bf9be19036afdfe238c74f351f73eef3212c27f8a8f4e8bce9a9aece20bc17f8d8f4e9822644ef060461610d0463646463050463ce0504644e6364644e1f23e4f63567ee924fc9ef1ba375f8b1b2b68f22ec84f9de1c9b6efc4e872e20840ef24a492f120a8b8a8c8c1808a20ec1df23f47efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 242 := .of 0x72e63531304644e1464630e0641c4386f5ae66bed3e267487f9be19336ef16e209c15f23c47af46162434e6219434f9d4e89b8e4ea820dc1bf8a8b8bece921f440f363544e0d04620704630d0463ce63640503644e1f43e8f62c6e8d4e8c8d8a1b0362f1f5bedf23a499f9de1cb372fc4e3bea3e8bae25049ef0e0a8b8a8a8c4e130a8b20ec1dfba236c6df203c0cf8de972e1fcbf4f208c10fdce8a2eebbe90e39e69eedee3ce4565eec20b415f
instance : G 243 := .of 0x72e0704630f0463160641c5387f19e626b48df9be19036afc6e20b418f23546cf04046261ce641213c29f820ec1df820bc17f8a8b8e4ebce922cc5bf2646462644e0b04630f04616464ce64644e6363ce641f2be5f54ce8ee8a8ece8c0408a1b8372f1f43eaf230c87f9de1c9b6efd820840df24ec9af160a8b0f0a8b0608a20ec1df238c71f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 244 := .of 0x72e05046313046134630c0641c638af59ed3e26147ff9be199376f16e56209414f23a476f4646241f63ecf5c6e821742ef9bce89b20ec1dfd4ec8dce89226c4ff2646463611504630b04634e646364ce64644e651f3be7f61afb5ef24e49df65a6e820a414f9c8a8a1b3368f1f63eef89237491f9de1ce37afc4e3bec1e24d498f0c0a8b8a8d130a8b0408a20fc1ff23bc7afbde6be8de4aecae614e20ac13f208c11f852e58e46deabe5eec6e364666e46bce20cc18f
instance : G 245 := .of 0x72e170463531a0641c8b8ff1f6bebf26e48ff9be18d366fffe23bc7af4646261ce121542cf8a820bc17f8b820a414f8cceccce208410f9226c4ff264616461090463630b0463ce070464ce646463651a4347f24d49bf32367ee9ece8c8a8a1b0363f22e484f9de1c836afc2e20ac13f24bc95f1a0a8b8b1608a20ec1df240480fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 246 := .of 0x72e110461346434ce160641c4386f0ae6d2ebbe268488f9be19036af2ee20a416f23c47af04046351f73eef621442af920ec1dfc8f4e98d4e89ac4e820ac15f89223c49f20904610b04630f046164634e0502634e1f3be7f518ee8209412f8b0408a1af360f1f53ecf23a49af9de1c9b6efdde53e42e8208c0ff2514a0f160a8bce8a8a8d0e08a20f41efa823ec7dfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 247 := .of 0x988ae520904630904630f04630c0641c838ef12ea2e626d48ff9be18d366fdfe23b479f361f73eef4ce21442af8a8b820d41af8209c13f8c4e8ccea922f460f2646164630904630d0462644e0704644e6364644e1f13e2f63567ee9251ca2f1b8371f8b1b0b64f230488f9de1c836afc4e872e20840ef24c496f0c0a8b0f0a8b090a8b090a8c20ec1df23f47efe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 248 := .of 0x2070463610b046364641d8baff8dcebce8209c13f8acce98b9208c11fbce8ae09046353420904636434ce100641c3384f42e634e20bc15f6268c88f9be19036af1ee209c15f23d47cf4646151f63ecf5bee821b436f98228c53f100461ce6464644e63ce651f3be7f6296e820a414f8d8a8a1aeb5ff1f5bedf23b49cf9de1c9b6efdce81f5be9fd4e8d2e251ca1f100a8bce8a8b090a8c8b8b0608a208410fa208c11f237c6ff205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 249 := .of 0x72e1b04636431100641c037ef2ae644e20cc17f6269c8af9be19036af1f7bf1f20a416f240482f040461324e68ee9214c29f8f4e89cbcedce210420f8e4e89227c51f26464611104630b0461050464ce63ce624e64651f2be5f4ce1c6e8e4e8d0408a1ac35af1f53ecf23d4a0f9de1c9b6efcce81f4be7fc4e8eae2544a6f100a8d8a8b1a08a20f41ef238470f205412f8de1fe3f6fb7e95e61e51e93e8e2edce8aae58e7be59e58dea6e1fa3fbf920ac14f
instance : G 250 := .of 0x2090463630b046364641d93b0f8dcebce820b416f8bd4e20a414fc4e8ae0b0463530b04636434ce050463080641c2b83f5ae673ecbe26ac8cf9be19036af1ee208c13f23dc7df4636251f73eef4bee8214428f8ece98228452f060463070461ce62636463ce1f33e6f51abb56f251ca4f96e8209412f8c8b8a1aeb5ff1f6beff23b49cf9de1c9b6efbce43e9be8bae251ca1f080a8b050a8bce8a8b0b0a8b8b0808afcea209412f237c6ff20340bf8de972e205c05fd4e8a2eebbe90e39e69eedee3ce45666ec20ac14f
instance : G 251 := .of 0x72e0904630f046242160641c738cf1f6bebf271493f9be18a362fffe23d47df4646261ce121542cf8a8208c11f8a8a820e41cfcc4ef4ecce89228c53f264616463110463090463ce070464ce646463651a2343f24f49ff32367ee9ece8c8a8a1ae35ff22fc88f9de1c6b66fc2e20ac13f24dc99f160a8c8c0f0a8b0808a20fc1ff241c83fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 252 := .of 0x988ae521104636434ce130463060641c6b8bf1f5be9f273c96f9be18735ef208c14f23e47ff040464ce296e820e41cf8c820ec1df89c8208c11fbce820ec1df89227c51f20f0463646311046163050464ce646264631f1be3f32aee8bce0408a1acb5cf23048af9de1c5362fcae20bc15f24ec9bf060a8b130a8bce8a8b110a8c210420f23cc79fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 253 := .of 0x6ae1b0462523463140641c7b8df12ea2e6270493f9be18a362fdfe23bc7af351f73eef321442af8a8f4e8bce9a9af4e20d41af8d8f4e98228c53f060461610f0463646463050463ce0704644e6364644e1f13e2f63567ee9253ca6f1b636df8b1aeb60f231c8cf9de1c6b66fc4e872e20840ef24e49af140a8b8a8c8c1a08a20fc1ff242484fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 254 := .of 0x2070463610b046364641d73acf8e4ebce8209c13f8acce98b9208c11fbce8ae09046353420904636434ce120641c1b81f42e634e20bc15f626bc8cf9be18d366f1ee209c15f23ec7ff4646151f63ecf5bee821cc39f9822a456f120461ce6464644e63ce1f33e6f536596e820a414f9d8a8a1ac35af1f5bedf23cca0f9de1c836afdce81f5be9fd4e8d2e2544a6f120a8bce8a8b090a8c8b8b0608a208410fa208c11f239472f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 255 := .of 0x988ae5219046134630d0463060641c6b8bf1f6bebf274497f9be18735efffe23dc7ef464626237c70f1c6b8cf420e41ef8c820a414fdbcefce98214c29f8922a456f21d046309046163050464ce646464ce631f13e2f42c6e8a8c8a8a1acb5cf23148cf9de1c5362fc2e20ac13f24f49cf060a8b0d0a8b8a8d190a8c210c21f242484fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 256 := .of 0x988ae5219046134630d0463060641c6b8bf1f6bebf274497f9be18735efffe23dc7ef464626237c70f1c6b8cf420e41ef8c820a414fdbcefce98214c29f8922a456f21d046309046163050464ce646464ce631f13e2f42c6e8a8c8a8a1acb5cf23148cf9de1c5362fc2e20ac13f24f49cf060a8b0d0a8b8a8d190a8c210c21f23bc77fb6e203c0dfa6e7be50e206405fc8cae32e7ae89be5201406f55e666e562ce6208410f20bc16f
instance : G 257 := .of 0x72e190463531c0641c5b89f1f6bebf274497f9be18735efffe23ec80f4646261ce1216c2ff8a820bc17f8b820bc17f8cceccce208c11f9229454f2646164610b0463630b0463ce090464ce6464636519f33df2514a3f32367ee9ece8c8a8a1ac35bf23148cf9de1c5362fc2e20ac13f24fc9df1c0a8b8b1808a20fc1ff243486fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 258 := .of 0x988ae521b04630d04630a0641c5b89f1f6bebf274497f9be18735efffe23ec80f4646264634e2212426f8c4e820cc19f8211c23f8cced9233468f264611304630d04636461646464ce646464ce6363651f0be1f6196e8d4e8a8c8a8a1ac35bf23148cf9de1c5362fc2e20ac13f24fc9df0a0a8b0d0a8b1b0a8c211422f23cc79fbfe95ea5e62ea1ef5e5de84ae22ed9ea3e5d1e65e64ee200c05f209411f
instance : G 259 := .of 0x988ae520904630b04630f04630e0641c5388f12ea2e6273497f9be18735efdfe23e47ff361f73eef4ce215c2df8a8b820d41af820b416f8c4e8ccea9232466f2646164630b04630d0462644e0904644e6364644e1f03e0f63567ee9255caaf1b4369f8b1acb5cf233490f9de1c5362fc4e872e20840ef25049ef0e0a8b0f0a8b0b0a8b090a8c20fc1ff242484fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 260 := .of 0x264621debbbf98c8a8a2e346264610d0462523463160641c037ef5ae66bed3e270493f9be18a362f16e209c15f240482f46162534e620f420f9210420fbbcefcea8a820cc19f98227450f10046364646311046163ce63640503644e1f2be5f62c6e8d4e8c8d8a1aa356f1f5bedf23eca5f9de1c6b66fc4e3bea3e8bae2564aaf160a8b8a8c8c0d0a8d8a8c20fc1ffab23a474f203c0cf8de972e1fcbf4f208c10fdce8a2eebbe90e39e69eedee3ce4565eec20b415f
instance : G 261 := .of 0x30f04631dbbb5f98ad4e20cc19f9c88ae54530d046242646463150463060641c5388f1f6bebf27749bf9be18435afffe23f481f4646264320e41ef8c8210420f8c4ec922e45ef2646311046163050464ce646464ce631f13e2f42c6e8a8c8a8a1aab58f232c90f9de1c3b5efc2e20ac13f2514a0f060a8b150a8b8a8a8c8c0d0a8b20bc17fadce243c87feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 262 := .of 0x988ae511904631a0641bb374f4ae673ee3e272495f9be18735ef06e20b418f24548cf461523462ce5212c27f8dad820bc17f8211c23f9c4ea8231c65f464611304630b0405016464ce646264626364651f13e2f518ee8dce8a8c8d8a1a6b4ff1f43eaf2414abf9de1c5362fd4e2be9be8cae259cb1f1a0a8b190a8d210c21f23d47afdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 263 := .of 0x72e09046311046242180641c4386f1f6bebf27749bf9be18435afffe240483f4646261ce1216c2ff8a8208c11f8a8a820fc1ffcc4efcecce8922b458f264616463130463090463ce090464ce6464636519d339f2534a7f32367ee9ece8c8a8a1aa357f232c90f9de1c3b5efc2e20ac13f251ca1f180a8c8c110a8b0808a210c21f244c89fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f

end RookTable

set_option maxHeartbeats 3600000 in
theorem OMA.solution : OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro n hn h hex
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out
