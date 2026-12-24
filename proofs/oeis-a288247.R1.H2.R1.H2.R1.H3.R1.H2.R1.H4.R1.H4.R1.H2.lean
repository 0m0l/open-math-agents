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

instance : G 378 := .of 0x72e270461346153300641a834ef1f7bedf2b0ce8f9be14b30efefe25bcbaf463523b6e8219c33f8a820ec1df9ba920dc1bfbcea9821f43ef89241484f22f04630f0463ce190464ce616263641e73cef6465d6e8c9b8a184b0cf2504def9de1a7312fbae209c11f277cedf300a8b8d8a8d2608a21b436f25e4bcfc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 380 := .of 0x6ae2d046354530d046254531a0641a834ef12ea2e62af4e7f9be14b30efdfe25b4b9f3604e643221c45f8c8a820cc19fbbce208410f21ac35f9ad4e208c11f98242486f080463ce1f046364630f0462631904644e636463ce1e6bcdf437ee8a8208410f8b18530df2514e0f9de1a7312fc4e872e20840ef277cedf1a0a8b8a8c0d0a8b8a8b2c08a21ac35f261cc3fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 381 := .of 0x72e2304636461346431320641a7b4df1f7bedf2b3cecf9be14830afefe25c4bbf463624b6e8219c33f8db20ec1df20e41cf98d4e89abce821c438f89241c85f22104631d046161190464ce6162631e6bcdf4227ccfaf188311f8c8b8a182b08f251ce2f9de1a5b0efbae209c11f279cf1f320a8d8a8a8d8a8b2208a21b436f262cc5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 382 := .of 0x72e290462526431300641a6b4bf1f7bedf2b3cecf9be14830afefe25d4bdf26215ee8dce821a434f8a820d41af89abce20dc1bfa8a8220c41fa9242486f2290463150463ce1b046164646262641e6bcdf64dee8c8c183b0af251ce2f9de1a5b0efbae209c11f278ceff300a8d8a8c8c2808a21c438f262cc5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 383 := .of 0x72e090463250462422c0641a634af1f6bebf2b34ebf9be14830afffe25e4bff4646261ce1225c4df8a8208c11f8a8a821ec3dfcc4e20cc19fcce8924448af264616463270463090463ce1d0464ce6464636516b2d5f27b4f7f32367ee9ece8c8a8a182307f250ce0f9de1a5b0efc2e20ac13f279cf1f2c0a8c8c250a8b0808a21ac35f262cc5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 384 := .of 0x988ae52230461346364631304631c0641a5b49f1f5be9f2b5ceef9be145306f208c14f25f4c1f36432536dee921a434f9c820ec1df8bceabce20fc1ff9821c438f89241c85f227046364630f0461631b0461626463631e6bcdf32aee8b8c8a8b180b04f2514e2f9de1a430afcae20bc15f27acf3f1c0a8b130a8b8a8b8a8d230a8c21b436f25dcbbfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 387 := .of 0x72e6264632b0461346431280641a734cf12ea2e62b24ebf9be14830afdfe25c4bbf3604e36ee8222444f820a414f89ad4e20bc17f98220c41f8cabce8a8924448af3646463613d04611904644e636463ce641e6bcdf617fafef27ecfefa6e8208410f8b183b0af252ce4f9de1a5b0efc4e872e20840ef2794f0f280a8d8a8a8d2b0a8b8a8c21c438f262cc5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 388 := .of 0x72e290461346153320641a5348f1f7bedf2b6cf0f9be145306fefe25ecc0f463523b6e821b436f8a820ec1df9ba920e41cfbcea98220c41f89243c89f23104630f0463ce1b0464ce616263641e63ccf6465d6e8c9b8a180b04f2534e6f9de1a430afbae209c11f27bcf5f320a8b8d8a8d2808a21c438f25dcbbf205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 389 := .of 0x72e290461346153320641a5348f1f7bedf2b6cf0f9be145306fefe25ecc0f463523b6e821b436f8a820ec1df9ba920e41cfbcea98220c41f89243c89f23104630f0463ce1b0464ce616263641e63ccf6465d6e8c9b8a180b04f2534e6f9de1a430afbae209c11f27bcf5f320a8b8d8a8d2808a21c438f25e4bcf920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 390 := .of 0x72e290461346153320641a5348f1f7bedf2b6cf0f9be145306fefe25ecc0f463523b6e821b436f8a820ec1df9ba920e41cfbcea98220c41f89243c89f23104630f0463ce1b0464ce616263641e63ccf6465d6e8c9b8a180b04f2534e6f9de1a430afbae209c11f27bcf5f320a8b8d8a8d2808a21c438f2614c2fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 392 := .of 0x6ae2f046354530d046254531c0641a5348f12ea2e62b54eff9be145306fdfe25e4bff3604e643223448f8c8a820cc19fbbce208c11f21c438f9ad4e208c11f98244c8bf080463ce21046364630f0462631b04644e636463ce1e5bcbf437ee8a8208410f8b181305f2544e8f9de1a430afc4e872e20840ef27bcf5f1c0a8b8a8c0d0a8b8a8b2e08a21bc37f264cc9fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 393 := .of 0x72e3504636431260641a5b49f1f53e8fb2e62b24e9f9be145306f209c16f25fcc2f3643164614e58ee8220c41fbd820a414f89abce20b416f223c47f8e4e89247490f26464612b04630f04616113046162636264644e64651e6bcdf6196e8f4e8a8d8a8b180303f2504e0f9de1a430aff4e862e20c416f27acf3f260a8d8a8b3408a21c438f25e4bcf920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 394 := .of 0x72e2b0462526431320641a3b45f1f7bedf2b9cf4f9be142302fefe2604c3f26215ee8dce821bc37f8a820d41af89abce20e41cfa8a8222444fa9244c8bf22b0463150463ce1d046164646262641e5bcbf64dee8c8c17fb02f254ceaf9de1a2b06fbae209c11f27ccf7f320a8d8a8c8c2a08a21d43af265ccbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 395 := .of 0x72e090463270462422e0641a3344f1f6bebf2b94f3f9be142302fffe2614c5f4646261ce1227450f8a8208c11f8a8a8220440fcc4e20d41afcce89246c8ff264616463290463090463ce1f0464ce646463651662cbf27f4fff32367ee9ece8c8a8a17e2fff253ce8f9de1a2b06fc2e20ac13f27dcf9f2e0a8c8c270a8b0808a21bc37f265ccbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 396 := .of 0x988ae52250461346364631304631e0641a2b43f1f5be9f2bbcf6f9be13f2fef208c14f2624c7f36432536dee921bc37f9c820ec1df8bceabce210420f9821dc3bf8924448af229046364630f0461631d0461626463631e5bcbf32aee8b8c8a8b17cafcf2544eaf9de1a1302fcae20bc15f27ecfbf1e0a8b130a8b8a8b8a8d250a8c21c438f260cc1fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 399 := .of 0x72e6264632d04613464312a0641a4346f12ea2e62b84f3f9be142302fdfe25f4c1f3604e36ee8223c47f820a414f89ad4e20c418f98222444f8cabce8a89246c8ff3646463613f04611b04644e636463ce641e5bcbf617baf6f282d06fa6e8208410f8b17fb02f255cecf9de1a2b06fc4e872e20840ef27d4f8f2a0a8d8a8a8d2d0a8b8a8c21d43af265ccbfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 400 := .of 0x72e35046134630904631e064199b31f12e6c3ee3e2b74f1f9be142302f06e209c15f266ccff36432524e6221444f9a9c8209c13f8bcea920cc19f22544af8cce89247c91f2646133046309046363ce1704616264626263651e5bcbf6296e8e4e8c8a8b1792f4f1f5bedf263d07f9de1a2b06fd4e2be4be820840ef28750cf1e0a8b090a8b8a8d3408a21cc39f260cc1fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 401 := .of 0x72e2904635205046134632e0641a2342f1f7bedf2bccf8f9be13f2fefefe261cc6f26215ee8dce821d43af820a414f8bce89adce20dc1bfa8b8220c41fd924548cf227046364620904630904611f046164646262641e53caf617baf6f282d06fe6e8c8c17dafef2564eef9de1a1302fbae209c11f27ecfbf2e0a8b8a8d050a8c8b2808a21dc3bf2674cefe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 402 := .of 0x9213426f8ae6229046164646313046354531a0641a033ef1f5be9f2becfaf9be13c2faf208c14f264cccf46461432bee821ac35f8bce8c820ec1df9d4e89b220c41f208410f924dc9df22f04630f0461636463190464ce64040631e53caf32aee8b8d8a8a17aaf8f255ceef9de19fafefcae20bc15f280cfff1a0a8b8a8b130a8b8a8a8d290a8c21cc39f2624c4fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 404 := .of 0x6ae31046354530d046254531e0641a2342f12ea2e62bb4f7f9be13f2fefdfe2614c5f3604e643224c4bf8c8a820cc19fbbce209412f21dc3bf9ad4e208c11f98247490f080463ce23046364630f0462631d04644e636463ce1e4bc9f437ee8a8208410f8b17d2fdf2574f0f9de1a1302fc4e872e20840ef27fcfdf1e0a8b8a8c0d0a8b8a8b3008a21cc39f267ccffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 405 := .of 0x988ae5131046354530f046354531a0641a1b41f1f6bebf2bf4fbf9be13c2fafffe262cc8f4646254521d43cf8bce9cb20bc17f208410fc9bdce226c4df98248c93f30046262630b0461636463190464ce646464ce631e4bc9f42c6e8a8c8a8a17aaf8f256cf0f9de19fafefc2e20ac13f281500f1a0a8b8a8b0f0a8b8a8b310a8d21cc39f267ccffeee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 406 := .of 0x72e2d0462526431340641a0b3ff1f7bedf2bfcfcf9be13c2fafefe2634c9f26215ee8dce821d43af8a820d41af89abce20ec1dfa8a8223c47fa9247490f22d0463150463ce1f046164646262641e4bc9f64dee8c8c17bafaf257cf2f9de19fafefbae209c11f280cfff340a8d8a8c8c2c08a21e43cf268cd1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 407 := .of 0x72e09046329046242300641a033ef1f6bebf2bf4fbf9be13c2fafffe2644cbf4646261ce1228c53f8a8208c11f8a8a8221c43fcc4e20dc1bfcce89249494f2646164632b0463090463ce210464ce646463651612c1f283507f32367ee9ece8c8a8a17a2f7f256cf0f9de19fafefc2e20ac13f281d01f300a8c8c290a8b0808a21cc39f268cd1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 408 := .of 0x988ae52270461346364631304632006419fb3df1f5be9f2c1cfef9be1392f6f208c14f2654cdf36432536dee921d43af9c820ec1df8bceabce210c21f9821f43ef89246c8ff22b046364630f0461631f0461626463631e4bc9f32aee8b8c8a8b178af4f2574f2f9de19e2fafcae20bc15f282d03f200a8b130a8b8a8b8a8d270a8c21d43af263cc7fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 411 := .of 0x72e6264632f04613464312c0641a1340f12ea2e62be4fbf9be13c2fafdfe2624c7f3604e36ee822544af820a414f89ad4e20cc19f98223c47f8cabce8a89249494f3646463614104611d04644e636463ce641e4bc9f6177aeef286d0efa6e8208410f8b17bafaf258cf4f9de19fafefc4e872e20840ef281500f2c0a8d8a8a8d2f0a8b8a8c21e43cf268cd1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 412 := .of 0x72e37046134630f04631a064196b2bf12e6c3ee3e2bd4f9f9be13c2faf06e209c15f269cd5f36432524e6222446f9c9d8208c11f8bcea920d41af226c4df8cce8924a496f2646135046307046161631904616264626263651e4bc9f6296e8e4e8c8a8b1752ecf1f5bedf266d0ff9de19fafefd4e2be4be820840ef28b514f1a0a8b0f0a8b8a8d3608a21dc3bf263cc7fdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 413 := .of 0x72e2b04635205046134633006419f33cf1f7bedf2c2d00f9be1392f6fefe264cccf26215ee8dce821ec3df820a414f8bce89adce20e41cfa8b8222444fd9247c91f2290463646209046309046121046164646262641e43c8f6177aeef286d0efe6e8c8c179af6f2594f6f9de19e2fafbae209c11f282d03f300a8b8a8d050a8c8b2a08a21ec3df26a4d4fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 414 := .of 0x9213c27f8ae622b046164646313046354531c06419d338f1f5be9f2c4d02f9be1362f2f208c14f267cd2f46461432bee821c438f8bce8c820ec1df9d4e89b222444f208c11f92504a2f23104630f04616364631b0464ce64040631e43c8f32aee8b8d8a8a176af0f258cf6f9de19caf6fcae20bc15f284d07f1c0a8b8a8b130a8b8a8a8d2b0a8c21dc3bf2654cafbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 416 := .of 0x6ae33046354530d046254532006419f33cf12ea2e62c14fff9be1392f6fdfe2644cbf3604e64322644ef8c8a820cc19fbbce209c13f21f43ef9ad4e208c11f98249c95f080463ce25046364630f0462631f04644e636463ce1e3bc7f437ee8a8208410f8b1792f5f25a4f8f9de19e2fafc4e872e20840ef283d05f200a8b8a8c0d0a8b8a8b3208a21dc3bf26acd5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 417 := .of 0x6ae070463545329046134612e06419f33cf12ea2e62c14fff9be1392f6fdfe2644cbf361f6bedf27ee822744ef8a8208c11f89abce20dc1bf98221c43f8bce20c418f208410f9823ec7ff08046364633b0463ce1f04644e6364644e1e43c8f61772edf28750ff368ee9209c13f8b1792f5f25a4f8f9de19e2fafc4e872e20840ef283d05f2e0a8d8a8d290a8b8a8b0608a21e43cf26acd5fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 418 := .of 0x72e390463090461346320064195328f12e6c3ee3e2c04fdf9be1392f6f06e209c15f26b4d8f3643251ce6224c4bf9a9b8c89a209c13f20a414f228450f8cce8924ec9ff264613104630d0462644e1b04616264626264651e43c8f528ee8ece8c8a8b1732e8f1f5bedf268513f9de19e2fafd4e2be4be820840ef28d518f200a8b8a8d090a8b3808a21e43cf2654cafdeeade45e9eae1fbbfcf93e204403f35e2ae204c01fc1e93e65e1fb3faf75e1fc3fcffce209411f
instance : G 419 := .of 0x72e0904632b0462423206419d338f1f6bebf2c5503f9be1362f2fffe2674d1f4646261ce122a456f8a8208c11f8a8a8223446fcc4e20e41cfcce8924bc99f2646164632d0463090463ce230464ce6464636515c2b7f28750ff32367ee9ece8c8a8a1762eff259cf8f9de19caf6fc2e20ac13f285d09f320a8c8c2b0a8b0808a21dc3bf26bcd7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 420 := .of 0x988ae52290461346364631304632206419cb37f1f5be9f2c7d06f9be1332eef208c14f2684d3f36432536dee921ec3df9c820ec1df8bceabce211422f98220c41f89249494f22d046364630f046163210461626463631e3bc7f32aee8b8c8a8b174aecf25a4faf9de19b2f2fcae20bc15f286d0bf220a8b130a8b8a8b8a8d290a8c21e43cf266ccdfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f

end RookTable

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro n hn h a b c d e f
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (a (by decide)).elim | exact (c (by decide)).elim
