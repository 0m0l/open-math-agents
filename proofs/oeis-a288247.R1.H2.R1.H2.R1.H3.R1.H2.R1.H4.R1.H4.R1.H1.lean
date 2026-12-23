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

instance : G 322 := .of 0x72e1f0462526431260641b5b69f1f7bedf295cc4f9be166332fefe24e49ff26215ee8dce8212c25f8a820d41af89abce20b416fa8a8219432fa9235c6df21f0463150463ce11046164646262641ebbd7f64dee8c8c197b32f242cbaf9de1b4b36fbae209c11f264cc7f260a8d8a8c8c1e08a21742ef253ca7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 323 := .of 0x72e1f04613464310f0463140641b6b6bf1f7bedf295cc4f9be166332fefe24d49df463624b6e8213c27f89b20e41cf20b416f98d4e89ac8216c2df89235c6df21904611b0464ce110464ce616263641ebbd7f6195329f268cd2fd6e8c8b8a197331f242cbaf9de1b4b36fbae209c11f2654c8f140a8b0f0a8d8a8a8d1e08a216c2df253ca7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 324 := .of 0x988ae5219046134636463130463120641b4b67f1f5be9f297cc6f9be16332ef208c14f2504a3f36432536dee9212c25f9c820ec1df8bceabce20d41af98214c29f8923546cf21d046364630f046163110461626463631ebbd7f32aee8b8c8a8b194b2cf2424baf9de1b3332fcae20bc15f266ccbf120a8b130a8b8a8b8a8d190a8c21642cf24ec9dfbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 327 := .of 0x72e6264632104613464311e0641b636af12ea2e62944c3f9be166332fdfe24d49df3604e36ee821ac35f820a414f89ad4e209412f98219432f8cabce8a89237c71f3646463613304610f04644e636463ce641ebbd7f6193b26f26acd6fa6e8208410f8b197b32f243cbcf9de1b4b36fc4e872e20840ef2654c8f1e0a8d8a8a8d210a8b8a8c21742ef253ca7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 328 := .of 0x72e1b04636461346431280641b5368f1f7bedf298cc8f9be16332efefe24eca0f463624b6e8213c27f8ab20ec1df20bc17f98d4e89abce821642cf89236c6ff21904631d0463ce110464ce616263641eb3d6f63cee8c8b8a19532df2444bef9de1b3332fbae209c11f2674ccf280a8d8a8a8d8a8b1a08a21742ef2554aafe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 329 := .of 0x72e1b04636461346431280641b5368f1f7bedf298cc8f9be16332efefe24eca0f463624b6e8213c27f8ab20ec1df20bc17f98d4e89abce821642cf89236c6ff21904631d0463ce110464ce616263641eb3d6f6193325f26acd6fd6e8c8b8a19532df2444bef9de1b3332fbae209c11f2674ccf280a8d8a8a8d8a8b1a08a21742ef2554aafe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 330 := .of 0x72e1f0461346153280641b4366f1f7bedf298cc8f9be16332efefe24fca2f463523b6e8213c27f8a820ec1df9ba920bc17fbcea98219432f89237470f22704630f0463ce110464ce616263641eb3d6f6465d6e8c9b8a194b2cf2444bef9de1b3332fbae209c11f267ccdf280a8b8d8a8d1e08a21742ef2524a4fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 331 := .of 0x988ae52090463170463190463100641b3364f12ea2e62974c7f9be16332efdfe2504a3f361f73eef4ce219c35f8c4e8a8210420f8214428f8c4e8ccea924448af264616463170463110463ce64630f04644e6364644e1ea3d4f63567ee926dcdaf19c339f8b194b2cf2454c0f9de1b3332fc4e872e20840ef2684cef100a8b190a8b170a8b090a8c215c2bf2544a8fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 332 := .of 0x6ae25046354530d04625453120641b4366f12ea2e62974c7f9be16332efdfe24f4a1f3604e64321bc39f8c8a820cc19fbbcee4e214c29f9ad4e208c11f98238472f080463ce17046364630f0462631104644e636463ce1eabd5f437ee8a8208410f8b19532df2454c0f9de1b3332fc4e872e20840ef267ccdf120a8b8a8c0d0a8b8a8b2408a216c2df255cabfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 333 := .of 0x6ae07046354531b04616431200641b4366f12ea2e62974c7f9be16332efdfe24f4a1f361f6bedf27ee821cc39f8a8208c11f89abce209c13f9821742ef8bce209412f208410f98230c63f08046364632d0463ce1104644e6364644e1eb3d6f6193325f26b4d7f368ee9209c13f8b19532df2454c0f9de1b3332fc4e872e20840ef267ccdf200a8d8a8d1b0a8b8a8b0608a21742ef255cabfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 334 := .of 0x72e210462526431280641b2b63f1f7bedf29bcccf9be16032afefe2514a5f26215ee8dce8214428f8a820d41af89abce20bc17fa8a821ac35fa9238472f2210463150463ce13046164646262641eabd5f64dee8c8c193b2af245cc2f9de1b1b2efbae209c11f268ccff280a8d8a8c8c2008a218430f256cadfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 335 := .of 0x72e2104613464310f0463160641b3b65f1f7bedf29bcccf9be16032afefe2504a3f463624b6e821542af89b20e41cf20bc17f98d4e89ac8218430f89238472f21b04611b0464ce130464ce616263641eabd5f6191321f26ccdafd6e8c8b8a193329f245cc2f9de1b1b2efbae209c11f2694d0f160a8b0f0a8d8a8a8d2008a217c2ff256cadfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 336 := .of 0x988ae521b046134636463130463140641b1b61f1f5be9f29dccef9be15d326f208c14f2534a9f36432536dee9214428f9c820ec1df8bceabce20dc1bf9821642cf89237c71f21f046364630f046163130461626463631eabd5f32aee8b8c8a8b190b24f2454c2f9de1b032afcae20bc15f26acd3f140a8b130a8b8a8b8a8d1b0a8c21742ef251ca3fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 339 := .of 0x72e626463230461346431200641b3364f12ea2e629a4cbf9be16032afdfe2504a3f3604e36ee821c438f820a414f89ad4e209c13f9821ac35f8cabce8a8923a476f3646463613504611104644e636463ce641eabd5f618fb1ef26ecdefa6e8208410f8b193b2af246cc4f9de1b1b2efc4e872e20840ef2694d0f200a8d8a8a8d230a8b8a8c218430f256cadfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 340 := .of 0x72e1d046364613464312a0641b2362f1f7bedf29ecd0f9be15d326fefe251ca6f463624b6e821542af8ab20ec1df20c418f98d4e89abce8217c2ff89239474f21b04631d0463ce130464ce616263641ea3d4f63cee8c8b8a191325f2474c6f9de1b032afbae209c11f26b4d4f2a0a8d8a8a8d8a8b1c08a218430f2584b0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 341 := .of 0x72e1d046364613464312a0641b2362f1f7bedf29ecd0f9be15d326fefe251ca6f463624b6e821542af8ab20ec1df20c418f98d4e89abce8217c2ff89239474f21b04631d0463ce130464ce616263641ea3d4f618f31df26ecdefd6e8c8b8a191325f2474c6f9de1b032afbae209c11f26b4d4f2a0a8d8a8a8d8a8b1c08a218430f2584b0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 342 := .of 0x72e2104613461532a0641b1360f1f7bedf29ecd0f9be15d326fefe252ca8f463523b6e821542af8a820ec1df9ba920c418fbcea9821ac35f89239c75f22904630f0463ce130464ce616263641ea3d4f6465d6e8c9b8a190b24f2474c6f9de1b032afbae209c11f26bcd5f2a0a8b8d8a8d2008a218430f2554aafc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 343 := .of 0x72e62646463210461346431220641b1b61f12ea2e629d4cff9be15d326fdfe251ca6f361f73eef321ec3ff8a8f4e89ad4e20a414f98219432f8cad4e8a8923b478f3050463612f0463ce1504644e6364644e1ea3d4f63567ee9271ce2f198331f8b190b24f2484c8f9de1b032afc4e872e20840ef26c4d6f220a8d8a8a8d210a8b8a8a8c217c2ff2584b0fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 344 := .of 0x6ae27046354530d04625453140641b1360f12ea2e629d4cff9be15d326fdfe2524a7f3604e64321d43cf8c8a820cc19fbbceece21642cf9ad4e208c11f9823ac77f080463ce19046364630f0462631304644e636463ce1e9bd3f437ee8a8208410f8b191325f2484c8f9de1b032afc4e872e20840ef26bcd5f140a8b8a8c0d0a8b8a8b2608a217c2ff258cb1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 345 := .of 0x6ae07046354531d04616431220641b1360f12ea2e629d4cff9be15d326fdfe2524a7f361f6bedf27ee821e43cf8a8208c11f89abce20a414f98218c31f8bce209c13f208410f98232c67f08046364632f0463ce1304644e6364644e1ea3d4f618f31df26f4dff368ee9209c13f8b191325f2484c8f9de1b032afc4e872e20840ef26bcd5f220a8d8a8d1d0a8b8a8b0608a218430f258cb1fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 346 := .of 0x72e2304625264312a0641afb5df1f7bedf2a1cd4f9be15a322fefe2544abf26215ee8dce8215c2bf8a820d41af89abce20c418fa8a821c438fa923ac77f2230463150463ce15046164646262641e9bd3f64dee8c8c18fb22f248ccaf9de1aeb26fbae209c11f26ccd7f2a0a8d8a8c8c2208a219432f259cb3fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 347 := .of 0x72e0904631f046242260641af35cf1f6bebf2a14d3f9be15a322fffe2554adf4646261ce1221444f8a8208c11f8a8a821a434fcc4e20b416fcce8923cc7bf264616463210463090463ce170464ce6464636517a2f3f26f4dff32367ee9ece8c8a8a18e31ff247cc8f9de1aeb26fc2e20ac13f26dcd9f260a8c8c1f0a8b0808a217c2ff259cb3fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 348 := .of 0x988ae521d046134636463130463160641aeb5bf1f5be9f2a3cd6f9be15731ef208c14f2564aff36432536dee9215c2bf9c820ec1df8bceabce20e41cf98217c2ff8923a476f221046364630f046163150461626463631e9bd3f32aee8b8c8a8b18cb1cf2484caf9de1ad322fcae20bc15f26ecdbf160a8b130a8b8a8b8a8d1d0a8c218430f254ca9fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 351 := .of 0x72e0b04631b046353280641af35cf1f63eafa2e629ecd0f9be15a322f208c14f255caef46354ce624e63221e43ef8d820ec1df8b821742efbcafce20bc17f923cc7bf2050461631b0463630f0461610f0464ce6363646463ce651e9bd3f517ee8b8e4e8bce8b8a18e31ff246cc6f9de1aeb26fdce872e20b414f26d4d8f280a8b8b1b0a8b0a08a218430f2534a6f205412f8de1fe3f6fb7e95e61e51e93e8e2edce8aae58e7be59e58dea6e1fa3fbf920ac14f
instance : G 352 := .of 0x72e2304613461532c0641ae35af1f7bedf2a4cd8f9be15731efefe255caef463523b6e8216c2df8a820ec1df9ba920cc19fbcea9821c438f8923c47af22b04630f0463ce150464ce616263641e93d2f6465d6e8c9b8a18cb1cf24a4cef9de1ad322fbae209c11f26fcddf2c0a8b8d8a8d2208a219432f254ca9f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 353 := .of 0x72e2304613461532c0641ae35af1f7bedf2a4cd8f9be15731efefe255caef463523b6e8216c2df8a820ec1df9ba920cc19fbcea9821c438f8923c47af22b04630f0463ce150464ce616263641e93d2f6465d6e8c9b8a18cb1cf24a4cef9de1ad322fbae209c11f26fcddf2c0a8b8d8a8d2208a219432f2554aaf920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 354 := .of 0x72e2304613461532c0641ae35af1f7bedf2a4cd8f9be15731efefe255caef463523b6e8216c2df8a820ec1df9ba920cc19fbcea9821c438f8923c47af22b04630f0463ce150464ce616263641e93d2f6465d6e8c9b8a18cb1cf24a4cef9de1ad322fbae209c11f26fcddf2c0a8b8d8a8d2208a219432f2584b0fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 355 := .of 0x72e070462531f046307046134521c0641ae35af12ea2e62a34d7f9be15731efdfe2554adf361f73eef2220442f8a8a8bce89a208410f208c11f21a434f9b8a8e4e20c418f9234c6bf264646264631f04630f04644e1704644e6364644e1e93d2f63567ee9275ceaf194329f8b18cb1cf24b4d0f9de1ad322fc4e872e20840ef2704def1c0a8c8a8d070a8b1f0a8b8c0608a218c31f25b4b6fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 356 := .of 0x6ae29046354530d04625453160641ae35af12ea2e62a34d7f9be15731efdfe2554adf3604e64321ec3ff8c8a820cc19fbbcef4e217c2ff9ad4e208c11f9823d47cf080463ce1b046364630f0462631504644e636463ce1e8bd1f437ee8a8208410f8b18d31df24b4d0f9de1ad322fc4e872e20840ef26fcddf160a8b8a8c0d0a8b8a8b2808a218c31f25bcb7fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 357 := .of 0x988ae5129046354530f04635453120641adb59f1f6bebf2a74dbf9be15431afffe256cb0f46462545217430f8bce9cbfcee4ec4e9bcedce221c43f9823ec7ff2a046364636461050461636463110464ce646464ce631e8bd1f42c6e8a8c8a8a18ab18f24acd0f9de1abb1efc2e20ac13f2714e0f120a8b8a8b0f0a8b8a8b290a8d218c31f25bcb7feee1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e1f8bf6f20b415f20bc16f
instance : G 358 := .of 0x72e2504625264312c0641acb57f1f7bedf2a7cdcf9be15431afefe2574b1f26215ee8dce821742ef8a820d41af89abce20cc19fa8a821dc3bfa923d47cf2250463150463ce17046164646262641e8bd1f64dee8c8c18bb1af24bcd2f9de1abb1efbae209c11f270cdff2c0a8d8a8c8c2408a21a434f25ccb9fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 359 := .of 0x72e09046321046242280641ac356f1f6bebf2a74dbf9be15431afffe2584b3f4646261ce1222c47f8a8208c11f8a8a821bc37fcc4e20bc17fcce8923f480f264616463230463090463ce190464ce646463651752e9f2734e7f32367ee9ece8c8a8a18a317f24acd0f9de1abb1efc2e20ac13f271ce1f280a8c8c210a8b0808a218c31f25ccb9fe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 360 := .of 0x988ae521f046134636463130463180641abb55f1f5be9f2a9cdef9be151316f208c14f2594b5f36432536dee921742ef9c820ec1df8bceabce20ec1df98219432f8923cc7bf223046364630f046163170461626463631e8bd1f32aee8b8c8a8b188b14f24b4d2f9de1aa31afcae20bc15f272ce3f180a8b130a8b8a8b8a8d1f0a8c219432f257caffbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 363 := .of 0x6ae07046321046354515431240641ad358f12ea2e62a64dbf9be15431afdfe2564aff3604e36ee821f43ef820a414f89abce20ac15f98bce821bc37f9c9dce9823ec7ff040461632104631504611504644e636463ce641e8bd1f6187b0ef276ceefa6e8208410f8b18bb1af24ccd4f9de1abb1efc4e872e20840ef2714e0f240a8d8a8d8a8b210a8b0608a21a434f25d4bafe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 364 := .of 0x72e2504613461532e0641ab354f1f7bedf2aace0f9be151316fefe258cb4f463523b6e8218430f8a820ec1df9ba920d41afbcea9821dc3bf8923ec7ff22d04630f0463ce170464ce616263641e83d0f6465d6e8c9b8a188b14f24d4d6f9de1aa31afbae209c11f273ce5f2e0a8b8d8a8d2408a21a434f257caff205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 365 := .of 0x72e2504613461532e0641ab354f1f7bedf2aace0f9be151316fefe258cb4f463523b6e8218430f8a820ec1df9ba920d41afbcea9821dc3bf8923ec7ff22d04630f0463ce170464ce616263641e83d0f6465d6e8c9b8a188b14f24d4d6f9de1aa31afbae209c11f273ce5f2e0a8b8d8a8d2408a21a434f2584b0f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f
instance : G 366 := .of 0x72e2504613461532e0641ab354f1f7bedf2aace0f9be151316fefe258cb4f463523b6e8218430f8a820ec1df9ba920d41afbcea9821dc3bf8923ec7ff22d04630f0463ce170464ce616263641e83d0f6465d6e8c9b8a188b14f24d4d6f9de1aa31afbae209c11f273ce5f2e0a8b8d8a8d2408a21a434f25b4b6fc6e66de9e3e812ea8b2ec8dae62e1fd3f5f96e1fa3fbf6aeabe26e55e208c11f20b415f
instance : G 368 := .of 0x6ae2b046354530d04625453180641ab354f12ea2e62a94dff9be151316fdfe2584b3f3604e643220442f8c8a820cc19fbbcefce219432f9ad4e208c11f9823fc81f080463ce1d046364630f0462631704644e636463ce1e7bcff437ee8a8208410f8b189315f24e4d8f9de1aa31afc4e872e20840ef273ce5f180a8b8a8c0d0a8b8a8b2a08a219c33f25ecbdfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 369 := .of 0x988ae51270463545313046353160641aa352f1f6bebf2ad4e3f9be14e312fffe25a4b7f4646262544a9f1aa353f421a436f8b8cd20ec1dff4ebceece220440f98240c83f28046364630f04616363150464ce646464ce631e7bcff42c6e8a8c8a8a186b10f24dcd8f9de1a8b16fc2e20ac13f2754e8f160a8b8b130a8b8a8b270a8d21a434f25ecbdfe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 370 := .of 0x72e2704625264312e0641a9b51f1f7bedf2adce4f9be14e312fefe25a4b7f26215ee8dce8218c31f8a820d41af89abce20d41afa8a821f43efa923fc81f2270463150463ce19046164646262641e7bcff64dee8c8c187b12f24ecdaf9de1a8b16fbae209c11f274ce7f2e0a8d8a8c8c2608a21b436f25fcbffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 371 := .of 0x72e090463230462422a0641a9350f1f6bebf2ad4e3f9be14e312fffe25b4b9f4646261ce122444af8a8208c11f8a8a821d43afcc4e20c418fcce89241c85f264616463250463090463ce1b0464ce646463651702dff2774eff32367ee9ece8c8a8a18630ff24dcd8f9de1a8b16fc2e20ac13f275ce9f2a0a8c8c230a8b0808a219c33f25fcbffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 372 := .of 0x988ae52210461346364631304631a0641a8b4ff1f5be9f2afce6f9be14b30ef208c14f25c4bbf36432536dee9218c31f9c820ec1df8bceabce20f41ef9821ac35f8923f480f225046364630f046163190461626463631e7bcff32aee8b8c8a8b184b0cf24e4daf9de1a7312fcae20bc15f276cebf1a0a8b130a8b8a8b8a8d210a8c21a434f25acb5fbee8bcebee73e52e4be98d2ef1e1fc3f2f8de203c0df1f7bf1f464644e6fce20b415f
instance : G 375 := .of 0x72e626463290461346431260641aa352f12ea2e62ac4e3f9be14e312fdfe2594b5f3604e36ee8220c41f820a414f89ad4e20b416f9821f43ef8cabce8a89241c85f3646463613b04611704644e636463ce641e7bcff6183b06f27acf6fa6e8208410f8b187b12f24fcdcf9de1a8b16fc4e872e20840ef2754e8f260a8d8a8a8d290a8b8a8c21b436f25fcbffe6e1f8bf6f75eaae9bee9ea2e62ce6312ee1ea3ecae5de26e20940df65e4de56e20440cf20b415f
instance : G 376 := .of 0x72e270461346153300641a834ef1f7bedf2b0ce8f9be14b30efefe25bcbaf463523b6e8219c33f8a820ec1df9ba920dc1bfbcea9821f43ef89241484f22f04630f0463ce190464ce616263641e73cef6465d6e8c9b8a184b0cf2504def9de1a7312fbae209c11f277cedf300a8b8d8a8d2608a21b436f25acb5f205c10f95e50ea5e73ed0ed8aae62e534ea5eb5eaade1f7bf0f34e6ece20a413f
instance : G 377 := .of 0x72e270461346153300641a834ef1f7bedf2b0ce8f9be14b30efefe25bcbaf463523b6e8219c33f8a820ec1df9ba920dc1bfbcea9821f43ef89241484f22f04630f0463ce190464ce616263641e73cef6465d6e8c9b8a184b0cf2504def9de1a7312fbae209c11f277cedf300a8b8d8a8d2608a21b436f25b4b6f920840efb6e2ee693e6de8ded2e1fb3faf9be209c0df8ae1fabf0f73e5a6e1fec01f65eea20ac14f

end RookTable

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro n hn h a b c d e f
  change RookTable.Good n
  interval_cases n <;> first | exact RookTable.G.out | exact (a (by decide)).elim | exact (c (by decide)).elim
