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


set_option maxHeartbeats 3200000 in
private theorem good42 : Good 42 := by
  apply compressed (by decide) 0x5c05070060841408c28098180a4250642404c220482000c1a008160741e09c0e07c0d0540f00008004070400b0240c06c0a04404 0x600507406080140882809c1e0a42405c23044210401f00c190081306c1c0980a068090480d00007004080580e02c0f0940c05404 0x7c22044210781c08c1a0941803c1204c2700c16074200a4140342406c19004070301003804018020140a020260a00005c150240b 0x7c220841100c1e07023068250602009c1204c0f0582907407004240500d06c1901006030020141003808028260a00005c150240b
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good43 : Good 43 := by
  apply compressed (by decide) 0xd0680c094040280b0400301c1200411008240140e01826054080781b0001f03c1c050220a4230a81d06021024200581905c2804c27 0xc0600b0940302009034020140e00011004240181001c260640f0801e028210581f068230a4220a81b0541d0101c04c170502804827 0xb034020001809c1c0300e020060481502810050290100900c0505c0f00420078230441a0a8280902501c160841906c260881d07c13 0xb034020001809c1c0380c0481504014020060280f05c290101102403014010781a0582008c2a0a013090250641b08407098220741f
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good44 : Good 44 := by
  apply compressed (by decide) 0x38250082603c270581f070050800a0741208c2a0902b07819088110840c00c0b01804000150040806c090501301c0d05c1a0602904028 0x342500c26040270682107c0e08813080190902a08c2b070160780c0740a0000901404004170080706c08048110180b050180542903c28 0x681c00800098280a81b07417054210901907c2302c040600301425038090201e0580109c2b01814048200280c01c110881004c290340f 0x681c00800098280a81d06c210901f08c170541902c25078040381800c050800902027004220ac16018140480a03007044100a40d03c13
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good45 : Good 45 := by
  apply compressed (by decide) 0x1309c040440301801038020980a0140d020090640b0a4140a81606800040070541e0301f05c1d0b0240ac25070210482303c200881806c28 0x1209c0303c0201000038010980b014100240a06c0c0a4150a819070070500d06022044230681f0b0250ac240581e020210181d0801305c28 0xd02c1906c000ac230280c01803020040401203809004170740203c1804c1a0b0070a4150142508011070220781f050270842a0a02409816 0xd02c1906c000ac230300a040120180303808010170740f0601300409068150082c044200a4250501c0881e07c0705805084270a82809026
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good46 : Good 46 := by
  apply compressed (by decide) 0x182a0742b0b4260b0280a4040541e0640c03c0b0900e05808004070000d0480906c0a0501f06025040130081a00c200442205c230702708405 0x18290742a0b41e0ac260a004044180500a030090680b04007004080000f0540d0800e05c250702c048160081b00c2104c230642407c2708805 0xa4270a82c09426008280381d0100600408040220ac0304c0a0840f0141b08c110301501c0d07c1c05820078120501a0602d000240240b06417 0xa40e09c2a0b0250082604004018010201300c280ac0f0281d014220440c0542101c0d08c1b058120501f07020078180682d000240240b06417
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good47 : Good 47 := by
  apply compressed (by decide) 0x110a40d0a0100a80c0642207c0008c13080180982d09c2e0841c0941409004008030040503806048080580b0281d0241701c0f0681e06c2c0542b 0x100a40c0a0110a813074240880b0941a08c1e09c2d0982e07c190840f08003000020040403805048070580a0241b020150180d05c1c0602c0502b 0x1c07802000290b42b0741f0641708c2606c21094040281a00c0509c200200d004180880f0b82a018110b0280300b0240e01c10048160501504c24 0x1c07802000290b42b07c1d08c26084250641706c2009c0402822068030140d020010a00f0a82e060110182c0900c02c0903807040120581404c15
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good49 : Good 49 := by
  apply compressed (by decide) 0x2400c200081604c1c0ac1b05c0e0940d0540f00008004070400b0880903019028140601101028098210a4060bc1a0c0230b81f0a81e09c1d0b4120b005 0x2300c1f0081304418098170500a080090480d00007004080580e0c00b03c220301907815010290a0250a8060b81a0bc210b41d09c1c0901b0b0100ac05 0xb0340900c010a40703c1201411094300281b0402e020060102a0a00c0601509c2c08c160ac020501d088260901907017068200780e000130bc2d07c21 0x1b02c0d024030040f0481101c29040050c018028250b815020060100c0582a0a01d050270b0230ac020641c08817068260901e0800e000130bc2d07c21
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good50 : Good 50 := by
  apply compressed (by decide) 0x380d0b00608405064040581202c150281400c10004110082b01c0c024080b41c04c000602503c220982306c290c02a0c42407c2806827074200782f05c2e 0x340c0b00507c0405c030500f0181301c120080e000110042b0201002c090b4200640a07427060250a0260842a0c0290c42207024054230681e06c2f0582e 0x2c0d008000642f0780c03808018110500a040120b404024030141803c070ac15004290982405c280802204c310c01c09c2506c1a0742e0b02a08c1f08416 0x2c0d008000642f0780e0301105010048080180a03c180b4040540900c0505c130ac0101c29098240801c0a0220c43006c160681d094270b82c0a82307c21
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good51 : Good 51 := by
  apply compressed (by decide) 0x2400c200081604c1c0ac1b05c0e0940d0540f0000800407040090880b03019028140601101028098210a4060bc1a0c0320c4230b81f0a81e09c1d0b4120b005 0x2300c1f0081304418098170500a080090480d00007004080580b0c40e03c220301907815010290a0250a8060b81a0bc320c0210b41d09c1c0901b0b0100ac05 0xc02c0d03c0900c010ac07044140141309c320281d04830020060102c0a80e068170a42e094180b4020581f090280981b070190782208010000150c42f08423 0xc0740b0340f02403004110501301c2b048050c81a028270c017020060100e0602c0a81f058290b8250b40206c1c09019078280982008810000150c42f08423
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good52 : Good 52 := by
  apply compressed (by decide) 0xbc260c4330b032080300682b078190b8130b4050902300c1b008160482205c0e0840d0540f00008004070400b060090301d0281409c11010280941c0a81f0a406 0xb8260c033090310782f0602506c170b4110b00508c2200c1a008130401d0500a070090480d00007004080580e0840b03c28030190c8150102909c200ac1f0a806 0xc02e0c42c0cc270942f0a8030040602432014230881c0642d00829030040802b0a00f06c1e05c0a0981d020110581a0600d0400b0381404800090070841f04c15 0xc0090b8310b03309c2500c010180c014320a82f08c2203c040082d070190a4200282b0a0110201b078170981d034100580b0381a0601205000090070841f04c15
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good53 : Good 53 := by
  apply compressed (by decide) 0x60ac200a02a01033098150300f0680b0840e0a4160200101c00034120241b028140941004c0207003088050b0110b41707c1e09c180c01d0c4230c8190d02f0902e 0x60a81b0982901028078110280c050090600b0701001c010200003c1503420038170b012058020740308c050b4130b819088210ac1a0c41f0c8250cc270d0300902f 0x30b80501c090080003c110cc300943102c2d064010181309c320340c02015070290100a038240b01a05c1e040180a82607c2b0a01b07423084340482f0501608820 0x301407024020000f0441902c330c02e010310180104c0d0301c0202d054250c80a038270681707829040180b02407c1b0742a0982b0a02108c340482f0501608820
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good54 : Good 54 := by
  apply compressed (by decide) 0x403002009078070500603819008150000304c04060050bc0c0440f0580d0c42005c1c0a4010982a02c2707c2d0d02e0d42808c2c0682b0841207424028250883306c32 0x3c3001c080700604805030160040a0000204c03060040bc0d0501106c0e0c424074210ac100a42c05c2a0942e0d02d0d42608028054270780b064220242307c3306832 0x3c11008000743408c100480c028160640e0501701006034030241c04c3101c1a0040b0b02506c1f0a82f09c08084350802d07822054050c8330c02e090260a02b06029 0x3c11008000743408c12040160641405c0c0280e04c1c010060680d00c0906c3107c0101c250542c02c2109c2f080180d41e0882d0202a014320cc300b824098280ac29
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good55 : Good 55 := by
  apply compressed (by decide) 0x307402058120ac1307017038220341503c000200101c100240c0281402c1807c1b0a811010270901a0b0210a0060c0200c4360a4350782d0d0330943208c2f0642e01426 0x30700204c100a811060140281d024120340001c010201602c0f030190381e09c220d415010280981f0b0240a4060bc200c03606c340682b0cc3208c310842e05c2d01425 0xe030090200603c1101002028150c41b034130600001c170142c050100740b0d42f0701600c1e0b8330a8200c032068240a42d0ac2207c2108c2709412004190d83409828 0xe06c0c024080180f04404008150283104c18074170001401c1c014100581e0b0350340b0802f00c240682e0cc2a0c0320881f0a42108c2d0ac2509c12004190d83409828
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good57 : Good 57 := by
  apply compressed (by decide) 0x3505c360882604825070210a81a0ac230a4380c0370c4280b4240bc2c06c2e074190382009c34040320201e01c0203400050030040f0101802c160300504c060540907c0a0cc11 0x35060360942804c27080240b81f0bc260ac380c4370c0220a81d0b4290402c0581100c1a08c3403c320241e020020300006c04004140141c03419038060540705c0a0840b0cc12 0x2a0a0360e01a0041809c2908c20094220b42f0ac2606c340c8240b0350c01c00c1607c310842e0780c0dc0a0141101c33000190381d04c0902c0201017054060200d0401403c12 0x2a0a0360e01a004180a4270b42f08c200ac25088340c82c0d43006c2600c310b8160900c0441c028370141f01c0e0cc00078210640902c130080405c1501808034100741403c12
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem good58 : Good 58 := by
  apply compressed (by decide) 0xd8180dc2309c130981d0882b06c2c0902a0e4310e0320a42e094300b41c0bc1e0680f084280d4110cc0907c0800c0e000010540400810014190301703406050070580a0800b0d012 0xd8190dc260a4140a0210942f0803009c2c0e4320e03108c2b0782e0a8110b4170480406c240d4100cc0a07c0900c0d0000107005008150181d0381a03c07058080600b0880c0d013 0xac290dc3906c01064280a8240842608c2e0c02c09c1c0d4330942d0d8310740305c200c8220bc1f0303802805044070d0000680e078140240b008040601601808034100540f04813 0xac290dc3906c010642a0a02e0c0240842c098230d4330b4360c41c09c030c82f05c25030110740a0e00508007038340001f0881a0240b0500201018058060200d0401e0540f04813
  all_goals decide +kernel

end RookTable

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a288247_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro n hn h a b
  change RookTable.Good n
  interval_cases n
  · exact RookTable.good42
  · exact RookTable.good43
  · exact RookTable.good44
  · exact RookTable.good45
  · exact RookTable.good46
  · exact RookTable.good47
  · exact (a rfl).elim
  · exact RookTable.good49
  · exact RookTable.good50
  · exact RookTable.good51
  · exact RookTable.good52
  · exact RookTable.good53
  · exact RookTable.good54
  · exact RookTable.good55
  · exact (b rfl).elim
  · exact RookTable.good57
  · exact RookTable.good58
