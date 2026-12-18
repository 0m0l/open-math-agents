import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`.  We add a red cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied from the merged proof of the
sibling step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert; the bridge lemma is
generalized to an arbitrary first red cell `p`, and the certificates below are new.
-/

namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | h217 | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR117 : Nat := 0x2000000000000000000000000600100000000000000000000000000
def rootB117 : Nat := 0x1ff000000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val = 217 ∨ x.val ∈ ([104, 118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 95
(br 96
(br 79
(br 66
(br 84
(k 7 13 0x8d3c478cf449d0743d1e8f9428090b41e822851f78c945053a42d8e47cf37fc84839f68f877224594e87318c5d99e694792b246fb47cf50aaa3c958f110b4a64539a66a106991a68e1454c8571e2a734d5e021eb433ce421259fa0e50e4f69888528d34d0a734887c4cb2873ce830d)
(br 76
(k 6 10 0x10659da4f11072720eb48ee2ee4e630655d9060be9d3fd668d10f3de1a47d2f7887da3e2bc8429e630d1332870fb4c95fe63a6c9284b64b0b9892d23f258089d31e22d3)
(br 68
(k 6 8 0xc72742c3a9e698b4c859a6cd1061d566550ff435117b99e3fcf179a6c3c47b98ebe678f1435e669)
(br 52
(k 6 10 0xff24a3fd079890b26cd386a9c7992788a0e2a71141d0f1a70b4790b405116388fa7b0178d6410f255999e26c8f5d8f35389b24ad320878cf4a99fe49de267c94e229c18e4ebb33ccb49)
(k 7 12 0x92931334f51d68231c3ad16223ccd34088392585cc41e70d42d0798a047a8c749cf585a262172583879c3d0786d04a688123497b4c404f5398c727a292741cf3639071433990631c9e1b11b48cf093c450739d14859e6c73c6b279)))))
(br 82
(k 7 11 0x33c830ea67a3c6999e4752d7990624e630e67533d1f492ba788e62226328c889ce4e26d0b2028586388a1b27418a0c95114b50206393b2c8899c889cd1ab924e7f838a368e49ebe1cc65b4c698e6811e2833a9270b6d311f66a4e44de2670a1c9e221ff438f9cd0ef90d238911678f14383ac450624a731ac4386b79c451aa9)
(br 58
(br 122
(k 6 8 0xa0be447a845d8a2c453166a642831343e6a2ec9ea6acd85925404aac4450d074193ae41ac833c942a9)
(br 136
(k 7 13 0x4c51f24e2965f15616ab093c2c598e707a5d4ca0a968fae4859419386b549a6c71e641cf35491f3cda62a4d38784e98f2f0e71f7e91f1a691b1cb90d380a0f5393d543c9015554b31cc618f2f49c557e92f49d070ab2189e2acce41ce74b31c5596639c7c48d1f5cbcd1a48d270f71f2268fb343cd498f9cda647c9787b8fc0463bec1ec731ae3ef313a2acf343c1d5345)
(k 7 11 0x34e4e54bfc1a68f50cb3929f70f135329e313226908ff3c4789075597c839ce3a21618e0eab3fc318a9899a6f11ce4aa11273e5fe172674bc80c9e260bba2c7454dfb252a72783b2c7e9231faf33587899c430ce21889a02872dbcd561724f18444cf37ea16f10aa3fcc727a92bc50e5caa4f6154811e22a9eda619b453fd665245263a92c1c46c04e71f)))
(br 70
(br 146
(k 7 12 0x10748c445527c87732d73470ff3c8d241c8393a63d1c34c2eb2184551a5520ae69196557ca1c3c8ca1e4831ac598d71f17621c6b93b2caa990859542e61665067859664d8883e4ff39c7cee50aac32d1f8088fc4df2cf)
(k 7 13 0x1234bc9d4842f9f35f26491a4e90aac43513a09a68720e87bcc19c7787c7c938ff256f95db2c3ce1e8390d41d135084adf30d65850d2f3ce4280a2427a64b98f887172ab2644c8735cbce222631f12b7ca830d24eaf863c9d1f5590747de711aa99480a268391321e7cc04b98f883a1a435015cc9c83b34899278686b83aed9735))
(br 78
(k 7 11 0x40c9433527418e6650cd1ccca22692cbd0f968668aa89204878f96c1552ac7e6a3e489264811143c5121e2891c902559284185d43be449cc669a64ca770812aa47d0d789566a3c449d72612064a2243591641ae483945222b910655939a69932b2c2e4ca25af938886ae48b21cba4b4654c8f910b7ccb502f5)
(k 6 9 0x10225a815cbd48fa22445ea3cd020b979c7c83b2c292ff43c95122aa3fcf278c9424a98d4cf2f54c9543ce1610bac8d3a4a1d421fa69a16873cd1265))))))
(br 103
(br 83
(k 7 11 0x26e8fbcd0f08187d4c87be4419124cc74a9a3a22c7ca74e20e63fe0678a247888381a65fa0e67b549d420e4e13c733c536a50d23c487d4ce23cd013c479aa63dc3d364ac45c3c399e3010e6f31fe78a1e7b54a1443d034588121d4a52c51c9ca908e95507034c881a1e8b508404f3869494a61e690f33c61a899ed0ac5)
(br 82
(k 7 13 0xfa47a8c95a6c95a0c26c92a0e1e3fc9da5a8f93f4b647574de0209b9ce470128c2061e95a6c95a0cd36502b8fe9b1023fa8e1e2148f80d4c20e063c52b0fea312962a0e1e1f7471070f4ae222a695a6c1964e62a0e032f15220c8fa2686bcc519070f9481ce6e690739bae4358eea980a343c465c0d1e3fc733c68e20e6e52447ca49911a47aa4ee28c959fc819fe8087318d968f1ea95a0e4f1d)
(br 84
(k 7 12 0x21d768e8b91a450a0634aed1b2521e8687780925485018f8871768d81a22551e222c2b9ee1e25292c3d130f71111a3dc357644d0d798349e447a3447cf6f180a14869038e8771e2871433baae1e47487a2729435e60ee7b0ee42a1c0aa57474f29911d3c9e26980b142e4f1928ff40c5587745d263a43cff1ff039083ba068b80845ae4ab9473daae2275)
(br 80
(k 7 11 0x2ac87a1c7b8f54ae4e164bb3ce1a042d0e6e50e4b47878439949d24eab899fc49606898f38685590e991fe6990887955496066710af32ee520752ee274510e2ed1d93c95f28d0f34390f0bb92cadee9b0ce2bb1d1dd278191d09b9bbce1a1e2870877f9e29b28cab8789b21a872ae26c5)
(br 81
(k 6 8 0x62c0c3160680c7c468fa62c3c13e3e32e27470c54c90332cf54e90d23f03196194d240d1f90c051b272223d61ef7)
(k 7 11 0x47c5db2c43d161eb2f3e50612781c9493c44ea32c41c0d1a2640eeb986a3444c869de8e40e4e235ee8308d4adee9b081cac7ec4e5e2651a44d0d25af57ca1d769d08f8188d23c8e47cf52b891a063e87ac9d0362a642d9ea9d15781a34ce40c40d8a9910fa98ff8e90f7ca7443e6a40c738fa34eeab))))))
(br 85
(br 163
(br 122
(k 6 9 0x21648553ac9e4b909eab886c4c90c7c439170f3daa444666909254861ea98338c53b93ca78e89aa4b0f0cf274b61644c3bc7c50d76515691dd522872166c3cf699)
(br 80
(k 7 11 0x94c1d0d24e469fb4520e3fd113f4fb1fb132528ec1e8a7510b21a7f4c8839e6899fc9b23652a505193e1623f1d7d937286a78692d26f1d26f298383d90f3f18c8b89b1483879339292a4368ca31a261e2528d5d9071e4a92169909e39a24eb25)
(br 87
(k 6 8 0x2a4f123e5060e5062735176652268391f1e31341d0b4c9d485a1e83880b1d3621ea32168344b1420d521013baa43ec2d32a5)
(br 59
(k 7 10 0x1112031f2862a5e70f226888592af3587d4c9a8997e98a2943ee2675222879018fd548fbc5527b090c7d2d23f25878a9868a949cfd88d04282a94e8451547e9fec51d5121d454a949b8f296b15331d0ff48e0243e5a31cf38891343c299d50107366bce3e8d)
(k 6 9 0x63a943f8f6990733aa240ae75398753f8c72525c93cce8d05f2e51a2169d18e59a364a42c5998e8d3288398cc752842cb346c9442ca9449320e6b3469d4859523f93646a949b11)))))
(br 135
(k 7 13 0x167a5bcc44e46252c54d63f5726b0721a7aa0e88c9c18a892068fa35e7371237aa3e23e93be45d94e5163f418689920e47cae47cef410992e913591fe236aef90f21de8b498e8870a98fa06265eaf3909212cf2328b1f0877aa3f2788a4a550ee2166709d5d9dc7e43450e93257f9033cc448cc92a230b0ee48eae88be50e81)
(br 121
(k 7 10 0x435110a14ce1aff25a14a4a58a54c354244d0b7a9414a446c850b81cdc4465a40c81a36524fc628a7a1c0e3b071024684f3d9032a50e314ee1529d1e29909e2d8e68910e268ee8d3a83a87f5298b4910e3bc4cae952819033387aaa4ef37206a75088126e7f1327728250616872525c87e509114a5413ba359b1f)
(br 128
(k 7 11 0x13a870ee8d28c52d458f8c59b9ec2950e4491b070c78f94b0c52368a96cee0e1ea32a74a52345493246b166e08b53c750b077329fe8d9390747c5291a4d4cb2718a5291a27493a6489234cb37c48fc2169d32832a658a2249926e8fd3493c44ea06593c451b5d)
(br 93
(k 6 10 0x12340c929130de39a6325508637a91108d7cc34ee1dc7aa4a672ae929f6436866f81c9c5051d234c62bca19f841cee0707)
(br 142
(br 127
(k 5 7 0x31682a926ef9127a4850d3a778f94949606671039491f4ddf20fd8f9dc818ee50c9e9275)
(k 7 11 0x10b08d81889a93573b885a0749113256388144c7e99b2315f889fa7340d4f1f14509e54bd49a98afd8992d292fd85cdc88892d65498591f222f5436ae3d52523e7ac4492c2e8240d1f222a1c3455532f50fea153c9c224e650ca320ca114641a24269ea54cb3509cc2ba3f030831f88d23c81a0caaa9a08f52847e98a38c0d4f07))
(k 4 5 0x9ba4f0d0a5c451a49e8307)))))))
(br 82
(br 121
(br 67
(k 5 9 0x4a43c6264a61e1e290a642154329868c7889ec185961ae06107291071154a3488a4296a1b0b)
(k 7 13 0x20c29d363f09b3f90a445214350765080a647898f49968338ef130ee96c7ccb949371dcc790cbc78946264fe1fc814d8a70ef372aa96c1d071d081518fe4bd2d4189bc7463cb48698f2137c2c27490c350644572206671eea30c54366e4360e2a2aec35ee8394a341fe949e31f0b98fa028991195d1c87a0285cdcce28cee13254c848988386ca5ee6387321495bc54e7b))
(br 127
(k 7 10 0x338739288d909213e61b2b2525052186887256a18a1429ec50a069b92c3c0ea8fa489ba3c49d37479034d98df20e649d968f0cb33a6e5226c286467b24ecb4cc743d87b86862952469ec42a6e464cccb26cc624e8f21c94a34e701)
(br 133
(k 7 10 0x10111d405463d86f15c92bdc2b8f1a3c35073b0574187ba3cf67520643521496d278841b4e5a495214b5011e31d378f14dc9b9e26729c92bdc8e8f12472d80b1cf6991e28698e40e1e21a78923435073f31c8693635c0e0287)
(br 67
(k 7 10 0x43c54c0486a0e4861e24e8340e036512b818548b32b83a1f41041c364e50e3e1a75750e1ef921a8791111b2b43e062a41858a549ec6588354a36021278692731e23471964455781cac9faa29392796c041eeae436870f7cc8c206cb838f544d07a3903958d31e22ca6c4a4f1a3a4683878f95949b93a63c8c63a0618e6b93b2e032f)
(k 7 11 0x65bec95c4c51a3e89c04a38ee3ecae23c3c31e3a29c7cc7440c6593cae53a4e838688d24e830ce63caca78087ad1cf714731df67a9ef110998e9070d1723b8cd152f52b9257b94f0f21e6388da889b95c2b9725451e7731d520e7372d290a5ac762c04f723)))))
(br 121
(br 61
(k 6 8 0x2348f997351e218d76650ee508f12a54e751454c61a2a4ee2050d31e2285129898428ee63c8e02284851434b131509533786b149b9724861af5)
(br 67
(k 6 10 0x21f2147c808a986c8c2a8d3428cb1112154cbc90a1a3165221ac52262cca786a16d23b8c7596226926a98a42194d3968c788c2c599521951310735b2d768d)
(br 43
(k 6 12 0xca4a4f748c54523485112ac3552830fa4450a3d5729b11a3c4a9419033c43c4faa93bacca28ca7a82ccd23bca58aa31963b8833a89bc0c77629311dc98c450aa7)
(br 55
(k 6 9 0x484988a990c34146778f92d83cbc26f019089ba972926f310b363c861a8d0ee9b8ff0ef3753862acca76388323452e1aa383c7441d378ea4231e5b0b)
(k 7 12 0x831fc770d2a71063f8c7888a720c7898e7fb285ca1af731d1a31e3b5f03f8eec5869e25c90d638831fc671dcc7469211e3311eb354b61747081a8cce638ef2f24291a2221b2321a5ccae8e263071063fcdc1dd3a5c98f473fd1a0ff073fe3a1fcc711a3d5723d5466720216757899de5e63)))))
(br 127
(br 49
(k 6 8 0x2cccba9c1c7c865c9ca2a16021ec93be5770d15597a425161a2af0d0aaa38af97c066a51c5da8f5392c3c4693a20eaf2a8b328480abcea2858b1d)
(k 7 10 0x103101599dc34d9640d764750159a3c3e98a404a2a930f42a6c405165d9232989298b1d24ebb819016990151c4de3a3c6027723a4be02c741d666f1f24690d4961e0a72334c42ace021272768d92c0c4690ab35da1c5d8ca3a90a2a58a5251f2bcb999829ccb3ac7450e4b0f1e242c04bb29892c3d1d24a80aa5a67b))
(br 133
(k 7 11 0x793c487a5a4c52d7889b172839b93c205462cd06651363593741a9c4794e23d663c546d310a49d2d7a93148459a6e91c94ea4347bc957614f1f49c2794f370b3a5a5b078e892c9d1f18f2f4dc78a5b07809bc598f526f2587878a9c3c5a6a91e246ace0206596d850d3c5768721a5c9e23c4ce3c50e53880b14789d48d14eb99b90d24b377b9250f13a98b1d1e24292d62c058e7b)
(br 145
(k 7 12 0x49d1f4dc31d378e8fd4b63f012029b8cb6394d10653d0e4f0d1764452587a0205554a0d0f0d62a58b012ecd243d012028690187aed1a43cfd2aa7aa4b031761ad530197866a9c329ea62aedf2871f64ddf2243472edea51c5d95c929ea817b8fb0c73abf45dbdc5cbd6222a454b14852ee1a26e550c7549d45d86395552c521a4b58e8580843a42551d450a3e9290286a145d8a74d9a654bd61e7b)
(k 7 10 0xbb1255dc1c32d770112b2ee062ee0e21b2741d1f8092d4861f650c71070d93a3e0f19aa1b4387be43c478c1d032ab1195892c0c4ac6592c1c495e3135d911252196230744c88a42f50d30cab3a3c961e32caf0baa911ab380851c7c69aaa1eb477dc447da5a3d5019b88f9d485495e31304295cbb24af1b28f144c3cf72f)))))))))
(br 126
(br 85
(br 143
(br 78
(k 7 12 0x2223a8771cc7c9552a152399d464be42abc66a26ea5c2c9bd1e4b59065808a499623450ce194e61527c9ccee29c2e8e6653f91508b2515e3999449c7728d25a49e2554487314689159a39dd2b1d0eaa49357c8751f24fc54e2525193e52a7d0ea4f9ae2347c9cd230fa4aa7cce4543ba7cd751844933033c5e731)
(br 87
(k 6 7 0xc90a93ea6c548fa3aa3c81915a38888ef233aa6435c4c9531d2e84c8f254c76469510191a2631c7741c80a3e0635c3bd1d4689)
(br 84
(k 6 9 0x21c5c8f65b0f66ba8435d1d4a879d64ea28aac9d4f63124224a9f3ccd7ac8cd49466a8a8eb147e0ea669495664a4d222a10ff929de8e1dc4fa1d8679)
(k 7 11 0x7926a54bd0c351e02225924fc1c1f27d4c91a1343caf52a5099c315120aa9f4a9dc4949a3b87d47542d71124694348c8924623a7539a06794a87d40c5987d81877919b429a464c606794cb1c4749f4a91a28c3099c8d7c83b91e27cce950fe8d5c87728c1763a799fd32292a12462b33f3993123d3e9507e55c7f29cee8d155595238e8776b88d1dde609a434fa64f2cd))))
(br 131
(k 7 12 0x61d2541293332272d28e66c95190a74f889d1d0b6b9773128650d41938c92a5192af31a993114f199f89d1327913a9515275a4c746b91220d9213e79668c951af48c86b9764a4cd76495e2089a0cd537172a9cce2aaf22a9293f09932cb4274a129e9203f4e9e4c92a68327089a9cc63b03)
(br 147
(br 81
(k 6 8 0x22a328fc64976339476ba845092a19cf2bd0ce2543ea64649e4a199cdf0304fa83134468e275762b7251423ec4e1677)
(br 71
(k 5 7 0x4f9e542431fc8591d50a2240606a91423ba061865abb)
(k 7 10 0x44d1125b192327d12d4a91d44c54c0516c509d5ea06fb28e8594742e5a8897ad71063b911116a114e772984f9e4899ae9d1ae8bab83f916a123b031af111fe4468e77a1a641f6222267d509413ec558184c963311034c9544a942619688d17a88a069528e888fb81a64254c54c8bb8ca859a0ca38b0c61a621f47f112863e9f7031431f4d7a5a6a771ae7daf449513a39256187c9cd2398a853a67)))
(br 155
(k 7 10 0xa75091d57c644a9010eb1954a2a23a79c65425ec8c334a98ea2a2a433b341e59abd2bd2d92c2c3b9425bd7a8a899254bd0796b9e6a166879a8552474d70f6a9045d1cfa475422e5af1557c4c85a4649592505e642cc523e0303)
(k 7 10 0x7922daf112232325a3d8a0a5b25a1888a5ac779c2c3b8519e44d4ee9d1f6334a9a09e28b0de5066aaf6bc4c35e2240488c664685853c76060a92258aa592d9a8a1274cd24292aa5e6d789cfc506a214341a3a66263579185dabe32ff)))))
(br 103
(br 78
(br 140
(k 5 9 0x23e5b23e9188f9069f2aebb3cd2a929dc287274f8939d42ca7ea6cb)
(br 137
(k 7 10 0x41946d72222f5f25509f6b9364bd7647d3765a5c54c5190631a7d0a3b8f9146c95e83ad4c32642a4a7d9747081aee5e0ee998e8651e5f219465a06a74682aa2a992141e64ecb25a46aec3e82fc9d153ca8d3f31)
(k 7 10 0x649aebd13e51d2364b2e2a2e48ed0c2eeae93a3e07251928e9232674713f3f077a38c340eab2f8885e997478abec21e7e22a9b28c8725cc63b8a6cc4c907353c7606149a29674feaa65149a28b9328656488e9cca378c553f1f)))
(br 84
(k 6 13 0x4a93f1f40c88901819014297c7f834a3b1f40de27513e08d8fa4a9f7984fc7d11429254783c4a6798e71f44cf6518f12e5873f1fe428fb23cb9888c93ec93c06068b2268ca22f7)
(k 7 11 0x3c43c64e3c440de2798f8799e48b9ba9c0a8c8d06554c83dc4c47d97153e89ac4d194687b03cc7cf647d969f4aae432d1a1e2952643b91a25e50e4f1944cfab94faec10b259388d224798f88d06534a551e40c4a9034c97b2717a2f4a3a3a6927d2a2147d4cc7de2a3)))
(br 97
(br 92
(k 7 10 0x799f4466be4651f79a34419e64fa548a9e60c23cc7c47cf2bd11f5ec04f34aa8c8a9e623ef3468f34aaa48fa5e5364e1e71147cb618c92bce062564fd3427e3e3fc45d355f9398c25e3ef36589886395a3e970651c53e80a2c3392747e027f1fe445014964e83a0d7a9d)
(br 78
(br 140
(k 6 10 0x9711d19c97ada672710a65a9b0710a64bdc4764e2143aa84af97bc41164fc9e86534f347e5e29c509972795853c7c78b2e62ff)
(br 100
(k 6 8 0x22a8524ecb1278abec47875485971f099db62a26acb8ec1c81a0e1964e1963f0109f1fc878f86741c54a1cd62bd1e3cc7521d4325)
(k 7 13 0x23a2f501474ce4191511e4b94f3151411f49d1ea139c74ea21483a3ecb10f1105f1ae62bd4f90b3ed0104fcbe2a93c1ed240d2720725103929038ec1c4f89f928eb1fac9e48fa4a04bc8cea92c0d113887da3e92a7c49e2a88a0f2b24af342aa45ea8e8e89294e47a8433af6560eb1d27e3ef9)))
(br 127
(k 7 10 0x27c79a328fa842f53e0793aa548d5382f53e79d249593f1950b340f63aa863a524c98383cbe43dcea6493f498f8a127a28692a5c7e329716210ac910a75508834aabc495e210b25a092747e3222c4188b64a16be22c95a0c42a7c4650ac9a691f2068b23e5251934a148ca3e8e9ecea2832512f193dde6a9)
(k 7 11 0x23e9f28c8d11f3152eb111da492b7c992a120e234758f88541d16283074467ea914627cf32bd2a12a3250a9758895494648cd438c94bc7c8e99219c95d34c9a9c9c6492b0750a3c8394908728c8525de71923285a3b2703290a9f1d6928cc1d424651d3cc4fa1c9706921d8a3a93f2568b42c9c628ea1172b3248aa4a9f42c1d52f1))))
(br 79
(br 94
(br 78
(k 7 11 0x13520f252222ccfb898595260e8fd140392f83943995324b496aaa5d10a339951221c5f23e733c88aa0e830e6a710b1322acb2ccc40f19a9134468a650f141d55321e31347df226a651dc44d072c9ae83649543290b0e71f4a91355489d16620fb47ccb4523e93d562242c195171347e6a28c8312a41d2c458d741c9c7392838906f11064a9e62ab9)
(k 7 10 0x92bdd1147c292cd928a4b363e0c641966cd83a62ff1078584ccc62a12ea1132264594292b318983aa5c28cca990ee1a7474b9464d59a9528a3a93566a163ef1065265163c847cf295518650f695196324ce8908fcd53189a2a44d2b2ab1f889e52eb9))
(br 121
(k 7 11 0xb90428b69d2a5e31322285b1c2936f4ce4a8895720c5b2e62628621656c724ab98cbdc8c889952f1232b923285a491949485977135089d25e5b2f292958cb10b2f10a65cae32ff0f7548aa8733caa68a12f197f95928a4ba64a94653a2ae7728d4513a3349d2a4ef3f0cd50cf5e2274950954b93a4913a549e32522298aaa1e53f78b35731f)
(br 76
(br 66
(k 7 11 0x16465095acc24bee8a196625f089928aca6292d4c3ed07b4d14ca5516651a2622345419f43ecf64d892d0c92c8cc64bc88c8d0647da6c713315c4068b1f9791f0d398a4b13a389ac7e16f115747e6218c8334e922a73153497d2632ff)
(k 7 11 0x25f1944d0b3fc5c8fa25f254e883a26f12ec42cb69d328bb4acb4668cd2ccd37f88999444d25699d49578a84699165d9525547d4543ee2a6509749eaa8a9133ee8a554e84b8aaa5d3a65454955c88334c23e568ca624c5454fdf72363c4466915334f16987554891a26752cc1d4c63db4d2e1fe8a9e2b34e84e99ab93c5471f))
(br 58
(k 7 10 0x39b3478b4c444cb308f11cc6590cd2bb232388b38f8613e4591e622097d664b194282f8ff2ac65969d23e8891f23f450f123f459ea4a694291f12b3ee22223558fb1c8fbfc51d3d1de3ef13daa48f8a983842b4d1e11f3390a97173a0873a49eea910a8c9498fb4dfe1e433aec2273f3daa4a39fe51c8525e5e8590b8fb4de2a1)
(br 67
(k 7 14 0x2a454c2c2a60e2ec599a6852a52347d142d8859dd1147d1e49513524a4c9d071133ea2c2ca467334d0a15731c7c8fade224c9a2d1d969d2229392d23280a627dc44cb91a1612d65a4a39d0c65c8e3ec7050ccc54c960e8f9152a49d25410d16858982860e2a49d8fcccd312a42c4e5e41c429431347e16f11438c8b19a6a196685a49154649289b07508d348d963347919a54d8c929f265a763eff)
(br 49
(br 175
(k 7 11 0x196890caa118e47d5215228cf3115c94231d2717307659f447c5cb2e6a32a343291f8a844e63273dd1f2d90749d969d1465d8b652c4eac622508b93349d34c7889aa38f83c4cf471764ec9d0765a5444cf14b9ae6386393abb93a0e41cb8c4c89a33237b889124a13363e0fb2f87da3ec92a845324fa9d0cb8fb1c95a0e34e3e89bc68e85)
(br 166
(k 7 12 0x28458834b34611e57223e50c55527d19611f5c96c5c8faa3b2e2a1f465ae4ca9d069668731e4659f53a465fe1764910749d968f9ee25e5a611969d0d2795ca5489a664ad314664e4ce0e2ce63c7c44d1964bde462744eaa4b11626997907263197f90725a1f5929d23ec73fc8a89d89bc68e85)
(k 7 11 0x4ad3341c8ea568a885a0c9c2e49dab98e17292a343ba745ca544c4cd8ca15ee23cc72e43b90a65a764f2311f4691f41d0a48c42c7d8e255e21f4389968d0ee28c7965a5572214cb26265c544291a96c44658ee428851f5e31f4ed1c2554219307143abc650a4ac93c650765854a149517265a763eff)))
(k 6 8 0x32a847896223f155487922315195727d0fa1113cae48f90747d967d8a87d0cb44506b932a7423ca99a6c75888328c8b18ef7548b34c473088a0d52649f53a85)))))))
(br 94
(br 127
(k 6 10 0x2931f192264b932464d260f1514d95c84a9a8e64826d2fa286b5c99b55a48a29acaad1df3250b142d3a1cc41a74d3a389d958a725de731)
(br 121
(k 7 11 0x14e5192f1f020673308ef1f167134bcdc4be2626a97a5c1a4cda3a8aa38fbc49b89292581d65318f84ca5cf1057428b34b9e35932626888550f14c9133185a7489a160f266c4c4ec2e6a5544a9e62212aa325e85a764ab9)
(k 7 11 0x34c81abc47d424cacc216268aa0618ede1f72b3268a9d11364a0241942f122657880a64a3285e2132af25c2560264a8d727b12e5395e1ec80da49b8a1222a795be4c93996916299262f92d24c9920cf454c5f2874e88fc0444495a6e8fc54ce5393120298cbd1f4b9ed7323142578a72859a214551af3126e2a88335e62874e8274eb471794cc04519324eb25e213a83106a3192256026b9ed730b)))
(br 76
(br 127
(k 7 11 0xa6c642ee4a24a6b3dc98aee321e4d3b9a843e48ed452192897a474323b378cabc93893a2a85d564a2163dc552524f1d83879cbc474c64192f4ad66799743ce6e54e56f78cd24155a4c9e3a113551274cc89aac741ad925dd4d2392c0c1a64e8f3314851a15e2bda659c744955e59b2469bccee192633cd731f)
(br 121
(k 7 12 0x771014bc7cf7135429258187b93142c4d1f40d11a2a74818f788903274973363eb90ee4c52524b2d8589690b2f8c9254ae064c52b88b1c9291342e7e07d35d472d0958ca4aa125692c0e5e29c69966772e4214d23ea5aa2a8e3ef122625e3246549428972144292eb396831a34b91a67712eb38f8f13349750892c2c90c8e0737)
(br 133
(br 120
(k 5 6 0x475314b49ba062149596c048aa5b072425665a989431a651d1e6a474599a7354c6ab1f)
(k 7 12 0xf741c40c599467717687a59014951f4c64641d270ef470ee49e0731aa8f741c4c5ee839bea69d23e2bd039290135c3daed2a28c8b103418f6bb328c98aae4598b324f551a72d2e723808a4cbd431af47928b334c538b93e511919a67b8f8b3166890bb96bdc8e9772398b1ca39ae22b4735e9251c2ce3e968cd50c7442942d7988549ec42b4e0337))
(br 145
(k 7 9 0x1528f07d4293729e062ed5e9d15eb925a3ed5e26e8381b1c578a92ed1e4048b1254c6068322281a4ebb4e901202572234747c96a0688aed8e870975095e25d1f12a92bdc25d424055f374782aa5cbb335724b48ca02af20295a623ddf71111d2e602536325162298c7d8e7b)
(k 7 11 0x34cb32bc579525da3c418d76984298d035da7480864a02b38f8c94ac59c0480a4abb81b1c8185935d424055e24b035dbc43c68e5d8b928e3e3c6262ec6392e5d9f4cd194328aac50c935d0178869c7d8e85b286395557c545187557bc4cd0a378a15127b)))))
(br 88
(br 121
(k 6 11 0x29c9727489a065563e88a5a47c5f8c89750a548c850c851113a25697a6eb34b94319b29134468a851fe465524658ec5)
(br 67
(k 7 11 0x19c22d9285b2a748f92b40606c718f0b0852866e2a4bb4785799c5d87d64a148c85564b2d3a324bb3ec2ed0a2ee06256232b18b012031f32d8f2310395832caa42c559218a4ad0b6532c6497695c8e32ff)
(k 7 10 0x40d3a8322c9ba4e63a3c2152e479064649ba0e95d4c458af275072337bfc5c869c7d8e142c51729509563a144c632255726f918c72024e98e454955c9be174d18e31cba4bc5cd1c338852ba033711ef70854bb1c173470a14e95f1f3389d2e48f7b937639be4663)))
(br 121
(k 6 11 0xf70975ca6c4294546a8c1a5453a945928a28d3259f842c65eea90d72ee5a6592101dc87b3cbcff35c960628e3e9d13a0fa9d9b83dcd64bc65fea1)
(br 67
(k 7 10 0x24b036391f12f1340de2a911ea12662bd0617645a16264951516519a16069d1424fc9f92557a3c57b1d5225e485419b8cb2adb48ca26505967d2569b947899137cd153b23035aa4a127507928a109298cae7ca762a12ea110a50d2357aa43ea7632ff)
(k 7 10 0xc71524dd1350d349b98e5c88f942c518e85a6863aa49ba84eb23045bc552509150fa6f4ec2c23c8b5089bd4d3a18a42aa457916a10ca42a747ba686288b42aa46287b42a84496827ca3a9d2428ca34c61964644191e3bc955e9d069428f6a90ce5493a465255787b4ba84eaff))))))))))
(br 121
(br 102
(br 136
(br 105
(k 6 7 0x3dc528f554cfc7b8cb4963e9d1258789904d4b875234eea98fd147aa4a1ea92a84a96192b47d4b29)
(br 84
(k 6 10 0xbaccd0f514496824ae0e4961e9d156619494950e49523278731dc35a7c1cc6b91a1eae95863d9c4398e3bd0ca13d835c8f2ac96833f129899495063e13e3dd2c6193e3dcfe4af7)
(k 7 10 0x4e98e55a8a991ea0e71fa2ae44961e1ec570795ca7dee9b24aa287925227d728d1fe7e2ac5598e9920f299689b2849913263a52a50792368a639729f7b9691872911a4fa644953eb94ed0ca39470674acfcf24fc4fd562553f5917a994e89fa7ca526292a658e274235564d93f4f9e5730b)))
(br 128
(k 7 11 0x27411ac59783bb4e3ea32166990b34d3a9f09994996a7e794a91f4a53aab08fa8c9f3489d44af43c492b1478c2c39839a472d62d24d225e6b89da38679ba6c96a4a274c7acc2d1207899cd2c594a944951a13781c9616b9046c7e7e698a30f231682772363a236420f24dd1af51419fc7c4dea2aaa5610f6731d37a0c0e4aa9)
(br 133
(k 7 13 0x26f1d08fa8e40e6eab1ee63a7cf23dd3731d1231c63c0d5228c1dd1aab27d73251424f81766f25559250a1b4cdcc7448ab24ac716555cdd3225e9bc0d73310995663e12b1f4de3af12268f96f9295223ed34c8995581dd331f7884cc958f21)
(br 135
(br 146
(k 7 12 0x59cf74ded289142284c55593e791564fae45163e30e06a926e4dcff448d3275524cc8421d4713eb93c9a67ba8a50c2cc9fa1bdc59d1dff49103b497251ca0850b0e8ec52c735a4bc42b73f8f93f3dcd3a49072c6a5cde0729)
(k 7 11 0x47a7d3349089aa6820a9558654b54a7114228cab34e3e62a66931d1894ed59505358f8a97a8a19a48fa250a4d54728651d56f51a71f4cc84619a62e869b0d0a234d34c8852a5350a32acb333b162610b350ce9fb160f29))
(br 131
(k 7 10 0x15978a9214997bc6272d135315e24d461b148d9692d89ca49493352c99a7ef19a8993c481853542f19fca58a1379489997c0c1e4b94e952f513a4c94acb1379487b4ad8a1ed522cc818c6651ec97cacfea1a8c9432d49a284d1a4a19f8468834cc0c92a84cb14646d2ea214b494a423686a8a6a62a665b1d)
(k 7 12 0x4ac19c971a677a2c7c2569d4398e7f94115c46936265521dd3b330a5224e2186a51129d4299632d327f9b92b3fc4c85051aff92b1e3a13246c74254f162ca4a092d14af16291da19dc468a0c9552870572365a2f46950494a36865492d4c49696333ca58b378fc0c2665a283218f93f9b89f2745053eb911a2347b52ca5ef13))))))
(br 120
(br 105
(k 6 10 0xee515465e83b9d52517a4ed044a93b1d4fc7c4dd3b8c8bd2949087799a7e3eff042a966e29453a4a9f8fc3431e5e050d953252c666e1464b4ee9fa649fa9453a7e3f0b)
(br 78
(br 146
(k 6 10 0x3b85753973030b98f9973515194865c75324c5927f1036497240e3a4ac64c0e5e9b09f9dcb9173418f9420772a8d72f14a53c748e972570fe5390ec381aa43fe7641d9719)
(br 66
(k 6 10 0x89a17210abcbd3f1911f81a0e89a32566172d13b4fd4dbac342171f44e42217214c61a10fa5a7c9da94998cd942b31f8084fc660e47e1647e1a09facc7d0d09fabc661f35)
(k 7 12 0x474619927f23b0b2522a4818ee1fd96998e91f4ec95b2e327524285a3a4b5294749dc64ba474ab2f49f38a5442e764a43bc669a4b454c7461ca43bc64e20b614c632869ba7e9da5e4b3bc748c9032f47790a5b0b4ca942ac9f33cb98f88cc3c7f8ea2ae9529cb987c7cee10143eb25cc7c4ca3f0d5e83b93f1925e8fc050720e8fc359735)))
(br 84
(br 60
(k 6 10 0x4849dc644a98a7121e21a8ca3b753a9196297447c8ec0cea5952a9909934972324c3628993252b25073438a73d93e30cee55c538af0f51880c840f7374aeb290c359e85)
(br 159
(k 7 10 0x4f99e42c9f0ea929ecef1f23a24a8735987032528e83d9a64aa11373d93e4358640d0b24b130f64f9870d3b90128e9aab30d67a142661a43e52132750993ba94958e8691d44a9743ad164a21f292830d14a27ccf34c950a3113b504216b2a0c7e1a4351f11f434f67716d5250e859090311ecf1122951e4a9de3a28f0f21a83cec4fa825c56552480a0f55584f71f25ea0c0e4a55)
(k 6 8 0x67a1c7b0633d93e2ac9f0c64f9ed731f24227697a1c34a3e4b03101436420d7358ca4a4d5252072167a14898c51d54220e9ba5f254760646423e1f250998c8998ecec11f2f92c0cab51)))
(br 99
(k 6 8 0x40d2aab12f8ca16465729f20e14e7f86832caa952163212b2d21616991038e8994fcc58693b20f2d8c90d26f1d4648ccb616a5)
(br 93
(k 6 10 0x119119137253a98aa110da28cb9a892c0c7fa0ecb3aa64979fe83943818cb24b032a8ba933192071d25e7f947bac84839fe27e5e0ef0fa3c94f240c9f216a19f88ca272f132559194fc1e5a95)
(br 81
(k 7 11 0x92d1c3b9424ccbc26b1918a50c961e1432544d0ba391342c62a16a12f50397851d4a4ac845292a256430b08985935879353168b638f99c3148ca150b97885a54851019a8c962d163e17a6327c5e98b458384c8c55090a5e98c51d5615d32649dc8f8858ca169f8793b24a83cbcabc7e067910114a85c65139792540c3b9670b8f84a94b1912a1254b0b2773540e0f2d)
(k 6 11 0x264a12528ea1aa51425c9922157a113436a2692e54a9b04b44c9557a5cc7e02838792e42aa661a09b2cc9fb1c7e1f350ea2650a2777527d2a5252b4dd3312fa4a765527683cb54b19)))))))
(br 84
(br 144
(br 66
(k 7 11 0x1294dc9b89fa0c34a3a6e51d3753859a1dfe26e7b63880cdca0c34859595061ac79f9544066e10e9b9ed411418fa6e51e1ea7868a3a1c39a9c777f88d2563dc447721b47639e49b98e6b913438ee4f867a6e8735c81a22c795835a1cc7166777f8c327c61bd43b91f378d643ce65553a743b9139492544c4fa9d2b4e98e293197f8a3d749da320f6779bd654d1864fd061af7)
(br 76
(k 7 11 0x6b8d72527f0d06b9fcac929519590f0ab3786c0c9f9453c8ff7b9a71f0752961a4f96c1ec514eaa7868a2a8e9d8f30d3ddfe40d11405190ea52c358e6913a1ee699a4a29f4ea1fef74a8ff2743dbdd4a7715629cd34e87b0793dcdc9ba9e1af5)
(k 7 13 0x88c7e827523f351865593e4ec94558d223ec33ba543b93b8ca945390f69bd4465011f50d4b863d0d2a294951f43fe4a80a1b3b3b82559e692829b9a67b9de3e2545150d43846c34ee63cfc86a3ed314186bde2247c86cdc9b9474dc7755a1b0f7a9251569bbd455a55427b23e44d1f9485053b51e4a8d0d39d88d9fa961a0ef4735d56a3)))
(br 162
(br 136
(k 6 9 0x48c4690a3ac7ca1c9487a3e24b072f6b3c7e829d08d3ba0e0919d4853cd0cf60af1f57e833f1258783e8639d89927cea9718656d3e770734fa9e3ed3)
(k 7 12 0xe31f40c1dc95c0d07aa83a92362a64f34929a4ad1f42c344fd7b0774fb4e3e4fd370a329c6b1dd0ac3326063fc53c3ca8c1e9325053c7e068991313a1dda71f87899504f52833f07e7a90a9d83ca47a941818264853ca832b8688d1dcafc0e3a3150d89851e4b41283352923253a264853cd7c428993b92546b4e3f01))
(br 168
(br 122
(k 4 6 0x38c744de1a89ca421c8da59079ba1f25)
(k 7 10 0x2658a2654b19226878a3c3dff251078ea32132750cf47932c5232a58691911a464f64743cb15324654b0d3bcec0ff2e93747c6430cd30d0bb1d6289d1b48d26e83a1a1edfe1ad1e6911e43c83cfd1b1d92a844be0e18a52ca61a11b2f14f0d19f2b1325291b078e887167a0bfc438551ad8f2f12959d0e53c3c8ea66958832966b978358c68da0c1c21c8d14a8f1f8872348f2a87161cde4b03))
(br 135
(k 6 10 0x9f9a6a0c74a490a4dc475639b9731f9a8d32765f1910a1ef498c850a92f789852a3a9d34cf78fca4292b98f852c7e5311)
(k 7 11 0x4a42529b9dd0a4a53750c651123a47e324349d9ea8fc0450a3f191418fc453a4648e88d8fc048f8859bc342763f1169894c3485c64254b98f841a14a525633117bccc9b93731e827aa264a431475a09294dd1b1d80842d048f88d5067650ca61a18e6956463c74b925286a145251d5563e95a54aaa948f94991bd6233f)))))
(br 78
(br 144
(br 76
(k 7 12 0x31ca2a4a42d4a771668689f6baf44fb2c4f8b13fa3227c53bd47fcc4598571bc9f5395435a1d1a146571bc8785a149aa3227d964752f27d190aa7aa35661eb01445a69710a1fe97a1c97a7d9643deabb13125f2b4948690d2cd3146cdea20c765cbd0f4dc8e8aea7a191f43e1703)
(br 100
(k 6 8 0x284bd26f0310398a3e6ba8c8093781b2c47d378187735d4621cbb65c94589862846321d3642c8c936ff9886b0ee47dee6ba8caa1dcfa85)
(br 140
(k 6 8 0x2493b92895154a5389dc4aa4aa10ff4a87152a4acb23e5066e2cdfe23f414f8ac9654a26f2b3fd6285)
(k 7 11 0x65a7c868d37ac441cd03618d34fc944aa4a2ac87a06c32c487a7dea7126a859368521a2870f4de4a226859ff259891321a27e870f7ada4b091338a2250e0627d0a44428cc4a1a96a5b484ac449a9c43992f4dd0fa59431870b81c948511f87a1643525b4a5aa5aca244755632c2489738c754a50d3534d8647440d1240ccb444852ca9447cb0cde068892f47d3726ecb2cbd51b29))))
(br 168
(br 129
(k 7 11 0x5c9322629991c3414e65d544beab014cc744c99e32c2663b5583899869074354a1970720e9bc35eb2921e0bb0b2f4c39b83f99461d041c4623b9968d05f46986a19491d4bc97a6f0b0d64dcff4be6232caa8d4c82666f0b2828f26e1ad4e20d8e32cce2649ba3c6b3ba357226c83a84839ad9325)
(k 7 11 0x22692c3c8c91d234a526e2352e998690f969dc3a90b30c43e965dca461c6483b264aa122625e9bc2d0f9282e8f2b91354ba661abd2324acc329a12e8d4ca4b37869254ac4cc35fe0ff1d49492d9c92a522c4fe8cc342349f5d9733583b2c8e96720e85da64a14147c95720c24b9770744e52f5))
(br 150
(k 6 12 0x10b4d49a843ac49faac92a7c9bc0e1759081c9682809594ac83c0e228922681925859131a72b4962234e029921680b2481a6a43d0169ca41dca14a90f9a8a531d3769a5719)
(k 7 11 0x32c8586cc417e6291a3e5cc4494a4a24ab986a1e246f743e224745cc3491a3f11afa6c92830a9703948bd23a61944448e26527e449325ca347bace1c67e819e6234321a0794284f84297d1a794cc366244d0f30e522570d0c264c7e033505893f1f8088fca61e2d2850b12f69a92895a3e9f429e61a48d0f1323cc7e22d3))))
(br 144
(br 66
(k 7 10 0x57e3ea326b3728640429e3f0f9a9137bca48c94628c8ca5cf29f82be574ca350b29b197bc343dd369a88fa92f70b3a49563219c91a76f75dbfc42d194f81edee26ea39ecaaa712f3191a85acd321329b8f588a1b4342c7fa6e4b677195890d23424b2d3dc2c42e5a7bc654ac7)
(br 60
(k 6 10 0xa39aeab1034c90b5ec3427c957fa8a4344fbfe96d321e8f8999b869af4196afa368a998694d1c469a6a997fa5c5589fa8e7ba661a4644c943257faec5890d22243606751f53219688a7c6baad2ac7)
(k 7 10 0x12d21af71328d162508711254a28a653fc46c35335121a254a57fc64869292848d10386a66a251d0d8590d8ca8c509193251a2acff4a8f52ac9fc3443525a8a32ff4c89909992a34957baec398a18690d518a2c7c52c3447d4a5e9423bbfd2ed3)))
(k 7 13 0x62cfc83d2ca5c0c6297a41e962f607451035897a232a19ba5c40c62cfe0e32488ac43e8ca41cf762a668abb11a4952a444653d4c558885a234b20ebb26f0355b1c8891a266864066a21e7ba0ea3628994450f6989725e990d3465866493240d1343d0762a8c7aa8469a965214a588af1903ba84a587a16d39b88ca169923250d2b46622b12162629597d2588a7c4667634d0b25f1992a958e85))))))
(br 101
(br 120
(br 79
(k 7 13 0x3fc0cf471c5471f09d2ee568f8b6899ae50651c54e30712b47dfe9b1fe8382aa645d92e751428512e5d946950ffab89783a765f190619d440c953a4a90a20e8309e47d7a67a8c83b0ce225f1319e99a0c2157a1c4850cf5cc953ac32a90744cc70fa4a90aa30cf1aea64650743471232838b986d34850f243573256182661a92d1e269d31c9c869154068e13292c063e51cfb978a38855ec7dfed3)
(br 97
(k 6 9 0x93a9ca30758ca8413731a56ff095c54c7079a89bbfc99c1e3220c4284729e4a8121c318164e72b0b3035386720c9aa3c7f5c9d64e9d)
(k 7 12 0xaf2842857a0ee4b9771312efb405074c91920640d7664abc698d33aa850f2f08fa4e8e98d3a24ea726a98a42172638aa757a13a8323b0317626a8c9772f4753a23b43233535798c41a0223e9babe3ad34cbfc7d88ec9e065d901034af6032723e4764f03518a98998ebfc49ea62663b0d23e9791d93c0d3acf)))
(br 102
(br 79
(br 127
(k 6 13 0x1555048a9e44ca428d053686a5a46638aa3a456822664221c632f603270ea49d321ad0631d071712a97135a462ec6ba9c9cc641d271d587192028c819e8e9398e3ed3)
(k 7 11 0x4e8992c8795c98f2704ca74a0ae64f1304cc662a2e6260f3158fbe446a3231c448f2495558ca743a831c46beb92f64e0ce8d07961c9c4e9731913ad38fc04968f2639724ccc30d631d4e4e24b452e42253a639454bd5331d325ccc51146897a4e99d4e3307))
(br 97
(k 7 11 0x20e9d20f2909497a9d93c04448754a90749c93c0c11b29464b32b4ea9c3de2224280d7c80a0683ca51a5243b90141d373fcce8920e80ca64e1fe2cc7449d1e4ec047c8a77fcae32a511141d1a8c89398d294663aa1)
(k 7 11 0x14729c81cdcc705854a29d33157c913404a11016387db4d2ea5979ec418fb25f030634ec1d7644497c0d074057a4651f3ec4ae5f032528cc1c81819d1b1fafaa208581ca64e11f91b1e330152a1c419424054e474539d48ca0c7da0e5564a20e32bb4c91d23a4050f271f220e67949298e894a755180a344392b42863286774e94339c648eb4c7b9011ef192c90335a0d4aff)))
(br 78
(br 79
(br 131
(k 6 8 0x12d23a8694b92d448fa3a2eea247d1330e5a50461941a998e2b351fe0d663a985e99c6321d87272a699a5a2aea6b0c4cd4e2b19)
(br 127
(k 6 10 0x55aaa4a9904318d330d29a494554cc6449418e4e998e84c4c69986d143257a464c9a686348c4964ed34cc84a091f9a892a0cc311fa5a46a98c951d3150686639393147c92d1da612f4c9563315)
(k 7 11 0x1132224d62afb22619351485134660244c469a7114648c9a6977dcbc2c3159a9a61a69731e3212f35464d380c7c4b541a1a1a2aa34ed27929269945aaa64a2aaaa08f2b98889194da3c5469c644ca330d7d9192ea3a86b2a69197d331d099a2c344ca8223a90a64ca5ecbc5286310e6529cd3a2c4454eaa4bece2e61a8fc960327)))
(br 97
(br 140
(k 5 9 0x24f0108f20e6e4560e28c837b90111f539398c067ad99f277f88ad6d33839ee8b092c9dff2b)
(k 7 10 0x13713781cbc3dcff31a5743129868f78891d4a483cb48f90a40d0db0c86be24a97a6f0323a9490392c1ea28d11f808b98691d5452d838958f741d92638acd43fcfb10620d730da3841cc667a2441d0d3190738ca63a10eafc1d0d29290bfe563ecff14d8f86721e4b0310643c1d9214a7123e4a51daaa1b752aa14e87a2c446487f98cbd5cc960327))
(br 103
(k 7 11 0xbb1fec91197bcac3265a868a509ba49d62a296421d4818c88cbdc8aa424ae32ff2bd4c49eaa898c9232bb7d8649fd2781cbc24ac9908438eebb0ca92b247bcae261327517283127a8a42bb868fb3fc7fc96328d1767f945819ea20751929193a88312c40cffa896449e06892a3195285725ca71dd331d)
(br 127
(k 7 12 0x1292651a4a4c94d9a7450e62344cb1d0620cef21107151362629923e90925a8ca51b030c92332b3989b46492a35061065dc3453643194564620d01698648a5496528d81a1c22b474ad0110ebb97903098c950ebb4683babe3a46521262a0aa7151331d11fa285cd05538a937909414c4b94764f256491923a9922a406428908f1ee9b959278e92780907255288332415d375310680cbd7a63)
(k 7 12 0x8090d4451a2230158c9d1f2324668249d195888346c1c8aa0617680992855347aa03110c9428bb4c9013d6228d1014ca9a40622b19391940446c0e3f232aa898bb325f618d2b8389b2348f8ff2b0a2aaa92a3532bb24e515214951ac98183297a41ccc96a43231457d87dd15519aa571325a26511a29362ce928cb45938c914a99a8c0e032f)))))
(br 138
(br 66
(k 7 11 0x1bc6331c2bd3224f41529427513230ccfa48a51a6a194a332b1624bc67c347bb1c4d9538cbfd32bb1fe3fd1241c49da6ffa493128e98c9c18e634b64e5526c4c5fed34c84c9432a98698bfe329f28651d277d8a130dee3ed073de622a89b9ef4313f277a89f4649b2bdfec9)
(br 60
(k 6 12 0x19e6195e9528457a64b917a4c9628319e284b9618b169cac5087c90797bfd3221cff58aec2655e30d46c90fb939072c4a99279192726e8e998692f47c31c9c5e977075c92324e0cf27a3b4dfe9f)
(br 54
(k 7 14 0x619ff4917a6798658a6251e82b905db3cf73fe9290a6457946c912f3dd462658ef90bd282a5136b15c89b8b967a5421d2ab108738a95f24ac7fc747ba0e226f941e5e7faed3226e97a0e7f64d440bb4c992b143949678b9325872711212343cdc4798f2f14aff7c8495f32308f31df32f23aff4cb4c4a9620ff97cc4458bb3dae5321f263cad4b19)
(k 6 9 0x4dae457869b1d2ea52527ca8430d2a5e8535728ca55628316230cd35084da3269a5d4b2b0b912b194b927465464348c9f2c73fda69f0eac9))))
(br 144
(k 7 10 0xff4fac44353e7fa64809766489f2ecff176c74ca3425e560f54cc9cff4f992bd0c97fa5440e6e232a52462ed9e99869191253ec98c652abb202d37f9b43d4f7898c72ec30e6ec981893ca44f94a47d32c7808a12943dd27a3a0ca3a4f0119ebb23e93a7e1a246326069b4d44f8a727d772702ed325298ea613252d364661c65fe85)
(k 7 12 0x9909da8e4a889328d2f40eebb2268ca5e5e44d117b919404c327e4f5315f370973d986679014444b977074fae45891141d3ec7129648a51a6494960211f80a04808a15dca6264a5351764f987278381ee032f18e9f12983b0e3285))))))
(br 131
(br 120
(br 97
(k 7 11 0x14aaf18aa10fa435253a9294951212ba6a4a7550aa43490b50919202c522a96c2d5e8f25e94a4a9a88ccbd2742cc5808bd4f8af31592a314a3145193a21d532581811641cd53b295e9c41531518b253a8631c4c524e0eb498aa1aa99589aa7457252316a6a724a2a4abb165347878348e2bd26629caa38c9c93c2c9fa67190fba4aaea94f82aa7492aa59285)
(br 79
(k 7 10 0x2cca319a9387b8c89985cb412e459772f8c8cd2ce160fb1549552a12b26492d47cc620ca30e6419548f98e4e1472f267538c854e4a9adcc47d578aa1a28e4b475488b20cb328e1685133459065184b5323250a1065ca653a6316647c2bc3d46719a89d2268b1318a86b19e5a93a8e16bd)
(br 133
(k 6 10 0x172bd45c549692d5288ca5aa55790a45493c357a830b294257c651512a32a2b2d4caec5ea3e47caf16552a163215e3490aa52f423d729996c0407b51af44aaac42a665a146bd2162ac9)
(br 85
(k 6 9 0x40cbd1121927f2534751844ca4bd2bd4c5189d13a51952a5819473149da3d5e5ed04286662ed3315e9fc7e762852d2bc9a913629533f12da18bd89a2e8e1132949494af4a6a86a67b)
(k 7 11 0x851665d90135c832ecd2990d75094a7b17a4e9255486b906a952d044ad425797a2bca941818d5e995d95344ca326b6526a8911f2bd52c92865485318ca3239290a394b14a944a94579469a8a362af4f72f1254643390a4e9ccea1ccb380906166418c6691127b4c841c557a49454c5592ff)))))
(br 102
(br 79
(k 7 11 0x54d32429e44c9732d25e47463a991d555ff271428e8a192aa4214a9d552f9384cbd4854688517a890d68990651a64b985cc493a7e1723d4f32742ca99295f215271730b96c04a995f4bd53318792e41e68a4b4a9c96d299468791254e98e992e46387b5ccb61651441879284f651d2d531110b5c8ff28c998f8a69a41ed8ea506ba9c962222a454a7a9aac97bfd4224a9ad5c31b1ca6bfd0b19)
(br 97
(k 7 11 0x8f11f1111a4e911202256235955911509e45e90a08d81d152d80a24448f2294ab2745594a508afa253a639386513a2f54a55cb47938d2447d1d8082768b0f88aa4225464292d9a8a8c95112151a21ea11ec67112a321e856290f3d51128d532909d254a58893712a1ed524b54b293fcd227e73252a9c3d4254d0b19)
(br 85
(br 57
(k 5 6 0x13f40c7a943531114651a153038e9c4a9845d1c4a91b537a88b4fc9ba1e6bd4d427b)
(k 7 10 0x1f4832324b622711468190b41a6488946a99ec92a223891985a3a0ce6311ac7226a190199a2d3f3d91c4945091b1123cf2222950fa4090b96a8c8f2228d5c83c9431547462a0624e8a8c5eb3124e3d51a07b9fcb617114cd944e95254cf242c9d2a62a23e42e5a9926880d4c94a341e53a4c9531d818b9216992d21e65a2e529a8a35ea2757a25a92a346bc2c478c545c744588ca52c59f9ed425d))
(k 7 11 0x96a8ca11ea23cc550d948922250a3296aca2852d44a9428ca52e4fe9aaf44793a1eca4a944de6299b28999ecbb14a22552830a9419770314ab397a1c3490a96a228c84194645a744b5065d9aeb90a1c44f6c74c92d26e2653a5ccc492a5b015ec2c4769294a32176532328e9766320d32495294057aff))))
(br 138
(br 84
(br 66
(k 7 11 0x831e45dc64525411fe97a77195d886a1daeb110f35e82216d78ca94a49eac91413c90632519504aa52452a8b41a3a7c28652a0906444a11e65651d2958c3de53538784ec451910e52a8b414f894bd592c3)
(k 7 13 0x292a6c6427d47410ea2947d7b8711f47309f30cabaac753a27454d3e6184fc9d33559f4f213ef703aa7d567926c444e91e50486ac67654c1888322c8f1fd049dc755661c0c2ad5315661ca43de1655987492884fa645588f1d4b4a7ea615654d3f274ce93113c839aacc723c4c9d52964bd42548b5587a9cc8ea544f88b559f4f647a8442d0e174635588315675125446828ca94f64750d3dd32af))
(br 140
(k 7 13 0x1869712a4c8952653ea3035cbb55a8c31a64fa52a843e8ab5c94a274952e423cc2a5928a1186951869d2e82ee5e632162ec5d9795532af11635cc92ecc6598b30af2eca34098e7b54e5e7f852b5c28caac9858a1bfc5093322731abd4d3e3fd0f324b8a1e64d4ca0a9227cc9a99558685)
(br 133
(br 164
(k 6 10 0xb931c448b34c8995cabc44aaaa5a5aa3064a3d5e27cc95198427d46792aa1723f1164b5664fa65ea2cd5e27c8b13e649acb313ed75e9429d0ea31dae4f85da5a554c8d72ec9f3c84e93e519559285)
(k 7 13 0xc92a62aa9d1c84ec41d1d53b4a74a32aa6464932a129654eaa27c4e8f2c951af45893e3c827cbbb49553228c2ad2c2ad4d928511613af5284bd4f8a5284bd1ae4fa15122f49d1ea856489d146af09f51af57341041a653a2658e5c9334c51d16651a7ea711))
(br 63
(k 7 10 0x54d2b15f514d44c9922746ba945093ac9a085da6f493256226459b25292765e870b3a58b3b9ace544579429d13a509327943c5793ac9a9850aec4eb244b5511e5322653a274a49e5431daf85097aa322c51932af2a6a48a1325464ca768eab)
(br 56
(k 7 13 0x12d264559e43cae46488922c4fa75723245593eb93cd04a995330ca44b48ea8e8b03f8ea744ea5a6128e4ed5381916795594754d3e2f4857fd24979622f5fe31c58a2c8ea22276836711d4ed4d5610aff2ce7f8bd216a741145979550e6519e6a7114fc9c3c879079a4a7cc9428879922e53ea35ecd4a3a76274a59489f5c9922ae0751)
(k 7 12 0x991724a8b93253a474794cabc325462653a264f2bd0f29885993a51b0cb8a7c9926ea989f2edfe79a4896b0e5254d4113e30def3164a145c8ab0794faf5463fc4463aab11197aa69f4c85d992871fe28ea69f2821e69264b0d0a2949d18630d3aa11762ecf22a69f276a9a5e54d3ef513ebd4ea646193ea325e7f8ff0f7a0993534f90f153a4cacc961a14c727))))))
(br 150
(br 66
(k 7 11 0x732cc296025935c23d6639b241ae06598e6bb0ca5e9013248f19566274655d9290a380992515768114ac73dcbc0c63daec9ad1e8a63a7c8890606344a753e5261e8c88c98b0f9488ccdc3e9eb2964b0c264ca3257a4ec5da1d1e32459c066e2cd8f0b)
(br 78
(k 7 12 0x1ccbb0bb2030358a6418d7620cbb81cbc4196695831d7c5da4e997a93549d7a9f24e5d85781881c7459e06575182ee063f2f4e20fe8fd2c8fc9c1c4997a942bb19247e02505761063f91af50aa658ec0ebe2249ad2cbba3aac286958fce21354663e631297a9c52e57e064ac57d298fc0c4a4c94aa842e52938af64ec313e599565188b20ca330e4e27c41aac4ca1d76324b949d7b0b)
(k 7 12 0x14d21cbd05d9ee5e9927c468a6ac4af28d8a5eb0c1ed626195f371ea578c32f5461465d98cbd4fae426616264634fb1c4a8c7628476bea3a162f53ea3222c7a595f4ed0b286c7938579433f28e6312a42d477a9429f1114ab1d760fe5d951314af3b23a47d8e5dd7e06ab)))
(br 84
(br 162
(br 79
(k 5 7 0x3893250c748f942a0c94495ea28cc38fc04998a9d04a793a5f11)
(k 7 11 0x10114a472240a78fc456222492a227323f0da088f11f8097b58e532b11e7b97a1c5064a8687b2663a282852bd1f80bfc47525818528fe22284af1551e155462ec8ed4cf64950123f1d7f828652234a515e75889ec5095e88d068eab10e44887ca51d127a0c06067a8a5889254747a94d4955f291ea8fc0421c80bd51a52c44f6117294054644441ca494a1b2b22294c3d0ac3))
(k 7 11 0x1290e22e932a6c651d0834cc34a695594a1a18617556953163a2ac3d91e691474fd571d92a8418d564950e3fcab4c85598a52c646288352ca51d186648c72e4ea23d4b253dabc23e4a18b29494a0c75564741d5172528d870304f956718e8649ec434f6ab11d3d8e2c3949531574b4de4af5))
(br 168
(k 7 10 0xc342d0d05dd352b1909561913255571d085d1d5625664c9d87250998e94b2ee4a30c7f948ab3fc5dc2cc38cabc09f9397424eab8e9c5253c90d4957211d93aac38b0e52f524a9d925071a08bb43d1b291923c86f15c9d8fce229d331d5594d1752524a8d1725263a4755543c31949c58703)
(k 7 11 0x11d26227e5f1106181ca49895525f0f47622157032ee53430e22ed3212e5da655e4a486cac318e30f5e88fc052942cd443cbb406065e8b1176851062ed1a999d8429cc5ea0c5e98dfe11388932f517639aa64450d4c4c6850b93187141946bd4f85da84bd0aa5e8890e64f9e47e7114e1551d23488a7c7e995590f21eaa9c45c8f21952b29ce20ea7118c0c92a84554e2bd12987a158727)))))))
(br 136
(br 84
(br 61
(br 123
(k 5 8 0x50cfb1f6c74346394186a0c4957163a7c3d64689aec3ee530f)
(k 7 12 0x4cd16fb1451ddf63348087accd3ea3bec4849f476870b63cfc202f542c405454bbed1e1ea859dc7da5d722aa80c2d8f2f27e14e5cc8d1357929132c769a561d495515158e8750a7399473f0754958ed34f82e4f53acfc899a74580c7c28687559155ca8a33c4c96455ac485458ab0ee2b94ecd1437da167ad75459f855973432020eaab7ac8cc35788f4a5a70f))
(br 71
(k 7 13 0x13b4548aa646b97641a0649d1f80880c9d1f22b2b5885dc3caf1455d9073f34e4643c879aefb1f695c0d0197852d04d31eb1585a1c7b87ac8d0b9384bd5f69c7d0f28a28aa4b4deb271494f54d91bdcc620c41c2c399064ec8c7d9019188385b4d0e49446bd4939ef154ca7c2a9578ea022bb1f0aa87879231f691cfdae0fa4aa2c8a9ea4a9e4859ea5593aac7da563de2acf)
(br 81
(k 6 9 0x21b3b2644a61e5352980b0c3de521ae7ba961acf23e11b213d467a944069a4c99e858691f49c7ba4e635ca7c8a8f54692a49d161ae42c573ba542b9ae23e573ba967eab)
(br 76
(k 7 14 0x579a72f33ca1c8cf707aa34b19183ea0cbb1ea819650197841b4ca723e464b23e8d68785897aed9e4cc4cd23358fa8fd5c3e9233587d4187d69cbc3e8ee35907434fa740f54ec8d132568393a6619e539f8f7a185314f4390893a7ccfa2c3420cbb91a5e26c69a1e161ee9b136d320d3ec714787a3e1dc839390f1ae3b93d152990f31c87a7ed749caea434703c95e8e93c568627c8b0458f3477a9deaeab)
(k 7 12 0x13b43506a52026b8bb35d621d50f404a1aecd79190f2ec92a2a35da6c74361634c95a1e5da029d2566ba02c797a1c998639185264f5313a86a8b23086a0e4e3dd1f99dac7e43420e7e7bb1c49471318a71c4e61ea591f5069da187ad7c698c641b1e5e9f1ea86a564f89590e9d1477b8af2987b0c7da5227cc315e1a4bcc327d3acf)))))
(br 102
(br 76
(br 79
(k 7 11 0x12b2471f28b13464a2b4c4cd4334e4a2e49d8991925b13a98d310b1923e8ca4a9d91bdc09d31d164e1e49da1821a62a6a8a791ee9b0a7988a7a2a3646275a6f506b4e98e5c8b907d4c65ea1a75064b493cc46b47d460ee3ea75a70b)
(k 7 10 0x40cd30fb40d772f2ca29d1a1069d9785e9ea9d7cc8c14334df76597863d0d1934e462048f31dee7b12535cf73d84b68f311471f21d3a20c7f28c6b9ed7223a92d0c29d773147c3db5d8f0b07cd7e4e2171f49e3a19c8f95e1e1eb5f27e576b943093d4d2146bd43392587a5a28c7b22c6791c2e8eab))
(br 85
(k 6 8 0x1e485cb43ee3285cfc3c9ae7d93f0ff2da1c3c3c887a02798f90f6b87f184219e430cf31f93a3c3b8778f8b9a383f9423d4fb4b06713e774ec7e4e2856147daea3)
(br 79
(k 7 11 0x6908d42cd34e9e4a98f22ce4a18d8f191020f78ca958e7b09d31a8c918f7878a4c8ca4d4e4e465233a8619a72f1f2274d3a4c8d0e49c49e923de3323a68f524f01afa3c8588ca547d23479318790f27b3aae420c591e53a1ed72bd)
(k 7 12 0x4bd0b1f2538591e5421af0b5c9ec4be524bd238c9f243c15d63c667e69c8ca18c78c8fb69cbc7ca32f73d88ca74464f6c785a94295a6294a3408a690ea129aa547819c83429e4f929b194e92b1197bc3c28d3a52c0652c3))))
(br 78
(br 144
(k 7 11 0x1865910e6790b18c83286734f94324a7ad1d2b619e419f2b2da92c3d4a18d3e890a56791f19f434758621a47e1e5dc9c86a3f4755850dea7da3f0f0fb4747467a253ea323e958bb7a92b4754719e454f54f9c453a4a7aa36862c48eb3c7a962ab0a1da5ea9f24a7aa364e23e929f649c977aa7da60fb4714759c9487c7c91c361699)
(br 138
(k 7 11 0x47d4715d5bd69a3c3cf721e47c3cc8dee5589f1f24fd1ca73dd9e7112f474fb3dcf9679569b12b8790f3dd86246f747c7ccbd3ed311f23e4acb650c95f2292b105dd1532f90f93191d55516cf12333946ab17214754cab694c955287492cf4513242d4cf29f7ac9caa89f939ee1e4f92e4aa8f299a38a51e49911eb98792509f9289998bdc438a34fc9c7ccbdeb0b)
(br 162
(br 105
(k 6 8 0x1474044790142c3c3ee1e80b0c2f51224f6b4bcf249d1e49cf90f74285f939e546164650f9899f42492544cfbb4955329f)
(k 7 11 0x26691bdc2ec8789cbc4fc7c979562cf2f3e59e9b20689a4640c81c74bd978b98f89199ebb7b8f549448dea92d5c91a4af729e1f4314987a025d91e0f92a91a832ed321473b9947c91aa7147a59018fa8d5621eaabd51d296f967887c9441c341e47e47c05860c6890a3c04c67920241a828f11a18caba088d328b91e57aa30965a44b1065197d1a1945e94f692a8f53323e702b4994869eabd31a653f27))
(k 7 10 0x4c5012562169f898adaca9f8c9f447626808a38c86199e8f95a5489a5643d2b8c86580a9431cb99587118eb92571909f38b4df61292e64e85994d380d5493855c2eb23dc27cab85d64f249cd318e56527a9c2d3242cf78c95324e81976c77c8cf30c5da074310f819770b0c74fc9d7325))))
(br 138
(br 66
(k 6 12 0x29d7a5883de47494f8699ec0f74987976b112b69b0c3a97a9fa99e427d1e1ec63216a527d8e89091c3cf73da5e26cd34f84961f0b1a64da7ea628efb42d8e990d39594334cf61ed9e1fc95b4d8729)
(k 7 11 0x2a6a2c3e4a7d885abc3ed4a5eb4c4fbde928917a33cab30d2a3dc6bbd46ba1efb4ad4b290ab508af528951a6a528497abd1e28455af546f90879ee992f4f6618939ee8f4f827d1e752c44f8fa9921e4fa4e28c9f69af68a24a7d87ac96870f47c3d547275589f25475136859ec4f885c3c9f5ea8d7279))
(br 144
(k 7 11 0xc733ca3aac7aa3469af463a548688d25556a307d47e4e6b9253d68e12afb6383ad654586a6433e1e5d8f52ed0f14b2b94827d1a3de869384ca7c8385d1c588f74caec85b5e1a21c1647b9587b6ba94918bb35e1699246a688fa92256867320c7da3e63af8634ca7d8e85)
(k 7 10 0x1452e44389f06363a64639aeab92a34a28b91564fc9c5cc2e4abd0f66193e17aa3176859ed7249c9b5582ecf6ab63a546b8cf7b8d74051244d254049dd643d90f618632653f19a9869bed01a2919176fb10f52c0652404b31f68ca5680ac48090135e4aa512342cd343901318f73ed0b4ca7d8e85))))))
(br 146
(br 81
(br 123
(k 6 9 0x2ec94c3c2ecd731c542e50d4c97b0b2e6a1b0c8aa26435234d422d3f50ca61ecf246a38a52169d2928ca1442aa69a1ea96c2c4553b234c84ebd487a4685678790f29d14186a157a9f)
(br 107
(k 6 9 0x334335729490144d0f78cbc89a4e1763f1437a95e1e484f12a63e47c93a3f01a3aac1eb014364e3e62622af924278c050d8fa7c4050d90a2a47d5243442c3c4fc7de2cf)
(br 147
(br 79
(k 6 10 0x8fc04a099ef51553b9558fc2c2665a5e8854b4bd85915177411ad310bb87a168aa3deb531f247e03451131acee428ab2644eb3e3ef10f18f8851e57b0d)
(k 7 11 0x4cd4c555330d0fe2057617a96d4e16206c90f181a1b1d0c92eea6f92a686c2cde2850d1412363f010a0c84cd4b4ef0ba3aac40d0b558bd29c6787881a3eab13abd809473c481d3425a952848962885a853aab64b0c8a9034e889a1e80cb5211f315a98c921e8e8852759303132649530113af9a289d5561a23aa12024c5928511648602869a487a028e9314746964c0de2cf))
(br 83
(k 6 8 0x5151543cbd05caf61f0b02529d4090abd87b0c89878c760647e024548508d81a742a916a910218b4734bc61ecf)
(br 163
(k 7 13 0x3c4579428fc541e29f8fc342822348526c77629a7450ce96c8419c3d9dd56678a934d3ef18fc0452c852a4a6598c5ad89f0994f9dee61a7458f84fa1431abc2c7358f942142ab30d8a670a94f8a150ca1b14a1c7d567778c3c64a1a55a8213e5caf62a9683357a9d06691d7ab90ce4b4bbadf21334a93baae1f0b)
(k 7 9 0x16196c2c30cab156678090b485453c59234d0d42d3f1f09d19a81102998592319a54a644e8b96690d42af53e19a4ecd51f11f909545153a669e28155c3c81a264bcc325a78b249a9a64055278a7e3e176ab10278a7e1e20689cbc80a064059a8a862b3de31f23e47ca1678cf61c3ccf57))))))
(br 76
(br 120
(k 7 12 0x40c5dbe4808af2861e294654ae062af1303bd0cd75789b2866350c3cf72f0d78fa4e40c53c9c93a7ea1a6b0fa981ee3f0d0ee508671dd5f0fa3aac21b271a71f1530fa38d340418d430f97a7c808a91432193b1f868851dc8b20e1e14e5dd0c41c9c4788f9594e35aa606cf09b34e5e18c57a98f631c579dc93be45d9a42bd36419a65995cba22c31a74af34d121a6a147d3eff)
(br 102
(k 7 11 0x11f15635e930f1ae8a850c550f3d84ec4d0f0a18aa1e8cc8d3ef70832ee5e26f513164643d3b24e8fa9687c748e8832bc8d57032a6639519b86f27d2f0bd6bcded22ec33a5e34e3e9f2d8bb18e9f7b9374ee322ec6b35c4faac6bb1e430b0b49e4a19186b1c4550cec523a4fb4eaa0f255b14629a6a1878c52a4d3143546068d9491f103339a6a19087bd0c5509fa18bb9d9ae32ff)
(br 84
(k 7 13 0x103064c7e46ff123818abc8dff29069c7d3f01093a1ea58590f13f1923ac97f81acee9bae7230f6f714e21a753d9a70b0f74790f326861e61a464c959bfd5e24e87b3c9bc2c4dd1f2325623d2b35cbc95a6e8791d64bfe07510f7192ff3589f15e63c8cf74787ab265223c7b8a57f9ae33151ae1a70b40d8e558d70c669c7d3e42cc70c547cf6ff7b90b11a57d1c9bcee1b21)
(br 78
(br 138
(k 7 12 0x13b48c879ff530831192baccd315e8f98dfe81cbc1a6bd91a5e6792734e8e1eb2746576f92a2908830bb20d0aa9a5e5528e979ea63938858c9a69f0bb27e5e1ee29a2e861763dd074386893a8e833249f358c728ef75988b24e9f21f03292a9bd44dc7659abd1f0b)
(br 129
(k 7 9 0xcf3fc794344752faac9c4be4e2025da1e652c298af6172d24e7fa5e25f4b43e17210a7a18a78690f21f1d67847c3d3791849eaa91c7410cee1bcc71fa35fe2468f1acb39792718f2f1ff4310659cde1751)
(k 7 11 0x33cab21e86a7c3b97a6989f598299dd570b0fe2cd1a3fe3243cff6986b93ed310659c8616850e214c6344d7221a97a7c86b3c3b93f0b10d5ebfd0621a14dae4354a7713e6bbd55610f0b3fc9f69c9c978658589f2464fc04ff25b0b42859c4ca191f0f13e59c2dea18d5ebb)))
(br 66
(k 6 11 0x80a3221e93d4e16810651ec6b93ed385b1c142d37f82aa5f271fe97a6c2cd8f0b34e629493731cf72a6ff8cc5442e1a18c9b2a6a3a32bb7f8f740cff0a659c2d8f21)
(k 7 10 0x10321681b1c35ea622685b5d5663aec6390b8684fb4e4e42cc781881b1c87c345095e81bfd7640c7fb4c3ddfe52e1abb36c8434d4231e562463fea64865e40cb385abe1e28e85c3c8cbfc57cbc7a9432711e3dbdd761ee4da847fa5f0315649ea6f5136818573dcc6af09f7fb4cf315))))))
(br 84
(br 53
(k 6 10 0x939ee8324e63841bfd0b48d0f01216d721608d4ea1dfec90f7528ff3dcc648cff42d0e9f064d5d277f85564f01819eecf)
(br 42
(k 6 10 0x405030ee7bbfc15cf741a026bcec40503978d7103a8c064650481a0dfe404d785a1c3d64613a777f923282a4a3eff0f5a8c2d0e9f057d46161ddfe7a91d43c93aee06ab1fe4ed1f8088ebc606cf)
(k 7 11 0x2932723e93c047ba4e8fc347ac2c3de46295fe47e5221691a74af2b6d34388b2bd570f0c97fa167b8a557a3e7ac5431d67919fe49c80cdd561e32767c0c4f84f94564bfc52c2d0e15eff42ca0a3b03558f70f15dc0d9e1fe7ba4f0d42c8e9fe2ed5667c0c24f414f90b2759315246858ff94c3c7f73)))
(br 120
(k 7 11 0xa52851f2762ccd38fc040a17cb3d3b93c344393e2ae8561c3c618ab8f993a759f0308fd150f13b8aa1e8fa1ece27ca199cbb16661abcd30ee3199e649334f94361a76ae2bca13245786310ac34e9a6a5186cf9b8ab1869f34c6487723a7c98d4a285862151f4fa764eff)
(br 102
(k 7 9 0x25e4646991c045252991c0c34e92314d39486b3de32ff0c622487878429eb2347e022e4a4a32877fa7c4652940431a53035291d0ceff43d42c30f249d0f47e024dca991a919e42bae60611a1dd03629e481aedfeab)
(br 138
(k 7 11 0x27c55abc0e69f3c95e30da642a842a8854f8d35086ba6f0b0f2c357a544652942842b5c9f6383e5ae6157a949788718cf991840cc70f7f84b1bc8785854cf931bfd0b648c917664d4d2f206a9942f967887d5c87a5664cdd276190b47c3ca3264a145c8873cbd53e9d)
(k 7 10 0x21cc327c43d7681aac4f9866791980a0614b3b13e8785a14698f99391f809591e4b911a57942f986891a5e871eaa4a7c2864ec3879232527cbfc93b3c248f2c3818618c343c3c9198667c0c2e53e0dea59d9272ecac9f30343c2e5a25e4fc3c43c2c465fe7312f859fe67aec3fcee42dea42ccf30d43271fe9199e618f230ccf5cc0ea29d)))))))
(br 76
(br 79
(br 122
(k 5 9 0x22a85172cd2a480a3a98834e1e85d250196a2a2b6a1c3e429d)
(k 7 12 0x78c7c3c64209da4c74a4c842e5494e90b2d7dc3c4b4519a7218fc2c4e85ed149ab35f21a68fc752d78c4c42d9a3ede28f897334a928478c7cea17651bc487a167fb352a31c87bc457692ff42c64176959684bcb47726abd4e89509d51c7c2a93abd788a2c7d5247cc73fca68519a4559abc42cc9b8fd14638aa44d1fa2cb50b0117a2f5f22e4951312cdfe851fe78a86320d350bc62613a2e4a38cbe63f15))
(br 145
(k 7 13 0xa332cd4a5262bd23a8cabc8ec0c40e622bd038ed147da0647dfe13a818ff57c76023fc7fabc639ff5d8caa423e50d263a17685c0e622851f8cb34275f640d0f42dea42cfb47df211f63a14a8a9242ec21bc635ea76032d2862f4af28626286568f91f1fea12be33152060ee5797b0109795c0c50e1e52602f54e8075429edae2158b01638bd40cb38a29e4d362d25ff21)
(br 68
(k 7 13 0x1f3132530f1ff1d1ff01044e4ea51960685a021f70f2170142cb44050342cca7f90140d0b31c26d5eff42869bfd0b093d14ca4b54b034ec84819134adf29090b98c5489890c3df68183ed166320cd37f9212ab3185b3443c2bcf71314287c54ffa190144c81cc64e21e80a8e6a26aaac0531858949ae95c4da6f1)
(br 46
(k 7 12 0x4ae523fe3a8cd545e95f3513115e2ac76ab030ff8e90f44d5d948ff0637fd7632a91551728e99419606f54e889a1f294647ac050b2d12987931466160c71d465fecd08fc652d1ff1d4a91d4c44ac66ca15eff1a68089b81c7c4ae530f42c4187515d2b19aa8ff23f010bd80c3c8fc2e6af10ff146cf3389b51c40d3641967372b885c658e2064b2330b057c64f587a565dbe50f15)
(br 178
(k 7 11 0x1e210a9d12a42bc632fb042a76329089bc85ea10b192331378c3c26f2b909378a854aec89a8d9f0318e28d039693747d134652142881b1d521032aa541ed5251a15e30124222b3710ad71ae5db1e32214a9808c92ec51c05e30b12187898c4df626f214c6064c46bc656122b3785885c557217719257036387b34c9fc4c47626216330f2428ea63030bb8cc2de231)
(k 7 10 0x3268b294b4649ae294c512f4595c843c6421931f96c2c3c462ca535959217ac3c788f19883161f5d19345949293c65b131fe43e5a2167fd752a31c2156669bfd8a1f685a7469bfc57a3ef19ac64699663c54295887992bd286268f91f4ac4dcc606325eb15))))))
(br 103
(k 6 9 0xbaa12f4851e223e89c554244d7af92423e53a8985e93ef9252c98abd447e42102316532d42952214bd0a5b393f1f78c0421602216262a44699cc94063f03)
(br 94
(k 7 10 0x113078c4c214aefb3d8fb61c3c8581c5063cc55f21c485c7c7cc4de225b0b23f155ca7c408de0c589bc5153d87113a78c2d3ec924212d4aae59a2430b13e5ccd4aac9d3a1357dc3d1312735c2c1dc9f968b99ac7c3486952b15e301)
(k 7 11 0x8c9f31d4043ed1f8088ca151f6b8fb1e301a68fb43c78953010a2c7e037b2267da0289949eca3a0243c93c06770b0f125cd711378d34214f12a6023c4a97dca4f6c908fca6061f68fc0d921c485878c5206fb47c1e2669de321e490952669de3f4d80b0c47df67a8fb3d44665a8f9ea2a51942c047d8a922a7aae61629485216216329d10aa9808fe9a9f)))))))))))
(br 103
(br 125
(br 123
(br 84
(k 7 11 0x3f4d51732f236608c36aa846185cce5fa22c53252c3a189f1728b2a69326ac38d9214665e4dc94c4cf6af08a9eca6454e61ab151ab0d49cec18b216085cc4d1917264c55fa44c50c55ab490a4c3d8618e3dd943f692133b6954b99cb54a4c54f2254a1c5461b554311)
(br 126
(br 87
(k 6 9 0xa2aa69bcd4569ae215931b25e324bb90a73171964a972274c72e5060c79cd14f228aad35ccb1127646c2e67323a18c72468b54e6f15054d234391a663165f19)
(k 7 10 0x3243253b130774ed2446646254348fb498ba26117a4a2299242c926297c653abb17a4c44fc44ca45d1346463937114a93146d1704b9953f116a937277318aae4276424d4cb8da2e4ed39277318aa32263150992e4a2264b9329673cd1622ad))
(br 96
(k 6 9 0x46aee2626e1f2904dc3d0a39a7225e9b23577211aa56976908d5314511aa629e48d9c8a1106a5356530d09927cf21069f328855094309e266db2f1ec1ed0a6a9e46aa853711)
(br 138
(k 7 10 0x2f41aabb2e44b93ead3c99271064a149932d5e32cd55c863a0c65106619e4a127298b255a7f17a4c45d97a5cd0e2226311222792855a2922665a13b493caec3ca5a49ae5aa9b15e2a739041d0d5f355699719)
(br 78
(k 6 10 0x8bb54176cb86cc44b63645d966aca42e4ca508f25d8b9968892e4791772d4dc442bc4daf63630cbd2ee2228697aed963255b2115a6585da651132e5b19)
(k 7 12 0xbd2ec2ed3265abc32c99578c732d764e42f66aa285562a5ca2aec9ca761364ad0e22c75686aae465abc659aabb969e42bcbb888af9a98a18a31592af22265aec46863a6c50b14f227c9331d92ad908bb07988ab41ed3630c7b62abe72851ea8b82edab0f1ab13968bb2b41868557864cd44c992c55ec6ca9a2e2be36cb90857a644e53557ab4528ad9ab2e3291))))))
(br 151
(br 84
(br 97
(k 5 7 0x85788714ddaa772327e945889e211f95c643cc45aa8704e9c5fa274870ee299e5aa97)
(k 7 12 0x23a80bc4ee6babc43c44578875d9171dd37130855791113d2b4d8d711a775d80ba9d3babc78b14b93d94c8c8d52e4bb0853bb06923548da5c4d92eb98f87708b4bae44e90ebb8898c3d8469dc789aa875d8629ed2f0306b2b45684f6091e2e09ec12ec4793ac93b8c92b50e236d514a6aae52e0d55cc651123257a45ae93))
(br 87
(br 126
(k 7 11 0x4e4c91195da744064641841a460661bc45251f465e2870c95d877819263c5071713e30c80a04adbc4aaa74ee56e3e20c418a69d10661bc41ed062647b29ae6ce970f64d89b101899eca64989744d1741cdc2869a90a992749b298f110278b152626c78cd478a1506d7)
(k 7 10 0x1dc7896490a22851e33512643d0661a273715a24e6b17095274a54b830d2a52a4448a755a12a45d3acb07b29a645c87720c7b4eab4ab190c94450a15c91926f14c8b92755a45d829b1926b92324e021033926f215689ba2c9b24c8b8479ba0d82c5))
(br 93
(k 7 13 0x49c5c428b92f4557e9492f4cb7894535465bc4f22343e8ca992f45c89978a54850794c97244d22d59686a90a790639699444cb99691765a35829f0aa11b39428b917a81d45fa21545484f223d82ad25a60a8a32c4ca55e2a10793b865a92719a88797289cb4478ef0311794a42cb46856c3c15cbb1722f114d84f8ef4925aa4c5d0312f117e92d28426d0e4b9ae931fa5692d6a9dc8bb2e329d)
(br 96
(k 6 9 0x18a09f139b8ad3f4c58ba4c429e27e9132ba42d0c65a5a8fa343bbf68e1ea930fe833f62e9f02798c27a0cae44c8fa22ad1024e9e2bd3b84f0c75344e2e9b)
(br 86
(k 6 8 0x26a62c6c1971b909e447a361ac952228197a795cbf430e3e1e51b658c581849c6e4240c8fa0723173397ea443f6628884db26420938b9ae6105565a5e329d)
(k 7 12 0x25a9709b8d9fa1369932c4abf5e226cc512a255e2fd4b93526c0aa834c82ad562264bf53abd1ea3d65a2ba2e0b66acb5ae3549695d362228cb549b0cb4a9aa7a8993565a911362666a264cb8cbc42f48d126d53587126cd53c91f26d2afd4b88bb2c659fa6122e5ea3e65a5a988d78cbc5031458887eaf4cb4aa5d3ab9))))))
(br 137
(br 96
(k 7 11 0x22291cfc284f512941c0d5644446c75314f84198498a14a92ec4188d4e9aa9b23e529294c5aa7aaacef4704f2a5564755e0969ea8327a6cae09eab2bc7a9aa9b07b3e4d54da146aaa4ef370cb3d6a212948d358a156c509f88b55fb17)
(br 101
(k 6 10 0x22eb908b99d5a9302b4c74b8b83266263a388bab4bd49a74405475c94b47d470f2a89fb3756a5c7e84d4e2469fa93a584fc544fbf49da3aec28afd8b864bf66eaf)
(br 126
(k 6 10 0x48b2464ab44f89f4b8c94eaf4339ae0ae9b24d3a45c80cdc98a23474bae435cc9354b93c8c94ea36a91ae0f7678f9538b857193531eca9a02a4c766eaf06722298a768ebb)
(k 7 10 0x1769d2f4438ef032463b8909edae20c7b9babc4b8912749b9af152a49aa6ea3a3e97568c513e26cc54baf4af42c6c4855e4fd2d5d90a22ebb51d3a50cb91ed531111b5492d22e6baa5724b44e99c9f88721e774e90f96d0d76d5))))
(br 144
(br 101
(k 6 9 0x4e95e4d53b59d2f1f14a30cfd5784ea4caf26a1e4697ea5d5b3715a0fd8e91aad4b85692f535d95e0c649d4d3f17)
(br 141
(k 7 12 0x9ba6c9b92e26e6babcc745891cdc9bb5ca9c5c88a5a8fb1d362652d25a88c744de6a629ec60a3e8d12d4451f63a55565318288a3e26e975e98c47d8a47d820ada9a5c4d5ae9f5e9cc56e3e25b538ba6e9323e0ef3f0ee1dd5a4ac7d8e4d66ec3)
(br 126
(k 6 9 0x111097559e230d8f1f1066382ad8a8ad4ca6106af2b4256a6ab33c5c4998e4b847602649dc93558910a65722a694747b5791f09739cec8e8578ad955b37)
(k 7 13 0x11f40c31e3e6707331cc38fa06791273f0a215c9f30c9b9ecf21263dcdd92af17a35e1e08357cee6f4313615a52b1d176283ca14a5052a4c779b9378b84fa14a563aa447e6e8b90363a3415a57b1c3daacf22061cc678faad1ac59c90f1ea878f52b2b69e47a93e3b37a1b044cca63d8c3186531ed5227c7b12a50b0c6bc3e8711))))
(br 74
(br 126
(k 7 13 0xa92acbb31e071d2671510a63a7b230cb9ec6c31e228dcfc9695e4b53d8d85797a2bd97678acdc5c95a19d562f4b94e8c321d5221c8ecdd5e5dd670cbb3c8c8e8cb1d68f0311b3a853b3b0d2e40c819cc27e5a9aa620f6792be72c363c7c32e064989dc745d9525c922d554c6a8ad2be3b37c883c66a9ea6e93bb8ac996ad2b2b92ec6589facaf4e6206c727a9c93d4665abb2a51b17)
(br 141
(k 6 8 0xcb19257a148b8c5a38d72466f2d1725e93757bc42be3a8c8c388aa4578af23ecb1ab2d488628c59cabd0a2f4af78842abc64a331f445533d)
(br 136
(k 5 8 0xad2bc4d98e13ac743d178ccb41ed431e5371518ea38c38786ba867e1ecab18e6a9e67252e2aa9)
(k 7 11 0x2a31d0ff57c645e90a988af8cc540f291186a98f8a9498b947cc7818793250a14c832869b9e48b98f1957ce44e63a8b8a5cdc3e4b94e6cf35067a3a6f438a8123539cc5e32cb18a548c73fc54a3e2a5ff398e89d3c45dcb42ecee314a98190a65ce62e1772d1564b5865dca421e062ecee30c96aedea42ce61e2e4c72ec4b576f12869c91f45eea458ad10e4e4eec39faa424c779fa5a2eccba5a7632d5))))
(br 67
(k 7 11 0x4651503cc063e868ff276c78c8834de2b3911546486a32c511f9a90f24652c35490d46441a6f15568a94551943d76d523240438a6e4d53980ab4564f24eaa461abe3efd0792032d42a2a17c834e827e8abd23e31e7e4e89fb1cf2ad7e84e48fd14f2c70a14291f1432b6ab0d53112228a9fe15a57c566e1fabd1fa454fd489194eab47eabe3ecb)
(br 60
(br 158
(k 7 11 0x19688a369f07ac5d8245daa26b17658cb50aec7e9763552243d1f23e3148d3bd1d170779ccdd82ab0c57e99626e753d420e2e46e6ec5608c13f48db150aaf04d98a859c88f26c751374da144db158246c3890627d971747d377eab46b88d27c7b23c4766e8bb06721ae9babd1f8d91946d177e87511e858891722d5b52427e2e4b9c47ecddaaa9)
(k 7 13 0x47c61c648fb042e65a98a2a8ca3efd0975c8c363c4481a3e11a62ce582274ad2e5aa8891747dfa6706bc653757a068f91d60871232ad22a8cae5aa4dc9bc751912f1f7e843d729723ec7889ec46511639ae45457c766f431aa263471353f52f378aa320ad7ea5e3e12d4fbf43565a9cc642e53e6acd62ecb))
(k 6 8 0x48cff47c8fa5cd71394b68623e9f25d961529f0bd65a5e374711b272cb48848abc6591e8d922ad7e888c6d5317))))))))
(br 120
(br 101
(br 134
(k 6 10 0x1772b47c13e9d5ec9c09f46ae4bd2a8af3a8bd1f2c11358dabd0b3d09ba755e2144ca757b2108d9191d12e9f8f832b044f86941af64ea3)
(br 128
(k 6 8 0x1671f425e3ebd11f23e9f3c92726c4d4d69797ae45e827d0a871358f9e582a728a9a91f2ce81cbcea0c71f42abc5391b10e4bcbc5ec9c5ec7cca2368faf50aa3)
(k 7 11 0x12f15f1f24e324b98d88eabc27d73278c87c848be546bd2e4b38c6af0b63cd2e91a7e3efd22a2548c9254652a9d5c9234ad76274bd3054e107150a18dcf5210c71f09b90f4b3a9214e85da3b2320d2b1957bfc908bb5088d49d4e4ad432872f49e4a25c24e954899247582a324e4e5fa49c4ebf582a724629c87a39474babe3f03)))
(br 107
(br 93
(k 5 9 0x10d0834953249546254a36aa1a20d21106950d2a313b51c65fb1715e928a15192b24a4aabdab0f)
(br 92
(k 6 9 0x46d2f057c050f97a648da3e86bcc8a91f26b1b9e87989d41a7c41abc8ca2e24b172ab1932a2a9397857c6c49c5c4b95e58d562a49d49c7d2afd)
(k 7 13 0xa324b0f12b0109d928a38fbf449492a8e1e264a3808a30c651c6c1ad2651c7dfaaf25e4c5254e54648410a7320d4e254975589522c8357b54484878c8912149aaa71b92a8e1e0a72a50b1b14b4bd52f312154e3625eaf2161e8fa8e0215257c6cf31269d91b8f95ea38691f28c8f9478da2ea714628e3624ca38babc46e4a55ca71a47d146918caa5fac5)))
(br 143
(br 81
(k 7 11 0x4dabc1a6026492245d360ce579ec8710e690ce4e4f23ccd28d22e81a454ec509f24ef938897245fa1a4f91f234b147cbf54e080a1592970fd43d936745d36bd10d43c9e475010e26b1433289362a9e0619e2e2ae32a3d3ec1)
(br 77
(k 7 13 0xc717a5492d1e58e25480cbd5e992423fe7a97c6c2bdfed5048a9ca96297a27a9297a9125c9d13e955c88ba9d4327a0ba4ad765f235781d4f34b22e97d8c1d4f2649574315d97879a5c8d8efd1f23563a48e1e52d2f8084294a9308d2f5fb3325f234fb0426aa29e51b5483592a972757a4949527a4aa444aa5c97a757227c86d9ca143d82f3)
(br 53
(k 7 12 0x1ec9327cf2fd09327cf2d50fd4f879c9c4a94efd4baf48092316dfa53858d3efd63880c944993efd25ef35491b09ec6492f327a4abf52eb90a5129476067fa1a80aa52610a529c44050a404eaa90d51d5264cbf54e434979e691c053ec11aa8c899304d55489727a9f9639791731e764852fada4dfaaf)
(br 83
(k 7 12 0x428c5489cc7e9aa79a4cac956399260eaa94d4c56092340cc509ed1d1d819ec9e91d23a7ba59cc476b629a4dfa304c524273242ac9ede67913a126d50f2f3629011033abcca18758190f799ec809e69360a1c549aa0d2754049f0e6498f71d7e84e92efd5e9011271b0e651cf67cbf4245fe245fa1227387b5454bcd8a95)
(k 7 10 0x1aa950957e9e63f57a296fd60a7c4a93e43d0d12121e8703579ec7e89d4644bc954ebf572315821e49d29652ee6c146d52930557e8c16291b50d576a86498afd28650e06d5908878c528f4381b54548af5c9014758efd4aaac0f28da4c0e69f43b0424d2a40c9397b1d52274818e645475499e44b8e649a557252449a063aae44ba55568f)))))
(br 149
(br 83
(k 7 10 0x60c8c86bcc87b0c6190f6098b491e66187510d799e5723cd1746d0d628ff45c7c98b0d60a4c4e91a3ccd55490d6088dbfd0f4358aa110f24cc342901435e6061cd50f0f10b0d60af44748ec9c86d1de61ecaca3b2724aa93158303)
(k 7 11 0x4bc4baf44e8bd2850397aec8789340d76d510d5e8ff43572f314a45d0f3398e27ca52850d43b044dd2f799aa434d5638a14b4d55d972524a510f97c5c80a1ac721d8246cf322e24697c3d0ec15ea6c868d531c31d26b9106919aabb4a8b911b80a1a81aa67a2370109292aa963c0e5e8f))
(br 155
(br 83
(k 6 9 0x3f51b3cc23a8dc0582247017e8c510a62c04b2c35e67911943460c06467f861b5441986c1878b3aa48b30cc179a1c3f4ea1cd2246e0208b87a36c52f5e695)
(k 7 11 0x7724d2ab90f38c93d7fa1a2372f80aa44a90f979422f4c33054a43c7f9f23fd0f8cb544be2e243434be46fd57a0c3f4d525ef312fabc6c80b1c2154b4be02c1548ab9d5250ea792557246d0d5e8a8a32fd43c2871b428a1435326ac846a885182c580a1a791326aa555e9b))
(br 161
(k 7 11 0x2467731d15404b390e2bd8eff0bdb3892b04f326a91a3a92d5cef0f20286a3624701978a921a8508386a864e1533d7f8bb152c7436068f11d80a1a4345e917010bd80cfe364344761aa10a386af64e2bc954045095f197f9010a560c748ec36063044d53d60c8d1b0c551c8443a4213910b5938af4c551c3430d422649cb555f190349aac128e48b0d0e3552a30c468d2c551c961ea7)
(k 6 9 0x7fc6c51c5c28d8b0f22e3f4d546ca495f393cdfe146c587c64938c5216363ce4249c41c5c9cc3d470d)))))))
(br 100
(br 126
(br 137
(br 98
(k 5 7 0xa32a426d030f697408a925e36af1324495e26d522252eab)
(br 107
(k 6 9 0xa31494ea4c4f92ebd23625ca9107154e9151ec839babc2752627d5e155154bae412693a74a92464a25c9d2a47ca466a2bc9327e2aab)
(br 62
(k 6 9 0x1378e8bb2aca3a6e7b196027cd144e972558ab2ecaf3285d8c29d214a93d8ab25a9b9ec579960225c32d2eb92ac42abdf335)
(k 7 10 0x8727c48c6f32a8c57976559dc2a4af9ba6c54832cdd1b579214945797b594753a13b1549572590f7568673dd765155e3dc978d84da448aabc11b679aa5d726b11b5189b4e93712f1b07bac8651eec219737a4a755a26a92a8a9d46c5150a1ed5226e2b375784eab44ba6c2a49d3d9dd561264da74af1493e66a8aa5d731f))))
(br 143
(k 7 12 0x2745695249a06c709d569522ac559733925a12eb98a8ad8ed25013cd2c46d5a5c8ab489391ac4292e2152257578ab03dabcc6ff46d533d15e40cf34b91731c771526394c25d722a58e6b498ad236a9236af232a4a7491892c8d5248d5ac70f231d2679ae5372f07726d5218e9b18e93136a1a06575788d93a63d655a1ec4da45572104ed2c9711e48d5f3911e32c068a1bc7ca5e360f240ab48923d56a3)
(k 7 14 0xc791cbcff0569532380a321fe7bc64ee42a3c464fa12e42abd8a485191721e43a8f6a1c855e5e9647d15a4bc42c855e45c90c6d52c54d87911556a1c54bdd1f3705795b212c91e122af35859e2e6b22e8f5184bc6c23d47278088d22e7ba741653aaf2e45193aad8cb2c1065d15e6b156a38ba36152579471b8091b23624d3a1ef3746d2e24d46ad2ac979eeb92361072f7babe32d7)))
(br 101
(k 7 13 0x911369d27c24296c4dee2bf1b7c94310a8fc9e0621602a30f94047bc563623685455464551907b90bfc93c0d3aad2021eead1ee36a562a3fcf91157ca7d2212b1540c525318aa32f74eae445422a9ba8a33177c85ccb44fc9e022348128606242a17f913143197b846c4c8ac6489a629292593c0c4864a3de32ff4eaec428f94887d4e8ff3d48dc04fe1f489be5013fd3615b151157b9fe911157ba7632af)
(br 121
(k 7 11 0x1372113646c9d89a8c4a428a8d3ba7626bb113495194eae44ae361371f7f86bc6d4663889a064dc841ee43194eab41ff1f90823f214bd674dc3e4a09d97a6c47936ff8c91b09728e8b1f11f4d9af218084b9271b07b3ba7626a9)
(br 86
(k 7 12 0x8dc4c9d95e28e3f013fca1c0c45d0f7c9131433163663c050308fc6d36ff90a14a19430794dc7dfe09726ca38f94346e26797c88f08f4bcac95b5d137bc544c62a0ab158c87bcc5191254dc85fe4649ac4c8e8955cc55f244e069d11b899138c9138a91f0ef138184bc7c8f1398e9399291b4e63246d1f90a6dfe21e4de369b44c3fe422269b24ca3a2c7c8ca468f8854ed1f8da3e02a9)
(br 81
(k 7 10 0x2f49d43c3c80a3c455f28192128a8daa6031f062cb4a98185d97b2d17b15409355151540d3a15e5ea0428522ab28a81a74a9928bd12ec50bd8abe43155e26b5f5ebde371311b8091b314929ee9d5793918a54c048abd556d7)
(k 7 10 0x2ac9690a8aaec4a9767fa743581dc8691474694a94580aa45d95e54881aa52a2aca923eff23f0390893aecaf2a4f58984e522b911345536af1378abdc2bd0a136af9088f23ec754c048f8b90d62faecaf2a6270397a648f92123e2be266baa60215ed77b8d71367b89b136c780aa49288f9ae6b808c54a50122af989abd0a2e454bfc5595301027527155cbdd1f1b))))))
(br 140
(br 126
(br 85
(k 7 11 0x49b142bdfe23e4f430953e895478834043cab45652b1d62cdc0f251a4d11938629e4a38bb5c2e5aa628c307b54b142b58a6ab1e961521ed32c59083ba5c48cee47552c508daa4eec318648cee49b1c50d2330ceeaf4a83eb5d471f0772ecfa0a96aae5ae152932bd8b13)
(br 75
(k 7 11 0x13b1731f35ca5b2c6183ca75967515a2be2625e9dae5ae0d6b98f84dea6ad275971513a23b1f35d520f36bcbc27e3e07197a7dae795cb54136b930e3e1731317337079a6d7261c7cd21731308f5ccdc48c24bcd722a5871f3b91f579371726b1e68f11b5695e30cf35cc7d96950ee1e4554c93b4dd1b4888b2026bc6cf75487946c3c9ee7724d5a46c9d91d9bbfc1ed22813555ec5)
(br 65
(k 7 9 0xf251922c5276659464e91103c9a51f3b63ab41f4d74999612a3bd0d376395519695197150ee49b5d3ab914645cff2867fbdcc75681f62f131ee8bb2c7bb5d3abb17635d7213b176a9436387bd0dfe35c628956ace44e4fa6bc566eaf)
(k 7 10 0x91c6c91a96ff4dc4ee36a30354eea98f8ff28d9613a54bfd4ec303da3c34a9d520c34ac7d5ac7049b5e4a0f2ad27cf36393b47c47cd749cdd523cd55126d74eae43b86acb6263dcb91263ba7489b55ae49cf72aa47c5d96bb))))
(br 84
(br 121
(k 7 9 0x4f9dc62a9c9c8a735e965446ab1e6e12163a9cd79d89cb0e3e8d139468f7528774443dc7d2a1e4956a8776184aa3c6a9114aa9d8e97047d0dee1dca18d59ba9d86494869ef3744c87a9c4de1a47d758aa1)
(k 7 11 0x23463a5e5e991268fa8c2e45cc7d1a31cc52bd2ead2762655e5355d8fc6c46d2e44d57111768d87324d322869b0e68f91b49a345793d8da5c8aa855a30cbb4e426c77ab92b3d8a721eafa1d2c87976286af23657c7e733d14e95a3f216abfc4ad1335d260f644d2ead57a221fe4eab44a8d762a3d42f7))
(br 78
(k 7 11 0x4845dc44539721dd770f0b2ab4932bd2a6a888a546bc94579315db565a1225ca4ca5976a123e6ba26af8abe426ea1a0ca76a8a779996176d532c65c552a2851b12b61976d523ef315e56976cb90bfc35d5e2228f32d722651118f255d835d263b92550aec5692e50d766babc25ca15695350d76cb908106ad959ae9324a56a844da266babc5d95325ea9ab4b995b2e2af7)
(br 138
(k 7 11 0x9593689996bb0a68d73cb555e5da84519965792f32d76951062bccb898cb4aae4658cba88c75791f26f1312b32d2f2f8d893a5ebb25eaf25e25e89a466ecb3cab42ed32106af2edaa46c25e3e7913713741d0e9690abd5a30cad1214893741abcbb65bfc28c49a64a15d893126995c95e25e9125c26cd73c82458e4fd0d06af2855a20c4bae497aa6af1424bd534aaec2466e2a69795ab596f7)
(br 72
(k 7 12 0x8335c8fbcc5791b65862a4c79879569471f10651abc2964e8fb2d0218aa314a62cbd33010992b52646e3e13761a0c9957857a54a50d62b50e2b4a57ba3596ff0af32dee18b3b18e8dabc79a365598f1f32e021a462a3e9915a2ee7630d428fbcc52ca114283143535695357841ab4a528586cb7fc845191b32e260ca9914725176cb7c8ab1765298a316269911b62a8c5c893a3ec352b2e022ede72d)
(k 7 9 0x31c4a91b62c0432d2a629aaaf0654c84c9975331d2a255aabb095889966aae42edaa508d514e99628c331cab21e80abc799aa15eff65aed2a21ad518b310c74a90f3fdaa690f363a3e21a976587fd2d392b297579555a28c52932af12a434ff50aecdb21))))))
(br 135
(br 107
(k 7 10 0x4e49cb14429531107f4b9363dc9d5c89113639956a9629432032f2424e8aa40c9576990b9435764d8e60aba1c549ba1a55ce5f2ad15e48952122a72ac2ac48a0c799cabc908e6a96288d11aa9226f91214c93af55db5486886a16020aa4ba548d4349d1062352ad57a83d5221ea8d42ce41e5564cc84475213550d3c95650aa58aa3)
(br 83
(br 98
(k 7 10 0x28d1a0d537a8c46cd551a35223cc8da1aa33cce4518a3355422370123b393caa4272f99e829c8cf31aa834387ca0e261ea83272949aa8751b0446a060f2ab608869e486a35460f2732ac549330da18a12364a30c8fa363609113941b04a34cbd5ab21)
(br 96
(k 7 9 0x28cab2aa275371e4b250ca386a0c899035545910a818a39cc350626a7aa1abd186853c9c43da8651886a0c86a8e722750d429391351e73940a14f29b21a8fa6a21c8f9ec8b3a8ff28b0d429033cc42a2ca31464394542b0d42a9)
(k 7 11 0x2446a943889e69d17aa3143569e623ebd2730d519e44e84ec7c428a34ec34ca27461a46aa1e68d87cc3546bd1452429ccd63e13abd21686c33c9c44b879a3697428f33e53a2757222aad3ca6c4e8a321481a3e47e72910f540e429d61a348aa2279840d1a3c9ee2623e9528c46c9d8fa344465646c51642f38f9e4495e66aa8586a9)))
(br 77
(br 96
(br 123
(k 5 9 0x434f50f94bc9e4be56214f6511ea10a7ace61a79234928f5514a1c953aa1)
(k 7 11 0x2866325e8311b131ea4e61a793cc4187993e42214a98995c7a90620c7c9ea7995947170a17a92309d2adeb430f550e1a8fbce4220d230b92acff808817ad0c408f55cbccf247ca2a6b43135a1c344288d1e66af921a559422e4814bcf2f5152a4a52f3899dc4192d1ea79409133d49a9eaf94e89c9ea429e42b63e8d252a1869233cdfe87))
(k 7 11 0x1734317a0f2812a44a8f989af63685096c4cf75c95e1ee97c8d130b9435ef435d8c52ad52991ee578909a49cbe50a1332115e7bce5223dc7fa85522e450be53a4451313a1de1b4320247e2a88ae425f01a28f99c89990b14f2ad09d4350e22c4ebd50d7b92f1ef2517b1b8988725a62a36978fa8c252a15489d13aa12229ca5d7a4a50d0f24ea1b435d8f52a49d1e572f3))
(br 65
(br 137
(k 7 10 0x23a9d1f31521b212524e85ea75324555a4a47ca529d42cbc1ee995d97262c944d47b9f3435d87cabd8ad50972757a5cbcc9aa5a15f2f3ccfa515518692f1aa8d25f275084fa8ef51359792d4fc0427deaf923a7b9422e48123d2503a182bc0c6a90a81abc81aad8ac1)
(k 7 10 0x9ca5e2428aa72afa1ab4628974b4f561861cbcb5a5f3550c7c87aa4672c557b5462a864288ed0e72243435584712750a1cf761b0428516242bd2e52ef31115c887142f7608ad4442b65e889aab906acbd5ac54b8d510ec10876093aad618d52227d43488a5e2ce873de869d12e7ba85772b))
(k 7 11 0x304a926a54abc869aa47c6ac0d1a1aa8d1aaa91ea6ac9d420f33fa857a1aa872366a9e447ca5a850360a358aa30873ea1a79942bb28e92a36ab0f35488d2a4628a93152a973995718b0312154983435586ab04af1e6970a5d0c4a5aa92aa4524f5a59533560aac152469f4a19788d20490d1c276922a48d90ab4549f2d5a194914329292a979aee2677)))))
(br 145
(br 70
(br 128
(k 7 10 0x1390ad488cb1fb1f51b0c5688da72ad4881e63f3948546c51137e92f0f596c4d22b90ad95890a64b965896d9c2e59751899aebb11e5698644cd75daa4429573b887958949734713e434b9b391f2765813f279ab2e2614667226772ce869fe94a1e3e26e6ec1)
(br 144
(k 6 8 0x4bb2ca781cac18ec14dde6a185dca45da65970d06abde5a286bb13af37a8a10ee9d132ad3059713)
(k 7 13 0xc13f47e913196a360a2444d7644d22089c95434bd06bb4e8ab29cbb7e93732c47ccb4f8ab278ef1360a64488f74e8f72270d6083592b1f23e24597137eae4658c18f8cb01e53635996b98bc7dfa45cf54ac4792e538955586b29ccb51c7e07390912a5fe14653c7ccb81828ccb8fc0e967b896bd496abaa8bce2729)))
(br 80
(k 7 13 0x35ccb0a35e89f60c4c22a90bfd5a28c9125e9d5e8f513a4551ef7434ff5d87983568f2113e5dd1622f5137b493790a530d13790bfc7a88f2764a1e64fc4daaf760a6c23ca34ad139691b1223cb564248450d3729e430d40c1e6835390f1360b147f879bfe4a8a9033fc3cd4f0d44e42182c31ee79b5652226f73ce22a9)
(br 85
(k 7 13 0x444fd4dc7c7ea227a8c380d0c56901609aa1aea9888356229cc7dfb3d23e3560622b117a92d222a98091110157cdc0975ca7d1d88a021aa4d11d54a5a772be731f7ea548f8f56ba8c18a529de027a85263b01202af14360bd66e147016bc844d4c5608a325ad517612279077a1a264296a4ec17a87d31480c7c4ba4f2d0954fa3a2a4a3ae47d6ac45fb13)
(br 126
(k 6 9 0x2e48ecdc97a7a2e6224bc959c85ca22954e84aae65a4f55523b672cf3117311404f31f0c5409314e83ccd4a2c444fcc57313)
(br 84
(k 6 8 0x44c22cf7959112bc9d8fa265112b81a1a26462a8e03551aa81a2a4567244e421a5390d2ad1214e58a998091f22b2b44e2279)
(k 7 11 0x3cb2d324eaec32d32ad2e435d7656889a032f5e8f32b4d55c98c7b93d4854e4185cd9d112430d25a172914b6cf0165846e0286af486a22b96b92f13a59e5b1104eae4c613ab94fbce272713a0d5948d5444f29d5d87bc549d4e41ac7318cea795686590a569a480a224ecbd7a3cccb14aad0f2d55ca6c81a0213790c063612b3c8a74cc85aa47c5691f51829cae993cc0672c5))))))
(br 150
(br 85
(k 7 13 0xef0140c81a22809157ac9c8b9fa46e033722211e6a946f93f62e2e5018db5c2562a49cc50ef43818a324251b06021ae62a2435d12a326e27d1d35e9240cbe31602790d76aa3a4049f4758e1dd86951aa30d031aaaf11e914aae46a946244c34abe5fb1f24e3163a0c58e97693b55ea26e93b06022247d09580ae48baec2263ac5089628911ec5d922d55cb5dfb13)
(br 80
(k 7 10 0x304bd2266baec2f5ee25f1328ecb81d441136ac0d8232d170f794c4d768d1ee22ef9608f91ef155e895a22f745c7bc4d769b065c0c3d4d579c4d821e66b92b3cd96f722665c0cf95e9031aef944c81a2265a274508d89ca577271ee08ea8d1f1f44e06c5)
(br 137
(k 7 11 0x4f92a48bf4809fac50d77b89944494b2c62c6e022364eb5dfa4454903e9af2f4cd45e6bd0fa0a314c95a9bf6ce948a8a6253459266cecb444f33f53abb0831ee7a9fc8d4c88d11af73d426b2fb394d8fc05962ed01197352026b9943d89f65a55fab9)
(k 7 10 0x1150995d9731725e1372f8d88daf4b959e4f0111b80cdc3de2a2e62249c5292a5c98b1b80b5c4a8f34447cc6d7a27481b543564f115d865bdc6ac5c7bc6c2747993c45732b17232cb9938af28c9562862abc4d92946e4e28d8abd12a3cae60246c8da7c32e0632d86af0ca6a8d627cd713b03196c34aae5fa14646e4e12b1b7eaf46588192a916a84d99661a06957eae5f31f))))
(br 80
(k 7 12 0xc124a3e63a32cf390bfc79965658a918a54abdaa3043cd82d59484898a8eb05f2354f3047687473ce42c17ac4c93a2610af92b5ee49d2925223a475eb5d10b457cc4c7c8f394bdd821eef3548d51963dcff6aa0d2b4744c885276b226d52ad0c130d0a26d2e186850d261b5552f390c342f5965687c848bdcf95e87bd455ecb3f8f93dc7b9f2ad13abd4d95315)
(k 7 11 0x3548dce44e61a46e02c11398fbf44e450e7301202fd8fa2e23efd8ad2c4e5fe46e023e4f58a88ba36932bc3c92e1aea925d7224d8e4e55f1f7ea543063e30d3b8d861b05fe35c11a93b18d5246871f7e8d527280b05eb2115a6a86ba4c3cc7c54b148ea02174896babdfa40480d241ed5e278a93bc7c4749e93bd58313)))))))))
(br 107
(br 79
(br 94
(br 105
(k 7 10 0x484388832e92d2c93132c948ba2647d13ab885c7cf64953154e5efd21680bcc89a3e56851cf713222444f71f7e89096266c0493c2c494f31179aac4287910a3cce55a0f5494f3210f242ce5e70d0f64050a255253c8fd33466a147e99a42a249099a4c5257e9e6b212a9121485a1a7aa4a791123d90142b367224a8509121626fd6493912a3364a7ac8490a730110a7ac45331b)
(br 100
(k 6 9 0x2a922fd1074883ecf2ad8a89922a929e42ab398aa4a917eae4454f21ec9948892a45fa44d0122c91c950b1b10124b0b4c842cf7158381560289a4a7720c8aae5fa9d)
(br 125
(k 6 9 0x41d1b0858dc842acb983838ae637150554181cce2998da0e9d12d4c5274ccf222498d24994e947262aacbc2553273091216b3138d895227314448da273545572fd)
(k 7 10 0x4445cc1cf326b1b0899ed722e4958dbf48690d46e4f2310b3f5073d93291a840f325969272e6825653a2e47e9e59a26c1e59a799154b60f0b11ba3a3e46d1341e82fd3d85c892c4e4f4123e899e683cb439a4ea0896a4f5979a0e9d388793f55aab))))
(br 92
(br 120
(br 87
(k 6 7 0x11322e1fe6a8ca8c4be6a1d6329924a5492323e49cbe32ad11b44e8e28e9ca6aa38b87da8c9320c5362a92c4e5efd)
(k 7 13 0x1fb191257ec4c13b338c8a32a4791fc8ba764b071fa45451a969a46d0744d234c8cd15b51c7f3287f8aa8e2e12f8da27012268bbf428e5e146918bc1cee3f4b72d24a8da0e91a5e8ba3213aa39a9177e8fd2d84c9e69715a19b357996ed71f1138391944d15065296322962644e2b4d15a759790719a8f13aad28e2e4948993f8fc0495a2e44e7e8fc348ca268bbf5e693))
(br 150
(br 85
(k 6 10 0x11323ea307ed1d1f519942bd631523447dfa4b9223f55e9512225c88d1c5794648c7dfad512723602534b383a16cd)
(k 7 11 0x9d0fd5190b25d3a669944ba943cb543f5074468e495119183252a1f6656aa44255aa790954bb369a44d1112f0712afd1137b9fa83b56be631253c9074889341d3a3349320d1e6a8355f2355fac9071274ca8abed471712a578c95188fa26aa9542ab552e1bc9723446994d54884b95e654e820e168d25d9a99))
(br 125
(k 5 8 0x4647e8d58ccbd17232549199c91748e2a45c8ccbdfaaf05931dfa0e2d51d4fd1ab394555311)
(br 100
(k 6 8 0x10723224caf92a743dc9351851c5d3a3dc930f2af568af3e495a92489134c51fafbddab1524a6a86345d2612f6ac65251ee89a5f155793922735297254544e51957b54408f24e8656aa8e3efd)
(k 7 12 0x24a3a9aaa90798f8a357c5428e3e3cc3dc2e22cd13a4046a8ab236bb115489928c2352a1e64b116686323e57aae2b230f32651a41c1d60e798f392a4caf4e89c9544451b2515d569d420d1e20d46a520ed55482bd1f97d3456a0e6ad7cab8a88fa8c4b8af445072f0f397a2f2514d97c542665e25e933c95224d1f5191712f2f57b55fa1d411b2f45dfa930ab25d331f13246c459b19)))))
(br 89
(br 120
(k 7 9 0xa3842bf5e7131e610b01a3c6c4d5fa6a88d9473524ad3a393f5044e99b3579c7c44ccd7ea3625a9d10acd7989d13942b4c9aabc7ecb452da71f51c5c496964b8af46d1f51842cc52513f8bcb6262329a8d2a326a8f93f3fa159b07)
(br 105
(k 6 9 0x434a3c4d1721a275322755a47d0b7ed5c12547d3afd4362ea30f52b442bf4994ecbc9fa5e1224ed3517518fd5690b203471019c90b8c9934d25a88c5d0a25e7aa4439a7497a15331b)
(br 100
(k 5 8 0x2362b55e51bf4558998da4410758d34adc5c998da1422ef91318ac1d0a4bd1b23ea32bdfad5)
(k 7 13 0x33438a447a88d8fa744c9e62149928e4d4fda69e63f532978d87e9492660e976a83e5aa4ca744ca45572d15e236265aafd4b841abc8f91b09631d4dee974291b0d6971e6a12ad2212e852ad9a41d434fca495e18485455ab2f20e47de60ea3bab466a14d53cc2aa665e970f349a3e354f32665a8d27e968cd8faad3b19))))
(br 100
(br 85
(k 7 11 0xf22aa8c7eb4c6aaa43f66a0f70b41e4a3ed0724efd6aa74146929dd3a4050b41d2a45cfd41dab2d07eb552254a8451a263b90620e4a227073f4fa3f41f5fb130835893389c1daaaf09d9292580a0e275fa34c970f63ba755a226f9226fd6a87eab4950554853a789527e9dd471f1aa25d2a8a84ac2d0716783ce51548952f5)
(br 86
(k 7 10 0x22afb24a8a9e3071f62274708589d7dfa0af78d1c3cd7e0e631231f27b9471f8a892a3ef1838d51faf189a1c4947db55522bd3a78869abc4951357955fa9905f26b1357854a730720e92bc424ca3a588f2dbf448d1e51a0f1512f226a37eb4e924851518efd09d2bd264e54669bc63f17)
(br 87
(k 7 10 0x3f431c89c6cf19a9397aa640f19aa2a92c5d460ca3594735495329d2268387b28e3620ef120e34e8e91c6cc618c9786389b4c48ceea34c88da6c83a4c830d33b906a38ba1420e0e899071137bc8cc641c7ec4d321faa31fa454f12a60e7aa0e2ed5)
(k 6 10 0x9311ef51ead50832fa4a851524a845e0e934e92f45c96a2b070d3a3a4628e9198cd3a68a13d62f1b428a92631523224ca18abec9688524e2b0710a54bd5aab1))))
(br 99
(br 85
(k 7 11 0x1223c8d5398cd4543cb56324b515336463f5a628691b54789fa4e8f13f4f2ad2dc7c4a921255fa2ce950fb4abf44955a3ed2b213c8753555212a7b24a4aa659b111395264e2432741ce251d1f3d858cb491274a96abd426c909f4954c8791627d16283255aaaf)
(br 105
(k 7 11 0x4aa144d92a99092a6c8397a36222f724a7aa232f47901494428eb114c8f717486a4a85242f50a5909ef1179aa4404c6106858889d2547ca15322752d4444050d4667296a15e6b12323dcb18688cc2c85a2efda4925434fb578f72430b14b3c9ee4aa5efd8f92f2728abdc548f292c8622ad)
(k 7 11 0x8dc050724ef323e08388aa51b2324a499253f4855694e0d648e3ead4b89d354446468b9e68510aa922eaf41c6451cc61e43e65a18c713ca14e61e49d07bc46468ba15063f5150f295568630753c87911af788907355ea731ea48e22835488357bec2a90d494f248e3e4fc429aa794983c83a9e4e679a155a45c2552641cbc97c8d5ef1)))
(k 6 9 0x42c9b8da844e897214998dc6444d0151a227995b44ca7119429330b08942c0636d3142888f941e6a143078a8a926411f3349e227910b11f2788d0441d0b4ccb5eaab))))))
(br 85
(br 87
(br 81
(k 6 7 0x7b2248ba0c3c64a7711f7eb5496a2a789153563244d1b1f26ac5c4e5ab1f7eae42c6722727990844ce5fa1e4a39f5e2c5)
(br 106
(k 7 13 0x911fab92368f89b23caa7eaa426cc52e4a64988bc2d074b132488a11424da44ba14247d36630c57a9fa5324cf245c245770f0f687a2f0b41c841e2c5878a911b3692224cf339484488f32d8594324dfa12f2d24a96a52f183a543d92645d062a450e42969e5ea4643e9065cc541b461418f32d83ac41555d8583dd1d179088b2e62a41d520eea91424ab15e22447d23e790775489ea45925c975fb13)
(br 126
(k 7 10 0x2368ba3ec514222ea9a16c9489254c8a3c6d0b27644477a3a871f3dc84319266985c97483a3e8b92d4de162bce4ce42c858578bce51e9505ca443ca74f61f4654c85064a969159b9bc9691d78c7c54973352e8315e3472651313)
(k 7 10 0x4eac424af1a3a17130d38a89b90c446290723aa934c83b14968579ca2a8bc2d2a3148b9394ac540c71b454faa958a3c9288da0e5daa4f14a89d2a5620c6698bb85cb43b92aa90a992bc62642c7b14354c442555264c6e4299))))
(br 135
(br 136
(k 6 10 0x25cbb12e286795dc8450d76519a7150d5439724fd763d49511e4192ad558aa458d53a489923eb621e8654cadcec92cfd3d11a4c91f432c936264a38f82a8f269d241e692234799ebd562cd)
(br 106
(k 7 10 0x4f54b20e8ca7446576f1135a1c8485913246975dcb425c91314c6274a32a67e18aa31464fd925caa428caa54a74ee1635f10ea90ee9d59c7c2353a42d2242c90abb1f54a84548911767912a599435dbe65a3149aa162b9769111659d533ca36a99c81e471a1aec264973cb148da8648aa642f5)
(br 131
(k 6 9 0x96d0cb328415e6a94af4a18b1335671f0f5284775189759cec92a52274cd3d4bd9a84899af52f6724949d284f53c45ece4948bd9cb36b753)
(br 141
(k 6 8 0x19a80c2c8b89d336172d286598b315234d9a7785c7c18b1924266c9616315e2a12f4334a99e8ada86b115348e8699908952a6792a654d8aa321611ac5a9b3672f5)
(k 7 12 0x9da172117a4ed237ca17150bb5089d8fbc42a67e0952a57735172254a962c7cee055a995c1e4864ec669523cd4cae1de3ec5122549533ca5abb7a8f12f42cd2269c7d5b3905d98a79216cd1f8a117666bd51e13b1f2840ee9d5dbd546274f1334314bb66a3c5da8d02115699e45ea4421d421a659a87213ba74509638fbc55b25)))))
(br 143
(br 102
(br 81
(k 5 8 0xa99f8ce4fd172f9f47a8e24e4a9439173eb141f4812691749ae4a087ca547ca64a0aa58a77)
(k 7 12 0x27e63895234ef4312e4891ab3216244399559c9e5f23e49dc6469ce51a3e4c71423e522b313940c5d0b33bf4468b949893244de2353f152b3438b9284a0aa49d1415ca34ee12a4692e48ce4556725667ea49e4919a65892531682a926a24e4ab93882b966629633918b292729f8b1a49e47e93f45d1ab933bcc85a224748d2c4f931a7e29c7993c5c99e2e134936389693c2727ccb6175707385b4cee99))
(br 81
(k 7 11 0x142fd112569013e52a6312a90a727e9533f10e1e4bf172421354acb4d3788d31553a1045513a208aad57e8d5549dc27e8b97c9a4fd17498f109d954f67c8c96abf4a93bae445e0e8090190917142404f94a9dc83a2f5f788a11f29503bce4f29922f5f7e831a5c284388fb419fa1c43501a09aa4e4fd8e9dd52c5)
(br 99
(k 7 10 0x21a7cb54838f96acb456a0e6abc43992669bf4275f28590d25b0b6a8599267d167317e8ad22285b54195262a5662349da1bf6b2870d596a72808d37ea0e1cc9307b42c3cc75fad3aca546a8993567241cd596849c1c69c462ab103c9de160953c9230b569fa1dd113d90d03e9e5324e8734abf42763296c2dab21)
(br 84
(k 7 10 0x27ec50eab31665c9bc2830b474ea13cd35064a770ea9298a838951fb138e84392b39192fd18b21859627103ba36261f4951a677648699f44e63a791213c890c2da6776284f222d358a644fc4a9393c9deae0ef3f46caca3a7a9e49e1dd07a084f2429512e790918ba7e870fd4853a9f9dd92236952167ea2a795c8a087744927132c42835904f388daa59fa1d66d5)
(br 78
(k 6 10 0xd30befd0c278a2b1724a52d136a8d378879a870b9094b0d3acacb21125a58d5495e22a93569c4dfa770719686991264c85e6564892b2c9262f97eaf43b84b4f13b976264548123562b3)
(br 72
(k 7 11 0x485132b242e424fe26d52428992b272160f6757e90b226fd6acf496813d1264c85397988abe55a12590b2489be5fabd1011aafd9fa2e404f942c969e2117339cd437cbf52a3f5174fe26b928213ca1a96678586725e262b48593d7cbf456a350eb3)
(k 6 9 0x4cc9511099256b31b3cd1515a62bc40ee99225921ec106730b29652e731d62bf43f5a61d5e61e27ea548aac41f9111d68e41cfd1ea5cb56be7931879c84952427e9f26a98a793b88d15a872c56697)))))))
(br 71
(br 102
(k 7 12 0x4b623271119fc1c2a44edfb19454589e67ac464e4dd3f8d91b2855f0a33ccee315433f838525fb25314f51431d1359da7e8d222b18b9741eb11939372233f8d8629767783862976772627da4e2f391ea3d4afc5c50cfe2323)
(br 88
(k 5 6 0x22f2725c6aaec12717519771511515622455eaa9)
(k 7 12 0x45d8aa91079fa2ebb11754888c8d175d87eb546a9eac927e4b62ebb0f54b6163d61a46d177eb14f33d0a93b926244d313949aa59225c24ca183aa58a27e4562e93087235da5424e9f95cee4fc1e6828ac9d17498a13d42a67e7a95c4651593a2e93648404fd4b67e5713954bd445dfa56e0ea10792a67e27ea9a83074650d93a2e93628549dca10a94b67f070779ac9c9a9267a92350c5d76a3)))
(br 159
(br 47
(br 136
(k 5 9 0x464639772724a69c84254d55187da558efd0ea4a9073ed191551d146b96aaa448d2a4664acd)
(br 126
(k 6 11 0x9d9e68b92d1473b3ccae31666324b93149d1d499946a4913ab90744e82a9a39dc6a84ec947514648952d564851cc454c74b2b358aa123228e0e26b5f3ce26334ad8ba4c3e62e3e47926248a2626bd)
(k 7 11 0x10d22e2332148e0224df6a313215a51c5d137c8a3a46a380c9428e0250c6c44df23c49d2a446552a121a8ca4df6d5062c4d264765a5e84893abd86bcc5d926235421c48d2f6721e727464c514679a275f9685da1c7994249a545dc4de22749c9c48d3147523262a84bd6688d474d51474107e932855307)))
(k 6 10 0xbd3342455a6a9471711318b214655a2f636284a96abec5d9525ec34284bd8d843992a12f4a3a5a5ebce26152669dc6299aa12f62efd2427e8bb2e552464fd3ec15e261525792bcd9b11))
(k 7 10 0x18f1d49849c66a7270a14c8ce2f52d265125051d2ec4c33c5c17a8b89845c4e823f5394b41330163c9c509eb178ebcca98950c566a863a28f2d588cd2f4ae0f298d2cb112d4d52e3f6631349c1c8ba2644c899074358e2551345c9d2649cfb1e717059bf53a54c4c96a63075092725b0725a90c5dead5))))))
(br 121
(br 89
(br 120
(k 7 9 0x121096a350a22dab133349d8d54de268ba0e25b1712d5292d6ac4ebe7f11a7e8469fa9110ea92788d22666a94549428712b2a50e668a989a4cff3f1261fe262349faa50e6686a94b2114a4e9531314acd2d8a1a82356429d334de11a8523a2650a4e91a66cd47eb552f1f)
(br 100
(k 7 11 0x2366a8b13dc92a17394858e8505cc65254b60e31c3d65e7bce52185a449fa3e7a8809fc7a95c90a266f8d88bcfd1b21721232f76389ca430b41daaa9122234ca152518fc5e95c6f25e978d8f71193b9261f45542cbd8e244a323e975c815c6b24e5f1927ea59531311b4bc7daafd)
(br 140
(k 7 12 0x12105d4e8a96ac4c42939458a3244a9a89654e9ee2742754a91968488fd4e86f54a4c7b9393f6ae85058b1d0a4e813cae9948cb51a1266abf419c6f4e9530b106214bef7508b1214215fad52020d6d57ea4c215faf74bcbc46d2d3dd224b55d4e9521533750896a1ca49639b972f72b2a4939aaa644b49d42ac4869397eb552f1f)
(k 6 9 0x12f0fd97a64b126a236997e99458b1c1bc4692d329d354908cd85842a24a92642eb55fa3f52912e3f63e3f8df1b274428977eb565aa1))))
(br 99
(br 88
(k 6 10 0x5493a42a3c23e22054d452642a3e328d0852032f8c90712bafa331196a5c24c42a3e322172d7a92180b248c8932161a80895a5a9fa1622d3)
(k 7 11 0x69a14fd11749bc4648f1528256fd979ee9d07bc65fac93c526b921a34cc99083b9314ae22d32425264a8cb25fa25f07215e2ad1324688f3d5923d441c7bc367688a6441e767ab25061bd2f276435ea88a3da61e4f70ee4b9072f0834e8f24ddee8f1253c92a465eec910141d0d9f90141c6290b0d3cbc41ae5e24b0b25488bdd2f47b4d26a9))
(br 83
(k 6 10 0x10b1923e4350ad30f74794247da6a91aa1ab195093b0973724da6fd119509174983ca4ca928cd38fbc4548fd4441d4d5548d57ea4c9c9fb1f8c91711749c7de2b912ebd)
(br 81
(k 7 10 0x41c69a328991b3c63efd097c64c9788a1126f12528d869789136ab2486b4d52c510d6988bc6cd59695241c90c059241d1347d1b2372311f80b4d9ab120286a228f8a91aafd13b9793a838c91f25e8fa9446513978978fa4de227480bc444e6a4bc83929aa8fbf592b9)
(k 7 11 0x6b97c6480a2286af48fa022161ab1216868f18f92a34d9a4048dbf65e465ee1a6fd3c423d2f2cb1f7eb255a2a2a92748088f3d622cd589114347e93a42d1166a848da028893986b4c3f6364eb257a9b)))))
(br 73
(br 151
(br 105
(k 6 11 0x8ba8dfa7d9ee1e2fd62ab48a85f454cd4093ab111540a524eaf431840be49b9e2fd2524e9e24e50256bee2eaf2161ea7120c92a3e2242d1158841c448fbf55ec7)
(br 125
(k 7 12 0x2b4b12f4354f16289d13f4b63289b556225454a9489a2f350798cb5572a30b97e99a7883699b65a8847a345095ac52a67e23cb92caf123a88b54f21748cd953a444194c57893a5c9116aa5e5a172196a719445eebb18a2e4a92524091378b15162f47e8919c8814289ca45e2c52a62eaf)
(br 120
(k 7 12 0x11f176578bb2449d2bd5b1715f130796391744c52d464bb155a293254ac2a49d37c4d761945692a9a85d92c5d1315a4ec55724dc8bc7c628c68bc4d5efd1722bcc78f8bb1faaf89c0425d8a25d720f2a96381753a54a0c9ca5d7618b4b2a63ca5d5f07)
(br 100
(k 7 12 0x10111b0724f0b172639aa35459b1d0aae91318f074bcb42bcc78585995e912322ccaf63a160f39146122d585c848582558f3983921809197baa4354855998e1728b31cb38c86d2cca33890b4d89cc1c9cbd49ba56f754c5425d022bd3a22eaf10e7bace6e2cc8f83aaa626af6a8972148d08342abc20cd6b28792be72525375b5eea963848c5c274af28e6a6524e31ca3a5c944ec5451b5572fd)
(br 140
(br 75
(k 6 10 0x4545791c07963973394c8b951c045c8af9cbf4a486acb4fd17315b283cb1c3cae6730707eace6e4ac8aacd022ec7ea2ab34e895c5572f7)
(k 7 12 0x13b0c7122b99ca5a17cb97b88f808c71aab32e5fb5f0bb4087eacd3a1fb25639256a845eaafd355734b1ee09d378beb37ecdc28ccd2a58a13b6522a92bdd7619b372041ee5f1dd5a9d22a54b5566a11292e4329ab393dd762a49d13afd13a4e4f7295229913a851073f5154eb556641c83cec83d8c41cf7589528f63862b1c54a3c63a144e972fd0b38a8fd1731540b555e83))
(k 6 8 0x44463a22172fd8fc044e9aa147353557218a9aa92b163c1c4e972274a498b9aae60e7ec4c3563e898d520ec53f52e3344555a6a854c9515152d57eace6ea1))))))
(br 139
(br 131
(k 7 9 0x25a0e72d4e8c72e5fa47c6f2bd2319152968737e8b152e2a11558b1c54ebe2e696a314645562af9cb2413ab12e4fe4788f4fd7612b1d22ab122aa93155efb0fe578af9fc48cfc94a72afa993b2971f4b51af1)
(br 126
(k 7 14 0x19b3f25a4e8c73cc7c3c626af0b32ede25c98e47d3a1bcd60f24ec7c7f4089d569135794c4095a19ab331e7e204bd192335e2b3078a9d1ab909ca45e269ab63e25478c4d5e670b98c8b9649132bc4b6971f7884b6969dbc4b923aaf7d8ad13b78abda6a3032c64fbac8a129e7a1431914ef13ed9a8f)
(k 7 11 0x671f6af21ad30f23155e698c532457b4df234c8f0ca69cfc1958aaf7da8c2969923ca3868a113a5495ec915ed309d508af649a6ad23e1634c28d9269c5447cb489a96698af56939478af34d46f17cc948c8479e52d17b3f152af7d8cd28da711)))
(br 133
(k 6 10 0x2cc2c66e83b24d31a622a54962c91274ed2554b4d8e8f00df3b63c1c2064a899623f5ef37648fd69abc1aa4b5214ea8496b2566242c92227eb4d8f1f)
(br 131
(k 7 11 0x23c5c8b163a5c2a58e578bb3550e314b95183cb546aa7431d0b390af6a8851065c9e58f2d17259857a0d8f1558c64478654548f4fd7257bec2a5624a49d2e48f5186f578b92a495152f72729695f8aac58ec918e578bb438bb2bd2a47c8f2bd46f1)
(k 7 12 0xd51a7113f48ca023c61aa30a6455467f1bc4e466946fd8ca2a4b41ab398c9e622869112b5a68f0c52c4b9172fd18a589155cb554657bec3ed2b8a8d33ee22f72222cdfa0d57ec646a8b3274d57eb246a89d7e8fd57bc4a63146aa231934c5798efd3d8fd22a2e5fac90c5274eef134d471f)))))
(br 133
(br 105
(k 7 9 0x87a3e992c49792f25e0d72f43aa51e53b1c5894a438bd7e84891b1f4bd5a0778dc846f43c3788522242b1d0f2f4cacc5e94a4788da5e6b4c8649ac48bf459a64de2848f26e9924a9bd4c4c8912757a7714a589394cb1cf6af)
(br 100
(k 7 9 0x569627b08556a2c23ec73d96247c9911f6a9bd525ea6c484863784cc4d16484bd2644893a5e933133d88511e5c8ee7b08b3a9398bb5506af0fd4882be6e75548af0af9ba44a94c8429aaa109cbf55e42a642658e1ea9927a858d88ac5c4849e996aaa4deb3)
(br 80
(k 6 9 0x24246d9a7eb14bd1623349d5ea6c9096224296a0c909edaaaf1fa2c51e4eaec2a6367e9322149d2a5aa3f445b550eb3)
(k 7 12 0xbb04eb55762144ea644eb55672f14a29a6f13b0713b2f45daaaf176132bb9784db1e3e2149d106a918e14c4e9aa835d8245332d26e4b55737a15672f0cd4d89d10a4c9ab2d59c7e328d1162f536264264f2d55d86aaec3ca369b918b12f4315325ea9c12d3c97b25a9a86494a9cf5436aaece626e5ca64334f71118a45d5e2333b52c2329d3bd0d76d5418ad08d54b545489d2a5322748ca42a96a9bd670f))))
(br 139
(br 67
(br 106
(k 7 11 0x789f664aa42a506a70fb3c55a485393f52d0a7a4a3e9da5af162a8c6491a3987aaa506c72769692d11f3b41a1e4b488a5a3d506a4a8d137d841cec51cb5e2bb192132fd7890f3c5764852d45450992fd14b8fa1ef15189d9427ad4478cfd52b3)
(br 88
(k 5 9 0x8511f86a8c10a8f27469b1df27acbc464fb34d8e86c444552d4653a4661b07)
(k 7 12 0xb32ec9699a7e9e269dac5da232314659907146fd56b2434dfa83af47da1a3d64a8889d9f678a5abb27e9692d4fde2b3838bb10a3993b2b31f78acc59b1dfa8d1a66388f3c464ab54615251ca42a4857eb1d6611afd43c89becf15dcbc5395a0f19d9fd661327eacc638a147de2ad338ad15abb0ad4890a2158eb397863ab4bb4790f34cf112d7aaec9c9fa78b1422a9d10af156b2546f9)))
(br 55
(k 7 12 0x34caf2cc5889d1e28ca1567071154e448a155e26c4db2433566a113a2155ed35ebf4879ea44df21a6cd44c9b99dfa1629b2cc1a7253ee4258abe36162b3838af0bba988fabda69b13a5d90a54ace5e990a13d5062c5363ec4e9372d3d5762644b532bb1eaa8a36a912f2e9629d5989b0bab320e97a7286a468357b54335622c58e16273538cd27ad510f6aac5768f)
(br 87
(k 7 10 0x43ca10959cbc428de21393c58ad5419a6a51424e53743c90a2723788175e2494959cbf478a72f969a64175397ea42214912662622a35672811a644e468551b2448515508237234e50aa364854b548cc1d0625a9ca15a6b1)
(k 7 12 0x549423c4fb43d3243d627f21e19b0f3b8214d558a84335e269a94feb30cd638cd338fd2847ebc4fb97866accb12b4bb87a6c788bb2c5f66989c8b196c8c7eb4e3e3c411a58c452da38b99dbec1f2a55989cc3562d33f83f95ac51253facc4caeca4ac61ea31623c4cd15242ac58e11a50ac44e52587b25468f))))
(br 145
(br 61
(br 87
(k 7 11 0x4bd7a5c96297113455eec9132f111f9d84eb56524e4f14853247c5893252bdcc7191323ed0f10a4953b01649152757a9b20223701968ad2031b356420835190d908d589a95e2c521a8090d3c67e44478c4c2c63692a2301a3863ce44cbc63ed3)
(br 135
(k 6 8 0x47cf75883bc7d72a31625ea6c8d8cd5c8cd5ea9c264bda98996a9e213a31a64d53c66a3c495ce44c9726a9e3430ee50d451abb)
(k 7 13 0x2222ee2af70429ea27ac4b9444f751846a149d20246622cd18ef153911354a13c443466c451e8d5dcfc1e2a364911638a35c87ba027ad34889421018da8cc7429ea995891322a4ea6d7a1254ca33111325ebe45e8b931c9d3c533015dcbc172a3808c71625c98f019c8d52f4b931e2a21aad0995386351ae5e31f)))
(br 67
(k 7 11 0xc72ec548cd2f54e63846cfc3491b0f5d854a6cc725a639e2bb97a645e88d4342356254a3d7608d47ac44065e3dd1ea963c447887ba3d1f6388fbc447cf7428f2c7192a911543d929d4d88aa22c7434f15dab44fe52788f186888ca50d24a78a1b0f4bd764a4f12b59222a8f43562a3)
(k 7 9 0x2bc6690f7b9628f23e44cf757840a9caf2864ae96336a6bb8784dc3caf8d85495e9b15e4961e8987898c96b1e02bb97a6454487bdd4e5c8a718af726d5e29caf6384e9ee8521e43d624ccb42c490a661ef50ee43c489334331abd76d5)))
(br 151
(br 61
(br 105
(k 6 10 0xfb3f48f9117bb1c7d8994edfac9111639114c831e3efd43c35bec3a8fd4ca524fde31364abc3351589896a14cd15e9d7d937274c77bac41ef15445134b888bd448622fb22646d117dbf55ebd)
(br 81
(k 6 8 0x106af78b1420e327889d3c61ebb12e879357d8657888fc64f152ae42e52e1729720e32132b98788ca6ab97dac48d90f3ed3a47de246c42a75624a47dbf47d93294a6c24652c55784553b193f572c9)
(k 7 12 0x8392d465ee971770f17afb19a4e856bc456b258e1fa90bed471153f4f163c7c8798c5e9193f5156490f31bdd5e0c70f5dd0c2c58e2c46b11964bdd5e1fa2c633072322e4f1879ef435da0c4c8c63c44289d3c4ea25cfb4cb249b92e7daf5fa3f452bc58a454fd12f2d0993892d46c3cb2bc57713)))
(br 89
(k 6 10 0x10a8abdc324a125d2d8f86517b157bbf44b9521a6a551846a4469aa533291fa34e22c7087ce483cb50a25cf98a90f21e324a18ac1d522a44ba268fb248fa85fad5)
(k 7 12 0x222bd222b111e6a90f3255a274d558869a049d5ea6c7882aa153a0d31eac92bca487a268fbc44652587a26d56284667e9d1ee465117db5562a31ee3c4c925e662a506445a6c708ca22fb03cab5ab0f3182c4d58ca1f3b0776a9632d2f46a88f31cd554c45062526ac64f125278896c95ab0f10f2526ac665a152d588bed4625a5ea743f5f696b5496bc626bb)))
(br 135
(k 7 11 0x3d4852ecc52c452976294f9628ada15630d1165d98af1119485e22cc59bc672ad1061393c58a58c354610646c34a093546bc5670744456c4a52d486b64188b53b15462a4ad28c869738c8a983877a1a0d761b44c8a3265925091a850fe5dbc478a0e3c5072a90745aa566d5)
(k 6 9 0x9fb1ca322a88bdc0d59fa0e3220de22ec56b24b151886a5c78a5a7f15266a1a192a96a8a91fde33f59c1c32456bc4d519246bf478c1c7e8a983cfd664e4a11669713a1fa7bc55aac918a59bc5471f))))))))))
(br 99
(br 125
(br 127
(br 101
(k 7 12 0xaf23e93a7c6997647d5a8709f13e859c869a7de2294419a69f8aa5448d0e2ee2e23e4e92ad323eb314d8a89d9a879a2ab44eaed3227624673191668d0d68fb4d4b2111952b3434c8393935668bb14c459cc9dacc4ea0c98a76d38a89dd8642254419b457a144cb344f9e4215163ca345292a3c9172649f13e8742b4e72b1)
(k 7 10 0xbb4752a1171558b542c62a16658ce4bb8c9393251d3bc1c42a86157216088c8838aac5aa1069510a8aac48cb360f3b2324a9199084ac7519a18a4a03216088cc8636106b111d4a519419869583abc4a895699191e4af0a59092ad37883da7d2160819e7295272b16a84c957392be57e8230c9fa6c8425d6655b3636254428b38aac46196655b360f1f))
(br 79
(br 123
(k 7 13 0x11183d4c3d51f389726327e4e63ec32363ca2e23679919a69b2328883ac46464b511524a4a5b538b91711f91ae4c6445a68f1365c854a5a455177a8a946623531fa2e4a988c8ce6054c6cf246d4ca3abf3348d1f319230f5afc6c8fa7f07619173044cd53116997c8aa223f4a1c540d25cd9e8647c46468ba0e83)
(br 139
(k 6 9 0x90b2c65a425243cb2c32e433117658cb6a663182485ea4862217c8f96a467320e65a0c7e8b19695e136419fd4788a3e08520d634747d96d3)
(k 7 11 0x4ad231ab1912a30d23909eb1b04a97caca3ce621cab6188f1ed06484b121da71114323c34d631b968d57a82c62a8334c5345dd7e432365c9c7a8f511999c4446c46623335898ea6222ab61c1c8d8e625458b2da63f490b051b0be3ac1c8f6189b32c18c7965ac6471f)))
(br 97
(br 143
(k 7 10 0x8f3f441cd512aad9a8970ea4e556957e95c6aa222729aab5fa872722aaa6a55fa7b91f231aa888970ea957e85c8754abf4f612e55ac43f50a2ccab3bb363747182304d53f48aa727ba424ac6cfe0651e5225312a1394a94d5afd09d245565495ad543857ce47e8799cac452b351f5f)
(k 7 10 0x10740c83bd43048ab551b9b84ebf4d53051b939fc22a9cac4cdaf846d4acd0f942ac64e1627f3366e8f0d58ca5a256a93050711f1b7a88f2544aca45d8bb4e95256a1c2ed2aab88cfc889fa8ca3612a20def43838adc6d07236839114655a959f8872367f22a4552954bde6eaf))
(br 85
(br 87
(k 5 9 0x9b8fd8fa0f031174dc9bccd1f908995888ea652a5318283)
(br 143
(k 7 13 0xf30144481b542356681bf423b490f233ce6062987311d4e52d6a83c99dfb03aca54079244fd3386760ce422e679ca228dab51a103464e2ada08f72122a1cdaa3d9113f602648fd1e49d56ac42c69c91a677e833a364f1371524532cd)
(k 6 10 0x41c6abd4908f51fa6ac0e4e8b8f54448ea2ecd838a1c849ba4efd35466c1c3360f111aa47582f5af9fc277194a8fd46e4246d9a2c4cd039d1dfa5487b669769514990883669fe233f)))
(br 139
(br 67
(k 6 9 0x162455f31f2bc295f2468832b5623e48d17641ac51f1115e478b319c56a3d1a23eb315e531925d91541a3d62fd2060ca33c7c9fa5ab159841ced513dd1ed5048a6469a9566568ad2ed6234d5ecb)
(k 7 11 0xb32b4d515ab132c7e95a3ddaa9b162569075d8f73344e8c94295ab1599fc468a96489ca959a4e4cb13a7ba0c4eab45490a4eb25628f0836a9964b8969fa8d84e90a7f83996b117652b3566176cd0d63f4cb5dac45295258bdd1e0cb58a0d5e6f))
(k 7 10 0x3548f23ecb1064559220e221063c87320dee8f6aaa4444b34789f9ee8f4188522ad564ac445519649068888365abc0f24ec9cf74795e465119f865ace3ead05db351e21d5e1eccd02a6667b57977219f8549ec45457ce447bf4f6b116265b363e4e48fb5447a3e20c3d906c957bf409520e72af7ec641ed5f1b23e57841cfd1e2a4af08f4a8af4fd06ad3dc45ef23))))))
(br 100
(br 131
(br 123
(k 7 10 0xaf9c8c347d5329048cd42466a1f491b2a16731929615ef59c82452b195d846ac430e32af132b342cb454a3e8cbf41ccb3858834f86b0b12a6a99ba3c8313254e5eb32164a88f20d3ab9498a9a4c9f135a1a0d8715)
(br 88
(k 7 10 0x4ab5423c932bdab1915e3560635420daaaf8ca744a90b39071235ea3d5aa07f49d26953553a24e9524e7d11a93bd50b2d15a18d172ad3b3e8af2a89dc64a0a03354281f5571d1664dd1e18507196abf44991e4495a24c23ea2a94a87f20c474b941abc1ec8f5ca4d3a23217d3ba49a42ce936d276a0bd48d93a2acc50b15)
(br 74
(k 6 13 0x7724c24e2e9f07722a934eae440d3a13e61a162a4951578ab437847cf52990681cbcff3ccf623e976188a9a48fce47349aa452cde4f8f17f8c314c931de3eab)
(br 151
(k 7 10 0x5794c5ca4c26ead1ea92ae51e2a4a6c311e3baec2e65a9887eab49caa63a2b4549644293e8f4c64a8308f5697615a57a3d861fa3fabc4e8af8aab5060aa8a90a992444788d37aa5665d08d4f88d5991552c40dfa185515a62a8314b9290691578af21441a749f2063ba5d5a2cc9720c2bc93a8849d462a470915995e47974498fa3d52220d5f390838ba7d526b)
(k 5 9 0x96c5c1f4d55595e355521dcaf40cd556c74498939f93e2a4859526b57c944987f9dd571f)))))
(br 143
(br 126
(br 92
(k 5 9 0x4dc948183ca349d4989d619672f15f30c6b2ce6a8aac49ca2af7)
(br 89
(k 6 11 0x1745650a0992bd94fb21296196b228a15a65accdc1dd323325e5e8703bcbd32f70ad1a6854b8851f526b10619265b34c69a3697ad89da4d1722e879b82aa1e4a8d)
(k 7 13 0x26c48cf6699dc4064669a2a81a74908874853a0f290a7536ab0af1aaab30c9da5e933dcee48c979ee934784e8ea6107b3fe06919dd36a90a1aacf22acc343861cbd1e292ac892aaeca296d34f892c0cd39ca467920658c9d91a1d3608f618afb0d0f6511e4d92e25da7391869f3592334cc37bab449893ad84b95449a1602354afa029330d1eb1)))
(br 106
(k 7 12 0x2168f1fe8590b619dc4e9033ba6c7ba0650dfe8590322a486069d12f578ff42cf2f14d87922a47a7586ad0ee1dd366187b48cc32729385890abcc324c4b926579ac498f64e5213ba6e06455eea92168190b49ac415278a5449c844389d4b52a50e43033baac2a6067f87acb5151454553957a36a99788d2a50b12eff9090b2a562b3)
(br 86
(k 7 10 0x11940492891a5f258189f24aa912554cbe034524a42cf92961a70bacc950b3912a59469a5616594958189f596025047b0eed30f669c04ff40e4b210af81895859a647521a18aac2c85a021ee069b34e5e25f0125f0325e90bfc9192f7fb4e4af118625da634c612e53625e9b23697a5d6626caf8185ca75f211ed32bec32cdef15)
(k 7 10 0x126b11a6af24254a6c25d8642d5f49acc59972589ee2c52f80869ce61622e85d6478a2b2f92a3c24d1e1dd363dd0b26c819fe8590b699dd5e1dc3bc8495558f75c84684b4ef2585c842e88d43cbc97bdd6699))))
(br 89
(br 123
(k 5 9 0x11725f1511a56a2a16217d1aa9244990f34be6e9342c64f5)
(br 151
(br 126
(k 6 9 0x4995b59d1a6b08540e2a8ba1c15e5521532549745793b25a5dbccee1acbb4283e9dc8a8b9b2cdd27190aa2049921d5a46c90c0cea46d0b010aa1f44ca92554291b06d2347d9b90d272b)
(k 7 10 0x24daa4c90356c548588a87592c0d32494f579a440836a9de321dd25858553551d4542b4d60aa8d244bb2581843ab42e9d60223a92a16d57aaa48b83395e96c96064941dcd65dc65fe486021326f34c96a2a58cde1685))
(k 7 12 0x3f51a6a9f23f47ebe6b3171e6808fd354354fef3818af0af7ecde2e45d1b4050b9f88546d0111203f2aced1a1aa85ced322650a21523250a9244998191b42cadff21085202938d91581842a3e162031b10a7ac2e7e4ac429527ea3e2e152d52329891b95a15feb1)))
(br 149
(k 7 10 0xa9464b3bf5fe7b13e215037fd0c498ff9d9ea09d7eac46a932a92b6072f07fa143fc0d5a1fcff1fb170857fc65623fd171ff0354bcc0a92e526fd3d46a9520d63f9ed5a5cc0e5e0f7037fa6c5d86b2b4bb42892aa4b94986922a6aa4c9c8838ca156223679a54246857e9e6b110a2a31b7acbe0246426e5ca4cf597c55ee8f)
(br 155
(k 7 11 0xf70f380a2f3f22a818fd8b917799fc232f3589033dd5256cbc3dd3a40daa1ee9d24c5c9f5faaf2363d62e8591722e45e0680c855e15f0312926607471fd0b2060ff0354a1c3e88d965525ca4e5e9b24679a161f31715a24d530bac88babc799875b1e67f13a57952930a979c2e5e13a428f354c2c6a90a49bf47e95242d0b0110b429528abd562054a15e67ec6485a5e7ac55ee8f)
(k 6 11 0xfd40448d330b0f703054a15034a8852e48caa50324a8cabe5eff058c0646858951fa7aa02b19392315242a5a0a92ebcd237ec65151330b979150b9968f320d0a57c65ee8f))))))
(br 105
(br 143
(br 88
(k 7 9 0x4f9fe216031b097c662a10b53a1672ad0ab59827c8599e728553c4422ead4b9174a8ab09a42a5d6646431672216227928a0be79988559085f19e728d53bf41327b5794e4e49dbf48ebfd01498853fc8c89ca62853cbf53ecb)
(br 123
(k 6 9 0x8f29cb312b245529325648c88cbd1713659bfe72a50c12454ec311a088a665e7fa6cf657d86ad22a88a4613243492c44f28cab4928f288aa53611b1722e91c454e9f)
(br 74
(k 7 10 0x8f14e4fa642ac61aa4859c8539089f4bde2ad08ea6c9f4c8c31e2ab1ac4c9561e4f14f91a9b5689f0b6af65bfc30eb228e3daac155329f9289f214859862653f218dc0461897a3a930eac327d5e1494e4eac3272524d28b9329f5685f11a6713e8e9590cf3946a6c56616619758e8752b51d7f9dd56fd)
(br 144
(k 7 13 0x4daa44da949f09f4ebf44987fa6ca7528a71dc911221d46746ce43cc05561d446a6d3ec118a9592f3a93e24446ce49f7f8ab2bc0ce48ce4eeb312219e721d53ea78589f16631475494ef0b80a645387b4d84b9664dbfd0b1ecc30919ca32ab14e990f84b91748a9425cf2ab1fe978a785a64a6ad0ad7f92613aaf2b53e15e9127d4acb)
(k 7 12 0x2648d27ca4bfd0d0f70109f85a0210b3bc053325101429ea4068b1113e11742d4e930be3b91133aac398ce9fab87fa6cf6c12224691d404ee1569b24a9f5684692e3f13e6753bf47f9262bc789fa3d8f13f4c6ad4fb2c4c95a54899222751325495b254d8ad659664e5110c327d5afd0997f89f2644fab5fa9b15acb3c8488ea92aa47e95256b0c49549224b3a933932dfe22f3985a94d72f)))))
(br 101
(k 7 10 0x8b91e9322e90a7c3de5e4ec8ccbcf77facc8ba5e4a847a332f232ff40532af20259cb34043dcaf197f917232ff07993a2f21254465ff2f4fab47a91711592a332f7c91145d197b851d394ecb3670af35967197f8af3fd5913b49dff2111e7fbde1aa514a7b9397e8f73e4fd08e2629d2f842ce420e633bbfbfe322748509d2164eff8085293e36c547c84fc5c93bfe7285093a76ff8ca761ab1)
(br 149
(k 7 10 0x2229bbccf70b3c45e621af37b8b13de2e9f121272b17987ac6c4a8f590962f380858c5dfa1211e5e6a723c2f9631788d7c11f3b8691b7e8c314e9f23e2213e569630d15258c444351154a3de73f1329d9ea27cc32329dac4b37e823d5a59bf6232f)
(br 155
(k 7 11 0x15a7e9e6b125aab22e8592d3d47ac8636242f520de67f0f38590b08c93992aa4b385a1eb221c2cca94395b0b216f37ba3c85810f39acc2e4a273012c5218d843d644cc8441ac5faaf162578fd3dc871f27ea4d362b43e4f55795256c54968af2a672568a979c2d1e3dc9cc2d672f)
(k 6 11 0x86a4223e333f21a7ac6c2432585827d83212c61b2708894a4653321222b13de168b91924b4745c58ced1b7f8871071908792c2c7f88785856ac4a9a66327ad6e5eb3)))))
(br 120
(br 102
(k 7 13 0x12316645d4e0aa30ccf2952c0c47d7247c559770392a649ba5607f9bc0d1742d66f304fa548d256995381e52a4ca9c232565393c99d2a0ea770498a7553aa9d331f5596645c4ac6433c7c8fa648b835a4e3e9f5cbf427dfe5989f0ff47d3f195cb2c40d4e4c865aec20cf365ae53e094a3e4a11e48a727713e858cb0c619fe404de1fd0b79acd4a23f030712ec94bcd1a216ff4a83ac2cf34c9dd5707)
(br 144
(br 101
(k 6 8 0xf2ff13eaf045bfd66405032328fbfd5e9910e23527465fe164acc64869fe792323cbcd3e2771f0ae4fc9c14e9f93c041fe5e57c0c514f24643ccc64641bfd32ad)
(br 143
(k 7 11 0x1ec51d5659a349f0af4dcbc579522bc46acd322b2950ee2b2952667275405564fbf4598a721697a6c46acd324f8a1c64a1a4a5910b29a643b93629941a19e556ad152599564f89315ab37f89ca4c9cacc59891a1aae161e4264a59c922af1364aa8e48aac28e9933acc2bd520631ecab4dd14f226cb34cab606d5)
(k 7 11 0x4fc3fab449abc1ff035484cc0d5b2b10b15f01054a4e561263daa49992c0e5e2beb3c0dfe9b10d9fa6e42c618eeff0ea254d2fd0a91a5fed522e80a167fbce921fa4c9e6ff819371874357a9c49986798a19e63ccde2b4f3355570b9fa2e27e9dc952b27695bcdfeb3)))
(br 151
(br 131
(k 7 10 0x254930fa3cd2acb1264187d25596b911e418834c82e9226b49835a4d036191f4faa44b9164989f52c3052647182459bc9735a943d90a22c8caecc33b845a94c327ca49e681a5cd621503419191169922a8ca7d96ad0791acc624a809ad261ec9330e6e1325324cc309532d222553e46529809acde27cc324d06af)
(br 143
(k 7 10 0x753c92a8f0b64b90b404a1c0d1e25cd6a527c319192329f5694313f1940d5ecb0c23fd01318ad2e4ff12f0199824a8d56a1cb189f579d4254ad468f29991843ab4568b931a6460860ce55aa581a6c42cd6475011363b925404d6c15484aa6c304c26b5788f0793a92a9b0957e875609ac80b2d7293)
(k 7 12 0x1030af2b4bb7ea1719206528af61c041330b3fe32525032069980a6c858af40c7f1e70b3d856c2d862a4af499032b44398649abd0640c96a4681c2c49606934dcdc14a6b45d154282e5362a44aae51efd40526046d45061bc7b24d1ea981cac578ff4055a3e62a254af11ab90572ec6b7fab632cb)))
(br 74
(br 172
(k 7 9 0x3cd031e67ec647ec5c478fd26ef38e8af27ed53ce330b04994355b561604dc7556d5818872864c43cce606ab1173aa769327dfb1f15624e7625a8f27de61573b8f849a3c5595f531268d2327e89338a7e2e47c8ba3f354c45793e55cb43d8af498f33791f2bd564fc661707)
(br 179
(k 7 11 0x1564f84da7cab8fc8c4fbcc27e4629c938f9e7010659572351e3f0311e3ce3224c55bf63f0b10313981aac938f92b1264e5571f2989921c464ce56932aba185254f1979827cb6991331509f919271f65bfc1c5560e29f7985495e930beab9d89f0d64947123a4c35676830e2ab7f85493e930ff3baae1707)
(k 7 12 0x24cf324e0af8ca9dff431e69f90b57cdc45cf311753a4c539e69f7ea063cd037fcac0d653c65fecb20642c3ca352510e1dd57435681e51d5494e9311a3d88197e3a2348ca731d33aac26e4649a7dfa15eff0a6399270b09b5595f036a89315a57bfc91a7d971f0939d892a5a938b831527179b87f9e6a71529323e9f09abfcee49aace247cbb2bc9f0ff3b95eab23e4089f988a935a4e1707)))
(br 67
(k 7 11 0x24e405ff431fe27cbf2b0c15989342e7e1071721b0b57cdc939fecb15256880922af18280aac55ab4ee0ce8093ec112546ab536216a52b49112256aac2a49192a356610d4651aad65c7c3f4cb9384fde72b197278683ce3337858609fa06559c2de7378b90b40c85c0424616d5080acd3254bf428719859197e93726f438689cc2e02ad15e21b3b56b2e3f59)
(br 143
(k 6 10 0x11a9b14e9903a98aff45d4e2e55e4051d22f2554a4c2a442ceab94989c9fa6aa4a9b07eae4c6cb91a7c2f892ab492a3536475011364951aad3b8ad3144e60649a354eab)
(k 7 12 0x126af13f2b15e8b92b7fa6c818852bc8b9ff035692513750e3b0113e49c3582524859fe8b98a9340dfa1275f21a93a7c24c858cbfde6a709f8686aab5fecb0bb10b86a9d3208d9f9fe772bd5615654972988ff5f0a737cfc8b8a72e4a98cbfc2464a5cabd263fc92a32f310a578b949c5c49c2d3f07)))))))
(br 85
(br 143
(br 102
(k 6 9 0x25b0112246848b0e5b3909530cb18089323226d0b27cf2951f28ca34cefd0fd40c49c65235387e931496068d233114d8ff2074714340e1640e8e7fc74ee99)
(br 144
(k 7 11 0x8ba8f0303b9e68f011624e5aa51cad46bf440daa30cb340d823541f4a585925819037ab0672136489641de16819e55b41286246167e861899859de032d07907785d0c2d8ff3bc6d5a2b5aa27d174edfb19)
(br 88
(k 6 8 0x1524ec048aa5a9c95213a4ac04ad6197c264892351907324d8a797ea9c1f49d6a89d338fd276022755ab3)
(br 74
(k 7 10 0x203112164d9078c88ea369909185a06d541d533909dc1e3315206809036a8af9e51d40461a7c9183cb457d4d8ca060cf3923a539188ca727d0f24e4ce48c3cc2cc35693f312321e44999e731da59014743c95f390798e93f2d466b2fd)
(br 67
(k 6 9 0x3f4c11fa1ed4360c044eab4315fa274a96a840dfa795689f1f292ab50160a6c568ad7e888d04911228d60acc5489d2824faa4916a95a444a0a5b0b04dce64b030cb016085491956acdfb59)
(k 7 8 0x8d1cd0312e4994c628c5469473fe3a1fa9d3160218a8d2755a7720e88a7249cc56088d222469d4398a6ad1274cb15faa71aa40622264ad35672202c51f2d596911203250ad9ca5af9608d515a80b152511a889d5fa9b))))))
(br 131
(br 102
(k 6 10 0x45d5f3fc0c3cd5f3fbd49d8c34edfe27e23190832ccfe03c9331d799110e679a6616619de7e20d3f2d)
(k 7 12 0x18b2545c20cfe1eb1d234bf5f0ee49cfc539069f09d8e862c6526ff0931fd0b609014e87d20d5262abc4e4fd454de22b4b57837879906a9276fd7f9dc2634b7fa4c3ea8662abe3230c24ebe6f1ea9f22a62abe5a9522a45606202a8aa5157a91509da4f5f3fc0c8abd4274793ea4e8209d1e4fa1f5fe938c81c501599067f0e688cfc799069f9693330c8094c6aa0d5eb1))
(br 155
(k 7 11 0x19af307eb3526b31fa3cd1b7aa9c8592524a90bce063040ba6ac0d1741bcdea46d0d059c85e70310346daa20686a0de6f5af9fc8590b96859c2d1b1212c485b3566f349cfc43486c0daa206c57e885a2ec1206d51fa3f5036aa54286d581a0286c8536af)
(k 6 9 0x40c8ca4a57a06790af8ca544eccd435fe27e3cdfe938c9114046099a9f21615519232cd88cfc4a99a81bfe86a7117202355118cc2e7e0f392b347988d2367792c8446cf349c65feb3))))
(br 140
(br 75
(br 127
(k 7 10 0x79cec3599b2f46c2433b79a36a71fa314485e73b4284ea0c18afd588c53564266a9d272b0bb9d8a9498a49e65e186854a88a9fa4e98a9327285588771668566c1c1873913efd2c7213c87e9649f2b53a0cda0c0442932912b459842a45873927e371f)
(br 143
(k 6 9 0x1f227e0263172931019691d2450149acc399664749149cec24e722ce5a1ab2d7c862a4dfb17058ce4fd3c8aabf53b231aa16266a3e024e48aa732f09c9c485afb360e2971d48c9f4e5fac3)
(br 151
(k 7 10 0x166cd45596f91e64991124e561e68559866a74b92b4b32959701035bccc324e560d53148596ce566fd16666a72176c33b8832ccf39d89d1aa629e5264e622454cd2cd9619a4faec47ae462859418d62151eb10f35d96349ace5b07)
(k 7 12 0x8d9e73712345dfa24e3625459a1b2179a9c3f62ecb12229cb1498cd6189579c1c1fad57993741d860bb42b0c3f4d24287e1fa854b66e2152d83bcc378c7175887e8c71726e83b0d9a8f042c9de648c438f24a8d6f3139869f27ec5d960d75312d99bcc99a5a66c5e0e9f))))
(br 65
(br 127
(br 101
(k 6 9 0x4c4553349109f4eabc4a8fd4553a66ae48a9321ad3ead2423352622af748532b322a354957e9314293122a456a2b94e84ecec872659ab1)
(k 7 10 0x14b83cbc439aa4e54b1224e8d554d45e72b15a4f8f35889920e79ac64e314b30fa5998b2b25e2769707498c5132a1accef4912f599075d862b354e2a41dd3ab30f6a76a854a6441cde2b94e855887e9ec3c93af306d244a9218a93c8912e53b0749cec163437e8adacc53d0daa2c4359272f13a274b949d2e0eaf))
(br 121
(k 7 12 0x2a49508553952f7152126a94a8a8aa53924e8bbf46293a2775f45d0b2d588932c5ee8f19621424cba659ee42a75663f55a25a49bf465a749da15622a2214c57bd253b54cbc2b5969695f0957bd0c8bb2dfa172931625cb2d3a12d2fac50a445529f)
(br 139
(k 7 11 0x444cb125214d510acb96be43792633951127379786327c54656539a44fa1458abc315029347857abe6b095215628f13ab365bf42ce5e274a915e37d2daa15e54cbc954994b4f86310a7ea733b12a15e616ad456307)
(k 7 11 0x589268f0b13795f478b157c1c479ee1444f93f4e5271772d4285149d7e0ec3065b351e1fab15787ea228f32e4e4045499b110af478ae2654efd9f8af3f44fa73117bc8c8a899abc9cc449932c65c9e0205dd0d1e57c8dfa50c9c95b371438ab2c3f526265972b7b8479773b2645446aced6252d63599523555e931499492d5353f0bb4e89d7e9529cd24a2c30cb214d54ca7e0f2f))))
(br 101
(br 127
(k 7 9 0x4bc6ad2c52a96495ee52c5686f52bdcb142ce44a9ee254b12b449ae696fd272154a57995f0d75314f4b5690d276a8cc5762445dd445da2e4cd4c24682246735f59c844f8a724d6213e53d55764ed3910e912ed66cd)
(k 7 11 0x126b10fd8ba0eb31662452679a9c3cc3cd174abf5621374e62efd669ee8f091498fd9189cd5ca5d649c8fd66d562f1f0bb176cd7c8a5acc589666f83cbc45d9a273177e89ccbc31d2ccd8392145d0706ba5cbde69f))
(br 143
(k 7 11 0x23c9b1feb31557ea9c153393344abf51e2cd331d08f49866a4d721fa9c87ec5d9a935399c5994e0ee43a36b34c8b92cc30d9aa783a447b91d2e421dee9114a859c90b3fe42565650876189b29e47557eab41e52a5c9395392324c43b0ece1397ec8c43b0cbe7c8a722e4cae59a9f)
(br 89
(k 7 11 0x45d0705da74a926e8558917669ee8f20e23c334df078b88f1766f85cfc42cf33b8778388e84ec2cf7799de6e0ee83d2c3dc48cb50e3548549cdc9e1fa7b9257996c2ca937e8f37ba7296cdd1e09baa49ba15e70b25621477ad8939bbf479c1cdf2f1e69c885354356a2979394d4b9abbcd260defd4e47e90ab115f545e7210bb42b3676ff)
(br 83
(k 6 9 0xb11faf733450dff3b0f62653f11222c3116242ff9d8fd4e54b88bcc94883a46764449cc1c4dd1e4e53b52eaafd8b87ea434115737abf394ec47cdc4f93b7fd2de693)
(k 7 12 0x21627c5dc8cc3222f3938fd42cf397849623233cdee45d2f3dc3dce63dde66189549492ae526fd9592d3cc569e67330c8ea562baa913a589535179a4e6e8f0cd8b9ee48d174f8fd1772d0fda1c4493978937fa6c4e4cd529625687318c96bcc4293a66b0d1e2ec4e95266c44854f86aae6a91ee4deb68f25a9c8f35887993e48c9495549ad2707)))))))
(br 75
(br 150
(br 143
(k 6 10 0x49c3e501354fd43862a4465b352661acc80a0e628f90b39cc1d1a10147b0e4e564618bf393e5fab10cd4c866be466c059612659cd5170792466ac383865255fab9)
(k 7 12 0x49c30d1e65823d635f79c0c45d662557220c5997d392e479a2e8f589174fbf48b937047ac66e59bcccb81bd411eb17989f6591b1662cc8f58bce6e11eb11325cb2c42a8226522b397c0425461b34418bb24e2e23d86177271329c8cda4a228b9fde6b1af82ecb193bcc669721ad63174f86686b4faec3e91eb910620cb2292f53588340cc311a93bcd1e4058ab113a4891a202a4954b9588c366ace5f07))
(k 6 10 0x2aa7933490c34538cd47a5f371e665823d770311f119782c5e6a77fcaca29116694513665ce4a6a8afd3c8ff3e47cc550122ad54449ab2c2e52a514f258bf53b1f))
(br 143
(k 7 11 0xa92b4304cd7c8b9335fa9f0f24e8ad5488515a4fabaf713ecd39866ae4438c6b1658b1335868f186222a9132fd1ef393da9c5684cc94a70eab93c92a0fd3c982ad2e65e2af391723053e4e54556c45ee1114fae59a9b)
(k 7 10 0x23e5f0b14e2e279bdd1f113fc42a073711727d9a40e5e17653b35fecb14e2ec7965842a3ca732d624dca71617fb2e430d11e8684794f3f4be220874d91f2f818bb0f6a72a23f4f34bd3a4d816351b3906f353c0c59d76272b13344cabf2153b2dff2b)))))))))
(br 87
(br 131
(br 120
(br 151
(br 97
(k 5 8 0x62ca4ad8cba9c542846b5490f62c94b193f4e5771235958e9a10b4932e5319)
(br 73
(k 6 9 0x15a833ec409532e4c73524a9aa2aa925a8ac2c2b573190fa4786b3786b4b8b94193947d197dbf49b8de4b8978991e29889a5c8c8c992d2cd6465f6c5)
(br 65
(k 6 9 0x4f97a1f592fd10e64aa48c98222afd5e9134955b0f64faa5926b17a2f4f6464fd2a50ebb048c5cde18d7a5293e7f26a21c296f2aac5e5a8c8b08a3aac5e2b0b)
(k 7 11 0x871424c94a3251254cbd2e9ec3588b22a8ca8e6b438cb3783e943490a9315926f2929743cf713035aa435bf50e14b5119292aa492bf492b14f70308794c8f3f8973586b1faa19dcc523eb93d90f25d764dc6f4d4a9c65966306f809228790b10e37b154a1ec56a1c1adfa629bd7a1bc37a1e7d3ec7d8de6b11942d0e5e91d3e15b5922ab93f49aa2b0b06b488f643b1592a3))))
(br 137
(k 6 9 0xb28ada6a2f190b92a4fd14262aae8e1926f2acd51669f8bc942b6acacb3f176315931785cb43546a98a6fa38c93562f29)
(br 81
(k 7 11 0x24a0de55c6d0f9a8ab0ff0f94d4c879561f5864952d21e8dcd43e94aab3f892a3eab7e892a530f12a44aad8b4709132429a8e40aacde1fa8c98a41992690fe8fd050f3b18a3167218ac9348fd4648c9fb39296adcd53f172322ac869571f9c8c930c324673b8c52faac8aa0c8cd2e6a0ee4592a5cd0c314de17d575b28e83106a5847d4a8151d57490be479663594741c5e5b0b)
(br 74
(k 6 11 0x930637f883438bb499a449850d0f194952922f2d5d8ff65b544b5397ea322b68313a939aa7c5391e52cd6465070b)
(k 7 11 0x15703117818915c925a998c7f8d55593e4652d85a0c1acc592919315f6305729309f868c58f935202c596859cd486a825067651d3b3baa4c592820d3e20dab17093295ab3b8c88ca5a8323e8a856c349ca96322965ab385841c344ed0b8089dc066a32e1b1f13e858cb8fcb427e2e203371072d858bb10a690ad4056641c2c65906d59dc64a382ce6e419973b6a90f61ca6b287)))))
(br 140
(br 126
(k 7 12 0x6a957334fd1d2665d926379370a925d925db550f3b08125e9a9b89f292935c8649bc8325c4192e9f6acbc588599bc61a5c3b9728397bfc7f92627cf72de4e52f358629acb3499eec9379334ec9c93942cbdf64dc476a32f13f331ee58ce52e3251d1633955d4c55906156a92e885354b16582eea32f4fc41ccd3e4be7317)
(br 138
(k 7 11 0x4fddc2af1b4de6a94bdc2e493588b1378a321a691ec86ac41869620eced543ceca18a1cd53b5888318c9fa5bfc558837ba2628489aac834f83266ef726f132df4b59c2c185fe16351535aa5357252c64d366b2f21618dfe2cd2628c9a88594bdc4ba1f2f619332729a89797d3444d2f658f71ef2f59a653e4a4991fe6313a488aa31a0435a267b9d42a8a123d2285648a32543e972b144d5753)
(br 150
(k 7 12 0x1942e53e559262ad862ad76952364e556c523a4f90f1869f4b8b925576d50ca0f4a53d87b6a89f0553dcbc3d9ab3b13f174b89290b1669f18d326524a7b0f6d55da744f992354356b22ee9a3de52c317664c2d17ab85dcec5dc5d0b24c9f30c30d764fd64ca1f4830bb20d2f6198cc53da14127374a65e1ef294bd864dd1b095294c25daae1610a5d19252a3acb27e2e91)
(br 156
(br 66
(k 6 10 0x10b4bd1710b30e9b1b2768ba170d10216661954c53287d3c89f18a9312ac34b87d08f5194d7ba4593530c9a58a4accc316664d4e5e24c8330d62ff)
(k 7 12 0x2ac2aea69da2e1fec34ad9c27e2e24cb3166b9434ab858499e4c92aea615475294957fd2c30ea620e16f70755c852a6aaaacc31b0dfe1e46f1ee3592697326a72f0a52c4998689720d25294957f820cea9f5c82965e7b216871063ca4c6294ab14788318a7925462ac556a9))
(k 7 12 0x1633f4dc56cbc85a5ea69338b83bb56760f725354c34b0ad26458b5666972262c83a92b2f4943bb56962642ae66d558aec979ee2e4baa694a21a55d358a3244ea842e4ea52a0c314baab9283dd8ac92942eac51e0b323d9255c9495295324bc9512f61b144793a5cc955a2ee37d6499ac49b91d9da674b2827fcbdaaa9)))))
(br 100
(br 126
(k 7 10 0x99c5d131579a9ab1d4943de6f150bb4e89d9290a264a12e5ab2d0ab4de3a2a497cde4a2ec81c94c52165b011f69b9376289bb163a0be37bee2a928cb26ec52a69bc55251e9552a71503caad37acc942adf69bc76b73925a3fcaaa462a26e658ab89cd6361f6931bc9a9aa628d53148f588c551aae3a46c50a74ff11e7fa0c97cdc478a962aae4b41)
(br 138
(k 7 12 0x27485286d510a1414299522b310a519ee8f14654e26ad08f51a26b90b9a085689f6aae45cce6ce4a45cce6a611eab27cffa48b954ca9ca4a38aba9d0452cfb8b8ab27ea7499a8b90d559a1c2e4554ea8c4eac46a95a45d1e107032cceb2f13ef7a89fc2ea2654dee1aa9f3de9220cab23e7235456c7682a91558b94ba984726e45d06a11aa7f9ac8ba3c7ba96b3a48ab0b93a97ab317a55d4e830b)
(br 150
(k 7 10 0x7aa144a572a4b5423dea245416ad443dc899ee634897a12e5d954d54e8f51868b98d0b3513a2449d928997a89d6a8f71eaa311c8d9aa5542c2c5591e6a91b26e8f1eed54883bcdc8bc6cd524a30e6e80a3d0ac5)
(k 7 11 0x1aa1ac6aac4a5a8d139ac7444e6b292965d8508d72f81c94264ad3d4c527697b563a13221daa1ecbb2f44c7a9aaf79484c9dc7b20c6a93a8715a4791c9f0771ac69438d52cd22479764aa90f72a67b30e6a2b6a36293514697b150a4bca9bdd524bca92b497bd428d22c58e90b11e23d46c5236a998647a1623d8a8511ea5aa64b39))))
(br 125
(br 126
(k 6 9 0x4bd354fc5c7bc544ed374a87525461a3c4a932652765f1d22a4ee3b4105ccbe3e2a69bcbe3a13e49aa72f12641ac62f39)
(br 98
(k 5 7 0x434608ab54c742065e1d487618938b8a32555739186272853065e21449986915192b29)
(k 7 12 0x12d88a3b2f106ff10a474852ee5a0b93a8935692a910b132906859c9435ad4b22e559437fd9d538acd445e1a3dd2f948ff1624ac5c2b49d499624ccbe3a10f3b162ff04aa4c998e93e58c5e2b5122e087274b9a2cbe2214a4e52661cbc5455361bde5213a9309d1e68a1e6732f2c49ca563a21c5992a4193a4ec79478ad5ca4c9f2ac7bb0e2aa9)))
(br 135
(br 84
(k 6 9 0x2c44a5aa27488a528ab565e8703c9dca1318b91726acbd069f0f76a8f73a888b550d4395925445966a9bde52c3147818a64186ac0cc3438d54a88f20d6223a5066a948a192d1e26ab)
(k 7 11 0x1850eb316254d2ac30d230dee4bcc35da0c4893a4c9822563e20c955daac525395e96261a3e254837b84bcef435d9e44794214c6aacc59cbd0e17aa30c6b30b94357a834f9032a627515a3a8c28e8e8314647907430c14568f13559fc4b5019792f9ca521132d4a4a993746d533cce586147391292254689b0556c5))
(br 85
(br 150
(k 7 14 0x14722e28cb1a3d442e4a3c054628ea32c4d541a261494043d93eb93ea8c4191e3eac4479869544c2e49cb0ecf1f31cd461a2617480a2606226b95d8154fab111e8fa86959cbf4309015c858aaa4784aac686830be41877a1a8c58b0e7244c9f45e2a22e9fa0cc350ca1a7f135dc2c92a02948fd30512224c1033c2d1d4a88f589e672c5)
(br 160
(k 7 11 0x83286b918262c7462c7c9a9528598b252028a854a0d03929010a9418a961a0725aca1ca888f314d55482a73962c75fa23c54e3a4f97c4750b88a0c6a8dab98aac4183351830b3f43cb1672818419e489216a3ae62aa323a456162d26a9465cc54858bb9ab04fd0a16a82ea248760aa46088954b168f13)
(k 6 8 0x81b04546528eaa492a3afd2864798a30d0b45d0e475633924a2a7398a9398ed2c1ab1594a3a304fd42e0313)))
(k 7 11 0x8092a41a26bd13a405134cacc215624a52a3cb0c4893a3cae48ea8e2ccb91671d1674f973139791f46d8632c6a9729f4e62efd0428f68123cd54a65e272792252961a2ec50c38d8a9928fd186a95262a454fd8e862a1cc30979eec354d443dea21eec354c56522929f25e3553e8bd4423d37356930b24a46d0a6a8c323ad5a4bf48e97694b165aa1)))))))
(br 123
(br 100
(br 137
(k 7 10 0x42953212164fc5422a1666342c649aaa53f1b13531b2c4e83ec850a8a92d142a1c861610a5083da14bb48c858a4a427e868d94742cb0a9b233dc8552d525a5ea6a05f4e9ab21a388acde16355334b4585494e8836acd62e1ac7713e3b9074309d4394c59e6a4b54542a8c31535455454087726ea2d053a167a6ac3216a9ee46fd)
(br 125
(k 6 10 0x1172a41673797a2e05f9aaa4c58dc846193e8b9531509d9a82a8c332e3721237394298a46c9ca37238ac642a49ba164228a5cce62e133a9a148db163245c4197323141a2aa65ccec91cde2afd)
(br 143
(k 7 11 0x1fe631dc56915979457facc7f9aaad8a33547f9aafd3b897c548ac6c8abfc3fe6efd599348b831a8c9ba36b38a87ac55526288acbd1b8c93b12659cdc25d875b7e97c8c9393548ca93157eae4618c37e87eacdfe46499bf62ecb)
(k 7 11 0x236b342c2528da1441a3e862168f9b9971517214c7fa2c7f98c931397fa2a07718d8aff7ea0e6e4bc27d0a9ac6c10b2f7fa0cb90ff42d323fcfd4555a24cc31330b0ee41bfd0b375991b11659cbc0992b51659cde2a1233742bfc9ac5d9719))))
(br 125
(br 79
(k 7 10 0x44cc323697acc97a2e831179ca2ab91828da1a305729b11b45e1a525414e9155caa44452f4e9178688aab4a35c82a5155690a75166998dc648a92a1ee2644c89a3e978a38bd268a53543227410ab492821e693454e913256364453923296a72950a391c5572fd)
(k 7 11 0xb94cce4bb2722f55a2333943e5e7b1161dc8b919394641dc835193759c3e5e871964bd3920c9ca454632c23d06b1041a3d672f43c5c166a9a93114665e194c12e454d4cb18b84555254dfa511fa654655a2228ccbd769323e97a362ec8da3e9b91997ce4ee47c6091565cdc25eb657d969bc6c2048c996723042f4be8587cbd66c3))
(br 80
(br 79
(k 5 7 0x204d52463f4a91ad871f1fa09b91b5583132369789b18e4a0c64cc6e5a0be4191b31a1632b3)
(k 7 11 0x59cdd0f2b444cf632cc6bb0c64c95a6287f98cad6587b18c8360a94878cb44d76b1136659134dc42e6e870fd9b886cdd133b9ed064dc0f6839b8949ec87899974748890a2a8748d5a08541aa4549f2c587b542ed231670f9294386843acc770836a95ac518256892a1a8aa0daaa99b83b90ead43e3e3f4a308759aa64bc42cdcc6cb1670f2ec22c3fe8697a0ebe22b3743ab632c3))
(br 75
(k 7 12 0x11126f0f186598c38dc3426e2a888afa6e5c89f59e9b397e8ad92b3926cc53f65a2ccc387c7c4b4a94fa226589f48dfb130f64f85ca6443d66126b356cdc4e56624c7fa2ab356c7e5e0a72cd864fa143fc2e6729f59a64498b34fab6362542e63f392272d888b3126ad25ebb1fe30d23167538a98b397e8b1a0cb314b170b348b0d9719)
(br 135
(k 7 14 0x2173726f2f21a4bd0b598a9628b34f9872511e2ce4a8cc448a90a3fca0c3672305523fe325882763245ab4c1618b93fc569830d4fd0c42d2f30e6e0b3392e4a097128aa44d52154bd451d3b90c36861415498b2389b549290e1aa8308b41b0e6e26c23ca720cc39c8d52f4c38a8c354a2c9f13e4c97a77a18354c72327cc38f9250c6d50a92f9064da7e2679)
(k 6 10 0x28c4dd86cb3f47e9469f28632e5ebb08acde1629b3713e116c327e2b437f8b93fc2cec737978a58bab497a1642d17868b127d72294ada86fd0a5b0e6e10e9f2e228b0e86ad0f65889161b2dff39))))))
(br 139
(br 125
(br 101
(k 6 8 0x2744ca44852ed211727faa739122438875893d514a2ce42ee7a9cd4d3efd28a8a8859c95335848539a5a7e3ed3)
(br 151
(br 79
(k 6 8 0xfd26c830813c4b94da4c428812e5362763227242975fab31723049d3c4653f8852ce2fbc5faa3113599062f84ad2e3ed3)
(br 73
(k 6 9 0xf13f52d1ad1b2b4609523058a6991125af17ea249b883a289b314d32a4f12e8a9315131d10a5483cdb58a2b4fd09ba16dac5328830ad3058b370eab9488ad28a8505f5188121d0a56b15a739)
(k 7 13 0x4cc741dd464c88342b243f52287976588fd1fa856487ab244ac742e495519a6598d7552ed325d0d34c98247442b25fa8914628d6228c32accd34c8d352ce43590687878af4909e294b24ba1e23c5fac944826a3295d3220d4ab319241a8c9bb4e7287)))
(br 141
(k 4 8 0x272b15c93f4ad555b2b624d2b3d096b4d2737)
(k 7 12 0x27c9b1564a5267cb14438b92549b92b1d3e5264f81e50a9b2a41e526c56088515635a0c6090a34d4a112ab62d2495162b951ce44867a27cab9c939b692d8c8ab1628f54894aa66713ea369c44162932f88ea4e6e03c92b3949d4c4b93744c9549c745cac4a61214e5275326e9c93749c749e91f24e7e9f3385cb242e592b128a9dc7435a7e9f5184aa4c694744292a8aac51efd))))
(br 137
(br 100
(br 126
(k 7 11 0xa2a149094592bc434d0b190bf230a1299973727a4f4a9cde4212578cbd374d6a29989a85797d7cb3cdc8ebc68b9113e2c50b4bc42942a34e921465aa4b5355c8cb3148540e6e1465f4dde23f119408f924b5326aa29dd3a4b454cf4f908565c85aa5c8d54846a90b2d1265c68aa3c95e259)
(k 6 11 0x40c853c47884dcb5ea992b485903093629a6f1569210c54893b4b21462c0cf151c94949f23149d09b315ea8513662a465a0a362c0e425b4a93150b78b54354de7c83ea6deacb))
(k 7 11 0x12334c7ec6492bc44d9527e8fd69899bf6323d4698850b635b2d2efd9682cc7728c4aae5fb2d78a7ca2a427c9fa2865a13a5c9566abf63225b574bde2bb1562adaa285fa3f5961aa88d152114262be43c92550bf6463e49193e658f94450afd699290d37c9fb2578d1c25dfa304cb142d529255889264cb4bbf65a3f5a613a559aa9bbf632494a2bf4a2b543a875929aa52b05e31d))
(br 143
(br 105
(k 6 10 0x85a229907fce44aa4af1ab86b97ab4588972164a963393c4ce4dc88a74f197bf44e41ae72f1858a722a9d2aca2a8e9dbc5faa3162163392753e13da5a7dfecb)
(br 100
(br 101
(k 5 8 0x24319232f90af0324218d724cc8c885494d59cc8e7a1bc96a8a9cc8d46fd)
(br 81
(k 6 10 0x6f25e9c8852464ac51e28a842b1672f92429c896a92d54e5e30b02f943634ecde23d5611eab28b23928a4c541950248b544e6c69195d7229290c5490a5aa2bc6b6fd)
(k 7 11 0xf942c858b31370397a647fa2a495e24be4213649cdc9ba47252e672ad13d22a9c85d48ae5362a48525c992e4871e242a7c5c885509525d59b544784b5454e5672f0b3adc84ee0933c9534918a929ab3916613737999259195e7a35447ac425c5d5986b25cad49cbd72fd)))
(br 120
(k 7 10 0x23c9b11e1325ecbd37031fa495394bd5a608950992b4d72f5ca4c60a4a27daa09748bf6b23f5392b492a7c4fb5642b30de9195614b33a64a514ac18e9254bd3b1fb4718a314f21ac9b37957394890b3f43f4cab32466b4f891ced452167e89f3cce55aa3)
(k 7 11 0x2c41459ea7dfacb196629f213eb332c4d96631926b97ecb46a9964e5fe0cbaac8c932cdfb191622c54648490bf52d1ab1959890c648e90e58bf596232b323248dfacb4fa846a8fd48d0326681a469b338c126691bf4a62729f519153f4c11fa60c74548abcf4a3254b17e90342c8728d8228c9eb54b15cce51eab))))
(br 155
(br 134
(k 4 5 0xad49443963391631b1aa34d0e4e562cb)
(br 122
(k 6 9 0x324a14da642ad363e52f41b04122ab284c94d87d284c548d06d5048c0e5a6092f8aa3c1228aa6d92cb)
(br 140
(k 6 10 0x24278ab4598c51e2b35690b29aa8bc52d47c9442cff4d92d3c5234192f59b54355fe314528d597acc8f85ce456a3a122aca1423d8a6aaa59211e5994ed50c948a3ac59cbf47f864a72d52c5facb)
(k 7 12 0x34c3f4f9609aa830d53c90397a6c4388397d542ac69a167eb25060ff40e42c94da8449849c6c6497a69cbd364f48199c6a9e32f41b140f13e53962a16874189c93981d641fa85dce722e6a9ce6073d5589ece49ca5ef110ec949a3c4c90b6091e264a9294f91a70b9c96b23c349ab211a642d423f50b64cbcbab3081b253621d217e821d3252be5a6cb))))
(br 101
(k 6 11 0x4d9fb231034d837d4d035cc5ce8e830859ec8dfa22a9b7ab244f85295df21f29cd9dfe4545288558ce61ad314a428c92edaa273217f82467a752b6850b99ca7cb10952ec859ea7299b55fb19)
(br 89
(br 173
(k 6 11 0x9094997c3c8d9aac9085a7e1e2448522a28d0a7ea244298a859527e975921fa87c85e32513220daa2147faa46a952fd648d57884bcbd214b4f14fc648c84f8de41cd5e30d)
(k 7 10 0x4b46ab24325fa20ca76a86acb5350b97ecbd3e18a20cb929daafd3fe73190fd3fe321aa631aa87136216327ea7d4226c5191e9121e479fe851fea913e2e906fd6483e69687069628fe318fd4fa8de227cff052a1df221ca34fbc5a725))
(k 4 5 0x147254344991286bc478a42162834edfb19)))))))
(br 127
(br 125
(k 7 11 0xf18c9451064058721978c930e72ad0c390861cbd2180b04cb0b38c9392545324c97acc4bd5225ea99aa3283568d365a1c4752146459952475a699978931e480cf44293280c844c90ab11a661a56369721e909458e88ecbc8e8a934e3f3917a4c8c3324999cc855a23b2f166499861569b9cc85822ccc30f14e63a15c878ab4d9737)
(br 143
(br 59
(br 144
(k 5 7 0xc3186a0aac61c6446d66f127230cbd569254cb4c5155a18b5b4ddfa40cc36a8915164ac9)
(k 7 10 0x202c912f8cc6cc112f54925648264f31da48c994854b24d380d145483ab0e323055642c92aa46ac659215a4c9e4488ad61a55a7391a64766e3249ec8df21572334c48e5ec99c824661a5ebb2f4f42e49d92eb330e5e30d2b398cbf481a723251b13ead192fd1436488759b567a03aa6e72a2c8c264f70397880de5492736750c60a3b0334e96f1))
(br 92
(k 6 8 0x26c4f8d5499671909b9c8932ce32fd095338b12551eab232929aa26d198a8819672f13925dab3d7eb2418e2a3f52513e819d67a06b4c98d0313625cd6939784f95a4ca6c8f32d2af1)
(br 158
(k 7 9 0x649a66b1aa91a6ccb0d64d99663152789aa7e89292a674d9213f47eb24f10fa4a939464ead365a7c197213f5423f5562acbd0917eb2de3031210a78cbf54227da611ea924435a5c87648d52b4bd06b4289f6aa5ca71921966b56a1de2b3)
(br 48
(k 7 11 0x65ce49c9aa608c32329499c8765d2c658cb9cac44d9295082cd5a65ce5a620294d151521669ce592186659673919659c56320bd295a64993c6598c65a7c94c0de32f0a134c59a5c4bb255a23264acdaa14a4fb4d9721)
(k 6 9 0x1a73928a27c65b262a465fa0d633996d30cbb3b2672b11263184e5934d2f4ce45459b24f14391d45455672fd4652f2f2321ec5050eb37884d996671669769859a5c6988759d059321)))))
(br 155
(br 144
(k 7 9 0xc92f43da5ec51424651d62bf43251962a1ad5081aacbd92850a64bd97a6c868930d561dac789ed8a1aa831aac350a9c7e84cbf45e8574c90f25356d6325190ee2b97449ab6a4842c65019da068797acc9c9324ec996485292253ace324e61acb)
(br 151
(k 7 10 0x2a503206325729490b34c15c87b4b25f31506597367197538aa1e20e06f108311ec32ce1e26c85a3ca2a46619dde301136418ee272b320c9cb4d0e26ccb196d322a9caccae30c9b2a221eba9ca0c5750e324570c2878aa72b38583f58a832728f2724bacd2719)
(k 7 11 0x22a2e6a211c55a3e73251a64d9066191508547ce52653c648e93911e4194efd8cac49c8cb948d5304cb8e8c30ef0b29c61ce44984e4ef0b24d061dd4ed5087318ee53b2e334b06496685166a58c93914262966f11455487910ac99c8c930de28f9281e4c99c91d78c94166859c9e3196a82ce3339232f1658c915a2cd636483eb54b39cc65fb3d)))
(br 101
(k 6 10 0x2864bd214d9fac92369784d9fb6791bc423677a382ca1eced324246de21631b69c041633b69c341e34b12978a773d18669cbeae1772118691bc54f19)
(br 161
(k 7 12 0xf1246c92aece12aab4799c42e466482f672792729587887b252f255e2772ce0a1324fe4e4a9a3a170f59a1c918874e61f0d18221c59d1e3b9e61e23659e4aa96489b51ca3ace3c885a652a7721de3012162ad1e4f455986950f215cab30d2a35d9cee4f441d9cb3acd0f1921a12a43c9430cf3018789c9873d11d4a8bd9ec05e21866ad2c2b4fd0519ca15863f4f16acf47eac632a7)
(k 6 11 0x10f43446d262731b61c648ea3214787a1e4a25e360f134e4a15a4c9ab3b8cdac9292e4654f1b9080631bd535b43c3c22b6743b4c15a4caa48564c0434d0e43c8325cee1a63550687b3c665eb3))))))
(br 135
(br 83
(k 7 11 0x4baf46a962a91aa518509e325898771aa5e9214cbc6866f1291470d9c8a1c3582889196a8c544c78d0e468712124251c96861e3038f8991327911f3c57aa334cae2c4d5125819a651842a8d669937852d5981c9490a3260a72f109bc6506485250ab1959b550f0b17626e799c8316868778850e422a64a42cf18ca1d2954c7628d11496060f1608a16aa1d66c3)
(br 67
(br 89
(k 7 12 0x9ca8692c34d524af10d523e3e4dd571e343a3b0c6082b6035724260cde824e5117c8abcddab3b226928651dc3f91d3942982478fb10b1323e52192c534c608cb471827f9b9251157cc4c62952324fef56acbc56a4a6084962aa16a880c7c296726ac65e30b)
(k 7 11 0x54b0454a06324f1a19ec55d6764a328590d514d510a4895af162a8c92856aa6ae494c134c2ad820f6f1929aaa9a387887b64aa4bb97c4c918609aabb9782a66ac13568e4bc6a8a960d1c928c56a92560c2e6e8324685891a5ebbb38d3186496070b9b92342c91a06ab23213b3cce4f162a16a3062a1462a17399f8c681b0e3e8f27615ac34de7228a8fa52c3888298a314de29b9fc47aee5efb))
(br 75
(k 6 8 0x186fb28e2b45da665f13081b555623d871f07db0d0a47e22568629871f6aa5426c8f8da2220daab1)
(br 59
(br 85
(k 7 11 0xbb2044445192b398fc8c85878a8c5192b238f8609ab2389d5c495524c91327685c0daa44d0360cdc15321608d528681b066e40c40d826a9e4315aa951213093534cc542e728193542cc578a8e3e1e32512547d523d536152f59ab044a521286f154b562747)
(br 79
(k 7 10 0x247130f191d9c8d91b13a599932578d1c6a9822a4c1226f12e92a751232ae3268f134d83563e7db25466992f1a7471e30b59a644c8a2a14bb92a22185395c9434953986828c958fa263cd1e3623f3926a44e8f1b4bde2bd)
(k 6 11 0x64a6cf12a627472eca3828a856493235499549a7478987a93aa31aa609527893534d467b8fc8c518a35288fa8c7b6a8953a89b40cd307895e3ea3146b34c9371471f11f5195d7b0b)))
(br 155
(k 7 9 0x1729b1fc3e9f62645d2c5362c51e5708f3f8c14e503a38fb20660a6c4a90358a3caeab23a948bd978aca3c4e51f778f8672ce8ec31562ada627aab6192f4953623ac1232d514b566072517b2f419670b)
(k 7 10 0xbb4f99255cd445856b24f6354c155aa45189555b14264c15591322699226ad23ea364a6c1470b59a261013c478a7d37231670b8f89d125b3aacb91728d9aa59cf192946b313a5c899305035583c5469f59c7c129649329b3d83191b699e2b326d3e4943c58ad5136c155c4e8e67))))))
(br 79
(br 75
(k 7 10 0x2543b97299246ad35422a78b2e4625b015991b3543e52acb61c644c9aa24d5aa928e4c9013ecb35692f15a5f40490c4e2265b4c4cc7565abe2269eb2e461dc5c8bd499ac8993d55636b3978cb30c65c8c9193d78c4e8efd)
(br 67
(k 6 11 0xc38cb54196928a9a2c0432e46fd4e8fd6ab247e8cb1faa311965b0d3afb226232859fa775187d195130d68c9395153d7ec8d9659bc40f14ea8ceeab)
(br 59
(k 7 11 0x9c9827e952ab25a2ae72789fa1ab2d4e4fd3d8fd51c8c3c6461fa54a7451bc5f72f2168c9527e8429530142c85a5e91bf59248c4c97b0b69885a74c12a48992afd5584961a254a3808a2bf627231a6598ab51c2de357216549fa42ca2c044e50191bf59213980cd451c2c91bf4a9558a2a4b0128b1124689bf496c6da6404b3226a91662ad470b096c6c59c9602d324689bf5e347)
(k 7 11 0x42c8ca46fd2028592f57d237eb248db4c42c3e8f2fd4daac8c89b48e024bc44c955cc8dfa1ac3aa6c4cace16f108abe455c2c42953010cb5c86b51bf59214640636b310a7eb2da61fa6b1237e9a6cb12569acde21157c88580a1657d237eb2448d134daac2acb332e36d3101598b36986b2ce1612a3ab2c6b7ebc4cf47))))
(br 67
(br 100
(k 7 11 0x1962b4cb7d86aa5f193ed67151213c58a54c4c18a78952772ce5e28a8518af128aa9929453c4b365c04978ad03dd1d2f3bb5553031356188aac4f935490cde7632c77a3859cdc598eed59789ab0c20689aacef4720640ca33b854d6432a449cd14d559cbc3b8a6928fb1de0212d515e27c9de2618d0365c8caefd)
(br 128
(k 6 10 0x32c7ea32b318a5486516737187457ebec2cf392a503478a3314a9152fd152c13baac0ef0b5195a4e5fa126fd2b42b4eea36293f15303054a964650ca39d90328e5e77609962833b42d66f1)
(br 86
(k 7 11 0x206cb21a6aacc3f64a89996166a93e50b3f66e32e32a10cba2897c8515272fd9bbec0a93164a50d970d0ae2cccb7cbf6761fb1318aa332e4611e358eefd1497ec0e5e2466b146770d7030659bace16f1)
(k 7 10 0x40c91bf50b3ec17afd818b385bc447aac6587eb0c619962a566d5508d5304fd558d53f5031137eaaccb788608c53049547aac65bec7e885a9646498fd81bc672750b37e8fd658c132c85925869fac32b2a0a527cb55421470b1fac340d564e4cb1568ca72fd7d889926216a744d46c51fab31036ab2de291))))
(br 85
(br 59
(k 7 10 0x992163f586951528994619478d5d2b1d24225491a8ecf010a391851d5e16c90d530491bf66e2171d146c9ab9bc64a4240c33bf47ec7430dfb014a89fa730113ac951ddc90878952c94c89093b01206c90c580992f151913434519870b18a1d687036a878c3462c0c4dc05822429ccdc576029cc8c4060628c959ccb425602274ce44ceaf1089ac8a39e8551f64289b25fb47)
(br 75
(k 5 7 0x990be0f23dd1d36fd2462447b81b543f58a5ca06202c51d48195d2a1fac5255628f)
(k 7 11 0x172914d8b147b547da26c10c20f6fd7d83dd9d034d8fd081ce4f3590797eac4969827e8fd42c48c0e733d4787b112a30899eece81a6e8e5710b354c1122fdae8d5246fd8a847bf44a9632324669c2e72354fd1394f5fb2327b0b819153e4172b144e46fd08f9fc2eae3f4c51397e91122691bf6ce3049e972fd81a6e8e67)))
(br 97
(k 7 13 0x19647c0c28c8f6988f0cb7dc853d28d925702529196a42c51291d61a25490a45aaa90eafd509210958daa4245460eb0b4052b3910a23e72fd698d53f46aa446aa52a32724bdfa8f649dc9492246490c2cfd3a8908759cc2d01272fd69a9c4350a88879255aa6588f3552311e255ab390f24ab2dfa97)
(br 73
(k 7 13 0x3c4fd3ecb306ac851b59a5ca7166699e240c78ace6e4fc4e5325ebc54f0b2167e966789a63f4d3078ded93130c52a4fd324ad89bec5ca266998c102fd2b5f617c9b64c0c338fd328ad10a44a726764ace6e44c62be462becfd0b93598c7e85f62c0c40632628d52255217339192897eacd2f2f)
(br 133
(k 7 11 0x4dc3c4d73f26f031322f5e251c51af4818fd3c626354f1518f5920ea4cb24a3af5a677123a38fd48606354a3946992f5e2a71033a94a28cb34c9375e8b344c4d946bd07789a065989b1dd469964847acc7eb244e490c94ee2a451ce4f159a643c4d65983da4478a429928ceebd6995c0f151a9451b26763047eb24d53a8649dc64c0c78992a309cbc4eed309cc6da626efd214a9648a378acd326f)
(br 145
(br 61
(k 7 11 0x1925729c34cc92b94e8514e2f626f11aa788d30ea949134cb24ae15a6a9fa4d1fb1332d2e4f136444fd09b5ecbd2e16278ae489b241ad2e404fd64d9cae630fd6a8d35e9923f4b099278c065e1faa10fd5eb4cf10f180b254612d64cd4d3192a915269bc4405325e9715847c9717895d92fd899dc6aa4aa28c99c8b10aec93ed8a3c458c045e96264ce44c94d4e52f6495dfb03)
(k 5 9 0xbd30481b543ba06991fad307d14e8133939304fd274f1808a52643baf522a31facb))
(k 7 11 0x9bb24fb1fa26efd3eeced30fd698d3b38c6671726593532e263ec325fb4944ccb69a5c7d9e252880a26f15e90150c7da8c788f1548f17ec4d92770912b66e17a6f0794c97b3778857132a59dc0851d5fa54a64ef37649370ea51549485394c97afd7d878b143c4b99cbf52f03)))))))))))))
(br 83
(br 105
(br 143
(br 97
(br 121
(k 6 8 0x8f0fd8dae63f47bd143f52b391224692b21ad9dc2567210a4e52b572435b39a7ca2a724e5fa14586936432b)
(k 7 11 0x214559de72203452029b95739abab41d5ee2034d2ad9a2467227d0f27e4fc2c2448966c06aec10799c879609394a895c059a8f034c34465214e61a914069a21f3f94a8c4f95f87860a7ca3cae025554755c335213a9213353f5b85c6c2753e4e5191a52207980a734523d1b3a89119aa589fa483bd5c8f9c9e48dc6556fd))
(br 79
(k 7 12 0x2749184f646f14d9e44350a2ac42c6d9ab10669d61619a9123d561453c50a244cefd32e2e1cd1b3c439a747ba4532b30999c8f733692406aa19b0b2167515a3a99aab10d7bbce821218d9d486a1447a3655b35423f4f310139888bf62e1ce461ccad335564f4ab15b3a9cde74513d79885ce55b0d21679932486bf1b3c842ceb3d23a98a7a92c4c4c923809354e53d85b35e2c1)
(br 85
(k 7 12 0xf2fd2365690102ac350b3cab40aa9cc2cf2f37880733bc6e1699668b14643f88eb34ee992721d4f32b67a19b0b2971d3b9e5fac513a46912232cd489132c4914c89147acc5083aa250b09ef3a087f24489898990fd44517398aa489d44891ead3c89323c9ca52910fd8e87985a659ac1)
(br 73
(k 7 11 0x314808a38ea82c10ad7e8fd95b2c4851b0f1a4932fd2761e4cd3a91b4cce58a1d43a8f19c93d830b0855891b5144295213648c34f33921a4e616f11393ba56fd6288893986d9c4358a3c4ea7723a1ef0da09e32b60bcc488a342c409e2fd6287ec750b6090d15a40bf4a2bcd6317)
(k 7 10 0x264fd20252b04b121a182f116146ac5fb1711e6295a23d494e5824dc66a431b0f2509354c53978b048d9e2b34c84050a4cc6d630b10b2166f24257608f728d8a314909eec1528fd1674ae72852a46289ba1b3921b451594f632fd4295c272817e8c53c952428fd62f3)))))
(br 135
(br 121
(k 5 7 0x24a94b14162859c842ac5521217aaac876098737)
(k 7 13 0x2ac8744ca32524f986a925680a1a2828730e52852568ea022acc394b34629823e430ea71913f010879dc350a047a64de4dd0d4390d4f98618b2133556c17ace421d82568c545c21e6f0b4c82651ec14f859bd5564ad87250b3378b34f92b61895b0c9f50866aae761bc4c82859a9960a7c668cd60aacc37ac6c3d5822369f1825888f66aad6613247a369f30e5711))
(br 123
(k 7 11 0xfd6292b5892b60cfc95a46304b385a3c3f58a60917659bc6590b45d2b60a4c465112730d9fb0c8c92b86bcc30c44d17abb048893af3988c33054244d2b0fd496ae4c623175991e23cad24e89a5655e2ec13ce1a9f)
(k 7 10 0x182f3182f93f51326244dfa3061acb060be455bf4f3a48f99d8b12acf3889fc8da9213a86a8e273f0858d850be49ec3486c4433886a625babc4d821fa1cccd60a84494fda4892be50d3f6ae851823f50d4288566c456611b5084ecad66fd236f922a2c49129656962799cc35969f))))
(br 135
(br 97
(br 149
(br 94
(k 5 7 0x19b072221e4e21e31b3f91b62a14ad1060ce4ea0c79388f11fe789e4fec1)
(k 7 11 0x609aaf5182a1232908ba9ea711fca91ea8d9ca14286868d85498a8513aad24a9a9ea3fe42c13c891236a911e569e450a752a18a3c91a8541c41a6ac1669d4788f160a0e284f56a8788f146ab43c67ac144646870889576aaa46aa446aa229d0d242942c1438d544454a344e8c548952a14a8a141c928fe57cff468a9c1d1b62a14c14459b29))
(br 161
(br 94
(k 6 9 0x2145164a791213c9e2a30f186a2a88a42524ac9e41fcf2b992a74808851e64a83b343c9061130110e41c96163e4b313c3c9069f38927485352430d47c335563cc94fec1)
(br 80
(k 6 9 0x4842764a2a50a2447baa5aa1527bc9521609d4838913364a889aa60aac92a222a4455217ba449fa75aa24a86aa58287067598c12a53ef3)
(k 7 11 0x28290a329130454a34a2a421cd3e7919a232d55492111e56a7cf2691524f89ca427ba449d6a840572796096c27459d5a4e9e48da288d6a87914ac112a90a744e94a4692acd558a93049d79c44909398c846bdc46e32cd1395664a8c8c5a495927e3e793a87c90788d1490a228ca1a8d24a8c8ada4bc50e222831ee3de723dc9d122678ca34418ff223454f9e5e685)))
(br 143
(k 7 11 0x142d54fc92a4217a799c9e618aa394c0c5490719a8f3ccf29f0f27b83c9428760921244a93344e4f24a51b3510f1908cc6d11668d59097f10ea4dae730b9f94c4e89c9e58a3ce166082159a51b1443c644e5216a8876091f0b9f854b548f0795491a851578587954b053e3b1aa8d91b9a935465e6242f33051baf8d546c9d30616b3)
(br 131
(k 7 10 0x2534724e9f1479ba36b30a992a320a95098acd9491916d94a1462af4f58dcfc2a5620c5429432918abd51888c9d3710a5ece45ecd45e942234c542ca59a4a5ef530c59284392a66aa408f399bc8566b165211e4392937dce4f03)
(k 7 11 0x1e7214641fc836090a478c123d0e122870a943d1de72510a5e8bd13a21d0a40d9a8f929290895e90a7ace4284bd59843c2e0725608b309d2a64a09d43c66aea10a992a42f56aa36122609525e9252af1942acc5443caa494ab29d92c0de737)))))
(br 89
(br 85
(k 7 10 0x11b2111af10d590ac48d82ac0de66a846a64d53ce269d11e8d913838f124292c0ca1272f579a44224aa23e819d5222249140cf11fcc58983fa24a11429143b048e9624691b4783fa74388fe8da4582cd)
(br 79
(k 7 10 0x1aa8891e839e69d19a216cd4e90b42b047984893af38f812d82871258bb350a2643366a855ebc446d0a12242c6c8dc9616236850d5a1a36c13ccfea10853cc3dd1b3ba652226a92a64f33dc175e7214e91b23d9a8d)
(br 67
(k 7 10 0x47946cd20e79a444c9191dcf56aaa4a09f2858f51eaa96ab04305fe6a83063ed57991f10b1985bc41d5826a8f1215e68c87ab04d5496161a4609d448529609168554a84214a97989ca1479a7291334ca152f37f8429072aa644588190a992abcde22151e286798999ca14429162abc4a391f2333b2a2f52a8839e66945aa5aa8d)
(k 7 10 0xa096246c7c78962274f146c844e9e31d23a6a91a9bc5c34a1649529485aa1dc8b11628d3a5f4686ac8563470cd28e4a28cb13363646cb108ca163660b35fe2c4d524aa1a36588d546d2511a42ce546998582aa648d294274a9469745493b1309d8c86a93a83216854c8909a57a2648d9a4485394c88fb55525546a8de66f))))
(br 121
(k 7 11 0xf52f67251d3b90a530d252216729dc641529da3c9413f27ac9ee4644e68f2547486a7e970723a1e51d1ab21868559dc3c93a524aa9f10e23c7b1bc873c9594ec0e4a0f24753a6a9dc484f24293a9f8cd0c6a9514697a4745e964a117254a530d3b821632232854690d3f13)
(br 131
(k 5 8 0x10343413abd869196aa0c8ca344d4ee26a77898cd51e06ab2269f)
(br 161
(k 7 12 0x2ba64bd08160886b0438c95326a9bc23292a42992f4ae2428ca4b533c4d537c2c13b031327c91b2b1f323a283ba073b86826ac191af5e246420e573b6aa1c609aa2343cc44a14c97a21a992f44c88547c44888cd4ca84e69f13a6a9825082ab057a465018890d474569832149606ab)
(k 6 9 0x47c646ac342991f2520c3d4bd3561a1aac51ea356770d43a8cab8355ee6f2068711139a7d1e4ec81bfc5e8d54684cc951110a889ead554c8cf72b13e559aa1ec9f1ea5093f471422f48751c8e4b13))))))
(br 120
(br 127
(br 102
(k 7 10 0x91c950720ebd1fb0317a468bd838ab40c934788724c83a369f4288524cab11242a7d82b327e9495681a3617b2b08550c65fa1130115694c95822148c93f52652a12f60ec301d63a7f4c93e48d762449f5991b405070d27c9234fc7d7a2531d40494c948da4f07046c953a19475488a142c6586cb)
(br 74
(k 5 8 0x2f4798f35e92108ad9e4a27e33236588ecae06bb)
(k 7 11 0x4544fc653a60b2c286214c595bf4f38c9764544c4916197719659e446c34bcd0a6a9032a58640d76236916588fbf4f3354cb2ed0e40ca4a06fd2b44ad2e81bcc8da32852ec5d95a5eb2cf33d13a234bd27e997e9aa47e3612f1f11a6a93f2b11687798f32065e8674adfa8d90324a42a85e6796195b1fa6acad76264c312643932ad2ec618c33d94b2f53e2f50e0799897d254ca759721)))
(br 143
(br 101
(k 6 8 0x24ec12cc4393e4d44c5f2fd5e9352649a9fa9f60c8c598b317a4f2543f57a794b9271664bc853a44c4f8ea42cf582f3)
(k 7 11 0x4698a331bc970c13f626438912342448d9ca8e7166aac6687eb34a38e9073f522122871fa7cb345e982a39c9350cd83c644e90e1829f994552159afd4fc5c306724393e11b30526cd21e6e52c9f4e487146993789d2449a9fa60b35570b08d4b855a444291a6aa5c9d908489531b304b293e4113a4b9ae262aca90da42b050e46d5758d5b1fa86a735f25d46f3))
(br 131
(br 79
(k 6 10 0x8386cac28587272543045097a42cfd674b02927f2167eb39285e9fc91274379063f91a8532c1fc8dafa7ebb98c4c98a321fccb3f459c5e4a24a8cb0c468d242ace6acd)
(k 7 11 0x20279c4ca33345185ecd51966b0c465e6236cd61b2c33566818b32ae2e4a432e972549de62a6bd0b35eaacf3af9fc24ca140d17ac89594281b0d1766a3c95919494595492245d19ac82ae8f258990b0e24891aab6682f6630b28645e0689aad764352910b192729288d12242b16520dea1272858cb35873f))
(k 6 11 0x4950d4ac3cd3f1309f609fa79a843f4f38989f95af49fc0c8da724adfa8681a4f95e9bcab0bd60a1cfe28c81b351e122871facd44e7e484ab885356629fc4c429824ac857eb353eb3))))
(br 140
(br 127
(br 101
(k 7 9 0xc3489771517627cc348c8427d665892b61b34244bb9e8c393bf4498f75993952d213dd86079a7e96c34e9393f46ac8452e2ef31eeb35d8aac8c932aabb24a4964222e7257e367baccaf88594b0d9a8d)
(br 93
(k 6 8 0x95bf5073ccb30557e952d518635462b0d2e52d391661a5aa79c84cd46a147b8c3669212769fb353214b46cadfa08d9fb360e3dcfd485e6a1)
(br 97
(k 7 11 0x214fd244a90cd8384b93a752563367f4d7e9aa3f442a9b217984ad3ad5256fd24210a792764ef3b2a84166f34292b7e88ea853a2ccc518a971aa3dde6a154850bf44e50a50c1d9b491218d94b1e7214e5153c8fd3cdee244429aa8d5488f1224fa159a0de4fc9c9099aa5a353a3cc3cdee66acc9091b66cad2f1f)
(k 7 9 0x2146aaa4548c521522fd1fa4e50a3548523552b11637e9aa27b1f8d8851423549dd451aa90556a834a15629779c84274a94c88d42a3624dfa2145094346aa449a5de6f71624684e54a778382ae369cc7c93478fd13e9cc1c4fc6d0acd))))
(br 143
(br 97
(k 7 13 0x56cfc1ef0d46cb99c9fa912429d083a14ea2153a5c9073f5aaa909ad7e3694b343cd153f5224347993e1dc6f48c6c7ea36d5548f926ef31fb1d22a914e91b4a59aa1050a3cf21fa7919a0e2cd59c6c8391d48dfb3f4892724f21454cd4eaac7e91b3b89d46c9cbdd6646cf9236fd9584890d42ce49ea72fd0d57e94d86c85e697)
(k 7 14 0xfd1e68ba449d12179a2e9719ab1242154859c9e63cd1b26e8dbf452e1a21e6e7ba3739489214e879a147527279b55522369313a8dc2c839fa9cc5d9a1fa911fa85b343cdaaa9509212c4cd09d3ddfa908d5154f79cc5c7e86aa8c2be5f46bdcb19c90d274d590bcd2e2c43ce42911229d08d2448f838328ea917eb3556b3))
(br 123
(k 7 9 0x20e8db0c86bcc65c5c4de163f507498284df1742d760df07524438a541c4441d76a161cfc418a9499e61e6a15d8f365a3c48cf38890d41d863cc9927423d1b2da15661114eacd06334429e6c308586aed429f)
(br 131
(k 7 12 0xcd2a6c31fa51833a37394291b5493a2728d2159ab30fdac8fd21446aa56245cab30d9a8f0c3508933548d28446942bb10650b0d5212661aa42c54b4697661a1672162469ab172ac54a72c37e8469bc87216bb2ac20d0a2ae2223a5d0a99be3a7350b0d9b3f0f2428a12ad224448532d3a30d5216650d4d1b0aaa2b3150aad9a9f)
(k 6 10 0x1aa356273f23c889e69f10b9c8429214e952d59facc7cb2c4e53b164c56a91e4aca14f9372728f2569f23a8991d44daa9bcfd661424eb5596fd)))))
(br 145
(br 127
(k 6 11 0x8540cbd1faa104cb364a6a9037ea348182a67a4a5ee5252966c946a9827ecad423f4c15e8971fa7929666a74c13de3ec31f230c9d1fa3c8fd4e90d90aec95a025d92961b351acb)
(br 143
(k 7 11 0x858f2c109123d82cd0d55498a9719a62881a5286b0494b551154a84a291166828ccd9fc2d01147033de728d08d5c91d4c53d25c9eaadf22449710a1b51d9f9ee8d09733556799cbf44d881b343360281ce51a4445e8f260be466ce5facb)
(k 6 8 0x23c445fa50a7c7e90d9f8fd1fa673cd3f1308d7ca1a7e8c12c51e0791329d5da353ecb27e456563ccd51433f898f50f398a87111fa46952a14f888cfc50a7d86f7)))
(br 85
(br 155
(br 97
(k 6 11 0x27481a4ec111d9f8a147b343c885b550320721455222067945440d1a93c853a40d9a0ef0119b3520281c9c93a724e59b0b60c7c3c879c0d2252d214e83bc1d9a24f2110348b3582ff)
(k 7 9 0xd590ac40ce6d1e65558bf483a3e20279c7cff90a7481a0e7f91509946c849e93a2651afd8fa448b9398f91747e960a1799231f9e86ac7cff9082449e3fc7e26c11fe81a361f285c7c3f94248bfd82046c7d22f90ca46ae5fa2e5294e60ecd))
(br 131
(k 6 11 0x27d3f40c9ca069f8c18f9039389faec272b34fd039293f93b0696872c4455662ee7e17a50aed3f13)
(k 7 12 0x79c847922a45479c8586910f390893c547920640de72161a7440d0b9f93a3ca228db343cc9b1e7278895d52d3986856a3a9c99b3f1619face4f2baa5a729399a9f11146ebaa5a429c99ab385823cf350cab2724e5cc2e06c113f4eccd92846e4246d9b25ad8c10a140e4acda18484f259a4459a74cd0c5295279089f1729166b063eff)))
(br 97
(k 6 9 0x274cd23ac10f71ff214e87f92583ca59a8d11b039cfe530766b1423a86cfcf73360e0eac1216d5242f38f8909eed541c1ec7390bcdfea9)
(k 7 9 0x41c9320e3351a548f92931d7ec5c8e91d23afd8fc2c21cf73f92111da4bf63ef30cd609216a92b24466c75fa1be0e2c4f70977e9532179bfc838609cd0316266acdfe1626ac85e622e7fb351a11da49f33b1f2a491a49c5c1d582668f948a3aff11398a928ebcdfacb))))))))
(br 123
(br 105
(br 71
(k 7 11 0x6493779c64929e70d0ae47cf62721f4697ec644fc5592ad088ab5264949ca530d4449c9fe88b2d4a29b0d3ec3a9331f4fb0432e3232e2a10b398892b24a2145250b538c82da74858a89988cbd3e09f9289f8ca149c9921931997b2c4e48cd8cc71f7f8296231907521d0b2f08543cde16b3)
(br 79
(br 89
(k 7 12 0x22319494388fd214c1a4c5caf925a3c4c4884ace6fd15a1cd33254e89d23e736088fc443fe3e45e56fd21a4e9194e5ff250fd23f114650224b194e824ce61a3f42d5c45519959134ad1f23e408816691f49452672814298317a299c46539232858591310a3bc968e23292a750d8ba3ea318210f4468b4942888d263e0c77f2325f0e24ca322332ba4c7d3a4648cc7dff2f)
(k 7 11 0x2225698247d7a9d07b60c34145889fe2f4a0b061af3ad848e3e86af44c53a86b06267710d798b121ac189a0c47cff1e70d5e83ce231f2628fa04ff1e70d60a6c275fa22e77568ad3f5114bd8612b8ba3e2925f4ebf48fa1a1dd3b115e82a53b210834e87720c5f27473a2c445ea228bc3582fb))
(br 75
(k 7 11 0x1971321a8ba267f1963f5119191114558bf4a332e2e618b12522f4cba2c4426f395e9970d79c7c32c99598b31662b44cace2b373283cccb8f9f6bd1e695a3e7dac48ca223ed1f1f695b2e2eb3408fb2568f9f6b10c9197174463e4adf6bd2cc64926ad4ecbc7e95a285e68692f598b31662ce5ead16645c772cd5a2cd92fd0bd2c62e1875b3bbce3eff)
(br 63
(k 7 12 0x4544ae2a10af386ac44be221699da6ea9bfd2f8aab479899196935688f881276572f3fc8fa564ad374e61af35e92f23eff15b1722e95a1af358a6c8f8ad7db0c4bc43563177da26193173cc7d9973b8fa8c13a8528d622154a28d2f8588fcbc86a3ecb7f832542fd14950b0464a8c97b2d0eb3)
(k 7 10 0x2c47e90a4eaf487a2643e56c1054b061e64848af445dfa45e5ec97da8c435823f487c45f6c310d7f9462228acbcff5e84653a9bcbc3cd168ba1aff58b2c58a164ad0b878fb4ac32e57290912a53260821e4d4c9950a45597379792521e8ccbc2464a325fa60cdc1923353948c665e324919bb2dfeb3)))))
(br 101
(br 100
(br 63
(k 5 8 0x7db0c59bfc3d672969fb0709328e3e618c322c5895a5ccac9497a6190eb3979ff15)
(k 7 11 0x44d170fb8b8599c62a4553712b8aa76332f13a272a29aa8ac5c7dacd471f23222a9159bfc83a262f62e454569665c93a2b4b9172b38ac665e3f479a2ead0939588a9aafd8bae4a28919a885173158c846bccc37eace3e971fe272fb08525e3e4e5f6fd8b8b310a4eac459885589c4293177dbf62a3fc79aa71710a48acc4553ab112a13aff8aae6328f))
(br 125
(k 6 8 0x1725888f9fd5a931438885cce6332f09cab63e978469aaad1262ce732f4b8b92ccb116658d4ca9aed1f17119978b38f8529673909159c7d2e2c422a754e922b310e3aab4fec3)
(br 140
(k 7 10 0x5895a275e6122b361c7c5999a11548acc46aee521e6b12b441aed3b2f0f3335622844187346a45661072b2cd76ff19a9c9e609d9bbfcb1a7279cbd06256cd1fe833cd72284cd19b3922e7fa0cf3588378b341cbcad89c9bea7175da3c13a870718aa4d5a4dc8aa4d662ed3515a9aa4ca58b87ea5ead25e4bd32b32e486972a5798b311f59ce447d4a0eb1f59bcd8697)
(k 7 10 0x2268b8c33cd675f20f2f0fd1fab92ce2e26ab361830c8d7eacde71f20e45e56355e65d879c7d2f0ad2ce2aff079af5fa971628f12258839a1d5aa385e9663e55b15978c116656c55fe21b2b19a8b24ab3799fe6ea1))))
(br 97
(br 125
(br 79
(k 7 12 0x11f5c9fc608d5489c44b61e2864e4665e2ccb91352fbd63646d2f8882a6b64ac6c9d1fa51ae45c94954b563e630852b49da2893c1e1a0bf1525f1114954c7daa8720e153153f4adc64b98f90735498b05ea1765488547d3afd3042a62ad5a49d41e4b90be85304c6194889e4e25243cae5fabd)
(k 7 11 0xa1122ad1074461a49d2f47daaa920e27311978c98f8a33561e630bb325462230d2228fb5552465112232f47d5a770ad4887ea224de0e7354acc88842d4e321fb11a385cc6494c4672294b32ce3b862a14fd59a463e0b342c6c979391ea712168e29294a16a7071538cc4454888a3ea931b561e9706a947493d459c7e2a236f58689ac7c8da5ef51ab2d2928fca61e10ead292a1c3e227f))
(br 89
(br 75
(k 6 10 0x4643150797bf48c85499a4ecd464bf63e47d2d839c48c919979198d8c90fd64a324647fb258b5b1e7498f887d1c5261f5383846d7c5eb148690f3fe32f341e6e85)
(k 7 11 0x3d51121af321c4e885a1a0e9f0ad4888890a97a0e79a753f1915233452de69d19a0bef35c53a854f8a909d54a148fb04ad10a608f547cea13b252e5e69f15a32a1e1e8d20e4665e8f854ab492bce6e15a91214c121aa987885244c14fa8447dfa8387fa2a7a9fd52c9))
(br 131
(k 7 11 0x3cc928a8aa61a8acdc2a61a4e8ad5092f19a4e9533f41c64978a147cc647cee4667ec90a30d5434c6434d59faa4a650c45552a141c3c18a869426312264d4ca62a719978f305cce5e719053318eec98f8355521eaa4aa49ba84c62f6a6532328387a5c5e9723f542284549426f172978c88dcb442c6498a3f1564a1e127ada5cc914621b5b29a3ad4d2f193b82861b19324d6324a1c3c2748586c65069f)
(k 6 12 0x29486aa486a1ec110e434eead2322a49786bcc2a50e1fe3cd731918235552a11aa7eb253e10ead1526687591a7c54937569194dde6a102a4a53098a294eb199c8adc65e697324ef1f))))
(br 93
(br 79
(br 125
(k 7 15 0x4542162b2310a96c5c8792d29296a74b98ccbc90893d1d1786b04254b99792717b238a85ccb41f53a1947d26c6b1de8a54d1e5cd262e52424cce51a74b989bf444c24eaf97d0b15a48a4c5c26d325cc565a44c93c343049598c5dead52465265e216320ef0f4647a9396a9238aaa43aa6cf20fa4c90a4a9cc8123d422648b9dc4ca2e8f46c44958b93565a063a1c465f07)
(br 131
(k 5 7 0x4348ca845c9aac922a44e5a8ca5c928a32ce5e1421dcb346c9486c65e70f)
(br 137
(k 7 11 0x1e67726c8c927465e61725fea7190266a6b32e6bf2d7ea5c7a8b9354f39690d123339e6b9355361e719598fd246c121ed523243caef33ba3433622265fa7983dc94f386a84468fa514a4cd47d4e9721f46b10e8b9ddaac9)
(br 89
(k 6 8 0x2152524ab92b63d57211e9992c3c4ae1e2b7174aca4ab72f8ca5c305f24b532a4879a5e858c842d2443d0a9992a848a92b1ff194288a94b8bcadfac9)
(k 7 12 0x324858b91bde7191ea8a8f324a9913279a862225466a2b49222b98cc8c859524a885389922549a88725468f5085c9692733a911284f524a734c9115250d1731979c3c264f34be3244519286461e697c944c9e6b91e70d87a6c4c82e53323468995088bb24a992549c64a9c3c649423d4a14c8fd24aa4a148abd423532a121c8d1f2b)))))
(br 71
(br 125
(k 5 7 0xb32a688a4c1192a67f1143c8ca98a9b55ea58d53a48b328c9520d0e4fc8ad4d2717)
(br 135
(k 7 11 0x496b6f325e871924c871133251ea574bcf64bc6a9dcde21b3f2cd0e1a4a135519435e743077519062cc7b9793b2533f2b62b6712a6932f79c1c4287a942588f56ac8cde0e2235073b2a2ae88dabc8d0e152693d446a84f72b)
(k 7 10 0x4ac499e70725c4ae2e8a91583b244382cd074385a2e1faa17f8a4a5b5b49d437989f907070a99726f20e5e0cda8c94a9bf5ff2b49c64889424b53915346c45157a8a9c4437a84778c8fd10a50bfc7e92550c64284f6286a65cc565723)))
(br 75
(k 7 13 0x4e972247152525cc66561dc2750a2cc632852d4c82fd4cb949c644e63254c9d2e45cb55fb117d9191e646567494ae0f2f051bee5e3ee22146fb6a859cbe0e2e50d25252e330724296a531379c3c8c8b316662c644e61e127398cab486b540832cd0b658cbf656ff)
(k 7 11 0xff1114188391197a648d94a1a7fc6450c6aa0e5650c3bbce264346ab152b1aa771e689a34a1a1a838382a622990f5869fe8d59c3c6a88ccbd0f3fd660b313a7787bcc28e2e43de6d589841cbc2a4b394c3e0ec91fa6a8ad15246c45073567e28e1e4442fa742156651547290a388b565efb))))
(br 100
(br 84
(k 6 9 0x25e79ca48f9ea1e71f3d4ff1b10a10a8718a429de3225e3eff0799a5294e4236f39bbf50a2162a20dea8f)
(br 72
(k 7 12 0x4d4f918a498ff4dd0b193d45e89f25e3e518ff1fe4993f1b4282663f350ca7fa15e7210e24c97a12f133e8931fc38a7c4f9cc26a048f4290711b1342dea42cf362cb44c91e2649aa3ea35e83fa4c97a1c1c6369f3fc4fc2d0b15079a17370838cbfd0a47d1312f1b11379a17379a91f10b9b89fa99194ddfe851fec2af62a45cf342c8cbfd8afd)
(k 7 12 0x5082e672658f97afd10e21c8f9fd7b150e640a167987dc5cf3479174bc272654694397ca44bdf63ce1e8f438fb43c87d4c3ee2e8994387d14398bf1b4fa14628bd126ad8a88cbcc9ba32930c68ca7c8c89f8da0e79931464f59c91b4bd074662a812721629cc65e68f18a46cf32a7154e632ff4292b1358fbcc95847d14b98fc5c14b2fc7e8a3e8812a9155ccbc21632535458fbfdfa97)))
(br 75
(br 121
(k 6 10 0x23e94a2247e1a2f66b0f11b4dd0aa884cc4e6a28a4ca72aca931f11f27d124cc4dfb2d023e7549aa42649f96a766a4bcff0ffa48d246a644e61a7f93a9f262524aa34ac50b19)
(br 127
(k 5 7 0x97a370f10a498558f94923e999793915342cadfa29a5cc7e3719)
(br 79
(k 7 9 0x2b45692d4c9392372d42a3497a36434a4d4e0e4bc8ac1c5e88d4cc6df646d0796cd495a5e524b944ea607119d734b13a8d9732f098c4d320fa99a49155cd4df6fd14628c57c9942a6b1b41ea615f3885f4cc6c4c8e242895d24aa9d2e65f19)
(k 7 11 0x7ea731f11f446732f0a8bf656292c59cc649591f23cadcbd232d2360caada57493d65e466230f0fd95a324ae5a2932f256a4ce51187ac487a3e5190f8891f7e88321f491194cca412d5a52448cb51f4c9155ecde5e8705cbf63e23f1941c7aa0e21499172fd7d84ccdcb98cce43f5f63f4aca66332b22a236fd445f64544cc6c9d8cab65e93))))
(br 80
(k 7 13 0x692c44a59aa50fd589fe494852c466a95e66307fcad8252ccd2a5e6454a93ed5a930cd3047dbf62e978334a988983171032f23287bce520a979c3e1a083a44cb2f0fd4555a4961f0b1825499a2c50af39b856c54569e71904ca932560885335e70f7fa1c7e8f923719428f30ff8ca159a4852524aff10b0d042d163686bed829f)
(br 125
(k 7 10 0xb11468d14a43d3920d6258c7ad4d5b46a3c46a56568fd0ca304fd5cce488ab65e08cdae7295cbc54a7256d4d1e93086ac451a227e8a947a362e244cd2a42a51e8d06290b2d3d522232a5669965e871fa4bcfd25f194e98230442871488995253b350b9489114bd3b192725265646c9ca93452e65e1cd1530491216a6fd328851474e50d4c9729113552c858c890cd498a23454ca748f8399d48588b051a9f)
(br 70
(br 135
(k 7 10 0xc128cff13a274a931bcc4959a609527f93927494a22cd222a979a3c308994891f6099a42907264a32b4e60308b28552b34c110a7aaa51e870c21c4b92652211fa2a4b111327ca15821f28ca142e64ac166886a3e96be52112d83a3e92c4422261aea966692142c653a9f)
(k 7 11 0x11121547173cc10b372e6729592d79cbc5ca2e79c7c42bfc3349baa6562a55a24c854184dea2a979a3c1850a5bc2dce44cabe851734b4891f5bd5d1212d93f50d068520e495fa79d2d3a22f2509d89a4a41a159a9f))
(k 7 10 0x132589fe6325a28634a172d529114b562f318a8a99a3d5823d5223d5528719a195825050a21725888c12747f28692c2dea2e4cd2765a9f0a525e7fa4d221e656a4c86c4552518f31e66921679c4458a144fd3a4bc36a93372e656cfd5293478cd12f26a772e285a4a2296a753f19))))))))))
(br 127
(br 101
(br 79
(br 105
(k 7 12 0xcd484979474bd1f6690e3362eb3119788998a917266422728c992852752a2368fd5c405258d8638fd1c2b8f34184367a9095c6731c9c2971f31907173cab4a3a4e54d478b8669de362631524f217da0248c90a73278684e697170ae31a97270cd1e6921e4f19c9214f592678faf43f4cd8f91b47c99a38a49e43cce48ca3ef30ae99938a3c9d0e51449aaea3cd44666a98a748ca623ed199ca162eb1)
(br 120
(k 7 12 0x2ed01b3c8c276464d46698d72799355ec7c3ccc38ca463353d8d9dc20cb34ca2a2cc9abee368fd1c919238c8bd304f32ce3e8722a3352f25e7f9291546e6a272cd52dfa52c5c9772f8cc1c10d322466364852d239898cf21324341879608cd25492a7a9a9064953547cb6751822325562b4b4e8a5a74c13a92366d3491a648fbcd724c5394853d09925e4aae66a9085998a744e602cd3057b27)
(br 125
(k 7 12 0x12333a14b3890c5ca9ac72331927499e44d4d52557211741cf26324d765993912661d2e2a4d48ca6b171872790a4412ab92f449ac64e49c8ecbe8a0c393d2c9889393ac62a26b171872790a749382cd331d97861c9e42c1)
(br 100
(k 6 9 0xab2b7e90ab311d7e90a3cc8c4c94b254c65d9235e9864552159a444ac2f4ad93d0e9652d864648525f15066a19872741821e2a90c6490bf6469d)
(k 7 12 0x60aed271f2fd09d22ecd5c90d24a98a1a5721a6b13966c7d82010f679cc95314862e4364e995da3493a0e1179ca4e6b5c89090e8d5982962aa54877ea428d5d9214554b13156835d2d7258c9c2e4bba5a353a2ecb310ac320e438b38b89aa74bb4ca3429a4cae4b193a0d9b19)))))
(br 67
(br 93
(k 6 9 0x59e4b1713b0d1662c49d8b8b193866ac48ba74b346c6495a8e51d3a8aa3246495a74b383bc43c8499e5625992345d3afb0955892748d2b162495e717097a352792c0d3ac9)
(k 7 10 0x8d949f2a10f386b4c4bcf96982753669cbc69982f950af4508fb3c5162643c49149c64b48eec94e982ad2467d9171e77b8c915648a13ec499071966886d9c4e61a49d378ca2c3cd271769ac43248d489153f48abc4c913b8abec6491a11aa52859b1945892b34f1608a3c5466c643262a8ccdc39858b250a48c5c8ccbda6b3))
(k 7 11 0x7e85d9d5e2b928448a9412264ae62a274c13b901324f32eca12327d9a6a593cbc1e261831c55929d5c86727576951f6418834c9351e7254688bc6499235764654246441b0c8d5988baaf190aed31420c7277d93714241c9e32c31424e5277d847e4e4e66f1d69b054acd24e21467154798b881a2b371928ca0632517270c998893d4633174e9172848aa4e8bbec11683939274c9398bc659ab1)))
(br 89
(br 67
(br 96
(k 6 9 0x494cd24a428ea6ac848fa529291f40e42103928f38fc8682ab1032f64a21a496ae8510b92c0d1a2932550c3c47d2b4953ef113e4e61625f5b272a4c2e1e86846c8602d3)
(br 105
(k 6 8 0x669dc33539aba6e4e616851522a442c645490a8cbee5e9927685a2e1fd0b9b8a1064cbeb69ba1632fd)
(br 69
(k 7 12 0x978ca1e7d9932f1578c846a448529846aa4f1928a9454f1a19192151511564a1e326327daa65ead0a09f285aac284c98aa1737928a126e930de24e6e4ba1632fd0fb3a9193ecf156897aa61e207214549b94787c941a5531964b54959639b890cde1a1532587887d9c2a6c7378cbcc406324544bc64fb978509e3254659b07)
(br 42
(br 102
(k 5 7 0x23e5da34ab23e3c519389194e50b07156fd23e78a1ef3)
(br 84
(k 7 10 0x15a8d0f18f88d5061a324ab91fa1a364b030d523e8a691921d46b46a1492a923ccad090a32839db54ee232405259da349792f3ce42c94292581cfc6a897bcc41992d53b85591a7888d264d564c960751)
(k 7 10 0xf30d2d54546aa0e79bc42c4a66aa0e465e622a9cc665e85132266065ed443c6063f57a2724bc644665ec920e97bed0abb046a168cce55a799fa137429064bc64fb0858ca2a47d197eb265e133251e28c992fd15a3ed332f23e7e8858c903a8bce4291)))
(br 159
(k 7 10 0x11a991398c846a65927da144cbc4324f1799197e90f10b19978ad26efd042d6e1e7dcbc9a9faf390a44a091764921788d5192569aa771aaae95a9313d6489bd5d1a858c91922e8c95a465ab3d1014961e3549caba858ccbc62a915617703469251265090b197e9291e32510b1983890943372428bbc454c3de6cd)
(k 6 13 0xdac9256f1052bcc8f14a990d2d52ac1a5aa8d8c86a9a492c0d92355e2a92325589940d1a1d4c564a449b90723e32295e2cd))))))
(br 75
(br 102
(k 6 8 0x1a71f2560ab393c63ef308ad25f678a33070ee34d1b23669ce63e8f1fa4a60e34cf91a73913d6998b018d849c6c58ce483a7e3285)
(br 88
(k 7 11 0x993542326d23e9d955aa1a55b151322658a155aaa90d58c9198d84e6b69dc7da61a71f2f4aafd0f3389197e893568b90e66511a554c849c65aa9d11b879922731f6988ca751b13e9cb4e6220cc9232f3618a4c542771f69915b6ce41bd93211a7310de35c64aa46d1934cd285)
(k 7 10 0x41d1f132d32b68f8932a69f7e91f8a8265727724c4ca167319069c7e7225f1947dfa1fb193c5aa1fb193c5e610b01464355731f8dcf44665e47daa4dc8cc7de63f4d5a8895d1c2b8b1bcd27374588f91f97ab4fd6992b51ca3a825354551eb71f8d8fd192d51a63548556d1f8ccbc47caa6a92b13b1f7893b47e32f3042b26028c864ab4a2a6464a32852b6d58fc6cd721)))
(br 79
(k 7 12 0x4cb4c4bd1b6999246de2bd087b0443d82859793f1f687cbc879a7479091b172789a63048f3ce1f251823051b135abbcde22929cd5da71f23e55cab9d50b19669dc3f5223ecf3908bb1a624e329d23269a15621494e66a95847d1e5250b350914790afd92bc48fb4c21456cee24d5b42c951f1966c5c24485276327d842bec545f68ca756210b350d2508fd1fd0b250ee1bc8342c659b07)
(k 7 11 0x1a48524c7d9a66495c279927dc1c43d924e9dc465fa4288cd445290a8b1548c8aa8dc5c1bd0a324d307548bb2142167e831198bc3c4548583bed3ab10f323317588879f649519379dc3b9258ba0e7f0f13ecee8195c7d91b272f3789a71f529392751b09d304f39ba2ef13ed26081929823cd398ba4c21f2526f1d3f91b55c548ff398f9dd56cd))))
(br 93
(br 131
(br 79
(k 6 9 0xc93ec788792c478a2a957da4c8a99224f157daf419b1d29642e6693c56921f693c552a3264a49d2f10a66cfe32a1)
(k 7 11 0x32458a0c7d8468475cbc4fb4a8549153c93b1913afb58a4c19b3f4188aac59224df68514958879c94fb4659a27f193ed2aa115a4287ea4e934188324c3f50b41af5e21fa92a2aa92bea5a14bd64917106bd55841af41e57a9f88ccfee6937da1c569154e52a20c954e886d1539454f2042b0cf38cd252b9785eb0d2b22a216727ea3317588f112f61c659a97))
(k 7 13 0x81cbc64a2e24e32fd12681b54879e28cab4315194e55a484f12c49d6a89199c9d7ea5c338f124681cbd0e17b2f0bd3393afd3552e9b152588929fac90cd92879306730f095276b19c8b17e89f66c650a24a979254ed45393f4cd22ef14989724b0f3c60619b250678cbf47ea4b171fa9750a3c2f43348531a464997a999788ecbc8f609191631525e4392f09d8c9f28f93a4daafb))
(br 97
(br 71
(br 102
(k 7 12 0x4bcac93bec8cc1d1f0f95263a8a869c7e7224c9ea151f8c9d48aa7224ca10c669a144ae3669c7e334d25612757525039b8a15260e2849734e3f290a4c9481ca51d789a6f32c44cc7f1a63c9831f3b9331823cc7d42ab)
(k 7 13 0x47c858cbf53912626ef15084ac64c923e9b9e4a5428699fb1f157031faa1488fd1e52f3d08d608789f6934e923182fb34c8c9198aa554a3ecd30c1455195099218b230c51fcf337789197d8fb47da74d1fa2850378bcd5b2f064c7dfa4e4fd3cd0a41c8cbf450bcd3ab1))
(k 7 11 0x284f321ebd0ae2ad1b0cd55b04a0a3212a66d5de6d33bc7c25f1f2f55a1493aaa5aa4bc4be4f2160bec4e90a17a6b20c2a49d8c97afb9793949420d0b1966c1c3b8796a91908c9e52650b54f39591b064aadfa0a6950a6cd79b4e3e2c4bd097d251f3a972545394ab55f63f485284bd47c2331f548fd5e9e4388c97e9193250ab1142788286931d7d89ca931f8cb360e97))
(br 125
(k 6 9 0x2c44faf45889f5ec6c0f631c7cbd4f8244a9499432109990af52ead13923b2f17a47cea52c853ec1)
(br 143
(k 7 12 0xaf671dc304ee3252a3051d11a6099c3f63a0eb39609dd9aab0f34a92f4f44e4ee8aacb2123a484d2955681de42ad0993c91d55bf58a1e60c721569a4358c72f5e8cd26c465397e82b9ade71758a5c20293b35822424aab452e42504a494b9c925a0aad9ac129652e420ab8ede6f13f52a13379d2433983392659abd3b84a8eeab15a2b4cf171e2488c942af49794b90b05369f)
(k 6 9 0x49992ad1fa79ac4435e6bd0fd62982588b15e8a1152c51fab121e80b047e90160af50e9b0a1558fd152799fb3d1e254cbd8a608475e660aad9a8f)))))))
(br 131
(br 79
(br 101
(br 140
(k 7 10 0x4cd273c447ebea33345d90d429224e9e2f325a66a9225c2149da4cb5156a8b91734978cbc969fa4e8b366939868bb266fd0a5a5a75ab171f64d531a587dae435acd222e4c32cd9a334ad22666ae4b14588a93a42b24569668d5184c62651ab44aa6286ae40aa8d244d666acd2f53)
(br 120
(k 7 12 0x17a5cc9c22a93af6a649de646d1f25b13afd048992b8a913af90d4941671f968a386d7d1a2972b4951b10e4c5395ec7c95a4a05c9e4675f116971be63137ed1c254cd958f354e4e28ea3336362e45e973270b32f559518c32e4b366c6ebe17a8da8c5cbce3f3525a1724acb479887324b93fc9452d5a54d7315a8899ae42e697251925d973159a8928c98aab44c9254569a79ae4325558aaf64f2f)
(br 100
(k 7 10 0xb90632f52a42c6c4d50a25c8baec915c82cebebb6acb425cf248935428fe24e264fe9512293af5722149126327123516ac54133278ea4a1724b9775112e5dcd5279692f0ff352a7278aa74177354944957b534e8a9a8ea3146978d92523e2c49392e7928ebf355c8bb1625dd05aafd)
(k 7 11 0xcd22f1b3540aa995d9660c37eaf479aec235322359ab34e85eb0ca3ace362cdaa23f4712a5199a89d7c46a4ea48652f48994659a666b2f08fa8cd5255fb175ca5c54e5e5148ed4447d728da2e86ce51a23b4523a8fcb42ccb94890b3928e146972ce65186798fc566a22a86b0e4e4e5490c38fa374754c52e5a9cc5dfafb))))
(br 93
(br 120
(br 94
(k 5 8 0x1134acb515059ce4e2516268a9394abf44550f2f8ee1c5661e66b1497da631543d2b35)
(k 7 11 0x5c9947d0ca23cb392a3431a8e858478b89727e4779a549aa621e69accc274cb2f8c84c65f4b1e70f262ab92897ae49512acd25e7ea1713156979fb2526aa590b30e7e3ec9797c665a771461dc8f232fb978770ef3111ab31173cd5f2392e7d898fb262474aa4c66a5e4bc7ea32cd92896d14264fb1523254967258988cd8c79c2d2aa1))
(br 85
(k 7 11 0xb12e4286f52f546712543a90b4648aaa4fa4a8969f73321699a2679c9dea1924551342d273c9f57a0f27eac4cd1fa9544d425f152469623cd9a3349550a3c549860a992a74495528d3984ebcc2048d1023b79d2cf223cd53cc3191979a74fd4a8bd0ae319fa9505f9692d64a329d5188ca74c12a408e2aa74959883ccb4fd2a4faa3899274d430439bccf24d50b5ccb49ac659a77)
(br 125
(k 7 11 0x3c9830d3545488d609dca3888b565e5f032cbd178c97a21b397a86a9e622710c94e935297170f25091d32cbe8a2c44292d589826522ac911e1872f3b9e5ab492320f242c665a465fa9512a25b2f0fd4549596c5d260933a9e62251c96c5deab9)
(br 135
(k 6 11 0x22623567254b46a85e9dc8f518a49425e9de26234b90ee5ca22d559cbc19246a1d1ec311146859e26ad832c7511a19dca1ab68f3c856cf2f5445720f2f54b5aa4961af3)
(k 7 11 0x44ebf451660e2792653a0e2996a91144c66c5c44d49978b13362eb35ca5c3366a1c4b3a5a1a3f4a59732d6a9422cd0d22a7e8771acb396b552f1907726a92bf44292a92cb53a232929dd3924afd4542764a8a84723d2b2d3d57225e933d421692fd25e42c541dcb3a3861a265faf8979791310ab38bcb5aac9)))))
(br 97
(br 102
(k 6 9 0x5648952442a5c42cc123cf2ab139234a9a390115654d263f0f133429428d851952772851155c643cd4a42d6624485a4a8ca94ee20cb342835c954242d7af1)
(br 151
(k 7 11 0x305531f6648fb324a14890f3ed828f0852a61e214a97d99221c954ba747da1e549194b8a90bd51a5c72b907dae5824e9114650a3262a2cc25a8a9fa8cc7cf2b94b9192827d9934944552d5087c944b93a2149e2149d32c66920f335a9431ae65a4557af1)
(br 81
(br 172
(k 6 10 0x7a90b5f25a42d1c7e8a92145c9e49dafc7c5693a1dc8f4290d2763e871e2f307ea563e274a97a87928e8590b47dfa953baac2ae5a879277d835c9de2bd)
(k 7 11 0xc924ef105ccb63e9743c549ea1e57a0cceeab23a1e34796886cd4859383b97339152306721fa9a996925cd163efb135214f5af9111e25ccb68e1fafb43c276335f8f9351928511a4bc7d0e43cf17990f1722e51b3cbec1ae4ef15e8950a9454bf1f1414e63ef50e23e8f2bd0f24a895449dd5775))
(k 6 10 0xbd2145990d3c57a911394b46ac9d563561e78b047a90a5ea748f887c7e1a3ed0f888854d45064e99b5632324ab43e4aa906ac9e5a428859c855ce6ce0184553bcb556712152e43d1932442a5d3a95))))
(br 102
(k 7 12 0x11b11a524b99aa5c2448d2c82ba3572ab11124b3915f809731f46840bcc52d5f4fcc19caaca493f306735317aa3abea9956b93fc3c2864a4b4a3c951a23e42cfc92ce5fa1732d10b398588fc94349134908a5e8d2b99abc4294b9244ee29451a3491349421e241c2d0b19)
(br 96
(k 6 9 0x7d91311a8787a14558d52e4a37d888a925c9fd1f87d2c21cb94690b23e96a4b4b558a37dce443e3e9583fcb51f49696194692f54603f9962e85cb4a3c9626f1)
(br 78
(k 6 10 0x9958899172b14bcb4172635192d3f55158bec3891a4d48d8f85ea8cb14b551172a4c54ff0f093215fa2154b25c91968938ac6452d479690f9aa4a42843e6ab95e88acc4a8cb449c9626f1)
(br 72
(k 6 11 0x71a5aac464a18ac34878bd2851f4b69680a4af12a65ccbc215e2214bd4b885c94928f138af59223f1b3c51aa308564a322e4ab46e2a12eb90feab9692514b4fe2e85cb5e313)
(k 7 12 0x1193242e5f6648fb324ee2e45cb257afd07e9547ecb51b7da3222b53125a3a171b64a145284662e79a94aba365a2b442e5aa53b92d0fb355e90b51c89216a3aa67f1354968f1b42bc4968b99792d9a85ccbe324644650d2ace489c6c3551b9a91b8ccb50a47ca8cac42cb446e3e1fc8d9697a46d0aa311b9895f96c4de247c78a569c84c9726517a553548596c5c8dd4c6a8bd5c8bd2a82a972d596cbdfa97))))))))
(br 71
(br 97
(br 151
(br 156
(k 6 10 0x46ac44dcf288ab46092ea52160c662d6cb31e266a952e12a5694b5b54df6771f63ed7660a4c8c864a32b1162bb4b8a4aee1e54c8cd6df62b4b14190b4666e85)
(k 7 10 0x11524e96a568ebec235770f23e3f5193169a79a5c20e66859152ce81cb63e25659a747d9e2c14991c7ea2a1425ccb5764b5032852226e31576a1668879f6792e4454cd5090b1910ac94e8b9206a305cc9606ad232a4a85e25d26e21515648a378860850d259b1d7d8a1878cd28c6290a66ac52e89))
(br 102
(k 7 12 0x2530f3c51912946a32850714648fa353ab31f642894a6b0f252bb3ccd2a30851a6be2ed1d445f626b494e443a4f11878858cac44444686962ca61e445f610b29789112728547e32a517622c405494dcba9c9e5621c4615292219c7527ebb23216672a50499ca322ecf2953baac629375263a21f278891d8c887a6e8d1771909fc3e4a43d2a9bb1652a1)
(br 88
(k 7 11 0xb925c518bb24cf54682031fafa5d8a2ad8323285ab62a790f225cd2498c525542fd21e8c9376483ed0fa4a3250592638a88aadac9465fa2a645c6424bec46d532fb2423663506be79aa65dc3e7285192a4a3249c8d3f519a0885292a0a84c62e4a1172fb15a80977190c6c9a68879e486c648a8859ab250e1eb5123264cb5e69d)
(br 81
(k 7 12 0x3250f1eb531421e49d0aba9d059242c2ae175b789f654e1e40c932843892a85afc9c5093524f6764885789f64b485286be10e8587d0c26b2d3054355cee8194512e55cb42a8f260ce6cf1f1920f34a50a57176c1a1e1e4a440e53757d8fd3044aa85573f)
(k 6 9 0x43d0a3cab447d5a50a447888d1dd5642d42c10a19390f42843d0b27788832229a90b0f5da740f35295691969fa43cc92853a464fd13a5289d5c89155cb455ce6ce95)))))
(br 93
(br 85
(k 7 10 0x50d3b519e67710f4b686164b19d92d23a96cec25ab1a4c9ebf032671715a48855548a927248cb49a9e6f14a8a9304282555498277285463541f8aaa958849465316cb030a6475463c479234b9799dca6a859b3f)
(br 121
(k 6 9 0xf149c1e592335e33f119789935f1398ca669391910b3997a5c1ab5920659ac4cd9d91919a254f31d4b6860fc2c4f23351a4a5925725a94a1e7e4b4968c9a4a1415349649dca11e29cc0e5f0f)
(k 7 12 0x8564a0c43d030b1818d250a0e5e7b085af859a075f788a357d17648ad2c42c4f246c0c80acc3492d43562a316681cbe1e1aa58cfc51cbdf616278cec2a458c3e7685bd4569194e90f54c448b8591199fa1f350f2b19d8f1859a506870c93c67628498b24f117298915789e517af885a74ad13a56aa44fe324d5e2859398ba544e5922733f45e32b11728c9e2172f12ecbd062563f52d2e95b9ccbdf693)))
(br 102
(k 6 11 0x3c4475394645ccb52eb11378e8b995a3458843e031f46a1c1febe8f8b1222556728d8791f2526978bcc4a51d3d6de277254a51d3d5114b4fe0fe5d4e63e15c54c743fa34eeab)
(k 7 10 0x9924ca8a725450f54a34c91f641992558ad24a7a8c997d442ba3e8588d97955520a92b676f11221851254aad828721e4edf645cf342de21a48da1592a31064b92d24dfa4650f07f7da4d3a5048d3d44593b110fb4ea3693106649a5523cc4b907193ec4b5e70f22a96b250ab1))))
(br 97
(br 151
(br 78
(k 6 10 0x17a532cc298df4712d0c74929aec20e4e469fa2145c92a5320cb38cd948f879255aa24d1f3891c5e9528905c9e4328e2cd1f8becb)
(k 7 13 0x8a99ab319aa52329c90396a2ab111f2852a1f70321f5351865c652d66ca48c88ac0cf532ea21faa31198a9fab121ecd3388cac4cd458b11fa8ca84f252462ab649cdca4ca65a8112a43d1954865a3f198a9197e8ada8c3f68e5dbec18e6a8c9fb1f2ce5ab90fd4556640d1f22d523f52d4a83d66a79a3ea93cb5454a1e232a19987922c4f257154993531462a8576f1))
(br 135
(k 7 10 0x254a3106b124e9ba56a9b342c48535656bb03ca025cd7e5a4b6920e25250a6ad7e8a085958858dd7e731f25296a3e354255aa66ca47ace55211b8f90b3919b290e26a90b2d6292d28c349ea4e57a5250ab12929c8e242b366b47)
(k 7 10 0x9323295a4e518c52852b5918a8694247486c6c42cacbe25a7121566b119659b349c9522acf24e848acca196931465150ab3ca3739192799420beabb3cb52a1928cce4455723ee8a7920264c6c2f9473b95f818ab1223f68eb9b3cb5463149d08564c548cbf42e4f221442d1e37390f62cc3897e0246c3d4e2ab2e592465e72d588a2a374725646929938f323739123299acb44a6929cc659b1f)))
(br 101
(br 151
(k 7 10 0xa13cc8a8b279ab42662ab903ac5592b313a5c9155684e9232d598f113abd2e43c93aad08796accff350f1898858196754c5c95a71498f179c9c4e87b24cf35c8f156939274cd19aa09232d59a3445d3a35479a2a9d3c55a3ccfb47d72172554545c8876acb56719)
(k 6 9 0x8ba8c49ae44688d28c46c4de211a6ac5dfa66acc519661e5261e24eaf478ab466acde67f15a465662cd26166d50fd5155a59a362e3c52d2cc2b5e295335e71f))
(br 93
(br 151
(k 7 10 0x10f09d87b348cc544a98a328712647b4e87b5c8b36acb48aa6a25a5379bc45986340d3a40cb36a8bd40de225a8cae4f13d88aae496b545c9fa46a749abc5263c49686b2847778c65e7650852c30311a62ace523ccad788b10ee7b3cc3ca4d7339)
(k 7 10 0x789e4f31e23c4f31705c9aa55c55924ade24e43562ac93c4f22cc2c5729311d2c673171aaf3226ab96d7c2c4d5435065994b4ed2d1dd1340d56226f123a1dc53939e49a92986a742acfa509aa59cb5e70f))
(br 151
(k 7 12 0x15143b1424cc962a32914548c97acd1aaa88939cbf4878fd6491f8c9451eb391931510b19b18454d33b08aca4b9648fd10f156ac0c6488d6abd6a25523235552668814a48ca227ea2ad54385caa4fd455268b1263e9190e2b9588bd66a742f692234c5162429fc8a9222728709e9132a4e6e08bd7d228d4642c6918bb16520aa9911979ac4cd4e93932427562935c8b1154b90a0d64f564a1dab2d)
(br 143
(k 7 9 0x2928095480862d047eb54cf7511a3cdaaa5a9280cb41931d8b8b9514f14b5e6a30a9a0873156724b49d25a9cc644eaa6922ad1b2760222e27676fd5cac4172b18b92d798b923a9aa5a2c48d9c9c556cd)
(k 7 12 0xb1334898f108538b2546588b12359b4721a474c9435398b90d11af1355e66b2826a87d2e48d8c52365a898992d1a4b958a4c1eb518b879cdccd4e8a30f5a3a2eb18d845592788d522ab1819eb510b95899a9d07ab25631b0ab0d249ac4e224c58c5d0a17243b25aa11378a8cb111acd79cb6be7f116968d526e6acb4fe23496b542b4969c4feb1335564b44e937969fde70f))))))))
(br 135
(br 79
(br 89
(br 139
(k 7 11 0x1e697d24978857992d2e5764be171926a2153551de22ede610a4bd3a5d11ea3336172525e10b8da14c19ea1a11a234f15dd44214c1276930b9284e8b966cbc798cd2ec9d929ab2d8cd6c428b954e5a8893d8d8b9524274d5ada925caee5efb2a28c858b54c14bc40a3d7646c445494093a5ccbcff2b)
(br 75
(k 6 9 0x96901466a6a3153968ce4ad1fabb548cc442829ad7e3e3ed1319a335139ac7e8f1b1f62e4d51329d5d91b15a9d354ff2f22627632283194d63ef3)
(br 67
(k 7 12 0x11f3d51979a447aa5a92a3ec11922341fe5ec911a4bd92bb12b97b4d0a1a6a311a69a14f366896a3f5f157471032f3cd834508fce525a3941245e62874760c342341fe5ec911a64aed0a14747df28d1427f60b543063e9592b2171f9c851d1e4a4951308d9ac7de6f1)
(br 59
(k 7 12 0x21423735a3b04a3b54428bd60cbc4e9824650a7892d4bd76f310a26a90d1c8fbcc5c8b95dcbd8251c8cbcc8da8679c843f9772f4e974648c9a388521669a75321e3352862728dbc66a69d1c4ecbc5c93a78c2d7a11923f35abbc5e6a30f1b3889c6c78c968e2151111f469a6c13a87d2448d9e28523678b057a0a19fe8ec15591f1217aa4a8f92585d9de6cd)
(k 6 11 0x12f13a489114d51979c7c5894646cab66851a7b1f78c2cada8624296aacc93c60228df6242853d62610a5f19250840b355678d9e4a19a2ad82d319a57d0a215331b354526c685bc63f47)))))
(br 93
(br 125
(k 7 10 0x4b490986c10631ddaa1dd83430c13b89aaf43bb05e26aa261aa8761cbc4452f49d868f27288851d0b394448889d428f15ecbcbe149429eb2745d1e4b49ca23171524ea2e0f29d3183c98cf15ecbceea3)
(br 137
(k 7 10 0x4bc3c50ec121a78bcc1f5aa2864a132789f4a197919143277997c4d91a234752f68611af19788d6a8868faab1563e9e23e61abd518ab8a91e6cf45232b9172549592a6424b632d51213c94154c349f91997bc5e677)
(k 7 12 0x991720ee7986bcc5cb041ea5555828a7992a3af51453c99b497991914542c952d1453565a07951c2c10cf2f330e4af512585901436475743888a8a86911559114cc041dc555192d274c191bd4505eaa4bce4e8f12345d3218d821e478a34ab9254e6cf1722e730793248d43b0d1f2b)))
(br 105
(k 7 10 0x2051b4348323c2b4bd4ea4a142778d83e65f45236a1435831315a08f4721d8624251ca3a8b2f4ec443bc6d7a0bd97c9c10a7fa4c5c08f2f4e89ea26778dd1d82fb1363342c50a2f59a4e447b35834519a1569ba3c6cce12b619828f938274a992aaca299a28e72274cd88866a724cd1e3659c2cebbb36835b79af455a3644e4619b5b79b04ef1f)
(k 6 9 0x354c13cc7a90a21e169585199a7930442a744899a4e88d2ad82878fa3c3190e4bcbe28617d47472b91109aa8d0e473f8a0a2228e5f9ca8ca3c6c93a3e3efb))))
(br 93
(br 78
(k 6 9 0x2cc95c0d1348c2067d2ce267da6426cb323e567dc4412d8ccbdf621c61a465f1547d3d656d50ab43425ace26f3)
(k 7 11 0x439e625f033d5f635657390fb5192b44e5e6ac546a9e625e9925697ab50e4abc423e5e2e62220daa22ea31ead54448897a18d463c490d4487818bd61cbdf615a4cbc414c46a1aab3bbce267910a3ec91c4d323ec2b65ccbd477da8e723ee22167137993b4652b2a627aa3a38b32aa54e32b197bedab2d))
(br 97
(k 7 11 0x7ab543fa3c294b147caca4a0286a6e215113cc97a6ed53facc8194b10b479c8f50c55ea163623747466220951e66e7f2aa236a91e4832567a40e6f476abeca39478da222a4559e4a32e4969479ca55aa24488a729533479ac466c6c3cd6240d56790f358a751e0afa156257d9b1b10ed519a909199693a2c4cd8dbcd671f)
(br 121
(k 7 13 0x1294b53524296a6a46952f510e58c346a8ea4e88558c64ada924a6261e24c9a48d0a990b54b186d1c559aa43962668913c51b2752d899fc2ac8d3564251854a32d54399a273195883c6c73527258c64ce3c44c9562ad1a4ddab210bda091a6aa8c46b349c95f90a32b18d8bd264b1354a0a529ca3451a264899b351631996935464b93353b1f)
(k 7 11 0x444669471fd1f58c6c46562d5096ce458c6d11354fe8f98c869e21f258c348fbc67617a7ad452d23e96ced464b529889471fc3f9333717a1fd46122c54ca065e4b55715b47d4656eaf3b26e3f8f5adcbdaa8711f43962668bd3d51f15b1323e5e9eab1336363d48ba8efb46466a364ec7e2212d4488fd5d52871ea2a49d8fac5aaab)))))
(br 101
(br 125
(br 105
(k 6 8 0xa50569e583451314f55f498a32c53da3c6c49d824c62a2b43cb0442ac6730d1554765e1631926a9791598b252652e3e4c68e9d)
(br 96
(k 5 7 0xcb4548433ce432d442ca964853942c9ca2a7afd)
(br 78
(k 6 10 0x52425e5f2d1764bd45151932125ea48c990c9c23f359089aaecbd25a52e6ab9a4bf4484c95d9728d15b54e5a909311ab2fa8a9719)
(k 7 13 0x25a938d59c994b92b4bd23696a14194c91e64f1502a8f2d55891b5697a4b4a4906551150bf272b9e572fd0bd4286aa0cbd0ae49838cb506b93c8bd079a4906b97ea5c354b97e90a135a8bf4aa1fa551427ca165a0655c8b93e5ab2d454f2bb11e86a3626b0d5e886831ce5aa791ab2d5d8266a3390ce4ccb57291))))
(br 105
(k 6 10 0xc128a9d2268c856d2458ce63e8d9330b3a4cad2516259c64324798a8551f4ae4bc7d3afd19a42a56334855998224d4749636f9079a29822c67209110a795e963392671511a4e54a4e54542b05f30d)
(br 140
(k 5 7 0x9d0bb6a99af90b14792b52caaccd3a3349513b255c8b10aabb1462552e3cae5aafd)
(br 100
(k 7 10 0x6ad7d762ed395150a354b94886a9e485172914dbe44e93d59cbd2b4f24e49d58847a8c9d929455241e66a92ae43ea741f4919084eaee92d5899211aa1726ad2d461462966b6aae52f2d22690a763efd)
(k 7 11 0x6a8c12ed1af91225dbf44e9aa2ccb97a847ebeb37c8b92cc5997a5cc4c4e9aa5e9331593c8d525503493e5731f7ea5c2e59a6093a2a29d3061a1e4991329d2f488ae4485325ca35ea0bb42922668336aaa2d7d828d7c850aec83176571f25c88d2bc4c2b91e50c94145535553ca5d724f5f22c428d2eb99cc7dfb23)))))
(br 89
(br 120
(k 7 13 0x3e4fd14610a96d2dfb2526b0d15723df27e842b0492881216925cbf59b2b1fa8d83f976fd438bd4b546fb1497994595a6210ad327f49928d512eaba7e494d5214ce51bf4a5a7ef396c4c869a68590d9a885a8c42cd35295a60d24b99c8a33e5aa4e428ccdab9570b7993928b1322a3368a9aae42b485a293515b452a897274a33e97228a652153566d25fa122668cdaba96fd19a51b4e4b1f)
(br 125
(br 81
(k 7 10 0x1114b44ba721cd399f8bd4452da395c4565a456227a84b49339324f91ab49429fc889ea5e842cb4bd3d4ca244bd274eebb28a9c88ab55399a89d8c89d04d1553264d140aa6099692d517a354cab97e9a71f)
(k 7 11 0x304216226a99ca28bb96cbc4d5fa214d59688ca74adc6e421aa3fb047aa44356969d26a4452d6aaec7ea4296975356728597974222265aabb0fed34292229697244a497abb7ea1c4b8bb25dfa1fa550d58c9fb2d46c86a36d3428b925a9fa3c3f6aa47e322f4d396cbd3ab1))
(br 140
(k 6 8 0x4e52524296bcc3e5aa86a143550b3ce5a90a7485b342ac51a76923357242842942bb24c4293d13a42d26276f928852569d10a46aec9c85597a5a8f8b195a5daafd)
(br 105
(k 6 9 0x4eaf4854b50d125a5a5b1325a90925436731f25ea592f8988da143fb0656f910e5199a97842d153f2174b8991b958a2c442c68a92ce44e8a166d263efd)
(k 7 10 0x2728d54535099468b9a8a6af51251ab1f1aa47a372b46aa2f92362649d3347ab05570b1562ac194bd28a6aae696978f8ab0552151211fa49553219572978994910e214b958a5e56fd09112d6aa36857c8479469123685858bd244a5aec8525a2a8bd4f4874892d46d2f2b12257d7626a554b90a25cd52165b132be354b9a58ab488ab2e4d54bc7dfac9)))))
(br 105
(br 125
(k 6 10 0xfd46c12af18fab424ca5c7de21e50d276221e49d0c9499595263ef17e84991c774f41dd26958daf486883526aa1cc652228f8bda49e4978cf130ee41a928f8be47caaa3a286728d4ac1)
(k 7 12 0x1f27ea1ab11f286b043c51b7c878a85fa3ce1abd17a4358243486bc486b05e68315a0f24a8ab3c59a48d46fd0f1336aeb3ae6f35e82e34ba4bf4a59470d6094528acd16219b492544aab5e23342659af30f24c9926755bf50d4dc7c889fa2b40fa8fa748fbc55a1471f28556fd648fd12d78cbc1fa7720d923e5568692f78a8d7a20c296669dc9b8f942fd142f923a98850be64af10831e27751c358313))
(br 125
(k 7 11 0xd50ee90a26c109d4283c4b94ddfdfa254630ee731ea96c4daa1372144d82670b94d8c1354953b83bbf4c14994944419ece4285526d32609ab2d89cbc58a5e5c92a306927a92b456222e4953f43a90ac149a3c17297cb46abd6ce4e47ab5511238f5444934784d6927aa743ca54789fa969ea154fd4e9826526a4292a6a9ea9126a7eaf4eea3)
(br 137
(k 7 12 0xf54452f1191732d3c65e4443ea84cefd1ea3d65ad52225e9eaa3111469422865a8c92d78bcc60a32354b99694210a5cbf4d564896c949783e95495968cefd1252565af3304d578a6c3c6462464333a5e4b4559ab19262c926296bc5460989e55650cb51910d9fbc5e677)
(k 6 12 0x2227e9aa60d5c888286477f7e99c142fd8c99278a663f5272f28cf31dc4a8fd3cc4aa86323f59224c7ed244994679cb5e2558abbe4254b996bf4f5446468f))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [104, 118] [] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
