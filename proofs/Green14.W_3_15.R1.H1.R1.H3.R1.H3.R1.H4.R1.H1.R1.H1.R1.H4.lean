import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H1.R1.H4`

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

def rootR117 : Nat := 0x2000000000000000000000000200100000000000000000000000000
def rootB117 : Nat := 0x105ff400000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val ∈ ([118, 106, 124] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 100
(br 126
(br 127
(br 146
(br 95
(br 98
(k 7 10 0x3ba643d90ea11032153210a4799d42bb0d28ea3628451eca8584aa4339032f50618d1e559652851f2f50e20c4caacee9d11e1eca9a3e0e1033ca7442a845ea445ea24ce48cbd112ab3b92f167412caa0c8c59d4d0eaf)
(br 78
(k 7 13 0x4645799681d441dd5e8ed049595740e5e2ee8e55d0799855e83234ac40d0e216a8c0d325e9e72fb384593e671dc5062a8731e866b06331d362f516116675592f2133343a845564227c63a6c871dea210e4fc9cb91dc97bc6931f1675c61255c67d963219e48973534bc67c769224679aec83a6e93c2e828f)
(k 6 11 0xa0a6490c7c505493ac2c338a4a8275264479668757a12bb10954b3c85833d048199623a6750d45095d88f91ea967a348f8559d6166788f8a9c550b59a255ebd)))
(br 144
(br 160
(k 5 7 0x1ad5e59a445589159c2c468914eaec21489578b327643abd22c5)
(k 7 15 0x1374fca4cbc34e3e5090b59cec658839971542c65aed4242d675323e77936658c75989f26c83abd1f17657a8457936c511a2849f42accde27ca90afaaa7413e57d568e6385daf4af839ac8aa165da8457b1497a16b3418a3a670704490e5326c774e95b1f1de83b14b3558ad11a48c7d0b10747de29d315a634c62aac31522b3172448a12071f4e9030ae9162abc5495657b3e6f65))
(br 151
(k 6 10 0xb310aaf629770910e23ebb4c9e62ed7b510bb30cb337859c2c5ec7506475a74905950ab30ba35abd8a4ec41966875dc6442e0618a85a0cc734c48a1662acc818af59aee762ede741)
(k 7 10 0x11f1565787759c2c506865c63e32caf22ec347a7461956245661234157b14578af3390b15257b3cee122571a447b0c9f01d58aaf2cc2ceaebb48d062e6b0cb47de247e4632e3217659a4509b28af2cc65966bb05da3c42b2cb348c568287))))
(br 140
(br 98
(br 65
(k 6 8 0xb1176870d65da5cad9672cd379eabc9ea4e2a49d3b95e81afc2fd3a4b96a57b3c598992748f25d0a2ed421623dcdd2f4ad5ef7)
(k 7 12 0x9715e4b9ac57956770d397a6c3b825d874d9792ba0afc12eb397897afd424be3e12eb39d97c26cb34884bd36af23c97358af2e8af34c2ba5eb34386195e7723c4bacdee12e7bcac799663bcbc284e623d8659957275fd241ec31a3d5e1dc8f558851567990e8fb4c54a425895ecf4d847aac4392242a6c55a657e21443abc8ea5e215631f02fa1d0a57bdd6737))
(br 123
(br 90
(k 6 8 0x15e3ea0c6987b18c8357a3c8f93d4284ba34871069f3088523c972bceab315e5994d29b372a73d5051ecb)
(br 66
(k 7 10 0x4f4256bb2fcbe418af65a743891e57d6665906b1172418af478a1c8d2747c23ca1a0855a9cdd7e0c354d3447d4d9624ec324f4126f532baa0a9b2f59c545792e30c9b986af3b8af34d1e2b62e687270f326cad375f85f98e57d0c0ea6357cdc6395f2b418af47c43a84a99e62bcc68f658971733d0b65f8b94b94341c9c5c9072f12e41cac438913a88758cdd6765)
(k 7 10 0x176a12cccb08f2fcbe2bc77419374ad969d1423b95e34859a5caaad1422cd2e47ca132d7616641b1c67966970ea4e4aaaf568508bb8f8ee5f20c2bcee2be564ad272ab2d3b4511e2fd422fc8f8f9964e4172a9abd1e8f96665d955b15)))
(br 103
(k 7 12 0x4bac4778ee5f91e65aa457a3e2ecaf4389b8f348e3e9b22a8323c4dd36418a2a127547b2d6247c50e0665c9c65cdd7e9d0af23e9735865d4c4e95f654384d9969d10320cea20e769758ab432e3e478cb0fa832224251d65a3d62b5)
(br 93
(br 90
(k 5 6 0x4dc7c88a3e8f2cc4eb2c7799613a7d418874d91121484b2d1eb1)
(k 7 11 0x4397ecb13e43994418970cebf23eb67788719d967511e419de4ed274f59623cbf20c9ebbc5890e5fb2c9790e65aa8ef25693afc45d275897e47d0ecba292f49d0727a939731f08793b2e2a9d079d965e4ed4b06f59cbd0e514a6cbd7e4e49ca77555156210e2e5633b14d5ccbca2973278a893a2e3e9729d22f090b39791759ccb91abe7a85))
(br 88
(k 7 12 0x4ba8511093a3d3acb2bc7784fbbda64dc478d6ef57822e4e9bd957e10e6b284a9a2e8f6588f27c8725d668509b20c8f57884a3d96b525e9d8af11e59a14e2287234bc59a0f3b49d064bc479673bad8af2ce6e4ec4ea1d9606b23e769d21573150d34b8a925d1a1de5c9975526e40cd330dde21d97454e85cabc4790314d5ecb0af479654bb0c4b93ed313e4252e69acd0a2accb23c4395e69a6d6b1f)
(k 6 9 0x4d91e65a1c5c95e50a0632c59284aabf2462fcaf2e65e6b0ab3b9362bc8f1e69b978cb31cc30b9978759eabcd62caad2d49b9deaf1e64faac4f96a57b2d0e45455cdc4da2ab910e3ab2d7f1f))))))
(br 131
(br 144
(br 98
(k 5 7 0x14d15659af41ed2e5d9860f66312ec3156735fa84a6897a094d1574177856cee632ce6eaf)
(k 7 14 0x15e8917e2851f5595e9d0cb46857a0d3abb12e246920bf1f1224b8c30ee418a6ab2fd3a5da845daf47787741abeaa752162bd7619641abc41afcbb17e4cd06c34e95319741588c32fc61a66b1097619671f42c4cd7e0fa9d2bd061f4af4252ebbb2a14aa99613ebd15b97a66a9abccb3594932c17ecab98f9274bd3759951156619a649d0665d5499a4ea6830d3b27a0a3b4917a5597e18d5e59cdd4315))
(k 7 11 0x23e2cc52ecaaac7e5e2ab1729632eab1f58ce493893afe164bd764bc65ac56a4dd510735f95f4162c749792fa8834c8397a4f6713b57ab69bd4c93b2e8223a21572b10b969aa72f9c8cb21c428a14ea6e122a199afe9315))
(br 119
(br 98
(k 6 8 0xbb2acaf0ab93a6ebf17f4117e5948e9ce8a9ec24588a1699862857e274975d8d321c8f94d1b0774b9ed5614d1b0973a99c4ecee9e9ed5f21)
(br 143
(k 7 13 0x30cd39796339525212133d0a4a74af908c327ad388821cb1a5ce5211873d84a1425d5a25d5610a3ac8442cf57627b0927a34e5f1117619ca69ec5dcbccb819a627d87214e90948469ce484a4230c4bb4e728558d5434e221869d848ad34cc3186bb97867ab4af2ec34e22759e8c32acaf34c235a623d8709156618ab22e9b27c851569da5da71158d142c63a0fad30bb999a7099e89f4f52f24669ac672b5)
(k 7 11 0x5fc24525422fcb292e81abeab210819872b88865956b58e842d5642165a2c25391422beab21998af48442c245f9866984ba2e8310e4bb4cea2ac8334d6b119eac48e9554cc99aaa859091714b88840eaa9d9095584d1e5609795a5f112222bccbaa86b21257d550a5ac5e7abb0a1c9e222d49ba92bf8e95590890a37094467acf)))
(br 143
(br 144
(br 98
(k 3 6 0x671ee922fa6f65)
(k 7 12 0x3dd246597e5987bacd2e15e5cd25e240c25d72c3206cba589b2ce6e850ab2ccea2242bcbf44a84599d50a2acbf0d340cea9b2ce6e15a429a455976599f459a44be2649f13e9d0bf579033ccc34b858a5d662ccf34da15722445da34438f69d27cb2861a769a8565d540d34d996ad3486b17f0330c97acc61b2d22132659fc339968907f6589b1acf69d09726ecaad15e30d2e5987b4da157315))
(br 164
(k 7 12 0x184a9244579a67b94b3dd721ee5cd2e228507715e69ae65e17e9d18669a5e5fae62227cab17b2f2fe3b5527a979ee0b334d124ecbc3d8bfb2d7c7b93a2f5a661d2e220b334d7b2f13abf8ed142cc779789b9dd7ec513e26ccb172d330cf227cc39e9331ec1946b4ea7cc34757e27c4fb4cb30b3afb0def15)
(br 156
(br 123
(k 5 8 0x2fabe659729ba14af8c32ecb32fa6e2bd97451664793e32e2f15)
(k 7 11 0x15669cdc4d9a6618ab26d9eb913ecb0ad2349f65a1c15e5950b59cdccb3a8619670934c1ecc3af96791a6eaf428d32ec8593eab32c9babeb35acf491869b1d67aa869d56b645426cd32cd125d8d32bc9731cd7555c81fd36d307725d122f4f33f88943ace6f2f0976982fa5c31c9734ccbaa8cbb29d51a0b95d99c55196619670905cc8cd629abc32d3e4bb4d0a1a69b0d34db2d6ab1))
(br 136
(k 7 10 0x1736532c2fe66f717e7b997450b34b85598cd312eb35c9973d22a2e4cb34d6aa284da14b516acb9ed2c619a627c428c23ca2425e9b23da659ad4e2256bf069966795a88f26c24a5d0b3d5c869a7ca2a971716a4e95e870c34ec9d9755)
(k 6 11 0x25e5516a6913ab917e4bea31d012e9b23eaab15a85451e4b9c45fcdd8a3dc3dd2ec517191ac425da6558ab5f9363dd673710e2ec4f90e9d3099ecba285acdcb28b35aae48bb2e7b09)))))
(br 98
(k 6 9 0x8703dc250e832128f04ba851ec310e237214252e7bacc41a5e7ba7a2f4b18e89ba5c9b0f68390abc2b9323da064f4a12f6120c64c8f69749e3abf)
(br 123
(k 4 5 0xb315ecb595212ca15e8332e8b09)
(br 93
(k 6 11 0xaa9ec21e8ecb0af47997171494c8f66592f32c8f0c74eafcca5ac7417ccb4e84f90e5091e9d2bc51c832e53a2fd5f554296b1125e10abf3d8889d48745d1e23c9ea1d9709)
(k 7 11 0x23c90abcaa95542a06a2afc5799618e579970913d5f95e20d8e6588725c65d1eab113a85fc442e48332eab21083578aac85115fccc4457e2228da1297599096585322ec322e8357cf50a45c8f22e88a0c8ea22c709b2b8574794743b2d6ab1)))))))))
(br 139
(br 123
(br 143
(br 99
(k 6 10 0x5a95a6197c0adad8e2c3438c34f9131c4274ce42ae5266b11a28aa12b68d4397357c5c8ff4b49acc18d6652d732e5268f)
(br 92
(k 7 12 0x1769f28c1acb332d1a5ea5c579462ed3a6514634c9328cb3978659769d4687f25d861465f58a149692f2349f296b39ead42ecc32ccb1a689728e8a9e9454f622f515f9e82f8d65ad46fa32c4f92e3facc618b52753e6b23e9b15)
(k 7 11 0xa58719597ab3042acd3e2c4b34bb4c27ce227ddebb25eaf13b544e2a31461668d4bb2c589262c44bd14a49620b1ada9697a297d662c48d13e58d84ef5d8428fab11468d65a3c5155a47945455460a32fa7c79a5da65242c68b133bd761acad97c514d629bbd862c44bb0c5d83ea1c8f589154cd4b2bc9761d15969d)))
(br 119
(br 71
(k 5 7 0x7da4c1d55a418b92a49ea32b549b3c235412a7195a91958b2c214f5379063ed26bb)
(k 7 11 0x6b10a5ebec5696a8317a41a5c5c8ad2d4fa4bd537da4c0e6ada29451f6bd106b14296a28450ac4ad06b42ae4c54bb4c7d89d41858a74a614c4b9acfb8dabc18a972984f99c53898e61537d94d2628497a7506bb0b113ebb2bd021ea9f5c82bd8b2d0fa7dcd414c67a2c643a90a62cf53ac309d438a49f4a110a5aa6a8c84e90a69ab4b59ebed2621c835784e9ac95953a49f4a2a852ecb))
(br 125
(br 71
(k 6 8 0x15115e2ccaf3896f56d0633d973d1154d53a1d4f52b6b1cd4b185da9c550a16651a7d2f5ad242b49595a9d19657a168a0eb49091a9cf497d456b19)
(k 7 12 0x33c57a5e65a1c57b0c41a7c438936784993a30ca32cd0a63d24fe13b112d51516b49039af48aad485a4acc834fdfc578af172a33f851d1495ae448d3b519ac9da0d3f671464bc979962f54745408579454fa8d2f19ecb4e9dc152c3152cf49824d527f31d662a454a34bd2744653d1274933ad42ccce2765e18659d2636854f91b32c9ccbd5e085a4c6c2a92210aafa2a743790a8cae5465f))
(br 137
(k 7 11 0xa3359962bd66b516657bd45995ec513e2cd2e10a9f5d867d9ca15195732ca357d144b9965d8bb4f935126659f417d46c5678a313da9957a0c64629624d4c5a094c48d2b27cb15050b4557a7496a8a15ecb20c4f95e2bd97453e8498b54bb3c85abc28e8a7aa7c578f5147454fd9cd612d7a96a9f59ae4a88ea5089f284d6598832ccbec7)
(k 7 11 0x2bc9717c832e497897a889925cea28c9925e972f89f11e4fcb535b3d241224bcb53357869234bfd0416c6fa98ae34d251ecb15e4792f2bc97a5a8fad850d144b9464e858dfd0a54d335aa3d97190ad2d53e5d92f6393d2e52f578698f53f92e5f28297abca29499792f5c817d0b498da7d6620d9632c6395e9310659a7c9aa72126bb2ccaf17c5ab2e8289176659bd1f2b)))))
(br 103
(br 81
(br 107
(k 6 8 0x2d447d02ad09f4e9613c56a83046a0d6a0be93568892b4991068157cdc23a8323d6a23a935688f2248362889315eaab)
(k 7 10 0xf52f45a95e5ea0c3c8fe378574644bbd506c518a4652d928b1204977aa3c8ca6e3d5251022064b67358b5464ad90a4e8a8c756b2547b2c4093719d3a2974535883106ab1062f503214be9d62c4c4e9560ad2f68a810ce9d659233c4d617b450de9d2c6a58812f4ae4bbc53618a569a42f99452ea2b1c5462a451f1f))
(br 88
(k 7 11 0xd7131562b4854fbec4e84b94d56ef13a5a9ea6289d778979b89d7da0c3d51a4548fa5d5a9b1f63ed5e2a4af22a9d4d8852753ecb11f444b6a32cb5a98a7a841bbc65c641972331c7eae2729ea6efb47e2a8f)
(br 137
(br 101
(k 5 6 0x1529315e4fa042352e4d8af24435a5d3eb908d475262f52e5153e9d)
(br 51
(k 6 9 0x2e4af13a2755a274c75a91f35ca8bed7293059d6ab94b93211a3e9ad3e20c419953abb18a27c97568935a84f9953a3d522ab)
(k 7 10 0xaf0fa975c93a9f0794fa4c5687da457225c9d5ea6c4c93a31cb92ac9e20c44a4cca2bc9d24662a5d7a530fb3b8771726b4b93713afb07531672974d83b8a8ae4d6970d717d5e5c93afb1525696a2fcdd2612e2055f370c55695b5650a9d06bd46de546d624a2f4af9ad46ce2ecaf25eb6b91513eb1d072f)))
(br 144
(k 7 13 0x15e9b3145c893568b9358ab62bbc2b5362b53e57833a74ad55b5c5586314d362ae062d697a6c6b0ab2e5135b49c7c4f91a17241abcab488ab24c834e87720c4ea255111a489d48fcd5153153213abb15b49906af13a8aae50a2ac446469b18e4ea0c2e55e4ea4d5afb13e23e7da7d7a10a9f24d5a2b4a912eb9469254651f13e49bed3acb)
(br 151
(k 6 10 0x3bca592e9b40c25e3e9b937778af2d4b97d852ec71f0b94bbbc5c9524f55156c675a8b956d5efb35a4c5c8f15a95e274f1778af9b9511e35b40df683)
(k 7 11 0xb512e6baac6586926a5aa7e92ef1264f85a95a8f8ebec0cb31ab48aae5363d55613e7113eb932d271f0af4d8b5478ab6b99648c5c8e291a6c91b2c23572234e2938f8ab8b548d4c0ea9b16a9384a34559ea42839927735a847ad5069f77841a7d537d8cb2b6a58b94688d152ad2d53e9313632d2e23432d5ead236b54fc8c10ab912eb51238daa5de7d8931529f25caf65d4cd73d))))))
(br 88
(br 99
(br 143
(k 6 10 0x9724c2152e4f9861a6b52b4f55597c438172859cb4d2e4f84291a7110ab9499ac2350e2b469a14894b88549acc22a4298d662148d2e5260f5a8ae5868f)
(k 7 11 0x14259cdc299e64565e455672b09f2f92f2bc9f15e5f358850bb3390af550967130fe4f87f2ac214e69f0ce299131419a9c4d6938589ca82852b69ba844494142907558ac1c2ac9fa389d083aaa7e2afb0ea24d6a7a8a09bc49cde164ecaaa73072a32b4de2a8f))
(br 87
(br 98
(k 6 9 0x25c9326c24df61f69326e6e27a9377c6c41e724b93723e89cf4ce2842fa248351aac2c28395855a0c9318e6e25691ce5de4dc4f6129cbbea647d370639ba15468f)
(br 90
(k 6 8 0x24c35906a308525eaa24df71b0cb81a7433a0617c33a6e3e455f6ab0a320d56276ef10a5f4984e67aef12e42cad19157ac88151c7cc68f)
(k 7 11 0x10313e6585f18d1ea92065199624647a5c9191ebb0633e976cb9a9231768f1534cd355157681b2cea5b4832473713eb910e4acfb4dd06cb8aa7417c6b508cb126ef146499418abee36196289f432eb617483a266332e82a14e846c6f35a5c0c65f8fa8c3bcd62725f8f9f69da4d72146871de4b9f641b0c3ec832f9373ee769323e4f5064b89ccf499a72b1d6541273159b98d1e85)))
(br 79
(k 6 10 0x47aec8f85c902cb5183e9033523f1569ab43e91e0beef20da60be3e8ab4565a744791f21741237155988fd142bbec2ba66ef23eb320da62845f2128f27495a7b1b65a144d8ef47855bbc9b20da6b5)
(k 7 10 0x314a122ab314259885448a1214c52e6727f1155993a5ccbc34cb35cc7c7a90b4550a2151f3d4429eb611eab95d935464428853d4e74108aae50b3961a3c559092752e13a934787f10a8f08547a758628a9390a9d1261f485548632762fa4d6a4f5111453ac653a8f658cb2142ae96284c59c90a7f10a5085ca167a6284294c678fa5da6ef))))
(br 98
(br 87
(br 81
(k 7 12 0x11f4dc97a4651491928349eb6f3032f137679bd049188955a6f2112624c419226f4e883225570322a90909a28938d9210ba91913414253a4dd1e850a13787f15d0e2252647836a84bba2557390f21e53a246713d4a4a5a929a50a515391ea4951334d051223f234e522f1)
(br 158
(k 7 11 0x246c3478938d9ac3d6d6ab95348c919a4c347a1ca08674e87da6e77a4e3625c6755841aac9ca4cc325630dde6b479144289b1c67228254a6c978d8675593910a5da1c919ad1e7512f428a9ce4ce4e85a99d5610afb35d373be362735348c919a491a72c347d34558852ad1b5085d953594253a2cc831deab30d1e5d)
(br 137
(k 5 9 0x4b98c6f1668716a4e502495397890b5466e930ceab27213a48912439275110e49ce65efb)
(k 7 11 0xef4dcfb034a3e6e77877839f74124a9b9f677939839373bd1f530fb919073ed1f9cb0c56e3292a561a6936b89334c359be0e2a2b322a21ea2939b88308759907373b82ed4519122509368fce5f72f2769b88720e97cdcab10b56e0ef13b897cdc2aeb692a6f07a993725e55a364566f5147c2145d6188949d6df721))))
(k 7 10 0x47478cbc5691f55b4c4dea24dcfe97a3eb330c5193b4b496cdd25598ab61a3c24d5a4f556157211e24e957135d88f2744eab421d3aa90a94c8fe4391eab61bbc4e95a2751b0694764a8f5492f027bc65e870ce6f0c6969ea8f5a83bcee991123bd1f2ea74505de4e53221cba47aa48f8ee4d8770f320e7af547ad55646c8f93a4794725f1f78a1c47838ce55a930935051d2f91d8f8f556c9347aad46d7))
(br 93
(br 119
(k 6 11 0x4eb0c27c2e93e9d6189f0734f89d13ecb31d4c5793e4eb0e7a6b172428aaccc27e66619ad3b2112e59ca12af1f4f53e5585aa5c85848f10ea44af4855789f4e85abc41f4b54fae44fa74cf13)
(br 87
(k 7 12 0x1dc83ab92d78c4c8a835a867a1ac87479534bc5d5ca14839f64ad0747cfb97897d4e26559131393aa2a912269978af4479252e483041a4b2f43a247da3f2320e3ecce9f3588f15541c1d1f15197a7afb08383a3f252e9212064f92b3eea6876584bd534393e6b13e504659a9472851f9299c48e4aa2a144fb2e269d)
(br 79
(br 101
(k 5 7 0x9ea14215468f1512a25546ae451cc64953d3586b8991347c2abed461dc4ccca929ae329d)
(br 137
(k 6 11 0x8d2d427a815991f284ee172234bd7898f1f16b3d35cb4514f5214c22867b090ce0c22ad143c63f2515733946f54697a25eb3102af99c40a8d6b510555188fc946728cd69d)
(k 7 11 0x1731929725166172b397830ea32f125438b5274d73d47cac359660cab31ac8f51855c8446bc64a1ea8d0d651ad57223c91a6c43acc19d1a1e2b35a8b35e9ac2f4d63c4b959a8ce31f14647e96478a5bc4b95982769292d2c9735c1c5189ac7c5e90a5c8b98fa93154f4ce3d4bd23e9aa7a97ad42f535a4a5e2f54655a88674bca31dc8f2e53afb)))
(k 7 11 0x155091728e9871f0b55c835ad5e32f02ea75862a461a74ab4384693b2f1274b1573b51a3c41cfe4b4a8cad1312707978fb04998751958c383cbd1e2ccc30b52b692a35662cd2613a6b61cbc32a2b21093ad923274438d72dabc4e3ec7))))
(br 133
(br 107
(k 7 11 0x24c24e4a7aa3c9f13e559252e5271f1562cc8334cf54f9375789bbce3f3d1e64dc5798e6f599a6494b94dd062e481172639ad272f075488935689b24c9f2bd0a0baaf1069f4e8932ac429564e526af08354a7e0e27c49b1c9aa4aab166558ad21526b98fc84274895589d2a4c74984ea0cab1259c85ca0d3742a4d5e244a92744ec94b50834ea153f13)
(br 99
(k 7 10 0x2ac3ca5b4b25ef525f371561ad2624d6624c2eacc2d526699ae5e156499f4579ac2989335a845095e49ace430717296a3a126d3928932069b2cca59ac24cd6d3978932ac35b4e431f13e0ceab4d810a4f8f9429b2cc5a8853791fa59ad2713)
(k 7 11 0x7928cc3106559a67a8ab30c3c4f2518f159b4e3e156910b9a5a8cc3838f12ac4eb4e269f12f14247966a39b893172b326e78972831e26b156498a141854a74418eaf13585ccfd2f59c845091e4196613a25f55525e2d335a8e0e2ccc31261ada6b90855cc84478b9ab966618aba15a73d2aaad89d2256a34d0aa38f844ae4ab1564eaa41d66e2257234d414ea141132d7abc626af)))
(br 138
(br 78
(k 7 12 0xc332c8f25e41cfb47e42c71f64d60e24b419b9498f8fb1f71130c659f7419e91f0ba2244dcaf2351bed0732e420d641a1c3591e5463eb508383a6e44451987518f9765eaf12f32c97a3e561acab1072f8388f2925c9accb8f85f1452ca0cb92969eb2df69f0939094612721127519795b524156a3ad8a3a4c1c24d473715e51c96824944755a47d24a48aa8311f51ae53ed7)
(br 63
(k 7 11 0xb346c25ca35cb4c3798613eb34390711e599072f11f3d2e8a12e546af11d2e5a60671752242946b34f91f1726b1e240972b30b3838559733927e3ea3579aebd0b92b9864dc51c7e3a21c9728d1b34ce62568fd14b912b47e8a5caf495a928fc753ead)
(k 7 11 0x31c9f0973791b4facc519394d5112b741978d32cc8328d3eaf156172b32acd34b8b31669134d3e20435ae41e46b5cc855ebd12e478a9a82af9e89710e9b9788715643b5c1a50eaf51ad48f8b3978ab28d1e23e4788f97ad58e2e4bd2b5ae25e51ad43ed1f69848ae5966baf4358cb51ab53e1a62d66e10747d379cae5232f10247972568ab23eb91ea5ca3d6b3d1225c95a3c4c70fba9a5eb942c855e93)))
(br 143
(br 78
(k 7 12 0x1592a3355145198e5555e5d1461a65195d5e890f34d87892eaf31d2635d46b518e558c75a85aa4e5e1965aa5c31d6a65a4c4496aab898065ada4b5178abc55b5d471d08f16a1ad7297658b528dae126b92d58e8d11e25cd648d135592f6989e8850d6972a62745658cb0cba28a2ab5a65ea141af355c935a4a4af151a7c47892a3e461465f1ac42a3d3e23c54a7c54a06adabc3ca5d96c3)
(br 68
(br 90
(k 7 12 0x5646595e55cf4a8a8c44d8e4b8f151a3410e97598f1222acb1d36022ae4d62229cae4f13391eaf2929ca6a88ab2c74981a66b57a4c78a1d472f0b34b8c723d3631c57a3ccb4991323d563c457a3d471d)
(k 7 10 0x18e4f849cbc8994663a7d5e126af28c2ccde12ec712eaf34d272f5ca1432cd34b87893e47a8c3f91ec725655c753d4f228ccb2a8cb69a5d668d0972bd0226c970b305f4ba4e5eaf1965792e9f5c89f34caf25d56bd))
(br 90
(k 6 7 0x51c7463a7c18f55979d44769627cc7898d30975cabc358b947b1e5f511a61595ccbd5e12e59ae53f3d)
(k 7 12 0x1e25c956d70755693d27aa2cbd0aaf11ac71a6a885cabcad328c716634d8e614f50a34ca2aaaaf31cea25caf28c8987151ab63a31c51a7ab9172ad6182a586ef146d708f59952c746ce431c59a5c671528f28d1a1c4a30caf15e844de2af2a49724a32a8d5a17a5998447cf50a9f051a7c97408a947848a7c42a5d72cb))))
(k 7 12 0x8f11e83a2609735c4c35c65969f0574292e4f92111a872928ca7d960d68523c47a844792743b2d86ef06b4f996186cb3a9073bc25e6b4f997139a88f44c979ad6a4dcef2274525689cd44fb2d5216b070ce658775ac4e0606b9ea42cb4ac90a5f073bc2ce7d4fc4d0aaf16a5595e4ec5e88f35cd447ad444da641a153ed7)))))))))
(br 121
(br 107
(br 133
(k 7 11 0x25e2ce819e66e9b1554dd3525ea949880835ab420ad4a4ae64b2f47b1c1fe3e11619c5f49cdc839792f236a9136b537acc9391313b218faac0bd2bcdd665583fa84ab638ab215034e92128f2513a7bcd484a6b3710392d0552bf)
(br 151
(k 7 12 0x5cacc13abd808c526ef50b9a5d952d92c242d4a98099e628bf4e89d09728e6b0112e49b3d725045acb58e16751b15e3130f759832bdd5a3dc45b3d6a2d449916a928d8a59d2b4e8a32d42156651bdc5ab3c5687bacca342a4c1dd2b499674ad0a9d5c854a1435ad45abdd8f19166519362ccde16a9b28da626cb328d7e0b95ed54f5167353dc7b8c72ccd651ad52f1b)
(br 160
(k 6 9 0x11b17f191278ca362cc558a35acfe264dd1310b1b5fc045f89fa8c9fafe362361465f55cfc54946bf89b1423c13a85142c59bafe3213abf0835fb1e2626a62afe36f7)
(br 70
(k 7 10 0x5fc25191662cd7213aa38997f1f02e66b1359888a268dcfd1f5191b47d474452509d8fcd57f0123e26ea32fe362d53b8c82a49d499473589b3c4de32425110912e69b194288fc6447c456a47c4e98f1346e6af7)
(br 61
(k 7 11 0x119156519475fc6c518a35fc4c9093f8d93f2fe270104ba762610a5ecde36cf22625cbf8dbdc194329e2a35f8d328c975689728d6a16a9709da7f012250a5a93aa35c84e9dc316ba316722d49d78cfd571f)
(k 7 10 0xcf2570908524e6f190a32ae7e2f451a157e67c4c28e4e2e5ee67c4449891519194e959245e210a49a8d72122b3172488752a4fb3f55c7c216424dcab2fe4a146851378cb1426c9728e3e27a9767ad69a2e4ad19eb58891915678c4c21546485131472754c044666e28d7263bdc44e6e78972cf081a1d462a4b57889728d7212e549dc5a922549e33f55c7eca69))))))
(br 123
(br 143
(k 7 12 0x348c68f1dc4e87b2743bd155a5883bce435d15729709d2e4ee404b913d1ebb0eec326e4dd0e2e48ccad2e1595ac651ecb0914788d2c446cd428cca2451e244ff2f9b88f08d30e6b1b2329b8a6c6497cf56ab9042ae49e466565ed152eb3085479194e89728d72111469625ca5ca32229da2847c658a0ae9711a9108532a8ca92766abf)
(br 137
(k 6 9 0x32c59b1c12f670774ecd4b246cb931cd60ee970ad9aa4cfa10a5f62b3c4b89d2a44ea5cfa2f48559863a15422758abf)
(k 7 13 0x97acca0afc23d8e5999628b234d57f0917e59a6e23c2766a62afe4623c33c8f659412e5672718e5fc8e222fc2f52e4ad373f91e2157eb38dc0431d2b085ad8b510ac59b8b2a157263ace5e126b5314cb678c72ec9bb2c2cccb93a476f0b58894d5966e65b3c9b863d0c62ace9295cbd1e2744ba8a59d2b4e9d418f67918b328c2a51e4b94650967659b8284b39bd9656852469589d284a39bb157f19)))
(br 103
(br 143
(k 7 12 0x48d969d12532d3abf152659768f0ce4388daa49d37832cb556a1c4e92f48513549de6e9311b429761e51b548a92ec85bc53a9b11e2cef1919670ae27a7e9b1228f9b89d3c42a67f375fa8c4657296a360ada88f19693a2e4b18da6c3c9e26b2364e9228f318b9274ee16a5c9ac789724eb2e0697)
(br 137
(k 7 11 0xad09d3ba5c1dd2e9b1764d92e20d8e25c77097cd52eb931c17a979acdece5927e12eb9b389724d8e6b0c7248a3a6e63cd6a218e8dd248d8a99b98f353a85d93a9b0cb5c98e4ea5ece7d0a94993646d464fd3ac5)
(k 7 10 0xb193c4497c641632388a329b111464b193b2c2a60248e4a40c3c523808549de4a8cd9e5e4951146e8ebf11e62a424845e9eb2f2c64617e59d47258586297a9b17abf8d8bf2c447acf251465489728d2d569674ed944991e65ad4498a93bb163337)))
(br 99
(br 128
(k 7 11 0x2a4b52c458a5e7d27e97cac559262ecad2a4831162a5262d52e6b97c4c3f87f9b9132274107d49c2cb19f81decaad0de3f85d154588ba4b21e828508ca1296a1d2e49ad65eb310e48c88cac5068695c9c7acdd621ad490695690a5acb454bd65e8f11b4b5624c9524bcbb25e6b23d3abf)
(k 6 9 0x888855fcac2f87aa0d7f130b58c85ac65665f82829d3b97e28493a8cbe26bb12f598b19b97e23c4dca49326f59cbc598f69bafe4a1bcbf1424ccbc1f53a1bd12ab0509be5e8b13797a4e270b))
(br 155
(br 78
(k 6 9 0x2c48f9dc42d1f3bcd44be4a85a328fd9c89a3e1e31f42caa214a114639af6373f0ae4d8e65e88c9cd420feb165cac2833331632162ab09731a6ca38fa1703)
(k 7 10 0x214f140c3d91aa309631a5c225661ec7aa068d23e59af5460e6424fe8554c04429ea2a4a111ab340e4a494a93a935494a344c2c659ea42881bd459a152eb10f641919398995991923e81c9552264818e6912068923e3c509206aec2e4a8c9dc8490396891216324fd039295d46c5))
(br 143
(k 7 11 0x9126c429e2a88a93c64aa313648881a6d3a24485172bb08924546f1a399c5482a58a992255610aa35c8a90852468ea3789570ca2a922a32ad3a7715211954b1556788aaa8b11257011971925ef14ea1ca8a5a7889a9eb515c81d4aeb38d8631732305b95b2d3a97)
(k 6 10 0x2a4bb25c5994654859c052f1b1015e98a0d30131552f105ea8e022156240d76b910a4954231513494975eace26ca12f65649513464ee25701496069d)))))))
(br 133
(br 103
(br 107
(k 6 11 0x1cc44d7a14b97a4eb95aa0c9b22681906af1724451f23d521072744d1f4eafc809ea89a3eab0af4189bb3857aac9b1cea62aca92bd2f3dc7a90a5eafd1737)
(br 143
(k 6 9 0xc71362acce0669b2acee0f227a6d8f231562ac214ee9b9b89b63c4c0af275327755c0c338be4784d93e6ea3)
(br 137
(k 6 9 0x4d9573f1461224e9f4c541c9c518a314d3a09fa1a0d72f7136c71060f67d315561649a90a7a9f4a4b15361642fb154737)
(k 7 13 0xb1246908b52bdea2b323979dc7aa5e48c14e472f47b1c5cbdc4ea7e11f490c5328f15ec045584293b4947c964e524b97bafc3dd5e2f4f71ea5e9eec55182147d314a9aec8c629ea792c42f4f52c86f1a58aa34d8a926c7aaac8302bbd4b20852bbd58aa35f9010735498e495466924a771622d5563dc8151bd51f37))))
(br 107
(br 85
(k 7 11 0x49492a7c24e4b1f24e4f93757a3f3d07b5789d2be029389d22a54abe0e2cc9c875a5b4c938fc841528ad068e54e6e52d2d485358f8910b654a753f13122054cf633cd54148af4ea14723737459271073747aa58a23e939dc4de2a9399d3abf)
(br 94
(k 6 10 0x2649325e9b1134bd0605c9ee8f214bda62cc931271316649bde6eaf03dcdd5e5c93abf17e4bda62265f889c5525a5a457220c8fa26d32fd3a9f)
(br 76
(k 7 10 0x11b126c713a63a6e27da6ad1262449d4fae44dd2634c9ba4c429be5e4facc226c746cb94293a26b13226f79b9390d61ec6b89a15a6af26e166c7222a0aa51a0a659c6c29966c72e50a116a96290322d3abf)
(k 7 10 0x15a8f47c8fa267babc598a1478a92858e494f749d1f4eafc8d88b24e8fa273508f69cbd8f830a949846d526f5984ea0cd32365093740cd3489034e9bc1f863cbcd67ba4d5e0b92b4d6932cc22a9d2d5728309d5a95a59b4d3f3b))))
(br 99
(br 85
(k 7 11 0x1370fb072cc17d3a3a91d5a9ea2a31d5654992c7c15e499f4a18389f0ee9d8fc84284be59ac4224499de3e5984d95734cef1f22aa14e91f27d5a15e8fcd422cceb526a27ccef53ec4c05532c7c899f53abf)
(br 76
(k 7 12 0x8ea4b1f09f8fab4b30af0eaad479353e8446da755986989d61a3c4052591a069b125404deb32ecbc0aa5ccbd015982bda67d28497ace0e0533dd2c3b966d38fc845b4b98abdc598b3458428fb2f47d3622c42a5eb33789b4f8b32747d49c4c4e9014949287b8fcbc539189b22e268181d489429bd66bf)
(k 7 10 0x2272320e5fa27271275fc941ee4a44c7ad2e7244c91afe6b1f0bf97a4e25e9b23cbf808a124e8f8387b23c4d5493da6e3e2464bd3f5fa6e27830b134c939b8389acd38f89f11e1347135a4e0e4dc4bdea2c52f839bd673b)))
(br 95
(br 94
(k 7 12 0xc2a315e51c6c488c551bc444a0eb90f1598b32649b5790728e2028596ae48f8852465ef111a428792448562cdc9bbdd46571661acf12e5469f11206a59cdc9ba3e26b3747cea67166448eb0748aac1ad0644d2547d0712581cdcf75187f28e2a9dc28441b166e20e0e8f99d5622683a0d4347c8f9ee839ad3e9d)
(br 85
(k 7 12 0x54cdca993f0714932a8213d2e9fc7548c9c23b255087d1150eb2533a866e2860e0679a89f92a44338fe3b9963e9d0ce224ee23b5d0a93dc045665a8a8a18ed243d62a54d066e05d4e99c4e86f1ea819425d142694587744a8c808a1226921e4a9a08fa61a3e4e24a968afa0a3c57a260ec5)
(br 76
(k 7 11 0x3dd070c39f93e28cee818a33dd07a9a7447cae405251671f939ee30cb313a4950aa383c6c42a3e3d48fa14ee2ec8fa4a9d9387a90b2d838f57bae4b3a267a8a3147478f842c051f3d64e282969012e66a8525a9abd60ef11228a8f540e822142e50a89152579d43dd5251b14f62bc54a0c579529b09d214b225a7740d8aa320662accaf37)
(k 5 9 0x6196622d52509374dc6c30d424dd5e8f12226c8b54bc489906818ae2bd1f40d869d))))
(br 123
(k 6 9 0x12320cbb4dc4792d5ca36b303ad25664d63617a7ad049bd262a2bc8334e430701d4ee2fc8c9d246b926a34cdd5f13)
(br 131
(br 87
(k 7 10 0x24ca3146772362a53a1267522699789ac5c9e2b30752f53a5c92f0eb2178a0c1a626106519dcb397cdc9f9663baa64fd531dde20df1348459cbd3213ac51e2a99ac1ae42935eb4c9094217433ac51e2a451b1458a4289d4c589469f2f850c4c3e94262c84eeab)
(k 6 9 0x97a0c518549bd622e65eb3106c31664cb4c5a91f698569dc62cfd462a4b558aac428b95e8bd5a9225d98613b2113a7923e47a8c7aac5569f))
(k 7 10 0x2ac91a0651a6c3c4b94c8f15e9ac34e3626d5617a3a9ade24453d13d7891355cfc3c53635a7cb3ab99c69891a8d7218aa35586b27a90a267b24289aac55a8de217b2f13a1d5e255c4eae7727e818bd5988f26c899473f147032ccae0f659cbc5e8ea55c4c4c97a3149d55a8cef37)))))))
(br 145
(br 103
(br 143
(br 81
(k 6 9 0x11b450b51c596f109d1968a13629d9de287091478cba295178a5c4d4c623219612870b1915a89a50e545094b98ece21e7f37)
(k 7 12 0x9f2744bae43b84f92e7135bc4c709d27eae63a3c2ce77a06b12353a47878935abace6728a78a1d3e2265b081a349f5c9e26b14d2ecb0ce4b9573b8bf12eb147aac215524553a23c63488b397a26a63aba750e15e5ca4497af45493aa58b92742b66e4397d5cee0eeb93c4530b94294355d5a4798d2e21c809e44bd5a4293c4ec558e9b))
(br 125
(k 7 11 0x13a78cbc4bcef4e9e28709d979961e34313a78cbc4453acb4389d0bf3193d398b92f48aafd169f12284aaccf47045686b144e8e242899967ec71562adea5e99612f3ba6c658652f426d631529a2c63a0d5f37143318d6438ee47815c99a1a7c889ea8f3989d09ead6227a8b95ea7c214a6af1618889b9955ea94588aa3c11e9ead53e455454ec44f515a429224eabd06f7)
(br 119
(k 7 12 0xb52b48d91f3b09723d6b1109d33c0c4451ef5081d9d3a5492ecb09d33925314f54c9114789d0ea9765db43152e568f75a88dc444bb2d525593c56856a3cbf4e84457e8b5487332c88996b924e7baa488ad53e2327d3148f5599440d8a44d03465724e465c656a1f48f55a441646b4f9364447bc052ebd)
(br 137
(k 7 12 0xab0cea325c33832a8c9f31b2c4dcc69b09d5e89b489dc4dd961155466e634d8c7418419766527e96aa2bd3b87728c2764e13a8725e6ecb1465798e5c93a830856397a8aa6ece5915e2bc9f7b8af3dece122af26c9f2a21228a97b2fb3a5d726b26a5a90a157678895f4dca29d42165a9cd9c5a89b4b977515783392eab7a84fc9d37659f44e8af17a9d4d8975585797a9d2ad46c5)
(br 155
(k 7 11 0x25f1525e5191e62c249c8c518a9aac612f50d22c4a65f825d6257c75064d8a3146bf10a212a37aa3cca1322154662a0c62a6c1627ba14d27aa3e2a25c9b0832c92f1a58aa35ec04478ee1f4c513a3e98a9b578b1484a9a3d9719)
(k 7 11 0x8ca027731c116a9a5cc71de034705ea2d2e638ef2f069419155ca4a25f1d2ae32a2a692142e4b3ac50a27cb12e51d5ac460255d2725c45a7f11117150b12e622f77aa3c479565ca1259d038c8a38b993d54c512d6290a5584d52e8d2157367809430549dd1e274b997d9c84d1e4abf2227884bae458a43430b98acf60217f430852751d33d9e4a0b950cb227cb14f4fa25b6747c042aa9d2c89d47c664ecb))))))
(br 123
(br 97
(k 6 9 0x28d1b2e5010855cc641dc6397d0e2657e20c5153311172f54f87113a8313b0157bec31e0209d2453e6b1dd731f09d2e44ed14f58895307b4ed1632ef)
(br 79
(br 95
(k 7 11 0x1457aa3431d455da1421632a2a7428b114e89ea32731063993a1a5534d429443d42e4ce479474546841a3c8ca0289b1d0a07da6a15454e98c51488a02f546831906c74291f22b195153a99236515725153abd)
(k 7 11 0x5a9ac77c6c5e9ea5a8518815697a6b20e2ab920251626779133ed155196f515069d0264d6b98f84e97e2617c28d2f2fa743889d2fd142369a515321f4beb97d9013ed2b13a7aa651ebb11e0853e8ee9d89b4c339f6404b94791110b190858ca2b2b11e2bc8a96aa2c4686fb44d06c7))
(br 67
(k 7 10 0x23cef1f68f90147cfb4ad1ebb14629891418899de6b15a51a0d021ac831199ba022a4a2a1626773bd3a47cfb4ac95a0c4d61228c838ccdc9b8c695c048cbbd1eaf2560eeaf8984dca641abdf61dcbb8f82b4af42a74a9285de4ac959f6830d2848b18ccdc5a95b01145888b58cbbd1ec7)
(br 95
(k 6 9 0xc528c428f547d8aa91465494550944235461ea62cdd5223d426311e2455e233375488f509d44de360c58ccdd1e63a641cd2e1955e19546bd)
(br 87
(k 7 13 0x12b1192fbec31df695a0cb7aee97877286c77d85898c9d286c78f91f23cc795c042a47ac55012a7190ae634ac8c8b5148a98094d1e0eea32deb6962455124e94df61d4a6a831513aafc65073710a549424c91917c770be3bd14134893b8992fd4d0225c8545442a2b412b2a096fa6aaf195153b130c79c8c72329d42832af44c922850554ba766a25a9ec6d8a4051146dea2849d18a3a97a4ea5e8aef)
(k 5 8 0x9d2c4bd77a5c8f23e47d1ebb056bbd162c4a90eaad2d51ec7))))))
(br 99
(br 143
(k 7 11 0x9f2ac9d23b010bb468ef3d9862ecc3388bb1128095eb28707b4b84e8af3a9ec4eb0d1e1524e9327b30cee2225ca64174ea7b15a3c5095656a40576874dcbc5689b1a48d5d844a6d3e09d4d8ef5755c4c15e7b2ad120dab949496a157622692a1c6326c4faad3abf1564f8bf156534389d14c4697cbf3d87515e6310a3ab0d1eb1)
(br 93
(k 5 7 0x25abf2028f24a11f01a1842a6c428f6bf2228f95859151969f49f286272f)
(k 7 10 0x10944442afc20d0e31957131568184ed0e2219d42ef16a42bec4bd135797e15f135a9132fc8f3ed624dc97a6c5095f133ec8f0ae44d253ee8ebf4ec544bd3a55d2f3e83bd0e20d62afa194317e58abd1e136216267d97f3f2829f92110ab1a1bbc17e77a0c9b2c881bbcfb2f2b89d1de579dc2e4bf10aaf4e8af2c49f5a964429373beaa1df2d5a9f488bee8f01)))
(br 95
(br 98
(k 7 11 0x152f50a39ba14af10115337479dc509de14257cdd1e12f7a97a90cdcef8da5c4b8479dd271628fa5e9a2848da5cea12e9d4cb0c1eaa91194266ea1399372ec4667e49612a91018f8839babd1e15e8f95c77a3ec312d47e9a12319426ca5ecbd3a8710e13b013b94777903274418e63d4868f8aea90aea39b88b46ca311d3ba7496aee4eab)
(br 78
(k 7 12 0x418d7574445d9dc3b89735af44968e4ad2ec32327d9064645dc264a51c7daee2617b5905e94ecf6f80a1c494970cb67809199990110aa2c448099e8eef16748596779454f515898aaa8b33197158c93517a2f4aa0ee992f4ab8e84ca7c632f5735580c9c809038a9090b250c568e46465c0e661f445562a155cdc08aae6ce9f3386b30d2e28cab3b913494496b284c045165614ece4dd4581b2d0f1f)
(k 7 12 0x4449f09f5c956bd47c518755483bd373ee36af23635aa45192e15e4b9ad32b94284b93f1b1462cf2f4b844a5d3eb92ad7b010874255221c9a8b97aa5d1a0ae43aa43d986479729742ac49590692a0227c42a657221c18d2e0ce8d4fae4ab8f9134064ebb)))
(br 119
(br 98
(k 6 9 0x8713d47d13568a1589569709da38ee4853d27b332731f4b88b23c909dc0f258ce63e975588f939a3c4d0eaf0f647851e42ab3b90ec3)
(br 88
(k 7 10 0x4e82b9450a274ea7b08547a1c1454ed1d5e275274f847abc88a32516069d43b2c1969d4384ea1d3e1aca10753dc7d2ed311e26aa2a750ec322212eb5578549f5ea16a7aa1c2bcea23d6a7a95e021ea870f6afa388f21c69a5e3eab)
(k 7 10 0xd31113c53e43abc3b90e1e52eab18640e422bc6b0ad659455655e878c91914588843d1632578fa741e52e2a4bd4f89d2b43c52e4ead50e08f4da1c56a5c5e96a9f0973c90eab69843aa4939254d50e9d6194713a428ea5712e6b135214ae28e8535c844e92e549e23c6b226a9d90a1d5f01)))
(br 43
(k 7 11 0x172495e2ad10eb50a327cc64c90e8526e1dd134f48778956750ea2142793f131e2a34c8455033c546b54391315959d46b555a243b92e44cab4d8774f51e18c47a1c44aad46c52025c996445250633dae41ad3ecb9e90327c9295980a1e5e515092c6a8a8a4fc54a8bc496a7ea2843cbd37a8c0d4615697d9c774fc9f89a7426d564e91e2748f808b3a069d65823d468718c4d86347aae6e22a9d21572b1)
(k 7 13 0x1968093a78973471373713a23d62ab1724e9569f0f218c9f8984daacb90c68f58a5c898c52754611262a8c2aecf133d986102789724eaf4c3978bb17a892753e7721c23d623c4ab4f85593e890ab51b14ee18c9f18a791ac3191e315565cac52e2ac8f1e25591e1e2c5519a4518a63c4d647cbc9f18ac306347ac50e71)))))))
(br 136
(br 103
(br 125
(k 7 12 0x50d1b4ec4d6360b9516368b0735f9069f1724ed9e66f728a9ca762acb92929d99949226498b13a8f72fcb145cd637472365e86bc6cf73f10e13a9f13a7728a872969fb1e2619c8749c7c525131ee938d841926f716a42b5d7221cf70bb22ca64188b17d2681d1d3b2f)
(br 143
(br 165
(k 6 9 0x2b4a315a5ad84212975687723d6aab0930f29f5a8630c649c252eb90ee27697d543b92e8ed26fa0f68ead6c20ee31a5c899476712731bbe8a9d2262e4b527526c7)
(k 7 11 0x31c588b13a98c9089b23d62ab0cb4eafc978ab90a4c5f8ad2248f55a8c5492e515461335897e51d153a31c2c4a34bc6d6b1910e1ec9d31d2e4789d16289a5c8f5588517e9d18e8f0e247847ac4bf4cd133aa5cc61564f0ce2742265f1b4bbbc89a7cc74985691247aad475f))
(br 137
(k 7 10 0x2965fa7cab17a1dcf69713a4b97a9b07b428c73a93512e26d0ab905ca1506c7b39644b8286974292452d4728b2f4bd9d724fd2f51d4b639ac27d7251d27558ef27c771473b9de7b4e893a74be24e97a744bc6cea27c4bb2c9b15e4b9ec20d3e20c7b4bae43392eabb39f421420d3eb55c844ad556d7)
(br 119
(k 7 10 0x25c9304ed0d8e831ee555623dd263d42757e58d5c4197e559945c85f9cc834eaf687270974844bcf4a4a7af7498bf17e58aac9e87b7b8631ed6297a1c6c9d955939274b521a184ed5420c7b4ed0e5f03)
(k 7 11 0x27f2d1ae81cbc3dd965f92f6bc6c2b5062c4691d52e2c55646c4fae48f658bd5f8bd2d4ab16ab96bc9c28ccb156d714623e974393bd43593a3e865a74ca46cf71064bd7e65a74ea3dd1b2e4cb1728db5d6b19)))))
(br 123
(br 97
(k 6 9 0x93a5eb313abf12f24e8dafd0b1925ef509a9953a1729997bbc07f21572514854ea665efb09f28c18d0a9712e3f90a995c88d52d2f638b91733d525154d497d153b1f)
(br 79
(br 157
(k 5 8 0x8317231dead72e6419a646e7a20e86ef038a4ca3358c7a59a71f1455253d978d331e3efb)
(k 7 13 0x8da66f505fd0e36d7083a1bbc4ce36fb18e4857217c3dafcd78dc4c7a9ae23df62fc809ead726aef0b3319354c97afb8d88f0ef3d686bf1727ab5c2e6027aace4e2d49d2144ed7c4693a5a90a216e22e49daf98c870ca49d3a9a832d147d429ea9928abd89d4c778a334df62e5ae3bcd7418b95986b9674947c6386545573434c84e972fb2931f0b35cd0d7b2f))
(k 7 11 0x47c57bec5dbbcd7047a0e86c71ae779f618eb18f8bb34ca31f669d4c4197669a7477a3e3bcb31de83a1b1e5e871de7d8af3be263ec57d1a11e299976158c7e76232b918e5253d69bbc214b323c9d10ab9a4a7afb0b917b45a4c7e5e93)))
(br 143
(br 85
(k 7 10 0x18ead10e1f53e9d18e5f877cf521aa836932ef13abfa5d1c448a38e8d32cd3d484a34f8ef25cc758cec448fa2fcef4e89723cea18ead112b5348c70c744b5c4ebbcbf3d88907d2f97e9d4f825e6b1313abf8e8a90b363ab4508fa9d097448ef47ad5635f)
(br 97
(k 6 8 0xbf19697097588855fa5e8f1765f92eb913e1fd7e9392e32cef2928091565afc2fd3e12732d9d974543a7446947428fb438ad216423d443ab42a8f269a149da58712665ec7)
(br 79
(k 7 11 0xd3485130d332cfe32d131976717e8a9d17e2d49d25cbb8994617d26b912626da652e26c70b9598b92754625cc735d264387f0bf2ccc742a24bb1469d4c95507717eaa9d09da2aba28c93aaae57b2f12e478d349d3a15e975c84b9465aae5ae0d6930f238b4d8f3b)
(k 7 10 0x9d34c2e4ce3b89d34d134babc28d72bf09728d72d70ea25c8f0ea9b69b1c51a7614597abcbf4e8b3226214893d50959cbd8e871724e9961dc97a5da621c2e513172b397a5c8d97246c9b6989d2e45f3bebf475789da144bcbc42a8dae1732144c5cd2c90847bbc469c5633b069d26961735d51549af8ef2e42151271aacbd8e93))))
(br 119
(k 7 12 0x9791e55a1c46d5e0eb2f699569725e1d487958aaafe4e15e9327d7230c978b595a1c508b5aaa4d8e27290c4c556872755d1c958759782649fa597e7dae43b92b44d2f3ed3e44d7e9d097a758644d26c724e20c7713a7b89aae8ebb25a8d85cac4bf1434fa5cc70fa30d1e63a1e562e4c32ac2f53a6395661a1c9d9862827d23d56b1186bf93881906c71036389d5d9ec9f0752d58e931524cb0e5f01)
(br 107
(k 6 10 0x27c639728dd1c95cbc9d889ad55615713051a255e5f9134fc6e8e0b9518bd5fa7c5197eab9382f53f1b1664996ac71464b86b4f88549ae65f01)
(k 7 11 0x855893328b474e89d5d8bd05893e7d89a029d558b113599a2a8ca7423d3b016183aaed150eb011014c8eb1b0bb4cae44060608b7dd1e262a7014555f4f9651748a86580a65869d1f68a81553e9d2e602bd97afc2c57e2fc438ea5fac6567d85353e49956b1898a1c9c4797e20cb997cacfb8a913226598ab5f91f2712644c479065f96767438831dc8f2b4854c835c4c7a8aeb31ec2ce26933acbe02c7))))))
(br 103
(br 137
(k 7 11 0x24c9fa8caf0a39b896a8dae4dc494bc6c3387b4b83b87d9aa2a97568890834c827b5d12a3126a90e23e91297628831dc9707d4b912d75aaac378fa1f49b3d9063ed4b3392f1533751cee224770cbb39651f232a89f444b152e20c2a51597a4c41a8c4fade4fe064dd498a92e7b6ba74112935a8834e91a20c8d1f53222a9b0af40cfa7da0d5ac7)
(br 143
(k 7 10 0x18ca4a4d0318e4b8f19983c4d6978193715e5abc42bd5b5ab1d272f12e4e91e638891129712ec71363ea746392e4ea3cc62ac35a5e06b11522ad3a2a49d298972a465a74c62ae06bf0ae4fdae0973cb14ad225560bf27206d74e84e88d2b4d248c9c1a4c6974789f16b5d08d23c893392f670b53597e65c0de2a3)
(br 125
(k 6 8 0x13b0a92f4b56bccc32e37470b52b5064e840d3a67a38af26c8324daf2f16a5689397824d8aab18aaf08357926ad908f532c41abd6337)
(br 129
(k 6 9 0x4e99ca34bc106c58ca4a12ec580c9c0b2a32c492a764ecb0a341a4a2bcb578b5c2d5e21ac56a0d8e2669d156c5908339969d2ad7e31c9746562ef)
(k 7 13 0x792c4a32022d4ab28cb17a89303cab4d27aa8c629eab19ba3c80880a8d7a13246c0448d25eabf1062fc58c64fa24d8a156792c4bda18832c51eef126908315525ac04f22757e2033b18a56a4c1e4895abd546d70e678822d6af12c8fa16a8aac51e1065f963194eb2c3166e4ed374792d49d962f4c55f8c52d4a36b8cb35d3709d65afe4a2f4631cc90a4c9b8b53152e6bccc2c5255697a628b15ac05df1b)))))
(br 85
(br 95
(k 7 12 0x245510f2b108fa44489ed12bd2666b8777d87f0ca778f9334547da27472062851f92881d05498a9743ea7c3ed7a81865509ccce19493aec938a19bc543f8ee1dd131f51a7422cca4c8fa40cf226e93994939f5521f49ba4e654e8818ee5457699116a11033f93f3b936237534792745aa440d063ba74ba22c3c9371e5469d3990720e9b95c51a4e44d1f6b850a8e0f5f1764e91341d1f51d1d12c5)
(br 88
(k 7 11 0xa316a3ea3c4d91e6711e971664fe267d8b38fb1c0fe41a853a49854cbec52cd2e2249daa628d53a397c5aa0d5e454a0bd441ad53e2b49f8afa9b14a9ad51f0709f1fc9756a3e7a89f25c8fa3d6a2bc15f3983a4e8f08fce4e244a5d8aef)
(br 81
(k 6 8 0x6718a8f1126293a770772258a186224bf1f4f91f11250c5444b155e27e2bea6c547c1c3ba2a116af11e57c051f5a89f2bd150ef1f4e851e965f2a683a368f13a41d1344abc4ecee24c899fc7d8ad7)
(br 137
(k 7 10 0x25c9b9e3473ec4e9dc2ed3e454a3a74932ecc557c1c5d93fa38499f489126449a6778fb1c498b50774fccc4fc549fc7d3a57d674fc57d4d8ad70fa4e89ca4c2ecafabc975e96a891e29d8f854a72d72728fa5d8aef)
(k 7 10 0x24e02d71262ccfe2743d4fa7f27e47a4e021fc971a649a3d8b071494b93e2249d63893525af1f1075d8839de276ef7d9ae65808fb099a869da75f6d72062bd065097a56c1e2a0af7db5c449261bc5f4b95f0727e9ba762e893a0e77ad81a6793bc1d27a3bbd8b21)))))
(br 97
(br 76
(k 6 10 0xc718f150a92be5e41c5f9fd1a2bcc720e6b56c0431d1abb08f40c7dabe0e4d4c77780ba8f6392f2f28e3e1470328e8392eaf20292c7d7e9d1de2069d2364e9757ec5)
(br 166
(k 7 11 0x40451aec41c17576c720e7dabe5e5192741c83c0493c7d7e9d0bf17efb9385897f2b4be0e5263f15152588ef41cc746bd43b92e1469d13a9725e8f838a1236a9244838a193a757e284a92425fa75dec5)
(k 7 10 0x11e4b88f11eb163c7c5893a11650a757f2708d25c8f5882fd973505fd254281c553a1429723d8b07047d3ec722a932c55a0af97c0477ccc63c7c5f89f8f863cbddf45242a4c553a2fc93a0e8f12f49d7e1434383a5d8a51)))
(br 79
(br 94
(k 6 8 0x226a4851c1cbf12e5fb5e031b05fc05de28c3b92f132fe3ef120e44ca38f8449acd32be5e10647d472f5f8731edae9d)
(br 157
(k 6 13 0x2027db5c63c7c59c1c465ae1ae63a4cd32ce3e4e62a0d735abc5aace025dcbc31cd78ac8415a5ac049d2ee0e2b4b523e9d6ba8c15a4ebbd2e2d4579969d83883a0d8eb1)
(br 76
(k 6 7 0xf115e8fc54579522fca9468af15e6b56c04284f518f1f46aec3bd763b8d328cbb2fe3e35d2f0ee4bdf71328d5e9d)
(br 175
(k 7 10 0xb10f55da345797e8f8af47e2a9d13a41cef589768fad4508c720235e2a932c55a2ccb10fabb20e1f60289897a3dde935a8d70a36babca3b2c4cd477791583933455ae931271f4e9442fe6609d5fc064e2ccad2c51583863ac45da34808c735e2a58ab47798e6bad449d9644d1fa2a768e63)
(k 6 9 0x404bb12731d07a9ac42fe024bcf55da34998af0af51b5d45a38bb23ebf2be5e15f2f12f5797e658aa748a8ef9987898e69146d7a39151ae6995e3be3e9d15e63ac477aee5eb5)))))
(br 73
(br 151
(k 7 10 0xd327469a3c4b88f3c49d2c576ef12e3ec3cace6e1673704bd349caf58a8ad4e0eaf11a0f2a94553a13a78c7c9dc555a2bc47aa43c8a9b2a758a4dc57a757ad70a92ecb1469152ecb12bc8a8efaf877a3e762ed33654e845d3447ced6ac7)
(k 7 9 0x2c4bb32c13b132c576ef2369b8efa985f0bf0751abc569072a7135788aab422cca4eb1546d70ef909622c489ad4ce4cb1c63862bbcc735e4211e57c1c4555a23c9d62b5d4618aef11e57c1c47b1d633b))
(br 94
(k 5 8 0x4b976ef146359f62249d629373c444bec4ea8e3eaf0c54b8974eb5c78912bf)
(k 7 12 0x2c48d0bb2bcca9d0ca2bd3a9cb1428c9d6b98eb51075d95e23ea36b91f63cec2b51e16262ab435ad52e2ecc5508bb2068fb1c7dabd3a35c6b92e4ec7d4602eabcca9d1522ecaf4e88f274bac51ae63ad69a1debb18a4ba0eaf11f579013151f51b5cc79d944518bf2be02448c70fb3587da2546af4e87797e63a35763bcbb146d714644afd8a99)))))))))))))
(br 122
(br 121
(br 132
(br 103
(k 6 11 0x35d2f15759d7e5e96a2268d58d145f8a12d4b16b84dac68e97ca44d92f2cf1303697a46d9cd647cad2eb931c4694221c4d52ebf52862a16852ce8d13641af54623d0b3156a18a855356337)
(br 95
(k 7 11 0x35d3726ec706ba0e8d519070da97214c75289490792a35521ae9bc6c2a5af253fc049692a4291a129839239bd349fa9a42a3552252899f498a5296a358eb10850f6559f45ca361e4b47d24a96a528d83aec3694235c7340d1a5d87d54828d3d38ca4624e737488a39af1b15256d0b51cdd0ac5)
(br 107
(k 6 9 0x8d1532f27e1533f8da462d4b6a9aa997c04478b397c2c1179bcf56a23d5626e8f4fc94a372f51b144d9462a48da6ea32369731e5e26f1b4a446b1cfe23494d3445e172d27e95824aa2b58bcf51eb1)
(k 7 11 0x46acc5caec3f92997a1e0a994ac438b14549a7010fa13f4d697254a51a4065abb47c1c8b86f152509fc41d768093785a3d2a8989bc2c5294d54c065e26e2365b2f1662352d839fc534fa41d2b4dd1a96a3d62c7))))
(br 150
(br 90
(k 6 9 0x13f51b4cbb24e23d1a2ee1e972524a60647e020ae97a6cab23e16d722644d7641d13589134be020d6459672f13758a3e16c712f80a1e25cc7898a326e8f31e16cf)
(br 66
(k 6 11 0x166b10b130e5212958b0cb32ed1f07236d71132272922685cdd62cf2262c61e4066e44d0b948b12ce36bf1135d8bf52889ca48997f0b4056611394a032708b9799e4dd1e5fc2d62c7)
(k 7 11 0x42c47aec47880a173f40d7e8d0995fb146288f46cc746acc80a165d85faec23cbf5dc2d2a17e6ba658aab0936388f19e6ba8c47a5cc74688ba06d762ac444d662ccbf8f90367883a06bf628898bf83ca445e0eab20e89b1d762ecd733c4bd66c72764a60e4dc59a0663d4481977292eafe1691)))
(br 90
(k 7 10 0x10142cc511abb11a4a4c5a6b4c2ee7225f29a891f87a5c314b140c3791f0b94847a4e8d89b9fac62227b3f54488a4a1633f8da3f5d80b5c858545630744c22cb3978b147c2e521768588d58a3e222235d80b1c87a1644c4dd470b948baca4a8a1725808970d2535632714647c2e22cf)
(k 7 11 0x6390b26d9eb9129839ae11337a970b63acc4a60e1ed9e44d8ebb05cb3e262ed1f838bb33e1e26ecf226c716655b5e169118a8390744e5218ebb88a0218f0b4044ad8e6bc46ba41c83a27294048890163d1431d77390c785a0208f58b5c1aeb18dafe235d3e8101a8aecd383a3c58b5c87a2240e5244d1f46e024c481a2685ca49ba165dc96a2bf21642d13948bf44e2244c89aed0b9cb1d1aa9))))
(br 136
(br 90
(br 103
(k 7 11 0x4565e58ca44fae43b9aeab0978f845d765e163234bdee8f11f3de9ac709591d060f2ab6b8b9658a1bdc58d34b0c751f27051d2e266b93f3dcaec7cd747c2c5358e658ab60c589eea6a3a6509363cad1eef)
(br 85
(k 7 10 0x23e7b13d3ca3c579ae85885cf457c763ea310727aef47a4c6381c63f3d44d3e45d1e27a8f77aec35d3623e4e23dde22e7781ccf6956b9767a2245791e6b9e46b9c42be3e1c4896bd74ef8e86b9ec83a2e938a92ed2777a3cfab1)
(br 99
(k 7 10 0x7b2568f88f77a4c3de7647cf797a1c23d52699de1ed135d854a1c7b2be699de9327dee27d634d1558491f23e7bcbc8fc5e8a12b1f23e7791727e26bb11f49a2e23c834fbdc4192623e2eb1a6a342c53e2549dcbd26296afa54b1101afcbcf71d)
(br 71
(k 7 13 0x3dc579aeb121e2c5ae50cd37b8d734e5e7b0699b51228d27166a9196ef0899db4dee5d8bb1eecb2bd621a7012c4bb098ae6a1a8e8a4c53da9bdd1a8709e984b309dd767ad37b8939ee5f266535ef3b5883be2f3d2763ed4391bdd769f11723a46c1ebe2baf793847e7697bdda624f013dc9da2e45deebb2bc7bb4dde93166699ae4f6530b)
(k 7 11 0x1f659aed3f0f09f5dbbc5d99659859cbd2e12e7b1629e91aa36b83dcbcb10f6499629b08744926d30f72b9270b57ca47796610ab34f81ed2e42bdc26cfab11473dcf6891a645dde93578a316251a7c589ee27e1614689699edaf1b12624c7b1663bd0f5da352e578b30f64f4f246aed3eb9)))))
(br 132
(br 94
(k 5 9 0xe655b5ccf1ae779eed32bc55aec5293ecb2161b5420fe859e52a2ecf72fd1aa3)
(br 70
(k 7 12 0xa354b5c54bbc5983c92ed35c98f1f18e35e5231ceb0b054bbc42acc4282b8e67b54afe522cd1e2cc47aa58e1a6975cbdc5192e4789723d861cc872527b23c61ace975f894a8c976b8971ae359de5f9067b14d514c254a3d8eb117e778bf0f6ef3984ba143bd2e7b5c89dc1c9da461eea6f715352dde95c5d1e27c4ad17ba9ee8f15f549ed8ebb)
(br 62
(k 7 11 0x4fbdccf2c417e679deb15d87128442ac50b07b49bbd5e214cb0655797e7b54ca41deaf4989f2fca3a2eaf35d631b085abd4a0c294bdc439073dcf6bb5495d1528325450deecb196579175dbbd628f162077aa5635734d1e2ec3bd0754ac4f6ab)
(br 54
(k 6 10 0x3bcf6af30c6195e47aa4b907f11ec754877a4d56951ee67a1647c699de931263be2e2be463d891d0cef61bdccfa6849a16af08f49bbc25c3fb4d72216af2ccd347bdc5191e77b3e7aa5)
(k 7 12 0xaf1deafb1cd32546193e4d8bb252b17785cbdda68523634caf478cb548bb28c51aa52a33cbf17e6bc6c7790f4b863136399ed7e26d9eb90c34bd464f8bb172cf4d8a5a1eaf2fcd7172cf85843e365c8c347abdde2bcb9699750b3d)))))
(br 138
(br 94
(k 6 8 0x1aed31ee3de4e4bcf769a5c449561ee995cabc3f99e2e53250a8c3891234ce64bca316665bdcbf8d9842ce4e6985fa8c39a7caf8d89f28d722555679)
(br 54
(k 7 11 0x3dd72a30c33fa1669acc30cfe1af2327b2f69a16af0c7698875793111f3d11f4d7baa48b9ae678af31c61a3c2bd52858c735da66b97854abc97b4d0e0ab4ed1e9320e45d5e6b9fccf518c747c59d53a18b98fd348d867a3d733d7ba9442d8623ecf55885b3c6791ef75d842cf661a94ab6388f11e61bdcd714d7bb1d5295)
(k 7 10 0x1368faec8ba8cab0d755996a9152a509f5f89733c4b8a37bafd72852360e2472bc9eb4d1e11e716392a1769f1aeb12367ba4e7f0c767a2e9b15e619eed321e8b9ee42cd38dcf50a5d1a657a364bd8e54854c1c4d845afcd754aac2adaf1b31d2b1d)))
(br 84
(br 174
(k 7 11 0x13b428eb1b06318f3b5885d98655bbc55a36bf156d70f6c74ac7423e8757855a5480a1dde2adae202952172f6390b4bc98d4c599871b1f630e3e57e5ec77b9b4938bb08b4f90e6bac51e0cb4f9aeb18d85da1c3d9235dafc939ae47cef3dac5561f69f42d2f48c91a7a98d4c18c7323c994f8c3216bf3dc6dee7d)
(k 7 12 0x1132268d4f4a58afb1e3a2ae7b1f2962ac7735e7b0b1de3bcaf948ef2bd564fd1363aec11a93296af9ec9f30c8f9af23a685723c3dc6e7af718e2ec8fc05de22e43abc4a91eef9e848d7e44d3f1f1631711f8091723f2358bbc27cab8f8ab8785897625cea7b11e870bb3daadde32e2f3d3e90f08ba3d762c596ef27e1133bd2e23c73439ed6223e8d9ee02bf083588bb2c51e2bf1f3db1d1b45))
(k 7 11 0xc71de7bca4518afabcd315e599ae63c2c5cb3e5e1c459c9c59c2cef0af2ce367d7bd742cc89abe3e23e89b1caf3bd7615c59a347b18e31cc29f30dee2e49f67d343ec837b869bdd6633cef3dd761ae3bdef1b2168f5788f92685abc57bbc8598623ea32cda6f72163db3d733d)))))
(br 101
(br 139
(br 132
(k 7 10 0xaf589767b99e851629e8b13e9c45d8534faaf588b9294589f44888151af59e9b0851627d5793e1627b9f51ea915227b535d89f12f2f6785495f5330dee09bcccfb4d17623d5223d6a21c9f24c218ba8f42cf562ef)
(k 7 13 0x7da8a3c94abd760fa9f25247abd627baa467a3a23cb133cf79880be8da2bdcaf9485da5caf1f623e62f711acfa8ad410aaf58822679255729f10aaf13e27d730f3bd762bc9891b599870f3bdee26cef16a58cc42796a48ca59f2d09e8a3a6bdd1e23d9e2545caf4854f8a8965312468f4d89f2bc36a3d5315))
(br 142
(k 7 10 0x40552788b11fd3749e2abf0fe588a8a7d770f016b2f3597ef180bbc2d6021de93093a8aa4b5948af2fc9f8ac1c47a7228e93ca45895f378a85864f0128e93ca487a27375a89121ebb17e40c339170f5ea8c40d2a43d2751ad42072f3eabde2cf)
(k 7 11 0xef3dc9ba5e7ba4e49d039692f0459c686f749d7b1528e4689117b152a681ad481aa72da1848abc93ad4fa2d4bb2bdf71312713615d52b1172bb5f878a7c9723c4793e8d83eabc9f78c042b89fa3ac427d7211a3ea7de2bb8785aa5a78c05de16793cb42c4b5989394b57226c5ea7c5ea8c3eabde30f2521648f0c6214af434d878cb42ca2c8f93c5429b679787d2f66e14a589f4bd9ac259f23)))
(br 131
(br 142
(br 138
(br 71
(k 6 9 0x505391634920c488da711569dc041e552698d71a72f146ab38ad49c851cbcbf9b849d4e02c510b45cfe45c8baacc35d8bb31c5d9e4b5086a912fa9b4d2695)
(k 7 13 0x26e94abcc72ac69ad469af41ad2e2a6b3ce55ec52cea9afc2fea61fdf69522e6b8bd5f92918b1717e5793e3faacba26f4124e9ba774925e6b97e579173fca69a1866309bd4d5f290af40af46b9535793eab9ca8c22ea36b90b5f89124c815786b97f1b4f96740d172ced70f258946af12a9f122bf559c45d966619562ecbd4f8bd5787f081aacfe5d27d7e99))
(br 150
(k 7 12 0x23c80976990ab5da54588b15198e3bd0113ec75da341c586599765791b518a315b51cbb28e7239a648955b14518ab8f899296af2fc28d2628d12ab8585fa272931c5fa2622477ca52aab5d894abcbf62a44478d363820ca393ac4bb4f8699dea898b4d18a4bda72918e629df3b4984f8d74798f3b858bb0bb4196649a3c5d98a85a8e2e2545dc4c40e4eb121642ece2be062ecc58ba8d56b5)
(br 156
(k 7 10 0x11328c12ad3af8d32be6ea912f69ad4639560e27910355a8c5aa55271f15e5598e2ad4623d139b855b5c55abcc7a5c2c126799d9139494b57d8e44c51af4a8a54a8ad556bb16642d2f57889a4c2aa64579ec558936ba8c77a3d5215e7b1de899469308951aad6ac5)
(k 7 9 0x18c4b946c315e34d1e57d4b639ec4a94658aac2ad7e2fcf635c55afd461265dc5d1e730a538a7c11eb32ec859265db1e7642c34d1e255136388f25d5e93948b321662a8c2551e932ee2e23c23d769544c579262258a27d76a322ea995393ac556b5))))
(br 133
(br 150
(br 85
(k 6 9 0xaf0993fafc27c675da542fc24a3d2aa3077b1d2a5f9466d127a08bb177414c8c723e3bd1ebb4a8af28d8a790ef27e262cc2e93ebb5f8bf27c8f2252a3bd4a910b14f915579674787723c639cddeb5)
(br 76
(k 5 7 0xbf18ab334c4542ba14f15fa8c8a9e20d655112d3126519fd0aaf0bf9486d5c8952fde2bb)
(k 7 12 0x398b510ab14985ca3d66c70936383f4793ebb13e27d7ea31622d41250ab1498428b147b1d8611eb15d850aed7e1fcbf25e8f59850ce4488f7499c47b97e97a3c3794a2b7132c4f7498ef50a155e2fc579dc37acc2ccaf2fd0234cd661cfd472908f59847b0c47acc8a8b92cde244cb1428b5a5a4d8e23c9f5d8a51066f27c172854488f5aa4d5e14b599868f26e206963145d78abd4717)))
(k 7 10 0x9488bcc41a692d451f295a8ef4a6724a442cd494db5e28d1666b9255793e3bd1328d56297254a46b9255793f395a828e2e2aea6af1565785751afc5c9569f8a85da7c28e524be2aaf07f5593e5791b4549f51afde2bd))
(br 150
(k 7 12 0x2c45da544f8506971547d4697962a509510a898f85c92951a156244c0e35130d1e8fa5463a52855dcd451859ae4a8b1c5a9472949823d2ec335c1e4e242b1d6213eb915f15f358e3514fbc447ce2c714b8fa5225d4ba8a3d768d04692af1227295dbbc5d8b1558979629728d862ecaf2ac99166578f123d4685448bb2cc8d91ea314151aad6ac5)
(k 7 13 0x25e8f0e636a8e9b29177252a211b51316622be8d04b976c5a68932cc6ba8c47aed1b5194ad49281ccb5a697a2cca346a4e52254ef11346ca42a34b46c95760c397a265451b51ca58af10b1a6823cc3097a3a7ebb2cca346db46191a18e8d5a889a357616a8d2a4ef58d36522ec469c411e599aeb1314bb46a166b091374bd464a88f254ba54cc34bd521872f25e94a6ea315e479758a28d7b15))))
(br 141
(br 133
(br 107
(k 6 10 0xb5136a196a0fab154aac2c5365f8a92fcb15594c5893e730ea27e7a97b4c0b37bcb52223b5d54a644d85fa6ca627ce60d6af27da61cc2a6924c9bd6685)
(k 7 11 0x23cabacc51c5c479662cc9ea5b478f855a5e8f9b84dcde2eaf10f59bdc4992f127374d8d35983aa5e14c9330d627bcdd1ec70f74985316a54a4c3dd268563bbc788a93c4ae3c4990ea57428ab264851325e98aa31234d8a9559865195e6e28e4e14cb325a59a158e1335d4a418a994a50b2d0852f69294c55eebf))
(br 139
(k 7 11 0xef146fb13e578af478b335c8f978fb0fed751c54779ae2133d12f4998685578112937d89323c9b9babcada6e55b5d46c51523ed6a12e5496b3d8484ac745796a5d8a84555f3714d4f62afb03fc748d54a124f5495362ad75186bcb49ec54599de28d4d6bc250ab11de0a949abcc37d89925a85048bee625253d8a84c84b986c542d6e5a5f13d8a92796ae566f7)
(k 7 12 0x4bbbcc7139152c362c3c5f98e6bc542a4f14dd275f897ad45465ea9638b54b45fbc5de16a8a8999689978a7ca9a6ea38b177aadaf0115e13e4b86b2c55f01778a92128aa1417a2bcde12c50ea3bc9f4291e3593762c057e14d84ac4318b14fc542d5364b9464fd5e77887d4cef5586b4fc05ae43ca19436b9f677abc404ef96952314a98aafc4c501085a4c557e293156ba7c7db0def23)))
(br 81
(br 151
(br 103
(br 120
(k 6 8 0x85a2e18aaf4d91f3713e4250bb3897818978bc7c3894a2958a21e84a2e8d11746b156ad723e8489f22e1e27e160b223c9c5ea5e06bf)
(k 7 12 0x5151517aa6862a0ebb09035d7c9789a3e6b84252f035f9159b86b97f1520635e969bc24cb291ae35d3609b84a356225280cb425d0346c244a50b155f893a2e9ba0c46b5d6a10b45e6e8313784afc54d6745e2a1a4611ae129b5ea042627929494a162a47c42cde1242d150a523647095f835e4e8aa3f0118b0942d6a8f))
(br 139
(k 6 9 0x5892d426161fe2a9f12d5ca3e7dbdc8f9f6c323e7b8a52f4fe2d53645489a3e9bcb489a3e9baf61647d133ec4251532cdc30e6e8f25a5ebc58aaf11511b09588b54b51526f0929a96bc58ad7)
(k 7 10 0xd758c3c5f9af1517e1adaf010d762896a24c54c862c241e36762abd0e3157b1f1ae809418a9371174d2f612f71626288f4a45a97af110178a2b375788a86b78c044a62ac55f896a2a2a293a7c9378c05af1d1ee49d375f92d0851b4ee7bae45fbc53212d81a4ebf3de5215d8f8831de6eaf26e8a85727de2bf3dd7b0b)))
(br 146
(br 139
(k 5 8 0x21e8a92d85acc78c7c3c63e26e2a85abc4891f8a91f23d6a78b3c8a8f115146ad59ed7)
(k 7 13 0x12744c3c57e6bc0c5dc3c23d012265faee1e2a42babc9f04c8d35595c9f26a8757a245faee3e47daf2313f40e3e27c35eda8a92a5297a9b17b3525a23cd75a90f788d71af3584a36464dc9b9ae35c8f93ad4938bf2a2d78791f12a5796ad781bc63acf1660abaec7c2650a5a97b37578ab2f496c7c559325ecdc2ad77275f84b57e47c9c2fea62fece4b5092d51e23cdd9f0b))
(br 133
(k 6 9 0x11f2cc4a4bd0aea24eeab8f8c32645a98aab2f66eaf23e44e4e104471168f9bb3c679662f42f646af0bd40b3e264a4bd33e6ef7)
(k 7 12 0x4248fc0c9bc4c9a9a65e87721d8a44cc52ec6997625c7762c7e1e22a879378fb15ae47cd71353155f1308f45acea98d32f53f1511f23d766b8a52f4c55786295e77618fb23cd74fc25ee1536bc3c54d371509b2366f0910255c4d9f23206aba6e1571f22a7f314254bd3b8f14baee1e47c1c55254cf281b1418b0f47d57156b82548931471558b52bde2d705abc5af031569bc4d9f1d))))
(br 146
(br 71
(br 70
(k 6 9 0x16196c8c2a2cf5ac7410f2316a4aea3175dc3c17ebb33e470917622ebb3c9014e5094288bd445997e6b98f0934d5235d290599af4196aa31714a39b3d6b0b)
(k 7 12 0xcf45c35c2c85afc5da2e0795da7cab85a548b88b9ae16a50af19eb505cb3e121aeb580a6cef34e4627a77aee2e4dcd714b094542ee126993735d1757a146b97619c7367ad4679562454a27c5d95f1717e5db3d0a1debb25e10c671cd2acf5acb6165d152405e213948c9334e1680aa417e5d99e558f602f14a8bb0d79d9562559f010f22eccf4ac2d6b1d))
(k 6 9 0x5ec546991a2ec8ac5c2bcbf5cc2e5a8505c956cf89a5a16642d7e5d09b6790b5faf62a912724051aa922a33c57a02ef35c8ac5e5a1521de9f2fccf5da563a2cccf19e19d1777aed1af1))
(br 120
(k 6 10 0x202cf34c25d9e618975fa9425d9e69ae442dde5faa445d03448898e9139490f40d9e8a92347448cee48d9e7d06b2aaf60214a186773ecb45f8d63baf616af)
(k 7 11 0x1721af0b5992942d5e2172942ce421729315015f8c523c3dd232959867a1729252a507bc2e5285578cf1de59bdc8f8af85a25294048582ec2e52915ccb45788eb150147885ce652a918625247bdd665045ecc5295f89ca052923c3de5353578bd136af6784e59e7baf442d5e61966699b57315)))))))))
(br 120
(br 98
(br 121
(br 95
(k 6 8 0x10a8fa74bd1565190b43d3a2f6133d20e4ed4a5d889d34854e91b41d1311224c7d472d10a28e7a20ea52ec8392f81a8e5a4bc84a0f2d27e318ef1f1860ee5d19ca397c0d3b25)
(k 7 10 0x47d468d10f5d9869d1665693a25ebb9d8ad8fc94569565989d2ad7647c9b88da5c5d472d08faee5e2acbb10eb39ebfc0ef378488092f92aa53617b0147d46cf05a95a9e92d97c242d65f014d869c952d26a96c0496c2452e4b035188ba26932be9fcb49692d80c7d56d7))
(br 131
(br 133
(k 6 9 0x23cbf242af16651a34276af42a742424bcd69328d5e5faf4146bd5f856d053557c54558b32ac55a2ea3478ab24c909dc3b9662949112655a262ea35787b11eab166b3a8d7f2d)
(br 127
(k 5 7 0x186535668510a569374852fa6abc54eaa2469abd1665589d5f8ad1a623c6b61a755f25)
(k 7 11 0x11eab038bed5e9334c38acc2755ec327647caf2153a2b6852bd7aa3057a154628cc347847d1ea3468af23e30d5ea31868f4e9031ae69a4c52abd1f56c9447a762b63e2942254661a7461a82ad578952bd7b15156578b312e56aac5d9566996677a08af2ee5e2b4bb11eb34686b89347c6947a34b694a3c91f48856cd28f2bd13410d621d5b2f518972bc568d68f15e5595a87044d6d1e2b68957a8d872d)))
(br 86
(k 7 12 0x61bbc0f74777896a2a92d043bcbc8aa4a7b8fabc4961223f0943c84a1e8fa8d0e2131f55b5c146d74698697a068a8d718651abd0392c5c4bd210933bd7a47d138bcb51557c2c18643bbc699872f8491f2f48fa5eaf8a88730c4bd1ed32124e9362964226ca59789e9ed2f43abe4aff)
(br 81
(k 7 13 0x24b1f12d8dc042f57e6bc3c6ba3f0323e44c26cf611f6743901212808a52745daec94ef1f5784250f2f43c424aba3abc42525319013ba071f6b82f6033712584a0281c7c2164a1a48d4b6024b446c961281b5d9f231030deb328e778f9274dc3ba069d8771ed7b2f5f893a6f2d2071f67c2c818bd4b44bc97c0d0b96ce63e2be262f51535df61226788d6bc0e4b17)
(k 7 10 0xaf52c8c15ed791c2413a87579af0f0c34ec5c1a42be522acaf9dc267a2ed1a2ecc30c661afc4bd0e3183bcbcf661abd3aff1ae4f49e91749aa59e33cc31ed7e3fcbf5983ea13351de44e2abd2027fd343be172d2468587b26c77a5dff3d5782ccef858ab2ccababdff3d12324d9e699861a71f25b0157cbc55c61c9dfe85afd1f1b)))))
(br 138
(br 86
(br 133
(k 4 6 0xb34293e6392f4855f07)
(br 127
(k 7 10 0x8fb1ca1abc8f18e25ec74d8cb27a97abd5231d07699ac25c9f13f1f6988313731a2e9b2429793d4bcd6d35781ae7a9098c4da1c12a6320e4e49da69f65a7425e9726da65956630cd342897a0ed35e827c5d9289f8fcf48fa0f21087238832e90769cbd5e22c752641f69ec7da683a4e9f21d967f)
(k 7 9 0x32c7f0959014fcbe3eaf08fcbcfec713e55926d708f12f9593f1f578af25f1f6384fb2c6591e4d88718c9f8fabc9593ed74ec8c4aca8c7e5e4961e7d8930b320d3eaf09f4286b57851c2526a912e499414bcfe57b4e0f17)))
(br 94
(k 7 10 0x4da7c7fb4c1ad36af13626e568fb3c67a1620d134fafc8986b26e3e27ccf42d7ea309b2cd3e22e6b226b322e9b578fb11f979469b6789f33c4d89b42bfd0b5fc6c48d3e13a9f5f94323f091364f851c75330109f9abed9e27443a6c4e841a764e275a69f7fb2c4f92f254af698cb20cb31674312f5792ed37f849acc3d90651966bf17e3586b1fd665553141a7e1707)
(br 78
(br 101
(k 7 9 0x2bc87a4ebf21e93a7c47d3e26c8f10e3193f1f57c8c21ca8cae5e26e3e13f234761e153371525fd1df6cf13626cd34389512acf0a961afc87458bb23c8fa7a90abc4c68654cc3939274cafc5da1cc620ea90a3d35722fd872734d3eff)
(br 131
(k 6 9 0x18613ea95fa143195369abc2bd861121ac834fabcfe2148f54861a142acc344abda71711711e99578418d647abc519864fafd0b0b)
(k 7 11 0x2bc6797e6ba2e8510f95a268f90123eff42d7e9912f45c9e9755e3fc9f42cc35f8a3a3e9b9ae8babd4623f2f44c57a3ebf4c8c312acf35c95a7a4dcd745d4689abc54c9f7fa16bf42c6c0638fabc4db3c4fb5e4615e8f35e2e11ec30c64d9312cea9d0d52bf17e47abc23cbf3188f69c7dff25)))
(br 90
(k 6 9 0x852bc6b86b23d9e23ecf136d797a271b13e225ae1073735c8ec7d9e112679c49b42d5ea31270720e578af05d4da1dfe25e4bd2e4a9467112649d1e475164baa59ecb)
(k 7 10 0x1af1317e6b95e2be3a54c5fd9e5b0119e45d0151c7c47cd79791f112af1017fa5a855fa271b08f2fd9e3fccf428ff578cf45e5b2525e1a69d9fd0a544d3166ff579265b4579661661755f51519fc49682618c31ae5ed31675f8af0febf598af09abf3582ed549547c2e5b07)))))
(br 94
(br 142
(k 7 10 0x4eafc13a9f5f91f0ee5fc055e44d1f3bcfb5d91f3bd0f13a57bec4b95f0167cbc8f913176fb05f9cc7d3e1369cc7d5e09f97c050b5f89b2fc4d9033889b9cc7d9ea303fc7cff202ef69852cbc52c2d0157ab4226bb4f8276029f09f5d93a957789d5f84fa742553ebb7f84bc049d26a81a02a32028192a0e30151ad59ecb)
(br 150
(br 103
(k 6 8 0x47cef23e77c0c47d4626451a1596295238d88fa8de7011365f8bf16577a3f2f4c9e64dc4d88ba6c6b4ac7d470b)
(k 7 11 0x11715a65c7cef1431372f8f97e77c0c10ad332de60bf1f4e97634c5dbbe530726a7791347c65cbca8a6a23e7f4b93abf79c04898a32ee0e0ab4ac1dde0359245f4287f22e6b1dd4b1f3bc1069f0fa5ca4d0a1f4831dc4a4929d9ad4b075794741c254a551a3628c51cdde62ccaf28e0e7f13e4c8a38d8838387779a757f0b))
(k 7 12 0x19f1b0f3659761365fc6c4da8cf30a394b2d9f0f17e7785fbcccb196ef09f65bed9f0915e678a313a51bcd7e2bcbf265df0b0cf11f35abe462bc4dd36cf06bb39f6bf47d4621e8fa8c1472f67c8d9647c8f9ac8fa8c9b842a5c9d8fafde70125228cd34e8a35d8bb47c9389d34e430123e13b1f80afde610159a7c4a5469787590abc4e92146c9d5189d4fafe1707)))
(br 90
(br 142
(k 7 11 0xaf33cd70bb1fecf3b92549a5431ccf8f8809ad5e3bcfb18e1ad9f0149cbc6389f2ac35abd3a216af49ab4177171175dc7d3e207011124ec7dae1131f2869a8ab6bc044e63f0b579370af4491f1f112848715792550e06d767a8c1033dc7d5e20293778af2ec957f8af1de24c8d87b2365e9780846a5e066b167478978781be568fa5e06951678791f818aba4e46ce68d80a8d9ecb)
(br 103
(k 6 9 0x1df0911b7f851b5c51b2e1e1af353be133d11e65a3e87903939de9d0d7798ff071439353bd2b97c251e4050343d9647c65c3c8f9af0923e6bc0d468d)
(k 7 9 0xc72bc21d96599468d11f8ba4c3bd96578f36b86b10e47bfc63bcd5a3fc77b2c5190347de6d746c04839fe7788f996ff3be7a22e9f1e6c73bc8f91e65bfd1abb20e23dfe7784a91f43bfc21dfeef6590f45c8f9fe8ba6cef57881a3e9b28d173cdae9d)))
(br 86
(br 142
(k 7 9 0x4ab4c69bbc5189549612d71139794a92abc206c312acb778ab24a9340dae1df2f32c6b89f65a547fa7634e2e35d57258fa7445d4a1a6c74aa26255df0b19611f236934ab4ccb778a324c9792f50dfe6b1518f8d651c9430946a55792105d4ccbc34e3e951fe9295f979ad8f01)
(k 7 10 0x41c6bbcc819a6ff1ae7790954897c1da6578af34e2e40d093cc69c5c27d96559a6ff4ec7c639de3bd1e358d314643abcc78f8d30fe4786b23e5ec77986386b59a14479662cd0e08e91d0cd335abc4396659d0710f4334cd6cb25e90c7dff01))
(br 81
(k 6 9 0x8f35e4aaf24d0b0448f64fcbd7e49d1b15f2f6bc0435e062ce81afc24e4e2be3681b5e02cf16745e1281a0259c9f40d7e35cb30e244abe7227c931aeab45c81a12cf15618c7f5fa764b1f)
(k 7 10 0x4049519e80afc94a3e67a0247ccf3fc57c04d6404cf4a82bc7b011861ddfe9d0e64893acf5fc9447ccf81a028982255f012066190347dfe9d206cf5f89326e77a025fa26af8d8bf17e3ed272911334d5e5f9271f1865f8919ad5f011035f86b57b3e5e99)))))))
(br 128
(br 138
(br 127
(br 101
(k 7 10 0x1b49ec64839ee264cf8e88b23e7aa9093ac49ebdd1e26d0eb513221d362153ebd19e1fc9b1437ba2d5e167a1abc9b4391910f430c635aa43c962d34fab42fd1e26cd3438589ee8f152bf21d162ce359eeaf1ee8f1539d88f93afca1a464ed2349ea6296828731843d0c3190683aa420e0e43c641fc79318a19f7470aa7f41c9c1e64e24f4743b4d3e9d)
(br 86
(k 7 11 0x4dea69b153a1a3e9703fc7d3ec3062c1d1f4b8851ee694784dc7d3ed306b839f617c531434f92e6b2429b8fb1c23c4fa0ece08b29bec8f11e7d98a83439ee13f3d3dc7bd24fb24a4fc7c6393f0725e4be866992f50e476735abc578574b8af3f83fc95274391b3580aa754ed2e6923e9393e855893747d3b41e42223274ddee28aa0a9a8727d2109f10e34a5e765ed4e5eb3)
(br 94
(k 6 10 0xaf2549f04bc1cd22fc998bf8da6c4bacea62fc10ea525eaa3169ab3978b31674334d3e851765f8f759a3a2bcb3978d32153e99)
(br 78
(k 7 10 0x5cd3492a3c3dd865f88717cb92fd8e2fcb917e1ec7f5c96d3e990d617f25478bf0d6b93ed32af0af09f2a6634786362afe4a31c35936af1534d8e6bf8d863aa64fd360e850835c9863dc7bd7441d9d5e55830d1d31afc61a3e4e41cfb0c33590abf09f83a867da0c5d95e8f54823d7f5307b99a5ec74d89726c43bec99c1c7ba3da711)
(k 7 11 0x2cc4b8c32cccf54a3b1f0da4746d6391b3dd1d0f747cf55311041d0e712647ba3cdaaf18e578a926d7e484f70c2a9cbd662bc236a9a9acebf043cbe223de36b39ea1441d255788dcf50a2cc8f0cf479f659cf45599f1d88ad41528f152b38f759c7c3dd1eaf09b6795e59a169a41c47abe3ac5)))))
(br 136
(br 78
(br 95
(k 6 9 0x4792765ac454a4f2312b91aa681cbc41ea61cc9188fa9953a298e4e1e4479cc4c9236591e8354a7c3f91f49d46ab13243895c3d1f318630fe3ca655254c8b47c31a3e4ec3)
(k 7 12 0x12f4b4bd2b0c6548a325da76715e25c224653f8b93ca7d9621df614569a7c49cfe69b0d1f0f21e8f935554bb30e5e2ac31cd4a934d5e30d1e1aca91722acd5534fc1c18743478ab08f61956b183891986951734998655a46b18f81ec9320ebe7f10647aa44ad1f3a91f43a6e5ec718e4b463cd60e49ca9cbd9648df621d2330cc71a634d1e1fca935a7e3ef7))
(br 94
(k 5 7 0x166f7136cf24ebf0f64fb5c6b97e254bf8eaac6b97e3dcd72bd26254bf2ab2f678f728cdab9)
(br 86
(k 7 11 0x2acd308f599569725e5c91b13eb98fabc619a64b4d35584f926af11ed35cc1c478fb0f31f5589749c4f91e4d92e939e57247d2f11f278db3c32cfb2ce3634d1e27d2734d72f70cf9695249d0747e9611e59c9d071a71f58822d6996d0d1f4965e25f4347deec7)
(br 90
(k 7 9 0xd34cc4799f271a6b91721751e14a712a59e23cb97b8b96bcf431cab57ce2214791a66d5ccb46b98e2bc4ab1d2631d3e20eaf35e7615e93b5c57c1c44858abcf635caf3cc7d561e49507947aa4418fb35d1622d1b479c59f1d)
(k 7 10 0xc72362cc8b17f2563cb4878bf23697acdee46cb96791b6bcf42bcc730c5c98e47b3cab3f8c733c6798f2d939b430c43d8753478f72fe3611f9a92d93a8d563dd1d639845791f35e36153a1c8dee15f0f3dc679ee6bc6e7a2bc8dcec6ba2e3aa9)))))
(br 145
(br 141
(k 6 9 0x31c32d274de7a97b3c31d5e6788524f3d4fa5ed712713ea5658cf14a9f4287b27d7abf0b7b3cafa18c55f84faf44f916af7d8af31ca697a42a7daef7)
(br 101
(k 5 8 0x52b3c57840e5e875f89acbd3e21c97c9ea69d15e5f89d2b4bd4f83ca5c4b91647c9d9eb9)
(br 146
(k 6 11 0x96a3d1f0b98fa6eaf12d47a3e10a5e884ab484af4d2a32be6ecf11f23d525789ba3d1f4e97a2755313a5ecdd8abf12a23e9b29a67a3e5e5fb1c5c89f4e85d2751ed7)
(k 7 12 0xf75ca6eaf041a5c8f26cb115e9f5c85798e6e26cbd11e4da16a6cf19e3dd1e33c4191ef75788f8fb1c07e42afcd718a4eabe9a29a8ecdd9e274b95e85490abf33caf13647b1c33e3ac517e4756d548bf62a744e8cf5caf53209b5ca6eaf01ad2eb94d842a3ea347b3c4d867d963e2a49b47b1d5b2f))))
(br 131
(k 7 11 0x28d3754cc712b578af23d664ae3623ea663a4c4ed5f8d89307f4eb2cbda9a7c23d5a15a4ab4c4a89d5f95e47b169a24e9d3149b98f2115262cbd32c30909625fa76be1e4c22064fd1d46242b391ba4d7e4e09d5faf42f91e93a991f146af18a5e8994eafe76ab)
(k 7 11 0x1534dcc32ad2723e47d8655b1c47d5626c7f25caf9b89b1fc836392747d1ecf05eafe4e6b8d74b4af9f72b2273726e959ae5fc9d9f1b17e9385aa3c2feaa7d88f93c6d9ecb04ca751b4b9679b862a76a311e4eb2c27d3a62a644eaf57e28dae5345493627c8fb0ebead0bf3f93627c5d54a658e22695c6c5195228c9362828d96715a91f56a3c2068356b1d9f2f)))))
(br 98
(br 146
(br 90
(k 6 10 0x277094749785dcbd0eff11e2b48f21d56ef11e40de64b556274ab25e8f9ec81a348fbcc55c7546d71561073747c0f70942b5d46cf21623c9d27667ab65e2750e216ad2743cc7546af)
(br 84
(k 7 11 0x29423ebb23dfe2ecc3778f323eab6b88548d5e11f7fa168f206f30ba855fa74778155091a50eb330dfe48c90bfc8757843a6c9328d9ead11e6b99e35c47b3d462bc28d2647d56d714647b3e964a4cf5144c99f51979451234c957511c41ccab5191e692c2a88770fe478f71fae9757f1d)
(br 78
(k 7 10 0xbb11f23d76ff0875687721d5625e8f5dbbc2472d2f452cf652caea8cef1f55b5c518f210a81cbc40e16a32387907947a5e8701e4c6184792b9de3e6ba8e46af18607751af616425450ee9915e8f7f83ba649b9ae0f2ab3ba8c5747f9acee57a3e464b42ecef1f40c1066184af5e6bf)
(k 6 9 0x3fc4c8ad559e691cb4146bfa2a428507323c5f91e795186ba8d2a23c818ab23cc2a352847d0367a8c1d4873cabd5a2bc1cc69a3d1a46c4197e735ea8c3fc47c8d5e26ecf51ab50b09))))
(br 142
(br 131
(br 90
(k 5 7 0x1ee7677089a06973dabc5187928d5e56a4c1de9658447ab65a254932bea2ab)
(k 7 11 0x1268f3fc8fa069daac3b89d9cd264acab4ed5e35caf156bf81a748d8b328cc3478bb17ea33987312f41558ab30c47a8c5197e734ecb4818779ccab4995e2bd523bc77176619565fc0c1ec992faf456abd3b210bb2bcd62ad2a2357e1242acf24a97f3b4794717b2f15e4797f3b5185fa8c9da3cba25aab1573b38855d455b09))
(k 7 11 0xef146779feaf04bc8c739689723d5228d6acf1034e894aa42af0361a757e2752913a936b8712129b9948495249a3d9e2cc5d9235fa744e8919ddfe24c4e9de42a2aa5321dec30bd7fabc424a92d51ecf56cbc5f8cf2fe8e2bcbf0bd3095e5a89354b3e6e0b54793751b3c4e952bf93859a565ebfc47a562d626cf17abf17a57bbd2e1465596b2d2f4319a618e4651abdaf1b))
(br 150
(br 121
(k 7 9 0x2d4c327ebb34c47877619662749f9668f5dbdc2148190a47ac5462273f55b5c206ad3c92946c3d97b37428b08d78195a42a8d6acf0774fce641d378185f26e8dced0a10aa3264ab5d88510a39a06bd4ad3abf)
(k 7 9 0x3690942a8c42ad45a90b1b11e11ef75799e1ae7b30c84a3c4e91f539787ba3cbf14ad714aef8dc8c1dd3767867a3c4c99e5ecdc42547299789bb3cbf11e2d47345b5c5fbbe362ecd7146bf0a324d0aaf24e16aaba58c334ca32f8a32d4739da3e0f0b))
(k 7 10 0x2bc90b3cf70af9089babe13230852d51a28aaf15ecf5697a2f45ea425b4bd84c8d3b2f15a5e8d723cbf4e89d57c1c6b9455f85d9871f7b91f2162fc4793af78fd74226ad4bd9f455485d966f735c44d26cf5a867ab47b9ae5f8ad67a149baf612f3))))
(br 94
(br 90
(br 146
(k 6 11 0x32c518d7070cf146af35e4635de7590a324f6130832e4e85b3c35b5c65bbed219ea3a8a944a89bb3d471d1074f9de0d68528d5e20c6b67867bcc4da15af09)
(k 7 11 0x48d0b3cc2acfb1119679d449492942c248f9662155e67852a16363bc9f2be0e23611a7d28ca594b3d963dc59cbcb0c7c8d93a55b5c8db3de61121ccab38a9433caf24e9f24e77a5e3613f0743cef559f6232d19e255ae1a6389ac4ba560e11b77a5c4bb3d9627caf13738b3d471d))
(br 132
(br 146
(k 6 10 0x56abc46aec52a8c838a35781de171f5f89f2fcef658f36ba744390751885afcef3fcd63fcef2ec77abe860a357c2c51b4e3e0d343bfd663cdae85)
(k 7 11 0x85a8cad3cca19de40cf32b616a509b34d4391894cbe1679a145689ea5d9632d7e0c2ad26d0b5185fa8cad4ac74275075185d966f713ad733c4bd3abf7988120e979de9d658a325c67ae441cb32accf4b95e2bccf519855a216af137579534dd472f32d070cf276bf5c8d733c6b966bf9bbcd0b35))
(br 78
(br 150
(br 107
(k 5 7 0x4fc2c1065597a4a990d65f92a0f642a7e1707097a6d4af3)
(br 143
(k 4 7 0x7b15e5fc2c546aa92a945da0e659465f92b1d)
(k 7 11 0x4abbc77b2c578ab23acb779dc4f89577841936a357897906ef65885a5f0712aef0a332e4e32c4fa8e5e83a16bfaa91c28ccb8788707720d3ea383897897a959687778a57b877a16a519628e5f3523627c81a4f5313f2f88a3a20c4fa1617555f9643ceb642ece4d4d37b89f0bb4fc74f334c5fc2e0e10b4bd0a1eeaf2ecf71112e7bc6c8ea170713e40e5e27e468eb2dde6b)))
(k 7 10 0xd7246bf28c93a1ecb11f5fbcc4bdae5f897afd4614b2717eff65c74658cb7f95e32c6b0c25ca3b1f5f82e5035fbcdaf251fe2657e14aff6584a86b2fd560e14a996b8d7246bf09f5fa8c35c992f8429775585c1c48d3ecb1ee47d7e4bc5fc2daef39a841d5e47d7f0b23eff17214a9b79b5e4b21))
(br 144
(k 6 10 0x51d54798bf20ea38e8a393867a8e16a52868d9e625e9ba3ea1b3e5235d074a61642c57bfe4a19e7ba0f290f35f8551259e57ae66a85)
(k 7 10 0x10b0a385cdc222af3e8bf33c5797e1968b6795d4b29059bcd0b348b32267ba7c89a5e125eeaf3e8cf4bd0b13e6797e7352c6c6b97e3dcef35c97abd262bcd709b4d44bbbcd6bf91841d46af08f8d6a32bafe1617e7ba2691c6c3bd0394a6b2f25f1121626e5e7babd9eb9)))))
(br 90
(br 142
(br 103
(k 7 13 0x49c7c46d2f1328e63bec4fd56d703cc9d2623e6b2564a08b588f21e65a1e53f4b4ef4303eac6bb2312a3ca4e228f1378986b8f89347831a2503112af6ba8c184399c52e0f28f5587d15663a0c2a4418e7273ca3c954f835a5ca3468a949d26ad0a32be8e25e6b11eb123e81a8eae23c0e6a947ac415ce2399064792322c8323ccaa39388d91f2f44c378479c54a23c7346a8d2ecb)
(br 85
(k 7 9 0x47cef11f478d751c94498a357c6c2c6ba4b8254f71f638a324e9f92796ac5ae2364b87993ac5de59c44976950f6b17fc44126a934e961ec5d95e713bc24c8fa5b4e5a23ed30e2892ecaf08f4a88f51a4ea307)
(k 7 11 0x579ae34d8e7b22257996ff1ae8f95a578c735cb334e229f18e31d0769907444cb2b5de930af56847bbc58b1cd73fe226598c57897146d723e81b1c1c5253594b1370351abc4b88f6395e9397847b1cd72be162bc4ad62cb7fca4978bb478bb4f8b104b60e9347aec97962cb778359467725e58a5c58a06a5c1d5e1ec2c55e444632baa59524334d3e8f11f2f95e23d1b24e9d4fa8daf3b)))
(br 150
(br 121
(k 7 13 0x65c0c97acc599a68f1765982763ecb2cd2e50459aec1f63ecb07d42b4d1ef708fa5e9b28c979489b25e3640d3a47d3f5584589b9f96c8547b5c17e7e3dc85a4eb14789aa5c47aec85c0c5051f2797b1c31c518494bc7cd6226c70859f50b3741897658b11ec42a34234e6976b892a350b15a1f52e7b0f6215622149746cad1ecf)
(br 136
(br 103
(k 5 8 0xef162cb162859de8f1ae08f41a7c97a4ddf5718e2c51f2b256898b9092309f63235e167b)
(br 85
(k 5 7 0x31c2ed1e59c3c388af859a7070f649d62d714134d1eef)
(br 67
(k 6 11 0x10f4bc879de731ee838ef578f725eaf3bd961f5a69d09dd0d1934dee83869d74bb878d393897b2c4fb4dde8f0a19df2fa28891c54ac7)
(k 7 10 0xf71a707478b141cf75788f129a1cbd8e3dc97ca47ba5f5f17247cedae7b20e32d074788f638f71a70757831e5f5f12e578d347cedde9315348dde878b335dee24c9e9ae730e659cac7b34c878d3778831acb37b87bc8d1349dae63af8839de9d20ebb34c83acc34cb11ad1e5cb5e769f))))
(k 7 11 0x8d1ae3dc6c3e90a46b2c5c98e0ef5367863a1c4795acf978c733c5799e63c7c52bbc9ea765599ed79282c4878fa5eaf3bc4b91e2948d5ca52cf6587ba3c93b2c4ba4e27ccf42b5c979eeef8dc8c2ee0e4dca5c1d5e2bc9f1a68f6b90346d079491b08f4a8af51c946b93e1a7272ed1e7795f075582564a8f11ea31461ac834f88328c7347ab59f0b)))
(br 86
(k 6 10 0xef27cc710eaf12a51b3c32d9e6b1de2ae0e63842647574ed1167843bfd0b57a3ca893b5054b4be8a84833cc72be175dacc7c56463c261631de628a84a1dfeb3)
(br 70
(k 7 10 0x4451f34cb30b94257625eb34fc1c4bc8fa1d661e68f23e59a1d7624f2f12f2ed1fa2a1d96ff084a3e767f847c8cff699233fc7fa1d96ef23e88a0642d664ed3e40d115191147d0379b5c47d1b0d73590f0947969544a9658aba3d1f206d711e41b2d46cf)
(k 7 12 0x32cab7799e2acff57d0c212877f8ff57acc4a90ad7047966bb14a2ed1ecb7f8bb0a547b2dde3bc88a3c2a51ecb679092bb3b445ae5d23e42cd3839ae31c26e06d77987f92735c88a1d3ed314b88b1c4d9debb25e4bc359df0ba5abd1e47c4ed3e69c1c8f91f9194b9787785a06af07b27d5e1dc9f8f8f381b5d461274250eff093a1e5eef07b919fe97abd969d)))))
(br 86
(br 146
(br 89
(k 6 10 0xd33fd2d20e57887639fe8520e57887638c72bc7310e857fc24136752648f1212a8579d49d95e8f9568a15612877f897a1d8ea9)
(br 143
(k 7 12 0x34caf0d32ad3e67a06a324211e4fb4caf31e9693843abc4db1e06791232473767885a5eacc2521579236387f93f0969a1421d8652cd32ad8e23a85a5e7fabc55b1ef63bc9794643abc5587b4793643b1e460ff31abc819de876594b34c5198e28d9669a14a59a7274fa744aa9623cc733ea22bcc7296879a69f32e8a0c34e9fe9f13e4d8d6af23cc71237fa1c4990e51b3e12a9)
(k 7 11 0x21d96ff08749ca961bbc4e9364f946212ff43abc3bc9f3fd2a40cf397b1c518a318e9ba6d52cf041a4743579091a767658246afa1a143bacea9678f31e66787fdcc67d2d3743638212a9579a6ff13ec7839ac42d2331c35b4ccf428931de83b4c8892f96b1c7fa5ea58ff42d0a91abd3a1fe85a46af33c6992352d5f3b4b4918ff41da667a16123bd0714588b1c264f243abc4dc8ec8e7e8d93b84b3d528f)))
(br 103
(k 7 14 0x819675452ec7050d13a88418d63bd0ecec723d2e49cef39d1450c8f47d2e1ec6949c3dc0c7363a544dc95a5caf206c7a1937206c77dc848191f5198e32d351de47caa28cc2a54bc240f6c72a9131134f91e49937519944f9362568fa5e899ad2e1ec8d519568a11f2a9ec1de867da3e9b23ea3146398ee8f11e398fb8da4d2aa9)
(k 7 11 0x2364ea4c8faac5488fa553a9f25a30cab4ee128f15225d6647c9569996ff1034a9526584bac47da3e9569bbc30c938186b5489d27cc32a9de154549214b9adfe1e447aa43c8794c8ef41e769d9a84b8a330c254aaf13e5881ed366b909355153a29435c8440d8647d3eb131861a3c54a7c36a949093a95a684b895819e4a90f244e8a9d4c8b111f9a8fb40c2f9371f4aa7556c7)))
(br 84
(br 101
(k 6 10 0x2c44e8772753213a978f820d3e9d93afc93893b0e520b29d46d32ef2128d830cd6af2fd3b0717e578929acc648652077a2877909ad32ff0af08f5fd5cee1cc8da3d2e23e4ecf)
(k 7 10 0x24cab13e49957090b1578975f98e0ab4ab1caf22257afe0e7b0cf9d8cf4ee222fe4a26f3b17f070d61accf5fc961219e951ac31a765599ebfa8a3c5591b4ed29252559fd7e24cab6b83fafcd728a848d748c49cde368f67a8c31c772e8a3398d72fcaf1132d95e3bb3e4619e73a289d22d074ec63a0f030e69306b91abe4299))
(br 78
(k 7 11 0x22244abc89aac31e22b10839ad86425624952d4242cd457e8f11e11e6120f0357873111495561de772708d2c92544c0d7e127291264fcecab6ba8c7f8319f53e27c9761863162ef5787f9dc289674ecb2830ff39a0693a257ecb1464ed7e0d6c315f132066ba8c418c63fafea23bc77b0c81abc40d12bf17e2bc9777b2e4299)
(k 7 10 0x2bc4bb2c5797e6b8bf28e93b2cd767a8c5f99e778bf4b89757a646392e23c818c2af0c24ed1e162c32fcab38a5e0e1840dacf5fa5d9640c36afc618aa30c8f3089311e6155c1c8183991f574bb3d4709))))))))
(br 98
(br 121
(br 146
(k 7 13 0x13b654b53b1769d8b343bfca3a6e4dee69d8a313b399463fd76a10a39b9ff034688f2aca3cde5a2149f861a5e871fe56a126e979fe7707f9b86b83c0d3a46cff28e839232b6739ba8c428e64b4732b92f1cc579ba0e1cc853ba757abf04da74ff43843a7626136870bd4d8bd41a8e6e0e6a526ea313641903398ee9d2a57ecf11e5587b24d3a4bc97cdcab968bf46c5fa749faad7a28c9b88d4eafe06d7)
(k 7 10 0x2cc8d946d7256cf14643d3abf0ad6b93744d9e9319e10a8d2757f3b1136797ebd1372cdfe26c831dd9e4ec7b9fe9ba157e3dc9bb3cbf9585ce369511b429735097b376b84eb3c55b5c2750abf89cf430cd3ad85da7410b37599768f7b9611467113a94a6e855f847cac95cdc7ba6f1367917227290b1518a34585ece5421cc8ba3d5b3711e5f9139faadaf2d))
(br 131
(br 142
(br 85
(k 6 9 0x2fc14658abce277a4c3b9de15aa32c4e2971393bc579c5621c5465fa3c50c3bc3c6f6b83caf447ce2774b881a8d7e1e51e95)
(k 7 12 0x4ec2bd3abd1035d95e2bda62fc5524a6b25d47290714b97611f38a5d661fcaf15e6f51857a8cb347c5c9b97e5d83db4ca598d5e1c48f59bfc09f9cd4281a8d7e5783bcdc284f6378a1398ee950774ace49c8e6714b89c8e2630ca38ca43bc5d1ec326e25ea9ce451924733889d6b859cdc3cc9428c79329c55e0e32926ec312f9cb4caf778c313797ca45a8799cc5c57ced1e93))
(k 7 10 0xc32cc4697b2912e57c6c25d5aab1869d1762b5464dd663bd3761a3c21c7125f37568ad47c542ccc335caf518a330d3a28cb130d5626ea326eb31299cb0d1f2d10a5697a13a5ec842f5a72f0bb4ed1a5eafe4aff))
(br 86
(br 127
(k 6 9 0x3bea622eab2bcb39d85eb4c15c4f43accc397cf44853d778af2f4aba189797c744799e4ed212765ecbd5e25eaf2a62d4a997acd0f25)
(br 103
(k 7 10 0xa38ecdc147174766e77a3c898b144d2e35c41c4d46ab11e21c206d739a35461036ba3ea38e84ea6cab23c9ba8e17251464988324c45e6e8fa8d1e23a7b24d3b2f1ae928ef8b8ef4dd1724725ac889a8c9311351af47d8a36ba26af9a8d71364b9272b15e49bec49bbe3b1b)
(k 7 11 0x16613a8761bdc8b88f25c23f394bc5d561571d11e2ac8f9cc5d86ef0ef498ef618438874e92547c7c9a8874e91ef79189b9ef3b0ef8daf6160a39b843b0dde8f23e898419668711ec316a19672939bcbc77c6e2eaf12613aaf23c92aa647e6e879188f11eaf2f61628c77a3c47d46275272f46e2e43c8f24b1f0a39cc5c879de47c2c27a8b25e1e478978f89777c7556d7)))
(br 81
(br 146
(k 7 10 0x17a912748598485a1442a365591e48c31a3c85a46774ec7c8591f4bc2ae3f23ab89d246ab21e8ea471b24729a387317a2f45ec0cbb0b17a2acaf239bafca392f237475f8851c49b2ce8f8f84291d34a3c47e3a1ec738587391a6c839bb3c4688faac8fa06cf8e84eca44ea5a8fa1c47e3a23e774eaac13c42a06bf46b3e46d7)
(br 141
(k 5 9 0x89a3e42d1d9babc47d13a392e17b0b4766ebf23e1c48ea3c8ea6e6e89b3d171356793d8ba3ad7)
(br 151
(k 7 11 0x42d7b351ae67c74244855791754d3747d9e2a4912157e4b5ae1ae1c63e5766f1d32ca46792627aaea5a8ecde3233c9499f5d16196a3b178fa3c17b159b91d47cbb40ec21f68f8a39de6e89abc89b3cbf35d0a9d)
(k 6 11 0x12345c8991d9b92d11e55c2c1e4919bc763e11e599368ccdca9c4e2eaf11e85a2ef711e45d0623e3e4dcab89b3c38a261572d9182bcf49eac427a6d9491e8d8b89345ccf0af284952eaae3ad7))))
(br 141
(k 7 12 0x59a5c24d3a3bc779364bbfe7a2173744cef5e84f526ef8babc4b9252468592397cdca3c4d36cf0cf2f457a3a6e4bafc2f6161cd236789b8bb5c4a90f2fcff33e4a7787f99f2b25297abb1f19eef4b93b48c589df0b4bc9d92347556bf093978855897ecf9b885a46af2465a97e58942ab12350b3dae1424993757cac27aaf49bbe2e8f)
(k 7 13 0x97cdc8718685843d9e471f1569d8ab12f4ea1c184c315c634ecde461062ad8659cde16bf186558af2ae16ef0d6438b38a92766f235fb3c2ecaf4ea3a26e9dd748ea77675f8a147caeabc4eabb3b978ab2bab39dc9d8b3a9a1c948d330c735092954eae5763e18cd31ccb39dcde7aff0bf2bc5fb3c5496aab8584e952bf2ac55abe46d7))))))
(br 94
(br 146
(br 103
(k 7 13 0x2441dd4298a74a390f10f23b39233ce6e751e621e467f8b910e3ba7529978751449b9666235a1420c9bafd462fccb14665cdcfe51d1f1fe274275967791d9c25e9d659e648d47374dd442149d8997e28e6e19621ca34d97e9d1233597eb917e51cdecf3517e28eae2fc1a4734d906a39bc2c27ca16597627d6a10e7b14b4dd0e2857ecb4ebbc27c9b4282165d4ea6de626d5ad7)
(br 93
(k 5 8 0xb3519dccb11f4eabcff41c5793e3d9963fe0eef)
(br 133
(k 7 12 0xa387accef035947474d84ea8cff3b9662b5de09d20675215366715a4295d519de3e52d2f09b8f966a39babc2e4aba3a6e27c9bbcca387715e6ea34eafc5a89b2bc9f2750a2ac9327c49abd5a13b2f0ab4eafde6d7)
(k 7 11 0x2fc4fc1cd715e41c9ea5f3769bfc06b69c7d5e3cdae4a5de9311f4f88727dde20e8f9fc50c6b7f897a46858f92351a6c8f8ff42bbd5e4bc9f3fd2323a4fa46a325e23a9b7f93ecb0ae46bcd7e08d5fbcdae9d))))
(br 138
(br 101
(k 5 9 0xcf12f839ee4dd9e7f9fc4ad314dd1f67a2e7fa6c9793e1732f7b9fed3)
(br 86
(k 6 9 0x3dc3f8f242a7cff13e8ea4697b5c8f89b9ba2651b3c20c839aeb91ae41cdcfe2267525e51a26854da16af25e41dfe4f827e3e839fc2e4d693578859fc9f1272f6b87f1fe9727deed3)
(k 7 10 0xb91664dcf51309f4da16bf17e9505fa74ff9e8678635f9af3d5c8bf35d2a3dcbf12ad709b34d731f3dc442ed2a20c5fa544aa166a24ca1255a7071354dc59d372f679ee7d89baccbf17e91a2e67a6c8b897ae5eed38f84a90abf04093b352692a7f0ada84953fb4e0ea3)))
(br 154
(br 103
(k 7 13 0xcb1298891765a36ef222568f3214ad6b99610b1b22ecb77cc44e91b4284bd2eb9798b90979ad7297568872fc3ebdd972b15f97a3635c4d83ad7d674b93b113d8970b3cbd2e9b7986326c54572975688b8b9276ce9b65887cc44ed9d471309d2d5965183ecd79ec6ccb22644d061465720e5e85bcd0a0c6b915c3c9cc8989b97abc98a8d5b37)
(br 93
(k 6 8 0x1471332c7d83bbce2665c3c7d8a33ce2665bdc4395e558af94c1c24e523dc9f4e84e92b47286f73d9292ae0e22e9d27d96ef)
(k 7 12 0x15f0735c2bd0a65bbc44cef8894644cfb13f073bd0a13e919e6855f8f36b89f2fcef65a742b55e5f8ad0932765e8793e5fa147995b136b84f9135797e852b5df0b10735c28d3abf4a8af15e8515e5fa8c568af1e6bf51a045fa762634cbf2bc6993e4e9432755e7b13b072b5de1ae5f966f316657ab66e12f9b93af345d96f7)))
(br 142
(k 7 10 0x1ae9527a2553aef1a64e850e52ef5dc1c858529de9767ab44a44b8cf9ccdc2757e958f869a4d1f2ee0ea30978f84ba94b5255de41c4bc7c9b13e4ba7a25d2a5fbbd3a27cff13a5a87f25c9f4abbd7623e9b09d5fbbd9ecb)
(br 133
(k 5 8 0x13a3dcd73dc4c5289d42bbc4a8af2fccf89a8c4a9133bd4aad0bf33e26f3)
(k 7 11 0x13f1347c4a56b071e6cf13ed71e63cd9e4eafc3cd6610abf4e889bdc9f5d8f71eef33fd0c6b888abcbf25ed74e844d467989f65c3d7608589cbd1126ef322622279cac2765f1342db59e9b09532e3e255131e697b2c9791f49ae5eed309d2ec34dee1cd9ead1260e64db3c7ba1c4c67a94a4ea60d641a753ecb8b8214cf5c9573d19e25f437b8cf2bccb14a7b9ea742965e294953d8579f54342ca622ef))))))
(br 138
(br 86
(br 103
(k 7 14 0x284b3a624990b9695e50a6c508ff42d2f92a3c92a22286ae1aca1979370b9aba371711191cbd3627a26d63172472f3dd1f2b172548b9358c723a97cdcb9495371f0c77f867106c7a3a6e445eefb24a23c9724d7242d1d1674d517519272f9bb5c54d469288325a50a3e9b9795385c4c3fc2275391a5e8ecdc3ca3f174d89b9fca326c9f26e93226975489ba1c54d0eff8c8fb1f7672627dcde6acb)
(br 127
(k 7 12 0x1311661863e7dce4214af9ca77074949ba96918494ff37a9869a7e76cb2624f6664bc549a731838a5d0d5f065a5e9b3f92e47b4e3e5564b1111f3fa2e4f5571d27a978af30c4fb2d5254d1d4bd3659d372ce97c1cb3a5e9ec7c4be6e4bda7253f8d315e2ce3e65c65ef4d)
(br 139
(k 7 11 0x11146c8f27d2f0c72cd1b32d3e32cd7578a91733527b1b4451e2ccc31ae930fe35d26d397cac2bd2628c9f2bcc627c9ba4d522bda626f4d1475509f57a773512f25e51accaf9d859cde075115649b4cff07162978cb23c97cdc7bb1d5221c8f1628ea5e9b0e24a97230d2f9b9fea225c4a9969f0d75c9969312a9b89b5c9fda71f)
(br 133
(k 4 5 0x226f70fe4793557956d7)
(k 7 11 0xb96984fae6be2c52f63c7c2369f2ae8e57e5ed70ab3f8a9a4c3ed5fa9a7ece2e5532ac9fa583adb65f0713b4be0e50cd317263d7e3ef72ce6193e4391f44c0ae8f9d5372f12f47a3eb16383a90f2f27c28cab31e3e4793eb16b8d708747b1ca98c72a4f6af1f68fb0c44c88bed06479ae9f7bc8c659679b8fb12b1f6386198c12ac72b63fd4d3e32caf49cec54d3e47aae0e4dc4989f9198c8faadaf1d)))))
(br 78
(br 101
(k 7 12 0x30c43cbc4ec7f8e831abc9727c8791c7c2fd862a47f9794d4453f0723e22e5ef725689a628c9134b9198f91315d5356323045d36472f29b1d9b9134ad117bb3c54e0e4954d9b8a697258cde8613f0715e478af30cff37548874dd364ecb890e9da1497c9445aa68193f4d8cbfc4f91e25c9f23d522c4af47d3717)
(br 136
(k 7 10 0x23c9f20687979febf067a6c43afc8f978af0cf30e9633cc39ea3e2f2b10651cc759dfe7bbec4f98e958bf1ec8f548bf4ac5799f670953db1d174dc7c5f95623cbf1722e55e5f9fe6a3ed4b20cbf23d4d12a4191e5fd555307)
(k 7 12 0x9babc8ba2647d3633cf735caf8cd346791f44c9b5797e6ba1423d5e33cbf11757b5c45e7a8fa685ca26cf2168bb5c958954fafc5c9179ba26af42c6c107515785c83dabc93478af2ad17519fc47aa49b8c320e5f19a689f2a494aaa4669aff42c1c17e27dae19e9b57a8c1063ab3e5e8f918bf083b397f071860c342942635f85f98d5e8f7f857a3c28e6ecf25ec70a323e6ebf0cf47b5e1725)))
(br 90
(br 142
(k 6 8 0x3ed1f0ab4ab5c2cf1f88a3c1c4958fa8c27caf418af4788f1c57623c47b4d270715e11747ac5fe12f47aa59ecb)
(br 150
(k 6 8 0x92b5d1f1ae7b89f2ac97b4e0f1120e32d2f4d88fa8c49c1ccb69c5c23d8e23daf0b042e6ea3419196589bc2d1ecf)
(k 7 11 0x23ccb4643dc47b1c5793e47b5e4623d1f8bac423d523fcc74daec4951e26ecb8cb3c1ecd62bd624999e31c51b5c49a3ccf548c72bc931ee97a3da631cd741cf7196cf1eeff2a72f8c9b445d5e45dae678d7092962afa9bfc57927174788fc5d462bc54b3c8fa76978cfa9a2eff6585795f47c5c2c6ce8bbfcf71964190b47b3c33c755c91747b5e233d)))
(br 158
(k 6 9 0x11723e7fa6e8b8ff92a3c8f8f726ecf8589ccdcab2e62ea3047c5e564ac256aaa90c6499475f0975c91ed38f91f3fcf77dc444763e7b89bc759e2bccf1528f47e2e15269d9c7b99f5345dfecb)
(br 142
(k 6 8 0x88b1c65c5c23d96cf1fe9bbec4a895478ab2733751867a3d971f12e1fe6d418a9478aaaa4638a32551ed349859956a32fc4a97e106ab518c72ac47abcbf2ed54ff07)
(k 7 12 0x12342d7e97c6c47d2f1ee67cddfecb2568fc447fa2e59d178f8a934c578af6997e7f838c70cb23e6ecf3dcff8c832e6e11f2f8cb3e4a3dc7bcdc34c619fd2b1f08722ea32fcfe7bc1d131fe34e3e50c9bb4e0f5518e5f9ee26ecb679372a72f196cf7fc64db4d0d3838bf33e6e146839fc1fdee42d7e67a15720f7076388bc7d2a33e3245d1f1a68bc1eaa42c85b3e4b2d))))))
(br 90
(br 142
(br 88
(k 7 10 0x3ed1f1062ad2ad7097578d719f2b47c5590b418ab33cc631d26ef88a3c9b9f615e718f8579c4836ba8c27cab24d2a27caf388ff2ac57d4457ca5062bc4695277a4d1f071fe12699bbe2e26c479174dce5035788b0e2152ef3ea3d9ecb)
(k 7 10 0x3bc4a8af31e4a494ad778ef45c9765c7c638a934ca383ca447e5e819036b856c0d5e35d4623c81abc9765a7423ec74451e27c932a24ed2c20cf64f9272f8387725d1722e4bc7c4fc1d46126ef1de9765aec4191124c3be22792464450649cbd1e10649cbc9d11e4b8e63bc4bcec4eabd0649cf55a1528f24a46c4787d49c5e7a6b65847c7c1518ba3e328fb2c41b5d46cf))
(br 146
(br 103
(k 7 12 0x8b0cb919e68f262479ae8315277891a3d1a96951568ef47cd79e9ac95a3e1525b215372471f47919659ae52cff77a1c5698e3be3e0eeb931c2ecee41a76ce2adaf131674dd0608d4f50b42cdd1e47d2f15234cdd964d48f90a81a3447aa5aea3)
(k 7 11 0x35cc72bc10a9b6b84da14779ae8f57cf426dae6395e214af47ab463a3e08f46b1c1d58e55bbe1693085abc8f95ed7a58ef146d711f3db1c919fe97a528f8ad28e16af81a7488832ece877f9de3bc21ea5a35e67f94b43e5e8f13a7fa7e0e41c9192397a3c5992f47bcd8ebb))
(br 103
(k 6 9 0x1234bcf3222798659f46b11a42b5e273515a2c59611e6bcdde7191314ddae8f9392b7113ce270b21620e5e27c9724c8523e224449ba328fcbd96ef)
(br 93
(k 6 11 0x8fcbd112227991f6591ef731c276ce1434652e63cbc56cb9468b138a3c8c8e29f9dc1c54d9627c5593f3b88bbc3ba5e23cef888976588f7995b3ce0f0f)
(k 7 11 0x15e65a3cc74a42e485ca55e32cd347a148b9e6445175c91f94a5c44cef8888f79a3e45c579de63ce42addf1118ef3858c7216af1a70711a85c7e529308ba5ead113579df111aef312f8b9361271777b2d2e1e6d71e656b1c88a5e85abe069d13e23c23cab389a707578f31e627c9738c1c47e728f6392f25255c1c4788f6391355c444d88547bcdae23c13a6b26c8f8babd96b1)))))
(br 86
(br 146
(br 103
(k 7 11 0x40c7310697a26610a141881226754d9261ad3542d0aaf1ae4d50b9e90323e196579b9036b986a2a30933a94689828e6e6bc6c40dae659cc4db1c8fa3ea21334dbfc6b9cc4dd0a8f9eaa432d3e5590b41879a067b25677a0683978c71dcd7898cb3fc799527b2469a9de48d5281cbc20ccb91a7d0e1ec659cc23cd79aa168540d469d)
(k 7 11 0x549571d15679923246a915e97c0d8e157233cdae7789b50c2be6eef7f8af31c54a7c57bbc3bd8652d3e9d9571d0af10a3b8f69f15e8754c8c32e6e91bfe3e9d1661de8fa75375789d6388f25ed77993728cc724c44d8e6ba75563bc59956d726e8f8ab779fe9791ec70799b98e4dd4b6babceb0b))
(br 103
(k 6 11 0x83162ef4dc4ea769bb2c25ca38f9f63ed0628d5f4666e274a325c2a52665658790a14bac5df4512f7d849cbe5624d1b9b89d778589f458a7597350b163841a3e659ac95a3e77ac52e47d46a5)
(k 7 11 0x28a35e6e65a8c54a54579de6391f4dd1b8b9570b1de658cb42e4251828e3ecb3be8a0d741d3f5b4dcef32e6a1866307f27c8f618936b997171ae8faad2a9d0934ec9cc5da634c655588ba751e41d1f32c7f8ff8f8aad1dde4ac51c7e2ed34f89d13b3509340d3a956b883a3e779fed335c8f92aab4b8972068320e4edf69514242e77371564ad0b8890b9da06ef26e1868f7788f25cab4ac7d8eb1)))
(br 103
(k 6 9 0x1ac3be22b1125399225492ebf24a15e831268f9b892afc8f8fa8c3fc9d8c83ea2d5220c1f66e8b06320c734e91755d528f5883993747aa43989b3e9069d0ee9ba448c8839588377a5d7ecb)
(br 88
(k 7 9 0x3ed1f1033392e63bbc7d93d9b8af7789731e228f26e7d88f8fa8c56e367fa6e27c50a5caf13a93aa8ff8f84ba844bc0c3ed062a4ef47abc1c5a61c5de9394c1c8f877d366e24e0e13a41a7c4e823ced0f54a3e2ecb)
(k 7 10 0x27655a2e8f22e4a4ab8fa8c0a94ab1d1e18e951a677a422a52b298384a552ef6582a4d347c1c578d3479571f51a4c578c32bcd62bc8bb0c24d864955e6b478af10727aef47d5e6b65881abd4620c9dc9481a8c61a3e18cc394b2d7e9d))))))))))))
(br 103
(br 136
(br 90
(br 126
(br 125
(br 61
(k 6 11 0x9d1134061a8731c4f92ad708693a754762613b6143433ae6662269f24c4b9267513d4a9625fa2e374708cc366612645d1e36f712644c933b90e52d3346d2e63c7caa84f92f13116938d89735d732f)
(br 94
(k 5 7 0x9f08b4f8398c6894b9271b2628e8bb4751225e7720e129d)
(k 7 10 0x8b24c6391e49c74458b94182fc6cb923d272f1764592e0973de02634787ba2e8f41ac497aca2ae7a408ab31cea20c47686979c4cb5888b25c41aac5c95693c193c998ab9f87526696d94d2172832aaa3a02939788f236972ac46e8e938e8852a48090149a046914b3c8c752cd2548548e749849d53e651161eb173dc2671b4f956d73c9310f78dd24d2266b1266691ee58cc435d171d5494b3dc7b9a57315)))
(br 140
(br 88
(k 7 10 0x8da541ee7b2fc4c40d1651bbc4592acb0ff438ff458714bafc4e98e7f8cb86a0c4ee9a2373b1e6809e6b28e8809ef4347ccb3d9394c49fc74799073b7fa3c22c45cfc4b92a45906c73591b4c49f92b1d478989d61aa7)
(br 58
(k 6 9 0x17e4747992498a3a7947a749993949d33bb91f4fc349f93dbb88f12e6b3dd1323e79afd3e97c6c9ea724e527b28a1afe3aff)
(br 64
(k 6 11 0x13f3b1133bd3e6b87b27cffa5a3e1ec9f79cf479a3e97898a9d3e9d079b5cb3c4d4347d3e2e55997c0449852e03674f9164bcb39af3350cb3d2ede44d1f14e4791743639ff65)
(k 7 14 0x3ba4e3e2adae26681a367b27c4fcc4b92031d479e45592627a38ae4a6c6d3e7d13e2e5e623ac72e6029525e4c439ae53e1ec9f79899a3ca589393c7e3a9d08fa7e9a21c930938d9fe7d254c22acc73feca1529f2b4bb116d713e499567fd2c869fe13e978dc7c86a367fbce7a69))))
(br 165
(br 143
(k 7 11 0x5f0954e6ae772722fa3caaa72127553a8811a55a1cc4a9a53ea71624c549156a9292690d7094f9098ed845392e558a725cf64bd261dc8f0fa3ca4c1cd2a499a4814fae41dc6b23cc60675391f3f304e62024fa3a6b49b1c3190939926ff)
(k 7 10 0x2c53a5cafc93a2ecb24e2e57e524799398ed9d1f430b95f8b965893a9c7aa3a5c8732acea8fa1c041dd56474f73d8a732c14f67a39ee6221ca70f653ae4d626a98dbc4c68e7b9ecfb132261ac7d23c51ac64697884ac44b9466920893a269f4be921fe7d0989e5094f83e9e50958a3d06ef))
(br 145
(br 143
(k 6 10 0x1314f44292e4a8bb2669fc75123cd64ab9594767ea913b4feaa4fe9b0912a4bd022548f2053eb91121dd2a4789f5384b94e8127d7215639a5455a9c39a3d8f39)
(br 137
(k 5 7 0x24f4d2ba2be73470d63cca386cfc9fa724349ccfd5d2492d47455ce6ce434eb43)
(k 7 10 0x2e67e2e67b014c40a628cd3599fa8f0d28e9ea621a4a986b2c2551e49d9627d721728ea9c4b52f13e58bdece10258a2c9c9d67e8f809594f50b12714e69acac61b4323a4f962475525c8852c44543aa9d1e570ac9e51e839e93d17263d1e621d4ab087569a41ee832190a9f4bc4fa021a50631e72b1069b091b2756263c7686ef)))
(k 7 11 0x98c6ca1a7e50ceb1f1732f0bd518871d60627c692c42a5de869d687272365c8894e44f902b9808b911225ca334b5c5193a4496234afccb869172622ac3dae5aeb3d346b8a32aecf3f25e25cd7af8bf13e832ac97a5c9218e8321a639729724eabb3d0e26106932ac9ca125ca7c59d43979434fa0428d135594363a36692f5df2d)))))
(br 134
(br 133
(k 6 12 0x12714e41cfc55a3e08b23d73576b97e27ebf2ad4e0b15397f3f3dd07191592fd1302150e5f96251d9d4e89d767f231ee49e26203672baf71465655541c9d7e49c4fd5daf2d)
(br 140
(k 7 11 0xf73f47c50d3f7fa3e27c970f2ff79cf4a31f6939fe8f84090e25cf6a73fde6bf133798659e7333d9431f6ad93541ccd3ef70f7478ff3dc9c89d3dcc24acf28f28d0635c6ba0c999061cc833ceb62777f56cb68f3895d2729595d6bc0c8dbcd4e1fea745c47917273dd96b1)
(k 7 11 0x2c51b18e8e9633f09f42913638a3ce5627bbec27c4ba3a52ac67228a2c672fb1ee2e53e4e5632d31cd43484197343319012b31d15957d67658e2b19181e4b980a7c2aed7519014793965ac65b27095cfd1b79a061d44591ea52029f045bcca323e7e8d847b2ca7a2ac6464a428e9721cf73a9ec4fd1b3debe44d3d3de669f04b91671a3c747b87b23e7e1eccb22e8f9cac5f6a9)))
(br 122
(br 119
(k 6 10 0x5cc9c58a5e898e616234aec97c054631d0b093d14ab3c92b84ac4559a5074b22a454894e915558692aab10bd3ca7e8a9c8a5052a3e7b0127d7323)
(br 133
(k 6 10 0x13f49cab9ee1773f59d7e1733f59e26425398f9af2317e3dcee13a5cafca1a3ca79f8b92aece11f4344d8f4b08fa9cd75588fcf5730f)
(k 7 11 0xb11149d5344e9465d93ebd11d2c4c74489f14b2f5cd744acf2275724ae53150f392859d5da3bee661a44a4f735e7eb1918c795da44fa3b3925e1c4d21634531d122aca55c90f21f2f071175729f2c53a2c44f82acd73cda529589c69a2c34913e32c519974958d14aa8a358ca57a0479e62b494e63b27)))
(br 128
(br 142
(k 7 10 0x3bc2c4e223d1b9388b2468f24ddf151de8589522c8f24e4f591273be8a514478e327246ef42eb28927e93858a547963849cfdfe0933c8795896c44d2e5894a71a2c64588ff0b147b1e7e0eabf0731f692b144e362768f2aa9796355e7b1b0fa14a58c8d1e7d9ae8b8a8569e4bf163a593f22e32b1097659464ec8b47a968aa9)
(br 150
(k 7 10 0x4bd2b0b931e5f131129c9439492f27d722945297b2f0f223d729f1466592b47ac4ab27172529274ac7baae7b2867996757e269f23663cbd0217e6591f4558c640fa9740845ae489528812944b88b52926b9979191e4b94fbbc1df1b1af293e88952847a046baacab8ba9f295730b)
(k 7 11 0x12928627f193d8acd0e1612fa2d0c798ba4fe46a5a3c91a1ed79e88f514a923e48d4b47a16b95697b250ef3e88f9f61c6869389f77ab44f9353bd627d3c8fb49c2b53e97bbd72126b910e2ad1b4f88b3a88d9ee8f0ae8b589f438a955315)))
(br 119
(k 7 11 0x13b46d2b11b4284f6bea3cae2a2c6a3cac47cec81cbe3afb085bfd065187326227c692ae3e97a8c3ea7a98a5e95a0e2a146398a141a74ab2168f92d2c4f9634965e28e164fc418ad92cbe0627aa5a3cb931e5613e6728cadcbe272d)
(br 133
(k 5 10 0xf37ba1eb93fecebf25e48ca4cbe4ad7125919471f2964fe5b13)
(k 7 14 0x13325f5b25ecb35c97962b388e59d963584f92ef35f95717297479af2b0b99792bb18b956d4999bec51df60faf70b12757b47a5c4c23c7d5f9966b86b23cd70ff3e91e83296f395a2623a95a5e8327b3344df67114b48c9e95b5f8fa560d24cd3ead7d895a1f3d0eaad928479c44bb2c6584fa3c93538ab23cc7a489323ef71f09723ce2658a59ec7fa2c9323d4f2b11e6bc963aa9)))))))
(br 126
(br 95
(br 78
(br 58
(k 7 11 0x38a5eaaa90ab4c839c7479aaa27d967d54994398cb2f8631cc91a5e13ef53be4e83aa841ac410cbe39a7e8e47d452468fbd49fa06858734fcc5e611e738e9e45d9e64fe3a293330ab3db288fa06b3bcd1da292314e98c7d2f055a1c9c40eae53cfeab19)
(br 79
(k 7 13 0x2248522a93a0c20e2a492ce24697a4e99d9e6223699d1ca3c9e1a3dd2f0cf477d97c165ea869157da328b041d5c398ef41c54f28cac448cf330c17e4e83ab8835387d1c42f9e62a16c8aa4e4ba0ca310a8b11f8a91f93aacca990e2418e64d49523f4532893d148fb0c86a3e0ce737dd9c98a1a7d97cf228efb28b0d96891bbc48e8e93c341cc8ba3bec6194639c7eaabd)
(k 7 11 0xb3cc47aa7a3ea6286c8c86cb427ec31deb191a163bd039785ca64bd21b0b116c31de8cac64f550778f833d1df65e879465621f48f1fcab28c2a9ea1dcca8b1de48dea8ca0d331d17a42ca30b920ca99fa06c34c91f40d3f08725dea8cd9d62f312755c41bbd3246562bb)))
(br 94
(k 6 8 0x992367b0890aa99868550f2c31ce369f2367faaa4365a2ab1b3fd0d3cac44a9454487b2c50a22a9f13e8b3cae4434f243532a3)
(br 74
(k 7 12 0x9f11f8eaa47d93f8f9a4b1146549622c47b916a9b0a3c1d4f212e758f869465621f71d11f23cd3010733abcc39b5d5227c6ba648093e23f556b9a5471b13234a8e6b88c92493a8f2d5d8aba8e7735d52ab11d2ee3e1831faa89ec7c8ec9e32ff0920e69f609520f69f1ee96aec1ee02a93484f99c3f916c14c92d3dc34a5d62b9)
(k 7 14 0x21a55a6449cf751cd727e57405462aa80cfd4e0d7458aea38d9fe4348f1e63bc8baabfc849324faed621af1b08f4353e5d9e66b94429c9f21af3404d7398f37f91e790d2225e66b86980994479274fe1a1323a9dc27c75398caa70734fb5e3755548539526904f25a632028b4bac45da657285))))
(br 125
(br 94
(br 75
(k 7 10 0x569e42b4f3152244a9762c31f4be3a292b3dbc3cd868e12a8927679aaa74a193313f2fa4a8e26c930b1a39ccea51d171b1337b83ca7c5665ab1a3c3410b2d809ae20c79106b1080a7d072f25e8f9de7b9d85556347202aacbd16b9)
(k 7 11 0x4f9330d12f6bae4aa92d25f558b86712a86cb68e9d04a9cd3e12a0e71f43887a385c97dee9f4e84be028540d5e6514b4f8b782fd150a0ce389ef45067a5a54e6076418be958aa7d3a2b4b7d54d740c4a89f5cc555e79))
(br 50
(k 7 11 0x4758e89a7430c399069f28f1d63a54215322869fa5f554753a4548513f61c7c8e90661b1d2aaf12f0ba4c5ee9f07b23d8f1d4e8c74041ed8f1d35d2aa922e97a8e51d3a24c9708a958080ff551ccba9d1824e8c320c736392e954f83d92f49abc2a66a956bae4579262a4af10e50cf613b4341b1d3215522a6a9f2027bcbd1d9d83c9ef454cc3c953350abaa857a2b0423b559d989475099a91398b1ceaad)
(br 138
(k 7 10 0x132952b463a3698ac48b9474ed2e0991a58e8fa5491a3ea393b8bac5575515e5593a568aab1caf18e48deebb0c74aaad320eaad254474d74aaad52107674d4f75c9442755a618ab053778be659471da747ba2ea3c6d622044e8ad4bac57279)
(br 61
(k 7 11 0xaf2e4ad11e4c9354b8a5a8e971ef45163554e954163558c881a3c833c8974e4a9286a5a8b190977799641d54aa8972b90144ccb869e55a7505ca5c51d2e794ebd4112c754877906c7568ad25c63a0d6231c4bd4796a5c26d8e1174747cef4b9ae795ca14549721ccc340d8e31d060d2a915551e36b110197a3e25b6722e8eb94b88f8b1a3a5ca389fa72c38fb1d5695)
(br 39
(k 7 9 0xb112e21d32026a0caa999a8ab0c741a7c932365598e973aab40eac75689f25c50d8e8358849a2422e97a0d2eb15ca142b43c906af408a9186978d8791068922e7b8ad4bac5721869f2369709f2c68e836389b2371f07919d2d46e8ec718e51cc7a19478dac55695)
(k 6 10 0x83132bb05c96297419174bd7735132154799aab45791955576464790f33525f55569d42acbb1e53af515a5d97225b476388ca0d622bc45b1c5d95e2756223d8e832ac20d5a478c365a5f0695))))))
(br 85
(br 74
(k 7 10 0xa7454f5077a18b13e8b147bbc3c8fb130ce478ee32854cfc772beaa4e463a7cb3b0c8a8d31d1d4f31f1678988eaec93a2ec331dde6bcb4899de2c49b13658bbcfa50c54ac51e2bc9731c6193b4fcaf8e8491853f4d23a2369f9dcaf619627107b5d93e8ea763f19)
(k 7 10 0x14689a6445cef3cac425cf25193225c77a3d6247c9abbd211824bc4c34a8cca47e2a44cb118e4b9e460c64eaad0f253a3e1867928c50e2ab1778f5196260f632c4c4c8caef968b10a3aa85d8e9945962626c83589d6329d))
(br 75
(br 140
(k 7 11 0x4c86b5883591eb19dd1427d5520630ecef3474b1a2a748f8659def744d765894343493bfc578792c53a8dd547b889c9d1707786bdc439593cc7d960f29b1ac8323d6345569d45d95e2e4af9d8ff31c56976798ff46e9b3d14d5ca36479436393b2bd1b8fc04d246caf0cb4eaecea26c3495e6b23d6295)
(br 150
(k 7 10 0x569628f106485730d03c93b0d5eb2c4044fc357a2367b12a9f4bd72d714335e5e4362e13e6bae4b12962e686869aebd2484ea1ab113ea294586af4c713e5884d8d6b14bd7a3dae6cf130994e8995686909d3290a995c84e9734311b2763b5b12f5cc057aef)
(br 170
(k 6 7 0x1631b172f5058a9e4f0d13e254d2434eacb031ae4abc355e1d4b184c7c5883aab4b92f4afac636ef)
(k 7 12 0x1313bc619624357b4344cb29133be8a3be2a4357a44ca5a8b1f2028f8b92f5de26c831dc5ebbc8f7bd0efa510f54348ebbe864bd45898248eb458f83ad145ebd662651ea594b18685c97af515a5ec35964bc4a8b97ad9c5897a4918e49d45869d62613eb908342ac44e51da1a62bd7794d31c59e66454ad4051da5d8499c341124eabcb92c4b8ac2bd24828ccb1ad3f595867632c9b3ad163e79))))
(k 7 9 0x18e4cd27b288718e992ad14399fe8691e5788f609d444d321eef32867794b4bcbb55328ad2bc93a8a45d27aaac44bd0e5892f7baecea9d13a5c9fe2ecaf2742beceb9898bb2c5de1febb2e45c946f32c48096277b1cd631cb118e6918e27562ef22e7b89d58b2d1e95)))))
(br 122
(br 125
(br 77
(k 7 10 0x1b47b116579ee156952e4f3150b92bd7a47c2457831e2a9f5d92f1e572850b1162b9479091e44252e50af455b1cb93da741ed2f7b9ae0793dccd2b6387925e3c87b7ba0c63a545a68e27dee63c4c7b93ab9a181ee6627e46f727291a57471724ecbedac1)
(br 154
(k 6 10 0xbd0af9ca145894a25d7b090bd1eca21730f3285e9734743c5eaecf21864ba6443ce62f52e5db2c2bcab2a8879e5862652e5c9ee4228f1343d2b21e95cbe129d)
(k 7 8 0xa50b9879ef1527e7b8c30c363a0d5e85296194a142895284a563b04639ee3992fa287330c8787b97a5e421625cc3cf78aa7417a7910d5894a85908791730f0b92c646f78a887a5cc722a25e43552469585dbde423de53691478aa8a4852bb49e53a71)))
(br 135
(br 92
(k 6 11 0x25f550175365392e5fa16aa0f69b23e953ccf41b52e25cf2bd08e5884f91e862434347d2e47ca19948483889f32d0e43555f84f8fe4d893b2c8f550fe4da8a27e2b430f64dc7cf29d)
(k 7 12 0xa19e46d0b130536194796597e7d2126091f3c884a8d424244f9467939af42169ac2442d3598a6461947495f8a49f427cc32c6d33125e9aa4f5514993a6a79658972847905727cf22ec4faf52ecb18277149484f212c4322c774cafe860ca263351675ec9cf2cb26a93afc4dc7c26cbf3c89917a793bd0e8a9d0bb28d1d23e6ba867d3ca1250c4d97e7d60891a4ebf1371f13619d7e0f7213bd0d3aab))
(br 95
(br 78
(k 7 11 0x13141ac4c30c644dde45616bb12985bcc4cc7430c9fb4949485453c825de6b147536176f785845ac4bb0654c9723ca7d1d9382c8ea32d3e20d691169933d1c4ca2b1d77c8c4fc15ca79fa6c194a790a2a28cbd29e7eef919294244dae44da9e3e14f3f25f158593b52c3c8674ca8c2c52f475df231492643aae516106b12431d778b94fd0e4f55)
(k 6 10 0x4748697251af45c92786a1448d162ec264b942c8dee22c3e89f3bd7b451de28d2aab17ab93cc5458972528a511377a84fa28d7b091023e91d49c77a4e7d559270853caab3d5c84c972852961ac1))
(br 80
(k 6 9 0x5d982d729c5e9762c53a60c4c35e2a44cd7849094e8ab435830b22a3cd3a2757628c9d5e85754589c34ab275829b0bd5188123abd28a20e52b14e8ab27582ef)
(k 7 10 0x579ef2116229573151766188f58a744c97258832cf2555e8b12f4b944c5eb2d3b2708ea75765c91d5e9091e447a75629b052a0c9b4e84854a6d27572264b91727911d65a757aef2120d73be2ab10ef35c77c7e2a953c91f44cef10677ac49392777a8d3a2ae278f29b49c28ce69c89e93bbd82ab)))))
(br 134
(br 78
(br 125
(k 7 9 0x41a2687172106b958a26c72662fe8a2a642ff16317094ac65a1625c9ed362fc5dcb66a14abf2528ed74898991d57f4554d1c588f63a8619944c93f8c935549ed5a20cb92d23c94796cd490a6aa908323d5f99c653e4b5434fd76f7)
(k 7 12 0x618c72712b90a360eeb99fbcc2a50b9f8c342e4f03041c9d7e28b2765858a6c4b84bc7439a7d7e58aa5e7230b19388344e161072b26c4da6a8ba4ecb24f1317230d960834fd0e26f74b95624af316347257271622c50b7997649d0b4fbdd7f2d0f7196bf3a94a28c41bdc7b8731dc8352afd824d441a56a5968a732cbf0f220ccb5888ed0d7eff0a70ee978fbcc5d93379bde8b19))
(br 82
(k 7 12 0x9709b4bcb4fb142237555f85e9865f9444da85f61ee3dd139a8d744e4e2f4b94da5c11e8358986a10694d93b1250615cc327cb3c2d46bf96a1490a264a64644d565a4a10734d92b3f92993d544d8fe93a172d5f8a2aaa969429b7d839afc5f9424a506f717e45d061b54f3d8cb04579162bc9cbde3255892cfc6524281a4e8d8b94967f554657e232ff13fae8bfa28cb90995f6a9)
(br 94
(k 6 10 0x14328d233ec2c64e858f742cb19acb42c493c4c172b19ab5c5ca6e5a0f24c8795cd545c89f405472d5f93528a9b7da1432a46215f6c1)
(k 7 11 0x1728324e972144da4e859e4c111e43853d14754baa49eaca588f7a1a4e44e1644d5614349eca55215354bcb432a6a27a7b8ea975493d60c6418e32d147b963351132e536753c869136791264d92eb942850b1c851729b4658223c9921c4ccd4850f7809941c626439ee44cb9909d552fb))))
(br 94
(br 132
(br 119
(k 6 10 0x44c2ae7b5ccac35eb656e272f09f9ea633b2524953aa108595889d1d2b256cb4e94747546bf13e4189f6589f3d82165e7ba4c9f3398227c19e2aa15d92b4ec46e6aa2cbd2efb)
(k 7 12 0x12b47435e4b0f22afb22a519254753a4bc9f42afc44d2e59d3135d7e25e857dcb48a87b22ab1409fe23a4ac7597c953aa11174bcd72b6a2d9e260794a5072b35e1e11b3fd0a65cad131fe32cf398a74a35f85c9063d92f65a7487a362e65e2c49d09db3ae4f646cff2e55a9705ccbd0a274b3a5cf69b7dcd46b87f89b4ec954243cf321e7ba8d7f0b))
(k 6 11 0xb925c287133bd2e2957e26cef7d81252f4d9de97146bf8d82ba36287034d42bbbe5e1fc2498d62975ccb44ca5a7d97e2fdfe12d5565e3bdee1f66bcb562093612735542a5d731525a329f6c1))
(br 86
(br 132
(k 7 9 0x4ba1f1f3bc5295b555522c44ecb4589941d50625eb6799a81d4f33d18e4bac5defb1de2a4509532b91865a1c65cf42e6ce46cff9aac4f713d8f94b51e56ef7dc549590f0ea4bd029b1fe63c2c41bbd4244c6ba8d5725)
(k 7 11 0x79a2bec7d88fa4f458cb042e4b39ac77a868f8c957250692e58218f2f254a2893d9d8f193ccb45ca360ef5c98f6796877cb477a3e795592b1fe5c8b94b95613e4bb2c9b0b923a9cf34347e1e1de9912d589eeb91762869ac3c2b9d52e790f73caa5f715))
(br 82
(k 7 10 0x509371f4ac4addf2d0ef1531f4f8ef2a4659863bd069d95afc5f972418f7479964addefb1564c972548ef2a461aac215627bbec54afe9a4e491a3655aa67a0c79ca6432d2e162972fd0ab996c042fc7fc65522ac7fa8a96afd82085d553abf12e25c9d2a57f2b12e6389dafd5223e171f11b51a5aef11e25ca9658c777bee131d)
(k 6 9 0x50cad1f156ef12f2c65632c9b8fc8c8584faa63e46dde1df4b59c818c348e5f5724613723319061fd874795afc6388b59cc77f8b921c42ac4bfa394728f2b779eefb))))))))
(br 126
(br 142
(br 88
(br 140
(br 127
(k 5 8 0x41d0d3711e9ca86a8c0c53a2e93a6ecb12e4ea86276622bc971d4b5256721e6274e76752e6f1f)
(k 7 13 0x8ba4eab22e93a742bd034191e6292ac716a62cdc5584bc7c4794f27a291340c4ac7d8e23d1f2bccb9b92c40e7e8ba3e2870347e4e23caf32d1f9b881cfc2551e2555655d3b1f4defa6f23e65855d571f4b877c0c4eb2e4e04ea6c8f28e3e6595e570d257a5e6e3ecef2b48fa5481a0c16e3e3be068f6391f4dc31495349968f16aab01a51e738fa0657b1d4f23))
(br 125
(k 7 10 0x2ac9b2749cabc9b91b9a88f9cc5c96a123bc8a94c7b558aac85512a420cf7094e8891a49babc9b8e684af63623491ad45652a6923e8bc0cf547a5c2f91f12b2d299034187f27c298e69720d5a47cf54551e1094e65a20d5e7acdc81c7cf6c7)
(br 90
(k 7 12 0x1464794e29d972312f3727e8199614e5191f1f40ccb98aa440ccb548f52f452d4f033c87790640d4eab46cc7348a38afa1a7f2352c2a8e657cdc93a067980d64659230ef29cb657aac9195ec72cea5bfe3e4b4af25a57b1e269bce432eaa32d019b8c7097aacdcaabfe3f09)
(br 95
(k 6 10 0x25a1fe672764619d12bb13e1d4f53164646cff448bd206c53d4f29712a1cc8daa25517a7a88f1cd8a794b87a9e53b590ea4c67e4ea0613b5524e9b94e8d65aa425e3e47d8b09)
(br 145
(k 7 12 0x7acdd1347c63bbc9391f3d66e8f23e22d8aa70f5778af3d66e23e3e13b1f3d48d93abd2bc8fc26aa44c255131f9684849dcdcd2ad22677af4f51377aa3e3fc735e88357b14f29722629c8493a9ba5c47b1e3e28c51ce59613abd1364794e22751274b3c252e23d8f1f152cb3a8c718e9920665aa52a2ac9d1564dcae26c8f4b81da5c8b53d65ea8d)
(k 6 9 0x9728cf21cd3a28e131f2024553989906af14b22e973cbd44da2626e3e479370d662c4c9a8c7359354049547c7d2f2d))))))
(br 76
(br 95
(br 145
(k 6 9 0x7726ef50ff4b93abd0a7b3aaf0312e5e931818a749c9724eab4ddeb210bd8d8fb3151f5589747cbd9bc041dece2ae53aacff1574188353a760719)
(br 79
(k 6 9 0x23e9d25478bd48f9ea46d7a1aea34a92c89a3e44d1f4ea363d4989f6bd47de347093bd48998651c7d560cabd8d9133ec8fcc485a368fa267dd253a1f698af451c7de335)
(br 68
(k 5 6 0x14ec12ec2f50612c553fe069d0ab274f18f853a7606a3)
(k 7 11 0x8f9ea8d274bd18a12f2f49d1f4e8a30aa9d3166e1163ba74bd9a89d4dc5ebc68e4b28e40e7e514f18f88cd142746551d4cada86f19388344c4ea9ca90fa8f98aa39b9bc4e92a0519bc8f559e33f8f89b927559274ed24f17a855c7c53cfc558ab2744abc64e0caaba75ae244519069d53d645264e53bfe0610362aac78a748191b6190345aa4ee5d))))
(br 120
(br 74
(k 7 10 0x81bec24c3c94ec685c7c48c738fa0649aa4498d75189309a6f53b0447d46bd0c7778ef2469f2ac55c5c8189b91926c78f88192717206c77d91747d0324daebb26e1594dc8c35a4ca38f86388b9bc8c937d9aeaf)
(k 7 10 0x29cc71eac114ebd1864948f951929744951e41a757657841bec405f625e3e48dde6b5ecbc1adde2a4c32edf67a8d73ed3a50c4ba2e9bbed7b2124a35cc332847e2e4d586ef11f32b5ca74e8d714e3eb04c37a8a74dc51d234d6ceef14e4bc7d7aa3))
(br 125
(br 99
(k 6 9 0x30c9da3e81ab49d8838b83baac96ab4af9bc843b8772997629655315154d8a3c0d07131762b4a99d93751cad28e9daa4ee48cc31ce3e14733aac8f8191f0de4d91545cdd5e95)
(k 7 11 0x12f26a24c8d85e9e53b359784d6cf458fa5c4ea7699a364d44ea4e5ed71135253a11b135583b9565ed26374713a5592e2acce24e5e1872f0935d982954789aa5f498dc5c9092e24c49a5d5a236732369354813d563149549aa5820733ca5d7a12e5324d5f37))
(br 140
(k 7 11 0x18e6f17647d376091363c8c3abfc31e2605563c8cff3cab429cef47cc71d4f240caf2ec595ae93898a751a742ed1e9b881a3f51638609771f7f863aed0615ea8bfc52d1f5da3d569513a639233fd1353853a7537518790f2a9126a744ca34b92748cff23e9b9529528c81a4649c4d56c5)
(br 145
(k 7 13 0x47c2a4ee579ea31dde9b83c9dcbb2bc299361de86c78fa54a318e3d686146f59bc840ca96b1cfa20ca362c4c1dd1e7a8a34866e11b50e4251b14bd7786b26ea38f85da7496b1c2f4f24ea5ac589a5c5e8a71dcbd809ea2f66e3d4bd31dde40463cbc6097611e7326d8e9526ea38f828e3eab2748fb1e268d)
(k 7 11 0x274af2b44790118f139a9546b8af2b46b28e3e28dde2bc2ee6a9f89994f5137418831cc89a4d5ac520251a42898a1c7d13638ff293570933c87324d52951fe3bdea49c843d51f77a8c49c4d8a3d501272c50d73bd8b2107d779ae35c37bbd8aa315e0e6819271f206ef638d7202ef0e63dc7d769518e177494e4fa6b89c92e6f2729362c4e5aab))))))
(br 52
(br 90
(br 164
(k 7 11 0x9b851aae3f4b1569bc4c969f645d3f49c5192a6f18a5d5588b22489a3e7da558e2ac8328c7522e6f592263ee363ed8e0f7672fca34bc1d55f132271b9bd1c8f9f689a3652d1f3bc96c4d8e23e7dd2c25cca63cbc9fa3679c4e6e93)
(br 140
(k 6 9 0x4cd3f54c4692ac70b63892af10ea62cdcaba4e53853a8c95788ef44c8fa558e5655d15f659bc8c8994628c957891f3bd13638aeacb4b44c2b58b599ba4c50d4e315514a91f12f434dd7eff)
(k 7 11 0xa387b19d2a518931273f09765c6c4dd4665a2d533109724ca33291f14f3735c4fe3f130a73d94703558d727f378d86b254819271363931048afceb553d43d6a29578d6428cc73fe3e17e316976117ea5d566e17f2352c51cde4b09)))
(br 74
(br 140
(k 7 13 0x2bc9b9e2bf18aab1962ec8fafce609729e8b1f559e227c7b6387332e6e4b15e314af31cba31493a6ebf399966f051aad8a5791f49d175d91f25eef44d3763a4c2a4a72ad16314c79f847d775725c59e3ea723ec7a893731d5f231562ad8e5d937578b3c7d515f812e5d9d4c533c7d3f1565dd4696ff)
(br 120
(k 6 9 0x65cc498c54aac049b9ea3ed3747c81a6e85cc463976f53a851a16a18c728cbb8fbd6a21765e92357cbc57cfc28d7a57cde0359)
(br 164
(k 6 9 0x5e9cc63a7c5195e458733c98e26c8faec39b165aab11e32e6e10cf38d92d2e88f29ca32a4de54c51c6c8dcb68e2ab1f4ddfebf0bb5591b1e5524dd5e2acaf2a58efb)
(k 7 11 0x1468d4b444c6595f439194351e5a9b8c77dc84a5a266390332d7e4dcc77d91b918d715e65aaafb908bf28aaabecaa8f246c8e02a918e15a6523e7331c8f0a35e97663a36460cb4bab4a92ec32e6eaf2629b8f6c77d86ba8c8fa6e73146968733ed971b08f8e54654a3d7e47d0305d81d5451d1f98bec2592612c93398c531caf2ecdc3bcfb818797a8795449fc063f230abaee6262cb55759))))
(br 86
(k 7 10 0x18e8311e48aac32cea972022444b9232d559130734b93620d3e797dd1c147378c88f0cb27995f644ca355a4c8cbfc11ea3558a3418654541ae32aa9d52e15663c4caac844de4aa34691913e4792e65136479214dd2e7545447b14f323)
(k 7 12 0x1462fc6ba8d5629ca314ebf4888b26c97a4c4788b9159ba3c49b5d4689aac48903458d747afd52c504b8f2fb2fe367f85793755788972fd12bd17e7884bc6cf19194e4dc5f8cb1ce6e26ef578d644ddea32a132351822693559d44dd4647c9355c949ba0228c4fafe4b096088f31ccb13780afc3e97e232bf659d5528d))))
(br 94
(br 120
(k 6 9 0x5f51bbc3049d398934f95e123b3a55471f12a2869ba555efb051bbe861e66214e7928ca892e25ca72bcb3aa2a33ca563f39)
(br 90
(k 6 12 0x1030968923e1e4bf44dae4d4937dd248fc2429cf226a37d25391963dd652a565494257e4bd13498564b27951cdc2bc9744845926fb14e578899bc634b8fb49a26923ee131b0a5ce52a4257eff)
(k 7 11 0x11f03c9cd5a1e5473712f44d12544c5226b31b0ef079acc7d2a89a74848cb44853c7cacbbd133c81e4e64ed647fce48fc251b2309307984a5c24d2aaf9b88ba8e48879224954ba7c8b89b2468b12e32a4e6eaf8d89507320c979a8de22b472bc9707338a4cf3494253afb0f20f244c6ca3a1225d27aca453e2360be739b9e54619628cf359106318e627c7328cf34923e9291f4bc253abf)))
(br 70
(br 172
(br 101
(k 6 11 0x51ad40c2973c63e16a9d12b338b9430ad309822754f453c64e2d4ad9bc644e889a4a81a757e274a36085197c4a9cd6a8926e1e27560832afd3a3c4fb4de36a9)
(br 73
(k 6 11 0x11e4e98f197784e98f198f9f6c304ac651e26c8f8f88f7d88ca74a96baec8c835c7cd725e9bbed133a81ccf14dcc78fc6447bed2ac1157208ee3587720c6b488a92369ba2419d1e4e964beb5)
(br 122
(k 5 8 0x51afc33b1c890a7619765fa74518a319c9f206d726f013c82f9bd12b5)
(br 129
(k 6 9 0x8cafc4488f35d82495452757ea30953c912ab1860ce51a757ea711323ca32fcca35d2a48cbf92aa43bca70ef27ea74ec66aa2acc72969d92839a174315678cfe02b5)
(k 7 12 0xf244aacb2aa2ad1121ed3ab50fb3bd3744d5a4dc41bbd135a96c18e794a83db1c4ab04be1e2bb15ac70c72ad3ec13a9371676093a1cd8f23928304b5156bb2eccc788331d6334318e55c4c0e6ab5a89b2ad820e6715d8ab05493a8fb39cd7f230ad478792a55642d8ec33b859c9b919872f0bb4e95663c4cb71f)))))
(br 84
(br 101
(k 5 8 0x9c9e3672369ba8c78a6e45df72113b130738d91b3fcea1d53a1951b3fd3790a023fe32bf)
(k 7 11 0x3c497a433746439bec3ee432307356831cd69f608ab17f373c54629d2f0f7132d93f3044fcc14ad2c9a8c72764661cbc274f7132123aafcef1f1de52e3e6b9f647d3f5f898bc41dcf6fba3822d3f51bbc5397e17d1e3053f5194535c7cfb9184ac7cef2628cafdff0323225e8f9b88c9ac8f778f126f2f0953b8c3538b5358bf4b8f89d305ae46626254ad26e7b1ae2fa3df693))
(br 132
(k 6 9 0x3ecef4dc405375aa42246ad2d65e2ad375f9dc538ab1cd6a48e5e0ca9d2d45a93a39977255f9232469bc95471f23e3066e26ea38c8ab2b5f629c7794ea32b69bcbd6a93)
(br 140
(k 7 11 0x5fa9c3062e9ba8c256ce52c4a94e9bafc5faaa1dd6a1e4c11352b678f82aca7b3a54a31465387155841d5ca74eafe0647d5749d3765c8c93a2e5153f22f3b8f85d96a6391f4dd463916a79a584f93abb11ead0f2b59785aa74ab31e269315a5396a40ccb2a22ecb5b3c7d2a0ef6713a53b2c47e62a1c0d7eff)
(k 6 8 0x3fd2abb02aa74ee2a27f9549d65afc3fe62a8ad40cec7558555d8c7089c8cfb639e55a32c0e596a31e228d1229d373cd2c8fa6f2f0f217ca763c4d6b39)))))
(br 90
(br 95
(k 6 8 0x9f25c224a9a49dc7f94e4b82cd6497d253a564acd249747c0c49e32244a4a06895389ba36894652e14749e364c5fe9ba2d52cb)
(k 7 10 0x10679a9c8f07fd0c5b53c0c4dd4e9312e48c4e93e5d3b88f25e063ec488f14b9ac7898e9ba0d5e0d6f1107370974e88f78a6eef0978d919224a97893a9bbed272f097578af12ecb8d87da969f25d8e224488ef1f40c4babd56057a06d7acc653a5248daac8ca74c715e8d93f79cdd2713))
(br 95
(k 7 10 0x11962a447a8a7818ab2923bc7d0314e78b2d1213e4b8913bc7c53c0ccb8ca5481a920ef1f0e629cba7f89729e470324e53b2e329d11baaa321e63dcfcc10ee9d8f84489722e46710a73fd16c1818fb4dd31464acbc47d8519883e8a2accc5e28ca7596a9)
(br 120
(k 6 9 0x1dc9b5487aa9cf29d0499ed521e432d4ea96083893b19224a95d8b8a42a91f612e491e63f3912397c641748fc8c9bb2d52246c13cd655e95)
(br 140
(k 7 10 0xaf0a749a5e24e26a90ab898479374bc8cff3cab429cf20bb0324caf32e269d0a7819964986092ead29d1e45c48d7657a0c48d96974e8cb2be6e2ecaf25dfe14b919fe136b30313a22d52771575da4c33abd5695)
(br 125
(k 7 10 0xaf274ad42462a240f6ab23ec74aaa484863abc4aaad121264dd5e81c84658cb4b94346c7b55a55535509ba455e122af4a93a5686b19657a54aaa1231e623149526ecba49444b9264bd375792f4588da4d5a1971b26eaf4ad6552651ea25606305261264ab055246cc712641cdc9d09ca4cce9557903097acabd5a79)
(k 6 10 0x95314bb0cb4aabc65aa4849032bcf2ad1de113591466e225ae12e60a24a98988907baaaa52a3bd130ce47c7c24cd79087b23e961ee2615a6093460bd493182afaccdcf2ab)))))))))))
(br 94
(br 120
(br 92
(k 7 11 0x1231f68fa7c20cf30d3014288f9ad33211febf0fb2471f4fa54659de7d85fbd479a46958f848e6f0b46d1512dbca2b174da448093e47cfb48885c050a3ec49c7e5e47cfb4aabc25f177d8bf8686f1ea831e4952fd22434fb07b32d2b1f4f8b2c844acd423f355fc35e69d)
(br 76
(k 7 11 0x85d0c8ba2aef22a42d353bc85d6c42d4f4335c0448e168acc49aa4298a8a242a2d96f21461355f4528a952ca2bca385bd67228c6f146bf14e972024ba7d231764fc5eb31f1218a89ad660225ebb1068fa7e2efb09fab901a18b2cdd4342c25d4ef39092342cacc5c9ba6c9ba1659e468ba9d464d428e8e07b27eb31f9abcd7f0d)
(br 156
(k 5 8 0x9bc2d0d0c577c5c4087aa5d2a0d6af4884f95e25d372f2b2a32c89f126af14e6290b4aa8cf31f)
(k 7 10 0x23e47c3ce6e8fa0616314fb8b879a9dfe49d2f4dc9689512e8590c7c4dd470d11b988808cb4fa1c8f94e20e6ea386c8c628fb47e4286c5eb26911742d0628d22798ef12a658d71f0919abed3e10d41a8c46986a70a2b2e1a9f137418834354e3bc83518a8bec499471f4fc5c3d9035183aafd3e0699ba9c25e3e9f86bceb279))))
(br 125
(k 7 12 0x12f226f712e488436b29756cdc15a979b9032b30da3cc44c81a4994bcdc86cd6b22bc4292a08b4becb379093b8a9374be6a975cc041732fb3856a5c6746c98cbe8e7b82b51a9b19656a5e6f090629a4b91062253e26d0a27d2a5a8f762d665a0b9498e641a7c2369f3c8975cb0e6a24caf07356a5c4d9264bc6c4c899488892666a9d0c31365792f59aa820d864bd54d79aae64317)
(br 95
(br 127
(k 5 6 0x52484a4a4849bd561a8311a4c9095aa448693640cb55393148490c352ef3)
(br 145
(br 132
(k 6 10 0x12512e51c340ee33a0d3a0d28524ab3a354606986d9d2ef30971cd4644896a6a9728d0b01172978d29108551e1a28a6b4ce3e9f)
(k 7 11 0x4c44054622c79d4490aa23ca8e1a24e89a07314ea6442c4fc6e628088912e519a45193a799314fa661b690d25a901518e624b018d91309fb7a4e8da07314e8970692c4c3a3a0c4b962f310644883349329f1274c96a4bc061b5921a20c9f13281a9d27206679883b91533a7d2244c3493e79c34b394745955a8cc49090d9b94d96819533519ac052eb9))
(br 121
(k 7 10 0x13f2933711b96a634d23e9b9bc4b6264de364dd2d8f89d2e498c6e5f5924a2e63e4c490cde261468526299a5a97869374b5258dd1c12eb528c739b8b508d266a2a323e9f8d8214f24ca8c84a5e1a12e9926e8993792c253a2268310d419368523e732442268f9948da8a5d7335)
(k 6 7 0xb9a5a6f251496b91b434b980cb447d27b8aaa0a681a75af310d78d880a661a4248fd8c4ca935513284b5d3a24e9f0ee9108b4eb5d7335))))
(br 90
(br 155
(k 6 9 0xa33bc499dc25d2225de6cb2964347358a262c50b808424e645d9de6a727214689a5f358489c9e71345eb2204692c44d469a8c4c28d1a3492345d635986a0c4bd064b809e83a5a270b3cd4ed7)
(k 7 11 0x22e425494e50135e275311f32cef35e4e3cd2f1b0971de265649f25dae65858c5d0b41c346b8106d785d2492a628f87320cf36bc253a4c4126a79cc7dff4b05da26620ef8dcc44f8cb29c9f34c36b244c2171f4a962ff9c89d27f0d0d258b2c86c7e1323))
(br 145
(br 75
(br 134
(k 6 11 0xb92a258cc4299470924e09b20d466913641ac66e8f8b91a41a5067965d6496879a65590f2b9a88a991b454b6131324e8984291ab91e4428ad20cf222e4e69659650afb29a66f21)
(k 7 11 0x32c14eb92431ba1c04848a30835196484b1603371437ba6246e02ef2027988d3161242539273434c4c5408cb262f34e8f332c659065928659e5e659e66b5cc4c12f9ad452d5c92d26e7f9e49d2e6624dc9b9ccff1961cc6319caf4a8a726d624bcb13ccd6b99c8b159457571a28f6131f))
(k 7 12 0x4e547371724ec4c4f94e5d93a4dc812754725202778b9899ac7a85cc4e721cc8103b94e9bc96b31b0d6b980d0c3b94e29c53a8e6e659de2e493a7627310b92753e53845cd6b90e6c12753627c6b1dc7fa6d764e50927480a129ccdd471f043a0cf32269f4e909136995d9171964d8551a50941a1c425063cd014ca9d470d))
(k 6 9 0x14335e6b1326e8d895514931f16519759a38f744e6b0d2ceaa98a2ce6b3162620ccb2a69cc4e1a515092e45c913a4a733510a4a98a28c4f9627330ecea8d663f17))))))
(br 88
(br 154
(br 145
(k 7 13 0x1133ecaaae453bd42d957429ea24e790f2ad2ec8365cc4658cb988a789a6e3ed37aac24455f60ab456ce53abccb899573fc3c96aa718e4b8c725cbb17667468a75a96c7f97227e33a34b51e54e850674696acb07f972974a8cb29d6aaf8fce431e3e28dea2555e659374342bf0212e79acc7c9bc26ae1f42bcf2b98a8639541e48d42ae42f2853cbd49bc254f01)
(k 6 9 0x11f1061e55a809132731f96aac1072d8991347ca78091f32e62107373bc4362ecb14f1384ad48091330e3e27c7baedea46d09236cb47dfebf08f25d862e465ce506214af32e2afb))
(br 172
(br 145
(br 83
(k 7 11 0x47a62f52065790ac5080c6c7aa3f092bd2e25c4bc7cf555d543a81a4a62ba2c3997286afd0a3cc568459550a57a5c4baad8a790ea0d257a5d2a28ca912f1f40caf62c64339461d4b619ca3819960ad19e7284c7c4255a41c3445a070142890c05ea8d12740cf223c579971b0cb59de73713e47de70d8c8cb0ef7aa06831529f98913109428b71f23f0326ecb08b63abe72b5)
(br 39
(k 6 11 0xa3848a325e1af541cdc3d4c51e6954dc7c4de3e818b525dea1cd0abf10a5789fc368697a36fb23e31e067abbc4a8954356acb)
(br 171
(k 6 11 0x1194c4478f5989453d4b586b2c868cb8cd0c6392e1971917e5a92f0d79a7280cdc658bb27cad15a4ad445f21a2ee3275a2909405ea23c57a6c1e50980a5d8a202730e65da028f21a6b32d6b1f)
(k 7 12 0xaf17e41b2c3bcfb818fb5793745d96b520620d5ec508323e1290bd456856c7ccb46847c652d47d032bccb4a88323e81883579c457a3e6728c8fa068f09d4368e20e2ecb5a88f4b45191f1f1e647c0c41abd8a12a4e9012ed1a8714647c5c4194647bddeb83))))
(br 139
(k 6 9 0x1cd4e569073704e61a839b90d3162627c8f11eab2a2978fcb45d8c30e6aa314b50852bca62e65e6593e72fb25a5793b4cd96254479064cd02b54f95a234951964191eb51d57719)
(k 7 10 0x2069d25481893ced0363b14898819d48fa06958ca5c4651b9b8c5254852323c9d63e2ae9d9791b08d9d6ab1f4b68ebf26e47e7228f0d9691f1973723f2f1968f9679bcee32b508f31e3e0c72bceb392b453c066e18f1f1019ba3c2cf2d89a6e8323e4e4f34066ea75a829eaa9bc7c5a8f75dcb57f0b)))
(br 166
(br 145
(br 83
(k 7 10 0x11b2bd0915584afc404a6359065f9e49c97e5584b9a4cb2be32950f50f540d0679cc4f23cc81a3f318cb142d88fd16066584ccc44051641ae486aab094290112f097aa3445a364f9319ca324c51f2ce89c3612b5)
(br 138
(k 6 10 0x1964a88342ae40bf06bb4a5d0ab91e8c51f4b93cc04428f20b66595e7d5ace477877c0cb623e7dcecd21f65f1ac4ba6c9ba0d5e4dd9719)
(k 7 11 0x11f8c9a447c0caf1524e91620d5ecb2262bccbb696d8c92d2bd1f32e12b525a28cc725e3e1e680a3e0657b14808792d48d84bd47a87aa0e6e2549b8f9194249b92a6924220e12855f884ad4c53d484a1455a1a638858da65f62072120739465de2149512a28e1ab56593c254b5216628c96765865ce44193665bcd019b827cea3cd8b190cb81cc432cea2e4cb4fc24469094bc063f57)))
(k 7 11 0x14653ad44fbec1fddeab26e275de8307326cea3bd061f6ef5d9bc9692d4dc8abee722547d91e6594eb58ca040a6ab32c839b91f969f74726e2270912d89a3e20e6f395a91f3dd3723e81a5b6b5fc2c4a89bcc48d9558fa5b475f91312d89c256a32c9b2fc9ba0c46d6aa708325d2a40d8a106539a4cb5aa0632f3))
(br 127
(k 7 10 0x4849b90991c345c81accb46c8c23cfab59c89cc8e131f0ad658ad9b86723c9ea730314eaf08722c834e85d95245d151a5ab2e4629c47aec478639168d5388f4bbcc4e89d4bab44e87d23d6a2069762a0e7719)
(k 7 12 0x9bc652f23e8991f5a896c7d215fd1c8485ac7c8fcb60286857cdccb8c90d26e26eb5b68ef1eead3168b1910d65c249e0f214665cdd2faac847b90a0975cbecf24dc8f0b66595e7d5ace447cb61463dc89a6f514bab4d22267d26c835789b9069d65c662a485092ac9ca0284834a5d5a484a2ce48fc258a791214e572a29ea47e128d27284ad41e52e3cc75469375a88195a40de74562c654f23)))))
(br 154
(br 76
(br 120
(k 7 12 0x4353721a619825c93a304b94a9dc2e5de6b9f61ec5ccbd2a930f226286a9d861acfb35d2f25572236ff2030b5fa144050d539019b9ae4dc61c5df6af09540646499232bd2f28d821de9d2557610af328d7e2ee7227cc109abb14e21d765fa745fa141560295ac849cbc215e6bf0e64998e24d764295e955cc7c183598084eaecaca4251a7c5ccbc7db0e2e1dca708f80cdc5d9471f10193afe16f5)
(br 95
(k 7 12 0x11b13b13a49dc1e45ca44a925602a489f2d89712a4e8c33aaa4ef1f2023cc9f35c619e6a713e6ba8e3623f1b22b3105393ef38dd242a445a8e6f013294923eabcc5151e6a74e879d25214057246d1f4848fd25fe85127868479ae35c9c5d8bb292aac9d3b31858a3246bb25c5ca1602f5)
(br 125
(k 6 9 0xb3bdd1f1732f2aa5d95910ab9809949785c957011775189a369113757a3f151065c9761cc5ca0d3e2b6bb04ed6c9719572939795547c46eab2123697d258717)
(k 7 11 0x10d47d132ec28e3e77a2661c5c8f9de50e2644cefa991f3bd3e44c638429ad730197880c7d8644c255135c9dc5d92144d015ca1444d214057244d76f5151898ff1764bae497a26c79c85452e4292260ae6031f46c8c485fe15ed714689c06165449f30c405392730d899392ee3e2edaf0b9682bcf580cdc7abbc5797630d5251c7c4e50120e8651c4e46ab))))
(br 70
(br 132
(k 6 11 0x41cdcfb041cdcef35d6a24b1b21a4de03235f85c907373ee76852262d66e7da4c80a1a0975c87b5dd9e263cc839bcb4619233ed7642d1314eaba6f235f93721689afc89a6f233ed72f5)
(br 92
(k 7 11 0x11b2373b24693a3689b2caf9132bc7c0af1f42d2a9792d25a7da475189ce49183992e554de3e7d88fc2c9ba3e7dc5eb32122626f1f5f94b24f2d2267989b3988541cde16127609524b994978ab9ba4e1518fcbd2e9126e5f833a7c5452e4d95e3f570674b89f94d0aa791c0419ccbb3a5e4bd2179853c8e1a27cd723ef38d87aa027729c539e737136358e679c7e161af3709397c7e2ef1)
(br 84
(k 7 11 0x186a735c35e3680afc9b842d1b98ad54e4dcf16b9f73b1e22028f9b9176ba267da4c92a023cd1348460c066e55d392ae48c06461e49d46df6202c12ec4f9766bd65e31f0f786a267f95722680c9c7fb0c32901ab88b7f9f491918914e62ecb)
(br 68
(k 7 10 0x5199632d3abf2627a9591dcf51e2cb2a8f523e48dea65cc4f14eaec2629d919e222ecb5189f0eebb4055613b2302ac8d96a317680aaeb2c1051bc4fa22685a0c85aecd7988bb1f68fa162acc78995f20e1b3922ed72ae5387785c06b2b5)
(k 7 13 0x479ff233ec45d1f23ef14354625b0d89ad42d47a996bf0ff65c8e622acb51133bd5655d0b5f96a18e5a8f561997235381471f60bbccb29de29f1133ee5a3ee768f886c8d96ad26e78856d5c65a443d51f55a1a78a9e4701ac8cb08999d8eab11311363c7e4631df6ad21a20263a1b598f93389ad67279)))))
(br 90
(k 7 12 0x852bccb196ff05cab30142646214af12a51b2c2ed3965bfea657137898cb4dd1f7f9ec3590677a2644e96788937d90123e89ce48991f44cee57ae509919132b25cc7de69f1f61af57101479096b9f749429173b878a6eef26f133ed264051335c80bed5e2a3010f179d2478ce63f2f22623e3e1468f35c4266e91a9d0a2ec44d565394c6b93748d4e7321a13a716ba0cee23e6b26ea72269ba0c41b5d5f0b)
(br 120
(k 6 10 0xa344853b0cf29d11747d76217015786bb0435cfb13f1f8ba16bb11742deaaf4487ab042024fd65398f8cb7dabcf295)
(k 7 10 0x1394252d25abb23e23f3991abc51cd75792d5da74202794b50a46d512bc1967d89880cbc9f30e3f2d4aae43d8832bcd7858f513aaf15ea32723b9ea47d5e9510d579ea404618c756ce63e799190b4dc8bbbc30c9cc2d2b1f13e858773dc4e5aab18645c84a75764241967961a555e31caf156910c724672792ce9bc255a0f2ad22a214af8084f987498ba5572fb)))))
(br 145
(br 98
(k 6 9 0x912da48c04465222329180afc1373c90b012364ea457ea30698c901858972364eafd86a71861ea799c86942cc34189722cc10fa34aa434aa64de16619e602ab)
(br 122
(k 5 7 0x10d26e2e63e22ab989ce45d848afcbb17e60a9ceb312f244c5c9571f9c8793c62b01)
(br 74
(k 7 11 0x5195e42a7cbb1771911f3ed8e5cce43b89f8f8fb47e0657977511763ee06156609525dcc419d77198f89cbed5e751032bdf68f91f40caf8cc545595e5c9ee3ed1f638b92feae232695384ed563c9a4852be2b01)
(k 7 10 0x8fa7c44e3ebb096a443ee068fb0603550ef3ec3ee07311de8fc66aa9d21a29d6d1824e9f48f97e918c919435132331fa2853c7c57cbc81c84989190a74ecc606bfaa9d48f90d788bb40c53abe3315057c4c5cc7e7244c2e6aafb4364214e7517e2fd721068d538835da766221b2121af18a9211725fa44a717e78c560285))))
(br 127
(k 5 6 0x1318fa1abf22af123e5f8c341857a567209561c7d7719)
(k 7 12 0x121292898958f9ea6291f44c953d49cb15572d09551d3e0eabb7ba2a22ab9226ab12a8aabe7212aaf0ea4a98a8aaac6192a4ee2ab990bec4564228e6e86bc448461cbd1328cf75153a2ec8fb0d453a85195e9f08f5589341aed2a1ee9162c64116c59ca026b8953d4c5968404c35ca372d484aaa4e35e6f3112747eaa9b91f90a5a4de1b595f88510b0126e5fbd5e30b)))))))
(br 122
(br 121
(br 135
(br 92
(k 5 8 0x24b0924a27c9707aa392e3ca6e435921a5e847d33214e84cc844357e89c251b35)
(br 134
(k 6 10 0x48509147908c14850991af45a98648c28c973c83c9c4994ec857a32d37143909c44ea6d63590a1a66429cc7429c793067244e1335)
(k 7 10 0x9919650d355f9648e962a10a192892afca79ac24262994253a23e9d4b6b259d432047d262566431f212c55e85da3484982bd07965a86898792663e9d9ad14349436186197f2d8582653b21425623045a93b2510b92c24a8a4e25cc10c23992e9dacc857a16a60d2460d6425c93a753260c845296b398e90914ec30f218a8d18aa58489127532bf090a653a84af41dd7e204bd518bd2751d53b066b37)))
(br 95
(br 132
(k 7 10 0x2f53a508c3529dc5356242d4a87094a34b191b5c59d1a26cc558862c8e27470b94a6b6207299689b3153591cbc629258590ba694d589612474d1426bc957a1dd3f948852744e8c54354e18c18d0ac551a34a6a4abd1861de5e85a966b37)
(k 7 10 0x35e4296cdca288d2f6424a65b1f25a6092d948c12648513242a36424a44c91a94a9c23642b98fc3425e5a12f2d97a7e13b2117286cfe8e12e77102476ba5353542cfe6f131292524a56a4c51d60cde7e2533f35c94929508ef3796c2c8e9571514e96ad7949452b29d2e44e96a48852a76aa25e5b299790d14e792863168a992e4276a296ca63f03))
(br 90
(k 7 11 0x18b292721966ba3f2d94c745e862cb6524dcc74a63b011625ea4a4dcc75665a25a9bb1e3a18b2d18b2b94c4c8e844ea28d22651962c594c344a65623ca79b92948dae8986ba8ca70a329e5235ca791ac58b0911e639ae18e8f35ca7a5845a8c2943dac58e8f0e62c47b63929425272b33945a9e6f0b)
(br 145
(k 7 10 0x226479964ea644c90952ae41e4999093a84af42f4f244c9b4e91326e5a84ac44a6261629d0bd909830d1375e94d58c2536435131630962a849c8b91472c9429d9093909d2e597218192d04ca5e6ea3c861a2f4b94b45cc860214e4ba6e25e26b92ec51af442937a6ac6128d)
(k 7 11 0x63b04639833904eac4c190c4c10ab12f64229a8ece5830d10b6098a1e43150b45974a35e962314b194c2486a3e5d893a14a690a8110aa5588434c752b0494885ca50d8f893b1e26bb10649cc710b294de162151f4dc9bca61a8991329b3784ac5432d)))))
(br 101
(br 142
(br 120
(k 6 9 0xb521e950af4a91a12a51c3c5194f035ece47d85794f4781ca415e53d1e064e61e89116608714e97630486a2b3725d4625481a467725d5e40d0f49d4e99)
(k 7 11 0x4c94b0f3ecaf434949624e529528bf12e57cdd33150a4afcaf9b857bec8aa5a54477cb54abf94a442bca57d8a4a94995fb043ec8d4485fc5477cb47791b311f61dc7f5f83fafd2e14f0325cbb46c85322264bd2781afc9ba2e5468efb94a74a4897c5652296722072922e87d4443e1b3946858d2486ce45892d5448b5290d49ca64e27458c05deb5))
(br 148
(br 90
(k 6 9 0xa9a56f7151a3a6e7bc4c12e697bc3489a1a809134050d5284eaa3134357a43410e9da3a46bb14f0158c9c928bba8a069585fa6e939ee8324e7baee1a12228d0644cfb5dd462e8d)
(k 7 11 0x25abb25a912428992181a74939de6189d46877a64a51012457240d175da365a972025d852c550925a3bd2f84c044c89558aed0a44c5297b1514a5ec25222ae7ba4f0d25f0311a910f722b2755d6244d1abb4eafc20d5e2c52f45c8ad1d3a2fc8d11746ae4af4882353b4715146c5d76fb24e4de2a2f612f1))
(br 139
(k 6 10 0x17626286c3d3a5a90f4d852962b577d64969f6524ef5456a16aef84d345291a4c88d9183ec25310b184c35251872f879611632d544579765c92f4ec85f735)
(br 154
(k 6 9 0x1394dc12eb980c9c78c3428b314853a17a4e52d46c0572868c12646184e9dc9797af45e9765c969564b94ea35e30f1652c6ce928bf10ab1aba6e294bd2e49d4dc27ca32757af114a5ea5e5f09)
(k 7 12 0x1e30d4049393677c5415f3712eb98aa72182b980a1213b2109d5f9094044ec3d829b085276422d6728d3beb2a510d5aa5a13a4dcb9a6d262a23486a0687877a4f6124e79b2a764284ac480a12868c112f090874be1286bc40f30d7884ed86429ca36be4850d1721364ca2de24ec545c9e24b92f1e3653bc3e86101436c258a2c235329d3044e93d788f160a73710f186d364e0f2f1275debd)))))
(br 96
(br 142
(br 156
(k 6 11 0x5598efb07914e3168e9bc4d563ed8ea10a74abc423e42d4e7978af4559f65089bc9d0b5aa947d84aa3d4226c154f296b15560d7879fc87a6c53c2de299)
(k 7 12 0x4041e431556a1a1c84216bf4e90b9890349e02f113223c89a5e9d31df610352a3c9d5f848532511e462947a1aaf2d5583ec62c4d564bd13639a56b4916a284951035fa94b54785fa653a2874745c90cdc40d0f44e8e1766e7b20687a9c81d5d5613789aac4de16b53ed8e42c15f434aaf45a89b2034342d4a691014d91710647cdca785a65e359))
(br 94
(k 7 11 0x3bc28ddeb50a3106c39ac3cfb0a34be628692f9abc44d90da18af29ca326c3bd4e3bd4621e80bc53669a987da129d24e90a130d1deab946f14f90d14e78cd4ef6190921e84a0443e629089b84a7487a0226e12f197c8c4c5094e66e3c884a73372732350852e129d4344087320d4e4048351cdd6a2473d10291cc429e4e3bd3729e473914645d368f88baec9f4e5de202991e53953cd5e30b)
(br 154
(k 7 10 0x1172730b2731321613e6bc8e12bf07d848ca3c93996c3c565398794943c8f94f39858779f428eae97a7612f10fa2ed3a8691742c77a8d211014e4fa4ec4d56275134350109db48c54065b0b5f90f434869373bc75404fa21ca3286bf4ec2de2991722866ba15274ea1a2275322ec310f4e5470b5590d40455d3e4de5f0910f96a024050f4de130b5f90f4350925f1721e1327d8091f9cc2de2a5)
(k 7 10 0x435013bc80a1ac51e27798b17043543399b9311e462a72a191891c0455b165a1d50178c2c3161231487d0d254e9433bc1569b9cc067a2a70f3bcc59693d25e4d98a30c733c5df2d8b847e1e48e033d26e6b9392733743e7a35d0f4ec945f90647d379c937879af2d8590143480c2428de22d52d3c6131710991a5a789ae27e84c8c55cb4f18084366ea126eb54b420e6ef19cc2e9aa5))))
(br 81
(br 151
(br 120
(k 7 10 0xe29ba0c9b88091cab901474ca6777b0c4269a22e81a0c8fc048bb5e521c49ba3e405ae8d3be3ab516a203294092920687a1759203354c887a071d0ae33a6477a1623e6781ca487c254abf1163162e08b80a1e1238984cdd3648d1725c80a6e3e47c8ec0c9aab30f13593c2d095f848ccf1d15794a730b2531511547eeb011224dd068091f9cc25debd)
(br 95
(k 6 12 0x2f434c7421e8e9ae9d20481a1ebd3c8bd16b1d34d641030196a42202818a8476068a99cd74ea6435d3a40937529375ec240a548c0eaa09d4b4b552c0e3a14b2111b0914b2d14ab5809af29)
(k 7 12 0x4e4d7474202976191d35c9a91a5290135d0a9758cb412e8f3bd862032d4851509ba35af095889ca028124284a757b2309d8985e962529029b0b13162e839b8525094eac5af0f2129c83bd1741cdc9d13980a128fac86ba1f314046ba030958845d073729284a7280bbd7a2929d1495895980a3e3a40d392271d12e47e969bc0454e128bb5e52b5)))
(br 146
(br 94
(k 6 8 0x9d424245092751b0f09d4c91594846c8d294de12bf15345d1d8789cc2d1d9b89d42646a123a2a70b878f742c9cbbe4608385c266e26e7bd0c8fa469bc2e52b5)
(k 7 11 0x9d5594278a644d61e43d177890f3dd1347c275e284b5e468d22e4788ba46ef13a84a3c87a9d1a4a51d50843d1aa722eef78b0c4553226f3584909266163c63a514529012ecd746c247ba6e6bc54f194afc4f91a35dde8b88f91e4e5019bd661635d0129481a2e8d26f0b94824e72592244a5394788f44a94789a63ab5))
(br 142
(k 6 8 0xab1562ad8a4dd7a790d75597aa124644e6e1aeab4361e8d0ab4de4644d264dd7a44d3735d4ab517a2f4a78f88fa9d274de16286ef17a5785ebbca735c7e0635c264795ea9e1ef1)
(br 148
(k 7 10 0x4b41aea5aa86b9de992965aab09bc2491559031170b44d0991a3436a1a4086b9de89a46bb469375ea845e8bd3bc2ed1a5ec7e0611a77c7e122071f4dc53aae9bbbe16f117a62a4e4250d40d134691f23ea74de16b5)
(k 7 10 0x1862ad8a8d156788d7468ab62880a2aef61a6443d01425e24692726e89a34d75a88f61a944266e424c34088fc050978af43151a43444e4e9baac61bc5322acc323e9bad54a43c5a9432314a918b52850337053d2d238fbc57b0b)))))
(br 76
(br 151
(br 120
(k 6 9 0x23c970915290b30d3abf0809df234f8830ab0105580a2aef4b87da0c61906bf4eaf44690ba697a2f480cb52e30c932fd3ab90c33888eb0c7d9af0f1af019aa160ef2335d36af)
(k 7 10 0x2962abf0c59691ab12f45e91a1b48d96ae44b942204f2af22a9697a578bd4b4819239c9014a65a8d5ca4481a2630c3162681a2a83918d71ae628b1988c535e4283878628c594cb443d2e31607217d931247212531342c5565248e3b030ef94c5491a1648d314a62a81a2c25e1e47606485298ab0d7e9d))
(k 6 9 0xa125abb08d285765fa145c84b646b946896c4d564b57e911ee8985dd0cd72361e44d564d4ef4a51d42d7e9d09a91735e3abb4aa420ef2cb4381c757ef1))
(k 7 9 0xbb918d74dd7e9d84a347889ec2d6a21278aec5d97e9d1031ce16b546ca47b956788f1618f163846ca51721280cbc439ee404d735c2d6a0d794c544ec2c9aa17095fa944e93914b3597ea55a8294d61a52a1aea55fc0de31d))))))
(br 134
(br 121
(br 94
(br 120
(k 7 10 0x25c25e3ea70c55085cc7ccb4f842a353542cc5539e41064dae442cee1cd4e794e852d0c9b4bc8425c47672a78f81a58a9b116839ba8c10b418fe7709b42932a74e9474dd46257471333723a9b051e57092e50a4ccd52ebf)
(br 90
(k 6 10 0x978e93e08540d464bafc4bb5c28cd2a746c2442d4e35887a9c978984588d87a9c97588a710685cdd4739)
(br 95
(k 7 10 0x484216427908d9ba063dd4713630e6a62cdd0b092420b94dc850a136a54d4a38a6a36be1ec8d30c9f9aa16129726e4497248d2d8188522442ae41be069990852a6b4d1670896291b3739a072508d4d8a3d95596288d0c695b0c9f9aa16129d)
(br 135
(k 7 10 0x15910a629e451a263ca7451a26c1053bfd1a1824bd1c994d829c972a94a998e91332c5d92f4310a9bacc844d52e14658d1d35468854d4c53c8852951d1467bcd583390c5518b156446cd51d4d89aa3451b144b8a34698b5b5383de7e2366f35136215465d9354b8774d56546d1e2626c9b9ee3ccd59709)
(k 7 12 0x42484a5c3154660ce413abb7b9370cb7b96224280a1446a6509b289bacd1c4ddee89cd52f2d1766288996251a7489946c10bb3b94f211133b9ae538a751c251a4b42e49946c848e9622151a9ac252f23)))))
(br 82
(br 120
(k 6 9 0x10b0839b9aea309f42c9dd357229d8721276a694d1192e63f354f896d1d864fc4b6b3378593b1af3f1129294f1f09d2a4c13bcde3abf)
(br 95
(br 84
(k 6 10 0x4052910a8e9623493e51cec4fc9ba1f51948772e63219451a351990c7c4392f0313e3dd1e0d34d2652ecb)
(br 96
(k 6 8 0x4ad0690ae42358a1dccb10620d3e859ac2427ce60c28d20681a6841c0c53a6e738ec64509964284d98a692764ed068d42eba21cd729e0729)
(k 7 11 0x10940c4c8551368c926129709755e522e4a39088d13320d1b3584a144c87732c6590b212764c92e42cb446aaa43e4296c0e521dccb08d9aa1457d1a62c0e1206125d9632e074d02d9de06998ca745089735e062166940d464645469a92a359612d3de5257e128d42d0ab5)))
(br 90
(k 7 10 0x11f12ed7232a70e24493e4a61625b0baca1c1a5068f89f1a51d6ba8c10a4ba0e5a29c9765c4c4b5ae4651e25c8490b94a15061358ca528d65bdc6b86ba7c1c632974190112e6b9ee8314242cdd1e2330910a7322d4e1528ccdcf708b8ca9d96b1)
(br 75
(k 6 9 0x23b09226c71231ef194f92144c8cbdd1ab92329684b51999b2dee51b0c26e122529d2a489c264613a42a0ca787856a126d08f38aa438a76324e484ab446a165ab1)
(k 7 11 0xb110a81a7430d1d9ca06c107732d034e9212070f3dd83192122e509428b918e43ac53a2270927a89947296089f0c16ba8d5232d2b2433b1522c4a34e865a1d831f0c19ea4337157958a93066e968a922d96f78c847d8242a6c26d82770c13b93ecb29e1e8d11644cda42862c2481c648ece429e0642a7a898837bca582a1)))))
(br 90
(br 88
(k 7 10 0x46c44e47090a132e6e5163e91c6426f5d1c632848a725dff1d08ecdc2166f2b10a65c8c9688591b161242d0f0c5508a723e3e42e5a65cde7223e50997372068f8a7659c6335927e14265ce45498a859b8a925ac5a387d151a69a4aca9b09918c51f428ca725ea269425022a4236ea9cc741c50e39997091a5ff29)
(br 142
(k 6 10 0x12643e06a71ac9cc4c8194265afc4b8539aea32fe0644c54552bf6589ba8d1349a345189fa8c9f419374592e27c4591aa72269726e6b9374f54ea39184bafdfe46489cdd2669)
(k 7 10 0x11955c85232cb0e29f12d4f878a5b592e50b0b0b9465398f90112d89ce480ae453a56968d729eaf09428a728c9bbdd13499192fd133dd968d12e538f71aca318abf3d89ba8c9ba9e16424539ac539aea325a87c4c544c15c89714ea3348aba150384afc43ebaa8893216ae96895a5ca965bdd1b29)))
(br 98
(br 88
(k 6 8 0x12308f63d648188729d37508a710ea163c24948bfac93743e7243c9b9af2384a1422d4e0fe43a649ba3ca2a157ea9)
(k 7 11 0xf71329d039c650946926c10c143a262128d918c18c8c32351d3061e78a9c8e91d509e2a9060a1337508a720ca14c85150f1f2120d250a6c8360cdc7884f91b5c81a7209f3743e1224d1f78a9d1aa30854c9294754230c46932a74e850909304d2425294281767ed781a344293f81a65464dc7505d196a25147b42cc39a91f40c778ea6552bf))
(br 86
(k 7 10 0x264f629ccb4f88541865aa52d4b887ae432e1ea94b45d54560a5b1926e4990f42a5b0946cd490a1224299242849d454a845489bc86128d918a930429e467fc8465c261e3049ba8e331d2b2097a29e4419969d8c88d2769b8bb65c6612136bb2b223e9dd66329717648c50a07194bc248790950843b2ca140c41936978ca74ea217594250ab1)
(br 88
(k 6 8 0x2fc974b4a110ecb0bf81843c659745206659422846bc0c439eecb8c9d49695220cb9909214b6521555faa61285)
(br 142
(k 6 10 0x43d371767918212f0f5dc4c6b94ea3212a282a4ee50c264a176771578cb2e6a40c418e6777f85b14f030fecb1dd3215965aa425d5765c643ba064649ba6af165a64eabf)
(br 154
(k 7 9 0x5c97661c3c32d135d97261a5c27f1328e46304bb2e509878a3196f78ca345c8c10acc7d96bb4391f51bc410a65b0d0b4088532c788fe0fa4fb2cc354d95324642e6ae9492b2ae6384a1439976771720c62fd142a61f5198b2d1abf)
(k 6 13 0xbf929192ca971526193f85afd3226ea30ee818a11de12bf25a152539732128d13918a987903152774c4aac247f8e637ae57e8510f7b832d0398853c0c775cd449da07095fc951b29)))))))))
(br 101
(br 142
(br 90
(k 7 11 0x54bc539046c0d4e48d034bc7d171e291c9c2363494aa92352e25d174dd271307d1c57a22c93a6e8f22e93a0d4a1a443d23154b234a9d1aa324e20c75116698c8972944954d459d5521a48cb044de4aa946afc49e525363223c38a2d521c4a946c9bd3612234849f646e6e8f07187a4e9ba2e72b1)
(br 82
(k 7 9 0x3ee724ca5c2fc9bc654626d194bc2420721948fb25cbf848b1059a6932bf8ca749c9f60e69b49d7e4e5275092946839a075715d3b8e6bf8cb044793e4b8af27c1955e7723c977d89b93749eaa8ca3c5192e4fa357ea9)
(br 78
(k 7 9 0x7dc4c4ca468ca1214e32a65e2a312708f20dff578c8a184884c3c84bec55d1e41c64cab10fe1fd620aa771cc81881bfe4b2926b194686d1527d1e27f0a932a6a774c850aa4a3ab22567f4cbc449cffba8831dd3249e9a3c4ffabc64eabf)
(k 6 11 0x13725d36a1099908995f8994d546f1048d32a34689c95542c11321dc932842a91944cea972468d891a6f1314e4bc84a32aa3552465820ca28e328322ea108ca8cd23aa5e12ad))))
(br 148
(br 90
(k 7 11 0x24f0122e93895c65ee49cf75eaec5f9197b8715e9ec5f9ee8785f9474cd437bddd06691762ed0e2ee2620d0f405462a49d5a42c8d3514b441b057e1470f183010aa5c95350e32bb034a154a51a0dee8d2a21768722c80a3c3eabc57a127b8494e8492154a83318a31a423dee21d5e2a2f741a942e70fabc24e214a594688d2127ba3c7ba1e80a2d52b1)
(br 82
(k 7 9 0x22625e43231ef1913a54afc3b92e2c4bf3dc46c9425ca1618a946ce4b30f08d9088b2bcf754855e6a972a61210abf6082feae853065b0108b4b5092bc87943968d2f74287bb0caa86396ac443e428d08ad5d437bc642ae93afd1a49d4758c0d3a1a495a34c324f2121e348732151a61bdd8283)
(br 94
(k 7 10 0xa109b408bb26e7f50c24969093dc84a9d2e21e8b21ef717e40d072d25a5fa1f0951a1413587a354649542c117e08758c8c455277fa06bf12efb41831a06bf28cf71369a91b258783ba5c40eaf0f1063bc8c46bed769d)
(k 7 10 0x8d22ab10fa3fafc3dd7228cbf4083fd7e7bae51a19484a143ee8f1558a0c5f8f74c881afc51bdd1a1065717d622045fa267ba364b0f24a28cf725cfb212bf9a88cbdc973ecbf4c919136a11362328720cc6bf22e21e8efb58887a14a8cd487c951abb))))
(br 127
(br 88
(k 6 9 0x26c9d2d490a122355225641a7426d3aad8cd944e97248d0f2d501548a9c54a98c88313654c8e122d50f3ee7335)
(k 7 11 0x1f69d3dc14c90a62834688361afc8c93a5496a107233ee4227295c65ee1d5011194ea0d7ea515210f469e56a29455d02b5848992129d2948d30c4e94a2a51b1915250e32b57b847aa44654a2a2a946ad44650226519a98abc3d194688b20d869d5fcd44253a424539e56a2844ea36421870f7b82e43ba66624ac8384a757ebd))
(br 139
(k 7 10 0x1352f412f51469524d6731309aa74b52a6a223caf9cac46184192f1912f130ad4b906a3528a15e8296b2a116aa913a5288f5ac642f4852ae9d418a307151a0c55539419768f5acd5630926a187594d61e16261cd5f62574d4d632f7)
(br 88
(k 6 9 0x4dca3856a14b59385496b31ab84c9534749e9b031214b50a3c96a4855301056cde9a4d4710adaea2a9b2a6af09)
(br 94
(k 6 10 0x1a49f2352120629ca3788f14f8852d450c53c9d0a28d6af134d646093a13a8d26d2790893c8493b06022cb210972a90a4ed65e29913e3b88512d42c0442937210d6f14bae427c25d42789a53709)
(k 7 11 0x7912ea924e235f6484a378a74429090f229d46f14e9274056a454a9275320555496a96c049e946f146cd449e9a8c89749d151272e64296a14b53044552e49e6aa98084fa1ca6a5d0f186a6cdcab92e454c39bcd612a5)))))))
(br 96
(br 94
(k 7 12 0x2129f13220e524de12a325220c93a9d13919270aa20d4b399ba8447642264ff808496468ea6c4d9ae8990735848518f31d9c92111a49543133dc4d94e41a8e530f11749d3741841a7dae49d0b538a727c9ba4e2627c937b89cc4c85a2e93a6e8310138a16a751ad4428b59489327e128d88510b1b4d8773dc44e6e7bca686fb11d9ca121c484a7a8326c9aa9d46f1)
(br 142
(br 82
(k 6 10 0x6b94f193ec2348f8f88f20e6e3c5aea307dced0346853c0d432123e20e07131463990608da3a6e7320cee234939e2518e68f8f94212755e028f2aaa8a9a49e86aba0e06bf)
(k 7 10 0xa310992a6a2edfebf14640d7e991233fc51a27352272546ab43c9291465fc254240c9b94ea123250a8c1e6071311f54a4e28c91a0e06bf4c82fd06ab226ad23e49927818936ba8d1ac50ab27ca38f9132fca39aea381913498a317e51b148997e1bc9351ca4d2b5))
(br 148
(br 82
(k 6 10 0x81afc5f9a45fc2cc316a51cf77d97e8792c4e503959035390f4042357f0342eae5aca320743909394b5038992b28c9dd0c21e8546a17577ba0c7d88329e0628e4224c46a8e2624ca312641d5deed7)
(k 7 12 0x3dca324a42afc2e642899ee176a91af0b5fa644d9469290319444cf72fd72854187b97e3ddf68344c5fae421c773dd7f255d9351035fc95ae8d2265f90f26234afd210f634c4d32077879132fd06ab10341909213036ba8d1ac51461a50b418a728dae106bf2ac22703419036ba8d1ab5))
(br 154
(k 7 11 0x1692e4106f787ce4106af7bc6413ebf4e95327d6b090539aeaf5198a0eea728cbf4ebc45fa3278851c3cab13142afd8a9923e43d371e31f20357227173fcee264a9202b91ee8991b203573fd7f09428f10ad9bbfd268d0d720d5e4267a2d446c7d2d8990f107197b8aba027f9dc20c9f84a157ea5)
(k 6 11 0x2168fa06650ff42d315f9e2851017f88335d0191b144acd7819e22fd13848a34ed039084c9948d3c446a160244c7dbde2e484bf1f65fc0448cfb90ab5fe17f0148c8191f9c9af193c616a5)))))
(br 141
(br 142
(k 7 12 0x1af23057676974ccdc4864613251a957ea92b254ad426e7b30c932655e13a995ebec628931ad6a1399ba856235d375f8fb4dc7da1e18a9723462a4e6f210795e88f25d42b1568315565ab5c2b4b55498a579262b4b527aad8d2c55088d2fc9b5ecdd470909913251a957e2fc52838b5ca734a8d6a0b5539375fa8d7af1)
(br 133
(k 5 8 0x26c7756cdcbf17ed7152558a95f9595ac042fd3e2b2a52f602f1)
(k 7 13 0x2fd211015fa4214e7da6e6bc8447a6e215aea32024c9464050abfaca944dc57b5d465fcd44044d94ef1428a73ed3712ed7908539368d30c39a7c995f880afca751af46ba8e1aebd9b8fb09756cdc2155e2b2c52157ad7848a6c545e8c542c852d80ac45ea1e7d826d7a56cdc2bde2d75189a97afb7b835e1e1473511e6b8bd2855b599bc245ea5a26a85284af9cbed6317)))
(br 146
(br 81
(br 94
(k 6 9 0x27453842a0e6f092524e9230d2a7848852742763a91c25070f11d8491523b094ea8427532456521072347612bf11d42e7223a712350b3de5223612b5)
(k 7 11 0x13b233c48a9e24de1228e9bc26b28b89bc053985a943dca94e56a4dc6bd5caf8486bc2457c5de33502ed1b099188d30ca51065091ac587852aa51514a2ecd746c257e4d44066f0b1ae85a9443d1347e127b8a735e068d5aca462881afd4a43d372fd1a48d3a48c9315e81a94695a80ad8fa354e235af2308d539af0f08fa3447eb26962cde121a420cd75a97ea511f23f3784a75e31d))
(k 7 11 0x12323b134849b8899872987bdc0bd458eeff2aa87951ab85da1caaa1e77a1c0d3a3fd234ec438ee3dc7c2ac8b1aeae29c879dc6ba1c0d52bf081a757ef10236af0991887bfe42898acc2d3726b0f7bab42ec81a7450aa646213235a89bad5ee0f140439a7cd752aa41766ba06a946840e16b923a7352ad45283b8bb7fc266a132f12063b943098e85dd5d373dcd794a757e8f))
(br 86
(br 161
(k 7 11 0x20cb914a20def1925a4e441c65ef371515947731e7e9b8a92d4bd1525acfc908698a9e4328f25aabc5ccb60323057c566a4e57a2329c9e49d5884188398c3c20d5f197bbfc5790f3ed233c95910358c653a09962a5c81a34a12420f6af89bed522851f40caf14e791034bc4c7f8ff81a3453a26519a56b1d)
(k 7 12 0x13717a3155154e5b1314a4dd7aa31424d65a879358cac443d194195154e26f71139a8a126a8558bec41a3e20cab89a325666f0b26e7da6a5e83ed0b3558bfc2943d946c5508ff29440d2eb114aa38c81069758c250344c9a94aa387841a269b9edf64dcfb44c3ba0628d1349a356b1d))
(k 7 13 0x10b2131d10987ca481a2e46537858a98ea6445d0b4754256535969358c88a94f2914f1d87ac442e52053a266f42653032528514e8991d9ba4d1a2bd0b14e6ba264763e44c57b5e2f092265393b6ba1e85a3b0358ad49ba264d90b2c4af40d06106af23b036b887c4d1742e2aa513645d0b8991742d061638ba16839b8539068510653ad4429062354f09106538a784c7517879274dc52c7c9bc2c9bc5de2bd)))))))
(br 120
(br 94
(br 121
(k 7 12 0x546f31d0a707153c9c2fea2998ec0c32c9a98aa73c8d64757f0909b1ec8d0cb3c9325ca7e1e858cb26e5fc2e5a0f2710794a9473917e26d4699071518cb4b8712354f030794a932ff0a352c2e3b1f10b534c54e485a3e994265a26f2f24f0b04b9ac9528e72254bf28d594c8bf09f90a5d731f9a851a949517e55c85d9cd70912b25f6747ca79a8975297e4dd46304554aa663b01)
(br 101
(br 142
(k 7 13 0x538b55192b0340425451ad4e2608a129c5096a4eafc952062d602a3a385ac05264844e922bf0c649a55ff290a728c4a946ef818539ac5aa55ff39097038a433580a7ca73581fe8e202559aa5c9d5f90324e8f93532c05462eca34aa642466a47d3628450afc978978f87d20c919ba8ddf09)
(k 7 9 0x2354649d2f1f23f0142477a4f23097a1d2128e0213e5f92f51c049188d5198729878989f70f080d9d3797c8e13351474dca3bbdf64048092f38d0c97cd44cc9c27ca325e02ef9184ed0c539a40d2ef4897629e035314253b0dff15))
(br 96
(k 7 12 0x5dc2c53a3f0f12f4194e4bc8ba8ddf09123a19270a7a1ca61624767849594bca38fc0494894a8dde808405371f3be1207d20d46ef136095aca7ddefb8b89ba6c519234f9371f12a28c8fa7e6a1070152bbe172d0a39b89553849d4f0312b0142656085a032335a7c216791ed2aa70f21e4e2930e28594ea312a9b8f84bd3e5a92a8d26df71d)
(br 81
(br 119
(k 7 12 0x13a4e65b290f2295233385f4e8494b4792d6731d09d1e44cd8e2a525299686727d1d8d88ba6f2d476730b23a48e2a9c88eca485ce65a4a44bcbe37010c54763e859353162e09b1ac8aa0e2e1f4838ed9c14a5308e4b9ac298d75b3e9365f9248aa3aa197862cf44fcd48ea863709)
(k 7 10 0x878a1c8d0b23b1b2468db166e9b1351171da1a9c8598a24e296169ad5485d9cc597afc8b9761ad3e06b38c760626c4dc7612207294553506738c760243d0106b4fc2e3620224695296172d4d412a7109538a9e0685c76731f))
(br 76
(k 7 11 0x101043cef3526df647603210a62163fc553561afc8a91f1262963aef8191513e9d2ec52a469ac7e1626c8bbbc61a1f350715949d9a9269194b1d7d92321677936a51062fd8650c6b47e473502fe6ac34f84ba9457a56471d077b0d3e3bc9b91c56032f)
(k 7 11 0x7da3e62cbc8589b878b97dc84779f62532f80cb42529326ddf150951c48e27dde2bc9f3b8af3593709cd4dfe91a5d364043487925469a9986ff0e661a470b1094a58b0f53cf44d90129887d4cff39986bf))))))
(br 98
(br 82
(br 121
(k 6 9 0x10113a4bd27190a385c7c9794546cff17f03a691a1270940d3b2512f30e3246460ca4d2819372fe120bf60cdc51c7e172d)
(k 7 10 0x4bc40586bf08d4a90140c4ebfd7e4ac95c0d0197c9487a7240dae46d0b40dde2fd0f35c96ce63e4d49ccb422a69918ef4de174d8090143c8321e81b5d1723e46d1f80a1e47d17296d781ca64aa306946827a56aea3696978ff40e9a4041dd3b0f13a2569346c2457c2e6a1296bc0c45d2f41c2452d2f1a653010358e46980c2e5ac1))
(br 148
(k 7 12 0x2d46d0859ae7a30cb5978b514e7330d7f1b2068590b418579365588353cf61e0a79ec3c9ec0daec124a26e8fa4cbf5a89e9b485a069d53bcc4256a2d49092aa78d84e8774ac8b08b35c0e7aa7799821e73709392b5cef122495af1f23e47ddf0b24a14f259b89ea85ae8fc3c49849c952d2c8913bca734c04538a78f819c911667a92ce492c05de4953d6bc0d468d)
(k 6 8 0x8589d42c6c2763287a16c114ef30c155842e3f1b23224e12f35389cc7c8fc3c23f593ca330126e6b9de1af1749c25468d)))
(br 90
(br 142
(br 81
(k 7 11 0xd71de6b8c455c6b2065f8f9037794e932a6b39de24f533bd671c94e59e1e072c127606cb17e8f92f7793b50d396b880c7c44bbd2610644b5d5ea524a1c63212529d1b1f22e12f2f4f4e29bc644953d97892a266eef848ef24a49e32425df4d025e8f1f9484bc7c84bbe7a718191f3be1669)
(br 95
(k 7 9 0x81c643fd0924f0392a9440ca18c89f349032068352b044654246559819031ae835283fcf6a942c418a53fd2f1934bcc3fd523fe3256425c8f5090321f35155496e2ff4ec648d9224b90143c93ac6a1bfc99a4f0345aa4eacb)
(br 74
(k 6 8 0x224c11e660c0c79982930bb26f2554b2c24aa93bec62bd0f15eff9b853a34e211fb18e303232ff42de669)
(br 151
(k 7 10 0x93246819268d12681a948f9f624e02202a581b04285066b88fa4e024ad1f81bcc2bc248e2973a87725d2620222e069746b2c28503458fb4987da4c7da7c2cb238cabd0609f5092681a0de620284c7c84a8492a6e77a027da4c50cef5290154c0d1e14240d528f2bc09efb3ba4d965d)
(k 6 8 0x24d0912629e47031271b08d4f9274994ec109f9392e6b89324f031268d2066953bcc46eae4246923681a352e4244891a3cd234bc0e3e25254c044e4ea46c0e8e2a453a349340e4ecb)))))
(br 138
(k 6 7 0xaf09bb5d5f0912b35e3228cbf84c6c5f88f9788ca032f26e778ef85d3546a519628c85146a532d7e20d4335d2b32e5f29)
(k 7 11 0x1e72f9b97e77c248488fc3d094e880c64979ae4bcea9ec2419719878cb14ea34c4d784a750227f190b94abfc8f8a365c3c51a624acef3588728c95cbd1e28daf0946cd40af32e1e84a747fa1e35e127b9a8a11ff4335e3214634afc40e9a4653b2f5290940d0f25481a123fd03a1a3e40daf3d21e81cbc32e1e84943212d781a8d1b29)))
(br 82
(br 142
(br 96
(k 7 11 0x35c458fb499dc55d1f5966e55e029b0af87a02233557d88199c4795a0c8f91f8186bcadf6126d71ae23ece8d1ae832b648ece40d678fd5c63cae026b10620c41926321062a87724d373742d3226caf26e8f9ae7da4d52951572be02818839b892c0c28f0338a6f016b88ba6c35c9e7d2ae8f8fa8c1ae9b3e8fb4046bcacfe28c7da027f9cc49ce7034790143d0b21280a5635c738cc0d06bf)
(br 95
(k 7 10 0x101152275fe23e9d84919424399aea92ae939ae9d81c9447d0354850d5635d07034e881a0c7d94281b0e5e30e36992568093b4ae12424249332d8c91f2074342c3b90639c652211e772068fa5cd7548d7232770a735e4b031124dc7d3af3202859099d9252169f21279a4b678f91f23f4304ed0cce6bc9606a3)
(k 6 9 0x2550140c47dfe8189340e5e9913b40d1ef31264254281840e564b5037784e95e5d7dcbd32404a140d2179881bbd46c3)))
(k 5 8 0x618e694afc0bac397861bfd1b4bd7e8f0bf948c38d8ef17f0f4065e991019b9de2157ea3))
(k 6 10 0x12aa94655e5d9723fd7ecb17e424778ef494855fca546810ef979253ec7da167fa151f5f92917f1d10e43d475fbec2ed0e116c35fbfd9699)))))
(br 128
(br 94
(br 90
(k 7 12 0x10942c84b2c10b53907258490b9c81cd25538ef51c2c51c75824d496c7c45c2d1d26a3e8a76bc25e73729284ab21af2d79a161821c4c1aca247dc263b1b079a54b19c85fbcccb30612ff1f65fa4a26a47c8335e16af11d3886ba874b44e16a760893a944751a971099aa3aa765838a6f1d13732e1e8989c98e3f3526e40e3f0b27292a3a47ccb26e8396d0d4729)
(br 95
(k 7 11 0x10b2d45409b3bcc529c8d0b1b048d7285968a54d61210ab98ab2c7fa6a12f3fd3742cd61246e5af312e4c996798834bd1b25af324e4552d77b2d4a3cc4689996c6d3e9118a47cc58d8c5948853149b8c58da64328850ae91aa8918f89162ca65a236998a892b151b23e24492a6a8562cde12a3)
(br 125
(k 6 12 0x4a50a2e5232d23a7f8163234bc5572103092e65ead0c54691557877c548a9098eab52e1162bc18d36629de9794cb44f9627fc550b1b11a1fe873dd7622aef4bb2c6b8a59484aa6c4aa363ac1)
(br 135
(k 7 11 0x15ead24a9ca8c96a4ac113612242cd616b91224dd394944de7292b154628d960ca7d35d832915a65bfc4bc5199642ce465c266a2e4a1bfe2a2e51b1534da5e226c58d8a565ca65a9708dc8c4c98255489b15472996856835e469b7ba447fb049191f31652a3928a1a5f214e4b91965692951a4451c2447e527fb066a8d)
(br 75
(k 7 10 0x2e50b35132214d79a98b210ad628cb3cc408855ccbe6b0914310aefa691b0fb3932cad2149928877a64b9aac5477946658ad9b8ef23e2c521a1ab41de9f234d6cb5c8a513689824a6e3e77a8c2154626c4be76ef52b2e522c490a5ecb35c7ba5eef0de4d9631d11f3bc3b9dea53152232d1347cef42ca6361dd1d44c44cd79ac248f8a56bc6de72d)
(k 6 9 0x3cc92a64cb0f74dab46b8995ca7c47c9b32dfebb02fa16529c889a872926b37132c59091f0a792cde12a30ff4387bbbc39b5d3e1329524a4a5099a99546c1))))))
(br 98
(br 142
(br 90
(k 6 9 0x53926f308dc4d2e49ab42bd2240d1e44d26c1126819252b44dd4655b0632244c1948519cc28e4a79a5f0384a348d825b23b0c0de6b1)
(br 96
(k 7 11 0x51a64478e6a50730d68f8c847c655a26e5723c1cdae858939bc65468d12663893568935483fd1b4a9d4a557bec2b6860afa18a98d9e64289946ab1562ac2473734a8e4e1568d0ab9e73f8f92d3493f47d373ba94e611f1f0e622e4677548a329ca514a8f2ae06bf)
(br 84
(k 6 9 0x28cad07797a369907b44c90c8e36ab0f2978af8dbec45923518997993b8d8a30ef1b0d747bcc3cd2546e463daa91b3cc2e91b91a64f2bf028c8f34afe4a51479a5f514c84ca5d5b19)
(k 7 11 0x7985f92e30a948d518af15646a8c0c2a52365e58a5d5b0911509ba4e368d11e4b5238dac54611aa32c5e625a53956c71231ce5a46e2aa34c8ab25a81a3481a5a478734db1c8aabc564ff7da462472f84a2a47d2f149588774cd1c589332396a5d5a791323cd4e57846d329712353a3546464969f6691f624297a272d4ba6451a5a8d5691b3cc4783b91b4bc8d32a50998192d34a8d7e91))))
(br 154
(br 86
(k 7 11 0x548b184994918af7d8979dcb12061e7911f214f21e49326e7fa16128d162122792c67212e42ce6c70fb25ea69b98e914c937294b184cb43fc738485595e7940ad431de61223ca6c7996e3e1ac5a92254a1c479364bbdc4b922245024e4425fe489cc97469e4ee153373fd262444896a3ca055f19)
(k 7 10 0x214a9156c10bf54982a509911e55ac52f5190f226ab2d5822d5e67d05fbcc164ab3eb054a215621563ea8c58a143cd7e252bf51a445187d55b05332d1321e49124c4b48b94892ca53784a154629c48a1226f0942a8c94a124254eb57983b926a528c498bf3baad828d))
(br 148
(k 7 11 0xab2fcb50858485fa9c84a8d222fc9c91f39838b5e06a317eab60828ce7092456a8d0b15a8af2c50a2fcb12d5e62143482cce56a212591a50a215228d0bf4e522a5518b117e2fd46914c8bf0ca3eaac1aea3c0c6924d4655a344bc77d2cbfab845c9c5f94645c0cca1ac35a3434a0c818e6bf48a95832d)
(k 7 11 0x1093692248d828d0ad047a6ea35a98ef396ac430460a651a132c10ab36932a98c86915e34a8c8cab45187956ac4439163dcab3e87bab522428559f44bab4f29924a08348c655a4dd3b4cbfe2a14625ca348c8cb10f336834a8c34ab485a652226434bcc4c8d30b60a965b4d))))
(br 90
(br 142
(br 88
(k 6 9 0xaf15f1b13e4ba5a25cd729cbaac28f31e06f31de424e2a38a3116a9939272a4296919c5528f23448e8e93a2d4ecb)
(br 82
(k 7 11 0x10981c942ecbc3b90392afc4947135854a3d0326e932e9035fbcc4791b51c29c8f38c9c4b8972b8714951f2f35a26234830e297041cbd2e1cc6340eae40e4e8f5fb2c40c731972714b49d034798f2f358c789881a4e8f10347a0c1c51e4dd1a1c459489cd7ec10ae4b9ae23d133bc47cdd26112d7579631124a51b4252e4ed27479c596a3)
(br 70
(k 7 11 0x11309f7998256cb42ec7fa46a91ce4a176790baa956855e469ba3e7f9cd827714628ce624a25f09b0c8c60d651e50d570305d7995a3ed13608609e52f44cb60bb1b0baf314725152ad24ec19ba4c39a363041cce3453fe321c4bf29ca33065228b631ff5146d52cb)
(k 6 10 0x27c63a6e93093b2d1e8d89724c1c4ad4ba3cc7979ac24d037988ca4e932bcacc0d82569e4a1982658c7799378dc4c40de640d8207345aa596bf))))
(br 154
(br 150
(k 7 13 0x58d250942a3c8110a57a1644cd794ce48ca125c8ef234a99734323e2928ca4452d133b95eb9a1c2c5193785cbd02ad0ca42cfa2acb942c6ba8689ca51ac125e46927588a52c49ca1281a9897a948d5c8a9a9431916b11194891360a3652cb1454dcc64598e4f8858588ca7c63c2d4a23345047ab633374a51af3)
(k 7 12 0xf332c0d784a14939298224de61acfb23248d2f8aa3d965d1025895e1732f12347ac5967d0a7849268f99621e11f5784a14559471f2468ca1ecb2b884a148c9099ba4ccb41a3432cd627709478b98f90f42c3dcaf48c644792f8f90b35ae46591f091f68fa262e4afa18af97c5502ad))
(br 148
(k 7 11 0x9332d032ec642ae6bc0e7b0b23240dae4be8685a9440dae12646cf765a068f35e3247ccb40e8654c8f9af0385a347994628d961461759655529575882ea04a53063210647a8c798af21546811e65190a0e582a5858a327e81bcccb08f9af037989320d4625e439635f65ce4294b25ca140e6a3ab8419aea33d8ab48b051b2d)
(k 6 8 0x13f2324e81cbc5788f35e070b14642a3e65a062144251e51c0e168d25e1f4ff6589393b8cbce5ab1))))
(br 86
(br 142
(br 125
(k 6 8 0x3fc1cd096088d54d1c4258224d521327957cdc40d152332d2068dc25622131b65a5c3ca328d83ccdd0328e8ccb686c7)
(k 7 10 0x2451b11ac14248fa2a792420d29123f0922a54a1297328ab485090b14bc54f220679304a891f32ebaa923f0946c8c4d89545448a94d2115296866955850d8e48aac4688f32caa77a5d3211a52962972ae132d0bb25c47d2ec706b9a86b52a465a51431ea257a5d5212e6b137799e48f91e55a6ea317623d1f4bac61231c40d4a8f11f9b9fe4acff47d271473747a3451aad8319))
(br 138
(k 7 11 0x3dc4b936939e52d085a1996ff1223c83ca5dde1e53654825cc796a6c638b94bbbc2ad8e20d5e1a46118e914bc654a4b425e13191461a52e790971e5de85588779a4650ab20d224ed2f1907b12f5330e32997fd3447a5e12f2d162798f83ca044be12b14289793eb931d5e25d961967912618743578a90438ed32791329165c65ff35)
(k 7 10 0xff4d43047fa454a4d47f8b931cff53d9cd6206913051f19065b06325c95209141bfc264ee538cbb3c8cd6304a906940d825490942c8d1e56454982848a928cae2a533238fa348189ba8d1e2449528e3eab)))
(br 142
(br 96
(k 7 11 0x93a068f26e730a327c6ba3d524de1223e9b9ccff06749cd73589332d468f8ca34479474dce650d1b26f217f98efb2867d8a78988f51aac48ccb479560a4a3d466911ecb9388d1fc1966d919468f5488312765a3c53aae06237473fd274dc9ba3c3ba5a7fa4e81d9c479224fc96a8b671c53746c7ca3bece6bf)
(br 101
(k 6 9 0x2a47f8af48953191098c95e971525786b4bbec24e8f36921038a3cdb094b87314f57206672523be36972a28da5b274882468dd5d1e7713e1c47346d1f27039d451e849558da5d52bf)
(k 7 11 0x152b11220e73b54afc23e81aa57f25242242c3488fb1138daad5212d11f2325ac397a369111e97a36a95fa6425e1225d5225a55bbd8612f09212a92442a454c264b1f11e4264b035fa8c84847a5d5242423c994bcb5862658e40c26e653fc40d674acda8f84a5c81a124de5a9108f4b87326e8f3b8656baa57ef3)))
(k 7 12 0x5cb2c106af0ef4ccb65e1332d10ab965cd42c52e5f8bf0f72c53b348b12fd0b1b4792f30cef26c6189b23d563dd1b5faa5320812691b42afd4625c77c6c2a4b3bbd2eb965d345597e3dcbf8d8fb1538c88f54afd96ff))))))
(br 94
(br 146
(br 95
(k 6 9 0x27d1f314d71364f8ff508d75a89b28442d064db5c2250621536c54ebcc4c66a2853623aa177b2c7798a2474521e91ca45098b1ba3879a3b2311a52e1662c3d4e13ac57b8a10574885741b166ea3)
(br 90
(k 5 8 0x146cb4c46b35c4f94e51a348989f6b91353887a9c59d073751c2c609964dd46ef)
(br 80
(k 7 11 0x40c2c5694632cbb1e69d10ea310e275ee275af6d4d8bb10ec128e1613aa362c8c518cb28cfe204ff0519bcc21dd769d4d8a36291f35e170f1fe3dde626cef658c53dc77b2d3a3fd0b3bd8221e41a4679d450b13a56c6953906c53bd4737)
(k 7 11 0x1364f94ef304eb5d3ec11825dab4539eeb3a3e29c839ba8c4d851a766a85894a5e9b2264bcc328e6f350a39bc2e626b8ad13a9ba8d8a2b489a3e9f07ba047bbfd0a3dc7faed5a47cd760a6ca70c59b839cdcf74d8c510b4093b6753a8d1b0f))))
(br 121
(k 7 10 0x1375fcd49b8d746cff4de3a0855fa758a3dc3c8d69726e3e8d66bad44ed0abf9acac27485cde5a274b509797c8d2d0973ea3625d7225f313153b0f0ca3c98a5a8b54684bd9c4bdbe5e26ca385cde6b13)
(br 101
(k 7 10 0x2276722f3123a4bc7e5a23e2966f1d09d91c55429b12e5f96a2ec972d442afcfa1623cc3cbf2d6622cf2d256bf2d4a5a6e97c3e264bc56cddf7352563fd6a0835a943150a3508a35ac766e29461a04b3cd45296a27543591375197f1d0bf9b95b8f93750ca65a1ef29099a5ebf4bc75f6ef)
(br 96
(k 6 9 0x113226275062854a9b1ae2966e2d6270b0a38b8a194bbc42c8d8f8d74dc9b7dc7489897a0c41b5c46c4e1e25eaf27ca714ed728e4be1e6b8af28ca79cc4c51bbd6b35)
(br 86
(k 7 10 0x32bbcc551c7428dde8ec549785da05432d0b996897cad139a8b146d2f6288aa6c4bb154247c8db1495a273546c8c97a368e86b94e1732f41cad139ac3c8e9264f95e26f1d26f234b85465735091926978dc765efb)
(k 7 14 0x1230a735d139ac3c948ef8a93751cd79abec18b495f95b46d364748e9229b9b90f4754e246bb18a9ac3c54e1e26c50c2c7ba2e12e8bad50f3e94eb3cd5033946e261179ace4508bf2853a12ebb14283409299ccb450a364186546e3a2d4a19ccdddea3))))))
(br 98
(br 142
(br 121
(k 6 11 0x13a7f8a792afc91a32d708363858a84936b94b538d729d7f2b11a22c56d52459dd425a8a9296a709b34ab4f2284419ae539a54631d3918e9ca85622845094a549dd7f37)
(br 96
(k 7 9 0x6ba2c7da4c46a6c639034ea0c5091b7dc846b853a84b59592f7d9ac0d28f20ca79b891a329ba35ae2aca511e6ba363ea311b399fe2249ba06a1558ab142559474b0ab3ba3e73067ab9af034688f4bd5711f5193c47aa47fa3e3fd1faba367325e28c8f29c83abc0d4abf)
(br 86
(k 7 12 0x8fa5847c7eb24f51f4dd1a790ab20cb51e4a19b847c7d3746a8c77a3e9b8fb3bd1f143374b88fa34a123e9b9e58eb116a1565a9a4515373096a8d51c94564690d22b6a1aca8d2109750ac66e2bdf71b12650841d64930d7234b89724d6a47c30cdc3ca5c8da44b5136c74688f26c4788f20e6ea32365496a9334820ca19ba8c81a469758847d3746a8cc71de7d91f3ee724ad3791a5d4b2f)
(k 7 11 0xbaa1979625fcdc5a8a72a4a125eb5358a507752a7481ad4a95fc94079318f73711e5a97e718f91f2b7377789ba86362464994b3726e11b3711a716b8714788d53c7c0baa19bbbe72156574559ba84b517e41a32a526e0e6698f89127542498a7246d781a364aa3))))
(br 88
(k 7 10 0x91a3e8f1de6baac91a2f370ef29d2d8f88d4b4a189ca44b62e31e4611e859aab44a49ccdd0687838c8c2166b3710f9ea5b296b89acdc91a6a971234192ec756cbc1cdae56a2e91810aa787cf65221ea325ca714e4b946d726e539aeaf9ac6c87a321aea312b42a06a39fea75a842cdc4e66e89b1e5af3)
(br 82
(br 121
(k 6 10 0x9694226c569828314b3b885b0507358ccdc7b9194b51a4f52d50cac968c131d431304f1cd039e889a6ec196881bfc81a3c2367681a5a73206a32a44b4ee81a764abf)
(br 86
(k 6 9 0x25e9728caf15646b049ba5677a2646d2f4b9067da44227399688318ea1146ab858af23e95a272d08fa8d1a55c964759)
(k 7 11 0x1ac95afc48cd6439ee06940d061dd3761a457f251234b68e878bf43e3644e720d6912ac2526940d22bf12d9b95e81a0e4aa313a20c9146a7a20d139692d8b92d26e96ce6162fc9d26e87895d75035fa3455ca14192b40d7e245f655ca91573987cf4489f69b839a06917793989cb65242d2f226ab12f3bafc899373bcee49a366ac1)))
(br 148
(k 7 11 0x2d45ab5c24630d1387a9d0b1b18e2fd135a82165681afc879ff3d44d4ef303bd2c8540d7e499364f420e47253fd4219c5fa268355b041172d4ddde21e6bcdcef0bf489ae87cf63e35cf34e4a9c3e261cc53a143bcd7ab8ef8f98c539236bc0e4aa3)
(k 6 9 0x304a316a48982ad1ae799821e4488779e4e73b569dc1944d9cc8f3fd5a246899871b1fe22e6ef35388dc94ef44c79a4a9d8419af25abcdd468515a9c93744d828d91b7f8a726e89ad5e693)))))
(br 90
(br 142
(br 88
(k 6 8 0xef26e23ca711f2f8f84e5433777a8c4b9fe3fd4e6b84ba866e95bcc7d8a722c9ba3d524dc9ba2c45d3755ce28f8c89ba0c9ba3ddecb)
(br 81
(k 6 8 0x29c9a8a185cdcd708f275966b8528d33d9bc64498cb0ce89097465968f528694dc85c94a746c7c4951b40c97a368b9159bb2d4a2ad1b12e8acdcd2ef)
(br 95
(k 6 8 0x3fce68187340d4b250c6418771a4e681b04296065089f26ea725cd2f31fe26e8f1378c93777a0c1c5528c88377a5d4acb)
(k 7 11 0x7991f659cc498cb9a90324d1a52a3d1b1224791a126fb8d92b11e2846953cdcd7799e4798f33d88c9523ca3d261acd7246252a99b92335a3e4a15e81bec57b5c81a3ce24acfb15e52cdc52d0395a6e7da3463a6f1941823297479d454a329324a8ca9427506458a94988aa06a522e9baa51e5d6588313a931033a88340cba40c6b52881a2aa549a3c4792e49835a3c9752b2ddf2f))))
(br 154
(br 150
(k 6 8 0x13797bbc9cc4c3bd131378acbd02ad25645dde21494ce626c112ba9a5e54c87cbd0228c9d23c215073758b2c9b8f731d3735e26f3)
(br 146
(k 7 11 0x19610a8f25ecb3aa5229c6b10a4ad768f10a57b5e7a28ccb10f2ed973135d3a29c51b2c919ac31cc442a3c1de9257b5d5a810cb2c89f4bd0b4a4d6296754a51e28c6b13779a568f9e8cb17e8f196479cd3aa514e5f8bf359231d495ca51e1cca348dae12935afd370b23587f9cd1e779d8591ac8f25689d2c1e6f741cdd268d)
(k 6 8 0xef28f131de9b92644cd757cbc5195e4dd131627d4f50b1b1de959f6898fb44e3624c95a266babe5ead095a747d4f52f5289d0ef5d937959f562cb)))
(br 148
(k 6 10 0x15340d2b979828dd7c8fc948d9961e635d462ecd747a364aa90a31e713968d71473723e6bc0e4b0b)
(k 7 11 0xf307307747c0d3a23f0f1469c9e7379ec2c3ce32305de30444ea69ba8cf385cb48c91f44e161829f7792f2fd13035a7e3e42e261072f77a8c898ff4be3277b2e2a4bc9f2344fc647b8835fbfc77847a0ca3b3a3e2fca3aac2c276ff4dd2f8c93785bce4b4d196978ef23c6b850a072f899198f8459432f77a8c91b2e9a3cca69964dde71926e79c2e5ab1))))
(br 86
(br 142
(br 88
(k 7 10 0x32cef1571f23e65943370d7468ff4d91ebb23e81831a3c7f5084fa0d969d08f9b88f23279a0e568f919779f6c72464ade624648d371f0f37fc647fbbe8a11f4ae469b3be2a4be6a26d1f3ec2a8db193bd4a97)
(br 82
(k 6 9 0x65a5c8d2844bbbc8f942658835798211a4dcbd8e5d23e918c131c978c8c732df66b11e2363e7789ba0d96a3)
(k 7 12 0x6b4b9567d9944192e20c7fa5cd719126918a94846baca841f691a5e061e6bb31d4226c7da0d5e790790f250d1c479072311f3c942ff2323eea265a289323e7da326b12ea39fe4bcf3919e4ea146a12ae4a4dc97a57233ee2a690c13a93726e8ca472b15ba39fe4ee6efb0c19e937979471f0ff3c946efa28ef3ed2d176519373ed2254982939a8bb246c71ac8f88fa06559ea8e4a8d)))
(k 7 11 0x6b2068f12230a468d22651aac6393e65a46a10c7508ab0a163a6c63a364614660a3457a8451aac55b1e1759117147234bd364bdde3dd2f2a624586ff8c877a26a185c5414aa1779f68c9190a550cde1632d1347d0b1034ecb63493744c9ba0d4220d971991ac45c9021026b23e3224d560839bced1a4b4ab0cb4b89141c648d996fb113559f6810fb428fb65ac62b35))
(br 82
(br 142
(br 101
(k 6 10 0x2a55f377d8c12bd425d0977d8ff8c9ac4de324ba8c26e9d8c9427dac424632274917789d244479f6a9464ef3b94e464a93be6e3ec58491389371f46420e568da769bbbd2ebf)
(k 7 10 0x4989750b0c6b2c40ee1de069d26ea992afc4ad3761850cdc5092f2b5884ed9c4e94e4bcac4adff1912b4b9193b943375fbcc418c3186972ae3e156c37789bc64ef10b92c7c778ef4bc0d7ea3041a8e6e4649ba32a19589b11a6b08f46a8e3e46c4d9072f28e639adf64a49b94e3bd2c3baa43fe327d9574663e73041c66ae53c0d7ec1))
(k 6 8 0x162a1162fb13ebf0a15897e284ab1229593ebf92a3c26f19419031064fa157ea312f27d7e3ed5244c95afc9bbee6a3ec4de5297afdde4dc9cbfe32cb))
(k 6 7 0x27cd75fc6c1aea1142bf51ca51d04de46a109f5f9236ba163626a91cbc5088327d7f5726a91d3596b1))))))))))))
(br 121
(br 122
(br 95
(br 88
(br 84
(br 136
(k 5 7 0x13390a13071454e93b8dc7c6390e46d1faa8435064748d39b5e473f27e8d91a197314ea3b0f)
(k 7 11 0x12107e9f49d90d954d0fd90a344de3a1d5fa26e4b91d479953a4353104e89946c34fdb2c8484a2686ca68e4b08d8e90d2748d4764220f2146d09109978879fd2c276420ca9d5350da8886d36133794a948090328f0f13a8dbf6624fc4367f331fa09d4cc34fdb2d1e4240d1b21b3f948853f49dd34a6a361323))
(br 90
(k 7 10 0x43431e7e26e371123a8690d40dfab49231fb598089b23efd5a6227921644c8dc2d0f9690b1e5518e84dc8c4dc6e234914d43e5a1ce36315692364688c248f95126e6bc34c654484c358e08f21e86712a28d3149b9f843da4a1a6e508c526c932d1591434d9bc260729)
(br 78
(br 126
(k 5 8 0x850a092c63976b225e472f12e235114c86725d731f0e647498c8eae40c7325d7a25c91c0e8337)
(br 133
(k 5 8 0x2e441cc72eca427e8197425a66b240e532d18e4453f09)
(k 7 12 0x1234449682cc969790a6488888a829790ae44fe230928288911485724461226f214a488c26da9b1074350f9884c9731f88812ce3592d31109727ce227e8226c9f11a9788ae4a3a66424fc3f96625cc6a0c8490c0e524bc90d1d23063329432920e4861f1184d0c2e529b088318e8f10333a6ca3a0e63937819fcba4851d2e490c248993f838a0c1d370e71f81ca4e351)))
(k 7 10 0x2461ccb988a34851322350b2d14a2270d4288148c20537115e90d2cc5554d91d9c2165291c0d1b09046c368e88859e8f0991bf451d32222b946843ed28d96894cb50a25d4710a444fa253474451b0784896a644690ab97eaec468c52365a2352d428a503fd34c2859f450b1422679a693f88a3612184732b25ca14ac92146e8f37095accbdfac7))))
(br 76
(br 98
(k 7 11 0xae9faa28cd27f0b40e6e15d33617358dcc45266b2d26e4ddfa25e9bbf4bb1d113a090f40e624743bbf52d80c8c42e6e1e496a14518795da749114eae8774291329d76c11ae9ba268fb36830d10740d3a41c32c0c5d94981a444de1a91a165a26f3f27f0744c0c39bda67e41d3796c349bc0d9b29)
(br 128
(k 7 11 0x26e9fc744a5114692f26a9f4ed149a89d8eb042372f4fd378e9294d427d2ed34e869a757a27f074dd471522a90a32d3b352ab2346c844e9728d9234b89fc6dae48ca28759ad563e26a506065d0a0a74b247c8e6efd282948a32949d2827f8182cc968d2949d4b89ac1d772d)
(br 78
(br 148
(k 6 8 0x1454b42350b96c3447e1a4de262f6972ce0f211a65d83b994d320f455484686b69c1c9bc2d9b3f25e25b1d25a570de8da189bcb61703)
(br 133
(k 6 10 0x20c4bd47a5a5a8dc9487a9c334ee9fa073727e4953187c44bd8fd4b61a4f90751d764fc9f2ce6ba6e869dd9a1ae9bd660741)
(k 7 11 0x9a9fb4124a96a4287a3423b215061a1419bc860614a2aa9f32e6b218392188ccca3ab211a3bd948984316c6387a7e6a28aa3c3d2d11a699527ea0737077879fa81a9e6251c90a1a81d0c4b5214b8a2a428d2e5764351366cd40eecd87b4e821947912e66d044fd527ec74a1aaa50e82c327e7ea8a90a349a91a55ca7549a67ea7e231f)))
(br 93
(k 7 11 0x12d24286a5b4710d96c1c2e50da0c7c51d56305314861a24acd19a4fd1b218383f8fd334ce53aac9f94f0d11ab98fd944368e222b917286a9c978f8cd0cd436234521b21839d410f3f668973365a4fc1465d4292266cb60f29)
(k 7 10 0x4b4a0c341dd03558c12a4cd86d94246060ef2d40c2066f3f66ca48691d6094723686b5d377e898c45414a59a752065061a4860e165988c186cde1648541122484fd4ba06435536528a564a2c45fa2228d3f45492f0d909d63e1a72112140d1a86aa652a7)))))
(br 94
(br 132
(k 6 9 0xd7147372364dcff0113542e1e4349ea866ea704bdaf252264de4a91cd6024bd3513e46c8d119992f26292c3c4d4bb3785a748d89128e46c5)
(k 7 11 0x284fd334b50c54899a5ad2452d037e99a2229723efd0e681ad54e05d259fc35a3e6b9c483a22d322225e3efd090c1c27e6a69c466644617694e840d414e922fd629e43f49113628c9735b360225d4e26c97222592426b13390c340df414882b9cc8199d1a18c8d4bc7d3ab9))
(br 82
(br 132
(k 7 11 0x51c1dd1f3726ec711e4b56659cc741cd701125838a8c1e524d5112cea1c966626b074cd3e26a94cdc4d666546530761892994b3a4a99cd5299790f25248cdcc785a7450a1a4361e4f5292530d9ba9c9e93b9686387348d3a7109d87b066a31d4b20e9bc0c86aa652c5)
(br 148
(k 7 10 0x85cfc46a1a41d134358a5a8469870d043b4d5226f3fa5c2c97835e4a8d9b85d23e979c6ab034ed442448534d4e124711a6c30e243503446768d4ec841253a44c31e7e204c39bc2e962a29d25e8fa6f0b14d48b16072d)
(k 7 10 0x2d48598a80b044b6022d423a91214ff2d8582490b40d8287cb58b491115391126b0160846a9e424444f88fc451b214eae40cb0341e6620e63cce2227e9bc7463a3686863d74ea34d3b118598a24226f25a8a349d031e5e9fd2ea290c7602a9)))
(br 97
(br 78
(k 7 10 0x2430743c92a42b915219ca725d7229d1b14f0f26f258490b41d0f14f0940cd4204e64b881819531d2069fa6a32d0da382160f3f2a3033a9092a30332c84aa30d40ca42e6822870b1525cc7e1e514a2a434728a90d0ca0ccc4088746cfe0f11)
(k 7 11 0x28ccd1293aaa419b1f4a87525e4d51134e3e0ef1f59e6e8d54c0434cfd5c9093f494b4d2a4a49bc244291f4bae51a252752661519aa53558fa1e32d0d9ba3552a714e13766ca5095184dd9b2950952c5))
(br 79
(br 136
(k 7 11 0x236a96bc043d8d70b21699c1cab89ad5d675389d29e170f1213f52a5a8bb4059a1a67e9cc874e89514eb5348a74048094e8d23629e1a1ed567510a46a7552234cd0f24a941035cfd9b5746aec46a9c5486766982750ea121a0a8a7346a75731f)
(k 7 10 0x43c839bc87c8c47e1a1764ec3d3f92a42b920223ec1538d310b87a5b094e90f1770721620ebb9095151602a90a720ebb909213f602b91724bd0743d3a41d4e43c92c1d770946cd42ecf25a8971a67e9cd3a0695da54b5a487513f7ea35531d))
(br 70
(k 7 12 0x10743d2120e9ba8e43cba316474110f4ec444889bd2cbb040ccd43839514866f034e90b25b074844cd43838819bc0d9b2919a1dc88a6b0f41c338cd1e4ef475dae41cd3a1473ba230f5d9434de070920218f47948a3a027f15187aec9d9a8a39fc3b98ebb27622a9)
(k 7 10 0x91236a910b4889133a36cd0e254883d46169d18a314f63149da085ca44c1274cd12d489034e84ecdd9b2985a044b4fd4a8fd20440ca53a142c50953b9d5531d0755485da859a216cd236a929c43e123caed2a5051d21e2d2cd2a509a3c2d3b11))))))))
(br 135
(br 83
(br 88
(k 5 6 0x1272228d11a8518a2151a4bc2447a1ab523a4c61aa9)
(br 94
(k 7 12 0x28cbb1424697618a85a849ba1a8d51c2423546a884d974b923e9990850c96129d09d598c38683f936891660fe89a0c4d5649d0b50b04a48954488b12a899c88d42e12b505dc853247e22436721747b204551a4494de40a36a2434304aa2cd3b3d222608c1a88bb90a731f9a89b972509673d09d1cd3e0de4fd14b959c7e4e26ea147c5ca36b385861d05514258a79)
(br 142
(k 6 9 0xc518631532a92b2c10a9898409825aaac408c19ea96c33cd442ac9bb0ca59ec84304795091356d3d1825188d3cc7e1a8d8c52ac5a982a530e6f39)
(br 136
(k 6 9 0x1865c9525a92169c7c859218fa3485854d745d9865993f218fa742ecb34e91f5a8951669d618812849511b2ead434ca25a8d33ca753e284b552855a3739242b94251b3d)
(k 7 13 0xc16198b0d2a23c8b330e129d09d156b30a94eb0cb990a722ecc52cc83a6ec384826e8fc85869d2d418a59da53a869e44362625c9f23ec390ae447e1b39a0a349c921468a309f11ab38fc853a27247e428d0bb3c9823058b0d11f57546928c5868939a71f90a7682992728593926e8dc267a48430cb39e98b09042cf48fce61ac123e84a766aa5)))))
(br 79
(br 93
(k 7 11 0x2f455a1a49d73414744f6862d6a247e175924e4855b47d134691f45d275e9132269d077ad99689c363a6f2be658b147686234971de3f2313a434ab0be848713ca757a16644e4e5cc7d3213d5ccfd2d28a90a750917265871176275146cd450c8bb2e7a1dc8f24260aac2a4793b9272fa74468974e87911a7766ae63f11)
(k 6 10 0x7f0b94e9273cb2c3b84aa44793357a17a774e84ea3d865051d4444e63a2c49d4cc4c668994ec944d89d46ae5671f07730cb98f8c12d4b13349d15b526af1b091274cd3bae5670b))
(k 7 12 0x173354691d4b562bb1594a82768b11505731f13226626235721328d4e9032cc479669d618a1a0ca38854088dd1c5cc7e22b358846aac5e91b211630d2731d1565cc44468435473910d9c9e57a58d44156894c9592acacc35632d111468cb2ad7a445630911a5e962136b10e2658775ca36221c48d166634ca757697)))
(br 107
(br 105
(k 7 10 0x44421a8f9489f23e16a513eab0fd539074354a0cd93a3c26aa09dd9b1f55b148e8cd88901217371015186f5390b4053f1b4c89cc2d112730d52b0424ea7102c547a3e10d49cf33d2753e4a429e530d4444a50f0b52ad44a94a8093a3150112a9090d9c99b1f4d844879334ef1f55844c7c85891a54cd80c6c112cd8fc3486a1649c86a02cd448cd4ca753ebd)
(br 90
(br 88
(k 7 13 0x41d0b2174910bac90ba4c741513c9c485acc348e891da48ed265b0121a81a1640e4e8393349c1ce172d52ca594b518b896b1d2b1471797881cb5518f8c549ca911a3898a4dd2354a8c334ba2a4cd91a6e7f2911b04d91f372e902216b3179e84ba972f081a6881176968f948a19692991c243c89b9f8799393d4352713f1b08354894c9c8faa5461535d252cd4dcfc94c264711)
(k 7 12 0x1272ce8ba354e45c2792966a058a8f222598cd8bc7c4e89ccf49d0f254c063a49d232a4a095f9ea9e229f12742e52548c710b94a225461a42e5a8723ea34483d8a346a5e49d4b40c8f85ca53a47c85a1d4ea503363686a6c8faad1206f4d89f3cd044fa7b094e893a7cacc7d4ebd))
(br 85
(k 7 10 0x93b1c3358b17054cce2e52d3749c28e3a58aa4839295062ecd62a3c1624eb362e244792c458b34518f24ca764e274b19689eac50191a7c484f27e84cbf54648490d0490af5222a2c50b159a5c2ce53274e95213b410794993abd1294c91a1e43ca1a99a0b1449d51a09594a65a132549f47190ac59b1f)
(k 7 12 0x4a51140494a028fa8d9ab113a66af42524ea02995990129c4ca757a11b88a1acd4242653a49c86a128d6391f41d0d66cb56297129275662746692f2946c4792983a1684b1d6213abd19a84ac44254ec59185190b52b04978c5274de47c4e4ff0b668a5bf50924e7ec854ebd0265371f23f296691f9684c9fe4212f339173f98ecd8594d84ac66ea1))))
(br 99
(br 105
(k 6 10 0x80880a7ca59fa5f2b11e5484251e954854e5584be1212984a548785a3d4b3710193a5ecb11e5494e2427f5589cc2d2948425a6b9485325a6b8586b62cbd4b07)
(br 90
(k 7 11 0x254cd035c2e2644d018e889c2d0188a7c8590b27e2606b468cb1acb306b468e28f4eca48388d5991e41e969bc2c94a3a96c065ea51163150622c9308b25e0e6b116cb22e83a12839791107988c9c5264f2d4f844693274bc978a0c051193d0c3f63a8ba1a849014ccafc5d2788cac42e92869498ea1225c49a0e5249c44a92155534b88c1c99a16476025361212685cb486d450994cdd1eb1)
(br 85
(k 6 9 0x1171822764227563070c113a5d0bab12128d41889b154f370b149d663342eac490a9e6e2224064249ca8cb5624459a7f83d7c9391d234b1090c9d3a58d060e9f)
(k 7 10 0x11abb294839274f88308d839ac44ace5e21280a66812951eb110212a89aed1a2270b3154a0beb31477ea132b1094a88d41c1c858aea0c9797893974854fc4d6211aa70c18594e62a942f89d424cd3f4853f886b34fd19b2929b0947ac66ea1))))
(br 131
(br 105
(k 6 10 0xa52e65f290ff0104a94c52cad3a13321203395e89d1dd731f08eaa4cd55851a956a4348d27455b357242488aa252a74cd61a3c21a8ecdd334ac4368a436731faca9608d5c88d61c7e42a7)
(br 85
(k 7 11 0x29c30566af9fc5888d20693a7642088af6427916b510991c6429d4b8772ce5b1f093aa2b15aa6e16a7954509a582c6035f969371295d98a58cb59a8f060c7e7217a4693b219988e9215ea44c1162b526a90a764e4048923a49ccd9aa748e847d274c97ccd9aaec93ac65a9f)
(k 7 10 0x23e47a3562c313a275014691f0ab0109d23e028d4c8cd21480a3562b30cd4c89358aec9489d42cc56184ea5c2c5294aa3d7618a85a3ca79ba844794b23e975e8b914546c045cc2d3e12db9911a5a3c498b988a7c27ce223d1a975d85ecbd96b5)))
(br 83
(br 143
(br 105
(k 6 9 0xc130c4694ab91fa4e61a2736730c5a9829f889e48588ead4b3b0e02951393f58a59d822648110288d9d86a310d12e54c451a21aa56084a51b014345054746c458721)
(k 7 10 0x5e9e43caec2a30d90a4444a2640d0d514f223444af444c445993561a66429d111434ba13e2643889314f2c112e0de8d4441bd12bd5d94549d3910d9e96249e275155ad45452140d3a1fd824e49d314a9153032730b50cdc60a063144cc35112bf13a290111b033067247450a3a9f112bd2264b9429927a4ea35fb23))
(k 6 10 0x7f0a15d8bb7e8b33f5221fc93a7d3a29690d6d136089d3066eab11e13a60cf53f232828e88d11a85a943f6124dd4ba8ac51e13349cf24f5515cd053eb5))
(k 7 11 0x2cd3a2e59a13b11908cd444b999c7c9e93a44c445731f5dad4658cd19a52d64991327eb0e3e083428ab66ace1625c2eb34cb588869571323a9a8b1ac8974cc7d772d0cd1fa975e9621ac4688d99b2c988a93344f666fd88c7d7723)))))))
(br 126
(br 88
(br 95
(br 127
(k 7 10 0xb2c850912e2f50346c74a0884ad4979e885254508fa9ead44e96a4bd568f110a3a166e2156528f112664eaa27bd065659446a7b4191c349b9729884c9735588c7ca29455466e34c29e065525e7a2e4629764ba849ea165e04bd145392f518fa363a2353d25e95a6e4deaea126e95b2d03a0859e7b1f4ae2319)
(br 136
(k 7 10 0x12b13141c4d0b085918852565701039a154e2e52e2149513312b3facad4548753cd16462e4869735712ba3c6c3aacf45087549733faa84ac6d43133b3cf486acf458cc7c44d1f1678cd0545918a2c7c4296a17c75a2c3425c9da2c66662b25650b0d9680fccb4e9d43a93f13c6327cb32fa14af84e98e54c66ce9fa5662f7)
(br 145
(k 7 12 0x147404226a112ebd40d3a8d84c52ebd40d72214a140d8f2f2328088cd94466ca730c68509631a5d420f631a5d7a274b5266852a486b1d9615ca709d8cccc478b586c042bb16073703e98b1918b314b50a0c74de336550839c257af70a781972808755542d4ce699ef5d29a46973571a67b92f451761553a4dd6a4bd46331f)
(k 7 12 0xf7131506368ea3337131476331f12d7b8b3a1acb2f48da15039b881cdc81b1e5e25429d0a4ac6423e6e53cf4b98f93f13a4a92e658975ea07374bc6292a08f9b9e490d544790e4bc64eb1f25d6417a96cae361526290932d6a4250b2b8684baf410e53b1e62cb21298a42a18985966e0eb59aac853112eaccb63f47))))
(br 99
(br 137
(k 6 9 0x4296a315428b16a50a0c5094742e22ab1265092f2f18a2caa19b8953165a7f06b4b9561117ba150629c6b27e9792d7ba0d6a9f)
(br 149
(k 7 11 0x47bdc3fdee8507fc65ee8d2229b92324e5ea3a5c53853c45654292a59612595eea10a132d113a90151d2a44501232f742b4c9792744484a32f74f8f77f99628e38bfd4e25e9327f113dd1eb5093afa5e4edfe24ca711d425268f5a89329da610d424967f21c9b9fea72461749549a3d42c5)
(k 7 11 0x48c96acc8ba46a714791b2c1a685314fe564acc5d2347cdc4b5662d416b1147cb44451f23a1927658b329c40d6a8f9bc045a90a939961425355981b149ba86b3c9d1709ba8646f74787b8b549a868f18ab397893a76c510a62acc7bb2dff19)))
(br 127
(br 140
(k 7 12 0x55aec42acc47d7669909434a15ab2c2a441a156614b8b91f93a74b56588fc5c65a3f275d841acc274852d682cb7ba3c5a956698855988323ed365a7c27b6d4251d5aa9c29c3a90ab39e84ad422156765445ee4f53b5144ed722cc85a2d941d68aa8c749d8b9b28c1d15395463a10b65599563e97)
(k 6 9 0x11d32d231092b9ee4251d539114250eb5085314ab9b87b94e43cad6a26c8bb2da632e470d16a598cb09510eb565ce64606b8ba5c4e53b65a7da71f))
(br 123
(k 7 11 0x9f10a255968f0cb1665062f1147a468d08cc35374292a62a844d917479862f4889d41378691f6596857cbf1f0be4bd7247d96328559a5c4344fc651f4788691f8889bd66328f65ad44353e9b8871fc9f10d438ff374d895c354e6591744448d11a2a5ca2a7ccb062ce4a2c650223449896855c94528a85254c539a9e3ed3)
(br 83
(k 7 11 0x12312e4fc6486a6eb510d4ad3ed32465095648c4a90a2368559c652e5651d435375a87904097e728d1d4950fe127393cb148891b988399e537222acc367229a9bcc488d1417cf3598c9191192793910279127192fd142af2b45cbe27d5572851114f6b2093aca044cd3b4deb2858c84285f49d651d9cad5a71f)
(k 6 8 0x4444cc856993d13a42cce32cb02fa4c88ccda72b03a95f88cf68a1ad6b131235a89d2e4b34b8bd5585650a4eb2da71f))))))
(br 94
(br 95
(br 123
(br 92
(k 4 4 0x12125488d14a391f1ae4725)
(k 7 11 0x4dca299b254acb4a221a486d14cda0a244366a51c7f93b3590892cdc9298b1b0a3429354b99b0da0935516229902b93f134e826485519414ec4e6e25b1347c15d67370ee505664fc96364b51b47c28cae29ca3348a33dcde1b5911342e6e214a3a5c85cdc27dae2256662d06367fd2489a1a4de42275019184ba84a2c8c244b3a5c858693b359590d4dc9b89f91bfc48ce651d594289fa5a764b09))
(br 143
(br 92
(k 6 10 0x8d244555368508d4b90142a9c0ce9b6683fe4298d55454444f8c7354ba24378d739831cd54555525428670e6a78184f9cc2b93e6b14524aa2634b8a8cd5e29d)
(br 164
(k 6 10 0x95284b512e489dc46eaa96885244b518aa19b9654c52d4d5e2a30850f63aa5d4e24442a8d8a7905d9b9fe9907fa5c7fa6ecd3b8a2b4e2289)
(k 7 11 0x4d49aa8b31444538a74ea024c5219b89ac049d788a31513366aa2c34ff0fe53bc44d6a2a2a76f29913e25ca7518c518a3abc52a0eaf14889525c3c546c51468883f92e4b444ea92a74f2435373c48692e2a2a378a9cc510a819e29d4c88192e27d9a611dc4bc451359)))
(br 128
(k 7 11 0x11346c8892d898336b35510a66d06373f12e1bdae214cd25c5059a4bb5e360c559d466914635a65e2554d71af250f1214d62aa9d6b9134bcd5732f0a32d63a1131daa89b13aab28c5587f519dc5968e919234ae6a9713a26ab926a992a88d84a9e1a20c225364bad44eaadae091a4a850ae9134895244858488540d32a3628991226692e89091449fc265099ac2d6737)
(k 7 11 0x21a84ad4959095abfc4851111a4fa6f097f959206b92ce7fa6f09928b2d1d235049b903538ee2652eff8684264a86cd427e125d6ba74a38b92629d13609e9127557476b83f15cb3d1c8488695e7e1645395651c34ee42425a249959cd66f0b0b34888da173122686d64a0a249911d3992d4950b094e91327e2b269265099294148cb3d1d0b86cdd46c5))))
(br 107
(br 105
(k 6 8 0xf73fcfc7b88d66c7d2f10d7b89d13ab98fa5c315019f91d0919c92f2103b9e446ae526cd8faac4a92f8589d24b2113a95112cd8f85663e950898fb360213695c35ee9f)
(k 7 11 0x43489086a7cd64ac044bd662cc9f8d844ebe9f86bdc8f9357b90147c84bdc954fa74848978d8338ff0b121335671f2caf712a7b8f78fa9c53b166ea106f4e91f08197bdd2e12f1f4bc113598f91f7b9bd3608e9cc7bacc7d4e12da4bdd010f26683cd054b7bc34aca129d4fad4316268b8274b589c04c59f82ea7489a4e88c2c13a489764f014f84bc4c49d3a4bc849c8894bcb419c5992a7949b363eab))
(br 123
(k 7 12 0x13f130ff9cc7c276264e63e4348693b1f28aacb0c45e3ecb0aa4dcbe4045f4fa5e51427537434bf598face5a972363161a918b2ace6ea123e20284cbd6647d9626c44d255254b3cacd3e13f595248b93e495ff0953ad421a9f9584bc359628c969429b2924ed37276b25c851ce511a2a5c3fd0d4da7e3ed3)
(br 127
(k 6 12 0x4e9965d95632c669dda64e52f336471f0c32ccd31e20d25cd549526c5c9ada7210d659b363e9713748e3e23af12d4c5436963c642a7)
(k 7 12 0x2a92e3b8f135c4c95ccc126f12deb3aae270b09d4b9494e444d655628c95564cd12a66a6ccb698a2c46462925ccd42557659d65e31f2826289ba26ab21af13f9254ac85c4d3e44c4b9e444e3aa11398e859c76b2b52725c8992e5398989513a971e44de3a4fad6b3230991a66a8e87910291d9d462731d8985ccd6422044b93a5a946315353cd44264691e6ca48d3e28c792563a5f0f275acbc63ea7)))))
(br 76
(br 136
(br 95
(k 7 11 0x26259c4c434b342c042a4858688580b5c43666ff24699890a5b1324699c6496a670d4292d4c52a10a4e94151ceb3109d8cccd23a2901075329476393b139abdc28ca727e8a0ea4ed16465242160210b674e8eb458c85da545397280a144b97629d0a9d10a35c4ea367729d525d8a74b9d6ab1f)
(k 7 12 0x5d847a5d66f7226c735c254d71ae9f80a2e7f821546978f846a9cb313a63847a857613e855996c173274cd3e49dfe8314e5d89d598c32ec4f9feb34289f24e8faecea977bc64284a711a50c4c8f7b87ba7ca72845153a978f820ca74f91f0103ad753f47850a7e26f763c8c8984f9019fc4d8e7f90b405ae0bb4ac663eab2563dd016b84e90aa719ac1146234b2a15ee66ae63ed3))
(br 142
(br 98
(k 7 11 0x1a67723269a6e9c83bb4e3e52dfea70539a4932866e1428f2ce5e12655c064e12a66cfc66bfd2f3bb1c51851cdd4229ca36985499a8f10244d273f2265199b1f55b5c2858e8fa6e236d712334943375192f25e8f90b9b9bc8fa5e46559237499b9749ba3f23059cbea2999318fbfceebf)
(br 143
(k 7 10 0xbb464d309d598a8a3576f112e3b813e8d33aed2a1e2bb66bfc789454e93727259bc6261e291aecc10f160b4d2aa71562acf14b94625cf14e869bc451cdd82d70a74a8f14e844a5481a75463fd370d30112a13b233fe8b194689d33440cf14e994559fe5559a40d3a789d43aa0244a54eebf)
(k 7 9 0xa709553b5c7f86b9fe92c0d3abf1198b8b3465fe24aff5f85fb1c46c5e26bb226143370f19f8931426f9bc4d8e18eab34c50cddae2921bd43375fc2c24e6e23cb397879938ee1dc40de269a3d2a4dc97c0c2ce5e9b9dd7e15695095789a6c10ee49acc8189d1e33f3bafdaf01)))
(br 154
(br 143
(br 95
(k 7 10 0x78a748509f2cd2e1945c935761dc5c96c3291a2daec2a8891f4329dd72f14ed44549555d8f14a937225013c4b9429312e5592a4aaaec5cbc53b251e210a54d542454e246b2f13b8bccdd5512e42c049bcc51a751314682ba254610a9b28cbb5c844a8c44ae5e2cd)
(k 7 10 0x9b0ff7b8ff4da7c8b9ee8f226275eea70d6539ee4e8499124eacca89135661abb96a5c2429746921234b9335ae29e46122d796aac5394628c6693a972ad7225ca32164fa1451a756611aff11a254d2a75dbc419ad75194e1ee7711a2148d9deaaa7618971562249d51b5c4288d90a9d72d3))
(k 7 9 0x7f97f2b17f0d0bf45e1a2fe26bb10d598bb919a60ef4925b1325b0d5fbdc25b136389f6b9e24dc5cb5da618e5ca368512f4de272d5fc2c598878692d8992334dee1a70b12d55c4dae2548d149899dc4dd13434ee44d23495465ca157f01))
(br 98
(k 7 11 0x146a108ba9da6f722e939ee1a47724e5e33513558a76988323c7ba9d1350b1c539461473731d423348ba9ca36991345c21b1766a3c8ba273f55b5c3de2e07766a861a1dc3b942f78cbfc5d92f46d3748d0a18ebb0c7898a38d83fb1e1acd508b9aba24b473fe931b26e548aecdc2e9eeff42c645cd0a46c42c8eae96c34eebf)
(br 66
(k 7 11 0x7ba9c45cf73fd4ec309f25e6f25ec78084b97c40a7c8cbfdeeb3097c4d8e2269f7b8b37faec4ae1a26ef78c880c6d19aa88dab2f71464351b3bd1e4a1254368e435259bc2c599af0127e20e6e284a2c351a4dd46f73782766f330d62073786c044e98e8dbde464cc8c94992bddfebf)
(br 58
(k 6 9 0x4964289a9c618b35dbfc86a2625f2512650c4e161667944e02c71568098242d66d71666984f94e47aed42f706d5084e91b332470113792c2e06bf)
(k 7 11 0x2ecf72fc5d8bb639ee4357f2d2025389ba9c8cc057f0308d539fe4058e1dca124dae5f90111724e26bb17624d66f71764cd0181afe8a6516529d8e80855942c73fd7631cbf01566f035fc045997ef70a72cd8e31c91a3dee545fe0aaa140d7ebb468c7156d713781afc2857ef70c725f035faed9a2ec5db1cf725e7bafc549665f9dc548c735cf75988f5da4c4bcff639ae4050b5fc0d3b25)))))))
(br 136
(br 85
(k 7 12 0x86a26a716627c59c752d6820d266c34b380cfe26c72668cbfc8992a256027fafc4f56a27c54afe162373f0a35a92a66c9e02d70a92ec9d4a89d262a93a88d27453b046b88d53ae451ad4cd6982a4ea4a9574eafc3283c912c13a92a5aa9e461465fa745193a6527229eceb51175d8bb2d54e45d3a950b52cd4e2eca4ad4c1438a727c9d4a8c12a49d5f9d6331f)
(br 97
(k 7 10 0xf70a727e2e2cdee09712e41a9e4ef77f89f0a6a55ee4ea5e3f1909f8f84e8694291b1f53b4c27499a354e12a46a9c54a74236852554e13f575153b198f84653a2e4d285119404d29523e2a4b999a35eebf)
(br 143
(k 7 12 0x2e4cb13ab311abb166172f76bad45c86b5d9961fef707d80c6c9d2e5669714255ca7469335a8a7334a125d972314e4e85a9a49223749508a2aa47f9578dd24ea29b3309d335733f19a13aa93ad1646262a2a66808952148d53d9ca1274869314e9498d943a2886cf5492deaf94eb3d1666758cafc668812349d292cd608a4a849d5f8f72730152439a9d6ad3)
(br 123
(k 7 12 0x1652d5071912e255422328f29d6abb05cd0e32b325a2e67e2e6369985cc8e020ea4c49d2e6cf230b90aa9db3cce32bf1275a8bf2d65a2d533698434b95acce32d70a1599762e4c718e599765c96c5d9729718e838c82fd7c8d28441b1e462049d2e493d246b92d63a0d6a131a5a361547d20c2a96d3a5cd7c1a65a51663570b61d5063d8891d49d98cfd7f13)
(k 6 10 0x5a8c12d5a60b5286bf135dc5c256bf53bfc13b19435967f97e34daf3324e6bc2c4ad135a90b1ad7e214951062b4cd658ad35a5c0ab1329cd629666cad1eb5938bf16ad32320cd35d04a75ac9daf01)))))
(br 142
(br 97
(k 6 9 0x17656c65ccd4f1914e62cac8584e92a814be02c70a153976232a123250a9d8aff08d276026282a4eec57fafc08d14681a2a9c4f94e97bfe3229da61527709d1fea78ca357f1f)
(br 85
(br 143
(k 7 10 0x44c690b59c974969e28ca045245dce59aff1176288946412c5510ece695d9233c45ace626a71a61a56a2a4c5102468d2b58989fb1546152930d3498d340b159ad709d2a4893b86ba8c448bb334a94a9dcd20ee6b84e9dcd798aa44e94e3ac651abf)
(k 7 13 0xa709553c6462c4c939272033f598484953352696c066e4dc498be25475224a93ba0262cfe26c72021dd8a21680869629dc858a90ee1de466962a866ebf17e2fe161a6954b493808a113f564ba45cde6909cb35428124e8b9139fa4d8ad708cafd762fc4dd2a5fc658aff))
(k 7 12 0x11309ac4d1abf14b89c5c8cbfc658ff5f8b51a65a97e9d6bccc45e262d4d32fdaf0b1132fc152934797f2f1972763878acc0cdaa9d49578b0446afcb56bc044b829d1a4baee4612eb32ec4ea8c16c7fa34975da56320d78ca74ff5a85b14e4ead456b2c4aa2e4e4955392ebb0aba8a40a259a28ccd37945146814bacde21194a94966b04565ae53ad5a61e22252a232ff27ef13a9dc4055214eff8ca357f1f)))
(br 70
(br 160
(br 97
(k 6 8 0x2167bc95014e4404f75999645cff5390d42d0123692bdd7ea9097acc8dafccb7b89125cbb0b2a9d4265bddff19)
(k 7 12 0x3fc3356af716a5fc2c5a97f0117e101495132aa75764351360a24809ee5d889cbcd75ace41febf8691335cbf85841c352521b137b865afe02a905fbfd33538c749c21d971717e65bfd7680889976598c16ba4c3fcc7b2a4aa17bc64898a15384fe270b6382d5132d24dae224bb21a89a3251e4aa110129e6f035f85088caccbf81a9c5faedfeab))
(br 97
(k 4 6 0xf12032d22ecb17296825c8553ae5a71f)
(k 7 11 0x212f72ec98a12a721301212898d7788f735da693091a9dfe7b8d33c5af3b1ee3de56898bf35e032d13d7f93d4ce2ecb0b59c898aa41a6421cc69a8a62b95f8097a8afd73011773991853ce5a619abb2a2b52a406966d4576658cd6bae5e31f13744d8e7f9ae216d72fd134065a1a45d8bf60cc4599ae21cd70ea90a02775faa429d135a8d366ce46b87706766b5d262fd762fc4f4be7953ae63eab)))
(k 7 12 0x23ecb23f2d2cc8fae4526262032b12d35c4d8e44ca4a14405ef2d599ae292b348e3eb5196405ae05b4a93abb19ab313d53a721a692b58fbc42cef7958a4b0480a56b56b83c4ad33692c10a79ca92b58fb4c45cd744d0b49889b1e5a3c45c895788b96bc2c2d5392e646968b503bd5d76952922ed2acd78a7e3eab12b699e24052b9699625c7b972274692922e6728553b4e3ec3)))))))
(br 134
(br 82
(br 95
(br 99
(br 123
(k 6 9 0x25a4c90a770cb4690a39a9c958c64a51110a39ac45c9969b9a47e29a94a350b37a3c4ad2d464e69f095cde7652d1923343889251cc853365a23d967b)
(br 133
(k 5 8 0xd7334ed2d25b4707b5c9114b6273f07725a329bc96a1d6626450b0556085accb4f737)
(k 7 14 0x771fc6b20665c743595613e6b65ccc3593e1fd56464f60d62ac7b9b9fc1ce6ed3107358f68d94a9c29c7f9ba7e26f094b60e214464f6a722242ae421e6ecb9984857294a128d196a9a3ac49f93f9487b9992da3894c0c4b466a86527f0968fc87304e6558f7330e63dd1e6e898912347b53b149b8fe0b5556233f0b181cdd524b58b01)))
(br 123
(br 140
(k 7 12 0x4a413a830f64f8eea79ac241dc4ea0c3ba9c759ad141ad4ea109b318ee1dd6628695d357212e7b182429cc609324850a6b53c7c4c9072d1454b68650d5d4b54599c4452d434dcc643cee5654d08d37d5e56cb)
(br 150
(k 7 10 0xb4c449a89d88a6492932428d328e9fc2e235910a24a42d967634cc5ac8b2c3e6b091115a93a274468fe9134e96125110913fa652e4dd5955c859a75d428bb9fcd30d64cd4b4fd43bb9ec214fec306f41c2d9b29)
(br 148
(k 7 12 0xabcac61ad227434996a9334c13290b2a28f996216ae7b5a85d0cbaec943bb042af3b166ba85468912d4850fecd305433726e9f83f936a132e8e32c2151a839dc3c19b110cd306a2a13f841a271132c58986510f658ad5521632b698b9a0d11166a1858ae94265c951115284a14a8b051b4b)
(k 7 11 0x4d495c94a28cd304a92d454a36a2304b5183459acdcb2a76216b2196c115746a166a13a5a90abd137a68699ab2c4693e29a8d9bcee4b092662d6971129a20c89b490b12ed30771a67665a22a9328349974d4451a2444ca5c853054321))))
(br 83
(br 96
(k 6 9 0x23e9bbc447de3354448fa06889a640c8585ae410a7b27e6a1dc87cf63b0910a3983595139c7d3e0e681cf42053a36922778e8aeaa31f4de17190ee2af5d958831069b81a1729)
(k 7 11 0x58c3b91f95c6c8ea6a5353551e36f1049a68c30ee7b42c24468998c88fc6de22844dd1a8cc0c20d1a8532e129109732ea227e362f4cb10f9e9361ac83a1f5740d1a8584ad450846ad439a459626e87d7488d149bc2485a3ef142b4c264cb23290a14f19589126555464f111f78c2c42a34ee21e851ac23f19429cd3e1bc418fe10a8346986431867305c933553c5198f9193148d839ae069d))
(br 133
(k 7 11 0x27f012e5194b42e68ef1242a889d4c921546028ca5a78a1c0caaac844ca22accb68ed71e2446424a47899a42d665a4b64a242f15cc1c3d92d35d1e27e2165a81ca4fe08527cb53f04e98329465070337896acc3c6b2968aec7c42cb6533f18216cca4a4546532509d2d8ff4d48c0d0e18af11e242a4478a3653499496a2a91299290a25b294cb344cad2ac959166818fe99789034b652264918ca74ef37)
(br 143
(br 92
(k 5 7 0x25cd311a51512a907ba895144ad4c116a30c4ba7e325152112e27ce75146a741ec4ea7e6af1)
(k 7 11 0x1351ec4cd640f699acc845469a42866b1461a7532234770eec560ca4548994887760842a342451a774e85d215631912144552264c524289ac89d19a30c8d4ed465325089264a990887d452d9495918a7b475e31304691127c358e68d8ca1c2a5864693e974eb2c3159a174857895f4488ec0c96a5c4dbc5329485a94d2751b5128a2d42769a8da8cdc54545ab9213d91d4854532d548ebc55301))
(br 128
(k 7 9 0x48d2b19688a57472475728e999dc51e5697083998f1234c513ea93587b206873f9294cc92d445ec8434bc494cb68ed720621c7725e8e0eec59992b2532d08549612215124caf45891a94909a6c0cff37)
(br 98
(k 7 9 0x1dc96a06d710e6b8a14a46b1e29691b3383866a8450bc52da3c94969af130870915e93c5198277a3881a3c30542872521d85d264c1419de662a434d645443bd1e4a60c24182cd5089d426060d2c196ca4ff37)
(br 88
(k 6 9 0x2129705d8185cc1e222328765a74968a140e9a232876591332e22b520651d3388996a925284909469212428da671122246ca5524a5338c8b94649bc242e6233326e83ca5a685)
(k 7 11 0x1fccb2327703fcde064dd0751d961ae839ac9b9fe764dd0735c1fe6e839af039287f1963bd1e1e8d28e51d2ec32068899632d11b386b9114660e8332e761128490354a1cd71299b9fe779293735e3a0b631a5d8635c39c1d3f33)))))))))
(br 99
(br 127
(k 5 6 0x252cb29c65846ac54f2312958865cadef19266223335889dbdd96d3)
(br 79
(k 6 8 0x12b10b78c4c1ade269b5c5899a1ad961e31385c5c2c52e4644fe42f185c1c2132d5a8445728f266d70dea78c895b5da6f7)
(br 71
(k 7 11 0x4dc62a348b9194a429b4c31542789a7599bc2c5483dcdd3a4289d196a92164610b194b52e27285509174fc8ca2280d7c94a23075aac42c65a3154223b01152b15a9e2cd0a9a89374654210b2d29a4293388c656a4dc1ae7f07111359973312946cada6f7)
(k 7 10 0x29c6b3346b88b6592126e286871953bdc5994e24289cdd1741de22122167307698d71e3010f162a02cd14222242a9cd769ac40d6a769bdebe7f159898499dc42ace6e2424b59ab325b1355841e172110755b3485c4de235da606b8599a1adef070f1499571322640489b15e266accdf3f))))
(br 107
(br 79
(k 7 9 0xa980b051b2312d888a72c672b519a2c4f7548449531f9084191f53b041c4657baf416c855aac672d32162d56213d2c56aa716a2752eb98f92b26a88ccdef1919a2a489ae602272cd4d42756a0e29d5cd663ef1)
(br 143
(k 7 12 0x60a6ca3060952f728ea31912d5e972970b34893a4b9215486508762c8d554b59aab0cd4d8449622da6cb3232a34391911927d4443963395388d0a79ea267b9ec4ec744dac52eb513949536112cd4e44a65a9b3f89ca42b94b87bd447b963394854ed313b18acd0a36289d34d727bac89fc4c4ca7244b363af1)
(k 7 10 0x156c5096a6d6a69ac422cc529cba25b014f4d666896a3246a2dee6f162225394a466b1445d3f94b04bd699374fcc115934b15e27f081a747baa4f15c869ced030ab66cb45199af16290b2c458a162c65a852668b9337b8f72c67f1123a4b56285c0d6a8f)))
(br 123
(br 105
(k 7 10 0x1fd1f0fe172ff4b84d5829f9589783a0c59d3e1fe871422c65a7f9b8a125c38a4a9f8fa6c21499c46321a58a42c695ca3c9ba562569f43eae4a5212435b4ae7613f3341e2224cada56730c38c9ae3ea72769b88c8f646c7d2e1cd0f1bc8d2c54e52c8cccc8d2e51ecb)
(br 101
(k 7 9 0x304b1234234c34bcb4212877f88d378a59630947ad421c2d54e6f0c38ba56978f83093a8d16ab116a2d4dea77f8b911f4ad333dad42a506b147c64468d25887b25213d178cb0c1ecc3ac907949843da752e0f630cdf1927294a354f0f)
(k 7 11 0x4a4650c5b29624fcb47f8a92b63fe86854789d4fc64539fe2a51e4f91614b94a72912a414f190a7abc266a52e528587a344289f2527f66a8420c6b4290e4450b4790929a8888342c653eb50ee598855385493a96a7d0620c8fa9e1e2a31f0429d63f1910f96a0c0f71f8ca9d2e494831069711960a9d42c3)))
(br 83
(br 135
(k 5 8 0x32cb28d32363a34c8d30e532115947469ca6425d1a6870a132e12272d34286592942b4d6ab1)
(k 7 13 0x13b192d43fb4c32d3e8713f131a632d6ab11a6a58d35887f27e43071224853a608c150885a1cb15a84a6a2b5274c19182b3515a93a60a1cb1276a69822ad3a4bc863244d21789394649cd7c398c1279671735f35c841ad0a13e735aac5a71f037a74978c852d1a4fad50e1425d48c3049d25e3f199084651684ad562ff))
(br 127
(k 6 9 0x5aa1d21041a1e32b116a50862ca61ecd043d1ab121e50b351e11e41ac52ec3049ad59a4053e13a8d13b192d50e45c8ca7c5aa328758b2c41d9a32d3e1218fac52e2c50712958b2d0ed3)
(k 7 10 0x66b2c6584650a99b2da6b1096a7ef159c2c96858b2e3278858b2da71f1a632e2e8f866b2c41ac52f0f0cd4e82764266b2e3e23ed3588f113a8d16266ca4669731f116466a2969e30b13f4dd8a12e8512e9d5887114278b159ac3049b150b24a5cc7d4625b294459ad34782c632cb09765c7c8c9e20d25cbc51959c2d3f07)))))))
(br 94
(br 95
(br 132
(br 98
(k 5 9 0x911869d08ea0d3a24a69488a5a8f2546a8c61936276f711348d25b298747519372754e85)
(k 7 12 0x51c8d23a9b10a20f4b92cd40d281a356a4d495bfc9ac3d0a1fe8508d4284766e9b92a6a9d11ab599a9c26e91d356a0a7a3a344fb4d0ab1091274ba1256a13ad707f489464ecde4a24a9b34c48d2b7f88d9bcd50b0112ea692d5a84e9766a29aacc852d2869b84f94f6795cd50a13a7308d5393f4b14b9a89da694bb287f34c9baca164af7))
(br 92
(k 7 10 0x40d3510b29e966b8d711aa781c9412e8da3925264918de85a089b0ead31ee8fa3432d1a699e6234508d4e8ea2449d9289d25ca71470b0f7889fe9b42c844e89bc042ba74a0bdd36282f728c18c6f2568f95e829d698518f74fd2d5126e6b9ee28e8f411ae9b8a3a3d5616cd069a149987726e3f354e8855383ba3f3526aa3a1616f1)
(br 76
(k 7 13 0x31458a5c58a0228298ab2c551a42851ee26b2d8098a91147988c5ac93156642234a0b147fa6a888bec3146889568a4d462d644f98685da43deb250d0b908772223bcccf7a2a169617d4348418c6b12d1b4528b51059e8b33b4863156a3354b94528685c841554e4b81bcaaa751d46069d15126d3542d4e12e51cd60242c488ab354ebc48589b7b91f3dc7f42d3acd)
(br 68
(k 7 9 0x9f18a5664a9113653ad44d93ecd12252ca595131607594e8859ef252035966974698a737827e0e7bcb62234cc52230b09f25da64dd474dc0485936a7b489f274539fc8f82bcfe027ba6c8f9257ba02d3316b285)
(k 7 11 0xa325c50b34b51e2495ee28d8a91051bdca79a91b40496bdd36405a61e2a362a143f8cb4689f69890a4a88a354e34c5d484a0c944968a66c45ee2434352cf74fd4724b3785885a972521426ea3398a728d0b41628f70f628258a74ba519fc32e3e495eed30854e9222444dde28551b16b279)))))
(br 107
(br 105
(k 7 9 0x4e4be2749366cfc4889366c7c2671722f5f3fa7e33466963398fa6c2575f589ee5653913942ae63e9714b8599a106852d5622c45899b019f82d48558ce42167244b363e0c6445254dccc4d5259c95b26eb31f0be38a4a9acadee9f)
(k 7 10 0x6093a9f02ce5a8546866c7d3625a4b63f1323e44d1f4fbdc47d3ecd9aa5c4fd1f42d2214b629e44fc253a27c9b09d2463e7166aac23466962379c55647d2e159a888d9cc7d4e0b1336731f23e669ee6f4d84dd64539633926a91c253eb5))
(br 83
(br 135
(br 98
(k 5 8 0xbb1ce82790399e5335116261ce4f1037a35462c4c342837a14619753b09)
(k 7 12 0x1e4c12149d1e29cad43c9825a87928cf79c82a9e5e3350f739909304d24252127a793dcaa3c420d46991024c9e43dcb10dea3a2994596127893a750f24ec96a23049d4243d93d2a8d2790f634986a327284bde6a7f2a2848859089f1c4992622a8d2cb2ecf24e43fc24275326f17c424966930d46424852d56209d2d4df41213357ba344b8b15a91d23446a865727d769b))
(k 7 12 0x234c51124ea4644de21e4855aa7c609099b8a306962c4de27f1565a92b28c85c85e30716af70399e53a1e58212e42c849d142c19b8a32b25cd44c1918a8d6451a6f395a84b96b5148442abe4b9214c89912e69ac9726b1454c8d25ca8ca2935476721fc38cd4c5ac9727978c7c52d213c9627b83cd44c1425219194b2c4a5bdd6aff))
(br 79
(br 123
(k 6 8 0x2ccbb0ee4d4be57d1105fafcd5669713642566b508d4d4ee4d5361fcff24a57e273559c3c9c8318e739ad93926a56cad36d3)
(br 131
(k 5 8 0x2759b3506b2e6862ec9d27278b366b1f0cd272a599b1155911107395a85ca4c20d9aa5cd5e30b)
(k 7 11 0x19648d3514644ccb494f3513baec4e5595d8cd699230b94ecd52f1f1a634d9a47cd34bbfc1233ca3488b4d961061e48565b4d625453514b48ea31303ca36a225d0f9ab2d764b545197390de5a8935665a918918e2bb78d444e5662249d55865a7646968b978cd492858ce596d38f852d6669a4c335e28989caacd38fcd61717)))
(br 75
(br 127
(k 5 7 0x334b13dc7bc3c59936bb13a6688342b0c8489cc7d0ad3)
(br 135
(k 7 9 0x3347930c2e45cb2cf21334166a744183a90b4759ac44c935147ada6cbe234378ae9b4d626265093343d8b3469e596bb081599964855110b3909d4c840accb942d051a2725050a811966f4d8c3132265094691334acc34834accfe46b2e6af7)
(k 6 9 0x57cd3589fc659a632c4d434a165ab33fbdc9089a9e49d788cb9682b68b591633932ca2ae5a654459cdc4e6824e66a54430eb735accb4ac880962859c85068a855cb4def1f)))
(k 6 8 0x57cc54dc274cd92b2c19a9d24aa11472973584a728d59c3c284ad49939518853342868258ce536d3))))))
(br 88
(br 90
(br 136
(br 105
(k 6 10 0x83996c7010f5b2fcfd464db5c3495f4767210a5f12673a2a9c8b93653919276a927aa0b352d23a668852b63f3ece5ae9f0f79da56998a2aa60220e8fd154e1ef4b13643ccd96bf)
(k 7 13 0x4b5ae791ae8914e13e796bce431c1565f23ca73cb5e728d1ee948ff27e96b1e734308f6388f11f9c95796a7dae4a4accb57f0b0d73dd3e266d745d073dd1e4adfe4fd1b097aebde3e20e9f272ff18f3f252f7a591713e47b1c9fb5e4631cd71a447c6cf727610f4731e7e8dd157ea918e6b9332fc96b5c51666f74184bc1eb61ee6947483a3e7bd154e5148ba3cbf28a45a9c99b1c50e5a99bdd9719))
(br 156
(k 7 11 0x39851d651d49b4c8991f538d365c5c6999634d26a3c1c47a2669856d02855381cd0225a9d970f07d4993710b47cfc9627e9ba3d1ac727e14e5592f1fa3853c0c539a68540b5c52c978398e10f0747da645ca5a6e4761ea711ac721d96ff)
(br 132
(k 6 9 0x14ead9970f136ff13d4ed4b69c74968c735cff8187fa9c7fa3d967112e5391e2357e27c47bdc539970f27abf35eb28513e13381846cdd26c735c8b9eecb4789b94f3b40c25a849b90291b2d7f4d)
(br 148
(k 7 11 0x7f91f4b43c7b8c709b81b5e7e4dc3e8d2f70a942cfd7e17f3f8f8bf32c53b4e1e14ec72fc5fb4c3dd36548c769b2dff5d11e518ff23d260d2491c67617f3f3dccd8f83888f54dfc8d65d44668e232c9723cc72fd0b2d)
(k 7 14 0xd31a6490d38fa06711a625926852c204f97f5742a066587934e3f230f62d99646bfc95a3ea694542a4e82a923e31cd74b46bc0c559a69e86951c7c47b2ce21ae4b1a6629a46998a7910f25aa50a23cbf47c428a38f9e6035911f918f757434d45fe25b173dd0f1031fac8a714ecb35e3a11b4528a9e90f25d650a35d1741c9f26ebf0cb24e56f7049c6ea22fc9729c5f8be184a3539968127693a2c7e9b19)))))
(br 98
(br 102
(k 6 7 0x2cc698b37fa1c285864a50755a3c4fe5a25a1e682878f842a3ea323e3fa4da6d712626e7f069194619ba3d42c7)
(k 7 11 0x34b5c8191ac71a61a7596b97e2328d6390f35cc70aca8dae2b31f53b4e728511e43d4e2468f4fdae0ba499fcff1422b2a742afda611b2d11f0308f9b91a931fe5f8aca466147a858f0908545d8e7b8856b9fe30c21506a78788f0b341d3749b1cd7558ff31c8fa9da617425a651f1321459b9951f030877fa157ea9))
(br 66
(br 102
(k 6 8 0x88a5c7b90731cf7509293dd2d4b9fc63c2c32d0e47c4e62294c1d2e1598bb2d3e4fca0a731f1414e63e9708920eb29ca7daed3)
(br 86
(k 6 8 0x1e50b34c29d1a69ae41e4c625c9f69820d1f1112e6b9653cd665a25c8fa4d2311a2e682ff90c647b9fe8791a35cf727d0f3fe321fcff27da709)
(k 7 14 0x4447f98e6b863c8d1e8d43c4fb4c4c51a88afc34eb234c7d949110939da23652cb598ccb45091aa6919b28992cb1921e5faa4fa0bec711f2caff8ca5c4bafd73210b94690f1fe31c8788afd520c32ee0e878bb7ba3c9f11a4f9fec708f618b91377ba3e5f59a5c9191f889febf8c82fcf31918e21d7ea917eb969d1425e0e0fe47cb5197b8b30fecb87891a33657f9ae5654d0fe91d941076546bfd7f09)))
(br 58
(br 102
(k 6 10 0x35c6188f25d6623c9f65c3c15a4cd053e0b6714b91e31e06136d70b3639af4188aac26c9f0e2978f84f92f1f12f0727ea0b5e2227d96d3)
(br 78
(k 7 13 0x35c8caa29717e7d13eb918e5f8ab34cbf908bb136bf23ed31ee6397e5ba2c44838ff4391f23c2ce6eff0e241c3d2e48d37639196b89913337136b91724de324cd157f0308f9488717e5da3c2fa5e3284a845f98e17e63a52b920e63c7440e6e1fd8e0febf34e0e07f83a46a3afc9f879197fd96a22850f8488f27c23d8f230f74793f0f13ed31725488f2a47f4c87ba663231c99c1cf788afe8acb)
(k 5 7 0x11934d5521e69dd4888975d98e69d14698d34652e6d0c74dd42246c73fe0614e4fb4d9709)))
(br 102
(k 6 9 0x88a5c94a7230a222aea27f12650c2c25c9f35c8f558b323c47b2e1ea90cb438ff111a28719c8d71f4b8cb4f9295653b12f1f27294a4daed3)
(k 7 12 0x991a65d94620688d152e46559969e45191d4b93b43d1a6985d9a693284cbaac2459529a89194a65a184a9ac83fca441c6443d9688aa4fa31c49b5d0f14241cc735d2631d9751142888c765c863a18e6ba4ca121e5fb2e1248c16d1a34eb223cbf5482fbfe331f16612c8f838b37f8ff638a92657f031561173dcbeb331e3269a4c23c7f87825aa57e699512a447c651acb0bf17f3b548f72771f8cc468a9d))))))
(br 76
(br 98
(br 95
(br 102
(k 6 10 0x1dc50c743b982296a1a7e9bc0ed228d510eec1508851dcaba8e1be6ea396ca49da5a8f86392d4225a8fb5d462768fc946195651cdc96a0cef41)
(br 84
(k 6 11 0x4a431ebaa2d04518871ec4b2169b966a3348267674de835d2828cd14918f68c937a0a3b513bcec3f8f62ccde23b5d54430e32a0d14ef1f06930ea21dc8cd163b03)
(k 7 11 0x103262acaec1bd665d83d9862715c7ba6e6f51a142582597c571dc6f51a4423b3b3b84396d764a5414c451a164dd8759091a8eca10f4146987454283b8de911222451a29d87510d729c77a8c76069d26ea387b1de3e23a774b4a1a5853a8576232b314e775a41768d1a6ae12234da69611b3b262a1aeca421d660deb3468913bd050a29d37244429a40eea7a8c7606c1)))
(br 135
(k 6 8 0x17666a3c2851e0d242885a0a1d6647d351fd86f711a50941474f223eb389842a34c311f59987417b90310e474deb330d46a7)
(k 7 11 0x146d7226c71ee2cd8e08f3fdeeb31aea39b87f9518ea7437a454e10e8bb1c53946d73dc29d8e7bbfd071908f66866a3ca75d8969e4c109ba3e825db358ea1096cfd8e23b3f839fe6b81e4bec7152d78992d47d4641c0df2d839063bb1c0bf419f88f0d33f968931bc778fb5d9aab)))
(br 102
(br 133
(k 7 11 0x1eebb26ec718ef11118393f0ee88c1d8e47daeab23a28f412e89d888a3aec3ca5a7b9fc9d228a5c444de06639ef412a91147c5d93a16c691dcfe4525a8f8b4d2e22559a84e974ac877a38df6510237ca451cd435cf7276821fe9711428792221de3e9ad0447eca47e6af1106818b98fd54eabf)
(br 93
(k 6 10 0x47d0720e8fafc63a0e31c9738d0c8b90f7b847e82f75fa6c23c9f65830c9f8fcb4479970f4b90723d5632c4b93f1f788899731f1ee8f96c889465ca14a09364fb2d7f35)
(k 7 12 0x30ccb35c6bbc44460e6baac88a6a1dc2a8eb1154afc5c90f548c735c899ae935583b9467f0eaa95fca413a21f413c4ea97569726b89761894a829aa4a1de6ea3136b90fe54a757f1f1422b4b919641b0e1e1fc889415ca6c4a5414dc9d92827597354dc4e8831de6f413aaa57ef7)))
(br 78
(br 95
(br 154
(k 7 12 0x11b4528b6926220d72c11963ca5a16c770aacba8a5c214cbb48cba88f747c8f996630874286b18c59cd631a1d968da28cb44e5abb21e23a3e9dc87b2ea251d3340444ca73ba231fa2aa4a8a8a2356909f236af45428f7085cc4bf691ef458888d27c4393f6911a4f9862ecf731d1431d459626f0b1ae7b8cb8390b9b97d5196d2c0c6b94290b3b90f658912e63ef1)
(br 66
(br 136
(k 6 10 0x13f51c2350b98a5b4b0c350d0ba5c9461a021728d30e8e8f9474fe175514b99892a5b4b50dee50e3e4cc15c8785c852da3843c2c98aa47f9fd945949f30d52266f747e321722fd7c8fd0c8fc651b45)
(k 7 9 0x47e423dd1f31c641f4eea928eac9724083e9736537c2caea5a2e68e2e4219548fd1cde26f3351c5cc7e46554a3a668f93347c6e4cd1f21d15fe8d23230d521be1610f2310eff09ba7e6f3febb312e51b29))
(br 146
(k 7 10 0x11f0875db2c948de475299191d2669bca5ff031412669fc76067f252888318d6cb5d84a541a8bfd118184454f0323af13fd0c96a224451f5da070b1eea39fe8f8919ff412a2258ef1d09647cef59818c3658870f74195622a9)
(k 7 11 0x85d64ff4445491f4dc88cfe167703bc7552cb099a3f038c91f54836b2c819bc99a3f231032abfd1a1948c91440cd632a362215232d1a47e32558ed148590b2ab299b8831ad4e2e46392e5cc0c4bc44b625c1ff514693785c0c1fe16f123a3eaa4ee474551f45ca528e887aa4bb23e94a3a91c0ecb5111f8ebc4246b98188d5d9528e87bc64a988d159675))))
(br 123
(k 7 10 0x47c9f9a8af97d1ab32ec23f2150c4fd2eca20d2d9a87fcdc5da4c25d665dc7c235fecb0c12cd1a2cd2e5dcd4a596750d334191746d3347d2f11a2c6412d1a11f9a96d3e12f1f61825d664796c59829a354e855d88d28e2a6b2a2a4b4115a549691dcf21dc5492d2e4b54546cd5970f)
(br 81
(k 5 7 0x45c4448585c1c8790a3bc7c1bd2326af18f8851671f2330387a9c60972d7)
(br 137
(k 6 9 0x1233c43c50b1e24d65a88aed3f1713e1764985d97e22ab9fb1c4292942e5a172972a2f18fb5c0b625c7d2e538948f2976589727d770f)
(k 7 12 0x10735e16b3232548ff559118089faae16c710f4b8cb63865a7c8f25e0e13ecb4454ebb047d2e78ab59625c41aa58e25cf143d860bf0732c4d63ef111e2a54f0f111539968d5da1c1be327881fd571f23e65a3a88a7c4f83ad65452e63e978388ea222ec1c2a4bb55cfd8e12e55b1c8ca16b31064bae5ae26e0ef418fa22ab06f27c872ac978fc65fe05d53acc53b2c4b8cb10f0353aee1f21)))))
(k 7 11 0x25c63c2c47d5143d5240c9332de2a723e2972d3c60e87846a1c87c4ea2bb12e5d92254bdc7892d13f3f8ee65bc58e485fe7bc043fe061b4c74b89712e539e57614ebb2261968d3c87985b1de22ec5393ecb18e8fa0631cee49a23210cb78a1f133dd5275))))
(br 97
(br 136
(k 7 13 0xab0a120def19090c7d4e296a77bb4c51a4221d5245cf709f5592f079689f41cff12f1f1fe8fbde3222f2b08f9fc1c4b921538a77bc7da621d2d10e908b94668a29d422968906b538f73f90ea90d6b992851667073dd3f173472fa3483899a3f19a2a057e9d14223ea95589d13aa95f8bf41c5fbdda6cd)
(br 70
(br 98
(k 6 7 0x859aa8c871fe47d0e2329cc7d46a709d598246731f53bdc518a38dea34888ca12a140d3a4a414eff94c250abf)
(k 7 12 0x10731c3bc0483aec485525450981996a714532d2d8c90729e12f717e21cbf83921638b917325197457b8a140c32dee5faa45fae68e085538d7210b98fbdc2a5039290abf7f840d4ea314e8fa0665afc206a725d7eff8e8839ee43d3741e5a81a3e6f23e25ca732e1e24acb2157f470cb7b8cb49490a1281a157eff94821566f7212bf1529487b97f458c8bf5cc7c2a57e464a97bb2e6a9d))
(br 64
(k 7 11 0x142a31962ee5b350912163247da6f714640ca132d7e10b5fc96520b6f72fc12ef72fe5a4b42fca751d16331f12e5fb2e6a9d11234d259493912947e1e2260e5f89d2b5ef2d15a4eb2e6acd15620642afd3a0858ca744ec0d4e17e9d0bf94b3542c5)
(k 6 12 0x9d538a190848942a9206659529d5f84ba062fd96a966883a1e4fd0f8f88fa1ea7819968723e46596f70b98199642afc53854a850e2157ec50854e95617ecb54b365275))))
(br 79
(br 136
(br 90
(br 123
(k 6 9 0x19a79216b90833aaa49a9692a46910685ae64b4b145334a9266a59a64a1a4a98fb4c468859a75934cb48d8ad86953d2ca185d9d6b7459a94b5053d05f90ceb5d0d33ad166656e5b19)
(k 7 12 0x1452bf3953c5c2e57e19b075d89d41cff1fe6bcf44660ebf53ccc0eb39a09072742fd7248eb29ca9e860c15fa9c9daf85fa9da61573caec388bf5ca742b3454e4872466b9e88d9ec6b5fa9e331f226334a74fc699af398f8bf3354b83c2c2a49722630442d157ea78f94b34dfe1a73911a2e4a93acfdaf01))
(br 102
(k 6 9 0x2b4b92a4638f75990b1ee83a46855da84285762a53a274b92a4eaab042c2d424e8859f4790f275275723dc43a748fa02859ee7554afc8b91f35cf76090b23e9d3dd7ed3)
(br 78
(br 140
(k 6 9 0x13507565d16671700bb35216aebf99c1c5757e8d86b21ca30eab3afe8b1f11b9886097f65998a720e6a17e5f2345d8a720d7e5c9d68a2fe5af7)
(k 7 11 0x83aec8ba3f2308329d8e5d8c725cbb4487520d52ab028dee3fe67450aa28cbe890cba28771cd82b9469592e61621c3dd1f3b8d655276929cc1dcaa24b33438c13997465956a29d552bf07ba9d822a5965143dc5560a8a8908321c7ba3e73608b3ccd1fa2aa57ed3))
(k 5 9 0x3dc7b9e442c65b4cf25cc847ba0227aa706991a5fa2bde3223572c10753de3242d013dda6a9))))
(br 142
(br 90
(k 6 9 0x9ea9c899fe29c9cc4e2e83a4c45d078591721ea79ea844e626465399e88094ed31a73906b5397e51c650244c89a4d1a24c182f19ea9cd31f)
(k 7 13 0xf12030914240596a9083234aac117e838adaee1e35c839af1934d2646411aa7918a31e4a9878a9788a38caec879e28cacc8994e14146aa64abf8f8f111aa922f1908d5489aa0487a0e8f9d632bf65a7447e4a568bb2fcc1448c11e287aee722245f9a678c2c54c04d24e45f996a9196202d354ab4eacd))
(br 70
(br 154
(br 90
(k 6 10 0x3dcc128c29e320dea78492380a142cc43a9dfe2ed0b8393d28dae2157e425ef3b1762fc8bc4e16808d7202ad212857bcb4516022a3132fd72405139c85fae47ba9e331f)
(k 7 12 0x3de325cb04639a665aa44ed2d7bc2448a622ecc117c47d82554483dd132aaec89b048f93142afccb5488f92d7bacc3894ebb08329d0abf0b32fcbe45d0f3dd06c10f19e835c7d7ecb8c85f871175762fd0f609dc5d8f759a4c29d76598b328c6313b55caa830a2409cd7e8584865982305af3d21f130e63063e0eec165afd729d))
(k 7 11 0x304429e24851f54a9c5c89354c2c7fc045150a32c83aee4a24a554491f18e5d87fd157e851766ba4ccb5485f85590a14c1243552668f8b32ecc17bd163232c7112632d1f91d142265fd463e4990147d97255ca7499a4629cf72444f54e7b9a6762ed39968bf3dc51c4c1c5737d1728ca04a8952266a78cc8c5f9eeff8f8a741c14e798bcf4a323f131469290a17c8360bdd26b5))
(k 7 13 0xa720d0e7b9471942496a1e28c41bde3228de2b31568790747de21c48fa9ccb8caec2162151f53997192a8a332da6bf0cb4189d558465097ba9ca5b2da6ad25a2ed961eeb32ec5db2c429969d21e65ab6b22ecc1448f721e78956bb3067217f0b5cb34838a769824438c254f3d4050a4650f11985c1cd73de7621707042d6d4630bde5a4e5191e28ccf48ca8c4fd394661638ae63eb5))))
(br 136
(k 7 12 0x2ec29cbb3c8755cc8453b042ee3e47e0e2ed2121dfe05d97e0e42e273f13390bfd8e13346a168c97c3f95228e98ca4a946994175123c87754c94755fa742fd3a2ec54a74aa42c54a4c2a57e9d328790c72fcf29d07947ae43f824c97a0b5e3e2cdfe51c9d5faa4eacd0d32f88d6b91710b5199b074785da724e50e34c9ea727e2367266b5e3e29c468a734a1c69b35feb5)
(br 70
(br 95
(k 6 8 0x3045488c85554c7d82772523a9092a64aa101de1254c94ba4a5830308ea3e819753a1fe8ea847f8ff8ec0e124dca09a51f1299f98e3ba8494c0d82c5)
(k 7 11 0x2067917662a8d1f072424849ca525f18a2fc4e7ec713a50489cd58a4985196b2d47b5c62844ceebb4b85d129a3c0d4f0f172274b32e4b54b89d0b9a8a722b5e2790b9a29e22d6731317321538c515ab52e44758aa313a5498a1ec975a973136bc7c2cd2e47d035390729e963145d8b594c0c4a56b1f4385d94ea140c2e44eaccc1a0c7e42ff))
(br 142
(k 7 11 0x20f5f06698a5d639af3f26ea5a424dd9aff09d3364a31c8c952bf3a9073343ca9c8999ac718e14f0f4fc66983373bafd8aa10970c54f686a7878a705d4e8cd2a49d23cc162afdfe2869fb142fe7f2983c0c6b8ad31434ad54e18a5a9824ea9cd7898d75188f2055d544c11029d5f8569e43b92ea927211e6b89d314ee5d2b43b92e6bce4f2810d33151e4b9a59b1f)
(k 7 11 0x8714ebb1fec710385afc142872fd52c504f6731f14b4f4e30343ad411f5fc2cbacd17e1ec4ea6d0b66851c646b94ed311f539af0b5a9512d44397ec121634869478d73d982cd6284399aff20e5fcb45a8a344d3a0b6b55c835d26b966c7c29d6a6685fb04b53358a6903c946b51469d8f9ec5f93914ef11724e5aecd8fc2e6a81))))))))))
(br 120
(br 94
(br 95
(k 7 11 0x4250723a9a91d197354c9731f01e61e710a3a8a663e41c7f84f9c49987c7e6aa712d9b85ccd4b2a932d4763e13a4fa64b913b2d83c2c8d852c7cb31ac52a65099695134c59acf0912a52a663a20e21566992e497a124dd331d12e51875488a342a921dca3565322743aa449fa15731f9ac0442a9211f51c1c51a17499692d4d612c5)
(br 83
(k 6 10 0x13d7f8c50f2458b94ec860e0fe4fc84ff808348f22c70f40452a7532234855cc863f3513d87856cf5017f871102c122610b5dd8d2a51ce44a93551546992721fc2aa350b07187a17355d9e63f1d)
(br 79
(k 7 11 0x22e2951d85c4c59e6a2ce6b12a998ec0432cbb9a8771329d8e9352731d7f81733559c3cab34e162433580c7c405270b34986952c2e5a4842650935a742b665aee42598992e53b1f186a495b2e6430b06b254a38f8911a4248be9913ab990c066b07)
(k 6 9 0xc332e6b07059cb5964746b12132e5b07698b9166994ec7c8e83c93b1d4d42563aff8f850e5e11a958fcb48ba3e4b49d90cd60ebb0d644ccd3fa3e32e5e0d24c97259c866a242b31a695335ff01))))
(br 142
(br 82
(br 143
(k 7 10 0x226518a71462a5194f94f0160b5c2754e43cd751894a7444a7c80912d766acc59e024d53b4de1e8189d225512b27f83ad6603352a20bb5144892c3cff44d3aa92ba96aa2244a99fc2c26491306ce304ea3054e4ec64eebf)
(k 7 11 0xd70eebf22e5f9fe15192afe06a71fe40c775f92b494bf6b82ce5689b1c95b5d260c14aa264dd7ea112a50d0f5fc0d4f2921e09d3bcdd7e25a9f059d949f1be7ec727ebf89c2c23cb3256899ac3f91e59889a2cd666cb495a8623e5f036384b98e9f8cd2ce6f2d40c3588c9aece7fa7e0feb39b9dd7e1194fb044653e3facc358febf1824657f2d13f5989f16735cbc638a94fcfd82932860febf9fc0daf01))
(br 90
(k 6 10 0x44c53c0c338b34b89cd9d172554e6bc7c8587facc89b1d2624f3d23289aec45e270b508bb29d0f42c5f897946394689529d0140c6446aa429c9ec2eb229c718c9a63e9f)
(br 102
(k 7 12 0x4d49d5989cacdff1f1fe04ba3672ff8fa26bb0bf4a8c745e270b056c7eb301176858ff80b0c3fd039290b8992735cff8089515a751221c52a6909a4692a254eb391ae2748d255ff298faac7fa5225c6bb0440d46bf8f83fd96c70ff4b835bfe2f1f44d7647cc703a92a778fafe1699)
(k 6 9 0x3ac7c2563e8785392b1f7fc647f98e539af09047c058e27aff32d4ec319632d4e27aff8f91f85840b2c24e6b65bfd1f80a7c43cff44d76069a554ecb14ebb8f84aa26c785865bfc4be0665b1e0299))))
(br 102
(br 82
(br 148
(k 7 11 0x8f62c1c1067f348499a5feb313722e4bcad017f84e98a34cd68f83b0c81a16808c50fe0d72d37c2e0e89b1c4e88faad8a496062ccc527e34b0481c9602d71a621e83a06c34ea0220283a267b21e83b0c8fa0e89a9a2e9824dd07206d70fe818599dca38f99e4a696291f10261a7eaea6b3727e9ac1e16bf)
(k 6 10 0x10b4cafe6b1f23e47c47eb29cb160e167071666291289b1c47eb2bf85cb406927dfeb32fe3e2ccbf35c87a253962c941aec5564d301))
(br 76
(k 7 12 0x11f4b435d722757e10e8bc7d772505f996b983849597075d8bb1766597e5593eb909d5c8b90b95f934cb5dc1c13e9d5f9255dc3e3e0d6428ee9f2fc28cb95fc7e173509a93583a064d616a35f91347d255589518f1328a9ac1c469962ae0e41d7e1fea163c957729)
(br 148
(k 7 12 0x819969d17ea30bb92892afd8aa116a628929fc928ba6091f41d1ec53490f0fe1dd8b073d92520ec561896c1cbf8589320f030d342d2a9c9411a51e2e9831f3a8d71ae3f8a6cfd5b47c1d0f20eff0ada3dfe4b9016bc7d1aab)
(k 6 11 0x24a59925559e45193e890d7808d723e9f92ae43148d928bb524b905dae51aab8f8bb1254fc7e1e1258fa7c62b0c32d72628cb5d811c6765aecab1665d956b98fa360e25a9f0b94fc7e1735))))
(br 98
(br 82
(br 150
(k 7 11 0xa330c51b4c8583fc1c8f4a824c8b35c1e5e5652f89b1c55ab247d46898adb4d0197b5c83860ca54d34913143071463f9061253b4952241d1347cda69b28595832923247cd284a0e8991c12652899791940492cdd07619194a48ccec60a8616bf)
(k 7 11 0xd731ca6afc48e024ee32771011fe97c658e4bdae4bc7d25e9d2128ca360e9321628d1a28c1de16bf4ec7c9da3e24d1f4e881afc1ecc35f8bf35cc7979dc6ba8c619a644d8e35d468d1fe44d4e40dae0679bb0d7e9d9486ba8d131076986d275ae2a58f2f13a7fa262860e1749d81afe9b25))
(k 7 11 0x2fd132265fd344fcc15f9af3d27a2fe5a16b4d4b53d348ff41d13182bf3d8bf09d5fcf6164b4691fe839ec83a3e2757f0b9aa0447e4a35c206730796843e4a425af4b23e8bc4c81a3e7f9af3d948d708f4a9470708f83cb469a7a51c7e6a8d08d96a6a40ca17f843e7a810a34f54281a354e0daa72a434e7aa11422852d14f034ea057ec3))
(k 7 9 0x202a911f538a78088fa9c8f5dae465a0640ea232c4854ebb2e63e0d68fcbe02990c780a94408d73491f2753e3fc5391f030b9478b94a54e6bc7c534b383880c1cd79d9412a444e82b98fa7d1a0bf53d3440dae31d124991353a34252d72fe0617f298fa754ab5)))))
(br 128
(br 102
(br 95
(br 94
(k 6 9 0x1a613ed3ac9a49084fb5cb38d869c6e5a5450b8e8839fe6b47c85936b392a2410b1baa8856b8859a63dd374dc7c4eb5e4ab9)
(br 82
(k 7 10 0x196b27fa883fcde16122a4c7491a3b2d629a43da5e41d1f12d9bc0c96a6e8fcfe165a42c8d32d055a346b92d9ba0cd2c162ca447c35cc73fc76a223f254a49b9af1d4d863a6e4de3a9ed644de069fca616890aaa3ec194a220c24ea349fa06909956911f9fa07290f7a5c464a14688ad441cd7a5a6e8d13f8f8d731e06659331fca2c7d372373f3bd563aa9)
(br 97
(k 6 9 0x54c7c519a623f251d55228b1f1032d20e9bc0d8b292166991a08d1de6eab28d8a1fe9b9dc818ff65a35531d0699e64a4a8a5c948fd155311)
(k 7 11 0x6bc4d1b4951f2166991b3fc6923e3fd968d54c74a297235cf72e53628296cfe161457b9aeb5275a62d49989d1ae7f251079995f8fd15531123e818a91374fe3f0b1024fc26ec18f9dc9bc0d1ac59489b11fac9030b23447ceaa912a4091ac58e89d1528d08d4e99447e8a7507919d1a4fd5285a5622ab))))
(br 105
(k 7 11 0xb3d04ee618774b8a09dd3f1f092a3b2747d3ecb0b111e223454da7e3ef710e25696c7cbd23f2925b1126e8fa571d4b93f4751123a88b0d1f0725a1273f8e8b58889311d2048d629de3e23e2725c97e7eab5e89692f1f0a32f8ff3f5885897a9d0bd4464e28e3eab23e17b1d16b119fc6d3ed7)
(br 90
(br 107
(k 6 10 0x47d1108725cab8f8de44431e071d47a94638a32f91127e96a8cab8f88505b8ec0c50e5b1147ac42168210b2d58a3a4953d08f54a7a92d043ccb6229f09fa6c9f2c89706f8da6d12bd)
(k 7 10 0x1971d1672d12d94a3a1572d88a3c4797a25288a3cbd59896c7c88a3d96f708fd04bd4448fa224bc756624e7ba3d96ff2263fc88ae63e47496c460e4442e68246ca0ae622f70792151aff59a7c49454a17295291b08f62a1617c9f23e4f2d5892714a23d434fc944f92b50d1f2d8889ba572710b4f88f54c4447c0c31506599270ba62cdd1e9314a23cb154b2e3ac7))
(br 85
(k 7 11 0x2229c83fc769206962a3e532d1071375987f314ef1da497a2ce2212eb348c544975989d314ef418fbfc25ac58e9110c59fcb62627e38911294fe252812958b2d838889378ea5b5f149446823165b3f23a88bfd66c708f23b3f49846cfc9f5e852a4b3f24b4188852d7c4a51b3f11d31ebe28e49a34b12967ec596862d0533054b16833f2429f93f918a931683251622533f62cb63ed7)
(k 7 13 0x8fa7ccb0b1518bd0929ce22b94fb5c8f996152cb6386393eb12f5ae2ccad2351116688b0c11ec335c23e4ec73289391a88a0eb335c5964ec742ac42ce6e13ed78daf4618b16b852551349fc3f8d72763a965a97)))))
(br 98
(br 95
(br 150
(k 6 8 0x6920440d1aa31022ec34b051aab04aaac9d84af45a90ab11764a4c742828e6a852268fa6abb7b90318ebb23663a1646990c131cd22651920e9bced25a59194a4d718239cdc92b1e06a5)
(br 142
(k 7 12 0x3042ea46588a352aa42948d9f8c12eca9a2c7c84982182ab182a539860c7d762ac544ba59d1f11b9fa6e8fd7646990ba544ca51632a5549dc1fe2366e7384af4608c72acc1232204e635cc791a76a22972f25255cfe1229452aa4529029d2d68b03)
(k 7 9 0x14542484952a50a52368a4a67e11b29aec7c4e8912a49d619322a5092a2566129d52c0c2549d2448d9fe9ba144dd464ea3612bd03ba95824ec619322a54b1f4e8246ba2d4c1a2c7c854251a046c953a3fd3742c257b35)))
(br 105
(k 7 10 0x30c8d4744ca8cb112b8f92d08d51c7d1f07054aad2a2ad0e58bfc8390714954a3c4aa9d3220f2d58b1c8f91d5388fcd51d548a923b491472d07751c7d565e89fcb562d7029c3bab63f354b53231d622129b28d7af7)
(k 7 10 0x30c5186f23d4a58b5c3debe4b65e17d62c70b110af7599273dcb163bfc519762edfe3fc8f30c47aedee40cf713b1f13a5dbfd235384ea9c8f91e17c9493b1f23e46a36ba3410a81a8e5a09347cb58eb516a6091f40c2d63e16b1d818a3162b596a3e0e12a58d7c8ea9241cb10992fc4e5b3f6389faa4424b58ed24bd2be52d139fcb42b33f4e9594756a1dd531f6b9450ee5e9090ee798ed2c54ac5feab)))
(br 94
(br 95
(k 7 12 0x14a991134c973351034c91f35d732511a25c4fd374ca76aa11a4e923511475cc2cac8a35cb4e4a2247f8599af4b4ea642653a5548d42ae66b2111d1676944ad434c495a84e99491a345d08d9193748e76859a90b1727fa34d31ee558a3214b59bacc4f855a6e8d4896a156671fc2cd039ba6d3ad792c2481885599036b89aa6e9d4c8b3059a14b524c6caba4842e4ab316a4289d92b5e132d)
(br 107
(k 7 11 0x6093a9f0994e84ea7e6a13f1b13284a765a9721212b2512b2d48896a55094eaac2052e1bd094e91b0b19c92f1f1094ea366f4d91f53846cfc58c7d5613f8dce423647094fad45893627437a54b1558b52745894d475594ac6d3ed3)
(k 7 13 0x182ab24a8ead413e994253a0df375a939425212131d49425cc30fb7d4fcb55648490c7da70708491f085275099aace6e2ce372d4b8b311f59cd4a727d6a1fc9f12d28cee4e9731f69bdc25c8d14ecb9184a9633923a1668d9ac256a47c47521839218fa5c3dd218fa7da6ff)))
(br 90
(br 142
(br 73
(k 6 10 0x34c2c52e34d1e232b34fc1c4f859a7ca73c89f29d2a27ccb34d62ff029632549ac49c818c9525d9784f91e69a052a4bc4be3254a7e2612c5399647c9c47c4562c7)
(br 101
(k 5 7 0xa706b97b1cff20e40d4e4ad2f47d2e63afc13b075f9271a71f28aa5a4eff53893a2c93a3d8eb1)
(br 45
(k 7 9 0x2c4589272a53e4bc44223194b89b4dc7f91f88a5d622229752afc2565fa27114f92740c8997e47c45622cc479acbf52b1c88a3e0de6b11e448f6bf5285d2364b58e6b23e9d4f84ba4f2d17e47c0c23d5296c4562d7)
(k 7 11 0x10731c8fa7ed73fc5f91254a945397e4b53f6b8890d750e4e8f63ac4a485dd151f0588d7455386b639af278c8c741cd72fd529f12e20e8f2957e11eb117ea56381ec6315d1eb16b86b98e41d1f5fa942868f6389fa3dae4bd1f5fac47f03))))
(br 150
(br 88
(k 6 10 0x27c888be8f13f3ea3e4b8d34f84da329f23288b2d1ef706b32d164446b4f888a7cbe22242e4e8b47b1c8193e27d03bea2216c85444be27ea327e76d723e4b9764ee062350a1ac8f35e22bf)
(k 7 9 0x35d193ea7ca0a1644d8e41cf728c89a3f2703ebde33114fa044fdae20ebb1af3923284cd47b9ae8cc453e8d12f65888a129f12e47b2dee444479172913a5591140d1e896b8f711f0b0d69f2532f6393b0d644c4485ca57ea5))
(k 7 13 0x46bfc63c0c46c7c6ba3e7fc448f9190b383a4d1f053bfc59c9cf735d079d9454e4b98fd051a24f5912734d192a4ea49cd32a47bc651b4505b5691a1748d4eae6229f19632dfe4f94e6b8d7296cb7b8a8b2ca2c0d7e2b31f4448f9fe52d7e52d2797b2c5f8a34bcbfaaab3034e8cb22265bdc4fc9f4adee32d1140ece4450359afc81b5e7aa5)))
(br 86
(br 142
(k 7 14 0x2a4972ac608a9a2b4c24e834f8bb28aa920649986834784eacc4ca32cb4b91f23da623ea710384a3c8493a60a7d5707196065a750623ca71dcb32ecf34512665c2632274c12ed5624284858d1458c2632b34b90747ccb69bfc979325891109d4ac9d3e059954d23b9e41ae221ad969f24e42632b125a163194b612a54b9190a1c1d132ce5a7f558cb1626b23da6c7)
(k 6 10 0x14a445ee61a3c7ba7c4c9114fb1c65888933436390948488bdd66ff0cb2cd3e2ecf7478cb2ccbb7f8ff2ee468d1fe41d1e3fc43b1d660f3592e63eab083c451e1868f172a727e3ed3))
(br 95
(br 84
(k 7 11 0x28c9b9dc13a77ab8770eeab222c73d93f28d1105d3f84cd44a2c7c5151f3f3593747d3a7732d54544c13a8a2a3cff11e48b1cd61dd3b190ee556064ee4222260ced25a28979ff6725c8f99681c1c81b5ea28d)
(k 7 11 0x991329720640d8e4ec71155a886bb39b52f0911a52c83c0e1212e83a6f3b96a44445fe4ad3f32e0e8f81c6a31907727e764bd97092652e35c4dcd79dcb5112aa426cecba590b24aaa9125553351466069d13a53846a74c7359074dc5388d35d9c4692b28b678cc7ce623e6ba74ab31e06c1))
(k 6 11 0x1225499661a3c9f182d7152ff0c14f88f152b3232cb7f88198665a754e6ba341fea92747fc248fcb58616254aa284c6458cb58e9708fb0e0e152957f9ae27f131527fa558eab)))))))
(br 98
(br 94
(k 7 13 0x7facc4db4c2acfe919237f889cd51d1762848d186794ec961ea70f74e91d48d4e46da64fd56d71070e7378e92d20f1d2489d4d4ba4b44e94e4dd4735428ff1374db4c8d8a39714ed35476b6739ba8c1bd1a20ede0634199c2e9fc558c6770f7619be9628e6715c0f3379a90f4dd2da3b0c288f31d398831fc9ba8c4be969b99e061bc2e8dec342a764abf)
(br 88
(k 7 10 0xd343cff0a140d6a253373fd0abf02fc8f2ead4d3ac869a4d0394b5c3f8619570747881a2ea32ac69947296b9291c4855f8ad137979131e4fe47ce58f2d10f3fd4e5f850cddae25e8f63847b5c143374bd1ec7568bf35c23c8d2858ead9585086b49ce45388fadab60f1d)
(br 82
(br 95
(k 7 10 0x494609464ace73d18f1d15248a760738eced8215248c742769611aff3990b2751d54cee4a7713726e9131eba24494b067a304838468eec19b9ce3aa1186a38a11249bb0525a590f51cf71257bcdc4765689a4ac7aecb418f2b14f078e8a725e61a1627448d76533723a5565307099a35fe42e6e97b1e4b03)
(k 6 9 0x30cab14296b4c4389d6190769bfc6189b25a50a3da6f71ee475fe2861e23b073dc50c3da6a711e4edfe24e5e29e4620e8991f2d09ba9d2b1d5090744d561ef371eea723a96c1da6c7))
(k 7 11 0x1fe6bcf450a7ac311e9fa1e28492c0d7e0bf81c95fe10a81afc14e8540d7eff618d73fcbf1dc1830f4957e7f9a4639ae7fa4c5f90f539072fe5ac39aa349ba7a25450c3cff5398e14f4b83828e2e8f4fdae27ea120f0309fc0e0e28c3baa503929a57e40c5da848189550c1c1bd0f0baff50a9c05d9b9cd4214eff27f0781afd871d))))
(br 94
(br 146
(br 107
(k 5 7 0xbf2ac0ff375fc2c7b94eb513e7bb4c4d8de4f8fe1fc819ee9b28e20c7f9bc2d7e9d)
(k 7 13 0x41c16b3d48dfe4f461d1c9b0a35989d5da34297359b851ace8f0b87a9c14267469373f88ecdd3643ca19433721e2866e8d21e50e6e9b53853a8f0f262b394205712cce8959cde16bf08d13e2354f430634f8409fe4e9fc9f46ace1e1fea75a84bcff371369ba46ff50851a344896a9b08d4fd2c235724f89f26d6a0c69b0fe4d9ad3b4309d39a844e9463fc9d42acd7e1fe6b27c7fa85a6f7))
(br 154
(k 7 10 0x5aa9c53bfc4dd4ebf17ef721627d4e09db3a5c4f8b346a9e1e4dd0b5f85fa3443c7f5988528cb35fcdc4fa1e5fa75ef130b391135a757e1feb52ac4e94f0f5d97921eb3032a3567371665a8590fe25cc6b3878b31ad7e9d7bc1c4dd4e13a2269d978859bafe1609d5fcddeed7)
(k 7 10 0x12eff26ebf35c7fa6ea713e7f97e13a69a54b56bcccbb42d07226878b113e3faecd3838cb13b0709f32cb34ec4c6990f4bd9659cddee08d34e0e9bac495a264ad134ea6ef726f0b5f8b516285aac5acddaf2d)))
(br 90
(br 142
(k 7 11 0x25cc729c4450311e4652b4bb2d3a26f6714b0f697659432b40d4ebf12e63917206ff43d4e4a60e6baac5f9ae4442cca187cf54e8590f3fd1718f2512651c1d769f0cb879375f92f4dd8e13950cddae2073d7f89729cc745cd73fc7f9c47fc465632c24d5269ca60eb1)
(br 146
(k 7 11 0x8f43c88a06ff31cd70f743e7a41cf79d87bacc29dfe23c6b52dee3de0f3b468a71fe83aeca1c2c2ca4ed0e4650cb3878d769869a3c6b172b3a5bde229f20e6385f9cc4cd8f034e8a396740e6ebf1039797ec7858ff10f0f0cb216863594242e06bf5384451eb311e97b2c419662753e0f51ebf0658ea8f2ce9a2fcb314e812e41f90235a3e7a850cb2cc1b51e930cb4798e6ba6aa5eea5)
(k 7 10 0xd743c51889a0ebb3dc9d46852d3a50def070c77ba171388a7c6397e41c81b1c4ad2e81afd3a31e1632c9f0d64eafc8c9968f31c2246b47a144e996977ba948792e4f8444e3074788988b25e0f2f22289a0e9f25620e9bcee328f6390f103a6cdc4667653542c74a483a57115f9292177d08f27cba88a521ccd363a85aeb1)))
(br 142
(br 82
(k 7 13 0x1192170f11934c9758bfc27c8f8c9197f8cb21658c661ea725a29e1e29da7070d3948d31a707909374644ad0711f3769ca49bc2d2a4dc2860ed311e27da623d2e1428f46c6562c720e20f3b26f25a189731d1926e63c966626e9731d19153075884bcf5112068d2844893b254648cc3c3b996464d350cdd0753827d4f0f142274ee44cde16bf)
(k 6 10 0xc3117659ae9f047c662e6b9fe464d73fc65c3e7aa721e8ca0ebb0c31669f8798e6bc2c638c735d2e31cd76989f25ec735c53c3c40d2eff8ca0eb1))
(k 6 9 0x18e83284d30cb8794269b0c5daac5d9ee8d18e43cff4bda643e7a0874793e97b1e1623463a8447b4deea51073fd563de461fe4fbdda62ec2368ea70a71669d61bde1f11))))))))))
(br 97
(br 136
(br 122
(br 135
(br 85
(k 7 12 0x14e83a2a22eef29e7b5310142d6611ea72ce8777d2c59866cd60e10e539ec92c1dde177357dd1c2c62a3be023f890c1d760cdb3a1e162fc5d93aef1212fd52608bb669694853b354242a57e1e4a9275deb1a3d0c274a73eece3050b5988dd1c5f91f434f8a3a1c5d9824ea9ddf1f)
(br 94
(br 92
(k 5 6 0x7f29cf2a31095894e28f433fa5c27ca7398d313e3d9e62a0f3352352e9d)
(br 78
(k 7 10 0xd3908974a8d3234977b915514c143a241c57e4b90634c9710647cfebf28897328a3da48fc851a9917634c5dd0e8e2a7357ba3e1357ba17696691f1a677d1e8a54d6942c41b4ca493da9a8aef8a9e44688d0ca3c91b471662fccba18cb7dbde6a0b27951cf70f71f77a1709)
(k 6 12 0x2c45f9667f0bf4be869abdca714e7799629c9932e8e1df1514347cfe5794259bdc47c97bde8628ddeb108aa8c8fb05dea740d144d5ee598f7659093357e4d54f1b)))
(br 139
(k 6 8 0x24af719a264cb4ec5428c9d7d8976594f3d1f665852eceaba9e7a0974eb2cfb7bcd43dd154e8aaa743e92a159aa9753a791520fe479b4a5aae834ea367aef)
(br 76
(k 7 11 0x14ed325c4b90a549f48dc745c8b14291b54a3423d7647d1b23d4e46c8f58b34a297b20e53b4cef1763fd0e2a4d4ef50e3e17e77a1c8da9e164d52f167252463eccb97cc51f0ca4843fc54bb437b92113e152bf4393517f434b94f6f1de599f61e48aafe87530bfa19358fc6c29da69ad168e9d)
(k 7 11 0x46d1c4692a892ec2fe8e9d11a2355340850d0c46cc51f4e8cb11afb8dbdc508bb4686d1f44a94254962cd1ee5897647a368a0a9c54bb2e91a892de669538a93550cefa29e41e66a468bf858791cc3ca15df092a53a87)))))
(br 105
(br 123
(k 5 8 0x142ef04eafcefa389cbee5e8317e77a3e7da7c5f8358faef9189d48e3f01)
(br 119
(k 6 8 0x5e93b558acbc18f2f8a847d2e024bc4ec845e93a8794caca384fd1d3a09d3d8cf47809012ce6753c8c455398e853a8e0223d2f28d3f1f)
(k 7 12 0x23a9d31c638992a49d2fcc729e3a11a4c9524eafc66a9cc78089717a669dcc717e668cd5588d91ecd4ca9d3f1f0bd578bd9784bd2194a2a9319a8aa74a79593925697c563a2741524eca67f21086a533f53b342ab3f4eafc5c91e63857af5123ec8ad553b2f418af47c4ea2abf26647b360307)))
(br 125
(br 123
(k 7 11 0x4bc274a931c7f9f8fd2844eb34949733997a0c4c89941972265522f5170bd7ec7c1c4954e86b5cc8ece1329d22e9191ba9a8e2e49d97bf44c89946aa4be12a41bf4a950a7c274b991917578a94d67e2b6a1234adcd63ebb)
(k 7 11 0xb1252c72426693f2bc8aa7d5220cbb27a23e57157ec5c2bd2b4e5092569d15e2367ebb0af41976a99489f2fe2b070bba282743cabd7abb9087d47463a36724e59a09d4b98f1d1092758ebb1092652a254bd454a2a8e9d5ca7dfb1f))
(br 95
(br 128
(k 6 8 0xaaa765f150cb294418f2994e91f46aa448dee2f44b89ec8d0e9d979358fbf447d2a8594b23552cd)
(br 142
(k 6 7 0x21648ddf150795389925d62fd0fd454f247c7ea1648ddf154ca748a94e26483aad622accb23ea589791a653aa9)
(k 7 9 0x24a0ce9d98a1b0b1fa4299a42c8ac1d3b4113a153291524ea65ee2547baa465929264ce9d77c8c0cf474e84c62a9d858b111677a169d978a742c97c544868697a7e9d83d542a432972bd26646234cd538b917a7920e4565e456168fa64558cb19d7a4bc674c8215ee5127e3de8a8db8c8c1332f8a92f4fe16132a70e6b98fd553a9f)))
(br 145
(k 7 11 0xaf13ecb13e4f656fd27a4e84b9c4424ef0b0b12752a80bf55e13f094e46693a4b8f2435424249d4351afd53c7c11a9f0bb469dc0beb946942fd8fbdc29cf77ea721127721c5cbdca754853c8429cf741d153a17ac122aaf14757ac443a7460a9d565150b15f15094c54fd57ac423d5e60946304cea711e20d0e5390b10e5ed1d2933a74275064fbdd42ef)
(k 6 10 0x115058bbe2a01b6debba1abcef90c1c8398241e42669fa2ec51c55df170ef908ef17a5dc84cd3c93542d3a42c5dbbd831f))))))
(br 126
(br 138
(br 125
(k 6 9 0x28452d2e10eefa3850d1d8f1f0ef4f64652e3ef708daa67a1df479a96313e478b9699ef4b15e7791f539c91b2c6154792769666a3e5717)
(br 105
(k 6 9 0x29e2f2b18e1ee4fa657e478ab45c508ad216aa9953c7c9593d4ae2e56c518c747d2e3e274ad2e44093a5caf48f887274c73de6245cc7aaa665eef)
(k 7 12 0x11e93bbc4799611e57c5e563dc9d22e3354eab11e6594ea18f94347c8f29c9d15e2658e5393a1325ed0deea177c8c23a9d3c8ab21d5213b2b10aa92e56223e959e40be45d54f2b95e850c8baaa745553b2f13b2305253b554fc7c49cef4e810a4191665aaa75724be372b047aaa8f9953a4ac0532bf)))
(br 74
(br 125
(k 7 11 0x5f8ef63d1c8baec51c5495e8728e95b1ddf010ee13e5dd150e273012ec05f3caf53a9f4b8c1274af2ec2e53a9f8b895c04a58a1a3ac49d63c7c2bd1f809764f8a32ec832369f3193f4bc5698f1f438ad2ec5d906b12729a92fa2c053217ca4a0c9e9636d26a9c93a658b89d2b4bb4057af7)
(br 95
(k 6 8 0x9d0978f8a9a3ac44647fcad627ba0c538b90798faf53a9f0493b89d4f99a14ece46e5621d1f11666c9d1f01)
(br 140
(k 7 10 0x14eff11741bbc11ecb8bccc9789c8aba2c9c4398f2f77c047f89f50996176a118e8377bdc2ed8e45d4e31c609465f22e4cb353e2a4bb31d0e25ec709931cc153a7c3fcc74c83bd8e2ebb508b129a8b9dd2e2bc55d5ebb2741cd9a5d92e4ea9d571f)
(k 6 10 0x31cf7047a5e2f2b1ee80bbc95845a3431d32a114f3d09f50bdc5c8a755c05de45c5caf4638c73dcbe29d9a8d1628093aa58a7276ce66aac2663a2ecb11ea863f23))))
(br 66
(br 88
(k 7 11 0x2cc7b9fe8ba9c29ca169bbc91923508ff4b8ef6987fccc46cff4c8bd26573475fcac3bd4210ef711ec77d863bbc2363ea769ab425d1e778af3bcf77daec51dde3ec869f6f707bd1e1a95afc63bbc77a568cbfd3221abf3fcef5e9193bc7fa8e9acac47bee2e83)
(br 78
(br 95
(k 6 8 0x13323e4d66687266bd23e990ff1ff659999c51e9a51d7a51d2b4ca0c4669a1e48fa67191068db887911faacbc99a3f450b2514cb095e877a8a6520c7b97c778f72f9f5329f)
(k 7 11 0xb922f2b3bc4be56132aaa8aa78f91f3dddf230ba14e479debb0a2ccd4e9f4692e4f45d28a77bdd071925629c53ab49f8f85695752d3f1f106f777b4c4bd177794b2b45eaec779452fa7e3e0b9a6a832328f2f0e2778be41cd4568bd5d8b9a3d15eefb))
(k 7 12 0x2e44f9ee5da64465ee14f2b0a73dcbf54a7c509467baee9a29c48cd34654e9f2ec7dab50e08c9a69f8fa9c21a8ca9d3ef70fb7791f1f6ef7baed33650875397646453c251a1764cd1923ed3538fb7bc5d5a42cbb3dc5557ea75e98447dee1761a53ea70bb29d72ef1265d8bf53bfc48d195cbde9a0a113ebf53c7c53a3e7dbdcef4388c9a6a70d328c8d5697208d5cb4d4f673344697653a862f3d)))
(br 50
(br 128
(k 6 10 0x335f6ad0872fd3a668a925691a75de23e8d7bd34978d33ee3e25e9aa75de3bd1f25e9abedee25e938a99a92747e8a9d5fa645f8478fa4ec9dde28c8d26a9d3363eab1322fd72172ef0494cafeaabd)
(k 7 12 0xcd25c27d466692e57bec27d7a22ea35699ad317e334bd0873097a6696466a7c5195628da666ab63ea717e132558c3558fc2c778539528d418419851715253a64cd1f6bd4f9193ec8f9f6991de7dcd55af714e45d969587fcad7e2fe162e4cb2853519625c5fa9c3cb1c971d2b45597a17da4d153225e5e45d27518a5bed0e12e992ac65a1d7e9f8f8fb0fba38fb9aa7c699f69aab5ee9d))
(br 154
(br 42
(k 7 11 0x4ac8f91f77aac14e992349d8f89ec5c5893b2b2731f77b4c5e877c24b94688fa1aa73dcb14047b94ecd4c80ce8d5eae4994eafc2ec4ba765e8b89ca649d1e42ec975c9459ca363e13ead12ebd2349d0809ac8356969524fa66a65eefb)
(k 7 10 0x2569d1521068d05f4698cab94e95a1caa92b9689f3ca653a66afc2fc972641ed2bb39e53a152589e59a3bc4398f1f21254932f715b7b9de95c5d1afb03992e794e8b92fc4cbbc5ca9c5f468b129d9ad3))
(k 7 12 0x14eab1ee2863e29e7a3ee028723e7b8639eefb0798fb4e029911f3bd0e6991f11eef55ac45d86597f0d1771f7b8ef22f1f5885397e9980877c5cc70834fbdc778ad27cbb8f89cc7d3247e2ea7b18a72ec5fa3e77ac42fe4e978fb2fe3f0143a3414e4b90f238faf47f923405195388bc65962651924f015f85fcbd2748c91a4f19779174bc9194997bddf62fc358be8d2842fd0e14ebb55c663e9d))))))
(br 134
(br 102
(br 95
(k 6 9 0x1960d6998e865aa5194f94728f0741a7425d4a4e91917a8327d0a2828ca7532a703fca54a1fd325481ad3a994fbdc49d4a2955301)
(k 7 12 0x83cb4949ee918c727ca785952a104ca9dfe2a5238f88f27e0eab020d3a85a7cad95356d4e56c85d65073f8388394e42cacc1d069f7b842a9ca2ab2ab25e3e52ca55142ed1e53aac5393e1c5769713f859ee94a0dff1920e4fcbb405fe1073f7bbec8f8fb7f91f7b88fd144788508521eb71953cfe0ed3))
(br 78
(br 95
(k 7 10 0x32c4687f4c9972112747d96157192a43fe6629d258fa668a32c9990c7432e8e9393328a96d1e0e18ccb28665a65ee8310799907858cb0d639ae5258f8a2a644ca14bd11a2f65b717ba7ca29458f865ccdee15623d0e4cd164f01)
(k 7 10 0x12911f271292ee5aa2c5c515a71f09fc2e5a13eab3ecd35191911e57cb5622952d3ec8f95ed390c1c3ec2bc9783b4e422334548562ff083a7d2e32c53aec5994e4ba7c45d5e41d3e7fa0e322024fc7d07698bb1fc4b62eaf12d8390746d352fa7df6f7))
(br 82
(k 7 11 0x29c8f9fe9720e7ba1669abc9097e31ca7284589ee53b4d5a42cbf1f65997ef729d3e16290bfc125395797e2be430713e0f649a392d3ee422bcfb20ed3163199cbdd068509f284833ec63b4d2680869c854e15e8314ed313efb7bb04162ff3dd2e4058e59d2532c7bc041f68cac60e8b9ee83579013dd174f841ac5013dd7ea9)
(k 7 14 0xbb29c3fc9f41bdd23469420838c972f77d88b94f3d1179cbdda64647da2e29da6b958a14405a610aa710210745468a742bde32484a31f6235a6f75cb043fe7a234837ba46404f77d90113ef711a42a2ea769aa44b52e2bcff13ef77d88327d7e41cf7058abe0f396984c9129f2bc22556a709f69bdd82bd))))
(br 128
(br 102
(br 82
(k 7 10 0x4964f690a79ca343f91a31a521fe7f55a4e4a4ab859a441d1e639fe41d1f2569cbfe9a23c47a0c9708f30afe5243c24f6753bfd1f55c64196834f83fd0c3bc7cfb4b88d91f48d337bd35295f8bf1f68f9fd56a9)
(br 74
(k 6 9 0x41d231fefb0ab8fc3c1e61e25255a3cbf96c9c55a1e5fc2c5f9f63c90f3ecbf46aa4538ff5491f5588f09f2fdee7fd2ca19f647b1c94c7cd319)
(br 138
(k 6 9 0x21f2b21f49027ca723d56ad3cc9c5893a13e479e55ad30d32fe9a0792ea74c7438bf20e5fa8d56a9)
(k 7 11 0x1a60f31934c939a67f34ab48788f55893a5a29d570fa1847c3cff47e3241d1f69ac4558ab9c9439490743c53bfcb3c7e328d09f29cbf468bf9491f2fd56a90d31ff1914d2ac554f91934d1e795682cc64157271574334ed22cc8f8c9e53a465291ef69119598ab34b0443c83acd3a2fc7fa0f69464875390729d56794686321c4eaac8791f6997e559a4839ee7f84eafcc6438a72fe5255a355325))))
(br 138
(br 94
(k 6 10 0x4e9ee969562c5070f1324497230cd413a505555cc3d2e5584c9729d5fc9c1325ca757e27556ef1324491b3fcab3e8f723e972fd72d3)
(br 78
(br 76
(k 7 12 0xab43c87bec9243c52d5396aaabf9398c20e1e558a5c3cf77d896aab275f9fc2c49aa5b4b25af77d8b1558a5a8efb25f555fbbc2c4358cabf1fe49dde8fd2c7da3ef724b4c87a4e43c3ebdcfe50d4b4d487d25de27cf71de334950f699e43dcbf3285fa467d97ca2a930f494f2a9)
(k 7 11 0x5fa24a91e41fc5fbbc77a3e839eed33c8fb2fc5f9fcef34d7234cbf54d341751243c87cd52728a7d97eef11ed33c85d54a1c21e8fa4e7f14ed3091d268e83a4eef3c8ef17e77a0e2fe4ea3448ef47c99c1d52ab))
(k 6 12 0xab1572710655bbc878a3559847d92e5f8a32fd56a901de8f2cca9a6b4347e8a873c8877d88f9fc3cc9c4592728cf2ef558b90d2a91ee41d16479e47ba65a6ad)))
(k 7 11 0x7fa4e8fc652d156275255faa4419f655b043ecd33c91f49e3212f638ab8392f779e65a1e582093d2d2f4cd15521ac47aec2324cd14f29d07ba357223cab3c88f91ed32b2ab34b0431d0647e462661e1331f69aa64aad17e1695fa95124c84d61e9721e83a7cef12735afd7224a9a859ca5070f1defb12543aac7b84ea8dde264894fb4d82bd)))
(br 94
(br 105
(k 6 8 0x3bc7c4b88957c1c7f89f8f8af27d122bd627bbec49542529464ac9f42afc95a3e1069314a4fa24a18a89328ca158851c3c494eead27deeef)
(br 119
(k 7 10 0x92d1c4ecaca184f9069d5f8c117e9d24a8393ebb50cb48face22aa1a392f7bbec514a5254c24a50a22450a9c94bdd8214347dee7f2c446929429534a50ea75187f27c5095954cf2a75d813ebb96d147b8a72fc834288729cf72863d85928547473987b1e49f29d77251471074b9890b0f296bde8610e33d1cf77dcd53b0f)
(k 7 11 0xa3a9cf792c3c968f77d97e878a713abf21e5fbde4a8d097a5e0e23a2e68e1aeb7074ad7e2fc948a4d1e0eb120ebb25620f4746a9c4e83c91affa189d14f5383bde1e3fc94a2a56d770709da389520d770f12954ccb5261ef77dcd42249d0ffa1a9e1e43c87a8d7e21e950a71de461b428e65ae9fc7387c963f0b)))
(br 86
(k 7 9 0x12320e2863ed323efb43c8797631d626321e29e3e47e0e17653cf42ea7429e1eb177aac2048f879a61debb21ea755877a1c284bb0f23e8391f285deab4ec943bd5620e8fd34ab1de8b6988742c8b9eed311721e9645dee97bbd4315)
(k 7 12 0x1060f6af23d76ef26a54a5c77aac8fc8c8391f7b895c7ddefb083a2e6a27ccb548f751e1614621cce83d1d2f25e21d29a390765caddebf1164ae4a42e46699f61469eb4c256a3a0e41c953abfaa8ef0bfa68f745e7ad35091713e5f95520da70710745d3e4a4ab1ee5fa7506ef9691517e469a71f046c8d0b34e3e34e0e3ed2d77d3477a3e51d0731d1228ca3a0ebf4e90f53aae3aa5)))))))
(br 142
(br 126
(br 76
(br 99
(br 74
(k 6 9 0x9cac4ab0bb24cb18fa03190a1538a1958a7778a70b14782d9ed4e8d15250d4e778fc8c40457c56564560e455de29c8f053a59de3ed3047c7caf15e7f8083dc7c8f2bd622a236cb576fb)
(k 7 11 0x47c042b54e2b2ad8089d92853a34fb3ac7c25d3a8a923176025dcbc2ed01202ef3e8bb7d90b404ea1f4a10bafb8ac842032d1de53b4cfb48c8fd6491c64aa2bd0323ed3103778a78fc8c5788f819314e63efb3aac43eca15da163ee2a29c8f46447bee3ecd))
(br 143
(br 127
(k 6 8 0x1dc274774fd244b862d2ceed303ca7367538a71a6c53bc8c2549d4f89d1e54e1352e3049d938951d469b14ef19)
(br 162
(k 6 11 0x5d93afb34c4065a698b1334e69ca5c3ee72af0e69c939102499ce32a72021e53a4068e0a380cb4a4a02fb9a853b4ca4a02fb12a51c65029f097d2446c044ea7c96bf12e11a2fcee51c654f23)
(k 7 11 0x14e5d24e9f14e4bb4c25e9298bec40d1a4bc8c2eaaa7d8fb13f53a2f4b13e41ca70d3629dcbb55ac84794e3b97f559a8c525c23c771ed1aa79187725a7d86299a772e95c3b91953a7c25e0e34c9aa728d53d7c314ee0f68d1dd4f230a723d2a4e535668971fc7751c5efaab)))
(br 127
(k 6 11 0x4ac90bbc4957a81afc48d7a81a9c29c236a28f959de83aec66947283275f866b4e0f0b1e26997e938d383c541dd7e14f19232bf2c829cef5b17f2ba5b141a73983a562fc8d9889354632b1)
(br 119
(k 7 10 0xbf1f6335a627c7f5fd4c2fd3a1d5253d60224ea3c852f8abc434cbf8a8d3808fb22abf4e8af24693c051555848d27acc05e3350579752734cfb48d194e85095e9fc1d2745c7aa064e55f4728e53c8d56b1)
(br 131
(k 7 9 0x27c8f11eaf11ed3115314baa3afc809f62bda651c40d3a8d9757e5912d176af55897a3c8aabda611e57aedf629c4b9528aa757f350d35389d13a5d5f86997e9d139174faab57846a5a7dbd4af0fb57cd47da4d1eb1)
(k 7 10 0x669a678a9e4a266a78c8f12bc539768aa7e56454a391e5262a9f7dc5c274c52e91a3c68e1f6f1314ee4d49f1334ec8d2e4050b125405e34724a80cd42f60227501a392517a4ec066a9f1f68093a18b191664ec06a6525018d89d789741dc4eaf6028cc8e4ebf))))))
(br 88
(br 140
(br 98
(k 6 9 0x29c83a4ebf15357a044ba0e57e4e8b8bfa9a3c5f917578cd04d8fa5d4eab056d1f3ca3d9a549032a55e2cd2eff)
(k 7 11 0x8f09729cb65984ba9d568ba3483a4e47d2e3bd568ba7429c47a5e3e2747794265a3c972bea614e47c9c5392e8123e6f0978fc8e8a0a7468bb274af4788f4bc7dfe7520e23dfe49c2bc9747c5e6624d032be0215e5388f4bd7d1715e4b8af29c973aa2eff0f68bb1c4b8974e8a725c8f3087b54aae3e95))
(br 132
(k 7 11 0x19669847a5447b165b0718e142c79184babcef69850b1431a548d1febd5fcac2fc91a9d1a1c52e19691a74ad4789712e47c8c29d1a4b91f553a838a5c3a9464ba3d8a31c732fccb48c4b98f2d025d7d1ea114e4b897478a71ac8f63a352b1f11f4b84bafca9abc8f8384ac7d8efb)
(br 84
(k 6 9 0xaf08fa558e4b88d53c8c1760e1fe754b9233d53a5552a4689520e93a748394e8d65afc5f8ab45d5e2bd2e2558efb)
(k 7 11 0xbf31caf23ea722c80a3e9723c7795e8189d25c8f8f9d415efb4990747d2e2bd1ec51de5789d5f94e3ed8e28e8ba3e7348d2ef5131919a60a346a9c1e51e53b1c57a5c5598f2d18e778569e463a34a353b4e3e284af0af5598f2d03cb152629d423155e254a78fb4e0e0a31e60e8f18a4aa5c54e0e54e2eaf0af8a8af4ab1df739))))
(br 94
(br 132
(k 6 11 0x15e32d2f1f04ac7d013152f070c550bbc09fa59de3e83901315ded314e958af25c46a9e3f230973145793ebb8384bcef4777bec2854e0e6952458a1fe6711a65a5d3abf)
(k 7 10 0xbf13aef09d24b275fa0e77b14538a34ec7c5f8af2fdf63bc13b4793a3e7fafce641cef34cbf12651beca589aa97275fc2c3ecbf1c53a4b4fb52d567fc7d3f490ff538919a7150a3559a6c5778a34b462b4e0e3142848d19a519e54f231262bc9728d8a18a79558ad7fb4e3f39))
(br 58
(br 95
(k 7 10 0x12a4e8ab274a781878a069d5789d8f8c52544ba069d14e4792ea1a49e44a895538af2445591e244977fa858a4bd270cb93ccc9392f1f4ec644595e8f93e202a3abcf512f1f918838eec520f011fea71567fc7cf63fc80c6c8387f29c91a6aa3a5e4e48cff8fa7596a9)
(br 102
(k 7 10 0x126658d38fce4558a71a69f23d5a11eab1e291a9e0608f8f9e2a7499e47789f5d84bbfd8a22e77d14f13fd4e0a7398f28f0f2970952453e4b91eab11e0bb4a9453e5392eff8fc641fecb12f1f918ef47cab3fe3231df6a9)
(br 74
(br 140
(k 6 8 0x95a3d0711e5395ec5047b2e2e14f0977ccc93a5e40dde57c048395b62bfc9f93fac840d7c8bd6523a288f29c8d2ac3b92e25c60c9d4f4b0ee4bcbdff1f)
(k 7 10 0x2bcf518f2b32c31c40eb2a73c8c754bbc4b8c725caca9cf21dcc711aa71969754855696b3a9c47996971673b88d2851ec784c7c83a3e3bc9cc1c4bd4ba485398e8f2b6731f3c8ef41c4795e3b92e6394f1f84b4c32c8a89d8fa7c8fa3e0e2a50977897c1d1725e23e731f579012ec9c939a58a9acc7d8efb))
(br 144
(k 6 8 0x45deaa7057a0c7fa9d8f2b22e49d8efb077548c53c8a7272af698932ecc57dc1c292d37f87da74a16382eaa4509e55614e5095a7925e31cf6a1aa5e2ef)
(k 7 11 0x11f12b47a3eff04fab48f8fb1c8b9fe465398f9173fc5691f1f468a147e4ea705d9164eab51e14247dff191764ebec7d9def14f87fc644e60ed311e4ebecf1578d36382be329d232a12a4ba31c418973c51e3ec8f62abc8f8c57dacc4793e638a934d233c4fb57ab4f32f)))))
(br 70
(br 128
(k 6 10 0x5494e05118d2f1f14581997274eafc6989d424a95f89323f458cc1c538ad274a78c8bb84952ef0f5839277783f9dc9705316c5f3ca9e3eab)
(br 78
(k 6 9 0x4942066725d7e53bd45399647d7ea90aabbcbf508bf1465f9963e2fe4b0925e3bcbf9989f29cbf0a7519963f19)
(k 7 12 0x83a7c970d328e0e8f1071dc978cbfc49566c7069a561225cc71fe63a5633171fe638ff31e3e838ab5fc2c5488daa5ea143090ad8f9e5563c4509398fb4c25d1e659450f24ba563f198ba9c050b1d1e3ed3f1725f0720e53bfea222ea333431cffa889729c8b9568f30a563e1df2d1de53a4a1852b1f04aa3c41b1cc2a18484aa844aa4b1f30552bb)))
(br 85
(k 6 10 0xb30a193a9c3b8ad53c7c41cef56850bbd3aa318a3bd1f3ecc523e91a9cf28486392f1f3147f9de25c8f1de3ebb142a78ca54314f2cd)
(k 7 12 0x109050a7c978fc657620323202fb4655e9507957b14293155691515a31d5f014a8a4bd484865a5e32954e8af15e4bd2457c658b5f03c55ead808418b6ad2bc8ca12a15d8a125c6992f8cabd8a25ec725c699e24be32af4e98c274c509f8fb4c8a93a62bee921f692ab4699f69523e7dc5483a3e47da62bdf6c59c88fb4e1229cbb1465784bc7d4e08f50a3e7dd45769526614e4f92e958fa7453b163317)))))))
(br 122
(br 96
(k 7 10 0x69c7d011470b23e3ed3542c52aa62e4e455aeca983a7c1567f9c95211f17157075da0223d1f4dc479671741e16af1e22acd38389bc2cab132548759cb4e3e0819e9e40f2995ea8c3c9429587a9c3c4fb3fa160ea95274a5698a120e8fb4cf13ec4aa9552c7)
(br 76
(br 120
(k 6 8 0x4dd4ea34952f12f8aa170f054c065e4dc7745c2736791a9d46ef28e4de1626b2f4de0211e51cdc9a9de8599c97a5d3a43d1b32d4ebf)
(br 84
(k 7 11 0x4ec84879318a99477a5e237015f865cc61e1234bbed2f14ea31962a67db2e8e91afe2a3bcbf43c8797f1b07da752f2f0a30790d54b089398a9225c3b93f072464fc6e429c9e413abf4b84f92e3bd1e0e21a87c6d4e29e728d)
(br 78
(k 7 8 0x25e6725f1710f5889f34d7e9710f5d8bf818bf126b14bc1c3bd62a58cb292a1a8f075f8ef25c5f9a7311a65fca65f151de4561e17e978d8ef2fc7dc5c7d88d3ed7e97978779a7152ec5397f030937d8a746a5e0f21)
(k 7 11 0x559a65092e34d4e77a8c6992f2f07f2e99691afc5f8bf29d1a14f0769815cbb29e0eab77c8420234e8f07558b112ec5406362ec5f92e2ed0b1768d83ac4778972ee0f01051d1f25c1d2e41d76c59693722f1b0d328cce3152f2f0b177825926972ed8a4852f69c1e2a79))))
(br 101
(k 6 10 0xbd1df15049bbd46f108d25cf14489ba0ebf1e2ef94a7422e45d62af7d8b18789d10743ea28a9d43f9074a916b15f85fa1f5114f394684953abf235e2a9)
(br 81
(br 84
(k 5 8 0x25ca710f27cef2fcca3bcbf78a9441d3e4b97e094c5de3254e54e8d)
(k 7 13 0xbf29d3a29cbf485155e8fb29cef17b07588a745c2fd570722e15b55c7d0b83cb4558ef29d6241d7b2113a5ebc6b27909f25e0e43cef25a90a2b07559373ec7da2a78cbc96a428ac1d258ba249b8ef8ba0e1f7171a640d5e5397f07a89170bf24c6f468bf25d4b0790858897b4cef408bf52c1e2a4dc53c5c97bbde32913726efb8783cc3d4e0f29514e8d10b78af5de040a857a52c545e9e60f39))
(br 131
(br 84
(k 6 9 0x10f12e63cbc7dac47d91a86afc5fa5f154844994a18e932eca746ce44aa425f824d5e4bbed6221f515554a71)
(k 7 11 0xe2af25c4bc0446aec508d34bcbf529292252a2844e5a72f0ef94ac4c31508d5897a558b12ace2314559768d18a2ec9746ac65a23e2a15e53956c514e5d88f3a87555a5487a6e2bda6bd9c9e422a9090b96d8525162710c543ce22ac55b4c928e30fa88559768d96d64f2454951351bce321448fb15f2d09238c8490921455a6968717da5424857bec9738ac414aa99262aa889713f40ea27338afe529d))
(k 5 8 0x2c497a2f1525e5fa1e3ee2e3ecbf94a749797ef12522362e252a5275e325))))))
(br 120
(br 82
(br 81
(k 6 8 0x8aa171757cdc8aa02fb12581a2a85937127359292f4fe4a5132f80afc496128a893c944c90981929265264257b2f80a16ef)
(k 7 10 0x1df1509977849a3d8f012029585e95f017d92926a99779ac1f6af1663bb1ca707731e5eef4cc840ef81c965224c1bddf03808a713e5398f1956894a028f1254065240ca18ca9d8211e7dbfc85b1c85bbc81a1645d0f86a9d32cd26e80857c043bca64a24e53c0c57c0495a028690d9ac6c7da068a88980cbd32bf))
(br 94
(k 7 10 0x4bca332c95880cbdf609aa6602ff65a7c4546b9592925ed37dabc4362e334a3878c132c609e44a5964cb35fea726a8a89ac065e4d427e032f4c8a70e29d0ff090fe49d154d53a1014364e879fd4e9965afc1fe9d4544ec053e4f4754555a21e84a162132f94833a5284cbe026510997c554622a9f0754fafc4fb348087f8aa8c205090fe995fa7596ef)
(br 102
(k 7 10 0xbb40535027546ef94c9494a02658cb9a85d94e465297fa847f90f53b2c5d98e4a4a332d4e252a777c0e4a8d0a76091956a061194a61e13a48c65fea7659d47fa0640cff948cb1970f196ff0ef3fc4cd3f7fca64b0353881a3cfb1fe81a9c50a1e7da06ef5d89aa9cbf3be1699)
(br 86
(k 7 11 0x69cbc5da16a124b0313a959017d824e6b548a98abfd969f1373a9324951528e3b8479e66e750a59e6028aa65fe42c7dc562eaf0fe4bd26859012ec5da168092f8aa66c211f031028b881a3c773acbc45502a384bbc152757f94b3bc3fd1e2cea1d2d0250d32af3c8819267515e81996999088ac5c65a3546a70ff5da1624f25809439084788377aec4788f3a83f8ba8f4cc065ec7)
(k 6 9 0xcb1175791753a8c0ea4cc9d96bf0ef51897afc931375f90197abd323bc549740fe5d54afc15eef29e42518fb1f74714eff5fa659715)))))
(br 132
(br 94
(br 96
(k 4 6 0x1f69528447e2e0eebb83a3455abca7)
(br 101
(k 3 5 0x5f9fc25a9d5f942ef)
(br 86
(k 6 7 0x272a1c3c9b8c5699f67711a3c8ef3eda69f1a62547d9a681968bb314f2af0f221b0f050e1a6187aed1aa7)
(k 7 11 0x20d621a71f43c5898b394aa5c4b4fb6289169abca70911e4656289118a44a2e2abf0d33b9f6314a118a7706521e79629a6af13a46a7e0e1078787f9ba547d9dc5d98aa177880865629374ecbc117154e845d1c7962c1c8598a17387d1d074e8c59bc957e1255f925879e41bc936289ca05dea11394966e47e460f32587a354ea3))))
(br 86
(br 85
(k 6 9 0xa5dc431d070f23165aef3b84a87946a9c468754a9de3e27cc707762bbd43591de1fc4aa9c77aecee2ec9d50a0453847c1e0623d42b1)
(br 139
(k 7 12 0x23e9f1768f052ce63e81a9c8588f4b576628c727562831628598a778628af23cea52d64810ef20d1eb18c8c710640abc4ea16628529cd628aa3e6ea11962a73977c3c538a7958af8387fb15de0feef1ac41d2a519dc1d526464794093946a9e3ed3)
(br 58
(k 7 10 0x3bbfd0727a42d2a6589f23c308a754976af3cc3c12aa91629d32847c0cacabcf2fb20e77897bbd2620e9323c7daaa952aa7d93e4dd0b479e55e27c8394e3ba4c8c8ca3ca3e3ed3039a7c8f15277152a70b169a46c78f88f246a731e068d034e5eef09d2ee5f07478c14f8aca3c42cf2815792f13748d5f47ac58ea1)
(k 6 10 0x14e80d141a71fac907499fe91c947789f69a2a8094ea511a23dde34d4e1948d11aa563ac48088f2bd8a3bcff18ebb3151a0c77d9a70110f2855e9d0a15798ebb40850a3c4788f50b1d6263))))
(br 82
(br 101
(k 6 11 0x8096319054abc948a32be3e8abbe6e23eaf83bec53962162af77a844a946970479c53a548a74884ebbca91de5192e4e88954d7ca2112a3112a909f449374793d41a74c6041d5d3aef13a92aa652bf)
(br 96
(k 6 9 0x41c284d63bc7c9b95642d0650abc3b885a84d33ecd61ad1f216a134cfb4ab1c63a0e20ed340434d8e8bc2d2a34c8d51a3c5590727b1f6984a52b0b1063ab4d42a7)
(br 81
(k 7 10 0x1a7174f93734c4786d3baad5f1f11f62926314ee22afb4f8771f669a4d1e2acd357c1c8783baa5037d8af0ff372048aa3da604498b4783abc7755bbc1124553a634a60e4b92f0da54923253b877c555e2ae94cbc8fc1e06bf)
(br 131
(k 7 11 0x13720d5e750d3579ac62855a9cba34cd72109323eab638c54b94e9512e5788329c57cde7215e8329c4b8ef57a869ab1097508972448957afc5393e40d7e25481926b1206bf4b89d1572d0ba34cd72f2544352e47caaca5f6b111256df6bf579c4274d3498fb34e3e464fb34cd61dcaf0ee25c915095ec529c4695e25e6169a4d2a14297232879f6af11a9d5889d2357e8f)
(k 5 8 0x1031a66b0774895e48cd363a543b8af9bafc26ed3498952c4abafd5e55cc745ca718b3742d431b)))))
(br 98
(k 7 10 0x5fa843c92a48d0f4dd62af15e26eaf55937508ab1429d46c94508972bc3bd3750a3e5e12e478e3454a859a5c97a3c90a9c25697a753f81afd1a11e284934b9370ab3c95756e5a7157ce5630723e7784788f8394e7799441d1e2adde539767209383a3c8b830a851eef12627652127398ba9c319422532f81afd1aa3)
(k 6 10 0xa123432a6eb123ebf8398215f0724a50a06bf11f40d1aa751841d62830a957a84972fd9617e77a8c29b2d97850a04509757f071de919f63bcbf58b2e2a9d)))))
(br 128
(br 131
(br 140
(k 7 11 0x1533fe4e97d4452849c9d1fb3851a95824dc3797e23cef27d2665c9cb38b12febf1f4ed1424556639460af629e5622064cb157e524c711f4e926972ee5f2d13e4b9454b4ee2952723f45658a2c9e06cd)
(br 105
(k 6 8 0x2a49915e478c71dd2b8fab4a2a5a8a92d2be4248552c525a1329790a2abd0a9235374b4ee28e9bafc8fa5d7acd)
(k 7 15 0x19ab117a8914a6692162ca46291f518c558a6457a06103a3a8e8a8a8cd0ff90af40f34731642af9b8cd3142bd6279038a557a28d4a890ef27c9a3b95e9996aac779522bccb4c8a32bc2255e11a974552765a069d206236428aa4481820d3a8dd559657aa54a454a2c0c4865254abd8a26a81a4f55133155e92f07594b2c2265ebd4dd9a3342ad4a5ea24081819253a4888966ca44897a4553a62a665abf)))
(br 95
(br 101
(br 102
(k 6 8 0x778bd93a8c4889d06b4ec7cff46a9c49cef948ef14727448a893a59252918ca941ad1f9282764e634a54a5048d9164e97449dfe8d9c4358b28fd34eaa9)
(k 7 12 0xea948a74ca447faae1fe39d451b0eeafa389946e4e47d2ea904364ea327d22bd07f07f4c94a408ea1cd1b1f4b82a47f46c7d4e133510974ccd42ca2aef23ea091aa9a391b3fcbd4a431a525e8a0aa4eb75152296be5ea536124659e5e23dfe26aa92952e1fd4e9914b4c9528cc964e9d))
(k 7 11 0xa53149d2328110366ca433652bd15e0ef23488655492725d1f1234bc0c25ca991abd3a0ce4bc0c4b522549dd8a45462a2a96a4481a2a48c3feaa9f9387f234c54ba757a991272bc49d32bd11f5391993c0d3a2a2a51278192718a778fa6552252a325e9392f51c0cbd66c945498a4dcfb3159a26eab24f2926e18a7793a665a3144cc54a95784b64e8aa657b1b))
(br 119
(k 7 11 0x9697b23081a768a9699a5ebec7da2a2ecc796a642a68a4645eb4d9b25096d0e4215e81c851512f4ccb4f23ed524b4cd8cab449d3a6695249c3b90693b36321524e99b471225499a4a5450b13299b614ec9df6cb)
(br 127
(k 7 12 0x57a751511934d26cd0fb4863647c8d464a284baf642fb97a640f3151f7214c8a0932af34c8fa35521268fb348f95247d9b458cab426e1666f93a3c4fc7c8f9de3208d3bb35560953b99b1f6988d17a7528a2a642a514acd1274f95e63a55f6c109d334a9538469632702c51e8393b3632335470b14e99a2f49d304a94fc9df6cb)
(k 7 9 0x334792744e8cb66a34252cd65983190773c8793364a0f28cb3582ab0cd4f84aeaecd60b4c132ad3c8ad3052a5887715617a77969851540d46af14a6692f2544aa5ea54c855a958227d370929fcf31f12747d3254bec1e55e1e63ed324e50e3e97c655ac7)))))
(br 102
(k 7 12 0x3053913794c95fea10c17faf417e9914269a3e4a0993fa9c7723c464eea134d831f0ab5398e87893a657f030a75f82fe529d232b10a915542a77fb2c6285e997391a687ca4ca2f4a1a6f29aa88598a99125448c54cd6442d122956221e9ba3ca762ce44e5a651e1e315399bca5422729bd6d0b27f0332c9aa7247c7e3307)
(br 96
(k 4 6 0x10b4a44ca52a752c84274bd2960e34d4ea3)
(br 84
(k 7 11 0x81a36bf08d34d4e2bc3ab1ca790ab42fe06a317e15a75142c52944858a4cafca28833a8715287162ac55e2c4bf18a2bcbf52ca443d5e53d1e0629c4f94ea308d92afe3f0712128d4e1d5210a3c1d06b105d4951a1953241d47125a8941a2bfceabf4e890a7458abc970834eafd4acb)
(br 78
(k 7 11 0xa317e990bf6588ba8cbf1175197f1f83c645f855c1d461947da0e43d4ea311f32d2e9390781afd32294cb04cc0e0e49d96bf0bb49c5397f0383a8e5247c87a3e162ff0eabf93a2ecb11f4ba0623e4e40c53c9d4632c81a657f078cd448d8bd0975e897284bb57a07290bf25d7a5790f81a660e21e5fca59721)
(k 6 8 0x15e7515e8594e1c4a3948a74ca94628bd15e44a944b95e53b15460a332e5232d42a514e2fd468d8af234a183b164291))))))))))
(br 127
(br 126
(br 94
(br 120
(k 6 8 0x4d4538a749d7e97c544854e5d98b2b0c55f827e4f0b9a8cd9c9334d5312632f8a87510b650a7aa97735262a4869266ab153164307)
(br 105
(k 5 7 0xf73150d09f5f89c94d1b3bc7c19e2a163398bbbc162835f95e4b890a4c14c834bac67307)
(k 7 11 0x276631524293c344c5095253f1f065a754e18a631cc674bcac4351f5c94725d35032a753e99033a7d3ab99883392e93893a7d325ca7425cea334854f906a71061cd22c5a4d5413e3b92e2a36753a64588a725d3ab99883dd4e5fc952b0469ad3e1bc8d5392e2b4ef1f8488ab34cb4ac8abbc4f94e5787714e534bc7e7323)))
(br 88
(br 160
(k 7 10 0x11713132cea56c1c3aa2f2b057996959d57e20cbb55aa49584992e57c1da615f0755ce449e0e86a629582fe2aefab90d17f2b5792b81a647b85dbdd0a25d070ad53cf465bdcea46d234bc77997278a8499ee832ca57a9d8b19)
(k 6 9 0x24291c244b90747da73915214e65c8e1234e72751079091f91aac9e841a167229d5649c939ee4b89753c8c20d2f2f3ac641331f32d1a2731f55832e62755f820d2657c1c838af8bbbc56c7da735))
(br 76
(br 154
(k 6 7 0x1074c47b97f250cd3bda64543bc2cf75fd24979ee5f8f11ded31eebfa985fc2c5fbdceeaf1515390d27d3a1d48d2e5a60bb29c7546ce6471f)
(br 160
(k 7 10 0x484bf3342160e86a743bd0713a8590850cacef66aec5f8a12bc859092186869c84cd24ea387542afe4b0b0b32fe8a868b309d42afe4af717e83892b35de12f070d366bbc7bafea621429d434315590c1c33542ef93c547797e25cab34c20c97938913bafe923bcbf0e629d0acd0f753aec5fa0e95a5d42c5)
(br 98
(k 6 7 0xf74bcc4d315551d2b908a919c4350a8307753a4662bf17e538bf24ea7488ada3e972a21ce3ea79591f1ee970f793a9d7719)
(k 7 11 0x2462ee32951ee4ac9ca621ae465dc7c5dc652b5105fc7e623de32484d33c47bc644191f4fafd0a9d25683a3e29307133aacad1f9084ea167b8a78fafc85bc6628684785b538a74b8ab2fc979385792ea73bc7c49d7e14e8d17e6992e778fbde32750f125ed383a1a06777cbd278c9191a65fae63f15))))
(k 7 11 0x1252165d9ef3913a5d907435651df0332cea27448e1b654285daae4aa91273aa2e13e539ac7794ecd5d842a0cbf22ea711753b2def1923e47d4155855c2c9d1318abbc2b6722b5731f6985db342ccf29d7890b3dcbb07545de2930f1549eecb0afab456ae5a625e669ef3991c7d1b35))))
(br 134
(br 101
(k 7 12 0x202a904fc9d3a2354f191524e95efb13a13aa7468a940441a74af24e46a9d4a49ca75ec8415194c9d3a464a920e9d57ac44ea322c5f623254a9d42cd15e1228d27229a9ccdd06af8c93714f4b125a0a6b4387bdc216323dc15f4d26632a7488af24e832c44892549d1941bdd522a4a71424c8a0a6552f7668b92d2990c618d3294c9c29cf74ca528d0994f87526516534589334541aa43a8992ac653abf)
(br 131
(br 102
(k 5 7 0x489065d860cdecb292524a5a68cc7c2fcaab4e52bd)
(br 95
(k 6 8 0x752446293b2510942a9c4f89d2a49f5389f275731f1213a8a7489061ac6320d3a21494a44a2885909d58aaf242488459a7154a42e69a51e532129aa3c250abd)
(k 7 11 0x9cb4c9fa3f192647d92e698d346542558851336394ea115669c7d1a216af12f1f4cd042144b9069bdcd42142a5056df6853ab155e8fca4315f669af44ba326988b1a66d0bbb2c2469a14b2a1294a75420974ec64d38f842a5d7a15541b4c4ea2a2869fca6129c89bca462d0642fb2725dc655eb1)))
(br 96
(k 6 8 0xfb47d8e8d0ee2ca94a854ea52f44f90f5985eacc4a54a5ea9d4269bdc478ab538a14c847aae6a1428f13250a9e5229d294e453d0d7acd)
(k 7 10 0x47e82ab43c87bdc47d5618aa750b34628a73dcc5669035486b40d1f4e8a957afc4255e2bd8a2bd274e8a511fa0a64559a634cef2966a3c3dd4a2c606284ab0cd47b4e3e43cd35e90f29aa0aacd31a6f70a14cb364a2842853ab109aa0e3250bdc13b4150b3686ad))))
(br 120
(br 102
(br 148
(k 7 12 0xbf18aa714e216568085da848194255833a8487c0d4e8d04999eae9b877a6e678ba964a8f12552833a9cbb0a7528bb0cea746c95425e841a745557a13aefa4a9d0b070a717b3583887a9cbb1265dd5c4dd1e4dd4e5f9df0392a6440477a0ebb4784990a672069910abd11ea183b1deaa7553b044dd661547f10aa292b9a89119d0f92a354ecb)
(k 5 8 0x2f49914a5ec05190c51018cd354a274a6aed332520e6585298c62c5cab2664a42e3335))
(br 94
(k 7 12 0xa72b45f827c771ac35afe032f4c98208b9388b8dafc5793a5d9294289d2ec35c053321838484ce849829f090ae4994f89f5fa743ca1260a9d973502629f77cbd323ec1e49f97bbd5a1069f10b3150a27d332114e419224f8419749aa7d32bf839070831ad3b27093a2c9f4eafca71fc1ad3e0d69f4ebbd9715)
(br 98
(k 6 9 0x29aa514a9d1099aa533d14a5793abf15e5994e2573d4794d4a5350ea855fc6c5d88a8bb4d578a52845354aaf9081de95ca69aa11294e8811f4959769aaf5fc1c2bd4aad)
(k 7 12 0xef24333035d365f014f48399611677b2d7e14e5fa15024bc4fafc23c7d3c92f3597eaf25e4bcd62bc9f29cf213f070ef4193e5729d7ecb4c81ad3a1f68324caf13351e524ca869b07023d2635d360e11e9318ea177cbca688f2655e14f4d20e23cb392a750abf5284964297abc909decb0af24ecb908cb97d3450a0e2bc839df4d97a955b15))))
(br 128
(br 94
(k 7 11 0x12921f390bf4853a05546c255a09daac860e234bf08d879f64257e9d6584a9ee8d60cd443cab23e77a0ed32fd22121879a65fa6449d7ecb4e89f43cab12a7bb4d8215669b049194387b2d9b2515669869d35391f64b9076988b20d7f554c8fb077a75064895545afd9715)
(br 102
(k 7 11 0xa6c64838d360ca446e82047cdc60a374952c669a494d330652930ab49455ab68215223c48ab4c18ca969a4941dd1ac194c7c23e1e7d9192322fd52a509cd14ea4e53d52d7e822468ca9ca28a73de4aa91f62a57e48d2f47d0706746a9cf78ca969a14a23ca746c644794f0f15252afe52cb)
(br 98
(k 6 9 0x54a1297ab42329da288cc7caf9091984c1c4d60e030c660ea5a68a52c55a0bf25c79599df1f4cc54698ab15a54b4c4893a54afe3e2b55f25)
(k 7 13 0x4ea0cd321e69abc50d061ae462ce1ecb21227dee485563dd2129a8d505a71f0cb58835a7c2fa5cbf24a97a6a4969a5b1f6930bfa69f6af135879f6504418f3355fb2d322fc499353bd5e8f097cd53a2acbf3ee9a9909d8c9277d841a4a9d264489534d5fb2d4a3bc2ad231914347d374be329924e9ea5f410fb0912047557c650641da65589f132af32cf3351a66392665ac55b15))))
(br 94
(k 7 11 0x27b2b53c3cd30a74691f6992b62afc2e487a552e3bbec8a98a315f62bcb169c1c3c925699233ec13e792862ad3a68628f75994f0f0c557bec7d892a5ec577b4e6aad0ef508b3a9c8d918a7878f7698599de8d34e6ac109f5f8fe2fddecb)
(k 7 14 0x832ae32879a73d075418754687b9d5a655cd432eaa11e65a54f72fc34ca1979ee13e615f9f65da68fb2fc116319de3f9a65da6a3c3ecbfa6b2e7a2fc13792afd4a58a3c8c9625fc1c3ec25e9bbbd06bf52962cb4e94925ea127aab3ec9ea5e7bb4c0baaf3a95641da632df73556c542562c50b1b08546c1ca48d320d5ead9a8539f71f10f9e88d5fc94214bb46c1e52c5))))))
(br 133
(br 126
(br 95
(br 94
(k 7 11 0x127127aa89d2e64a911493a91f4bc98c9d3a9f23e9794193c049890d4c91f3de1229d273dd732309da1a1a938f183a3e21af713f1fb188fa4f4924e8da1a13b0749de29914e27e4eb9aa878cbd1f2925cc9e03350ab9889f13e47cbaab18a50c6c488a12e86b4fbc69227c80a3f1b085358913b906404ff0d1ea98a0229c7f86bc53210a9d46e121fc8b0574ea0c3f8ae3ba441c53a51a7d7347)
(br 76
(k 7 12 0x4065a47e634d11b83a5e46cf193d049389f8d8f57894b50c1d6ab3f8688fa1a92a4496a3e9f404bb5924a98a1a8f92780c8c8fa62969554b61a4b478bd462a5b014c45cc7c7aa3f0da68579ea9d24b1b1eaf110a20d257bc36834710d7ba3e49c49cf146cbb0747c93c36aa09d7bbd40ee75276ab1f4f8b923f1b15e7abc45c94f0da390747c4a91f4ec9e0335)
(k 6 8 0x4045c9ee83bd433469559522ad731f07aa069d3c92540d5341054c360e4348da1a75a3896a6b1f49e02b1)))
(br 131
(k 7 12 0x21a831766288faee6a2bd7a1768f0c59cabd6204e9545e9d53e1dd5f2115e47a8c538f52ed1e22c9ca3c8357ac682ab13a3d43a8b92a50655cd51a15f4756457cd47a90a1ea9f9aa0d3205f1de6a9f0eeaf04ecbccd4f92157a0d7af115e5255a808ad9c97220256d6456ce453ae42b6b229e73414692f031d0b3953c7cac8c79cabd620919cabd7a4bc46d4f1f0753b890bc4d6af0b997a3d32d3)
(k 7 10 0x3c497c8c938d37b8f18ba9c7b98e27c9fb1d5645de2b318e2af350bd3babc58b1d561321628d47b1c3357a58932265422733f1b486a651aa79188b8952f4993babc4691b4c9314d4434ea5562f3958a9c468ea4e53523c808ea774c89a857a543aa1672a758b1da71f)))
(br 122
(br 131
(br 120
(k 6 9 0x5359a9fcc45597615f2f41cb48093e26a9f6692d4d57f1b09f51d7e45ca6a64bd97c54404bb4693a18ea52a421506af9784593777c04bb51853946ef66899c057f29)
(k 7 10 0x3bc6f1624ea1a1768f94a0c4b5151decd41897d34565ef0d14ecd0a377af673371529c99a4e515a089f4e458c542666a4cd47ac8479e562bb13ecd96aac5489f96896a65014a59a27ca094921b414cd1e2abf12d25ea3c550625a4fd1a86d64f715e1f48d4b51e1d58f2f13f53b3672304a94b53933602d3))
(br 96
(k 7 10 0xcd1728334c878a728dde28e2ef113a66aac598b38b88f21eb3579ee34c78c5c3366b0f2629c887a72cda0c7d4e26e8326ea12ac3348bd366245e5af177a6434d8e2bd0643c69b1c87c5d1e45c9cbdd0f13d50a831f539254b4ab3c42764a96c3c78c05dea516787a3e2acf1579ee04fcd5e3170a19bc3c559314253950c7d4e20c14630ce66ea127a51aac4c66a29c8791bc5debd)
(br 81
(k 7 9 0x4dc40e0245d3f1f0bb8f9172648faf61ea725a29e724dcbb5084ccdc5ece45e829cdd0f438785d93f430c59bce556033d2d5794c0429d1a29d374c9235ece5e2ef04c97b437b9251322b8bd7bd0e1e0ef1f4bc1dd7a2f54d8d91f92cde02bf)
(br 76
(k 7 11 0x12d21e779475f8d32fc77cdcb97bc5446aa443d0e3bcb37b90f47cf74dc8ad1d7e9d050c3c87c7d4e13a8d285de13e33a75295fb344794e58827e3e87a9d9a7b880cdcf725a8aa0278d1d7f1b09d778cd508b34de1e699012348a99a67152669dd7e0874e99aef11e4593e439293bafde32f)
(k 6 11 0x11787acc1d66e22f3587a9c4c4f13aa52bf0a59b88d274f22033743d2a5897e284951376997e43cdaa5094ce50a2ec69b1e128d11710e9aa2e94d4494c251a43cbf52a764a8f)))))
(br 134
(br 131
(br 95
(k 6 11 0x214af2f4a6a864a490d052d4667e2640999f9ad4e41a94bdaaa443363e509595054d428a32157a9f0cd15f1525a5e95ef14c834d054d5c45caf50b47)
(br 105
(k 6 10 0x2422a49ba1562af25a0aacfd9aa78f91e27ea327f2157a44294bd9f8244cdada9e3e03bd6ceb59122bd146a557ce41dc506b6a78f91e4855ead)
(k 7 11 0x4fcb44e4df1f058a3c66a7e5a274b122ea557a0c3789f23c52abd064fc9fa9c556662967e838c88f0a32c672af09cd655ef73366ea119a4793e3348f19a9f96866a7d7a4e43ba8e3794b21048d6d679fc644f97621c8f48cb63e14a4cc842748f30ac4a357aac294de6690e274a3478a111a20d3252cb53e4652d26ea31564cc855e156335069f2bd7af1)))
(k 7 14 0x9ba8d5f1715e264c115ead59846ab4b147b1c15f434192520ca70994a55f37509a6f7051c654e23d8e29c94ab251c954214eb133414b212c4cd6389d3354ead304a31828f558a5a9cc769c7c13b019ba4e0913ba4e9bc047ba7d4628f2d12d2a6033705ea752d80c9c19a90a2b414b68e19a694fbdd324b42643baf52226603370ac932779bc7e36bf))
(br 120
(br 138
(k 7 11 0x17f2f117528a15e850b1c6725a49a74359312f942bd4c84250ebd09ba4ca15283c9fc875ecbd5aef08540845d5f2f485326289f1554795e20d3f2f13e51d5f211421d49f42afd4a484908831ae5ea5568ef25eaf1069f14aaa8b911699a38264cf474fafd7b07)
(br 102
(k 7 9 0x10131c9f862cd61ea71328dafc106a54f842a94bd5f89f1765f96d20d3f2d2724a57e4e53ebd9ac1c28e52252c15e85697a853144c84ea034d8c90194a965a294bd13e9697b07119ab97a265294653996a8c14f295eb066aef)
(br 98
(k 7 9 0x569473713587a9c8dafc2528bcb54a122429dc875e8abcf52d2124a67a21e5abd9c8528af28c875ecb55aef11a4e846a9cbf4289ca9490a727d2755e17f2915e51ce57a4bc4795643929252a5252bd51bbcac92111245a8d4a28d395eabc5e8a580afe5b07)
(k 7 11 0x4ca965ebf0835290a0d72f0ee4190b215785290a9d5fc1c948ad27ca30d6932750a0ee35a8cbf2854aef0b329e1e5f825f5524687d0e72a327a97894d0d31538a50d6a33eb05de14707755d0c41d6d5e2ad3f2115e2753f2f0853a85cc868e4f8a4aab2780afe0f35))))
(br 128
(br 102
(k 6 10 0x49477b1441cc7232ef146bfa685198e53c7d56a52c41dd1f40d7e4b4bf7784694aef60ca429cef23e35afd4625246bbd82bd)
(br 94
(k 7 11 0x13a27d82ef092a8c9f21dde28c9d53892a74ad1354ea52c141c3c29e1e3063e0871de12a30468c335a188751b05de1de57cb60eab09f8fa0ed31415265a06b3165a912525298a9a89bc0d2792a75320ef1f20f3523f25116244eec524e83927929ad46bf)
(k 7 12 0xef1ac778d24990f34d5e81a3c2be1eb304cc3d1a122a51393c9824ecd5415589098e4fa65a71f15e908ad548ad84890c7caf4e813a8d2acd38fa9c8789d40d56ef077548236124ecdc9bd3606bf0bf2ad4aaf928d30778fa0eaf10706152a8d56ef08d2c4a547929252a55189124f234cafe5ac5)))
(br 94
(k 7 9 0x87182f7598ad142c128d4f0f26e51c216870f07748cdd46bf0771729f13ebf9683babc304a387a9c2449f51afe4b1f125173438782eceeab0c5569433726e51d3792afc9c92992c3d4610650cb4ab829907474a64a50c8d137a1aae839ac3d82ef)
(k 7 10 0x872ac87956509a63bd1f469d4ac8a123ed3a68c73bd56a50bf3be525892f1295fc9451bbd4a4647b88f58cdd350a54d55626eb150bbd5b1511e26f0f5397e4dcab7782355947c5c3bd46ab52847ab453c6d620ef2fd0f2748d92a3c878bf29e3e4e50f77a8e52c5)))))))
(br 126
(br 154
(br 120
(k 6 10 0x1730709f5cbbc478cd959212aacd8389f59caaa568f7aa1aa721a19aa711a4e99a8f9595b09d156cd47cce0e13a56d325cd45f617a60932751325ca75debb09957a9213e2f9defb4357b15)
(br 125
(k 7 12 0x1450ca4ba7e698f225ea2b90e64b95290a74274b9a491f29666d253215e77d0447d3e579de795ec545687aa0ccb3be8251cb0c7e72b107703bd24d24ca54b94f91f17227533494788fa3c5ccb45c99c23e929d77832d7c2c51f6356d5ebb054cf42bd225dd6e829c8579469527451d638da6428d1bb1af692f7)
(br 105
(k 7 11 0x2bc2c53d57a9c538b14555f070a724d72274b93592b4f44e9ef493ebbcb19632b57212f4fcae922bca72e41729329d1a4bd02ad07f1ad4e3b972991de0d62fa354e14ead5cac4358ee5386b91a8e731f)
(k 7 10 0x65c345d9632b25e4357643563070992f6929c89d2ecb15cc7c13d57a9e5629cb9264bd1d45cac63e21aa727b2b13d7bbbc5454e7b8b931c8f58c7d1b2316615e47d6c47963330af589772d8393d4548aa3dde08f4c972bb08f3354e23ca358c8e3eab))))
(br 94
(br 172
(k 7 9 0x59bc459997251e215f2d599970d1394952da384fbc44e55ed399c1c9ca4a1eed33c4d64e49caac9cbc58aef1515d8a8abd8a18b2d435eefb05cce54e274a332d3e4e43b8bf2d4b829ca73918a1dd772d558588ab5d98b2d7d8a3051ce5de7f24a122779cabc970a33ba7da71f)
(br 160
(k 6 9 0x1154952b1ea7b907142ef3ee2a3dd8a2147d98a8134d2429e561628313e9734e0e3151513e46e92f77d85562af177a64929de2c499b151583857b1462d465739)
(k 7 11 0x23e4e5ded30af1069f8393977bc4fb096a7df64e5a63ecaf272ef789743dcc54569204aaee3f2d8488acac629a71f9ca04839de172978f81ac8357c1c334b99ca12ef6991f315152aa5cc85f61062f95e53cac8a95efb1153164297c1c4565e66bbde29308ace656514b914e65c263f23)))
(br 88
(br 172
(k 7 11 0x1a70725a3bc4663ea7698d309525a9c97e3ec708fb4cbe8546ab425e0e7789523df6bb1961265799719479f623d072470d15efb4290d3ed8a4b5232a2fb7aa0c4e51e6588f77865a1c9723e3e11f699fc7a95e831568f2e8794650275)
(br 160
(k 6 10 0x21a95ce4a298b1919a3ee2a2728123c23d070d6287da65ea9314e3eca73f8559a641c1ca732d5e4e4ab77d1c6394e17c8329c41b2d5e4accb478ab14657a3ddf23)
(k 7 10 0x429965095f391de57a3ed323e959eb2d08fb4c429426595efb9c895214c58ca04aba3e95895106c58c82be731515f2b7d92b09d77a0e7da1a8369a4c20d5e27a8f0af9cc55f62be5614e659394251e752ee3e23e6594557ce48fc65df23)))
(br 160
(br 70
(k 6 9 0x32c4860e516328689d7a90d11e4ea147791f250f2f59ea9c479f631c9f24a8f8390740c4cbd54e465254f52d132f577aec5163256ccb8684faccef32e4a2edeaf7)
(k 7 14 0x559a641c1c328ea46c9d5150d428752750d7aa9c1e24b942669ea8f959214bca38387577896a5e2beab517daec494f5599de25b4521af57dbdc3d54e2b72f838d324a28deaf12adde56c8dd25f7151ee4650d3d5071fc48d9aa5a3d4e2848f0f251aaddec5))
(k 7 11 0x47c7a92abb1de255f6869458cbdc3dd1f2568f9f6bb4ad44839ea90a1a3ec51632a78f9512bd0d1f68fc845163f195d847e8b191eafb7b9d4436664663e47e8a2668fc85453a9331731f5150a9d23e29ca4bbc97c1c519731f69847e967bce5f64bcf578c549c91e1665dc7dee47d2311e257458fc654e2addec5)))))
(br 122
(br 135
(k 7 11 0x27a7bbbc9a846a9d628a9eecb04cb15153f9ef2f03c91b579a8aba8e970854699a54a6aa758851df69726e8f13d95a9d8a2629abedef1b0bb47865983595e88a9667f529524f45ec54a2bddde23460952669e4548f2b315147aec4199659bde6b25)
(br 93
(k 7 11 0x959f677d3477af5251828aa4213a60cd66625cc5156ef11e4bac44b8668d7354f8af925a8d6535478ab77a365a121335de9909f23cefa0866bbe528d18a77af41073f908ab25d9a336560999693b2133667357892b2a25498b3f15157e5693096a353f470cd9fcd5f707)
(br 79
(k 6 10 0xf70f154c545452e919f67884be2af1a6a947d884bbd1578af41e210e90a5cf14ec1d1a14666c55df4120e7b9078f8a704ecb60f1f55a4625a429524ec1c1525f8dbddf63bd2b242668ab4ec1de335)
(k 7 11 0x26e10a7f7dc6c5994e779f6c132c8f8ab0c166bc5de2843c4eeab578712149928278abd2f070f73ecef60878952af14278bbe0e65853b04589decb2662bc5393aef9084eca454c565e1848d2a28abed6307aaa0c32c58c1d2e3346690ac72a48d8a783b140b1334ce57cde0eef5084552957c6c2a6528f91f2bd8a8ac1df60a727457b160e87107539decd12641c8f628bd8acbde32b))))
(br 134
(br 101
(k 6 10 0x27c3352e152fb4244ce0f194f91957a742a54246a9c2325489cbed4a8357ac4296ad439424652e0a59cbec1424b906a59cc655e25c9294e4bd2e1ef7)
(br 131
(k 7 10 0x1564bc7c4663e9d26a69af42ac978f8972ac9c9e281212969e2bd57b1418a5dcb51e4f91934c4894ac5578d3156455094b52f5b8fa8c1562b5a6a70713aa5e3e2845dcb450a744192d4b9f6464c550a151e34c559a67d9d41c5f6bb25a69a3210b2d455f68357ac42529aa3c9aa7e5a25c56d564bc645654ed38f97acd)
(k 7 11 0x3dc2c65a5ea3e47d4e534bd7bab41a6bd7bb048f883578cd608cd92a3c9c8adaf54e14a1a6a71722c4bd2354f4b9cc263e1eea50f727e5a57ce5f6a314e2bcc57d89f2f59a29c87a3c6391e2a44994b3957bed6226a4294e97062d4c5453f5b96bedef1b)))
(br 120
(br 138
(k 6 9 0x56bbc294ad92c3c5e95efb1290efa3cd54a3bd7a0a152bbc4e95a1f4831ad4aaf2f64234cc50ad3144989f35a96c72d10620d3e256aaa4da662af65f07)
(br 98
(k 7 10 0xad21f2b05ea8c9acbe12ef15e1df2d56848a525eabc9cbbd46fb0a357851abe6a28c4790acd9492981c944294a1de4795ea519b29928850ad2ed1e4a5de8d15e15a8777af428d224b8a31126b5791ea596877a8ccd0912ed1e294ab77cb477af48da562f49693a891565dadabe6b07)
(k 7 9 0x40c41ea277d048390728dde1df074e87da0eef5d92f0a384bbcfb0a7276663bc5f484a394c1e6abd05e8bd53cd60e41c96bbc53a0e77c941dcbd83cd57609ac954e304538a750c95df0f1355388d204a517735478a123cbb149285a6a777c1e52cd)))
(br 94
(k 7 11 0x83a344b95628cc146a0f3514608587a9e360674bcb60ec51823b8ad3063e47c8f93762abe0ed30c59a94259c56b145d8629dd465649f658bb60a865a2aca52849f10a4f8671fc771ae72a326a8a8ab62ab4c16989ace61eef)
(k 7 11 0x879426990721ecb3a91b2920e65ac441cef47da65091a049c7d4ed3142a38a149bbd594d562ad26a69851b4e3e0a78f8ad57b4e0e28456b4d0f77a32a50ef51a5e8d846cb60e41c23d225188357ab54a0ef46ce51b047a3448a965b07948ef28c4e91f2f0a787c6c25c4ba948d96c1e6ac5))))))))))
(br 94
(br 127
(br 126
(br 95
(br 132
(k 7 12 0x8ea469d1235d23a3dd1f315a691a5c224a72c52e48839cac4ac7d3a1124e963315a890d1ca4c7439cad424ad1d62d2c475124392234d3e7bb2c436429292229cb2bdc5156546a74b2b1441ac65621a13a631ce3f4b48d3e85)
(br 164
(k 7 11 0x54cd64f8f127e3688a7459815d6691a9899166898e95359499a3650bbc274913594359c1d3f153dc29caf358aaa45662cd3e13e6b20cb334e4b0b0e6274898e859cc4cd24a938ee690b344c74ea4cc8e9ccd30ee4cacd2213a631cc274c6398891c56755166f1073888eed34fc7c42d061ce5646c9b90f0b48859a24274d3339ce3ac5)
(br 92
(k 6 9 0x1364599c1168f99d3a7b98c274f7379569122a88925358b142e62454a6a622175588a161a8309d3193191883a1a9285d98a75069f)
(k 7 11 0x49e1a95c4485a5614ecb34c85a0e8e1071514b418cf0b4fcc418a911a4ce2cc59c1c32d231f9a8c50b3aac1e3a4ac42da74713316b2333c766206741aaa10f4769cc48fc76228908fa7e2a09127e0e59a3f3518a13f5583c764229c59906b112341b144fb4c9123a4890d42d23418553bca7494235065997d3e9d988274d34fd2d69112588671a69f216834ed562299))))
(br 105
(br 131
(k 7 10 0x162ab147589391423a922535584be730b59a1c23f2f45692474b99082e65e1aea71542c35906b19c83ac84486173978abc23a90a84ce5252156846cd55544890ab61a2242e4cdada9615a5f1acb3a9c544752147eb620c439ae962664997cb312a6ba9ac67297)
(br 119
(k 7 11 0x8e84fa3b4798ac411d3f84999d2ea19c8cd9284fb369223b371068726e9708397a7e63150cb4f89f4752a24c570674da7c2993635a5e5e25c0aecb9c8cba4a7d9a5144fcc5090cb3f8933386714d2f3958c7c98a9247612c5)
(k 7 12 0x7ba6c8a8874de167bacca98a3d9d3e2cb377bb2c4850920cad4e66e2728715a9cbdd970d13612363599172cc2b9151679787558ce4f133a6c909dd5e16739166911229922e2e48b9729335869474ee6722e1d431c84d63dcee4dc979ef4959ab52e3341d99c66c6caba5eb3242112674a833a556248dee9b2aa8b96348caba8e0ee634b33b2d3f1f)))
(br 120
(k 7 10 0x23abb242c5098c75766284f9774b4be2aef2169890b9c85793234aecc5908658b34f8cb2ecd3491764fa6465966b98ac1c4d5762cccb1669f1964cd7669a4819d9a9319aa714e19d0ebb0955d8cb2659b510958e8eeaf9c92f48448d3ecb12e4f93566acd731f)
(br 145
(k 6 11 0xc54352b1564bc7c7ba5677858ad458aae3f3921b21097979ee08d25caf3dd3653ce4a5a9a28492a34d653c263ebb046aed0e4f89f47458a3ab52628688e99b398fa354ecb)
(k 7 9 0x8733cc43388399ec73923e5388f99dde19e0f0913123f090b1499768fce50e40c95a3a9353b2c7b92f2c67219a7ba4c49a9c589ee3dc87499030cd8ea4d4ea16591d1628ec550b29224672f723e15c878590b669eeb5598b14848e99a58acd5737)))))
(br 120
(br 101
(br 138
(k 7 12 0x4a83cd4e5e9304586b4198d3abf0f22ecd213a5d95a794245da645d9a6a60ef4ea0c91404ad26abb97a1c34a3a50d07a9a9c4e9092e4b311ba3bec48e92275731f0b94990659c1e6a2cc3ca4c3c9554c532535729d9387f15597a7a98a74bb25e830b1c7d279ea5e9348dde069a4d1c4ec9da69f)
(k 7 10 0x14e9c893a7d730116610a7f20e1a67a8d53ca49490f2344fc7d3a27d76425070d24693f1f538a9a4690a7c2354e47d214f9ac4be3e84a1c34d3e5389f1732f4eafe03351265d91f2028f8bb2746b9ec244ea02994f81023898e5247d329d5f91f25240d2324e3e950994e916bf07f2365211b1f4cb354f1d))
(br 131
(br 138
(k 7 10 0xbb2bc4d55e42d774b2a68590b5d93542d5e2bc992b5a72115a4d4c534ca99a66b26a2aad3b3a0d5e25c77a0d772f10b458c669821c9985a2cb3488b9266020ba5acbc2d4e25c9330b41afc3190654d3b598b329298a0e1617f331772f4c5de212832cca49c43190659a666a9f)
(k 6 12 0x1772917662842d5e5994e5dce44c68eb913e9990885d5429d6620cb35db3434893a0e16bf94820cd322d7f2725e4cd7f1f099d555b949720d6d31749f4cc860335))
(br 96
(k 6 9 0x1debb1de0ce5dbbd4316653b365255d430ef47eaea1a5447d772f80cd47d8cd4bc4e4ce69a563e8087926e958938f8937da555e0a68da86953354f1d)
(br 86
(k 6 10 0x42ee2a191f0794f92e25d76ef97c542ee5e25caf27ca78a895808538753c8972bc498ead34ac7e7215313eef8a83aabc9f29cd73d1763bda72f0d3216af40a56131d)
(k 7 13 0x1f68fa42af23e66acca714e62a164253ebf0532568f9de6309f779f6d324d5e2029727d6634d5342c84a7d7e06fa994d231ccb312a66a4c335669f53cf43bd5e5994e3bc9b2cca74fa5e1d4a9c0484a7d7f152028f94e669154744ea021a69d9a8d38aa7d7e10620298a0d3e9d22a48c9380abc94826d26a127e2a09f4ec75f625c9b1724da4c9f8fb4c4d49b8f91d203357d84fc744f92f1577aee5e99)))))
(br 132
(br 101
(br 105
(k 6 10 0x8aa7a58cdd2625e58a4c97a6c86a4aa17b9fc143153dc3aac67280a1c7ba0214b5aa6d62bf0f242897a46790f3178a842996024f4a5c5e3e9f)
(k 7 10 0xbb1e44bd265dad420f1522a9d2edf69f0206032f1171d0798a90a9f4eafc92a2a8e83493ea73de1e7f018ed29d5f84eafc870c649bdd42176693dc4c51144926b10892c6728086948d7687053c752ba1a4681afd6a9b11549849a1d6a2444f91d9ba757e21df6ef))
(br 96
(k 6 11 0xfb1de1269510af74dad44d6422d5ee2020ca30c96168720250e1a11a87081a198e4af7879f6b3167494a14d8a1538b3878ef7daec25eb37b8ef2029b202b343887404f7136a5c7cef3ed3ed3)
(br 86
(br 105
(k 7 12 0x92cdc8fcbd6610758aadde7f04aa5e6549abc358318ae349e48f9df2f8a846a560241d2f6293747dee2ccef0831ad0a39a4c214779851a107070a641cdcef3c95d62972369789b2ce3e22a8fd2c8fac5de23697a4c28f3597ac5f69f)
(k 6 9 0xf71ee8aa6a62a5c2ba3cb150e4049abdc589eec54bc3c14758cd52e4bc97a5d8afb18a31462a0c7ba162cd8a798784d90649b15f6af09b8f94e20c43acca787820f3546a1c9a98a77a5df6bb))
(k 7 11 0x27ddebb13e95afc50cb353a5250cbb29c42e86bf14e50dee50c328b28785ace4b0f1334f95e5993512f4bbbd76fb2629792f7d92f1de9f8f90f0f759a3e9f92b4c26e1e7d8629e4b10c54bbed660a7399669f5f91f1014bbec8093eef21e809472c53ebf69c6c2edde28e62acc4f91a62aedf623427d3a455257791a8318ab35f92912e49c54c50ea41ac4a6a4a9ac05a707))))
(br 128
(br 90
(k 7 11 0x44465cf45f8cb66c942cca5334d388935296952c49aaecb315ed3838868b397a1c95608b10ce6091f9189b69a1d973909129442d7e42d6669b350a2c52f14a4dafca3a8647696a765857a548713650d966995d59bdd8329)
(br 70
(br 102
(k 5 7 0x5f94f294448890acb0c194c7429c2fd4eb9428ab09f69a1eb36084fb4d2313e53c3d9725)
(k 7 13 0x10ecb10ebb979354957e9917669825d627bb4d7232cd31962ccd34ca1c2656669996f748ce4698b94295a43c10e9d7daec62893a0f354953a53483cd50a2cd2ebf1079aa4ad34c897a74b2a1469c9415a4f9acaa42869a1e7da46992e53b3565c84132cb4f9f6698bb4a8d31a687acc43d76559a60aad343d67351962ecb332e430d4389b32c21c7f9aacc4953559b4deec1))
(br 50
(k 7 10 0x65c3c41d1f4356232d3ed3069a663a25cfb2fd0b210d3838af2fc83b4d324747dcd44fb4d9623a89176698d36591b4957e1f6bb32c9a89749e3abf97a66a29d1561f665a7da6c101a54e4fa157e27d07305a60875294e3bd3ebf13a4fb4d96cd)
(br 170
(br 96
(k 4 4 0xcd15f1d10e27d9aab15648444b353ed3)
(k 7 12 0x334488894e8898a99abf27266b4c2ec4ba36b3878972bd117d8b92528dc84cd5f824e22b9334948878889758ce5a6851629797622b2f20f212428aac52e0975d95e8dc85157d846d074e5631508ea5e0f216992f083a5e9d9392e4d50b2112e69916489624f88922e3a16727314ef97c557e9916266893a1c4ea7df60b931899224b928a744f9decd5f8bf2cc5f8cd43ac49c93966a7da6cb))
(k 7 10 0x20e7dcd5332102e53a4fb4d963ec41afca9a72d34cc544f427da73965b3412a66a7da6c12ca272ad3047d97e69b2e1a33466aac2cd9abf10a27d9ad39281a55a97162ab0b14bd0a4bd96bf04fb4d5a2ecd32fd0a2869d3ec4490a45afc2c5264d93ed3659462b69)))))
(br 101
(br 148
(k 6 9 0x43c9da96d30ca6994234cb527491aed1a334b534d628707f235423347b916b15aa9c29d16334917b9a623415d1d3bb4c46a3a6304de4b5146c0d3abf)
(k 7 11 0x34a849d24cbb12788bdc2a8ae348bb46a9c43d235d850df6879a7318aa7c7d8b198847d3e3dd1f46a74b1908879f65fa74cda884fc9c27e1e27df65fcc62a9912169858a0c4e9ee9b5f890a2a9d0834d57ecd4fae4588cd53893d4dee2c4a75a8bb19aa7116668794fac4f7878215314fac42b51a47c8758bdda739))
(br 131
(k 7 10 0x11542ccd2423059aab085a0cbb4c441883858715dce696b52423155e4c462c844fe43295dbec3196642d065c88311a8b9484e98b452531516649d0b41c8532bf090b155a44853642ad5c91d1219bd5652122af25c8a86b21e174b2164bb34578792e4854bac672d3)
(k 7 12 0x2ec217692e4ea4190b4fafc5f95e4a576fb04bc7e724e53ed3027d66f787862a44cd21646a4243e629d5f8aaa8a9d3342ee422ed9afb88a6434e2a4448a98a991a6b99081e5627ba5caf1762cd627bc3c589277b8f712eb19b83c9ee58d5e3ed39cab442c9f13ecd5995e1670f3ed76166b51572a73950d670f1664fb4dee43d6b50d4ec1)))))))
(br 133
(br 95
(br 126
(br 136
(k 6 10 0x5551f24f010a65989f69b5c80aaa8f9ee51c8fc050e49caacbd1f4fa7428d230f3558f9aeab28e6b91227d01554a9aaad74cc343d50da394d24f558089d28d3e21469d55aeb9)
(br 145
(k 6 9 0x1373d9470d2ac2ad3743506495314353e80da4519378d88fa6e4fa153a28caecdd570912229c4295677808a7147273dd3eb9)
(br 154
(br 92
(k 6 10 0x13749c2b842974b286d1c3b828e3e9bd54f12ba4493895244991ede227ea70a3b395d0b0110a4e956d70f61e49d41847d273ba75469f)
(k 7 11 0x2acd315686a0c869277a841c9d0729e629f21a558cd05d419af31b4a24544cd19636454852627a93e6bda53a3349f244d71224f9af3112301868a72744fa028696de2991661a65196657166519a69f8d8449ae8712a49e5e6ba7d3a091599e42ea25562448fa7c93a3e6978d24558d78d84e96501474558854eb5e6f09))
(br 163
(br 46
(k 7 11 0x1252d32d25b0926e78d2443662b49315c9312022e53b2da494b4b6134d24e9281e6d2ab127b4a74b9988404b115d728549c8091f4abc4f796dc43d62a54e4a44c830fea386898c5527b48a112224e9192d848aa6c4d8d62992549d0651a169341)
(k 7 9 0x1e2991e25327c0ce9129aac438b913ef145b4c5c8ab339328308db296a7b9560aa5c8be9d1e26b4fa8c13341132f11722d5e27b898f12e45a922579ec4ea65062651b2924ca74b91794c93ef1698789736513ab508f95d330d3dc7b8954ea7d464b))
(k 6 10 0x47d372b9274f9652aa372d13252d724dd4b8494b2151b1aeb9a4c949389b95c87488588ea4edc53e314892e449e9a9d6bcc4132f18392d495ee46d259b881a74f11af1b978b31e24ea7e4f41)))))
(br 136
(br 132
(k 6 8 0x26cd714a4fb4cb5059a753e4b4aeab73d13a94c961e2e5ae850b97b92d49477c568e8e94b14e55a5220c854ed761ea3)
(br 102
(k 6 10 0x879ec9d13e3dc340d6a32491f25b0730896a14f52ca1e6bca41ef4186a5243c9f4ea641ecea28e1e4b4a312db39ee026b89d1ec4ea8d3eb9)
(k 7 12 0x27ca3b5d0186815d4b019488941c54d5ed703d8d6af28e02575ca14699325189f35d0b21129206992e6aa2152720e52ca41ae0241a06147274fae65a9d15513ea313e994e89d1324eb4c49e3a59c2bd4e1e2aa9d4fa8cf31523646cd713e6bc36d21064da141af69869ed12202a51156bbd652b5)))
(br 131
(br 120
(k 7 12 0x14a4cd279aca49925286a5a408439464186b3beab2952834d24990672e8eb299aa44909791724ca74c596879264b98a8b98689a8992161b210f24c90d5cc550622b49115434f6b93ad1c99a7e1495350252ca42ea64b996851a9a99ca4992e66b0110620cea26290c3428cb333c542e53b2da394a1ac1c5724ca0c4eacc0f2674ea8e6a9f)
(br 128
(k 6 8 0x10a93a972514b8e9292e66b211563087b5c8ab27c4fa64a393859cdc22e931b4a43dae50b2d0518f72d5c89b8952965b4d0ef52d5652cd)
(k 7 11 0x21447696cd135a5c545968f2d05ca165a35d4712242a2499083429472fae62b41035ed35313335d559a50d5535e2b290834c92d535415c89128c48a64298d641a154b2124a9485a53a991ae4d6ab29668a3a641761a2947ba050d4c8244f645907475cd042ac559ecb913e7ba668e52d2424682123412a628ddf5552ca62af5)))
(br 81
(br 146
(k 7 9 0x4745064e9f09d4c97213b432ce930f21e2e53ef714727def0d1376688193e9d4c94724e6b0579bc34484ee091a89dc9f35c7d7301172538ab48c1848587c6e8e1dc628c55599c314ba40d6a579b89127def09)
(k 7 11 0x20286c9ca497284cdc84a1a49c4e8f61dcaf377a84b63f4749d378090486bdc10a8ad1d0f2b88ad1d3e28eef0c548a1e8195c3586b8fa269f7895543caaa1e5704ccd64e9f7a8b39ac849e2c505d3b8ce49c49e6a52bc4d69f085335721ac817892121296a14cd0a0c7e5a264ada3eb94266af1a3859314b3103039b95e032f))
(br 76
(k 7 11 0x4dd2735c1edae2cd3ef71ae2cd3f1b0f74889f4e9373de3613a5cd052997840c548f9ae9d13b2f14e1a641a7d3b311226bca59af509f93a061ee5a90891c845c86294b290aeb94888195c9f4ecb65e2443b8a56b8ae49d3e1af2390a16370114729cae2ccd34f88351c98c3c459069d1ea9ac0420cd34ea7e5ef1)
(k 6 8 0x3c5092125334c26ca714ea52989b9af011af0991884b5ca5699ec24f49808b3788699674735e129f))))))
(br 107
(br 85
(k 7 12 0xf2cd212b5226af27290a131f1a619af5ab96722e8612a5894a66c044f61266bd6a70f22651d094b576ef12149966484cd6993e1dc8b24c90962832267b57c1c2cd0e2ec9d12a4eb4cee2449d1e526484cd3986993cf607784a7249d2ccd3394b25a27489a09a65d13a20d1334cf735226669a7114f8a3a0c9311249b4c419264b4a9cdcf71357bf44883cb4c9f7e8bb27c2ec919ac3c48bbe12ad)
(br 105
(k 7 10 0x60a74a52644c89d294ff1f4bc7ea0e4461e3f52997a1c598ee214d60a39acee911ea225fa991ea7e835c04f53f4ee9d3d84bdfb1749abc2658212566a65ea4c4991474c4f3497e911224938f63f4c12b6af39869212c47725eabab65b1ec848f2203479099a13301589ce369f)
(br 90
(k 7 10 0x43cef2523f53a8707ecdd0e21e5e87acc2765e0e7118789bcbc9bbbc2252988c3cae3047ea750d43a6c9b839b049bbf50e3d88d91b3dc443d50ec18791b77a9c81937598912749b1224ec4c831119e963033dabc4c5fa296fda481ec831ce96c184850ce65b0f73d927424e7238d842c4458883ac50630507a5ce61a9f)
(br 80
(k 6 9 0x176ad0bb24c9f4a8a721c9327e4ac10cd8893746c91ca53209e9cd3f2312384a7447cf621d3647d2f49cdd82f502050e9b102b319a0ceb344c9cb363e97a4e6efd)
(k 7 11 0x13a874bc979de9b19a849dea70c14e8cd1329d21ac10f760c24e69f11614f2909980a129d5d84c983011023049d21e470918266c45365984b525a9aecb315e1828da227b53966f53c891274f509540a524e92926a9d808af19aa7275eac11825cc45070f)))))
(br 87
(br 120
(br 131
(k 7 11 0x8acd43161b390d3286aba4947274935ccb456da641ca49c90d8fa2a1a66b24c294c228d8b390be24d2417cb349ae65b4b0d64983e94a7aca4aaa6b15418831ada72f22a45652047808c59ca04358c211cb35ca4c8084724c613146b9ca965b130d2172933c855a948525435a4c9251d351325ca4cbe50c4ad1c8314a62aad161563c972931263b88735b4c214d25ca0ceb21)
(br 119
(k 6 9 0x2264a98b2d4741e4f641d0c49c6c8f929a1a2627c4d8d641a567ac109c9e4ce3484724ca71ac9aa52968ab9cb149212d4768e9ba2f392f91b22a9aa3b431434f63a5388762ce61ea3)
(br 143
(k 7 11 0x4f66e9334c1763325a9ac8c9334e5e99212315651667916645cd6d39689934c7986869926a1a544a9e63aad0938e9579689a9ae5e1298e9862626cb323a1e5ea1d612939eb045590e258a3c4c9ca5f230f690b4cee27cab0d6539ec598be45cd653a4d72fd05a95c87a186b97853926b94248792329208a50ee59d1c931ea24e3aa714745c8bcbda627e466bbc85590f470f643b14931234f9acfaa3)
(k 6 9 0xeea3a1cd48e8a1c758228e3626e9b97bd428e1a28d2f9b88eb044b6aefd23a12a52de4c59ca8cb598a7ecbe2717))))
(br 105
(k 7 12 0x4050d2b4fd10e9bacc3155a28cb0aae857ec4c1125ca7e570aaae5fb173583fa8c33a7d6627488a651b27c4e52aab24255d47899ec9c9ea48c214ae81848a3ce5fa2149d88a8cef1f21a52c58a262e697019684895b0d909497e8558855ccd4438855285c917a5a14b54992128c35a1d230d2823c8771e9255abd4869721227540895122449025f5586b49bf6721aca5c34484d7532ce2b07)
(br 85
(k 7 11 0x435073d6091751cdc17d471303d8ce9b1ddfa608629094e9dd471f13d2c513a3820e868744d8226f154e41865a608919cc043b8c541c2546ef0933142d61a13e5f7eac47ec84a198a18afd9b89fc051196c4e723f486a232112a2f94790a272d5d8485268993751d465f0efa1aaa185212aea386a0e2a4b51d4944f97c419467724aef1258a8ef9cbd4486d24857227e839cc369707)
(br 90
(br 134
(k 6 9 0x22228e5223660a4c9b9ec9ba8e731f09144a2294bdc7ba224565215b41ac67224b6911311083388f62c546112831126b60ce69707)
(k 7 11 0x24ab322f13146ef2970720e88a0241c3d6968ac44fda48fd28e129d2929c8c112a58947398088f9672523a409df39106598f628cb32b8b349b061228c5190649964519271f0870ae8124e5e7bacdfb3714942429e23395191f4dd261ee3dd273743d671b21e8987b2229321ea38f88e906a3273077a851cdcb31825762224c8715d471f10a9cc1e0329))
(k 6 8 0xa73dc0c7a91f3d54e223154e4adc25dea308127c5192e4a494b946deab30589ecc12aea5a8dde2cd013d572167252725698292c0460bd66e83)))))
(br 79
(br 105
(k 6 8 0x2cef52370145c525ea86bdc86851a95e202b97c519de730d7bc4c127571ed1b28cee2744953d84c6c8489d78c5d671f)
(br 89
(k 7 10 0x20f0d083c35064249cc3696b51820ce8dcd62e20c304cd9a8cd889fc2d50e4d5224e59a6783aac28dea106a3899358f8cd13a80a3f4b0679aaac4d5824d52d4c42e5473b4e9314b5214d59a8383bc446c43b04ad11d20d3aa3929252e45ca3428ccd8dad419ccd60aae021cc84a743f906b9264272cd55a36c17a88fcd451ce47a9358fc6de30f)
(k 6 8 0x8f9df0f212b520e4e56a91c348994e304a37782549d3ba8e0eab0fd13653b04a38f8a31ea47e6ac17787728c89a4e0ef1)))
(br 83
(br 93
(k 7 10 0xf710d55841cd5e3072961ea84ca47ec36463f4898e71118244e23410e72355884a723f51d40d2c9a9073f502ab15a1ec87609fb2378c7c0f22258341559314551d22a8119a0e6953358251cd5e2ef10e2b93521325809ea474608f215e1325778a9c2454e12ad3055642451bbe521030911da1ab48e9ea2af1f0f24a90f439ab05e30f)
(k 6 10 0x2aafd0cd7e982ab12983ad4f111d7e8336024761221c66a4dfb375a8668cd808c18ecdde20cefd10e1cd1219d26c155c7c8b921334b1a3866c449a832c264a7ab047aa4a9ba5278a8d0f0f))
(k 7 10 0x1fc434ff1322683aec97897bf66e4bd375a92f698ad21a24dfb3713741c579c9374355ad33f9373d61eb321e12d52e131722a96c1d561098aab4c118251c5c948959687928e2a9ac1de213a7b15a51c3cb51397a84aab487a8e12ab12d509562049aaac44e72935183ca132d1094a8f31d56bc4eeef))))))
(br 139
(br 79
(br 120
(br 138
(k 6 11 0xfb3bc8f85195ad377cbc43429ea32b05d9a69528ea31f4c84be56832569aacd72504518fb47d2b35a4bf421a7141852d3b35a8d761724ee927159835a8c5ca4c9aa5e8326ab37e89a86b5da8ddf07)
(k 7 11 0x3bc6095911a42933357e8ef20e779fa6b26c4b9828385ca5dfab326a8ea1a8483892a7717dfad3498a334c4ca12c10a32ce6b071515c897ae69228cd326a9daceb2fd4ec7c26b1f0d6599f64e62751272ef5189b11d7d9317a89986d444d8955389d59cd47a89596a6aef60851d1c9309396bbc3889d5191f59a673583877a26592267d8758fa926905392b1f14e4acacfb12b13a8a65fabb))
(br 126
(br 143
(k 7 13 0x1231495dbec55dee334792547149962d3095658e649945598a5d25095aa464443c96a2563a2beb1cd4934468b497d91110a32d2e39d6449a5e659474969a7428eb212f5996865c26464449b1cc9328c42526cb69c3428c93659355984bb2e4624c4b526cb0e6b37dae46996634d5a83858b4c24b59444b9a5accce17c4e9dd46ab)
(br 138
(k 7 10 0x12535c51c1cef0d7a090d9c8d7a4ad477a572301cd42ef2ccd79289d46e5619ad70f234b2e1ad313b505ea24d11a293544486aab414485d9de4ad5532485724741ae9d2e51b49c9c7bcac1e68a8dcd692fb)
(br 123
(k 6 9 0x77a5c48cb53594286aec44d2e2132b5aacc899de59851c4d2b86b4c518bf9c451c4cb9868d32cc9797cef9585154697a741cc7759c6c2234559ae692fb)
(k 7 11 0x21acb16649a472b12e5a923869571312f19ccb448954c935a4bec44e1a146fb658889432b3eda644c972d4a12ac13323899970d14665a2249d2da4bed774709d65a465a92b69907aa8bb14589b2d23176b53591b2ad4210655949215a69d6b8d335c49907071a713212918b169b2e1b33))))
(br 132
(k 7 11 0x20eab0ad11b95cd5670f107539ae43d665686bcd58225a87acd468d2365691b2ae8dc34ab6082461aa165a6c47d462e48894660842a4d969d0bb47d46ab9681f67a98a8e1eef0c1444958f8ad305de1471f55857e2b2b29298a7a292a15362aef8d851c4c8f8439e43490e8558b2e1ad3)
(br 122
(k 7 11 0x488bb3bc59a462a35c235670f20e1eeb38da5efb4e8539366bc8d9a99088a82ef8a83ca7446bec7b88ac448ac94ff0f5986b2471341c46a1eb308d88bec55a1eef5da8c4881bd72910b9879de798a91b2370f66826711a2a348a94659877c55070f121545768abed3acb1f63ece643cab6690f4ccf79390f14d93bec7d91277aad76c1)
(k 7 10 0x51c451b32c8892d544c165aec34e8265c54444c15d887ab4c116a7dc4442a5a878777dc6d6644c8896a87acc1333588bed462273912544e72ad1139cb04226b39ca8da6f704bce566499462cc47d155991551aac8a858946719cad48abee6b07)))))
(br 85
(br 81
(k 7 10 0x14c5d9fd0f02fce5a71f0fd17d2610794c34fb47d3a17c835891d09583a273928e8362abc569061e247613290ada085f8ec552623478a5284c753a272f10d247672fd15a8e91d23673096291510709106fd58878a1211a7d1a476419fc426523f6821e487c263a3c4fd2b709349dd76ef)
(br 96
(k 6 7 0x26c7e941475369310748aec4e814cee3fc4d76ef24e3d47aa6af13f8897e8fd3bc439de9d20e505fa77a2576a7)
(br 86
(k 6 9 0xd722a87a3e971628f9ae1fa84b14b10fe41d2f1577b4c22683bc48fbf483c254e09362c24fd6b8f122683c25debb)
(br 126
(k 7 11 0x11d08d8faec3ee2a8f98a41d7622641d134ab1441926fb8e9392ec869f68358abc2c62a5da3e17759113490952c55e69ce58aef13a5d91f668ac9e4316731311acdb586997c6f2be0e484cd8db5c49459c1d4e4553f6b89cc1c8a976d718a5dbed5e13348d2abb1a6d70cd6ba346b9492970910235e961ae79acce52a16b491a73966c745789753ac63e67)
(k 5 8 0xcd2ec24c3367ed32f8ded72268e893588933d49cbc58a2c48fa2a94bc5a6af1768a9154a5e2ef)))))
(br 73
(br 120
(br 87
(k 7 10 0x3bc86a123f496a1b479cb1490c548d9823160f2918244d217ea3622afd3bc8aa52d31539c8f2c5838c52b44dcef44c7962ce547410f5948569fb2b1a7078a9132730728c95a52fb6289c8fd5697c9b136425a67e9ae3f2f0ef47d155691f6091f7e886a65297d894bec2fc7c7ea9c9cbbd471d)
(k 7 10 0x47c7f0fe468fd3165ebb23e20cfe45494ce65ed308d3160e47dfa60a9c0ee9cc24fb5183151597c255a0a3a087d97a5e0e164997e8476532f15a51c24272a394856cbe2b07051c752f8f98a1732f8abf5a6ef))
(br 105
(br 126
(k 7 11 0xc523a5cc541dc5f5cc7c7d89b0ad4ad155c996978fbdc8693622b2f9593313935b145cc560e23b157d8b14749b1622569ca9222b635beaab9979ae3eaf0cd4e5621ac5899aa112f9cb16664bd1116297c245199a2e5622e65f398f8b114949555a0b34a0aaa5ccbe2a284fb15a9cc7d2527284a832b7bbbc33a5e4752110a8acbd5ed7)
(k 7 10 0x2c50b39107150b98fd140d62fd051d106b183abc6095a47d96f70b183b5c4191d22a286532f6582b4a35cc7c8f92f95b2dee06b56cac2e4d71f21a2528ea54d7075792f20e1732f56abdae4bcd741c4f6571b22a47d2a1372f7b962ad0ee474d6a30910ae87979620a18ad4cb195851942978eb2ddf09))
(br 125
(k 7 10 0x44486b2c5d91f65bf4628f728b1f7ea5c515ee9693a5045da3b4965bbc77a5e1bcef5db5c1e976305366291b26cc5868f745511115aac84173558f92162cbc26e2a2566ba5e8962d04546565dac428aa8a051b44c75faaf)
(br 90
(k 6 9 0xcb08fc7612a711b8690d60abc3d59632d4e8d1961ee47cceb323ecb4b8b311d9bc7d4e13b072cc60c351f23e59cdd5efd1fa3f57645447e929cbf44f515a991d4e858ce51d9bc2596ef)
(k 7 9 0xb32bccb1464698a1733531563070ad598b34690762862ab50725e56946bb0a51ca5e28e3acb77c24aaa1a3dd662e4bb0be5cacc8eb2e3e1deaf62bf41fab332dee28c4ebf484b2dde212fd6b829e2afd11f7e9decb07ab06122264559b4106766c7462a2b2f7eb5e6ea1)))))
(br 67
(br 120
(k 7 10 0x3fa0ec51fa4a582a722a28d8a4544e54751b15ded314e28e3e28cef34c48e82fd4be2a2cc51eb22149523e919cbf450566ad15a282791a5fa2b65e4a54511f3cd052f9ca8d8aaf089c358a21a9ac7d463ed139784c5ea8692b47e6aa76092b11b1f1f689a3e44e5eaf7e851d5e978978fbf459946c525e1828d5993b51cd60ebb)
(br 134
(br 101
(k 4 7 0x2d4eaa73dc2d5367e9071394a55996bdd1b1f)
(k 7 12 0x34c244c146897628fb25dfa3dda6b308d2d5363ed760bb12ead7bcb47e982b53ed6635c9c9aefd1eec169dac48e262d5238fa1e1fa60ad4569830f5988790f59bdda62d4c50835abf47eb4d5f570b516abb43d4e1f6ad43c87aecd37b862acca70fd428fd8aa7341106b157a8c57857a0d762d4bb51896ca51f2825892947d1b3522afd315660b1579464b8a366ca44b94657c55a707))
(br 126
(br 78
(k 6 9 0xfb8aa0c5892b5250977b2c1df4715e77c55062be5648b4c25e8383a3e47e462131f5a84ca931f106af7daec5a94e2d576d7)
(k 7 10 0x12b2471f23efb29c444ad6594e51bbc6296632d4212b7baccaf28297aedf613383a27391de4555f2b6987ba56b31966ba845d9ae3dd66b518a8389cb14a4c54f795b4c5d8244bba4cb5ee8abeea68119635d662ccaf0a12ccd7699fe2a14777b4cb32bd6216297abca308fce52eb31665185793659ce502d36285058251a846bad54f37))
(k 7 11 0x1af351395192b659aeef166305ae142ef65cdc11ac128ccb9ac8c182b335c51bbe6b0f083a5d662cc6ba0ebb468bb32c4bd3ad74d883883a27299ca8cad62854d46af09d3dea6cb77cb426dde2ce0e608c51071544c7bbbd46162ef1de95bdd96d30fb578b55d8cd2ccaf21e33446a762283aed3212f4ea6caf21eb32ed822bc7da6e455de29cf759c3c47d6a7da1ebb518a73dd2f1153dd095abbd96f5))))
(br 126
(br 107
(k 6 9 0x62a2ad31a62d4fb34e2a62a6c5088d4bd3a2825aa74a18aacca0982669375056aa712f5a897a7497abdf6bb)
(br 87
(k 7 12 0x89bc4fb13741c5dbee424ad5515583a6eb397c5441da6123397892f1acbb7d9073eca3a72f151b14519371769d09113a448d75569ae4f1978fb34ca327251bc63b1f16a4acbb7dbdc20d6a41d1f698bb20df6b1)
(k 7 12 0x9b1153dc5c9e31f698c52731547cf732d46314b5146fb12d4e546f15dbbcafade3f91d2e63e3142e6728e9df150b959867588b151c7c1471f9ca56f76991f11f9ca56f765891a271f0a651bbd769723a4762a23b1f5a9152342663f1d788213394766f1f6590d23f232724acd247d2b4cbc576a7)))
(br 120
(k 7 10 0x62a8c11f9cb154628e0e970c583acc062a2b0997862c2672a377aec8f8cd8d85199b353160e6088e91b1f0ef5199ac15da9c5991f23ea7518b322683a2a8fa8cfe1f67aa2a8fa8c8f92a5db053641c1d60f1520f1f6990f23f3916651c1d8aaf)
(br 132
(k 7 10 0x166d31662c48a98a58abc4bacda70714e878831399bc3d5e47d1329c2865a87bbd763dd07166315228ec7c7b96262bbda6a3053ad55e6b91a35ca79a8bb779a6c111d2d54e3dda61a69717658a8ddecb)
(k 7 11 0x176af35cc132c2c4cd31566474b114e8d315464551f1152a72951abc32e3e9769c1c6990f23e7daed4625c9b1761c61ea334d96f7046d9a9b0c54baccaf06ba761ebb4c85ac7453c3c8e8835a8f731492c561eaf21e7b8a9c3ddebb518af16a55d1b87a9cf721e7daed8211af702ee528d5a89b16a66a361ea73bd96f5))))))))
(br 85
(br 119
(br 132
(k 6 11 0x87d5ca7096aecf6d70a3879af294541463da5ca70f6d7afc7c588795d88d0fb89a7d82115508873cac4c122a47d62af2ec969f69d3d81de3a930bf8e9154fa74474eebb2c54747)
(br 126
(k 6 10 0x1131303ccc626206794e4a791a4eb11ae282a5d0ca39389c92e53d0e4715043bd5125c91d2e5f6236956bc047d8a39dc44a769735da60b915a794e52eb114e4bc76471f)
(k 7 12 0x7b28c2fcf6519844488996a7451ad43e94a23546c124e5d8891e4f62ed275193905dce63ea35a92715f4315e13b4324b53878d38fa3625c9d919ec4e63e50e0e21e4e2c646a38a843d12282899c93f1f4043c88fa4f1344aed82f5)))
(br 107
(k 7 15 0x3d5627912a96aec579a71522620c9f58ad4235761e46758b342271f5a887c24f54a51519a2129f5a891bd55f4709b8489b579095ac7d6243c87c254e13f1170f2bd12b5091cfd0f4db360225454e1e89cd48791f2a70f84a35761ea7945444c8ac7e12b10895a85acfd0f66c05a67b13545446aec58b4e12ad27e17e9fc063627266c04113419ad1e2627cbf93844b4e3efd)
(br 131
(br 105
(k 4 6 0x166a3c7c13a449ec44ac68eaf)
(br 175
(k 6 8 0x17d4340cb32828e8669c566a709551a2616a66c043fc5460c7d669f09f47493a028a9c53a4059abf)
(br 147
(k 4 6 0x1fc59c3cbf15a21ccd609469f21e28d7f53)
(k 7 12 0x1154a4a2c7c485ea4861a5554117e4f941579c62a21ab196d1c80a524862b5315e3357e43cbf468bf8e8bf1012ecf6568b5334e287589012731f4553e2fc8795e3357e0f29da09ec5395e2257f1d10f3354e2969d3357e8d1665397e106a30792e546630f25a9c55eb109d30498c268ab08892e496ce61a9fa388aa7c538b1a3c3c27284a43475890f94a2aaf0614ea2a66afea735))))
(br 135
(k 7 9 0x286a70b1a3851d1d76fb12a2cd5f539a634e4b1f0fb588bb29e7a3ec3ca4ebf29e2a50c4dc8cd3069a253e53b045f89f274eea38fbd45889b4b94e28ca9a94c23ec2ca8d3a1a71f3eca35a8bf1f67b66866a7d8301)
(k 7 11 0x22a86bf4173154a4ce51982f50b919a59519830112e48c80d05351124eb4cee274b116301424c14d9f63ec4a912274894f89b58c8dfa3f413e8e9e4ce9d3342131d27d3aa35f8c1182f542458a3a4f8cd5f91d91bf54f1f)))))
(br 79
(br 92
(br 95
(k 6 13 0x1e4809621e512fd28c265ee53b344a91613347ce68abf4e21ac2668abd50193a5e83a0d3249c099d14d7279190c23e67a3a0e07ed56a691c550147e4e6310193a0d9622a8f9e48b20d469d)
(k 7 10 0x551ee02d709d998cd80a2b070996b966f71966ba2a7bbbc47d2e5788487b8aa5ccd6bc8c519154189d47c4059a455014ea0c1157a9e56222a794ea8d96234790f246b35670f09715ef707b1ce028ab5dfa4d4fd12e6bac4968b37ebdc3dcd77e8cb28caf77c54f2454970f7468f77eacc3be2a838ef4bb2d3afb))
(br 134
(k 7 12 0x564f27aac44cccd01246214cd2d56244c5a98266c8c335a71b0d32fd0a5a98266c9e02d72722d4e23f83cad496bed7625ca5ad4fb19a5891220c634eafe670707952e7222444a74669137e9e57e4e489698d328afd91c7c2cc80b5d134b86bd7c59d2d6a1cc7e9ec89a4ab8a8c42a243f4b13c90a66945334a314617cc6790aa6b4ea657e4d4809aea9859d2cbba3cb4469fa4dc85f6147271ae7dceda6f7)
(br 78
(br 132
(k 7 9 0x107166b51767bbec839477bafc5d8b3176fba38fb2cdef0f08332c39ace1e7f1133b94e59889cd5251eea35fa342465fc4c4be9251e26fb7b92329aa2bec51d23a2afe3efd12b5f84baec44deebf968bb1074727a50d257b964399471f8789ea8b1f45497bdc28cee3590f398a35fd1df6ef)
(br 76
(k 7 10 0x125151f63bc92bdda6c11de918973bc0f232d268af77d82abec3bc7ca39ee1ce3e8abbda648c2f93523f552a9558acbc292f77da3f455fbf477a3e1651f11ab38787ea5d1511abb7d8a4aaafd2668fd14918ee4193347cf297071418f3150f247d1acd5f893ccc8797e77c547d966f717e598733bc7da6f5)
(br 68
(k 6 10 0xbb2cc77b2c47dee77c8c48c31d0d76658cb419670f0ef419071478abbc3392f1f658635d87bcd4fd59bec528951ee44cfba3a3f457eafc3bd1f9894a0cb8ac3c8abbd1f1823dbddead3)
(k 7 12 0x2668a91322a99cc64e3ec7da3a2a6bf34e6315779ee2fcd31f7491a6524955fcc41dda65fc763e286779fa66afc8f8f747dfa12f4577c8c3368677c3c7b8cd8fb4c4868e49cef8a8456aabf24e77c8cd643cd35990f41c9a9fa69bddf7490d38789dafc518e30f9390f48dde41e6610669b2c7dc1c91bbc48c5f658d33ecf70fa38bf1acb3123a2a6afb7bda5ea79))))
(br 141
(br 132
(k 6 9 0x7d9eda6b10fb8abbc65a2a7a9477dc7c4be2a09eb4e5e2d49b34e8eb17d8f545646d728e25dde538ef29e3f0f)
(k 7 12 0x2fcef35d3317e6b92f77c542aa924b62628655525f6f70aa668b126449d24896995551df71f0d71825a8f2f77d87ba8e1e1828907944c55a62d4cd4cc34d9a34e724c8c144c7c6ba922ce1e4d458a6b497dbdcca04bafd62254ef524b37b94e34c58d4d236b9e458a64e6f502cd0a66a5c599ae66ad43bd1f51962668cd6bb4e722fcd312e57bf469a14c14486996634dae5f9fa8aa1469b053301))
(k 7 10 0x588794262af53ec538b12eca77a9f70f16621e795f887d0cb32fcd3929331495dc8df6f72129e9098a9251a727293237bbbc879f63be463ed665f8f72c5a63ecbf1493a962d37e859c3cfb2fc58a76d31366997e53c8e131f)))))
(br 73
(br 105
(br 119
(k 7 10 0x4e42e477519631f1ea7bc9c32e7a285632b0b107f8fbdd973b1363ea0e26dee0eaf745441a74aaa7329439ae3dd1d27b2d07d2845c9aea6a2c5454d552e62afd252959ae7e91b2e62a197554ebd52f2f)
(k 7 9 0x11f1967a92d256f59493a22a96c25732f25e4be0e15b2f7d83fb2d2f8fbdc3f42fa5e5e3d5252127eae47ea2a2e4f59cc04a096a9ba39670f5515024e9ac7a92b20e524e841c25732f83abc3f8b94ee3e1e483c842e60eb15784b90957ca422afd57ae65ed7))
(br 125
(k 6 11 0x1772f09ad24ad26a525fb019792f6589a84ed25fb2f5dbdc183292e65ed725e4d89725ed70809af4997aa6f77eabc43896a132f4b92f13a975d95e2ec7eabdaeef)
(k 7 11 0x405472ccbb4fc659672f1762cc83cbd2ef727e11a7eae65ed71ae8382032f5cb5dfaaf1094e9ae2757610b3d3dc9ea021f5766bcbd2eef25e538cb23e4bd6701107979410be97a5e3ebb7b8474f5426be1d5ee9b3f55e5044baec25f5f20d0e4f480bdd2f4bb2ddeb5)))
(br 67
(br 151
(br 78
(k 7 11 0x1010fb80bdc4544bcb602ef10721efb7b9151d494a2a8377b4c419a6af22a948b399a5948c3c9fa75a38cb1318abf6562661e4b42965a5912d455968926602bf083cb52e4ac4191b078788fbdd6a10f84cd47bbf5f6bb)
(br 148
(k 7 11 0xaf04baee0e6b82ab0781a5e0235ddf2d20e5785ac052b41d662029b6bc3c6b9435d9de2bc90a5deafb212578b143c52c050a4059a212b125a4b64f015aafc4ad53838a17791335d15588ef3ec4bb5deed3)
(k 7 11 0x1a7392b50f1a65797e77c545789e89ba3b4dde5f90787ac47d9962870f3ed6621efb3bda6f710747cfb2cd2e5aaec59887acd5e7797e11569bbcaf2fcd7588cb35c2ce1e292b369c1cef0fd59bedee3dcd71e46bad57625a972fc518cb44ad60353)))
(br 145
(br 88
(k 6 9 0x1f65163ef71a70f10d5a91f7e9a6af28a8aa12515fa1eb474064e3d61ebf07116abf34e5216a9b34e1ad70578d3a2bf5022bccb0ce65afd3aef)
(k 7 11 0x1fb1f3bc5797e4d85fb5da677ca48fa1e3d5450caa577a750d0cd5386baecbf398d720253afe1a29d0f3bc2c932338aaa8b2747d96bf4ea348a8f747c57bbd1247d0f2bc43d32809fabf4ea1b4101ddfb133ed5e3d50135d7e05ac0686a7202bf1767bb5e1e22a2bcbfa3a74518d31964cafd3b010d77aa9c57bdddf53))
(br 88
(k 7 10 0x10f21e5fc7c4b60e43e3e1662fe2b0717e77b2c87a8ea68117620d5e65880b2d7e9d16a668bf3365a20e41cfb87cd4d31a6ef8484e96abf17e6bbedeb290cb7b8b534dae12ebb35e3e20eb53ecd357881a0d0135d7f0d)
(k 7 11 0xfd3bd5efb03ccd4ef4e8bb35cef94c3c99909a19debf0ef3ee1ed30a37b8b328465a9c7b8f72eca787a8e523ee1a3bcbb34c40596bf4ea343edee8a9273be3e3dd1f1a70f2bc49cd380afd3a41c34daef7166a1c7e1b4107bad4fb34dae3f8fb41d5e09d334b59389d83c057e4a4f709d5f9a701779071ee69bbc5d9ee2fcd38abd449dea304b59a859ad4bf34e2a2fcbb1aef796c061f53))))
(br 151
(br 95
(k 7 11 0x11d35cf53f44acd73be361fcf54090f1fb5535d731510a3d4995796a34cfd0b93be2a5abd4ce4560e2bc84ad5ae4251b16b290fd3d646b94bac48a9fa668579464bbf4cd35e364b4cd948778b72d2aafd3357301)
(br 87
(k 6 10 0x50c41c1cd72027b8f522a96c04f74d9fa9720e3b9ae1c49d9a91b11284a753623e6bc6c9d7ead45a9073dd3a16a9735cf74d86bc04f77ebec1366725e3e2248aa760e3f5152c5aed3)
(k 7 11 0xcb07ba6da65dbbc14396ca49d8391f287073edee275de13a8d20226d3b0f3dc8a9232032d4ebbd96172b12748f9f665bdc949ea2aaf58a93a1363ece5eeef69a5c48cd38d8a19a6b5949721498daa669bdc1df2344e365c95325ab969ac52e4a576d7)))
(br 119
(k 7 11 0x274a3146bf0bf17e3ca247ea8ab11a63ca768eaf058a7a476cf154e89d173678082c57315162fd22a43e8a9d8fa5c4552e22ab157b5c5187ac052e25dae1fa42c057e3d44c92e6517e4ba0480a1e9d57bdc6082e5ae971e4a11ee57afe2a5045cafdfaa7)
(br 107
(k 6 10 0x21ea72fc53932af0975f8436beb53354e8d2024f51527af70b55797f018d87ac24c133429ebeb517e5aabe522bc33602bf47e1a9b23e214b55f8f722b1f4b84c8b14dc055ed3)
(k 7 11 0x9b16afd0fd2249d3bb4c2e4794e962163016984d906b17ea5c4b87ea12975883b92ed33f602bf0af424bf084caebeb54d9431eb5f468bb2bca29455cafdfaa723e13acb2ed2e2c4f511f69c057e28e4560343153235eb5f53c3c405a63f54353880ad47aa8a2756a9b2022d6268f9f6fd5787e994525ea929cc69a870f22a5a99a2d5a67ec057ef7)))))))))))
(br 127
(br 88
(br 126
(br 140
(br 142
(k 7 12 0x4bd2b41d1722ecb0cd34cb34995e29c95a5e9312f0325697abea2c512e24d8a24d2a4dc4ace62e1ec6395e69a54c54c84f94e4b8a72317e7317e578bf4b95150d4b53c0c4f9374bb4c4f91e53893d153918aa74dd2eb33a85993b454c42cd653a87d1c56a1c52b390754b8d333cdd571f)
(br 178
(br 85
(k 6 9 0x29d6a6708f5a92762a0c8fa7c419071731f33877ad51ebb0aa166558f86d14249984b91a66908f818bb509562a34d8aad)
(br 157
(k 7 9 0x972d4c514e6988f29d9629c2f91e97599d432cea23ccb5a9272e44b94f3d428b362a0c34d9629c8f5a883106a742a7c5992e1ccb312e41c544bb158e11659906c71de59a5da6ad0832b93e27e0e2cc5690a8363846b2c4795a8343881a3cef20c42acd2ebb)
(br 67
(k 7 12 0xbb176659d45d93d4dd43284d365954658c73383591e59b2d7610341aeccb3aa343c85d966972aab49b94e2850615e7d284ce2ec3aa56a165875176579f43ac242bccb3a93e5d9551eb517e659a60d697598c72fc50b2cce166975687334cb34f825d665f17e46b2d768525e9393729c57a0e5631d5ac5)
(k 7 10 0xbb2b45d8c756c5412ec7568f7418b328576850c72bd06c524ea9a464ac4acf641abc20d5e4792353b2c48c4ec9d1e4baeca9acebe2cc819a620d6697246938839787bd1656bf0d37788541a7c9e8ce59a9c91b2f0675))))
(br 136
(k 7 12 0x29c2fc819a6ef2cd2e539d453aac167579d841976b54e65e8745c14e2ad0f639e8d39c8bb15f391634996359842b1c9769cee8a1cc4b93b5a89555a4c10a973c93ab30ea25e76d3aac7c2d68249e8a22e8fd1672f7)
(br 138
(k 6 11 0x48ccb276d319632e769327610e24d2eb329ccb568ef32c9da9d3e48d773d2764eeb677a6e21c31d0737a6e69ced97531665d8ef498419de1675553dcd422aab32aaa79d89f2ab3b21d9727)
(k 7 11 0x578d39dd4c334cb3a85532d1a5a84994f2b62d442bc5997e1069f778af53a142344f94e7566b2eaa59cef45c4994e9f196bb5a8b32b58b3d0a720d3e5d849a3c83578bf56d3720eae20c5ce8a7508795ad596f7)))))
(br 105
(br 143
(k 7 9 0x66a25651971112e4dc244d9565998e13645cd6b94252ead22212eaacde131d1174d956598398952faac4a90a65a4d8e196359367512a24c9b5a99d5e1accd0d7170d6c715a3a99aef0ea9dacd2f3905aa6d2a26dde297394eca5c5d969f)
(br 131
(k 6 8 0xcb15f214248b9350eb6512a3ad56428312e5082f9729749996ad06b20d261de1d643655085312a6b20d5e12b211271765ce428f37848c725c9332c9babe731d)
(k 7 10 0x63cec166975689721d1741cdc4fafc9092121e6e919354e62ecb0a1a398a26b478b8aad0465ce62a04999c9750ce462c263a334890b9578b965c85391968d865d562e35acb0911a3583a96b794e4fa237092e6ab119e91b4544189dd1d3f1116a4cc7662ef)))
(br 95
(br 132
(k 6 8 0x14c509cc91aec90a3a91a0c4f63e4ce422574591891abc91b2e6a556228717650a220c74aaec4aa7e3eab)
(br 136
(k 6 8 0x2bc790f75f5a44ac419eebea923ea39332ea4ed2e565a6aa870a68192b4190350d2b436822168323eb3aaa6486a3eab)
(k 7 10 0x1030b91ee8f5f133a3aac658cb839558fcd49aa9651caa98a99958a9abccb9bc748da468f8832d25e4f248d52750f287658a140c54b2e3b312060c5419a503af8af2ed5627cbb0e6418cb4f92f49d770715f8da072bb490d095c8cea4f506af257031764191d20e7d10691a0731434eacb549074345d88559a84868a6af25686c0d3341)))
(br 145
(k 7 12 0x81a1ca8a5c4251e50bdc3dc1ac9b339ef394252a26a975cc7c285767b9091ef2b5385c91d469ee3e0f71f77b1ca18bb29c418835d8b553cf420e12f7959394f49a956b98f82ae868fa7b3927b2177abcb3a2e8684195e4f9447529c8705dad683179e9392850d8a8b2c249ca12b51179ca363ecb)
(br 90
(br 160
(k 7 11 0x4752b40c8390395da441e5f3911140e8e7b81ed033aa2f2b5385f05949a9c83838ab08733a4c8aa0ddec701ecea8bb1c8741917445034785f14234a0e0e1266777aec93a3a8d91741d312ec8888327a938bcaed224c4ad1d2ca9c7ba3d5222a7d20f1d25686b3672cb)
(k 7 11 0x10e830a124e122a50988a3c24d1f1f1639c847a3613073bc14340cf633a9c88a0e623bc831de8f99e72c721a21e7a8e87ba3c40ceaa707988a1e6220d1f075538a99cc9320d0f2b476124748ea2f5110e53c2672cb11741a3a9c84191784cd49cc759737))
(k 6 9 0x9ea0c66a721d456a7315a09394263acb10a3a8ad8a91548483ce6ca8eacc90884ab66a2131f2be3a0af47c5c59a2a62c84454c549841b1cbb5095f0715a5d88362bbe82ab))))))
(br 134
(br 101
(br 90
(br 67
(k 6 8 0x7141d1151c234e651e0669ce42bc7934e7284c042c2d3948e257449c662251e72832224983c8da9354d0348d36bb)
(br 148
(k 6 9 0x17e8311a41a6c5789ca227553a2c2a57341a068f1164789b34d5e48c57c0d4e2748d639ec153093dd1e4f5164e4614d903469bc959574662e5386f1cc7d1a58e93)
(k 7 11 0x10a1d63b310459c6762c28f8bd04ae8d3a2c443a8759a84786f23b5141c5c5395e753883a977451ee93d76231926e29d179e85391e8518e538f755d1e719ac248b845aa6731170326e9353869a2c93638699ed5e22cd318f3b15e081849ccaf5398e136792bc8ba39d469c5cdf39)))
(br 102
(k 7 10 0x1529f3dca0a727927221424e4f1594a84459353c91731d5216649c9cfefb1164551122b353c9111748513e43ab5422e649c9c9da0e9f21c2762ac714394a6af741c649490112739438465073b21c9cc5d3ed3)
(br 78
(br 185
(k 7 11 0x579273dd1e26c835f95c3f952455514c835c9e329f2a294a128ca1c91919424998e8235335122b1921e5fc266a126127195985781a3c454be3d926c722e81a1e535711945c871d49aa66a24dc27e333b233411f7358a8a3aab1528f210838c8937d9a65fd46530724e1a7274668a2964311)
(k 6 8 0x23c69b1c0cb113fa4c7d9a69f11594a12871424457e2130f10784becfe28a81afd522842a4ea42afe322e5194a5071219d95593c45a78d))
(k 7 10 0x464f284a1c1e5097d9094654246b1c63879272854fb4c22ad3458d357884b1c20e3269abcda09f20d5f1923421c9f848af21c9f9cb4d0a2bc46927212a8c5cf741a3c3dd1e2151141afc1ae6a91a8e24e8ca0c45906d39d8a8a0cd38ba7d52a5))))
(br 131
(br 105
(k 5 7 0x711112bce22bc66a5e727510e579264fcc73d92912f3942a0c4589c97d56127151573347d2ead)
(br 87
(k 6 9 0x14b3dad411655ad4e21d6321d4ab6294c62956315f629d6a93111504b90aabee6b092821fd0baaca442a22454bb194e8186230b2327d943464adaab0b889c56a83)
(br 95
(k 5 7 0x109106b547c2ea85110a2c453a992228c85dc65298a888a65299084ed2946a0e1285)
(k 7 12 0x8cc848cc2484b1442906a908524d067d850ab4b94b88aaa2fb4653e9d0ad50939545f61c4ad444a12724fa1632cd13a29c8344441a14715a89327c53966ad05690a2153b3b8aa0e322cc56a0c8508523506a1267117db1c3c93a11a0c22fa4d1e42893a168317e222b71138d2d6a2b6cd16aa92843c93a84aa2937d82ad4242a0c42acc23c730992b506872a2b917d3a2222fa3c855aa4e32bb))))
(br 136
(br 90
(k 7 10 0x2bcbb34cbf25214c733a93ea72728c8ae29cbf1f939464ea8b8a72fc9394a0c99831e66fb266bf12e439474a58f2b4188fd14ab4a602276a5abea9296136afaf95739143a5ca41ef5da1a3e4a65719539ec818a614e0242ca1a5719418f742d015f895a0c959f70127254a4e45cf78cd6d768f)
(k 7 11 0xbb2cc9720c6395efb12e4f9f659b4c5f83cb1df62b5a721045a3cc77d97e27c831eda6a90835286988f5faa48b9ee2ae3f19a292917e991ec69ae6429d0712a4ea1271f106c7286a7097ad88323e93a7297428f70ea972ad1eb38c88ca1c9fa3c8caec9ca8e1c4a999b1df610e9d88727e4e27e3eb33eda6cd))
(k 6 10 0x334a0ae44b9ee63834a5c20d3530b1e2a21c8fa5c2151f9ab1d9b19119276694752e3ed032858f0922a428853c9ee4d5198487924ca16690f4ad1f3ed76207193ed8e2848547da739))))
(br 128
(br 102
(br 101
(k 7 12 0x4749e8a7476aa3dc1d566a721e8a12b4bd26c705d4e90a3ca7caba4e7ba3d071912b2cd1e2cd4e2cc08f3b93a0d3f0f0934788b6387787993c550efb10e1de831cca94784314c21e8673538a731cef11977a1d26b511f4990e49c3485151555507272bcec4464e91a1d3ed3)
(k 7 13 0x13b24cab0ef5a9f6464fb59859a5da68510f46d19599a65289d9268fa7319a293b24e2a166a19a73d12715b2849c663aad0ab34859c650a12942a5da7071458c84f6328f5a9f646443bed8e12e469153ca1cfb12e52a3a24e9da0c1d51e2150e8d0695691e11d0a97a2c656620e4782dc6567451065391eb523e9392711ea9a4c55561534bc1cfb034a5d5a8a89f42acda711))
(br 138
(br 86
(k 7 9 0x2cc27d962ecc70c759b2e328309f21d9622265a1d761cc8363bec3ec8fc8d8e46c2a8d30f10e49883d94d31959a5c4e8532ecc734926ab13e4985cc7e361671f24e0e282b912e4f9e62208b4cb1c4e68e938574c9279da7d96d3)
(br 78
(k 7 11 0x1734117e578932bd3234c549a6bf42c6c6385d265665a9566990a1069f57c1c465499a92349ee223cbf2cc93a0e9f9d85f9a685439230bf34e0f350835f9a71d4cb2c214cb1ed521e5720fe69ae44f966a99d8659e50e07d54d04548f3494c8a49e43daa439a655711)
(k 6 11 0x2ccc722242afc3bcc73693d4293d4ed52cb0998da0e41cab0d349a663ac50fa8e91d83852cf423eef5789f699f51d8885494e388fa8b23c77aa69b10729c7145cec4e5093ea1d96b5)))
(k 7 9 0x10946c1c42ab424d5a4662234d964441cd7ecb20e51532c554869c1caf1321f72952b2e4241c54b2c4b99624d56ad8488495f0705f9a67b5482daa49fa4f1955c448c88b31ca754893d76520e2a92ec8394f4b84b2d6b1d)))
(br 142
(br 86
(k 6 10 0x2329711e2cd2ebb14247df6c718e1de59c7d2e1671f4fb4c4194231c63a7da6cb0bb32e328784e52e4fc7ccb24da71721e45a062ecc712350e3e81966973484922d2623c9f10677b1d42ab)
(k 7 10 0x49bec699212e88f0d350927635a84995eb59c8b334c93106499a6af38c1c31df66993915e539a73d12b419a7555a89e81c60f35aaad55711053cf4508c77d8c7699d45089f24da7170a95f93d698c77dca54a4a44e516c7116ada3eaf26e8ba3c88aa62a67340e7aa72528ba4d6acb))
(br 138
(br 86
(k 6 10 0xbb2cc711769b25eef42c558ab45d3e2628b638fb41cef12f3aacd2ed3059c1da613e8392e4394363c4443b2df634c8711693176698c7166973491b1770749cec43b2e3335)
(k 7 11 0xcb038abc699de93839174a5968898a32c47da651df711ae9f4464fb4f9961ded310efb08fd9d1710e558d38bbbeaab588cf44f85d906af13e3ed762ed55579c45997e464fb5da160e1199d92397aec5f88741df69f658ef13e106efaaafc21cab4f9335dbee229d))
(k 4 6 0x8521e4ad0f42cf4214eb0720e6998ead))))))
(br 82
(br 134
(br 101
(br 123
(k 7 12 0x60ca41a65244441ca6960ea489066925680906b909363aa682b520254c54d04ea2122bcad013988d4dd271524ecad06bf17f49686599692a42d687094e66a0d2832ce530f0e62d52617e126b5a6a732b3a8378759ad0cb38786097e7314246accb9a4d2218248a355a49c4e6c737088954c63dd0c9c8752769b2b41c648fa6e214913048f122c79c9294ecbf8795ad3)
(br 83
(k 6 9 0xaf2342be825048d48a02b513a5094140457a456b3d06b1563231c9d46c84304558c89122c47916555ab3413a60ca4a1c25364681844893e43a6c8c35c0c438ea489ce32bf)
(br 73
(k 6 9 0x84ad45ab0494b4c27632698a10ad48c648cad4d343cf48c9a6464d34f91f276d363c8418ea95a89ba2c9d306322528727da6cd)
(k 7 11 0x109212b51f65a952cd04d906a9a88a957afc1528b304af31d277d88d2a51f10a4695323183275f9ac699194f95e234d3106af10646a3269a7e421231934c20e324a5a6af23284ad50e23c4fa0c465294793ed36689b23c8315226eab98d1e28e5918e754d937207574054728e81c550657232466a64a519a092946a1c31923359065ca120d71f8ca7d7e9d))))
(br 95
(br 96
(k 7 10 0x4ac39877559369d1363d92b43b14b90818f6998e843873a6a227b95a9c40ce63b87362862c2466a063358a7bca64a1bc4a58a7353a4484972424b94e89b1cd4e9f1363b8d611a852a4cd3d87726ca6aae7b29a15e42cd6ae6b918af267110d6853193524266ca446aa4e701)
(br 136
(k 6 10 0x20222506b5202a909f20e16d3090a147b418cd2a466a3c854f8cd80bdc20d0b236524055220d721ee85a0e322e4a2c045c952834784663a85a0d329d)
(k 7 11 0x42c548b9a88b94e8a957c04545153366e2a4cd4544884195d3b03abca42458a2351d27d3ab3c242a450e52a6a7709334d2f710a489415482168381aa42cc831ae0691a883d906a9106917b881c2c1ecee504d6a9578f749c770eeab10a42e06834ea64848d329cb98f89bb4c2458a53c254218d2526485a4a1854e7b20d5e4552109f8ac6469a4329122418a74fc250b07)))
(br 102
(k 7 11 0xab23a94ad45489f0f747a0e327dc44509f647c7113a858cc1c5594224cc522c41bde32ad008b8cd0d4eab3ed5a132a707b53ad42534353c6480bee222229cbec4e8732cd4f1983b1c2722ce528f9288f6084f84e63ef747ace22444214a194a228f25e0ed3)
(br 123
(k 6 8 0x13760a8456a0c20e2229c9360ad429cada184fa029b14e40536c15ab1c0c68f87850d0719568569071988acc4187b4d89f2b56617247d6725092a7e3ec10c14f9270eb1f59c451ed3)
(br 144
(k 7 10 0x28429cc7a0aac15e69c5682314d3928c72bc599252e63ed3a6ab43ed5e1561ada71f18a80bed8e122531ecab53b042b63e7d899bed1f69c44444ab99848c652620c49b1449906ab12962a8449907195789329cab22a62bec85a3f195991d31cb90c7888832451d579c448b044592e18b4d57ab5a707)
(k 6 12 0x2129c8a74048fa870b8890946420cd342e728484fc5449c2e32b583abc8085ac0622c70b54998a53a024058e69b045794e5ca1215e69ace720876993a23d52b31161127142c53c655e69ad6233d))))))
(br 128
(br 102
(br 101
(k 7 13 0x1ef4d4751e0774f90f7314e47d7c6f59883a4e7bacd071911e5389f1bd670f11e2cd0e63bec4488ca1d66445394a42ccae8923294bdd1e11130c64469de890f74798ea949838a3a894a492a3a2cc59a9c654eb50d612735c650e47890ced2b398318d69f11f2ae6b8ca1c35a9e460aaa74ae7b964939ad06bf)
(br 89
(k 7 12 0x788d34d4445a929789395345fca63611a34c3cfb8894509f4ed345393f1b0bf20e4a185399ec4632850f724eae466768f8692151f8395754c87d0c8c9f73f206224455729255c7c2beb53c4ab3ee4e931115a9e28786955a9cf78da3c5589121463aae32ad)
(k 7 10 0x1e21cd6a55c1c5a88cc1c8ca9d5646499aa5f7111561169722221e3eab8cab4274f79da3e23e73112949f6464e6858d86923220e52858385251f085a9cece719232a4c744acef39ca5821a47b92b39c641ee663047b95f99a3ce641aa622bf)))
(br 142
(br 95
(k 7 10 0xa9598e71b24639b0459a462a5271e29992a0e153232667360c7c41c2cde325478b3243234c854c8d82af16a1323d91f45549331cd8311212418c642489122998a86393835c8c2b91e49cd6835484791953d4ce6cb)
(k 6 11 0x12111f788fb3c642c7067274a9304c77d9295ab2c6099631caf32d4518e65c24c18c857b2c60996c77d8c12cc48d82af789ac152ab478f1608ad232ab22260bec48c9357a3e56849aa49960bc58e95))
(br 138
(br 101
(k 7 9 0x15247bdc41cd616691438b37bc649088fcd491bbd1949d0efb059e7b412128ccd5ee4f49d4244d67b19212ef43ad43695e31d0a13e1cea7194887320d23548a92247d8d6ef1529f12254d4e7a1df230a6358e75326a53646a08939ee8fa998c9192341a7d3abf)
(k 7 12 0x13527aef3dca09673be9a1df233dd5ac51070fb4cd05114e883a4d1f48c88aac83bc488bee9a246af15e45bec45a5cab56b1c8d8ab56a222b5079084990a0aaad57c644450eb59791128697c6442854cf622b57bacc46d0a15e42c1c839321671b42d053a2644c93459c7bacd1e4cabc2e60e26cef2a53b8d854cd659c6435bbe4a85a68a907bad5533d169449724c86554a7622bf))
(br 98
(k 6 9 0x5fa7478952848f157857bc4ab15ebf4ec1c0975798612ad15e20f215589d2357ec11e23dd3a548f163855aa4f1578489827888c9e26d54d34549322663e1528f57a757f25)
(k 7 13 0x12912747b2cc716610936a3c15243155092bd1eb31278ca12cb9ea1c2155e274932ce2a51e836582a682cb27a8559bdc4ccc61969d399671128d22265a751e8f88fa2257a3c2267a8559afc48d8259835b2c29a918cacd0631cc1558c72cde2ad)))))
(br 120
(br 102
(k 7 12 0x46c9ac1c0c141e770b07758e36958c14fa731f9ac6452503538b327c34c9f44d04990b334d13398f859887a3cd3490a69ceb71962c949c9198588cab48cb042ad8e5fa663f1d182073539570763889031a3d3a3150f40cce69c943bcf6314ef399a71b04e9cd22339a641c1c4cc6340cd323a733a840e568e9cccec15f88387f314d392a3c5388583a0d6729)
(br 142
(k 7 10 0x2cc9792b29cef0ef1f3ed2a42c8188495f398fa9d5ac70af9486b31c63b4e3e13f1f0949ae3e2531f85b1c47c94bed26af28624d5e0b6c78fa9d2ac1047e4e18cee9d9283b9069d0834ea25320ab27e3e9d2060e7278fa9d82bf)
(br 138
(k 7 12 0x8fafc2bd212fe9a11e43c8327d0abf4ec940f639966910a742a7d7f1b0af4f84666aaf15357cbc6989f09f359072f1674757c845389f5095ebfa682cd224193eaf08318d5e20c9f42afd3b0715e264b9908b92bc77b1e5e2bc24c6b69ae682ad)
(k 6 13 0x256bf15e2bc9d3389d48c1c24c49abc39afe5687b0463811f039489b18c9f8fa757e1731f56853553210c16389d57cbc1826da68204cec125e0e2b320d031dcae43cc68f4eafc97ab58b25))))
(br 142
(br 95
(k 7 12 0x48c32e4669a0659c7d3324625cf6a709a99a168aa7a27a85d9c41c953a18a8f18ac127acb19683af944928a19a67b838a726cd318a539ccaaa4b03608a920641a744da9d97290cb5a9520af40c7792a3cc11129489f8fb2d3a2a5071364791ac16298c92a2283883aa446b058a0eec14e8c73054eab)
(k 7 11 0xef42c126d383b14638a726efb608d30d349b160e65860a4cc529a2d4d33ee52af0832d53a4552949b2c23ecb91b1e5e5d23e6594d314599973d8c883b1499b1c6095e63b2df642c63a4c7792f83b15a66b11e083b4cc6499568f578a111f4fb4d8218b0747c958752b63f2321662c644498afb6384a58234d8e9329d9695))
(br 138
(br 86
(k 6 9 0x1dea11defb08725ef7598a120d9663c645999632d2a127192865e32deed315641da64f5f61a68524c3dee2af0f769906cb8ccd4a5a7a2d32f3dda711)
(k 7 11 0x1eeb334c4f5222753ebf2322ccfb28e4fb4e7a085a6a7d7f1b15327c63a542ce322327569cbc2a519284854fafe9b0723e9e955085ceeaa9f5f91f1ef4d06727e3e2d5df3d6989f34c954f49993534e76bf7dc444389d5f877a843dc874ea7ab510efb2fd221eed33ed191538c9a688cf67210e9ebecd314e4d431c8c834eafd3ecb))
(k 7 12 0x1379ea9a9329c9d13a1a687a3ccb9ea1c4ad0f9e829cf54d20c9e9cd035388d4bd0b27caa907034eafc16669ca67a27d47a688f32d52f705c91a88b4e3e18eab1a67585853c650f2acd39e919234a127a47ccb2ce9a31c59a7cead37bab4ae90303d3b91b5d5f8bf34c5f9a687c967a2fc879a64683bafd3b250bf4ec1c4e8c72fd1ac10c73b92609e8308f30b4c919ee9757ab66ac5))))))
(br 136
(br 102
(br 128
(k 7 12 0x126a92829d13a23d531507153926b50b93f91d938b5858b569a0431d1fa082cc8fa0c9d1908f8fb4d3e2a45764f198e91f282c7859d48a869a334524e69c552556847a4c2fcf6609d55218efb18f194a9a47d96634d1e51525609433ec92c1e7e47d1d169a0a3287c96ce8d)
(k 7 12 0x2725f88f6989f2731d8cc7c83811ed38fab5260aaa12b420d292aa654e2829a97441a4a994e82e50227c8f1ec7320d32929547dad5761a71f23c389069d2827d91f4749f8caec1e56a4763250d1fa0a9c2a4b5274f6041a1ca79ac655a14f414cc2ceb0d))
(br 126
(k 7 10 0xea5c8756389f31c98a72a75ac7ca19de26698a72b58fa1c23e755991f5d84f9dc6715a3a8cea70d28c9de4663e875acf43a9de22aad139639d63f2117619d0b27d1d8f831d1d49c7e32950955381de3b1f23e60a9c8fc2cea182751098fa32955d885a0c46aec998849cc7d2324c956869f23e8cc753abf)
(br 90
(k 7 11 0x11e671267721a46566a720e41d3e5390b4788cc063a0ef1f09d2ed3f071762ed0142cea8f24e0eb4363a9e1b4b071839de2b48d1f60229c83aed0114e49e029f131468d21ec568e3071123ca3ceb0b8683ca7214e5da34abacf0b47853c7cf70d1de92c267a87084a7d0b27a569a62a2a493c64a5c263a95)
(k 7 11 0xc73d93227c995f83a9774b17640582871766082a4eac72ecf642cfb4cc8450d4e9288d8093115499c743bc2c9985ba1a7d32bf86a74848876085d9e45ca021e54ec18685d9e62a2121e62ab322a84aee7a212bb4a9071a72513a53a4e13ac713b07858b969c3642ad))))
(br 142
(br 102
(br 126
(k 6 8 0xb324ca72ec54839d0692c50bb315430704dd275b62c641e477167370c23bb4e921dc4cd44d39c88d2ec9ca6e47a4ca1a729b9d425c8f9bb16331f)
(k 7 10 0xd334ca414e698f91f9cab450e4e948d39c9194a53950c1c94902c124a1de5214e3bc7d034e9073a9572a31f2870362a6460856c6c478eac116707a48ad41c4a4ea2ba8f2527746b063f010a79c829e074394a021763054ea1056a9e87038c9f61a7290d3948bf4ea6414e4d1267534e72ad0ee25325154754789953b063ef1))
(br 95
(k 7 11 0x123548a4a8463c7c3493303539030a92bcef1f449762a48fa248f86781a9c908c759d358fa06bb46bf41258fa070d4c9030ef350819cd1a3bc95824648fa068d15e50e0627c778fa65fa9d2021dc8f54a128d9092ce0e1124c964bb1320e67746c040ef4940d421cc8199d1b09608a088923c819069918e41a0669a488f27633270892a4ea2a49d4c9ddfac5)
(br 74
(k 7 13 0xa717653c250146c26f2584b1454a6424c54a32af628d324ca5abd6a1a646ad4174579c696c584c1c405031e2272a1bc5095393b1f639193c46940c935dab48f8296d383c2c81a460ea4e9a67723469ce527a5c7d8e3bd07046a9c49a3e971f5d9190d33ba9284a0e1dd278cd2c4cc858afd)
(k 7 10 0x4fd1740e128dad449612c508f1dc81a3e975988ba3c97206a75dab431cbb29e3e3c509406862d4c50a75a853c658b0d40582286a707749d8a4e549272a1a9d8f1f7e8c7142ad12657ad449b144e89d24d6a127011a6fd4258a7708f14d268d83d2c1265095e5d8382ed1534d4245567077e9010c78a93a41cef5da84931df03569013ec2be031b0a9a08ad9dd32fd17315b77b4d4257c1d8b21))))
(br 76
(br 102
(k 7 11 0x11f4648f8bb83ca47d8bb8385f9764d2e4a1a9c5da563f350bf41d7629cbf4e881a9cbf948bb0a72da7c9d13b410ee2ed1b298fc940bfa0c6450c1d7618f25858a723c53c642ed43078a91908a2e8778cd058a2324e50baa9d42e53f1531448d760ea77858a71d4bb4692334d3f358fbf442d1f8c8839ec6394e5560f0b948bb0eec517f5717e539727d8c53bcec3b85464b4353c0c305723bc7e830d)
(br 126
(k 7 11 0x26a1d63ec7282c51762ecea176a12ce4a49e2a284776290b47c8588d8f9d5150ef41976c5a6878aaa0ea8d27d671f9ac840ea29d3f1f6398a5d8af1e24983c616752b49f8fb1c839238faee6a952624c4c12454e0eb315d890a628ac2c9f4e8a92168324ebb628af14e182489528d3a82da7d3a48d771f9a881c2c5793342e069d06740d1abb1065db1682bf)
(k 7 12 0x13b214045f8bf5488d2fd8220f352161cc39c7d1b4d90b141a4f242c9f41c792fd3a26a41e9b2118e9556c5411b075d982176c141d8a454206a71dd3a62c952903bc7e4a18e53c549d568c162d345d95e26741282798fc1e421dc819033b95f2541c41d761dc6941d521dd3a404bb60b157f0d)))
(br 70
(br 126
(k 6 10 0xa716634c2c20c5383aec42e6e779174860e9313e5d8bb54833a4ca724678a7cad2465faed723349087566b4e731f09ca3303538bf484286430714754a73258591941cef24e91a329286781afd7741)
(br 134
(k 6 9 0x126bb3c85da845d98a719097f070629a440e82795a86924e121e4c590ab4629079a8bb4050e1774d494c518a5d8ad2ec9f8f8bb94c1e42176a140c809dc5db157ec1)
(k 7 10 0x1011764ee021273584cf49e86924e1223c34926b347e02ad24a2ecc18c92541cc194883a4a2fd83192420d2bf60ca6021030d2bb5fc9456982176a5ab45fb04d24951b2970749cd612c50a747c4a63ebb928177298fc9582176691769a850aee4b298390714b3bb0460a4c253254787760c7e02cd)))
(br 148
(k 7 10 0x2fc1d478a125d9ead45f8a921e348bb84cf64a5345493abf838ef42501484206bb1d5e280afd82c507b28ec52fe0e24a62afd830d176698bb29de2808166698fc06361ec216a69d499aede25160269838751530143582cd)
(k 7 12 0x1f5e2c52121e284cf64ab50f1a698a17f094053a15e34cee38ad4c52fe1b0718a29c9d3143b8bb62afe1ac10773c84893a5aa543ba3e798089e9dc85a4e12ad1314356a4c50d3c8ad17284ad67a1ec53a7c3c60ebb0b983c2c9c8bb4e5e31f4abf4305075c8a0c7e722cd071239cc7dfa2931f083a3d76628bb27d398fc95e2cd))))))))
(br 126
(br 95
(br 85
(k 7 11 0x4ac4422aaf4b4454a93abd68e3d63a1eaa940e033710118b4196a0644d0d8890129aa5aab1108327cf3417ac9c12a67278f61ec6753c7c62a3e51d42504bb2a65cc555e05317d53350832ecbb310998a87993d05eb07)
(br 67
(k 6 10 0x7b28e80cdc8fc1c4c8a94450a4916a5793e40caf2a60241d1f5da3c444f540d0640d7610b2d24f11176f526f03a08f540d118a9a69d1a64f897c4d1f5d9354b4299ecd324e96a067ad0602c7)
(br 76
(k 7 11 0x80cdd0729cf723c539117bc3453ae42165a34e3e23e47e028525622c71070f5a69261a47881c9c579eb07116f74e845c04bb5c869abc216025dcb503639bc4451f3d53a107270c79790d31cd31142863a152a9f)
(k 7 11 0xf731c6290a7b88f31d6a3f12a47d034e90347842bd5034594209254c3445b1c84a7441a028f1ea42ae47e6f1154e886a0d6a47d2a424a9106838835497c419a50a9f18e478d34f88f11e639ec5990647da69f3c89388facc3440cde88b1d12434a0a74c727c7b94e283073de1a15f23639ed5275))))
(br 105
(k 7 11 0x2bc2b50163acc56cf745e1a21aaf9ba9c146c5106855789ac353e222a713386a7dee06fabcfc1433959cbc2fa7c539474bcd6af63c4c22e6b5789f117499acb3638ad1fc671394d6028e90d46cea6f1378e8999f89c99d8e2b49b99e2e9316a334f255e3a46d329f53c7c4e54e499420531ac6f17e7297b1e5a2b217e72ab24c9a9479885cd350d157559ca9e3e454a9a1a558499ad8e5cce55f07)
(br 85
(k 7 11 0x678fa9c22ebb4784542fc9deb411ea4a96b2d4fc1c564f54786717e2619c8b97c8f8f85d9749c99c519728325a152c5a097e0eaf0c5ab82a682c54455747ca61434144c8f92d3794e0e2853b4449f0730ce939b89f91c7d4e14296a233f09362a6a96c7d66c7)
(br 90
(k 7 9 0x83a3c89821e1b238f841d0486ce60e202a3102931464750149a3c0ea6f8ba6c9d8ea439398ba0e6eaf06f49896abc405270710127e971f358919cd0320e48e3e950eb0129aaca3a80cdd1e1d440d5e48e3e7b27626e678ba4c49a7d4ec7)
(k 7 11 0x43c7d1e47d4ec710e3354e4f90710747bdd7620c43672c52268fc8c849179ccdd5e3d449b142124ca4e3e83a54498de62c4c8fa2723084a551519ac59c8ad22a62ce68244c732cc5991e938ecdd8ea1)))))
(br 122
(br 136
(br 135
(k 6 9 0x29c2fdee27d4e6bcec32a2a20cbf2cc674e8d766a644699a2fd3a8706b9f49aa3612234d75493a11ed75a84cb5d9aab)
(br 145
(k 6 10 0x2bc7bafc8496a66b5c849526686baa4cd4ca7c5d8436bab52743bd3b154257e3dd096ba1c4e99a8f9092a44795e4fad44fb35ae455deab)
(k 7 10 0xef35cc723463a7447daecd1ae16d8e35c5d93e6bb1e76404bb266d720d0e20e77c5447c9d5623cef10e47d5694abc538954051e4bc97c1d1f3d90e55b1e96b509f3284f996aa1ec2870d41ced29086aa6ba875a8991f4a3a744ec74419475da3b4b25e574ef41841c9d2f59d562a16641d5612bf)))
(br 131
(br 150
(k 7 12 0x8f31e83690cd2e90b5917666a646b9772906f536d208f63d369212624d1ec72be52b508f27d76638bb57851abd8a23d1a146af0f29f13e994e841a7c49a3d6a66aac5d8bb2982747e559744941901598469e494ad4f622a8b04594d3aab04faad3a831564393ea3aece21769f21c9d88b2ecb3439e45dae45dca50a21abb2144f9154586f59a7532bf)
(k 7 10 0x94d053a0ef2bcfa27caf4ed062a66aac4a69a8e88d26e8f86832cd51d1665dca45dd053a26e8ed24106a5aaca423cfa4350a4750d4ed062abf26e86a625263a09b95679a6c5424e9bd362b69a088b20cb1883b786bd36d24744188f55b5c49aeea34123a80cde52b5))
(k 7 11 0x8b90f0f1015a88bcde1eaf04a53abf8a821c9f4eafc4eb5e5a66a645788f2cd8e0e69f09f399666f19a47aadae404a331c3d8e623d56d79b8ef0ef4d95e4f89f3bd56d791819aa72ace6d709d2a51e1bd0a4b532b38789b9ecab15610ac735cf6530ab9b89f7b8b5274a914dae4049f0ea949ed0a1169d0d7aeaa533230a94c89f42acd7f1b)))
(br 134
(br 131
(br 105
(k 6 10 0x27e8babc0fd0abf0854454e3f8a78f82950a6b13f45d6a8357ce424e3e6397e314b51529d57c742ae3e21cbf428428f69d579170e2c749b5c2ad8e1271f5384e4cd8faacfead)
(br 95
(k 5 7 0x12d444458a98e9ae5d94c8aa5ab308f1755e2aa9d2d6224544ccb50a83)
(br 90
(k 6 10 0x1194c4c293445068f0de24d1e14e934fb1c12d8893942a0d3ed70a74983594f3927d4622b290714469642a2b1908f1c63a1f51d3088745cab51835d542ace35b88ce506af)
(k 7 10 0x6387953c7c4e90a26e859c8bb96a3c6b9bc539ae13ab31262e50abb4789d2144e5598890acd4f8852a275454a557a0c24d8e4544fb354e274cd19aa515f1541859926c72be6ea106529e4217cd72229f0be41abd3a2848892d29e3f35668af8a8c735c6babd8aab))))
(br 136
(k 7 10 0x16a19aa769c7c2744f91eb593afc69966a18b5899131764f93247afe4e34c55ad63ec714a6685f95e8f9ec8f5ab5c418a72cc4f95e8335e321fcad1669f0cd4fb5da60a93da957e2fc20d528ca7c4197e89aec4b4f613e8347b5d6af7)
(k 7 10 0x1a6a70a75aa2eaf26e69bdc09d8faad8e13f197b8c735c27d0a49bdca12ac31e3e31cf73f91347cd74fb4e72ad05a85a88566d65a71f5392713957a5b3726e96afc24d5669c7d8e314cd2d49917e1bc9f69a15ae29cb34dcd70a659afdef1b)))
(br 128
(br 102
(k 6 8 0x10ab30b38d8b388a9cef10f3bc9f5a85393f1b42b5c31d5a35e224460f1d16683883aad8e0ab8787929441a153f110854fc1daf2d)
(k 7 11 0x1debb34c0be9d25556c709d2a57ea5137578bf31cd78d88b46cc74ec4795eab0d731caf3e93952ca60e15e47c1c47b1c52afc9da5227d56d7888932bc57c1c638af23c9f9d8af23c2a4ba9f55c463ab505798e31da7394287d1a7395755220e7d5a863ab6122bcaeaa5092d63a2fcd720e22c9bc0d46af0529568b16a938395a17e794c8b547b1e5ac5))
(br 86
(k 6 9 0x43cf7156d7087a3dde43cab6baec9194212b1f3bd56c718e35d3ed30a7698ab22c871428f63b142844fb4dee2858e23d2f27c31d3eab13ed36b8a6a8450c65df15)
(k 7 13 0x1de4ec5446a7a20c9f2ec7795e8fa06d7a6a5a13749bbe3ab515e46a2a22eab2fd0f35e7a968938eb1429ad717eef8a86990687abcbf35d8a8523e7784ebdcef8a8a728623c9b1179ca0e6e8989f14f1d8fabc57857aae3aef5a88f92987a36a73bc479563bd063be1e1df398eabd8aa30ef8a855cb42adaf130a75592363c7c8ebbd6b11))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [104] [118, 106, 124] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e2
        · exact e3
        · exact e4) h3 h15
