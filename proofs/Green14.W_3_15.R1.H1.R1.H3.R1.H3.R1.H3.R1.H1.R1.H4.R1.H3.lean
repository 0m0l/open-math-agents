import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.R1.H3`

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

def rootR115 : Nat := 0x2000000000000000000000000080800000000000000000000000000
def rootB115 : Nat := 0x7f750000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 104, 100, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 96
(br 126
(br 94
(br 93
(br 127
(br 169
(k 6 9 0x8b47d09212425d32d1424a8b344882a8433a56564cdeb210953999646cc34266a82cc4998952b65a42d0933905254fe2544cacc84ab50f251661bd4725e427489947d0e51e0b19)
(k 7 10 0x45b0c59c2ca3c0c14f45c96073b04590f3b59853a1ca3a9e8b20a898183a52f1c5428b61da4449253d50e264890a198ca492be430e97094a9094c60a166970734a9fc476524d6164953599a2c4a93a54a1c81a66897498459881ab50e224338fea1186ad8291d23af91124598623e734ccc4b0873a4c252a8d))
(br 141
(k 7 13 0x873a4458fea11d221cca22d42a71ea1d2849ea454a23298c4eb0d2a1dc618e94a6867b2564a61e8b509741c4a741453ba4a614e4652e46d649a9eaa90e99aa0b4311a4ba0453952653191914ee933cef81a2447c458a54bba4a621d052a4a129cc6cb10e54832a74af11a3a4caa944882a244c912655384cd4e4c8e956509579952a49495414e920a9ac7cef16e2252b53cbd4273)
(br 148
(br 74
(k 6 9 0x9295acf10639abc8bbbc3bd02618ef39d2c8b9320cb59599171429929ce661c7c98892d2d43ac925a3885a66a9a0d6f0908b29c39b0e6229ec34890f4052541e1335)
(k 7 11 0xa709916e9d92994892b45d22a80c844d51544919264424c380a4a9d24a8ca9cca224cb56a1c1952e23232c953a28f254d542e913a4c8650ca990caa71f650d4f19448a70ac9964a9d74852e56758939be86732a6a587b1dc7fb78b721335339d61dc469bc378be779ec7fa19954211a40b2d5b05))
(br 78
(br 169
(k 7 11 0x1f72f24a8cb3c6196f0f12d485198189561a5c4d5053d51226a30eb2849952a870ba9a8e9465021eb2b37acc23e95a485491284cd6022830974840c25611f225e33cce134f9291f49492ba48bc85ea43d1f0a54259e37a3f212aa5664a52cbc84819cb22aaab3337ba4a3a3e37c163283)
(k 7 12 0x8ba6b0120640d1799c647c92d3be12950448cb03a78a1a0cb34ccc38f88c9097aa0c892559f211099294323f3b8cc1448616959278191f12d1f31941b3c4ee32ef99ba4484212838390930e3e95a4883be41cd2b0992843cd430d9e4d53b8fc85ea4ec4965e496775912b1d0c397844cbcd64a87745d03206c343cd60220650d3b27c8499a0687103a1a77058c90b0833b9df3324a4652537c0dd36f))
(k 6 9 0x135525214940ca994252a32d5a4d484a550544cc48192587a3e12b0922d2585ba4494652964254499a4a14b1f97d950e12f65748ad5444ca260b19)))))
(br 97
(br 78
(k 7 12 0x12114b40e53051294d50e0e681ca60a3ec7fcac418379ff3345c1e42a1099a2d2b3ec53c6e5e29492a2aa190893d0c8f89753cfe0b19045cd4ba46445c1e422b33340c8ba1e8394f81cd50f0110620d2e33d16454d62332f5048fa1e8dcd50e1152a517330fb4ad4e509069714f1b90bd40ef43e667dd3c32a932b1164bc1e52257257c92513322d2f0723e9291b9abd61295)
(k 7 12 0x2944abd465ab4206e9528a9196a10cb99a96819d23594b3ed2ab594c047a92e26280d4d1b12f294a84b88b4ac6c8da028c91946dd28f528e90e274a2d5240c65c6c3fa3d5acf12b81839cac51ce6fb21ecb9494b262b4caca1a96cb7f85b15a7aa56329fc2849590935564cb7aa5c509314a89090ea116194a565611ea1266324d52f1532b4fd177a9ce36a7))
(br 89
(br 133
(k 6 9 0x4c444a122bdd2525094e875c7c82a970f1d2af94cd41d2734f9310f69d87adc3aca5a5e3e494f50cf311164bba61e48453ba55e81121262a1ba606ff)
(k 7 11 0xb509783a551921e7586b81c949585ad6606e911987a56495d64ac2d9255bcec7b81a9c2759620aa5a761e0f52553a53cac4264e54c40ca696cb4b8a125484a244252a53ca449c849cd2a9d75c7c22f03949fe4a481bfd4e464f324a8bcac92a33034ec547585aa97030954692f2556a47ce6eb9490f4ed3527e4d52ef320e4d4aca6a738fa4eeb0894f92a74c0d3b01))
(br 101
(br 83
(k 6 9 0x28eacd2467cd52b11f46c47e56eb39d0c47dd6f313e8b845eb28711f39a5443e2ee9309f616c971ea8b9cc4a88bc85097a8797488bc84e98ca2d9f33)
(br 75
(k 7 10 0x8f99f1b2123a53124274d256b0b11f42e127d91f23f2723e67c6d6b4328642cfb22e4e83119828b522e4240696f30cf90a16254e94792128e9aa84ad10b4a90b74ad65221c8f91967c84858a567ba63614a1960222cb57a8f52d51250c84948f584a5450529474c245894d6485d1d6a52ba53b33)
(k 7 12 0x4ce1228f33749cc0e9a38e98d887999cd6a3789d45a8445841480ba64e8b41a947a90b33c9a9ea2754b3374aa44e9098d890c6c9d998a9c04275e68db3c478898d8a921d3b3345831b3c8492180a75d69f)))
(br 117
(br 83
(k 7 11 0xfe610c2f313f92a6e2bccf94c0c2367ac855246c4752167cdde633d3f15f3716f2981a2c404ca10232c8505449ea8319e4154227e4a50999c949a93f94c0490a3e5663623f3f40e533132882a8494a565616a4ad242565290c0490a3e25505949218dcc51242499c845ae665654b2969599f2179cdc9994790c6dea73)
(k 6 9 0x798f539c2c159989cd2acf20a4860224e54c85ea4151224e830a3c95f23ce12734aa744964212a56c94f56784aca602af2661ec7aa2495858399ac81a5602b7))
(br 121
(k 7 11 0x22c9790bd43d9169a92135845d649ac252b010a78187da0d2e0cf99ced47415171910b0f590a32cf4588b20c954e8a11358595980a54e640c85889256028b5b867a2c406428cc0d4f370a12248aa553e2127da255e4bca4a336f13e8193b77d654e2924ac5498c2c4655e18ca4a325713e5ea709aa2662565058cb3d171b)
(br 125
(k 7 11 0x8db3c46d4e4151746d9e8582567e24a989c4958db3ea673067c6c2bd12b79085398e5e1bd094accc9b93a2546b8084fe0b6152d4e41c53846eb2a738c650126280a2494a559f0313e33a7e27480a16b793890a752949c849094a90990ccd2e12935c043a9130b1298c9ea44a9c9486f39892ca499c650940b3d5e405292024e94e14e812759e29c57b3cdf21027f4394c654e1292767f1967c160683)
(k 7 11 0x1fe20d6f31464485058c93374a7492820d6e8998894a6b3729f254c5d30b11e27d3a27c57a54e944885a3c3a50b47abcd70112980901909354a5d23a42b489988ad92a3329121495199ba5301b48415f32515219489accc492ba432c04c2a72527c92a13294a54a9a52566368998844a0f298088d9948dc848dc1632cf))))))))
(br 124
(br 101
(br 98
(k 6 9 0x11f10623e7fcad26bb23e1414ae96938bbac14182cad270f15a22d4e23aa10d28eaa42050ead152b94983fcdcacbc44bae53e1764652e8110e8f22e79911464bb43ae54b33)
(br 93
(k 7 10 0x22e2060a9322e24cb38f9fe8707f8f8b926729879fe117331031767a542ce0e8ca5628c879de8fa566611d4aca44aa0ab98b84a926598ff43ab4a123e7fa8e4a8d1058f8838b90521c1bd264190f175c9fea5)
(br 103
(k 6 9 0x10f74aa4998e23e8a5c5d0f74a8c4cd3d519d6065a5a8c52e4a9ebae2e8781729399aa424666a383a541729387849c5dd610e49ca4999179b94b94a05461335cc7d2ead)
(k 7 10 0xe999a34c309f99a8c11d565e29f999334ad86ad20e12aeb8b9fe255054cc19d2a74d2e1e4cc3c6570f8a8970f13a9e68bccc78a530f1e259a56256952b62eeb8fa4c494ca1293c4831f9e91f3ad0f958959270f25227de33356847dd7373fd4aa7))))
(br 117
(br 143
(k 7 13 0x9e5397e8325629cd69324ab31025292614a4f789724ea8c14a4ec8456a1d7610252cf5215389321d6618a995f8a551d945c93a1464994f1922eb95285187749c24aa8932cca39ec5d2a106a72ec8b94e93629749a8a5a8cbf92851967251665fae51a266f110e4cc2424caa4f503174a8a7629cc4a95a14ea58c88d1e68ba9484a2e955c8a712a5fa7af328de29f)
(br 140
(k 7 11 0x10507392848972b7172938281e6a535a7e669d13d329294f4ea27f298289f06b4de073d52a9c2fd3a4686f2fc2fcde8d39aec5193e41572494a9a0654e2e53c153a24f6527d5acf13229d024cd6e1732126e9fc152f498832bc45adc22c67a0e06a7040ae55e29d9e932e835a0a5fadc49aa449a845243ecdcb95ba645667e95a9ce6c5)
(k 6 8 0xbb31456b3c679cc9f0ad678bf14e51b3ce6286cf4fc0c28c939e846cf4e64fc5c6289d17ec514eb981827ec29514b55e53258e8b913d78a9e2227a629747313a79a7e2f2b)))
(br 93
(br 149
(br 57
(k 6 8 0x464e90bf41526a110549ae417f25388bf24b05509354948b933055ca34498ef29c43926b94cb141854229292c74b94685d3fc17c4f3da85864956d23f1d27aa58938fae53295)
(br 46
(k 7 11 0xf114aff27a9d1414cd3ae91220558ba4c9eb0d3a2dcb6a3a939496d474a57891f0a5474cf3311b297fa542a72906343bfd323fd4a2744ea8494a2e711164ca5526c510e5386329482a4e2e18a8112a909fca49179e89594a1d320f6414ff3d0c222e829fc879ea548293543a7586b9)
(br 167
(k 7 11 0xc50b75b4cb29166132b33d96e284956182c9174a4e23bafd2630c9318aa543a745f92a438952fc8752bc4294c590861ab43aa95d21ed7e24c7b4a8a5cbc599ed0eff166618c6052c5ceebf255261446323287ca49097e4aa64f60f7032cc6315a9313a4ab0d0eb9)
(k 7 11 0x61a2c7b24caba1c458f6498935f96d24aa4a950ef11264393a1ec9321d4a4951a24d8aff09ea64c33d840c15264cc4e91a52cf50eb918a52a523142fcea5052529c6543a95fe24cc510ea55c86b1dc5ba2c2dd4250ec25c9d27f9ec1bdd21bc775fa4c8fa1e7fa1d3b65))))
(br 129
(br 46
(k 4 5 0x10529490d0c8ba3a266b9908953165307)
(k 7 12 0x13328e31667190ff99c94569257896d564a54e899204a5235733d286475214ce0e244a722c4cb149d85f9be4e33c6f99a76323fd2708352cec2b59e5fd0e4b6511531437a96421d47fc54a5439275f83fd4a1324f4ec841feb94e8ff5295a872540de9d9393da1afe4a0a58ca4a4d572870b98ea544a8c32657321838ff2e49512a1bcea9d15324aff3a86f43a95d34f))
(br 153
(br 46
(k 6 10 0x14c5c98a254b99e9940c5294cab99ec5c4a98a33cc35c9dc4a8a5255724858a424c50a53f90246ae67aef1154e8ff52ba42954219e33e2e9d4a52a4858a18a631d27745d7307)
(br 57
(k 6 8 0x711fe77a84b90a78c828bbd424d57233dd29d13241d0ec51fe45c4f51a4cc25de2047519e43a34998f8a1102832127fa360e95)
(k 7 10 0x8d18a990499067552837a0e834eba48c88ca4a63568ad338c320e0e8708367831c95fe11a6777a8c509720ea43995d226452a1d8a22c74a4c87a3e7fa1d5a08383a1c5090741ba4439de3ba8d3b650b9528996295a1bc41916c34e87743c18e4aff08b30d5a30c7718d7307438811fe871429d10ea57488b21c771163ba4c77a0d2b4f)))
(k 0 0 0x0))))
(br 121
(br 149
(k 7 10 0x5692af10a12b49594852a844fab4578e64fa55e212b295ca4c4f5e25ca6653e06a722a30c9f8e882ca5355c878c548ac0c45d73279e9034ce329d15e49c5fc0c399e241572af498a512a77a74a70a578abc9e93d82a7d16c5)
(k 7 10 0x3dcf4cf93c251126694c5427494b1517170a39984eb0cf61664fa5c53a8e771f12f19e629414f53b2709f33e4f370ea1e27d8a8a7c553a29c538fa9d5293762ccd160ca3ea8c51ab4a705b4f8b327d2e45453c151647ccf27d469d15e2b28b4fb144cd3e6290353a967719))
(br 129
(br 98
(k 7 10 0x15a5b1326b92d2c5f8579f4a73a8aba972527aa7948bf4c8a3a3aa7a9e0b2b08ea7c9ba96762042767b0509f529ac4993ead2d6bf929294842bca535c960e0fa52cf44f95f2114753d270512949afe568b)
(br 103
(k 6 8 0x6b07d9ea2c20a9d458409152ca8e7719082a751605b4ea4c2d986ad11a3e92a56a8e9615a254ad4fa8e7725)
(br 83
(k 6 9 0x4948c93f4ce4a8b15a9e85199452cf4ad928a58ccec2e642828812e4a50a0d84ea94a0b6d4ee7b2b)
(k 7 11 0x50d2524a5685f963579cd2b2b094d2e4a27a5f88b56d2e6e41446ca411b714169e8f95c542e5262aea5a4cb792986414379229545cba17f250952e5872b3991726e1be771927e12717a58144d69f9dc9411a6b45905495264f5872b8a92b15a5ba2c464a5a7aad2e4d610f2510eb912e39a5656c314a4eede3a53d4661e15b257f88c96c4b4fa8e669d))))
(k 7 13 0x25e5245e2a811154155a3e8af27d2af112916caf4aae41331f9387492a82a4e1e9d02ea54b987a9c5c877a752a28d5a13a5295a7f1de8f865119779453aa33587fa4ccf0ff928ef8c91927a954960e9d458ad1720f18aa1ce91163fc155a1fc2e552734aa4c8787fa52954ba9c8a8ad22a9aa84b9438a129493c9515908475153f8ea43a2e5d23a43a2e734a90f454b0c7d3d82a7656c3))))))
(br 82
(br 129
(br 79
(br 73
(k 6 11 0x8296c2da8c628a98085fa0a6f2b2a0a0a5931632415d29d11195a4a8c9d282bfc4951935a56f12324164a8b816cb235cf54e33d17415f6b9)
(k 7 15 0x42c5cc048094ef304f4e8379accf7d813e42b91d64cd3b4dde71953a0c1845cad4d61d22d4fb809ac566023ee321ad73334e88316c6b67a8c14690ced173cd054199e45d4e2328f08f26ea7ac996020ca4dd070b29dd21954229d5a46432c844dd178cc158a8b))
(br 90
(k 5 8 0x33d2ec31727482c8e99a9de0267a8c274a790942274991e60203aa3cd7012749ea9dd28b)
(br 46
(br 92
(k 6 9 0x46498a3261232a4a743d9194187749b141eeca17f1d9881ed2b1d077679df21ac94f22e788c346d666b012368b917465e616495828772a46792653bce220875d99e7d14649c5c4999ec329e6b3d)
(k 7 12 0x1313a45fc042bd16c5116a7077a2d4e2fd3112a21d7e77cf49d887a0a0ae95d9115244f51731117196789ea42988cf8ca2d8b1b11b749310fb196785fc45316284a8955fc7474cd602f1049cc422ceae98584acc495ba576525198a84ca0a9362bfc524329322cd66022a465126458a73acfb22d06590a75253d4584cd2506c58c845eb2a09bc8b29dd29d))
(br 167
(br 24
(k 7 12 0x13b251e25fc042eccf4054620c5d9dd7e2fca319f532829d12a439465fbfcb34914e67a165d9e233d0b4f52a42d3d508932ec8b62a6433c7faee626288719e788caa32fe02a918649895106bf2624c50192a2243e6a875d921404444b24953b9aaed46b918628d3a538a0944a12168ac15261727f9e3351e27f9254ed0576e9)
(br 120
(k 6 9 0x4963a15c3692a6b809174945492b3b67a8c1dcd695b0c15c8ca3a6b29e02629174751967a2c7486722c7722287bb901106bf3a4de10ebf203593a66abb)
(k 7 11 0x7dc043a5170b18a809057489328ca0aee32495214b51923290c1541a9a7429d0615c47a9d1620a74abc4ad0b36afd2606b478af0127547370a949847c04a733d864ed1d2b21ed2635c0546495170d641ced1d0b31127620e2e6790f4b50f355dae44662a62a1607b90cad251419d9325050f31464a0ba576ff)))
(br 178
(k 6 9 0xa321cbf1464397f4113a62a6480aa45d92520c935f888aed01518439072d19642b924a0bb29d0e8b11653cec53a16789d66a1d422d764994e2fd3b2149682e9)
(k 7 11 0x13550490a82505d32b1019a85fa74e9406b22b4bf45683250f64185d9ec95a4c83a0d2a256a7256bb43830ceb3513b417493333d01518456567da4c99a0d7f49099a08b91255cd660246c49cdc2ed3261ae622274a71724eaec50a8282a4dd33d))))))
(br 119
(br 93
(k 7 11 0x20a74cad16c314199a0c99a8c264b95192b2831b74d943a666418266566b1729511695ba5862e443e6b3351d3c4158a4ed35809d221e8bccc8291574cade24ad337f8974cc4c5354853d3fb0c99a8d722427494c3d53d3e972a38d9741d2409729799845e42829d29d418505179999ca99dd46cb)
(br 101
(k 6 10 0x8c9d220c8f808f36289bbcd1b67867ba53718b1b276668b0fb4189d7988098a4ec841859e4ec642e60274cd54199a5c8b9724cd05203354e888c9c5662f33032ba66a88c6d9ea3)
(k 7 11 0x11150474c5c8b8b99aa748b8e99a84acf4ad46622cf28222b37275062b2479730127546fb0f6222c533d162966b061acc054640422eb3194e8a35c8a4a7aa71494c51999919297498a95946455d4f119ea2c98a924e88b1ad9ea38dbcc23c6b2967b3ecfe2322562b331ec4ebed464acf313578c04cf1e27a8accce028ca7516c3)))
(br 84
(br 101
(k 7 10 0x2ec45a4c8090167a8c33e164ce3e1864dd16cf8dba4498934a8bb0ea9374cac4592624c8f4a8f527b194054611623d46cf2749374c5c1728dced2e458799869720c99a2d3a20c8b5d9174989312e51a04499dc32a364aa2d9f21)
(br 97
(k 6 8 0x8b236bb17280a8c4588b8ba5619e8b8dba44ad2e3ed464044ab3d1622cb920c955dd3c3a4f1679764d60227abb27acf12b5dbfd2a24c1fe2ebb0fb4b88baecfb49b3d725d)
(br 93
(k 6 9 0x1411723c5ea809531dc8b74ccc254e949cac5ca031707721d4612aff0e23bae52641d0b4845c9031741d3c1e28b9983f8ee954048b90eb9518f12560cf2b7fa548bae5265d)
(k 7 11 0x23262a024abac6284d4faf18086299f1b3c52af308098a4eccd1645cbf4861642cc5274909fdf6282bf2029f75a0c25695789728588f12eb97d8b9095789734775a4c13e8bc6c79926fb8a845a2ef12e4eb172fb808f122eeb0e9478fa465173888b4ac6d9ea3))))
(br 79
(br 81
(k 6 9 0x3ec32d9e8112b1b3fc454b21f7278c9d29d0fb80ae475a36455013491b47c79c057246dd3350831971f29232e325cccd3a404e91f6b93f87723cf12e5264f5494644093a47b2c9288f74c6d9f17)
(br 121
(k 6 11 0x27b1b05698a80a2e6e48431517318d90178d64315163148594e629ee361171778d24274a711b53c164227a8b3ae2f19121658d65a84ec85f64f453c849592780cd5d6b9)
(k 7 10 0x3a4b91731708db164208b1fe4e19eb92752f214188ca7493890c152eb949bec485170c567d2490c66660a6cf3144851999a744d467c8666b915919f2199c6d2ecb1216588ca2eb9172464b94ec9c5c9338bbc506202416329d1210f33d8b93d82ae44a8d682bc526eb)))
(br 139
(br 69
(k 7 11 0x29725187494045dc644cd96e923224ecb0cf99b0dd28f1d68583a51f016193324e82b3d9623305205775308cbad9e85a66404e9a58cb3a62b371ea1e62cd667a314f52d4cba4830d9f4b2ee420cb67a8c27a5d27acb67b0dd31b22a3a59e1ea8cb3cc5758834cd7633c4ae925252b74c548c85da48a4b3dd3332929ac058646461c05e6f1)
(k 7 11 0x1f675832ae576830af749f6758bb3ade23acbb5ca4c0feb95db0c5c9d22929ea029906580ae4ba202fb172bba7a8c8d91e28dd228c41aed72cb1860e98d8b575b3d4649499147492e57618a8f29c13b4ce327499c8ca3d9ea30b9465062a71951aed9681))
(br 144
(br 69
(k 7 12 0x33cbb3142882f8fe799f4d28c9d21969708385aeea69d082c9d157d88099f2779cdc629374659e14f3f14661996cfa5865a744bde6a73149e98a30dd232e32cf4b867b0d771b22a4acc312a4469274ccd76ff)
(k 7 10 0x8324cc30b94999ea30a37f89328cc35caec30ca38d8a31768ab0dfe28cbb126518995dccc80bec888bb80b0d725d0af24df62e54661824ca34c9d2ff0fb4194661ae5774f11b18ab98f8bb7f8c31473746c5d8c34bae59ecb))
(k 6 10 0x22349264e91962a688a64e95dbfc26576f10991326713243a0a615dae40bb1b8897229d15315e2f3097538e98a8445fe990ff3a91582ba48893d82ae576c3)))))))
(br 130
(br 74
(br 132
(k 6 8 0x11722f1b1d690893b2cfb77ca43be863be8e1277dbbe7abb0874e8ea49d3e4982fd32a330e371f24a2be4e8791b15e54dd7254f85fc94266a7319089b893a0a6ae94f62f0b)
(br 92
(br 148
(k 6 10 0x12659a06730a5a1e9395b2c24e5624c8faee7a47d1247c5d9272b2072539895bcd0ba7a64659461328959ad4519262dc934acef3784b95e51bbd2b79bec5b8de25d9e4ad0349976c3)
(k 7 10 0x65986cf0b74d55961c7c92a6b0b0939284ae7a995d881c959e24a8b9448bd663ef110f67903628f30b32ed322ed872b8f893cac5a8734cc0e173112b30e7a22461cf59e3cd8a19679a373d039cad769945c2ee7ac38fc44196cf5a8bb4c89930c4cbcc93b2c79899519871b12b4ed3261aee3e0de5a9437dd647d98a81073b4873aca661721))
(br 116
(k 6 10 0x8f90f47dde8bb2c0814d54661b3e2f1b049c5566127156188b1fe94b0d772b12b14b8ec5d2613e37c9d0f59c2c4ad1b948a724d2b4c62a14e41cc61703)
(br 148
(br 152
(k 7 11 0xbb24ca730c75cfc12653accc39f849accc38789fa9dd629cfb30d772b08b29d6652ccb3ed4616cb35dbbc4ad267d94e24c990ca40a9cfb448fb0c3a59f6a32cc8584c99489a595795a9ce619ef131485a656b03)
(k 7 11 0x65bbc30e3b2b26e819de32cfb256eb257031771f0eb2be5629e06f3b682bd074984e9756e8b2d424e56a7b0b1432cbb3edde81859a06b529c49b0c77bec49a6430c932ee564fd0f77861bcc499be076d2acf49f8c3186b505da4eae47696cb27e30c93ab8619271da59ce56778314de35c2ca726a408decf14e67a1627f1d499ce0725))
(k 7 10 0x10b4451d0ea7790b236062175340cc446e3e316423153d7888f3c42d4fb908cb3edde29cc581a06635913a7f902475e288846e3f11ac88b3eca70b3469cc5da06ff0a73abc443d4ea98eb49d0354eb28198a243ce7a236f362a3e49440e362edfe29cbb39b164224a9eaed1f7883991617f03759e6c51e61ce571f05fd4e070b12b1271f788a5cad037faee6299)))))
(br 98
(br 129
(br 73
(k 6 10 0x464284ad27e4a6f09d3c41ce7f29928bf2be6e8b111465024953a14357a054b1be524dd3f2428ca7d72fb2521fe5c976324652256826290ae6568c9e48ca5d02a70b29083c906b70978ca9d0299)
(k 7 10 0xaf232a715e2754e7b092a32915788cc94a5883a1ca445cc54e81106225161ecbb20d421f67b22d3a22c3ae52ac9724fe328153adc09d8c972fb419312fc4de4288a6289222276b24dca745d031945a7c4188ca6290a7cd624b214c6163bc485f6833ad4e2364ea2c95a329e8b944a057699))
(k 7 11 0x972bca72dc54d1b5da6412997d2d3f4ddf614f4f85a4c2bd0629d16102bb4c8f117665a325ca05271704bae64246c93a371913f49d06225264fd2724d73217d8971f64bae596265191264f55eb979a7c24263242734c893a0c48532bb7d893a5c9f659272bde6ef))
(br 86
(br 64
(k 7 12 0x23e3fa8c19d46bb0633accb518a3146bb7791916b294c606cf0af1965f45a12464e92e42da245da9693b2e2e33c2d97ca70c29eae4e905f2e4b68981a4c1df59424af3ac8aa168b79885a2c7dabc95bad263ad6646c848cb8bb3c8d9f715519193a485ae6069f)
(br 154
(k 6 9 0x5db0c98845ad65229dd22eccf5cc0c33de65d996146cf19eb51294eb2d86ef17647d152edfe4eacc23cff98853c0c53c2dd2445721e68db3c1a4da57c2e129f)
(k 7 9 0x24a98ae48b91f77c244ae8298ba424d6624ecb77ca44f525778b327aef22d863c47f9e2b30d23a913034989d24c74a12750976585b1fc9749849c5d03519a53e591764a60614f4f13acb618f117678acc4c5d294c0d261d2511ff3142428d1e4e9a53e6d)))
(br 90
(k 7 14 0x40d3e5196661a74a71d65198681902cf21632dde116a719ea38196626e53c0c22cfb32d1e4e8cb78bbc4cacc948efac8b398a12819ea2447d0b848b39483991659c2d32a108d2656632c4fa8cc311a4d5213d82da5c35a6512b38f8205d73d53875a7c4e912b38582bd0303196ef27a4f5d69f67ae4274af8594e27c8a94f0351851bbd96274a713a4d51b0b59986e9)
(br 78
(br 116
(k 6 8 0xcb08151853a05971708ba12a365bbc22f1524abb95893cae16b310b8b8a593dacacc92aecde2165d9a442e4a914585656e40cf54f03)
(br 140
(k 7 11 0x9eaa31727a266a3030abbad1b1f73f398b59f6ef0cb4ae3eb3938a8c5c9dbbd762b3292b3474f448d46066d22e8196640c9753881c743ae2f0944a044b8f332c59b0e4e46c9749d036793b4ac29e7703276fb8a85bcec329129128f092e57721)
(k 7 12 0x4a5590f33eddf090fb2ce5227ab33be12a105f8ee53c0ca78e6b3948ef1d685a7cb38490329e65cd4778eb42d670950c94aaa5a19675a069f2ce4a2cd03186ef9e82ce7ac345c599034fc966a24a9eaccef10b4f9df358489ac0c24c39b0e6ab39485d96e61932ef18655532b3081c961652c4cc9c978fa7e42b9)))
(br 89
(k 6 9 0x1464bc7c949d226498c25130b103749037f8e9495e22bc65a5284a5d72931de658458ff37c6499425423bd174251213b94a7b5d20492cd572bb)
(k 7 12 0xeb6788308b74a4e162e576af19e464e91d24ee328940a8c4dc4999f25081679771908b49ba55e19e8c9c4e91324ddf68951849436bee529306f749170b2ed4242ccf2ed730307dabca38a9036783ed46890da4266aa115eb95dbbc658e909374c5c46e32fb8a884a248d9264dd031911765ba4659d64c5f6b96793540c81ae42e66b090579733545d2681ba6169f)))))))
(br 136
(br 74
(br 121
(br 92
(k 6 9 0xeb4fcd4ef13f031f625d6a2bca31cd328912b8b93f7d8a3256af3e8af1cd3293055513217d8409cc4f92e7b5a897618af129a79129e9cd32cf16e16c9e9cd3e20d5ec5)
(br 120
(k 4 5 0xa4c54b6cf44fb141f559a487d2667b1f)
(br 141
(k 7 10 0x3fa8c3a91f469cc4a48ea269247deb211ea9498a2dd122fcf50ca89315321dc32a24bf22a19512f52ed6425c4f98aa10af4c99e8b2e8894688b0965555d208faa30995195e2c6aba8e6528479539cceb3d)
(k 7 11 0x28ca911651c9c2b29f85c0c5f8b54f903538fb519cc9e83dafc758eb81cf56a24c7516a990fb98a128d448eb6593328c49916afa795929e2ecc4758ebb79574b95981cf4ca08d3e92b48d245396651cc5023ac81c2cb1a66fb28eb3a9e2bcbfabcace729))))
(br 143
(k 7 13 0x49d0f0939ce56c314e4c850a64e645c53c5d288939cd4299498b1aa287ae5296184c91ab92563d62ef199aec4864e8789349d0f9584ad0e67a2eb94dcf199b2c4996624c812e44c91a735d8b387c2c2844ca357614e849d44f8eacf0ee398d62aa752aaef3da65462aa8712b5da64cf61c6c24ca32cd1a1cd422cd6a133550ea55532a38d8555271733c1272bba8b34aeaa995c8b50eaa7264a4c5de2eb)
(br 132
(k 6 10 0x3ec659d64a5f6132a327ac38da9c8d9313d66626b319491705128487b0cba43cef18c733a8ef46c6e7abb1264f8754a6424dd670b)
(br 154
(k 7 13 0x53974871d45127cc345c8d9e2cf11a3a875a9d0e1e2f58b83adeaf12631b67a248e89321ccf19ec3988ff7aaa4163959f67a40c48c2c9ebae0224c8d29c2251ab5102c398ca44f576143294999e809010935dcae2e21675c041ec7375b3d6a25221e8d9eaec5dc0440b3d86b9)
(k 7 11 0x89031c769315097d2656c51f68599ef54f44588b29c5cbecc63ed3e0e6538fe9f24e2e1f48b29c80b0d0e1eb214b481cc4289e34923678cf59e5d067cc5522371d5b69225681c758a22e4f53e610c2fb0f1aea7a7d0895b99e8b7a9d40a250cae920ca899890b1865dc6e7a4dc1ee06b980839bec5fa7b031212fe5696a7abb62890ccccf42d010f12ecf5ea99)))))
(br 98
(br 121
(k 5 8 0x29c9f0b522d3f0313f458a093f45d161de8baca7e368720626552bf)
(k 7 12 0x14e5ca3f2113f4cc90c6d1625c9984f99e7357cdcb90a931890b3ce71b2cbec4391b2a48d88354a664246c8105d40a4e2e2841cc839792b46d4390a65debb1173bd0e24c5ca7c5391f54a0642cb0ba3a9374c89f13e6b1521f65abbd122c9d44588b4f8fb1fea1499745d89ba7a597d8b71764f95a66422dc22e679a4349227545a7c7d8fa45a4c5d835cdcaba6f1b45a657f03))
(br 90
(br 89
(k 5 9 0x4bae656658f175c7c132eb948819ad73010ea13e5f9ad1a224f5404b94cc2c5c9d6a7)
(br 79
(k 6 10 0x80c0c27b1b53a02205495693526f2106953a2d422429eb3d72f319e1e33d53a0217ecf2029e9ad72eb19e1498db3d5a80972a3)
(k 7 11 0xc3065cf512225ea5ca8c29ccfa4a7a1339bb3dea252f3808f3424a11e65399ef590a2c519162e4226928b858892b47dae59e13d44adc2e67a815382fc85cf6522fe6e8b80c0c29c8db3e060a79ec6de625d9633d862921f68d9e6b744c542663665c7c5cc0429289292ad8db3d46ef)))
(br 86
(br 122
(k 5 7 0xef11e9f19e3eceb33e5e2a423d4645a7d7e752668aa5e3c51b1131533c679e54681)
(br 138
(k 6 9 0x30cbb43aa49f0ff3c5264ccbf0a95263678cf53e751124f44391f5197f491967fa6f3154a345250e3c451a35123cc872367da8d3e81)
(k 7 11 0x12f2fc6797f03146ef07d22d7e3bc77aeceb2ce5f4905923ea93ecf44388167884aec5f8ef51865aa66ecf25e3c484a0475a36a99ec7ceb5519e47c7f972bb0549dea330e3675b3e5e11a2a88f3fceb4915281cdcb95f88d13e13e815399e6505d99651c6d5232e520cb2ee36ef849d67b35)))
(br 70
(k 7 11 0xa32fc3e9760fab33be3f191e6979035fc042cc8faa4fa2ccef84cf41465fcde023fd1b0eb4f92b3ad66236a3549963f5510b2668b8ef84cf51228c84cf4bf508bb216499773d1265dafd7222f3708b30d179e832a2d7f2925e5fae6033514910f314f48ea62bf50a0240cf30accf5014c5523cd3f331668d8a365977170a3548549df1b79bed1315)
(k 6 10 0x41926af14e67a8c26ecf5191b539422ec7fa9e428b0bb9584f532bb13d4ca8e3614f1b79bbc1d71f7890b7facc236a33a851cdde632c816190e29c5faed32a9))))))
(br 142
(br 74
(br 76
(br 144
(k 6 11 0x1011d64acf324e75a064acfb399be9241c892d54f1e6378a1759ce03290fb959ea8586f6788b1cd8a1cd095dc6c81a36314cf0e681a4df6858c542e56126bf20d76b92568da06142b95da16ff)
(k 7 11 0x11b10249c5c51e6217f4b4965224cbb22c7b80c0c5da3e24c49bce532b0fb3ae2e4a657370bb419015254120359399262ee564ac8d9722edff3117e5cc06070b11b9588bbac95aede23cceb3c602f50ff256f18f8b9206ff85896a974906f52e0643ceb14f0323ebb2ecc525948b52247317ef120683ae602b3))
(br 70
(br 148
(k 7 11 0x45bcceb30c3ce9e6196a92880bcceb9facc1f8c6224bb4088322ccb2ccde2976149a2a1471b1670b32dd31720233c59a0e730c367ad4808ad2bcb77da24df0308bacd124cd038591f5d86f3cd4b0a122cb745697492668193330d4f45e97613a4398eb65c95272b)
(k 7 13 0x1e70b454cf1fe1fd4f32c2fcea679e6738aaa47d9338d9fe892165d93540d9eb917645e3e1528b2d66292bc48f91785c2445d12619172cccb0ad8db0e2a4d428e2ecb30d9e1618ba4c8b8eab385ba4679f6224bf798bf75854bac7d987171530347877225e21670b12e57bcc5acfc599865dc5c39aae3dc0d7301))
(br 64
(br 97
(k 6 8 0x3a49d2571f0b524279a49d3151d220f09318e940d2b28a2ebb17617707169539672b3992121f1712f2b65840e4aa4a756b29)
(k 7 13 0x2bc4ad5e5994640cfb3185791e51d04e93c62e5b10b3ed5e7912b748a32567da12af2e881a8c33aec4ad7681abe9e19c7f659442f8fe4ad5ef312b3ae3e62a2a2cc8aa8e760a73ee434907385ba5093a875a573329274c543c5d71f093a367374a130b8b90925684a630b4551f79a7c7d9d63ac8abed465d8948f293958a33ad662925c8eb44cec4496b298187da2490bd42e47949cade6b7))
(br 97
(k 6 9 0x4ad032069594241cf54055284a7419f2154a1233cbb455d31b11fa491f848bb47dd2ff0bb9588dc1c2a68f2b398a5cad9729)
(br 91
(k 6 9 0x2ec8310b3ee42274ff4a656930fb46e42a32364a6562932990bcc7593a7facca49015253129298d0552484ff3c5125254b0ae539f637a265303)
(br 103
(k 6 8 0x29c6f46cf11219b9e4b89122894724cf3490f23ad7e4e84d4e7318d93178aa49aa16237176588dcd576e9)
(k 7 14 0x3cd2175a9c3fa8c85abcbf1f685d0481a3c28a82548b351cad8492145d2b74a7442d03a490b0bebb7490b84bfc263415485dcadd2f111740d2b78859a2ca32bcbba792b65875cfd1720e5fc0c14ea0a9ec5496d252df72b39ca4206ffa49d23c55e28f314041f7151ea838f30ba0d25090b385ba4e69f)))))))
(br 70
(br 116
(k 6 9 0xa927c286af27e2f0b03ea673554845526a927c6791e4fa8e2ecb1462367545552c310f24e4a80849e2f2b8a83aa2c57a1f1749616b3)
(br 95
(k 7 11 0x2ec9d46c7d91646d4621280cd5d69f19e8a87fa2e1613abb33e32525152d49fa8624e9629693274e65ac965242ca5ca4b91168aa7603030759768193c6d256739484a657037f91922b010e3254eacc26f194c5013a9314062aa9)
(k 7 12 0x2b449a7c2b5018aaa45ca4a1bc971729f80acc0baaf49986405761d480c55522d449c9475c7c3cd2b98c5425caf7993575c0424ab995aed672f2125690944811250c6e6280c5456a033554880d5440c945d99e3ae3e4f2922a603158b8879e7150eb44c7c358ae2de3f012ed6641d49112419351f71519eb538cc519126276663fd764d59f2515e225e24e93547c0606a3)))
(br 76
(br 98
(k 7 9 0x5b8ee40c0c23ca749aa414ef33acbb54cbc8d93e2ed5208b949ff0b116499069d81afc4591b2dc2de668314b4dd16937d8b729c49aa5d6106a92028da2d7652433cbfa4ca46797e53c6c4fae495bfe0721)
(k 7 10 0xa316654afc5197f0125620d4617224c773ec0c3acbb42cfab327d7f250bb40552216ff5983ae02b3102a32162a67e46e2ebf1166794123759998f33acbb80c853af508b30ca38b8a119ef50b73993b012e64233d2524301818b91131f24a5cc2c24e81afd2137c0566b5))
(br 64
(k 7 12 0x29c3ccb34fab449b141e526618b92bca71e44eb0e2e3ad152ec8c95a5aca5672f17218679893275f7157a89d1521f6a92887fa9cf293028a4c5cccdf62a5962d6069f62c841e2f512947c6594f338ba07194e8fb3cd1740cc323e8aa7c4e88bb2d264f94479568890fa569497aa7481a9d6aa3186455464ad172165122ac30b385a7d5a2165d997211772b093bd616b321649c5d3ae9)
(br 58
(br 79
(k 6 10 0x166ad1353c499bfd5a1648091f4cd5b094653aa3216808fb3ac75cac6293b038c885a3c85c6c81bfc3895a9da4885a2d52bf0c58d9fe20f0916454bd53b211968da16e9)
(br 84
(k 6 9 0x972368b1d29d12e2b5161eb214eb0c7f8f517e7d2853ab714948495a43555087fc858a24297a9cff3c9033fd463fc8b8ad95a75d293)
(k 7 10 0x17e748bf3a5e293093568a34eb0c5799e5b853adcc35a8bf3d4e94ec842254e5095a202890f149ab4166329d5188ca744eadc3c55a15b494ea4d7e29c971015b8b78d9fe89284a4a029d90c0c2de5210b4b97681a4dfe425211165dafc8ca129492b90b0c2c942b7141858bb49e565bba53ab3)))
(k 7 10 0x9d15a5ac0c6288a9eb214e83ba8c2aafc949295fab42757ec5818678fb3ac959765ec554a4c4e96a548c50a745ad606b711e4487fa8ce98a8a322d6a1cc8b6285aae432e66498a779bd44991733d16bf3a41c5ea568f5455122e4ad288b95aa8d3a9f))))))
(br 148
(br 70
(br 74
(br 132
(k 5 8 0x4f52510b2ec939ea03171f629f255dbbc42e629290b3ae0335)
(br 92
(k 6 9 0x196619fc2dde66588fa1eb545d66891e67599621e8d9fc7325d86cf20e4ae16878af24e579cc39a56eb8b88922e7381a4c959de20ca59cc938ba3e4ad2521683a1f4f0c61cc6749c5ca7b0e6abb)
(br 62
(k 7 12 0x1dc85a2abf0c32ecee5fc7c2ccaf498bf52d772b0fb4acffba865986599266f8a88d98799c5499a37579ac1c8383996acf135a791b42ce6bb2790f42cf619639aec9395cf48584b5d96a33c7d9d693159579670b2d2bb14659d2ce62cd972520653e162b335838b52cc993dc043b8c340e0ee9)
(br 152
(k 7 12 0xf33acfb11b39b0c85879c2e9e19e65c6d87351e63996e22d962168b3ad0f4993524c3ec8b54932735d887a4c39aed872b0f320d9643d865b87330d760f399c550f2c31b51bbc67837ccc5bbed1222a619f6a92367da8ce70323e1fe8b85895c3d1524e879770ba78859cccb92986b319661861b3e060878fa2566b5)
(k 7 10 0x10f1f68d9333ed1246d0f65bbc448b330d7649cac7d8e65a913030a3448a3679355d92b3a5271724a236ef126296bb39c5ec228cb345c659262bca967a2c498cb67b0e6a4ccc3196568eb57c5c61bbc49a7a5b89357c0cb3378b31972545c8db0e3f59)))))
(br 90
(k 6 9 0x5693d44a8c618e23e95a8b18633c6b0d6679f4ad4585693d44a8d03030a34e8819d68917e74a74ae42495a071535835881a5a5c65a8c9abae3e3ac7317e8b2bc448d674a5e16b3)
(br 154
(br 116
(k 6 9 0x45abc44a8cc332c6791208b8da66a365899a8d86ef21628cbf2bc5d498a344c0c2248195e938b88b25c44abe16b3)
(br 95
(k 6 8 0x11b13b0b22e236759ce4a17424d427345c0c519d6172a15d93110342ccb0145aa442e9e53c5da24738b85d9ce4a42e12b3)
(k 7 11 0xb92b485a12b311230d72508c32ec2ed968b56841aec56a025cb0d524043992e890b9a7a12548cb56aed668710739a9e08aef2cccf24cfa4947d10332d16549960232c83a7b033bcb322a32d0132aa54233cbb19e1fdde5987f99c619fd52cb56877a03331de80c249e91b3cd078ac5d12a3)))
(br 138
(k 7 10 0x28ca13a4ad137524ba2bca139c0c11e464fa44a8c8aef10e42d033cd4b5f838c948c9f4890de49ba48ab315e4acf352d665683ec9440cef79c64ad206779f68ba254652ca31130330c1134b81a562be16b374a04186efa4856a2cc33ec819bc3ed3b678ef5d9f63207332d465fa84658a32fdf6891f665ab662a9)
(k 7 11 0x6d07f9f6924ac80c7d0bae8ff6190184acc29236a8ce95b9193a5feef17e7f8ef40612a90de30cad498e90e665a8d020e61cdf6a314f1ce96c311b0ff338ff3351aec3fc99a968151b2dde1728715e4e926bf0e23ea96a3146508cf24d7e15e8b206c20935fa84af378a12dc40a8e96738190b3acbb17e4ed4337c0c439464257f4b14b8592b5dd3c40ceb4e92b5d90315f5752e167329687b2d6725)))))
(br 76
(br 90
(k 7 10 0x28c62a020b748b14799f62fcb785c06428b073758b7798fb46d17518cf61a541ad7e509314485b8debf628c5495012e45cc84ee31461946b94088b28c95bcc6f4ac0c0f635ae53a23e6b12a6f809593fe16b3)
(br 98
(k 7 11 0x2a48b08caa52737893a5bec127458e6b790a2e24d6514e7354bac1ce368b9de1d6a72fd52f3152174486563ce7a8c9cd4e2547920c730ba4aa428b5b82e82ec2d6e8b5fc0c0917da0e80c85162fe0623f2f2662d26f81c85de1743e90687106bf5483390639c7d2abb)
(br 74
(k 7 12 0x4256e752123ed4642d5e47d095d8c342cbb92d3c758bb2791f1fe652288fa1292d1cea730a79887da1695a4cbb5c895ae4a21e6a5c04ca11b42cbb5cdb45da16ff968758ff4592b39a4c4194b39aed4247d2b22e858732e6564b63f491767992b81917425f623e9323eb785cf4117032ee1e0ff2fe83034ae1731216116b72ec39a8cca53c06ea5d)
(k 5 8 0x1de819035c8b328c1f4de418cabba78b916536994e725))))
(br 64
(br 90
(k 7 10 0x3cc3ed2ecb12aa31166592532ceb51c5c7593122507459312a69da972551c0c628a34a89d29c950fb44a8e06b712a0faa3146ad206292a5c0d17be91b22ecb9aa559e1c49ea929507f8ba06a48a338ab53ac3)
(br 98
(k 7 12 0x103242cb54a5c45d063c48caa5d62560679abc399177591b798731760665a9c9e90345de28c8f10cb0baeb2ee2e81c65064850321d2e1f433c9eabe06fb0ba65c5ca2116cb2bc908cb8b93d3ecb99592b4645d81a9cf2930f31bd2a464510e679a066f4e8ef0652ec0d4eb7)
(br 74
(k 7 12 0x5b1dd0716653cac3eebecf25674a667d94e84adc16d666192e2cc93578f33ed4641d17186ef0af499872b47d094d5774f14e5797212b538975192b59b0e8214e57a4c57b3cf22bc7717659c1de27322e7da124c509a08b7328518de4ad1b2eceb53cc5e289087aeca31fca22cca73c8a7146ef14e0c69151c5d9e15a7f166972fa11f7d8b9de9aa8d86cb)
(k 6 9 0xeea338c9416e438b7519f64a4ac8728e2b1902de07193e92b4662a0b332ceef14664ae926a8a85da1c29633e66ef928659aa8d96ad))))
(br 91
(k 7 12 0x61ba45ac0453b14908fb5094e2843a6ca771d28b4e8a307d22692909494854e8b5ac0c53921508bb30ca30fa8b4ebbc5088b74acc3eaa41d3414b4a13e88b29c831bcf12844594e65988ef84832a4477bccfb0caa7216419666f42512256bb1165da56c322afb12b499670b08b3ecef4ae2af34269e95)
(br 97
(k 7 12 0x194cb51a2c90acc236a143aa422d2b7fa6a1269aa2ca965ab4207317d87fd2ec24251b40c93143359e8bb8393524cff1315393154d1c919584ae2b47256ff25a509074add335a791b43c8d9df4722e87a4c95bfc968ca13d42285d33565a541fe38a029d13aad458909d3353fd66b5)
(k 7 11 0x65ab462c8453836abca7448bf508e9142a32fd3a4d48b14e6d56c0c2ed7e749094bd212fc458dee94eacc2969ed3ccb1fe65a8d5a09ea9cf243cc58aa907353ccb207471964ad76e93e837d04792848f2062fc6f29d1221f2b65bc43ee7e42c37976a929e56146bf819ce622bd4115b2d29e6594439a861295))))))
(br 154
(br 70
(br 116
(k 7 10 0x13b1468bb2cc313312717659333c58612737818cb116999591fe2ea330e371511622e2e17317658458a322cae49c5e07010953aa4a3bd12495094f851a2c22d531b61851c5c30d5222d252771730d471b65b3c46c9f3a8972a49f6588191e102735cc5d2607592c0d2745d670b)
(br 132
(k 6 10 0x652e4ad41c4e8ef1de83c5d727faec6789bd2e028bbcc8bbac12af393843ace4a8bc2c61946858ef0af2fe0f175d8c34c445976224ad51bbc518a34fc959f1b)
(br 128
(k 7 9 0x28d164fc54578ef0ca8b518654fd644ce2a8b90f47d151464ea6f17aca2487a3e8baae10e23d37519f461cc62aa920616a952fc40d3e59c96162cc75cbcbf8f85998695176878783f8e70b32c5f8bf48aee2eb9)
(k 7 10 0x2ec85976a110b4fab46791b858f326e65ab4958a82557627b072b59f1b61aa46591b22b035190b59a245990b33d6a21e8db3d86b90a3146bb508237078aa544a843aec398c6cf3ecf461cc55211547d6a2ee2f4916647d4731448c31e627d9643ceb59c7c45dd61524fc6d0f658a961b3c46d0f9990f61895928958baed72f1))))
(br 116
(k 6 9 0x28ca92168b90b67867a3ea31863ea12bb3a837a2e53bd509448f18aa543a828c0d2633d76176679958644867c6c59c2c8ac0d3ead)
(br 132
(k 7 11 0x45c16a8b7991761c6c9e8b592897195ea3ccc312745deb41146511d6254ad61ad53b3321e7f8952b586bb1ea79a2e3cc75494f54fc2c0e325146f54e88716c65569534cceb236f315ac3117758978da8d6acf)
(k 7 14 0x22ef17aa74b5146ad13a3e95a28cb329c4fab485881946ad67ad45193a13aa33e8832cdea1fc8ba4c45d1b8197665b3cf54abc4b349029cb52a8fb49788cf29c8d8cf8bbc5ea2b4a490f46de256a9c81877c6d0351ad6628906521d5a3c5217aaa44a84fa9cc332861b3d6a194c314e32cc367ad642b9))))
(br 98
(k 6 9 0x9522ca91162752e39854a76322de36fb08b8c8ef27a5ba2e36f322e4ad1926241afd52eb22e2a48ca06a617f213be364aca93bdfebb)
(br 74
(k 6 10 0xf52367dc249b9e284a364dcf10fe358e61ad4645c6cbb3d10f45de21eb217fa3621e8bbc4ff46e963fc9e8e644c6e12bb07d929ea49d2b2a68d9537fc0e623d6130b)
(k 7 12 0xff3c51b1f7214f47faed0b040e8ebb4cc892561462a57e7d8184f97f332ee4365103538b35d8bb54996321075da168310b599195d9bc85afc166bb909964a216b305faecb2266a340c5c28e663fcb35dc85ea9d16640cb33bd125081ed429f1128b26e7face16b5)))))))))))
(br 122
(br 141
(br 94
(br 93
(br 144
(k 7 10 0x13345c29d12c30952c44aa944aa84ff430a774853942638489513a7106d31a85873527e9d93b7fa660871cea6a78f8a719653c1431986ffa3c644c94e9190939adc0de31a9d1214e993f95d1ccc34cd1629d0ea9)
(br 116
(k 6 9 0x24aff24aaf0a7438ff459b42548926a8b5784592f357fccc4d47fcfc7fcae660cb35415865244a91650cd61228661c142a4c2ffae9fc849592ee63998774fe460c68722ea70f)
(k 7 11 0x7fa473146425c79a493222c8754887b0e7214739a469143c48a1f3584d2c42cb73bd3222c875487f4cc8ec3e7226687895289433584cf441cda2128cabc3b8e64bbbe66143093f877ccd511534acef3cce49ac644ce6b0987d641224c98e4a14325a187f6181fea72512548a1f394d612244539b63305)))
(br 97
(k 7 9 0x564a947c5492e47d332a50e47a744cd1f3991e11f492552eb11093990543d2e2ae5667e7315931a5e3223e7f9cc2493f2d8ff9087987a5d52a712a3a53d0ca82cd48b9fe82d454e21f352a290a6b058f8b548490bfd05105a18659ac25625462a7f)
(k 7 12 0x31a9c54ccc8aa165789723e7f2bc4be12ef5384ac541d3374f5494fc2c908fe4cc4d6df3d4f93510b9ea6b5722b2f51d5ea745bcc4e88590b84a54e65b95e1165304d67b0941516f30a12dd3584a0a47e167353bac8793e43cef4b89d27c77a5cac9fe2a266319fc3fe924ca66730c64cd093fa7d6216a3fd327327c425de978593321e7f94c4d445a1ea99ea2a632a620b35b7a5e7f9cd4ecb)))
(br 119
(br 136
(k 7 10 0xea50d32a342c90962659215d83a9394cc7d467d1e621c7545546ad1325a94a588a50793c4c639a657629c6282896a3cd5d4e8b7989929429cb1328f2788155620f75b53994794c9f42262a2248a9e27d588812c45d53ad5473d)
(k 6 10 0x3cca323225d96267595d91922ebb45546a50632129f3f82944c9f4ad3f92f330958b8979a98d764845bcbc525193abfc90a2e25c6522ab584d64998789f61e8493d8bcd546b1))
(br 139
(br 93
(k 5 7 0x254a943c4a9fc4a88b1526f8ea22990fa4e8329fc3f9092a57e734aac430d161c49532d52a5)
(k 7 12 0x42c2769242d514aac42233d54a16a7088aa5355393362a16314990fea7089a493a3a616629114d44d4c5b7cf54e9f79a2c8790b2944ccb61531139ac51e22d3ecb23a9a94e2bb432a4a18cb350b53fa4e44447996a554cf56229511223271621fd4aa98aa8c146b10e640a9e6a2742d946b121ea75480cb3d9a935444a5206a2a702da567a4b488cf552a885396e6ab103e92b119e911a8c54fec3))
(br 84
(br 154
(k 6 9 0x15a21d3a484e979a2ccb28c28c43aeccb99a946594632cbb4e84cd0ebb06353b2c43a76a33eac45d9621432123ee92c4ea2751105b3e93ab1439e6c3)
(br 142
(k 6 9 0x4cca73cc4caec9997653a8c22ae93a8a74c9e6c30e9998bb4c8979d27526586444e979cac1d4a52645bd473a8a3a54a74cb0d762658a314a72564cbfe6721)
(k 7 12 0x51987151869d196c512d3f9161fc8b9d89fc8d0ebb2121fca348484cf4fa424bb32c43b0d3a266fb4ae5a42414f230a37fd76427d19648d760873e92b2161a76cab109528d4e1332121d76464979632b0bb438eb28d6279d245da668fc84fa28c4550ec3568a73ec42b0c618a3102c33ea1c53839a54a721d766587d29d4654d3314ea3459d4459762954632cbb17653a8cfa29cbb36a667b11)))
(br 79
(k 7 10 0x44462c142c62282baccb13982875cf45391f8c96e26e53a2cabad67362d6622f30eb4f45bc754e28ccb58851ac51d23f054e90511141516cb62c841ce1622d094e8710e3095884e8ea829cd4e13785a2c74a221b49cb160aa70959e95a11622edf3d5388b4ec25e6495094cc22ca64f4c6a765845a129d24a84ac54735)
(k 7 12 0x135151465e64456ea714a0e29d618a75baec8293b21d4a17f334cb143a60a2ec58977274c8b110558899abb114caecc62dde60fe2ed6f1d4d42ed6e3cc99145053fc44588ff41576414fee96181462282b0c5193a30d6229439a642663a82b0c711474c962635dd0c5d8bb5885297658cb4a123f0561cd48887f58a3e225090fe51916995dade4295))))))
(br 120
(br 117
(k 7 14 0x1339ac1c2ecc649c141cc4ca4cfe33cb131c44254b14f62282853c8d1f445050b199c1c162cf91c266a9f21247d0f41d099a8528a72667f018e89905ad06399273f8fa56a723f0904ca54872fd761f56253cce22a924a1525b9633d4061e4448ea0b019384caa63eb311d6789ab3e4a4d61233cc5828a5414a91334ecd449b160e33d1f0bb29d0e4a9192a563332568f91999ab62317)
(br 101
(k 7 12 0x21e93ac48382c60267a8cbb91a4e27c54c1e660fa4eac429c9d58aa61f351073fd7699a4e0cf4ac449ea6414eb39ec14319264f55229c9359ac61f2b0cf5190f4c9332671526b09024a815192b3da08999869d9ac3d621630f8892716230cfe5dc3e0aef)
(br 93
(br 149
(k 6 9 0x107232b30e99aa3a10743e6a7d5883ea7a8709921cfab188aa452a221fc972256222c89264c382bbc82a224443fc15261d254a4d4a1d2611d2549f5620bb0544488aa487a0a88bbd3295)
(k 7 10 0x58a3a47483cf62223a88bfd0f23f079a935474950a996a822766b0707f2febb118b87fa544a887a2b414d546a52328aa4ab177cccae8b19a851c64995991112a1066f1f50ea512a4e92d4f48389520e77353eac49693d9fa655323))
(k 7 11 0x16f1120435a642da1e0fb3b51ac48f887a653a4984cc3caba1f114154e16c3e94e24ca72dc3d632b0a93bc1525b5399f0fa59432228c8a59aa2c43e2e1d23fc5d16a90448ee43a8d623594113a52cd516ef99888b3c3fa5c16311549df33088a1cb199a2a14eef09329e22a99ec3e56c3))))
(br 127
(br 135
(k 7 10 0xa74ac99a56c31262cc9aaa450e5af911e538fe45af60227721276f9276bd8ab2c1326f59830d3a54cc35ed46561f31526a4b5f24d57b0191852552a399aec24dd288843932935485332c8b5e84b8abaecdeb109722d7a8eba5670b)
(k 7 11 0x2a58652d217da5c1525ea2df622cef61ccc9d97a7c858a3b213e499af5f642c4854954cce22bb1199184457691a767dcfd522c5112742a64699c764252ca0ccdde30ccb52c18e6efb0bb77ccc2aea4ab49d8c87d54cedf2a3))
(br 155
(br 117
(br 94
(k 6 9 0x4040e717799fc808ab997233ce12a90abc2482ce59f0b20a18ca984a021028385abc48c82a5e7380a16b7)
(k 7 12 0x4046789cbed8a49d3b050a52c4991014c9f705909054d6129510b4c94a3148cb3d0b8293542d2a20b2121682a6a9ec25031711908c8ca734ec256211727563099a82654f018eaa417e19e7b8ec9c4fd4e99c8c4957e2654653c7e0248519162264b15188b2c4c55b87f23d2608151c959f27049b3e42fb829252672347e1213a58a3e5459f190a7276428ea7aa912165b162ef9))
(br 132
(k 7 11 0xc31270b0b1548937cbec5e8bd3e53e77b2c2dc4d6169f7984e8b17ca0a4f50539a7df62f4930ea9f65c9c6590117a7ca2333799212dd277d879a7c4d5e6bd17b3385a2c4841273d58a2a67be442d06bd7dabc91893cf501282888ef7cccde624f354f515282889f33365888aa4a0c9ca08a9888b1275f3330757cc55f6a3)
(k 7 13 0x133266af266a9888a923b219c92729648833d028348c9390abc47ccdf2fb19e33dde1f2ef1f2cf2f4fe2a4ef1169f2f64ecb0ef32c3e5de8b99b0c1de8b8ba463bc77a46f9659114e51703e94a56cfe22a907f2a4ea8b89f0ca509fc4795ab131be5f6a3)))
(br 78
(br 169
(br 117
(k 7 11 0x15258cd492c1491a4abd1434961e28c59a1458932732a60e1bca7286891019398a9982c8490a6a25e254b3a1c85175891724b0b8288b246bb14391a5e13f0b929cc85acd7b092168b90ba090142ccf9a82fce69f13539926a9202b35888599e8b22e93a169f20285ace0b1925ea185bcbd23848fb13249a47014cc49a4ecf8c8b34962e0ce3b89937acc30a4e5da8e1ef9)
(k 7 12 0x10b12667b2c7d89a97b2512727659fc8b996465337d92785a2c45a4648c9a9df33099999054d59f2765a8c41467cd441af616254f92f6461f32351867c8e42152b119e77be4418833bcce3bd96bd99aec959162661f2a94e4fe4b1192a6668b618414b745ace160a9529625e9862cc37af4a94ca0c414c341d0c45926b70f93bd063bc7d3ba8d770f))
(br 183
(br 117
(br 144
(k 7 9 0x49c4ed9f1716e2dc8fa8e7699c9432d2622cfb5191f2026f59cbca5a661527f1bd27071465b87f294b721cfa1fc7720c734c8254e69f20a51d325e8b7a0accdf43051358ca27c5495ca19fd061fcfa1fccf4594e22c5b952b311fa19554654399a7cdef3)
(k 7 10 0x3f93e5bcfd7b1d14a5886f22ca75ea0b3527e058a7e173343e6a21ca326ab127f058bc64216bd9292f4f62e50d2f17b2519e8390b14f3d79c5e6b0922e0b384d063e26679da45b926a10a79ea87058e851a3f432dc8b8ada8cb350e0b279288fa8ca1c3c80a4a0e743a4c9c58cce32f9))
(br 135
(k 7 11 0x1f277a8c2f4a9458459769ccd5dec324230d7a2f521a091507758c648cbbc33d023bc8b52c86762b283119a0cce2e24a96a72ef2872182867d0c28d4a5e963332669319e45e66c39ab2c45cef286a4aed0649827a5c58932419263a516670b1a48b19a9bd670b)
(br 132
(k 7 12 0x3bc77a2c48517a592f45c1df3db5c9c7c89520c6b9a9df3345bcc20aa0a6af393941282bd3bc45c5c77a2e33cbd45cd666cb25e504bd3e66612f90ac50510639916bd13349be64efb14924b35939170cb58cd44f916bd99c2c49d217d8ef1de21d7a9aa46162fc54ac44a953350de679def9135678de1873577af666bb)
(k 7 11 0x3bc83877a83338bb2c77a2e589172969dc863a0ff590b7449532124277ce5195e9274cca587d29e76a314f1463fcf64e53c629df3d99a2df2f308cbcca345c1468b528b75ed0499c76421e72712679ccc3ce4e9d89f1fe2ea37cbec939170b18cbbe670b))))
(br 117
(br 124
(k 6 11 0x17b2709f939449aa4b1f276a1a7e2ec58a7e664cc9d95d7995d4cc064f1909e93b80ab68b2b680a64fb13e22ccf27c99519672593c1491a3f0923aa4a321fcc52a67a49e4b17)
(k 7 11 0x132b31239f89993af42f4b19aa3aa924e16255d3f339a9059f8b10819fc162f1910b8ba0a16f23217255ec244256e21282d1c29cd2848b74cd2ce646509265054285ec5c5ecfd7611d4cc04a19474cc164e23a9ac1d0908ba0d626529c41af55321))
(br 132
(k 7 10 0x1491965da171723e4be4242e463ccfb9f841bcc91b2c91a16b39384fa2c41bec3f916c30fe90a2e77b2e6642c48a432319e379df335daf4484659072779927485f64952d28693c5e17050a38aa421df3d939277d92728c2dd4690aee4628c6b1de8b08b77b0c35946fb24e21d5277aee66f9)
(k 7 11 0xfb1def30cb77c8d0b24274c5d41242a48b33be327488bacb3354ac43ed234ce42121549d3271d3338bc74778aba43235d8bb3cc8cbee7e4664e52477ce4a91f71999af445d7630c43a2ea30b72a5864853337aee460a5a8f214588b3fc9c22d41938c322e7e49cefa5a8c146ef3591927aef45ccde649c9fc8445cf393a8c1acb17995f51ccdf6f9)))))
(br 71
(br 117
(k 7 9 0x41c49d5b0b20e2333349e16a91338e95a42d338c90584c5c67a66406464144a89f4294a3ec064e0cf93cf5338bbe467a0e24c7385a4e19451163195484f622b1314cf9593d4b496a9458d0485a7b050a99ec462e45c32d633322ecf0fa48d0f96c04918a7878c58bcf5f353)
(k 7 12 0x1df3311d2f4f98b8bd26651be646cb23a7797b0b2668b852d472719e5eccdf2fb08b9de8b9990120267c8c778a32a4b11de54cf62e45c548ff235eccd960a999d4c2a66693be5f61271707f49d96bd85c245e87f29e7a8091625496aa6170f))
(br 117
(k 7 12 0x5fc650511749c8982a32cf17e82c2c29e3229e0ac522284a32859f48b962232936291724a49e32f9678931394993eb385ab451962294b1146a73f90f424484f987a9d6e484539271762917858459466599487a2e1f622a754cf445d0f5399e13987ace16bd)
(k 6 10 0x51916c3054a2f3d2b4bd99b2c6795e2f45eaa666fb0bd49c933f9334588ba4c24b4b4a9d282acd5f0b14e28e3e22d861325496e8b1328b93982a4e170f))))))))
(br 120
(br 130
(br 119
(br 129
(k 6 9 0x30c61ac4c50e918651cf5622d58a6b08b22684d2e4a4f444a74ad948c395a9c22e4e95b3c16e562572987856ca4236da84cf64abb)
(br 101
(k 6 8 0x21e3ea30a38f8a12b49d26656bb0da2b4c33f8a198659cf56a2349d162ad51c9c5195a4253a2cc9d4c89e96a92d0d1a1fd870f)
(k 7 13 0x1dc5ccf44693a4c93d5aa2426512172991391033dada8f094e89d2b54e7b28e8b0d62753d226a61953d16a46a2458ab49615a46a244f61292a744e95aa73dd2c4e8b1296a79e8b15691f117270d629cf645d2d12b311a5295743c4696d633185c93a50a34e6bb22a2267a1ac3d9fe4e87916263150ff44ca69622a7f13a5694f0f15a4e99e8b11a4eaee56c3)))
(br 124
(br 98
(k 6 8 0x1171345ca5a5645c9445d2549a06bb14e24f1345bcc47d7629e1ecb2828b93914f3d8982767a568435fc4e4aeb)
(br 86
(k 6 11 0x819468fa4c8f8a745c9cb0e263cceb0b6a4e56bb21223f0949b2c4ae1ec3a19fc4562e27b138489307f47c6fa1aee4a8d22a09327c8b18c59a3627090fec39e851ac64b27)
(k 7 11 0x22c2ee3a990f3197133f96ea70a5adc3d9172789c24294b78e8a71268fc2422ca73f96e9d0932ed1684a367aa10a31d6cf0a359aed1a2ec7f107a5a8c5bbad3a23e3ad9e8d274e204fa8e9693c4c5db2c2dd4e25693949761b4a367c0c4fd4e45d7649d9eeb4ac9492896cac468eb4ec959e0bb5293aa343e3e28c75b3c84932bb0c33f96e9d0eb2ec53848de0debb4ca367ab9)))
(br 129
(br 98
(k 6 9 0xa38b922d9eb5040a23599e887a4e52a714e8bcc45a92b126ad02d9b5273d538b544457a1f3945c4c2949e9a67211a4ecf5722ec9314e5093b3d0933693abf2b65325)
(br 103
(k 6 8 0x16a116b54a94f3d061ad67ab911d5a91d4a88916a812e45aa551b3109d9389aa74e20ef2942449ae51b25)
(k 7 13 0x7792adc1c64a749ac2273d8492b1173d509d24ac7792892a8487ba53a2dc7716e8911384a4aeb15f2b4a892a352b56a4c44cad12684a567a1ac56a4e4a20d472569324e30d0914725469add2b115a4ad3d2766a0eb44ca44487b22c5b4a87b43d3f24aeb4ecf56ea70ba4493113d4a8459033d1dd3b255b850e1f3125250e124a539509294255a5cc951abb)))
(br 139
(k 7 11 0x49a548174a350120e26ea1ba52567c6c93a56b307f139a5c045a89aba54acf45b0c286952b4fe12a929732b46841a34ad92a5ca4d8abb04aa36620ca8d9293508d98d459e29c83106bb1125385cab32b504a7ada4d8aeb)
(br 89
(k 7 10 0x16af305ba4e4a4960e24e4eeb0eb21f1f18692a4c4ca4abb4685ac7c930b58fa74b193cac425622130f3ad265396a43ceb17230e0230e4a714e92521eb92c487a241e6b593946425d66b0cb879d6931392e64a84aed1b35)
(br 149
(k 7 12 0x29c8b62c6d2707f938a762c4c93a4c4591522a8fc6e6a15a9ead64e172b5069ac8b58aa2d8af30b54959eeb1324594e27d2743ccf29cc6236a73987f141264fe45c3d261434ca3423516539326307f43d1647d0f4ca4d7618a58976539cc628b5678995d98cae862ae52992a4dd615e7f0af3fa643fa9c368aea2aaf3fa2c0fe9f29c67a5cf633d16b503d916cf5a8c553bade695)
(k 6 8 0x4a90946ba4b913b2511f495461fc74a4a84a8e36cb2361732583bac3a62a40474963276133d9393d8d8a728c235d25cad63ef3)))))))
(br 98
(br 154
(br 93
(k 6 9 0x2bcfa9526627606bf0ff43c8b54a1c4ec5c2e52a0fa45d7295578379ad2522d1721d3a8d0938b8f911749cac81927074a8f912703267175f9332e49192b4650799be42fc773791648c833eaa50ea5)
(br 101
(k 6 8 0x16acf1529314e4f9ac7f9338888d10298a4e1e24e0e9509f998ef5a9113e54e8716a538d22a443d527ca9c7ca4cfab1)
(k 7 12 0x222b508d6794a9516a99840ad59ebf14e4450f45d2a14f2b45d622662764b2b5fa4c22e6645c8d8b635cccb5080ccd0e8b4f888a0221e328b46c4ad2b035382068a9c45b9588b83a555e46c49abc49c0d7ef31175492b4654a3e46b126b11179589383a555e2a446d2ab1206a55f858c64465627d2745889387cf54eeb)))
(br 150
(k 7 10 0x8b96e2ed0345d1b291162355a4cccb3cd3e1e6af2e52a22c9f24c5da1d531103fa4c9f659d622e9312b49ccc49bae06b112b2228b9993308895f2b49c5c41e6688a2de624699aa4ef2670320699c5d7645cacc0dd6a5)
(br 158
(br 124
(k 7 13 0xf633e567d07595a9c27cb733e6641d1187a2c0b6af3ea6640d4e226692335915e539f4538a78a8ad88ccd16f307999e1b50f111de10f594fc544fc4c2d90e9720e25e8789a2e662829314e5b87b2c99893234b614e514e88b21e6f29d0ebb0cf9989d92879d654e5061e13a611267d0af4996e8b2527990e21e933aa9e26eb)
(k 7 11 0xef65ac46597632d2624d5232ddf290b1093879252d52b2995c1c959de19f331630f3bd9646c1cd3f3327e27e668b79c441f4a7aca4a11613aeb37c94ab88b2ee1e2329d758933a895a4c49bad62a70f61bcf345ad6520a7498f62d517370a74997618c7533cf34596e2303))
(br 138
(k 7 10 0x8ba942b64699be42daacccca556c4494a22293332043c912958b9337789348cacccdf28d21e588958888d11a4fac5de1628d07d2e86322d1aad7cb2c4cd162672912a17e7d15a8ba4c465614b3fa4c88a2e2e2bc49e26959fc65a5625e8b8cccdf2f3)
(k 7 9 0x11341d0f20e87ca4879771112394a224a5d71720287a2221e8d295115dbbc292ad8891315b4b126bf256b194c0c2c54b94889ccd162c445a7ca7116ad658a510ead16d4a90e8d22e48d3343a757610229eba2949356c5c8c93947ca3abccb568a55fc4dd6f9)))))
(br 138
(br 90
(k 7 10 0xb111af30e94a84aa0274cd5e69f1358391b149839d280a2de60fead0892b4fe4687f74a2d871707d2b68213a469114d67a56c2636112a31466b4ac4265e74a5689a2d860e99aa341f48951ac596ef1314f5273bd023a474a74579462766b4ba251ab3)
(br 86
(br 124
(k 7 11 0x13b14c499f48b14f231090a6a592a7c5892624e1e0fab151acc43d1a4993d4948faa51908d29546ef998871668d29e46bb08b9992b25711878ef48c4e90f2b2ae93c4cfe44c549df2351b0c44cfe2361e1fc9f2665da3489a4d521563248c424ea43ccddecb0cb22e6632ca5a665264f2b29693c4cfe4a52f48c1f67b2714f1f13b3ec6546f3)
(br 119
(k 6 10 0x7f95243d09408b330ca314952d967f26651aed1b2910f61843d6444d030908184c6d4627c2ca8d96266a35dac461976a5047ceb3d093a6f093ad263632e4711)
(k 7 10 0x9313345bcc999263f891ca51143b0c43d0243c8794727588bb222a32469dc3d1a43e7eb32662668d948b329417649d656d46ca61e1e4890a7255e67f49c5d9667987f0fe8761aa6232b14b3f933459662570f14b3a552564e9459fd8616622d2a8d11a88aa5765651d29443ea28d24b2711b41e5247e3a88aa54717)))
(br 78
(br 81
(k 7 11 0x4a4296324651612780a32f346e124ecf359cd43cc83c6cfe4950116640ba440a251b1724a16e4fc4d7e08e7d8cbe43a4ac8fb19588508ea6732c166029ea32c348c466131b9a9231d265225199493d465f2ef)
(br 135
(k 6 11 0x20e27a9aa332f41d073311a5b88354c8c2c49354848d06b177b2c7c9134f5de41d2352ccb44c97a7b2b54b0c89892a36569da2eb3)
(k 7 13 0x12b3cd131871b101232f991aec3a5162a4449428b61820e8b67aa49f3bd9622d2b2568cbe46797f1719e0b12dc814abe67aef5d8f9404465f28b9dec31decb074a027fcfd2b549197ca2e20cc377aecb7332021094fc066a959018b8a7285f213380a7d2b084ccd62ef6588915977c05867f)))
(k 7 11 0x22c43a767d07d8ca4af91164f919779358bc6c2a492a2e959588d1de7d25e7490e8b22e779d24adf29508d41841a2d2a22ca322e8321cfaa99988b8cf95a5421c833eaa646bb1d23bcfa0e93e9d4cf0f2519d3173e5161468b8a325c8b679f552c31013a5162851923ae94f846a5b4909991651cd60ee94a81fd16830a38b87f45a5445d4633c809fd167d54899cac22cfea108b99c65f2f3))))
(br 142
(br 90
(k 7 10 0xcf3ac42602f327a7fcac29e0275901518cf405871710f4688d24e4c8b946c7d3a5391713f358972bca344a3602b322617eb7928bf2544a88b5f8ad51c945bc4e660892567ab7538954f53114622d7f25678a32541ad1ab90a31ac67d0cf67706b28d1a4ca2452a4e5bafe0303)
(br 82
(br 128
(k 6 8 0xeb14f45bcc8c85cccde6116f34cc4cdd251b0d5335053a2de613374a2d865dc5c5192a28cbb54851d3d25147433b899a7c99a6aa38c89da664cd5d7f03)
(k 7 11 0x3ac8b917819e6759c444cbf28c5f9467d8c8f311354b0c8193ea35c9d29d24a2e5328b93328de617e27d2653be5d71f1199a9197f8930935caa6564ac95a4699c65251728ca65f2495192568ca4af98b9254649506f99afe06bb2322331787899ae42a4e3310715fc944d4e22ca6d27ca95fc6606cf))
(br 70
(k 6 7 0x358f95199725226819e665a544f8cb3ad2645d46126eb28d671f01c546f92ce4a22d1722f094952abb)
(k 7 10 0x45d033e47c8f332c8b9f2a399a7422de66592344d0327af375a9c4782a4eb33458fe40cf9518a9146f95389d49576c31194a5171177497e851094a606424e98ba55020a34664b2912a92c5c358a1ca53d4abcdf21e6951337fcac3a529799d63ae1f17256899133ccbb4e899bcccb8f93d49d512669ec65d6f904acad43253133893d75892c9ca91335fa27194ec0cea93))))
(br 146
(br 86
(br 124
(k 7 11 0xeb1468c997291d640ceb27d461163f8ef43ccc3f93377a8d869d094c4d4632e6627b198191975a9c3bd9630c93819270a3c251777d2c3e94b3b1de46b2d46b11463fe6619caf819030ea2467f28c8746c2517a18930ea4690eb9296324ec52cac1468d13ab184ccddebb)
(k 7 10 0x8ba0677aec1131d73d81c64ef5382d9d4a523e84a348c91a875dc443fd097783bd46a70ef84a75024e4cb498b340ccb0b33bd4647c91c252abb46ca45d8a32ee2e24c46aec46a8d66256c314145d298da8c4f894c2546cb0953f88d51aedde23ca708d35acc959292da4c9d92616c63539190a547a34d6a31460eebf1bd262544a4fa8494b1943aee06b1))
(br 78
(k 6 10 0x8ba07410fe0a3389d2b3468bf204951467722d6f2906983a061073494aa318665ac6720e269948a313e59a357213317e6b81d7c23567291d6778bf81b3e1335)
(k 7 10 0x33cb140458a023bd9f0311110335678ef528ef30c819dea3589f433d0233d323bcc30a377b2d620ef67a646199628e06b1b29030faef3a8a703bd470940b3c5181968da1ddea33eac66b3d12a42461966b90b33bba66a1d23eb0c28ddecb5884aca48489f5ccd59e8d)))
(k 0 0 0x0))))))
(br 116
(br 138
(br 78
(br 124
(k 7 10 0x22c48ddead2771912114b45a464e14e8bc8d4645ca787acc5991614eb309f9da8c296768b8c88ba2d524156f0322e40d4e53c3f96e4bddf3d29f2b465162b43bd173d16f2b25653d171999bcc33d2999867ccd164654ebb)
(br 130
(k 6 11 0x11ab50fe44c4abceae878b35acac28e9ca8e2620e164bd2b2d445cfc2447f4596b2723e93a8de6ef11a9e8b648a1e5192d4de124f54e146458f6234d75f5ac0c43d6681883c6d4717)
(br 142
(k 5 7 0x89acd170a38bc1c22d5222d33958499173308146a8e2e4cc5ba8642f3)
(k 7 10 0x1e72b053a2ca379c5c33e164f5e6ef27628c79a2e8b9988b23277a8e37031e61764b546439e7231762dd1951cee061470310b819de870999770b77b3c5190346e124ad03146ef9996af31e6518a3598b3858ef65877a8e3717acac42eca34a92145d1642d6622c95a54b3798678b346c2dde4648c9deb112a254ea1bcbf0c21f5471940adc8b90b5a86f45887acca3122bf40a360729))))
(br 141
(k 7 12 0x26a8ba8c45b0c13e7511a8b9a84fa2e16f3013e7f46cd5165d83acd546ef1195190b1ad1a1469fb0e522ec4793e77a8d6303030e0e9540c51916225074a93f3546883b0c9f11726a7d51bbd62b509ea328b9492b33d77a2de609a9fe2ea309aa2d9e8bb0e0e2c4bb0a7459862a6b25acf48d0d65da8e06a51095188d2d4c39581fd16c31359ba3a83a8e2e23429d4629d0b5aabe0705)
(br 148
(br 86
(k 7 11 0x81b0cbb08d9aa2c28cb59aacc48d464992b6197630d660fa46a4d16f90b54166a4164e3cd032cc83a06c34685b1ec8b2edde22cbb2cc9385a5453a4e12667cacbb8c88b14645bccc3116b326630c8b35927034680fa5ba5a8cb314681b0c29d228b206bb7788b94b23606932ccbb05797e9346a2e1681)
(k 6 9 0x22683b0c95c742beae51867bcc59c2e9e3bcb340d868d07d32d623cc28caf44c0c61c1d1a1fc81adc8d45840cae85a3566b5))
(br 155
(k 7 11 0xc358877916c352c0428e76045d5ca340ab430c54a4eae24cad51a943d88f5a89d9ac935190b11693aba366b0311a0fe45cf517619961d432cfa8723a9d997175188b22eb31174991624c8b29d47031162268ba2c9aa47273f877ce52351b0d5af9059a2c45922294ad3fb0c61966b5938b52568b9670b578234ad7cc4d461844991622d4a14a8f5acf49695aa30c33588b858811468f49a360705)
(k 6 9 0x52e0aef266f920a4143fa2e2e11b01415de24e7f28d337cb0c45cef8092b82891a8d337cb2c45cef22e0b0b0b1146f91de85c155a4d44ae6ab52570542d1b03)))))
(br 130
(br 129
(br 133
(k 7 13 0x27cad27487af44689e9653a4c4594d55a1229d08f9296645a34b5ae9572530f2d57a4112624d5a2e492ca61e2cc8b5aabc4f91640917057a4d024ac248b46894a4a9143d3a1129ec3d7a8324a4c48c97f250a527d1e8b0a529cbf17e9d92aeea655cacce44f44eafe4a24e2f5112b12b53d3a8b24cbf92857a4c8b5de335d9b88b24abb8d8732ae246ba8b0a1bbeae87a9c5655e5fad6526d)
(k 7 10 0x2e477a751713b4ec645686d5e845857a2d7a529b6331b0839d92b4994e49d1935831a9e3606d2da5713257190b529cdb1ba3ac43789dadc6b45835a34b75a851c943bad44d451bfcd6c358846a24ad43caeaae87cad262b50f0b7459468796b3b15aa186d8cc6d4f2924e50d2b4f4a70bd9589d9ec961e2bc3fcda5798e363fc5392977ab43fcb629cdabd1de22c20eae489be4a5654e84a7632bb))
(br 141
(k 7 11 0x539b44de1667a2c36b2c2b5624259ea31164749f658635d83fb3c9aaed872b1466183f87f45b0c5692a22d4a4090714a56a7a6d9aa8d9e1ce17171092d53e5794e25629e6ecf4591d08b4f80df194f4e753539b59612529cdb530a192a121b53f53d0d7612eb10a54591916d2ecf10e36aec544e608f50cd4daa708f528a58e9fd86bd)
(br 135
(k 7 10 0x1390adce652ef0932d4a7a5a0224e56b31537797224cb392aec23602a18ff95846ae5f21ec4e91ab94a5decb08145c9493da9bbd0609d4a95321503174988b1bc4949ccf6a6812528ea7a9295995a7424d1a4eae5670b)
(k 7 10 0x45c2d496a7aa377c7c17a2e4659169d77b3e4ef32961475b32c30ca377d2d9e3bc275dea304ea8ddf278fc4c8e88ccd4ef13d49c5d5e23eef5d8831cc6723c2fd1a2353d15e3f916ad4f845cdc8f5ecd422e629ec5e4f0b))))
(br 142
(k 7 13 0xbb30cff22f0b19e25485cd5e609d99bcd1b1170b8b813f1b6797685cd4b321630ca38dc5ceb09085bfd668b8b32edf30f0cb2ec4cd2af34e90b30cf39b899b0ccb07f20f354fe465a666bb7f9292166592329f335dbfe1e48d09054a2d9ec313f6190b18576ff053cd67a09f26ecf45cd616f38daf4275f217b0b7f85eaec618c35dc1cf309ea6e8b79c2e36a5)
(br 94
(br 146
(br 129
(k 7 9 0x30c529ac5b88796b2959a7427d66b113a1aca9a6e834f95e1b4b54a439916ff275670b0529028d96e8b8c877b0c9a96b2051b8c96e8b9ea9c4f51b116ff5292b4a87fa368b20d421bc8714237a2c0df3d8ca9c2946f8ca0d3abb)
(k 6 9 0x1ccbb2164f94e619530ff2b5dbfc13b0b26685966cb09d8589d94aedde29c53a16b32564ae4659aa6bb7fc3c43c40abe1629d8627446e6aef21eff65832a547fa848596e1073377a757709))
(br 154
(br 132
(k 7 12 0x8b24e3be66cb242bb04bc65de49c93b2d1f0b18642ce609f1fe0249d9ef313f0b4595e0d645c044f9575988cda55745c2e073708b6199622e1629283c8c22c6350a0f335dbfc3a95e27d9e12e3f9d54e2543aa3ccf03d464ea0db3d50a9d8625c4b9d40ea738599ea1658549574fcc679cf42bcff53c2c1433729de6cf45854a2c2b52e4a933539d44b9161d6423fa85771b)
(k 7 10 0x2af1945bcc243534cd7617653c8586ff01c5173330d770703ac64af4588b2d56630d620d23ea628926e948af8dcf41d5334a51646d5d26e8dc867b195383bd2e7d30c3685f99a2c3a92946e7aa712946ca7c1d5e29d317fc857622d0b1866512e2ed423bd4e57ca48b94f4c6168388b61a3e0303))
(k 7 12 0xff404f91334e89d5dc0c4e9666589d13b335dc3c8190f7c81f64213abb99c0c988bb3ec3c32dfe40cbb32c2ee66819e6ef4ec26ca750b18190740e3607f58b0c84a02cb4785d8bb59c3c5d88399c0c81976659df094e8cb162c32664e8ef4baedfe8510337a62176b13e861996b11971f404bb84a542dd3a16665a761240c65ca602b5)))
(k 7 10 0x5983aa768f2e607012022dc22e6635a3607291964ed1b24e9a9ac5bb0e06b11354690142d4a3bc8db0c21e8f212a377b2d622dc4f95e518519ae0216628c8b5fa76528d13d5386b4d60211e6b4ae16a511e1ae7a14a6b3b8a32568f61ac60725)))))
(br 124
(br 138
(br 127
(br 86
(k 6 10 0x45c0c8caec40d666591920699c95768d207111762c54b44cfe99bec3ee7244e6a29665c4c31bed5232c22e9713048cc7559fa96fb05894c637d8635dccdde4dc459971348cfb04fac64a53cee32a3)
(k 7 11 0x17651c0525177190c33ee9eb097e28c1f6a39dcb632751198197665a1c5d9462eca330e02405255f84fe4b0315745c4c5d96651cec9fbee329d186658952844a9428d5d9f62ec659767d91b01284a620643e268b32c494a79daecfb8caf47d996444fb2667da3576c5))
(br 148
(br 86
(br 145
(k 6 9 0x17e7f0bf2beae87acc2361ecb07132d253794ebb21e52d133fb0c49d634fdf65d88f43c7d996ef5887f2a4a5bbd86a3)
(k 7 11 0x92c0d2b3ec95bcc4cd763bd2b619f655d3319e122bf25526af79d3c2ce5681884a829389913978911fcb32322bc7f9587f7da4c2db2b44cfb49a2c898ef7da32a37997418b0392893126bb2ccc3958a5a4caba1eb321ec321e3be969da8e2644c914cc778a923499bbc71408a949a8df73914622e664ac87a67139a8a31df3343caecb))
(k 7 13 0x3ec459f6a10b30b3588ca5fadcef928bb28cb3266879467d0bb59840e0a89d5d2f133ab92fa7bcd16918ca7444d6e1f5de1de7dd3c2eddf2b50850a44979627d8caf42f5de08dab9e72ba485eadc4ce56ef92a545d8b72ecd22ecaeabc5d95f6d4692b1625bc944699f5716efb22653c8d958af29c9d99bcc58b2cfa40c5795599bcd13032e96934cec279bee3ac5))
(br 155
(br 81
(br 86
(k 7 9 0x45bbd23277030fa618aba9e76424c329cf61267f1272f0fe49a7d3945c4c4692747893579514948ea0a54446d7cc7393f823d1a93a4c46831cccca7f4f89d2228ba0a4ccc67f77bec1fcae33d193be66cb)
(k 7 12 0x3ee128ecf442626819f68d080996c23bc9f23c196ef3aa2e439f42a4ef3aa2e82a567a5f889a2d3b0cacb8ca943e8829de5b4a942294b712a2dd1620d3f0126a143092ea4627d4a5bcf4ca44d235f889a2c92cee329d))
(k 7 11 0x15a5eabc9584ec041ee7a9507b4acac1ae66ad3f92713a45d4a56ccc3292a5693947c4d16c324e4aca5ac73d126ad15a914855e1de27c63459268f17ab799bec8c98a77867b14a3a46ef3fb2c2dc914e84ebee024cd5a415176289dc649db14b79288d2dcad07d90b16221aca70632dd1ec324c9aa961aca79da2eaf03))
(br 78
(br 176
(br 81
(k 7 12 0x1f48292328a542ce3e7da8427cb74a84593f4719e4f94b271f652a46ef2de4a2543f9de8b1f63ee669f8099479849a2e26495f6bf032943133ecfe13e27d171313efb9383da97133ed2308b50ccddead0f314b13459235d9334fdf719)
(br 153
(k 7 10 0x2dc8cb3c56a325ba2c2f4b1478935bbec4f4b17d84acacad465260c55396f3d13ead10f1945bcc77832a32ef3586512a43a8519958a92dc1fe2677ab489c6516c314f22f1f1194192acf3bcce12abd5b91711941bbe5ebb)
(k 7 11 0x93a4c93b0c1f72b9f9410ba5888b4acf64ef31194594b938928b34bcde5faee4606f2fd772381816d66499874b1411fe4e24e5e8b89891a065988b79d3d2523a194fec395d5c898f32cc89a2cc3a58a74944a85bd7d1d50b0e561e65bd2c79cfdf627efb0d2528a562a3b2b25680a325fc8d7721)))
(br 125
(k 6 7 0x44c49ccc2867a56a8c4ee0623cb724e660a35f4ed1751c944f5469f9190fe3bc9f51cf64e14e4a9df3d46666f3)
(k 7 11 0x1250bf45a1e099a2c7f9e9942ea72ad61897cf51927622e5e5d119928ad45a7c3290556ce547132663167a4ec9ecce024cc2fca79a96651cee3218b1711a62966465473b92c0c146619664f89f0ca7f45c4c62a66ef9e93328c8b9fc3bc7f6189f5185b9133fcf416e6b99d3d16652fe020ef9ea2697a2c598c548491458a751cec35cce32f3)))
(k 7 11 0x65c8c29d162dc4c33c4951a56a4cc319e2341a54e3eab5265b95c0c2b64e12a56b0e564e4cb898cb919fc4765616d5a2f4ad16d167d8bd2b58621c8bb1477a32bd65ccc22e7d5294b40c8bb2c93a66fb4686790e4fc4d2328e91a4e99bed5aa3)))))
(br 98
(br 117
(br 142
(k 7 12 0x48c95a870345c80933959c44c96e4ac8b1dca949845cfb49aa445cfb25526af132b72a94b2fd131525b22721aeca4548a15b95e4845b8a94994a40ce54e25f219584cd6e5794f5d8c88f13989a0a9356845d757f370ee8c95a20a771324a8774ae0a935d845c644c9e64960b2b12b829dd6e12a7b1cc4fe0a4fcd7192b54e20c19f5781a2d7e9d)
(br 130
(k 7 12 0x24e522fe6ea11199ba941735d5094a0939ba844655107b20c9347ce66ea536cf47d847ce62e496da26f030939bc9c7d9320cb3745c4c5797649c5eba8d052a2c934088ba4b3947ab4498c220cb716e9393849adcbf10629516a78187da569317e87a0d760bb29eb25cc64e69d)
(br 146
(k 7 10 0xa1294bf2268189921c5791353c64bfae9f444cfa44d234a8952054e16e49cdd421729b9d4872ba1968740c5d4b3d0b9508875289cc4d5e8d22e45cee19f13958bb0995b9ae3244c4c99f035fa7421d4a21d2644c9cc5d1e33d3aad)
(k 7 12 0x4e54f0f14e40ed2aea7313123ae8a9284a79cc5c0fa932848ba967213ab7172a71724e90ea5a1c841425495a8b20679a9e6e1bd1722ca74e8af2dc931e6a73e92121c43a2e79a7481a2e40de737528af2dc13b3335a3c378fa930da35902a75cc648c879abcbf898f311644d0ea5a082eccb0113a3e94a1ad731915e22d9713998cf40c8fa56103439e91f56c3c4395d5894390c64819e69cc4d4f35))))
(br 129
(br 93
(k 7 10 0x14b212fc4e8266ae9d5f8a52329d90c945c9fe4e845d5d7e50c2fe86fb1fe5ccac7da2f0790c7416c538df5743d219485f0d66f43c1beae90afd3a242995ccf43ed259492b4641bcbfaba43254e8af43d7305)
(br 69
(k 7 12 0x67afc99a53130fa4ec845291a4083ec851311a3eafeba23267c84bf4e8bf56c941575494e5bca4b609f3589f2fd261194fced4f570f388cce6e14b1906b8cccc9ca0f0f4e85796e7d04f9966e277194ea96433d032a33375291a16d379e89ba955a2fc6924243e7a92829e9f578ca953b050e22d90f48490d765217f194144f56182a325b2273320f0f4853b1d)
(br 73
(k 7 13 0x11909d9ea0b2526b1309927a7d90a2e485331ec8996e3a19e1f67a33d5a33cabca57e5b2267b92d2c9ea3a4f51d1218ed3cfa4f44ea431d4c9134144a64287cf439a660b94a6af692d9293fe431d538ff23a13e57ae5379e9d49905bb4c144e85b5cb3c52ed20e6bfabca64b2b0bf948a9c944ec1492a0f293685799f250cf4ec76665749d13b0525220f6da9cf419f435c85fd0d4b94c7642fb)
(k 5 8 0xa709b93b199d89093aa71dc12167a9cb79e995f683))))
(k 7 11 0x25441d3a29d5a8713b052da90923949230a791db441a953a22ea7a4c43ccc83c8d733d2671d07d9a85495a539a4552429c9f67a24e3a1328323c5291a4753d4ca5c8e92b44c3b94195d8c2ec867a935c8a7475fecb)))
(br 130
(br 117
(br 128
(k 7 11 0x8d0ca9d13e9cc4c899390bd3b97e2dccb5d9384fd43aec9e329929c6797e328a327ca54788d5c8b32fc598b35f91ca9a8673296ad919a1a7d3b2523a1273f8ca6e23626254bd16f3716e5194a4fa3cb90bf458730cb613b9430cb614fa764efb)
(br 140
(k 6 9 0x2741666f93ae5764dc9b89f4ecfd4f3d1764fd2654422d1e2e57f5723a488b35cc9c5f94e5ccfd3b2913d93a7ea889fc0c8bc9d5a157a1c0ca188b9ec9c9289f5c87308f035388b29cfb41cfd3acf)
(br 92
(k 6 9 0x2364a27cb753cf44b5262bcbb468932dd3b2925a49c44e1253cd55a11349c734fd7c9ea0d3a4d5173ec4fc951acf)
(k 7 10 0xa8a4f1716e93a86fb094d2e270905b9271394884ca47319e2dd4e8f0b784a767aa1176047ce6a31723afb6792b2123ed096793953cdc848fb4259e53a3c93a767aad1374fd6e17e9d5d84fd7aa72753513ab7948bd1428d2b48ea7440d3a40d5b3512a4f88f5084794d5a11c5f9cc5f95a9f4ec9d9f25))))
(br 129
(br 103
(k 7 9 0x44d1d11e2353aa111724f0930e267dab44d52747895977274e838d0d3594c9494a4a908ad2766a2ed2b93892c24fb46ae42451e4a4b9468a8a52910b64a522b956959038caeae51c7411665aeaa29114790ae53b19)
(br 93
(k 6 8 0x464508a74955a2422fdf7434952b2905ba567a4fc46afe4a14f3f2fe329d12b4f451c964e4951a2344e90a4691e32b9)
(k 7 11 0x16ea12b45bae430e6a5bc943ed4648c6417ea39287d9cd425c884c949291d958bf28df6a10eeb94e88ec945fbec55e3b2b4a88d26b2524a61caca18af9cbed5a93212146fb5689a9ac95aae9328c9a8913ed2b498955bca64a51c6b4acfb8cac43692b5689594356ca4e213f92cf49fa1f2b5b8bd2b43689d5188b4eeaf3d15e9fca632a7)))
(br 135
(k 7 12 0x2ec5e853ce4b330ccb256bb2269356ca429d098994b4ad865d9962cc84c4c4ac84ab2ef4e91ec332d5a23c84a75433d0c332d1e13d61c4d3b0115a809099e8a713a53cad661579ed2c9495741e7b2b61820f1f4a450e5b3d2ecad763bca514349ab48ba3596b9)
(k 7 12 0x51c7c33c4e95a5ccf64ef304ea8d2f9e8ef32e5226acf24b1f17a3bc5d32d5b290b63f95e1428d2b447cba9c93e9d51cf6960459755b2919e5888fa8c8b4ec94368fe2b415aef1dc9f3da7546275173d93c4c4f4a5ab5464f55e1164994629ccf24ce7251464996267d2c3bcb7928a39eaee5e1de578ef51ca62602bd26a394ab44ec9428e522c66e15a509fc568932dd42a34ecf64efb))))
(br 94
(br 146
(k 7 13 0x1de2c432a764ec30b7458ef57bec77b2c2352a509433bcca4e877ccdfebb035c0461ac423d86cf2ee4e202599accf0651ad3a7faed1a29c4e9ac27cd64cd3a5399e8b13a27d6253acc3593a5888f5399ec30872c43892252c853a7faee322ed6f0313d4056e424329234aade5251c27cd72711335add3aeb)
(br 142
(k 6 10 0x142730a175cdc87a3c9d21e818ad5dbfc176ff568759ae0285206808bb7f9194ea9416e0632c819cc2ee9eb794839bae6e2ec7f2020f630cde91a867b271e65265a50add3a40c1cc6346aedfe95)
(k 7 11 0x10f0eb8f9dc176c387cac2edfe94a1f070cb3bc4e976c3879078189d2ec7f49cef176b784cf445e6e2470f40e52212bb7fab413b335d8bb61996106cf2ec798e241ac45da96071914fa18b32ecf38c9298391f758bb32cef0ca529434ab0e1f01)))
(br 86
(br 146
(br 117
(k 6 8 0xfe10f0310f338ca9c8b86345c469d572bb10e8b91723899c65274fa748883a93b1311e27d724ec0e6a2ec18eca2e53f038c8bb1029b87b4ea8c4e51e5c93a9327e4ecf)
(br 129
(k 7 11 0x30c45cb69311e49a8c3ec5c98e32a70379553a146c324c8723572bb2868c8c32a6af93e7fa8d6213e8b0b645b0c4fa8d3a2e437a7451bfd77330aba4e321fe9311352d261c563350a3498ff5da36722c4a72ec28d6228d4e2aebf5dc6647290f65c94b3ecce53ca5cd4b64ad4b11e4e9231911f2761850d7e931079aa32a1a1d761ac8f0875d9192d89adbcf69d0a5cd5439cca546cf)
(k 7 12 0x58a3e9499e33c11b297dcfe7211a3ac7c65a472909e4f91a77b3e96a30a37d93952c4e9de8b6184399e8519eef65ccc7d8fb3a99f2712f50d277d8a1ca64622c538ca254a322c51bbdfe3bd3a7512a3bcff518655898c20546cf26a4688d7fa1e66bb)))
(k 7 10 0x3ac30ccb87937759134645ccf606a70fb4698628c49afd3d81a1226663266757faec81849cddd63cd33093659870f095a88e212675214b7035cb3c14b87b2c95a86a5a1f65498fb1f65d0c383a3f0f12d498bb46c252b2921e1ad0a0eb49aa487c9c618c3a4cb52a2845130d3b10399bcc499035197675851a8586cf9a9132fc33d339aa8c40cbb5187b22e270f22e7993e67bae329d))
(k 7 10 0xcb1fe5caec45b0c4955d4ce324645f94f019bbac2fe3229c2f97ebb186a95c88caedff0326e30ccb202a3186bb5c88324c53972bb2322eb0cbf075a7e32a34ec5ca8a3e8085bae6424066e2032d17e51a1e2fdd7194ea6417f015c8eb2e427cd65197e75c053af3))))))
(br 129
(br 142
(k 6 8 0x4ca545a9524cafc8c9520ef214c91516a45933575fa748985ac1d2a41e421274b2d44c89d4596b575fca41ed2a41e2627c7741e42b9)
(k 7 11 0x2fcb10aea4d627d1294a84dd4baeca57e2ba9358a34037a36babf94a744ea231517e24d6224ca5126b13e8b11171311657848d763208b2be535d34afd1a08b34afc8982a5063baed7ea54ecd4479132fc47972a797ea52c66a2e4b11171326ebf8885bccc5796efb19e5bad4484955b976992da24d22b12da264fb2d48b48afe532d))
(k 7 13 0x27cef2a44151d9b88cc153a8b0fe5788ea2282d3d074649aa3a3be0b6145bcc778b1549173bc52a0a9f2a53a7fb2c4a9524cdde2a5febb15245a2e25b2904392ab910e9d5291b35415764a4968b19aaa42964282962ef65c3c7d932538fb2657e1ce0e1424cca4529329d4589d04651e7d58d745fa3224ca72fe7e4a4a790c7552eb)))))))
(br 120
(br 98
(br 93
(br 91
(k 7 11 0x4442d6870529443cf2ed0a5839078da2c20b0f7587698c82b0e3612b1191c349d887a9529998485571113d3d54f298dbbc9d88911295888eb22cc329c2c8b5495369513383c86522370d14a75c9487a433182c0c61a06998792249785d3b642a10ba4cdfa869434cdda953184695a4ec94878a7496073d1424cd3a4abf487a0eed949430958f93d8793d7fccd5643ceb40e0af9)
(br 101
(k 6 9 0x414ff43c47e0a46dfe8798c1be5e2d63e4161f0d1fe10f31a9cf243d16f9125455055093a4bbbc4161e15a549bc3e61e8ba08ad1f241642a12764a1f2ff769214bc7cc7c4a9f30f21e8abbe6693)
(br 86
(br 124
(k 7 10 0x25f493bd2508955926246c343db48f882d0c415de931dec39591f4451912f2ec566629cc391d64468932f97e26ca922429d1a792d88d21a49cbcbf3889321e99a2ca720e91853cf61ec343cc48288b448bf2070521d0243443c5461c1443c94f2a5)
(br 119
(k 6 10 0x819338aa36525654a7909ca849ca044092259286455867905294e8643d1749896a7f1143d1561a26562521ee4b3f2960705)
(k 7 11 0x9cc14da44a4c44a0e52ccc888898290552b0c12661c1e2a2952f41e4a20e75912877e86311275a4e0a810888a5a0a24912f8871e4e224a53cac61c6d162631b092c15d69321e8db0c525194892f528794bc29d4a87acc8d030d2662e9153f5071ea41d0e7561886a5a4cca79e82ecae2a8393d91a1e2210e435270776aa44690288907444a55f8c3252a72568dc34879438bcc4989d652c960b03)))
(br 126
(br 61
(k 6 9 0x1f2eb0c645a1a444a577c6c7c91f4a8f9222ef25e82a96862227517e7792b2912a77973054990d3e48889d82bbd872b12b61a227c853e77215287fcac52c6e0b03)
(br 51
(br 82
(k 6 12 0x276a9236772368b13383a3ef903a956439c5f254843aa5724acac9d844cae0aef090a4ab9186a92e861906819c85311150666831495053377a4d13171174ee425fa0b03)
(k 7 12 0x11f2e4a922c3b5521cd2b2b15f170769ce56254ff99be422cba4a9178886f22c2e4ef2ec5df241d2b1d717769170ed2927c97539509123b5732b40e0a9310741421d72f94e8176227687522e5d7cc84419170550883a2c22ef9909748a9f283a1d52c3))
(br 82
(k 6 10 0x242504b930e1a444bf819dc9090e810934cd4144a549d92d8b92b4cd2d888526572d7693b4cc87cac3f90f1ba0aa44191f485253a9330ef2b5586f1fc9797e8324e2e4ad434cd0ef9)
(k 7 11 0x20ec30eb8ba0683a4c46dde8ba06255211872f95822edb211271712b0383a04498ef25f2b40d2e26649cae2b1115290a2eed08fa2276d0e562750f3fe660df2b0ff2e65681c944e90745ccc83bb42bd024cddf1749986f9))))
(br 131
(br 56
(k 7 13 0x2949493388c542d4a9408a952cd4929254562e818af7c91721c3e4c23e9165796a959aa3424e2a0bf81ca499be64a16a99aac9308190b0e6a9d22246a422fe0622ea50938bca52a186a515661c45532d246819250af75c5d262472f61c3424cb52ae521fcbf8b852ae61a1b50f12b332968787999a84499869195549666a57c91124697c343fcbf95a2f2d26621d8649cd552ed)
(k 6 9 0x1252d4b1ab25cbb45a92b45c843c8ed30cbe928894a8ed09729586775cc3492852942bf1fd237682e53b2161be4284b51f294a767a53e4303))
(k 6 8 0x2556b632c67cbfc969264b586ef0efa189fc35871b0a52be1a2bdf32310d90846a9c90a84b59e87fcacb1cfe0b03))))))
(br 117
(br 84
(br 118
(k 6 9 0x214898acb3c388634aa26ab42c34ad07194842a1c719a89aa4e1b071172571b94849cbc45a369fa1cbf8c93f4642ec5c39c6e42fd)
(br 82
(k 5 7 0x1170d05324e6a86c1caea2e0ba8b45e2a26b1786bcc11f29c5e1a9090740449c3682fd)
(br 88
(k 6 7 0x22f0d27a2d4a786a141767a2830d15649cf50b0707d2e8428bb4186bccae89323ca79e84d51eb50ea679e68da9e1acb)
(k 7 11 0x2fe1a8528623c45afe6645d270705399ea5c350e33d7ef310f33cbacb13d26a499c60e1c4a597e5d455e609ea2cba936585d1969311b22d0e478932ac9b1d497a43012e92165a05fb290678cf29e568ca271522e4ad134594f0d79887cf479c3486b3d9629c32e33331028faaca08cb4bd164ac9fc7d4e9308124d1226c8ca4cba86c5dfaf9))))
(br 124
(br 87
(k 7 9 0x11722e8c89389cbc28f1310589cbd1676adc24d5a2b4a52de462de062154b2dc5091740ab627251374ac95cbd2614f1927f2545e06fd1159292f8c8a724a51d4f2b86893272a714b4e68f2505b1c539a3a2e264549ca7e2b6972527e9cc362ef3)
(k 7 12 0x89c350550d2f04f4a68d3c97224d5acb0cf558cf818539e63efd0ee5397e11749ae440a9c5fa945fa2e29d178faadfa254868718faac8ca564aa264ae0a40c8f067d6502859ea9c2964abf798899e6810fa935688b1e65c879a2e2a4cdfb19434378fe4151e3cc94c0d135fc956e9d))
(br 129
(k 7 13 0xbf11b07095538a4a055e5fbcc5a840d2d5e5f846abcb58384aabcbf7984092aaf22e5a91953b3dfa15e2053b251399e848903217e89d92a2c7ea7aa717e4e52529e7a7ead56f290f38691945dfa17f0715e4957ef39aa945a95a2d5178391922f2d16b0d79ac445e7244cb529d6e29de629d177e83d95aaf0f6a72941029b2b52b57a4c3ba565fb3c94ade4b05)
(br 134
(br 69
(k 7 11 0x839961573f79a1cbf40cd41173cd65e6504f389a945ba4a658bf1c56327e93838ab33c679ce3628f1b89bb40f6930f647c4c5254789c955a44d6e1cca9a6ea3c4e362b456ce4569e59615b5327e879534ad5e938389fa8f2b19e33e7e2bccfa3c6de705)
(br 64
(br 118
(k 5 8 0x4895ead14e5a82acc6854b86344d5f1b0af49c1c4e5625696acb)
(k 7 11 0x294972747e9e6af14a4155a5253a4d4489493491320c933ccf30557c943cd56494fd0c71b12707272a0a6af357c5c7ea724e5e622f1b3cc8bce56215a790795690ab1a0839c6c4eb2c4ebce6a15a95c951b256f322e95a7e8d92e256f357ce60aa723623e72a0847c6d0712e4eb2c23c8fa1d56f39a9070ada4c6d250246922b6b33f8da56f312e3cc87c4d4e57ce60ab5))
(k 7 9 0x5cc9441d27174ec148b8b9928b74892ea5065d4e0ab50f22aca52e636236895a8b748bb42d57245d4a1270716e79ad4a70f22bd075cc960a32cf32b2b520e79c5d622bc3cb2c3992707246156792244b95eb9318b139c6dda95)))
(br 139
(k 7 9 0x1629b236798f37ea9c41c2ebcd569d11e79a26b512547882a4d5a7986b11a93838931053b527530674192f49b3dfaaf057cad268d9e610649c145abb45aca5fa08957a4e0e9511e226a53b48988916527055689991eab1398995323526af83855a046790749c1433ca7558ad2bd26ed08ca3d062b45349a95fa2048d0fdaca95e68b)
(k 7 12 0x9141cfd0cb41e7a41dfa157079aa0455883aac53a4dfa6596f0511b7e99620a87a26915bbb4225fa5ba944a54e92a024a525838538a73aca5fa1732582889adccb05798e36fd7684f54e4f56a9ab2c5c8cb94c94ed1295a9299292976c1cfd0b12bcb5318e615f2519eb519e57a9de624aaf49c165695))))))
(br 129
(br 69
(br 130
(k 7 11 0xa533c7ca6248947528a53e64aad095b3d1e44c4855e33d6b2b3dc44294cf478a392629f1153cacf6fd09f1ec88894db502ad9f8fd51d4a4342d68f2b67c6c67a1a19e711f238c950d57835ab29f15995b3d6af312536a621e54a25aa3a9531448a5c95f2b7)
(br 124
(k 6 9 0x90c1cf309544e0e4ac549d429e56cf889e73d15a9ea4212a89ccc5bc853b2512a1e667a7495a6eaf2a67a0baa92945299c579ecb7908c32dc9333d7efd)
(br 136
(k 6 9 0x3f50d1122dd2a5fcfc17e54627331e73db58acccc89d1e570722690a2e79a9486a0e2d6560a996cae42142af11234ad44aaa67a23695aa57ecf)
(k 7 12 0x4e50d3cc799018bbf4679170bf40b3e3619e9d1c49e94b218382a54a9579cd451d5a3cc5795b07498892d56e13b0704ec1e261b44ec1d7e2759f2505aadccf8d8cf929e644d2583cf42a44e9ae7a20ecf90bf50216b1b13d8da4ab726267bcc2672d898b59ec1d1b29))))
(br 77
(k 7 14 0x3e511234b126b012468383ec85f20fb29414a514b4847f24ca5378faf94ec945493a2bca92b48d122b1949253f60317092be42b66e3e64b0516e4b8fe814e83fbcc1fde7371fb0154b0c358b70d68d9489ba4b3d256221fe0a13d494acc364683a3c9e84392add62b520a578fd4e8af3f4f212b111e6f94281e6521e5f33d2c43c9f21626d206530556891ac42565282a756ea7)
(br 97
(k 7 11 0x92a4f05222a3c4c8992112992c4cf624617f257ca74d74b093548839e63d91b2920e79a6a33c2feaf29929297ebe4679f23e4cf94c153a0968f20a7b17289c1c888538e32194853ca60afd4bcac274fe284b120a9d47833cf7050cf3da04a95384f4fd5396358ca42532b9fc14c59114a50595b3d2f1b)
(k 7 10 0x17e9d2bc7ca0a445055a85a87c9fc95b3e4b055783fa743cabd4e7b26a88853c46268289d29c44df257c943e525569fa79848abe0f17a59294d4568a53e53a7d0bf9aa52445351f2678f6254df2957c947e9e68893d3f5f2678679ed2e23cf31027b57a9e5693))))
(br 101
(br 75
(br 141
(k 7 10 0x5a97261867c845a987071870d40cd44f4f53f6423d490bf475548fd77ca42a4a721ab56790f29c7a91faca26b521e8fccd560cf2eaa467c3587110e62ac67a0642272b51e4b98693e61c142accf27e56204ab27e424645695679244255564fae61aed)
(br 135
(k 7 10 0x4f4fd4aa422addf2909d6789d908ab2352b3513d15622e7a5d9088d2ad2b11054cf4549449e9d5860f2899d5261e44f686a8aa4b96789507db1c84869271355be43bc53be6862ae262748b0f2a74998705)
(k 7 10 0xc386cd477ca44352a1170d90a2711282224ef4355a3bc9f5c9860cf77d0c86c4cc35ac1423f05958ab908b52b44fae61aed07ec84ef9492111a27d565c830d3a5d54c1e6a20f2b485da12b2b27a76a5a33d17218889ec1c77c5447e221c48783a275115a4ad079e9077e8451748d8a9e42a60e2bf3d89a2df333)))
(br 84
(br 88
(k 6 9 0x88cb430e5a86c9c484f50c3b1a664ad3333c467a86c3c91a0e8a887a22ab99883a1a770ff339233fa6c8aa1a8f5a8256ff338cf3fa6d864351507386b3d4f1b)
(k 7 13 0x33c43d1630c8b48ccf23699c1e425d1079a91341d0f9e883c85fa44c9ec3c9ec1c4f60efd3aca426645b3e420c333d36479270f4cc5596a26d871b22a267210c38da673d67a2cba1072256aab13d87a361169399b3d2b1127a454f2113444ea67cf433e0efd4589994e9327a8981fd3649cf4f2c307f95a96999264cd3b1fb4b67a2e1ef9))
(br 90
(k 7 11 0x4d9570f1da918b70ff39aae0e67c6c938a71629b0b9224e6ab87847ac48a91283a1c7f86787aaccf8dcac4e91348c0e69d40963392e61e1022892f456b254c3bd659e7316233eb229c9b2c467d64d2235727f8dc3413aab9384ea3cab87844ac4b7135444e6ab8dbbc434d2186692362a4841334ea06432983889a0ac344843503354148d88187a9c9aa2230cf346e0a76a859e8b)
(k 6 10 0x10f48448e1eef21e43d8645887b3d4f3514e30c87916a79aa344acef8a84fae59e23eab2dca714ecf44cc38d8ef12661c1c8933c49ae61f05))))
(br 121
(br 87
(br 124
(k 7 11 0x7b256a712624f134593f27a56c9e4a256899f6ae5b24e52e2e4fd1786822c3c9ee97258392524a9ec451714b9294f152ae256970d0a74f61a8ac16560e34b08ba4eabcad265b24a538c64953e7b056c9495c35154f6968b899fc494b1a2e1a58e328b93b45d0527b199388b1f55749e56fd)
(br 134
(k 6 13 0x256810b12c849923052c44d97f49348a53c87b33d075cc9449936295fa11b4b3fc5c4acf62c5365492aa71622ad2a2b25f9ed02b511b44e221c4892c638c1c56636cf82895a265b23697d8d4a8b)
(k 7 11 0x115252a5c9452a0e174499c62a1c59f051154693f55e7a96c442931152bf4254254892e4b73d8883fc1cacb3ca48e244c560a4050713b83915958cf8dc166a9f20295895c465a4041c517079a88894b2b7eaa42fe028389b294a5c1e4a17e2a56256d2b119694b058c448d4d9169111a26d62b58a88144488a95fb17)))
(br 69
(br 84
(k 7 9 0x10d23295843c366b1507f4ce6b0713f2562a2553383c44888a7465138a8959fe1a4bc86d2dfaf925a8683e4ff15434ba4b49fc36221fd47223337ea940baa53e62a4b622444f97e84acac444a5acc6e1acf)
(k 7 11 0x67bf453cd483a3294a3441c53c54cf226561a48986c1482913436b24d4436b2918c912a50fd95a0e4bd2b86a2e4550527b190da3fc4e4e2b32b45d0719e97853d667b1999be48092b82895cf6222261a205052572905660a9f95838cd61a69226898a882a23394a48888d9aa7b338390141c19c8da4e7d10234d660b2b1598dc359eb5))
(k 7 11 0x26a829055aa7c61a0a5b91941556f90fd55aa48b8c37c89f5a88ba4cc354814b594ec5c2b32b8abe4455112d8c395aa6667f10520a9f95a2e20a3fa9c9ab0e1a2ac5f99e8ba541599e9a4b98895911f8a99e3fcd60a9f09f288a0a6b6d5f9052565fa048a99eb1ac869224b13fc356a4ad35067b0e568bcb433d0219ebf8891730d4afd0735a92f2fccf222529627f61c35531b)))
(br 97
(br 84
(br 86
(k 6 9 0x16c9b1fa769437ca564a53d4d9fc1fd360b64da044d8bb1127eed43c6c43c879d65e22a44a06364cd134f45fa267583899c1c8a9762212b4a67e21d2999c1dda3f499c1df28b)
(br 126
(k 7 11 0x43d171064e90e1079f9f477242714baac33ca597867db55b83a2c2ea2a7689ea1c45c85f21fc41e42970ed83a2ce222c88877ccc937c8f941dda730978890776ad4505177c9da10f4da1e225d33cac1c5fe1c5022fc4ba2a67a1c4b88b26d9e5d889651c54a465210f225cba43caddb1b)
(k 7 10 0x12b9ec3c678bf4be6689a2c7f8bf2accf868a75890d22aab10d4f6468aa1c86b3e223fc55c3414f3d5661acf76c6c4d8ed8d8adccc7c9db1345887a5c243354bc6c39896a6b334baac236cf2766a43d1b869119693346c88a5b1376a2ce307)))
(br 75
(k 6 9 0x3f499a270727e8787167c6c3f61e13f67c46468985667e87aac3d8449735b47c148c8a5ac912589515cb3e370d2464f4ed21c21ab942ac65689849c3c2ad7333838ab0794154e21d055ccadfaf9)
(br 90
(k 7 11 0x2dc6c3fa368f0899632947aac4e8ab878731627f8dc340e68f5093a55bbc8b99e89a0a12183cd483bb4678f650c14b22847e87d4f4fd83867a0efd23cad8ba06521fa4a60e9d26c7e8fd83a84d241c83afc8887f56c38b3e370520a7690d88c4d128b)
(k 7 11 0x494fd41c5b9fa56c9c29cb923e565696e2ae0f0f0fd2b5f214afd2b64e16e5b2ae1eef16e2de4e252ad2dd2b26c33cceab878cf0ad3fc5e36811070cf266bf83aae6a2ac3dbf4839dead1deb72365216e811a489528ad22a52bf50744c2fcd2528fe2aca567c6e0a24f253f487c1c828ad2fe4a41e1f1315a23dfa5b91383ccdf28b))))
(br 85
(br 137
(k 7 11 0x95ad4a908f76a0e20ea95a87cab4674ec3c8d85fc1cf999852add250a952c6c909f30787a2c4cdf209382bbd0d21e99be67243495bb52d22c3e67a96cce222427ccce0e1534720b0f2224465a76c844fa1e8fc34296829482d6b70d88bbe36970a596df20b5a3c34858d9210b544bbcf95b8b496d21242f9888b545c768ed87be427b4b49c860eaf)
(br 153
(k 7 11 0x9a8fda0a233d566569520e12aed295fb210484872904383cd50252a747e85cc445ccd67a45d6209544972fd05f409625cc1e42b509d9aa5a768b145caca7b35478b125a9ec4467ab683bb50a2533f45c9e97f5b03e94b115fcac8fa7a3b4a5908a55f94dfaa9)
(br 57
(k 7 10 0x1411deb53b547088ab254c556b1f1112c62a4ba9c47e424d44d53d5ac440f35942bb61a445decf0b550467bb61a88876c356e08bb6c844ec944a4a9b6ad4414b52a4e2ed8387516b1123e67c144f92b54854c7ccf90bb5fb5323e539292b305444ed908879fb0720e889fab519e1c60eed5492913d5ac45df43)
(k 7 10 0x27a7ea9c58ad52eef21e7ea2e41d11222fd5a89f99efd41ddaa9107769210ed67bf51619e8b5a87e90acf578a708fc85fa2e60ab51312e4e21fb3190bb52e047ac5de1da88a0ab92252ab51213f62e484f54f44abf56a26c8f76aa68663))))
(k 0 0 0x0))))))))
(br 90
(br 93
(br 129
(br 126
(k 7 10 0x94c5c2549e9f656267215b8bf43c90a673516e4ce92a3ca60e8b28e959013a6662944053d37a65667589917f354a60e41d0d1579d8a31ee8628e672567a744d6624d60e17e7fcc45fc1e5241c29656ffa39354ec9285e52b31496534351c51d464ccf59f1b)
(br 142
(k 7 10 0x1724acf47789b9284dcf63626c4d98c7ba1a644a49921281a194328677d1e0a5f8449525ca344fe8677a667aad0ee26b5751c67d0cef8d8a3c6c67cce12a326292895808a12545392a77a02891129b9e8eb4c426c7b4acfe86b7)
(br 134
(k 6 9 0x48c8dbbc2e6222af1b519d3350a54d64a1414d53f52932e991c044fd6e4147107167a8c38a56e99a9df47)
(br 130
(k 6 10 0x46e574715a989434c5d250c57cf64ccac599d69b132bf166ad92ca44c5d24fc45a7e3dcae2227509081569434c8f65bcfe4a26a5bcfc51b3e373d)
(k 7 10 0x84a8c990b122d0988852ba433d3aa39accc212a33a66a1d24ca76830101f50951a066a11ab914234903098885bcfc43c1ccf588552e488c25333d03d9464ee0e56a36be12a509ec848bf1dd3aa3162e99a8e927e28d9f3d132bf222ada187109b919d683a756f29)))))
(br 119
(br 141
(k 7 12 0x505354bc4cba433e1a7aac4162952645ca34849fa89229eb3d1564c8ab2667a3a62a44499679cc25c999e89933c9e98d2a748f558d0c4c93d27b0927afd97867bf64220484a6a8d1fe45a652a1faa5748f558ccc4f6228e83b8ce759a8750b99ea649eaad2e10244aac8d21a8ea6662282992ac7e9eb3352957063b1aaea59d424b4b338ff1712eab8a93d1fa86a259ea3)
(br 149
(k 7 11 0x12e9912ee918644461c15d205f8ab0d5a12efd1164bc15332f22247451d130508988cf430e0aad1154f60ae99f874ccd1653058bd41ea999f99f3d4562213f4a97244cf49f9868aab48aba60a266974c4a50a928454a6d87157e99c87a228291108b9892f054c9628a99ecb)
(k 7 11 0x1014150916698c3c58e3e8788b59ceca0a6a19efd8b925879258483f5128d08b2a4897e844a754674a949296e659d2b18a8ad15a7e96e6590197a2c61844c54cf51a741465b9333d448994b8a367c263b33)))
(br 89
(br 145
(k 7 10 0x1da8732c2a483a1335338712a50ea30ed19d21838cf21c9b2a54613f43c35d2a524a4863a27a809017691186888ab64a874d89e93d7691141e1a8754a6483a7e52c4955a2873d88cfca1a0f0943892c3c2664a1ee233f28683c252a29c9aa9687c25468d)
(br 149
(k 7 12 0x11110eed38c1c21e6a54b2c10e71838a90bf21ce28915143ae5fa1450521a8aa1dd2a50ff43c4a84eae60b07444f625488a528711705568cf21c7fa1f0565a3424a4461a87086bb511438ff43d169510e37c151a1c45f9fe951fe3fe7aa8c953622329222ed47465c355220b314e49ca62ed0e92f88899c87a2d2a3fe4b2923e7fa1f3d0b94390f3fd2a7488b14a98a1c7b5fd45fa99)
(k 7 11 0x4d59f0706740888a550e4c90513b3b0df4b46c7c4c90d4d51a20499236870f0875fa2e10ea310d8e93d9489ac1ccb2b66292a343792543a661e26a870de43cec5198c19d0e19c8751a94888871be2e4e53b2b34186a663eeb)))
(br 84
(br 134
(k 7 11 0x22e0c6a38fbac658cb4c845cbccba98878b6d067f0761cac265311dacf26a234b144a626798ea62644cac438a1d8617e679cc67a1c879dc3b8c656e2e7f51c6c46874c2446932749631b3f8a52c44fcfe994d85461e770ee31a2e52e127f518a50a5a895176c1c43d36a31daad0ed4aa650f23)
(br 126
(k 7 11 0x4d6671f41c33e67170c3a58a545c1872943c1c14a5fd249517d0f15b1cac22b6325e83b0e564553143d1722e908748e2c39ac1e668b0912e59e528871de0e28c8fa2a949c44492938a1e627494947c8ecc48fb3c9aa5307908cf2fc94bd62e12a43ca421e6a30e5276c1c9797f1511a891d25ca96571b)
(br 122
(k 6 8 0x9eac441d1a0fe8d4c9071468d56ca456822e43331323a54b2bae86926432e568d9ec441968d2dc48cfe994a8995f91b45d471d)
(k 7 11 0x10122f1b27ab71014ad6246b2c9a895469359ec1ca4a0e9589fc2484a3633d967d9ec4416321e6a7d5882ac873ecf622e90878892b41c9ec451aad22e2b49ec467e237174fc8dc849f91b90bfe6248c61ab4cb9589912390adc46a42cb80c74475114555a22e5b89b4ccbe022571109595ca438a9228d2a56c549491195cf4438bf28c871569538cd60eed))))
(br 134
(br 145
(k 7 12 0xcb3a4991124087b2b4cb43865a228d4a88ea22892e546588ad11143917564fe954c83fac4990e2a574d442c5962349b1625cc954621c9521e424fe2259ea338901544b174cd42243b94ae99d8908e2893a4ea28c3fa5532b7)
(br 97
(k 5 9 0x92a5e7ec3c8789b9fc1c4490e4bdd22b42fa25021624d5d33f146748e27e96f2f33cef1b)
(k 7 14 0x1c4cb3a48ba643f65e5f8fd12b3567c6c07f17ea299162b71db31132cf8d92b758979972b256eb1325c9d212aed9884151aad222992dd121faad3a47ea652e67c6cc7530774e84e63a9287754e6b0f2224d48d18d031f75844b3c18c26489296829a9feb64be6226a6567d4c8797e254896795356cff1721e56d622243fae54a5b9de36a3)))
(br 139
(br 81
(k 7 9 0x8aa0a454eb7eab41fc769c6930711d3b4e3312521c6a233cbf8d8a12b48d20e3b97e714ec943f8bf30e6a4cdfa22507a1c049a8c63f8897e8a19fa4f33d56112fd26c7f4c96d454839eb1b262809054551d8fa1e3fc251a95)
(k 7 11 0x40ca511266918cf61cd40ab848ab33e92734abb446d9e19eab2352a1d72540497cac2ace707408cf61852a0244942810ab67a54cefd26210794bf5ea30e4a20f33808a19fb01495024bd1b50c24b11469438e8cf7e931263072632b769cc2228d929db234aa6420b1b11b2f0da12b1d3d50544d0cc6113110fd439253fa0586ad))
(br 144
(k 7 11 0x76c8c4466a4d9235b855cadfb6320e7486326d3223b235bcfc83907559363fc83b3dfa48d6e9d1233b5322644ca6c8e9da7128c878cf8298e869a87fa0b1f0ed87a0b4341d6e09976cc44cc1c409da3b8b1c7cc6cf7ec6c41dfa33e3643c9a96e33dfb1ba9883bf44ca6a5b8cf51d2f7ec6d861154c5fa5bbfc3896e4a5357ec1e668b)
(k 7 11 0x99a89fc9b0749113b60e7126a4c68650c678f9fefd559071fe88bd43f94346c147fc748793d83bb450cbe1db43839d6fd4c9cc2c67e19d438f8989d7511338899dfa2873f829334fdfe32c65ca4993a4979968b8784fcff0522282a5efd0fd4150288a6a565db0f2c658e6aa88892e51a262fd1db514cbfc82b3e3663))))))))
(br 103
(br 101
(br 119
(k 6 11 0x246a3213330b1146fd475112570533828e470d257054e91d415114589ecd51d84c9c1033d9aa3a0a39ec744f50228d63358684c502892e44a9471d7e825686fd4343e9728eab284cf6231b)
(br 134
(k 7 11 0x2a242484aa66b2314616184a8e472726a9d89728e470f0a8cade625447ac64647c45c9c319532351bac13b354385392f53828734a8829099ac1c0e33584995462544a9fc166b28d58855a5572254b128c95c9d320e68d2644687d3a93d8e83a99622a32563b88f889099aac5531b)
(k 7 12 0x116f31d60ce3fd0e368798c03bd0cabbf63673558879ccf32668dbf52e13a7690746dfa812654616480a244063a76c9c22636fd45c8420e95469015883ecf62243d09147014ac87a03218e845a3443d074583ecf5318da8c51907458818dc85faa9046cd60e1026726b099188893d80a2ca325705938991224c9354e8a94597413b35399354453b45a544d4cea308d45826a548d1ea3ba7489a1c161eb3)))
(br 121
(br 134
(k 7 11 0xb12fc45a2452895ce48f9471c63644d460a8d25648d2b759518d93f46c8b5292b888a8cec4b9173f8eaa48d88b97875c7c9b8b91d67b1b88bf48292a2bc84a8d661467529516234c32cc9289f3a8b32551a7b5c88da8c8b1468d08b1125fc6d4675549011f448d2f57a3628e725915954546404fa236a34bce2a923646e22414e246dfa4be728925e3ae464f438a24bf8dc250335)
(br 126
(k 6 8 0x27e51aa446c9abad729f2cc11b5ccd53e598812e4949948dafe07250899d8a98a8eb12f3f8f8b92a4a5c844f9664a97f3f0a7a2e769fc0e3b01)
(br 142
(k 6 9 0x12a81cac29e064d54220688a24994acf42cc952a42567b059593d81ae4213354f9091173f25727598a312750d329526abf81c94212eb22d522a4b39f88b908225173b50c5fcfe0701)
(k 7 13 0x1291d68188d0b3274b2810a11c51733048d2d1a4a53b0315eb983827cb35ca3441e969e89d5f83ea8d3d13abf4f8bf59a0613351d6424eb9ec4422e56599074a893c452992884cd60212b2b41c4ec8b3ae6b0154c5422a8fcd4fa5b51a49d494848389f2ce3f355c91f48602051d6e6a9f24eb340c2e68e5b6532b92844a2c88ab242484a842b25d3dae66a9f2564d52b93acc888509733550d2792c0e7b05))))
(br 117
(br 126
(k 6 10 0x1642fe36b92029fa3e1cca307328e6b318daa41cc49d1b44832c6d52a39a84f53951c7c45c9e230d0f53184ca54869dc86a244abd4e64948923a8888194bd547170892fe02928275465fc9e1b03)
(br 81
(k 7 12 0x109082cc512293277ac5c9a87d58842cd539445122649ca2421281415394451335388894942067a7a91744ce51b0d093c351288a864252750e4b0311d989098082567aed4749b90e1028938cd4196369ec461aa9)
(k 7 10 0x117434a1a4f0304f53f352a6120c72b828234e6112952c4c61cd528586c6c809ea3d50140e3a45c5fc0e4a2c4bf4961a99172928bf869ea3d50d21a4a90d4493d435733531844a54ed26b0d38847cf491c355311)))
(br 97
(br 141
(k 7 14 0x1253f4252bf928fd9090595a2c62e4a0bf28e52fd838224b99ea8f3595c0c28ced44876a2ca350883bf572a903fa3c9708bd6d37478f638a2d1227499438995f8970ee991373fa3d6206540a3c115a4cd5027d1c4ad95b38a254621c712641173732a8d530d)
(k 7 12 0x50c88a52fd7a90754aac8b92f22efd77a0e8b1095189295277a8e972308b43e4a1fc9721e939de8b8889a95226aa89c4a987a2e0f2b1de28e4a1adfa4450552cf62242673552d464cc944f64b110814a49992a1a80bf5074584ea3c3dc445489d9ac1e5703))
(br 89
(k 7 13 0x107212939074950d234a99d91d2033d3d52541e96a307b22caf888a93b47691a54a2c46abe0f2b09dc34ef4487b2872908b5fa8e4a49c7b4ae220849733d2125cd2e6a8d046cf66b0d8389f96c83927b5a2c41d3d5c9124f502829018ea52889ec12144a0f010b93d89d40cf66a8e855e4b0794cedfb03)
(br 85
(k 7 11 0x4491d44573211433891220e9e9cd7222442ae4566a67186c1486ac4778ce1492e68705958a9256a1c867a4cd4321476a2d122645489a9defd416868909abf50db9888c84efa1cf445e529aa6254a870739a542a4718690745c8ebbc15335838ef9ec34fa2524c953074a847662a945c4a88b45ce24d431d5d530d26a8ebbd12a3)
(br 81
(br 129
(k 7 11 0x41d25112fd9d9ac8390d449ec869394a64a103252d92541cf69d077a6b25a5c24829177e8bf4f505929254f6221de1f438a866b252528ea2e87bf696040965299ac940d23eca60e32912fd05fa7b3592a0e225297e9ae768b1433f662286bf92889868abca50d252fd838224992a52a53c3493c94495099ac1c4451dabbbe7b1b)
(br 134
(k 7 10 0x4f4fa5f9a45fa72ac9395660a5920e1f67a5f9db0914e0b28d18cfa4f5deb120e5fa6416c3892a6b8b87129c953184d54e631fd162234954c84a228ecf5de890a64eca8cdee6ad94728eadc8c328e33b1da9ad4c761943e94f3d2fc8b91d77a24b61a452a226526a76c54a9a9d16a9)
(k 7 10 0x10784ac4711fa9508b42453bf66210e3b4e28b83aa45092a44863a1952076cc516890d24953d4c9524f4c6957ec8413b9ac54fda4844c74ed98852d5356edb0792c5c8e858cd5112267a4f4a4a3a88a25faef)))
(k 6 10 0x995f838d3d2b52e0a8f21a9ea5627b2b3dc44203733dbf4416563f6622fe4a113052561a20aa3a0444a4e7e9ec5091254a147e9de999ec6c2a49097e719a852a24a92a6a3ca5fb07))))))))
(br 101
(br 119
(br 88
(k 6 8 0x12743c9ec248da22f523687892c3d117a8a31461d27d564ff1b86c8c43e469987f8d848dd29d26b090c6212753387a98cfe43c6d4715)
(k 7 11 0x2a451989031b44484c7421e51d244b8b733cc6c64f6130508d265669190f4245b92e91c76669d10e46d5642428e3691c44ea1d33522c15735445131b2751a30e0b1521286909112458892e53a8d9a8359472713a4592e275462469722c91a8d33338e84593b2743e0b01))
(br 89
(k 6 9 0xff0890974c91a9d93829ea217d3a8d75c7c4c88d8f87ea04990813392e0f65f4c91b1f4e89ed0c9714645a354f0f)
(br 134
(br 118
(k 6 9 0x21331456262650991a8c455233f923455461fd1f4b9172715b51cee117272dc4cd665e25e3e22a1dd2e8f2a64ee628aa0e7fb7c6c26e95c4d23147274792b18e3eeb)
(k 7 10 0x98923a49a50911348d1aa9246758b715a4d60e4e438a6656814ec7c74c544693221232cf50249ceb1321fe0b0f3b81d5052651e3fc9c0fe9982c3d1701054a3d462128d98c4d5513ba8e1e0ff1b42449e121fd2b8daa62a13554c6c8d9fc2a5093fa8e0e152a723e9b12a4453554a3dd6b1))
(br 84
(k 7 10 0xa30fd3a66a8e8fd1471f4091d4a45591f46dd22a66751cd51a89046cd6021d4b71468d9168d8a9fc45843cc6951e65191b74cd51aa7055a547d9ea0274a4246c88cf4e99590745446a7b1122248d079ec85eab1)
(k 7 12 0x1cc87a364ca6cab8fa2487a743fcae2ae3e2e4993fbb44461e43cf346a9c41e3626c738792341c87c54fe0e631a3c87a6dd6b114e76883912b13385bbf4879235ba9c5ba0eb105b932ff98bb6361fe87a571541c43d36b10feb74e90107f26e2a8909ac1d0282a74146ff44bb44554e41d3a4451d20305262ed44adc83882c1e021ff3176a651721)))))
(br 97
(br 118
(k 7 12 0x8dcc488c4c8d9497ea850110942a220977ecac4d9170750821e56fd28d721152523a90f07459153fcad5a2dd073f602a912e87acc83a46117274462628c519c487a6c56d131dd1258adca9146570ee1c445a24a2ac97227e87549fe370d)
(br 88
(br 134
(k 6 10 0x12b48d0f035adcfe4b8f35587f4dcfc23e4a2dc8f9c9329d045523a5a8cd6559234dc2423e2a454ae25c4ba3eb617cbf0c68fa389bc8c898f3264bf4705f4491e4dd6c4485f8be8554c54ff1b)
(k 7 10 0x1564790751c9446bd44dd137487496f3f9e92341ca511b4245bcfc7f36a6e4b032221e7178088926c9f9f5d20872ae22892228d1d2519f5eaa9028e4e899e84ec8c439564dcfe4a4cc88c8dea1d27f1254e92f1133384a8e2aef))
(br 128
(k 7 14 0x246771fe3faa44797e1fa92a2a813fc5c4ebbe96a304797e77a8cd62b7173bcff270ff0f0fe1fc1fd3abf5190f558ab5484e89911d44c25466b77ccc4d826d1b3508d1d66b0d47612474919674b0b29b4ec0c1fe4e22e7f0fea943c1d30586c9e261fc4c64f6b0a5b48e93f6634b81841ca57ed0441dfb290fd3a62a1fa812948d83cd49e9ea28d7e508fd548ef4c532264f344c76668b)
(br 78
(k 7 11 0x1ea91a0ea32263f60e1fb1b7a88911b9ac1e2e8b1497ea265260e1367b17eb748c4acae35c1e4b030fd829033588b5facc5688728c4495a7f8b8a49f4ad21a56a4441434ca5faa10b756a25163cc4a656fd59882ab5253f5df1524a2b44bd0750d46525faf524b0340816ead89c7456850ca60efd23a295079ac9497a0e26441d025254b177ebd51616c5c9ea929fa6b11215b092644ca263a52a2ddf33)
(k 7 11 0x1564d8e94b91b45d46a921eb32228d8a544505268a92f88eaa4b789a2c425462dcad27a56c15161172b88884a8c82a2dd2ef0b27a886a8d7e44917568bf22ead1d24d95a9115a4ae22295d289458ad225092124450545ba5de4ac5191174a2628d133a51228d5a45d7f1b11228cf33a4fa134ef44c29681236365f56a2c3d5318b9119f91195a6e2571177a6d527f)))))
(br 95
(br 117
(br 88
(k 4 6 0x27c4291ea92dc446568192b86a3e9b)
(k 7 11 0x294599fa5061a1e651c354b1f24a41482ade7a3cd350ea4c93f79c0e3a23e93a649284ccfe3ef3869032a49f17254a9427f1d81a1a997ec0424a4160e404b9799c66a7e925434818fd86a24b952892ca53320b0d5b82668b92c0c49e4a7eacc8fc35329d0b983883cfd52222265fb1f02a50f3f8fc1d6613622c7354c1c26450d24b94f89959bf656256276a98fc1e1aed))
(br 89
(k 5 8 0x992044cc0c8e9fa8f91f1e68e9fb0152a24488a3408799fa89112e95286b22d329d226ed)
(k 7 12 0x23a41d254e9da29452bb62e4561a14a294b727e0e9d0a98b93f158da8c26d6e13b45ade0e22e6620f2516e2544ac960f3d588173354ea94749fa5b899132fd83a2c266624d60e435254754a9b80c0c2c409544cfca58f89ec35622c443562a927e2b1b07f22507948a580c0d3621a4f90d5bc1c1029d4fc5440e4a8f8a98a85ba04a90d69f80a9546f3)))
(br 118
(k 7 11 0x262839d53e41e2e18c389353aa7c4393ea986c6c98a568394645c47cc72b4a8fd26a9ec1c51c7d522648298c38952a386857c5c49e370d23683aa626ab0715182b9358faad2a28c5191eab548444fd35a5439c14388ee3dc4c21b1b41d1f9aa8d3eeb24648ceb1d647c7b87cae224ac5707b8794675c7e0e27b1f20a47dd60a7398ceab26a7b87cadfab3)
(br 128
(k 7 11 0x24e7ea7c79a0a1df232067b4c87707f4ea7cef1fa3ce3aa952a8c798fd20a8e9de7e9ad321e65b206579ec4b8f31e71d819ad1a0674493aa352acc86847d2e57cd445d1f9aa3afd2a5e6ab1418687e89f799ac51a966a4d493c360aeb)
(k 7 11 0x7b152a53cc528a586a0b1b0a586bac9a93f3ae222953523644dd71186a3a46c953be0aab08d2652e19c7e9ee1e434fd1ec3f4cea55185291b1113288bf5d6b3038cd452bf53e0f39a9357ea0a9f7590524281a1a77a648d9d64f9de27d1d13efd3be66a5518839e7051d651a94798f68d0a33590f28cf675a65669d09f7587583790e2bde6851ee7a8d2956607ecae1e75acc0889cceb3d8dbbd56a7))))))))
(br 92
(br 118
(br 89
(br 117
(k 6 9 0x4644fe0b2b0959f95f251254ad2d4f95f1324a838671254e95f057e89ca6a9f51c5c26656254a311a5bc164b0f052a55fa4949727532234951624aa4492a6a9d6589292a991fa9aa7c96a95471f)
(k 7 11 0x41d1106795bf43d85b9d80f74982bf6569d13b21f2b83843e0b2b7e996970469ee26af0ff41482c3e5643c8796323888af33c43c3c369227f8a5a45576784e8aa7b87cae0e3fc15b3dc153b0f7e846a33071ff2b29633eaf2365aec3f63e1525bd2c9da4b0f8986327c4ec949523254a9646a3))
(br 84
(br 117
(k 6 10 0x226b710d8da8c2dc9316d2b88846e1a19e55c7e224f4ae7a9508f2dc47e76a38c847d8c5b08fcbd2baa9c622a51561269d09f5f9c60e1571b7e90946d4735)
(k 7 9 0x10d4b54b3b12a48d073a90d52c6c898ad14afd9584390d519d44d5facf8db0c295fa41d4624e99c4507898a311f51a54a520e26b07519d423d2acf8daac9190d528cf14995a95fa4cc24d2b2b48d5a2573d1472d21a10e7128e5aa52360fa8751841aac9311b30cea8738cd60ebb))
(br 124
(br 93
(k 7 10 0x4cd544652b889faa51fb351234ad17438999f8ff45c4fd07074ec9428cea438a1a4c3fa8e2e286ad14b1187858a944ce332514621d1a21ccf4ecd60e266a5c9413b4b92c5d0f7e9dc4fe4a41c4b4af97963254692f132bf13596a12a33a98c838ad32c54646a1a1cfe264929252aab4cb12b48eea4ad2358caa36c1d1a2670709d95c3c4b65692c5dfa95)
(br 117
(k 7 11 0x932dc9aac492c4c32cfd4f956157135ba5444d96156a52a293a562247dfa971119192f8988cc8d1392abc3d8ea22efd12ab724e8498c8a4945f89ac252d544ee4253e752a247e5aa538a8c4d65e465fa2fca30a393c3424e5ea594b51c5c93c4e4a9d)
(k 7 11 0x21e2664e7b21f3b2862656e16e9d2be4b4b22212b6512b095192557aac839fa44d07928fd4b907444fd13b252663fe96772266351b0c21e6a4a92514b3b8c610f334f9944f90931844d2347e9627c6d99c24fe7511f7ea5546cb)))
(br 79
(br 117
(k 7 11 0x12afd093938937ec1415a65c9d2a49e0b0d19735092c9cfd8288f20a718b889adc92a73274661a415253f438c1c58b2e6a911078ba261ee46af15716f478da468f88fc6e4e47d0938892cc41b4cb398b91f48cfd2461d6368fd8c46cea719aa8c41c28e5afd8b9418692724e7ecae0a24628c89ade830d27f17049cadfa5064f059290528c6791b82b2c80a0b2522e82c1c82bf66a9d)
(k 7 9 0x5686b7ea549a9fb0523713226af19e4d6461fa86a5495a3705080a0f3343a0b354bb2c49c439713acd6464cd4b2964253d93c36264c52515a0eb3d93a32105ad9e56f0d0d64e907928713a88f8e275b1cd636a3))
(br 74
(br 149
(k 6 9 0x24c97039a349a867c36a2638d9faab0cf07f75a4d3a33d2ecb1964bccf3fc7308399d9e934693f20e88cb51b15a6596cfe1fc992ac41d567307f8b9fe87a4dfabb)
(k 7 10 0x44d1a33cc657c6c4c56e9187f26283ade36a30a39a86328c51cd636bb12712e67c6cee25d5a09d3fc6e0ecb1314951a41c5795651c6d259a9112b49128c9d9384893b1313a9328d6eeb23611eab12546a6a24dfaaf758318ff1b0b0d8e6a3f92547dfaeb5187f10e991263fab49293583bf57717))
(k 7 11 0x20ab71623ad3f22661c6e0a30c61c6c9ca36eb52a5c46962234715283ad0f469275156aec8294a1d48996221f39a5a96a21d6124d41ed353ec141d755544e23f96e7510f388fe5ba9636a312526b0f468e256891c9c4b99f1b659071054997e21f135bc95d644c43e4b2316e52c6c2de829abad469d))))))
(br 130
(br 93
(br 119
(k 6 11 0x276123e67a4b4f956c7c1fd333b121a3a7b030fd8f91d13f4e55a9127b0f1637cbf48a32c49ab440d5aa72d89932cfd908ad12661bf4e932d3b2b)
(k 7 12 0x15467c6c1750d30c95172370912530e427489f91f84a5af9568659f43a452974ad308a332cfa4f55d11147e5681cb4ae90147e5b214cd0d2a7f14356996838f940c8b98681ab44eb2cee45c40d5b091d65791b43d0e3fa652a4448fa4a838eb43e869921ecb59a34618891129ea34a5275f22744385d4994a610c244a7a126224e72b8fa641272d2763f174a82761e2664b3d099b1a5a1332b4ec7d66fd))
(br 78
(br 103
(k 6 10 0xf63a656b307b41d66c30c3496424951f46e6a1099a96d1a2427b1665b9388189f8dc95faf31fa256930f33f526771e67e88f3cc7b93a7e4aeb049a542a72775a7c87ace4a4d4ef84887acd86cb)
(br 143
(k 6 8 0x294496964964ef9044c36b627e0f1b0f993a362549f3e546f324a1322652e87bf65649de6b31de28d3e3f4b727e0e28c8485f4cc3d66cb)
(k 7 10 0x16ef324a494ee44df213f1b83a8c4c96e49d46b332c4b45bc8532eb18621a659fe0e3cc93a4aa330df228c5b8cb49c3d662ccad75816f2575a7c8790343ceb928fd95acd4f3d07745c93ace264352113e485672779893a7cef0ef938b724e1eb36590d484434ee14679aa7274f90759c95d701)))
(br 87
(k 6 9 0x3e4eb121799d695126758ab3cceb4a81e63dcad1ab353cf4254b379850e4a9575c0459895bcc24de69f1e695acd1a22f1b40c7ebac126eb92bcd2acf)
(br 81
(k 6 10 0x46c3bcfa24b0d25af924eef568eb43424e4ef93be7ab11de1f2b727a74bbe96212f9938f979883877c2512951dead658a525424b35ada0e9f8dc7c5b92d4f96677875d8c75cb52b01)
(k 7 13 0x234ad075928f3468a77eb3c4351b011037789fa15660fead086c9d668d07f3bd5a23687aaceb30c87acd1b3d5884c96253c6c958998389927ea77eacc8da42224a77ebcc11ab38789f08d87acd12cb8f8a71e7091f2c3678f332c90bae0297)))))
(br 126
(br 82
(br 93
(br 78
(k 6 9 0x10d21aa78ef99cec9ca5a4ee1b1717e51d434edde5989320d531d1321dc3ba4c838b90ef912528e7624b212fd9e2562fd21a7c0c92a66772a50e20cbf12532a566728e2f35)
(k 7 13 0x13520652e3e80933465110a7c85394c8b2be4ef99c7c90a724066b17b199c4c87f25c87186999252571749933439dc43acc434fe953089945c9aa427c92a19d533344847d21999873580cb44cd0e1fc871d241d2b43cd60630d0d17e4d50e61c0c1c57e5190f173b843ccc990a33b9063f90f174a93b10e74cac439471759d449284acd43b92b518683bc0cef2a6ca26b17254299358baa5131b))
(br 78
(k 7 9 0x1774fccc679354cd470309f4352e0f70133e0640c99be49da3e99a7d46f31464d48bd64cf81acc77a0e9592b5495b17e549674b8091b67b0c5384fc86668b91947c35947177c85fccc28c9f2fde62fd9f25126598d651c5e6aeb)
(k 7 9 0x2ccab1d6931035995661b3c45e0624d8675c043cd4e40c9da36f321aeb10d8db0d9e3cceb30e029709f758a8ccceb1329ac6d12464ef434999872145c485e64ec4fa9e5fd2e071d24a99a2e1b4a961cd602a3)))
(br 124
(br 78
(k 6 9 0x2648cbcc8cbac99b0c4766624e2e95161798f3538eb10ebb3ce664ac83b3cf361cd42bca5a8de64cd8606b5188761ccc61b3e0613f3347d1712a20d7ecf759170f661b3c9ea6430e6a7fa1d7725)
(k 7 11 0x21cab99b2c4cd2e51bcc4f9568b932eb02550f3365899a5ca3798ad1668528c9575a4c28d0a40ceb9f9033cd5ea70879994e92824cc32e90ea925c799d6af42881899b2ccea925c45dd679abd2acf0a71338394f81c951a4cc872ac24cc244493a8c5c0c2485131faa94b47e7a4748ebfc4ce3f11a8a652abb))
(br 136
(k 6 10 0x49bac2aca321eb310a9abad127d1465989575a647593d46881cfc9ebac959d640ceb4ae7ab342a9c75a1a21e7a4f444c5c3ae3e994aaec818c327aab8d84cc35d62673d08b172652acf)
(br 142
(k 7 11 0x24d9e2cc5d946599b42f96f214ca743cd3e13ac32ec8d92e2cd5ee946cd45d90333c519d2b34ec94266cb30dde2744687b4cc0606207015988dbbc57acca597f0367a142dd3a0f65596ef3808799ec89498935d88baecf31270367857a070111b659564b95ecf151338fabb46859c04af0b38faed3295)
(k 7 11 0x10123ecf23e87aec659565d8972eca93ea1e2acbb8dccc2068db3d5e255032cd7627cb34ec943ae3e87843aecab1d6f38da9c5d92b86887878a710743aec54b3e36c30ab3ad9e80833d8675cbd3a17461966872557717)))))
(br 134
(br 82
(br 93
(k 6 10 0x1072b4308713b85189929e0687369fc06d439c60e0c3a8c3c8d9fd460fe5527e8d9b5d3351464c871186ad1178fa8cee4448b9330759c6461896a2221e367d30d4648d1b09da0a6a7d30dd2a9236ef)
(k 7 10 0x126eb1e61fdd30107f61b3c6191b3f85b8c3798ff011070b6f395a36cf8184192659c1c90a6af32568397f2575a7429de629ccf7590133d564041de362a49fa363a6a27795b3d869716e3ad1b3f9de3a44c986b724a749fc48dd2ef808f93cc496972322e9287f2a682eb1de27c589de4a4cc6e3ea3))
(br 74
(k 7 11 0x3cc88932eb0f98487f3bcb74ca8c41cf93ad469312628d6e1de5ba8ceb3cdf29d1d240c549464b88957bce3a42475abd330113584848d967f0b63f9d637add3a1564d5d7094b88d9e683aac839e65bbad5eb10fe167175492e2ad0346cf35792575b3c679034984d67a3bcea7d889097c8cb07f65cd465bbd6232c22ab51a2bc57c444993f889fc4463656bbd32bb)
(br 78
(br 154
(k 6 9 0x24c65946499861e6bf679d419ebb30e0e28c67bade6f91e632cc312e57bce5e29c972eccb1764ad1b43d9ec343a343ad1e4ec46e0e7f236ef5192524648d9f0930d96b1)
(k 7 12 0xee54bac499867989367c743cc79b3c3fa3230d6f07282eb1765198675c8d621866591f518775dc8c8d9e665b3e3a3cdf36516e32ca311a30d6ea08f34ecebb2acd622a4519dc8b8cb4c88d2dde6b30a979a361dd96cf8e8519d6f37ca143accb5b883a47650ee2475183a342b477918c332e0e1dd66b7588679fc4f8bb3ba343b966b78e875adc75c9df325))
(k 6 10 0x3e47595e444f9519d42352e24dd612692be4424a77ca221e6f93ad267551c7c4b8f91d525165318eb191fc8d9f291bbd46b10ef4c90e1532b3ad2647d1b0993fc8c81a3719186a9236efb2a4abb))))
(br 142
(br 82
(br 93
(k 6 11 0x1174848d1464449fc955610fa19fd194c86d1472f4962ef92222654674acc61a2e4fc49cad0f27f0174aa4446561fe80cbc8093ae999887cce36ef1de5f861a2e92a8e6b03)
(k 7 11 0x2ccab1e655c0446d562ac9361b3c8d88dcccb3878898c35fc951b0c32da421865b8086b30e66f381a7412733798a929ccf1e701558f33e43a59ea961a5c819257c91b778286992ae1e99bbc9689926717a8925266f34ebe63e152f30ab99932619e72107f4ec5c929e7030f655bbe02a3))
(k 7 10 0x24c469325588549a5c24675778659e6937ca8c5783fb0d523bcf951a9c30e568b9de26461927338184cd26f31e64fa8c999467987f92b0df29d0f94c8ef0e949aa455932469434bca94993af93a86d0754991a4ebe64a08a3093a9308a8d2652abb))
(k 6 10 0x222bb15e9f1771709320e52a8d622942367b110871fcda52ac5770312729c96a4e3fac54657881a4c44d173fb0c8ca4ea31194996eeb4e90307718d2384a2e81d0c9f8879e86f99c6576f9))))))
(br 88
(br 118
(br 101
(k 7 11 0x26a59c042549ca6a9f8d9414e53584c349593e27e4621b1b8396607f95a549396e9aa329f23eb375a741f4899a86d27c9ac543f83fc6d3f070879aa0a2471949d354fbae1a23e7fc64969fe8d5990744d0922a9aa844263e8aab4979239ac3496c942b523197ca8c246ff95883a472f8688cbfc10e5592a2aad0fe4adfe957c89192b10f3b8cbfd66bb)
(br 93
(br 86
(k 7 10 0x10752d25192324151546656b324695a2a0439e54b498cbe4919192fc348b9f222f3348e9248e1a1dc4c9157c9fe56950a32562e8685514b4cd43439e422f4343cfc9d7c8911538cc3c2761e9fc8d6725)
(k 7 11 0xb33e443cff3e90f3fd071910611b3bc3c7f3ec34919522470f5989cc3c7f8bc041e61a1fcff7c9672512b82846890a1f2b3eace4a21b1b21b2306d3e91b43d0e3fcac8d92b83a032d25e8da872112b919f290967254aa64465257c91b8693346d071dc90a0d2ab7))
(k 7 10 0x2bc9789f4348cace0e41d5e2dc8ca1a1199da166a5250d8ac1c428853e92747d2b4ac4552eb10711f1b4b9230c656cef1b51883a5c538ff928ab89a8df224c97598448a5454faa3236558ab11253c6e322ad1b86a1552c3)))
(br 122
(k 7 13 0x11554aac23440a754695acc27f1b8693346c8dc354615695ccc45c4b90f3f29cb62ac9729e665185f11a3ea9cff1b54b0c21f238684cc3d66133436464ae2b1b22a86c3d5233c67c344e91ab351b2c30e361367d2445ba76461fc46e6a7d21e3fa648d8b72133591c352a12d7f8991be1f2b0de4c86f33e13235984ca544ca748a8872653b9193d8891b1471f2772326646d47079a9f552bb)
(br 130
(k 7 10 0xf340cb312b26e0659b0c254f367abc8683ec3446c5e3614b030cf45612ef61996a31e659a061471b12792a12f367849cef3ea12cf2cd969d1320fe14b3512b6d4dc6e1a4ad664a49f92b1b1864acac4e89d5994b258193b27e92c0c19cfa19d5a4ecaddebb)
(br 134
(k 7 12 0x2468aa8c2f91b77aec2ae364b95e19f1b167096589915e67952505de32e6a7d1358d89f9fe47095da544b94648d0f5d8f32cc4bb0c16c6d3e986bb9f89709b26a652345b8ba8c33d2e1fc1b66a9bb3d46c324a61aee3619ebb57a9432d0e559e6678679673b1772f48c854c891c56123cc14b2351b3e2e4bd231365fc943ce5e0a95d9964db3e4709b285d9969b0cb3f8cb87aa49196652ade829d)
(k 6 9 0x51976878b3236c3468c32bc61a8c10f35549debb3e877a8c77aed5a0fabb3cc48e12b303eb2e1f2b1769193332e52ef07f798ab146b367c5d3b15)))))
(br 93
(k 7 11 0xfd22c8288ea4dfa9912b256f5889232647f9eac3246619264acae3aa920a3f5155290f21e954c89991acc132a93f454532959587ea64a30fec38d8b7232226a2a514e1fd2a9991c34528a525622295297e9434b5290a56192b2b4c60b030752ce52237118688da669f9d4a1a66952ce3a2671d5290308929682475872b82861cac2763a94cce2aef)
(k 7 11 0x4094a86a8c8aacc5783aa2a52c5d46f310594c0c46d338e8449fc8b0ff117a88b09b22d02469fc4cd162568d9e681234ff118a848c897aa0a86a0648ddea729ea594f48e92296546367f9ba1a424a3c4d2377c5546c3))))))
(br 116
(br 90
(br 129
(br 93
(br 94
(k 7 11 0x87cc53f21f0712a41d3f4c60292994909274ae0a1013dacc5bc1c5bc8e5a22c871ee4a9d26283a7e77c6c3bcac9c4b7208b30f238a94ae27b214249ea5280d65324a43fd1e0f0d2522de560fa52cac48d3f94a6e4a4944dd5d1b1164dade6224b5713618ca9539df1b08b4dade7aff)
(br 76
(k 7 13 0x4053a3bd73410ef7f817cf64fc7531d0c3fbbd731120e41ebe9385cc4687292162cd0b949290a54dbfc652e47f972b39e89ea82ff166b996849d0b3dacd3b2527a9893d2b5723bc59c953b0524a90898c157224b417f8a541c85cc63622d070de7face52fd24e242a591921779115c8b73f4414ff2724e90bbe8e27b1112bb4a47418593f2132380859a447eae6530d)
(br 88
(k 7 10 0x9e8b7aecfc1b6023894316f074acb492892a8e5aff25a4fc43afe923fd2a2942ae7f4d93f439b64a2951577c6c5b94a8a8b721821cfa44a8c488914dade5a24a38cfcbf22aef8d8752469fa1e130d052c943ac35053b90e9d)
(br 82
(k 7 11 0x1359fa1c4fe7b053f4929257e9250b745c844167f119ebfc3aa0a2a44d6ae9fafcef8a8abc84549df150a136c167a484a9a92accc4778ef54d05fb1b122a09417ea2a82a743f521a093d5a62244480a17412369fcd50e22a27e6b3be035927a80d06762460b0d)
(k 6 8 0x15f26b3f3fc10e4b653353bcd3110ff9589ebfc2867ab99fc142461a928893687129d1626c9589b92a7aff4362213d9fbfc17cf68aa760ab7)))))
(br 97
(br 88
(k 6 8 0x1de22b09479ac2de7e24e8f0893fade5b2b2129692d0ff3f94891a7f257f90914616d6e24aa33fcfe1a9b0a3153b7a7e9b2b8ff24683a2a8fa39154f438a26750b6cfd574dc94ff1b)
(k 7 9 0x1165bafc5496e5f088add168f1164dc88a2d1e86bbc46d4a16f312465223e0a46c54cdcef889fc14a4c97a7f9389728c3f9ec48ca5478991d4a5519ae96129a3929434ff234d88f0eb3311e4d5117795c468895ea22445324348f529ac26ea5479fd1701))
(br 94
(br 89
(k 7 9 0xef0c25088b0de9b38882adb47564f62254f2908395e520e6358af3da244d9c61a1c4890de8b27e87889579ed3b011358495e2be522bc972467322c579ed3a15ea3a4f552434f2824e9df5786909131426867322dff0b)
(br 77
(k 7 10 0x83a470d23691923929232373113148d132153cf4909235092321a28721b6c1ce24349524698c95622c5231fb3153ca450486892c6dfe4ec854a4344e8a184c96464a450d2584bfc1fb4b54dff1b98c2c4c64a4b6464b452c953a27e96a4b2341c41dfb31948a52533f06b42c824cc8e1b01)
(k 6 9 0x26a92a1b0110152c2c1c56e2de662252924227f35508b716e8998cf54e28290a944794e5f9133185896a1a891e65bcfc478ca2657e2dd133113a94c1e028b)))
(br 92
(k 6 9 0xa706b0f69d4c83c8fd4ec054aa324e7e851cf635a451a0f73d5388d2953b0ae539ec4c91a3b9ae0221c8d07582a7c1fe999ec244c91aaf15e4b899398ee0ff3b93c56656af3da7616b3)
(br 133
(k 5 9 0x1fcaf2a43889d10eb192a02578a53f9b482912444b72362a8b1161ac7722d3ab3)
(k 7 10 0x83a2c3688d26e4616e8b8381ad228d59ca4868e210e3f9b64a4b47149652b11114156e13645a4494a6b314451a2748da8c8d93a9b5286b1fc2dcdb251252db498d93a7158c542344ea96762347ea648693aa53593b09d529321cd1a6b598246528d2128687ecc6529921b11458263299f93f4b436a74af9d95c435299fa4616252c36766b21a528a54e9fd3701))))))
(br 126
(br 97
(k 7 10 0x415291224a9531b24e47c22d4b171354a5170799c0447c55a531549e5647d0715694c566626225c57141989fe56951719a884c1ca5a0a42a912e4854a1c6622547183af636ed0a58fa2a17a3fd17218384acc44c94b0d4545ca3e254b97fc1e5609b7fa2c1431f3fe0a1ff2b76a5476855cd54152aa4928a5389074a89750af636bb)
(br 89
(k 7 10 0x117176ff20a7f8a5252a71fe4e94abb9dc3c7f8a58a897067a987b5cc3dda2fc2e5da274b952c3c4c90e90852d44a94b61eff5dcac24a94a6494afc37a56ff5d8990994593abf0758493a9f93876a528d14195a62a524a94a62bd24a94a629912b49d3a3b5722745c9be534987876873468ed4cae4529da40521448f20f6a538af55f0b)
(br 101
(br 82
(k 6 10 0x25cea5d91b2370f5e8972edde21f1b45ccc3fd0f21f334591f46c2ba668fa37172028f9d48daed5213a6717677262a0c6ca09158bccddea3)
(k 7 11 0x10522a5192e46c9777bb4829da1deed99adc1272a5128ac6cc642c76901236ed77953310894a95241455cd5df15398769df31152778ef45c56663bd353b49713177a25468d1418d8619990b50c94ccd2e1171b2ec87956539774323e87895c3e161532ba26367308f10fa0a527321eab44cce62bd))
(br 93
(br 94
(k 6 8 0x94cad1b12e5290d43d0b2b6779331b44d4c8391f2752985852c7ca0a630f3be37430ff1fe58e6b1b4494a46c3fcbe95236949fe89988559de0f33)
(k 7 11 0x48a1e7f94377c141ff2b4a9155491546ddeed20a1de4acaddab720e12f5386894c1c83c34a0a0e0bb294148dbb6632b4a886a5676c1d522e44351ba0a6289116484c69777a6424a53bfd1642d2b22c958ee998672927751c6d52089a0c6c19c77a0a8c87a427f93a263418dccddea5))
(k 7 10 0x414a51354c53e1852a54bb43b92e225334e84bd0c50d1333538a54c4a9143778af908ef98a24528671ce627176af44c93e2a54a264a51de54bb572a304fc6d7a3fc38a035358ca4a1e54e37313988392e4a952ed03ba252e21f31399012247721e7fcc47f95f0799af5570b)))))
(br 135
(br 93
(br 94
(k 7 10 0x1ea77a026d0545fe8925e36630f53b50542d563d44feb252c1496a42ed8dd0c809fe2964a20f0920f29769251ff317accca18a8c34ff959293fe16b307126c7e5b8ed94850e12ed26290bd636404f5494a8cb4485368587f5baa33d7f84d932a90aab71094bc9c5ba4a25eae8dd461b23)
(br 89
(k 7 9 0x4152d0ef9e8ef96ae41ea5f91921404de9d15249616ff1fe4a6470d086d45214b485ae6564a448c35212930913654cb646ed20a76854cf44ad3d90bb5fe0ef0522a92c041eddb214e9272b2505532b107a8c8e1aa5)
(br 119
(k 6 9 0x10d2862de562372d456224ad1576aac434c6435053b5119f92d4166299076c6cc61fc889da7751ac499946a5)
(k 7 11 0x58a232d45412eaccb5622a2ff2ae22f50e7050a1aae222de528a8992ac7f98d2396bb44b496d0d562a6a192991cb53248d494ad4376917210ff91a0e2ae222ac54e56ff58a2a4f49ea5ab11fe2bb118da95ea13d91c852b2e4ab212958a590c6ddaa9132588977696e5281dd4a1dca0aa5db1b518a8a0254a648d92726d2eb1107a8952a5077938b6a02774d89b2c441d1ba8a1c90aa29954bb6470d))))
(br 101
(br 134
(k 5 9 0xa50ef58a531514eb31295053a53847d2e3fa64a52f6023bc544ee77a8d6323)
(k 7 10 0x162f522b0508ac447fa36b17aaa44c8a322d4b2122a23451a941cca38dac5ea82c5c226022353a13a7fa528d538529333d0379e4e68d14a4b8e69d85acc5893a40511968ab8a8b714647c58e630b39aac52966b982bbc4c4b348e0229446cef858ef4ec8c53a16b39282c5567fcc45390142d3ab3829234cc3fe630b07f9ce6291ac5eabd))
(k 7 11 0x3bca976c6c46ddaa514e254ef20ea976aac8087b256437683dbb53d5383a93b05256ed85acc3992b1dcef15384bd48489ec6e42ed91899a74a19dea70ba7fac420e715490948686425deed044ade6214d4b0b0b13b65623f0d25a94a42ed41512414ed83c4d562470113621bb43da46a713a2429d5292b485da0e7437fc2d66bd)))
(br 132
(br 94
(br 93
(k 7 11 0x20e495357fccc8f9257fc2c9ea1a9a831cbc54e7aff4b92f3fe62838495354d9523f27a92bfc998133512896295619fe7e2848977c6c49dea9692d496a61ea92cfe362829ac1d011e41fc6f4daa465ac45496e4fea21fe4e998690d4fc329124dd4dff23)
(br 141
(br 88
(k 7 10 0x1439aa5c1ff5339cc492c8c86a7a92bcc57a0e4f53f4343b8eb493bc44ea23bceb354baac0cf530731fd5398cd51223c7f91b2c2250e495362251e13f4d52a65a24e626c9509532ea2893f88993683cd4a4ab70d2933d27ea4bd52ec3)
(k 7 11 0x4d51291c2c4d91225e7aa712a1de7513685a2d122ac9b54bb44f4f5539533d432cab22d1335858ab29c3bd5622c33d4d17067a9bbd368908f25d969976cc485848d36ed4c9654d49a88b76a143b53d8589ea9ccb4d9cd12085a2d3631a252e12365a247aa7aa70ab44bb5532113a32d4e0ef9aa5d23858918ef4bb2c4b93625c8b54b0ddaa1))
(k 7 14 0x7f03fe6a4d61b010ff4dbb64608f9ac04ed3be2632e3e48455c7cff858599014dc8e7e9725e26b018b88926a76c1cb3899251672185abc8388f25c9a9da8b61842e62919fc54e4648d0b3bd3a9765844d5e890ff8f8a9909219aa5d57330a12250b3d8ed25c509127688958a3d860fe8b054ce70b2c44cbb66291a3c9aa16769212853a48e1a976589187b44c347999691a742266a4ec2d6727)))
(br 118
(br 93
(k 6 11 0x918a1cfe367f9ec42d56971318da2c1fe872664648c505359fc6e0ea927e9785fac4871529991c348d9334bbbc4850d07354cfe46b3)
(br 101
(k 6 9 0xff2ac28d332325c1fe367fa2c224e65192745c5c9aa5e4d44cc6d2e0b12651e3fc9e470d11b518a9c6d364cc55c6c4592746d475b448a310e51cce2a4f50b4cc8daad2eef146b3)
(k 7 10 0x7b2642a4ea4c5331b08da594b91a16b304b535a5a669789886953511d636ab06b468a94ca16bf12e4d96626d5243855d2c77845d7e1b278984591f3fd56a914628cd63fd16ef999712ac45838dc4ea1fd0e55cfc3f93f5489f95c7f4ac8449d418f88b3787722d1e4fc8b3fc3636c3)))
(br 130
(k 5 7 0x10b2160fec38ac5c8f97624f1579855c562623e8aaee16ef1138a97649e16b3)
(br 88
(k 7 11 0x11555897a476d11af518655cf6361fe89d7c61976871fe752268daae6aa9046e22a99e89ec6d118a8cb96a6b170a330c89aac9d036cd5465dc6e2aef107a08a315356d87079a893a36890ef32e6b158991b22626e5e2a637472dde60a3a59368db0c11ea951b2c4392a21c753baee470d)
(k 7 11 0x1311867f29c5997f0b2167993314693a668911e399566b10d3fd127f618ab12e57acd73011214e8598b790a7449d6677c0448d663fd239084bccddebb9692325d1b22652ca925e47010808eaa991aee1a9913d3d61630ccb3bc85cdc99a16ab13e13e54cf62e77c6e2a4b43fe5aa92cc8dbbd7711)))))
(k 6 11 0x414ef02de571113388aa63e859deab04dbb6564cd0b45967290ab88927828f50a3528a376c1d5277c6c40480d654a48ca914a7118691768a326c8da1c43d64ed24618e4e953bd630d)))))
(br 93
(br 94
(br 126
(br 80
(br 141
(k 5 7 0x1414d4909ea44996970c3b299629d12a512e458fe254ef07)
(k 7 10 0x2168f99c4be1e8b12e42d6709045a13338786119e3eab0839a483c7483bd4ce20e69474f5458f920695a6ab313958d86a7a67072aca4618ed30cce4ad0324a95c2d3345a1212e495334199c4cd2f092428c86792a2ea61fc4b91267125349077a9338ea2d0930bfc828aa8e883c2d0623af921307999271ff0b1da37cad661fe8b29c6f496069d))
(br 64
(br 141
(k 6 10 0x56b3c194958386567861a54a74b97467a0647c4854b2f26acf61c34679cc4d99e5292ecb1964c90353898a6b5326b4384898d5452c666654c77c0ca9a5677ccc57a1e77d0c5288b32aa68289)
(br 132
(k 5 7 0x47c83a33330ff54e620e629907536794349d670b)
(br 78
(k 6 9 0x1214951d153216b34ae1e8188383d0450d2b40c67cceca3b533aa8b333e4b1923e475538584b8deb395a0705)
(k 7 10 0x186951869b29c82a828ca1a41652991122acb320eed4a8b32252e0cf859058fd4cff4c876a5494a66c6672c659a1e3fca9ca65614f93a1f0181838c3c90bfccf41e662a70f2aa4952bb4bfc1956641b3e168b15387a0e4cd2995899a2d2b107530ce4a68695a4eb38588c9352a74190a2493c0483ca606af))))
(br 56
(br 78
(k 6 9 0x166ed16681a9c7693217ccf4599499aac2568ca4af98192723b2b599bc4ed4351d4185892be5078188cbe48cb3c2bc1e66232f933c7cc0cde83)
(k 7 11 0x14129c598ca951ea378ca990de4292a538554c8f5548a0a0255106af52c341bd1253898b3ced065a0a255222476913410fe512a22a6826552c6c46d5119d4a3b498a2d5226420ccea51067c88998aa6a62549929ca930bfc54823f2b2f9ccf941d2a15e7fa2c8da9d123b4a730d4aab))
(br 84
(k 6 10 0x86be430c1c22636a50cf294cb4d94e1048fbe50741899a0c679fe116cf8db2ca744c840617fa6c99a168b3a9331446511622ea630bfcab44cc42ad0a4d51d4c4ca26aa09954b01)
(br 76
(k 7 10 0x7322444c843291301129988b4a76422626513a8980c9c41d0b12b1b90a02cf0953d506414e68d8971ea834e89da0249683593d61a3d5550514aa0a92d445992e1cc894188928cc5fe2dc779f2599315b9cc40541acc34ca61)
(k 7 13 0x52c6cab0a739933213537f957311365293a2aa8c8caff274a0a6651282276672d4589d42c2aca29513acb8491b40c85a068dd0d4f211de5992a505094d896ccc3786f5bd053a2544cd2ab73bd5650c8189d46e8705539842bcca40e1a1de29606654e94b50d531358fccd5701))))))
(br 132
(br 153
(k 7 10 0x8ea5a7aa648e91b9a9eaa11fe255da2a5ea46c55a54459063fcfea19ac1c9f8ff275de0955baac77a765a11b31953537a8a91522a4ef50c6c2860eff20eab9aa247790b464efb293f1feef8e8ef968ef464978499f9df1b15a83942ff0aa3fcc6ab9a89fcd49aaac9d7aa5c9a877a64a90a91566aa18d877a24a10aa77a0d3acf)
(br 135
(k 6 10 0x2cc4f5124159e41482d64eda1c6c5988dcc4b3a18b312540b3ea70b0f5a4a7e4b5257f92d4942dd3af5a9825499289272a4f3494b4408ee5b953415461b23)
(br 144
(k 7 13 0x9799e19e9b125216329a98c67aa6a64649b14ea9618a3bb483a7f35a1c6c9a8ff9899e33cff59c2c9291b3fe6b0319e25b4f7f91b27426d2a32bb42756f2d09d25e9fa153614e41cfc75548955bc36ca20f1b29e83bfe6a3b4cf27e67a75eb23)
(k 6 9 0x10b1ff031ea4bc7912a4e880cbd365ba061a2749fa6dff2314b4fe4616741e969fc8dfe14e810a24a8654bac48193f91a84a9099569365389fd0c514ab0e367f))))
(br 129
(br 78
(k 6 10 0x13914a282a5a8c3c5054b210b15050187869908852548ca0e8399cb414f39ab92b49d2d87c141ec37a527facc90be4aba5aa8937233490f48cf9ac820632a720c3794e419c437a6d4b25)
(br 84
(k 6 7 0x46c53bfd0115e29e3629ea54c5ff211de224f94d5ff2d26aa08a0a0c3fa664651e0e13650507514854b0d)
(k 7 10 0x49492c6c58a0a294196a29b92bfc41cfa29c8da6eb2159a89c50152c340b1ac9fc16691d46b30f8685452ab17f8833bc3be0a92a641fe465b8b77fa54f32d12a2961a2ccf927aa592898a362647ca849b7fc942bd362254e4a51b3fd4246c4d8a19ebfd4b353689b10757c6c3e838d3c9ed054b0d10b5464a1478c912a59a84cd0692a94a79ebfd0b21)))
(br 84
(k 7 9 0x7c9553124699c747c9ff2d1337f8ff8e8a8c8e1a12bacbe4cf76a147c91b9191b8e84c94f238692d76d549193a8d9fe283238689b14c9ca1a8c92350e428376a942ad1ba184fea3191f339486a63e51d0a58d9ff31999333b476c6c9d11b76c8646f5)
(br 78
(k 7 13 0xed494958eda1c1483a0a2dc7ad0cc2041d0d4aed3d4e34112747559828ef3fe4a1748d9bc7b2ddeaa12b2b1038d5465769232964a42d2782c043e6da2ddea43499bd505ac9253e4f52361bd5992a4f05a182835791c3493c145290b59a4682c9603510f9294f520ea642d6648e020de4cbd4929237abb6872106f3b6862b32b598419c4ef2de6625e472d)
(br 144
(k 7 11 0xa720ea187d86a5a4adda951fe8688dd0ddaa5052d4dff2511ba9a462ae86f511b50e3a3fc9ea362473d7fbb54a48d513b51b7a885bfc102a58589fa369b7fd4e4a6d2362470186865d3c296a7257f829616ab43425f5191bfca1c6dda85)
(k 7 10 0x77a170540424b7da1925a9aac77a4a76853d0e0b1b10b98962a890580bfc2a32ba992b59c34264b11c44aeb2b31364cc8e1a1631910659d45fe3bca19c556246ad2ac7facc568e23fd669910d2ad6e768b73b4ffa88ff98a54f32d)))))))
(br 86
(br 126
(br 134
(k 6 8 0x7c94a04acadea614cd046193252a448d92b7c833e36c34266a1f4839278aa449d0caaf9484acac8384952c6e8281)
(br 68
(k 6 9 0x3fd1b1672b063559fef9153156275ff337c8ff20a41652818197c28a364e9021324585f49cad56951197c92946e06a714a29e99a1281b09054d44e967295092b11657ca4ff21eab15652c6e82ef)
(br 156
(k 7 10 0x22aa122a9177c142888ca2a917786f14552ed0852889d3fc3d916ab4888b23ec350be427a48a2dfe5ca9483a2a24f495984593a4569253ccdf24545993a4a55f0f14a82d24b99588ea153541495c55de295054548aca60681)
(br 167
(k 7 10 0xef50c7495bb4f90612452a245df29099308610eaa99888fa32f93b529489350ea52d244ce3aef50bfc26aed10f96be5223b4a920e87be50398ae43be3a504b6144655c90b47d0f1f319a98a111d464ce84995fe81)
(k 7 10 0x7696c6502fa4ceaa11de95aac9a9490bf355092ba0bfc4d522b910722aef22a8cbe6662ce1645606141475de57d8433bfe56812821334e92b4cdfef92668dbbd421f3194b476cd52226b0b40c8a8f98cccc416c2a09152951da48a5455de5ccac67a0626acf77c6d0365)))))
(br 138
(k 7 12 0x77c2c95c1429e4633e66f91f282c0c186ef958ef85aac1e4488f2cf768cf618ed5992b1da618b753c8df210b2de924accc2567ec3102a7818912752b40ca7a670b77ca427f236192776927528819de8b206a712245b0c95a4649e16ed1494d64709408ef0a391a0677b0c8c92248d3aed425630d1053d5862044d502ed2c61a30d1d4440f2879f99eed5484ac24a7222c38181d612a340ddf1b)
(br 132
(k 7 11 0xea8933c7facc67a162049733e66ef0ef103238e8819a825d0733e6b1b2aa9a92d4ac8d630d19e2924ac8d66254506aa4ac8e1a07599a5cb31428db3dde41ccf42c67c8c439562a4ef67c6e6aed1235987689558c8e1af51de27f19173270899fc6e0705)
(k 7 11 0xf98cbb505166498f93b6470d1ea82885a05da25705778a11fef5414ed7c9190ed58bbc5ccae1b3916648df219e33cb34cd763a0cf42d942e50d3ad55da3e443526ed262997aaa45ca1a7f8f54142dd163d532f9a9858a74ff59905434ef8d84356341141869f27aa66461523fdf2f599cb4253354085ccb6222149d07f5ccb5621732d4c94a1de46d4e49d1b61ce45b8b917279276821f2b961cb60b03))))
(br 92
(br 126
(br 82
(k 6 11 0x1db2720b1f0549df018f92b4860e2772181a0a67242486fa48428caed22073550d44a8a7a76a0a40d431b20290a0a9d)
(br 74
(k 7 10 0x9ac24ed30c8491d40d1b6191b76d8426566679037cd3c4248db0ced9888dcd51d414ed678c33b5f27723a94a0a7c8f955905156f961819cc2f926250ca5514c8c321ef921eb32168dcc5db2b13599a124a484c75054c9051550920b1b618f9237350a112d7fd84ba39caddb07)
(k 7 11 0x82bbc4c8ef768242654cacc81be64a3bc24c9948acc92be60a9d099b3d075592530d0932942132b3156679014c532ef8e93119e4249998bbc40932b382882c7d21152499562ad86207214ccb495a660a14ca0f219eabc30c9981a3e8792b86d44679214ca75f285)))
(br 118
(k 7 11 0x7c96624459a55df2d2563e4e209959a0b2b859054b5de9d21a9695d4b52a4448892b86d444fe033952aa4549de4153a1dc24c912860e1433567aa44d64685acc5999eef3a84b966ef0ef3d92e771528691b9ac1d2b09)
(k 7 9 0x3bc8dd067b212a442e429d1255890b25a90bbd323e50b282a93bcea2a461963032064fd8616323849dc618a94d613074a8a0bbc20c4ea366fa0aa4a091b90952153414e8549df4129cf30352c345992b968a0cac95c2cef4e8a3cb44994a4ca1677a76061274ec0c3b89923eb14ebbe1305)))
(br 138
(br 78
(k 7 11 0x3e4ef10b43e52b329e4f53babc0c20df281894a0ddf331264cd5224d2328e1a1c45494f36a66672dc2dc9ea381867c2d0512681a6651ca5de7d1033be3648e1b091064ec51c8e1a48df2958a320d05599deed)
(k 7 10 0x54a947c840e36c34acb430e366d11b4a5ea8291b5491b8192946dde7d25a40d5e26c65087244caa59288db3c33e5a41e369512354bd58624e9584c342670742d2b549de14627ea343c8c4a8865790f51cee1a1521eb272a52b3f3be36ed))
(br 132
(k 6 9 0x4b442d669d2364e966f512a9a8ff46d358384ac6dde0877fc8d66ed24e12a97095a08959ac1ccf8d8a926a8526a504439335142bb4a09324399e9d0b728296c1cfe49d5187a56470d)
(br 129
(k 6 8 0xfa2dd232d14107d9dc650a21c6f30c61d4552a524a8c899133654a65a4947d10f37a96829d11b1070d428ff4365a264a88a19bd661bd4a7cc953b05)
(br 118
(k 7 10 0x434ef2cc779f43b9f27790d59a147f9438d855a15f259cb48692a4354a7a8ff2a95e294958d895246f52ad1b96aa48c87cc6459c9424e5691c36a24347c966779948696677c6459c167225c7aaa44ed237abe420d3282ace5a9d)
(k 7 9 0x7d4b47c893a166f599de9d0ff42966215f21263ecb44c8deb309996be53a2748887d8cd749189d13a997ccb552f5059cad1b428a896e9115142bd65a2363ea94f5548969f43e5074986f59cac3bd471b0a5a8c8d3b0d))))))))
(br 126
(br 84
(br 94
(br 97
(k 5 9 0x13340c3d52f1b26628f1d0e33509ac251d3ad9636cf045c1c45a966622e07011169593529636ed)
(k 7 10 0x97224a547c9a92152bb429e3626acf21e8dcc4e62630f4189a94152c5c44c2452bb44d5558388998ccd570b117808a70a7cd6630b06552a630145c0c8494e29453cc43d53584a5e161172714b0f80823ce64b9175314f436788322c8ea6a7aa5c2ad12217553a9eb3114ef908b4493aa50e64d4a54b9191cd1e1bc814d4a545b3e66cb))
(k 7 13 0x8591b51893c2d66bf1da11d45bb5fe40e1a0be8129ccf10e4d5413a99eed8db0c49a024e99e404814292a29c24ccacf20651986ad083c5d2642d0346d4e42d1b678cb083c5cb357c2d0380a366a29c59a7427b0f65b3df227a931565988bcf59622f3346d86cf274999358b91761c054a46c57a368d166618b355a029682ad5f0b0cf559871b9aa5480a7a9ca95dab9))
(br 87
(br 94
(k 7 11 0x40912ed2cc22ca1a6acf3989711744d6c40b3c459da99c1d06081a1c952b4a41e45190935294e21448d808671168525c959cd035703da04a54c901225172759c2c1be4a9985cca54e112a503dae69e29e86b385883ced0b27e1954a2951283a2c4091245d2546a6e0303)
(k 7 11 0x42c8aa16b314a0be9149c0c0f72740b3c2149f20e95678a71024aa0e4fbb5460738b93e0e7354ab3c2569527c4a88142a0b1783a4e164149941c53be442e0a8392b7ca4e06264a709740d272b041d268521e93a760a09d39c5c33e6b092ae81a9d1a25485415324951776c2d66b9))
(k 7 10 0x33d3e234a524e06bf0a74e50229d397c8a1205de8680eaa8cd59f0d8d9151028da9e06c314e29602097255571f3bdda2050521e99be445e0248432c5d3aa524e3e63e24e99a962eed6589e95aa726a45d4b0120a0ca50c95057c9214054a9d818992b41953252a7413f078b8a177bb636b9)))
(br 129
(br 84
(k 7 10 0x8dae49dc045cc2c529475448dc240ca7fa8a9586b122e425174cd3a2cc3f9027c87f42e228b5683fc6c9195f9ac34868a71fe3629c7f4092b0ff1b8883fa2df2ad61c5425d1630c9b588a090f7ca2ca3a469b8092310ab12824b94a27a96a829b91c049194b0b8684db0c46cb6485334591921248e433d4da9c619174853641d170109f2fe622027d29c3fcea91c253624280a9453e433145c2e6abd)
(br 94
(k 7 11 0x2053316652c2cb112586c049ba1a5c9632d14e1fc85c3e0a20c87acc7ca6e4a43c3fa1f0510f5987152c96a240441cf958a027f43d3396a74588a896335859358089ac1cfe2168b99c245282161a89b4835a16b320e8b21a9b808a1a8f0b2a6a507b26e8e92897224b99a87b46c53e170d52da4f953884a5b472944dc1c26cb792be53b21)
(k 6 10 0x1266d1f224c42d27338aa7449a941232949a16048cd5113fa2ca513740a4e2aad03dcfd072ce1a0b34254e4ecf4575222cd3b290a74249d59c2e0ab9)))
(br 94
(br 121
(k 7 10 0x3bcf54863699a9c5466a4d49ac852e2429d59c2c8688b2dd0d0895bcb52a2270d2e66a09b4eace4b011272373f829277aa4ab124a3d52590846a172511b355c82dcbd13868814849aa4a9b12153a2e36cf)
(k 7 10 0x2b6838c6ed33c41c8958887a25db430b12752e44ccc4d5124d60e4d50126aed59c4c4853326c7a9214cd2776a6a8b4b84867a92a6b5367935125809b50f4840cf25ab925908a1921494cf5387a05670b))
(k 7 10 0x3b4b315b46e2af313759c2c3d5528584cd2d7aaa48dc35e6b11051033589935859171468995326e164fc144fbd446de70d58b3c8d89579833d0b8ebcd5a1e623566cf09aa7d9e59c2e0a26ab320eab12e0c3358388d6789d1b49ac1d471b1de59c2ddab9))))))
(br 98
(br 126
(br 84
(br 144
(br 101
(br 82
(k 6 11 0x791869d0933c91f96d2ca085eae48faacf233cab9693b475414eccc41926bb09367bac23e9727ca661c6c4cd7a1035346e2e13a40ccc61c6d9e8b)
(k 7 12 0x46c45c548d916cf2364ce0e47dd6116b51727967822e664dd4351e36cf88875a744fc6e3a810812ac9399845c98b3d2655ccc49bacf224c4ce0e8ba0516f923698a0e47dd645d296792741c45c5c22d9f1b47c2668fa048f9bd2e459e493a0e8b93b8f879276668d95330c98a3283ccd165dac8c346c4ce0e8da2c47cc314b8f9bd2e10798b3d1679a39febd))
(br 51
(br 97
(k 6 8 0x3bc83aec939075dbec157438b92b7f88b1febb1feab83ccc4d929958b94a60f031fe7690733ce64fcf54c494c1cbe252b2cfc22ceecfa4888a85731b)
(br 85
(k 6 10 0x7cc7c2e6b30714183cac4051f52a2a67a6250d534ce0f0b20e455075790724e7e4fd9efb0be26cc63fca1b3d6a1fe444ed8fa5c8ec1c8889576b3ce71b)
(k 7 10 0x296a63ee064cccf19f0342d7e8b1178584a9d494891a9972cf7da4c85a3617e7fa945f9fe9981a6c8395313641bfdf24c4a9a528dd64ed13641bfd7a23a812025cc1c77be44ccc52620c20d0277a748b93345e76b912620e6681bfc14c8b44c6d4abb)))
(br 76
(br 141
(k 7 10 0x19e529fc3a91f2fa5c8394a18d0ebb05318c99a8e51e968f97d2eab0a9986754ecfe9b0ca5592e2ec41e96ab2f83b536cf15653bac53a5cea730a397e0e2fdd617c9f3bd2e17cef5287794c4b95673296aba8f0320ec326d9e8b)
(k 7 11 0x1f2ab1f67f0f98f9fe858791269d7d92d05f39a7485a968f9e556970fb6190b3ed07499074dc0c13c7f5287f17e0e21c38a0cf90e7074eaec4d92641d56126651534da04a9939a185f83aac838afab32913753ba9cca0a0f0d3c8ab20c83a4ca9899d64a0d1ece7c9cd3aeb1278590d54dd60bf7c99f0319f0bab8f930c4cd9efb2a6eb979015b53d21642e830d2564ce9e9eca60e8b))
(br 66
(br 94
(k 6 8 0x53bac2bdf6ab10ebb1f646dda53a6c40eae3eceb9788151e0e19ea728e51d33ac9da718da2c4d8831765f4e8a78d90746d16c3)
(k 7 9 0x49aac679871b186ff18640cc38a89330e0e24dd6810aac6d864cdf6204ab8a9031170b11647c8b61c6c8d95e2049fc6d16fb67c444e95e33c4ed0c45c1e062ac5555d2e65e937584ed0c5d9170761be4559861fec37c8204ab57bed9e07949a044fcafa1aadd62acc309e57bac3ed1614c77559864db3e36ed))
(br 141
(k 7 12 0x53af41f7113b59e28f0717eeb099d65f676b3d7a8b20e1fc8752aec4b88909e8723aa085d8894a76a5c8b298ff20451cff8ea5225ccf889db6116a76c7cc622caa9297d8eb41e82811167daf495ac2ed39aac12aab398fe19f113b50e1ea839298f97c76902a11d52e41c83b3d16c3)
(br 97
(k 6 11 0x97a0f2b0ff4a4f9959f623e97559e49f99e5e88ba3b434ad2d5054a7c8931f655a5e0e9d25e4cc37cae0e8b)
(br 117
(k 6 10 0x2ac49ca450853cfc2eabe3a4acb6c1e828109397a86f908337916988a725e83a2d024cca720e8ba3af43c8838b85793b1d0f3597d9074dd0da0a94458732acf2ed)
(k 7 11 0x10799a869712bab97e67a0e8b1073e916af0ed4b9164ac3ad0d0757a4c95a0e8b94e2f4cf41d17030812955e2952e41c769de4bd0740b3d1610739abc9fb3c4b88183ccd5615eef2228ea5c459434cd5e530cf4b95f2f08ea2d030749bec4bd024bd7a989317c8930fe818390710621d7255a1aa596883a04419f283af441a953a204bd2d29690da0a94f91335585149c1d5ebb))))))))
(br 95
(br 124
(k 5 6 0x1da73116c3256f325620e4e8fbac9e8c394a6303)
(br 136
(k 7 9 0x49c99886a965abb2668b22a52abc1ccab30df626cab79cfc9f90b4593261847a2d9e0ce9b1febb30d4b0319e3ed17528679fd320fe4d90ea55d881b3d16116524a7331f623b3f999cc51e568b84ccc67ef355843a141f50f1510d4390d56d16cf295871b)
(k 7 11 0x46dd68723c8b14a612847f94a911e622e06282a5122a0a64ed75cdc79a0627ea53b5d68320e7587da0675a647d886a65d747949334fc30e97038e8819f64a541759bc57867bed0b45841a74af25e83a2dd7475e861cb44e95647c742ecab99987415284fd56fb42c1571d9fbaddb01)))
(br 74
(br 136
(k 7 12 0x9888581aec24e070b039a1c996191f215571b236cb126475564c443b0cab368508af28a4cc32adf24b88b30d491874127b2d52cac26633e3687618cf5585599c555871b8f855cfd1b19e8b799dc19683528fb22d260b58dc7c57a3685116f355a2487a0643d163fc2ae570f1ff039688ba56ab5788b0cf39956fb14a14533030ab57bce7e0b61750ec30ea2beb2ab2649fa5e2250d32e5aa0a96369b)
(k 7 10 0x76a845591d196c352cc413683aad0d528973ad071d683a66520baab30c679d69927e758eb12981b3e969311e2e88fa7a963a33d073ac8fa0e85cb430c3bbedde9fc75db012aa1daab256a5b0e522ac61ca465cf54224ea5bbc95c3d0745430e5679c36823cceb07f9cd32ab12b39b0c1876d87b2c55833e1ecb378bb4c99c9f903a5819ecb30cdf2987861cacf386a2e62f9))
(br 67
(br 136
(k 7 11 0x13333bee7e9702e67b2b61c3c7da163ec978e6c327e87aae661573379a2c8f93122c959f2679e899be48b4b65ebb2869b84d8e2c32ae7e1de9f8538faac1ea979fb0cbe09b67cdc5584db3c67dfc7aa1b5b6184db3de73f458bb04dd6e624c5174ad0da088f93697136cfa4b0e5e33c9b2ec2f8e63bd152633f29aac46425cbb559f8cf878556b65f4585d50b0e7b1b)
(br 124
(k 6 8 0x20487d05312822063298ccc8ba3e8ca0e3bcb952e56c311945bcc4cc9fbb63e3cc8f0a64788cd654b79a062eeb)
(k 7 11 0x61af442cfb49850c6c3b4e29755886a5c95c3c4addb1b61977290bb3ad1b5291b3ae521d717768758eb5084caec8db0e63291d63ad42ed0fb4351b618835d8932edd74197822e66fb11799aec1762e2ac20d0276a9e7eeb12225e9bd053b8688b1029b2ac2e9dac39fc6eb31922e4b5da2671545e8221f312167da5c85a1ecf0f39fbae52454f31199fbec43d19a99158ba1abb3ae5f01)))
(br 60
(br 128
(k 6 10 0x4c443d174d98643cef55a94458f39f93181c744d89cc5d2655986ed0659865f988cb196ab1867da652e4fdd61866591649936a767ca433d1625c57a94cf7d81c6528b61857a4dd72f)
(br 124
(k 7 11 0x9ea849b91d126559871f26e77997179c8ef32c7d26f1d94899a2eeb22e45e66cb05d32e2ec39ed848ca0e959331864ad334994aa5c3d9613657c6457c35e643424e5f1975d04959164d90d79919435d647c24ec6a5c3d9621f2b32c87d2d8731)
(k 7 10 0x12e33ceb41d7147a0441cfb1d6ed5598612f4b5ea84539862acc38e8ab038a5e3ac3528ab29cc35ecc4988cb2847591b618eb5399731948a17691b3ec9894acb3ae82025d732b46d8675cc479852a75862929375d065f19)))
(k 7 11 0x33c67a6c4593a22c979f95e931363e4a1578bd22480a9450be480b3d16f315e233414c5014d93f202a0a748cabd26eb09b22e8226c8b8088b9894a3e49b22d321bc4ae52670ef1114c5732b33d8ca0a029d222af49aec1431b2569f99e9d398674d92b2ec7f91733d726749838cfc476029d07188c6d2e465114348cc6d16c3))))))
(br 124
(br 93
(br 78
(k 7 11 0x119207171de28a33332561071941e67410bf8ca0a389052572f17e8ba08591c495c76429909521ea24650590ae44758643499c1c3fe0e4be2e28649db61f2ba0895a062bc41cbe666b13220cce878c91728292a3a164770ef1d49cac92c0e0a81020e0a6f338459a4ba40cf629cff5592b40d335b82ec148b88ecae0a8b4981ee5617e0e9511f3dc1586a1)
(br 87
(k 5 8 0x43441e66ab13355a849784aa4e564bc42a5495a3283c86664952981a04254859990525526b9)
(br 69
(k 6 10 0x52895cbccb378ff1720a438e28cc3c4c8ad4092b254bf485432920a4388289390cadde5faac0e30f2fe570d)
(br 168
(k 7 13 0x87095b0d0e9320a43a9433a542948f9feab9983290686a944397eab8ba2420b1f2fc98d4c52c343590e5fbfcc221d0a45d1f4a4414bf266958faac41e66524710e6959585fcae06ff338868e69523e45c7f95639c7d0d4a97f6312a5f9c4869fe872aa64225562ad4a4c855a2ea512b90a5e993588529c992950e19d2ab9)
(br 177
(k 7 12 0x11747c9526434882a1106a51314c8ed30d43291114c8309a5424451913b9ea832152bfc7f8286731720a5f92a998faac4c986264ff558329432146498a7b0552ae42ae2e2ac82a95021da9520aa55c8948618ca1b4123217f2b86cc412a5195a5f114c888a65332525cc5c4c9860ab2e65749505398bc1439873618ab1ccc2952fd4255)
(k 6 9 0x24255933243037fa64266ff308bf3887fcc495a669d956a590a844a8952d8953886d1850e2aca11fe4652b2671fa9a96428112a7f892c1443c654a1c5421860df1999a949da86a7a6642b9))))))
(br 87
(k 7 12 0x20a8114758e525ad4f29c6f82cac479420f3374849b89395c15028b26e8887b23cb7409429b102558ab31840cf442ae440b3d0645490a14b925e1e50a81499212e4a1082d255954e4a5449bc145bc86328181bac546568692b45c8cc9e82889115c84aeaa26caba0a544952b8a92b2825594b3d8b8a78c852cae1a79125978a0c6525938a75065705408b927493a2e99aad42f3)
(k 7 13 0x9567aac252a72e59f030b9338a1aacf31f1518c87317f192830d27aa8c56561262dcbf2e8e7250bf95c5454c57cd7335b99e20d7f194364e29d25157338f85594e831415454e47d56f30b99ea822ea1a938b84fd4e102a76797f1924227eb733d0227eb717abf50c96069d)))
(br 92
(br 93
(br 74
(k 7 12 0x75a0eaf1daa12221431b274f6c32562d495b0e3e7791f2670745c4152916b118fcacce2631142aac19c559580a2438cf2b40d6b31449d65450103b95cc41ec735a85f50c860e992628883db0e361fc2a9ec41b2e5a3bc41642546232b45c8320a88c0ccea5)
(k 7 11 0xa8c445595e1fcaf49c1c176c6579da82bac378ce30cfe4190ea516a57825d6a818889090f5146d32236c322e619dd4b0d14a14e4a51d5095e811317fa647fa96420ce1546752895ddceb4c5328182c0c98a220c649a5ca52c68dcc65e20498a644c8ca5093b96a964228491099b194b1111f52c843b9129085a9db6340cc60aef))
(br 87
(br 94
(k 5 7 0x5589775a0475a44559e71912b0127e10b596784bbed560a7819ec44a0dd721)
(k 7 13 0x33c3c9178589740df69316a11e338792ec5cb5b0aac4192e16f2181bac4990d978894abcc16a814052a2ad0790c744a825526fb3cc4ccfb908f34aaae7e24281a040bafb90a7c225f69567c4455881759deed1110df214a87d9e7111f685c853e10790c2c4fccf4193f49bec49829e567da4e7e13f94bed9f0309790892a572146606eb0fb7787b33ceb81bcd0305))
(br 90
(br 97
(k 6 8 0x50a04878ed10b118da5446e0646c8dc0d9e40e0e8f0814c898a0e444ef0778dc859e734aaac21d02206224160646d1d11f8d88fc84bb1111195a43051114c63696bb52a97)
(k 7 11 0x9ec0e229f21a40d1753bac434ef4bb2c888f344475c5d020f32431b4c9cc445218da5dde1218da04889324fd3308ed0d3390c6d02974f84a511103218da5ceb08dd1e42267218e88fa065225731405da266cf1f73f889cc80a2275bcd2aab))
(k 6 9 0x7687b5e8829cd32b710540a9c20290c0d4a2dc2de4295828730739487314739cae42a75ea74414a590853933298682665282b3e062173111fa592b40e0a97ca45392b41c83d6465a96667dc857a97))))
(br 128
(br 76
(k 7 10 0x679cc9719e8b12efb22267bcc6792ec30f616e5fcc45fb3d07459074dc0c275de0cafb869212ac5ea425fa7432a822074f2fe5b0d52842ea6bd3bc2fe530321653cbf81c366240e0ebb0ab4593705d4b9232913f94aa6731062dce69d5e84756a950fe67c848e824431d5d16b594afe0611f5596e7727e4a63e9b21649cbb08b5bc0e52a0afe1aeb)
(br 72
(k 7 12 0x177171175d9d70d09f8c9de26e4e9e519818bb8b83499485a2f412067992740cf3759e61b5910d7d90e15f594a90d5fc442bcbb8b8b51d73790bb41d681a74afaa8af254872fe824841ec75add369509d5da1c7d90d75afe922bd2113a75a1e7213abb8caf45788b15e93075c85165f92ab73a85dc5c5dbbdda25481a9c4bad47992e19f2181abc5baed0217ea113abb10d7dabd7b29)
(k 7 10 0x20661a042fdd6bd0952fd7614376c855eab0bb88917485da12abb5ed4c79a063ed035790323abd75cdc45d862965fb0e062ad5e20f2120e95126bf5d88b27e2dc972ee5e2ec9d0de8b9097ebd2425fc0dd729)))
(br 136
(br 76
(br 93
(k 7 11 0x10b1272b23e25e5f1b0ab20d4b1720a4353d4154a98c0c2fe060fe2fa36a59085a9f627cbc81afe1a8b11b126ff2ae568684dc6c2fe36126677fcac95a371f25b0d5293d4bc8faac8fca4ff1368fc6c85a370d1370398a544a4ff2ad12528ff25b534b895d8df6435294f60652490d0c5286b2566250d034bcf636ef)
(k 7 11 0xab254ef21a4d87b236cf619fc23695559864149530c9b13e242897788d9e6894aaae7e21a77b0c47d2aab679cc30c4abccf627efb42c55ccc8292af3448fb4ccc321af367a2c485561f68dc35869707b25d861ec9720a2365f5fcc4525310d33d8d9592fe1acf4583da553703))
(k 7 12 0x3da544d8799a5169f0459a52a23c8710e90a2c9740b0c20df624222e0a9f11745a96063bd2b2fc95799152fc27cef22d13211e69555abc58d1b7787f9de6d1394085aa04ff8182245995d253977d8e0a14b035f91b2ad0345c29656590b28f91f988b748ca52a3fc931024a4ab2ec547fa723bc8d9568b44a9642bb))
(k 6 12 0x9329c29d17172522dc45a7ea78297f031561e6a54590526e539054190545a960628f054fabc4bcff5e9313fdda3ac0f641916cbb193abd1ff031391fecb528ff98c860a2644cc0d7ebb))))))
(br 117
(br 124
(br 84
(br 101
(k 7 10 0x9724c24c4094a4ca3e2623d154344991f175889b1f643532971f6254b18ba4c13cb18b91d4ca3cab5109ca431343c3282ea4d0247c5e7a1268f8a88b8a5a0c5447d328b84ca5d7a47d4b39869e4266103379cc5d0f9e91945d0f127159785e927290a3ce4e30d2722b4bda8cde2624d370cf9ea06428b)
(k 7 10 0x1392628cd749089bd76325555d94bb48093a0e72917e9da8c744089315e45c4e1a0a149c4d1e21e9ba189ba6c8ba2a27a8ec5d152e89d2be269397ab45f93a8c88b898bf46446529a8c5dea44c45cf289ce480a265fd463a45c5fa642fcca2fe835d141297174392b45d621e54189ce61a4ac7d2b49a887a8a829d16267a3222e272924e45e3eab28e9da5645a2e23f59a0c362af3))
(br 78
(br 121
(k 7 12 0x71135434e2612e45b87139882ade4e0a79e9e5052fe06812265f881c660a2fe1a992a2a082fe4b5917f3524a29d334968e05d57c5d25256a79ed8413d4acfe6b21d4e4f62f5112f4585d8bd05020ad2fe4b4b12b92d1c22473b7881a5725256a715a24cbb1722ec33d22e45d054315)
(k 7 11 0x17a558bf4cc74818e705226918e62e4ba43dea142bd2ac998e84c9ce0b210818ea0aad22a4565247444d17155e87da4c45c4e0a0fb5da045050245c555a05dc654a24e43052ba126b71129592b40aec91afea31d4ccbc1ccce3d96e4ac8f2b42e9554246467cacbf28699a068992b2acbda9ade4325))
(br 138
(k 7 11 0x162ab434cb092a72a194a1a42887a5eb732cf2bb2ba156a52768ba3502434428633ca055a10324e0a3ec49a365281252828b1284c645a3c89a470d266ab5b8a52c497a2e8d049a362e979e44e5425891d3cca4ab246496562a2a094b409e44e51ab18bc35e6af)
(k 7 10 0x23d0d226ab22e43d5621c879e61abb1133199e4f62e7985898cf3163174791744d561e67944cb186abc589723b576156ed9288e8db2914387aac415025c882a0489aae7211355a0449ae64aaf5b8a11321e502a72e43ca525caed9721))))
(br 128
(br 84
(k 7 12 0x27e2536d46642ed12390c748a8872c440a829d116bd9a890a64b58e88ecfc43962a8cd5db0717a2f62a1132fd0222cbb5d23252a748997ebd9a81dd3a4bd13458bfa8cd4a59335fc0c9797f3f8e9130f2990ca4da9c4fc8b9493f8ead48993f58810ceea8a657f4186bcc8693a434bd4591510d45c4c24c8ea653a47440cd517212e84c8a5a0c34f24a55343562cb)
(br 129
(k 7 10 0x52afc485362525ea744dad57e9922a2761a588bf5e87da44b5095a1cb44fd7f25948bd4a44e96a998eadc3b85aa6d2a4b5152d5620c29d13614a5ecdd232513a99136b55fbcc17b212429d4b515999292e44d8a52f49935a764a1625ccd496ca44cc756b07)
(br 94
(k 7 10 0xcb0cb4b95e45c54434aac852d4c92d242af5ca1425c9b2de722fc991164553639ade6e32c9689b1ce42b7948b7136cb15e5fbce1a41cb720eaf5ca442ec8b6588aa4b59117295b91552497a0e65ca525508733cccb1dd075c889c35052fc4bd075d86b5b97f2d28648e5e2dcee21ecb7aa0e5fc85329d)
(k 7 11 0x2529196a3a245da4153ab724a4cc1c6589487d2760a415132272976add222520de7376adcab1969d4ca2c22c7713f5d90f48d6a9b246bf4c89097f530995fc8c2d4949e6a626505458ed414ee22e27395b8911e44886523e9b3cc84b52744161e4e6268b082a3e4e1e505879dd962fc5789b5a98c5f9322ac3dafc9b5acfc5289fa653a7727289a2de70d))))
(br 118
(k 7 10 0x23665a2c23ccb11e65c5d22057aad0b1b2dc46df686b2e42b10975e858a0a0ef05196b186883abd7b3948929157172368388f32c999cc356ab90ab1c60e15140bec9790b47a1aad10b29d0e09939a9d6289c6c89c1e32232fb0679cd4e33d363d51319efb5582ba9c878a73ca6c3b8a19dc9eab4cc6e42a9)
(k 7 10 0x4845052905a95ef386c5e2a042bee0e505970d908236974c89965c857ab10cb3ce1a2f62a2b49914a4ccbc7994a4cafc264f309947b2e1ab18c9352c408b5eccc318e627f0d49bece30710d8d894a676d83a644351d4c86f43d4a25c8b0e243d32264de795e893236a758b2e42a9))))
(br 129
(br 124
(br 84
(k 7 11 0x12924249986cf4ec1cf317ead226205310a194c4e722b42c66f39486223ec90a5448490a751713176b983cf45f88f2fe224a4b91f64a5165d9c4458fe87a760e186bf79907143139c8ff14351e52136c324d3b0790c7430d378986708b95a3e2217e9d4644a52a53cade715)
(br 93
(k 6 8 0x1055b83cc95ff151325b850e3ab7948509324ecf3257f84c99caf5cc843fcbf9095128449afc6192540c155a49495256a1a4b2125692a1e50e43055b8a127b51125528995c8c345c998ec860e9d)
(k 7 9 0x24b5324b3723a45e7a14f3d2fd0579892a3a790f64da84204a13fa1f059ca7458482cdd02252fb5b83da0494adc4d8a136a3e4a4ac998b136cde2224a959fc276561e5173379c543d845ccc26f059cbec95a96a9c956e3ec8ea04b92760f21)))
(br 93
(k 5 8 0x94add1125a5c9295653b0710d2f51d4a56e4d51d132b90b5266872983c84528998884ca760ebf)
(br 90
(k 6 9 0x11d2542751e455e62ddf64b479274f6c317e5b9e62a51d17e23627298385fa445faa622223310f34463acf25a275218ec1d328b252152bf8891a129968f254a3c83a2ab75883f8f70d475329b)
(k 7 11 0x17a58c8c58c54464937d9162c536b721a9681edf64588b89cb5228ac4452a3a26d2a42c8aa6d6242c36a6d7ef30f622a90c5c94a422f53b254d92945c1c8987d9372d5891d11f2d5f890af45297a9d45494cb43fa431d22a969218ea6e0e1871d25a9509930e5ab113661afde6a9))))
(br 93
(br 138
(br 124
(k 7 11 0x21cfb0c33d9f64753d99aac4be2e2864a414677d92710e9294288cad8614e619ec5e94f2f918ab4a450c947fc44949ff2f99ab45392614329619277d9291f63fc4da7542bd91845af45e89ea84c6ff12a4754222c5124d3b29089358894a91f494f2ab99adc5e91a2f55224e1a29d3b3edfecb)
(k 6 8 0x90c44ef2f432d4a0ff90b2d7a2fc56a1e22a91055b843af5963bcbd7f85297acb8693317aff5081571199c1c5eb2d5301))
(br 124
(br 144
(k 5 13 0x48d870702e4ff9ea3a76a167e4ad163c93a990ef0f2a79e8f54e879768f53fd2991adc458f2cb)
(k 7 11 0x49cae1a7915686a1c256999790520b2f256474f282ce56e21a82d0482c04458919cc934c838a5442a1d0561d460e9d2860852b50f5188886a7a7921a9e935434ed1733d43876886945868521a714ad460e14b868f59e9e596252869c43ca1c50a029d21a50a635d132474f226285095a32ff76a649493aad43d465ea9))
(k 7 14 0x32c476369954c84828ab46c8d916999088dc855311083ad53220ea98c91720aef2461732b83a5ea988891aa452adc88a3610d4be569350d1b528f54347ac6e469990bb410f3510abd4860e25c274a913abd43672909114be5aa512a908ed26e5f2341d324b491c350514354cc352a47215b84ec848690d1332d949e4498b9a1c159701)))
(k 7 9 0x19661c75050ef618992a596b1090a651632cab778ab21cb154c44067aa637211ea85c4556257071525bc844ad2a3d55277c4586ed16e4c84b6873133c90c4d56076aa6a70726c89a2d862ad0d0ea435024c90d1372d58aa4559054bbbc89a2d9701)))))
(br 118
(br 90
(br 132
(br 101
(br 119
(k 7 10 0x93a24b342c2857a559314c99e224cf09ea66624c53d679cea6594428ab264e689a18284dab12624ba644f51250b3d471b09921d461471713251a266210e5ea84449eab18a8912848e92185a652e1177a9cc14d12a315a9110eb916151a859f33)
(br 134
(k 7 12 0x26aafa5cff4b12e67c9c26c4c9fe9652d2e20f4b26aa5cbd762932f93c8c8388720eb19a93523a91ab327162a0aa76f2a71747a3e1624ca6c47c9c22e2ab725e5e25c45c8b93a659f1b11e67851c7d3644d6eeb)
(br 139
(k 6 9 0xa194e49cb15193c7e8919fa4fa59d71f1d6132b35d9bc1c66244a2a454b7a5f318d9234545ea264e102b175a3c8d88b08f50a04e2405fa28c5ea3c44a027aa2e4ecf)
(br 144
(k 6 12 0x11309b25c93add12236630b0a24e61cd2f53509350b74492f534bc8dbfd2a09997c6cff45cc42ed621eabb4c85dcbcff5ec8c7a8a725d125093545b3c44d1f42d2e3fd76b3)
(k 7 13 0x1d71f3f50b040a8d1367cd441cb12266246d273f418cbb3d50849d4b89ca4ff8092344d2722693a1691a644a92744ac44bd1f48ec222c91bad279ba86922c47e89b2dd333110758a7a21447e96fd2c42eceb318e659a66629510758485a4e1ceca9912782bf66247d132171b9ea8493893cbcd6117273ae262eceb58c042ee464be3693bd6a6bd)))))
(br 117
(br 134
(k 6 8 0x77a5a8c51c7433cb951c5c2a5471f0951c63a15238cfe52296b3172a38b8b328e3f07039aa67a5884d4e2a92e54617a67cd6271b)
(br 139
(k 6 8 0x4acbc87bd41c49597c1c28dfa28d1354b3c0e68da6d32839fabd0c68997620e97a656625e9923c59c1ce60574089ea063efd2a546b9)
(k 7 12 0x83a4641e36b925e8d843d56b9839293f433e5e43e52a3808772ac8b13d5598c3d43b90f0194a3627d72a31722544fae60e2dcfd41ca1cbe027a9ce7ea925e20f29879374a494a3e4de92995f8fd28c18e5e2171f1fb2fa4a6572b31629892a54c7aaa498c6d32156a98383b93247d1b44943310cf1dd3f8fc05fa2530f26e98a7b1b156a9c4d6ebd)))
(br 141
(br 97
(k 7 10 0x33c9ea1e44d9f0715a254a19ea0e27a91a5e8712b297acfc117314a89a9374da3cfd509eabd0a9899135093f4a8a12566250c22d43370bb5b9520f73fa1a55eb210ee899071452a0ee8715a950c6a35c8a32dc9b23c899dc1fcb742a544fd5b318ee839c56228c2c5124aa145867e839c441d0ead15a51b3d530d)
(br 93
(k 7 12 0x19f171fa4c8994aaf4132952f48aaa67ef51524585092a21d72a99f8b106a952e49e946cf8bc1c83848d324596e952e67e2e4b12a4992de5e2b6a327eadc8e1e2e59f0d1469984f57b332629ea652e143314f59eef)
(k 7 11 0x27af50fd5096212a734ccc453a2629dea25c42ac52a254a727a4796eef2c218d0b13448a5a269ebbca924289c3489ab59e20e7321a1ce2e779533d414548a98689777c4d72ab21a2433d77844e423be224861a89113a88ef88913434e2ad54883c5c26662ef13589a0e29e7aa95081fe0f17434ef1de868479d43ba25564f47b4fc9c1c61a77a5c4447555aa572a3)))
(br 133
(k 5 7 0x7348c44898a25fa25d72ab11150e628aa46bb1435d8af2ec96a3f0f7e87b43e22b3)
(br 137
(k 7 9 0x3bc33e0f4b20f0f21e4b845666ad4450745b0cab83ac35119392124f0d3d91549c47a1aa94583dae44e97307a5a8c224b356833e2f33172568a4bbd122b59f2788896a674919e8788b99cd499c5e0eab)
(br 145
(k 7 11 0x8697254a8c51a1e9b1365689a952cf2e5462a44a8e29d4342bd1ab983d2c2a454966ada5854a8d0f4db0c2cca95190f13f43d66ada18b31532f4a9152b34cc045054958552282a956854d25330d978f588867ae459e53352525cc5c12a7316465141549c6c62c4b916271262990e64bceea9a5c360ebb)
(k 6 10 0x2ac8b107458fd2027aa8c3bc1d56a9083c05fabd08933d461125ca8cd6224cf45bbc7a8bd0a37ea5eef4b8b93d450972ef6784f573114552919f352f4254a32e65e2e4fe0cd7e1c4b967c5e0ebb)))))))
(br 117
(br 128
(br 134
(k 5 6 0x28d528f851cfe4f110ada8e1e0e2a39382a89b3ca8e3f39)
(k 7 11 0x20e1fa9d51ae49ca0e475fa16e83aac8b22247dfa27cab838bf5b9cc7a956474f594972a39faa4133298789944454a5a4b653072168fbf57e26b1f6590f47c659fb355cacc32cb723efd449322870f44c8fa27070ac92a892a63efd558b705f98c524c2b38fbf66e25f0f48c32c99a889996c4ea64fc97a26b723ecb27254c1c3ba7e2b2a59dc6159bf652bd))
(br 136
(br 134
(k 6 10 0xcf54cf41cd2320eb30a7b0a468fa8d525bcfc82962414b1399055991727f1b1531f51ce428e728f844ce56327)
(k 7 11 0x292a12643ca525889390a4a57663176734ca54569ea4d8f5938a17ec5c989561fa7aa6652b308da86aa254892368ea867a3f447a844c96e479568ea54ada484a67ebf7aaa42352e3f44ca0a734f87349c27e5628e3efd8b855a3c4fdf683a3ea35491327296c1c469527ecac146fd9fc7d66b9))
(k 7 10 0x899274b493a17398b882947390f29fc1c899471b8689927cb37e86588951c5d0d139869670521a226ab5984a9cc96a72a8acd1a04347aad530711b31851c6d525986327aab27a97acc47d32a38bbf652b9)))
(br 126
(br 128
(k 7 11 0x9722ea505ca52bf8bc1c3bd4a2f60ec320e12e1128151bbc2e52951ace3e19e204ef33d474b19f27077a8d4a83cce2ecb09bd2c3dc9c98cce420cb274cdde3be22176cf067116b1aecaf679cc9f8652e54aa38bbec0ab90af51717b3141e661215ecc48bc1ce62ecaf23e96c3d670b)
(br 92
(br 152
(k 6 9 0x11146cc6bb17639aac8d8fe46d764b52ec312e4d63651a7c65a3a1635dcac28e7efb888cb1322652abb28e36ef23e23f3f2ee562ee16b3)
(k 7 10 0xe6ab0ab83aec43ce65da0e2a31b0a29d4bb0c679962873d10739a55561030751c5c3ecb0c6d564accf0ab9f887a1e570761aa48391f2968baec2ed0e4c8f62ad5b33c3e56b31461cc52a8e2e2ecc304390c6787ace5627efb1865dcac519779ec6dde27b1b28c77b2c4b91b4ad5277b0c9face3f11))
(k 7 11 0x5b51d0c339956950cf3494b3d1de598ef0bb95acd5a2ec0ef51c7e367db3cb34a811f55c7692950a3408fb4793d8dab5524a4911965d986598c323e92a512baaa931d08fb0d2a5992b3ed1b77cc54311)))
(br 135
(br 128
(k 6 10 0x5cacc4d8eea95dc8c1673d21a9b5d81ee26cf30c9e9363baed472f27e44cef4352111e55aa461ce54ab7094972bb919232ce17111764b55644d169f838952ab2ec45b0d7a19e5dc8c67c4d6707)
(k 7 13 0xa31865dcbc2565654c6c30ca8aee1a2ad2b256bb59828e36c3146bb2a228e72ab54c1c112956183d646bb4c8c35b88dc348dbd5461eaa31fe86956b721a30c5189561cfc50d77237ac6d532112b839de2a4b329c2ecc32ce5683a16953be7a4a485aae922ec99867a645daa656ab162242ef27a954c92354827a959fa56a961c6dea1862164359cac2ce16ef0ef5594659c7d7311))
(k 5 8 0x10d21ab716e3fd0d65ac40b74a8e2f51276196ea19491712a54cac7abbe3711)))))
(br 117
(br 92
(br 84
(br 74
(k 6 10 0x23624d465b91715651c6dfb291261432947c935195a4bc86ca56f0914649d295b9fb0111a5083b8e76116e47966a23ec2dcc6599272b09351c7dfa2ac932de1311)
(k 7 10 0x2ea23132fcad2029782ae3f3f0875188a3613d8fc451b84a8c44cbf8c8a8a371308da8afd1e2fdfa2124250789a4d5a5051945c8ba4c8c90f4251ba0aac80aa28d84faae127551cd44788f2cd6e2dc5fa3e224e53d7e88fc649f93f8c875a092f0e341a8c449ebf44050da0ce546a5))
(br 126
(br 74
(k 7 12 0x13a59a3f0715e4b8e695c6c1e55e5184e946cba889d2ed420e6a5aad2317048cae5a9e8a12b29192be44f5358b89ea863f0912739906598ab24e9f1568313e559cc27e3eb34891f46d4642577310b38385ecd6161664fa44a31664f93a4b947358fc0425cbb9591713e4b8bf5dcacb284884d547913faaa442ce56a4a5e3f11)
(br 130
(k 6 11 0x55ce44d48ca56a4ce6c6bb17624d539cabc8ca7a92a8c465118b87324c3992691276569f2565185291b2f5d95e4449c9399fc6483a35224653ab312e4e89d50859c952284893a4662bd)
(k 7 11 0x15144547170a35763e4bc4fa8e2eb32f45f922518bb28e2ef90bb4688bacc5789d2cd2ebd9785ea757e2ccf923e8da2e9f51cd42dcb32ec2025d59a74af9789f262bd3c820d3abd11939a029f5f88ba7c8bacc4fd4b8bbe54725232808bd3e52e2ccbf5d84e6771f13b4fec28fa23171258b8618fbe546a5)))
(br 132
(br 154
(k 7 10 0x1471b12e369224eb2c3ac1c8397625475518da236a3162cb20258c1c924bd134348d99627e871911927c8a59c1d237509d25ca38d89f13e9d658465470d11a49acc4ba7e0e7111b868a38c88b9174f9665eac487a8e0f3907f89a322341948d89a335d4889304f89aac52d3955a8c7c93e1ec635ea5c7c92abb2a83ba4c5890730a7d3aad)
(k 7 10 0x1110cb28cdb17097888bb28e86f90889b49d23688a462616eb3434a1be546752468390d8da2228cbb15ebda1888a1a59a5c88a5e83aed1a46d1185821b5d899669125ea312f43e5a949856e9512f89a322165bc4d7a2370b0919c84c95e519228197c662f05))
(br 78
(k 7 10 0x58626cb41e6b01065c5df686a0f2910d3b845ebb330de58c9d3e1f32f59c645e966958ee5f8b3838b38c883acc5fc345faf603250bd8b8b72ce0a26aa4ace0e41d0b1352460eb38c90716e4c8b7a0acc8387f659271cd6ebd8088ccbc8b9018cc95f32d)
(br 72
(br 150
(k 7 12 0x21642e4b1710780cd44ac8d2ca6b0510b2dc898d68d928cb13e559622971346c1e6a2972520f353a84696e594d60ab30cb16e51859c65332f444ca132b320298a3e47e32a33a88ca8e4af9202839073a90792883c048596f2582af47ca0223ccb3f91132ca393a1612b9398ca32cd6e95)
(k 7 11 0x2cc8090719656c65621f7194042ac35473522e24e1a5e883c5d0d2cd47252ba18c83919519548d146ad0935688f519de1a2168da4f0d147170e649cac2dce62dd268d4f8869465520e712dc126b741e7e57a35664ac55967072b4958e659add7b05))
(k 4 5 0x88c151705dcae229510742d2ebd))))))
(br 94
(br 132
(br 126
(k 4 6 0x23f4925297a6a82cc42bcbf858752863f01)
(br 91
(k 6 10 0x4ac841eb21a1c3c54e530703d531a1a44cb4dcc64bd0d3d4e71b11655932202892853a10b532364ea1a774880c63ea14ada0a2d5313)
(k 7 10 0x8b89aa5311624d91354c3444e6a244a1a1895156a94c441c34a9c050b072024c539868b318c83aed2a4c60a057cbebe9b2630b0f2a97aa6498a4689859a4445aa4659b91347d5641e1a26a970cf9b92a1573589a449e93589aa636ad0cf27d2223f4306389d7cfe0cfa9c5c33d2fa9c6d1f0ca25cbb408cf4ec8d36cb)))
(br 124
(k 6 9 0x7aca4485ea9d09d939372511555859ce61aad11522a9194a1acb24e8683d5014ecbc4853b438782ad23152a492a7626b70ab2763e242a115a50cac56c962efd)
(br 128
(br 126
(k 6 10 0x5f93b5317e27caf13abf90c2c96828567292424a67eab48952159308bf9392e54a0c284ee564bf9f9cc9f8a190acd3b1f)
(br 84
(k 3 5 0x17e90a26b725307)
(k 7 12 0x137053d52532c26e4961a9990854d0d82a6465a0eb19ca142de52253075589b0734dcbc225562524cc14e61ce5e92adc94a1acb90843ea686a6ccb25e43d0b15eab4360ab726a4fd56a9c1e72911124a490a8410cb31cd2f90a256e06528642691432914a13f4347d2f90a25960ca1de0a48d7f251437a8659292f4943287349deb4382c842ec5fc9ce23f907859131ccb3166bf5bcb5329d)))
(k 5 6 0xb7284294858dc3429c9b8d90f50c735bbd44c50d14e2a536998d89f4150d10d4889f4ebd596b1))))
(br 101
(br 78
(k 6 9 0x82c344a9664cd1b50d274fbd459a430111f5991f55d6f4548b94382c9d3f1908f8b966266b750c99c648bcd53f09)
(k 7 12 0x8f9fc9f1098b88bc25f28f0a1849214fc6c3688f2a29f8d88f2728aa7cf246d2345d5f47e130d22e90a1286aec3d6428489aa3c0c64c996324d5eb1b4f9662b50720f1926e88a32f51368cc262e45c31a3c569177a92d45633377c8ad2728a9e49089f9c89f8cc6c9ba82233179c9539ac261a91))
(br 93
(k 7 12 0x13146490a13015c53b45c9cc148c90f80a8c48d1984ab43995a1f2548ad265671912d7c95259c065e13f4d5668bc660e9d09cbe55a1eb2105f2fe4ef915f178881c66b1945e0eab24e1949b4661e5b8429c45f569271274ae7e57ce4938b79fc86224e49fc648bc260f0d)
(k 6 9 0x858896f212231521b09166568b397827c20e76b38ac6459a1b0983a745b84bd334ee2b1926a86c260e2568f256938872667f0d22a4692a42aae22a9)))))
(br 93
(br 92
(br 126
(br 74
(br 132
(k 5 9 0x9983d8fe1ecef437c966ef24e85a373111799a3707)
(k 7 12 0x4ed3342c839f298a232b077be4cf99c5c1cddf1b1662570f12f1666732e571709d9289196c1df20cf17808b31671d42c95c6e634b095cf62212b339971720e95c6e5225e77c6e622368b99c959eccb22e2453144657859692b2571112d95cc60a23680c5c59cac4ce0ef9929644ae1e24acf8d84eaa32b2ce0e2ac999518ec1c546570f7c90b0e6519871b9891741ca31ee0335))
(k 7 10 0xa34d50520acf1064387f133a8a368751a944b52b52aa48499e988cf13a6b262a39a896a3288a62a352888cac4b622a513a45df6cf14b3182bbc43a0e4154b8b92d4161613b2f098cb46752a1c979fe87c1656b3232879198b9192a296c5d0f958988ab95c742fe57071de21e570f9a89695e8d12b83a2e9d9292d2fc95a1c5f89323287a233343d3c3fd1743b2d4af9))
(br 132
(k 7 14 0x2cc4cd9628e36ef133a1be443877d0d111df1b519d47c96643c58c6c0ea872fd53333883e43aaa667072462cd3b390a983c6d46162678ea911662c5de9d65810f519224e9de370d28648e0ef90f9518f958bbc8389167aa55b3516677c143d8f90554cc8e5e4cd0b3be221fcff43499bbd9604c9ee7a56c35318d93324686a2e439fc5595aa92468d887274ba21c9d56cd60e95)
(k 7 11 0x33c41d1a2a8a320ead3b861c1ca336c34518a39a92b82bbc9a8a39288d82acc778a33bc9796251a0ab31663bd469548cb438858acd32464ef5185195a9520e51acc1c60ef9a88ad28c82a0e51acc5894682bbe729d26a09d43cd45051149a555a3e488a54a5a94919667c9511572d83cd546a9)))
(br 88
(br 132
(k 7 12 0x3e44452e1eaf925c8ca2f074e9391eb111195e9f28bc1d564bcef41dff3322e778ef4452e32d670b13214665a8755254f58b8cb5e91917a988992f6332f04ca55f2599355ec1dfe15abd264ad8a31fec64c45e8851c50f35a5c1e1b232622f5ea8690722a48deaa90fe54d5b87c34e2434bd65891c349f9333111a5088ba6a9f98cc328c1c21e6386a5d2a4cc4ca5ddf1b)
(br 138
(k 7 10 0x42cfb3d48396677843b2d7b1925628e468bbe43bd5a28e4a42d2b256ef88919232a983aac9893b4ce4a42c518cb59cec4d90621d665ec8e323ec9da5f193d491a762dcef99c95f2ff1525b89d1e59643d2f28cb72169dc1c4ee5e77b2e3255d2f25ea32dc4bcf2cb7cc34959de24a65af428ce2a93be331b)
(k 7 12 0x41886a94f5388b392c6486a0226497a0e8da16321eaab46e22a909d7ca4a15a38cae1a2cd078c88326cb30faa32dc3fd4aa92a6869fe851665196e83a76033924a2950708d9c60ebd2ce3227e6d41ca520ebd0a37face0213b0707fa94e3191561332f2ddff0120ef57ccb49e9ea21a4eacd230f955d0c95cbd321eb235190d21aa53e56e4f51923297146a51437ac8e3721)))
(br 132
(br 80
(k 6 8 0x2dc5b89991cbc2e8b74a93591c1c49e8620e7f9189d99b2c4aa4226448b2e327a89aa560e4c5df1b2422373126b074a9194c60afd)
(k 7 11 0x1ea8b5b867c050a2055aa902cd2a8583898a55fa4047d20c2ad063da556e12ab30cf7a92a9d658f5079a588cc553597b2c7aa5eef0b3a18f2952870556a4454cef8c9314bd2148e1a48d2f808328f27b26685a36919443290f3f65ab34a88dc6490a17318292742c4853b33131a5a43230911fe624654390c6dea99))
(br 126
(k 7 12 0x454cf0918aab50e45d1b3fc8b9fe2a72f3fd16106459b491b19218d93b0550c645593a9693221c7fc86321567fa1d5a41cff083cb64a98a452a13b250ce4ea547fc8542f913294883a75292e91742e4242c55a530f167174386910750ca494a652b01)
(k 7 10 0x27e46d332114a678568e28783867c650d16ef590aa486843523395687a95b3913b43233335b90d4b60ef924248e5a286834e89e8ff4dc8e5e24654ca496a760e12b335bc044e9252b4f2829071ff2f4855224448c942461a245ff2f048ab4951064ea8666b712f868fb25ea17fb2df315)))))
(br 126
(br 92
(br 81
(k 7 13 0x2523191f43be47cbbc18c517c9ac8390747c6b9f8737caac3bc84be63e1f2873bc9f8ba4e0255564393c4250e9f8fbe45291e41c38be53f1726252884c5df2ef99b2c9a911465de4d44aa0a9aa24415359fa97070a9b0a96a58bbec98841d3f55a54a5548a5213078b9111433527a2865288a553122298a95df1b)
(k 7 10 0xc387a36872fc48a028d12625d1b55966444bf61a944987321288c6d5625288c3d0b598b746d8695095678d627cbd20f1720ab385817f019a9cc4057a25ccf20288a25074a89f2f60a83049e0a81222952a62e27f0577a4df6af))
(k 7 11 0x10b3ecf9089908b34a97e0954851283090d6512737dc04486020a5388a590c6487a422957f0155820c9097eab99841cfd4e22d9f1927e4b9196794b017d88da942462aa10cf41cea52c043f92b41d168dab586a9))
(k 7 11 0x20eab1238d899c1c4f4b17788a9f49eac242a262625c31c1c894ac6d5620489a4444d22ad08b8ca4685a6566bd12752c0c6757c911779ec3dacc33c93be6224d60eab8980f735adc4c89ccc226757796e6b21a54b3c56a2e282752561a13b3f77a8e363bd1712eab2ce16b9)))))
(br 94
(br 124
(br 117
(br 126
(k 7 10 0x94c5c9493b1514e4a62eb924229e0a84cc45382fd7291679761364557e712e42459f0511579d1d3b251664255214248c96521e6890898ba4a53a955624484a8451d2250c953a2aa52c843787313a4b9ee8f095cc7c93867b2cf38b8a91e65d92f5116679a463f0d)
(br 91
(br 78
(k 7 9 0xb912b01084a852b1d12384bd42e4a19e91325a90c3e0305202267018e884c4e0a224a14062a117157acbc90a6648c99c747aa0b210995fa0b2d80893d05333d495c344592b829333587f50cf62af324e97859d1d2a121328eeb9359014557e414f526c79a06bf1333b9219e97eb92d8a3c8450c565725)
(k 7 11 0x15250ca4254bf0a645ab5230d1523d65255891bce1a890ab2e50a12a5fcb4a3c54a09f70520a415ea5f9fd2222c45974bf54c0427a793992110f32c4d16a71324889095265448f524265509094a8a1c3d5649c92c8e1abb))
(br 101
(k 7 10 0x2349b264a10ff0d07f96a12b912d454f22469b848264f35186aec26d2a80a4a8a8b17a84e5635f16247d761bcff51869251434f9672d5ca449483fc248bca5ea4a62a2eca8a633d2a28492e4583f91b5122d4f130f54c6a284ac61aa9)
(br 121
(br 78
(k 7 13 0x84884a2a9b20b5122a529152953721449720f7151365d50cf48f8bf0e253a563a13f278294126cbf089428bb3d28213646a267b618ac048e8a726437a562029993c148f9231767b179081766f2148e1224e5d1c499a829ed862af51418a88ba829b9683c962829c499a8c34388fe2ac38a7e4e0cf2ea853725)
(k 6 9 0x80afccf14e678bf80822e42a72fdeaa91155488929d4aab15e848cf4260ab92124e48fa57154248f91f4ae2a914d83cc5491c2480a3e1c445ab62a91a88b10cf899633942445e72a0c55530d))
(k 7 11 0x23eb90ba9194b012024ea4652c741363189bb5d1d624ac39bec9d5d9212a29d80c1425caf26e4233cb184952424a94ebd4172916787a97e48d3691808a1c250d5d9011067f1c44845d4f9665fc9d3b2508fa86bb0bb48a9556097a1cb5255c842562b30f248a4e54c4c48c961aad)))))
(br 93
(br 126
(br 80
(k 6 9 0x484a1c1490d1c40d2a90adc3396eab03099d094a8a920692a666199d0990bfc1fea3c96422574949492a92a39ec92974b7829473fcb720e2dcff95d252a9d)
(br 72
(k 6 9 0x2b44ad1cb71072e96e2564a48487416329d12a30d5a5baacaaa4a2569dc863221d5a29222cc3aaa4b2d4abfc4a8a0cbc599868ba56570d)
(k 7 11 0x38c6451cb7928b74aca49886125698d452a0e3250c29590bfc15130a953195c34274ff4190e21e1a262ff56aa44a8ff12b3308ebfd2b2b0a53fe5f19436a22530714b2b20b19436823fc7f87fa1a6152a1c848732aaff2acc295157059884ceaaff20a559537fc664289)))
(br 132
(k 7 11 0x48d2d7fa550543413a50cccde4cdfe91c94454f599899ac49192892831bbdff3321b23978aba1ab4868ff4750d4a84e94b86c8dea20691a6e4b0712748686435153d525031a461a495fe95918950a14ec96064f4ad143152628ea2a3fc9d9ea542acad48855c849d50c9666b726650c92ccd6e49646296a8c8e1a10da8c8dfecb)
(br 138
(k 7 12 0x12f14a61aac589222458691c3414dde2c64a1df3397bfc494509523fcf25746b4ea9cfb9180a33d39a24a115a4849d5092b292ac25602284ad929f6113012867aff9989d3fe06b72327a9223d5521f691906a922e7da461a1258cacc5454f233edfecb)
(k 7 14 0x25aff43486a8608738aac599870d25a54bfe72ad10d3d672a190d0f21eb5d4ea9c4c5012b49596a1a7aa6646274954b666b7099b0d5648e5248c91b0e1b0712396896922b32a3238689dacc29ea3237fb2c5692d4960e49490a5490c156e474449424acf5050954650196c1c4863214b213888d26e0e485055bc953a16f3d121339215bc95ff03))))
(br 87
(br 126
(k 6 10 0x115047a2c4ca74cf29e3213a9192853ced7303055c653a4ac53a4a9d2ac958a0a465f0d8a899973194359ef3)
(k 7 12 0x12515a55c4c5b89999e910ef47ac64a4ce0efb1335380f69d2aeae3ecef99a244953a48d2f86a462a3d50d24a82ae59e21a9b2ad62f315a809012aa0e3194053a2cd732d83915090a6d2a26490a9e32136bf1369580a7490a0ab97985bca4588b1405228f17e3592a1ace20de5ba45369d20284a425bae64b03))
(k 7 9 0x87173212fc2e53a53cac8aa1a9888c84bb3d733390b2c9093a1564e973218f845a4f194359e11693c64a0c362af31014a4b98385897f017980b685539e4186f38099ebf8e91929c8cca445b3dfa226ad15a30cac8ff90a2e32fd041a763280bce2b03))))
(br 132
(br 93
(br 141
(k 7 11 0x3bd151967e949568b1485314cd4c254ef5092951d354b92951d3520a9a9442dd474cc851210f2866a6383d0c15b3f22a2a4fd3bd1317ac93fa38b1244a125c7e95a899accc3d83fac55a4cb0c254b12da86c853218c4aa4ab113321578a5aa70b56e1f23)
(br 91
(k 5 6 0x20efb15387bac2aceb82c2c16128a461a274a1ca64323)
(k 7 10 0xb33ad235747596691ad46790b7596691a7492a8686875c9475935879df4355ab48ba5245ca92466a2871f1324051333ac893d052912250cd52a2871f3ec3accf3390bf47e9563f61a0ab99d662e28eeb03fa86b3431fa4868f33948a1bac508ab56cce6a4cc4ca7443e825494b9ac364707133679de28717378b12a4919aa4648e1a4cc87a675908748963350b167c8d3acb)))
(br 117
(br 84
(k 6 11 0x1233fafcb29314854e12351d07214e9494c5628088b2de52992168a94ead0993289f1329d246a73c9234a562cb)
(br 72
(br 91
(k 5 8 0x73252908b34e4739789d17e7391c048da4697c5492a52494a9cc5294a97f0b)
(k 7 13 0x9b22c831664f9cc55ab48f99e8ba0aa09417e839d4e1627c4c95a33de69b252a0bf48da4a496a70ba3974799533991732ea218c9f54e8615c679cc20ce69d7e9bc4555a24a8bbccad4688d1073ccd63cd7e2b5634119f054d88f9cc8fc0497a2ecf7e92546c7e9e71715b5385a044b8e69c95d4a432cff0147e86102ad85c8c17f0b24b0126ecf79941235fa2c44eb3d962bcbf1664b956b133d5b35))
(k 7 11 0xf332cb715e21d6b3904bc1e428fbf48599e206528090142cc21cccf097d4ce7015a9214a50d4b841966fd42c3592942d16b7123a4a42971010cb2125e4ce2f417e905859214bd6e734ea642872951dfa26cb733c5ba9d6a24626cba4fe4af32421ec5d2fe5226f21a0bf45983fcdc5fc94e6b74ea8426cba1cc9d65826ce6b51069d21a974c891c355ab1)))
(br 87
(k 7 12 0x67899809629b12558c6c41a463f4b7558ad24640a65670b2460cf92a64fd399072dc48bf506fb033e7a4ed841ed3b4114e67c85014c9512a2bf4855212a5fa5e2747fa0c5422d1e5597f011163d9665fa0a2fd059ac2c4fd06cf48848e1a5248acf492cfe369b0ba4cd0792aad62f3)
(br 90
(br 141
(k 7 10 0x4c5230cb2fd223cd431504d9972311e9797f154883bd1e9b1167eb0d429d08aa7af350a9c25e82a4477a867213655997297e8659cc974ca242e91592877a5d56292971fd864f45d1273bd3f8ac95e612ec34c90745487c8d96b1)
(k 7 11 0xfd2dc4f8fe8099ef30f341e9685923658799964caa430d3a4499efd0a0bce2a2059f0b45ccc90a523ec9091586bce5e8fa1630cab1de90bcc2a642cb9989d197291e6659330d91a5c928897e96e3f4b7558995980d7618a99e8b12545acc44962ab798b112e5989767a044852f2313a449233fadd97272462468f1028b8b3a9bf4b7858a0ccc45e1645e66ab435970f))
(k 5 10 0x1310ce5b997212425f99735242a7107618a77d84b9e5972947c8397e79997010879897f0b)))))
(br 117
(br 128
(br 78
(k 7 12 0x4cc99c54b5044ad6862244bd128b29d662d64648d2992adc1169f93a4622cb5979214961ecb092a6ea190827c8b38c851254bcca4859a7e42ea6b5286524a51d24f1547c99a832f1960df5538c85124cd52fd23a9285fc75fa2469712393a0c99944939fa5496e6515d93c164299)
(k 7 12 0x1393f485a1e9186720a8b93ad443ce645aa427ef3265365b8671362dce73f5a85bcfd522dc7ec2c54bcd161332357cdc8295220f5320f3f5a82bc65aa60f339085acfc9797e90c1c9fc7c5997f0b7eca45a9434cd5e454a94592521e5fa2cb52a56e116912d4a97988b47caf2fdfaab))
(k 7 12 0x999338fa2446e669d2ec28e738da9c17655a26670711f8b9152766653bcc5f9368f8832fe6646c8fa1af353976991f65d8f353adc43d4e5d93a13e9d2ec37a1ea73cb2c5aa2a0e71b4c88baa453936b54559627499aa45244dd64ba274e254bcc20449488fb4e843d12a713338a7d52cb09793865c9c9b488714e92f32d4721f2354a6642b1))
(br 126
(br 128
(k 7 10 0x4588b4ea649493321d12cb044aac67ace965fc2c459214b92f1132193bcc4588b61845c2d7ea922e598892644fd52bf79abc276664c88ba6a9d23f29a5843d168913544a7422cc39a96f294a93b23e4d52983cce42bb)
(k 7 11 0x22e8d9ff212fc539315d8fb14ec39791b4cd7e0fb15eab799863fc3fcf27f65c54999f6107337987d917150fe4fa0f336588313f41e6671266cb61a7446e6615f157989746d8646c8accd96a70ff418ff458834e95e32c1bd5e7fa3e898d89d1334199c389131b43aee42a9))
(k 7 11 0xc30fe53b2c2364da65861ccab2469b65ac44961641c45a65860cc4b174b10738286758aacff65c042c552272b52a45b996ff16e83893a64b165a760209991c1c13b0191adc48dfe50d234eb2c9284db2c8ca656218691a3e9954c6e421332dc8693a48dfecb90aa4558b70912a676cb7fc049991b12e48ca55a136cf3bd0d27691bfd1b16a9d65ac62abb)))))
(k 0 0 0x0)))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [107] [102, 106, 104, 100, 105] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e6)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
