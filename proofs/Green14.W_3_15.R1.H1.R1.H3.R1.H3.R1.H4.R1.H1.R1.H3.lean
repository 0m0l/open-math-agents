import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H3`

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

def rootR117 : Nat := 0x2000000000000000000000000200040000000000000000000000000
def rootB117 : Nat := 0x1ff500000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val = 217 ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val ∈ ([104, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 124
(br 101
(br 91
(br 135
(br 123
(k 6 9 0x13d46e264b5314f61a630894789ea32976194eb32964c6b652e3317131a5a36089afcb686ef1295148f5a84cd04b57f95b086a145988e86ac52647d5e2f2b)
(br 128
(k 7 12 0x3fd290b50b998a5705a29237f88553422586538775add6526712b86881256ff434c64bd2b25691c360a53461acc5a8b3428853169b63949e44295b50cde4bca2d1df62447fa528912647ac586204b11fe7aa2497a56935acb424c9f2e42cd4f29a38b510dafa9e56d311e3e863598f55a98618df616a61a3d6226c976285aac72f10b5716618df63bd1d260851e53e59d7c94d1d4f1b)
(br 98
(k 7 12 0x4c9fc5ca5278a5ca6a6e536563c6621e285536523fc5c94778cc44c4f1448892156224c9744d311873d16b2b40ca6ea6707126c95a32770e24a56658e6e8913782a7a86a06822564ae931522f3d2570d25f192d624c9b8bca56208bcf6eb2922e2e8635889b4088b8c7191dd33452b69e8993bc366226ca7232c33ede2790c61f6634149910a4c4f3174995f3bd19948930fb33acc7d98c7d9de8f1b)
(br 138
(k 7 12 0x232992e47d9ea2a66e891193d5326104dd33193c9a61434cc365a710ff2b4fb44932265722249969c8411f3d7d9ea5cc449b8b9466523edfe3fc949763fd244de7a892b42ce531907f5689929eeb0d3c94714386aec8693679a4c4c9867d9fe5a911f6234b5338b514331bee5a45c7fab456c3456c64f211a4c9c47d1ae7da25a6b1)
(k 8 12 0x408f3313c445c993ec7796c344b5f63ed72224ad51482ae6621371b4b61a19d1b1f64348e9bcb5eab1126478f224c4798df608f398de33a34236aa5289f26e8a515267912b49b4e2e1fe86c5cfb058c362e2954d7d9e5761f6ff12a5ebc47892a48d315e8ff4362e790a6cdd0d8bb4d4f3d048c748cd15758b8a9255860fb052144c4f2954c9310959891f1926f0d5a82652b4d21a8ccb57611a5a8fb312e42ccf269c345290a4c8656189b29a8f5ac656212295464a6947599e56327a8ca1a4c52ad346d4f29)))))
(br 151
(br 128
(k 8 13 0x12323224e3689a469711e3fafc50e2a2ce360c7379e4498fe8b46e27050872f64621cbd136569125ecb462c652e08daaa42b3d7c31c8daaa932311224c8945a5c0b28b27d122eb41545498c82c94c734d9be0b3312e224a55fbb4aa91b96856a2c3de3663a6c9ca8a8da5a7aa3cc622c7b98e9b2369691b2d9ea8f25cbf9488f2b40c6658ca46b128a23c7d2b65a811023b8a531a250e1ccc71dc499f43eaa4a091b9188796a257a02c9e4854787331cfab10e63d51e890b2448fa25d8a56a060ab50b34b9523fc82a23453c8c5173334e4aac845cc14439331fc9382d15162b47fa94a9a5e5a1534592eb311e4598c4ba4e36fb)
(br 98
(k 7 12 0x10258ad48c8a51168d07f22cde998288b7d90520a810e638a652e2629920449936b15ac742d4fb1e28296a7da06a2465ee20a78c4d193ecf248c31e2695c147fbec1bc737b88f3cc6532bb0fb3c473a88fb3c516464899e305454f2d71164c846e0a797d882a2de21e28923a82a0498902995a839c6c8bb1c226531cd8e993c52ead)
(br 93
(k 7 13 0x89bc42660a5acc49ebec5a876c4de24f5f69520a44de244d315a83f8ee3ca5af13fdf6ad20a23d6a10a8f31cff3bcf11feb525c78bee5a27a82ccc23cd78b8f17dcb44149947c54f218f4320a49a3def19)
(br 88
(k 7 11 0x2d47b93f0511d5a88d3ee0a226d322efb9ea24789a6555f627cd782ae42148ba9444ad423def058e88522ab92aa779952226259b4c99c153e2668525299a9515127056bc64244d74694735df611696873226b1a8e6f8da456af522e18f19999e22668724c8b12d414ca3c9fdf6ad)
(k 8 14 0x2644650a5a8b525cd37aa44829a6d715a244ad7a85aab44b9a6b916a69bd44596a5991e6bc6526059c4c59c64f5a08f5466429f1052cd2e5f96aad0fa2f57e5aa44505a6d744c549e96a23b312b60a11e23d324c4b344c745a8de4988ead512911662d49744ab632f72aa4c56a265a646c573de322d52945c7d8469e29512ab5988958ca663a13144b4c5f9a6f511318c4a91ed34cc641554aa6632f14f85cbec4a9194854a23d32d312af16b8fb2267dcf43c52a2256b3114a5a8f79896307199d56364c4aac6c2cdee97449150e2852d527191264b8819cc81b1c98c6c8f5a896ae449c6df628e219271b69bd522ed)))))
(br 127
(k 8 14 0x25a24cb169c342d9a63dcbb9685dca42d4a6d551d499772da5c644f54b9c858a4c49aec19d274b96bec628ad3b5397d8ed0a724eab298c8a2ad4d32fc57df739155526ae3ee872d80c6c5262a628c5272a48ada1c55f62ec4490e3146b29cbb4cc5453977298c8bb12d5692315177298688f315431a70d16262bbc4e54e4888b11733a9c7f5685298d76fb9e843aaf410bd8acf4968a7116434696b4322b3980c8c14afb9e8b51fca7232ed314186fb53849c6562678e91509ec5526ef1a634d263f94f0d14f194883cbec338f2a70f2c51163c8a75f849a456b1556cdc236ed0a73b6aa6299c8dbde323b4f70a53986761a9d7e24cb1434bb15f8dbb4a2a36266a2c528296a7224c6321e8b010813194b49bdd6b2b)
(br 119
(br 139
(k 7 11 0xf512e7dcf43ed234912e8aa4c27a94a2a7915725d224f5032da990521b1921a40a9b2d99aec19447a64b91ae56a051623d31176295ae56882aecd798a04f24ad1d2b636c5296435314f6a643444cc56a25731828a997695cc44cdfa918cbdc489ae338b91963226646a2c9ba1a7926295bde0a22d1b7d9394c4a3c8c47b0c18a679ba4c22662868658cccd6ab1)
(k 8 13 0x62c7461927150f24588ca2ebe4b422ec28ed1d2613182c7482931436bf197bccc5a8c34cc12945b16665d933a3c860a4143991eb51375a97ec38a83991eb5079224b1afccc4988f58b0e332b1f69986bd0e82173639088f15afb35ec248421c549091599d8539067529614e5522e52e6b8094721a80a2ab51473390151d175d27211e7928e8b8abec065b0c3494c55053c848d8ca28ad466ab5f15b4745ccd6225c6b95a8a9394ce0a7921a2960222ac7434f156a2d8b231318c9012026b16af70c54bccc5a93293ab9159184348733232f715a7888ec356a7db145fa32464bfa0923466664e443087999cc18536635a8637dc06bf1b))
(br 139
(br 79
(k 6 8 0xed2ed0d09ea2a8d7ac8c5d9da172ed4bc648ca1a3d440c35768a9314650d21a8c898d1dea6f58c1413d48a9c3eac61ad3)
(k 8 13 0xd3414a893d53652113314f482b150234d055cc4c2633944862976819ebec538791ae816289135d630d162538991c453cc432ac453a463a0fda8a66a76b8c75dc645894e6b9e64a52d5dbd44ae2a435199988ad4c5dd5c55e3333ba879933454ed48ad49ca2afb4583792f194149cbec489ae79cdea224435cfb3c96a9326225ce28893348bb42d8863ccd62d5260d732c351999ac45890d464f54caee5a2564bcb495c144bc65ee1627aad51914efb11924ea681a6610e46bb16a4ddeaf3137829037db5ede224556a31908da456b294f44352b2327aa456a272fb9e81be1ab5155489af1999ac42a2b5799aec512e224712c63a6b84ce62b525d22ed27a989ea2192b1f73d1f682cc42c68b193c84ac64f596aeebe8f))
(k 8 14 0x1f7230c522517130a7246998284a966253514ccf245c4de22469698df64ac4ac4da67f08b8292386886c8c5893176c4de29f0898e91948919768f36288b1ea3ed3362c0dae0d73ce0b211f71515a5461b231f60b362bec7dc7523829234ae1a34c3f4ed4a98a82d46275f3f876c650d3143d5195891b76a4489bcc44d23789f64551a968fb1e6f1459294351945462c14f2252a73b51569b5d1e132ad30c488ada0986892068d8598c87d16626264f12369186a9c242591331d89bb57f370829a71d86a3224418d6a18e0b01063d0e03198d9294c498b4c4051631c662641482891255a70d16194c4cfe1a73316a8ca0a16c2c98cf369cad6f4794728e80d344a9475acc451c30b0d1640480c65314b6a71b22a9497a318634c8d321b41172eda38b579cad7ef7))))))
(br 79
(br 139
(k 8 12 0x3d458c34778c1445ea7f8f31deb386cf477c544650d4c6be2a30d5da2a21aa51315690d4650e51deb232327aa4d622c51318e5ccc4779370d096a62b1a395f2a4ef99bd4449322ec86b0432ac4b999c64df050ed47d0d7e8b347c8fa4c2661a26572bb778b917222532bb3b632971213fd122ec8146cc79891322a9323f210ed4bacd722ec8146c82b1c5d888c8ddab97a860aec254895d92b4ed66ff17676912c70c12657676ae6328d13158a3611258cf42cddb197f814b7914b3d60a9c223334d85990e4994f3d09b43cccca444b33eac61ad3)
(br 143
(k 8 14 0x998aae477c34568f24458e22a993b57214e22a8780bfcc722a3e831cb7514b5154c8889827522298a65dab946c8c1e61a5c8b9338a0a030d1154cae52e4354f0f14e14f1b14eff0ed6bae422532539dac7468589320ea613b4995cb5c0f2b176932c741846ae422572993b486b0d2f1928e3e8c725c4b85518d8ebb4c8a91524392e896186740c43c8c46d523cb0d4e0f260bfc408f24cb1c4c6c696982b976afc42877ac519329121d5724a83f4c15cb5c1d573413789d8efa0d5458cd4fa0bf3aae49523216d5ab125a28c63a42b99aa253224c598894d43ccf51a2f50324dfb47075264b60fd4f4b6ad1358c8fd56b050f2353859a24438fd5e83cbf57e950bd7e8990b6759aae42e4ea2c50e4cc65daf1)
(br 127
(k 7 11 0x4f4619a691c549a8ee538a75f91569c342657611ab921c448ad45b1c63a64c38a943126235673b53935135aba87234ac1634363cbddb1910e5394330c5491aa78792314e61aa445986ef5f821d167692361d5cc70b39da9e32167411572ab478dbb5a701)
(k 8 12 0x117012ec7a91e7894725d72ed112415724555a2ed7e2a4549334dc1476afe022fc8993358c15ea0938d8ad24d17150b12389920258c151f33236ed8cb1c4544551aed91a0a0a941603236382a6829994f2386886c8d2b0c17e9a64cd2b34d622e5db137881a7138cccc16319639195cc545c9231731999c047891544c328ea264ab195cbb65ed728e8e861c06328a85ca1b47069c350e194d36bccc264912c61a133415cc5418699a1e1a25b4112f335cc064609797c542675f4b8b34cc499a73babc0636ef1823d460c368e2e62a2f4b30b32490248a9ab9808b911b5691b59973013e8b93d50d262869eab121a4352f154c88dc058618679304d313b1524d9a646d7d4780c6c608a3a4cb348cf269c349190da3bc54f0f))))
(br 97
(br 119
(k 8 14 0xad4cbc4fb2fc20a465622c62a8b4b4c147860a8c43cf260aa41e48b6290f7aac482ab458952116968f2995695cff3721e48c7fc54788a394c3e8e20a15a7ad1e1eb121ec50ad4890523d63159b99c4350562a02770ad8a9191631595862a02a318aad21a3c54751932b19181e6c2fb26e86ad63e8718215a871628f3c8891231511e1328f9888f22d02c50ce22a99a2d1eb15ac5c99886a32a9294ad45e0a2b61e4351704cdfa9186898c5d02875a8a2a1a94d1d7ef7)
(br 95
(k 7 10 0x119232ed4042447b95a9c8083c67a94a8f3553c3c2a4fe1c443cf28daa54e295db3714a4c952519039b83f912ad4390d0ed529532b4b8bd2642be43a44a939c6c7e93781838d46567953c7ca190d4c41530da9a5c8c901548989d55a8b8d88daa43b8ad45c666e09ea94a97f98e3ef7)
(k 8 13 0x8c9e48ca5c252b345cafc6e320ad8a983372331b7dc7c12959c6526232b32a5124648daa6024a4f107dad4a54099c789024a4815494a79152529477d9471b628bd314b14dd29232f123e80a3223e97147599bd52132973c58b1b23e4f4f5464de2b51978b04516024a4f13f89ea524f52959d7c94c5e324dc4c9832912637c6d5245c9928e8bcdc95a7b292be8ba8f1b3c58a7953c3c8d91b86880a2d1b8c882c34fe08ea02b38ca5c225e68095a4652eb58f894a6e86acc2375f45cf2a711210262acca513986a52a99e8b38ca5e1ef716650e021947dacc45cca18b3741a94434c50ea4cc666e232798bac480917163378c87745ca8cdd8ab54792b0c59b93da1c643ba32272c12731b3289bc548095b391398fcf456cd443e6b193cbec5698a11248994851d4c58cbc54eff)))
(br 88
(br 127
(br 67
(k 7 11 0x31476c043be024ad0162ad45698af109cc5e7a0cab512317868b53b602d313b4e60213b8aa5b0125b0d329231a72d106c524697c067a2a24f67247d23b0c544b6031b448455468da5a651159ea5a4551b4466a7956bec2658e2247d94e6511232d55223b51729c54d1a41bde563b497a56f711235c5c35a1a2663e4d5f6c713b769f6b35d84ad3ba2ad4fb18eed27aa2a9e0214b50e5a47e6a9ebed5b19)
(k 8 12 0x264fb3dc80a322568795c4656b2916a7d9d422d2b43e32999b849ad422d33197b8bb10f8cc0cb31375a91946a8c3ed0f9e85da8c55d7687ace326f21e7d8428f2b38ca4e2e8f08692f4ee3299419661f6892b41f6892b54a2b4834cc6516434f10834ca2e1c47699432a44839dc6526c715d8092b4361e153012c224e56c55a8ad315e24e49ca248b9664047545cf424d8a3fab5f61fa8da2459a3c3f51256a2c1e48b2c88b3a93b4dcce8d2869b9373595a7b0a94490a28c67468913595318f3b8d9bc43e56a9901244ad43e762b4fd9ba4e32a7))
(br 119
(k 8 13 0x414476671934cfb11623c23516c79988f7d9331f64cd37470454f26090d69ccd36d711945b1cdf2310522e4647d1b23220cd38acbc86a3e51c9cc06bb235a88095a6ba6c2021e55a6bc8d365314a1b98e609197ba0c8c90135e46d399899a43054348fa67191171522a97c6df6872329b9a6878d77d9371ef1f0fb6bc3cde47d1926e69c6c8fa32fb438f110e6b98f190ad455197bc146bb4c90a328dbee5e4348ab4cf12660ff3395c143c8ad7bc3c99a1e2e62afba3a4c2664a50d699bd362a69b99c4cd532f8ced349833a1e5dacc21a8c2ba3e7b8fb2d6b21c48cacd4a46c8fce646631ae1bd762770f4dcce93478c53f498c6c52c644cd82409333dd1e3de1b0521a45636fb146489155151b09362ce4ceb5093236a52b849b14a6c64ca18b3d4084d9273986b4d0f17)
(br 99
(k 8 11 0x46446424632a79bc8c262fb4488da66a77a8a9a666b922a78cc5c919f6043ab51723132f39b9ee7f099d7cb7a666f21e4643489bd5e67b89cb1426eb5899f6890f35489bbcd0549bd4919ae4894d3f4de35c9131899a96bb35d27198ba3c4763248c891511e43ca66461aea59dc647888aa6a91295f6ad4388918a44a8ef116a2a9333ca368bc65271f22644d015a9e21e25ac7c5a878a4c8b5cc4c23cc55ac06c23c55a1ae41a4c2a4c549854c048abcd1eb57a893099419264f202489764c4c5499065981962e7ba4dae6f041a650e22f5b22abb286f70e641cccde286f74ccf64dc155764cdae6f296416668349a3e332f)
(br 107
(k 8 13 0x435e31f037bc63e18c6f878fb26a62c7e8e931031f67698cfe4cd1e103949728d10e31bc63e87c8c3c48c9e28343c3052d31bec2f5057db4d26152931f6634788334c69ccc78bb43d6228cbed0e0d35c91f465137898c126fb82849becf78ca27532ccdf2f11e26cc5789a60fe47c1486bc4d34cbcc439260a9a7663a8c651e23d2d11ec113743537053789323c9791f0516631832a531929ac549c3cf24a433ae42327a9cc4999e6e466525c9bc464c52e41e58b2949c3c49832c64a8bd5522570f31a3d1a29c9b16f4389493d5c97d272f0b94349bcf52949c3da717)
(k 8 13 0x464fb1f69318237c8c3d8a934c549a72b23219d8ab30ce32d1d270f182195192b46749a528691924d1e234890e627a723d636465824f49ec35a67510d3d56a7da32435a6911ea8ca3e67378c54647a92386a32c146c86b4c0f2c10cf1b6293d4a6324f519435a69387c5c2d49898a59c665e45c80a768b9e6b58f899a1b051e6435270f3f90534d0f1193788ca4e1f175384dc042230d8b816cc70197d2c86895c35e73725e21ab579a2f0f1e624c6f8b8f304298d6b2f80c144151610f4316a37d4cc65985da4c4ae96631bc4ad270f8bc651ef7)))))
(br 94
(br 127
(k 6 11 0xa714ebf17e539a6fb0d33bd221a62c2fb77a94a91437da9d133d166518fb49ae434e2e7d8915a87f126a93054f0d0fb2d50e0c19696aef52863bec94a72b55488922a8d11a5aaa54f01)
(br 119
(k 8 13 0x10145486844d04918a848ad4a325e998b53ee36a580a1c584f5a08584df415c8638975cc551225c6b869a36a92528916121666b94b98e6f18e48875518893054a8780c8c47d2e5989126dee0a348c35762945996a914c42967a2461af743c5c8685abdc6996b018d82ba1480a527b9be1e1af0f3ec5abc63e4050d1f71516a7dc7c4c886cb5293bc3e8e11f969f65542265ab53ee370106bae6822250507d63ad60315979294348aae41e5ea2643790f3c9a671869295cd047a9525a8b52a4ae5ccc62e93)
(k 8 14 0x4c47aa1b511eb1b3043d62ec7053b1e462ec4ce62416a241582a78bb5c80854a5ca726e1af721a7a85c89b63c8c91cddae7b9fc8296a2e42a60a5ac0454849aa56af563869bb4f709b82889a24f569ca4c712e69952b96bcbc869728090d404975a886972976b88d08d3f66337126a9236fb3c460a1a4f5e243c8d4e044ad536871e21370d404895aa4d8f1f1365987a91b8082026f24acd125ca34798898ba6c4352623e938d849c04266830d7baa52e48d1705c9bd521a7292e65e182a917294b4e2e936b8f11bc305364c50d54c5ca386f1371723660d1d529353c3c7a825ceb1376863a6ca51f6a9808971db3731ca711f9b94e29d8e6f918296032f0fd4489ea254a1e54e29ca580c7d0e23e8090d4adeea910d7ba6412b4dc35ee2448980ad5e6bf)))
(br 82
(br 127
(br 67
(k 8 14 0xbf17e9514ead3142b62a62bbc5d848afc4466abb4a896c7c1e6233d2c2a189377c555a1453c8c3152372162bec48d4e2ec584f2c57d8f7315a65ac340b2fd264358fd44aecc20ed5fcac3ed128a94e7bab4539f620c7d9e532bb388ad22e264a75faed823ec57d637d96b1f0b53ee2a2d4c14ac7dab5638fa4c20d66ed12960859458932ce36a70b3b195af725e3c9827baed23190515153cc6431e3277afe822fc31ce319768ef204895a88da5f8723e48c96c7ece6714391b1df701)
(k 8 13 0x16b0131434d167d9da43e2e232d37b90f34d8a1ee62a028d0c53de32d36087ba44878ce1ec637b8f748a241a681245ef0d1190632d8b32ba26ae2a4897bc056a8f0ed45c9122ebb8c848a243bc3424cee24c37acd13015a880a2df6c71125d9612468f9c6024342a4633bd063dd1f015a8c747c51d47012edf623b4334cfd2422c31f40a5438a4319019d1a4798ce260c05da1192ba8c31e32ed2ec4acd3256838c9530c68386bdd32bf0e24688d9c5f611a610ee2ed66718c8b3236022fc8d3f46393b8dc647e90f3f494a771b8ca4d22464c513b8c98afb08c9d48cca52abf608bf1195d95a7910f3cb1532a7))
(br 95
(k 7 11 0x16a7dc0489a3280bb44b98ebb1015a9f631d377693731d4e1df471db3710d9ba9cc737c8c405de18e31d0c3b65619cbb31880a34fd8185da026314ced63c8e3e16a7dc7c8fa32ed08cb1e3e44503465f6bb23e204895a92340cc17691b7dc065e8704dbde1a25c8710248a22f70f754c056af3)
(br 119
(k 8 12 0x242c520a7dc04638c135dee5dc64998c54cc54638d725c5ab1e02102455329713d9090fa0a02406c235d826f62c8c24632122b58a8489831916b0d7b8a09c425d332120a8120ac1628ad1833308956bec1352244ad6028706bc650f448fb2328da3f41389192b48db164223663c6446d0e1c4df0d4891b10f37d5e023ec62c150143c5a9f687c345ab1e8e3ed050c52b62a09938c56334111b4a4c78ca4431e33210978ca0a4ec874156a46df70197a4c868914487bcf4489ef1911f3de3223c8721e699be7a895987d92e44cf40de9194c64244de28c934bc357610e79126975684c88f4349595b1b388992b469bf5034110269a37216289b34c37aec18d1e414d343b158317)
(br 135
(k 7 10 0x18a990918ca02b50b38cc5c153015a919404ad498408f345ce30d5d84ca4d1762a5c40a1a465825987762891c3423d26c54c9f614647b1437aec6291586a52938bb5c388c18c9a60de77628c5598c52ce8e1be461a70d4646983cb058a10b578ca4e2ea7)
(br 143
(k 7 11 0x264958c659a1d1711b48a1a80848a2f191e70147ad4499e64662e970e64647959859c65474982cc93a89ee60c662e1be46a71128098a21d17152489821bd07290df0d8c92b4bb5c4651e0c54cab48d13b8c8652727962bec2450144ad50e13225e76234978bc6526c7)
(k 8 12 0x7eaccc53ec3ed83191830d0c586a02177178cb1c80a3225cc71a68ba9e1af710d798c7918539133d253190c194902c514f0d21a8cb1e2ed7106629664b8de808629da7ba1c22d17629826f11220ac162905808809226f0cac18cca422e899e95a44d8a808c51770182a05ae0dec50d7112b35490562c042ec915a86baecc524d2e1129120b010772caec12e715db5cc517641602b337c658f2f18a315e623b191524b8a90b6895ac065e123a89a634e5ec51a649923629013165ec16b853c347682456b5153983191ae4692e4648ca3582c58b882b142d5e68bc3414337cbe0a10595a872f5ac04264a8c163a6b8a0c1444ad60226471244c112f2b8bc65ee8f))))))
(br 76
(k 8 13 0x8ccbcc105dc658e6bae418a5ccbe328f888922534918bc651e45c26e3eb91318fb143c47bb163a09347c5c47cbd7648c658eb51ae7b8f54648ca3e2e1f68cb163ea70a8a431510398aa269ad4a718296c7e46087206574a8f18c9eab51114644bc4cf6b917231e32bb97afc2fd722d58a29cbb18eb923a90b15f618a1ee8f21cc72aa36083639551b7888f48ad44ed7662a9e32ff086c551f56847ae4ad15ac54358e097569731f1a6c56b8f52e50d31c25ab544c7c4ba5e26a88a2a86a1e3ebb5f88123c5fa0b3120a23e959028f5ab148998ead1315f91f8aa0ab912b828ad8793725d0f1366f151315024da3d6a1fc4dd7295a6c47ec650495d466ea95fc35eef3)
(k 7 10 0x3dc464d7598c54654e46c913dcc75ac7c2e42e52eb38c8f111f8cacc23e9b808890978fa4632b563825cb38cae5af2f09112eb98c9f66988c98a97232c7139449028f27288863c65231f5ac5c21df621e3211b69c051922efb51811c9bacd231910146a3262bed4eff))))))))
(br 122
(br 91
(br 151
(br 125
(k 7 11 0x2372d44496c1496cf4aa88dd56b63051b2e6321fc569ae9382b142ccd74e97246d134468e57c489721ae8faf98c89a062454669a6443e4288af4ae2cc8f26290a25393f858c5d1311359848995371b27445d926ba3c88912b949bb4465114590f464b554cc651539898ad22e0615a4da268123c46a7490a5a48512b949890a2244ae5a6cf)
(br 90
(k 7 12 0x10b2c31528b010a0bbe160c6ef20a8f80913202ef2028f499133bc8a84bc4ea28f67ab4214c244532206574887d18499292809373be6226e77c6cfa914989498e64d0476a17311da22b395ea449c95f4150b014483d84d39a44890ae478e699073ad9163bcae7d58a6c4c856a02811a6458e69167afc87a724c55a136478672b52b3bcc53244c49c04991134988b47ab5023bc80a3c80a6d62c5)
(br 118
(k 7 14 0x11b141898992271b47c3c5049f43e264648ccad1359a5c4789322b0320645d5f398938dcac2e47387d0ca191b49a3c8dc4d361268f6b83fd7c8da1c4c636bd2a24b5195898246e631759b2410f1b4a6b65151b4a62613a9bc3c4c89f4ec2daed326e2a48d809ae4551364854c3ce62a44aae444572bd10344d1e5ca653ebf)
(br 139
(k 6 9 0x22644d36599af0b2564f8cf24dae22a8f87a3433c315629377a264ad130ef44a4c77a270b59a5c59a26a992d43d374988f0931fe56b335e2a3bcd714120acd13858a32929b1de6b9cd9ec9)
(k 8 13 0x324c50c54397b0b2228cb3c678d7858d762c1482889afc89b4d9e2735b25cbf628b1274c535c77a5cd30c2629314eafe162c4a3b144d9af0b10b465de47a5c13aa37791e1230b44d0f4d91943dae8d0a38590344d9e62afc33d7e6bb4ed69907d5f88b45469a651e44cb90c70122694c2d661748d2b44baf44d8d347a64458d72cc9b37c041669734e522e60a26d7a26c399a6d74cc2d12192ad35c204894bacc4b863af592699f499498b323c69b5cbf10121681829f417a82a4491a27014d89f4057e2170f1722f50544c056648cadb4c5ea0a94acdae6f04f9f57e21f15479ae994e90f252468a25c902971364e95a60afc35c9d2b50225d125c8b913a8937c146b8ef4b867216d7469235fa658b41)))))
(br 139
(br 136
(k 6 9 0x1f73d2268a85591aa727ed79ec8c455666b864d1ccf3b6272711b2ae1e2bec943d661daab2b70f4fdae43d1b7dcc46491546d3e3b47da46a5c551e679154f61f2b)
(br 141
(k 7 10 0xc926282a7c98c3c062a4d1b3187a9c3b65a32662fb0b31aca714e8faf8ed87cac3b5365388d2d4c99f826e630b242ed077988368ee9351e42c5878ed4551f37087cc56a4b53185848cb452523378aa52ef)
(k 8 14 0x167274ac13aed2c5672d10b5898a1273f76839b5c6ba3ea21f6adc645463313938629da33c6192e8fa8c64a88b30e65ad4c934d8479f431a0473073a99665b1de87a4d63159595104dd26a66388f9b84ca4d73150c74dcb9488b32e582ed2b654e9235c8f9b88d24c49a3c4091a42acc4c926fb5cac65a4b44d9666b8b335dda0e30f628fb09155b5d9e21ec52c5de630d729d5663aec96a7a1ae7dd4c6b993372bf2ba8a3e62176b1244489745d8912c5ae7325a971761cdaeab09fa4536262915392b47ad6534d24296885b2462ad67e3161e234c5296a8ca51e2cea5862d4515afa3e5648d2915721898b123cab12b8ab2496a630f599290a0a058aab2168ab25aef3)))
(br 135
(br 141
(k 7 11 0x2cca7137306329ca429893914f21a3b148890a3bc42a729b448ef26c8f49855a058a2fcb361851e27391df3129a23ea72b0c53ba8f3753c043bcb39695b9c8778ef2d4e68614f3950d55232c59b85bc4cdacef372ba56eca1ded73f98c2c4de325744d96644d1b4590851d0ba1a6e9b23c5892256ebeb39687723c5187da268649a6c4892a23602b32569ba9e72ed)
(br 155
(k 7 12 0xed30d410c582932679214b48a9fc90b3ea62ab2109b4ccb68e27f192a6b8ad72d85d0c1da8d908a999efb30c48bb476a665a40426df6cf0ca55a9c47bb420556c56089912a469472627742a9da7390ee4551e4ad132d645501a9a3da627aa3c4c80a3d82217199fd3462a1623e063150b504eef3)
(br 134
(k 6 11 0x29d412624c495a2b414e8448ff41132bb15f40b3c4795b4d966b1968c325afb18b4160d0c283132fe461418ad0d5b96bcc678fb9e9313058a10248cb62b39)
(br 92
(k 6 11 0x11323c96acc8298aef01de5b0b0de3fc56863bc959dd8a25b4147a642cc8f938d395a9c47847a5e5623ca6acc6795623d334396bb495a5afb)
(k 8 15 0x4dd6c6b9fc9594396a7e8722693a5b4d049bee2a62a643b92d4857e6b84dcb5f6cf0c134d2d3f876ce4d3272b50c1649a65ad352622a2d6029316a7daec609a6a74392d1024a9de69c55328f13f112769332d4ad3611301135665f8a9272897792b2233f1314cb4d4e202b51329b19ebf12e49936c522661acc6289b67bed0214d80cb48a9da4ae02d320276b051f452322fcd72ce5a40444903414c47db04ad20a379052fd8651df6305db492821de425050260b14778ee6b91e1fc3ba8d7e99a1898d6c619334324690c4de60bda4acc619da525430e3314cafc11b31ada56a7256fb88a7498867a026293b311da5a9153b5332da18772cc19d9e3fafc2a743809da8f2a6a18a1a93539cb5ca48d3988d32a66f48982a793913132bf35c89a9e46ab)))))
(br 119
(k 7 11 0x61c069b1914d5ac54505324c44ca9b378c90528261cdc4e5864697f3f94c2ca6a729089cc14bf94c4c415622b58a4852d80889314ad264c313296ad62a4fc6d15ac51418a88996a661622a85a244b84696b3f22cc14cb149f8892456a46a9e7323123808878588d14662afd324fd23101989019fafd4e16248c544996232491093489933f98c2c5e8bd0a739d7ea64dd3f91c056b1b)
(br 147
(br 95
(k 7 12 0x276268b13a989f6d308b4eacc4c91313260a7488ae5da34c86c4d4e9f25a44e82081176829d29e2a2d59e2428b242a0a058aad045693413ec85a653a274c11464652145a658a156912748196b4a5469967911222a976b5c3ee2a23cb9679472274d305dac92323144098ab5262a78d82d51e40d253116b4509121d062301)
(br 71
(k 8 13 0x20ac50c97995682c043ce6e6bb3c35c9134e524de2a991e66b9056284cc4d7625cab34c6992e55a2c9b8bba1a266f809131925d8ab80d0c55b5c525ae25cc90feaba1a26f38ad0421a8888189d459e126818a88909333cb6818088aa0689a04bb2268abcc2b4ab24d030162ad44fa4646d2309f89a06599be0a1628b5a88b46c80b055644d054ac9f2720d7134ae224de36116a0a729fc4d2b82c0488a2a82b5da6a71438c8d350e2a1aed3888b525cab3242ae02d389bb429cbba691591834e9b153b481aeebefb)
(k 8 11 0x176fb35ca71f6252d753acc918d729e0a50d237d8ab192d725289acc55a9c8990d9cbeebe7f1da5a9a61fc799bca09da569dc2ed6a23449ad58a5f898ed20276b24445da27b4dae28c86ab6bb05cd360a91a342450a589294349e28cbb37ad437885262869bd222144593daed353cfc0eeb98989d13a5c9bd6613f79b4d0d6b94d48cb51133790d2cebe5153991c1446d0daf90d2760a4cb4d4e9f1da544ad5a8b5049d456ac52f8c9132445daab6b9132d42d69b1927244e9b0520248b4d4ecf)))
(k 8 14 0x42c8684c93abfa090d7dc8c50d0d445f614e76cac5f853d456a69ca626cf121898b514f0b4ad136792925a3ce530b44d7e4a498a0294c0c435294068253c8daf3f1f63ed5a62885ad53646d054a48dbcd1e07dc847dc550daa90534e527f2473f0fb86846c0e3248e2a8f6b8c5455571da8c83fd0e2a91c0c274c5458ad404ed3f94d53c4c4a4ed3684e9418aab4d74c88b204c1629192026bca69b0b1034c9138081cd0260c8d8a0912067e6196a030cef5bb6cfd2d4cca616f304c5329d8589f8ef3118635a3e0220430d03011024c532f362c6d7e21a2729334e2afb05ad0d4d11635ce6519a76b8c8799ae991e653ad6530b0ad4054790a5234cc14fe9a798fb9cc4d9f37))))))
(br 121
(br 107
(k 7 12 0x33d0d4450b09d5f95a17e41c2d822cc85a2aad6481f489639829f0de9d5e842d3f2713a24493274c53ec7d57410506529bc7d7e82a2218b2325b1f8690534c96afc5063eab85a642c52e20685cdc8a9155895ac76489f0609329f4eaf5a622a86a3c58a7c4fc7d573304cb144cd8a8f1414e92358a7c316825452d4866f1f558b1162a326e56952c71261528f58aad9317)
(br 95
(br 97
(k 7 11 0x2530b27e102cfa18a913186a6467a549da3c3c1fd3a4c89908f56933414b4ee0611c65a95274a90c51fe8299438a933c599fc4c8e29d4bc7c9084cc7c4cb3c26238a1d5247d1b40b1443c2e7e09962c6c5485d205330b3b8275531f23ec513a4cc2e0737)
(k 8 15 0x4688d1c4c54ec7c4ed1c4bd3ac717a2f54642c7f3155631cbd4ecdc2b451af48fa6eab27e160ef1f11f42d03372169f4e91f3058a7d09d5552d8f88fcd53128f2d8585ca1a34d3a5121b2d678b0cd44dc7728cc58a1722f4631dcfe4b4e246c7c3f9a71523e4bd1fb389d9b84bae68f0b11e13e9721e3ebb25ea3851a763e40887a1b1f3bb16822630b3144b61e4b513a3b3c1a6770a334cee9d8583bc6d296290b44c98c359f3728eaba429889fcc5219b85dc86aa12ebb0ce4b88d42cee9d10d4fceec5a08cf13e9d2ee5b1fb5a648f91f1298fa657623e8f0671a687a0a058a0d340cbc405032d13226f0b314d340ca59eb5))
(k 8 13 0x2268d9185cad536bb2ac2ed155a95f47d5b96acc969172653a6189d13a275726f22a5d94144ad485c5c8593d4463ec3598bb44c8b98630d17227278a8988b5a1a544c62f5b2e48385acc25d72182305726f2d5662548361c7d3f0f058a4f154456a40497c5592186ad43418b1758a3e6e27c8b3244fad42d53e23d9255ab425297ad52655b16262168aa02899131bd57412d444cfe47c5c2270b2830114189c55932f59b1c829929b82e4ee2aa46ae506234870c15c9dd370f12b5cb4d321299ba5612f439099221b3723da6b920a23d92ad11564886ae5a61435cc84a3c360a42e6e9b99826f0f41ab58624e8f9ac5452e83111939a68f14ba8a2a9688385ab42268149858cdd4618eb112795a268fa6e8147b156acf)))
(br 96
(br 107
(k 8 13 0x829f6b11217d96245d46cf10f464de4cd016484cce71967849d238089f2464fac66719b0a3c485196780eebb2ce8705379a6485195f93525f2106793f21a1c14378399dc8b6784cafcd34fc66de47d21243051f6133419a73f4f85d4d59f19b0a744988ba4d525192120aa75e88cccc90bec3391e97c5c4797aa719249a8d623ed174cc204998e6c94d91749ab487a0a20c9322e32a711f8ca1e8ba8d9f3713e3ed9e19f3f2fc2a28ccfd6267becd3888a70f629d33438a72ccdeb126620d335892334d4e9f08ca64a74192724e8fafd4699b3eaf0d)
(br 95
(k 8 12 0x5dc2cb4c3c93a5e50d4991c45212172d1761bc578582b90e47cd5dac908f93a3e8584364f0b4585053b0b0878fa4ebb4c8abc8c48d732746c34e4e91c348dc7d4e2049686321cca9d0572274742e5e4b63e2a4632664eb976a7c4c9f64b523769235388713276d5caba36a78f8a0c2d010de48d0b4590f48d32c524255e3e8da46a725a9092191bb66e2830b40442d1687a02c51f64caec4c93a4088b2748e1bcee438a0c7d434fbb41bd223b9164fa9e4eab09f2ac9d939212435521b2d11f49d77191062061e4d5214b519338d33bdad322ac96d1df627c8787789869c3e5a908d388a649092f47d2788869c3e5a9d76887cdd2126e4dd0d3caaa8cc7c46469c36ae464d388c9d4ecf)
(br 103
(br 83
(k 7 15 0x93c350b45d1321a1e66a858ad1eca34d89326aa39dd8b0f11f23f3f49c47cdc9a88f2d69ac34e224e8fa6f6b10b9ba575921f3562d5c47a3e86c45064dd2726693c444348f3890f11ead62d5d57191330df378c9274ae6a157132563166f19a68ab13589a3e7305082ce58a4ae32fb061c3e6e3ed139086723288a1b5721a88a3e561f445a72c513f0d2023b511959059ca3e4ed3)
(k 8 12 0x146d33248795647d0f4389d21e7dc368e0c999887992577dac4408ed278c91f676c3ceeab9b89ba57191f68cc4448a1e4f8a364cbe2e9b202879374184c9da8334d464dd01067408993bc3c93ce556c51922ae775589b3242466eab8b88ba3c51e1a9ba0c9baad8623eab13a86d1c4993647c5c5592626e5a1fc544ee324ae9b10249b1673377dab44d84d93e611573bc148b18a31632990774d93eed41862a32931214150d9ba2e9b7d81f70f4666e97a6da63b4fb04c9deaf1f096beced2791644cef370992868fbb5064150147c9c4891e08f3ac6622abc5d56b9))
(k 8 15 0x2b6b31731f2645597242c43cbc4e9728dd1d66ed23e3b50b1fca399d66c31134793647c6f2eced03fcb59282d442c59217cbb37c9c15687d6d1f96c2c85a3f1959c5c6188f4351b4f8de24c548fe47b0df61fc5da3c4164e9190b4ce329f5589bb0c4991961bec4d6ae27e725549c84e9c4c55dd0499a6a9bc66ba2328f1dd5a0fe8f6184fc6636ab8f8bd21a47a7c48c8fcd55aab20a55e8e126a942c2727949b1636b306f8d91b4992326f1b5588f12b76c6d3ed311b203199b8ed202275dad3959392730b0715591b3ccd49bc663ec387a9c878a745e0a5e8414df17041cee3223e0aa74f90142c58c5d922f44788f24e8b88f999be0a9f037c5d1ec95d823291a3c80c6d4e9f6989f2eca310d41992ad28e85a2e8facc43464c5e6643cc98f94d26f0f47c9c90f2380a3c23d0d8784ad1f3382847cad2369a9d86ef))))
(br 136
(br 107
(k 8 13 0x1e61e7dac43b4cf5f8995d89f324fb13d9fc8c23479878797dd4d628f17a58899933a88aec7e7eb18c9275f84cc6511e799fac499b3df669c341529f1277688399a2eb18c856a168b16317649f6c7272a18a7292ed918b12ec28eb64ec76d4d1e571da538bb5f899ac4bb3b4a747d7c2661626562214c72c5da1e4d353a7c466a24cced3c916cf9393d27c99b3c54e4e4564614c8b21b5199a3e2e2a2711461c4a0a8ea2338932c4f27d0b12869ea8263a44ce106b13cbb431c91ac4ce246ad3ca9cab9413383ad05393ca663eab)
(br 95
(k 8 13 0x18c31c3c7694e3b4a787863cc6027b043c050b459f6c90a34e823e4f011070b459231223caed6a2267b5384fe3eb912f48d727b08791a3dda9f13a7d9237694e3ec1e61eed236aba9e3e1227f27485a028b122a72be2a4792053eed93aac548a93f855a053a5389fa9c43a7464902a323e3ec314e8992113b318785cbb469ad45a95afb978972d4a730c809928f0b540992a38f848c64a708f5cbb443c87a8c51b4d02b593b3c46446a3259939270a79fa4f0b47c93a3f155689fc7c31898a87234fc9d762868f9f61db3f919a6b923e93c342628999d4393827ec28d13e61d063e3ec27e8291a0c7db4e5e9d0c37dc6e8e34c2752fb3c2ced076c64559e4fa3b51e7dd2433ced9fa364fca398c7710b9aa7d3b4311b8599e0713ca3269b3cb2abb0b4ecc450cf24d53113f414e8a348d7228cc38dc7e1e99)
(br 103
(k 8 12 0x264c9192bb22eab08b649477d847947193262eb1061c7d562ac3cc5c47b0c4ea663208f63d4487c2d195a847c3cc9d6a8baacc764825e3e8baac288f2546329d2568b9192d4799fc349991f419474fe26c77dab424f3127b1f558c34e8639e49b7d8c713a9908f99a262458e45ac6324acb569a9c49e865463e27e635451e12629ced41c7c76d0cb5879512868f91eb522d924fc95c344c9174314e5a9331f0ed2d6a24ce564fd3316a4cd4f518f89d0a741cfc7694e2456b5189a3e3211eb52568691ea769864cbc1172f4bd0c3291731ca3a2e97a2d929b122a899335087d153a458244f6c7106a79f831d1f334bd2ba8c6451d2e53b4df6b9)
(br 99
(k 7 11 0x11713a30c34a9d5b1f09f4be263b5012e42e53e61a3c55ab63e1724d95b1f23e96b51274be862ac8ba7e26202b313ea72e461a3c4f89995741a9d5661ab63f1912f30d1e4bd6615a9f22e8f898b52ccb916a227518b9868f16a61ab63ec913123e2e23c59a1c56aac47b0e3efb)
(k 8 13 0x1f64ca74c30c358926514f224cab30d3a50d1f42c938dacc50d1f479365149d11e5dad4978ab46d0a47bb433a3647b0d662331f2262663e2d48d47857e268f4daec8a9565151b648ada568dd7d278791f8cace2e9f09f23d5630e462568f0ce3b53347a7e3230c7f2568f7d84c89913242d5a79ab8ce24e795451eab13e559872312619d1b5587f2a586fb09aaad3b8d8235329f5d88f46c41cfd87198f88f2e45589f479e45e93e9d2168c88fa741e63f1b54b0c5c93a3c84c6b70b236365195f4ed5347acc2cc8f4f847acd5661b4e1ea7)))))
(br 141
(br 95
(k 7 10 0x30cc516a61c044064629c5785901314fb5592742c46902b54f91f4dc80a05861870164a8c809f625a8cc04b50e6a74f90b31462beca75590109aa1d4f1f18a31516314ef3761ab451ee224e9f30e62137a193798c2c27d4661c7c27da661d1d3a11f9ab0c7dc8c61d1c27f3169a7d4e48d0f0779ba1ea3b0d8a99)
(k 8 13 0x51c316870b3ed1710144d0aed166c318630c8591e44c536aea3d6d0aed5985688f2b62a4c5da85ace2e9f1053ed8642c8093f3b3ec202978c8ad7db0e3e2a69da3c57d1a55d472635b858ab06758a4d8a85090b152654c772cd5613128eb348a14994fb4c8b8ed958ed7d895d3485cfd478fb0e1ea7080a9c9f8c827c9342c2c85c5e1e244a72630b4549dc04bd5a85ec05924550116ac92022149953a7da6ef11f59862a5c2d5de932021da9748acc3bd664650549a9d62162a7618a720229d231f55893117499011de935a9569b25e77a3eb364849ad461a9d3e4042d5de25cfb318b580ac447e02c311f5aa0a9f126404935a889a3e9f24d72202935989f24c49acd62c9478a73ec7794e8b9f69712e29d6a9f16a7db0c25c9f2446196a7da063eab1de42d1211e77a2cb530e023bc61a3c9f58b255ac7))
(br 86
(br 151
(k 8 12 0xc913a5aa7c25cfb5888922a9322e7dac592d710142d167d88b116505329d4fafc41859c5d2e25c20b133ea0c80a163eafcb54f83a8f64fc2c45c54454f622cb54393f0111544d162ce2eb164b1c82841ac632465136489b0b12e926970a324c1e4a69ba8b262e09f24e328322623cd73bce6419269722a45513204f6bf4c8489cc2e50648519244e6971021cd924b44bc85515c9195453989a6c4092112f515c9314856112240d453a937d88f31ca3926910c73d93e244ba18e9f648b949c045f851afe1625b157789362a056acf)
(br 161
(br 103
(k 8 12 0x10e63a0c9712d40aac5598e44d1ec910d0779ac650620c5309d9ac645ca1b2d4b8339ae3bc7d0f25a815592d12290cd4810ee298c54349141965434f76b5fa6421b4725863a44ba09f63844c651e49d57016484de0293a573924f3112733937a8c5428caba8a1677cb502b5086a1cd731e3231e2626695c5513a389744c4b8812792d63c566e465352c455a1a9bcc42e9032187bec4e8779ba1a6388593519e1f31157214c83bd0e9d23c832ac7db1d621013ca5b1f22afb22a96c2c25abf2d4299e50e33c3d02c3)
(k 7 12 0x3bc25d327db5cc708a962d72fc3ee2ac7438c785b249199248c939fcbb31422c8aaa3419bc2c1dd331f5f8fb216bf49c4e5925ac7d8e1f71542c7d98a85c3c2f8e24cc7daeab0ab216bf4090164864b1c6baae6614793b1c85b5d1628e5063e85a7458a16d74c91942d6a9f1150779bc2c3bc7d7e147879378aa166721a2fd3a2030f2024096315a99468723e85a1a777783fc550b202326823bc7d8ec3))
(k 8 12 0x3ee2a85b5c26c8b1ee16c716a6b84056b1f44d8e9f03ca9e1e08321e919e6028f10b9f9013c9024051f370815ac35de42c64c7d8ec324e3151542dae18a81216c918ad709348cce3ca9e3e48d1f18a80c9c80cb61eab25a43d2db594e1133cc166641441c3d861132742c49c0477a448991f44e160ce9323d8a0f3374b5de815a9132163bd02b564913122408812268a9c5929b21a31d3f89cd4448e22d47940b15f6cf)))
(br 81
(k 8 12 0x42c5ebbc274b13796a2267f1724ec2dda41485a2677d1437864ac69ab98ba7c4e9ded309d0af0b21eed0b93796a2a5db015e90b0b93a97aed6484c85725b1f5cbb422ced2e8774ca753ebf087b14c9589012022c506c50ef80a3d6a1013250f40bb487a02b513a40a657ecf1660994ea7c205da4cb3d7e23287bb4878939b93764c5c2b88118d26fb58b5c6185a9da9f0c39f8c369a9e1e1a6bd12962923698815ab0dde0698cf6b40ad43257a9b1015ab149f9a68296aa7678b319ebb3244364e314315a696bb61e2644a98aed8faadaf39)
(k 7 12 0x3bc08f1028398b156a12b8c9f68b26d6234c7792f192c489a2a8c93f6105d51c9f469a621e8ca0d1f3bcfb4bc8572cf17a0bd24ce69b1069f58b5c4c48ca42ed918cf1062459e5d1db235c93131469ac22068343e62cf5a848572cf172ed1414c491a0a8ca825062b6141a753ebf))))))))
(br 107
(br 136
(br 134
(br 154
(k 7 13 0x46412e559c63ef1216bf1e2a7056a455623c47a7ccf1576791e970266aecf47ca647aae32132cf1562c4b96794c67a3c5cbcde22c4b969ccc4fe267b89f2fe1627c2657ef31ee9faae3f4104788f5d94eab9f83dcfd9efb)
(br 82
(k 7 11 0x156bb0ad5592334d6ea725a29cbb1e65bccde24fd172ddf627b1714f3f699fc4ccb3698ad20d1622e91bc4d353a7c5b982698c19e841bc49fbed623ee024b5197ba3c51855d04559e6799188724ca725c8328e322829fa721c6a317264a778c7c439414b5ee28f2d85880cfdf6bf)
(k 8 12 0xd32fca925a78ae453ab43e95223d7224e8fa04b956aac3ec8b3c572cf1a615a47ccde29693f7dac4418549fa93ab52e4fca0c7d2755896b3d7e0f35fcb447d565fd06169914e8b86516f3d26e66132ab96858c5c4ae4ea778823d727507949cf70e33f53ac63227f013dd1716e4f88ccfc9f58a9da616f4713d08f99ac63269cfdf61e44ccb447e669f93f9693f47e82ab23e93867c9cfd12353ade66f1162938c12e44993e3c49f53ac67ed312d5ba7efbb2a1415a4daae6642d3345e5a2ec559335ba9c99a2ecf78826e7eab25a99adc51d335bb3df695)))
(br 92
(k 8 12 0x1574132499b4cf110b33d164c5327dcb44ce324648ca2e022accf1235b90f8589faae322dc9faada6a79e88fbc49193f699210cf90a2d9229d1f78cf4589264c8fb2656e1f68f5599f2db2a1422d233c5179e88bb3d314042cab7678bf80bee5a11b5127b0f3ec4ad1f9ebc4988b7bbcb5da950599d493648465330b0d331d32935886497f132329ecfc53a170f126464774c94f1f559193c48ca5b0b2c48ca2c96a3258a648c91978a9d3e116c94b44c94e95bc44c91fae87d1c4ae9d66719151978f14b68e163614667efb67cd4978f323cfa48d4e1fc8f9993b505611566492645ccf3d2fcad8f90f25a972fc8bb244994ed39593b4ac3d96e4b59f4745df715)
(br 128
(k 8 13 0x87a947dac4699f6b72fc1dabf529261f696a950e34cc92fc216464ce5a875b8b1246951274ce3a48e7aa528297a66152b727c7dac64715b0a3c549414b41f5a6b121e3b64e8f823e32fb11eed11958a9e7f754288ec8ca73ec4fe4624e8187bb416f3d2fc87a7e9b48cb52a49d1f27e87cf423e669fc752d52891c3c13f433297f2747e2aab0b19684faac64af476992969f61573f53632b1428559f65fa4447aa62a11f232468c9f71d1925f9f71508fa1cb54ac7)
(br 140
(k 7 12 0x4d4f44ec4fcf54e11efb29ce2b13b49e896ccd622fc9f768ed4bd537b8bf47c76c8c3f68247441bb52d2b67e9ebdd560b14fccc29e3b1f12338bb5e23dd1d1ef2d07b91f2fc3da3e475d1ef2d38bb58ea509f9999e54ccf7b84cbdc7d8934cac458ab58e2668fac45393258b3de219f131f653a170f26629e7f1f22619e710a6ad19e8f99bdd5735)
(k 8 12 0x21e5f89eaddf62dcc90b776afc17eed91d851e24664c7c5f93f4dbec4fd17918c91da6728e3e48c39c3c42c5df73d12d9993d8b923538bb22e9fb3df61174d89b4ccb5db315591f3ec45ca78fbf413f2bba91fb2bb45b84dadc4bd6ecf7d8a313ebf23eb3226b7768b3246b716e67b054f3d78a541e4bb7d8b75f84cafc2c6c2c90328f2b13267a26b3f456c2fb4792d2fc44d16c907f23d628abed8e2648593253d953526629c9faee824f6471313d456461f5921f49929e831f1314f67e09b2dd2653cf61e45c9acfd9efb55852aec54626b1053a95657ec7c5385b962fb13e1e56ea7b2cf5e2ad)))))
(br 121
(br 139
(k 8 13 0x15512d58d246989526eb142e5b311724dcb964889254b96989fa4cb155cf4999264b56285896ac5e22be8914ac113eb10a521563492a258a16bd69c342e446a8c5291a113397eacc6090d58a6de24f49d15af10fd78acc78972a3648264b13e8e24dc342f5265353d4ea54b912626d624eab5571f1722e45c95aab8f91f1261fd7ad386c5407940d0426c9e4c486d4440ce4ca2669faa24f456462a486a2a81a0c7d56294ab22455ce4448935682d8f28f1fc6f4d8b128ca0aae3f0d788a32ada6c5)
(br 153
(k 7 11 0x47c9b04ea6e3ec925a4ea3a04ecd5729f09956a6e3ef10c967c2c2e5a62e4ab8fc5442d1f9689f26c5ea5c5eaac5596e2553ed38e84ea7c9718ec92acd38ac048f8992b4b19689f57c214bd91cfc214ad439413b8994fc7d5627cb10ab42b152b0b14d8b12e53e315571f78895adc8f0b13053ef71625e871558bd0874d90645b053e1272b5bcfda70d)
(br 160
(k 8 13 0x25e1729f93c2d1505cbdc55b150a27c2ad8b3f08aae4c52b6af2f4984e98e891ee8289f4bc7b93abf8aae57b1309ea0a9f16f2985855a1426eb727eab27eb9498890de9fae57b0589851d7f232863881664593e9d44af6c32725a2ccb9498c72e57b2f8ac044b57e1ef571ee2ac55a4d8b3f4a62620262cfe463146997ef795c34869722fc5fc344d5155fae456972f14f878acc26d3a78ab42ce6ab964896c2c42c050d1722269d56cd45693f15315562a49b0b964acc869e2429825ca7c42877388855c98aab378568bf2ac5fc0d0b5ccd45f956c517e428bf3066a1dc408eeab62c35331f)
(k 7 13 0x42c287274de3a4de1701434859ee49893c04c5828c578c4c85862a352d172f18f89aa0ab931478ab62610b94a470523ef109b8f8bf85cb61a43433d265ec4c0c12acb9a8a624a607555f90b1565fc365a09aa0d7f032722fe6b0d78c7ed699))))
(br 126
(br 143
(k 8 14 0x4c957389470d08519d66951654a5153b6c21668b99ca39eae4429323b449c5cce51b1424d3213cc7539218bab44c51a304216b92ae6a94885cd61b510ab3b97b31b58ab484519325ccc5dabf0226aa31c49aaea260c5d5a45c28ddb350ce3b547155cb24998c776863bb676264a7172ed059bb57263cbd261da8aae53e54449b04638a35cb262e1cc8324d0d1731515a54972c56789dbb45c8a54cd4476932428aba658b3109fa8e2e27e77211da9484fa9d333b67628c5999cad8ba45571912f528ad3053e678b93143b9c4ad14d5646451a7c4d49a49aac5d9352557e2fd195cb3d320855993eab0991269560b3d4e2ac5c90a528a562c65da05b1bcaba4a54568a48a3a8a263254455a8e1aa51565689917256a4c9caacce126ad97893324ab51d5443936294a74989ba95462148999ca355b162ef1)
(br 129
(k 7 11 0x1354ac5390b5b93e2e59f31172c913e4c63a0a71bd8ab727e263162e2e4a767bc4132c55b92744d9e08b5bcde16bf11e378314a744a3e2e10553ca5151724cb142e499629cc314be1e48d47853cdcde5fa256e3c4b94f5154f8549321728945b14998a78289962cfc24c78a52a3a58a737c5d9f19)
(br 94
(k 6 9 0x2fd131da6798e558d31569585844e6ea71ce0b310ed12faac2e6213185d5642217314860a133b0aa290c4c538c92fc7b4fcae2ab9071a0885d057e216890ab2996f330895bc5da70d)
(br 73
(k 8 12 0x4549b99225349789a71709f85cc46294e4cced8a897bc45b972d38bcac45e7e45d9e1569b8aba0a2ead067bb66a8aae5920cf55ab4558ab4098ec50a798ae60a51c97a2ebb1494aa625cbb43796e3b46f97a2e55b15e3131270c5a0c5e7e18a9acc5176785ccac5bc5da651d2b0a767c9c62a720ea29cd362cce931778c343dd273bea618b276782ad1f331568502d8def144a95050791a68978b162e4a4c720a294e351172910996294a56b04428ad628c52b54af197824e89aad1e77d4c22cc193b3c2a4ad2ccb97b88f2e4f1428a52a4b9172b337877a27413b58f2fab81666f27d4e4f51527e823be6623ccf76c9c2a2a73051e4f86517253b159e77c5e7719)
(k 8 13 0x1a7171e26493e2e5a72b12945e8214ec127cab698cf78c3421aab33c20d4e9f938c5146cf2ec69a9e2f192568593d8b8d30cf8bbc61a2eccf172ed8c92b24f0d05b956c5938cf16662cbdef190ab7b8789729f2dc7baadda464c9414ab67c4c2cc2556e2cd4a5b14a4cd135b9666f789925055669c5e92771ee3c61a25f331e2ed156f78c8414de69adccf2be4f84fbb67e13f5f7b87719276cfcf767aae261e25b1bc9e83c58b0d27f1999aac999da62b4e2e42d0d216324f114ed35b8f116ed34f87b9bc9e976629da7ba3c9f55c4c5d98a7689f266ab7bc66ae42c95a7b171a678c342949f538c5998ab76c667685)))))
(br 96
(br 134
(k 8 13 0x29c62d045992717085a0d324ac41ced4e4dca0c3c5992727378bb33c498deb13162f0514e45cb75d88ba559e22e5b24c2de668ba156219f1f11f4d94647d2b49c5d8af125649a1629d3e5053329d6e136b129449a8c4994e58ade2ed31624ec5191f17499172a6a3cb56e21453b14315273b16f2d67bec498bf67905898cf858774647909d3149333cee33d0b24e328323e7b976678691467762afd320ca56a570523e2dc9333e4e91a56f127624e7a95b4c1bc872469da7cb74289da14a513b33cdac513f0549c654e232a524c8cadd131064653f0b0bd5d98b23051c8d0e4993f1fa088f3bc47a949f09362b3c4f839926a72ed9e24e935bbc4439264f84993a8f14e9f5bb4e6757)
(br 130
(k 7 10 0x78a9c4999efb0939493e3ec9aa52a767ae4958c62fcde3ecee5891325e29d178799f2b499294ac4dccf90bee06c514e4fa1618a9d1ee8f13eb94984f9730b4a67613f2713f3f2468f4dc9bc2c459372e53210e5bcfccf53ca6071913a4653e8985ecdc9d8588ea3227e76851729313a4852932af54e1465388f49cec33d2f90af49bcb5f701)
(br 154
(k 7 11 0x918b93243154ef167c7c146cf629723168224c78b3d4f0f192192ad3145fae63f0b19e469a610b5ca7c3bb3d7e266ad64c4c37906539924f85ca653329d9e29c4eb249991653a949f10353a66cf2d92f1ee9f13299b3cee1772f06f5d94f2305994eef4e9730b27d0a0a78793f3b21e4fc2c4c94e29d33abb3c4dd13ae88b56cbd2719)
(br 150
(k 7 12 0x47d0f13669a571721643df617634e5eef8bcf433e2e325de33df629499a168bb247db3e6e08f958b1aac5de2ad1178fa1645d0b5b90b43d1722e87bed9eb91621de9b28c9f678cf27c933a823cb93bd6e4fccc4fc7c5cc2d0a45c979de8fa52859749f52c6442a06858a514a9b24664885255a6b727e66276a512f4daf41368521e95a689d5eadc4db3df701)
(br 142
(k 8 11 0x16e8511e49847cccc69da2ea51374291917ac934e6610ad353852a744ee4e81a3df7010aabc45893a52b262e1262325b4fbc54e1ec9333df6ad14e13d789a6a789869c4e661a74919229da73d8b89333c43d2f49837a757a24cbd40d9f3d0b75d93967d25f609b16ebd648b769ccc2f4c94e89b9bbee0295136538fb103378c7232731752845d4f0f3ec7d8fb879198bb4d262328b94f0f1324693afb1034cafd6e1dc9314653a0d0f2fc2dc934ebed9ec5)
(k 7 12 0x2fc8fb248b8b74e5437da542fe3e3ecbf81926c519eb910f34e2e33d722dc8b21e16e67bc606a745d8b2922609f93926d3538d348e6644d2148df70123e19e8d818789926793f1f40c3e95a25e9f5ca4cea29c9332439a46b713b698a778a7d0a2069b08f2d90aa70a737b3c234ee4dd231cd0ab719e4bc97b3c8e47d2f39a4d8a077329532c87762a75374a54b19))))))
(br 91
(br 129
(k 8 13 0x2830f18abf08098d1e54d474ebec53ac256890b3d0af119e3c68e8ca1e266172d09d67867b266643d4e43c67afd322648f19e4057a9d7d8aba64cf0995d99e9503da559ea778c742bf376497e878276c23797a584b967d1df71504cca494a9c8caeed63ec4a6d6a7679130ff3722a4c53a5cbee8e151539654ccc6170505893785a151507d4ea6f058c8489e33d0b133df62c4cf648b10519ea9de28522e7d853a74f15d8fb29d9e10f3ccde17052c21fcbf126fb0f2a70ba6491e5fa2e6f15568a3a44a915387a6e852664ce6f15809172fc22d174eb24455019b8474ebed2a26c9bc14bf04d9e53afb0a78788bcde0a205f6b12327d847cc52b233378297e991318b9174642fd5b13459217d8b153bc58b4d)
(br 94
(br 134
(k 5 6 0x1175043786f489330509b48aac4890b217174cd12d3)
(k 8 13 0x2ad0f44c38923151564e8ef48848ce4528cb292822af15b090a9d44cf4195552ea9d4285453953cdc539cca09f61cd3210ba09f77597a760a4cc8ba26ed4a45f9a6488fb43cf245d0f969610a34d64a745fa164e62e87aad2b311133251623a8b5490521e8910ac929ca939876a54a50e64594f0524469aa6524b477a1e2248ea469564dd446993151923ed13052667d87da5444a165a48c44bee3a225338a889126fb82cbc226c94a8911c62b4d4e8bf20a5fcfc1c5364f50a4c69a9cc3d570112f45d0b4591343d26469314f443d0b4ccb498a4244d0f80d352a0d389a1f01484879318590f80cb50a1269928221741486c24a6929d13e3ed3a4854e42d3343828911130129222cfb5fa56712561aced3ed7f4d1f65589d2861f46d2ae611c6268b5f8931fd2f69893a4699c047146d862ab9))
(br 150
(br 66
(k 7 13 0x2e4cf1e2256b15c867a44b13c6921daf119e9996276d3662156912c52f9ec5c9b9314a97212258a5f172a6fb9e89b92b3d76c3c5c8ab13337286b998c2c7692f9984cae4ef85c6467a1621669c5cfb58c3434ebe34d190c70f47956232fb4cd7210b45966ed4cc43d4669bee6e3ee1b01)
(k 8 13 0x22e9f232809de912b40e29d4487125680d35723ed5b150318f14ca2632868992ad5a80a944f62e45e561de67c550f7d8cf868ed3ec699666f80a544e89b09b77c541f69b80c152243443d36b30ca9f5889f1165988b82a757207da4577050b322d23150f18b8b97dac55a4349cc0458ab43f8c67152877c2c698c6fb1235dc5c87aca3c53e3c672ed4a96c4a4f1435222357215387a2e8698c86a1e8ba8c76a1642d0f8090f4050b9cb4d2a3ec78ce476c3d0b0e225ebb4cde3192170d25255c054a1e33119e4c616b943487a167dc060a772168b88b9f7311224c8a3c5d630d4060a1124da448bac4ad8a8769c5013c52a22b1901961e914d8879f46558c042c60a8aab427e962cc9f58ae41df0b43e6226e0295a685c9de8ac643b61f0112a82bee5e93))
(br 73
(br 171
(k 7 10 0x18a993b4315322629576a74d312989a16878f111a3cc3d8a266ef3250f8a816dde4fa9e0ab121a3b476932f12569bc14ab898d30ab89bc453a03058e92b49d0b20b2f8c89927e4a96695a9c18cb38cbb61e85)
(k 8 12 0x1170f11059bb24ab89cfc3c58b2720a2052a204f128253a567962c3c938fb34e663ecd343e56324588b34e92a79256d39bc548ea563ecc92ae263b4fb1a633d56851f678b164e5ad5387847bed0f11e45502c91022c61ad3099988d34550245522ab1054495a4a98af18bce4254c58791343de243c76c5c0cf0f4ab3d92255a61e34b3ecd320269c3e0b2f20a8a8c926ef119efb1419faae263be162934b2035316b53a8276cfca9a56d3878484cf95a4f0524e2b47dae6571514b19f37648852b44f67e77b15e233cef7d8cf10b3f55c4c4f9df0b0fb16278952a7568990cab112b4c9f681629314a93780c3e9b65))
(k 8 14 0x7d9a633d92949e3130f194c5c76c3c879f669c342ed018e87121e9cc041c632f176a1aa522e5f83cc35f6265018c83795741081318ed399e61e4347d9db0f2731778b149ca1e1126798b398b880c3cfb13a679771397887ca657050ad4652b48e0a4fc648a755d763a44d2b22f3323a8cc9c54e4e9596911355cfc398a7599e49eb4e6e465e30fa683b61e7921e3b62e4759ec9232f111367a030513d58847c65dad397876a0a7d9e4102c53b5013ca0aab102558ad589dac91f68b9daf127a435627692748d0580b4e720f134cab9ec4c49d319ec3c0c71343ebea6931558a7788891353d1e226556c576c646995629ced78878a9c78bb61e33e031d19e8592724f1922693a2c69a9e030522695916224a7266b169c36ae85)))))
(br 86
(br 151
(k 7 11 0x454c9126788ef44d933320a788854f9152770b6485ca5d268b20a14c6319e39976690c5679dc89a4d2e1dd2d0c71f5fa6485976678b3878c52ec4fc7c5892d8f98a937888aa6628e3e8727c21546cf1492e6320dc8b1cc8fa168a99e6e4f50b4561e9364c5c518c54988ea32936785cac44896249b3e5afb)
(br 161
(k 8 13 0x538c532496ac5f64c87797f3b414b10bf45b2499859ec6291e0e319454fb638fb4091f415e24cca710f9d853c3e06fb58840d628abed928710b96941282c913a85afe6a8a90b829153dd0b458972fd3253a7c919157d83151e4fa16262c4c52ec42a9e1e10a3ba5b0f8589aa743bb14338c63993e3ba644fa9e3eab1925580e6779aa5c298f6bf06293a779aaad3213a3cc3d05082a1e859aaad4e454ab0ef1dce631cb429ce65dc0df6cf)
(k 8 13 0x29c42d3f411624f99f1709b2cca7a09175899f0f0c54c893126995893e23c58c359e971766292d5884ee7e96ac52624d2d67bec0a4d462e7f43d7624ca72a3178f828e3e49c5d05629230538b74942a3f171de3be8e4b51f5262e9358848d4e8bac53ef122685a0a42d164544f946891364f91e51ac45191ecf13d87851c7de24b428d3d33c7d159ba4e2e28c9309fa3d26cf7db2443df64fe265049929e3e29c2f91ebb192cf0b645d262931706347beca742ac64e08f8ba4c18ea733ca71f4d89f22ecf22e53932504a6abc7e1645c23d6208b89a3d02851174351e67cec8b840c4c40c5d1e4c48e9179ecfe1e67a4c1f493588a094d021e5414cc7d8aab)))
(br 81
(br 156
(k 8 12 0x3262e4facc55852a267a2ae02bb14a6784cc7d56c50a74048bbb5661dacf0ed6791eab5d91727a3eced80a1b3f27a80a1b2d07d9ea0245e1ad35880c717329e269ac411e6358aad8a851179e843dda7da54895d8539943bdf655865868ef9e9a67d14e2030f7684798cef7d8c9234a93bc2f93e77b4e2e895887d8ab8b89fc3cd33ecc6b1065558711f68b995a6a962a4c7690122eed5987da948baad76294990ae87a2e282a98faad8a77)
(k 7 11 0x4059ebf19e46532bb1924053eb91764f99e3b6027dcec1729f769323c4c98bc7c5c98a0f62b9e25fa254a1da7b6488f992969e23c4b947e32ed4f9dc76887b3d761e2892268792d7da2f3d22e8088f3c5da8fc656245cc95ca143eda623446c3c973ed761f66511ec5119789f63c519699f443d1376854cdcd38b93f34d2d7da256243c44dda9710f465da4662ec934c243054b512116ed8cbed7293))
(k 7 10 0xbb2fc24c63a15624157a4acc4112a55f831d12a55d8419a644a1434cc79a8c782a4d631907692b465273b47d522fc7712e5fc7c90a4d4a21463a4d62c50c598a32255551dcbf13e42c665a42d19233492332d226879133b50b8ca4c39896c2c4fc6506465271f9a858d1c5fc2cf70c6bb2167ba7c31c699ee6358a4e0ab9))))))))
(br 119
(br 94
(br 96
(k 7 12 0xd320ab7091a36b796bec43e7a82acc878a1ca60aa713a10a654f9414e41650a4cd2748cca49d238288520df76113a24ef13ed23428aba0cfb52cf54e45c378a741b3c438246731737a8c699ecb720227de24048bb3da71b4dc34649a634d8647d1b7d90b26e4ec5c3ee1f0102bc3d8634e2f293c67a45cc30cf2ee8a9c9339ebc46798699b4c67a8a2dca79ebee1a95)
(br 126
(k 7 10 0x28a16f1b5a873828a7044c7d6a3c4d316a91912b799c6d2b310b1105a4a462a34c2de671b14e99c1662b90952365ba6c2eca65ba256a194539dc8fa2e91a369b788831129f1ee91698a0c54f74a57f0d)
(br 91
(br 128
(k 7 11 0x44c3c35c8c455127bc6c4288559889325367d0d64d896ae45c9229b4b9392e60a414852548e9558da6d933324613a39a2a8910ab94e60a0e71b5fa9c4753a878b92254d8a88ecbc2347d8ad365a14a4a84db250b1d12f4292a2254b2d133af88926e6f158dbec1f6364b52a5484367224e369b488a0a931b23a4cc7fd8d378ad842932d97a149690d8dce512b5)
(k 8 15 0x1157dd8496a2b410fb4892948c85a27333ede29512222e7da154122e85bc65a292a1cb448ca60a12e4692f5f88987d044c889a0a462ab90994f97610a7925c59a6f0f2ed1207944c3c8dbece2266fb2ec2edf6a096a8913a16b49505131b12a25d052d5133948833e37650f33d25a99a75e30d0854e9524c92212246d929b11b6490d0e71b5fb3ca73e833ce44d90f539c40931cd4f0f21e5dbecc9a2a14679762150d4b616b5026cbb24cc3454b453a6739328539e499cfd2d399333ed2f4ec151213d8799297a143253a1f4c9858718b88924e1e1e30f3250b4519e584bf4e9454b51229ccf9589fc2ccf97c157225a61236c92168790f8690b3ec649f7338d95c30ae48b8c99987919cbb324917da7487a522529e9e54e21b1b45d9e1e4715d83ed92852ea714ebc52b31))
(k 8 13 0x414bf2541ee9b31cbf27e0a13f618aae4399e2133314a896becb5808fb34c8aa16bf5c8414b586cfc1a71758acc399e2808cf0d337c5e1a9b1a6618f14ca5672a304359e80b4d3e31c4999e2c50169a5d7213749922b521680b2480b4c4988bcc50164b3d3624c989014990d78b3d4e09396ae449a3e24cc985cc48ba1642d3f0d12e6494e324895a9f701599010decf254a707dc048bc3562b30de405a6b922a4dca78599e24602bf518bf078a4d9e952aa4c52a0c748d562ab919e14d2319ea35fc35331b))))
(br 73
(br 126
(br 105
(k 6 10 0x256a707d2463246429c8967c6e6223e1ab521a46d0d53ac42148bc148da32cf48867c651764ae446d2b5394a20c4191b53cad62c5)
(br 120
(k 7 13 0x29c8916e951175b91767ae42b5864651b679f44dd2b4ed338ca261e62e4a44656a5cb3e368f22624f1945d1b94acc618a767a264dd338ba370d25620cad868b7898754acbb162ad8b85bab636c52764e62e1574ca2e675d89dad45ca658e0c98d8ceb917262939237494493f8cad59f1f)
(k 8 14 0x11b22aad2368ab148b8ad8dc346391d4351715aa4c556e24407544994918dcc59f3722e13d8baccc333d5a2aa89b3d2145d72c9192324e22aa7d16f0d25e9bacd222369ba66cf25211ef75d88361897a6ef74a5668516a6197645d154a5666f1065d992c70b9a6955535322e6525162eb1ab90d23c554c95c95a2aa915ab3cc714e8b91d94ace76292a6a76b524317099338b125e2e7baec5a9fe9db1c5684bd54c95c899224b92456acf0f27b8839fb0e3f190b1898b3448b729c6531c63acc308cf3dce258a3e3216267cdc45cf79bacc58a3d5a256a72d48a895c553f89d24990569f47ba3d9e25d6f33115a4c5d7226e95d841c51e9b9726f226c70b74495a2e4c395ac58b05)))
(br 141
(br 91
(k 8 14 0x67a2ec93c49c9574065ab51019499e08f3148ad56a72b10196dcd6a2af0112a56c5d92435e25b056aab0b122cf315e233ca4aab176488aa548699e33e2aad0b18e95ac511d67c056b370fa2147d26442c5cd61f50d5686b504f162843a527d0ad42c5d669728a428871455892a6290b295386298c85a1d6a254b5315324353142c5c92b290ad4ad0a11256d6d2b58b162f0f20245e2a40415b5b67833d4e0285968406a70f4decafb)
(k 8 13 0x22f0f0c58bbc4fb2022e4814fad42d5177b93b80b244488f8091722ef1202fb123195888ca034d14f3b21b174f93b22ef742d0164a14325163c4c98b87896c78a02c95a94d25ca9a1d177dab48088ba9d62202c95c84b93b4ad4eb162b4c265018c880962852656a42c59c6459c0442ae592c70809f678a9d8a24444bc45253f4ee330108ea8c409928525619da6999890d7889bd85392729ba8c3263a8580a5423b3798881809e2c55a878a7c699f61f7454b5375ac044e8815ab244c4f15a92d5552228a96ad6024049d22e9b64a144d52e5a8f11372d4645ad5522995c81166b191224b48ecde02b5096c056a8bb248ba6ea98b932501192710ce81a69359fbed5acf))
(br 91
(br 151
(k 7 9 0x12b458bb245c95a59c143ea024a95ab510516b15ab8909e317202b596cdc4588b568ad3e895ac51d0ad78c4c2e4c78291778d5d8a21d2941494a0a7d21694a7a58c5d6697272a29194049ea3280a165afb)
(br 166
(k 8 13 0x10562cad3125689b2489bc4970b58acdc2432b15b338e92b8aa26fb12b4855a26e9ea56810ca23c6595ac58a4ad298083e92a26cb132d1e630f2260f156ac4c58b858c1513999139f84ad63052d42b4b995a328510a4ad62c58784bae44ae0a9ba1e7da048c85ccadf60b5a9cae1e166972d4799bac62b4908bc3c5cbc67a4755a20a87cc487c0656129879ef314045c95af18c98e4a478a1f3d10f62887c5d732b26e45d9278ab4a296a9f85aa3cb9959152d66f1958d5c1331907d649f7014d885a1f312667dc052a22e4c9f69b21e45d9280a157220485bc47d847cad0f64c055b2d)
(k 7 13 0x82c4c4f59282a52788b53c61b1718a56962414f110d3c4a6ad9988bb1656970f123a86ad5fe12a4058b29858c52524dcb62f3705890a4a98b2910d3c68f055388721a2c58b055a93754ca9cad864c4c51370d4c89ea1a2c4c5a4d4cab8b11f4c5a9cae2f0f28e51d2b3391751d1651c87a02204918ad4c51d5b44a7a80a165afb)))
(k 8 13 0xcab127e21b3f7d9e221b2745da6c31764c50110196bec87a2e80b4d869509bac42c4cafb162f116278ad586113053c59e044b3e1b271870f0ca78c5da6c522e438ff2ab174b89b9e317649172c48116a7d90b47e2ef133840ad4fb0f758c5d1e4148bbc4fb5d91f45d2d22c2d63e8ba8c7d9e220cfb3baec6490b47d6a828ff4350654c62bc50d8789ec3d0d47df73f10f93a2e4745a9931f9f8f11130196a3d8622f051614b49fcdd0247e02b522ec912147e7e4065afb67ab45c98a4b8b17d844ad59e22ac53eda631c31e32bb073989e23ed769510508f5dc658e2328aad59e26da6b920a484cf7d88acada6c54c878a0c62a5cb525afb04de2eb14b917649015a92d7dacc1f52d4ba0a45d924dd6122a96c056a5850148490a032d7db3d5b2f))))
(br 66
(br 91
(br 171
(k 8 13 0x2b435a9c3e90513e33bc54e7b0b92b6322e4ad8285cc15928b0c999a2e4c98a20a8b45c8098a44ad55a11942c6f99c14b52164c62e8d91b45d1947666f1539cc8791d46517649e22ed015a880a5c89a328bb257243cf16287d047cce328290164a2c6288d90d54e1f2d47602b55698c789015a8b143d015c84593b1345c4c50d9493b0f46d4e47480c6c3993d31c3cf162a8c9ea6e82a164c45691f3d8b894a564f52b98a9c328f21cc639ea3e1e4cd0b224b53dc47ab4829174cde2a78cb0c4c6361ef5f8c90f3dcc530cc60c329e7a44c3c30ca79e89ea9d12f12826194553c66524b4629130d25aad0c1475318788eac5933d1295894e43cf1858a2b24a2a3a8d7bc662eb3)
(br 150
(k 8 13 0x43c4b939515e31721b052629914d8792b27c4c52a415175ca32c91e2ad99859a7cc90c378ab6169d0b94368246426cc66196689488b9264479728d9843d8ca45e562e5929d22662f708f3ed4d8ca1a0c651c5c64b0c98a1ab522e4cbed2a102b50c6fb56aec568ad43536254998978b9f69b22e7dab4c622ec912245d929b16aad399174347896a9551b3c85a464dd437f8569448d8ad8798c87a1705a08592e44d95a0fa9b2891b534c6c9044d7c6f31a5c958adcbd3656c166628c18d229b07367ab4236c931a256a0c12e4c74d15b97c148db3df701)
(k 8 13 0x43c648cf89a1e3242e994a72b72b8bcc414e79879e3292528990f8bcf431e62649e23c62e252f18dbf40a7629e61e1e5011624cb15f61f70145c56b3d9219f011465393f46e56c55ac74316822ce2e22ef748d2e274a29e5393048792221ccf80c6df648d3321c2b6662b58b1733de24cc8b4fc99bdc628a758a0248c6d6b0d25e1628726517998b33250d16260d1458ad5ee5344ce8aa6a1e0211b48a5c87bc6531911313b1748d3627e7bae65614e61cfc53a2e61cad2356929267171ef232468ba025ccae8a33cf74048919e7bae448e027ba66ad9787eccc48962f74063305)))
(br 97
(k 8 12 0x435f669a9c329e22c56a45da6c526e8f93d7d91f85896bec47b24f18b84391f373c61e1e231cb323d6349828f10f144cb45ac7e1a3ecf10f196c2c3dea69b9e30f2be33df6244815a9e30d216435ef05a1ab44fa3247c8292ba2a6b571e232a324663f0d5389f2167bacc6982666b578ca9d2a1e4c91ef190b178c3419335434a620c9ab251f1f08f5d99e2769a0c943a7486aeccfa1cb44f61e22f555343fceb358c9554648f82d5d5ac1078c9e1a266a73de320915694e5b34e2e4ac628ada48d39ec5c479762667934d4e7bc66ae29c8f2622c632b508f56b263efd)
(br 103
(k 8 14 0x6396ac525ab90f134d6222ef16288098b61262808d39c9fe895aa8c4d5e210127e1ad3029a5ca77d88094ca329da6c5589010634b92280bec4d656f126a95a02d31161a689162534b899b1d174db2572272595e29729c9c9e33312dab98c0899abc54e732022036b2c33553b4c4a98a206024750144a8d6b1b03590651b4d6213d64a5c2652245d929b5c8b924e28f0d8fa2e31636f11334ee2e31636d35388dae43c62e8eb143c4d39c88dbc66b0d23646d3b47ec244d1b14e4a9bd13315abf44f8c93ec45d477d90169ae53643447d1b3990d41bec2991f39a1a26a93c3506f113d8ba1a435358db4d4ec1093927484c19aa9d1782852537176489ca3a28cff32451a065b015a9354844d8e63fd0646c8f31ce40c19ca42a73990d41cec60831906ff8093340cb5f6ad)
(br 79
(k 7 11 0x21af7404237011018dc354ec1236b111e86898a02b54a8b510d82b054ebb2021278fa171b44831a0a893dcfa237311363f51b44c34ad11e4b6ae7ea5f191a6979497e88cd150d60cf62e02d98636f7237015a869cec34cf19e847ced2726b578cb04858f14493b8cc6d4eb3)
(k 8 14 0x11226e02c725e43441c648cbf54ebb20245d0b1231907da828929cde43c063643437a25fab31013eca725d8e45cfb5dab44388da45011179790d27b177e85326636c54b87ea371713b8da1d4e0638bc14fb0c67dab57614c41b14538895a9f68cc6c6291948d4efd0a19ec8cbfd1620c82a468c9ed4e7dab58e232ff1a6870f18d9197f8d33c4654650ea727647d2f46d0efb0a9ae73943c52672d39e93d2171b448fd8c86712ebb2329ea44ad15b47294c64f51923e43505a4ab50f1759ac4404fd5c936063458634b9367eae47b92d80933404f73d88eccd1f045d0e5b017f8a183d8ae75aaa2e16ad638fd5d825e3e3051b808ad05cbddfa8da5c8f9497ba3e2e630978f86392f1b8093d8b8c1859bc45cfb569ee4bd1b80a1d66c9)))))
(br 59
(br 91
(k 8 12 0x69538cf5c95a4047d992c14e994869017d813b1799c35297888691280ca57ea50895d848ab59e21a8714ecf80ad44c8489e2b92b6661bc95a1f2953886a4481102ad22576122a7122ad286898bb244c92b6669d6792b43e03050b5414fb8e8a310280ad451becf18d89cbec26502b517618cc356bc62e0a7266a6732524c912a387b145287322cc3568a5262b54c89143c246a7170f18bc2c529e2648c77d864a56b921aad82ccd3a50428d12b514751bec95a16c309b9b8a6a549b378c77dcce022d54d1f72f1865a88ca1f4d7d886bc4436a69b8ba543c58618cc37d96aad5d8ad2645a98c8b96a7308b2ed2a414fb4353616a7da452156ccd9f2d)
(br 97
(k 7 11 0xb534ca716a69b145aa0a78a3a0a563c050d42e5a2454108196c04c98f91d19278c5c8695585a032d12d409224b60245d017d88f64c7e72ad10d5d8aba94a380880b24fb8f91947d4e4647d9e2869194359e4dcff436032d08f64c7d5ac121a49e320f7a5ab4699e2c58b8c914e4a94647c663efd)
(br 103
(k 8 12 0x8c89f789a6b91012449f399a6b517e12e5f9e31b34d7229cbf34d8a224b9314314e669c6d6a990913248b9329f5c9052fcc95491b267194148ba363163ef122e4ee36d353883314d32368ea3246e6225c4ede2838f99c0ca7fccde21cd1318d19489a68f5abf41f7191f70d4e8829e269a6c2fd329f5c88ca1abf47d520e71b4641ce3e41bc5051054650d41bec9d8ce1bd3b4d636d353b041ed1f89864a4280a5c40aeca612f172d43048196becc62fc80ad48dbec5a9929f0c57d96a9916a4bd4346df681399194148692162a6480ad44650d9d94396bed06ad)
(k 8 13 0xf746c1cd0d539f6c13f52f08da8cc180851bec86a658a3f51b53bfc418a1a0d5a51c2c315327e85fa1c4b94e45bfc828912254312e9996c2d5ac70f604b98de31756837c5dfa18a7d8a337c5d82bb05cc5d76202bf22ebb60843a2cfb1ee808809ef1947d0e405fe1ee16c756b247b8a1a9d5a0ea20e76a76090b4c8b51330b51917102b50a3b194344deefd19282851ae5333794e25482ae50d8bb0576202b510d53b05a69f))))
(br 52
(br 143
(k 7 12 0x314de3f4ad319921e251932951194c9213c5fa60ae53ebb23646d175681fc977fa2e2d4fb43ab4c16484e62e5aa8c6496aad14ec14facc0a6ff5693e2b51e182f1538952b43ed5a8f5d8a72326485391563ce5f65a982ad41862bc48aa1a1133978ad546cf0c53296a29c8710e5aa8c968f264a3c5061a3c8315028727d6a23d93435689123c51ad4c97e90110d4188f7d88f64ab582c3)
(br 157
(k 7 10 0xb318a8da64418fb6397659ab41e2c5638f75dbf45fb04599fa60885b1c85acd5ac9073569010e641c35823f4c123d76405a616aad305669f1521925334d724c84fae4a723a86a32b57e8a71f61cd7e69ae421ad353b15822fc971927dccc25ca65aaec5f9925a91d7d9cc86a0d5acf)
(k 8 12 0x33c7bacc5d98617f0117eb9a68cf30e72a313a30c5dbed174a9175281953b0102bb0d3380a544f9464a8954eae69a1e23ee02959cadc3c576232f15b81470b97885a8e37192370d5f842d7e9f46cb75ca64808cf13a295f7015f84eadc9925622cca22c995fa7d72c109985885b2480a168b96a9f5982665eff5d8972d48aa7447aed6e2dc5196f4d29a42d154047b8ff0d9c85b9ef0da1d2cab90d9c91555442d0e7bc3687356188330c404c13e915183174790ba187318c837dd2c2d522236fb908fb609659e25cfb216c91322edf65aadc3ed2290b3c123159c90b43686c305dadca1906cf7d94361c058ead)))
(br 45
(br 150
(k 8 14 0x99b3c4f99eb52cc27e3225e892556a4645fa7c34d9f1b5ca644a823e2e954f85fa7d7230c8ba7d66c110b4596650480ad58e2167ba64b52cd3e55c2250e19c7b1e3553f93f3910b438874dc43c366a21e3e22a9963d0d8613946d2260902fb16a8b8817d9cc7da0c8d9029089f60ccc4889f60b0d9ead0815c96a137333ed2a10295266b912a4ad729912f535364a8954c985ee1f699b0429a9b1f6bf808bf55e1a4cd720fab93ed5b050ad2e52229afb1373380c54599e2063a6d1df62528bd5c2b50264d35864ad192b497a9a9b99a553a05999932b9086c5c48beea62369199a6c1e6021f65a98d2213331becb540ab59e1f68b93225f015ad4c38a021969b331f68ba666193229b334da543d8f21e53221a7da6c8f40ab576b7)
(k 7 12 0xc66493eb30b539b3c46489a664662ab9255761ccc78da644c8c911e33a7d7645c8bb2478919538b94656a9f5988cac4c5132b9236b197262a32a72c229d124ce32b56791961bf45d8f1599924f93520c9ca36fb04fd85024e602b5117998b541b259e14e3f93916a64d0d0e5361ab42e44c9198ba553e3fcc904ac654e464f18ba7d66193131e27315a3c54e83678c915a538a7192874a94d86c1))
(k 8 13 0x3fcc6202b52c49f32676b309ca02b539b3c2d50620d8e0de530b94b98c3199e835d9869909b6494a20d32318fb43825e2e635d89f1923191b43bec9087f2c49f9cc5d660a631a5c318634b9929b0817d9015a9cc7d8c92d463beca6202b5a19193ecb597a0d9e087299e44393e21c634051eb510e25b0147b2586ad2325a94e5d917598b54f88bacc4faed9220c18a8353bc45497256b2427c873984ca54892b51941ad59e2b4950b13ca3c4c8b147ad4c961bf429499378c94f8f111e4ab249f5983252b4327c86a32a72324ca523262e8f6184dbc44db243391953a0d9ec1)))))))
(br 125
(br 91
(br 136
(k 8 14 0x959e4652d51b3c449c3469a26bf18e0ef1b09599c34c60ca8aa7496c6d26ad25634c4da4c6396ae44f52a27a95a9e1a5c89ea949ec555a14e4e6bf3d3b4a496f9ec551e2e5631734b21a4ad7218c2e69a9356d1d9f170a5ce67a465014e63624d5115a4e54e29d2b3d1530c32ccfe49d9e5a57e730195843656b921a3b88f1dcc64f526ad99bfc8da020bf10a77a3a870128719968a9c048ca022bf018d972ed2025cc56564045ca8b479884994ead404568cf2ec934a8ffa19631675f95a8e4728e56879304d353ce67b0f1398097233c2735b80cb49cbb4918bb33cb39ccf52a2544f562ad12d438bf5ec054a254136cf64ae426d9e9cc068a2544abb4a2c0480ab56b2f)
(br 129
(k 8 11 0x1314b44584e9ed5a3c48b53c742e463ab4f645c54908c526cad8acdc478a75fc9c314bb29e3aaf9214b6a60f18ecc52da3c3c8e9e26291331d5a4566e254c51312eab4176c52fd7c2ec5dd7d5a8f0c97698abf938569fc4f51556a3c1228b51e626293156b3e2e33d192569bc044ea6e4c56a95115405569b91d255154e829d0b3d78ab44f64e95a6ec587d3412d9ea62897687f2f45ea260224278a55311492563acf19e2f5314e83f99f4540c057e2c4788ee5451ebb13acf2464491378cf487a5a33e3b01568958c1aaa03210bb1e6a2609161e4b0cac654ec758a55433e6280d143b61e568cf80cb4324ad99c15732f)
(br 94
(k 8 13 0x97a6243d1b44bb451c4993b4d87895d35fe10a9306f42a0a8997c048b810da3a6f1d40636936793d43451a9a52637017f8a312180a634d21a98a031b87a9c1c63a50d1b8a867c74f14bc48a434d21e979617fa267a3b4978d387b3e622369129c87b3e1a43ca0c9c95a5b4713a48d34166898d923224a528f054ecbe02bf0c9979fe193171270f11764a1f2112f4ce43050918da2e24e1f2d13187c359e28ac92aaa2c5c8ba1f2d7692d12d4869a95282a192d97c1497a1a43d2f96a160233d0f24ebf19e87cac4e8ce4d916891fe20248b3d369597f1b1275f863556574d19e2349397e7fa24679fe7d80d862ab9)
(br 150
(k 8 12 0x1171173b515488216569bd3602ff1264068e12753163479c89529301a6c3c8c88ba251976919112871130580cbc3b5fe10b1b10a18cb34d67842a0ab122e4abb5150b66989b49b3d22266a18c723285a6bfc82cbe02454679269525e5269ab387ae40b1a1c550193a2e464bb0858ca0ab1085a6a0b01978a1c35534545352608fa998d0b0116656d0131ac61e126b14cc408c62e58e52d2715286a9850cc685a6c05fe4bc638ef4312a808b92da861fe950b6b99998c44877488954c9029367ab44368e7fa1e3f8ff4bc609730f7694714787d342cd0e82cbe0221e9798c97b4d9ebf)
(br 164
(br 73
(k 7 12 0x13d31672182c92ed1f17095ae62a9c93923b2b8d9152731d2d71b9b844a564dc6c62ce62ecf2323163a8a88ea2ea79c895c7636ff0b329e7a4f52b589374ad3651c21acf4066e852c6360d3304671b54e45d5351d1b156c159a1428e63236655985b1b54eb12a64562e3068e9b9cc3c21e022c4c1225da82864c15724648b99e4cc7458c158b2f)
(k 8 12 0x4144ce0ab122682a1acf2564d92f176ff43e321464dc0460aee1a205012c4319562ad36c18eb148d9824648799f1b6990f4651d1830d2663064f4d0ce2658210f0f27b1769ce467a031b4a88bb3c51bfd16a724e9792f8092f769274e482cbd0fa389ca248ba3a4060b2b25e304f1326733d3f92b49c2ae4e3b53d8bce4404de43c6d4eb30559fd0a8292f15682ce54a225da2570f49c46e0b2f097c764e4be1eed14795a5ecf5f89cc5cbf0ce51c8d8b5216733769b3c49e320f3398ea36ff15645d460c1a6a14a55994d2a6a3ce5a70f5391728ebf0c6cf0a6c9d1b8ebfc9391da1a3646c59946a3b06730f11b8c8a198ca32ce3a46c999668182cbd8a77))
(k 7 11 0xb92d68f086c4d159985cc550d9584a94e5ca032b4e6364548aa273919225e0213d5b1b9bb3c584ad8a83058a56d363a2b5018dbfc449479895351e0213aad04a94ec18eb145693726d2b3125701a68c51459bc349ba73014c6370f))))))
(br 103
(br 86
(br 136
(k 8 12 0x4052d4f41958e879fe0c9a1c74a8cac63cb68e1dcc70c98fa7e5725a46c41cb68f0d4d9314341ec937f91f3d54d948ea9a968755444b92647c7552b526609da3d84a3c6e5626c7f91ea99e8b931d1b12f0f0c64b58effa1c5497a7e1c4958da1a3fc43d3f55a1a4fdfe77b391b2c2545728dc7c545732f093bbbfd2e1e4c9286ff2d2969133dc3424cceb912e4d8b0ad4c949c6e8e1c4819338ca741ddfe792571b15213161c6cf21ec935aa333f5384197253d0c99a0689a374708f20d728994f3f11329c715593f8cc7d8f35)
(br 129
(k 6 9 0x25455a4c8f14e1566749b144d6320ab9aa9e1e18e8318e31d0639a9e8f430b941838a621c6c29d26ab94997e5451f2f)
(k 8 13 0x5443fe433f24243d474de3ac127e4e68e9b8856281954f3f4dd474d84ba64b513744972513249ba066b1b08acdcff4b89bd0d5646447ce52f098a0277878c54d6428ad0ce623a8cd84485fe8ea1a8526a8ea32273433061a7722a8cb1d064fc6299c8ccbc5491d4358a31632c149cec1dc9709e8acdcff31cb08c76299c32536324c154a3e7244c4b8ef339786195149d1c18e3baae26192aac4cab318e626e3892a8723c398b6a76182e52f5546498aa2b510e33b2527358dc7c7f92258a1a12eb1545215c89ccdd1722e82cbc97cd44558e1070f1030d42891304813bd0cfe1fe6924c25499288ff488933fe02609dc8d841a5cba236912c66a077a1a44c17f8c14998cc78c90d05b58cd48d8632d8ee5d11b50c8386a0460a4d372d)))
(br 96
(k 8 12 0xab153470834ac8fa5a9b9b82550549c64429269b8bae40a62e5071f4d92b26c8f91b8b91b3baa52627f214751f2731710620cee49cdd56c521a8ea7622c39a557a4760610d5e886a143da562343122809271b4d89ea547511b40d164a91e49c05524ac446568f13937a224050d21a9549c6da60bb552868da8a752223b83991f4d46d2695416320938cced3d1322e5272b1373fe3a909ec8ea2622e8faacf133ce41ce764750a4652147607431fea39a68f89b2151f49c6d8aa7)
(br 136
(k 8 13 0x2d42550e1c434a552ea906330cd39f8b523a80aa52e8f15b21f452d63210eb54a889d1e1a990bd8a895c34959a83ca36990854d5452567e7b4d8a2849c6d2b3107b1c4eb0d0ff1fe1dd1cc73c8659f832cfd1f015484350142c6c8f698808eaa92648789fa1eb13acd45454546d3f61a5443d3f548910f64990ea947ad632a725a9aa9aa88f128b19388bf3f8bf09a9729da61a71729c41b1d3612d4bd2b8786322cbf25a9b12d2d4c72ba3a5c4ae1e3c4a926e8e137454d4b59fa9c9989ba38649069b9fb1cf6029a5ca795cd44ad2e53b4c435e25159259486d1c63a8f0196a6d0a4ac34e56a71924663ec70738c99295c5d1eb9)
(k 8 13 0x1a7192548920669ad4408e65a962c50938b91343c49c652eb9031d372dae65a18c5c9cc4ac48cfe32c38f89aa24952a48bae52630c9ab4c465871f1a6b2a3e932f434d4e4368ebf18e4693669a3e234d326d7a46453b4c9b49ae42056a1cc4b92b3bb0e3e4dd734ad5526caaa2b1f5848fc8526c54c83caf4c311f61cd48d26c254b52c692d328a14e7318c4b94e8609731a2418d2e53cae6a18c7528f0f0c79aa4496c0414d8ec94d91719c9b2029726aa769ae4788a7908b98087892b58ac3358f853ac45a963010a787a1af1a4b150b1b))))
(br 95
(br 136
(k 7 11 0x3b411f0d4b647011e20e6a7558a49da80d1c9aa9d870f047c564648d560a74ea8c43a3ca3c6d871f0755297a0fe970b95ed1dda15abb12aed0a9a965aa2c050f2f0ad9ea9212ab330e3e2ac96a8aa530c21d4a599468d25e8f93d8eaa4d38087123aab2f4a30954d4e254b0d4e2349921c43946632ad76ff)
(k 8 13 0x1570f1277f92755b151528e7f8ab5dcb443d2755c0c49c8ca1b3b4b459c7dfe2763b86f29e072718a314ef1f55b0461927405fe132c3a384c89b30e034796814e71a494786c9c4fe4e4b68f015e85eacc3b97aa325a264ad9aaac5392b4064e13256cd456a032da3b0e3f1b1da8fa020c534caeff12d809ecea1a462976770d23bc045d8976293d1ff2d80ab44065a81b04c629296c060a16640d7647d8a4b602ad438a30a376ced0310f1f648c524296c7c5196a9d85dc665a0eea38fa06ed4c864bb43fcea4e8af012657b2f))
(br 99
(k 8 13 0x2f4b329c6294e5ecfc8f147809195385894e80a15722ad8aff03150eb37f88f232a761c7c46d018f8ff1526526c8f8a97fc044067e30e3e7fc654e2c4ed17b011928cc5c318f6ff5cc444b48aa5a24eab81d0c2ac96a961a9aa2f113f881a235f111465625d9378a8852ee02870aa98e2b1722e939378aa02c3478ab30c3f98b1710143917405868f1154050e26ca8abe7f3155667186202872acce30d1f11136598afa3d871b8f90d454aaa3215715a18619574380cb410e31acc44b0e371f08dcd63e14f334040ff2d26c56868cc45fead)
(br 83
(k 8 13 0x27b3f0bd37a8c76a7a8ca3c2c43bb0c9351876a149347ce498a1a3b6321a646a8e7a186a33f93d152ad4ac2ee7f1947c445e8ed30cad9f91147c6c6991b28e2e547608b9889358db4d2621ad317a51d3d9c8d349b04499a71118a445db1b8b8a18b58cc44c146d5634cad12b80823d273950e7a8cb041122b55262d9526202a95ec6c4a8e25492b4f5a64f4ad9a93d8cc45870f0675598630d4611e93093628c52b6724651eab093c751e8cb0d8223c9322e47aac0f3354651ec38889a8ad5481cd332b093278eead629350a6aa273afcad3f8cb0e371f23e2ad828897a1199da5651c444e5625e956c11622150e49d7a5583a97a5b49c6d660ee6723ead15a476022f61a8cb0446442932c5a497a4649a9dc57ce72b8fc6c4a8714ae86434ad2ae6a2b501549358cc4586ff)
(k 8 14 0x286ab56cb488a744bd1b428c52363788cd24c6854462e5e9192b46295b1b499112a71b55acc4791f51ca9466361478fc6d8ac3048ac488c052e232993044992f115d8a311d4651f4caec058d25268fb0d2f1b3058a47ca344418e5a88cbc11d2627b19888ab24c5298e3e971172233f55a3c24d118aa02183278fb0d5a2032f18a80c6c6291f4452d9785898b4728f1f8dab42c65a4063e5250d40676464c54065e2c4bb0d3a3c0622203478da8c8fa02203470918ca0262c7e364ec938570cab169af54626a62887428aa9c526b156a5c277012c64e27258cecae09dc064e2c62f394bcfe21d7627476a02c122a49e031b498970b19ea2b178893b4b48bce51b20257d4d8d983278fa3d66ff))))))
(br 128
(br 95
(br 136
(br 90
(k 7 11 0x2771508f2d9671d43415a47c7e2a86d0486cc4434b323e4e978a5b3e63450a527cb732895a3f51524ad88f8fd062a3fcc72a6638bb33e56ada3e5a14a8f12a7b2de1a9116e479154b55a47c7b2dc699e667a3c8596e950c333d52858f35bab4b60c334d1e5ba1d3b33cee812be3185b3a9457984591e751525161669a059eb9)
(k 8 12 0x15723324adcb41964f4510d4c475a285b956b323e2b4114593a469592314b415e4d616f274ac3da4f23868a925433d534598851a54a0a3aa54563ea7067c9d5249c5992747cac47a831f8a842e8f2d48c4b5fe87cac8ea1a98823ecb4b9689d2accf21c8fa2c9c98c7d2a49c7fcac8fa4eab152bd3cd4ac30b924e97aa44fa3413f27235821465bcc57265a288ca82a29c48f8f649c43cfc9391a672b663cb51e810d61ad1e8fb054a12e8f07b85a4e23ea28108fc66eaa8ae41ed312a28f5ccb52aed))
(br 96
(k 7 10 0x46d0351cff0ee55cea2775b5860a2dcab62c9c8691baa86f33cab3a88da172d828b762cdc6793e528a51ac44d6f0d24e9ba56c50d36788352cecee2ac4aa7ca58f89f33cb753606a70691dc47eaa8d328774b44fa5e40d1f54d54ea22c8f2ac8193655a358a25a8fd1c3ba3e23e6b4791f43d5d4aed)
(br 121
(k 7 10 0xbd15b8da26f71924c4b35ecbc819515ecdc9698a27c4e9221c512bd2362b1f14a4b59e282ad474a0c546796e2cc812e95b2d2d8c74dcb78182ea44a089b1ecb7b0a257ab51ee216b30d38d8d342e5a770a52cd1246d2b54af5039b95550454a161dd8b370e21dd5a0ef4785cb63ec3)
(br 141
(k 8 12 0x8b19e34d6e56ad459b0c28d161cca35395b038c9d465ba2c23e4e9bb0e5a69166698d35b88129a5b94a91518ff33ca4add160895bd254e1a69f1a6cf10b4094aa30ba96adc598736796ead5a92720b2b122a3cdc2464e9bcb586770a52ad662764facd6a568a716a2d53e559dd46094a265a7713e49d0e4b4eead2ae9b88ad064e62a3d871f17250434d2ac348829d1a4599552234aea2c4deaa8fb0ca738859c142ce0a8a86b4c444acd0d37d0422e263988d25546a710d21b6144ad56ebd)
(k 8 12 0x6521e859da9521642e6e9596c43d0b969dc23d553167e4548a9fc62a9c62c2e6f030a746843c90c4d92ed4a9418aaf427cd227cee27447cdeb95e91517b053149688ac4d7a44e066f5b8c5568cf10b40889529dcbd0899688ed850b314cf818b0a257ab71524b5725b89bc748fcb59ead5a92724e8f8b347e8e10b96c7d2e690e24ec756491f10254d353e7708fa557254af419f132cd120c75328c44ace5a2cc59c2caac4d7a2cd134dc44eab3181adddb2f)))))
(br 83
(br 136
(k 8 12 0x27d1f3fc5e8a92f6beb71137b91b7f9454564e13f56c35158faac5a88f55855d0c56a7c8f14355cfd8e4c49f93f3d13f157b89f30c4fd15a191eab8fc8c5584793f1d0ab4fd164e2469f2468f7b88e96b0d343a2c9d9e13b12e5590743a2c9d2b7f8a6c6d3f1fe618b5679274cc56cfd571d8fc644f9134ad1e13123d3e10b5f5bc4dee51c428ef3f15f8da1a5ccad9ed324e49d1b4f452a621944fc664f450bda993e93c568603cd3636ed17315958b92731b17255c563f0f)
(br 96
(k 8 15 0x61c7c3a98acf1265293e56a8e1d45ca5286a14768eec5679452725e9942870d5ea958613e8516e679dc9308324d9f0d1264652ba2b0c9ca5220c9ba393d4ad86127398dbb4f30f1fe8f945294c510aa298a17a851d6aa44c89a065eadccb5d17a3bb0c5287762ab48f99f1b9b9432729ea9aad18a24d371b878a518a9310fa18ff54e3685085a19664758b3b21f0310a5287762c7e32ab2563dc4f9570f22621a958db3cee21eab08f4351b87a7c43d1b3caaa8c91949c4acb70fabadc93a263b6564dd2b55636cf4288f09b3bc3c3ba4e8db3c8791b23d0d3b59f2b49b4c4f873256d35b88334d9e43e7612b47bdc3166e2a68f95c3c93a368988f95b3d261377ba1eab2862141de87297b9434a461ce61e679957b05)
(br 141
(k 8 15 0x33c7facc4dd9e2b47f99e2d50d8796b33e0ab7a49dc1bcb12ad8e26eaf8b3aba3c55cfd6e166f74f81dcf7131cca32329595622695a92775b93ed310e4f90b5b956b3879192d4a4aad2b7f83994689ad41c686628c5768c52de1b0f14329946156b7a4c14a38ed21a779b94718aed95b4d9e8504bb3e3212ecf8289fa8ecf698a4a9aff30eabd4e1e2ac31e8ecf2ae12a3badea63168f0f8988f0b73b842b15670f27e3b9162158ecf9ba4c63882b1e7e20a5aadd3e194897f8a925627e6f25e8628c51926859bc159e0eea926c4d8b385a1442952167053b512b787af45350d4295a21463ab682214ad12655d04559265195b151265194142bb56a26d4128eafce41dd46234cf42bb61e2ccc324c598eea32145595a33cc32acd25353b49c56331f)
(k 8 13 0xc311211a5acfe1e4fc8b82b3c6189344d9ed313f3dc619e61e33d6a24c49c4ca091e8ac7d5630cab31cb5b3e0a18ea516a9f03b9e63ec321e18e4fc8c63a963e1dc639a5feab27e3c96a4fc8a9e61e0ff8a98a691de321de0acfa1ab487a0a44c89a570f48c91c149188721b2933da644e0a44cf7256d387d5d0a25267cdcab19ed311e4f99f051292ae2654e570f49832c14b522a828ff4dd6a895e84fd1934def131ee7f8f7829a72b0bd3b626266ab7fcdc94a7e1667934cc59b898966629e442b4e570fa68cf414ab20b0f16a27c91bde0a6787321ccf28b058784390f67ad448dee5152b48e1f052ae928519e5a8a096b275583cd34cf2ae1f0304fce64e9ee6f8291d434ff26e735a837c1422c7344ad55245442aac2ad0b055caf686b7))))
(br 89
(br 91
(br 118
(k 7 11 0x11b059e172d4b88510b5f236871558daf5932f0d32ae3a0d65294342cb632272d33251919255d0c4b9932b8dbfc444449c444dd43fd13394a9112ad4a2ac51d2fada863249795dd432489ad94125b438c88f9ea575f1a62265a2263228a7fcb52b4bd9349428b93058b0f)
(k 8 16 0x13724e9b9fc34cab32462c6505938f34166e8f24e4652da182b63a8ca166eff07f2ac95a4e8db4c46e5ac90fe6491b44c3c8dd54afd150a17ad32ac24e1e9b31c2ae4ef38a82250a224b95ed7c978932161f49828b9628af957274bca4a07370f32ad059396f55dee25b0597a3c4dd562ad8e3250aff4590317a2b915a491b44ebe62c9c4154da494d3f882c6ca1dd53912d0632f67b75a1a72854498b0f0a54169256e5a27452a24c9818b922a82a257b2f37d041131508979a565a49e0a0fe4f89747c9c414a6c54fe47cdc53431c452aff648892c458c44888c9349272b14d81887414c549cde1ec3))
(br 127
(k 8 13 0x14a4f9574114396a8ab51928c8c91123ea7caba0844d0d2b12a6491262d14aaa866998b1d5a92b464971928cb1c4b61669a32629dddb1b094b4eae43d2657cc94645b2ac18d9261956978f90f2ac87956b57b8d332442aac5899255a2c698ee43c97959458cad4c388a3c9b8971bcd30dea50a53b90ac9a08879a6216328708943c5521592699dc46e325350b96a5dda19244a5c870b94f911649dcbd5aa8c6488e9de6e0ab42c9d378c88f2ac4ab25864dc27d932b19269885524c5879dddac122a454c5558856488ca5c42b24ab45847a0c6393e478eec924e9ba8623c49cc7a19fcd2314eeab6188f927151268ace48c8c92a91f4654331cb56aad)
(br 99
(k 7 11 0x1db1f03b4b543c2c56e82ab8fc6c49897324b543849c64df2f044a956a324ed16194ad52647d868f16a414b5326160915ac7d5615f93a3c295566496b1f61ab444a4e20a40e83373f8afc9c8296aa0cdd1e11256ad65ef3)
(k 8 15 0x3249323688aac214bd326366f2162257a49896c4456c6d56b510b4648ca572d2762257c49b1636ed222c31158891151864c6d0a46d154155a2328528cde46c4995f4ee228f081859a68ca8cad5a91111fa1a36ad2168c88f93b058610b3ba332f0a1cbe8a23c675cc4423f5f4bd1e4bc1deb6466af0b57d0b1b12f3bb05da9f11b4f84fc6d56222ab4790526e23e4e454c58faac42952a2b25e61e67f19255a3d1623e096a8a6143d7e36ab08143cbc409562be63204ab8da7c888a520a9320a9f97a3c479264f956ad17a4b450d51969111725d21682978f8a0c7ca5a4c4d91a62a151147941234ad25697a6d3ef35a8f318279877466369f12d56c3c4f8fe608b53243895b2d79c7d86f7))))
(br 98
(k 8 17 0xb733c67a1e7740c2d467c1433e771916f0f3b82d64687a3218eaeb733d0a2630f81a3c61849bcd8e28cad67846d565ba04a916e67a2c1e6b549b1d03069bccb716e559a6c18e879b1c79adc5ab3cc38d9dc30c54962cf31e36126b140d6e206b733d831922a10340add1609340d6e46d1567a056a0b53ba068161ab51e102b733c3cd565b8c1679dc1de1e6798e9310f76a2a2dd8f034dcdc25cab638971462b502b52ac10f4b98e3256d5d6e2d59e0be47a5e0794d98e1eb711ec704dd02ad5ab3d2621e2056ab733e07130ed5d98610a971270503ca6dda61c3c0c68547818c81bcd0a8f40ad56e3cc40adc8508f40ab456b0c11947b4d522dd6aed67cac5055611ead3cd6a2b446dfe8f618ab2b58e28c47ab45594628c9b8eeab60bb424d37479e62a5460ea9322a4dd1e8156ad59f1f)
(br 86
(br 97
(k 8 11 0x3fc244ee49b3c1925a9ddfe2d4869fe8367cac296b56785a9150ff2d64b1c2d622cfa18c9156324ab348ab3bd0dfe4554d27288c9cb716343878474ee49a067f1266798f190931ad6a7987782ade6e8f07f94a27cc78ac650627c13b15a1b1c3fa3c2172d4a94a775588f050ecaa6bfe5a9508f11ec796a94152871fc24e9da1a0d8e27cc747c559210ecf06b43b1c548c735a7c438815592d679dc2a8918ca3d6b1f)
(k 8 13 0x324ab09b1368564956c733c25d3e18e975b99e2268fb1c29b1f63ccd5715089a14935b89f8c64fa4c851dc428b796b1e67052264d88524e9bbcc4291579b2489a2aab0ee1945b18d0b05478c90b74b89398cf364a3c1dcfe3cc82add1f371560635ba3c5060a9f428c988c4d8e8b23e47821e3e97097a1e3e9b12f439114b5e68f1fe26c918faac47a262a4b98f91147c96c0cd69f6392f3fd0f10d8784de1a932f89f35c4c359374bd0d43d229b077489921dd120ee4acb6bb2469b9ac9b90f4dd0a9340a3d6e4b48d9dc46e0a8e821cc99398e5a8512796c0c50e320ef2d8595303a8bb1d3bd0c24e3af347cdc5490f5b8814192d244a922a96a051f2b2620eeb7a48938a93123d378e91186c4c23263093a8aa62a324449231913e49aa63a28e6309397c6450c573b8ff205070b96c7d9eb5))
(br 91
(k 8 12 0x10a82a3c2150547cdc1a69babf453288ca3d0a49e0b1310a2be518f74fd7a6f091c55055ea7c0d66fba9de2610f4bd7a6f4d84be9a49de64648d55c544ae5b050c24d89355a151f410bd1fc82a7c979de263cc4662218e5a970858892b79b2442a5a214f388b4c44d0aab0a1a6f194ad0a4ae5b0547825485968bd82bdc648bd8286f89cbd373311b4451343c9ba1e43c3bcbe27553291923296dd49692d8c89f87d3487c452aed)
(k 8 10 0x13e479db11304222b58fbfc47de623c4793ef35abdc11ec111ef37b9fed311f499363249f1925aa4d1e25c89b2447d264fad6222a44e9522a57a2d53f1322a829528f79b1c465054788f3cc4db066e0ba7734c8fa569ba4c3b88d4ba1412f458984bc2cd34292d256d314396c651f1122225c9394858623134dc4790b2ba2bcd6a26e50e768fc644ac9b50eeb2d23244d6a12e5ac651f111362373755b05dacf)))))))
(br 134
(br 95
(br 136
(k 8 14 0x286898147514fad416d3e0b69fa3a664e4adfebb2267985183aab68614675294bd30ca1a668f2d7f8bb1064ccc44ca6313296a28a5aa28330d5b6793c2c95879cb6164adfe2372da385187f1550689a64a1a261d5a6a70694ab0c546c216e6ab593b3c0cf4193343041aee99a18831069913241cfefe2f441a668e081419334379cb6162e479cb44b6e24b68f438d8d301fd2a4eab49129906c30956189da3d077316e6197a4c8bd59899106c34ed0e4e03acc56b4b0ab05c9d532f398d0626f70f32ae6a2a28ccd444ea25289f2acf33ad05325040ee87528cf2ad5a46455bc5334327eabc8ca3538a0a32a50f7276968ca55861069926aa4984ac93f46d5da08479469f33c7ebce92750b93a94e6199e2054627cc30eacf478954cd456b1f)
(br 94
(k 7 12 0x24512b55044752d4c529b590fa0a6413e7d1d552488b55056e2249889d51dac16e4dc4ca34f8f748d04c34cc6c44986106a91ee5056e89b08890614dd1248b0cba0ff4111b9bc2c2247fa8a831f2d61de8e5bb3c2d4c72e6a22a47f1729b2de82f74cbcc16a7b448f34a5231ee53cad3233ca719eb598851e630b47de21554ab0c5b8574a5318589bca5497bad5220f39bc2c2dd0b3ce6e8925295bde82fd)
(br 59
(k 8 15 0x49ccf09948ca442d332d2a28f8539eec32dd2223e14c639692daea829916e47d2d67ad442ccf969eec34085063eab2dcc378ab428e3e42c8fb0ccf2dc922dccf152c32e85a94e9f0a75c902ab2dc40b3c20491a48812463ec3568cf28ca8a831f2dca08b7518a0c7d86c54cc6c2adee2ae3e0ab8fc2d5a2a456cdcf71525050248c7d8643c5493f2832d0ea52d44ff1f0955496ecf0a53f8a8cdc9554bdc949379692d5063f0b2524de3695a3e4ac20cc2a8c7e82c54cbcc1e6f733e260f1a3b3c2668248bde3651c913c64e0a74de6a146b5a3a64799293cd864ca445599e79932f18fbf46288367852c7c3cd56f70834ab3c319464192946d2b47de6c54c8f32ec879fec50bb20cf35593ef71fe4f9564d4c579c7e822873744ca18b7a9c9c5599f1b0a3629a61be868dcec7f93e50d563149567c7d4ec1)
(br 52
(k 8 12 0x3dc679ee42c40b3d462d4a7568679ee5321662a8d331b2166299e4dcb920dee15262d0d1b53b04528816790b33c4ad06f74cbcc489e24c8c73dccf56878b3c56932f78d848ad48585abdd02ad1ee85a65e63cc9bc2ccf60cb433d6a30d222752da08c31224fa8c29d3e67956254a761ab451986998d8a0d84619742458630e82ad2ae9592228cb9316822265cd454178a65e6063a0dfe2e65653a64618a7146c3a8a444cbc5fa2ac9f1725298a99156528834fa9d831f)
(k 8 12 0x33cab30c5598699156618ab2e4f14cbf41e2a5206c230dfa15248b0cba16a96973513c43dcc25cd0532f30a7558bb20c20cf337b153211e3f906992868da9d4ac110f409e24550b21e48bdd322830f156bb0995b986f71ef0b5687b99eb721630dee67ab461a66362d45d1ee1034387a6ead21e9b8cf3de56997990f0f39bc2c7faeccf6085a94e9f13253aac4dc9540922c319e5589f33cab30d5a30d331b1354ad322ac9930d22265e2fd0cf5a84dc9556a049161820c873dcc35112ba8bc4314c25cd0532f303dd574fa0c505ee43bcd32236a52369f53b063e5b)))))
(br 89
(br 143
(br 90
(k 7 11 0xa4a6af71357bc4452511505eef31113a9223dca74fc6c43d395589f9d8911ee9ba049d89f8bbc5fa126529612e502f7798910f240d4430c81a8a367b9844da968c9727588a3c5e8b94fa8c6391e2049155885a053ead)
(k 8 12 0x7f79a5c2b456906f3878f3788a32b448a152e9f10a8889abdd823fcc75689abdde6ab09f8d8214ca9f6084ea5de66f146799118c93909129bf4c128231c9729ab40eb557ea223de728f09b1fc7196a82f3558fd2b44994a8f1e67e8b1226729f78c5c60841bf4c146c7ea36a527e3221687060ce616bd12b9cc5de23c5192328f122788918cbf4b0842a7c4785342a46331b10a6289f24636c155a9c21c8f609e63f443ab4c122260a3e3223d113f4588e24f61ef34b85552ef32822228d9e697589113cc4454f1b48a14236855891b48a3c6293a17c8f3f9620e27f48ab43dcaaa32a7428a0bdca79ab0556c3))
(br 135
(k 8 12 0x568b18c89d2c56e2de5623ca2a829ea56b762c5ca716a4b42965af761853a7cab14e7bb0d823dc60b145750a4ad7aa70b196b0d6f4308bc54b1968a1b0dee2f4bb2c453b4d4614e5898b1714e7bb0d8234c95a5b410b196b0ca98bd18a9329cf795c5d6f3914e22e9314eb714e5bd1d8a27c56ea6ab45c4289f56b0c8b94e5caddef1b22e45c58927294548b9620e33d61d1d2e27496c54c5062cc460ca458cb6b71718a96b0d6e57c42a7cb72f41e50a96c5c20e5a25a5e9fe6ec309b3150a56ad5eef3)
(br 127
(k 7 10 0x23e7628b1193c6423e522dcb593b4c215562dc5bd04c315a2b616ab1ee4495ab59692d4ec5691129e3b278cd0c5b861ac6223f5118c8ad2228f5acac454f7568ab1eead608b12f4c122e559a6b709358ab6722acbd2c445da621465465562156a9110e215564ad195897a8310b3dd0a282ab2d51749ab5fb37)
(k 8 13 0x10b216f311f1b11b4295a30d1e414ad24469956828d32ad0548a9c11ead11e9178b0c57cd34154e9f5bc9c3f4ea315e63f51128c4b66ef327a89a56525fa888f17992d4455ab73f878a944292688ac43f51b4292688a9c24ca715ac555a0a78add1e3cc3c50593c6c2c64f112621a7494464f1316a829e26985e93d42ac42dd7b15afcad3f1718655896ab56e7988ea56b726ef316a4b896d6d5717479051a682adc8f0d32ad228512e205112b4c123d5669c5c5591941686c32322de0a69a9c10c5b8d902444f34790b56ad53ef7))))
(br 98
(br 143
(k 7 12 0x2d487820e32c15392e78a9408147d44a0b05fe1e677040d05e68f7b8ad08f1dd5ac153aac2b5e220c935888da14991621dd32ad55b1c2867e94179a0dee1eefd46d2e0bb7ebfd1e28cad0559de829924646e1e8cac54ec3085306721e5513055a132519e623d5b515a8791369cc6c4e54ec18784ae36b11262baa726506c18c83b93639926a723c5a94e51d06fd049d1d4ec108524d4e8ba8c5abcde2cf)
(br 73
(k 8 12 0x45c8c8c156a2e464d38db3c8cbfc568c134e7222f318dc3c29c838795a2b4c70c147c5c4195a2b62ecf0a745d8269c3e7220c3059ead7e8ad18e8f23a15331204c156b3c132cf4dc3e362d45a8b54dc3c2d51ec70834c96acf79cdc4fd6e46c10a58c5eaeb7879fe117abb048ca0a305a67896587c6c4dcf15abcd9f2b010238ab4f355cfd6e28efd46c505373c512f36384796a2147953ade1e183392b456ad48d9e660c1479a3660c3d9f13)
(br 66
(k 8 13 0xb733c67861adccf938cf7ba1e30dfe8f27230e1e16a55b0d5a1574134de62ac79a1eb70d3609e2cf4d8c315679b1c939fecf41cdc9390f9c84799eab34d0f8d834ca38bce4619562b59f1b9b8ff2d45b9ff1948c9399ef11865b956678cf3bc3e86a7079b1d623dcc712e53c3d56282ab2d48b9e6f114f0f5b86514f0f2369cb4c4097358ad59f130a711953b1d6223c5050f1a6fdada86a75589592b53b4d0f14e29e1e3cc98c6e6eb511e95bc59f3b0a711e4654ec7589131ee8f0de47a1ea75583c4de2d4be87c4c4596a8f08da8e1ea75b92b0ad4ad4f0f11e116b1305062c4c134d4e11295ac456cc56b3710f538a795bc59f57)
(k 7 12 0xc719e63a3ca71e2518f17e90f5b9193c4d343d8234d0f8d867bdd27232ff078a9cb550493a63475b860a9d9f0fa18879feab2728db0c29cab20cad6087120499156c1186ad8db3c3c4c3568b528e1eb708bbc50f5b8ad67bce6e21e63a9447943879feab07ea0cf39ba563f51b43c4c88da655b1921e2b632c153b3e7677))))
(br 91
(k 7 14 0x27c4148abfccf3dd2e55ab4f31ef0f10525c8aaad5a4561e1e269a4de7371ee2661e46c22b1767ab4a1c3c45d2643ccf5ebce6e9b09d8b87f33d5669847ac43793f0b7884f95b331419fc2d2929279b3e0a1bc4d8ee9987c4c888cf3fe5a33e0a3de8255d118b894a0a79a3c8d9e688b3d410ef1769cac6985ec3c0ef5787a56d31a68d8ab568bd87bc50a1e2bd042912f10ee91a4c6c8c95a95d5e0aa7)
(br 103
(k 8 13 0x20aa70992166258a5c3b88553aac26f5140ad42ac838f88334e562144ad0b0534d4e08b0854da64ee53a0c414ee2527715aa742aae86c10ee18355568812a2ad5a9434dc2d6a260c7e32699270771268f5d93b5654714f3523d071f78bf45a9e226d053c48f927194f87709334d128ca9c3c50a8b92d47cf14ca6e1e126a7132b510a44c934ca5c5392e47926d3958b10933b92e4ca2e10b3524d4eab0759892d24c9ba06a2b556c6c18cbb26cab20cb522e6994734d515acae5a2b4264b58faec4b9a65456b2b8c94309923d3e418995dc7ca392e53a2e5acade31112e2232b6984d8d32ae9795cce0a1329b0ee4dc7c4d9a64452f2b7891347c88ab44bcad6af3)
(k 8 11 0x7eaad1eff1e62c493226ab47bdc3b88ca86856083063278c7dfa3c47fa3f191de22a71173b8ab2d63e16c3794e5a9de8616c8fc64f11224c87740ad5fa3c4a71324087726ceab5889172824b9e25ac7de69f0fd3048f3cdee44445dfa8da2287aad4ed325a829e2444831fa47aee323fc8b9fe9711e8596d5a1fa835e8b52324da641d56a8cc445abf4418b5888a73dc20cf14c96b1f2dab53e2462c49347cdc1ef112c45aa4d1e4fc4de6c7))))))
(br 137
(br 98
(br 73
(k 8 13 0xb323643d82a70ab8ba6e45d051175691779bc4534f37891e2b4f39bad44d89b9c85f5d845d1e815693d23b1779aae7e20a7896a6716aad0f12f85697d6297978b326c59bcc47a64589e218d1eb50f197a3618d1e46cc159bb419d0a15351de2953c89b0aeb1304daa787adc51dfa3f4b723e7222e8f798fd2dca0962f31173cdfaf14488fce497c142de62b517647d2f7ebc53622e8f1625d9072f8cb1c8290f2ac2372b28ad423d6a3cd726315646d4e5ab1c8b90f4653221f1b5387b1e47e9d48dab56aa99891b0ed8dc3d1990876c3c2b62f0527287a5646c675692b2b49bbcea2b54093912b7694f0f4144ca2e20cab53c6582cf)
(br 129
(k 7 12 0x52bf58f17182242fd3057e63aac2d4ad47856a7e829ed4e2d4c1053cc56afd55858a3c7eaac9d2521da6529c62c151b3c828ed5f96a45ccf15626d8f05116b525ebf8e845cdc67aac45afc4d93347916b509b1fc8f2fd165a94ef15691710263c141fc8f8b84d9be5ef15d87f26c8f2d43065290bb4a9aae2c44291ec1a6a9e1eb7)
(k 8 12 0x538f363ac49c891cfd8e1bc7f23a9c9e68f7b91b1e64b91ef7236a787aac14e47cfd564c4811e6b15a8ad09b9fbcde20c69b1dab313255a9e1eb70c120536568ca29e1e156810a78dac453b05a64ac56a0428c6331d1295ac56acf0183192b5eeab478b111e378ad87aad4e11e37ac4ab638f3474894f47b9771914e28cbf3f14659cbc1e263569768f0539bd6623cc70f5bd5c132bf31e162ec3c5fac78b8b313f18d32bf7987ea363b5413ccfe2831747bdc6095a59a9c26dfa45ca0c8d5ac718e3054e246ad0f759bce820b6c176afd5628c60a36a715a2c546b527e31afc3b63a237353b6aa46e1e5a885234b526b559caad9f1f)))
(br 92
(br 143
(br 170
(k 7 11 0x2fc6397e9917e2d59e33e86ad17e25e2af30bd5398e117478eeb567825d32bf22e2652e5ab3c2fc91a0d32c72abf43b48bb1c47b3dfa22e7716abf33de73f19e4544cd465e27ccf13e4c9155aafde6156a71234ca2ec7099798a73b53e29ced55afc5459229d7ecf7e99c24d8e1369f2ad7e2fcc93b4ab18e15ab51ca4d9f1b0ab5f83b57e53cd53e20cab14e76afd9ec1)
(k 8 14 0x43cc109f5f99f1111bb2cc41564fbc6929089915f53576a3ad662fd1e68789f0ee176991d4f34fafc879e6aba085fbcd0f4682b53e67d1c8dc3c27d7e4dd9ef35a8488a323cada8ad48d9faed11b559e631d5b4164cd47e867b2636246b517f417985a99ca316a27d7e990ab91aec55867a056aad0103574fafe82f3b0c540c979acc79aadee146c943cf107bbccde8baed3e146bd1eeab11e24e9d5189d569829f10f3254627d82ed5f90f11e8b9dac9678ab24678d1c60c3d4f3d))
(br 136
(k 8 14 0xb50bba88ed5a91913b312629ea32b3a2a7c539620589f4a732a7e8a3c51927dda0b164829ebe654fd162e4f42c593451e2ed97adc13ea723e8a64899ac34578899a3c9f8c88f2169f5ab1c3f941464b72325a94564c5c45d932313da09454f646f34783eb241d68b1908326ca723e8b2324e1d423d76ed988f30b68f91ad53ef704e932514eb2f13a2747598c9e161d44fa9c07547d453eb55d94913e5bd1427541a29419ec8c1d5561d53e0ae85aacf33bcc5ee27c1dd3f311565b931246a3d253f2717a5b85dd153f2f76afc769a629c8f05455a6b2fc8f93a562ee634b5a88f1dc4b91f5f45c358ee4789f24e8fafad5921274ae9aed0edae895bb69ab5193454d632cf)
(br 94
(k 8 12 0x8aa0ac733c82a2a4c5dabf03ec548a8c955662ed5fa8c8794e6397e2653e1a75519282a159f1b19e2fccf4ac9fb092b4bea213f6399e8bd56421475395576afc76a0a51da6cf98bf47b841a7d8e42c9d3dd7e67bcc87922514a1cf44990f538c934d9f5590869a1e649e33d2667e8f176a544bce243d2f428cf7e8f12fcc976d541dabf3c53e2fccf7984e90aa787899a74cf13aed64d166224e97c2c9789f2fe4ea59615967e29d9e99cc421f492375548ca60a414378f63eafc5054982851d168dd557e911231bcbfa0bcc2396633cd6c91431f4b3a0c3e2ab7)
(br 129
(k 7 11 0x87aac97846956ed6092f23290bf62e9f0c99784ecbd3ec71762eca73b556bf1325a9355388f0c92d55a832fe5e24ca73b48c97f3522e53c158245c3ba2e51d4f052d493afc4987699d3ec97eb3c768ad3f8b34fa1e2aa911178ca2a82a7c4554e76c3d1a2b50f559331171525e98bb48b9dacf64915252a733c19f2f98bb57eb7)
(br 73
(k 8 13 0x182478a5bf4c159a7c4f91e4a4ed3044f96af359c3c3f4f3478c108f8bbf44fa1ef359bdc3263622f1911e9f11e8bb25fa07d1dd326f1e241a7c7ba5249d2f8aa3de6c70c99b931558fe1e6ab3251e12f4d45ca6a2ec90652562ef1097939578bc153e3c482b244169297978a708f8aa6494a2aed87adc7ea364c49abcc9b9559abf56a2ab1b3cc23e6a4d5da99bf5924c60a1931b3f4f30ad2ee3282992326a2711923f60a2d48ab26a28112f0eef31193bc6cfa20a8cc6cd69110543e5e326367989bad5057ecc48cb0692cf)
(k 8 13 0x1173cc8b8f779b243b57e53864bf4f37baac3cd760c19aa327ecbdda1e6bb3b61e3cd05464fd8b8f3465ee9f28a4bd2982843e53055384e9945fa1e649e29576adc4c91b3ce6a255357e935389351a67ead5054085abf494c149991b25efd5acd5224bd1b3cc3289d82adcd30d32aaed32a0a5ac5dcbc69d1d6afd9884ce6b1960b3c6392f45cf358879bdc79b1d9229c799faf75593d06f4be67050fe598971bd1eb127e2530587a9c43cca1670f8c88ba3d92f75b90f2627eb4c8da628bb2446cd39a8972acd31a6fd98ad40c6b74e92f3ccfd9f89fa6eab1fa5ba9c9b8d8a73f48b94eb769c159e0fd55bdc5990f55a9c23d621bc8f64b1c7b94e1eef3216999eec9378b32c4f71562ae7a82a9e1e4a4324b131ccca70c6f747adeae85))))))
(br 86
(k 7 11 0xbb1e6f70915466a538b72056acf26a3dd162333508f63aeccf26af74c91d4f53526a7d0ab9acc54e27cb733d6b1114e4f9155b8b5156a767c0c236518c68922a9d4f84fa747f5583189d3bbcc639e24553a9f33c67aec9a93178aaa27515a0aad32106cf071418feab53853a7c8d9114791540b3d6b1f)
(br 140
(k 7 9 0x9f0a527c9976cbc0fb29539dab7132264e22d52257582cf0414f145956a75b860946a7156b767c0c24eab5da1611e9913a7895727768ed262a74bc7696aa2c9d9e0555599f351daa514e5a93176a54559f5ef11)
(br 152
(k 8 14 0x769772f2ac76adc4c91e5194e28d6ecf1322ac3b48f2652a9f7e899798bb3b4cf1da5599efd818cf2ac958896c27ccf3cc67bf451a64ea216b729c85a660a13223dfacf2dd6a2162adee1e651a7cb74ed045599e5ba9c8896e64bb4858a75b87b67ad45393a1e2a313e7baacea82a64fa16e8919e2249f5ba9c4c96e20c3094cbb67ad43c53219c9f3256e8888f2ac4cbc5faed4a9dc798a33ccea156b753865679da33cb50f14ca9c0f24e9e2b76484fbc532ed4a91b14e3d8cf8d98efd3cc29ced32871255054eadd12bd)
(k 7 13 0x7719f0308b3b4a733e06282a5121b08e2655eadc8f97af319e5051e78bf43c5fa47d823c6222f4f12422f5e2b71e2fd0f7408b70f29f78c45da11f9aa52f70ab7e8cf2acb738867956fd2dd228884fb3d8223e4fc45e2a71e610288bdcbb4c8f15e8f75b8912051167ad42a2c938877265027892316e5593ef188bb69295))))))
(br 140
(br 95
(br 136
(br 118
(k 6 8 0x63c9d1f04d91a3f1d286a99e30f1524e9e32b12b1ed32b508f8e9312468f4c87ba4ebb11f4bc3c6796f2b5c9e295)
(k 8 13 0x9dc3c50e46246a52869f539273fd6abb05ad9d357f8649d4bb978106a1cd53250d869d167a2869a7c974c8b95a9d450d5ba283c44fa7687679aa9e1f0b1721749f4c94e077b3ab6992562a61ec3013477a1c3d2b3aa9e6a13e43ce6a713e3993f3b8adc9d2b34b0d2a21e3aaa49aa444d63625b437fab446cd20f1a19a6a295286244992b48f3aae56acf0b327ac3a58831873f8585593ac354e4e918a98c385cfc96a6b1b12d528b733d6a2ccd3a2852aaca2a758727ad896a9496ad430d93451861872d529231732d5adc496830d32ff0eecf9ac3e86f71560f748e3aa511dae947354c84f9d4a324651a54558774393e91a954e2461d66a8ea7c5766a8e946cf5a93f19e53c6cb511e55a9421c995391d67a5455c27c87abc6c4394f3f9aa75871f))
(br 129
(k 8 11 0x8594e64a1c8fa163fd0b53a7c4593229478bfd4eab1fe5a828d3a55cd445522ff53b3c2d64e42ca79b894a9ccf9588aa744c96ac512a5c9fe3148915ab59bc2c22d325ab3c378ce43d0b4d9561fe5d0a22eab5164149eab4e6a7a1adc858b7629276785ba6f0b2ee8242c4aaec2e66a4ab3c7f9573fd37aeb153247d2b2ac9f2dc5593e4d505256c56796f571fe17473679055b9560eab93fd3f4353b045b9fe1234caac56a56b730d8a49d760ab18ab79bc8c4a6561acc59ba86ff539535ad2949d9e2d6cf3fc9bc8c2ae8667a46a713f67ad45394647b0e3efd)
(br 143
(k 8 17 0x670952e53e97075768769c54a649dc48d762c72104fd8dff2d0cf2e52f154184fa5c7751a645a8b53249f2ad6627cc92447161816d3e4aceec34c90f3245c8994aa7c58d862e44ca553e7751c6c648c555809fa092290cd455a948aa82489e2ff41d0c5cc8d325a81e27f9dd0e2a2914859e24523559214fd0d4e1fe4e9c44d53b210ee558777fa44448a74891e16d0e0e222523353bc6d86ad0639e363768b524278bb53e3dca513ea1a9c78a62ed5591d1232921c633241e2ed9785c92b2114e91a6a7c25e15544bc686634189f1dd46992865385576aadfe09a8725ca725e770b5488b578c747f9da5a91d53a8d9e2e450ea2a73b4489da4d9184b87fab52aa92524ad217fa647f8ff8e8a1bfc3a92a52c6d4e27aff4a51b7ba4586fd18a528559de6a13e9a94a8328c20ebb234c87328c62aac4aa7c4f89a3ba954ec1)
(br 150
(k 8 12 0x7699e3fd7627cc725e16991322167bb0d2a2456ab70b52659e4bd37858917bc6c8596a122f742d86ad19e0635da24b528669a7c1f58669c6d321c4912943c471768911c5ee9519eb522a7689f8599e1c4917ba656e2167ba64b519e46dee1173785b0d5a33d0b6096c679ee1327114a913c61621ecf0ff4c848ad69b0b5b8cf08328e1667a6433d22b524213e99132a378bb65e05a986ad9bc2c3989ba65a661b3c4c986f78d98277)
(k 7 11 0x19e122c37bc6c948eda9c9c60929314ed5b91b3059f0f18228729538f114e4cb058a5748d95ac3678992b462bf45386334d32c17b93718b274ac52d5195bf5daff0c1294a89829962864a8c64bf499089529c4f1768ed5d8b567cbc529924c8c52867fb3c486870b569290a787a6f0b0e669b3e36132c52eccf21e315fea7609da17685c1442d325a9274854ead216678a35390b9bc6cd33b)))))
(br 143
(k 8 13 0xbb33c8e88aac50620c9367976990c74192e679561068919e7f98e4b95699909e21567fb3c41b1c33d8ea758ab47f99e25d862ac5588543bb425699538b147b0c12676a9c48526774cb3e1e2d4c70ab0ee934c96acf11ec3156484b167986a756c6c528ad5584bc5c2d9264750aa7588f729448d562adee7fa65760ff41ac44ba941feed41a4c4295a0faa71dc919fe76a0d32ab638b125c4bbdc55a6290952256972ad62a761847ae4892647f8b6b1089908ff58ab44cd3f55ca73c899a882da3c8358c759efd16623a8f11ef75586f3fc9310ea50ee43d1d59aad4e20c3baaca3146399560962eab47741a9c1dd321571d2b62e57487c6c1b556ad53a4d9ec1)
(br 129
(k 7 10 0xc378962fd3040de49956c1878909e254562fd305fea70a77f88ba3c50d4eff7eb1c5684c9621065d60c750f05d3fd06ad538c195b3c938ad05aa9e3b2715aff13153c3e860f260d3423d5357dfa08b539e69aad9b93323458ad656b7)
(br 157
(k 7 11 0x8f1dab311e25c8f5d8ad126c1162850ad5588558a5c45ced7898258a3d66ff11e46c2eb061e0c2fd46c8dac455b05fea70a77e8bb0b153ab5fe264a50fd8e95ab147b1c7f8b1304ad1822d55a839b8ad3065650cfd26a5489990962ad0e61cc699065d49b054ecf)
(br 164
(k 7 10 0x2e4a33f4584fd44adc95a1e5d90f5b9434dc5b99e7fcaea29911b5590f5ba142ad0a7e90f5b877568fd2ac7eb3cb75c85998ea530c3b61eb71465b9facf44bc42dcc7478ff2dc7fc6d4e4bc7b94f0f236ff5983cc3c879ff1b0a8ade5659cbd26b111e2ad6608bacd1eab7b90f14a48d5649c5c2cd56ff53853bfc42c5d2b14a4caec7bc3d6e2aca715641ab4699069915a8790f2b66e95a4d9ec1)
(k 8 11 0x67c9c56c5d2f3fc2dcad5893d4d5830f22e2b4c12de5e162ad305fe2b4c187acc7f858982ff33d5a15ab325f311465b95af10ad59ac41bc67cd54ec187cdc11eb15b8f10539e56eb13061e2dc4eab4f122ec167cac2c58e5b8b79590f3fc254b95bcac43cad5b98616260c3d57374781835b4ad1f170833dd625bcbc58986768ed2e451617375bc3c505722e6862e4f115ab1306b61830f186ad9bbfd664fd2705bcfd32043a2e46fd58982f725626656a56b17e8d360c5c2c4ab30e36173313c4b15b89aaac93126b760c3d4e85))))))
(br 95
(k 8 15 0x10b3fc3ba1d82a70f17e87fca48760bb42055a43d820ef3f0ef0f455e60a0a74eec153810ea4a061e2363ac176aac56887255822b447bcc40a0ca35a88ebf4878ab46b05dacf20687877799fa29cff8e8c72aca710651bfeaa1dd1a0c16782d855d5cef3179c3c3ce62fd04de6357799494ddff1d0ffa89354a58233c7740e6233c53aacff90d56d620c8ad45315a829ca3246ab7ecc521129aab05da1570f1471b0ee8d8631567787bcc5586116de715a0a648ea2aa882694f15a0a420eea34ac47c3c4785b439553bab5158d9212373112398a65fa13581cdc4d66f5109d264b62651b20632cdcef310779f843cd61e8ad05e6c3)
(br 120
(k 7 10 0x15a5aaaced15a3f576ff043b054a21c9eca5175890f0779a90b9eb041e6725dbf4ad55a9c27256ac423e2e53a942989b338a756aadfac7162559463cca35a84da563bc6c43d369590f46ceec15385741d6074760a9e7a1294e55627a9ca154e51b05da29c8b9620ce775a8750ceb153ce44e56a42d4753a0c5abcdfacf)
(br 135
(k 7 9 0xc13cc8d876c6d2623660a9e1679acc3b566505e616a76c6d2e3054eab0b37990e4b91e09d23cf255ab51b53b0c252a79f9394c537568b930c4dac5e61565a9dc24cee2364258a9c46bb636126555063ca9c499361439c9dd5651bb582cf)
(k 8 13 0x11ef729c9717220c9b46b1c10a797eb0c1ccf77e982584b0d5c585fec18e861c54619db0b0ce60947179c8639feb118e67a2e810ff4c94e21c7729c8f619e4608c722e81b054e618774cd555a79845e72ad1ee6384c8f2535395129cf747bf445d1e23d4ec13ce4618e5198339182bb115638c17fab426cb323e2af3a0aac799fa11e3bbfd35187154c8990775599efd19ef318e4dd9ead0c38a856aac4dd1ec37f883106ab63856c553767d850209595b1b7fcd4265e631ca756c56821fa0ee9326c834cb1c0774cb1ca77eaacc3020506657e89923ca320c518e64192640ab66ecf9888f2563f50620e6ecf09347824d12fd41b1d62b5)))))))))))))
(br 128
(br 118
(br 99
(br 101
(br 88
(k 7 10 0x49d1f25a07143a9672ff1272dcca1e43ce42894284bd271f41d8af111b11e599c88fcacf541cf208f318e32723efd1f68dadd12b512f90a3611f2346d8a07988ae483849d7c8395ce64f0509fa988720a9f13f1f9188b20c9324e91a1c10ea527c939cc15fe29b530b52ad25212a6a488390c165f19)
(k 8 14 0x252b509f12197ade5a3fc46dfeb77d84da7c90adde20ff47eba5ece424d361656e62ca56a1fe0c524d2f2f29affa98ff4be42a52ba90adc4ba7e329112f3fd6a4f82cdfe2573940837c8c91c7c21d3693a332fa4ad493a327e9023f6923ec9793f1f90afd4a4844bcdeb5119a98f39392197a5c46dfefb5b8b748c49c9f8fafc5bbec4be3e3fd2f8dad57a8917e3f92f4d8ff20a5a97b2f4983fdf69d24e97a5d6e2f52323e041af53a63939fabf29a8fbc43d55d31c64175114964e20d338c92b3e84c4ab2740c153eb9))
(br 91
(k 8 13 0x12f4153720f294648912f8d91b83b246491b3c40f305af8f34bcac49895414f58ccdd1e21681cdd3617a6f17af112a2f53a39936c91e6a9a5e0e2f51140df6b91194a91b0fb3ba06a519e9b488955c8972328f206fb58b1432686326562567f2063f8c949a3e6e20e4abc454885d5c8ecad2ac915241d22ab9f87a9215260a282892465a9708524d6224d5227e9bacf574ad2ac9978f11e264d5c4fe523265e4644ab265749054d132b4b95612e428fe9564cb5feb3)
(br 121
(k 8 14 0xa940c54bd51f3709fa7c4fa3cb5889fa1114fa0c4456a3d51182a3d532b16285952444f115285c153f070831072b08ea3e56b54990723cf15289b9ea1728120aa995a0e8f5890755b14858ee42d121268ea3e564752d4dc324ff2b838549bc52bc42831b4750b49ad411ba0aa4ee83aac8d92185b267e1723d55305049cae362a63ab51214b90b4a9254851b54b265e4849690b1d18b1b7facc908a98e8a920e2247aa4e4eb13f83d5632741d1e484b91e28928282bd5074f85ac7422562549055e9eb2197827d0662ac41272758bc458952c90f5478f54fad44aa225e93eab9fb5c0a544c744fc45fa6282cd2a4eb24b912d52966898591d07111e819790b9bc0c92a42f5105908892764abd03cb5e669586bc8c479672b9fc4552bf)
(br 126
(k 8 14 0x4a60eab23ed723e85acc1ed563ed1f35c1ae06bf10b49a3e81b154a791660954863e515418192fa4afd4a40c59d240b6ca6572f59a4c1ec938eb3d6a19e8590b6bad491bec5293e91a16bf5ea24494854f892a1442a7dae4fc85c7c40cbc4d84dc7d562153ed75ab248c9562257a1e2a52163265e85598839e42d53f1e63f391261272f8fc658ab10d74985fd0519324e623283aac59b245ea228fad423c9588a3e1ed7abf21885a4d0347c5f96a4ac444f9373ed9e3ed7e629ec97a463159e8f3c8b330c5a92b1109753af41928ccbd664663e25eb31565ab166e938daa44d96253431c45034f90b1368c85b56b2995cbd2640c5a9f71112648c674fc7d9e1365f89f64c94246bf3d8f14fa557ab9)
(br 131
(k 8 13 0x40d36b91334dad4a912e4191e464d73160ab118a4b5115fa945c9ae2a57ebd29a2fc6f828f125e3d48537c15620de9facc4d97e7b648bf0a79f8b5294a95f9ed7b0b18a1ec855f86f2156610b055882550ab3648548de31a0d7aff05497a7b5f8bf10b5a9e22a57e7517e3d45fc46a7053982f6a6d72a6b91725e9527f93f49c5ea222163333a9afcc61057a97a7b16a5897a854185c847a6d7f2f81a7c7fa0607d58a9cd731454afea60a788ac49697a889670b1257aa06495395e91988d4ce20e3432fcd712ac51624451932616b323a29cb37fd249484da065b0313f274fe29c9b4f84eb257f5342aac273498c88f244378f6a9828bd7884bc7c96848cb4eeff25a819bc8ca3d66c3)
(br 136
(k 8 13 0x13f8faac8d88caae7ea713e27d562ac9f8cb5c4fc8ccbd2611b8cc7d56b31434f848e0a9f232ab5391959ac425e20d9f2b5c89f0a993b3c50d0b5a9065585ad0e473f53854936b90cf5ccfdf624620d193d64e9f11991cfc20d3f2f6b80c67993a169f10691a5e2ad2f3c9239f9f6a95f9ec2d53e679272cd863ed2711f61a461236bc14f52cc656216a93093d4ca6c8d7e17f531372382a7c4b9069184ac663e7d8832d686cf5c8bf17e21c938ca0b2f04eafd0e20c9b2fd3f232467db3d528f)
(k 7 11 0x2fc7ac1493a3ec311d93a068fb3c5fa3e81cbc6499e96a0633c9f30e3f230b2d7c82905abad4596bec99592f19e82993659b8cf19e49987272b72f96859cbc8cabac38f81055a9932b49cbcc37a85e9625584fad4b123eab31b5c6795647c85cdd0523f1949a9c5a8464a631a5c8ca4c6b94eab58b142d5263ed6216319558ab232ff105379570b64acd0b1b)))))))
(br 129
(br 95
(br 131
(k 8 14 0x8d1125492754438aa50228494902b32a5922949d284a95ecbc21d4d3296b52e6215287535023c57a22333a9a7c20652192818e88d23a94dcc94a3a99a044cc571427f328812147f5e83c9c4c153cc6a62351d9daac9ba665152b1673f4dee61125c9525ecbc9dcb454c9447c451d2a8304c9428b327d134911a267534d93a4f88b539644590e378f13250a95112bd98adc78a523165a17a4ab249b93ea916e46cec46ca4193514089b954815497b2f9281aca192aa52d8888d54440b14b7256a98ebcc315024442be9d31911439fb491fa5358a7924e7e835a3c6762ca5421374aa92b709d8ea53274489527497a8d924cd3d51451ca494cdd52c3)
(br 155
(k 7 11 0x50b0c5c952ab2c65964214254af487918bd8588f55bf429e1648d2f42d0e2a685a9d56c108f2ccc5a682a4fec39792914d45d4d2f8989898a59cbe425352749616b7065628a523446994bd7e8a51fb2b08933af642282274675ec9616f3)
(br 147
(k 8 13 0x3ed311f6c30bdaa8cfa48de193310cfa4a050aa32625253d19e94d5531328870c69f13e4491aa309d8ea2eaec1047a0d73a089daddf61726d204a91564bd9e9da8c5c952b7a28cf50467cbd3b788cf16e2accf1ad4773a9c94a48ab274b2156794a44f98613e8555d254228495a3d5233c9f262b75cc44679865ba3e18643a84c110e67aa51e33ca129445982a308750b0c3c8b24a9425254144a7de22dca2a7d722173d2a7490a16493185cfc23d520f2652948550d0556fd13a2965e55541514448c65ed4ca9bc491867af8895eae53e05118d3a8913ab95b89d14a4ea3e2f64a8917a22e52494b543a8586cb)
(k 8 15 0x788c916ea9928c52a4b7798b755c949e2a77ec742e5fa28c8f5496f1109f205764ad9e24252bcc54b3c47879a85e2c319e888bb958549d45498e27573b8a13c511222fb14a3c5422428d42d3a23d5367438a9242549d4485e2870fb54b3c5caf451529449291f69d6481c4594292ac913a26d2a792424aa25e226d73310554b29d13a956492942d214487da7552c35bcbc27cee42c6729c43a3e4a08750c8d2f42ca9889234bc6794ea910655b150b60859ca52525b3b22661cbc4d82cca5872b5bc3c858c39793f51462a16f115341798235835f1825554179aa43c53f79c2c4c5562932f78a8a5153f94bf50e30c60b3c949e2a0bcc23536305525144dbc43c983297ea1c6598217323172f34d851b3d8a2942e5e691a6c12b1d789315ca7dfa67ab8ab94648d293386728e7efd13e2a52967a16c132d4f1f))))
(br 103
(k 8 12 0x28c20d468112760aac97a3e91a3c2ac3baa6221e27760bec1dcc123d4a3d5462527a93f43d1f3bb05564ad13156fb5b87d9dd52c525a879f60ef1311347c775599dfa47de61dca91063baac4b63e9f608ab24757111959eb2747855c4cfb5bae48fa3a47e528884a5fb1f9187ec74a29731147c9285096aa988cfdf64ac7ecfc3291295c9c1e4b9033aae8e77225fa474314da5eca5831f78892a52b716e54c444f972788b72a4c594b061ea7)
(br 91
(k 8 13 0x156629dcfb12a5c9f68f05cc966e23d375a90b44d437893b23a8f7da9c23c2da7de27db2c948549fe4a244a3ae65a22529253375a9254a492ae44a4de26f253facd921fcafca42a69594a772578c1c4a58a164bd65894c4c83a262f536b91294dce624a950fa44af572b3649130958390b44d214db142ca424e83a965214f97acb788449969d196f10892ccb24a9528f0ea5e84a9949b88ae5f72f112495920f1a3b04a1c452b484164953c91254c942257a4a9075494720e536275330cb32953826cb25ea525d3049e943a2c445492a5589b5ec95724a4b9125524f25c89b41d2b949dd8a274449252744ed15522bf2d4957257cc541e528d1254a483d1d1a85aaca6861c1e5292bc412aab2beb996a4a10a4add52594b25670f)
(k 8 13 0xb910b92a2251c4f525abc2d82b31e63cd762e4a954c245664ed535ccc494a9a8e90f9daa6afa055611ab30ab3c8f1284b594b15862ac97ae45c88928eb99685091a51d134528eb98799211b4778accaf95f5c8afcbc3f68f1f495e2cb4fc1c08f3cb0dfa3c50b2529bb0d8230c94c8d962ac61cdc30e52f18387d925a1a5711276a3c1c4f9231723c9e30b27caa4a68ec112b88929252c549e0e51d3d42ca960b0e1ea7))))
(br 144
(br 107
(br 84
(k 6 8 0x2ac8cc6c17f253d5421372564bcc698c994897324a18d8a12449fa1e27e3ed355a8c1f5563d63249469a5592b7)
(br 100
(k 7 9 0x12f1e2f308b4fd5613e655ebf45b9371b12f5190b34c2cc85aad0b657994d2141e6ab0b71b42d956e951664d92f5185ea745ea244debe78a156e09db08ab26d0abd79c14156a32dd2a27cb32fd4208379a842acce46c7f5ba545593e3f536852757b25)
(k 8 14 0x2ec5fa92ab3d855bf4f369a542fcd2a51053c4ee1e2b73293746c329eaab12a7a98ad30d34fd5627cbd2dcc58dc142dcb39da3e27d96f19c8c53cc62b2c789a64be0ab71e2fd9489791b67adca9a1625e5eb31055ba7e329113e6589f2ccab798cf16634d7ef332c3c54afd34832d8b4d18afd948a9a16ab21667afc97acc8d9969f8ca8427f6126e0a7a8788cb8ca94979368cc148cbd5661059c9949794a9b24682bd44ea367a92782c653eb119e4f89f7984fa95fa0d379bc451cb71b5884bd3ea325ecb09dbc54afd1e24145893ef148bcd66414969425f9a624f3746e0af31ea49c939372f82b2c08b9b996cafd5e89793f5f0afa5e8b32bec27d0a528770a2854a89310a499968b1969f32bc41ed2a2949d3b879a5ef12750a2757abf11b3c52a46dea3c51b82b4d6e89)))
(br 95
(br 96
(k 7 12 0x28ca10ca28e93a6e65216ff50b244dca7428890b234cb5493d53ab71422c842ccaa164aac7f89b2756e11aff55acc9694247c1ad1f32a7479bfcd249465c14ff4481666259a1455c7c1b49399556235fea164a7c64905234c920a699d8c98f89bc15ea2746d23542a9)
(br 126
(k 6 8 0x47c4f91f59a94bd09f2257ac917a45aa448d0e5e873798c59489f2f4225299fa9427d2a13e67529a5e2147a4c9c2147b458c933cdc54cfd56a1)
(k 8 13 0x5ed1c5ec9c1dcbd2869a3fcc5b08a2b251942d9c44952649865ebec3c5193393a3fcbd96c7c4ee3e7f89f30d3b2f65e2a485b268e2f54e4ed5327464aaca8bfc9dbc64f250fb14ab33b8a34c4fb2cd0a2cd7a0f159cec99af64a224952627d9668509f1650a43cff4ad3427cb3448694ed2a1f7335ec95923d4829c41dd674d49552b729226e9b34c4dcffa8a16494ff4dda6694a54223ea3a6e9b13a78c2c599375eadc30e3e47d3e1fe9f5e942d34488fa7f0b2dc4d93f858952256ebd11a2dc674a88d2564a2350b42acd9210e4bbfc9b871285ff5112b59a3e4dd433f1425ba747fa6e50a3ed354bcc24a9f24a3ee0abd24e7d896a7e3ea54494d494829273fe4abd12734de2464d37fa7d42cb)))
(br 91
(br 89
(k 8 14 0x46456cc58dc14c90ae2f53afb27a414388d23bbc4fb11a525129e9398cd7c318ee1c4691ac6e3fd9e7608b2b926324fefb25e5e2acd32be24e0a41632649562f4829dda75b9f9392bf051519fc648c8c55260a971164f8854b89722c5b1fc854ab26561fd290fea51493b90a5e9273f9bbfc9c85292a699692f12b4d4e526324895e8912c4c925459073274de89112a51c50a2868d956c10e655ce5ea25cd313a69aa4c114a7a8591c60ab118242a8620a7d21495a6b2692535394a446b048cac58a10a592549d9c44ed0a495268914a4690a488898d9254e9dde30f)
(k 7 12 0x4bca1c3c164bd608ff2ae3250d49828416934387895cec4aa0b49226f569889a87492f5e234d2743c2c67661926ff7da9c9799e25a7aa44b12c894cb42d8eef14ab147d88b7891941434d12f14f91912e58c1420a894fbc44497afb9791927c16489b398af11265ebec0ef3b49d3a4fb4dfecb))
(br 103
(k 7 10 0x44b044bd467987f956773d582a108da8556156596088c936931827713660a8552c50a130c8b18aa92f54647c8c952c511b2a5f678af5fa34d051a6a10897d8429a48982942bd20a50a7c256ff50aa582a7)
(k 8 15 0xfb46566b116658a4c588a12c5fa60aac8c822566fd78c2ca3a52c318265a3232de29f1662162ac62a4cadc2d0ab38d855b049b14a1a7470ee8c91f44c2c8ccbd462741dcf5a3aad82b34f90b27c8ca16a518630d525e88759a8c50e0a4ad8630d521869d2ad662ad1b4fb054f0f14646d2e11f51aa58a0d360946799dc4ec44a324648d7da1f2f0ee44d1d4610554993517986998a772be2776769a245095f46cac6992f62cdd8287216628638c89d889a3c7d4647cc92255112b82aa5e6975992923e9dc6447d8620b392f566a31f61dd5647d2b46d2550b054e232b1058c14a1939a6bd11a69846c14f1162d3a3acc3c49cc164e1128fd1c4167327699058ca7c2ccbd7d927315e218b2b2260a2cc9f8ca9d96ff)))))
(br 149
(br 79
(br 92
(k 8 13 0x2360a8f0a71de0ac112660bfc828c70708f305fe23446b061e11a41506c13ce0eb317a2a542143192a4a9c9e2224f0523f0724641d27a9c451e20e88a3e630ce92af5fa18c7504546953056091341d1129aa0a8b1f79afc465272fe26419112fc2871193a0c4fd4f234788fa34829e25fa1e419dc1270554a9c24c83828a12fc83889eb2760833d5c8f9529708382c9de6cf031d4e4e8f90546482c9dfe4947fcb429af392bc49c8a14d95393c160ecb049867659e423ebe9794d7f96e0a4bcff57d923d47fa0f2d464658d641d67054b88c98c8ca0b330c7133cd7e11e29e867307947a4c46ace1eb7)
(br 95
(k 8 12 0xb31530712a2a54b1f0799832d8f92d8391f4beae1a4416928ca2491a0ac92228faa67e8f131658bd5b89297ab7649524b525415822a493aa30732d0243d0728233e932747d4ca492724ad325e7ed254249c8fb4c97a0b4944893b04fd20ab764843d1e4160ea147d534512d182b7a492720a5eadd922f4609e6a147d5225ab732e32ff0c123ed321e8f92a79ac8799831f43c978b3a9c1d2734cfda49273f59225efd32e32f1)
(k 8 13 0x10711ed333c23e1eb728a2ecc323293b3d07478d38da84879fe2f51911baf9ff050829e4e620a8f49c3d6e122237193f5428f21eb70a18789cc9c3caa60a1425ec9de2c1618499871b1868f09b2a60a26de2c1678509631b3f443ea643d1f61a3c4794d8f8a12731f46c9f95f4164e8f67b0482a1eb769a9c46e0a46d923c63e272a4cb45151baca9246e73050f3a888d53505af9faf12a6415e225e36c9838464ee46d4e83d4c46a5e20ec914ed3236a68f11a478d32353a78b0446992b7878f314264b049c9928d20a2150510abd64adc4b91e25d6f197facc44a322c60a1253ca7448a3da64165e48c3ab4c91bc63e28449d3a4e637050bb24e7eac4b3a2a4a57c9cab32782bc60e24e78a0b491e249e0b390ea438a1a68a1272b182c65fecb)))
(br 84
(br 91
(k 7 11 0x9302dbfd26fb43c3d6263d58649a343fc8f4990f39ad454d3b4791b09534a3d9e444b187b4c49a1e7d8953d41acf679c152e21e43e265911e67bcd1ab911a648fb28b0523282a5ca2a7e8db265e4ec8ca0a970eec97f849b244b94e3f9642d8fe39ac61eb311e1fd6644c9fc653b2f42ce7f11b082d45165f05a49dcbd0d34a51a8ca0b112c91d445e6bf)
(k 8 14 0x8f10547bce0e3249ba0a19282c6d2ef3192c111943e7625e3e1059ca0c8dad5268f7facc47d0f26e82a1f074bb0c34d0e0d347c7d2610546d268f305fe1831f0f23d9830f20a28582ff61a9c838fd9792f6091f4bc8fc8d1e0bd38c1c43b05fe1dca9a53110ee3f50730542c90a188929495fabd3d84397a8fa2307127545424a5fa889ed860bd83c9430cef1d2831f27e83c45e6bf05aa9e3625c575c891a849334c2d4632c8864da3e698a723b373ec4758ad349c6c24d4e1ec935c92734d7f1147891a6ea113747ad43b91d47b4c3b8444d6b5223054bae447da613735a3c7b9fafde631445afc1a7275f9232fc8e8d2d34158a8f21e5f90543cbf3bae41a4936286d0aeca4d2c5508c324c2a67949ae43d8d28f82a9d82cf))
(br 94
(k 8 12 0x7992f7eacc79a5ecb30c61c3c6188fa1e7f598a12c596ff0f124cc38f838982c387861c1c61b0493b2dfea71720a498dfe52587278384a63e892e4439867fa859625aa8a6cd37988f92f1ec33b0d43293241f6509ed2ab97eafc529292e46197e2232734d2ef3305420f1608f146cf6a108da5cf6b94d84d8e31b12726cca508a578b054ecf25234d9646cff4a4d35998213a94c4c3edfe67c6c7d84eb4c8d93a398671ce729759c3d1243c4953abf10a3fd1b4aacd922744d9254eb244a9254eafc348bf43cf67a848d053982a5d72b7)
(br 89
(k 8 14 0x47a4c8d91b8cb0c20636538c10938dcbd0e2bea7305870f08f46878c7c62c3d6243c9faa2c997896c7ca893a7f20a7896a4b55f5451a545928f7984bc7d0f14e4b50f8fa3d87072222360e608891424ab265e3c47ea245092a10b130c1a2c7d1ac9798a898b0718a326a2f30f150bf586bf0c92c50e43d4e414a4a7221d6261bc4c943c64a3b513f88d9068729d0f10796a1e193414a63629d0f47e735f1724ecf364d451a2c458b044fd2260ca424d4e4bae58a25c30e5a47e368f32e32ff07f2565e4149693b24c859fc65fe14e5b1cc16cb27f878b923c2c4ff0523646e0a16349112958ccbc22444cb6364e52d21632ff13a23d221fd720e2931fd630f4b83fa7454d0aa720a53ac5a61192c8429faa5a487fcb52a895f90f17e55e5e87a6c2c60a7a84942a5c8d889968ff458ff23d0a3fa5592b7)
(k 8 12 0x8783864c1dfebb0771fa47e0e79a852e2d443e0e23e633cdfea14788f2241228747a854ec30a1479761a63890a525297991b88a856a1ec44a4c3d9271103490aa18db141198da851ec35389726c33936273274bbcc939113cd2e8f5cb3c6187b33cc30f6b9888690e64a4ff31a841ed42c9043c9cc550b0e0e1427b08f94b0dfa26c1ecc350b1430d42d314278986fd79afc464c54b9f618634a3ccf43da65645398b295a90f2328784e5fe937d8cf43da6a72623fdf6bf4491b43c10a9b319e661afd923cc79a246797e18a9387a6d72b7)))))
(br 94
(br 159
(br 95
(k 7 12 0x41cfd4469228cd325e91bf652a113e859e642d254a5fa26296a4a9d4a56e89125938a9aac9f25e4fa8c559314b5464fc2e0e11f55c2de67e88921e8588b89a548788b89a4a9d5bb242862279897a4a88c9c47cea88c2d4611133946957e87322692a228b1134594695113458e6895bae47992f41e7a5248fd353d88838aac44ae47986b5ba74519e68192845912d747e52a9)
(k 8 13 0x2529b8c17db3c20d3e3c4c90fa4aaac275e2649ac379165182fa5557075bae48da16236d32368fc2c8da4aff23e2e4ff968ab1e283859fb074f8b920ef125215d0b6083aa44955caac4e88dce5294889d236ff44b4c41d0a4491342c3fc3c3fc1d2ac95bacc839231ff274a5822c4ff1fe252ab839fcfd27298a3f0b598b927246d12711725a9e2fd6795541498a52f10fab914344d6a895b88da52b5036c95422233d4a56acf54a9c698d3162ab28669894a84ab34cb21fd727b8889f139324e254aae0e29c9316a64b3c69a7c89a368fa0eab7e8325fa3facc4157234e369f1413b8d3282589c4be34cb92a53eab79887a2439aa42f9520be9125572ab11b9ca5246d1246c8da2552d30ab0f61ac7b448ee9d89869a7e36254a90ee9d87b256ed7))
(br 169
(br 131
(k 7 11 0x8289d4f61e9cc441834b89cc42746594ec19886f18631a5cab22cc19cc9c3f8cb2ccd72de5e2ab275f8d70a94e982ab30c12244a74c1aaade1f290d70ab9ca7e0a35c306669f64861a9cd7192b78792724e54d2c3f91733102428fe3385c9425496f3345da445bf57f2526229d059c84bce5fe20b254c4859662a60b394f8548b35bca45b94e0ee37add662a4b76bce61f1b)
(br 135
(k 8 12 0x770fb44a9c26d929cb5c42d2e538932adae5f8509f6bf0910d3a4a84b25cb5cf71108d93b435392949d2f4957e50c3bb4c1de5a92c2d66a304a4eecf4d844cb5251254b686699dd664f48da4f39286b4a73251672953b044dd431927d4d83eca494c4c92d0d4e25296cbd7e089b4c952d7d8559a678ce5291221e27742b0494a5a9c87f1bd2a7aa4ab905f8ef2d4952942b248d87557e5a4e44b97e4bd937594a4a89599392732f1525cc949caea9296b292522549d649724e5132d1920e73d48829c933d4e5120ee4da44892bc6daeb7)
(k 8 14 0x770b2995e2a71e269b2c2ce361668913659ae4b506f5c92d59b2416572f18982ce7b1b7dcbc2ce4a898d3495137e8549722e4a97dc44a8a5b13979130449733128626cb0b94a516fd06b51c941ad315c933525431193afc112a7608c116f2d8989b09ba3bec93a9e36cf13e24ebf17e324d32fe4afd858bf0bf2ad722748564cb44ea5acb172fd898969a689a469f0b799afc20ab94f8b95fc9c2fe4e173517d89f918a12e65b2f88834e4a82885918c99691434cee34d124c5397ac9c96a461cdf64b8da0c68993b3c4152e91864a6cb77dcbe36d7038913395397e0899ca9d960b769835adc855fc96160ee3256eb31a64e56ecb27a1e3439ca9e36ff)))
(k 8 13 0x3191628469a253ecb33c65afcd7105978539ae5faae4e16a50c9e53111e64b65e2ac97a4ef14f92727c1672d948fb25cc94e9e32f5b84e9572d3f44093a7f0f341d569f10232c82992b74ecbdae25b071fa2cd6e4b5e73708b5b9562acf14fc9c78850bc51616f2920450bc65a1529f08b6492d44add3b2f5f897cb4c10fd699833767c4c83996609a6196d39991113ec193860aacb509f26d9660bc42d5aed39c8509921a52f27de2671866793ec119e6193ed37e83f8ab6bacc7fa7c5f8616b99e304f14fa6c6b99630d075fc9c0c64fafde61fe9f65b4e5b1f1363ec318eea15f9662ce7227291a4eab18635cf654ca6224a478a52672529d18650d572d838215564eb5c4a50ab30715f94ea91fe44cd329c3bb5c5d65eb394a256e284919653b844e8e7fc9ca1c8d3ea70c93c50a7aacd830f)))
(br 89
(br 159
(br 91
(br 84
(k 7 10 0x19307252bf11baaa4b191059792914a82c6452c7692772328788c9c4755584ad95929320e8c8598790546541559a608fa0a947525e94a34955fc4497892a73074650f4691921f2525f296492520f295f9a6f5)
(k 8 14 0x27d0a27d1ac90ab3e87a9cd1ab910f46e723fc9194905214f5314b18c826a148d648378ee8d5c8f51925fa1487d8c46a4d1221e8dce47a98a34c8d58c641350a46b242443ba3636b922d74325fe699221928ce167610792a3a8c9152f0c92adfe275a648cb4ee1fcd32acc10a55fa24c942827d23190ee3fc3c5c88ca1522ab2fc2150548962d388869a248d24446ae4224c169a75ea5908e9a6aa7a8d3226f14287fa7d924648cbc442b4c42b256220ebf14e7fc6434d3a9b898c15e3131473fe5a1a6524a4ff97c3d13491297aa32215560fe8d2ad7205153a148d2aebf22685a36d3448750ff449ea49a2c7f15734cffafa159295))
(br 107
(k 7 10 0xfd41cf121e69c6c51a372f0f14bdfa930a9bc60e14d416a6d38d8d31a75317f2f51a7c47e3213f198d91f22242a771b7e84fa14338ae4fa460eab09ba84bf324f13f87f193512228ed7d1a14a4fbc4c92368faac64afdfa2829bc7c226831b1dc7f1569b8b594afd52f3)
(br 127
(k 8 12 0x42879a4b1d46527371462863685846e7b394a4a6126c142c509271b448429268f10a50a8e328711d6088911f1992850bee36a72321528d324ab10554a4d1b47854ad4fb0b94196a69a7c7da4ac951943524c54952927294c6c649571d6089bc75e67713e163191be0a4644f9bde21024acb51a23c82a7d92494649571918a8ca172d152648a58cd24ee2162350b2ccb494ad505252f1216c90a4ac50e163495394d55d494fc650a0a61ccb2464baab24a2c4a98ca1ca4a7d4307)
(k 8 13 0x1193ed1e9327c2e4c13ba32ab0abb09127a91128e330b0f52261647d0b8c8c123c858d342e36f521678c650e46c8cd4c8d89d46cb9205470b119a99198dcbcee14b1b2362331b85a1c42d8247a369311b9e8afc6e32ab24a9f53c3c488573248d10f8fa32b19d8f12d48d152c979885444565e28caab1f11f2687f4650a915588cac437c2c3b848ca458c64609650a19c94a326d1c459175422848cac692ab5391108546d1c4151198a3a929118cd4c5c8b9172b50fea148cbc438ea82882b0496a15570b1258288fc2de2f34fc1c88a0e23c8597881224a985894929788e5e608f54cbc7ea0f0b040a6e8d898a98f87aa0616f36492521679c7c2251e4e879a230b40cbc7984650b42bc473074f9254443c5378fbcc3250a2354307222285fa0871de3ea979d0556bf))))
(k 8 15 0xb707f44bcc79afe2737096a05e612a572a254a04a52327ea7e26018eae8996a5c4b512bf252c9116969824ebed6e15796c4daf2f1864f8ab2c49f0b528b0588cbc2a4f1a2ca51d26e1633997c647227cab0c3a2ca45a9571d2724793f1953c1c3ccc19b8559fc1d4c5609e7370fe5b98b2f969372ae4bcbc4bd3b4a9524ec9bc1563398cbfc30cab27c55a9cd313e618c197d5dfa1564f8e4bf29c50a74509e23fd92c11fed3a28f1232ff16a2c6327899cc115652d3ed39c89b187193143cd3662d04d30773f8cb12aa325e3225da6232b13058aff96c7c2956e30d472222c60f3b8f82dd8707187110b734986c1948b751d4118218258913475bb4c51cc5609535356e2dc60d1e86ff968815145b927290adadeae50dff2d1fe55ca2aa42165282a256e9d0bf7fb065f0f))
(br 95
(br 80
(k 6 8 0x519bc306468720e439ec9b87b94bcc519133d887698799ed721aea324af340b3c4087b5c845887051ad1e9f25227e4a24a8f18aa318a6b8871de6ef3a08309dc3164679a1cf6ab)
(k 8 13 0x2dcab22c9f079d0556870f22945b95741389028f222948f313747b3cab8ea1610e55a3cf3a08a3246a0a3d3f1f10b48c5ca52f3359f64a45bae5ae20a9f2dc69b3c898d791bcd1e19ea341c839825b9644a58223cc53ee4a554c5839bc4968a314d794bcc92a4620e6b8cd867642c64bcc8710e5195734d1ecf1e65194134d1e9f8f9a45191e23cf6223274646bc95295b88322c35916b7102a306b5c9ec35d0744e6648cd68fa3d3ef508fa7da647cab07b6493f2f5192525e92c3d0b25e479af135b90f23a3ed0597c4c94c7d8244c85a531f7e869a83130d34cd1e4ccd32cd9c87a82252b769b5c97bec34d1e2ad471f8885065f1302a98a79a0c7de677))
(br 107
(k 8 12 0x46e8283aac2d53e0c5a09dd56f319e1421e6737ac8c8d9e6d34f8b51624d2366792a41d8aa124c3ce8246cf3699dd568f0fb97a4634c9f33ea62847984d2859eb59483d51ab119e444a11dd0e4649f7aad4c98d9721341071926c7c62a849ea329311d3cc4fc7da649cf30e630c7e827755a8c2c5264448dbd50f468358e6f521e775a8879dc878738dbd59224ca09dd5621e9327287a268d9e67724a5ac4423e22878aa98c7991a730be6b8dbd5a6b7)
(k 7 12 0x8f23e9f09323e9f60a9c479256089ba4cfb26e8f20a8791f55a6e775c84dd1f47c647da3e4dc69c7d56776287dad4468935abf434cd214cd3509268f1425aa8c1cc82a4cf211f39a528d9e505698d32253d14d42c153b3c89a0e9b93720e9ba3441dea6f828790e6519be1e20f112167755893226f512644ca326e93468df050e6519270f1373b8737a926b51ea3d47789b4d4eb7)))))))))
(br 100
(br 119
(br 146
(br 91
(k 8 16 0xff23a93116891660f33b5f85fced05449231ff4d17f3b4a9331271b5ea7c1e4675988b2ccfb4a8852051e23d9e10a8f08f3c50ab30cefb49ab48790f319059990b5984de67051e22dc8e5a51c1f4952d637570814a4cf8ea0a85cdcfb20b0f49894c2c8788f35e7e54d4d78c8dea4fd2f48c9ba670b8184499c732148d33cfb10a398cf69099c8c6bc767e35e3646e5a61085999292b899cdce6c15ea6c458863996648d057a97a12b0311e730e6516068b6793f0b39f90c8e966c749aa48ea16217338285fc74c62670b21f0549816cc723091a54bf7fd34a18b1cce9aa3c165a24c1bcf6399263d2467d905788ad0d2958ea2c0d31d3186b39afe761ec574cc4dd3b1f53394c2c5f87dab495a68bf3ee771d8187d90f4cca6950d6bf2a61cd23aa90b48cd62173348dae475237da6d7a9d)
(br 86
(k 8 12 0x1428fa4623ca147dfe27699a3e0a9f0d34fa0a8583ca7c8f06342863508f141e7621e3e7f7facc4cd1607b40e662ba1df642c45bfd66bf20e508f540d1f14281a3e9d24e9a2747f47d0e25a930fe49d354352e0ac30a17f8c348c5093affa687b12d3da760a4bc81a3f2308350a3eff43b1c1ec734f9364990b11f4d91f232b88f217373fc2065e3db1d0626c9f26e8da4c4288522a3c8f91b7d91e9511e23c7749aa63acf)
(br 71
(k 7 11 0x12acf11622c7f4ab0c204953fd0e9da0a20a919a69f67ad430e529d89f20ea17f849d424ac759e27c9314b6190220c9330e4ea182aec49a3e9da0a20ebb1131f7facc4f92624da624d6620a9348d8e4ed1f15c3992669c759ea9)
(k 8 13 0x9f26c4f8d70aecf4daf45e9574f93350afc499fe0df574de16b315224c50b0c5d9673b13634cb31a639b5c4d942c74993ebd0bd4d89b54b3e3a0cf5eb1c63a842f54a2368731d5246c6731d42bf91bf442d8e61841c2cc33fca5a6c619fea11fe9f5d89d27ca92545493f311212f54a19d3e186f51c5526b1333d8e60e72f42d3661a857e2160febd176398fea17f9c48585094a7f21dfe46c3fbfd3e8559c1c5083fcfea51fe41a85761063fcee4aa940733790f334590b41aa43d87b4bd0e83a857e0fb2857e2f4a91edaf2317e2941ccaebd6bc2c8fa0a978d7858429525791b3d360abc1cde12abd2bc2c0bd4a943073f8a143bfd6651c41b5c839ae6797b0b1ae2148978c1430cd350899a857e2770759bfd3ec1))))
(br 126
(k 8 13 0xbf0fab7819197a8d331d4225c9f1297a97a4a542bf0bdaaade6631c9eafc4daddf61eb3d5a847ab4a131c50afc5488f568f52f536b7a087aa3ead252a161c8c2f44ed6e5ea7c23d264d86b3ed7ea918e0fe6f22d7e1ee6f3ed761264591f4561a842dd269d89367ab4ca27ca1142568bf17ad34f9552f56f3316e598a15885bced5a8b067a4d5a508b733cbd4dbed0a524a92f42857e6bccc31cbf3d8d74984ecee81926652f59efb1e26391e0eebf18ea123e9a94b0d4a16e4fa15030852055a9316627daf3b0ca24d5acf0639ae2256e654daf56b1d)
(br 96
(k 8 14 0x10316e93c146991b59bfc679474dc9bc6d7e1ea9b08a955bc8c40d2d1b8cf246b79f859d5e530b21617b0b4f88da1c8d9fe82a7da606f8290b7aaa41ec7fa5e732c8d6a512d7fa1641d5782a7c9793e25e874d84bd0f293d87b3fd0b3787fcbd1b45a857e27d0b3fd764b5210959692da2c2c9eaab230854f88555cbd4dc156f330bd6b97e2f56e7f91925e3d8b79dc860afb05ba565a3c42de9a8f7a9298588ca8494c7c23d5a23c45a854a16c8f8fe774acb5fe3d44f89d41916154652750e1148c9646d47a860ac3)
(br 131
(k 7 11 0xbb9da14bd2852116e568bb508bf2ed4a4fcb49d97a2dc752f4abca65a10b297ac2c5f96e09f3bb0230d26322dc5b8c269ab44fa145b8bf4286316e6156cb6430502ce373d0ea2cd7b2d8592f4cd314b60a2dcbb34c5260a2ce768540c4d966bd8ead48291e51e064849398199a4305509ea16647a949d11e23a8f63ab482a5223c6f7f88f5d93a23d8ea11fe949295353a18c99bfd0b39a565ac3)
(br 91
(br 141
(k 8 14 0x91a5485a3a919a42cdfe85a461668d16656984cf8ea144fe46f50b935966930a9aaa8a15a75968b31f5261367d5e85cacaaaa2c4d93e7307d5698c8e87585acc3ea4c4daf50b411572f67a56d572875f9685ec74378a1d7d5745cb52a23c42a5a1ad7ab912d458d61f526950aba2cbd2a49f35afcab87b55c959687d123429857a9baa8254ffafcb68b3313613a4ac74b3031a163a9b5e87b8cf5f12acf09526ccebd49bec9185065a7a8788926b5ec8d364b45e9ea96c8c254ad26d0a2257b1d3187aaa44750a7a86b2630b4757a9b10aad398aaa62bd17a2152a56c7526b5)
(k 8 13 0xc34cc82c3c30d338584cd5a7713e8582c845e8bd828b530d3f7a9412d4c396c8c22c9f44889598216572d40c61ca45a86b7dcec5ab3c7d96abd4a881ccca29f65acec274ee5250b0533d5b1d1365e95261a664144d98699a832d91849ad482ccd2d8c899cb424df614356d255599c16423ec56ad42563d8ee37a55872915a30d333b93342927050e649849a07457db3c4d9f603dd852e5335cbf1f69b99af63b2f12b3ec95b0c96cce0a8783ecc395c14908b39fa5aff8c92d15b0308b26e7e3d6de359ef4120b3308b10a9d90a06fb1524e95a3d5034ab0e460935493b0512e1f6bd4d88b0bd4dbecb285067a2c9f1169d5f88189d2157b3317a13a6381bed36650854790508147966854588f61831a1424e8a81485f6ad256818cf918f748c6f998bd18e4ec0df61dc5dc0c31e569361a563b4d))
(br 86
(k 8 13 0x638ebfd0b23a7db3c475214b61647dfeb30ee3f831e3f2d91a1625a8fb1c8f8a147d2d63d363a13b214b60ac307fccd160e691a06877d8859d4871fe534f6438438919f4f74982ccc43ad58e42c8589f8e8857fad4438577fbed6623c5153e8308f8ea4c1ef1da2a42fb678859d419cc78ed7c8c85254a3f8e8a590d3424e8a9691d4669213b4918f2d90c15872f16aa087bd7d3e0ea978588716a977f89f13f2313e4bbfda610e8b2ccfb5f81ee5b23096d0ca145896a1d66ff07b96c2d8e16c7324c49bed9f1b)
(k 7 12 0xf55ac8c91b1c48cff5ab4c9d8fb2d52612f1f7facc5891d7d869cb4935ab3c8590b5e8b51124daf53e2249b1f4b913eb113eb5698b91fe858b991a2c85a469b0bd85a4d8e09b2c63afb04ba265a27c939e849a563ab567891a2c5554a4f8871bc438f66150ccc26e46fb5f8431acf716aa097a930de5a837b1c6bcec75a089f5ec2c478634f90b6386b4383ad04b54bbfd6685)))))))
(br 89
(br 127
(br 146
(k 8 12 0x2168522c50a348c8851cd1a255a620e56cfd528711620485235464ad374fd2ab714a22c8ca1685508874ab1c6096e1bd469f09fa3a76508a128c42a7c429464aadc8f9f842a5479a858e4b4858d342d4242d0b6547c518b778cee42214872dc9f5ea2447837a8c82a3c9da7f074f91f41c254d242c643c8bd5190742c9d0e63aec27d6e1dc8925aad63896cbd370f32b68ea6c7d3b90878c3d1d0452942ad8269a14ee27d1d15d5b119f841a1f432768f04720e22f30ae8eade562a32b14a9e92d34e8e5466f211424ed524a93e544a934cc237cfe0e7f)
(br 125
(k 6 10 0x26e95adc11e751fcee47cbd2b83cc3c56c85194384aa0b492f56f2f14221e8e2dcae24e878fc6c2a29fa1c3fade5e28f1b4fe5711)
(br 90
(k 7 10 0x223272872d25e2b65a46c9ea8d075ed4c4752f5692d8392f3cc56a3244c6c8e90b96c1d0a28cf341d7a1dc832ba56a3c20e712b50e56d1e752ee233f23e25c8727d0a4f430ce32d8388fa5e839dc4f8c685568bd47de621c8f0c62ba5c4f92e27c8d47aee232b)
(k 8 15 0x25b194742f63a4769ab70a9d5d2d8ca161568517a958eb0495bcc7b849e0a4acb4d20bf38a557a41495c642dd634915f5b9571d42c6c93a569ea5a2575f257192572d4287d256b18292b4644acae3fcb52b1111f29296adc4ad2e548978fbcc8ca928fa8ca2a5a8fab44b9524fd17113a92b49c49e571b1119f92918cab8dc74a188b9592bb2cb4509379f91b3ccb795d150a02fd1f93d24c7378bf5191f3dd1f1b4442b90ead528518895b849d8ea1569e623cf337d262b4104bc64ea2b60a24ead528b12343c8fe47ab431c7f3887f478770e68323c8b1fd5aa512e17e639cd5a4788b5b83fadcc12da565a1523f8714bbcc3f89795a3c1fd2a4f91ead13e47b063e25c49d2b6392ef313e20d8e14ac745ab4c15089791593d243f90f4b54a82cae22c3))))
(br 121
(br 90
(k 7 9 0x61a5f492572d24e8a88d4be7e15e568f25e5063e4ac2ba5625b2ba0c7d2e25688a341c4a9a4cbc4f489a4a574147bdc8f91f2b85797894a8296c7e065049799c28c9b1f95c7a97e7ed711b445411eb0b9f8ad3d4c3478a4a56853d5032c259dea95a4e5ec7)
(k 8 15 0x959fc8f2228d88f4fc4467f65958a1a6f3f85b1c9083fd964e8da16d7236f7111454fe57d3f10a7aa2b49478f5224de1eb1340c8dd245484522b49a3c7c3f50aa2cdd7e1524b55a7513f4be5a888fd8d9451e32d85a1493a2225b3f12e5092637cbe26f54558e2528dbf5550bf4fe268f9498da1481c545588acbc5090b2763bd5ae2e431d1b969fa8523689a564acfb45455ef410ae788573c44ac8f4a4af2f27e958675e9e3375f8254af1f4bc3c63f0314154cfdae2573f0ad2848a4fd534117f0b093418952bcbd8e4dd3b18f2f26e1fe8e31e5f2104bea2452551e5497b3f17e4794b4fd513fcae0f2523e4ad1e49c7f20e8f5b8a2a36948971fe5aa0c7c1fd0247cbc8fa833715247c5ba252e25b1f4dcff2b5f9271fc93a0e8f14a5695222e165890b449152432b3fcbd8e2362563e1571f8ad25eec3))
(br 133
(k 8 12 0x51d1f4bc94a4a97c0c31d6b3f12f61a4b210aacbe061fa60b0d2590888b1c1bd8eb59fe0c4dd6e4945b983296ba7e4b4979370deb59fca58f5711f92a7ed312f49c7ecdd7e3f5ae21e97ca45fa1eab17e50e1e2a65e755b826efd15e5215cea46d56bf0f59495622c549bceab79f8b725aad444fd0de4bc4fcde97a15fa1ea812a56f2917e4451b8f8b71271b9faad8f4111b4f8855b92f35c55afd1618242a4c529267f25e87adc3f8c245afc2e439c6cc29f929113f4d714642a7d6abd)
(br 130
(k 8 11 0x5b8ab2dc9311eb188c9c2fd7b1b08f83847c6d268e9194552b2f41528f7b98e939788789393c451b4bc26e5e8c8d7074fad4838a9c1d5635d0f4992b2f56e2430720f2b20ebd17a9592b44adc5b98e939788d91b83af49383fc9e0e5bcad3f2508f17b1b9787f6391146c4ad494792b2f50f2f7b847a4c93ac4a49459597b2f5bbec9ba5e90847cbe922dc16f37a492f63ab62a07f47c3d0711e49adc97b1e56c3)
(br 136
(k 8 13 0x7320e58a3c5252b8d87ad258e31e4a23d1b17af77d8731497bc6c5d9ee8f2924a87554b1d6b2f047e931b2e48f7b8b96b8928850da3aa3d6b2f63a4c526365e9ea1079d90f41ea68f2e64a0851a65e9f4c22b4f31b087a99079da3c1e48d9dae56a9f1ae8e8d7588839fd3e17f273dc6b9ee17f273dd174118e7bbec4791fa08938e9492f4834fad6be35c7ba0e7f0fa7d96b1f097a09630f11b7d854c6d16bf17a7aa4a5aa7e8e35c478bf23e36f70fe4792511eb54f97f2724b071ea7d96a41e4b0fa9aac46e7e7b8bf0ea8f938ad3d430a144786115e7e31cb9979d44d9492f50a524bd7a9f6820ab3f93f270ff0714754cff0f9281fe570f28a8dcbdf6b721e25e5fa1e8fa56878d83fc3d1f41d1e2fcc111a4aadc83a3e5217f2741ca38ff0f47d560955691f1f12a254a594cbd8ec3)
(k 8 14 0x4bc94a768f18225e813c64ad724a7eb1c6b9fa25620483a3cf19fa3669cecbd928ad20f3b10abd5aa7c49df692850bf449d1f454fead6388fa7efd6b82d6929f92711f37a9bf45fc6dee1a72583aac4ac23e4e2f6375511ead429292ac5faf52a0892b692204895ea07150895f8892f4de85a093b2f423e765597b271265ebdc5ecbdf653455a4c34e4e8395d95cec4be521e27f24e764fd570320e2ae4e4de5e9faf64ab718e40eae14abf31e5618ea118e47c7cc62942b63f4115b1516e838ad2558f2ba68a10fd8fa0e8f3044ad2ab7948f747c23e7f56c5556c3))))))
(br 99
(br 86
(br 125
(k 7 10 0x2fc8f24acf19f0324b1f0a19fd5626d9e1567f33e062baab8fc746199e23e3705054a1e3623b65a1a3eff25611f5317f337b8c319e4cd4155854a1c8f61d763e0955bccdfe5044951e7b07f3692aab2563db3c92bfe7f11)
(br 97
(k 7 11 0x3f9fe4bcff41cac559064ac55d0caf9aca692720b33a491d44686834fc1c0fe9d4187e95d3fd113187f55a0c0fd073f6be6b4f827506296a93f4d71143c7c4751148d2b9387a9fc7aade6e16f372224660a4b53397d260e061576be63297110fe7ec8e3e8f)
(br 90
(k 7 10 0x1233cc525372f042a0c77a1bfc9f22625a972869f41b3c4450b4ad1320b074f842d2f37679ac4392f67891a5ecf4f891a1d3625c50d069f26d571f20a414afc456e106750eb059793305b5bbdd1f9192d4bc1532b41e227b79888a469f4bc2153f1d07993a3a4465e3ce569b9ed9e8f)
(br 69
(k 8 11 0x48cf311e5fc9d2f23a9792f2fe167f90b44de6414ff3ce92771e626e5e267134f9fe1ad7e06199c1482a46b73cd1e8527e8987f42d7e1ff2b3588325e9b25e7f9de86287230c64ce0a9f2be18c7591adc3d9627b87b0bab19fbcd1f110aba9a8e5065e2274713f534be0a44e164fd2f26e97a3de6f512f0febf918a1d7c95a271109b1fe670528e999ee26cff234f9132228ea46bf558ab8587f0fe47ac50b26e95a272f79831afdfea1)
(k 8 12 0x1de3e20c7f50aac1ecab3f9238fa6c3fd2f23f11454f54150623e88d15153d441c14d69f082d265e48c4ae224be93054f9115b8514f711455e68f1fea6889c2e8a7a93112f8cbd48d9024ac9b90cb49f9fe978a9c1d3f498291308596d942ae1679d1479bd6827d10623acf4bd362857e26ef311d9bb3c4ad9f2f47891a1ccf1234eaae3e27e67a5e9b0cf4d883bd5034f9ac33d3633d3e2469f55c7c26c7f08a835587f20d3ea116e9786347e464bc99a7cb78291d48c40a0d9e13341dea7b79a3cc210747d3aab2468583dc165e23f2367a6c97a4679a3ca589b5591f918cf19ea141a7cfb25)))))
(br 95
(k 8 14 0x142fd10b4e91342d42f30ab27cff1eb0b8390b798851ec292a6a160b070a123d5285bcc26c3d93e8f5488728a852367ba3d4a28a851e64fa3d3a09fae8f7a2a141cd3e8f50c44c33313e9187fa471949c99c2d0a13355a549389b99a1647a7491a2628a6123e66a18889f2ac2ae3a97a1657646a17ea2c558a910e2f512a524608b32af63aa17e89b156952221857aa510b3fcd6a93d888a0b530538385393a8eab0f640d3f2f266143538cbfc8fa327ec8c2aca681c2d0a44454c1482cbc9fa569ba3f234785ea949d08aa1142fd13755c2c389424a91e4eaa5e7251277ea0a4fcaf8f73dcce2211e152f73dc4455893a94a93dc6c1ee8e1ee7efd91899c45fefb)
(br 107
(k 7 12 0x9b13f054bc4f9372342c26d0e2e526575560b58ca0c9b4f85aa6c5f1367f09526d6a9f3dc4426e162d442d6a7b4f94354c8ecfd254cd5707026c8942af53e24d5613e5ac9e221ec44a7c939784de52b51375e95725044c9d3e97d0616fd2228284f8e24dad4a915293979251623f8b18c9371191a3c559332d49397814a54c96432f3789fd050b294a0aa4b13f83d4e27ead45aac4506222c52f7aaa51ef3)
(br 92
(k 8 13 0x5a8fe4dcac27ecf4dbec7f93e2629b5a89f26e4b070cf1bd4220e8cbfd3a4650b4591b41d2e4452648c8f87f3dcbc8fa0f0b1f6cf4da1482875103059788ca561e5371111f8c91f4da7e4648d0516b1926c91c949296a26df71167a3c4b9362d4fb8883da6c2f64a9f9189b1372585bf40c69d28516257335055d4b9134991e22d078585aa5c92a85faf307d2829793e8b8989d27c9713b258384ae0b5704fcce0a44d2b91cb4f50852749545c451e25e83a4623ccf9bc9448e7e9b88f97a2d3620688a7467a6df6b7)
(k 7 12 0x41e1688aac45adc929fa88883c956ebd0e24787b23e224bc979ec4165e8f92aa454e368388f978215271f0f642a7e162173f4bc839ac97a3c9f871aec7e22b50494b130d1f1b09f92987078289298707858932ac97a0e24c9f9998455a2c8391f41d1ec38888dcdc7e9521068b589872b27f130de97a4a61c1de630c3fc9b558c347c6c4649b5589fb3cc347c440feab8e87f1868f91bf5f6a1)))))
(br 129
(br 107
(k 8 13 0xa52a4b91fa888c19188fbf437b06162d4057929866e589fc24b375057a25b1f5a9bde69b0c19188b6788b858529528311a17b374fe4aa0a6de6bf2224460e2e5070b0b3d6a45c44f64748b247253c5829f1e62fcb94f9023055227c94b3c4fd9ebf459237d92307eca5414b63ef327c2565245a5acf5aa8c17f254e87d4f85ca7c7d8fb92a74f61fc94b3c1948194a6ebf11d448fe55d0b5fa743e85ec75129f4591d444fb4994317e8b09567ad48797efb51878a7c49430cce7e48d0b9bafc2532585c3d36b7)
(br 95
(k 8 15 0x42c85b051113e43cbd070ab3b8aaa6cae274a5284a2a2aa943bcc0bd2ca6eaab72e64d8ab0fe3ba8c42d3a204bd5195248d3e83054a1de685a6e3e21679c7c21de73713e11aa979c1cd64bc9bbcc2a5e64fc1d432521660a0e21698a6d6e4553711b1f7984dd42fd2dc2848aa74a94de3ef3a0850a172721679c7c558950a14dcbc8d2a5e7070d6508519aca185cde4a6f142519315b82a4ad43d9c2c94198ade5e12585867a162331222304b79996433d46a1938fd2b4ab0b2b70ab2dcbd92c2e6e8b05b8a92845ba750f2f49c339465b9e616e8b85cdc3cd0e51c7c76152f322279a3e21cf33fab44cd3a3fade560a0aa53af328c42de7371114a5524f9470735b0c91843c3e221fa879784ed3a3f4feab1fb23938276195567f8ec9c4d94d4ecbd51cbd6efb)
(k 7 13 0x7726c4957261c1c8785f898c30fa61a7439a7c559fe0e4bd0f7d90f44c2a67d92c1c1465f97bed722d49f1bc9994d4a4bd9296a2d4b23ecbc217439296a48d0b3d4fb0f1254ad2f87bed36b708392855c7c47d024b51d47d56b55685b867156858fc942b53e2b4eeb55c83baacb923a47447e3a7755ab42ac9356addf6cf)))
(br 94
(br 107
(br 169
(k 8 14 0x33cab216bf17e67a6c7ba7c2957e2e53e5584fad47f4d89f0d39e9364f97eab42c44428ab27e4a2ac9f5ac1c4cc5f99f2919e5f8854fc961627c7da6c5592f4da2c2848d205364fc940ce9322cca55a9455a14b58e87aa2cfb2d622fd085a467f1bc1cd23928577db3d360d38dccc1ac9b8dc953ec11260399c48e9957e8b24d524744591d7da542fc449be3b55247254e9414cd2517e44c6d111a70b0e635c8d3e2e68392f7dc741cd7f1117f0b13f2308dcf52d5a89d92c3d36b7)
(k 8 15 0x2fcb72745faac6096e1238799e9b8d9111234d9847e96e935598c5b8fd3045aade5241cfd23f113cd5677089ade3a3f911226b75f879c6d9e3ed1116f131e71b97a2c48d6e41cfd558a096a7b112850c31127697c142156b238da7c7e9e620a79d1e361fb47858bf21679873979dc2fe162fe5e8b09b8d91d48d6e1131b60a7e662dccf19e8dc152308b24d6e4dcbdf641c5589d3b9474bd1650d3334d3f0b1562757e4d89bb3d2f45bce4b212824f8b7918b78e879a469b2ad4a22291a6c9f7a8832fcb713aab106919565ca369f0f348d1d3994a2dc7b4e891b04f3548ab88a6e4a092b04b7948b733e369b09ba0aac216369f3e8559825bc74286ab93c448888ed056e5065f13085445054f99f1b2268dbcd1649460c1433d365c8851ed57117d83d88d99e465b82bc6de69b2469f079a229b3aaad6b3f))
(br 95
(br 125
(k 6 9 0x51d361cca922cf73dc44919164d88b21556fd1365489b4e89792f3dca7231337f9337ba4e6324e7bc4d16b70fd2473fa3891a764e28f271234e85790cbd6ea3)
(k 8 14 0xb73f49fbcc49e0e27dfa4c46b13f055b87723f3f799150b74ec445293a41d365589fa6d6e2dd3f5514a4d93e13f151364fd556e6b1564289b79c7c439e64450746cf73da84c33309f999fe79850c9c1ad46ff09d508d707a991d46c2a66228d430747c8da3e2a60ef39f84ee6ef32770b16eff146398ef2f1074e87f33d075090735d4ca64fc7fa6e4dc4d93eb7998a9274a9a7ea313a7fa7e0e6b10a26de65191148c41936f39fc7c4dcf61ec9f1fe633cca383a84c325051c9e369791d9292712733d0a54c444bd114964e67a8c88a160a2929953a3f92f4499eb798854bf47fa6ea32164de4646c9bc2c534fdb1911a4c8eba4fc9fc764a1fb2342cf72aaff99adcd628e9b92f4452593a8c4de3a4ce2a22294ccdea92bf5428b))
(k 7 11 0x13f071294967e46c91cfe5e4945acc48d9827d87adc27f291473792b3c27cfb69894a6f250ff60bed9ea1083bfd2e3cc9f01e7372ba164a7da6d9e27c35a671313e298699fc9d28e4b0726643c99cfd2b27e99cdd079292f45a6c4bc9322d3a5188b43ca9a572f4dbed6eb9)))
(br 144
(br 107
(k 7 11 0xf30f32d87b50882a3ab71e6fd42d1d0b1e62ca657ec9c5b9821565fa2c8da7d0a3ccb747cca09f5ba55a6276b78accc8a8ab1121fd2ab72fc2dd16cf16e2dd2616e8b67cbe3a2dc9fc6c5b99e49cbe0afb27626cb79792725b074f8cf2aca916e5fa4e97a2c1572d39906498b769a7e162dc6f16e55a2cb2aa5e725)
(k 8 15 0x55cdd82cf12524b074f84dbccfd1564d93f253ed9e0ff07d4fc165b3313683c9410aff3f4959dbed6eb913e12d2860e077a6bfe3e9f6183fe2a1fe4f9de0b3312f4da0f2507783b0c87a5e18cd37fbed6e2564fa0c3b93f1f0b79da3e10e8fa6c8ea4d52fb67ab47f9373fe3624ea17e905097a0f1913eb782a143cecf3b1fe304ad2ce3feaab7458aacbc82c1d3f2d20e12f1b41d0a7e84be0a8b5689f2aa82a2d82a114d4f9e71f998a3c2d2f266ff21628c9f7f9ac7994785cc479854bcd0b98cec938ff968a92167fa7e0ea114620c4fa8dfe2a5e71f928f33f428cb714725448a3262b74a93156cb44a93e24aff3b84f8eeff56c7c3584fc1e4a09d43aa48b569faa161851bfc519872f1192a55a7ea1c48dfa16545c8cc3276a397c9c7f8a3978ff1472f246954284753a4a98c7fa5ea39daddf6bf))
(br 149
(br 79
(k 8 13 0x10734c1a68f1dc93a0d5acf0499a68f569235cadc8391e50a4641afc2a6bf8885cadcaf90749ea6bf82892a2282afdff3308f5d96e41c8f33c9289382add723d5253fc7aa4b2312699c1491a0ad30fe54b3d5a7d0699728f26d6e11eb9678b71825b9254151e6908f2dd3b112664da844964e224a1a3905444ff998b73f5ee67a157e8b20e48d055b90720a8f11147b3d7211e4ee3a2c28182a4c43e0a7bb4c418618c877102935488f46da6cf56ad446483a4a88a34fd0ee88add7e20ab722282c9c47c3ca4a2307077284c649cb71fe0aff13a8d87f7fc7d5ac3)
(k 8 12 0x8388f285febb03fbfd5ac30b90fead928bb2e4444fe2147f4dab5f64443d8d349ab56acf0cf5084ee4a8898c4450e51dfe737d8388fe8f2848f911938773fab586bf2663fcf348e4a445f61a52f47488b0d7e3ecb50f23fb0c3fcd622cb530d1f611fe3fc8f1a6cf5a867c748da1f117da144588b1fd86f35687d02ba147767a2c97a1eb515387bed36b70fb1a649a3c8893b9786b7fd841ddfe16a15e4b655051ef35b8f712e11d9fa3d2623a931022866e9b1e63ce6e919a68f928a3a6e9b20a46c8f8ea4df6ad678ff20a8abcc3fe221e69990711478f30f679c1d432516e928cf475133b899a1cb0adccf266ff8893326d428b16e23c3fe22b7318a3a1ce6fb021d5a22c871fd6e9d8886b508971fc71091a750ead8fb0d7ea9))
(br 95
(k 8 12 0x11d3f48fbcc44cee23dea46d073cd428f96d2233d55488d148889f1ec7f21d43050f623c88a527b218468f72913e3dc44e6f530ccc1ac8f348f37a828e4f1d3cc3994628e0a79c1d4233ca0bce3e13723222f32471f20a1ede70720e444f5478f36b8f310f238fa0cc3250568f7333a91b48d0b3582de676707ac8d0b5b9ac5b9057ba3c46e22d7349131fa88c2cee44c82a83230cf42d465ccf74de4646c55a0867c9d2392c741ee9f478d78d8f73350a2c47e4a14325828ab125398a355d04398ee33cab7b9ee22fb)
(k 8 17 0xfb4793e494495053bb059ea11fe47d3e21e7717c79c1c0c2f52187ad0ce627682d6c82c4c31a0a6b6991349889d05e68f5b88ecdc9ba6c91a3b1f0878f8ee24689c4489a4c48eca8ec7d1eb520a8891b24a8dc1526fb67ab46792641d5648c504d38880cb3d27af588ad52591a7c5ab3c4964622cb54963a24b411621239ea3ab54948645994d388aad1e0fb97a4c318e63ec8f49b3c7a91b458d313641c8e4a9f608874ed29136cf23a41aac24aab888ab8ea2c495562ae46fb129495ea1c49f2ae2267ad546474194958ea4c4948b2d63a7712a069a3c7f3d1dd6a2c3232c2d31a729126ab92c448788f6984452535ad646f55b94111b888b594bd411f238891f3b91f445362ddea34cab83c95e6d7)))))))))
(br 94
(br 92
(br 146
(br 130
(k 8 14 0x21e93d4d4119e8787b98f2b97d2c7b94e6b89b67d0c156853cca3938a731c42bdd3618e5fbcca3548d733da62cd2b1224eb5c4e88abf5bcfc4d86bbccb74889b27ca7448cb08b32adc329ed3a2fcb72ac4fd6ea721e54e5e34c3dafcab9fa6d0a24c24c7b4eadc6baac2348965a7c6798e26f3f5ba6c42d0a11b3f5ba9f164121e31d5229ccf35e8635e162fccf31c1466f4593b550ce458c72fd3a639392733cd76992f2344e9527b09b6785faa58e49cd36bbcc53a8e7e8312742c9b638a70a755a14859a6f35f837afc9f6584de7ea725e9b13f2b04f98c43a3897a2c9faa8289ac7b4bc97a7e7ebf5bccc5ac20ca32ccff0b0fed318e8e3fcb71669f958a313e37acc27cde5597e6334ea60f651aa47994659c9c799fed32ca1f4d7adade7f07)
(br 121
(k 7 11 0x2dc27d8e4dd9ea128235d26ab046c1c46bfd6e07b9ba6d9ed313627e9b35831a0d3a276a3a6e97c849ba830d2461ad1fa68a9142cf10a6bb291fa0cfcde297073dd2f1a67ecdc97a473f0f6a111242885a74d34fd0755106107519fd04c2bf)
(k 8 12 0x1377e96ebf0a726d6f0f16ed3046a9d0a29c9791a9b5bc8c538459fca75f8c71aefb1aed314e35ea70f498428f746a9d562fca306596a4648d0f3eb2d3e21e7d9a626e5a7b6785919e9f8fb9793fa993e651566997e34c4090abf9fd04147aec3e522fcd3057aec3c538d61adaf239fa356f110ab6b98e11aa76789b29cab5f869b3c469075090f559a6d71065387f31ca6459a6bf3d829cf640cae1ad3ebf518d70771cd370f21eab0b38799ed306b9a461195161dca64d899c9cd6bf5bc2c5f96617e8d538bf558b32ada634c8588b5484295da6bf518d3142c7063509521bda6234b4aa50613a6915d46bf20e9189d2a48d5f94d87a7d9622c9328c5395585aac4f8ee4084329cab1566328d0abf0b3858b309d34da45997f55a9b4c3b8d62d9233f8ce2443b8d68b1a67f19ec21a6771ac599a67f2c8a742a356eff)))
(br 125
(k 7 10 0x4b936538cefd08d4bd36b705fa8ccb286b7968a332c97a1eb70bf5b99715a6bfc28226d4390a163651d4119e4b4a377d0c90cbd6e16e77a24979fe4b5df61276a39414b52197afd970510f4bccf2a6b734e5a3f467d343fd4717f534bd6f2d4a835ccf9fcc42de5e5f8b77f8b726d9f2d8282dc7b5fd4c5bcae2b11)
(br 83
(k 8 14 0x3f42aa855fadc14d1a08346a15fa5bc8c2fccf91926838bf518bf3c45594d5f8b2913a0cf448e7f4d78a1499a1e558879de8578842d357f555b88fa7e5fc84469e246ccf4fc9fafeaa857e8a303fa36722fe52b77ac2c3beaa838f12fd4611a78a14558ea43cf116686aac8da66bf42d5455891a674d46c556eff10f5ba822356b3f62a23e650b74ed045ba3433cf6a17ac443fc6bb3cbf468932accf4d8bf858932da8d21e4e64e9f9ee222ac2a6ab989ee0e3fc42afd460338fe7b1cc2eaccde8914390a56778bf1bcab9f94755c5f9df554fe160df3f3be828502ce7e7f0a28b9c9391673f8885942a356f05)
(br 153
(k 8 13 0x3d420d8e5fc143c49b8aca7e0e77c158e3f44c4bb0510237bcd115f9ec3fc7fbbd2e6b83fd1196a5c4e92e4dc158e10d45bfcf321679a6d7e35c2b8febf55a145f92648c7d3d53e31c8fa5c6b98e6f1e29f1363d93e27cdebf79837bdc37b1c26cdebf1233790d49bbc2228b93913839de9f82b2c44e8225c7faae5a1365fc8c859fed33c414d7e77a52a690d157437f8ab2fe232d4a86f27c4fe3690afc5fbfc27e2634dae7781d48535a2d7f0baa8bf1de5f8d6ff0bf358972acd33ec462a3bc7f1de839bc44916bf13f8397eab0774285fa15160f65d214de9d1de1225d4e4de9b05f9ad1617539379073ea7e0ab7)
(k 8 13 0x2fdfa5bc8c3dcc735cde1ef234f826e6e6bc6d9ef30cb969e25fbfc35de65b91b2372d0f346e8e9ba8721428cf11ab71fe67a0e7305035942bf1ee5f99e50bd64633cbf0bf3da565a2573f1fe4f89f41cb47f99f3982c44779ae6397e2fd4618e23697a4ef145d54698bf45a149cbd56e43cc7156d72fc7792f5fa8c24e87a3622e27474f8f713f274bd0f12987bbd26cb1129c88da5ebf4292b2c35f3e82c68977c3c2ce7f1b12d4e61a57d2f9fc4cdeb78289735c89a56b74544fc9f6b9274bec20d649ade570525e2dccb7b8972858e215ae35c6b10a835fa2e22156b735c63cbd1f123aaa2a444b7828c720a49de2b735d169f0d73dd1f8683d626b724e2a4b73d626c79f9bc8689bc6d134351f9fafde741)))))
(br 84
(br 101
(br 127
(k 7 10 0x43cbf34cfb0835f849c753d7da945093d5f94e4f5f7152761fcc729e464ac1dd3e539be1e2dca731df72513b50ea2576524ac2de5efb20e7bb0c95a52a7a487ba0e3bb0c83a56a79c894d755109f24c83aecec5455d44a57430da44a5634e0f3992c14518892dd161f6774988b24d4eb5)
(br 130
(k 8 11 0x46c7f13e61a743ed3a3ee36b710d4f8fe21a43236868b730d3a595fc9c46c61a753e46c9d4b91b1fc932756e4344fc6c4f9869d53c3c17e8b30c1bd1669ade521175513937b0ca4a729f8d84fd4ca389fa9d549991161d253b0723622c7716f2b948379335fb0c93a98939fc95c3c3f9164093abf86bdc27cb716efb30c5b893a9c953a4cd232629cc9e1a2466f0f7378f792a4c4eadc3bb0e52ef1de2fde65b8ef4984187ad44fb274f87b9fc20e4a9d08e50a4e5ec7)
(k 8 12 0x48d073dc7dbbc295250659190224e8352d853a4961a14a9d23ef79483bbec591be36bf17e8787da5cbf17e5ab1e5e18f1f18e7dcbd0f498f712953c3c459537ba3622c388ca7f12e8390d93a0d3abf6185a9f72f262869334bdf62cafc2cc3d6e46c9d1f47a83bc953a8d11648d0f7a88fafd0f23e87b4e4a6518e92a853f1106ba3e9f69895b0c20c7fb7c957e1a65ab5c69933257415fbde1a25c97ad4999255065e7bafd8ef3)))
(br 95
(br 91
(k 8 14 0x112b529c4be929ebec29c88d064e3d50521aa72d67e2d65e44488c34d729a7e871889ae6624e9f8ff999ac92a5291a5e99a7ed70658893f4ce4b0dbb90c4fe362473d5053f1fe88cccd64fd3b4cc32a2c44a9c44ad61a555150d3ad8d648ca7250e6b5065888899a6998a66585a2dae4752f14669bfc2347b204ca46d333fd2f3dce3117dd843491a11646c6c28e3645cde3a04944ad44692545996522244bd125d05d4491b23628e6e6b43445beccb2513746e3a9791ba09c60a6f2aa4a5118287ea348ea5228e175523688c154e1fb1d4448da23057d90b3fd050e246dfb1d07b4491b295a9649b8aa86b8a89f82986665049107332a344e9fc899289f9026b2256af3)
(br 81
(k 7 12 0xff3cd2f26e187373fe5e47d2f21b27888ff4bc869572721d4443537798435e66b26e2bb3e4a4a50d234815a82bc2ccf539f73f23e7fa6e3fc7f902c3838434ea4091ab53ee2215c35a348392b4c8389113735a34ae1f6504ea913b8328b2751ac328ea3bb0cfb4b85928e690593d93f37a354f1b2369fa5e1564091133ccb611258299e6f9386f9b8fb4ddfe1030b444abaa6aaa93053fe0e8b)
(br 121
(k 7 11 0x11510530a23490e640ad4a69114bd2b4de922ab1b4de62c30d625d02454653f86f20a8ab0d13411020de9b448ff251223dc9d3f8b51bc7f4d8c70c79296b3f34c1be4a1be8261a75067126e20b373dc829eaaab1c9b9ef0d18e869be664dc35aaac74356a4bc52cdd2b619070579fcdc4dd42282b2cde1af717144b1e4a7b)
(k 8 14 0x30cab48c459418dc2c439567b91621c8b8dc4446e0a4155610669c94a722c43ad61616a831428b7f888a1c831fe889117aa2d87070a59b91baa8a72aab51558d9a725858c754c55d1c810ba5398626c9f9bca531e4b55186174c3498291b292f723694b3c9b9274bd474dd0d458a529c8b28294ad67f0b7e8869867dc147b94e619f68d12529cb5638ab31e6221ca7116f724a7bb1df67111614e8d125839256394e9b22e7e2acc7b3a1a7d99455861c6d0d678d30ca97358535388b3fa86227b))))
(br 107
(k 7 12 0x10b41c48cfb34d0f33d362d4fb6390f55c444f89313f2314f0f34e16048cca9b92a844d91649bed9ec10899180cb1d67a2df65585391b449cc4dd9e8b5a88969adc33e4a1bdea27c9720c504de4fa6e461bc9f13e21a778f9259fd055649492d049709b8e91a436826f1153d666456824fe4a9f698ab2829b292972dc5ba7d6af3)
(k 8 13 0xf711f60a7c60bbc1564fc1e0a3bd6a7db1c415a6474c17db3c3bcff43883bfd2e4f81de22fb41c7da0e9727c8384e52982a1d820d3499dd46ef61907126f36392526c4e60a92b043ba1a24c499dd82fb67a847f92616b11414f62530f11113a7182c1c8dbf49b9fe948ffa88ff54e36a3252195f621691a227fc9443e22f5508a9cdc3fc6fa99df6b20e77d54958614488920ccb2982b058643c5093d5ac0c22d1b7d8891234dd16715abf432832c8d1a26f2508b929954222c21e464766f61091cdca681cf56a0fa378ca9b82a8c2248b3287f8cb25508890897fa843d8e6459960ac167839a249d08b24ccafb2364e9fe42d1124ca3878ff7d87f2229d3fe0a8d03be367fa8d1a1cd122252633cff45ad56ea7))))
(br 68
(br 127
(k 8 13 0xbf0fb399053ed26a704fafc97968d38296ab316a3bd05539052d56620c6316ab35f8b3698bf1865aacc59a9ce30712d4b8a8a7c9ca92c38296a2d52512530d3ed35fbcc1f6bb13ec350827e0ac313e43d1a27c8723a22e0e6f509a7253ed6647477c944a64aa10b330cfe4a491ce5df0553b047d86b16a7308692f7daaaa4a153a1ad3e8b5f850d497da2c4e56a7da4c46d3950d6a73538d3414a721e5f9a72512fa4bed66b709d16e9f8290f2fc94a924a6862356b9cc154e2345f8cb5517e389dea50fe0ff2d77c54a187f25aefa483f8ce9f0e250d2b3fa9e7305619151671d4a4828d34a443c16b697ce56a4748aa5b430b78ecbc8da5a25aef2de3a4b5435862a21d472dc90cec5bcbe0b497d92f1061df2d4160f3b08731d074308d20e468789f69877a8446a0ea70a234cd29f82ce477ca64acb)
(br 121
(k 8 11 0x2dc4fd42cf10b3f66ec713e5b94112d939fa92a8497ad58ecb12e9b818737829fc618fd1034943682977b8975bacc829ea868a116e4fb4e921427f0f52e96e9f4591b31c50c0d0d37848d3e9723663a6ea11169f8a0c351b4fb4e6616f3f40c4d92e4583795d6626cb79fc6c5b88e9bd363f50b4bc341bd2ec75ab5c9b8b78389b2dc8d98e9fac863915414ba9f29427cd639ade6641d2f23b3726e7bd645b85bcfd034d89d4fccc2cd6e5093f40d3631c9d4fd04de14a8327e8183d8af498d8571ecb786a6c3191a8596e525417ea5d6a1ee9ba949ba349bc2c4fb4d86bf)
(br 130
(br 91
(k 8 14 0x2fc37939aeacc979ae5996a2cd7ea525e59a1e909de4bd0f22c97bdcc19588b116651ea59a16739f8ef99a6c958939f91643c77ccd0b39a9c35c8b52829a2d4e19c7d99e8b4d8a726d2625d6621e91a173f4b485a2cc139cdc4690f1f72f6584f9bc8b25efb5f8a1982735386f304379f72f5983eccf4d94e4fd25af1b2667d81ce4a9b1fd7e3edae25c8b2366f494fb59837b048b1fc4cd7e379cd4f0d1136b92f599ee2fcd71966b97e97d051643469b2c184d686afe6644cb34ccbf2354e25ebf17e69a868692f59bdc435432533b4bed22feb32b928a49aebf292ef1669992146d33a4cbdf69d)
(k 8 14 0x27c67a9c3d8de34d3ebf0a72fcf6378a726d9e4fb5c5397e598d70a52d4f6bf2ce5e29e161af1b4f86527587071a63ed9e0deef1167db3c4944cd4352d0f290e73977b0d4230c3dd0761a7c4952d4e52961bbd6642d1b3edae3bc42dae679de7309f2589f2b2c32e89f1dec337a743be46858d74f94323759217296792b252ef619954ec11ee30e0e41cf73f8b0a8650e56a4bdca09f6d79787b2369311b4a54ec38790715393c8c3ed4a23687508fb4ecbc53942529274eb0d7e2467f2c28d34c1bc934690735d3635da71b4f824def1d4b5254e44f89f928877d83fdad23295869d2664bc939289d61ca5decb))
(br 133
(k 8 11 0xa096b2f0ef5a9a658553435375fc9426ef550925879a6c105fcde4a2fc2fe7f378e853b1cd718e86afe82fd27a96a422d4a3b0e3a14b54d7e812de4b0718e34d376b8c72ccef929232370f5391b16e6b8d767d4c9f99ec716eef5a8ef618b334c4b94a34d3ed714e4bdaefd0734d94e35cef5a8b33bd2e69ade83390b35a9a648ca55f8a98a5aa986bf34e0e29ca114e47d8e6b8d767ad467b4c53a4652d4152afdfa33cd7142a760899bbd0f14159a5c59b4c539072837549483a5f5545afc43d4e43ccf6b9074bc819a6fd5fad56f29)
(k 8 12 0x3bc77afc294a75f9c41fdee544949252953b275f852a75decb14ec11361cd4e4f9252d426eb2fb0c74351baca9dfa27c46d0d929eaa111b7d942a7608a71f625d6b2f2356e2fc4dbec77ad426df6c117e29d1b17e4b94e29d27375a832a2cc70a724e6e14a49ad6931b7dbf45392e4957e1c4498e7375a88b43422d360ca9b3184d995271b136c77dade3a29c40d235388fa4681a9cd75abf45094ec10d30734dafe4a116d75a83d91639afc39916b553ade52cf)))))
(br 148
(br 80
(br 96
(k 7 13 0x33c2edde6bccc0fe7fcac979feb37b848d36839bc839668742c37bfdde41c9793f54cef9188724e169b6b8ef1233bc929b67c940df071ddde1dd2b67b0c10e7f928770ef61a1c8799e779ed2a21683a1c6f081aa69594777b0d0e651c88599e45a947790785c94839fe41e4e85883a1c95a0e8377c14d2a7)
(br 101
(k 7 11 0xbf3da5eb511f91a1e41cf747d0f69c94839273dd073f895a4e1e35cc741c63cae5e07f97a6c43c9d7e1253907dbaa73332464e887266937bc95df052968291f3f52e43d4e10588c9c21d6a52bf57e41c43afddec312b50e0ab596a22ca7618d33be4aff)
(k 8 12 0x2d441d8e2d52f6b8934fd4e21d7f0b107979de12351d0e6b29d7ec313f34d9e43d4e29d250d392a6dae49d0b34c859a74b16a9b5f8d73bc88a16bf7e8bf34c2d57f331365d9a61ac7f34d7f2529c4ad7e77b0e0e1fcef42c77b0c2fe16fd3486bc94c320aa70d3928bf34d6a42d4e49cd33bd8707186184a72d4c35fbf4b27b1fe25f05216f51075d9a7257789fc9cd34947abbd9e29a7ea228b1fe67867a38339b66e2ad0b3fe0f2510b34d9eb55f8ef17f1120e5fc2c8586f839de5fbfc4464e4fc8b858bf77b3d4e0ff3ba06a722222c77858a9c1c4a9eb4d445256991f4bc5ad1dfabf10e47d373b8fd4957e286950ff9cc1525839397abbd86a3)))
(br 96
(k 7 10 0x1a6a32dc20ed351b0c4156e34d9e9b0fa414d37b8a326cff30ddecb1fe0ff87a347796e48c164a1eeab4149561acc1368d87895698528654dc960ad70216ca4354a41d4392aaa65558b294aaa9942da55e2214839fe1fc8b938cf858619ae9d779a60aa7)
(br 88
(k 7 10 0x1a6ef33c234972229b5ab5ca0986b310711aa3214ca21e78a0b0724e1961677a8cfd34905444fd1e28296a1df552d49fc151aa32ca9c06ba35366f829fe206a9b5cc75a8f70f14153aef6187fbc42cad4329050feff2ca354ecb)
(k 8 14 0x1de9b16a83854e16b530d46133a69ad6ebf0c34e8c35183e8b28fa5d6acb0ef2fcb7a08bf3fd6a32d86b30f15d96e518a3618f7222c70b5243059785da623ead67eb733c67899a349720a869bc4688d4ce0a7d5bbbd3619eb514a495562ac878de9b216679656a7b27e34cb54a8ab0cf37c1487ad536b76b87b9aeb50d32ae4a2170f3dc3092eff5aa147fa8c4b9568291643c7fa1eab0612cb4e4ab759861aac69a16b50c32cc449287b1371b2556a8514a134955587b30ca9a7f0b12ecf5abf4458ff42c4de167f9ac234ce9bb3e4a2227ea4a6b1de699fa34cef96a5586a304596b0d35c45acc408f6222b53aa6c9a494b54a8612d4b2b75f8294b2bf05fa1e8d929864bcc310f5b9f56b110a5618bf43c46b4e4a5abfd9691))))
(br 52
(br 172
(k 8 12 0xf135c7792560a8446cfd618b77d91b2864abf1467e91b49542284f160a9c6b8a1928bf285f63f4a11e2c153c7446d0759996077b0e0eb326e34c3599e718d92530e0ebf48853b3c92afc92bbc998ef9294349c92bbd870712b7b8bf1872b87a0e30c9591b83a7cbf939251ef3977b2d4226e7db3c61a4aef1de3bc61c1d3ecb12577893b0d3eb31254fb5c67a7e43d073f830d429d2ac4287f92855c1e4265939dea760c144b89f6995613ed30654fbc5961fc92add411073f86f93c145bbc566116c733c6b9ea196c735e6631d0735d1643467cde4a7f1ee6798e46d376bc9c27dae67b4d4230c92a0a4956e69840e4b417ea449292569a857ef3)
(br 156
(br 130
(k 7 11 0x7f49de6c71e263b3c3fccf51841e5aa31e27f8ff48cd65db0586ef09f928ab458fa1fccf3050750b5c7f877a8c6bbce821e6d73bc146799fceeff10b1feefa389f1bc7f9fea7079287fbcc3fb0586b30ff3bd462353e528ef27d6227cc73bc49dee639fe77cac4ccc3938c377c1d42cb0e265865519473fe0e1ec6399c95a0e7fb2c9f99e77a0e7fa8d42194a5166518e641ccf3bd0645a8582a7)
(k 8 11 0x3d58692a84d70a18d98e3d5e2a70cf20ec714628cc161bbd423d48b16e285df2530d66284609f43f99e8b6b9072d68394665156214a578b043f4ee43e7a27f371828dd1c78a37237a8a583a854f0b19e659664dd1b6b8ab1ae67a864a31ccb2cd8633ccb2cc9bb5c659376bccc65966c3a685bacc7a962d72566b889bd58ea1a0bcc51925146c3508595e660b0c698a326e69c1d43255982853ec31428789f0fea169c95961f46530420d0792a845199660d354eff))
(k 8 15 0xa70bf6194ea31423bd4ec12dc2854e29ca17dc74156fb5f84bbed66538236971ddf6b30ca50a9c34cef8dafd4612d5fb0c30c71509e2a78388e8577dacc1ad0d45848e9a917dafca75b87d9a65fd5469994f10a752a2aa165842acc2aaab8ea9c5394aa160bfc46d3e4b95607d4fbc596204b73fc968b7a0aac7f9415bbc566254a08a0bf586915f82fe8e2fe4613ed3a6ccd4118e34dfe678813fd0d3f57ec350bcc35cbf7992f6583dd666bbcc53c1c4e9ae7b92b7fb2c598f76599e2adae21e7fb2d07539c68614e4b587072569189d99b2dde2fcd71aef341c28c9f58b2da705)))
(br 156
(br 44
(br 83
(k 7 10 0x518ef4fca583c2c20e8d30d4623596ff0fe9587f51833aac7f9fe0f0514a8a89fc6cc7919272344f8f67f82c447ea1632dfe236221f43fd96f720e51cfc4d851cfd2b46c6e0ab110b1fe88a4769555563fc43e7a83c2d420efa6c2cff78841a844f90655a160ac1)
(k 8 14 0xa13c46b89b77c8d590d769c443bd36284246ef4dac4609629f65c147f859bfd1a13ef342c14d66ff698b335d5642c658ab59bfd8223633e6e63bcc63c2c1fd3734e0eff50850bceb22dcc733c5bbbc3f87f29acc5593e3ccb74da0ed7196598b733ca994a6f4db0435cef5d88da6d9e1def52a69b0ff778ffa9c1cfe2ec42d8e7f9fccf29a860b2518e31e161de6badc5b98ef319625d66ff5d99e166ff1533bdae59c2d0210b3bdfebb0ef51b3d4235c13747137236bbcc65bfd6235c32d8e678cf1a64dac5aef3ac8b731c9f16eef13ed71666b8d712e6bacd021ec85a0542bb081519aecf1076b8a326d96b182ad4518c718ebb1e263b3c0cf6334d463fc7fb3c7faed82ef508fd1fe7bbcc559e20fe9182b056620a870789fd221fd829f25d96c3))
(br 80
(k 8 13 0xcf1ee86a36a70b529ea627ccf29e36d724a998b334c53aacc7889250f6b529e162cca77f86b29cbb61c1c6398618f23538d712661a5ec74fcd385bf47f8f1679411fe679bc858bb33e5eb520e42ceec377861bfc41e7e256370b53a8c29cd731d6a41c54cfef7236d707f93b1c93a4648d3631e564ccc383bbe0a2343f9a69f10eb530c3fa9dfecb2562832559861bdcff4b8cb186f71e27fc1d3e25e931419f9fc41cfecb6393f31d9e16624c7f9fcdc67c6c1dcf549b1daef3)
(k 8 13 0x2ec6b51ad4c31ea3ea6c4bcfa3bcff51936cb0f33fd6a61acc2dd6a3dc43cfab7222c733c1e27d16eb58585b9f50d82bbd3633c6f10522282b4cfa9f0de4a8f32ecfaab10b4d8f34f97646c9f67ad5ae2225191b3c4d34f9f4c31e631cf34dad59627cb71eaab1564f96f0516f0b12e78956f320e2acd38583faade62ac83b4dff250d721a8da0e9f8882bb5cef2a707858d727de624c839e73f12f1b34dfeb51fac359a445a841e0aef518659af051aeb54d96621aff42c5555633cff2acd75a9c54eb1)))
(br 97
(k 6 11 0x166972746589753ac40fef316a78bf56641434e0b073cc69c445a9e2fd5f8b565a4429c95329e2c1256838ff4740f6bf8ac464e23b074bcc177907304f30f711698bf18e40c745fc45faa1)
(k 8 13 0x4b46baac4fb4cacafc5fbc42fcf65353e254a5454dea10f3214b75fbfc2957e6994b07b5fc8d431118e5b9de5080fe34d227b8890a5b9857e17e4f9119792377a84639de4fac5970520e1fc43bfd967e88727c3de1a3f6367b888ff091a1c7b295431160841dff55284f141562a70b15196e46cb717efd8e88109b34d0b1b13e34d57070fa408f6cb0bf40ade0a4749f1965989eb5d361a67e9ac8db3d7f590cf4185f9af593da8435ccf27ebf3d8bf8ea04658d74dac5e6b50a726d825b8a716afd2dc29536c18e8cb07b2dd7e67c6c5f9965b8b78dcbe0a1622fe5ea329a2cd22b71422c287588872dc49d46bf97b2c868778eb05fe48d1d4bc7b963150bf9789b58c146787ecbd0e35c5fbdccf3da8622fb))))))))
(br 130
(br 119
(br 91
(br 101
(k 8 12 0x5aa4c2e65a92d0c968fb90a328392d2d61f3b030e9289126a98e8c358e3230c4b91e37d8d438a8458934ebee432f02956a63a19414944786758952b5499872b276a1a721eaa6a932d2868a8a99cdbcd6136b511254c944ebee8f2315a4e856c8cf252459205293c44f8ee408652c9f69d4487946495a335f09f3c88b25279276d22329d46c8c63bed621f691a1a9d11948d162ca3486d04276432f043458f21653a9f10d3c93a1233c96c6b1bd16b15c8aac8cafbdc434b923c723dc2ea76525908f1ccf22e5574590d7b9bc94a1a4e84347ac4479261e49d4bb1d5333)
(br 122
(k 7 12 0x1673f52457d26618c390cac0de8930444bc495a74c761859d1e4b0713992892a049caa53f94c2c5396a618892e65a286c390937112f192c3c9692d5344591e225e222d7339ae889252a961889204a925244bc64b23)
(br 73
(k 7 12 0x13b029e567da1f49589e462a5a8aa324fcfb4ce42b90ff539335c95aa90afc66c67d92146676233378589da9cb530e1e2827d29cb518e4ed62c53ec5898ec39582e48db1a5d57232f799ce44ee324084fe762169babc34217574da04f248429c345aa051231d532509730e562d536464b12247dae49c9125ca04a94689122461a66b11872126692a0459aa6532f)
(br 66
(k 8 12 0x10d07da6d83392672909bb5eba3fd29909434ce1a8910da09f626c4e92f4d9d48d25e56a0666b914e465161ae66182274a544afc40a1aad07b2c53a4bae4c6102ad182a71334e94eb939887a3a8cd044e913253ec8ca0ea759cec8785f9730d9988ea5287a56a711d4961a2e502ad23242ee240a1b333984ebc54757246474999ed414a52229cfb2d44f8c659897cccfb4e9745a8de4ce0e3ec919f73397a95120ad30ccc23d5ab51eefb408ad4649999e7dc8c4cd5a6328c4ed4e7dacd6349)
(k 8 12 0x2cc9f165222cc9b2b503391822cc99a6d232911e5993e2c63ee666316355e670b29aa4c8d3643481569e491862a06827d82069a97a6e66b921a9c93790a1e43cc6116bf3ee6643d333988398a91146811434ccada86c3488c360ca414ac52b68621a9b99986792865198699a2406fa1c36820ba9d2b486a6e66b996858e6e242fb97a8c3290f28b1d3c8489031d5a853c3cdf430899793e868fb8cccc5489ca432b4cc99cbd224ad334dd2f44b0e9277)))))
(br 97
(br 101
(k 8 14 0x256999dc2723f8b199d9e468714a52c595082ca3d622944f9454e4b2a121a50d5b7faa47f91eb145889968b114a590f1ac9b427c777faa4f214a8f246f107f14a8f38886c8d0e65033a246b4f91e1e48d3fbfd824ac2ca24449529f21c224a92e95d7f9fc50ac256854a2c891fd7e99843ac50745035a3c87ad8165125d3fca93f88714a9f99d2d3b2703fd1643afd39ada5e21e562c44eafc6f99c1c2a4a5398a1126a98687f21ca524d3af7)
(br 96
(k 8 13 0x4347facc2a4ad39891a25e216653c85191bd234e86f06d53c8d1ef511255d060f641ce54e20c632526d4792148d0e2728ca1c93a669bd6421c9f29c8f9c8a7a6c8ca5219233fc4e64620f397f9a4ac8733c50d3fe723fca6cde325d294b243c87a575711f272322669bc65211e327ac9742a50e19d3e478f553c8c338a33b93953bfc4653e20d4e47a96964a44a61a7725e4a68623432a1a5d9c90faba24918f187a6ef525e938aba0e6e137aed5e67192aa486861fe32aa453c868a1947f8ca6b286a79cc1cdea1)
(br 86
(k 7 14 0x90cdd3314a41dff2b2432f01ddfe9198f49348f221aa4a95132d12144847a26b213e36952792921b51258a3e46f52829ca9221d3a4e5ee086ce549439074cc9cc9d37ac9744f9495350e47c8ca5218771129f10d276d691a1c0ce631de924e61a2946936a3e9621c8f58819cd28322c4352334a3c5265e4e8a4cbe468763a8497a9a9c9494e411f3993a6e3ec8f97a26c2243494e56293)
(k 8 13 0x1132d112f525e224f534841d5e32a10a949849d1669aa4ee0ca94aa5ea1ea29291224ef2f5f849da73950d4e137b1a5a69464ab8ff4644651f634b66e22d2d93ce456d639b890d964e2a549abcbd42a3146599495281be861c666a73b853a24b124a94aa5ea28b19524524ba2a549389214669a57d63153579c8999192ed548cd348c9534514e1065d99d26d66f0e678a6e479454ad33167372e87b23c398bb7893a4ad2729d1e5d2c88aa4e9ca3d8e4a5211ef370a73dea6adc9d3337d644188b3d8a68e34947a94aa9191c68a4669a12d34d347124296841dc52199976922c447946339ac41aeca79cbfd4307))))
(br 103
(k 8 12 0xfb20d42bb0a9a863244ad40973f49aa4588f511950ac54e142a952448d1228632205eb395a85fa44891275d9195a8869e28b1b4815fa8427ebf31542a992a8c3ca7e69a865151d1032d10249d3e85ce4524ea4991540cbd6a083a186320c939ca8490a1a40cb5f6464629f6692321a672a10693693f4b61a40a2421d461373f49aa64aad2563d437a848334d43939378588713e588b95099e462861a52342d46216f143506a12564e646f55388507b7fa84518855388f2730d5695248c36a8c86a0d426906f48cf10c61bd46ff50a34436ae96a964a18c8311e5094748d3652cb5f6c1)
(br 88
(k 8 13 0x90bfd231ff191197fa847fa1693149508fa5a9f6598fb6bcbc978819397628459cbd8e6992f49c97b1cd3458d32723fd23a49eac79994e5347f8ff34e763dcd349ce5f6ad14e2ec7dacc1961a2cd1e7fa9e7629deac108b859fe5d9a606f63c2c47a7c16749428b350bfd4e31cd35ac1c34e4e918a3cac21da7277f849c9d2b4bc93a56ff21e6f25e958499a73b51c69bfe4e8ba08919ee8f116c71ee63a4c49a4634d2345a1c24d233c89cc9da615591c9d0745a7c6391d293197b821a7e0e6f998c73fc3392f7b92f2573963a4c4491548e9248e7225ec78ca1d6a28e93126ff2c28f0939fd26f70a3c9d26d731c91a4e4865e24e7224349147393295a23c52642ff448f7274adbfcc78ca1df6cb)
(k 7 9 0xfb4957ea30b32fd12143218c88b29e92ad10a508349493dccd8e494a72144ccc641a85765253b2d496c9567070d67d89f99839ced4e1427f1429f276a75db04112ad24eb3458a1da4a3c8444cb64a19cc723210e33d851254c9df6059b4a2449aa56acb)))))
(br 99
(br 84
(k 8 12 0x2ac569e6cf166b725e5395ac30c529d2567847cac3ba262d656c524a5aacde62cd6e930ff618fb256539374ae4a93478813ec43b0d5a0ff3ba0e10b439757eab08323e568397e9f0bac379a84a985a8c523c7137c1d621029f162b514d4fc95e60e3072b586186b35bbd4256832dd5a21aa51423dc9db3aad7e1062ae66bf16e67cac5b95654d3f07928b319eb919ea106b5b99ead5a84b9267b2468f07149a26cf538678a72cc837f8ad2ce5f2b0a9a9d2e4bd0707619234aca3a462de66f705fd26661867b2de56ff1562468f67cfdf7110819284e9072fea2611ea839be661ee839bc4793f2511eb506f2d526ff5282d46f97a3c7f96a3fc38cbcde930fa1e54e9f588919237d9fc378fa9f059a675f48e4e246b54cd2b97a3c9296a93282156668393397a5d6ecb)
(br 92
(k 8 15 0xf541cd732c9f83591f2b35e82551ea35d270b20e29e221e72b41cf520e9594f1147831c6d0715557516f34288f0fe9314145a7d960b69f1967d98d5a24d114bc50a224cd97232ae8894165bfe3229cf308537c1c53ab6162468f126f306f4592f3fd26cb62ac479862bce6e3ccad11e8c88f62cac3151e4b9191e6c54993f135a8418316568147a844647f41a7c42d0a40a6e4a0f649c944dd1926cc549c6c16b41c4e4f11539117db3c4890a15a7521516111afa047fa5e4fc94afccc999668988524a40a4e6e26e473f2369b89cd7e561fe9f93f734dd23928afcac7726ccb99c34f213e59a4c40a66cb0fa1ac869e56231495a269bd74479973340a2d2e16683cb489966f513ecb3787b2c47f8cfa3c443fd3a4bb2df6b7)
(br 88
(br 140
(k 8 12 0x3fd0b1b18610b457fc1c4295a35cb726707b88b7aed5c6192635c499fea72cd0a4bcc32672314eff568b35b89ba5ec31534bd433383d2424e362cd6ef513fa68fb0ffa9871535459fa9cda4cc47b0ca10855092347a9cb314ed7266fba487f8f61951ea727e7facc0b54794f239fb5ebb11123478286be8b41d3e15d93d141e64e166629e6574116649aa63ee47397f86f037d56421be933308fa9843a8471a4ad65ecb)
(k 8 14 0x214d729cf510b0714f112227aa5a3ee7ead0b22b502cb14e6591112653b2dea4fe0f290e2236ae9f6d729cca57d533cc30d662bf11539c656038d4e22a726623d86a18387d9876555c8d8a79fc4451df661cb55a1f67f13e49c6c538ff958ff869e4388509b495a0e7d2b4fe8b65ce43d5662cc5ab5de61eaa71539ca860e22d072cca756c2c5243591e8b11ec33ecf2071619477da5c839ea6f1867d926888ad30c95bee92795989f2744788f27cb3394a49983ed1b4cd2bafce61a44d1b2d5333ee927965adc7a889a56f32b5079699641c23e56b516e4ade68399761948cf09723e567a87d2d526b712b4592b3d56af31234adfe1bc8b126b597b2c4bd1653ab6920f28f11e69045cade61e68b23e0e3ed5aa10fe5b91b2bf2b47a4c284933f92b478b597b2e72c5))
(br 80
(k 8 13 0xad42c658d75a95b2705699739938cb6285dcbc7d88722d96631972324a4597653acc36a42938c862c1ccb10b30afc979274f8bf85c9485ad5e6a524e4f87fa7485a32a78d889ccc8cbec1a4ff7dce427cff9c8bf27cff8cc94315fe4fc6d5a4cc92a670b0214debf1fc9f9985d0fe399a48553d4e0e1e4a0a66691072bb133fc9c59a0e4f830cdd475fa7f0b226839079f9fe1fc34a1d7ec579aac97a362261032f6289329632b5069628938ca9d1e0c595ad5e612f40a0c48c838cc948c8d2fb56b3c0a79cc1ce24ad074789f33c4797667ce55a41e164bcff2663fd074be4225f2b2cd07a4ab429cad2966e83a3e32c3)
(k 8 14 0x65adcab17e9f1664958a34a944fab46b9661dcf341d8a32c65a4a32cf545a0465c342dc5ba7e2691d255a7917e1118cafc38acc3ecb38cab45255ac51ae5997e2fc5fd252562bcd4a2fcad0fe85a5223719a4a1435de6931478d9e654e0e2fe4ef51fe3ec9b35c3ed332ca32bf3d90714f2714e5f9ff19348a727e35e8e9b4fc4556222a70838c8815a94e7dab59e10738c44525fe0ee7f7991147acc52949466220fe47c343fd072cc8f8cd24d2ad618932ab132665a9f66188f3ec3bc34f28c83dccc5d99eb50eec3a4ab41ccf39b9f6283137a89b49b14859f6618ff2233f5583ed0286a927721a933cacd6e91)))))
(br 134
(br 91
(br 59
(k 8 13 0x2731317f0b25689b3c5be3630de644cf3ab87f1e75767cdc1a65663acf08b2d6e6d78d8a4c7479d062625acf85cfc859865bc2a2a94a6771d30d1e1bc2cd299dc7453c2e7e30c599ae6f0b335e1629e76d34f89294e27d5513e4ed5e66b9196aba22a9216a38acc967634ca34ceae895fc9c95890cee921734130d8a55d2b287271165a94f3f8e8a4aaf374acbbbecb7aaebf99bfc95a8644d4e57494d25595a8b5286a74f83795b5b4ac8d9e31334c928ad8da5696d0e830f)
(br 101
(k 7 10 0x127029d5a9f939e4458fb2cc9f1fe8b9c9274acb322e523ed2b14e7dacc23e4e7fa2ca0a669f3cac44d92e24c8f25d6608f3dd635f2fca0bfd161e42fe4e7fa2c569f53eb913e3dc91bfd0f0ea40a7d5a27d5f3dc9ca8aff2730f9587f116751e637a057ea9)
(br 136
(k 7 13 0xb314e6b93f1394fe56ff599e46b97e7b30c5997e46d2748dae9f10a14e9f2ccf2c105b1a62d9642ca7d4e4fc9f6b9291f67959ac44acfa51c7fccc499375f7d95f2fc95bfc1d57e7b0814b8f23fcb6b145895893a7f2b58d7d660b7272b49b256970ea40afd3eb9019562a724eb39585b19475568652044f9d57ea9)
(k 8 13 0x9b0fb9ccac959f6ad2fc2c59e569ae5fa2c3c9ae5fa7c408fb488b127cf2b312e4ad360fb4dac5662169b15f4d95ab145899a2d3eb90fb5697e0c695bed72224b106b7dbfc7f844d259ea71fe2b49baf858a3ca79d89b4ceaeb909d44844c751e42d9ed70d73050b449575cafd161e48912b49cf248d1334d12a7112bf125918a748e7e29cbf2264ed74f8f1079224b9a0d7c4e56278a3a43cec224de4594e7dd25668512b5a8b52255a44d2b5c9256b8afce42c672214b15ccadf60b579ab419656a7548d71ae53b3c4cd2b53bfd16224a92264dae457c87d5e56a713f8992593b5d3e17254aac87a8e12d4ae728dd0495b0ebe972564793e3ec9bc95fe29d25879e56693))))
(br 103
(br 136
(k 7 10 0x4e5514a496cfc14f3f15a4d94f479cc6c1372d5893e2fcd713e58a9e7f2312e045a6d732da38831f65faa44fb4c2c5362bea12fd5269a1c305361a552172692c5a6a79fcac4b92530d5a6b854ab45c95f9c9532b53894a844593eb92a57f27)
(br 80
(k 8 12 0x149409864fc4daa5f630c95bee72ad0d229c9b1dd729489bca45fa56a7ab90b4aca730cfb9cb042e458cdd362e6564dca35f913292bf2b29ccad6a09360a24216859bafc49cad4e1593bcdcaccad8625aa4d1c1dd362b58a54cdc968459ee7218c9395bddf71b246194b99b8b110ab9958ad2fc94a732b5a8459533761bcc7ba6e3dcfe0c545cdd43349592fc9b159a1a16775c8305362cb2b62cfe521535dcfeab8accaee74308f56a5653c9c5693654e56c50779bc2e724dc569473f2172906d27d0b9ca044fd37a892b9c9a55325)
(k 8 11 0xf322630e36ad1625693646da62e45f8d35689b5cc940c71b93a1669ad422e4e2e427e46c14d8b12e49fab4c18592b69a9eae85256224b906f34aa66e06962aa4478f642ae67e2a49f83b9167b9bae63613eb92a5e644cf327e3166f1ba4829d52629362a47756cdc928ad3156a30456982d353caeae930c31aeb544851a2cd75884fa248508b62a95822d4fb08961a7c30cd342d1277569394dc26d0325069a5c409169b8da14c113642cee4fab5732d)))
(br 97
(k 8 12 0x2a59688d142b5424495228434aa64a18a549dde7370fe4cc60cad4e0a995c452e15a3cd667f0eec515a6087779aa66e24a9ca842b4b39ccb45396650e52256a72fd53110a19c8bf54b2e4eff11e15295a854e5f89326e93ab44dd26c1598609529f25c1fd3e4ad52a765c3c0224a93bbfe6eb3798a714244acd8222c3fcfeb3143293377f9dc9f56899a228dab41de6ef35f89d2c45fa841bcfe4b84e917335faa596f7)
(br 88
(k 7 11 0x8d9966f2d44ad6624c9f65a9c6992b0ad9b8f395d040a73b93a22fb18227f2b88a9d664ac9f25291929316561f669ce64e8715a1e4a995a9d96ff13629cfb6984fc6c53a37112564ad16f35984392b79a3c9488b938c5272a995bfc459bd96f70de32d6a4444ee4e69ce5f62227f1bc44a9d6611b53a2488a6d3ed7)
(k 8 13 0x1665fd4465aa465b4c5c96ad70bf4fd5f4d86954895afda6f7152348773d9598585aacc47b2c27cc25464a5aafdee10b314d2bf2d5ae089518fb5689f14e692a6223dc6927de6b30f33058a494c10b31154afc4e4459254fb064e6292b27c95a4e7bafd52cb7fa94598ad0a6c11ec2ce228f3ce7e2cd3e1a71b1a72523660a6c5aa4a27d4ead878fb29c1a64e4441166f50cd2c115262bcceeb31399398a699253ecd334972ad7f87911e8893e69a164da4424da662ae5ae13f79a84c11e626d27889825924e0779bbcc93c96161e692a84c1629a40c6a9a151b4464e29cf324f2585ae43de921a5821332ea85e6274690f72ea864a3dd2788aa57eab)))))
(br 89
(br 164
(br 97
(k 7 12 0x46c8da223f83f9269d2b649c6d6f2f14e3cc88996a71113f97e4bade561fc79a5c2257e4bade5e484ad126b79bbfc29c972fc9faf8f39b849b2cb716250bfc498973ed6e2dc9f7fa265ef718a8893723697bdd5a28646ebea7112f765858cac16c79588f537d0d6f0f16e27d2b4dcd643c9bafc9f12e97addee0deb706f1de6e959c54f07)
(br 91
(k 7 14 0x910b254912ff088a5c5b7fac41e53e1e48a34d125491b16d370c62dc3c7fa36d3589134bd1512f8c92f898ff88cfc7f8a92257f1b4591b2372f0f2589524b51b11b596eab4cbd130f37d04071298beab0ea5b1743ba22791652234c5054a6f4486f5481ee7fcad1b43d9616c5349a22791e2d30853d61e2160e6f58a9c4ad377f8c51969d2c432d2e33a24f71fea3848a04ff274fe7b9665efb)
(k 8 14 0x3fcb50871966f0ee4bd0efb0fe8c98aa77fa942d61e7b9fe43e220b5a394f0f14ed728ef728e7b94eff8d8f7282ff7989f1a64741fd426938a9e0eab12b464cb28c95c45fe4448d9966f0890fe62ab51914d0e46c6f4bbfc8783ca1c9f8d887b2cded7236888f346d1145bde8246c88bdc658938d8f588c3c4f8889c442b4d570712b214a38d8a12160e0df3b0f32b659194ae22ff5391b10f2f2228d8d3464a765bfdf6b1)))
(br 144
(k 8 13 0x57cd71378d90b5bafc4dde625d623c4b14756eff0a92257e234bf1526f7f8930d2bf1261fcd2ff558ff12741dfe6f4f8b90a92e68ef528e97b2c164932fc5b48832cb28d5cb14165724493ef15bc9411a87236ab2728d9964bac5fe0fe8e9633b4dc499628ebfc3f87f659272f5bbec8399627d0b46d0f41c8da0e6092b2a73951d3b65bfd62062cedfec10b22e9eb075589bbfd0f1573f10b2c58a8ecec4688d548f13fd62cb21e4f91b58bd56ea71e61e2afb2cbf9384992b7a837ac49d65ade5e25c3993aa74bc52a7c2246b50afe0e14a49ab43d54ec112e2754ecb2569b8f5a1ade1e252b70d64f92e53a852d12b4bc3051a2e8d327a28a72dd279cb2dfec3)
(br 149
(br 97
(k 7 9 0x4ea7c8f4bc9b91193afc53c1c2ddea88844952972dd963d4a1252cb5387911e5bd7432de227d1e6d2a5270f12d576864669a4a46da0889183294668a54c9688d1f62265d744468632d11939b67212e3054ea10771fc7353b2c18e8229c979cc4552ff)
(br 91
(k 8 13 0x65ae43fa528c919588972351225d735d1a6112f34ba04699962d9e6a90ff5c8479e493a247f91eb94085b05516dfe1febef354869cfc88afc8c93f888938ebfeba8b094a36ba18a8d60846965121149f34c3f95d1658a8d5c843e52914e4bf0fe0fe49cdc4d9270f299e50234c4e8d63fa342d97ef354c945895f43d115c89f162cb4ecb22c5520f2b913f4e6224e6765909d489124ecafa1f115cd7416dfe87939afaa51a2baa09967ad7c87ceda6a70498ff39af8f75fa5e2765b2227f11da2848c64b91e69aafa4dfefb)
(k 7 10 0x1392e4509023c8a0a4a50bdd72b511e4f97e152bf27d6a143194e45a865a7d4e7d9644388745843a256a4e5f68105988996a97fa941fc792a5fe1268f32cf37b879bdc24d2e444cb3c44bd750eff4592f11b4450eff7d888a3c47a4c8c9a69f13b6093950447d7622514369523cd055d65bfd4eb1)))
(br 91
(k 8 13 0x88a5b131271b464465fe698deb117f0b1271d1722c4892e45cb4c8c972abae9372acd340952224445223c8675c9144495a2e50a7aa22810ab49a22a94595b0892e6272d1125cbd4df4108924d1a222911e44453a3587949ae48a21469bd46991b112c91124c7bce423623291ee891568398ab940846c1c83c4446bd479a4d53250775c8773c9125482caacff35c54c1e762bf1941e22244b10de46ae48910737aa5eaa7)
(k 8 13 0x81237113fc6f102889ff251fe489023fcf249d1120f255cad435cbf4885faa46b93e5fa464a1f653a4494a32a108f7d96a4454e4ed1220ea7509642228f948b53ed259ca04479258385988aa5fea5119438f37b84f8de9b9112231943bfc479e6f7236889110ce8179b5e822228ca1c88bddf63fc7f88f499eac1119509ea49c6c4ec45379ff0712634d3e41d197fc454eb115b7fa363fd823fcd7798ff56853b0453c6d070ff929e62a32583bdc7f8bf79a0ea950853b0423dff251af1b07f928a11a44c519b5a4a5953c1e76272ad1fec11ae7b9fef314792c1e5a2fc2fc9f23cf393bdc3ea4a2c5e6d70699fe4b0704693e58d6d1e23dee2b41656319438495e6690fe8d1725aa7cee83bfc94a3241c4f88d27cb17fc64da13e469dc234b17fc6498a4b072ca9e22ab)))))
(br 84
(br 149
(br 91
(k 7 12 0x678d6b928e678c322cd6bf06b69986a711e3cd5a3fcd33cd7e1a68d1feb15396c2b56a53986525f64cc88b4cc30ff8891d234c394a9c46ae4b230cd32e4bf799dc3893921f4d444ca1ac8f5c88f56a4c3cd6a61841d1b255c8b153bd429cb54792f43ca192f47c6c2d4c63987f61bfc529252e8f72bea71fd1b292c87f11f273dc7b8feff7983fd16710e67fa9c1cd4e4593e3f9f45aa3d62cb)
(k 8 12 0xa71825691e9f05abfd1e3fc7ba3c43d2648c62a4dfea7588a71e652c1c3e91653bfd3ecb2667b96a444cb49465ad488bed4abf0444933c8c194a9e1e22265a957e2b49317e0d2ad1ecc153c445f8f3444934b87b3054ea112724d3e1dc473f8afca43d8e67953b2dfec31e629cc3568fb3fc3de47250ff929f63ed36ad1239289b7d8459a54ec10bf92bcc25dfec350852d72629a72514e628a73ed1e0c534a9c46c94fb5cb045398652c40a6c8f928a5a7f657dab43164a252a4a3d6af3498a70c123d4e29d8651df71b1e62b5262fca5a9d86ff0ee4b94d27c6953ae622cf))
(br 159
(k 8 13 0x8f27c83a9c358f791a22494929dd4a1ee3160e6f11e7dc448da4a3ee22799dc316360f791a3ca3928a3c960e1849d88829c941766641e4a88985e6a155afc629e6568ad04d9be4a5ab1513062d4e4a8d837c6e26a711b6095afb49826d8b37236bf1192469bab51e3cc815fad424e6e0ad1ed8a814d89b973379372324646ee6f35fc942468b24d8224c8d17e6951a9c9289b24d5a0d27729c34a4d82fb5091326c43bec10e7b1dd6a928d37dafc17477a1a2644d2346d3e2e44a692bf3487d26c5319562a788b3c29e0e2d483b4c44d37999455351183ae4699e699933888aac6c9bc4cf3a4afc1be9228cd33a91334d1aa73b913226ad22658a9d26149308d6b508d41e4ab908f11a6b928409ad6abf06f57d07469131cc6558a9deab7)
(k 8 11 0x92cdd9e9b0ad6196e0936095b3712650cbd9efb0ff61860cdc56a37496792924cf55ba9c6182754e6f14eff508c31a65c94eb77ac1c559e6266b71275b9bcf32365356e30de656d24ee20e798ff51e4a20e7f60aac3064629d4679b3c48c9295aff34b0d421336084ed1e4aab14e92adc9788da9e6ec37aafc5289761a4e14ec38789f04eafc9f52853c6cdec3838fb22c97a4ec31276189dc9d4728f0792a7ca77f84f97e9d34c2fc9f99c1c29e364e9a70f13a948394a4b222c45a24de1bcfb58cbc9d93948c5fa472f1a73bb39497dbfd6ecb)))
(br 79
(br 144
(k 8 13 0x2fc65c9c2157e163272dc5cd9d96ff2162dc79ae64ed716e2aa892e45cc9d961fef30b24492d5c996b75f8b92dc5250a7a84298542bf0b997aa679b2e0f3315a5088130596305ae15a5f8a56b996c11567fa86321fecb35c18d333cd42bf348ad1fe34d6ecb2a67f947659319d9333cd42bf4490f3fc67d1c5f99727142658ff5dc1c1ecd240b5c5c51a4cc9340add73251335b87f945824fd620e6a4adcb114ac120e46582a108b34d62cb2c9072b434d62cb0aa3f9a6c1348931234ccd75bbc432e4669a746596eff448ad0ea154d2c11ea49add72a71068388341d1214344adcc1538895f85394a48d2f5ba74aa9494e6ceff1fec1658bf2b47f92753b047fb2c46c2a8de691e2559748dac94a2732725f197fc1d42c3)
(br 92
(k 7 9 0xcb0a0c9dfe5fbcc408f3469113054e08347c44c13ceba23c319e641d0c88a464990719126799072792b3c7982da3c5f91f5d4586597f232b6f324e4a44c5f9cca39fe878c143ebe935387b9fe5b1969722265afe66b7)
(br 140
(k 7 12 0xd63e8b25747d0c334d4e5f9653a276d34789fa3c49c6e5eb70a7609495695724a20c9334d4f3f1267aa232747b3c0b549a927aa3d9e5bbdc5258630456982c32baa4add4e30ca4a249db04a2986a15f861a3c61b0453ac44598653a8596ff)
(k 8 12 0x12761a845b94214ac113345ac5962c47f8fea113620e4e5b9a6c153853a444da8422d962dc65b4d4eb1a49646594e5f861ab4a732c3fd9653a3686182a72ec22d62cb2fc23647ce542c39387d15a8f699a45d8c350845adc2c4fa47b4c939a65bb0d5a3c4ff266c12ec7fa6645ac499adc3fcfe5296ec3658a1186698cb41ccf788d3478c37f9b442a2230c7f9a6b165867a6c219062851161c9c65a22d36091b514ff5b96443ccf4d865ac5a6236a29feb15bd254e791765f96e46eb20d379afcb799869ac4bb081659eab73e883b2cbf06120e979ff69659eab745826d82cf3fc8d91ed30d34eadd4e46d230a50b2a4add969d08d34e1e5bbd58689))))
(k 8 13 0xab14265b0c3d43c5625cb2c7a997073f823572429eb071eaa79f83bc1c5cbec7aa6c5886f4486f5cb2e5eb71561131d42c32ebe3ee5e6f5bb5c1f6b7568839f6b75c8852ce2c5f6935387dac446483a328d58a9c3ecd3448699654925f55292fb5894d5cadd96ff0d723262cde360c58dc8d0b49c8cbfd820b9464a750d4c429433383825ef58ca52911ea94b044ce5e4cd0241c3b9973346ae44292f65a256e28cad14656a2495a4e9b9274be4649c928e307379330692360e6b7fa8586bf0a7448fb10aa75c85ba445ba24b1a48c12fc60b146ba2425d366084db156eb9968b92fc6b92f4957ea30d7949720ca7f17e8d26cc5b2b045cbcd422dc5f8ab6b8b94954f271ae5cbcdeacf)))))))
(br 136
(br 84
(br 103
(br 125
(k 8 13 0x1234ad1f24663a0630cd395d1c23e072f1223f90e2acb12951e40cd33dcfc9ca56bb9310c79fa7a31e2b2b3d9624f49fd165f5f14334c286869fa5f5192897cfc5391f2b9e92fa2897c9481cf5458c83c94229d6b3f186c70b94b8c35398f2b9c9b46087721c976198e31c5acfc46d6a63974639a4958792eb0c5aa2ab1539231ecc313f8d9fa2dc7ba2cbd7e136b14bdaf4923628f1b9588695747819311863dcad8f1d)
(k 8 14 0x93d15a60d29591afc58a1e8c886a5451a26755f89f845cfe8a65698c7255420f30f12a28ceabf34ed6a71a612b1943cd35392743452cad7ec3032cfd0f465ae21a2b527479732b6984ae961967e297034ac3b8d33f8eda44acd2528b99f9034ad1e6bc657e2574b465231ae1ed4e4786bc8d021dc8ca3cba6d0f631d1e2fcd31d50c9444cf61a7454952b13d24b2ba5a051e52d0f34c31d0e24cea28c9f4089334cef1f0639d52e27c9331cbe52cd33bc4c44ca5cacf62574b48d0e28c5b48c8fa56d340a3d5a24c34d3e52d0f44cf649cfc52d0fa1c0c296879ec69a3e4b2b12ba58936389328e3e752329582da3cca22c3f38ac54e47c1e53e52a3c1d481699dc494f643902a111623c799ae7f0311dae88f2948192cac91abe5289722c873ac357e24623d633d1232bc9455c749f9615196145c0c938879fc35aeb5))
(br 97
(k 8 11 0x31c4398efb0b57fa1e27c43b1e3e20cd343e0e18e877dab47ba0e63a5221af715656b1e3e15a4b96f193edfe454f521c970953ca0eb787acc47d0f23e87ca4f34b85a9f6ff25618c3eca6930f5b82761f4d3cd3ecb12b12ec78f9fe20e9f25686c7c22a7a9e53a4ae370f4388cc7ca4a56ff43e52a716a514f5349272dd4a15643c9d2f2e84ec3c3ed3a94cbc8e941928439e48b1163f90e9da2c9e0621e9d13aff1074ea362544ea95ff4d092a2ab74e8fd8da1c7fbcc5b9fa92ca65619450a545aa042864a1eea3bccca5d0419953a7ba961abf)
(br 91
(br 125
(k 7 11 0x7fccc87caca4a8b2f0ca5f8929a4a57b9332672b7f899a951d4942048d81d165f610ab3282da9c6b8c85fbdca2c3c2ce56ff23a7ea8b2f3a847b2cb3086cce924be8abf528ff43c97a1f03469647f9036588f435ae4ac4391e3fa9495c5566b111e4cdfec7)
(br 90
(k 7 11 0x48d1e6b1e689a4c898d3839d43a84992b4a51e6558a9c2bf43434d37f91934c7aa5f23206639ea7f92b0b138c64f593d7d1e11eb187b2c3586b478439e67586afc3990f1cd1e4583aa7c116653aafe1a2275f2fd2334c35a9c518e67517e1eb2334cbf35bcc3986b1cd4e1ad0f47ac67ed7)
(k 8 13 0x6bcfc478755fc9d2b28a8d11e658752357f230ff958d72ac599ae8d0eabf9fc644fd2b2c4879d4ca4ed294642ca32755f90f2fc9197e87a5487d151aa714e6597e7fa0e9f88f8a93d4346b32c4f4ca5fb5e4611a8f2fc9fd145f8ab6ba96333309dc9e562fcd71f4ad3cc539ae659f92708635cb279cfd1a35cab03ccd6299eb3f6ba347b86b6bafe462ac55a9483a361e0ad29c8eacc35b5e7ed315a35afcab0d6a51239f85f9673f2183b9669d07ea71acab2ca3633251fe2d945af8a732c9fb5e462b479b2cb34b8d729e1e13f2191a32c9fb5de7254544359653895ac5666b9d5a644c468ea1354ab30759fb5d56234a524a46861528ea4313f92bcd7f41)))
(k 8 14 0xd70d34f90d8f8398cb453d61ea707123d6a7d8fb2d4499f6c76581ee1b3325686ad431c973190efb5f853883a1da625ca729632455f6b310f539f629cc75ab2d621820fb5054a5a9dc49c65072c51eb318e458c724f0d21b3330afd56ff07b98f251d56645449e7f256b86591ec71ea4568292b5e463fc8f196435ae9f69863c5448e7ef52aca2a949f89d3dc3491b3f3091f18f073dc5694240879284ba46cfd3e4fd4723a839ef4b52c957e13fa0b5c970b363bfc598f74987bb2c27e6b6bc8d4a1eecb0f59f89f9949ba0b5d628f083a826b5692b41d1e6989fa6cf50f59fb4c4dd05ae9f14528b0d35cea41cf70fd43a167acfcd6292a29d4839ee35e466b52afd6af3))))
(br 99
(br 92
(k 7 11 0x3ca167e90b3f50221b0b3aad448d428c94e7dac48ca5a7fa6643481a092323c1fe56a186399bfdf6b711912591a332b45844dea92c654e24c3c88336a7c8f8ad4acf54791347dfa85a0423d5a29e16755a895adc5b9a4a189ba38a70453ca6c839f9ec4b50a8aac5f6cf)
(br 88
(k 8 11 0x15a7ad0566ab1063591e6587fd74ab59c647a90796a460f299a9467bd632a11ea558cf15b1f233070f58ca3d423d52d46566c310b3288f9e55a7a92915aab2bacf918a699ea52521e47fa155667d1467bd632a72528c9271eafd0795599e94c2c0e31f558f567c654e13e47c9c5763e1cc6b1ed3f0b465ae3cc9492d434f53cc9cfd2dd1965ad44547f7f895a849c89cc34f2ad6791f07956b3dfa3fcb31fe33cff2b30d3cab56e3fc29c8f52b3e32fb)
(br 80
(k 8 11 0x126cb16665a0f2d07931afcfb10e1f66b2ecc61b54949c644cc83d0c4cca659c2c598a7a18fb8dc650a50d392834924b1956aac4fcbf8587aa2cd217e2fe17252d54a49d4b4fc5fccc1fd5a8b06b1af0b2829ca92fd3cad53ef324a49d0b0834f92652c656a24d234654e26c1e5368ca9410743569a5f6cf06956a0e7a87123c529024b4d2ad9387facd1f41e164bc949f691c7dfa4bc979fe679c44190e29692ad25e1ea5d2963e83a3e32c3)
(k 7 12 0x14ec323e2cdfe30883a82b335d1641cb3618ad0a190b8f9a55b4153aac42cf3529330c2f355afc5b9ea868d7969494346796e95948cf15a2b6924ac745b92b2510b2dd5a4acb47996f0d3cad453943558ff15a7f61834ab49b6784799ef70b395a66ff5bbec5392a5aa4a3ed6e1f65756aad11ea7678b31fe8f91e67966b52558616e61d346317eab33c2a6fb30d2b2d0da4ac954b19))))
(br 134
(br 92
(k 8 12 0x1ee1d5aeb51fe539ae34ceab11ae1a6f71a6d7799251672717e53c2cd37faac968ffa08a74b54108b968ffa09d55624a690f275226f714142859a2ca73a8b392cfc65bfda6204214d62548534896a8285cccea8b10a504eaa75f822c1d666635fbdc54d395465649666ff7dadc48d42136752165a12a408833e89b45cb64a538d31fa9f42c6983da7e16755a85594f3f2ee4b50a690bf4ae8e9f9eca3a7e9b12d42ac5f6cf)
(br 88
(k 7 10 0xd71666bcb42ccc37b9fe67a8411fa0bfd666b83cd054eab1865383fd663fd968b13e67a9cea16e7faccd70b39fa3e4f8afa7d9ea742b4c4fdee272969174713622d4e29cd350cfd9e0b795ce5fefb19e3fc7fadd961ee7f8fb0e269cad9e8b16e2dda69f5385b9a6810b70cb0b0cad30ca2d88fd7c9a9b3ca7daeb5)
(br 80
(k 7 10 0xab2945f81376999afd4a16ab313f4cd36bf0b58fb4d3ef725248c4ed2e9229294afe3e47c949a61ee4ebf7bb0c2d5a62ccfb29cbf55879ce442e9669ca58629c7f16a618b530e5b270875994e4a57f0b52bfc41887494b530c85a4ea7918a4a142157ea7494c304fd7c35d257eb5698c31fc1a67ed307ba391b7ba6df6cf)
(k 8 12 0x3ec94afc24e8f2b566252a4c9cf75faac5a9a634c4fad5ee0ea5288fa6d3eb56b842d4b2503db5d3eb55fbcca48a5948d3252bf8f8a749c4b9a6f325a69ca5fe3fd1f1e694afdeec30b34b8a75585aa9ccb918cb2cc494d2a76993f0759f84d9d53eb514afb13e16a759fb4dae14eab11e4fad449d3365966d33edee166ab14157d96b524a4ed96d32729da66fb7f8528b53aca43292a5a81cc5b4fad47da54ea2d459bec558e6a7529e40cb25255163fcf77d8f749c94d1d862827722c95539a57eb713a2accf3c83ec27e7ed353b3c26d4e49d295257eab4289f2742b55634cbf94c940a4a7da6a7678a7166fb2fd6e1ee5bacc27d5aa724e5bafd5685348a70f21e64a0b3691e54ebf0bf3dd6e14e4d9e59e7fbed4ac1))))
(br 129
(br 103
(k 7 12 0x45986bf2d435d6ab114e0c322d02bf3ec93c65434522651df61255bcfc244a145987275f9432474713148dfa5ba16496333f2332753aac91a1e2d4c12c423c7b5aa863229ca52c492a8450962b56b8c329c40ad45aa2c428a75292ac118685a857f292566b92b35cbf45850c8c516170f0451b64b195382dcb519102fd0851b54e55daf0b5a858b5c7ea9c4a92f45addf6b9)
(k 8 13 0xa716ad715f27d561729f5a8b12e4282b94fad5ae172b516b075fbcc2524a527a2c654e23d190a7a29458cc3e0e43d0715694c9c53a5e233450a7a2d264e25b272671983a857ec31ae7d97e2fc22ceab50ea2d502794788ac3c87bec4664a5262abf4e84a8b2a72cc4594ebf2330714e599f70f5586bc8cab15754c5994f3f92c3c538a56188ca564abf116a49024aad6522cc4a9666188f53c3c29d2559aac274ab87bec9289d458ab275f60a5a99649553afd824642cd865152953c3c4b65e87bec11749478d740ad5621668d16683aac91907558591a43491a7f2828594545666755fa2c8ca461657e164a2a4b5d87a9c4b545979154954587bed72b7))
(br 89
(br 164
(k 8 11 0xa18958ca9cfb056c9e2a42d0443c9e943195388da9df6a524e29e1e7d84714ea547411d4f458c88b10efb69ac423e214f593aae822ac46d273f4f29f5abcc2c5fe34d4e17e2368569927559d45f92755a948a92e2151569ac6820f2455025292b3491b58c3c95bfc4a9394294a46cf28e9faa2cbdf6b714a7a8fb22a7a915938a55bc3cf217f2723e5fbf54217e87c9c7bbf56a4bd453d4439567a97487ac48fa7227c8f318bf1065aa3cb7948a755a9632c3)
(br 149
(k 8 12 0x29cbf2d4fb12715a7f3ca844fe3a2b453964959288729d4319097ae94e465f6b112525dfe27d6a252b55fbcc8c9a65f9fe1a47ac644ba1e69ac469a1eb910a529ea5ca06823d4ff15d46c3c2e5ea8aa0e5761ed3538aebfc4091b0f252bf0694ea5223572d39291b4e4a995f5cc3c2952540a32495722c43fa1672ff7dadc5fa0e878b5495fe16e8da4ebf2370fac90f1f687c6c79bfe722fd2f14d8dc7c3d54d8d93b0f0a516e4ba569aff8c88f9ff190a55bc3e52c3)
(k 8 16 0x3e9eb4110769a1e1575d8c9eaa71415a8a74961e04f9649546907251252c92aa72d44f88553a863210e53c65f62e4ad25229e3210325255736114e608f711a7f29d1e5911947896a822835b8ca3dee2b446a1653127194388d0fea111ab93b93d50c9ea4a494b22e6ba4ac654e4960e8555843c64476334121e4f4215575d8ca9c34e7a29e32fb58bfc7f8ff24a7f9af415597e3fc41cd72fd23291564f9e4a09ae4fae56af309122ebe8783fca7428914ac65564657e2352d4648c91953a148cbd5a61a4f51eb192c469ae43c97281a090724e83afc83c3c3fc8ad30839e48d87ca4539ee60c641a48d878a094e69558852748d69ae64ab7)))
(k 8 13 0x29c465f6539e6bf14e4b96a43c31bfdf65f8fb1f653afd82465231270f2fc3fcc64d8ff43d26fb5cadc2fe4a2fd4e18c932864763224d6eff7d96a49429a935bbecb55cb3c43d6e465fe4659e4644b9a54e2947e9a57e235824a50714f0f08f4eafc46636cf272a8a4e29e32ff50b0c1a6cb29d6e3cd7e0bf43b0c5fbcc187195f9a6cf4788ca9d62162b541c2d6be32ca71028f6989d5fc9c494b54794f0f20e8784651f0fa6b0ea614e5f8a769d7d2f16a0ee7d23d2653c3cf311f6991f3cc8fc657e29e1ec30c32d5a68cb3e361763cd86a10f2b51962dd4e16f4d61c3c5aa4a5b9022de92bf14e5a8c12864a10f928c123c4badd2b4d61c65fe1234688a9f52e4cc6b0b2a75fadc234fd5fbcc26d19538a114241c664a24b195ab3d729f))))))
(br 121
(br 88
(br 90
(k 7 14 0x252b733c94b1c479035b9032a59e1fe67a0c45c1c2ea463d5074081e6be9fa5f2b0792141563a94a06564a5eb37498f554a3d8ec510d5b9033fc86bdd1e24695a4eff040b148eaa65e2bf2d93a3d8ecb08f98c42cfc8f90a9f8684b546cf21a8aa3a22b4154a3c4767e96a7e0625c62897b2cf5548af9ae4e8f0f5548429431d4b4f593a7d8ed7)
(br 97
(k 6 10 0x33c67b1c3fcf747e1a16e8f81881bc447a858ead1374ac47c7e1a20e9ba3e06c50b778b2c3883fd1cb70eaff448b77a87fb1c7fa5d422068f1ef1f09723c7f3165aff5588f31d072368ebfde2b3)
(k 8 14 0xd71ae5baa4838f54f5ae5ca7c78972c716e3d5036b8a163ca45b9ae35e0649c4e50d55a1c26d56f72dc0cf1f559e2d759859996f7196b735d52167272a4d32dc5cbdc9e9391469ea161a40e2a7ab5d3e10e4fa15153d415b3f8993f3fd6613f733d5aeab062cb62686bc58f4121a7fa0e25a78a3c9b5b8969e4b925a55b1455bd48aa6e57c47b16564b51583a858e31d2320ef134d9625cd325a25ab355862cacf550857c50cfd8b2b78b1c31542142c791850956c596895c35a6f70f59b827294c351d629eaa1958f54db3c86a565692d3c56612386b4cf165bfeba2e4cb2cc2d92e8f1a66588aa84ab59bdc86a5657c2dd0b1d4351559869c3596ff0f23fd665c8c51eab35585250aad2e4a4a5ac511d93b2de221421ac53cab423d8b2b09fb1626f550b1e828b)))
(br 82
(br 97
(k 8 11 0xc732c23e062068f0de47b1c8698ecf50cdc242ff31d4218b493c850cac4f98a59d2450a263a40c2de0686b2c142c797a3e23cb77face532d11241d0d6294912b3fb1c4fc1c96a42a4bfd66f11151671b0d321a49034acaac8552284508a12ce92819e497a6e2de928920632d0399a569baa63a26f1f26f1b0f1978b79bc8416e62a16779bc342858a5bcac3c65e4841fcf244c966f03ac833acd2b43454c0c959074de07251ee78bf652bf)
(br 90
(k 8 10 0x2fc86b2c86a8431d9631d0d6b89f42d7e790bf638b322ac797840c0cc74361689063a84d667881afc6b89f26d7e2fd8ea13c86bc0c19c815f9073dc40c951eb3065c9502868b726efda4b1d120c75f9af0324c47a1a7f86b24c89639eecb54c746ba3a8588396ebf19e5f87ea048947b5e0611e8914247512cb11285afd8e204939fb1d08f44a346390d08143cfd7f0b5988f06f23e06d7206bf09731cd7918f7a5b2d5329)
(k 8 13 0x1e240d8ab71561e5e211f1d5088391ea121af162b1c5b9074f897a5d8e91b2c4355623a4fbc56e2844fa1af1608ab63b5c2172d475496383896e7ea24a91ae9f0ee5090a65b1e42224a90aacdcef298686bc7c46c1c85cde06206638f62dcfd4f8c534d2440e2aa91038a91590d64b6a1a435fa4fd03436172930afc958d7818d71fe478fe96acc7fa068faa55627ccf2acbb07f10d3faadee2adae143544ff377facc35e460c53f6571d42e6ec75083fd6689046c1d663fe560b71bd8b0720ed781ca5e226f69242a123a42d374ac9790b9bc0eb27921a207370a19093781ccc41d3781a1a6faca243dd2263a5610b9b9ef4b4fe1a41c40cbc42e96b1cdc3594b535033f81ca44acd28f92b658aac1d4525ec74de0640c8f91b4dd1b3f27e538e94b4aca589ba363f3f29620e9b9aeab0394aa57f25)))
(br 142
(br 97
(k 8 11 0xff44acc7ba562d4bf11254a5d671f1222fd1218ad326e9487bc7e82bf549dc5b98a5995741cb75fc0c27d12256bf54b2c598bf5099632ca10bf50996a9196b7958bf0a95fc1cb781a342b45f9437fa25662b4b33142557e2fd8b493b9414b4b5137167411ddef0d17e3bcae3e2dcb347d0711f83afe0620e8f17644a7c7f847ad55ac721654a2a5a8974e90b4483ca3d8abf5087fbc44cd6e54afc4790d4bad59681)
(br 90
(k 7 12 0x13e6596662a1a9118e8690314640d5b0d67a2467856a7ccf2de0622d963146786b5bab526a90f240cb34482dc8f6bc0ccb54a34478f72070725d66152b33158e6b896893a482dc9d0781a3cc5206d7206bf0bf1ee1964e8f54b2d6e1663f4d3509e45f8418d70311f69a4d5a50aa53e81)
(k 8 12 0x1dc5fa7c44adc6bc0c6297e448bf50b1c50912b31ae2ad8e32d6e2067518e7ba7c9fadd7e27e939ef4927f1f62aa46597634d5a3dcd731c3a95546aa57e18ac706186c7d03558d331481b5c789a6cb17e6b9966f5bccc3fd6e0ff4aa06b73c91f24d030bf5b8b355ca42ad5a6597e2acbf599a5222fc3bbdc5f9feb317f0331c86a0663b3c2fd02434869a6b29f508ad2cc0deb332de2b708d4f90d5bafd122fc5097ecf0ff5991f4fd035faac35ccb6993f32d035fadc196b75f8bf2464fe831f17f0355a045982dcee50cfc5bc0d7e8d54c941e250b1cd356834d8aa9678c718ec51371233f63848cdca0cfdee4b43fd24a97facc0c5a4d7c9f13f3f50952d75582b68254a5c244a4a5aff505666baac08f9faa5ae08faf9fea965b4c49c48cfcff5999640c86cdc329a73f6bbc56e8b)))
(br 148
(br 70
(k 7 11 0xd72fd073fca088b495e2b71075b99e20f252d56620f256b8b50cf1de3e41d43255f9eaa90cb23e815f8a17f8a12d4a967891a54659eaa95bcac7f99e2fe6623e50afccb16e678b35fbd587211ae4dd0720e42e6ec35f8b332cd726e78c1c2ba99c2e6e4953383afd6e16b1f16ad71865aafd9f03)
(br 64
(k 8 14 0x8f9ead72fc8f87bc7e7eb331c35d8b0d17f0328a7a98a47c6b97f0d40e4a10ab335cbf3d45f90d6b98ec5a09a49087bafcd78698e819ec4fd8e505ae4dd3f5fc2c628bf3c64a16a69cfcff0f559a06494b586afc929ea628853d4c55f9a6821566996b3f0a6aba5ac0e6e14d412d67ebf85adc28ca9085ce462aa66e42d7ea13c64a26f0d44c95a072f18e27ebf81c2d6acf18e679033fc19e5654b3cb7628a11e2b720e8fa3d663c45492eb5658b5206c525681d14f50f734d6a4dd8b0d12a7a92b40d8b4d11f41d3781c957ec3)
(k 7 13 0xc73fcd71ae1dcc740d7f330c71ae7f9365f9eab34885fc357223ed73fc8fa06bf54d041fe83a3c4da0e915998e1074392f1f54ad45c9525a85997e629122fd730d1ae659035faa68225cd33c46297f3317e1fe8b868bf54d04d21673f05ac0e6e504b59fafe16b715212ea96587fa447ba0e8f9feab11254ad566434559464dd6f030c513796adcfd48acc81a1a40e9a7eaa57ec3)))
(k 6 10 0xda314f540ce43dd3e6b9253d56eb90b7599256b88fc957ea91fe2fd6e16a7faccbf23644adc5a9965f96eb94f8cb2fc5fbf45fc95532b17222a5cc7d7e24a8aae4928bf8aaa5af03)))))
(br 127
(br 88
(br 142
(k 8 13 0xc777c6d07059778a323660a4d5241d8ec50fb2842a4c77dd2636214a183a9c789f655a0e1a4a1518935b84ba3e7520eab388c75243bd2b5263646eba8b119839498da9cfb42869a32751493151955a9c3ab0c2ae92fb60acc14321b48ab14355a9c33d42c3a4842a2c45d2429e8a6d8cab42cd4e283196387798e22c9f69d2449d6677c64268ca1a6b729ce260aa4ea31c8c9e269a2ca7182c325624d4363ad652cb)
(br 148
(k 8 12 0x25683a9c5b9a6cb2560c195d154e27b2b65aa45b8c54b60e574b516a8cd1596c7149294c5b091941d1623cb7305863043f9a65ba145750a2d74960c6487a332b0b2526323058707a2854c6c50a8c52adc90b2c8c91b2372ba08cb41d1b53a167ab3046e82b30da3c566a74283ad5434e374130d9622cb732cc1187070cb20e1e636b3429831923665a0ed3a2bbc549a67789734cb55b86998ab360895c3c48d2745b4c63ad5970d)
(br 160
(k 8 14 0x8ca92b33bc2cc69c7e1a77ce4156fb29d8e12e43b4dde4ec5263e50a1c1b6325252b968699de53d267a850de4b88c9bd0e466764653d4fd568f59c6c22cc77d98a10e934edde4ed494342d6769f1152d676a95383ca1c8793d8da1a22d7152632850a49e4b99e8a545485448afc342dc3e572d25a4f62a3be3616c9cc3656515158cced66b710f464a4c6c13e46d0e6d8cd1416f2b50e1e09743957498d855d263f2d15621d4234cab8dc556646455a331f1667d8c32e4fb2ae3f2d156156b33ed43156391916669c6c34e3e2766d8cd144988750c55de14655cb4b925a792564565a8fce61aad236294c59688fa4e874ee2a3c453c3c9dc645d96e2cc838ca7c9da7aa99591b464314f257e3f2d03ec934943c558e34d1b27643c6423c59926b7292878dcf408b93d246d43c55de1a71f27655d0f231729ccae1acb)
(k 8 12 0xa9182ef34d1b2570f10f3c54e2cccb284ad31587210698c395ace1e0cb61c1e4227c7d996a916e789a62b4851d4ab7dacc2928f2cde2699392b4cb10b497dbbe373d20e32cb54f84ba42c31a625d8a5bbed6632c7dadcc519656c7d0763cb4879a624ecb46df61397db2d8e3ec7db4c7dadc2768b7d9a6cb41e42514508cb46df7490cb5a865b4d1b7dce5de0a1638cf34ddec31de34e42fb56c5422d2d7d83cd255a2acd325afb608d313d93a4296bed970d))))
(br 82
(br 148
(k 8 14 0xbf41c5fb2c2ac6f8d92743c8ec6d4e21ecb61acc41d4e3c4a150442c8d8391e2a546b50b79b85bdce1e838952a4a18cc95673f16e5f8c5304b753821f1b50a3cb7305862fc50b2cb73158e233250b54091b41d868f1458c8a787b2c234c3878c35fadd6616a5bacc5a98692982bf0b72fcb323d6a61b2d532b0c15f8b31e222cc72cd43071163c566b732c50b054e2fcc52845fa8c96adc5fb2cc161c845498a2fd46156b329cbf5b828656a724abf6085f96a61adcc518aa117e2dc8f5aaa45fb05970d0bf8d96e4b463c6c91a2d9610abf1e25fade6617e8508578c1c3b8bf42add4e2fc244899688f50c1c1e4bf96adccb61865883abc649fa36a12769993b55e36bf2aa2cc59a548dafeaef1928cb284bf1761ed7f3317e17e7350a9c20e8f0ce3da96a750b0d82ef)
(br 160
(br 84
(k 6 11 0x455199da3e8d84ed6a77518fb2ad6eb316e8d94b1be7628e3ebf23a8c88b93a3616b5743c7d8935ac9cf74794d4f8435b8ef14592c357e2cc9f24d8ecb)
(br 68
(k 7 11 0x2dc17eb198c879686596e5698e2aef23e8e8cb142ad8ab1c28f1b43cafc7e5a8aacc569861425fab4cb7785fab418c535091b7db2d8e32c458c2ad25643a772512d9f91f95ce566811460a1618a163d0d5a0773cbecb52fd6f0d)
(k 8 13 0x1dcad166658ab56b1c0c69dacd032b15a9d95650c3431d5a22d9619656b1c5fadc5f8fb2fd8ec516e65a375f4ec8d88dacd6eab488b347de3490bf778ad638c523e8f28cad5992b3bd96236b30cb638712b56715a48b331ccb1de639b4116cb46e2b4950c645257e4654959877042bbe9286a9c0ee42d25de86afc2d8ee524e2b35b8b347c778632ad8ea10b70b79ccfd6647d8e77a0463830ceec5186a1778508eec359d244edf6538ee029cb58f4307f63a173950c355a232a12328788fcb493c548ac650fa4acc8f91fa48496a66d52632c723223f2d10f15a4bbc9692b48ed29cc359679)))
(br 142
(k 8 13 0xc53bd0d2dc3ecbf86b0413f86b3e4a24a811f72165a249187533d7e4dd23164609a55619e891827909698cab839960e63cc7c77b1d5a49d82a1618b3112b70d22fca731d4218e6344b2c90855c9d6629c59c9cb7778cb11250a158f1b0bf4a916434f222cd2c17dd245c54d61a4a29afb0fb28582c34952a2b4fb49492cfc539277dd25662142ad66b70da4aa92ad031a2d4218d12cb63865cf467d24a6a925a9f72d11250d142864b3f77c642dc2ec6cc17d8fb1f6c52cd2624a8f1dea4a8cc18f83bd0661c642326329a7561afc3aad42fc8f9386b5b8b363bed96a9)
(br 84
(k 6 8 0xee4863ebf08caad8a465663bd1f5f8bf1de95a0d230df0f65c948c98a2dd6647d7e0ee27d071943c8fafd96c3)
(br 140
(k 8 13 0x22c9f3bc4893b4fd3710a29c1ccb50acc12a49b04cb95de42cc3b92b34a5431d8a5393b5f8694ed664ed2f65c852217e65c84ef60853a7c5f89f65c84569968388520ecb53acc4dd664999e2fcb3538a75dbbc5689f4bd96c750c942dd9616e7716e692841cc935396ec14a865a840f673538855bb05de10e32d4e0d3210d3495ba4453a856610a2b42ce5ab734a441a55aa110e54d22cb63bec26eef31d421dea132cb20d32b1dec11de47cef47982a14a850d234ad373cdc45b9de284915998e69a48cb18265a8465a3e41ccb509a642c3)
(k 7 10 0x45465a046384696ea723e6596ec316efb95834a9c8f996c316efb90ce43145b98a77bee5a3bd8231430460a5e3dbee5aef508c72cd1518e59adc2ccc77d9868ab142dc8dafc4be36fb30e5a41cc38abbcf22cc56b1c32cad63c5425cbf3c5860feb331df6b7166638c78ab142dcbf0c18fb0cfb968f1286428abbcd349))))))
(br 142
(br 103
(k 7 10 0x44adcad12ac106996aef29cfb49a3ea918246c94b05420a15f94e7dc6e42236891128fa9ca3236a17787da9d1f182a154a341531b3057e286b7304919e31b5392d286b730431e924f5531b7d850c345b97e5395a2fcad50bbc8c9f68f8d323e9314ea350aa64a69)
(br 85
(k 7 12 0x10715a40c345f860afd075098a27f250c53bb061a2fd0763853a8490c1c8f2dc90a7ec159ca441d8f190b75f95a2dd0746d661662b58f1b187075083cacc18ab35390d2cdf66960d242ccea4a98a16e3ee36b3498c141d4228d0708f62b063ea9)
(br 97
(k 7 11 0x30465982510953be322846518d534d0c1509960a783a84c132e4223c50a8cb714254b2ddf29031d5aa11968913a4a95a1c54d2b543490a38f90728c9731d4224e7bafd96a9318c512a32cb7629249b8ef78c9652810c146456a242374d5495a60d24ee2dd1b2b47d966c149907079a494950552ad166c18f894a44c11de890a7919f649e32a08bf94aa59675)
(k 8 11 0x1671909f98e918c83ed6691a49a4a4a04498bf34d96a90b54484abee923ecb55485fc9434d964b492abe8912d4e9526b5fa2c5494d9684ad36921129d2a596fb3498c7d8fb2d65a15ab53ec538797dd35262245a9f6a96587d96b2d0fb2d552cb2c8b529222596fb6387d96a890f2538c1224797dd243ed664b45acfddf19429d4789a65f99632c4dd3f789a6b3308f11e24b8929648569acc69b2c96996434a32cd0abf45865bc458d4699afd4e2fca714354b2d6b29))))
(br 148
(br 97
(k 8 12 0xb33bcb50b777b150d20e2de5677d142dd673912b508b311e51a852a0ef071de958eeb762d34286562de1a2aea177c9417ea93be4a2858a24e5b9ef0d5ab2c28cb73052a2cd8a18a59c3c47982a147c5983fadca754b2e56254c5090a865b0718a8c89596adc62b2c4cd3a69c94494a948542176a14ab05de8d0bf5b98e9583badc5fa8dde8689598e24263add66911462ccbf5baa69a25677a3ea72ce723bd0d0efa6a1aa965895a9c32d4653bbc4ae1e2334955acd8275)
(k 8 14 0x814340a6bf6384bcf45aa82772fc75234a094e7ba7e8f59c6c5fa8c42c8d59b040592151ab39f8a10f74963862cce43070ab3e8b91dccb156c70aac8455c3572854583b8892a596591de59a1a8553865c3443596a95a8559f4a2855ae50a8b166276b3558855f8c73bde32510d65ad50214e2765992acc4989296acb54853c3d672b26632d4f210b90b2b3255164b66624d4e4645920449a5432e465faa64aef46adc4ac5bc356a2d485a8428656c52fc2fd42ef9292529c53c842dd4e46d6a0c5b2a84a992cac518499471b5384fd22a72a45d97ea192bbd1acf))
(k 5 8 0xb70858d9254656eb3196224b910ab3204a95bcac5199610a810cb21aa56eef)))))
(br 103
(br 142
(br 146
(br 52
(k 7 11 0xbf29cad17e69adc91a326991978a7c3c4ad2165bafd122fd430d0b72b63229cad7d8fb5f8bf12ab7788bf2b47d9e2b74887d9e2bb2fcad50bbc5395a29445946a7116b75f9193ecbf0a1c9d3f53aac4fd4e5fbc52246437aecbf17ea32b542157590a52dd7f2960c0c4694748d4234c43526a12ad8a34c53a8c51a943f837cdd1e45c8d7e34cfb15a34d4e4fcef5f93f6bcec5589fdcd2b5f92f7dc0d6ea9)
(k 8 11 0x9f12aa113f8c88dafc51c65420fb4dd2a93146a144bbc5f93f5394260893a7ea7146a124e6bb0632284bf2dca744c0c6094640c46cab518bf47a864611eef23647a9cd7498d31de6ba4c479233ed4e5f9af035baa44a8bf608629de8f3054224c23dde63a8420c719389108f3692a710c12851e559667f038c9030a19bbbc50b1c8f8fb498f12fcfb81a549b96a4fcb1d55375f8f746df64fde30d448d72d4ab23e49a06fb13f8f855adca30d68f81afd52a5))
(br 125
(k 8 13 0x96b1c478ce3ca5aef0ef454f296cdc484c718f034890331d621dc85137639df2d18e54956459df03a1adc7ba4218a2dde347818789570321a1dca154cde86c12a23068a788296f749a3d523045ba2ca99082dd1254d1426d124889556cb5de3c447ab47795a78ade072f0c12a434893549128b9b8a2cbc2d6933747c224a9a2cedde1133711f1f638164a95392a4495b470772b5562dddf3b0f231552448b75f88f56cbe06fd077a243dd37868b52b5de4dd8ea1ac895d1c34cdc24c6f31cd2a15489116a24d4e8928e49aa4244a1226420ef378695221493779471873763a9422491254ef538b7314ef529421bd5215255b14a72858e690c50d34b94eef18ac742ac6931b)
(br 97
(k 7 9 0x5a942ef14219e06bf12b4dd4e1dca15fc6c1529577878a46ef1438cc7d4e12f81a448faa57efd1032a4ea40d4a11ea14ab043c8bf18eb544844c7c93548a12447793e4a98e7923e23d8e895285588f50b1d62ad)
(br 90
(k 8 12 0x1568f3bc479e2d729c5495644e6e7712258845a9cd744a14818778698e54ab48189ba24a977852bbcc72c43ba06952a56e31c49aa55b2f14258a522843148693ea742891a3d42b13c835d165092624ca53bc3456b1c918c6399464dd26ef448a126e56a4d531b11f4dd262a45292689314ad6393b1e489126a90d38d89728c939b94b49778890ab1268fc39e4539de5f8f16ba2caa956232a735cbf9489578cfe06fd)
(k 8 14 0xa162ac44494228c50c8d52bf206558bf54962fd2329589b1de6e1dd474dc1a51e55c9d7e234a12a5aec109b588b113662a342452af1778ab6b8fd11ac112a62a44a95fadc5587740e322549fc0c3c516b117e69aa4559e3435b85588b9b9e26912a62ca5191037898e246ef47c94a8b035fa244691f5faa41e2ef31e3e4291981ac5fa10ab1162ab122548910d2a9aaafc554d2215621dcaaa4d52d31559498a5891224d528d3c4958c511abf5190aa18d834cbfaaa1445952c50d342ac440e32255e275609190f1818ab206f1a1adc8994393858b1e3e46450d4a58bc606fd1de1272b2929d926ef69877d0d4778834a2c699272b43450b1c3494231d26a99bc6ef2a7)))))
(br 148
(br 146
(k 8 14 0x91a1ea7142bf126d71a66094628d7f1f08ca4d2350834d1949a46a1608935b847a4cb754cac78a4624cb718a1b57e91305464fc8da335d2254e2ec91b0446cdabf5086bb04b72fd52ef14e338952a56e4bd1629cbf1de6b8a128d7e538d72fd525d119539ae930418d6a72a51e51c8c54ade7e1521bd7f571de5fadc5192354b5d830313f40d6a8588b0a38fcfcf79b8819dea30caa910d40ccaab0d75198685ad4958a977a068d0549a48d1dec347946a19190d4ac2dd7e28daf03878c717e6bc0cef78a042acb56b851c7d7e2848fa9d8e0952a53b478a960c66562145d982498c141c6462afc53636f112320cc360a85de143390852d269286473f1825bc3e1a29c35cbf409424499c8b08f28c4099d7e23d4e28c8f6b8ef29cd72fd6f3f0f1285de2ac69539196b886bbc2a67e6b5fb0606a5)
(br 97
(k 6 8 0x34cc714e47d7e86a063c47aa8428502bf1e25091f69ce5dea31de1e2919a6ef53819e068fa957efd28a2852a10647a854a2a43b8a1778794aa954ec1)
(br 90
(k 7 9 0x8d0d3a2aa411ec596b1c5397e9e8812961a3d4bf81a8c164958195240c54afca7528819ead721a44e0642afd0223cd7152a758adc498a38f91f35c85a94b1868418f73714a58c7c3d562a76382c632a708d2c51e2ba8d2c54f1f09fc7d1abf0aec651a152651468952b5e06fd)
(k 8 12 0x2fc7e96ec504aa8cb92ddde46d036b881b0481bf450c6d7e0ef85a06c12dc959df1b62a34215de3bc5bcad8ab11de12377a142852a3bd0abf24234ddec58d82cbbc81862a9ab990a2c28d12950934aa8aa95b92108524e368f9eaef0d78c9721471f5fc0dfa3bc43cd354d1446516304da34d521e4a18688cc7d037eb143c48db4dde08986cdc91bbc86cad161e2fd63a1431dfaf55887798e850774a9de86839d3606b7116868f1638a1bc52377844bc43391a16563190ce9fafe06fd1fa0d285a0dde3f439bbc87c34ee3bd21435164348195d0b4ab054aa7))))
(br 88
(k 8 14 0x31d1f1168198e8f15263a9c28543568f560853bd5faef27a86a5a5b886a9c86b5cef8d89ea9dfab511b232fd6293946c40d4efd5a84f93f45d0c459210b53c4ce9f53bf5ea14922cc186a5b4325b3914242a5a13e54a9c49d3e54b5cef9ec6c40d4e4f53790834dde63c7e72fdb288518646516c509f0a19fa2e32f5a6d748688ac6d424fcef1fa8b9d84bbf4c78f89fa3d2f81877a8453a1481821e5b436393977ab44d91e50d1b53b044350a10a62a2cc796a06b715a1a48540d4efdb289729cb70973490a50bbc5b8a1cb55a23cb614356cb50a50b1c31d1e5bc0e9afb0f5315de1e2868daef03d67ef177a6e8b08faacf1398ad1e2c1419a69f15a48cf17eb1d4e3144dd1f8698ea735c46d1923f3951bbd6a23f0d40cc727256982ef61878bbc2373747d8e48dde4660621f0347e42a718e818a12b4c177b0e9b0b)
(k 8 12 0x1de69204628ef31e3e35cbf81aa45096e60850b1e7216f4918f393c89fc0c4798ea18c85b9172114e5bc0c14f4960bbc5b9391cd5ac734bec31ca7818779e47798f1950878cad0331c30692ef2a429e06639de95d8cd2c31429ea1a435fa2b4c11de63a1b1f13d7e983036183f51b86a14485396398215b0d8da847ec7c27f194f5fb037d84aa3c8123e2326d31542c70c18f91b50bbc55c8b419430d21e9da5f0392d64819de1aeab206bf5491f495193bc2dc78b06330323234c854e29c5398f1f40c3495a60bbd8646cfd3bd211430d0ce5b9830327a7e83f5068986ad423663c7e4226e9cc7e1a4be06c30c350a3e2858e2fca1868771a4a1778a12acbf18f1917e8981c96b30b))))
(br 133
(br 88
(br 119
(k 8 12 0x11d166519871f03c56f3d2b68697c0c78a32a0bd430ca74363e8183c6373d465ea40c1e61a51c7cf50569470d8fc6e82871823c4a712e3c4de3c51b56d056641d76233330b38dd047896b1d5bcec1ede22858e31c7ac8c63890ae4c55bbc6661761ea8b63ab463c6c465664985cbc6763c6067aade821662cd270f24690ae49ca46c72ae466067abc54e14e5698b0318a3156e56a4c3c632f51ea5691983a85874d14e48d8e1573d4deb322c50b0c8da9d463d4a12ec3d5e2a730e0e35cc313d8794578a9d82514c510286a14504a75983e94f45315273b21e0ce5153d37accc578c0c4b88178bd56f29)
(k 8 14 0x15a28cde61acc6193f070699e2509eab39f87aaa50327e214f58d982b387869aa486a7c448a38c8f1839ea1e2c1818c146d073f452ca434e0f4d908f134c69a261ab38fa9c499ea41ca790a1a43d3729e0625c9f8893d50737bc49693f42b4c40cf5398ce379862428524ca1a9b033d54f0f59adc2953e53869a7c69adcc18690f21ec181b5c26e7acfd1f539ae0deab598a6ae44fde2b35b8f516b1f0a13d682b3129449eaa77e8a6a2cab1871f0a125c9fa3eaba08ab61acc27d1f7884fc7d56a75685c8a194cb41ee52f512947cf578942a730c284a794ad454d024ccc3acaae0ec7))
(br 97
(k 8 12 0x3f459adc788f15bbbc83886a85035f85f9575698251c0e3e2dc8123e5356e839d5df1d1de4be065653915b418f8bf21ea717e4b98e4e51953c7c15ac726eb75984666f0f47d4e4bc1656e51cdd7f031823c8a18c8bf54bbe9a0ad3054e63c7c8f94254a1a28e06bf55a948792d839071faa15f8b38f91f86852a3ec1166b702069b375bafe062dd8e29c62bc497afc2fd1a2fd02a113348c62c3c4acb51a14ab3102c578896cdcbd9132f5fadc40d2a5386541ca550b05df29)
(br 148
(k 8 14 0x13741cd726e4096690cbc9b8d3314b5838f50f554c1d4e14e29d4137bc4a0aacd359cfc2548162892c0d4e137a689b92c0dae214819bc9ba9d2559c3c5056608b62aab3329e428682672515259d04de29af108148b151626d6a254a30b69b22d4f3781afc5497e22491788c518ac12a51a2450d10a1f5ea5d48797f453d5726294a8128a24dae2950f59819517035faa6822552312a55536f10c52549baba5caaa5a81afe6616459aa432a55230c54984d967573cc3c7a88b81a66bf929334fd2327e164378b695abbc49fafc9da7e26c3c9642c92a85abc3d4eef)
(k 8 13 0x8531440bd4a9092d0e1e43d374d97e1259b95cf159919224812e47eaa5af03236449e24fc795c9251734d4088dd152554bbc1deb53c61a2ccef08977c342cd8e909df4d96828d7e6bc8428d7f0d0bf9290da0acc2666929886ab4c53994159bbe7616a99cf499c8519266464bf9d957251126b8bf1e489868d70deb354d04559e24957e1372321e5fc94f22cc92afd5243cad15278bbe334d81a943bcf216690a44d240c819de79409520b56b94e83a7c468de3156a69cfc9fa06bf11254bbc4f97e2fe7e29cad2a5df4d3a8b341c69b5c434a951886aa5a68194149566bf125448449644e9e2958c86f25c49ad459afd52ef9d8b30b33ca32505533f16628ca0acd5281afd571d))))
(br 148
(k 8 12 0x7892d37acc25d668f08cd7d6e15f8d9fb2747b1cf716e29e426399681863a844aebf0347c1c90a0640d6e23283a3cc1232b75992d3dc5a92eb765cbc34d1e2ad5f81a567b83ab050d4ac8cc0d4e4648cbf58f1f0a1142a57e92d1faa132e428683f60ea132d1f9592f1962a491234a57ec9c468912a48f94e8d3788f19d4a40c1c1fd332c36b54e4e1fd334ae5eb781afc9b9035f854b4d030b125a812969aa1838f113381afd6e284f11423a94abf658a11ee932666f51c2c832afd52b71375f9e281044afe8a32e66a5928b114e4796641a94950de5254aa12067b8656590332d2229542bf14a29542f10915394258b4dfaef)
(br 85
(k 6 10 0x4dc7e9832741c5f98f2d043274a79398e2fdee29c5f93f2131e0ea10548a73cbf57e29cbf2ce0f0308f7e98256a0e0a553b04fd25b07a49075acc718f038c8c128d531f)
(br 58
(k 8 13 0xb51de3bc60d263e31cb33bd26534fd304ad1274bd6ebf17f07819e45fa3e17e24ccb47c9d370933de932f26f1f59865a567da3cbf47ca9a3f078184aa441968f2cac5df192068f838c1c7dadcc15984f96ec72325ac7d5a20e5bc0c25c9f408fb8d91f47acd9649c93a5e7747c5b88cd160f03093d14f181b2d7e2dd072eaa29e2cb0798f8b563ab5de89093a6f1b5f8fd7785aa065e166f731c63bbd263ec7db1c2de5ebf05fd356e31dfaef1275fc1e0628c53b042d541a3a4628c69a7d0234cb549ab63e41cf71f65fa748fa0e24e8fa757e2fd191f69d77d147d97f1b43596a9)
(br 49
(k 8 11 0x3ecb332cc716b509fa65afc5f996f71034ad7f072669583c512cb282a1a92a107ea0ea1378892049d5f9a75393bbc1947798ea17d92d20e2b63f2b31c2ddf65fc0c78863ab496c1d42ef3c91f162788a163cbe324bd1f34c4e8f747d02bf54d347b97e77883a5c58a3c838fb2d58ead8f90712a3c55a47bbc11f2f5bbec409fa2060e25e95a056ebf818fd3bc5f982f708111ea556b1c5993e274815f8894651e14a40cb58f07509270ceef0a91029d5fc1c548fb448bf3c4b5408f125e93ad562b721a54bdd975f)
(k 8 12 0x2853e0ef1f819de284b31918e779e47b93777a3e3bcde3dcef4989bafcef3de464dd6e63aa41de63a84b247c8389f5fc0c5395ac716e5f98a568f131d42ef3c84bb2cc51033298a32d3abf54a94598fd638d33c5de15ac70b2a4bbcf20a577a6e978c78f9663229ccb31462b4d52b11ee40d7e638a17791f40c50bbcc72067798e958c91f31c8395aef20e41d7f0305f93f270c7978a147eb2ef56877a9596890cb5f883afe06514a5255de63c66be51))))))))))))))
(br 120
(br 118
(br 98
(br 99
(k 8 11 0x97cad263f4cb3ce0ad711225b3949481bf62efb05a94b2f2730b0679cac5fb1f0ff13b7fbed6e14e24562ff6589319e950b34996e4e4d752a245396e558d7529e429c9724e564ed2f276ff41ac5fb1924a8c8d242c45cf34a9a65a2ce3e0bf79ca60647d350854bcb432c85488976bc65621b45d9e64652927699a7f254b5237112949459cb52245d035d92979a556e35cf310b8fce4b111f6b9257991f9c9e55707)
(br 129
(k 7 11 0x79ace922ce531f18622e94c7dfa2c4bb608ff65a9c6094a1dd56518fd0eec153853c94fd7db3c94a164a5e6106a528ca76785742d5661afc21f2510f44c85f64bd2912f9e8a32cd13472ec90836b06530f89adc979566182dd2b5916eb99682fd865ba243cd1e3cd6eb9928bf1663d97e3054eab12f92a6e284a35f8a121e9153b0c539124884894f3736865cdc79a1eaaa249e87bb6aaa914aade5307)
(br 89
(k 8 12 0x10b1567e9e64e4bf3ce171f0fd8c8692c6921fa85ce63e3cc44896bee72915bc5c23f29495e64a418634a2693252764292242c9ba4d494eccf195b844d27212e48fce42acf38fca4498875393b5bc663616f2511a44ca5830f053a46364842de928bc949692d5cc6df64b42c5e749123298f85ba370f196832ec25ca78d887518c34793b4b56e2dc58a1d96918cbfc358c353a1654c7fc2c488e25ca342ca1658a145292a699d8ab0915b90a950fe2ed1e1a4897fc5c7992a5ccd4589872b969294e46088d5caac5cac63e4ad9707)
(k 8 13 0x2ec87b5ca71075d90723294bf4f35fa9412949c6dfe87b3c14e6b97ea533c7fa3e6baadfa225466587732c3b92665a256e1967dcbcbf33c4be32244a116444ccb5ba25fa1648982b5d172112f7e9e620e24df7391f62c49b96a44f35b92b1fa1564d94f396096efb67851b3c5587f1bd6e2322249ba4bf59f5316e798a183a34528a326c935bcbdae1fa519e6bb01e67244bf5ae9314e34c9b6ba0eab11e518fb2731f14649b5dfacf121494489ff2d7d8524d249a26260d7253f41a5f7398c85d9227fcb60eb74a883aec1fb495d8d33cc9b41d56d70929fad755b3d0317))))
(br 107
(br 99
(k 7 10 0xcb09f9588fa6e4a12b9aa4a935c88ba7c9911f4cad444a9632fd12f498cb91827d972398891294538e2992e64b050a527e563c8948ab3ca5438a664a29458996321194bcf6495e69925e4aa3292a3e9317e8f8f312679bf6568ca7d7311132588ae5d837a3c9b2ce2e2cca52c5e62546f14a4a90abf071469631f5580f7495c8838c9a492a328506326af35cb2d3f07)
(br 89
(k 8 12 0x1490b79fa929523e142bf9fc9495a4a2363eb927e4ad3f8d85bcdc1127f235e62256f3f8985bcc4172a34fc962f0511b5b91b798798895b9195593f1b0b92be895b96528349445e7139f93513f4693f8ecec338888fe8d2229f9f89aa349f8dbce3e256929fc8ccfc69a7e46c7c92a3e9aa7e95a7e2efd13f469355248fa7f1958824b4b439fc47d2d329be2e26b1f1a4a515f3f92d8fa7e8d25ab1798850aebf08558c7d565252d2927f2fc5f8fe13c7f4acfd6e13f3ba22659ac8b8cb9592d28485173119f9fc659314b52546892a14cb9a9311724aa932d4956f4713f8b91b9ac7d3f0727a41e9229242ac6324983264a27f1146e328555919232a38b885254b90895289329d0b19095a4a22324b949c956f0f)
(br 79
(k 8 12 0x17e2fd4a5ad244fc79a4a552512795ae4224899258ba556e23ea4a544fe9245d4ea15a82929588caca4a4a4ac7c1127ba3879cfc2668ed390c4d7e23e49cbca3abe4c8995ac442d622f34d44d63e958b58c87747e4b175cbf43f69249c799973514988bf572524a0a5a09f9f656fda4ae6262dc3cd135fa84919398bae66213226542bf171272a4bf65613acb9aae64b051123f54220aa1589112856a32c7b1fa7317e19705af98c46bcd722241469196a22950858cac450ad450aac9694d5a9114b5498289d0ee571fd1f92ae62e2fcb11628911f5f94947d6a9532c8f89d4b51f3b83f92e41d349d65ae66b07)
(k 8 11 0xe244c97c1512b71135b919495323f52541542bf1962acbf0fe9f97eb78984dcbd3f2dc2c8d21ed32bf8889b2ec97afc4e511a4a4ab78784d888bccf6a50fd3d8874c90f4991167aec1772f4c8fd4450e7991167ad42fd327990f445264459eb995a542929b08538c641a692895b81c6231914e67a856a33c3f8fd679072dcdf5319e5bcbc828f392a6a8d5c8fd29482ac4b51762856b310469f49b1fa4da8577254089b41c2ae92b512b26e4a26e22525fa2ae0ebb20e4449b2230792869cbe92b708f2657641d56156fd5183bc95115bae52b17))))
(br 101
(br 131
(k 8 14 0x79a5ebf11b465fe122ff6196eb32564bd35798bf6185552b2927a3cd731125e5d9e7255bc0c5a976232837f9e64d519589191b492973715244897679a556ec725e618a99665bca43daa697cc4979fe798b73cd252a0c3959e7273f5423fcf3095489e6b75caf497a62445315e8a3a5e9995f4be5b131fb1f12f899fa2849588c9c8fa9ac725a8face9244497c94598635d9251664e60b5f5ca343188344e5e059509734d79a6c619e62860a30c416b2284b9a6bccf23ce2647cc7270b3a9a9a12a50d2482a9ab9a3bf65617b1f23f2d0b92dcbb97c94167455c859cf52a49c4ccbe4b118188d93a46d668917a5987e8c6b38da544e9322ecb34a8a5acd13250472fc4ea0ece9882fc8331a763e46c37906af9e71f59ae48da668f91f59c666a9f)
(br 127
(k 8 15 0x121059a267b1d1662c53e252bd27d494a8556072948549508bd13295256b097f35079a7e6afd5cc7c8d84aade4210546d1f6097e890892e6778dae45ba4e8da3f2117649d7e5ccad3e17244cd49bbf42454ec31128f8a49734795a7cb7598a727c3ed6e996384a92750d2455d0e79a0a892e45193e5093749d4ec317224e635fa64a1a6eb781c945b8b1539422e4bb0b9106bf29e565da6448976b74a91f153938c353cac21ca7aa8b98fcd53e26a8723e95a9c9dadc589062dc8748cdd6647c48a9c1948e4ee3e53ac42edf68f8bb0b74ad745d94e552ca644aeaa8fa7d8f19)
(k 8 13 0x2e53f1312a4653f210f327e4a51d1d7dc0c7d8fb908aa9e49926e892e4489768ebec255224f9772581cbc3ce263ce0609f3cd7b1317afb13e0aba64955dc950e5bc0e5e21c49606b70a18197ac3206264b98283dccc1fb7995a434714244932a789a329f93afc5c849d3e0ff354cae60a2dd3709f5c8b913e895bcbe0648d117d85893f273ee32c70bd9182e5e7030a12e5e6bd5f903464b32c458a4d8e0a1224b95f8b946646445e6fd24e7ea46638c73cd7e0b67ea4ac75cc0d3f1f)))
(br 125
(br 92
(k 8 12 0x24c50a221bd3549b3c265fe2657e4459e23c4c89347b3c3490f136c949ade2e9514e5057e03d9b66a8891f45d477ea9d9e4b487c4445c956486d87c956f03051e3e4ed1e54c92d1d4f075584d56249a5c5586749a9e2e0ab9ac1c47c942c51f197f8494ff173fc24e4b0f5bacc7e83dc457e44445d36fd678255232d4456ebd19e22f034c9195b88fc648f89b8197b177e88ca4aff12d3497a81c5e0e1eca3adc264d214f3f3db3e22c7)
(br 80
(k 7 11 0x16923a2ccbd254b588d6441d2a214b5448cf206bf1765fa54b54ccc430c33e06bf2cd1233c9091d81afc8394ebb4cc9467a0e1feb31fe4457abf22283b0c6085fcbcc32d622cf95825ecf4dc4525878cf41c678ab83a2e7f22e9b22efd5dd24444990cf95afc67a2ebb4a88dc3c8dbfc7e9471714e5dc1d6719)
(br 95
(k 8 12 0x264c90a78196664859add071928ec0e62891038e84760690adc9997a0e51c959772f475fa2acb719e4acf34988a5443cbb4e94a4a8a516e55a54f20b74e94e40cb35292c7f90e5b90361881a9c81a959e674486392f49e071d0ab81c3c8898e33c3892b2f81aed322cc2acb781a642aca30c6b781a744399e5589396e3fc1e76274b328e3e2accf27697ade069564c9459844a945da658e1eccf176ab2dc97a766796e8911f33ca7959764752f98a652b19)
(k 8 12 0x937fadc5b96227f1988c5c45ccf1645b986792664a24292c3cc31255b91d11d98d1dfacf44c0c8389122481a664a2c491c7c33e561967233c5aa4a719fc4632c72f4232855596e40c55aec48dfabd054e72938b93181adcf211d7eb3c4e62e45d1d81add1240c81adcbd13f9297a43d3f81aed32951921865ba74a50a72dd821fe8bc7c83ced233916e23c71488a2a07174ed1ac9928839077fa04559535b96411eff92a0e5b9a492a364f5391263fc956e23e571fe0ec94a90f45c8b9ff250877fa2f1b0c39ac1c838c95262efd20e23c54e4a7f8b91746d1d7f88dc84a3a2f2587add1227e4fd1f1714e5dc1c6196214f3f88a770f2564196220ebb968932c676ff1398ba7646d264755629c872764fd398ba3c489068558c7e32b3))))
(br 95
(br 140
(k 7 13 0x4961e0874ccbc7e8634cbfccf95a544391d559076190b20ec321eb744acc0e6951fe85a254a47c5dc1c47d06ff1770b4cb1c4fd2a43d079a830ca397a56ff12b97bf43e92b4d487cbd1285a485b9332f0b91069997a56ff10a9ac1e5a132ff29243d339ac1c8e8b997bf63e4949792f8fbf49fc1d4221499b1c4c8b5215425c9534acae229f)
(br 131
(br 146
(k 7 12 0x264c92841065da965e193535581428197a6d357985c92af33256e43cf332587031422dcd206979adc9ab0d122a634a5592b31364c8bb3cd4a08564a5556c71924d5321e67926426a57428d2c94a859a1432a57030c92ce062ccc942cd512274799351fc0c8f9a5724bd2712a59bf5429f)
(k 8 13 0x129325351354fa6431c9f4c992851322653ebd19261a064f85bcbcc326a9f132649354fa166289111ac8b72ac5995681226522152d6489f17a2f4f314a5ecbc42a7e3f2d24e5b935429fb2913e3cc46924bc9f1e6204994f92d64a143f49f3c92b2169f4c885cb592bd98a54949314a49ea6294cfd7a44461aab294c60613e99223591e64d9fb29958f31e7032cc59aac879fa59b0c7f8f6619278787f79af44be22939137ea7e92a112d4c9054b5111618fcd53e2167993f1163888adc1931f9aa229f8193523e1164ec1627311478f864d86172d0f6859e61d4859f4794fc457ab9))
(k 8 13 0x88a64c90ea142fd95a1e64af42664207b9fae4c95ec2c8ea1687a8e2547eaf4a9c0e4eab28e14afd9594929242d4944a944ab25663244452a2ca7f50d244e92eb95ebcc4a89525a24a4a4d30fa4a25663cc4c6cac925a3ce62b95e83196689077538b33fc3c22c9b99b2606b709d3c99217b2f243254c87e91f3ce22792424bd0b98a642de4ac94a90520682cbc16685a392f4c9035260b252924be0651e3efd2ae5bbcd12147609fa829e689262928a6cc5257e93669a1690a644d9a651ca3c9ca69125dcbdfb495092714288bf492a229792f7e9534be4e4bd6f031325b9e649d1f888458f3317eaf5729f)))
(br 92
(br 131
(br 99
(k 6 9 0x96a5c3da6c25e6a4460ab125a25f25819431e68f88885a6c838fa644b51140d2216681c9592495e6b70e623de647c3ce973120e0623c1bc8347d251947cd29f1438886320e3e26c3d93641a7e62bd)
(k 8 11 0xab8ba3c55892bcc38aad1f0308f88935147173ccee26292c4c8cd6cf3086398f631cad424acafcb53525f251573181a7c9884c4b227e9277829113cc0ff493ba229f9283fc952a4f5450c951d2b2d4c43f8c93ce6243c9dbcd1f258189b2221173f2727f96d0c5950548992798a71169b4fcc57ab723e42e5a234694790526a970de7f9e68f58879cd4fd42c7fa16a75e87f0c13e90f389224e50f46a9c1f5621b47746a3d5643c8897aa4c144b4de3fa5451d3b3b911a9843cf39fc449dc0d1a21e9d29c9534c956e4ad314b448888a3d1ab526251d0b45e5a4fd2b4b6229525a45e621fd6d3f657050bb79879cfd2ba685cea33f52e2ea981fc8d88ade8f2522e7986324b17414f3348f31e71f08f3ed24ee12afd5ecd53eb3))
(k 7 11 0x7e9dc92a2223e5a60a6d198b8968fd4664b1759a7c4961e16afd09f95c4419c8f4fc962ea724a96a2249482a2495a489f09f8ca4a9319224c774fcb419519297254fc462e13e7723c7ea222969f92c5c4789f325372f10592c3e0619222de648cfc9887793a7c27c98b25372f43d7ab7))
(br 140
(k 7 10 0x87c941956e6193f54d3e772163590b2368d1399fb0c9f53a149a917328b70978ba7d2a69216a490f5b93510687d25860d242cd43490a8fc5d3e890a54d4d214e4191f4fa1f4914e41a1e0dea720d3e43c9f44cd50ab127e4fdfe1873f14eff48976878a485947d0b9fa153ea1)
(k 8 14 0x1352932d1872925a27cbd2063e166220b7a99665227cb73491254c85a572d648449925709aa165a88a7c3249f9a84fcb56e69a4a542267a1567993e30c9f95c4426d3f2da488d1fac394a8430c7ea7d024145e902959c8b71428d30e522549130c415029f448c342c8d27c9aa2485a065e90a9564cc427d020fe45dfa9f5085909f42a542ae3e27cc342cd4c11864fa067212a48aac8d122c307fd451a3f586a19489f14e4fcd4b7348fd08d53b0c27e37c5dfa29641d266a9f1294ee0643c54d474f9be92b7448b726c9a8ca9f1474d53e8509b408c327c4fa166a9122e2dc9da3d464fa344fa561a53b47a559325))))))))
(br 103
(br 119
(br 126
(k 8 14 0xb529cb913944a32535ea9918a27e1a8ca9440e7a8691f8c90d465eab12727a89b2e66227e1abd172c91499a853a6a8925458ae4c590921524c98d8998cbfca4a8628c589aea78f92516e62b5e36304609327a94ad78cca4a4822d2244b1453ae60617b319187131481a264b050c594894a9d0d26a4e57a94a5427cc2b91498294ac53b8c51768299232653251630d04cd16699a60a2965227d93494489caf490a6b1f23f250b12f6730d0c9192b9978c916c22582d34fd2536176535aea52c46bca63223290ac4bd3246193e28ca73a8b4a34a4a7d1224659224a72e563351922ddaf297ac5c17aa73c89b2fd3240c4caec4aa06b7132b5448948bf4ca54348a324d2a2c6675d9373256e1ac9f8a329e87035fa264a1325296a7116a2c94536a242d4b79d93f818b58fa56331d)
(br 96
(k 8 13 0x294bd96a4b1723292892a8c2c5aea7256224b75d8589133529446c95af1994c0c958a19c91f5d99222e5da84c59484ae52672ec5b97ec992861cac2849594aee32ff13e2c5ae044b4d3f358bc349895786a3230c51d5c4d94737132b71464dc5c50841cd63e47dea3d57aa79c919136b71314dc5d762541169526d6f311174dbd5930b161256c526731139458a761a66f591829d3e6b93330e7327868c524661a6ef509b9cc34ab881325ea26d7b318b88113f6909f29d122466950ce450ca44f93a52b264b05)
(br 91
(k 8 14 0x49a5b1d11d49c5c6b8bd272b18b89945c46d121124dc6d329309d29512588934ccec5391b4caf63b0d095948b9256721f65acf525649258b9298c925464349295e99224e4a8ca563aff0c599a3a4ce4a4c5251131d2c4a49497acbc5251243537338b89b058d25124953685172bd22e4a489929252d65e484a3d252958bd647050c594a3a1471d86823286a5cbf9994c739d8c5224c91124aa64324b92fd16398bb3245da944aa64a604ab2499aa9650d4dccc465465c98a464a6cc50d4dc5e5a0c92663a94cc44753229c4ca6e730d0f64cc98c5ce6b95e858c645194e8bca49c993237ac2c29e321173f928a724294b152f1ae2263a64c9476254bf29d250de45932538c95fc844354e3253d1dd2a57c29ec2af9bd1228c57464d8512254b22661a8b5fc76862865f94753849c952f4492f193254ac75f703)
(br 141
(k 8 13 0xc947527170b13d85c97a58ce4ce173390b59a93258c64ea172bd17e4a98a5c8b92d4b18ccd45e97e58ca52227a891325a97a952862d4bf4ca4aa18e8b914abf64bfc26c864742e52e4db24a626c528b95ea9ce626c5aa325c94c325555c9cd32464b52fc9cb142d63aa103aa6e722fd3d94af5470b1175889b5e95748c5884c9dc9b5ec5d3e16a5ccd4b16b82854699049d5d32b510a26d3950ac409539926772fc9b4caf63b0d)
(br 81
(k 7 12 0x1291eb1923f2117a133195dcb43d4d28b8f594896d8490aaf3122f493d513050761ea992d50649c9ec757f030d38b9474c4c5186f50969a6c3449eb2710db9c5e0a2242f52b3d465fe55d171ea8b09b0eabd8b9872d85ce41a4998e8912ed1923e2ecbf50c75fe4d45f9766bca44c9162ecbf4ec76062042fe8e694e452e4e9b85fcbe8e894a60b25)
(k 8 13 0x8914248ca4c50d32760a4158a6913a4346912aff1177fca49ca2e86c1542bb11a4e48941502b516a1658ea251913f55dfe4749181ca586a513a5ab2447c52cb6321dcbf4a4b90770eea1224abafe3b31242f5818a50c948e5ab917b310c347e6b1915917335aa8b917ac39c8b92d592f58591d187171765f8bf14e892cb3f22c5fa763b0d16a5388c8ee44ad48c912bb29c29d3ab2afe3a27ea7106639aebb067ab94ebf94c0c23aa123a895a883112a15d891c0d4e46450a071d5fbfe4a99))))))
(br 107
(br 129
(br 146
(k 8 12 0x5196e4fa0449c2557eb7889513160a6908d9a82468f2aa863a244a513e27caaa188c642dd4a2dcce458bf12ab74e8465468d295820558c98a6911ea50a35d9828d508bb11e51ad47aadc2dcd2bf40ca48c8f57e91a28d6a4642566af55d825652f51dd6e2ca4fc44508e31d0fe5bca57e9911e0f66d22d4e22e774653a4acbf4c87b27cb1a4f658884ecfe0ab90f5518a35a84acf69f5c83b9ea955b8474735ba74a51024aa8c939fa51a7d7ec9)
(k 8 14 0x4a4fb1318ba4629e52f50be3888b53c642d4a78ca0a112a70c91769998a563b432624a58a45dea1f72306d53ca5178c82de3b313d50d26b19106948958eccc86a6a3149594894cae0a4ac8914b198ea9eae29c53c65050e23ed2a2254f1da1b042d43491aa78f84cad444a9632828a70772fd32951325296b198e8a33ec94bd48e91a3d4b54c87152c662efd292254828b19aae656284b99e8770f2654ac7e89929d6e1735138cfc5c94e328952e5495fc9e1a13e91264b10e241a6a58a942c6522c67a4a53d45ad6331113f86a561731f17e17f355ccc44193f5fc35322c446895cd53eb92dc13e8ec7d06bf9984fa528ec7c4d51d9fc356af3))
(br 134
(k 8 14 0x2367ed4c9f13f230b7314b534bcc2163626d1b8b8992d5e6b113e13e858d899928992e4c114621636b18b87b16a5ca7de73522e5b88bce5822928124e629a44289f1dd3ab9928589374489f5ccb42dc9b428ef498d93f1634748d2b79c1446d253064e265362d5254cd6e12a1827996e8934879adcee990ee20d133946676132b705b9a4994492ac14989b28c4e452c66ae51b044c8994dbce3f1d16e2dcf21a45b9e54a03dd2471a8a7a695a94929c5193e952928ca95820b52fd3f3b4fc2d4b73b9ea3cc93a0d7f471335f8b0a545f9667f6512517e752c8bf4a83bc74e3514c89916ea70bf4c94f652567b08f1ecfa24e7b4a93217f274d5193aa7d72272a4a3c8327245e929b1063e97220cb93f841cce3220ca74da7d6311)
(k 8 12 0x295291733b8dbf43244293a274d2b992c14508b77a92f59573112768f892ca42fd327dc761e29c53932f510f27f27b2c94a18fda48c99ebec9294e5f8fb1ea995d87b5c8134f33d98d6b2b88a542fcb99a9198e84f44cbcd73350b54a9355ccad1917e5cc949a8794fd324d58251860cce4e91bd62218279ae5310b591bd4959ea5f9821f5924d527275732582a7c476628c84bd3695a042564da06929fc464a26d2d111a8c8c2acb196a227316e475823251d92a22937d8892dcc116e13f4913ea8b253725062b05272b8284d527491365c92962c7c525263251f4dc942254a4ce762d622112c12e53f197e8205465393e58b042dd9213ec982c9443d463252919244c156f2f0c19a846adcab132b514e46a54468a35a8a9d25568194bf4998b5978324a3a8ad4c14f88f28c1823ca6e928158c45eb17)))
(br 125
(br 136
(br 92
(k 7 11 0x539d451d169d2564cd8e2a2c79fa1e4b463c949acae8e7b04d1ea325479aa743d53a4d9d5165447aa6a9d1363d56e754a92b2fc4d53a972dc4ba6c2752e5bbd57b2f16e4583d4f747869478183d96e6523ef523e9b63d944350a136bd22e20d2e1ed4e8b0a620e32c79a8972669fb1c29e7e1ecb7a3a2deab1)
(k 8 12 0x2647b1932f117a49174597ab104c9c443d0f1921eb78192f5e861d1e1a2ecc91924850d8ed0c87a566492b474bb2cac99998c8e89ad0e8e649cc4396f034aafc256793d8fd3485e9e4699e8699a46392a99929392571712b3890324d6f478688ba46959e4919229c9235b9a6690931cd2a20d2b5ea65ea122b121a770b19f8b18ba2c3d9038ea544c841a3c7b58b1e32a727a5453da28bf11663a664a4850d2f4c77a84761abf28e8baec8eb1c7aac4fe4344caf51731d3647487c0c4394f0d0b59795161963170998e847cfd8658b1e3245c3b94e8bc3486af5a6a1))
(k 8 15 0x32411f4ccd52a63c6447e4a28ea77ea5e5bc0c162b7a3c349285394d3256f211422dd355caf6362545096ec78cbfc8c9391368cb049cbf58a182c512b8dc348cbf47ebd562464a12929ca32c50136bb92d45424649b0e629b1d721d5ea9905bb165a2ddea2dc8f8cac69a136c11371b1361eb4d5cadcfd5e844d6c5ca5e2358658a3c5c9766184697ab98d856d26b997a64619624488d2c57229c53972b17abf66a4945b9ea274ab26e4a24cab11a6397a9b7eae5931704c9131b86895b04c78f861a64294958cb04a3bf4878954f50da3ade062644cc6cfd071266370d5e85282665f255b94f032f4a1a8f0d12f69a5a8f91b21ab73f57a324a19faa706397ade06955f895464819518b8a56391922e45cc75dd44d34cc9434e1a5ec6c495198b8954944ac66060fe4da64a586895a7b595eb05431d))
(br 122
(br 136
(k 8 15 0xa384fc64d34392e9398e50d1934cee25e4fad48bb0cb147cac31cb11329f938b12664a9069f8c89fa66162f5a71f05ab1e4e4346397c9793e7724e5462e8f958931261dc8f4fad44f87ea7d0627d1e20c7ea4cd33ba663eb921618ec94ae5e4acb293f25879193244f9f463c945893f4f8609a6b918269af4ee998f8b114591a7c4f92358cae2e9b01627586a2cbd1a69f9389113533a7e2e22f274861e1d49507558af4419224e4eac701e506428fd820f33951c41cfcd34c89fc8c8c9fa9334cce12641d8c9ab4d1e9f8f8a39ec4cd238c87b4da7c20cc722e321ed36b109f8cb0c11ec14fb4e56a725e4345261b433243254656e660fa50d6da69f938a189f69d1c5eb263e28661c849e8a38fa8661af61ebf)
(br 130
(k 7 10 0x4bd7e49e862f445d229c91764a2e6ea309bc8d2f4944890b64c5d362d432607255f92517b3953adc4de4648c9591e5fc9e664dd8613f0d17b3917b23135ab9339ccad4e17264c0e4a23c95a6c24e5642c9b4fa9e2ec1)
(k 8 12 0x496565f89916a296a3a454efd11a5d993258fc0c0b792a6ca7878a71fa9292528efd53c7e060a75897ac126e27e3e4d847a7d4efd86c8c464bd3244d84da7d4f351364654f4d608c12dc8f2329b9789b29d354a4c9928911624d52948848e6a94a6d93371194856214f590994f8bb58ae66a94823ea335051d466a2f6529b64c7dfb1710623e8ba5d722f5362530313f355f82f4c98ba6cbf0a75e8a72f61b3951899091a6c5c9485aca57a40d92bf0bd9ca9d6e40c4650d4d94eb123e45d3613e995f91f13f0f4e54f3505bcc5364c54e23e9b29e72bd17a8b97ec96090d28c9b93794894b262e9b08393a2e17b399ba9c22c9f9a9354c57a64864af652bf14e4e57a0ee5657e5ca644c841ae44fa6299b1a72a79a8a717b392ee524d4bf22e9b64c7dfb0b)))
(br 98
(k 8 12 0x2571722f0b092982ff42e6a14660c3c60cae52951fac714a8789290687a957e4a458b0657031e6858a7273177e83cd1946bfc518ab28ca7609e70318279c2e6a4acc717e3b98e3cc8f28d6a3f441b054f0309151982245fb179489b14f03106c758c7c5a88da7245dfa750a385a0c1dd86f3528a743d2b26e8fc2c9ca1e23cc195c5c619164acb530eb2f358829d82830ee45d362250b41ce44e5830f24a284a529cb160cac22445a6c92986779b9494b5255f9472c4c395bce0b0d)
(br 95
(br 134
(br 136
(k 7 12 0x2653a8d84c8992154e2556f6785c741e54a509324953a255255250e2656ef32be9e88729ea32b266ab869a7e560ee998e83053e34d24b90871ddfa4da65e71f15723e669d93b526e6232a114e928754aa6450d4e798e84c93e29cf60b29961d4657271862d4c329c27e4f49348f22868330c7f0b2fd14679add321063dd0c95ccc3dbcd7347)
(k 8 11 0x24e9bbf48d8545331f7ecd45c893bf53ebd09bc2d32619471e4a3ae4acad4a3b0c9fa6e26e7f2de763f4b7a3a657a14a7924a30d4a892e4b3a6e3d8ac9371f4f859d7a3bcde1651d3761a666af3125142f3304d214e9f284a3cb449ca7609e65bc0c4961e8dd251207542c6c4fb045e93ef30eab75cc14465423045b982a73c8c12dc8b30c5bad440d6e60a9c58d4a5bc951240c3b89babccc2b337859374dc6c1de6ef305f448a89dcfe4dc94ab97314645d0e065eadd331d))
(k 7 11 0xef1f4cc2e6a94a3a88a547e896a3f3585887d9d1f4ae229f216216c19a9252542dcfd4492aa59484ca54254ea52a9c2d4a5388895386f294ff29d2afd04cd0dfe23ca10e6952254b250ae9132529c45a5686b78e8c31422c87320d2b1d0b529c5096a8b16a53a563b430b516a8b2563a0fa35d5c8f4f88f61cae2303))
(k 8 12 0x4ac4963e9f23e49c5c4d94e1dc5da6c0b7574f8ee838fc2c8fa5642c9f3b8774dbcc29d6e26de63f66a20c6392b45bcd0ab11173b895a154e48d174d89b5b841a468ba6dfa47c4acee48c4bcd5373379af41d54e4f8b723685a1f4326a79a165bcdcee21687d0c459068787722de7374d85391f1b28ef30a39dca73d89d4fb06570528e4188f4f8939ec41a9c5d9e69ba184fc643ccd28588f132f34f9dc20c854ca6e3e0ee53d1c4b9064f51e1d48334d4e6911e4189d8c87b23cc63f9174da7c4d66634e2e53ac65711)))))))
(br 133
(br 119
(br 91
(br 122
(k 7 11 0x18b3918b2314191c344151229b1b4c84cc6c8dc5d93310c52e4a08aea2cc39ca260a0bfae964a3a725dc34164eb4d0753587586d05320ad3ad0450512bca64c30ea44c5d932d025f79ab95a5f964ea12f2b4b32cd3563190da5e88930ca71124a8b2999c859314a70da8914e4ca557612eb314552c858ba6c9514b4fcb230d7e4aa659329)
(br 134
(k 7 11 0x4b68626e367503bab532449191a5030f2348bb2b5332daca944e62e14c9322eb39da06b126215a4ec0d07908a5a8eaba24990ea4c93e56ae65a0adae4ad3a98a2af1730d132d9cc14415171124da644ca4eae17e998191917e9912625d5a25c6f59ce6771d09526c4dad4a79c842a9d722e45d9345ca7532bd)
(br 98
(k 6 9 0x4ed03045cd35952cb4609768788d0b2a32ed559688b20649a9c9c93943d0ac39eca4298e62862b666295862c29ca4546779692d4a4b0cc44495a9cc4d26113214a4244813b97e44cc60705)
(br 140
(k 6 9 0x4844fa565aa528aaa8a7214c12652b2914a2c44c606a709321562b33297210ab156d341574ca54d655d3b59853966650992c4b210ab159ab69b1d)
(k 8 13 0xb1242c92771d27260864acd0b2910f94881d143a92142cb59214c4cc0e3a4852f11759cec41e4240cb452d634d8a7a1c0e0b3110f324c19483a8774ecbd998458ef654c9072262ec99688132442ca49ca771714e990f26489b2fc774caf63a4ec498b59db240bb24c6b9cad63abd0a1c0cbd53ca67a95143648c99e864ceca1a64649034cd5440cea22cb5326773d8e89b877a1c743bc840b3398ba3a90d560a08b3ab2482a72085554ea8b649334309b0ea8b45d92415554c964415120e29364ace5aad2762c449b24ea1033aa2e8a0593a92a990568b24a9d666255320eb55131448ea958bb244f8914d9321d62ebd96859099a2f314eaf44fe8608b81dad3f98903aac860ab9)))))
(br 97
(k 8 12 0x3d417f31828b17aa843b8949dd8a09f2465a7728e675f889176771293bb147aa9e72a3232282f51431d4844154a408c74c87731d932da18224c582962a123a8cd5cf520a27c7731d0d4c9923d4c540cb672ad053946c594841967358c90d28a9c92f0df3f90c14266ab29509295e945272649462fd33297a84f976112a52f506a113eb31053250a22d8ead122568a5275062b499458674f82f8ce994a546bf96c1c22e894653e43464cb519569192245ea1d42435310992f66286c8ca69033d66b190bd9eca54ec1)
(br 100
(k 7 11 0x12eb912d4a972297177ac1c989ea4ab0425a9b5c82e6665aa6e0e25a7b1213d4ea9b03acb4f5a1a2d5ac70f51c44fa160e4c4f56084860a41d1b96ae4f54c88b1164c88b1ea99a18fa7b56afc15355cde8924d2e3d62e25a4c5eb178389f24d051267ac5d5a1bc8ba544b5318ba7d82b3)
(k 8 13 0x23a8923a23f1d56a648395562ca42ee522cc59ab4a1a6a3b191728c8675183d906a18391f13ef56091725d5a11229d179c99c9ca329f25255c912329c8869f8bc1c7aa7247c94bd636a31194388911739a0941475214644391b49ce62ead0c59489d9358fce61a14e858c821e33357ab05660f707090a328b438533d5033dab58eb127a4f6525c8b95f8952848dbd48b9625391722f2d5dce45fae5461224fae453858ace2f390a15f9768b8bb4e54f29838a127c4390d3d62eb310d3d67294a9d8214e9513986a6c17c8396a5298a1b0727247e6a45e6294bd43b8bb4d87b2ee0ec72524a65e8dafd32bd))))
(br 95
(br 134
(k 8 14 0x20cb999c1c5053224428d13a396489ab49da06891164893e27ca3aaa8b3aae60a13f3304cd16b92655b271323ad1e22146a7237378eadc88827d33115390544453a660e224a1214ad12d3b92d45a0e22c7a9de36999bb0c618f216ab7294c34489f0b54fc457244488aac7b1599693f4b6230714281a5b371024f8ee12b0725c772783ba6e5cd6522224b9a0c7d32f30592dc9120cb28f29f91fa8bcc8d8a5445061e53ea70b29d4c83f4b7aaa44519fa4d62228c276968383a7c1ecb7998a8c4453bf506504a751d1c276664cbcd72bd)
(br 122
(k 7 11 0x9ac1c9484cc9d194a606b709f25e8394e999a84ccdd2f81b0c30d662dc4de52fd1054a546595322b49b1324a51661a8ceb2f818ab27d113f4ad63b244d453c45724bc2dca73091b4ecc43f52fb291f46d4e4bd1b4ecd450d1f23f354ec45321f42267588a2c4d531b2a65922644c96a912664cb2652bd)
(k 8 14 0xa794a9412d569fa88b244b5324b5119fbcd8e49c4c89979c7e422dc13b472dcf398a64c90fd4464e444889e7419f888c9c79c7e42b95ec4c4458630c4492a59d1f1e7115ca7e6a1314a52d44666ab09994a22f325a1732d99b258e18e4593eb91731109f79c7ca116e5293ea714a4c869648b9638992e434add163245c9a53e0f35560a9918e4fa95422e464cf6233311234a2229d42c3908c909194894a553264cc494a844e896899989436527e6620c9f53ae57b0720628699ae89b887a1c0ca1b1c81a9c2266ab552852c842b445d76862d4a78785ad366f035b883a7c52acc14e9f9ac449bc0d8719)))
(br 131
(br 79
(k 7 10 0x20c61a841bd8641a9c2392e0be539cc50a22f3638ab222a710a86a0d86ad2260f528537333994543490c1447d77352665ac45e61dcb551906b925a294bd3252a2c49aa0a770c9309fc58a0a6f5c84a99d6a618b12f437adc45d62828165191d99d562743c9128ccfd068513558931829395eb054eb3)
(br 99
(k 8 14 0x56a2c9b18a1227f97d5aab1925d8c9162c52e56a5385e8c55b956911fe3fd2e3fd56bb05da5c9b5cb2666530f564845c992fcfd6e16e7f5d84887f56adc5caf5162b4989421bd8b3f55c4c58853a9442ac58a172b117262adc47d8aab9c8ab5d88293288adc2dcab47d112f94eb1222ff56890ab44ca428bae592730912b5560cea7588915b9514fc10b31554f53fc5d92b305ea2c569fc2858aab04a942ab628469929518aa5285666f9f88b2b4c597bcc4dd66156ff1fe3fc8b5597d5a2ac44867429226f3fd4ec3)
(k 8 14 0x5eacc8697a1725ecbd1f8b83fd16ad116b94340ee995caf423eb1628b12f4c95cc5da622e7fb15863d422351648b12f44d4953d6a2256aac98bc7c4d586ff59a5c444c33b888a2d721dd8a13f1fcef2d25ab90a3378950de8b1e6619dc458c33bcbe5ac50c54092a15a9932495988c525652f58b8619628282644c97e0a77569055c869c15ea2e6233f8684b53d649e61371722cea22e591330d3fae57a3249690d5e9297a9fc379fec359adc10d37ac4a5598105339bd66c350859adc4c88359b0dea186b30c34393217d570d88939156bb1325c8fe835e93526b470678bce42ab294e566bd8f82c6429aa524853588acc5caf5fea7)))
(br 122
(k 8 12 0x45c8dacc8d83caaf5b2631b3f62e898b3054573357ec5e3e9f186133313f51b4f87e98288c347e982a3cd4519823f4c126576bd8f8c126a8da22b10c159b0c4e58247e22bd87a9c26f298193123303878c940d2f2630f8b90d25a9485693e5ed565f1789834e1b2717a4461a44d378bcfc2f6630f539130d34fa9c2534d3f95a4c59223289cb5314fc5c45c9511a5ea9e630f59adc898a78f853af42f54e589d44a4b18faec53a269f1172525ac7d3622f1f59b25fa14ec311f5991153ac44fd664bc9f8988baae3ec956812a6f9f84fa6e5f1322e30c6f9facd6ec7)
(k 8 14 0xbd12d4153f17027cd6bd111b0ace7e97813f5582af41665e1ac379dd3f2d8badc5684fab511242fd649113f57a4cd172646f4bc45cd69f5b8829bc9f79b1c538ad136bd13ef3638ad0ada09327722e3ba7c8ba6c4155a3a93ea75b8c305585f58ab461adc244d23c97244962f39fb1c53879a74b11e66f5b8b73f45ebccfe1731b26a5665af32ae96c4d3f17157609fa564b9798ad6391b28c44b0442946195825caf54f1f59c34162b30b358a9e1e0858795a60acdfe638c745c5361f03087d3606a7093568ad7f82154f2987acd6e0de565621664e66e931de0ab715a5b9e6c78684288bac5054992d97adc5688524d6e79a5ec78992912953a9425c519fa60a9d6614ead63ac63ec5)))))
(br 98
(br 130
(br 97
(k 8 12 0x43c1375ba2566ff2065fa1e112b78bbd44d6b29c8f5284cb9084ad4ecb59c1c5f8a19c808b50ce51f07142bf34822c779b966b70ad99afc56deb0744c342dcfd41d222b3073f4cb958fd41cb75d8cb23cb72c4d39c82dc6d1dd123cd2ca4a72ac96414e8b9fe9234e72b1568244a19c92f28ccb0ef072dd1321107ac92f3f69317ad9071465ba0e14f2b41cf228c81a951214f2b1dcbf41d43250a52c4a195bf422546588a750ce652ef)
(br 88
(k 8 12 0xb712ba4a52d7024e27175b8b5272a4c5dae8112145c4e62f13065ce64f0d24265c1d6e8b2261ea6f879fe838f541c839eb0f3fd4e20e8915b0d22683ce62eb31e665895bcc32e4e8bce61a3cc4e5fa1167f23de72b0cb9c92fa4ab626226b712697b2dea0698b8a132e673914f2983b1c48ed20fd499ea65a2465ae6822b45b8a322d96fd14e32e9a7eae64213324d127aadc95b2c4be4253a2e2dccb34e66ada48a10a397a465bb2c4364e112b71a6ad8b8cb4ce5689a4e7218e6596f330fd6392324d964e56e8b0c1959ea83a9e52ef)
(br 91
(br 70
(k 7 11 0x7a9970710f7a83d54e92c3e42b30b33b89cc4d262e5eb171ea3d4cb838cb3d626c71297a8449eb29898cb2ccb909fa1e979e4979653644ca64b032462673121e89d05254488b127174cc98a9d7228c48deaa79c8931ea6f0f24e4b28b1263ca9e52ef)
(k 8 11 0xcb24e1a7916624dde891722b4f224c26cdef51decb449743bcf24490d44cef96a94639de1176b9dccb3bcf232cef2b477aec65926d744a044eac222e86a74ee584cb0ef489dcf55c914498892e5ea2b5964cc89bd4292816ba26938b894afc9b13acb25251d1622c9326d0313819070ad26dea49c4c113a49e55acb6382b68e8b146a3bd4999034cd165d891225467712e4cd3acb2269377cbc24cf56ba0e41d2f6589fc9c939079c8cb2fe8e44dae8b051afe8e999de1a15acb0cb99c1d8e21a9b50c1e48956b2c5396a92b5c9f92d4a6be2d46f97c4e0648c9cc4d410f224d132509389a46a713a3790351c934594f290449dd4a112bb4e896a44891967956ccdde7b))
(k 7 11 0x2828ba4a8912328f25979333d8d34914e92ca4494a794c1c2fc86b1e662ccd714940cb334afc2fc793d91ac792bcc638ad29e1e1a57e1665f94f0f7a82cd4f0f24ea3afc569e6c78993f49c89b1c43cf25c8f3494d30d14643d5a1034147c5dae1ec4ecf33fd8e4e62e8d0c7434f25c93340a2ef507b29e1a8b98ea114e6393311f2586847d64538a73f91f398b9a60eab))))
(br 121
(k 8 13 0x86a0e6920e7b13ac322e638d717261c1e6a8d0ff40c6bc5e3e8988b98245d428d07fb1d0345d1a3da060e20489892c0d17839a48b805940d355183c96068d5b8b3047a85024948132d66204b7102bf81c1d87292268682fcd781c7d0717e3dc366607723e1b5914947ca41ff1f41d1394a343f5af2f8b86b98e5f8f634d242fcf21ed1220eb335c35e92bf34cd423e8d4be2e41c839a56614307638458911ec6b37c1c5fb5e0729929391359bca411e35ca607252b220f2d5b844cd57f0d61a9463a2e47cd741c45dfe83acc839af0320ec79488bacd0344c16e5912946a062f0796917059d252d8badc1134140b5c50656524b99188f8bb1e1ab1)
(br 127
(br 88
(k 7 10 0xfb41e2e2831f15b175991f1730763cb45688dbec6396665c1c9ea6a7ebbd1246ccb41cfd5cc848187ea45666383f54eb3958894f43f5872b7783be7a11730d6685aaa4429d66554cb61cae0f2914e1fa911fa8308f29d8229d97355986594efd4d58f19)
(k 8 12 0x16e559032516e2dd73211827d8879765fa064a8c8bb83859ab719107599568161cd420cee1a57e2363218ebb8390f16a2354f1922e5dc1c29d76ef5b88f156770a765c0c6590610b0711b4853553b2d22b31fa3f62e2eca728ca183bbd8729046ddf2d3f48fa43254d51211b28f4d8b9f65063f2d1fb211664d62e63917778408d2bf15b418fc96920697e90360a9d170ee40d7f2511b5f86197efd3068e2fd760677e982a71177eb0e56ef18630cce554b2a9aaac9522285770794881a9c59a0c4194ebb16e4798f5b18630e2e608a33063f35091598bb19d8e12a8d8b881c94fd3054e4acb361ca632a5))
(k 7 11 0x21a3f4f515b48c3494c3d660fea50feb17dadc434ee0fe47a944356e7eac566a7139538979781568142ca486902b116a4ba564b6721dc4cd5b55a05773547c1c7a89cc1e6a25a839fa86d645ba1e869fb49529074349cbf562142a528cb71422dca319cbb7a9472250a0ce58902a19cc1c6992b50a927abf652ef))))
(br 88
(br 122
(br 130
(k 8 16 0x20e293079ac5c41d6641c0fb112571b26b078bacc83b2d3e44cb324ead13ecb638b526427e362ce0f176b890a34839073062e8dcd42cd722cd828d99727539170d71312735ae46493244b5c13e97ae4894590d40d32cb14137916b3113939499191649d66a75b94922f350c132e4e97d045390732d0a45ca756883aecb713a2b48345b2d332177d1c4794e1968b2f40fe8365a7e0e23d1313526aa8a93114790b072263264ead12649d3ecb6382164307123a492f90ab48b986c105693e8b13e9d90b2ddf3319653a06598b72f461ace0e25ecb10b0725711638b331dae0c38388365a1435d6e20d072dcd765a65df29)
(k 8 14 0xef0409fa5f83847b1cb75690f598c753890c1c4794e4355b3316e4adfb2977859bbc7796623d8eb90c72de26146d726c8facc51d1f59ae60f2d0a4a2c41d1347a056e15651c1dae44d1b11e3fa2677c1c17eb647ddefd59ca59209b5da644d94ec11425989f53972fd099838a70ef61976a1256b37eca57b1717a45cc359861acc45cc359a3e0e43c1fe561fc8d8f88fcd52787af54e11e89c5c5cc7d0728e8fab65382166a93d1c5e93f4d9fa8ca6b1f8bacc5383ccce0ecb4f9490833ecd426c919f6931723e9384d8ff498bacdae0f6a723e3ecf6b904ccf3274fa5ecb133a48fb41847a3f17598fb1667d9514786324e3f175c95d07f99d255ac922e23e0e97b0d8e18632c974c8c764835a2cfb5c9270ea4cc8c93a7e8b5393f1132930d8b8652354f2759d1c5ca5e2e6433d0a735e2e638649af1759ca56f11))
(br 134
(br 121
(k 7 10 0x991378bd644d96e699868bd2441d164ad0743d861115bd1c529367ec7e2eb3026e23338393327b0f5b8458a8ab5327f16f0763b2c4f98e20f3310b175bae499a2e415322d42d623330993a94a5ac7d362671126447912b55b88fc5c3e9498ba7da6d7)
(br 130
(k 8 13 0x1233f92347c45af170b34b62f0704453f1759996638cb8392b45c3793f276b856b1c45d5a6091751acc51a2693844ea2ad88b5c14f27638a7265aecb14e2925cace2f073f84c86f44b5c4cb2c293173290352437a2d12b320e1323ca7c2ca2d5a2cc9340d12a716622c16d16a7568a783ae56e14e8bce41464591744d27395b98289282a491314f2714931927179cab490c1ddf4700b68b9ba2653ab49b5b834e729f24e5bb1d9634c93a84544d39c84badcd3a4c441e4834fb2c5584db2d3e32d6eb9838292b7a1ab426cad49d822b4cb69ce42b469ce62e90c1ddf33)
(k 8 12 0x14f0f18e5bacc43d6ecb19632c32af672ef11e5694e2dd0759949778b30fd599732b11f9c9824ca6c539665c859c7eb3075ec5c2d59659827d97330f232a9d5a16699cfc2dd6629d962e47f958b756d1d8e2b4a72e44acada3ace2e29c569722b54753adc8b8a72e43c8a732ab56e7f0ad3196e8f24e4d85c9973345d6e9f838a72643c8b632a1422e9f2cd4ea505b4fad5ae29c1d4654fb2c6393e53ae63f11)))
(br 140
(k 8 11 0x4fae4d719613d6ba7d4e43cd75c86591f4556c0c5c996c7129539f68bacc88996444fb6390745c29e2294c3d661fb291fa3ecfd5095721eb76593381c75dec318e4f4526aa525065dca48bcd56623ec723a20e8dc7e6ab37d89ea6aa708f29e0650e528b2524a56e439351232953acc9a91d4f535539329f11d4d63e57652c7658cb236839973525e608b38d99619745059c5c99b19a7398ec7c9a8bba288d8baa120e8dacccbaaca5deff)
(br 92
(br 130
(k 8 11 0x3ccb313265a7c14193a7dae49d8eaa8b722ed3a4c4c5b99622d3511653c8422d6e65d251252429e922de8721568c727ca712619d16cb95bbc7792b0d32ce9234ef3215392d166272b3778d729c37acc8b69837acd6f498bc1c11f1727d6e2dd8e32c9ac444297a27d97210a7698854856e5e8b7638b74fd260e41d414e49796e15ad3126b78b8cb91d242b507639a640c40e8635a156e24c6f2dc4593a9f65c85df33)
(k 8 12 0xfd3ec23e5ed55217e907968fb1defd17a4283793ebdb6c1e6b17226839faf3059a9e0e236839d5de20f391df3d7e85ebecb2c1e5a2366591f4cd177ebbc1669729e36fb242177217d86988559d262f079abfc41cd740e7a2dcbd1f6fd0a7839af3d4285b98e8bc4c2f6662dc8fb4c99a3f6d8bc1e8a256d71ae0ff59a5ca735cc795936fb0ab18eff11e6b9969f998ab17a63966ff7d859916ab11e6327c7f93e27cd723e6615631b4e3f6d8bc1e6b11))
(br 86
(k 8 15 0xa702cc160659adc1fe5e4153ec704f98ea7265ff1f047de72d4760627b1f14e64a962229c8b9fc4f94953b4c3f89fd26825262f1382b5c27b33908a4cb461850a2ca718ec3b2c85fe4840c94da3c478fe458e6b716e9f1a6a3a4cb62e1a71f0f21650f33242819034854e34d8630d933d889332671728e4cd9721069c845b8429fda717a389b045a5e2265adc2152145b4e674982c1c8b881adc81b1c45d035b91f63b263a2cc9ec0cc7192a5888c718e2ccc7aac745b88332cd32dd673d7fbec8b90345caa91fa2830d0ac90c9428eb659ebfe424ec45c0c5bbecc328a4cbfc265fe2428522f1f64d547d8cb40d86272757fcf63a1e48ea8290a6424daea1a9ca089332cc990d5487a424854e07f3192645ce62f490cb909230a724da7170639f543648d3448c31170332cb321a4cce0aef)
(k 8 13 0x11b7f93513e853ce0eb309f799031659c9fa42acc83a7dfecb10379b5c658cb81823a855b9830f41cfd6491d23a28e3e2d5973910746ccb20e8da9e4229c64ace52850851d6ca5a9299abf5feef14727e0a7f8a49072951c7ea9d8620b5134c544d396a0a7e8d394d562e093a7e0a2d5e6c71e623a49cfd4fa9c2f5fa81ad5ff1f1867988d09f9ec9cd3252fd7f85e98f2924e7ec854982c1d962227fcf5f60d38bd545acf449d8e90a2e4ad1722e9ba4c15ae1ff2120e7e90720f557fca4619fa265297fc7428f079090745d139c895cbc95b2c6590e7f84e5172161c1e521173908599887b0e530725241d4748e66cba4c15dea1))))))
(br 93
(br 121
(k 8 13 0xbf4c93582b1c5ba4627cc797bfc40d6f0f0a0a3a9aafe065e88725d3f1f16e24aa5324a3c857e064d257efd2a33f639253f62f13017244d6d3eb38b84facc4f8795bb2e1e0a5449965ca7e3e135a3c3c8e8449325ccd499860d5e6afd4fc7d7f0d065c0e5a2e66a2e49d4b45ccfe4211f9aa7e1a2943cc4488a6418e9927d2ecb08f5588fcd53eb922209f4dcb6420f64fc461a24227e22954345591f4853eb99aafe6605ca344d5729f88c7c81967295a9216188d2a29f13288ab415b88a7e6ab98b8992349f11a2225ccfd3e3241fd1a97b1c52a229fa58b9558b325ec72663265f032229f5fd446189f43d96b710f52d1a52d3e31c990eeab10347ca8a971146a7d7231c87a7d96166691967b19681cbc4c912265729f5fcd64b07)
(br 127
(br 119
(k 7 14 0x4a483192bf13382841b0e52a132c9e92f24a56996c72de5a4953a186ad32c569922b5865bd245b88926459b268f2582933132949054a586a132e0f211474c831e8e994a4196fb4cab6aa257291f6818c750cce4a2dc5696f0332c9caf67b1d107aa8a520f05187292e43f60a52a24ada48fb126599bd2992c5c7e889112994a64a4755a4a5494f57a264fd305931f23e2544a9661ec9930542a530e5319)
(k 8 13 0x10331c1ec3db1e569790331cb39492f8fa9429d420f238a9e7a25f0331c63c656ecb13345c1a63e50a94b73252a3f519146b9186a132d3e192830e25697250cccc3638835e86394e6911a11e5fc94d2c908d53af48b89aafe4a9f59c1c5589564864cf4222875991f4462e20e9932d8f254682fd3265b1cb3088af6929520e146a52664a65a245fae66a24a9ea548b98ead5b855cd51d2cc9aa3a4745b9968d18699a8b1e32fb))
(br 100
(br 119
(k 7 12 0x10f3ed2ab73f44c92a2de1e2526718e992de07251325a9863e89d20e0ce59a7c93a396e899284cc95ea12699243335cc14838b726a82b05074489347c13ec123e8f44a0eb3929070935ba528fc952a11f33bf572264b7266a5c1c33bf4379364ab05eb17)
(k 8 12 0x8f91efd1114953e24a8d125a8a7e2f071364bdfa1562ad2b117d83ec7dcf49d87d96735a3c952b1183afc5f820b2597bf58e24afd8b88bb1df631cab0999296a9f1254cd3f0511f4d92e559031a47e9dd3f1783ae413e2ac9f63c463e13e5ba6c59c149288f25e5626a9f8fc461e18eab2dc51d3592a7cc316e4ac2ce7f2526b334f987118385451f110fe4793f0713efd05baf4c7a088f91ec725292a62b7469113f4c1141929827ea231f1634ccafc4d1e4c4952256e60d453e9b1294d44fd451e2a28f88847a349f8385453544a7d822564d63e9f7eace2ef5))
(br 97
(k 8 11 0x53c3c31d1e26ac109f4cbf44fa1f11086a64893f93f5b53c5c1194c88f5095b516385ea9c1eabd53c461e07ac451ec71112c8819ea88a3d8ead1461dd6e1327f0f513246c458e8fa8a9e2efb20a18f434662226afb063bd66a8f0994696e2266a9f26a5bc1451e1e46438cd67e234b77ac454e29c5ba3ca54141e56e11f5163c455b0713f51d125e8c75684a68e7724a5297a4ca9c819fac75085b982a718ead41c525127a852a9c95b1c52c1d432982860a1abd107469124d441e6b474cbd4a48829de5a266997aab423e6611a4c94aa71028f94a862eef)
(br 94
(k 8 12 0x13e27e7b1f21e6392f5bbec2d4a73ee7a27d430709f8381e5969f8fc342acb727e0e0a73ccf61e2641c58e2ad4e8d09d4ca7e3ef5053a861e0b765c3e1a13f0d2860e23a4766624e52a11133ba0e99c35de0b7538c165c3c4f9295bc1c94bbdeb0508fa7e0e26286a9c7ea85f641cc120e9509b4c905609fa4b60e4e8fd41e52a1099bf430667394d93383c35de1829f1fa6909f3bd827926a27d422dc4aa7d364c498a67792754e9907f8390709953c7dfa5b8fd77ca5eb17)
(k 8 13 0x11321ef521ebf08d3f62ed718e2e51314e50973334f88f17253a7e2f070539e4f62d48f9790d21e8ba5424b418ba1e45c3cc0e5ead7d87da542b5f6465258792f83c0c3ee0ec70994fc35962d41335181c942641dd4a7981ab48b91e264a513238ad67f0d2923ed219e887c0c4dc5e4a23c3c9333f86a55ae4fd0d31c4ca53177a89b0b2d713a4cb2c1ec8d5060640c5a9de1a41c0994ecbe4b0365925132868cb92a7499a1a13acb13b3392c85de89079224999791363913125a8c0dae0cb99a5ec78391741c89a4681a0f3f43e1a1ec4ca4c26489968a49653a4bc899ed1d3cccddead077ca5223bc9f4c846c0c368f61b52146bbc37923539329f44bd60ab7))))))
(br 83
(br 127
(k 8 13 0xa1c0d1118e2acb730e0729063aae3a4fc7c5b91a23446922b3087cde06b7949032cc59b0c88a6a9f08e96487a3a9581846922b361ca63213f3d0ce4fa3aa18fb2c11f569cd8e47c5720d6615ac714351d1ab3559552231714994acd6e41455c4488a3e509cc8284cc7e6a264b9286228314a88a0ab34f91132ca10ab8888d1428311a9194acc23652c7619391669f4f427e923f672556524a67aa111f9aa7ab95ec1c5c9325289930c31c8dace3ea59a8b3284cb056b1d571f8e85252555b1c4656631cb355c7c4a8b70b74e51934aad673d8893d2e57afb15a2664a4950531e922928cace3e07b50afc42906b394840ceb1d2429285cd2525829038eccc449034aca56e2842260a4cc948b81a4b29d82d241d63b3d052d249fc0e4a4fd498c860d549fc9408a6752d2543296185bca482a3a30c60d2652a12e57aef)
(br 97
(br 148
(k 7 13 0x24e87b2c41448a1e8d1121bd0f1fa6750a956613d469faa15ec1c81a92304fd41c2449992c14fa1272515792a93050a5a4c1c43d1d92c0d1214ac10a319d1a4c94b2540c465498bbf4a29a652c1c525fa43c5297f3f9292b6089ca1e6f2960f0550bbc4acd32dc41c460e2570724739778992f4ef0ef838997e9d62ef5)
(k 8 12 0x444494fd2de4e2b4992de0a2444ea66230d013abf4cc3486a4b1102757e9986c164ecb063ab49f8bbd45297a9a863a3cbf09d86a4a4696e4950d4d6329f88841af4c711a7e96e9f82c1c2f61a1127924a9d81846423e6af53c9196091969bf44366b078b84c899b286d2925944cfc568ad3d51e2160ed32564f8595b89f0e6379660e1655a9d1073d4894f892a1a893d6721eb179585956b060aef21a1967581843596819d61e21a819d5de5e823d664696e4f9a49aaf4435354fd3f190f5465664653e5ec3e233d))
(br 94
(k 8 13 0x16441cfb3d9e448e3e47d073ca7c41cfd4fa84508fb13ecb8f8b70f250a7e0f3d13d9f97e4f9f626a9f8389f8fae43d96e1ee0e31cb79f82e4f65bd1d7e0a48b7a89e49d5fc9c4d4b799c1d3e2ac751571d07f3f68e32e469f8fc342de7e5f8a3aad238f8b91e51f87891adc87a463047b939233063e792653ef51ea2dd7e838b77781724cc457e2fd6f0d3d4ef2a60b30d2e53b074f9071238797e839dea10ce3c932f594c147e8b777894ce43f5669f8389b16683c7e1a1074fadc7e93583c7d721d50f1824ca7deb17)
(k 8 13 0x991a58216934d1c9f88c9e1abf17e8bbd42fe1a2b58e1faa8a842a8d2f50d246c453f07059a860e167077aca47da0e9291328f0724a24b3f8cb5e0641c4f9af198b841eca294954ea444cab42e55a8b8a3aacb2b4e0e475475f9d49f8a50fe479d51626d2ad722e2549d0958ca4449ae4ea2fd329f86857e463aa7c89a06234214a23aa7c9591cfc5693e9293f156434eab990c1c3ed198191b24a7ad1d670f9e90f35c2ce0e4f5ae95166265aef59490327c27e2f131128b93f0722e22c770bf458eead3d8cb8e8992e489197074fc3445c85a4926227472cf2381bbc35e06525de224997aca60ab7))))
(br 143
(br 100
(k 8 13 0x11756bbc45d5a9f045cf34aad5360b579c0c4b5e67e8d331c5d4647434cfd51c5d3ed71231eb174d89aa829b1329f5c89f56b1c4c9f6264a37f8991470379afc2772516a2828792bbc4ee4a8ebedfe1eac108d478d37f89abd53e13ec11f68f77c94545ea8e8f54747acd53efd12524a7adb51a3d437cd53f078b86bad5410ff928b525e8241e6a69125838fd6ba35e6b313e26a92bccff5c856bfdde15a9b22ea314683a7c4fa2eab6b87fc9451bec17335495e70309abcd72bd1113fe4e9f5fa74054622173357ebd62e9f598569637ec5c07756c5dfad3779111faef0b97e84aaccb910a47ad622f563855c9481ab424ab381bcc95879c95666393b4fc445c95a282ad92a2226c4e4898e9554953ead12f90a4a2266ab97e8fd2a3117ac5dae93)
(br 121
(k 8 16 0x8697ab917a8889a823cc13cd44972e49d23a52a262e9f8690d27d250de9288d27d4a8983acc2e51e4b89d5e89d08da0a24888939a69d4cab43c93a4caf44b84ccd5121074ccd53ab94fb2c44666296520debd5c869a7c5c8773fc353211d27e4a5250d5aa948e8b99a9354f8fd5051d05727d73358189f4745c8fe4dd061a9944afc8b91d4448d5992922f0d4e89523a4a64ab32742ab1d8b90d5aa254a22e95a54234b52e5464d9254d51d24a5cd057f030b99a85ccd4d213677a089d0e35126e3b0d4c87d254a1111929518b9e4ad15ac11250fa3acd622b91a61a6ad4c9729d0b98b84ea42b94c9172663a524b91825c9330da0a253ed7)
(k 7 12 0x8396a225f616583941475f68913a8ec6522051d264a89465074f88b869bee828956acc23aad253250c72cc9f929f74909f9aa3b1944afc236228e827e0eb32068e9194fafd3aab09f6590d2e4f563886929142d37ebbc6098ef51fa26d8e3f53eb98b84a542ef13250b2c2ccfb32e6a3ed3588ae5fe17efb196434f55fa644d5117d8fb5087d9333544572ff1425c84fc450759c5d3abd)))
(br 78
(br 153
(br 91
(br 119
(k 7 12 0x2564a5855ac9818bd86c740adaab2642948a19f61dc85569294ab264a2543250aad8ebfc0eec927c910470f6851dd924893f25448992242d2998e9de1a27c649074fcc450d929882ccbeab2113f0d5c840cb3210b2aa8c923c59b4c941850a12f1748c2147764c951e1dc2d8ee8127cc32cd24b48c3a4c355b05)
(k 8 14 0x444818819dd3e27d7b051111165ec1626bf0ff42a228197a24ac908b9092a4fc444465abd2424f97b055c881b24264d65260640e4b111864fa430556c1c13ef3838f341c9f82879c1d7a2b50749493c7427c39afe0ef31725684f95556cbd2792c1606cb12519307888c9192ad15545ae5fe4451d324b95e91d12a5c95a1fe0f1181bec32c9f79839a7e2e47525242486628e85fb25294764af381b5c0eed7172bf17e2fd72bd79879afc55d32d7132cb8e840d95191e492a6427e0ecb079c1eca4fae427e4a51cf3b2830e93650991ad3f2593afe2227c1dd124dcb4c4d32bf093afd074cb2c22d5a3a9e68b9073d8bf197074fae60b0d))
(k 8 13 0xff0b9649562847fae57b07026e0eb925a928fb8e81dd3f2513f4982ab5922149920e60a6c9f5ebbc099479194fab60e1176490d40e3a435491fc83a7c8782ab5dec317a26abd1355ec144850d82a229abcd3e107869729f21a13e43ab60ac377b2c5585ccd53e2e606304b98688b85ccd53f070939de9f56c0d92d712127dea8686927e0e13ecb10d24e77ae53e991561e4b91727aa653f115e8ef4444162649e0e12544e5e1ce0f0577a7c6b8952f41f6229f83aad9232c2664a8d89965c349b9de2b50d32e4e34d3510645bbc939de9f13238af60f0511910649535658cba4c364e12550cac4c88540ab42b64e8ca7c9ab260f116188da22bd0285868b909212925ccd53e27d7b070ad97864ab63a55e3612164a5285284bd83bbdfe35c5ea6a13f359295953535254bd27e43070a54488897a3b9fd322f49f5cc35e6bf))
(k 8 14 0x2ac0d2953cd0f92adc479495bb0c6190745c8bacd6ef50839feb3618ff5e8f51fe43e4a3d586b32f4979234ddfe16647a249587848cbc8cbfd164c84dc47c3e4a893d587035bb2c10397a8f135b8b77f87d2f51917af54c882adcf316ef5a08b314af31e67faac81b2488834c3e921934922c44acc811fe799928ea5606b7928448d35085bace4b070a559c64f561afc16681bd56e2545f96f0364898a4ab322f071255b85bc957f0379b5c28c839288359992167175e9051ea991eb170d77a89128f0f0ee81b251240ca38d7053fcb227e40c7481926c94ac956e23c43d12b7040d131d43d4620a893d56ebf22e43d9640d0f5b9478387f20d82b307aa050a2fe4a2f50560a8586ef))
(k 7 10 0x324ab186a122245dfa47acc44e5e25e47b262e2448bb2566b70c35987aaf58e7f8bd1eac71254aacd6ecb23240d0f92925465fa1eacb22e638a33f58641596a15e87e996bd12745dfa65b0c0898ba16363d5fac95984c8b3489172cd92f526247966891fe43d92955bbbc52844a8d92224c1131257259fbcd6612a7ab24f355879a0a8909b234998bbd479887c9622494f58ba556ed7))))))))))
(br 118
(br 140
(br 84
(br 122
(br 91
(k 7 11 0x88a7cd7131228f1ee4461e126f797bec1be7e0fb3f15369a3d220de445a73f4f8731397d91f5d30d1b87a9c4e5ee27231e568d216d31eec99f91358c245ef2b08f7bb24829f646e4218c931d62339978a4c9455ce492a72a491badc461eb3089a164a5eec943c93a1f119fa42bf1f634c9d87a1613a7dcbc699571142eba49cfb42cd64fe36d7)
(k 8 12 0x43cbf09b29d3e5fb1c87897bdd66246b127cab6b89f24d8e35c35ea646aac2857e0bfa9c151763a7c5f91b63b264a21eb331cd72ac53517235ae21c6b4157e172b523499afc82a0d8e9f21e4ad8e21d3b2ad171074d0f24192e55d25aeb188a3c7b8f76294e25e2ad0b8da4497c844d92e4fd5d157218dac452536418b52348325d1b2ad63116b8d71af2f069a7e5f211ae4fc457e9909fc6e1661a2e4fcd312e30d4f1b8784464e9f24ec91570f5f93b48c49cbd174a49d8589c65e4fc6c46e1e8faadaea3))
(br 136
(k 8 13 0x27e8f0ab9fc745589720cab47ce47b93b0f0f76188ea3d9e33cb727e43d6e9d23e186cf9fc6d4e43c8dbdca711b87adc2c50e4e4f75b8b1559268f59867a9c8f8c367a558efb15611e9f6388f1ec2930547a7d9e3ec9143c8788d4fc9433cea4fc156eb90859dc47a867e0954e8a52843da55573f0f6c78e84a586172b51ee95aecfe1e18f3f25e4f96e619274589f2dcc39fbf413ec79f88f19e5bae4c793c1656bf1ee2fc85b4ea64fd17127530939fc750b55a3617e872ac93638979623bcfc5bd4c33e571b0b18b91d2c67eab0b11fb2f42d0e1631f55b1c0da30d851b4fa848b94627d9e2448d1d556b95a8cf31cb924e2dc8f19e7dae4c79f9ae4ad7)
(br 80
(k 7 11 0x5f9ac5c98a3dc9fb257f050cf7d98a3ddaf1b1275fa167d8d38791d43cc97f8ff33cc918b0f8d9aea31ee3dc53bfd863fc7f9571d1564adfe4fcf747a7c8aa0a359059f949415eec95f89d92197c5454e82b5156c56bbf45590f61843acc54e4a62a0aab16a2ad5382a7c43c3d90ec95f8ff2744a9cd4e4fb0e7e3fcab27e2f07)
(br 143
(k 7 11 0xff1fe5589167bec2428363897699ae5f81ccd385b5c7f8d731c699de16c58da641a6a78d97247490afdfe27e69ce453c6df6a318635d1719e61cfd2231c11e8363b156218b1b90bf42fcd74c90b3fd9247556273354fd860de55c2c9f30c29d86f745c8598630ec33f488c309738906b30c72ace2d70c353b156307)
(br 73
(k 7 9 0xcf1224fa1eb70b7495fe8d8f721e7fadc2c51243cf738a3d661ee8f33c95a1ea4add72fb21e7f88dbfd9e3fd8e21e7fa9d464784fd22cf106c77eb14628fb478b9518479255cbed6e31c5588f4bd8e712e448b15fad7)
(k 8 13 0x5bb5c9f348ff64c943fd2f62a642cdfe3fd464156e49d2f3fc5f9ae30d8b3f1ae62bddfb4111645d2f7d92f45e0a1255b9464cafcc57fc846784750f20cd211e573dd93075990525e7bbf4878b3959513dd92ff5f8b730cff4bc7b90f679fe97afc265fea77d841caeab2dc55bdc4bdee7eb3dae7118e1fea71221fe9fc2ce307598b743d7221e7f89120d8e9911e7fa1eab12f7d8917eb3d8a24a97bec64bfc42d93055f8cf0e248c1c9791b1ad339f91b2ad9efd0834c8b95bc2dae2dc41b1c5b832483589f420d62649c60eb31662c54e1069923d8e67b145bae4958a32de82324b7064c1e7f6120a474c983d44e228cb790afc4196e23ca3172b77d925166712e483838a32dc90946cf7eb5cd33b))))))
(br 99
(br 88
(br 101
(k 8 12 0x3f4f71239c85392739829377ec5c2ce2f0724e20a7dc9cf75b8fd4164648ca99cc37acc35c3cce48a930d72447bce6a69198e2e8f1269183ed66871fa938bc7c6b8871bc2ca3c4591e49ad49aaba837b88b2cc8383847aec48d1e23c7b9bd26d70f7438f73793a11e6bbdd268382cbc1950a24e97a4c57c87330ca53c8cf241cfd25f0541a7c22c9f0de414f64fa9e4629c4592b4e54f5339871091469ac11248d7d1b1f0652265648b15261bc1b6729d9225da356624c57526510e27ea1cae98a991662349daa89962c1506ff)
(k 8 13 0x1ec83a227311f558857fa0c2148f8f91f4fe22c318688bd44462e47cff8d8ff5b85389738906690fa20ca736855e727114e7d9a92d1564bce692858389fc6c5248388a3ca4addeab31fa1ee225b94909c9a69305083106bb324d33583820d3e4fd2f3dc444bd66b77aae47e9ee8593b2ae0e2ae3e23cfb07949a768fbf44b926598fd53bfe560b37dadc8f90b070b2fd8e883a3cb71664793f46d4e8511e53a652224c8fbfc545557f9234ec49cbcff8fbf506c50a639926276830de479724ace241a4e0a3dd0b3d43894eab216b38d824c8725c8f38a9423ce2b515620e5e25e834f89320c5912f48ce34947c1429c7113f50e5e83ae827c93479e692f58885c91e4181ece28fa4c440f6b92cd2e12f49479066926a0deab3889dcd5061069f0e2aba4a160ed7))
(br 100
(k 7 12 0x47c42871468ff214c32dcab488489a52b07067a3e3e1a42ce164156e2cdfe7783ae4485fe82890a6485928691534b662858388547dfabf20e10b0748891126714c8fd20e7ea15661fa4ca2485843cbd1f4d81ee7b97a16774c91f559c56a2743ba649f09f7ea4d72d713e59897a6cab13e49ae44bd2224d1eb38d897a6c122b92565e9facd6ef5)
(br 92
(k 8 16 0x2767a9c4fd1fa889ec1846b9c60a1068f47cd788845d4ed77e91724e8ba3c8bc7c5245da55ee234478a59dc8f6ba760b2f09123e834ebfd96930ff958fb5d853927052d5ae20cbb25e49a16d73091541441e5e679feb59c8bf3ec9312d24d3b32dfe12f491ff5d97a0c969263ecff65aec8b85ac1e5e85b5ea245c969263dcd765d4c3dd96415272f42e6235c498f705071ae83daecdab510623cfb5da56222167f839c2e3e4988fbecff65cd46d48a644d96626df6234fb958cb3ecc5414f51eb5d0c5658977a9b43d99659a5522b70fd1fa4cc7c5bbd44c8f5318994189982b2cc23d483b2d2245ca4a5a1969a792443d86d4d91e41a642650620e6345cf245c8336c9424e91b2cd7b784e8f2cb99c1417f534ac4197f334789798ccfa1a3ef523e1cc834c88f67a56229f)
(k 6 9 0x20a2443da5ebb5ab2ca48b20f67da94b55dafc29e0a2ac91afd4a1975d0f61eea624648cf73dd765f495ab5c398b523e47a0c47aec9f659232171d2a6978fb9194385aec42e4641a7d7e95))))
(br 89
(br 92
(br 91
(k 7 13 0x13f32c49996c50fa2233f46c949f8ea11639cfd1af51fe2c48b824ebe8d9f8931d65f118281d47787cac4e9123acbdea43c8d1d44687dce4ea9162d7443caaa4b3f4688d25cd22ac29cf79fa362222e976588d21e8b88f1163ba367e917a9b432e623d4cb4893925f2b27c3a9270f88a54648ff1270f156f7a0855c95151d497c14e22ac87a5e223240c53944a5c3ec156349)
(k 8 13 0x10735c234ee34a3c51c2c18c6f47bfc35e0e09147d2e25d1e6320e41cf532d1e43d4e6b9be2e20e7ea5c4ecd28f32c4b93b32d1e6f7fac4979fe3fd175391f2932f6b82ee932f08b105a4bde5ed7658f7075888c2b519616397a0dee9d47a4c29d4221e8d3b84bc7cff12647d1ad77e90743c48bdc879fe245ef4123448ac51eab12b0ef2f8ba0e8f888c3cff12f82a1e41956f71fa2ae2317061244ee45d5388c1d1e42cff35c318ee42e23070ea3fcc71f03bc1e5a41cfd8f9257aa2317518978919ac1c2728da8846c1cff96c5d969f))
(br 100
(k 8 12 0x25cff0953ed0e4fbdc27e16d70c2488ff1137abde368f02c6369f8797e13f056b88fa1cbf7fa8c8f8ab4785586b292f77fa857e0ab48c7c55a1455a4c2350e4f9562ad26a16bbf446cff4388fc6cff4b89f0974abfd4610e5daa2952768fa44a4ac51e097469c45191e1868f3fce2913b897a1cc32acff11b4b53938cc421cab3fc559868f3888727d2a912ea0e28f9a8971fe9f047cce7b9c6728fa4ac50a157134943fc9f92c5c35a541eec3398855588710b2d7fd254307125308839ff2d4ece24964224a617a8838fa44cb4ada173b1567da4c9f9174fe4a11b97a7e6d89bd52222a6924c272717f91e2434932a14a4a268dbd56211e484917fa76691fe35a1487a4c43c4493f173dd0b25e5748bd52ab7)
(br 88
(br 127
(k 7 10 0x13b4bc47d4f1b03492642ce692b71461756e10e53cfc8f20d0a12e9120dfac50de4b89f9c50627ea70bb38d25422aea9ce44f9773513e5d89f2ee734942c1c7b93955e2e2454e22c69a456e41c69c5d3e4d5390fd628ca9127c3f4f746cac1567695890ced2b32aed0ecb)
(k 8 13 0x1954229c6542c1c47d4e415aecb27e7e8cb25e0e12f33a7e658287387adc48a768584ba460e12f2b7b865a7e9107a97e5f2b5b89710ea72e2aea42b78784badccb26b074f93732c9fcec42a7c7aa0ab710b0b6bc6c8d9352160e24c6f6b820dea83a14cb4f87aa0a37cbc698df3f10a3ea7c3d4e6428fa484e30f5ba744e63e879ae27c8994f0f27ed78d84298b1f7e86b94e4fa844e4d78f89da1c38a5ca78789aa927d1953e8583aac416ba272fba48fd8f8a72dc2de265be9253bd61e04bd36a6b712e18d0620d0e3d4cb5260b2f13943cfa38aadee20b4920a1071f4ee6a1066321d3b41692692760e339a48ab20d1b4b50f10653ce66a858382160f3f25f0f3f5390ab2c6912ed2b25e88c3c629053154e3159739228839a482c4482b2c3de2265bd4b3531fa1228583cde2e8f))
(k 8 13 0x30c9f13f7b844def3f6b8a74a61eab0c33fe562ac1875f53a1e1e50c53cfd3e20a9f42daf1b22e7b89f30c5d93eff2ad7e46c932a69f1497ba368fa2eab6bbf497a1629dfe555252544aa741c63aa7558714942450e95091388ff10eb89650a0de854aa9d8624a5390b8d8bb29dfe854f8ff1aeab27e2e3fc8eaac7fa7c156a99fe634291d43ce2c3a4c1ca311f1ef2f4381769797bdc4166e4eb5d263dc4b92b53c7d8620ad741d3e122c310695a1c20e53a163669a7dfecb))))
(br 79
(br 92
(k 8 14 0x24667c94992dc25e4bd42991368fc459e658c907347c3c975bbd42d6be29a65c7e461318fafc8f926d797bf433cb7939ae3d4fd2ddee444b7222cf3dc32f06d7ae92f22ad71424bd3254dfa5bbde930516e7ea5a8f9421068f2851f65bfc88850946292f547c9429299bd51f110ce479eefd899114c426d32a123e0e2844fd337ac444bca1445ea99222fd67883cb4469256492e9304ea364a524a5a349782c4444d1ef55b851a4b07122508ab88bf424b3f4e56388850a2e93056b925254970a145c144ce0a9d11199bd5971719e8b91b6b9fe45d0f46dea4b51f19e47a3e58bd53244c3fcee7aa3ebf35d461dc28daf1f8380f2b18bc148bbfc25c836bc1d9735)
(k 8 12 0x32c4eafc12e6994eb78d8b514e9d2ae2ef51765590f45d6e3d51b23683a16829eab70429f53a4c89b10a7a9f522ab6b84e88547dfe9a9ea611561f52d47dff215fb2446d6e46d4e44447d3290a2f0b10a2dd2fa488346cab88c1447c2acfa41a166b07149479065b899aae220e6a78dbd5ae24e8bc149a8ca69c6c829ea9d126378ca4189a9648bc7da6ff65ac42ee4a888bb8b9175584fd4ec38d8cf29c7b99e539a75322634d4f1b0f788a0e20b5348636b124a6787aa648558aadae4bc8fbf491bdc939ae7e9ef5311f7eaac8f8d34c9250c661a3efd95bfd7e4151720f1b031b0e4e30d4e186a79081e646bb8bbfd96a1))
(br 74
(k 8 13 0x2dc7d90f1f647c5d76a732c2a6b0ad4b747afc14ec332dfe11b53b0cbf878cf1f65f996ff5d87db3cc5049ad63acb19e47aee2e31411f111fe265f71b5ab3c4bdee7fb2c498977f99ebb1297e99629e1e11efb678a8a9a8f10a47b1453b2dfec325e4399e7f88f8439651efd0a765bfd86bf95a845d85dbdccf22eb77a8b70fb3fd463ec7dbfd6f215fb2425dfe28497142ff6592f142ff5f84bbd44954288a3c2d4a17a89b24ca17ba659e3ec7b1ef1325e631fecb13a9321e32cf70f29397a6d6e28c8f1424c91a4bb2c1422865e932ac98a2297a6d32143253f48fc451ecf0f512ecb488859f6931f6cb98897a1e9b88ade2eb9)
(k 8 12 0xd70a309b3991e4153ab709147aadaec919e4789791e7fb2c47831a3d32d733d6a1fa4958ad755a844ad2f4dc479fea73156e2743789b8b5a99656e8f2a6959221a6b70b2711468f9cbfd96b11fe33a56489265892e23d0b192545314465e9b19211e7dbd4cb489bc889967a837a458ab15b93716e88cac3f51a9792f49448bf539a9bed9e1563f51167ddc65cd441d561a56e4cc41526a1659bdaeb919e0cb61bfd7e33c9f99eab156bf6b86292f65adc3ec53a8596ff58844d0b4153a19ea155b5c7f90b1f6ff0428d28992add3a5590506b7fbf4559ff2550afd9321))))))
(br 92
(br 136
(br 122
(k 8 15 0xe641b04a3105a3a1e7b3cc414879e68d5fadc43c9f21e82ade5e1ee9308d82879a3497a3e79c2e1e9f1434f51b4961eb79facca08a925f398285f9ac0471ad7e7b32d3f433ecf22dc82a469f43c4593624e6b1643da84794f8f72747987afea613e53c2c0f7054fb3cb70832467b878549ede6264a928451c6b3d9e53ebf9faf44b846a4d4e13fa6a929cc1c59c3d3e25c87c9c9b09cc14fb3daf429a9cc9e0a87a7d9e27eb32a459a5c2351e235670f0fe67a5e87bed6f2b23e5399e1622cd3f4cd3f4d04fd9e2745256a2d260a256235969f33e4611f2b25e2ad5227a8f4696eb38782ed26469568f25e9729c26e5ecf25628a46c3e5eb77dc5c23e568f91f256f34f8a1b3e963cc79a7d7e1672f24f2512f49d334f8f35bc1c1e6cf359270e679a5c9fa4e834789fa4c4e53f46add672b828b713f3db3df6c7)
(br 125
(k 8 13 0xbb35cc726cb6a921fc8f35e2ab1095a1ebd5f9ae08d2d465b097f3f639ec2571f43d4e13687accbb7b8bd45c8ba5f2b6ba4c8789fa3eb37b823c929fe7e8face0e07b5ed1d7e0f658af5ae1368d04dd262ab18baac95863d0c53bf424e56a93482fe065e9c4fd2a444e2e9b97897a7ebd40ca193654cac418ca4cc834d92b9fb1cf6cf15383a2e41ccf4bc96859c1c9b2fe622cc9b979d68e25e4bd498ba6c57d8e146599fe2f079c92f45dae4bd4922e81aa72587897a4c1ec4b9366367831afd5f8384dc0cb3236a5a4e5f650499e41e562468b3839febe67a1e24c3aa0ab397ce656b7)
(br 131
(br 130
(k 8 15 0x7f23c97b6ac40fec72fd7a7b17a256b324ec758bcc2c57a43d3f59a2eab17a4fc599314948b71196478ee1cd662ccfe8146843d4bb69390f2509974d58ebf2b07f58d13afc5cbd0f73b8e6338feb34d8adacb2f3cc2fcab0aa7b219465c4bd31d4e4e4ac99a5f49495529f01fe57619683aa7c4fc9f8b98e0ef3f59a36e24ad255483f98c2c64e98cf29f13a7b5e87b09f5f9567d07b27cb13e994751ae3a9622f4f64cd454f9e692b7)
(k 8 13 0x9faf4bb0319e492cfe8e49ee29f081c56622068d2864af317a798731ec4ba8ea998cf34f83f98c23552735bcac20d1f63956264753cc398f641b1c50a62bb2cd3eb52163d96e40d5645457cc625e2e55994750ab928eb714f8c745d0b2062c62eab0552d5322fcea55859a349b8ba169f4090b216ab2565592b5fadc55883638bf0c75f9595f2ae0626d5b8ba7d2a0feab216bf0bf2cd36938975b8ab20e169f5ecb45e8bf2cde6162a9af446acc9695392c0d560f2bd3cc3dd3f54d3439a7427606bb13623cf346acd3e4943daf52b136286793d8969c49d39c0c4b52e12b3d28f2546acd6f0f))
(br 107
(k 8 13 0xab24b0b26693a7e47c2d8f72b5a93331d2b0388d6a992cfd7ef318e1255eafe172d17e5e98e31d2722e6385b15c6b4fa34959513dc4aac215e4b3f5faa5e60f6bf85c8c42e4b0f2c25f8c7918832fd532a6c7938778b897a9298cfc9fa92bd45e2643c63c9d6113263afe4a24c9fbcc479396586b79a7c7999e27e7f4fd0c798cf4987b05fd4cb25898cafa4cf34fc9c3d8f34c92f49853533314e425cfa408f33cd253efd10f5995f4f83cc33afa7cf25fade5705)
(k 8 13 0x7992f13f2782b1c4bc95a5e8ba7cf2b73dc81882a7e4e7b9e6bf093638fd31e4617af35fc7c3f6463f4b35a89b11a7e8674db2cb38284fc151f538ab3cc2471747aec4d9414b5669f7b92b1ee4fde6ab0af9e4af994974f83c8a49e44ae9265af92e9f8b89797c156e13ef709b4f9fa27de72312d8194b7e9e6b51fa4d85b9de061ed7a25679d255225727106799313bbf41e677a4aa48ba6d3f056791f20c3aa4a5260a9f03b95e4af30f73a8418f73f3f45bbdc4fcfb054f8f71063dcfde6bd1051664e0861d4792dc9cab33d770328e2dd0320afd979530f631adc318f6cf93cad7f13)))))
(br 152
(br 131
(br 94
(k 8 12 0x4fd22b7284a2a6a3f427cc69d0b1a55fa798a89f35cf39289fbce6ebf02ac9f3ca7f69928b72fc85a5e4fd2c9c8fe266ca1bcb79793f5f8ab2435e5e5b94745c5fade2a2a6d70f6b74bdfafb22e125a39ed6e45d3e4fe172d1564fc79afcf60d737c5d6235c9fafc27479244c63d916b70bf3d8c92456e7f978b716f2f4fc9f87ba9afe1622437a6432dfa792c6494834e899859844b86f1febe91136858993f879174657ea853f05)
(k 8 13 0x9f31c4b55664acc5593e166ab9b84fcc727e97256490b27d1722eab9682367eab292b71e6859495bb1c9791a4fd2d85c5c85a2e1477ea06929f829dc22b2f03197e998ad7cf313646a4e2a763535fb054f845562468def314e3faac8298279a7d662c4bb14659b5c234c56baac2ce5a82a7e2ea117e3cd8e12f2f18e4ba362e0832760ac758863966fb0f36389759c1496afd6e495154d49595f8bcb4226674d96e7e94b55d159a94754cfe1672b25e79cd5175d95345e67054fb2c63a2e79879a3c79afd563cc47a5efb08d79afc2fc7f8a87f92b256e1152d4c94ccbcf34b53f03))
(br 125
(k 7 11 0x2dcfd0ab7b88dcbd6eb3064a0b2f5f90532c97bf5ae454539aefd67867c4c67cdc5fc9caea372f5baf43f4cb8290546cfd67851ea695c556ec718e31cc14bc53bf59e4dd2728e545932f5bc0c24a8f304b74d91b08f4dc94cb468b732d1b588b333cb735d2b19e5ba6e5f17)
(br 107
(k 8 11 0x3ce57150ee2f57e2fd1779864c5d6f0b196524b732c91a665625f2b25a3cca4ade7f1342d6612f49a4699095c5526f3256cb63897a252b28496a727725e079a6a732b4fb2e2e13f3542cafc9c4e6be1233fa253ecb13e27692b722e5b84d1dd2b2fe4e27c45cbcbf85a657b0513e89a1642cb72acc721619542bd9b91f2844f8a154d2f27e264953585af57e13f2b1574583b9429f0f64faf67f1304597e995ec2e0afd)
(k 8 15 0x2658f0b099638a72ad9f0318e27cb7819ee0bb4db1cb727e0a09f63c1479c0d7e45c26d7e18e93afd3f0303c982bf4fbf63ecb156918990ee59b044ae4e46936cb8284fc15251fb1f538819e6ab12f958ab9dc58a5e4fb2e2e28e97966062be9f28e25e572fa4848cbcaf8de488974ca7d7b0520a45d2f20a9f4984fe5f055e92f81b256e1e64b5829f25e12e7b27de6bd1055ebf423e4a0eeab5b84fc158214e4fc15fb03678b712712765cd60a47ccb12f5d94ea17ea7c27e5e13f2f519964fd2b5b84fa7f2f24e1d4c927d3f97a8c93a7eb78593f7992f27f4725f2b27ef30f29f7eaf40bb9ac94fd4f8c954d6e09f609fb272dd9e2aafd49ccf11651936b797c0d7e0635fadccf1237ea7c3f5563256e858ab325e6b31925a855a7d2392c5def13))))
(br 148
(br 131
(k 8 14 0x2fc81adcab09b63966c90c526f51978479ae31d8ab52fcf625c35cf6bf5e851d2f54d2eb30b32fde69b15197a8c6b98e7b648f540c8b9ea81a34819ed56812062d5056391740cd70f64db1c79acd921ae7b5e84bc7b4a92f1ed7ac90b35e92581c3c7a9520c637d847b5ec156e22ef502c9fd0f5b91f030b320ad7a9af55691192324de2cc5e91a637f899235e62a50317e6baf4f610f51e068ba345ea067b55a8445c4957f0308f46acd5621e82aa54907787c0d6ec1)
(k 8 13 0x82b1c82bdc22f37508b782bfc5b98e4ad7a82879cdcb781afc4ddfa4fd232fe0a2f61e32c97a362862efd25e264b3799266796f051322cd6f0f95b5c0d750983177e92b2ac8331c60acc45cb347844a4d8e5fb2dfe132c70914c91ecf0a129cab67b04638f35fb2e071f0ee2dd66182cf2dc32dae5bacc35d320fed765897a456ebd82860aac87bccb70c943d6ebd0a96796f2b196799822a2a192c5dee304bf05fcbd3224c8f2acbf29d82cf10f105b0a4ac93090511a9915752e1f25488bf0da54c3d82b781c4c5b9964ca6e32e928b84cb3cb79582456ec90b7648f759d245f99f3512f5b8f34bd9f2b1e6928b797c5e2612f5f99e256915baf47bacc95b1e0a08f79b1c04cd5d031f79afc2352f4c91f2fde6cf0c225eb3226ab25f0548ade06f5))
(br 156
(k 8 13 0xb0bf48790ba8a8223f0bb0c943cc99162b78289793f150814fc5dfb2b14610f5bacca4c5d261fab3136c78fbec63935455662542c52ec711e4a8a4c152eb320a8b9629f3493522eb0c1423cc735ca3aaea9acd024b44f89f59cfec2a8c94ee28c25d668101fd567d5b89faa6ab6b8fd49566915ec1c43d9e5b90719e5bcad3e2dd7a27cf313e40a3cf711e4f879a5c9f1363fa3d030708da1f3f07f8389b87cad22b75989b0fb5bc542dd668fc2c1e68f236b34b90b4d88f2053f0763bd44d61e1495bc3d6632c4b60eab067bd53e1eaab59c3c67849aad6609b49997538bbee4a132ff22e9f09332e2efb13e2dc92accee65c1c838839595213e55c1c1d5522163fa7d030f59bd60ac1)
(k 7 11 0x2ccc72dc2cc7996ebd12f2fd6f038988197ab77d840d7e63bcca4addeb150b77a8ff292b735d661562ad0279afc89861a4ade062dcf363881a164e9022749b79afcc735c2cd226b83cc3df612f43d3a611e49786f1de1e9189add7b25)))))
(br 100
(br 122
(br 148
(k 8 11 0x992565fadc24aa95f9ae12f639eeb327e97b5e370509bcbc8bacd6e4bc93a8c4fd578fa6ef32dd7f030bd17aa1678cf12a2457b2f1412465eb35b88b28cb70f754d2479cd49796f035fc4c5f8bf2cc639662a3035fbcc5d93f54567172dd1a02bd7cdeb31ae15cf74797e2fc7baa2b3284feab11a0627ba566246cf748adea645cbd146a9136c714240d3f54afc15c7fa893f4b551439054b454d45e6b325ab0847aa491a895198ade5e28ca912a54acc819031473f54a858707)
(br 152
(k 8 12 0x2a6bd2372b1e62cd6ec709ba6cbf1324f956d75ec145d9564bd1f15727157375f98e4bd375bc0c598b35b8609e6810572ee4aab5f91b08dadea6bd6b8b312f4fd66b717ef363c2c182cf31c46d2f7d8cf57c45a3e6eb74d84789142d0b1b3cc2c491428b1a6adc1635f5b91b2ad5f4f8f727e92c113e7dc956618e9bcbc5989f55c94f31565b8b15189f85c6daf1717611b8b91b5ea06b74d82d6a2a32a2ab16e55a5457ea68d91755a7c1c51b55af5ae26e27d1f455570304faacf2bd5f9154941233f92915496a68f2a627c8f2a67f8b90b4d63e13e47a44479fe4aab21642cae2a6fb92c6d66106b11069f09f4aaac8593ebf0fe4b88f214478feb74aacc8590b0ff535593e12f2ba44715ba6d8f07)
(k 8 14 0x5598f0b13e0c155d25670f13e12eb73cd6618279afd0240c7bacd57130d75e98e2ccbd2de2613e27ca340840bcc9f102a346942bf8183995640a6c559420aea340afc479569f102a4acc9b94755902bd87c9416f535e879afc9bade063cd8f1517a6784085bcad829f182a90f347da62de361f51f60af61e12a46d7ab78390b2a69795385c1d8e27c1e6958dadc83902ab21e8588f8aaa422ab79b8a9a6c43ce2b727e362a691204a99c556bd1073cd0b5a88aa3d5227c83c7d56c76b854e0e8790743d1f5589fc1d1547d8e35d1f43cafa7e87adc5ba7c6393f5b97c85a0eafa1e7da549fa3e87847d4e0f258da447ba2a4fcf71e6d747e162544d14997a164fa8cf31ee8f878853cc7998c4f89f51cfc54cae3fa3e0e810fb829ee1534f95347c960e04d4fa044b692ab1539289da06928f87b056739)))
(br 107
(br 80
(k 8 11 0x3f47ec543cd5242c8dbcd6644d0b46c8da16f35ec9441cf35f89f23679839c2e0eab8b842d56f31570746d6641467a5e85bcc2167b4ec1d7b311157b83ce568bc542ccfe9522e59c960e11b549665ec95fa26497bf497ace0b292162622fd329b82a362fc4d952ab0bf3f88b98d370542e4a237314945fc4c4d937988bf2cc9b18d0b92c15e62ac9b90255c5439957051662fe6e8d91f28ebf2369f55c95fb21)
(br 146
(k 8 12 0x9d97b290932f6722a6928120e7e89aacca90ab83a16bd10b5997a819cd844996e5995213f0b5ed442ad1b7e8bd87863aaca910a2dea6bd85d0459885bccfd55843d56912644fa756e14b85bcc46d7ab754c84a49566391f28c9321e4ed1f9aa4566107a991b5ba6c23e9b273074891f43d26ab5e90b43ca9cad070fb52e0e85d844edf64551b7e84daf61741549c42ac2429d5b9210f67724d57490ab8bcec45d215baf5f622f3d23f6111f5596645d6e2a6bd5fcc425abf89c861621e47adc87acc5e922ab0ee5eca40f24e9dc96a15565b966272ab0f29f5ecc60e95)
(k 8 10 0x5ace42171b90a142369f5b921194855988facd6afd02ace3495860e41c83a062a1e6f70b73b85ba457b0794889c2c5ba3622655ade92fb90a542756e28c49ac485ade2e11e8dac423e0ab74f89320e8503da6e0eb56385a8f38aa0b390938aa0a712361270b63a15662dc2756f0b09f1cc89a756e79c145992d46d364e93f075e879c544556e8dbec2f6362cde645d215bc2c15d292ac94a5ab73b8b50deb32dc2baad0a2dc71133295ec1d2b31)))
(br 95
(br 131
(k 8 11 0x2153d4a9352a55192a042156622606c10735cc6b9281fd57535e892cfc3dcc154925306a230dfb495995f11a479823daa461bf4256aa92d46564bc46bcc2063aab10a1ad46c381a844d9564f8814e8a326451a242ad322ace2274a35ba546231c4fe3a9509559892cfd2763881306076916640d2b4a98f2d428a8a5496885255054967e8aacc256aa13a3fd464a102438ff518ac0d4213b134a48a87f19c448ca50a764b690b28f685a549f559e57b31)
(k 8 12 0x3cc3cd664fb04fd0a4bce42950c62a5e616e9d5e8a916647d525ea067d558ab97b0540e5227c51d3a892cd1f90c9415679d262a15685c9c7994955d1e4a1527b07b54cbcf71523de56f340e5211555bf48abcc1e67729267a3c9642a1242121a3a7e9bbcc4eadd7a224b7304a1142b30f32dd3abd82859adc59bcdee27d2f146cf26e9789528d9eb781cc4508ff2aca390ea12768f91f3888750aa44392755893aad6f0331c15d462756ebd928fd21c609fb2712f3fd6e951fa2ad833d19e619562650e274ab939271872f5b98e18ea91472710a4a8c32cca344addff259090517a28e0727051d457a30cab938ab63c9459a06c112f9096649d2f5e88ea272f81ade62fb))
(br 125
(k 7 11 0xf7276a4adc5bc845bbf4060935368907f82a2a7183858c5c97c844788f97a256f312365258234c47aa5fe23e9b2a58e28f491527f17a5724c8197a2a692711265ea256f251024f63a92842bdc2160ec70c73f8934791b97ade6212f8d8fe4bcaeb790a548b859c9428d67217f88b843c1d67317b91712f8baec81b0441582bd1568d89e937171054e9fe50d567760c859ea1)
(k 8 14 0x4297b3720c474ee429354563e5e9c42163a04d2163a81a4a545e94913542cb74297b614a84f91e7f214a35c51225a8d91f33a7f6109f2dca9a3c478ab4f99ec27d12a3fd7a894887f9534ee7eb71fe42d0a8fb1cab8ab8fa76a9a3ce21a4814d426d6e4faf4a91534913e47a242a4bd5256e3fd3b54d1e7160c9410b352f52260881902a90ab4796e9115239b04488b71495ba6d8289928bd0fe852c25e90a23cb792a452a2ac2551a61a1c25e61d56a2525fa9750ca47b8c1aa84b522852f60a1fc8f08d4bd5347a6c2ad229f9284097b692445ece448c943796e4f88f31de68513654d1b4fb051242d3518f03022a464a7729682847c96722172596a1455af4e21e68593ea31463896f030ce4f8911fd6ebd236a58a5c96724951d1e73fb491d42e5a854a91b10e22af322aab3fbdc60a7d4331)))))
(br 96
(br 122
(br 156
(k 7 11 0x4d94f0533c2dd360c31cd130553af45d96e538bb2dc8d91ea7102cb8291f23e47e3622282cad1ea732da69f21e8296e3dcc523e27d0f8d90547a9da6a912520e0e7b8f730c83a5e8daddf642c47d054fa16f72168dadda6136b727ca712b54d495b9534f9868f11e10654e92d34fa061eb30b75e890c7d074f98a2f54e26aa4c1c4893e47c3c8f88f87aa566ab)
(br 144
(k 8 12 0xab284558ab50834d3a8da244bda74959c3c5d9054f84fb4e3e27c5e93e54b0cab1864f957110d34493234c6193e37a85531b87a9c53889599174bc5d84eacc5da6c5e96631a24cb0f7d89f43c8d8892929d87acda629d1714e59c3d56b70b7448fb34cab4c8ab6290f22efb4144cc454e0c63d98629cd29d13eab50b3c4bd3a274814f84eadc4090316481a2650e1f494ea7cd221e79a7443cf6ab03dd0e0a9f548a922c812ac4c455d0e0a50a7d32bf)
(k 8 12 0x32ca74acb32f447d4e5f97a3dd670b1258297e0b77da256624f0516efb09f3caad7b0709bafe1627e0e156a733c27d32bf8fc0c4f89b13ea713ecb4c8bb13ecb0da5e93ea73c8cf16653a7d422cca733cb7044acd6f2f14e5bac5f61fc7ba3c5389b7db3cb114f0b13648d4e59a7d571713a12b69a7d4246c24687a7c814dc5c46c4faad4242d4ebd3c841c14d3236a115627d43171a627d96538bb46d42bd4c85d9e4a72cc33d365bbec2756ebf17a27d66d314e1e49b8b966aba48f7095adda6b329c2753e1e692bf0a74989fa9d86558479566d4fa855311)))
(br 98
(k 8 14 0x41c44ccf41d56810ab53883aad6e678a329cb71078eaac5b95640a657f0316e6997eb3067aadf632ccf20eab4091f11d7da0acf5490f4142ad4e2ad6efb065c14de468a955c1d67390b37f8b33f44ad5259bfc284a3106ab29d9e2cc7710f554cf2549c235e7371fe5599ea75fc0e3e0b35fbcc558ab08f224db0f5b829e1f3d14f2b2259e10653b3c43cdab75fc0e262dc799662de06bf0a15488d5988f26ebf29e06ab83ca4284d37f8ab43c2ae1eb7206bf0ab81b3e261a6a7206cf25687afe3e45cab3fc43d56bf08b5283ba653955893137170a18e9dd5222c498ff3daa54ecf2364e5564e449a2566132ab81addf721)
(br 101
(k 7 11 0xfd34c22f2153becbf1f67ba0e4bcf35f87bb4c40cbd45d4efb093c0d074fafc27e2e27d1783c15133109934d4e3ecd37f97e2fc7facc4c9863ed7aa710341cff5f91722eff699072429cc5ca08fd34e8e34e72ff82a7d132504cc95fe29e2e186a71fe79afe06292ff14ec3599291053fbdc5da9d7a49c81c7c82c5c83c6c524319a69992bfd3ea1)
(br 125
(k 8 14 0x1171e42acf255533032f42dcab26606bf18655847cad6e9cacc2c8d245cff33e4216e559e5492660626c715e8cf30c41a4cbd19e5e9327d5482756e5e956408b734d242a69b558ab19455a148d5bce45b87bd05562ac3dd069338aa56619e2756e26557032cc25e7fa64cf2ac7187aa57f2515219e5e9942f682328cf3fe0b259088bb3c5b99f0309b2dcfd67af66223ab703da9d9e4752f43cff5bc857e10f5bc846190f4e56f2512661837a147511f0520a8b9178197a655bcc5668917a549032ccbd18667956a99287b1ee9330c2a53acf14745d3654aae922ac55c9c3fc87a3b373b88dcf497a369b8bb3ca48fe2adfa6990554a9e4230cf7126559052ccbd61a9c2ed56bf206224655eb3e62a1)
(k 8 13 0x11b2944410344ca51b2525217a46a5b392a496d264aab25a5e842d7b3904f9bd7a8992c141bc92a1e6e8289f274ab8889290687186a794a84598cf81843d6e2a59e3dd567d92867c946783de92b324b035bca41dd66214525ee79a0a771fa79c7d3e25eb7146cf81cc51211e54b3c2ed1d8194741552ab26281a0a44454c164e4c5ee264a909b42d252155a7d4243cb316f03092c0d6e8916654a845596e5995209f92aa42ad3f4950c4440a6a50827d1285285663cc79a3aab23a79adca99429f81cc60ebf)))))
(br 136
(br 122
(br 84
(k 8 14 0xf712b4bc8f829f6c708f7d91f0e30f6189f30c9fa1eb7699053ed8ea712f08d98f3f0fe44d2f2f2cc141f45997b4c46cb22ae930f5b895a34d30ab3dcb305156468f73ce930f47acc5e88f11e715a8419469f23d561465bc6cab31c24cab3c838ac56a1565946a3df62d4792929e8f27baac4e5325b8b20a7aece495a874d38c6e1e27ca4ad45aa8c2ad6a71252b713f46838d256a8f69b5c292ab31cf6287274bc83a26a4ca56e27e85956991ed0623c48ec20f32326697c16927d11e23e465244ed0d3f23d13829653e3ec7d13a3c9645b91f54da7211452ccfc34c7954d0227eb74e897aa6b727d1e3dc7955d261e11e8712347a7c518aeab11e94addae21e8fc844a53383a1f4906bc8ec247d23a288d23ec39498f3f79afc43cf3619130a787b0c55a1e79afcf63cd0f35d461134ada69f2fd1ea1)
(br 76
(k 8 10 0x10f33c26dae67ad446d6ab70bb879a6272b743cd38da7c2adae27d7629cd7414659aed325efb5b8812462adae8b0359132ca353a9f5fc841569b4f8d71496bc9d6a11f532345388d4788f4da7d762b2a2a1e7da342adae2554947ad56f17079878b77d8a713ecb12e41b5e0a25eb732c26e36d75a8f709b8d92394b5ccf50897aa685a048593e9d5f8cf27c4fa6c979eecb10f3cd023cc3ca7d3abf050cbe522dc9f8db5da6bd)
(k 8 12 0x61a548d91e9f1e6b319e5d853b4d8613ebb8b835e3695883a7c87afca72d2d7a99ec8dbcd7a7919e3cd7e20e7bacc20e89a567f26cf6bd828cf30c618bf3daf6460d73daf5a729166638fb9086b89f659031719653b1c27d7620dae0d79fa1e7b5389f65af4f222c659ae9f1ae829f6c720a7d96eb31f62ce1e3ec6baacfa11e31cf7659ae7f12eb715635cf7408ab2dd3a9b8296421e91c5d1e538bd22e9f6589b2f449e4655a7dae20a7d9fd27639e692b1)))
(br 80
(br 107
(k 7 12 0x2647f2c49083f9e4494fe995e9ec82a4c69a2e4c94982a7c3f55134e922d4954c89320a9fa98b513eb18b8cf1239e99eb554a3ca89239f91693936699251624fd2482a4b5310558c5cf2255052164fc95174c907079d1c6b2525552ab1322d4b32f45aaa67b1b0a93f67a48c3d9ee919973d5292b8a84f54997a1cf312f5e9eccf5a87bc8d0f92833c93978fd27ea99fc95aa64ca6cf6bd11a97ace0b29)
(br 125
(k 7 12 0x12546c41e068ba3c34ccf2ecb18b887a9c55afccf8191b3f46797ed35e9e4588b12fc5faf4f64ad0f4390f176f7498bf41cf70675f9eefd1eed36185f9765ea748ba3d9e43d071623d9fc9b21e28eafc0e0e8b9e42f5367ebdd57490bd699175d87b23d7e0f745d768f46d9e14783c0d1755a645a96655887a5c838bd8fa1ea76184093ac323e92a3aab5f892974b53dc8ea3d9ea9)
(k 8 12 0x3db3c42d325599f1d10367893c0d56bb13234d9e2ec92a93273dd1e1033c8a992a9327292f755a7c2ae7e2cc318f655cfdeef313a12fa8c14618c3a9c3c87aae9225e2acff0543e5243cab5484a93294cac7995649d861e440a653f0325228b3d21e4fc9d0b3caf45e92f43d0e2ccbd7984ec9d861e6bd23ab3558459ee3dcc23caa29b4fd24828c3095a4a4aab878ab20695a7f25798399567b23d3ea95fc1c187299593e4ac4d8a2ac5a6246829e419d36bb47a369f8b840e4b2712179c7d7e4bcbd1e7177b89712f1ecf35e9fc5260a9f13e30c9f818f327d275eafe0ecb)))
(br 74
(k 8 12 0x49b1e3e47ad44184fb1c27d8f255584c56a33d2547d569b918409572587b5c6b94e5b88bade360e30726d561575316f65067a6d565bc945596e3f4b726d6b4963bec4560e2ae3e31df618ed723cfb5a8146d727ea68116e8f1f64f8fb81aac0b633a7d1e8f8f3217236b83dc8cab7db1e4a27d2905b4fa3c83aac2ecf635e161ed4e42d5f3ecd75592d19ca6a162d9e53ec798afc2ae1e2ad1d4ac9fa92f30ab8ea5616725799252d34987c1d7e16a9b092cfde67bafc5b91e928b5a4c3dae1865b8b567c6c4da3eab13a558618f6792358f250c34e9561ed8e1aec75ad25f6a9)
(k 8 13 0x2acd3524791ee5b89c9654efb1a64e60a40c41e0a9f20ebd3cb2c1a62750782a7c34e2a82af59620479893a7496c1d3e42d0303102bd5fa645b97a1ec8d638ab156c717a7d6b89f1f64fadc69af5963cc85a043c89d8289b40834e5a82a76429f2f41568b206062757a3ccfb20a2f65a91b5d8e715f834d1eb708f55847b4cab5bacc3dd07a390b3dd0541d3e24ea2d261e3dd0779afc43e5234c4fec2bf4782fcae792343ce924fec34155b5c31d05083b0cb74e91e1ed8ea77d8fb079a2aa70f15663a8282a0c7ba0ef35f8ab1f6c711e2fd8e1dc9b1063dd3f2bafd57416b9c55325))))
(br 88
(k 8 12 0xff31c1273721e7fcf54944adc4c87fadcfd0bd9ec6d12a711b3f52e46d4ea10d34154e5b8fb4ad8e1fed31173fd4e3fd6e63bed1234d1b29c5290a49cd3a4bfd42cb034e630b18e4d53d8dbec9bc151204ed260acb46c2649bd260af350b5c2ce361a65984ca5e36fb12b59b2dfe1fefd21e2a63f1b23e7fb2d4e43c4bd39598cb43e36236897fbed6e23e23739328fd46c41922cb448b73fe56fb638a923e7d8cb82b1daec521e6b8c51af051670f20a8790f599ae275f72f5b84f94e638fb43d6e6ba24a98d84f9ae45c639af2fa4c144bdaefb658b327c82a1eb7196c70c72ae92d7798cb29c32e0a46df6b723646e1e46c4e9569f82b5d32f5)
(k 8 13 0x2842853e2761f253f42764a50bcc7f8cf7e96e8d8b73f48fc6d494a85261eb70ff31d223fd062dd1b17ac387a9c4cafe4a49487c6c45e365fbf542fb04aade7a2fcd3276951e65b8fb1e65bb4cab0fd3cce6bf38d064a3f42ad1b4de4af350b5c2ad423d8cf142d74589347cab2863642d03207130bf97bec6397f054c855a3646dfefb17e35d261aeab50c4c8d8ab859fe21e6bc6d431f51b145390f6b882a7c8290f35e464153f2f5f8bf15669861a9e370f142d75189f31cd718e40d13a890f44e7e30c994e83ba6f0f69afde634c3ce26bf1ae8b91b97bec2ada64953a23489a9cd78dc3ca4a4a494a1a6ef35f89d4e51b53c156ef5)))))))
(br 122
(br 100
(br 136
(br 99
(br 125
(k 7 9 0x952846722c479865b847ccea155aec5462e9991747847c5cc39f8ab15a8722e61a3e3eb11173f93b4cd7e031d4e631747821c8f59c5c4aaac4ab0e3ef70a13484fd2aad079999332e67e9b3d8ad10a3f847ccd3f45a8562cf)
(br 97
(k 6 8 0x4ad0712a2c51f1f25e106b12ee568387ba14588877b9c47ba0e3ea110b20e7e1524a9fcb3a4c41ac65e0953c9ef4b08336d063eb3)
(br 90
(k 7 12 0x23c41a7c4784cdae9f41966611134d91e1493dd0b42cbc8a92f7ba3d6612a8525e8b895afa3e3e9313e2873f4d96612e4aa347b2269f478b90934693e85a563ebb2921ee8fd7493a5f4941ac40f28f4f895a3e8325c20e3e950f23da3d5acf)
(k 8 14 0x89a8433d36ad03debab16b879cac7bd754212b67a3c415627b92b47d9e9f56a0c859ee568875082a506f74fafc52d2747d7623cb2cbd1f498a16789fa5e83adc4d88d5fa7c35d1f49aa417ef31768fa88ce08d7993ebb33e7ea119ead30c9441c4f9271f358932a3071272b093a8c4d1e162936b889a3ebb33ca8a9635d1fafa4d362c47f1cc89bdd662b4a881c51e938f8936ba0e89a84399499988f35d1f4994b89a6c525628aa3e7baccc21666ba4ca8a0e2c5ae7f33c498695d913679ee20e6bd247bc4d628f1260e35f52d6215b513de831f29c5c599ae2932745e2a35c14e66bf0bd97a7f138584ce568f14920e5e9facc0d6ad2853e47c4d6225eb315a55b5c27e66bf08f8ba83137b827d7258cad9e8b))))
(br 139
(k 8 15 0x25c9f04abedeead23c5c88d30d1e2ac9b1234d95f89a3c51932256730d64d9e51eb94faec2e5621567f8a9452e52946d2e0b93fc54478795caec8d9195cab63f8f2429452b71b3094546ca3ab68faacfab14f89f26a97a5442ca48790f4b93f1b21e3f87f4faac1fd221fd0ab90fb1369225efb1f6a5c7d2a2bb1f5c93f89a3deeb3045a3e2a11f137b85eca447aec1f53eb14d83fc544f88da53492535b39ac446c4dad92913e652ac26a3e922ac8f4a52a4a626f75987d8ff1512fad8a8a3e2614949cbdf6f70e67b93e0fba89234945ac572b704bce7294989fca51b14621e9b8d9562a6a6aa27108a9c56b4947aa41f5568da7d62d70fb44d1e2c6521ae5143ed46269f5589b23c8b54447a4649c7c27e9a2ce79a294ba8c4c24e5e5e8b145bed72cf)
(br 94
(k 7 11 0x33cfb1eeb304fc8deebf1ee2647b6b8f70af0b5f89fc956e09951afc4ca6ca167ca43ed6e1f6b716ef75984fbddae08b3d93ef75fc6c3ed137b91f11f599495f942f7a08f721ed7116bf858599f70f3dc7bb5c858950fe8b7bafea64faac132459fd7e25e8b264fb5b8b32fc22d6efb0fb5ba65ee1428b136fb0fe5262a27f434ad1f94a659eb9)
(br 89
(k 7 12 0x10743e92a9c94fb30c5ca5243d075588b3ac2c46d2e4788f4fc9f2532f43d6e6ba4c4f89f938a9a3cb9879291e64fae60ebb2925b9ae4bd1621eb741d8622b4912f8daddf6b1095979534bd1e30e5213eb53ed722ac2b91e55a2c4792a2da8f49956fb25e2563694956c39a8b946c5aa7c8795f8d9412d64eab05597327a09f6b72825a84aa1c937dcbc97956948938db0e92f7)
(k 8 15 0x4d9ae172459fe2ab720e5baec4bd6e21e7725c7dadd72cf17e6b85d99ebf162d739844da6f72c41f4995faec938d38f8699f49989b3d1e1226087b1e47b9f532bb0d355cad23c3de267b9991634c8989b69d9532cf09b35cfab155883a3ebb33c8b5c8b12ec20ad758c6c2bf074c96e1e47b23c8b2659eb995a7c8389fa3dee3dd861ee8f5b88d9331fd560ae5b987299fc2c23d3e23e3eccca9bed564a4ab6189f2dc998b761ca67ef75f89f93f7d89f99ac49189f24ea6f70b124d1e5196f291ee0714d87d1c51f4912347ccc5bbed631b13221e998590f23d2658aadaea9)))))
(br 148
(br 139
(br 126
(k 8 14 0x15651c7c488a32ad0241d2b18f35205628f0b777840adcc733c204b15bbbcfa19e9119e8126e8393377ac51e5463e9b1460fe4997d2b47cad8f72f8ab5cd7d02216b723ef72be3de96974884087317a40a24fe204c725cbf5ba092b0de25c206beb72fd6c2dd1f4aebe25cab83ae562103412a625eae13d4bbde969112220682b177acc5e94615651d450226c4989b4693d4de16b728c495493be96b308167aad2210b4ca041fcef48accab16e24566bd2d4136b72cca34089b5ea2682d71729b8b97b85f0c347cac36c7c36cdd076385ea4c896b8504b133acc49aec3b8ce47b0ddea1)
(k 8 14 0x5ea6cd70a12d44dae59e6ba6426c55a859e6b85ea6c3f99ed7518a1204ef47c94599ae77c6c0d713162ef0a4d35628f5c8206268d048af439a052667cbc5269ab126f0b4d877a7e61912933dc778a09226d42a4b0b11a2e88dd250a44c899dea90e644cef2e9ef49a6ac5661fccf19f2509b1f692b114b9294b505330b6badc284a92c51e1bc7f4ac52d1f135990b5b83faccb723e8d2c44a94b928ba2dcab4cc2daef31662cd1a978b325eb716650b0d121ae99136519555452e8916e599567f85877cb4ab262a89423bd875f5d88f102a4974ef0469bcef598d72dcef4d85497d3744cb93bd1e23c17297599ae12e815ba6c7e4dcef50d342ad1e204ef509494d4ef59a156307))
(br 119
(k 7 12 0x1574bd669717a9b85adc8585d8855fc2e0e33dfb3308d9cc8b4088141cbd3093f46d075252220e22c935bc2d665488f41d4325049ae5a62267eae59e4bc9741c85bdccf5f90b5d91b1271312725136205163993f49c2c136bd17226cfa22dae8185d056e9917e2dd660f75fa648592342deeb7549623f485c1d42c3)
(br 129
(k 7 11 0x8fbf420eb397bcc13785cbd360a8c165e83c94c359adc799070b58fbf4f34d82ebcd662c4b5518929fd3f5bb5c9b9338392f27e4dde64c65e9926efd26e9786b30dfa4dde6187375194349445987375b9fe1623efd23ef341d76bf11f4c8519331f1471350855a6493a8c5188125e9fcc532b75f8b70815f840afe4a106815aa8daecf)
(k 8 13 0xd70992ecb589b3c33e2683adc7b96e41d0b6b846d3220f3308b1ad6ec39fc2c8390b285fa42cab4fd32102992dd86f75faa47b854e169b2adae54c55bdc2a4ab285fa4954627e7b95d330b5f90b136fd226495364957ea367867c4d072164fe0e44c9fc959e9b113679ee226cf20f0b3dea62830b9fafc838cf2fe16d75baf485830e172f5b90526b0b6b88f27e4d686fd186b77b905046aede685ad45092e4ab0e0eb30b15992f4d97e2cd1f2fe1612661a4b0547854d560952a49b5fcccf70b142c383892a8254c939bc2dfa2164be262d60e9b27e42d079290b41d86b35b858c1515037d0cbf9fc2c5f99e5265f130ab2a2a1928b15a93f27ea161c1de6c7))))
(br 140
(br 133
(k 7 11 0x2dc7b8b95bacc2cd3e156b37b88d9d4f75f8ab2e59e46c26962ab6bcd48f97e2fd9e0b9a1c3c4c97f375b9af03136598d716e59ae65e27c89b3cd792c5c2549b5b8ad0591b512a2adc5b976c1398679672f166b75c9332667507324d6e1cdae998dbbc488c2449622ac44a7c4b916b11ae5f9de9f9ed5a45c9b05f1be7eb31413086d33d1258bbd6ec7)
(br 139
(k 8 13 0xd731cc13f408f77b05fa16e4adfa60a7c60882c4c63bee4a18e4bcadfa8fa8aec608a113e548a963ac44dd1e27e9ac10b94f87115c6d63d45fb1f25e5089928c22d36b713622d72fd4888b1472f27e26d334594d48bf5622d4ab414245725596b1311e35e4aa302e4db4da98c72e65e58adc12b531123ea7e4a31e5ead0ab4896211a488da8f5c84fa4c58a3d5a4dcab6bbf6a228c779f66b9cc546a622d625cc39c8d3e8f15a479365893eab60b3c568fb5c81b627510fb5c9de89ac51e24427c89a3ea2611133bd1e5cac5663bcb3166ab1765596613e3bd1358ace9a8f6084796eb931c505512c5723bc58aa2b947ace5e5146391347d4424c6f479865585f44d8ea111e95a5eb314d5884989f1dc6d59cbd33a8ae5faf7)
(k 8 12 0x4fb5cef047bf5decf061bbdfa156c181c7c679ae81c545b8a9a3c5bae5354f85f9d4b15484f88f6796e5057e61bf5def718e1565993ebf31c60bbd7612760ccc5f8bf559730302c51ec199bbc2c56e4fc899f75156b1d9e35c8d8b734c83478b15ccac4fd5a2dd1e184755faa495847ae6361068f16eb997acc6796e57c8f8d820d6a99a3e5ec705cc8d6e23d3326ec3608c72e44c5615a8c1aea668f97bbdef05)))
(br 152
(br 133
(br 99
(k 6 10 0xb12cc588eaab09b3d89b2aca6495173996661c1c2c5ae49442cfd664545dc957ef308bc1d361353f255253bd66b709b3e9864fd16224b11d68222481186459d62a2545f99f3717e67c94f6ad)
(k 8 13 0x12587a2eb31174f892a6d6eef23e45c5bcfd661e53f5f8b333c499369faddde16e7bacc92afc93a2e2464d92b5c1396ba6cb3609255bbbc2dcefa597e69c1ea6810ef6188ba8c3cc4c916a33057a9b678ef17a45d033bc5ae2f3f4c9173be0e9b5b84c95a77a5c608cf3ce662a5329b1518b87517a40a2532b76b8c12065ed45151525694151860aa4a3329d57f3717e2cc30ceabf09b27d32d79a84d966b70bd9bafe7e27c83a6c2e75b4f93f87acc4d93ed78b893246a9a6c3996e4cd534db5c16e9b3aafc2de76555538b90f5eacddf1b17e1aef341c6b9871b17e26977259a859adccf23e93951454759bafe0626c56de692acc498b18d9e6d71153fc1e2eab))
(br 139
(k 8 14 0x11f1764aa3e9ba3c46d8efb1620a8bed1ac75dc1c4f83fbedee163151f6f75b858a2b071073f8c347bed8e4ac4996efb67ab43989728c8b408814784fa45261f657e6e22b3754e0e815890711e5b95b1563883a4a8f20ec75d8b108158aaec113ea9c94879f72f67a6c638b718e7f0f33f840a256e5d1862eab408f3fa456f258a84f91a8f1e6c75d860a369f31c26adc54e8e10248adcad8ad25622b67d84aa3e9ab712a12f3f91efba9956c10b78793e2b50f16efb2f90f0a9a9bed1f1b7bacc6387995ac74dd1b8a8b72a7254bd9e1570711e5ba5e83d4c4ce9243eb71b133aeaa28a8f3638c123d533758b5c9284fb3cbb17658b0c43d627bacd8233c5dc3cf75ba0e2cc59bde36ef)
(k 7 10 0x1365fa7c67976bd1321eeb75a9872b1ee30d62ef19e4dcab8fc0c13767a6c67afd7a525454948aa3ec3598ab4dcc78390f33c4be2abf17eab4dc4bcc38ab1e06f318e2ec1de9f929037d8ef99b3c549def79185ab3c599de61bde1f05)))
(br 160
(br 133
(k 8 13 0x35cb917e8f9aeab0f396889a04b93cc7e8d7798f760aae6ab323e4dc92acd6e49497a4ab70ab2064b270fa928818acdd7e0bf2dd03376bc0c1565cade2626eb74d8799faab47c4faa655c4cb905195d3f255983c9fa811e6ab6bc5c7b859942ab2e53e25e4bd0f92a6c4bd0f92acd6e4bcf33f5255f925097bf4c14d96f372adaebd060acc4cadd022b4b75c860af48b97a2dc26b5d328192bbca18758992f4dd138a844d672f08189cb56e00daa137ace5e5fc4de60db3717e2fe6a2fc9b1029aace5f137e85f9debb048aaea33506bbf422d13138b9e655a046b9427989b5baf64ac7)
(k 8 12 0x1df1f156142fd4f8bd3bd6ef71767ba3e5e8b13dddf0f0bf35cef8fc0c2e56e2dc5b8b77bafea61f66bade07151ae31e2623eb3878d70b993acc1168f93b1c6397e8f9af038abcc77a262ec44d4959bdd1fa6859c7c898f759ae489b1e5e44d1f23eab31de631c77aec639565251ef77e8389725ed445998e890b32ac8fa3c5191eb94f85bbec8f47d8e23e8f77aee4a31c5b98e8f1e6479371f04d91efd6388f3f447c956efb24e2e65e56d1f7992711eb79284fa052f081638812ad3f257eacc569fa1fa815188b5b8fd5581667f92a6efd63b5e2b17))
(br 133
(k 8 12 0x59a1eb70b37ba1e83a7c11660cdd36cf0998287f33e4ad707d5b99e5991f2cd873f1ee41d3e173131731f679073dd6649444c6c67aadaf35061c7d5a20e7d47d362a4ad2adae4951f20e8f93659cb49289b2ce27051361b5336bcdd0241d1f12526b3383a6c5a95679b5c5aa4ab3488cf20f3326e8fd753f50b1c4d95a6b8992f4cf4141ae1cd6e599364b714081f4b54d97659c1c5c9ae99132828d72ce4ab7488990ca369025ea25421bc9f05792accbb1322ccbb92adcc324a136b740b3d82ef)
(k 7 10 0x3bcbd3ed9f131de618bb0b74d9aecf92c3c6b867a6c8f3eea635cb71ae5b9eefb30e571520e6b859c1c89b1d7626c2e57a63c4d9e41cd720e87acc6b99f2b0c383a5ec78abcc2dc9b2ce1e2acb98385bc4d8e28447b05de1426ba663bd867dc8c1f68f639ae25efb30d671b7b88b4ac0f69b40972bd15a2b4a1939365b8b7284ada8b1c5aa6689860ab4a192bbd9f05)))))))
(br 136
(br 88
(br 135
(k 8 15 0x9b079a4b5c5249b5b91ecb1f6b902debb191562ae429911e6795623cb75ad253641847906995c89945d96264b94645bd245b943214d54e9f1072f9062653646c3caadae27d9646c859564d50b8d9e54e264fb29d72bd1313ec8f236c3538a324c730b7399471b2adae2dc9f16722f31a3d146b8795391f1b65aa4a490b8c88da7c8d49cb72a51913e47b2c3dc8da7cf235cf755d244b8674653e5bae62e1498d972b77d93525c8f11ecb126a389325def496193f1e41e60e33aac5bae45ba162deeb1b11f9aa4e5ba3254a3d4eb3)
(br 125
(k 8 11 0x912b459c7c2ed0e55897a5c8f14f3f61c1c59859a1c599fe8e22c9aa32b3568bd5dbdc4ae42434204a98aa3e2e11747cc5ee51d2b97adc8b88bcc5337b8f71159891595c5d1e28f171eea3b0e7e21ca395ac38fb1c4fe1a51d2ba49174ad7221b4727e51d3f5ccad1626ca714e4bae57a2ec3fa0c20e5719232a7131257353c84ad073f2ba9acce32ad1199a88b4d43d91e7f177199989fa8e3fa0e56b963b3c33c8f4fc4d9e69226ca71372f33d7a09e53cfc47add5211f172ad8ed7)
(br 140
(k 8 11 0x2929f11f106a732d3f0d14ea4853a26972ae661ef4311f44d9f5d23f0d41b1c2ce2e32cc725eb314e45d669f7b841b1e3f6317244d1e3dc23e27174d933659175992724e8bb2c2928f8bc4c5997230d071f63aec32d3e22f295b897a2f290cb2be8f8bccd8e1665694e41b1e3e27ea8c348b87b99849d075186a7c1ee66618a7186ad08b30ea257e667141b1d9f2b1274d5568d841bdca4883244c1aeccc93a561d667518691723e9fa9d662d45389f99c2d524a497bdc99c2d8ed7)
(br 130
(k 8 14 0xcb29cb32429588b30d672f09face8e0ff475b8cb2931309b2de2646cb75992765d1c15f98a932365ccd3f170548f33ccc498c5c98cbd962d4b320c20d3e9fa9c32ca922eb9afa7f334a6560839f94920d3e97d1d2908f4995615a631fca94fcce26c71358b85b8b33f85c8c75f166972ad3f17a386391eb529c9fb0e5211654a3c2b52e3d9862928f79956c707f2c6abb1d0655a7e67071498b8bd08daad3e992a248cc79f9232ac978dd268e17a63ad448e7ea794b5c5393146c8b94f271166184fd24b9adcbd6623c418c756cbd9616e619073f49c6396661cbe0e1239fa5ebd2ccc712f48e9220cab1cd329f6bbdc6392b13f13256a79a97a22f134ac7b916434ab8ba6c89a56a722ed7a49134ac7ba6cd729e524ac4790625c93a0e568b22695a9d72cf)
(k 8 12 0xb329c23c9f59a271712759a26f722e1493ca7e4ed70c761879539325cc7c40a1a5e85ba6ca74f9172922dd0b86a7cbd6b8a11e58e1366594e29d9ebd19627e914ad4ea9079a3c83899474ad4e24ef34bd96c7a5ad447d722e5366591f53826d7abb7b88ba3c1965ca062e54a34a493e27d4e4bd96b55b8b5142285371709fa845cc5e568b1173c895a0d13508994cd174d850c5d722ac8f53a7c4ad0689936132975c92b53af59e2d411f27559365bc5c5385bad69245d0d22f493c91b2ac524f30d4ca7c5a44f94f493ca524fc4fc6c5ac3532bd047aae6623c539968d8b83894f1f10d419465ba7c8da2a999ee8f14e388a32dc5f16e51a7c94a667ba3e933f5aaa5af23)))))
(br 103
(br 92
(k 8 13 0x1052565e98ea121e43d3e21e9b15a9f4b847a4c4fa6d422ec87a472b29c5c20e0a5764608f4b89f41c144b96e23d3f232ca97b4e564bc97c8c18e4e8ca469f5fa2c69a562fe862f49f34e3e868f322a42e532343c257295eb4d4245c85c345f9064ea7e329923e959134ae0a1a49191e869d516133594f705638879ed7a47c9b1430f0914dc1423c3ca470d1823391f1f3a886a0d3b194fa9c3d91e4a6324f83ba4c2331f23d272f23e9f8b8959eca88f27ea4d050914992b3d87b34c658e12b3d9331913f2307b94c161ab50c78f8992067e4fc63ccc6996f2b21a47d3363851d16d32de5765349254aca8a8e09b95b1ecb3f17b0f3d8930938b85ba4e569509fd955195a2c1cc9334e1e95af65efb)
(br 76
(k 8 13 0xb50bf3ed162ad432116a2d65e23e7dbf44ac65871716a5f89b29ce62466196a5f9071923295b4d1e34c8c88f69a9c0b679699712870f8cafd3a0798fc3c274d38fc646b9432111f44cd726e331755a7c26df6508bf1ce2a1aeb51aebf142d3948fb1063cafd3abd2663c9421fcfd0f250a6d3e2533f858fd12f436189acaca387b29e7f6527e8ba56c37d92b0ad3dccc932563b916830779c8d750dee14e83176bf9fc2c7b8a12fc53a0e7ec306bad4918771ee66bf24e7ba0cc207999afcea2fc91986a74ea7e330d)
(k 8 14 0x27c4e8459ec53a7cc355a53210ab11f194f899a3d87171e649d1934cf629e160d2d30f7194f8698f24ce329f3cd7e1ec9f5d8fb48cf742c20ca79fb4c9ca2e7b89520ca79fc65870d143349868589cc4e0a28e7bb0df61a49f23e29cd2c308799a26618619a506ad8cb1c4e98e8689d4ac7dc34f631e724849294f3f45c44d2b829a67b94af42fc3497afba4822d7e53a7e3209f5397e509a46194e5e90f14e4dbee2e7909d45d3f19a283ca9c30ca74fc841353ca32a74fc5d562f45f94e690d2d31766bbec50a0a26c691eea17dce45085453ea49855a82949919238b8a4c8c569274fb4d4e1a47b7d9e45093a0794fab49d2ec661ac1)))
(br 97
(br 84
(k 8 13 0xc747d0f15a8fa1ebf1667da2e63a3e47e1e9307f3ccad5b8f320c41ab58e414d322ecb4f88332c59adc83966525969787886a469932c8f9965ba7c42d154390583a3ead04950f3382a3ef329251d3f858712663f0f5fa744a49d31e7e435666594b48d7e13a24b3f5bafd3e20cb31063f83f906994eafc4b8938db2e1e43cfb2fc349330d07d97e9921e7da1eca3eea245e2a8123220e0a7db1c1e62e1199fa0c419163fafc2fd3e794c9494d45997e2f9073f82a755af704cc1e7e5f86393abd3049f92995a32998f841cc7419a73f0996988313a998cc7c7ba3e2648f93282a767ebf5687ba2e5467f0522e2b44ea663f191ee8fc8d3e26b3f34c8fc6c4c51f11b35a3a761ea7)
(br 96
(k 7 10 0x3cd9e1613a878f8fd23f198ba0e9f2dc2049d2555a2f5422acb709d7d9567f16e3fc3d6621a8334c35a0e41a842ac9d8789d82841a7632b34fbdc46d234f89d4367e34e0e1567dd44b71f6fd27e2ad3f198b88ca6af713534cf50b87808f4fb4d42691354f92a2ad1b5e9e41429f858a17e88f69a644f84d6368693a9f4cc663ea7)
(br 76
(k 8 13 0x23d3ebb1065d840a1a6b185074fbdc10f34d198f90583a753e176b55b8ab20cd30871fc3f9ddf7171f64663f0d7bab412e9f8ba0e1434fa761e17b0f7bb2c15b0d102204c29f7b856a2c8c8b723ed390882a335723f4134e6a9f0794faf53abf08f2acbf08f8b9ee4663e3ee7ebb22e9aa570f4a83f5f73f2fc3993a13afb5dc7c7ba3e46e170f5e891957171a611746eb735558436333f27e8dcd53af72564ad0a2ac9d2568dcc48f9ac3c85a4611e4ea350b878418e68f69847a36869845ae6a9d8cc7d3ea7)
(k 7 11 0x20cad106c747cbf11956a7c568954f897b1d066123223e1e11756c7dee23d8e9317a47d0f4b8834bc56c7d8e478b31665ec3c868879fbcd7e9d21e45d1e47d0722e83a3d3e08f9fbec7dc1c3491e15739a08fd7d9178cc7d8ebb13e5d8c79ca522530d0f29ca533f8588fce45fca5fa11e9f69811b175da5487acc8fb1c4cd1f47a7e32a7))))
(br 91
(br 76
(k 8 13 0x9d46af44ea7c8c96a2acd32fcb5348bf20f214ac92cfd1a24e5e16b2f08f35e468d8bca497a0e54e1e13e1f61f535f8a9c3df60d6bf4bd0f41c2757f4304d98e1efb908d33ec69a1e7da3447ad656282ab13643d9647a343591eb511afb8bc546988d53847a2d7e26c87b2ca713f18e1e4fafc43d5397bed7a20b6517e5ad4d4117e89a7e1a21ecb10fa0a5efb28223d1a25d3f138bbdc5a9a6878d743d7e14ed3136b5119ae89d4a57abf9f9072ac4fad45aa32a0afe1b0b)
(br 92
(k 8 12 0x23487a4c828f321ebd27e87acd1a9d0d39f95a1273f87bdc4993a15b97acd137b8935585990f47c5427d0f5989f89bdd1b1709b32c8f9190b25e26d3e47bde3213f5991e83bde0a0f789a0e3dd673f4bc8a9ee8f69811f27a0c5486c2c929235057a86bdd7e8b0fe9587f8b92b8782362f2548c3a90f1d57a1270f8bcbdeefb21e1668f43d5621e690911fc8fa590b27f0d429d5a63ec3a9230d5f93927f2b2269f23cfb27e2321fda73f4893e87acd1aa7)
(k 8 14 0x1173edee8296443c7bb4c92a5efb5997e07d956b332d241664f996929d15632a154e69053a7dee4893a1391f72f59bdd0b3ac641a65f9af3f9286bc662e0bf2b696d348c4ec3cb509d87c5c8388f8b8d307f3191e46a761efb8a8d72d52585897a0a69acccb123a3afc8987b1ad7e43d96b509f5f92f59869accb0a52bf9f865ad4ab63c944bc97c150f5990f65c5c988458f6bf23d2223e722fc34a3d5a45d538791754cad2a68dacc82a2e8f97bedee23d0f09135cd252cea8791947886945051d53ed31a6415224fd5a41c914fa1ebf09f5e91b43448cd36bca4d2b510f27ad79fa564ac6bcfc9d0d79fa3e4a43c8f7d94b8ba354ea9)))
(br 94
(br 92
(k 7 11 0xcb22e3cd3a264cb7b8931669d87a5c4150f65a7c1164fccd3a7b9f6c70ab1413ecea7b45841c2d32264fb8789d3dc11a774ea653e09727d1a9979afc3d9562ac419ed7e2ad0b2ce1e10d3c9427b2653ea7)
(br 76
(k 7 10 0x9f1ee9b0734f90d21a9f4daec8784baec99a2e87a753e43deecb12343d3e27553234879ed0b08d4ea7d76a71053ee1a0bb5ac351b30849cbc5d87b53c8c4d926d394b5c879e64a4a0c36161ae811ae2bc2c9f7b90d43c1e61a9f53887c2c46a16f311f23e85cfd065042cc14ee1a64d3ca7d3abf)
(k 8 13 0x42c53a7c4390b559267118e5fa161765d4fbcc5d8932edae5f8bf35ca9c3d4e7b08b3f8f713da9b5cc7498ab1ae63ad5764351b20e87a3eab31d4f391ae5f9238b94e29cbf5185dbdc9fa9c1a73f9294ed707f6bafcf7290ab35c30a7cb2176a12ac50869a84c245a7c1ec868e69f5089f55a9cf2c113e6389793ef720a7db1d3643c3fa1ef71265a9f6c710f8aa7d962169b2ac7da4c7ba164fb043ed0f49b2dae1e48b086a2638ccceb0b153558919847f2ac7d9d492c3cf6495134fbdc1169f65a757e2fc21a7b5fa0c3d9970f24687b5c328e6639820ca4ec8d0f65a7d4ea9)))
(k 8 13 0x21e49d0f18254a522a50d27d33475fa7486a2e6395b44d1741d3e0b3a3c1cd794a9c11abf63883ae441d274cafc4ceb645e26a74faec434b345d1e22eb387923266939664cd8e54d4c5c9065998e2a6634a553475f91b4cc6992741cec5f9ae598b35c9331a659c9d4f5348c2e567174fbdc8389d1527d5f9ae638692e45ca362e11b5998e9310745e1a44d8ebb1495f8a12ae2e45b0445d965f91727e928fabf2d63e18f2510f65c5cb58aa16a911a9ea1e4591731c8b8f643493c5cf2bb5aae53e1a70711721e69973156588f94144d1e23f2343d3665c5c4d61f075da7cd713f5d91f077a0c2e1a08fb4cd246a74a5a1e8687721e5721e7f0b5490f4353f0978fa0ebb07923486a43418f8469a71f42e7e9d4fafd32f3))))))
(br 88
(br 148
(br 121
(k 8 11 0xab1742ac834dd868110230d669720641e7e204a98b88ba3d2e17c9b0b232d0254a3d6ab726640d6a146a12d4ab8b88bc8c40d1747891a8c47ade7eb55491759b5c41e0a2866e35cb32d42f88b24e6ea120a86a0e7e32cb31ae24d96b525c5a89382a0c8990620e42a19791720e898629fb174366ea12664096f05041a26815089fa0c8bb2d3718aa4c4d2624c81102d725e8bb2d52b547b1c47d37618b73f435d07035a92b0c526e1b37458416564366e89a858ecf)
(k 8 14 0xbb16a91a6c936ba64509665dbf435cde18f2f35d6acb20e25d6e6590712e3bca791bf6565db0c2ce0e7782d4ab83b1c5c93653966779173bd2e5aadd2241cef5d85594e4bd7a77a6448dde5aaddaf0b0cb99823e56b718f0716e63b2c5e88f63b5d6a2dcf712b5bc1c5da56ef618a306baf455b1d6a2ed87070c75a986cb16a3bd762d4b33bdaeb7b081fe1acb06f30d67070a723d163dc1be932f14e48c1d66b70a744c5bcae3611b1fe8e932dc41cbd962acc32046f2de0ec70b930ca75b8bb29cb70f2418de5bb0e0e12733256c365bbd0a06f86b2c95976a38df0712f4d92b478a754adc65a369f95324e5ed71ae30e0e21cf713ad7658869bc18def4b0df3f0b94593b215bbbd33051ae40d2b4dc8cbbcbd4c8a709ba2677d352f1714e6bad56e48c4354eb513726e818ba065e9de912edfacf))
(br 140
(br 130
(k 8 14 0x4de1699bbc9da6ed71ee6bc6c7bb2c3ddde32d8e6bcbc4884793365bbd7625eb36bdac63832e5ec719697bbe6631cd706ba7582ef858ad2aa4ce566bb059e35c4fa5ead1664f8599ae834e86f20d1e55b0435ca74fc6c97986cb7bcd44bdde3be66256418cf2e5365395d6ba7ca90d74795d11ed730e5eef7bc8c27dae23dee3dd9627c4fbde363bc65966f709f4788365b1c5998ed797a4c3793f598ad638c722d9e19f370c59d99e196c72cebf2705698ac74de9b1718e67cbea226f3f29aef1132ccef9fcbe1610da1967271df2316677cbc8b94d505495765e0c6b991cadeeb7)
(k 8 15 0x19663cd45391e658f75bd352f1563bd76434c795bf431c9f22e5e266bb27dfa116c340c45dac609bc7b91663ade9a11e458a7abaac9b97263cbe6a3052f15afd11595a2c568a7266836091f3bc47a9c539175cd35fa9f91b3c5486bc0c6796f0d2665bb1e8611f4f9af0d27ec71ae35d32ef8d87798f5d16645daea9978274ab4f96663d747793e6ba870da09171ae2acb98ba7c1565ca7e2e4fd2f7b8b929e1e6b8b95bacc5cbbc568c55bb1c46dae518d7608d75baa69a31c41a7c13ecf2ccd74e97263cbc599de538ad638559de4fa65af1b07319e6ba750627ccf55b066b0b))
(br 144
(br 130
(k 8 13 0x63cbc204c632cdf1721eab30c35cc79790f31e369323620f0d46d1227e45bbd3208b77a6572b71ae15ab735d125491741d77511862ddf62045b95b4916eb9979e6cf11232c9bb04de524799664bd96c733c3156e20d96ef41d160e63bcb959c1e2e17248cb3a4c6c214c159c1d4e20eef13e53b2c4d99627d4e434b977adc8d91b27ce627c9720d3a46d56d74cd1c15b1b3cc4f88397b2d8e1034314ec126e51cb9117374dbcd9e33cc318f2f7789f1dec30b94288156b1c20c6f778834fb2e0f33)
(k 7 11 0x4348b1dec33ec618ef819f72f116899de265364354e4fc53a2df609145bed72fd2363edfa2acfb8386bc3c4d916fb11a5588b7dbf59e43c6bbec4d61f1b0fb9ac1c4b9567d942fd5ec5c678cf47d131370716e0fd4da2d9e6bc8d2e30c9f35c4ce469bb3ca0937ac8cf5cb1d4227c83a4e50966c71328bb5d562dc599971710633cb74d9969916665b0e1ef3))
(k 8 14 0x1025e93254c2c4c952f30cf2ccd7236a7858d7798f3237590a76596646d8667cd429d862929f29cef599ae2f4732048f6589b23d9f4d8b9e48689b41cb309f434bd3ca9e167989ba0e8f26e9b21e549ee3de92b313e43d6627d7aa78baac2dccf19e24daebd0f24cd362efb059a9cc387933918858731deb3a3a67078b847837c5d023bc3796ea73cc29d0613ea737c1e1b7944832d3e275df350cb4f9df0d14e20daebd4c90f08f27d9653c9c65c8c32e1e2cccb29cea4fc5d5305))))
(br 96
(br 130
(br 140
(k 8 13 0x15753a7c31448d3ebb93afc434b35f899cd52345d3ef713e2cd0d45c7b0b3adcbd8a272958fb97accef24a8b923538ef2fcd34ca7dee25f171666997f3f122175124e88524489368b9434bf4cbbe16b7047a9c23d2555d4e65a7e2e27c870eebb2aea726e8693f2ed3b0b77856aa4b3142435324ebbc8d9664349d77a7deec315626e7b8ad999ed2f30cee29cc30f6979869d7793914e4cd3b2b35d16113594f8ab2e411e5ccd54e558d74ea2c5189ca3cb9538479af354bd3aef09ad5c61d0eb29f3a8869729f24c4d5729117222e1aa110e418832c87b20c99cac41b5d16116bf29ca19ae834fa74a2cf)
(br 156
(k 8 14 0xab27cc308f43586ef156538ab09aa9d569f30e0e6b844c356e2dcc377aec30d6630e0e21a558de9f43d4e2e45cacd0d5b8bd08929d3f0d6b886a9c538bb44972b726e86b0ddf0b12123c2cd4f0f5586f0de8909b379f68112f48d0b7790b8690d55a656ec509b5d89f6b99659923236919cd4e27c93a4ab35585cc945c9de9917249e1a77a56a73ed6e13f1b13e77c8c77886a253e1de89509945993eab61bdc558755c8d730c479355ca9d3e14e89136815e84d95a53c8c99a2614e99c8cd28f0ad41a668113344d4eb9778d74ad0b077a849b37ccc2276b4ccf22d7274ac5690b333489f42c690d322cba34ccd12a70ad3dcd729ea6fb0f74dca744b0e1acf)
(br 144
(k 7 11 0x65c1cef13e41d2755afc13f07558549a7073bd86a70a3a657e1366f2821be5eb91372e428ceebf97a656ec50ab3f9de14ebd09f37adc77b0d1216e7798b0d1ae539065fa74ab4c89f5caec9b9a6778ad13aa1a18a9c9427d064dd428b1ae509366f16e2de5efb1a643542c326e34a9d1214eb287729e667b126157433cd16539a47d86926ca145cbc53a7d72cf)
(k 8 12 0xc311e86a7c3166a29e1aab2f423d8614f352059e26a41e1662c5d5633ca75ed641a637adc4fb3c7b9e683b0e1a14653b0c9f3a9331a63ccd726c9f37adc4d95a5193ecf4089d4345d93e3bd4f3313e3bd4245d334d8c34954ecf1363bd666b841c1d4f0b5ea245b88394f0b3dd861f6bf5589f29d0b5e8c513e5bbdd0b40aa45e9de2ad3e41c34d3e27cc35dbbc5dafc2ae4e435dea7998bf17e86adc87a2eab6289b29cef34cbf0834ea1ac321a8baadee41c434ab5ba6c5bbbc5b956bf13f398bd4e883a7d56a71033bd0d5b887a4e835eb5e1699))))
(br 94
(k 7 11 0x43c4f9870d0a77d943214e45d99e26f591df41508c309b5db5c5dadc5bb3df629d5606f5da9c5db5c4db3c35ce68d8c34ea842854eab90c5c45cc3099a09871f8796e20e26a91a7c8fd061ad36b8d31139ba1aa167bcc549322cc8da9cf20a72e926d743c5399e6bc8d422a5562cc449524cb5da614f3716646d4e7926e35e461af2339a1aa110f5990f47d4eab2268389f282b7598992cc9f6bb4e730b)
(k 8 13 0x5cd063e1125cd06169f0d345e3e2ccef85895505eec3061ce65a2ad174e4f2cf1764654e13f190ef355580aa9f5354f193bd4227e77c644d9a63bc6bc357f4114243ca14e447d0d4fd040f241c3d527790d5348da1b354fc654ec38583be16095539e4ab2862f3113e7790325681a563e3be162166f2844593eab8bc6414f0b157173c92544c699570b9c917909334bc7ba7cc31571717e7788327cef23e77a1aa79c850d7e9f879af0b8ccd59e43cd317247cb969b3cd709f42cf233c34d3e9d90afc2e63e3156e6b90b40c4e98b0d5fd05e699)))
(br 92
(br 103
(k 8 13 0x142ef18a50c5c40c29c9f3be1611e9d4be2e914ccd44f8915683148a915bc140fb8ba35fa1fb170bf81a1e7dcbd3234c2661e8d798468977d9174fd432f1f68badc26ca727e46fd103436664dcd343c87a864a34c35a344ba8532f35e8d317f430bf4fc95171a692a9c63becb289cb151a45c8b314fb97adc418bf1a69b13e5093a839289a9a67712ebf26e9b99bce0b2122663a2e818c7828a12d5054082468d8b923466069111395a2e48e06a108bcac89ce54217f0317e69bbcbd48a432f4c82ac86ad50290a0c4caec6995640d6a1df430a781a2f1f468287655257f0311a8c9a6ef4c9231ed7a917e91312e69cac40d7e55a0a4782fe1689af4ef1565fc0d323bd4e29a62a362e915b84352b21b3750a0426e42485430511a8290331d43252568690d40c44d0b40b1d42b5242484a1868bf81a65e729)
(br 121
(k 7 10 0x34c9f09f82b1c1c46f5e90727c974cafc6989727e1e5f88ba7c938b387adcc718e2dd3ebfa0c545053e10737af4995fc7c43d3e5f837a7e828281ad1a49e8282a7d32bb1a61768f5598e09d8689d81a657e49d0745c2360a69cfc4eafd6f29)
(k 8 13 0x45cf70b34360e40ca95fca420ec5878bb4f91b2ed7f2121e4f8c548877c4c35cfcda3bc77a1b414c834e1b4120e978d39f97e25c91aaa8d77a46520c71bd232f062cfc9f292b0cbd2225f394ae82f710da08a92730d48c2c43e7225c6f9795516645d273f4689ca2d1711aa7103468972466f97a668f210ef48a1a1272f90875234915384792f59a464a1477795f95859a461681122556730d24e77a722665f21a0ca60ab712248d3e2dccb87853afcc714e2653f0713ecb8285fa0c5187baaabf4c8d32acbf4947783fd557e69a656e9114e29d4624d9632ca7216bf4c8992832b1260f73797461a08b392a456f0516e508b755c5e52bd)))
(br 84
(k 8 14 0xd75453127e910ef468bf4c92f3bdaf2906991b53cc61632c47c69afc43d1f8da9d330b9a92b94b0c5f9ee27c4e8a8b149d29e6ebf31c65a1694bbc6583c85fcde7e7327e9d13ac756bdd860914bd665384ecfd7e4e49fa45df0b15a9c8ad27e620895994e5126453ca522f75bc144b91a2354e94887a9c4f84ba761ecb14e4995650b5d7a41c8797e69c7c8398e1fd3f4bc9f6b90341d7e27cc726c12e9d8789f69b2cd7125083a3b0d3abf8a8d713abf8faf46982353ac30c332c69a0c1dd968d4ea657f2979879b1c27c3bbcc4fb4d32bf097618c72fde64fb2c5f8ef2fcc761ab4264cb4f93932c4ae7f1b0c7aa8df0761a9c778b75387796ecb1e6bf16e61a9d33292368384bb2d074e44994e5fab443d4e34dde48d7e9961b160b21)
(k 8 12 0x3f50b0c71faef5dca43de1a435de23e8f4850d18b4d177298ba641de958aa168b95627e7b89f9b62ebb0bb77a06a31de2ed2a86a6652cf1ee4f9332eca73142b58b373dd7e0484ef376293ebf14e29cbb478bb56b1c4f93f2729bc355af71762b53a272a2a1a8927616948ad7bbbd8630c998bb30e7f0313f4cd76ef11a4e586c71129f0d79f886ce4d74592f4e5dea313e77917558ef4e87749cf74dd39868c363ab59f05)))))))
(br 126
(br 100
(br 92
(br 136
(k 7 11 0x63aeccf22e22b5f4989945c6393eb58f882a4ccf8cb5c8f9ae2159e04c9dd9f0319ebd05f9af5f9a8cf82a7e660afa7e6b512c42dc8f27d1a27e6b3d8b847d8e9315163aec6381ca443ecd53ecf5ac4c22eb15b9ae2ecb163897adcb316ec72f5ee264595564d9628b2f44c87b4db1d9efb)
(br 144
(k 8 13 0x19f1321640d770717667bbc42eaa3be6a8ac7c8291f33dae1262149367c6cd30855886bc6ca1c0d9e8b25e5899e2ed330577d7433e2617b05838bb2dc40c4da14b28fb3c1659e2c56e1269769c15de3ccb2a0f0b6bccc22d3e678cf9a87d1625da845d9a71f0de27cce2f60a05ea24cf152bace0e16219e3eb32ec8fb3c5889b678979635549b4dde42c5991f51a24cf22aa9a1647d1997a4c4d451a0f15afa7daf1702cb3779b5d263cc7fd962a47c23e5534cff0713220d3e5448b34d26d7858bf31c41d3e27d7e675d847e168bc4c409561cd5115a17a615fd9532244994fb5d9f2517e5b855b5cbf162b78a8c72de461a663c7c22d8e1fd6f158b84dd16b70bd4d93749c1456916558ad498852f51f4dc5d9efb)
(br 140
(k 8 14 0x3fc678cf639fe2d4f712ebb0ee81b3c33e4a938b8ff48d170cf8b8cf9d86bb3e0608f33e4a5ac5d27531265988fa649363cbc8f9fe1f48922e2e9f30d448f86ba4c7b9268fa7e2e3dc27cb58bc7c3dd1f27e2e935987b9765c59eb5253057789f24c8baec22d5645d054fb3e06911fe2ce2e559054f8c725e4fbdc46a527b93f17498ef11746892d465ec71fe82a2e9f1f68bbdd76a120615d82bbe66415f612eaeae28515d99c162eb1)
(br 148
(k 7 13 0x11749c945593245d471f0fe055195025ec9526a116e5590a508ab5a842a3e5aa6ca8a64b10bb92a858e8196d1ae50ccd255e850c545e903a8a24bb26ab18bc1c8d88f9428541532998a127ab14d62eef)
(k 8 15 0x10719f1326b1f17b0b19e47c8aa6a936b90b1354b9568591b1f24d6613585c7c936397b510ff48d0b45e7a3ed071051ecd32f59f131f6799ff1f24b0bb0891c9492c5c23cb30fe57d771f8bc1c8aa162f50b47ccf24a938bb5c33d1f24a938bbeea28111749a3e4296a1ee2f59f1316a42e6b1f06ba4ccf978f726b1f4f9550d36bc7d0785c5c9a136ef2cc32a0a9f24abd4489f2cc45df645dae9320e45daebd8aa446393e4144f62e4951783c2c63892accc7163599a7178384fc5daf153f88ac146bc2c82aa29e895b5e2b174990731cef12563883c562f5122e48d177dbdd76a1082bbe6655d1f11fb19ee26c4d63e50a5c33a4da6ef41e2e31c63c1418f1faac5df6b1)))))
(br 86
(br 119
(k 7 12 0x1174fb4c8b91d7facc8ba4c16f338e882c4c7d98699c751718e619a71f9c85bc6c6996661bfc50a3ec790847cec4ecc347ccc6998663c7e32b1061c8e0a524a12c62e47ca29331d0b1a2c5ca2a93058cbdc49892c149ec5d023ed175889b25c7da0a932c44f93647d1ec18c86bc6c7fc948d9fe9927626c936b8ff8fc5c4d91b49bee42cf)
(br 107
(k 7 11 0x8131c818658b9569308f8ba3611e4fc5d8e45c19e2e45df613ea145b1cfe08ea5f215062f3749c549091731cbf27e261a690c5e3e207370f6c727c97a3e4fa4e4b0b216828ab293058c8a48ab89a7c55acc899f6c788bdc46e421f71b889492371f09399c4c41643254f89ba4c499571f08aa066e26d151029f55d242ad3f118ba06cf)
(k 8 12 0x3cd8e8909f99bdc135b0a929f99846d3f3349642cf1fe81a3e3fc44c7430d33a4c145498f117b888aa4559ff0367c6455861c7d8e3dc63c7d0210b63c951730d4245c4798ec358831e2f1f16a0c350d260af71868bac6320c74ca2e7f0285567f8bc0c81ac42651730eaa18f6592c2c156c78b955187657fc7e430711f8b88f25e45d1eb15b90347d7e1fc45cc350a225f903444a124a6722cff152228e9172ac8f58847ac5871f638b320ac711e31c63c75178fc642fd524bc97cfd6623e831571363c45ee2729311d4453616188c6c8bb04b0bdd26a90814985b9327755c0c8f8479073b8c841a649b9088388b1d9efb)))
(br 80
(br 119
(k 8 11 0x117019e8b1759a2441dfe63892ce47fc847fc7cce23247c5c90a32ff60aec45e7213330e0eff20ec790861a3cc78cac45163a3ecc345e0a26463b0d23037a3e8b1711e6392345cc3a2a93058cbdc2ecf60caa5415262edfe34cb32ee2e414bb20af76183692317717aea9261a947f8c12ccd38b885176525ee6561d144ca66182bb0e6932c2a5a8aa4bdd87058c84398eb3033af58e45d6623c8b99cd361a4c83a2e45c1bccabd60aee4b29)
(br 107
(k 7 11 0x27cab4f423aab3ce2a2769baae0b491e626eb331c738b93e18e9f3cdee23ec74f45997e6393f25859fc42c47a7d03116859e6c75f885d049ba16204c78fc5d660e63cd8f151416391f32d557a8913731e2e4748ba431385837916ab23289b1d4a18f1942d29828a4cdc0cf378bacc23c8ec7e2eab2324ad37257498bb1e2a45d1f0a92ce6e5586763c2c2056619552184655eca64a93)
(k 8 13 0x4dc11ac79ca269bd541c62b3d09f8a89f5dd247b8f741a92c310b4f91542cfe5dc945243ccf742d8ebd0f363c85122ac4864ac75d85dd5427caba48897fa173330c8f9764be0a2cc33a7cc785c9403daf60b3330e922f64b2983818e6ba0bfc7fc7c7f905548c35992324655d058ef71565988f24e83a42ab29292bfd3e48d2f1fe7bd047fa5f2563aee32bf0c38b820ea3aacff1510755aed7e30c1fd5688a0a21e5eb317ebd18623749081a49fd6623f491fd5647c5dee45c8b9174942aa0e33a4aab3fc548fac44ac8bc96a247ccebb0bb2ce2e05f934ff1d5598630c1cc6347c5c4191f238cbdd8efb)))
(br 140
(br 107
(k 7 11 0x9b28d2931e2f1f054c5d8e55a2a1f45b8ef59a2652930c75a9524449359863c453e1c4a48e30513e0fb1326671a9c4556f709badcb50a89c6a63eaae2e07d55c5d3e132b72d5de112a3818ab27a8b3051d081ad4fa60ca4226328e28f5ac4552cf)
(k 8 12 0x5ba4c8f9035bac49796323ec18baec698a54a582122b7498b1246c18fb3c8aa2e9789da2f1f6392f18f1f05490b4914538c7e2e24e5e8f7b91f45c4956f2909f5d8416932f7b9dc5d8475fe4fa24b18f905123497ba160e3fd2940cbb09fa4bdc7f87fa147b96260a3e2f1f1178f90545dee2447d16248a26529377acc38922187053fc85a49233fe3e10b3f1059faa4c78882658f2324a23f034cbfc559250f742bfd11267054f9f57623e4f47d88aa4399feef1437f89fa4e8b558a9122ab27cfb036782dc9f8299e2cdff490ff4f8fb63c7c48d8e14acf94845a8c9f1434dea2991274ad77417fc0d12bf))
(k 8 15 0x10a252b5294ef17838b77dacc5194a4f94123f0b5984d93eb72d44d6924de3e89ace2ed72462cdfe1f669a4c4a5a71f14ad71293391e609412c50a15cb1484aba374149ace2eef0bd31cb7498c72426711f8bb057645c891c43ea3e60ca521678113178f976c713b2f61623c9f3fd7611f3051f172dca494aff18f0b2a6418de9f44c1c22f218f89316e5054a22f4149a2652ef59848982bb152cf07fc0d767110b4a66a24479d0467b06923cd051ff031ff1f908779f69b0d626e3e33df6a527c22e16b35ea257e166528c1282715493f0b08ba0652244c159863c7d560e647e730b2831538a4c558b72a482a2eab22e8196a5590330553293eb3daf25)))))
(br 136
(br 125
(br 103
(k 8 12 0x53aa48183aa7ad75498f19026d6283a38992ed7e4f4b2a64b2aa5af0d1ae2ad361871b4c50d5fa3245c6bc6c4dc3582194bf24416a7bafe928cc748da1ad754a54819394661a4644d52e4d51e796390312b0d6091740c9fa32c7186154752d461a549e18f3f44c3aa54f626ab29627953c353201cd0ebf9f9834522e21c268b525a9c539264f9fc6c9eaca237473d9870d08e98731a3a3e8d87330dee0f661a9e7ec754ab4454bb2b66635c4d5038ad1cf626691d1c48d2126cfc26c9963c7eca2b45a8e44848b40cbdbc9365e26aad13631d5b0546562b9)
(k 8 12 0x5dc5c48d3351d7e9f9198bbdc8c897acd177b895ae51911e7b88f9fab58eb118e2adae35dee2ecb32e45d972d797846cab5398ea114eb98f85ca46f75faf44648acad3d4781e55b3d9f88ba3cab28e2a4954652256c6e3e17a46d52a75f88aa3d3f0995392a46446e5641a9cbb5084d4f2b12655b1f6382b48ca7aa791cfc8c9195392a45d3f509961573f45cc756c7c4f62e438ee27a812c51d5984d2c4652047f56cbc5e93247552bf7bb0c4ad728697e2e45d9630d2562c4435635f9e95f52495ae62a8f8b90d254b921aad09ea33238ba3c5e845a8f3386afdee30459bdc1663ca3d5ab123256895a8f0558ae65eb7))
(br 107
(k 8 11 0xa95b97e55ab47ba2a12f4d97e3cc557aa11ee216ad4c8992ecf75f93d42cf72656b0d117509722d2a52e61a434b95b9154348aae57ad31178a95a1e65bca42be9f53a2f155c8b91175cb3e260ab8aa52a115663a527ba6413ecf5a88d27d4eb998c1449e5249dee8b84a67e1a655ccd298ba9cbb5b91713f0d1728bc14868819ec435169927d722ac8d9d4bba5f3d14e5c8b997ca44b95621d471f54ad59f19)
(br 101
(k 8 12 0x56ac5334344a4b15bc64538a75b8a761afc5b96218658ad61a17695ac6324f4b91421333c942b169c344367a5d8a158c653f171a65f8d30a961afe1a17e8badcc38cbdc2c65615aa7172bb12b3cac494bde962ecf75f9a61872b061a849194a9c5a88d8baec139529870d939274e62ef720627294c9e1a8b92995ac632ff17a3dca9618bd0f786ac47bb0d6a22ebd050ac62e53a7da621a5cc5c86972bd252868a78bb0e4613f170c727d2659a9c234d38b96ab104fa1e1a29e568bb0e331f)
(br 95
(br 134
(k 8 13 0x2a4b95e96d2672350533473cc7994112a89adc8fbcd327510b15691a169f0ea52e1694adcc39389f2324ad42c38f92747d332a21564ca7d834316e3d9872b7fa9c2e495a65fe1fea560aec21699419435391f49d3355913504750a92e66644c35ccd329f5e85ca333324e99ab422c4c9d627475b8ad2a48c91956a8e9961842e534b1328dd05e6f714a4a87509f30d0f473cd52246539e51913eb55c94524f432b279cfc2d53e61d1c5d84a96a3accd1f4fc6532cf)
(k 7 12 0x1ee7999f49027cf37baf692a127a3a98e538bd16af37b882aac5aa3d9ea919e8f9ee1f449d9e7ba3d1f568f35084f9ee950cf1ee9f478ad0f29fa467ba5556639d662990bd7b8f35d882adcbd538990794153ea7097a7e7b20d3eb567ae42ad29938952a63e40c61cadfe2dcc32cc7fb1dee31c544c195bfd764f41cceaad474618a749d3e11f338ec0d9f19))
(k 8 14 0xff45c4e626f710b5e9864f8f71eea530d52b504fc7dee47cff11f4acf31758b4c3dca75291f4f96e618f7257172b695bfc9ea72a29862947553c7d631923e47d9e538ff3dccf19f1716e67a9da612acf8c8a713ef309f5390b27e3ecf5a848dee1ee9f63bcc639ee4154ebd11734d197b88bc8cab1668bb4c4fc154eb722e2dda68c93314ec745e0ab104d8ef172f5a62563227c772ca5882c666792453ea745e0a0ce9308363a5c5594710da39ec91498915d9dc698773da3c34a9c0e447cf69691a329f5ab3e26b9)))))
(br 140
(br 130
(br 88
(k 8 13 0x55a2e7facc1865947bbc7ba7c61847b0c9f5284f84e5de5937a3e4613f173bd2620cef41dfec718e4cc8ba7cc75c848d164391e48cff41889a3ca725e7fa0d26c76287f96eb91765b9868f1fe63845906c723d86a1069d75722eca9479153dd8e9377d5c4856e5493e29c5ca0efb45d6611e598ff418ff22e9353b143791efb63854ca5df3b0b711ec733df629c45d37479feb711747b1c4194ecf6292b4dc50972918bb33c3c8deb729d132910e2475d5385b28a595b8b75cccddf031378b9ee5c88ecdc3de725dc5d8e2462a491d766ec73dc4dea22a6667bc5d1e41c1bcb999c5d3e11661ca42dd16305712c9172dd53333dc2ee2e5b9334fae491b1dde2433b13e5994247c5ca9a7649d372ab21a0c542ee064dcbb77859adcc729e57291398b8a12cc8395bdc1e46f20d661069363b15fecb)
(br 103
(k 6 9 0x315290d3212e431c57666ef26e48d2444c857226247bbcfb1820ee53cfd22c554a4c568fb24ebf14ec5458a9cc5299f93313ea91164a67e911c5215c93f0a76bca42fcc555a522349f5cccd8303)
(br 97
(k 7 10 0xb332c8da2a19652a7252498ff65bdc46d4e7b9035f9211ee917fb143be063dd96c10c710e19d8f29779073bc49dfe1fe7977c543fd664ad2377ca54e3ec24e6731e2a16e52ef5d907206bf0a754bfd8a2527faa47f8a53fd4e49acc7db1c99a4654cbb94841cbd2363bbdeea1)
(k 8 13 0x197153dc5f8f765b04252cb498ef31cb34554e18ecb7b863a06bf093638894553ecb1967bacc33982ef5da845f8775396621c93638bf32d52c50819664fae48188ebfd664758e6b8155ff154fa854e2fcc71fe9f2e44a4ff5f93ec15d87f9522369bd4d2363a2ea11723fd43497b84cc848e8f741aa47f8ff4981d63abf81b047b97e116bf819522949348c91afc41bfd8ea162aac9f937398cb47a3632c19682166658ea9e523bc7fa9c77a4c50512282894f94127d5acb8a819682cb7b8a906ba4e528a84fd25ee62a4419622d268d8a98b215c89f2ec59b1427d7262a4c2e46bca54e3bcd75d8ff156949ff1d62c0d82b7))))
(br 127
(br 88
(k 8 12 0x13f8ea9d421ef2b1ee2b62b3714e959772986accb908323aa75484292e49a9c5751d5a8aeca54e29e82836388524c4762f372e48ea9c4982e8c28f28d4e61a0d66c50d315542ace76294b581848532436aea126f038a819cd3a2c7e3a47d0d2e4b32565da8652ef14a5a917234aa9d456942a52d67a16650cac95c5c9bc35ee48d2713790a1a870a1908a12b61b3b8a8832cc56906c762847e06779527514552e569ca6f178e8591662c98b5d063a0e562d5770d0c718aa723d6a41aa652cb)
(br 142
(k 7 12 0x196b316661a9c5fb3d1f23e504b730d96f7023eb7419f861a451f32deec5063b0dde206bf196b32ac4fd4a65b0d4e2cc30dde930f22acce1564ca56a2a78f865d445f89f255964a5de675d92b0938b91761b2dee12e49b1c24d4e9518e17e53c0d174a952ab14e23c53a652a54b0d8aa123e2851f25229e3f035f88f895a2e9594a95962ac5395219ea745d2aa5256548bf81a658ac1)
(br 148
(k 7 11 0xee53a06cb10e53acc1de1a29e06bf050e06a75faac62865a3566b710d5f98a2cd1740d3f53b0c284c165853a856631450bdc3d982a75f87b972913056e142ef32c608a523542a714e4b8a750b15872b04b88d53895b2dee126c740c3d91aef33a9477b0d422fc40d7e95047a551a30d42ef2cd82bb)
(k 8 14 0x7bacc7bafc245eecb0419969161b145f8f72ed9662b0461a2a7788d30c9f17e599862fd3f3d1396193f15538cb117659de673057645c14e4bcacbb4ab0d8aa10508bb60c7c29cbb50c55de1ee8ad25032069086330e571f5f854a449798ebb18e5b8478ee53a54a961cad8a990bb81850c55de284244831429f8a9eea9658932fccb05fa448365bdc5f95b95b14435967b8a962b0427d965f86f5998e18ecb0c32ccde63bbd262ccc727c81916598554fcf54e30cc76282ce2ecb2570d7b853b2c65a5e2cd039395195afcef5da854a0a7619275da84246a1257035d886a56a17bafc176bf29c83638bf2b52b54b153341))))
(br 103
(k 8 11 0x7d9deb105c982efa68c513f7db1d0d15a1a69aef58c7c11f5f9f677a669a15aef58c0c305de545726b85ca44d7628d718aa69aec1528ef1de5c891628ad31555acc7c7dc0d631716240d7e12a52b05de3bd0321a77a069918a46877a942dcfa5ca3522a90a9629034690d52b05af291de459ee13b77a4c9fc7c55e3e9fc0e623149ba52ef11f5f8bf62cfc37926f7488c50ad9d88d6b854aad8b171ae1d4a52657e2658a2fcad3155635c2fcd747d32132549754ec594c0d8214ec53bc29d8e106c76282c9528f77c7c538c723dde20c23d52a762c0d631d)
(k 8 13 0x3dca73bccb11f7d9de23d8a991ee11ead15686a9ccb6089ea9c77aec86a7a7b977415092f47c8f62a94628cb3bc658a177a9cc5958ef5dca431d5a17c8f6288f17d662850320663a3c63ab24ae531f538a723d961430d16a4a5428f77ac4638a2bbc2acc74cc7d4e41c3eea2c73bd7645cab1dec77b8f70651329577a4c5f8f76594d2cdde27eef17e3dbdc45deecb4aa96522fc47d4e254a75fc0c47c5d8a11f3dd2afb1eeb314e7bb2d8204cb1d4f1f063a85de1827532d4f2918e2fc50bbc77a3ecb94bdc5390347d7e285eec5548ef062ca48f59840ccb99a3e8f7790314b1f6396462aa5631d))))
(br 96
(br 148
(k 8 14 0xa724c3fe4a24aff659aebd1aef319e3ccc502656ec579cde1a4760eab11f6282f4c350bfd962c4b730ccf285df2322e0bd92bfd960eeff4ac65bce1a14265bfcc324a3fd96bd8384d98a50c5c61cadde21a92892942b385af447e2e23ea586bcdaed304d917376b8c5434b723e40cef5083ba9c4aaee1a07b28cee5dc344ca4a53c0c2ed42ef62a95fe504a140c4ac7c308ee29485a5447d373bb15330d7990d21b1f0f3869de47c39c95af0367afc19f032f5ae778bd35c61bbd424ac5bc1cef5c84c94f031970712bb28a7b085896f2bb692b91bbd8a152a12f42f45eaedfecb0a75e98a50861a845bb16565dbbc778b98189fc0d9e42c935eb5e4b05)
(br 144
(k 8 11 0x5587d943554957b1711f41c5eb5da65fc2c47d7e132bf17a5291b2e5322e616d36bbcc3155623ec511f8bbbda64749ac7c4754e43533035f9032f4aa8c52e69a5ec5c46d2a1273762c75f6cf0a7176c55090755862c7c45e3ecb0ad5899eef16262c1da624a8d141a4a94628cf31692436068fa657eff14e678ef19ea956853883bfd7699508d716e5886baf59f371f6838b733e4b1b1de2860eff4490324c81b3c65ac45895667aa45b881bbdfe2fd0755a658a27c55aec83c2c1af377d8d73ee06cf0930cb035b90367b157305)
(k 8 12 0x7bbec255f7070bf3bcfb818448a92c4894dbbd7a47d0304cafe06c5206d723681bee3acf0cf6297e050a657e69c6dae2847baac23f354cafe260bf62d047b99f3586bcc6b91d4d63e5090d21abf09ba657ed781907099225a6d75ec2c32d03569420b15b99f033bc77a0681628b33bd034d44f92627d961f6cf81a0435d4e3bcd73986796e6ba6d02bd4486bc0cbd0d7819de5ea84c54c85b99e7bbec5097b071ee40d9eef1eecb16267956c5548ef27c5b9074f9df333dc5bb144ce06cf12781c2d7305)))
(br 92
(br 148
(br 130
(k 7 9 0x2dc40e1633d0b0a15eafe4a126f314eb795b5c4ad4e2c4cf2de6650c19da72b2929fadca4b3e4216e9ccdd311625bcae46ef0b331e1634cc72cccb7f8b135c6bc2c2c4a750966ff5e8a91aeb31253f8b3539aebd558a72c477a9242cb35ea445eb5d6f07)
(k 8 12 0x143251de83a443bcb769cac49526558b72ac50a4da6d71ee838f741cbf2dd225d8d32fc4bda65faddaf0b25634c499668d488489770d41d5621a83a0c508a75fcac558cb9190d3bd076997e915e848aac3162e869de45e5723166659178f9477794783b4d62ff0832456a137176988148cd32fc42d02b524669ac44d97ebb868912fc8f91748b4dde4350b47d1722e9ba06b52065eafdaecf0cb33cbf22f238f885adc5ab3c16f2b47e4613662aac24d42c716acf9b8c72d467cfc50bdd7e990cf31e4647cb733da6b1868cf14281afc469174cb4c8596e67849c5d1a206bf4ccddaef3))
(br 144
(br 130
(k 8 12 0x2560bf27cc30b1654889fd95264fb3c67b164ad70cb11a938a98a4ad1712681a8e69a64448c72dc970f6499a6a795b1440d6e2dd9669ccd6226634e2f491170367bbc27d4e5d8bb29c5da7c5398e4facab15081069f99ac5962ccd70d71429f269fc6b8d320c59a7cd73fc2c6393eb113ea194213f0b59a9d7b070bf8a869a5ca7246c7588d72fd5625e9308d3f849d7d1669c545f858a2dde97ccd6e4fd371161ae8149d249796226d226baf445cd745c0d9efb)
(k 8 12 0x2fde647d0323e2454e4fbbc81bed9e8d062d35fe35de61a68187da6cbfa6d5477a3e40df68d67a647f863d95e632c5099eef91877bfccf1de1968b19eef99856bbe2f1519ec56991f40df6b11ae799fe508379331f2368689f9290d4cb3c8f89f5399eff13227d4e9288b4fc29e8f0d26645932d7aac2d7e436464550b0b183bfc44d0785adcbf22e2845fa6616d712226e1acf698d7162978b7013eaa8d4dc5d226bb3df6bd))
(k 8 12 0x10d26b1f0fb58c0c468993ee5e2653e26d3312e53bed62bd1036b889a3eb51375ab5d0212334e3e81cd53248c86b4d6233c69c4c4fd0da3815e6b2548899106a74fafc27d7e26a9169c1c4cc8b29a9aa657e26b25265a6d75ec2c1ae5f8d32fd9f2546869b3cd72068fafd3213ebf17f151a612e995fc2c899a60b74d93f2512e995fb3d7a21a994cd62f31767b98a3ec77bdc33cbf818cf206b71969f77cce46162932dc2dd8a3bc4fa9c77bed634712f27d021aefb13e58a9d7a27cb5162a781b3c5b99e51d5f4f8ef27d63338993b17ea9a7e16e9115392a7e0e49d256baf454d4793c0e1642c67ad463903679036b8bd838bd24ccf2dddf6b0b71534faf60e27ccf17a8195f4fadddf3319e206b7206cf4688197acfa98b73bccf58bee2b05)))
(br 88
(br 148
(k 8 12 0x17b051179ba842d4d37f8f31f66245c34dff0750b2c678ff6984092332cfb059881972b4998691c1542ef1e60a59bbcd4241d1f45c41942ff6984294a5da8450b4dde16447bcc63916548a723cb2ff085294b57f8c779a84285fe79b4d970d18e29ccb7f91719632e56ffa08c729d2b1fecb91863bcc9ea56ff1e6cf9b859bfc9bb3da619e9b2845398e26ccb2862f23196538a9678679267fa252b63ad459b4e3e28459bfc858b37fb4c31d4231d2b65c160e186a1081adc45b2d12186a132e0e40d2303ca9cce93126b7116cb10650b0e570519647ca161847d47477f91f67b4ddec5)
(k 8 14 0x839de31d97050cf34d05778295fed36585bc1423f1b31d4ecf7da243ccff559f629c7facc7fb2da70d11723e81b3df61de9326a21667cd477bfeab1f14111f4fc5dfecb698d32ac34dfe63bbc5396e639de67bee0aad216799077f8a0bfd124c8fb22e7fc1c7fbbc8ba0e779077f8ef1962b46777a0effb19073bc778c383bfda7398a8659de53bfcf31077f98e86ce54a13227eab1174bd0b45a7ec73fe722669f272ff65c1c273557f883ce58eef82a8447d07558aab3df61de9332da63bc63c2c4cbfd42236b733cc718f0716e678d32a469a25fe48c49ce58eef08b2a58e7f854bfcc777b2e0ac5))
(k 8 11 0xa119e8391f41d8a6baac628b7142c333ddf050c362a1644d0d678ab30d421870b3ce3e285252170d5eafc3be467d85bbec5e997070ca62a52ef8292942cc30ca2aa6586af57e20eb335c4350735e16bf1055f9aec5559411325eafc5e94982c1c619055b8a75fbbc2f505538bf4162acb7f848c755eafc3160a287035fbbc5fb5c1aebd3166e2fc8eb155686bed9e8b0c555a463cc4957a264bd8fc2c47d8627c755ea9c47d86c52aa133558f8d749491c357acf5f8c30bd12a24d8b498eb3df60cb13ea153c1c67bec2449367a0e65b160b1b)))))))
(br 140
(br 101
(br 88
(br 79
(k 7 12 0x9908f434993c897a9a9ca3cdf17153938ef97856d4345ce469ab49929dff1517223c21a8483638b9434d30f241b1e4e444358872324c52a221e526a121a5c9bc86b4e2e4bc4349d2e486499a7170d39cc9d57778430866f20e0f33)
(br 119
(k 7 11 0x13a69a146bb048ea568b2ba176ff1a69393a649393749e3a95b0c0ca47cdd2761856d044795b377f8fb918ad1ae9316a37aee5f151266182cb0c93938c324e2e1948f2750e4bc6f25e8724d8e2ecad18e5c95a8b2756f33041ccd1e23c9d2950e21c41b1c54df641a3d262e449906c70bb4996341a3cde0c649a3e2e24c9d6189ca96b1cbd2b27256ccd6ef7)
(k 8 13 0x650e65cadc599295bc1cd722ef713391a0e126d72a2bb8b85dc5deec716657e562ee062dc20e672321a474bb5b8bb91c9d8e6b9ee0c719e726b85b8de49b1d77510755b8de5483c93abb63ccc318bbb7bde2e8f05294932acc5491723afb59a3dee2e5211264487bcad1ea915a22c6f2568fad9265248f7bacd6e1bdae3dcbb24d3305aa94a143899418834993ca4a6a0e68d20eba20d1618c30b147b9c56a17751063a9bde2e2929aa0e668f26623dee2c6f741889a3d7624ca9926f76b9bd8f2f14e2dca716e93c3429d5a81c5450c5686f9ccdd2b86bdd1622422d298e8f74a656a72563dd068f54820d87270bba8c5cf70ad45849977277da2e8708aab67ba2cea22c9356adc93a6e3de5649c2dbdcc53aa9d661239ca342354e7b25648cce56a2c3de5656cf7569768710e1773b37a0c284c5958a15d86f41a4d8eff)))
(br 97
(k 8 13 0x3c90760a7c46d7ea9056a857e1574ad1641afd521118b8831e64e83aa4c14f81953ec105d23c872ca85de9d0ff29d82256bf2cd422dc41afc5f9fea7548a1256c177ca49593e3fe72328ff41c8393abf1161451249adc7fa9d5a13a53cac9f25e5993f0708f3592624d3e53bfc8390e4e4ce49d2619c832b53aef50c543fd52c51fe17ea13061a3fcc15981d61b3916f2f15a474ad53bfc9989aa2d5abf54859cdd0d273313041494e926ad43a85def7)
(k 8 14 0x15af72ec49a2a6288f256837baa45993e2ccef27cc74a5264746727d4e29c4687949b1c0ce8d8b9032cd4e9f5d82ed26c7628b322e97a56c72a29cc35eea10a14f83ba9d8a2ee522a5eec11ee468c79793e27c7313e13f518ba3c265258e81464a889941aca24864a894f87b3bc57e26264f29f4bd5a9d282978234ca618eca49583fe82894f8779fe7b1fe9f08b266432f56c547fa1a4bd419588914132984274499d61a718e877a567b12e274889cd1649cbd5af754897ab43b8f6484ef45cd69f126275af2909bc0e820d79b9ff41a489f23643150ea6bb1421a8b2cca93a87fd0469cbe5656bdd72b7)))
(br 136
(br 103
(k 8 13 0xa927e8b98e95ac44590620d864bc63b0caf93945ac51e3dcf6a110660a0632423e6aa6aa2b163897ccc4ba5e7515b9aa8a9d13f9998697d4552ad0a918e86a7495ca4f609326ceaa931e5e4cc23c23e667d8988353a753e44ca715d99bec2568f8b93353a7c3ee722733395a2d62b912b508695c895b0e0649d2f13ac3073438d223cc23a8c34eccc998398ef3f97b2469986434c3998348b73ecfe532b5492716729e4640d0d9389d97d4491bdc4884ad0d3da84515927d3083ea3c348fa9aab53a0e6ad3044da6ab93accd3ebf172050ca67f033da5e5885cd0c9fa2e86d453ed7)
(br 123
(k 8 12 0xab162b70b7a1a7c14eb130c5ba7e4e3fc9f2dc4f93958a3e2e2dcc33fe86b31665b8772a4c72cd8630c30d06c724a5b986b3978324e6b730c99ae453a4ab34fc1c2a4ad619660ad27552c353883b0c7b638b7058cfd8f2316e1a5922a73918e2a73159cfd63174785baa42e6721268f64ace5efb1535596e14e3093aa9618ab5d8a9c9d1b09d284b9b8ccc6393b234f848c26ccd8e7b24e1f64610661276669f1fe2a4c22a53ac364afc93a7e08f9fac64624cb108358b1e5e24f530c231cb958cbc4bcc258c8d3ed7)
(k 8 14 0x7f85591e9f3fd7e6bc0c2c49d979feb307b2adae7d86b9f73f2fca4cbd5ac70a79f8c356c2cd3e61a9e4f0d1564f9174bc44d3e9d08f8693eb15b889adc5749f89ac58e0ab23d62c77d8910ab58ab416ead4e94ea91566196e2c51f0d25e538ad2c664a3c2e51e23ca141cbd62172c911e97ab50d4eb1c6383c91641b1d621868308eab4e8b1ac44b9069d5ca7e0e4344fd86a931d2b10d31e4e2e35383a7c05d43906a9618c395892a56a9156c76487d2566996e608750fa2eb0d52ad2e43e87d48a56c94fa7463863a1b2741c49d0731cc2073429f53ac94faed7f33053ac4c37f8ff29cbb838ab192c715d58992ff21ab75c8c30c797986c929c64956bb5f82858f3f4bcb725e9327ea70b7538b759897891d767e9963ac5af29)))
(br 129
(br 96
(k 8 13 0x8ea9d56bf16224c2c9fe86a9e3ab709311ea75bb5c86837aad7e11efb44e2e435ae7faec5990d538b311da1a9dfe4dc6b1565bb14bb11d5583fe869dc756ea75f8b12dcc30b730e56a72ae539864356ebb77853ac49fa6e4dcda29e1ab76bca42e447b156e27c3b90e4f8de3266eab06f4e91d325569badd7e11e53b0c5653a2748f2e50dabadddf330c95f845adc5ca7dae276a0add3726f4d14e4356e20c5bcddaf5777c2c93aae55e6a08f4ac8377d5e664cc53a66bf19285841a9c419de66ef14ed70a75f9f66b8ef85d349aaa6192fb35ea2284bf256c526a36b5e53259f8b908b1cd7e5cccc54ea25a653251aefb1425656b998d7948aec7616a70b999a4a2fc6f2d68313e8eaad4f2724a2c51d53bfe86cf)
(br 146
(k 8 13 0x27e9bafc08f1bd23375fb0cb72869bbfc8b84f97eab3267e7faec2e49d3158e16ea9c9c6196e2dd93375f8b7054d1ea16196e9d77ccc1865b993375f8932ddae12210e2cca953cfd42c3122b7778b714ea115750bbc324bbabaa2bf7fca41935d193515f8c928464cdc6496ec72762de669ba75df0b0c77d8a7122b71272533f48a3d7e1228f6293f0735fa755a49c5487d4eadc4eb5c4ce4231c7da76a2ad64849d334e8b716f299fa44266b74ec85724cd4313a2aea33f0bf3bcd79fa8c27477a9c8735e7e49c94aa73f998939ff43226bf3ecd7a8a3d42cf)
(k 7 12 0x22a99aad0b216d714eff13f5a9f64d4b11719aaa4ff53b3c5397632616058c7652a72ec5c88b2757f339385cc54c513eb129cbb2bb0b6b88eafcad10b5f9aec91aeb107145ae59e33c2c652476a2a77f85f9aecf26ec52561ae9329e6f1526e2b49fa6eb327e63a6eb177c2e9ab7)))
(br 80
(br 103
(k 8 15 0x13329c6b98ab53ecc313e174ff24e5664aa45aa666198a1933f7db1c30d334fc345c98a5f98635ca4afd3e18a5fc741a496919fe49cac5fa7c5fb255227c8d14a46b142a2c39fbed8e18691cfc4fd2691bdc319864189d3dcc7a4ccddf251395385591f399b90d5f9ae29c9123a64afd5249429c8b11715479ff3977a8c7d852bdcffa193730e3616ad74f89b16a8730c2d4c39ba26931fe5189f13a8761afc4990efb5488f21c8310e47bed8e2427ba674927e7b93f485334ec94588ff31cce2d4fb216c39f88324cc37bce5dead14d1565cce62e31495a723dd92fb5491722e7bbee1a26f4511a3d92961cfc44ce5de46cd72e495c5c24e5648cc926691cad7ea907fa35461bc8b29d060c27720e664cc4ea0c4faa586ef2521271d27c835391d27c9b9de5b2ec295064fa2e6629cef8bc36aec1)
(br 97
(br 119
(k 8 12 0x7faa69d9fa6e85814f23aecfe53250c723ca35886399dee1267bcde2b39145938a9a9a6f4a67e4550b2b2a2bde6f0724a978b12760e09963a672f0c999c1e5231d37267078a8892532518e2755b2f1374ccba4cd93077bd247ba668a8a32b6722533f18f330837bcde0e19252ca47b94e4a51e4cd0b272f763a6485a8c49d76538a799a1629c9f7bb06ba1772f41c949624eccc4de0f1518e4dcc75693783bde921124e926ad13785a8c53b055357)
(k 8 12 0x3dc27deec146c7b9fec511e152a77f9156385498f3f4bdeefb053d4c27e4286d164e4368631c8698e8f3fe6e31ca914e0de8b2a6b6c50ff32553291526393e27d4a648def79f8ff2b64dcd641b1c2253e6393f3fd8a53aa6ae12f6393f331526393ef722a4fd2f7bbec53838b25eeb3a4c1c2449f324a326627deead4ad5241c8a864c1e669d09b9fead54b14123075493ea715a474c92b5524f93759bde92bf))
(br 85
(k 7 11 0x35d8a7bc5c10b59a9e0e7b8c52b47d98b1b1922c4c537c1d8e31cbb167293ddaf3f1256b9760f74cb5cacc1d4e0c948e36d711764c1d629f20e8a89132463ab66649616434c710b8698ead35d8a18283a7c9fa0ec75d84758283c348d87383b1c44d3383a7d4e13e64ccd2323691d25eebf1624988da0ec72cd4e17e7da0ec75d8bf2cdeeff)
(k 8 13 0x1827353bbc7b87353a7c6294e49b1c41d4e7bacc41d8e77966bb20e3fc24ca35c9fe1651f2f41dde24c49ab449a8c7b8995c9238da7dae1dea30fb7b9ae4bddead09f53885a2e4fa9cdf070bb27d0a2ed463dd5aff59824e9224cff41b14498934cc49bdd06ef246544f749b5c4793322e5e4ccfb918ef3edfead2267d86f3fd662724fa3d271b1ae419334f88f1bc9f528b306f9da0dff0763ac47d90b3dc3388f7ba648b8f74c87b27e670706f97a163d9334fb05de24cf742cef0b9859ee9f6b91542c308874eaa44cdee4cd255da7c99976859eeef5f8b1182bb1de3bd072e62f0b22e7dbdd662ba9317e3dddebb15113e8f5d89385c943ed624bdeead0b93ecb37b8fb5892f49c6c2c4bb7f917136358bf11eb939907334fc1d8ec9))))
(br 157
(br 88
(k 8 13 0x8f20e66c716e23d8efb10d5b93e08399c1cfb63ae43ec831064ad268f63b145b91e7f9524f89f4fcff46c3990613f3320d0b0763a9c11e37cdd6e315fe11ec505b4b9429bc9f85c1e2e0ff5ba4df616f2745c4a50b0710a60a569cbfd4eb322e5392f37859cbc8f24d8e29c5c9070b4fb5c4fcd34c842a9e0e608d7086a42b7a086713a329726f8b90734acc2cd5a5145cce49fc856e938588f18227d5ad320e20d5ac70d6218fb49ade66ef)
(k 8 13 0xbb18e598d24997653b1429d8ac109d5f84797f1d20d8a41c53976ff27ed71ae8388b53976bf0732cd334554e41d769f5c85d98aff27c2cc8f8b8b37f93ea721662976133264ef0d53afd82ab1de2fcef9991d1a69f0ef8eca54e27eb321a9fafcef8587fbec9498eef4992f2344ad5286ca44be43151f6839de2fd073ec4ebbd2223cbf2432f13aef568779ad3f3322e4cdde4e46b8ef9cd04aa8ef9ca461a2ccbf3be430b5c859a567791d86ca44349f5c9214357e2349f0734fa9c378a6bb77ccc27dae4346ba4d662cddf0b0de2fe420f65844794f518e9de1a2e4a714e9359b1582b70c7839572457e20e56b1cab922bf242b7305de2fcd717e5bbbc93948d724e2a27c4facc41e6692afc1229d998b360bbd762e44facc45d3ed724abf1ae27eb383921568b315290a4d6e35cb360bbe16c9))
(br 164
(br 88
(k 8 12 0x2ed8eb929cd725e8b9fe27e379fe4fa9e0eb325e83a72ef09f8b91b4bcfb638b716ead29c1bd2f2dd724fd2f56b1c97aa69f838c730c4b93ed3246b70c72dd732f1062dd7245d5353c1ddf3318e31d7231c63a9df61a643586ad187070fb91986b77783ee46c72469f6b92f0c33ee7ea2c1c7f8fb64c6c539868b9f73959bdc7b88f27cef28e2e3bcfb7f8f7266ef0779f6f74ce73171f6ff5b862cdcf72567dbfe363ec2268363b142de527bacc25cb75c98e4cdee1f48f2ce52ef252264fb7bb5e5e93)
(k 8 15 0x97a82b75fccd152a2a0a2a9488b9ff512249d4552961a9c264ad6196ef7041a64ad3088dafcd348956122f7242236a73dd22ff61b140d291628bf5b8751227f9a55acf16e30cc72ddde23a9ca5697a2a94add663bd5a1fe67a458a930b37b8c53de2e11b94a2a7bd05fe4f8a0a75291de639663bcb397bdc97877d05170e662cbe662465277094cfcf712b7ba67173bc56a56ffa091b4ad154cd3e1f7333dc6bca65e935b921242751213d921979214fa4c63893909a59eb91325f91719ec75689c98e2a4c7a8b3c56956639662fcd725e49acea2f738877ca44f88959bdc2fc9788bae53eb79990745cef5d93354469a724be66b767861c1dee770c725eef27d7222a94add66494b71ef2f6ba4d2213f0717d568fb5bbbc42afd1516641d7e25e9d77aec35c2265e775b8779af251af1756b3e42c9))
(br 73
(k 8 13 0x1feb723ccf060cce2e9f2a45892f27d6ec712745d8233e361feb733e6e1ee8badc54d82cf95c345b96214ecf6080f31760962b73fc47582cf86814ead48869cad82cf54899086a6d6e910a72ba834cac58ec524aae8da42e6a19f2742e1a041d75632f63b5c28d866396e568d723c63936b72b592266aecbccf2ba8b90b3de82435322454199add7223caeb5c6ba72a314e4791542dae34e1aad25e8b92f23b378591795929172978987d4351399add62ef)
(k 8 13 0xc32dcc911eb116eb935cbf09ab044ad82f75f8c12ba9aac458c2dae9f091bdd7e6b8f742cb75c87b9b55d1ee0d647db667352669aaba45e0eb928236a6aaea16d758b1c17648d4e5bccc5596ef75f9ae2a67fbdd0b2667b8d785add721fec727c5b8a71ff0720d8eb9216d758c341230b26661bdd6e10b8982ca748f26e859ccb913e85c3666b70a989d9a9654ec360860ccc4893360aec2b5864ccc35b86126299a753ef71ae2e5222dcd760c2d922eca710627da661bdc35d06519870b1765398e4f8a723d86173135bccd62ef))))))))
(br 92
(br 136
(br 131
(br 88
(k 7 10 0xbd1e6c71fe11ab35b93ea707fb4cb7458a75e8ff0534badd8e49c4d88f3eaeccb12eb74fccc51d56116639edfe34c99a428b31ca3acc28e3f32cfe9798d6efb2b613f474ce6218c8f27d33a681e4973195735266456beb70319fe2a12e6399b4e921fe4fcb4398b334cc64f89f65c54399164f95623c9f3186369ccedb17)
(k 8 11 0x45c3daf4599168baac6588d7da2eb71423e8a145a2e9f2a61674924a8d5b93e21a992ac7dadc436669f3abdc2fe1a2358e2667b648ff4bc79a34639ed7a1d44aec24ad47a498c8b9f64ad0f3ce4a8d21e7d8a92f50d999ed6e55cf70f3658735f907334fa740d33491a8b2f4a390f46acd5621a8b2a4bd2425497a3fc8f1fc7759a356e4941ec735f9563a8bf20d3b330e641967154fa9c1ec8d6387b64917558a749456e6a4dc5c92bdc8bc543984da64c618c1dcc639a349b26a9d79ccd3ebb))
(br 125
(k 8 12 0x933fcab081cbd6e4e51b4fcbd6b8b76392b29cc77fac415b035b98e2c4a721a24e56b70f65bb1dff332565f849ac4ab162b70b795a3e2e0bb5fd25ff1505262e86ac4bd499565848d18e86ac48f21abf22f2f5bbdc698ad5485b9522a6cb2b2ee638a935c4db1ecb3f25a2fc9b9990320e5615a97152a72fc9b9a90d1035b9a68b136c71365689d95aa6cb473d849ab49b0a3cad3a1d5368b0b7136b0d1caecad3abd0ad4e89326ceaa99789740c95a2cbd0a70c697958a3b1d5b352565694ed312e31cf625ea3cad16b728e2c669d262e0ea31add165ea6d62cf)
(br 137
(k 8 12 0x17ec917eab1365fa7c5b94e31c9f8d34cb5c5ba9cfe2648b16ea72564d979938679ac5d3eb1097a753e5592f25e9f638af827d0d31a757f2702cb24b1a4cbd6e1fc8f0ea4693a1fd62b707f608ea5895f2b53a9f8bccc7988f5b92b1625b9fdae16f275f89313351692274d72cebab797ca449d1e12e5ba3d5a2f49f5f94717f2f3b831cbd978bd1dcf649d3e9d92851d2f9a9a67708f93b1c4992e47aa41e4913a8869d64e54a7d6a2a4b127c4f89d5e87916c9d25d527b13e19c835889f2f41e53aa93dcfc2567b54883638478f6792743daa53f27538b10d3a4d9c4ae675d25e19c9aa3d3e58d6e2ecf)
(br 134
(k 8 13 0x49d7eab0f64f8d317e7b27ceab70c73fcbf5e88bb2c93afd3e29ccb26c4b9a72b0754fafd6e9d0bf559274faec3d9e65585fc9cd75b85f853ade567b7fca453a561339396f2b63815f3ca7eb69b11e0cb2de667925d3f2b8b8cb18e4b94e3893325d6f2b7f91b25c7934d2b6bac43cd7a559433cd3e14e659aeb11ae9f568b73cc8d8638bac48da2e9f4d8f32ac79adc50c7507d1d56e9d998a198c8393a7d7ef71ae34d275f9652caa904e9dca79fb4e5622c972ac3a906a7a184b9067726c50e4ebf24ed728e55c4a68e9fd766649c1e54f470a741cfecb2b3d84ccf2318ff2b0811f64ebf26c152b545ca75683ccad1e23620d5d95d1c29c839597f333d9d429c971595764e9aa0e5622d35107275fa753e35ca724653a2e9b0b725e6634e2e1e49720cd353cad62cf)
(k 7 12 0xb387adc43d6e2de669d2ec5e88ba756ef726aa4a06207293dd322ec81b3d6a206147bac9d3f5e9944f92363ab54e15ab133c1a74956c562e13e25c9f4ca2e0f29f4fd4eb1162798d349858a9d6f2915f5b96a57d498bc541ec9f2ca4fa2d4e13531a7d6a8bb3e561358793534c5e966b79fca64ad7)))))
(br 144
(br 131
(br 94
(k 7 13 0x1ae5b97e4fa2c5492ed313f5b87b20c8b5f93f0b2668b871041a7d4299585162647d6986ba8eb594394cb45b9066b93e8b146599073f1464cb4e167f2c24ca5220d1785842cd32decb0d9989f2dc2dcfe51d7e4fc2e4a9d099698f320d8e6b865ccd3eb11fe4fc9fbfd0b418b7878832cd3ea7)
(k 8 14 0x22eef5db24ab26653adc5998e5d88b2cd6e177332cddeb116e4f89793eb7998b7539172ac9f5d9dc31c77a7e6612f27c3dbbcd33bccd6e0999787351d331332946add8a1ec9f13eab5d8bb56c8bd1c5b8b76393f33588c71ae6f0c72ccdec908b5faac638d745966778569933f3badc92899cfcbb3ba7e172d09f5d84faec5993e9393f85a9c22daec555892c2c9d25e3d8c78587b7793ebb648ef10b4b9473fd4eb335c859fe4cde6c70ff4ca7d62a10bf25d3a5d93e13e9909f4c9fc4c8ef4bc9f99a529d0979790f46b156e35c798837fb1c0b2d31bd16116598c67f4e9334dadc99a7d62cb))
(br 119
(br 91
(k 8 13 0x4dccc948c69907fd34569372f99a744be66cf12b4b92b4cb1428d4385853d0ccfa4853d0ca36283a9554e98b4d4e4a1cbe66772526790b4c897ca491b3e9256c9db0439cbe66852569da6622e95a5ec618a8d9f92b1173309f9989f2c656634fe9a26ec525299b241c5164c8fa2b4a659a56970add858a55666fb97a4c274c52c68e679474a54e2d6a7116b1999330e699858678cfa498a8b08ba1ccc4d8936490b5fa6445a66fb97c0c499294cd3a12b4b9169925e46a758a11a9d22d62cb)
(k 7 11 0xa127c9731c31d26d7126d31a625d766b893136a1147a48cad39ca8c4ec934b8a3a6697a4da6ad12f51d26314997f8509a6936b819e56936386751cc735cde265174cd3ecb1a6136c7498bf9983dafe164b49d206675d90b063d265ea1ccd5ac9286a49498b82ccbc96d0e661a72f50d034b5f60f7331164bd364fcb450d1653c0d82cf))
(br 125
(k 7 13 0x93196ff1ae7faac658b13fd2f49adc53853aad7e32d1b0f68dbfd8e2bf2717a498932f6aa31bfc40c2b48e5f9362f4a68baa9392b4c72f5bccc2b4cb6b858a8ccb8b8cb2065ed7d6e32d7e16e69ce45bb2dff1514e4b92617a892fe6a4ad1a4bcc9193654d869aa426d8f2d40d5a1ae8b049aa54e6bd9503609334dc595262457a81a3442a06b110a498d70f64db257a81cbd6ecf)
(k 8 14 0x2f49f25eb72ec5061e43d2b2ee5ec51324f856aac9f2c54e1e6b332ca77f84da17251fecb13f1b216f36384fccca7094d0d4eab13e5dbcc93c2d7e32c318de3a93ebf0de5f8ffa093ea71393dca49ca562cc7787b14379a6b10aaafe4f0b5b8b726f1b26ef30d30d379a0e5651c8d9e7374d81d50a5696f1b18242bcd7f3304fa0e5617a95d1c204bd594f7374d88524e8126ea389f20e4e692dd7f251825b8bd0696095b03a189d214bd0a934d5a6992812e9395a7e9bd94428b156d2636a767c3433cf65893e978b73cd2f858b127d0b0d358a17391421835b379a72f8b8c534caec9c93c2c85bcc67a1662c6e1a314cf1e64e52f1a6f34993e5bd045d98a34c5fade52990c56796ea7959270830d3a38bd40eaa993088317e994e9770b15a5093e2deca52493a16834eb3c67b164ad7))))
(br 152
(br 131
(br 94
(k 7 10 0x3ec2cca31226bb4cdf1716e928b753ca43ec3793f17a3834d32156b138c5cfe2acb722659a7d4f1517e2acb73f8f30a63dadd3a538a39fcef1bd621745fa644eb2c26c8b5387b22d3ab74fccc5f8649fd5635cc919292cbc2257e53d1cf627e5fa2c9b0ef3b8f69d29ca39926b9fd6e22ca3153929ec2f8c29924a8b9753f0b)
(k 8 13 0x42c2ecf7978f631c5d86f45cfe8185b248588590b5fbdca74590b8b8f742d66ab25e53a662932f7b81d5031727e5fc34ef85adc5ba16b59f69998e2ddde3cc31aac69a166f13331ade1a2cc39a048b0feab1a66392d599166f1a69fa8a11e814365a6342c22d6e698d377cce2eb110b639334f87bcbc7b166639df0b0d7859ee2d5769f64853acc7b8bb3dc3446c5d0b0815da7d5611a4fccc94a9c40a1ac51de45e7e2668bcfc8bbbe5b0b5b9dc06f45b158e2ed3e11731acc9f13e639176b9bc3cc9f639f628e672eca6b5c9f8ba056214727cfe53acc589334f840916bf27e170d09f85c5d56216c7266ef1de566171764a844bd8e4cd3e45cf31bc20c6f99a7d6222a7f22a1fd8a25e8b1fd634724af721a5f83aa34b17789d4fccd6ecb))
(br 119
(br 91
(k 8 13 0x22afb45c2f54e8a9ef4122a678c97bcbc8b9ee9f1179c92b42996b1113b59157d97517f1514387a56f7a08f74f8cf22ef7978a722c9332c8522f390798b9f6819969b09353a2e455f72b58d24b0a561632b1dd4e2c495b2c519de2ec50c54090b5e9291170b3b90f23451d3935d16399bcc9449153dd0b23485b25360a75ea34358b149865cbdee979589fa5a81c2c65a5f155fa641826f8b8458cb54ce4859629108b9c9829f0bd9cb25120612c4c14f9934d2ceaf917456c6197177b983394d83bb0491216c90bd1de269f5f813d7f4757c32d62266ae9cc54126b14bc5e5733)
(k 7 12 0x9f9a8b2bb2564db1c49b4cbf1175d9177b93b24d0385b240ee9326d8e5f88ba6c9369af41769b50a06224d322ad71f68b8fb45dae45da7394989f07f24e5ed32fd7aa318a1768d0ee1d54e7b0ba919029f99b044c91713e998a84ea7e662468b8794fa2413f338ba6c8bcad62cb))
(br 107
(k 8 12 0x3dd2345432e2b3510f32e6a27cf314eb7958f314e92ade92b310b568fb65893cbd0b6489f21662c94629ee85a65e6c71268596242d3e42de614e4cca4c51125697e40c54628bf4cc2d6e2b4c13cc3b89f5f95b2567c0c272b127297c2d32272b133d15a48659bcc715624d6e65a04679567762c5c264a75b8992165b99ead1762756e2759ebf9286299f5316e9f19f0b059a154e7d87934e2eb19c8629ee85a6427e7f2579c344953a2254e27c9ca9ebe0f6126cf97a749f29e924542fd3a1069d67c95e627d2909d27d13156592f34c4f9e697cac24e5e4bc8d5bca45b93e87a5e1ec6b5fc2d32bd)
(br 125
(k 7 10 0x2c451d56bf19232d62c7117434fe81a5e2c4594b186a072799832d63178aadc97917659922cca95592f25f2b11eaf89397c5c57d630d5bbdc639ee9ba2e2a463cb4a1c0d5a4351728e8bc0d824aca39630d11a58c0d175b84ae9250aa4bd22e5bc0e5ecf)
(br 137
(br 103
(k 7 11 0x6397a81dac819395eadc81b049aa1638893549a640cc72a4d3b5ad440e8624c63a1a770d39caf4a3c0d6e60ccc3d96e2a73f51cee29c50a5b274f8811479fa84939659fa4d5227ea72a7272de06136549494fd3ab75e820d3b2713a62acb3f63c9417b555345e858d365b5b5b84db158317)
(k 8 15 0xcb0f33796ab30bd55a9c9287f26d6253a2a9f1565e8ad264c132d3342d3f1711e6495a6592b32cad13549a16c90ee4d996bd978ad22a99b2d3e093b294765a4b2f2173f27de6c725e29c9d4f89f85899a7c5ec2d920eb0b2064faec40d5a40d82a7559152ed0b79afc0df2f6383bc3cbf81a1a24d031493c8de69b2c4ae5e4ae1f2921e51e071518e8692b65b1417af39fc2e820ef0d2f50309395a1a8197b2728e292a927d263b96b8197b0f53825e772ce9281c3d0b18e65a06c592822e1a81afc57cafa7cabafe1a2fe07274fe6655c9340ccb12dadb14a68549d491468cb5895f4fccc5ec2e2eb7))
(k 8 14 0x2f443e527b859c3d8ab714e6390b5f8c72fc9f65885ab49f14e4fc3c22ea9a3d576089f56bdc938c15392585885c95eebf5587b8a38bce48b98e45deecb5887b14240a7c4cd174fa164496234c41cdc42afe4a40c92a66859de86ad0ee4fa2e1ec9f5383da3c3da4c3da169b14355e668ba7d02c1679171d4ad4ac1dd8a34cb350def0f26e15a9597f33939034ad9e24b29879ec8789595a79a19332af179cac427e7726e722873f33d5a51d7f0b01f55a7965a7249cab997179983cc95432fe162fcb324dee9f5b90b17e4ae7ec7056cdc42e6e9b2165ba6ea3afc2c68f2b99b3ca08679ec9f92c3c998b711e67ac45496e9f9590b21e9f92bdde70d))))))
(br 148
(br 146
(k 8 14 0x33c46a16b707ba3d7e214bd83aac5f96e85a8c639ee4fd0f1ed0b5b83da4c3de1a8516ebd67a6c6396e33d0b146b73e91e15707216b759855c1d8a28cab2dcc51330b6bd8414eab2dd6633cb76389ab1c85b24cf0a99fa5613a7ba4a1ab73b887adccf25ec716f0d1662de56d749855afcc733c4be26b71e667853a350b5bb5e06216b719e6390f4bd6f1310b868b759c1c2756ed75ea442fcd7868658eec5638ff3dc81afcd755865bdc49a16c710f85afc17f0b4cb5d7a0c55256681a0424e1e4ad96a921e13a59c3e264fcbf13a53cadaebd1fe7ba7e1cc771bc7b87c356f410d78190b6390b6487b3fc639ae931ae5fc2d7a3dc86952bf35c85c1d562266b97e43536f30d78195286a3d9ea11ee14e18d770d5f89facc428d30d838a921e3da170d21e2fdaf035b824d022849334c345b87b1a54e6bc0d9ec1)
(br 134
(k 8 13 0x5b88790b5daacb78390b79a14558cfa98cf85ce40f685aae0e42de61321df57556670b5ba4465a0e17e4e59e7b42de6a1196558f735cbf1ee31cd762a1699798d712d48d0cf32164fcf743d3695ce56f410c735cb726d962dc63a65e63ccb719e32dee196755ba6c35de6679fe1169734d6f2b9c8559842dcd342a72a71e61fc8f558de2acd37f95b32d6f3383ac45f8a70fe1a54f070617b8a1a057653afd5635c3cd7e958692ae7b3bccc20eaea7678bf4ac95b5d0f116539ec1bde66bc2d6ec1)
(br 131
(k 7 11 0x28432e6ab116ec10b71de59a1499af52214e3bcbd99a15622dd836d0b12acb79f98e77902216c906f6386f779feb12ae6a51c1fd7e69b24b727ed712b4e542a75ed842ed0a455322dc59a14bd4887faf45d8ef99b2459952ab5085b8ef99a142dd8e16f1577a656349)
(br 119
(k 7 12 0x24d8b3917e9c94ebd17a42c69a92b1126285366990b5f8936baf65e9926624e82256933fd0f06f45a672358b2c2ee6653b042667b42d2f4890f0c23c90a9c967132daaac2e8209d89d7444a564ac6f4cd256244c19cd7408b144eba8b0b1a497a574bd9ca9c95a46274c98986baf61699b09131328115581aa582b7)
(k 8 14 0xbd05ecbe1e9312f2fd32f333ca0897a82bd4c8bd53adc3cd9e1972b40d6e31d32206b733d8232c304cb5b8c167aa424e42b3e36285e65b8b165b1c5b8b733d830317e6784e94ebf518d7658184631be8299a456e31c95b5cb714248afd32bdaa8afb5c7987b5bafc58a3679b3c5b8d32dca916eb38d85bacde70f0935e8d36499e05d1bd22274c3415b85b98e9958cbe92292f32ac4be92b710b256b729d7e4bc1bc7f49b2c97a56b76b99ebd19e57cbf33c325164ccbd6f030c92f50b9799e0de9942d357981f48f4ca932f5bb1ec313)))))
(k 8 15 0x8b9f641cef9991322eef3ed9e3edee858bb33e4a117899de7db3cf720e6b9f7151de8b9f75513f2548907132ef19e7bbec27e0e77856bbc9f679073bc59bedee35d073be1689b088599f1322f0718efb0bb83bbc839f715508451498bc4c2858e1666393f352dc0df471fd66d38bc1c2dc91d266616e2dcd3998b9a4cad7bd262eef16e679ee2dd163dc45c7bd2526b759849addde63bed6222683a1a9f1762cd0d53893c35ee14e54d1747c1d8aab25627e1a215de3bc4fc35ee3bc44c3616216ef1177787b869dc42e2e1147b42e1a9362adc6b9f629cfb45d3377829cd2898689b07554a4c4ad520ee69869dea162b3d8339)))))
(br 100
(br 86
(br 119
(k 8 12 0x1825093440a4c752c2890c730d4234cc3112fbb0bdc7d899a4a27e2f491f7614088b9f69b60917126fb50b3c85913998c79a845a8493216c3b08d344c63a66c32267b88b4dcffa3c5e92b1292186286aaff116c7043b0d4230cc72de0617e50d6e63984838c797a8677a487fafcc70f63b9f6b724ec392a766641c5b9263d87b2758f258589bd0c24cd3a4c5c26c9320cc23fd1217e69d24498e63d89b3b8a73320d3b2513f4dd260931eeaa9d81bed9f21)
(br 125
(k 7 10 0x4964281adc1ff2590a06bf0b71ee620f67fc9622c71036b9035b89ca227f23d8eb105fc0e4235c83a22c718e4462e8f22283afe631526a63a220559fd4225e8f88acc9baa42a54220e22c798bdc90827536c71254d8b2c9526a9509252561ee624ce4ac78892f2a3254841fd560feab0f6b720d3a4d4b724aa949cc606cf)
(k 8 14 0x25a27ca967c944f96e27ca96790b152cf216c798ccc30d3e30c9f6385e53e2636954c945b9862fb514f95163d26222dc95afc50b1c4464a2de9241a7e421369f34cb713e1fc4d4b7a4a3c938fe8363ccd6209a952c33fd3e5989d93b4963c4431d328b863a0ca961a862a30c589431749445d6e5f9534f83f9dc27cfa4c986a163cc430cc7aaa5a17e63a864b21858a92ccc71562cc8363ad420d8ec30d32ac4f956b331d6a1529f156b316ec761d25ef072162064fc2c34e62f722695a06cf5a84997c63a6e7f22641d5398a7c8884fd260e27d2f4de631512ba4897a044e96a9f98b3c89a424ecc754d134dd074be630b8b83fb1c4098e1947b4ec0c4f8c73fce431cfe34c81d553b210a324c9d8191b2d43ed4490855d451ba498448cfe9d4fb3e4ad7)))
(br 80
(br 119
(k 8 12 0xf7095ca5267bb1c94b0cbf12b3ecc344ec223cc798895b1e42256c71365f99cf794aec2fc49b1e1645c7fa52670ce0cf2197b1d7630ccf26631e52bb47c944957667849c897faec7fb3c12faaccd7e5d9869d90885afcb333cc322e859767307b30d7667a3c1ed9e5d97e61a766242c991761ed2f5fccc5990b5f9761147b67c943bb0e52c110b9289d4843dca66663885c5d6613e556167fccc4f8837fc94272637fc5d762c41ee429d2429cc2c49e62f71063d89d438bb4788760ca58707)
(br 125
(k 7 10 0x33c2c62e2fe5e31c7bace0e1af030f797accc7889fc5f9156b98e17a63c6d9e9b22231d078a8c711f117b863aee978773dcf71167aa49098e13693b1d7640cc750c3057a63a6c1dd8231d1ea967c9420e9d2ed7e2ac83a06b16b89d20e61aec83ac58e1822ae0eb331c6197e4798ea97b91717a1ed53112062757a11e558f6650f69d54b059f31)
(k 8 15 0x1829892f33e933328e99a162a281216c75d8a91525ec9d9f251628a821cab5544395749389fc1fce2b12eea20de710e355858a4bdc9fc2d8611b54d3f0b9285db1c5e90b9087144e6217a4faa2612a311a4ccc2256654b0c5e8c123d5231c90c9d7609f2ce8f2185c957f0709b907214454967a1649c9b18ef7103126c798c2d3241ca31562acb151a0f15131939314db3c9893183c2e2e54487aa2931267f0815f89f598b3639039485ea64c14989b2acbf4ec2c4f885937215589f40d7e27cbf091a758227e9d46de69b5eb3e4ad7)))
(br 146
(br 107
(k 6 9 0x40cbd0f68e8b73be5e9313618e5997a9b4e526204bd0ef5b9615ea4c49840ade0624d7b290994993b213ec2c77a062a29b5e9492069d1114faac157114fad422e524faf4facf)
(k 8 12 0xb72a66395399aec4ea6e273375b87b09d98a42b763c2c275764844ce6e63a449d5b84ea72bd60b3c678cf3057624d030ce4e982308d6bd12681a5e859f56f2902a522639fc9f126304b744bbe1641c3fe0e9f09f838c123dde895dacc4c98e558ab27ca4aa240cbd9892988aa59e20e9f121639215453e995d90325e85b1cef0ee4bd0b639debb2224451ea9206485de6190385adc88a26778a9478859df2142898a428542d6e9f4e8889032f6a2cf388b310227cb74ebbc67a169b85b9f7514ec0c4dd364f8f32dd3abd059b05de2dc6089d26d6eef818612cc4d88b1ad3ab75eca46193e27cc35b84fa7477bfd7616efb6790785c8512bf))
(k 8 13 0x13e7d2ed1510a27d7b0b21642d12b509f7b912c303291eb15b98e24c47c45eefb2662758630c4fccd0a1124eccd7a31cbd40d0b0a92dd9e2229f4e881add1333898cf222f722289a7459897ade062757a897dafc2757e103588a2c4d236785eb1c9d4be1694a6c7b99e1dc854eafd6e2166193e94aecb12745d9dc4a576bd838bb13abf1762a717599335f9870713626cc3266521c539265021032f61667a6ce63dccf1dc934788bb3c773ed3ab711730d3e1bc5e953abc5c81bed362065eadd32c144bbc26f033bd6e559665883bd6e4f9570b5e947454f716ecf16e83c2c7b99e85a9a42e0e88e1c2de1667dad6a2dca326f1526e55b3c4993e5596e5565e54e0f0b8b88197a4eadcab3dc5b9032f53a55b3c819de63ac5f6d7))))
(br 96
(br 98
(br 148
(k 8 15 0x21d0735c7fa0eab2ae779aecf13b3b90743d6677adc43c9b8eeff1031dc4187779cdd7f33868cb8380d2bf41d565b8879dcd767c34b31375f99e43d6e2169b33daf03928bb196b133c274a33baddde6f1ae21693a4d6e6581fd562bb3779afcd709bcee3ab73b82acf33bafc3ba26b716e2dceed7819071e681afd522fcbb2c423e063baddde99043b2dde4dd1341d7e21aa36b9210ee49c346b8d79292f89c0c3b92b35c4bcca3bd1e06ef5b820e8f2b0a179cdc2261a40e4ad714a5192b51cd781833afd42ef67a2c54e1e41d0f5b8917f99e2dcb1041a56a186b3d1629495b3c95ac45b97e67a2c2ac8eadccf869de061a6b11621dd6e2949d0de34a459f03045906690d23c9ed9ea1778ab20e40ccb24cf2b15989332c87b3d52a7)
(br 156
(k 8 12 0x2eccb2cc32d1651b5c3bd666b8d7968d74981be1aa722ed721a0f30d8ba3c40a1a48d1747bbd96b108b2649b3ecb38690d77851c5c7dacc53946ef0f60a78e9e423e3a3d9be770d3b87da043fa1e0ee992c51f0d49adc09a9b24d023eca15489ba8ca17788122e959a43c881568791a54b2d14e42d4a29c37a3cd2a186b3c598fb8b917043e76774cc356e3edee23c11f25132a79d9dca18389b9dc92a2e9b29c54c4c2a52622ca950bed9eab)
(k 8 11 0xb329c4794ecb26e26d0286adc7790286b3c45e0e86aac408931030309b378ee49c356e19e5ba2c8199649c5d62890d72fe0655877a06b72ad0217ef320e1e6775faac26cab498791366f818f31033ced31d3bade1a99089c35035f89314e47b2d621430714281afd563cc89a4c378ef3ba2e1d54f0367aa47797e25e936b89d0de7d9473b0ef26cde4cdf7031fe935b8930ee1d5162dca377cb4274b14592f50df703678bf2c4059869dd035faac4993b434ee116bf26ca725e9294e7781adc58844c0c469dd6eef4c829d96b10a140d7eab0a214e9bbed263bc8bbeca781b3d5321)))
(br 134
(br 148
(br 80
(k 6 11 0x85a9c7b83fa170753aac43d0753b0c838c37b9fecb0ee1dd4a08b1fcd29d3dcbb29d562ec5dc948b286a767afc29cbb5e8a72ed9e2ec7f97687a244197677176a1aa6aac1d86ef)
(k 8 14 0xcb35c2a55642d4abf043b2cb3136d75e87ba165dafd5642d6e0a55d906bf13ad767c942de065e89d2c56619e8315652aec3dd0642c5bd066ef35f840e4aa50ee9d6b84793699ac5966f17e5b9ae3bcbf2dc5bb5d3a14ad767a2c489073dcb74e8ef274f765b0c838692a496294529e5762fd0626dae244ab33cc30f254af46b952b1988832442957633d060bd43a94b733dae79b0a9c5e99e266819bd6e2dccf0775bcec41c0c6186f5d8c341af54e1de839bc49a9c24cff53af41754e29d0f6990f3ccdeb70931debd37b0d662c481adc5ba2c5d9035b84daf506991262c48b8189d2aeb596e655ea9dae28c5494653b3c504ba459035391d1af0b4cadd7e89))
(br 156
(br 88
(k 8 11 0x12b2cc448b94e618cf7dab434d4e34e760df1729d7aef22e13f172a70717aef8585b9de8b26e77c5cfb1122c283ced1132a9e8e0933ca9c9390653c45eeb30ca43cef127374489b19e5324cd31264d9be2e2dccf4ecef7d88334c930d34f837995673b0b33c8b31111224cf2bd538834cb5c7fa2e0de195a69f13f0724e1be2eef9985390637c1c22d3e53ab47d89b27cde21c3ca7d4e65a3837a9c499fc3f9fe77a1c3fd1732a3deecb)
(k 8 15 0x9b29c2eccf42ca75b95619e6b99659a053e850f7658f733d0b6ba943bd762acb726cef7b877a6e169908ba0e9f598bd24dae15b1741cff20e41d3f0b5381fc9f61ab456e222857ab30994fb5c2f4fe2b52661b2c658ee294bd3887741d42244509ae9f328c327d5aa77b8a12446b996811ee6b96e7f8d72cc5b91e4fc4ccb8b8de2f54e2ddf67909f659ae995d8a114ad7040a6df6ad67d446b837aecf714e4c9270b5b877c2cf70b327eef85cb58630c618b74daec0f65b1070b5d86f61a9c538a727c41bbe160caa77bacc4c93e20c7353b5d7a1a427dde6b8fb30d5b2d22e408d229daf571864d94e6baf59e89))
(br 136
(k 7 9 0xd72dcff0cb35cc29f16e7f93ebb1ae5989f538ab27d5af709b29c53cfd516b8fb29c99a7d5acf0f7658f76b89f29c18d3ebb262f75f942991622c4c33cc9f98867cac4f94e7bb2c27d3abf2c84f9e6f71e6cf508f714e545eec32ca44ca7a2925a8b3d5aa9)
(br 144
(k 8 12 0x2eca713329e0649adc779073bd6653b0c28e5bafca1a8eef35e5a29d4714f4381b3c5b99e6b8418df0753af427cbb1270b5b98628f2d40d9e14ec31264dd4653b3cd21af1b41d6213f0720ea735d7b7919620dae32c53bbc0fe59558ab3cc3b912b74eafe6629c83b2c4da4ebf35c2de8eef5d850c1c4197e50bbc29cef449065fb5e16991076594e32c4f962ef0ef9da0665afc8e95a3bc5e96327aaa7ea799907142ef8586924cbd0bf3eca7a1c0d9ea9)
(k 8 13 0xad40aec3dd6641d4eab0ef4d96653adc3bd365389f56b3c659664ad0753af40bf999ef415b87722c8ba7d9e284a73bc7bacd860d726c9f3797eb71f699953bca1617f3322d3ecf4080deb74d86f30d3eef09f106ef85acc2ed3a5053ed71de858b5a0d796785dbbe661873383a9d7a3bc20c6d53b5cf306f4f8a75ec1d628921e568c31665f95744adc5f9eef3a08cb29ccf5e8b71e6bf1de5fc2c5592665bdc5f8fb56b3d0240c32a9cb31de539ee1bc9f83b2d62a90b75d86f2ad4e1629b29c5896b85a0dae2ec61bdc5d86d589bd9621442996f71e6bb10355a9c55cee42d6e1963bccde69d5f8b711729cb75d8c341bbc1cd625ba0e7990b2c485bcd06d71ee859031dde6bf448839debb1e6f742d4299)))))
(br 86
(k 8 13 0x27cef4d435cef5d9ee67a0423d6245d07558ab33c81ac4cb9a8d70fb7baac6b9ee9f33d033108bb3dae10b4462e29e42ab13ec3838c333df627496b3ddf591076199e589331f6b11ae7db3d020ef35ca769ac427e0e77b0c30c7f90325778ef40df6cf90a2465853c1cef42c4e8fb32e62f761853c4481bbc49903988a749622fb67aa4539ee7f827d4e34e2eb110b11169a9e2eab1ee85b0e0e45c8bb3dae12745deeab30c7b94e47ac424c9b54b3df611e7fcec409fecb0e6479fec324a3ec41c965a186ff50b3ddf39)
(br 80
(br 146
(k 8 12 0x1211fe690697d9213fddecf0e633cef4e8cb41cef7faf4818ff17eab908ff5e85dbfdde991ee13f218387bb2d07619073dcd75e8bd35d9e2f430d3b2177d64558ef42cf7619113ec7f93eef67aa461885a9d567f861bddf63dca89eeff6590b6b842c8f44b0c5dbfdde45ca922ed7123349651dc897fbbd9f391ae41c83b0d6633d521fecb28621e21f533fc8c49cbc24b3d3685b5d7a10e48d0b6b9663fd7642cff53af41bcff449074e9231bcff216a5539075db0c5497a17e452f4bb9989c99cbb35cda41b3ddf29)
(k 8 12 0x1273fcd2ac952cf4e443d7a6794f2919e0cf81afc8189333d7ad794c4c2f4a953855c5d7632c55986a722e2ad4e61aee420a7558a761c843fcc353af65307061bfe424e8ff09d61c85762a47fce59e2ec3fd4ebd05dafe6648ca320c7b53b3c3b8bb21eaba9e5629cbb83b0e52ef0f71664f8a754c1c858657b8a94e92394bbd862a45490b3dd66216b353c1c5397e7bbed562a48bb5c8ba0654bec4793a2a652ef67867bec274ab13f0b53c1c1534fcf685a9c73948cf42c42d4f294eb5c29c5db0e5248c91c2ce62a442c7b53987294ebbd7b31))
(br 146
(k 7 11 0xef35d211f65f89d779af590c22cc87906ef2fd3aa916629ccf778931367b94ebd33daf39090b3cff5e842cf716e4d94f295ec1d664ad2140c969293ee06cf5f85fa142ee42858bb94c0c81b0c4849b969214a606cf0d633c4ccdeb7989f64a4ff538ff42cf714f2959af5de176ef166f721e7fa9c4e5fe9f10f3fcef9487faccef7bb0d9689)
(k 8 13 0x12d26667c0c8b9860de4a44fc2ccaa75e97f0716e7b93b40cc3206b10c383af54e40d7e0655ea9d9efb1865896e0eeb79d89988185adc40b3e5a06fa3accbf0a79489985a66b730c51d4ecf8188727d0b2ec8bb3c3ecca4ccdeb725285acc5d86f6186f599f62730b3985d1bcfb4ea9d7aef0ef1de81c2c77a07295b8fb29d9e21440a4c164399b54e4c8817dc0d622be41a9c5988b9f69b24d6220c3dd7d4f37132505173ec379df5325267cdd368101be6f173ed364c9230df1742d4e732d6a0a2e7d8fb45ea245cfb678a745c9985843a163796f4129e529d5eb5c4cd3e10e9d043aed3ad710799a7ca75e843bbc8ba7c8b9f6d729c1be2e7b82a35337c5dae731ae7b9de24c63234779be2e8f589293dd86cb))))))
(br 136
(br 134
(br 88
(k 8 13 0x19e639ee83a0c83936bb16e4da0e9c8ff51ccf95a9c5458e544a8c5c4194ef71a6ff226cf9c95115ba8ce49a9a64fc4d96ebe86969cce434983ab448493a2e7f8713eca783ce43fd465b87183aa68e2b6b72928f0bead11f1b0ad9cc9d077b86396f3f3fc95a0ec312216eff958651a66983a9e52b304cab49595b5f6383ecf269ade0e49dee177173dd1e13956ccc28e8399c1c2cf4728a34d4449a4699d7c598c75b3c8ad69c5d3e10669c847ba8f2d0ca83ca42b68e9cc9c638fe548aed1d4b94cadfecb07120c519265f29c44e2e539f67f22e53a7e8e236a77b91726d2b67846d2334d4e8bab44fcd38bc1c9191b8b86996498a46799fa6e9249d1715641cfc31cf2136792ac839f87d12ead1067f2dc3c95648d069b4fd1c26e3693bdd321fcb726c4dad42dcd351d3f3293695a9e52d7)
(br 84
(k 8 13 0x7fb2c41cff658f35f87fcad072fd860839ec9f5b986ad0f36396e45d074fb2c5596e30e5626a7d196959653e27c1fc8720e4ec35692532de6bf99a742fcf60bfa893acb4f841cff2fcea1455a7b0ea1453a9f5b90713a95afc5fcfc3fe572961a9c29d863cc839e6c3598b730c99bcd9627c4fadcb5841c1cfb9fb0d5a30c2acb71069fa392579a757ef713614f3f0f747958aca8a7528a9d5944968e9f94799d446930d5a246899469f04796f654a67e1ee8f2b14e28f69514496cf5199891cfcbbccd47a4ab4898a3aa33328e7ba7f499294961bcd7ecf)
(k 8 14 0x9f4e4559869d083a2e9f4d939938c327c839fe4f9e6a2bb22e8d89f30e4e26c2b4bf99d469229cbd27c7d94eab0cb93b0e72f72723f9361e6a39ee4dd257ecf1fe1ecff5e9661ec3daf479976ab5f8bb0f6f367987291ae156419f6c72dc5e95a27d6ecb28e798f33f96e619795244f8ad61c9c50556619fc18c6b4fade66bf4e826d3ebd0ff5593ec730c55adc4f89f5589f0aa3f9ed8e1867f13eb74eafc16e9fcad7e2ddaf295382dd5a4d94e47c5c61bfc27e2e1ec9f7fb2c32de67f98625d3f070f247893aacb79fb5c3cc2abfc938f3a8b1cf65446326d3ebf5d8c713eab2dcc31565b856cfd86fb16e6191e2ecad0ee5b20dfecb13e13693a7d5646de6d71fe13f3304ed1e66835589f5b98650c4fcec3089f4d96e50cfe2dd3b332931b79afdee99)))
(br 146
(br 84
(k 7 10 0x31c7dbfc5f8f32b5fe25f5132ca88c3418c356bed8ef702849b2fea29118ead7db3c678831863fcc767ab5f649cc721e798a4b0d5af76588317ef327c27d2f5b86934c8361ab430cf39aa7e2b49fbcd8ef783a746789faa2b32a2a1838b721ea714979bdc7ba1e61a859729)
(k 8 12 0x4ec1c479075584fc9d8e4e8d72fd07a8aecf71aecf0ff679ee1ae7fb3c5e93e2accf1aebd2c8ab3fcd27f09f5d8ab7b8d767a6ea3490bd659aea1881b3cf31eecb41c9fa06d7a8ca46b89f2dc7db1c56b2c878f31e64f9f4818d34f98ead99afd3a2b4bd09d5fa7c4fc1c2fe8e4f8c356b1c31df6ff17e6b8ff43cd75e98f295385e96e4fb2c5e956d7055d4431a753ebf11e559fe49d8e40cc794863b2c4db5c3fcc33cd8f07102bfa8a843fc6bd46063ecd727e3ecf22dd3b3307f509f66bd458ead5d8d745c3cc949430f6589d5f92f6baf44197e2b596284ad30df60bf13f3f4bea3236bb1dee99))
(br 86
(br 125
(k 6 11 0x18e3d8d2ab30c63b3c2dd8e4ac6b99e5b98f3140859bdccf3fc3de62c79a8a9c5c8ba8eafb1e72b10ab30cb18b8bf35e06257473dc9a93f5898623d6f3163a643dd8e3dd8627461b1d9ea9)
(k 8 14 0x46cc745692b1236cf0cf3c8ab31c8198e79149559a654cc73cc5d622acc718eb13dd33310a95f84eaa56e2acb75d869a7c8badc285334fb1c4f8c7538c74c8c72ae2ed758835e930331d172925391b27666a967c4c5598630c63ccc5588169c5c63881147afadd3534e2e795881fe2a7bcd416e975898630d562c5a7170e24e927999357bb1d3227c99adc8a9ee3dd3ac3548bb27cab30c30e2e1e43f96e9d0fe5bc54f74f92f08fa894e4eccc5d8fe4ec5497bdd8e9913e7b81ed3b335b8959ee20e669d61aa4559a63fc514ff69956590b730cf24b8b73fda634d571745855c5d334f827cff2cc547bb0d661c49794e8b951999fc9992eb763ac69307))
(br 80
(k 8 14 0x11513f45cfeb133c499764849f45d6267a6c1629f8b855aec0f6a927e8ecf5f8cf2527f6bc4c2ac9f30d4e5d8d75885593ea74cd170ab27d4e32c799564fb1e661aeb12ae2f513f879ca45ecbc4fad43cc9f5fccc35c9f58957174d87b27c459ee4eaac4a54e4eb0d53070bf3fe2a7b9762ecd7588b140cbd67851d7e63aac4bcf75f98ecf1766b92183a56b13f87bafc7bcbcab08dcbc7f23daeb117e5e9623db3d363dc20deeab1eec308f48b3d52fb12f3cc9f63855a9cbb152cf5f813aa743af4f30c799a7c5e966ab071538c726694af64ec31631714e4e9154f89d55863a9c9d61aa60e45c5898655c1c55986c71662acc3638ab54bdc5e8c74d952cf7d85faac9f8f2968c79cac43ccb163bdccf1565258f15032c9d4e5aca5af31)
(k 7 10 0x5bca6065ea644cd9ea90ab30d523dc4fa2b170b79491e16556a7588bd1867997aa95fc1c2dc8f7b99e0f32b4e42ca72ab539322dc4eafc2dcc383a9c55bdc53b3d52fb20611ebb16e9d4f97a1864fa9c4f899a7cf35b9869d3dd5226d2b03ca756e5382dd529d3f8999069d4fc1d62cb)))))
(br 88
(br 148
(br 98
(k 8 11 0x41c435ae11ed72dccb95863b2e0eb5033b2c95addde32e0ec324e7f8cf3fde66585b99653c0c79996c76b8c329c63a84cb8388eb0c256c329e06b706761c1ccb77d845392b31e2633c2859e6ba8c22526b7868c329c63a860e1125ba4c61883b0d46a17792b1660de8b63c1c6b87f838a730e1f0d18641d2b4589369bbd97390cb8392b1970754893c3435ebe9fa5e7fcac558a7659430763897a4ccb0b7518b7339a62dd16890c74996e0b748d8e8b34d972b0d365c1dde99)
(br 134
(k 8 12 0x5857a5091629da6ef126d72c24d84751295a142265b3959869a4daeb71ee7f96e16f3f3fd162dcff6190b26cb719e479124dad4859365ba65aef316e23cb71567b96e69a154e037a15665b9a6a71fe5d9a65bccc9fa66106a75e8a5116ff50b0dde26469932bd6bc1c7b9ae2cd6e778b70fe77bdd863dc69bfc91bbc22cb3246a5b1dfe7783bd06c332c9ec22a4b735cf714e618995bc3c30bfe5648cf71e65bc3c91bbd362dc7f8de879a6a71424d94e3cc93bfcb74cdac5bb0c30cb777cce0ecb)
(k 8 12 0x1863ea141ee858384c92642adc1bcb742c1d12ef16a539032f532d70b3838b36b88b30c99778f7256c716e2dd8f0707ba665683bbcfacb12f63885a4e97b1d03079c0d9631c79c0d333109cd7d967992324d332b6b87f9aebd0ff65b1c3fa16559272428d7f853a928532d86b3838c3186c71864d92144a72a306f2653330cf2256c34e86718e33cad161bc43e929330deecb18e3fd4e2ee6619c8308f8ea1f6b11e6588fa4a942663a5d8611e539486aaff61c1ddea1)))
(br 134
(k 8 13 0x8b34c879476bc6c30ca7568b727cef428a75ec1c30ccf7790f206ef3ed6e3bc4edfea3d859643cff0d37f96e63b2cd7798c519653c3c539f6cf19e136a7a3b5e36166bcd1c4299632c692ad5356cce0f4923679a0e26d0765aa42edde3ec81bbd6e2dc27e4e77895d1dff61658153477fb1ca3a7ed77990f13687a7ed78d8852f43be8e49cef315fea11fe28eff418b5d1d3337b2e0e9928e858cf2c34742d4ea090b619f61f6c73fc7db3c51d425ec1ca38a341d429dbbc9992741e8ecb4587dcfc5097a65c1c62a16d7065966a7a3c3c5eb3e361ae77a4cbd0ef99b2da739)
(br 131
(k 8 12 0xbb3f9a7490734485b83fd073377d255a8508144af47f8c32489f3bd0a2946ba04ff5684f9ccab31c5ceaaff4c8999334088ba3cc43bd86998a752861bbdff5508b63b1672156a735c5593e1666b9c49914aada89fc51d664f8fb6ba6c598b37f98e116c761bbe92a10de34d6e2a50227c5bb4d3a2dc4fa0c6f638b726e97aa6a3a666f266814483998e7fa6477899b1cff45a37390ff389324d91730c63ccddf495084da4e18699d25dea113e63a0c5388b5bb4d5a204d346cc71022dc6f63a2c5998645a2422d8e991a637aa58acb)
(k 8 12 0x4e463a64891324489926e89978ab4fcd39cc5c34e9262867c6d4e2366392e69d1d332b14e6b842a256e225962646bb2c28c7fb2cfe4dd254246cff35c63a648191b3fd26b716e7f8ff6388131daecb628c718e32d3b2745d3f26e659af2f2c222c69b2eaaff206cf56bec315fe314a163903314265363fd1235ca4a0414e33a2e92ff9ca854612681a244e48949b156e31c4ea6c8926e19dfe63833a56ff31d164ea844e4a932844933617f8654ac95a2d8ec56583eec2ff2c2aa9a665841b2c7dd853a2dd2332d8e991868b8592aaff0a12cb1d164ec30d8ea19f9a73918e22e61ce5fe51c63ccca0a6661a867e1464192eff0b2c7458c325f17142a18b3334e89d12645d96ff69d255aef))))
(br 101
(k 7 12 0x6546c6189f93a0f0d31c5e986538f36392b3ccad4bd6e14ac30772055a79add7e1a65f94b2743452c1d3e20c9f0fb3dab495b0dde9d1864f861c1eaa1de8b14e5bb4c4ca744eb1e621fe2fca74eb0c4e9a60f69d22ca23fc3ea74c74cadd5b15079a4c30cf3165329d86ca44998e1bca710f21e6f83a5d86c5)
(k 8 12 0xff31c9592530ca756b3c79853c74c342d6eb32166794e42ca726685b0c53b3d5a19f370d25ea9c5ea166293b2f54e998d89bccd0b13761b3c1de6685a65e62dc5696e9d1475586f61b1451de62055acf1474ee4f0b92afc5f95a1274e9fea7206ad5b8b72b62a46d251fe5faac46dfe4951b4bd7ec36285ea06892fc4d9864948da9d264bc4396e8bc9606ad67bec5f8bf0eec362813737a4d8a58c62cfd42c30bf818bf50b3d46434ff0c550cfc49b4c9787b1f687509269d0c30f661d250324d3a4fd4969b3d5a0e69d27ea72b4224cf252a74590d267252aaad4ec0c935bbbc30d4e1162fd3a62aac21c974e98a274c75387b0f69d13aa7314de4a453d25fec3508448991c53abf0c3418994fa9d7b07))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [102] [104, 106] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
