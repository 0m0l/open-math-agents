import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H1.R1.H3`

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

def rootR117 : Nat := 0x2000000000000000000000010200100000000000000000000000000
def rootB117 : Nat := 0x5ff400000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val = 217 ∨ x.val ∈ ([104, 124] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val ∈ ([118, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 126
(br 103
(br 140
(br 90
(br 100
(k 6 9 0x1f449b14a310e126c72e4d71f27e99863d265e18a932be6f1313e4cd2e47d2625c7ba4d5aef27699a868f851c7e6ecb0b199a3e26e87266f73b8439337bbbc51cdd2628d968f)
(br 121
(k 5 8 0xa7a1c9c96a6649c979dc7c348978f9272f0b61069728ca73499622c53b1d2737)
(br 142
(k 6 10 0x3bd1305b47d4c40d1e46b1c2dbc43ba3e5be0657a745191e2bcc63d91f378af32c973713a4798f111274cd2f7789531e3e2a6a3106479974b4be6e274c74de26932969f87717e6932e8652e6eff)
(k 7 10 0x9dbbc52d271f12620ddf330ba1dc8f9a623430ffa19173fd964fd3b4cdde2b2a5a4e3e4cd2f4dc49c54899470307d2c849d44d223e9348a5efead13377849bbe5e09399bbc99b2e2e1bc51c444fd33aca9625cf131e5e938f88fcc443865d2d2241cedff5525e8fa664bca1a671fa89173bd1f96847c9d2f19688d0dee16488cc44cca398bbcbf20649a3c1947bac94d989225cc7d3abb))))
(br 98
(k 7 12 0x1326924c24cff2542fdfe49a763a28d921265f9469d6baac6092e1a493518971375fbcd2a10398b5c4c8bb1d4ea9c2698e518a723cc73fcf332606b11366091d4e893518ff0a39b9ff3b09d7fc0c4ea4d0624f653dc49a8d921ccf716c3c9ee7713a934bab440c978e88acdc24e6e975689b1fe9b902ad0f74ba069d6483e8f22e8f740a75aeaf)
(br 74
(br 101
(k 6 9 0xbf4dc7b9fe0b996d2d3b8b9ac0c1a5c5d375194e45d628f15a5197621ca71e7377888729d375f93746d2f1f)
(k 7 12 0xbf1fe8316257c74609725893747d7ef30ff8e97679a0614e4bc74f32ee3e1e6a72e440e3a79851c74f38fafc2fe4e8b88d2acbf8faecd21027fab4bb15a5dc7c102978fbccee08d8fb04bb499cc29e4e49d1b4457e4cd3b44493778bb25c932bd1189845d4d408af27622ab1e6a18a1d5ca1c9e36bf11135a5e3e9f1115f8835c849a227fa0c975689720c88afd761dc93077899065fc45e6f7))
(br 86
(k 7 11 0x4ec8f9ef3310629cb649976608ff24d2f2718257893324ff4bcdc326a220c499fec11564c53b7faec2a8f2973ad54608919e849a8d563fca31fe6b418af28c9d64c943dd274dc9b8978fced2f49829c8f4b90665cedfe0493aa5c9da5e35e6eaf2759315)
(br 78
(k 7 11 0x52c52e3f3b14e2d927271ae8994e8f8b1779ef330ee4995f372769989b20ca72fc40d625f9d5e60bf3b95e3d9f48f6485fa3c58a263fd7e7d8ed144d94e2ecaf4182e91b5f9ee77a185da1cf713749a8c3b94381afd1e0e62e4bb3d0bf16c9393d94f76bc944990d23d4347d7647c8f64857cdc57cbc81cedaf15)
(k 6 10 0x12f28c3fe3e29e06498b1659d47f8b18e85c9bc937982c5971749c65bfcf75d82aa7cb120665a8d93452969d8c12ecea192bb0d60f633ae5ae911266bb067b25))))))
(br 120
(br 143
(br 81
(k 7 12 0x125314b506725c3791b2eafd2a1ae9562915102c146c25cd653d456a6909d25576255822969ba3c4b9ac9ba9d6a1e664a3ca71925362a4c3bc9f5aa14325360f3370faab6b88ead54eaf10a4dc9729c8ec552a2ecc95ab2c12b2d4e6b22729512b15488b506f3093a9531662079aac54650bf25e8e3793749a563abd)
(br 95
(k 6 8 0x23a274b51ccee31d0c4f84ab0491538bd26cabaed3a4944b87b26997355abcc24b575d93125d6a4754e1dc6723d5703)
(br 74
(k 7 10 0x9f29c27d720934e995760d6935ad2c23ac15396a57cdc4d88eb054e12279a9d6a40d5e6f0bd398bb299674d9962ec731725a98e8623c5c91e7316a539ec438e26b0e28eb2e061044b46de69706baecb51ae4d1fe77998a735c5d96a6923a77a18ac9dc8f818b52ed26ab)
(k 6 9 0x9d2bc9f0a69326e2bcb69b15e27d6a2e4819e6b54b84b98292837abd0ab99e9ac6594e274c55586b0d67129d03579e42f452e4a9d5d879b14c153865c0d5e1969cc0c14e811a5e70d0d72f52d6a87))))
(br 134
(k 5 8 0x29c29e4f3d11b9b85ea0ca735e4e1259da5ad72b26bcde2ea3065d1e362f64ebf)
(k 7 10 0x5f8bf35e062fc4eb5c4893a32d2a5fbfe2a25a65afe3612a2bd5523cc551cdc1cd1551d2a2046095f4751b5e2f251275f8499495ec9e2a10649a6e950bd4d8bb2d5062ecb92d5272f062d2537498c522a62cdd7aa38b89bcb5351965ec7427cc95c89ba4d6b2f03786f9bc75155ea8c13b1d3249bc54e62f4cb51afe36ef)))
(br 100
(br 137
(br 155
(k 7 10 0x146cb1dc32caf9a9518a96455936428b2ab4b2ad5260f6970f685578af1725696a97659f432d3f49e6a15e4ed2421c97b398f518ac7c24d5a55885519354555ed70895192e28c9b4284293aa35e82ba6c83578972bc9b09e8315e4e97d26c5)
(k 7 12 0x27c65a8caf0f749d462fc6b32d2f1b065cd5151337ba14418d6b54b85796a834fae4298f6518d715e819af334bc2b8bdb0a8b2741a741f4c593899a5d15223276baac3d925658d751a8a13eb50d74fa449ea6a975c89aa5c4bb145187d47cceb5558ad214f3126676383390ebf26c77206590ab338f67d1265ea06c520655c7c3d8ad498935588551b5d3b4b))
(br 143
(br 81
(k 6 8 0x92d2c1a4ca8f11e2b5aeab0915f834afe4e32d2f1b0575797a3144baf57e274c50cab28819cab5ae1228110e65659152451f37)
(k 7 13 0x972745faac4b956ef0b59789723d62c7025d5a559e6969e89d25c8532d621729d5f98c274af4d88f558d71dc58a3c8da6cc60af9ba6cab1964382690aef58a5ca7330bf1ed3a1dcbf1ac7125ab932d2e55c0c2ed3646d2ef326e2e5379e82e6aa9705f578535acde5e2b4cb1565a9967918e214b55c9ae9693))
(k 7 12 0x852f4770ee20d0a8f09b09d5e84eaf506a32c89b0732757a13abd41a8d8a21c4552642a8d1f3710e0a5a06ce9b8b547c5d46cb15621d3a5784ec0cb2cdcaf09d8baad46d7081996a346851af52235c771aebd18a6bc0d3abf23a083a1cbc2d687278885accc5c85d4ecbc96bdc97963374942b49d3a8b92b4b14298b3d8b8974dc429969bac4bf0fa4798a16a56cb6862d5359bbde36ef)))
(br 95
(br 150
(k 7 14 0x17265c7d4523632e1a2e4cb8fcd421691a9ab22e68f2513e236654b8309326551af449e1a46c93a869bc3424465a48c35cc7e6a54c98a1a8f9316bdac2368f434d747d032e97b590ee4351f13f1b5ed1e4a9d0ef88893c946bcde1649d4724e7bbbe36206b91e7370ee7989749d3f1b8fa5485a0627e3ea991d9b84749f39947278d8971072723e93aee1ab5)
(br 155
(k 7 10 0x11b44c5a8ee474d7898b5274c623a691dce61cca8a36977984cb146b922951e6b551c7c3cd1d5893248947474d70e6f34e85392e7b5a80de5912d3b1d04eb164a234978f89786bcc8ea4a8aa4546bd17a46962474f311a9153848af5462269120cf31155391b4bc756acb)
(br 170
(k 7 11 0x42c9889ad5d4792c6c46d7a88a072f0a78d91b2aca7618ab818f313e5594e73157036083bae44fb2c2a8ce1fe67658ab3ba557621aa721ad7518952a284ae45466b0d206ff0ee4d52f262954fc6d2e286cb13e1cd4e4bc6c6586953c3440d4eff07b4b8734fae56b1f)
(k 7 10 0x88c9c88cc413a6baf61681c9449d3188a061af2513251cc57a558275af251ae40ccb469475acc5731323a5d8c328c3baecd71314752a4764a9f4e88d5f47735d5625c9d0974e9942764a8d0631cd3eb55c848cf41cd2a5acc5ff1f))))
(br 90
(br 155
(br 137
(k 7 14 0x4543d8b6cc5260ea17ca748907491075123e25ca318e933ecd4848a329c3b99697a8cc47a4d465926751515ea0e1b4712a55ce429cf61263b9971b3042548920d8a24cfaaf1ec742f4be31d262f4c732d2e21c8331d4ef3)
(br 65
(k 6 8 0x23e6717296979ef152161968f4a90b4565e15f0b2aa4798b175190b455ef2519642840c5d4645d27ac927455ef0d)
(br 121
(k 4 7 0x11f2143198e9311e6291b86a3e4951fb3a9ccb)
(k 7 11 0x65a4ca72168fa9658a5f391267791746c39d9d4e1cc4a9ee634788711b398c6953dd96911963dcab32ca62ac8f32cc611faca1c8fa54e623e8711e47d974b2b72f2368aa1af74988aa4cac8c5564d2a70814991534bbc8da2e8ab2d46ad11e31449a3d1f08f398f645597671974b4a88f32d6223c8b2b6939788f32c5381a4e69356c7c5e8934788f37893212694bbbd471d))))
(br 165
(k 7 12 0x40c8bb2c5c92e18d762555625f5b4982d9cca198c3d9570328c22f5723a6522effada4d1e2065f2544b84d49b1c4b93e2929f2b526b9358a323c5199c24dfe871729765c7c2f8ee658519e65f0f65d9dd3a24c3ba7c99a6a1974798a5d723cc79a0c936386722e5f0f67755c4c2864c507278892f24aa4c9e2a2ac8305d2d93a8f28c4e95647c962e12e6591e5598c4f92e6591e7328e3e19c4ea8e26ef)
(k 6 10 0x10d11786b2c46d2a978559dc4ba14439625b0abada4d1e27c5b162435466f2364a9035ca5cd62c437a8c872369765c7c8b8ab8f92f6385191f17a988ec9c7ba5e36ef)))
(br 85
(k 7 12 0x24e8fb146b88e87323b43568976bb163f4b1ae4898a57a545689a4e98e20d5eb108335d8a3142fb5d2657a8c0de9ac7c938e86394648c7c932be7228c932bdaf1313a4d55a4dc56c7cef22e2b63ed75191f5888f22eef0ef8ba16d712e1575dc2cee11e918b87b28dae0e6ad35e6e2449f8dc7d2b2d)
(k 7 9 0x2e4419276b91765851af4b9106b110a3de6aad9bc34165a1c9e2215a5ccf62e1eeb92b636ef17a32d5a5c8b915a58c6e6a17a58cdc5ebbc40cd6b921a8d972cb429370cb568519ad3e0d6b179c6d2b1f)))))))
(br 85
(br 143
(br 95
(br 145
(k 7 11 0x530f39fa8612253496ce871314d52a2bd62495354c53a4c535495134384d52abb24a9aa629d3bd5c0ea4ea364ac727aa187b19e7ea72ae14d430ae8929eaa3351514631ccd3051a48d763a1cc60d74aba6292c0c43b35e6146c522a51a759337)
(br 154
(k 7 10 0x28cc114e910ee2e65abb07f1e2aa9d53207146eaa46de275488a71dd1acd14e398775195e0d73d946890cea748885d44a1bc52d5da541932723a64c54799ce6e49cbb968599e65b0aa8d9347f9dde29d)
(br 136
(k 5 7 0x11529a2763a9519a8a866cfd5752d2b3d172538bb28c9d2244fde6519cd2b31)
(k 7 11 0x13e9523c912362258a2365191b40cce73226a1a7d2b5f13a4891225a9f9cd2af313e27cbb166d7af8750734ea5486b15e614693d7c3149d224eef31ae53946224ee93dae3a13b2518b4d0ca4953a15e896289f4ad66166f07548912455254e93d06d4790ea12748ea258ac90679e9371873d17731a6846b1c6093b274c459cde3aff))))
(br 107
(br 81
(k 5 9 0x24a9125430992650af8bc544b4f19a992891124f8ee9d0871de2e286bebb065498a122592c5)
(br 102
(k 6 8 0x398753153227d5b430a724d5a1d5322658a5313f3c52624c952658af308d53917498f31cc8ba4d8a1ce324d5e267)
(k 7 12 0x56b243c4c94e92ec51124b98e14c5f17a64c5439c953a1cd4362d2c5e98a1224e94c85a764ed0bac891274a74356863c2d17126b333888993433d8c9315e6871224e8c51124fa76be4744895e4ecd44ec544b85f21d3a57b166e4549cb15e3130c52ec9913eada18c52ec4e9764dae6a19ccce1cd133d85ea75e695)))
(br 99
(br 102
(k 6 12 0x499621dcaaa9d1a670aa0a79abc414cff48c93538ef553a9558a83a8f2a71dd8a9913e222711e5663b9361fd4ead)
(k 7 10 0x2fa36aa7511a4753b2507d4e91249ad433877568ff8eb1429896b25661c4ad19c2755a6494e863bcff4444eb24f62d45da74c512362966adaca1c19cb2a6aad9b9e24e5254d5922ae23697394de2e0ae43887ab94e471318a9aa2a2469c9c4ad1ec4e8ad438ad4b92653778673244e8714b93546ab56619c3c91aad04d4b926c52d54eb1))
(br 83
(br 102
(k 6 11 0xaa96a752345a8b506746cb649d54ea46a443fe72254b58e9432ce6af116a1267521ac3aa88d12ac34f891568c52d63a2866718ac15dc6421c91298ce16c619a51f23)
(k 7 10 0x2f9e69d2444f922245828723a7991d4e5e31308d465553a91962ac42752a3044aa449d1224b9e6b2122a115a489e67a3144890e9d122958cb0c27632469433c44e98319ac87fd449d2629ca7a2724bac8731dc4d1a66af127a56687234a84f6be812629ea735948e26bb))
(br 87
(k 7 11 0xce64b143b8a61d45d86d64b151e8707d2989713d9b972674d9234743eb2448e22b547ac40ef392eca68d84f95c774c8c52ed0348c49a0691a6cce24c2998649ce462c8d1e950a6314629378ac745ab2491478c527c4493a2748962b24eea327a22f397887745d1d0a362a162a315afb266e0c94e547510be244a73f0539cd5e4713)
(k 7 10 0x14619abbab86728d7a772469987561a3c9b113334b19ca7a4949913a7113a5899c8fa5a76b31763f8bb50849ac481b34ce11d6293ecd3b8c93154b2544dd66b10569e51b59b352e40c5a9226089f0e247a449b8c5a4ab59ab343bfc10ec551848d5a1ed92874e812d4a94ca3a194b13d84d7e26971174a917519dd76ef))))))
(br 119
(k 7 10 0x2631345d1b2769caaa46c8f117498dea39bc7491a2e499235788f35d4e1ff2709547c5c275af135d893a46246af9cc5d8b3d1358985191ea5c944789351cde2e50d354de365049f2ec9bc74d79385191ea114343af447abc23e7a314588919ea3d5e5709db3a7a5e94350a9e4715)
(br 107
(k 7 11 0xbf22aaf266272c91e69362cfc8a925454bd4b57e18b3927b1544d5f0b04ea7e665d86f0cd4797e37c6411ecd28e770d628479469f0a7508bd868bd89d7e2a0c7324f24a99a9f12d37afe172727a66a16465764e52a1d49d1773d92847947258a8bb26ebd18e4e99a24d473f09351a3c3389547844b249351abd8b17)
(br 127
(br 95
(k 6 9 0x8a96581c9455e4b1b18e24a98d9e1621a98d5d7650d4f2322a6284658b1d53a1640d77270bd2be2a47433c0d4e2444eb261737)
(k 7 10 0x13d43418ac393a77192326684bab492a3c4899a4e89d14d5a40d1f279eacc475256289721ccd232b15990b19ac52c51e10e4acf431cb58cac445481b1632cd53d0c53a162328ea3e960af6495ac50c54384998a87568c547ace7a15e832b44555e4994f195882b51e9329c23d265ec359b37))
(br 139
(k 7 11 0x4344fe1a4fd8a434b547c6447847b163213f3d1154fab68792acc2867e434fe47862d2cb13358e0ce6087f42d46830958a89ca3a8aad56212640973acce51d3258a8f57cdc57d3f5382ed433d19292c2c50ccd3e254b52845dc355e2be27b392b67ea70a6608ce10644b253951abd8b13)
(br 147
(k 6 10 0x85a2ab323218a992b59aa70f39b8a09e70b9f93f1314e8aa164563a17b1542c4488599d3ac56488ca3ca10de64b153121a3150d284aa2073d42e629d11e869422858ac14b576bf)
(k 7 11 0x12312679a47130cd5397e4e42d6233189c2c8da463ce2615389abe2a4944c6273f2be1644c578a153c8c8e9031bde647479a9e461464ec8d1346d92c51229a9538e9036485795d1d15e4e97ac9142a791c54378af17a81a46462b2b2c95357984493a2758b2564c2d7f37)))))))
(br 100
(br 143
(br 95
(k 7 12 0x1372e44bb2c48889b1cb95d88dc4cb932cf34b947354942e5361ef154f8789729157832c7b488895cc552e51af41e661a3ca39a89f48c91a3ca330e2a0c69b3cc5c646799868f1e65ea8e4a9d0bb5092326eff30d2e2254630ca31e66198c4257661a1d3ac5)
(br 99
(br 90
(k 6 8 0x3aa6c4d91e3ddfe6311e45497bfd361fe9b25d668727c9ba4a5c88f26cacc94b99189b819ec5565e9d93bb99494951311e33ae6964bc97a1d3b11f179b92e93)
(k 7 10 0x1867d2b221c9f24cfab108bc4cb13dd26b909f1fe9b5d842a5c8f11e935889325c49a3c8559a3491a065462a26a7d1868f5883d95509126478f71d5d92d10a3d87ba886ba4c5458cd435c95729d1364792f21cfe2464f9e44f95991a1d3a48cb322a9ab0dee23c2151ec311e4bacd62ad))
(br 87
(br 43
(br 75
(k 6 9 0x137292224a4a74faaac448a89d3a865c8c65b0c78c4d0a5650962cf44294d4d4b50bd44d565e45535898b5455ee21562b9)
(k 7 10 0x5543aa2f733c44293a274ea2cc9310a7893aa38b85ca8d473fc555732f5e9bc27d66618b330ca38912162ea337d7c4e58a5a90a4bd3d7f851b15e256429c4cef4e87b962630b1aaa7b175cc8c2449d3d85aa45662f43a93a62c4cb14d8a6a2f3d22e5eae5261274d0cb91a1c429222b75158e2b171262158a26c774eaf54737))
(br 173
(k 6 8 0x8ba4c618c343d7c439ae258f1274ee2cc935c8b93c48aa75466f06f3dc47a1d6621cb94991513a6f1ae930c54793a23cb38aa1d4737)
(br 56
(k 6 11 0x21c9710e7f12e7526e2e52e9324a244f1112b98aaf41e4b121cf7499554f4f12b2812e458a3e461869117293172a3379111e22cdff3d2c449ae52e851e2159789fe84cf52e5191d12651ac51ec5)
(k 7 11 0x40cd5151722264abd05091e75226469b91b1868f3c66a0d6813c418cc348a3ca4893a6ae62a8507b4483da5c9f23dee588b1225463c45c9473749ad425dfe14693788498c7394f449946afd2424e6f5109318eae3dd643aabe3dca39dd751ec5))))
(br 107
(k 6 9 0x3d9369d09f4eab44b93ab909f788850f742ae4f14bacc46845d2621d8a653c43d9ee4fa755a0f74ba141dd264fa7572a3)
(br 93
(k 6 10 0x23d6ab916a46bc49d058a14b55c9e211e3d93e6197423e9a9ea6ab14ebbc44c62bbc48d253a3cc5363257e5aa4ad5155cbdc27c61a3e2e13d91a7cce27ab14b8424e32340c84acd0e30c4bacdeeff)
(k 7 12 0x4b96ab90a33fbc44793e4881547944d5443b1484cf46290ab14bbfc9b89b9728f2bea4a7d6a10aa5a6f490ff4393f5f488525e71b0af8ae9179cdc45cf35aa2ab92929b863afbfd2ef70f75187fbdcc518ab109eacdeeb94b8f727c4ba3c4f849ca6ad4388549d1eef4eb0c10ebd4f9ee1868bbdd463c44dbfc518ff588a37ba3d6a126ef236478499e6b522f155cbdd2ecb))))))
(br 119
(br 123
(k 7 12 0xc3a185c91ebb286c71729eb4e5e30c5153a51542c715a57cf647110af31c9f1ee47130f632d262fd3f1b0bb0cac31ec8f4e84ed14ea30d2315e23c7d58d150a2466b15e7d0d397a468f5ac642c4cb13ac309f3583299ccb5091ebb04e9f48f4f50aafa284bb2ca48cb8ca3d6a2bcbb30d8b17)
(br 98
(k 6 9 0x429269eac4c30c31ed42bf11744c47c254245d134eaec3fe3a2728f2c42aeb9a3e733d8b9372fe361e31748e26af)
(br 93
(k 6 9 0xbf25c95a66ff13e11f1958c9c0f649a74a213b11424ea3fc35a757b2f035a141728535a767a11f5546411eb942cf563171262d4852f53e13e6b09d33a862f13)
(k 7 10 0x11e24d2eb90ad2e5262b53ed711e4650ec322e91a262133d4babc658aac45393a84995f139a8af32d6a0af95c451718e57c4d0a21519067509134650ad307d23d6a44d1942abc4de368c8b58bb2e662469d196579d4919961729713e7d6988bae47d1458ba468f57a167ab1))))
(br 137
(br 95
(k 6 11 0x3ac2c5199650a6af70f319ca163aec5c8b91d6165145cc55eebd24a097cd62281d0cd71e63190ea1338bd0dea135d469d26e4b9465086f21d3ac5)
(br 87
(k 7 11 0x27e9bc2c7898f2f0f75a98b170b3a9b2f8aa1642c29947237b87ba7a850fa59ad5252a619c84a8a8510aa34e9e2c58b90b0854493a9f13a5c8c54566e78a4dae250939b8274858ad365e10a5e91297a4c17b2f8aa7c97a6f0b6b85ecdc8da7d0b043c55463dc8dee1469d13a4adee9ea148ead485c94a9842d4c81a8d3a78b162e59)
(k 7 10 0x25d965d9bc509364990b11a50aec42a4c588774e885509be5ec70935c95a08524cbd8acbd66126c551b5c28d3a2156225f0b5999624a8d2d4850d69d5d82c9427711a4e97a6b34cb37b8bb274358fab513a2c542ad1762ed363dd06856384eab45693ab91154887b4eaf5ae9f)))
(br 140
(br 123
(k 7 12 0x87918c57fabc5d95f2b0f34296a4bc2d5e7376392f3cc5090a49cad7610a979ff3757a3c8b89327c3b94225c8342bfe4e14542bfe5608343d6c5b6932b978af24c97bcc1d55e508b1a1d0aff9bacc8a879a74ea2858abf05995f1515ec597885315e6d726679842abc2c50a5aa3e2e23c50cddfecb)
(k 7 12 0x2bc4f97227d5ed70d797897b1cd718630d2343a063fd2f48d5ebf4ec545f91a3a8b34dccb2e50a32c4b9a659996ff31c8aafcc213b3731d1708f57996ffa8ac4494f34e98e2fe4e2bd5b0b147cac57b2e2e23c42acc45d622350ecb2a22848f4eafdfebb1029592f1628f28e6e2ecb31a6215665da3c599769725e9eabdfe25e47a6ea32bdae2bc9b91b1b51e25cbb7fa84798a1246af43a757ec5))
(br 146
(br 95
(k 6 8 0x1e70b12f3fd2228c3aa4616bd28e292a10c643abc3fcd66baf62a284af40cf3142359aebd85a74518f321c5d985422f44bd2384a1d3ac5)
(br 107
(k 6 10 0x93a8e23c9f2bc9d13aa38b89d2f65f1517a207375189cc5d5ec515e11ead27c9babcf22ccaf16634d5e5d17a34cbd4ea7e5f0b)
(k 7 11 0xd32ec858bd8aacccb08348c91a767a11e81a7337858b92b49d2ce658ad275679ba8c4fa832f8a95b4ac2728f9ea5e4e5473762abc30d3a569665d8bb4f93b0ee9b9d45d93a55d8b175781073762abcb311e59996bb43842c21d06c59babcbb09f5e8a0c550eb397bfc2cc4d87559cbe160499a68f2ce76a0cbe2ac7)))
(br 123
(k 6 10 0xaf1768f2ccd717abf32c4f9765785a90a9f2bd6665885314b547c5c4dca9a5d666597f1b1ae598b332d1e5248315a5eae53e1668712f6b91e9315147c8d5e48d7f15)
(br 107
(k 5 6 0x9797e2bcad78849cbcbf5cc54568f35f897c5d5ec5)
(br 95
(k 5 8 0x11e9d1fe48d3abb26e0f72f5ec5424644abcbd4b93a0979b9ec9ba3d42c5)
(k 7 13 0x9793d47996bb1454296ab1041b4e5e8d92f46d662ed1e65c542b62a2e50a6299610b153151e2144f9423591e1ada62048f2e566173554dc8f49c544de7ac5978cb1063192661a3d62af085578971094ba144bcbc6589d8888f32e12875d847aecb30bd8ea7aaf6284dd5e750c34789f658cb1868f57c5c478855989ea158610a3aa3d5e9715e658af32e1210b3d88a1d62ff)))))))))
(br 97
(br 95
(br 143
(k 7 11 0x950c54c86294e7bbcc9f4aa8c3a87fc741c5fe91cad8a1ee5563675236f327d2a9711b3a8f35188f4f846eaa3ca9d32cd047d54ee43886abcb93f9252544d53d7f9736326af37b88d9d47fa554e91132478a712e5392e3a1c449e3a8f3a87511e3fa64874885ea55194f93d2064bcb5e69d)
(br 123
(k 6 8 0x24a9ac6c5057b2313a28d2a3a888a75321164e94148c957a9f041a76224564649c4c97b2d868c513e434a148af40f250a457a9d92d1c1225c93b4b92a36f3)
(k 7 10 0xaf6293a538a7314a0a768f2521650d4f230af0afa3a5d8a12e5e932c553cac4758a10e1429d33d1e2a3c4cd147338f715538a7314a38af53c5646ef04f94275858990798aaf4955396210d5e86750d1ca394792c2c9594349478cad0d5e8ef28f2b08f95c7543154e84e8a1a3cac8cc758b27)))
(br 105
(k 6 11 0x3dc57855e7a66a7c9eabd4f2b23a8a9ee167999ef1915f151324ec447baf64621c2e562671154467a66a9e5612baba9c508cd53840a85622644990ea11e2a76299c9289d9ea8e2eef)
(br 120
(k 7 9 0x11529e4ec71255982154ecd95c5c95853c54938b36297648d4f199e8c50ea9a90a62a9c62c659aff12312721d3a53cce3213b330af9cb162e49c1fd5a3c927518a1127a4af53b4b08756843a4caf4ecf62aef)
(br 140
(br 75
(k 6 10 0x9395a7a23c4ab2e67170f359996f711d538cd2c656ff0ea29d325885894e79162af1e6f74285397365173154e8ff11d4091d4c9434351b3aa9d8a3dc3a8f77993f1b14e0ea7347bfd2b1f)
(k 7 12 0x32e6629e7b1714e49e2a274b332c49d233aa9e7aff10d579271ddfe2369527a9d2364eb154e63c7c47d332ee961454eccd62ef2924c5492f92a47d255984cbfd171bc408de7fd7c62c8d4e15aaf658bb1175dd149d31ddef724e09d3148553a3c9f176af8b92716665c5c4fc8dee2547ba844f54e5d9ee9d0854793ab131dde09d9394e57b143be4f150bb8b87553cf429e4e91bddfe83))
(k 7 11 0x2c61b170bd65bdc4e8b323ccb2e50a1ef1b4ac7c2ec9ea9c4794eff95847a54b91ee25509aa89d1c4f2a717acb8fc8c0b157cae2e6384eabc58b1e3e49457b2c63c7dee117a298ebb047cce2e8fa74a298e44433c5d3af7778ff1fe7ba9c7fb2c23e7a22ea77fcac7f98e27252eaa9ebfcc71e851c953d86c7c31d6249d3a628c731447a76962042b686c725aa2a629d7bbbe46a1)))))
(br 94
(br 95
(br 133
(k 7 12 0x6bcbc47d2faa93f1064fd4659cdde64b5ae5724a9fa3e97a4e9f1229789d439273dc834fc8c8f91faa9e66bc4449e222e62a0a35ccb63e52ca72d462a8c28e4e9d2aab916a8fbc66228c4f89f15d231b0ae439614fa742b9153d8a34fae64a13e8b20c4952d41bcc579316687bd0c8d489ec3dca73d883234912b93ea386d1c489254bd0626ea188334e8f254c50e2872513a33cc53eff)
(br 127
(k 7 12 0x11d43493aa731083a1a5e23a9b21d479b9278689d106b92464b15083a389babc970de31a763a20c872bc8e9329795b140e631d1e4a43656f716a4884e92e6323b03296236a3234d8224ce9b29ccd2568ea748ea629709d43a44a4a4a48d2a244e29f398aaa453149448d2448cdd671f)
(br 121
(k 7 10 0x9744c4bc3426e6e50840d321cd2b375192f0819fcc615531474df3712b8691398a4b474eb1496a464241323da5e8f0d9583091b399474711b3589d508a32758b2392bdc8684bcc63609192ae4a8a76464744fd2a2758b310b5246bb259b91d13a2758b31788952b3033c65b1f)
(br 145
(k 7 11 0x4ad134c50d26e14e23684cdd2e7b21a87a3b1425692cbd273584ec949ba5c9ba1a5153a87a38a0a8aef10e40cdf3753c544893f8e91d3285192e9f2461a12e9f2457229ca30ce8727d3b1f115495222a2a2c565613725236910e72b3d92d514455255c9454ea653ef7)
(k 7 10 0xce4e9a71522a86bdc454b94368628686a754727143928a0bdcd395c6c19651c349da588aa768278c4c274c6399471f12b4c4b988a362d6261bc89a374762848cdcd72aa92d1d118a8599469f1155c8c5789ee3f2f)))))
(br 105
(br 107
(k 5 8 0xb32bc85895a4af74f95f0d04992b1557ae47ba2e4be2621a92a629f2be161ec5ccbe2a9d)
(br 119
(k 7 13 0x872bc9f23a97272143378e88ebfc7fa7e624451d10e3fd3f31a3ac4a3a6e9289704bbfd06444ff4d9727f1629797293aa84999d171e24ea1ca4a5625f2baaa5cd63fc8ea4c788788e6678ba7c871fe4ea5d431513e2e43a9229d35895a6e731229d50bdc3d9623fc931e29523a9d5788ba0c4ec7546c5)
(k 6 10 0x51d8a86cdc58849c565f2b1626294785c4c32e1a0cba3ac48d90659997159590b89a7c978b165885a2b2f162669970d9bbfc7f9964bcff5987fb2e1a21b3921a9f8984b9bc499fc4353659a7e56f7)))
(br 120
(br 87
(k 6 8 0x8ea2a62cbc4dd470d09328d3962c4c48e2a4558aef0b926e9dd262a1594ea565a1e43aa46720ef131e45aa8c48d4649a563b1f)
(k 7 11 0x6ba486b4ac7c4d94b48cef1325685a2a4b539277158facc6691d8989f2ee1a21c8d1e6970f34bd1c8eab24759a4ba4c6584de271d79866ce62e6f1518e91d336720ce4ead4c598c8e3ea706599a97aee3a0ce4b94e25e33ce433cc50ebb246272cd539314550ecb8fbfc24e2a3352f04fcc53b1323e9c89596c5c97c5576ef))
(br 90
(br 87
(k 6 9 0x4acef1377bacc9bc7c8f8918b39ba462a4751f81a744bcf79b8f759897ace3eff0a71267f9477b94c7bc6d0a4449592b51e6ef73d9470d)
(k 7 10 0x2269f0a795a26f725aa48954f94f1f09396bbc25ca78fc347b853cac98bbc29e471f33bfc4553e2743790e33526a78f895a4a9bcbca59254b6365061a9f7b8f77facc25d370469d449c74398d28ebce6ea78f8f723e7ba4c4b89749c6dde12620e2a4c562495ee4c5768711d669ee91a9dfecb))
(br 145
(k 6 9 0x10d89a7c29e5613f4589bdc538f34b866a9e1b1f0ce13e4b8aacbd3653a363eff0588838ac353e21aa78f88fa5cb177843aec47d9aa77fb2c7b8f71727f9acc595a268f8b144e1aaf)
(k 7 11 0x65c34af176d73bc50ca19acd777857cdc42ae4cb86bdc4351b2e526448f3236869bc779965ca4d0a35c8bae51b4ac7c95a1a8f91f2cccb7b88b87b24d3abb779ae23b1f12f49bdc47d1597925515eeff23e51c24cfe37bcdee3dc32a4dde21d152c4a724a8abddfecb10b7b8a723e7ba5cca51c5998a4be2a7b9bc4565e89925455ee934eb5e6ea1))))))
(br 88
(br 95
(br 121
(k 6 10 0x65cdc4f94f1f2066584ba549d25ab58fd644243d92b2d21b3150898c4d1f65d1c2d4978693a5c93d1731f8184acb462cc53d508bb31c9bad597232260972752b317b88da549fad63f11)
(br 79
(k 6 8 0x3ac6495cb51f172478e62852e4b439c7d3a9521616c751fe3391e878889544e3e3fcc71fe7b23d42b5)
(br 127
(k 7 12 0x33a5c8f196830834e8834a9bc25d375088fa5cbb4a9ec398d3889194de0626c33a5c81a3d5e28e9ba6c8f14e8d2559628b2b4f446d97311424f60629d964f55f5f3792312b1f12f2b15e69cdca291f9ea63713d9d450d4751555889458192334d5e47caf263033791f444af3da6432e1a88a3e25e91abccb40d062d47323e9723f2727b039584aabc9ea630311f4ab2d7687)
(br 133
(k 4 5 0x8f8d35091557d1c3a9323dcc73d90d47d0ebb)
(k 7 11 0x4eaec4551163a248aa3e2ed8e2072b47ad42d62250862c4d5e2e45cb1d138f9ec579964dd4251c32d2b5f318a132c4babc6595e710975099645425a5d5f373a8255731f284af4c857a5450a0657a7423d426595e11ea118ecb2bebe631425799640c47a8453b2c4a93aafaf9d45089d8195e9937911284af18ecb15e32e8e831de538a12bccba3a3f2b2065799613a958faed0f23)))))
(br 105
(br 119
(k 7 10 0x31d371973d25e8b89bc55197fa0c91a264f450997378b92344d8e44432e6f1527b177fce41fc971be2e19c9d32d0e10e8b8aac5d7267115a3a2ecb1158bc6d272b12665833abccb226c73368e26ea126f558a8c73fc3fd2a4babc7f98e0a38b97e6e9362c746693a4c42c8fa38d54aac56364c465cf5fe9f)
(k 7 11 0x83126126b941cac4290d9cc4c4a88342b2c2ce5622345436264ad1946c42c35969f13e32d1b2e55e09f42d14b9898851cd372e63221c8306fafcacf309ed150a9f86a9c6591729c8ba16b332e6e45c48d5f4708357cbc2165e65a7e26c71e68c810685638ff39898a724cf34be560b34e8f386cac232852d62231d43134fbdc2bd06277194dd662469f2769bc6596ff))
(br 90
(br 101
(k 7 11 0x11f371179b8679193779c7c14631a3d0d9188f46c3a93341c343791531cde2eaf053c5c9bbce3e54c9bd1d5e4ac96a33171598cbcd1ef708ca6f174791328e53cdd5e0ea8729c938fb1c2773749895c45194550e2669ca3d1b2728acde2eef08f13950e46a73a841d8e7623f398b88f29c3a9073b1363990649c5e6e2eb4b4e429c5391931819d48c90348e62bb11195a1a989318ca0d0eff)
(br 99
(k 6 10 0x49c97bdc4ecf38ca9c79850a0649bcd4e3cc25ef779c6507371264dd1e15f2340c23d113d93e7326e9353c7c5389310e8ba0ca73389f79c4c508837f8834393b23a41cdd26ef)
(k 7 10 0x11f44c4d9064ac9520d1ef710610f4b554f75451e0734aa3e3eff09f4653a45c93479feef08abdcff9191128e3e899351ee8fcb61a47d331fe4291f81cfc8f9de5651d53cee3218c7b07d8a9179c99c478a73d8970f7034d9d43d88f3192f4ed174991751c74318f63dc9651a0e6eaf)))
(br 140
(br 99
(k 6 11 0x8d3dc234970ae4f9e6aa08379d15ee850855d95a274ad1764fa152e1ff3b2ab2f41c548991e5387915447e467fab52e0f39ba4e8ba3c49cfcaf12657cbc50c66a633b53bfd06c5)
(br 87
(k 6 8 0x11540d1d27cbb22a23d2a3fd8a25ef721aa29731728aff42a0c545453a8558a92a24648d1eb94287fcac7fc758a97)
(br 101
(k 5 7 0xcd19a4fc5c4ae8a22e8f79bdc21449b362e4f8cd43bbc5462e2628d439317b8872359aff)
(k 7 11 0x13e8d897798858ba9c1272b97842a5de6284971174bd06854fbdc16d1e4f9261ee83428ad47449a0c42a7d3a3144c9d41d45556a84932aa9593e854bbfc4b89e917a2a7440c938bd449f16612b51275068704ad463e977f92745c9727dde4c43a92a42d348f90e3793e48c4abcd1f430b34f8832cdfe25717778ff4ac95c5c216572347d15eebb))))
(br 145
(br 101
(k 5 8 0x3fcef2729e8efa2843a3d2aaf11542b1c8f847d0d43aedfe28dde07b53c7d8e8d)
(k 7 12 0xa17f842a3ca17bcac4fc4c479422e435936ff4bc7c899de18b094b49d18a4d2163e23eef20c778214c7558fa3c8fa061ec8342a9d1a47c27cf32fc4c5562a13b1541bbd42c708344cef3589ea8b2b47a3e868aaae48f17641c350a1731f23d2a21a9ea727521a4f5fe832a71d6288f47d1308541b1c9ba2623e569e8c79c8c78eb1542af))
(k 7 9 0x4551f25e79bdc4e88742bfc8bb2c1be2e0f68123d8a20dfeaf10b51cea22f3914f31428f31cc8b9e68324d8a45d69085579ef398ab1c4a82551ebb10acb7b8950a38fa155e23e856382be6e59a142cdee21a47bdd5f2b059cdc8bae50a206af4ac7d2f2d))))))
(br 79
(br 95
(br 143
(br 78
(k 6 9 0x97c4c7329225cd797acc9292a1cd72f312ab885d43863232b33a92d464aba7ef1798789953277166398734387fa8e673189a94e9292a732ae96aede6122545492aaed324d)
(k 7 10 0x29ccb18e53996244c15ccd4439e62ba3a1e4915c533250cb469121e289135324c4ca09a998a8f31feb31e31329ccb3ab3418e4611f492e5e61e6911728d5d91b1e6f11233b91b2518e51de3133a8a18f6872862448d9abcd4eb50c646de6244ea17278a8d1248cf30c13a84c69b1b799cd4e3cc3994d3cceeb9246ff22679bc57695))
(br 133
(k 6 9 0x78c4c49d3a5ac94274b58694749e4b2d041947474fc41947278694714b98cfd2f1332789c4425ef39286789845c94954c897c4de2a1)
(k 7 13 0x79a54939237f9d4939570952357255d3b11979237f831a34954bea24ac50e2286c9d230c74349d889961e26750c4e8ebb2462d49da18a3a744cae51b958ff51d2f1a65da554248c17653a5646ff65c547f91b7990d46d2309d91a36f39691b05ad34752649d98c4c0b5256e34393bfc23495276628dbcc388990c6799324d4ec8e2244547063a4932ff18e4cc8d42f7)))
(br 90
(br 143
(br 89
(k 6 8 0x12f095c5e9228e76f113b788f78d89d23424de6815c8669e7434c53b53c6444c8bd253a86893275e211a40c5d734b)
(k 7 12 0x89a46f7274888f10d6975ca4c499154ea8c398b929e4652d23898928408fb4b5c9ac526965ca6ca70d6a5c4d26c71497b86b21a7710ea73d8951022353ab9286afa9629e46c7123539334dbfc45e26669174a90ef1339332e6a5a4c9299a4a8a8bc487234789d22a91a3c78a541a52a45d5f40ae54609d4a8f75c9ac48a6c8f09d91a9de6bb))
(br 119
(k 6 8 0x45445636f70cd8d88f4e86728c8f8a891a768f7bb4c226f1266ff0ee49a74ce4cd1e4bc4ec5d46bb)
(br 137
(k 6 9 0xd34e878abcd385828cee9d54577172a24be2a1a679a9ca59ae16c71a625576578b32bd7234ca59a6c186a3624620d83476384d58e8317263d25e6f7)
(k 7 10 0x12f42cf722a49def192162e5194343ce4a106ff8cacdee2ec41bdc858b90f397a0dee8f0f39199aa763d0c57869967178a87fb354e1515999c919268f28e24ea2ff5d85cd4b47a4c0f70d3fc8aae506af2829a94b8b91b97857907417facc10af386b4def2b))))
(br 105
(k 6 10 0x10b2549d1ee3c43ab349e9ee779ae9553b0410229d326692f28d3b173fe2a07592c5c97b5e164bc97cadeeb3)
(br 120
(br 93
(k 7 11 0x89c5c4f596ff27aef1de28d3d8fcd4a3843d1c45cc1b0d2e3e3fe7b2512f95a267f93d10e97cd42e6a2a48b99ec5455cde5269652cb7258f8a325e3b95e49c4dde9d0b932e3e778ca304eacd14e24d1e2862623c45646cb7f91925f150a1a3c4c26e5a52ca1a3a2b17778cb284658670aa7732d1a4f54323077b38993cc871deae15922b513a933235391311f4b48cf38b96c1c6468994679a5e3e95)
(k 7 14 0x93266a70b63cd4e2b4cd05b66a552651c7c4a8b64994e1464aa4c7996c4bcf335a265192a9d8f86913a4aa4e2ab903aa558212ab93051577891a9dfecb12f8988585832e26ad19ab98fb1c32d2a8994625526494954e91311f35d2ab91234ee3ecb8a84aa4ca323f1385abc7f892a57173fe2a8588999b3908ba74cd3792e4d6bf491e73d0cb9e86f25d460cab932d9b3b0851124ec95158bd2e3eb3))
(br 140
(br 93
(k 7 10 0x3fc0aa8f2162e52ca5a7b237fa541dc43994599d53a2844e9feb3429434aa5c6595789913778ef32dfe2568992b65c5c48d96ffa8849c4c49b2c409264ebbe6614e5c887276cd7f98f550a5aaf2358dfe958f88b8f39383bc4e4648e57452a23cd23a29fe9525a22659c5d23abc95ee8d)
(k 7 11 0xb315e669d48518257a541aeb32bc5cb1e5e2bcc718e5cb5e77151155c91f63897578d73fc328aa359731f59a748984eaccc13a89eaccc74292a1d4851668d66a9c3cd7211ab911a4548541ab58e31c8a90a8312a97578850f34ae8a10b570f34bd3b4b92a34055a5a748579a5e12fb1a15fe831e64be2a3fd2f28af33a8409fe750969d42a5d66f7))
(br 145
(br 93
(k 7 13 0xca6b3357226ab93fd2b1f0774285f1dd3a47d2b1311f4ab2c978a718f137b8551cc7ba3c8f8634f596ff4aa84265ee3fc4cbde5603bc44a1a2bdcc78995f3fd9618f554d46689d13a8f1c4c10f35c99cd63cd361826b19d97331fe44ccd63c74495727fa1a1d44ad449d47892d7463d544ad45362baf75449d53a663e8d)
(k 5 9 0x19689865a848d8f93a44ccb47d7211b1f19650c4ccd53b1c4e92a47d9632c8123e89b1d42af))
(k 6 10 0xaf23e7bacc2b5eec718e7b996778a2bdd0a3bd174aaec31c5192ab9236b38f8d726a4351f3290d46d0ab37b859ae4cb3bc256f759a3e77a748b9de63a1a851de8fa557697)))))))
(br 95
(k 7 11 0x1434792a230b0bb226aa46d0d2e42e57735a88a366851a252a04394ebb9ad453b1f0972ee5a2ec955080af514b9766693b358f89526a1e6627528aa3a965da7622f723628cbb5087727e3366ea38f88fa6e6f48e06c5)
(k 7 11 0x1131139189d44c95788f159c7c538a72845ca5e3e4651747897127190a19b9495452f1f12e8f59919232c111eb969bdc4e94e232f70974e87b93a979b9e31f598f709aa5c6f8fbc485b4d7206551a8453b4d8ad72264bd133c4d3858216b72f25e89a84d36291314e478c597c644298aa113753b4deec7)))))))))
(br 102
(br 121
(br 95
(br 143
(br 150
(k 6 8 0x6088927533350a5a18a56ba6f030774c9970d29a12a7ad3541468529c41fd4ac1a8c04528f10a5809ae8e4349d2adae30451a666f0b)
(br 168
(k 6 7 0x157291973d2021dcd781c74a089927c6baad4189cd42f49f0ca78a94ba2ac78a958228c3aae5330d)
(br 141
(k 6 9 0x4c5292162658b0d0de5593ea38992ac5595c33ace6e2cc9f2252e2cc4a91a9f7b8788e42651228d8a4ed0446a44468ab62d5cef35)
(br 159
(k 7 10 0x26ea4c752908d2d6ba4ec444463a2444e93644cff814c895506ea2ac9b435e33527a9aa5210e2acef67a090d2e6aa0919aa666e26c43aade30b0875283ba8d860ce234952b9ae439a44d09bc75351d941298e6869dd56c5)
(k 7 10 0x2249dbaa3426e9930d464c556c52629e8c52766f5d0c58e9759e84c947ba87178a466a095ba89932c4ca54c621ce33506751852902ab3b8992950ec5ab89b8996299c9abdc529ea4c5416288d3c4919aa76bb0f)))))
(br 123
(k 6 9 0x4ac0a54dcb63701046933314d622295965ec4c25a9b5e92b16b2d10689cd53e196889d465cd4c54c865ca42750626c958831de6e7f4ccb54b0d)
(k 7 12 0x1dd03226f504fb2e5e51ca3d0c55a5244d0da3cd61ebb052c34ee2651b13313123559330f7aa06c5017b0d4464689b5e7e40ca525abd1667aa065ea348988d8dd4446d0d5eb4c46d235591d52b166e02051a9f0fea5a898b1d14625d664d98b1b97c049f84c5eb378d81dd4a8193f7acde521354a5324fbd65e22297b1c97b5c5a8a56085d14b0d274894ccde5b0b)))
(br 107
(br 85
(k 7 9 0x22ec51119384cdeab11eac58ba3c49d628092785a7c4e9555891314b1180889a4d8b3f2164b4a8c5c93a6b3f2721c65ab349838cb49692d38af53a0bd91927550991c65af5588234a39cc5c3c93a789dc24cbe1349e21e46435e21470da0cfd8b1f)
(k 7 11 0x81a227aa3d629b0853d562a31355ca7c13a9f5c97a47c8fc750d3d56229459c7d1126e7b9011c63f0d96a5c599134353a27ca31354fae442a6a1fc3f96c6f52ace3e2730d62bc48089f44425a9b3f93f0d5288ba3a9d12e404f74fc357a5c93f11721a855197c9585ea6c4da4e2e7f0752944fd068586a7d62d3))
(br 99
(k 6 10 0x2d4a596c9c2d603114346287f868528c55ac0462c351f37101939318b91d11e4b4ff0d9ba5eb30f786b2c4b88d4f893135504d641a7d6a27c418a0b15263bcfd56093a8aed0b315e313)
(br 123
(k 7 13 0x8fa7c8fa6c8f09f89a3e47cbb32c8884fc366a46d1744427ebf0d42ace5a9709723c4da7e3e1369f899862c452a5c58a3d9609d27cf246cd42369f9ac4c51e5a1e5365287913e52a0e6a62c35670f21a10d9aa7e2621c9f13e8f8f90d21e8fa1c41a3c47c40c4e6a47c10a469035f8dc065a2172d2233586a7d6609b86a1c8ba1e8889b86a3d96b525625a9b23c4391e16a60a0c8f4fcac23d4a58b2e1ad3)
(k 7 11 0xcb69ac46585a9e291d4626bb1ea3c6270b10b55846cf50d9189515665c365a1735523a950899cacde31f03d68eb35888f17ab325acb13b135d8ab21a1dd572d274c332c0debd4488d1c47f5891d3c53ab38f8d311e13a5cbd566246f56592789aec2375b2e48359c2c49d1e26ab9434f13b9862167721c9ac4c8d9e34927a3066ab95989765c7d3f0f)))))
(br 101
(br 79
(br 139
(k 6 10 0x2e4bb172934bbbc538b910a4aaed2f190c796919538b343c4b6aa2aeafcc68a7ac8c7f93d4ce8b195da345388508595c6cff1333c93342c3562d3)
(br 127
(k 6 13 0x47d0117646891c55debf0608f33586a030f26a77859cd63ef10919665747c9d9ac8fa4cb10c12364648ccebbab92324c83639434ec59a354f191199e8ef51e2a48e02d3)
(k 7 11 0x25d132270108d45626bb1158ca023c480976bf89b1c18e8d9183cb1e321368ca6b0d78829e6b1b2032d0f20cf4748d36172751e43ca6633155fc7ca2a328f8d315a1ac935ea5e36246133234bae448d2f1b8abbc8f92f25f013b8869fc3fc041fd671f0b396aed2e11b434f2b10869e27f9a9014691b69acc4b57226abb2c61a26c8d2c636f5a388d1233cc342ce8e23646f11362cd1b1b1478db4d4f0f)))
(br 97
(k 7 10 0x4054f0f0a75f92f1f11f4b61ef71ee3c5fe25c4ca9e1e23e7ba948fa9d7f3508094ebf8f9ee7f888cac4b8b34ad4e1224bacdef43879fc2949bac5fe12ea55f9171224f5e2ff11b4892a46d2f1f11e18275488794a88bcf4e30f5391f3fc4a9322cd2f0f09152afdef192027897e20c9b92b4b6027bafd4a22a7fa0c4982666f153fbecf15690f08f3cbed62ef)
(br 88
(br 127
(k 7 10 0x11a8b0838c90d465a68711911641bed8e20cd343a649489cd466e2d48d8b84199d0e26b0f107197b839a347ba0d328f08f8c8b39a9435a850e8a81a37190809ae728dc8c819670f46a9c7788b22f5146df62769bd5c4550e20d8f2f46e323bc80a1da693)
(k 7 11 0x4641bcf32323e1266748d1a28a7916a56d463269c5c4d91a698d38bc3c8f89b8694e12d80cbc95c5d1e1265da3c3290147cbe328792f21ea725e7f69bdc8f91f0a78fa356a26b1f45df64dc2ed1f171012b50e45d271f1062ed014751f2f8cb1c3dcc78c8c79181f62ad322a8dbec7b98f19498699f60a1bdd06b534e5e23cc791c550e3dc8a895d368a20672d30c646d46464fb49a3e2eef))
(br 94
(k 7 11 0x4da2496aec7f11a3c437c8e3e2346f45e1ea722e97a3e4bd1f4356a8791343cb3435a6f704b90f154065e47c4bc048da9e46bf0bf34d4a43cf11fc8d91d8fa028d53bfc9192621c8ba4c379019188f9ef174544dd131b49a5d6a0674387fa0c87809eebf1ee9712d5a9156991b7da4d4a2ec4563e8d8adaa72d22b1b252d38ba4d46ef)
(br 95
(k 6 10 0x18f010ae9b98e8f83aa526725cc7808639ed4f231233bd2f8a88aa5a60cbe0225b2325f038fa1c22a878f8630ce83119a8982878086334c95a0dee03dcae86244878c9c443a354eff)
(br 127
(k 6 10 0x2d4fb0d37b880a3e8921e419a6f75aa3c43a3e232878084650f34cc68f0838c91969a1deeb31663dd06305f6236fb234aea371908f8abbd6a23c47b05a6932a29cabaa3a362450f22e43ad51aa7)
(k 7 11 0x21a4651e22e33a36b58f834e1b1787a9c2d4d39d84bc7c69896a2b015aa3c34d0eb39788fa1ab511e4ba1e56c6459a1ad38bbdc3dc8cc5d1e1ef19049a6d6b019788f1190c29b5a91a871195aa4e3ec70f74b846e3e97236fb499010ea406769345c80844d862a875a84791943c0582ef)))))))
(br 96
(br 85
(br 95
(k 7 12 0x13548c3b90d43a0453c6c4050d948774366aff10d538f54361614f1d628c544cfb0ef0d2469aa22f55d8a2a5b1b80c9c8690d53a1610b8dc3d1d6290b3fc1dd4a91c6e033710e18b1d4d51a08d8eb14f511d93c448ed0c6291aaa87523446b163b57ae90f1ff1d4448e91d6288d5dd5caa077878778ea741de6abb157878ff11b578eb15021cd2718a7729e371f)
(br 127
(k 6 9 0x9a9de3e42d1f404c543accfb23e1339ac7d76222234ad8e9d43ba960256d0d26f0113340d771f62a3c88a3a51488cd6322f51117b438683ad54478fea5272a1a37358f98aa7)
(k 7 10 0x10b24f010f589c5c2ec9d1de6a275ea23c47a36b33ac7c598ad628934451e8991146e1a7a8c54d44e66e1bd35a1b0c479231b8781fd3a1952252d744d5221d46947ab44d5231b0f54d53a294388d335488529c51e26a4d61e4d683433fb0e3ea7)))
(br 97
(k 7 12 0xa1c051e405670f47c5985dbc480a3efb34d1eff23e13520d3f0f59bdc101a1bfc80a3f1b23c8ca562f66e94842d0e1a7aa0e1e475352064f50b1917b0d7891943486c5c7a8aba233d4a6570f69a9c4b6161772d3ecd38b8949299aa9c539768fa3c4791f9a8bb2765b430f14391e4f946214f553ce61e23e7717649d1f53a148f8bb29ca53b841a94bb28a47e6aa742d5e32ef)
(br 79
(br 105
(k 6 8 0x1133bc89a1ad717e44cf559919435af0b2263fc59d163223e1af713a4a8ff3bd0d23a86b5d7a21f3b23747042d164e9dbfd67010f1338f743cef1df234789ca8a85c3d173be36a7)
(br 95
(k 7 11 0x11d0752ee5f19227351de808f742e1a23b0124f0d203193bcec25486a36a580a172d08ca2675286955d886c9d237b94514b2d0755292b1926c8d8090d2273585c440b946932bb0ee9d9a94a2eca31cd2a11a7311ab33ac7c48c88a1b275d89b8f92748d2d8093526b2321e20cb993d044ecb616f5)
(br 107
(k 5 7 0x9aae49a87510b9aa357242cf786c64ab9175392f28e3ef1)
(k 7 12 0x8f0c7431eb1312a17287c7cee21f430cf1f4d88fc8cd643c49a1e4f4f791cac7f8755cc7c7fa4687c04ef47a3411f17959178983b97253cd45e847498a745c8590b9ad5cb6958f9170ef191471f44ddef110b4045ca8b1728a4ad1320e6af74690d3fc8f085a2a6af723e7ac2ca70ea3fd0b0112f51e027ba16831ee95a2646e3e28f4580a361e22ebb26b0b26a2753d42c7de2b3))))
(br 94
(k 6 8 0xa308ba8ddebb043b4deeb309d435062750d69849bed7634d66d7176598ef1df2342d062144aaede2a7)
(br 95
(k 7 10 0x314404d24be061ee539a4f72323e40d1f62a0234c8098dee2447b53bfc4b50d4189b2047f1ec81a0e5220cea1070d0ff2d4cc2c47d0b29e7a18a80c3cff42d2f2071f2d839c6453c3493a3288a5f0147cee87)
(k 7 10 0x42e1e276328318a40d3a49a348f92f4998af111142d3b1272912688c36320f72345de2a70ee8f88780847e1a7d906771a58a1f68f49a8c7b9de25a88a6c47a4dae10b9a9579e845e7b578c91b0df5786a144650d43c4447a4d4ed3))))))
(br 136
(br 95
(br 76
(k 7 10 0x4341e63ea721e6b93ef70f250d1f55aec0635da7c3caae3e0b69f7b88cda47912746d56f509b3c8ff0d859d43de8a22686c2d1f3de6a232f747d4a28220ca798c2c29e6aa0c7dea9d09f9389f978bb25b0f7d9350f34913f2f07f29d8727958879235dd04619e63f15)
(br 81
(k 6 8 0x10b0950e68d5d8774ea7c4052a4eb0c9386ba4e955d88f9dc3bc9d3aab22a5391d22a85c3c8ad1c3f91b1f4e82961620e4e9d14d8fa547aa3602bd)
(k 7 12 0xf729c7d2048aa027b90d859d56a286bb29d2a9f14e6b887a9c6baed2aab20243c3c9364ad1c8aa5ad785943539eebd01c61efb8aa160ff3f21b1b4b6022466bc650d50d137ba947b863167013ddfe0614ec050e1671f2e2918a198cd39dbdc91966bb11f46893bd64669c053e2949d6183fc04468d722b274aaed568f)))
(br 107
(br 85
(k 7 11 0x147271628a896ac60225b334562e8f26a1ccbb2c532227353889aaecb14791345d239e895296033f2164543c91b3d53885cd51513d3cbd562255152a6a1bd5355dc3c505199f895454f224c7914d3c9d49a9eab14c895234b124d471f)
(k 7 13 0x4344bb1c295a65caf49792d25a9b49c4f5ea8d918c725e8309aa5ac797a5c8ba0225c79999ee8f8c9353d453cf4b29ea792029ea5c454f6b9878329353d51b3f09321a63a1e7e87a2e2e65f2d1366384da1c97a2e93479e5f621410ea39fc345192e4bd26b969ac486a460f2b1041a1562c72e63207b9ed7a1cc7b22ea358c35a69f))
(br 99
(k 7 12 0x10121680c648088f9184f8ff27d06f71864f94552c063211f01080cbc8747ac4979153dc97c051e53a7d6a08ca9e1680cfc26693a32a780bfd5743085cfd5629c5aa0c2174d5a90b55ab491a32994fc4c1d53621a7553976273354555a05b47a7c3c902ab09b0d69f5691f4b5a91d0ab4dc56464748e8afccd7656cd6331f0a3ac4bb157019f8a1c55010ad2c4aba1ccdfe2ad1915661cd63efb)
(br 83
(br 105
(k 5 7 0x4ac9e9329f1862629d4353e47bdca993e5582653e55cc6b630e570f)
(k 7 12 0x1fe8fc2c8d143435fe1274fcea8aaed0107956933398faac4f51a44dee1570b2363f23023d1a9f9e8c323c2648f46a7dee24f5b24e49d87434adfe13f1b11e5aaecc313a27d0d9383ca6449a3e7e8daae3f1914347d3a7f85c93b434f94347d564d491a4e4d5159593d10e55cd633430f21fc8f55c7d861624e8c32acb552a3c1e50e5151b4f8871fd868507ba3d0e2751b2768f4f91b55a35670f))
(br 123
(k 7 12 0x8723c16a46c8d1e9f11948d3f131231ff194b89f4d51a23d6b1f30c0b23ed150d2d4bd4fb4c4698669897a4cff21ec34b852d6d4911f4bdff0143850e1a0c75f8d9feb511b3fe030f21a5c55f8d9ff1922e93a2697b4d3e26b1913f0f2d55a08334d0f2f21e4bda61d443ac480a9632ff09725b0f8cc5d1eb3)
(br 127
(k 7 11 0x46a325aa3c24d1f1f12e21c932ad1efb09ecae1e23d1f8c88c8ab9aa5df6c311624e8faad1910b3c8fe4ec3d3e4648faac8cac52e20228b018790f5250124e838ca7c7d8fb4667a4663e27b0f3eca293f1980a5d0a12780aac49e030f26afb21ea2a3e14316b5b93d16031947acc42e322369f1568f8082f62a80841d253d58a5df6d3)
(k 7 12 0x7f5150eb108dd7e3eab2022cc47c7d3a23d62c3166478fb558ab4ac30caba9bee5a4ac5587161bed1f4eaec24ebb47a561fd47257150add14adc6e8e19c9da8c5ccbcff0115b429724ed1ebb17226b578dc2d6628c91a3cc31358dace3e23e435133b9364652b47aec878b52ac47a3e8daf887ac5159391f8cacc59851e8ab189b4e2e9f)))))))
(br 141
(br 95
(br 76
(k 6 9 0xf703b95d470b3fc629ee539ec3dd2e315463d43bc7d4ec323e7a8f547c774e8f547d0d538338ef0f62aac6187aa754625a8fcd453bd61630dee1471f13a3bcd653af4a3a4e53bd62a9f)
(k 7 10 0x1232027b8488ea80ace3eff23e7b8771671f3d4ea9f1013b9ea0e2529d63ec31239b90f4058aab0245019dc2cee0d70147c514f91f252629dcf5618859dc348a53bb155648d4749c7788ea02714591a255453ba742467b1bd2a46a9d7aa3))
(br 99
(k 7 11 0x13f1914e215de1273707161c7cef968a70855894b011de4d5fe23eff52ab49f8ca5c3bd2624d4e18c9ba4d1e2bea73fcef2468b9012768bcdd268f5289314f4315f3188f49c7c42a33134fad48f87fa5c8f5888f11eb14042652e57d1f1f61bec9f9fe4f90d1625392662ce49f8f89f1f6ff2be7f9362053e3bc7d5aab)
(br 97
(k 7 11 0x2022c4bd7fbeca39eeb30ee59c7c559193dd0b156ad59a7c1eb018787da147da4dfe4d54d43cab26a629197fa5e3e8f1354dd2b87869cac8787712b56d8a857fc66925e90f7a9014ad0f13213e6947aae3ea7)
(br 105
(k 6 9 0x25df6ff22645c8f20285a15669f2561dc378b34fa1455bd61ea7047a2a4ee029f5a98a45c9918a8090124d4e1f53e85588a3155949558aa02972028aa7d7aef)
(br 79
(k 7 11 0x3fcf745c8aa022354e7bad4f123e47e770f0a78faac4ee3e85a2ea30d228c1f4754b957278f8ab42c96bdd013b89749ab4808f728a96c056a26c44dee5395f80a343d6b680c2e1e29d0120253c2c25e9aafbde3226a9d42de285)
(k 6 10 0x8fa4cab11f126b156bfc0f15297a8510a8d378ff49956a70857f8789f647c9dc04de3dcc6ff529173dc789f6ff4984ee021c4752948d9cc7c3d54f0f0a724e324ee028fbfd568f))))))
(br 86
(br 151
(k 7 10 0x1eeff41acc404c54bb1c419f647c47a149323e49bfd2e10e1071949bdc3ed1943bfd6625afb0f646526976b88511f96a5d8eb1058a0e328f883899193c5ae2325261e9d03ca2b01878851624293a7ba0c978cbfd669f)
(br 161
(br 85
(k 7 13 0x4552727c3bcfc4793ed726a4f51d0f285cd4ee8183fa169f176d796c3c4b9271dd8e0e631a5c2c49d1d646af99c314d24f49a871354b616771624ea7dae4d46931d030ea3c8d29f14a43d399a9dd4f1f119474ee818a723c478fe6294e690a63389ea5c875993433847b14f24e9de3eff)
(k 7 12 0x3c43c5feb310e315e221c45bfd2ec70ef42a1618efb23f190a5205af0f1154d52d87c2c7b8fb6385b25a856bc8d0e3ec8184ba1632b37fac40ee34a770d878428d30f21e4b8f741c65fe2e5ae0ff41c6447d0b3586953ad58e9f1ee1ee777f8b11fe86a144e9621de8727c4ea9c8f8f89f23c9aa9d0a798788a9fcbb03fc55dec77d863cb4878ef85a15e2c3))
(br 73
(k 5 8 0xef2d445517619fe23cef6bbec3bd86315aef10c545c8f0ce42e5b1f6b9feab)
(br 66
(k 6 9 0xc72464b62e7f8b307b18d2ed7878d714647c5cff7dac48fa2642c7f598b13c5ae9f106315e2315f6c3)
(br 59
(k 6 8 0x1feb31fec7087bdc879ff0159a7c42cc58b90b0d79db161e405fe49d35226599470b0a65994647b163eab22e315414b63e78845dde7fc7df6c3)
(k 7 11 0x972c414d8e295668727c539ae25c7f598a71154d4c53ca5c3caae87299230ea3fc4cb327cceab1ae3dc7b96317478f735d3e1aeb1156bb8783ecfec377897166a51625d98e871669f10e31df6c31660f2a731c3ea5c3162e63a1ca648c4faccce47aae3e5b))))))
(br 81
(br 151
(k 7 11 0x42ac4a19f6bb22613abd699010671dd7a9d2765eae469a8a2d5731759a7c7d8fb4991911eb5226f14f89d25a4ebc57a226bd13e4991d5eac4c517b1569bbc8fa163490b0bb2921662a64ee42c8faed012024b616770ba4cbd53e174a38a3a3e6f91883216774fa757abf17e13abf03bcb63e24e2ab94f8fb43c55e7a8fc64d32028fcb41065787bd44b52e2752d7d8fb69a4d62d7)
(k 7 11 0x30c47de26984ac7c69a16162d359c4d3f1723e7a97a11e9f30e7e2c43fa7c7db0c5590d0eeab2a8b34faee5a44c32a1a61a9da70f13e4a496bc6162f478d8d2d8b84551749ac478af5a60c58ba16f1053a14bd8788516293162bd8bb4d86ef069a7d665d92345c86a2f2d11786b4c4ec96c5df649c435292f93e77c5da6935891f43c43d1ac526a15c15d4b0f45d1f629dc21b2718b17479178fa4d56d7))
(k 7 11 0x26ab913649ac47d9ae44c8abbcd74f8f725cd75c8ff26cfb2268e9558abbc27d0a49b5d62d325a78a328a88f35c18a93216328358b1c48e2a1069d3144d91542cc5419744ec8c438d7418d320cfe895290b23e7a841a757b154fafc89a3e7d8fb779ae2268f9af2324610a837bc644191e4d5af0f0939a9fefb58847cac91afc3c5365fc7cef17a48cf18fc4d3ebb))))))))
(br 138
(br 101
(br 94
(br 119
(br 75
(k 7 12 0x5c94a34cde2aa7d0fa5710e5553d4885695cfaf10d64f52b1a7554dcf13eae5272f14a176a334cde5543e95c2868a731223e869d550ab949c5c22e9bd4ce646d373c546073a1c6cb9888732e526cf1722e51323)
(k 7 13 0x1a61e293519fc27cf203fcddfe9b1629310a3ca7da626c935a95c1466f24d9e7f849bfe6e0f14f9e449838bc53e9509327da6b10b1c7d2378a8c4f89b5a9235197549522bfa399c236a35a88da448da8c7fb4d3f170936999e33d7ef70bf28cd305551894d1d5348a848bad4e61495564a9ca845294225e9f3cb4c20e6e9ca5eb57f833d1d2f146cf146699fde287))
(br 105
(k 6 11 0xfb1270d43c2e65ef71239b9ee4dc8725e5ebf24a24e6e20c8b5f814a50c968e75147435255aa0cc94050e45c92d1d3eff)
(br 161
(k 7 11 0x3fc868c97fa7c172c94f89bb24f151b3c33d0e4f8a39ee9bb3d46bf1e2a70a7879ee173235f93e2fcf70ce2b9ee538673dd0eb57f845cdc78a1ca73dc37a221a47b1bc7364a5d9e9b1e251d2f5f85ca7c434b93c68ec3878f11725f85fae65a78d1c1e52d4bc3c89a3645993376792b2cca1256a3afc51e1a5cc3c5cb25ee21c64bddfe7f)
(k 7 10 0x97b3c33c7fbdd22bf1fe5f891678918fb244bd76f10f73d8c98b8bf2c29cc7e4615ac967a5c5392f7b9235f91f4ddfeb5051cdd9e7f8f243ccf3fde226ecf3fc51bdd92186a35f889a5624cc9979139bb3c2cd2b96992f70de94a1a3246f97c3c3265e2e68e4996b1734761c7d2e7f))))
(br 86
(br 119
(k 7 9 0x1f65089bc5d2e9325e5c9237f89378a7c1e28749828e6efb1461f74743bc4fe7bb0c3dd0e5d843a858eb101fd47373fd421271b237190ea053a9bdd27374b89726a7fa1c3de6e935a89321c4de6a49a5df6cf)
(br 140
(k 7 9 0x14e57957918c79dc7d0f13e27c8757849946877b8a563cbc26ec37b93e2c58e3dd3d538abc8c9ec7d370f24595f2f1539b89320e5ef743bfc868b51e66e7f854dfeaf10e41a8c972a883126b525d7246c49cdc538af9b90e7bbfd22cf)
(br 77
(k 5 9 0x31e3e87c8c7b98f2f12717192ff18e9f0ff43497147869fe798794223e971e45ca1592cf)
(br 154
(k 7 10 0x5acbc97bdc9196a2e5922e4c77dc7c5c9860793fc353f0f13e27cf210e639944f9e5f65abfc3fd374345ca1a971fe869e61e1fe8726eaf0ce194ff43a448da1e8f8792566e977d81cd2e51cdc4bae59224c86a1d6acf)
(k 7 10 0x4bc21acf878c725a9bb3df644cc378d1c7d9e29321e7b92b3ed3767b243250e1e2c797a1e7f8c74f84fa0c971114bbec5c946c96788712f63a1e9f1eec3324ff12e434ff87842963473fdf628d92192970d22e992a39bb3cff43)))))
(br 82
(br 119
(k 7 13 0xff51cf731c7b96249cdc2674748c63cbeba2bcb516a48afc97a5c7da46c78e8d32fc979e89bc74309233db89d44290f1ef474be5a26eb12fe3b290934b98e30dee9906f20d466992e06347a84970f747a0d5e4b51d5ac5c3fd065086d588ff0575798f2318f2f5f8889f454e4a8890118e9197cb56a87)
(br 105
(k 7 10 0x43abc91afc9b90e4b821e269f4758f2f0bf27e8e53c3c1668731c95a3e5ef726e9e93715e59cf64a2fd1b4ed377d89ca46874dcf786bfc4f95e0de9e94eaf27e4a0aeaf28e9f7d84e50e41abd0f27e1b17)
(br 140
(k 6 10 0x3894ebf0ea4293255e469dc7c29d870f057578af4389924d2e27d0163cbc9ba5e10ab12fe1a19c49a1ca726e4394eaf9ebfc87a3e0b350e1f0d0b343cf5fe3243250f2d4f65ef7)
(k 7 11 0x29cf728cc725c518c71ecff27c8748afc2bc7fb1df64b896a457e21d923dc7f98efb15ec92fc3fdee3fd5e5f8ff4bd8e1f435a448943ad4c73512e0ea439b443a5ca35f8879474a49b9d57f230f731e532f1291d57e24c837bbfc5f9ee51e3e31e5e5750d7fa1c7b88347451a5f39a8c5d6a9b))))
(br 90
(br 103
(k 6 8 0x4dcfaa322643d378f88b46df695097a6f2d9292f19337256f72ae4ad437b848b266e63a6c643dd060c68f11e83508f7222874b88f4dc97a1d4612f1f4cc43cdc9b90e4bcbc9688f29a7d9bbdd26ef)
(k 7 11 0x23c8fb1c3eafc4aabc42a9b1923e8790f2bc88afe8e2fc7ba3c87978af0faf547c8dc362e0fa7545cb0a73370fa86a1dfe9b18e21b1703ea1d42c75784398f2f5f89526c9321a877fb4c918ea31e9a27226f398e86324e9a8f8b94d22245d2f9c92fa69f50eef03dcbc871a7175791911ed37b81751e43a6dfec9))
(k 6 11 0xbf25e8e26ecf43d2a1729f162c713e58afc43d765c8a358b3e8610d2e53e2e59f0f19ebf0cf4ab253621e9f698af2fc6797657a544f52d4aae491a2e18e7d5fac5def5)))))
(br 86
(br 151
(br 103
(br 100
(k 6 11 0x69a1a3c2e52f1323e6ba260851a50e3db5c8f9ba8c2e63e899ae1fcc50972bdae719ba4c4798e55c6398a719ba0c899264dcd744d5e2e4a31729727489b1e3e9b)
(k 7 10 0x8f13547d0c0c7354dc7ca1a2254d26ef23e31dde18e40a0c2e902a324e6ea10ba47c89906af9a832a5c5ca749149c6426a62abca39b820e5b372232b4d8af40e26147372e5af0f2228188c98a85a0e6e11140d1e6311ec59581a547193163e26e9398c49b162618e8328c9ba4ddeb5))
(br 107
(k 7 12 0x4dcbd09d31c31cb9429ed625e8b931d3e27415e853197ab949a5c07b51ac4939b93a2c49f63a84519262267b26cb318a5093b3489d3da8c45d465793a939b89f28c4ea4d7227c4da1c7b63b245792618a7b24d9244ca32324ba4d3ef1)
(br 99
(k 7 12 0x28691a265b07f3191913659c941fd673744cef43a848f9de89a5c2e50a4b447e465b25a8ca152e22677a1d42b11424d9194185a92e6b1e29b8f89b1428389a7c4ba260ff1f10f4347850c4d0627c8f9ec81a3e874d84b95c2aa1d66c9)
(br 87
(k 7 13 0xc943c64c9423deeb3c645080dac543a8c936488745c8bb24bd4187b24cbd4d850a941d481216792b8348f2c51fd0e20526c959cdc4651e4b8c55093e5e8b31ec9317a599275346cb96492318a9378cac3e9424393f130f15e9192848c936b505cc64d64dbc53e24c4991751a3c9a84fae6326b11e49a36315feb31264f8933a97a8ba6d931f)
(k 7 10 0x8705ac048f064b150b37439192968cc7c2d50e4c97b3749bdc3251e2d50e17b374651f4bbfc2d50f5853a2beb523e89a5e36106b525dfe9f21e1de8f5087ba469d0ef3d926b93fd2e1fe1749777bc57abb)))))
(br 141
(br 123
(k 6 11 0x24c4f926b31de24e32cf13e6797a529de57ccf50e3291857b0ca3b3e6ea12329193744c4dd26ef67ad427c35b3e2624cc70c79bb3d1e18625d3e45d266929566c9)
(k 7 12 0x7dc5d1f3bc25e3e779358c992cf1f64f9de5387da3c50a6c55a6ea36788cbfc8f93518c737da324ad9223c9ca6ca31cf06cf4b8b33ed373bc61c7c8fa6e77a84779232cd2e2cd921fe67a5c8f27d397da158eb10973ed3e5592728efb28e93b245192e538ab284428aec94d8a749cdd9f13))
(br 161
(br 103
(br 100
(k 7 12 0x8f27c398d7558d710a8f95d369d0aa0f6559626d27435e065e9e63a12a7ba3cab3fcd217a6d1c4690d6899627ba15729709d6b91e06993a3ea60aaa12f4136479072d544939e6ce7b9a66ea30832842aa156210a9b26e83899eec7)
(br 90
(k 6 9 0x1728526e539f6779a4508ef34a8c4dd067787a5351d93d2ca884b90ea140d3b1311e42cc513e69418a326e34a0ddef7)
(br 80
(k 6 11 0x2a67f98e6712e5198f2d13731e5b39272f7214478833bd377f9133bc40cdd461de8f2ad0d5d9e444c23bbc33a0cfa0ea791763a9d07b4789d31e8e17431d06873ddfe91)
(k 7 11 0x1a546a710a8fa6c2166e26a858693b3fcc740e32831864889ba3d8e10f2d5d90d0bd9ba4481a749da0696b1d06214d7244a39aebb3cbec8f85c98f0326ebd7d87bcdc5ec34c726e5a21e172b196a166a16f3ca74ef43c77cb6222221e57afb0d281c64f77fa5c7f848a54888aa489e49a1229528c3394e6b9fe889e4d2ab))))
(br 127
(k 6 10 0x27c4195664a1c8c8ab324bd80a3e971374652eb114287992132a6a7c5095342a1e32f70fe5391f0754793e53a143bd62a14e84fa9deec313a2327d9928510677a856224aa1325eec7)
(br 79
(k 6 10 0x1fcb12740fe34a8e76a3c3443e16f710f3bc64bdd3ac30a3559720514bae4c94eb5c10642c9c358856494255c7d62898a12d46b91e41b24539366bc8deec7)
(br 119
(k 7 12 0x51ac4bd10e7b89d21c43a14a158b1c285622ed7b0b0519ee87292216d29d1ef373c88731c16c85439763fcb4bd7d8652049d16243b1c5d93a519628f5085e9fc3fa1c5087f5ea8de2c30fe438874b4b64b4d235cc721d4217a8728d4a10e51c2c968a33cc7e6a4b431e5b0b13dafc7d278884b9e52d10e2547921cb650a7646ab)
(k 7 11 0x1f6b144c55c9c32616d73dc42c43c9d6242cab6b85724664a1dee8f1e26b8f15998e35c2129b43b1e4607f23d92c761859b5c58b1d571f057858649fc9eb14b142c3c57abb1e2d74388f07964a22b30693ca9c859354b51fafa46d75583facc95a9d870f)))))
(br 136
(br 119
(k 7 12 0x13918e5a8c3187094e8678a161a751e187094a825d56bb33c3fcab23d7625b094eb0cf34b1fe21d234b95623eab09755af45590b21d1e22e1ee8efb4eb0cf33d09ea75862731f15347cadf627646b11539688fb0e1e4f646f71177da46142c3a9850b0ccf4e8972d57248c1e5af1f2729693a84c5c96c9d56a3)
(k 7 12 0x3fe1627cff93acc91956d707f9ee3fcf32759c04274a5a3e2e35c11f4b4eb3e4e11e53d4e1f2b0639014f4c6c9998ff2ad662e4ab1eec7918cf51828ebec91730f9a94b296f728287a967993c7ca39232671f1732bb391fa5857c5c4e91ecf35c99bfe7a27ccf43c266799ebfc5793a3cc7e6afb))
(br 146
(br 119
(k 7 12 0x18e8f08f6189d31c7b19e8f438cf274c78992351dee29691a6ec31279689d204f79bb3d46a1073142830d2a326696884a8cf79ba4d9eb514a1fc874f48b8c591a8d86f122e7fa4654c8f4382ecd249a3d2a1ed57898c51fca12f49389d8ba4d46ab)
(br 147
(k 7 9 0x3c4c92ac63992619568f18e499864ed571f1925a8b9325562e4a578a7c13e47ace7a7bbfc2ac55992a30837bad4d22ac4191e44cf749ad42151ec95c896aac5e8832e9377ba8423e96898937bad522cf)
(br 98
(k 7 10 0xd7147170a58b9ee8f05ec8dae294c314a5ec8dee3c4bd2a69e946c92962eaf1e264956324f113aab9e8f13245e94b232ad471f055aec29542788830bb3748d92af9ebfc13a7b86951cdd42558695a84266ea327592cf)
(k 7 11 0xd73dc27e5a8189f57c5c2be6eff19250b3c6785793f237b859cec09357a3c49ace7a7bcddff19051a7caf3fcf759891bde261ee8f043ace7a2cdeeff0c94798e598a105721dfeb39e821d425aacdeeaf08f4a9ee204c951b3e6e2949f33c4793e4dd5e4dd9ec92adaf0b))))
(br 119
(k 7 11 0x5d95efb2d467a8445df69187d88750b0c7db3ea68f1425e95e3dca3102af1262055efb0b1478877ba8586284a325c51ad59f370cf2c54233d6a12e50926cf30c61abdf6ff10a21d421627ba85862d52d0fea167b1c16e3e5e8b5245264dd1f44d233d8934793748cbd1098ba4d46ab)
(br 133
(k 3 4 0x1ee57cdc33e6f13)
(br 98
(k 7 10 0xbb4387961c3c61bdc2854a284a50873cb251e2843cb0c9bb2502af14221d2e5e8a1528fb4992345d92d722e5887da950ec7051b5e1e0da9731cb50bd4b9e4a38faac17481508ab2061e23f3524c40abcc77d88f24c815a83d94647cdd92cf)
(br 77
(k 7 10 0x2bc63a7c4ddae44cf763c8c6b95e638c733937435462a68fd2449cdd1f1711354d2340e1e2d4c78faac32464cf63e47c4aabdf6ff2568f8639467bcdd425591328c5794353878bb2bcc71ec8f7d8579e484a1592cf)
(k 7 10 0x4dcf726e95c5c4998651c7c86a8e1ae5b186af4095328d4b0f2068f95e2bca335d020972458f03a3926fb0a5878fb8b8a38faac479ae639f62acc78fb2443467bde563dccf15f0f8989333c86c3cff7d8ab21e96b3c7f98efb0972d61a55a8e3f35))))))))))
(br 81
(br 94
(br 119
(br 141
(k 6 9 0xd3127a48cfa183f99e49cbe6f1d25e2d4bf67c043dd7e1bca125c9bafd9e9123e25e5fd5c1d8d717aa893afe869f)
(k 7 11 0x42c51696a9c5c30d424256b4726e930a17bc8c10f5f8fa2e4987d12ec591aac9192d25a48d1f2471d3ccf53a2fc9387d1ee46d35c88fa468723f170be3f8fa439072755c441ef235f893afd2d09f93a2ed312230e03370a5809454f923234e9270fe41c5c50a1d572526e5d8875a8a39bc9f5f89f6987b27cd35c89f0934fb4cb084fc24912e926cf06f20cce4baede32f))
(br 95
(br 151
(k 5 8 0x294c951c40450ccf474e9bc174fe14a573c58a7b08f99cba24a9d88992cf19e51c41c9d3a9f)
(k 7 11 0x1fe8e29e771f2028fbdc1fd562861f63e670e2730f538a022963e6b4f87f0fe67b247da1a8fd1d2337c9c489660ce990fe629ec5d0e26f45cdc539012448598ac99b8859a69f7b89f2164f88da459ec9939091c46d062a7516275066124e4de127919e3dccf388cf938a0a6ef785a468f2512d14f23879257b83e8ab274f23fd0e3e1f54312b010c22acf32511b3e8ab3cc7e4f11))
(br 103
(k 6 9 0x21b0f3dca70913c4a124a8db25365ac2ecbd2742c92c5d073721a25e71788879e2c55392d284f1236c94dc7c46d3a42d6a4be1e149afc6d9313)
(k 7 11 0x4198a4d91759ce47da3f110d37d90d4190d444899732f59927435251a6fb1671f8ba7c89a6e8890118a43c4c26cae85cde5e48c78992559375115681966c58f92559c3f8629bd364956737236fb1924d892a72c962c7e2eaf19291864abcd3898bb34d3642c4b9425a9a664a1c47d2f8792e69a7d66f70fe7b95e2d4f118b238f90b48c3dd423cb0c8fc461ea7))))
(br 78
(br 87
(br 151
(k 6 11 0x8096a69a329f2fc4790622e832fd4a6794d22f25649673705fa64cfa38a5324932647ab3e6e43c4c2fe022949933d178e8b54653e2a30327c4dc5d931f19e1071934d3ed7)
(k 7 10 0x246d7216324d781cdc91bdc3254b1f11f4f8c534e8e18a8f47d9214ac51565293ed36bc5c858d78b880b0c6ba949f91850a449f16aa5a3bbc808f745e4a7d9170799ec8dde21e7d9573510f2ae7aef8fc448f82d4c94fc7e8e9b8ef3ed378b861942911de9f23e89b25ef1b))
(br 73
(k 6 9 0xfb2269b9a6f726e23ab532626cf05f9ba024f84de3ab5678d33ed25618a12ac97c64f13ed76ef17245d92699561df3734e5ed7)
(k 7 12 0xd72cc599a6779aeb10ef3ee1ec31453ed7618c99444f735c495e269c5d669f22278b3c8b91f23dee44d9e2e5aec91665d9de6b8bb35cbf6488fa1ea710e2ee4aef2523794731afd8626e09192b251193afcd755877ac45a90e58896bbcbb470f643b24779065a976226675fa042e9138e91f44d931b18624e6f20576205ae1df0917e61a468e4dc93d9593252868f92d77c459ea1)))
(br 82
(br 87
(br 85
(k 6 9 0x40d0f1f3bc1fd0b030a3d8b1f9c862afc80906ef92cdc9ca4a41a3e7d91d20ddf1706d62a2231672d7)
(k 7 11 0x1370f79bd4c8dd1c5f9e247c8c8fa6e888ef3de364dcf735e5f5f17e4bd259b864c7cbf7b834e4b0d0c592bc5af3b21e77892afcefa385fc952f9b82464abf7b92f6bca4698869fc893dd7e990436771f3dd2f59836b24405ee4461e97ad51e314f74185ac95de8703fcdd12273374951e26efb3bda63ec9baccde34c47bbd6a35cef1633723cf10c592c350717))
(k 7 12 0xc31066990d4951f3face2e9f18a0d72d4f51161bbc88a4a3bd8618c8f11f8ba7d66f725e4f87f2e4c58b956d721e4348f7b843ad5de083588d320cff170c9438834fbdd6623c69bbd8621a78acc8bae5ae850d37d9ee13234e2ec3778c923c4952f9d892bc4c934e2eb923e77aadae93))
(br 90
(br 103
(k 7 11 0x64d342e90234c9429e86324839b897a6eaf89c2ca592e24ea126e7ba1a46e4e7d8994b4dc50d0d1e5f98c3489bb25ea1474191f44d934d368a121e85868578d2951e63a20241cdcbf17f1f2728dc4cfac525e8d9374988fcbd37849377a897a725dd34da1073746c498d26d9689326e698e94d21451cd24050a49cbc8f91ba1c448d94249ce4faef)
(br 85
(k 5 6 0x888833ee2e4649c87d47b163eaf0bb2268bc752621c4751e41c5d5eef)
(k 7 11 0xf73bc2230f5383e9428724dded32268690d8f90d8b88722e81778ef47e223dd178d8832028f26e80c7d1397abc44d1f2cc8b90e4dd268f7b83c4b9a3c7c97a7292893a6cdc1b51e872223169af70937d8c58fa4b1757b241f50d598812557608358b4c86aed0a11747bbc77b4d2625ef744cfb1721ad2a8cc7c45cd67887d5cbbd5e9f)))
(br 98
(br 66
(k 6 9 0x15efb34c7b9de57a0c97c3c0f7a6cbe6e86b5c2ea1a3dcef5db0c35d1e175394361e78b3c4788f7a88dbd69a11e97cf457d34dac9)
(br 80
(k 7 10 0x2ac932643d92615f1f3bd866791735d57390ab19e992ac346190e6787318667a3cc235c32a3645d1ec313747b3cf20d284b3de25d0ab928c924c4b92647b0ccf1aeab9c8c913731a2ec31e247b3cba069a38decf176c32ac559761cd396ba4c8d8d79cb269a6d)
(k 7 11 0x1aeab1563259e9523a86a641b50e4e492b25860db394d49c8dac9558918799caad2a139559f46d11e35c91cdd1f3bd56978572ac8f8d9e562af1de6b92a1f71b0ef9b9f7391ae67c3434cf1779ae3bd4e479746792f15739778ab4bdae7d3c8559934d1ae89156538ab7792f6bac4da93)))
(k 7 10 0x30cbf19e17f373bd86a10679aea1308af222d73cac45d90f678d30bb50bbd8633cd721f0b21e5d99e6bc9c87bbd6225c8708dacd3f1710e8babc58b5c58b3d92850fb5d97e17e49dae77aed564b440afd9e23ea71df17069d360234e3b376189f2fc44c8f11f1f5597ecf09355b5d9295))))))
(br 76
(br 151
(br 94
(k 7 10 0x12e77a74ff23e25c5d27ddef12164dd36af14213a838788f9de9378b3c13a9f0ff62a5e1eb326e2bc9f166f7958af8982c9fc52c49d36561266b20eaa971fe7893a9f77b4c92a1e296561bd221e47f2bc4590e2c2a541a74439532b99e912e8ff10e9d449370f247cde31bfc4892eb90de4b47943a7646244439417a8832aa753ebf)
(br 78
(k 7 12 0x2e4418835cb3c23c77a328358b1c3591eaf20633c40caa8f3165640caf31626232b919e5cbc63e17241c648f926f177aec7b89f8782abdc968b98ca7d2e25c8f2bc9f69acc80a569289f2ce3e47c69a3cb31061acd343a242ce3292a860ab43888b318e3e9f2d8cf1fc5dc2cc5818a5087b0a825d2c2a0c8cb0879a292742cd3a0a7dea23cb322444d2b69c8d5ebf)
(k 6 9 0x69ae469abc26d0b879a6b309f3eafc1a68f26d8e34d660af91a44750da3e8d331cba7f15e895fa946997e31c9759976c5)))
(br 141
(br 123
(k 6 9 0x2f4315de47b3cc32325e98ab30c35298a5ea844057a30d4a2f4f217a5517ab913eb30c58093ec34e85b2bc59a94a8a92a08b3388c33f9473fd234daf522bf)
(k 7 12 0xaf31ccf0f54b9571f0b94ec642be2e2f49d4b85ca758efb0c77d94e2aabd275ded322e2751e2ad198f86995f1722e67a5c4eb1df618ea1c8cd377e0c057a74deff2ac42d3a9f598ff18a3fc7c5055f51d3a628ff276184fc9c4fd1da60bd4f957273bc316ae3168e13e33a74c51fe4ec309f9389fa3b4f06bf18e24e8fc0539559270f52f57f474f85ed1d19062a5c4ba865663cdd9f13))
(br 136
(br 78
(br 95
(k 7 12 0xab27d6661a472707bc04fb9d87bc064e1f4fb91a4a8f94c3be462ccef4052593a3e30d27186ef9599c49dea49e020b727928c38f90f19f2795a3c8794b958f548d254aed217a3fd1d0fa085ccad251765c93e55bbe5a474871f4f343)
(k 6 11 0x5da0c47b4c5e97623e87a7d66791de1f5f647cef2d30f0c79a88725cc777bec4added3328a4c3cd31a6fb123a487d9abbcf24065ab11de8f8ef0f31f87847bbda6f7))
(k 6 9 0x2acf2bb22e858c32ad2377abcd32fc25cd37b97ea50cf7d82fcfe2fdde971ee5fb4d722fc99bec7d8bf92b4dfebd))
(br 95
(k 7 11 0x101638a99b55e0d72d43522a53143c84dbdccf21a5c9fd22bd276938b39b87baf4afa38b31fe3d4bda3c9cef1165d8a540d06c5ab91f1479394785acc4de065eb14ce0f785a3e3dc9f7fd8c939ee91cac48d6527dea1224fd057b47a19034ac42d4a7f96c858d318e467fabd1e9d)
(k 6 11 0x1df2d1deaf0ff1feef5eb4c1670b34d1f5789d1a634d66a5638bd2759e2ecc5294579569d1a6bd77d2c27d238f85da74bd7799f1309f2869b926ff33d3a294bd5085c9669d1de4faf5a6f7)))))
(br 71
(br 136
(br 78
(br 103
(k 5 7 0x1732b3bc8fa562574b77ad48f90330e56bf11b9589b8fb244d63e4adde52e2efb)
(br 97
(k 5 7 0x11f49cef2fc49cef589275f98c34d0b878bf9392743dde87050d2ddf17)
(k 7 10 0x2d45798e6b3dc5aa1c4edfe404c64ac8324e4dc050ebf1f677831c7c91bbe3a22e77abc93afe5610ebf1fefb18e3bd0f238086329241a1c41abc1ecea8b90ebb2ce1eb113618c24e2e9b42d5e12380a1cfb09b439271f63863136875f9a6c91012e443ad6867d82a9de731f6935d85d2c56649d0b2760ab4331a165b5f8873dc792cc2dafda69f)))
(br 90
(k 7 10 0x294699deaf19267cbc52bdc2bd0e5f8cf1deaf5891f0d34f99f017b9f47b9f68f94b4d5437787919e57a55ea1a63bd5667d2c64bdcda23e77ce47da3e34dde9f0ef5899f2b3ed3445ccf9587b9f52726c7bb4e0245cf749e4a27ca1b3ca5aaddf2d0c75897e4a8c725acf2fe4e31d362fda6246b14bddf1d)
(k 7 11 0x6199f4d1733d29ab10f27d0bf679566188b9df091563be3a795d852d8691bbd5e9508e98d7e3dda61df1d63831a2ec30f7599865fb4c3be5ec7192254649763a1df553e92b22f253bc7bc6e5aaf3084b942648f721da73d0b13dcc63be2e43cb50a0f769ae435da6af1ee43b1c4ab0cdaa5)))
(br 141
(br 123
(k 6 9 0x8bcac4ed260c6af91c049192618ca16389318d662cd7ea50b35a97e9f1624dd425f8a198c5352d525de9ba4d6acf093679665794a5358a18c5f9cc31ccf9ba4d3ac9)
(br 95
(k 6 9 0xc92949f2accf13e558ab59c7c0feab246afa7e4e978ab9bbd434c9bacd4a558536bf3761abc314c7187272e8c32accf18664d366e24e9b9743158669d352a193273fc6393b5364e9f33e4aa1)
(k 7 10 0x11722e931177d87dc749d4bb0c47d3a18cc3508973ed0acf08fb0d2e91893b0df6c70f221a970bac924e6399e8bbed0a33c67a5c4bc648cb24938cf63a2efb4edd49194a4dd17648b13192623e2d4baa523ec926eb16384dd42b1126b5678c93bd2b698d327c7a89f2eb244bac5672f)))
(br 78
(br 100
(k 6 9 0xc733c932e43fd0e21ebabb11f639ae6b0a17fa2ec31173c8d721717358c534d0eaf23e1bc62a1ccf18c9bb0d4248c9198c9bb0d5ebf)
(k 7 11 0xbf17ed30b52ee467f8b31febf1eab52e96c8516a5ca4c12650c6450926f15d8950ef5da565d5a8ff5fb3c579237891724f2b5092769891bbc2e59f2745c57c069614291cdd2715eff5fb0c2be560ead36b8d315eb57b8c32bcf115eb525e6bb4cd62bc6995eb5438aba026bc0c7f89f9d8c642d1f23285c0d0e5b1fe438c661abd7ea5))
(br 82
(br 134
(k 5 7 0x69b1cd722e8fabc5a85cceda6f707ba44d39d891508d71aed342d5ebf)
(k 7 12 0x3dcbf1ae5798e2a69131c31abd7f3b0c331caf859df1717eab2a6979534387babc35e5ec726e7b96a638fe3dd5ebf9d8c72bcc38b8c930c438f79dafc3154235d7e2768bc2d92af10a7a95e4dc42b5e76d39e97454d5e4a83154213baeb5da65aabe5e31cb534dee0c35093935d56af0b96bb4e7a10e31987030d7638f74896c6ba8435e7a18b232acd330abd7e6d))
(k 7 11 0xa10bac917e33cab2fc8fc8cc95d8bf35c48d56ef578d73bda695069a549bafcc95784397ebb29a955585797e5d8bb35c952fd56679b421d1757976679096497542c50951fe1eeef498f721cbf40b3cda24e9f0a167afc6999ef7868f50bb97a967b8ff5f9a74d0bb7f98e57b2497a127b8f74dca99232742cef96b3cbab5)))))
(br 136
(br 61
(br 119
(k 7 10 0x2e43eac45f9769517e2fd8e2fd5e31cbf3a8af25ac7438bf55a941234bd7e9734e360699af2f3692342a5d7246c4b9871f15e4bc8d56bd05caee8631e4646c4f6022c63b23558ab15647cf2c38782be46979ada647d2319e971874731df62f429c8795b0c96aed429d)
(br 107
(k 5 6 0x1432871f1a628e97b4d7ab912d2fcf717e69cbd4ac7)
(br 143
(k 6 9 0x31c25cab38a9c0aaa52f52e6396abf0c7648bf5a8afb250f19e6198efb4ecd42ad6a4e8ab5e85c97a971929d67891a5eb55f85f95664a948ead42bb2f64a758e9b)
(k 7 10 0x2744bcf75ab1c87a9c2754e2d50f67cac1e52a4ac6995e4065a3e9854a257432bcd35e87fa5e9b25e50c8392c2c8092f92b4d6abf18e5c97a2e43f88e9a92b4dac53a5a825b434d59e9719e2e57f478785c9625a8b55fd1d67286528b14eb1dfefb))))
(br 94
(k 7 11 0x1fe95a0c67a3e6ba4e46c67ae459bfe86970cf4d85ca6e3e09743bfcb9599aec90ff59a161ef1b24a8fbfd36b51ae438cf35e86fb10621ccf0ce4faec4ad2641abdf62866313e679fe8327a97a4d234b8cf25eff15f1b5abbc4392f4f8ff8082e65eaf958ff7d8ff1364bae45793648d2e5346c4ad554b87d5553f2f77897a4daed3)
(br 78
(k 7 12 0x67cac9ea8650bbc6190b5793e30ddf2315e083a1a3ecf27d7613d8b8a1a850eef6183dcc6c328a9f59c3c4bcf72c49f5990f4be5630d1b4bdded30bb4f859a7c45ddec333e7a45ccf0fe45ddec34a8699deaf136bb438d33bc31d17a489f33e8f1b1fe7798e20d9f4358bec136af33e5615e9b8f88719e9519e57cf5f6c9)
(k 7 10 0xcf1dec331c5da546499eb924e779f69e8fab10d7579665556247d257b90e1ee579df1b1ae4bae4aa8ef92b1e5a0c97fabc879de25eb3408a735c25e2eef5c8fb3bdfed39ea947da3e778fb47c9abbd6247c6997667bbe5e4944dc7c4990e4f99eef7b834ccf3ebbd1f3ee9a2cd2519f2b19efb18e3dd3e2871b67bbe5ab5))))
(br 123
(k 6 10 0x629debd33cc313e5eacc4f986678a9b1d4aa12262f4a63bc5ea6cc626eef204b9498a51de931369f6384dd26ef678af1fe57af457cc69f59ad433e2615f31cb44faf566c9)
(k 7 13 0x4bb3c809425a8f527592c734c142c725d9e31d3745d5e4fbec649013258e192699f7174facc4999e2029724d8e3fd1724c9717a9f69bbc3bd0d69a9c6789363847d3745d9247d7aaf23ec723ecf4d85897a5ab3c256975e93ed37788fa6e4dd6264b1c5a9a66491f4dd7aaf117ada029f59cbc2bc51d6a64b1d2628eaf063afa4eb331cbd4f8a126e12e4f98ab52f68efb18a4d89326d3a2be9b5eb259f13))))))))
(br 122
(br 96
(br 103
(br 95
(k 6 10 0x4ec4442c9b3167a2bb3743e6b1f0da2ed47216d74ea6f2523e898bb87a071d10f3f827a1b1f43d367790d35c6baba40cde172d08192a1a4368e21f699a89d888b540c40c3d0b4365b27)
(br 125
(k 6 9 0x1571d28e8ea26868c788895276a27f0853c94345d114a91f18e4ec76262e450a765e9b0ab9e8499573989a5ec5)
(br 135
(k 7 10 0x4344aae4b59439aa745667a28cab9c9598e8b923eab8890d21ab91769d2ae6a5511386842a0693a9cbb4e84b68686a0d734722e13a50d2e6e2150b53996c30b54e8ab1e67a5445ace61a21aa1a0ccb26e5a81)
(k 7 9 0x4342ea74968c79c92d8b8a327a5d8491d4e62627279cf457539a39271386cdc8ea1a968ef09d405de49d1741cdd461033989aac95a2643453527139b925475372a91f20c8f23f2d1e64b6033785844d2647c7486a3b376289d272a324eab0a380cdc4dcc78589f2aca38bcb5deb5))))
(br 95
(br 85
(k 7 10 0x49c7525b010a19e89ed752786a9c49cea7d2065d8732edde12381c2e6e4d44dca79ea85414b63e21e8ec7d0b10643aec8dc064e9d05390f2387839c6c426de81c8e6e08153cf5358f93543d014764ec5)
(br 79
(k 7 11 0x46c96c7ce64b64f0123691830a6c738f91d4364ea712728b239ea3a96aec3ed0f9790b91a3e47e5a46d1f398772171f3bd7622291843d0e8ebb1119d91bafa1e5764646e5b010e628e771f0d328cb3a49414b5325850d41c2e4e9d)
(k 7 10 0x8e89ba8ca786b150325a4352d8faec6284da7aa709918e5b0104cd1eba424dec591881c7c87a1249e1ac509aa4a654ea5b014384d8ff1f26a46e5b01089a375d0871dcca9d9aa3ac57986ba3c6ba4e8315d3d9067526a9295d436822765a990a14b47b21e6bb4cc221f431af2581a1c0f66a35c81a1cc796bce16a5)))
(br 85
(k 7 11 0x8744c27e272714e49d76505374b6164351d62c5c21e164e58a24efb247135d891a4e3ccf449d3962a371353c3c3b893638c527ca79e9172462055da0a9c24c819ca2ec717a4ea7e2645c7f11ec513a9f5189d2023b9012467762abc176c5869575e9414ea9c498ea8098a4eb1d0f1f23e27d0f0eb3985939628771e496a464b47928e3e8d9cc51c9e0212d8ba4ea344d76ef)
(br 79
(k 7 11 0xbb14e45d275dc8c8f88fc2cef5791f4bc4ec4d8eb50ef23d86598bd8091d434619973d53842a4eb34e8a8a4e4f50b0d11386a85770f12f6b9278f850e8f0f49ca8a4f175dbec8991321a77879c361f3d538b344c4f64e25a9d97b5e1610a93a7428d1147a36ef31c254a393b5e02d3)
(br 97
(k 6 8 0x21a9ba9d1711e5d9378587f13d9bc2c95b4d4f0f31c4e8a308f9ea9cf229c47aec28d239285d96a75422730f13987c05a6ef)
(k 7 12 0x44d8b0f34cd70fb08f8598aa121a8b9deb55791725b0b434fb285ae29c43a5b0b21a44e3ac522e4ea0279a262750143ad4fb638c510d62a16d7226439e644d8a35e16c709d4350e21e2642c934ec87a1c87bce7aa769a948f849e1b4746e1e202b543426cb34356b0b578a717649a7b0d1f625492a1d4269a75ae2bd0129cbb14228da65da75debd))))))
(br 90
(br 101
(k 7 12 0x5449785462e8f4bd62c710358863a06b197afc588975d94f0f079ac57e40cc7978a3ac4bd17653bce1e29c8791ebb02b9f55eb18ba6c53b4c23a84ccd6224c8780bbc81a1a27297a6f51898bb1762e4c52d5444dd0d51ce61e14658c5ddecf)
(br 121
(br 95
(k 7 10 0x10125f0b0a785a5a4b6a31f09b10f0b18ed34e869cec8ea4b3753a944dc8f99c974e90b26e8d53af48e8792049242c86a5296d1c6291a81a695113647ca426e8e9b88d63cb4ba47e22b12525393f1464f9b8819bc8125a5d28f254689bc742769681ca58acf)
(br 103
(k 7 10 0x4ad3747c4ec4c95a6e8f8bd899544190d12f2b21b371019caa31f479092730f53892a53454e45194e31e72474bb5189a34117374191f12f63cdd1e08b40cdd4f0b08f9ba261073718e2166f13499131734788b41cdd464e48e92b476ce5146989cdd4ec5)
(k 7 10 0x8989d4b63ebb16244497227275d8a0c2c5463e89aee2e9f18a4cd3e4790b31489840aacf28dce486a6f518f8a0c351d4449b8869e51b8f8c589ce61ea709ba3d0e12d80c9ca7049b150b47cdd622c48590142492c2e868f2021be1662ace5e1bd2f25e93a7e26c7)))
(br 81
(br 103
(k 7 11 0x2869ba3c5ec4c40a22bf0ba409924749d436224e4a2c457a5517e20e6e8fa2623e0244c80ad32792887cdca711e53c7c40c4e728d296ab86b8fa264457e5390111ec9193250824794f399bc2c879928090f44c9ba275d8e91f43c5650644d4f3723e89b2672c523a808bb4749bc064a44c9bc2e721564e69a4e89d5ed2e22ef)
(br 139
(k 5 8 0x85a7c1bd6277889a6f2f496162c4c962abc42d3e77a22bb)
(k 7 12 0x1235d8bd3244e556c517a27d395589f2b6a5c050e48d4e10e5597b013266f0b57c7c2ed3e2bc8f9621dd769f3190b404528bb64ce48fa164690b47cbb4ec450e47cb129c27622bb15e46d4f0b5e88fa165d8af62ce442d278fc45570f15149e022032985837a5f011372bc2d7a49c93c2c11f4ec9e7625e93a4a615ec04bb4fafc558ab8f8871254e64697af42ee4e91aae022369f1373baac9ba1e16ef)))
(br 71
(br 136
(k 7 12 0x1170a7468aba189f2ae4e24ddf1f23e979260c731d7c5f9a73b4f8a2a7413a69cee4e2763e91d750e2870f47c91a368ea4eef55c042fcb1aea1a2fcb1a69014bc5da1eb10c734d3a86a7d0e43cef55c2c47c31d0d2ba58399074b859731634309d41d2ddecf)
(k 7 10 0x11f33c778bb274ef8f99f0945c2465599eef8fc0423ebb1de33e6f0117680d2d0e47c55bbc4065acf4a90197893a7c93b3d7f0b0ef698af34cb322e932524ea02404d6a51a64ea029f9788b98c8ba4c318ef4dd26c75890121e80ac48098e42d0193a7d7f1b))
(k 7 10 0x23ec712f58a3e80afc4bcab8f97e47c57e3f2f63a6c2969cc7d5e2971f639136794b21a8d98f5d5fc2c5fb4c42cef67a9a3bc9f29c29cc258b1d1a18e57ac445e2658a7ccf86877b1caf2531310b4058e42cc557b242ce16779135392d80a7c24d8a778fb3bca763ac63685)))))
(br 132
(br 101
(k 6 9 0x17e8b93b45e1ea71178791743c3262eef1de855798eb108bb245ca1a9f2f61e047cf5931777aec1929b5c8a321e77a156243c4b9929b3bd7acf)
(br 121
(br 95
(k 7 10 0x4ec8ccf25281a2648dae314732ed8f3f262316461c65b0f18e25c94a8d9e1c4c75885291aa331d8a1c496925a597462c8d3b2f14a06d94a850d53839a441cd1a5ea8d9e1c4c7589232467127a5d0da41a464a4cf39c953a0baa1294c713d4a5420ae7340d1aa32464a53d2ea758b37)
(k 7 10 0x1230c52351e3fa46a7042c2cc55988f2cd135d851e635b22f3744d4f0f12d588b397a264bc55c4c3f94e5351eb19bb1c16244ebe2f453b1e164e48562a866e147370975c98e1429728e6f136485cc4e1ecf0c922ec55589d3256634c1fd4e67cdd7a2148ba172d13d9b88d63b2494c8d62d7))
(br 81
(br 103
(k 6 8 0x8ba3ed711727576ef0c52f6724bcb16bcdc8f9ae9b89d8889f35e5ebf18a47d7a44c106b142cde5e276230f27a5898a44d2508558cdd1a4dd7ac9)
(k 7 13 0xc51930b05eb15932f18a3c94218b39558859b4bd0479b67242b15922be9f17a62b24bb5f82f5769cc8d4f1f0ab8f8aba6eab26e4f976bf85bbc9794e09755c6c43cbd8a48d115d8af9df118f8a71399baac9ba1c4bc4ecc53d889379caf6170f09f2bd9243cc98d91f88c5c4dc4bca65e11ab1315924f82468d445770f45c4e8afaed1a7788d62c7d56d7))
(br 136
(br 66
(k 6 10 0x2bcd713a21c4bd06b1ae8bb10e4facccf22ec39ec3c61976579ae2e59efb10b5799e5d95d22e57cef8fd35622568f10b24d5e26d9eb99eb2443e7a35e16d3)
(k 7 11 0x2fc2acda1631b2acfa2e4ab5eabc27b0f2fd4e13677af4919ae8d5899e970779aeab5e8b911f6baad1abb10b47d1ac70a39479ab3df633c67a8e4194e77b0c8faee1e9d0d39e834cc99ea94da2fc950f2b13e845cab58a5c7da3e85b1c5889f514c245c9f22eab2aaed1a4ac7d97ebb17e45d1f42d622ccbb4f91761c3d3a8f))
(k 7 10 0x254a519e69992176c94a8c72fd4a5d1565299e6d2162fd8e29691c7cef5da349191f2ecd75fa74618af2ce5e192af11f87a5c64b1d621871f1a614cd330cab9bc2d7e085a7e1eb30a758b0c4f98648cfb10d618c70f5890b314b164abd0b1b)))))
(br 78
(br 150
(br 121
(k 6 10 0xbb12eb311e12a8f47d760ce8bd6c9759c3c8f93723c9b58b3c43566d70cfa5a5e21686b5d3758b1ca189f8f886a364fd4785a1e8f976ea1418fa8e9bc2e4a47cd321e85aec47e8685c0d32bf)
(k 7 10 0xbf17242a7c579aeb10d78797ecf0d333d722169f5991f12f0f129a4c2c8fa17035fa64819273be2e4bc9bafc5797e778bf6793761a8c30d4235da621c9933c9f5fa3e17250d32bc4cace5e2ccc310aaf5188f2cc429329f10a26d2eaf20242b1d6221661ca427e4eab15647d0b1674734d3e34cc34ba657f1b))
(br 168
(k 7 9 0x34c35d1d6788ec9d3ebf17e5885d5e85997f274f8bd2fd9f0f0d39790f5889f26ec35f8fb34caba6e202ab15f5ea7e4ebf0a72fce70f51c6c938519c63e35c44cfec79b91323b2f25e8fd048fa268da1b375f93721a85b5c4de36bf6991d0975ec342ee2647d7e2fe3a23446ac44757679869c42fca79a85d97e53c74ad94f31ba9761ef3)
(k 7 12 0x5fa651709f8099f0f1de2fcd348e27252265f8d39583bda7334f886d1e1e1de5fb4d0f80c6c4366e29689a6e7f27e2e919a60795993589aec434f248d279e8a321d1362a9c93b3e1e4dd0d25e9bc4c91c3d7ef31e6057778ef53c8e1e43c77c8c13161bbe1e49cf35fac68e1f6c79987dc5c5fc9c91a4f0f3bd761ded325e27e4ebf09f93a5f0f809271275f927a1c3c97bed9f11)))
(br 150
(br 66
(br 88
(k 6 9 0x4bc3c85abc20d46cf35cc722e2bc9aa86cf87b2c4dd9e435ae4dd8e43423d2f0fa188fb3cd731e4e33cd71ae9bb1e16f3043e8e8fa02b34b90f42d5e26e8f19280acccb3ed8f1b)
(k 7 11 0x192af1e64facc28cf39a9dec31de18eb32be3e930c75c8d328d0d35c3265ec7598638c761a849b9aed313797a36c957c2c638d747c4f90f0f5991b31ca514643b255f0110b45d0f97897c3c4be1f3542d5ecf25235ccf868cf31c325df170cf5c98f0b9284f85cb25df1713e4359f0f65886c3c94a1acf31de6bb))
(br 72
(k 7 12 0x28c33d96af10b64857a4d32b30ab4c89967afc42c9909985a029f5995607f4cc057e10b94a8cab196b9678434c75fbcc8b8b987b2c678bf3bd5632e1aa35da345c9760bb32e2eb94f881a1e4de16a3252bb2bc65ae59e146cf14679aed56951ae63885a3c51c6c69b1ccb5791f0871ac9f799470b405662ac9913f47cd618f2f4eeba31d0da3bcc1de9997a4a2663631de646cf33fc057ea5)
(k 7 12 0x8599ea311b57a6424ef322ecb19e6ba8e9a33cd72bd32b106b8aef326602404cb2659e14679c2c35d470126566558cb0a8b2e2e77a3cc7156995d8a318e35cbf1af6938bcc45d9e63b2c32d769958a341964ca8d9e35c9333d5633c499568f2069932d5e3cc4fc5c79892cf5518b8cfa9a3c45cd73bd1f928bf79aad7695)))
(br 72
(k 7 10 0x6bc2ccf31c14ad32ae3627ccf6590b196cf64abc6b831da70b97889bec8db263e27c2354ef342c29de6ab87acc4353e3ed9e48d562acc76485598ef31de87b2c35e1a55a8d1abb1ae678d3948973bcaf8d851d770f35e1a35c77a8d56bd)
(k 7 12 0x8599e598af62cbc2949942ccf44a021758aa3132528c750c4c618cf315f62ccc530da619f1315f1f315934d043da6a7618fb43c8593ed359847c3c27f0f47b25760c533d4264a04648509931f43d868f57cf46199e35ccf7d8c3186a7132bb33c29d8628d9ec587831cd785a94c3315a70d)))))))
(br 98
(br 96
(br 103
(br 142
(br 90
(k 6 8 0xc72749797e8b0fa3c8bf3aa3c950ab28e3e2aca381a3451ab297a2612a3bc7d13a593946d2f7d853a8c8d947591474b09f2f2ba9cc4e6e93)
(k 7 11 0x1032bc5693a9304e91e9351a3453834a35470f11a4988da555efb027aae8d348952754ebf15a4dd1fa59464d44de72938983bcd481bfd7eab0ab23c55276961f68992c879f6899fe5fd2c5fa6f27a281766ea312f7d83d9766f130dea38babfae81071363bec116c72e8a33785f49cde72a1))
(br 134
(k 7 10 0x24c1074750abcab10f3ce8a3c612a709ca6d422855ef712621e9b1567b2a2aea4e3e24ca157c4c49e1e7895e1ec831e6879bc788a720e6f47508539ae286273749a8c55873538a711aa33489b2ac7328e3e28b0f3cd42bf)
(br 158
(k 7 12 0x42484a3c5655a13b596b937206a329de71908d4e8a740c3c2055efb10347cd2538a3a3481a3d42bf1092e90f17e6bc0c1ae8d27893564d751e0677c7d464652b47c8ca3e5d5790b43c50c2484a754ef1040a36722061e26e77a3ea344d5aab)
(k 7 10 0x3ccbf44c8d89d2b4569567d8c8559f63e7714e29d6a852362d4f18f8a5ad62626e4ed14899f6329316a7891916a78cad1f15618e935ac4cfa20c49ad55aaf085a84d2408a13a84194b95ad49797e51bc69a2d4508279bcd226ed749a8c8997eab469373c5134245fcac8c9e25fb5d3a31cab22e84a3c4256a7b88ba129351cdcacc655b25))))
(br 85
(br 95
(br 134
(k 6 8 0x11952a9c93aec808a7879a4af21e2173779837c9d76a1296236ba93a1e29d135d81a477aea351b8090129c204a5aecdde71f)
(k 7 12 0x43cf32023b8778fa34465010fb1f3ba740e6ff4dd272bc1dc6946c7d0380847d029d23e40dfe8d5dc9491840eb284c7c81c9d7640c4dca781c7de655cf31e72387cf49391f1770f23f03053a763250c9eca2062754327237370a5469031f39853c9c1a4a153cdc53a1229cc74debb1f91831e3e53d0c4e88d39c9c9188d39cddff1d))
(k 7 12 0x3b8779babc7f96615b254750d9b87fc763ec710b92bbc9b8ad539df3d24e3cc479e70d15f258ba1e535437f89d2b44693a0eec73fd5b250b3ab8ffa18bb47c3453cf63e42d0f2031f11a4191f8090b56c953d77a1c2370f9b8871424351d52a3e3e22ea121e91a2e7713d528faaf77a8c3fa1e24c878f93f1239aa1a247254d55a4d60248e3b1f6388727291a85de26c8ba4c43a849c9de41a955f13))
(br 82
(br 95
(k 7 12 0x11d11c80869284af212869de9615e8314639c7486b5eba0738ec0447e962864f0d1070911f92c0cdf230b65793b1036bca67a4043db5c4de06839288386c2c2548f9ee8f3986726536235252030d0e71d3d86724af726caf31bfc788e620c809ccee3c55e4f50d50a1c1fd1a277191e30d3b90d21a732365567f5d13a86bc63e27b0d5089d31c102a79bcf606f3)
(k 7 12 0x24c3ccc31f2842172945cf39ec0c92a1af12065090d78a9c1dd034190324d1a22f250d249a3f0d78a8c499461457ba071912322ef78ca3c9c8f745e330d41877a0cad051c5d070d7883190ead0f643cf48b9ff1d116439070d50abc23c878fa2635d138c9f64651f25e1268d89c946b8873ce270d7886ba3443ab4439e70d2271d50b1c35d4635c8710ec710d43a9d423fc25f2585a2e22ef186b5d26d3))
(k 6 9 0x6b98f1934d0f11947cee5dafc89824e6e4ea8dae6394b2ec80a3e9594f035fc745d85dc3d4e639ae1434b2ed7f0d))))
(br 120
(br 121
(br 103
(k 6 11 0x4344d9378689b92afc4244350943d0a8726a40d0f9ea54bf4ea9c4250d47d262849547895538a129d7eb523209d81cf63e23f039289bc6c4297a34c7e1aa3)
(k 7 11 0x3faaf0d1231235ea8e1a1239eaf6270f11a5692a5a9314e8b32750d5e94b1f12f928878693f21aa589b1c20684c954613b2522651c354a45c86a273f22651c7d56d7040cf50d28c4d4e292a763e092cdd46a124a496069d6184aa8c40e4a9d6487747c1c63e9d1036392f51c818ef37519034ec9447e4b0d5291f1460fe5d4ec357abf))
(br 86
(k 7 11 0x166559866b87fa46ab30d4f0f14e17c8faadaf131ae7f987191869da262bc5dbbc3ca9c1c5666bb24ab8f889abc7f9de12f131e55ebd97c240a587af44257b1f538a5638932764ee3eab6b9170f228d4b1f14a89c6d5f0d08195b47e2e84a8dae147170c624cea47d2f3fd0f09578ff14784bbd8627ec722647b5c274a36b91321d8f1f212ef3fd5607f55c4d2f1178990eaf28d4b25)
(br 81
(br 146
(k 6 8 0xef45c57956831debb0614253a8b89d5fb241df1712a46c7d5624caf28e8fc351740d4ad710347d1a40d062969cc5d0309d2148d8fc25ae40c4ec5d92cf)
(k 7 10 0x2bc5daf5df1319230ccf2f68e91c3c5e90b57d560d742c259f1f21e17f1f849032bd9e42c9c97664c4c9c97644d93092470f5ecbc8491f11f9cbbe1621ccf1562bdf68fce61e1866787755c3cc98dcd42f586559356791b0bd67c9c498cf2e91a44ca2cdd7a52c5c6b8cf35e1215ed752c7e730d))
(k 7 11 0x9dadcacbb0ff559861ae9d67c0c4d59e3bcc713acf9d8d79183253abf19e2ad7664cf5fe33cc997c2431c55aed1a19252cbd4b4ec5c6b91f5fc34192af978c333c61c3c92b257e0cf57cbc49c4d0b1b))))
(br 132
(br 121
(br 134
(k 6 9 0x8f69bdc69847a866ec71562f5a6d724a9c90a14e855ab3c52848d3746a8ca5a757a1299b8aecde8f2550afc28c5ea6d9e1757e1dc9ca84235464593abd13b2593b6798651d235ea154f0f)
(k 7 12 0x4d47b93d32453b4dae14eb56781ce3aa12f4b523a1757a29d3d81a757f2b04dd6acf498ab0c942a767b1326e699131ee97cdcd36384eaf4ab6b8a503ba8c9d0e6c752cec31dee1ee7e978c32ac55984739ba84978a513aaec2d3d9bc0c0e737518f71ef4b10651c6140cce247035185d51ce7374eaf57e174f731c53a8c1af0346942284bd52d3abf1ae2f66e2fc5e8e7374eb2413abfa593b9bad59f25))
(br 86
(br 146
(k 6 10 0x55b3c5e9862bc9d21442a8d9e1cc438d28325e9308334a8d6a23e7fa1c1a59ea355cdc5e98611f1f3fd57231de274a5bbc51a5e43cdc9ebfd5e13b4b0851cd0e1a47151cdd9e24667a3c9d2adaec9)
(br 134
(k 6 10 0x2d45ad1e3e0d729e3ea38bcdc26f2b67bec19f2b9a8234a151b3cc32e94b0f0c37b93748e3e2ac53b0e1e31dff4314e13737678c721ea7588a39479bb3e271b)
(k 7 11 0x30ccf45c43c30ddec98ba3c324bb23e9ba8e2eab0ff95877b263f430af4e84eb3c89b266e3fdf627457976ff87cbc958ff44c4edef23a18599928524c21d92af226cf978af1135798d3b226ab137779f616a64abe26cf8dcd4156d733c55aec5899e559f6c70c73d8bd2c5fe3fc2cce31f27aef5592f26e64ce59e972a8cf2aca1a5ec94e8ab14697b3d6b1d)))
(br 81
(br 146
(k 7 10 0x558ef5ecdc5594e4dc5599d7e7788fd2c5a9433767c743bd7a3bd5640c7797f4b2173767a0c5faec2857e47d2355b5c2e97a40c4d8ee91d754b4e8ab2752f0ba4693a11b5d2757b375f90344c47c7c4693a23d0b37678cf2adaec9)
(br 141
(k 5 7 0x5790b0f32491a629a8c32accf9cc3456d4e0a767d6e6e7d92f4dd394a5df1d)
(br 151
(k 6 10 0x1572bc8733c67a746b8d7698bf4e4d77d8cf2944eaf61e17644d0a9d64cf419e9c9546499e5e96a9717e678c938d766e2bcbf126d77d84999e5ecdc5ebeddf1d)
(k 7 13 0x3ed23157130850cf42a3489a865211a7dca43c91a509af373241e493284a53697a3bc8f35d1a1b592ab8fcf4558ab6b8c916b2922e6baacae8d733caa33d6b378f90f0a16186f5599e5e9273777c74252cf8986baac53b0c428a7508795eb3e1e35c578591dc835ecde2e1566bcdc678a730e8e9dc3e3f0d))))
(k 7 11 0x10e3de4663a848e906bf03d5792f3fc8750b4c9b8a5284ff698a12757ec311d57976779fe2ed7e6baac30d7e0e73723b4b5ab3c5799e294950f2b58e8bb2d51a2462bcbb7fa1c3fd7f3b33d3ac91178e84e66e87c35621df1d9786195667c74619570f24ac95f85995ec930c4dd5e2bca789962cf2f48b8c38791328efb2270f67c350b1b))))
(br 90
(br 121
(k 7 11 0x2ecb31928f09544e3e58a9c09ca849386a3d62c720686afc4353747c276969b94b4dd8f1349886a151f0654290d509372966b49c4d46214a14ac93c7c4290d5091b4750d49cdd1e24a86a8c21e1a8e946a140d7e23e46e6e4648dcde4a4e61b5921a89a1e49a07452724dd271d26e8e85195a5150b371170f869a54ecf)
(br 86
(br 103
(k 7 11 0x14697c7d190ef51c6c4392e42855ce51b49863cbc1ad2f1b57c4c4ad1f49eb22866229ca334847cdcf71264bc4e363ec9ba8c5095f139cc3434a368989ba8e5e2bc6922697a4ea22349ba4ca111e799cc7444e323bc47c7d13a58694bc428d2a310651bde6e46d030d231cf7a5c4ed208551cdc85a0655d2e7325)
(k 6 10 0x10ef73fc89887a2687978f744e3657440ce63a5a428e2f3992abc1258fa358e478ef4650f2731f12634a3f0d040ce63f2543834bbd4629c25c9ca1e3ec71398fbbe26ab))
(br 81
(k 7 11 0x3bc43cfa46c8b9179bce63a22f3986abc275ee1131d08bcbe3a92a755ec909b9138b90d4747d8fce55e4e457c95deab2ae4995e8f8ef2275d2268fd463a43c80c3493913a88ef44c5794234cdebb1d8d91f44c77a269bc7421d4e0f637a84af0b2939bc367240c8ec6420d5619d1e113a2c753b4b07b5095e34853a16020e63d9ee852bc51e8a7b9a5073709d899374188547b264acf)
(k 7 12 0x69a1aa70fa86abc1274d57b2444d5e44d0d4b94e2273712e86bed26cf256878cf3dd922fc87a02b18691733d2f12b4dd5eb12fe3a0ee4989cc355e870af8ea5449a064ad1d5084fece954bcf79b93f3dc9da597ecf1fe6789d0f31d57b264a8f))))
(br 78
(br 168
(br 121
(k 7 10 0x10308755c7c294a33b8a38188e9e57b0f12646606c709e90e51aae3e4750d5e8a381b5c40d4e40ca723abd879352f592cf23a4fd378694b2ee1e4f50d14a2d853a94ee7314ebb8f8a5c341c4e71d5e8a714f190ee638a56b90f53c7606bf)
(k 7 10 0x4761e27a25ca78ec8e3eab21e81b3c2468cafc6397eb32ee3a206bf33c6999e1850364abc324cf2fd238eaf54624c43abc9392e3ecc981b3d5b2f21e24caf898bf17f2b15e2f57efb21e2bc9367c4e3a2bc558fb43d9f131564cafe1b1b))
(br 121
(k 6 11 0xbd40c30d0a1325ea8c1cd7a79868bd89c3c29c1bd4ec33250a4357af708f8c9a621d1355b1c8985ea070f53b3c8690f8c8539ef13147469330d5e89bc6606bf)
(br 141
(k 6 8 0x24cc317ea50bf3dd5ec90c717acf899ee186bd5fa64678ee2acc95797a127011425ec3ce624d0117ec993a8c43d9e34c7bc3d7a2bd9285)
(k 7 14 0x1df1d43d011135797ec90bf3be3abd19287b3c1e63a990d389a5e639fe67853b4dee49c52e1a89af5035f8ff2bc57b4ca1206bf17ecf1a62bd035fa942ecaf7f891abe2ec94788baf49bb3c49d7e0c33bd7a69c5e6e33e3251cef91c747b9de5faec7b8bf81c04818c2899032f57e45d1367b254725))))
(br 134
(k 7 10 0x79ac4af14557b0c51851a9d1e20d5729d8ecf0d75189ba8e2e2cc51d3b98a9de64dc83262a761889c6caf2ae4c54e5157aa367c3c2b59e236cf1471757bec87a1620cd78b8af8d887a9de622eaf61851bdcd72bd7ad3)
(k 6 9 0x2347da1e46d92ad1864c88d98efb236d35883dd5f1b649f4698d35e986678fa34de611764a1e69a3e633d085a2eaf618c745d9e1ee8bb0cbd9185eb3c8d91ea2abd9245c8d1de57af5a725)))))))
(br 134
(br 90
(br 103
(br 70
(k 7 10 0x25c9f29c4292647cf72fe4a8f0b65e92624d1e23ca742bcc5f956083348eebf23d3ec1202a18d225a9ba3c832a28c834a0e6e937b90154626ad17e2b456ced4e20c4c5452f8d2a7428bf29c939378ba26835e8a744c1a54f3749a8c2fd1322679a1c789a54e0d2f71eead4b87d20c8095a87a9d46cb)
(br 133
(k 6 10 0x8541bdcae9e2a70e629de651c7d130832c4f74798220cf744d5a2845c8d2a77986923c576761a4bd2aa0d473727e478836089dbdd3712d41cfde62f4419a546bf)
(br 140
(k 7 10 0xf72574d1ee2fc5dbdc4cd06b147c444456225d7e222837b84bc7c88bdd1ef3151a19e64dc4dde61a686837bab43cc774088326e937bb0410f3cd02975f8ae976a126e9322229aa89d55a977b857622a158b2c8f90623ac13ccad9b91f538690f2b115a87a0596a3)
(k 7 10 0x9bc4c1de8651cf7958ad1e68da166f2d089becbfa39ef110f7958b128cf79b97f5710f21e56cdd46cb1961970f568852b65a25cab43e720fa4493aa378c7c8d849c4cbf609135685ec4c5eafd4647c215465f9628fcdcad901a9a8624e572d4789f04f9a4a141ab496a2218c8350a3c40937348bf222835ea8cab27))))
(br 88
(br 101
(k 7 10 0x28c8fa4c8fa2e126f37b879bde22127173fc2594af31ee6342c646397e31cff079d2e22083a2bfd0af74788795f3fc2fc3e8a851fe87ce54e8d17e10e41abe2e29e1e2fdee2848ba6e937fb4c17e57d1e3e878a3bcdee21ea723c37abe2e4449b8d343ce5fe9b)
(br 121
(k 5 8 0x26c8f0f710b0f53b4c4f842a160f7a2a151b3747b1cb091fa68a1478f723b3f5147bcb622bf)
(k 7 12 0x11f18ea124c45d264dcc6af13e23d1957880a1e45d274fa76a769a144f9a613f1320d8e44c89b4c859a645cc6835784fc6446d3ed353880a16bf256a3a164ae0253bfc8ea329cc7c47e968ca5af73d8bb18e7ba168329c3a86394d45438bf31cc647d2755c051f112124f9ee0872861ea71172f5069f6991747c29cf7ae90b1b14ea390b8f8d38bce55ea3)))
(br 123
(br 94
(k 7 9 0x2fcbb34c5d89f69885abe368514b25d7e13eb334ca2a9d0af322692a1e24a96986024948525de623f2d43d76a310f43892d2d414f842a6d5e40495a7da6c11fe0de49c5c215114bbccff4d8ff2fda6cb)
(br 79
(br 121
(k 6 10 0x1338ca9c9ac4c52e5644425ea31f9a91f4ad4352e5ab304bc44f60f73547d2d2d93528c4b5067b34942bf14b92943969514d49ac663ebb13b5f850a3c404a740a1656d3)
(k 7 12 0x47d1317e41d0c89b4c3d8b3406861eda61dc9b29c2d95f31ace3685166499014282fcb393cb54b12b9db4e4a4645f9674b2eca1c049da02d388a3c858754d84ee86836394d08d96d1c47d2c43d1942ceb4359ab42fe76578d22beb32fcc62151a4ec89c45a6a323e464c21842ce8b01429132275723ec7106bf2569aace962fe4e10b5726693c4495ceda6c1))
(k 7 10 0x4650b57a14282ff45d1e51c943d8bf418ff80c4423e879d8911d4929844ae8a857f89b24b2b25a34e8b0f8bb2c28c8324e521364057e4ac9365bfcc62450120cc721ed3202cb4389143c65a0e2ec121e538cb2bea7378631466f1ed7e1974519669ccd1e2fc49a3c20d7ec128a2fc8fa59334ed29aeb2c9e17f114b8b328a972ba43e8aa70dec703ac64d3a2a3d0af3)))
(br 95
(k 7 11 0x7592a2260c7c49e4a21cff147278884398443c9d83010a72229718292bc63ef3093a0c7588929202876093f3c5e70b0a78f90b13534e8b01888889e62764b1f24a7998e34c8393c2c444ef014789d1a546234a727ea3a3e93c2c5283fd1f399dd1b0160a7c4048591aa77983cd0b9b88fa7e4e9d09749d1aa751846a9d96bd)
(br 81
(k 6 9 0x855eaec215361bc8ea1234c7c94a730f46a9c2f480a157644c42c8d89aee2e17a9d11abb8fa7c8094e24d3926f0b8b90121e80aac85af42f4814ea7e3eaf)
(br 137
(k 7 10 0xcb1e6bb1962349b2942355aab8f8cb11af315aab87a9c798931968710e498bb12e752755aab8fb1c45da634d7a5589c95aa39ee16af0b324ca78d855c6d5a0fb43e8f1b6091743c879771f798abc2ca71764ec3cf69f)
(br 67
(k 7 12 0x42d1f0af8fc048f9ec45d278589f15eab8f893c049cc7e228f21e31ca78f853c2c63a1e57c053ead08f85847c2e2e8789f21ea78fbcc2bcbd8fb2c3a9760af8facd43808ff47cf63fc9ba4a80c7c4e8579675750e029f5687fa4c9d6089c90b80b1c4062242e4aaf11f57aac4e9255d8851831f446029f47823e6ec743de647c405265dbfd974b)
(k 5 10 0x2b4c123e3e11e79ace1649e0224a8f3cd769f0f65597aaf0bb7d87b20249a3e3e3045dab556c7))))))))
(br 82
(br 120
(k 7 11 0x1173f93f130a1b1e4a35d25609e65454349457c6c5389d4f95649b046bbce26156af17260b5d461564fb044ea8f251223054e4652d14f354953af35fc7c59a2653937182166559c5471f273135783fcdc9bb04f30c19c9e7136389bc6c4666e1833f8f93796bcd7f0b)
(br 96
(br 123
(k 7 10 0xad3cc52de6d71e6cb0af35e168b9e683065ce48ca15070f0834788ca9d861e6a715a79cdd8e18e47a6c79a529ec6596a121620d1a94883107274c8959644ae769f318469848d9cc95d2ca892ba2a971979afc106bf35d133d8d74e45fc9d4612650a22874a4496e624d0695ced1e3fc4394f1765865865942879bca49ba671909aa0d3e5fcade6d3)
(br 95
(k 7 10 0xd725af310e468e628e4e42cab296f33fc044fe1649e2211155d2d80c9cee1e66115625a77799ce3e9d0d3438871fde623f3f46d45398ff07334d2242d0642de737073489e71fae8ab34c8346443a864ea7)
(k 7 12 0x35c6b8c734cd7479e665a4c639ae9d21e55c0447cfb4048fc2d5e43cab28465a1ed3538831e63cd3e8d1261b4799ad4ed36bcf48f87da3eab0fe8357849d0646c0469a4daea310f698931a6a76b8a59fc509571f6389d43cfb28485b4d3e42cab2855f13)))
(br 132
(br 105
(k 6 9 0xff22e8d90f08594bfc5793f176590f2fde6b111743cbf79879c3c9ec5d96a717a89a2e92887c5c92bfd964dd3345c5fcade6f7)
(k 7 11 0x3dcfb14eab1ee28e3e25af765a5c589562c52ec714e7f98e3dcc31567db1cbf32cca0bfa3c3c43d96196972fde6f796cd48fa5a142f72c48f9eea39c8ab2fe4a2c5132fe36142f70f759c3c9b9257bafde67f272928f7658bf798cb15a65b1d429b1fe2b42161ef37b8ad2267bbcd8e1472524a7bbcd7e8d))
(br 78
(k 7 11 0x44c5e91e4cafc559a68797e17f1f4689312f1f8cbcc34dee2c487c4c80afc5fbde36226c708f28d3f1710e58bfc69bdc49e023fc9f7bafe2234d1916289b1c2f6562569f23e32f71627bc3c46a32bf79d142ae3e45d625f8b325cbf7b8579aea31ae47bdc7ba3e858bd51932bf9284fc5c80b1cf709f7b8b4c9e02bf888b343c61966f71ee59b5cc70771ee83928959fc634cafde72d)
(br 72
(br 156
(k 6 11 0x2bcd7196fb196d3080ab48f21ef3598559a70b40455c7d8e45cff11b1f34d968711f5991f6395e43cd365c4c579aea30cb08f2b58e7f50935234d70f3599867f87853b0cbd32da6f7)
(k 7 10 0xcb3cc638d721680b1e4a23e87acde665a1c8792546d5e6ba8c3f81863e146799866e264a393c2e4abf186216bf11ed3928c322e4f942b307f4cafe3631c41b0c2348342acc92afde621e5fa345fb4c8b86f23cbf79c6596f7))
(br 150
(k 7 11 0x88997173cc42e2279b5c639a61969734d262bcc780a1c8788334d5e6ba8c11765b4d3e11769b2d5e27c7d96647ab446b2c23d1af31e6d3638d315f4b95f45da7111a6f36bac4232af41826d3e79b1d42106c32863ce8a3ce32cb4b84edaf1113e6bc9487b2c479ae65bcda6f7)
(k 6 10 0x8587f79b1c2c6362ccc32848d7b95f0f1ae2c58e57bec579fe44c65cf54e35c3cccb8ba5249c4fc5cff99a856231ca71fe3fcdd1315e58b5e1630c51ca451a2458a34798ff65a85eed3)))))))
(br 94
(br 66
(br 105
(k 6 9 0x22665ccd0b12951a36af23632c91c053f0f1822c596ff09f588b19c89f6089f13f4e5094fac5e6d713a599364050f1e618739879fd460cb37d7cff4b92735c26de72b44c61c953ef7)
(br 120
(k 6 8 0x23e85a7caf0a1c8e1e938659e65ca133d8fa9c29c5393ecb11f53bce7a11f79a9c87b2c93a0d46cf)
(br 125
(k 4 6 0x9f2bcd733c619767f8c167d0c60a3727)
(br 135
(k 7 11 0x3cc970a73de728d8a713d539bde66b89ca9cff678cf272a2bdc51a9d968d054d5b5d8836794f7551c9c166877b879c4c9b1ee51e2680acc830eecb4f8a39bcf33fc41b0c79a4680906bb212809eecb4b898ce498a7a4d91b091fe919ef455381dca7379ff4523f391960ef4741cb59f43)
(k 6 9 0xa1a6d769f212a735c49cffa287bacc3cdee67b2c9b2025c99647c5954565bdd9f430afacdee8f8a1a0d9e6bc9e5a97)))))
(br 146
(k 7 9 0x27c4ea9cd714e7f89d19661cddee3049ba759ea11ae2b457b050e306262bd46ab0a3848f71278094b49dee1472785cb5221fc9b2162d32d93a6447cf7a1a16202a3cb64ea34eafc7f9ae306161275fcb4c180894abcff146bf35d3a1e465946911424fb045194579a75eed3)
(br 162
(k 7 11 0x7b99e5dc447b99e5fbcc1e6977b888a5d9e43ccf5db2c5397e2359e7b855518f743cff26cd365c241330f5d8bf25687b2ca367bc433c898aa9f938f719e1557f274c8fb02ad1e4ebf1ee7b19e7b8f72fccf93a8e2229cd314f0f12b69bdc2647187b3c07f2aa5d32bf79a747f92722665954a3a4632c3caf3fd765390f49d371f69ba4f3d13949e1e2edf71367895c3c959e644d2b4fb4deec1)
(k 6 8 0x1114b9767f42c8f9765399e5fbc45d8cf51b047f8539e53a1764b8f769b2e1207953aecaf13e1e54e6785d5fbcc87856a5e3e67b2de275))))
(br 86
(br 66
(br 88
(k 7 12 0x22e65a7c45cf30be56d3732a1d6665bdc1fd19b2959469599ab1c3c9e6d710621e4b9074393a16468b95666acf0a39ee8f8f747dae8b99e979687f35c32cfe93bfd35878ff13e4ed173f9fec708dd668625e6acf35df73910f3dcffa18f7196ff35c35ccb878cb7db3e6b09)
(k 7 10 0x9329c7d8c778a127518e1027f878639fe5a3ed83010289e2849e48c85187bdd663ec8363a745794e14e85bc4a1438a151919285eec31093a93a11465a0493911a1a6a972365a0fecb13679234ff2029c8899d61260cd61e28665cf4a19099ac4df6cf))
(br 146
(k 5 7 0x18e3dd823a88711f2724e9bb3d3aa11823a88728e0217693a1c67a8d3aab14747d8e47e4ef1)
(br 154
(k 7 13 0x3dc196639fd3e55c04bb15e6585580b3c63ac424d562ecf71ef0196a441970f3c8f733cb11ea5a25a65aec4b4ee25d96cf2ac24678cf13e13f0f679550621ef74041dccb87a5acf4683bb3d4b1265d94e8fa1ca30bb8fc4d56c119e578f35d94b2ec33cee57c3d063fc5db1cd72bc5db3df633cd718e6bd2c35e5b2721e44d9e7f8a71de3ebb55857c4c87bcc4995f091623cccf7bcb52e9d)
(k 6 8 0x5d92629ccf24d47510a124ccb84ac48c8ee579261dc93798af19e58a5c7990fa1aee1230c879aebb10b50a3ec721e63b2c61abde275))))
(br 146
(br 95
(k 7 10 0x2845d8bb6791f4fcb427e3ef12168f8f742c8e9e31f3b90b2bd861e27717678a859e8f0c622902558f324eab1e2cf50885aad5ea30b63b893c0493c2c204b63bc7d5620c40a8f2d102f167b047ba3e8594b51485cb57623e51d2b88d2c1bd224ae22a3cb64e47de299)
(k 6 11 0x3fc60c7d3ebb1ee2bcc1858af05526e8651aec519ef3767a842168fd2d8e44ca735d7635d1f3fcc1438af33cd751aac296f759982304a3558a314ef761b4c15e6baac93a7e3e49d9ef1))
(br 66
(br 121
(k 7 11 0x23e29c31bde1eb312e53aec44ca75d847e3285c5d0f02a96c838c85f87bdd669f069a9d0e5184f90f3facc69a9deec312d11f197b8bb2ce1e50d3723345639196b93735da6b113720e5a1dc8326c46a9e1e2e5e2cf)
(k 7 12 0x958fa8367ac41a6f71f53eb30a74f84ad9eb13dd06c308f1f68994e9f3fc41a26cf98aec45da66199eb9113639ee8b9fe1f6bb618919a6a70f793a2eb322efb247134f99f45093a2eb34f99e21ecf8988c94587acccf30dee4246395e4f99e23cb3879a74558c6c0f184a9d0e514cf898107454fc644d6122cccf30e8b0f1454fb4deec1))
(br 154
(br 121
(k 7 11 0xf727e265ee96afc2e4bf4b8a725cbf3dd762ee5a33c4cafde31f18e6b8adaedee26ec12657e18ebf3de2210e6b92e5fd447b97f2d17ef18f96c6387bc3d661ee8f98c31a5cf15f89fafd0f47d5617644d7ef71ef0f10fa8a5a29cb978c7d3e17eb92262e5135faed9e7717644d8e2ccb96b8972ac5cbc63e226bb2e59e93)
(k 7 11 0x3dc5f9562e4bf679dc67a4c87899968679564cafde31f0899ee994b8bf78abc89880afe4e2ec872c4bf7f99e34c4cafdee31c4ca1680afc519475fb3c286835f95b5da02f796c4433d7e3fcf78882ad7e7315621d7ebb0b95fbc63e1ee6b97e990d348a128717e50d11439547fa1e5191d404bb1948f9557eab041969a1c3d7623e8dafde2cf3b8d32ad26c1))
(br 162
(br 121
(k 6 8 0x176c733c59bdcbf123469a633e322ccbb132bf969dc44e2e11f1934dee4659e3dd7f11059c64d37b91311f376399e93)
(k 7 12 0xcf12657ac44f99e49bdc7b8933990127e4ea30a3afd133dd2e1dc9393a646782a946bf938ea3dc28e4f470a37da265f9548ca46938d33d91e754f85fc9cff1278cb3e3a3dcff1a623d7f278085397f2750c7b19e8f1ee28df633e265f95577112268091130dee14327678679dc46a857617719176ab33c8d1566787fa35760ee5599f275fc445592711abb67a84aac1))
(k 5 9 0x2e9328885fa5c55aecee499428488faecb905d508998fafde2f3)))))))))
(br 94
(br 146
(br 105
(k 7 11 0x25e65bfc84bbcd71de28aef8b91b7f9ae3bcd799a745f8591adde2fdfe6bc04898b35789790eb37f85cc24ff25a84cdc28d3a5ac9d7e2149d4e427de642c249793ec16bc2c28cfe5f87726d3e212ef2fc3bcbf84cdc4f8cb8ba162fcef849cc489e69d196ff5084dd0f2f1474bd3a9f1099bbfd6642460ca4b913e89a75aef7)
(br 119
(br 90
(k 6 10 0x3fc7b99f1b0838088329d9ec10bb5591d22e85947a5aed3a33c8e9264690b1b176ab23ea1a7602a31fe5d8a3679ee46e02cb)
(k 7 12 0xff5088db2d92404a355a4419651c5d7645c51c2e6e17f018d8ad28d572d15623eab9683dccf65a84bf2acaf1262fdee2fd9ea39bc2419ec94284fa3b23518a3039c754737848af28e7baec33cbb236af64a145fa6445d0b4888faac85afd3e2fe022ad76a396a746b96514e28e6f291466b81664e876186f5da75424a51f25aa5a730b127a19470111751aed56c1))
(br 133
(br 95
(k 6 10 0x2ac5587ba8d72910b393a064dc9b9ee6140c6493e8fc9d462073779a744049d5191b0f641cdde6b5020d3b2f51c4e96b3779864c7cf751c7989d64cdd4709)
(k 7 12 0x3fc4fb5c968f735ccf8491b1ae67cdd8226ec17f851d82d710eff26ecf4ea846093e1471f578ad6b9feab1662cc488a396828e6e9b1ac275467784c7d5e42451a444aa2651a744e95e2748351cdd9e15691275aec914e2cca77f91b2acff4f93726eb306b498852267b4d8ab275471f5794b08351cdd9eb5))
(br 147
(k 6 10 0x1ae9d46c7fcdc23e9bb054e7f8ad6baac7f84893a83679aec91fe14b7bacd3e28d4e0834ed2c51cdd9eb5059bdc8fcb53a33c106c926f1d67a3e9d23e5ac0546bf)
(br 161
(k 7 12 0x8760aad231394251ab506b47e464394eff0e627d3a30428f37849cc5da7491bfd421bc8da7cff5abdc9b8f34e89f29c9d2ee462759247d56d72369b89ba8c7f91328e369127592146539bc51b24ff5ab3c33c445e6f71ef2d19e8fc0d3a1cc9d3fc7f89d4b63e48cf33fdee9b5a80c39bc7d469d29c5181fcda9d79bde12bf)
(k 6 10 0x2ec235ee67a8c509b42ad5e5f9ae2fcc92372d678bf2852d7ba446b87bbfd4255b047f95e1e651b259e1eecf26e7ba06f35f81ef3748e12f36ba7415f298b85fb2dfe1769d3fc9bc6deeb5))))))
(br 142
(br 90
(k 7 12 0x11f4057e9b34c47d3e5384451b1f5f9012359ef316227d762ec2fe5e8bca6262fe022fc3da6c4f94e29c9d5fa363e26e3ec7c5f94e89a728d6787893abb17655c7c9c8938da22cf24e4465a9bc05dea317643d1f0934dd62ff23e879fe8d53826e73a3ac446c7c7fc057e29c89ce59e1bc5fbfc40480a8d2e93126254bf4b91b1073751b3ddecb2024055e5388329c4f9130fb1f51a359ec1)
(br 82
(k 7 11 0x4b8ef51c7ca71de28ccb15e5fcdcab3fe3e156ef2fe02911f6698af35cab8094ec115e28dde8f879afc60c4d4ef106b95efb3bd1f96992183137892d3c48fbcd7e1a6af07f8fafc47e5a51d4378bbd469d)
(br 74
(br 120
(k 7 12 0x69bbc7d9de3be3eaf05fc7ce22fde660a7447de63bd1f5790f12e60c7cff65a9c4f9e67d84fc4cfb8b84ebcc22ec132ea29f2bc79a46a78f8ad1f6c132dfe21e8991f8ba5ea3286499397fab4879fecb77aec27d8279853bfd96272a31433891a4db0449bcc0cea325d1a4db2e3e1371b7d89ca8c33b2ddecf)
(br 96
(k 5 10 0xbb35c918cf9ba842763f0f13a26697a4eff5d95e13e9d6b839a345d91b39a6d9efb1aed3)
(k 7 11 0xad9b8fb8db3c47cef55aec8f8cf5087faeccf6490133c5d99e65ca45daac2b5f633cef2fe031b96a4429de63fd965682b52eb11ae7faedf60a724e529ba8c968ffbaab49b9fecb8f847d56bb12e3ed2d5dab44892e3fd76cb1f69b9395390f3ed76a377c24778bf33d2321e84a5aa2a7c93c6c3be8b115184459e80a3e6bcb5e69d)))
(br 162
(k 7 10 0x2bc60b3ca725e29ccf798ff609ac919e6658af69ac4275fe79996bf0579aca3132bf4e92f15ec128c7fb2d7619627d828d26d9efb1231953214e5f99e65518bf33de628e8baecaf29c50b3d820f245d3e57aec798caa778c4c9e8972ecb1658bb33c9d089a4e525256119f114e99546ef)
(k 6 9 0xef50c4ea6e17f1378bcc0a750bfe1244c48afde2cb0f11f6ff3cb042352e5d9a6778d72cc8329c7f88da7df6699ad821a6678ef5dcbcbf0a19fe3e77a8c3bd5a33c32dfea73bcd65f9d5e355)))))
(br 119
(br 141
(k 6 11 0x4ea66cf47c858cf9488fa7d0f4e84bb3e02a302c66f24d4697809296989b28c7d8b580a4d9f2f2163ee02bf0a4a465210a972d449abd122bcbf4e85799e8529442ad602f7)
(br 136
(k 6 9 0x50c89112cf3dc4f8a36789f5dcf42245799f0142ae445d2a35e1680aac0599eae531429434f54a28d6a3dc5199f31171428fb5dcf68a9d)
(br 101
(k 6 7 0xa512f4bae42d59e2e4f14a65f0912e809ee5dc3c67a9a27293146cf9b88519e7ba5d7212ef733c5550a930de49aee5317)
(k 7 12 0xcf25cbb06b9772914a9d49c5c5293a5dc2c2757613abb848bb8591f8087f21285a2e9322ecf1222546584ca45d926ab1298b89530e16f19ca8c858a1ae4ab0bb85bc67a2e4ab1728580ab494895789561e29f26c948957886f9ba8d9e55c5dcbd3a12abb33c33de255c7e1249c4a83b99546bb87828d87370af4abc5231866ba96160a3948b54ed1d2318655a9602c1))))
(br 143
(br 133
(k 6 9 0x3c4ab0957892f46d92558ab304519671b5aabc5a93626ca364b3c26caf14ab39b9722b556d714a254a58d8b913ef124f1b519033c5e6bf)
(br 147
(k 4 6 0x33c559e2ad19ec11472657f1b202f3)
(br 161
(k 6 8 0xa3c6cb90f35f9ae2e59f030648854ba6d9e3ccc16b8b57bc044dcb97b97e35d82172b15692f48d9709)
(br 168
(k 6 11 0x12e5f91aa330455917788992b65e25c914a4b93c5963c5823c456a5e36951824e8ab3c51b1665fcbc6b9ee5fbccfea5272405e622f3719f1b65857a6d82b5)
(k 7 12 0x5ca36c9037b2d1b13a78bcd2e4bd1b3cd7e2751b648f355a547b8c117ecb17ef33091b27546b517246c9c985ee46cab3ccfe4491b27af34ea94ac87bacc7b93ecb35c64b3d0a0f278ab4a31e2bb15967b052a4e51b10a9cbcc94a36cb3056a8d)))))
(br 128
(k 7 11 0x3dd272ac7ba4e35c69abccf42ae44dd9e09d52a6459d3b113cd7e2fd113ccc16bc2c5f9624e47dab488a7426ecf7d9aec14a8659ccab156c1132889829d5284e8b39ca22a332cc15a8d70cf65ca435cf635e1667ae42be1628d9e1ae59c2e5f3742c3c3b8b14b87da6ea32c55e162cb13658d0cfb6782d59f4314a10a9f5aacdee28e7ba6e732aa9713259c9d7f1b)
(k 7 13 0x45d0f26ea1c2c5cc4445d0b4aa6ef31ee1ae2bd761e28326d9ec119ecb0f14fbce2e33c67b047b8b967b2e1e2fc10ad75899eb988857ac44d962cf1273cd9ebf1965997ef78dcac698c16b8bf35ca3ab68dc3d3a1a6af24ebf11721d27ad8c327c88a3665afe8f0f08534e22d75884f95e1e29f35e5f17153a18871bc4fa765f0f5d94345c379271b12f8b88515a958d8732e51b88a6d9efb))))))
(br 90
(br 142
(br 103
(br 119
(k 7 11 0x444a113a8889d4063693266418449e2670ba9d1f5272f222b11262028313a939793989ab44ea369b8f1113373495346ca9a8a4ec642762e8dbc48ba033749a8c499014b8934a97e4dd172031b5184de728f28d62cb)
(br 70
(k 7 10 0x13725efb15a8991379c7c9282ecf301568fb2fc4f9571f44d8277064d455a44c94a6e64c7d46691824055a564ff4791f44c6951c0c7991b2b4c123e9bbcd2a274c708fc5d372fa3e5e40426f5747c7c4dde2a75189d31e26930978d8b125c879198ba3e9ba8ce612f1f4dc5898211f51b26a31747851d1f81a8de22c5fecb)
(br 140
(br 42
(k 6 10 0x4e974c90c72ebcc1fe9ba84952eb2c508a1518a16584ec0ccb0eaa147c944e9223265a16c9d326a2ad12247d3a20c8f9b85b11f372766a2ac5fa3dfec113a479437f88344d8e44d0f3fc5fc9e8b11)
(br 49
(k 6 10 0x3fcc712a970d612a612c6228f0889f6265f91f40d1ea3088ac51e5f8d64452ef30ee23c938b88b2be6ecb25e938ff44e6e35b0440d3a244af30451a76ba13a80d4d37968c727449ea693326a2ad)
(k 7 12 0x952fc3495e44d262bc9d92a8c4d4c93fe8620ca324e5ead0bf478f1274ba2be6a1edfe11f44e7e9ba4f4d1e293cbd26c11fe1d4933252e4b4c15462e3066ecb24e49ca74e90f49e8a4fd43106254cb49d2dfe274479267963c4423c9393a527891363856cb449b066ef3)))
(k 7 11 0x12ebf25e9ba0c5f9628f13a4a85d2fc7fa36954791360888bec4ac7d13569dc7d92d8f8c128cf39b93789a4c95a3e52d0f4de26af10f11f1fab87f844a8ce67899e8e224b19bb2c4957e127019b8c126ead2fc818b649a3e5613a96a3e3e0f15fc953705b40d1e304f341cac569e61565b4793751c7cab27))))
(br 88
(br 101
(k 7 8 0x1371271726e4ce2eef1297f867a394d9bafc15e8e535399b9377f88f9bc4191e638babc47d0f27281bfd364e5034691769a9c26f3945877a0c8b5091f0f72f0c71712f4de32f3478d327281a354e46477b4c97a3e77cdd26c7)
(k 7 11 0x8984ba6e3eaf12e8f94da3afca71f6232a78fb1c5092618cef5791914e6387b7f93e75097c0497c7d8e631de2bc938faae228f13e538937788cc5c47a3245d371f11f9cbbd5ea309b34d3e538a1a6e8f02da6f2747c044fc4d8e25e9ba3e5b2848fc457ef3))
(br 85
(k 7 9 0xbb18e7fc044951e6084da755b1f11f798ff202ef29c4690177aed1e29c80bbd5a9511f798c743cef12e4f98e2a28d53c7d5a2bc6993a49a3ec721e8fa9d8313049bbe02464ef8f87dc3c4fc7c8fbbd76a3)
(br 79
(k 7 12 0x3bd1331caf226a71367789b7f8f13fd135998e1e6bf5389318279946bf1e688a4a49513569252a94b46acc3bd5a3bd46af4ec7c47cff31e321d51709d8f9de2cceb114788bbed13102ef1e31f22f511173ba754622e8797f1944c2553a28c4aa35e31f79aec8895a608c15788fa7430511a5bfc88a3e5d95f5f3188f2b4598e693b04ea2fc97d4423cc193d8423ca3939df4546e761272fd136396de701)
(br 100
(k 6 9 0x15a47897a2e8f49b1c92a26af09765946146af4e89d8a38babc88b1d271f1662b43dcbd8e444ad579962be770114625d963fc49c5d1ebb)
(k 7 12 0x3eccb3bc598b308f49cdd8e3047db4d5e18e5d65ca45784dc94ef638af31c971de1858e4ba4d971f0ef25d961664d9265d1826589b0c28f24cba631661ad96f36395f010ef4984eabcc731823ec163a4e522bca706f53b2e2e21e8fa9c37b1de7130931124ec5dde405290ef8fc5d5ea30f6274c6304889036598263808224a7658a760bfe5226ea7207010f19b92e53c7de6bf))))))
(br 150
(br 103
(br 119
(br 81
(k 5 9 0x1534de2e8589f8d98445d0b419174450b5da242ed269d13797843d162228e97cde3e8da1701)
(k 7 11 0xb931c2252624def1b0f7848831ce161570b24d5380893139405272f3de3642d2b1ee20f06930c63990655d0e228f13a20d7e45c39a2e93d151b4f956c111e0ee955584ea3caba364468647a5447a1ce61114065ec708547a5f374185ca36950bb25d3a244b980cbca9a6e25c858dbdd26ad08f205424dc8ba5427cbcf74989ba1c9b9013993b4cd5329a0480a344065e4451b7ba4d2ecb))
(br 70
(br 101
(k 5 8 0x10312e8f9ee9bc645185fc052f1b0f317e734b88db253751c3c28c972b9372a258b263317)
(k 7 12 0x11b097c95763990b0b12f85a03031e628c799ee02404f330480ab4a341cdc7ba6e27582275e624d034251b092bdd271747cac26e695185d7988f0d2a39287740d82bf1514055a2b693608a312f1b15ac7097a5d5ab93585b18e930bb999464250149d5c64901569e67b4ad1e40c2ea4af313734a8c51b057f1f2724291b22e59d2f2bd44a1a3697c055a126951272f2fd82fb))
(br 133
(k 6 9 0x1194bc92906f7101298e628485799462bc578d242a8d07371031cd5a28cd618e55c0cf31569ba8d1f1f10347883608f74dde62849b9a546bf)
(br 140
(br 49
(k 6 13 0x4bd2740c0b954d272740c56a229747cac46de656c7c87a4e3ce5228cc1a9afca1a3e4462e13cbb15356a5e5efb10fab90f4ad1b7b929193538bb2c928816086591e7349c41a5d5b37)
(k 7 13 0xa1a3ef332c518c7799965d06b28481a3cbb252363dc3dafc43cf6fb32e8b11135228951a59223c9b92740d8e8727cbaad20622e8f9591130458c3d170934bcbdf646e3e10297256a9bdd176584fb0420d2e5dab44b97681a3c2ed2a4bb2c8f88165a8cae20c329034888315a2e8fa9395a3e4e21e43ea67311e65c0c4093aa35f895c9c95c6c81ca4c74dde647))
(k 6 8 0x26e32e870f0cb87cac2ab2f8888da143bab4cb87bec519e6658f309712f3797ab6031f2229b91110347947015f8c14dcbf22e8f958ad11b35bcc81a8c8d98e3f27)))))
(br 88
(br 101
(k 6 9 0x80cbd1f1019791f4662e22e8d10b1979a3c47e8e9b9ee47d0e23c1f4ae9b1f6d38babc3d92331911438f723e81ca53779afc5d9e669901232f3528296332f47d26c7)
(k 7 10 0x1013ed1f34c8f9f626f1f9cabc638fb579373dd1724e64a7218e02c74797f1b0f74798e08f8babe5651d1728e80b1df60c701216516027b5fc444051e8f89b27da649c93c0410b1947cdd8e23623d19639744de328fd343de3280c457ef3))
(br 85
(k 6 11 0x85a02c715b1f15a47bbc2ccfb6385dab4f323e2e878c118ead3ce3e286ad21680a3dde8723e11f56aee1e47d5e25d4308324d768f77a5408385abe6e7d89f216af8f90b404276168baeddea3)
(br 79
(br 78
(k 7 10 0x23ea323f2f23ebf0b38d9e6f71ee8fa163be2228cc13ce2f4b10b8b8ef6991f5f9cc798ef56a5c979175191b515ee182519ef4546d7e3cc51bdd1b6985fc051f63c9c42c59c5c49a8e4a0a28f1ee222fcb347de6bb)
(k 7 11 0xef12f25d5e8b8a392eaf8d92f45d8f1f1a618297946b925f1b578c14451b3cd7e23e97a162fde66b63c042cc30bbd462fcb379842c0445d66614784b8c2a32b57210aef47c4949779afc4b8ad25c852684292ef38088ba3c92bcc2fa028530ace3617ef32172547c8563bdc4064a3bc4d028a3d1a40c06224945fc05e622f25103115c880c44809015fbcd8ebb))
(br 100
(br 123
(k 7 10 0x10150d3747c3bc8f5782bd0a9359c6c4398e598af31c4655e5d9a68f77c44778875998ead17625c3e91280a3d6623d0163bcc24d2e1de9321cf31de8cc5d0215e464ef4bc5d7211943cbcf323277c5d1ecb)
(k 7 10 0x32c79c7c23d2abb23222f37858a321e0221c85a8c3d9272f10b0de49c5e5eb925f1b8fabc43888a37016988b9268f5d88baec4bd0f0165bbc8b95a3be22798bb0ef88c0456c7d0e4cc8b9e70b17719216ef12643c7c26cef4388f79c065ec7))
(br 123
(k 7 10 0x2024bc6c4bb2c43d1945d9643d2b4063685077996618c8630c7a1a1e03110bf3bd0b4ad019d86596663c050e2bcef0b347cae2f25042cdd1e47c42a3d6647c9712f43e8a9ba3d962cc9b90142a3d8e4455d222929ac9298488a5d7ef3)
(br 95
(k 6 10 0x232c13cc21d3a40c9d79c7c8f93b3d860c8cc61023dc4440e5e8fb2c23e6149d0335b050e46d471ac8192f1f79c044051e4054641880b06524051106b80b050e2073731de70b)
(k 7 9 0x65bbc404c64a4d326f0b47e2eaf11f3bccb488af8ba638084ecdc92acccb08f35c05e6c7025e02cb7789311f0b1de97c043be229d57847d969119624a2766f0b47bcc47e46859e632c47966912228997c058e871017788c9df1f0839b9df0b2324de1677c055ea3))))))))
(br 86
(br 103
(k 7 12 0x24e1fe831534fe267b96c5da4e9d1ef4db49332272f0f7778a189cfc7b9563fd0743aec6493a32778ef8588ca4e44d3eb931cab1ee8f3a842c8f4320688a168f2b231e731f8084251140d1f2b05f50c4c3991e18e4f1f0832aa1248bbd3b4b1274e6168490942e962370111f80ce52a24e5e14257a7457a3f0151849c6451c2c77c25ef37)
(k 7 11 0x126ef0758587580884c7d3aaf11e80841c9d034eb1c7b9230b9a5a470b8f89d7784790b0110a4dbdca71ee5393b130b649e962349b91c7d8e1ff0b1ff0109da5bdd669f1fe1648f11f01778ef2b289a9c2cc77438a7136439d49d89b1e3eab))
(br 78
(br 121
(k 6 11 0xbf0c74f8f75f9ac9397eb3099a7ca57ba2e93a3c678f72bac733d1e13e47bdd66930a5a3d8e26f0b5f8a72fc50cf193a3d9f0312240d092369111348c9cc62fc8f28c832aa842fe6e49de31f)
(br 81
(k 6 12 0xeebf2acc90c614a40a270b8b9de2fc40aecd37b8a4c2cef1de84c8d413c63e34d269f03bd7664a3d263bcbb50b3c8b9e2678a58087bacc77c7d3e47d92af)
(br 71
(k 7 11 0x57a1c3bd5ef72fc4bc516068763877d2d5e4451f2bca2c0d7f010a2308f22034b177233c63e0e60b28d91aec52dee47d0b5facc99a162cdeed33b8a5bdc8baecc734d269f1de3fc3ba2e49bbd762768bc2c97a131f638aecbcf123f4b57b2464a561272b2edee22249a072b12b24632bb22284b250e28495a6a8c9de934a815632bb23293c0d7ecf)
(k 6 10 0xf707728632cf10ba5c7c21c6b12643c7d8e42c41d0d1f5f95634cbf17f4313b42d7e1272729a19e2f4b7bacc2fcb3a59e31f4f850a4c27cee29e3e0aaa39de7550a1c47d3e49a543ba3e50afd9ec1))))
(br 70
(br 103
(k 7 9 0x29c4197e8f91f53bcc4ec89a4c399271f4fb0429d0a3ce3e20295296f749a068f1138db2c5f8f353880a9d0a3bd131574790153cdd2611f4b20284cdcf18f94347c41c2c85c04c9818832c67baecc923e8dc0596a3)
(br 79
(k 6 9 0x17e89aec89c2ca5c7c8f90b47d8234c44d4ec72cd0a21c2169a44566f710e59c7ca5c2d1e750f7428a30b3498f72da3c859d82adde2e5ee7fd76220aba5d763f01)
(k 7 11 0x59996873bc21c8094b79a3d9659bdc949127b8cb2cc2bb2f8595d7ba3de6c71173ce26404aebcdeea70cb40e5232d035160242d1f29ca5abaf779afc599016597611ebb23e80b2dde11f331e64d91f0b07b4d92f47c7d8ec908f8f824d831f639fe05b80a3ddeab)))
(br 166
(k 7 11 0x10977aed1f226a5c2c8ca9669bdc8f927212ef5d8a5c26162168cae48cb1c69bfdef654a44d9a677b24579ee1065391e91424478f726f093d847d2d37418af5191e1646d0915e7ba371908f4ddee8dc9cc6184b2da4f1425decf1e63fc8f3bd760d6479421e68123c643ce130b14551aca29ca13abbd9e6d)
(k 7 11 0x5fa5e34dee7b0f74d9a677a4c23d7eff083948c70f660abc8f2fceb0b11f3dd0b3a8a73dd0b41a025da1c06147b4dee4fd2f63881c2d7ef3047c2c9b8f9de23ef389946ab26e26e8f26ea18c8691745091321d4e75778a10af9ba8c50954519a616cf)))))))
(br 86
(br 146
(br 120
(k 6 9 0xd73bc65a260ef91957138f877b0c6ba3eab9ea9c40d863bc6493e55b5e661ff270af2ad92ef8fa7422eef6191722ed72471f3fc45cff8fbbd56bb)
(br 85
(br 78
(k 6 8 0x3fcef50c93c7ca119e77a8c4f89f47dae50d1f35ca367821cb6498c791a45df2d19e2b2aec8c4fc2e3e7f86b9430b25aa5c7ddf09)
(k 7 11 0x2267fc7c939470b33c678bb91cf45054b8fc04779268088fb5c1e6168bbbd7608e33a04a367cb45d83fbbc49b5ca733c47daebb9ec247f85093ec73fca1851aed1e1d4bb50bbe1621c5da8c1df4b43a26758f847893d063ea714e5dbbe7a14649cbb47bbc11b4b4b50e51c7e020939ba8d9ec1))
(br 100
(k 7 10 0xc73ac2c98b3c8599e2bccf0d6c7809013ccb4085579d616216af28d9f091de578871e58e0f30b6b90327c8197473678a590eef1deaf31c578a5a4681ccd0e40de6d713e818859de9fa58a339b3e129d)
(br 80
(k 7 11 0x4f9ae212af212ff59823c87609d5864b427cc360a127563c2c30e1691885b1e5a3cc9b923639d61245c35cc74f8ef61c8c498659d50e21d873760bdc3fcc73bd86bb18e7f885cf48146cc7968851fe42cff48ce42bc853ac247fb066ecf0876388fa16873fd1e578a5a4e8723e85a8c49d0ef77782eceaf710243863c0cbb52c832e9ef2d041c9d0e51860c2c0f5df097bcdd9e9d)
(k 7 10 0xef09f5989f5cbdca193a5949d23e6ecf12f4ea023cd177b9432459ec70f7578c73dc47bbd863dc809eec74f8939ac47bdc4e902c74dd9ec11760d7016787ba029f09bd0d9640c9332cd616c9ba4c39c0d1e24daecf608c114ecb21242d82c72ee468d)))))
(br 120
(k 6 9 0x28c912bcb307557879a95aec132c156c94aa74898a52ac55b1c4fb2e3e32cc39ea9c44c8f9de3be26ab15e6394e77b0cea046a9e3e23f436b9fe2871f77aad2abb)
(br 78
(k 7 12 0x7987a26206b144e3351089a3f0f0cafb1865789367c646b99ec9a8a122ecaf19255b5c1e4b14b9115593e324ee5785149b3e5a9515635d1f236fb1f689a3f0f236c9a88fb1de7d9e41cd9ec98487db1cc91ae93132c323e50df68da7c639ae4bbcc58a1e6b9de286aba7e3eab14387a56445de8f91b1772f7db3e5b35)
(br 96
(k 6 9 0x284ab0c33ca3244d56a711e7f8a755aec3fcc77d91a31cff55c04479264dd1926f27508ff4687518e9b8ea8326e87a343b94689aae6a1fefb20c3991e7fa352acf)
(br 132
(k 7 9 0x1464bbbc23ec387956a71f63edde12b1f0a1c7c889567aef55aec26e793a864cac4bd224f4f2fb9ab3c3292d9a89731c31ccf4bbbcda32c679ae47aec4dccb7d88f2eddec71ae678ab3fccf7d937544639fe25557438f91f77a5caab1)
(k 7 10 0x25447d575101cb1cca4dcc94aaa2cf17646d5e3ccc32ac7da3e9f19225d3f2f638c74bca31568da6e23e9764a559f01137679ae3ec4f92e47c7d8e33cbb13767a5c2ec9740e3293867bee6ac732ac430cab538ab5d99e0ef5598ebb0ab778529ad8f010518c797c066a46c61cdcab4ab3e5a91))))))
(br 96
(br 83
(k 6 11 0x11934c8c879b5de21431735da6951a6558d30fe69aad4243c9f2bc3fc7de3131271fe93a0743574939ac4f60693927aec7e3234c7f50873286ff3cc103435593e79c7de2bf)
(k 7 11 0x9bb4c26e8f8c9f6af226c70a34bd1378a3269b5c6b9fe638c7509f645c990e2753cc89b5c89b1de255c7c47c69c4d8e1069f26c7993e6b093469a6a36b87f9dc2b8d703137798910eeff55c7d7e9d1ae0f34e91ed7468af25a93b5cc77d9561ac8fa6e730f32ae3e3ccd70313e55c9d7f01))
(br 78
(k 7 12 0x30c2665e43de634e5a78acc788c735d1f23e9f3c5e66184ccbd1b19311579ac3ed265785798f5f16623d8f3b8889f35c69b1de6b1117599de13eb36b897a4b191114963ec93c55ea318646492bc4ea1ff0147c81a4e24ef18fc94c615e27cee630d792a228faad462068fd451911f97cb4899033fe4a97a3ef14c90112d809dd1124a8c91935ca79e95180c0c4de5a244a378c7de6bf)
(k 7 12 0x2ccc72fc659e71f18e49491996991373fa3ef35fc04a722634c9ba1f135387f94ec310f53accaf226c78fce42bcc7698a332dde17ec70bf63c4463b2c4699245e6e2fe5255a8e3e09734d869513779afd4e2bc1deaf23e47dde9731cc71123e77a8c5793745da63bc9bb4d8ecb0975fbcd630918659877abc44d8e5fa645fbcc578f35992f3cd7ea38f8638c779c4c8fa364dd1f79afd4ef1))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [104, 124] [118, 106] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3) h3 h15
